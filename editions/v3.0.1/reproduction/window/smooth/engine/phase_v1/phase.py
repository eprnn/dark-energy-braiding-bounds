"""Outward closed-cell phase and duration bounds for smooth binned w(z)."""

from dataclasses import dataclass
from enum import StrEnum
from fractions import Fraction
import heapq
from math import lcm

from flint import arb, ctx, fmpq


Q = Fraction
Z_MIN, Z_MAX = Q(0), Q(2)


def exact(value):
    if isinstance(value, fmpq):
        return Q(int(value.numerator), int(value.denominator))
    if type(value) is int or isinstance(value, (str, Q)):
        return Q(value)
    raise TypeError("expected an exact integer, rational, or decimal string")


def enclosure(value):
    if isinstance(value, (tuple, list)):
        lo, hi = map(exact, value)
        if lo > hi:
            raise ValueError("reversed coefficient interval")
        return lo, hi
    value = exact(value)
    return value, value


def flint_rational(value):
    return fmpq(value.numerator, value.denominator)


def dyadic_endpoints(value):
    if not value.is_finite():
        raise ArithmeticError("nonfinite Arb enclosure")
    return exact(value.lower().fmpq()), exact(value.upper().fmpq())


class Status(StrEnum):
    PRESENT = "present"
    ABSENT = "absent"
    INDETERMINATE = "indeterminate"


@dataclass(frozen=True)
class PhaseResult:
    phantom: Status
    crossing: Status
    everywhere_positive: Status
    duration: tuple[Q, Q]
    negative_witness: Q | None
    positive_witness: Q | None
    nonpositive_witness: Q | None
    cells: int
    cell_evaluations: int
    undecided_sign_cells: int

    def record(self):
        def witness(z):
            return str(z) if z is not None else None

        return {
            "phantom": str(self.phantom),
            "crossing": str(self.crossing),
            "everywhere_positive": str(self.everywhere_positive),
            "duration": [str(x) for x in self.duration],
            "negative_witness_z": witness(self.negative_witness),
            "positive_witness_z": witness(self.positive_witness),
            "nonpositive_witness_z": witness(self.nonpositive_witness),
            "cells": self.cells,
            "cell_evaluations": self.cell_evaluations,
            "undecided_sign_cells": self.undecided_sign_cells,
        }


@dataclass(frozen=True)
class _Point:
    steps: tuple[tuple[int, int], ...]
    log_z: tuple[Q, Q]


@dataclass(frozen=True)
class _Cell:
    l: Q
    r: Q
    low: int
    high: int
    mass: tuple[Q, Q]

    @property
    def uncertain(self):
        return self.low <= 0 <= self.high and (self.low < 0 or self.high > 0)


class _Accumulator:
    def __init__(self):
        self.negative_possible = self.positive_possible = self.nonpositive_possible = 0
        self.definite_duration = self.possible_duration = Q(0)
        self.negative = self.positive = self.nonpositive = None

    def point(self, z, lo, hi):
        if hi < 0 and self.negative is None:
            self.negative = z
        if lo > 0 and self.positive is None:
            self.positive = z
        if hi <= 0 and self.nonpositive is None:
            self.nonpositive = z

    def change(self, cell, sign):
        self.negative_possible += sign * (cell.low < 0)
        self.positive_possible += sign * (cell.high > 0)
        self.nonpositive_possible += sign * (cell.low <= 0)
        if cell.high < 0:
            self.definite_duration += sign * cell.mass[0]
        if cell.low < 0:
            self.possible_duration += sign * cell.mass[1]

    def statuses(self):
        if self.negative is not None:
            phantom = Status.PRESENT
        elif self.negative_possible == 0:
            phantom = Status.ABSENT
        else:
            phantom = Status.INDETERMINATE
        if self.negative is not None and self.positive is not None:
            crossing = Status.PRESENT
        elif self.negative_possible == 0 or self.positive_possible == 0:
            crossing = Status.ABSENT
        else:
            crossing = Status.INDETERMINATE
        if self.nonpositive_possible == 0:
            everywhere_positive = Status.PRESENT
        elif self.nonpositive is not None:
            everywhere_positive = Status.ABSENT
        else:
            everywhere_positive = Status.INDETERMINATE
        return phantom, crossing, everywhere_positive


class PreparedPhase:
    """A fixed exact sigmoid geometry and reusable initial closed cells on [0,2].

    Width s means S((z-edge)/s)=(1+tanh((z-edge)/s))/2. For a
    logistic 1/(1+exp(-(z-edge)/s_logistic)), pass width 2*s_logistic.
    """

    def __init__(self, edges, width, *, initial_cells=16, max_cells=512,
                 precision=160, step_bits=96):
        edges = tuple(map(exact, edges))
        if isinstance(width, (tuple, list)):
            widths = tuple(map(exact, width))
        else:
            smooth = exact(width)
            if smooth <= 0:
                raise ValueError("width must be positive")
            widths = (smooth,) * len(edges)
        if len(edges) != len(widths) or any(s <= 0 for s in widths):
            raise ValueError("each edge requires a positive exact width")
        if type(initial_cells) is not int or type(max_cells) is not int or not 1 <= initial_cells <= max_cells:
            raise ValueError("require 1 <= initial_cells <= max_cells")
        if type(precision) is not int or type(step_bits) is not int or not 1 <= step_bits <= precision - 8:
            raise ValueError("the Arb precision must exceed the step grid bits by at least eight")
        self.steps = tuple(zip(edges, widths, strict=True))
        self.unique_steps = tuple(dict.fromkeys(self.steps))
        self.groups = tuple(self.unique_steps.index(step) for step in self.steps)
        self.max_cells = max_cells
        self.precision = precision
        self.step_bits = step_bits
        self.step_scale = 2**step_bits
        cuts = {Q(2 * i, initial_cells) for i in range(initial_cells + 1)}
        with_edges = cuts | {e for e in edges if Z_MIN < e < Z_MAX}
        self.cuts = tuple(sorted(with_edges if len(with_edges) <= max_cells + 1 else cuts))
        with ctx.workprec(precision):
            self.seed = {z: self._point(z) for z in self.cuts}

    def _step(self, t):
        scale = self.step_scale
        if t == 0:
            return scale // 2, scale // 2
        if 2 * abs(t) >= self.step_bits:
            # exp(-k) <= 2**(-k) for k >= 0, so the tails fit in one tick.
            return (0, 1) if t < 0 else (scale - 1, scale)
        e = arb(flint_rational(-2 * abs(t))).exp()
        s = (e if t < 0 else arb(1)) / (1 + e)
        lower, upper = (v * scale for v in dyadic_endpoints(s))
        return (max(0, lower.numerator // lower.denominator),
                min(scale, -(-upper.numerator // upper.denominator)))

    def _point(self, z):
        steps = tuple(self._step((z - e) / width) for e, width in self.unique_steps)
        log_z = dyadic_endpoints(arb(flint_rational(1 + z)).log())
        return _Point(steps, log_z)

    def _coefficients(self, w0, differences):
        differences = tuple(map(enclosure, differences))
        if len(differences) != len(self.steps):
            raise ValueError("one coefficient difference is required per edge")
        coeff = [[Q(0), Q(0)] for _ in self.unique_steps]
        for group, (lo, hi) in zip(self.groups, differences, strict=True):
            coeff[group][0] += lo
            coeff[group][1] += hi
        base = tuple(1 + bound for bound in enclosure(w0))
        coefficient_scale = lcm(*(v.denominator for group in [base, *coeff] for v in group))
        int_base = tuple(int(v * coefficient_scale) * self.step_scale for v in base)
        int_coeff = [(int(lo * coefficient_scale), int(hi * coefficient_scale)) for lo, hi in coeff]
        return int_base, int_coeff

    @staticmethod
    def _value(steps_left, steps_right, coeff):
        (lower, upper), differences = coeff
        for (u, _), (_, v), (clo, chi) in zip(steps_left, steps_right, differences, strict=True):
            lower += clo * (v if clo < 0 else u)
            upper += chi * (u if chi < 0 else v)
        return lower, upper

    def diagnose(self, w0, differences, *, duration_tolerance="1e-8", adaptive=True):
        """Check the strict predicates uniformly over exact coefficient boxes."""
        tolerance = exact(duration_tolerance)
        if tolerance < 0:
            raise ValueError("duration tolerance must be nonnegative")
        coeff = self._coefficients(w0, differences)
        checked_points = self.seed.copy()
        acc = _Accumulator()
        heap = []

        def point(z):
            cached = checked_points.get(z)
            if cached is None:
                cached = self._point(z)
                checked_points[z] = cached
            acc.point(z, *self._value(cached.steps, cached.steps, coeff))
            return cached

        def add(l, r, parent=None):
            left, right = point(l), point(r)
            lo, hi = self._value(left.steps, right.steps, coeff)
            if parent is not None:
                lo, hi = max(lo, parent.low), min(hi, parent.high)
            ml = max(Q(0), right.log_z[0] - left.log_z[1])
            mu = right.log_z[1] - left.log_z[0]
            cell = _Cell(l, r, lo, hi, (ml, mu))
            acc.change(cell, 1)
            if cell.uncertain:
                heapq.heappush(heap, (-mu, l, cell))

        with ctx.workprec(self.precision):
            for l, r in zip(self.cuts[:-1], self.cuts[1:], strict=True):
                add(l, r)
            n = examined = len(self.cuts) - 1
            total_hi = self.seed[Z_MAX].log_z[1]
            best_lower = acc.definite_duration
            best_upper = min(acc.possible_duration, total_hi)
            while adaptive and heap and n < self.max_cells:
                gap = best_upper - best_lower
                if gap <= tolerance and Status.INDETERMINATE not in acc.statuses():
                    break
                _, _, cell = heapq.heappop(heap)
                acc.change(cell, -1)
                # Bisect at the exact midpoint in a=1/(1+z).
                middle = 2 / (1 / (1 + cell.l) + 1 / (1 + cell.r)) - 1
                add(cell.l, middle, cell)
                add(middle, cell.r, cell)
                n += 1
                examined += 2
                best_lower = max(best_lower, acc.definite_duration)
                best_upper = min(best_upper, acc.possible_duration)
        duration = (best_lower, best_upper)
        return PhaseResult(*acc.statuses(), duration, acc.negative, acc.positive,
                           acc.nonpositive, n, examined, len(heap))
