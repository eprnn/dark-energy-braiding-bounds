"""Exact lower barriers for any positive rational P1 ratio cap."""
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from operator import index

from flint import arb, ctx, fmpq as Q

LEFT, RIGHT = Q(1, 3), Q(1)
UNCAPPED, CAP_ONE = "uncapped", "cap-one"
PRECISION = 128
MAX_CELLS = 512
SLOPE_GRID = 1 << 44
FIELDS = ("omega_bc", "omega_de", "w0", "wa")


def exact(value):
    if isinstance(value, Q):
        return value
    if type(value) is int:
        return Q(value)
    if isinstance(value, str):
        f = Fraction(value)
        return Q(f.numerator, f.denominator)
    raise ValueError(f"expected an exact rational, received {value!r}")


def window_left(value):
    left = exact(value)
    if not 0 < left < RIGHT:
        raise ValueError("expected 0 < a_min < 1")
    return left


def packed_integer(value):
    if type(value) is bool:
        raise ValueError("boolean packed coordinate")
    try:
        return index(value)
    except TypeError as error:
        raise ValueError("packed coordinates and scale must be integers") from error


@dataclass(frozen=True, slots=True)
class Bounds:
    lo: Q
    hi: Q

    def __post_init__(self):
        lo, hi = exact(self.lo), exact(self.hi)
        if hi < lo:
            raise ValueError("reversed bounds")
        object.__setattr__(self, "lo", lo)
        object.__setattr__(self, "hi", hi)

    def ball(self):
        return arb(self.lo).union(arb(self.hi))


@dataclass(frozen=True, slots=True)
class CPLBox:
    omega_bc: Bounds
    omega_de: Bounds
    w0: Bounds
    wa: Bounds

    def __post_init__(self):
        if any(not isinstance(getattr(self, field), Bounds) for field in FIELDS):
            raise ValueError("each CPL parameter requires exact bounds")
        if min(self.omega_bc.lo, self.omega_de.lo) < 0:
            raise ValueError("density nonnegativity required")
        if self.omega_bc.lo + self.omega_de.lo > 1:
            raise ValueError("normalized part of rectangle is empty")

    @classmethod
    def parse(cls, bounds):
        def to_bounds(value):
            if isinstance(value, (tuple, list)):
                return Bounds(*value)
            return Bounds(value, value)

        return cls(*(to_bounds(bounds[field]) for field in FIELDS))

    def record(self):
        return {field: [str(getattr(self, field).lo), str(getattr(self, field).hi)]
                for field in FIELDS}


def packed_hull(points, scale):
    """Enclose every exact floor cell in a group, including shared boundaries."""
    scale = packed_integer(scale)
    if scale <= 0:
        raise ValueError("scale must be positive")
    rows = [tuple(map(packed_integer, point)) for point in points]
    if not rows or any(len(row) != len(FIELDS) for row in rows):
        raise ValueError("expected a nonempty matrix of four packed coordinates")
    return CPLBox(*(Bounds(Q(min(axis), scale), Q(max(axis) + 1, scale))
                    for axis in zip(*rows, strict=True)))


@dataclass(frozen=True, slots=True)
class Barrier:
    ratio: Q
    k: Q
    amplitude: str
    cells: int
    reset_knots: bool
    slopes: tuple[Q, ...]
    left: Q = LEFT

    def __post_init__(self):
        ratio, k = exact(self.ratio), exact(self.k)
        slopes = tuple(map(exact, self.slopes))
        object.__setattr__(self, "left", window_left(self.left))
        _validate_settings(ratio, k, self.amplitude, self.cells, self.reset_knots)
        if not 0 < len(slopes) <= self.cells:
            raise ValueError("invalid barrier length")
        object.__setattr__(self, "ratio", ratio)
        object.__setattr__(self, "k", k)
        object.__setattr__(self, "slopes", slopes)

    def record(self):
        return {"ratio": str(self.ratio), "k": str(self.k), "amplitude": self.amplitude,
                "cells": self.cells, "reset_knots": self.reset_knots, "left": str(self.left),
                "slopes": [str(slope) for slope in self.slopes]}

    @classmethod
    def parse(cls, record):
        return cls(**record)


@dataclass(frozen=True, slots=True)
class Exclusion:
    endpoint: Q
    barrier_endpoint: Q
    upper_threshold: Q
    min_slope_margin: Q
    crossing_margin: Q
    reset_count: int

    def record(self):
        return {"endpoint": str(self.endpoint), "barrier_endpoint": str(self.barrier_endpoint),
                "upper_threshold": str(self.upper_threshold),
                "min_slope_margin": str(self.min_slope_margin),
                "crossing_margin": str(self.crossing_margin), "reset_count": self.reset_count}


@dataclass(frozen=True, slots=True)
class Field:
    quadratic: Q
    drive_hi: Q
    e_lo: Q
    e_hi: Q

    def lower_over(self, v0, v1, ratio, k, a_hi):
        lo, hi = min(v0, v1), max(v0, v1)
        if not -1 <= lo <= hi <= 1:
            raise ValueError("barrier state leaves [-1,1]")
        x_lo = Q(0) if lo <= 0 <= hi else min(abs(lo), abs(hi))
        x_hi = max(abs(lo), abs(hi))
        linear = 1 / (ratio * a_hi)
        t = self.drive_hi / k
        q = self.quadratic * k
        return min(
            quadratic_minimum((q - t) / e - linear, linear + 2 * t / e,
                              -t / e, x_lo, x_hi)
            for e in (self.e_lo, self.e_hi)
        )


def quadratic_minimum(c2, c1, c0, lo, hi):
    ends = min((c2 * lo + c1) * lo + c0, (c2 * hi + c1) * hi + c0)
    if c2 > 0 and lo < -c1 / (2 * c2) < hi:
        return min(ends, c0 - c1**2 / (4 * c2))
    return ends


@lru_cache(maxsize=8192)
def time_geometry(lo, hi):
    log_lo, log_hi = arb(lo).log(), arb(hi).log()
    return ((-3 * log_hi).union(-3 * log_lo),
            (3 * (arb(hi - 1) - log_hi)).union(3 * (arb(lo - 1) - log_lo)),
            Bounds(1 - hi, 1 - lo).ball(),
            Bounds(hi**-3, lo**-3).ball())


def background(box):
    bc, de = box.omega_bc, box.omega_de
    de_hi = min(de.hi, 1 - bc.lo)
    return (Bounds(de.lo, de_hi).ball(), Bounds(1 - de_hi, 1 - de.lo).ball(),
            1 - bc.lo - de.lo, 1 + box.w0.ball(), box.wa.ball())


def enclose_field(bg, lo, hi):
    de, one_minus_de, residual_hi, one_plus_w0, wa = bg
    log_block, evol_block, one_minus_a, dust = time_geometry(lo, hi)
    cpl = (one_plus_w0 * log_block + wa * evol_block).exp()
    dark = de * cpl
    dust_limit = (one_minus_de * dust + dark).max(dust.min(cpl))
    addendum = arb(residual_hi * (1 - lo) / lo**4)
    e2 = dust_limit.lower().union((dust_limit + addendum).upper())
    if not e2.is_finite() or not e2 > 0:
        return None
    e = e2.sqrt()
    drive = 3 * dark * (one_plus_w0 + wa * one_minus_a)
    if not all(value.is_finite() for value in (e, drive)) or not e > 0:
        return None
    return Field(1 / (2 * hi**2), drive.upper().fmpq(), e.lower().fmpq(), e.upper().fmpq())


def compactify(y, k):
    return y / (k + abs(y))


def threshold(a, e_hi, k, amplitude):
    scale = a * e_hi if a < 1 else Q(1)  # the matched flat history has E(1)=1
    multiplier = 2 if amplitude == UNCAPPED else 1
    return compactify(multiplier * scale, k)


def knot_start(previous, a, e_hi, k, amplitude, reset):
    if amplitude == UNCAPPED:
        return (Q(-1) if previous is None else previous), False
    cap_lower = -threshold(a, e_hi, k, CAP_ONE)
    if previous is None:
        return cap_lower, False
    if reset and cap_lower > previous:
        return cap_lower, True
    return previous, False


def _validate_settings(ratio, k, amplitude, cells, reset):
    if ratio <= 0 or k <= 0:
        raise ValueError("positive exact ratio and k required")
    if amplitude not in (UNCAPPED, CAP_ONE):
        raise ValueError("unknown amplitude class")
    if type(cells) is not int or not 0 < cells <= MAX_CELLS:
        raise ValueError(f"cell count must be an integer in [1,{MAX_CELLS}]")
    if type(reset) is not bool or (amplitude == UNCAPPED and reset):
        raise ValueError("knot reset is a Boolean option only for cap-one")


def _floor_strict(slope):
    scaled = slope * SLOPE_GRID
    return Q(int(scaled.numerator) // int(scaled.denominator) - 1, SLOPE_GRID)


def _propose_segment(field, v, step, ratio, k, a_hi):
    slope = _floor_strict(field.lower_over(v, v, ratio, k, a_hi))
    for _ in range(12):
        end = min(Q(1), v + step * slope)
        if end < -1:
            return None
        slope = (end - v) / step
        bound = field.lower_over(v, end, ratio, k, a_hi)
        if slope < bound:
            return end, slope
        slope = _floor_strict(bound)
    return None


def propose(box, ratio, amplitude, *, k=1, cells=256, reset_knots=False, left=LEFT):
    """Find a candidate only. Verified exclusion requires a separate replay."""
    ratio, k = exact(ratio), exact(k)
    _validate_settings(ratio, k, amplitude, cells, reset_knots)
    left = window_left(left)
    step = (RIGHT - left) / cells
    previous, slopes = None, []
    with ctx.workprec(PRECISION):
        bg = background(box)
        for i in range(cells):
            lo = left + i * step
            hi = lo + step
            field = enclose_field(bg, lo, hi)
            if field is None:
                return None
            v, _ = knot_start(previous, lo, field.e_hi, k, amplitude, reset_knots)
            trial = _propose_segment(field, v, step, ratio, k, hi)
            if trial is None:
                return None
            previous, slope = trial
            slopes.append(slope)
            if previous > threshold(hi, field.e_hi, k, amplitude):
                return Barrier(ratio, k, amplitude, cells, reset_knots, tuple(slopes), left)
    return None


def replay(box, barrier):
    """Recompute all exact cell inequalities and the strict endpoint crossing."""
    ratio, k, amplitude = barrier.ratio, barrier.k, barrier.amplitude
    left = barrier.left
    step = (RIGHT - left) / barrier.cells
    previous, min_slack, resets = None, None, 0
    with ctx.workprec(PRECISION):
        bg = background(box)
        for i, slope in enumerate(barrier.slopes):
            lo = left + i * step
            hi = lo + step
            field = enclose_field(bg, lo, hi)
            if field is None:
                return None
            v, jumped = knot_start(previous, lo, field.e_hi, k, amplitude, barrier.reset_knots)
            resets += int(jumped)
            end = v + step * slope
            if not -1 <= end <= 1:
                return None
            slack = field.lower_over(v, end, ratio, k, hi) - slope
            if slack <= 0:
                return None
            min_slack = slack if min_slack is None else min(min_slack, slack)
            previous = end
        cap = threshold(hi, field.e_hi, k, amplitude)
        margin = previous - cap
    if margin <= 0:
        return None
    return Exclusion(hi, previous, cap, min_slack, margin, resets)
