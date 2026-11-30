"""Reusable closed-cell Arb quadrature for tanh-smoothed transitions."""

from bisect import bisect_right
from dataclasses import dataclass
from fractions import Fraction
import heapq

from flint import arb, ctx, fmpq as Q

Z0, Z1 = Q(0), Q(2)
A0, A1 = Q(1, 3), Q(1)


def exact(value):
    """Parse exact integers, rationals, or rational/decimal strings."""
    if isinstance(value, Q):
        return value
    if type(value) is int:
        return Q(value)
    if isinstance(value, (str, Fraction)):
        value = Fraction(value)
        return Q(value.numerator, value.denominator)
    raise TypeError("expected an exact integer, rational, or decimal string")


@dataclass(frozen=True)
class Bounds:
    lo: Q
    hi: Q

    def __post_init__(self):
        lo, hi = exact(self.lo), exact(self.hi)
        if lo > hi:
            raise ValueError("reversed interval bounds")
        object.__setattr__(self, "lo", lo)
        object.__setattr__(self, "hi", hi)

    @classmethod
    def parse(cls, value):
        if isinstance(value, cls):
            return value
        if isinstance(value, (tuple, list)):
            return cls(*value)
        return cls(value, value)

    @property
    def width(self):
        return self.hi-self.lo

    def ball(self):
        return arb(self.lo).union(arb(self.hi))

    def record(self):
        return [str(self.lo), str(self.hi)]


ZERO = Bounds(0, 0)


@dataclass(frozen=True)
class _Series:
    edge: Q
    left_step: arb
    coefficients: tuple[arb, ...]
    remainder_bound: arb


@dataclass(frozen=True)
class _Cell:
    lo: Q
    hi: Q
    midpoint: Q
    series: tuple[_Series, ...]
    integrals: tuple[Bounds, ...]


@dataclass(frozen=True)
class ModelBounds:
    w: arb
    log_x: arb
    x: arb
    enthalpy_factor: arb
    source: arb | None



@dataclass(frozen=True)
class PreparedGeometry:
    """Redshift factors shared by many exact parameter boxes."""

    z: Bounds
    log_one_plus_z: arb
    steps: tuple[arb, ...]
    integrals: tuple[Bounds, ...]
    precision: int

    def model(self, w0, differences, *, omega_de=None):
        w0 = Bounds.parse(w0)
        differences = tuple(Bounds.parse(value) for value in differences)
        if len(differences) != len(self.steps):
            raise ValueError("one coefficient difference required for each declared edge")
        omega = None if omega_de is None else Bounds.parse(omega_de)
        if omega is not None and omega.lo < 0:
            raise ValueError("dark-energy fraction must be nonnegative")
        with ctx.workprec(self.precision):
            base = w0.ball()
            delta = tuple(value.ball() for value in differences)
            w = base+sum((c*t for c,t in zip(delta,self.steps)),arb(0))
            log_x = 3*((1+base)*self.log_one_plus_z
                       +sum((c*j.ball() for c,j in zip(delta,self.integrals)),arb(0)))
            x = log_x.exp()
            enthalpy = x*(1+w)
            return ModelBounds(w,log_x,x,enthalpy,
                               None if omega is None else 3*omega.ball()*enthalpy)


def _step(z, edge, smooth):
    t = (z-edge)/smooth
    exponential = arb(-2*abs(t)).exp()
    if t < 0:
        return exponential/(1+exponential)
    return 1/(1+exponential)


def _mass(lo, hi, edge, smooth):
    """Exact primitive difference for the unweighted sigmoid, enclosed in Arb."""
    t0, t1 = (lo-edge)/smooth, (hi-edge)/smooth
    soft0 = arb(-2*abs(t0)).exp().log1p()
    soft1 = arb(-2*abs(t1)).exp().log1p()
    hard = max(Q(0), hi-edge)-max(Q(0), lo-edge)
    return arb(hard)+smooth*(soft1-soft0)/2


def _coefficients(step, one_plus_z, smooth, order):
    """Normalized derivatives of S and S/(1+z) at the supplied center ball."""
    sigmoid = [step]
    integrand = [step/one_plus_z]
    twice_scaled = 2/arb(smooth)
    for n in range(order):
        square = sum((sigmoid[j]*sigmoid[n-j] for j in range(n+1)), arb(0))
        next_step = twice_scaled*(sigmoid[n]-square)/(n+1)
        sigmoid.append(next_step)
        integrand.append((next_step-integrand[n])/one_plus_z)
    return integrand


def _signed_power_primitive(x, order):
    magnitude = abs(x)**(order+1)/(order+1)
    return -magnitude if x < 0 else magnitude


def _outward_bounds(ball, scale):
    scaled = ball*scale
    lo = scaled.lower().floor().unique_fmpz()
    hi = scaled.upper().ceil().unique_fmpz()
    if lo is None or hi is None:
        raise ArithmeticError("unable to round finite integral to dyadic endpoints")
    # The exact integral is nonnegative.
    return Bounds(max(Q(0), Q(lo, scale)), Q(hi, scale))


class TanhTable:
    """Shared deterministic quadrature mesh for fixed exact edges and width."""

    def __init__(self, edges, smooth, *, base_cells=32, max_cells=512,
                 order=14, tolerance="1e-15", precision=160, z_max=Z1):
        self.z_max = exact(z_max)
        if self.z_max <= 0:
            raise ValueError("z_max must be positive")
        self.a_min = 1/(1+self.z_max)
        self.edges = tuple(map(exact, edges))
        self.smooth = exact(smooth)
        self.tolerance = exact(tolerance)
        if self.smooth <= 0 or self.tolerance <= 0:
            raise ValueError("smoothing width and tolerance must be positive")
        if type(base_cells) is not int or type(max_cells) is not int or not 1 <= base_cells <= max_cells <= 512:
            raise ValueError("require 1 <= base_cells <= max_cells <= 512")
        if type(order) is not int or not 2 <= order <= 32:
            raise ValueError("Taylor order must be an integer in [2, 32]")
        if type(precision) is not int or not 80 <= precision <= 256:
            raise ValueError("precision must be an integer in [80, 256]")
        self.precision = precision
        self.order = order
        self._scale = 1 << (precision-16)
        self._base_cells, self._max_cells = base_cells, max_cells
        with ctx.workprec(self.precision):
            self.cells, self.constructed_cells = self._build(base_cells, max_cells)
        self.knots = tuple(cell.lo for cell in self.cells)+(self.z_max,)
        self._prefix = self._make_prefix()

    def _series(self, edge, lo, hi, midpoint):
        left = _step(lo,edge,self.smooth)
        right = _step(hi,edge,self.smooth)
        center = _coefficients(_step(midpoint,edge,self.smooth),arb(1+midpoint),
                               self.smooth,self.order-1)
        enclosure = _coefficients(left.union(right),Bounds(1+lo,1+hi).ball(),
                                  self.smooth,self.order)
        return _Series(edge,left,tuple(center),enclosure[-1].abs_upper())

    def _partial(self, lo, midpoint, series, hi):
        if hi == lo:
            return ZERO
        weight = arb((1+hi)/(1+lo)).log()
        low = (series.left_step*weight).lower()
        high = (_step(hi,series.edge,self.smooth)*weight).upper()
        monotone = low.union(high)
        mass = _mass(lo,hi,series.edge,self.smooth)
        mass_bound = (mass/(1+hi)).lower().union((mass/(1+lo)).upper())
        safe = monotone.intersection(mass_bound)

        order = self.order
        start, stop = lo-midpoint, hi-midpoint
        polynomial = sum((coefficient*(stop**(n+1)-start**(n+1))/(n+1)
                          for n,coefficient in enumerate(series.coefficients)),arb(0))
        error = series.remainder_bound*(_signed_power_primitive(stop,order)
                                        -_signed_power_primitive(start,order))
        if polynomial.is_finite() and error.is_finite():
            safe = safe.intersection(polynomial+arb(0,error.upper()))
        return _outward_bounds(safe,self._scale)

    def _cell(self, lo, hi):
        midpoint = (lo+hi)/2
        series = tuple(self._series(edge,lo,hi,midpoint) for edge in self.edges)
        integrals = tuple(self._partial(lo,midpoint,term,hi) for term in series)
        return _Cell(lo,hi,midpoint,series,integrals)

    def _build(self, base, cap):
        step = (A1-self.a_min)/base
        seeds = {1/(A1-i*step)-1 for i in range(base+1)}
        transitions = sorted({edge for edge in self.edges if Z0<edge<self.z_max and edge not in seeds})
        # Explicitly preserve the baseline seam on the extended mesh.
        joins = ([Z1] if Z0<Z1<self.z_max and Z1 not in seeds and Z1 not in transitions else [])
        if len(joins) > cap-base:
            raise ValueError("cell cap leaves no room for the baseline seam")
        seeds.update((joins+transitions)[:cap-base])
        knots = sorted(seeds)
        pending = []
        widths = [Q(0) for edge in self.edges]

        def insert(cell):
            priority = max((interval.width for interval in cell.integrals), default=Q(0))
            heapq.heappush(pending,(-priority,cell.lo,cell))
            for i, interval in enumerate(cell.integrals):
                widths[i] += interval.width

        for lo,hi in zip(knots[:-1],knots[1:]):
            insert(self._cell(lo,hi))
        while len(pending)<cap and any(width>self.tolerance for width in widths):
            _,_,cell = heapq.heappop(pending)
            for i, interval in enumerate(cell.integrals):
                widths[i] -= interval.width
            mid_a = (1/(1+cell.lo)+1/(1+cell.hi))/2
            mid = 1/mid_a-1
            insert(self._cell(cell.lo,mid))
            insert(self._cell(mid,cell.hi))
        leaves = tuple(sorted((item[2] for item in pending),key=lambda cell: cell.lo))
        return leaves, 2*len(leaves)-(len(knots)-1)

    def _make_prefix(self):
        prefixes = [tuple(ZERO for edge in self.edges)]
        for cell in self.cells:
            prefixes.append(tuple(Bounds(a.lo+b.lo,a.hi+b.hi)
                                  for a,b in zip(prefixes[-1],cell.integrals)))
        return tuple(prefixes)

    @property
    def terminal_widths(self):
        return tuple(bound.width for bound in self._prefix[-1])

    def integrals(self, z):
        """Enclose all transition integrals at one exact redshift."""
        z = exact(z)
        if not Z0<=z<=self.z_max:
            raise ValueError(f"redshift outside [0,{self.z_max}]")
        index = bisect_right(self.knots,z)-1
        prefix = self._prefix[index]
        if self.knots[index] == z:
            return prefix
        cell = self.cells[index]
        with ctx.workprec(self.precision):
            partial = tuple(self._partial(cell.lo,cell.midpoint,term,z)
                            for term in cell.series)
        return tuple(Bounds(a.lo+b.lo,a.hi+b.hi) for a,b in zip(prefix,partial))

    def hull(self, z):
        """Enclose the same integrals on a closed redshift interval."""
        z = Bounds.parse(z)
        lo = self.integrals(z.lo)
        hi = lo if z.lo == z.hi else self.integrals(z.hi)
        return tuple(Bounds(a.lo,b.hi) for a,b in zip(lo,hi))

    def at_scale(self, a):
        a = Bounds.parse(a)
        if not self.a_min<=a.lo<=a.hi<=A1:
            raise ValueError(f"scale factor outside [{self.a_min},1]")
        return self.hull(Bounds(1/a.hi-1,1/a.lo-1))

    def prepare(self, z):
        """Cache all redshift factors for this closed interval."""
        z = Bounds.parse(z)
        integral = self.hull(z)
        with ctx.workprec(self.precision):
            zlog = arb(1+z.lo).log().union(arb(1+z.hi).log())
            sigmoid = tuple(_step(z.lo,edge,self.smooth).union(_step(z.hi,edge,self.smooth))
                            for edge in self.edges)
        return PreparedGeometry(z,zlog,sigmoid,integral,self.precision)

    def closed_geometry(self):
        """Prepare each final cell once for repeated parameter-box evaluation."""
        return tuple(self.prepare(Bounds(cell.lo,cell.hi)) for cell in self.cells)

    def model(self, z, w0, differences, *, omega_de=None):
        """Enclose w, log X, X, X(1+w), and optional 3 Omega_de X(1+w)."""
        return self.prepare(z).model(w0,differences,omega_de=omega_de)

    def record(self):
        """Exact settings, mesh and terminal enclosures for a replay receipt."""
        return {
            "z_max": str(self.z_max),
            "edges": list(map(str,self.edges)),
            "smooth": str(self.smooth),
            "precision": self.precision,
            "base_cells": self._base_cells,
            "max_cells": self._max_cells,
            "order": self.order,
            "constructed_cells": self.constructed_cells,
            "tolerance": str(self.tolerance),
            "knots_z": list(map(str,self.knots)),
            "knots_a": [str(1/(1+z)) for z in reversed(self.knots)],
            "terminal": [bound.record() for bound in self._prefix[-1]],
        }
