"""Exact CPL coordinate rectangles and normalized density bounds."""

from dataclasses import dataclass
from fractions import Fraction

from flint import arb, fmpq as Q


LEFT, RIGHT = Q(1, 3), Q(1)


def rational(value):
    """Read exact inputs; reject implicit conversion of a binary float."""
    if isinstance(value, Q):
        return value
    if type(value) is int:
        return Q(value)
    if isinstance(value, str):
        fraction = Fraction(value)
        return Q(fraction.numerator, fraction.denominator)
    raise ValueError(f"expected an exact number, got {value!r}")


@dataclass(frozen=True)
class Bounds:
    lo: Q
    hi: Q

    def __post_init__(self):
        lo, hi = rational(self.lo), rational(self.hi)
        if hi < lo:
            raise ValueError("interval endpoints are reversed")
        object.__setattr__(self, "lo", lo)
        object.__setattr__(self, "hi", hi)

    @classmethod
    def parse(cls, value):
        if isinstance(value, (list, tuple)):
            return cls(*value)
        return cls(value, value)

    def ball(self):
        return arb(self.lo).union(arb(self.hi))


@dataclass(frozen=True)
class CPLBox:
    omega_bc: Bounds
    omega_de: Bounds
    w0: Bounds
    wa: Bounds

    def __post_init__(self):
        if min(self.omega_bc.lo, self.omega_de.lo) < 0:
            raise ValueError("density fractions must be nonnegative")
        if self.omega_bc.lo + self.omega_de.lo > 1:
            raise ValueError("the box has no points with nonnegative residual density")

    @classmethod
    def parse(cls, row):
        return cls(*(Bounds.parse(row[key]) for key in ("omega_bc", "omega_de", "w0", "wa")))

    def densities(self):
        """Enclose the subset satisfying U = 1 - omega_bc - omega_de >= 0."""
        bc, de = self.omega_bc, self.omega_de
        bc_hi, de_hi = min(bc.hi, 1 - de.lo), min(de.hi, 1 - bc.lo)
        u_lo = max(Q(0), 1 - bc.hi - de.hi)
        u_hi = 1 - bc.lo - de.lo
        return Bounds(bc.lo, bc_hi).ball(), Bounds(de.lo, de_hi).ball(), u_lo, u_hi
