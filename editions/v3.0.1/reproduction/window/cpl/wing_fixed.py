"""Fast verification for common explicit braiding wings."""

from dataclasses import dataclass

from flint import ctx, fmpq as Q

from checker import Bounds, CPLBox
from primal import Policy, Prepared, rational


@dataclass(frozen=True)
class Wing:
    side: str
    power: int
    amplitude: Q

    def __post_init__(self):
        if self.side not in ("left", "right", "zero"):
            raise ValueError("expected left, right, or zero wing")
        amplitude = rational(self.amplitude)
        if self.side == "zero":
            if amplitude != 0 or self.power != 0:
                raise ValueError("zero wing requires both amplitude and power zero")
        elif type(self.power) is not int or self.power <= 0 or amplitude <= 0:
            raise ValueError("a nonzero wing requires positive integer power and exact amplitude")
        object.__setattr__(self, "amplitude", amplitude)

    def record(self):
        return {"side": self.side, "power": self.power, "amplitude": str(self.amplitude)}

    @classmethod
    def parse(cls, record):
        return cls(record["side"], record["power"], record["amplitude"])


@dataclass(frozen=True)
class _WingField:
    g_lower: Q
    g_upper: Q
    d_lower: Q


@dataclass(frozen=True)
class WingGrid:
    """Reuse the actual-background bounds at any R and either cap."""
    prepared: Prepared
    fields: tuple[_WingField | None, ...]


@dataclass(frozen=True)
class WingCertificate:
    status: str
    slack_lower: Q | None = None
    pole_margin: Q | None = None
    b_lower: Q | None = None
    b_upper: Q | None = None
    ratio_upper: Q | None = None
    unresolved_cell: int | None = None
    reason: str | None = None


def bind(prepared, box):
    """Cache epsilon and D at the same normalized E-band scale-factor cells."""
    if not isinstance(prepared, Prepared) or not isinstance(box, CPLBox):
        raise TypeError("expected Prepared and checker.CPLBox")
    with ctx.workprec(prepared.precision):
        _, de, _, residual_hi = box.densities()
        one_plus_w0, wa = 1+box.w0.ball(), box.wa.ball()
        fields = tuple(_field(cell, de, residual_hi, one_plus_w0, wa)
                       for cell in prepared.geometry)
    return WingGrid(prepared, fields)


def _field(cell, de, residual_hi, one_plus_w0, wa):
    x = (one_plus_w0*cell.log_weight+wa*cell.evolution_weight).exp()
    dark = de*x
    sigma = one_plus_w0+wa*cell.one_minus_a
    excess = Bounds(0, residual_hi*cell.residual_width).ball()
    e2 = (cell.dust+de*(x-cell.dust)+excess).max(cell.dust.min(x))
    if not e2.is_finite() or not e2 > 0:
        return None
    pressure = Bounds(0, residual_hi*cell.lo**-4/3).ball()
    # g=1+eps. Remove dust before enclosure to preserve its exact cancellation.
    g = 1-Q(3, 2)*(1+(pressure+dark*(sigma-1))/e2)
    d = 3*dark*sigma/e2
    if not all(value.is_finite() for value in (g, d)):
        return None
    return _WingField(g.lower().fmpq(), g.upper().fmpq(), d.lower().fmpq())


def magnitudes(prepared, side, power):
    """Cache exact unit-amplitude wing endpoints for all boxes on one grid."""
    if side == "left":
        return tuple(((prepared.left/cell.hi)**power, (prepared.left/cell.lo)**power)
                     for cell in prepared.geometry)
    if side == "right":
        return tuple((cell.lo**power, cell.hi**power) for cell in prepared.geometry)
    if side == "zero":
        return ((Q(0), Q(0)),)*len(prepared.geometry)
    raise ValueError("unknown wing side")


def verify(bound, wing, policy):
    """Certify one fixed b at the requested ratio and amplitude."""
    if not isinstance(bound, WingGrid) or not isinstance(wing, Wing) or not isinstance(policy, Policy):
        raise TypeError("expected WingGrid, Wing, and Policy")
    side, amplitude = wing.side, wing.amplitude
    lower = -amplitude if side == "left" else Q(0)
    upper = amplitude if side == "right" else Q(0)
    if policy.amplitude is not None and amplitude > policy.amplitude:
        reason = "negative amplitude" if side == "left" else "positive amplitude"
        return WingCertificate("inconclusive", reason=reason)
    if upper >= 2:
        return WingCertificate("inconclusive", reason="pole")

    k = policy.rate
    slack = None
    endpoints = _cached_magnitudes(bound.prepared, side, wing.power)
    for i, (field, (unit_lo, unit_hi)) in enumerate(zip(bound.fields, endpoints)):
        if field is None:
            return WingCertificate("inconclusive", unresolved_cell=i, reason="background")
        if side == "zero":
            margin = field.d_lower
        else:
            coefficient = wing.power-k+(-field.g_upper if side == "left" else field.g_lower)
            lo, hi = amplitude*unit_lo, amplitude*unit_hi
            # Concavity makes the smaller endpoint value a full-cell lower bound.
            margin = min(lo*(coefficient-lo/2), hi*(coefficient-hi/2)) + field.d_lower
        if margin <= 0:
            return WingCertificate("inconclusive", unresolved_cell=i, reason="strict q margin")
        slack = margin if slack is None else min(slack, margin)
    return WingCertificate("compatible", slack, 2-upper, lower, upper,
                           amplitude/(k*amplitude+slack))


def _cached_magnitudes(prepared, side, power):
    # Bound retained tables if callers select many unusual powers.
    cache = getattr(prepared, "_wing_magnitudes", None)
    if cache is None:
        cache = prepared._wing_magnitudes = {}
    key = (side, power)
    if key not in cache:
        if len(cache) >= 64:
            cache.pop(next(iter(cache)))
        cache[key] = magnitudes(prepared, side, power)
    return cache[key]
