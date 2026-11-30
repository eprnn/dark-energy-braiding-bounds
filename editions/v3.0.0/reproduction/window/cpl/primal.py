"""Exact rational ratio and amplitude witnesses for the matched E-band K equation."""

from dataclasses import dataclass

from flint import arb, ctx, fmpq as Q

from checker import Bounds, CPLBox, LEFT, RIGHT, rational

def window_left(value):
    left = rational(value)
    if not 0 < left < RIGHT:
        raise ValueError("expected 0 < a_min < 1")
    return left


@dataclass(frozen=True)
class Policy:
    ratio: Q
    amplitude: Q | None = None

    def __post_init__(self):
        ratio = rational(self.ratio)
        amplitude = None if self.amplitude is None else rational(self.amplitude)
        if ratio <= 0 or (amplitude is not None and amplitude <= 0):
            raise ValueError("positive ratio and amplitude bounds required")
        object.__setattr__(self, "ratio", ratio)
        object.__setattr__(self, "amplitude", amplitude)

    @property
    def rate(self):
        return 1 / self.ratio


@dataclass(frozen=True)
class InitialData:
    y0: Q
    mu: Q
    eta: Q

    def __post_init__(self):
        for name in ("y0", "mu", "eta"):
            object.__setattr__(self, name, rational(getattr(self, name)))
        if min(self.mu, self.eta) <= 0:
            raise ValueError("mu and eta must both be strictly positive")


@dataclass(frozen=True)
class Reference:
    """One normalized dust+CPL reference, fixed independently of actual histories."""

    omega_de: Q
    w0: Q
    wa: Q

    def __post_init__(self):
        for name in ("omega_de", "w0", "wa"):
            object.__setattr__(self, name, rational(getattr(self, name)))
        if not 0 <= self.omega_de <= 1:
            raise ValueError("reference dark energy fraction must be in [0,1]")

    @classmethod
    def center(cls, box):
        de_hi = min(box.omega_de.hi, 1-box.omega_bc.lo)
        return cls((box.omega_de.lo+de_hi)/2, (box.w0.lo+box.w0.hi)/2,
                   (box.wa.lo+box.wa.hi)/2)

    def record(self):
        return {"omega_de": str(self.omega_de), "w0": str(self.w0), "wa": str(self.wa)}

    @classmethod
    def parse(cls, record):
        return cls(record["omega_de"], record["w0"], record["wa"])


@dataclass(frozen=True)
class Candidate:
    data: InitialData
    slopes: tuple[Q, ...]
    precision: int
    reference: Reference
    left: Q = LEFT

    def __post_init__(self):
        if not isinstance(self.data, InitialData):
            raise TypeError("expected InitialData")
        if not isinstance(self.reference, Reference):
            raise TypeError("expected fixed Reference")
        _precision(self.precision)
        object.__setattr__(self, "left", window_left(self.left))
        object.__setattr__(self, "slopes", tuple(map(rational, self.slopes)))
        if not self.slopes:
            raise ValueError("at least one slope is required")

    def record(self):
        return {
            "y0": str(self.data.y0),
            "mu": str(self.data.mu),
            "eta": str(self.data.eta),
            "slopes": list(map(str, self.slopes)),
            "precision": self.precision,
            "left": str(self.left),
            "reference": self.reference.record(),
        }

    @classmethod
    def parse(cls, record):
        data = InitialData(record["y0"], record["mu"], record["eta"])
        return cls(data, record["slopes"], record["precision"],
                   Reference.parse(record["reference"]), record.get("left", LEFT))


@dataclass(frozen=True)
class _Geometry:
    lo: Q
    hi: Q
    a: arb
    a_sq: arb
    dust: arb
    residual_width: Q
    log_weight: arb
    evolution_weight: arb
    one_minus_a: arb


@dataclass(frozen=True)
class _Field:
    step: Q
    inverse_a: Q
    quadratic_upper: Q
    source_lower: Q
    ae_lower: Q
    ae_upper: Q
    x_upper: Q
    inv_e_upper: Q
    epsilon_penalty: Q

    def upper(self, magnitude, rate, gamma, data):
        return ((rate*self.inverse_a+gamma)*(magnitude+data.mu)
                + self.quadratic_upper*magnitude**2 - self.source_lower + data.eta)


@dataclass(frozen=True)
class BoundGrid:
    box: CPLBox
    reference: Reference
    precision: int
    fields: tuple[_Field | None, ...]
    gamma: Q
    left: Q = LEFT

    @property
    def width(self):
        return RIGHT - self.left

    @property
    def step(self):
        return self.width / len(self.fields)


class Prepared:
    """Cache scale-factor data for reuse across boxes and policies."""

    def __init__(self, cells=512, precision=160, *, left=LEFT):
        _count(cells, "cells", 1)
        if cells > 512:
            raise ValueError("the registered grid limit is 512 closed cells")
        _precision(precision)
        self.precision = precision
        self.left = window_left(left)
        step = (RIGHT - self.left) / cells
        with ctx.workprec(precision):
            self.geometry = tuple(_make_geometry(self.left+i*step, self.left+(i+1)*step)
                                  for i in range(cells))

    def bind(self, box, reference=None):
        """Prepare the normalized CPL rectangle and one fixed dust+CPL reference."""
        if not isinstance(box, CPLBox):
            raise TypeError("expected checker.CPLBox")
        reference = Reference.center(box) if reference is None else reference
        if not isinstance(reference, Reference):
            raise TypeError("expected fixed Reference")
        with ctx.workprec(self.precision):
            _, de, _, residual_hi = box.densities()
            correlations = (
                Bounds(box.omega_de.lo-reference.omega_de,
                       min(box.omega_de.hi, 1-box.omega_bc.lo)-reference.omega_de).ball(),
                Bounds(box.w0.lo-reference.w0, box.w0.hi-reference.w0).ball(),
                Bounds(box.wa.lo-reference.wa, box.wa.hi-reference.wa).ball(),
            )
            fields = tuple(_bind_cell(cell, de, residual_hi, reference, correlations)
                           for cell in self.geometry)
        gamma = max((field.epsilon_penalty for field in fields if field is not None), default=Q(0))
        return BoundGrid(box, reference, self.precision, fields, gamma, self.left)


def _count(value, name, minimum):
    if type(value) is not int or value < minimum:
        raise ValueError(f"{name} must be an integer at least {minimum}")


def _precision(value):
    _count(value, "precision", 53)
    if value > 256:
        raise ValueError("the registered precision limit is 256 bits")


def _ceil(value):
    return -(-int(value.numerator) // int(value.denominator))


def _make_geometry(lo, hi):
    a0, a1 = arb(lo), arb(hi)
    log0, log1 = a0.log(), a1.log()
    return _Geometry(
        lo, hi, a0.union(a1), Bounds(lo**2, hi**2).ball(),
        Bounds(hi**-3, lo**-3).ball(), lo**-4 - lo**-3,
        (-3 * log1).union(-3 * log0),
        (3 * (a1 - 1 - log1)).union(3 * (a0 - 1 - log0)),
        Bounds(1 - hi, 1 - lo).ball(),
    )


def _bind_cell(cell, de, residual_hi, reference, correlations):
    dde, dw0, dwa = correlations
    de0, w0_ref, wa_ref = map(arb, (reference.omega_de, reference.w0, reference.wa))
    dust = cell.dust
    x_ref = ((1+w0_ref)*cell.log_weight + wa_ref*cell.evolution_weight).exp()
    log_difference = dw0*cell.log_weight + dwa*cell.evolution_weight
    x_delta = x_ref*log_difference.expm1()
    x = x_ref*log_difference.exp()

    # E^2 - E_ref^2 = dOmega_de*(X_ref-dust) + Omega_de*dX + excess residual.
    excess = Bounds(0, residual_hi*cell.residual_width).ball()
    e2_delta = dde*(x_ref-dust)+de*x_delta+excess
    e2_ref = (1-de0)*dust+de0*x_ref
    e2 = (e2_ref+e2_delta).max(dust.min(x))
    if not all(v.is_finite() and v > 0 for v in (e2_ref, e2)):
        return None

    e_ref = e2_ref.sqrt()
    ae_ref = cell.a*e_ref
    inverse = 1/(2*cell.a_sq*e_ref)
    inv_e = 1/e2.sqrt()
    sigma_ref = 1+w0_ref+wa_ref*cell.one_minus_a
    sigma_delta = dw0+dwa*cell.one_minus_a
    source = 3*e_ref*de*x*(sigma_ref+sigma_delta)/e2

    # eps = -3/2*(1 + (p_res + Omega_de X*(sigma-1))/E^2).
    # Differentiate the normalized geometry analytically. The dust term cancels.
    pressure = Bounds(0, residual_hi*cell.lo**-4/3).ball()
    dark_delta = dde*x_ref+de*x_delta
    c_ref = de0*x_ref*(sigma_ref-1)
    c_delta = pressure+dark_delta*(sigma_ref-1)+de*x*sigma_delta
    eps_diff = (Q(3, 2)*(c_delta/e2-c_ref*e2_delta/(e2*e2_ref))).abs_upper()
    if not all(v.is_finite() for v in (ae_ref, inverse, inv_e, source, eps_diff, x, x_ref)):
        return None
    if not ae_ref > 0:
        return None
    return _Field(
        cell.hi-cell.lo, 1/cell.lo, inverse.upper().fmpq(), source.lower().fmpq(),
        ae_ref.lower().fmpq(), ae_ref.upper().fmpq(), max(x.upper().fmpq(), x_ref.upper().fmpq()),
        inv_e.upper().fmpq(), eps_diff.fmpq()/cell.lo,
    )


@dataclass(frozen=True)
class Certificate:
    status: str
    reason: str | None = None
    unresolved_cell: int | None = None
    slope_slack: Q | None = None
    bridge_radius: Q | None = None
    polynomial_degree: int | None = None
    derivative_error: Q | None = None
    pole_margin: Q | None = None
    plus_margin: Q | None = None
    minus_margin: Q | None = None
    q_times_ref_lower: Q | None = None
    q_lower: Q | None = None
    abs_b_upper: Q | None = None
    ratio_upper: Q | None = None


def _local_margins(field, y, y_next, amplitude):
    y_min, y_max = min(y, y_next), max(y, y_next)
    pole = 2*field.ae_lower - y_max
    if amplitude is None:
        return pole, None, None
    cap = amplitude * field.ae_lower
    return pole, cap - y_max, cap + y_min


def _combine_min(previous, value):
    return value if previous is None else min(previous, value)


def _field_lipschitz(bound, height, rate, mu, inv_ref, ref_upper, inv_e, x_max):
    wa = max(abs(bound.box.wa.lo), abs(bound.box.wa.hi), abs(bound.reference.wa))
    w0 = max(abs(bound.box.w0.lo), abs(bound.box.w0.hi), abs(bound.reference.w0))
    sigma = 1+w0+wa
    # Includes both matched E^2 and the fixed E_ref^2. No pressure derivative.
    inverse_left = 1 / bound.left
    expansion_rate = 3 * inverse_left
    dust_upper = inverse_left**3
    residual_enthalpy_upper = Q(4, 3) * inverse_left**4
    e2_prime = expansion_rate*(dust_upper+residual_enthalpy_upper+x_max*sigma)
    ref_prime = e2_prime*inv_ref/2
    inverse_left2 = inverse_left**2
    quadratic_prime = inverse_left**3*inv_ref+(inverse_left2/2)*ref_prime*inv_ref**2
    source_prime = (3*(ref_prime*x_max*sigma+ref_upper*(expansion_rate*x_max*sigma**2+x_max*wa))*inv_e**2
                    + 3*ref_upper*x_max*sigma*e2_prime*inv_e**4)
    a_limit = inverse_left2*rate*(height+mu)+quadratic_prime*height**2+source_prime
    y_limit = inverse_left*rate+bound.gamma+inverse_left2*inv_ref*height
    return a_limit, y_limit


def _spectral(bound, policy, candidate, slack, pole, plus, minus,
              height_bound, affine_abs_b, ae_min, ae_max, inv_e, x_max):
    """Transfer the two-sided margins to a spline and a smooth polynomial."""
    s_max = max(map(abs, candidate.slopes))
    height = height_bound + 2
    rate = policy.rate
    a_limit, y_limit = _field_lipschitz(
        bound, height, rate, candidate.data.mu, 1/ae_min, ae_max/bound.left, inv_e, x_max,
    )
    geometric = min(pole, plus, minus) if plus is not None else pole
    radius = min(bound.step/4, 1/(1+3*s_max),
                 slack/(2*(1+a_limit+3*s_max*y_limit)), geometric/(2*(1+4*s_max)))
    error = min(Q(1, 2), slack/(4*(1+y_limit)), geometric/4)
    n = max(1, _ceil((s_max/(radius*error))**2))
    abs_b = affine_abs_b + (4*s_max*radius + bound.width*error)/ae_min
    if policy.amplitude is not None:
        abs_b = min(abs_b, policy.amplitude - min(plus, minus)/(4*ae_max))
    eta = candidate.data.eta
    return Certificate(
        "compatible", slope_slack=slack/4, bridge_radius=radius,
        polynomial_degree=n+1, derivative_error=error, pole_margin=pole/4,
        plus_margin=None if plus is None else plus/4,
        minus_margin=None if minus is None else minus/4,
        q_times_ref_lower=eta, q_lower=eta*bound.left/ae_max, abs_b_upper=abs_b,
        ratio_upper=height/(rate*height+bound.left*eta),
    )


def verify(bound, candidate, policy):
    """Recompute exact affine and smoothing inequalities for one policy."""
    if not isinstance(bound, BoundGrid) or not isinstance(candidate, Candidate):
        raise TypeError("expected BoundGrid and Candidate")
    if not isinstance(policy, Policy):
        raise TypeError("expected Policy")
    if (candidate.precision != bound.precision or candidate.reference != bound.reference
            or candidate.left != bound.left or len(candidate.slopes) != len(bound.fields)):
        raise ValueError("candidate grid or fixed reference does not match the prepared enclosure")
    rate = policy.rate
    y = candidate.data.y0
    height = abs(y)
    affine_abs_b = ae_max = x_max = inv_e = Q(0)
    slack = pole = plus = minus = ae_min = None
    for i, (field, slope) in enumerate(zip(bound.fields, candidate.slopes)):
        if field is None:
            return Certificate("inconclusive", "background", i)
        y_next = y + field.step*slope
        segment_height = max(abs(y), abs(y_next))
        P, positive, negative = _local_margins(field, y, y_next, policy.amplitude)
        if P <= 0:
            return Certificate("inconclusive", "pole", i)
        if positive is not None and positive <= 0:
            return Certificate("inconclusive", "positive amplitude", i)
        if negative is not None and negative <= 0:
            return Certificate("inconclusive", "negative amplitude", i)
        derivative_slack = slope - field.upper(segment_height, rate, bound.gamma, candidate.data)
        if derivative_slack <= 0:
            return Certificate("inconclusive", "strict slope slack", i)
        slack, pole = _combine_min(slack, derivative_slack), _combine_min(pole, P)
        if positive is not None:
            plus, minus = _combine_min(plus, positive), _combine_min(minus, negative)
        ae_min = _combine_min(ae_min, field.ae_lower)
        ae_max = max(ae_max, field.ae_upper)
        x_max = max(x_max, field.x_upper)
        inv_e = max(inv_e, field.inv_e_upper)
        height = max(height, segment_height)
        affine_abs_b = max(affine_abs_b, segment_height/field.ae_lower)
        y = y_next
    return _spectral(bound, policy, candidate, slack, pole, plus, minus,
                     height, affine_abs_b, ae_min, ae_max, inv_e, x_max)


def find(bound, data, policy, *, slope_bits=40, iterations=20):
    """Propose dyadic slopes from a pre-bound grid, then verify them exactly."""
    if not isinstance(bound, BoundGrid) or not isinstance(data, InitialData):
        raise TypeError("expected BoundGrid and InitialData")
    if not isinstance(policy, Policy):
        raise TypeError("expected Policy")
    _count(slope_bits, "slope_bits", 1)
    _count(iterations, "iterations", 1)
    dyadic = 1 << slope_bits
    rate = policy.rate
    y = data.y0
    slopes = []
    for i, field in enumerate(bound.fields):
        if field is None:
            return None, Certificate("inconclusive", "background", i)
        need = field.upper(abs(y), rate, bound.gamma, data)
        for _ in range(iterations):
            slope = Q(_ceil(need*dyadic)+1, dyadic)
            y_next = y + field.step * slope
            if any(margin is not None and margin <= 0
                   for margin in _local_margins(field, y, y_next, policy.amplitude)):
                return None, Certificate("inconclusive", "geometric margin", i)
            need = field.upper(max(abs(y), abs(y_next)), rate, bound.gamma, data)
            if slope > need:
                break
        else:
            return None, Certificate("inconclusive", "slopes did not close", i)
        slopes.append(slope)
        y = y_next
    candidate = Candidate(data, tuple(slopes), bound.precision, bound.reference, bound.left)
    return candidate, verify(bound, candidate, policy)


def bridge_coefficients(value, left_slope, right_slope, radius):
    """Exact T0,T1,T2 coefficients at an interior grid knot."""
    jump = right_slope - left_slope
    return value+3*radius*jump/8, radius*(left_slope+right_slope)/2, radius*jump/8


@dataclass(frozen=True)
class SpectralSegment:
    lo: Q
    hi: Q
    coefficients: tuple[Q, Q, Q]

    def value_derivative(self, a):
        """Evaluate the polynomial and exact derivative, including endpoints."""
        a = rational(a)
        if not self.lo <= a <= self.hi:
            raise ValueError("a must belong to the closed spectral segment")
        half_width = (self.hi-self.lo)/2
        tau = (a-self.lo)/half_width - 1
        c0, c1, c2 = self.coefficients
        return c0+c1*tau+c2*(2*tau**2-1), (c1+4*c2*tau)/half_width


def spline_segments(candidate, certificate):
    """Reconstruct closed Chebyshev pieces from a successful exact replay."""
    if certificate.status != "compatible" or certificate.bridge_radius is None:
        raise ValueError("successful exact replay required")
    n = len(candidate.slopes)
    step = (RIGHT - candidate.left) / n
    radius = certificate.bridge_radius
    if not 0 < radius <= step/4:
        raise ValueError("bridge radius does not match candidate grid")
    y = candidate.data.y0
    result = []
    for i, slope in enumerate(candidate.slopes):
        lo, hi = candidate.left+i*step, candidate.left+(i+1)*step
        affine_lo = lo + radius if i > 0 else lo
        affine_hi = hi - radius if i < n-1 else hi
        midpoint = (affine_lo+affine_hi)/2
        affine_half = (affine_hi-affine_lo)/2
        result.append(SpectralSegment(
            affine_lo, affine_hi, (y+slope*(midpoint-lo), slope*affine_half, Q(0)),
        ))
        y += step*slope
        if i < n-1:
            result.append(SpectralSegment(
                hi-radius, hi+radius, bridge_coefficients(y, slope, candidate.slopes[i+1], radius),
            ))
    return tuple(result)
