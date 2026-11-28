"""Exact local crossings for the covariant cubic equations in Wolf et al., Eqs. (2), (8), (9), (11), (A6)."""

from dataclasses import dataclass
import json

import sympy as sp

SOURCE = 'https://arxiv.org/html/2509.17586v3'
SOUND_SOURCE = 'https://arxiv.org/html/1404.3713v3#S3'
Q = sp.Rational


@dataclass(frozen=True)
class InitialData:
    construction: str
    alpha: sp.Rational
    gamma: sp.Rational
    mass_squared: sp.Rational
    offset: sp.Rational
    phi: sp.Rational
    v: sp.Rational
    H: sp.Rational = Q(1)
    dust: sp.Rational = Q(9, 10)


OPUS_PHI = Q(-3771, 40000)
INITIAL_DATA = (
    InitialData('GPT-6.2 Astra', Q(1), Q(1), Q(-1), Q(40873569, 8000000), Q(4913, 2000), Q(1, 10)),
    InitialData('Claude Opus 5.5', Q(1), Q(5, 27), Q(100), Q(51, 25) - 50 * OPUS_PHI**2, OPUS_PHI, Q(3, 10)),
    InitialData('Gemini 4 Neon', Q(1), Q(1, 10), Q(24137569, 104000), Q(0), Q(-520, 4913), Q(1)),
)


def require(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def verify(data):
    H, v, dust, phi = sp.symbols('H v rho_m phi', real=True)
    alpha, gamma = data.alpha, data.gamma
    potential = data.offset + data.mass_squared * phi**2 / 2
    density = alpha * v**2 / 2 + potential + 3 * gamma * H * v**3
    current = alpha * v + 3 * gamma * H * v**2

    # Raychaudhuri and the scalar-current equation, with unknowns (Hdot, vdot).
    matrix = sp.Matrix([[2, -gamma * v**2], [3 * gamma * v**2, alpha + 6 * gamma * H * v]])
    rhs = sp.Matrix([-dust - alpha * v**2 - 3 * gamma * H * v**3,
                    -3 * H * current - sp.diff(potential, phi)])
    Hdot, vdot = tuple(map(sp.factor, matrix.inv() * rhs))
    flow = {H: Hdot, v: vdot, dust: -3 * H * dust, phi: v}

    def rate(expression):
        return sp.factor(sum(sp.diff(expression, variable) * derivative for variable, derivative in flow.items()))

    pressure = alpha * v**2 / 2 - potential - gamma * v**2 * vdot
    h = (density + pressure) / H**2
    friedmann = 3 * H**2 - dust - density
    require(sp.factor(rate(current) + 3 * H * current + sp.diff(potential, phi)) == 0,
            'scalar equation failed')
    require(sp.factor(2 * Hdot + dust + density + pressure) == 0, 'Raychaudhuri equation failed')
    require(sp.factor(rate(density) + 3 * H * (density + pressure)) == 0, 'scalar conservation failed')
    require(rate(friedmann) == 0, 'Friedmann constraint is not preserved')

    b = gamma * v**3 / H
    u = alpha * v**2 / H**2
    D = u + 6 * b + 3 * b**2 / 2
    epsilon = Hdot / H**2
    q = (2 - b) * (-epsilon + b / 2) + rate(b) / H - dust / H**2
    require(sp.factor(q - (10 * b + 3 * u - b**2 / 2 - 2 * h)) == 0, 'polynomial identity failed')

    point = {H: data.H, v: data.v, dust: data.dust, phi: data.phi}

    def at(expression):
        return sp.factor(expression.subs(point))

    values = {
        'potential': at(potential), 'potential_slope': at(sp.diff(potential, phi)),
        'determinant': at(matrix.det()), 'Hdot': at(Hdot), 'vdot': at(vdot),
        'rho_phi': at(density), 'friedmann_residual': at(friedmann),
        'h': at(h), 'h_dot': at(rate(h)), 'w_phi': at(pressure / density),
        'w_phi_dot': at(rate(pressure / density)), 'b': at(b), 'u': at(u),
        'D': at(D), 'q': at(q), 'cs_squared': at(q / D), 'abs_b_over_q': at(sp.Abs(b) / q),
    }
    require(all(value.is_Rational for value in values.values()), 'expected rational values')
    require(data.H > 0 and data.v != 0 and data.dust > 0 and data.alpha > 0, 'invalid initial state')
    require(values['friedmann_residual'] == values['h'] == 0, 'initial constraint or zero failed')
    require(all(values[key] > 0 for key in ('determinant', 'rho_phi', 'D', 'q', 'h_dot', 'w_phi_dot')),
            'regularity, stability or transversality failed')
    require(values['w_phi'] == -1 and 0 < values['b'] < 2, 'crossing or regular branch failed')
    require(values['abs_b_over_q'] < Q(1, 25) and values['cs_squared'] > 1,
            'strict ratio or speed check failed')
    return {
        'construction': data.construction,
        'initial_data': {key: str(getattr(data, key)) for key in (
            'alpha', 'gamma', 'mass_squared', 'offset', 'phi', 'v', 'H', 'dust')},
        'exact_at_crossing': {key: str(value) for key, value in values.items()},
    }


def main():
    print(json.dumps({'background_source': SOURCE, 'perturbation_source': SOUND_SOURCE,
                      'examples': [verify(data) for data in INITIAL_DATA]}, indent=2))


if __name__ == '__main__':
    main()
