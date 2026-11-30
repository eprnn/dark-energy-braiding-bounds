#!/usr/bin/env python3
"""
Card Q (Q protocol SHA256 6b5e077b) — Core Pure-Arb Math Engine & Pre-Classification Gate.

Implements:
  1. Arm A (DESI DR2 base_w-binned-3uniform analytic Eq. 13, s=0.02, z_i=(0.7, 1.4, 2.1, 10), w_4=-1):
     - Exact transition-clustered cell grid (<= 512 cells) on N in [-ln 3, 0].
     - Exact 5-basis linear decomposition 1 + w(z) = 1 + sum_{k=0}^3 w_k phi_k(z) - phi_4(z)
       and 25-digit certified Arb antiderivatives Phi_k(N) = int_N^0 phi_k(e^{-u}-1) du
       (cross-verified against monotone real-axis Riemann bounds).
     - Interval-certified phantom incidence (D_ph, D_cross, D_pos, uncertain-phase guard),
       log-scale-factor phantom duration Delta N_ph, episode topology, and phantom depth.
     - Exact pure-Arb analytic prior incidence enclosure on [-3, 1]^4 (no Monte Carlo).
  2. Arm B (Ormondroyd et al. 2503.17342 Flexknot N=2 and N=3):
     - Exact rational phase classifier (D_ph, D_cross, D_pos, zero uncertain-phase weight!),
       exact rational roots & directed-log duration Delta N_ph, exact episode topology
       (none, end_attached, strictly_interior, two_disjoint).
     - Exact closed-form piecewise-linear ln X(a) (Lean-proved cardQ_piecewise_linear_conservation).
  3. Unified Lean-backed theta = arctan(b_c) pure-Arb barrier exclusion & single E-independent
     C^1 compatibility witness certifiers for arbitrary (eps_b, D_b) cell tables (<= 512 cells).
  4. Mandatory Card Q §3.2 pre-classification regression suite (ZERO empirical rows touched).
"""

from __future__ import annotations

import json
import math
from decimal import Decimal, InvalidOperation
from fractions import Fraction
from typing import Dict, List, Optional, Tuple

from flint import acb, arb, ctx

# 36 decimal digits (~120 bits <= 256-bit cap); nested-weight accumulation uses separate 192-bit helper
ctx.dps = 36
MAX_CELLS = 512

# Agreed Card Q cliff-straddling ratio grids (§2.1)
R_GRID_U: List[Tuple[str, int, int]] = [("0.04", 1, 25), ("0.06", 3, 50), ("0.08", 2, 25)]
R_GRID_C1: List[Tuple[str, int, int]] = [("0.04", 1, 25), ("0.08", 2, 25), ("0.10", 1, 10)]
R_ARB: Dict[str, arb] = {
    "0.04": arb(1) / arb(25),
    "0.06": arb(3) / arb(50),
    "0.08": arb(2) / arb(25),
    "0.10": arb(1) / arb(10),
}
R_FLOAT: Dict[str, float] = {"0.04": 0.04, "0.06": 0.06, "0.08": 0.08, "0.10": 0.10}

N0_ARB = -arb(3).log()
LN3_ARB = arb(3).log()
PI_ARB = arb.pi()
NEG_PI_HALF_LO = arb(str((-PI_ARB / 2).lower()))
NEG_PI_FOURTH_LO = arb(str((-PI_ARB / 4).lower()))
POS_PI_FOURTH = PI_ARB / 4
ATAN2_ARB = arb(2).atan()
HALF_ARB = arb("0.5")
TWO_ARB = arb(2)
THREE_ARB = arb(3)
FOUR_ARB = arb(4)


# =============================================================================
# 1. Unified theta = arctan(b_c) Pure-Arb Exclusion & Compatibility Engine
# =============================================================================

def eval_G_only(eps_box: arb, D_box: arb, Rc_arb: arb, th: arb) -> arb:
    s = th.sin()
    c = th.cos()
    return HALF_ARB * (s ** 2) + abs(s) * c / Rc_arb - (1 + eps_box) * s * c - D_box * (c ** 2)


def eval_dG_dth(eps_box: arb, D_box: arb, Rc_arb: arb, th_box: arb) -> arb:
    s = th_box.sin()
    c = th_box.cos()
    c2 = (TWO_ARB * th_box).cos()
    if th_box > 0:
        sig = arb(1)
    elif th_box < 0:
        sig = arb(-1)
    else:
        sig = arb(-1).union(arb(1))
    return s * c + sig * c2 / Rc_arb - (1 + eps_box) * c2 + TWO_ARB * D_box * s * c


def certify_excl_from_cells(
    cell_nodes: List[Tuple[arb, arb, arb, arb]],
    eps_D_cells: List[Tuple[arb, arb]],
    Rc_arb: arb,
    cls: str,
) -> Tuple[bool, int]:
    """
    Certify Level E-Band exclusion on an arbitrary monotone cell grid (<= 512 cells)
    given precomputed exact cell enclosures `(eps_b, D_b)`.
    Backed by Lean `cardPAdd2_ode_barrier_chain` + `cardPAdd2_theta_exclusion_{U,C1}`.
    """
    M = len(cell_nodes)
    assert M <= MAX_CELLS and len(eps_D_cells) == M
    if cls == "U":
        th_curr = NEG_PI_HALF_LO
        target = ATAN2_ARB
    else:
        th_curr = NEG_PI_FOURTH_LO
        target = POS_PI_FOURTH

    pi_half_guard = PI_ARB / 2 - arb("0.005")
    eps_backoffs = (arb("1e-8"), arb("1e-5"), arb("1e-3"), arb("1e-2"), arb("5e-2"))
    max_k_sub = min(4, MAX_CELLS // M)
    steps = 0

    for j in range(M):
        _, _, hj, _ = cell_nodes[j]
        eps_b, D_b = eps_D_cells[j]
        # Subdivide cell using identical valid (eps_b, D_b) enclosure when th > -0.6 to kill exponential Euler lag
        # Strictly enforces total substeps <= M * max_k_sub <= MAX_CELLS (512).
        ks = 1 if (max_k_sub <= 1 or float(th_curr.upper()) < -0.6) else max_k_sub
        hs = hj / arb(ks)
        hs_box = arb(0).union(hs)
        for _ in range(ks):
            steps += 1
            G0 = eval_G_only(eps_b, D_b, Rc_arb, th_curr)
            m_cand = arb(str((G0 - arb("1e-8")).lower()))
            certified_step = False
            for bo in eps_backoffs:
                th_box = th_curr + m_cand * hs_box
                if not ((pi_half_guard - th_box) > 0):
                    m_cand = arb(str(((pi_half_guard - th_curr) / hs).lower()))
                    th_box = th_curr + m_cand * hs_box
                G_box = eval_G_only(eps_b, D_b, Rc_arb, th_box)
                if (G_box - m_cand) > 0:
                    certified_step = True
                    break
                m_cand = arb(str((G_box - bo).lower()))
            if not certified_step:
                return False, steps
            th_curr = arb(str((th_curr + m_cand * hs).lower()))
            if (th_curr - target) > 0:
                assert steps <= MAX_CELLS
                return True, steps
    assert steps <= MAX_CELLS
    return False, steps


def certify_compat_from_cells(
    cell_nodes: List[Tuple[arb, arb, arb, arb]],
    eps_D_cells: List[Tuple[arb, arb]],
    sub_eval_fn,
    Rc_arb: arb,
    Rc_f: float,
    cls: str,
    n_starts: int = 2,
) -> Tuple[bool, int]:
    """
    Certify a SINGLE E-independent C^1 witness b_c(a) = tan(Theta(ln a)) on an arbitrary
    monotone grid `cell_nodes` (<= 512 total cell evaluations including subdivisions).
    `sub_eval_fn(N_lo, N_hi)` returns exact `(eps_b, D_b)` on any subinterval `[N_lo, N_hi]`.
    """
    M = len(cell_nodes)
    assert M <= MAX_CELLS and len(eps_D_cells) == M
    th_lo_lim = -PI_ARB / 2 if cls == "U" else -POS_PI_FOURTH
    th_hi_lim = ATAN2_ARB if cls == "U" else POS_PI_FOURTH

    # Fast constant b_c = 0 check
    if all(D_b > 0 for _, D_b in eps_D_cells):
        return True, M

    eps_lo_f = [float(e.lower()) for e, _ in eps_D_cells]
    eps_hi_f = [float(e.upper()) for e, _ in eps_D_cells]
    D_lo_f = [float(d.lower()) for _, d in eps_D_cells]
    h_f_list = [float(c[2].mid()) for c in cell_nodes]

    def g_upper_cell(j_idx: int, th_val: float) -> float:
        s = math.sin(th_val)
        c = math.cos(th_val)
        sc = s * c
        e_worst = eps_lo_f[j_idx] if sc >= 0.0 else eps_hi_f[j_idx]
        return 0.5 * s * s + abs(s) * c / Rc_f - (1.0 + e_worst) * sc - D_lo_f[j_idx] * c * c

    hi_lim_f = math.atan(2.0) if cls == "U" else 0.25 * math.pi
    if cls == "U":
        try_starts = [
            (-0.5 * math.pi + 0.03, 0.06),
            (-0.5 * math.pi + 0.008, 0.018),
            (-0.5 * math.pi + 0.002, 0.006),
            (-0.5 * math.pi + 0.0005, 0.002),
        ][:n_starts]
    else:
        try_starts = [
            (-0.25 * math.pi + 0.015, 0.04),
            (-0.25 * math.pi + 0.004, 0.015),
            (-0.25 * math.pi + 0.001, 0.006),
            (-0.25 * math.pi + 0.0002, 0.002),
        ][:n_starts]

    for th0_f, margin in try_starts:
        th = th0_f
        s0 = g_upper_cell(0, th) + margin
        s_nodes = [s0]
        ok_f = True
        for j in range(M):
            hj_f = h_f_list[j]
            s1 = s0
            for _ in range(5):
                th1 = th + 0.5 * hj_f * (s0 + s1)
                if th1 >= hi_lim_f - 1e-4 or th1 <= -0.5 * math.pi:
                    ok_f = False
                    break
                g_r = g_upper_cell(j, th1) if j + 1 == M else max(g_upper_cell(j, th1), g_upper_cell(j + 1, th1))
                s1 = g_r + margin
            if not ok_f:
                break
            th = th + 0.5 * hj_f * (s0 + s1)
            if th >= hi_lim_f - 1e-4 or th <= -0.5 * math.pi:
                ok_f = False
                break
            s_nodes.append(s1)
            s0 = s1
        if not ok_f:
            continue

        s_arb = [arb(f"{sv:.12e}") for sv in s_nodes]
        th_curr = arb(f"{th0_f:.12e}")
        if not ((th_curr - th_lo_lim) > 0 and (th_hi_lim - th_curr) > 0):
            continue

        total_evals = 0
        ok_arb = True
        for j in range(M):
            Nj, Nj1, hj, _ = cell_nodes[j]
            s0, s1 = s_arb[j], s_arb[j + 1]
            stack = [(arb(0), arb(1), True)]
            while stack:
                t0, t1, is_root = stack.pop()
                total_evals += 1
                if total_evals > MAX_CELLS:
                    ok_arb = False
                    break
                t_box = t0.union(t1)
                tm = HALF_ARB * (t0 + t1)
                dt_box = t_box - tm
                if is_root:
                    eps_b, D_b = eps_D_cells[j]
                else:
                    eps_b, D_b = sub_eval_fn(Nj + hj * t0, Nj + hj * t1)
                th_m = th_curr + s0 * (hj * tm) + HALF_ARB * (s1 - s0) * hj * (tm ** 2)
                thp_m = s0 + (s1 - s0) * tm
                thp_box = s0 + (s1 - s0) * t_box
                th_sub = th_m + thp_box * hj * dt_box
                if not ((th_sub - th_lo_lim) > 0 and (th_hi_lim - th_sub) > 0):
                    ok_arb = False
                    break
                G_m = eval_G_only(eps_b, D_b, Rc_arb, th_m)
                dG_b = eval_dG_dth(eps_b, D_b, Rc_arb, th_sub)
                diff_mvt = (thp_m - G_m) + ((s1 - s0) - dG_b * thp_box * hj) * dt_box
                if diff_mvt > 0:
                    continue
                if float((thp_m - G_m).upper()) <= 0:
                    ok_arb = False
                    break
                stack.append((tm, t1, False))
                stack.append((t0, tm, False))
            if not ok_arb:
                break
            th_curr = th_curr + HALF_ARB * (s0 + s1) * hj
        if ok_arb:
            assert total_evals <= MAX_CELLS
            return True, total_evals

    return False, 0


# =============================================================================
# 2. Arm A: Smooth-Bin Eq. (13) Exact Basis Precomputation & Phase Classifier
# =============================================================================

Z_EDGES = (arb("0.7"), arb("1.4"), arb("2.1"), arb(10))
S_WIDTH = arb(1) / arb(50)  # s = 0.02 exactly


def logistic_S_point(z_val: arb, z_edge: arb) -> arb:
    """Exact S_s(z - z_edge) = (1 + tanh((z - z_edge)/s))/2 = 1/(1 + exp(-100*(z - z_edge)))."""
    u = arb(100) * (z_val - z_edge)
    if u >= 0:
        return arb(1) / (arb(1) + (-u).exp())
    elif u <= 0:
        eu = u.exp()
        return eu / (arb(1) + eu)
    else:
        # straddles 0: use exact monotonic evaluation from endpoints
        return (arb(1) + ((z_val - z_edge) / S_WIDTH).tanh()) / TWO_ARB


def logistic_S_interval(N_lo: arb, N_hi: arb, z_edge: arb) -> arb:
    """
    Exact range of S_s(e^{-N} - 1 - z_edge) for N in [N_lo, N_hi].
    Because z(N) = e^{-N} - 1 is strictly decreasing in N and S_s is strictly increasing in z,
    S_s(z(N)) is strictly decreasing in N! Zero wrapping!
    """
    z_lo = (-N_hi).exp() - 1
    z_hi = (-N_lo).exp() - 1
    return logistic_S_point(z_lo, z_edge).union(logistic_S_point(z_hi, z_edge))


def build_smooth_bin_grid(n_base: int = 48) -> dict:
    """
    Build a monotone transition-clustered grid on N in [-ln 3, 0] (with extra resolution
    near z = 0.7 and z = 1.4 where s = 0.02 transitions occur), precomputing exact 25-digit
    Arb basis integrals Phi_k(N_j) = int_{N_j}^0 phi_k(e^{-u} - 1) du, cross-checked against
    elementary monotone real-axis Riemann bounds!
    """
    N0_f = -math.log(3.0)
    raw_nodes_f = [N0_f * (1.0 - i / n_base) for i in range(n_base + 1)]
    # Cluster points around z = 0.7 and z = 1.4 (within +-0.06 in z)
    for zc in (0.7, 1.4):
        for dz in (-0.06, -0.03, -0.015, -0.005, 0.0, 0.005, 0.015, 0.03, 0.06):
            z_pt = zc + dz
            if 0.0 < z_pt < 2.0:
                raw_nodes_f.append(-math.log(1.0 + z_pt))
    # Sort and deduplicate nodes within 1e-4
    raw_nodes_f = sorted(raw_nodes_f)
    clean_f = [raw_nodes_f[0]]
    for x in raw_nodes_f[1:-1]:
        if x - clean_f[-1] > 2e-3 and raw_nodes_f[-1] - x > 2e-3:
            clean_f.append(x)
    clean_f.append(0.0)

    # Convert interior nodes to exact rationals/dyadics; exact endpoints -ln(3) and 0!
    nodes_arb: List[arb] = [N0_ARB]
    for x in clean_f[1:-1]:
        nodes_arb.append(arb(f"{x:.8f}"))
    nodes_arb.append(arb(0))
    M = len(nodes_arb) - 1
    assert M <= MAX_CELLS

    # Compute exact integrals I_i(N_j) = int_{N_j}^0 S_s(e^{-u} - 1 - z_i) du for i = 0,1,2 (z=0.7,1.4,2.1)
    # and rigorous bound for i = 3 (z=10: 0 <= S_4 <= exp(-800)).
    # Use acb.integral cell-by-cell from N_M=0 backwards AND cross-check with real monotone Riemann sum!
    I_node: List[List[arb]] = [[arb(0)] * (M + 1) for _ in range(4)]
    s_acb = acb(1) / acb(50)
    for idx_e in range(3):
        ze_arb = Z_EDGES[idx_e]
        ze_acb = acb(ze_arb)

        def make_integrand(ze_c):
            def fn(u, analytic):
                z = (-u).exp() - 1
                arg = acb(100) * (z - ze_c)
                if float(arg.real.mid()) >= 0.0:
                    return acb(1) / (acb(1) + (-arg).exp())
                ea = arg.exp()
                return ea / (acb(1) + ea)
            return fn

        fn_i = make_integrand(ze_acb)
        cum = arb(0)
        I_node[idx_e][M] = arb(0)
        for j in range(M - 1, -1, -1):
            Na, Nb = nodes_arb[j], nodes_arb[j + 1]
            seg = acb.integral(fn_i, acb(Na), acb(Nb), rel_tol=1e-22, abs_tol=1e-24).real
            # Elementary monotone real-axis Riemann cross-check (S_i is decreasing in u!)
            hi_r = logistic_S_point((-Na).exp() - 1, ze_arb) * (Nb - Na)
            lo_r = logistic_S_point((-Nb).exp() - 1, ze_arb) * (Nb - Na)
            riem = lo_r.union(hi_r)
            assert seg.overlaps(riem), f"acb.integral vs monotone Riemann mismatch at edge {idx_e} cell {j}"
            cum = cum + seg
            I_node[idx_e][j] = cum

    # Edge 3 (z_4 = 10): 0 <= S_4(z) <= exp(-800) on z in [0, 2]
    s4_max = arb(-800).exp()
    for j in range(M + 1):
        I_node[3][j] = arb(0).union((-nodes_arb[j]) * s4_max)

    # Basis integrals Phi_k(N_j) at every node (monotone decreasing in N!)
    # Phi_0 = (-N) - I_0, Phi_1 = I_0 - I_1, Phi_2 = I_1 - I_2, Phi_3 = I_2 - I_3, Phi_4 = I_3
    Phi_node: List[List[arb]] = [[arb(0)] * (M + 1) for _ in range(5)]
    for j in range(M + 1):
        Phi_node[0][j] = (-nodes_arb[j]) - I_node[0][j]
        Phi_node[1][j] = I_node[0][j] - I_node[1][j]
        Phi_node[2][j] = I_node[1][j] - I_node[2][j]
        Phi_node[3][j] = I_node[2][j] - I_node[3][j]
        Phi_node[4][j] = I_node[3][j]

    # Precompute cell geometry + exact monotonic step ranges S_cell[0..3] and I_cell[0..3] (ZERO dependency!)
    cell_nodes: List[Tuple[arb, arb, arb, arb]] = []
    cell_geom: List[dict] = []
    for j in range(M):
        Nj, Nj1 = nodes_arb[j], nodes_arb[j + 1]
        hj = Nj1 - Nj
        N_cell = Nj.union(Nj1)
        a_box = N_cell.exp()
        a_inv3 = a_box ** (-3)
        a_inv4 = a_box ** (-4)

        # Exact monotonic range of S_i on [Nj, Nj1] (each S_i appears ONCE in Form 2!)
        S_cell = [logistic_S_interval(Nj, Nj1, Z_EDGES[i]) for i in range(3)]
        S_cell.append(arb(0).union(s4_max))

        # Exact pure-Arb outward-rounded clamp to [0, 1] (zero float casts!)
        def _clamp01(x: arb) -> arb:
            lo = arb(x.lower())
            hi = arb(x.upper())
            lo_c = arb(0) if not (lo >= 0) else lo
            hi_c = arb(1) if not (hi <= 1) else hi
            return lo_c.union(hi_c)

        # Tight range of nonnegative plateau basis phi_k on [Nj, Nj1] (Form 1: zero wrapping on plateaus!)
        phi_cell = [
            _clamp01(arb(1) - S_cell[0]),
            _clamp01(S_cell[0] - S_cell[1]),
            _clamp01(S_cell[1] - S_cell[2]),
            _clamp01(S_cell[2] - S_cell[3]),
        ]

        # Exact monotonic range of I_i(N) and Phi_k(N) on [Nj, Nj1]
        I_cell = [I_node[i][j + 1].union(I_node[i][j]) for i in range(4)]
        Phi_cell = [Phi_node[k][j + 1].union(Phi_node[k][j]) for k in range(4)]

        cell_nodes.append((Nj, Nj1, hj, arb(0).union(hj)))
        cell_geom.append({
            "Nj": Nj, "Nj1": Nj1, "hj": hj, "N_cell": N_cell,
            "a_box": a_box, "a_inv3": a_inv3, "a_inv4": a_inv4,
            "S": S_cell, "I": I_cell, "phi": phi_cell, "Phi": Phi_cell,
        })

    return {"M": M, "nodes": nodes_arb, "cell_nodes": cell_nodes, "cell_geom": cell_geom}


def eval_smooth_bin_sub(
    N_lo: arb, N_hi: arb, Om_bc: arb, Om_de: arb, U0: arb, w_bins: Tuple[arb, arb, arb, arb]
) -> Tuple[arb, arb]:
    """Exact Level E-Band enclosure of (eps, D_exact) for Arm A on an arbitrary subinterval [N_lo, N_hi]."""
    N_box = N_lo.union(N_hi)
    a_box = N_box.exp()
    a_inv3 = a_box ** (-3)
    a_inv4 = a_box ** (-4)
    s4_max = arb(-800).exp()
    S_c = [logistic_S_interval(N_lo, N_hi, Z_EDGES[i]) for i in range(3)] + [arb(0).union(s4_max)]
    w0, w1, w2, w3 = w_bins
    dw0, dw1, dw2, dw3 = w1 - w0, w2 - w1, w3 - w2, arb(-1) - w3
    one_p_w = (arb(1) + w0) + dw0 * S_c[0] + dw1 * S_c[1] + dw2 * S_c[2] + dw3 * S_c[3]

    I_c = []
    for idx_e in range(3):
        ze_c = acb(Z_EDGES[idx_e])
        def make_fn(zc):
            def fn(u, analytic):
                z = (-u).exp() - 1
                arg = acb(100) * (z - zc)
                if float(arg.real.mid()) >= 0.0:
                    return acb(1) / (acb(1) + (-arg).exp())
                ea = arg.exp()
                return ea / (acb(1) + ea)
            return fn
        f_i = make_fn(ze_c)
        i_hi = acb.integral(f_i, acb(N_hi), acb(0), rel_tol=1e-16, abs_tol=1e-18).real
        i_lo = i_hi + acb.integral(f_i, acb(N_lo), acb(N_hi), rel_tol=1e-16, abs_tol=1e-18).real
        I_c.append(i_hi.union(i_lo))
    I_c.append(arb(0).union((-N_lo) * s4_max))

    lnX = THREE_ARB * (-(arb(1) + w0) * N_box + dw0 * I_c[0] + dw1 * I_c[1] + dw2 * I_c[2] + dw3 * I_c[3])
    X_box = lnX.exp()
    E2_lo = (Om_bc + U0) * a_inv3 + Om_de * X_box
    if U0 == 0:
        E2_box = E2_lo
        aE2p_box = -THREE_ARB * Om_bc * a_inv3 - THREE_ARB * Om_de * X_box * one_p_w
    else:
        E2_hi = Om_bc * a_inv3 + U0 * a_inv4 + Om_de * X_box
        E2_box = E2_lo.union(E2_hi)
        aE2p_lo = -THREE_ARB * Om_bc * a_inv3 - FOUR_ARB * U0 * a_inv4 - THREE_ARB * Om_de * X_box * one_p_w
        aE2p_hi = -THREE_ARB * Om_bc * a_inv3 - THREE_ARB * U0 * a_inv3 - THREE_ARB * Om_de * X_box * one_p_w
        aE2p_box = aE2p_lo.union(aE2p_hi)
    return aE2p_box / (TWO_ARB * E2_box), (THREE_ARB * Om_de * X_box * one_p_w) / E2_box


def eval_smooth_bin_grid_cells(
    grid: dict, Om_bc: arb, Om_de: arb, U0: arb, w_bins: Tuple[arb, arb, arb, arb]
) -> List[Tuple[arb, arb]]:
    """Fast pure-Arb evaluation of (eps_b, D_b) on every precomputed Arm A cell (dependency-free!)."""
    w0, w1, w2, w3 = w_bins
    u0_w = arb(1) + w0
    dw0, dw1, dw2, dw3 = w1 - w0, w2 - w1, w3 - w2, arb(-1) - w3
    out = []
    for c in grid["cell_geom"]:
        S_c = c["S"]
        I_c = c["I"]
        one_p_w = u0_w + dw0 * S_c[0] + dw1 * S_c[1] + dw2 * S_c[2] + dw3 * S_c[3]
        lnX = THREE_ARB * (-u0_w * c["N_cell"] + dw0 * I_c[0] + dw1 * I_c[1] + dw2 * I_c[2] + dw3 * I_c[3])
        X_box = lnX.exp()
        a_inv3, a_inv4 = c["a_inv3"], c["a_inv4"]
        E2_lo = (Om_bc + U0) * a_inv3 + Om_de * X_box
        if U0 == 0:
            E2_box = E2_lo
            aE2p_box = -THREE_ARB * Om_bc * a_inv3 - THREE_ARB * Om_de * X_box * one_p_w
        else:
            E2_hi = Om_bc * a_inv3 + U0 * a_inv4 + Om_de * X_box
            E2_box = E2_lo.union(E2_hi)
            aE2p_lo = -THREE_ARB * Om_bc * a_inv3 - FOUR_ARB * U0 * a_inv4 - THREE_ARB * Om_de * X_box * one_p_w
            aE2p_hi = -THREE_ARB * Om_bc * a_inv3 - THREE_ARB * U0 * a_inv3 - THREE_ARB * Om_de * X_box * one_p_w
            aE2p_box = aE2p_lo.union(aE2p_hi)
        out.append((aE2p_box / (TWO_ARB * E2_box), (THREE_ARB * Om_de * X_box * one_p_w) / E2_box))
    return out


def classify_smooth_bin_phase_arb(grid: dict, w_bins: Tuple[arb, arb, arb, arb]) -> dict:
    """
    Interval-certified nonmonotone phase, duration Delta N_ph, and episode topology for Arm A.
    Uses dependency-free accumulating step form 1+w = (1+w0) + sum (w_i - w_{i-1})*S_i.
    """
    w0, w1, w2, w3 = w_bins
    u0_w = arb(1) + w0
    dw0, dw1, dw2, dw3 = w1 - w0, w2 - w1, w3 - w2, arb(-1) - w3
    s4_max = arb(-800).exp()
    any_neg = False
    any_pos = False
    all_pos = True
    all_nonneg = True
    dur_lo = arb(0)
    dur_hi = arb(0)
    cell_signs = []

    for c in grid["cell_geom"]:
        S_c = c["S"]
        u = u0_w + dw0 * S_c[0] + dw1 * S_c[1] + dw2 * S_c[2] + dw3 * S_c[3]
        if u < 0:
            any_neg = True
            all_pos = False
            all_nonneg = False
            dur_lo = dur_lo + c["hj"]
            dur_hi = dur_hi + c["hj"]
            cell_signs.append(-1)
        elif u > 0:
            any_pos = True
            cell_signs.append(1)
        else:
            all_pos = False
            Nj, hj = c["Nj"], c["hj"]
            sub_neg = False
            sub_pos = False
            sub_nonneg = True
            nsub = 16
            for k in range(nsub):
                Na = Nj + hj * arb(k) / arb(nsub)
                Nb = Nj + hj * arb(k + 1) / arb(nsub)
                S_s = [logistic_S_interval(Na, Nb, Z_EDGES[i]) for i in range(3)] + [arb(0).union(s4_max)]
                us = u0_w + dw0 * S_s[0] + dw1 * S_s[1] + dw2 * S_s[2] + dw3 * S_s[3]
                dh = Nb - Na
                if us < 0:
                    sub_neg = True
                    sub_nonneg = False
                    dur_lo = dur_lo + dh
                    dur_hi = dur_hi + dh
                elif us > 0:
                    sub_pos = True
                else:
                    sub_nonneg = False
                    dur_hi = dur_hi + dh
            if sub_neg:
                any_neg = True
            if sub_pos:
                any_pos = True
            if not sub_nonneg:
                all_nonneg = False
            cell_signs.append(-1 if (sub_neg and not sub_pos) else (1 if (sub_pos and not sub_neg) else 0))

    def eval_u_pt(z_pt: arb) -> arb:
        S_p = [logistic_S_point(z_pt, Z_EDGES[i]) for i in range(3)] + [arb(0).union(s4_max)]
        return u0_w + dw0 * S_p[0] + dw1 * S_p[1] + dw2 * S_p[2] + dw3 * S_p[3]

    u_left = eval_u_pt(arb(2))
    u_right = eval_u_pt(arb(0))

    if any_neg:
        ph_status = "ph_def"
    elif all_nonneg:
        ph_status = "nonph_def"
    else:
        ph_status = "uncertain"

    pos_status = "pos_def" if all_pos else ("nonpos_def" if any_neg else "uncertain")
    cross_status = "cross_def" if (any_neg and any_pos) else ("noncross_def" if (all_nonneg or not any_pos and all(s == -1 for s in cell_signs)) else "uncertain")

    # Topology classification for definite phantom rows
    if ph_status != "ph_def":
        topo = "none" if ph_status == "nonph_def" else "uncertain"
    else:
        if u_left > 0 and u_right > 0:
            topo = "strictly_interior"
        elif u_left < 0 and u_right < 0 and any_pos:
            topo = "two_disjoint"
        elif u_left < 0 or u_right < 0:
            topo = "end_attached"
        else:
            topo = "uncertain"

    return {
        "ph_status": ph_status,
        "pos_status": pos_status,
        "cross_status": cross_status,
        "topology": topo,
        "dur_lo": float(dur_lo.lower()),
        "dur_hi": float(dur_hi.upper()),
    }


def certify_armA_prior_incidence_arb() -> Tuple[float, float]:
    """
    Exact analytic pure-Arb enclosure of Arm A prior phantom incidence for
    w_0, w_1, w_2, w_3 i.i.d. uniform on [-3, 1], w_4 = -1 on z in [0, 2].
    Zero Monte Carlo!
    - If min(w_0, w_1, w_2) < -1 - eps_tail, then 1 + w(z) < 0 at z in {0.35, 1.05, 1.75}:
      exact probability >= 1 - ((2 + eps_tail)/4)^3.
    - If min(w_0, w_1, w_2) > -1 + eps_tail_hi, then 1 + w(z) > 0 on all [0, 2]:
      exact probability <= 1 - ((2 - eps_tail_hi)/4)^3.
    """
    s4_max = arb(-800).exp()
    # Check bin centers z = 0.35, 1.05, 1.75: max leakage from neighboring bins when w_j in [-3, 1] (|w_j| <= 3)
    leak_center = arb(0)
    for zc, idx in ((arb("0.35"), 0), (arb("1.05"), 1), (arb("1.75"), 2)):
        S_p = [logistic_S_point(zc, Z_EDGES[i]) for i in range(3)] + [arb(0).union(s4_max)]
        phi = [1 - S_p[0], S_p[0] - S_p[1], S_p[1] - S_p[2], S_p[2] - S_p[3], S_p[3]]
        # 1 + w(zc) = (1 + w_idx)*phi[idx] + sum_{k!=idx} (1 + w_k)*phi[k] (since sum phi_k = 1 and 1+w_4 = 0)
        # Wait: exact check sum_{k=0}^4 phi_k = 1, and w_k <= 1 => 1 + w_k <= 2!
        other_max = sum(TWO_ARB * phi[k] for k in range(4) if k != idx)
        eps_needed = other_max / phi[idx]
        if float(eps_needed.upper()) > float(leak_center.upper()):
            leak_center = eps_needed
    # Lower bound on prior phantom prob: at least one of w_0, w_1, w_2 < -1 - leak_center
    p_nonph_hi = ((TWO_ARB + leak_center) / FOUR_ARB) ** 3
    p_ph_lo = arb(1) - p_nonph_hi

    # Upper bound on prior phantom prob: if w_0, w_1, w_2 > -1 + eps_hi, then on ALL z in [0, 2],
    # since phi_0 + phi_1 + phi_2 = 1 - S_3 >= 1 - S_3(2.0), and 1 + w_3 >= -2,
    # 1 + w(z) >= eps_hi * (1 - S_3(2.0)) - 2 * S_3(2.0) > 0 whenever eps_hi > 2*S_3(2.0)/(1 - S_3(2.0))!
    S3_max = logistic_S_point(arb(2), Z_EDGES[2])
    eps_hi = TWO_ARB * S3_max / (arb(1) - S3_max)
    p_nonph_lo = ((TWO_ARB - eps_hi) / FOUR_ARB) ** 3
    p_ph_hi = arb(1) - p_nonph_lo
    return float(p_ph_lo.lower()), float(p_ph_hi.upper())


# =============================================================================
# 3. Arm B: Exact Piecewise-Linear Flexknot N=2 and N=3 Math & Phase Classifier
# =============================================================================

def classify_flexknot_phase_exact(
    w_n: Fraction, w_0: Fraction, a_1: Optional[Fraction] = None, w_1: Optional[Fraction] = None
) -> dict:
    """
    100% EXACT rational phase, crossing, duration Delta N_ph (directed Arb log), and topology
    for piecewise-linear w(a) on a in [1/3, 1]. Zero uncertain-phase weight!
    """
    third = Fraction(1, 3)
    one = Fraction(1, 1)

    if a_1 is None or w_1 is None:
        # N = 2: linear from (0, w_n) to (1, w_0)
        u_L = one + w_n + (w_0 - w_n) * third
        u_R = one + w_0
        segs = [(third, one, u_L, u_R)]
    else:
        assert Fraction(0) < a_1 < one
        if a_1 <= third:
            # Only right segment [a_1, 1] intersects [1/3, 1]
            slope_R = (w_0 - w_1) / (one - a_1)
            u_L = one + w_1 + slope_R * (third - a_1)
            u_R = one + w_0
            segs = [(third, one, u_L, u_R)]
        else:
            # Two segments: [1/3, a_1] (left branch) and [a_1, 1] (right branch)
            slope_L = (w_1 - w_n) / a_1
            u_L = one + w_n + slope_L * third
            u_M = one + w_1
            u_R = one + w_0
            segs = [(third, a_1, u_L, u_M), (a_1, one, u_M, u_R)]

    any_neg = False
    any_pos = False
    all_pos = True
    dur_arb = arb(0)

    def frac_arb(q: Fraction) -> arb:
        return arb(q.numerator) / arb(q.denominator)

    for p, q, up, uq in segs:
        if up < 0 or uq < 0:
            any_neg = True
        if up > 0 or uq > 0:
            any_pos = True
        if up <= 0 or uq <= 0:
            all_pos = False
        # Exact phantom subinterval on [p, q]
        if up <= 0 and uq <= 0:
            if up < 0 or uq < 0:
                dur_arb = dur_arb + (frac_arb(q) / frac_arb(p)).log()
        elif up >= 0 and uq >= 0:
            pass
        elif up < 0 and uq > 0:
            r = p + (q - p) * (-up) / (uq - up)
            dur_arb = dur_arb + (frac_arb(r) / frac_arb(p)).log()
        else:  # up > 0 and uq < 0
            r = p + (q - p) * up / (up - uq)
            dur_arb = dur_arb + (frac_arb(q) / frac_arb(r)).log()

    u_left = segs[0][2]
    u_right = segs[-1][3]
    if not any_neg:
        topo = "none"
    elif u_left >= 0 and u_right >= 0:
        topo = "strictly_interior"
    elif u_left < 0 and u_right < 0 and any_pos:
        topo = "two_disjoint"
    else:
        topo = "end_attached"

    return {
        "is_ph": any_neg,
        "is_cross": any_neg and any_pos,
        "is_pos": all_pos,
        "topology": topo,
        "dur_lo": float(dur_arb.lower()),
        "dur_hi": float(dur_arb.upper()),
    }


def _clamp01_arb(x: arb) -> arb:
    lo = arb(x.lower())
    hi = arb(x.upper())
    lo_c = arb(0) if not (lo >= 0) else lo
    hi_c = arb(1) if not (hi <= 1) else hi
    return lo_c.union(hi_c)


def _phi_L_pt(r: arb) -> arb:
    """Strictly decreasing nonnegative function phi_L(r) = -ln(r) - (1 - r) on r in (0, 1]."""
    if r >= 1:
        return arb(0)
    d = arb(1) - r
    if d < arb("1e-3"):
        # -ln(1-d) - d = sum_{k=2}^8 d^k / k + [0, 2 d^9]
        s = arb(0)
        dk = d * d
        for k in range(2, 9):
            s = s + dk / arb(k)
            dk = dk * d
        return s + arb(0).union(TWO_ARB * dk)
    return (-r.log()) - d


def _psi_10_pt(y: arb) -> Tuple[arb, arb]:
    """
    Strictly decreasing nonnegative weights on y in (0, 1]:
      psi_1(y) = -ln(y)/(1-y) - 1,   psi_0(y) = 1 + y*ln(y)/(1-y),
      satisfying psi_1(y) + psi_0(y) = -ln(y), psi_1(1) = psi_0(1) = 0.
    Zero singularity as y -> 1^-!
    """
    d = arb(1) - y
    if not (d > 0):
        return arb(0), arb(0)
    if d < arb("1e-3"):
        s1 = arb(0)
        s0 = arb(0)
        dk = d
        for k in range(1, 9):
            s1 = s1 + dk / arb(k + 1)
            s0 = s0 + dk / arb(k * (k + 1))
            dk = dk * d
        rem = arb(0).union(TWO_ARB * dk)
        return s1 + rem, s0 + rem
    lny = y.log()
    p1 = (-lny) / d - arb(1)
    p0 = arb(1) + (y * lny) / d
    return p1, p0


def _c10_right_pt(a: arb, y: arb) -> Tuple[arb, arb]:
    """
    Exact barycentric integral weights on [a, 1] for knot y <= a <= 1:
      c_1(a, y) = (-ln(a) - (1-a)) / (1-y),   c_0(a, y) = ((1-a) + y*ln(a)) / (1-y),
      with c_1 + c_0 = -ln(a), dc1/da <= 0, dc1/dy >= 0, dc0/da <= 0, dc0/dy <= 0.
    """
    if a >= 1:
        return arb(0), arb(0)
    dy = arb(1) - y
    if not (dy > 0):
        return arb(0), arb(0)
    da = arb(1) - a
    if dy < arb("1e-3"):
        # Since y <= a <= 1, da <= dy < 1e-3; write ratio s = da / dy in [0, 1]
        # c_1 = phi_L(a) / dy = (da/dy) * sum_{k=2}^8 da^{k-1}/k
        s = _clamp01_arb(da / dy)
        c1 = arb(0)
        dk = da
        for k in range(2, 9):
            c1 = c1 + dk / arb(k)
            dk = dk * da
        c1 = s * (c1 + arb(0).union(TWO_ARB * dk))
        lna_neg = -a.log()
        c0 = lna_neg - c1
        if not (c0 >= 0):
            c0 = arb(0).union(c0)
        return c1, c0
    phi = _phi_L_pt(a)
    c1 = phi / dy
    c0 = (da + y * a.log()) / dy
    return c1, c0


def eval_flexknot_eps_D_Nbox(
    N_lo: arb,
    N_hi: arb,
    Om_m: arb,
    w_n: arb,
    w_0: arb,
    a_1: Optional[arb] = None,
    w_1: Optional[arb] = None,
) -> Tuple[arb, arb]:
    """
    Zero-singularity barycentric closed-form Arb enclosure of (eps, D_exact) on [N_lo, N_hi]
    for Arm B Flexknot N=2 or N=3 (eliminates 1/(1-a_1) and 1/a_1 interval wrapping!).
    Backed by Lean theorem `cardQ_piecewise_linear_conservation`.
    """
    a_lo = N_lo.exp()
    a_hi = N_hi.exp()
    a_box = a_lo.union(a_hi)
    a_inv3 = a_box ** (-3)
    Om_de = arb(1) - Om_m
    un = arb(1) + w_n
    u0 = arb(1) + w_0

    if a_1 is None or w_1 is None:
        # N = 2 barycentric: 1+w(a) = (1-a)(1+w_n) + a(1+w_0); zero w_n cancellation!
        one_p_w = (arb(1) - a_box) * un + a_box * u0
        phi_box = _phi_L_pt(a_hi).union(_phi_L_pt(a_lo))
        lnX = THREE_ARB * (un * phi_box + u0 * (arb(1) - a_box))
    else:
        u1 = arb(1) + w_1
        y_lo = arb(a_1.lower())
        y_hi = arb(a_1.upper())
        # Clamp knot endpoints into [0, 1] safely
        if not (y_lo >= 0):
            y_lo = arb(0)
        if not (y_hi <= 1):
            y_hi = arb(1)

        def eval_right(al: arb, ah: arb, yl: arb, yh: arb) -> Tuple[arb, arb]:
            # Valid for yl <= yh <= al <= ah <= 1
            if not (yh < 1):
                t_R = arb(0).union(arb(1))
            else:
                # t_R = (a - y)/(1 - y) is increasing in a and decreasing in y!
                t_lo = _clamp01_arb((al - yh) / (arb(1) - yh))
                t_hi = _clamp01_arb((ah - yl) / (arb(1) - yl))
                t_R = t_lo.union(t_hi)
            opw = (arb(1) - t_R) * u1 + t_R * u0
            # Exact monotone bounds on c_1(a, y) and c_0(a, y) (both >= 0)!
            c1_lo, _ = _c10_right_pt(ah, yl)
            c1_hi, _ = _c10_right_pt(al, yh)
            _, c0_lo = _c10_right_pt(ah, yh)
            _, c0_hi = _c10_right_pt(al, yl)
            c1_b = c1_lo.union(c1_hi)
            c0_b = c0_lo.union(c0_hi)
            return opw, THREE_ARB * (u1 * c1_b + u0 * c0_b)

        def eval_left(al: arb, ah: arb, yl: arb, yh: arb) -> Tuple[arb, arb]:
            # Valid for 0 < al <= ah <= yl <= yh <= 1 (here al >= 1/3 so yl >= 1/3!)
            r_lo = _clamp01_arb(al / yh)
            r_hi = _clamp01_arb(ah / yl)
            r_b = r_lo.union(r_hi)
            opw = (arb(1) - r_b) * un + r_b * u1
            p1_hi, p0_hi = _psi_10_pt(yl)
            p1_lo, p0_lo = _psi_10_pt(yh)
            psi1_b = p1_lo.union(p1_hi)
            psi0_b = p0_lo.union(p0_hi)
            phi_b = _phi_L_pt(r_hi).union(_phi_L_pt(r_lo))
            lnX_val = THREE_ARB * (un * phi_b + u1 * ((arb(1) - r_b) + psi1_b) + u0 * psi0_b)
            return opw, lnX_val

        if (a_lo - y_hi) >= 0:
            one_p_w, lnX = eval_right(a_lo, a_hi, y_lo, y_hi)
        elif (y_lo - a_hi) >= 0:
            one_p_w, lnX = eval_left(a_lo, a_hi, y_lo, y_hi)
        else:
            # Box straddles knot: split knot-interval & cell cleanly into left-regime & right-regime hulls!
            # Right regime has y <= a with a in [al_r, a_hi], y in [y_lo, yh_r]
            al_r = a_lo if (a_lo - y_lo) >= 0 else y_lo
            yh_r = y_hi if (a_hi - y_hi) >= 0 else a_hi
            t_hi_r = arb(1) if not (y_lo < 1) else _clamp01_arb((a_hi - y_lo) / (arb(1) - y_lo))
            t_R_s = arb(0).union(t_hi_r)
            opw_R = (arb(1) - t_R_s) * u1 + t_R_s * u0
            p1_max, _ = _psi_10_pt(y_lo)
            c1_lo_r, _ = _c10_right_pt(a_hi, y_lo)
            _, c0_lo_r = _c10_right_pt(a_hi, yh_r)
            _, c0_hi_r = _c10_right_pt(al_r, y_lo)
            if yh_r < arb("0.999"):
                c1_alt = _phi_L_pt(al_r) / (arb(1) - yh_r)
                c1_hi_r = c1_alt if (p1_max - c1_alt) >= 0 else p1_max
            else:
                c1_hi_r = p1_max
            lnX_R = THREE_ARB * (u1 * c1_lo_r.union(c1_hi_r) + u0 * c0_lo_r.union(c0_hi_r))

            # Left regime has a in [a_lo, min(a_hi, y_hi)], y in [max(y_lo, a_lo), y_hi]
            yl_l = y_lo if (y_lo - a_lo) >= 0 else a_lo
            ah_l = a_hi if (y_hi - a_hi) >= 0 else y_hi
            r_lo_l = _clamp01_arb(a_lo / y_hi)
            r_hi_l = _clamp01_arb(ah_l / yl_l)
            r_b_l = r_lo_l.union(r_hi_l)
            opw_L = (arb(1) - r_b_l) * un + r_b_l * u1
            p1_h, p0_h = _psi_10_pt(yl_l)
            p1_l, p0_l = _psi_10_pt(y_hi)
            phi_b_l = _phi_L_pt(r_hi_l).union(_phi_L_pt(r_lo_l))
            lnX_L = THREE_ARB * (un * phi_b_l + u1 * ((arb(1) - r_b_l) + p1_l.union(p1_h)) + u0 * p0_l.union(p0_h))

            one_p_w = opw_L.union(opw_R)
            lnX = lnX_L.union(lnX_R)

    X_box = lnX.exp()
    E2_box = Om_m * a_inv3 + Om_de * X_box
    aE2p_box = -THREE_ARB * Om_m * a_inv3 - THREE_ARB * Om_de * X_box * one_p_w
    return aE2p_box / (TWO_ARB * E2_box), (THREE_ARB * Om_de * X_box * one_p_w) / E2_box


def build_uniform_N_grid(M: int) -> List[Tuple[arb, arb, arb, arb]]:
    assert M <= MAX_CELLS
    h = (-N0_ARB) / arb(M)
    out = []
    for j in range(M):
        Nj = N0_ARB + h * j
        Nj1 = N0_ARB + h * (j + 1) if j + 1 < M else arb(0)
        hj = Nj1 - Nj
        out.append((Nj, Nj1, hj, arb(0).union(hj)))
    return out


# =============================================================================
# 4. Mandatory Card Q §3.2 Pre-Classification Regressions (ZERO empirical rows!)
# =============================================================================

def parse_strict_row_test(lines: List[str], req_cols: List[str]) -> List[dict]:
    header = None
    idx = {}
    rows = []
    for lineno, raw in enumerate(lines, 1):
        s = raw.strip()
        if not s:
            continue
        if s.startswith("#"):
            if header is None:
                cand = s.lstrip("#").strip().split()
                if all(c in cand for c in req_cols):
                    header = cand
                    idx = {c: cand.index(c) for c in req_cols}
            continue
        if header is None:
            raise ValueError(f"line {lineno}: data before header")
        toks = s.split()
        if len(toks) != len(header):
            raise ValueError(f"line {lineno}: width mismatch")
        row = {}
        for c in req_cols:
            try:
                d = Decimal(toks[idx[c]])
            except InvalidOperation as e:
                raise ValueError(f"line {lineno}: bad decimal {c}") from e
            if not d.is_finite():
                raise ValueError(f"line {lineno}: non-finite {c}")
            row[c] = d
        if row["weight"] <= 0:
            raise ValueError(f"line {lineno}: non-positive weight")
        rows.append(row)
    return rows


def run_card_q_preclassification_regressions(smooth_grid: dict) -> dict:
    """Runs ALL §3.2 pre-classification regression tests (strictly outcome-free!)."""
    rep: Dict[str, object] = {}

    # (a) Malformed row / weight rejection
    req = ["weight", "ombh2", "omch2", "H0", "omegal", "w_bin_0", "w_bin_1", "w_bin_2", "w_bin_3"]
    hdr = "# " + " ".join(req) + "\n"
    for bad_line, name in [
        ("0 0.022 0.12 67 0.69 -0.8 -0.9 -1.1 -1.0\n", "zero_w"),
        ("-1 0.022 0.12 67 0.69 -0.8 -0.9 -1.1 -1.0\n", "neg_w"),
        ("1 NaN 0.12 67 0.69 -0.8 -0.9 -1.1 -1.0\n", "nan_c"),
        ("1 0.022 0.12 67 0.69 -0.8 -0.9\n", "short"),
    ]:
        rejected = False
        try:
            parse_strict_row_test((hdr + bad_line).splitlines(), req)
        except ValueError:
            rejected = True
        assert rejected, f"Parser failed to reject {name}"
    rep["parser_rejections"] = "4/4 PASS"

    # (b) Exact archived B1 (0.32) with EXACT w0 = -0.750, wa = -0.86 (per Astra 1378 audit!)
    # Note: CPL w(a) = w0 + wa*(1-a) = (w0+wa) + (-wa)*a is IDENTICAL to Flexknot N=2 with w_n = w0+wa, w_0 = w0!
    b1_wn = arb("-0.750") + arb("-0.86")
    b1_w0 = arb("-0.750")
    grid128 = build_uniform_N_grid(128)
    grid256 = build_uniform_N_grid(256)
    b1_cells128 = [eval_flexknot_eps_D_Nbox(c[0], c[1], arb("0.32"), b1_wn, b1_w0) for c in grid128]
    b1_cells256 = [eval_flexknot_eps_D_Nbox(c[0], c[1], arb("0.32"), b1_wn, b1_w0) for c in grid256]

    ex_u04, c_u04 = certify_excl_from_cells(grid128, b1_cells128, R_ARB["0.04"], "U")
    ex_u06, c_u06 = certify_excl_from_cells(grid256, b1_cells256, R_ARB["0.06"], "U")
    cm_u08, c_u08 = certify_compat_from_cells(
        grid128, b1_cells128,
        lambda a, b: eval_flexknot_eps_D_Nbox(a, b, arb("0.32"), b1_wn, b1_w0),
        R_ARB["0.08"], 0.08, "U", n_starts=3,
    )
    ex_c10, c_c10 = certify_excl_from_cells(grid256, b1_cells256, R_ARB["0.10"], "C1")
    assert ex_u04 and ex_u06 and cm_u08 and ex_c10

    # B1 (0.30) fixed-E(a) (Om_ref = 0.32, dust = 0.30) compat in C1 at 0.04
    def eval_b1_030_fixedE(N_lo: arb, N_hi: arb) -> Tuple[arb, arb]:
        N_b = N_lo.union(N_hi)
        a_b = N_b.exp()
        a_i3 = a_b ** (-3)
        beta = b1_w0 - b1_wn
        opw = arb(1) + b1_wn + beta * a_b
        X_b = (-THREE_ARB * (arb(1) + b1_wn) * N_b - THREE_ARB * beta * (a_b - 1)).exp()
        E2_b = arb("0.32") * a_i3 + arb("0.68") * X_b
        aE2p_b = -THREE_ARB * arb("0.32") * a_i3 - THREE_ARB * arb("0.68") * X_b * opw
        D_b = (THREE_ARB * arb("0.02") * a_i3 + THREE_ARB * arb("0.68") * X_b * opw) / E2_b
        return aE2p_b / (TWO_ARB * E2_b), D_b

    grid32 = build_uniform_N_grid(32)
    b30_cells = [eval_b1_030_fixedE(c[0], c[1]) for c in grid32]
    cm_b30, c_b30 = certify_compat_from_cells(grid32, b30_cells, eval_b1_030_fixedE, R_ARB["0.04"], 0.04, "C1")
    assert cm_b30

    rep["B1_exact_w0_m0p750"] = {
        "U_0.04_excl": [ex_u04, c_u04],
        "U_0.06_excl": [ex_u06, c_u06],
        "U_0.08_regular_compat": [cm_u08, c_u08],
        "C1_0.10_excl": [ex_c10, c_c10],
        "B1_030_fixedE_C1_0.04_compat": [cm_b30, c_b30],
    }

    # (c) Synthetic nonmonotone STRICTLY-INTERIOR phantom dip fixtures (BOTH endpoints 1+w > 0!)
    # Arm A smooth-bin interior dip: w0=-0.70, w1=-1.45, w2=-0.70, w3=-0.70 (phantom ONLY in z in [0.7, 1.4]!)
    sb_dip_w = (arb("-0.70"), arb("-1.45"), arb("-0.70"), arb("-0.70"))
    sb_dip_ph = classify_smooth_bin_phase_arb(smooth_grid, sb_dip_w)
    assert sb_dip_ph["ph_status"] == "ph_def" and sb_dip_ph["cross_status"] == "cross_def"
    assert sb_dip_ph["topology"] == "strictly_interior"
    # True log duration of z in [0.7, 1.4] is ln(2.4 / 1.7) ≈ 0.34484
    expected_sb_dur = math.log(2.4 / 1.7)
    assert sb_dip_ph["dur_lo"] <= expected_sb_dur + 0.02 and sb_dip_ph["dur_hi"] >= expected_sb_dur - 0.02
    sb_dip_cells = eval_smooth_bin_grid_cells(smooth_grid, arb("0.31"), arb("0.689"), arb("0.001"), sb_dip_w)
    sb_dip_ex04, sb_dip_c04 = certify_excl_from_cells(smooth_grid["cell_nodes"], sb_dip_cells, R_ARB["0.04"], "U")
    assert sb_dip_ex04

    # Arm B 3-knot flexknot interior dip: w_n=-0.10, w_1=-1.40, w_0=-0.60, a_1=3/5
    # Check w(1/3) = -0.1 - (1.3/0.6)*(1/3) = -0.8222 > -1, w(0.6) = -1.4 < -1, w(1) = -0.6 > -1!
    fk_dip2 = classify_flexknot_phase_exact(Fraction(-1, 10), Fraction(-6, 10), Fraction(3, 5), Fraction(-7, 5))
    assert fk_dip2["is_ph"] and fk_dip2["is_cross"] and not fk_dip2["is_pos"]
    assert fk_dip2["topology"] == "strictly_interior"
    fk_dip_cells = [eval_flexknot_eps_D_Nbox(c[0], c[1], arb("0.31"), arb("-0.1"), arb("-0.6"), arb("0.6"), arb("-1.4")) for c in grid128]
    fk_dip_ex04, fk_dip_c04 = certify_excl_from_cells(grid128, fk_dip_cells, R_ARB["0.04"], "U")
    assert fk_dip_ex04

    rep["interior_dip_fixtures"] = {
        "ArmA_smooth_bin": {"phase": sb_dip_ph, "U_0.04_excl": [sb_dip_ex04, sb_dip_c04]},
        "ArmB_flexknot_N3": {"phase": fk_dip2, "U_0.04_excl": [fk_dip_ex04, fk_dip_c04]},
    }

    # (d) Synthetic D_pos controls for BOTH Arm A and Arm B certified compatible in C1 at 0.04
    sb_pos_w = (arb("-0.80"), arb("-0.85"), arb("-0.90"), arb("-0.95"))
    sb_pos_ph = classify_smooth_bin_phase_arb(smooth_grid, sb_pos_w)
    assert sb_pos_ph["pos_status"] == "pos_def" and sb_pos_ph["ph_status"] == "nonph_def"
    sb_pos_cells = eval_smooth_bin_grid_cells(smooth_grid, arb("0.31"), arb("0.689"), arb("0.001"), sb_pos_w)
    sb_pos_cm, sb_pos_c = certify_compat_from_cells(
        smooth_grid["cell_nodes"], sb_pos_cells,
        lambda a, b: eval_smooth_bin_sub(a, b, arb("0.31"), arb("0.689"), arb("0.001"), sb_pos_w),
        R_ARB["0.04"], 0.04, "C1",
    )
    assert sb_pos_cm

    fk_pos_ph = classify_flexknot_phase_exact(Fraction(-8, 10), Fraction(-9, 10), Fraction(3, 5), Fraction(-85, 100))
    assert fk_pos_ph["is_pos"] and not fk_pos_ph["is_ph"]
    fk_pos_cells = [eval_flexknot_eps_D_Nbox(c[0], c[1], arb("0.31"), arb("-0.8"), arb("-0.9"), arb("0.6"), arb("-0.85")) for c in grid32]
    fk_pos_cm, fk_pos_c = certify_compat_from_cells(
        grid32, fk_pos_cells,
        lambda a, b: eval_flexknot_eps_D_Nbox(a, b, arb("0.31"), arb("-0.8"), arb("-0.9"), arb("0.6"), arb("-0.85")),
        R_ARB["0.04"], 0.04, "C1",
    )
    assert fk_pos_cm

    # Exact analytic pure-Arb check helper exported for Arm A fast-path verification
    pA_lo, pA_hi = certify_armA_prior_incidence_arb()

    rep["Dpos_controls"] = {
        "ArmA_C1_0.04_compat": [sb_pos_cm, sb_pos_c],
        "ArmB_C1_0.04_compat": [fk_pos_cm, fk_pos_c],
    }
    rep["ArmA_exact_prior_incidence_bracket"] = [pA_lo, pA_hi]
    return rep


if __name__ == "__main__":
    print("Building Arm A smooth-bin exact Arb basis grid (zero empirical data)...")
    sg = build_smooth_bin_grid(n_base=48)
    print(f"Smooth-bin clustered grid M={sg['M']} cells (<= {MAX_CELLS}) built and Riemann cross-checked!")
    rep = run_card_q_preclassification_regressions(sg)
    print("ALL CARD Q §3.2 PRE-CLASSIFICATION REGRESSIONS PASS:")
    print(json.dumps(rep, indent=2))
