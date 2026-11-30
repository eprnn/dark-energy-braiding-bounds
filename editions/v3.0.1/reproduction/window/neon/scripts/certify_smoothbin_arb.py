#!/usr/bin/env python3
"""
Earlier-Window Protocol (PROTOCOL-CANDIDATE.md SHA256 8d945c27) — Smooth-Bin Arm (DESY5 T0)
Official DESI DR2 base_w-binned-3uniform analytic Eq. (13) (s=0.02, z_i=(0.7, 1.4, 2.1, 10), w_4=-1)
Pure Outward-Rounded Arb (python-flint) Certification comparing z in [0, 2] vs z in [0, 4].

Strictly enforces:
  1. Mandatory [0, 2] regression gate reproducing the v1 smooth-bin DESY5 T0 reference brackets
     BEFORE classifying any [0, 4] row.
  2. Exact prior vs posterior phantom share (w_bin_3 < -1) and quantiles of
     the fourth smooth-bin amplitude w_3, explicitly diagnosing data-conditioned vs prior-dominated!
  3. Original z <= 2 phantom denominator (W_ph_z2 = 410,087) preserved for all primary & paired metrics;
     newly phantom histories in (2, 4] reported strictly separately; always non-phantom z <= 4 control [0, 0].
  4. Exact pure-Arb smooth-bin basis on [-ln 5, 0] clustered around ALL THREE transitions z = 0.7, 1.4, 2.1
     with exact tail bound 0 <= S_4(z) <= exp(-600) on z in [0, 4], Riemann-verified acb integrals,
     and Form-1 / Form-2 intersection for zero-wrapping enclosures.
  5. Classes U first, then C1 on {.06,.08,.10,.12,.14,.16,.18,.20,.22}; direct vs transfer exclusions
     explicitly separated; zero conflicts on restriction, ratio, and class monotonicity.
"""

from __future__ import annotations

import hashlib
import heapq
import json
import math
import os
import resource
import sys
import time
from decimal import Decimal
from typing import Dict, List, Tuple

import numpy as np
from flint import acb, arb, ctx

ctx.dps = 36
MAX_CELLS = 512

ROOT_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
INPUTS_JSON_PATH = os.path.join(ROOT_DIR, "inputs.json")
SOURCE_DIR = os.environ.get("EW_SB_CHAINS_DIR", os.path.join(ROOT_DIR, "..", "q", "chains", "desy5_binned"))
REF_RESULTS_JSON = os.environ.get("EW_SB_REF_JSON", os.path.join(ROOT_DIR, "data", "smoothbin_desy5_results.json"))

REQ_COLS = ["weight", "ombh2", "omch2", "H0", "omegam", "omegal", "w_bin_0", "w_bin_1", "w_bin_2", "w_bin_3"]
RATIOS_EW = ["0.06", "0.08", "0.10", "0.12", "0.14", "0.16", "0.18", "0.20", "0.22"]
R_NUM_DEN = {
    "0.04": (1, 25),
    "0.06": (3, 50),
    "0.08": (2, 25),
    "0.10": (1, 10),
    "0.12": (3, 25),
    "0.14": (7, 50),
    "0.16": (4, 25),
    "0.18": (9, 50),
    "0.20": (1, 5),
    "0.22": (11, 50),
}
R_ARB = {k: arb(n) / arb(d) for k, (n, d) in R_NUM_DEN.items()}
R_FLOAT = {k: n / d for k, (n, d) in R_NUM_DEN.items()}

Z_EDGES = (arb("0.7"), arb("1.4"), arb("2.1"), arb(10))
S_WIDTH = arb(1) / arb(50)  # s = 0.02 exact
PI_ARB = arb.pi()
NEG_PI_HALF_LO = arb(str((-PI_ARB / 2).lower()))
NEG_PI_FOURTH_LO = arb(str((-PI_ARB / 4).lower()))
POS_PI_FOURTH = PI_ARB / 4
ATAN2_ARB = arb(2).atan()
HALF_ARB = arb("0.5")
TWO_ARB = arb(2)
THREE_ARB = arb(3)
FOUR_ARB = arb(4)


def exact_ratio_lo(num: int, den: int, nd: int = 5) -> str:
    if den <= 0:
        return "NA"
    scale = 10 ** nd
    return f"{((num * scale) // den) / scale:.{nd}f}"


def exact_ratio_hi(num: int, den: int, nd: int = 5) -> str:
    if den <= 0:
        return "NA"
    scale = 10 ** nd
    return f"{((num * scale + den - 1) // den) / scale:.{nd}f}"


def verified_dyadic_hull(x: arb) -> Tuple[float, float]:
    lo = math.nextafter(math.nextafter(float(x.lower()), -math.inf), -math.inf)
    hi = math.nextafter(math.nextafter(float(x.upper()), math.inf), math.inf)
    while not ((x - arb(lo)) >= 0):
        lo = math.nextafter(lo, -math.inf)
    while not ((arb(hi) - x) >= 0):
        hi = math.nextafter(hi, math.inf)
    return lo, hi


def _clamp01(x: arb) -> arb:
    lo = arb(x.lower())
    hi = arb(x.upper())
    lo_c = arb(0) if not (lo >= 0) else lo
    hi_c = arb(1) if not (hi <= 1) else hi
    return lo_c.union(hi_c)


def arb_intersect(a: arb, b: arb) -> arb:
    lo_a, hi_a = a.lower(), a.upper()
    lo_b, hi_b = b.lower(), b.upper()
    lo = lo_a if lo_a >= lo_b else lo_b
    hi = hi_a if hi_a <= hi_b else hi_b
    assert lo <= hi, f"Disjoint intersection: {a} vs {b}"
    return arb(lo).union(arb(hi))


def logistic_S_point(z_val: arb, z_edge: arb) -> arb:
    """Exact S_s(z - z_edge) = (1 + tanh((z - z_edge)/s))/2 = 1/(1 + exp(-100*(z - z_edge)))."""
    u = TWO_ARB * (z_val - z_edge) / S_WIDTH
    if float(u.lower()) > 40.0:
        return arb(1) / (arb(1) + (-u).exp())
    elif float(u.upper()) < -40.0:
        eu = u.exp()
        return eu / (arb(1) + eu)
    else:
        return (arb(1) + ((z_val - z_edge) / S_WIDTH).tanh()) / TWO_ARB


def logistic_S_interval(N_lo: arb, N_hi: arb, z_edge: arb) -> arb:
    """Exact monotonic range of S_s(e^{-N} - 1 - z_edge) over N in [N_lo, N_hi]."""
    z_lo = (-N_hi).exp() - 1
    z_hi = (-N_lo).exp() - 1
    return logistic_S_point(z_lo, z_edge).union(logistic_S_point(z_hi, z_edge))


def build_smooth_bin_grid(z_max: int, n_base: int) -> dict:
    """
    Build exact pure-Arb smooth-bin cell grid on N in [-ln(1 + z_max), 0],
    clustered around all active bin transitions z_i < z_max + 0.25.
    For z_max=2: s4_max = exp(-800); for z_max=4: s4_max = exp(-600).
    """
    N0_arb = -arb(1 + z_max).log()
    N0_f = float(N0_arb.mid())
    s4_max = arb(-800).exp() if z_max == 2 else arb(-600).exp()

    # Uniform base nodes + clustered transition nodes around z = 0.7, 1.4, (and 2.1 for z_max=4)
    raw_f = [N0_f + (0.0 - N0_f) * k / n_base for k in range(n_base + 1)]
    active_edges = (0.7, 1.4) if z_max == 2 else (0.7, 1.4, 2.1)
    for ze in active_edges:
        for dz in (-0.15, -0.06, -0.025, -0.01, 0.0, 0.01, 0.025, 0.06, 0.15):
            zv = ze + dz
            if 0.01 < zv < z_max - 0.01:
                raw_f.append(-math.log(1.0 + zv))
    raw_f.sort()
    clean_f = [raw_f[0]]
    for x in raw_f[1:-1]:
        if x - clean_f[-1] > 2.5e-3 and raw_f[-1] - x > 2.5e-3:
            clean_f.append(x)
    clean_f.append(0.0)

    nodes: List[arb] = [N0_arb] + [arb(f"{x:.12f}") for x in clean_f[1:-1]] + [arb(0)]
    M = len(nodes) - 1
    assert M <= MAX_CELLS, f"M={M} > {MAX_CELLS}"

    # Precompute exact integrals I_i(N_j) = int_{N_j}^0 S_i(e^{-u} - 1) du for i=0,1,2
    # with elementary monotone Riemann cross-check on EVERY cell!
    I_nodes: List[List[arb]] = [[arb(0)] * (M + 1) for _ in range(4)]
    for i in range(3):
        ze_arb = Z_EDGES[i]
        ze_acb = acb(ze_arb)
        sw_acb = acb(S_WIDTH)

        def integrand(u: acb, _analytic: bool, _ze=ze_acb, _sw=sw_acb) -> acb:
            z = (-u).exp() - 1
            arg = acb(2) * (z - _ze) / _sw
            if float(arg.real.lower()) > 40.0:
                return acb(1) / (acb(1) + (-arg).exp())
            elif float(arg.real.upper()) < -40.0:
                ea = arg.exp()
                return ea / (acb(1) + ea)
            return (acb(1) + ((z - _ze) / _sw).tanh()) / acb(2)

        acc = arb(0)
        I_nodes[i][M] = arb(0)
        for j in range(M - 1, -1, -1):
            Na, Nb = nodes[j], nodes[j + 1]
            seg = acb.integral(integrand, acb(Na), acb(Nb), rel_tol=2 ** (-80)).real
            # Monotone Riemann cross-check (S_i(e^{-u}-1) is strictly decreasing in u!)
            hi_r = logistic_S_point((-Na).exp() - 1, ze_arb) * (Nb - Na)
            lo_r = logistic_S_point((-Nb).exp() - 1, ze_arb) * (Nb - Na)
            assert (seg.upper() >= lo_r.lower()) and (seg.lower() <= hi_r.upper())
            seg_safe = arb_intersect(seg, lo_r.union(hi_r))
            acc = acc + seg_safe
            I_nodes[i][j] = acc

    # Edge 3 (z = 10): 0 <= S_3(z) <= s4_max on z in [0, z_max]
    for j in range(M + 1):
        I_nodes[3][j] = arb(0).union((-nodes[j]) * s4_max)

    cell_geom = []
    for j in range(M):
        Nj, Nj1 = nodes[j], nodes[j + 1]
        hj = Nj1 - Nj
        N_cell = Nj.union(Nj1)
        a_box = N_cell.exp()
        a_inv3 = a_box ** (-3)
        a_inv4 = a_box ** (-4)
        S_c = [logistic_S_interval(Nj, Nj1, Z_EDGES[i]) for i in range(3)] + [arb(0).union(s4_max)]
        phi_c = [
            _clamp01(arb(1) - S_c[0]),
            _clamp01(S_c[0] - S_c[1]),
            _clamp01(S_c[1] - S_c[2]),
            _clamp01(S_c[2] - S_c[3]),
        ]
        # Monotone range of I_i(N) on [Nj, Nj1] is [I_i(Nj1), I_i(Nj)]!
        I_c = [I_nodes[i][j + 1].union(I_nodes[i][j]) for i in range(4)]
        # Plateau integral basis Phi_k(N) = int_N^0 phi_k(e^{-u}-1) du >= 0, decreasing in N!
        # Phi_0(N) = -N - I_0(N); Phi_1(N) = I_0(N) - I_1(N); Phi_2(N) = I_1(N) - I_2(N); Phi_3(N) = I_2(N) - I_3(N)
        def _phi_int_at(idx: int) -> List[arb]:
            Nval = nodes[idx]
            p0 = (-Nval) - I_nodes[0][idx]
            p1 = I_nodes[0][idx] - I_nodes[1][idx]
            p2 = I_nodes[1][idx] - I_nodes[2][idx]
            p3 = I_nodes[2][idx] - I_nodes[3][idx]
            return [p0, p1, p2, p3]
        pa, pb = _phi_int_at(j), _phi_int_at(j + 1)
        Phi_c = [pb[k].union(pa[k]) for k in range(4)]
        cell_geom.append({
            "Nj": Nj, "Nj1": Nj1, "hj": hj, "N_cell": N_cell,
            "a_inv3": a_inv3, "a_inv4": a_inv4,
            "S": S_c, "phi": phi_c, "I": I_c, "Phi": Phi_c,
        })

    return {"z_max": z_max, "M": M, "nodes": nodes, "s4_max": s4_max, "cell_geom": cell_geom}


def eval_box_sb_cells(
    grid: dict,
    Om_bc: arb, Om_de: arb, U0: arb,
    u0_w: arb, u1_w: arb, u2_w: arb, u3_w: arb,
    dw0: arb, dw1: arb, dw2: arb, dw3: arb,
) -> List[Tuple[arb, arb]]:
    out = []
    for c in grid["cell_geom"]:
        S_c, I_c = c["S"], c["I"]
        phi_c, Phi_c = c["phi"], c["Phi"]
        opw_1 = u0_w * phi_c[0] + u1_w * phi_c[1] + u2_w * phi_c[2] + u3_w * phi_c[3]
        opw_2 = u0_w + dw0 * S_c[0] + dw1 * S_c[1] + dw2 * S_c[2] + dw3 * S_c[3]
        one_p_w = arb_intersect(opw_1, opw_2)

        lnX_1 = THREE_ARB * (u0_w * Phi_c[0] + u1_w * Phi_c[1] + u2_w * Phi_c[2] + u3_w * Phi_c[3])
        lnX_2 = THREE_ARB * (-u0_w * c["N_cell"] + dw0 * I_c[0] + dw1 * I_c[1] + dw2 * I_c[2] + dw3 * I_c[3])
        lnX = arb_intersect(lnX_1, lnX_2)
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


def make_sb_sub_eval(
    grid: dict,
    Om_bc: arb, Om_de: arb, U0: arb,
    u0_w: arb, u1_w: arb, u2_w: arb, u3_w: arb,
    dw0: arb, dw1: arb, dw2: arb, dw3: arb,
):
    nodes_f = [float(n.mid()) for n in grid["nodes"]]
    cell_geom = grid["cell_geom"]
    s4_max = grid["s4_max"]
    M = grid["M"]

    def sub_eval(N_lo: arb, N_hi: arb) -> Tuple[arb, arb]:
        mid_f = 0.5 * (float(N_lo.mid()) + float(N_hi.mid()))
        lo_i, hi_i = 0, M - 1
        while lo_i < hi_i:
            m_i = (lo_i + hi_i) // 2
            if nodes_f[m_i + 1] < mid_f:
                lo_i = m_i + 1
            else:
                hi_i = m_i
        c = cell_geom[lo_i]
        I_c, Phi_c = c["I"], c["Phi"]
        N_box = N_lo.union(N_hi)
        a_box = N_box.exp()
        a_inv3, a_inv4 = a_box ** (-3), a_box ** (-4)
        S_c = [logistic_S_interval(N_lo, N_hi, Z_EDGES[i]) for i in range(3)] + [arb(0).union(s4_max)]
        phi_c = [
            _clamp01(arb(1) - S_c[0]),
            _clamp01(S_c[0] - S_c[1]),
            _clamp01(S_c[1] - S_c[2]),
            _clamp01(S_c[2] - S_c[3]),
        ]
        opw_1 = u0_w * phi_c[0] + u1_w * phi_c[1] + u2_w * phi_c[2] + u3_w * phi_c[3]
        opw_2 = u0_w + dw0 * S_c[0] + dw1 * S_c[1] + dw2 * S_c[2] + dw3 * S_c[3]
        one_p_w = arb_intersect(opw_1, opw_2)
        lnX_1 = THREE_ARB * (u0_w * Phi_c[0] + u1_w * Phi_c[1] + u2_w * Phi_c[2] + u3_w * Phi_c[3])
        lnX_2 = THREE_ARB * (-u0_w * N_box + dw0 * I_c[0] + dw1 * I_c[1] + dw2 * I_c[2] + dw3 * I_c[3])
        lnX = arb_intersect(lnX_1, lnX_2)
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

    return sub_eval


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


def certify_excl_cells_arb(
    grid: dict,
    cell_eps_D: List[Tuple[arb, arb]],
    Rc_arb: arb, cls: str, max_k_sub: int = 2,
) -> Tuple[bool, int]:
    M = grid["M"]
    th_curr = NEG_PI_HALF_LO if cls == "U" else NEG_PI_FOURTH_LO
    target = ATAN2_ARB if cls == "U" else POS_PI_FOURTH
    pi_half_guard = PI_ARB / 2 - arb("0.005")
    eps_backoffs = (arb("1e-8"), arb("1e-5"), arb("1e-3"), arb("1e-2"), arb("5e-2"))
    steps = 0
    for j in range(M):
        hj = grid["cell_geom"][j]["hj"]
        eps_b, D_b = cell_eps_D[j]
        ks = 1 if (max_k_sub <= 1 or float(th_curr.upper()) < -0.6) else max_k_sub
        hs = hj / arb(ks)
        hs_box = arb(0).union(hs)
        for _ in range(ks):
            steps += 1
            if steps > MAX_CELLS:
                return False, steps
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
                return True, steps
    return False, steps


def certify_compat_cells_arb(
    grid: dict,
    cell_eps_D: List[Tuple[arb, arb]],
    sub_eval,
    Rc_arb: arb, Rc_f: float, cls: str, n_starts: int = 4,
) -> Tuple[bool, int]:
    M = grid["M"]
    th_lo_lim = -PI_ARB / 2 if cls == "U" else -POS_PI_FOURTH
    th_hi_lim = ATAN2_ARB if cls == "U" else POS_PI_FOURTH
    hi_lim_f = math.atan(2.0) if cls == "U" else 0.25 * math.pi
    lo_lim_f = -0.5 * math.pi if cls == "U" else -0.25 * math.pi
    inv_R = 1.0 / Rc_f

    G_max_f_data = [
        (float(grid["cell_geom"][j]["hj"].mid()), float(eb.lower()), float(eb.upper()), float(Db.lower()))
        for j, (eb, Db) in enumerate(cell_eps_D)
    ]

    def worst_G_float(th_val: float, elo: float, ehi: float, Dlo: float) -> float:
        s = math.sin(th_val)
        c = math.cos(th_val)
        sc = s * c
        e_term = -(1.0 + elo) * sc if sc >= 0.0 else -(1.0 + ehi) * sc
        return 0.5 * s * s + abs(s) * c * inv_R + e_term - Dlo * c * c

    if cls == "U":
        try_starts = [(-1.555, 0.008), (-1.535, 0.015), (-1.48, 0.03), (-1.25, 0.04), (0.0, 0.02)][:n_starts]
    else:
        try_starts = [(-0.778, 0.006), (-0.755, 0.012), (-0.70, 0.02), (0.0, 0.015)][:n_starts]

    for th0_f, margin in try_starts:
        s_nodes = []
        th_f = th0_f
        ok_f = True
        hj0, elo0, ehi0, Dlo0 = G_max_f_data[0]
        s_prev = worst_G_float(th_f, elo0, ehi0, Dlo0) + margin
        s_nodes.append(s_prev)
        for j in range(M):
            hj_f, elo, ehi, Dlo = G_max_f_data[j]
            th_mid = th_f + 0.5 * hj_f * s_prev
            if th_mid <= lo_lim_f + 1e-4 or th_mid >= hi_lim_f - 1e-4:
                ok_f = False
                break
            g_mid = worst_G_float(th_mid, elo, ehi, Dlo)
            th_end_est = th_f + hj_f * max(s_prev, g_mid + margin)
            if th_end_est <= lo_lim_f + 1e-4 or th_end_est >= hi_lim_f - 1e-4:
                ok_f = False
                break
            g_end = worst_G_float(th_end_est, elo, ehi, Dlo)
            s1 = max(g_end + margin, 2.0 * (g_mid + margin) - s_prev)
            th_next = th_f + 0.5 * hj_f * (s_prev + s1)
            if th_next <= lo_lim_f + 1e-4 or th_next >= hi_lim_f - 1e-4:
                ok_f = False
                break
            s_nodes.append(s1)
            th_f = th_next
            s_prev = s1
        if not ok_f:
            continue

        s_arb = [arb(f"{sv:.12e}") for sv in s_nodes]
        th_curr = arb(f"{th0_f:.12e}")
        if not ((th_curr - th_lo_lim) > 0 and (th_hi_lim - th_curr) > 0):
            continue

        total_evals = 0
        ok_arb = True
        for j in range(M):
            c = grid["cell_geom"][j]
            Nj, hj = c["Nj"], c["hj"]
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
                    eps_b, D_b = cell_eps_D[j]
                else:
                    eps_b, D_b = sub_eval(Nj + hj * t0, Nj + hj * t1)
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
            return True, total_evals
    return False, 0


def classify_phase_sb_arb(grid: dict, w_arbs: Tuple[arb, arb, arb, arb]) -> Tuple[int, int]:
    """
    Exact pure-Arb phase classifier on grid (z in [0, 2] or [0, 4]).
    Returns (ph_code, pos_code) where +1 = def true, -1 = def false, 0 = uncertain.
    """
    w0, w1, w2, w3 = w_arbs
    u0, u1, u2, u3 = 1 + w0, 1 + w1, 1 + w2, 1 + w3
    dw0, dw1, dw2, dw3 = w1 - w0, w2 - w1, w3 - w2, -1 - w3
    any_neg = False
    all_pos = True
    all_nonneg = True
    s4_max = grid["s4_max"]

    for c in grid["cell_geom"]:
        S_c, phi_c = c["S"], c["phi"]
        opw = arb_intersect(
            u0 * phi_c[0] + u1 * phi_c[1] + u2 * phi_c[2] + u3 * phi_c[3],
            u0 + dw0 * S_c[0] + dw1 * S_c[1] + dw2 * S_c[2] + dw3 * S_c[3],
        )
        if opw < 0:
            any_neg = True
            all_pos = False
            all_nonneg = False
        elif opw > 0:
            pass
        else:
            # Subdivide straddling cell into 8 sub-intervals for sharp sign resolution
            Nj, hj = c["Nj"], c["hj"]
            sub_all_pos = True
            sub_all_nonneg = True
            for k in range(8):
                Na = Nj + hj * arb(k) / arb(8)
                Nb = Nj + hj * arb(k + 1) / arb(8)
                Ss = [logistic_S_interval(Na, Nb, Z_EDGES[i]) for i in range(3)] + [arb(0).union(s4_max)]
                phis = [_clamp01(arb(1) - Ss[0]), _clamp01(Ss[0] - Ss[1]), _clamp01(Ss[1] - Ss[2]), _clamp01(Ss[2] - Ss[3])]
                osub = arb_intersect(
                    u0 * phis[0] + u1 * phis[1] + u2 * phis[2] + u3 * phis[3],
                    u0 + dw0 * Ss[0] + dw1 * Ss[1] + dw2 * Ss[2] + dw3 * Ss[3],
                )
                if osub < 0:
                    any_neg = True
                    sub_all_pos = False
                    sub_all_nonneg = False
                elif osub > 0:
                    pass
                else:
                    sub_all_pos = False
                    if not (osub >= 0):
                        sub_all_nonneg = False
            if not sub_all_pos:
                all_pos = False
            if not sub_all_nonneg:
                all_nonneg = False

    ph_c = 1 if any_neg else (-1 if all_nonneg else 0)
    pos_c = 1 if all_pos else (-1 if any_neg else 0)
    return ph_c, pos_c


def parse_desy5_smoothbin() -> Tuple[List[dict], Dict[str, str]]:
    with open(INPUTS_JSON_PATH, "r", encoding="utf-8") as f:
        inputs_obj = json.load(f)
    y5_entries = sorted(inputs_obj["smoothbin_desy5"]["files"], key=lambda e: e["chain"])
    assert len(y5_entries) == 4, f"Expected 4 DESY5 chains, found {len(y5_entries)}"

    rows: List[dict] = []
    digests: Dict[str, str] = {}
    for ci, entry in enumerate(y5_entries, 1):
        fname = f"chain.{entry['chain']}.txt"
        rel = f"Y5/{fname}"
        fpath = os.path.join(SOURCE_DIR, rel)
        if not os.path.exists(fpath):
            fpath = os.path.join(SOURCE_DIR, fname)
        with open(fpath, "rb") as f:
            raw = f.read()
        exp_b = entry.get("bytes") or entry.get("size")
        exp_h = entry.get("sha256")
        assert len(raw) == exp_b, f"{rel}: size mismatch"
        h = hashlib.sha256(raw).hexdigest()
        assert h == exp_h, f"{rel}: sha mismatch"
        digests[os.path.basename(fpath)] = h

        header = None
        col_idx = {}
        n_exp = None
        row_in_chain = 0
        for line in raw.decode("utf-8").splitlines():
            s = line.strip()
            if not s:
                continue
            if s.startswith("#"):
                if header is None:
                    cand = s.lstrip("#").strip().split()
                    if all(c in cand for c in REQ_COLS):
                        header = cand
                        n_exp = len(cand)
                        col_idx = {c: cand.index(c) for c in REQ_COLS}
                continue
            toks = s.split()
            assert len(toks) == n_exp
            w_dec = Decimal(toks[col_idx["weight"]])
            assert w_dec.is_finite() and w_dec > 0 and w_dec == int(w_dec)
            rows.append({
                "chain": ci,
                "row_idx": row_in_chain,
                "w_int": int(w_dec),
                "ombh2_s": toks[col_idx["ombh2"]],
                "omch2_s": toks[col_idx["omch2"]],
                "H0_s": toks[col_idx["H0"]],
                "omegal_s": toks[col_idx["omegal"]],
                "w0_s": toks[col_idx["w_bin_0"]],
                "w1_s": toks[col_idx["w_bin_1"]],
                "w2_s": toks[col_idx["w_bin_2"]],
                "w3_s": toks[col_idx["w_bin_3"]],
                "w3_d": Decimal(toks[col_idx["w_bin_3"]]),
            })
            row_in_chain += 1
    return rows, digests


class SBPool:
    def __init__(self, rows: List[dict], grid_z2: dict, grid_z4: dict) -> None:
        n = len(rows)
        self.n = n
        self.chain = np.array([r["chain"] for r in rows], dtype=np.int8)
        self.row_idx = np.array([r["row_idx"] for r in rows], dtype=np.int32)
        self.w_int = np.array([r["w_int"] for r in rows], dtype=np.int64)
        self.w3_lt_m1 = np.array([r["w3_d"] < Decimal(-1) for r in rows], dtype=bool)
        self.w3_val = np.array([float(r["w3_d"]) for r in rows], dtype=np.float64)
        self.valid = np.zeros(n, dtype=bool)
        self.ph_z2 = np.zeros(n, dtype=np.int8)
        self.pos_z2 = np.zeros(n, dtype=np.int8)
        self.ph_z4 = np.zeros(n, dtype=np.int8)
        self.pos_z4 = np.zeros(n, dtype=np.int8)

        for name in ("ob", "od", "u0", "u0w", "u1w", "u2w", "u3w", "dw0", "dw1", "dw2", "dw3"):
            setattr(self, f"{name}_lo", np.zeros(n, dtype=np.float64))
            setattr(self, f"{name}_hi", np.zeros(n, dtype=np.float64))

        cache: Dict[Tuple[str, ...], tuple] = {}
        for i, r in enumerate(rows):
            key = (r["ombh2_s"], r["omch2_s"], r["H0_s"], r["omegal_s"],
                   r["w0_s"], r["w1_s"], r["w2_s"], r["w3_s"])
            res = cache.get(key)
            if res is None:
                omb, omc, H0 = arb(r["ombh2_s"]), arb(r["omch2_s"]), arb(r["H0_s"])
                h_v = H0 / arb(100)
                ob = (omb + omc) / (h_v ** 2)
                od = arb(r["omegal_s"])
                u0_raw = arb(1) - ob - od
                valid = bool(ob > 0 and od > 0 and (u0_raw.upper() >= 0))
                if valid and not (u0_raw >= 0):
                    u0_a = arb(0).union(arb(str(u0_raw.upper())))
                else:
                    u0_a = u0_raw
                w0, w1, w2, w3 = arb(r["w0_s"]), arb(r["w1_s"]), arb(r["w2_s"]), arb(r["w3_s"])
                u0w, u1w, u2w, u3w = 1 + w0, 1 + w1, 1 + w2, 1 + w3
                dw0, dw1, dw2, dw3 = w1 - w0, w2 - w1, w3 - w2, -1 - w3

                # Fast exact plateau screen before full Arb fallback (identical safety margins!)
                f0, f1, f2, f3 = float(u0w.mid()), float(u1w.mid()), float(u2w.mid()), float(u3w.mid())
                in_box = all(-2.01 <= x <= 2.01 for x in (f0, f1, f2, f3))
                # z in [0, 2]: bins 0,1,2 well away from 0 (>0.005 >> 2e-4 leakage from z_2=2.1)
                if in_box and min(abs(f0), abs(f1), abs(f2)) > 0.005:
                    if f0 > 0.005 and f1 > 0.005 and f2 > 0.005:
                        ph2, pos2 = -1, 1
                    else:
                        ph2, pos2 = 1, -1
                else:
                    ph2, pos2 = classify_phase_sb_arb(grid_z2, (w0, w1, w2, w3))

                # z in [0, 4]: bins 0,1,2,3 (at z=4, S_3(4) <= exp(-600) negligible!)
                if in_box and min(abs(f0), abs(f1), abs(f2), abs(f3)) > 0.005:
                    if f0 > 0.005 and f1 > 0.005 and f2 > 0.005 and f3 > 0.005:
                        ph4, pos4 = -1, 1
                    else:
                        ph4, pos4 = 1, -1
                else:
                    ph4, pos4 = classify_phase_sb_arb(grid_z4, (w0, w1, w2, w3))

                hulls = []
                for x in (ob, od, u0_a if valid else arb(0), u0w, u1w, u2w, u3w, dw0, dw1, dw2, dw3):
                    hulls.extend(verified_dyadic_hull(x))
                res = (valid, ph2, pos2, ph4, pos4, *hulls)
                cache[key] = res

            self.valid[i] = res[0]
            self.ph_z2[i], self.pos_z2[i], self.ph_z4[i], self.pos_z4[i] = res[1], res[2], res[3], res[4]
            idx_h = 5
            for name in ("ob", "od", "u0", "u0w", "u1w", "u2w", "u3w", "dw0", "dw1", "dw2", "dw3"):
                getattr(self, f"{name}_lo")[i] = res[idx_h]
                getattr(self, f"{name}_hi")[i] = res[idx_h + 1]
                idx_h += 2
        self.n_unique = len(cache)
        self.new_ph_24 = (self.ph_z2 == -1) & (self.ph_z4 == 1)

    def box_arb(self, idxs: np.ndarray):
        valid_all = bool(np.all(self.valid[idxs]))
        vals = []
        for name in ("ob", "od", "u0", "u0w", "u1w", "u2w", "u3w", "dw0", "dw1", "dw2", "dw3"):
            lo_a = getattr(self, f"{name}_lo")
            hi_a = getattr(self, f"{name}_hi")
            vals.append(arb(float(lo_a[idxs].min())).union(arb(float(hi_a[idxs].max()))))
        return (*vals, valid_all)


def vectorized_sb_hint(pool: SBPool, idxs: np.ndarray, grid: dict, Rc_f: float, cls: str) -> np.ndarray:
    """Fast vectorized RK2 float hint ONLY for KD-tree partitioning (ZERO proof weight)."""
    n = len(idxs)
    M = grid["M"]
    ob = 0.5 * (pool.ob_lo[idxs] + pool.ob_hi[idxs])
    od = 0.5 * (pool.od_lo[idxs] + pool.od_hi[idxs])
    u0 = np.maximum(0.0, 0.5 * (pool.u0_lo[idxs] + pool.u0_hi[idxs]))
    om_tot = ob + u0
    u0w = 0.5 * (pool.u0w_lo[idxs] + pool.u0w_hi[idxs])
    dw0 = 0.5 * (pool.dw0_lo[idxs] + pool.dw0_hi[idxs])
    dw1 = 0.5 * (pool.dw1_lo[idxs] + pool.dw1_hi[idxs])
    dw2 = 0.5 * (pool.dw2_lo[idxs] + pool.dw2_hi[idxs])
    dw3 = 0.5 * (pool.dw3_lo[idxs] + pool.dw3_hi[idxs])

    th = np.full(n, -0.5 * math.pi if cls == "U" else -0.25 * math.pi, dtype=np.float64)
    target = math.atan(2.0) if cls == "U" else 0.25 * math.pi
    inv_R = 1.0 / Rc_f
    done = np.zeros(n, dtype=bool)
    score = np.zeros(n, dtype=np.float64)

    for j in range(M):
        active = ~done
        if not np.any(active):
            break
        c = grid["cell_geom"][j]
        hj = float(c["hj"].mid())
        Nm = float(c["N_cell"].mid())
        ai3 = math.exp(-3.0 * Nm)
        S0, S1, S2, S3 = [float(x.mid()) for x in c["S"]]
        I0, I1, I2, I3 = [float(x.mid()) for x in c["I"]]

        opw = u0w[active] + dw0[active] * S0 + dw1[active] * S1 + dw2[active] * S2 + dw3[active] * S3
        lnX = 3.0 * (-u0w[active] * Nm + dw0[active] * I0 + dw1[active] * I1 + dw2[active] * I2 + dw3[active] * I3)
        X = np.exp(np.clip(lnX, -60.0, 60.0))
        E2 = om_tot[active] * ai3 + od[active] * X
        aE2p = -3.0 * om_tot[active] * ai3 - 3.0 * od[active] * X * opw
        eps = aE2p / (2.0 * E2)
        D = 3.0 * od[active] * X * opw / E2

        th_a = th[active]
        s1, c1 = np.sin(th_a), np.cos(th_a)
        k1 = 0.5 * s1 * s1 + np.abs(s1) * c1 * inv_R - (1.0 + eps) * s1 * c1 - D * c1 * c1
        th_m = np.minimum(1.56, th_a + 0.5 * hj * k1)
        s2, c2 = np.sin(th_m), np.cos(th_m)
        k2 = 0.5 * s2 * s2 + np.abs(s2) * c2 * inv_R - (1.0 + eps) * s2 * c2 - D * c2 * c2
        th_new = th_a + hj * k2
        th[active] = th_new

        hit = active.copy()
        hit[active] = th_new > (target + 0.15)
        if np.any(hit):
            score[hit] = 0.15 + (M - j) * 0.03
            done[hit] = True

    rem = ~done
    score[rem] = th[rem] - target
    return score


def certify_subset_sb(
    pool: SBPool,
    target_idxs: np.ndarray,
    grid_c: dict,
    grid_f: dict,
    cls: str,
    r_lbl: str,
    max_boxes: int = 1200,
    max_point_checks: int = 1200,
    max_cell_sec: float = 35.0,
) -> Tuple[np.ndarray, dict]:
    n_t = len(target_idxs)
    out = np.zeros(n_t, dtype=np.int8)
    if n_t == 0:
        return out, {"boxes": 0, "points": 0, "excl_w": 0, "compat_w": 0, "unres_w": 0}

    t_start = time.time()
    t_box_deadline = t_start + 0.65 * max_cell_sec
    t_pt_deadline = t_start + max_cell_sec
    z_max = grid_c["z_max"]

    Rc_arb = R_ARB[r_lbl]
    Rc_f = R_FLOAT[r_lbl]
    hints = vectorized_sb_hint(pool, target_idxs, grid_c, Rc_f, cls)
    local_map = np.arange(n_t, dtype=np.int32)

    pq: list = []
    ctr = 0
    pos_m = hints > 0.0
    for mask in (pos_m, ~pos_m):
        locs = local_map[mask]
        if len(locs) > 0:
            heapq.heappush(pq, (-int(pool.w_int[target_idxs[locs]].sum()), ctr, locs))
            ctr += 1

    # Feature arrays for split (u3w active only on z<=4!)
    u0w_m = 0.5 * (pool.u0w_lo[target_idxs] + pool.u0w_hi[target_idxs])
    u1w_m = 0.5 * (pool.u1w_lo[target_idxs] + pool.u1w_hi[target_idxs])
    u2w_m = 0.5 * (pool.u2w_lo[target_idxs] + pool.u2w_hi[target_idxs])
    u3w_m = 0.5 * (pool.u3w_lo[target_idxs] + pool.u3w_hi[target_idxs])
    ob_m = 0.5 * (pool.ob_lo[target_idxs] + pool.ob_hi[target_idxs])
    od_m = 0.5 * (pool.od_lo[target_idxs] + pool.od_hi[target_idxs])

    boxes_tested = 0
    unresolved_locs: List[int] = []
    total_w = int(pool.w_int[target_idxs].sum())
    rem_pq_w = total_w
    stop_w = max(100, int(0.003 * total_w))
    while pq and boxes_tested < max_boxes and rem_pq_w > stop_w and time.time() < t_box_deadline:
        neg_w, _, locs = heapq.heappop(pq)
        box_w = -neg_w
        boxes_tested += 1
        g_idxs = target_idxs[locs]
        ob, od, u0, u0w, u1w, u2w, u3w, dw0, dw1, dw2, dw3, valid_all = pool.box_arb(g_idxs)
        if not valid_all:
            if len(locs) == 1:
                unresolved_locs.append(int(locs[0]))
                rem_pq_w -= box_w
                continue
            mid = len(locs) // 2
            for part in (locs[:mid], locs[mid:]):
                heapq.heappush(pq, (-int(pool.w_int[target_idxs[part]].sum()), ctr, part))
                ctr += 1
            continue

        h_sub = hints[locs]
        n_pos = int(np.sum(h_sub > 0.0))
        n_neg = len(locs) - n_pos

        certified = False
        if n_neg == 0:
            c_ed = eval_box_sb_cells(grid_c, ob, od, u0, u0w, u1w, u2w, u3w, dw0, dw1, dw2, dw3)
            ok, _ = certify_excl_cells_arb(grid_c, c_ed, Rc_arb, cls, max_k_sub=2)
            if not ok and (len(locs) <= 64 or Rc_f <= 0.06):
                f_ed = eval_box_sb_cells(grid_f, ob, od, u0, u0w, u1w, u2w, u3w, dw0, dw1, dw2, dw3)
                ok, _ = certify_excl_cells_arb(grid_f, f_ed, Rc_arb, cls, max_k_sub=2)
            if ok:
                out[locs] = -1
                rem_pq_w -= box_w
                certified = True
        elif n_pos == 0:
            c_ed = eval_box_sb_cells(grid_c, ob, od, u0, u0w, u1w, u2w, u3w, dw0, dw1, dw2, dw3)
            sub_c = make_sb_sub_eval(grid_c, ob, od, u0, u0w, u1w, u2w, u3w, dw0, dw1, dw2, dw3)
            ok, _ = certify_compat_cells_arb(grid_c, c_ed, sub_c, Rc_arb, Rc_f, cls, n_starts=3)
            if not ok and len(locs) <= 64:
                f_ed = eval_box_sb_cells(grid_f, ob, od, u0, u0w, u1w, u2w, u3w, dw0, dw1, dw2, dw3)
                sub_f = make_sb_sub_eval(grid_f, ob, od, u0, u0w, u1w, u2w, u3w, dw0, dw1, dw2, dw3)
                ok, _ = certify_compat_cells_arb(grid_f, f_ed, sub_f, Rc_arb, Rc_f, cls, n_starts=3)
            if ok:
                out[locs] = 1
                rem_pq_w -= box_w
                certified = True

        if certified:
            continue

        if len(locs) == 1:
            unresolved_locs.append(int(locs[0]))
            rem_pq_w -= box_w
            continue

        if n_pos > 0 and n_neg > 0:
            p1 = locs[h_sub > 0.0]
            p2 = locs[h_sub <= 0.0]
        else:
            spans = [
                (float(h_sub.max() - h_sub.min()) / 0.12, h_sub),
                (float(u0w_m[locs].max() - u0w_m[locs].min()) / 0.25, u0w_m[locs]),
                (float(u1w_m[locs].max() - u1w_m[locs].min()) / 0.25, u1w_m[locs]),
                (float(u2w_m[locs].max() - u2w_m[locs].min()) / 0.25, u2w_m[locs]),
                (float(ob_m[locs].max() - ob_m[locs].min()) / 0.03, ob_m[locs]),
                (float(od_m[locs].max() - od_m[locs].min()) / 0.03, od_m[locs]),
            ]
            if z_max >= 4:
                spans.append((float(u3w_m[locs].max() - u3w_m[locs].min()) / 0.30, u3w_m[locs]))
            _, feat = max(spans, key=lambda t: t[0])
            order = np.argsort(feat, kind="mergesort")
            mid = len(locs) // 2
            p1 = locs[order[:mid]]
            p2 = locs[order[mid:]]
        for part in (p1, p2):
            if len(part) > 0:
                heapq.heappush(pq, (-int(pool.w_int[target_idxs[part]].sum()), ctr, part))
                ctr += 1

    while pq:
        _, _, locs = heapq.heappop(pq)
        unresolved_locs.extend(int(x) for x in locs)

    # Stage 2: targeted pure-Arb point certification on top-weight unresolved tuples (fast grid_c first!)
    points_tested = 0
    if unresolved_locs and max_point_checks > 0 and time.time() < t_pt_deadline:
        u_arr = np.array(unresolved_locs, dtype=np.int32)
        u_order = np.argsort(-pool.w_int[target_idxs[u_arr]], kind="mergesort")
        u_arr = u_arr[u_order]
        pt_cache: Dict[Tuple[float, ...], int] = {}
        for loc in u_arr:
            gi = int(target_idxs[loc])
            key = (pool.ob_lo[gi], pool.od_lo[gi], pool.u0w_lo[gi], pool.u1w_lo[gi], pool.u2w_lo[gi], pool.u3w_lo[gi])
            if key in pt_cache:
                out[loc] = pt_cache[key]
                continue
            if points_tested >= max_point_checks or time.time() >= t_pt_deadline:
                break
            if not pool.valid[gi]:
                pt_cache[key] = 0
                continue
            points_tested += 1
            ob, od, u0, u0w, u1w, u2w, u3w, dw0, dw1, dw2, dw3, _ = pool.box_arb(np.array([gi]))
            c_ed = eval_box_sb_cells(grid_c, ob, od, u0, u0w, u1w, u2w, u3w, dw0, dw1, dw2, dw3)
            st = 0
            if hints[loc] > 0.0:
                ok, _ = certify_excl_cells_arb(grid_c, c_ed, Rc_arb, cls, max_k_sub=2)
                if not ok:
                    f_ed = eval_box_sb_cells(grid_f, ob, od, u0, u0w, u1w, u2w, u3w, dw0, dw1, dw2, dw3)
                    ok, _ = certify_excl_cells_arb(grid_f, f_ed, Rc_arb, cls, max_k_sub=2)
                if ok:
                    st = -1
                else:
                    sub_c = make_sb_sub_eval(grid_c, ob, od, u0, u0w, u1w, u2w, u3w, dw0, dw1, dw2, dw3)
                    ok2, _ = certify_compat_cells_arb(grid_c, c_ed, sub_c, Rc_arb, Rc_f, cls, n_starts=3)
                    if ok2:
                        st = 1
            else:
                sub_c = make_sb_sub_eval(grid_c, ob, od, u0, u0w, u1w, u2w, u3w, dw0, dw1, dw2, dw3)
                ok, _ = certify_compat_cells_arb(grid_c, c_ed, sub_c, Rc_arb, Rc_f, cls, n_starts=3)
                if not ok:
                    f_ed = eval_box_sb_cells(grid_f, ob, od, u0, u0w, u1w, u2w, u3w, dw0, dw1, dw2, dw3)
                    sub_f = make_sb_sub_eval(grid_f, ob, od, u0, u0w, u1w, u2w, u3w, dw0, dw1, dw2, dw3)
                    ok, _ = certify_compat_cells_arb(grid_f, f_ed, sub_f, Rc_arb, Rc_f, cls, n_starts=3)
                if ok:
                    st = 1
                else:
                    ok2, _ = certify_excl_cells_arb(grid_c, c_ed, Rc_arb, cls, max_k_sub=2)
                    if ok2:
                        st = -1
            pt_cache[key] = st
            out[loc] = st

    w_t = pool.w_int[target_idxs]
    return out, {
        "boxes": boxes_tested,
        "points": points_tested,
        "excl_w": int(w_t[out == -1].sum()),
        "compat_w": int(w_t[out == 1].sum()),
        "unres_w": int(w_t[out == 0].sum()),
    }


def weighted_quantiles(vals: np.ndarray, weights: np.ndarray, qs: List[float]) -> Dict[str, float]:
    order = np.argsort(vals)
    v = vals[order]
    w = weights[order]
    cdf = np.cumsum(w) / float(w.sum())
    return {f"q{int(round(q*100)):02d}": round(float(np.interp(q, cdf, v)), 6) for q in qs}


def main() -> None:
    t0 = time.time()
    out_dir = os.path.dirname(os.path.abspath(__file__))
    print("=== Earlier-Window Smooth-Bin Eq. (13) (DESY5 T0) — Pure-Arb Certification ===", flush=True)

    print("Building precomputed Riemann-verified smooth-bin Arb grids for z<=2 and z<=4...", flush=True)
    g2_c = build_smooth_bin_grid(2, n_base=36)
    g2_f = build_smooth_bin_grid(2, n_base=84)
    g4_c = build_smooth_bin_grid(4, n_base=48)
    g4_f = build_smooth_bin_grid(4, n_base=112)
    print(f"Grids built: z<=2 (M_c={g2_c['M']}, M_f={g2_f['M']}), z<=4 (M_c={g4_c['M']}, M_f={g4_f['M']})", flush=True)

    rows, digests = parse_desy5_smoothbin()
    pool = SBPool(rows, g2_c, g4_c)
    W_all = int(pool.w_int.sum())
    W_ph_z2 = int(pool.w_int[pool.ph_z2 == 1].sum())
    W_unc_z2 = int(pool.w_int[pool.ph_z2 == 0].sum())
    W_pos_z2 = int(pool.w_int[pool.pos_z2 == 1].sum())
    W_ph_z4 = int(pool.w_int[pool.ph_z4 == 1].sum())
    W_unc_z4 = int(pool.w_int[pool.ph_z4 == 0].sum())
    W_new_ph_24 = int(pool.w_int[pool.new_ph_24].sum())
    W_pos_z4 = int(pool.w_int[pool.pos_z4 == 1].sum())
    print(f"Loaded DESY5 T0 Smooth-Bin: {pool.n} physical rows ({pool.n_unique} unique tuples), "
          f"W_all={W_all}, W_ph_z2={W_ph_z2} (unc={W_unc_z2}), W_pos_z2={W_pos_z2}, "
          f"W_new_ph_24={W_new_ph_24}, W_pos_z4={W_pos_z4} (unc_z4={W_unc_z4})", flush=True)
    assert W_all == 410205 and W_ph_z2 == 410087 and W_unc_z2 == 0

    # Fourth amplitude w_bin_3 prior vs posterior diagnostic
    w3_ph_all = int(pool.w_int[pool.w3_lt_m1].sum())
    ph_z2_idxs = np.where(pool.ph_z2 == 1)[0]
    w3_ph_z2 = int(pool.w_int[ph_z2_idxs][pool.w3_lt_m1[ph_z2_idxs]].sum())
    w3_mean_all = float(np.sum(pool.w3_val * pool.w_int) / W_all)
    w3_sd_all = math.sqrt(float(np.sum(((pool.w3_val - w3_mean_all) ** 2) * pool.w_int) / W_all))
    w3_quants = weighted_quantiles(pool.w3_val, pool.w_int, [0.10, 0.25, 0.50, 0.75, 0.90])
    w3_diag = {
        "prior_support": "Uniform[-3, 1]",
        "prior_phantom_share_exact": "1/2 = 0.50000",
        "prior_mean": -1.0,
        "prior_sd": round(4.0 / math.sqrt(12.0), 6),
        "posterior_all_w3_lt_m1_weight": w3_ph_all,
        "posterior_all_w3_lt_m1_bracket_5dp": [exact_ratio_lo(w3_ph_all, W_all), exact_ratio_hi(w3_ph_all, W_all)],
        "posterior_ph_z2_w3_lt_m1_weight": w3_ph_z2,
        "posterior_ph_z2_w3_lt_m1_bracket_5dp": [exact_ratio_lo(w3_ph_z2, W_ph_z2), exact_ratio_hi(w3_ph_z2, W_ph_z2)],
        "posterior_all_w3_mean": round(w3_mean_all, 6),
        "posterior_all_w3_sd": round(w3_sd_all, 6),
        "posterior_all_w3_quantiles": w3_quants,
    }
    print(f"w_3 diagnostic: prior=0.50000 vs DESY5 T0 posterior P(w_3<-1)="
          f"[{exact_ratio_lo(w3_ph_all, W_all)}, {exact_ratio_hi(w3_ph_all, W_all)}], "
          f"mean={w3_mean_all:.4f}, sd={w3_sd_all:.4f}, quants={w3_quants}", flush=True)

    new_ph_idxs = np.where(pool.new_ph_24)[0]
    pos_z4_idxs = np.where(pool.pos_z4 == 1)[0]

    # -------------------------------------------------------------------------
    # STEP 1: MANDATORY [0, 2] REGRESSION GATE BEFORE ANY [0, 4] EVALUATION!
    # -------------------------------------------------------------------------
    print("\n--- Step 1: Mandatory [0, 2] Regression Gate vs Reference Archive ---", flush=True)
    with open(REF_RESULTS_JSON, "r") as f:
        ref_z2_gate = json.load(f)["z2_regression_gate"]

    status_z2: Dict[Tuple[str, str], np.ndarray] = {}
    reg_report: Dict[str, dict] = {}
    for cls, r_lbl in (("U", "0.04"), ("U", "0.06"), ("U", "0.08"), ("C1", "0.04"), ("C1", "0.08"), ("C1", "0.10")):
        st_z2, info = certify_subset_sb(pool, ph_z2_idxs, g2_c, g2_f, cls, r_lbl, max_boxes=1000, max_point_checks=800, max_cell_sec=18.0)
        status_z2[(cls, r_lbl)] = st_z2
        ref_entry = ref_z2_gate[f"{cls}_{r_lbl}"]
        s_lo = float(ref_entry["sealed_bracket"][0])
        s_hi = float(ref_entry["sealed_bracket"][1])
        n_lo = info["excl_w"] / W_ph_z2
        n_hi = (W_ph_z2 - info["compat_w"]) / W_ph_z2
        assert max(s_lo, n_lo) <= min(s_hi, n_hi) + 1e-5, f"Smooth-bin regression overlap fail at {cls} {r_lbl}"
        reg_report[f"{cls}_{r_lbl}"] = {
            "sealed_bracket": ref_entry["sealed_bracket"],
            "rebuilt_bracket": [exact_ratio_lo(info["excl_w"], W_ph_z2), exact_ratio_hi(W_ph_z2 - info["compat_w"], W_ph_z2)],
            "E": info["excl_w"], "C": info["compat_w"], "U": info["unres_w"],
            "overlap_pass": True,
        }
        print(f"  [z<=2 REG] {cls:2s} {r_lbl}: rebuilt=[{exact_ratio_lo(info['excl_w'], W_ph_z2)}, {exact_ratio_hi(W_ph_z2 - info['compat_w'], W_ph_z2)}] "
              f"vs ref={ref_entry['sealed_bracket']} PASS", flush=True)

    # Complete z <= 2 baseline across all 9 protocol ratios {0.06..0.22} for paired switches!
    print("  Completing z <= 2 baseline across all 9 ratios {0.06..0.22}...", flush=True)
    for cls in ("U", "C1"):
        for idx_r, r_lbl in enumerate(RATIOS_EW):
            if (cls, r_lbl) in status_z2:
                continue
            st_z2 = np.zeros(len(ph_z2_idxs), dtype=np.int8)
            # Propagate known compatibility from smaller R (sound monotonicity!)
            if idx_r > 0 and (cls, RATIOS_EW[idx_r - 1]) in status_z2:
                known_c = status_z2[(cls, RATIOS_EW[idx_r - 1])] == 1
                st_z2[known_c] = 1
                rem_loc = np.where(~known_c)[0]
            else:
                rem_loc = np.arange(len(ph_z2_idxs), dtype=np.int32)
            if len(rem_loc) > 0:
                sub_st, _ = certify_subset_sb(pool, ph_z2_idxs[rem_loc], g2_c, g2_f, cls, r_lbl, max_boxes=800, max_point_checks=600, max_cell_sec=16.0)
                st_z2[rem_loc] = sub_st
            status_z2[(cls, r_lbl)] = st_z2
            ew = int(pool.w_int[ph_z2_idxs[st_z2 == -1]].sum())
            cw = int(pool.w_int[ph_z2_idxs[st_z2 == 1]].sum())
            print(f"  [z<=2 EXT] {cls:2s} {r_lbl}: [{exact_ratio_lo(ew, W_ph_z2)}, {exact_ratio_hi(W_ph_z2 - cw, W_ph_z2)}] "
                  f"(E={ew}, C={cw}, U={W_ph_z2-ew-cw})", flush=True)

    # -------------------------------------------------------------------------
    # STEP 2: EXTENDED WINDOW z in [0, 4] — U FIRST, C1 SECOND
    # -------------------------------------------------------------------------
    print("\n--- Step 2: Extended Window z in [0, 4] (Smooth-bin Eq. 13 with released w_3) ---", flush=True)
    status_z4_direct: Dict[Tuple[str, str], np.ndarray] = {}
    status_z4_combined: Dict[Tuple[str, str], np.ndarray] = {}
    ew_results: Dict[str, Dict[str, dict]] = {"U": {}, "C1": {}}
    new_ph_results: Dict[str, Dict[str, dict]] = {"U": {}, "C1": {}}

    for cls in ("U", "C1"):
        for r_lbl in RATIOS_EW:
            st_dir, info = certify_subset_sb(pool, ph_z2_idxs, g4_c, g4_f, cls, r_lbl, max_boxes=1400, max_point_checks=1200, max_cell_sec=34.0)
            status_z4_direct[(cls, r_lbl)] = st_dir

            st_2 = status_z2[(cls, r_lbl)]
            assert int(np.sum((st_2 == -1) & (st_dir == 1))) == 0, f"RESTRICTION CONFLICT SB {cls} {r_lbl}!"

            st_comb = st_dir.copy()
            transfer_only_mask = (st_dir == 0) & (st_2 == -1)
            st_comb[transfer_only_mask] = -1
            status_z4_combined[(cls, r_lbl)] = st_comb

            w_ph = pool.w_int[ph_z2_idxs]
            E_dir = int(w_ph[st_dir == -1].sum())
            E_xfer = int(w_ph[transfer_only_mask].sum())
            E_comb = int(w_ph[st_comb == -1].sum())
            C_z4 = int(w_ph[st_comb == 1].sum())
            U_z4 = int(w_ph[st_comb == 0].sum())
            assert E_comb == E_dir + E_xfer and E_comb + C_z4 + U_z4 == W_ph_z2

            sw_mask = (st_2 == 1) & (st_comb == -1)
            W_sw = int(w_ph[sw_mask].sum())
            sw_poss_mask = (st_2 != -1) & (st_comb != 1)
            W_sw_hi = int(w_ph[sw_poss_mask].sum())

            ew_results[cls][r_lbl] = {
                "W_ph_z2": W_ph_z2,
                "E_direct": E_dir,
                "E_transfer_only": E_xfer,
                "E_total": E_comb,
                "C_z4": C_z4,
                "U_z4": U_z4,
                "excl_bracket_5dp": [exact_ratio_lo(E_comb, W_ph_z2), exact_ratio_hi(W_ph_z2 - C_z4, W_ph_z2)],
                "excl_direct_lo_5dp": exact_ratio_lo(E_dir, W_ph_z2),
                "paired_switch_compat2_to_excl4_weight": W_sw,
                "paired_switch_upper_weight": W_sw_hi,
                "paired_switch_bracket_5dp": [exact_ratio_lo(W_sw, W_ph_z2), exact_ratio_hi(W_sw_hi, W_ph_z2)],
                "z2_excl_weight": int(w_ph[st_2 == -1].sum()),
                "z2_compat_weight": int(w_ph[st_2 == 1].sum()),
                "z2_unres_weight": int(w_ph[st_2 == 0].sum()),
                "boxes": info["boxes"],
                "points": info["points"],
                "restriction_conflicts": 0,
            }
            print(f"  [z<=4 SB]  {cls:2s} {r_lbl}: excl=[{exact_ratio_lo(E_comb, W_ph_z2)}, {exact_ratio_hi(W_ph_z2 - C_z4, W_ph_z2)}] "
                  f"(dir={E_dir}, xfer={E_xfer}, C={C_z4}, U={U_z4}) | "
                  f"switch(2C->4E)=[{exact_ratio_lo(W_sw, W_ph_z2)}, {exact_ratio_hi(W_sw_hi, W_ph_z2)}]", flush=True)

            if len(new_ph_idxs) > 0:
                st_np, _ = certify_subset_sb(pool, new_ph_idxs, g4_c, g4_f, cls, r_lbl, max_boxes=64, max_point_checks=120)
                w_np = pool.w_int[new_ph_idxs]
                enp = int(w_np[st_np == -1].sum())
                cnp = int(w_np[st_np == 1].sum())
                unp = int(w_np[st_np == 0].sum())
            else:
                enp = cnp = unp = 0
            new_ph_results[cls][r_lbl] = {
                "W_new_ph_24": W_new_ph_24,
                "E": enp, "C": cnp, "U": unp,
                "excl_bracket_5dp": [exact_ratio_lo(enp, W_new_ph_24), exact_ratio_hi(W_new_ph_24 - cnp, W_new_ph_24)] if W_new_ph_24 > 0 else ["NA", "NA"],
            }

    # Verify pos_z4 control (every always-non-phantom row has D_exact > 0 on [-ln 5, 0] => b_c == 0 witness!)
    pos_z4_ctrl_ok = True
    for gi in pos_z4_idxs:
        ob, od, u0, u0w, u1w, u2w, u3w, dw0, dw1, dw2, dw3, valid_all = pool.box_arb(np.array([gi]))
        assert valid_all
        cells_ed = eval_box_sb_cells(g4_c, ob, od, u0, u0w, u1w, u2w, u3w, dw0, dw1, dw2, dw3)
        assert all(Db > 0 for _, Db in cells_ed), f"pos_z4 control failed at row {gi}"

    # Verify cross-ratio & cross-class invariants on z <= 4 (ZERO conflicts!)
    inv_checks = 0
    for cls in ("U", "C1"):
        for i in range(len(RATIOS_EW) - 1):
            r1, r2 = RATIOS_EW[i], RATIOS_EW[i + 1]
            s1, s2 = status_z4_combined[(cls, r1)], status_z4_combined[(cls, r2)]
            assert int(np.sum((s1 == 1) & (s2 == -1))) == 0, f"SB ratio conflict {cls} {r1}->{r2}"
            inv_checks += 1
    for r_lbl in RATIOS_EW:
        su, sc = status_z4_combined[("U", r_lbl)], status_z4_combined[("C1", r_lbl)]
        assert int(np.sum((su == -1) & (sc == 1))) == 0, f"SB class conflict at {r_lbl}"
        inv_checks += 1

    wall_s = time.time() - t0
    peak_rss_mb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024.0

    npz_dict = {
        "chain": pool.chain,
        "row_idx": pool.row_idx,
        "w_int": pool.w_int,
        "ph_z2": pool.ph_z2,
        "ph_z4": pool.ph_z4,
        "new_ph_24": pool.new_ph_24,
        "pos_z4": pool.pos_z4,
        "w3_lt_m1": pool.w3_lt_m1,
    }
    for cls in ("U", "C1"):
        for r_lbl in RATIOS_EW:
            key_r = r_lbl.replace(".", "")
            arr2 = np.zeros(pool.n, dtype=np.int8)
            arr2[ph_z2_idxs] = status_z2[(cls, r_lbl)]
            arr4 = np.zeros(pool.n, dtype=np.int8)
            arr4[ph_z2_idxs] = status_z4_combined[(cls, r_lbl)]
            arr4d = np.zeros(pool.n, dtype=np.int8)
            arr4d[ph_z2_idxs] = status_z4_direct[(cls, r_lbl)]
            npz_dict[f"z2_{cls}_{key_r}"] = arr2
            npz_dict[f"z4_{cls}_{key_r}"] = arr4
            npz_dict[f"z4dir_{cls}_{key_r}"] = arr4d
    npz_path = os.path.join(out_dir, "ew_smoothbin_desy5_status.npz")
    np.savez_compressed(npz_path, **npz_dict)

    summary = {
        "protocol_sha256": "8d945c27803b7661bdf1061778dbb88ab97a2d68a73284fc9c696e2120fd8221",
        "arm": "SMOOTH_BIN_DESY5_T0",
        "scope_label": "Analytic Eq. (13) s=0.02 continuation using released fourth bin w_3 (z in [2.1,10]); see w3_prior_vs_posterior diagnostic",
        "chain_digests": digests,
        "counts": {
            "physical_rows": pool.n,
            "unique_tuples": pool.n_unique,
            "W_all": W_all,
            "W_ph_z2": W_ph_z2,
            "W_unc_z2": W_unc_z2,
            "W_pos_z2": W_pos_z2,
            "W_ph_z4": W_ph_z4,
            "W_unc_z4": W_unc_z4,
            "W_new_ph_24": W_new_ph_24,
            "W_pos_z4": W_pos_z4,
        },
        "w3_prior_vs_posterior": w3_diag,
        "z2_regression_gate": reg_report,
        "z4_primary_ph_z2": ew_results,
        "z4_new_ph_24": new_ph_results,
        "pos_z4_control_all_compatible": pos_z4_ctrl_ok,
        "invariant_checks_passed": inv_checks,
        "wall_seconds": round(wall_s, 2),
        "peak_rss_mb": round(peak_rss_mb, 2),
    }
    json_path = os.path.join(out_dir, "ew_smoothbin_desy5_results.json")
    with open(json_path, "w") as f:
        json.dump(summary, f, indent=2)
    print(f"\nSMOOTH-BIN DESY5 T0 COMPLETE in {wall_s:.2f}s (peak RSS {peak_rss_mb:.1f} MB), "
          f"{inv_checks}/{inv_checks} invariants PASS! Saved {json_path}", flush=True)


if __name__ == "__main__":
    main()
