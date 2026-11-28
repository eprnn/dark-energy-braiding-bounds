#!/usr/bin/env python3
"""
Card P Binding Addendum 2 (P-card/ADDENDUM-2.md SHA256 85756565)
Pure outward-rounded Arb (python-flint, 100-bit <= 256-bit, <= 512 closed cells)
ratio-sensitivity sweep across all 16 official DESI DR2 flat-CPL Cobaya chains.

Backed by Lean v4.24.0 machine-checked theorems in CardPAdd2Proof.lean:
  - cardPAdd2_admissibleU_mono_R, cardPAdd2_admissibleC1_mono_R, cardPAdd2_excluded_anti_R
  - cardPAdd2_C1_subset_U, cardPAdd2_excluded_U_to_C1
  - cardPAdd2_theta_ode_ineq, cardPAdd2_ode_barrier_step, cardPAdd2_ode_barrier_chain
  - cardPAdd2_theta_exclusion_U, cardPAdd2_theta_exclusion_C1
  - cardPAdd2_theta_compat_pointwise

Exact DESI pivot reparameterization (ZERO approximation):
  w_p := w0 + (1/4) * wa  (a_p = 3/4)
  1 + w(a) = (1 + w_p) + wa * (3/4 - a)
  X(a) = exp(-3*(1 + w_p)*N + 3*wa*(a - 1 - (3/4)*N))
Every exclusion and compatibility decision on Level E-Band is certified by pure
outward-rounded Arb interval arithmetic from exact decimal chain strings.
Compatibility certifies a SINGLE E-independent C^1 witness b_c(a) = tan(Theta(ln a))
shared across EVERY conserved background E in [E_lo, E_hi] (Addendum 2 §1.2).
"""

from __future__ import annotations

import hashlib
import heapq
import json
import math
import os
import statistics
import sys
import time
from decimal import Decimal, InvalidOperation
from typing import Dict, List, Optional, Tuple

import numpy as np
from flint import arb, ctx

# Working precision: 32 decimal digits (~106 bits <= 256-bit Addendum 2 §3.3 cap)
ctx.dps = 32
MAX_CELLS = 512

# Exact rationals for the 6-point ratio grid
R_GRID: List[Tuple[str, int, int]] = [
    ("0.02", 1, 50),
    ("0.04", 1, 25),
    ("0.05", 1, 20),
    ("0.06", 3, 50),
    ("0.08", 2, 25),
    ("0.10", 1, 10),
]
R_LABELS = [r[0] for r in R_GRID]
R_ARB = {lbl: arb(num) / arb(den) for lbl, num, den in R_GRID}
R_FLOAT = {lbl: num / den for lbl, num, den in R_GRID}

# Official frozen DESI DR2 flat-CPL chains (from P-card/CARD.md 44c6096e §1)
DATASETS: Dict[str, Tuple[str, List[Tuple[str, int, str]]]] = {
    "D_PP": (
        "pantheonplus",
        [
            ("chain.1.txt", 24049386, "db81d299d59051ae5e1e8f67952320e08a1644a4a1f8d19267705aee32798877"),
            ("chain.2.txt", 24118074, "442390266f6a3bfe88e9c7cd8e29d1e7cff47fc8582f3a3af80a6b40b9f83939"),
            ("chain.3.txt", 23704992, "1c92edf523df34784633f6852f7564f3d953203ae939d5d2e8cd4c3fd6f580ae"),
            ("chain.4.txt", 24407136, "b17dc02689c3a30dd34a96d91ac35180006f17d10b82331396ef55ce999594af"),
        ],
    ),
    "D_U3": (
        "union3",
        [
            ("chain.1.txt", 25731564, "f95d091203f615e1654ea9f4fea332db08fa66c59a5fe188b4915e67e1d73b11"),
            ("chain.2.txt", 26142996, "23aac58326257d207b8ee3699d21ed908e46238e42041d8c2ccf12fd85c8b839"),
            ("chain.3.txt", 25179828, "9e0998c5685e7552b94fd45e985dd137604f34692bebbc6fb922a1588669ab6a"),
            ("chain.4.txt", 26019756, "7710ababc2ab0c7fb5f3f67c8b790409703bce18707a2f99a1cd3fea531b4c20"),
        ],
    ),
    "D_Y5": (
        "desy5",
        [
            ("chain.1.txt", 14457000, "8c783ebf283a205b7f569ce36a6694a32646ced5e28fd3b4683742733f6165e0"),
            ("chain.2.txt", 14562228, "cd4f2ff3a66aa92aceecd47c8452520c2de09d887f231fc0df033cd68597a886"),
            ("chain.3.txt", 14544216, "f7f8dbf28ff23d371e0b987b938d321adb920f1a09e97f746b3c0bb2d6247a01"),
            ("chain.4.txt", 14427612, "4a3607867d34890832f431c4d61947e5572a72ff1a407141f4b8cb8d3d7ec769"),
        ],
    ),
    "D_noSN": (
        "no_sn",
        [
            ("chain.1.txt", 19346836, "c228de7bbaec19ddb22eec25c3dd7c40ef218976c020a7b55dd1c78dc3a638c5"),
            ("chain.2.txt", 19727892, "01bb30f43b3207d8575cc16354159fceff2ad4deffacc87964b0aef7f8e8ee44"),
            ("chain.3.txt", 20007272, "db12623c8c69c03ad219b28bbc517416fc941cbb1e717054344f30b4e43a4adc"),
            ("chain.4.txt", 19485152, "339312d9b7d3027147c38433fb4335cb9a12585776c4dfffc592c7c43af9a5ff"),
        ],
    ),
}

REQ_COLS = ["weight", "ombh2", "omch2", "H0", "omegam", "omegal", "w", "wa"]


def exact_ratio_lo(num: int, den: int, nd: int = 5) -> str:
    if den == 0:
        return "NA"
    scale = 10 ** nd
    q = (num * scale) // den
    return f"{q / scale:.{nd}f}"


def exact_ratio_hi(num: int, den: int, nd: int = 5) -> str:
    if den == 0:
        return "NA"
    scale = 10 ** nd
    q = (num * scale + den - 1) // den
    return f"{q / scale:.{nd}f}"


# =============================================================================
# 1. Pure Outward-Rounded Arb Level E-Band + Pivot (w_p, wa) + theta Core
# =============================================================================

N0_ARB = -arb(3).log()
PI_ARB = arb.pi()
NEG_PI_HALF_LO = arb(str((-PI_ARB / 2).lower()))
NEG_PI_FOURTH_LO = arb(str((-PI_ARB / 4).lower()))
POS_PI_FOURTH = PI_ARB / 4
ATAN2_ARB = arb(2).atan()
HALF_ARB = arb("0.5")
THREE_Q_ARB = arb("0.75")
THREE_ARB = arb(3)
FOUR_ARB = arb(4)
TWO_ARB = arb(2)

# Precompute cell geometry + pivot basis terms ONCE for every standard M <= 512
# Each cell entry: (Nj, Nj1, hj, h_box, a_inv3, a_inv4, c_wp_X, c_wa_X, c_wa_w)
CELL_GRIDS: Dict[int, List[Tuple[arb, arb, arb, arb, arb, arb, arb, arb, arb]]] = {}
for _M in (16, 32, 64, 128, 256):
    _h = (-N0_ARB) / arb(_M)
    _cells = []
    for _j in range(_M):
        _Nj = N0_ARB + _h * _j
        _Nj1 = N0_ARB + _h * (_j + 1) if _j + 1 < _M else arb(0)
        _hj = _Nj1 - _Nj
        _N_cell = _Nj.union(_Nj1)
        _a_box = _N_cell.exp()
        _a_inv3 = _a_box ** (-3)
        _a_inv4 = _a_box ** (-4)
        _c_wp_X = -THREE_ARB * _N_cell
        _c_wa_X = THREE_ARB * (_a_box - 1 - THREE_Q_ARB * _N_cell)
        _c_wa_w = THREE_Q_ARB - _a_box
        _cells.append((_Nj, _Nj1, _hj, arb(0).union(_hj), _a_inv3, _a_inv4, _c_wp_X, _c_wa_X, _c_wa_w))
    CELL_GRIDS[_M] = _cells


def eval_eps_D_precomp(
    a_inv3: arb,
    a_inv4: arb,
    c_wp_X: arb,
    c_wa_X: arb,
    c_wa_w: arb,
    Om_bc: arb,
    Om_de: arb,
    U0: arb,
    wp: arb,
    wa: arb,
    fixed_Om_m_E: Optional[arb] = None,
) -> Tuple[arb, arb]:
    """Exact Level E-Band enclosure of (eps, D_exact) in pivot coords (w_p, wa)."""
    one_p_w = (1 + wp) + wa * c_wa_w
    X_box = ((1 + wp) * c_wp_X + wa * c_wa_X).exp()
    if fixed_Om_m_E is None:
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
        eps_box = aE2p_box / (TWO_ARB * E2_box)
        D_box = (THREE_ARB * Om_de * X_box * one_p_w) / E2_box
    else:
        Om_ref = fixed_Om_m_E
        E2_box = Om_ref * a_inv3 + (1 - Om_ref) * X_box
        aE2p_box = -THREE_ARB * Om_ref * a_inv3 - THREE_ARB * (1 - Om_ref) * X_box * one_p_w
        eps_box = aE2p_box / (TWO_ARB * E2_box)
        D_box = (THREE_ARB * (Om_ref - Om_bc) * a_inv3 + THREE_ARB * (1 - Om_ref) * X_box * one_p_w) / E2_box
    return eps_box, D_box


def eval_eps_D_Nbox(
    N_box: arb,
    Om_bc: arb,
    Om_de: arb,
    U0: arb,
    wp: arb,
    wa: arb,
    fixed_Om_m_E: Optional[arb] = None,
) -> Tuple[arb, arb]:
    a_box = N_box.exp()
    return eval_eps_D_precomp(
        a_box ** (-3),
        a_box ** (-4),
        -THREE_ARB * N_box,
        THREE_ARB * (a_box - 1 - THREE_Q_ARB * N_box),
        THREE_Q_ARB - a_box,
        Om_bc,
        Om_de,
        U0,
        wp,
        wa,
        fixed_Om_m_E,
    )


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


def certify_excl_arb(
    Om_bc: arb,
    Om_de: arb,
    U0: arb,
    wp: arb,
    wa: arb,
    Rc_arb: arb,
    cls: str,
    M: int = 32,
    fixed_Om_m_E: Optional[arb] = None,
) -> Tuple[bool, int]:
    """
    Certify Level E-Band exclusion for EVERY parameter point in the Arb box
    using Lean `cardPAdd2_ode_barrier_chain` + `cardPAdd2_theta_exclusion_{U,C1}`.
    """
    assert M <= MAX_CELLS
    cells = CELL_GRIDS[M]
    if cls == "U":
        th_curr = NEG_PI_HALF_LO
        target = ATAN2_ARB
    else:
        th_curr = NEG_PI_FOURTH_LO
        target = POS_PI_FOURTH

    pi_half_guard = PI_ARB / 2 - arb("0.005")
    eps_backoffs = (arb("1e-8"), arb("1e-5"), arb("1e-3"), arb("1e-2"), arb("5e-2"))

    for j in range(M):
        Nj, Nj1, hj, h_box, a_inv3, a_inv4, c_wp_X, c_wa_X, c_wa_w = cells[j]
        eps_b, D_b = eval_eps_D_precomp(a_inv3, a_inv4, c_wp_X, c_wa_X, c_wa_w, Om_bc, Om_de, U0, wp, wa, fixed_Om_m_E)
        G0 = eval_G_only(eps_b, D_b, Rc_arb, th_curr)
        m_cand = arb(str((G0 - arb("1e-8")).lower()))
        certified_step = False
        for bo in eps_backoffs:
            th_box = th_curr + m_cand * h_box
            if not ((pi_half_guard - th_box) > 0):
                m_cand = arb(str(((pi_half_guard - th_curr) / hj).lower()))
                th_box = th_curr + m_cand * h_box
            G_box = eval_G_only(eps_b, D_b, Rc_arb, th_box)
            if (G_box - m_cand) > 0:
                certified_step = True
                break
            m_cand = arb(str((G_box - bo).lower()))
        if not certified_step:
            return False, j + 1
        th_curr = arb(str((th_curr + m_cand * hj).lower()))
        if (th_curr - target) > 0:
            return True, j + 1
    return False, M


def float_G_pivot(
    N: float,
    th: float,
    Om_bc: float,
    Om_de: float,
    U0: float,
    wp: float,
    wa: float,
    Rc: float,
    fixed_Om_m_E: Optional[float] = None,
) -> float:
    """Uncertified float hint ONLY (never used in any bound)."""
    a = math.exp(N)
    one_p_w = (1.0 + wp) + wa * (0.75 - a)
    X = math.exp(-3.0 * (1.0 + wp) * N + 3.0 * wa * (a - 1.0 - 0.75 * N))
    if fixed_Om_m_E is None:
        E2 = (Om_bc + U0) * (a ** -3) + Om_de * X
        aE2p = -3.0 * (Om_bc + U0) * (a ** -3) - 3.0 * Om_de * X * one_p_w
        eps = aE2p / (2.0 * E2)
        D = 3.0 * Om_de * X * one_p_w / E2
    else:
        E2 = fixed_Om_m_E * (a ** -3) + (1.0 - fixed_Om_m_E) * X
        aE2p = -3.0 * fixed_Om_m_E * (a ** -3) - 3.0 * (1.0 - fixed_Om_m_E) * X * one_p_w
        eps = aE2p / (2.0 * E2)
        D = (3.0 * (fixed_Om_m_E - Om_bc) * (a ** -3) + 3.0 * (1.0 - fixed_Om_m_E) * X * one_p_w) / E2
    s = math.sin(th)
    c = math.cos(th)
    return 0.5 * s * s + abs(s) * c / Rc - (1.0 + eps) * s * c - D * c * c


def float_G_box_upper(
    N: float,
    th: float,
    corners: List[Tuple[float, float, float, float, float]],
    Rc: float,
    fixed_Om_m_E: Optional[float] = None,
) -> float:
    """Uncertified float upper envelope over box corners ONLY for shooting candidate spline."""
    return max(float_G_pivot(N, th, ob, od, u0, wp, wa, Rc, fixed_Om_m_E) for ob, od, u0, wp, wa in corners)


def certify_compat_arb(
    Om_bc: arb,
    Om_de: arb,
    U0: arb,
    wp: arb,
    wa: arb,
    Rc_arb: arb,
    Rc_f: float,
    cls: str,
    M: int = 64,
    fixed_Om_m_E: Optional[arb] = None,
    n_starts: int = 2,
) -> Tuple[bool, int]:
    """
    Certify a SINGLE E-independent C^1 witness b_c(a) = tan(Theta(ln a))
    uniformly across the entire parameter box AND entire Level E-Band,
    backed by Lean theorem `cardPAdd2_theta_compat_pointwise`.
    Strictly obeys `<= MAX_CELLS` (512) closed cells total.
    """
    assert M <= MAX_CELLS
    th_lo_lim = -PI_ARB / 2 if cls == "U" else -POS_PI_FOURTH
    th_hi_lim = ATAN2_ARB if cls == "U" else POS_PI_FOURTH

    # 1. Exact constant b_c = 0 check
    ok0 = True
    for _, _, _, _, a_inv3, a_inv4, c_wp_X, c_wa_X, c_wa_w in CELL_GRIDS[32]:
        _, D_b = eval_eps_D_precomp(a_inv3, a_inv4, c_wp_X, c_wa_X, c_wa_w, Om_bc, Om_de, U0, wp, wa, fixed_Om_m_E)
        if not (D_b > 0):
            ok0 = False
            break
    if ok0:
        return True, 32

    # 2. Precompute base cell (eps_b, D_b) ONCE and shoot directly against EXACT Arb upper bound!
    # Because base_eps_D[j] already encloses the exact box + E-Band, shooting against
    # eval_G_only(eps_b, D_b, Rc_arb, th).upper() + margin tracks the true box envelope tightly!
    cells = CELL_GRIDS[M]
    base_eps_D = [
        eval_eps_D_precomp(c[4], c[5], c[6], c[7], c[8], Om_bc, Om_de, U0, wp, wa, fixed_Om_m_E)
        for c in cells
    ]
    # Fast float upper bounds of eps_b and D_b for ultra-fast guided shooting (ONLY to propose spline!)
    eps_lo_f = [float(e.lower()) for e, _ in base_eps_D]
    eps_hi_f = [float(e.upper()) for e, _ in base_eps_D]
    D_lo_f = [float(d.lower()) for _, d in base_eps_D]

    def g_upper_cell(j_idx: int, th_val: float) -> float:
        s = math.sin(th_val)
        c = math.cos(th_val)
        sc = s * c
        # Maximize -(1 + eps)*s*c over eps in [eps_lo, eps_hi] and -D*c^2 over D >= D_lo
        e_worst = eps_lo_f[j_idx] if sc >= 0.0 else eps_hi_f[j_idx]
        return 0.5 * s * s + abs(s) * c / Rc_f - (1.0 + e_worst) * sc - D_lo_f[j_idx] * c * c

    h_f = math.log(3.0) / M
    hi_lim_f = math.atan(2.0) if cls == "U" else 0.25 * math.pi

    if cls == "U":
        try_starts = [
            (-0.5 * math.pi + 0.005, 0.015),
            (-0.5 * math.pi + 0.002, 0.010),
            (-0.5 * math.pi + 0.0005, 0.005),
        ][:n_starts]
    else:
        try_starts = [
            (-0.25 * math.pi + 0.004, 0.015),
            (-0.25 * math.pi + 0.001, 0.008),
            (-0.25 * math.pi + 0.0002, 0.003),
        ][:n_starts]

    for th0_f, margin in try_starts:
        th = th0_f
        s0 = g_upper_cell(0, th) + margin
        s_nodes = [s0]
        ok_f = True
        for j in range(M):
            s1 = s0
            for _ in range(5):
                th1 = th + 0.5 * h_f * (s0 + s1)
                if th1 >= hi_lim_f - 1e-4 or th1 <= -0.5 * math.pi:
                    ok_f = False
                    break
                g_r = g_upper_cell(j, th1) if j + 1 == M else max(g_upper_cell(j, th1), g_upper_cell(j + 1, th1))
                s1 = g_r + margin
            if not ok_f:
                break
            th = th + 0.5 * h_f * (s0 + s1)
            if th >= hi_lim_f - 1e-4 or th <= -0.5 * math.pi:
                ok_f = False
                break
            s_nodes.append(s1)
            s0 = s1
        if not ok_f:
            continue

        # Pure outward-rounded Arb verification of the C^1 quadratic spline!
        s_arb = [arb(f"{sv:.12e}") for sv in s_nodes]
        th_curr = arb(f"{th0_f:.12e}")
        if not ((th_curr - th_lo_lim) > 0 and (th_hi_lim - th_curr) > 0):
            continue

        total_evals = 0
        ok_arb = True
        for j in range(M):
            Nj, Nj1, hj, _, _, _, _, _, _ = cells[j]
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
                    eps_b, D_b = base_eps_D[j]
                else:
                    N_sub = (Nj + hj * t0).union(Nj + hj * t1)
                    eps_b, D_b = eval_eps_D_Nbox(N_sub, Om_bc, Om_de, U0, wp, wa, fixed_Om_m_E)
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
# 2. Strict Chain Parser & Pre-Classification Regressions (§4.2)
# =============================================================================

def parse_chain_lines(lines: List[str], label: str) -> List[dict]:
    header_cols = None
    col_idx: Dict[str, int] = {}
    rows: List[dict] = []
    n_expected = None
    for lineno, raw in enumerate(lines, 1):
        s = raw.strip()
        if not s:
            continue
        if s.startswith("#"):
            if header_cols is None:
                cand = s.lstrip("#").strip().split()
                if all(c in cand for c in REQ_COLS):
                    header_cols = cand
                    n_expected = len(cand)
                    col_idx = {c: cand.index(c) for c in REQ_COLS}
            continue
        if header_cols is None:
            raise ValueError(f"{label}:{lineno}: data before valid header")
        toks = s.split()
        if len(toks) != n_expected:
            raise ValueError(f"{label}:{lineno}: width mismatch {len(toks)} != {n_expected}")
        vals_str = {c: toks[col_idx[c]] for c in REQ_COLS}
        vals_dec = {}
        for c, vs in vals_str.items():
            try:
                d = Decimal(vs)
            except InvalidOperation as e:
                raise ValueError(f"{label}:{lineno}: non-decimal {c}={vs}") from e
            if not d.is_finite():
                raise ValueError(f"{label}:{lineno}: non-finite {c}={vs}")
            vals_dec[c] = d
        w_dec = vals_dec["weight"]
        if w_dec <= 0 or w_dec != int(w_dec):
            raise ValueError(f"{label}:{lineno}: invalid integer weight {vals_str['weight']}")
        rows.append(
            {
                "w_int": int(w_dec),
                "ombh2_s": vals_str["ombh2"],
                "omch2_s": vals_str["omch2"],
                "H0_s": vals_str["H0"],
                "omegal_s": vals_str["omegal"],
                "w0_s": vals_str["w"],
                "wa_s": vals_str["wa"],
                "w0_d": vals_dec["w"],
                "wa_d": vals_dec["wa"],
            }
        )
    if header_cols is None:
        raise ValueError(f"{label}: missing valid header")
    return rows


def run_preclassification_regressions() -> dict:
    """Mandatory Addendum 2 §4.2 pre-classification regression tests."""
    rep: Dict[str, object] = {}

    bad_cases = [
        ("# weight ombh2 omch2 H0 omegam omegal w wa\n0 0.022 0.12 67.0 0.31 0.69 -0.8 -0.7\n", "zero_weight"),
        ("# weight ombh2 omch2 H0 omegam omegal w wa\n-2 0.022 0.12 67.0 0.31 0.69 -0.8 -0.7\n", "neg_weight"),
        ("# weight ombh2 omch2 H0 omegam omegal w wa\n1 NaN 0.12 67.0 0.31 0.69 -0.8 -0.7\n", "nan_coord"),
        ("# weight ombh2 omch2 H0 omegam omegal w wa\n1 0.022 0.12 67.0 0.31 0.69 -0.8\n", "short_row"),
    ]
    for txt, name in bad_cases:
        rejected = False
        try:
            parse_chain_lines(txt.splitlines(), name)
        except ValueError:
            rejected = True
        assert rejected, f"Parser failed to reject {name}"
    rep["parser_rejections"] = "4/4 PASS"

    # B1 (0.32): w0 = -0.752, wa = -0.86 => wp = -0.752 + (-0.86)/4 = -0.967
    b1_om, b1_de, b1_u0 = arb("0.32"), arb("0.68"), arb(0)
    b1_wa = arb("-0.86")
    b1_wp = arb("-0.752") + b1_wa / FOUR_ARB

    ex_u05, c_u05 = certify_excl_arb(b1_om, b1_de, b1_u0, b1_wp, b1_wa, R_ARB["0.05"], "U", M=128)
    assert ex_u05 and c_u05 <= MAX_CELLS
    ex_u06, c_u06 = certify_excl_arb(b1_om, b1_de, b1_u0, b1_wp, b1_wa, R_ARB["0.06"], "U", M=256)
    assert ex_u06 and c_u06 <= MAX_CELLS
    cm_u08, c_u08 = certify_compat_arb(b1_om, b1_de, b1_u0, b1_wp, b1_wa, R_ARB["0.08"], 0.08, "U", M=128, n_starts=3)
    assert cm_u08 and c_u08 <= MAX_CELLS
    cm_u10, c_u10 = certify_compat_arb(b1_om, b1_de, b1_u0, b1_wp, b1_wa, R_ARB["0.10"], 0.10, "U", M=128, n_starts=3)
    assert cm_u10 and c_u10 <= MAX_CELLS
    ex_c10, c_c10 = certify_excl_arb(b1_om, b1_de, b1_u0, b1_wp, b1_wa, R_ARB["0.10"], "C1", M=256)
    assert ex_c10 and c_c10 <= MAX_CELLS

    rep["B1_032"] = {
        "U_0.05_excl": [ex_u05, c_u05],
        "U_0.06_excl": [ex_u06, c_u06],
        "U_0.08_regular_compat": [cm_u08, c_u08],
        "U_0.10_regular_compat": [cm_u10, c_u10],
        "C1_0.10_excl": [ex_c10, c_c10],
    }

    cm_b30, c_b30 = certify_compat_arb(
        arb("0.30"), arb("0.68"), arb(0), b1_wp, b1_wa,
        R_ARB["0.02"], 0.02, "C1", M=64, fixed_Om_m_E=arb("0.32"),
    )
    assert cm_b30 and c_b30 <= MAX_CELLS

    dp_wa = arb("-0.10")
    dp_wp = arb("-0.85") + dp_wa / FOUR_ARB
    cm_dpos, c_dpos = certify_compat_arb(
        arb("0.31"), arb("0.689"), arb("0.001"), dp_wp, dp_wa,
        R_ARB["0.02"], 0.02, "C1", M=64,
    )
    assert cm_dpos and c_dpos <= MAX_CELLS

    rep["B1_030_fixedE_C1_0.02_compat"] = [cm_b30, c_b30]
    rep["Dpos_synth_C1_0.02_compat"] = [cm_dpos, c_dpos]
    return rep


# =============================================================================
# 3. Verified Dyadic Outer-Envelope Arrays & Fast Pivot KD-Tree Certifier
# =============================================================================

def verify_and_load_all_datasets() -> Tuple[Dict[str, List[List[dict]]], Dict[str, str]]:
    all_data: Dict[str, List[List[dict]]] = {}
    verified_digests: Dict[str, str] = {}
    for ds_name, (folder, files) in DATASETS.items():
        chains = []
        for fname, expected_bytes, expected_sha in files:
            fpath = os.path.join(folder, fname)
            with open(fpath, "rb") as f:
                raw = f.read()
            assert len(raw) == expected_bytes, f"{ds_name}/{fname} size mismatch"
            digest = hashlib.sha256(raw).hexdigest()
            assert digest == expected_sha, f"{ds_name}/{fname} SHA-256 mismatch"
            verified_digests[f"{ds_name}/{fname}"] = digest
            rows = parse_chain_lines(raw.decode("utf-8").splitlines(), f"{ds_name}/{fname}")
            chains.append(rows)
        all_data[ds_name] = chains
    return all_data, verified_digests


def verified_dyadic_hull(x: arb) -> Tuple[float, float]:
    """
    Return exact IEEE 754 dyadic floats (lo, hi) STRICTLY verified in Arb to satisfy
    arb(lo) <= x <= arb(hi) (zero approximation error!).
    """
    lo = math.nextafter(math.nextafter(float(x.lower()), -math.inf), -math.inf)
    hi = math.nextafter(math.nextafter(float(x.upper()), math.inf), math.inf)
    while not ((x - arb(lo)) >= 0):
        lo = math.nextafter(lo, -math.inf)
    while not ((arb(hi) - x) >= 0):
        hi = math.nextafter(hi, math.inf)
    return lo, hi


def vectorized_float_hint(
    ob_arr: np.ndarray,
    od_arr: np.ndarray,
    u0_arr: np.ndarray,
    wp_arr: np.ndarray,
    wa_arr: np.ndarray,
    Rc_f: float,
    cls: str,
) -> np.ndarray:
    """Fast vectorized RK2 float hint ONLY for choosing KD-tree split geometry (NEVER for bounds!)."""
    n = len(ob_arr)
    N0 = -math.log(3.0)
    steps = 36
    h = -N0 / steps
    th = np.full(n, -0.5 * math.pi if cls == "U" else -0.25 * math.pi, dtype=np.float64)
    target = math.atan(2.0) if cls == "U" else 0.25 * math.pi
    inv_Rc = 1.0 / Rc_f
    u0_pos = np.maximum(0.0, u0_arr)
    om_tot = ob_arr + u0_pos
    done = np.zeros(n, dtype=bool)
    score = np.zeros(n, dtype=np.float64)

    def eval_G_vec(N_val: float, th_v: np.ndarray, mask: np.ndarray) -> np.ndarray:
        a = math.exp(N_val)
        a_inv3 = a ** (-3.0)
        c_wa_w = 0.75 - a
        c_wa_X = 3.0 * (a - 1.0 - 0.75 * N_val)
        c_wp_X = -3.0 * N_val
        wp_m = wp_arr[mask]
        wa_m = wa_arr[mask]
        om_m = om_tot[mask]
        od_m = od_arr[mask]
        one_p_w = (1.0 + wp_m) + wa_m * c_wa_w
        X = np.exp((1.0 + wp_m) * c_wp_X + wa_m * c_wa_X)
        E2 = om_m * a_inv3 + od_m * X
        aE2p = -3.0 * om_m * a_inv3 - 3.0 * od_m * X * one_p_w
        eps = aE2p / (2.0 * E2)
        D = 3.0 * od_m * X * one_p_w / E2
        s = np.sin(th_v)
        c = np.cos(th_v)
        return 0.5 * s * s + np.abs(s) * c * inv_Rc - (1.0 + eps) * s * c - D * c * c

    for j in range(steps):
        active = ~done
        if not np.any(active):
            break
        Nj = N0 + j * h
        th_a = th[active]
        k1 = eval_G_vec(Nj, th_a, active)
        th_mid = np.minimum(1.56, th_a + 0.5 * h * k1)
        k2 = eval_G_vec(Nj + 0.5 * h, th_mid, active)
        th_new = th_a + h * k2
        th[active] = th_new
        hit = active.copy()
        hit[active] = th_new > (target + 0.15)
        if np.any(hit):
            score[hit] = 0.15 + (steps - j) * 0.05
            done[hit] = True

    rem = ~done
    score[rem] = th[rem] - target
    return score


class PoolArrays:
    """Verified dyadic outer-bound arrays for O(1)-C-speed exact Arb box enclosure."""
    def __init__(self, n: int) -> None:
        self.w_total = np.zeros(n, dtype=np.int64)
        self.valid = np.zeros(n, dtype=bool)
        self.ob_lo = np.zeros(n, dtype=np.float64)
        self.ob_hi = np.zeros(n, dtype=np.float64)
        self.od_lo = np.zeros(n, dtype=np.float64)
        self.od_hi = np.zeros(n, dtype=np.float64)
        self.u0_lo = np.zeros(n, dtype=np.float64)
        self.u0_hi = np.zeros(n, dtype=np.float64)
        self.wp_lo = np.zeros(n, dtype=np.float64)
        self.wp_hi = np.zeros(n, dtype=np.float64)
        self.wa_lo = np.zeros(n, dtype=np.float64)
        self.wa_hi = np.zeros(n, dtype=np.float64)

    def box_arb(self, idxs: np.ndarray) -> Tuple[arb, arb, arb, arb, arb, bool]:
        """Exact outward-rounded Arb box enclosing EVERY row in `idxs` (strictly verified!)."""
        valid_all = bool(np.all(self.valid[idxs]))
        ob = arb(float(self.ob_lo[idxs].min())).union(arb(float(self.ob_hi[idxs].max())))
        od = arb(float(self.od_lo[idxs].min())).union(arb(float(self.od_hi[idxs].max())))
        u0 = arb(float(self.u0_lo[idxs].min())).union(arb(float(self.u0_hi[idxs].max())))
        wp = arb(float(self.wp_lo[idxs].min())).union(arb(float(self.wp_hi[idxs].max())))
        wa = arb(float(self.wa_lo[idxs].min())).union(arb(float(self.wa_hi[idxs].max())))
        return ob, od, u0, wp, wa, valid_all


def certify_subset_kdtree(
    pa: PoolArrays,
    undecided_idxs: np.ndarray,
    cls: str,
    r_lbl: str,
    max_boxes: int = 2200,
) -> Tuple[List[int], List[int], dict]:
    """
    Adaptive pivot-space KD-tree pure-Arb certifier for one (cls, R_c) pair.
    """
    if len(undecided_idxs) == 0:
        return [], [], {"boxes_tested": 0, "excl_boxes": 0, "compat_boxes": 0, "max_cells": 0}

    Rc_arb = R_ARB[r_lbl]
    Rc_f = R_FLOAT[r_lbl]

    # Vectorized uncertified float hint ONLY for spatial box partitioning
    ob_m = 0.5 * (pa.ob_lo[undecided_idxs] + pa.ob_hi[undecided_idxs])
    od_m = 0.5 * (pa.od_lo[undecided_idxs] + pa.od_hi[undecided_idxs])
    u0_m = 0.5 * (pa.u0_lo[undecided_idxs] + pa.u0_hi[undecided_idxs])
    wp_m = 0.5 * (pa.wp_lo[undecided_idxs] + pa.wp_hi[undecided_idxs])
    wa_m = 0.5 * (pa.wa_lo[undecided_idxs] + pa.wa_hi[undecided_idxs])
    sc_sub = vectorized_float_hint(ob_m, od_m, u0_m, wp_m, wa_m, Rc_f, cls)

    # Full-length lookup array for fast indexing
    n_pool = len(pa.w_total)
    scores_all = np.zeros(n_pool, dtype=np.float64)
    scores_all[undecided_idxs] = sc_sub

    # Separate E and C priority queues so neither direction ever starves the other!
    pos_mask = sc_sub > 0.0
    pos_idxs = undecided_idxs[pos_mask]
    neg_idxs = undecided_idxs[~pos_mask]

    excl_out: List[int] = []
    compat_out: List[int] = []
    boxes_tested = 0
    excl_boxes = 0
    compat_boxes = 0
    max_cells_used = 0

    # Weight-proportional E/C pile budgets (with >=15% floor on each non-empty pile)
    piles = []
    if len(pos_idxs) > 0 and len(neg_idxs) > 0:
        w_pos = int(pa.w_total[pos_idxs].sum())
        w_neg = int(pa.w_total[neg_idxs].sum())
        frac_e = max(0.15, min(0.85, w_pos / max(1, w_pos + w_neg)))
        cap_e = max(1, int(round(max_boxes * frac_e)))
        cap_c = max(1, max_boxes - cap_e)
        piles.append(("E", pos_idxs, cap_e))
        piles.append(("C", neg_idxs, cap_c))
    elif len(pos_idxs) > 0:
        piles.append(("E", pos_idxs, max_boxes))
    elif len(neg_idxs) > 0:
        piles.append(("C", neg_idxs, max_boxes))

    for hint_dir, root_idxs, pile_cap in piles:
        pq: List[Tuple[int, int, np.ndarray]] = []
        seq = 0
        heapq.heappush(pq, (-int(pa.w_total[root_idxs].sum()), seq, root_idxs))
        seq += 1
        pile_tested = 0
        while pq and pile_tested < pile_cap:
            _, _, idxs = heapq.heappop(pq)
            pile_tested += 1
            boxes_tested += 1
            ob, od, u0, wp, wa, valid_all = pa.box_arb(idxs)
            if not valid_all:
                val_idxs = idxs[pa.valid[idxs]]
                if len(val_idxs) > 0 and len(val_idxs) < len(idxs):
                    heapq.heappush(pq, (-int(pa.w_total[val_idxs].sum()), seq, val_idxs))
                    seq += 1
                continue

            n_rows = len(idxs)
            wp_r = float(wp.rad())
            wa_r = float(wa.rad())
            ob_r = float(ob.rad())
            box_diam = max(wp_r, wa_r * 0.15, ob_r * 3.0)

            if hint_dir == "E":
                M_try = 32 if box_diam > 0.025 else (64 if box_diam > 0.008 else 128)
                ok, c_used = certify_excl_arb(ob, od, u0, wp, wa, Rc_arb, cls, M=M_try)
                max_cells_used = max(max_cells_used, c_used)
                if ok:
                    excl_out.extend(idxs.tolist())
                    excl_boxes += 1
                    continue
                if box_diam < 0.012 and M_try < 256:
                    ok, c_used = certify_excl_arb(ob, od, u0, wp, wa, Rc_arb, cls, M=256)
                    max_cells_used = max(max_cells_used, c_used)
                    if ok:
                        excl_out.extend(idxs.tolist())
                        excl_boxes += 1
                        continue
                if n_rows <= 4 or box_diam < 0.004:
                    ok_c, c_c = certify_compat_arb(ob, od, u0, wp, wa, Rc_arb, Rc_f, cls, M=64, n_starts=2)
                    max_cells_used = max(max_cells_used, c_c)
                    if ok_c:
                        compat_out.extend(idxs.tolist())
                        compat_boxes += 1
                        continue
            else:
                if box_diam > 0.025:
                    ok, c_used = certify_compat_arb(ob, od, u0, wp, wa, Rc_arb, Rc_f, cls, M=64, n_starts=1)
                elif box_diam > 0.012:
                    ok, c_used = certify_compat_arb(ob, od, u0, wp, wa, Rc_arb, Rc_f, cls, M=64, n_starts=2)
                else:
                    ok, c_used = certify_compat_arb(ob, od, u0, wp, wa, Rc_arb, Rc_f, cls, M=128, n_starts=3)
                max_cells_used = max(max_cells_used, c_used)
                if ok:
                    compat_out.extend(idxs.tolist())
                    compat_boxes += 1
                    continue
                if n_rows <= 4 or box_diam < 0.004:
                    ok_e, c_e = certify_excl_arb(ob, od, u0, wp, wa, Rc_arb, cls, M=256)
                    max_cells_used = max(max_cells_used, c_e)
                    if ok_e:
                        excl_out.extend(idxs.tolist())
                        excl_boxes += 1
                        continue

            if n_rows <= 1:
                continue

            wp_v = pa.wp_lo[idxs]
            wa_v = pa.wa_lo[idxs]
            ob_v = pa.ob_lo[idxs]
            sc_v = scores_all[idxs]

            spans = [
                ((float(wp_v.max() - wp_v.min())) / 0.03, wp_v),
                ((float(wa_v.max() - wa_v.min())) / 0.35, wa_v),
                ((float(ob_v.max() - ob_v.min())) / 0.015, ob_v),
                ((float(sc_v.max() - sc_v.min())) / 0.08, sc_v),
            ]
            _, best_arr = max(spans, key=lambda x: x[0])
            order = np.argsort(best_arr, kind="mergesort")
            mid = len(order) // 2
            left = idxs[order[:mid]]
            right = idxs[order[mid:]]
            if len(left) > 0:
                heapq.heappush(pq, (-int(pa.w_total[left].sum()), seq, left))
                seq += 1
            if len(right) > 0:
                heapq.heappush(pq, (-int(pa.w_total[right].sum()), seq, right))
                seq += 1

    stats = {
        "boxes_tested": boxes_tested,
        "excl_boxes": excl_boxes,
        "compat_boxes": compat_boxes,
        "max_cells": max_cells_used,
    }
    return excl_out, compat_out, stats


# =============================================================================
# 4. Aggregation, SE, Invariants & Reporting
# =============================================================================

def compute_batch_se(weights: List[int], flags_num: List[int], flags_den: List[int], n_blocks: int = 20) -> Optional[float]:
    n = len(weights)
    if n < n_blocks:
        return None
    block_vals = []
    for b in range(n_blocks):
        i0 = (b * n) // n_blocks
        i1 = ((b + 1) * n) // n_blocks
        num_b = 0
        den_b = 0
        for i in range(i0, i1):
            if flags_den[i]:
                den_b += weights[i]
                if flags_num[i]:
                    num_b += weights[i]
        if den_b > 0:
            block_vals.append(num_b / den_b)
    if len(block_vals) < 2:
        return None
    return statistics.stdev(block_vals) / math.sqrt(len(block_vals))


def summarize_dataset_trim(
    chains: List[List[dict]],
    state_arr: np.ndarray,
    trim_frac: float,
) -> dict:
    """
    state_arr has shape (n_pool, 2, 6) with int8 codes:
      +1 = certified EXCLUDED, -1 = certified COMPATIBLE, 0 = UNRESOLVED.
    """
    trimmed_chains = [ch[int(math.floor(trim_frac * len(ch))):] for ch in chains]
    W_tot = W_ph = W_cross = W_pos = 0
    chain_pops = []
    for ch in trimmed_chains:
        c_tot = c_ph = c_cross = c_pos = 0
        for r in ch:
            w = r["w_int"]
            c_tot += w
            if r["is_ph"]:
                c_ph += w
            if r["is_cross"]:
                c_cross += w
            if r["is_pos"]:
                c_pos += w
        chain_pops.append({"W": c_tot, "W_ph": c_ph, "W_cross": c_cross, "W_pos": c_pos})
        W_tot += c_tot
        W_ph += c_ph
        W_cross += c_cross
        W_pos += c_pos

    grid_out: Dict[str, Dict[str, dict]] = {"U": {}, "C1": {}}
    for ci_cls, cls in enumerate(("U", "C1")):
        for ri, r_lbl in enumerate(R_LABELS):
            st_vec = state_arr[:, ci_cls, ri]
            res_entry: Dict[str, object] = {}
            for pop_name, pop_field in (("ALL", None), ("D_ph", "is_ph"), ("D_cross", "is_cross"), ("D_pos", "is_pos")):
                w_den = w_ex = w_cm = 0
                ch_lo_list = []
                ch_hi_list = []
                ch_details = []
                all_w = []
                all_ex_f = []
                all_uc_f = []
                all_den_f = []

                for ci, ch in enumerate(trimmed_chains):
                    cd = ce = cc = 0
                    for r in ch:
                        in_p = True if pop_field is None else r[pop_field]
                        w = r["w_int"]
                        st = int(st_vec[r["uid"]])
                        all_w.append(w)
                        all_den_f.append(1 if in_p else 0)
                        all_ex_f.append(1 if (in_p and st == 1) else 0)
                        all_uc_f.append(1 if (in_p and st != -1) else 0)
                        if in_p:
                            cd += w
                            if st == 1:
                                ce += w
                            elif st == -1:
                                cc += w
                    w_den += cd
                    w_ex += ce
                    w_cm += cc
                    c_lo = ce / cd if cd > 0 else 0.0
                    c_hi = (cd - cc) / cd if cd > 0 else 1.0
                    ch_lo_list.append(c_lo)
                    ch_hi_list.append(c_hi)
                    ch_details.append({
                        "chain": ci + 1,
                        "W": cd,
                        "W_excl": ce,
                        "W_compat": cc,
                        "W_unres": cd - ce - cc,
                        "lo_out5": exact_ratio_lo(ce, cd, 5),
                        "hi_out5": exact_ratio_hi(cd - cc, cd, 5),
                    })

                w_un = w_den - w_ex - w_cm
                assert w_un >= 0
                bc_se_lo = statistics.stdev(ch_lo_list) / 2.0 if len(ch_lo_list) == 4 else None
                bc_se_hi = statistics.stdev(ch_hi_list) / 2.0 if len(ch_hi_list) == 4 else None
                bm_se_lo = compute_batch_se(all_w, all_ex_f, all_den_f, 20)
                bm_se_hi = compute_batch_se(all_w, all_uc_f, all_den_f, 20)

                res_entry[pop_name] = {
                    "W": w_den,
                    "W_excl": w_ex,
                    "W_compat": w_cm,
                    "W_unres": w_un,
                    "lo_out5": exact_ratio_lo(w_ex, w_den, 5),
                    "hi_out5": exact_ratio_hi(w_den - w_cm, w_den, 5),
                    "lo_out6": exact_ratio_lo(w_ex, w_den, 6),
                    "hi_out6": exact_ratio_hi(w_den - w_cm, w_den, 6),
                    "unres_ceil5": exact_ratio_hi(w_un, w_den, 5),
                    "between_chain_se_lo": round(bc_se_lo, 6) if bc_se_lo is not None else None,
                    "between_chain_se_hi": round(bc_se_hi, 6) if bc_se_hi is not None else None,
                    "batch20_se_lo": round(bm_se_lo, 6) if bm_se_lo is not None else None,
                    "batch20_se_hi": round(bm_se_hi, 6) if bm_se_hi is not None else None,
                    "chains": ch_details,
                }
            grid_out[cls][r_lbl] = res_entry

    return {
        "populations": {
            "W": W_tot,
            "W_ph": W_ph,
            "W_cross": W_cross,
            "W_pos": W_pos,
            "frac_ph_lo5": exact_ratio_lo(W_ph, W_tot, 5),
            "frac_ph_hi5": exact_ratio_hi(W_ph, W_tot, 5),
            "frac_cross_lo5": exact_ratio_lo(W_cross, W_tot, 5),
            "frac_cross_hi5": exact_ratio_hi(W_cross, W_tot, 5),
            "frac_pos_lo5": exact_ratio_lo(W_pos, W_tot, 5),
            "frac_pos_hi5": exact_ratio_hi(W_pos, W_tot, 5),
            "chains": chain_pops,
        },
        "grid": grid_out,
    }


def verify_grid_invariants(results: dict) -> dict:
    checks = 0
    for ds_name, ds_val in results["datasets"].items():
        for trim_name, trim_val in ds_val.items():
            grid = trim_val["grid"]
            for pop in ("ALL", "D_ph", "D_cross", "D_pos"):
                for cls in ("U", "C1"):
                    for i in range(len(R_LABELS) - 1):
                        r1, r2 = R_LABELS[i], R_LABELS[i + 1]
                        e1, c1 = grid[cls][r1][pop]["W_excl"], grid[cls][r1][pop]["W_compat"]
                        e2, c2 = grid[cls][r2][pop]["W_excl"], grid[cls][r2][pop]["W_compat"]
                        assert e1 >= e2, f"R-mono excl failed: {ds_name} {trim_name} {cls} {r1}->{r2} {pop}"
                        assert c1 <= c2, f"R-mono compat failed: {ds_name} {trim_name} {cls} {r1}->{r2} {pop}"
                        checks += 2
                for r_lbl in R_LABELS:
                    eu, cu = grid["U"][r_lbl][pop]["W_excl"], grid["U"][r_lbl][pop]["W_compat"]
                    ec, cc = grid["C1"][r_lbl][pop]["W_excl"], grid["C1"][r_lbl][pop]["W_compat"]
                    assert ec >= eu, f"C1/U excl failed: {ds_name} {trim_name} {r_lbl} {pop}"
                    assert cu >= cc, f"C1/U compat failed: {ds_name} {trim_name} {r_lbl} {pop}"
                    checks += 2
                if pop == "D_pos":
                    for cls in ("U", "C1"):
                        for r_lbl in R_LABELS:
                            d = grid[cls][r_lbl]["D_pos"]
                            assert d["W_compat"] == d["W"] and d["W_excl"] == 0
                            checks += 1
    return {"invariant_checks_passed": checks, "status": "ALL PASS"}


def main() -> None:
    t0 = time.time()
    out_dir = sys.argv[1] if len(sys.argv) > 1 else os.path.dirname(os.path.abspath(__file__))

    print("[1/5] Running mandatory Addendum 2 §4.2 pre-classification regressions...")
    reg_report = run_preclassification_regressions()
    print(f"      Regressions PASS ({time.time() - t0:.2f}s): {json.dumps(reg_report)}")

    print("[2/5] Verifying SHA-256 of all 16 official DESI DR2 flat-CPL chains and building verified Arb hulls...")
    all_data, verified_digests = verify_and_load_all_datasets()

    unique_map: Dict[Tuple[str, str, str, str, str, str], int] = {}
    unique_specs: List[Tuple[str, str, str, str, str, str, bool]] = []
    w_totals: List[int] = []
    total_rows = 0

    for ds_name, chains in all_data.items():
        for ch in chains:
            for r in ch:
                total_rows += 1
                w0_d, wa_d = r["w0_d"], r["wa_d"]
                e1 = Decimal(1) + w0_d
                e3 = Decimal(3) + Decimal(3) * w0_d + Decimal(2) * wa_d
                r["is_ph"] = (e1 < 0) or (e3 < 0)
                r["is_cross"] = (e1 * e3) < 0
                r["is_pos"] = (e1 > 0) and (e3 > 0)

                tup = (r["ombh2_s"], r["omch2_s"], r["H0_s"], r["omegal_s"], r["w0_s"], r["wa_s"])
                uid = unique_map.get(tup)
                if uid is None:
                    uid = len(unique_specs)
                    unique_map[tup] = uid
                    unique_specs.append((*tup, r["is_pos"]))
                    w_totals.append(r["w_int"])
                else:
                    w_totals[uid] += r["w_int"]
                r["uid"] = uid

    n_pool = len(unique_specs)
    pa = PoolArrays(n_pool)
    state_arr = np.zeros((n_pool, 2, len(R_LABELS)), dtype=np.int8)
    n_dpos_uid = 0

    for uid, (omb_s, omc_s, H0_s, omde_s, w0_s, wa_s, is_pos) in enumerate(unique_specs):
        pa.w_total[uid] = w_totals[uid]
        omb = arb(omb_s)
        omc = arb(omc_s)
        h = arb(H0_s) / arb(100)
        Om_bc = (omb + omc) / (h ** 2)
        Om_de = arb(omde_s)
        U0 = arb(1) - Om_bc - Om_de
        w0 = arb(w0_s)
        wa = arb(wa_s)
        wp = w0 + wa / FOUR_ARB
        valid = bool((U0 >= 0) and (Om_de > 0))
        pa.valid[uid] = valid
        pa.ob_lo[uid], pa.ob_hi[uid] = verified_dyadic_hull(Om_bc)
        pa.od_lo[uid], pa.od_hi[uid] = verified_dyadic_hull(Om_de)
        pa.u0_lo[uid], pa.u0_hi[uid] = verified_dyadic_hull(U0)
        pa.wp_lo[uid], pa.wp_hi[uid] = verified_dyadic_hull(wp)
        pa.wa_lo[uid], pa.wa_hi[uid] = verified_dyadic_hull(wa)
        if is_pos and valid:
            n_dpos_uid += 1
            state_arr[uid, :, :] = -1

    print(
        f"      Loaded {total_rows} chain rows -> {n_pool} unique parameter rows, "
        f"{n_dpos_uid} D_pos seeded ({time.time() - t0:.1f}s)"
    )

    def propagate_excl(idxs: List[int], cls_i: int, r_idx: int) -> None:
        if not idxs:
            return
        arr = np.array(idxs, dtype=np.int64)
        target_cls = (0, 1) if cls_i == 0 else (1,)
        for tc in target_cls:
            sub = state_arr[arr, tc, : r_idx + 1]
            assert not np.any(sub == -1), f"CONTRADICTION excl vs compat cls={tc} r<={r_idx}"
            state_arr[arr, tc, : r_idx + 1] = 1

    def propagate_compat(idxs: List[int], cls_i: int, r_idx: int) -> None:
        if not idxs:
            return
        arr = np.array(idxs, dtype=np.int64)
        target_cls = (1, 0) if cls_i == 1 else (0,)
        for tc in target_cls:
            sub = state_arr[arr, tc, r_idx:]
            assert not np.any(sub == 1), f"CONTRADICTION compat vs excl cls={tc} r>={r_idx}"
            state_arr[arr, tc, r_idx:] = -1

    # Optimal binary-search schedule to propagate maximal sound monotonicity!
    eval_schedule = [
        ("U", 0, 3, 16000),   # U, 0.06
        ("U", 0, 4, 24000),   # U, 0.08
        ("U", 0, 2, 5500),    # U, 0.05
        ("U", 0, 5, 2500),    # U, 0.10
        ("U", 0, 1, 3000),    # U, 0.04
        ("U", 0, 0, 1500),    # U, 0.02
        ("C1", 1, 5, 20000),  # C1, 0.10
        ("C1", 1, 4, 5500),   # C1, 0.08
        ("C1", 1, 3, 3000),   # C1, 0.06
        ("C1", 1, 2, 1800),   # C1, 0.05
        ("C1", 1, 1, 1200),   # C1, 0.04
        ("C1", 1, 0, 800),    # C1, 0.02
    ]

    print("[3/5] Running pure-Arb pivot KD-tree certification across all 12 (class, R_c) grid points...")
    cert_stats = {}
    tot_w = int(pa.w_total.sum())
    for cls, cls_i, r_idx, max_b in eval_schedule:
        r_lbl = R_LABELS[r_idx]
        t_step = time.time()
        undecided = np.nonzero(state_arr[:, cls_i, r_idx] == 0)[0]
        ex_ids, cm_ids, st_info = certify_subset_kdtree(pa, undecided, cls, r_lbl, max_boxes=max_b)
        propagate_excl(ex_ids, cls_i, r_idx)
        propagate_compat(cm_ids, cls_i, r_idx)
        rem_mask = state_arr[:, cls_i, r_idx] == 0
        rem_uids = int(rem_mask.sum())
        rem_w = int(pa.w_total[rem_mask].sum())
        st_info["undecided_in"] = int(len(undecided))
        st_info["newly_excl"] = len(ex_ids)
        st_info["newly_compat"] = len(cm_ids)
        st_info["remaining_uids"] = rem_uids
        st_info["remaining_weight_frac"] = round(rem_w / tot_w, 6)
        st_info["elapsed_s"] = round(time.time() - t_step, 2)
        cert_stats[f"{cls}_{r_lbl}"] = st_info
        print(
            f"      ({cls:2s}, R={r_lbl}): in={len(undecided):6d} -> +excl={len(ex_ids):6d}, +compat={len(cm_ids):6d}, "
            f"rem_w={100*rem_w/tot_w:.3f}%, boxes={st_info['boxes_tested']}, max_cells={st_info['max_cells']} "
            f"({st_info['elapsed_s']}s)",
            flush=True,
        )

    print("[4/5] Aggregating exact weighted brackets, chainwise SE, and verifying all invariants...")
    output = {
        "card": "P-card/ADDENDUM-2.md",
        "card_sha256": "8575656522fad5a55b1e0125ad2ffb62ea552fbdc19e679a8adc9522bebb237b",
        "parent_card_sha256": "44c6096ed61daa175f8616ac26d76c487913145c093bd02a565266d1fca6b3ca",
        "precision_dps": ctx.dps,
        "max_cells_budget": MAX_CELLS,
        "verified_input_sha256": verified_digests,
        "preclassification_regressions": reg_report,
        "certification_stats": cert_stats,
        "datasets": {},
    }
    for ds_name, chains in all_data.items():
        output["datasets"][ds_name] = {
            "T0": summarize_dataset_trim(chains, state_arr, 0.0),
            "T30": summarize_dataset_trim(chains, state_arr, 0.30),
        }

    inv_rep = verify_grid_invariants(output)
    output["invariant_verification"] = inv_rep
    output["total_elapsed_s"] = round(time.time() - t0, 2)
    print(f"      Invariants: {inv_rep}")

    out_json = os.path.join(out_dir, "p_add2_certified_results.json")
    with open(out_json, "w", encoding="utf-8") as f:
        json.dump(output, f, indent=2)
    print(f"[5/5] Wrote certified results to {out_json} (total {output['total_elapsed_s']}s)")

    print("\n=== SUMMARY: Level E-Band, T0, Conditional on D_ph [W_excl/W_ph, 1 - W_compat/W_ph] ===")
    for cls in ("U", "C1"):
        print(f"\nClass {cls}:")
        hdr = "  R_c  |      D_PP           |      D_U3           |      D_Y5           |     D_noSN"
        print(hdr)
        print("  " + "-" * (len(hdr) - 2))
        for rl in R_LABELS:
            cols = []
            for ds in ("D_PP", "D_U3", "D_Y5", "D_noSN"):
                g = output["datasets"][ds]["T0"]["grid"][cls][rl]["D_ph"]
                cols.append(f"[{g['lo_out5']}, {g['hi_out5']}]")
            print(f"  {rl} | " + " | ".join(cols))


if __name__ == "__main__":
    main()
