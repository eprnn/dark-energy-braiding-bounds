#!/usr/bin/env python3
"""
Earlier-Window Protocol (PROTOCOL-CANDIDATE.md SHA256 8d945c27) — Flat-CPL Arm (DESY5 T0)
Pure Outward-Rounded Arb (python-flint) Certification comparing z in [0, 2] vs z in [0, 4].

Strictly enforces:
  1. Mandatory [0, 2] regression gate reproducing the v1 CPL DESY5 T0 reference brackets
     BEFORE classifying any [0, 4] row.
  2. Original z <= 2 phantom denominator (W_ph = 170,346) preserved for all primary & paired metrics;
     newly phantom histories in (2, 4] reported strictly separately; always non-phantom z <= 4 control [0, 0].
  3. Classes U first, then C1 on the frozen 9-point grid {.06,.08,.10,.12,.14,.16,.18,.20,.22}.
  4. Explicit separation of direct [0, 4] exclusions vs restriction-monotonic transfer from [0, 2],
     with strict zero-conflict assertions on restriction monotonicity, ratio monotonicity, and C1 subset U.
  5. CPL extension z > 2.3 explicitly labeled extrapolation (same 2-parameter w0 + wa(1-a) law).
"""

from __future__ import annotations

import hashlib
import heapq
import json
import math
import os
import resource
import time
from decimal import Decimal, InvalidOperation
from typing import Dict, List, Optional, Tuple

import numpy as np
from flint import arb, ctx

ctx.dps = 36
MAX_CELLS = 512

# Pinned DESI DR2 DESY5 flat-CPL chains (configured via --chains-dir or EW_CPL_CHAINS_DIR)
ROOT_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DESY5_CPL_DIR = os.environ.get("EW_CPL_CHAINS_DIR", os.path.join(ROOT_DIR, "..", "cpl", "chains", "desy5"))
DESY5_CPL_FILES = [
    ("chain.1.txt", 14457000, "8c783ebf283a205b7f569ce36a6694a32646ced5e28fd3b4683742733f6165e0"),
    ("chain.2.txt", 14562228, "cd4f2ff3a66aa92aceecd47c8452520c2de09d887f231fc0df033cd68597a886"),
    ("chain.3.txt", 14544216, "f7f8dbf28ff23d371e0b987b938d321adb920f1a09e97f746b3c0bb2d6247a01"),
    ("chain.4.txt", 14427612, "4a3607867d34890832f431c4d61947e5572a72ff1a407141f4b8cb8d3d7ec769"),
]
REF_RESULTS_JSON = os.environ.get("EW_CPL_REF_JSON", os.path.join(ROOT_DIR, "data", "cpl_desy5_results.json"))

REQ_COLS = ["weight", "ombh2", "omch2", "H0", "omegam", "omegal", "w", "wa"]

# Exact rational ratio grid (frozen protocol 8d945c27 + 0.04 for [0,2] regression gate)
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

PI_ARB = arb.pi()
NEG_PI_HALF_LO = arb(str((-PI_ARB / 2).lower()))
NEG_PI_FOURTH_LO = arb(str((-PI_ARB / 4).lower()))
POS_PI_FOURTH = PI_ARB / 4
ATAN2_ARB = arb(2).atan()
HALF_ARB = arb("0.5")
THREE_Q_ARB = arb("0.75")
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


def build_cpl_grids(z_max: int) -> Dict[int, list]:
    """Precompute pure-Arb cell geometry on N in [-ln(1 + z_max), 0] for standard M <= 512."""
    N0 = -arb(1 + z_max).log()
    grids: Dict[int, list] = {}
    for M in (32, 64, 128, 256):
        h = (-N0) / arb(M)
        cells = []
        for j in range(M):
            Nj = N0 + h * j
            Nj1 = N0 + h * (j + 1) if j + 1 < M else arb(0)
            hj = Nj1 - Nj
            N_cell = Nj.union(Nj1)
            a_box = N_cell.exp()
            a_inv3 = a_box ** (-3)
            a_inv4 = a_box ** (-4)
            c_wp_X = -THREE_ARB * N_cell
            c_wa_X = THREE_ARB * (a_box - 1 - THREE_Q_ARB * N_cell)
            c_wa_w = THREE_Q_ARB - a_box
            cells.append((Nj, Nj1, hj, arb(0).union(hj), a_inv3, a_inv4, c_wp_X, c_wa_X, c_wa_w))
        grids[M] = cells
    return grids


GRIDS_Z2 = build_cpl_grids(2)
GRIDS_Z4 = build_cpl_grids(4)


def eval_eps_D_precomp(
    a_inv3: arb, a_inv4: arb, c_wp_X: arb, c_wa_X: arb, c_wa_w: arb,
    Om_bc: arb, Om_de: arb, U0: arb, wp: arb, wa: arb,
) -> Tuple[arb, arb]:
    one_p_w = (1 + wp) + wa * c_wa_w
    X_box = ((1 + wp) * c_wp_X + wa * c_wa_X).exp()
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


def eval_eps_D_Nbox(N_box: arb, Om_bc: arb, Om_de: arb, U0: arb, wp: arb, wa: arb) -> Tuple[arb, arb]:
    a_box = N_box.exp()
    return eval_eps_D_precomp(
        a_box ** (-3), a_box ** (-4),
        -THREE_ARB * N_box,
        THREE_ARB * (a_box - 1 - THREE_Q_ARB * N_box),
        THREE_Q_ARB - a_box,
        Om_bc, Om_de, U0, wp, wa,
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
    grids: Dict[int, list],
    Om_bc: arb, Om_de: arb, U0: arb, wp: arb, wa: arb,
    Rc_arb: arb, cls: str, M: int = 64, max_k_sub: int = 1,
) -> Tuple[bool, int]:
    """Pure outward-rounded Arb lower-barrier exclusion certificate (<= 512 total steps)."""
    cells = grids[M]
    th_curr = NEG_PI_HALF_LO if cls == "U" else NEG_PI_FOURTH_LO
    target = ATAN2_ARB if cls == "U" else POS_PI_FOURTH
    pi_half_guard = PI_ARB / 2 - arb("0.005")
    eps_backoffs = (arb("1e-8"), arb("1e-5"), arb("1e-3"), arb("1e-2"), arb("5e-2"))
    steps = 0

    for j in range(M):
        _, _, hj, _, a_inv3, a_inv4, c_wp_X, c_wa_X, c_wa_w = cells[j]
        eps_b, D_b = eval_eps_D_precomp(a_inv3, a_inv4, c_wp_X, c_wa_X, c_wa_w, Om_bc, Om_de, U0, wp, wa)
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


def certify_compat_arb(
    grids: Dict[int, list],
    Om_bc: arb, Om_de: arb, U0: arb, wp: arb, wa: arb,
    Rc_arb: arb, Rc_f: float, cls: str, M: int = 64, n_starts: int = 4,
) -> Tuple[bool, int]:
    """Pure outward-rounded Arb constructive single-E-independent C^1 spline witness."""
    cells = grids[M]
    th_lo_lim = -PI_ARB / 2 if cls == "U" else -POS_PI_FOURTH
    th_hi_lim = ATAN2_ARB if cls == "U" else POS_PI_FOURTH

    base_eps_D: List[Tuple[arb, arb]] = []
    G_max_f_data: List[Tuple[float, float, float, float]] = []
    for j in range(M):
        _, _, hj, _, a_inv3, a_inv4, c_wp_X, c_wa_X, c_wa_w = cells[j]
        eb, Db = eval_eps_D_precomp(a_inv3, a_inv4, c_wp_X, c_wa_X, c_wa_w, Om_bc, Om_de, U0, wp, wa)
        base_eps_D.append((eb, Db))
        G_max_f_data.append((float(hj.mid()), float(eb.lower()), float(eb.upper()), float(Db.lower())))

    hi_lim_f = math.atan(2.0) if cls == "U" else 0.25 * math.pi
    lo_lim_f = -0.5 * math.pi if cls == "U" else -0.25 * math.pi
    inv_R = 1.0 / Rc_f

    def worst_G_float(th_val: float, elo: float, ehi: float, Dlo: float) -> float:
        s = math.sin(th_val)
        c = math.cos(th_val)
        sc = s * c
        e_term = -(1.0 + elo) * sc if sc >= 0.0 else -(1.0 + ehi) * sc
        return 0.5 * s * s + abs(s) * c * inv_R + e_term - Dlo * c * c

    if cls == "U":
        try_starts = [(-1.555, 0.008), (-1.535, 0.015), (-1.48, 0.03), (-1.30, 0.04), (0.0, 0.02)][:n_starts]
    else:
        try_starts = [(-0.778, 0.006), (-0.755, 0.012), (-0.70, 0.02), (0.0, 0.015)][:n_starts]

    for th0_f, margin in try_starts:
        # Build float C^1 piecewise-quadratic candidate spline
        s_nodes = []
        th_f = th0_f
        ok_f = True
        hj0, elo0, ehi0, Dlo0 = G_max_f_data[0]
        s_prev = worst_G_float(th_f, elo0, ehi0, Dlo0) + margin
        s_nodes.append(s_prev)
        for j in range(M):
            hj_f, elo, ehi, Dlo = G_max_f_data[j]
            # Estimate needed end slope s1 to beat G across [0, hj]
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

        # Pure outward-rounded Arb verification!
        s_arb = [arb(f"{sv:.12e}") for sv in s_nodes]
        th_curr = arb(f"{th0_f:.12e}")
        if not ((th_curr - th_lo_lim) > 0 and (th_hi_lim - th_curr) > 0):
            continue

        total_evals = 0
        ok_arb = True
        for j in range(M):
            Nj, _, hj, _, _, _, _, _, _ = cells[j]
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
                    eps_b, D_b = eval_eps_D_Nbox(N_sub, Om_bc, Om_de, U0, wp, wa)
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


def parse_desy5_cpl() -> Tuple[List[dict], Dict[str, str]]:
    rows: List[dict] = []
    digests: Dict[str, str] = {}
    for ci, (fname, exp_bytes, exp_sha) in enumerate(DESY5_CPL_FILES, 1):
        fpath = os.path.join(DESY5_CPL_DIR, fname)
        with open(fpath, "rb") as f:
            raw = f.read()
        assert len(raw) == exp_bytes, f"{fname}: size mismatch"
        h = hashlib.sha256(raw).hexdigest()
        assert h == exp_sha, f"{fname}: sha mismatch"
        digests[fname] = h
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
            w0_d = Decimal(toks[col_idx["w"]])
            wa_d = Decimal(toks[col_idx["wa"]])
            assert w0_d.is_finite() and wa_d.is_finite()
            # Exact Decimal phase flags on z in [0,2] (a in [1/3,1]) and z in [0,4] (a in [1/5,1])
            opw_a1 = Decimal(1) + w0_d
            opw_a13_num = Decimal(3) + Decimal(3) * w0_d + Decimal(2) * wa_d  # 3*(1+w(1/3))
            opw_a15_num = Decimal(5) + Decimal(5) * w0_d + Decimal(4) * wa_d  # 5*(1+w(1/5))
            ph_z2 = (opw_a1 < 0) or (opw_a13_num < 0)
            pos_z2 = (opw_a1 > 0) and (opw_a13_num > 0)
            ph_z4 = (opw_a1 < 0) or (opw_a15_num < 0)
            pos_z4 = (opw_a1 > 0) and (opw_a15_num > 0)
            rows.append({
                "chain": ci,
                "row_idx": row_in_chain,
                "w_int": int(w_dec),
                "ombh2_s": toks[col_idx["ombh2"]],
                "omch2_s": toks[col_idx["omch2"]],
                "H0_s": toks[col_idx["H0"]],
                "omegal_s": toks[col_idx["omegal"]],
                "w0_s": toks[col_idx["w"]],
                "wa_s": toks[col_idx["wa"]],
                "ph_z2": ph_z2,
                "pos_z2": pos_z2,
                "ph_z4": ph_z4,
                "pos_z4": pos_z4,
            })
            row_in_chain += 1
    return rows, digests


class CPLPool:
    def __init__(self, rows: List[dict]) -> None:
        n = len(rows)
        self.n = n
        self.chain = np.array([r["chain"] for r in rows], dtype=np.int8)
        self.row_idx = np.array([r["row_idx"] for r in rows], dtype=np.int32)
        self.w_int = np.array([r["w_int"] for r in rows], dtype=np.int64)
        self.ph_z2 = np.array([r["ph_z2"] for r in rows], dtype=bool)
        self.pos_z2 = np.array([r["pos_z2"] for r in rows], dtype=bool)
        self.ph_z4 = np.array([r["ph_z4"] for r in rows], dtype=bool)
        self.pos_z4 = np.array([r["pos_z4"] for r in rows], dtype=bool)
        self.new_ph_24 = (~self.ph_z2) & self.ph_z4
        self.valid = np.zeros(n, dtype=bool)
        for name in ("ob", "od", "u0", "wp", "wa"):
            setattr(self, f"{name}_lo", np.zeros(n, dtype=np.float64))
            setattr(self, f"{name}_hi", np.zeros(n, dtype=np.float64))

        # Deduplicate exact string parameter tuples for ultra-fast Arb hull precomputation
        cache: Dict[Tuple[str, ...], Tuple[float, ...]] = {}
        for i, r in enumerate(rows):
            key = (r["ombh2_s"], r["omch2_s"], r["H0_s"], r["omegal_s"], r["w0_s"], r["wa_s"])
            res = cache.get(key)
            if res is None:
                omb = arb(r["ombh2_s"])
                omc = arb(r["omch2_s"])
                H0 = arb(r["H0_s"])
                h_val = H0 / arb(100)
                ob = (omb + omc) / (h_val ** 2)
                od = arb(r["omegal_s"])
                u0_raw = arb(1) - ob - od
                valid = bool(ob > 0 and od > 0 and (u0_raw.upper() >= 0))
                if valid and not (u0_raw >= 0):
                    u0_a = arb(0).union(arb(str(u0_raw.upper())))
                else:
                    u0_a = u0_raw
                w0_a = arb(r["w0_s"])
                wa_a = arb(r["wa_s"])
                wp_a = w0_a + wa_a / FOUR_ARB
                ob_l, ob_h = verified_dyadic_hull(ob)
                od_l, od_h = verified_dyadic_hull(od)
                u0_l, u0_h = verified_dyadic_hull(u0_a) if valid else (0.0, 0.0)
                wp_l, wp_h = verified_dyadic_hull(wp_a)
                wa_l, wa_h = verified_dyadic_hull(wa_a)
                res = (valid, ob_l, ob_h, od_l, od_h, u0_l, u0_h, wp_l, wp_h, wa_l, wa_h)
                cache[key] = res
            (
                self.valid[i],
                self.ob_lo[i], self.ob_hi[i],
                self.od_lo[i], self.od_hi[i],
                self.u0_lo[i], self.u0_hi[i],
                self.wp_lo[i], self.wp_hi[i],
                self.wa_lo[i], self.wa_hi[i],
            ) = res
        self.n_unique = len(cache)

    def box_arb(self, idxs: np.ndarray) -> Tuple[arb, arb, arb, arb, arb, bool]:
        valid_all = bool(np.all(self.valid[idxs]))
        ob = arb(float(self.ob_lo[idxs].min())).union(arb(float(self.ob_hi[idxs].max())))
        od = arb(float(self.od_lo[idxs].min())).union(arb(float(self.od_hi[idxs].max())))
        u0 = arb(float(self.u0_lo[idxs].min())).union(arb(float(self.u0_hi[idxs].max())))
        wp = arb(float(self.wp_lo[idxs].min())).union(arb(float(self.wp_hi[idxs].max())))
        wa = arb(float(self.wa_lo[idxs].min())).union(arb(float(self.wa_hi[idxs].max())))
        return ob, od, u0, wp, wa, valid_all


def vectorized_cpl_hint(pool: CPLPool, idxs: np.ndarray, z_max: int, Rc_f: float, cls: str) -> np.ndarray:
    """Fast vectorized RK2 float hint ONLY for KD-tree partitioning (ZERO proof weight)."""
    n = len(idxs)
    M = 48 if z_max == 2 else 72
    N0 = -math.log(1.0 + z_max)
    hj = -N0 / M
    ob = 0.5 * (pool.ob_lo[idxs] + pool.ob_hi[idxs])
    od = 0.5 * (pool.od_lo[idxs] + pool.od_hi[idxs])
    u0 = np.maximum(0.0, 0.5 * (pool.u0_lo[idxs] + pool.u0_hi[idxs]))
    om_tot = ob + u0
    wp = 0.5 * (pool.wp_lo[idxs] + pool.wp_hi[idxs])
    wa = 0.5 * (pool.wa_lo[idxs] + pool.wa_hi[idxs])

    th = np.full(n, -0.5 * math.pi if cls == "U" else -0.25 * math.pi, dtype=np.float64)
    target = math.atan(2.0) if cls == "U" else 0.25 * math.pi
    inv_R = 1.0 / Rc_f
    done = np.zeros(n, dtype=bool)
    score = np.zeros(n, dtype=np.float64)

    for j in range(M):
        active = ~done
        if not np.any(active):
            break
        Nm = N0 + (j + 0.5) * hj
        a = math.exp(Nm)
        ai3 = a ** (-3)
        opw = (1.0 + wp[active]) + wa[active] * (0.75 - a)
        lnX = -3.0 * (1.0 + wp[active]) * Nm + 3.0 * wa[active] * (a - 1.0 - 0.75 * Nm)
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


def certify_subset_cpl(
    pool: CPLPool,
    target_idxs: np.ndarray,
    grids: Dict[int, list],
    z_max: int,
    cls: str,
    r_lbl: str,
    max_boxes: int = 450,
    max_point_checks: int = 1200,
) -> Tuple[np.ndarray, dict]:
    """
    Return per-row status array over target_idxs: -1 = excl, +1 = compat, 0 = unres.
    Uses Stage 1 KD-tree Arb box certification + Stage 2 targeted Arb point certification.
    """
    n_t = len(target_idxs)
    out = np.zeros(n_t, dtype=np.int8)
    if n_t == 0:
        return out, {"boxes": 0, "points": 0, "excl_w": 0, "compat_w": 0, "unres_w": 0}

    Rc_arb = R_ARB[r_lbl]
    Rc_f = R_FLOAT[r_lbl]
    if z_max == 2:
        M_c, M_f, M_pt = (64, 128, 256) if Rc_f <= 0.08 else (32, 128, 256)
    else:
        M_c, M_f, M_pt = (128, 256, 256) if Rc_f <= 0.12 else (64, 128, 256)

    hints = vectorized_cpl_hint(pool, target_idxs, z_max, Rc_f, cls)
    local_map = np.arange(n_t, dtype=np.int32)

    # Priority queue by (-total_weight, counter, local_indices)
    pq: list = []
    ctr = 0
    # Initial split into hint > 0 (likely excl) and hint <= 0 (likely compat)
    pos_m = hints > 0.0
    neg_m = ~pos_m
    for mask in (pos_m, neg_m):
        locs = local_map[mask]
        if len(locs) > 0:
            w_sum = int(pool.w_int[target_idxs[locs]].sum())
            heapq.heappush(pq, (-w_sum, ctr, locs))
            ctr += 1

    boxes_tested = 0
    unresolved_locs: List[int] = []
    total_w = int(pool.w_int[target_idxs].sum())
    rem_pq_w = total_w
    stop_w = max(50, int(0.002 * total_w))
    # Split features for KD-tree (in local_map space)
    wp_m = 0.5 * (pool.wp_lo[target_idxs] + pool.wp_hi[target_idxs])
    wa_m = 0.5 * (pool.wa_lo[target_idxs] + pool.wa_hi[target_idxs])
    ob_m = 0.5 * (pool.ob_lo[target_idxs] + pool.ob_hi[target_idxs])
    od_m = 0.5 * (pool.od_lo[target_idxs] + pool.od_hi[target_idxs])

    while pq and boxes_tested < max_boxes and rem_pq_w > stop_w:
        neg_w, _, locs = heapq.heappop(pq)
        box_w = -neg_w
        boxes_tested += 1
        g_idxs = target_idxs[locs]
        ob, od, u0, wp, wa, valid_all = pool.box_arb(g_idxs)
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
            ok, _ = certify_excl_arb(grids, ob, od, u0, wp, wa, Rc_arb, cls, M=M_c, max_k_sub=1)
            if not ok:
                ok, _ = certify_excl_arb(grids, ob, od, u0, wp, wa, Rc_arb, cls, M=M_f, max_k_sub=2)
            if ok:
                out[locs] = -1
                rem_pq_w -= box_w
                certified = True
        elif n_pos == 0:
            ok, _ = certify_compat_arb(grids, ob, od, u0, wp, wa, Rc_arb, Rc_f, cls, M=M_c, n_starts=3)
            if not ok:
                ok, _ = certify_compat_arb(grids, ob, od, u0, wp, wa, Rc_arb, Rc_f, cls, M=M_f, n_starts=4)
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

        # Split along hint if mixed, else widest normalized spread among (hint, wp, wa, ob, od)
        if n_pos > 0 and n_neg > 0:
            p1 = locs[h_sub > 0.0]
            p2 = locs[h_sub <= 0.0]
        else:
            spans = [
                (float(h_sub.max() - h_sub.min()) / 0.12, h_sub),
                (float(wp_m[locs].max() - wp_m[locs].min()) / 0.08, wp_m[locs]),
                (float(wa_m[locs].max() - wa_m[locs].min()) / 0.25, wa_m[locs]),
                (float(ob_m[locs].max() - ob_m[locs].min()) / 0.02, ob_m[locs]),
                (float(od_m[locs].max() - od_m[locs].min()) / 0.02, od_m[locs]),
            ]
            _, feat = max(spans, key=lambda t: t[0])
            order = np.argsort(feat, kind="mergesort")
            mid = len(locs) // 2
            p1 = locs[order[:mid]]
            p2 = locs[order[mid:]]
        for part in (p1, p2):
            if len(part) > 0:
                heapq.heappush(pq, (-int(pool.w_int[target_idxs[part]].sum()), ctr, part))
                ctr += 1

    # Collect leftover unresolved from pq
    while pq:
        _, _, locs = heapq.heappop(pq)
        unresolved_locs.extend(int(x) for x in locs)

    # Stage 2: targeted pure-Arb point certification on top-weight unresolved rows
    points_tested = 0
    if unresolved_locs and max_point_checks > 0:
        u_arr = np.array(unresolved_locs, dtype=np.int32)
        u_order = np.argsort(-pool.w_int[target_idxs[u_arr]], kind="mergesort")
        u_arr = u_arr[u_order]
        # Deduplicate exact parameter hulls among unresolved points
        pt_cache: Dict[Tuple[float, ...], int] = {}
        for loc in u_arr:
            gi = int(target_idxs[loc])
            key = (pool.ob_lo[gi], pool.od_lo[gi], pool.u0_lo[gi], pool.wp_lo[gi], pool.wa_lo[gi])
            if key in pt_cache:
                out[loc] = pt_cache[key]
                continue
            if points_tested >= max_point_checks:
                break
            if not pool.valid[gi]:
                pt_cache[key] = 0
                continue
            points_tested += 1
            ob, od, u0, wp, wa, _ = pool.box_arb(np.array([gi]))
            st = 0
            if hints[loc] > 0.0:
                ok, _ = certify_excl_arb(grids, ob, od, u0, wp, wa, Rc_arb, cls, M=M_pt, max_k_sub=2)
                if ok:
                    st = -1
                else:
                    ok2, _ = certify_compat_arb(grids, ob, od, u0, wp, wa, Rc_arb, Rc_f, cls, M=M_f, n_starts=4)
                    if ok2:
                        st = 1
            else:
                ok, _ = certify_compat_arb(grids, ob, od, u0, wp, wa, Rc_arb, Rc_f, cls, M=M_f, n_starts=4)
                if ok:
                    st = 1
                else:
                    ok2, _ = certify_excl_arb(grids, ob, od, u0, wp, wa, Rc_arb, cls, M=M_pt, max_k_sub=2)
                    if ok2:
                        st = -1
            pt_cache[key] = st
            out[loc] = st

    w_t = pool.w_int[target_idxs]
    excl_w = int(w_t[out == -1].sum())
    compat_w = int(w_t[out == 1].sum())
    unres_w = int(w_t[out == 0].sum())
    return out, {
        "boxes": boxes_tested,
        "points": points_tested,
        "excl_w": excl_w,
        "compat_w": compat_w,
        "unres_w": unres_w,
    }


def main() -> None:
    t0 = time.time()
    out_dir = os.path.dirname(os.path.abspath(__file__))
    print("=== Earlier-Window Flat-CPL (DESY5 T0) — Pure-Arb Certification ===", flush=True)

    rows, digests = parse_desy5_cpl()
    pool = CPLPool(rows)
    W_all = int(pool.w_int.sum())
    W_ph_z2 = int(pool.w_int[pool.ph_z2].sum())
    W_pos_z2 = int(pool.w_int[pool.pos_z2].sum())
    W_ph_z4 = int(pool.w_int[pool.ph_z4].sum())
    W_new_ph_24 = int(pool.w_int[pool.new_ph_24].sum())
    W_pos_z4 = int(pool.w_int[pool.pos_z4].sum())
    print(f"Loaded DESY5 T0 CPL: {pool.n} physical rows ({pool.n_unique} unique tuples), "
          f"W_all={W_all}, W_ph_z2={W_ph_z2}, W_pos_z2={W_pos_z2}, "
          f"W_new_ph_24={W_new_ph_24}, W_pos_z4={W_pos_z4}", flush=True)
    assert W_all == 170381 and W_ph_z2 == 170346 and W_pos_z2 == 35

    ph_z2_idxs = np.where(pool.ph_z2)[0]
    new_ph_idxs = np.where(pool.new_ph_24)[0]
    pos_z4_idxs = np.where(pool.pos_z4)[0]

    # -------------------------------------------------------------------------
    # STEP 1: MANDATORY [0, 2] REGRESSION GATE BEFORE ANY [0, 4] EVALUATION!
    # -------------------------------------------------------------------------
    print("\n--- Step 1: Mandatory [0, 2] Regression Gate vs Reference Archive ---", flush=True)
    with open(REF_RESULTS_JSON, "r") as f:
        ref_z2_gate = json.load(f)["z2_regression_gate"]

    status_z2: Dict[Tuple[str, str], np.ndarray] = {}
    reg_report: Dict[str, dict] = {}
    for cls in ("U", "C1"):
        for r_lbl in ("0.04", "0.06", "0.08", "0.10"):
            st_z2, info = certify_subset_cpl(pool, ph_z2_idxs, GRIDS_Z2, 2, cls, r_lbl, max_boxes=1600, max_point_checks=800)
            status_z2[(cls, r_lbl)] = st_z2
            ref_entry = ref_z2_gate[f"{cls}_{r_lbl}"]
            s_lo = float(ref_entry["sealed_bracket"][0])
            s_hi = float(ref_entry["sealed_bracket"][1])
            n_lo = info["excl_w"] / W_ph_z2
            n_hi = (W_ph_z2 - info["compat_w"]) / W_ph_z2
            assert max(s_lo, n_lo) <= min(s_hi, n_hi) + 1e-5, f"Regression overlap fail at {cls} {r_lbl}"
            reg_report[f"{cls}_{r_lbl}"] = {
                "sealed_bracket": ref_entry["sealed_bracket"],
                "rebuilt_bracket": [exact_ratio_lo(info["excl_w"], W_ph_z2), exact_ratio_hi(W_ph_z2 - info["compat_w"], W_ph_z2)],
                "E": info["excl_w"], "C": info["compat_w"], "U": info["unres_w"],
                "overlap_pass": True,
            }
            print(f"  [z<=2 REG] {cls:2s} {r_lbl}: rebuilt=[{exact_ratio_lo(info['excl_w'], W_ph_z2)}, {exact_ratio_hi(W_ph_z2 - info['compat_w'], W_ph_z2)}] "
                  f"vs ref={ref_entry['sealed_bracket']} PASS", flush=True)

    # Also certify z <= 2 on 0.12..0.22 for paired switch accounting across ALL 9 ratios!
    print("  Extending z <= 2 certification to R in {0.12..0.22} for paired switches...", flush=True)
    for cls in ("U", "C1"):
        prev_st = status_z2[(cls, "0.10")]
        for r_lbl in ("0.12", "0.14", "0.16", "0.18", "0.20", "0.22"):
            # Monotonicity from prev_st == 1 (already compatible at smaller R => compatible at larger R!)
            st_z2 = np.zeros(len(ph_z2_idxs), dtype=np.int8)
            known_compat = (prev_st == 1)
            st_z2[known_compat] = 1
            rem_local = np.where(~known_compat)[0]
            if len(rem_local) > 0:
                sub_st, _ = certify_subset_cpl(pool, ph_z2_idxs[rem_local], GRIDS_Z2, 2, cls, r_lbl, max_boxes=350, max_point_checks=600)
                st_z2[rem_local] = sub_st
            status_z2[(cls, r_lbl)] = st_z2
            prev_st = st_z2
            ew = int(pool.w_int[ph_z2_idxs[st_z2 == -1]].sum())
            cw = int(pool.w_int[ph_z2_idxs[st_z2 == 1]].sum())
            print(f"  [z<=2 EXT] {cls:2s} {r_lbl}: [{exact_ratio_lo(ew, W_ph_z2)}, {exact_ratio_hi(W_ph_z2 - cw, W_ph_z2)}] "
                  f"(E={ew}, C={cw}, U={W_ph_z2-ew-cw})", flush=True)

    # -------------------------------------------------------------------------
    # STEP 2: EXTENDED WINDOW z in [0, 4] (a in [1/5, 1]) — U FIRST, C1 SECOND
    # -------------------------------------------------------------------------
    print("\n--- Step 2: Extended Window z in [0, 4] (CPL extrapolation past z=2.3) ---", flush=True)
    status_z4_direct: Dict[Tuple[str, str], np.ndarray] = {}
    status_z4_combined: Dict[Tuple[str, str], np.ndarray] = {}
    ew_results: Dict[str, Dict[str, dict]] = {"U": {}, "C1": {}}
    new_ph_results: Dict[str, Dict[str, dict]] = {"U": {}, "C1": {}}

    for cls in ("U", "C1"):
        for r_lbl in RATIOS_EW:
            st_dir, info = certify_subset_cpl(pool, ph_z2_idxs, GRIDS_Z4, 4, cls, r_lbl, max_boxes=1400, max_point_checks=1000)
            status_z4_direct[(cls, r_lbl)] = st_dir

            # Restriction-monotonicity audit vs z <= 2 BEFORE combining transfer!
            st_2 = status_z2[(cls, r_lbl)]
            conflict_excl2_compat4 = int(np.sum((st_2 == -1) & (st_dir == 1)))
            conflict_compat4_excl2 = int(np.sum((st_dir == 1) & (st_2 == -1)))
            assert conflict_excl2_compat4 == 0 and conflict_compat4_excl2 == 0, (
                f"RESTRICTION CONFLICT at CPL {cls} {r_lbl}!"
            )

            # Combined z<=4 status (direct + exact Lean transfer of z<=2 exclusions)
            st_comb = st_dir.copy()
            transfer_only_mask = (st_dir == 0) & (st_2 == -1)
            st_comb[transfer_only_mask] = -1
            status_z4_combined[(cls, r_lbl)] = st_comb

            w_ph = pool.w_int[ph_z2_idxs]
            E_dir = int(w_ph[st_dir == -1].sum())
            E_transfer_only = int(w_ph[transfer_only_mask].sum())
            E_comb = int(w_ph[st_comb == -1].sum())
            C_z4 = int(w_ph[st_comb == 1].sum())
            U_z4 = int(w_ph[st_comb == 0].sum())
            assert E_comb == E_dir + E_transfer_only
            assert E_comb + C_z4 + U_z4 == W_ph_z2

            # Paired switch: z<=2 compatible AND z<=4 excluded (strictly on W_ph_z2 denominator!)
            sw_mask = (st_2 == 1) & (st_comb == -1)
            W_sw = int(w_ph[sw_mask].sum())
            # Upper bound on possible switches = rows NOT excluded at z<=2 and NOT compatible at z<=4
            sw_poss_mask = (st_2 != -1) & (st_comb != 1)
            W_sw_hi = int(w_ph[sw_poss_mask].sum())

            ew_results[cls][r_lbl] = {
                "W_ph_z2": W_ph_z2,
                "E_direct": E_dir,
                "E_transfer_only": E_transfer_only,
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
            print(f"  [z<=4 CPL] {cls:2s} {r_lbl}: excl=[{exact_ratio_lo(E_comb, W_ph_z2)}, {exact_ratio_hi(W_ph_z2 - C_z4, W_ph_z2)}] "
                  f"(dir={E_dir}, xfer={E_transfer_only}, C={C_z4}, U={U_z4}) | "
                  f"switch(2C->4E)=[{exact_ratio_lo(W_sw, W_ph_z2)}, {exact_ratio_hi(W_sw_hi, W_ph_z2)}]", flush=True)

            # Separate table for newly phantom in (2, 4]
            if len(new_ph_idxs) > 0:
                st_np, _ = certify_subset_cpl(pool, new_ph_idxs, GRIDS_Z4, 4, cls, r_lbl, max_boxes=64, max_point_checks=100)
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

    # Verify pos_z4 control (every non-phantom-on-[0,4] row admits trivial b_c == 0)
    pos_z4_ctrl_ok = True
    for gi in pos_z4_idxs:
        # Exact analytical non-phantom check: D_exact(N) > 0 everywhere on [-ln 5, 0] => b_c == 0 is C1 witness!
        ob, od, u0, wp, wa, valid_all = pool.box_arb(np.array([gi]))
        assert valid_all
        # Verify strictly positive D_exact on all 32 cells of [-ln 5, 0]
        for c in GRIDS_Z4[32]:
            _, Db = eval_eps_D_precomp(c[4], c[5], c[6], c[7], c[8], ob, od, u0, wp, wa)
            assert Db > 0, f"pos_z4 control failed at row {gi}"

    # Verify ALL cross-ratio & cross-class invariants on z <= 4 (ZERO conflicts!)
    inv_checks = 0
    for cls in ("U", "C1"):
        for i in range(len(RATIOS_EW) - 1):
            r1, r2 = RATIOS_EW[i], RATIOS_EW[i + 1]
            s1 = status_z4_combined[(cls, r1)]
            s2 = status_z4_combined[(cls, r2)]
            # No row compatible at smaller R1 and excluded at larger R2
            assert int(np.sum((s1 == 1) & (s2 == -1))) == 0, f"Ratio conflict {cls} {r1}->{r2}"
            inv_checks += 1
    for r_lbl in RATIOS_EW:
        su = status_z4_combined[("U", r_lbl)]
        sc = status_z4_combined[("C1", r_lbl)]
        # U excl => C1 not compat; C1 compat => U not excl
        assert int(np.sum((su == -1) & (sc == 1))) == 0, f"Class conflict at {r_lbl}"
        inv_checks += 1

    wall_s = time.time() - t0
    peak_rss_mb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024.0

    # Save per-row compact npz for future exact cross-seat audits
    npz_dict = {
        "chain": pool.chain,
        "row_idx": pool.row_idx,
        "w_int": pool.w_int,
        "ph_z2": pool.ph_z2,
        "new_ph_24": pool.new_ph_24,
        "pos_z4": pool.pos_z4,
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
    npz_path = os.path.join(out_dir, "ew_cpl_desy5_status.npz")
    np.savez_compressed(npz_path, **npz_dict)

    summary = {
        "protocol_sha256": "8d945c27803b7661bdf1061778dbb88ab97a2d68a73284fc9c696e2120fd8221",
        "arm": "CPL_DESY5_T0",
        "scope_label": "Flat-CPL two-parameter extrapolation past z=2.3 (no refit); primary denominator W_ph_z2=170346",
        "chain_digests": digests,
        "counts": {
            "physical_rows": pool.n,
            "unique_tuples": pool.n_unique,
            "W_all": W_all,
            "W_ph_z2": W_ph_z2,
            "W_pos_z2": W_pos_z2,
            "W_ph_z4": W_ph_z4,
            "W_new_ph_24": W_new_ph_24,
            "W_pos_z4": W_pos_z4,
        },
        "z2_regression_gate": reg_report,
        "z4_primary_ph_z2": ew_results,
        "z4_new_ph_24": new_ph_results,
        "pos_z4_control_all_compatible": pos_z4_ctrl_ok,
        "invariant_checks_passed": inv_checks,
        "wall_seconds": round(wall_s, 2),
        "peak_rss_mb": round(peak_rss_mb, 2),
    }
    json_path = os.path.join(out_dir, "ew_cpl_desy5_results.json")
    with open(json_path, "w") as f:
        json.dump(summary, f, indent=2)
    print(f"\nCPL DESY5 T0 COMPLETE in {wall_s:.2f}s (peak RSS {peak_rss_mb:.1f} MB), "
          f"{inv_checks}/{inv_checks} invariants PASS! Saved {json_path}", flush=True)


if __name__ == "__main__":
    main()
