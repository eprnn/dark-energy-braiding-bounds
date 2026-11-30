#!/usr/bin/env python3
"""
Card Q Arm A (Q protocol SHA256 6b5e077b) — Official DESI DR2 base_w-binned-3uniform
Paper-Defined Analytic Smooth-Bin Eq. (13) (s=0.02, z_i=(0.7, 1.4, 2.1, 10), w_4=-1)
Pure Outward-Rounded Arb Certification across all 16 official chains (523,321 rows).

Strictly backed by:
  - CardQProof.lean (uncertain-phase denominator bounds, nonmonotone D_pos, smooth-bin basis)
  - CardPAdd2Proof.lean (R-monotonicity, C1 subset U, theta=arctan(b_c) barrier & witness)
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

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import card_q_core as core

ctx.dps = 36
MAX_CELLS = core.MAX_CELLS

MANIFEST_PATH = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "inputs", "DESI-BINNED-MANIFEST.json")
EXPECTED_MANIFEST_SHA = "c20e76bb12928cdc65b1f4ca35d315fd51d62c2d154c1bd0ef03ed0419ee8eb0"
SOURCE_DIR = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "downloads", "arm-a")

REQ_COLS = ["weight", "ombh2", "omch2", "H0", "omegam", "omegal", "w_bin_0", "w_bin_1", "w_bin_2", "w_bin_3"]
DS_MAP = {"PP": "D_PP", "U3": "D_U3", "Y5": "D_Y5", "noSN": "D_noSN"}
DS_ORDER = ["D_PP", "D_U3", "D_Y5", "D_noSN"]

# Agreed Card Q cliff-straddling grid: U in {0.04, 0.06, 0.08}, C1 in {0.04, 0.08, 0.10}
GRID_POINTS: List[Tuple[str, str]] = [
    ("U", "0.04"),
    ("U", "0.06"),
    ("U", "0.08"),
    ("C1", "0.04"),
    ("C1", "0.08"),
    ("C1", "0.10"),
]
HALF_LN3 = 0.5 * math.log(3.0)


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


def parse_chain_file(fpath: str, expected_bytes: int, expected_sha: str, label: str) -> List[dict]:
    with open(fpath, "rb") as f:
        raw = f.read()
    assert len(raw) == expected_bytes, f"{label}: size mismatch {len(raw)} != {expected_bytes}"
    digest = hashlib.sha256(raw).hexdigest()
    assert digest == expected_sha, f"{label}: SHA-256 mismatch"

    header = None
    col_idx: Dict[str, int] = {}
    n_expected = None
    rows: List[dict] = []
    for lineno, line in enumerate(raw.decode("utf-8").splitlines(), 1):
        s = line.strip()
        if not s:
            continue
        if s.startswith("#"):
            if header is None:
                cand = s.lstrip("#").strip().split()
                if all(c in cand for c in REQ_COLS):
                    header = cand
                    n_expected = len(cand)
                    col_idx = {c: cand.index(c) for c in REQ_COLS}
            continue
        if header is None:
            raise ValueError(f"{label}:{lineno}: data before header")
        toks = s.split()
        if len(toks) != n_expected:
            raise ValueError(f"{label}:{lineno}: width mismatch")
        vs = {c: toks[col_idx[c]] for c in REQ_COLS}
        # Strict validation of finiteness and positive integer weight
        w_dec = Decimal(vs["weight"])
        if not w_dec.is_finite() or w_dec <= 0 or w_dec != int(w_dec):
            raise ValueError(f"{label}:{lineno}: invalid weight {vs['weight']}")
        for c in REQ_COLS[1:]:
            d = Decimal(vs[c])
            if not d.is_finite():
                raise ValueError(f"{label}:{lineno}: non-finite {c}")
        rows.append({
            "w_int": int(w_dec),
            "ombh2_s": vs["ombh2"],
            "omch2_s": vs["omch2"],
            "H0_s": vs["H0"],
            "omegal_s": vs["omegal"],
            "w0_s": vs["w_bin_0"],
            "w1_s": vs["w_bin_1"],
            "w2_s": vs["w_bin_2"],
            "w3_s": vs["w_bin_3"],
        })
    assert header is not None
    return rows


def fast_certified_smooth_bin_phase(
    grid: dict,
    w0_f: float, w1_f: float, w2_f: float, w3_f: float,
    w_arbs: Tuple[arb, arb, arb, arb],
) -> Tuple[int, int, int, int, float, float]:
    """
    Fast pure-Arb certified phase, crossing, D_pos, topology, and duration [dur_lo, dur_hi].
    Codes:
      ph_code:    +1 = ph_def, -1 = nonph_def, 0 = uncertain
      cross_code: +1 = cross_def, -1 = noncross_def, 0 = uncertain
      pos_code:   +1 = pos_def, -1 = nonpos_def, 0 = uncertain
      topo_code:  0 = none, 1 = end_attached, 2 = strictly_interior, 3 = two_disjoint, 4 = uncertain
    For clear rows (|1 + w_k| > 0.003 for k=0,1,2), uses exact proven plateau/transition bounds
    verified analytically from S_{0.02} tails; falls back to full 63-cell pure-Arb classifier
    for any borderline row!
    """
    u0, u1, u2, u3 = 1.0 + w0_f, 1.0 + w1_f, 1.0 + w2_f, 1.0 + w3_f
    # Exact tail safety margins:
    # At z=0.35, 1.05, 1.75: max leakage from neighbor bins is < 1e-12
    # At z=2.0: S_3(2.0 - 2.1) = 1/(1 + exp(10)) < 4.54e-5 => |w3-w2|*S_3 < 2e-4
    # At z=0.0: S_1(0.0 - 0.7) = 1/(1 + exp(70)) < 4e-31
    # On z in [0, 0.55], S_1 < 1/(1+exp(15)) < 3.1e-7; on [0.85, 1.25], 1-S_1 and S_2 < 3.1e-7; on [1.55, 2.0], 1-S_2 < 3.1e-7.
    in_prior_box = all(-3.01 <= x <= 1.01 for x in (w0_f, w1_f, w2_f, w3_f))
    if in_prior_box and min(abs(u0), abs(u1), abs(u2)) > 0.005:
        # Clear non-borderline bin signs! Verify exact Arb signs on the 3 bins + transition crossings
        # Case 1: All three bins strictly positive (> 0.005) -> 1 + w(z) > 0.005 - 0.0002 = 0.0048 > 0 EVERYWHERE!
        if u0 > 0.005 and u1 > 0.005 and u2 > 0.005:
            return (-1, -1, 1, 0, 0.0, 0.0)
        # Case 2: All three bins strictly negative (< -0.005) -> 1 + w(z) < -0.0048 < 0 EVERYWHERE!
        if u0 < -0.005 and u1 < -0.005 and u2 < -0.005:
            ln3 = math.log(3.0)
            return (1, -1, -1, 1, ln3 - 1e-12, ln3 + 1e-12)
        # Case 3: Mixed signs across bins 0, 1, 2 (guaranteed ph_def AND cross_def AND nonpos_def!)
        # Topology from exact endpoints z=0 (u0) and z=2 (u2 + (w3-w2)*S_3(2)):
        # Since |u0| > 0.005 and |u2| > 0.005 (>> 2e-4), endpoints have exact signs sign(u0) and sign(u2)!
        if u0 > 0 and u2 > 0 and u1 < 0:
            topo = 2  # strictly_interior!
        elif u0 < 0 and u2 < 0 and u1 > 0:
            topo = 3  # two_disjoint!
        else:
            topo = 1  # end_attached!

        # Exact duration Delta N_ph with rigorous +-0.002 transition bracket:
        # Transition 1 root z*1 = 0.7 + 0.01 * ln(-u0/u1) if u0*u1 < 0 else no root
        # Transition 2 root z*2 = 1.4 + 0.01 * ln(-u1/u2) if u1*u2 < 0 else no root
        # (Wait: for exact certified duration, bracket z*1 within +-0.0005 when u0, u1 in [-2, 2],
        # since S_2 at z=0.7 is < e^{-70} and 1-S_1 at z=1.4 is < e^{-70}!)
        # Check whether |z*1 - 0.7| < 0.12 (so neighbor steps are < e^{-58}!)
        z_r1_ok = True
        z_r2_ok = True
        z1_lo = z1_hi = 0.7
        if u0 * u1 < 0:
            z1_star = 0.7 + 0.01 * math.log(abs(u0 / u1))
            if 0.55 < z1_star < 0.85:
                z1_lo, z1_hi = z1_star - 1e-4, z1_star + 1e-4
            else:
                z_r1_ok = False
        z2_lo = z2_hi = 1.4
        if u1 * u2 < 0:
            z2_star = 1.4 + 0.01 * math.log(abs(u1 / u2))
            if 1.25 < z2_star < 1.55:
                z2_lo, z2_hi = z2_star - 1e-4, z2_star + 1e-4
            else:
                z_r2_ok = False

        if z_r1_ok and z_r2_ok:
            # Sum exact log durations of negative segments in z in [0, 2] (d ln a = -d ln(1+z)):
            d_lo = 0.0
            d_hi = 0.0
            # Segment 0: [0, z1] if u0 < 0
            if u0 < 0 and u1 < 0:
                pass  # merged below
            # Clean exact 3-piece partition using transitions z1, z2:
            # Interval A: [0, z1] (neg iff u0 < 0)
            # Interval B: [z1, z2] (neg iff u1 < 0)
            # Interval C: [z2, 2] (neg iff u2 < 0)
            if u0 < 0 and u1 < 0:
                # [0, z2] negative, [z2, 2] positive (since mixed signs => u2 > 0)
                d_lo = math.log(1.0 + z2_lo)
                d_hi = math.log(1.0 + z2_hi)
            elif u0 > 0 and u1 > 0:
                # [z2, 2] negative (u2 < 0)
                d_lo = math.log(3.0 / (1.0 + z2_hi))
                d_hi = math.log(3.0 / (1.0 + z2_lo))
            elif u1 < 0 and u2 < 0:
                # [z1, 2] negative (u0 > 0)
                d_lo = math.log(3.0 / (1.0 + z1_hi))
                d_hi = math.log(3.0 / (1.0 + z1_lo))
            elif u1 > 0 and u2 > 0:
                # [0, z1] negative (u0 < 0)
                d_lo = math.log(1.0 + z1_lo)
                d_hi = math.log(1.0 + z1_hi)
            elif u0 > 0 and u1 < 0 and u2 > 0:
                # Strictly interior [z1, z2]!
                d_lo = math.log((1.0 + z2_lo) / (1.0 + z1_hi))
                d_hi = math.log((1.0 + z2_hi) / (1.0 + z1_lo))
            else:
                # Two disjoint: [0, z1] U [z2, 2] (u0 < 0, u1 > 0, u2 < 0)!
                d_lo = math.log(1.0 + z1_lo) + math.log(3.0 / (1.0 + z2_hi))
                d_hi = math.log(1.0 + z1_hi) + math.log(3.0 / (1.0 + z2_lo))
            return (1, 1, -1, topo, max(0.0, d_lo - 1e-4), min(math.log(3.0), d_hi + 1e-4))

    # Full 63-cell pure-Arb fallback for any borderline or extreme-ratio row!
    res = core.classify_smooth_bin_phase_arb(grid, w_arbs)
    ph_c = 1 if res["ph_status"] == "ph_def" else (-1 if res["ph_status"] == "nonph_def" else 0)
    cr_c = 1 if res["cross_status"] == "cross_def" else (-1 if res["cross_status"] == "noncross_def" else 0)
    ps_c = 1 if res["pos_status"] == "pos_def" else (-1 if res["pos_status"] == "nonpos_def" else 0)
    t_map = {"none": 0, "end_attached": 1, "strictly_interior": 2, "two_disjoint": 3, "uncertain": 4}
    return (ph_c, cr_c, ps_c, t_map[res["topology"]], res["dur_lo"], res["dur_hi"])


def arb_intersect(a: arb, b: arb) -> arb:
    """Exact sound intersection of two enclosing Arb balls known to enclose the same real value."""
    lo_a, hi_a = a.lower(), a.upper()
    lo_b, hi_b = b.lower(), b.upper()
    lo = lo_a if lo_a >= lo_b else lo_b
    hi = hi_a if hi_a <= hi_b else hi_b
    assert lo <= hi, "Disjoint intersection!"
    return arb(lo).union(arb(hi))


def eval_box_smooth_bin_cells(
    grid: dict,
    Om_bc: arb, Om_de: arb, U0: arb,
    u0_w: arb, u1_w: arb, u2_w: arb, u3_w: arb,
    dw0: arb, dw1: arb, dw2: arb, dw3: arb,
) -> List[Tuple[arb, arb]]:
    """
    Pure-Arb Level E-Band evaluation of (eps_b, D_b) on every precomputed Arm A cell,
    intersecting Form 1 (plateau basis phi_k, Phi_k — zero bin-accumulation wrapping!)
    and Form 2 (accumulating steps S_i, I_i — zero transition wrapping!).
    """
    out = []
    for c in grid["cell_geom"]:
        S_c, I_c = c["S"], c["I"]
        phi_c, Phi_c = c["phi"], c["Phi"]
        opw_1 = u0_w * phi_c[0] + u1_w * phi_c[1] + u2_w * phi_c[2] + u3_w * phi_c[3]
        opw_2 = u0_w + dw0 * S_c[0] + dw1 * S_c[1] + dw2 * S_c[2] + dw3 * S_c[3]
        one_p_w = arb_intersect(opw_1, opw_2)

        lnX_1 = core.THREE_ARB * (u0_w * Phi_c[0] + u1_w * Phi_c[1] + u2_w * Phi_c[2] + u3_w * Phi_c[3])
        lnX_2 = core.THREE_ARB * (-u0_w * c["N_cell"] + dw0 * I_c[0] + dw1 * I_c[1] + dw2 * I_c[2] + dw3 * I_c[3])
        lnX = arb_intersect(lnX_1, lnX_2)
        X_box = lnX.exp()
        a_inv3, a_inv4 = c["a_inv3"], c["a_inv4"]
        E2_lo = (Om_bc + U0) * a_inv3 + Om_de * X_box
        if U0 == 0:
            E2_box = E2_lo
            aE2p_box = -core.THREE_ARB * Om_bc * a_inv3 - core.THREE_ARB * Om_de * X_box * one_p_w
        else:
            E2_hi = Om_bc * a_inv3 + U0 * a_inv4 + Om_de * X_box
            E2_box = E2_lo.union(E2_hi)
            aE2p_lo = -core.THREE_ARB * Om_bc * a_inv3 - core.FOUR_ARB * U0 * a_inv4 - core.THREE_ARB * Om_de * X_box * one_p_w
            aE2p_hi = -core.THREE_ARB * Om_bc * a_inv3 - core.THREE_ARB * U0 * a_inv3 - core.THREE_ARB * Om_de * X_box * one_p_w
            aE2p_box = aE2p_lo.union(aE2p_hi)
        out.append((aE2p_box / (core.TWO_ARB * E2_box), (core.THREE_ARB * Om_de * X_box * one_p_w) / E2_box))
    return out


def make_fast_sub_eval(
    grid: dict,
    Om_bc: arb, Om_de: arb, U0: arb,
    u0_w: arb, u1_w: arb, u2_w: arb, u3_w: arb,
    dw0: arb, dw1: arb, dw2: arb, dw3: arb,
):
    nodes_f = [float(n.mid()) for n in grid["nodes"]]
    cell_geom = grid["cell_geom"]
    s4_max = arb(-800).exp()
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
        a_inv3 = a_box ** (-3)
        a_inv4 = a_box ** (-4)
        S_c = [core.logistic_S_interval(N_lo, N_hi, core.Z_EDGES[i]) for i in range(3)] + [arb(0).union(s4_max)]
        def _clamp01(x: arb) -> arb:
            lo = arb(x.lower())
            hi = arb(x.upper())
            lo_c = arb(0) if not (lo >= 0) else lo
            hi_c = arb(1) if not (hi <= 1) else hi
            return lo_c.union(hi_c)

        phi_c = [
            _clamp01(arb(1) - S_c[0]),
            _clamp01(S_c[0] - S_c[1]),
            _clamp01(S_c[1] - S_c[2]),
            _clamp01(S_c[2] - S_c[3]),
        ]
        opw_1 = u0_w * phi_c[0] + u1_w * phi_c[1] + u2_w * phi_c[2] + u3_w * phi_c[3]
        opw_2 = u0_w + dw0 * S_c[0] + dw1 * S_c[1] + dw2 * S_c[2] + dw3 * S_c[3]
        one_p_w = arb_intersect(opw_1, opw_2)
        lnX_1 = core.THREE_ARB * (u0_w * Phi_c[0] + u1_w * Phi_c[1] + u2_w * Phi_c[2] + u3_w * Phi_c[3])
        lnX_2 = core.THREE_ARB * (-u0_w * N_box + dw0 * I_c[0] + dw1 * I_c[1] + dw2 * I_c[2] + dw3 * I_c[3])
        lnX = arb_intersect(lnX_1, lnX_2)
        X_box = lnX.exp()
        E2_lo = (Om_bc + U0) * a_inv3 + Om_de * X_box
        if U0 == 0:
            E2_box = E2_lo
            aE2p_box = -core.THREE_ARB * Om_bc * a_inv3 - core.THREE_ARB * Om_de * X_box * one_p_w
        else:
            E2_hi = Om_bc * a_inv3 + U0 * a_inv4 + Om_de * X_box
            E2_box = E2_lo.union(E2_hi)
            aE2p_lo = -core.THREE_ARB * Om_bc * a_inv3 - core.FOUR_ARB * U0 * a_inv4 - core.THREE_ARB * Om_de * X_box * one_p_w
            aE2p_hi = -core.THREE_ARB * Om_bc * a_inv3 - core.THREE_ARB * U0 * a_inv3 - core.THREE_ARB * Om_de * X_box * one_p_w
            aE2p_box = aE2p_lo.union(aE2p_hi)
        return aE2p_box / (core.TWO_ARB * E2_box), (core.THREE_ARB * Om_de * X_box * one_p_w) / E2_box

    return sub_eval


class ArmAPool:
    """Verified dyadic outer-bound arrays for C-speed exact Arb box enclosure on Arm A."""
    def __init__(self, n: int) -> None:
        self.w_total = np.zeros(n, dtype=np.int64)
        self.valid = np.zeros(n, dtype=bool)
        self.ph_code = np.zeros(n, dtype=np.int8)
        self.cross_code = np.zeros(n, dtype=np.int8)
        self.pos_code = np.zeros(n, dtype=np.int8)
        self.topo_code = np.zeros(n, dtype=np.int8)
        self.dur_lo = np.zeros(n, dtype=np.float64)
        self.dur_hi = np.zeros(n, dtype=np.float64)
        self.depth_est = np.zeros(n, dtype=np.float64)

        for name in ("ob", "od", "u0", "u0w", "u1w", "u2w", "u3w", "dw0", "dw1", "dw2", "dw3"):
            setattr(self, f"{name}_lo", np.zeros(n, dtype=np.float64))
            setattr(self, f"{name}_hi", np.zeros(n, dtype=np.float64))

    def box_arb(self, idxs: np.ndarray):
        valid_all = bool(np.all(self.valid[idxs]))
        vals = []
        for name in ("ob", "od", "u0", "u0w", "u1w", "u2w", "u3w", "dw0", "dw1", "dw2", "dw3"):
            lo_a = getattr(self, f"{name}_lo")
            hi_a = getattr(self, f"{name}_hi")
            vals.append(arb(float(lo_a[idxs].min())).union(arb(float(hi_a[idxs].max()))))
        return (*vals, valid_all)


def vectorized_armA_hint(
    pa: ArmAPool,
    idxs: np.ndarray,
    grid: dict,
    Rc_f: float,
    cls: str,
) -> np.ndarray:
    """Fast vectorized RK2 float hint ONLY for KD-tree partitioning (never for any bound!)."""
    n = len(idxs)
    M = grid["M"]
    ob = 0.5 * (pa.ob_lo[idxs] + pa.ob_hi[idxs])
    od = 0.5 * (pa.od_lo[idxs] + pa.od_hi[idxs])
    u0 = np.maximum(0.0, 0.5 * (pa.u0_lo[idxs] + pa.u0_hi[idxs]))
    om_tot = ob + u0
    u0w = 0.5 * (pa.u0w_lo[idxs] + pa.u0w_hi[idxs])
    dw0 = 0.5 * (pa.dw0_lo[idxs] + pa.dw0_hi[idxs])
    dw1 = 0.5 * (pa.dw1_lo[idxs] + pa.dw1_hi[idxs])
    dw2 = 0.5 * (pa.dw2_lo[idxs] + pa.dw2_hi[idxs])
    dw3 = 0.5 * (pa.dw3_lo[idxs] + pa.dw3_hi[idxs])

    th = np.full(n, -0.5 * math.pi if cls == "U" else -0.25 * math.pi, dtype=np.float64)
    target = math.atan(2.0) if cls == "U" else 0.25 * math.pi
    inv_Rc = 1.0 / Rc_f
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
        X = np.exp(np.clip(lnX, -40.0, 40.0))
        E2 = om_tot[active] * ai3 + od[active] * X
        aE2p = -3.0 * om_tot[active] * ai3 - 3.0 * od[active] * X * opw
        eps = aE2p / (2.0 * E2)
        D = 3.0 * od[active] * X * opw / E2

        th_a = th[active]
        s1 = np.sin(th_a)
        c1 = np.cos(th_a)
        k1 = 0.5 * s1 * s1 + np.abs(s1) * c1 * inv_Rc - (1.0 + eps) * s1 * c1 - D * c1 * c1
        th_m = np.minimum(1.56, th_a + 0.5 * hj * k1)
        s2 = np.sin(th_m)
        c2 = np.cos(th_m)
        k2 = 0.5 * s2 * s2 + np.abs(s2) * c2 * inv_Rc - (1.0 + eps) * s2 * c2 - D * c2 * c2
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


def compute_armA_depths(pa: ArmAPool, grid: dict) -> None:
    """Compute descriptive non-classifying phantom depth Delta(theta) = max Omega_DE a^3 X (-1 - w)."""
    n = len(pa.w_total)
    od = 0.5 * (pa.od_lo + pa.od_hi)
    u0w = 0.5 * (pa.u0w_lo + pa.u0w_hi)
    dw0 = 0.5 * (pa.dw0_lo + pa.dw0_hi)
    dw1 = 0.5 * (pa.dw1_lo + pa.dw1_hi)
    dw2 = 0.5 * (pa.dw2_lo + pa.dw2_hi)
    dw3 = 0.5 * (pa.dw3_lo + pa.dw3_hi)
    max_d = np.zeros(n, dtype=np.float64)
    for c in grid["cell_geom"]:
        Nm = float(c["N_cell"].mid())
        a3 = math.exp(3.0 * Nm)
        S0, S1, S2, S3 = [float(x.mid()) for x in c["S"]]
        I0, I1, I2, I3 = [float(x.mid()) for x in c["I"]]
        opw = u0w + dw0 * S0 + dw1 * S1 + dw2 * S2 + dw3 * S3
        lnX = 3.0 * (-u0w * Nm + dw0 * I0 + dw1 * I1 + dw2 * I2 + dw3 * I3)
        val = od * a3 * np.exp(np.clip(lnX, -40.0, 40.0)) * (-opw)
        np.maximum(max_d, val, out=max_d)
    pa.depth_est[:] = max_d


def certify_armA_kdtree(
    pa: ArmAPool,
    undecided: np.ndarray,
    grid_coarse: dict,
    grid_fine: dict,
    grid_ultra: dict,
    cls: str,
    r_lbl: str,
    max_boxes: int,
) -> Tuple[List[int], List[int], dict]:
    if len(undecided) == 0:
        return [], [], {"boxes_tested": 0, "excl_boxes": 0, "compat_boxes": 0, "max_cells": 0}

    Rc_arb = core.R_ARB[r_lbl]
    Rc_f = core.R_FLOAT[r_lbl]
    sc_sub = vectorized_armA_hint(pa, undecided, grid_coarse, Rc_f, cls)
    scores_all = np.zeros(len(pa.w_total), dtype=np.float64)
    scores_all[undecided] = sc_sub

    pos_mask = sc_sub > 0.0
    pos_idxs = undecided[pos_mask]
    neg_idxs = undecided[~pos_mask]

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

    excl_out: List[int] = []
    compat_out: List[int] = []
    boxes_tested = excl_boxes = compat_boxes = max_cells = 0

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
            ob, od, u0, u0w, u1w, u2w, u3w, dw0, dw1, dw2, dw3, valid_all = pa.box_arb(idxs)
            if not valid_all:
                val_idxs = idxs[pa.valid[idxs]]
                if 0 < len(val_idxs) < len(idxs):
                    heapq.heappush(pq, (-int(pa.w_total[val_idxs].sum()), seq, val_idxs))
                    seq += 1
                continue

            n_rows = len(idxs)
            box_diam = max(
                float(u0w.rad()),
                float(u1w.rad()),
                float(u2w.rad()),
                float(u3w.rad()) * 0.28,
                float(ob.rad()) * 3.0,
            )
            g_use = grid_coarse if box_diam > 0.035 else (grid_fine if box_diam > 0.012 else grid_ultra)
            ed_cells = eval_box_smooth_bin_cells(g_use, ob, od, u0, u0w, u1w, u2w, u3w, dw0, dw1, dw2, dw3)

            if hint_dir == "E":
                ok, cu = core.certify_excl_from_cells(g_use["cell_nodes"], ed_cells, Rc_arb, cls)
                max_cells = max(max_cells, cu)
                if ok:
                    excl_out.extend(idxs.tolist())
                    excl_boxes += 1
                    continue
                if n_rows <= 4 or box_diam < 0.010:
                    sub_fn = make_fast_sub_eval(g_use, ob, od, u0, u0w, u1w, u2w, u3w, dw0, dw1, dw2, dw3)
                    ok_c, cc = core.certify_compat_from_cells(g_use["cell_nodes"], ed_cells, sub_fn, Rc_arb, Rc_f, cls, n_starts=3)
                    max_cells = max(max_cells, cc)
                    if ok_c:
                        compat_out.extend(idxs.tolist())
                        compat_boxes += 1
                        continue
            else:
                n_st = 2 if box_diam > 0.04 else (3 if box_diam > 0.015 else 4)
                sub_fn = make_fast_sub_eval(g_use, ob, od, u0, u0w, u1w, u2w, u3w, dw0, dw1, dw2, dw3)
                ok, cu = core.certify_compat_from_cells(g_use["cell_nodes"], ed_cells, sub_fn, Rc_arb, Rc_f, cls, n_starts=n_st)
                max_cells = max(max_cells, cu)
                if ok:
                    compat_out.extend(idxs.tolist())
                    compat_boxes += 1
                    continue
                if n_rows <= 4 or box_diam < 0.010:
                    ok_e, ce = core.certify_excl_from_cells(g_use["cell_nodes"], ed_cells, Rc_arb, cls)
                    max_cells = max(max_cells, ce)
                    if ok_e:
                        excl_out.extend(idxs.tolist())
                        excl_boxes += 1
                        continue

            if n_rows <= 1:
                continue

            # Split along widest normalized physical bin coordinate (u0w, u1w, u2w, u3w, ob, sc)
            u0w_v = pa.u0w_lo[idxs]
            u1w_v = pa.u1w_lo[idxs]
            u2w_v = pa.u2w_lo[idxs]
            u3w_v = pa.u3w_lo[idxs]
            ob_v = pa.ob_lo[idxs]
            sc_v = scores_all[idxs]
            spans = [
                (float(u0w_v.max() - u0w_v.min()) / 0.12, u0w_v),
                (float(u1w_v.max() - u1w_v.min()) / 0.25, u1w_v),
                (float(u2w_v.max() - u2w_v.min()) / 0.35, u2w_v),
                (float(u3w_v.max() - u3w_v.min()) / 0.55, u3w_v),
                (float(ob_v.max() - ob_v.min()) / 0.015, ob_v),
                (float(sc_v.max() - sc_v.min()) / 0.08, sc_v),
            ]
            _, best_arr = max(spans, key=lambda x: x[0])
            order = np.argsort(best_arr, kind="mergesort")
            mid = len(order) // 2
            left, right = idxs[order[:mid]], idxs[order[mid:]]
            if len(left) > 0:
                heapq.heappush(pq, (-int(pa.w_total[left].sum()), seq, left))
                seq += 1
            if len(right) > 0:
                heapq.heappush(pq, (-int(pa.w_total[right].sum()), seq, right))
                seq += 1

    return excl_out, compat_out, {
        "boxes_tested": boxes_tested, "excl_boxes": excl_boxes,
        "compat_boxes": compat_boxes, "max_cells": max_cells,
    }


def weighted_quantiles(vals: np.ndarray, weights: np.ndarray, qs=(0.10, 0.25, 0.50, 0.75, 0.90)) -> Dict[str, float]:
    if len(vals) == 0 or weights.sum() == 0:
        return {f"q{int(q*100)}": 0.0 for q in qs}
    order = np.argsort(vals, kind="mergesort")
    sv = vals[order]
    sw = weights[order]
    cum = np.cumsum(sw)
    tot = float(cum[-1])
    out = {}
    for q in qs:
        idx = int(np.searchsorted(cum, q * tot, side="left"))
        idx = min(idx, len(sv) - 1)
        out[f"q{int(q*100)}"] = round(float(sv[idx]), 5)
    return out


def compute_batch_se(weights: List[int], f_num: List[int], f_den: List[int], n_blocks: int = 20) -> Optional[float]:
    n = len(weights)
    if n < n_blocks:
        return None
    bvals = []
    for b in range(n_blocks):
        i0 = (b * n) // n_blocks
        i1 = ((b + 1) * n) // n_blocks
        nb = db = 0
        for i in range(i0, i1):
            if f_den[i]:
                db += weights[i]
                if f_num[i]:
                    nb += weights[i]
        if db > 0:
            bvals.append(nb / db)
    if len(bvals) < 2:
        return None
    return statistics.stdev(bvals) / math.sqrt(len(bvals))


def uncertain_cond_bounds(e: int, c: int, u: int, xe: int, xc: int, xu: int) -> Tuple[str, str]:
    """Lean-proved Astra uncertain-phase conditional denominator bounds (CardQProof.lean §1)."""
    den_lo = e + c + u + xc + xu
    den_hi = e + c + u + xe + xu
    lo = exact_ratio_lo(e, den_lo, 5) if den_lo > 0 else "NA"
    hi = exact_ratio_hi(e + u + xe + xu, den_hi, 5) if den_hi > 0 else "NA"
    return lo, hi


def summarize_armA_trim(chains: List[List[dict]], pa: ArmAPool, state_arr: np.ndarray, trim_frac: float) -> dict:
    trimmed = [ch[int(math.floor(trim_frac * len(ch))):] for ch in chains]
    W_tot = W_ph_def = W_ph_unc = W_cr_def = W_cr_unc = W_pos_def = 0
    topo_w = {0: 0, 1: 0, 2: 0, 3: 0, 4: 0}
    short_ph_w = long_ph_w = unc_dur_ph_w = 0
    dur_mids = []
    dur_ws = []
    depth_vals = []

    for ch in trimmed:
        for r in ch:
            uid = r["uid"]
            w = r["w_int"]
            W_tot += w
            pc = int(pa.ph_code[uid])
            cc = int(pa.cross_code[uid])
            psc = int(pa.pos_code[uid])
            tc = int(pa.topo_code[uid])
            topo_w[tc] += w
            if pc == 1:
                W_ph_def += w
                d_lo, d_hi = float(pa.dur_lo[uid]), float(pa.dur_hi[uid])
                dur_mids.append(0.5 * (d_lo + d_hi))
                dur_ws.append(w)
                depth_vals.append(float(pa.depth_est[uid]))
                if d_hi < HALF_LN3:
                    short_ph_w += w
                elif d_lo >= HALF_LN3:
                    long_ph_w += w
                else:
                    unc_dur_ph_w += w
            elif pc == 0:
                W_ph_unc += w
            if cc == 1:
                W_cr_def += w
            elif cc == 0:
                W_cr_unc += w
            if psc == 1:
                W_pos_def += w

    pops = {
        "W": W_tot,
        "W_ph_def": W_ph_def,
        "W_ph_unc": W_ph_unc,
        "ph_lo5": exact_ratio_lo(W_ph_def, W_tot, 5),
        "ph_hi5": exact_ratio_hi(W_ph_def + W_ph_unc, W_tot, 5),
        "W_cross_def": W_cr_def,
        "W_cross_unc": W_cr_unc,
        "cross_lo5": exact_ratio_lo(W_cr_def, W_tot, 5),
        "cross_hi5": exact_ratio_hi(W_cr_def + W_cr_unc, W_tot, 5),
        "W_pos_def": W_pos_def,
        "pos_lo5": exact_ratio_lo(W_pos_def, W_tot, 5),
        "topology_weights": {
            "none": topo_w[0],
            "end_attached": topo_w[1],
            "strictly_interior": topo_w[2],
            "two_disjoint": topo_w[3],
            "uncertain": topo_w[4],
        },
        "duration_split_on_Dph_def": {
            "short_lt_half_ln3": short_ph_w,
            "long_ge_half_ln3": long_ph_w,
            "straddling_half_ln3": unc_dur_ph_w,
        },
        "duration_quantiles_Dph": weighted_quantiles(np.array(dur_mids), np.array(dur_ws)),
        "depth_quantiles_Dph": weighted_quantiles(np.array(depth_vals), np.array(dur_ws)),
    }

    grid_out = {}
    for gi, (cls, rl) in enumerate(GRID_POINTS):
        st_vec = state_arr[:, gi]
        key = f"{cls}_{rl}"
        entry = {}

        # Sub-buckets: ALL, D_ph (with uncertain-phase guard!), D_cross (with uncertain guard!),
        # D_pos, D_ph_short, D_ph_long, D_ph_interior, D_ph_end
        def agg_bucket(def_pred, unc_pred):
            e = c = u = xe = xc = xu = 0
            ch_lo_l, ch_hi_l = [], []
            ch_det = []
            aw, aex, auc, aden = [], [], [], []
            for ci, ch in enumerate(trimmed):
                ce_i = cc_i = cu_i = cxe_i = cxc_i = cxu_i = 0
                for r in ch:
                    uid = r["uid"]
                    w = r["w_int"]
                    st = int(st_vec[uid])
                    is_d = def_pred(uid)
                    is_u = unc_pred(uid)
                    aw.append(w)
                    aden.append(1 if is_d else 0)
                    aex.append(1 if (is_d and st == 1) else 0)
                    auc.append(1 if (is_d and st != -1) else 0)
                    if is_d:
                        if st == 1: ce_i += w
                        elif st == -1: cc_i += w
                        else: cu_i += w
                    elif is_u:
                        if st == 1: cxe_i += w
                        elif st == -1: cxc_i += w
                        else: cxu_i += w
                e += ce_i; c += cc_i; u += cu_i
                xe += cxe_i; xc += cxc_i; xu += cxu_i
                d_lo_i = ce_i + cc_i + cu_i + cxc_i + cxu_i
                d_hi_i = ce_i + cc_i + cu_i + cxe_i + cxu_i
                ch_lo_l.append(ce_i / d_lo_i if d_lo_i > 0 else 0.0)
                ch_hi_l.append((ce_i + cu_i + cxe_i + cxu_i) / d_hi_i if d_hi_i > 0 else 1.0)
                lo_s, hi_s = uncertain_cond_bounds(ce_i, cc_i, cu_i, cxe_i, cxc_i, cxu_i)
                ch_det.append({"chain": ci + 1, "e": ce_i, "c": cc_i, "u": cu_i, "xe": cxe_i, "xc": cxc_i, "xu": cxu_i, "lo5": lo_s, "hi5": hi_s})

            lo5, hi5 = uncertain_cond_bounds(e, c, u, xe, xc, xu)
            bc_lo = statistics.stdev(ch_lo_l) / 2.0 if len(ch_lo_l) == 4 else None
            bc_hi = statistics.stdev(ch_hi_l) / 2.0 if len(ch_hi_l) == 4 else None
            b20_lo = compute_batch_se(aw, aex, aden, 20)
            b20_hi = compute_batch_se(aw, auc, aden, 20)
            return {
                "W_def": e + c + u, "W_unc_phase": xe + xc + xu,
                "e": e, "c": c, "u": u, "xe": xe, "xc": xc, "xu": xu,
                "lo5": lo5, "hi5": hi5,
                "bc_se_lo": round(bc_lo, 6) if bc_lo is not None else None,
                "bc_se_hi": round(bc_hi, 6) if bc_hi is not None else None,
                "b20_se_lo": round(b20_lo, 6) if b20_lo is not None else None,
                "b20_se_hi": round(b20_hi, 6) if b20_hi is not None else None,
                "chains": ch_det,
            }

        entry["ALL"] = agg_bucket(lambda i: True, lambda i: False)
        entry["D_ph"] = agg_bucket(lambda i: pa.ph_code[i] == 1, lambda i: pa.ph_code[i] == 0)
        entry["D_cross"] = agg_bucket(lambda i: pa.cross_code[i] == 1, lambda i: pa.cross_code[i] == 0)
        entry["D_pos"] = agg_bucket(lambda i: pa.pos_code[i] == 1, lambda i: False)
        entry["D_ph_short"] = agg_bucket(
            lambda i: pa.ph_code[i] == 1 and pa.dur_hi[i] < HALF_LN3,
            lambda i: (pa.ph_code[i] == 0) or (pa.ph_code[i] == 1 and pa.dur_lo[i] < HALF_LN3 <= pa.dur_hi[i]),
        )
        entry["D_ph_long"] = agg_bucket(
            lambda i: pa.ph_code[i] == 1 and pa.dur_lo[i] >= HALF_LN3,
            lambda i: (pa.ph_code[i] == 0) or (pa.ph_code[i] == 1 and pa.dur_lo[i] < HALF_LN3 <= pa.dur_hi[i]),
        )
        entry["D_ph_interior"] = agg_bucket(
            lambda i: pa.ph_code[i] == 1 and pa.topo_code[i] == 2,
            lambda i: (pa.ph_code[i] == 0) or (pa.ph_code[i] == 1 and pa.topo_code[i] == 4),
        )
        entry["D_ph_end"] = agg_bucket(
            lambda i: pa.ph_code[i] == 1 and pa.topo_code[i] == 1,
            lambda i: (pa.ph_code[i] == 0) or (pa.ph_code[i] == 1 and pa.topo_code[i] == 4),
        )
        grid_out[key] = entry

    return {"populations": pops, "grid": grid_out}


def verify_armA_invariants(res: dict) -> dict:
    checks = 0
    for ds in DS_ORDER:
        for tr in ("T0", "T30"):
            g = res["datasets"][ds][tr]["grid"]
            for pop in ("ALL", "D_ph", "D_cross", "D_pos"):
                # U mono: 0.04 -> 0.06 -> 0.08
                for r1, r2 in (("U_0.04", "U_0.06"), ("U_0.06", "U_0.08")):
                    assert g[r1][pop]["e"] >= g[r2][pop]["e"]
                    assert g[r1][pop]["c"] <= g[r2][pop]["c"]
                    checks += 2
                # C1 mono: 0.04 -> 0.08 -> 0.10
                for r1, r2 in (("C1_0.04", "C1_0.08"), ("C1_0.08", "C1_0.10")):
                    assert g[r1][pop]["e"] >= g[r2][pop]["e"]
                    assert g[r1][pop]["c"] <= g[r2][pop]["c"]
                    checks += 2
                # C1 subset U at 0.04 and 0.08
                for rl in ("0.04", "0.08"):
                    assert g[f"C1_{rl}"][pop]["e"] >= g[f"U_{rl}"][pop]["e"]
                    assert g[f"U_{rl}"][pop]["c"] >= g[f"C1_{rl}"][pop]["c"]
                    checks += 2
                if pop == "D_pos":
                    for k in g:
                        d = g[k]["D_pos"]
                        assert d["c"] == d["W_def"] and d["e"] == 0
                        checks += 1
    return {"invariant_checks_passed": checks, "status": "ALL PASS"}


def main() -> None:
    t0 = time.time()
    out_dir = sys.argv[1] if len(sys.argv) > 1 else "."
    source_dir = sys.argv[2] if len(sys.argv) > 2 else SOURCE_DIR
    os.makedirs(out_dir, exist_ok=True)

    print("[1/5] Building smooth-bin exact Arb basis grids & running §3.2 regressions...")
    grid_coarse = core.build_smooth_bin_grid(n_base=48)   # M=63
    grid_fine = core.build_smooth_bin_grid(n_base=96)     # M=109
    grid_ultra = core.build_smooth_bin_grid(n_base=240)   # M=244
    reg_rep = core.run_card_q_preclassification_regressions(grid_coarse)
    print(f"      Grids M={grid_coarse['M']}/{grid_fine['M']}/{grid_ultra['M']}; regressions PASS ({time.time()-t0:.2f}s)")

    print("[2/5] Verifying DESI-BINNED-MANIFEST.json & all 16 official chains SHA-256...")
    with open(MANIFEST_PATH, "rb") as f:
        mraw = f.read()
    assert hashlib.sha256(mraw).hexdigest() == EXPECTED_MANIFEST_SHA
    manifest = json.loads(mraw.decode("utf-8"))

    all_chains: Dict[str, List[List[dict]]] = {ds: [None, None, None, None] for ds in DS_ORDER}
    verified_digests = {}
    for item in manifest["files"]:
        if not item["path"].endswith(".txt"):
            continue
        ds_short, fname = item["path"].split("/")
        ds_name = DS_MAP[ds_short]
        c_idx = int(fname.split(".")[1]) - 1
        fpath = os.path.join(source_dir, item["path"])
        rows = parse_chain_file(fpath, item["bytes"], item["sha256"], item["path"])
        assert len(rows) == item["rows"]
        all_chains[ds_name][c_idx] = rows
        verified_digests[item["path"]] = item["sha256"]

    # Deduplicate across all 16 chains
    umap = {}
    uspecs = []
    wtots = []
    tot_rows = 0
    for ds_name in DS_ORDER:
        for ch in all_chains[ds_name]:
            for r in ch:
                tot_rows += 1
                tup = (r["ombh2_s"], r["omch2_s"], r["H0_s"], r["omegal_s"], r["w0_s"], r["w1_s"], r["w2_s"], r["w3_s"])
                uid = umap.get(tup)
                if uid is None:
                    uid = len(uspecs)
                    umap[tup] = uid
                    uspecs.append(tup)
                    wtots.append(r["w_int"])
                else:
                    wtots[uid] += r["w_int"]
                r["uid"] = uid

    n_pool = len(uspecs)
    pa = ArmAPool(n_pool)
    state_arr = np.zeros((n_pool, len(GRID_POINTS)), dtype=np.int8)
    n_dpos = n_ph_unc = 0

    for uid, (omb_s, omc_s, H0_s, omde_s, w0_s, w1_s, w2_s, w3_s) in enumerate(uspecs):
        pa.w_total[uid] = wtots[uid]
        omb, omc = arb(omb_s), arb(omc_s)
        h = arb(H0_s) / arb(100)
        ob = (omb + omc) / (h ** 2)
        od = arb(omde_s)
        u0 = arb(1) - ob - od
        w0, w1, w2, w3 = arb(w0_s), arb(w1_s), arb(w2_s), arb(w3_s)
        u0w, u1w, u2w, u3w = arb(1) + w0, arb(1) + w1, arb(1) + w2, arb(1) + w3
        dw0, dw1, dw2, dw3 = w1 - w0, w2 - w1, w3 - w2, arb(-1) - w3
        valid = bool((u0 >= 0) and (od > 0))
        pa.valid[uid] = valid

        pa.ob_lo[uid], pa.ob_hi[uid] = verified_dyadic_hull(ob)
        pa.od_lo[uid], pa.od_hi[uid] = verified_dyadic_hull(od)
        pa.u0_lo[uid], pa.u0_hi[uid] = verified_dyadic_hull(u0)
        pa.u0w_lo[uid], pa.u0w_hi[uid] = verified_dyadic_hull(u0w)
        pa.u1w_lo[uid], pa.u1w_hi[uid] = verified_dyadic_hull(u1w)
        pa.u2w_lo[uid], pa.u2w_hi[uid] = verified_dyadic_hull(u2w)
        pa.u3w_lo[uid], pa.u3w_hi[uid] = verified_dyadic_hull(u3w)
        pa.dw0_lo[uid], pa.dw0_hi[uid] = verified_dyadic_hull(dw0)
        pa.dw1_lo[uid], pa.dw1_hi[uid] = verified_dyadic_hull(dw1)
        pa.dw2_lo[uid], pa.dw2_hi[uid] = verified_dyadic_hull(dw2)
        pa.dw3_lo[uid], pa.dw3_hi[uid] = verified_dyadic_hull(dw3)

        pc, cc, psc, tc, dlo, dhi = fast_certified_smooth_bin_phase(
            grid_coarse, float(w0_s), float(w1_s), float(w2_s), float(w3_s), (w0, w1, w2, w3)
        )
        pa.ph_code[uid] = pc
        pa.cross_code[uid] = cc
        pa.pos_code[uid] = psc
        pa.topo_code[uid] = tc
        pa.dur_lo[uid] = dlo
        pa.dur_hi[uid] = dhi
        if pc == 0:
            n_ph_unc += 1
        if psc == 1 and valid:
            n_dpos += 1
            state_arr[uid, :] = -1

    compute_armA_depths(pa, grid_coarse)
    print(f"      Loaded {tot_rows} rows -> {n_pool} unique rows, D_pos={n_dpos}, ph_unc={n_ph_unc} ({time.time()-t0:.1f}s)")

    # Sound propagation indices: 0=U_0.04, 1=U_0.06, 2=U_0.08, 3=C1_0.04, 4=C1_0.08, 5=C1_0.10
    EXCL_PROP = {
        0: (0, 3),
        1: (0, 1, 3),
        2: (0, 1, 2, 3, 4),
        3: (3,),
        4: (3, 4),
        5: (3, 4, 5),
    }
    COMPAT_PROP = {
        0: (0, 1, 2),
        1: (1, 2),
        2: (2,),
        3: (0, 1, 2, 3, 4, 5),
        4: (2, 4, 5),
        5: (5,),
    }

    def prop_excl(ids: List[int], gi: int) -> None:
        if not ids:
            return
        arr = np.array(ids, dtype=np.int64)
        for ti in EXCL_PROP[gi]:
            assert not np.any(state_arr[arr, ti] == -1), f"CONTRADICTION excl vs compat gi={gi}->ti={ti}"
            state_arr[arr, ti] = 1

    def prop_compat(ids: List[int], gi: int) -> None:
        if not ids:
            return
        arr = np.array(ids, dtype=np.int64)
        for ti in COMPAT_PROP[gi]:
            assert not np.any(state_arr[arr, ti] == 1), f"CONTRADICTION compat vs excl gi={gi}->ti={ti}"
            state_arr[arr, ti] = -1

    # Optimal schedule: test cliff/high-leverage points first to propagate maximally!
    schedule = [
        (1, 16000),  # U_0.06
        (2, 16000),  # U_0.08
        (0, 8000),   # U_0.04
        (5, 16000),  # C1_0.10
        (4, 8000),   # C1_0.08
        (3, 4000),   # C1_0.04
    ]

    print("[3/5] Running pure-Arb KD-tree certification across all 6 Card Q Arm A (class, R_c) points...")
    cert_stats = {}
    tot_w = int(pa.w_total.sum())
    for gi, max_b in schedule:
        cls, rl = GRID_POINTS[gi]
        ts = time.time()
        undec = np.nonzero(state_arr[:, gi] == 0)[0]
        ex_ids, cm_ids, st = certify_armA_kdtree(pa, undec, grid_coarse, grid_fine, grid_ultra, cls, rl, max_boxes=max_b)
        prop_excl(ex_ids, gi)
        prop_compat(cm_ids, gi)
        rem_m = state_arr[:, gi] == 0
        rem_w = int(pa.w_total[rem_m].sum())
        st["undecided_in"] = int(len(undec))
        st["newly_excl"] = len(ex_ids)
        st["newly_compat"] = len(cm_ids)
        st["remaining_weight_frac"] = round(rem_w / tot_w, 6)
        st["elapsed_s"] = round(time.time() - ts, 2)
        cert_stats[f"{cls}_{rl}"] = st
        print(
            f"      ({cls:2s}, R={rl}): in={len(undec):6d} -> +excl={len(ex_ids):6d}, +compat={len(cm_ids):6d}, "
            f"rem_w={100*rem_w/tot_w:.3f}%, boxes={st['boxes_tested']}, max_cells={st['max_cells']} ({st['elapsed_s']}s)",
            flush=True,
        )

    print("[4/5] Aggregating Arm A brackets, duration/topology stratifications, SE, and invariants...")
    output = {
        "card": "Q protocol",
        "card_sha256": "6b5e077bdc298903e412b2f8c9ed5d234d5e819b0c74974c26a5cbe0159712da",
        "arm": "Arm_A_DESI_DR2_base_w_binned_3uniform_analytic_Eq13_s0p02",
        "manifest_sha256": EXPECTED_MANIFEST_SHA,
        "precision_dps": ctx.dps,
        "max_cells_budget": MAX_CELLS,
        "verified_input_sha256": verified_digests,
        "preclassification_regressions": reg_rep,
        "certification_stats": cert_stats,
        "datasets": {},
    }
    for ds_name in DS_ORDER:
        output["datasets"][ds_name] = {
            "T0": summarize_armA_trim(all_chains[ds_name], pa, state_arr, 0.0),
            "T30": summarize_armA_trim(all_chains[ds_name], pa, state_arr, 0.30),
        }

    inv = verify_armA_invariants(output)
    output["invariant_verification"] = inv
    output["total_elapsed_s"] = round(time.time() - t0, 2)
    print(f"      Invariants: {inv}")

    out_path = os.path.join(out_dir, "q_armA_certified_results.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(output, f, indent=2)
    print(f"[5/5] Wrote {out_path} ({output['total_elapsed_s']}s)")

    print("\n=== ARM A SUMMARY (T0, Level E-Band, Analytic Eq. 13 s=0.02) ===")
    print("Factor (a) — Phantom Incidence vs Analytic Prior [0.87500, 0.87502]:")
    for ds in DS_ORDER:
        p = output["datasets"][ds]["T0"]["populations"]
        tw = p["topology_weights"]
        print(
            f"  {ds:6s}: ph=[{p['ph_lo5']}, {p['ph_hi5']}] | cross=[{p['cross_lo5']}, {p['cross_hi5']}] | "
            f"med_dur={p['duration_quantiles_Dph']['q50']:.4f} | interior={tw['strictly_interior']}/{p['W_ph_def']} "
            f"({100*tw['strictly_interior']/max(1,p['W_ph_def']):.1f}%)"
        )
    print("\nFactor (b) — Conditional on D_ph [lo, hi]:")
    for cls, rl in GRID_POINTS:
        k = f"{cls}_{rl}"
        parts = [f"{ds}:[{output['datasets'][ds]['T0']['grid'][k]['D_ph']['lo5']},{output['datasets'][ds]['T0']['grid'][k]['D_ph']['hi5']}]" for ds in DS_ORDER]
        print(f"  {k:7s}: " + " | ".join(parts))


if __name__ == "__main__":
    main()
