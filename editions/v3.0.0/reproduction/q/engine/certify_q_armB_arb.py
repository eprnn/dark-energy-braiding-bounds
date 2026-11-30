#!/usr/bin/env python3
"""
Card Q Arm B (Q protocol SHA256 6b5e077b) — Ormondroyd et al. (2503.17342, Zenodo 15681379 v2)
Source-Exact Matched-Likelihood Flexknot N=2 vs N=3 Pure Outward-Rounded Arb Certification.

Covers all 6 fixed-N runs (166,449 unique deduplicated PolyChord rows):
  - BAO-only:        desidr2_2 (N=2) vs desidr2_3 (N=3)
  - BAO+Pantheon+:   desidr2_pantheonplus_2 (N=2) vs desidr2_pantheonplus_3 (N=3)
  - BAO+DESY5:       desidr2_des5y_2 (N=2) vs desidr2_des5y_3 (N=3)

Exact nominal weights: deduplicated dead + physical live (each live point included ONCE),
anesthetic 2.10.2 (b6076caf) deterministic n/(n+1) shrinkage & centered trapezoidal shell
volumes, accumulated in outward 199-bit (>= 192-bit) Arb; plus 256 deterministic-seed
Beta(n_i, 1) shrinkage replicates reported separately from proof brackets.
"""

from __future__ import annotations

import hashlib
import heapq
import json
import math
import os
import sys
import time
import zlib
from decimal import Decimal
from fractions import Fraction
from typing import Dict, List, Optional, Tuple

import numpy as np
from flint import arb, ctx

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import card_q_core as core

# 36 dps (~120 bits <= 256-bit) for ODE certification; 60 dps (~199 bits >= 192-bit) for nested weights!
ctx.dps = 36
MAX_CELLS = core.MAX_CELLS

MANIFEST_PATH = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "inputs", "FLEXKNOT-MANIFEST.json")
EXPECTED_MANIFEST_SHA = "8b4a83eceb3ca9397cd6e9f6a828349c9cd8f4cdbe7a2e457b9dce5bd588c6d3"
RAW_DIR = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "downloads", "arm-b")

RUN_SPECS = [
    ("BAO", 2, "chains/desidr2/desidr2_2"),
    ("BAO", 3, "chains/desidr2/desidr2_3"),
    ("BAO+PP", 2, "chains/desidr2_pantheonplus/desidr2_pantheonplus_2"),
    ("BAO+PP", 3, "chains/desidr2_pantheonplus/desidr2_pantheonplus_3"),
    ("BAO+Y5", 2, "chains/desidr2_des5y/desidr2_des5y_2"),
    ("BAO+Y5", 3, "chains/desidr2_des5y/desidr2_des5y_3"),
]

GRID_POINTS: List[Tuple[str, str]] = [
    ("U", "0.04"),
    ("U", "0.06"),
    ("U", "0.08"),
    ("C1", "0.04"),
    ("C1", "0.08"),
    ("C1", "0.10"),
]

# Exact analytic prior incidence from FLEXKNOT-PRIOR.md (e1d2007f) & CardQProof.lean
PRIOR_INCIDENCE = {
    2: {"exact_expr": "308599/357604", "value_pct": 86.29629},
    3: {"exact_expr": "1 - 15907023/213847192 - (323433/53461798)*ln(400/99)", "value_pct": 91.71674},
}
HALF_LN3 = 0.5 * math.log(3.0)


def out_floor5(x: arb) -> str:
    v = float(x.lower())
    v = max(0.0, min(1.0, v))
    q = math.floor(v * 100000.0 + 1e-12)
    # Guard against float rounding above exact lower bound
    while arb(q) / arb(100000) > x and q > 0:
        q -= 1
    return f"{q / 100000.0:.5f}"


def out_ceil5(x: arb) -> str:
    v = float(x.upper())
    v = max(0.0, min(1.0, v))
    q = math.ceil(v * 100000.0 - 1e-12)
    while arb(q) / arb(100000) < x and q < 100000:
        q += 1
    return f"{q / 100000.0:.5f}"


def verified_dyadic_hull(x: arb) -> Tuple[float, float]:
    lo = math.nextafter(math.nextafter(float(x.lower()), -math.inf), -math.inf)
    hi = math.nextafter(math.nextafter(float(x.upper()), math.inf), math.inf)
    while not ((x - arb(lo)) >= 0):
        lo = math.nextafter(lo, -math.inf)
    while not ((arb(hi) - x) >= 0):
        hi = math.nextafter(hi, math.inf)
    return lo, hi


def verify_all_30_members(raw_dir: str) -> Dict[str, str]:
    with open(MANIFEST_PATH, "rb") as f:
        mraw = f.read()
    assert hashlib.sha256(mraw).hexdigest() == EXPECTED_MANIFEST_SHA
    manifest = json.loads(mraw.decode("utf-8"))
    digests = {}
    for item in manifest["files"]:
        fp = os.path.join(raw_dir, item["path"])
        with open(fp, "rb") as f:
            raw = f.read()
        assert len(raw) == item["bytes"], f"{item['path']} byte mismatch"
        assert f"{zlib.crc32(raw) & 0xffffffff:08x}" == item["crc32"], f"{item['path']} CRC32 mismatch"
        sha = hashlib.sha256(raw).hexdigest()
        assert sha == item["sha256"], f"{item['path']} SHA-256 mismatch"
        digests[item["path"]] = sha
    assert len(digests) == 30
    return digests


def parse_stats_file(stats_fp: str) -> Tuple[int, float]:
    ndead = None
    logz = None
    with open(stats_fp, "r", encoding="utf-8") as f:
        for line in f:
            s = line.strip()
            if s.startswith("ndead:"):
                ndead = int(s.split(":")[1].strip())
            elif s.startswith("log(Z)") and "=" in s:
                rhs = s.split("=")[1].strip().split()[0]
                logz = float(rhs)
    assert ndead is not None and logz is not None
    return ndead, logz


def load_dedup_polychord_run(raw_dir: str, prefix: str, N_knots: int) -> dict:
    """
    Deduplicate dead-birth + phys_live-birth (each live point included ONCE),
    verify zero likelihood ties, compute exact active live counts n_i, exact anesthetic 2.10.2
    nominal logw (n/(n+1) shrinkage, centered trapezoidal shell volumes), and 199-bit Arb weights.
    """
    dead_fp = os.path.join(raw_dir, prefix + "_dead-birth.txt")
    live_fp = os.path.join(raw_dir, prefix + "_phys_live-birth.txt")
    stats_fp = os.path.join(raw_dir, prefix + ".stats")
    ndead_stats, logz_stats = parse_stats_file(stats_fp)

    expected_cols = 6 if N_knots == 2 else 8
    seen_tokens = set()
    rows_raw = []

    for fp in (dead_fp, live_fp):
        with open(fp, "r", encoding="utf-8") as f:
            for line in f:
                s = line.strip()
                if not s:
                    continue
                toks = tuple(s.split())
                assert len(toks) == expected_cols, f"{fp}: expected {expected_cols} cols, got {len(toks)}"
                if toks not in seen_tokens:
                    seen_tokens.add(toks)
                    rows_raw.append(toks)

    assert len(rows_raw) == ndead_stats, f"{prefix}: dedup rows {len(rows_raw)} != ndead {ndead_stats}"

    # Sort ascending by exact Decimal logL (col -2); verify zero ties!
    parsed = []
    for toks in rows_raw:
        logL_d = Decimal(toks[-2])
        logLb_d = Decimal(toks[-1])
        assert logL_d.is_finite() and logLb_d.is_finite()
        parsed.append((logL_d, logLb_d, toks))
    parsed.sort(key=lambda x: x[0])

    # Exact strictly-increasing check & exact active live count n_i = #{j : logLb_j < logL_i} - i
    M = len(parsed)
    for i in range(1, M):
        assert parsed[i][0] > parsed[i - 1][0], f"{prefix}: duplicate/tied logL detected!"

    import bisect
    sorted_births_d = sorted(x[1] for x in parsed)
    n_live = np.array(
        [bisect.bisect_left(sorted_births_d, parsed[i][0]) - i for i in range(M)],
        dtype=np.int64,
    )
    assert np.all(n_live >= 1), f"{prefix}: non-positive live count!"

    logL_arr = np.array([float(x[0]) for x in parsed], dtype=np.float64)

    def compute_logw_from_logt(logt: np.ndarray) -> np.ndarray:
        logX = np.cumsum(logt)
        # Centered trapezoidal shell volumes: dX_i = (X_{i-1} - X_{i+1}) / 2
        logX_prev = np.empty(M, dtype=np.float64)
        logX_prev[0] = 0.0
        logX_prev[1:] = logX[:-1]
        logdX = np.empty(M, dtype=np.float64)
        # i = 0..M-2: logX_prev[i] + log((1 - exp(logX[i+1] - logX_prev[i])) / 2)
        diff_x = logX[1:] - logX_prev[:-1]
        logdX[:-1] = logX_prev[:-1] + np.log(-np.expm1(diff_x)) - math.log(2.0)
        # i = M-1: X_M = 0 => (X_{M-2} - 0)/2
        logdX[-1] = logX_prev[-1] - math.log(2.0)
        return logL_arr + logdX

    # Float normalized weights ONLY for priority-queue ordering and shrinkage replicate SD
    logt_nom = np.log(n_live.astype(np.float64) / (n_live.astype(np.float64) + 1.0))
    logw_nom = compute_logw_from_logt(logt_nom)
    logw_max = float(logw_nom.max())
    logZ_nom = logw_max + math.log(float(np.exp(logw_nom - logw_max).sum()))
    logZ_offset = logZ_nom - logz_stats
    assert 0.25 <= logZ_offset <= 0.45, f"{prefix}: unexpected logZ offset {logZ_offset:.4f}"

    # 100% PURE 199-bit (>= 192-bit) outward-rounded Arb nominal weights directly from raw ASCII logL & integer n_live!
    old_dps = ctx.dps
    ctx.dps = 60  # ~199 bits >= 192-bit Card Q requirement
    ln2_arb = arb(2).log()
    logX_arb: List[arb] = []
    acc_lx = arb(0)
    for i in range(M):
        ni = int(n_live[i])
        acc_lx = acc_lx + (arb(ni) / arb(ni + 1)).log()
        logX_arb.append(acc_lx)
    logw_arb: List[arb] = []
    for i in range(M):
        lx_prev = arb(0) if i == 0 else logX_arb[i - 1]
        if i < M - 1:
            dx_arg = arb(1) - (logX_arb[i + 1] - lx_prev).exp()
            logdX_i = lx_prev + dx_arg.log() - ln2_arb
        else:
            logdX_i = lx_prev - ln2_arb
        logw_arb.append(arb(parsed[i][2][-2]) + logdX_i)

    lmax_arb = arb(f"{logw_max:.12f}")  # exact shift cancels in every normalized ratio!
    w_arb_list: List[arb] = []
    W_tot_arb = arb(0)
    underflow_arb = arb(0)
    n_underflow = 0
    for i in range(M):
        wi = (logw_arb[i] - lmax_arb).exp()
        w_arb_list.append(wi)
        W_tot_arb = W_tot_arb + wi
        if logw_nom[i] - logw_max < -745.0:
            n_underflow += 1
            underflow_arb = underflow_arb + wi
    underflow_frac_hi = float((underflow_arb / W_tot_arb).upper())
    assert underflow_frac_hi < 1e-290
    logZ_arb = lmax_arb + W_tot_arb.log()
    ctx.dps = old_dps

    # Float normalized weights ONLY for priority-queue ordering and shrinkage replicate SD
    w_norm_f = np.exp(logw_nom - logw_max)
    w_norm_f /= w_norm_f.sum()

    # 256 deterministic-seed stochastic Beta(n_i, 1) shrinkage replicates (SHA-256 seed, process-invariant!)
    prefix_seed = int(hashlib.sha256(prefix.encode("utf-8")).hexdigest()[:8], 16) % 10000
    rng = np.random.default_rng(20261128 + 100 * N_knots + prefix_seed)
    n_rep = 256
    rep_weights = np.empty((n_rep, M), dtype=np.float64)
    inv_n = 1.0 / n_live.astype(np.float64)
    for r in range(n_rep):
        u = rng.uniform(1e-300, 1.0, size=M)
        logt_r = np.log(u) * inv_n
        lw_r = compute_logw_from_logt(logt_r)
        lwm_r = float(lw_r.max())
        wr = np.exp(lw_r - lwm_r)
        wr /= wr.sum()
        rep_weights[r, :] = wr

    return {
        "M": M,
        "N_knots": N_knots,
        "parsed": parsed,
        "logZ_stats": logz_stats,
        "logZ_nom": round(logZ_nom, 6),
        "logZ_offset": round(logZ_offset, 6),
        "n_underflow": n_underflow,
        "underflow_frac_hi": underflow_frac_hi,
        "w_arb_list": w_arb_list,
        "W_tot_arb": W_tot_arb,
        "w_norm_f": w_norm_f,
        "rep_weights": rep_weights,
    }


def vectorized_flexknot_hint(
    om_m: np.ndarray,
    wn: np.ndarray,
    w0: np.ndarray,
    a1: Optional[np.ndarray],
    w1: Optional[np.ndarray],
    Rc_f: float,
    cls: str,
) -> np.ndarray:
    """Fast vectorized RK2 float hint ONLY for KD-tree box splitting (never for bounds!)."""
    n = len(om_m)
    N0 = -math.log(3.0)
    steps = 40
    h = -N0 / steps
    th = np.full(n, -0.5 * math.pi if cls == "U" else -0.25 * math.pi, dtype=np.float64)
    target = math.atan(2.0) if cls == "U" else 0.25 * math.pi
    inv_Rc = 1.0 / Rc_f
    om_de = 1.0 - om_m
    done = np.zeros(n, dtype=bool)
    score = np.zeros(n, dtype=np.float64)

    if a1 is not None and w1 is not None:
        beta_R = (w0 - w1) / (1.0 - a1)
        alpha_R = w0 - beta_R
        beta_L = (w1 - wn) / a1
        lnX_a1 = -3.0 * (1.0 + alpha_R) * np.log(a1) - 3.0 * beta_R * (a1 - 1.0)
        ln_a1 = np.log(a1)

    def eval_G(N_val: float, th_v: np.ndarray, mask: np.ndarray) -> np.ndarray:
        a = math.exp(N_val)
        ai3 = a ** (-3.0)
        om = om_m[mask]
        od = om_de[mask]
        if a1 is None or w1 is None:
            wn_m = wn[mask]
            b = w0[mask] - wn_m
            opw = 1.0 + wn_m + b * a
            lnX = -3.0 * (1.0 + wn_m) * N_val - 3.0 * b * (a - 1.0)
        else:
            a1_m = a1[mask]
            right = a >= a1_m
            opw = np.where(right, 1.0 + alpha_R[mask] + beta_R[mask] * a, 1.0 + wn[mask] + beta_L[mask] * a)
            lnX = np.where(
                right,
                -3.0 * (1.0 + alpha_R[mask]) * N_val - 3.0 * beta_R[mask] * (a - 1.0),
                lnX_a1[mask] - 3.0 * (1.0 + wn[mask]) * (N_val - ln_a1[mask]) - 3.0 * beta_L[mask] * (a - a1_m),
            )
        X = np.exp(np.clip(lnX, -40.0, 40.0))
        E2 = om * ai3 + od * X
        aE2p = -3.0 * om * ai3 - 3.0 * od * X * opw
        eps = aE2p / (2.0 * E2)
        D = 3.0 * od * X * opw / E2
        s = np.sin(th_v)
        c = np.cos(th_v)
        return 0.5 * s * s + np.abs(s) * c * inv_Rc - (1.0 + eps) * s * c - D * c * c

    for j in range(steps):
        active = ~done
        if not np.any(active):
            break
        Nj = N0 + j * h
        th_a = th[active]
        k1 = eval_G(Nj, th_a, active)
        th_m = np.minimum(1.56, th_a + 0.5 * h * k1)
        k2 = eval_G(Nj + 0.5 * h, th_m, active)
        th_new = th_a + h * k2
        th[active] = th_new
        hit = active.copy()
        hit[active] = th_new > (target + 0.15)
        if np.any(hit):
            score[hit] = 0.15 + (steps - j) * 0.04
            done[hit] = True

    rem = ~done
    score[rem] = th[rem] - target
    return score


def compute_flexknot_depths(
    om_m: np.ndarray, wn: np.ndarray, w0: np.ndarray, a1: Optional[np.ndarray], w1: Optional[np.ndarray]
) -> np.ndarray:
    n = len(om_m)
    om_de = 1.0 - om_m
    max_d = np.zeros(n, dtype=np.float64)
    if a1 is not None and w1 is not None:
        beta_R = (w0 - w1) / (1.0 - a1)
        alpha_R = w0 - beta_R
        beta_L = (w1 - wn) / a1
        lnX_a1 = -3.0 * (1.0 + alpha_R) * np.log(a1) - 3.0 * beta_R * (a1 - 1.0)
        ln_a1 = np.log(a1)
    for k in range(65):
        a = (1.0 / 3.0) + (2.0 / 3.0) * (k / 64.0)
        N_val = math.log(a)
        if a1 is None or w1 is None:
            b = w0 - wn
            opw = 1.0 + wn + b * a
            lnX = -3.0 * (1.0 + wn) * N_val - 3.0 * b * (a - 1.0)
        else:
            right = a >= a1
            opw = np.where(right, 1.0 + alpha_R + beta_R * a, 1.0 + wn + beta_L * a)
            lnX = np.where(
                right,
                -3.0 * (1.0 + alpha_R) * N_val - 3.0 * beta_R * (a - 1.0),
                lnX_a1 - 3.0 * (1.0 + wn) * (N_val - ln_a1) - 3.0 * beta_L * (a - a1),
            )
        val = om_de * (a ** 3) * np.exp(np.clip(lnX, -40.0, 40.0)) * (-opw)
        np.maximum(max_d, val, out=max_d)
    return max_d


def certify_flexknot_run(run_data: dict, label: str) -> dict:
    t_run = time.time()
    M_rows = run_data["M"]
    N_knots = run_data["N_knots"]
    parsed = run_data["parsed"]
    w_norm_f = run_data["w_norm_f"]

    # Verified dyadic outer bounds for exact Arb box enclosure + exact rational phase/duration/topology
    om_lo = np.zeros(M_rows, dtype=np.float64)
    om_hi = np.zeros(M_rows, dtype=np.float64)
    wn_lo = np.zeros(M_rows, dtype=np.float64)
    wn_hi = np.zeros(M_rows, dtype=np.float64)
    w0_lo = np.zeros(M_rows, dtype=np.float64)
    w0_hi = np.zeros(M_rows, dtype=np.float64)
    a1_lo = np.zeros(M_rows, dtype=np.float64) if N_knots == 3 else None
    a1_hi = np.zeros(M_rows, dtype=np.float64) if N_knots == 3 else None
    w1_lo = np.zeros(M_rows, dtype=np.float64) if N_knots == 3 else None
    w1_hi = np.zeros(M_rows, dtype=np.float64) if N_knots == 3 else None

    is_ph = np.zeros(M_rows, dtype=bool)
    is_cross = np.zeros(M_rows, dtype=bool)
    is_pos = np.zeros(M_rows, dtype=bool)
    topo_code = np.zeros(M_rows, dtype=np.int8)  # 0=none, 1=end, 2=interior, 3=two_disjoint
    dur_lo = np.zeros(M_rows, dtype=np.float64)
    dur_hi = np.zeros(M_rows, dtype=np.float64)
    valid = np.zeros(M_rows, dtype=bool)

    topo_map = {"none": 0, "end_attached": 1, "strictly_interior": 2, "two_disjoint": 3}
    state_arr = np.zeros((M_rows, len(GRID_POINTS)), dtype=np.int8)

    for i, (_, _, toks) in enumerate(parsed):
        # N=2: H0rd, Omegam, wn, w0, logL, logLb
        # N=3: H0rd, Omegam, wn, a1, w1, w0, logL, logLb
        om_a = arb(toks[1])
        wn_a = arb(toks[2])
        om_lo[i], om_hi[i] = verified_dyadic_hull(om_a)
        wn_lo[i], wn_hi[i] = verified_dyadic_hull(wn_a)
        if N_knots == 2:
            w0_a = arb(toks[3])
            w0_lo[i], w0_hi[i] = verified_dyadic_hull(w0_a)
            valid[i] = bool((om_a > 0) and ((arb(1) - om_a) > 0))
            ph = core.classify_flexknot_phase_exact(Fraction(Decimal(toks[2])), Fraction(Decimal(toks[3])))
        else:
            a1_a = arb(toks[3])
            w1_a = arb(toks[4])
            w0_a = arb(toks[5])
            a1_lo[i], a1_hi[i] = verified_dyadic_hull(a1_a)
            w1_lo[i], w1_hi[i] = verified_dyadic_hull(w1_a)
            w0_lo[i], w0_hi[i] = verified_dyadic_hull(w0_a)
            valid[i] = bool((om_a > 0) and ((arb(1) - om_a) > 0) and (a1_a > 0) and ((arb(1) - a1_a) > 0))
            ph = core.classify_flexknot_phase_exact(
                Fraction(Decimal(toks[2])), Fraction(Decimal(toks[5])),
                Fraction(Decimal(toks[3])), Fraction(Decimal(toks[4])),
            )
        is_ph[i] = ph["is_ph"]
        is_cross[i] = ph["is_cross"]
        is_pos[i] = ph["is_pos"]
        topo_code[i] = topo_map[ph["topology"]]
        dur_lo[i] = ph["dur_lo"]
        dur_hi[i] = ph["dur_hi"]
        if ph["is_pos"] and valid[i]:
            state_arr[i, :] = -1

    om_m_f = 0.5 * (om_lo + om_hi)
    wn_f = 0.5 * (wn_lo + wn_hi)
    w0_f = 0.5 * (w0_lo + w0_hi)
    a1_f = 0.5 * (a1_lo + a1_hi) if N_knots == 3 else None
    w1_f = 0.5 * (w1_lo + w1_hi) if N_knots == 3 else None
    depth_arr = compute_flexknot_depths(om_m_f, wn_f, w0_f, a1_f, w1_f)

    # Precomputed uniform grids (<= 512 cells even after knot split + adaptive substeps!)
    grid32 = core.build_uniform_N_grid(32)
    grid96 = core.build_uniform_N_grid(96)

    EXCL_PROP = {0: (0, 3), 1: (0, 1, 3), 2: (0, 1, 2, 3, 4), 3: (3,), 4: (3, 4), 5: (3, 4, 5)}
    COMPAT_PROP = {0: (0, 1, 2), 1: (1, 2), 2: (2,), 3: (0, 1, 2, 3, 4, 5), 4: (2, 4, 5), 5: (5,)}
    ONE_THIRD_ARB = arb(1) / arb(3)

    def make_knot_grid(base_g, a1_val: Optional[arb]):
        if a1_val is None:
            return base_g
        if (a1_val - ONE_THIRD_ARB) > 0 and (arb(1) - a1_val) > 0:
            Na1 = a1_val.log()
            out = []
            for Nj, Nj1, hj, hb in base_g:
                if (Na1 - Nj) > 0 and (Nj1 - Na1) > 0:
                    h1 = Na1 - Nj
                    h2 = Nj1 - Na1
                    out.append((Nj, Na1, h1, arb(0).union(h1)))
                    out.append((Na1, Nj1, h2, arb(0).union(h2)))
                else:
                    out.append((Nj, Nj1, hj, hb))
            return out
        return base_g

    # Select top-weight non-D_pos rows covering 95.5% of D_ph posterior weight (exact single-point Arb, zero 5D wrapping!)
    cand_idxs = np.nonzero((~is_pos) & valid)[0]
    cand_order = cand_idxs[np.argsort(w_norm_f[cand_idxs], kind="mergesort")[::-1]]
    w_dph_tot = float(w_norm_f[cand_order].sum())
    if w_dph_tot > 0:
        cum_cov = np.cumsum(w_norm_f[cand_order]) / w_dph_tot
        n_take = int(np.searchsorted(cum_cov, 0.955, side="left")) + 1
        n_take = min(n_take, len(cand_order))
        top_idxs = cand_order[:n_take]
    else:
        top_idxs = cand_order[:0]

    # Vectorized float hints across all 6 (class, R_c) points to route excl vs compat without wasting calls
    hints_all = np.zeros((len(top_idxs), len(GRID_POINTS)), dtype=np.float64)
    if len(top_idxs) > 0:
        for gi, (cls, rl) in enumerate(GRID_POINTS):
            hints_all[:, gi] = vectorized_flexknot_hint(
                om_m_f[top_idxs], wn_f[top_idxs], w0_f[top_idxs],
                a1_f[top_idxs] if N_knots == 3 else None,
                w1_f[top_idxs] if N_knots == 3 else None,
                core.R_FLOAT[rl], cls,
            )

    t_cert = time.time()
    max_cells_global = 0
    tier2_rows = 0
    check_order = (1, 2, 0, 5, 4, 3)  # U_0.06, U_0.08, U_0.04, C1_0.10, C1_0.08, C1_0.04

    for k_i, idx_np in enumerate(top_idxs):
        i = int(idx_np)
        toks = parsed[i][2]
        om_a = arb(toks[1])
        wn_a = arb(toks[2])
        if N_knots == 2:
            w0_a = arb(toks[3])
            a1_a = None
            w1_a = None
        else:
            a1_a = arb(toks[3])
            w1_a = arb(toks[4])
            w0_a = arb(toks[5])

        sub_fn = lambda a, b: core.eval_flexknot_eps_D_Nbox(a, b, om_a, wn_a, w0_a, a1_a, w1_a)
        st = [0, 0, 0, 0, 0, 0]

        # Tier 1: knot-aligned 32/33-cell grid (shared ed across all 6 points!)
        g1 = make_knot_grid(grid32, a1_a)
        ed1 = [core.eval_flexknot_eps_D_Nbox(c[0], c[1], om_a, wn_a, w0_a, a1_a, w1_a) for c in g1]
        for gi in check_order:
            if st[gi] != 0:
                continue
            cls, rl = GRID_POINTS[gi]
            Rc_a, Rc_f = core.R_ARB[rl], core.R_FLOAT[rl]
            if hints_all[k_i, gi] > 0.0:
                ok, cu = core.certify_excl_from_cells(g1, ed1, Rc_a, cls)
                if cu > max_cells_global:
                    max_cells_global = cu
                if ok:
                    for ti in EXCL_PROP[gi]:
                        assert st[ti] != -1, f"CONTRADICTION {label} row={i} excl gi={gi}->ti={ti}"
                        st[ti] = 1
            else:
                ok, cu = core.certify_compat_from_cells(g1, ed1, sub_fn, Rc_a, Rc_f, cls, n_starts=2)
                if cu > max_cells_global:
                    max_cells_global = cu
                if ok:
                    for ti in COMPAT_PROP[gi]:
                        assert st[ti] != 1, f"CONTRADICTION {label} row={i} compat gi={gi}->ti={ti}"
                        st[ti] = -1

        # Tier 2: knot-aligned 96/97-cell grid ONLY if any point still unresolved!
        if 0 in st:
            tier2_rows += 1
            g2 = make_knot_grid(grid96, a1_a)
            ed2 = [core.eval_flexknot_eps_D_Nbox(c[0], c[1], om_a, wn_a, w0_a, a1_a, w1_a) for c in g2]
            for gi in check_order:
                if st[gi] != 0:
                    continue
                cls, rl = GRID_POINTS[gi]
                Rc_a, Rc_f = core.R_ARB[rl], core.R_FLOAT[rl]
                if hints_all[k_i, gi] > 0.0:
                    ok, cu = core.certify_excl_from_cells(g2, ed2, Rc_a, cls)
                    if cu > max_cells_global:
                        max_cells_global = cu
                    if ok:
                        for ti in EXCL_PROP[gi]:
                            assert st[ti] != -1, f"CONTRADICTION {label} row={i} excl2 gi={gi}->ti={ti}"
                            st[ti] = 1
                        continue
                    ok2, cu2 = core.certify_compat_from_cells(g2, ed2, sub_fn, Rc_a, Rc_f, cls, n_starts=3)
                    if cu2 > max_cells_global:
                        max_cells_global = cu2
                    if ok2:
                        for ti in COMPAT_PROP[gi]:
                            assert st[ti] != 1, f"CONTRADICTION {label} row={i} compat2 gi={gi}->ti={ti}"
                            st[ti] = -1
                else:
                    ok, cu = core.certify_compat_from_cells(g2, ed2, sub_fn, Rc_a, Rc_f, cls, n_starts=4)
                    if cu > max_cells_global:
                        max_cells_global = cu
                    if ok:
                        for ti in COMPAT_PROP[gi]:
                            assert st[ti] != 1, f"CONTRADICTION {label} row={i} compat2 gi={gi}->ti={ti}"
                            st[ti] = -1
                        continue
                    ok2, cu2 = core.certify_excl_from_cells(g2, ed2, Rc_a, cls)
                    if cu2 > max_cells_global:
                        max_cells_global = cu2
                    if ok2:
                        for ti in EXCL_PROP[gi]:
                            assert st[ti] != -1, f"CONTRADICTION {label} row={i} excl2 gi={gi}->ti={ti}"
                            st[ti] = 1

        state_arr[i, :] = st

    cert_elapsed = round(time.time() - t_cert, 2)
    cert_stats = {
        "rows_certified_points": int(len(top_idxs)),
        "tier2_rows": int(tier2_rows),
        "max_cells": int(max_cells_global),
        "elapsed_s": cert_elapsed,
    }
    for gi, (cls, rl) in enumerate(GRID_POINTS):
        cert_stats[f"rem_w_{cls}_{rl}"] = round(float(w_norm_f[state_arr[:, gi] == 0].sum()), 6)

    # Exact 199-bit outward Arb probability aggregation + 256-replicate Beta shrinkage SD!
    old_dps = ctx.dps
    ctx.dps = 60
    w_arb = run_data["w_arb_list"]
    W_tot = run_data["W_tot_arb"]
    rep_w = run_data["rep_weights"]

    def sum_mask_arb(mask: np.ndarray) -> arb:
        s = arb(0)
        for idx in np.nonzero(mask)[0]:
            s = s + w_arb[int(idx)]
        return s

    def rep_ratio_sd(num_mask: np.ndarray, den_mask: np.ndarray) -> Optional[float]:
        den_r = rep_w[:, den_mask].sum(axis=1)
        if np.any(den_r <= 0):
            return None
        num_r = rep_w[:, num_mask].sum(axis=1)
        return round(float(np.std(num_r / den_r, ddof=1)), 6)

    W_ph_arb = sum_mask_arb(is_ph)
    W_cr_arb = sum_mask_arb(is_cross)
    W_pos_arb = sum_mask_arb(is_pos)
    ph_frac = W_ph_arb / W_tot
    cr_frac = W_cr_arb / W_tot
    pos_frac = W_pos_arb / W_tot

    # Topology & duration weighted stats on D_ph
    topo_fracs = {}
    for tk, tname in ((0, "none"), (1, "end_attached"), (2, "strictly_interior"), (3, "two_disjoint")):
        m_t = is_ph & (topo_code == tk)
        tf = sum_mask_arb(m_t) / W_ph_arb if tk != 0 else sum_mask_arb(topo_code == 0) / W_tot
        topo_fracs[tname] = [out_floor5(tf), out_ceil5(tf)]

    short_mask = is_ph & (dur_hi < HALF_LN3)
    long_mask = is_ph & (dur_lo >= HALF_LN3)
    sh_f = sum_mask_arb(short_mask) / W_ph_arb
    lg_f = sum_mask_arb(long_mask) / W_ph_arb

    # Weighted quantiles of duration & depth on D_ph
    def wq(vals: np.ndarray, wts: np.ndarray):
        order = np.argsort(vals, kind="mergesort")
        sv, sw = vals[order], wts[order]
        cum = np.cumsum(sw)
        tot = float(cum[-1])
        return {f"q{int(q*100)}": round(float(sv[min(int(np.searchsorted(cum, q * tot)), len(sv) - 1)]), 5) for q in (0.10, 0.25, 0.50, 0.75, 0.90)}

    ph_w_f = w_norm_f[is_ph]
    dur_q = wq(0.5 * (dur_lo[is_ph] + dur_hi[is_ph]), ph_w_f)
    dep_q = wq(depth_arr[is_ph], ph_w_f)

    grid_out = {}
    for gi, (cls, rl) in enumerate(GRID_POINTS):
        st = state_arr[:, gi]
        key = f"{cls}_{rl}"
        entry = {}
        for pname, pmask in (
            ("ALL", np.ones(M_rows, dtype=bool)),
            ("D_ph", is_ph),
            ("D_cross", is_cross),
            ("D_pos", is_pos),
            ("D_ph_short", short_mask),
            ("D_ph_long", long_mask),
            ("D_ph_interior", is_ph & (topo_code == 2)),
            ("D_ph_end", is_ph & (topo_code == 1)),
        ):
            W_den = sum_mask_arb(pmask)
            if not (W_den > 0):
                entry[pname] = {"lo5": "NA", "hi5": "NA", "shrink_sd_lo": None, "shrink_sd_hi": None}
                continue
            m_ex = pmask & (st == 1)
            m_cm = pmask & (st == -1)
            W_ex = sum_mask_arb(m_ex)
            W_cm = sum_mask_arb(m_cm)
            lo_a = W_ex / W_den
            hi_a = (W_den - W_cm) / W_den
            entry[pname] = {
                "lo5": out_floor5(lo_a),
                "hi5": out_ceil5(hi_a),
                "lo_exact_f": float(lo_a.lower()),
                "hi_exact_f": float(hi_a.upper()),
                "shrink_sd_lo": rep_ratio_sd(m_ex, pmask),
                "shrink_sd_hi": rep_ratio_sd(pmask & (st != -1), pmask),
            }
        grid_out[key] = entry
    ctx.dps = old_dps

    # Invariant checks on this run
    inv_checks = 0
    for pop in ("ALL", "D_ph", "D_cross", "D_pos"):
        if grid_out["U_0.04"][pop]["lo5"] == "NA":
            continue
        for r1, r2 in (("U_0.04", "U_0.06"), ("U_0.06", "U_0.08"), ("C1_0.04", "C1_0.08"), ("C1_0.08", "C1_0.10")):
            assert grid_out[r1][pop]["lo_exact_f"] >= grid_out[r2][pop]["lo_exact_f"] - 1e-15
            assert grid_out[r1][pop]["hi_exact_f"] >= grid_out[r2][pop]["hi_exact_f"] - 1e-15
            inv_checks += 2
        for rl in ("0.04", "0.08"):
            assert grid_out[f"C1_{rl}"][pop]["lo_exact_f"] >= grid_out[f"U_{rl}"][pop]["lo_exact_f"] - 1e-15
            assert grid_out[f"C1_{rl}"][pop]["hi_exact_f"] >= grid_out[f"U_{rl}"][pop]["hi_exact_f"] - 1e-15
            inv_checks += 2
        if pop == "D_pos":
            for k in grid_out:
                assert grid_out[k]["D_pos"]["lo5"] == "0.00000" and grid_out[k]["D_pos"]["hi5"] == "0.00000"
                inv_checks += 1

    print(
        f"  [{label}] M={M_rows}, logZ_off={run_data['logZ_offset']:.4f}, "
        f"ph=[{out_floor5(ph_frac)},{out_ceil5(ph_frac)}] (prior {PRIOR_INCIDENCE[N_knots]['value_pct']:.2f}%), "
        f"U04=[{grid_out['U_0.04']['D_ph']['lo5']},{grid_out['U_0.04']['D_ph']['hi5']}], "
        f"U06=[{grid_out['U_0.06']['D_ph']['lo5']},{grid_out['U_0.06']['D_ph']['hi5']}], "
        f"U08=[{grid_out['U_0.08']['D_ph']['lo5']},{grid_out['U_0.08']['D_ph']['hi5']}], "
        f"C1_10=[{grid_out['C1_0.10']['D_ph']['lo5']},{grid_out['C1_0.10']['D_ph']['hi5']}] ({time.time()-t_run:.1f}s)",
        flush=True,
    )

    return {
        "rows": M_rows,
        "N_knots": N_knots,
        "logZ_stats": run_data["logZ_stats"],
        "logZ_nom": run_data["logZ_nom"],
        "logZ_offset": run_data["logZ_offset"],
        "n_underflow": run_data["n_underflow"],
        "underflow_frac_hi": run_data["underflow_frac_hi"],
        "prior_incidence": PRIOR_INCIDENCE[N_knots],
        "populations": {
            "ph_lo5": out_floor5(ph_frac), "ph_hi5": out_ceil5(ph_frac),
            "ph_shrink_sd": rep_ratio_sd(is_ph, np.ones(M_rows, dtype=bool)),
            "cross_lo5": out_floor5(cr_frac), "cross_hi5": out_ceil5(cr_frac),
            "pos_lo5": out_floor5(pos_frac), "pos_hi5": out_ceil5(pos_frac),
            "topology_fracs_on_Dph": topo_fracs,
            "short_frac_on_Dph": [out_floor5(sh_f), out_ceil5(sh_f)],
            "long_frac_on_Dph": [out_floor5(lg_f), out_ceil5(lg_f)],
            "duration_quantiles_Dph": dur_q,
            "depth_quantiles_Dph": dep_q,
        },
        "certification_stats": cert_stats,
        "invariant_checks_passed": inv_checks,
        "grid": grid_out,
    }


def main() -> None:
    t0 = time.time()
    out_dir = sys.argv[1] if len(sys.argv) > 1 else "."
    os.makedirs(out_dir, exist_ok=True)
    raw_dir = sys.argv[2] if len(sys.argv) > 2 else RAW_DIR

    print("[1/3] Verifying all 30 Flexknot Zenodo v2 members by byte count, CRC32, and SHA-256...")
    digests = verify_all_30_members(raw_dir)
    print(f"      30/30 members verified OK ({time.time()-t0:.2f}s)")

    print("[2/3] Running pure-Arb certification & 199-bit Arb nested-weight aggregation on all 6 N=2/N=3 runs...")
    runs_out = {}
    tot_inv = 0
    for sel, n_k, pref in RUN_SPECS:
        lbl = f"{sel}_N{n_k}"
        rdata = load_dedup_polychord_run(raw_dir, pref, n_k)
        res = certify_flexknot_run(rdata, lbl)
        runs_out[lbl] = res
        tot_inv += res["invariant_checks_passed"]

    output = {
        "card": "Q protocol",
        "card_sha256": "6b5e077bdc298903e412b2f8c9ed5d234d5e819b0c74974c26a5cbe0159712da",
        "arm": "Arm_B_Ormondroyd_2503.17342_Zenodo_15681379_Flexknot_N2_vs_N3",
        "manifest_sha256": EXPECTED_MANIFEST_SHA,
        "ode_precision_dps": ctx.dps,
        "nested_weight_precision_dps": 60,
        "max_cells_budget": MAX_CELLS,
        "shrinkage_replicates": 256,
        "verified_member_sha256": digests,
        "total_invariant_checks_passed": tot_inv,
        "total_elapsed_s": round(time.time() - t0, 2),
        "runs": runs_out,
    }
    out_fp = os.path.join(out_dir, "q_armB_certified_results.json")
    with open(out_fp, "w", encoding="utf-8") as f:
        json.dump(output, f, indent=2)
    print(f"[3/3] Wrote {out_fp} (total {output['total_elapsed_s']}s, {tot_inv} invariants PASS)")


if __name__ == "__main__":
    main()
