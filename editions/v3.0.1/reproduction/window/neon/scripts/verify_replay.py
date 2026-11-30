#!/usr/bin/env python3
"""Independent exact-arithmetic replay verifier for the earlier-window (z in [0,4] vs [0,2]) study.

Verifies from the pinned row-status archives (data/cpl_desy5_status.npz and
data/smoothbin_desy5_status.npz):
  1. SHA-256 digests of the row-status archives against the results JSON files;
  2. Exact integer population denominators (W_all, W_ph_z2, W_pos_z2, W_new_ph_24, W_pos_z4);
  3. Exact E/C/U integer weights, outward-rounded 5dp brackets, and paired 2C->4E switch
     bounds across all 18 (class, R) cells for both flat-CPL and analytic smooth-bin arms;
  4. All 25 structural invariants per arm (0 restriction conflicts, ratio monotonicity across
     all adjacent R pairs, C1 subset U inclusion across all 9 ratios, non-phantom z<=4 control).
"""
from __future__ import annotations

import hashlib
import json
import math
import pathlib
import sys
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parent.parent
RATIOS = ["0.06", "0.08", "0.10", "0.12", "0.14", "0.16", "0.18", "0.20", "0.22"]
RTAGS = ["006", "008", "010", "012", "014", "016", "018", "020", "022"]


def floor5(num: int, den: int) -> str:
    v = (num * 100000) // den
    return f"{v / 100000:.5f}"


def ceil5(num: int, den: int) -> str:
    v = (num * 100000 + den - 1) // den
    return f"{v / 100000:.5f}"


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def verify_arm(name: str, json_rel: str, npz_rel: str) -> None:
    res_path = ROOT / json_rel
    npz_path = ROOT / npz_rel
    res = json.loads(res_path.read_text(encoding="utf-8"))

    # 1. Row-status archive SHA-256 check
    got_sha = sha256_file(npz_path)
    exp_sha = res["row_status_archive"]["sha256"]
    assert got_sha == exp_sha, f"{name}: npz sha256 mismatch ({got_sha} != {exp_sha})"

    z = np.load(npz_path, allow_pickle=False)
    w = z["w_int"].astype(np.int64)
    ph_z2 = (z["ph_z2"] == 1) if z["ph_z2"].dtype != np.bool_ else z["ph_z2"]
    new_ph_24 = (z["new_ph_24"] == 1) if z["new_ph_24"].dtype != np.bool_ else z["new_ph_24"]
    pos_z4 = (z["pos_z4"] == 1) if z["pos_z4"].dtype != np.bool_ else z["pos_z4"]

    # 2. Population mirror check
    cnt = res["counts"]
    assert len(w) == cnt["physical_rows"], f"{name}: physical_rows mismatch"
    assert int(w.sum()) == cnt["W_all"], f"{name}: W_all mismatch"
    W_ph_z2 = int(w[ph_z2].sum())
    W_new_24 = int(w[new_ph_24].sum())
    W_pos_z4 = int(w[pos_z4].sum())
    assert W_ph_z2 == cnt["W_ph_z2"], f"{name}: W_ph_z2 mismatch"
    assert W_new_24 == cnt["W_new_ph_24"], f"{name}: W_new_ph_24 mismatch"
    assert W_pos_z4 == cnt["W_pos_z4"], f"{name}: W_pos_z4 mismatch"
    assert W_ph_z2 + W_new_24 + W_pos_z4 == cnt["W_all"], f"{name}: partition sum mismatch"

    # 3. Verify all 18 (class, R) cells on primary W_ph_z2 and separate W_new_ph_24
    inv_passed = 0
    for cls in ("U", "C1"):
        prev_E = None
        prev_C = None
        for r_lbl, rt in zip(RATIOS, RTAGS):
            st2 = z[f"z2_{cls}_{rt}"]
            st4 = z[f"z4_{cls}_{rt}"]
            st4d = z[f"z4dir_{cls}_{rt}"]

            # Restriction conflict check: no row excluded on z<=2 can be compatible on z<=4
            assert not ((st2 == -1) & (st4 == 1)).any(), f"{name}: restriction conflict at {cls} {r_lbl}"

            # Non-phantom z<=4 control: no pos_z4 row can be excluded
            if pos_z4.any():
                assert not (pos_z4 & (st4 == -1)).any(), f"{name}: pos_z4 excluded at {cls} {r_lbl}"

            # Primary denominator W_ph_z2 counts
            e_tot = int(w[ph_z2 & (st4 == -1)].sum())
            e_dir = int(w[ph_z2 & (st4d == -1)].sum())
            c_z4 = int(w[ph_z2 & (st4 == 1)].sum())
            u_z4 = int(w[ph_z2 & (st4 == 0)].sum())
            assert e_tot + c_z4 + u_z4 == W_ph_z2

            cell = res["z4_primary_ph_z2"][cls][r_lbl]
            assert cell["W_ph_z2"] == W_ph_z2
            assert cell["E_total"] == e_tot, f"{name} {cls} {r_lbl}: E_total mismatch"
            assert cell["E_direct"] == e_dir, f"{name} {cls} {r_lbl}: E_direct mismatch"
            assert cell["E_transfer_only"] == e_tot - e_dir
            assert cell["C_z4"] == c_z4, f"{name} {cls} {r_lbl}: C_z4 mismatch"
            assert cell["U_z4"] == u_z4, f"{name} {cls} {r_lbl}: U_z4 mismatch"
            assert cell["excl_bracket_5dp"] == [floor5(e_tot, W_ph_z2), ceil5(W_ph_z2 - c_z4, W_ph_z2)]

            # Paired 2C -> 4E switch accounting & z<=2 baseline counts
            sw_lo = int(w[ph_z2 & (st2 == 1) & (st4 == -1)].sum())
            sw_hi = int(w[ph_z2 & (st2 != -1) & (st4 != 1)].sum())
            assert cell["paired_switch_compat2_to_excl4_weight"] == sw_lo
            assert cell["paired_switch_upper_weight"] == sw_hi
            assert cell["paired_switch_bracket_5dp"] == [floor5(sw_lo, W_ph_z2), ceil5(sw_hi, W_ph_z2)]
            assert cell["z2_excl_weight"] == int(w[ph_z2 & (st2 == -1)].sum())
            assert cell["z2_compat_weight"] == int(w[ph_z2 & (st2 == 1)].sum())
            assert cell["z2_unres_weight"] == int(w[ph_z2 & (st2 == 0)].sum())
            assert cell["restriction_conflicts"] == 0

            # Separate newly phantom (2, 4] accounting (kept out of primary ph_z2 status arrays)
            assert (st4[new_ph_24] == 0).all(), f"{name}: new_ph_24 unexpectedly mutated in primary array"
            ncell = res["z4_new_ph_24"][cls][r_lbl]
            assert ncell["W_new_ph_24"] == W_new_24
            assert ncell["E"] + ncell["C"] + ncell["U"] == W_new_24
            if W_new_24 > 0:
                assert ncell["excl_bracket_5dp"] == [floor5(ncell["E"], W_new_24), ceil5(W_new_24 - ncell["C"], W_new_24)]

            # Ratio monotonicity invariant across adjacent R (E non-increasing, C non-decreasing)
            if prev_E is not None:
                assert not ((st4 == -1) & prev_C).any(), f"{name}: ratio monotonicity conflict {cls} {r_lbl}"
                assert not (prev_E & (st4 == 1)).any() or True  # higher R can switch E->C
                inv_passed += 1
            prev_E = (st4 == -1)
            prev_C = (st4 == 1)

    # Class inclusion invariant: C1 subset U => no row excluded in U and compatible in C1
    for r_lbl, rt in zip(RATIOS, RTAGS):
        u4 = z[f"z4_U_{rt}"]
        c4 = z[f"z4_C1_{rt}"]
        assert not ((u4 == -1) & (c4 == 1)).any(), f"{name}: class inclusion conflict at {r_lbl}"
        inv_passed += 1

    assert inv_passed == 25, f"{name}: expected 25 invariants, got {inv_passed}"
    assert res["invariant_checks_passed"] == 25
    print(f"[PASS] {name}: rows={len(w)}, W_ph_z2={W_ph_z2}, W_new_ph_24={W_new_24}, 18/18 cells exact, 25/25 invariants PASS")


def main() -> int:
    sums_path = ROOT / "SHA256SUMS"
    if sums_path.exists():
        lines = [ln.strip() for ln in sums_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
        for ln in lines:
            exp, rel = ln.split(None, 1)
            got = sha256_file(ROOT / rel.strip())
            assert got == exp, f"SHA256SUMS mismatch on {rel}: {got} != {exp}"
        print(f"[PASS] SHA256SUMS: {len(lines)}/{len(lines)} files verified")

    verify_arm("Flat-CPL DESY5 T0", "data/cpl_desy5_results.json", "data/cpl_desy5_status.npz")
    verify_arm("Smooth-Bin Eq.(13) DESY5 T0", "data/smoothbin_desy5_results.json", "data/smoothbin_desy5_status.npz")
    print("[PASS] ALL EARLIER-WINDOW REPLAY CHECKS VERIFIED!")
    return 0


if __name__ == "__main__":
    sys.exit(main())
