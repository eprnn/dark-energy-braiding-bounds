# Reproducing the Earlier-Window (`z in [0, 4]` vs `z in [0, 2]`) Independent Certification & Local Speed-Bound Proofs

This directory packages the self-contained pure-Arb (`python-flint`) certification scripts,
source-pinned row-status accounts, population mirrors, and Lean 4.24 formal proofs for the
fixed-cohort earlier-window sensitivity study (`DESY5 T0`, `z in [0, 4]` vs `z in [0, 2]`)
and the local rolling-crossing sound-speed bounds.

## Contents

- `inputs.json`: official DESI DR2 public URLs, exact byte counts, and SHA-256 digests for
  the four flat-CPL (`base_w_wa`) and four 4-bin (`base_w-binned-3uniform`) `DESY5` Cobaya
  chains. Raw DESI chain files are **not** redistributed here.
- `data/cpl_desy5_status.npz` & `data/cpl_desy5_results.json`: source-pinned per-row
  classifications (`61,168` physical rows; primary `z <= 2` phantom denominator `W_ph_z2 = 170,346`;
  separate newly phantom `(2, 4]` weight `16`; non-phantom `z <= 4` control weight `19`) and
  exact integer summaries across all 18 `(class, R)` cells (`U` and `C1`, `R in {0.06..0.22}`).
- `data/smoothbin_desy5_status.npz` & `data/smoothbin_desy5_results.json`: source-pinned
  per-row classifications (`142,990` physical rows; primary `z <= 2` phantom denominator
  `W_ph_z2 = 410,087`; separate newly phantom `(2, 4]` weight `118`; non-phantom control weight
  `0`), fourth-amplitude `w_bin_3` prior-vs-posterior diagnostic, and exact integer summaries.
- `scripts/verify_replay.py`: fast (`< 2 s`) exact-arithmetic replay verifier checking
  `SHA256SUMS`, exact denominators, all 18 `(class, R)` outward-rounded 5dp brackets, paired
  `2C -> 4E` switch counts, and all 25 structural invariants per arm directly from the `.npz`
  row-status archives.
- `scripts/certify_cpl_arb.py` & `scripts/certify_smoothbin_arb.py`: portable pure-Arb
  (`python-flint`) from-scratch certification scripts that verify `inputs.json` chain digests
  before running.
- `lean/EarlierWindowProof.lean` (11 theorems) & `lean/LocalSpeedBounds.lean` (6 theorems),
  plus `lean/check_lean.py`: Lean 4.24.0 (`--trust=0 -DwarningAsError=true`) formal proofs
  using strictly standard axioms `[propext, Classical.choice, Quot.sound]`.

## 1. Fast Verification of Archived Accounts & Formal Proofs

Use Python 3.12 with `requirements.txt` (`numpy`, `python-flint`):

```sh
sha256sum --strict -c SHA256SUMS
python -B -W error scripts/verify_replay.py
```

To verify both Lean 4.24 modules in an environment with Lean 4.24.0 + Mathlib on `LEAN_PATH`
(set `LEAN_BIN` if `lean` is not on `PATH`):

```sh
python -B -W error lean/check_lean.py
```

## 2. Full From-Scratch Certification Rerun (Optional)

Download the 4 `DESY5` flat-CPL chains and 4 `DESY5` binned-`w` chains from the official DESI
URLs listed in `inputs.json` (or reuse verified v1 chain directories via relative paths):

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python -B scripts/certify_cpl_arb.py \
  --chains-dir ../cpl/chains/desy5 --out-dir ./rerun_cpl

OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python -B scripts/certify_smoothbin_arb.py \
  --chains-dir ../q/chains/desy5_binned --out-dir ./rerun_smoothbin
```

Both scripts verify every input chain byte size and SHA-256 digest against `inputs.json` and
pass the mandatory `z <= 2` regression gate before evaluating `z in [0, 4]`.

## 3. Explicit Scope Qualifications

1. **Flat-CPL (`z > 2.3` extrapolation):** Extending the two-parameter flat-CPL ansatz from
   `z <= 2` to `z <= 4` extrapolates `w(a) = w_0 + w_a (1 - a)` beyond the DESI BAO/SN redshift
   support (`z ~ 2.3`) without a refit.
2. **Smooth-bin fourth amplitude (`w_bin_3`):** The smooth-bin continuation uses the released
   fourth amplitude `w_bin_3` (`z in [2.1, 10]`). In `DESY5 T0`, `345,810 / 410,205` (`84.301%`)
   of posterior weight has `w_bin_3 < -1`, compared with `50.000%` under the unfiltered flat
   `Uniform[-3, 1]` prior; the prior induced after solver/validity cuts is unknown, so the full
   shift should not be attributed solely to likelihood domination.
3. **Idealized constant-drift matter tail (`EarlierWindowProof.lean`):** The infinite-past
   necessity theorem `R > 1 / (p - 1/2)` and its explicit `C^1` sharp converse hold for an
   idealized constant-drift (`sigma = 1/2` pure matter) exponential phantom tail on an early
   half-line `(-inf, N_*]`. They do **not** assert global continuation to today (`N = 0`), and
   the strict endpoint `R = 1 / (p - 1/2)` can fail under non-integrable variable drift
   `sigma(N) -> 1/2`. Treat `1 / (p - 1/2)` as an exact idealized theorem and a qualitative
   guide for realistic evolving backgrounds.
4. **Algebraic accounting vs. physical row joins:** The conditional division / paired-switch
   lemma (`ew_paired_switch_bound`) is a pure real-arithmetic inequality on nonnegative weights;
   it does **not** by itself establish physical row joins or chain membership, which are verified
   directly on the row-status archives by `scripts/verify_replay.py`.
5. **Strict vs. weak cap inequalities:** The finite-window admissibility predicates in
   `EarlierWindowProof.lean` use the strict differential inequality `> |b| / R` (`b < 2` for `U`,
   `|b| <= 1` for `C1`), whereas the idealized past-tail necessity lemmas assume only the weaker
   `>=` inequality; the sharp converse constructs a witness satisfying the strict inequality.
6. **Local speed-identity and `V >= 0` theorems (`LocalSpeedBounds.lean`):** Every theorem is
   purely local at a rolling phantom-crossing tuple (`h = 0`, `q > 0`, `D > 0`, linear `K`,
   constant cubic coupling) with no global trajectory claim. Nonnegative potential (`V >= 0`,
   `rho_ext >= 0`) is an extra conditional subfamily beyond published priors allowing `V < 0`.
