# Reproducing the Q results

This supplement recomputes the reported bounds for non-CPL expansion
histories from the derived certification evidence. Incidence denotes a
phantom episode anywhere on \(1/3\le a\le1\). Exclusion is conditional on
that event and on the specified finite grid, minimal coupling and stability
test. Total duration includes all phantom segments in \(\ln a\); short means
less than \(\tfrac12\ln3\). These results describe the released, weighted
GR-fitted samples. Each observational selection and flexknot order is
normalized separately.

## Run the archived arithmetic and row replay

Use Python 3.12 with [requirements.txt](requirements.txt).

```sh
python -m pip install -r requirements.txt
sha256sum --strict -c SHA256SUMS
python -B -W error -m unittest -v test_replay
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python -B -W error replay.py > results.json
cmp results.json data/replayed-results.json
```

- **Arm A** uses exact integer multiplicity counts for both original
  analyses and four selections, each with T0 and T30. T30 discards the
  first \(\lfloor0.30N_c\rfloor\) physical rows of chain \(c\) before
  weighting. The count order is excluded, compatible, unresolved, then
  those same categories for possibly eligible phase weight. The replay
  reconstructs the uncertain-denominator brackets as exact fractions and
  intersects the two independent marginal brackets on the shared physical
  target. The topology and duration counts included here use the original
  directed classifications. The matched CPL brackets are reference input
  fractions for marginal subtraction. There is no Arm A per-row union.
- **Arm B** contains six compact NPZs with proof signs, packed phase and
  duration flags, stored nominal binary64 log weights and one-based source
  line numbers. No cosmological parameter values or likelihoods are
  included. The flag order is in [arm-b-expected.json](data/arm-b-expected.json).
  Source line zero means absent. Sign \(+1\) means excluded, \(-1\) means
  compatible and zero means unresolved. Sign rows are in grid order
  U .04/.06/.08 then C1 .04/.08/.10. The replay checks both source grids,
  verifies implications across classes and ratios, joins compatible
  certificates without contradictory signs, and recalculates empirical
  bounds from the nominal weights with 192-bit outward Arb. Each archived
  endpoint is compared on the exact \(10^{-16}\) decimal grid. The JSON
  includes unweighted joint sign counts for each stratum. This uses
  the pinned anesthetic nominal measure for the union. The independent
  classifier's rederived decimal weights are kept out of that union.

The exact-fraction [results](data/replayed-results.json) recover the
original Arm A U .04 worst lower bounds of 97.45% at T0 and 97.41% at T30,
and the later marginal-intersection lower bounds of 98.67% and 98.61%.
In Arm B the U .06 long-minus-short exclusion gap is at least
65.00719 percentage points in all six runs. The joint U .04 bounds leave
the ordering open in each run. The replay includes the analytic flexknot
prior incidences of 86.29629% and 91.71674% for two and three knots. Certification brackets and finite sampling
or nested shrinkage variability are separate quantities.

## Obtain and verify the original inputs

The repository distributes manifests and derived evidence. Download the
source files from their publishers and keep them in a separate working
directory. The two manifests pin the official file names, bytes and SHA-256.
The flexknot manifest additionally pins the archive checksum and selected
member CRCs.

```sh
python verify_inputs.py fetch-a downloads/arm-a
mkdir -p downloads
curl --fail --location 'https://zenodo.org/records/15681379/files/zenodo.zip?download=1' \
  --output downloads/flexknot.zip
python verify_inputs.py extract-b downloads/flexknot.zip downloads/arm-b
python source_rows.py A downloads/arm-a
python source_rows.py B downloads/arm-b
```

The full Zenodo ZIP is about 1.49 GB. A pre-existing extraction of the
30 listed members is sufficient. Use `python verify_inputs.py verify A|B DIRECTORY`
with the desired literal arm. Source replay independently checks Arm A chain row counts and both
retained integer weight totals. In Arm B it checks exact source-line identity, deduplication,
likelihood order, and rational phase, topology and duration membership.
For bitwise verification of the six native nominal log-weight vectors,
install both [inputs/source-python.lock](inputs/source-python.lock) and
[inputs/source-arb.lock](inputs/source-arb.lock) in a separate Python 3.12
environment using `pip install --require-hashes -r inputs/source-python.lock -r inputs/source-arb.lock`.
Append `--native-weights` to the Arm B source command. The row replay above needs no anesthetic or downloads.

[DESI DR2 smooth-bin chain directory](https://data.desi.lbl.gov/public/papers/y3/bao-cosmo-params/cobaya/base_w-binned-3uniform/)
· [Published analytic smooth-bin Eq. 13](https://arxiv.org/html/2503.14743v2#S5.E13)
· [Zenodo flexknot release v2](https://zenodo.org/records/15681379)
· [Flexknot modelling and priors](https://arxiv.org/html/2503.17342)
· [Pinned anesthetic reader](https://github.com/handley-lab/anesthetic/tree/b6076caf9c644a8a963d2a17243c2ccfd43733e8)

## Check the interval implementation and Lean statements

```sh
python -B -W error engine/card_q_core.py
python -B -W error engine/certify_q_armA_arb.py work/independent-a downloads/arm-a
python -B -W error engine/certify_q_armB_arb.py work/independent-b downloads/arm-b
bash formal/replay.sh /path/to/prebuilt-mathlib /path/to/lean
```

The first engine command executes synthetic, archived-benchmark and prior
checks without data. The next two are optional full classification search
drivers for the independent interval implementation, with data locations, result destinations and protocol metadata adapted to
this supplement. They can be CPU
intensive. Arm A runs the independent smooth-bin feasibility search and
Arm B runs the independent flexknot search and its own decimal-likelihood
weight calculation. Neither command reconstructs the other original
search or the joined output. The headline replay tests the distributed
evidence and its arithmetic, and the source check tests source identities
and phases. They do not re-prove every distributed feasibility sign.

The Lean launcher uses Lean 4.24.0 at commit
`797c613eb9b6d4ec95db23e3e00af9ac6657f24b` and prebuilt Mathlib at
`f897ebcf72cd16f89ab4577d0c826cd14afaafc7`.
It audits the Q lemmas through a fresh import with trust zero and warnings
as errors. The formal scope covers the uncertain-phase denominator,
positive-phase control, algebra and conservation identities. Empirical
row classifications, numerical phase and field enclosures, nominal weights
and evidence aggregation are handled by the numerical code. The independent
source engine and protocol hashes are recorded in
[data/provenance.json](data/provenance.json).
