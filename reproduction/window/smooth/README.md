# Smooth-bin earlier-window comparison

This supplement replays one directed numerical analysis of the released
DESI DR2 + CMB + DESY5 smooth-bin histories. It compares the closed windows
\(1/3\le a\le1\) and \(1/5\le a\le1\). Both windows use the original
DESY5 T0 phantom-phase weight on \(1/3\le a\le1\). The separate
added-interval check covers original nonphantom histories on \(2<z\le4\).
The registered protocol is identified by SHA-256
`8d945c27803b7661bdf1061778dbb88ab97a2d68a73284fc9c696e2120fd8221`.

The grid consists of \(R=.06,.08,.10,.12,.14,.16,.18,.20,.22\) under
each of the regular branch U and the amplitude cap C1, \(|b|\le1\).
The left initial condition is free within the selected branch. Grades
are −1 compatible, 0 unresolved, and +1 excluded. The shares represent
certification coverage in a weighted GR-fitted sample. Unresolved weight
stays in the common denominator. Assessing finite-chain variability or
changing the likelihood would require a separate analysis.

## Reproduce

Use a separate checkout of the version 1.0.1 reproduction companion.
Set `Q_REPRODUCTION` to its `reproduction/q` directory. The launcher
checks the companion's input verifier, official manifest and original
Arm A count archive before use. Python 3.14.10 with the versions in
[requirements.txt](requirements.txt) was used for the isolated replay.

```sh
python -m pip install -r requirements.txt
sha256sum --strict -c SHA256SUMS
python -B -W error replay.py fetch downloads --q-root "$Q_REPRODUCTION"
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 \
  python -B -W error replay.py full downloads --q-root "$Q_REPRODUCTION"
```

`fetch` retrieves only the four official Y5 chain files, approximately
140 MB total. A pre-existing `downloads/Y5/chain.1.txt` through
`chain.4.txt` can be used directly. Every run checks the official file
sizes, SHA-256, headers and physical row counts. Use `baseline` in
place of `full` for only the original-window source, phase and arithmetic
checks. Synthetic proof controls run as
`python -B -W error engine/synthetic.py`.

## What the replay checks

- The source packer parses the selected decimal tokens as exact rationals
  and floors the six proof coordinates to \(10^{-9}\) cells. Input chain IDs
  are one-based and physical row ordinals are zero-based. It recomputes
  \(\Omega_{bc}=(\omega_b+\omega_c)/(H_0/100)^2\), reads \(\Omega_{DE}\)
  from `omegal`, and preserves the four original smooth-bin amplitudes.
  Original integer multiplicities and chain order are preserved. The
  canonical array-content digest matches the original packed archive.
- The version 1 phase code reruns outward diagnostics on all 142,990
  original rows at \(z\le2\), including phase, duration, depth and
  topology. It matches the complete original phase array contents.
  Canonical array hashes use name, dtype, shape and little-endian
  bytes and work independently of the NPZ container encoding.
- The original six-point feasibility signs enter as the byte-identical
  [baseline grade archive](data/baseline-grades.npz). Their exact
  DESY5 T0 and T30 counts and phase brackets are rebuilt and checked
  against both the original archived recount and the v1.0.1 companion.
  Re-proving those historical feasibility signs would additionally
  require the original receipt sets for the analytic, positive, dual,
  Riccati and tightened-positive lanes. The v1.0.1 independent Arm A
  engine can perform its own classification search.
- The full verifier replays all 7,264 strict whole-hull receipts in both
  windows. It rebuilds each hull from the frozen source row indices, then
  re-evaluates the saved fixed common-`b` profiles or universal Riccati
  barriers, strict margins and closed-cell budgets. It reconstructs every
  final sign and the exact excluded, compatible and unresolved counts,
  direct and restriction-only contributions, paired transitions and the
  separate added-phase account. It compares them to the frozen files
  [account.json](data/account.json) and [grades.npz](data/grades.npz).
  Repeating the time-limited proposal searches would be a separate run.

## Numerical model

The smooth history includes all four analytic transitions centered at
\(z=0.7,1.4,2.1,10\), with width \(0.02\), and retains today's
dark-energy normalization. It integrates over the full assigned
window using outward Arb enclosures of the weighted sigmoid integrals.
The proof covers the flat background family with a separately conserved
residual satisfying \(0\le p\le\rho/3\). Within each parameter hull,
the solver uses the full allowed expansion band. Proof replay uses
160-bit Arb and exact rational comparisons. A smooth common-\(b\) witness
on the longer window restricts to the shorter one. An exclusion on the
shorter window transfers to the longer one under the same residual
family. Same-class ratio implications are applied using the exact
rational grid. Opposite signs halt replay.

The main proof kernels are byte-identical to their frozen originals.
The replay entry point uses local modules and explicit input locations.
The raw upstream chain bytes remain with their publisher. The
[verification record](VERIFICATION.txt) gives the isolated test results.

[DESI DR2 smooth-bin chains](https://data.desi.lbl.gov/public/papers/y3/bao-cosmo-params/cobaya/base_w-binned-3uniform/)
· [Analytic smooth-bin model](https://arxiv.org/html/2503.14743v2#S5.E13)
