# Earlier-window smooth-bin comparison

This replay compares the same DESY5 T0 physical rows at redshift windows
`0 ≤ z ≤ 2` and `0 ≤ z ≤ 4`. The denominator is the original
`z ≤ 2` phantom weight at both windows. The fitted smooth-bin continuation
uses the released fourth amplitude. This calculation neither reweights
the chains nor fits a new likelihood.

## Run

Use Python 3.11 or later and NumPy. Provide the two independently generated
row-sign files. The first argument is `grades.npz` and the second is
`ew_smoothbin_desy5_status.npz`. Both exact SHA-256 hashes are embedded in
`replay.py`.

```sh
python replay.py path/to/grades.npz path/to/ew_smoothbin_desy5_status.npz
```

The optional official-data check reads already available DESY source bytes.
Use the frozen `DESI-BINNED-MANIFEST.json` and the directory containing its
`Y5/chain.1.txt` through `Y5/chain.4.txt` and two corresponding YAML files.

```sh
python replay.py path/to/grades.npz path/to/ew_smoothbin_desy5_status.npz \
  --source-manifest path/to/DESI-BINNED-MANIFEST.json \
  --official-root path/to/source-root
```

The optional check reconstructs row ordinals, integer multiplicities and the
fourth-amplitude indicator directly from the official decimal tokens. It also
checks the amplitude prior in both byte-pinned YAMLs. Both invocations
produce the same exact `EXPECTED.json`.

## Meaning of the bounds

The replay aligns chain and physical row ordinal and verifies the weights
and original phase flags. It checks for opposing certificates within and
across the two windows, ratios and classes. The reported certification
counts use comparison across windows and ratios within each amplitude
class. For a switch at the same ratio a row contributes to the lower bound
when it has a short-window compatibility certificate and a long-window
exclusion certificate. Unresolved rows remain in the denominator and
are included in the upper bound unless an existing certificate rules out
the switch. The marginal intersection combines the two marginal brackets
without pooling weights. New phantom histories on the added interval
stay separate from the primary comparison.

The inputs encode previously verified classifications. This arithmetic
replay checks the signed masks, their logical consequences and the exact
weighted results. It does not regenerate the differential-equation
witnesses. The bounds concern the matched jointly conserved physical
residual family. A median endpoint is supported by strictly more than
half the original phantom weight. Median endpoints are inclusive,
since exclusion at a threshold can coexist with an infimum equal to
that threshold. A missing upper endpoint means the frozen grid provides
no upper bound for the median.

For the fourth fitted amplitude the unfiltered uniform prior on
`[-3,1]` has probability one half below `-1`. The replay reports the
corresponding weighted posterior fraction both overall and conditional
on the original phantom population. The unfiltered prior is a marginal
reference. The amplitude indicator alone does not date a phantom episode
or isolate independent high-redshift information from the assumed model
and its correlated parameters.
