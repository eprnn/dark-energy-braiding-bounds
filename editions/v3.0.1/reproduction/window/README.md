# Earlier-window comparison

The CPL and smooth-bin packages evaluate the DESY5 T0 histories on redshift windows ending at two and four. Each comparison retains the phantom-weight denominator of its original shorter window. Each package provides its own environment, ordered inputs, archived classifications and replay instructions.

- [CPL replay](cpl/README.md) covers the original labels, directed certificates, paired-transition bounds and source-row verification.
- [Smooth-bin replay](smooth/README.md) covers the matched binned histories, archive checks and source verification. From this package’s `smooth/` directory, set `Q_REPRODUCTION=$(cd ../../q && pwd)` to reuse the pinned original evidence bundled in this release.

Verify each package from its own directory with `sha256sum --strict -c SHA256SUMS`. The two SHA256SUMS files have the following SHA-256 digests.

```text
2ebe2f2caf4c42cd868b8a861ab12a95eaf8a161cb9a9db62aa0cc6324005494  cpl/SHA256SUMS
bb73aab427e1af1d5fb1c45da67363c12a452a5ad23ef9fe047f0fc5f1a503a4  smooth/SHA256SUMS
```

The joint comparisons combine the independently computed signs on matching physical rows and retain the original denominators. [CPL joint replay](joint/cpl/README.md) · [Smooth-bin joint replay](joint/smooth/README.md)

The independent Arb implementation checks both source chains and the archived row classifications. The same package contains the formal finite-window and idealized matter-era implications. [Independent implementation and formal replay](neon/README.md)

From the repository root, verify the joint smooth-bin account with its two bundled inputs. Use the NumPy version pinned in the joint package.

```sh
python -B reproduction/window/joint/smooth/replay.py \
  reproduction/window/smooth/data/grades.npz \
  reproduction/window/neon/data/smoothbin_desy5_status.npz \
  | cmp reproduction/window/joint/smooth/EXPECTED.json -
```
