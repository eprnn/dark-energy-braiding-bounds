# Clean CPL replay check

A fresh copy of this package ran with Python 3.12.14, NumPy 2.5.5 and python-flint 0.9.0. The four source chains were mounted from an existing data cache and independently verified by byte size and SHA-256. This verification used local pinned copies. The optional network download command is provided for obtaining those copies.

- The stand-alone audit matched all 36 window-grid distributions and 18 paired weights by Boolean closure and exact integer sums.
- The full replay reparsed all official source decimals, reproduced the signed exact row and coordinate arrays and wider-window phase appendix, and matched the old-window seed projection to the pinned v1 source file.
- The full replay reconstructed and verified all 4,950 new directed certificates and matched the stored signed status tensors and weighted totals. A replay took about a minute on the local Linux host.
- The frozen numerical output files match their original roster. See the [source pins](provenance.json) and the [output manifest](evidence/SHA256SUMS).

The older proof-search record used sampled numerical receipt replays as preflight guards alongside exact aggregation of all six historical ratio pairs. This clean run checks the inherited labels as an archived projection and replays every new receipt.
