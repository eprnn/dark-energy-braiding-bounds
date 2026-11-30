# DES Y5 flat-CPL earlier-window certificate replay

Replay the DES Y5 T0 comparison on $0\le z\le2$ and $0\le z\le4$. DES Y5 T0 contains 61,168 physical rows with integer weight 170,381. Both windows retain its original short-window phantom cohort of 61,157 rows and weight 170,346. The setup uses matched conserved matter, constant Planck mass, luminal tensors and free initial braiding in each window. It concerns reconstruction for the released GR flat-CPL backgrounds. An observational likelihood for modified gravity requires separate work.

## Run the checks

Use Python 3.12 with the dependencies pinned in [requirements.txt](requirements.txt).

~~~sh
python -m pip install -r requirements.txt
sha256sum --strict -c SHA256SUMS
python -B -W error audit_ledger.py
python -B -W error report.py evidence

python -B -W error inputs.py ./chains --download
OPENBLAS_NUM_THREADS=1 python -B -W error replay.py ./chains
~~~

To use an existing copy, pass the directory containing the four `chain.N.txt` files to `inputs.py` without `--download`, then pass that same path to `replay.py`. A v1 CPL input cache can be used directly via its `desy5` subdirectory. The [input manifest](inputs.json) gives the official URLs, individual lengths and SHA-256 values. Approximately 58 MB of input data are retrieved into the requested directory. The complete chain text stays with the official provider.

The first two Python commands run offline. They recover all window-grid and paired counts from the saved labels without reading any chain coordinates. The full replay reparses original decimal weights and coordinates, checks every reconstructed array against the older signed byte projection, checks the wider-window phase appendix, rebuilds each accepted parameter box, and exactly replays every new interval proof on its certified cells. The absolute inputs to each new exclusion or witness are thereby checked independently of candidate search. The printed [frozen account](evidence/REPORT.txt) retains all unresolved weight in the denominator.

You can also run `replay.py ./chains --v1 /path/to/v1-checkout` to check that the bundled old-window sign projection is exactly the `primary_sweep` field of the pinned v1 `reproduction/cpl/status/desy5.npz`. The v1 package covers its own earlier reclassification and convergence controls. [Original study and reproduction](https://github.com/eprnn/dark-energy-braiding-bounds) · [Input and code provenance](provenance.json)

## File conventions and bounds

The arrays use dataset DES Y5 with chain number 1–4 and 1-based physical row ordinal. Zero-based row indices in `certificates.jsonl.gz` index that very same archive order before trimming. Ratios are exactly `3/50, 2/25, 1/10, 3/25, 7/50, 4/25, 9/50, 1/5, 11/50`. Status tensors are indexed as (window, class, ratio, physical row), with short then long window and U then C1. Archived short statuses and the outer inherited mask omit the window axis. In the separate `prior/desy5-primary.npz`, the six historical ratios come first, the amplitude class second, and the physical row last.

The status codes are excluded `+1`, compatible `-1` and unresolved `0`. A shorter-window exclusion propagates to the longer window. A longer-window fixed witness also supplies a short compatibility certificate under the matched pointwise background bounds. The direct tensor records where a newly evaluated exact proof was accepted. At a fixed ratio and class, the certain paired weight sums the exact intersection of short compatibility and long exclusion. Its upper bound includes every row that remains eligible for that transition given the existing certificates. A certified exclusion bracket has endpoints $W_E/W$ and $1-W_C/W$. The phase appendix separately records histories that first become phantom when the domain is expanded. [Physics and proof scope](METHODS.md)

## Resources and scope

The recorded trial search ran on one shared logical CPU, with U searched first and C1 second. The resumed process used about 626 CPU seconds and 83.7 MiB peak RSS. The incomplete first invocation used between 179 and 245 observed or conservatively bounded CPU seconds. About 29.9 minutes elapsed from the first launch through the full accounting output, including the recovery interval. The original run restored only complete receipts whose exact margins replayed. The [runtime record](evidence/RUNTIME.json) describes accounting precision and the unobserved peak of the interrupted invocation.

The package checks the recorded proofs, including both signs at each window where they were found. The evidence uses the archived old-window proof statuses and new directed certificates. Repeating candidate discovery requires the original search schedule and proposal collection. Unresolved cells remain unresolved in the exact accounting. The [clean replay record](REPLAY-CHECK.md) describes which checks were run for this package.

## Attribution

The source chain files are a DESI Collaboration data release. The analysis retains row numbers and multiplicities, computes exact endpoint membership and closed coordinate floors, and adds reconstruction certificate labels. DESI releases the source data under CC BY 4.0. Cite the source paper and retain the official acknowledgment when using the data and derived work. [DESI DR2 Results II](https://doi.org/10.1103/tr6y-kpc6) · [Official release documentation](https://data.desi.lbl.gov/public/papers/y3/bao-cosmo-params/README.html) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) · [DESI license and acknowledgment](https://data.desi.lbl.gov/doc/acknowledgments/) · [Original study data notices](https://github.com/eprnn/dark-energy-braiding-bounds/blob/main/DATA-NOTICES.md)
