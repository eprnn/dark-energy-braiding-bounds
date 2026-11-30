# DESI DR2 flat-CPL certificates

Recompute the weighted exclusion brackets from the row ledger with Python 3.12 and NumPy. Download the 16 official Cobaya chains to verify the census or rerun the independent interval methods.

~~~sh
python -m pip install -r requirements.txt
sha256sum -c SHA256SUMS
python -B -W error verify.py --json-out counts.json

python -B -W error inputs.py ./chains --download
python -B -W error verify.py --chains ./chains
python -B -W error controls.py
OPENBLAS_NUM_THREADS=1 python -B -W error reclassify.py baseline ./chains
OPENBLAS_NUM_THREADS=1 python -B -W error reclassify.py sweep ./chains
~~~

For an existing copy of the input files, place each one under `chains/<dataset>/chain.<number>.txt` and run `python inputs.py ./chains` to check its size and SHA-256. The dataset keys and official file URLs are in [inputs.json](inputs.json).

The offline reaggregation recovers all 356,578 physical rows and 4,278,936 unique row-grid cells, with exact counts and rational exclusion brackets for 384 pooled and 1,536 single-chain populations in the sweep. It also recovers the separate baseline at ratio 0.04, checks overlap and logical propagation on every row, and reaggregates the paired transitions. The optional chain audit checks the official file bytes before independently recomputing each row's multiplicity, phase membership, and background validity from named decimal columns. The two reclassifiers run the proof-bearing code on all official rows, comparing every rerun label with its corresponding independent ledger. The interval search can take several minutes and requires python-flint. [Numerical proof methods and replay scope](METHODS.md) · [Official source manifest](inputs.json)

## Conditional findings

Both studies use released GR flat-CPL samples, constant effective Planck mass, luminal tensors, a matched conserved external sector, and an imposed ratio threshold over redshift 0 to 2. Results refer to finite empirical weights conditional on these choices. The four data combinations retain separate denominators. The ratio threshold is a reconstruction scenario parameter. A modified-gravity posterior or a bound from an observed gravitational wave requires additional modeling. [DESI DR2 cosmological analysis](https://arxiv.org/abs/2503.14738v3) · [GW context](https://arxiv.org/abs/1910.14035)

At the baseline ratio 0.04, each sample and trim excludes more than 99.3% of phantom-phase weight. The full-chain samples retain compatible literal crossings at weights 1,637, 372, 265, and 106 in the order Pantheon+, Union3, DES Y5, and BAO+CMB without supernovae.

In the sweep, each sample and trim excludes a majority of phantom-phase weight at U ratio 0.06 and certifies compatibility for a majority at U ratio 0.08. The corresponding minimum fractions are 89.0570% excluded and 53.0309% compatible. At U ratio 0.08 every selection also retains at least 2.5697% excluded weight. The two majority statements bracket the weighted median critical ratio on the regular branch within the tested interval $[0.06,0.08]$, including possible equality for an infimum. Each point gives a weight bound on that selection. Individual transitions are measured by the paired tests below.

At U ratio 0.10 seven selections certify every phantom-phase row compatible. The full DES Y5 chains leave four unresolved weight units out of 170,346 and zero certified exclusions. At C1 ratio 0.10 every selection still excludes a majority. On the same rows, U(0.04) to U(0.10) switches at least 99.3234% of phantom-phase weight. Removing the unit cap switches at least 52.6134% at 0.08 and 74.4262% at 0.10. All percentages above with four decimal places round outward. Only the six stated ratios enter the certified analysis.

## Files and data

The four compressed NumPy archives in [status/](status/) contain results keyed by dataset, chain $1$–$4$, and 1-based physical data-row ordinal. The archive includes integer row multiplicities and derived phase and certificate fields. The parameter vectors and complete chain files remain at the official DESI source. A row-gap or reordered official file fails the input hash or alignment checks. [DESI chain release announcement](https://www.desi.lbl.gov/2025/10/06/desi-dr2-cosmology-chains-and-data-products-released/) · [Public chain documentation](https://data.desi.lbl.gov/public/papers/y3/bao-cosmo-params/README.html)

- Row arrays use `chain`, `ordinal`, `weight`, and Boolean `ph`, `cross`, `pos`, `valid`. `ph` means $1+w<0$ somewhere on the window. `cross` means opposite strict endpoint signs of $1+w$. `pos` means both endpoints strictly positive. `valid` requires positive released dark-energy density and nonnegative residual density at $a=1$.
- Sweep arrays have axes (ratio, class, physical row). The ratios are $1/50,1/25,1/20,3/50,2/25,1/10$ in that order, then classes U and C1. Codes are $+1$ excluded, $-1$ compatible, and $0$ unresolved. `joint` is the conflict-checked union of `primary_sweep` and `independent_sweep`. `independent_sweep_direct` records signs before monotone propagation, with exact positive-endpoint control seeds at every grid point.
- `p1` is the final earlier baseline ledger and `independent_p1` is its stricter replay subset. The baseline compatibility rule permits a witness for each allowed background, while the sweep requires one witness shared across the residual band. Their interval upper endpoints can differ at U ratio 0.04.
- T0 retains all physical rows. T30 drops the first $\lfloor0.30N_c\rfloor$ rows independently per chain. The exclusion bracket retains all unresolved multiplicity in $W$ and is $[W_{\rm excluded}/W,\,1-W_{\rm compatible}/W]$. Zero-denominator brackets are null. Ratios and percent displays use exact integer or rational arithmetic.
- [Provenance](provenance.json) records prior status and source digests alongside the release-file hashes. [SHA256SUMS](SHA256SUMS) binds this export. The downloaded chains and generated `counts.json` live outside the export roster.

The input cosmology chains are from DESI Collaboration et al., *DESI DR2 Results II: Measurements of Baryon Acoustic Oscillations and Cosmological Constraints*, Phys. Rev. D **112**, 083515 (2025). The published DESI data terms and official credits apply when reusing those data. [Article DOI](https://doi.org/10.1103/tr6y-kpc6) · [DESI data license and acknowledgments](https://data.desi.lbl.gov/doc/acknowledgments/)
