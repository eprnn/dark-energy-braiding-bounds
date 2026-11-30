# Earlier-window CPL certificate join

The two sealed row archives cover the DESI DR2 BAO+CMB+DESY5 flat-CPL chains at T0. The join follows 61,157 originally phantom rows with total weight 170,346 from \(0\le z\le2\) to \(0\le z\le4\). Four newly phantom rows with weight 16 are separate. The original phantom test uses \(w<-1\) somewhere on the short window. Extending the window extrapolates the released CPL law.

## Reproduce

With Python 3.12 in an environment for this package, run the following commands.

    python -m pip install -r requirements.txt
    sha256sum --strict -c SHA256SUMS
    python -B -W error replay.py | cmp results.json -

For an independent identity check, obtain the four official files listed with URLs and SHA-256 digests in [the source manifest](data/official-chains.json). Put them in a directory under the names chain.1.txt through chain.4.txt and pass that directory to the same replay.

    python -B -W error replay.py --chains /path/to/desy5-chain-files | cmp results.json -

The optional check authenticates the raw files and matches each chain, physical ordinal, integer multiplicity and phase flag using exact printed decimals. The standard replay checks archive digests, joins the same row keys, validates seed and transfer logic, rejects opposite signs, and recomputes all 18 settings. It uses archived feasibility signs. Repeating the directed certificate searches is a separate operation.

## Reading the results

The exact exclusion bracket is \([E/W,1-C/W]\), with excluded weight \(E\), compatible weight \(C\) and original phantom weight \(W\). A short-compatible and long-excluded row makes a switch certain. An original exclusion or a long compatibility rules out that switch. The unresolved cases retain their weights. At U and \(R=0.10\), the joint switch bracket is \([167633,169964]/170346\). The long-window median critical cap in U is bracketed by \([0.12,0.14]\), using 96,440 exclusions at 0.12 and 85,292 compatibilities at 0.14. The median bound allows equality at a grid edge. The output keeps individual seat counts, common signs, and the two-seat union separate.

The test fixes the Planck mass and tensor speed and requires \(q>0\) and \(|b|\le Rq\) across the window. Class U imposes \(b<2\), and C1 also requires \(|b|\le1\). Initial braiding is free within the class. The matched separately conserved residual has pressure between zero and one third of its density. Exclusion holds uniformly across that family, and compatibility uses a single profile for all allowed residuals. Both searches use directed lower barriers and strictly verified smooth witnesses. Restriction transfers short exclusions to the long window and long compatibilities to the short window. A third historical ledger is outside this join. Sampling uncertainty and covariant model realization require separate analysis.

The two archives distribute only row identities, integer weights, classification flags and certificate signs. The official source chains are maintained by the DESI Collaboration. [Release and credits](https://data.desi.lbl.gov/doc/acknowledgments/)
