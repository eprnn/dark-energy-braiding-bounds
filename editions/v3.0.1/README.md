# How much kinetic braiding does phantom dark energy require? Local bounds for a cubic Galileon and a finite-window test on DESI DR2 expansion histories

**Edition v3.0.1.** This typesetting patch aligns the first-page AI disclosure notice with the abstract. It keeps the research and replay instructions from v3.0.0. Historical links in the guide identify their original editions.

[GitHub release](https://github.com/eprnn/dark-energy-braiding-bounds/releases/tag/v3.0.1) · [alphaXiv](https://www.alphaxiv.org/abs/2611.dark-energy-braiding-boundsv4) · [Earlier edition](https://github.com/eprnn/dark-energy-braiding-bounds/releases/tag/v3.0.0)

# How much kinetic braiding does phantom dark energy require?

This companion contains the 30 November 2026 editorial manuscript in the shared research-paper style and the tagged v2.0.0 scientific evidence. Start with paper.pdf, or see CLAIM-CERTIFICATES.md for exact claim-to-evidence mappings and V2-REPLAY-GUIDE.md for the original replay routes. See DEPOSIT-PROVENANCE.md, LICENSE.md and DATA-NOTICES.md for version history, rights and attribution.

From this directory, with Python and the pinned NumPy and python-flint requirements from reproduction/cpl/requirements.txt installed, verify the archive and recount the published classifications.

```sh
sha256sum --strict -c MANIFEST.sha256
python -B -W error tables/build_tables.py . --check
(cd reproduction/window/joint/cpl && python -B -W error replay.py | cmp results.json -)
(cd reproduction/window/joint/smooth && python -B -W error replay.py ../../smooth/data/grades.npz ../../neon/data/smoothbin_desy5_status.npz | cmp EXPECTED.json -)
```

Expected output includes 376 bracket records and exact agreement with the released table and both window exports. Independent review checked all 16 official CPL files and 356,578 rows, the 53 Lean theorems in the cubic companion, the three local crossing examples, and the 103-node hi_class convention fixture. The row accounting consumes archived classifications. The full interval searches and the original upstream catalogues are described in the linked reproduction guides.

To typeset the editorial PDF with Tectonic 0.16.9, use the included research-paper.sty and the release-compatible cached LaTeX resources. Keep the result in a separate directory so the packaged PDF remains available for comparison.

```sh
mkdir -p rebuild
SOURCE_DATE_EPOCH=1795996800 tectonic -C --untrusted --keep-logs -o rebuild paper.tex
cmp paper.pdf rebuild/paper.pdf
```

The original default bundle failed on this host during format generation. The release-compatible local cache produced the exact PDF. The cache is an external dependency.
