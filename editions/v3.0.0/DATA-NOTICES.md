# Data sources, attribution and modifications

## DESI DR2 cosmology chains

The DESI Collaboration released the CPL and three-uniform-bin cosmological chains used here. The CPL and smooth-bin inputs combine DESI BAO and CMB information with the supernova compilation named in each cohort. The release includes a cohort without supernovae. DESI makes its data available under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). [DR2 chain archive and documentation](https://data.desi.lbl.gov/public/papers/y3/bao-cosmo-params/) · [DESI data license and acknowledgments](https://data.desi.lbl.gov/doc/acknowledgments/)

- DESI Collaboration, *DESI DR2 Results II: Measurements of Baryon Acoustic Oscillations and Cosmological Constraints*. [arXiv:2503.14738](https://arxiv.org/abs/2503.14738)
- K. Lodha et al., *Extended Dark Energy analysis using DESI DR2 BAO measurements*, for the extended analysis of binned dark energy. [arXiv:2503.14743](https://arxiv.org/abs/2503.14743)

For CPL, the project selected chain rows and retained chain identifiers, row ordinals and weights alongside classifications computed here. For the smooth-bin analysis, it aggregated classifications into counts and weighted summaries. The input manifests identify the source files and their checksums. [CPL input manifest](reproduction/cpl/inputs.json) · [Smooth-bin input manifest](reproduction/q/inputs/DESI-BINNED-MANIFEST.json)

The earlier-window comparison uses the DESY5 CPL and smooth-bin chains. It retains weights or their aggregate sums, derives phase membership and adds interval certificates and classifications for the two windows. [CPL source and transformations](reproduction/window/cpl/README.md) · [Smooth-bin source and transformations](reproduction/window/smooth/README.md)

### DESI acknowledgment

This research used data obtained with the Dark Energy Spectroscopic Instrument (DESI). DESI construction and operations is managed by the Lawrence Berkeley National Laboratory. This material is based upon work supported by the U.S. Department of Energy, Office of Science, Office of High-Energy Physics, under Contract No. DE–AC02–05CH11231, and by the National Energy Research Scientific Computing Center, a DOE Office of Science User Facility under the same contract. Additional support for DESI was provided by the U.S. National Science Foundation (NSF), Division of Astronomical Sciences under Contract No. AST-0950945 to the NSF’s National Optical-Infrared Astronomy Research Laboratory; the Science and Technology Facilities Council of the United Kingdom; the Gordon and Betty Moore Foundation; the Heising-Simons Foundation; the French Alternative Energies and Atomic Energy Commission (CEA); the National Council of Humanities, Science and Technology of Mexico (CONAHCYT); the Ministry of Science and Innovation of Spain (MICINN), and by the DESI Member Institutions: www.desi.lbl.gov/collaborating-institutions. The DESI collaboration is honored to be permitted to conduct scientific research on I’oligam Du’ag (Kitt Peak), a mountain with particular significance to the Tohono O’odham Nation. Any opinions, findings, and conclusions or recommendations expressed in this material are those of the author(s) and do not necessarily reflect the views of the U.S. National Science Foundation, the U.S. Department of Energy, or any of the listed funding agencies.

## Ormondroyd flexknot chains

Adam Ormondroyd (2025), *Nonparametric reconstructions of dynamical dark energy using flexknots*, version 2, Zenodo. The dataset credits Will Handley, Michael Hobson and Anthony Lasenby as supervisors. It is licensed under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). [Versioned dataset and citation](https://doi.org/10.5281/zenodo.15681379) · [Reconstruction paper](https://arxiv.org/abs/2503.08658) · [DR2 comparison paper](https://arxiv.org/abs/2503.17342)

The six replay archives select the two- and three-knot chains for BAO alone, BAO with Pantheon+, and BAO with DESY5. They retain source-line references, derived log weights and membership information, and add classifications computed for this study. The input manifest identifies the upstream archive and selected members. [Flexknot input manifest](reproduction/q/inputs/FLEXKNOT-MANIFEST.json)
