# The Boundary Trace Determines the Interior Law of the 3D Quartic Quantum Field at Every Mass

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-28)  
**Permanent record:** https://mathpreprints.org/BKLBZ.GBSDP  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25701027  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25645976

## Abstract

The φ⁴₃ field is too rough to have values at points. What must be known outside a region to predict the law of the field inside? We prove that the distributional trace of the field on the boundary is enough, for every bounded C² domain and at every positive coupling, real renormalized mass and constant external field. One family of conditional laws serves all sufficiently large enclosing reference tori and all infinite-volume Gibbs states that are locally normal, that is, locally absolutely continuous with respect to a torus law. These states are exactly the local limits from exhausting lattice cubes with mixtures of boundary values bounded by the inverse mesh. This answers questions of Barashkov and Gunaratnam for bounded C² domains and locally normal states. For a nonzero external field there is exactly one such state at every mass. At zero field let the critical mass be the infimum of the masses with uniformly bounded lattice susceptibility. There is exactly one such state at and above it, although the susceptibility diverges at the critical mass. Below it there are at least two, translation invariant and with opposite nonzero means. In the greatest and in the least state the trace also separates the two sides of an unbounded domain with locally C² boundary.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_3d-quartic-field-boundary-trace/tree/main/lean

Lean 4 (`v4.37.1`) checked conditional proofs of all three main results of version 1—Theorem 1.1 (`BoundedMarkov`), Theorem 7.1 (`PhaseBoundary`), and Theorem 9.1 (`UnboundedMarkov`)—given explicit inputs passed as theorem parameters in `lean/QuarticField/Definitions.lean` covering the published external estimates and two standard background reductions (`PhaseInputs` for Griffiths, Lebowitz, Gaussian domination, and Zhao's critical/susceptibility estimates; `GHS` and `InteriorMean`; `Heat.LineEstimate`; `NetRisk.Estimates` for Simon–Lieb, the first skeleton inequality, tubular distance, and weighted conditional Brascamp–Lieb `FibreBL`; and `FibreEquilibrium` from synchronous Langevin coupling), which are assumed rather than proved in this package. Only the spatial conclusion uses `FibreEquilibrium`; Theorems 1.1 and 7.1 have a separate proof without it. Three declarations are compared against `lean/RegistryChallenge.lean` via `lake comparator` (one unconditional finite-volume normalization helper `LatticeGibbs.Quartic.isProbabilityMeasure_gibbsMeasure` and two conditional conjunctions `QuarticField.bounded_and_phase_from_estimates` and `QuarticField.main_from_estimates`), and `nanoda 0.4.32` independently verified the exported proofs. There are no custom axioms (only Lean's standard axioms) and no external computations. No step specific to this paper is assumed in the proofs of the three main results. The literal hard-partition assertions of Proposition 4.1 and Lemma 9.2 are not formalized. See [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for exact scope, hypotheses, and verification instructions.

Theorem numbers as in version 1 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_3d-quartic-field-boundary-trace/

## Contents

- `paper/3d_quartic_field_boundary_trace_v2.pdf`: the paper (v2, 23 pages).
- `paper/3d_quartic_field_boundary_trace_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization (see [`lean/README.md`](lean/README.md)).
- `LICENSE`: repository license.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Original Lean 4 proofs and repository documentation: Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1-lean`** — [`timestamps/v1-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d-quartic-field-boundary-trace/blob/main/timestamps/v1-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d-quartic-field-boundary-trace/blob/main/timestamps/v1-lean/SHA256SUMS.txt) (397 files: lean/) | RFC 3161 (DigiCert): `2026-12-27 23:54:39 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981910** (`2026-12-28 00:15:05 UTC`)
- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d-quartic-field-boundary-trace/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d-quartic-field-boundary-trace/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 03:35:44 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981635** (`2026-12-26 03:55:38 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d-quartic-field-boundary-trace/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d-quartic-field-boundary-trace/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-28 00:31:05 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981913** (`2026-12-28 01:01:53 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
