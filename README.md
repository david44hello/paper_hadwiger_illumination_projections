# Convex Bodies Projecting Along a Line onto a 0/1-Polytope Satisfy Hadwiger's (1957) Illumination Conjecture

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/PZMDR.XGXHG  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25767553  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25767552

## Abstract

Hadwiger's illumination conjecture says that the boundary of every convex body in $`\mathbb{R}^d`$ can be illuminated by at most $`2^d`$ directions, and that only parallelotopes need all $`2^d`$. We prove it for every convex body that has a projection along a line onto a $0/1$-polytope, that is, onto a polytope whose vertices are, in suitable affine coordinates, vertices of a cube. The conjecture also holds if the image is any polytope with the face lattice of a cube, or the convex hull of arbitrary segments and points placed over the vertices of a cube of one dimension less, and, in each dimension $`d\ge 3`$, if the image is sufficiently close to one of these polytopes. For projections along planes and larger subspaces we need a condition on the normal vectors. If the image has the face lattice of a cube and the projection is along a plane, it is enough that, at every extreme point that does not lie over a vertex of the image, the outward normals restricted to this plane lie within an angle of $`90^\circ`$. For subspaces of dimension $`r\ge 3`$ we also need conditions on the image and on the fibers over its vertices. There the angle that our method allows depends on a constant $`\gamma_r`$, the largest radius of a centered ball that is guaranteed in the convex hull if one unit vector may be chosen in each of the $`2^r`$ open orthants of any linear coordinate system of $`\mathbb{R}^r`$. We prove $`\gamma_3=\sqrt{3/7}`$ and determine $`\gamma_r^{-2}`$ up to a bounded error as $`r\to\infty`$. In particular, $`\gamma_r^2\log r=\log\log r+\log 2-2+o(1)`$. If exponentially many coordinate systems and additional vectors are allowed, then the squared radius converges to the value of a variational problem on an interval. We solve this problem by an explicit integral equation and find a phase transition. The conjecture remains open in general.

## Lean 4 verification

- **Lean 4 source:** https://github.com/david44hello/paper_hadwiger_illumination_projections/tree/main/lean
- **Scope (partial formalization of version 1):** Theorems 1.5 and 1.10 are covered in full. Theorem 1.6(a–c) is covered in full, and all three cases of 1.6(d) are proved for the Euclidean metric inherited from the ambient space (change to an arbitrary kernel metric is formalized only for 1.5). The general equality cases in 1.1 and 1.2(c), uniform stability in 1.3, the remaining planar cases in 1.4, and the geometric asymptotic results in 1.7–1.9 and 1.11 remain open in this formalization. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md) for the exact per-claim status.
- **Conditional statements and outside input:** Three of the 38 selected declarations take steps of this paper's own proof as hypotheses for their applications: `Projection.sharp_neighborhood` assumes sharpness at the reference body and takes the typed outside input `LocalCube` ([Livshyts and Tikhomirov, Theorem 1](https://arxiv.org/pdf/1710.05070#page=2)), and the two finite lighting bounds in 1.11 assume explicit radius and finite face inequalities. The geometric limits needed to apply these statements to all printed families are not yet formalized.
- **Verification:** Checked with Lean 4 (4.37.1), `lake comparator`, and `nanoda`, with no custom axioms.

## Contents

- `paper/hadwiger_illumination_projections_v1.pdf`: the paper (v1, 55 pages).
- `paper/hadwiger_illumination_projections_v1.tex`: its LaTeX source.
- `lean/`: partial Lean 4 formalization (`lean/README.md`, `lean/CLAIM_MAP.tsv`, `lean/WHAT_TO_READ.md`, and proof sources).
- `LICENSE`: copyright and rights notice.
- `SHA256SUMS`: checksums of the files.
- `timestamps/`: cryptographic RFC 3161 and OpenTimestamps proofs (`timestamps/v1/`, `timestamps/lean_v1/`).

## License

- The paper (`paper/`) and Lean 4 formalization (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hadwiger_illumination_projections/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_hadwiger_illumination_projections/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 20:25:34 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982210** (`2026-12-29 20:41:32 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hadwiger_illumination_projections/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_hadwiger_illumination_projections/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (358 files: Lean 4 formalization under `lean/`) | RFC 3161 (DigiCert): `2026-12-30 06:17:58 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-30 06:17 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
