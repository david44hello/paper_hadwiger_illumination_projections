# Convex Bodies Projecting Along a Line onto a 0/1-Polytope Satisfy Hadwiger's (1957) Illumination Conjecture

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/PZMDR.XGXHG  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25767553  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25767552

## Abstract

Hadwiger's illumination conjecture says that the boundary of every convex body in $`\mathbb{R}^d`$ can be illuminated by at most $`2^d`$ directions, and that only parallelotopes need all $`2^d`$. We prove it for every convex body that has a projection along a line onto a $0/1$-polytope, that is, onto a polytope whose vertices are, in suitable affine coordinates, vertices of a cube. The conjecture also holds if the image is any polytope with the face lattice of a cube, or the convex hull of arbitrary segments and points placed over the vertices of a cube of one dimension less, and, in each dimension $`d\ge 3`$, if the image is sufficiently close to one of these polytopes. For projections along planes and larger subspaces we need a condition on the normal vectors. If the image has the face lattice of a cube and the projection is along a plane, it is enough that, at every extreme point that does not lie over a vertex of the image, the outward normals restricted to this plane lie within an angle of $`90^\circ`$. For subspaces of dimension $`r\ge 3`$ we also need conditions on the image and on the fibers over its vertices. There the angle that our method allows depends on a constant $`\gamma_r`$, the largest radius of a centered ball that is guaranteed in the convex hull if one unit vector may be chosen in each of the $`2^r`$ open orthants of any linear coordinate system of $`\mathbb{R}^r`$. We prove $`\gamma_3=\sqrt{3/7}`$ and determine $`\gamma_r^{-2}`$ up to a bounded error as $`r\to\infty`$. In particular, $`\gamma_r^2\log r=\log\log r+\log 2-2+o(1)`$. If exponentially many coordinate systems and additional vectors are allowed, then the squared radius converges to the value of a variational problem on an interval. We solve this problem by an explicit integral equation and find a phase transition. The conjecture remains open in general.

## Contents

- `paper/hadwiger_illumination_projections_v1.pdf`: the paper (v1, 55 pages).
- `paper/hadwiger_illumination_projections_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 20:25:34 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982210** (`2026-12-29 20:41:32 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
