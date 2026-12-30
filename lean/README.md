<!-- LIVE-LINKS-START -->
**Lean 4 and nanoda checked the proofs. Comparator matched the statements.**

Partial formalization. Theorems 1.5 and 1.10 are covered in full. Theorem 1.6(a–c) is also covered in full. All three cases of 1.6(d) are proved for the Euclidean metric inherited from the ambient space. The change to an arbitrary kernel metric is formalized only for 1.5. The general equality cases in 1.1 and 1.2(c), uniform stability in 1.3, the remaining planar cases in 1.4 and the geometric asymptotic results in 1.7–1.9 and 1.11 remain open in this formalization.

Three of the 38 selected results take steps of this paper's own proof as hypotheses for their applications. The local stability lemma assumes sharpness at the reference body and uses the outside theorem `LocalCube`. The two finite lighting bounds in 1.11 assume explicit radius inequalities. Part (b) also needs the finite face bounds. The geometric limits needed to apply these statements to all the printed families are missing. No project axiom is declared.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The proof terms and their axiom lists check. | passed |
| nanoda | A separate kernel validates the exported results. | passed |
| Comparator | The solution agrees with the separate statement file. | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hadwiger_illumination_projections/
<!-- LIVE-LINKS-END -->

# Convex Bodies Projecting Along a Line onto a 0/1-Polytope Satisfy Hadwiger's (1957) Illumination Conjecture

Theorem numbers as in version 1 of the paper.

[Paper](https://doi.org/10.5281/zenodo.25767553) · [Claim map](CLAIM_MAP.tsv) · [Guide to the proofs](WHAT_TO_READ.md)

For the line projections in the title, the proof gives the full upper bound, the strict bound for every proper binary image and all three quantitative savings. It proves that parallelotopes give equality. For full cubes and arbitrary combinatorial cubes, the converse is proved under a restriction on the collapsed fibers. The [guide](WHAT_TO_READ.md) gives the exact restriction.

The [claim map](CLAIM_MAP.tsv) names one Lean declaration for each selected result and lists the missing claims separately. The number of declarations counts individual results and intermediate steps. A theorem with several parts can occupy several rows.

## Verification

Use Lean 4.37.1 with the Mathlib revision pinned in the project. From this directory, run

```sh
bash scripts/check.sh
```

The script checks the target list against [PrintAxioms.lean](PrintAxioms.lean), builds the proof library, prints the target types and verifies the reported axioms. To compare the proofs to the separate statement file, run

```sh
lake --no-cache comparator
```

[Projection.lean](Projection.lean) imports the proofs. [Challenge.lean](Challenge.lean) gives the comparison statements. Its 38 open proof bodies are intentional. The proof library does not import the challenge. [comparator.json](comparator.json) names the declarations to compare and the three permitted axioms.

The only outside mathematical input to a selected result is an explicit hypothesis of `Projection.sharp_neighborhood`. It gives the illumination bound close to a cube for a body whose multiplicative Banach–Mazur distance from the cube differs from one. See [Livshyts and Tikhomirov, Theorem 1](https://arxiv.org/pdf/1710.05070#page=2).

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](LICENSE).
