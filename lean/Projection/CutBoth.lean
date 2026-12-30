-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Sections

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r : ℕ} (A : Forms r) {C : Set (Eucl r)} {U J : Finset (Fin r)} {i : Fin r}

theorem meet_both (hc : Convex ℝ C) :
    sideCells A C U J i true ∩ sideCells A C U J i false ⊆ openCells A C U (insert i J) := by
  intro s hs
  rcases Finset.mem_inter.mp hs with ⟨hs₁, hs₂⟩
  rcases Finset.mem_filter.mp hs₁ with ⟨hsU, x, hx, hxJ, hxU, hxi⟩
  rcases Finset.mem_filter.mp hs₂ with ⟨_, y, hy, hyJ, hyU, hyi⟩
  change 0 < A x i at hxi
  change A y i < 0 at hyi
  have hd : 0 < A x i - A y i := sub_pos.mpr (lt_trans hyi hxi)
  let p : ℝ := -(A y i) / (A x i - A y i)
  let q : ℝ := A x i / (A x i - A y i)
  have hp : 0 < p := div_pos (neg_pos.mpr hyi) hd
  have hq : 0 < q := div_pos hxi hd
  have hpq : p + q = 1 := by
    dsimp only [p, q]
    rw [← add_div, div_eq_iff hd.ne']
    ring
  have hi : p * A x i + q * A y i = 0 := by
    simp only [p, q, div_eq_mul_inv]
    ring
  have hA (j : Fin r) :
      A (p • x + q • y) j = p * A x j + q * A y j := by
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.mem_filter.mpr
    ⟨hsU, p • x + q • y, hc hx hy hp.le hq.le hpq, ?_, ?_⟩
  · intro j hj
    rw [hA j]
    rcases Finset.mem_insert.mp hj with rfl | hjJ
    · exact hi
    · rw [hxJ j hjJ, hyJ j hjJ, mul_zero, mul_zero, add_zero]
  · intro j hj
    have hxj := hxU j hj
    have hyj := hyU j hj
    rw [hA j]
    by_cases h : j ∈ s
    · rw [if_pos h] at hxj hyj ⊢
      exact add_pos (mul_pos hp hxj) (mul_pos hq hyj)
    · rw [if_neg h] at hxj hyj ⊢
      simpa only [add_zero] using
        add_lt_add (mul_neg_of_pos_of_neg hp hxj) (mul_neg_of_pos_of_neg hq hyj)

end Projection
