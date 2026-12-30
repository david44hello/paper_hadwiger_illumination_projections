-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.LargeFaces

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

theorem finite_avoid {X I : Type} [Fintype X] [Nonempty X]
    (t : Finset I) (bad : I → Finset X) {δ : ℝ}
    (ht : (t.card:ℝ)*δ < 1) (hb : ∀ i ∈ t, ((bad i).card:ℝ) ≤ Fintype.card X * δ) :
    ∃ x, ∀ i ∈ t, x ∉ bad i := by
  classical
  by_contra h
  have hcover : (Finset.univ : Finset X) ⊆ t.biUnion bad := by
    intro x _
    by_contra hx
    exact h ⟨x, fun i hi hxi => hx (Finset.mem_biUnion.mpr ⟨i, hi, hxi⟩)⟩
  have hcount : Fintype.card X ≤ ∑ i ∈ t, (bad i).card := by
    calc
      Fintype.card X = (Finset.univ : Finset X).card := Finset.card_univ.symm
      _ ≤ (t.biUnion bad).card := Finset.card_le_card hcover
      _ ≤ ∑ i ∈ t, (bad i).card := by apply Finset.card_biUnion_le
  have hpos : 0 < (Fintype.card X : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card X)
  have hlt : (Fintype.card X : ℝ) < (Fintype.card X : ℝ) := by
    calc
      (Fintype.card X : ℝ) ≤ ∑ i ∈ t, ((bad i).card : ℝ) := by
        exact_mod_cast hcount
      _ ≤ ∑ _i ∈ t, (Fintype.card X : ℝ) * δ := Finset.sum_le_sum hb
      _ = (Fintype.card X : ℝ) * ((t.card : ℝ) * δ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
      _ < (Fintype.card X : ℝ) * 1 := mul_lt_mul_of_pos_left ht hpos
      _ = (Fintype.card X : ℝ) := mul_one _
  exact (lt_irrefl _) hlt

end Projection
