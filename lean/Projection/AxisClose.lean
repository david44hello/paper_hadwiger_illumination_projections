-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Flag

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

theorem axis_support {r : ℕ} (hr : 0 < r) {A : Forms r} {v : Sign r → Eucl r}
    (hv : Transversal true A v) (e : OrthonormalBasis (Fin r) ℝ (Eucl r)) {ε : ℝ}
    (h : ∀ i, ∃ s, ‖v s - e i‖ < ε) :
    Supports (Set.range v) ((Real.sqrt (r : ℝ))⁻¹ - ε) := by
  intro y hy
  obtain ⟨i, hi⟩ := large_axis hr e y hy
  obtain ⟨s, hs⟩ := h i
  have hd := abs_real_inner_le_norm y (v s - e i)
  rw [inner_sub_right, hy, one_mul] at hd
  obtain ⟨hl, hu⟩ := abs_lt.mp (hd.trans_lt hs)
  rcases le_total 0 ⟪y, e i⟫ with hpos | hneg
  · rw [abs_of_nonneg hpos] at hi
    refine ⟨v s, ⟨s, rfl⟩, ?_⟩
    linarith only [hi, hl]
  · rw [abs_of_nonpos hneg] at hi
    refine ⟨v (opposite s), ⟨opposite s, rfl⟩, ?_⟩
    rw [hv.2 rfl s, inner_neg_right]
    linarith only [hi, hu]

end Projection
