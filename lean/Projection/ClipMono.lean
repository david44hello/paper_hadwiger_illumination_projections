-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Backward

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

theorem truncated_order {W : ℝ → ℝ} {T q₁ q₂ : ℝ}
    (hm : StrictAntiOn W (Ioc 0 T)) (h₁ : 0 ≤ q₁) (h₂ : q₂ ≤ T) (hlt : q₁ < q₂) :
    (∀ x ∈ Ioc (0:ℝ) 1, truncate W q₂ x ≤ truncate W q₁ x) ∧
      (∀ x ∈ Ioo (0:ℝ) q₂, truncate W q₂ x < truncate W q₁ x) := by
  have hstrict : ∀ x ∈ Ioo (0 : ℝ) q₂, truncate W q₂ x < truncate W q₁ x := by
    intro x hx
    have hm₁ : max x q₁ < q₂ := max_lt hx.2 hlt
    have hm₂ : max x q₁ ∈ Ioc (0 : ℝ) T :=
      ⟨lt_of_lt_of_le hx.1 (le_max_left _ _), hm₁.le.trans h₂⟩
    have hq₂ : q₂ ∈ Ioc (0 : ℝ) T := ⟨lt_of_le_of_lt h₁ hlt, h₂⟩
    unfold truncate
    rw [max_eq_right hx.2.le]
    exact hm hm₂ hq₂ hm₁
  refine ⟨?_, hstrict⟩
  intro x hx
  by_cases h : x < q₂
  · exact (hstrict x ⟨hx.1, h⟩).le
  · have hle : q₂ ≤ x := le_of_not_gt h
    simp [truncate, max_eq_left hle, max_eq_left (hlt.le.trans hle)]

theorem positive_clipping {W : ℝ → ℝ} {T q u : ℝ}
    (hT : T ≤ 1) (hm : StrictAntiOn W (Ioc 0 T)) (hq : q ∈ Ioc 0 T)
    (hc : ∀ x ∈ Icc T 1, W x = W T)
    (hu : surplus (truncate W q) 0 u = 1) : u < W q := by
  by_contra h
  have hqu : W q ≤ u := le_of_not_gt h
  have hbound : ∀ x ∈ Icc (0 : ℝ) 1, truncate W q x ≤ W q := by
    intro x hx
    unfold truncate
    have hmax : q ≤ max x q := le_max_right _ _
    have hmax₁ : max x q ≤ 1 := max_le hx.2 (hq.2.trans hT)
    by_cases ht : max x q ≤ T
    · exact hm.antitoneOn hq ⟨lt_of_lt_of_le hq.1 hmax, ht⟩ hmax
    · have ht' : T ≤ max x q := (lt_of_not_ge ht).le
      rw [hc (max x q) ⟨ht', hmax₁⟩]
      exact hm.antitoneOn hq ⟨lt_of_lt_of_le hq.1 hq.2, le_rfl⟩ hq.2
  have hz : surplus (truncate W q) 0 u = 0 := by
    unfold surplus
    calc
      _ = ∫ x in Icc (0 : ℝ) 1, (0 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro x hx
        exact max_eq_right (sub_nonpos.mpr ((hbound x hx).trans hqu))
      _ = 0 := by simp
  exact zero_ne_one (hz.symm.trans hu)

end Projection
