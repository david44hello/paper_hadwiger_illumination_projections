-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Rate

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private lemma integral_restrict_of_zero {g : ℝ → ℝ} {a : ℝ}
    (ha : a ∈ Icc 0 1) (hg : ∀ x ∈ Icc (0 : ℝ) a, g x = 0) :
    (∫ x in Icc (0 : ℝ) 1, g x) = ∫ x in Icc a 1, g x := by
  have h : (Icc (0 : ℝ) 1).indicator g = (Icc a 1).indicator g := by
    funext x
    by_cases hx : x ∈ Icc a 1
    · have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans hx.1, hx.2⟩
      rw [indicator_of_mem hx', indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      by_cases hx' : x ∈ Icc (0 : ℝ) 1
      · have hxa : x ≤ a := le_of_not_gt fun hlt => hx ⟨hlt.le, hx'.2⟩
        rw [indicator_of_mem hx', hg x ⟨hx'.1, hxa⟩]
      · rw [indicator_of_notMem hx']
  rw [← integral_indicator measurableSet_Icc, h, integral_indicator measurableSet_Icc]

theorem cost_restrict {z : ℝ → ℝ} {a : ℝ} (ha : a ∈ Icc 0 1)
    (hz : ∀ x ∈ Icc (0:ℝ) a, z x = 0) :
    cost z = (∫ x in Icc a 1, f (z x)) ∧
      ∀ w : ℝ → ℝ, (∫ x in Icc (0:ℝ) 1, w x * z x) = ∫ x in Icc a 1, w x * z x := by
  constructor
  · unfold cost
    apply integral_restrict_of_zero ha
    intro x hx
    simp [hz x hx, f]
  · intro w
    apply integral_restrict_of_zero ha
    intro x hx
    simp [hz x hx]

end Projection
