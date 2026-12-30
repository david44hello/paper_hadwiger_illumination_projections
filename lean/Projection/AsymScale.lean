-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Rate

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

theorem subexp_scale (p m : ℕ → ℕ) (hp : ∀ r, 1 ≤ p r) :
    Tendsto (fun r : ℕ => Real.log ((p r:ℝ)+m r) / (r : ℝ)) atTop (𝓝 0) ↔
    Tendsto (fun r : ℕ => Real.log ((r:ℝ) / (1+Real.log ((p r:ℝ)+m r)))) atTop atTop := by
  let t : ℕ → ℝ := fun r => (1 + Real.log ((p r : ℝ) + m r)) / (r : ℝ)
  have hpos : ∀ᶠ r in atTop, 0 < t r := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr
    have hp' : (1 : ℝ) ≤ (p r : ℝ) := by
      exact_mod_cast hp r
    have hpm : (1 : ℝ) ≤ (p r : ℝ) + m r :=
      hp'.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
    exact div_pos
      (add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg hpm))
      (Nat.cast_pos.mpr hr)
  have hone : Tendsto (fun r : ℕ => (1 : ℝ) / (r : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have heq :
      (fun r : ℕ => Real.log ((r : ℝ) / (1 + Real.log ((p r : ℝ) + m r)))) =
      (fun r : ℕ => Real.log ((t r)⁻¹)) := by
    funext r
    simp only [t, inv_div]
  rw [heq]
  constructor
  · intro h
    have ht : Tendsto t atTop (𝓝 (0 : ℝ)) := by
      simpa only [t, add_div, zero_add] using hone.add h
    have ht' : Tendsto t atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht, hpos⟩
    have hi : Tendsto (fun r => (t r)⁻¹) atTop atTop :=
      tendsto_inv_nhdsGT_zero.comp ht'
    exact Real.tendsto_log_atTop.comp hi
  · intro h
    have hi : Tendsto (fun r => (t r)⁻¹) atTop atTop := by
      refine (Real.tendsto_exp_atTop.comp h).congr' ?_
      filter_upwards [hpos] with r hr
      exact Real.exp_log (inv_pos.mpr hr)
    have ht : Tendsto t atTop (𝓝 (0 : ℝ)) := by
      simpa only [Function.comp_def, inv_inv] using
        (tendsto_inv_atTop_zero.comp hi)
    simpa only [t, add_div, add_sub_cancel_left, sub_zero] using ht.sub hone

end Projection
