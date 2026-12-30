-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Root

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private lemma regularity_lhs_lt {x y : ℝ} (hx : 1 < x) (hxy : x < y) :
    x - 1 - log x < y - 1 - log y := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := hx0.trans hxy
  have hlog := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
  rw [Real.log_div hy0.ne' hx0.ne'] at hlog
  have hdiv : y / x < y - x + 1 := by
    apply (div_lt_iff₀ hx0).2
    nlinarith [mul_pos (sub_pos.mpr hx) (sub_pos.mpr hxy)]
  linarith

private lemma regularity_lhs_reflect {x y : ℝ} (hy : 1 < y)
    (h : x - 1 - log x < y - 1 - log y) : x < y := by
  apply lt_of_not_ge
  intro hyx
  rcases lt_or_eq_of_le hyx with hlt | heq
  · exact (regularity_lhs_lt hy hlt).not_ge h.le
  · subst x
    exact lt_irrefl _ h

theorem R_continuous {R : ℝ → ℝ}
    (h : ∀ t ∈ Ioo (0 : ℝ) (1/2), 1 < R t ∧ R t - 1 - log (R t) = 2 * log ((1-t)/t)) :
    ContinuousOn R (Ioo 0 (1/2)) := by
  intro t ht
  have hRt := (h t ht).1
  have hpos : 0 < (1-t)/t := div_pos (by linarith [ht.2]) ht.1
  have hdiv : ContinuousAt (fun s : ℝ => (1-s)/s) t :=
    (continuousAt_const.sub continuousAt_id).div continuousAt_id ht.1.ne'
  have hcont : ContinuousAt (fun s : ℝ => 2 * log ((1-s)/s)) t :=
    continuousAt_const.mul (hdiv.log hpos.ne')
  have hrhs : Tendsto (fun s : ℝ => 2 * log ((1-s)/s))
      (𝓝[Ioo (0 : ℝ) (1/2)] t) (𝓝 (R t - 1 - log (R t))) := by
    rw [(h t ht).2]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hmem : ∀ᶠ s in 𝓝[Ioo (0 : ℝ) (1/2)] t, s ∈ Ioo (0 : ℝ) (1/2) :=
    self_mem_nhdsWithin
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨b, hb, hbt⟩ := exists_between (max_lt hRt ha)
    have h1b : 1 < b := lt_of_le_of_lt (le_max_left _ _) hb
    have hab : a < b := lt_of_le_of_lt (le_max_right _ _) hb
    have hnear := (tendsto_order.1 hrhs).1 _ (regularity_lhs_lt h1b hbt)
    filter_upwards [hnear, hmem] with s hs hsI
    apply lt_trans hab
    apply regularity_lhs_reflect (h s hsI).1
    rw [(h s hsI).2]
    exact hs
  · intro b hb
    have h1b : 1 < b := hRt.trans hb
    have hnear := (tendsto_order.1 hrhs).2 _ (regularity_lhs_lt hRt hb)
    filter_upwards [hnear, hmem] with s hs hsI
    apply regularity_lhs_reflect h1b
    rw [(h s hsI).2]
    exact hs

end Projection
