-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Rate

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private lemma root_lhs_lt {x y : ℝ} (hx : 1 < x) (hxy : x < y) :
    x - 1 - log x < y - 1 - log y := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := hx0.trans hxy
  have hlog := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
  rw [Real.log_div hy0.ne' hx0.ne'] at hlog
  have hdiv : y / x < y - x + 1 := by
    rw [div_lt_iff₀ hx0]
    nlinarith [mul_pos (sub_pos.mpr hx) (sub_pos.mpr hxy)]
  linarith

theorem root_unique {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1/2)) :
    ∃! R : ℝ, 1 < R ∧ R - 1 - log R = 2 * log ((1-t)/t) := by
  let a : ℝ := 2 * log ((1-t)/t)
  have hratio : 1 < (1-t)/t := by
    rw [lt_div_iff₀ ht.1]
    linarith [ht.2]
  have ha : 0 < a := mul_pos (by norm_num) (Real.log_pos hratio)
  let B : ℝ := 2 * (a + 1)
  have hB : 1 < B := by
    dsimp [B]
    linarith
  have hlogB : log B ≤ a + 1 := by
    have hp : 0 < a + 1 := by linarith
    change log (2 * (a + 1)) ≤ a + 1
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hp.ne']
    linarith [Real.log_le_sub_one_of_pos hp,
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hupper : a ≤ B - 1 - log B := by
    linarith [show B = 2 * (a + 1) from rfl]
  have hc : ContinuousOn (fun x : ℝ => x - 1 - log x) (Icc 1 B) := by
    have hl : ContinuousOn Real.log (Icc 1 B) := by
      intro x hx
      have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
      exact (Real.continuousAt_log hx0.ne').continuousWithinAt
    exact (continuousOn_id.sub continuousOn_const).sub hl
  have ha_mem : a ∈ Icc ((1 : ℝ) - 1 - log 1) (B - 1 - log B) := by
    exact ⟨by simpa using ha.le, hupper⟩
  obtain ⟨R, hR, heq⟩ := intermediate_value_Icc hB.le hc ha_mem
  change R - 1 - log R = a at heq
  have hR1 : 1 < R := by
    refine lt_of_le_of_ne hR.1 ?_
    intro h
    rw [← h, Real.log_one] at heq
    linarith
  refine ⟨R, ⟨hR1, heq⟩, ?_⟩
  rintro S ⟨hS, hs⟩
  change S - 1 - log S = a at hs
  rcases lt_trichotomy S R with h | h | h
  · exact ((root_lhs_lt hS h).ne (hs.trans heq.symm)).elim
  · exact h
  · exact ((root_lhs_lt hR1 h).ne (heq.trans hs.symm)).elim

theorem root_strict {u v R S : ℝ} (hu : u ∈ Ioo (0 : ℝ) (1/2))
    (hv : v ∈ Ioo (0 : ℝ) (1/2)) (huv : u < v)
    (hR : 1 < R) (hS : 1 < S)
    (hr : R - 1 - log R = 2 * log ((1-u)/u))
    (hs : S - 1 - log S = 2 * log ((1-v)/v)) : S < R := by
  have hpos : 0 < (1-v)/v := by
    exact div_pos (by linarith [hv.2]) hv.1
  have hratio : (1-v)/v < (1-u)/u := by
    rw [div_lt_div_iff₀ hv.1 hu.1]
    linarith
  have hlt : S - 1 - log S < R - 1 - log R := by
    rw [hs, hr]
    exact mul_lt_mul_of_pos_left (Real.log_lt_log hpos hratio) (by norm_num)
  rcases lt_trichotomy S R with h | h | h
  · exact h
  · subst S
    exact (lt_irrefl _ hlt).elim
  · exact (not_lt_of_ge (root_lhs_lt hR h).le hlt).elim

end Projection
