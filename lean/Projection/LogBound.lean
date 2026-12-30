-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Root

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private lemma log_le_half {x : ℝ} (hx : 0 < x) : log x ≤ x / 2 := by
  have hx2 : 0 < x / 2 := by positivity
  have hdiv := Real.log_le_sub_one_of_pos hx2
  rw [Real.log_div hx.ne' (by norm_num : (2 : ℝ) ≠ 0)] at hdiv
  have htwo := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

theorem R_log_bound {R : ℝ → ℝ}
    (h : ∀ t ∈ Ioo (0 : ℝ) (1/2), 1 < R t ∧ R t - 1 - log (R t) = 2 * log ((1-t)/t))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1/2)) :
    R t ≤ 2 + 4 * (-log t) := by
  obtain ⟨hR, heq⟩ := h t ht
  have ht0 : 0 < t := ht.1
  have ht1 : 0 < 1 - t := by linarith [ht.2]
  rw [Real.log_div ht1.ne' ht0.ne'] at heq
  have hlog : log (1 - t) ≤ 0 := by
    linarith [Real.log_le_sub_one_of_pos ht1]
  have hhalf := log_le_half (show 0 < R t by linarith)
  linarith

theorem R_unbounded {R : ℝ → ℝ}
    (h : ∀ t ∈ Ioo (0 : ℝ) (1/2), 1 < R t ∧ R t - 1 - log (R t) = 2 * log ((1-t)/t)) :
    Tendsto R (𝓝[>] 0) atTop := by
  refine tendsto_atTop.2 ?_
  intro b
  have hI : Ioo (0 : ℝ) (1/2) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (by norm_num)
  have hlog : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), log t ≤ log (1/2) - b / 2 :=
    (tendsto_atBot.1 Real.tendsto_log_nhdsGT_zero) _
  filter_upwards [hI, hlog] with t ht hlt
  obtain ⟨hR, heq⟩ := h t ht
  have ht0 : 0 < t := ht.1
  have ht1 : 0 < 1 - t := by linarith [ht.2]
  rw [Real.log_div ht1.ne' ht0.ne'] at heq
  have hlow : log (1/2) ≤ log (1 - t) :=
    Real.log_le_log (by norm_num) (by linarith [ht.2])
  have hnonneg : 0 ≤ log (R t) := Real.log_nonneg hR.le
  linarith

end Projection
