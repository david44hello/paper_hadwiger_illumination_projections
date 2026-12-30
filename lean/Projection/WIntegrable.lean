-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Backward
public import Projection.LogBound
public import Projection.BackwardUpper

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open intervalIntegral in
private lemma log_majorant_integrable (K : ℝ) :
    Integrable (fun x : ℝ => K * (1 + |log x|))
      (volume.restrict (Ioc (0 : ℝ) 1)) := by
  have hlog : IntervalIntegrable log volume (0 : ℝ) 1 := by
    apply intervalIntegrable_log'
  have hone : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 :=
    continuous_const.intervalIntegrable _ _
  have hl : Integrable log (volume.restrict (Ioc (0 : ℝ) 1)) := hlog.1
  have ho : Integrable (fun _ : ℝ => (1 : ℝ))
      (volume.restrict (Ioc (0 : ℝ) 1)) := hone.1
  exact (ho.add hl.abs).const_mul K

theorem W_integrable {c T : ℝ} {R s W : ℝ → ℝ} (hc : 0 < c)
    (hs : BackwardSolution c T R s W)
    (he : ∀ t ∈ Ioc 0 T, tailLog W t (s t) = 2*(binEntropy t+c)) :
    IntegrableOn W (Ioc 0 1) := by
  let K : ℝ := 4 * (1 / (2 * c)) + |1 / peak c|
  have hC : 0 ≤ 1 / (2 * c) := by positivity
  have hK : 0 ≤ K := by
    unfold K
    positivity
  have hK₁ : 4 * (1 / (2 * c)) ≤ K :=
    le_add_of_nonneg_right (abs_nonneg _)
  have hK₂ : |1 / peak c| ≤ K :=
    le_add_of_nonneg_left (by positivity)
  refine (log_majorant_integrable K).mono'
    (hs.weight.aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
  change ‖W x‖ ≤ K * (1 + |log x|)
  rw [Real.norm_eq_abs]
  by_cases hxt : x ≤ T
  · have ht : x ∈ Ioc 0 T := ⟨hx.1, hxt⟩
    have ht' : x ∈ Ioo (0 : ℝ) (1/2) :=
      ⟨hx.1, lt_of_le_of_lt hxt hs.time.2⟩
    have hR : 0 ≤ R x := le_trans zero_le_one (hs.root x ht').1.le
    rw [hs.factor x ht, abs_of_nonneg (mul_nonneg hR (hs.pos x ht).le)]
    calc
      R x * s x ≤ R x * (1 / (2 * c)) :=
        mul_le_mul_of_nonneg_left (backward_upper hc hs he x ht) hR
      _ ≤ (4 * (1 + |log x|)) * (1 / (2 * c)) := by
        apply mul_le_mul_of_nonneg_right _ hC
        apply (R_log_bound hs.root ht').trans
        linarith [neg_le_abs (log x)]
      _ = 4 * (1 / (2 * c)) * (1 + |log x|) := by ring
      _ ≤ K * (1 + |log x|) :=
        mul_le_mul_of_nonneg_right hK₁ (by positivity)
  · have ht : x ∈ Icc T 1 := ⟨(lt_of_not_ge hxt).le, hx.2⟩
    rw [hs.terminal x ht]
    exact hK₂.trans
      (le_mul_of_one_le_right hK (le_add_of_nonneg_right (abs_nonneg _)))

end Projection
