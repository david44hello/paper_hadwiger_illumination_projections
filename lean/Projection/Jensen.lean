-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Rate

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private theorem tangent_upper {y : ℝ} (hy : y < 1) (u : ℝ) :
    y ≤ 1 - exp (-u) + exp (-u) * (f y - u) := by
  have ha : 0 < exp (-u) := Real.exp_pos _
  have hb : 0 < 1 - y := sub_pos.mpr hy
  have hl := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne', Real.log_exp] at hl
  have hm := (le_div_iff₀ ha).mp (le_sub_iff_add_le.mp hl)
  unfold f
  linear_combination hm

theorem tail_upper {t h : ℝ} {z : ℝ → ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) (hz : ContinuousOn z (Icc 0 1))
    (hr : MapsTo z (Icc 0 1) (Ico 0 1))
    (hcost : (∫ x in Icc t 1, f (z x)) ≤ 2*h) :
    (∫ x in Icc t 1, z x) ≤ (1-t) * (1-exp (-(2*h/(1-t)))) := by
  let u := 2 * h / (1 - t)
  let A := exp (-u)
  have hA : 0 < A := Real.exp_pos _
  have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  have hsub : Icc t 1 ⊆ Icc (0 : ℝ) 1 := by
    intro x hx
    exact ⟨ht.1.trans hx.1, hx.2⟩
  have hz' : ContinuousOn z (Icc t 1) := hz.mono hsub
  have hdiff : ContinuousOn (fun x => 1 - z x) (Icc t 1) :=
    continuousOn_const.sub hz'
  have hf : ContinuousOn (fun x => f (z x)) (Icc t 1) := by
    unfold f
    exact (hdiff.log (fun x hx =>
      (sub_pos.mpr (hr (hsub hx)).2).ne')).neg
  have hfi : IntegrableOn (fun x => f (z x)) (Icc t 1) :=
    hf.integrableOn_Icc
  have hcu : IntegrableOn (fun _ : ℝ => u) (Icc t 1) :=
    continuousOn_const.integrableOn_Icc
  have hca : IntegrableOn (fun _ : ℝ => 1 - A) (Icc t 1) :=
    continuousOn_const.integrableOn_Icc
  have hgi : IntegrableOn (fun x => A * (f (z x) - u)) (Icc t 1) :=
    (continuousOn_const.mul (hf.sub continuousOn_const)).integrableOn_Icc
  have hbound : (∫ x in Icc t 1, z x) ≤
      (∫ x in Icc t 1, (1 - A) + A * (f (z x) - u)) := by
    apply setIntegral_mono_on hz'.integrableOn_Icc (hca.add hgi) measurableSet_Icc
    intro x hx
    exact tangent_upper (hr (hsub hx)).2 u
  have hconst (r : ℝ) : (∫ _ in Icc t 1, r) = (1 - t) * r := by
    rw [integral_const, Measure.real, Measure.restrict_apply_univ,
      Real.volume_Icc, ENNReal.toReal_ofReal ht1.le, smul_eq_mul]
  have hu : (1 - t) * u = 2 * h := by
    rw [mul_comm]
    exact div_mul_cancel₀ (2 * h) ht1.ne'
  rw [integral_add hca hgi, integral_const_mul, integral_sub hfi hcu,
    hconst (1 - A), hconst u, hu] at hbound
  exact hbound.trans (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos hA.le (sub_nonpos.mpr hcost)))

end Projection
