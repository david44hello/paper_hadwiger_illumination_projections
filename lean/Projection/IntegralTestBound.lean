-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.WaterFill
public import Projection.Backward

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

theorem test_bound {w z : ℝ → ℝ} {s a : ℝ}
    (ha : 0 ≤ a) (hs : 0 < s) (hw : ∀ x ∈ Ioc a 1, 0 < w x)
    (hi : IntegrableOn w (Ioc a 1))
    (hz : ContinuousOn z (Icc 0 1)) (hr : MapsTo z (Icc 0 1) (Ico 0 1))
    (hc : (∫ x in Icc a 1, f (z x)) ≤ tailLog w a s)
    (hm : surplus w a s = 1) :
    (∫ x in Icc a 1, w x * z x) ≤ 1 := by
  let μ : Measure ℝ := volume.restrict (Ioc a 1)
  have hμ : ∀ᵐ x ∂μ, x ∈ Ioc a 1 :=
    ae_restrict_mem measurableSet_Ioc
  have hsub : Ioc a 1 ⊆ Icc a 1 :=
    fun _ hx => ⟨hx.1.le, hx.2⟩
  have hsub' : Icc a 1 ⊆ Icc 0 1 :=
    fun _ hx => ⟨ha.trans hx.1, hx.2⟩
  have hz' : ContinuousOn z (Icc a 1) :=
    hz.mono hsub'
  have hr' : MapsTo z (Icc a 1) (Ico 0 1) :=
    fun _ hx => hr (hsub' hx)
  have hf : ContinuousOn (fun x => f (z x)) (Icc a 1) := by
    have h : ContinuousOn (fun x => 1 - z x) (Icc a 1) :=
      continuousOn_const.sub hz'
    unfold f
    exact (h.log fun x hx => (sub_pos.mpr (hr' hx).2).ne').neg
  have hiw : Integrable w μ := hi
  have hiz : Integrable z μ :=
    hz'.integrableOn_Icc.mono_set hsub
  have hif : Integrable (fun x => f (z x)) μ :=
    hf.integrableOn_Icc.mono_set hsub
  have hiwz : Integrable (fun x => w x * z x) μ := by
    refine hiw.mono' (hiw.aestronglyMeasurable.mul hiz.aestronglyMeasurable) ?_
    filter_upwards [hμ] with x hx
    have hwx := hw x hx
    have hzx := hr' (hsub hx)
    change ‖w x * z x‖ ≤ w x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hwx.le hzx.1)]
    exact mul_le_of_le_one_right hwx.le hzx.2.le
  have hisur : Integrable (fun x => max (w x - s) 0) μ := by
    have hmeas : Measurable (fun u : ℝ => max (u - s) 0) := by
      fun_prop
    refine hiw.mono'
      (hmeas.comp_aemeasurable hiw.aemeasurable).aestronglyMeasurable ?_
    filter_upwards [hμ] with x hx
    change ‖max (w x - s) 0‖ ≤ w x
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ hs.le) (hw x hx).le
  have hidiv : Integrable (fun x => w x / s) μ := by
    simpa only [div_eq_mul_inv] using hiw.mul_const s⁻¹
  have hilog : Integrable (fun x => max (Real.log (w x / s)) 0) μ := by
    have hmeas : Measurable (fun u : ℝ => max (Real.log u) 0) := by
      fun_prop
    refine hidiv.mono'
      (hmeas.comp_aemeasurable hidiv.aemeasurable).aestronglyMeasurable ?_
    filter_upwards [hμ] with x hx
    have hp := div_pos (hw x hx) hs
    change ‖max (Real.log (w x / s)) 0‖ ≤ w x / s
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le
      ((Real.log_le_sub_one_of_pos hp).trans (sub_le_self _ zero_le_one)) hp.le
  have hbound :
      (∫ x, w x * z x - s * f (z x) ∂μ) ≤
        ∫ x, max (w x - s) 0 - s * max (Real.log (w x / s)) 0 ∂μ := by
    refine integral_mono_ae (hiwz.sub (hif.const_mul s))
      (hisur.sub (hilog.const_mul s)) ?_
    filter_upwards [hμ] with x hx
    exact (clipping (hw x hx) hs (hr' (hsub hx))).1
  rw [integral_sub hiwz (hif.const_mul s),
      integral_sub hisur (hilog.const_mul s),
      integral_const_mul, integral_const_mul] at hbound
  unfold tailLog at hc
  unfold surplus at hm
  simp only [integral_Icc_eq_integral_Ioc] at hc hm ⊢
  change (∫ x, f (z x) ∂μ) ≤
    ∫ x, max (Real.log (w x / s)) 0 ∂μ at hc
  change (∫ x, max (w x - s) 0 ∂μ) = 1 at hm
  change (∫ x, w x * z x ∂μ) ≤ 1
  linarith only [hbound, hm, mul_le_mul_of_nonneg_left hc hs.le]

end Projection
