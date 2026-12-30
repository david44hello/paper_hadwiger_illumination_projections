-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Cutoff

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private lemma joined_product_integrable {T a : ℝ} {M R v : ℝ → ℝ}
    (hr : ContinuousOn R (Ioc 0 T)) (hp : ∀ x ∈ Ioc 0 T, 0 < R x)
    (hv : Barrier T M v) (ha : a ∈ Ioc 0 T) :
    IntegrableOn (fun x => R x * v x) (Icc a T) := by
  have hsub : Icc a T ⊆ Ioc 0 T := by
    intro x hx
    exact ⟨ha.1.trans_le hx.1, hx.2⟩
  have hR : ContinuousOn R (Icc a T) := hr.mono hsub
  have hanti : AntitoneOn v (Icc a T) := by
    intro x hx y hy hxy
    exact hv.1 (hsub hx) (hsub hy) hxy
  have hvi : IntegrableOn v (Icc a T) := by
    first
    | exact hanti.integrableOn_isCompact isCompact_Icc
    | exact hanti.integrableOn_Icc
    | have hanti' : AntitoneOn v (uIcc a T) := by
        rw [uIcc_of_le ha.2]
        exact hanti
      have hi : IntervalIntegrable v volume a T := hanti'.intervalIntegrable
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le ha.2).mp hi
  first
  | exact hvi.continuousOn_mul hR isCompact_Icc
  | simpa only [mul_comm] using hvi.mul_continuousOn hR isCompact_Icc
  | have hb : IntegrableOn (fun x => R x * v a) (Icc a T) :=
      (hR.mul continuousOn_const).integrableOn_Icc
    have hri : IntegrableOn R (Icc a T) := hR.integrableOn_Icc
    refine Integrable.mono' hb
      (hri.aestronglyMeasurable.mul hvi.aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem measurableSet_Icc ?_
    intro x hx
    have hx' := hsub hx
    have hpos := (hp x hx').le
    change ‖R x * v x‖ ≤ R x * v a
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hpos (hv.2 x hx').1)]
    exact mul_le_mul_of_nonneg_left (hv.1 ha hx' hx.1) hpos

theorem joined_profile {T C : ℝ} {M R v : ℝ → ℝ}
    (ht : T < 1) (hc : 0 < C) (hm : 1 < (1-T)*C)
    (hr : ContinuousOn R (Ioc 0 T)) (hp : ∀ x ∈ Ioc 0 T, 0 < R x)
    (hv : Barrier T M v) (a : ℝ) (ha : a ∈ Ioc 0 T) :
    IntegrableOn (joinWeight T C R v) (Icc a 1) ∧
    (∀ x ∈ Icc a 1, 0 ≤ joinWeight T C R v x) ∧
    1 < ∫ x in Icc a 1, joinWeight T C R v x := by
  have hprod := joined_product_integrable hr hp hv ha
  have hleft : IntegrableOn (joinWeight T C R v) (Ico a T) := by
    have hsub : Ico a T ⊆ Icc a T := by
      intro x hx
      exact ⟨hx.1, hx.2.le⟩
    refine Integrable.congr (hprod.mono_set hsub) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ico ?_
    intro x hx
    simp [joinWeight, hx.2]
  have heq : EqOn (joinWeight T C R v) (fun _ => C) (Icc T 1) := by
    intro x hx
    simp [joinWeight, not_lt.mpr hx.1]
  have hright : IntegrableOn (joinWeight T C R v) (Icc T 1) := by
    have hconst : ContinuousOn (fun _ : ℝ => C) (Icc T 1) :=
      continuousOn_const
    exact (hconst.congr heq).integrableOn_Icc
  have hint : IntegrableOn (joinWeight T C R v) (Icc a 1) := by
    refine (hleft.union hright).mono_set ?_
    intro x hx
    by_cases h : x < T
    · exact Or.inl ⟨hx.1, h⟩
    · exact Or.inr ⟨le_of_not_gt h, hx.2⟩
  have hnn : ∀ x ∈ Icc a 1, 0 ≤ joinWeight T C R v x := by
    intro x hx
    by_cases h : x < T
    · have hx' : x ∈ Ioc (0 : ℝ) T := ⟨ha.1.trans_le hx.1, h.le⟩
      rw [joinWeight, if_pos h]
      exact mul_nonneg (hp x hx').le (hv.2 x hx').1
    · rw [joinWeight, if_neg h]
      exact hc.le
  refine ⟨hint, hnn, ?_⟩
  calc
    1 < (1 - T) * C := hm
    _ = ∫ x in Icc T 1, joinWeight T C R v x := by
      rw [setIntegral_congr_fun measurableSet_Icc heq, setIntegral_const,
        Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr ht.le), smul_eq_mul]
    _ ≤ ∫ x in Icc a 1, joinWeight T C R v x := by
      refine setIntegral_mono_set hint ?_ ?_
      · exact ae_restrict_of_forall_mem measurableSet_Icc hnn
      · refine Eventually.of_forall ?_
        intro x hx
        exact ⟨ha.2.trans hx.1, hx.2⟩

end Projection
