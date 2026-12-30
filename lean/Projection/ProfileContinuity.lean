-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Envelope

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

theorem entropy_continuous {W s : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1)
    (hw : profileDomain W a) (hs : ContinuousOn s (Icc a b))
    (hp : ∀ x ∈ Icc a b, 0 < s x) :
    ContinuousOn (entropyCost W s) (Icc a b) := by
  have hlogW : ContinuousOn (fun x => log (W x)) (Icc a 1) :=
    hw.1.log (fun x hx => (hw.2 x hx).ne')
  have hlogs : ContinuousOn (fun t => log (s t)) (Icc a b) :=
    hs.log (fun t ht => (hp t ht).ne')
  have hmax : Continuous (fun y : ℝ => max y 0) := by
    have heq : (fun y : ℝ => max y 0) = (fun y : ℝ => (y + ‖y‖) / 2) := by
      funext y
      rw [Real.norm_eq_abs]
      rcases le_total 0 y with hy | hy
      · rw [max_eq_left hy, abs_of_nonneg hy]
        ring
      · rw [max_eq_right hy, abs_of_nonpos hy]
        ring
    rw [heq]
    exact (continuous_id.add continuous_id.norm).div_const 2
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hlogs
  let F : ℝ → ℝ → ℝ := fun t x => max (log (W x) - log (s t)) 0
  let G : ℝ → ℝ → ℝ := fun t => (Icc t 1).indicator (F t)
  have hF (t : ℝ) : ContinuousOn (F t) (Icc a 1) := by
    have hdiff : ContinuousOn (fun x => log (W x) - log (s t)) (Icc a 1) :=
      hlogW.sub continuousOn_const
    exact hmax.comp_continuousOn hdiff
  suffices h : ContinuousOn (fun t => ∫ x in Icc a 1, G t x) (Icc a b) by
    apply h.congr
    intro t ht
    have hsub : Icc t (1 : ℝ) ⊆ Icc a 1 :=
      fun x hx => ⟨ht.1.trans hx.1, hx.2⟩
    change (∫ x in Icc t 1, max (log (W x / s t)) 0) =
      ∫ x in Icc a 1, (Icc t 1).indicator (F t) x
    rw [integral_indicator measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr hsub]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    simp only [F, Real.log_div (hw.2 x (hsub hx)).ne' (hp t ht).ne']
  intro t ht
  change Tendsto (fun u => ∫ x in Icc a 1, G u x) (𝓝[Icc a b] t)
    (𝓝 (∫ x in Icc a 1, G t x))
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => ‖log (W x)‖ + C) ?_ ?_ ?_ ?_
  · refine Filter.Eventually.of_forall fun u => ?_
    have hi : IntegrableOn (F u) (Icc a 1) volume :=
      (hF u).integrableOn_Icc
    exact hi.aestronglyMeasurable.indicator measurableSet_Icc
  · filter_upwards [self_mem_nhdsWithin] with u hu
    refine Filter.Eventually.of_forall fun x => ?_
    have hbound : |log (W x) - log (s u)| ≤ ‖log (W x)‖ + C := by
      rw [← Real.norm_eq_abs]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (hC u hu))
    have hzero : 0 ≤ ‖log (W x)‖ + C :=
      (abs_nonneg _).trans hbound
    change ‖(Icc u 1).indicator (F u) x‖ ≤ ‖log (W x)‖ + C
    by_cases hx : x ∈ Icc u 1
    · rw [Set.indicator_of_mem hx, Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ F u x from le_max_right _ _)]
      exact max_le ((le_abs_self _).trans hbound) hzero
    · rw [Set.indicator_of_notMem hx, norm_zero]
      exact hzero
  · have hcont : ContinuousOn (fun x => ‖log (W x)‖ + C) (Icc a 1) :=
      hlogW.norm.add continuousOn_const
    exact hcont.integrableOn_Icc
  · rw [ae_restrict_iff' measurableSet_Icc]
    have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ t := by
      simp [ae_iff]
    filter_upwards [hne] with x hxt
    intro hx
    rcases lt_or_gt_of_ne hxt with hlt | hgt
    · have hz (u : ℝ) (hu : x < u) : G u x = 0 := by
        exact Set.indicator_of_notMem
          (show x ∉ Icc u 1 from fun h => hu.not_ge h.1) (F u)
      have he : Ioi x ∈ 𝓝[Icc a b] t :=
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hlt)
      rw [hz t hlt]
      apply tendsto_const_nhds.congr'
      filter_upwards [he] with u hu
      exact (hz u hu).symm
    · have he : Iio x ∈ 𝓝[Icc a b] t :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hgt)
      have hst : Tendsto (fun u => log (s u)) (𝓝[Icc a b] t)
          (𝓝 (log (s t))) :=
        hlogs t ht
      have hwx : Tendsto (fun _ : ℝ => log (W x)) (𝓝[Icc a b] t)
          (𝓝 (log (W x))) :=
        tendsto_const_nhds
      have hlim : Tendsto (fun u => F u x) (𝓝[Icc a b] t) (𝓝 (F t x)) :=
        (hmax.tendsto (log (W x) - log (s t))).comp (hwx.sub hst)
      have hmem (u : ℝ) (hu : u < x) : G u x = F u x :=
        Set.indicator_of_mem (show x ∈ Icc u 1 from ⟨hu.le, hx.2⟩) (F u)
      rw [hmem t hgt]
      apply hlim.congr'
      filter_upwards [he] with u hu
      exact (hmem u hu).symm

end Projection
