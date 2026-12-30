-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.SuffixTests

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private lemma level_formula {a : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    {z : ℝ → ℝ} (hz : ContinuousOn z (Icc a 1))
    (hr : MapsTo z (Icc a 1) (Ico 0 1)) :
    (∫ x in Icc a 1, z x ∂μ) =
      ∫ u in Ioi (0 : ℝ), μ.real ({x | u < z x} ∩ Icc a 1) := by
  have hi : Integrable z (μ.restrict (Icc a 1)) := hz.integrableOn_Icc
  have hn : ∀ᵐ x ∂μ.restrict (Icc a 1), 0 ≤ z x := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact (hr hx).1
  rw [hi.integral_eq_integral_meas_lt hn]
  simp only [Measure.real, Measure.restrict_apply' measurableSet_Icc]

private lemma level_integrable {a : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    {z : ℝ → ℝ} (hr : MapsTo z (Icc a 1) (Ico 0 1)) :
    Integrable (fun u : ℝ => μ.real ({x | u < z x} ∩ Icc a 1))
      (volume.restrict (Ioi (0 : ℝ))) := by
  have hanti : Antitone (fun u : ℝ => μ.real ({x | u < z x} ∩ Icc a 1)) := by
    intro u v huv
    unfold Measure.real
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono
    intro x hx
    exact ⟨lt_of_le_of_lt huv hx.1, hx.2⟩
  have hb : Integrable
      ((Icc (0 : ℝ) 1).indicator (fun _ : ℝ => μ.real (Icc a 1)))
      (volume.restrict (Ioi (0 : ℝ))) := by
    apply Integrable.restrict
    rw [integrable_indicator_iff measurableSet_Icc]
    exact continuousOn_const.integrableOn_Icc
  refine hb.mono' hanti.measurable.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem
    (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] with u hu
  have hnonneg : 0 ≤ μ.real ({x | u < z x} ∩ Icc a 1) :=
    ENNReal.toReal_nonneg
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  by_cases hu1 : u ≤ 1
  · have hmem : u ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hu, hu1⟩
    rw [Set.indicator_of_mem hmem]
    unfold Measure.real
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono Set.inter_subset_right)
  · have hmem : u ∉ Icc (0 : ℝ) 1 := fun h => hu1 h.2
    have hempty : {x | u < z x} ∩ Icc a 1 = ∅ := by
      apply Set.Subset.antisymm _ (Set.empty_subset _)
      intro x hx
      exact (hu1 (le_of_lt (lt_trans hx.1 (hr hx.2).2))).elim
    rw [Set.indicator_of_notMem hmem, hempty]
    simp [Measure.real]

theorem level_dominance {a p : ℝ} {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {z : ℝ → ℝ} (hz : ContinuousOn z (Icc a 1)) (hp : 0 ≤ p)
    (hr : MapsTo z (Icc a 1) (Ico 0 1))
    (hle : ∀ u : ℝ, p * ν.real ({x | u < z x} ∩ Icc a 1) ≤ μ.real ({x | u < z x} ∩ Icc a 1)) :
    p * (∫ x in Icc a 1, z x ∂ν) ≤ ∫ x in Icc a 1, z x ∂μ := by
  rw [level_formula (μ := ν) hz hr, level_formula (μ := μ) hz hr,
    ← integral_const_mul]
  exact integral_mono ((level_integrable (μ := ν) hr).const_mul p)
    (level_integrable (μ := μ) hr) hle

end Projection
