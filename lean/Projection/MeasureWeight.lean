-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.SuffixTests

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

theorem weight_finite {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1)) :
    IsFiniteMeasure (weightMeasure w) ∧ NullSingletonClass (weightMeasure w) := by
  constructor
  · obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hw).bddAbove
    constructor
    unfold weightMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc
      (∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (w x))
          ≤ ∫⁻ _x in Icc (0 : ℝ) 1, ENNReal.ofReal M := by
            apply lintegral_mono_ae
            filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
            exact ENNReal.ofReal_le_ofReal (hM ⟨x, hx, rfl⟩)
      _ < ⊤ := by
        rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top isCompact_Icc.measure_lt_top
  · have hac : weightMeasure w ≪ volume.restrict (Icc (0 : ℝ) 1) := by
      unfold weightMeasure
      apply withDensity_absolutelyContinuous
    exact ⟨fun x => hac (measure_singleton x)⟩

theorem weight_pair {w z : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hw : ContinuousOn w (Icc 0 1)) (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < w x) :
    (∫ x in Icc a 1, z x ∂weightMeasure w) = ∫ x in Icc a 1, w x * z x := by
  have hs : Icc a (1 : ℝ) ⊆ Icc 0 1 :=
    Icc_subset_Icc ha le_rfl
  have hm : AEMeasurable (fun x => ENNReal.ofReal (w x))
      (volume.restrict (Icc a 1)) :=
    ((hw.mono hs).aemeasurable measurableSet_Icc).ennreal_ofReal
  unfold weightMeasure
  simp only [restrict_withDensity, Measure.restrict_restrict, measurableSet_Icc,
    inter_eq_left.mpr hs, inter_eq_right.mpr hs]
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm]
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    simp only [ENNReal.toReal_ofReal (hp x (hs hx)).le, smul_eq_mul]
  · filter_upwards with x
    simp

end Projection
