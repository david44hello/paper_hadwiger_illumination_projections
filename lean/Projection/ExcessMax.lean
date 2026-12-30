-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.SuffixTests

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private def tailCover (x y : ℝ) : Set ℝ :=
  Icc y 1 ∪ (Icc x 1 ∩ {x})

private lemma measurableSet_tailCover (x y : ℝ) :
    MeasurableSet (tailCover x y) :=
  measurableSet_Icc.union (measurableSet_Icc.inter (measurableSet_singleton x))

private lemma tailCover_self (x : ℝ) :
    tailCover x x = Icc x 1 := by
  unfold tailCover
  exact Subset.antisymm (union_subset (Subset.refl _) inter_subset_left) subset_union_left

private lemma tailCover_eventually (x t : ℝ) :
    ∀ᶠ y in 𝓝 x, t ∈ tailCover x y ↔ t ∈ tailCover x x := by
  rcases lt_trichotomy t x with ht | ht | ht
  · filter_upwards [Ioi_mem_nhds ht] with y hy
    have hty : t < y := hy
    simp [tailCover, not_le.mpr hty, not_le.mpr ht]
  · subst t
    refine Eventually.of_forall fun y => ?_
    by_cases h : x ≤ 1 <;> simp [tailCover, h]
  · filter_upwards [Iio_mem_nhds ht] with y hy
    have hyt : y < t := hy
    simp [tailCover, hyt.le, ht.le, ht.ne']

private lemma tailCover_tendsto (ρ : Measure ℝ) [IsFiniteMeasure ρ] (x : ℝ) :
    Tendsto (fun y => ρ.real (tailCover x y)) (𝓝 x) (𝓝 (ρ.real (Icc x 1))) := by
  let F : ℝ → ℝ → ℝ := fun y => (tailCover x y).indicator (fun _ => 1)
  have hF (y : ℝ) : (∫ t, F y t ∂ρ) = ρ.real (tailCover x y) := by
    simp [F, integral_indicator (measurableSet_tailCover x y), setIntegral_const,
      smul_eq_mul]
  have hlim : Tendsto (fun y => ∫ t, F y t ∂ρ) (𝓝 x) (𝓝 (∫ t, F x t ∂ρ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
    · refine Eventually.of_forall fun y => ?_
      have hm : Measurable (F y) :=
        measurable_const.indicator (measurableSet_tailCover x y)
      exact hm.aestronglyMeasurable
    · refine Eventually.of_forall fun y => ae_of_all ρ fun t => ?_
      by_cases h : t ∈ tailCover x y <;> simp [F, Set.indicator, h]
    · exact integrable_const _
    · refine ae_of_all ρ fun t => ?_
      apply tendsto_const_nhds.congr'
      filter_upwards [tailCover_eventually x t] with y hy
      by_cases h : t ∈ tailCover x x
      · simp [F, Set.indicator, h, hy.mpr h]
      · simp [F, Set.indicator, h, mt hy.mp h]
  simpa only [hF, tailCover_self] using hlim

private lemma tailCover_real_of_noAtoms (ν : Measure ℝ) [IsFiniteMeasure ν] [hν : NullSingletonClass ν]
    (x y : ℝ) :
    ν.real (tailCover x y) = ν.real (Icc y 1) := by
  have hs : ν ({x} : Set ℝ) = 0 := measure_singleton x
  have hnull : ν (Icc x 1 ∩ {x}) = 0 :=
    measure_mono_null inter_subset_right hs
  have he : ν (tailCover x y) = ν (Icc y 1) := by
    apply le_antisymm
    · calc
        ν (tailCover x y) ≤ ν (Icc y 1) + ν (Icc x 1 ∩ {x}) :=
          measure_union_le _ _
        _ = ν (Icc y 1) := by rw [hnull, add_zero]
    · exact measure_mono (show Icc y 1 ⊆ tailCover x y from subset_union_left)
  exact congrArg ENNReal.toReal he

private lemma continuousAt_tail (ν : Measure ℝ) [IsFiniteMeasure ν] [NullSingletonClass ν]
    (x : ℝ) :
    Tendsto (fun y => ν.real (Icc y 1)) (𝓝 x) (𝓝 (ν.real (Icc x 1))) := by
  simpa only [tailCover_real_of_noAtoms] using tailCover_tendsto ν x

private lemma excess_upperSemicontinuousOn {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [NullSingletonClass ν] (p : ℝ) (s : Set ℝ) :
    UpperSemicontinuousOn (excess μ ν p) s := by
  intro x hx b hb
  have hlim : Tendsto (fun y => μ.real (tailCover x y) - p * ν.real (Icc y 1))
      (𝓝[s] x) (𝓝 (excess μ ν p x)) :=
    ((tailCover_tendsto μ x).sub ((continuousAt_tail ν x).const_mul p)).mono_left
      nhdsWithin_le_nhds
  filter_upwards [hlim.eventually_mem (Iio_mem_nhds hb)] with y hy
  have hle : μ.real (Icc y 1) ≤ μ.real (tailCover x y) :=
    ENNReal.toReal_mono (measure_ne_top μ _)
      (measure_mono (show Icc y 1 ⊆ tailCover x y from subset_union_left))
  have hy' : μ.real (tailCover x y) - p * ν.real (Icc y 1) < b := hy
  exact lt_of_le_of_lt (sub_le_sub hle le_rfl) hy'

theorem excess_max {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [NullSingletonClass ν]
    (q T p : ℝ) :
    ∃ a ∈ CutSet q T, IsMaxOn (excess μ ν p) (CutSet q T) a := by
  have hc : IsCompact (CutSet q T) := isCompact_Icc.insert 0
  have hn : (CutSet q T).Nonempty := ⟨0, by simp [CutSet]⟩
  have hu : UpperSemicontinuousOn (excess μ ν p) (CutSet q T) :=
    excess_upperSemicontinuousOn p (CutSet q T)
  apply UpperSemicontinuousOn.exists_isMaxOn <;> assumption

end Projection
