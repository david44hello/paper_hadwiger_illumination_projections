-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.WaterFill
public import Projection.Backward

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

theorem optimal_test {W : ℝ → ℝ} {s x : ℝ} (hw : 0 < W x) (hs : 0 < s) :
    optTest W s x ∈ Ico 0 1 ∧
    W x * optTest W s x = max (W x-s) 0 ∧
    f (optTest W s x) = max (log (W x/s)) 0 := by
  have hmem : optTest W s x ∈ Ico 0 1 := by
    unfold optTest
    exact ⟨le_max_right _ _,
      max_lt_iff.mpr ⟨sub_lt_self _ (div_pos hs hw), zero_lt_one⟩⟩
  refine ⟨hmem, ?_⟩
  by_cases h : s ≤ W x
  · have hopt : optTest W s x = 1 - s / W x := by
      unfold optTest
      exact max_eq_left (sub_nonneg.mpr ((div_le_one hw).mpr h))
    have hlog : 0 ≤ log (W x / s) :=
      Real.log_nonneg ((one_le_div hs).mpr h)
    rw [hopt, max_eq_left (sub_nonneg.mpr h), max_eq_left hlog]
    constructor
    · rw [mul_sub, mul_one, mul_comm (W x) (s / W x),
        div_mul_cancel₀ _ hw.ne']
    · rw [f, sub_sub_cancel, Real.log_div hs.ne' hw.ne',
        Real.log_div hw.ne' hs.ne', neg_sub]
  · have h' : W x ≤ s := (lt_of_not_ge h).le
    have hopt : optTest W s x = 0 := by
      unfold optTest
      exact max_eq_right (sub_nonpos.mpr ((one_le_div hw).mpr h'))
    have hlog : log (W x / s) ≤ 0 :=
      Real.log_nonpos (div_pos hw hs).le ((div_le_one hs).mpr h')
    rw [hopt, max_eq_right (sub_nonpos.mpr h'), max_eq_right hlog]
    simp [f]

theorem clipped_test_continuous {W : ℝ → ℝ} {t s : ℝ}
    (hc : ContinuousOn W (Icc t 1)) (hw : ∀ x ∈ Icc t 1, 0 < W x) :
    ContinuousOn (optTest W s) (Icc t 1) := by
  have hdiv : ContinuousOn (fun x => s / W x) (Icc t 1) :=
    continuousOn_const.div hc (fun x hx => (hw x hx).ne')
  have hsub : ContinuousOn (fun x => 1 - s / W x) (Icc t 1) :=
    continuousOn_const.sub hdiv
  have habs : ContinuousOn (fun x => |1 - s / W x|) (Icc t 1) := by
    simpa only [Real.norm_eq_abs] using hsub.norm
  have htwo : ContinuousOn (fun _ : ℝ => (2 : ℝ)) (Icc t 1) :=
    continuousOn_const
  have hcont :
      ContinuousOn (fun x => ((1 - s / W x) + |1 - s / W x|) / 2)
        (Icc t 1) :=
    (hsub.add habs).div htwo (by intro x hx; norm_num)
  apply hcont.congr
  intro x hx
  change max (1 - s / W x) 0 =
    ((1 - s / W x) + |1 - s / W x|) / 2
  by_cases h : 0 ≤ 1 - s / W x
  · rw [max_eq_left h, abs_of_nonneg h]
    ring
  · have h' : 1 - s / W x ≤ 0 := (lt_of_not_ge h).le
    rw [max_eq_right h', abs_of_nonpos h']
    ring

end Projection
