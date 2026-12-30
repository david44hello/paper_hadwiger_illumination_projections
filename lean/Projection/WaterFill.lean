-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Rate

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private lemma log_bound_eq {x : ℝ} (hx : 0 < x)
    (h : Real.log x = x - 1) : x = 1 := by
  have hp := Real.sqrt_pos.2 hx
  have hlog := Real.log_le_sub_one_of_pos hp
  have hs := Real.sq_sqrt hx.le
  rw [← hs, pow_two, Real.log_mul hp.ne' hp.ne'] at h
  have heq : Real.sqrt x = 1 := by
    by_contra hne
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  rw [heq, one_pow] at hs
  exact hs.symm

theorem clipping {w s z : ℝ} (hw : 0 < w) (hs : 0 < s) (hz : z ∈ Ico (0 : ℝ) 1) :
    w*z - s*f z ≤ max (w-s) 0 - s * max (Real.log (w/s)) 0 ∧
    (w*z - s*f z = max (w-s) 0 - s * max (Real.log (w/s)) 0 ↔ z = max (1-s/w) 0) := by
  have hz0 : 0 ≤ z := hz.1
  have hz1 : 0 < 1 - z := sub_pos.mpr hz.2
  unfold f
  rcases le_or_gt s w with hsw | hws
  · have hq : 1 ≤ w / s := (one_le_div hs).2 hsw
    rw [max_eq_left (sub_nonneg.mpr hsw),
      max_eq_left (Real.log_nonneg hq),
      max_eq_left (sub_nonneg.mpr ((div_le_one hw).2 hsw))]
    have hpos : 0 < w * (1 - z) / s :=
      div_pos (mul_pos hw hz1) hs
    have hlog : Real.log (w * (1 - z) / s) =
        Real.log (w / s) + Real.log (1 - z) := by
      rw [Real.log_div (mul_pos hw hz1).ne' hs.ne',
        Real.log_mul hw.ne' hz1.ne', Real.log_div hw.ne' hs.ne']
      ring
    have hscale : s * (w * (1 - z) / s) = w * (1 - z) := by
      rw [mul_comm s, div_mul_cancel₀ _ hs.ne']
    have hgap :
        w - s - s * Real.log (w / s) - (w * z - s * (-Real.log (1 - z))) =
          s * (w * (1 - z) / s - 1 - Real.log (w * (1 - z) / s)) := by
      rw [hlog, mul_sub s, mul_sub s, hscale]
      ring
    have hopt : w * (1 - z) / s = 1 ↔ z = 1 - s / w := by
      rw [div_eq_iff hs.ne', one_mul, mul_comm w, ← eq_div_iff hw.ne']
      constructor <;> intro h <;> linarith only [h]
    constructor
    · apply sub_nonneg.mp
      rw [hgap]
      exact mul_nonneg hs.le (sub_nonneg.mpr (Real.log_le_sub_one_of_pos hpos))
    · constructor
      · intro he
        rw [he, sub_self] at hgap
        have he' := (mul_eq_zero.mp hgap.symm).resolve_left hs.ne'
        exact hopt.mp (log_bound_eq hpos (sub_eq_zero.mp he').symm)
      · intro he
        rw [hopt.mpr he, Real.log_one, sub_self, sub_zero, mul_zero] at hgap
        exact (sub_eq_zero.mp hgap).symm
  · have hlog : Real.log (w / s) ≤ 0 :=
      Real.log_nonpos (div_pos hw hs).le ((div_le_one hs).2 hws.le)
    rw [max_eq_right (sub_nonpos.mpr hws.le),
      max_eq_right hlog,
      max_eq_right (sub_nonpos.mpr ((one_le_div hw).2 hws.le)),
      mul_zero, sub_zero]
    have hbound : Real.log (1 - z) ≤ -z := by
      linarith only [Real.log_le_sub_one_of_pos hz1]
    have hmul := mul_le_mul_of_nonneg_left hbound hs.le
    constructor
    · linarith only [hmul, mul_le_mul_of_nonneg_right hws.le hz0]
    · constructor
      · intro he
        by_contra hne
        have hzpos : 0 < z := lt_of_le_of_ne hz0 (Ne.symm hne)
        linarith only [he, hmul, mul_lt_mul_of_pos_right hws hzpos]
      · intro he
        rw [he]
        simp

end Projection
