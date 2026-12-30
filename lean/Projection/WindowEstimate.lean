-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Backward

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private lemma window_integral_eq {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ x in Icc a b, f x) = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]

theorem clipped_budget {W : ℝ → ℝ} {q r s R : ℝ} (hq : q ∈ Ioo 0 1) (hs : 0 < s)
    (hr : s ≤ r) (hR : 1 < R) (hW : W q = R*s)
    (hc : ContinuousOn W (Icc q 1)) (hp : ∀ x ∈ Icc q 1, 0 < W x) :
    tailLog (truncate W q) 0 r ≤ tailLog W q s + q * Real.log R := by
  have hr' : 0 < r := hs.trans_le hr
  have hR' : 0 < R := zero_lt_one.trans hR
  have hpq : 0 < W q := hp q ⟨le_rfl, hq.2.le⟩
  let F : ℝ → ℝ := fun x => max (Real.log (truncate W q x / r)) 0
  let G : ℝ → ℝ → ℝ := fun u x => max (Real.log (W x / u)) 0
  have hG (u : ℝ) (hu : 0 < u) : ContinuousOn (G u) (uIcc q 1) := by
    rw [uIcc_of_le hq.2.le]
    have hd : ContinuousOn (fun x => W x / u) (Icc q 1) :=
      hc.div continuousOn_const (fun _ _ => hu.ne')
    have hl : ContinuousOn (fun x => Real.log (W x / u)) (Icc q 1) :=
      hd.log (fun x hx => (div_pos (hp x hx) hu).ne')
    have haux : ContinuousOn
        (fun x => (Real.log (W x / u) + ‖Real.log (W x / u)‖) / 2)
        (Icc q 1) :=
      (hl.add hl.norm).div continuousOn_const (fun _ _ => by norm_num)
    apply haux.congr
    intro x _
    change max (Real.log (W x / u)) 0 =
      (Real.log (W x / u) + ‖Real.log (W x / u)‖) / 2
    rw [Real.norm_eq_abs]
    rcases le_total 0 (Real.log (W x / u)) with h | h
    · rw [max_eq_left h, abs_of_nonneg h]
      ring
    · rw [max_eq_right h, abs_of_nonpos h]
      ring
  have hleft : EqOn F (fun _ => G r q) (uIcc 0 q) := by
    rw [uIcc_of_le hq.1.le]
    intro x hx
    simp only [F, G, truncate, max_eq_right hx.2]
  have hright : EqOn F (G r) (uIcc q 1) := by
    rw [uIcc_of_le hq.2.le]
    intro x hx
    simp only [F, G, truncate, max_eq_left hx.1]
  have hi₁ : IntervalIntegrable F volume 0 q := by
    have hconst : ContinuousOn (fun _ : ℝ => G r q) (uIcc 0 q) :=
      continuousOn_const
    exact (hconst.congr hleft).intervalIntegrable
  have hi₂ : IntervalIntegrable F volume q 1 :=
    ((hG r hr').congr hright).intervalIntegrable
  have hbound : G r q ≤ Real.log R := by
    refine max_le (Real.log_le_log (div_pos hpq hr') ?_) (Real.log_nonneg hR.le)
    rw [div_le_iff₀ hr', hW]
    exact mul_le_mul_of_nonneg_left hr hR'.le
  have hprefix : (∫ x in (0 : ℝ)..q, F x) ≤ q * Real.log R := by
    rw [intervalIntegral.integral_congr hleft, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hbound hq.1.le
  have hsuffix : (∫ x in q..(1 : ℝ), F x) ≤ ∫ x in q..(1 : ℝ), G s x := by
    rw [intervalIntegral.integral_congr hright]
    apply intervalIntegral.integral_mono_on hq.2.le
      (hG r hr').intervalIntegrable (hG s hs).intervalIntegrable
    intro x hx
    exact max_le_max
      (Real.log_le_log (div_pos (hp x hx) hr')
        (div_le_div_of_nonneg_left (hp x hx).le hs hr)) le_rfl
  change (∫ x in Icc (0 : ℝ) 1, F x) ≤
    (∫ x in Icc q 1, G s x) + q * Real.log R
  rw [window_integral_eq zero_le_one F, window_integral_eq hq.2.le (G s),
    ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,
    add_comm _ (q * Real.log R)]
  exact add_le_add hprefix hsuffix

end Projection
