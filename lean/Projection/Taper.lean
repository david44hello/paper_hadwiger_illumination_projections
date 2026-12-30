-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Rate

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private lemma taper_integral_le {g : ℝ → ℝ} {s l r : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1)
    (hg : ContinuousOn g (Icc 0 1))
    (hl : ∀ x ∈ Icc 0 s, g x ≤ l)
    (hr : ∀ x ∈ Icc s 1, g x ≤ r) :
    (∫ x in Icc (0 : ℝ) 1, g x) ≤ s * l + (1 - s) * r := by
  have h₀ : IntervalIntegrable g volume 0 s := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hs.1]
    exact hg.mono (Icc_subset_Icc le_rfl hs.2)
  have h₁ : IntervalIntegrable g volume s 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hs.2]
    exact hg.mono (Icc_subset_Icc hs.1 le_rfl)
  have hleft : (∫ x in (0 : ℝ)..s, g x) ≤ (∫ _x in (0 : ℝ)..s, l) :=
    intervalIntegral.integral_mono_on hs.1 h₀
      (continuous_const.intervalIntegrable _ _) hl
  have hright : (∫ x in s..1, g x) ≤ (∫ _x in s..1, r) :=
    intervalIntegral.integral_mono_on hs.2 h₁
      (continuous_const.intervalIntegrable _ _) hr
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals h₀ h₁]
  simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] using
    add_le_add hleft hright

theorem near_peak_test {c b t : ℝ} (hc : 0 ≤ c)
    (ht : t ∈ Ioo (0 : ℝ) (1/2)) (hgap : base b < curve c t) :
    ∃ z, Admissible c b z ∧ base b < reward volume z := by
  have ht1 : t < 1 := by linarith only [ht.2]
  have hden : 0 < 1 - t := sub_pos.mpr ht1
  have hent : 0 < binEntropy t := by
    apply binEntropy_pos <;> first
      | exact ht.1
      | exact ht1
      | exact ⟨ht.1, ht1⟩
  have hbudget : 0 < budget c t := by
    unfold budget
    exact div_pos (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg hent hc)) hden
  have htop : 0 < 1 - exp (-budget c t) := by
    apply sub_pos.mpr
    simpa only [Real.exp_zero] using
      Real.exp_lt_exp.mpr (neg_lt_zero.mpr hbudget)
  have hbase : base b / (1 - t) < 1 - exp (-budget c t) := by
    apply (div_lt_iff₀ hden).mpr
    rw [mul_comm]
    exact hgap
  obtain ⟨w, hwlo, hwhi⟩ := exists_between
    (max_lt_iff.mpr ⟨htop, hbase⟩)
  have hw0 : 0 < w := (le_max_left _ _).trans_lt hwlo
  have hw1 : w < 1 := hwhi.trans (sub_lt_self _ (Real.exp_pos _))
  have hbw : base b < w * (1 - t) :=
    (div_lt_iff₀ hden).mp ((le_max_right _ _).trans_lt hwlo)
  have hfw : f w < budget c t := by
    have he : exp (-budget c t) < 1 - w := by
      linarith only [hwhi]
    have hlog := Real.log_lt_log (Real.exp_pos _) he
    rw [Real.log_exp] at hlog
    unfold f
    linarith only [hlog]
  have hcostw : (1 - t) * f w < 2 * (c + binEntropy t) := by
    unfold budget at hfw
    rw [mul_comm (1 - t), add_comm c (binEntropy t)]
    exact (lt_div_iff₀ hden).mp hfw
  have hsmall : 0 < min (1 - t) ((w * (1 - t) - base b) / w) :=
    lt_min hden (div_pos (sub_pos.mpr hbw) hw0)
  obtain ⟨δ, hd0, hd⟩ := exists_between hsmall
  have hdt : t + δ ≤ 1 := by
    have h := hd.trans_le (min_le_left _ _)
    linarith only [h]
  have hreward : base b < (1 - (t + δ)) * w := by
    have hdw := (lt_div_iff₀ hw0).mp (hd.trans_le (min_le_right _ _))
    calc
      base b < w * (1 - t) - δ * w := by linarith only [hdw]
      _ = (1 - (t + δ)) * w := by ring
  let z : ℝ → ℝ := fun x => w * min 1 (max 0 ((x - t) / δ))
  have hzcont : Continuous z := by
    unfold z
    fun_prop
  have hznn (x : ℝ) : 0 ≤ z x := by
    unfold z
    exact mul_nonneg hw0.le (le_min zero_le_one (le_max_left _ _))
  have hzle (x : ℝ) : z x ≤ w := by
    unfold z
    exact mul_le_of_le_one_right hw0.le (min_le_left _ _)
  have hzlt (x : ℝ) : z x < 1 := (hzle x).trans_lt hw1
  have hz0 : ∀ x ∈ Icc 0 t, z x = 0 := by
    intro x hx
    have hr : (x - t) / δ ≤ 0 := by
      apply (div_le_iff₀ hd0).mpr
      rw [zero_mul]
      exact sub_nonpos.mpr hx.2
    simp only [z, max_eq_left hr, min_eq_right zero_le_one, mul_zero]
  have hzw : ∀ x ∈ Icc (t + δ) 1, z x = w := by
    intro x hx
    have hr : 1 ≤ (x - t) / δ := by
      apply (le_div_iff₀ hd0).mpr
      linarith only [hx.1]
    have hm : 1 ≤ max 0 ((x - t) / δ) := hr.trans (le_max_right _ _)
    simp only [z, min_eq_left hm, mul_one]
  have hfcont : Continuous (fun x => f (z x)) := by
    have hsub : Continuous (fun x => 1 - z x) := continuous_const.sub hzcont
    unfold f
    exact (hsub.log (fun x => (sub_pos.mpr (hzlt x)).ne')).neg
  have hcost : cost z < 2 * (c + binEntropy t) := by
    have hl : ∀ x ∈ Icc 0 t, f (z x) ≤ 0 := by
      intro x hx
      simp [f, hz0 x hx]
    have hr : ∀ x ∈ Icc t 1, f (z x) ≤ f w := by
      intro x _
      unfold f
      exact neg_le_neg (Real.log_le_log (sub_pos.mpr hw1)
        (sub_le_sub_left (hzle x) 1))
    have h := taper_integral_le (g := fun x => f (z x)) (s := t)
      (l := 0) (r := f w) ⟨ht.1.le, ht1.le⟩ hfcont.continuousOn hl hr
    rw [mul_zero, zero_add] at h
    exact h.trans_lt hcostw
  have hrew : (1 - (t + δ)) * w ≤ reward volume z := by
    have hs : t + δ ∈ Icc (0 : ℝ) 1 :=
      ⟨add_nonneg ht.1.le hd0.le, hdt⟩
    have hl : ∀ x ∈ Icc 0 (t + δ), -z x ≤ 0 := by
      intro x _
      exact neg_nonpos.mpr (hznn x)
    have hr : ∀ x ∈ Icc (t + δ) 1, -z x ≤ -w := by
      intro x hx
      rw [hzw x hx]
    have h := taper_integral_le (g := fun x => -z x) (s := t + δ)
      (l := 0) (r := -w) hs hzcont.neg.continuousOn hl hr
    unfold reward
    simpa only [integral_neg, mul_zero, zero_add, mul_neg, neg_le_neg_iff] using h
  refine ⟨z, ⟨hzcont.continuousOn, ?_,
    Or.inr ⟨t, ⟨ht.1, ht.2.le⟩, hz0, hcost⟩⟩, hreward.trans_le hrew⟩
  intro x _
  exact ⟨hznn x, hzlt x⟩

end Projection
