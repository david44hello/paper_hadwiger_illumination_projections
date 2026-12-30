-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Jensen

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private theorem integral_eq_tail_of_zero {t : ℝ} {g : ℝ → ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hg : ContinuousOn g (Icc 0 1))
    (hzero : ∀ x ∈ Icc 0 t, g x = 0) :
    (∫ x in Icc (0 : ℝ) 1, g x) = ∫ x in Icc t 1, g x := by
  have h₁ : IntervalIntegrable g volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact hg.mono (Icc_subset_Icc le_rfl ht.2)
  have h₂ : IntervalIntegrable g volume t 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.2]
    exact hg.mono (Icc_subset_Icc ht.1 le_rfl)
  have hz : (∫ x in (0 : ℝ)..t, g x) = 0 := by
    calc
      (∫ x in (0 : ℝ)..t, g x) = ∫ _x in (0 : ℝ)..t, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le ht.1]
        intro x hx
        exact hzero x hx
      _ = 0 := by simp
  have hsplit := intervalIntegral.integral_add_adjacent_intervals h₁ h₂
  rw [hz, zero_add, intervalIntegral.integral_of_le ht.2,
    intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hsplit
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc]
  exact hsplit.symm

private theorem curve_le_peak_aux {c t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (1/2)) :
    curve c t ≤ peak c := by
  have hbd : BddAbove (curve c '' Icc 0 (1/2)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have hs' : 0 ≤ 1 - s := by linarith [hs.2]
    unfold curve
    calc
      (1 - s) * (1 - exp (-budget c s)) ≤ (1 - s) * 1 :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (exp_pos _).le) hs'
      _ ≤ 1 := by
        rw [mul_one]
        exact sub_le_self _ hs.1
  unfold peak
  exact le_csSup hbd ⟨t, ht, rfl⟩

theorem uniform_test_upper {c b : ℝ} (hc : 0 ≤ c) (hb : 0 < b)
    (hb' : peak c ≤ base b) :
    testValue c b (volume.restrict (Icc (0 : ℝ) 1)) ≤ base b := by
  unfold testValue
  apply csSup_le
  · refine ⟨reward (volume.restrict (Icc (0 : ℝ) 1)) (fun _ => 0),
      (fun _ => 0), ?_, rfl⟩
    refine ⟨continuousOn_const, ?_, Or.inl ?_⟩
    · intro x hx
      exact ⟨le_rfl, zero_lt_one⟩
    · simpa [cost, f] using (mul_pos (by norm_num : (0 : ℝ) < 2) hb)
  · rintro _ ⟨z, ⟨hz, hr, hcase⟩, rfl⟩
    unfold reward
    rw [Measure.restrict_restrict measurableSet_Icc, inter_self]
    rcases hcase with hcost | ⟨t, ht, hzero, hcost⟩
    · have hu := tail_upper (t := 0) (h := b)
        ⟨le_rfl, zero_lt_one⟩ hz hr hcost.le
      simpa only [base, sub_zero, div_one, one_mul, neg_mul] using hu
    · have ht1 : t < 1 := by linarith [ht.2]
      have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht1.le⟩
      have hf : ContinuousOn (fun x => f (z x)) (Icc (0 : ℝ) 1) := by
        have hsub : ContinuousOn (fun x => 1 - z x) (Icc (0 : ℝ) 1) :=
          continuousOn_const.sub hz
        unfold f
        exact (hsub.log (fun x hx => (sub_pos.mpr (hr hx).2).ne')).neg
      have hfzero : ∀ x ∈ Icc 0 t, f (z x) = 0 := by
        intro x hx
        simp [hzero x hx, f]
      unfold cost at hcost
      rw [integral_eq_tail_of_zero ht' hf hfzero] at hcost
      rw [integral_eq_tail_of_zero ht' hz hzero]
      calc
        (∫ x in Icc t 1, z x) ≤ curve c t := by
          rw [curve, budget, add_comm (binEntropy t) c]
          exact tail_upper (t := t) (h := c + binEntropy t)
            ⟨ht.1.le, ht1⟩ hz hr hcost.le
        _ ≤ peak c := curve_le_peak_aux ⟨ht.1.le, ht.2⟩
        _ ≤ base b := hb'

end Projection
