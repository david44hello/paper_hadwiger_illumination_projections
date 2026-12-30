-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Peak

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private lemma peak_lower {c : ℝ} (hc : 0 ≤ c) :
    1 - exp (-(2 * c)) < peak c := by
  obtain ⟨T, hT, hpeak, hmax, _⟩ := curve_maximum hc
  rw [hpeak]
  simpa [curve, budget, Real.binEntropy_zero] using
    hmax 0 ⟨le_rfl, by norm_num⟩ hT.1.ne

private lemma peak_upper {c : ℝ} (hc : 0 ≤ c) :
    exp (-(2 * (c + log 2))) < 1 - peak c := by
  obtain ⟨T, hT, hpeak, _, _⟩ := curve_maximum hc
  let C := budget c T
  have h1 : 0 < 1 - T := by linarith [hT.2]
  have hform : peak c = (1 - T) * (1 - exp (-C)) := hpeak
  have hpos : 0 < peak c := by
    have he : exp (-(2 * c)) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    linarith [peak_lower hc]
  have hC : 0 < C := by
    by_contra! hn
    have he : 1 ≤ exp (-C) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    have hm := mul_nonpos_of_nonneg_of_nonpos h1.le (sub_nonpos.mpr he)
    rw [hform] at hpos
    exact (not_lt_of_ge hm) hpos
  have hbudget : (1 - T) * C = 2 * (binEntropy T + c) := by
    dsimp [C, budget]
    rw [mul_comm, div_mul_cancel₀ _ h1.ne']
  have hent : binEntropy T ≤ log 2 := by
    apply binEntropy_le_log_two
  have hstrict :
      exp ((1 - T) * (-C)) < (1 - T) * exp (-C) + T := by
    simpa only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] using
      strictConvexOn_exp.2 (mem_univ (-C)) (mem_univ (0 : ℝ))
        (neg_neg_of_pos hC).ne h1 hT.1 (by ring)
  calc
    exp (-(2 * (c + log 2))) ≤ exp ((1 - T) * (-C)) := by
      apply Real.exp_le_exp.mpr
      rw [mul_neg, hbudget]
      linarith
    _ < 1 - peak c := by
      rw [hform]
      linarith only [hstrict]

theorem critical_properties {c : ℝ} (hc : 0 ≤ c) :
    c < critical c ∧ critical c < c + Real.log 2 ∧ peak c = base (critical c) := by
  have hlo := peak_lower hc
  have hhi := peak_upper hc
  have hpos : 0 < 1 - peak c := lt_trans (Real.exp_pos _) hhi
  have hloglo := Real.log_lt_log (Real.exp_pos _) hhi
  have hloghi := Real.log_lt_log hpos
    (show 1 - peak c < exp (-(2 * c)) by linarith)
  rw [Real.log_exp] at hloglo hloghi
  unfold critical
  refine ⟨by linarith, by linarith, ?_⟩
  unfold base
  rw [show -2 * (-log (1 - peak c) / 2) = log (1 - peak c) by ring,
    Real.exp_log hpos]
  ring

end Projection
