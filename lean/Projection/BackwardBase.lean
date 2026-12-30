-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Rate

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

theorem entropy_point {c t s w : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1/2))
    (hp : 0 < peak c) (he : peak c = curve c t)
    (hw : w = 1/peak c) (hs : s = w - 1/(1-t)) :
    0 < s ∧ w = exp (budget c t) * s ∧
      (1-t) * max (w-s) 0 = 1 ∧
      (1-t) * max (Real.log (w/s)) 0 = 2*(binEntropy t + c) := by
  have ht1 : 0 < 1 - t := by
    linarith [ht.2]
  have hpeak : peak c = (1-t) * (1 - exp (-budget c t)) := he
  have hC : 0 < budget c t := by
    have hlt : exp (-budget c t) < exp 0 := by
      rw [Real.exp_zero]
      by_contra! h
      have hn := mul_nonpos_of_nonneg_of_nonpos ht1.le (sub_nonpos.mpr h)
      rw [← hpeak] at hn
      exact hp.not_ge hn
    have hneg := Real.exp_lt_exp.mp hlt
    linarith
  have hdiv : 1 / (1-t) = (1 - exp (-budget c t)) / peak c := by
    apply (eq_div_iff hp.ne').2
    rw [hpeak, ← mul_assoc, div_mul_cancel₀ _ ht1.ne', one_mul]
  have hs' : s = exp (-budget c t) / peak c := by
    rw [hs, hw, hdiv, ← sub_div, sub_sub_cancel]
  have hspos : 0 < s := by
    rw [hs']
    exact div_pos (Real.exp_pos _) hp
  have hws : w = exp (budget c t) * s := by
    rw [hw, hs', ← mul_div_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hratio : w / s = exp (budget c t) :=
    (div_eq_iff hspos.ne').2 hws
  have hdiff : w - s = 1 / (1-t) := by
    rw [hs, sub_sub_cancel]
  refine ⟨hspos, hws, ?_, ?_⟩
  · rw [hdiff, max_eq_left (div_pos one_pos ht1).le, one_div,
      mul_inv_cancel₀ ht1.ne']
  · rw [hratio, Real.log_exp, max_eq_left hC.le]
    unfold budget
    rw [mul_comm, div_mul_cancel₀ _ ht1.ne']

end Projection
