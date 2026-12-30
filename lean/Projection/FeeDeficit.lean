-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Schedule

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r q N k : ℕ} {A : Forms r} {P : Module.End ℝ (Eucl r)}

private lemma fee_deficit_count (N q : ℕ) :
    (∑ s ∈ Finset.range N,
      if Nat.log 2 (N-s) < q+1 then 1 else 0) ≤ 2^(q+1) := by
  calc
    _ = ((Finset.range N).filter fun s =>
          Nat.log 2 (N-s) < q+1).card := by
      rw [← Finset.sum_filter]
      simp
    _ ≤ (Finset.range (2^(q+1))).card := by
      refine Finset.card_le_card_of_injOn (fun s => N-s) ?_ ?_
      · intro s hs
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hs
        apply Finset.mem_range.mpr
        exact lt_of_lt_of_le
          (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (N-s))
          (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hs.2))
      · intro s hs t ht h
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hs ht
        change N-s = N-t at h
        omega
    _ = 2^(q+1) := Finset.card_range _

private lemma fee_deficit_step (q n : ℕ) :
    q+1-n = (q-n) + (if n < q+1 then 1 else 0) := by
  split <;> omega

private lemma fee_deficit_linear (N q : ℕ) :
    (∑ s ∈ Finset.range N, (q - Nat.log 2 (N-s))) ≤ 2 * 2^q := by
  induction q with
  | zero => simp
  | succ q ih =>
    simp only [Nat.succ_eq_add_one, fee_deficit_step, Finset.sum_add_distrib]
    have hc := fee_deficit_count N q
    rw [pow_succ] at hc ⊢
    omega

private lemma fee_deficit_sq_step (q n : ℕ) :
    (q+1-n)^2 = (q-n)^2 + 2 * (q-n) +
      (if n < q+1 then 1 else 0) := by
  rw [fee_deficit_step]
  by_cases h : n < q+1
  · rw [if_pos h]
    ring
  · have hz : q-n = 0 := by omega
    rw [if_neg h, hz]
    norm_num

theorem fee_deficit (N q : ℕ) :
    (∑ s ∈ Finset.range N, (q - Nat.log 2 (N-s))^2) ≤ 6 * 2^q := by
  induction q with
  | zero => simp
  | succ q ih =>
    simp only [Nat.succ_eq_add_one, fee_deficit_sq_step,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    have hd := fee_deficit_linear N q
    have hc := fee_deficit_count N q
    rw [pow_succ] at hc ⊢
    omega

end Projection
