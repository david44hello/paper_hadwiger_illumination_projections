-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Schedule

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r q N k : ℕ} {A : Forms r} {P : Module.End ℝ (Eucl r)}

private lemma stage_numerator_step (N s : ℕ) :
    (N-s+8)*2^s ≤ (N-(s+1)+8)*2^(s+1) := by
  have h : N-s+8 ≤ (N-(s+1)+8)*2 := by omega
  calc
    (N-s+8)*2^s ≤ ((N-(s+1)+8)*2)*2^s :=
      Nat.mul_le_mul_right _ h
    _ = (N-(s+1)+8)*2^(s+1) := by
      rw [pow_succ, mul_comm (2^s) 2, mul_assoc]

private lemma stage_numerator_mono {s t : ℕ} (h : s ≤ t) :
    (N-s+8)*2^s ≤ (N-t+8)*2^t := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (stage_numerator_step N _)

theorem stage_order {s t : ℕ} (h : s ≤ t) (ht : t < N) :
    stageBudget N s ≤ stageBudget N t ∧ N ≤ (N-t+8)*2^t ∧
      (N-t+8)*2^t ≤ 8*2^N := by
  refine ⟨?_, ?_, ?_⟩
  · unfold stageBudget
    exact Nat.div_le_div_right (stage_numerator_mono (N := N) h)
  · have h0 := stage_numerator_mono (N := N) (Nat.zero_le t)
    simp only [Nat.sub_zero, pow_zero, mul_one] at h0
    exact le_trans (Nat.le_add_right N 8) h0
  · simpa only [Nat.sub_self, zero_add] using
      stage_numerator_mono (N := N) ht.le

end Projection
