-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Schedule

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r q N k : ℕ} {A : Forms r} {P : Module.End ℝ (Eucl r)}

private lemma schedule_width_pow {s : ℕ} (hs : s < N)
    (hq : 0 < windowLength N s) :
    2 ^ (windowLength N s) * 2 ^ 16 ≤ N - s := by
  have he : windowLength N s + 16 = Nat.log 2 (N - s) := by
    unfold windowLength at hq ⊢
    omega
  rw [← pow_add, he]
  apply Nat.pow_log_le_self 2
  omega

private lemma schedule_width_budget {s c : ℕ} (hc : c * 4 ≤ N - s + 8) :
    c * 2^s ≤ stageBudget N s := by
  unfold stageBudget
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).2
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right _ hc

theorem schedule_width {s : ℕ} (hs : s < N) :
    s + windowLength N s ≤ N ∧ windowLength N s ≤ Nat.log 2 N ∧
    (0 < windowLength N s → 4608 * 2^s * 2^(windowLength N s) ≤ stageBudget N s) ∧
    2 * 2^s ≤ stageBudget N s := by
  have hlen : windowLength N s ≤ Nat.log 2 (N - s) := by
    unfold windowLength
    exact Nat.sub_le _ _
  have hlog : Nat.log 2 (N - s) ≤ N - s := by
    apply Nat.log_le_self
  have hmono : Nat.log 2 (N - s) ≤ Nat.log 2 N := by
    apply Nat.log_mono_right
    exact Nat.sub_le _ _
  refine ⟨by omega, hlen.trans hmono, ?_, ?_⟩
  · intro hq
    have hpow := schedule_width_pow hs hq
    rw [mul_right_comm 4608]
    apply schedule_width_budget
    calc
      4608 * 2^(windowLength N s) * 4 =
          2^(windowLength N s) * (4 * 4608) := by ring
      _ ≤ 2^(windowLength N s) * 2^16 :=
        Nat.mul_le_mul_left _ (by decide : 4 * 4608 ≤ 2^16)
      _ ≤ N - s := hpow
      _ ≤ N - s + 8 := Nat.le_add_right _ _
  · apply schedule_width_budget
    omega

end Projection
