-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Schedule

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r q N k : ℕ} {A : Forms r} {P : Module.End ℝ (Eucl r)}

private lemma fee_term_bound (Q d : ℝ) (h : 1 ≤ Q - d - 34) :
    (Q - d - 34)⁻¹ * Q^2 ≤ Q + 2400 + 3 * d^2 := by
  have hpos : 0 < Q - d - 34 := by linarith
  have hquad : Q + (d + 34) + (d + 34)^2 ≤ Q + 2400 + 3 * d^2 := by
    linarith only [sq_nonneg (4 * d - 69)]
  rw [mul_comm _ (Q^2), ← div_eq_mul_inv, div_le_iff₀ hpos]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hquad hpos.le)
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (d + 34))]

theorem fee_term {s : ℕ} (hs : s < N) :
    windowCharge N s * (Nat.log 2 N : ℝ)^2 ≤ (Nat.log 2 N : ℝ) + 2400 +
      3 * (↑(Nat.log 2 N - Nat.log 2 (N-s) : ℕ):ℝ)^2 := by
  unfold windowCharge
  split
  · rename_i hw
    have hlog : Nat.log 2 (N-s) ≤ Nat.log 2 N := by
      apply Nat.log_mono_right
      omega
    have hlen : 16 ≤ Nat.log 2 (N-s) := by
      unfold windowLength at hw
      omega
    have hw' : (19 : ℝ) ≤ (windowLength N s : ℝ) := by
      exact_mod_cast hw
    have hden : (1 : ℝ) ≤ (windowLength N s : ℝ) - 18 := by
      linarith only [hw']
    have heq : (windowLength N s : ℝ) - 18 =
        (Nat.log 2 N : ℝ) -
          (↑(Nat.log 2 N - Nat.log 2 (N-s) : ℕ) : ℝ) - 34 := by
      unfold windowLength
      rw [Nat.cast_sub hlen, Nat.cast_sub hlog]
      push_cast
      ring
    rw [heq] at hden ⊢
    exact fee_term_bound _ _ hden
  · rw [zero_mul]
    positivity

end Projection
