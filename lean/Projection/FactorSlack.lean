-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Schedule
public import Projection.StageOrder
public import Projection.CutBinomial

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r q N k : ℕ} {A : Forms r} {P : Module.End ℝ (Eucl r)}

private lemma factor_slack_sqrt {x : ℝ} (hx : 0 < x) :
    √(2 * (x^2)⁻¹ + 4 / x^2) * x ≤ 3 := by
  have ht : 0 ≤ 2 * (x^2)⁻¹ + 4 / x^2 := by positivity
  have heq : (2 * (x^2)⁻¹ + 4 / x^2) * x^2 = 6 := by
    rw [add_mul, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hx.ne'),
      div_mul_cancel₀ _ (pow_ne_zero 2 hx.ne')]
    norm_num
  calc
    √(2 * (x^2)⁻¹ + 4 / x^2) * x =
        √((2 * (x^2)⁻¹ + 4 / x^2) * x^2) := by
      rw [Real.sqrt_mul ht, Real.sqrt_sq hx.le]
    _ ≤ √((3 : ℝ)^2) := by
      apply Real.sqrt_le_sqrt
      rw [heq]
      norm_num
    _ = 3 := Real.sqrt_sq (by norm_num)

private lemma factor_slack_sq {x y : ℝ} (hx : 0 < x)
    (hy : 0 ≤ y) (hyx : y ≤ x) :
    y^2 - 1 ≤ (1 - (x⁻¹)^2 / 2)^2 * y^2 := by
  have hloss : 1 - (1 - (x⁻¹)^2 / 2)^2 ≤ (x⁻¹)^2 := by
    calc
      1 - (1 - (x⁻¹)^2 / 2)^2 =
          (x⁻¹)^2 - ((x⁻¹)^2 / 2)^2 := by ring
      _ ≤ (x⁻¹)^2 := sub_le_self _ (sq_nonneg _)
  have hbound : (1 - (1 - (x⁻¹)^2 / 2)^2) * y^2 ≤ 1 := by
    calc
      _ ≤ (x⁻¹)^2 * y^2 :=
        mul_le_mul_of_nonneg_right hloss (sq_nonneg _)
      _ ≤ (x⁻¹)^2 * x^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hyx 2) (sq_nonneg _)
      _ = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hx.ne', one_pow]
  rw [sub_mul, one_mul] at hbound
  linarith only [hbound]

theorem factor_slack (hN : 1 ≤ N) :
    let ξ := √(2 * ((↑(N^6 : ℕ):ℝ)⁻¹) + 4 / (↑(N^6 : ℕ):ℝ))
    let Q : ℝ := Nat.log 2 N
    ξ * (N:ℝ)^3 ≤ 3 ∧ Q^2 - 1 ≤ windowFactor (N^3) * Q^2 := by
  dsimp only
  have hn : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hp : 0 < (N : ℝ)^3 :=
    pow_pos (lt_of_lt_of_le zero_lt_one hn) _
  constructor
  · have hcast : (↑(N^6 : ℕ) : ℝ) = ((N : ℝ)^3)^2 := by
      rw [Nat.cast_pow, ← pow_mul]
    rw [hcast]
    exact factor_slack_sqrt hp
  · unfold windowFactor
    rw [Nat.cast_pow]
    apply factor_slack_sq hp (by positivity)
    have hlog : Nat.log 2 N ≤ N := by
      apply Nat.log_le_self
    calc
      (Nat.log 2 N : ℝ) ≤ (N : ℝ) := by exact_mod_cast hlog
      _ = (N : ℝ)^1 := (pow_one _).symm
      _ ≤ (N : ℝ)^3 := pow_le_pow_right₀ hn (by decide : (1 : ℕ) ≤ 3)

end Projection
