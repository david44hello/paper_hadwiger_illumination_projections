-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Schedule

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r q N k : ℕ} {A : Forms r} {P : Module.End ℝ (Eucl r)}

private lemma overhead_mul {a b i j : ℕ}
    (ha : a ≤ 2^i) (hb : b ≤ 2^j) :
    a * b ≤ 2^(i+j) := by
  rw [pow_add]
  exact Nat.mul_le_mul ha hb

private lemma overhead_pow {a i : ℕ}
    (ha : a ≤ 2^i) (e : ℕ) :
    a^e ≤ 2^(i*e) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left ha e

private lemma overhead_add {a b i j : ℕ}
    (ha : a ≤ 2^i) (hb : b ≤ 2^j) :
    a + b ≤ 2^(i+j+1) := by
  have hi : (2 : ℕ)^i ≤ 2^(i+j) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hj : (2 : ℕ)^j ≤ 2^(i+j) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ, mul_two]
  exact Nat.add_le_add (ha.trans hi) (hb.trans hj)

private lemma overhead_bound {N Q : ℕ} (hN : N < 2^(Q+1)) :
    4 * N^6 * (256 + N * ((2*N^3+1)^Q + 768) * N^6) ≤
      2^(100*(Q+1)^2) := by
  have h₁ : (1 : ℕ) ≤ 2^0 := by decide
  have h₂ : (2 : ℕ) ≤ 2^1 := by decide
  have h₄ : (4 : ℕ) ≤ 2^2 := by decide
  have h₂₅₆ : (256 : ℕ) ≤ 2^8 := by decide
  have h₇₆₈ : (768 : ℕ) ≤ 2^10 := by decide
  have hcube := overhead_pow hN.le 3
  have hsix := overhead_pow hN.le 6
  have hbase := overhead_add (overhead_mul h₂ hcube) h₁
  have hstage := overhead_add (overhead_pow hbase Q) h₇₆₈
  have hinner := overhead_add h₂₅₆
    (overhead_mul (overhead_mul hN.le hstage) hsix)
  have htotal := overhead_mul (overhead_mul h₄ hsix) hinner
  refine htotal.trans ?_
  apply Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
  nlinarith only [Nat.zero_le Q, Nat.zero_le (Q^2)]

private lemma overhead_growth (Q : ℕ) (hQ : 30 ≤ Q) :
    200*(Q+1)^2 ≤ 2^Q := by
  induction Q, hQ using Nat.le_induction with
  | base => norm_num
  | succ q hq ih =>
    calc
      200*(q+1+1)^2 ≤ 200*(q+1)^2 * 2 := by
        nlinarith only [Nat.pow_le_pow_left hq 2]
      _ ≤ 2^q * 2 := Nat.mul_le_mul_right 2 ih
      _ = 2^(q+1) := (pow_succ (2 : ℕ) q).symm

theorem overhead_small :
    ∀ᶠ N : ℕ in atTop, 4 * N^6 * (256 + N * stageOverhead N * N^6) ≤ 2^(N/2) := by
  filter_upwards [eventually_ge_atTop ((2 : ℕ)^30)] with N hN
  let Q := Nat.log 2 N
  have hupper : N < 2^(Q+1) := by
    dsimp [Q]
    apply Nat.lt_pow_succ_log_self
    decide
  have hlower : 2^Q ≤ N := by
    dsimp [Q]
    apply Nat.pow_log_le_self
    omega
  have hQ : 30 ≤ Q := by
    by_contra h
    have hsmall : (2 : ℕ)^(Q+1) ≤ 2^30 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact (not_lt_of_ge hN) (hupper.trans_le hsmall)
  have hgrowth : 200*(Q+1)^2 ≤ N :=
    (overhead_growth Q hQ).trans hlower
  have hhalf : 100*(Q+1)^2 ≤ N/2 := by omega
  unfold stageOverhead
  exact (overhead_bound hupper).trans
    (Nat.pow_le_pow_right (by decide) hhalf)

end Projection
