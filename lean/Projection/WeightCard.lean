-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.DyadicLayers

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r q N k : ℕ} {A : Forms r} {P : Module.End ℝ (Eucl r)}

private lemma weight_base (q i : ℕ) :
    2 * netScale q i + 1 ≤ 2 ^ (q - i + 2) := by
  unfold netScale
  have hp : 0 < (2 : ℕ) ^ (q - i) := by positivity
  rw [pow_add, show (2 : ℕ) ^ 2 = 4 by rfl]
  omega

private lemma weight_sum (q : ℕ) :
    (∑ i : Fin q, (2 : ℕ) ^ i.val * (q - i.val + 2)) + q + 4 =
      4 * 2 ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have htail :
        (∑ i : Fin q, (2 : ℕ) ^ i.succ.val * (q.succ - i.succ.val + 2)) =
          2 * (∑ i : Fin q, (2 : ℕ) ^ i.val * (q - i.val + 2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Fin.val_succ, show q.succ - (i.val + 1) = q - i.val by omega,
        pow_succ]
      ring
    rw [Fin.sum_univ_succ, htail, Fin.val_zero, Nat.sub_zero, pow_zero,
      one_mul, pow_succ]
    omega

private lemma weight_factor (q s i d : ℕ) (hd : d ≤ 768 * 2^(s+i)) :
    (2 * netScale q i + 1)^d ≤
      2 ^ (768 * 2^s * (2^i * (q - i + 2))) := by
  calc
    (2 * netScale q i + 1)^d ≤ (2 ^ (q - i + 2))^d :=
      Nat.pow_le_pow_left (weight_base q i) d
    _ ≤ (2 ^ (q - i + 2))^(768 * 2^(s+i)) :=
      Nat.pow_le_pow_right (by positivity) hd
    _ = 2 ^ (768 * 2^s * (2^i * (q - i + 2))) := by
      rw [← pow_mul, pow_add (2 : ℕ) s i]
      congr 1
      ring

private lemma weight_product (q s : ℕ) (D : Fin q → ℕ)
    (hd : ∀ i, D i ≤ 768 * 2^(s+i.val)) (t : Finset (Fin q)) :
    (∏ i ∈ t, (2 * netScale q i.val + 1)^(D i)) ≤
      2 ^ (768 * 2^s * (∑ i ∈ t, 2^i.val * (q - i.val + 2))) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      mul_add (768 * 2^s), pow_add]
    exact Nat.mul_le_mul (weight_factor q s i.val (D i) (hd i)) ih

theorem weight_card (q s : ℕ) (D : Fin q → ℕ)
    (hd : ∀ i, D i ≤ 768 * 2^(s+i.val)) :
    (∏ i, (2 * netScale q i.val + 1)^(D i)) ≤
      2^(4608 * 2^s * 2^q) := by
  have hs : (∑ i : Fin q, (2 : ℕ) ^ i.val * (q - i.val + 2)) ≤
      6 * 2^q := by
    have h := weight_sum q
    omega
  refine (weight_product q s D hd Finset.univ).trans ?_
  refine Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ?_
  calc
    _ ≤ 768 * 2^s * (6 * 2^q) := Nat.mul_le_mul_left _ hs
    _ = 4608 * 2^s * 2^q := by ring

end Projection
