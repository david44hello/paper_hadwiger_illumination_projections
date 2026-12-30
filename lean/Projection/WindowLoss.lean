-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.DyadicLayers

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r q N k : ℕ} {A : Forms r} {P : Module.End ℝ (Eucl r)}

private lemma window_weight_eq (q i : ℕ) :
    windowWeight q i =
      (unitScale i * (1 - (1/4 : ℝ)^(q-i) / 2))^2 := by
  unfold windowWeight netScale
  rw [Nat.cast_pow, Nat.cast_ofNat, ← inv_pow, ← pow_mul,
    Nat.mul_comm (q-i) 2, pow_mul]
  norm_num

private lemma window_factor_bounds (n : ℕ) :
    0 ≤ 1 - (1/4 : ℝ)^n / 2 ∧
      1 - (1/4 : ℝ)^n / 2 ≤ 1 := by
  have h₀ : 0 ≤ (1/4 : ℝ)^n := by positivity
  have h₁ : (1/4 : ℝ)^n ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  constructor <;> linarith

private lemma window_loss_term (q i : ℕ) :
    1 - windowWeight q i ≤ 3 * decay i + (1/4 : ℝ)^(q-i) := by
  obtain ⟨hu, hu', he⟩ := unitScale_bounds i
  have hs : unitScale i ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hu.le hu' 2
  have hd := (decay_bounds i).1
  let t : ℝ := (1/4 : ℝ)^(q-i)
  have ht : 0 ≤ t := by
    unfold t
    positivity
  rw [window_weight_eq]
  calc
    1 - (unitScale i * (1 - t / 2))^2 =
        (1 + 3 * decay i) * unitScale i ^ 2 -
          (unitScale i * (1 - t / 2))^2 := by rw [he]
    _ = (3 * decay i + t) * unitScale i ^ 2 -
          (unitScale i * t / 2)^2 := by ring
    _ ≤ (3 * decay i + t) * unitScale i ^ 2 :=
      sub_le_self _ (sq_nonneg _)
    _ ≤ 3 * decay i + t :=
      mul_le_of_le_one_right (by positivity) hs

private lemma window_decay_sum (q : ℕ) :
    (∑ i ∈ Finset.range q, decay i) + 5 * decay q = 5 := by
  induction q with
  | zero => norm_num [decay]
  | succ q ih =>
    have hs : decay q.succ = decay q * (4/5 : ℝ) := by
      unfold decay
      rw [pow_succ]
    rw [Finset.sum_range_succ, hs]
    linarith only [ih]

private lemma window_mesh_sum (q : ℕ) :
    (∑ i ∈ Finset.range q, (1/4 : ℝ)^(q-i)) ≤ 1/3 := by
  induction q with
  | zero => norm_num
  | succ q ih =>
    have hs : (∑ i ∈ Finset.range q, (1/4 : ℝ)^(q.succ-i)) =
        (∑ i ∈ Finset.range q, (1/4 : ℝ)^(q-i)) * (1/4 : ℝ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [show q.succ - i = q - i + 1 by omega, pow_succ]
    rw [Finset.sum_range_succ, hs, show q.succ - q = 1 by omega, pow_one]
    linarith only [ih]

theorem window_loss (q : ℕ) :
    (∀ i, windowWeight q i ∈ Icc 0 1) ∧
    (∑ i ∈ Finset.range q, (1-windowWeight q i)) ≤ 16 ∧
    ∀ q' ≥ q, ∀ i, windowWeight q i ≤ windowWeight q' i := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [window_weight_eq]
    obtain ⟨hu, hu', _⟩ := unitScale_bounds i
    obtain ⟨hf, hf'⟩ := window_factor_bounds (q-i)
    have h₀ := mul_nonneg hu.le hf
    have h₁ := (mul_le_of_le_one_right hu.le hf').trans hu'
    refine ⟨sq_nonneg _, ?_⟩
    simpa only [one_pow] using pow_le_pow_left₀ h₀ h₁ 2
  · calc
      (∑ i ∈ Finset.range q, (1-windowWeight q i)) ≤
          ∑ i ∈ Finset.range q, (3 * decay i + (1/4 : ℝ)^(q-i)) :=
        Finset.sum_le_sum fun i _ => window_loss_term q i
      _ ≤ 16 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        linarith only [window_decay_sum q, (decay_bounds q).1, window_mesh_sum q]
  · intro q' hq i
    rw [window_weight_eq, window_weight_eq]
    have hu := (unitScale_bounds i).1.le
    have hp : (1/4 : ℝ)^(q'-i) ≤ (1/4 : ℝ)^(q-i) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (Nat.sub_le_sub_right hq i)
    apply pow_le_pow_left₀ (mul_nonneg hu (window_factor_bounds (q-i)).1)
    apply mul_le_mul_of_nonneg_left _ hu
    linarith only [hp]

end Projection
