-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Schedule

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r q N k : ℕ} {A : Forms r} {P : Module.End ℝ (Eucl r)}

private lemma charge_length_bounds {t i : ℕ} (ht : t < N)
    (hi : i < windowLength N t) :
    windowLength N t ≤ windowLength N (t-i) ∧
      windowLength N (t-i) ≤ windowLength N t + 1 := by
  unfold windowLength at hi ⊢
  have hsmall : Nat.log 2 (N-t) ≤ N-t := by
    apply Nat.log_le_self
  have hlow : Nat.log 2 (N-t) ≤ Nat.log 2 (N-(t-i)) := by
    apply Nat.log_mono_right <;> omega
  have hpow : N-t < 2 ^ (Nat.log 2 (N-t) + 1) := by
    apply Nat.lt_pow_succ_log_self <;> decide
  have hbase : 2 ^ Nat.log 2 (N-(t-i)) ≤ N-(t-i) := by
    apply Nat.pow_log_le_self <;> omega
  have hhigh : Nat.log 2 (N-(t-i)) ≤ Nat.log 2 (N-t) + 1 := by
    by_contra! hbad
    have hp : 2 ^ (Nat.log 2 (N-t) + 1 + 1) ≤
        2 ^ Nat.log 2 (N-(t-i)) := by
      apply Nat.pow_le_pow_right <;> omega
    rw [pow_succ] at hp
    omega
  omega

private lemma charge_nonneg (N s : ℕ) : 0 ≤ windowCharge N s := by
  unfold windowCharge
  split
  next h =>
    have hx : (19 : ℝ) ≤ (windowLength N s : ℝ) := by
      exact_mod_cast h
    exact inv_nonneg.mpr (by linarith)
  next => exact le_rfl

private lemma charge_weight_le {m : ℕ} (hq : 19 ≤ q)
    (hm : q ≤ m) (hm' : m ≤ q+1) (i : ℕ) :
    windowWeight q i / ((q : ℝ) - 17) ≤
      ((m : ℝ) - 18)⁻¹ * windowWeight m i := by
  have hm19 : (19 : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (show 19 ≤ m by omega)
  have hmq : (m : ℝ) ≤ (q : ℝ) + 1 := by
    exact_mod_cast hm'
  calc
    _ ≤ windowWeight q i / ((m : ℝ) - 18) :=
      div_le_div_of_nonneg_left ((window_loss q).1 i).1
        (by linarith) (by linarith)
    _ ≤ windowWeight m i / ((m : ℝ) - 18) :=
      div_le_div_of_nonneg_right ((window_loss q).2.2 m hm i)
        (by linarith)
    _ = _ := by rw [div_eq_mul_inv, mul_comm]

private lemma charge_weight_sum (hq : 19 ≤ q) :
    1 ≤ ∑ i ∈ Finset.range q, windowWeight q i / ((q : ℝ) - 17) := by
  have hq' : (19 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast hq
  have hl := (window_loss q).2.1
  rw [Finset.sum_sub_distrib] at hl
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hl
  rw [← Finset.sum_div]
  apply (le_div_iff₀ (by linarith : 0 < (q : ℝ) - 17)).2
  linarith

private lemma charge_subsum {t : ℕ} (ht : t < N) (hqt : q ≤ t)
    (f : ℕ → ℝ) (hf : ∀ s, 0 ≤ f s) :
    (∑ i ∈ Finset.range q, f (t-i)) ≤ ∑ s ∈ Finset.range N, f s := by
  have hinj : Set.InjOn (fun i : ℕ => t-i) ↑(Finset.range q) := by
    intro i hi j hj hij
    have hi' : i < q := Finset.mem_range.mp hi
    have hj' : j < q := Finset.mem_range.mp hj
    change t-i = t-j at hij
    omega
  have hsub : (Finset.range q).image (fun i => t-i) ⊆ Finset.range N := by
    intro s hs
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
    apply Finset.mem_range.mpr
    omega
  calc
    _ = ∑ s ∈ (Finset.range q).image (fun i => t-i), f s := by
      rw [Finset.sum_image hinj]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun s _ _ => hf s)

theorem charge_layer {t : ℕ} (ht : t < N) (h : coveredLayer N t) :
    1 ≤ ∑ s ∈ Finset.range N, if s ≤ t ∧ t < s + windowLength N s then
      windowCharge N s * windowWeight (windowLength N s) (t-s) else 0 := by
  obtain ⟨htlog, hq⟩ := h
  have hqt : windowLength N t ≤ t := by
    have hmono : Nat.log 2 (N-t) ≤ Nat.log 2 N := by
      apply Nat.log_mono_right <;> omega
    unfold windowLength
    omega
  let f : ℕ → ℝ := fun s =>
    if s ≤ t ∧ t < s + windowLength N s then
      windowCharge N s * windowWeight (windowLength N s) (t-s) else 0
  have hf : ∀ s, 0 ≤ f s := by
    intro s
    dsimp only [f]
    split
    · exact mul_nonneg (charge_nonneg N s)
        ((window_loss (windowLength N s)).1 (t-s)).1
    · exact le_rfl
  refine (charge_weight_sum hq).trans ?_
  refine le_trans ?_ (charge_subsum ht hqt f hf)
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  obtain ⟨hl, hu⟩ := charge_length_bounds ht hi'
  have hc : t-i ≤ t ∧ t < t-i + windowLength N (t-i) := by
    omega
  have hs : 19 ≤ windowLength N (t-i) := le_trans hq hl
  have he : t-(t-i) = i := by omega
  dsimp only [f]
  rw [if_pos hc, he, windowCharge, if_pos hs]
  exact charge_weight_le hq hl hu i

end Projection
