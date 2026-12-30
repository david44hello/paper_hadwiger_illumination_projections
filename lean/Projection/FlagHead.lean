-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.HarmonicFlag

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r : ℕ}

private lemma inv_succ_le_log_sub (x : ℝ) (hx : 0 < x) :
    (x + 1)⁻¹ ≤ log (x + 1) - log x := by
  have hx' : 0 < x + 1 := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hx hx')
  rw [Real.log_div hx.ne' hx'.ne'] at h
  have heq : x / (x + 1) + (x + 1)⁻¹ = 1 := by
    rw [← one_div, ← add_div, div_self hx'.ne']
  linarith

private lemma sum_inv_Icc_le_log (k n : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (∑ i ∈ Finset.Icc k n, (i : ℝ)⁻¹) ≤
      1 + log (n : ℝ) - log (k : ℝ) := by
  induction n, hkn using Nat.le_induction with
  | base =>
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hkpos : (0 : ℝ) < k := by linarith
    rw [Finset.Icc_self, Finset.sum_singleton, add_sub_cancel_right,
      ← one_div, div_le_iff₀ hkpos, one_mul]
    exact hk'
  | succ n hn ih =>
    have heq : Finset.Icc k (n + 1) =
        insert (n + 1) (Finset.Icc k n) := by
      ext i
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hn' : (0 : ℝ) < n := by
      exact_mod_cast (show 0 < n by omega)
    have hnot : n + 1 ∉ Finset.Icc k n := by
      simp [Finset.mem_Icc]
    rw [heq, Finset.sum_insert hnot]
    push_cast
    linarith [inv_succ_le_log_sub (n : ℝ) hn']

private lemma sum_inv_le_of_bounds (t : Finset ℕ) (k : ℕ) (B : ℝ)
    (hk : 1 ≤ k) (hb : 1 ≤ B)
    (ht : ∀ i ∈ t, k ≤ i ∧ (i : ℝ) ≤ B * k) :
    (∑ i ∈ t, (i : ℝ)⁻¹) ≤ 1 + log B := by
  by_cases hempty : t = ∅
  · rw [hempty, Finset.sum_empty]
    exact add_nonneg zero_le_one (Real.log_nonneg hb)
  have hne : t.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
  let n := t.max' hne
  have hn : n ∈ t := t.max'_mem hne
  have hkn : k ≤ n := (ht n hn).1
  have hsub : t ⊆ Finset.Icc k n := by
    intro i hi
    exact Finset.mem_Icc.mpr ⟨(ht i hi).1, Finset.le_max' t i hi⟩
  have hk' : (0 : ℝ) < k := by
    exact_mod_cast (show 0 < k by omega)
  have hn' : (0 : ℝ) < n := by
    exact_mod_cast (show 0 < n by omega)
  have hb' : 0 < B := by linarith
  have hlog : log (n : ℝ) ≤ log (B * k) :=
    Real.log_le_log hn' (ht n hn).2
  rw [Real.log_mul hb'.ne' hk'.ne'] at hlog
  calc
    (∑ i ∈ t, (i : ℝ)⁻¹)
        ≤ ∑ i ∈ Finset.Icc k n, (i : ℝ)⁻¹ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro i _ _
          positivity
    _ ≤ 1 + log (n : ℝ) - log (k : ℝ) :=
      sum_inv_Icc_le_log k n hk hkn
    _ ≤ 1 + log B := by linarith

theorem head_harmonic (hr : 2 ≤ r) (s : Sign r) (hb : 1 ≤ splitWidth r) :
    (∑ i ∈ headSet s, (i.val+1:ℝ)⁻¹) ≤ 1 + log (splitWidth r) := by
  let f : Fin r → ℕ := fun i => i.val + 1
  have hf : Function.Injective f := by
    intro i j hij
    change i.val + 1 = j.val + 1 at hij
    exact Fin.ext (Nat.add_right_cancel hij)
  have hk : 1 ≤ runs s := by
    unfold runs
    omega
  have ht : ∀ j ∈ (headSet s).image f,
      runs s ≤ j ∧ (j : ℝ) ≤ splitWidth r * runs s := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    have hi' := (Finset.mem_filter.mp hi).2
    constructor
    · exact Nat.succ_le_succ hi'.1
    · simpa [f, phaseWeight] using hi'.2
  have h := sum_inv_le_of_bounds ((headSet s).image f) (runs s)
    (splitWidth r) hk hb ht
  rw [Finset.sum_image hf.injOn] at h
  simpa [f] using h

end Projection
