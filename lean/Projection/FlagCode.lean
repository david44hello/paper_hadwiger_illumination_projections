-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.HarmonicFlag

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r : ℕ}

private lemma mem_changes_iff (s : Sign r) (i j : Fin r)
    (h : j.val + 1 = i.val) :
    i ∈ changes s ↔ s j ≠ s i := by
  rw [changes, Finset.mem_filter]
  constructor
  · rintro ⟨_, k, hk, hne⟩
    have hkj : k = j := Fin.ext (Nat.add_right_cancel (hk.trans h.symm))
    subst k
    exact hne
  · intro hne
    exact ⟨Finset.mem_univ _, j, h, hne⟩

private lemma bool_eq_of_ne_iff (a b c : Bool)
    (h : (a ≠ b) ↔ (a ≠ c)) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma change_code_injective (hr : 0 < r) :
    Function.Injective (fun s : Sign r => (s ⟨0, hr⟩, changes s)) := by
  intro s u h
  have h0 : s ⟨0, hr⟩ = u ⟨0, hr⟩ := congrArg Prod.fst h
  have hc : changes s = changes u := congrArg Prod.snd h
  have heq : ∀ (n : ℕ) (hn : n < r), s ⟨n, hn⟩ = u ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero =>
      intro hn
      exact h0
    | succ n ih =>
      intro hn
      have hn' : n < r := Nat.lt_trans (Nat.lt_succ_self n) hn
      have hp : s ⟨n, hn'⟩ = u ⟨n, hn'⟩ := ih hn'
      have hh : (s ⟨n, hn'⟩ ≠ s ⟨n + 1, hn⟩) ↔
          (u ⟨n, hn'⟩ ≠ u ⟨n + 1, hn⟩) := by
        rw [← mem_changes_iff s ⟨n + 1, hn⟩ ⟨n, hn'⟩ rfl,
            hc, mem_changes_iff u ⟨n + 1, hn⟩ ⟨n, hn'⟩ rfl]
      rw [hp] at hh
      exact bool_eq_of_ne_iff _ _ _ hh
  funext i
  exact heq i.val i.isLt

private lemma sum_change_subsets (r : ℕ) (t : ℝ) :
    (∑ A : Finset (Fin r), t ^ A.card) = (1 + t) ^ r := by
  have hu : (Finset.univ : Finset (Finset (Fin r))) =
      (Finset.univ : Finset (Fin r)).powerset := by
    ext A
    simp [Finset.mem_powerset]
  calc
    (∑ A : Finset (Fin r), t ^ A.card) =
        ∑ A ∈ (Finset.univ : Finset (Fin r)).powerset, t ^ A.card := by
      rw [hu]
    _ = ∏ _i : Fin r, (1 + t) := by
      rw [Finset.prod_one_add]
      simp only [Finset.prod_const]
    _ = (1 + t) ^ r := by simp

theorem change_code (hr : 0 < r) (t : ℝ) (ht : 0 ≤ t) :
    (∑ s : Sign r, t ^ (runs s)) ≤ 2*t*(1+t)^r := by
  let code : Sign r → Bool × Finset (Fin r) :=
    fun s => (s ⟨0, hr⟩, changes s)
  let w : Bool × Finset (Fin r) → ℝ :=
    fun p => t ^ p.2.card * t
  have hinj : Function.Injective code := change_code_injective hr
  have hsum (b : Bool) :
      (∑ A : Finset (Fin r), w (b, A)) = (1 + t) ^ r * t := by
    change (∑ A : Finset (Fin r), t ^ A.card * t) = _
    rw [← Finset.sum_mul, sum_change_subsets]
  calc
    (∑ s : Sign r, t ^ (runs s)) =
        ∑ p ∈ Finset.univ.image code, w p := by
      rw [Finset.sum_image hinj.injOn]
      simp only [w, code, runs, pow_succ]
    _ ≤ ∑ p : Bool × Finset (Fin r), w p := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro p _ _
      exact mul_nonneg (pow_nonneg ht _) ht
    _ = 2*t*(1+t)^r := by
      rw [Fintype.sum_prod_type]
      simp only [hsum, Finset.sum_const, Finset.card_univ,
        Fintype.card_bool, two_nsmul]
      ring

end Projection
