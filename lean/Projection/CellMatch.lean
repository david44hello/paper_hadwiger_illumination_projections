-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Orthant

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

theorem distinct_labels {r : ℕ} (hr : 0 < r) (A : Forms r)
    (e : OrthonormalBasis (Fin r) ℝ (Eucl r))
    (h : ∀ i j, i < j → A (e i) j = 0) :
    ∃ s : Fin r → Sign r, (∀ i, InClosedCell A (s i) (e i)) ∧
      Function.Injective s ∧ ∀ i j, s i ≠ opposite (s j) := by
  let z : Fin r := ⟨0, hr⟩
  let raw : Fin r → Sign r := fun i j => decide (0 ≤ A (e i) j)
  let s : Fin r → Sign r := fun i j =>
    if i < j then
      if raw i z = raw j z then !(raw j j) else raw j j
    else raw i j
  have hz : ∀ i : Fin r, s i z = raw i z := by
    intro i
    have hzi : z ≤ i := Nat.zero_le i.val
    simp only [s, if_neg (not_lt_of_ge hzi)]
  have hd : ∀ i : Fin r, s i i = raw i i := by
    intro i
    simp [s]
  have hbool : ∀ b : Bool, b ≠ (!b) := by
    intro b
    cases b <;> decide
  have hpair : ∀ i j : Fin r, i < j →
      s i ≠ s j ∧ s i ≠ opposite (s j) := by
    intro i j hij
    constructor
    · intro heq
      have h0 : raw i z = raw j z := by
        rw [← hz i, ← hz j, heq]
      apply hbool (raw j j)
      calc
        raw j j = s j j := (hd j).symm
        _ = s i j := (congrFun heq j).symm
        _ = !(raw j j) := by
          simp only [s, if_pos hij, if_pos h0]
    · intro heq
      have h0 : raw i z = !(raw j z) := by
        rw [← hz i, ← hz j]
        exact congrFun heq z
      have hdiff : raw i z ≠ raw j z := by
        intro he
        exact hbool (raw j z) (he.symm.trans h0)
      apply hbool (raw j j)
      calc
        raw j j = s i j := by
          simp only [s, if_pos hij, if_neg hdiff]
        _ = !(s j j) := congrFun heq j
        _ = !(raw j j) := by rw [hd j]
  refine ⟨s, ?_, ?_, ?_⟩
  · intro i
    refine ⟨e.orthonormal.1 i, ?_⟩
    intro j
    by_cases hij : i < j
    · rw [h i j hij]
      split <;> exact le_rfl
    · simp only [s, if_neg hij, raw, decide_eq_true_eq]
      split
      · assumption
      · rename_i hn
        exact (lt_of_not_ge hn).le
  · intro i j heq
    rcases lt_trichotomy i j with hij | hij | hji
    · exact ((hpair i j hij).1 heq).elim
    · exact hij
    · exact ((hpair j i hji).1 heq.symm).elim
  · intro i j heq
    rcases lt_trichotomy i j with hij | hij | hji
    · exact (hpair i j hij).2 heq
    · subst j
      exact hbool (s i z) (congrFun heq z)
    · apply (hpair j i hji).2
      funext k
      have hk : s i k = !(s j k) := congrFun heq k
      change s j k = !(s i k)
      rw [hk, Bool.not_not]

end Projection
