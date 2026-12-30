-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Hamming

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {n : ℕ} {V : Finset (Corner n)} {paint : Corner n → Bool}

private lemma square_agree {x y u v : Corner n}
    (hb : bits u + bits v = bits x + bits y) {k : Fin n}
    (hk : k ∈ x ↔ k ∈ y) : k ∈ u ↔ k ∈ x := by
  have he := congrArg (fun z : HadwigerChromatic.Euc n => z k) hb
  change (if k ∈ u then (1 : ℝ) else 0) + (if k ∈ v then (1 : ℝ) else 0) =
      (if k ∈ x then (1 : ℝ) else 0) + (if k ∈ y then (1 : ℝ) else 0) at he
  simp only [← hk] at he
  by_cases hu : k ∈ u <;> by_cases hv : k ∈ v <;> by_cases hx : k ∈ x <;>
    norm_num [hu, hv, hx] at he <;> simp [hu, hx]

private lemma square_toggle_of_ne {a b : Corner n} {j : Fin n}
    (hne : a ≠ b) (h : ∀ k : Fin n, k ≠ j → (k ∈ a ↔ k ∈ b)) :
    a = toggle b j := by
  have hd : ¬ (j ∈ a ↔ j ∈ b) := by
    intro hj
    apply hne
    apply Finset.ext
    intro k
    by_cases hk : k = j
    · subst k
      exact hj
    · exact h k hk
  apply Finset.ext
  intro k
  by_cases hk : k = j
  · subst k
    rw [toggled_bit]
    tauto
  · exact (h k hk).trans (other_bit hk b).symm

theorem square_balance {x y u v : Corner n}
    (he : hamming x y = 2) (hb : bits u + bits v = bits x + bits y)
    (hp : parity u ≠ parity x) :
    ∃ i j : Fin n, i ≠ j ∧ u = toggle x i ∧ v = toggle x j := by
  unfold hamming at he
  obtain ⟨i, j, hij, hdiff⟩ := Finset.card_eq_two.mp he
  have hi : ¬ (i ∈ x ↔ i ∈ y) := by
    apply (mem_differences x y i).mp
    rw [hdiff]
    simp
  have hj : ¬ (j ∈ x ↔ j ∈ y) := by
    apply (mem_differences x y j).mp
    rw [hdiff]
    simp
  have hout : ∀ k : Fin n, k ≠ i → k ≠ j → (k ∈ x ↔ k ∈ y) := by
    intro k hki hkj
    by_contra hk
    have hm := (mem_differences x y k).mpr hk
    rw [hdiff] at hm
    simp [hki, hkj] at hm
  have hxy : toggle y j = toggle x i := by
    apply Finset.ext
    intro k
    by_cases hki : k = i
    · subst k
      rw [other_bit hij y, toggled_bit]
      tauto
    by_cases hkj : k = j
    · subst k
      rw [toggled_bit, other_bit hij.symm x]
      tauto
    rw [other_bit hkj y, other_bit hki x]
    exact (hout k hki hkj).symm
  have hpar : parity x = parity y := by
    have hx := toggle_parity x i
    have hy := toggle_parity y j
    rw [hxy] at hy
    have hbool : ∀ a b c : Bool, a ≠ b → a ≠ c → b = c := by decide
    exact hbool _ _ _ hx hy
  have hsum : bits u + bits v = bits (toggle x j) + bits (toggle x i) := by
    rw [← hxy, flip_sum hj]
    exact hb
  by_cases hui : i ∈ u ↔ i ∈ x
  · have hu : u = toggle x j := by
      apply square_toggle_of_ne
      · intro h
        exact hp (congrArg parity h)
      · intro k hkj
        by_cases hki : k = i
        · subst k
          exact hui
        · exact square_agree hb (hout k hki hkj)
    rw [hu] at hsum
    exact ⟨j, i, hij.symm, hu, bits_injective (add_left_cancel hsum)⟩
  · have hu : u = toggle y j := by
      apply square_toggle_of_ne
      · intro h
        exact hp ((congrArg parity h).trans hpar.symm)
      · intro k hkj
        by_cases hki : k = i
        · subst k
          tauto
        · have hk := hout k hki hkj
          exact (square_agree hb hk).trans hk
    have hu' : u = toggle x i := hu.trans hxy
    rw [hu', add_comm (bits (toggle x j)) (bits (toggle x i))] at hsum
    exact ⟨i, j, hij, hu', bits_injective (add_left_cancel hsum)⟩

end Projection
