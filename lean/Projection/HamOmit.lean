-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Hamming

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {n : ℕ} {V : Finset (Corner n)} {paint : Corner n → Bool}

private lemma omit_toggle_comm (x : Corner n) {i j : Fin n} (hij : i ≠ j) :
    toggle (toggle x i) j = toggle (toggle x j) i := by
  apply Finset.ext
  intro a
  by_cases hai : a = i
  · subst a
    simp only [other_bit hij, toggled_bit]
  by_cases haj : a = j
  · subst a
    simp only [other_bit hij.symm, toggled_bit]
  simp only [other_bit hai, other_bit haj]

private lemma omit_hamming_two (x : Corner n) {i j : Fin n} (hij : i ≠ j) :
    hamming (toggle x i) (toggle x j) = 2 := by
  have hd : differences (toggle x i) (toggle x j) = {i, j} := by
    apply Finset.ext
    intro a
    by_cases hai : a = i
    · subst a
      by_cases h : i ∈ x <;> simp [toggled_bit, other_bit hij, h]
    by_cases haj : a = j
    · subst a
      by_cases h : j ∈ x <;> simp [toggled_bit, other_bit hij.symm, h]
    simp [other_bit hai, other_bit haj, hai, haj]
  have hi : i ∉ ({j} : Corner n) := by simp [hij]
  unfold hamming
  rw [hd, Finset.card_insert_of_notMem hi, Finset.card_singleton]

private lemma omit_hamming_four (x : Corner n) {i j k l : Fin n}
    (hij : i ≠ j) (hki : k ≠ i) (hlj : l ≠ j)
    (hkj : k ≠ j) (hli : l ≠ i) (hkl : k ≠ l) :
    hamming (toggle (toggle x i) k) (toggle (toggle x j) l) = 4 := by
  have hd : differences (toggle (toggle x i) k) (toggle (toggle x j) l) =
      {i, j, k, l} := by
    apply Finset.ext
    intro a
    by_cases hai : a = i
    · subst a
      by_cases h : i ∈ x <;>
        simp [toggled_bit, other_bit hki.symm, other_bit hij, other_bit hli.symm, h]
    by_cases haj : a = j
    · subst a
      by_cases h : j ∈ x <;>
        simp [toggled_bit, other_bit hij.symm, other_bit hkj.symm, other_bit hlj.symm, h]
    by_cases hak : a = k
    · subst a
      by_cases h : k ∈ x <;>
        simp [toggled_bit, other_bit hki, other_bit hkj, other_bit hkl, h]
    by_cases hal : a = l
    · subst a
      by_cases h : l ∈ x <;>
        simp [toggled_bit, other_bit hli, other_bit hlj, other_bit hkl.symm, h]
    simp [other_bit hai, other_bit haj, other_bit hak, other_bit hal, hai, haj, hak, hal]
  have hi : i ∉ ({j, k, l} : Corner n) := by
    simp [hij, hki.symm, hli.symm]
  have hj : j ∉ ({k, l} : Corner n) := by
    simp [hkj.symm, hlj.symm]
  have hk : k ∉ ({l} : Corner n) := by
    simp [hkl]
  unfold hamming
  rw [hd, Finset.card_insert_of_notMem hi, Finset.card_insert_of_notMem hj,
    Finset.card_insert_of_notMem hk, Finset.card_singleton]

theorem common_hole (hs : SeparatedHoles V paint) {x : Corner n} (hx : x ∈ V)
    {p : Bool} {i j : Fin n} (hij : i ≠ j)
    (hi : Removed V paint p (toggle x i)) (hj : Removed V paint p (toggle x j)) :
    toggle (toggle x i) j ∈ missing V ∧ paint (toggle (toggle x i) j) = p := by
  obtain ⟨k, hk, hpk⟩ := hi
  obtain ⟨l, hl, hpl⟩ := hj
  have hki : k ≠ i := by
    intro he
    rw [he, toggle_twice] at hk
    exact (Finset.mem_sdiff.mp hk).2 hx
  have hlj : l ≠ j := by
    intro he
    rw [he, toggle_twice] at hl
    exact (Finset.mem_sdiff.mp hl).2 hx
  by_cases hkj : k = j
  · subst k
    exact ⟨hk, hpk⟩
  have hsep := hs _ hk _ hl
  exfalso
  by_cases hkl : k = l
  · apply hsep.1
    rw [hkl, hamming_toggle]
    exact omit_hamming_two x hij
  by_cases hli : l = i
  · apply hsep.1
    rw [hli, omit_toggle_comm x hki.symm, hamming_toggle]
    exact omit_hamming_two x hkj
  exact hsep.2 (omit_hamming_four x hij hki hlj hkj hli hkl) (hpk.trans hpl.symm)

end Projection
