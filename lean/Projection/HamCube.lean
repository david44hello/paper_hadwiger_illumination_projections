-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Hamming

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {n : ℕ} {V : Finset (Corner n)} {paint : Corner n → Bool}

theorem three_toggles (hs : SeparatedHoles V paint) (x : Corner n) {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hij' : toggle (toggle x i) j ∈ missing V)
    (hik' : toggle (toggle x i) k ∈ missing V) : False := by
  have hd : differences (toggle (toggle x i) j) (toggle (toggle x i) k) = {j,k} := by
    apply Finset.ext
    intro l
    rw [mem_differences, Finset.mem_insert, Finset.mem_singleton]
    by_cases hlj : l = j
    · subst l
      rw [toggled_bit, other_bit hjk]
      by_cases hb : j ∈ toggle x i <;> simp [hb]
    by_cases hlk : l = k
    · subst l
      rw [other_bit hjk.symm, toggled_bit]
      by_cases hb : k ∈ toggle x i <;> simp [hb]
    rw [other_bit hlj, other_bit hlk]
    simp [hlj, hlk]
  apply (hs _ hij' _ hik').1
  have hj : j ∉ ({k} : Corner n) := by simp [hjk]
  rw [hamming, hd, Finset.card_insert_of_notMem hj, Finset.card_singleton]

theorem two_bit_swap {x y : Corner n} {i j : Fin n}
    (he : differences x y = {i,j}) (h : i ≠ j) : toggle (toggle x i) j = y := by
  apply Finset.ext
  intro j0
  have hd := mem_differences x y j0
  rw [he, Finset.mem_insert, Finset.mem_singleton] at hd
  by_cases hi : j0 = i
  · subst j0
    rw [other_bit h, toggled_bit]
    have hne := hd.mp (Or.inl rfl)
    tauto
  by_cases hj : j0 = j
  · subst j0
    rw [toggled_bit, other_bit h.symm]
    have hne := hd.mp (Or.inr rfl)
    tauto
  rw [other_bit hj, other_bit hi]
  exact Classical.byContradiction fun hne => (hd.mpr hne).elim hi hj

end Projection
