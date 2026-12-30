-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private lemma count_as_sum {ι : Type} [Fintype ι]
    (P : ι → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      ∑ i : ι, if P i then (1 : ℕ) else 0 := by
  rw [← Finset.sum_filter]
  simp

theorem two_cost_average {α : Type} [Fintype α] (v : α → Bool)
    (zero mid : α → Prop) [DecidablePred zero] [DecidablePred mid]
    (hdis : ∀ p, zero p → ¬ mid p) {b : ℕ} (e : Fin b → Bool) :
    ∃ c : Bool,
      let W := Finset.univ.filter fun p => v p = c ∨ (¬zero p ∧ ¬mid p)
      let F := Finset.univ.filter fun p => zero p ∨ (mid p ∧ v p ≠ c)
      let E := Finset.univ.filter fun i => e i = c
      F.card + 2 * (W.card + E.card) + ((Finset.univ.filter mid).card + 1) / 2 ≤
        2 * Fintype.card α + b := by
  let W (c : Bool) :=
    Finset.univ.filter fun p => v p = c ∨ (¬zero p ∧ ¬mid p)
  let F (c : Bool) :=
    Finset.univ.filter fun p => zero p ∨ (mid p ∧ v p ≠ c)
  let E (c : Bool) :=
    Finset.univ.filter fun i => e i = c
  have hverts :
      (F true).card + 2 * (W true).card +
        ((F false).card + 2 * (W false).card) +
        (Finset.univ.filter mid).card = 4 * Fintype.card α := by
    calc
      _ = ∑ _p : α, (4 : ℕ) := by
        simp only [F, W, count_as_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro p _
        by_cases hz : zero p
        · have hm := hdis p hz
          cases hv : v p <;> simp [hz, hm, hv]
        · by_cases hm : mid p <;> cases hv : v p <;> simp [hz, hm, hv]
      _ = 4 * Fintype.card α := by
        simp [Finset.sum_const, nsmul_eq_mul, Nat.mul_comm]
  have hextras : (E true).card + (E false).card = b := by
    calc
      _ = ∑ _i : Fin b, (1 : ℕ) := by
        simp only [E, count_as_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        cases he : e i <;> simp [he]
      _ = b := by simp
  by_cases h : (F true).card + 2 * ((W true).card + (E true).card) +
      ((Finset.univ.filter mid).card + 1) / 2 ≤ 2 * Fintype.card α + b
  · exact ⟨true, h⟩
  · refine ⟨false, ?_⟩
    change (F false).card + 2 * ((W false).card + (E false).card) +
      ((Finset.univ.filter mid).card + 1) / 2 ≤ 2 * Fintype.card α + b
    omega

end Projection
