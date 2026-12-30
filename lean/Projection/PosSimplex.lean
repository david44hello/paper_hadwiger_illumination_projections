-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private theorem exists_positive_set (V : Type*) [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] :
    ∃ S : Finset V, S.card ≤ Module.finrank ℝ V + 1 ∧
      ∀ (f : V →ₗ[ℝ] ℝ) (a : V), 0 < f a → ∃ u ∈ S, 0 < f u := by
  let b := Module.finBasis ℝ V
  let B : Finset V :=
    Finset.univ.image (fun i : Fin (Module.finrank ℝ V) => b i)
  refine ⟨insert (-(∑ i, b i)) B, ?_, ?_⟩
  · calc
      _ ≤ B.card + 1 := Finset.card_insert_le _ _
      _ ≤ (Finset.univ : Finset (Fin (Module.finrank ℝ V))).card + 1 :=
        Nat.succ_le_succ Finset.card_image_le
      _ = Module.finrank ℝ V + 1 := by simp
  · intro f a ha
    by_contra! h
    have hle (i : Fin (Module.finrank ℝ V)) : f (b i) ≤ 0 := by
      apply h
      apply Finset.mem_insert.mpr
      exact Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    have hsum : 0 ≤ ∑ i, f (b i) := by
      have hneg : f (-(∑ i, b i)) ≤ 0 :=
        h _ (Finset.mem_insert_self _ _)
      rw [map_neg, map_sum] at hneg
      exact neg_nonpos.mp hneg
    have hz (i : Fin (Module.finrank ℝ V)) : f (b i) = 0 := by
      refine le_antisymm (hle i) ?_
      by_contra! hi
      have ht : (∑ j, f (b j)) <
          ∑ _j : Fin (Module.finrank ℝ V), (0 : ℝ) :=
        Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ _, hi⟩
      exact (not_lt_of_ge hsum) (by simpa using ht)
    apply (ne_of_gt ha)
    rw [← b.sum_repr a, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul, hz i, smul_zero]

theorem simplex_spans {r : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) :
    ∃ D : Finset (EuclideanSpace ℝ (Fin r)), D.card ≤ Module.finrank ℝ W + 1 ∧
      (∀ u ∈ D, u ∈ W ∧ ‖u‖ = 1) ∧
      ∀ a ∈ W, a ≠ 0 → ∃ u ∈ D, 0 < inner ℝ a u := by
  obtain ⟨S, hcard, hpos⟩ := exists_positive_set W
  let N : W → EuclideanSpace ℝ (Fin r) :=
    fun u => ‖u‖⁻¹ • (u : EuclideanSpace ℝ (Fin r))
  refine ⟨(S.erase 0).image N, ?_, ?_, ?_⟩
  · calc
      _ ≤ (S.erase 0).card := Finset.card_image_le
      _ ≤ S.card := Finset.card_le_card (Finset.erase_subset _ _)
      _ ≤ Module.finrank ℝ W + 1 := hcard
  · intro u hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    refine ⟨W.smul_mem _ v.property, ?_⟩
    change ‖‖v‖⁻¹ • (v : EuclideanSpace ℝ (Fin r))‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvpos)]
    exact inv_mul_cancel₀ hvpos.ne'
  · intro a ha ha0
    let f : W →ₗ[ℝ] ℝ :=
      { toFun := fun u => inner ℝ a (u : EuclideanSpace ℝ (Fin r))
        map_add' := by
          intro x y
          change inner ℝ a ((x : EuclideanSpace ℝ (Fin r)) +
            (y : EuclideanSpace ℝ (Fin r))) = _
          rw [inner_add_right]
        map_smul' := by
          intro c x
          change inner ℝ a (c • (x : EuclideanSpace ℝ (Fin r))) =
            c * inner ℝ a (x : EuclideanSpace ℝ (Fin r))
          rw [inner_smul_right] }
    have hfa : 0 < f ⟨a, ha⟩ := by
      change 0 < inner ℝ a a
      rw [real_inner_self_eq_norm_sq]
      exact pow_pos (norm_pos_iff.mpr ha0) _
    obtain ⟨u, hu, hfu⟩ := hpos f ⟨a, ha⟩ hfa
    have hu0 : u ≠ 0 := by
      intro he
      rw [he, map_zero] at hfu
      exact (lt_irrefl _ hfu)
    refine ⟨N u, Finset.mem_image.mpr
      ⟨u, Finset.mem_erase.mpr ⟨hu0, hu⟩, rfl⟩, ?_⟩
    change 0 < inner ℝ a (‖u‖⁻¹ • (u : EuclideanSpace ℝ (Fin r)))
    rw [inner_smul_right]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hu0)) hfu

end Projection
