-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Setup

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic

private lemma intrinsicInterior_ambient_open {d : ℕ} (F : Set (Euc d)) :
    ∃ U : Set (Euc d), IsOpen U ∧
      ∀ x : Euc d, x ∈ intrinsicInterior ℝ F ↔
        x ∈ affineSpan ℝ F ∧ x ∈ U := by
  let A := affineSpan ℝ F
  let f : A → Euc d := Subtype.val
  have ho : @IsOpen A (TopologicalSpace.induced f inferInstance)
      (interior (f ⁻¹' F)) := isOpen_interior
  obtain ⟨U, hU, heq⟩ := isOpen_induced_iff.mp ho
  refine ⟨U, hU, ?_⟩
  intro x
  change x ∈ f '' interior (f ⁻¹' F) ↔ x ∈ A ∧ x ∈ U
  rw [← heq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.property, hy⟩
  · rintro ⟨hx, hxU⟩
    exact ⟨⟨x, hx⟩, hxU, rfl⟩

private lemma exists_small_direction {d : ℕ} (V : Submodule ℝ (Euc d))
    (hd : 0 < Module.finrank ℝ V)
    {U : Set (Euc d)} (hU : IsOpen U) {a : Euc d} (ha : a ∈ U) :
    ∃ u ∈ V, u ≠ (0 : Euc d) ∧ a + u ∈ U := by
  haveI : Nontrivial V := Module.finrank_pos_iff.mp hd
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hv' : (v : Euc d) ≠ 0 := by
    intro h
    exact hv (Subtype.ext h)
  have hcont : Continuous (fun t : ℝ => a + t • (v : Euc d)) := by
    fun_prop
  have hzero : (0 : ℝ) ∈ (fun t : ℝ => a + t • (v : Euc d)) ⁻¹' U := by
    change a + (0 : ℝ) • (v : Euc d) ∈ U
    rwa [zero_smul, add_zero]
  obtain ⟨ε, hε, hball⟩ :=
    Metric.mem_nhds_iff.mp ((hU.preimage hcont).mem_nhds hzero)
  obtain ⟨t, ht, htε⟩ := exists_between hε
  have htball : t ∈ Metric.ball (0 : ℝ) ε := by
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
  exact ⟨t • (v : Euc d), V.smul_mem t v.property,
    smul_ne_zero ht.ne' hv', hball htball⟩

private lemma exists_finite_rel_illumination {d : ℕ} {F : Set (Euc d)}
    (hc : IsCompact F) (hri : (intrinsicInterior ℝ F).Nonempty)
    (hd : 0 < Module.finrank ℝ (vectorSpan ℝ F)) :
    ∃ D : Finset (Euc d), ∀ z ∈ F, ∃ u ∈ D, RelIlluminates F u z := by
  obtain ⟨a, ha⟩ := hri
  obtain ⟨U, hU, hrel⟩ := intrinsicInterior_ambient_open F
  let A := affineSpan ℝ F
  have haA : a ∈ A := ((hrel a).mp ha).1
  have haU : a ∈ U := ((hrel a).mp ha).2
  have hdim : 0 < Module.finrank ℝ A.direction := by
    dsimp only [A]
    rw [direction_affineSpan]
    exact hd
  obtain ⟨v, hvA, hv, hav⟩ := exists_small_direction A.direction hdim hU haU
  let I := {u : Euc d // u ∈ A.direction ∧ u ≠ 0}
  let W : I → Set (Euc d) := fun u => (fun z => z + u.val) ⁻¹' U
  have hopen : ∀ u : I, IsOpen (W u) := by
    intro u
    exact hU.preimage (continuous_id.add continuous_const)
  have hcover : F ⊆ ⋃ u : I, W u := by
    intro x hx
    have hxA : x ∈ A := subset_affineSpan ℝ F hx
    apply Set.mem_iUnion.mpr
    by_cases hax : a = x
    · subst x
      exact ⟨⟨v, hvA, hv⟩, hav⟩
    · have hsub : a - x ∈ A.direction := by
        change (a -ᵥ x : Euc d) ∈ A.direction
        apply AffineSubspace.vsub_mem_direction <;> assumption
      refine ⟨⟨a - x, hsub, sub_ne_zero.mpr hax⟩, ?_⟩
      change x + (a - x) ∈ U
      rwa [add_comm, sub_add_cancel]
  obtain ⟨S, hS⟩ := hc.elim_finite_subcover W hopen hcover
  refine ⟨S.image (fun u : I => u.val), ?_⟩
  intro z hz
  obtain ⟨u, hu⟩ := Set.mem_iUnion.mp (hS hz)
  obtain ⟨huS, hzu⟩ := Set.mem_iUnion.mp hu
  refine ⟨u.val, Finset.mem_image.mpr ⟨u, huS, rfl⟩,
    u.property.2, 1, one_pos, ?_⟩
  rw [one_smul]
  apply (hrel _).mpr
  refine ⟨?_, hzu⟩
  have hzA : z ∈ A := subset_affineSpan ℝ F hz
  have huA : u.val ∈ A.direction := u.property.1
  rw [add_comm]
  change u.val +ᵥ z ∈ A
  apply AffineSubspace.vadd_mem_of_mem_direction <;> assumption

theorem rel_attained {d : ℕ} {F : Set (Euc d)}
    (hc : IsCompact F) (hconv : Convex ℝ F) (hne : F.Nonempty)
    (hd : 0 < Module.finrank ℝ (vectorSpan ℝ F)) :
    ∃ D : Finset (Euc d), D.card ≤ relCount F ∧ ∀ z ∈ F, ∃ u ∈ D, RelIlluminates F u z := by
  have hri : (intrinsicInterior ℝ F).Nonempty := by
    first
    | exact (intrinsicInterior_nonempty hconv).mpr hne
    | exact (intrinsicInterior_nonempty hconv).mp hne
    | exact intrinsicInterior_nonempty hconv hne
  obtain ⟨D, hD⟩ := exists_finite_rel_illumination hc hri hd
  let S : Set ℕ := {k | ∃ D : Finset (Euc d), D.card ≤ k ∧
    ∀ z ∈ F, ∃ u ∈ D, RelIlluminates F u z}
  have hS : S.Nonempty := ⟨D.card, D, le_rfl, hD⟩
  rw [relCount, if_neg hd.ne']
  exact Nat.sInf_mem hS

end Projection
