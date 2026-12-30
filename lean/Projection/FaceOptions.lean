-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.LargeFaces
public import Projection.Achieve

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic
variable {n r p : ℕ}

private lemma faceOptions_achievable (hr : 0 < r) (hp : 0 < p)
    (B : Fin p → Forms r) :
    Achievable false B 0 ((Real.sqrt (r : ℝ))⁻¹ - 1) := by
  have h : ∀ i : Fin p, ∃ v : Sign r → Eucl r,
      Transversal false (B i) v ∧
      Supports (Set.range v) ((Real.sqrt (r : ℝ))⁻¹ - 1) := by
    intro i
    obtain ⟨e, he⟩ := adapted (B i)
    obtain ⟨v, hv, hclose⟩ :=
      axis_placement hr (B i) e he (ε := 1) zero_lt_one
    exact ⟨v, ⟨hv.1, by simp⟩, axis_support hr hv e hclose⟩
  choose v hv hs using h
  refine ⟨v, ∅, hv, ?_, ?_⟩
  · simp [Extras]
  · intro y hy
    let i : Fin p := ⟨0, hp⟩
    obtain ⟨u, hu, hle⟩ := hs i y hy
    exact ⟨u, Or.inl (Set.mem_iUnion.mpr ⟨i, hu⟩), hle⟩

theorem repeated_lights (hr : 0 < r) (hp : 0 < p) {γ : ℝ}
    (hγ : γ < radius false r p 0) (A : Forms r) :
    ∃ v : Fin p → Sign r → Eucl r, (∀ i, Transversal false A (v i)) ∧
      ∀ y : Eucl r, ‖y‖ = 1 → ∃ i s, γ ≤ ⟪y,v i s⟫ := by
  let T : (Fin p → Forms r) → Set ℝ :=
    fun B => {ρ | Achievable false B 0 ρ}
  let f : (Fin p → Forms r) → ℝ := fun B => sSup (T B)
  have hb : BddBelow (Set.range f) := by
    refine ⟨(Real.sqrt (r : ℝ))⁻¹ - 1, ?_⟩
    rintro _ ⟨B, rfl⟩
    have hu : BddAbove (T B) := by
      refine ⟨1, ?_⟩
      intro ρ hρ
      exact achievable_le_one (symm := false) (A := B) (m := 0) hr hρ
    exact le_csSup hu (faceOptions_achievable hr hp B)
  let C : Fin p → Forms r := fun _ => A
  have hlt : γ < sSup (T C) := by
    change γ < sInf (Set.range f) at hγ
    have hmem : f C ∈ Set.range f := ⟨C, rfl⟩
    exact lt_of_lt_of_le hγ (csInf_le hb hmem)
  have hex : ∃ ρ ∈ T C, γ < ρ := by
    by_contra hn
    apply (not_le_of_gt hlt)
    have hne : (T C).Nonempty := ⟨_, faceOptions_achievable hr hp C⟩
    refine csSup_le hne ?_
    intro ρ hρ
    exact le_of_not_gt fun h => hn ⟨ρ, hρ, h⟩
  obtain ⟨ρ, hρ, hγρ⟩ := hex
  change Achievable false C 0 ρ at hρ
  obtain ⟨v, S, hv, hS, hs⟩ := hρ
  have hempty : S = ∅ :=
    Finset.card_eq_zero.mp (le_antisymm hS.1 (Nat.zero_le _))
  subst S
  refine ⟨v, hv, ?_⟩
  intro y hy
  obtain ⟨u, hu, hle⟩ := hs y hy
  rcases hu with hu | hu
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
    obtain ⟨s, rfl⟩ := hi
    exact ⟨i, s, hγρ.le.trans hle⟩
  · simp at hu

end Projection
