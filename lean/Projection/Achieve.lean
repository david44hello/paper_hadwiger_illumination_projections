-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.RadiusTools
public import Projection.AxisClose
public import Projection.AxisFill

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

theorem get_lights {r m : ℕ} (hr : 0 < r) {γ : ℝ}
    (hγ : γ < radius false r 1 m) (A : Forms r) :
    ∃ (v : Sign r → Eucl r) (S : Finset (Eucl r)), Transversal false A v ∧ Extras false m S ∧
      Supports (Set.range v ∪ (S : Set (Eucl r))) γ := by
  have hseed (B : Fin 1 → Forms r) : Achievable false B m (-2) := by
    obtain ⟨e, he⟩ := adapted (B 0)
    obtain ⟨v, hv, hclose⟩ :=
      axis_placement hr (B 0) e he (ε := 1) zero_lt_one
    have hs := axis_support hr hv e hclose
    have hlow : (-2 : ℝ) ≤ (Real.sqrt (r : ℝ))⁻¹ - 1 := by
      have hn : 0 ≤ (Real.sqrt (r : ℝ))⁻¹ := by positivity
      linarith
    refine ⟨fun _ => v, ∅, ?_, ?_, ?_⟩
    · intro i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact ⟨hv.1, by simp⟩
    · simp [Extras]
    · intro y hy
      obtain ⟨u, hu, hle⟩ := hs y hy
      refine ⟨u, ?_, hlow.trans hle⟩
      exact Or.inl (Set.mem_iUnion.mpr ⟨(0 : Fin 1), hu⟩)
  have habove (B : Fin 1 → Forms r) :
      BddAbove {ρ : ℝ | Achievable false B m ρ} := by
    refine ⟨1, ?_⟩
    intro ρ hρ
    exact achievable_le_one hr hρ
  have hbelow : BddBelow (Set.range fun B : Fin 1 → Forms r =>
      sSup {ρ : ℝ | Achievable false B m ρ}) := by
    refine ⟨-2, ?_⟩
    rintro _ ⟨B, rfl⟩
    exact le_csSup (habove B) (hseed B)
  let B : Fin 1 → Forms r := fun _ => A
  have hlt : γ < sSup {ρ : ℝ | Achievable false B m ρ} := by
    refine lt_of_lt_of_le hγ ?_
    unfold radius
    exact csInf_le hbelow ⟨B, rfl⟩
  have hne : {ρ : ℝ | Achievable false B m ρ}.Nonempty :=
    ⟨-2, hseed B⟩
  obtain ⟨ρ, hρ, hγρ⟩ := exists_lt_of_lt_csSup hne hlt
  change Achievable false B m ρ at hρ
  obtain ⟨v, S, hv, hS, hs⟩ := hρ
  refine ⟨v 0, S, hv 0, hS, ?_⟩
  intro y hy
  obtain ⟨u, hu, hle⟩ := hs y hy
  refine ⟨u, ?_, hγρ.le.trans hle⟩
  rcases hu with hu | hu
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
    have hi0 : i = 0 := Subsingleton.elim _ _
    subst i
    exact Or.inl hi
  · exact Or.inr hu

end Projection
