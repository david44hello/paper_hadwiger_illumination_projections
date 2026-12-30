-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.HarmonicFlag
public import Projection.RadiusTools
public import Projection.Achieve

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r : ℕ}

private theorem harmonic_seed (hr : 0 < r) (s : Bool)
    (B : Fin 1 → Forms r) :
    Achievable s B 0 ((Real.sqrt (r : ℝ))⁻¹ - 1) := by
  obtain ⟨e, he⟩ := adapted (B 0)
  obtain ⟨v, hv, hclose⟩ :=
    axis_placement hr (B 0) e he (show (0 : ℝ) < 1 by norm_num)
  have hs := axis_support hr hv e hclose
  refine ⟨fun _ => v, ∅, ?_, ?_, ?_⟩
  · intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact ⟨hv.1, fun _ => hv.2 rfl⟩
  · simp [Extras]
  · intro y hy
    obtain ⟨u, hu, hle⟩ := hs y hy
    refine ⟨u, Or.inl ?_, hle⟩
    exact Set.mem_iUnion.mpr ⟨(0 : Fin 1), hu⟩

theorem supports_below_single (hr : 1 ≤ r) (s : Bool) {R : ℝ}
    (h : R < single s r) (A : Forms r) :
    ∃ v : Sign r → Eucl r, Transversal s A v ∧ Supports (Set.range v) R := by
  let best : (Fin 1 → Forms r) → ℝ :=
    fun B => sSup {ρ : ℝ | Achievable s B 0 ρ}
  have hbounded (B : Fin 1 → Forms r) :
      BddAbove {ρ : ℝ | Achievable s B 0 ρ} := by
    refine ⟨1, ?_⟩
    intro ρ hρ
    change Achievable s B 0 ρ at hρ
    exact achievable_le_one hr hρ
  have hlower : BddBelow (Set.range best) := by
    refine ⟨(Real.sqrt (r : ℝ))⁻¹ - 1, ?_⟩
    rintro _ ⟨B, rfl⟩
    exact le_csSup (hbounded B) (harmonic_seed hr s B)
  let B : Fin 1 → Forms r := fun _ => A
  change R < sInf (Set.range best) at h
  have hlt : R < best B :=
    lt_of_lt_of_le h (csInf_le hlower ⟨B, rfl⟩)
  have hne : {ρ : ℝ | Achievable s B 0 ρ}.Nonempty :=
    ⟨_, harmonic_seed hr s B⟩
  have hex : ∃ ρ : ℝ, Achievable s B 0 ρ ∧ R < ρ := by
    by_contra! hbad
    apply (not_le_of_gt hlt)
    exact csSup_le hne hbad
  obtain ⟨ρ, ⟨v, S, hv, hS, hs⟩, hR⟩ := hex
  have hempty : S = ∅ :=
    Finset.card_eq_zero.mp (le_antisymm hS.1 (Nat.zero_le _))
  subst S
  refine ⟨v 0, hv 0, ?_⟩
  intro y hy
  obtain ⟨u, hu, hle⟩ := hs y hy
  refine ⟨u, ?_, hR.le.trans hle⟩
  rcases hu with hu | hu
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
    have hi0 : i = 0 := Subsingleton.elim _ _
    subst i
    exact hi
  · simp at hu

end Projection
