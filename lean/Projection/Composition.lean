-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerChromatic.Defs

public import Mathlib
public import HadwigerChromatic.ThreeDim.ClosedCapTower

@[expose] public section
noncomputable section

open Set Filter MeasureTheory HadwigerChromatic
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic.ThreeDim

theorem unmarked_iff {n b : ℕ} {B : Set (Euc n)} :
    HasTwoListBaseCover B b ↔ MarkedTwoColorCover B 0 b := by
  constructor
  · rintro ⟨vc, vd, ec, ed, hv, h⟩
    exact ⟨vc, vd, ∅, ec, ed, by simp, hv, fun x hx => Or.inr (h x hx)⟩
  · rintro ⟨vc, vd, Z, ec, ed, hz, hv, h⟩
    have hZ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hz)
    refine ⟨vc, vd, ec, ed, hv, fun x hx => ?_⟩
    rcases h x hx with ⟨p, hp, _⟩ | hboth
    · simp [hZ] at hp
    · exact hboth

/-- Composition formula in Theorem 1.2(a), including the exact number of
extra directions with multiplicities for arbitrary input lists. -/
theorem composition {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    {Q : Set (Euc (n+r))} {B : Set (Euc n)} {A : Set (Euc r)}
    (hf : IsNormalFanComposition Q B A)
    {a b : ℕ} (ha : HasTwoListBaseCover A a) (hb : HasTwoListBaseCover B b) :
    let e := (vertSet A).ncard * b + (vertSet B).ncard * a
    (vertSet Q).ncard = (vertSet A).ncard * (vertSet B).ncard ∧
    HasTwoListBaseCover Q e ∧
    slack Q e = (vertSet A).ncard * slack B b + (vertSet B).ncard * slack A a +
      2 * ((2 : ℤ)^r - (vertSet A).ncard) * ((2 : ℤ)^n - (vertSet B).ncard) := by
  obtain ⟨z, e, h, hv, hz, he⟩ :=
    marked_of_normalFanComposition hn hr hf (unmarked_iff.mp hb) (unmarked_iff.mp ha)
  simp only [mul_zero, add_zero] at hz
  subst z
  subst e
  refine ⟨hv.trans (Nat.mul_comm _ _), unmarked_iff.mpr h, ?_⟩
  dsimp only [slack]
  rw [hv, pow_add]
  push_cast
  ring

/-- A concrete nondegenerate base with two lists and no extra directions. -/
theorem cube_lists {n : ℕ} (hn : 1 ≤ n) :
    IsCombinatorialCube (unitCube n) ∧ HasTwoListBaseCover (unitCube n) 0 := by
  have h : IsCombinatorialCube (unitCube n) :=
    ⟨(witness_unitCube_isConvexBody n).1, unitCube_isPolytope n, ⟨OrderIso.refl _⟩⟩
  refine ⟨h, unmarked_iff.mpr ?_⟩
  exact (marked_of_combinatorialCube hn h).2

end Projection
