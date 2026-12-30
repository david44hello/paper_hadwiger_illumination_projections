-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.AxisClose
public import Projection.AxisFill
public import Projection.FormBridge
public import Projection.HexSym
public import Projection.RadiusTools
public import HadwigerChromatic.ThreeDim.ClosedCap

@[expose] public section
noncomputable section

open Set Filter MeasureTheory HadwigerChromatic
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic.ThreeDim

theorem relax {r : ℕ} {A : Forms r} {v : Sign r → Eucl r}
    (h : Transversal true A v) (s : Bool) : Transversal s A v :=
  ⟨h.1, fun _ => h.2 rfl⟩

/-- The basic lower bound of Theorem 1.6(b) for every dimension. -/
theorem basic_inradius {r : ℕ} (hr : 0 < r) (s : Bool) :
    (Real.sqrt (r : ℝ))⁻¹ ≤ single s r := by
  apply le_single_of_placements hr
  intro A ε hε
  obtain ⟨e, he⟩ := adapted A
  obtain ⟨v, hv, hclose⟩ := axis_placement hr A e he hε
  exact ⟨v, relax hv s, axis_support hr hv e hclose⟩

/-- The placement theorem for the regular hexagonal bipyramid gives an
actual open, paired transversal attaining support at least √(3/7). -/
theorem hex_placement (A : Forms 3) :
    ∃ v, Transversal true A v ∧ Supports (Set.range v) (Real.sqrt (3/7)) := by
  obtain ⟨hR, _, hrot⟩ := thm_closed_cap_proof.1
  obtain ⟨U, hu, δ, hδ, hplace⟩ := hrot _ (forms_independent A)
  obtain ⟨v, hv, him⟩ := hplace U hu (by simpa using hδ)
  refine ⟨v, hex_opposite ((cell_iff A v).mpr hv) U him, ?_⟩
  have hL : regHexBipyramid.Nonempty := by
    unfold regHexBipyramid
    exact Finset.union_nonempty.mpr (Or.inl (Finset.insert_nonempty _ _))
  have h := supported_rotation U hL
  rw [hR, ← him, transversalSet, Finset.coe_image, Finset.coe_univ, Set.image_univ] at h
  exact h

/-- Lower half of the exact three-dimensional inradius formula. -/
theorem hex_inradius (s : Bool) : Real.sqrt (3/7) ≤ single s 3 := by
  apply le_single_of_placements (by decide)
  intro A ε hε
  obtain ⟨v, hv, h⟩ := hex_placement A
  refine ⟨v, relax hv s, fun y hy => ?_⟩
  obtain ⟨u, hu, h₁⟩ := h y hy
  exact ⟨u, hu, (sub_le_self _ hε.le).trans h₁⟩

end Projection
