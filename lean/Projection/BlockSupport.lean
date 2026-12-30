-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Blocks
public import Projection.AxisClose

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

theorem support_cells {r : ℕ} {A : Forms r} {S : Finset (Sign r × Eucl r)}
    {v : Sign r → Eucl r} (hv : Transversal true A v)
    {C ε : ℝ} (hC : 0 < C)
    (hclose : ∀ u ∈ S, ‖v u.1 - u.2‖ < ε)
    (hcov : ∀ y : Eucl r, ‖y‖ = 1 → ∃ u ∈ S, 1 ≤ C * ⟪y,u.2⟫^2) :
    Supports (v '' ((Prod.fst '' (S : Set (Sign r × Eucl r))) ∪
      (opposite '' (Prod.fst '' (S : Set (Sign r × Eucl r)))))) ((√C)⁻¹ - ε) := by
  intro y hy
  obtain ⟨u, hu, hbound⟩ := hcov y hy
  have hlarge : (√C)⁻¹ ≤ |⟪y, u.2⟫| := by
    rw [← one_div, div_le_iff₀ (Real.sqrt_pos.mpr hC), mul_comm]
    have hs := Real.sqrt_le_sqrt hbound
    rw [Real.sqrt_one, Real.sqrt_mul hC.le, Real.sqrt_sq_eq_abs] at hs
    exact hs
  have hdiff : |⟪y, v u.1⟫ - ⟪y, u.2⟫| < ε := by
    rw [← inner_sub_right]
    apply lt_of_le_of_lt (abs_real_inner_le_norm y (v u.1 - u.2))
    rw [hy, one_mul]
    exact hclose u hu
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hdiff
  have hmem : u.1 ∈ Prod.fst '' (S : Set (Sign r × Eucl r)) :=
    ⟨u, hu, rfl⟩
  rcases le_total 0 ⟪y, u.2⟫ with hsign | hsign
  · rw [abs_of_nonneg hsign] at hlarge
    refine ⟨v u.1, ⟨u.1, Or.inl hmem, rfl⟩, ?_⟩
    linarith only [hlarge, hlo]
  · rw [abs_of_nonpos hsign] at hlarge
    refine ⟨v (opposite u.1), ⟨opposite u.1, Or.inr ⟨u.1, hmem, rfl⟩, rfl⟩, ?_⟩
    rw [hv.2 rfl u.1, inner_neg_right]
    linarith only [hlarge, hhi]

end Projection
