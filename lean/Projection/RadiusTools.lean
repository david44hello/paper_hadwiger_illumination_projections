-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Orthant

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

theorem achievable_le_one {r p m : ℕ} (hr : 0 < r) {symm : Bool}
    {A : Fin p → Forms r} {ρ : ℝ} (h : Achievable symm A m ρ) : ρ ≤ 1 := by
  obtain ⟨v, S, hv, hS, hsupp⟩ := h
  let y : Eucl r := EuclideanSpace.single ⟨0, hr⟩ 1
  have hy : ‖y‖ = 1 := by simp [y]
  obtain ⟨u, hu, hρ⟩ := hsupp y hy
  have hnorm : ‖u‖ = 1 := by
    rcases hu with hu | hu
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
      obtain ⟨s, rfl⟩ := hi
      exact ((hv i).1 s).1
    · exact hS.2.1 u hu
  calc
    ρ ≤ ⟪y, u⟫ := hρ
    _ ≤ ‖⟪y, u⟫‖ := by
      rw [Real.norm_eq_abs]
      exact le_abs_self _
    _ ≤ ‖y‖ * ‖u‖ := by apply norm_inner_le_norm
    _ = 1 := by rw [hy, hnorm, one_mul]

theorem le_single_of_placements {r : ℕ} (hr : 0 < r) {symm : Bool} {R : ℝ}
    (h : ∀ A : Forms r, ∀ ε : ℝ, 0 < ε → ∃ v, Transversal symm A v ∧
      Supports (Set.range v) (R-ε)) : R ≤ single symm r := by
  unfold single radius
  refine le_csInf ?_ ?_
  · let A₀ : Forms r := WithLp.linearEquiv 2 ℝ (Fin r → ℝ)
    exact ⟨_, ⟨fun _ => A₀, rfl⟩⟩
  · rintro _ ⟨A, rfl⟩
    have hbound : BddAbove {ρ : ℝ | Achievable symm A 0 ρ} := by
      refine ⟨1, ?_⟩
      intro ρ hρ
      exact achievable_le_one hr (symm := symm) (A := A) (m := 0) hρ
    by_contra hnot
    obtain ⟨t, hst, ht⟩ := exists_between (lt_of_not_ge hnot)
    have htmem : t ∈ {ρ : ℝ | Achievable symm A 0 ρ} := by
      change Achievable symm A 0 t
      obtain ⟨v, hv, hs⟩ := h (A 0) (R - t) (sub_pos.mpr ht)
      rw [sub_sub_cancel] at hs
      refine ⟨fun _ => v, ∅, ?_, ?_, ?_⟩
      · intro i
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        exact hv
      · simp [Extras]
      · intro y hy
        obtain ⟨u, hu, htu⟩ := hs y hy
        refine ⟨u, ?_, htu⟩
        left
        exact Set.mem_iUnion.mpr ⟨(0 : Fin 1), hu⟩
    exact (not_le_of_gt hst) (le_csSup hbound htmem)

end Projection
