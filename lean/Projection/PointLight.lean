-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Setup

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic

theorem zero_dim_ambient {n r : ℕ} (hr : 1 ≤ r)
    (P : Euc (n+r) →ₗ[ℝ] Euc n)
    {K : Set (Euc (n+r))} (hK : IsConvexBody K) {p : Euc n}
    (hp : p ∈ P '' K) (hz : fiberDim P K p = 0) :
    ∃ w, ∀ z ∈ fiber P K p, Illuminates K w z := by
  letI : Nontrivial (Euc (n+r)) := by
    let i : Fin (n+r) := ⟨0, by omega⟩
    refine ⟨⟨WithLp.toLp 2 (fun _ : Fin (n+r) => (1 : ℝ)), 0, ?_⟩⟩
    intro h
    have hi := congrArg (fun v : Euc (n+r) => v i) h
    change (1 : ℝ) = 0 at hi
    exact one_ne_zero hi
  obtain ⟨x, hx, hxp⟩ := hp
  have hxF : x ∈ fiber P K p := ⟨hx, hxp⟩
  have hspan : vectorSpan ℝ (fiber P K p) = ⊥ := by
    symm
    apply Submodule.eq_of_le_of_finrank_le bot_le
    unfold fiberDim at hz
    rw [hz]
    exact Nat.zero_le _
  obtain ⟨U, hU⟩ := exists_finset_illuminates_subset hK (Set.Subset.refl K)
  obtain ⟨w, _, hw⟩ := hU x hx
  refine ⟨w, ?_⟩
  intro z hzF
  have hdiff : z - x ∈ vectorSpan ℝ (fiber P K p) :=
    vsub_mem_vectorSpan ℝ hzF hxF
  rw [hspan, Submodule.mem_bot] at hdiff
  rw [sub_eq_zero.mp hdiff]
  exact hw

end Projection
