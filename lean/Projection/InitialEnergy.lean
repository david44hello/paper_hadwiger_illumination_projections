-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.DyadicLayers
public import Projection.BlockPlacement

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r q N k : ℕ} {A : Forms r} {P : Module.End ℝ (Eucl r)}

theorem initial_energy (V : Submodule ℝ (Eucl r)) (e : OrthonormalBasis (Fin k) ℝ V)
    (y : Eucl r) : ‖V.starProjection y‖^2 = ∑ i, ⟪y,(e i : Eucl r)⟫^2 := by
  let z : V := V.orthogonalProjectionOnto y
  change ‖z‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, ← e.sum_inner_mul_inner z z]
  refine Finset.sum_congr rfl ?_
  intro i _
  have h : ⟪y - V.starProjection y, (e i : Eucl r)⟫ = 0 := by
    first
    | apply Submodule.starProjection_inner_eq_zero <;> exact (e i).property
    | rw [real_inner_comm]
      apply Submodule.starProjection_inner_eq_zero <;> exact (e i).property
  rw [inner_sub_left, sub_eq_zero] at h
  have he : ⟪z, e i⟫ = ⟪y, (e i : Eucl r)⟫ := h.symm
  have hc : ⟪e i, z⟫ = ⟪z, e i⟫ := by rw [real_inner_comm]
  rw [hc, he, pow_two]

end Projection
