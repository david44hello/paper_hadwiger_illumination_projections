-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.DyadicLayers
public import Projection.FindSlice
public import Projection.BlockPlacement

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r q N k : ℕ} {A : Forms r} {P : Module.End ℝ (Eucl r)}

open scoped InnerProductSpace

private lemma slice_projection_mem (K : Submodule ℝ (Eucl r)) (x : Eucl r) :
    K.starProjection x ∈ K := by
  first
  | exact (K.orthogonalProjectionOnto x).property
  | exact (K.orthogonalProjection x).property
  | exact K.starProjection_apply_mem x
  | simp

theorem slice_energy (U V : Submodule ℝ (Eucl r)) (hv : V ≤ U) (x : Eucl r) :
    ‖U.starProjection x‖^2 =
    ‖V.starProjection x‖^2 + ‖(U ⊓ Vᗮ : Submodule ℝ (Eucl r)).starProjection x‖^2 := by
  have hu : x - U.starProjection x ∈ Uᗮ :=
    U.sub_starProjection_mem_orthogonal x
  have hv' : x - V.starProjection x ∈ Vᗮ :=
    V.sub_starProjection_mem_orthogonal x
  have hU : U.starProjection x ∈ U := slice_projection_mem U x
  have hV : V.starProjection x ∈ V := slice_projection_mem V x
  have hd : U.starProjection x - V.starProjection x ∈ Vᗮ := by
    have hu' : x - U.starProjection x ∈ Vᗮ := by
      intro y hy
      exact hu y (hv hy)
    rw [show U.starProjection x - V.starProjection x =
      (x - V.starProjection x) - (x - U.starProjection x) by abel]
    exact (Vᗮ).sub_mem hv' hu'
  have hp : (U ⊓ Vᗮ : Submodule ℝ (Eucl r)).starProjection x =
      U.starProjection x - V.starProjection x := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact ⟨U.sub_mem hU (hv hV), hd⟩
    · intro y hy
      have hy' : y ∈ U ∧ y ∈ Vᗮ := hy
      have h₁ : ⟪y, x - U.starProjection x⟫ = 0 :=
        hu y hy'.1
      have h₂ : ⟪y, V.starProjection x⟫ = 0 := by
        rw [real_inner_comm]
        exact hy'.2 _ hV
      rw [real_inner_comm]
      rw [show x - (U.starProjection x - V.starProjection x) =
        (x - U.starProjection x) + V.starProjection x by abel]
      rw [inner_add_right, h₁, h₂, add_zero]
  have horth : ⟪V.starProjection x, U.starProjection x - V.starProjection x⟫ = 0 :=
    hd _ hV
  have hsum : V.starProjection x + (U.starProjection x - V.starProjection x) =
      U.starProjection x := by abel
  rw [hp]
  simpa only [hsum, horth, mul_zero, zero_mul, add_zero, zero_add] using
    norm_add_sq_real (V.starProjection x) (U.starProjection x - V.starProjection x)

end Projection
