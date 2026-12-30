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

private lemma mesh_projection_inner (V : Submodule ℝ (Eucl r))
    (y d : Eucl r) (hd : d ∈ V) :
    ⟪y,d⟫ = ⟪V.starProjection y,d⟫ := by
  have hz : ⟪y - V.starProjection y,d⟫ = 0 := by
    first
    | apply Submodule.starProjection_inner_eq_zero <;> assumption
    | exact V.starProjection_inner_eq_zero y ⟨d, hd⟩
    | rw [real_inner_comm]
      apply Submodule.starProjection_inner_eq_zero <;> assumption
    | rw [real_inner_comm]
      exact V.sub_starProjection_mem_orthogonal y d hd
  rw [inner_sub_left] at hz
  exact sub_eq_zero.mp hz

theorem mesh_hits {V : Submodule ℝ (Eucl r)} {D : Finset (Eucl r)}
    (h : SphereMesh V k D) (hk : 1 ≤ k) (y : Eucl r) :
    ∃ d ∈ D, (1-((k:ℝ)⁻¹)^2/2)*‖V.starProjection y‖ ≤ ⟪y,d⟫ := by
  let p := V.starProjection y
  have hpV : p ∈ V := by
    first
    | exact V.starProjection_mem y
    | exact (V.orthogonalProjectionOnto y).property
  have heq (d : Eucl r) (hd : d ∈ D) : ⟪y,d⟫ = ⟪p,d⟫ :=
    mesh_projection_inner V y d (h.2.2.1 d hd).1
  change ∃ d ∈ D, (1-((k:ℝ)⁻¹)^2/2)*‖p‖ ≤ ⟪y,d⟫
  by_cases hp : p = 0
  · obtain ⟨d, hd⟩ := h.1
    refine ⟨d, hd, ?_⟩
    rw [heq d hd, hp]
    simp
  have hpn : 0 < ‖p‖ := norm_pos_iff.mpr hp
  let u := ‖p‖⁻¹ • p
  have huV : u ∈ V := V.smul_mem _ hpV
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpn),
      inv_mul_cancel₀ hpn.ne']
  have hpu : ‖p‖ • u = p := by
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ hpn.ne', one_smul]
  obtain ⟨d, hd, hdist⟩ := h.2.2.2 u huV hu
  have hdunit : ‖d‖ = 1 := (h.2.2.1 d hd).2
  have hs : ‖u - d‖ ^ 2 ≤ ((k : ℝ)⁻¹) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hdist 2
  rw [norm_sub_sq_real, hu, hdunit] at hs
  have hinner : 1 - ((k : ℝ)⁻¹)^2 / 2 ≤ ⟪u,d⟫ := by
    linarith only [hs]
  refine ⟨d, hd, ?_⟩
  calc
    (1 - ((k : ℝ)⁻¹)^2 / 2) * ‖p‖
        ≤ ⟪u,d⟫ * ‖p‖ := mul_le_mul_of_nonneg_right hinner hpn.le
    _ = ⟪‖p‖ • u,d⟫ := by
      symm
      rw [real_inner_smul_left, mul_comm]
    _ = ⟪p,d⟫ := by rw [hpu]
    _ = ⟪y,d⟫ := (heq d hd).symm

end Projection
