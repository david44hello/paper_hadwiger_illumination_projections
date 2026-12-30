-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.DyadicLayers

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r q N k : ℕ} {A : Forms r} {P : Module.End ℝ (Eucl r)}

theorem loss_cross (hs : P.IsSymmetric) (hp : ∀ x, 0 ≤ ⟪P x,x⟫)
    {i j : ℕ} {x y : Eucl r} (hx : ⟪P x,x⟫ ≤ cutoff i * ‖x‖^2)
    (hy : ⟪P y,y⟫ ≤ cutoff j * ‖y‖^2) :
    ⟪P x,y⟫ ≤ decay i * decay j * (‖x‖^2 + ‖y‖^2) / 16 := by
  have hsym : ⟪P y,x⟫ = ⟪P x,y⟫ := by
    rw [hs y x, real_inner_comm]
  have h := hp (decay j • x - decay i • y)
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right,
    real_inner_smul_left, inner_smul_right, hsym] at h
  unfold cutoff at hx hy
  have hx' := mul_le_mul_of_nonneg_left hx (sq_nonneg (decay j))
  have hy' := mul_le_mul_of_nonneg_left hy (sq_nonneg (decay i))
  have hpos : 0 < 2 * decay i * decay j :=
    mul_pos (mul_pos (by norm_num) (decay_bounds i).1) (decay_bounds j).1
  apply le_of_mul_le_mul_left _ hpos
  linear_combination h + hx' + hy'

end Projection
