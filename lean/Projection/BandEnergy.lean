-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.MeanProject

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r h : ℕ} {A : Forms r} {e : OrthonormalBasis (Fin r) ℝ (Eucl r)} {w : Fin r → ℝ}

theorem low_energy {P : Module.End ℝ (Eucl r)}
    (he : ∀ i, P (e i) = w i • e i) {t : ℝ} {x : Eucl r}
    (hx : x ∈ LowBand e w t) : ⟪P x,x⟫ ≤ t * ‖x‖^2 := by
  have hzero : ∀ i, t < w i → ⟪e i,x⟫ = 0 := hx
  have hexp : (∑ i, ⟪e i,x⟫ • e i) = x := by
    simpa only [OrthonormalBasis.repr_apply_apply] using e.sum_repr x
  calc
    ⟪P x,x⟫ = ⟪P (∑ i, ⟪e i,x⟫ • e i),x⟫ := by
      rw [hexp]
    _ ≤ t * ⟪∑ i, ⟪e i,x⟫ • e i,x⟫ := by
      rw [map_sum, sum_inner, sum_inner, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [map_smul, he, real_inner_smul_left]
      rcases le_or_gt (w i) t with hi | hi
      · rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_right hi (mul_self_nonneg _)
      · simp [hzero i hi]
    _ = t * ‖x‖^2 := by
      rw [hexp, real_inner_self_eq_norm_sq]

end Projection
