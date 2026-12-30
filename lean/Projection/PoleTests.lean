-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Polar

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private lemma norm_test3 (t a : ℝ) :
    ‖test3 t a‖ = Real.sqrt (t ^ 2 + 1) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  change Real.sqrt (‖t‖ ^ 2 + ‖cos a‖ ^ 2 + ‖sin a‖ ^ 2) = _
  simp only [Real.norm_eq_abs, sq_abs]
  congr 1
  linarith [Real.sin_sq_add_cos_sq a]

private lemma inner_test3 (t a : ℝ) (x : Tri) :
    ⟪test3 t a, x⟫ = t * x 0 + horizontal x a := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  change ⟪t, x 0⟫ + ⟪cos a, x 1⟫ + ⟪sin a, x 2⟫ = _
  simp [RCLike.inner_apply, horizontal] <;> ring

theorem norm_horizontal (x : Tri) (hx : ‖x‖ = 1) (a : ℝ) :
    horizontal x a ≤ 1 ∧ |x 0| ≤ 1 := by
  constructor
  · have h : ⟪test3 0 a, x⟫ ≤ ‖test3 0 a‖ * ‖x‖ := by
      calc
        ⟪test3 0 a, x⟫ ≤ ‖⟪test3 0 a, x⟫‖ := by
          rw [Real.norm_eq_abs]
          exact le_abs_self _
        _ ≤ ‖test3 0 a‖ * ‖x‖ := norm_inner_le_norm _ _
    simpa [inner_test3, norm_test3, hx] using h
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_three] at hx
    calc
      |x 0| = Real.sqrt (‖x 0‖ ^ 2) := by
        rw [Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]
      _ ≤ Real.sqrt (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2) := by
        apply Real.sqrt_le_sqrt
        linarith [sq_nonneg ‖x 1‖, sq_nonneg ‖x 2‖]
      _ = 1 := hx

theorem scaled_support {R : ℝ} (hr : Real.sqrt (3/7) < R)
    {v : Oct → Tri} (h : Supports (Set.range v) R) : support3 v := by
  intro t a
  have hn : 0 < ‖test3 t a‖ := by
    rw [norm_test3]
    positivity
  have hy : ‖‖test3 t a‖⁻¹ • test3 t a‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne']
  obtain ⟨u, ⟨s, rfl⟩, hu⟩ := h _ hy
  refine ⟨s, ?_⟩
  rw [real_inner_smul_left, inner_test3] at hu
  have hlt := lt_of_lt_of_le hr hu
  rw [← div_eq_inv_mul, lt_div_iff₀ hn, norm_test3] at hlt
  exact hlt

end Projection
