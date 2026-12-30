-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Blocks

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private lemma axis_bound {k : ℕ} (hk : 0 < k)
    (e : OrthonormalBasis (Fin k) ℝ (Eucl k)) (y : Eucl k) :
    ∃ i : Fin k, ‖y‖ ^ 2 ≤ (k : ℝ) * ⟪y, e i⟫ ^ 2 := by
  by_cases hy : y = 0
  · exact ⟨⟨0, hk⟩, by simp [hy]⟩
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hunit : ‖‖y‖⁻¹ • y‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne']
  obtain ⟨i, hi⟩ := large_axis hk e (‖y‖⁻¹ • y) hunit
  refine ⟨i, ?_⟩
  rw [real_inner_smul_left, abs_mul, abs_of_pos (inv_pos.mpr hn)] at hi
  have hle : ‖y‖ * (Real.sqrt (k : ℝ))⁻¹ ≤ |⟪y, e i⟫| := by
    calc
      _ ≤ ‖y‖ * (‖y‖⁻¹ * |⟪y, e i⟫|) :=
        mul_le_mul_of_nonneg_left hi hn.le
      _ = |⟪y, e i⟫| := by
        rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
  have hsq := pow_le_pow_left₀ (by positivity) hle 2
  rw [mul_pow, inv_pow, Real.sq_sqrt hkR.le, sq_abs, ← div_eq_mul_inv] at hsq
  rw [mul_comm (k : ℝ)]
  exact (div_le_iff₀ hkR).mp hsq

theorem axis_net {k : ℕ} (hk : 0 < k) :
    ∃ U : Finset (Eucl k), U.card ≤ k ∧ BlockNet U k := by
  let e : OrthonormalBasis (Fin k) ℝ (Eucl k) :=
    EuclideanSpace.basisFun _ _
  refine ⟨Finset.univ.image (fun i : Fin k => e i), ?_, ?_⟩
  · calc
      _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := by simp
  · constructor
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact e.orthonormal.1 i
    · intro y
      obtain ⟨i, hi⟩ := axis_bound hk e y
      exact ⟨e i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, hi⟩

end Projection
