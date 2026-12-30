-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.HarmonicFlag

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r : ℕ}

theorem flag_forms {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1) :
    ∃ A : Forms r, ∀ x i, A x i = flagEval δ x i := by
  let f : Fin r → ℝ := fun i => δ ^ (i.val + 1)
  have hpow : StrictAnti (fun n : ℕ => δ ^ n) := by
    apply strictAnti_nat_of_succ_lt
    intro n
    change δ ^ (n + 1) < δ ^ n
    rw [pow_succ]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hd' (pow_pos hd n)
  have hf : StrictAnti f := by
    intro i j hij
    exact hpow (Nat.add_lt_add_right (show i.val < j.val from hij) 1)
  let M := Matrix.vandermonde f
  have hM : IsUnit M.det := by
    change IsUnit (Matrix.vandermonde f).det
    rw [isUnit_iff_ne_zero, Matrix.det_vandermonde_ne_zero_iff]
    exact hf.injective
  let e : (Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ) :=
    { M.mulVecLin with
      invFun := fun v => (M⁻¹).mulVec v
      left_inv := by
        intro v
        change (M⁻¹).mulVec (M.mulVec v) = v
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM,
          Matrix.one_mulVec]
      right_inv := by
        intro v
        change M.mulVec ((M⁻¹).mulVec v) = v
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM,
          Matrix.one_mulVec] }
  refine ⟨(WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).trans e, ?_⟩
  intro x i
  change (Matrix.vandermonde f).mulVec (fun j => x j) i = flagEval δ x i
  simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, f, flagEval]

end Projection
