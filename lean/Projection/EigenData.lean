-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.MeanProject

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r h : ℕ} {A : Forms r} {e : OrthonormalBasis (Fin r) ℝ (Eucl r)} {w : Fin r → ℝ}

theorem eigen_data {P : Module.End ℝ (Eucl r)} (hs : P.IsSymmetric)
    (hp : ∀ x : Eucl r, 0 ≤ ⟪P x,x⟫ ∧ ⟪P x,x⟫ ≤ ‖x‖^2) :
    ∃ (e : OrthonormalBasis (Fin r) ℝ (Eucl r)) (w : Fin r → ℝ),
      (∀ i, w i ∈ Icc 0 1) ∧ (∑ i, w i) = LinearMap.trace ℝ (Eucl r) P ∧
        ∀ i, P (e i) = w i • e i := by
  have hn : Module.finrank ℝ (Eucl r) = r := by
    simp [Eucl]
  let e := hs.eigenvectorBasis hn
  let w := hs.eigenvalues hn
  have he (i : Fin r) : P (e i) = w i • e i := by
    simpa [e, w] using hs.apply_eigenvectorBasis hn i
  refine ⟨e, w, ?_, ?_, he⟩
  · intro i
    have hi : ‖e i‖ = 1 := e.orthonormal.1 i
    simpa only [Set.mem_Icc, he i, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hi, one_pow, mul_one] using hp (e i)
  · first
    | rw [LinearMap.trace_eq_matrix_trace ℝ e.toBasis]
    | rw [LinearMap.trace_eq_matrix_trace ℝ (Eucl r) e.toBasis]
    change (∑ i, w i) = ∑ i, (LinearMap.toMatrix e.toBasis e.toBasis P) i i
    apply Finset.sum_congr rfl
    intro i _
    have hb : P (e.toBasis i) = w i • e.toBasis i := by
      simpa using he i
    rw [LinearMap.toMatrix_apply, hb, map_smul, Module.Basis.repr_self]
    simp

end Projection
