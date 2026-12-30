-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Blocks

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private theorem reverseIndex_injective {r h k : ℕ} (hk : h+k ≤ r) :
    Function.Injective (ReverseIndex hk) := by
  intro i j hij
  have hval := congrArg Fin.val hij
  change r - (h + 1 + i.val) = r - (h + 1 + j.val) at hval
  apply Fin.ext
  omega

private theorem embedBlock_norm_sq {r h k : ℕ}
    (e : OrthonormalBasis (Fin r) ℝ (Eucl r))
    (hk : h+k ≤ r) (x : Eucl k) :
    ‖embedBlock e hk x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq (embedBlock e hk x),
    ← real_inner_self_eq_norm_sq x]
  conv_rhs => rw [PiLp.inner_apply]
  unfold embedBlock
  rw [sum_inner]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [real_inner_smul_left, inner_sum, Finset.sum_eq_single i]
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq,
      e.orthonormal.1, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    ring
  · intro j _ hji
    have hne : ReverseIndex hk i ≠ ReverseIndex hk j :=
      fun hij => hji (reverseIndex_injective hk hij).symm
    rw [real_inner_smul_right, e.orthonormal.2 hne, mul_zero]
  · simp

theorem embed_unit {r h k : ℕ} (A : Forms r)
    (e : OrthonormalBasis (Fin r) ℝ (Eucl r))
    (he : ∀ i j, i < j → A (e i) j = 0) (hk : h+k ≤ r)
    (x : Eucl k) (hx : ‖x‖ = 1) :
    ‖embedBlock e hk x‖ = 1 ∧
    ∀ j : Fin r, r ≤ h+j.val → A (embedBlock e hk x) j = 0 := by
  constructor
  · have hnorm := embedBlock_norm_sq e hk x
    rw [hx] at hnorm
    nlinarith [norm_nonneg (embedBlock e hk x)]
  · intro j hj
    unfold embedBlock
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero ?_
    intro i _
    have hlt : ReverseIndex hk i < j := by
      change r - (h + 1 + i.val) < j.val
      omega
    rw [map_smul, Pi.smul_apply, he _ _ hlt, smul_zero]

end Projection
