-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Orthant

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open InnerProductSpace in
theorem adapted {r : ℕ} (A : Forms r) :
    ∃ e : OrthonormalBasis (Fin r) ℝ (Eucl r), ∀ i j, i < j → A (e i) j = 0 := by
  let b := (Pi.basisFun ℝ (Fin r)).map A.symm
  have ho : Orthonormal ℝ (gramSchmidtNormed ℝ b) := by
    apply gramSchmidtNormed_orthonormal
    exact b.linearIndependent
  have htop : Submodule.span ℝ (Set.range (gramSchmidtNormed ℝ b)) = ⊤ := by
    apply ho.linearIndependent.span_eq_top_of_card_eq_finrank'
    simp [Eucl]
  let e : OrthonormalBasis (Fin r) ℝ (Eucl r) :=
    OrthonormalBasis.mk ho (by simp [htop])
  have he : ⇑e = gramSchmidtNormed ℝ b := by
    simp [e]
  refine ⟨e, ?_⟩
  intro i j hij
  have hb : ∀ k : Fin r, k ≤ i → A (b k) j = 0 := by
    intro k hk
    have hkj : k ≠ j := (lt_of_le_of_lt hk hij).ne
    simp [b, Pi.basisFun_apply, Pi.single_apply, hkj, hkj.symm]
  have hm : gramSchmidt ℝ b i ∈ Submodule.span ℝ (⇑b '' Set.Iic i) := by
    apply gramSchmidt_mem_span
    exact le_rfl
  have hvan : ∀ x ∈ Submodule.span ℝ (⇑b '' Set.Iic i), A x j = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, hk, rfl⟩ := hx
      exact hb k hk
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul a x _ hx => simp [hx]
  have hg : A (gramSchmidt ℝ b i) j = 0 := hvan _ hm
  rw [he]
  change A (‖gramSchmidt ℝ b i‖⁻¹ • gramSchmidt ℝ b i) j = 0
  rw [map_smul, Pi.smul_apply, hg, smul_zero]

theorem large_axis {r : ℕ} (hr : 0 < r) (e : OrthonormalBasis (Fin r) ℝ (Eucl r))
    (y : Eucl r) (hy : ‖y‖ = 1) :
    ∃ i, (Real.sqrt (r : ℝ))⁻¹ ≤ |⟪y, e i⟫| := by
  have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  haveI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hsum : (∑ i, |⟪y, e i⟫| ^ 2) = 1 := by
    calc
      (∑ i, |⟪y, e i⟫| ^ 2) = ∑ i, ⟪y, e i⟫ * ⟪e i, y⟫ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sq_abs, pow_two, real_inner_comm (e i) y]
      _ = ⟪y, y⟫ := e.sum_inner_mul_inner y y
      _ = 1 := by rw [real_inner_self_eq_norm_sq, hy, one_pow]
  by_contra! h
  have hlt : (∑ i, |⟪y, e i⟫| ^ 2) <
      ∑ _i : Fin r, ((Real.sqrt (r : ℝ))⁻¹) ^ 2 := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty ?_
    intro i _
    rw [pow_two, pow_two]
    exact mul_self_lt_mul_self (abs_nonneg _) (h i)
  rw [hsum] at hlt
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_pow, Real.sq_sqrt hr'.le, mul_inv_cancel₀ hr'.ne'] at hlt
  exact lt_irrefl _ hlt

end Projection
