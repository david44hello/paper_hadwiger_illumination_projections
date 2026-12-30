-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.HarmonicFlag

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r : ℕ}

private lemma cosh_bound (x : ℝ) :
    Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
  first
  | exact Real.cosh_le_exp_half_sq x
  | have inc (f g : ℝ → ℝ) (hd : ∀ y, HasDerivAt f (g y) y)
        (hg : ∀ y, 0 ≤ y → 0 ≤ g y) (t : ℝ) (ht : 0 ≤ t) :
        f 0 ≤ f t := by
      have hm : MonotoneOn f (Set.Ici (0 : ℝ)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici _) ?_ ?_ ?_
        · exact fun y _ => (hd y).continuousAt.continuousWithinAt
        · exact fun y _ => (hd y).differentiableAt.differentiableWithinAt
        · intro y hy
          rw [(hd y).deriv]
          have hy' : y ∈ Set.Ici (0 : ℝ) := interior_subset hy
          exact hg y hy'
      exact hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    have h₁ (y : ℝ) :
        HasDerivAt (fun z : ℝ => z * Real.cosh z - Real.sinh z)
          (y * Real.sinh y) y := by
      convert ((hasDerivAt_id' y).mul (Real.hasDerivAt_cosh y)).sub
        (Real.hasDerivAt_sinh y) using 1 <;> ring
    have h₂ (y : ℝ) (hy : 0 ≤ y) :
        0 ≤ y * Real.sinh y := by
      apply mul_nonneg hy
      rw [Real.sinh_eq]
      exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
        (by norm_num)
    have h₃ (y : ℝ) (hy : 0 ≤ y) :
        0 ≤ y * Real.cosh y - Real.sinh y := by
      simpa using inc (fun z => z * Real.cosh z - Real.sinh z)
        (fun z => z * Real.sinh z) h₁ h₂ y hy
    have h₄ (y : ℝ) :
        HasDerivAt (fun z : ℝ => -(Real.cosh z * Real.exp (-(z ^ 2 / 2))))
          ((y * Real.cosh y - Real.sinh y) * Real.exp (-(y ^ 2 / 2))) y := by
      convert ((Real.hasDerivAt_cosh y).mul
        ((((hasDerivAt_id' y).pow 2).div_const 2).neg.exp)).neg using 1 <;> ring
    have h₅ (y : ℝ) (hy : 0 ≤ y) :
        Real.cosh y ≤ Real.exp (y ^ 2 / 2) := by
      have h := inc
        (fun z => -(Real.cosh z * Real.exp (-(z ^ 2 / 2))))
        (fun z => (z * Real.cosh z - Real.sinh z) * Real.exp (-(z ^ 2 / 2)))
        h₄ (fun z hz => mul_nonneg (h₃ z hz) (Real.exp_pos _).le) y hy
      apply (div_le_one (Real.exp_pos _)).mp
      simpa [Real.exp_neg, div_eq_mul_inv] using (neg_le_neg_iff.mp h)
    rcases le_total 0 x with hx | hx
    · exact h₅ x hx
    · simpa only [Real.cosh_neg, neg_sq] using h₅ (-x) (neg_nonneg.mpr hx)

private lemma bool_exp_sum_le (x : ℝ) :
    (∑ b : Bool, Real.exp (signFactor b * x)) ≤
      2 * Real.exp (x ^ 2 / 2) := by
  have h := cosh_bound x
  rw [Real.cosh_eq] at h
  simp [Fintype.sum_bool, signFactor] at h ⊢
  linarith

private lemma prod_mono_real {ι : Type} [DecidableEq ι]
    (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact mul_le_mul (hfg i) ih
      (Finset.prod_nonneg fun j _ => hf j)
      ((hf i).trans (hfg i))

theorem sign_mgf (a : Fin r → ℝ) :
    (∑ s : Sign r, exp (signedSum a s)) ≤
      (2:ℝ)^r * exp ((∑ i, a i ^ 2) / 2) := by
  calc
    (∑ s : Sign r, exp (signedSum a s)) =
        ∑ s : Sign r, ∏ i : Fin r, exp (signFactor (s i) * a i) := by
      simp only [signedSum, Real.exp_sum]
    _ = ∏ i : Fin r, ∑ b : Bool, exp (signFactor b * a i) := by
      exact (Fintype.prod_sum
        (fun (i : Fin r) (b : Bool) => exp (signFactor b * a i))).symm
    _ ≤ ∏ i : Fin r, (2 : ℝ) * exp (a i ^ 2 / 2) := by
      refine prod_mono_real Finset.univ
        (fun i : Fin r => ∑ b : Bool, exp (signFactor b * a i))
        (fun i : Fin r => 2 * exp (a i ^ 2 / 2)) ?_ ?_
      · intro i
        exact Finset.sum_nonneg fun b _ => (Real.exp_pos _).le
      · intro i
        exact bool_exp_sum_le (a i)
    _ = (2 : ℝ)^r * exp ((∑ i, a i ^ 2) / 2) := by
      simp only [div_eq_mul_inv, Finset.sum_mul, Real.exp_sum,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]

end Projection
