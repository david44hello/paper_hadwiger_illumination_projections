-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Sampling

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r h B : ℕ} {A : Forms r} {m : Eucl r} {δ : ℝ}

theorem combine_step {j : ℕ} {S T : Finset (Sign r × Eucl r)} {x v : Eucl r}
    (hsub : rayHull S ⊆ rayHull T) (hv : v ∈ rayHull T) (hx : j = 0 → x = 0)
    (ha : 0 < j → (j:ℝ)⁻¹ • x ∈ rayHull S) :
    ((j:ℝ)+1)⁻¹ • (x+v) ∈ rayHull T := by
  by_cases hj : j = 0
  · simpa [hj, hx hj] using hv
  have hj' : 0 < j := Nat.pos_of_ne_zero hj
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj'
  have hc : Convex ℝ (rayHull T) := convex_convexHull ℝ _
  have h₁ : (0 : ℝ) ≤ (j : ℝ) / ((j : ℝ) + 1) := by positivity
  have h₂ : (0 : ℝ) ≤ 1 / ((j : ℝ) + 1) := by positivity
  have hsum : (j : ℝ) / ((j : ℝ) + 1) + 1 / ((j : ℝ) + 1) = 1 := by
    rw [← add_div, div_self (by positivity)]
  have hmem := hc (hsub (ha hj')) hv h₁ h₂ hsum
  have heq : (j : ℝ) / ((j : ℝ) + 1) * (j : ℝ)⁻¹ = ((j : ℝ) + 1)⁻¹ := by
    rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hjR.ne', one_mul]
  rw [smul_smul, heq, one_div, ← smul_add] at hmem
  exact hmem

end Projection
