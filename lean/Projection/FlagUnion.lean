-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.HarmonicFlag

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r : ℕ}

theorem sign_success (a : Sign r → Fin r → ℝ) (w : Sign r → ℝ)
    (h : ∀ s, (∑ t : Sign r, exp (signedSum (a s) t)) ≤ (2:ℝ)^r * exp (w s / 2))
    (hu : (∑ s : Sign r, exp (-w s / 2)) < 1) :
    ∃ t : Sign r, ∀ s, signedSum (a s) t ≤ w s := by
  classical
  by_contra! hfail
  let f : Sign r → Sign r → ℝ :=
    fun s t => exp (signedSum (a s) t - w s)
  have hlower (t : Sign r) : (1 : ℝ) ≤ ∑ s : Sign r, f s t := by
    obtain ⟨s, hs⟩ := hfail t
    calc
      (1 : ℝ) = exp 0 := Real.exp_zero.symm
      _ ≤ f s t := Real.exp_le_exp.mpr (sub_nonneg.mpr hs.le)
      _ ≤ ∑ u : Sign r, f u t :=
        Finset.single_le_sum (f := fun u => f u t)
          (fun u _ => (Real.exp_pos _).le) (Finset.mem_univ s)
  have hupper (s : Sign r) :
      (∑ t : Sign r, f s t) ≤ (2 : ℝ)^r * exp (-w s / 2) := by
    calc
      (∑ t : Sign r, f s t) =
          (∑ t : Sign r, exp (signedSum (a s) t)) * exp (-w s) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro t _
        simp only [f, sub_eq_add_neg, Real.exp_add]
      _ ≤ ((2 : ℝ)^r * exp (w s / 2)) * exp (-w s) :=
        mul_le_mul_of_nonneg_right (h s) (Real.exp_pos _).le
      _ = (2 : ℝ)^r * exp (-w s / 2) := by
        rw [mul_assoc, ← Real.exp_add,
          show w s / 2 + -w s = -w s / 2 by ring]
  have hcard : (∑ _t : Sign r, (1 : ℝ)) = (2 : ℝ)^r := by
    simp [Sign, Fintype.card_fun, Finset.sum_const, nsmul_eq_mul]
  apply (lt_irrefl ((2 : ℝ)^r))
  calc
    (2 : ℝ)^r = ∑ _t : Sign r, (1 : ℝ) := hcard.symm
    _ ≤ ∑ t : Sign r, ∑ s : Sign r, f s t :=
      Finset.sum_le_sum fun t _ => hlower t
    _ = ∑ s : Sign r, ∑ t : Sign r, f s t := by
      rw [Finset.sum_comm]
    _ ≤ ∑ s : Sign r, (2 : ℝ)^r * exp (-w s / 2) :=
      Finset.sum_le_sum fun s _ => hupper s
    _ = (2 : ℝ)^r * (∑ s : Sign r, exp (-w s / 2)) := by
      rw [Finset.mul_sum]
    _ < (2 : ℝ)^r * 1 := mul_lt_mul_of_pos_left hu (by positivity)
    _ = (2 : ℝ)^r := mul_one _

end Projection
