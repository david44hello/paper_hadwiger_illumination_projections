-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.DyadicLayers

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r q N k : ℕ} {A : Forms r} {P : Module.End ℝ (Eucl r)}

private lemma cutoff_succ (i : ℕ) :
    cutoff (i+1) = cutoff i * (16/25 : ℝ) := by
  unfold cutoff decay
  rw [pow_succ (4/5 : ℝ) i]
  ring

theorem layer_cost (t : ℕ) :
    (∑ j ∈ Finset.range (t+1), (2:ℝ)^j / cutoff (t-j)) ≤ 256 * 2^t := by
  induction t with
  | zero =>
    norm_num [cutoff, decay]
  | succ t ih =>
    have hsum :
        (∑ j ∈ Finset.range (t+1), (2:ℝ)^j / cutoff (t+1-j)) =
          (25/16 : ℝ) * (∑ j ∈ Finset.range (t+1), (2:ℝ)^j / cutoff (t-j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [show t + 1 - j = t - j + 1 by omega, cutoff_succ]
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      ring
    change (∑ j ∈ Finset.range (t+1+1), (2:ℝ)^j / cutoff (t+1-j)) ≤
      256 * 2^(t+1)
    rw [Finset.sum_range_succ, hsum, Nat.sub_self,
      show cutoff 0 = 1/8 by norm_num [cutoff, decay], pow_succ (2:ℝ) t]
    linarith only [ih, show (0:ℝ) ≤ 2^t by positivity]

end Projection
