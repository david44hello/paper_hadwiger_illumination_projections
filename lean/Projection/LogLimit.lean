-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.LogBound

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

theorem log_endpoint {R : ℝ → ℝ}
    (hr : ∀ t ∈ Ioo (0 : ℝ) (1/2), 1 < R t ∧ R t - 1 - log (R t) = 2 * log ((1-t)/t)) :
    Tendsto (fun q => q * log (R q)) (𝓝[>] 0) (𝓝 0) := by
  have hq : Tendsto (fun q : ℝ => q) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hn : Tendsto (fun q : ℝ => Real.negMulLog q) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def, Real.negMulLog] using
      (Real.continuous_negMulLog.tendsto (0 : ℝ)).comp hq
  have hu : Tendsto (fun q : ℝ => q * 2 + 4 * Real.negMulLog q)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (hq.mul_const (2 : ℝ)).add (hn.const_mul (4 : ℝ))
  have hi : ∀ᶠ q : ℝ in 𝓝[>] 0, q ∈ Ioo (0 : ℝ) (1/2) :=
    Ioo_mem_nhdsGT (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [hi] with q h
    exact mul_nonneg h.1.le (Real.log_nonneg (hr q h).1.le)
  · filter_upwards [hi] with q h
    have hl := Real.log_le_sub_one_of_pos (lt_trans zero_lt_one (hr q h).1)
    calc
      q * log (R q) ≤ q * (2 + 4 * (-log q)) :=
        mul_le_mul_of_nonneg_left (by linarith [R_log_bound hr h]) h.1.le
      _ = q * 2 + 4 * Real.negMulLog q := by
        unfold Real.negMulLog
        ring

end Projection
