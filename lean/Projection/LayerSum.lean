-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.DyadicLayers
public import Projection.FindSlice
public import Projection.BlockPlacement

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r q N k : ℕ} {A : Forms r} {P : Module.End ℝ (Eucl r)}

theorem window_double_sum (Y : ℕ → ℝ) (U : ℕ → ℝ) (Q : ℕ → ℕ)
    (W : ℕ → ℕ → ℝ) (hq : ∀ s < N, s+Q s ≤ N) :
    (∑ s ∈ Finset.range N, U s * ∑ i ∈ Finset.range (Q s), W s i * Y (s+i)) =
      ∑ t ∈ Finset.range N, Y t * (∑ s ∈ Finset.range N,
        if s ≤ t ∧ t < s + Q s then U s * W s (t-s) else 0) := by
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro s hs
  have hbound := hq s (Finset.mem_range.mp hs)
  trans ∑ t ∈ (Finset.range N).filter (fun t => s ≤ t ∧ t < s + Q s),
    Y t * (U s * W s (t-s))
  · refine Finset.sum_bij (fun i _ => s + i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_range] at hi
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    · intro i _ j _ hij
      exact Nat.add_left_cancel hij
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_range] at ht
      refine ⟨t - s, Finset.mem_range.mpr ?_, ?_⟩ <;> omega
    · intro i _
      rw [show s + i - s = i by omega]
      ring
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro t _
    split_ifs <;> simp

end Projection
