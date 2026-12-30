-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

theorem cancel_sector {x y X Y : ℝ} (hxy : x < y) (hs : y-x < Real.pi)
    (h : Real.sqrt 3 / 2 - (X * Real.cos ((x+y)/2) + Y * Real.sin ((x+y)/2)) <
      Real.cos ((y-x)/2))
    (hg : ∀ t ∈ Icc (0 : ℝ) (Real.pi/2),
      Real.sin t * (Real.cos t - Real.sqrt 3 / 2) ≤ (Real.pi/6 - t)/4) :
    y - x < Real.pi / 3 +
      4 * (X * (Real.sin y - Real.sin x) - Y * (Real.cos y - Real.cos x)) := by
  let m := (x + y) / 2
  let t := (y - x) / 2
  have ht0 : 0 < t := by
    dsimp [t]
    linarith
  have htpi : t < Real.pi / 2 := by
    dsimp [t]
    linarith
  have hsin : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_pos])
  have hmul := mul_lt_mul_of_pos_left h hsin
  have hbound := hg t ⟨ht0.le, htpi.le⟩
  have hy : m + t = y := by
    dsimp [m, t]
    ring
  have hx : m - t = x := by
    dsimp [m, t]
    ring
  have hsin_diff : Real.sin y - Real.sin x =
      2 * Real.cos m * Real.sin t := by
    calc
      Real.sin y - Real.sin x =
          Real.sin (m + t) - Real.sin (m - t) := by rw [hy, hx]
      _ = 2 * Real.cos m * Real.sin t := by
        rw [Real.sin_add, Real.sin_sub]
        ring
  have hcos_diff : Real.cos y - Real.cos x =
      -2 * Real.sin m * Real.sin t := by
    calc
      Real.cos y - Real.cos x =
          Real.cos (m + t) - Real.cos (m - t) := by rw [hy, hx]
      _ = -2 * Real.sin m * Real.sin t := by
        rw [Real.cos_add, Real.cos_sub]
        ring
  rw [hsin_diff, hcos_diff]
  dsimp [m, t]
  dsimp [t] at hmul hbound
  linarith only [hmul, hbound]

end Projection
