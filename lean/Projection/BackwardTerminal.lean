-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Backward
public import Projection.BackwardBase

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

theorem terminal_conditions {c T : ℝ} {R : ℝ → ℝ}
    (ht : T ∈ Ioo 0 (1/2)) (hp : 0 < peak c) (he : peak c = curve c T)
    (hR : R T = exp (budget c T)) :
    let W := fun _ : ℝ => 1 / peak c
    let s := 1 / peak c - 1 / (1-T)
    0 < s ∧ W T = R T * s ∧ surplus W T s = 1 ∧
      tailLog W T s = 2*(binEntropy T+c) := by
  dsimp only
  obtain ⟨hs, hw, hsur, hlog⟩ :=
    entropy_point (w := 1 / peak c) (s := 1 / peak c - 1 / (1-T))
      ht hp he rfl rfl
  have hT : 0 ≤ 1 - T := by linarith [ht.2]
  rw [← hR] at hw
  refine ⟨hs, hw, ?_, ?_⟩
  · simpa only [surplus, setIntegral_const, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal hT, smul_eq_mul] using hsur
  · simpa only [tailLog, setIntegral_const, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal hT, smul_eq_mul] using hlog

end Projection
