-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Envelope
public import Projection.PrimalDual

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

theorem envelope_point {w s u : ℝ} (hw : 0 < w) (hs : 0 < s) (hu : 0 < u) :
    integrand w u ≤ max (log (w/s)) 0 - max (w-s) 0 / u := by
  obtain ⟨hz, hmul, hf⟩ :=
    optimal_test (W := fun _ : ℝ => w) (x := 0) hw hs
  have h := (clipping hw hu hz).1
  rw [hmul, hf] at h
  unfold integrand
  field_simp
  linarith only [h]

theorem integrand_continuous {w u : ℝ} (hw : 0 < w) (hu : 0 < u) :
    ContinuousAt (fun p : ℝ × ℝ => integrand p.1 p.2) (w,u) := by
  have h₁ : ContinuousAt (fun p : ℝ × ℝ => p.1) (w,u) :=
    continuous_fst.continuousAt
  have h₂ : ContinuousAt (fun p : ℝ × ℝ => p.2) (w,u) :=
    continuous_snd.continuousAt
  have h₀ : ContinuousAt (fun _ : ℝ × ℝ => (0 : ℝ)) (w,u) :=
    continuousAt_const
  have hlog : ContinuousAt (fun p : ℝ × ℝ => log (p.1 / p.2)) (w,u) :=
    (h₁.div h₂ hu.ne').log (div_pos hw hu).ne'
  unfold integrand
  exact (hlog.max h₀).sub (((h₁.sub h₂).max h₀).div h₂ hu.ne')

end Projection
