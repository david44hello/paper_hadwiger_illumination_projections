-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Backward
public import Projection.IntegralUniq
public import Projection.RootRegularity
public import Projection.BackwardTerminal
public import Projection.PhaseNumeric

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

namespace BackwardSolution

variable {c T : ℝ} {R s W : ℝ → ℝ}

theorem positive (h : BackwardSolution c T R s W) :
    ∀ x ∈ Ioc (0:ℝ) 1, 0 < W x := by
  have hleft (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) T) : 0 < W x := by
    have hr := h.root x ⟨hx.1,hx.2.trans_lt h.time.2⟩
    rw [h.factor x hx]
    exact mul_pos (zero_lt_one.trans hr.1) (h.pos x hx)
  intro x hx
  rcases le_total x T with h₁|h₂
  · exact hleft x ⟨hx.1,h₁⟩
  · rw [h.terminal x ⟨h₂,hx.2⟩, ← h.terminal T ⟨le_rfl, h₂.trans hx.2⟩]
    exact hleft T ⟨h.time.1,le_rfl⟩

theorem decreasing (h : BackwardSolution c T R s W) :
    StrictAntiOn s (Ioc 0 T) ∧ StrictAntiOn W (Ioc 0 T) := by
  have hroot (x) (hx : x ∈ Ioc 0 T) := h.root x ⟨hx.1,hx.2.trans_lt h.time.2⟩
  have hanti : StrictAntiOn R (Ioc 0 T) := by
    intro u hu v hv huv
    exact root_strict ⟨hu.1,hu.2.trans_lt h.time.2⟩ ⟨hv.1,hv.2.trans_lt h.time.2⟩ huv
      (hroot _ hu).1 (hroot _ hv).1 (hroot _ hu).2 (hroot _ hv).2
  exact profile_decreasing (by linarith [h.time.2]) h.weight h.pos
    (fun x hx => ⟨(hroot x hx).1,h.factor x hx⟩) hanti h.equation

theorem profile_on (h : BackwardSolution c T R s W) {a : ℝ} (ha : 0 < a) :
    ContinuousOn W (Icc a 1) ∧ ∀ x ∈ Icc a 1, 0 < W x :=
  ⟨h.weight.mono fun _ hx => ⟨ha.trans_le hx.1,hx.2⟩,
    fun _ hx => h.positive _ ⟨ha.trans_le hx.1,hx.2⟩⟩

end BackwardSolution

end Projection
