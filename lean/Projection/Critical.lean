-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Phase
public import Projection.PhaseNumeric

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

/-- Theorem 1.9(b), for the variational quantity V at every positive
admissible rate. The strict branch uses two complementary continuous tests. -/
theorem phase_transition {c : ℝ} (hc : 0 ≤ c) :
    c < critical c ∧ critical c < c + log 2 ∧
    (∀ b, critical c ≤ b → value c b = 1 - exp (-2*b)) ∧
    (∀ b, c ≤ b → 0 < b → b < critical c → 1 - exp (-2*b) < value c b) := by
  obtain ⟨hl, hu, he⟩ := critical_properties hc
  refine ⟨hl, hu, ?_, ?_⟩
  · intro b hb
    have h := (hc.trans_lt hl).trans_le hb
    apply (phase_criterion hc h).1
    rw [he]
    exact base_strict.monotone hb
  · intro b _ hb h
    apply (phase_criterion hc hb).2
    rw [he]
    exact base_strict h

end Projection
