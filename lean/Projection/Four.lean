-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Weights

@[expose] public section
noncomputable section

open Set Filter MeasureTheory HadwigerChromatic
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

/-- Opposite sides of each partition of four coordinates receive
complementary weights. The total is sixteen. -/
def weights4 (a b c : Bool) : Fin 4 → ℕ :=
  if a = c then
    if a = b then ![1,5,5,5] else ![5,1,5,5]
  else
    if a = b then ![3,7,3,3] else ![7,3,3,3]

def squareWeights : Weights 4 := fun w =>
  weights4 (decide (0 ∈ w)) (decide (1 ∈ w)) (decide (2 ∈ w))

private def sel (a b : Bool) (m : ℕ) := if a = b then 0 else m

private def wsum (a b c d e f g h : Bool) (v : Fin 4 → ℕ) :=
  sel a e (v 0) + (sel b f (v 1) + (sel c g (v 2) + sel d h (v 3)))

private def cheap (a b c d e f g h : Bool) : Prop :=
  wsum a b c d e f g h (fun _ => 1) = 2 →
    2 * wsum a b c d e f g h (weights4 a b c) <
      weights4 a b c 0 + (weights4 a b c 1 + (weights4 a b c 2 + weights4 a b c 3))

private instance (a b c d e f g h : Bool) : Decidable (cheap a b c d e f g h) := by
  unfold cheap; infer_instance

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem choose_end : ∀ a b c d e f g h : Bool,
    cheap a b c d e f g h ∨ cheap e f g h a b c d := by
  decide

private theorem cost_eq (w t : Corner 4) (v : Fin 4 → ℕ) :
    (∑ i ∈ differing w t, v i) =
    wsum (decide (0 ∈ w)) (decide (1 ∈ w)) (decide (2 ∈ w)) (decide (3 ∈ w))
      (decide (0 ∈ t)) (decide (1 ∈ t)) (decide (2 ∈ t)) (decide (3 ∈ t)) v := by
  rw [differing,Finset.sum_filter]
  simp [Fin.sum_univ_succ,wsum,sel,ite_not]

private theorem light_iff (w t : Corner 4) :
    lightEnd squareWeights w t ↔
    cheap (decide (0 ∈ w)) (decide (1 ∈ w)) (decide (2 ∈ w)) (decide (3 ∈ w))
      (decide (0 ∈ t)) (decide (1 ∈ t)) (decide (2 ∈ t)) (decide (3 ∈ t)) := by
  unfold cheap lightEnd
  rw [← cost_eq w t (fun _ => 1), ← cost_eq w t]
  simp [squareWeights, Fin.sum_univ_succ]

theorem four_balanced (V : Finset (Corner 4)) : Balanced V squareWeights := by
  intro w _ t _
  rw [light_iff, light_iff]
  exact choose_end _ _ _ _ _ _ _ _

end Projection
