-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.MeanProject

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r : ℕ}

theorem codim_two (E F : Submodule ℝ (Eucl r)) :
    r - Module.finrank ℝ ↥(E ⊓ F) ≤
    (r - Module.finrank ℝ E) + (r - Module.finrank ℝ F) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq E F
  have hu := (E ⊔ F).finrank_le
  rw [show Module.finrank ℝ (Eucl r) = r by simp [Eucl]] at hu
  omega

theorem codim_many {ι : Type} (s : Finset ι) (E : ι → Submodule ℝ (Eucl r)) :
    r - Module.finrank ℝ ↥(⨅ i ∈ s, E i) ≤
      ∑ i ∈ s, (r - Module.finrank ℝ (E i)) := by
  induction s using Finset.induction_on with
  | empty =>
    have h : (⨅ i ∈ (∅ : Finset ι), E i) = ⊤ := by
      apply top_unique
      exact le_iInf fun i => le_iInf fun h => (Finset.notMem_empty i h).elim
    rw [h]
    simp [Eucl]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.iInf_insert]
    exact (codim_two _ _).trans (Nat.add_le_add_left ih _)

end Projection
