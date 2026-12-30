-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.SectionCount
public import Projection.RegionConvex
public import Projection.PickRegion
public import Projection.RayInsert
public import Projection.SampleAverage
public import Projection.SampleCombine

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r h B : ℕ} {A : Forms r} {m : Eucl r} {δ : ℝ}

def sampleMean {r : ℕ} (h : ℕ) (v : Finset (Fin r) → Eucl r) :=
  let F := Finset.powersetCard h (Finset.univ : Finset (Fin r))
  (F.card:ℝ)⁻¹ • ∑ s ∈ F, v s

theorem many_cells {u : Eucl r} (hu : ‖u‖ ≤ 1) (hh : h ≤ r)
    (v : Finset (Fin r) → Eucl r) (hv : goodCut A u h v)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hB : (B:ℝ) ≤ δ / 2 * (Nat.choose r h : ℝ)) :
    ‖sampleMean h v‖ ≤ 1 ∧ ManyCells A (sampleMean h v) δ B := by
  obtain ⟨hn,havg⟩ := sample_average hu hh v hv hδ hδ'
  refine ⟨hn, fun y hy => ?_⟩
  obtain ⟨ho,hc⟩ := region_open (sampleMean h v) y δ
  rw [orthant_count A ho hc]
  have hab := hB.trans (havg y hy)
  apply le_trans (Nat.cast_le.mp hab)
  apply Finset.card_le_card
  intro s hs
  obtain ⟨hS,hg⟩ := Finset.mem_filter.mp hs
  obtain ⟨hz,hnorm⟩ := hv s hS
  obtain ⟨z,hmem,hcut⟩ := region_cut hz (hnorm.trans hu) hg
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
    z,hmem,by simpa using hcut⟩

end Projection
