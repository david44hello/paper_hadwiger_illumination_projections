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

theorem block_card {B : Finset (Eucl q)} {D : Fin q → Finset (Eucl r)} :
    ∃ U : Finset (Eucl r), U.card ≤ B.card * ∏ i, (D i).card ∧
      ∀ x, x ∈ U ↔ ∃ b ∈ B, ∃ d : Fin q → Eucl r, (∀ i, d i ∈ D i) ∧ blockVector b d = x := by
  classical
  refine ⟨(B ×ˢ Fintype.piFinset D).image (fun p => blockVector p.1 p.2), ?_, ?_⟩
  · apply le_trans Finset.card_image_le
    rw [Finset.card_product, Fintype.card_piFinset]
  · intro x
    simp only [Finset.mem_image, Finset.mem_product, Fintype.mem_piFinset]
    constructor
    · rintro ⟨⟨b, d⟩, ⟨hb, hd⟩, hx⟩
      exact ⟨b, hb, d, hd, hx⟩
    · rintro ⟨b, hb, d, hd, hx⟩
      exact ⟨(b, d), ⟨hb, hd⟩, hx⟩

end Projection
