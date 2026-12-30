-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.DyadicLayers

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r q N k : ℕ} {A : Forms r} {P : Module.End ℝ (Eucl r)}

theorem mesh_space (V : Submodule ℝ (Eucl r)) (hV : 0 < Module.finrank ℝ V) (hk : 1 ≤ k) :
    ∃ D, SphereMesh V k D := by
  obtain ⟨U, hcard, hunit, hnet⟩ := unitgrid_net hV hk
  let b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V :=
    stdOrthonormalBasis ℝ V
  let f : Eucl (Module.finrank ℝ V) → Eucl r :=
    fun z => (b.repr.symm z : Eucl r)
  have hcover : ∀ y ∈ V, ‖y‖ = 1 →
      ∃ x ∈ U.image f, ‖y - x‖ ≤ (k : ℝ)⁻¹ := by
    intro y hy hyn
    let v : V := ⟨y, hy⟩
    have hv : ‖b.repr v‖ = 1 := by
      rw [b.repr.norm_map]
      exact hyn
    obtain ⟨z, hz, hdist⟩ := hnet (b.repr v) hv
    refine ⟨f z, Finset.mem_image.mpr ⟨z, hz, rfl⟩, ?_⟩
    change ‖v - b.repr.symm z‖ ≤ (k : ℝ)⁻¹
    have heq := b.repr.symm.norm_map (b.repr v - z)
    rw [map_sub, b.repr.symm_apply_apply] at heq
    exact heq.le.trans hdist
  refine ⟨U.image f, ?_⟩
  unfold SphereMesh
  refine ⟨?_, Finset.card_image_le.trans hcard, ?_, hcover⟩
  · let i : Fin (Module.finrank ℝ V) := ⟨0, hV⟩
    obtain ⟨x, hx, _⟩ :=
      hcover (b i : Eucl r) (b i).property (b.orthonormal.1 i)
    exact ⟨x, hx⟩
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨(b.repr.symm z).property, ?_⟩
    change ‖b.repr.symm z‖ = 1
    exact (b.repr.symm.norm_map z).trans (hunit z hz)

end Projection
