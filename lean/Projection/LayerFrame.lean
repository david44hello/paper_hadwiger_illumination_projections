-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.WindowTarget

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r N : ℕ} {A : Forms r}

structure LayerFrame (A : Forms r) (N : ℕ) where
  e : ℕ → OrthonormalBasis (Fin r) ℝ (Eucl r)
  w : ℕ → Fin r → ℝ
  F : Submodule ℝ (Eucl r)
  E : ℕ → Submodule ℝ (Eucl r)
  axes : StageAxes A N e w
  rank : Module.finrank ℝ F = 256
  dims : ∀ j < N, 0 < Module.finrank ℝ (E j) ∧ Module.finrank ℝ (E j) ≤ 768 * 2^j
  low : ∀ j < N, E j ≤ layerSpace e w j
  perp : PerpLayers E N
  energy : ∀ y : Eucl r, ‖y‖^2 =
    ‖F.starProjection y‖^2 + ∑ j ∈ Finset.range N, ‖(E j).starProjection y‖^2

theorem build_frame (A : Forms r) (hn : 0 < N) (hr : 256 * 2^N ≤ r) (hr' : r < 512 * 2^N) :
    Nonempty (LayerFrame A N) := by
  obtain ⟨e,w,hs⟩ := stage_axes A (show 2^N ≤ r by omega)
  obtain ⟨F,E,hF,_,ho,hE,henergy⟩ :=
    split_layers hr (room_for_layer hs) slice_energy N le_rfl hn ⊤ (by simp [remainingRank,Eucl])
  refine ⟨e,w,F,E,hs,hF,?_,fun j hj => (hE j hj).2.1,ho,?_⟩
  · intro j hj
    rw [(hE j hj).2.2]
    exact (layer_dimension hn hr hr').1 j hj
  · intro y
    have h := henergy y
    rw [Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_top : y ∈
      (⊤ : Submodule ℝ (Eucl r)))] at h
    exact h

theorem LayerFrame.band (L : LayerFrame A N) {s j : ℕ} (hs : s ≤ j) (hj : j < N) :
    L.E j ≤ LowBand (L.e s) (L.w s) (cutoff (j-s)) :=
  (L.low j hj).trans (iInf₂_le s (Finset.mem_range.mpr (Nat.lt_succ_of_le hs)))

end Projection
