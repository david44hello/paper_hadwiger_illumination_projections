-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Frames
public import Projection.FiniteBound
public import Projection.Lower

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic
variable {n r k : ℕ}

theorem block_frame (hr : 4 ≤ r) : FrameBound r (2^(r-1)) (√(Ablock r))⁻¹ := by
  intro t ht
  let A : Forms r := by
    first
    | exact (EuclideanSpace.equiv _ _).toLinearEquiv
    | exact EuclideanSpace.equiv _ _
  obtain ⟨v, L, hv, hcard, hopp, hsup⟩ :=
    finite_prescription hr A _ (sub_pos.mpr ht)
  rw [sub_sub_cancel] at hsup
  have hD : Supports (↑(L.image v) : Set (Eucl r)) t := by
    rw [Finset.coe_image]
    exact hsup
  refine ⟨L.image v, ?_, le_trans Finset.card_image_le hcard, ?_, ?_, hD⟩
  · let i : Fin r := ⟨0, by omega⟩
    let e : OrthonormalBasis (Fin r) ℝ (Eucl r) := EuclideanSpace.basisFun _ _
    obtain ⟨u, hu, _⟩ := hD (e i) (e.orthonormal.1 i)
    exact ⟨u, hu⟩
  · intro d hd
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hd
    exact (hv.1 s).1
  · intro d hd
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hd
    exact Finset.mem_image.mpr ⟨opposite s, hopp s hs, hv.2 rfl s⟩

theorem block_nonsymmetric (hr : 4 ≤ r) : (√(Ablock r))⁻¹ ≤ single false r := by
  have hr0 : 0 < r := by omega
  apply le_single_of_placements hr0
  intro A ε hε
  obtain ⟨v, L, hv, _, _, hsup⟩ := finite_prescription hr A ε hε
  refine ⟨v, relax hv false, ?_⟩
  intro y hy
  obtain ⟨u, ⟨s, _, hsu⟩, hu⟩ := hsup y hy
  exact ⟨u, ⟨s, hsu⟩, hu⟩

end Projection
