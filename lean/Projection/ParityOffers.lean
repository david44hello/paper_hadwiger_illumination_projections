-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerChromatic.Defs

public import Projection.Hamming
public import Projection.IntervalHull

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic

variable {n b : ℕ}

variable {V : Finset (Corner n)} {φ : Euc n ≃ᵃ[ℝ] Euc n} {B : Set (Euc n)}
    {code : vertSet B → Corner n}

theorem BinaryModel.injective (m : BinaryModel V φ B code) : Function.Injective code := by
  intro x y h
  apply Subtype.ext
  rw [← m.value x,← m.value y,h]

theorem model_of_vertices (hc : vertSet B = (fun x => φ (bits x)) '' (V : Set (Corner n))) :
    ∃ code, BinaryModel V φ B code := by
  have hex (p : vertSet B) : ∃ x ∈ V, φ (bits x) = p.val := by
    exact (Set.ext_iff.mp hc p.val).mp p.2
  choose code hcode hval using hex
  refine ⟨code,hcode,hval,?_⟩
  intro x hx
  have hp : φ (bits x) ∈ vertSet B := by
    rw [hc]
    exact ⟨x,hx,rfl⟩
  exact ⟨⟨_,hp⟩,bits_injective (φ.injective (hval ⟨_,hp⟩))⟩

theorem affine_half (e : Euc n ≃ᵃ[ℝ] Euc n) (x y : Euc n) :
    e (half x y) = half (e x) (e y) := by
  have he (z : Euc n) : e z = e.linear z + e 0 := by
    simpa [vadd_eq_add] using e.map_vadd' (0 : Euc n) z
  rw [he (half x y),he x,he y,half,half,map_smul,map_add]
  module

theorem model_half (m : BinaryModel V φ B code) {r t x y : vertSet B}
    (hs : bits (code r) + bits (code t) = bits (code x) + bits (code y)) :
    half r.val t.val = half x.val y.val := by
  rw [← m.value r,← m.value t,← m.value x,← m.value y,← affine_half,← affine_half,
    half,half,hs]

end Projection
