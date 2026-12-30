-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.ParityOffers
public import Projection.FinalCoordinates

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic HadwigerChromatic.ThreeDim
variable {n : ℕ} {V : Finset (Corner n)} {B : Set (Euc n)}

private lemma offers_map_add (e : Euc n ≃ᵃ[ℝ] Euc n) (x v : Euc n) :
    e (x + v) = e x + e.linear v := by
  rw [add_comm x v, add_comm (e x)]
  exact e.map_vadd x v

private lemma offers_affine_light (e : Euc n ≃ᵃ[ℝ] Euc n)
    {u x : Euc n} (h : Illuminates B u x) :
    Illuminates (e '' B) (e.linear u) (e x) := by
  obtain ⟨hu, s, hs, hx⟩ := h
  have hc : Continuous (e.symm : Euc n → Euc n) := by
    have he : (e.symm : Euc n → Euc n) =
        fun y => e.symm 0 + e.symm.linear y := by
      funext y
      simpa only [zero_add] using offers_map_add e.symm 0 y
    rw [he]
    exact continuous_const.add e.symm.linear.toLinearMap.continuous_of_finiteDimensional
  refine ⟨?_, s, hs, ?_⟩
  · intro hz
    exact hu (e.linear.injective (hz.trans (map_zero e.linear).symm))
  · rw [← map_smul e.linear, ← offers_map_add]
    have hsub : e.symm ⁻¹' interior B ⊆ e '' B := by
      intro y hy
      exact ⟨e.symm y, interior_subset (show e.symm y ∈ interior B from hy),
        e.apply_symm_apply y⟩
    have hmem : e (x + s • u) ∈ e.symm ⁻¹' interior B := by
      change e.symm (e (x + s • u)) ∈ interior B
      rw [e.symm_apply_apply]
      exact hx
    exact interior_maximal hsub (isOpen_interior.preimage hc) hmem

theorem offers_affine {b : ℕ} {ec : Fin b → Bool} {ed : Fin b → Euc n}
    (h : ParityOffers V (AffineEquiv.refl ℝ (Euc n)) B ec ed)
    (hs : 0 < slack B b) (φ : Euc n ≃ᵃ[ℝ] Euc n) :
    ParityOffers V φ (φ '' B) ec (fun j => φ.linear (ed j)) ∧ 0 < slack (φ '' B) b := by
  constructor
  · intro x hx y hy hne hp
    rcases h x hx y hy hne hp with hpair | ⟨i, hi, hlight⟩
    · exact Or.inl hpair
    · right
      refine ⟨i, hi, ?_⟩
      rw [← affine_half φ (bits x) (bits y)]
      exact offers_affine_light φ (x := half (bits x) (bits y)) hlight
  · have hc : (φ '' vertSet B).ncard = (vertSet B).ncard := by
      apply Set.ncard_image_of_injective
      exact φ.injective
    unfold slack at hs ⊢
    rw [affine_vertex_set' φ B, hc]
    exact hs

end Projection
