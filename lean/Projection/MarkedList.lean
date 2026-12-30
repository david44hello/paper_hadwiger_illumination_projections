-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.IntervalHull

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic

variable {n : ℕ} {P : Euc (n+1) →ₗ[ℝ] Euc n}
    {Q : Set (Euc (n+1))} {B : Set (Euc n)}

theorem pack_lists {m : ℕ} {K : Set (Euc m)} (hK : IsPolytope K)
    {ι : Type} (L : Finset ι) (co : ι → Bool) (d : ι → Euc m)
    (slot : vertSet K → ι) (hinj : Function.Injective slot)
    (hslot : ∀ x, slot x ∈ L) (hv : ∀ x : vertSet K, Illuminates K (d (slot x)) x.val)
    (hc : ∀ x ∈ K \ vertSet K, ∀ c : Bool, ∃ i ∈ L, co i = c ∧ Illuminates K (d i) x) :
    ∃ b : ℕ, HasTwoListBaseCover K b ∧ (vertSet K).ncard + b = L.card := by
  letI : Fintype (vertSet K) := hK.extremePoints_finite.fintype
  let used := Finset.univ.image slot
  let extras := L \ used
  let e : ↥extras ≃ Fin extras.card := extras.equivFin
  refine ⟨extras.card, ?_, ?_⟩
  · refine ⟨fun p => co (slot p), fun p => d (slot p),
      fun j => co (e.symm j).val, fun j => d (e.symm j).val, hv, ?_⟩
    intro x hx c
    obtain ⟨i, hi, hco, hd⟩ := hc x hx c
    by_cases hu : i ∈ used
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hu
      exact Or.inl ⟨p, hco, hd⟩
    · let j : ↥extras := ⟨i, Finset.mem_sdiff.mpr ⟨hi, hu⟩⟩
      right
      refine ⟨e j, ?_⟩
      change co (e.symm (e j)).val = c ∧
        Illuminates K (d (e.symm (e j)).val) x
      rw [e.symm_apply_apply]
      exact ⟨hco, hd⟩
  · have hsub : used ⊆ L := by
      intro i hi
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hi
      exact hslot p
    have hcard : used.card = (vertSet K).ncard := by
      unfold used
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
      first
      | rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      | simp [Set.ncard, Set.encard]
    rw [← hcard]
    change used.card + (L \ used).card = L.card
    rw [Finset.card_sdiff_of_subset hsub]
    exact Nat.add_sub_of_le (Finset.card_le_card hsub)

end Projection
