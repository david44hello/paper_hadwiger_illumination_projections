-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Restriction

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

theorem minimum_mask {n : ℕ} {V : Finset (Corner n)} (hm : (missing V).Nonempty) :
    ∃ I, finalCoordinates V I := by
  obtain ⟨w, hw⟩ := hm
  unfold missing at hw
  have hwV : w ∉ V := (Finset.mem_sdiff.mp hw).2
  have hfull : projectsProperly V Finset.univ := by
    refine ⟨w, ?_⟩
    intro u hu
    by_contra h
    have he : u = w := by
      apply Finset.ext
      intro i
      by_contra hi
      exact h ⟨i, Finset.mem_univ i, hi⟩
    exact hwV (he ▸ hu)
  let masks : Finset (Corner n) := Finset.univ.filter (projectsProperly V)
  have hmem (J : Corner n) : J ∈ masks ↔ projectsProperly V J := by
    simp [masks]
  have hne : masks.Nonempty := ⟨Finset.univ, (hmem _).mpr hfull⟩
  obtain ⟨I, hI, hmin⟩ :=
    Finset.exists_min_image masks (fun J => J.card) hne
  refine ⟨I, (hmem I).mp hI, ?_⟩
  intro i hi hsmall
  have hle : I.card ≤ (I.erase i).card :=
    hmin (I.erase i) ((hmem _).mpr hsmall)
  exact (not_le_of_gt (Finset.card_erase_lt_of_mem hi)) hle

theorem mask_two {n : ℕ} {V : Finset (Corner n)}
    (hne : V.Nonempty) (h : ∀ i : Fin n, ∃ A ∈ V, ∃ B ∈ V, i ∈ A ∧ i ∉ B)
    {I : Corner n} (hp : projectsProperly V I) :
    2 ≤ I.card := by
  by_contra hlt
  have hle : I.card ≤ 1 := by omega
  obtain ⟨w, hw⟩ := hp
  obtain ⟨u, hu⟩ := hne
  obtain ⟨i, hi, _⟩ := hw u hu
  obtain ⟨A, hA, B, hB, hiA, hiB⟩ := h i
  have hmatch : ∃ v ∈ V, (i ∈ v ↔ i ∈ w) := by
    by_cases hiw : i ∈ w
    · exact ⟨A, hA, iff_of_true hiA hiw⟩
    · exact ⟨B, hB, iff_of_false hiB hiw⟩
  obtain ⟨v, hv, he⟩ := hmatch
  obtain ⟨j, hj, hjdiff⟩ := hw v hv
  have hij : i = j := Finset.card_le_one.mp hle i hi j hj
  subst j
  exact hjdiff he

end Projection
