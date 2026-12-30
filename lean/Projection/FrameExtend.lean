-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Frames

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic
variable {n r k : ℕ}

private lemma interior_not_vertex (hr : 1 ≤ r) {C : Set (Eucl r)}
    (hC : IsConvexBody C) {a : Eucl r} (ha : a ∈ interior C) :
    a ∉ vertSet C := by
  letI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  intro hv
  have hf : a ∈ frontier C := hC.extremePoints_subset_frontier hv
  rw [hC.frontier_eq_sdiff] at hf
  exact hf.2 ha

theorem extend_vertices (hr : 1 ≤ r) {C : Set (Eucl r)}
    (hC : IsConvexBody C) (hp : IsPolytope C)
    {x y : Eucl r} (hx : x ∈ vertSet C) (hy : y ∈ vertSet C) (hne : x ≠ y)
    {S : Finset (Eucl r)} (hu : ∀ d ∈ S, ‖d‖ = 1)
    (h₁ : ∃ u ∈ S, Illuminates C u x) (h₂ : ∃ v ∈ S, Illuminates C v y) :
    ∃ L : Finset (Eucl r), S ⊆ L ∧ (∀ d ∈ L, ‖d‖ = 1) ∧
      L.card + 2 ≤ S.card + (vertSet C).ncard ∧ IlluminatesSet C L (frontier C) := by
  obtain ⟨a, ha⟩ := hC.interior_nonempty
  have hanv : a ∉ vertSet C := interior_not_vertex hr hC ha
  let f : Eucl r → Eucl r := fun z => ‖a - z‖⁻¹ • (a - z)
  have hf : ∀ z ∈ vertSet C, ‖f z‖ = 1 ∧ Illuminates C (f z) z := by
    intro z hz
    have haz : a ≠ z := by
      rintro rfl
      exact hanv hz
    have hsub : a - z ≠ 0 := sub_ne_zero.mpr haz
    have hpos : 0 < ‖a - z‖ := norm_pos_iff.mpr hsub
    dsimp only [f]
    constructor
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
          inv_mul_cancel₀ hpos.ne']
    · apply illuminates_smul_pos (inv_pos.mpr hpos)
      refine ⟨hsub, 1, zero_lt_one, ?_⟩
      rw [one_smul, add_comm, sub_add_cancel]
      exact ha
  have hfin : (vertSet C).Finite := hp.extremePoints_finite
  let V := hfin.toFinset
  have hV : ∀ z : Eucl r, z ∈ V ↔ z ∈ vertSet C := by
    intro z
    simp [V]
  have hcoe : (V : Set (Eucl r)) = vertSet C := Set.ext hV
  have hVcard : V.card = (vertSet C).ncard := by
    rw [← hcoe]
    simp
  have hxV : x ∈ V := (hV x).mpr hx
  have hyV : y ∈ V.erase x :=
    Finset.mem_erase.mpr ⟨hne.symm, (hV y).mpr hy⟩
  let W := (V.erase x).erase y
  have hW : ∀ z : Eucl r, z ∈ W ↔ z ≠ y ∧ z ≠ x ∧ z ∈ vertSet C := by
    intro z
    simp only [W, Finset.mem_erase, hV]
  have hWcard : W.card + 2 = (vertSet C).ncard := by
    change ((V.erase x).erase y).card + 1 + 1 = (vertSet C).ncard
    rw [Finset.card_erase_add_one hyV, Finset.card_erase_add_one hxV, hVcard]
  let L := S ∪ W.image f
  have hSL : S ⊆ L := by
    intro d hd
    exact Finset.mem_union.mpr (Or.inl hd)
  refine ⟨L, hSL, ?_, ?_, ?_⟩
  · intro d hd
    rcases Finset.mem_union.mp hd with hdS | hdW
    · exact hu d hdS
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hdW
      exact (hf z ((hW z).mp hz).2.2).1
  · have hcard : L.card ≤ S.card + (W.image f).card :=
      Finset.card_union_le S (W.image f)
    have himage : (W.image f).card ≤ W.card := Finset.card_image_le
    omega
  · have hext : IlluminatesSet C L (C.extremePoints ℝ) := by
      intro z hz
      by_cases hzx : z = x
      · subst z
        obtain ⟨u, huS, hux⟩ := h₁
        exact ⟨u, hSL huS, hux⟩
      by_cases hzy : z = y
      · subst z
        obtain ⟨v, hvS, hvy⟩ := h₂
        exact ⟨v, hSL hvS, hvy⟩
      have hzW : z ∈ W := (hW z).mpr ⟨hzy, hzx, hz⟩
      exact ⟨f z, Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem f hzW)),
        (hf z hz).2⟩
    intro z hz
    exact illuminates_of_illuminates_extremePoints hC hext z (hC.frontier_subset hz)

theorem two_vertices (hr : 1 ≤ r) {C : Set (Eucl r)}
    (hC : IsConvexBody C) (hp : IsPolytope C) :
    ∃ x ∈ vertSet C, ∃ y ∈ vertSet C, x ≠ y := by
  obtain ⟨a, ha⟩ := hC.interior_nonempty
  have hanv : a ∉ vertSet C := interior_not_vertex hr hC ha
  obtain ⟨p, q, hadj, _, _⟩ :=
    exists_edge_in_minExposedFace (n := r) (B := C) hC hp
      (interior_subset ha) hanv
  exact ⟨p.1, p.2, q.1, q.2, hadj.1⟩

end Projection
