-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Sampling

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r h B : ℕ} {A : Forms r} {m : Eucl r} {δ : ℝ}

private lemma pick_signIndex_injective :
    Function.Injective (signIndex (r := r)) := by
  intro s t hst
  ext i
  have hi : signIndex s i = true ↔ signIndex t i = true := by
    rw [hst]
  simpa [signIndex] using hi

private lemma pick_fresh_sign (C : Finset (Finset (Fin r)))
    (S : Finset (Sign r × Eucl r)) (hc : 2 * S.card < C.card) :
    ∃ t ∈ C, ∀ x ∈ S, signIndex t ≠ x.1 ∧ signIndex t ≠ opposite x.1 := by
  let D : Finset (Sign r) :=
    S.image (fun x => x.1) ∪ S.image (fun x => opposite x.1)
  have hD : D.card ≤ 2 * S.card := by
    dsimp only [D]
    rw [two_mul]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  have hex : ∃ t ∈ C, signIndex t ∉ D := by
    by_contra hn
    have hsub : C.image signIndex ⊆ D := by
      intro s hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      by_contra hd
      exact hn ⟨t, ht, hd⟩
    have hle := (Finset.card_le_card hsub).trans hD
    rw [Finset.card_image_of_injective _ pick_signIndex_injective] at hle
    exact (not_le_of_gt hc) hle
  obtain ⟨t, ht, hd⟩ := hex
  refine ⟨t, ht, ?_⟩
  intro x hx
  constructor
  · intro heq
    apply hd
    exact Finset.mem_union.mpr
      (Or.inl (Finset.mem_image.mpr ⟨x, hx, heq.symm⟩))
  · intro heq
    apply hd
    exact Finset.mem_union.mpr
      (Or.inr (Finset.mem_image.mpr ⟨x, hx, heq.symm⟩))

private lemma pick_normalized_norm {v : Eucl r} (hv : 0 < ‖v‖) :
    ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv),
    inv_mul_cancel₀ hv.ne']

private lemma pick_direction (A : Forms r) (hr : 1 ≤ r) (e : Eucl r) :
    ∃ y : Eucl r, ‖y‖ = 1 ∧ ‖e‖ • y = e := by
  by_cases he : e = 0
  · obtain ⟨b, _⟩ := adapted A
    let i : Fin r := ⟨0, hr⟩
    exact ⟨b i, b.orthonormal.1 i, by simp [he]⟩
  · have hp : 0 < ‖e‖ := norm_pos_iff.mpr he
    refine ⟨‖e‖⁻¹ • e, pick_normalized_norm hp, ?_⟩
    rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]

private lemma pick_normalized_cell (hr : 1 ≤ r)
    (t : Finset (Fin r)) (v : Eucl r)
    (hs : ∀ i ∈ (Finset.univ : Finset (Fin r)),
      if i ∈ t then 0 < A v i else A v i < 0) :
    0 < ‖v‖ ∧ InCell A (signIndex t) (‖v‖⁻¹ • v) := by
  have hv0 : v ≠ 0 := by
    intro hv
    have hi := hs ⟨0, hr⟩ (Finset.mem_univ _)
    simp [hv] at hi
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  refine ⟨hp, pick_normalized_norm hp, ?_⟩
  intro i
  have hi := hs i (Finset.mem_univ i)
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hit : i ∈ t
  · rw [if_pos hit] at hi
    simpa [signIndex, hit] using mul_pos (inv_pos.mpr hp) hi
  · rw [if_neg hit] at hi
    simpa [signIndex, hit] using mul_neg_of_pos_of_neg (inv_pos.mpr hp) hi

private lemma pick_gain {e y v : Eucl r} (hey : ‖e‖ • y = e)
    (hg : ⟪y,m⟫ - δ < ⟪y,v⟫) :
    ⟪e,m⟫ - δ * ‖e‖ ≤ ⟪e,v⟫ := by
  calc
    ⟪e,m⟫ - δ * ‖e‖ = ⟪‖e‖ • y,m⟫ - δ * ‖e‖ := by rw [hey]
    _ = ‖e‖ * (⟪y,m⟫ - δ) := by
      rw [real_inner_smul_left, mul_sub, mul_comm δ]
    _ ≤ ‖e‖ * ⟪y,v⟫ := mul_le_mul_of_nonneg_left hg.le (norm_nonneg e)
    _ = ⟪e,v⟫ := by rw [← real_inner_smul_left, hey]

theorem pick_region (hr : 1 ≤ r) (hδ : 0 < δ) (hm : ManyCells A m δ B)
    (S : Finset (Sign r × Eucl r)) (hb : 2*S.card < B) (e : Eucl r) :
    ∃ s : Sign r, ∃ v : Eucl r, 0 < ‖v‖ ∧ ‖v‖ < 1 ∧
      InCell A s (‖v‖⁻¹ • v) ∧ (∀ x ∈ S, s ≠ x.1 ∧ s ≠ opposite x.1) ∧
      ⟪e,m⟫ - δ * ‖e‖ ≤ ⟪e,v⟫ := by
  obtain ⟨y, hy, hey⟩ := pick_direction A hr e
  obtain ⟨t, ht, hfresh⟩ := pick_fresh_sign
    (openCells A (goodRegion m y δ) Finset.univ ∅) S
    (lt_of_lt_of_le hb (hm y hy))
  simp only [openCells, Finset.mem_filter, goodRegion, Set.mem_setOf_eq] at ht
  obtain ⟨_, v, ⟨hv, hg⟩, _, hs⟩ := ht
  obtain ⟨hp, hcell⟩ := pick_normalized_cell hr t v hs
  exact ⟨signIndex t, v, hp, hv, hcell, hfresh, pick_gain hey hg⟩

end Projection
