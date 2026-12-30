-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.FinalCoordinates
public import Projection.ParityOffers
public import Projection.HalfFace
public import Projection.CoreTower

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic HadwigerChromatic.ThreeDim
variable {n : ℕ} {V : Finset (Corner n)} {B : Set (Euc n)}

private lemma gain_corner_parity (A : Corner n) :
    binParity (bits A) = parity A := by
  have h : (Finset.univ.filter fun i : Fin n => bits A i = 1) = A := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (if i ∈ A then (1 : ℝ) else 0) = 1 ↔ i ∈ A
    by_cases hi : i ∈ A <;> simp [hi]
  unfold binParity parity
  rw [h]

private lemma gain_unmark (hn : 1 ≤ n) (hB : IsConvexBody B)
    {z e : ℕ} (hs : StrongMidpointCover B z e) :
    ∃ b, b ≤ z + e ∧ StrongMidpointCover B 0 b := by
  let i : Fin n := ⟨0, hn⟩
  letI : Nontrivial (Euc n) := by
    refine ⟨⟨bits ({i} : Corner n), bits (∅ : Corner n), ?_⟩⟩
    intro h
    have he : ({i} : Corner n) = ∅ := bits_injective h
    simp at he
  obtain ⟨a, ha⟩ := hB.interior_nonempty
  have hfront (p : vertSet B) : p.val ∈ frontier B :=
    hB.extremePoints_subset_frontier p.property
  have hlight (p : vertSet B) : Illuminates B (a - p.val) p.val := by
    refine ⟨sub_ne_zero.mpr ?_, 1, one_pos, ?_⟩
    · intro he
      have hp := hfront p
      rw [hB.frontier_eq_sdiff] at hp
      apply hp.2
      rw [← he]
      exact ha
    · rw [one_smul, add_comm, sub_add_cancel]
      exact ha
  obtain ⟨Z, ec, ed, hZ, hc⟩ := hs
  let f : Fin (Z.card + e) ≃ (↥Z ⊕ Fin e) :=
    Fintype.equivOfCardEq (by simp)
  let c : (↥Z ⊕ Fin e) → Bool :=
    Sum.elim (fun p : ↥Z => !(binParity p.val.val)) ec
  let d : (↥Z ⊕ Fin e) → Euc n :=
    Sum.elim (fun p : ↥Z => a - p.val.val) ed
  refine ⟨Z.card + e, Nat.add_le_add_right hZ e, ∅,
    fun j => c (f j), fun j => d (f j), by simp, ?_⟩
  intro u w hne he
  rcases hc u w hne he with hsum | hrest
  · exact Or.inl hsum
  right
  right
  right
  suffices ∃ j : ↥Z ⊕ Fin e, c j = !(binParity u.val) ∧
      Illuminates B (d j) (half u.val w.val) by
    obtain ⟨j, hj⟩ := this
    obtain ⟨k, rfl⟩ := f.surjective j
    exact ⟨k, hj⟩
  obtain ⟨hm, hu, hw⟩ := half_in_face hB
    (hB.frontier_subset (hfront u)) (hB.frontier_subset (hfront w))
  rcases hrest with hmark | hmark | ⟨j, hj, hl⟩
  · refine ⟨Sum.inl ⟨u, hmark⟩, rfl, ?_⟩
    exact illuminates_of_minExposedFace hB (hfront u) hm hu (hlight u)
  · refine ⟨Sum.inl ⟨w, hmark⟩, ?_, ?_⟩
    · exact congrArg (fun b : Bool => !b) he.symm
    · exact illuminates_of_minExposedFace hB (hfront w) hm hw (hlight w)
  · exact ⟨Sum.inr j, hj, hl⟩

private lemma gain_translate (hv : vertSet B = bits '' (V : Set (Corner n)))
    {b : ℕ} (hs : StrongMidpointCover B 0 b) :
    ∃ (ec : Fin b → Bool) (ed : Fin b → Euc n),
      ParityOffers V (AffineEquiv.refl ℝ (Euc n)) B ec ed := by
  obtain ⟨Z, ec, ed, hZ, hc⟩ := hs
  have hempty : Z = ∅ := Finset.card_eq_zero.mp (by omega)
  subst Z
  refine ⟨ec, ed, ?_⟩
  intro x hx y hy hne he
  let u : vertSet B := ⟨bits x, by
    rw [hv]
    exact ⟨x, hx, rfl⟩⟩
  let w : vertSet B := ⟨bits y, by
    rw [hv]
    exact ⟨y, hy, rfl⟩⟩
  have hne' : u ≠ w := by
    intro h
    apply hne
    apply bits_injective
    exact congrArg Subtype.val h
  have he' : binParity u.val = binParity w.val :=
    (gain_corner_parity x).trans (he.trans (gain_corner_parity y).symm)
  rcases hc u w hne' he' with ⟨r, t, hr, ht, hsum⟩ | hu | hw | ⟨j, hj, hl⟩
  · left
    have hmem (p : Euc n) (hp : p ∈ vertSet B) :
        p ∈ bits '' (V : Set (Corner n)) := by
      rw [← hv]
      exact hp
    obtain ⟨R, hR, eR⟩ := hmem r.val r.property
    obtain ⟨T, hT, eT⟩ := hmem t.val t.property
    refine ⟨R, hR, T, hT, ?_, ?_, ?_⟩
    · rw [← gain_corner_parity R, eR, ← gain_corner_parity x]
      exact hr
    · rw [← gain_corner_parity T, eT, ← gain_corner_parity x]
      exact ht
    · rw [eR, eT]
      exact hsum
  · simp at hu
  · simp at hw
  · right
    refine ⟨j, ?_, hl⟩
    change ec j = !(binParity (bits x)) at hj
    rw [hj, gain_corner_parity x]
    cases parity x <;> decide

theorem offers_of_gain (hn : 1 ≤ n) (hB : IsConvexBody B)
    (hv : vertSet B = bits '' (V : Set (Corner n))) (hg : Gain B 1) :
    ∃ (b : ℕ) (ec : Fin b → Bool) (ed : Fin b → Euc n),
      ParityOffers V (AffineEquiv.refl ℝ (Euc n)) B ec ed ∧ 0 < slack B b := by
  obtain ⟨z, e, hs, hbudget⟩ := hg
  obtain ⟨b, hb, hc⟩ := gain_unmark hn hB hs
  obtain ⟨ec, ed, ho⟩ := gain_translate hv hc
  refine ⟨b, ec, ed, ho, ?_⟩
  unfold slack
  zify at hb hbudget
  omega

end Projection
