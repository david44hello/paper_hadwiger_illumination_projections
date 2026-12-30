-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.FinalCoordinates
public import Projection.ParityOffers

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic HadwigerChromatic.ThreeDim
variable {n : ℕ} {V : Finset (Corner n)} {B : Set (Euc n)}

private lemma permute_light (L : Euc n ≃ᵃ[ℝ] Euc n)
    {u x : Euc n} (h : Illuminates (L '' B) u (L x)) :
    Illuminates B (L.symm.linear u) x := by
  obtain ⟨hu, t, ht, hstep⟩ := h
  refine ⟨?_, t, ht, ?_⟩
  · intro hzero
    apply hu
    apply L.symm.linear.injective
    rw [map_zero]
    exact hzero
  · have hsub : L ⁻¹' interior (L '' B) ⊆ B := by
      intro y hy
      change L y ∈ interior (L '' B) at hy
      obtain ⟨a, ha, he⟩ := interior_subset hy
      rwa [← L.injective he]
    have hop : IsOpen (L ⁻¹' interior (L '' B)) :=
      isOpen_interior.preimage L.continuous_of_finiteDimensional
    have hmove : L.symm (L x + t • u) = x + t • L.symm.linear u := by
      rw [add_comm (L x)]
      change L.symm.toAffineMap ((t • u) +ᵥ L x) = _
      rw [AffineMap.map_vadd]
      change L.symm.linear (t • u) + L.symm (L x) = _
      rw [map_smul, L.symm_apply_apply, add_comm]
    rw [← hmove]
    refine interior_maximal hsub hop ?_
    change L (L.symm (L x + t • u)) ∈ interior (L '' B)
    rwa [L.apply_symm_apply]

private lemma permute_sum (L : Euc n ≃ᵃ[ℝ] Euc n)
    {r s u w : Euc n} (h : L r + L s = L u + L w) :
    r + s = u + w := by
  have hm : half r s = half u w := by
    apply L.injective
    rw [affine_half, affine_half]
    unfold half
    rw [h]
  have h₂ := congrArg (fun x : Euc n => (2 : ℝ) • x) hm
  simpa only [half, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    one_smul] using h₂

private lemma permute_parity (e : Equiv.Perm (Fin n))
    (hv : vertSet B = bits '' (V : Set (Corner n)))
    (L : Euc n ≃ᵃ[ℝ] Euc n)
    (hL : ∀ A : Corner n, L (bits A) = bits (A.map e.symm.toEmbedding))
    (p : vertSet B) :
    binParity (L p.1) = binParity p.1 := by
  have hp : p.1 ∈ bits '' (V : Set (Corner n)) := by
    rw [← hv]
    exact p.2
  obtain ⟨A, _, ha⟩ := hp
  rw [← ha, hL, bits_parity, bits_parity]
  simp only [parity, Finset.card_map]

theorem permute_gain {g : ℕ} (e : Equiv.Perm (Fin n))
    (hv : vertSet B = bits '' (V : Set (Corner n)))
    (L : Euc n ≃ᵃ[ℝ] Euc n)
    (hL : ∀ A : Corner n, L (bits A) = bits (A.map e.symm.toEmbedding))
    (hg : Gain (L '' B) g) : Gain B g := by
  let f : vertSet B → vertSet (L '' B) := fun p =>
    ⟨L p.1, by
      rw [affine_vertex_set']
      exact ⟨p.1, p.2, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro p q hpq
      apply Subtype.ext
      apply L.injective
      exact congrArg Subtype.val hpq
    · intro q
      have hq : q.1 ∈ L '' vertSet B := by
        rw [← affine_vertex_set']
        exact q.2
      obtain ⟨x, hx, he⟩ := hq
      exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  let F : vertSet B ≃ vertSet (L '' B) := Equiv.ofBijective f hf
  have hval (p : vertSet B) : (F p).1 = L p.1 := rfl
  have hpar (p : vertSet B) : binParity (F p).1 = binParity p.1 := by
    rw [hval]
    exact permute_parity e hv L hL p
  have hcard : (vertSet (L '' B)).ncard = (vertSet B).ncard := by
    simpa using Nat.card_congr F.symm
  obtain ⟨z, k, ⟨Z, c, d, hz, hcover⟩, hbound⟩ := hg
  rw [hcard] at hbound
  refine ⟨z, k, ?_, hbound⟩
  refine ⟨Z.image F.symm, c, fun j => L.symm.linear (d j),
    Finset.card_image_le.trans hz, ?_⟩
  intro u w huw hp
  have hne : F u ≠ F w := fun h => huw (F.injective h)
  have hpeq : binParity (F u).1 = binParity (F w).1 :=
    (hpar u).trans (hp.trans (hpar w).symm)
  rcases hcover (F u) (F w) hne hpeq with
      ⟨r, s, hr, hs, hsum⟩ | hu | hw | ⟨j, hc, hj⟩
  · obtain ⟨a, rfl⟩ := F.surjective r
    obtain ⟨b, rfl⟩ := F.surjective s
    refine Or.inl ⟨a, b, ?_, ?_, ?_⟩
    · simpa only [hpar] using hr
    · simpa only [hpar] using hs
    · apply permute_sum L
      simpa only [hval] using hsum
  · exact Or.inr (Or.inl
      (Finset.mem_image.mpr ⟨F u, hu, F.symm_apply_apply u⟩))
  · exact Or.inr (Or.inr (Or.inl
      (Finset.mem_image.mpr ⟨F w, hw, F.symm_apply_apply w⟩)))
  · refine Or.inr (Or.inr (Or.inr ⟨j, ?_, ?_⟩))
    · simpa only [hpar] using hc
    · change Illuminates B (L.symm.linear (d j)) (half u.1 w.1)
      apply permute_light L
      rw [affine_half]
      exact hj

end Projection
