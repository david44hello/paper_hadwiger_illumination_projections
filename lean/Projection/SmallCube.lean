-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Independent
public import Projection.Four

@[expose] public section
noncomputable section

open Set Filter MeasureTheory HadwigerChromatic
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic.ThreeDim
variable {n : ℕ} {V : Finset (Corner n)} {B : Set (Euc n)}

theorem count_missing (V : Finset (Corner n)) : (missing V).card + V.card = 2^n := by
  rw [missing,Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)]
  simp [Corner, Fintype.card_finset]

theorem no_diagonal {V : Finset (Corner n)} (hM : (missing V).card ≤ 1) :
    Balanced V (fun _ _ => 1) := by
  intro w hw t ht
  have he := Finset.card_le_one.mp hM w hw t ht
  subst t
  left
  intro h
  simp [differing] at h

private theorem triple_balance (hn : 3 ≤ n) (hM : (missing V).card ≤ 2) :
    ∃ W : Weights n, Balanced V W := by
  let W : Weights n := fun w i =>
    if ∃ t ∈ missing V, i ∈ differing w t then 0 else 1
  refine ⟨W,?_⟩
  intro w hw t ht
  left
  intro h
  have hne : w ≠ t := by
    intro he; subst t; simp [differing] at h
  have hall : missing V = {w,t} := by
    refine (Finset.eq_of_subset_of_card_le (Finset.insert_subset hw (Finset.singleton_subset_iff.mpr ht)) ?_).symm
    simpa [hne] using hM
  have hzero : ∑ i ∈ differing w t, W w i = 0 := Finset.sum_eq_zero fun i hi =>
    if_pos (show ∃ s ∈ missing V, i ∈ differing w s from ⟨t,ht,hi⟩)
  have he : ∃ i : Fin n, i ∉ differing w t := by
    by_contra! hh
    have eq : differing w t = Finset.univ := Finset.eq_univ_of_forall hh
    rw [eq, Finset.card_univ, Fintype.card_fin] at h
    omega
  obtain ⟨i, hi⟩ := he
  have h₁ : W w i = 1 := by
    unfold W
    apply if_neg
    rintro ⟨s, hs, hdiff⟩
    rw [hall,Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl|rfl
    · simp [differing] at hdiff
    · exact hi hdiff
  have hle : W w i ≤ ∑ j, W w j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

private theorem matched_pair (hn : 1 ≤ n) (h : (missing V).card < V.card) :
    ∃ A ∈ V, ∃ C ∈ V, parity A ≠ parity C := by
  let i : Fin n := ⟨0,hn⟩
  let f : Corner n → Corner n := fun A => toggle A i
  have inv (A) : f (f A) = A := by
    ext j
    by_cases hj : j = i
    · subst j; simp [f,toggled_bit]
    · simp [f,other_bit hj]
  have hinj : Function.Injective f := Function.LeftInverse.injective (show Function.LeftInverse f f from inv)
  by_contra! hnopair
  have hsub : V.image f ⊆ missing V := by
    intro x hx
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hf => ?_⟩
    exact toggle_parity A i (hnopair A hA (f A) hf).symm
  have he := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj] at he
  exact h.not_ge he

private theorem mark_most (hn : 1 ≤ n) (hV : vertSet B = bits '' (V : Set (Corner n)))
    (hc : V.card ≤ (missing V).card + 2) :
    StrongMidpointCover B (missing V).card 0 := by
  have hfin : (vertSet B).Finite := by rw [hV]; exact V.finite_toSet.image _
  letI := hfin.fintype
  have hcard : Fintype.card (vertSet B) = V.card := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hV,
      Set.ncard_image_of_injective _ bits_injective, Set.ncard_coe_finset]
  by_cases h : V.card ≤ (missing V).card
  · refine ⟨Finset.univ, Fin.elim0, Fin.elim0, by simpa [hcard] using h, ?_⟩
    exact fun _ _ _ _ => Or.inr (Or.inl (Finset.mem_univ _))
  obtain ⟨A,hA,C,hC,hd⟩ := matched_pair hn (lt_of_not_ge h)
  let a : vertSet B := ⟨bits A,by rw [hV]; exact ⟨_,hA,rfl⟩⟩
  let b : vertSet B := ⟨bits C,by rw [hV]; exact ⟨_,hC,rfl⟩⟩
  have hdiff : binParity a.val ≠ binParity b.val := by
    change binParity (bits A) ≠ binParity (bits C)
    rwa [bits_parity, bits_parity]
  have hab : a ≠ b := fun e => hdiff (congrArg (fun v : vertSet B => binParity v.val) e)
  let Z := (Finset.univ.erase a).erase b
  have hcZ : Z.card ≤ (missing V).card := by
    rw [show Z = (Finset.univ.erase a).erase b from rfl,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm,Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,hcard]
    omega
  refine ⟨Z,Fin.elim0,Fin.elim0,hcZ,?_⟩
  intro x y hxy hpar
  by_cases hx : x ∈ Z
  · exact Or.inr (Or.inl hx)
  by_cases hy : y ∈ Z
  · exact Or.inr (Or.inr (Or.inl hy))
  simp only [Z,Finset.mem_erase,Finset.mem_univ,and_true] at hx hy
  grind

/-- The last cube in a deletion sequence. Missing vertices are independent.
At most one extra occurrence per missing vertex is required in total. -/
theorem terminal_lists (hn : 1 ≤ n) (hd : IndependentMissing V)
    (hB : IsConvexBody B) (hv : vertSet B = bits '' (V : Set (Corner n))) :
    ∃ z e, StrongMidpointCover B z e ∧ z + e ≤ (missing V).card := by
  by_cases hm : V.card ≤ (missing V).card + 2
  · exact ⟨_,_,mark_most hn hv hm, by omega⟩
  have hbal : ∃ W, Balanced V W := by
    have h := count_missing V
    rcases lt_trichotomy n 4 with hl|he|hg
    · by_cases hn' : n = 3
      · apply triple_balance hn'.ge
        subst n
        norm_num at h
        omega
      · refine ⟨_, no_diagonal ?_⟩
        have hle : 2^n ≤ (2:ℕ)^2 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    · subst n
      exact ⟨_, four_balanced V⟩
    · exact ⟨_, uniform_balanced hg V⟩
  obtain ⟨W,hW⟩ := hbal
  exact ⟨0,_,independent_lists hn hd hW hB hv,by omega⟩

end Projection
