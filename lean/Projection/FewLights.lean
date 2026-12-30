-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.DyadicLayers
public import Projection.FindSlice
public import Projection.BlockPlacement

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r q N k : ℕ} {A : Forms r} {P : Module.End ℝ (Eucl r)}

private lemma few_opposite_twice (s : Sign r) :
    opposite (opposite s) = s := by
  funext i
  simp [opposite]

private lemma few_cell_neg {s : Sign r} {u : Eucl r}
    (hu : InCell A s u) :
    InCell A (opposite s) (-u) := by
  refine ⟨by rw [norm_neg, hu.1], ?_⟩
  intro i
  cases h : s i <;> simpa [opposite, h, map_neg, Pi.neg_apply] using hu.2 i

private lemma few_extend_cells {S : Finset (Sign r × Eucl r)}
    (hr : 1 ≤ r) (hs : StrictCells A S) :
    ∃ v, Transversal true A v ∧ ∀ p ∈ S, v p.1 = p.2 := by
  have hempty : Cells A (∅ : Finset (Sign r × Eucl r)) := by
    simp [Cells]
  obtain ⟨w, hw, _⟩ := place_cells hr hempty (ε := 1) zero_lt_one
  let D : Finset (Sign r) := S.image Prod.fst
  have hdis (s : Sign r) (hd : s ∈ D) : opposite s ∉ D := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
    intro ho
    obtain ⟨q, hq, he⟩ := Finset.mem_image.mp ho
    exact hs.1.2.2 q hq p hp he
  have hfill : ∀ s : Sign r, ∃ x : Eucl r, InCell A s x ∧
      (∀ p ∈ S, p.1 = s → x = p.2) ∧ (s ∉ D → x = w s) := by
    intro s
    by_cases hd : s ∈ D
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
      refine ⟨p.2, hs.2 p hp, ?_, fun hn => (hn hd).elim⟩
      intro q hq he
      exact congrArg Prod.snd (hs.1.2.1 p hp q hq he.symm)
    · refine ⟨w s, hw.1 s, ?_, fun _ => rfl⟩
      intro p hp he
      exact (hd (Finset.mem_image.mpr ⟨p, hp, he⟩)).elim
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice hfill
  let v (s : Sign r) : Eucl r :=
    if opposite s ∈ D then -f (opposite s) else f s
  refine ⟨v, ⟨?_, ?_⟩, ?_⟩
  · intro s
    dsimp only [v]
    split
    · simpa only [few_opposite_twice] using few_cell_neg (hf (opposite s)).1
    · exact (hf s).1
  · intro _ s
    dsimp only [v]
    rw [few_opposite_twice]
    by_cases h : s ∈ D
    · rw [if_pos h, if_neg (hdis s h)]
    · rw [if_neg h]
      by_cases ho : opposite s ∈ D
      · rw [if_pos ho, neg_neg]
      · rw [if_neg ho, (hf (opposite s)).2.2 ho, (hf s).2.2 h, hw.2 rfl s]
  · intro p hp
    have hd : p.1 ∈ D := Finset.mem_image.mpr ⟨p, hp, rfl⟩
    dsimp only [v]
    rw [if_neg (hdis p.1 hd), (hf p.1).2.1 p hp rfl]

theorem prescribed_cells {S : Finset (Sign r × Eucl r)} {R : ℝ} (hr : 1 ≤ r)
    (hs : StrictCells A S) (hh : ∀ y : Eucl r, ‖y‖ = 1 → ∃ p ∈ S, R ≤ |⟪y,p.2⟫|) :
    ∃ (v : Sign r → Eucl r) (L : Finset (Sign r)), Transversal true A v ∧
      L.card ≤ 2*S.card ∧ (∀ s ∈ L, opposite s ∈ L) ∧ Supports (v '' (L : Set (Sign r))) R := by
  obtain ⟨v, hv, hfix⟩ := few_extend_cells hr hs
  let D : Finset (Sign r) := S.image Prod.fst
  let L : Finset (Sign r) := D ∪ D.image opposite
  have hopp : ∀ s ∈ L, opposite s ∈ L := by
    intro s hmem
    rcases Finset.mem_union.mp hmem with h | h
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨s, h, rfl⟩))
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
      rw [few_opposite_twice]
      exact Finset.mem_union.mpr (Or.inl ht)
  refine ⟨v, L, hv, ?_, hopp, ?_⟩
  · have h₁ : D.card ≤ S.card := Finset.card_image_le
    have h₂ : (D.image opposite).card ≤ D.card := Finset.card_image_le
    calc
      L.card ≤ D.card + (D.image opposite).card := Finset.card_union_le _ _
      _ ≤ S.card + S.card := Nat.add_le_add h₁ (h₂.trans h₁)
      _ = 2 * S.card := (two_mul _).symm
  · intro y hy
    obtain ⟨p, hp, hR⟩ := hh y hy
    have hd : p.1 ∈ D := Finset.mem_image.mpr ⟨p, hp, rfl⟩
    have hmem : p.1 ∈ L := Finset.mem_union.mpr (Or.inl hd)
    rcases le_total 0 ⟪y,p.2⟫ with h | h
    · refine ⟨v p.1, ⟨p.1, hmem, rfl⟩, ?_⟩
      rw [hfix p hp]
      rw [abs_of_nonneg h] at hR
      exact hR
    · refine ⟨v (opposite p.1), ⟨opposite p.1, hopp p.1 hmem, rfl⟩, ?_⟩
      rw [hv.2 rfl p.1, hfix p hp, inner_neg_right]
      rw [abs_of_nonpos h] at hR
      exact hR

end Projection
