-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerChromatic.Defs

public import Projection.Setup

@[expose] public section
noncomputable section

open Set Filter MeasureTheory HadwigerChromatic
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {n : ℕ} {V : Finset (Corner n)}

theorem bits_injective : Function.Injective (@bits n) := by
  intro A B h
  ext i
  have h' := congrArg (fun z : Euc n => z i) h
  by_cases hi : i ∈ A <;> by_cases hj : i ∈ B <;> simp [bits,hi,hj] at *

theorem bit_balance (A B : Corner n) :
    bits (A ∪ B) + bits (A ∩ B) = bits A + bits B := by
  ext i
  by_cases hi : i ∈ A <;> by_cases hj : i ∈ B <;> simp [bits,hi,hj]

theorem parity_step {A B : Corner n} (h : A.card + 1 = B.card) :
    parity A ≠ parity B := by
  simp only [parity, ← h, ne_eq, decide_eq_decide]
  omega

theorem exchange (A B : Corner n) (i : Fin n) (hi : i ∈ B) (hj : i ∉ A) :
    bits (insert i A) + bits (B.erase i) = bits A + bits B := by
  ext j
  by_cases h : j = i
  · subst j; simp [bits,hi,hj]
  · simp [bits,h]

/-- A pair requiring an extra direction determines a missing union.
If this union is minimal missing, its parity is opposite to that of the endpoints. -/
theorem downset_pair (hd : Downward V) {A B : Corner n} (ha : A ∈ V) (hb : B ∈ V)
    (hne : A ≠ B) (he : parity A = parity B)
    (hbad : ¬ ∃ R ∈ V, ∃ S ∈ V, parity R ≠ parity A ∧ parity S ≠ parity A ∧
        bits R + bits S = bits A + bits B) :
    A ∩ B ∈ V ∧ A ∪ B ∈ missing V ∧
      (A ∪ B ∈ minimalMissing V → parity (A ∪ B) ≠ parity A) := by
  have noAdd {C D : Corner n} (hD : D ∈ V) (hi : parity C = parity A) (hj : parity D = parity A)
      (hs : bits C + bits D = bits A + bits B) (i : Fin n) (h₁ : i ∈ D) (h₂ : i ∉ C) :
      insert i C ∉ V := by
    intro h
    apply hbad
    refine ⟨_,h,_,hd D hD _ (Finset.erase_subset i D),?_,?_,(exchange C D i h₁ h₂).trans hs⟩
    · rw [← hi]
      exact (parity_step (Finset.card_insert_of_notMem h₂).symm).symm
    · rw [← hj]
      apply parity_step
      rw [Finset.card_erase_of_mem h₁]
      have := Finset.card_pos.mpr ⟨i,h₁⟩
      omega
  have hnsub : ¬ B ⊆ A := by
    intro hsub
    obtain ⟨i,hi,hj⟩ := Finset.exists_of_ssubset (show B ⊂ A from
      ⟨hsub,fun h => hne (Finset.Subset.antisymm h hsub)⟩)
    exact noAdd ha he.symm rfl (add_comm _ _) i hi hj
      (hd A ha _ (Finset.insert_subset hi hsub))
  obtain ⟨i, hi, hj⟩ := Finset.not_subset.mp hnsub
  have hn := noAdd hb rfl he.symm rfl i hi hj
  have hsub : insert i A ⊆ A ∪ B :=
    Finset.insert_subset (Finset.mem_union_right _ hi) Finset.subset_union_left
  refine ⟨hd A ha _ Finset.inter_subset_left, Finset.mem_sdiff.mpr
    ⟨Finset.mem_univ _, fun h => hn (hd _ h _ hsub)⟩, ?_⟩
  intro hmin
  have hEq : insert i A = A ∪ B := Finset.Subset.antisymm hsub (by
    by_contra h
    exact hn ((Finset.mem_filter.mp hmin).2 _ ⟨hsub,h⟩))
  rw [← hEq]
  exact (parity_step (Finset.card_insert_of_notMem hj).symm).symm

/-- For a completed midpoint identity use the displacement from the
missing corner to a fixed interior point. -/
theorem midpoint_light {B : Set (Euc n)} (hB : IsConvexBody B)
    {p : Euc n} (hp : p ∈ interior B) {u : Euc n} (hu : u ≠ 0)
    {w v x y : Euc n} (hv : v ∈ B) (he : w+v = x+y) :
    Illuminates B (if w = p then u else p-w) ((1/2 : ℝ) • (x+y)) := by
  have hs := hB.1.openSegment_interior_closure_subset_interior hp (subset_closure hv)
    (show (1/2 : ℝ) • p + (1/2 : ℝ) • v ∈ openSegment ℝ p v from
      ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩)
  rw [← he]
  split_ifs with hw
  · subst w; rw [smul_add]
    exact illuminates_of_mem_interior hu hs
  · refine ⟨sub_ne_zero.mpr (Ne.symm hw),1/2,by norm_num,?_⟩
    rwa [← smul_add, show w+v+(p-w) = p+v by abel, smul_add]

end Projection
