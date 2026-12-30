-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerChromatic.Defs

public import Projection.Downset

@[expose] public section
noncomputable section

open Set Filter MeasureTheory HadwigerChromatic
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {n : ℕ} {V : Finset (Corner n)} {A B w t : Corner n}

def present (V : Finset (Corner n)) (w : Corner n) :=
  Finset.univ.filter fun i => toggle w i ∈ V

def RigidPair (V : Finset (Corner n)) (A B : Corner n) : Prop :=
  ∀ R ∈ V, ∀ S ∈ V, bits R + bits S = bits A + bits B → R = A ∨ R = B

theorem toggled_bit (w : Corner n) (i : Fin n) : i ∈ toggle w i ↔ i ∉ w := by
  by_cases hi : i ∈ w <;> simp [toggle,hi]

theorem other_bit {i j : Fin n} (hj : j ≠ i) (w : Corner n) :
    j ∈ toggle w i ↔ j ∈ w := by
  by_cases hi : i ∈ w <;> simp [toggle,hi,hj]

theorem toggle_injective (w : Corner n) : Function.Injective (toggle w) := by
  intro i j he
  by_contra h
  have hm := (toggled_bit w i).symm.trans ((show i ∈ toggle w i ↔ i ∈ toggle w j by rw [he]).trans
    (other_bit h w))
  tauto

theorem toggle_parity (w : Corner n) (i : Fin n) : parity (toggle w i) ≠ parity w := by
  unfold toggle
  split_ifs with h
  · apply parity_step
    rw [Finset.card_erase_of_mem h]
    have := Finset.card_pos.mpr ⟨_,h⟩
    omega
  · exact (parity_step (Finset.card_insert_of_notMem h).symm).symm

theorem flip_sum {i : Fin n} (h : ¬ (i ∈ w ↔ i ∈ t)) :
    bits (toggle w i) + bits (toggle t i) = bits w + bits t := by
  by_cases hw : i ∈ w
  · have ht : i ∉ t := fun ht => h (iff_of_true hw ht)
    simp only [toggle, hw, ht, ↓reduceIte]
    rw [add_comm, exchange _ _ _ hw ht, add_comm]
  · have ht : i ∈ t := by tauto
    simpa only [toggle, hw, ht, ↓reduceIte] using exchange w t i ht hw

theorem flip_diff {i : Fin n} (h : i ∈ w ↔ i ∈ t) :
    bits (toggle w i) - bits w = bits (toggle t i) - bits t := by
  ext j
  by_cases hj : j = i
  · subst j
    simp [bits,toggled_bit,h]
  · simp [bits,other_bit hj]

theorem pair_witness (h : RigidPair V A B) (hne : A ≠ B) (he : parity A = parity B) :
    ∃ w ∈ missing V, ∃ t, parity w ≠ parity A ∧ bits w + bits t = bits A + bits B := by
  obtain ⟨i,hi⟩ : ∃ i, ¬ (i ∈ A ↔ i ∈ B) := by
    by_contra! h
    exact hne (Finset.ext h)
  have hsum := flip_sum hi
  have hp := toggle_parity A i
  by_cases hw : toggle A i ∈ V
  · have ht : toggle B i ∉ V := by
      intro ht
      rcases h _ hw _ ht hsum with hg|hg
      · exact hp (congrArg parity hg)
      · exact hp ((congrArg parity hg).trans he.symm)
    exact ⟨_,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,ht⟩,toggle A i,
      by rw [he]; exact toggle_parity B i,(add_comm _ _).trans hsum⟩
  · exact ⟨_,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hw⟩,toggle B i,hp,hsum⟩

theorem present_bound {Δ : ℕ} (hd : MissingDegree V Δ) (hw : w ∈ missing V) :
    n ≤ (present V w).card + Δ := by
  have h := hd w hw
  simp only [missing,Finset.mem_sdiff,Finset.mem_univ,true_and] at h
  have hc := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun i => toggle w i ∈ V)
  rw [Finset.card_univ,Fintype.card_fin] at hc
  exact hc.ge.trans (Nat.add_le_add_left h _)

/-- For a missing complementary pair, all but at most Δ+2 present
flips have a matching present flip with the same displacement. -/
theorem bad_flips {Δ : ℕ} (hd : MissingDegree V Δ)
    (h : RigidPair V A B) (ht : t ∈ missing V) (hs : bits w + bits t = bits A + bits B) :
    ∃ C : Finset (Fin n), C.card ≤ Δ+2 ∧
      ∀ i ∈ present V w, i ∉ C →
        toggle t i ∈ V ∧ bits (toggle w i) - bits w = bits (toggle t i) - bits t := by
  let D := Finset.univ.filter fun i => toggle t i ∈ missing V
  let E := Finset.univ.filter fun i => toggle w i ∈ ({A,B} : Finset (Corner n))
  have he : E.card ≤ 2 := by
    rw [← Finset.card_image_of_injective E (toggle_injective w)]
    have hsub : E.image (toggle w) ⊆ {A,B} := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_filter.mp hi).2
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
  refine ⟨D ∪ E,(Finset.card_union_le _ _).trans (Nat.add_le_add (hd t ht) he),?_⟩
  intro i hi hout
  have ht' : toggle t i ∈ V := by
    by_contra hnot
    exact hout (Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hnot⟩⟩))
  refine ⟨ht',flip_diff ?_⟩
  by_contra hne
  have hh := h _ (Finset.mem_filter.mp hi).2 _ ht' ((flip_sum hne).trans hs)
  exact hout (Finset.mem_union_right _ (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by simpa only [Finset.mem_insert,Finset.mem_singleton] using hh⟩))

end Projection
