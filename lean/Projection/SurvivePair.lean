-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.HamParity
public import Projection.HamHoles
public import Projection.HamOmit
public import Projection.HamCube
public import Projection.HamSquare

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {n : ℕ} {V : Finset (Corner n)} {paint : Corner n → Bool}

theorem survive_pair (hs : SeparatedHoles V paint) {x y : Corner n}
    (hx : x ∈ V) (hy : y ∈ V) (hne : x ≠ y) (hp : parity x = parity y)
    {r t : Corner n} (hr : r ∈ V) (ht : t ∈ V)
    (hpar : parity r ≠ parity x) (hpar' : parity t ≠ parity x)
    (hsum : bits r + bits t = bits x + bits y) (p : Bool) :
    ∃ a ∈ V, ∃ b ∈ V, parity a ≠ parity x ∧ bits a + bits b = bits x + bits y ∧
      ¬ Removed V paint p a := by
  have hpos : 0 < hamming x y := by
    apply Finset.card_pos.mpr
    by_contra h
    apply hne
    ext i
    exact not_not.mp fun he => h ⟨i,(mem_differences x y i).mpr he⟩
  have heven := even_hamming hp
  by_contra hbad
  push Not at hbad
  have hr' := hbad r hr t ht hpar hsum
  have ht' := hbad t ht r hr hpar' ((add_comm _ _).trans hsum)
  by_cases h2 : hamming x y = 2
  · obtain ⟨i,j,hij,hi,hj⟩ := square_balance h2 hsum hpar
    rw [hi] at hr'
    rw [hj] at ht'
    have hhole := (common_hole hs hx hij hr' ht').1
    have hdiff : differences x y = {i,j} := by
      rw [← hamming_pair hsum,hi,hj]
      ext k
      by_cases hki : k = i
      · subst k
        simp [toggled_bit,other_bit hij]
      by_cases hkj : k = j
      · subst k
        simp [toggled_bit,other_bit hij.symm]
      simp [other_bit hki,other_bit hkj,hki,hkj]
    rw [two_bit_swap hdiff hij] at hhole
    exact (Finset.mem_sdiff.mp hhole).2 hy
  let G := goodIndices V x y
  have hcard : hamming x y ≤ G.card + 2 := good_card hs x y
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp (show 1 < G.card by omega)
  have hboth (i) (hi : i ∈ G) :
      Removed V paint p (toggle x i) ∧ Removed V paint p (toggle y i) := by
    obtain ⟨hd,hx',hy'⟩ := Finset.mem_filter.mp hi
    have hsum' := flip_sum ((mem_differences x y i).mp hd)
    exact ⟨hbad _ hx' _ hy' (toggle_parity x i) hsum',
      hbad _ hy' _ hx' (by rw [hp]; exact toggle_parity y i) ((add_comm _ _).trans hsum')⟩
  obtain ⟨hw,hc⟩ := common_hole hs hx hij (hboth i hi).1 (hboth j hj).1
  obtain ⟨hw',hc'⟩ := common_hole hs hy hij (hboth i hi).2 (hboth j hj).2
  have hle : G.card ≤ 2 := by
    have hsub : G ⊆ {i,j} := by
      intro k hk
      by_contra h
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      exact three_toggles hs x hij (Ne.symm h.1) (Ne.symm h.2) hw
        (common_hole hs hx (Ne.symm h.1) (hboth i hi).1 (hboth k hk).1).1
    exact (Finset.card_le_card hsub).trans (by simp [hij])
  exact (hs _ hw _ hw').2 (by rw [hamming_toggle,hamming_toggle]; omega) (hc.trans hc'.symm)

end Projection
