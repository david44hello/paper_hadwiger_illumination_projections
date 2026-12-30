-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.HarmonicFlag

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r : ℕ}

theorem count_changes (s : Sign r) (j : Fin r → Fin r) (ha : Antitone j)
    (he : ∀ i m, j i = j m → s i = s m) (h : 0 < r) :
    (changes s).card ≤ (j ⟨0,h⟩).val := by
  have hdrop (i : Fin r) (hi : i ∈ changes s) :
      ∃ p : Fin r, p.val + 1 = i.val ∧ j i < j p := by
    obtain ⟨p, hp, hs⟩ := (Finset.mem_filter.mp hi).2
    have hpi : p < i := by omega
    exact ⟨p, hp, lt_of_le_of_ne (ha hpi.le) (fun e => hs (he p i e.symm))⟩
  have hstrict (i k : Fin r) (hi : i ∈ changes s) (hki : k < i) :
      j i < j k := by
    obtain ⟨p, hp, hj⟩ := hdrop i hi
    have hkp : k ≤ p := by omega
    exact lt_of_lt_of_le hj (ha hkp)
  calc
    (changes s).card ≤ (Finset.range (j ⟨0,h⟩).val).card := by
      apply Finset.card_le_card_of_injOn (fun i : Fin r => (j i).val)
      · intro i hi
        obtain ⟨p, _, hj⟩ := hdrop i hi
        have hzero : (⟨0,h⟩ : Fin r) ≤ p := by
          change 0 ≤ p.val
          exact Nat.zero_le _
        exact Finset.mem_range.mpr (Fin.lt_def.mp (lt_of_lt_of_le hj (ha hzero)))
      · intro i hi k hk hik
        have heq : j i = j k := Fin.ext hik
        rcases lt_trichotomy i k with hik' | hik' | hik'
        · exact ((hstrict k i hk hik').ne heq.symm).elim
        · exact hik'
        · exact ((hstrict i k hi hik').ne heq).elim
    _ = (j ⟨0,h⟩).val := Finset.card_range _

end Projection
