-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Schedule

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r q N k : ℕ} {A : Forms r} {P : Module.End ℝ (Eucl r)}

theorem escape_count (N : ℕ) :
    ((Finset.range N).filter fun t => ¬ coveredLayer N t).card ≤ Nat.log 2 N + 2^35 := by
  have hsub : ((Finset.range N).filter fun t => ¬ coveredLayer N t) ⊆
      Finset.range (Nat.log 2 N) ∪ Finset.Ico (N - 2^35) N := by
    intro t ht
    obtain ⟨htN, hnot⟩ := Finset.mem_filter.mp ht
    have htlt := Finset.mem_range.mp htN
    apply Finset.mem_union.mpr
    by_cases h : Nat.log 2 N ≤ t
    · right
      have hw : ¬ 19 ≤ windowLength N t := fun hw => hnot ⟨h, hw⟩
      unfold windowLength at hw
      have hlog : Nat.log 2 (N - t) < 35 := by omega
      have hpow : N - t < 2^35 := by
        apply Nat.lt_pow_of_log_lt <;> omega
      exact Finset.mem_Ico.mpr ⟨by omega, htlt⟩
    · left
      exact Finset.mem_range.mpr (by omega)
  calc
    _ ≤ (Finset.range (Nat.log 2 N) ∪ Finset.Ico (N - 2^35) N).card :=
      Finset.card_le_card hsub
    _ ≤ (Finset.range (Nat.log 2 N)).card + (Finset.Ico (N - 2^35) N).card :=
      Finset.card_union_le _ _
    _ ≤ Nat.log 2 N + 2^35 := by
      rw [Finset.card_range, Nat.card_Ico]
      omega

end Projection
