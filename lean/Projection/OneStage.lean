-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.CoarseTarget
public import Projection.InitialCells
public import Projection.ScheduleWidth
public import Projection.StageOrder

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r s N : ℕ} {A : Forms r}

def StageTargets (L : LayerFrame A N) (s : ℕ) (U : Finset (Eucl r)) :=
  U.card ≤ stageOverhead N * 2^stageBudget N s ∧
  (∀ x ∈ U, Feasible A (2^s) x) ∧ CoarseControl (L.E s) U ∧
    WindowControl L.E s (windowLength N s) (N^3) U

theorem LayerFrame.window (L : LayerFrame A N) (hs : s < N) (hr : 2^s ≤ r) :
    ∃ U : Finset (Eucl r), U.card ≤ (2*N^3+1)^(Nat.log 2 N) * 2^stageBudget N s ∧
      (∀ x ∈ U, Feasible A (2^s) x) ∧ WindowControl L.E s (windowLength N s) (N^3) U := by
  by_cases h : windowLength N s = 0
  · refine ⟨∅,by simp,by simp,?_⟩
    intro y H hH _
    simp [h,sq_nonneg]
  have hn : 0 < N := by omega
  obtain ⟨hq,hlog,hb,_⟩ := schedule_width hs
  have hu := Nat.pos_of_ne_zero h
  have hk : 1 ≤ N^3 := Nat.succ_le_of_lt (by positivity)
  have hband (i : Fin (windowLength N s)) :
      L.E (s+i.val) ≤ LowBand (L.e s) (L.w s) (cutoff i.val) := by
    simpa using L.band (Nat.le_add_right s i.val) (by omega)
  obtain ⟨U,hc,hf,hw⟩ :=
    make_window L.E hu hk L.perp hq L.dims hr (L.axes s hs).2.2 (L.axes s hs).1 hband
  exact ⟨U,hc.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by positivity) hlog)
      (Nat.pow_le_pow_right (by decide) (hb hu))),hf,hw⟩

theorem LayerFrame.targets (L : LayerFrame A N) (hs : s < N) (hr : 2^s ≤ r) :
    ∃ U, StageTargets L s U := by
  obtain ⟨U,hU,hu,hwin⟩ := L.window hs hr
  obtain ⟨V,hV,hv,hco⟩ := L.coarse hs hr
  have hpow : 3^(2^s) ≤ (2:ℕ)^stageBudget N s := by
    calc
      3^(2^s) ≤ ((2:ℕ)^2)^(2^s) := Nat.pow_le_pow_left (by decide) _
      _ = 2^(2 * 2^s) := (pow_mul _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (schedule_width hs).2.2.2
  refine ⟨U ∪ V,?_,?_,?_,?_⟩
  · rw [stageOverhead,add_mul]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add hU (hV.trans (Nat.mul_le_mul_left _ hpow)))
  · exact fun x hx => (Finset.mem_union.mp hx).elim (hu x) (hv x)
  · exact fun y H hH hy => hco y H hH (fun x hx => hy x (Finset.mem_union_right _ hx))
  · exact fun y H hH hy => hwin y H hH (fun x hx => hy x (Finset.mem_union_left _ hx))

theorem targets_count {L : LayerFrame A N} {U : ℕ → Finset (Eucl r)}
    (ht : ∀ j < N, StageTargets L j (U j)) (hs : s < N) :
    (∑ j ∈ Finset.range (s+1), (U j).card * N^6) ≤
      N * (stageOverhead N * 2^stageBudget N s) * N^6 := by
  rw [← Finset.sum_mul]
  apply Nat.mul_le_mul_right
  calc
    _ ≤ ∑ _j ∈ Finset.range (s+1), stageOverhead N * 2^stageBudget N s := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      exact (ht j (hj'.trans_lt hs)).1.trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (stage_order hj' hs).1))
    _ = (s+1) * (stageOverhead N * 2^stageBudget N s) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hs

end Projection
