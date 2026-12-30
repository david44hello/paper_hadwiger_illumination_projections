-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Schedule
public import Projection.ScheduleWidth
public import Projection.CoverCharge
public import Projection.FeeTerm
public import Projection.FeeDeficit
public import Projection.EscapeCount
public import Projection.OverheadSmall

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {N : ℕ}

def totalCost (N : ℕ) : ℝ :=
  256 + 12288 * ((Nat.log 2 N : ℝ) + 2^35) + windowFee N

theorem charge_nonneg (N s : ℕ) : 0 ≤ windowCharge N s := by
  unfold windowCharge
  split
  · rename_i h
    have hh : (19:ℝ) ≤ windowLength N s := by exact_mod_cast h
    exact inv_nonneg.mpr (by linarith)
  · exact le_rfl

theorem fee_bound (hN : 1 ≤ N) :
    windowFee N * (Nat.log 2 N:ℝ)^2 ≤ N * ((Nat.log 2 N:ℝ) + 2418) := by
  let Q := Nat.log 2 N
  have hg := fee_deficit N Q
  have hq : 2^Q ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hn : (∑ s ∈ Finset.range N, (↑(Q - Nat.log 2 (N-s) : ℕ):ℝ)^2) ≤ 6 * N := by
    exact_mod_cast hg.trans (Nat.mul_le_mul_left 6 hq)
  rw [windowFee,Finset.sum_mul]
  calc
    _ ≤ ∑ s ∈ Finset.range N, ((Q:ℝ)+2400 + 3*(↑(Q - Nat.log 2 (N-s) : ℕ):ℝ)^2) :=
      Finset.sum_le_sum fun _ hs => fee_term (Finset.mem_range.mp hs)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
          ← Finset.mul_sum]
      change _ ≤ (N:ℝ)*((Q:ℝ) + 2418)
      linarith only [hn]

theorem stage_energy {g H : ℝ} (hg : g ∈ Icc (0:ℝ) 1)
    (Y : ℕ → ℝ) (hn : ∀ j, 0 ≤ Y j)
    (hcoarse : ∀ j < N, Y j ≤ 12288 * H^2)
    (hwindow : ∀ s < N, g * (∑ i ∈ Finset.range (windowLength N s),
      windowWeight (windowLength N s) i * Y (s+i)) ≤ H^2) :
    g * (∑ j ∈ Finset.range N, Y j) ≤
      12288 * ((Nat.log 2 N : ℝ) + 2^35) * H^2 + windowFee N * H^2 := by
  let W (s : ℕ) := windowWeight (windowLength N s)
  let C (t : ℕ) := ∑ s ∈ Finset.range N, if s ≤ t ∧ t < s + windowLength N s then
      windowCharge N s * W s (t-s) else 0
  have hC (t : ℕ) : 0 ≤ C t := by
    apply Finset.sum_nonneg
    intro s _
    split
    · exact mul_nonneg (charge_nonneg _ _) ((window_loss _).1 _).1
    · exact le_rfl
  have hd := window_double_sum (N:=N) Y (windowCharge N) (windowLength N) W
    (fun _ hs => (schedule_width hs).1)
  have hcover : (∑ t ∈ Finset.range N, Y t) ≤
      (∑ t ∈ Finset.range N, if ¬ coveredLayer N t then (12288:ℝ)*H^2 else 0) +
      ∑ t ∈ Finset.range N, Y t * C t := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro t ht
    have ht' := Finset.mem_range.mp ht
    by_cases hc : coveredLayer N t
    · rw [if_neg (not_not.mpr hc),zero_add]
      exact le_mul_of_one_le_right (hn t) (charge_layer ht' hc)
    · rw [if_pos hc]
      exact le_add_of_le_of_nonneg (hcoarse t ht') (mul_nonneg (hn t) (hC t))
  unfold C at hcover
  rw [← hd,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at hcover
  refine (mul_le_mul_of_nonneg_left hcover hg.1).trans ?_
  rw [mul_add]
  apply add_le_add
  · have he : (((Finset.range N).filter fun t => ¬coveredLayer N t).card:ℝ)
        ≤ (Nat.log 2 N : ℝ) + 2^35 := by exact_mod_cast escape_count N
    refine (mul_le_of_le_one_left (by positivity) hg.2).trans ?_
    linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg H)]
  · rw [windowFee,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro s hs
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hwindow _ (Finset.mem_range.mp hs)) (charge_nonneg _ _)

end Projection
