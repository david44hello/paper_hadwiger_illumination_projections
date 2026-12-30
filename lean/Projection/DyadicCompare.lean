-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Schedule
public import Projection.StageOrder
public import Projection.CutBinomial

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r q N k : ℕ} {A : Forms r} {P : Module.End ℝ (Eucl r)}

private lemma dyadic_log_bounds (hr : 256 * 2^N ≤ r) (hr' : r < 512 * 2^N) :
    (N : ℝ) * log 2 ≤ log (r : ℝ) ∧
      log (r : ℝ) ≤ ((N : ℝ) + 9) * log 2 := by
  have hrpos : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hrpos' : (0 : ℝ) < r := by exact_mod_cast hrpos
  constructor
  · have hpow : (2 : ℕ)^N ≤ r := by omega
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hpow)
  · have hpow : r ≤ (2 : ℕ)^(N + 9) := by
      calc
        r ≤ 512 * 2^N := hr'.le
        _ = 2^(N + 9) := by rw [pow_add]; ring
    calc
      log (r : ℝ) ≤ log ((2 : ℝ)^(N + 9)) :=
        Real.log_le_log hrpos' (by exact_mod_cast hpow)
      _ = ((N : ℝ) + 9) * log 2 := by
        rw [Real.log_pow]
        push_cast
        <;> ring

private lemma dyadic_log_log_bound {t : ℝ} (ht : 0 < t)
    (ht' : t ≤ 2 * (N : ℝ)) :
    log t ≤ ((Nat.log 2 N : ℝ) + 2) * log 2 := by
  let Q := Nat.log 2 N
  have hQ : N < (2 : ℕ)^(Q + 1) := by
    change N < 2^(Nat.log 2 N + 1)
    apply Nat.lt_pow_succ_log_self <;> norm_num
  have hQ' : (N : ℝ) ≤ (2 : ℝ)^(Q + 1) := by
    exact_mod_cast hQ.le
  have hpow : t ≤ (2 : ℝ)^(Q + 2) := by
    calc
      t ≤ 2 * (N : ℝ) := ht'
      _ ≤ 2 * (2 : ℝ)^(Q + 1) :=
        mul_le_mul_of_nonneg_left hQ' (by norm_num)
      _ = (2 : ℝ)^(Q + 2) := by
        simp only [pow_add]
        ring
  have h := Real.log_le_log ht hpow
  rw [Real.log_pow] at h
  push_cast at h
  exact h

theorem dyadic_compare (hr : 256 * 2^N ≤ r) (hr' : r < 512 * 2^N) (hn : 9 ≤ N) :
    log (log (r:ℝ)) - 3017 ≤
      (√(((Nat.log 2 N:ℝ) - 3015) / N))^2 * log r := by
  let Q := Nat.log 2 N
  have hN : (9 : ℝ) ≤ N := by exact_mod_cast hn
  have hNpos : (0 : ℝ) < N := by linarith only [hN]
  have htwo : 0 < log (2 : ℝ) := Real.log_pos (by norm_num)
  have htwo' : log (2 : ℝ) ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  obtain ⟨hlow, hupp⟩ := dyadic_log_bounds hr hr'
  have hlogpos : 0 < log (r : ℝ) :=
    lt_of_lt_of_le (mul_pos hNpos htwo) hlow
  have hlog : log (r : ℝ) ≤ 2 * (N : ℝ) := by
    calc
      log (r : ℝ) ≤ ((N : ℝ) + 9) * log 2 := hupp
      _ ≤ ((N : ℝ) + 9) * 1 :=
        mul_le_mul_of_nonneg_left htwo' (by positivity)
      _ ≤ 2 * (N : ℝ) := by linarith only [hN]
  have hll : log (log (r : ℝ)) ≤ ((Q : ℝ) + 2) * log 2 :=
    dyadic_log_log_bound hlogpos hlog
  let x : ℝ := ((Q : ℝ) - 3015) / N
  have hs : x ≤ (√x)^2 := by
    rcases le_total 0 x with hx | hx
    · exact (Real.sq_sqrt hx).ge
    · exact hx.trans (sq_nonneg _)
  have hmul : (Q : ℝ) - 3015 ≤ (√x)^2 * (N : ℝ) := by
    apply (div_le_iff₀ hNpos).mp
    exact hs
  calc
    log (log (r : ℝ)) - 3017 ≤ ((Q : ℝ) - 3015) * log 2 := by
      linarith only [hll, htwo']
    _ ≤ (√x)^2 * (N : ℝ) * log 2 :=
      mul_le_mul_of_nonneg_right hmul htwo.le
    _ = (√x)^2 * ((N : ℝ) * log 2) := mul_assoc _ _ _
    _ ≤ (√x)^2 * log (r : ℝ) :=
      mul_le_mul_of_nonneg_left hlow (sq_nonneg _)

end Projection
