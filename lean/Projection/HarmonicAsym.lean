-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.HarmonicUpper

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r n h k : ℕ}

private lemma log_succ_le_harmonic_sum (n : ℕ) :
    log ((n : ℝ) + 1) ≤
      ∑ i ∈ Finset.range n, ((i : ℝ) + 1)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have hx : 0 < (n : ℝ) + 1 := by positivity
    have hy : 0 < (n : ℝ) + 1 + 1 := by positivity
    have hstep :
        log ((n : ℝ) + 1 + 1) - log ((n : ℝ) + 1) ≤
          ((n : ℝ) + 1)⁻¹ := by
      rw [← Real.log_div hy.ne' hx.ne']
      calc
        _ ≤ ((n : ℝ) + 1 + 1) / ((n : ℝ) + 1) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hy hx)
        _ = ((n : ℝ) + 1)⁻¹ := by
          rw [add_div, div_self hx.ne', one_div]
          ring
    linarith

private lemma log_le_harmonicMass (hr : 0 < r) :
    log (r : ℝ) ≤ harmonicMass r := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hh := log_succ_le_harmonic_sum r
  rw [← Fin.sum_univ_eq_sum_range] at hh
  calc
    log (r : ℝ) ≤ log ((r : ℝ) + 1) :=
      Real.log_le_log hr' (by linarith)
    _ ≤ harmonicMass r := hh

private lemma log_width_le (hr : 2 ≤ r) :
    log (8 * log (2*r)) ≤ log 16 + log (log r) := by
  have hr' : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr0 : 0 < (r : ℝ) := by linarith
  have hl : 0 < log (r : ℝ) := Real.log_pos (by linarith)
  have h2 : log 2 ≤ log (r : ℝ) :=
    Real.log_le_log (by norm_num) hr'
  have hw : 1 ≤ 8 * log (2*r) := width_ge hr
  have hmul : 8 * log (2*r) ≤ 16 * log r := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hr0.ne']
    linarith
  calc
    log (8 * log (2*r)) ≤ log (16 * log r) :=
      Real.log_le_log (by linarith) hmul
    _ = log 16 + log (log r) :=
      Real.log_mul (by norm_num) hl.ne'

theorem explicit_order_upper {r : ℕ} (hr : 2 ≤ r) (s : Bool)
    (hn : 0 ≤ single s r) :
    (single s r)^2 * log r ≤ log (log r) + (2+log 16) := by
  have hr' : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hl : 0 < log (r : ℝ) := Real.log_pos (by linarith)
  have hm : log (r : ℝ) ≤ harmonicMass r :=
    log_le_harmonicMass (by omega)
  have hmpos : 0 < harmonicMass r := lt_of_lt_of_le hl hm
  have hw : 1 ≤ 8 * log (2*r) := width_ge hr
  have hnum : 0 ≤ 2 + log (8 * log (2*r)) :=
    add_nonneg (by norm_num) (Real.log_nonneg hw)
  have hsq := pow_le_pow_left₀ hn (harmonic_upper hr s) 2
  rw [Real.sq_sqrt (div_nonneg hnum hmpos.le)] at hsq
  calc
    (single s r)^2 * log r ≤ (single s r)^2 * harmonicMass r :=
      mul_le_mul_of_nonneg_left hm (sq_nonneg _)
    _ ≤ 2 + log (8 * log (2*r)) :=
      (le_div_iff₀ hmpos).mp hsq
    _ ≤ log (log r) + (2+log 16) := by
      linarith [log_width_le hr]

end Projection
