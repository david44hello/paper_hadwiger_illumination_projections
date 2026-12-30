-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerChromatic.Defs

public import Projection.Stability
public import HadwigerChromatic.Core.Parallelotope

@[expose] public section
noncomputable section

open Set Filter MeasureTheory HadwigerChromatic
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open Metric
variable {d : ℕ} {K L Q : Set (Euc d)}

private theorem center_shift {t : ℝ} {A : Euc d →L[ℝ] Euc d} {a b : Euc d}
    (h : Sandwich K Q t A a b) (hk : (0 : Euc d) ∈ K) :
    ∃ y ∈ K, b = -(t • y) := by
  obtain ⟨x,hx,h₀⟩ := h.2.2.1 hk
  obtain ⟨y,hy,hx'⟩ := h.2.2.2 x hx
  exact ⟨y, hy, eq_neg_of_add_eq_zero_left (by rw [add_comm, ← hx']; exact h₀)⟩

private theorem bound_shift {t R : ℝ} {A : Euc d →L[ℝ] Euc d} {a b : Euc d}
    (h : Sandwich K Q t A a b) (hk : (0 : Euc d) ∈ K) (ht : t ≤ 2)
    (hR : ∀ x ∈ K, ‖x‖ ≤ R) :
    ‖b‖ ≤ 2*R ∧ ∀ x ∈ Q, ‖A x + a‖ ≤ 4*R := by
  have small (x) (hx : x ∈ K) : ‖t • x‖ ≤ 2*R := by
    rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans h.1)]
    exact mul_le_mul ht (hR x hx) (norm_nonneg _) (by norm_num)
  obtain ⟨y,hy,he⟩ := center_shift h hk
  have hb : ‖b‖ ≤ 2*R := by rw [he,norm_neg]; exact small y hy
  refine ⟨hb, fun x hx => ?_⟩
  obtain ⟨z,hz,hz'⟩ := h.2.2.2 x hx
  rw [hz']
  exact (norm_add_le _ _).trans (by linarith [small z hz])

/-- The unit ball is contained in the difference of two copies of the
unit cube. This yields an operator norm bound independent of the map. -/
private theorem cube_operator_bound {A : Euc d →L[ℝ] Euc d} {a : Euc d} {R : ℝ}
    (hr : 0 ≤ R) (h : ∀ x ∈ unitCube d, ‖A x + a‖ ≤ 4*R) : ‖A‖ ≤ 8*R := by
  have unit (v : Euc d) (hv : ‖v‖ = 1) : ‖A v‖ ≤ 8*R := by
    let x : Euc d := WithLp.toLp 2 (fun i => max (v i) 0)
    let y : Euc d := WithLp.toLp 2 (fun i => max (-v i) 0)
    have hcoord (i : Fin d) : |v i| ≤ 1 := by
      rw [← Real.norm_eq_abs, ← hv]
      exact PiLp.norm_apply_le v i
    have hx : x ∈ unitCube d := fun i =>
      ⟨le_max_right _ _, max_le (abs_le.mp (hcoord i)).2 zero_le_one⟩
    have hy : y ∈ unitCube d := fun i =>
      ⟨le_max_right _ _, max_le (by linarith [(abs_le.mp (hcoord i)).1]) zero_le_one⟩
    have he : v = x-y := by
      ext i
      change v i = max (v i) 0 - max (-v i) 0
      rcases le_total (v i) 0 with hi|hi
      · rw [max_eq_right hi, max_eq_left (neg_nonneg.mpr hi)]; ring
      · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi)]; ring
    have hs : A v = (A x + a) - (A y + a) := by rw [he, map_sub]; abel
    rw [hs]
    exact (norm_sub_le _ _).trans (by linarith [h x hx, h y hy])
  apply ContinuousLinearMap.opNorm_le_bound A (by positivity)
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have hp := norm_pos_iff.mpr hx
  have hunit := unit (‖x‖⁻¹ • x) (by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hp.ne'])
  rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_eq_div] at hunit
  exact (div_le_iff₀ hp).mp hunit

theorem bounded_comparisons {R : ℝ} (hR : ∀ x ∈ K, ‖x‖ ≤ R) (hk : (0 : Euc d) ∈ K)
    {t : ℝ} {A : Euc d →L[ℝ] Euc d} {a b : Euc d}
    (h : Sandwich K (unitCube d) t A a b) (ht : t ≤ 2) :
    ‖A‖ ≤ 8*R ∧ ‖a‖ ≤ 4*R ∧ ‖b‖ ≤ 2*R := by
  obtain ⟨hb,hx⟩ := bound_shift h hk ht hR
  have ha := hx 0 (by intro i; simp)
  simp only [map_zero, zero_add] at ha
  exact ⟨cube_operator_bound ((norm_nonneg _).trans (hR _ hk)) hx,ha,hb⟩

end Projection
