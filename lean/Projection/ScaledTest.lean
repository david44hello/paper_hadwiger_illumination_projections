-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Rate

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

lemma scaled_f_le {u r : ℝ} (hu : u < 1)
    (h₀ : 0 ≤ r) (h₁ : r < 1) :
    f (r * u) ≤ r * f u := by
  have hp : 0 < 1 - u := sub_pos.mpr hu
  have hq : 0 < 1 - r * u :=
    sub_pos.mpr (lt_of_le_of_lt (mul_le_of_le_one_right h₀ hu.le) h₁)
  have hA := Real.log_le_sub_one_of_pos (div_pos zero_lt_one hq)
  have hB := Real.log_le_sub_one_of_pos (div_pos hp hq)
  rw [Real.log_div one_ne_zero hq.ne', Real.log_one] at hA
  rw [Real.log_div hp.ne' hq.ne'] at hB
  have hsum := add_le_add
    (mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr h₁.le))
    (mul_le_mul_of_nonneg_left hB h₀)
  have hcancel :
      (1 - r) * (1 / (1 - r * u) - 1) +
        r * ((1 - u) / (1 - r * u) - 1) = 0 := by
    field_simp [hq.ne'] <;> ring
  rw [hcancel] at hsum
  unfold f
  linarith only [hsum]

private lemma integrable_f_on {z : ℝ → ℝ}
    (hz : ContinuousOn z (Icc 0 1))
    (hlt : ∀ x ∈ Icc (0 : ℝ) 1, z x < 1) :
    Integrable (fun x => f (z x)) (volume.restrict (Icc (0 : ℝ) 1)) := by
  have hcont : ContinuousOn (fun x => 1 - z x) (Icc 0 1) :=
    continuousOn_const.sub hz
  have hf : ContinuousOn (fun x => f (z x)) (Icc 0 1) :=
    (hcont.log (fun x hx => (sub_pos.mpr (hlt x hx)).ne')).neg
  exact hf.integrableOn_Icc

theorem scaling_cost {z : ℝ → ℝ} {b : ℝ}
    (hz : ContinuousOn z (Icc 0 1)) (hr : MapsTo z (Icc 0 1) (Ico 0 1))
    (hb : 0 < b) (hc : cost z ≤ 2*b) {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r < 1) :
    cost (fun x => r * z x) < 2*b := by
  have hlt : ∀ x ∈ Icc (0 : ℝ) 1, z x < 1 :=
    fun x hx => (hr hx).2
  have hscaled : ContinuousOn (fun x => r * z x) (Icc 0 1) :=
    continuousOn_const.mul hz
  have hscaled_lt : ∀ x ∈ Icc (0 : ℝ) 1, r * z x < 1 := by
    intro x hx
    exact lt_of_le_of_lt (mul_le_of_le_one_right h₀ (hlt x hx).le) h₁
  have hcost : cost (fun x => r * z x) ≤ r * cost z := by
    unfold cost
    rw [← integral_const_mul]
    refine integral_mono_ae (integrable_f_on hscaled hscaled_lt)
      ((integrable_f_on hz hlt).const_mul r) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact scaled_f_le (hlt x hx) h₀ h₁
  calc
    cost (fun x => r * z x) ≤ r * cost z := hcost
    _ ≤ r * (2 * b) := mul_le_mul_of_nonneg_left hc h₀
    _ < 1 * (2 * b) := mul_lt_mul_of_pos_right h₁ (by positivity)
    _ = 2 * b := one_mul _

end Projection
