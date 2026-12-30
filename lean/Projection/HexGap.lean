-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private lemma sin_le_half_aux {t : ℝ} (ht : 0 ≤ t) (h : t ≤ Real.pi / 6) :
    Real.sin t ≤ 1 / 2 := by
  rw [← Real.sin_pi_div_six]
  refine Real.strictMonoOn_sin.monotoneOn ?_ ?_ h
  · constructor <;> linarith [Real.pi_pos]
  · constructor <;> linarith [Real.pi_pos]

private lemma half_le_sin_aux {t : ℝ} (h : Real.pi / 6 ≤ t)
    (ht : t ≤ Real.pi / 2) : 1 / 2 ≤ Real.sin t := by
  rw [← Real.sin_pi_div_six]
  refine Real.strictMonoOn_sin.monotoneOn ?_ ?_ h
  · constructor <;> linarith [Real.pi_pos]
  · constructor <;> linarith [Real.pi_pos]

private lemma cos_secant_aux {a b : ℝ} (h : a < b) :
    ∃ c ∈ Ioo a b, Real.cos b - Real.cos a = -Real.sin c * (b - a) := by
  obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope Real.cos h
    Real.continuous_cos.continuousOn Real.differentiable_cos.differentiableOn
  refine ⟨c, hc, ?_⟩
  rw [(Real.hasDerivAt_cos c).deriv] at he
  exact ((eq_div_iff (sub_ne_zero.mpr h.ne')).mp he).symm

private lemma cos_tangent_aux {t : ℝ} (ht : t ∈ Icc 0 (Real.pi / 2)) :
    Real.cos t - Real.cos (Real.pi / 6) ≤
      1 / 2 * (Real.pi / 6 - t) := by
  rcases lt_trichotomy t (Real.pi / 6) with h | h | h
  · obtain ⟨c, ⟨htc, hc⟩, he⟩ := cos_secant_aux h
    have hs := sin_le_half_aux (ht.1.trans htc.le) hc.le
    calc
      _ = Real.sin c * (Real.pi / 6 - t) := by linarith only [he]
      _ ≤ _ := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr h.le)
  · simp [h]
  · obtain ⟨c, ⟨hc, hct⟩, he⟩ := cos_secant_aux h
    have hs := half_le_sin_aux hc.le (hct.le.trans ht.2)
    calc
      _ = Real.sin c * (Real.pi / 6 - t) := by rw [he]; ring
      _ ≤ _ := mul_le_mul_of_nonpos_right hs (sub_nonpos.mpr h.le)

theorem gap_bound (t : ℝ) (ht : t ∈ Icc 0 (Real.pi/2)) :
    Real.sin t * (Real.cos t - Real.sqrt 3 / 2) ≤ (Real.pi/6 - t)/4 := by
  have hs : 0 ≤ Real.sin t :=
    Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, Real.pi_pos])
  rw [← Real.cos_pi_div_six]
  calc
    _ ≤ Real.sin t * (1 / 2 * (Real.pi / 6 - t)) :=
      mul_le_mul_of_nonneg_left (cos_tangent_aux ht) hs
    _ ≤ 1 / 2 * (1 / 2 * (Real.pi / 6 - t)) := by
      rcases le_total t (Real.pi / 6) with h | h
      · exact mul_le_mul_of_nonneg_right (sin_le_half_aux ht.1 h)
          (mul_nonneg (by norm_num) (sub_nonneg.mpr h))
      · exact mul_le_mul_of_nonpos_right (half_le_sin_aux h ht.2)
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr h))
    _ = (Real.pi / 6 - t) / 4 := by ring

private lemma cos_outer_aux {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hba : b ≤ 2 * Real.pi - a) :
    Real.cos b ≤ Real.cos a := by
  rcases le_total b Real.pi with hb | hb
  · exact Real.strictAntiOn_cos.antitoneOn
      ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩ hab
  · have he : Real.cos (2 * Real.pi - b) = Real.cos b := by
      rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]
      ring
    rw [← he]
    have h₁ : a ≤ 2 * Real.pi - b := by linarith
    have h₂ : 2 * Real.pi - b ≤ Real.pi := by linarith
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨ha, h₁.trans h₂⟩ ⟨ha.trans h₁, h₂⟩ h₁

theorem gap_inner {x y u : ℝ} (hx : x ≤ y) (hy : y-x ≤ 2*Real.pi)
    (hu : u ∈ Icc y (x+2*Real.pi) ∨ u ∈ Icc (y-2*Real.pi) x) :
    Real.cos (u-(x+y)/2) ≤ Real.cos ((y-x)/2) := by
  rcases hu with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · apply cos_outer_aux <;> linarith
  · rw [← Real.cos_neg (u - (x + y) / 2)]
    apply cos_outer_aux <;> linarith

end Projection
