-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.JExpansion

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

theorem D_asymptotic : Tendsto (fun t : ℝ => D t / log t) atTop (𝓝 1) := by
  have hsmall : Tendsto (fun t : ℝ => (log 2 - 1) / log t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have h : Tendsto (fun t : ℝ => 1 + (log 2 - 1) / log t) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hsmall
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have ht0 : 0 < t := by linarith
  have hl : log t ≠ 0 := (Real.log_pos ht).ne'
  rw [D, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) ht0.ne']
  field_simp <;> ring

private lemma threshold_log_sq_le {t : ℝ} (ht : 1 < t) :
    (log t) ^ 2 ≤ 4 * t := by
  have hl := Real.log_pos ht
  have hle : log t / 2 ≤ exp (log t / 2) := by
    linarith [Real.add_one_le_exp (log t / 2)]
  have he : exp (log t / 2) * exp (log t / 2) = t := by
    rw [← Real.exp_add, show log t / 2 + log t / 2 = log t by ring,
      Real.exp_log (by linarith : 0 < t)]
  have hmul := mul_self_le_mul_self (by positivity : 0 ≤ log t / 2) hle
  rw [he] at hmul
  linarith only [hmul]

private lemma threshold_correction_lower {t l d M c : ℝ}
    (hl : 0 < l) (hd : 0 < d) (hd' : d ≤ 2 * l)
    (ht : l ^ 2 ≤ 4 * t) (hM : 4 * M ≤ l)
    (he : |c - t / d| ≤ M * (t / l ^ 2)) :
    l / 16 ≤ c := by
  have ht0 : 0 ≤ t := by nlinarith [sq_nonneg l]
  have h₁ : t / (2 * l) ≤ t / d :=
    div_le_div_of_nonneg_left ht0 hd hd'
  have h₂ : M * (t / l ^ 2) ≤ t / (4 * l) := by
    calc
      M * (t / l ^ 2) ≤ (l / 4) * (t / l ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = t / (4 * l) := by field_simp <;> ring
  have h₃ : l / 16 ≤ t / (4 * l) := by
    apply (le_div_iff₀ (by positivity : 0 < 4 * l)).2
    linarith only [ht]
  have h₄ : t / (2 * l) = 2 * (t / (4 * l)) := by
    field_simp <;> ring
  linarith only [h₁, h₂, h₃, h₄, (abs_le.mp he).1]

theorem correction_divergent (U : ℝ) (hu : 100 ≤ U) :
    Tendsto (correction U) atTop atTop := by
  obtain ⟨M, _, hM⟩ := log_integral_expansion U hu 0
  have herr : ∀ᶠ t : ℝ in atTop,
      |correction U t - t / D t| ≤ M * (t / (log t) ^ 2) := by
    simpa [Finset.sum_range_succ, div_eq_mul_inv] using hM
  have hnear : ∀ᶠ x : ℝ in 𝓝 (1 : ℝ), x ∈ Ioo (0 : ℝ) 2 :=
    Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
  have hratio : ∀ᶠ t : ℝ in atTop, D t / log t ∈ Ioo (0 : ℝ) 2 :=
    D_asymptotic.eventually hnear
  refine tendsto_atTop.2 ?_
  intro b
  filter_upwards [herr, hratio, eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (4 * M)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (16 * b))]
    with t he hr ht hm hb
  have hl := Real.log_pos ht
  have hd : 0 < D t := by
    have h := (lt_div_iff₀ hl).mp hr.1
    simpa using h
  have hd' : D t ≤ 2 * log t :=
    ((div_lt_iff₀ hl).mp hr.2).le
  have hlow : log t / 16 ≤ correction U t :=
    threshold_correction_lower hl hd hd' (threshold_log_sq_le ht) hm he
  exact le_trans (by linarith only [hb] : b ≤ log t / 16) hlow

end Projection
