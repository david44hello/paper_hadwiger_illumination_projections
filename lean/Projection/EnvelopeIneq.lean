-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Envelope
public import Projection.PrimalDual

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private def comparison (W : ℝ → ℝ) (s u x : ℝ) : ℝ :=
  max (log (W x / s)) 0 - max (W x - s) 0 / u

private lemma comparison_le {W : ℝ → ℝ} {s u x : ℝ}
    (hw : 0 < W x) (hs : 0 < s) (hu : 0 < u) :
    comparison W u u x ≤ comparison W s u x := by
  obtain ⟨hz, hmul, hf⟩ := optimal_test (W := W) (x := x) hw hs
  have h := (clipping hw hu hz).1
  rw [hmul, hf] at h
  have hd := div_le_div_of_nonneg_right h hu.le
  have hcancel (a : ℝ) : u * a / u = a := by
    exact (div_eq_iff hu.ne').2 (mul_comm _ _)
  rw [sub_div, sub_div, hcancel, hcancel] at hd
  simpa only [comparison, neg_sub] using neg_le_neg hd

private lemma continuousOn_max_zero {g : ℝ → ℝ} {A : Set ℝ}
    (hg : ContinuousOn g A) :
    ContinuousOn (fun x => max (g x) 0) A := by
  have heq : (fun x => max (g x) 0) =
      (fun x => (g x + ‖g x‖) / 2) := by
    funext x
    rw [Real.norm_eq_abs]
    by_cases hx : 0 ≤ g x
    · rw [max_eq_left hx, abs_of_nonneg hx]
      ring
    · have hx' : g x ≤ 0 := le_of_not_ge hx
      rw [max_eq_right hx', abs_of_nonpos hx']
      ring
  rw [heq]
  have hc : ContinuousOn (fun _ : ℝ => (2 : ℝ)) A :=
    continuousOn_const
  exact (hg.add hg.norm).div hc (fun _ _ => by norm_num)

private lemma comparison_integral {W : ℝ → ℝ} {t s u : ℝ}
    (hW : profileDomain W t) (hs : 0 < s) (hu : 0 < u) :
    IntegrableOn (comparison W s u) (Icc t 1) ∧
      (∫ x in Icc t 1, comparison W s u x) =
        tailLog W t s - surplus W t s / u := by
  have hq : ContinuousOn (fun x => W x / s) (Icc t 1) :=
    hW.1.div continuousOn_const (fun _ _ => hs.ne')
  have hl : ContinuousOn (fun x => log (W x / s)) (Icc t 1) :=
    hq.log (fun x hx => (div_pos (hW.2 x hx) hs).ne')
  have hlog : ContinuousOn (fun x => max (log (W x / s)) 0) (Icc t 1) :=
    continuousOn_max_zero hl
  have hsub : ContinuousOn (fun x => W x - s) (Icc t 1) :=
    hW.1.sub (show ContinuousOn (fun _ : ℝ => s) (Icc t 1) from
      continuousOn_const)
  have hm : ContinuousOn (fun x => max (W x - s) 0) (Icc t 1) :=
    continuousOn_max_zero hsub
  have hd : ContinuousOn (fun x => max (W x - s) 0 / u) (Icc t 1) :=
    hm.div continuousOn_const (fun _ _ => hu.ne')
  have hi₁ : IntegrableOn (fun x => max (log (W x / s)) 0) (Icc t 1) :=
    hlog.integrableOn_Icc
  have hi₂ : IntegrableOn (fun x => max (W x - s) 0 / u) (Icc t 1) :=
    hd.integrableOn_Icc
  constructor
  · exact (hlog.sub hd).integrableOn_Icc
  · unfold comparison tailLog surplus
    rw [integral_sub hi₁ hi₂]
    simp only [div_eq_mul_inv, integral_mul_const]

theorem envelope_max {W : ℝ → ℝ} {t s : ℝ}
    (ht : t ≤ 1) (hW : profileDomain W t) (hs : 0 < s) (hm : surplus W t s = 1) :
    freeCost W t s = tailLog W t s ∧
      ∀ u : ℝ, 0 < u → freeCost W t u ≤ tailLog W t s := by
  have hfree (u : ℝ) :
      freeCost W t u = u⁻¹ + ∫ x in Icc t 1, comparison W u u x := by
    unfold freeCost integrand comparison
    rw [intervalIntegral.integral_of_le ht, integral_Icc_eq_integral_Ioc]
  have hval (u : ℝ) (hu : 0 < u) :
      u⁻¹ + (∫ x in Icc t 1, comparison W s u x) = tailLog W t s := by
    rw [(comparison_integral hW hs hu).2, hm, one_div]
    ring
  constructor
  · rw [hfree s]
    exact hval s hs
  · intro u hu
    rw [hfree u]
    calc
      _ ≤ u⁻¹ + ∫ x in Icc t 1, comparison W s u x := by
        apply add_le_add le_rfl
        apply integral_mono_ae (comparison_integral hW hu hu).1
          (comparison_integral hW hs hu).1
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        exact comparison_le (hW.2 x hx) hs hu
      _ = tailLog W t s := hval u hu

end Projection
