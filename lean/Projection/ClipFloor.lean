-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.BackwardFacts
public import Projection.EnvelopeIneq

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private lemma clip_profile {W : ℝ → ℝ} {q : ℝ}
    (hW : profileDomain W q) (hq : q ≤ 1) :
    profileDomain (truncate W q) 0 := by
  have hm : MapsTo (fun x : ℝ => max x q) (Icc 0 1) (Icc q 1) := by
    intro x hx
    exact ⟨le_max_right _ _, max_le hx.2 hq⟩
  have hc : Continuous (fun x : ℝ => max x q) := by
    fun_prop
  constructor
  · exact hW.1.comp hc.continuousOn hm
  · intro x hx
    exact hW.2 _ (hm hx)

private lemma clip_integrand_continuous {W : ℝ → ℝ} {u : ℝ}
    (hW : profileDomain W 0) (hu : 0 < u) :
    ContinuousOn (fun x => integrand (W x) u) (Icc 0 1) := by
  have hratio : ContinuousOn (fun x => W x / u) (Icc 0 1) :=
    hW.1.div continuousOn_const (fun _ _ => hu.ne')
  have hlog : ContinuousOn (fun x => log (W x / u)) (Icc 0 1) :=
    hratio.log (fun x hx => (div_pos (hW.2 x hx) hu).ne')
  have hsub : ContinuousOn (fun x => W x - u) (Icc 0 1) :=
    hW.1.sub continuousOn_const
  have hmax : Continuous (fun y : ℝ => max y 0) := by
    fun_prop
  exact (hmax.comp_continuousOn hlog).sub
    ((hmax.comp_continuousOn hsub).div continuousOn_const
      (fun _ _ => hu.ne'))

private lemma clip_freeCost_split {W : ℝ → ℝ} {q u : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hW : profileDomain (truncate W q) 0) (hu : 0 < u) :
    freeCost (truncate W q) 0 u =
      freeCost W q u + q * integrand (W q) u := by
  let g : ℝ → ℝ := fun x => integrand (truncate W q x) u
  have hc : ContinuousOn g (Icc 0 1) :=
    clip_integrand_continuous hW hu
  have hi₀ : IntervalIntegrable g volume 0 q := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hq0]
    exact hc.mono (Icc_subset_Icc le_rfl hq1)
  have hi₁ : IntervalIntegrable g volume q 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hq1]
    exact hc.mono (Icc_subset_Icc hq0 le_rfl)
  have hleft : (∫ x in (0 : ℝ)..q, g x) =
      q * integrand (W q) u := by
    calc
      _ = ∫ _x in (0 : ℝ)..q, integrand (W q) u := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hq0] at hx
        simp only [g, truncate, max_eq_right hx.2]
      _ = _ := by
        simp [intervalIntegral.integral_const, smul_eq_mul]
  have hright : (∫ x in q..1, g x) =
      ∫ x in q..1, integrand (W x) u := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hq1] at hx
    simp only [g, truncate, max_eq_left hx.1]
  have hadd := intervalIntegral.integral_add_adjacent_intervals hi₀ hi₁
  unfold freeCost
  change u⁻¹ + (∫ x in (0 : ℝ)..1, g x) = _
  rw [← hadd, hleft, hright]
  ring

private lemma clip_integrand_factor {r u : ℝ}
    (hr : 1 < r) (hu : 0 < u) :
    integrand (r * u) u = log r - (r - 1) := by
  have hw : u < r * u := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hr hu
  have hdiv : r * u / u = r := (div_eq_iff hu.ne').2 rfl
  unfold integrand
  rw [hdiv, max_eq_left (Real.log_pos hr).le,
    max_eq_left (sub_pos.mpr hw).le, sub_div, hdiv, div_self hu.ne']

private lemma clip_entropy_identity {q c : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) :
    2 * (binEntropy q + c) + q * (-(2 * log ((1 - q) / q))) =
      2 * c - 2 * log (1 - q) := by
  have hp : 0 < 1 - q := sub_pos.mpr hq1
  rw [Real.log_div hp.ne' hq0.ne']
  simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def]
  ring

private lemma clip_entropy_strict {q c : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) :
    2 * c < 2 * (binEntropy q + c) +
      q * (-(2 * log ((1 - q) / q))) := by
  have hn : log (1 - q) < 0 :=
    Real.log_neg (sub_pos.mpr hq1) (sub_lt_self 1 hq0)
  rw [clip_entropy_identity hq0 hq1]
  linarith only [hn]

theorem clip_floor {T c q : ℝ} {R s W : ℝ → ℝ}
    (hs : BackwardSolution c T R s W)
    (he : tailLog W q (s q) = 2*(binEntropy q+c))
    (hq : q ∈ Ioc 0 T) (hr : 0 < threshold W q)
    (hm : surplus (truncate W q) 0 (threshold W q) = 1) :
    c < clipRate W q := by
  have hq' : q ∈ Ioo (0 : ℝ) (1/2) :=
    ⟨hq.1, lt_of_le_of_lt hq.2 hs.time.2⟩
  have hq1 : q < 1 := lt_trans hq'.2 (by norm_num)
  have hsq : 0 < s q := hs.pos q hq
  have hW : profileDomain W q := hs.profile_on hq.1
  have htr : profileDomain (truncate W q) 0 :=
    clip_profile hW hq1.le
  have hfree : freeCost W q (s q) = tailLog W q (s q) :=
    (envelope_max hq1.le hW hsq (hs.equation q hq)).1
  have hbound : freeCost (truncate W q) 0 (s q) ≤
      tailLog (truncate W q) 0 (threshold W q) :=
    (envelope_max zero_le_one htr hr hm).2 (s q) hsq
  have hR := hs.root q hq'
  have hval : integrand (W q) (s q) =
      -(2 * log ((1 - q) / q)) := by
    rw [hs.factor q hq, clip_integrand_factor hR.1 hsq]
    linarith only [hR.2]
  unfold clipRate
  apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  rw [mul_comm c (2 : ℝ)]
  refine lt_of_lt_of_le ?_ hbound
  rw [clip_freeCost_split hq.1.le hq1.le htr hsq, hfree, he, hval]
  exact clip_entropy_strict hq.1 hq1

end Projection
