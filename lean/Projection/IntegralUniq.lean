-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Rate

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private lemma segment_integrable {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hc : ContinuousOn g (Icc a b)) :
    IntervalIntegrable g volume a b := by
  apply ContinuousOn.intervalIntegrable
  rwa [uIcc_of_le hab]

private lemma integral_pos_of_left_endpoint {g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hc : ContinuousOn g (Icc a b))
    (hn : ∀ u, 0 ≤ g u) (hp : 0 < g a) :
    0 < ∫ u in a..b, g u := by
  have hca : ContinuousWithinAt g (Icc a b) a :=
    hc a ⟨le_rfl, hab.le⟩
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.continuousWithinAt_iff.mp hca (g a / 2) (half_pos hp)
  obtain ⟨c, hac, hcmin⟩ :=
    exists_between (lt_min hab (show a < a + δ by linarith))
  have hcb : c < b := (lt_min_iff.mp hcmin).1
  have hcd : c < a + δ := (lt_min_iff.mp hcmin).2
  have haci : IntervalIntegrable g volume a c :=
    segment_integrable hac.le
      (hc.mono (Icc_subset_Icc le_rfl hcb.le))
  have hcbi : IntervalIntegrable g volume c b :=
    segment_integrable hcb.le
      (hc.mono (Icc_subset_Icc hac.le le_rfl))
  have hconst : IntervalIntegrable (fun _ : ℝ => g a / 2) volume a c :=
    continuous_const.intervalIntegrable _ _
  have hlow : (∫ _u in a..c, g a / 2) ≤ ∫ u in a..c, g u := by
    apply intervalIntegral.integral_mono_on hac.le hconst haci
    intro u hu
    have hud : dist u a < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
      linarith [hu.2]
    have huab : u ∈ Icc a b := ⟨hu.1, hu.2.trans hcb.le⟩
    have hd := @hclose u huab hud
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).1]
  have hpos : 0 < ∫ _u in a..c, g a / 2 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    exact mul_pos (sub_pos.mpr hac) (half_pos hp)
  have hnonneg : 0 ≤ ∫ u in c..b, g u :=
    intervalIntegral.integral_nonneg hcb.le (fun u _ => hn u)
  rw [← intervalIntegral.integral_add_adjacent_intervals haci hcbi]
  exact add_pos_of_pos_of_nonneg (hpos.trans_le hlow) hnonneg

theorem profile_decreasing {R s W : ℝ → ℝ} {T : ℝ} (ht : T < 1)
    (hc : ContinuousOn W (Set.Ioc 0 1))
    (hs : ∀ t ∈ Set.Ioc (0:ℝ) T, 0 < s t)
    (hr : ∀ t ∈ Set.Ioc (0:ℝ) T, 1 < R t ∧ W t = R t * s t)
    (hR : StrictAntiOn R (Set.Ioc 0 T))
    (he : ∀ t ∈ Set.Ioc (0:ℝ) T, (∫ x in Icc t 1, max (W x - s t) 0) = 1) :
    StrictAntiOn s (Set.Ioc 0 T) ∧ StrictAntiOn W (Set.Ioc 0 T) := by
  let G : ℝ → ℝ → ℝ := fun t u => max (W u - s t) 0
  have hcont (t a b : ℝ) (ha : 0 < a) (hb : b ≤ 1) :
      ContinuousOn (G t) (Icc a b) := by
    have hw : ContinuousOn W (Icc a b) :=
      hc.mono (fun u hu => ⟨ha.trans_le hu.1, hu.2.trans hb⟩)
    have hsconst : ContinuousOn (fun _ : ℝ => s t) (Icc a b) :=
      continuousOn_const
    have hd : ContinuousOn (fun u => W u - s t) (Icc a b) :=
      hw.sub hsconst
    have hhalf : ContinuousOn (fun _ : ℝ => (1 / 2 : ℝ)) (Icc a b) :=
      continuousOn_const
    have hmax (z : ℝ) : max z 0 = (z + ‖z‖) * (1 / 2 : ℝ) := by
      rw [Real.norm_eq_abs]
      rcases le_total 0 z with hz | hz
      · rw [max_eq_left hz, abs_of_nonneg hz]
        ring
      · rw [max_eq_right hz, abs_of_nonpos hz]
        ring
    change ContinuousOn (fun u => max (W u - s t) 0) (Icc a b)
    simp only [hmax]
    exact (hd.add hd.norm).mul hhalf
  have htotal (t : ℝ) (ht' : t ∈ Ioc (0 : ℝ) T) :
      (∫ u in t..1, G t u) = 1 := by
    rw [intervalIntegral.integral_of_le (ht'.2.trans ht.le),
      ← integral_Icc_eq_integral_Ioc]
    exact he t ht'
  have hsanti : StrictAntiOn s (Set.Ioc 0 T) := by
    intro x hx y hy hxy
    apply lt_of_not_ge
    intro hle
    have hy1 : y ≤ 1 := hy.2.trans ht.le
    have hwx : s x < W x := by
      rw [(hr x hx).2]
      simpa only [one_mul] using
        mul_lt_mul_of_pos_right (hr x hx).1 (hs x hx)
    have hpos : 0 < G x x := by
      exact lt_of_lt_of_le (sub_pos.mpr hwx) (le_max_left _ _)
    have hfront : 0 < ∫ u in x..y, G x u :=
      integral_pos_of_left_endpoint hxy (hcont x x y hx.1 hy1)
        (fun u => le_max_right _ _) hpos
    have hxyi : IntervalIntegrable (G x) volume x y :=
      segment_integrable hxy.le (hcont x x y hx.1 hy1)
    have hyxi : IntervalIntegrable (G x) volume y 1 :=
      segment_integrable hy1 (hcont x y 1 hy.1 le_rfl)
    have hyyi : IntervalIntegrable (G y) volume y 1 :=
      segment_integrable hy1 (hcont y y 1 hy.1 le_rfl)
    have htail : (∫ u in y..1, G y u) ≤ ∫ u in y..1, G x u := by
      apply intervalIntegral.integral_mono_on hy1 hyyi hyxi
      intro u _
      exact max_le_max (sub_le_sub_left hle (W u)) le_rfl
    have hsplit :=
      intervalIntegral.integral_add_adjacent_intervals hxyi hyxi
    rw [htotal x hx] at hsplit
    rw [htotal y hy] at htail
    linarith only [hfront, htail, hsplit]
  refine ⟨hsanti, ?_⟩
  intro x hx y hy hxy
  rw [(hr y hy).2, (hr x hx).2]
  calc
    R y * s y < R x * s y :=
      mul_lt_mul_of_pos_right (hR hx hy hxy) (hs y hy)
    _ < R x * s x :=
      mul_lt_mul_of_pos_left (hsanti hx hy hxy)
        (lt_trans zero_lt_one (hr x hx).1)

end Projection
