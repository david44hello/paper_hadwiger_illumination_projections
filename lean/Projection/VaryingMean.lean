-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Envelope

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private theorem varyingMean_continuousAt {α : Type*} [TopologicalSpace α]
    {f g : α → ℝ} {a : α} (hf : ContinuousAt f a) (hg : ContinuousAt g a)
    (hf0 : 0 < f a) (hg0 : 0 < g a) :
    ContinuousAt (fun x => integrand (f x) (g x)) a := by
  have hz : ContinuousAt (fun _ : α => (0 : ℝ)) a := continuousAt_const
  unfold integrand
  exact (((hf.div hg hg0.ne').log (div_pos hf0 hg0).ne').max hz).sub
    (((hf.sub hg).max hz).div hg hg0.ne')

private theorem varyingMean_dist {t y x : ℝ} (hx : x ∈ uIcc t y) :
    dist x t ≤ dist y t := by
  rcases le_total t y with h | h
  · rw [uIcc_of_le h] at hx
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact sub_le_sub hx.2 le_rfl
  · rw [uIcc_of_ge h] at hx
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2),
      abs_of_nonpos (sub_nonpos.mpr h)]
    exact neg_le_neg (sub_le_sub hx.1 le_rfl)

private theorem varyingMean_bound {g : ℝ → ℝ} {a b c r : ℝ}
    (hne : b ≠ a) (hg : IntervalIntegrable g volume a b)
    (h : ∀ x ∈ uIcc a b, ‖g x - c‖ ≤ r) :
    dist ((b - a)⁻¹ * ∫ x in a..b, g x) c ≤ r := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hne
  have hc : IntervalIntegrable (fun _ : ℝ => c) volume a b :=
    intervalIntegrable_const
  have hsub :
      (b - a)⁻¹ * (∫ x in a..b, g x) - c =
        (b - a)⁻¹ * (∫ x in a..b, g x - c) := by
    rw [intervalIntegral.integral_sub hg hc, intervalIntegral.integral_const,
      smul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hba, one_mul]
  have hi : ‖∫ x in a..b, g x - c‖ ≤ r * |b - a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    apply h x
    first
    | exact hx
    | exact ⟨hx.1.le, hx.2⟩
  rw [dist_eq_norm, hsub, norm_mul, norm_inv, Real.norm_eq_abs]
  calc
    _ ≤ |b - a|⁻¹ * (r * |b - a|) :=
      mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr (abs_nonneg _))
    _ = r := by
      rw [mul_comm r, ← mul_assoc, inv_mul_cancel₀ (abs_pos.mpr hba).ne',
        one_mul]

theorem mean_integrand {W s : ℝ → ℝ} {t : ℝ}
    (hw : ContinuousOn W (Ioc 0 1)) (ht : t ∈ Ioo 0 1) (hs : ContinuousAt s t) (hw0 : 0 < W t) (hs0 : 0 < s t) :
    Tendsto (fun y : ℝ => (y-t)⁻¹ * ∫ x in t..y, integrand (W x) (s y))
      (𝓝[≠] t) (𝓝 (integrand (W t) (s t))) := by
  have hWt : ContinuousAt W t :=
    hw.continuousAt (Ioc_mem_nhds ht.1 ht.2)
  have hfst : ContinuousAt (Prod.fst : ℝ × ℝ → ℝ) (t, t) :=
    continuous_fst.continuousAt
  have hsnd : ContinuousAt (Prod.snd : ℝ × ℝ → ℝ) (t, t) :=
    continuous_snd.continuousAt
  have hpair :
      ContinuousAt (fun p : ℝ × ℝ => integrand (W p.1) (s p.2)) (t, t) :=
    varyingMean_continuousAt (hWt.comp hfst) (hs.comp hsnd) hw0 hs0
  have hWpos : W ⁻¹' Ioi 0 ∈ 𝓝 t :=
    hWt.preimage_mem_nhds (Ioi_mem_nhds hw0)
  have hspos : s ⁻¹' Ioi 0 ∈ 𝓝 t :=
    hs.preimage_mem_nhds (Ioi_mem_nhds hs0)
  have hlocal : Ioo (0 : ℝ) 1 ∩ (W ⁻¹' Ioi 0 ∩ s ⁻¹' Ioi 0) ∈ 𝓝 t :=
    inter_mem (isOpen_Ioo.mem_nhds ht) (inter_mem hWpos hspos)
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp hlocal
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.continuousAt_iff.mp hpair (ε / 2) (half_pos hε)
  have hnb : Metric.ball t r ∩ Metric.ball t δ ∈ 𝓝[≠] t :=
    mem_nhdsWithin_of_mem_nhds
      (inter_mem (Metric.ball_mem_nhds t hr) (Metric.ball_mem_nhds t hδ))
  filter_upwards [hnb, self_mem_nhdsWithin] with y hy hyne
  have hne : y ≠ t := hyne
  have hyr : dist y t < r := Metric.mem_ball.mp hy.1
  have hyδ : dist y t < δ := Metric.mem_ball.mp hy.2
  have hsy : 0 < s y := (hrsub hy.1).2.2
  have hloc (x : ℝ) (hx : x ∈ uIcc t y) :
      x ∈ Ioo (0 : ℝ) 1 ∧ 0 < W x ∧ 0 < s x :=
    hrsub (Metric.mem_ball.mpr ((varyingMean_dist hx).trans_lt hyr))
  have hcont : ContinuousOn (fun x => integrand (W x) (s y)) (uIcc t y) := by
    intro x hx
    obtain ⟨hxI, hxW, _⟩ := hloc x hx
    have hWx : ContinuousAt W x :=
      hw.continuousAt (Ioc_mem_nhds hxI.1 hxI.2)
    have hconst : ContinuousAt (fun _ : ℝ => s y) x :=
      continuousAt_const
    exact (varyingMean_continuousAt hWx hconst hxW hsy).continuousWithinAt
  have hint : IntervalIntegrable (fun x => integrand (W x) (s y)) volume t y :=
    hcont.intervalIntegrable
  refine lt_of_le_of_lt
    (varyingMean_bound (c := integrand (W t) (s t)) (r := ε / 2) hne hint ?_)
    (half_lt_self hε)
  intro x hx
  have hp : dist (x, y) (t, t) < δ := by
    rw [Prod.dist_eq]
    change max (dist x t) (dist y t) < δ
    rw [max_eq_right (varyingMean_dist hx)]
    exact hyδ
  have hxy : dist (integrand (W x) (s y)) (integrand (W t) (s t)) < ε / 2 :=
    @hclose (x, y) hp
  rw [dist_eq_norm] at hxy
  exact hxy.le

end Projection
