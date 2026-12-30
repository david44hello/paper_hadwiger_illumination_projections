-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.ClipMono
public import Projection.WeightedDifference
public import Projection.PrimalDual

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private lemma clip_regular {W : ℝ → ℝ} {y : ℝ}
    (hw : ContinuousOn W (Ioc 0 1))
    (hp : ∀ x ∈ Ioc (0:ℝ) 1, 0 < W x)
    (hy : y ∈ Ioc (0:ℝ) 1) :
    ContinuousOn (truncate W y) (Icc 0 1) ∧
      ∀ x ∈ Icc (0:ℝ) 1, 0 < truncate W y x := by
  have hmap : MapsTo (fun x => max x y) (Icc 0 1) (Ioc 0 1) := by
    intro x hx
    exact ⟨hy.1.trans_le (le_max_right x y), max_le hx.2 hy.2⟩
  have hmax : ContinuousOn (fun x : ℝ => max x y) (Icc 0 1) :=
    (continuous_id.max continuous_const).continuousOn
  exact ⟨hw.comp hmax hmap, fun x hx => hp _ (hmap hx)⟩

private lemma clip_max_zero_continuous {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 1)) :
    ContinuousOn (fun x => max (g x) 0) (Icc 0 1) := by
  have hmax : ContinuousOn (fun u : ℝ => max u 0) univ :=
    (continuous_id.max continuous_const).continuousOn
  exact hmax.comp hg (fun _ _ => mem_univ _)

private lemma clip_log_continuous {w : ℝ → ℝ} {s : ℝ}
    (hw : ContinuousOn w (Icc 0 1))
    (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < w x) (hs : 0 < s) :
    ContinuousOn (fun x => max (log (w x / s)) 0) (Icc 0 1) := by
  have hd : ContinuousOn (fun x => w x / s) (Icc 0 1) :=
    hw.div continuousOn_const (fun _ _ => hs.ne')
  exact clip_max_zero_continuous
    (hd.log (fun x hx => (div_pos (hp x hx) hs).ne'))

private lemma strict_integral_on_unit {g h : ℝ → ℝ} {r : ℝ}
    (hr₀ : 0 < r) (hr₁ : r ≤ 1)
    (hg : Integrable g (volume.restrict (Icc (0:ℝ) 1)))
    (hh : Integrable h (volume.restrict (Icc (0:ℝ) 1)))
    (hle : ∀ x ∈ Icc (0:ℝ) 1, g x ≤ h x)
    (hlt : ∀ x ∈ Ioo (0:ℝ) r, g x < h x) :
    (∫ x in Icc (0:ℝ) 1, g x) < ∫ x in Icc (0:ℝ) 1, h x := by
  have hsub : Ioo (0:ℝ) r ⊆ Icc 0 1 := by
    intro x hx
    exact ⟨hx.1.le, hx.2.le.trans hr₁⟩
  have hmeasure : 0 < volume.restrict (Icc (0:ℝ) 1) (Ioo 0 r) := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub,
      Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hr₀)
  have hnonneg : 0 ≤ᵐ[volume.restrict (Icc (0:ℝ) 1)]
      (fun x => h x - g x) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact sub_nonneg.mpr (hle x hx)
  have hdiff : 0 < ∫ x in Icc (0:ℝ) 1, h x - g x := by
    refine (integral_pos_iff_support_of_nonneg_ae hnonneg (hh.sub hg)).2 ?_
    refine lt_of_lt_of_le hmeasure (measure_mono ?_)
    intro x hx
    exact (sub_pos.mpr (hlt x hx)).ne'
  rw [integral_sub hh hg] at hdiff
  exact sub_pos.mp hdiff

theorem clip_strict {W : ℝ → ℝ} {T q r : ℝ} (hT : T ≤ 1)
    (hw : ContinuousOn W (Ioc 0 1)) (hp : ∀ x ∈ Ioc (0:ℝ) 1, 0 < W x)
    (hm : StrictAntiOn W (Ioc 0 T)) (hc : ∀ x ∈ Icc T 1, W x = W T)
    (hq : 0 < q) (hqr : q < r) (hr : r ≤ T)
    (he : ∀ y ∈ Ioc 0 T, 0 < threshold W y ∧ surplus (truncate W y) 0 (threshold W y) = 1) :
    clipRate W q < clipRate W r := by
  have hr₀ : 0 < r := hq.trans hqr
  have hr₁ : r ≤ 1 := hr.trans hT
  have hq₁ : q ≤ 1 := hqr.le.trans hr₁
  obtain ⟨hsq, heq⟩ := he q ⟨hq, hqr.le.trans hr⟩
  obtain ⟨hsr, her⟩ := he r ⟨hr₀, hr⟩
  obtain ⟨hcq, hpq⟩ := clip_regular hw hp ⟨hq, hq₁⟩
  obtain ⟨hcr, hpr⟩ := clip_regular hw hp ⟨hr₀, hr₁⟩
  have horder := truncated_order hm hq.le hr hqr
  have hclip : threshold W r < W r :=
    positive_clipping hT hm ⟨hr₀, hr⟩ hc her
  let z := optTest (truncate W r) (threshold W r)
  have hcz : ContinuousOn z (Icc 0 1) :=
    clipped_test_continuous hcr hpr
  have hopt (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      z x ∈ Ico 0 1 ∧
      truncate W r x * z x = max (truncate W r x - threshold W r) 0 ∧
      f (z x) = max (log (truncate W r x / threshold W r)) 0 :=
    optimal_test (W := truncate W r) (x := x) (hpr x hx) hsr
  have hz : MapsTo z (Icc 0 1) (Ico 0 1) := by
    intro x hx
    exact (hopt x hx).1
  have hzpos : ∀ x ∈ Ioo (0:ℝ) r, 0 < z x := by
    intro x hx
    have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hx.1.le, hx.2.le.trans hr₁⟩
    have hlt : threshold W r < truncate W r x := by
      simpa only [truncate, max_eq_right hx.2.le] using hclip
    change 0 < max (1 - threshold W r / truncate W r x) 0
    exact lt_of_lt_of_le
      (sub_pos.mpr ((div_lt_one (hpr x hx')).mpr hlt)) (le_max_left _ _)
  have hpair : (∫ x in Icc (0:ℝ) 1, truncate W r x * z x) = 1 := by
    refine Eq.trans ?_ her
    unfold surplus
    exact setIntegral_congr_fun measurableSet_Icc
      (fun x hx => (hopt x hx).2.1)
  have hcost : cost z = tailLog (truncate W r) 0 (threshold W r) := by
    unfold cost tailLog
    exact setIntegral_congr_fun measurableSet_Icc
      (fun x hx => (hopt x hx).2.2)
  have hiq : IntegrableOn (fun x => truncate W q x * z x) (Icc 0 1) :=
    (hcq.mul hcz).integrableOn_compact isCompact_Icc
  have hir : IntegrableOn (fun x => truncate W r x * z x) (Icc 0 1) :=
    (hcr.mul hcz).integrableOn_compact isCompact_Icc
  have hgain : 1 < ∫ x in Icc (0:ℝ) 1, truncate W q x * z x := by
    calc
      1 = ∫ x in Icc (0:ℝ) 1, truncate W r x * z x := hpair.symm
      _ < ∫ x in Icc (0:ℝ) 1, truncate W q x * z x := by
        refine strict_integral_on_unit hr₀ hr₁ hir hiq ?_ ?_
        · intro x hx
          have hxq : max x q ∈ Ioc (0:ℝ) 1 :=
            ⟨hq.trans_le (le_max_right x q), max_le hx.2 hq₁⟩
          have hle : truncate W r x ≤ truncate W q x := by
            simpa only [truncate, max_assoc, max_eq_right hqr.le, max_self]
              using horder.1 (max x q) hxq
          exact mul_le_mul_of_nonneg_right hle (hz hx).1
        · intro x hx
          exact mul_lt_mul_of_pos_right (horder.2 x hx) (hzpos x hx)
  have hfc : ContinuousOn (fun x => f (z x)) (Icc (0:ℝ) 1) := by
    refine (clip_log_continuous hcr hpr hsr).congr ?_
    intro x hx
    exact (hopt x hx).2.2
  have hi₂ : IntegrableOn (fun x => f (z x)) (Icc 0 1) :=
    hfc.integrableOn_compact isCompact_Icc
  have hi₃ : IntegrableOn
      (fun x => max (truncate W q x - threshold W q) 0) (Icc 0 1) := by
    have hconst : ContinuousOn (fun _ : ℝ => threshold W q) (Icc 0 1) :=
      continuousOn_const
    have hsub : ContinuousOn
        (fun x => truncate W q x - threshold W q) (Icc 0 1) :=
      hcq.sub hconst
    exact (clip_max_zero_continuous hsub).integrableOn_compact isCompact_Icc
  have hi₄ : IntegrableOn
      (fun x => max (log (truncate W q x / threshold W q)) 0) (Icc 0 1) :=
    (clip_log_continuous hcq hpq hsq).integrableOn_compact isCompact_Icc
  have hlt := larger_cost (w := truncate W q) (z := z)
    hsq hpq hz hiq hi₂ hi₃ hi₄ heq hgain
  rw [hcost] at hlt
  unfold clipRate
  exact div_lt_div_of_pos_right hlt (by norm_num)

end Projection
