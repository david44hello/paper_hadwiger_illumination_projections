-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.BackwardFacts
public import Projection.BackwardUpper
public import Projection.WIntegrable
public import Projection.MassRoot

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private lemma endpoint_level_limit {T M : ℝ} {s : ℝ → ℝ}
    (hT : 0 < T) (ha : StrictAntiOn s (Ioc 0 T))
    (hb : ∀ t ∈ Ioc 0 T, s t ≤ M) :
    ∃ u : ℝ, s T ≤ u ∧ Tendsto s (𝓝[>] 0) (𝓝 u) := by
  let A : Set ℝ := s '' Ioc 0 T
  have hm : s T ∈ A := ⟨T, ⟨hT, le_rfl⟩, rfl⟩
  have hbd : BddAbove A := by
    refine ⟨M, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hb t ht
  refine ⟨sSup A, le_csSup hbd hm, tendsto_order.2 ⟨?_, ?_⟩⟩
  · intro b hbl
    have hex : ∃ y ∈ Ioc 0 T, b < s y := by
      by_contra h
      apply (not_le_of_gt hbl)
      refine csSup_le ⟨s T, hm⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      exact le_of_not_gt (fun hby => h ⟨y, hy, hby⟩)
    obtain ⟨y, hy, hby⟩ := hex
    filter_upwards [Ioo_mem_nhdsGT hy.1] with t ht
    exact hby.trans (ha ⟨ht.1, ht.2.le.trans hy.2⟩ hy ht.2)
  · intro b hbu
    filter_upwards [Ioo_mem_nhdsGT hT] with t ht
    have hmem : s t ∈ A := ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩
    exact (le_csSup hbd hmem).trans_lt hbu

private lemma endpoint_max_zero {g : ℝ → ℝ} {A : Set ℝ}
    (hg : ContinuousOn g A) :
    ContinuousOn (fun x => max (g x) 0) A := by
  intro x hx
  have h : ContinuousAt (fun y : ℝ => max y 0) (g x) :=
    continuousAt_id.max continuousAt_const
  exact h.tendsto.comp (hg x hx)

private lemma endpoint_entropy_continuous : Continuous Real.binEntropy := by
  first
  | fun_prop
  | exact Real.binEntropy_continuous
  | exact continuous_binEntropy
  | simp only [Real.binEntropy, Real.log_inv, one_div, mul_neg, neg_mul]
    fun_prop

private lemma endpoint_integral_limit {T u : ℝ} {s W : ℝ → ℝ}
    (hT : 0 < T) (hsu : Tendsto s (𝓝[>] 0) (𝓝 u))
    (F : ℝ → ℝ → ℝ) (B : ℝ → ℝ)
    (hB : IntegrableOn B (Ioc 0 1))
    (hF : ∀ t ∈ Ioc 0 T,
      ContinuousOn (fun x => F (W x) (s t)) (Ioc 0 1))
    (hbound : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioc (0 : ℝ) 1,
      0 ≤ F (W x) (s t) ∧ F (W x) (s t) ≤ B x)
    (hlim : ∀ x ∈ Ioc (0 : ℝ) 1, ContinuousAt (F (W x)) u) :
    Tendsto (fun t => ∫ x in Icc t 1, F (W x) (s t)) (𝓝[>] 0)
      (𝓝 (∫ x in Icc (0 : ℝ) 1, F (truncate W 0 x) u)) := by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let G : ℝ → ℝ → ℝ :=
    fun t => (Icc t 1).indicator (fun x => F (W x) (s t))
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc 0 T := by
    filter_upwards [Ioo_mem_nhdsGT hT] with t ht'
    exact ⟨ht'.1, ht'.2.le⟩
  have hx : ∀ᵐ x ∂μ, x ∈ Ioc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioc
  have hmeas : ∀ᶠ t in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (G t) μ := by
    filter_upwards [ht] with t ht'
    have hm : AEStronglyMeasurable (fun x => F (W x) (s t)) μ :=
      (hF t ht').aestronglyMeasurable measurableSet_Ioc
    exact hm.indicator measurableSet_Icc
  have hdom : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂μ, ‖G t x‖ ≤ B x := by
    filter_upwards [ht] with t ht'
    filter_upwards [hx] with x hx'
    obtain ⟨hn, hb⟩ := hbound t ht' x hx'
    by_cases hxt : x ∈ Icc t (1 : ℝ)
    · dsimp only [G]
      rw [Set.indicator_of_mem hxt, Real.norm_eq_abs, abs_of_nonneg hn]
      exact hb
    · dsimp only [G]
      rw [Set.indicator_of_notMem hxt, norm_zero]
      exact hn.trans hb
  have hpt : ∀ᵐ x ∂μ, Tendsto (fun t => G t x) (𝓝[>] (0 : ℝ))
      (𝓝 (F (truncate W 0 x) u)) := by
    filter_upwards [hx] with x hx'
    rw [truncate, max_eq_left hx'.1.le]
    refine ((hlim x hx').tendsto.comp hsu).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hx'.1] with t htx
    have hxt : x ∈ Icc t (1 : ℝ) := ⟨htx.2.le, hx'.2⟩
    simp only [Function.comp_apply, G, Set.indicator_of_mem hxt]
  have hBi : Integrable B μ := hB
  have hconv : Tendsto (fun t => ∫ x, G t x ∂μ) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x, F (truncate W 0 x) u ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence B hmeas hdom hBi hpt
  have heq : (∫ x in Icc (0 : ℝ) 1, F (truncate W 0 x) u) =
      ∫ x, F (truncate W 0 x) u ∂μ := by
    dsimp only [μ]
    rw [integral_Icc_eq_integral_Ioc]
  rw [heq]
  refine hconv.congr' ?_
  filter_upwards [ht] with t ht'
  have hsub : Icc t 1 ⊆ Ioc (0 : ℝ) 1 := by
    intro x hx'
    exact ⟨ht'.1.trans_le hx'.1, hx'.2⟩
  dsimp only [G, μ]
  rw [integral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr hsub]

theorem endpoint_mass {T c : ℝ} {R s W : ℝ → ℝ}
    (hc : 0 < c) (hs : BackwardSolution c T R s W)
    (he : ∀ t ∈ Ioc 0 T, tailLog W t (s t) = 2*(binEntropy t+c)) :
    ∃ u, 0 < u ∧ surplus (truncate W 0) 0 u = 1 ∧ tailLog (truncate W 0) 0 u = 2*c := by
  have hT : T ∈ Ioc (0 : ℝ) T := ⟨hs.time.1, le_rfl⟩
  have hpT : 0 < s T := hs.pos T hT
  obtain ⟨u, hTu, hsu⟩ :=
    endpoint_level_limit hs.time.1 hs.decreasing.1 (backward_upper hc hs he)
  have hu : 0 < u := hpT.trans_le hTu
  have hW : Integrable W (volume.restrict (Ioc (0 : ℝ) 1)) :=
    W_integrable hc hs he
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc 0 T := by
    filter_upwards [Ioo_mem_nhdsGT hs.time.1] with t ht'
    exact ⟨ht'.1, ht'.2.le⟩
  refine ⟨u, hu, ?_, ?_⟩
  · have hmass : Tendsto (fun t => surplus W t (s t)) (𝓝[>] (0 : ℝ))
        (𝓝 (surplus (truncate W 0) 0 u)) := by
      unfold surplus
      refine endpoint_integral_limit (W := W) hs.time.1 hsu
        (fun w v => max (w - v) 0) W hW ?_ ?_ ?_
      · intro t _
        have hsub : ContinuousOn (fun x => W x - s t) (Ioc 0 1) :=
          hs.weight.sub continuousOn_const
        exact endpoint_max_zero hsub
      · intro t ht' x hx
        exact ⟨le_max_right _ _,
          max_le (sub_le_self _ (hs.pos t ht').le) (hs.positive x hx).le⟩
      · intro x _
        have hsub : ContinuousAt (fun v : ℝ => W x - v) u :=
          continuousAt_const.sub continuousAt_id
        exact hsub.max continuousAt_const
    refine tendsto_nhds_unique hmass ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht] with t ht'
    exact (hs.equation t ht').symm
  · have hB : IntegrableOn (fun x => W x / s T) (Ioc 0 1) := by
      unfold IntegrableOn
      simp only [div_eq_mul_inv]
      exact hW.mul_const (s T)⁻¹
    have hlog : Tendsto (fun t => tailLog W t (s t)) (𝓝[>] (0 : ℝ))
        (𝓝 (tailLog (truncate W 0) 0 u)) := by
      unfold tailLog
      refine endpoint_integral_limit (W := W) hs.time.1 hsu
        (fun w v => max (log (w / v)) 0) (fun x => W x / s T) hB ?_ ?_ ?_
      · intro t ht'
        have hq : ContinuousOn (fun x => W x / s t) (Ioc 0 1) :=
          hs.weight.div continuousOn_const (fun _ _ => (hs.pos t ht').ne')
        have hl : ContinuousOn (fun x => log (W x / s t)) (Ioc 0 1) :=
          hq.log (fun x hx => (div_pos (hs.positive x hx) (hs.pos t ht')).ne')
        exact endpoint_max_zero hl
      · intro t ht' x hx
        have hp := hs.positive x hx
        have hst := hs.pos t ht'
        have hle : s T ≤ s t := hs.decreasing.1.antitoneOn ht' hT ht'.2
        have hd : W x / s t ≤ W x / s T :=
          div_le_div_of_nonneg_left hp.le hpT hle
        have hl : log (W x / s t) ≤ W x / s t :=
          (Real.log_le_sub_one_of_pos (div_pos hp hst)).trans
            (sub_le_self _ zero_le_one)
        exact ⟨le_max_right _ _, max_le (hl.trans hd) (div_pos hp hpT).le⟩
      · intro x hx
        have hq : ContinuousAt (fun v : ℝ => W x / v) u :=
          continuousAt_const.div continuousAt_id hu.ne'
        have hl : ContinuousAt (fun v : ℝ => log (W x / v)) u :=
          hq.log (div_pos (hs.positive x hx) hu).ne'
        exact hl.max continuousAt_const
    have hcont : Continuous (fun t : ℝ => 2 * (binEntropy t + c)) :=
      continuous_const.mul (endpoint_entropy_continuous.add continuous_const)
    have hcost : Tendsto (fun t : ℝ => 2 * (binEntropy t + c))
        (𝓝[>] (0 : ℝ)) (𝓝 (2 * (binEntropy 0 + c))) :=
      hcont.continuousWithinAt
    rw [Real.binEntropy_zero, zero_add] at hcost
    refine tendsto_nhds_unique hlog (hcost.congr' ?_)
    filter_upwards [ht] with t ht'
    exact (he t ht').symm

end Projection
