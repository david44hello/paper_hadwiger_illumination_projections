-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Cutoff

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private lemma suffix_max_integrable {W : ℝ → ℝ} {a u : ℝ}
    (hw : IntegrableOn W (Icc a 1)) (hu : 0 < u) :
    IntegrableOn (fun x => max (W x - u) 0) (Icc a 1) := by
  unfold IntegrableOn at hw ⊢
  have hc : Continuous (fun z : ℝ => max (z - u) 0) := by
    fun_prop
  refine hw.norm.mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact hc.comp_aestronglyMeasurable hw.aestronglyMeasurable
  · rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (le_max_right _ _)]
    exact max_le ((sub_le_self _ hu.le).trans (le_abs_self _)) (abs_nonneg _)

private lemma suffix_surplus_anti {W : ℝ → ℝ} {a u v : ℝ}
    (hw : IntegrableOn W (Icc a 1)) (hu : 0 < u) (huv : u ≤ v) :
    surplus W a v ≤ surplus W a u := by
  unfold surplus
  exact integral_mono (suffix_max_integrable hw (hu.trans_le huv))
    (suffix_max_integrable hw hu)
    (fun x => max_le_max (sub_le_sub_left huv (W x)) le_rfl)

private lemma suffix_surplus_tendsto {W : ℝ → ℝ} {a t u : ℝ}
    (hw : IntegrableOn W (Icc a 1)) (hat : a < t) (hu : 0 < u) :
    Tendsto (fun y => surplus W y u) (𝓝 t) (𝓝 (surplus W t u)) := by
  let μ : Measure ℝ := volume.restrict (Icc a 1)
  let g : ℝ → ℝ := fun x => max (W x - u) 0
  let F : ℝ → ℝ → ℝ := fun y => (Ici y).indicator g
  have hg : Integrable g μ := suffix_max_integrable hw hu
  have hneq : ∀ᵐ x ∂μ, x ≠ t := by
    apply ae_restrict_of_ae
    simp [ae_iff]
  have hlim : Tendsto (fun y => ∫ x, F y x ∂μ) (𝓝 t)
      (𝓝 (∫ x, F t x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => ‖g x‖) ?_ ?_ hg.norm ?_
    · exact Eventually.of_forall fun y =>
        hg.aestronglyMeasurable.indicator measurableSet_Ici
    · refine Eventually.of_forall fun y => Eventually.of_forall fun x => ?_
      by_cases h : y ≤ x <;> simp [F, Set.indicator, h]
    · filter_upwards [hneq] with x hx
      apply tendsto_const_nhds.congr'
      rcases lt_or_gt_of_ne hx with h | h
      · filter_upwards [Ioi_mem_nhds h] with y hy
        have hxy : x < y := hy
        simp [F, Set.indicator, not_le.mpr h, not_le.mpr hxy]
      · filter_upwards [Iio_mem_nhds h] with y hy
        have hyx : y < x := hy
        simp [F, Set.indicator, h.le, hyx.le]
  have heq (y : ℝ) (hy : a ≤ y) :
      (∫ x, F y x ∂μ) = surplus W y u := by
    have hs : Ici y ∩ Icc a 1 = Icc y 1 := by
      ext x
      constructor
      · intro hx
        exact ⟨hx.1, hx.2.2⟩
      · intro hx
        exact ⟨hx.1, hy.trans hx.1, hx.2⟩
    dsimp only [F, μ, g, surplus]
    rw [integral_indicator measurableSet_Ici,
        Measure.restrict_restrict measurableSet_Ici, hs]
  rw [heq t hat.le] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioi_mem_nhds hat] with y hy
  exact heq y (le_of_lt hy)

theorem suffix_regular {T : ℝ} {W s : ℝ → ℝ}
    (ht : T < 1) (hw : ∀ a ∈ Ioc 0 T, IntegrableOn W (Icc a 1))
    (hp : ∀ a ∈ Ioc 0 T, 0 < s a)
    (he : ∀ a ∈ Ioc 0 T, surplus W a (s a) = 1)
    (hu : ∀ a ∈ Ioc 0 T, ∀ u, 0 < u → surplus W a u = 1 → u = s a)
    (ha : AntitoneOn s (Ioc 0 T)) : ContinuousOn s (Ioc 0 T) := by
  intro t ht'
  have hhalf : t / 2 ∈ Ioc 0 T :=
    ⟨half_pos ht'.1, (half_lt_self ht'.1).le.trans ht'.2⟩
  have hlim (u : ℝ) (hu0 : 0 < u) :
      Tendsto (fun y => surplus W y u) (𝓝[Ioc 0 T] t)
        (𝓝 (surplus W t u)) :=
    (suffix_surplus_tendsto (hw _ hhalf) (half_lt_self ht'.1) hu0).mono_left
      nhdsWithin_le_nhds
  change Tendsto s (𝓝[Ioc 0 T] t) (𝓝 (s t))
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨u, hlow, hus⟩ :=
      exists_between (max_lt (hp t ht') hb)
    have hu0 : 0 < u := (le_max_left _ _).trans_lt hlow
    have hbu : b < u := (le_max_right _ _).trans_lt hlow
    have hcmp := suffix_surplus_anti (hw t ht') hu0 hus.le
    rw [he t ht'] at hcmp
    have hstrict : 1 < surplus W t u :=
      lt_of_le_of_ne hcmp (fun h => hus.ne (hu t ht' u hu0 h.symm))
    have hev := (tendsto_order.1 (hlim u hu0)).1 1 hstrict
    filter_upwards [self_mem_nhdsWithin, hev] with y hy hyu
    refine hbu.trans (lt_of_not_ge fun hle => ?_)
    have hcmp' := suffix_surplus_anti (hw y hy) (hp y hy) hle
    rw [he y hy] at hcmp'
    exact (not_lt_of_ge hcmp') hyu
  · intro b hb
    obtain ⟨u, hsu, hub⟩ := exists_between hb
    have hu0 : 0 < u := (hp t ht').trans hsu
    have hcmp := suffix_surplus_anti (hw t ht') (hp t ht') hsu.le
    rw [he t ht'] at hcmp
    have hstrict : surplus W t u < 1 :=
      lt_of_le_of_ne hcmp (fun h => hsu.ne (hu t ht' u hu0 h).symm)
    have hev := (tendsto_order.1 (hlim u hu0)).2 1 hstrict
    filter_upwards [self_mem_nhdsWithin, hev] with y hy hyu
    refine lt_trans (lt_of_not_ge fun hle => ?_) hub
    have hcmp' := suffix_surplus_anti (hw y hy) hu0 hle
    rw [he y hy] at hcmp'
    exact (not_lt_of_ge hcmp') hyu

end Projection
