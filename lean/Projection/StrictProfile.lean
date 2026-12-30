-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Rate

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private lemma positive_part_roots_contradiction {μ : Measure ℝ} {w : ℝ → ℝ}
    {a b : ℝ} (hab : a < b)
    (ha : Integrable (fun x => max (w x - a) 0) μ)
    (hb : Integrable (fun x => max (w x - b) 0) μ)
    (hfa : (∫ x, max (w x - a) 0 ∂μ) = 1)
    (hfb : (∫ x, max (w x - b) 0 ∂μ) = 1) : False := by
  have hle : (fun x => max (w x - b) 0) ≤ᵐ[μ]
      (fun x => max (w x - a) 0) := by
    exact Eventually.of_forall fun x =>
      max_le_max (sub_le_sub_left hab.le (w x)) le_rfl
  have heq : (fun x => max (w x - b) 0) =ᵐ[μ]
      (fun x => max (w x - a) 0) := by
    exact (integral_eq_iff_of_ae_le hb ha hle).mp (hfb.trans hfa.symm)
  have hz : (fun x => max (w x - a) 0) =ᵐ[μ] (fun _ => (0 : ℝ)) := by
    filter_upwards [heq] with x hx
    change max (w x - b) 0 = max (w x - a) 0 at hx
    change max (w x - a) 0 = 0
    rcases le_total (w x) b with h | h
    · exact hx.symm.trans (max_eq_right (sub_nonpos.mpr h))
    · rw [max_eq_left (sub_nonneg.mpr h),
        max_eq_left (sub_nonneg.mpr (hab.le.trans h))] at hx
      linarith
  have hzint : (∫ x, max (w x - a) 0 ∂μ) = 0 := by
    calc
      _ = ∫ _x : ℝ, (0 : ℝ) ∂μ := integral_congr_ae hz
      _ = 0 := by simp
  linarith

theorem positive_part_root {w : ℝ → ℝ} (hw : IntegrableOn w (Icc 0 1))
    (hn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ w x)
    (hm : 1 < ∫ x in Icc (0:ℝ) 1, w x) :
    ∃! s : ℝ, 0 < s ∧ (∫ x in Icc (0:ℝ) 1, max (w x - s) 0) = 1 := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let g : ℝ → ℝ → ℝ := fun s x => max (w x - s) 0
  let F : ℝ → ℝ := fun s => ∫ x, g s x ∂μ
  have hw' : Integrable w μ := hw
  have hmem : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Icc
  have hn' : ∀ᵐ x ∂μ, 0 ≤ w x := by
    filter_upwards [hmem] with x hx
    exact hn x hx
  have hmeas (s : ℝ) : AEStronglyMeasurable (g s) μ := by
    have hc : Continuous (fun y : ℝ => max (y - s) 0) := by
      fun_prop
    exact hc.comp_aestronglyMeasurable hw'.aestronglyMeasurable
  have hbound (s : ℝ) (hs : 0 ≤ s) : ∀ᵐ x ∂μ, ‖g s x‖ ≤ w x := by
    filter_upwards [hn'] with x hx
    change ‖max (w x - s) 0‖ ≤ w x
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ hs) hx
  have hint (s : ℝ) (hs : 0 ≤ s) : Integrable (g s) μ :=
    hw'.mono' (hmeas s) (hbound s hs)
  have hdom (l : Filter ℝ) [l.IsCountablyGenerated]
      (hl : ∀ᶠ s in l, 0 ≤ s) (v : ℝ → ℝ)
      (hv : ∀ x, Tendsto (fun s => g s x) l (𝓝 (v x))) :
      Tendsto F l (𝓝 (∫ x, v x ∂μ)) := by
    change Tendsto (fun s => ∫ x, g s x ∂μ) l (𝓝 (∫ x, v x ∂μ))
    refine tendsto_integral_filter_of_dominated_convergence w ?_ ?_ hw' ?_
    · exact Eventually.of_forall hmeas
    · filter_upwards [hl] with s hs
      exact hbound s hs
    · exact Eventually.of_forall hv
  have hcont : ContinuousOn F (Ici 0) := by
    intro s hs
    refine hdom (𝓝[Ici (0 : ℝ)] s) ?_ (g s) ?_
    · exact self_mem_nhdsWithin
    · intro x
      have hc : Continuous (fun r : ℝ => max (w x - r) 0) := by
        fun_prop
      exact (hc.tendsto s).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hlim' : Tendsto F atTop (𝓝 (∫ _x : ℝ, (0 : ℝ) ∂μ)) := by
      refine hdom atTop (eventually_ge_atTop (0 : ℝ)) (fun _ => 0) ?_
      intro x
      have hc : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds
      refine hc.congr' ?_
      filter_upwards [eventually_ge_atTop (w x)] with r hr
      exact (max_eq_right (sub_nonpos.mpr hr)).symm
    simpa using hlim'
  have hF0 : 1 < F 0 := by
    have heq : g 0 =ᵐ[μ] w := by
      filter_upwards [hn'] with x hx
      simp [g, max_eq_left hx]
    calc
      1 < ∫ x, w x ∂μ := hm
      _ = F 0 := integral_congr_ae heq.symm
  have hsmall : ∀ᶠ b in atTop, F b < 1 :=
    hlim.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))
  obtain ⟨b, hb, hFb⟩ :=
    ((eventually_ge_atTop (0 : ℝ)).and hsmall).exists
  have hcont' : ContinuousOn F (Icc 0 b) :=
    hcont.mono (fun _ hx => hx.1)
  obtain ⟨s, hs, hFs⟩ := intermediate_value_Icc' hb hcont'
    (show (1 : ℝ) ∈ Icc (F b) (F 0) from ⟨hFb.le, hF0.le⟩)
  have hspos : 0 < s := by
    refine lt_of_le_of_ne hs.1 ?_
    intro h
    rw [h, hFs] at hF0
    exact (lt_irrefl _ hF0)
  refine ⟨s, ⟨hspos, hFs⟩, ?_⟩
  rintro t ⟨ht, hFt⟩
  rcases lt_trichotomy t s with h | h | h
  · exact (positive_part_roots_contradiction (μ := μ) (w := w) h
      (hint t ht.le) (hint s hspos.le) hFt hFs).elim
  · exact h
  · exact (positive_part_roots_contradiction (μ := μ) (w := w) h
      (hint s hspos.le) (hint t ht.le) hFs hFt).elim

end Projection
