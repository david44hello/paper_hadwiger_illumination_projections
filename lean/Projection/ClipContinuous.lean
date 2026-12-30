-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.MassRoot

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private lemma clip_max_zero_continuous {α : Type*} [TopologicalSpace α]
    {s : Set α} {g : α → ℝ} (hg : ContinuousOn g s) :
    ContinuousOn (fun x => max (g x) 0) s := by
  have hm : Continuous (fun r : ℝ => max r 0) := by fun_prop
  have hmap : MapsTo g s univ := by
    intro x hx
    exact mem_univ _
  exact hm.continuousOn.comp hg hmap

private lemma clip_section_continuous {T : ℝ} {F : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2)
      ((Ioc 0 T) ×ˢ (Icc 0 1))) {y : ℝ} (hy : y ∈ Ioc 0 T) :
    ContinuousOn (F y) (Icc 0 1) := by
  have hc : Continuous (fun x : ℝ => (y, x)) := by fun_prop
  have hm : MapsTo (fun x : ℝ => (y, x)) (Icc 0 1)
      ((Ioc 0 T) ×ˢ (Icc 0 1)) := by
    intro x hx
    exact ⟨hy, hx⟩
  exact hf.comp hc.continuousOn hm

private lemma clip_integral_continuous {T : ℝ} {F : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2)
      ((Ioc 0 T) ×ˢ (Icc 0 1))) :
    ContinuousOn (fun y => ∫ x in Icc (0 : ℝ) 1, F y x) (Ioc 0 T) := by
  intro y hy
  have hy0 : 0 < y / 2 := half_pos hy.1
  have hy2 : y / 2 < y := half_lt_self hy.1
  have hsub : Icc (y / 2) T ⊆ Ioc 0 T := by
    intro z hz
    exact ⟨hy0.trans_le hz.1, hz.2⟩
  let K := (Icc (y / 2) T) ×ˢ (Icc (0 : ℝ) 1)
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hks : K ⊆ (Ioc 0 T) ×ˢ (Icc 0 1) := by
    intro p hp
    exact ⟨hsub hp.1, hp.2⟩
  have hbound : BddAbove ((fun p : ℝ × ℝ => ‖F p.1 p.2‖) '' K) :=
    (hk.image_of_continuousOn (hf.norm.mono hks)).bddAbove
  obtain ⟨C, hC⟩ := hbound
  have hev : ∀ᶠ z in 𝓝[Ioc 0 T] y, z ∈ Icc (y / 2) T := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hy2)] with z hz hz'
    exact ⟨le_of_lt hz', hz.2⟩
  have hae : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), x ∈ Icc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Icc
  have hm : ∀ᶠ z in 𝓝[Ioc 0 T] y,
      AEStronglyMeasurable (F z) (volume.restrict (Icc (0 : ℝ) 1)) := by
    filter_upwards [hev] with z hz
    have hi : IntegrableOn (F z) (Icc 0 1) :=
      (clip_section_continuous hf (hsub hz)).integrableOn_compact isCompact_Icc
    exact hi.aestronglyMeasurable
  have hb : ∀ᶠ z in 𝓝[Ioc 0 T] y,
      ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), ‖F z x‖ ≤ C := by
    filter_upwards [hev] with z hz
    filter_upwards [hae] with x hx
    exact hC (show ‖F z x‖ ∈ (fun p : ℝ × ℝ => ‖F p.1 p.2‖) '' K from
      ⟨(z, x), ⟨hz, hx⟩, rfl⟩)
  have hi : IntegrableOn (fun _ : ℝ => C) (Icc 0 1) :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  have hl : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1),
      Tendsto (fun z => F z x) (𝓝[Ioc 0 T] y) (𝓝 (F y x)) := by
    filter_upwards [hae] with x hx
    have hc : Continuous (fun z : ℝ => (z, x)) := by fun_prop
    have hmap : MapsTo (fun z : ℝ => (z, x)) (Ioc 0 T)
        ((Ioc 0 T) ×ˢ (Icc 0 1)) := by
      intro z hz
      exact ⟨hz, hx⟩
    have hc' : ContinuousOn (fun z => F z x) (Ioc 0 T) :=
      hf.comp hc.continuousOn hmap
    exact hc' y hy
  exact tendsto_integral_filter_of_dominated_convergence
    (fun _ : ℝ => C) hm hb hi hl

private lemma clip_surplus_antitone {V : ℝ → ℝ}
    (hv : ContinuousOn V (Icc 0 1)) :
    Antitone (surplus V 0) := by
  have hi (u : ℝ) :
      IntegrableOn (fun x => max (V x - u) 0) (Icc 0 1) := by
    have hconst : ContinuousOn (fun _ : ℝ => u) (Icc 0 1) :=
      continuousOn_const
    exact (clip_max_zero_continuous (hv.sub hconst)).integrableOn_compact
      isCompact_Icc
  intro a b hab
  unfold surplus
  apply integral_mono (hi b) (hi a)
  intro x
  exact max_le_max (sub_le_sub (le_refl (V x)) hab) le_rfl

private lemma clip_threshold_continuous {W : ℝ → ℝ} {T : ℝ}
    (hc : ContinuousOn (fun p : ℝ × ℝ => truncate W p.1 p.2)
      ((Ioc 0 T) ×ˢ (Icc 0 1)))
    (he : ∀ y ∈ Ioc 0 T, 0 < threshold W y ∧
      surplus (truncate W y) 0 (threshold W y) = 1 ∧
      ∀ u, 0 < u → surplus (truncate W y) 0 u = 1 → u = threshold W y) :
    ContinuousOn (threshold W) (Ioc 0 T) := by
  have ha (z : ℝ) (hz : z ∈ Ioc 0 T) :
      Antitone (surplus (truncate W z) 0) :=
    clip_surplus_antitone (clip_section_continuous (F := truncate W) hc hz)
  have hs (u : ℝ) :
      ContinuousOn (fun z => surplus (truncate W z) 0 u) (Ioc 0 T) := by
    have hconst : ContinuousOn (fun _ : ℝ × ℝ => u)
        ((Ioc 0 T) ×ˢ (Icc 0 1)) :=
      continuousOn_const
    exact clip_integral_continuous
      (F := fun z x => max (truncate W z x - u) 0)
      (clip_max_zero_continuous (hc.sub hconst))
  intro y hy
  obtain ⟨hpos, hone, huniq⟩ := he y hy
  have ht (u : ℝ) :
      Tendsto (fun z => surplus (truncate W z) 0 u)
        (𝓝[Ioc 0 T] y) (𝓝 (surplus (truncate W y) 0 u)) :=
    hs u y hy
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a hay
    by_cases hapos : 0 < a
    · have hlt : 1 < surplus (truncate W y) 0 a := by
        refine lt_of_le_of_ne (hone.ge.trans (ha y hy hay.le)) ?_
        intro h
        exact hay.ne (huniq a hapos h.symm)
      have hev : ∀ᶠ z in 𝓝[Ioc 0 T] y,
          1 < surplus (truncate W z) 0 a :=
        ht a (Ioi_mem_nhds hlt)
      filter_upwards [self_mem_nhdsWithin, hev] with z hz hza
      apply lt_of_not_ge
      intro hle
      exact hza.not_ge ((ha z hz hle).trans (he z hz).2.1.le)
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact lt_of_le_of_lt (le_of_not_gt hapos) (he z hz).1
  · intro b hyb
    have hlt : surplus (truncate W y) 0 b < 1 := by
      refine lt_of_le_of_ne ((ha y hy hyb.le).trans hone.le) ?_
      intro h
      exact hyb.ne (huniq b (hpos.trans hyb) h).symm
    have hev : ∀ᶠ z in 𝓝[Ioc 0 T] y,
        surplus (truncate W z) 0 b < 1 :=
      ht b (Iio_mem_nhds hlt)
    filter_upwards [self_mem_nhdsWithin, hev] with z hz hzb
    apply lt_of_not_ge
    intro hle
    exact hzb.not_ge ((he z hz).2.1.ge.trans (ha z hz hle))

theorem clip_continuous {W : ℝ → ℝ} {T : ℝ} (hT : T ≤ 1)
    (hw : ContinuousOn W (Ioc 0 1)) (hp : ∀ x ∈ Ioc (0:ℝ) 1, 0 < W x)
    (he : ∀ y ∈ Ioc 0 T, 0 < threshold W y ∧ surplus (truncate W y) 0 (threshold W y) = 1 ∧
      ∀ u, 0 < u → surplus (truncate W y) 0 u = 1 → u = threshold W y) :
    ContinuousOn (clipRate W) (Ioc 0 T) := by
  have hmem : MapsTo (fun p : ℝ × ℝ => max p.2 p.1)
      ((Ioc 0 T) ×ˢ (Icc 0 1)) (Ioc 0 1) := by
    intro p h
    exact ⟨lt_of_lt_of_le h.1.1 (le_max_right _ _),
      max_le h.2.2 (h.1.2.trans hT)⟩
  have htr : ContinuousOn (fun p : ℝ × ℝ => truncate W p.1 p.2)
      ((Ioc 0 T) ×ˢ (Icc 0 1)) := by
    have hm : Continuous (fun p : ℝ × ℝ => max p.2 p.1) := by fun_prop
    exact hw.comp hm.continuousOn hmem
  have hth : ContinuousOn (threshold W) (Ioc 0 T) :=
    clip_threshold_continuous htr he
  have hth' : ContinuousOn (fun p : ℝ × ℝ => threshold W p.1)
      ((Ioc 0 T) ×ˢ (Icc 0 1)) := by
    have hm : MapsTo (fun p : ℝ × ℝ => p.1)
        ((Ioc 0 T) ×ˢ (Icc 0 1)) (Ioc 0 T) := by
      intro p h
      exact h.1
    exact hth.comp continuous_fst.continuousOn hm
  have hdiv : ContinuousOn
      (fun p : ℝ × ℝ => truncate W p.1 p.2 / threshold W p.1)
      ((Ioc 0 T) ×ˢ (Icc 0 1)) := by
    refine htr.div hth' ?_
    intro p h
    exact (he p.1 h.1).1.ne'
  have hlog : ContinuousOn
      (fun p : ℝ × ℝ => log (truncate W p.1 p.2 / threshold W p.1))
      ((Ioc 0 T) ×ˢ (Icc 0 1)) := by
    refine hdiv.log ?_
    intro p h
    have hnum : 0 < truncate W p.1 p.2 := hp _ (hmem h)
    exact (div_pos hnum (he p.1 h.1).1).ne'
  have hcost : ContinuousOn
      (fun y => tailLog (truncate W y) 0 (threshold W y)) (Ioc 0 T) := by
    exact clip_integral_continuous
      (F := fun y x => max (log (truncate W y x / threshold W y)) 0)
      (clip_max_zero_continuous hlog)
  change ContinuousOn
    (fun y => tailLog (truncate W y) 0 (threshold W y) / 2) (Ioc 0 T)
  refine hcost.div continuousOn_const ?_
  intro y hy
  norm_num

end Projection
