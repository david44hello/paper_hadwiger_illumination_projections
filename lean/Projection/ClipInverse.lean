-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerChromatic.Defs

public import Projection.ClippedRate
public import Projection.ClipFloor
public import Projection.LogLimit
public import Projection.EndpointMass
public import Projection.UnitRoot
public import Projection.ClipContinuous

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

namespace BackwardSolution

variable {c T : ℝ} {R s W : ℝ → ℝ}

theorem at_zero (hs : BackwardSolution c T R s W)
    (he : ∀ t ∈ Ioc 0 T, tailLog W t (s t) = 2*(binEntropy t+c))
    (hc : 0 < c) : GoodThreshold W 0 ∧ clipRate W 0 = c := by
  obtain ⟨u,hu,hm,hu'⟩ := endpoint_mass hc hs he
  have hw := W_integrable hc hs he
  have heq : EqOn (truncate W 0) W (Ioc 0 1) := by
    intro x hx
    simp [truncate,max_eq_left hx.1.le]
  have hi : IntegrableOn (truncate W 0) (Ioc 0 1) :=
    hw.congr_fun heq.symm measurableSet_Ioc
  have hp (x) (hx : x ∈ Ioc (0:ℝ) 1) : 0 < truncate W 0 x := by
    rw [heq hx]
    exact hs.positive x hx
  have huniq := unit_root hi hp hu hm
  have hsng : {v | 0 < v ∧ surplus (truncate W 0) 0 v = 1} = {u} := by
    ext v
    exact ⟨fun h => huniq v h.1 h.2, fun h => (show v = u from h).symm ▸ And.intro hu hm⟩
  have hu₀ : threshold W 0 = u := by rw [threshold, hsng, csInf_singleton]
  unfold GoodThreshold clipRate
  rw [hu₀,hu']
  exact ⟨⟨hu,hm,huniq⟩,by ring⟩

theorem rate_inverse (hs : BackwardSolution c T R s W)
    (he : ∀ t ∈ Ioc 0 T, tailLog W t (s t) = 2*(binEntropy t+c))
    (hc : 0 ≤ c) {b : ℝ} (hb : 0 < b) (hb' : b ∈ Icc c (critical c)) :
    ∃! q : ℝ, ValidCut c T q ∧ clipRate W q = b := by
  have ht1 : T < 1 := by linarith [hs.time.2]
  have hg (y) (hy : y ∈ Ioc (0:ℝ) T) := hs.good y hy
  have hf (y) (hy : y ∈ Ioc (0:ℝ) T) :=
    clip_floor hs (he y hy) hy (hg y hy).1 (hg y hy).2.1
  rcases hb'.1.eq_or_lt with h | h
  · subst b
    refine ⟨0, ⟨⟨⟨le_rfl,hs.time.1.le⟩,fun _ => hb⟩,(hs.at_zero he hb).2⟩, ?_⟩
    rintro y ⟨⟨hy,_⟩,heq⟩
    exact le_antisymm (le_of_not_gt fun h' => (hf y ⟨h',hy.2⟩).ne heq.symm) hy.1
  have hlim : Tendsto (fun q => binEntropy q + c + q * log (R q) / 2) (𝓝[>] 0) (𝓝 c) := by
    have h₀ : Tendsto binEntropy (𝓝[>] 0) (𝓝 0) := by
      simpa using (Real.binEntropy_continuous.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    simpa using (h₀.add_const c).add ((log_endpoint hs.root).div_const (2:ℝ))
  obtain ⟨a,ha,hsmall⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hs.time.1)).and
    (hlim.eventually (gt_mem_nhds h))).exists
  have hT : clipRate W T = critical c :=
    (final_threshold ⟨hs.time.1,ht1⟩ (peak_between hc) hs.terminal).2
  have hlo := (hs.rate_ceiling he a ⟨ha.1,ha.2.le⟩).trans_lt hsmall
  have hco : ContinuousOn (clipRate W) (Icc a T) :=
    (clip_continuous ht1.le hs.weight hs.positive hg).mono
      (fun _ hx => ⟨ha.1.trans_le hx.1,hx.2⟩)
  obtain ⟨q,hq,hval⟩ := intermediate_value_Icc ha.2.le hco
    (show b ∈ Icc (clipRate W a) (clipRate W T) from ⟨hlo.le,hT.symm ▸ hb'.2⟩)
  have hq' : q ∈ Ioc (0:ℝ) T := ⟨ha.1.trans_le hq.1,hq.2⟩
  refine ⟨q,⟨⟨⟨hq'.1.le,hq'.2⟩,fun hz => (hq'.1.ne' hz).elim⟩,hval⟩,?_⟩
  rintro y ⟨⟨hy,hc'⟩,heq⟩
  rcases hy.1.eq_or_lt with hy0|hy0
  · subst y
    exact (h.ne (((hs.at_zero he (hc' rfl)).2.symm).trans heq)).elim
  exact hs.increasing.injOn ⟨hy0,hy.2⟩ hq' (heq.trans hval.symm)

end BackwardSolution

end Projection
