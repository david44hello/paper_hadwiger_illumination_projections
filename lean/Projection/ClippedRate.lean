-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerChromatic.Defs

public import Projection.BackwardFacts
public import Projection.ClipStrict
public import Projection.WindowEstimate
public import Projection.MassRoot
public import Projection.SuffixCompare

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

theorem peak_between {c : ℝ} (hc : 0 ≤ c) : peak c ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨h₁,_,he⟩ := critical_properties hc
  rw [he, base]
  exact ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)), sub_lt_self _ (Real.exp_pos _)⟩

namespace BackwardSolution

variable {c T : ℝ} {R s W : ℝ → ℝ}

theorem clipped (hs : BackwardSolution c T R s W) {q : ℝ} (hq : q ∈ Ioc 0 T) :
    profileDomain (truncate W q) 0 := by
  have hm : MapsTo (fun x : ℝ => max x q) (Icc 0 1) (Ioc 0 1) := fun _ h =>
    ⟨hq.1.trans_le (le_max_right _ _),max_le h.2 (by linarith [hq.2, hs.time.2])⟩
  exact ⟨hs.weight.comp (continuousOn_id.sup continuousOn_const) hm,
    fun _ h => hs.positive _ (hm h)⟩

theorem above (hs : BackwardSolution c T R s W) {q : ℝ} (hq : q ∈ Ioc 0 T) :
    1 < ∫ x in Icc (0:ℝ) 1, truncate W q x := by
  have hq1 : q < 1 := by linarith [hq.2,hs.time.2]
  obtain ⟨hw,hp⟩ := hs.profile_on hq.1
  have ht := excess_mass hq1 (hs.pos q hq) hw.integrableOn_Icc hp (hs.equation q hq)
  have htr := hs.clipped hq
  have he : (∫ x in Icc q 1, W x) = ∫ x in Icc q 1, truncate W q x := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    simp [truncate,max_eq_left hx.1]
  rw [he] at ht
  exact ht.trans_le (setIntegral_mono_set htr.1.integrableOn_Icc
    ((ae_restrict_mem measurableSet_Icc).mono fun x hx => (htr.2 x hx).le)
    (Filter.Eventually.of_forall fun x hx => ⟨hq.1.le.trans hx.1,hx.2⟩))

theorem good (hs : BackwardSolution c T R s W) (q : ℝ) (hq : q ∈ Ioc 0 T) :
    GoodThreshold W q := by
  obtain ⟨hw,hp⟩ := hs.clipped hq
  exact threshold_spec hw.integrableOn_Icc (fun x hx => (hp x hx).le) (hs.above hq)

theorem above_solution (hs : BackwardSolution c T R s W) {q : ℝ} (hq : q ∈ Ioc 0 T) :
    s q ≤ threshold W q := by
  refine suffix_compare hq.1.le (hs.clipped hq).1.integrableOn_Icc
    (hs.profile_on hq.1).1.integrableOn_Icc ?_ (hs.good q hq).2.1 (hs.equation q hq)
  intro x hx
  simp [truncate,max_eq_left hx.1]

theorem increasing (hs : BackwardSolution c T R s W) :
    StrictMonoOn (clipRate W) (Ioc 0 T) := by
  intro q hq r hr hqr
  have ht : T ≤ 1 := by linarith [hs.time.2]
  exact clip_strict ht hs.weight hs.positive hs.decreasing.2
    (fun x hx => (hs.terminal x hx).trans (hs.terminal T ⟨le_rfl,ht⟩).symm)
    hq.1 hqr hr.2 (fun y hy => ⟨(hs.good y hy).1,(hs.good y hy).2.1⟩)

theorem rate_ceiling (hs : BackwardSolution c T R s W)
    (he : ∀ t ∈ Ioc 0 T, tailLog W t (s t) = 2*(binEntropy t+c))
    (q) (hq : q ∈ Ioc 0 T) :
    clipRate W q ≤ binEntropy q + c + q * log (R q) / 2 := by
  obtain ⟨hw,hp⟩ := hs.profile_on hq.1
  have h := clipped_budget ⟨hq.1,by linarith [hs.time.2,hq.2]⟩
    (hs.pos q hq) (hs.above_solution hq) (hs.root q ⟨hq.1,hq.2.trans_lt hs.time.2⟩).1
    (hs.factor q hq) hw hp
  rw [he q hq] at h
  unfold clipRate
  linarith

end BackwardSolution

end Projection
