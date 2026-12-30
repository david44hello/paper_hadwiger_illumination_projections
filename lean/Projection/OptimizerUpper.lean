-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerChromatic.Defs

public import Projection.ClipInverse
public import Projection.RestrictedBound
public import Projection.DensityValue
public import Projection.CostRestrict

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

namespace BackwardSolution

variable {c T : ℝ} {R s W : ℝ → ℝ}

theorem cut_data (hs : BackwardSolution c T R s W)
    (he : ∀ t ∈ Ioc 0 T, tailLog W t (s t) = 2*(binEntropy t+c))
    {q : ℝ} (hq : ValidCut c T q) :
    IntegrableOn (truncate W q) (Ioc 0 1) ∧
    (∀ x ∈ Ioc (0:ℝ) 1, 0 < truncate W q x) ∧
    GoodThreshold W q ∧ 0 < cutMass W q := by
  rcases hq.1.1.eq_or_lt with h|h
  · subst q
    have hc := hq.2 rfl
    have hw := W_integrable hc hs he
    have heq : EqOn (truncate W 0) W (Ioc 0 1) := by
      intro x hx
      simp [truncate,max_eq_left hx.1.le]
    have hi := hw.congr_fun heq.symm measurableSet_Ioc
    have hp (x) (hx : x ∈ Ioc (0:ℝ) 1) : 0 < truncate W 0 x := by
      rw [heq hx]
      exact hs.positive x hx
    have hr := (hs.at_zero he hc).1
    refine ⟨hi,hp,hr,?_⟩
    unfold cutMass
    rw [integral_Icc_eq_integral_Ioc]
    have ht := hr.2.1
    unfold surplus at ht
    rw [integral_Icc_eq_integral_Ioc] at ht
    have hm : IntegrableOn (fun x => max (truncate W 0 x-threshold W 0) 0) (Ioc 0 1) := by
      have hsub : IntegrableOn (fun x => truncate W 0 x-threshold W 0) (Ioc 0 1) :=
        hi.sub (integrableOn_const (by simp))
      exact hsub.sup (integrableOn_const (by simp))
    have hle := setIntegral_mono_on hm hi measurableSet_Ioc
      (fun x hx => max_le (sub_le_self _ hr.1.le) (hp x hx).le)
    rw [ht] at hle
    exact zero_lt_one.trans_le hle
  · have hx : q ∈ Ioc (0:ℝ) T := ⟨h,hq.1.2⟩
    have hw := hs.clipped hx
    exact ⟨hw.1.integrableOn_Icc.mono_set Ioc_subset_Icc_self,
      fun x h => hw.2 x ⟨h.1.le,h.2⟩,hs.good q hx,zero_lt_one.trans (hs.above hx)⟩

theorem optimizer_upper (hs : BackwardSolution c T R s W) (hc : 0 ≤ c)
    (he : ∀ t ∈ Ioc 0 T, tailLog W t (s t) = 2*(binEntropy t+c))
    {q b : ℝ} (hq : ValidCut c T q) (hb : 0 < b) (heq : clipRate W q = b) :
    ∃ μ : Measure ℝ, Prob μ ∧
      μ = (volume.restrict (Icc 0 1)).withDensity
        (fun x => ENNReal.ofReal ((cutMass W q)⁻¹ * truncate W q x)) ∧
      value c b ≤ testValue c b μ ∧ testValue c b μ ≤ (cutMass W q)⁻¹ := by
  obtain ⟨hi,hp,hr,hm⟩ := hs.cut_data he hq
  refine density_value hb hi hp hm ?_
  rintro z ⟨hz,hz',h | ⟨a,ha,ha',h⟩⟩
  · refine test_bound le_rfl hr.1 hp hi hz hz' ?_ hr.2.1
    unfold clipRate at heq
    unfold cost at h
    linarith
  · have ht : a ≤ 1 := by linarith [ha.2]
    obtain ⟨hc',hint⟩ := cost_restrict ⟨ha.1.le,ht⟩ ha'
    rw [hint]
    rw [hc',add_comm c] at h
    exact hs.restricted_bound hc he hq.1 ha hz hz' h.le

end BackwardSolution

end Projection
