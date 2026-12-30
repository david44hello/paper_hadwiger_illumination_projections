-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.LayerProof
public import Projection.OptimizerUpper
public import Projection.ScaleOptimal
public import Projection.Phase

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

namespace BackwardSolution

variable {c T : ℝ} {R s W : ℝ → ℝ}

theorem optimizer_lower_pos (hs : BackwardSolution c T R s W) (hc : 0 ≤ c)
    (he : ∀ t ∈ Ioc 0 T, tailLog W t (s t) = 2*(binEntropy t+c))
    {q b : ℝ} (hq : q ∈ Ioc 0 T) (hb : 0 < b) (heq : clipRate W q = b) :
    1 ≤ value c b * cutMass W q := by
  obtain ⟨μ,hμ,hopt⟩ := value_attained (c := c) hb
  have hT1 : T < 1 := by linarith [hs.time.2]
  have ht (x) (hx : x ∈ Icc T 1) : truncate W q x = W T := by
    rw [truncate,max_eq_left (hq.2.trans hx.1),hs.terminal x hx,hs.terminal T ⟨le_rfl,hT1.le⟩]
  obtain ⟨hw,hp⟩ := hs.clipped hq
  have htr : AntitoneOn (truncate W q) (Icc 0 1) := by
    intro x hx y hy hxy
    by_cases h : y ≤ T
    · exact hs.decreasing.2.antitoneOn
        ⟨hq.1.trans_le (le_max_right _ _),max_le (hxy.trans h) hq.2⟩
        ⟨hq.1.trans_le (le_max_right _ _),max_le h hq.2⟩ (max_le_max hxy le_rfl)
    rw [ht y ⟨le_of_not_ge h,hy.2⟩]
    rcases le_total x T with h' | h'
    · exact hs.decreasing.2.antitoneOn ⟨hq.1.trans_le (le_max_right _ _),max_le h' hq.2⟩
        ⟨hs.time.1,le_rfl⟩ (max_le h' hq.2)
    · rw [ht x ⟨h',hx.2⟩]
  have hi (x) (hx : x ∈ Icc (0:ℝ) q) : truncate W q x = truncate W q 0 := by
    simp only [truncate,max_eq_right hx.2,max_eq_right hq.1.le]
  have h := hs.good q hq
  unfold clipRate at heq
  rw [← hopt]
  refine layer_lower hs.time hq hc hb hw hp htr hi
    (fun x hx => (ht x hx).trans (ht T ⟨le_rfl,hT1.le⟩).symm)
    ⟨threshold W q,h.1,h.2.1,by linarith⟩ ?_ hμ
  intro t ht'
  have ht'' : t ∈ Ioc (0:ℝ) T := ⟨hq.1.trans_le ht'.1,ht'.2⟩
  refine ⟨s t,hs.pos t ht'',?_,?_⟩
  · refine Eq.trans ?_ (hs.equation t ht'')
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    simp [truncate,max_eq_left (ht'.1.trans hx.1)]
  · refine Eq.trans ?_ (he t ht'')
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    simp [truncate,max_eq_left (ht'.1.trans hx.1)]

theorem optimizer_lower_zero (hs : BackwardSolution c T R s W) (hc : 0 < c)
    (he : ∀ t ∈ Ioc 0 T, tailLog W t (s t) = 2*(binEntropy t+c)) :
    1 ≤ value c c * cutMass W 0 := by
  have hs₀ := hs.cut_data he (q := 0) ⟨⟨le_rfl,hs.time.1.le⟩,fun _ => hc⟩
  have hlim : Tendsto (fun b => c / b) (𝓝[>] c) (𝓝 1) := by
    have ht : Tendsto (fun b => c / b) (𝓝[>] c) (𝓝 (c / c)) :=
      ((continuousAt_const (y := c)).div continuousAt_id hc.ne').continuousWithinAt
    rwa [div_self hc.ne'] at ht
  refine le_of_tendsto hlim ?_
  have ht : c < critical c := (critical_properties hc.le).1
  filter_upwards [Ioo_mem_nhdsGT ht] with b hb
  have hb' := hc.trans hb.1
  obtain ⟨q,⟨hq,heq⟩,_⟩ := hs.rate_inverse he hc.le hb' ⟨hb.1.le,hb.2.le⟩
  have hq' : q ∈ Ioc (0:ℝ) T := by
    refine ⟨lt_of_le_of_ne hq.1.1 ?_,hq.1.2⟩
    intro h
    subst q
    exact hb.1.ne ((hs.at_zero he hc).2.symm.trans heq)
  have hm : cutMass W q ≤ cutMass W 0 := by
    unfold cutMass
    rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc]
    exact setIntegral_mono_on (hs.cut_data he hq).1 hs₀.1 measurableSet_Ioc
      (truncated_order hs.decreasing.2 le_rfl hq'.2 hq'.1).1
  have hp : 0 < value c b := value_pos hb'
  calc
    c/b = c/b * 1 := (mul_one _).symm
    _ ≤ c/b * (value c b * cutMass W q) :=
      mul_le_mul_of_nonneg_left (hs.optimizer_lower_pos hc.le he hq' hb' heq) (div_pos hc hb').le
    _ ≤ c/b * (value c b * cutMass W 0) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hp.le) (div_pos hc hb').le
    _ ≤ value c c * cutMass W 0 := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (scale_optimal hc hb.1) hs₀.2.2.2.le

end BackwardSolution

end Projection
