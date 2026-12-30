-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.SuffixTests
public import Projection.ScaledTest
public import Projection.CostRestrict

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private theorem before_cut {μ : Measure ℝ} {c b a r : ℝ} {z : ℝ → ℝ}
    (hμ : Prob μ) (hc : 0 ≤ c) (ha : a ∈ Ioc (0:ℝ) (1/2))
    (hz : ContinuousOn z (Icc a 1)) (hr : MapsTo z (Icc a 1) (Ico 0 1))
    (hcost : (∫ x in Icc a 1, f (z x)) ≤ 2*(binEntropy a + c))
    (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    r * (∫ x in Icc a 1, z x ∂μ) ≤ testValue c b μ := by
  letI : IsProbabilityMeasure μ := hμ.1
  have ha₁ : a < 1 := by linarith [ha.2]
  have ha' : a ∈ Icc a 1 := ⟨le_rfl,ha₁.le⟩
  have hb : 0 < 2 * (binEntropy a+c) :=
    mul_pos (by norm_num) (add_pos_of_pos_of_nonneg (Real.binEntropy_pos ha.1 ha₁) hc)
  have hsmall : ∀ᶠ t : ℝ in 𝓝 a,
      (a-t)*f (z a) + r * (2*(binEntropy a+c)) < 2*(c+binEntropy t) := by
    have h₁ : Continuous (fun t => (a-t)*f (z a) + r * (2*(binEntropy a+c))) := by fun_prop
    have h₂ : Continuous (fun t => 2*(c+binEntropy t)) :=
      continuous_const.mul (continuous_const.add Real.binEntropy_continuous)
    refine (h₁.tendsto a).eventually_lt (h₂.tendsto a) ?_
    simp only [sub_self,zero_mul,zero_add,add_comm c]
    exact mul_lt_of_lt_one_left hb hr₁
  obtain ⟨t,ht,ht'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT ha.1)).and
    (hsmall.filter_mono nhdsWithin_le_nhds)).exists
  have ht₁ := ht.2.trans ha₁
  let ramp := fun x : ℝ => min 1 (max 0 ((x-t)/(a-t)))
  let g := fun x : ℝ => r * z (max x a) * ramp x
  have hxa (x) (hx : x ∈ Icc (0:ℝ) 1) : max x a ∈ Icc a 1 :=
    ⟨le_max_right _ _,max_le hx.2 ha₁.le⟩
  have hgc : ContinuousOn g (Icc 0 1) := by
    have hh : Continuous ramp := by unfold ramp; fun_prop
    exact (continuousOn_const.mul (hz.comp (continuousOn_id.sup continuousOn_const)
      (fun x hx => hxa x hx))).mul hh.continuousOn
  have hgb (x) (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ g x ∧ g x ≤ z (max x a) := by
    have h := (hr (hxa x hx)).1
    exact ⟨mul_nonneg (mul_nonneg hr₀ h) (le_min zero_le_one (le_max_left _ _)),
      (mul_le_of_le_one_right (mul_nonneg hr₀ h) (min_le_left _ _)).trans
        (mul_le_of_le_one_left h hr₁.le)⟩
  have hg : MapsTo g (Icc 0 1) (Ico 0 1) := fun x hx =>
    ⟨(hgb x hx).1,(hgb x hx).2.trans_lt (hr (hxa x hx)).2⟩
  have hzero (x) (hx : x ∈ Icc (0:ℝ) t) : g x = 0 := by
    have h := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.2) (sub_nonneg.mpr ht.2.le)
    simp [g,ramp,max_eq_left h]
  have htail (x) (hx : x ∈ Icc a 1) : g x = r * z x := by
    have h : 1 ≤ (x-t)/(a-t) := (one_le_div (sub_pos.mpr ht.2)).mpr (sub_le_sub_right hx.1 t)
    simp [g,ramp,min_eq_left (h.trans (le_max_right (0:ℝ) _)),max_eq_left hx.1]
  have hsub : Icc a 1 ⊆ Icc (0:ℝ) 1 := fun _ h => ⟨ha.1.le.trans h.1,h.2⟩
  have hfc : ContinuousOn (fun x => f (g x)) (Icc 0 1) :=
    ((continuousOn_const.sub hgc).log fun x hx => (sub_pos.mpr (hg hx).2).ne').neg
  have hfc' : ContinuousOn (fun x => f (z x)) (Icc a 1) :=
    ((continuousOn_const.sub hz).log fun x hx => (sub_pos.mpr (hr hx).2).ne').neg
  have hleft : ContinuousOn (fun x => f (g x)) (Icc t a) :=
    hfc.mono fun _ hx => ⟨ht.1.le.trans hx.1,hx.2.trans ha₁.le⟩
  have hcost' : cost g < 2*(c+binEntropy t) := by
    rw [(cost_restrict ⟨ht.1.le,ht₁.le⟩ hzero).1]
    have hl : (∫ x in Icc t a, f (g x)) ≤ (a-t)*f (z a) := by
      have h₁ : (∫ _x in Icc t a, f (z a)) = (a-t)*f (z a) := by
        simp [setIntegral_const,Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal
          (sub_nonneg.mpr ht.2.le)]
      rw [← h₁]
      refine setIntegral_mono_on hleft.integrableOn_Icc continuousOn_const.integrableOn_Icc
        measurableSet_Icc ?_
      intro x hx
      have h := (hgb x ⟨ht.1.le.trans hx.1,hx.2.trans ha₁.le⟩).2
      rw [max_eq_right hx.2] at h
      exact neg_le_neg (Real.log_le_log (sub_pos.mpr (hr ha').2) (sub_le_sub_left h _))
    have hright : (∫ x in Icc a 1, f (g x)) ≤ r * (2*(binEntropy a+c)) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hcost hr₀)
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hfc.mono hsub).integrableOn_Icc
        (continuousOn_const.mul hfc').integrableOn_Icc measurableSet_Icc ?_
      intro x hx
      rw [htail x hx]
      exact scaled_f_le (hr hx).2 hr₀ hr₁
    have hs : (∫ x in Icc t 1, f (g x)) =
        (∫ x in Icc t a, f (g x)) + ∫ x in Icc a 1, f (g x) := by
      simp only [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht₁.le,
        ← intervalIntegral.integral_of_le ht.2.le, ← intervalIntegral.integral_of_le ha₁.le]
      exact (intervalIntegral.integral_add_adjacent_intervals
        ((uIcc_of_le ht.2.le).symm ▸ hleft : ContinuousOn _ (uIcc t a)).intervalIntegrable
        ((uIcc_of_le ha₁.le).symm ▸ (hfc.mono hsub) : ContinuousOn _ (uIcc a 1)).intervalIntegrable).symm
    rw [hs]
    exact (add_le_add hl hright).trans_lt ht'
  have haadm : Admissible c b g := ⟨hgc,hg,Or.inr
    ⟨t,⟨ht.1,ht.2.le.trans ha.2⟩,hzero,hcost'⟩⟩
  refine le_trans ?_ (admissible_reward_le hμ haadm)
  rw [← integral_const_mul]
  have heq : (∫ x in Icc a 1, r*z x ∂μ) = ∫ x in Icc a 1, g x ∂μ :=
    setIntegral_congr_fun measurableSet_Icc (fun x hx => (htail x hx).symm)
  rw [heq]
  exact setIntegral_mono_set (hgc.integrableOn_compact isCompact_Icc)
    ((ae_restrict_mem measurableSet_Icc).mono fun x hx => (hg hx).1) (Filter.Eventually.of_forall hsub)

theorem test_tail_le {μ : Measure ℝ} {c b a : ℝ} {z : ℝ → ℝ}
    (hμ : Prob μ) (hc : 0 ≤ c) (ha : a ∈ Ioc (0:ℝ) (1/2))
    (hz : ContinuousOn z (Icc a 1)) (hr : MapsTo z (Icc a 1) (Ico 0 1))
    (hcost : (∫ x in Icc a 1, f (z x)) ≤ 2*(binEntropy a + c)) :
    (∫ x in Icc a 1, z x ∂μ) ≤ testValue c b μ := by
  have hid : Tendsto (fun r : ℝ => r) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim := hid.mul_const (∫ x in Icc a 1, z x ∂μ)
  rw [one_mul] at hlim
  apply le_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r h
  exact before_cut hμ hc ha hz hr hcost h.1.le h.2

end Projection
