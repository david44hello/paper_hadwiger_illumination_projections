-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Rate

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private theorem reward_le_one {c b : ℝ} {μ : Measure ℝ} (hμ : Prob μ)
    {z : ℝ → ℝ} (hz : Admissible c b z) : reward μ z ≤ 1 := by
  letI : IsProbabilityMeasure μ := hμ.1
  have hint : IntegrableOn z (Icc (0 : ℝ) 1) μ :=
    hz.1.integrableOn_compact isCompact_Icc
  unfold reward
  calc
    _ ≤ ∫ _x in Icc (0 : ℝ) 1, (1 : ℝ) ∂μ := by
      refine integral_mono_ae hint (integrable_const (1 : ℝ)) ?_
      filter_upwards [ae_restrict_mem (μ := μ)
        (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) 1))] with x hx
      exact (hz.2.1 hx).2.le
    _ = 1 := by
      simp [setIntegral_const, Measure.real, hμ.2]

theorem admissible_reward_le {c b : ℝ} {μ : Measure ℝ} (hμ : Prob μ)
    {z : ℝ → ℝ} (hz : Admissible c b z) : reward μ z ≤ testValue c b μ := by
  unfold testValue
  refine le_csSup ?_ ⟨z, hz, rfl⟩
  refine ⟨1, ?_⟩
  rintro v ⟨y, hy, rfl⟩
  exact reward_le_one hμ hy

private theorem constant_admissible {c b w : ℝ} (hw : 0 ≤ w)
    (hwb : w < base b) : Admissible c b (fun _ => w) := by
  have hw1 : w < 1 := by
    unfold base at hwb
    exact hwb.trans (sub_lt_self _ (Real.exp_pos _))
  have he : Real.exp (-2*b) < 1 - w := by
    unfold base at hwb
    linarith
  have hf : f w < 2*b := by
    have hl := Real.log_lt_log (Real.exp_pos _) he
    rw [Real.log_exp] at hl
    unfold f
    linarith
  refine ⟨continuousOn_const, ?_, Or.inl ?_⟩
  · intro x hx
    exact ⟨hw, hw1⟩
  · simpa [cost, setIntegral_const, Measure.real, Real.volume_Icc] using hf

theorem base_le_testValue {c b : ℝ} (hb : 0 < b) {μ : Measure ℝ} (hμ : Prob μ) :
    base b ≤ testValue c b μ := by
  have hbase : 0 < base b := by
    unfold base
    apply sub_pos.mpr
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hconst : ∀ w : ℝ, 0 ≤ w → w < base b → w ≤ testValue c b μ := by
    intro w hw hwb
    have hadm : Admissible c b (fun _ => w) :=
      constant_admissible hw hwb
    simpa [reward, setIntegral_const, Measure.real, hμ.2] using
      (admissible_reward_le hμ hadm)
  have hzero : 0 ≤ testValue c b μ := hconst 0 le_rfl hbase
  apply le_of_not_gt
  intro h
  obtain ⟨w, htw, hwb⟩ := exists_between h
  exact htw.not_ge (hconst w (hzero.trans htw.le) hwb)

theorem value_le_testValue {c b : ℝ} (hb : 0 < b) {μ : Measure ℝ} (hμ : Prob μ) :
    value c b ≤ testValue c b μ := by
  rw [value, if_neg hb.ne']
  refine csInf_le ?_ ⟨μ, hμ, rfl⟩
  refine ⟨base b, ?_⟩
  rintro v ⟨ν, hν, rfl⟩
  exact base_le_testValue hb hν

end Projection
