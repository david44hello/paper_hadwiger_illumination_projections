-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Perturb

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

lemma unitInterval_prob :
    Prob (volume.restrict (Icc (0 : ℝ) 1)) := by
  have hvol : volume (Icc (0 : ℝ) 1) = 1 := by
    simp [Real.volume_Icc]
  constructor
  · exact ⟨by rw [Measure.restrict_apply_univ, hvol]⟩
  · rw [Measure.restrict_apply measurableSet_Icc, inter_self, hvol]

private lemma complementary_reward {c b : ℝ} {μ : Measure ℝ}
    (hμ : Prob μ) {z : ℝ → ℝ} (hz : Admissible c b z) (ε δ : ℝ) :
    reward μ (fun x => base b + ε * (base b + δ - z x)) =
      base b + ε * (base b + δ - reward μ z) := by
  letI : IsProbabilityMeasure μ := hμ.1
  have hzint : Integrable z (μ.restrict (Icc 0 1)) :=
    hz.1.integrableOn_compact isCompact_Icc
  have hc (a : ℝ) :
      Integrable (fun _ : ℝ => a) (μ.restrict (Icc 0 1)) :=
    integrable_const a
  have hconst (a : ℝ) : (∫ _ in Icc (0 : ℝ) 1, a ∂μ) = a := by
    rw [setIntegral_const]
    simp [Measure.real, hμ.2]
  have hsub : Integrable (fun x => base b + δ - z x)
      (μ.restrict (Icc 0 1)) :=
    (hc (base b + δ)).sub hzint
  have hmul : Integrable (fun x => ε * (base b + δ - z x))
      (μ.restrict (Icc 0 1)) :=
    hsub.const_mul ε
  unfold reward
  change (∫ x in Icc (0 : ℝ) 1, base b + ε * (base b + δ - z x) ∂μ) = _
  rw [integral_add (hc (base b)) hmul, integral_const_mul,
    integral_sub (hc (base b + δ)) hzint,
    hconst (base b), hconst (base b + δ)]

theorem separated_value {c b : ℝ} (hb : 0 < b)
    {z : ℝ → ℝ} (hz : Admissible c b z) (hgain : base b < reward volume z)
    (hbound : ∀ μ, Prob μ → ∀ v, Admissible c b v → reward μ v ≤ testValue c b μ) :
    base b < value c b := by
  obtain ⟨ε, δ, hε, hδ, hy⟩ := complementary_test hb hz hgain
  have hpos : 0 < ε * δ / (1 + ε) := by positivity
  unfold value
  rw [if_neg (ne_of_gt hb)]
  refine lt_of_lt_of_le (lt_add_of_pos_right (base b) hpos) ?_
  refine le_csInf ?_ ?_
  · exact ⟨_, volume.restrict (Icc (0 : ℝ) 1), unitInterval_prob, rfl⟩
  · rintro _ ⟨μ, hμ, rfl⟩
    have h₁ := hbound μ hμ z hz
    have h₂ := hbound μ hμ _ hy
    rw [complementary_reward hμ hz ε δ] at h₂
    have h : ε * δ / (1 + ε) ≤ testValue c b μ - base b := by
      apply (div_le_iff₀ (by positivity : 0 < 1 + ε)).2
      linarith only [h₂, mul_le_mul_of_nonneg_left h₁ hε.le]
    linarith only [h]

end Projection
