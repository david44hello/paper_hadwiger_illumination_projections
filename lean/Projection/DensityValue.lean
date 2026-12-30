-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.ValueBounds

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private theorem density_restrict (ρ : ℝ → ENNReal) :
    ((volume.restrict (Icc (0 : ℝ) 1)).withDensity ρ).restrict (Icc 0 1) =
      (volume.restrict (Icc (0 : ℝ) 1)).withDensity ρ := by
  ext s hs
  rw [Measure.restrict_apply hs]
  have hsi : MeasurableSet (s ∩ Icc (0 : ℝ) 1) := hs.inter measurableSet_Icc
  simp only [withDensity_apply, hs, hsi, Measure.restrict_restrict,
    inter_assoc, inter_self]

private theorem density_integral {W : ℝ → ℝ} {d : ℝ}
    (hw : IntegrableOn W (Ioc 0 1))
    (hp : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < W x)
    (hd : 0 ≤ d) (g : ℝ → ℝ) :
    (∫ x, g x ∂(volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun x => ENNReal.ofReal (d * W x))) =
      d * ∫ x in Icc (0 : ℝ) 1, W x * g x := by
  have hvol : volume.restrict (Icc (0 : ℝ) 1) =
      volume.restrict (Ioc (0 : ℝ) 1) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
  rw [hvol]
  have hW : AEMeasurable W (volume.restrict (Ioc (0 : ℝ) 1)) :=
    hw.aestronglyMeasurable.aemeasurable
  have hmul : AEMeasurable (fun x => d * W x)
      (volume.restrict (Ioc (0 : ℝ) 1)) :=
    aemeasurable_const.mul hW
  have hρ : AEMeasurable (fun x => ENNReal.ofReal (d * W x))
      (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hmul
  rw [integral_withDensity_eq_integral_toReal_smul₀ hρ (by
    filter_upwards with x
    simp), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [ENNReal.toReal_ofReal (mul_nonneg hd (hp x hx).le),
    smul_eq_mul, mul_assoc]

private theorem density_zero_admissible {c b : ℝ} (hb : 0 < b) :
    Admissible c b (fun _ => 0) := by
  refine ⟨continuousOn_const, ?_, Or.inl ?_⟩
  · intro x hx
    exact ⟨le_rfl, zero_lt_one⟩
  · simpa [cost, f] using (mul_pos (by norm_num : (0 : ℝ) < 2) hb)

theorem density_value {W : ℝ → ℝ} {c b : ℝ} (hb : 0 < b)
    (hw : IntegrableOn W (Ioc 0 1)) (hp : ∀ x ∈ Ioc (0:ℝ) 1, 0 < W x)
    (hm : 0 < ∫ x in Icc (0:ℝ) 1, W x)
    (ht : ∀ z, Admissible c b z → (∫ x in Icc (0:ℝ) 1, W x * z x) ≤ 1) :
    let d := (∫ x in Icc (0:ℝ) 1, W x)⁻¹
    ∃ μ : Measure ℝ, Prob μ ∧
      μ = (volume.restrict (Icc 0 1)).withDensity (fun x => ENNReal.ofReal (d * W x)) ∧
      value c b ≤ testValue c b μ ∧ testValue c b μ ≤ d := by
  intro d
  have hd : 0 < d := inv_pos.mpr hm
  let μ : Measure ℝ := (volume.restrict (Icc (0 : ℝ) 1)).withDensity
    (fun x => ENNReal.ofReal (d * W x))
  have hr : μ.restrict (Icc 0 1) = μ :=
    density_restrict (fun x => ENNReal.ofReal (d * W x))
  have hint (g : ℝ → ℝ) :
      (∫ x, g x ∂μ) = d * ∫ x in Icc (0 : ℝ) 1, W x * g x :=
    density_integral hw hp hd.le g
  have hmass : μ univ = 1 := by
    have h := hint (fun _ => 1)
    simp only [integral_const, smul_eq_mul, mul_one] at h
    have hreal : (μ univ).toReal = 1 :=
      h.trans (inv_mul_cancel₀ hm.ne')
    by_cases htop : μ univ = ⊤
    · simp [htop] at hreal
    · rw [← ENNReal.ofReal_toReal htop, hreal, ENNReal.ofReal_one]
  have hprob : Prob μ := by
    refine ⟨⟨hmass⟩, ?_⟩
    calc
      μ (Icc 0 1) = μ.restrict (Icc 0 1) univ := by simp
      _ = 1 := by rw [hr, hmass]
  refine ⟨μ, hprob, rfl, value_le_testValue hb hprob, ?_⟩
  unfold testValue
  apply csSup_le
  · exact ⟨reward μ (fun _ => 0), (fun _ => 0),
      density_zero_admissible hb, rfl⟩
  · rintro v ⟨z, hz, rfl⟩
    unfold reward
    rw [hr, hint]
    exact (mul_le_mul_of_nonneg_left (ht z hz) hd.le).trans (mul_one d).le

end Projection
