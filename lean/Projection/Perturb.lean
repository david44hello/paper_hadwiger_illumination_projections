-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Rate

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private lemma perturb_log_bound {v : ℝ} (hv : v ≤ 1 / 2) :
    -log (1 - v) ≤ v + 2 * v ^ 2 := by
  have hp : 0 < 1 - v := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hlog
  refine hlog.trans ?_
  rw [sub_le_iff_le_add, inv_eq_one_div, div_le_iff₀ hp]
  have hn : 0 ≤ 1 - 2 * v := by linarith
  nlinarith only [mul_nonneg (sq_nonneg v) hn]

private lemma perturb_pointwise {b t d w : ℝ}
    (hA1 : exp (-2*b) < 1)
    (ht : 0 < t) (htb : t < base b / 2) (ht1 : t < 1 / 4)
    (hd : 0 < d) (hd1 : d < 1) (hw : w ∈ Ico (0 : ℝ) 1) :
    base b + exp (-2*b) * t * (d - w) ∈ Ico (0 : ℝ) 1 ∧
      f (base b + exp (-2*b) * t * (d - w)) ≤
        (2*b + t*d + 8*t^2) - t*w := by
  let v := t * (d - w)
  have hA : 0 < exp (-2*b) := Real.exp_pos _
  have hu₁ : -2 ≤ d - w := by linarith [hw.2]
  have hu₂ : d - w ≤ 2 := by linarith [hw.1]
  have hv₁ : -(2*t) ≤ v := by
    dsimp only [v]
    nlinarith only [mul_le_mul_of_nonneg_left hu₁ ht.le]
  have hv₂ : v ≤ 2*t := by
    dsimp only [v]
    nlinarith only [mul_le_mul_of_nonneg_left hu₂ ht.le]
  have hvhalf : v ≤ 1 / 2 := by linarith
  have hvpos : 0 < 1 - v := by linarith
  have hsq : v ^ 2 ≤ 4 * t ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hv₁) (sub_nonneg.mpr hv₂)]
  have heq : 1 - (base b + exp (-2*b) * v) = exp (-2*b) * (1 - v) := by
    unfold base
    ring
  have hlow : 0 ≤ base b + exp (-2*b) * v := by
    have hmul := mul_le_mul_of_nonneg_left hv₁ hA.le
    have hsmall := mul_le_mul_of_nonneg_right hA1.le ht.le
    nlinarith only [htb, hmul, hsmall]
  have hhigh : base b + exp (-2*b) * v < 1 := by
    apply sub_pos.mp
    rw [heq]
    exact mul_pos hA hvpos
  have hcost : f (base b + exp (-2*b) * v) ≤
      (2*b + t*d + 8*t^2) - t*w := by
    rw [f, heq, Real.log_mul hA.ne' hvpos.ne', Real.log_exp]
    calc
      _ ≤ 2*b + v + 8*t^2 := by
        linarith only [perturb_log_bound hvhalf, hsq]
      _ = (2*b + t*d + 8*t^2) - t*w := by
        dsimp only [v]
        ring
  rw [mul_assoc (exp (-2*b)) t (d - w)]
  exact ⟨⟨hlow, hhigh⟩, hcost⟩

private lemma perturb_cost_le {y z : ℝ → ℝ} (K t : ℝ)
    (hy : ContinuousOn y (Icc 0 1))
    (hymap : MapsTo y (Icc 0 1) (Ico 0 1))
    (hz : ContinuousOn z (Icc 0 1))
    (hbound : ∀ x ∈ Icc (0 : ℝ) 1, f (y x) ≤ K - t * z x) :
    cost y ≤ K - t * reward volume z := by
  have hsub : ContinuousOn (fun x => 1 - y x) (Icc 0 1) :=
    continuousOn_const.sub hy
  have hf : ContinuousOn (fun x => f (y x)) (Icc 0 1) := by
    unfold f
    exact (hsub.log (fun x hx => (sub_pos.mpr (hymap hx).2).ne')).neg
  have hK : ContinuousOn (fun _ : ℝ => K) (Icc 0 1) :=
    continuousOn_const
  have htz : ContinuousOn (fun x => t * z x) (Icc 0 1) :=
    continuousOn_const.mul hz
  have hKi : IntegrableOn (fun _ : ℝ => K) (Icc 0 1) volume :=
    hK.integrableOn_compact isCompact_Icc
  have htzi : IntegrableOn (fun x => t * z x) (Icc 0 1) volume :=
    htz.integrableOn_compact isCompact_Icc
  calc
    cost y ≤ ∫ x in Icc (0 : ℝ) 1, K - t * z x := by
      unfold cost
      exact setIntegral_mono_on
        (hf.integrableOn_compact isCompact_Icc)
        ((hK.sub htz).integrableOn_compact isCompact_Icc)
        measurableSet_Icc hbound
    _ = K - t * reward volume z := by
      rw [integral_sub hKi htzi, integral_const_mul, setIntegral_const]
      simp [Measure.real, Real.volume_Icc, reward]

theorem complementary_test {c b : ℝ} (hb : 0 < b) {z : ℝ → ℝ}
    (hz : Admissible c b z) (hgain : base b < reward volume z) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧
      Admissible c b (fun x => base b + ε * (base b + δ - z x)) := by
  have hA : 0 < exp (-2*b) := Real.exp_pos _
  have hA1 : exp (-2*b) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have hbase : 0 < base b := by
    unfold base
    exact sub_pos.mpr hA1
  have hbase1 : base b < 1 := by
    unfold base
    exact sub_lt_self _ hA
  obtain ⟨d, hbd, hdmin⟩ := exists_between (lt_min hgain hbase1)
  obtain ⟨hdreward, hd1⟩ := lt_min_iff.mp hdmin
  have hd : 0 < d := hbase.trans hbd
  have hsmall : 0 < min (min (base b / 2) (1 / 4))
      ((reward volume z - d) / 8) := by
    refine lt_min (lt_min ?_ ?_) ?_
    · exact div_pos hbase (by norm_num)
    · norm_num
    · exact div_pos (sub_pos.mpr hdreward) (by norm_num)
  obtain ⟨t, ht, htmin⟩ := exists_between hsmall
  obtain ⟨htmin', htgap⟩ := lt_min_iff.mp htmin
  obtain ⟨htb, ht1⟩ := lt_min_iff.mp htmin'
  refine ⟨exp (-2*b) * t, d - base b, mul_pos hA ht, sub_pos.mpr hbd, ?_⟩
  have he : base b + (d - base b) = d := by ring
  simp only [he]
  let y : ℝ → ℝ := fun x => base b + exp (-2*b) * t * (d - z x)
  change Admissible c b y
  have hy : ContinuousOn y (Icc 0 1) := by
    exact continuousOn_const.add
      (continuousOn_const.mul (continuousOn_const.sub hz.1))
  have hpoint : ∀ x ∈ Icc (0 : ℝ) 1,
      y x ∈ Ico (0 : ℝ) 1 ∧
        f (y x) ≤ (2*b + t*d + 8*t^2) - t * z x := by
    intro x hx
    exact perturb_pointwise hA1 ht htb ht1 hd hd1 (hz.2.1 hx)
  have hymap : MapsTo y (Icc 0 1) (Ico 0 1) :=
    fun x hx => (hpoint x hx).1
  refine ⟨hy, hymap, Or.inl ?_⟩
  refine lt_of_le_of_lt
    (perturb_cost_le (2*b + t*d + 8*t^2) t hy hymap hz.1
      (fun x hx => (hpoint x hx).2)) ?_
  have hgap : 8*t < reward volume z - d := by linarith
  nlinarith only [mul_lt_mul_of_pos_left hgap ht]

end Projection
