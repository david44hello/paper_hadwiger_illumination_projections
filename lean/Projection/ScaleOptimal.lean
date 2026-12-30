-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.RateOpt
public import Projection.ScaledTest

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private lemma scale_f_bound {u r : ℝ} (hu : u < 1)
    (hr : 0 ≤ r) (hr₁ : r < 1) :
    f (r * u) ≤ r * f u := by
  have hw : 0 < 1 - r * u := by
    apply sub_pos.mpr
    exact (mul_le_mul_of_nonneg_left hu.le hr).trans_lt (by simpa using hr₁)
  have ht : ∀ x : ℝ, 0 < x →
      (log x - log (1 - r * u) + 1) * (1 - r * u) ≤ x := by
    intro x hx
    apply (le_div_iff₀ hw).mp
    have h := Real.log_le_sub_one_of_pos (div_pos hx hw)
    rw [Real.log_div hx.ne' hw.ne'] at h
    linarith
  have h₀ := ht 1 one_pos
  rw [Real.log_one] at h₀
  have h₁ := ht (1 - u) (sub_pos.mpr hu)
  unfold f
  by_contra! h
  have hbad := mul_lt_mul_of_pos_right h hw
  linarith only [hbad, mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hr₁.le),
    mul_le_mul_of_nonneg_left h₁ hr]

private lemma scale_integrable_f {z : ℝ → ℝ}
    (hz : ContinuousOn z (Icc 0 1))
    (hm : MapsTo z (Icc 0 1) (Ico 0 1)) :
    Integrable (fun x => f (z x)) (volume.restrict (Icc (0 : ℝ) 1)) := by
  have hs : ContinuousOn (fun x => 1 - z x) (Icc 0 1) :=
    continuousOn_const.sub hz
  have hn : ∀ x ∈ Icc (0 : ℝ) 1, 1 - z x ≠ 0 := by
    intro x hx
    exact (sub_pos.mpr (hm hx).2).ne'
  have hf : ContinuousOn (fun x => f (z x)) (Icc 0 1) := by
    unfold f
    exact (hs.log hn).neg
  exact hf.integrableOn_compact isCompact_Icc

private lemma scale_cost_nonneg {z : ℝ → ℝ}
    (hm : MapsTo z (Icc 0 1) (Ico 0 1)) :
    0 ≤ cost z := by
  unfold cost
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  unfold f
  exact neg_nonneg.mpr
    (Real.log_nonpos (sub_nonneg.mpr (hm hx).2.le) (sub_le_self _ (hm hx).1))

private lemma scale_admissible {c a b r : ℝ} {z : ℝ → ℝ}
    (hz : Admissible c b z) (hr : 0 < r) (hr₁ : r < 1)
    (heq : r * b = a) :
    Admissible c a (fun x => r * z x) := by
  rcases hz with ⟨hcont, hm, hcost⟩
  have hcont' : ContinuousOn (fun x => r * z x) (Icc 0 1) :=
    continuousOn_const.mul hcont
  have hm' : MapsTo (fun x => r * z x) (Icc 0 1) (Ico 0 1) := by
    intro x hx
    refine ⟨mul_nonneg hr.le (hm hx).1, ?_⟩
    exact (mul_le_mul_of_nonneg_left (hm hx).2.le hr.le).trans_lt
      (by simpa using hr₁)
  refine ⟨hcont', hm', ?_⟩
  rcases hcost with hc | ⟨t, ht, hzero, hc⟩
  · left
    have hbound : cost (fun x => r * z x) ≤ r * cost z := by
      unfold cost
      rw [← integral_const_mul]
      refine integral_mono_ae (scale_integrable_f hcont' hm')
        ((scale_integrable_f hcont hm).const_mul r) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact scale_f_bound (hm hx).2 hr.le hr₁
    calc
      cost (fun x => r * z x) ≤ r * cost z := hbound
      _ < r * (2 * b) := mul_lt_mul_of_pos_left hc hr
      _ = 2 * a := by rw [← heq]; ring
  · right
    refine ⟨t, ht, ?_, ?_⟩
    · intro x hx
      simp [hzero x hx]
    · have hpos : 0 < c + binEntropy t := by
        linarith only [scale_cost_nonneg hm, hc]
      exact scaling_cost hcont hm hpos hc.le hr.le hr₁

private lemma scale_zero_admissible {c b : ℝ} (hb : 0 < b) :
    Admissible c b (fun _ => 0) := by
  refine ⟨continuousOn_const, ?_, Or.inl ?_⟩
  · intro x _
    exact ⟨le_rfl, zero_lt_one⟩
  · simpa [cost, f] using (show 0 < 2 * b by positivity)

theorem scale_optimal {c a b : ℝ} (ha : 0 < a) (hab : a < b) :
    a / b * value c b ≤ value c a := by
  have hb : 0 < b := ha.trans hab
  have hr : 0 < a / b := div_pos ha hb
  have hr₁ : a / b < 1 := (div_lt_one hb).mpr hab
  have heq : a / b * b = a := div_mul_cancel₀ a hb.ne'
  obtain ⟨μ, hμ, hval⟩ := value_attained (c := c) ha
  have hbound : testValue c b μ ≤ value c a / (a / b) := by
    unfold testValue
    apply csSup_le
    · exact ⟨reward μ (fun _ => 0), (fun _ => 0),
        scale_zero_admissible (c := c) hb, rfl⟩
    · rintro v ⟨z, hz, rfl⟩
      apply (le_div_iff₀ hr).mpr
      rw [mul_comm]
      have hs := scale_admissible hz hr hr₁ heq
      have hw := admissible_reward_le hμ hs
      rw [hval] at hw
      simpa only [reward, integral_const_mul] using hw
  have hv := (value_le_testValue (c := c) hb hμ).trans hbound
  rw [mul_comm]
  exact (le_div_iff₀ hr).mp hv

end Projection
