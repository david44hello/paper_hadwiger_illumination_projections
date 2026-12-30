-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Rate

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private def penalty (x : ℝ) : ℝ := exp x - 1 - x

private def slopeGap (c t : ℝ) : ℝ :=
  2 * log ((1 - t) / t) - penalty (budget c t)

private lemma exp_continuousOn {s : Set ℝ} {u : ℝ → ℝ}
    (hu : ContinuousOn u s) :
    ContinuousOn (fun x => exp (u x)) s := by
  exact Real.continuous_exp.comp_continuousOn hu

private lemma budget_continuousOn (c : ℝ) :
    ContinuousOn (budget c) (Icc 0 (1/2)) := by
  unfold budget
  refine (continuousOn_const.mul
    (Real.binEntropy_continuous.continuousOn.add continuousOn_const)).div
      (continuousOn_const.sub continuousOn_id) ?_
  intro t ht
  change 1 - t ≠ 0
  linarith [ht.2]

private lemma curve_continuousOn (c : ℝ) :
    ContinuousOn (curve c) (Icc 0 (1/2)) := by
  unfold curve
  exact (continuousOn_const.sub continuousOn_id).mul
    (continuousOn_const.sub
      (exp_continuousOn (budget_continuousOn c).neg))

private lemma budget_nonneg {c t : ℝ} (hc : 0 ≤ c)
    (ht : t ∈ Icc (0 : ℝ) (1/2)) :
    0 ≤ budget c t := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
  have he : 0 ≤ binEntropy t := by
    apply Real.binEntropy_nonneg <;>
      first | exact ht' | exact ht'.1 | exact ht'.2
  unfold budget
  exact div_nonneg (mul_nonneg (by norm_num) (add_nonneg he hc))
    (by linarith [ht.2])

private lemma entropy_hasDerivAt {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) (1/2)) :
    HasDerivAt binEntropy (log ((1 - t) / t)) t := by
  have ht0 : t ≠ 0 := ht.1.ne'
  have htlt : t < 1 := by linarith [ht.2]
  have ht1 : t ≠ 1 := htlt.ne
  have hsub : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.symm
  have hd : DifferentiableAt ℝ binEntropy t := by
    apply Real.differentiableAt_binEntropy <;>
      first
      | assumption
      | exact ht.1
      | exact ⟨ht0, ht1⟩
      | exact ⟨ht.1, htlt⟩
      | simp [ht0, ht1, hsub]
  have heq : deriv binEntropy t = log ((1 - t) / t) := by
    rw [Real.deriv_binEntropy] <;>
      first
      | assumption
      | exact ht.1
      | exact (Real.log_div hsub ht0).symm
      | exact ⟨ht0, ht1⟩
      | simp [ht0, ht1, hsub, Real.log_div hsub ht0] <;> ring
  rw [← heq]
  exact hd.hasDerivAt

private lemma budget_hasDerivAt (c : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) (1/2)) :
    HasDerivAt (budget c)
      ((2 * log ((1 - t) / t) + budget c t) / (1 - t)) t := by
  have hne : 1 - t ≠ 0 := by linarith [ht.2]
  have hn : HasDerivAt (fun x : ℝ => 2 * (binEntropy x + c))
      (2 * log ((1 - t) / t)) t :=
    ((entropy_hasDerivAt ht).add_const c).const_mul 2
  have hd : HasDerivAt (fun x : ℝ => 1 - x) (-1) t :=
    (hasDerivAt_id' t).const_sub 1
  have heq :
      (2 * log ((1 - t) / t) + budget c t) / (1 - t) =
        (2 * log ((1 - t) / t) * (1 - t) -
          2 * (binEntropy t + c) * (-1)) / (1 - t) ^ 2 := by
    unfold budget
    field_simp <;> ring
  rw [heq]
  exact hn.div hd hne

private lemma budget_strictMono {c : ℝ} (hc : 0 ≤ c) :
    StrictMonoOn (budget c) (Icc 0 (1/2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (budget_continuousOn c) ?_
  intro t ht
  rw [interior_Icc] at ht
  have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
  have he : 0 < binEntropy t := by
    apply Real.binEntropy_pos <;>
      first | exact ht' | exact ht'.1 | exact ht'.2
  have hb : 0 < budget c t := by
    unfold budget
    exact div_pos (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg he hc))
      (by linarith [ht.2])
  have hr : 1 < (1 - t) / t := by
    rw [lt_div_iff₀ ht.1]
    linarith [ht.2]
  rw [(budget_hasDerivAt c ht).deriv]
  exact div_pos (add_pos (mul_pos (by norm_num) (Real.log_pos hr)) hb)
    (by linarith [ht.2])

private lemma penalty_strictMono :
    StrictMonoOn penalty (Ici 0) := by
  have hcont : ContinuousOn penalty (Ici 0) := by
    unfold penalty
    fun_prop
  refine strictMonoOn_of_deriv_pos (convex_Ici _) hcont ?_
  intro x hx
  rw [interior_Ici] at hx
  have hd : HasDerivAt penalty (exp x - 1) x :=
    ((Real.hasDerivAt_exp x).sub_const (1 : ℝ)).sub (hasDerivAt_id' x)
  have he := Real.exp_lt_exp.mpr (show 0 < x from hx)
  rw [Real.exp_zero] at he
  rw [hd.deriv]
  exact sub_pos.mpr he

private lemma slopeGap_strictAnti {c : ℝ} (hc : 0 ≤ c) :
    StrictAntiOn (slopeGap c) (Ioo 0 (1/2)) := by
  intro x hx y hy hxy
  have hxc : x ∈ Icc (0 : ℝ) (1/2) := ⟨hx.1.le, hx.2.le⟩
  have hyc : y ∈ Icc (0 : ℝ) (1/2) := ⟨hy.1.le, hy.2.le⟩
  have hb : budget c x < budget c y :=
    budget_strictMono hc hxc hyc hxy
  have hp : penalty (budget c x) < penalty (budget c y) :=
    penalty_strictMono (budget_nonneg hc hxc) (budget_nonneg hc hyc) hb
  have hr : 0 < (1 - y) / y :=
    div_pos (by linarith [hy.2]) hy.1
  have hl : log ((1 - y) / y) < log ((1 - x) / x) := by
    apply Real.log_lt_log hr
    rw [div_lt_div_iff₀ hy.1 hx.1]
    linarith
  unfold slopeGap
  linarith

private lemma curve_deriv (c : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) (1/2)) :
    deriv (curve c) t = exp (-budget c t) * slopeGap c t := by
  have hne : 1 - t ≠ 0 := by linarith [ht.2]
  have hexp : exp (budget c t) ≠ 0 := (Real.exp_pos _).ne'
  have hd : HasDerivAt (fun x : ℝ => 1 - x) (-1) t :=
    (hasDerivAt_id' t).const_sub 1
  have he := ((budget_hasDerivAt c ht).neg.exp).const_sub (1 : ℝ)
  have hneg : (-budget c) t = -(budget c t) := rfl
  calc
    deriv (curve c) t = _ := (hd.mul he).deriv
    _ = exp (-budget c t) * slopeGap c t := by
      simp only [hneg, slopeGap, penalty, Real.exp_neg]
      field_simp <;> ring

private lemma exists_slopeGap_zero {c : ℝ} (hc : 0 ≤ c) :
    ∃ T ∈ Ioo (0 : ℝ) (1/2), slopeGap c T = 0 := by
  let g : ℝ → ℝ :=
    fun t => t * exp (penalty (budget c t) / 2) - (1 - t)
  have hg : ContinuousOn g (Icc 0 (1/2)) := by
    have hb := budget_continuousOn c
    have hp : ContinuousOn (fun t => penalty (budget c t))
        (Icc 0 (1/2)) := by
      unfold penalty
      exact ((exp_continuousOn hb).sub continuousOn_const).sub hb
    exact (continuousOn_id.mul (exp_continuousOn (hp.div_const 2))).sub
      (continuousOn_const.sub continuousOn_id)
  have hlo : g 0 < 0 := by
    simp [g]
  have hhi : 0 < g (1/2) := by
    have he : 0 < binEntropy (1/2) := by
      rw [one_div, Real.binEntropy_two_inv]
      exact Real.log_pos (by norm_num)
    have hb : 0 < budget c (1/2) := by
      unfold budget
      exact div_pos (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg he hc))
        (by norm_num)
    have hp : penalty 0 < penalty (budget c (1/2)) :=
      penalty_strictMono (show (0 : ℝ) ∈ Ici 0 from le_rfl)
        (show budget c (1/2) ∈ Ici 0 from hb.le) hb
    rw [show penalty 0 = 0 by simp [penalty]] at hp
    have hx := Real.exp_lt_exp.mpr (half_pos hp)
    rw [Real.exp_zero] at hx
    change 0 < (1/2 : ℝ) * exp (penalty (budget c (1/2)) / 2) - (1 - 1/2)
    linarith
  obtain ⟨T, hT, hz⟩ :=
    intermediate_value_Icc (show (0 : ℝ) ≤ 1/2 by norm_num) hg
      (show (0 : ℝ) ∈ Icc (g 0) (g (1/2)) from ⟨hlo.le, hhi.le⟩)
  have ht0 : 0 < T := by
    refine lt_of_le_of_ne hT.1 ?_
    intro h
    subst T
    exact hlo.ne hz
  have ht1 : T < 1/2 := by
    refine lt_of_le_of_ne hT.2 ?_
    intro h
    subst T
    exact hhi.ne' hz
  have heq : (1 - T) / T = exp (penalty (budget c T) / 2) := by
    rw [div_eq_iff ht0.ne']
    change T * exp (penalty (budget c T) / 2) - (1 - T) = 0 at hz
    linarith
  refine ⟨T, ⟨ht0, ht1⟩, ?_⟩
  unfold slopeGap
  rw [heq, Real.log_exp]
  ring

theorem curve_maximum {c : ℝ} (hc : 0 ≤ c) :
    ∃ T ∈ Ioo (0 : ℝ) (1/2), peak c = curve c T ∧
      (∀ t ∈ Icc (0 : ℝ) (1/2), t ≠ T → curve c t < curve c T) ∧
      exp (budget c T) - 1 - budget c T = 2 * log ((1-T)/T) := by
  obtain ⟨T, hT, hz⟩ := exists_slopeGap_zero hc
  have hanti := slopeGap_strictAnti hc
  have hinc : StrictMonoOn (curve c) (Icc 0 T) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((curve_continuousOn c).mono ?_) ?_
    · intro x hx
      exact ⟨hx.1, hx.2.trans hT.2.le⟩
    · intro t ht
      rw [interior_Icc] at ht
      have ht' : t ∈ Ioo (0 : ℝ) (1/2) :=
        ⟨ht.1, ht.2.trans hT.2⟩
      have hg : slopeGap c T < slopeGap c t := hanti ht' hT ht.2
      rw [hz] at hg
      rw [curve_deriv c ht']
      exact mul_pos (Real.exp_pos _) hg
  have hdec : StrictAntiOn (curve c) (Icc T (1/2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      ((curve_continuousOn c).mono ?_) ?_
    · intro x hx
      exact ⟨hT.1.le.trans hx.1, hx.2⟩
    · intro t ht
      rw [interior_Icc] at ht
      have ht' : t ∈ Ioo (0 : ℝ) (1/2) :=
        ⟨hT.1.trans ht.1, ht.2⟩
      have hg : slopeGap c t < slopeGap c T := hanti hT ht' ht.1
      rw [hz] at hg
      rw [curve_deriv c ht']
      exact mul_neg_of_pos_of_neg (Real.exp_pos _) hg
  have hmax : ∀ t ∈ Icc (0 : ℝ) (1/2), t ≠ T → curve c t < curve c T := by
    intro t ht hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hinc ⟨ht.1, hlt.le⟩ ⟨hT.1.le, le_rfl⟩ hlt
    · exact hdec ⟨le_rfl, hT.2.le⟩ ⟨hgt.le, ht.2⟩ hgt
  have hgreat : IsGreatest (curve c '' Icc 0 (1/2)) (curve c T) := by
    refine ⟨⟨T, ⟨hT.1.le, hT.2.le⟩, rfl⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    by_cases heq : t = T
    · exact le_of_eq (congrArg (curve c) heq)
    · exact (hmax t ht heq).le
  refine ⟨T, hT, ?_, hmax, ?_⟩
  · exact hgreat.csSup_eq
  · unfold slopeGap penalty at hz
    exact (sub_eq_zero.mp hz).symm

end Projection
