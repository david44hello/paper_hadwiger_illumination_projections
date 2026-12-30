-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Envelope

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private lemma exp_tail_lt {t k : ℝ} (ht : t ≤ 1) :
    k * (∫ x in Icc t 1, exp (-k * x)) < exp (-k * t) := by
  have hd : ∀ x ∈ uIcc t 1,
      HasDerivAt (fun y : ℝ => exp (-k * y)) (-k * exp (-k * x)) x := by
    intro x _
    have hl : HasDerivAt (fun y : ℝ => -k * y) (-k) x := by
      simpa using (hasDerivAt_id' x).const_mul (-k)
    simpa only [mul_comm] using hl.exp
  have hc : Continuous (fun x : ℝ => -k * exp (-k * x)) := by
    fun_prop
  have he : (∫ x in t..1, -k * exp (-k * x)) =
      exp (-k * 1) - exp (-k * t) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le ht, integral_const_mul] at he
  rw [integral_Icc_eq_integral_Ioc]
  linarith [exp_pos (-k * 1)]

private lemma exists_exp_majorant {a k : ℝ} {F : ℝ → ℝ}
    (ha : a ≤ 1) (hF : ContinuousOn F (Icc a 1)) (hFa : 0 < F a) :
    ∃ t ∈ Icc a 1, 0 < F t ∧
      ∃ g : ℝ → ℝ, Continuous g ∧ (∀ x, 0 ≤ g x) ∧
        (∀ x ∈ Icc t 1, F x ≤ g x) ∧
        k * (∫ x in Icc t 1, g x) < F t := by
  let q : ℝ → ℝ := fun x => F x / exp (-k * x)
  have he : Continuous (fun x : ℝ => exp (-k * x)) := by
    fun_prop
  have hq : ContinuousOn q (Icc a 1) :=
    hF.div he.continuousOn (fun x _ => (exp_pos _).ne')
  have haa : a ∈ Icc a 1 := ⟨le_rfl, ha⟩
  obtain ⟨t, ht, hm⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨a, haa⟩ hq
  have hqa : 0 < q a := div_pos hFa (exp_pos _)
  have hqt : 0 < q t := lt_of_lt_of_le hqa (hm haa)
  have heq : q t * exp (-k * t) = F t := by
    exact div_mul_cancel₀ _ (exp_pos _).ne'
  have hft : 0 < F t := by
    rw [← heq]
    exact mul_pos hqt (exp_pos _)
  refine ⟨t, ht, hft, fun x => q t * exp (-k * x), ?_, ?_, ?_, ?_⟩
  · exact continuous_const.mul he
  · intro x
    exact (mul_pos hqt (exp_pos _)).le
  · intro x hx
    have hxa : x ∈ Icc a 1 := ⟨ht.1.trans hx.1, hx.2⟩
    have hle : q x ≤ q t := hm hxa
    exact (div_le_iff₀ (exp_pos (-k * x))).mp hle
  · rw [integral_const_mul]
    calc
      k * (q t * (∫ x in Icc t 1, exp (-k * x))) =
          q t * (k * (∫ x in Icc t 1, exp (-k * x))) :=
        mul_left_comm _ _ _
      _ < q t * exp (-k * t) :=
        mul_lt_mul_of_pos_left (exp_tail_lt ht.2) hqt
      _ = F t := heq

private lemma positive_part_compare {w z u v C e : ℝ}
    (hu : 0 ≤ u) (huv : v ≤ u) (hC : 0 ≤ C) (hw : w ≤ C)
    (he : 0 ≤ e) (hwz : w - z ≤ e) :
    (C + (u - v)) * max (w - u) 0 ≤
      C * (max (z - v) 0 + e) := by
  rcases le_total (w - u) 0 with h | h
  · rw [max_eq_right h, mul_zero]
    exact mul_nonneg hC (add_nonneg (le_max_right _ _) he)
  · rw [max_eq_left h, add_mul]
    have h₁ : (u - v) * (w - u) ≤ (u - v) * C :=
      mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr huv)
    have h₂ : w - u + (u - v) ≤ max (z - v) 0 + e := by
      linarith [le_max_left (z - v) (0 : ℝ)]
    linarith only [h₁, mul_le_mul_of_nonneg_left h₂ hC]

private lemma continuousOn_positive_part {W : ℝ → ℝ} {s : Set ℝ}
    (hW : ContinuousOn W s) (u : ℝ) :
    ContinuousOn (fun x => max (W x - u) 0) s := by
  have h : ContinuousOn (fun x => W x - u) s :=
    hW.sub continuousOn_const
  have hc : ContinuousOn
      (fun x => (W x - u + ‖W x - u‖) * (1 / 2 : ℝ)) s :=
    (h.add h.norm).mul continuousOn_const
  refine hc.congr ?_
  intro x _
  change max (W x - u) 0 = (W x - u + ‖W x - u‖) * (1 / 2 : ℝ)
  rw [Real.norm_eq_abs]
  rcases le_total (W x - u) 0 with hle | hle
  · rw [max_eq_right hle, abs_of_nonpos hle]
    ring
  · rw [max_eq_left hle, abs_of_nonneg hle]
    ring

private lemma surplus_compare {W V g : ℝ → ℝ} {t u v C : ℝ}
    (hW : ContinuousOn W (Icc t 1))
    (hV : ContinuousOn V (Icc t 1))
    (hg : Continuous g) (hg₀ : ∀ x, 0 ≤ g x)
    (hu : 0 ≤ u) (huv : v ≤ u) (hC : 0 ≤ C)
    (hb : ∀ x ∈ Icc t 1, W x ≤ C)
    (hgap : ∀ x ∈ Icc t 1, W x - V x ≤ g x)
    (h₁ : surplus W t u = 1) (h₂ : surplus V t v = 1) :
    u - v ≤ C * (∫ x in Icc t 1, g x) := by
  let p : ℝ → ℝ := fun x => max (W x - u) 0
  let q : ℝ → ℝ := fun x => max (V x - v) 0
  have hpc : ContinuousOn p (Icc t 1) :=
    continuousOn_positive_part hW u
  have hqc : ContinuousOn q (Icc t 1) :=
    continuousOn_positive_part hV v
  have hp : Integrable p (volume.restrict (Icc t 1)) :=
    hpc.integrableOn_Icc
  have hq : Integrable q (volume.restrict (Icc t 1)) :=
    hqc.integrableOn_Icc
  have hgi : Integrable g (volume.restrict (Icc t 1)) :=
    hg.continuousOn.integrableOn_Icc
  have hqg : Integrable (fun x => q x + g x) (volume.restrict (Icc t 1)) :=
    hq.add hgi
  have hle : (∫ x in Icc t 1, (C + (u - v)) * p x) ≤
      ∫ x in Icc t 1, C * (q x + g x) := by
    refine setIntegral_mono_on (hp.const_mul _) (hqg.const_mul _)
      measurableSet_Icc ?_
    intro x hx
    exact positive_part_compare hu huv hC (hb x hx) (hg₀ x) (hgap x hx)
  change (∫ x in Icc t 1, p x) = 1 at h₁
  change (∫ x in Icc t 1, q x) = 1 at h₂
  rw [integral_const_mul, integral_const_mul, integral_add hq hgi,
    h₁, h₂] at hle
  linarith

private lemma backward_le {c T : ℝ} {R s₁ s₂ W₁ W₂ : ℝ → ℝ}
    (h₁ : BackwardSolution c T R s₁ W₁)
    (h₂ : BackwardSolution c T R s₂ W₂)
    (a : ℝ) (ha : a ∈ Ioc 0 T) :
    s₁ a ≤ s₂ a := by
  by_contra! h
  have hT : T ≤ 1 := by linarith [h₁.time.2]
  have ha1 : a ≤ 1 := ha.2.trans hT
  have haa : a ∈ Icc a T := ⟨le_rfl, ha.2⟩
  have hdom : Icc a T ⊆ Ioc 0 T := by
    intro x hx
    exact ⟨ha.1.trans_le hx.1, hx.2⟩
  have hdom₁ : Icc a 1 ⊆ Ioc 0 1 := by
    intro x hx
    exact ⟨ha.1.trans_le hx.1, hx.2⟩
  have hsub : Icc a T ⊆ Icc a 1 := by
    intro x hx
    exact ⟨hx.1, hx.2.trans hT⟩
  have hW₁ : ContinuousOn W₁ (Icc a 1) := h₁.weight.mono hdom₁
  have hW₂ : ContinuousOn W₂ (Icc a 1) := h₂.weight.mono hdom₁
  have hR : ∀ x ∈ Icc a T, 0 < R x := by
    intro x hx
    have hx' : x ∈ Ioo (0 : ℝ) (1/2) :=
      ⟨ha.1.trans_le hx.1, hx.2.trans_lt h₁.time.2⟩
    exact lt_trans zero_lt_one (h₁.root x hx').1
  obtain ⟨C, hCb⟩ := isCompact_Icc.bddAbove_image hW₁
  have hbound : ∀ x ∈ Icc a 1, W₁ x ≤ C := by
    intro x hx
    exact hCb ⟨x, hx, rfl⟩
  have hC : 0 ≤ C := by
    refine le_trans ?_ (hbound a ⟨le_rfl, ha1⟩)
    rw [h₁.factor a ha]
    exact (mul_pos (hR a haa) (h₁.pos a ha)).le
  have hRc : ContinuousOn R (Icc a T) := by
    have hne : ∀ x ∈ Icc a T, s₁ x ≠ 0 := by
      intro x hx
      exact (h₁.pos x (hdom hx)).ne'
    have hw : ContinuousOn W₁ (Icc a T) := hW₁.mono hsub
    have hs : ContinuousOn s₁ (Icc a T) := h₁.cont.mono hdom
    refine (hw.div hs hne).congr ?_
    intro x hx
    exact (eq_div_iff (hne x hx)).2 (h₁.factor x (hdom hx)).symm
  have hRC : ContinuousOn (fun x => R x * C) (Icc a T) :=
    hRc.mul continuousOn_const
  obtain ⟨k, hk⟩ := isCompact_Icc.bddAbove_image hRC
  let F : ℝ → ℝ := fun x => W₁ x - W₂ x
  have hfac : ∀ x ∈ Ioc 0 T, F x = R x * (s₁ x - s₂ x) := by
    intro x hx
    dsimp only [F]
    rw [h₁.factor x hx, h₂.factor x hx, mul_sub]
  have hFa : 0 < F a := by
    rw [hfac a ha]
    exact mul_pos (hR a haa) (sub_pos.mpr h)
  have hFc : ContinuousOn F (Icc a 1) := hW₁.sub hW₂
  obtain ⟨t, ht, htpos, g, hg, hg₀, hmaj, hlt⟩ :=
    exists_exp_majorant (k := k) (F := F) ha1 hFc hFa
  have htT : t ≤ T := by
    by_contra! hgt
    have hx : t ∈ Icc T 1 := ⟨hgt.le, ht.2⟩
    change 0 < W₁ t - W₂ t at htpos
    rw [h₁.terminal t hx, h₂.terminal t hx, sub_self] at htpos
    exact (lt_irrefl _) htpos
  have hat : t ∈ Icc a T := ⟨ht.1, htT⟩
  have ht₀ : t ∈ Ioc 0 T := hdom hat
  have hRt : 0 < R t := hR t hat
  have hsle : s₂ t ≤ s₁ t := by
    by_contra! hrev
    rw [hfac t ht₀] at htpos
    exact (not_lt_of_ge
      (mul_nonpos_of_nonneg_of_nonpos hRt.le (sub_nonpos.mpr hrev.le))) htpos
  have hi : Icc t 1 ⊆ Icc a 1 := by
    intro x hx
    exact ⟨ht.1.trans hx.1, hx.2⟩
  have hdiff : s₁ t - s₂ t ≤ C * (∫ x in Icc t 1, g x) := by
    apply surplus_compare (hW₁.mono hi) (hW₂.mono hi) hg hg₀
      (h₁.pos t ht₀).le hsle hC
    · intro x hx
      exact hbound x (hi hx)
    · intro x hx
      exact hmaj x hx
    · exact h₁.equation t ht₀
    · exact h₂.equation t ht₀
  have hkt : R t * C ≤ k := hk ⟨t, hat, rfl⟩
  have hint : 0 ≤ ∫ x in Icc t 1, g x := integral_nonneg hg₀
  apply (not_le_of_gt hlt)
  calc
    F t = R t * (s₁ t - s₂ t) := hfac t ht₀
    _ ≤ R t * (C * (∫ x in Icc t 1, g x)) :=
      mul_le_mul_of_nonneg_left hdiff hRt.le
    _ = R t * C * (∫ x in Icc t 1, g x) := (mul_assoc _ _ _).symm
    _ ≤ k * (∫ x in Icc t 1, g x) :=
      mul_le_mul_of_nonneg_right hkt hint

theorem backward_unique {c T : ℝ} {R s₁ s₂ W₁ W₂ : ℝ → ℝ}
    (h₁ : BackwardSolution c T R s₁ W₁) (h₂ : BackwardSolution c T R s₂ W₂) :
    Set.EqOn s₁ s₂ (Ioc 0 T) := by
  intro a ha
  exact le_antisymm (backward_le h₁ h₂ a ha) (backward_le h₂ h₁ a ha)

end Projection
