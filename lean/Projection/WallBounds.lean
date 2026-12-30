-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Cutoff

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

theorem wall_bounds {T c : ℝ} (ht : T ∈ Ioo 0 (1/2)) (hc : 0 ≤ c) :
    ContinuousOn (wall c) (Ioc 0 T) ∧ AntitoneOn (wall c) (Ioc 0 T) ∧
    ∀ x ∈ Ioc 0 T, 0 < wall c x ∧ 0 < 2*(binEntropy x+c) := by
  have hsub : Ioc (0 : ℝ) T ⊆ Icc 0 (2 : ℝ)⁻¹ := by
    intro x hx
    refine ⟨hx.1.le, ?_⟩
    simpa only [one_div] using (hx.2.trans_lt ht.2).le
  have hpos : ∀ x ∈ Ioc (0 : ℝ) T, 0 < 2 * (binEntropy x + c) := by
    intro x hx
    have he : 0 < binEntropy x :=
      binEntropy_pos hx.1 (by linarith [hx.2, ht.2])
    exact mul_pos (by norm_num) (add_pos_of_pos_of_nonneg he hc)
  have hcont : ContinuousOn binEntropy (Ioc 0 T) :=
    binEntropy_continuous.continuousOn
  refine ⟨?_, ?_, ?_⟩
  · have hd : ContinuousOn (fun x => 2 * (binEntropy x + c)) (Ioc 0 T) :=
      continuousOn_const.mul (hcont.add continuousOn_const)
    unfold wall
    exact continuousOn_const.add
      (continuousOn_const.div hd (fun x hx => (hpos x hx).ne'))
  · intro x hx y hy hxy
    have he : binEntropy x ≤ binEntropy y :=
      binEntropy_strictMonoOn.monotoneOn (hsub hx) (hsub hy) hxy
    have hd : 2 * (binEntropy x + c) ≤ 2 * (binEntropy y + c) := by
      linarith
    unfold wall
    exact add_le_add le_rfl (one_div_le_one_div_of_le (hpos x hx) hd)
  · intro x hx
    refine ⟨?_, hpos x hx⟩
    unfold wall
    exact add_pos zero_lt_one (one_div_pos.mpr (hpos x hx))

private lemma wall_log_comparison {w s : ℝ} (hw : 0 < w) (hs : 0 < s) :
    max (log (w / s)) 0 * s ≤ max (w - s) 0 := by
  apply (le_div_iff₀ hs).mp
  refine max_le ?_ (div_nonneg (le_max_right _ _) hs.le)
  calc
    log (w / s) ≤ w / s - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hw hs)
    _ = (w - s) / s := by rw [sub_div, div_self hs.ne']
    _ ≤ max (w - s) 0 / s :=
      div_le_div_of_nonneg_right (le_max_left _ _) hs.le

private lemma wall_integral_comparison {W : ℝ → ℝ} {t s : ℝ}
    (hw : profileDomain W t) (hs : 0 < s) :
    tailLog W t s * s ≤ surplus W t s := by
  have hmax : Continuous (fun y : ℝ => max y 0) := by
    fun_prop
  have hlog : ContinuousOn (fun x => log (W x / s)) (Icc t 1) :=
    (hw.1.div_const s).log (fun x hx => (div_pos (hw.2 x hx) hs).ne')
  have hleft : ContinuousOn (fun x => max (log (W x / s)) 0) (Icc t 1) :=
    hmax.comp_continuousOn hlog
  have hl : ContinuousOn (fun x => max (log (W x / s)) 0 * s) (Icc t 1) :=
    hleft.mul continuousOn_const
  have hsub : ContinuousOn (fun x => W x - s) (Icc t 1) :=
    hw.1.sub continuousOn_const
  have hr : ContinuousOn (fun x => max (W x - s) 0) (Icc t 1) :=
    hmax.comp_continuousOn hsub
  unfold tailLog surplus
  rw [← integral_mul_const]
  refine setIntegral_mono_on hl.integrableOn_Icc hr.integrableOn_Icc
    measurableSet_Icc ?_
  intro x hx
  exact wall_log_comparison (hw.2 x hx) hs

theorem below_wall {W : ℝ → ℝ} {c t s : ℝ} (hc : 0 ≤ c)
    (ht : t ∈ Ioo 0 (1/2)) (hw : profileDomain W t)
    (hs : 0 < s) (hm : surplus W t s = 1)
    (he : tailLog W t s = 2*(binEntropy t+c)) :
    s < wall c t := by
  have hpos : 0 < 2 * (binEntropy t + c) :=
    ((wall_bounds ht hc).2.2 t ⟨ht.1, le_rfl⟩).2
  have hbound := wall_integral_comparison hw hs
  rw [he, hm] at hbound
  have hle : s ≤ 1 / (2 * (binEntropy t + c)) := by
    apply (le_div_iff₀ hpos).mpr
    rw [mul_comm]
    exact hbound
  unfold wall
  linarith

end Projection
