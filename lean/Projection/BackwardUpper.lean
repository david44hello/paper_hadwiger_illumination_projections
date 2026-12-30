-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Backward
public import Projection.Threshold

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private lemma continuousOn_max_zero {f : ℝ → ℝ} {K : Set ℝ}
    (hf : ContinuousOn f K) :
    ContinuousOn (fun x => max (f x) 0) K := by
  have h : ContinuousOn (fun x => (f x + ‖f x‖) / 2) K :=
    (hf.add hf.norm).div continuousOn_const
      (fun _ _ => (by norm_num : (2 : ℝ) ≠ 0))
  apply h.congr
  intro x _
  change max (f x) 0 = (f x + ‖f x‖) / 2
  rw [Real.norm_eq_abs]
  rcases le_total 0 (f x) with hx | hx
  · rw [max_eq_left hx, abs_of_nonneg hx]
    ring
  · rw [max_eq_right hx, abs_of_nonpos hx]
    ring

theorem backward_upper {c T : ℝ} {R s W : ℝ → ℝ} (hc : 0 < c)
    (hs : BackwardSolution c T R s W)
    (he : ∀ t ∈ Ioc 0 T, tailLog W t (s t) = 2*(binEntropy t+c)) :
    ∀ t ∈ Ioc 0 T, s t ≤ 1/(2*c) := by
  have hT1 : T ≤ 1 := by linarith [hs.time.2]
  have hWpos : ∀ x ∈ Ioc 0 T, 0 < W x := by
    intro x hx
    rw [hs.factor x hx]
    have hR := (hs.root x ⟨hx.1, hx.2.trans_lt hs.time.2⟩).1
    exact mul_pos (lt_trans zero_lt_one hR) (hs.pos x hx)
  have hpeak : 0 < 1 / peak c := by
    rw [← hs.terminal T ⟨le_rfl, hT1⟩]
    exact hWpos T ⟨hs.time.1, le_rfl⟩
  intro t ht
  have ht1 : t ≤ 1 := ht.2.trans hT1
  have hbin : 0 ≤ binEntropy t := by
    apply binEntropy_nonneg <;>
      first | exact ht.1.le | exact ht1 | exact ⟨ht.1.le, ht1⟩
  have hst := hs.pos t ht
  have hw : ∀ x ∈ Icc t 1, 0 < W x := by
    intro x hx
    rcases le_total x T with hxt | htx
    · exact hWpos x ⟨ht.1.trans_le hx.1, hxt⟩
    · rw [hs.terminal x ⟨htx, hx.2⟩]
      exact hpeak
  have hcont : ContinuousOn W (Icc t 1) := by
    exact hs.weight.mono (fun x hx => ⟨ht.1.trans_le hx.1, hx.2⟩)
  have hi : IntegrableOn (fun x => max (W x - s t) 0) (Icc t 1) := by
    have hsub : ContinuousOn (fun x => W x - s t) (Icc t 1) :=
      hcont.sub continuousOn_const
    exact (continuousOn_max_zero hsub).integrableOn_compact isCompact_Icc
  have hl : IntegrableOn (fun x => max (log (W x / s t)) 0) (Icc t 1) := by
    have hdiv : ContinuousOn (fun x => W x / s t) (Icc t 1) :=
      hcont.div continuousOn_const (fun _ _ => hst.ne')
    have hlog : ContinuousOn (fun x => log (W x / s t)) (Icc t 1) :=
      hdiv.log (fun x hx => (div_pos (hw x hx) hst).ne')
    exact (continuousOn_max_zero hlog).integrableOn_compact isCompact_Icc
  have hu : s t ≤ 1 / (2 * (binEntropy t + c)) :=
    log_level_bound hst (add_pos_of_nonneg_of_pos hbin hc) hw hi hl
      (hs.equation t ht) (he t ht)
  exact hu.trans (one_div_le_one_div_of_le (by positivity) (by linarith))

end Projection
