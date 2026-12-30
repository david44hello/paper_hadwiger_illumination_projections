-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.MassRoot

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private lemma unit_root_lt_false {μ : Measure ℝ} {w : ℝ → ℝ}
    {a b : ℝ} (hab : a < b)
    (hfa : (∫ x, max (w x - a) 0 ∂μ) = 1)
    (hfb : (∫ x, max (w x - b) 0 ∂μ) = 1) : False := by
  have ha : Integrable (fun x => max (w x - a) 0) μ := by
    by_contra h
    rw [integral_undef h] at hfa
    norm_num at hfa
  have hb : Integrable (fun x => max (w x - b) 0) μ := by
    by_contra h
    rw [integral_undef h] at hfb
    norm_num at hfb
  have hn : ∀ᵐ x ∂μ, 0 ≤ max (w x - a) 0 - max (w x - b) 0 := by
    filter_upwards with x
    exact sub_nonneg.mpr (max_le_max (sub_le_sub_left hab.le _) le_rfl)
  have hz : (∫ x, max (w x - a) 0 - max (w x - b) 0 ∂μ) = 0 := by
    rw [integral_sub ha hb, hfa, hfb, sub_self]
  have heq := (integral_eq_zero_iff_of_nonneg_ae hn (ha.sub hb)).mp hz
  have hb0 : (fun x => max (w x - b) 0) =ᵐ[μ] (fun _ => (0 : ℝ)) := by
    filter_upwards [heq] with x hx
    change max (w x - a) 0 - max (w x - b) 0 = 0 at hx
    change max (w x - b) 0 = 0
    apply max_eq_right
    by_contra! h
    rw [max_eq_left h.le] at hx
    linarith [le_max_left (w x - a) (0 : ℝ)]
  rw [integral_congr_ae hb0, integral_zero] at hfb
  norm_num at hfb

theorem unit_root {W : ℝ → ℝ} {u : ℝ} (hi : IntegrableOn W (Ioc 0 1))
    (hp : ∀ x ∈ Ioc (0:ℝ) 1, 0 < W x) (hu : 0 < u) (he : surplus W 0 u = 1) :
    ∀ v, 0 < v → surplus W 0 v = 1 → v = u := by
  intro v _ hv
  unfold surplus at he hv
  rcases lt_trichotomy v u with h | h | h
  · exact False.elim (unit_root_lt_false
      (μ := volume.restrict (Icc (0 : ℝ) 1)) (w := W) h hv he)
  · exact h
  · exact False.elim (unit_root_lt_false
      (μ := volume.restrict (Icc (0 : ℝ) 1)) (w := W) h he hv)

end Projection
