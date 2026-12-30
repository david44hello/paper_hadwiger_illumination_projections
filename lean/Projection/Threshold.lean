-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Rate

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

theorem log_level_bound {w : ℝ → ℝ} {t s h : ℝ} (hs : 0 < s) (hh : 0 < h)
    (hw : ∀ x ∈ Icc t 1, 0 < w x)
    (hi : IntegrableOn (fun x => max (w x-s) 0) (Icc t 1))
    (hl : IntegrableOn (fun x => max (log (w x/s)) 0) (Icc t 1))
    (h1 : (∫ x in Icc t 1, max (w x-s) 0) = 1)
    (h2 : (∫ x in Icc t 1, max (log (w x/s)) 0) = 2*h) :
    s ≤ 1/(2*h) := by
  have hsmul : IntegrableOn (fun x => s * max (log (w x/s)) 0) (Icc t 1) := by
    unfold IntegrableOn at hl ⊢
    exact hl.const_mul s
  have hle : (∫ x in Icc t 1, s * max (log (w x/s)) 0) ≤
      ∫ x in Icc t 1, max (w x-s) 0 := by
    refine setIntegral_mono_on hsmul hi measurableSet_Icc ?_
    intro x hx
    change s * max (log (w x/s)) 0 ≤ max (w x-s) 0
    rcases le_total (log (w x/s)) 0 with hlog | hlog
    · rw [max_eq_right hlog, mul_zero]
      exact le_max_right _ _
    · rw [max_eq_left hlog]
      refine le_trans ?_ (le_max_left _ _)
      rw [mul_comm, ← le_div_iff₀ hs, sub_div, div_self hs.ne']
      exact Real.log_le_sub_one_of_pos (div_pos (hw x hx) hs)
  rw [integral_const_mul, h1, h2] at hle
  exact (le_div_iff₀ (by positivity : 0 < 2*h)).2 hle

end Projection
