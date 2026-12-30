-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.WaterFill

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

theorem clipping_integral {t s : ℝ} {z w : ℝ → ℝ} (hs : 0 < s)
    (hw : ∀ x ∈ Icc t 1, 0 < w x) (hz : MapsTo z (Icc t 1) (Ico 0 1))
    (h1 : IntegrableOn (fun x => w x * z x) (Icc t 1))
    (h2 : IntegrableOn (fun x => f (z x)) (Icc t 1))
    (h3 : IntegrableOn (fun x => max (w x-s) 0) (Icc t 1))
    (h4 : IntegrableOn (fun x => max (Real.log (w x/s)) 0) (Icc t 1))
    (hcost : (∫ x in Icc t 1, f (z x)) ≤ ∫ x in Icc t 1, max (Real.log (w x/s)) 0) :
    (∫ x in Icc t 1, w x * z x) ≤ ∫ x in Icc t 1, max (w x-s) 0 := by
  unfold IntegrableOn at h1 h2 h3 h4
  have hle :
      (∫ x in Icc t 1, w x * z x - s * f (z x)) ≤
        ∫ x in Icc t 1, max (w x-s) 0 - s * max (Real.log (w x/s)) 0 := by
    refine setIntegral_mono_on (h1.sub (h2.const_mul s))
      (h3.sub (h4.const_mul s)) measurableSet_Icc ?_
    intro x hx
    exact (clipping (hw x hx) hs (hz hx)).1
  rw [integral_sub h1 (h2.const_mul s),
      integral_sub h3 (h4.const_mul s),
      integral_const_mul s, integral_const_mul s] at hle
  linarith only [hle, mul_le_mul_of_nonneg_left hcost hs.le]

end Projection
