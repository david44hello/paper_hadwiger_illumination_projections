-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Backward
public import Projection.ClippingIntegral

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

theorem excess_mass {a b t : ℝ} (hab : a < b) (ht : 0 < t)
    {w : ℝ → ℝ} (h : IntegrableOn w (Icc a b))
    (hpos : ∀ x ∈ Icc a b, 0 < w x)
    (h1 : (∫ x in Icc a b, max (w x - t) 0) = 1) :
    1 < ∫ x in Icc a b, w x := by
  have hw : Integrable w (volume.restrict (Icc a b)) := h
  have hg : Integrable (fun x => max (w x - t) 0)
      (volume.restrict (Icc a b)) := by
    by_contra hbad
    rw [integral_undef hbad] at h1
    exact zero_ne_one h1
  have hlt : ∀ x ∈ Icc a b, 0 < w x - max (w x - t) 0 := by
    intro x hx
    exact sub_pos.mpr (max_lt (sub_lt_self _ ht) (hpos x hx))
  have hnn : 0 ≤ᵐ[volume.restrict (Icc a b)]
      (fun x => w x - max (w x - t) 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact (hlt x hx).le
  have hsub : Icc a b ⊆ Function.support (fun x => w x - max (w x - t) 0) := by
    intro x hx
    exact (hlt x hx).ne'
  have hmass : 0 < volume.restrict (Icc a b) (Icc a b) := by
    rw [Measure.restrict_apply measurableSet_Icc, inter_self, Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  have hdiff : 0 < ∫ x in Icc a b, w x - max (w x - t) 0 := by
    exact (integral_pos_iff_support_of_nonneg_ae hnn (hw.sub hg)).2
      (lt_of_lt_of_le hmass (measure_mono hsub))
  rw [integral_sub hw hg, h1] at hdiff
  exact sub_pos.mp hdiff

theorem larger_cost {w z : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hw : ∀ x ∈ Icc (0:ℝ) 1, 0 < w x) (hz : MapsTo z (Icc 0 1) (Ico 0 1))
    (h1 : IntegrableOn (fun x => w x * z x) (Icc 0 1))
    (h2 : IntegrableOn (fun x => f (z x)) (Icc 0 1))
    (h3 : IntegrableOn (fun x => max (w x-s) 0) (Icc 0 1))
    (h4 : IntegrableOn (fun x => max (log (w x/s)) 0) (Icc 0 1))
    (hroot : surplus w 0 s = 1) (hgain : 1 < ∫ x in Icc (0:ℝ) 1, w x * z x) :
    tailLog w 0 s < cost z := by
  by_contra hnot
  have hcost : cost z ≤ tailLog w 0 s := le_of_not_gt hnot
  have hle : (∫ x in Icc (0:ℝ) 1, w x * z x) ≤ surplus w 0 s :=
    clipping_integral hs hw hz h1 h2 h3 h4 hcost
  rw [hroot] at hle
  exact (not_lt_of_ge hle) hgain

end Projection
