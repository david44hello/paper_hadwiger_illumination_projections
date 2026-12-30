-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.BackwardFacts

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private lemma suffix_pointwise {w p q C : ℝ}
    (hw : w ≤ C) (hq : 0 ≤ q) (hqp : q ≤ p) (hp : p ≤ C) :
    C * max (w - p) 0 ≤ (C - (p - q)) * max (w - q) 0 := by
  have hd : 0 ≤ C - (p - q) := by linarith
  rcases le_total w p with hwp | hpw
  · rw [max_eq_right (sub_nonpos.mpr hwp), mul_zero]
    exact mul_nonneg hd (le_max_right _ _)
  · rw [max_eq_left (sub_nonneg.mpr hpw),
        max_eq_left (sub_nonneg.mpr (hqp.trans hpw))]
    have hgap : 0 ≤ C - (w - q) := by linarith
    linarith only [mul_nonneg (sub_nonneg.mpr hqp) hgap]

private lemma suffix_interval_integrable {x u v : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc x 1))
    (hxu : x ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    IntervalIntegrable g volume u v := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le huv]
  exact hg.mono (Icc_subset_Icc hxu hv)

private lemma suffix_continuous {W : ℝ → ℝ} {x : ℝ}
    (hW : ContinuousOn W (Icc x 1)) (p : ℝ) :
    ContinuousOn (fun z => max (W z - p) 0) (Icc x 1) := by
  have hu : ContinuousOn (fun z => W z - p) (Icc x 1) :=
    hW.sub continuousOn_const
  have heq : (fun z => max (W z - p) 0) =
      (fun z => (W z - p + ‖W z - p‖) * (1 / 2 : ℝ)) := by
    funext z
    rw [Real.norm_eq_abs]
    rcases le_total (W z - p) 0 with h | h
    · rw [max_eq_right h, abs_of_nonpos h]
      ring
    · rw [max_eq_left h, abs_of_nonneg h]
      ring
  rw [heq]
  exact (hu.add hu.norm).mul continuousOn_const

private lemma suffix_mass_bound {W : ℝ → ℝ} {x y p q C : ℝ}
    (hxy : x ≤ y) (hy : y ≤ 1)
    (hW : ContinuousOn W (Icc x 1))
    (hbound : ∀ z ∈ Icc x 1, W z ≤ C)
    (hq : 0 < q) (hqp : q ≤ p) (hp : p ≤ C)
    (hex : surplus W x p = 1) (hey : surplus W y q = 1) :
    p - q ≤ C ^ 2 * (y - x) := by
  have hC : 0 < C := hq.trans_le (hqp.trans hp)
  let f : ℝ → ℝ := fun z => max (W z - p) 0
  let g : ℝ → ℝ := fun z => max (W z - q) 0
  have hf : ContinuousOn f (Icc x 1) :=
    suffix_continuous hW p
  have hg : ContinuousOn g (Icc x 1) :=
    suffix_continuous hW q
  have hfl : IntervalIntegrable f volume x y :=
    suffix_interval_integrable hf le_rfl hxy hy
  have hfr : IntervalIntegrable f volume y 1 :=
    suffix_interval_integrable hf hxy hy le_rfl
  have hxint : (∫ z in x..(1 : ℝ), f z) = 1 := by
    rw [intervalIntegral.integral_of_le (hxy.trans hy),
        ← integral_Icc_eq_integral_Ioc]
    exact hex
  have hyint : (∫ z in y..(1 : ℝ), g z) = 1 := by
    rw [intervalIntegral.integral_of_le hy,
        ← integral_Icc_eq_integral_Ioc]
    exact hey
  have hshort : (∫ z in x..y, f z) ≤ (y - x) * C := by
    have hconst : IntervalIntegrable (fun _ : ℝ => C) volume x y :=
      continuous_const.intervalIntegrable _ _
    have hle : ∀ z ∈ Icc x y, f z ≤ C := by
      intro z hz
      have hw := hbound z ⟨hz.1, hz.2.trans hy⟩
      exact max_le ((sub_le_self _ (hq.le.trans hqp)).trans hw) hC.le
    have hcomp := intervalIntegral.integral_mono_on hxy hfl hconst hle
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using hcomp
  have hlong : C * (∫ z in y..(1 : ℝ), f z) ≤ C - (p - q) := by
    have hfC : IntervalIntegrable (fun z => C * f z) volume y 1 :=
      suffix_interval_integrable (continuousOn_const.mul hf) hxy hy le_rfl
    have hgC : IntervalIntegrable (fun z => (C - (p - q)) * g z) volume y 1 :=
      suffix_interval_integrable (continuousOn_const.mul hg) hxy hy le_rfl
    calc
      C * (∫ z in y..(1 : ℝ), f z) =
          ∫ z in y..(1 : ℝ), C * f z := by
            rw [intervalIntegral.integral_const_mul]
      _ ≤ ∫ z in y..(1 : ℝ), (C - (p - q)) * g z := by
            apply intervalIntegral.integral_mono_on hy hfC hgC
            intro z hz
            exact suffix_pointwise (hbound z ⟨hxy.trans hz.1, hz.2⟩)
              hq.le hqp hp
      _ = C - (p - q) := by
            rw [intervalIntegral.integral_const_mul, hyint, mul_one]
  have hmain : C ≤ C * ((y - x) * C) + (C - (p - q)) := by
    calc
      C = C * ((∫ z in x..y, f z) + (∫ z in y..(1 : ℝ), f z)) := by
            rw [intervalIntegral.integral_add_adjacent_intervals hfl hfr,
                hxint, mul_one]
      _ ≤ C * ((y - x) * C) + (C - (p - q)) := by
            rw [mul_add]
            exact add_le_add (mul_le_mul_of_nonneg_left hshort hC.le) hlong
  linarith only [hmain]

theorem suffix_lipschitz {T c : ℝ} {R s W : ℝ → ℝ}
    (hs : BackwardSolution c T R s W) {a : ℝ} (ha : a ∈ Ioc 0 T) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Icc a T, ∀ y ∈ Icc a T, |s x - s y| ≤ L * |x-y| := by
  have hT : T ≤ 1 := by linarith [hs.time.2]
  have hW := (hs.profile_on ha.1).1
  obtain ⟨C, hupper⟩ := (isCompact_Icc.image_of_continuousOn hW).bddAbove
  have hbound : ∀ z ∈ Icc a 1, W z ≤ C := by
    intro z hz
    exact hupper ⟨z, hz, rfl⟩
  have hsub : Icc a T ⊆ Ioc (0 : ℝ) T := by
    intro z hz
    exact ⟨ha.1.trans_le hz.1, hz.2⟩
  have horder : ∀ x ∈ Icc a T, ∀ y ∈ Icc a T, x ≤ y →
      |s x - s y| ≤ C ^ 2 * |x - y| := by
    intro x hx y hy hxy
    have hx' := hsub hx
    have hy' := hsub hy
    have hsyx : s y ≤ s x :=
      hs.decreasing.1.antitoneOn hx' hy' hxy
    have hxR : 1 < R x :=
      (hs.root x ⟨hx'.1, lt_of_le_of_lt hx.2 hs.time.2⟩).1
    have hsx : s x < W x := by
      rw [hs.factor x hx']
      simpa only [one_mul] using mul_lt_mul_of_pos_right hxR (hs.pos x hx')
    have hpx : s x ≤ C :=
      hsx.le.trans (hbound x ⟨hx.1, hx.2.trans hT⟩)
    have hWx : ContinuousOn W (Icc x 1) :=
      hW.mono (Icc_subset_Icc hx.1 le_rfl)
    have hbx : ∀ z ∈ Icc x 1, W z ≤ C := by
      intro z hz
      exact hbound z ⟨hx.1.trans hz.1, hz.2⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hsyx), abs_sub_comm x y,
        abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact suffix_mass_bound hxy (hy.2.trans hT) hWx hbx
      (hs.pos y hy') hsyx hpx (hs.equation x hx') (hs.equation y hy')
  refine ⟨C ^ 2, sq_nonneg C, ?_⟩
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · exact horder x hx y hy hxy
  · rw [abs_sub_comm (s x) (s y), abs_sub_comm x y]
    exact horder y hy x hx hyx

end Projection
