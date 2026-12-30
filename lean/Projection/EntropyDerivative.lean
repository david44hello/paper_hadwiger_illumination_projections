-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.VaryingMean
public import Projection.EnvelopeIneq
public import Projection.EnvelopePoint

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private lemma entropy_profileDomain {W : ℝ → ℝ} {a : ℝ}
    (hw : ContinuousOn W (Ioc 0 1))
    (hp : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < W x)
    (ha : a ∈ Ioc (0 : ℝ) 1) :
    profileDomain W a := by
  have hsub : Icc a 1 ⊆ Ioc (0 : ℝ) 1 := by
    intro x hx
    exact ⟨ha.1.trans_le hx.1, hx.2⟩
  exact ⟨hw.mono hsub, fun x hx => hp x (hsub hx)⟩

private lemma entropy_intervalIntegrable {W : ℝ → ℝ} {a u : ℝ}
    (ha : a ≤ 1) (hW : profileDomain W a) (hu : 0 < u) :
    IntervalIntegrable (fun x => integrand (W x) u) volume a 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le ha]
  intro x hx
  have hpair : ContinuousWithinAt (fun z => (W z, u)) (Icc a 1) x :=
    (hW.1 x hx).prodMk continuousWithinAt_const
  exact (integrand_continuous (hW.2 x hx) hu).tendsto.comp hpair.tendsto

private lemma entropy_freeCost_sub {W : ℝ → ℝ} {t y u : ℝ}
    (ht : t ≤ 1) (hy : y ≤ 1)
    (hWt : profileDomain W t) (hWy : profileDomain W y)
    (hu : 0 < u) :
    freeCost W y u - freeCost W t u =
      -(∫ x in t..y, integrand (W x) u) := by
  have ht1 := entropy_intervalIntegrable ht hWt hu
  have hy1 := entropy_intervalIntegrable hy hWy hu
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (ht1.trans hy1.symm) hy1
  unfold freeCost
  rw [← hadj]
  ring

private lemma entropy_sub_bounds {W s : ℝ → ℝ} {t y : ℝ}
    (ht : t ≤ 1) (hy : y ≤ 1)
    (hWt : profileDomain W t) (hWy : profileDomain W y)
    (hst : 0 < s t) (hsy : 0 < s y)
    (het : surplus W t (s t) = 1) (hey : surplus W y (s y) = 1) :
    -(∫ x in t..y, integrand (W x) (s t)) ≤
        entropyCost W s y - entropyCost W s t ∧
      entropyCost W s y - entropyCost W s t ≤
        -(∫ x in t..y, integrand (W x) (s y)) := by
  obtain ⟨et, mt⟩ := envelope_max ht hWt hst het
  obtain ⟨ey, my⟩ := envelope_max hy hWy hsy hey
  unfold entropyCost
  rw [← entropy_freeCost_sub ht hy hWt hWy hst,
      ← entropy_freeCost_sub ht hy hWt hWy hsy]
  constructor
  · exact sub_le_sub (my (s t) hst) et.ge
  · exact sub_le_sub ey.ge (mt (s y) hsy)

private lemma entropy_scaled_bounds {a b c r : ℝ}
    (h₁ : -a ≤ c) (h₂ : c ≤ -b) :
    min (-(r * a)) (-(r * b)) ≤ r * c ∧
      r * c ≤ max (-(r * a)) (-(r * b)) := by
  simp only [← mul_neg]
  rcases le_total 0 r with hr | hr
  · constructor
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left h₁ hr)
    · exact (mul_le_mul_of_nonneg_left h₂ hr).trans (le_max_right _ _)
  · constructor
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left h₂ hr)
    · exact (mul_le_mul_of_nonpos_left h₁ hr).trans (le_max_left _ _)

theorem entropy_derivative {W s : ℝ → ℝ} {t : ℝ}
    (ht : t ∈ Ioo 0 1) (hw : ContinuousOn W (Ioc 0 1))
    (hp : ∀ x ∈ Ioc (0:ℝ) 1, 0 < W x) (hs : ContinuousAt s t)
    (hs0 : 0 < s t) (he : ∀ᶠ y in 𝓝 t, surplus W y (s y) = 1) :
    HasDerivAt (entropyCost W s) (-integrand (W t) (s t)) t := by
  have ht' : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
  have hWt := entropy_profileDomain hw hp ht'
  have hw0 := hp t ht'
  have het : surplus W t (s t) = 1 := he.self_of_nhds
  have hpos : ∀ᶠ y in 𝓝 t, 0 < s y :=
    hs.tendsto.eventually
      (show ∀ᶠ z in 𝓝 (s t), 0 < z from Ioi_mem_nhds hs0)
  let A : ℝ → ℝ := fun y =>
    -((y - t)⁻¹ * ∫ x in t..y, integrand (W x) (s t))
  let B : ℝ → ℝ := fun y =>
    -((y - t)⁻¹ * ∫ x in t..y, integrand (W x) (s y))
  have hA : Tendsto A (𝓝[≠] t) (𝓝 (-integrand (W t) (s t))) :=
    (mean_integrand (s := fun _ : ℝ => s t)
      hw ht continuousAt_const hw0 hs0).neg
  have hB : Tendsto B (𝓝[≠] t) (𝓝 (-integrand (W t) (s t))) :=
    (mean_integrand hw ht hs hw0 hs0).neg
  have hmin := hA.min hB
  have hmax := hA.max hB
  rw [min_self] at hmin
  rw [max_self] at hmax
  have hb : ∀ᶠ y in 𝓝[≠] t,
      min (A y) (B y) ≤ slope (entropyCost W s) t y ∧
      slope (entropyCost W s) t y ≤ max (A y) (B y) := by
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2, hpos, he] with y hy hsy hey
    have hy' : y ∈ Ioc (0 : ℝ) 1 := ⟨hy.1, hy.2.le⟩
    have hWy := entropy_profileDomain hw hp hy'
    obtain ⟨h₁, h₂⟩ := entropy_sub_bounds (s := s)
      ht.2.le hy.2.le hWt hWy hs0 hsy het hey
    rw [slope_def_module, smul_eq_mul]
    exact entropy_scaled_bounds (r := (y - t)⁻¹) h₁ h₂
  rw [hasDerivAt_iff_tendsto_slope]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hmax
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

end Projection
