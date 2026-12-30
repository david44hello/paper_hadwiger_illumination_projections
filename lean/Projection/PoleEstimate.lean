-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Polar

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private lemma strict_lower_of_sq {x y : ℝ} (hy : 0 ≤ y)
    (h : x ^ 2 < y ^ 2) : x < y := by
  by_contra! h'
  have hp := mul_nonneg (sub_nonneg.mpr h') (add_nonneg (hy.trans h') hy)
  nlinarith only [hp, h]

private lemma support_level_sq (t : ℝ) :
    (Real.sqrt (3 / 7) * Real.sqrt (t ^ 2 + 1)) ^ 2 =
      (3 / 7 : ℝ) * (t ^ 2 + 1) := by
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 7),
    Real.sq_sqrt (by positivity : 0 ≤ t ^ 2 + 1)]

private lemma pole_test (t : ℝ) (ht : t ^ 2 = 25 / 16) :
    1 < Real.sqrt (3 / 7) * Real.sqrt (t ^ 2 + 1) := by
  apply strict_lower_of_sq (by positivity)
  rw [support_level_sq, ht]
  norm_num

private lemma north_lower {v : Oct → Tri} (hv : limiting v) (hs : support3 v)
    (hbound : ∀ s a, horizontal (v s) a ≤ 1 ∧ |v s 0| ≤ 1) (a : ℝ) :
    -(1 / 4 : ℝ) < horizontal (v north) a := by
  obtain ⟨s, h⟩ := hs (5 / 4) a
  have hbig := lt_trans (pole_test (5 / 4) (by norm_num)) h
  have hpos : 0 < v s 0 := by
    linarith only [hbig, (hbound s a).1]
  have hn : s = north := by
    by_contra hn
    have hso : s ≠ south := by
      intro he
      rw [he] at hpos
      exact (not_lt_of_ge hv.2.2.1) hpos
    exact (ne_of_gt hpos) (hv.2.2.2 s hn hso)
  rw [hn] at hbig
  have hb := (abs_le.mp (hbound north a).2).2
  linarith only [hbig, hb]

private lemma south_lower {v : Oct → Tri} (hv : limiting v) (hs : support3 v)
    (hbound : ∀ s a, horizontal (v s) a ≤ 1 ∧ |v s 0| ≤ 1) (a : ℝ) :
    -(1 / 4 : ℝ) < horizontal (v south) a := by
  obtain ⟨s, h⟩ := hs (-(5 / 4)) a
  have hbig := lt_trans (pole_test (-(5 / 4)) (by norm_num)) h
  have hneg : v s 0 < 0 := by
    linarith only [hbig, (hbound s a).1]
  have hso : s = south := by
    by_contra hso
    have hn : s ≠ north := by
      intro he
      rw [he] at hneg
      exact (not_lt_of_ge hv.2.1) hneg
    exact (ne_of_lt hneg) (hv.2.2.2 s hn hso)
  rw [hso] at hbig
  have hb := (abs_le.mp (hbound south a).2).1
  linarith only [hbig, hb]

private lemma horizontal_shift (x : Tri) (a : ℝ) :
    horizontal x (a + π) = -horizontal x a := by
  unfold horizontal
  rw [Real.cos_add, Real.sin_add, Real.cos_pi, Real.sin_pi]
  ring

private lemma pole_bounds {v : Oct → Tri} (hv : limiting v) (hs : support3 v)
    (hbound : ∀ s a, horizontal (v s) a ≤ 1 ∧ |v s 0| ≤ 1) (a : ℝ) :
    |horizontal (v north) a| < 1 / 3 ∧
    |horizontal (v south) a| < 1 / 3 := by
  have hn := north_lower hv hs hbound a
  have hn' := north_lower hv hs hbound (a + π)
  have hso := south_lower hv hs hbound a
  have hso' := south_lower hv hs hbound (a + π)
  rw [horizontal_shift] at hn' hso'
  constructor
  · exact abs_lt.mpr ⟨by linarith only [hn], by linarith only [hn']⟩
  · exact abs_lt.mpr ⟨by linarith only [hso], by linarith only [hso']⟩

private lemma support_tangent (t : ℝ) :
    (2 * Real.sqrt 3 + 3 * t) / 7 ≤
      Real.sqrt (3 / 7) * Real.sqrt (t ^ 2 + 1) := by
  have hsq : ((2 * Real.sqrt 3 + 3 * t) / 7) ^ 2 ≤
      (Real.sqrt (3 / 7) * Real.sqrt (t ^ 2 + 1)) ^ 2 := by
    rw [support_level_sq]
    have hr := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    nlinarith only [hr, sq_nonneg (2 * t - Real.sqrt 3)]
  have hnn : 0 ≤ Real.sqrt (3 / 7) * Real.sqrt (t ^ 2 + 1) := by
    positivity
  by_contra! hlt
  have hp := mul_pos (sub_pos.mpr hlt)
    (add_pos_of_pos_of_nonneg (lt_of_le_of_lt hnn hlt) hnn)
  nlinarith only [hp, hsq]

private lemma chosen_height_bounds {u : ℝ} (hu : |u| < 1 / 3) :
    0 < Real.sqrt 3 / 2 - 7 * u / 4 ∧
    1 / 3 < (Real.sqrt 3 / 2 - 7 * u / 4) + u := by
  have hr : (3 : ℝ) / 2 < Real.sqrt 3 := by
    apply strict_lower_of_sq (Real.sqrt_nonneg 3)
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hu' := (abs_lt.mp hu).2
  constructor
  · linarith only [hr, hu']
  · linarith only [hr, hu']

private lemma chosen_support_level (u : ℝ) :
    (Real.sqrt 3 / 2 - 7 * u / 4) + u ≤
      Real.sqrt (3 / 7) *
        Real.sqrt ((Real.sqrt 3 / 2 - 7 * u / 4) ^ 2 + 1) := by
  calc
    (Real.sqrt 3 / 2 - 7 * u / 4) + u =
        (2 * Real.sqrt 3 + 3 * (Real.sqrt 3 / 2 - 7 * u / 4)) / 7 := by
          ring
    _ ≤ _ := support_tangent _

theorem polar_saving {v : Oct → Tri} (hv : limiting v) (hs : support3 v)
    (hbound : ∀ s a, horizontal (v s) a ≤ 1 ∧ |v s 0| ≤ 1) (a : ℝ) :
    |horizontal (v north) a| < 1/3 ∧ |horizontal (v south) a| < 1/3 ∧
    ∃ s, s ≠ north ∧ s ≠ south ∧
      Real.sqrt 3 / 2 - 3 / 4 * horizontal (v north) a < horizontal (v s) a := by
  obtain ⟨hn, hso⟩ := pole_bounds hv hs hbound a
  refine ⟨hn, hso, ?_⟩
  let u := horizontal (v north) a
  let t := Real.sqrt 3 / 2 - 7 * u / 4
  have ht : 0 < t ∧ 1 / 3 < t + u := chosen_height_bounds hn
  have hlevel : t + u ≤ Real.sqrt (3 / 7) * Real.sqrt (t ^ 2 + 1) :=
    chosen_support_level u
  obtain ⟨s, h⟩ := hs t a
  have hlt : t + u < t * v s 0 + horizontal (v s) a :=
    lt_of_le_of_lt hlevel h
  have hneN : s ≠ north := by
    intro he
    rw [he] at hlt
    change t + u < t * v north 0 + u at hlt
    have hle : t * v north 0 ≤ t * 1 :=
      mul_le_mul_of_nonneg_left (abs_le.mp (hbound north a).2).2 ht.1.le
    linarith only [hle, hlt]
  have hneS : s ≠ south := by
    intro he
    rw [he] at hlt
    have hle : t * v south 0 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ht.1.le hv.2.2.1
    have hso' := (abs_lt.mp hso).2
    linarith only [hle, hlt, ht.2, hso']
  refine ⟨s, hneN, hneS, ?_⟩
  rw [hv.2.2.2 s hneN hneS, mul_zero, zero_add] at hlt
  calc
    Real.sqrt 3 / 2 - 3 / 4 * horizontal (v north) a = t + u := by
      dsimp [t, u]
      ring
    _ < horizontal (v s) a := hlt

end Projection
