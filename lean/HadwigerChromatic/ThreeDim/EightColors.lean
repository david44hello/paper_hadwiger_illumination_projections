-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerChromatic.Defs
public import HadwigerChromatic.Core.Basic
public import HadwigerChromatic.Core.Witnesses
public import HadwigerChromatic.Core.Parallelotope
public import HadwigerChromatic.Core.FiberTilt
public import HadwigerChromatic.Core.DanzerGrunbaum
public import HadwigerChromatic.Core.PlanarCross
public import HadwigerChromatic.Core.FiberTiltBridge
public import HadwigerChromatic.ThreeDim.ClosedCap
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Tactic

/-!
# Theorem 10.2 (`thm:eight-colors`): Point Fibers with Seven or Eight Colors

Proves Section 13 (`sec:eight-colors`, including Proposition `prop:eight-lists`) of
the paper (version 1).
-/

open Set Finset Filter Topology
open scoped RealInnerProductSpace Classical

@[expose] public section

namespace HadwigerChromatic.ThreeDim

private lemma radius_pos : 0 < R_const := by
  unfold R_const
  positivity

private lemma radius_sq : R_const ^ 2 = 3 / 7 := by
  unfold R_const
  exact Real.sq_sqrt (by norm_num)

private lemma radius_lt_one : R_const < 1 := by
  nlinarith [radius_sq, radius_pos]

private lemma sin_critical : Real.sin (Real.arcsin R_const) = R_const := by
  exact Real.sin_arcsin (by linarith [radius_pos]) radius_lt_one.le

private lemma critical_lt_half_pi : Real.arcsin R_const < Real.pi / 2 := by
  refine lt_of_le_of_ne (Real.arcsin_le_pi_div_two _) ?_
  intro h
  have he := sin_critical
  rw [h, Real.sin_pi_div_two] at he
  exact radius_lt_one.ne he.symm

private noncomputable def ray (v : Euc 3) : Euc 3 :=
  ‖v‖⁻¹ • v

private lemma ray_norm {v : Euc 3} (hv : v ≠ 0) : ‖ray v‖ = 1 := by
  rw [ray, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)

private noncomputable def axis : Euc 3 :=
  WithLp.toLp 2 ![0, 0, 1]

private noncomputable def firstEq : Euc 3 :=
  WithLp.toLp 2 ![1, 0, 0]

private noncomputable def secondEq : Euc 3 :=
  WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2, 0]

private noncomputable def equator (k : Fin 6) : Euc 3 :=
  ![firstEq, secondEq, secondEq - firstEq, -firstEq, -secondEq,
    firstEq - secondEq] k

private lemma axis_norm : ‖axis‖ = 1 := by
  have h : inner ℝ axis axis = 1 := by
    simp only [PiLp.inner_apply, Real.inner_apply]
    simp [axis, Fin.sum_univ_succ]
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg axis]

private lemma eq_next (k : Fin 6) :
    equator (k + 1 + 1) = equator (k + 1) - equator k := by
  fin_cases k
  · change secondEq - firstEq = secondEq - firstEq
    rfl
  · change -firstEq = secondEq - firstEq - secondEq
    abel
  · change -secondEq = -firstEq - (secondEq - firstEq)
    abel
  · change firstEq - secondEq = -secondEq - -firstEq
    abel
  · change firstEq = firstEq - secondEq - -secondEq
    abel
  · change secondEq = firstEq - (firstEq - secondEq)
    abel

private lemma eq_prev (k : Fin 6) :
    equator (k - 1) = equator k - equator (k + 1) := by
  have h := eq_next (k - 1)
  rw [sub_add_cancel] at h
  rw [h]
  abel

private lemma cycle_six (P : Fin 6 → Prop) (h₀ : P 0)
    (hs : ∀ k, P k → P (k + 1)) : ∀ k, P k := by
  have h₁ : P 1 := hs 0 h₀
  have h₂ : P 2 := hs 1 h₁
  have h₃ : P 3 := hs 2 h₂
  have h₄ : P 4 := hs 3 h₃
  have h₅ : P 5 := hs 4 h₄
  intro k
  fin_cases k
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅

private lemma eq_frame (k : Fin 6) :
    inner ℝ (equator k) (equator k) = 1 ∧
    inner ℝ (equator (k + 1)) (equator (k + 1)) = 1 ∧
    inner ℝ (equator k) (equator (k + 1)) = 1 / 2 ∧
    inner ℝ axis (equator k) = 0 ∧
    inner ℝ axis (equator (k + 1)) = 0 := by
  refine cycle_six (fun j =>
    inner ℝ (equator j) (equator j) = 1 ∧
    inner ℝ (equator (j + 1)) (equator (j + 1)) = 1 ∧
    inner ℝ (equator j) (equator (j + 1)) = 1 / 2 ∧
    inner ℝ axis (equator j) = 0 ∧
    inner ℝ axis (equator (j + 1)) = 0) ?_ ?_ k
  · change inner ℝ firstEq firstEq = 1 ∧
      inner ℝ secondEq secondEq = 1 ∧
      inner ℝ firstEq secondEq = 1 / 2 ∧
      inner ℝ axis firstEq = 0 ∧ inner ℝ axis secondEq = 0
    have h₃ : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    simp only [PiLp.inner_apply, Real.inner_apply]
    norm_num [firstEq, secondEq, axis, Fin.sum_univ_succ]
    <;> nlinarith
  · intro j hj
    obtain ⟨ha, hb, hab, hna, hnb⟩ := hj
    have hba : inner ℝ (equator (j + 1)) (equator j) = 1 / 2 := by
      rw [real_inner_comm]
      exact hab
    rw [eq_next]
    simp only [inner_sub_left, inner_sub_right, ha, hb, hab, hba, hna, hnb]
    norm_num

private lemma equator_norm (k : Fin 6) : ‖equator k‖ = 1 := by
  have h := (eq_frame k).1
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (equator k)]

private lemma frame_identity (y : Euc 3) (k : Fin 6) :
    4 * ((inner ℝ y (equator k)) ^ 2 -
      inner ℝ y (equator k) * inner ℝ y (equator (k + 1)) +
      (inner ℝ y (equator (k + 1))) ^ 2) +
      3 * (inner ℝ y axis) ^ 2 = 3 * ‖y‖ ^ 2 := by
  refine cycle_six (fun j =>
    4 * ((inner ℝ y (equator j)) ^ 2 -
      inner ℝ y (equator j) * inner ℝ y (equator (j + 1)) +
      (inner ℝ y (equator (j + 1))) ^ 2) +
      3 * (inner ℝ y axis) ^ 2 = 3 * ‖y‖ ^ 2) ?_ ?_ k
  · change 4 * ((inner ℝ y firstEq) ^ 2 -
        inner ℝ y firstEq * inner ℝ y secondEq +
        (inner ℝ y secondEq) ^ 2) +
        3 * (inner ℝ y axis) ^ 2 = 3 * ‖y‖ ^ 2
    rw [← real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply, Real.inner_apply]
    simp [firstEq, secondEq, axis, Fin.sum_univ_succ]
    have h₃ : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination (y 1) ^ 2 * h₃
  · intro j hj
    rw [eq_next, inner_sub_right]
    linear_combination hj

private noncomputable def signedAxis (s : Bool) : Euc 3 :=
  if s then axis else -axis

private lemma signedAxis_norm (s : Bool) : ‖signedAxis s‖ = 1 := by
  cases s <;> simp [signedAxis, axis_norm]

private lemma sector (v : Euc 3) (hv : ‖v‖ ^ 2 = 7 / 3) :
    ∃ (k : Fin 6) (s : Bool),
      let x := inner ℝ v (equator k)
      let y := inner ℝ v (equator (k + 1))
      let z := inner ℝ v (signedAxis s)
      0 ≤ 2 * x - y ∧ 0 ≤ 2 * y - x ∧ 0 ≤ z ∧
        4 * (x ^ 2 - x * y + y ^ 2) + 3 * z ^ 2 = 7 := by
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 6))
    (fun j => inner ℝ v (equator j) + inner ℝ v (equator (j + 1)))
    Finset.univ_nonempty
  have hl := hk (k - 1) (Finset.mem_univ _)
  have hr := hk (k + 1) (Finset.mem_univ _)
  rw [eq_prev, sub_add_cancel, inner_sub_right] at hl
  rw [eq_next, inner_sub_right] at hr
  have he := frame_identity v k
  rw [hv] at he
  by_cases hz : 0 ≤ inner ℝ v axis
  · refine ⟨k, true, ?_⟩
    simp only [signedAxis, if_true]
    exact ⟨by linarith, by linarith, hz, by linarith⟩
  · refine ⟨k, false, ?_⟩
    simp only [signedAxis, Bool.false_eq_true, if_false, inner_neg_right, neg_sq]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private noncomputable def stepSize : ℝ := 1 / 1000000000000

private noncomputable def allowance : ℝ := 1 / 1000000000000000000

private lemma perturbed_ray {v w : Euc 3} (hv : ‖v‖ = 1)
    (hw : ‖w‖ ≤ 150) (ho : inner ℝ v w = 0) :
    ‖ray (v + stepSize • w)‖ = 1 ∧
    ∀ y : Euc 3, inner ℝ y (ray (v + stepSize • w)) ≤ 1 →
      inner ℝ y v + stepSize * inner ℝ y w ≤ 1 + allowance := by
  have hwo : inner ℝ w v = 0 := by
    rw [real_inner_comm]
    exact ho
  have hsq : ‖v + stepSize • w‖ ^ 2 = 1 + stepSize ^ 2 * ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]
    simp only [ho, hwo, real_inner_self_eq_norm_sq, hv]
    ring
  have hn : v + stepSize • w ≠ 0 := by
    intro h
    rw [h, norm_zero] at hsq
    nlinarith [mul_nonneg (sq_nonneg stepSize) (sq_nonneg ‖w‖)]
  have hnorm : ‖v + stepSize • w‖ ≤ 1 + allowance := by
    have hw2 : ‖w‖ ^ 2 ≤ 150 ^ 2 := by
      nlinarith [norm_nonneg w]
    unfold stepSize at hsq ⊢
    unfold allowance
    nlinarith only [hsq, hw2,
      sq_nonneg (‖v + (1 / 1000000000000 : ℝ) • w‖ - 1)]
  refine ⟨ray_norm hn, ?_⟩
  intro y hy
  have hp := norm_pos_iff.mpr hn
  rw [ray, real_inner_smul_right, inv_mul_eq_div, div_le_iff₀ hp,
    one_mul, inner_add_right, real_inner_smul_right] at hy
  exact hy.trans hnorm

private lemma product_box {a b A B : ℝ}
    (ha : -A ≤ a ∧ a ≤ A) (hb : -B ≤ b ∧ b ≤ B) :
    -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
  have h := mul_le_mul (abs_le.mpr ha) (abs_le.mpr hb)
    (abs_nonneg b) (le_trans (abs_nonneg a) (abs_le.mpr ha))
  rw [← abs_mul] at h
  exact abs_le.mp h

set_option maxHeartbeats 1000000 in
private lemma sector_arithmetic (x y z a b c d : ℝ)
    (hx : 0 ≤ 2 * x - y) (hy : 0 ≤ 2 * y - x) (hz : 0 ≤ z)
    (he : 4 * (x ^ 2 - x * y + y ^ 2) + 3 * z ^ 2 = 7)
    (ha : -40 ≤ a ∧ a ≤ 40) (hb : -40 ≤ b ∧ b ≤ 40)
    (hc : -70 ≤ c ∧ c ≤ 70) (hd : -70 ≤ d ∧ d ≤ 70)
    (hgain : 2 ≤ 2 * a + 2 * b + c + d)
    (h₁ : x + stepSize * (a * (2 * y - x)) ≤ 1 + allowance)
    (h₂ : y + stepSize * (b * (2 * x - y)) ≤ 1 + allowance)
    (h₃ : z + stepSize * ((c * x + d * y) / 3) ≤ 1 + allowance) :
    False := by
  unfold stepSize allowance at h₁ h₂ h₃
  have hx0 : 0 ≤ x := by linarith only [hx, hy]
  have hy0 : 0 ≤ y := by linarith only [hx, hy]
  have hx2 : x ≤ 2 := by
    linarith only [he, sq_nonneg (2 * y - x), sq_nonneg z,
      sq_nonneg (x - 1)]
  have hy2 : y ≤ 2 := by
    linarith only [he, sq_nonneg (2 * x - y), sq_nonneg z,
      sq_nonneg (y - 1)]
  have ha₀ := product_box ha
    (show -(4 : ℝ) ≤ 2 * y - x ∧ 2 * y - x ≤ 4 from
      ⟨by linarith only [hy], by linarith only [hy2, hx0]⟩)
  have hb₀ := product_box hb
    (show -(4 : ℝ) ≤ 2 * x - y ∧ 2 * x - y ≤ 4 from
      ⟨by linarith only [hx], by linarith only [hx2, hy0]⟩)
  have hc₀ := product_box hc
    (show -(2 : ℝ) ≤ x ∧ x ≤ 2 from ⟨by linarith only [hx0], hx2⟩)
  have hd₀ := product_box hd
    (show -(2 : ℝ) ≤ y ∧ y ≤ 2 from ⟨by linarith only [hy0], hy2⟩)
  have xu : x ≤ 1 + 1 / 1000000000 := by linarith only [h₁, ha₀.1]
  have yu : y ≤ 1 + 1 / 1000000000 := by linarith only [h₂, hb₀.1]
  have zu : z ≤ 1 + 1 / 1000000000 := by linarith only [h₃, hc₀.1, hd₀.1]
  have tx := mul_nonneg (sub_nonneg.mpr xu) hx
  have ty := mul_nonneg (sub_nonneg.mpr yu) hy
  have tz := mul_nonneg (sub_nonneg.mpr zu) hz
  have xl : 1 - 1 / 100000000 ≤ x := by
    linarith only [he, tx, ty, tz, yu, zu]
  have yl : 1 - 1 / 100000000 ≤ y := by
    linarith only [he, tx, ty, tz, xu, zu]
  have zl : 1 - 1 / 100000000 ≤ z := by
    linarith only [he, tx, ty, tz, xu, yu]
  have dx : -(1 / 100000000 : ℝ) ≤ x - 1 ∧ x - 1 ≤ 1 / 100000000 :=
    ⟨by linarith only [xl], by linarith only [xu]⟩
  have dy : -(1 / 100000000 : ℝ) ≤ y - 1 ∧ y - 1 ≤ 1 / 100000000 :=
    ⟨by linarith only [yl], by linarith only [yu]⟩
  have dz : -(1 / 100000000 : ℝ) ≤ z - 1 ∧ z - 1 ≤ 1 / 100000000 :=
    ⟨by linarith only [zl], by linarith only [zu]⟩
  have ex := (product_box dx dx).2
  have ey := (product_box dy dy).2
  have ez := (product_box dz dz).2
  have exy := (product_box dx dy).1
  have hlow : 7 - 1 / 100000000000000 ≤ 2 * x + 2 * y + 3 * z := by
    linarith only [he, ex, ey, ez, exy]
  have ea := (product_box ha
    (show -(3 / 100000000 : ℝ) ≤ 2 * y - x - 1 ∧
      2 * y - x - 1 ≤ 3 / 100000000 from
      ⟨by linarith only [dy.1, dx.2], by linarith only [dy.2, dx.1]⟩)).1
  have eb := (product_box hb
    (show -(3 / 100000000 : ℝ) ≤ 2 * x - y - 1 ∧
      2 * x - y - 1 ≤ 3 / 100000000 from
      ⟨by linarith only [dx.1, dy.2], by linarith only [dx.2, dy.1]⟩)).1
  have ec := (product_box hc dx).1
  have ed := (product_box hd dy).1
  linarith only [hlow, hgain, h₁, h₂, h₃, ea, eb, ec, ed]

private def row (k : Fin 6) (i : Fin 8) : Fin 8 :=
  if h : i.val < 6 then
    (k - (⟨i.val, h⟩ : Fin 6)).castLE (by decide)
  else i

private def driftA (r : Fin 8) : ℤ :=
  ![0, 10, 40, 0, -40, -10, 0, 1] r

private def driftB (r : Fin 8) : ℤ :=
  ![-10, -40, 0, 40, 10, 0, 0, -1] r

private def poleC (r : Fin 8) : ℤ :=
  ![70, 70, 0, -70, -70, 0, 0, 0] r

private def poleD (r : Fin 8) : ℤ :=
  ![0, -70, -70, 0, 70, 70, 0, 0] r

private abbrev poleAllowed (short : Bool) (i : Fin 8) (s : Bool) : Prop :=
  i.val < 6 ∨ (i = 6 ∧ short = false ∧ s = true) ∨ (i = 7 ∧ s = false)

private abbrev enabled (short : Bool) (i : Fin 8) : Prop :=
  short = false ∨ i ≠ 7

private def pick (b : Bool) (i j : Fin 8) : Fin 8 :=
  if b then i else j

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private lemma row_facts :
    (∀ k : Fin 6, ∀ i j : Fin 8, i ≠ j → row k i ≠ row k j) ∧
    (∀ k : Fin 6, ∀ i : Fin 8, row k i ≠ 0 ↔ i.val ≠ k.val) ∧
    (∀ k : Fin 6, ∀ i : Fin 8, row k i ≠ 5 ↔ i.val ≠ (k + 1).val) ∧
    (∀ k : Fin 6, ∀ i : Fin 8, driftB (row k i) = -driftA (row (k + 1) i)) ∧
    (∀ k : Fin 6, ∀ i : Fin 8, ∀ t s : Bool,
      poleAllowed t (row k i) s ↔ poleAllowed t i s) ∧
    (∀ k : Fin 6, ∀ i : Fin 8, ∀ t : Bool,
      enabled t (row k i) ↔ enabled t i) := by
  decide +kernel

private lemma coefficient_bounds (r : Fin 8) :
    (-40 : ℝ) ≤ (driftA r : ℝ) ∧ (driftA r : ℝ) ≤ 40 ∧
    (-40 : ℝ) ≤ (driftB r : ℝ) ∧ (driftB r : ℝ) ≤ 40 ∧
    (-70 : ℝ) ≤ (poleC r : ℝ) ∧ (poleC r : ℝ) ≤ 70 ∧
    (-70 : ℝ) ≤ (poleD r : ℝ) ∧ (poleD r : ℝ) ≤ 70 := by
  fin_cases r <;> norm_num [driftA, driftB, poleC, poleD]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private lemma choice_table :
    ∀ t s : Bool, ∀ i j : Fin 8, enabled t i → enabled t j → i ≠ j →
      ∃ a b c : Bool,
        pick a i j ≠ 0 ∧ pick b i j ≠ 5 ∧
        poleAllowed t (pick c i j) s ∧
        2 ≤ 2 * driftA (pick a i j) + 2 * driftB (pick b i j) +
          poleC (pick c i j) + poleD (pick c i j) := by
  decide +kernel

private lemma choices (t s : Bool) (k : Fin 6) (i j : Fin 8)
    (hi : enabled t i) (hj : enabled t j) (hij : i ≠ j) :
    ∃ a b c : Fin 8,
      (a = i ∨ a = j) ∧ (b = i ∨ b = j) ∧ (c = i ∨ c = j) ∧
      a.val ≠ k.val ∧ b.val ≠ (k + 1).val ∧ poleAllowed t c s ∧
      (2 : ℝ) ≤ 2 * (driftA (row k a) : ℝ) +
        2 * (driftB (row k b) : ℝ) + (poleC (row k c) : ℝ) +
        (poleD (row k c) : ℝ) := by
  obtain ⟨hinj, hfirst, hsecond, _, hpole, hen⟩ := row_facts
  obtain ⟨a, b, c, ha, hb, hc, hg⟩ := choice_table t s (row k i) (row k j)
    ((hen k i t).mpr hi) ((hen k j t).mpr hj) (hinj k i j hij)
  have hpick (e : Bool) : pick e (row k i) (row k j) = row k (pick e i j) := by
    cases e <;> rfl
  have hmem (e : Bool) : pick e i j = i ∨ pick e i j = j := by
    cases e <;> simp [pick]
  rw [hpick] at ha hb hc
  rw [hpick, hpick, hpick] at hg
  refine ⟨pick a i j, pick b i j, pick c i j, hmem a, hmem b, hmem c,
    (hfirst k _).mp ha, (hsecond k _).mp hb, (hpole k _ t s).mp hc, ?_⟩
  exact_mod_cast hg

private noncomputable def eqVelocity (i : Fin 8) (k : Fin 6) : Euc 3 :=
  (driftA (row k i) : ℝ) • ((2 : ℝ) • equator (k + 1) - equator k)

private noncomputable def poleVelocity (i : Fin 8) : Euc 3 :=
  if h : i.val < 6 then (70 / 3 : ℝ) • equator ⟨i.val, h⟩ else 0

private noncomputable def eqRay (i : Fin 8) (k : Fin 6) : Euc 3 :=
  ray (equator k + stepSize • eqVelocity i k)

private noncomputable def poleRay (i : Fin 8) (s : Bool) : Euc 3 :=
  ray (signedAxis s + stepSize • poleVelocity i)

private lemma eqRay_spec (i : Fin 8) (k : Fin 6) :
    ‖eqRay i k‖ = 1 ∧
    ∀ v : Euc 3, inner ℝ v (eqRay i k) ≤ 1 →
      inner ℝ v (equator k) + stepSize * inner ℝ v (eqVelocity i k) ≤
        1 + allowance := by
  apply perturbed_ray (equator_norm k)
  · have h := coefficient_bounds (row k i)
    have hab : |(driftA (row k i) : ℝ)| ≤ 40 := abs_le.mpr ⟨h.1, h.2.1⟩
    have ht : ‖(2 : ℝ) • equator (k + 1) - equator k‖ ≤ 3 := by
      apply le_trans (norm_sub_le _ _)
      rw [norm_smul, equator_norm, equator_norm, Real.norm_eq_abs]
      norm_num
    rw [eqVelocity, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hab ht (norm_nonneg _) (by norm_num)).trans (by norm_num)
  · obtain ⟨ha, _, hab, _, _⟩ := eq_frame k
    rw [eqVelocity, real_inner_smul_right, inner_sub_right,
      real_inner_smul_right, ha, hab]
    ring

private lemma poleRay_spec (i : Fin 8) (s : Bool) :
    ‖poleRay i s‖ = 1 ∧
    ∀ v : Euc 3, inner ℝ v (poleRay i s) ≤ 1 →
      inner ℝ v (signedAxis s) + stepSize * inner ℝ v (poleVelocity i) ≤
        1 + allowance := by
  apply perturbed_ray (signedAxis_norm s)
  · unfold poleVelocity
    split
    · rw [norm_smul, equator_norm, Real.norm_eq_abs]
      norm_num
    · norm_num
  · unfold poleVelocity
    split
    next h =>
      have he := (eq_frame ⟨i.val, h⟩).2.2.2.1
      cases s <;> simp [signedAxis, real_inner_smul_right, inner_neg_left, he]
    · simp

private lemma eqVelocity_first (v : Euc 3) (i : Fin 8) (k : Fin 6) :
    inner ℝ v (eqVelocity i k) =
      (driftA (row k i) : ℝ) *
        (2 * inner ℝ v (equator (k + 1)) - inner ℝ v (equator k)) := by
  rw [eqVelocity, real_inner_smul_right, inner_sub_right, real_inner_smul_right]

private lemma eqVelocity_second (v : Euc 3) (i : Fin 8) (k : Fin 6) :
    inner ℝ v (eqVelocity i (k + 1)) =
      (driftB (row k i) : ℝ) *
        (2 * inner ℝ v (equator k) - inner ℝ v (equator (k + 1))) := by
  rw [eqVelocity_first, eq_next, inner_sub_right, row_facts.2.2.2.1 k i]
  push_cast
  ring

private lemma backward_frame (k r : Fin 6) :
    equator (k - r) =
      ![equator k, equator k - equator (k + 1), -equator (k + 1),
        -equator k, equator (k + 1) - equator k, equator (k + 1)] r := by
  have h₁ := eq_prev k
  have hstep (j : Fin 6) :
      equator (k - (j + 1 + 1)) =
        equator (k - (j + 1)) - equator (k - j) := by
    have h := eq_prev (k - (j + 1))
    rw [show k - (j + 1) + 1 = k - j by abel] at h
    rw [show k - (j + 1 + 1) = k - (j + 1) - 1 by abel]
    exact h
  have h₂ : equator (k - 2) = -equator (k + 1) := by
    have h : equator (k - 2) = equator (k - 1) - equator (k - 0) :=
      hstep 0
    rw [h, h₁, sub_zero]
    abel
  have h₃ : equator (k - 3) = -equator k := by
    have h : equator (k - 3) = equator (k - 2) - equator (k - 1) :=
      hstep 1
    rw [h, h₂, h₁]
    abel
  have h₄ : equator (k - 4) = equator (k + 1) - equator k := by
    have h : equator (k - 4) = equator (k - 3) - equator (k - 2) :=
      hstep 2
    rw [h, h₃, h₂]
    abel
  have h₅ : equator (k - 5) = equator (k + 1) := by
    have h : equator (k - 5) = equator (k - 4) - equator (k - 3) :=
      hstep 3
    rw [h, h₄, h₃]
    abel
  fin_cases r
  · exact congrArg equator (sub_zero k)
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅

private lemma pole_coordinates (v : Euc 3) (k r : Fin 6) :
    (70 / 3 : ℝ) * inner ℝ v (equator (k - r)) =
      ((poleC (r.castLE (show 6 ≤ 8 by decide)) : ℝ) * inner ℝ v (equator k) +
       (poleD (r.castLE (show 6 ≤ 8 by decide)) : ℝ) * inner ℝ v (equator (k + 1))) / 3 := by
  rw [backward_frame]
  fin_cases r <;>
    norm_num [poleC, poleD, Fin.castLE, inner_sub_right, inner_neg_right] <;> ring

private lemma poleVelocity_inner (v : Euc 3) (i : Fin 8) (k : Fin 6) :
    inner ℝ v (poleVelocity i) =
      ((poleC (row k i) : ℝ) * inner ℝ v (equator k) +
       (poleD (row k i) : ℝ) * inner ℝ v (equator (k + 1))) / 3 := by
  by_cases hi : i.val < 6
  · let j : Fin 6 := ⟨i.val, hi⟩
    have h := pole_coordinates v k (k - j)
    rw [show k - (k - j) = j by abel] at h
    rw [poleVelocity, dif_pos hi, real_inner_smul_right, row, dif_pos hi]
    exact h
  · have h : i = 6 ∨ i = 7 := by omega
    rcases h with rfl | rfl <;>
      norm_num [poleVelocity, row, poleC, poleD]

private noncomputable def rawList (short : Bool) (i : Fin 8) : Finset (Euc 3) :=
  ((Finset.univ.filter fun k : Fin 6 => i.val ≠ k.val).image (eqRay i)) ∪
  ((Finset.univ.filter fun s : Bool => poleAllowed short i s).image (poleRay i))

private def listSize (short : Bool) (i : Fin 8) : ℕ :=
  if short = true ∧ i = 6 then 6 else 7

private lemma rawList_card (short : Bool) (i : Fin 8) :
    (rawList short i).card ≤ listSize short i := by
  have h :
      (Finset.univ.filter fun k : Fin 6 => i.val ≠ k.val).card +
      (Finset.univ.filter fun s : Bool => poleAllowed short i s).card ≤
      listSize short i := by
    revert i short
    decide +kernel
  unfold rawList
  exact (Finset.card_union_le _ _).trans
    ((Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans h)

private lemma rawList_unit (short : Bool) (i : Fin 8) :
    ∀ u ∈ rawList short i, ‖u‖ = 1 := by
  intro u hu
  rcases Finset.mem_union.mp hu with hu | hu
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu
    exact (eqRay_spec i k).1
  · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hu
    exact (poleRay_spec i s).1

private lemma eqRay_mem (short : Bool) (i : Fin 8) (k : Fin 6)
    (h : i.val ≠ k.val) : eqRay i k ∈ rawList short i := by
  apply Finset.mem_union_left
  exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

private lemma poleRay_mem (short : Bool) (i : Fin 8) (s : Bool)
    (h : poleAllowed short i s) : poleRay i s ∈ rawList short i := by
  apply Finset.mem_union_right
  exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

private lemma rawList_wins (short : Bool) (i j : Fin 8)
    (hi : enabled short i) (hj : enabled short j) (hij : i ≠ j)
    (v : Euc 3) (hv : ‖v‖ ^ 2 = 7 / 3) :
    ∃ d ∈ rawList short i ∪ rawList short j, 1 < inner ℝ v d := by
  by_contra! hbad
  obtain ⟨k, s, hx, hy, hz, he⟩ := sector v hv
  obtain ⟨a, b, c, ha, hb, hc, hak, hbk, hcs, hg⟩ := choices short s k i j hi hj hij
  have hsub (l : Fin 8) (hl : l = i ∨ l = j) :
      rawList short l ⊆ rawList short i ∪ rawList short j := by
    rcases hl with rfl | rfl
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
  have h₁ := (eqRay_spec a k).2 v
    (hbad _ (hsub a ha (eqRay_mem short a k hak)))
  have h₂ := (eqRay_spec b (k + 1)).2 v
    (hbad _ (hsub b hb (eqRay_mem short b (k + 1) hbk)))
  have h₃ := (poleRay_spec c s).2 v
    (hbad _ (hsub c hc (poleRay_mem short c s hcs)))
  rw [eqVelocity_first] at h₁
  rw [eqVelocity_second] at h₂
  rw [poleVelocity_inner v c k] at h₃
  obtain ⟨ha₁, ha₂, _, _, _, _, _, _⟩ := coefficient_bounds (row k a)
  obtain ⟨_, _, hb₁, hb₂, _, _, _, _⟩ := coefficient_bounds (row k b)
  obtain ⟨_, _, _, _, hc₁, hc₂, hd₁, hd₂⟩ := coefficient_bounds (row k c)
  exact sector_arithmetic _ _ _ _ _ _ _ hx hy hz he
    ⟨ha₁, ha₂⟩ ⟨hb₁, hb₂⟩ ⟨hc₁, hc₂⟩ ⟨hd₁, hd₂⟩ hg h₁ h₂ h₃

private lemma strict_radius_of_wins (L : Finset (Euc 3))
    (h : ∀ v : Euc 3, ‖v‖ ^ 2 = 7 / 3 → ∃ d ∈ L, 1 < inner ℝ v d) :
    R_const < centeredInradius L := by
  have hwin (y : Euc 3) (hy : ‖y‖ = 1) : ∃ d ∈ L, R_const < inner ℝ y d := by
    have hr := radius_pos
    have hv : ‖R_const⁻¹ • y‖ ^ 2 = 7 / 3 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), hy,
        mul_one, inv_pow, radius_sq]
      norm_num
    obtain ⟨d, hd, hgt⟩ := h _ hv
    rw [real_inner_smul_left, inv_mul_eq_div, lt_div_iff₀ hr, one_mul] at hgt
    exact ⟨d, hd, hgt⟩
  have hne : (Metric.sphere (0 : Euc 3) 1).Nonempty :=
    ⟨axis, by simpa [Metric.mem_sphere] using axis_norm⟩
  obtain ⟨y, hy, hmin⟩ := (isCompact_sphere (0 : Euc 3) 1).exists_isMinOn hne
    (continuous_supportFunc L).continuousOn
  have hyn : ‖y‖ = 1 := by simpa [Metric.mem_sphere] using hy
  obtain ⟨d, hd, hgt⟩ := hwin y hyn
  have hL : L.Nonempty := ⟨d, hd⟩
  have hsup : inner ℝ y d ≤ supportFunc L y := by
    rw [supportFunc, dif_pos hL]
    exact Finset.le_sup' (fun u => inner ℝ y u) hd
  have hrad : supportFunc L y ≤ centeredInradius L := by
    unfold centeredInradius
    refine le_csInf ⟨supportFunc L y, y, hyn, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hmin (by simpa [Metric.mem_sphere] using hx)
  exact hgt.trans_le (hsup.trans hrad)

private lemma fresh_unit (S : Finset (Euc 3)) :
    ∃ u : Euc 3, u ∉ S ∧ ‖u‖ = 1 := by
  let v : ℝ → Euc 3 := fun x => WithLp.toLp 2 ![1, x, 0]
  have hne (x : ℝ) : v x ≠ 0 := by
    intro h
    have h₀ := congrArg (fun w : Euc 3 => w 0) h
    change (1 : ℝ) = 0 at h₀
    exact one_ne_zero h₀
  let f : ℝ → Euc 3 := fun x => ray (v x)
  have hinj : Function.Injective f := by
    intro x y h
    have h₀ := congrArg (fun w : Euc 3 => w 0) h
    have h₁ := congrArg (fun w : Euc 3 => w 1) h
    change ‖v x‖⁻¹ * 1 = ‖v y‖⁻¹ * 1 at h₀
    change ‖v x‖⁻¹ * x = ‖v y‖⁻¹ * y at h₁
    simp only [mul_one] at h₀
    rw [← h₀] at h₁
    exact mul_left_cancel₀ (inv_ne_zero (norm_ne_zero_iff.mpr (hne x))) h₁
  by_contra! h
  have hsub : Set.range f ⊆ (S : Set (Euc 3)) := by
    rintro _ ⟨x, rfl⟩
    by_contra hx
    exact h (f x) hx (ray_norm (hne x))
  exact (Set.infinite_range_of_injective hinj) (S.finite_toSet.subset hsub)

private lemma fill_unit (S : Finset (Euc 3)) (hS : ∀ u ∈ S, ‖u‖ = 1)
    (m : ℕ) (hm : S.card ≤ m) :
    ∃ T : Finset (Euc 3), S ⊆ T ∧ T.card = m ∧ ∀ u ∈ T, ‖u‖ = 1 := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨S, Finset.Subset.refl _, rfl, hS⟩
  | succ m _ ih =>
    obtain ⟨T, hST, hT, hu⟩ := ih
    obtain ⟨u, hut, hun⟩ := fresh_unit T
    refine ⟨insert u T, hST.trans (Finset.subset_insert _ _), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hut, hT]
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hun
      · exact hu w hw

private lemma family (short : Bool) :
    ∃ L : Fin 8 → Finset (Euc 3),
      (∀ i, (L i).card = listSize short i ∧ ∀ u ∈ L i, ‖u‖ = 1) ∧
      ∀ i j, enabled short i → enabled short j → i ≠ j →
        R_const < centeredInradius (L i ∪ L j) := by
  choose L hsub hcard hunit using fun i =>
    fill_unit (rawList short i) (rawList_unit short i)
      (listSize short i) (rawList_card short i)
  refine ⟨L, fun i => ⟨hcard i, hunit i⟩, ?_⟩
  intro i j hi hj hij
  apply strict_radius_of_wins
  intro v hv
  obtain ⟨d, hd, hgt⟩ := rawList_wins short i j hi hj hij v hv
  exact ⟨d, Finset.union_subset_union (hsub i) (hsub j) hd, hgt⟩

private lemma eight_lists :
    ∃ L : Fin 8 → Finset (Euc 3),
      (∀ i, (L i).card = 7 ∧ ∀ u ∈ L i, ‖u‖ = 1) ∧
      ∀ i j : Fin 8, i ≠ j → R_const < centeredInradius (L i ∪ L j) := by
  obtain ⟨L, hL, hg⟩ := family false
  refine ⟨L, ?_, ?_⟩
  · intro i
    simpa [listSize] using hL i
  · intro i j hij
    exact hg i j (Or.inl rfl) (Or.inl rfl) hij

private lemma seven_lists :
    ∃ L : Fin 7 → Finset (Euc 3),
      (∀ i : Fin 7, (L i).card = (if i.val = 6 then 6 else 7) ∧
        ∀ u ∈ L i, ‖u‖ = 1) ∧
      ∀ i j : Fin 7, i ≠ j → R_const < centeredInradius (L i ∪ L j) := by
  obtain ⟨L, hL, hg⟩ := family true
  refine ⟨fun i => L i.castSucc, ?_, ?_⟩
  · intro i
    have he : i.castSucc = (6 : Fin 8) ↔ i.val = 6 := by
      constructor
      · intro h
        exact congrArg Fin.val h
      · intro h
        exact Fin.ext h
    simpa [listSize, he] using hL i.castSucc
  · intro i j hij
    apply hg i.castSucc j.castSucc
    · right
      intro h
      have he : i.val = 7 := congrArg (@Fin.val 8) h
      omega
    · right
      intro h
      have he : j.val = 7 := congrArg (@Fin.val 8) h
      omega
    · intro h
      have he : i.val = j.val := congrArg (@Fin.val 8) h
      exact hij (Fin.ext he)

private lemma eventually_pair_margin {q : ℕ} (L : Fin q → Finset (Euc 3))
    (h : ∀ i j : Fin q, i ≠ j → R_const < centeredInradius (L i ∪ L j)) :
    ∀ᶠ β in 𝓝 (Real.arcsin R_const),
      ∀ i j : Fin q, i ≠ j → Real.sin β < centeredInradius (L i ∪ L j) := by
  apply Filter.eventually_all.mpr
  intro i
  apply Filter.eventually_all.mpr
  intro j
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ hne => False.elim (hne hij)
  · have hlt : Real.sin (Real.arcsin R_const) < centeredInradius (L i ∪ L j) := by
      rw [sin_critical]
      exact h i j hij
    have hev : ∀ᶠ β in 𝓝 (Real.arcsin R_const),
        Real.sin β < centeredInradius (L i ∪ L j) :=
      Real.continuous_sin.continuousAt.eventually (gt_mem_nhds hlt)
    exact hev.mono fun _ hβ _ => hβ

private lemma common_angle (L₈ : Fin 8 → Finset (Euc 3))
    (L₇ : Fin 7 → Finset (Euc 3))
    (h₈ : ∀ i j, i ≠ j → R_const < centeredInradius (L₈ i ∪ L₈ j))
    (h₇ : ∀ i j, i ≠ j → R_const < centeredInradius (L₇ i ∪ L₇ j)) :
    ∃ β : ℝ, Real.arcsin R_const < β ∧ β < Real.pi / 2 ∧
      (∀ i j, i ≠ j → Real.sin β < centeredInradius (L₈ i ∪ L₈ j)) ∧
      (∀ i j, i ≠ j → Real.sin β < centeredInradius (L₇ i ∪ L₇ j)) := by
  have h : ∀ᶠ β in 𝓝[>] (Real.arcsin R_const),
      Real.arcsin R_const < β ∧ β < Real.pi / 2 ∧
      (∀ i j, i ≠ j → Real.sin β < centeredInradius (L₈ i ∪ L₈ j)) ∧
      (∀ i j, i ≠ j → Real.sin β < centeredInradius (L₇ i ∪ L₇ j)) := by
    have hlo : ∀ᶠ β in 𝓝[>] (Real.arcsin R_const), Real.arcsin R_const < β :=
      self_mem_nhdsWithin
    have hhi : ∀ᶠ β in 𝓝 (Real.arcsin R_const), β < Real.pi / 2 :=
      gt_mem_nhds critical_lt_half_pi
    exact hlo.and ((hhi.filter_mono nhdsWithin_le_nhds).and
      (((eventually_pair_margin L₈ h₈).filter_mono nhdsWithin_le_nhds).and
        ((eventually_pair_margin L₇ h₇).filter_mono nhdsWithin_le_nhds)))
  exact h.exists

private lemma large_color_class {V : Type*} (P : Set V) (hP : P.Finite)
    (c : V → Fin 7) :
    ∃ i : Fin 7, (P.ncard + 6) / 7 ≤ {p ∈ P | c p = i}.ncard := by
  let T := hP.toFinset
  let f : Fin 7 → ℕ := fun i => (T.filter fun p => c p = i).card
  have hsum : ∑ i : Fin 7, f i = T.card := by
    calc
      ∑ i : Fin 7, f i =
          ∑ i : Fin 7, ∑ p ∈ T, if c p = i then 1 else 0 := by
            apply Finset.sum_congr rfl
            intro i _
            simp [f, Finset.sum_boole]
      _ = ∑ p ∈ T, ∑ i : Fin 7, if c p = i then 1 else 0 := by
            rw [Finset.sum_comm]
      _ = T.card := by simp
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 7))
    f Finset.univ_nonempty
  have hle : T.card ≤ 7 * f i := by
    calc
      T.card = ∑ j : Fin 7, f j := hsum.symm
      _ ≤ ∑ _j : Fin 7, f i := Finset.sum_le_sum hi
      _ = 7 * f i := by simp
  have hcard : P.ncard = T.card := by
    simpa [T] using (Set.ncard_coe_finset hP.toFinset)
  have hset : {p ∈ P | c p = i} = (↑(T.filter fun p => c p = i) : Set V) := by
    ext p
    simp [T]
  refine ⟨i, ?_⟩
  rw [hset, Set.ncard_coe_finset, hcard]
  change (T.card + 6) / 7 ≤ f i
  omega

private lemma color_extension {V : Type*} {G : SimpleGraph V}
    {P : Set V} {q : ℕ} [NeZero q] (h : (G.induce P).Colorable q) :
    ∃ c : V → Fin q, ∀ p ∈ P, ∀ r ∈ P, G.Adj p r → c p ≠ c r := by
  obtain ⟨C⟩ := h
  let c : V → Fin q := fun p => if hp : p ∈ P then C ⟨p, hp⟩ else 0
  refine ⟨c, ?_⟩
  intro p hp r hr hadj
  have he : (G.induce P).Adj ⟨p, hp⟩ ⟨r, hr⟩ := hadj
  simpa [c, hp, hr] using C.valid he

private def sequenceCondition {n : ℕ} (π : Euc (n + 3) →ₗ[ℝ] Euc n)
    (K : Set (Euc (n + 3))) (β : ℝ) : Prop :=
  ∀ (z : ℕ → Euc (n + 3)) (z_lim : Euc (n + 3)),
    (∀ j, z j ∈ K.extremePoints ℝ ∧ π (z j) ∉ vertSet (π '' K)) →
    Tendsto z atTop (𝓝 z_lim) →
    let F := minExposedFace (π '' K) (π z_lim)
    ((∃ p ∈ vertSet (π '' K) ∩ F, 0 < fiberDim π K p) →
      limsup (fun j => capRadius π K (z j)) atTop < Real.arcsin R_const) ∧
    ((∃ p ∈ vertSet (π '' K) ∩ F, ∃ q ∈ vertSet (π '' K) ∩ F, p ≠ q) →
      (∀ p ∈ vertSet (π '' K) ∩ F, fiberDim π K p = 0) →
      limsup (fun j => capRadius π K (z j)) atTop ≤ β)

private lemma point_fiber_singleton {n : ℕ}
    (π : Euc (n + 3) →ₗ[ℝ] Euc n) {K : Set (Euc (n + 3))} {p : Euc n}
    (hp : p ∈ π '' K) (hd : fiberDim π K p = 0) :
    ∃ x : Euc (n + 3), fiber π K p = {x} := by
  obtain ⟨x, hx, hxp⟩ := hp
  have hxf : x ∈ fiber π K p := ⟨hx, hxp⟩
  have hzero : vectorSpan ℝ (fiber π K p) = ⊥ := by
    exact Submodule.finrank_eq_zero.mp hd
  refine ⟨x, Set.ext fun y => ?_⟩
  constructor
  · intro hy
    have hmem := vsub_mem_vectorSpan ℝ hy hxf
    rw [hzero] at hmem
    have hsub : y - x = 0 := hmem
    exact Set.mem_singleton_iff.mpr (sub_eq_zero.mp hsub)
  · intro hy
    rw [Set.mem_singleton_iff.mp hy]
    exact hxf

private lemma fixed_point_light {n : ℕ} (hn : 1 ≤ n)
    (π : Euc (n + 3) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
    {K : Set (Euc (n + 3))} (hK : IsConvexBody K)
    (hB_body : IsConvexBody (π '' K)) (hB_poly : IsPolytope (π '' K))
    {p : Euc n} (hp : p ∈ vertSet (π '' K)) (hd : fiberDim π K p = 0) :
    ∃ w : Euc (n + 3), ∀ z ∈ fiber π K p, Illuminates K w z := by
  obtain ⟨x, he⟩ := point_fiber_singleton π hp.1 hd
  obtain ⟨z₀, hz₀, y, hy, hlift, _⟩ :=
    exists_vertex_inward_lift hn π hπ hK hB_body hB_poly hp
  have hne : y - z₀ ≠ 0 := by
    intro heq
    exact hlift.1 (by rw [heq, map_zero])
  refine ⟨y - z₀, ?_⟩
  intro z hz
  rw [he, Set.mem_singleton_iff] at hz hz₀
  have hzz : z = z₀ := hz.trans hz₀.symm
  refine ⟨hne, 1, by norm_num, ?_⟩
  simpa [hzz] using hy

private lemma face_alternative {n : ℕ} (π : Euc (n + 3) →ₗ[ℝ] Euc n)
    {K : Set (Euc (n + 3))} (hB_body : IsConvexBody (π '' K))
    (hB_poly : IsPolytope (π '' K)) {x : Euc n}
    (hx : x ∈ π '' K) (hnv : x ∉ vertSet (π '' K)) :
    let F := minExposedFace (π '' K) x
    (∃ p ∈ vertSet (π '' K) ∩ F, 0 < fiberDim π K p) ∨
    ((∀ p ∈ vertSet (π '' K) ∩ F, fiberDim π K p = 0) ∧
      ∃ p q : vertSet (π '' K), (polytopeGraph (π '' K)).Adj p q ∧
        p.1 ∈ F ∧ q.1 ∈ F ∧ fiberDim π K p.1 = 0 ∧ fiberDim π K q.1 = 0) := by
  dsimp only
  by_cases h : ∃ p ∈ vertSet (π '' K) ∩ minExposedFace (π '' K) x,
      0 < fiberDim π K p
  · exact Or.inl h
  · right
    have hz : ∀ p ∈ vertSet (π '' K) ∩ minExposedFace (π '' K) x,
        fiberDim π K p = 0 := by
      intro p hp
      exact Nat.eq_zero_of_not_pos fun hc => h ⟨p, hp, hc⟩
    obtain ⟨p, q, hpq, hp, hq⟩ := exists_edge_in_minExposedFace hB_body hB_poly hx hnv
    exact ⟨hz, p, q, hpq, hp, hq, hz p ⟨p.property, hp⟩, hz q ⟨q.property, hq⟩⟩

private noncomputable def credit {V : Type*} (S : Set V) (p : V) : ℕ :=
  if p ∈ S then 1 else 0

private lemma credit_union {V E : Type*} [Fintype V] [DecidableEq E]
    (S : Set V) (U : V → Finset E)
    (h : ∀ p, (U p).card + credit S p ≤ 8) :
    (Finset.univ.biUnion U).card + S.ncard ≤ 8 * Fintype.card V := by
  have hs : ∑ p : V, credit S p = S.ncard := by
    unfold credit
    rw [Finset.sum_boole]
    have he : S = (↑(Finset.univ.filter fun p : V => p ∈ S) : Set V) := by
      ext p
      simp
    exact ((congrArg Set.ncard he).trans (Set.ncard_coe_finset _)).symm
  rw [← hs]
  calc
    _ ≤ (∑ p : V, (U p).card) + ∑ p : V, credit S p := by
      exact Nat.add_le_add_right (by apply Finset.card_biUnion_le) _
    _ = ∑ p : V, ((U p).card + credit S p) := by
      rw [Finset.sum_add_distrib]
    _ ≤ ∑ _p : V, 8 := Finset.sum_le_sum fun p _ => h p
    _ = 8 * Fintype.card V := by simp [Nat.mul_comm]

private lemma critical_pos : 0 < Real.arcsin R_const := by
  have hn : 0 ≤ Real.arcsin R_const := Real.arcsin_nonneg.mpr radius_pos.le
  refine lt_of_le_of_ne hn ?_
  intro he
  have h := sin_critical
  rw [← he, Real.sin_zero] at h
  exact radius_pos.ne h

private lemma cap_upper {n : ℕ} (π : Euc (n + 3) →ₗ[ℝ] Euc n)
    (ι : Euc 3 ≃ₗᵢ[ℝ] LinearMap.ker π)
    (K : Set (Euc (n + 3))) (z : Euc (n + 3)) :
    capRadius π K z ≤ Real.pi ∧
    ∀ a : ℝ, capRadius π K z < a → a < Real.pi / 2 →
      HasCapRadiusBound π K z a := by
  have hn : ‖ι axis‖ = 1 := by rw [ι.norm_map, axis_norm]
  have hpi : HasCapRadiusBound π K z Real.pi := by
    refine ⟨Real.pi_pos.le, ι axis, hn, ?_⟩
    intro u _
    exact Real.arccos_le_pi _
  unfold capRadius
  split
  next hne =>
    let S := {b : ℝ | 0 ≤ b ∧ b ≤ Real.pi ∧ HasCapRadiusBound π K z b}
    have hm : Real.pi ∈ S := ⟨Real.pi_pos.le, le_rfl, hpi⟩
    have hb : BddBelow S := ⟨0, fun _ h => h.1⟩
    refine ⟨csInf_le hb hm, ?_⟩
    intro a ha hap
    obtain ⟨b, hbS, hba⟩ := exists_lt_of_csInf_lt
      (show S.Nonempty from ⟨Real.pi, hm⟩) ha
    obtain ⟨hb0, _, _, c, hc, hcap⟩ := hbS
    refine ⟨by linarith, c, hc, ?_⟩
    intro u hu
    exact (hcap u hu).trans hba.le
  next he =>
    refine ⟨Real.pi_pos.le, fun a ha _ => ⟨by linarith, ι axis, hn, ?_⟩⟩
    intro u hu
    exact False.elim (he ⟨u, hu⟩)

private lemma cap_eventually {n : ℕ} (π : Euc (n + 3) →ₗ[ℝ] Euc n)
    (ι : Euc 3 ≃ₗᵢ[ℝ] LinearMap.ker π)
    (K : Set (Euc (n + 3))) (z : ℕ → Euc (n + 3))
    {a : ℝ} (ha : limsup (fun j => capRadius π K (z j)) atTop < a)
    (hap : a < Real.pi / 2) :
    ∀ᶠ j in atTop, HasCapRadiusBound π K (z j) a := by
  rw [Filter.limsup_eq] at ha
  have hne : {b : ℝ | ∀ᶠ j in atTop, capRadius π K (z j) ≤ b}.Nonempty :=
    ⟨Real.pi, Filter.Eventually.of_forall fun j => (cap_upper π ι K (z j)).1⟩
  obtain ⟨b, hb, hba⟩ := exists_lt_of_csInf_lt hne ha
  change ∀ᶠ j in atTop, capRadius π K (z j) ≤ b at hb
  filter_upwards [hb] with j hj
  exact (cap_upper π ι K (z j)).2 a (hj.trans_lt hba) hap

private lemma margin_cos_pos {a γ : ℝ} (ha : 0 ≤ a) (hap : a < Real.pi / 2)
    (hg : Real.sin a < γ) (hg1 : γ ≤ 1) :
    0 < Real.cos (Real.arccos γ + a) := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi ha
    (by linarith [Real.pi_pos] : a ≤ Real.pi)
  have hac : Real.arccos γ < Real.pi / 2 - a := by
    by_contra! h
    have hle := Real.cos_le_cos_of_nonneg_of_le_pi
      (by linarith : 0 ≤ Real.pi / 2 - a) (Real.arccos_le_pi γ) h
    rw [Real.cos_arccos (by linarith) hg1, Real.cos_pi_div_two_sub] at hle
    exact hg.not_ge hle
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> linarith [Real.arccos_nonneg γ, Real.pi_pos]

private def listReady (L : Finset (Euc 3)) (γ : ℝ) : Prop :=
  L.Nonempty ∧ (∀ d ∈ L, ‖d‖ = 1) ∧ γ ≤ centeredInradius L

private noncomputable def tilted {n : ℕ} {π : Euc (n + 3) →ₗ[ℝ] Euc n}
    (ι : Euc 3 ≃ₗᵢ[ℝ] LinearMap.ker π) (r : Euc (n + 3)) (ε : ℝ)
    (d : Euc 3) : Euc (n + 3) :=
  (ι d : Euc (n + 3)) + ε • r

private lemma eventual_pair_hit {n : ℕ}
    (π : Euc (n + 3) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
    (ι : Euc 3 ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + 3))} (hK : IsConvexBody K)
    {z : ℕ → Euc (n + 3)} {x : Euc (n + 3)}
    (hz : ∀ j, z j ∈ frontier K) (ht : Tendsto z atTop (𝓝 x))
    {ε : ℕ → ℝ} (he : ∀ j, 0 < ε j) (het : Tendsto ε atTop (𝓝 0))
    (v w : Euc (n + 3))
    (hv : Illuminates (π '' K) (π v) (π x))
    (hw : Illuminates (π '' K) (π w) (π x))
    (D : ℕ → Finset (Euc 3)) {b : ℝ} (hb : 0 < b) (hbp : b < Real.pi / 2)
    (hlim : limsup (fun j => capRadius π K (z j)) atTop < b)
    (hD : ∀ γ : ℝ, γ < Real.sin b → ∀ᶠ j in atTop, listReady (D j) γ) :
    ∀ᶠ j in atTop, ∃ d ∈ D j,
      Illuminates K (tilted ι v (ε j) d) (z j) ∧
      Illuminates K (tilted ι w (ε j) d) (z j) := by
  obtain ⟨a, ha, hab⟩ := exists_between (max_lt hb hlim)
  have ha' : 0 < a := (le_max_left _ _).trans_lt ha
  have hla : limsup (fun j => capRadius π K (z j)) atTop < a :=
    (le_max_right _ _).trans_lt ha
  have hap := hab.trans hbp
  have hsin : Real.sin a < Real.sin b :=
    Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], hap.le⟩
      ⟨by linarith [Real.pi_pos], hbp.le⟩ hab
  obtain ⟨γ, hg, hgb⟩ := exists_between hsin
  have hc := margin_cos_pos ha'.le hap hg (hgb.le.trans (Real.sin_le_one b))
  let good := fun j => HasCapRadiusBound π K (z j) a ∧ listReady (D j) γ
  have hgood : ∀ᶠ j in atTop, good j :=
    (cap_eventually π ι K z hla hap).and (hD γ hgb)
  have hchoice (j : ℕ) : ∃ d : Euc 3, ‖d‖ = 1 ∧
      (good j → d ∈ D j ∧ ∀ u ∈ restrictedNormals π K (z j),
        inner ℝ u (ι d) ≤ -Real.cos (Real.arccos γ + a)) := by
    by_cases hj : good j
    · obtain ⟨hcap, hne, hu, hr⟩ := hj
      obtain ⟨d, hd, hm⟩ := cap_margin_test π ι ha'.le hap hcap hne hu hg hr
      exact ⟨d, hu d hd, fun _ => ⟨hd, hm⟩⟩
    · exact ⟨axis, axis_norm, fun h => False.elim (hj h)⟩
  choose d hd hdm using hchoice
  have hnorm (j : ℕ) : ‖ι (d j)‖ = 1 := by rw [ι.norm_map, hd]
  have hmargin : ∀ᶠ j in atTop, ∀ u ∈ restrictedNormals π K (z j),
      inner ℝ u (ι (d j)) ≤ -Real.cos (Real.arccos γ + a) :=
    hgood.mono fun j hj => (hdm j hj).2
  have hv' := inward_tilt_limit_test π hπ hK hz ht hv
    (show π v = π v from rfl) hnorm hc hmargin he het
  have hw' := inward_tilt_limit_test π hπ hK hz ht hw
    (show π w = π w from rfl) hnorm hc hmargin he het
  filter_upwards [hgood, hv', hw'] with j hj hjv hjw
  exact ⟨d j, (hdm j hj).1, hjv, hjw⟩

private lemma angle_room {β r : ℝ} (hb : β < Real.pi / 2)
    (hr : Real.sin β < r) :
    ∃ b : ℝ, β < b ∧ b < Real.pi / 2 ∧ Real.sin b < r := by
  have h₁ : ∀ᶠ b in 𝓝[>] β, β < b := self_mem_nhdsWithin
  have h₂ : ∀ᶠ b in 𝓝 β, b < Real.pi / 2 := gt_mem_nhds hb
  have h₃ : ∀ᶠ b in 𝓝 β, Real.sin b < r :=
    Real.continuous_sin.continuousAt.eventually (gt_mem_nhds hr)
  exact (h₁.and ((h₂.and h₃).filter_mono nhdsWithin_le_nhds)).exists

private lemma small_tilt_fiber {n : ℕ}
    (π : Euc (n + 3) →ₗ[ℝ] Euc n)
    (ι : Euc 3 ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + 3))} (hK : IsConvexBody K)
    {p : Euc n} {z₀ y : Euc (n + 3)}
    (hz₀ : z₀ ∈ fiber π K p) (hy : y ∈ interior K)
    {D : Finset (Euc 3)}
    (hD : ∀ z ∈ fiber π K p, ∃ d ∈ D, RelIlluminates (fiber π K p) (ι d) z) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ),
      IlluminatesSet K (D.image (tilted ι (y - z₀) e)) (fiber π K p) := by
  have hcompact : IsCompact (fiber π K p) :=
    hK.isCompact.inter_right
      (isClosed_singleton.preimage π.continuous_of_finiteDimensional)
  have hlocal (z : fiber π K p) :
      ∃ (U : Set (Euc (n + 3))) (a : ℝ), IsOpen U ∧ z.1 ∈ U ∧ 0 < a ∧
        ∀ e : ℝ, 0 < e → e < a →
          IlluminatesSet K (D.image (tilted ι (y - z₀) e)) (fiber π K p ∩ U) := by
    obtain ⟨d, hd, hrel⟩ := hD z z.property
    obtain ⟨U, a, ho, hz, ha, hall⟩ :=
      inward_tilt_relative_fiber π hK hz₀ hy z.property (d := ι d) hrel
    refine ⟨U, a, ho, hz, ha, ?_⟩
    intro e he hea w hw
    exact ⟨_, Finset.mem_image.mpr ⟨d, hd, rfl⟩, hall e he hea w hw⟩
  choose U a ho hz ha hall using hlocal
  have hcover : fiber π K p ⊆ ⋃ z : fiber π K p, U z := by
    intro z h
    exact Set.mem_iUnion.mpr ⟨⟨z, h⟩, hz ⟨z, h⟩⟩
  obtain ⟨T, hT⟩ := hcompact.elim_finite_subcover U ho hcover
  have hsmall : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ z : ↥T, e < a z.1 := by
    apply Filter.eventually_all.mpr
    intro z
    exact (show ∀ᶠ e in 𝓝 (0 : ℝ), e < a z.1 from
      gt_mem_nhds (ha z.1)).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin
  filter_upwards [hsmall, hpos] with e he he0
  intro w hw
  obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (hT hw)
  obtain ⟨hzt, hwu⟩ := Set.mem_iUnion.mp hz
  exact hall z e he0 (he ⟨z, hzt⟩) w ⟨hw, hwu⟩

private lemma limit_hit {n : ℕ}
    (π : Euc (n + 3) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
    (ι : Euc 3 ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + 3))} (hK : IsConvexBody K)
    (hB : IsConvexBody (π '' K)) (hpoly : IsPolytope (π '' K))
    {β : ℝ} (hβ : Real.arcsin R_const < β) (hβπ : β < Real.pi / 2)
    (hseq : sequenceCondition π K β)
    (P A : Set (vertSet (π '' K)))
    (hP : ∀ p : vertSet (π '' K), p ∈ P ↔ fiberDim π K p.1 = 0)
    (hPA : ∀ p ∈ P, p ∉ A)
    (homit : ∀ p ∉ P, p ∉ A → ∀ q, p ≠ q → q ∈ A)
    (L : vertSet (π '' K) → Finset (Euc 3))
    (hunit : ∀ p ∈ P, ∀ d ∈ L p, ‖d‖ = 1)
    (hedge : ∀ p ∈ P, ∀ q ∈ P, (polytopeGraph (π '' K)).Adj p q →
      Real.sin β < centeredInradius (L p ∪ L q))
    (r : vertSet (π '' K) → Euc (n + 3))
    (hr : ∀ p, ∀ x ∈ π '' K, p.1 ∈ minExposedFace (π '' K) x →
      Illuminates (π '' K) (π (r p)) x)
    (W : vertSet (π '' K) → Finset (Euc (n + 3)))
    (D : vertSet (π '' K) → ℕ → Finset (Euc 3))
    (hfix : ∀ p ∉ A, IlluminatesSet K (W p) (fiber π K p.1))
    (hpt : ∀ p ∈ P, ∀ j, D p j = L p)
    (hact : ∀ p ∈ A, ∀ γ : ℝ, γ < R_const →
      ∀ᶠ j in atTop, listReady (D p j) γ)
    {z : ℕ → Euc (n + 3)} {x : Euc (n + 3)}
    (hz : ∀ j, z j ∈ K.extremePoints ℝ ∧ π (z j) ∉ vertSet (π '' K))
    (hx : x ∈ K) (ht : Tendsto z atTop (𝓝 x))
    {ε : ℕ → ℝ} (he : ∀ j, 0 < ε j) (het : Tendsto ε atTop (𝓝 0)) :
    ∀ᶠ j in atTop, ∃ p : vertSet (π '' K),
      (∃ w ∈ W p, Illuminates K w (z j)) ∨
      (∃ d ∈ D p j, Illuminates K (tilted ι (r p) (ε j) d) (z j)) := by
  have hfr (j : ℕ) : z j ∈ frontier K :=
    hK.extremePoints_subset_frontier (hz j).1
  have hbase : π x ∈ π '' K := ⟨x, hx, rfl⟩
  have hcond := hseq z x hz ht
  dsimp only at hcond
  have hsingle (p : vertSet (π '' K)) (hp : p ∈ A)
      (hf : p.1 ∈ minExposedFace (π '' K) (π x))
      (hd : 0 < fiberDim π K p.1) :
      ∀ᶠ j in atTop, ∃ d ∈ D p j,
        Illuminates K (tilted ι (r p) (ε j) d) (z j) := by
    have hl := hcond.1 ⟨p.1, ⟨p.property, hf⟩, hd⟩
    have hi := hr p _ hbase hf
    have hready : ∀ γ : ℝ, γ < Real.sin (Real.arcsin R_const) →
        ∀ᶠ j in atTop, listReady (D p j) γ := by
      rw [sin_critical]
      exact hact p hp
    have hh := eventual_pair_hit π hπ ι hK hfr ht he het (r p) (r p)
      hi hi (D p) critical_pos critical_lt_half_pi hl hready
    filter_upwards [hh] with j hj
    obtain ⟨d, hd', hv, _⟩ := hj
    exact ⟨d, hd', hv⟩
  have hdim (p : vertSet (π '' K)) (hp : p ∈ A) : 0 < fiberDim π K p.1 := by
    exact Nat.pos_of_ne_zero fun h => hPA p ((hP p).mpr h) hp
  by_cases hv : π x ∈ vertSet (π '' K)
  · let p : vertSet (π '' K) := ⟨π x, hv⟩
    by_cases hp : p ∈ A
    · have hf : p.1 ∈ minExposedFace (π '' K) (π x) :=
        Set.mem_sInter.mpr fun _ h => h.2
      exact (hsingle p hp hf (hdim p hp)).mono fun _ hj => ⟨p, Or.inr hj⟩
    · obtain ⟨w, hw, hi⟩ := hfix p hp x ⟨hx, rfl⟩
      have hh : ∀ᶠ j in atTop, Illuminates K w (z j) :=
        ht.eventually ((isOpen_illuminated_points K w).mem_nhds hi)
      exact hh.mono fun _ hj => ⟨p, Or.inl ⟨w, hw, hj⟩⟩
  rcases face_alternative π hB hpoly hbase hv with hpos | hall
  · obtain ⟨p, ⟨hp, hf⟩, hd⟩ := hpos
    let u : vertSet (π '' K) := ⟨p, hp⟩
    by_cases hu : u ∈ A
    · exact (hsingle u hu hf hd).mono fun _ hj => ⟨u, Or.inr hj⟩
    have hnp : u ∉ P := fun h => hd.ne' ((hP u).mp h)
    obtain ⟨v, w, hadj, hvf, hwf⟩ :=
      exists_edge_in_minExposedFace hB hpoly hbase hv
    by_cases huv : u = v
    · have huw : u ≠ w := by
        intro heq
        exact hadj.1 (congrArg Subtype.val (huv.symm.trans heq))
      have hw := homit u hnp hu w huw
      exact (hsingle w hw hwf (hdim w hw)).mono fun _ hj => ⟨w, Or.inr hj⟩
    · have hval := homit u hnp hu v huv
      exact (hsingle v hval hvf (hdim v hval)).mono fun _ hj => ⟨v, Or.inr hj⟩
  · obtain ⟨hz0, p, q, hadj, hpf, hqf, hpd, hqd⟩ := hall
    have hp := (hP p).mpr hpd
    have hq := (hP q).mpr hqd
    have hl := hcond.2
      ⟨p.1, ⟨p.property, hpf⟩, q.1, ⟨q.property, hqf⟩, hadj.1⟩ hz0
    have hrad := hedge p hp q hq hadj
    obtain ⟨b, hbb, hbp, hbr⟩ := angle_room hβπ hrad
    have hb := (critical_pos.trans hβ).trans hbb
    have hne : (L p ∪ L q).Nonempty := by
      by_contra hn
      have hle := centeredInradius_le_supportFunc (L := L p ∪ L q) axis_norm
      rw [supportFunc, dif_neg hn] at hle
      have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hb.le
        (by linarith [Real.pi_pos] : b ≤ Real.pi)
      linarith
    have hready : ∀ γ : ℝ, γ < Real.sin b →
        ∀ᶠ _j : ℕ in atTop, listReady (L p ∪ L q) γ := by
      intro γ hg
      apply Filter.Eventually.of_forall
      intro _
      refine ⟨hne, ?_, (hg.trans hbr).le⟩
      intro d hd
      rcases Finset.mem_union.mp hd with hd | hd
      · exact hunit p hp d hd
      · exact hunit q hq d hd
    have hh := eventual_pair_hit π hπ ι hK hfr ht he het (r p) (r q)
      (hr p _ hbase hpf) (hr q _ hbase hqf) (fun _ => L p ∪ L q)
      hb hbp (hl.trans_lt hbb) hready
    filter_upwards [hh] with j hj
    obtain ⟨d, hd, hdp, hdq⟩ := hj
    rcases Finset.mem_union.mp hd with hd | hd
    · exact ⟨p, Or.inr ⟨d, (hpt p hp j).symm ▸ hd, hdp⟩⟩
    · exact ⟨q, Or.inr ⟨d, (hpt q hq j).symm ▸ hd, hdq⟩⟩

private noncomputable def tolerance (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

private lemma tolerance_pos (j : ℕ) : 0 < tolerance j := by
  unfold tolerance
  positivity

private lemma tolerance_tendsto : Tendsto tolerance atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

set_option maxHeartbeats 1000000 in
private lemma run_tilts {n : ℕ} (hn : 1 ≤ n)
    (π : Euc (n + 3) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
    (ι : Euc 3 ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + 3))} (hK : IsConvexBody K)
    (hB : IsConvexBody (π '' K)) (hpoly : IsPolytope (π '' K))
    {β : ℝ} (hβ : Real.arcsin R_const < β) (hβπ : β < Real.pi / 2)
    (hseq : sequenceCondition π K β)
    (P A T : Set (vertSet (π '' K)))
    (hP : ∀ p : vertSet (π '' K), p ∈ P ↔ fiberDim π K p.1 = 0)
    (hPA : ∀ p ∈ P, p ∉ A)
    (homit : ∀ p ∉ P, p ∉ A → ∀ q, p ≠ q → q ∈ A)
    (L : vertSet (π '' K) → Finset (Euc 3))
    (hunit : ∀ p ∈ P, ∀ d ∈ L p, ‖d‖ = 1)
    (hedge : ∀ p ∈ P, ∀ q ∈ P, (polytopeGraph (π '' K)).Adj p q →
      Real.sin β < centeredInradius (L p ∪ L q))
    (hdata : ∀ p : vertSet (π '' K),
      ∃ (W : Finset (Euc (n + 3))) (D : ℕ → Finset (Euc 3)),
        (∀ j, W.card + (D j).card + credit T p ≤ 8) ∧
        (p ∉ A → IlluminatesSet K W (fiber π K p.1)) ∧
        (p ∈ P → ∀ j, D j = L p) ∧
        (p ∈ A → ∀ j, HasRelUnitIllum π ι K p.1 (D j) ∧
          R_const - tolerance j ≤ centeredInradius (D j))) :
    illuminationNumber K + T.ncard ≤ 8 * (vertSet (π '' K)).ncard := by
  have hV : (vertSet (π '' K)).Finite := hpoly.extremePoints_finite
  letI : Fintype (vertSet (π '' K)) := hV.fintype
  choose W D hsize hfix hpt hact using hdata
  choose z₀ hz₀ y hy _hbase hface using fun p : vertSet (π '' K) =>
    exists_vertex_inward_lift hn π hπ hK hB hpoly p.property
  let r := fun p : vertSet (π '' K) => y p - z₀ p
  let U := fun (j : ℕ) (e : ℝ) (p : vertSet (π '' K)) =>
    W p ∪ (D p j).image (tilted ι (r p) e)
  let B := fun (j : ℕ) (e : ℝ) => Finset.univ.biUnion (U j e)
  have hmem (j : ℕ) (e : ℝ) (p : vertSet (π '' K)) :
      U j e p ⊆ B j e := by
    intro w hw
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hw⟩
  have hcard (j : ℕ) (e : ℝ) :
      (B j e).card + T.ncard ≤ 8 * (vertSet (π '' K)).ncard := by
    have hc : (vertSet (π '' K)).ncard = Fintype.card (vertSet (π '' K)) := by
      rw [Set.ncard_eq_toFinset_card']
      simp
    rw [hc]
    apply credit_union T (U j e)
    intro p
    have hle : (U j e p).card ≤ (W p).card + (D p j).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    exact (Nat.add_le_add_right hle _).trans (hsize p j)
  have hsmall (j : ℕ) : ∀ᶠ e in 𝓝[>] (0 : ℝ),
      ∀ p : vertSet (π '' K), IlluminatesSet K (B j e) (fiber π K p.1) := by
    apply Filter.eventually_all.mpr
    intro p
    by_cases hp : p ∈ A
    · have hh := small_tilt_fiber π ι hK (hz₀ p) (hy p) (hact p hp j).1.2.2
      filter_upwards [hh] with e he
      intro x hx
      obtain ⟨w, hw, hi⟩ := he x hx
      exact ⟨w, hmem j e p (Finset.mem_union_right _ hw), hi⟩
    · apply Filter.Eventually.of_forall
      intro e x hx
      obtain ⟨w, hw, hi⟩ := hfix p hp x hx
      exact ⟨w, hmem j e p (Finset.mem_union_left _ hw), hi⟩
  by_contra! hbad
  have hmiss (j : ℕ) :
      ∃ e : ℝ, 0 < e ∧ e < tolerance j ∧
        ∃ x ∈ K.extremePoints ℝ, π x ∉ vertSet (π '' K) ∧
          ∀ w ∈ B j e, ¬ Illuminates K w x := by
    have hpos : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin
    have hlt : ∀ᶠ e in 𝓝 (0 : ℝ), e < tolerance j :=
      gt_mem_nhds (tolerance_pos j)
    obtain ⟨e, he, he', hall⟩ :=
      (hpos.and ((hlt.filter_mono nhdsWithin_le_nhds).and (hsmall j))).exists
    have hfail : ¬ IlluminatesSet K (B j e) (K.extremePoints ℝ) := by
      intro h
      have hi := illuminationNumber_le_of_illuminates_extremePoints hK h
      exact hbad.not_ge ((Nat.add_le_add_right hi _).trans (hcard j e))
    unfold IlluminatesSet at hfail
    push Not at hfail
    obtain ⟨x, hx, hm⟩ := hfail
    refine ⟨e, he, he', x, hx, ?_, hm⟩
    intro hp
    obtain ⟨w, hw, hi⟩ := hall ⟨π x, hp⟩ x ⟨hx.1, rfl⟩
    exact hm w hw hi
  choose ε he he' z hz hnv hmissed using hmiss
  have het : Tendsto ε atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tolerance_tendsto
      (fun j => (he j).le) (fun j => (he' j).le)
  obtain ⟨x, hx, φ, hφ, ht⟩ :=
    hK.isCompact.tendsto_subseq (show ∀ j, z j ∈ K from fun j => (hz j).1)
  have hready (p : vertSet (π '' K)) (hp : p ∈ A) (γ : ℝ) (hg : γ < R_const) :
      ∀ᶠ j in atTop, listReady (D p (φ j)) γ := by
    have htol : ∀ᶠ j in atTop, tolerance (φ j) < R_const - γ :=
      (tolerance_tendsto.comp hφ.tendsto_atTop).eventually
        (gt_mem_nhds (sub_pos.mpr hg))
    filter_upwards [htol] with j hj
    obtain ⟨⟨hc, hu, _⟩, hr⟩ := hact p hp (φ j)
    exact ⟨Finset.card_pos.mp (by omega), hu, by linarith⟩
  have hh := limit_hit π hπ ι hK hB hpoly hβ hβπ hseq P A hP hPA homit L
    hunit hedge r hface W (fun p j => D p (φ j)) hfix
    (fun p hp j => hpt p hp (φ j)) hready
    (z := z ∘ φ) (fun j => ⟨hz (φ j), hnv (φ j)⟩) hx ht
    (ε := ε ∘ φ) (fun j => he (φ j)) (het.comp hφ.tendsto_atTop)
  obtain ⟨j, p, hj⟩ := hh.exists
  rcases hj with ⟨w, hw, hi⟩ | ⟨d, hd, hi⟩
  · exact hmissed (φ j) w
      (hmem (φ j) (ε (φ j)) p (Finset.mem_union_left _ hw)) hi
  · exact hmissed (φ j) _
      (hmem (φ j) (ε (φ j)) p
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d, hd, rfl⟩))) hi

private lemma ambient_of_short_relative {n : ℕ}
    (π : Euc (n + 3) →ₗ[ℝ] Euc n)
    (ι : Euc 3 ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + 3))} (hK : IsConvexBody K)
    {p : Euc n} {z₀ : Euc (n + 3)} (hz₀ : z₀ ∈ fiber π K p)
    {D : Finset (Euc 3)} (hc : D.card ≤ 7)
    (hD : ∀ z ∈ fiber π K p, ∃ d ∈ D, RelIlluminates (fiber π K p) (ι d) z) :
    ∃ W : Finset (Euc (n + 3)), W.card ≤ 7 ∧ IlluminatesSet K W (fiber π K p) := by
  obtain ⟨y, hy⟩ := hK.interior_nonempty
  obtain ⟨e, he⟩ := (small_tilt_fiber π ι hK hz₀ hy hD).exists
  exact ⟨D.image (tilted ι (y - z₀) e), Finset.card_image_le.trans hc, he⟩

private lemma isometry_of_dimension
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} (hd : Module.finrank ℝ E = d) :
    Nonempty (Euc d ≃ₗᵢ[ℝ] E) := by
  subst d
  exact ⟨(stdOrthonormalBasis ℝ E).repr.symm⟩

private lemma kernel_coordinates {n : ℕ}
    (π : Euc (n + 3) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π) :
    Nonempty (Euc 3 ≃ₗᵢ[ℝ] LinearMap.ker π) := by
  apply isometry_of_dimension
  have h := π.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hπ, finrank_top,
    finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h
  omega

private lemma fiber_span_le {n : ℕ}
    (π : Euc (n + 3) →ₗ[ℝ] Euc n)
    (K : Set (Euc (n + 3))) (p : Euc n) :
    vectorSpan ℝ (fiber π K p) ≤ LinearMap.ker π := by
  unfold vectorSpan
  apply Submodule.span_le.mpr
  rintro _ ⟨x, hx, y, hy, rfl⟩
  have hx' : π x = p := hx.2
  have hy' : π y = p := hy.2
  change π (x - y) = 0
  rw [map_sub, hx', hy', sub_self]

private lemma chart_illumination {d m : ℕ}
    (g : Euc d →ₗ[ℝ] Euc m) (hg : ∀ x, ‖g x‖ = ‖x‖)
    (o : Euc m) (S : Set (Euc m)) (C : Set (Euc d))
    (hC : ∀ x, x ∈ C ↔ o + g x ∈ S)
    (hspan : ∀ w ∈ affineSpan ℝ S, ∃ x, o + g x = w)
    {v x : Euc d} (hi : Illuminates C v x) :
    RelIlluminates S (g v) (o + g x) := by
  obtain ⟨hv, t, ht, hxt⟩ := hi
  have hgn : g v ≠ 0 := by
    intro h
    have h' := hg v
    rw [h, norm_zero] at h'
    exact hv (norm_eq_zero.mp h'.symm)
  refine ⟨hgn, t, ht, ?_⟩
  rw [add_assoc, ← map_smul, ← map_add]
  let a := x + t • v
  have ha : o + g a ∈ S := (hC a).mp (interior_subset hxt)
  have haf : o + g a ∈ affineSpan ℝ S := subset_affineSpan ℝ S ha
  obtain ⟨ε, hε, hball⟩ :=
    Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxt)
  refine ⟨⟨o + g a, haf⟩, ?_, rfl⟩
  apply mem_interior_iff_mem_nhds.mpr
  apply Metric.mem_nhds_iff.mpr
  refine ⟨ε, hε, ?_⟩
  intro w hw
  obtain ⟨b, hb⟩ := hspan w.1 w.property
  have hd : dist (w : Euc m) (o + g a) < ε := hw
  rw [← hb, dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub, hg] at hd
  change w.1 ∈ S
  rw [← hb]
  apply (hC b).mp
  apply hball
  rw [Metric.mem_ball, dist_eq_norm]
  exact hd

private lemma full_chart_relative {n : ℕ}
    (π : Euc (n + 3) →ₗ[ℝ] Euc n)
    (κ : Euc 3 ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + 3))} {p : Euc n}
    {o : Euc (n + 3)} (ho : o ∈ fiber π K p)
    {D : Finset (Euc 3)}
    (hD : IlluminatesSet (κ ⁻¹' fiberInKer π K o) D (κ ⁻¹' fiberInKer π K o)) :
    ∀ z ∈ fiber π K p, ∃ d ∈ D, RelIlluminates (fiber π K p) (κ d) z := by
  let g : Euc 3 →ₗ[ℝ] Euc (n + 3) :=
    (LinearMap.ker π).subtype.comp κ.toLinearEquiv.toLinearMap
  have hg (x : Euc 3) : ‖g x‖ = ‖x‖ := κ.norm_map x
  have hC (x : Euc 3) : x ∈ κ ⁻¹' fiberInKer π K o ↔
      o + g x ∈ fiber π K p := by
    constructor
    · intro hx
      refine ⟨hx, ?_⟩
      change π (o + (κ x : Euc (n + 3))) = p
      rw [map_add, show π o = p from ho.2,
        show π (κ x : Euc (n + 3)) = 0 from (κ x).property, add_zero]
    · exact fun hx => hx.1
  have hspan (w : Euc (n + 3)) (hw : w ∈ affineSpan ℝ (fiber π K p)) :
      ∃ x, o + g x = w := by
    have hm : w - o ∈ vectorSpan ℝ (fiber π K p) := by
      rw [← direction_affineSpan]
      exact (affineSpan ℝ (fiber π K p)).vsub_mem_direction hw
        (subset_affineSpan ℝ _ ho)
    let u : LinearMap.ker π := ⟨w - o, fiber_span_le π K p hm⟩
    refine ⟨κ.symm u, ?_⟩
    change o + (κ (κ.symm u) : Euc (n + 3)) = w
    rw [κ.apply_symm_apply]
    change o + (w - o) = w
    abel
  intro z hz
  obtain ⟨x, hx⟩ := hspan z (subset_affineSpan ℝ _ hz)
  obtain ⟨v, hv, hi⟩ := hD x ((hC x).mpr (hx.symm ▸ hz))
  refine ⟨v, hv, ?_⟩
  rw [← hx]
  exact chart_illumination g hg o _ _ hC hspan hi

private lemma bipyramid_win (U : Euc 3 ≃ₗᵢ[ℝ] Euc 3)
    (y : Euc 3) (hy : ‖y‖ = 1) :
    ∃ d ∈ regHexBipyramid, R_const ≤ inner ℝ y (U d) := by
  have hn : regHexBipyramid.Nonempty := by
    unfold regHexBipyramid
    simp
  have hy' : ‖U.symm y‖ = 1 := by rw [U.symm.norm_map, hy]
  obtain ⟨d, hd, h⟩ := exists_mem_ge_centeredInradius hn hy'
  rw [thm_closed_cap_proof.1.1] at h
  refine ⟨d, hd, ?_⟩
  have he := U.inner_map_map (U.symm y) d
  rw [U.apply_symm_apply] at he
  rw [he]
  exact h

private lemma extend_relative {n : ℕ}
    (π : Euc (n + 3) →ₗ[ℝ] Euc n)
    (ι : Euc 3 ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + 3))} {p : Euc n}
    {S : Finset (Euc 3)} (hcard : S.card ≤ 8)
    (hunit : ∀ u ∈ S, ‖u‖ = 1)
    (hrel : ∀ z ∈ fiber π K p, ∃ d ∈ S, RelIlluminates (fiber π K p) (ι d) z)
    {γ : ℝ} (hwin : ∀ y : Euc 3, ‖y‖ = 1 → ∃ d ∈ S, γ ≤ inner ℝ y d) :
    ∃ D : Finset (Euc 3), HasRelUnitIllum π ι K p D ∧
      γ ≤ centeredInradius D := by
  obtain ⟨D, hsub, hc, hu⟩ := fill_unit S hunit 8 hcard
  refine ⟨D, ⟨hc, hu, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨d, hd, hi⟩ := hrel z hz
    exact ⟨d, hsub hd, hi⟩
  · apply le_centeredInradius_of_forall (by decide)
      (Finset.card_pos.mp (by omega))
    intro y hy
    obtain ⟨d, hd, hw⟩ := hwin y hy
    exact ⟨d, hsub hd, hw⟩

private lemma transversal_exists
    (f : Fin 3 → (Euc 3 →ₗ[ℝ] ℝ)) (hf : LinearIndependent ℝ f) :
    ∃ (U : Euc 3 ≃ₗᵢ[ℝ] Euc 3) (L : (Fin 3 → Bool) → Euc 3),
      IsOrthantTransversal f L ∧ transversalSet L = regHexBipyramid.image U := by
  obtain ⟨U, hU, δ, hδ, h⟩ := thm_closed_cap_proof.1.2.2 f hf
  obtain ⟨L, hL, he⟩ := h U hU (by simpa using hδ)
  exact ⟨U, L, hL, he⟩

private lemma full_relative_lists {n : ℕ}
    (π : Euc (n + 3) →ₗ[ℝ] Euc n)
    (ι κ : Euc 3 ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + 3))} {p : Euc n}
    {o : Euc (n + 3)} (ho : o ∈ fiber π K p)
    {f : Fin 3 → (Euc 3 →ₗ[ℝ] ℝ)}
    (hF : IsOrthantTransversalBody f (κ ⁻¹' fiberInKer π K o)) :
    ∀ δ : ℝ, 0 < δ → ∃ D : Finset (Euc 3),
      HasRelUnitIllum π ι K p D ∧ R_const - δ ≤ centeredInradius D := by
  intro δ hδ
  obtain ⟨U, L, hL, he⟩ := transversal_exists f hF.1
  let e := κ.trans ι.symm
  let S := (transversalSet L).image e
  have hcard : S.card ≤ 8 := by
    apply Finset.card_image_le.trans
    unfold transversalSet
    apply Finset.card_image_le.trans
    simp
  have hunit : ∀ d ∈ S, ‖d‖ = 1 := by
    intro d hd
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hv
    rw [e.norm_map]
    exact (hL σ).1
  have hrel := full_chart_relative π κ ho
    (illuminates_of_illuminates_extremePoints hF.2.1
      (U := transversalSet L) (fun x hx =>
        hF.2.2 L hL x (hF.2.1.extremePoints_subset_frontier hx)))
  refine extend_relative π ι hcard hunit ?_ ?_
  · intro z hz
    obtain ⟨d, hd, hi⟩ := hrel z hz
    refine ⟨e d, Finset.mem_image.mpr ⟨d, hd, rfl⟩, ?_⟩
    have hed : ι (e d) = κ d := ι.apply_symm_apply (κ d)
    rw [hed]
    exact hi
  · intro y hy
    obtain ⟨d, hd, hw⟩ := bipyramid_win (U.trans e) y hy
    have hm : U d ∈ transversalSet L := by
      rw [he]
      exact Finset.mem_image.mpr ⟨d, hd, rfl⟩
    refine ⟨e (U d), Finset.mem_image.mpr ⟨_, hm, rfl⟩, ?_⟩
    exact (sub_le_self R_const hδ.le).trans hw

private lemma adjacent_unit
    {f : Fin 3 → (Euc 3 →ₗ[ℝ] ℝ)}
    {L : (Fin 3 → Bool) → Euc 3} (hL : IsOrthantTransversal f L)
    (σ : Fin 3 → Bool) (i : Fin 3) :
    ∃ b : Euc 3, ‖b‖ = 1 ∧ f i b = 0 ∧
      ∀ j, j ≠ i → 0 < signVal (σ j) * f j b := by
  let τ := Function.update σ i (!(σ i))
  let a := signVal (σ i) * f i (L σ)
  let b := -(signVal (σ i) * f i (L τ))
  have ha : 0 < a := (hL σ).2 i
  have hb : 0 < b := by
    have h := (hL τ).2 i
    have hs : signVal (τ i) = -signVal (σ i) := by
      simp only [τ, Function.update_self]
      cases σ i <;> norm_num [signVal]
    rw [hs, neg_mul] at h
    exact h
  let v := b • L σ + a • L τ
  have hzero : f i v = 0 := by
    simp only [v, map_add, map_smul, smul_eq_mul, a, b]
    ring
  have hpos (j : Fin 3) (hj : j ≠ i) :
      0 < signVal (σ j) * f j v := by
    have hx := (hL σ).2 j
    have hy := (hL τ).2 j
    have he : τ j = σ j := Function.update_of_ne hj _ _
    rw [he] at hy
    simp only [v, map_add, map_smul, smul_eq_mul]
    nlinarith only [mul_pos hb hx, mul_pos ha hy]
  have hv : v ≠ 0 := by
    intro he
    have hj : ∃ j : Fin 3, j ≠ i := by
      by_cases hi : i = 0
      · exact ⟨1, by omega⟩
      · exact ⟨0, Ne.symm hi⟩
    obtain ⟨j, hj⟩ := hj
    have h := hpos j hj
    simp [he] at h
  refine ⟨ray v, ray_norm hv, ?_, ?_⟩
  · simp [ray, map_smul, hzero]
  · intro j hj
    rw [ray, map_smul, smul_eq_mul, mul_left_comm]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hv)) (hpos j hj)

private lemma nonbox_relative_saving
    {f : Fin 3 → (Euc 3 →ₗ[ℝ] ℝ)} {C : Set (Euc 3)}
    (hF : IsOrthantTransversalBody f C)
    (hn : ¬ ∃ a b : Fin 3 → ℝ, (∀ i, a i < b i) ∧
      C = {v : Euc 3 | ∀ i, f i v ∈ Set.Icc (a i) (b i)}) :
    ∃ D : Finset (Euc 3), D.card ≤ 7 ∧ IlluminatesSet C D C := by
  obtain ⟨_, L, hL, _⟩ := transversal_exists f hF.1
  obtain ⟨σ, hσ⟩ := orthant_missing_corner_saving (by decide : 2 ≤ 3) hF hn
  choose b hb hf hbpos using adjacent_unit hL σ
  obtain ⟨M, _, _, _, hi⟩ := hσ L (fun τ _ => hL τ) b
    (fun i => ⟨hb i, hf i, hbpos i⟩) 1 zero_lt_one
  refine ⟨(Finset.univ.erase σ).image M, ?_, ?_⟩
  · apply Finset.card_image_le.trans
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  · apply illuminates_of_illuminates_extremePoints hF.2.1
    exact fun x hx => hi x (hF.2.1.extremePoints_subset_frontier hx)

private lemma coordinate_box_parallelotope
    {f : Fin 3 → (Euc 3 →ₗ[ℝ] ℝ)}
    (hf : LinearIndependent ℝ f) (a b : Fin 3 → ℝ)
    (hab : ∀ i, a i < b i) :
    IsParallelotope {v : Euc 3 | ∀ i, f i v ∈ Set.Icc (a i) (b i)} := by
  have htop : Submodule.span ℝ (Set.range f) = ⊤ := by
    apply hf.span_eq_top_of_card_eq_finrank
    have h := Module.finrank_eq_card_basis
      (stdOrthonormalBasis ℝ (Euc 3)).toBasis.dualBasis
    simpa only [Fintype.card_fin, finrank_euclideanSpace_fin] using h.symm
  let F : Euc 3 →ₗ[ℝ] Euc 3 :=
    { toFun := fun x => WithLp.toLp 2 (fun i => f i x / (b i - a i))
      map_add' := by
        intro x y
        ext i
        change f i (x + y) / (b i - a i) =
          f i x / (b i - a i) + f i y / (b i - a i)
        rw [map_add, add_div]
      map_smul' := by
        intro c x
        ext i
        change f i (c • x) / (b i - a i) = c * (f i x / (b i - a i))
        rw [map_smul, smul_eq_mul, mul_div_assoc] }
  have hinj : Function.Injective F := by
    intro x y hxy
    let H : Submodule ℝ (Euc 3 →ₗ[ℝ] ℝ) :=
      { carrier := {g | g x = g y}
        zero_mem' := rfl
        add_mem' := by
          intro g h hg hh
          change g x = g y at hg
          change h x = h y at hh
          change g x + h x = g y + h y
          rw [hg, hh]
        smul_mem' := by
          intro c g hg
          change g x = g y at hg
          change c • g x = c • g y
          rw [hg] }
    have hle : Submodule.span ℝ (Set.range f) ≤ H := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      have he : f i x / (b i - a i) = f i y / (b i - a i) :=
        congrArg (fun z : Euc 3 => z i) hxy
      simp only [div_eq_mul_inv] at he
      exact mul_right_cancel₀ (inv_ne_zero (sub_pos.mpr (hab i)).ne') he
    rw [htop] at hle
    ext i
    let pr : Euc 3 →ₗ[ℝ] ℝ :=
      { toFun := fun z => z i
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    have hp : pr ∈ H := hle (Submodule.mem_top)
    exact hp
  let e₀ := LinearEquiv.ofBijective F
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let t : Euc 3 := WithLp.toLp 2 (fun i => -a i / (b i - a i))
  let e := e₀.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ (Euc 3) t)
  have he (x : Euc 3) : e x ∈ unitCube 3 ↔
      ∀ i, f i x ∈ Set.Icc (a i) (b i) := by
    change (∀ i, e x i ∈ Set.Icc (0 : ℝ) 1) ↔ _
    apply forall_congr'
    intro i
    have hi := sub_pos.mpr (hab i)
    change (0 ≤ -a i / (b i - a i) + f i x / (b i - a i) ∧
      -a i / (b i - a i) + f i x / (b i - a i) ≤ 1) ↔
      a i ≤ f i x ∧ f i x ≤ b i
    rw [← add_div, le_div_iff₀ hi, div_le_iff₀ hi]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  refine ⟨e.symm, ?_⟩
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    apply (he _).mp
    rw [e.apply_symm_apply]
    exact hy
  · intro hx
    exact ⟨e x, (he x).mpr hx, e.symm_apply_apply x⟩

private lemma box_compatible_saving {n : ℕ} (hn : 1 ≤ n)
    (π : Euc (n + 3) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
    (ι : Euc 3 ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + 3))} (hK : IsConvexBody K)
    {p : Euc n} (hp : IsBoxFiber π ι K p)
    (hcomp : ∃ x ∈ vertSet (fiber π K p), ∃ y ∈ vertSet (fiber π K p),
      x ≠ y ∧ AreCompatible K x y) :
    ∃ W : Finset (Euc (n + 3)), W.card ≤ 7 ∧ IlluminatesSet K W (fiber π K p) := by
  obtain ⟨o, e, ho, he, b₁, b₂, hb, u, hu₁, hu₂⟩ :=
    parallelotope_fiber_adjacent_compatible hn (by decide : 1 ≤ 3) π hπ ι hK hp hcomp
  have hne : b₁ ≠ b₂ := by
    intro h
    subst b₂
    simp at hb
  let φ : Euc 3 → Euc (n + 3) := fun x => o + (ι (e x) : Euc (n + 3))
  have hφ (x : Euc 3) (hx : x ∈ unitCube 3) : φ x ∈ K := by
    have hm : e x ∈ ι ⁻¹' fiberInKer π K o := by
      rw [← he]
      exact ⟨x, hx, rfl⟩
    exact hm
  have headd (x : Euc 3) : e x = e.linear x + e 0 := by
    have h : e (x + (0 : Euc 3)) = e.linear x + e 0 := by
      first
      | exact e.map_vadd' 0 x
      | exact e.map_vadd' x 0
    simpa using h
  have hcomb (x y : Euc 3) (a b : ℝ) (hab : a + b = 1) :
      φ (a • x + b • y) = a • φ x + b • φ y := by
    have he' : e (a • x + b • y) = a • e x + b • e y := by
      rw [headd (a • x + b • y), headd x, headd y, map_add, map_smul,
        map_smul, smul_add, smul_add]
      have h : a • e 0 + b • e 0 = e 0 := by rw [← add_smul, hab, one_smul]
      rw [add_add_add_comm (a • e.linear x) (a • e 0) (b • e.linear y), h]
    unfold φ
    rw [he', map_add, map_smul, map_smul]
    change o + (a • (ι (e x) : Euc (n + 3)) + b • (ι (e y) : Euc (n + 3))) =
      a • (o + (ι (e x) : Euc (n + 3))) + b • (o + (ι (e y) : Euc (n + 3)))
    rw [smul_add, smul_add, add_add_add_comm (a • o) _ (b • o),
      ← add_smul, hab, one_smul]
  obtain ⟨y, hy⟩ := hK.interior_nonempty
  let w : (Fin 3 → Bool) → Euc (n + 3) := fun b =>
    if φ (cubeCorner b) = y then u else y - φ (cubeCorner b)
  have hw (b : Fin 3 → Bool) : Illuminates K (w b) (φ (cubeCorner b)) := by
    unfold w
    split
    next h =>
      rw [h]
      exact illuminates_of_mem_interior hu₁.1 hy
    next h =>
      refine ⟨sub_ne_zero.mpr (Ne.symm h), 1, zero_lt_one, ?_⟩
      simpa using hy
  let T := (Finset.univ.erase b₁).erase b₂
  let W := insert u (T.image w)
  have hcard : W.card ≤ 7 := by
    have ht : T.card = 6 := by
      unfold T
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr
        ⟨Ne.symm hne, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp
    exact (Finset.card_insert_le _ _).trans
      (by have h : (T.image w).card ≤ T.card := Finset.card_image_le
          omega)
  let A := {x : Euc 3 | φ x ∈ K ∧ ∃ v ∈ W, Illuminates K v (φ x)}
  have hcorner : Set.range (@cubeCorner 3) ⊆ A := by
    rintro _ ⟨b, rfl⟩
    refine ⟨hφ _ (cubeCorner_mem_unitCube b), ?_⟩
    by_cases h₁ : b = b₁
    · subst b
      exact ⟨u, Finset.mem_insert_self _ _, hu₁⟩
    by_cases h₂ : b = b₂
    · subst b
      exact ⟨u, Finset.mem_insert_self _ _, hu₂⟩
    have hm : b ∈ T := Finset.mem_erase.mpr
      ⟨h₂, Finset.mem_erase.mpr ⟨h₁, Finset.mem_univ _⟩⟩
    exact ⟨w b, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨b, hm, rfl⟩), hw b⟩
  have hconv : Convex ℝ A := by
    intro x hx z hz a b ha hb hab
    change φ (a • x + b • z) ∈ K ∧ ∃ v ∈ W, Illuminates K v (φ (a • x + b • z))
    rw [hcomb x z a b hab]
    refine ⟨hK.convex hx.1 hz.1 ha hb hab, ?_⟩
    rcases ha.eq_or_lt with h | h
    · have h' : b = 1 := by linarith
      simpa [← h, h'] using hz.2
    obtain ⟨v, hv, hi⟩ := hx.2
    refine ⟨v, hv, ?_⟩
    have hi' := illuminates_convexComb hK.convex
      (w := ![a, b]) (z := ![φ x, φ z])
      (by intro i; fin_cases i <;> simp [ha, hb])
      (by simpa [Fin.sum_univ_two] using hab)
      (by intro i; fin_cases i; exact hx.1; exact hz.1)
      (i₀ := 0) h hi
    simpa [Fin.sum_univ_two] using hi'
  have hsub : unitCube 3 ⊆ A := by
    have h := convexHull_min hcorner hconv
    rw [← unitCube_extremePoints_eq, (unitCube_isPolytope 3).convexHull_extremePoints] at h
    exact h
  refine ⟨W, hcard, ?_⟩
  intro z hz
  have hker : z - o ∈ LinearMap.ker π := by
    change π (z - o) = 0
    rw [map_sub, show π z = p from hz.2, show π o = p from ho.2, sub_self]
  let q : LinearMap.ker π := ⟨z - o, hker⟩
  have hq : o + (ι (ι.symm q) : Euc (n + 3)) = z := by
    rw [ι.apply_symm_apply]
    change o + (z - o) = z
    abel
  have hm : ι.symm q ∈ ι ⁻¹' fiberInKer π K o := by
    change o + (ι (ι.symm q) : Euc (n + 3)) ∈ K
    rw [hq]
    exact hz.1
  rw [← he] at hm
  obtain ⟨x, hx, hxe⟩ := hm
  have heq : φ x = z := by
    unfold φ
    rw [hxe, hq]
  rw [← heq]
  exact (hsub hx).2

private lemma full_rigidity {n : ℕ} (hn : 1 ≤ n)
    (π : Euc (n + 3) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
    (ι κ : Euc 3 ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + 3))} (hK : IsConvexBody K)
    {p : Euc n} {o : Euc (n + 3)} (ho : o ∈ fiber π K p)
    {f : Fin 3 → (Euc 3 →ₗ[ℝ] ℝ)}
    (hF : IsOrthantTransversalBody f (κ ⁻¹' fiberInKer π K o))
    (hmin : ∀ W : Finset (Euc (n + 3)), IlluminatesSet K W (fiber π K p) →
      8 ≤ W.card) :
    IsBoxFiber π ι K p ∧
      ∀ x ∈ vertSet (fiber π K p), ∀ y ∈ vertSet (fiber π K p),
        x ≠ y → ¬ AreCompatible K x y := by
  have hbox : ∃ a b : Fin 3 → ℝ, (∀ i, a i < b i) ∧
      κ ⁻¹' fiberInKer π K o = {v : Euc 3 | ∀ i, f i v ∈ Set.Icc (a i) (b i)} := by
    by_contra hnbox
    obtain ⟨D, hc, hi⟩ := nonbox_relative_saving hF hnbox
    obtain ⟨W, hw, hi'⟩ := ambient_of_short_relative π κ hK ho hc
      (full_chart_relative π κ ho hi)
    have h := hmin W hi'
    omega
  obtain ⟨a, b, hab, hc⟩ := hbox
  have hpar : IsParallelotope (κ ⁻¹' fiberInKer π K o) := by
    rw [hc]
    exact coordinate_box_parallelotope hF.1 a b hab
  have hp : IsBoxFiber π ι K p := by
    obtain ⟨e, he⟩ := hpar
    let R := (κ.trans ι.symm).toLinearEquiv.toAffineEquiv
    refine ⟨o, ho, e.trans R, ?_⟩
    have him : (e.trans R) '' unitCube 3 = R '' (e '' unitCube 3) := by
      rw [Set.image_image]
      rfl
    rw [him, he]
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      change ι (ι.symm (κ v)) ∈ fiberInKer π K o
      rw [ι.apply_symm_apply]
      exact hv
    · intro hx
      refine ⟨κ.symm (ι x), ?_, ?_⟩
      · change κ (κ.symm (ι x)) ∈ fiberInKer π K o
        rw [κ.apply_symm_apply]
        exact hx
      · change ι.symm (κ (κ.symm (ι x))) = x
        rw [κ.apply_symm_apply, ι.symm_apply_apply]
  refine ⟨hp, ?_⟩
  intro x hx y hy hxy hcomp
  obtain ⟨W, hw, hi⟩ := box_compatible_saving hn π hπ ι hK hp
    ⟨x, hx, y, hy, hxy, hcomp⟩
  have h := hmin W hi
  omega

private lemma chart_span {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {S : Set (Euc m)} {o : Euc m} (ho : o ∈ S)
    (g : E →ₗ[ℝ] Euc m) (hr : LinearMap.range g = vectorSpan ℝ S)
    (w : Euc m) (hw : w ∈ affineSpan ℝ S) :
    ∃ x, o + g x = w := by
  have hm : w - o ∈ vectorSpan ℝ S := by
    rw [← direction_affineSpan]
    exact (affineSpan ℝ S).vsub_mem_direction hw (subset_affineSpan ℝ S ho)
  rw [← hr] at hm
  obtain ⟨x, hx⟩ := hm
  refine ⟨x, ?_⟩
  rw [hx]
  abel

private lemma chart_body {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {m : ℕ} {S : Set (Euc m)} {o : Euc m}
    (ho : o ∈ S) (hcv : Convex ℝ S) (hco : IsCompact S)
    (g : E →ₗ[ℝ] Euc m) (hg : ∀ x, ‖g x‖ = ‖x‖)
    (hr : LinearMap.range g = vectorSpan ℝ S) :
    IsConvexBody {x : E | o + g x ∈ S} := by
  let F : E → Euc m := fun x => o + g x
  have hi : Isometry F := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    simp only [F, dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub, hg]
  have haf (x : E) : F x ∈ affineSpan ℝ S := by
    have hm : g x ∈ (affineSpan ℝ S).direction := by
      rw [direction_affineSpan, ← hr]
      exact ⟨x, rfl⟩
    change o + g x ∈ affineSpan ℝ S
    rw [add_comm]
    exact AffineSubspace.vadd_mem_of_mem_direction hm (subset_affineSpan ℝ S ho)
  let ψ : E → ↥(affineSpan ℝ S) := fun x => ⟨F x, haf x⟩
  have hψ : Continuous ψ := hi.continuous.subtype_mk haf
  refine ⟨?_, hi.isClosedEmbedding.isCompact_preimage hco, ?_⟩
  · intro x hx y hy a b ha hb hab
    change o + g (a • x + b • y) ∈ S
    have he : o + g (a • x + b • y) = a • (o + g x) + b • (o + g y) := by
      rw [map_add, map_smul, map_smul, smul_add, smul_add,
        add_add_add_comm (a • o) _ (b • o), ← add_smul, hab, one_smul]
    rw [he]
    exact hcv hx hy ha hb hab
  · obtain ⟨w, hw⟩ := (intrinsicInterior_nonempty hcv).mpr ⟨o, ho⟩
    obtain ⟨u, hu, _⟩ := mem_intrinsicInterior.mp hw
    obtain ⟨x, hx⟩ := chart_span ho g hr u.1 u.property
    have he : ψ x = u := Subtype.ext hx
    let A : Set ↥(affineSpan ℝ S) := Subtype.val ⁻¹' S
    have hm : x ∈ ψ ⁻¹' interior A := by
      change ψ x ∈ interior A
      rw [he]
      exact hu
    have hs : ψ ⁻¹' interior A ⊆ {x : E | o + g x ∈ S} := by
      intro y hy
      change ψ y ∈ A
      exact interior_subset (show ψ y ∈ interior A from hy)
    exact ⟨x, interior_maximal hs (isOpen_interior.preimage hψ) hm⟩

private lemma align_one (u : Euc 3) (hu : ‖u‖ = 1) :
    ∃ U : Euc 3 ≃ₗᵢ[ℝ] Euc 3, U axis = u := by
  exact ⟨(Submodule.span ℝ ({axis - u} : Set (Euc 3))).orthogonal.reflection,
    Submodule.reflection_sub (axis_norm.trans hu.symm)⟩

private lemma align_two (u v : Euc 3) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : inner ℝ u v = 0) :
    ∃ U : Euc 3 ≃ₗᵢ[ℝ] Euc 3, U axis = u ∧ U firstEq = v := by
  obtain ⟨A, ha⟩ := align_one u hu
  let H := Submodule.span ℝ ({A firstEq - v} : Set (Euc 3))
  let B := H.orthogonal.reflection
  have hf : ‖firstEq‖ = 1 := equator_norm 0
  have hb : B (A firstEq) = v := by
    exact Submodule.reflection_sub (by rw [A.norm_map, hf, hv])
  have horth : inner ℝ u (A firstEq) = 0 := by
    rw [← ha, A.inner_map_map]
    exact (eq_frame 0).2.2.2.1
  have hm : u ∈ H.orthogonal := by
    intro x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [real_inner_smul_left, real_inner_comm u, inner_sub_right, horth, huv]
    ring
  have hbu : B u = u := H.orthogonal.reflection_mem_subspace_eq_self hm
  refine ⟨A.trans B, ?_, hb⟩
  change B (A axis) = u
  rw [ha, hbu]

private def close_ray (T : Finset (Euc 3)) (δ : ℝ) (x : Euc 3) : Prop :=
  ∃ d ∈ T, ‖x - d‖ ≤ δ

private lemma close_ray_self {T : Finset (Euc 3)} {δ : ℝ} (hδ : 0 < δ)
    {x : Euc 3} (hx : x ∈ T) : close_ray T δ x := by
  exact ⟨x, hx, by simpa using hδ.le⟩

private lemma close_ray_mono {T S : Finset (Euc 3)} {δ : ℝ} {x : Euc 3}
    (h : T ⊆ S) (hx : close_ray T δ x) : close_ray S δ x := by
  obtain ⟨d, hd, hdist⟩ := hx
  exact ⟨d, h hd, hdist⟩

private lemma close_ray_win {T : Finset (Euc 3)} {δ : ℝ} {x y : Euc 3}
    (hy : ‖y‖ = 1) (hx : close_ray T δ x) (hw : R_const ≤ inner ℝ y x) :
    ∃ d ∈ T, R_const - δ ≤ inner ℝ y d := by
  obtain ⟨d, hd, hdist⟩ := hx
  have h : inner ℝ y (x - d) ≤ ‖y‖ * ‖x - d‖ := by
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    apply norm_inner_le_norm
  rw [inner_sub_right, hy, one_mul] at h
  exact ⟨d, hd, by linarith⟩

set_option maxHeartbeats 600000 in
private lemma complete_cross (U : Euc 3 ≃ₗᵢ[ℝ] Euc 3)
    (T : Finset (Euc 3)) (hc : T.card ≤ 4) (hu : ∀ d ∈ T, ‖d‖ = 1)
    {δ : ℝ} (hδ : 0 < δ)
    (h₀ : close_ray T δ (U axis)) (h₁ : close_ray T δ (U firstEq))
    (h₂ : close_ray T δ (U (-axis))) (h₃ : close_ray T δ (U (-firstEq))) :
    ∃ S : Finset (Euc 3), T ⊆ S ∧ S.card ≤ 8 ∧
      (∀ d ∈ S, ‖d‖ = 1) ∧
      ∀ y : Euc 3, ‖y‖ = 1 → ∃ d ∈ S, R_const - δ ≤ inner ℝ y d := by
  let v : Fin 6 → Euc 3 := fun k =>
    WithLp.toLp 2 ![Real.cos ((k : ℝ) * Real.pi / 3),
      Real.sin ((k : ℝ) * Real.pi / 3), 0]
  let I := Finset.univ.filter fun k : Fin 6 => k ≠ 0 ∧ k ≠ 3
  let E := I.image (fun k => U (v k))
  let S := T ∪ E
  have hI : I.card = 4 := by
    unfold I
    decide
  have hE : E.card ≤ 4 := Finset.card_image_le.trans hI.le
  have hTS : T ⊆ S := Finset.subset_union_left
  have hv (k : Fin 6) : ‖v k‖ = 1 := by
    have he : inner ℝ (v k) (v k) = 1 := by
      simp only [PiLp.inner_apply, Real.inner_apply]
      simp [v, Fin.sum_univ_succ]
      <;> nlinarith [Real.sin_sq_add_cos_sq ((k : ℝ) * Real.pi / 3)]
    rw [real_inner_self_eq_norm_sq] at he
    nlinarith [norm_nonneg (v k)]
  have hv₀ : v 0 = firstEq := by
    ext i
    fin_cases i <;> norm_num [v, firstEq]
  have hv₃ : v 3 = -firstEq := by
    have he : ((3 : Fin 6) : ℝ) * Real.pi / 3 = Real.pi := by
      norm_num
      <;> ring
    unfold v
    rw [he, Real.cos_pi, Real.sin_pi]
    ext i
    fin_cases i <;> simp [firstEq]
  have hn : (WithLp.toLp 2 ![(0 : ℝ), 0, -1] : Euc 3) = -axis := by
    ext i
    fin_cases i <;> simp [axis]
  refine ⟨S, hTS, (Finset.card_union_le _ _).trans (by omega), ?_, ?_⟩
  · intro d hd
    rcases Finset.mem_union.mp hd with hd | hd
    · exact hu d hd
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hd
      rw [U.norm_map, hv]
  · intro y hy
    obtain ⟨d, hd, hw⟩ := bipyramid_win U y hy
    apply close_ray_win hy _ hw
    change d ∈ ({axis, WithLp.toLp 2 ![(0 : ℝ), 0, -1]} : Finset (Euc 3)) ∪
      Finset.univ.image v at hd
    rw [hn] at hd
    rcases Finset.mem_union.mp hd with hd | hd
    · rw [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact close_ray_mono hTS h₀
      · exact close_ray_mono hTS h₂
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hd
      by_cases hk₀ : k = 0
      · rw [hk₀, hv₀]
        exact close_ray_mono hTS h₁
      by_cases hk₃ : k = 3
      · rw [hk₃, hv₃]
        exact close_ray_mono hTS h₃
      apply close_ray_self hδ
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr
        ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀, hk₃⟩, rfl⟩

private def chart_cover {d : ℕ} (g : Euc d →ₗᵢ[ℝ] Euc 3)
    (C : Set (Euc d)) (δ : ℝ) : Prop :=
  ∃ D : Finset (Euc d), D.card ≤ 4 ∧ IlluminatesSet C D C ∧
    ∃ S : Finset (Euc 3), D.image g ⊆ S ∧ S.card ≤ 8 ∧
      (∀ u ∈ S, ‖u‖ = 1) ∧
      ∀ y : Euc 3, ‖y‖ = 1 → ∃ d ∈ S, R_const - δ ≤ inner ℝ y d

private lemma line_chart_cover (g : Euc 1 →ₗᵢ[ℝ] Euc 3)
    {C : Set (Euc 1)} (hC : IsConvexBody C) {δ : ℝ} (hδ : 0 < δ) :
    chart_cover g C δ := by
  let u : Euc 1 := WithLp.toLp 2 ![1]
  have hu : ‖u‖ = 1 := by
    have h : inner ℝ u u = 1 := by
      simp only [PiLp.inner_apply, Real.inner_apply]
      simp [u, Fin.sum_univ_succ]
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg u]
  have hne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  let D : Finset (Euc 1) := {u, -u}
  have hcard : D.card ≤ 2 := by
    exact (Finset.card_insert_le _ _).trans (by simp)
  obtain ⟨y, hy⟩ := hC.interior_nonempty
  have hi : IlluminatesSet C D C := by
    intro x _
    have he : x + (y 0 - x 0) • u = y := by
      ext i
      fin_cases i
      change x 0 + (y 0 - x 0) * 1 = y 0
      ring
    rcases lt_trichotomy (y 0 - x 0) 0 with h | h | h
    · refine ⟨-u, by simp [D], neg_ne_zero.mpr hne, -(y 0 - x 0), neg_pos.mpr h, ?_⟩
      rw [neg_smul, smul_neg, neg_neg, he]
      exact hy
    · rw [h, zero_smul, add_zero] at he
      exact ⟨u, by simp [D], illuminates_of_mem_interior hne (he.symm ▸ hy)⟩
    · exact ⟨u, by simp [D], hne, y 0 - x 0, h, he.symm ▸ hy⟩
  have hgu : ‖g u‖ = 1 := (g.norm_map u).trans hu
  obtain ⟨U, hU⟩ := align_one (g u) hgu
  let T := D.image g ∪ ({U firstEq, U (-firstEq)} : Finset (Euc 3))
  have hsub : D.image g ⊆ T := Finset.subset_union_left
  have htc : T.card ≤ 4 := by
    have hc₁ : (D.image g).card ≤ 2 := Finset.card_image_le.trans hcard
    have hc₂ : ({U firstEq, U (-firstEq)} : Finset (Euc 3)).card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by simp)
    exact (Finset.card_union_le _ _).trans (by omega)
  have htu : ∀ d ∈ T, ‖d‖ = 1 := by
    intro d hd
    rcases Finset.mem_union.mp hd with hd | hd
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
      rw [g.norm_map]
      simp only [D, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [hu]
    · have hf : ‖firstEq‖ = 1 := equator_norm 0
      rw [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl <;> simp [hf]
  have ha : U axis ∈ T := by
    rw [hU]
    exact hsub (Finset.mem_image.mpr ⟨u, by simp [D], rfl⟩)
  have hb : U (-axis) ∈ T := by
    rw [map_neg, hU, ← map_neg]
    exact hsub (Finset.mem_image.mpr ⟨-u, by simp [D], rfl⟩)
  obtain ⟨S, hs, hc, hunit, hw⟩ := complete_cross U T htc htu hδ
    (close_ray_self hδ ha) (close_ray_self hδ (by simp [T]))
    (close_ray_self hδ hb) (close_ray_self hδ (by simp [T]))
  exact ⟨D, by omega, hi, S, hsub.trans hs, hc, hunit, hw⟩

private lemma small_angle_rays {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x y : ℝ, |x - y| < ε →
      ‖unitVecDeg y - unitVecDeg x‖ ≤ δ := by
  let f : ℝ → ℝ := fun t => 2 - 2 * Real.cos (degToRad t)
  have hf : Continuous f := by
    unfold f degToRad
    fun_prop
  have hf₀ : f 0 < δ ^ 2 := by
    simp [f, degToRad]
    <;> positivity
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), f t < δ ^ 2 :=
    hf.continuousAt.eventually (gt_mem_nhds hf₀)
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨ε, hε, ?_⟩
  intro x y hxy
  have hm : x - y ∈ Metric.ball (0 : ℝ) ε := by
    simpa [Metric.mem_ball, Real.dist_eq] using hxy
  have hlt : f (x - y) < δ ^ 2 := he hm
  have hs : ‖unitVecDeg y - unitVecDeg x‖ ^ 2 = f (x - y) := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      unitVecDeg_norm, unitVecDeg_norm]
    have hc : inner ℝ (unitVecDeg y) (unitVecDeg x) =
        inner ℝ (unitVecDeg x) (unitVecDeg y) := real_inner_comm _ _
    rw [hc, unitVecDeg_inner]
    unfold f
    ring
  nlinarith [norm_nonneg (unitVecDeg y - unitVecDeg x)]

private lemma unitVecDeg_opposite (θ : ℝ) :
    unitVecDeg (θ + 180) = -unitVecDeg θ := by
  unfold unitVecDeg
  rw [degToRad_add, degToRad_180, Real.cos_add_pi, Real.sin_add_pi]
  ext i
  fin_cases i <;> simp

set_option maxHeartbeats 600000 in
private lemma plane_chart_cover (g : Euc 2 →ₗᵢ[ℝ] Euc 3)
    {C : Set (Euc 2)} (hC : IsConvexBody C) {δ : ℝ} (hδ : 0 < δ) :
    chart_cover g C δ := by
  obtain ⟨θ, hθ⟩ := planar_orthogonal_cross hC
  obtain ⟨ε, hε, hclose⟩ := small_angle_rays hδ
  obtain ⟨φ, η, hη, hφ, hi⟩ := hθ ε hε
  let D := Finset.univ.image (fun k => unitVecDeg (φ k))
  have hcard : D.card ≤ 4 := Finset.card_image_le.trans (by simp)
  have hfr : IlluminatesSet C D (frontier C) :=
    hi φ (by intro k; simpa using hη)
  have hcov : IlluminatesSet C D C := by
    apply illuminates_of_illuminates_extremePoints hC
    exact fun x hx => hfr x (hC.extremePoints_subset_frontier hx)
  let T := D.image g
  have htc : T.card ≤ 4 := Finset.card_image_le.trans hcard
  have htu : ∀ d ∈ T, ‖d‖ = 1 := by
    intro d hd
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
    rw [g.norm_map, unitVecDeg_norm]
  have hnear (k : Fin 4) :
      close_ray T δ (g (unitVecDeg (θ + 90 * (k : ℝ)))) := by
    have hm : unitVecDeg (φ k) ∈ D :=
      Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
    refine ⟨g (unitVecDeg (φ k)), Finset.mem_image.mpr ⟨_, hm, rfl⟩, ?_⟩
    rw [← map_sub, g.norm_map]
    exact hclose _ _ (hφ k)
  have hu : ‖g (unitVecDeg θ)‖ = 1 := by rw [g.norm_map, unitVecDeg_norm]
  have hv : ‖g (unitVecDeg (θ + 90))‖ = 1 := by rw [g.norm_map, unitVecDeg_norm]
  have huv : inner ℝ (g (unitVecDeg θ)) (g (unitVecDeg (θ + 90))) = 0 := by
    rw [g.inner_map_map, real_inner_comm, unitVecDeg_inner,
      show θ + 90 - θ = 90 by ring, degToRad_90, Real.cos_pi_div_two]
  obtain ⟨U, hU, hV⟩ := align_two _ _ hu hv huv
  refine ⟨D, hcard, hcov, ?_⟩
  apply complete_cross U T htc htu hδ
  · rw [hU]
    simpa using hnear 0
  · rw [hV]
    simpa using hnear 1
  · rw [map_neg, hU, ← map_neg, ← unitVecDeg_opposite]
    have h := hnear 2
    norm_num at h
    exact h
  · rw [map_neg, hV, ← map_neg, ← unitVecDeg_opposite,
      show θ + 90 + 180 = θ + 270 by ring]
    have h := hnear 3
    norm_num at h
    exact h

private lemma small_chart_cover {d : ℕ} (hd : d = 1 ∨ d = 2)
    (g : Euc d →ₗᵢ[ℝ] Euc 3) {C : Set (Euc d)}
    (hC : IsConvexBody C) {δ : ℝ} (hδ : 0 < δ) :
    chart_cover g C δ := by
  rcases hd with rfl | rfl
  · exact line_chart_cover g hC hδ
  · exact plane_chart_cover g hC hδ

private lemma fiber_convex {n : ℕ} (π : Euc (n + 3) →ₗ[ℝ] Euc n)
    {K : Set (Euc (n + 3))} (hK : IsConvexBody K) (p : Euc n) :
    Convex ℝ (fiber π K p) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hK.convex hx.1 hy.1 ha hb hab, ?_⟩
  change π (a • x + b • y) = p
  rw [map_add, map_smul, map_smul, show π x = p from hx.2,
    show π y = p from hy.2, ← add_smul, hab, one_smul]

private lemma nonfull_dimension {n : ℕ}
    (π : Euc (n + 3) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
    {K : Set (Euc (n + 3))} (hK : IsConvexBody K)
    {p : Euc n} {o : Euc (n + 3)} (ho : o ∈ fiber π K p)
    (hd : 0 < fiberDim π K p) (hnot : ¬ HasFullFiber π K p) :
    fiberDim π K p = 1 ∨ fiberDim π K p = 2 := by
  have hk := π.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hπ, finrank_top,
    finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hk
  have hle := Submodule.finrank_mono (fiber_span_le π K p)
  change fiberDim π K p ≤ Module.finrank ℝ (LinearMap.ker π) at hle
  by_contra hbad
  have he : vectorSpan ℝ (fiber π K p) = LinearMap.ker π := by
    apply Submodule.eq_of_le_of_finrank_eq (fiber_span_le π K p)
    change fiberDim π K p = Module.finrank ℝ (LinearMap.ker π)
    omega
  have hr : LinearMap.range (LinearMap.ker π).subtype =
      vectorSpan ℝ (fiber π K p) := by
    rw [he]
    exact Submodule.range_subtype _
  have hco : IsCompact (fiber π K p) :=
    hK.isCompact.inter_right
      (isClosed_singleton.preimage π.continuous_of_finiteDimensional)
  have hb := chart_body ho (fiber_convex π hK p) hco
    (LinearMap.ker π).subtype (fun _ => rfl) hr
  have hs : {x : LinearMap.ker π | o + (LinearMap.ker π).subtype x ∈ fiber π K p} =
      fiberInKer π K o := by
    ext x
    constructor
    · exact fun hx => hx.1
    · intro hx
      refine ⟨hx, ?_⟩
      change π (o + (x : Euc (n + 3))) = p
      rw [map_add, show π o = p from ho.2,
        show π (x : Euc (n + 3)) = 0 from x.property, add_zero]
  rw [hs] at hb
  exact hnot ⟨o, ho, hb⟩

set_option maxHeartbeats 800000 in
lemma lower_dimensional_lists {n : ℕ}
    (π : Euc (n + 3) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
    (ι : Euc 3 ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + 3))} (hK : IsConvexBody K)
    {p : Euc n} {o : Euc (n + 3)} (ho : o ∈ fiber π K p)
    (hd : 0 < fiberDim π K p) (hnot : ¬ HasFullFiber π K p) :
    (∀ δ : ℝ, 0 < δ → ∃ D : Finset (Euc 3),
      HasRelUnitIllum π ι K p D ∧ R_const - δ ≤ centeredInradius D) ∧
    ∃ W : Finset (Euc (n + 3)), W.card ≤ 7 ∧ IlluminatesSet K W (fiber π K p) := by
  let V := vectorSpan ℝ (fiber π K p)
  let d := fiberDim π K p
  have hdim : d = 1 ∨ d = 2 := nonfull_dimension π hπ hK ho hd hnot
  obtain ⟨κ⟩ := isometry_of_dimension V (d := d) rfl
  let G : Euc d →ₗ[ℝ] Euc (n + 3) :=
    V.subtype.comp κ.toLinearEquiv.toLinearMap
  have hG (x : Euc d) : ‖G x‖ = ‖x‖ := κ.norm_map x
  have hr : LinearMap.range G = vectorSpan ℝ (fiber π K p) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact (κ x).property
    · intro w hw
      let v : V := ⟨w, hw⟩
      refine ⟨κ.symm v, ?_⟩
      change (κ (κ.symm v) : Euc (n + 3)) = w
      rw [κ.apply_symm_apply]
  have hco : IsCompact (fiber π K p) :=
    hK.isCompact.inter_right
      (isClosed_singleton.preimage π.continuous_of_finiteDimensional)
  let C := {x : Euc d | o + G x ∈ fiber π K p}
  have hC : IsConvexBody C :=
    chart_body ho (fiber_convex π hK p) hco G hG hr
  let H : Euc d →ₗ[ℝ] LinearMap.ker π :=
    G.codRestrict (LinearMap.ker π) (fun x =>
      fiber_span_le π K p (show G x ∈ V from (κ x).property))
  let g : Euc d →ₗᵢ[ℝ] Euc 3 :=
    { toLinearMap := ι.symm.toLinearEquiv.toLinearMap.comp H
      norm_map' := by
        intro x
        exact (ι.symm.norm_map (H x)).trans (hG x) }
  have hg (x : Euc d) : ι (g x) = H x := ι.apply_symm_apply (H x)
  have hspan := chart_span ho G hr
  have hrel (D : Finset (Euc d)) (hi : IlluminatesSet C D C) :
      ∀ z ∈ fiber π K p, ∃ u ∈ D.image g,
        RelIlluminates (fiber π K p) (ι u) z := by
    intro z hz
    obtain ⟨x, hx⟩ := hspan z (subset_affineSpan ℝ _ hz)
    have hxc : x ∈ C := by
      change o + G x ∈ fiber π K p
      rw [hx]
      exact hz
    obtain ⟨v, hv, hvx⟩ := hi x hxc
    refine ⟨g v, Finset.mem_image.mpr ⟨v, hv, rfl⟩, ?_⟩
    rw [hg, ← hx]
    exact chart_illumination G hG o (fiber π K p) C
      (fun _ => Iff.rfl) hspan hvx
  constructor
  · intro δ hδ
    obtain ⟨D, _, hi, S, hsub, hc, hu, hw⟩ :=
      small_chart_cover hdim g hC hδ
    apply extend_relative π ι hc hu _ hw
    intro z hz
    obtain ⟨u, hum, hui⟩ := hrel D hi z hz
    exact ⟨u, hsub hum, hui⟩
  · obtain ⟨D, hc, hi, _⟩ := small_chart_cover hdim g hC zero_lt_one
    have hc' : (D.image g).card ≤ 7 :=
      Finset.card_image_le.trans (hc.trans (by decide))
    exact ambient_of_short_relative π ι hK ho hc' (hrel D hi)

private lemma positive_fiber_data {n : ℕ} (hn : 1 ≤ n)
    (π : Euc (n + 3) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
    {K : Set (Euc (n + 3))} (hK : IsConvexBody K)
    (hB : IsConvexBody (π '' K)) (hpoly : IsPolytope (π '' K))
    (hfull : ∀ p ∈ vertSet (π '' K), HasFullFiber π K p → HasFiberOrthantTransversal π K p) :
    ∃ ι : Euc 3 ≃ₗᵢ[ℝ] LinearMap.ker π,
      ∀ p ∈ vertSet (π '' K), 0 < fiberDim π K p →
        (∀ δ : ℝ, 0 < δ → ∃ D : Finset (Euc 3),
          HasRelUnitIllum π ι K p D ∧ R_const - δ ≤ centeredInradius D) ∧
        ((∀ W : Finset (Euc (n + 3)), IlluminatesSet K W (fiber π K p) →
          8 ≤ W.card) →
          IsBoxFiber π ι K p ∧
          ∀ x ∈ vertSet (fiber π K p), ∀ y ∈ vertSet (fiber π K p),
            x ≠ y → ¬ AreCompatible K x y) := by
  obtain ⟨ι⟩ := kernel_coordinates π hπ
  refine ⟨ι, ?_⟩
  intro p hp hd
  by_cases h : HasFullFiber π K p
  · obtain ⟨κ, f, o, ho, hF⟩ := hfull p hp h
    exact ⟨full_relative_lists π ι κ ho hF,
      full_rigidity hn π hπ ι κ hK ho hF⟩
  · obtain ⟨o, ho, _⟩ := exists_vertex_inward_lift hn π hπ hK hB hpoly hp
    obtain ⟨hlist, W, hw, hi⟩ := lower_dimensional_lists π hπ ι hK ho hd h
    refine ⟨hlist, ?_⟩
    intro hmin
    have hc := hmin W hi
    omega

private lemma tilt_budget {n : ℕ} (hn : 1 ≤ n)
    (π : Euc (n + 3) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
    (K : Set (Euc (n + 3))) (hK : IsConvexBody K)
    (hB_body : IsConvexBody (π '' K)) (hB_poly : IsPolytope (π '' K))
    (hfull : ∀ p ∈ vertSet (π '' K), HasFullFiber π K p → HasFiberOrthantTransversal π K p)
    (β : ℝ) (hβ : Real.arcsin R_const < β) (hβπ : β < Real.pi / 2)
    (hseq : sequenceCondition π K β)
    (P S : Set (vertSet (π '' K)))
    (hP : ∀ p : vertSet (π '' K), p ∈ P ↔ fiberDim π K p.1 = 0)
    (hS : S ⊆ P)
    (L : vertSet (π '' K) → Finset (Euc 3))
    (hsize : ∀ p ∈ P, (L p).card + credit S p ≤ 7)
    (hunit : ∀ p ∈ P, ∀ u ∈ L p, ‖u‖ = 1)
    (hedge : ∀ p ∈ P, ∀ q ∈ P, (polytopeGraph (π '' K)).Adj p q →
      Real.sin β < centeredInradius (L p ∪ L q)) :
    illuminationNumber K + S.ncard ≤ 8 * (vertSet (π '' K)).ncard ∧
    (P.ncard = 0 → illuminationNumber K = 8 * (vertSet (π '' K)).ncard →
      ∃ ι : Euc 3 ≃ₗᵢ[ℝ] LinearMap.ker π,
        (∀ p ∈ vertSet (π '' K), IsBoxFiber π ι K p) ∧
        (∀ p ∈ vertSet (π '' K), ∀ x ∈ vertSet (fiber π K p),
          ∀ y ∈ vertSet (fiber π K p), x ≠ y → ¬ AreCompatible K x y)) := by
  obtain ⟨ι, hlocal⟩ := positive_fiber_data hn π hπ hK hB_body hB_poly hfull
  have hpos (p : vertSet (π '' K)) (hp : p ∉ P) : 0 < fiberDim π K p.1 :=
    Nat.pos_of_ne_zero fun he => hp ((hP p).mpr he)
  have bound (T : Set (vertSet (π '' K)))
      (hshort : ∀ p ∈ P, p ∈ T → p ∈ S)
      (homit : ∀ p ∈ T, p ∉ P →
        (∃ W : Finset (Euc (n + 3)), W.card ≤ 7 ∧
          IlluminatesSet K W (fiber π K p.1)) ∧
        ∀ q, p ≠ q → q ∉ P ∧ q ∉ T) :
      illuminationNumber K + T.ncard ≤ 8 * (vertSet (π '' K)).ncard := by
    let A := {p : vertSet (π '' K) | p ∉ P ∧ p ∉ T}
    have hPA : ∀ p ∈ P, p ∉ A := fun _ hp ha => ha.1 hp
    have hex : ∀ p ∉ P, p ∉ A → ∀ q, p ≠ q → q ∈ A := by
      intro p hp ha
      have ht : p ∈ T := by
        by_contra ht
        exact ha ⟨hp, ht⟩
      exact (homit p ht hp).2
    apply run_tilts hn π hπ ι hK hB_body hB_poly hβ hβπ hseq P A T hP
      hPA hex L hunit hedge
    intro p
    by_cases hp : p ∈ P
    · obtain ⟨w, hw⟩ := fixed_point_light hn π hπ hK hB_body hB_poly
        p.property ((hP p).mp hp)
      refine ⟨{w}, fun _ => L p, ?_, ?_, fun _ _ => rfl, ?_⟩
      · intro j
        have hc : credit T p ≤ credit S p := by
          unfold credit
          by_cases ht : p ∈ T
          · rw [if_pos ht, if_pos (hshort p hp ht)]
          · rw [if_neg ht]
            exact Nat.zero_le _
        change ({w} : Finset (Euc (n + 3))).card + (L p).card + credit T p ≤ 8
        rw [Finset.card_singleton]
        have hs := hsize p hp
        omega
      · intro _ z hz
        exact ⟨w, Finset.mem_singleton_self _, hw z hz⟩
      · intro ha
        exact False.elim (hPA p hp ha)
    by_cases ht : p ∈ T
    · obtain ⟨W, hc, hw⟩ := (homit p ht hp).1
      refine ⟨W, fun _ => ∅, ?_, fun _ => hw, ?_, ?_⟩
      · intro j
        simp only [Finset.card_empty, credit, if_pos ht]
        omega
      · intro h
        exact False.elim (hp h)
      · intro ha
        exact False.elim (ha.2 ht)
    · have ha : p ∈ A := ⟨hp, ht⟩
      choose D hd hr using fun j =>
        (hlocal p.1 p.property (hpos p hp)).1 (tolerance j) (tolerance_pos j)
      refine ⟨∅, D, ?_, fun h => False.elim (h ha),
        fun h => False.elim (hp h), fun _ j => ⟨hd j, hr j⟩⟩
      intro j
      simp [credit, ht, (hd j).1]
  refine ⟨bound S (fun _ _ h => h) ?_, ?_⟩
  · intro p hp hnp
    exact False.elim (hnp (hS hp))
  · intro hzero heq
    have hV : (vertSet (π '' K)).Finite := hB_poly.extremePoints_finite
    letI : Fintype (vertSet (π '' K)) := hV.fintype
    have hnone (p : vertSet (π '' K)) : p ∉ P := by
      have hz := hzero
      rw [Set.ncard_eq_toFinset_card P (Set.toFinite P), Finset.card_eq_zero] at hz
      intro hp
      have hm : p ∈ (Set.toFinite P).toFinset := by simpa using hp
      rw [hz] at hm
      exact Finset.notMem_empty _ hm
    have hrig (p : vertSet (π '' K)) :
        IsBoxFiber π ι K p.1 ∧
        ∀ x ∈ vertSet (fiber π K p.1), ∀ y ∈ vertSet (fiber π K p.1),
          x ≠ y → ¬ AreCompatible K x y := by
      apply (hlocal p.1 p.property (hpos p (hnone p))).2
      intro W hw
      by_contra! hc
      have hb := bound {p} (fun q hq => False.elim (hnone q hq)) (by
        intro q hq _
        have hqp := Set.mem_singleton_iff.mp hq
        subst q
        refine ⟨⟨W, by omega, hw⟩, ?_⟩
        intro v hv
        exact ⟨hnone v, fun hm => hv (Set.mem_singleton_iff.mp hm).symm⟩)
      rw [Set.ncard_singleton] at hb
      omega
    exact ⟨ι, fun p hp => (hrig ⟨p, hp⟩).1, fun p hp => (hrig ⟨p, hp⟩).2⟩

private lemma eight_bound {n : ℕ} (hn : 1 ≤ n)
    (π : Euc (n + 3) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
    (K : Set (Euc (n + 3))) (hK : IsConvexBody K)
    (hB_body : IsConvexBody (π '' K)) (hB_poly : IsPolytope (π '' K))
    (hv : (vertSet (π '' K)).ncard ≤ 2 ^ n)
    (hfull : ∀ p ∈ vertSet (π '' K), HasFullFiber π K p → HasFiberOrthantTransversal π K p)
    (β : ℝ) (hβ : Real.arcsin R_const < β) (hβπ : β < Real.pi / 2)
    (hseq : sequenceCondition π K β)
    (P : Set (vertSet (π '' K)))
    (hP : ∀ p : vertSet (π '' K), p ∈ P ↔ fiberDim π K p.1 = 0)
    (L : Fin 8 → Finset (Euc 3))
    (hL : ∀ i, (L i).card = 7 ∧ ∀ u ∈ L i, ‖u‖ = 1)
    (hg : ∀ i j, i ≠ j → Real.sin β < centeredInradius (L i ∪ L j))
    (hcol : ((polytopeGraph (π '' K)).induce P).Colorable 8) :
    illuminationNumber K ≤ 2 ^ (n + 3) := by
  obtain ⟨c, hc⟩ := color_extension hcol
  have hsize : ∀ p ∈ P, (L (c p)).card +
      credit (∅ : Set (vertSet (π '' K))) p ≤ 7 := by
    intro p _
    simp [credit, (hL (c p)).1]
  have hu : ∀ p ∈ P, ∀ u ∈ L (c p), ‖u‖ = 1 :=
    fun p _ => (hL (c p)).2
  have he : ∀ p ∈ P, ∀ q ∈ P, (polytopeGraph (π '' K)).Adj p q →
      Real.sin β < centeredInradius (L (c p) ∪ L (c q)) :=
    fun p hp q hq hpq => hg _ _ (hc p hp q hq hpq)
  have hb := (tilt_budget hn π hπ K hK hB_body hB_poly hfull β hβ hβπ hseq
    P ∅ hP (Set.empty_subset _) (fun p => L (c p)) hsize hu he).1
  rw [pow_add]
  norm_num at hb ⊢
  omega

private lemma seven_bound {n : ℕ} (hn : 1 ≤ n)
    (π : Euc (n + 3) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
    (K : Set (Euc (n + 3))) (hK : IsConvexBody K)
    (hB_body : IsConvexBody (π '' K)) (hB_poly : IsPolytope (π '' K))
    (hv : (vertSet (π '' K)).ncard ≤ 2 ^ n)
    (hfull : ∀ p ∈ vertSet (π '' K), HasFullFiber π K p → HasFiberOrthantTransversal π K p)
    (β : ℝ) (hβ : Real.arcsin R_const < β) (hβπ : β < Real.pi / 2)
    (hseq : sequenceCondition π K β)
    (P : Set (vertSet (π '' K)))
    (hP : ∀ p : vertSet (π '' K), p ∈ P ↔ fiberDim π K p.1 = 0)
    (L : Fin 7 → Finset (Euc 3))
    (hL : ∀ i : Fin 7, (L i).card = (if i.val = 6 then 6 else 7) ∧
      ∀ u ∈ L i, ‖u‖ = 1)
    (hg : ∀ i j, i ≠ j → Real.sin β < centeredInradius (L i ∪ L j))
    (hcol : ((polytopeGraph (π '' K)).induce P).Colorable 7) :
    illuminationNumber K ≤ 2 ^ (n + 3) ∧
    (illuminationNumber K = 2 ^ (n + 3) ↔ IsParallelotope K) ∧
    (1 ≤ P.ncard →
      illuminationNumber K + (P.ncard + 6) / 7 ≤ 8 * (vertSet (π '' K)).ncard) := by
  obtain ⟨c, hc⟩ := color_extension hcol
  have hV : (vertSet (π '' K)).Finite := hB_poly.extremePoints_finite
  letI : Fintype (vertSet (π '' K)) := hV.fintype
  obtain ⟨i, hi⟩ := large_color_class P (Set.toFinite P) c
  let S := {p ∈ P | c p = i}
  let e : Equiv.Perm (Fin 7) := Equiv.swap i 6
  let A := fun p => L (e (c p))
  have hS : S ⊆ P := fun _ hp => hp.1
  have hsize : ∀ p ∈ P, (A p).card + credit S p ≤ 7 := by
    intro p hp
    change (L (e (c p))).card + credit S p ≤ 7
    rw [(hL _).1, credit]
    by_cases hs : p ∈ S
    · have he : e (c p) = 6 := by
        rw [hs.2]
        simp [e]
      rw [if_pos hs, he]
      decide
    · rw [if_neg hs]
      split <;> omega
  have hu : ∀ p ∈ P, ∀ u ∈ A p, ‖u‖ = 1 :=
    fun p _ => (hL (e (c p))).2
  have he : ∀ p ∈ P, ∀ q ∈ P, (polytopeGraph (π '' K)).Adj p q →
      Real.sin β < centeredInradius (A p ∪ A q) := by
    intro p hp q hq hpq
    exact hg _ _ (e.injective.ne (hc p hp q hq hpq))
  obtain ⟨hb, hrig⟩ := tilt_budget hn π hπ K hK hB_body hB_poly hfull
    β hβ hβπ hseq P S hP hS A hsize hu he
  have hsaving : illuminationNumber K + (P.ncard + 6) / 7 ≤
      8 * (vertSet (π '' K)).ncard := by
    exact (Nat.add_le_add_left hi _).trans hb
  have hpow : 2 ^ (n + 3) = 8 * 2 ^ n := by
    rw [pow_add]
    ring
  have hle : illuminationNumber K ≤ 2 ^ (n + 3) := by omega
  refine ⟨hle, ⟨?_, ?_⟩, fun _ => hsaving⟩
  · intro heq
    have hzero : P.ncard = 0 := by omega
    have heq' : illuminationNumber K = 8 * (vertSet (π '' K)).ncard := by omega
    obtain ⟨ι, hbox, hantip⟩ := hrig hzero heq'
    have hprod := product_rigidity hn (by decide : 1 ≤ 3)
      π hπ ι hK hB_body hB_poly hbox hantip
    exact ((illuminationNumber_le_of_isAffineProductWithBox hn (by decide : 1 ≤ 3)
      hB_body hB_poly hprod).2.2 hv).2.mp heq
  · intro hpar
    exact hpar.illuminationNumber (by omega)

/-- **Theorem 10.2 (`thm:eight-colors`):** Point fibers with seven or eight colors. -/
theorem thm_eight_colors_proof :
    (∃ L : Fin 8 → Finset (Euc 3),
      (∀ i, (L i).card = 7 ∧ ∀ u ∈ L i, ‖u‖ = 1) ∧
      ∀ i j : Fin 8, i ≠ j → R_const < centeredInradius (L i ∪ L j)) ∧
    (∃ L : Fin 7 → Finset (Euc 3),
      (∀ i : Fin 7, (L i).card = (if i.val = 6 then 6 else 7) ∧ ∀ u ∈ L i, ‖u‖ = 1) ∧
      ∀ i j : Fin 7, i ≠ j → R_const < centeredInradius (L i ∪ L j)) ∧
    (∃ β_plus : ℝ, Real.arcsin R_const < β_plus ∧
      ∀ {n : ℕ} (hn : 1 ≤ n) (π : Euc (n + 3) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
        (K : Set (Euc (n + 3))) (hK : IsConvexBody K)
        (hB_body : IsConvexBody (π '' K)) (hB_poly : IsPolytope (π '' K))
        (hv : (vertSet (π '' K)).ncard ≤ 2 ^ n)
        (hfull : ∀ p ∈ vertSet (π '' K), HasFullFiber π K p → HasFiberOrthantTransversal π K p)
        (hseq : ∀ (z : ℕ → Euc (n + 3)) (z_lim : Euc (n + 3)),
          (∀ j, z j ∈ K.extremePoints ℝ ∧ π (z j) ∉ vertSet (π '' K)) →
          Tendsto z atTop (𝓝 z_lim) →
          let F := minExposedFace (π '' K) (π z_lim)
          ((∃ p ∈ vertSet (π '' K) ∩ F, 0 < fiberDim π K p) →
            limsup (fun j => capRadius π K (z j)) atTop < Real.arcsin R_const) ∧
          ((∃ p ∈ vertSet (π '' K) ∩ F, ∃ q ∈ vertSet (π '' K) ∩ F, p ≠ q) →
            (∀ p ∈ vertSet (π '' K) ∩ F, fiberDim π K p = 0) →
            limsup (fun j => capRadius π K (z j)) atTop ≤ β_plus)),
        let P_pt : Set (vertSet (π '' K)) := {p | fiberDim π K p.1 = 0}
        let G_pt := (polytopeGraph (π '' K)).induce P_pt
        let a := P_pt.ncard
        (G_pt.Colorable 8 → illuminationNumber K ≤ 2 ^ (n + 3)) ∧
        (G_pt.Colorable 7 →
          illuminationNumber K ≤ 2 ^ (n + 3) ∧
          (illuminationNumber K = 2 ^ (n + 3) ↔ IsParallelotope K) ∧
          (1 ≤ a → illuminationNumber K + (a + 6) / 7 ≤ 8 * (vertSet (π '' K)).ncard))) := by
  obtain ⟨L₈, hL₈, hg₈⟩ := eight_lists
  obtain ⟨L₇, hL₇, hg₇⟩ := seven_lists
  obtain ⟨β, hβ, hβπ, hm₈, hm₇⟩ := common_angle L₈ L₇ hg₈ hg₇
  refine ⟨⟨L₈, hL₈, hg₈⟩, ⟨L₇, hL₇, hg₇⟩, β, hβ, ?_⟩
  intro n hn π hπ K hK hB_body hB_poly hv hfull hseq
  let P : Set (vertSet (π '' K)) := {p | fiberDim π K p.1 = 0}
  have hP : ∀ p : vertSet (π '' K), p ∈ P ↔ fiberDim π K p.1 = 0 :=
    fun _ => Iff.rfl
  exact ⟨eight_bound hn π hπ K hK hB_body hB_poly hv hfull β hβ hβπ
      hseq P hP L₈ hL₈ hm₈,
    seven_bound hn π hπ K hK hB_body hB_poly hv hfull β hβ hβπ
      hseq P hP L₇ hL₇ hm₇⟩

end HadwigerChromatic.ThreeDim
