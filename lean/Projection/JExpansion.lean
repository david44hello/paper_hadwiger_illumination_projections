-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Rate

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private lemma jD_pos {x : ℝ} (hx : 100 ≤ x) : 0 < D x := by
  have he : Real.exp 1 < 2 * x := by
    linarith [Real.exp_one_lt_d9]
  have hl := Real.log_lt_log (Real.exp_pos 1) he
  rw [Real.log_exp] at hl
  unfold D
  linarith

private lemma jD_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt D (1 / x) x := by
  have h : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
    simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)
  have hd := (h.log (show 2 * x ≠ 0 by positivity)).sub_const (1 : ℝ)
  have he : (2 : ℝ) / (2 * x) = 1 / x := by
    field_simp
    <;> ring
  rw [he] at hd
  exact hd

private lemma jIntegral_deriv {U x : ℝ} (hU : 100 ≤ U) (hx : U ≤ x) :
    HasDerivAt (J U) ((D x)⁻¹) x := by
  have hc : ∀ y : ℝ, 100 ≤ y → ContinuousAt (fun t => (D t)⁻¹) y := by
    intro y hy
    exact (jD_deriv (show 0 < y by linarith)).continuousAt.inv₀ (jD_pos hy).ne'
  have hi : IntervalIntegrable (fun t => (D t)⁻¹) volume U x := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx]
    intro y hy
    exact (hc y (hU.trans hy.1)).continuousWithinAt
  have hm : Measurable (fun t : ℝ => (D t)⁻¹) := by
    unfold D
    fun_prop
  unfold J
  refine intervalIntegral.integral_hasDerivAt_right hi ?_ (hc x (hU.trans hx))
  first
  | exact ⟨Set.univ, Filter.univ_mem, hm.aestronglyMeasurable⟩
  | exact hm.stronglyMeasurable.stronglyMeasurableAtFilter
  | exact hm.stronglyMeasurableAtFilter

private def jScale (n : ℕ) (x : ℝ) : ℝ :=
  x / D x ^ n

private lemma jScale_deriv (n : ℕ) {x : ℝ} (hx : 0 < x) (hd : 0 < D x) :
    HasDerivAt (jScale n) ((1 - (n : ℝ) / D x) / D x ^ n) x := by
  have h := (hasDerivAt_id' x).div ((jD_deriv hx).pow n) (pow_ne_zero n hd.ne')
  convert h using 1 <;> try rfl
  cases n with
  | zero => simp
  | succ m =>
    simp [pow_succ]
    field_simp
    <;> ring

private lemma jTerm_deriv (j : ℕ) {x : ℝ} (hx : 0 < x) (hd : 0 < D x) :
    HasDerivAt (fun y => (Nat.factorial j : ℝ) * jScale (j+1) y)
      ((Nat.factorial j : ℝ) / D x ^ (j+1) -
        (Nat.factorial (j+1) : ℝ) / D x ^ (j+2)) x := by
  convert (jScale_deriv (j+1) hx hd).const_mul (Nat.factorial j : ℝ) using 1
    <;> try rfl
  rw [Nat.factorial_succ, pow_succ (D x) (j+1)]
  push_cast
  field_simp
  <;> ring

private def jSeries (k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k+1), (Nat.factorial j : ℝ) * jScale (j+1) x

private lemma jSeries_eq (k : ℕ) (x : ℝ) :
    jSeries k x = x * ∑ j ∈ Finset.range (k+1),
      (Nat.factorial j : ℝ) / D x ^ (j+1) := by
  unfold jSeries
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j hj
  unfold jScale
  ring

private lemma jSeries_deriv (k : ℕ) {x : ℝ} (hx : 0 < x) (hd : 0 < D x) :
    HasDerivAt (jSeries k)
      (1 / D x - (Nat.factorial (k+1) : ℝ) / D x ^ (k+2)) x := by
  induction k with
  | zero =>
    have hs : jSeries 0 = fun y => jScale 1 y := by
      funext y
      simp [jSeries]
    rw [hs]
    simpa using jTerm_deriv 0 hx hd
  | succ k ih =>
    have hs : jSeries (k+1) =
        fun y => jSeries k y + (Nat.factorial (k+1) : ℝ) * jScale (k+2) y := by
      funext y
      unfold jSeries
      rw [Finset.sum_range_succ]
    change HasDerivAt (jSeries (k+1))
      (1 / D x - (Nat.factorial ((k+1)+1) : ℝ) / D x ^ ((k+1)+2)) x
    rw [hs]
    convert ih.add (jTerm_deriv (k+1) hx hd) using 1 <;> try rfl
    ring

private def jError (U : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  correction U x - jSeries k x

private lemma jError_deriv {U x : ℝ} (hU : 100 ≤ U) (hx : U ≤ x) (k : ℕ) :
    HasDerivAt (jError U k)
      ((Nat.factorial (k+1) : ℝ) / D x ^ (k+2) - 1 / (x * D x)) x := by
  have hp : 0 < x := by linarith
  have hd := jD_pos (hU.trans hx)
  have h := ((jIntegral_deriv hU hx).sub ((jD_deriv hp).log hd.ne')).sub
    (jSeries_deriv k hp hd)
  convert h using 1 <;> try rfl
  field_simp
  <;> ring

private lemma jMono {a : ℝ} {f : ℝ → ℝ}
    (h : ∀ x : ℝ, a ≤ x → ∃ u : ℝ, HasDerivAt f u x ∧ 0 ≤ u) :
    ∀ x : ℝ, a ≤ x → f a ≤ f x := by
  have hm : MonotoneOn f (Ici a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici a) ?_ ?_ ?_
    · intro x hx
      obtain ⟨u, hu, _⟩ := h x hx
      exact hu.continuousAt.continuousWithinAt
    · intro x hx
      obtain ⟨u, hu, _⟩ := h x (interior_subset hx)
      exact hu.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨u, hu, hnonneg⟩ := h x (interior_subset hx)
      rw [hu.deriv]
      exact hnonneg
  intro x hx
  exact hm (show a ∈ Ici a from le_rfl) hx hx

private lemma jComparison {a C : ℝ} {s f : ℝ → ℝ}
    (ha : 0 < s a) (hC : 0 < C)
    (hs : ∀ x : ℝ, a ≤ x → s a ≤ s x)
    (h : ∀ x : ℝ, a ≤ x → ∃ u v : ℝ,
      HasDerivAt s u x ∧ HasDerivAt f v x ∧ |v| ≤ C * u) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, a ≤ x → |f x| ≤ M * s x := by
  have hplus : ∀ x : ℝ, a ≤ x → C * s a + f a ≤ C * s x + f x := by
    apply jMono (a := a) (f := fun x => C * s x + f x)
    intro x hx
    obtain ⟨u, v, hu, hv, huv⟩ := h x hx
    refine ⟨_, (hu.const_mul C).add hv, ?_⟩
    linarith [(abs_le.mp huv).1]
  have hminus : ∀ x : ℝ, a ≤ x → C * s a - f a ≤ C * s x - f x := by
    apply jMono (a := a) (f := fun x => C * s x - f x)
    intro x hx
    obtain ⟨u, v, hu, hv, huv⟩ := h x hx
    refine ⟨_, (hu.const_mul C).sub hv, ?_⟩
    linarith [(abs_le.mp huv).2]
  refine ⟨C + |f a| / s a, by positivity, ?_⟩
  intro x hx
  have hb : |f a| ≤ |f a| / s a * s x := by
    calc
      |f a| = |f a| / s a * s a := (div_mul_cancel₀ _ ha.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hs x hx) (by positivity)
  have hca : 0 ≤ C * s a := by positivity
  rw [add_mul, abs_le]
  constructor <;>
    linarith [hplus x hx, hminus x hx, le_abs_self (f a), neg_le_abs (f a)]

private lemma jScale_slope (n : ℕ) {x : ℝ} (hx : 0 < x) (hd : 0 < D x)
    (hn : 2 * (n : ℝ) ≤ D x) :
    ∃ u : ℝ, HasDerivAt (jScale n) u x ∧ (1 / 2 : ℝ) / D x ^ n ≤ u := by
  refine ⟨_, jScale_deriv n hx hd, ?_⟩
  apply div_le_div_of_nonneg_right _ (by positivity)
  have ht : (n : ℝ) / D x ≤ 1 / 2 := by
    apply (div_le_iff₀ hd).mpr
    linarith
  linarith

private lemma jSlope_bound {A b d x u : ℝ} {n : ℕ}
    (hA : 0 ≤ A) (hb : 0 < b) (hx : 0 < x) (hd : 1 ≤ d)
    (hbx : b ≤ x / d ^ n) (hu : (1 / 2 : ℝ) / d ^ n ≤ u) :
    |A / d ^ n - 1 / (x * d)| ≤ (2 * (A + 1 / b)) * u := by
  have hd' : 0 < d := by linarith
  have hbd : b * d ^ n ≤ x := (le_div_iff₀ (by positivity)).mp hbx
  have hsmall : 1 / (x * d) ≤ (1 / b) / d ^ n := by
    calc
      1 / (x * d) ≤ 1 / (b * d ^ n) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact hbd.trans (le_mul_of_one_le_right hx.le hd)
      _ = (1 / b) / d ^ n := by rw [div_div]
  have h₁ : 0 ≤ A / d ^ n := by positivity
  have h₂ : 0 ≤ 1 / (x * d) := by positivity
  calc
    |A / d ^ n - 1 / (x * d)| ≤ A / d ^ n + (1 / b) / d ^ n := by
      rw [abs_le]
      constructor <;> linarith
    _ = (2 * (A + 1 / b)) * ((1 / 2 : ℝ) / d ^ n) := by ring
    _ ≤ (2 * (A + 1 / b)) * u :=
      mul_le_mul_of_nonneg_left hu (by positivity)

private lemma jScale_bound (n : ℕ) {x : ℝ} (hx : 1 < x) (hd : 1 ≤ D x) :
    jScale n x ≤ (2 : ℝ) ^ n * (x / Real.log x ^ n) := by
  have hx' : 0 < x := by linarith
  have hd' : 0 < D x := by linarith
  have hl : 0 < Real.log x := Real.log_pos hx
  have ht : Real.log x ≤ Real.log (2 * x) :=
    Real.log_le_log hx' (by linarith)
  have hlog : Real.log x ≤ 2 * D x := by
    unfold D at hd ⊢
    linarith
  have hp := pow_le_pow_left₀ hl.le hlog n
  rw [mul_pow] at hp
  unfold jScale
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    x * Real.log x ^ n ≤ x * ((2 : ℝ) ^ n * D x ^ n) :=
      mul_le_mul_of_nonneg_left hp hx'.le
    _ = (2 : ℝ) ^ n * x * D x ^ n := by ring

theorem log_integral_expansion (U : ℝ) (hU : 100 ≤ U) (k : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ L : ℝ in atTop,
      |correction U L - L * ∑ j ∈ Finset.range (k+1),
        (Nat.factorial j : ℝ) / (D L)^(j+1)| ≤ M * (L / (Real.log L)^(k+2)) := by
  let n : ℕ := k + 2
  let a : ℝ := max U (Real.exp (2 * (n : ℝ) + 1))
  have ha : U ≤ a := le_max_left _ _
  have hn : (2 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show 2 ≤ n by unfold n; omega)
  have hx1 : ∀ x : ℝ, a ≤ x → 1 < x := by
    intro x hx
    linarith
  have hlarge : ∀ x : ℝ, a ≤ x → 2 * (n : ℝ) ≤ D x := by
    intro x hx
    have he : Real.exp (2 * (n : ℝ) + 1) ≤ x :=
      le_trans (le_max_right _ _) hx
    have he' : Real.exp (2 * (n : ℝ) + 1) ≤ 2 * x := by
      linarith [hx1 x hx]
    have hl := Real.log_le_log (Real.exp_pos _) he'
    rw [Real.log_exp] at hl
    unfold D
    linarith
  have hd1 : ∀ x : ℝ, a ≤ x → 1 ≤ D x := by
    intro x hx
    linarith [hlarge x hx]
  have hscale : ∀ x : ℝ, a ≤ x →
      ∃ u : ℝ, HasDerivAt (jScale n) u x ∧ (1 / 2 : ℝ) / D x ^ n ≤ u := by
    intro x hx
    exact jScale_slope n (by linarith [hx1 x hx])
      (by linarith [hd1 x hx]) (hlarge x hx)
  have hmono : ∀ x : ℝ, a ≤ x → jScale n a ≤ jScale n x := by
    apply jMono
    intro x hx
    obtain ⟨u, hu, hlow⟩ := hscale x hx
    have hd : 0 < D x := by linarith [hd1 x hx]
    exact ⟨u, hu, le_trans (by positivity) hlow⟩
  let A : ℝ := (Nat.factorial (k+1) : ℝ)
  let b : ℝ := jScale n a
  have hA : 0 ≤ A := by
    unfold A
    positivity
  have hb : 0 < b := by
    have ha' : 0 < a := by linarith
    have hd : 0 < D a := by linarith [hd1 a le_rfl]
    unfold b jScale
    positivity
  let C : ℝ := 2 * (A + 1 / b)
  have hC : 0 < C := by
    unfold C
    positivity
  have hbound : ∀ x : ℝ, a ≤ x → ∃ u v : ℝ,
      HasDerivAt (jScale n) u x ∧ HasDerivAt (jError U k) v x ∧
        |v| ≤ C * u := by
    intro x hx
    obtain ⟨u, hu, hlow⟩ := hscale x hx
    refine ⟨u, _, hu, jError_deriv hU (ha.trans hx) k, ?_⟩
    have hp : 0 < x := by linarith [hx1 x hx]
    have hbx : b ≤ x / D x ^ n := hmono x hx
    exact jSlope_bound hA hb hp (hd1 x hx) hbx hlow
  obtain ⟨M, hM, hM'⟩ := jComparison (a := a) (s := jScale n)
    (f := jError U k) hb hC hmono hbound
  refine ⟨M * (2 : ℝ) ^ n, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop a] with L hL
  rw [← jSeries_eq k L]
  calc
    |jError U k L| ≤ M * jScale n L := hM' L hL
    _ ≤ M * ((2 : ℝ) ^ n * (L / Real.log L ^ n)) :=
      mul_le_mul_of_nonneg_left (jScale_bound n (hx1 L hL) (hd1 L hL)) hM.le
    _ = M * (2 : ℝ) ^ n * (L / Real.log L ^ (k+2)) :=
      (mul_assoc _ _ _).symm

end Projection
