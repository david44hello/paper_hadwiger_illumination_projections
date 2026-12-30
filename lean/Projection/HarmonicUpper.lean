-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.FlagForms
public import Projection.FlagPick
public import Projection.FlagOrder
public import Projection.FlagChanges
public import Projection.FlagSmall
public import Projection.FlagCompact
public import Projection.FlagMGF
public import Projection.FlagCode
public import Projection.FlagCoeff
public import Projection.FlagHead
public import Projection.HeadSplit
public import Projection.HeadCS
public import Projection.TailCS
public import Projection.FlagSeries
public import Projection.FlagUnion
public import Projection.HarmonicBridge

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r : ℕ}

private theorem matches_ne {b : Bool} {x : ℝ} (h : Matches b x) : x ≠ 0 := by
  cases b
  · exact (show x < 0 from h).ne
  · exact (show 0 < x from h).ne'

/-- Sampling the polynomial at geometrically separated scales forces the
large terms compatible with the signs to move monotonically through the flag. -/
theorem early_flag (hr : 0 < r) {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1)
    (hs : (r:ℝ)^2 * δ < 1) (x : Eucl r) (hx : ‖x‖ = 1) (s : Sign r)
    (hm : ∀ i, Matches (s i) (flagEval δ x i)) :
    ∀ i : Fin r, i.val < (changes s).card → |x i| ≤ (r:ℝ)*δ := by
  choose j hj hmax using fun i => flag_pick hd x i (s i) (hm i)
  have ha : Antitone j := by
    intro i m h
    rcases h.eq_or_lt with h | h
    · rw [h]
    exact flag_order hd hd' hs h (matches_ne (hj i)) (matches_ne (hj m))
      (hmax i (j m)) (hmax m (j i))
  have he (i m) (h : j i = j m) : s i = s m := by
    have h₁ := hj i
    have h₂ := hj m
    rw [h] at h₁
    unfold Matches at h₁ h₂
    cases hi : s i <;> cases hm : s m <;> simp [hi,hm] at h₁ h₂ ⊢ <;> linarith
  have hc := count_changes s j ha he hr
  intro i hi
  have hlt : i < j ⟨0,hr⟩ := hi.trans_le hc
  exact earlier_small hd hd' hx hlt (hmax ⟨0,hr⟩ i)

theorem flag_realization (hr : 2 ≤ r) (b : Bool) {R : ℝ} (hR : R < single b r) :
    ∃ v, flagLimit (r := r) v ∧ Supports (Set.range v) R := by
  have aux (k : ℕ) : ∃ v : Sign r → Eucl r,
      (∀ s, ‖v s‖ = 1) ∧ Supports (Set.range v) R ∧
      ∀ s (i : Fin r), i.val < (changes s).card → |v s i| ≤ 1/((k:ℝ)+1) := by
    have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
    let δ := 1 / (((r:ℝ)^2+1) * ((k:ℝ)+1))
    have hδ : 0 < δ := by unfold δ; positivity
    have hd : δ < 1 := by unfold δ; rw [div_lt_iff₀ (by positivity)]; nlinarith
    have hs : (r:ℝ)^2 * δ < 1 := by
      unfold δ
      rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
      nlinarith
    have hle : (r:ℝ)*δ ≤ 1/((k:ℝ)+1) := by
      unfold δ
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right (show (r:ℝ) ≤ (r:ℝ)^2+1 by nlinarith)
        (show (0:ℝ) ≤ k+1 by positivity)]
    obtain ⟨A,hA⟩ := flag_forms (r := r) hδ hd
    obtain ⟨v,hv,hcov⟩ := supports_below_single (by omega) b hR A
    refine ⟨v,fun s => (hv.1 s).1,hcov,?_⟩
    intro s i hi
    have hm (m) : Matches (s m) (flagEval δ (v s) m) := by
      rw [← hA]
      exact (hv.1 s).2 m
    exact (early_flag (by omega) hδ hd hs _ (hv.1 s).1 s hm i hi).trans hle
  choose v hv hc he using aux
  exact compact_flag v hv hc he

theorem harmonic_test (hr : 2 ≤ r) {v : Sign r → Eucl r} (hv : flagLimit v) :
    ∃ y : Eucl r, ‖y‖ = 1 ∧ ∀ s, ⟪y,v s⟫ ≤ √((2+log (splitWidth r))/harmonicMass r) := by
  have hw := width_ge hr
  have hw' (s : Sign r) : 0 < phaseWeight s := by
    unfold phaseWeight runs
    exact mul_pos (by linarith) (by positivity)
  have hsum := phase_sum hr (change_code (by omega))
  have hex (s : Sign r) := (sign_mgf (coefficient s (v s))).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (coeff_var s _ (hw' s)) (by norm_num : (0:ℝ) ≤ 2)))
      (by positivity))
  obtain ⟨t,ht⟩ := sign_success (fun s => coefficient s (v s)) phaseWeight hex hsum
  have hH : 0 < harmonicMass r := Finset.sum_pos (fun i _ => by positivity)
    ⟨⟨0,by omega⟩, Finset.mem_univ _⟩
  have hnorm : ‖testVector t‖ = √(harmonicMass r) := by
    rw [← harmonic_norm t,Real.sqrt_sq (norm_nonneg _)]
  refine ⟨(√(harmonicMass r))⁻¹ • testVector t,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),hnorm,inv_mul_cancel₀
      (by positivity : √(harmonicMass r) ≠ 0)]
  intro s
  obtain ⟨h1,h2⟩ := head_tail s t (v s) (hv s).1 (hv s).2
  have hid := head_cs s t (v s) (head_harmonic hr s hw)
  have htail := tail_cs s t (v s) (hw' s) (ht s)
  have hlog := Real.log_nonneg hw
  have hb := split_cs (by positivity) (show 0 ≤ tailLength s (v s) from Real.sqrt_nonneg _)
    (show 0 ≤ 1+log (splitWidth r) by linarith) h1
  rw [show 1 + (1 + log (splitWidth r)) = 2 + log (splitWidth r) by ring] at hb
  rw [real_inner_smul_left, Real.sqrt_div (by linarith : 0 ≤ 2 + log (splitWidth r)),
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (h2.trans_le ((add_le_add hid htail).trans hb))
    (by positivity)

/-- The explicit harmonic-number upper bound in Theorem 1.6(c). -/
theorem harmonic_upper (hr : 2 ≤ r) (b : Bool) :
    single b r ≤ √((2+log (8*log (2*r)))/harmonicMass r) := by
  by_contra! h
  obtain ⟨R,hR,hR'⟩ := exists_between h
  obtain ⟨v,hv,hcover⟩ := flag_realization hr b hR'
  obtain ⟨y,hy,hsmall⟩ := harmonic_test hr hv
  obtain ⟨u,⟨s,rfl⟩,hu⟩ := hcover y hy
  exact hR.not_ge (hu.trans (hsmall s))

end Projection
