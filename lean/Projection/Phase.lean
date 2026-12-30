-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Peak
public import Projection.Root
public import Projection.ValueBounds
public import Projection.UniformTest
public import Projection.CombineTest
public import Projection.Taper

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

theorem base_strict : StrictMono base := by
  intro x y h
  exact sub_lt_sub_left (exp_lt_exp.mpr (by linarith : -2*y < -2*x)) 1

theorem value_lower {c b : ℝ} (hb : 0 < b) : base b ≤ value c b := by
  rw [value, if_neg hb.ne']
  apply le_csInf
  · exact ⟨_, _, unitInterval_prob, rfl⟩
  · rintro _ ⟨μ, hμ, rfl⟩
    exact base_le_testValue hb hμ

theorem value_pos {c b : ℝ} (hb : 0 < b) : 0 < value c b := by
  have h : base 0 = 0 := by simp [base]
  exact (h ▸ base_strict hb : 0 < base b).trans_le (value_lower hb)

/-- The variational value equals the unrestricted rate exactly when that
rate reaches the highest restricted payoff under uniform measure. -/
theorem phase_criterion {c b : ℝ} (hc : 0 ≤ c) (hb : 0 < b) :
    (peak c ≤ base b → value c b = base b) ∧
    (base b < peak c → base b < value c b) := by
  constructor
  · intro h
    exact le_antisymm
      ((value_le_testValue hb unitInterval_prob).trans (uniform_test_upper hc hb h))
      (value_lower hb)
  · intro h
    obtain ⟨t, ht, he, _⟩ := curve_maximum hc
    rw [he] at h
    obtain ⟨z, hz, hgain⟩ := near_peak_test hc ht h
    exact separated_value hb hz hgain fun _ hμ _ hv => admissible_reward_le hμ hv

/-- The solution R of the scalar equation in Theorem 1.10 is strictly
decreasing and satisfies the terminal matching identity at the unique maximum. -/
theorem backward_terminal {c : ℝ} (hc : 0 ≤ c) :
    ∃ (T : ℝ) (R : ℝ → ℝ), T ∈ Ioo (0 : ℝ) (1/2) ∧
      peak c = curve c T ∧
      (∀ t ∈ Icc (0 : ℝ) (1/2), t ≠ T → curve c t < curve c T) ∧
      StrictAntiOn R (Ioo (0 : ℝ) (1/2)) ∧
      (∀ t ∈ Ioo (0 : ℝ) (1/2), ∀ u : ℝ, u = R t ↔
         1 < u ∧ u - 1 - log u = 2 * log ((1-t)/t)) ∧
      R T = exp (budget c T) := by
  obtain ⟨T, hT, hp, hmax, hstationary⟩ := curve_maximum hc
  let R := fun t => if h : t ∈ Ioo (0 : ℝ) (1/2) then
    Classical.choose (root_unique h).exists else 1
  have spec (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) (1/2)) :
      1 < R t ∧ R t - 1 - log (R t) = 2 * log ((1-t)/t) := by
    simp only [R, dif_pos ht]
    exact Classical.choose_spec (root_unique ht).exists
  refine ⟨T, R, hT, hp, hmax, ?_, ?_, ?_⟩
  · intro u hu v hv huv
    exact root_strict hu hv huv (spec u hu).1 (spec v hv).1 (spec u hu).2 (spec v hv).2
  · intro t ht u
    exact ⟨fun e => e.symm ▸ spec t ht, fun h => (root_unique ht).unique h (spec t ht)⟩
  · apply (root_unique hT).unique (spec T hT)
    refine ⟨Real.one_lt_exp_iff.mpr ?_, by rw [log_exp, hstationary]⟩
    have h₀ := hT.1
    have h₁ : T < 1 := by linarith [hT.2]
    exact div_pos (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg
      (binEntropy_pos h₀ h₁) hc)) (sub_pos.mpr h₁)

end Projection
