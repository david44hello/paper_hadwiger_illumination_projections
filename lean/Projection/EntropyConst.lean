-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.ProfileContinuity

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

theorem entropy_of_derivative {W s : ℝ → ℝ} {a T c : ℝ} (ha : a ≤ T)
    (ht : T ≤ 1) (ha0 : 0 < a) (hw : profileDomain W a)
    (hs : ContinuousOn s (Icc a T)) (hp : ∀ x ∈ Icc a T, 0 < s x)
    (hT : tailLog W T (s T) = 2*(binEntropy T+c))
    (hd : ∀ t ∈ Ioo a T, HasDerivAt (entropyCost W s) (2*log ((1-t)/t)) t) :
    tailLog W a (s a) = 2*(binEntropy a+c) := by
  rcases ha.eq_or_lt with rfl | hlt
  · exact hT
  let g (x : ℝ) := entropyCost W s x - 2*(binEntropy x+c)
  have hg : ContinuousOn g (Icc a T) :=
    (entropy_continuous ha ht hw hs hp).sub
      (continuousOn_const.mul (Real.binEntropy_continuous.continuousOn.add continuousOn_const))
  have hder : ∀ x ∈ Ioo a T, HasDerivAt g 0 x := by
    intro x hx
    have h₀ := ha0.trans hx.1
    have h₁ := hx.2.trans_le ht
    have h := (Real.differentiableAt_binEntropy h₀.ne' h₁.ne).hasDerivAt
    rw [Real.deriv_binEntropy, ← Real.log_div (sub_pos.mpr h₁).ne' h₀.ne'] at h
    have hdif := (hd x hx).sub ((h.add_const c).const_mul (2 : ℝ))
    rw [sub_self] at hdif
    exact hdif
  obtain ⟨x,_,hx⟩ := exists_hasDerivAt_eq_slope g (f' := fun _ => 0) hlt hg hder
  have he := sub_eq_zero.mp ((div_eq_zero_iff.mp hx.symm).resolve_right (sub_pos.mpr hlt).ne')
  have hz : g T = 0 := sub_eq_zero.mpr hT
  exact sub_eq_zero.mp (he.symm.trans hz)

end Projection
