-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Upper
public import Projection.TwoLists
public import HadwigerChromatic.ThreeDim.ClosedCap

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic
open HadwigerChromatic.ThreeDim

variable {n r k : ℕ}

private lemma cap_radius_mono
    (P : Euc (n+r) →ₗ[ℝ] Euc n)
    {K : Set (Euc (n+r))} {z : Euc (n+r)}
    {β γ : ℝ} (hβγ : β ≤ γ) (hc : HasCapRadiusBound P K z β) :
    HasCapRadiusBound P K z γ := by
  obtain ⟨hβ, c, hunit, hbound⟩ := hc
  refine ⟨hβ.trans hβγ, c, hunit, ?_⟩
  intro u hu
  exact le_trans (hbound u hu) hβγ

private lemma sqrt_three_sevenths_eq_R_const :
    Real.sqrt (3/7) = R_const := by
  unfold R_const
  first
  | rfl
  | rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3)]

theorem binary_three (hn : 1 ≤ n)
    (P : Euc (n+3) →ₗ[ℝ] Euc n) (hP : Function.Surjective P)
    {K : Set (Euc (n+3))} (hK : IsConvexBody K)
    (hB : IsAffineBinaryPolytope (P '' K))
    (hf : ∀ p ∈ vertSet (P '' K), HasFullFiber P K p → HasFiberOrthantTransversal P K p)
    {β : ℝ} (hβ : β ≤ Real.arcsin (Real.sqrt (3/7)))
    (hc : ∀ z ∈ K.extremePoints ℝ, P z ∉ vertSet (P '' K) → HasCapRadiusBound P K z β) :
    Sharp K := by
  have ht : IsBinaryCubeTower (P '' K) := by
    apply IsBinaryCubeTower.binary <;> assumption
  obtain ⟨b, hcov, hbudget⟩ := thm_closed_cap_part_d ht
  have hbase : IsConvexBody (P '' K) ∧ IsPolytope (P '' K) := by
    cases hB <;> grind only
  rw [sqrt_three_sevenths_eq_R_const] at hβ
  have hcap : ∀ z ∈ K.extremePoints ℝ, P z ∉ vertSet (P '' K) →
      HasCapRadiusBound P K z (Real.arcsin R_const) := by
    intro z hz hp
    exact cap_radius_mono P hβ (hc z hz hp)
  exact (thm_closed_cap_proof.2.2.1 hn P hP K hK hbase.1 hbase.2 hf hcov hcap).2.2
    hbudget

end Projection
