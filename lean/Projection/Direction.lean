-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Setup

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic

private lemma euc_one_eq_or_neg {x y : Euc 1} (h : ‖x‖ = ‖y‖) :
    x = y ∨ x = -y := by
  have hcoord (a : Euc 1) : ‖a‖ = |a 0| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one,
      Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]
  rw [hcoord x, hcoord y] at h
  rcases abs_eq_abs.mp h with h | h
  · left
    ext i
    rw [Subsingleton.elim i (0 : Fin 1)]
    exact h
  · right
    ext i
    rw [Subsingleton.elim i (0 : Fin 1)]
    exact h

lemma ker_unit_eq_or_neg {n : ℕ}
    {P : Euc (n+1) →ₗ[ℝ] Euc n}
    (e : Euc 1 ≃ₗᵢ[ℝ] LinearMap.ker P)
    {x y : LinearMap.ker P} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    x = y ∨ x = -y := by
  have h : ‖e.symm x‖ = ‖e.symm y‖ := by
    rw [e.symm.norm_map, e.symm.norm_map, hx, hy]
  rcases euc_one_eq_or_neg h with h | h
  · exact Or.inl (e.symm.injective h)
  · right
    apply e.symm.injective
    rw [map_neg]
    exact h

lemma exists_other_of_width_pos {n : ℕ}
    (P : Euc (n+1) →ₗ[ℝ] Euc n)
    {K : Set (Euc (n+1))} {z : Euc (n+1)}
    (hz : z ∈ K) (hw : 0 < width P K (P z)) :
    ∃ w ∈ fiber P K (P z), w ≠ z := by
  by_contra h
  have hzf : z ∈ fiber P K (P z) := ⟨hz, rfl⟩
  have hsub : fiber P K (P z) ⊆ {z} := by
    intro w hwf
    change w = z
    by_contra hne
    exact h ⟨w, hwf, hne⟩
  have heq : fiber P K (P z) = {z} :=
    Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr hzf)
  rw [width, heq, Metric.diam_singleton] at hw
  exact (lt_irrefl 0) hw

theorem vertical_sign {n : ℕ} (P : Euc (n+1) →ₗ[ℝ] Euc n) (hP : Function.Surjective P)
    {K : Set (Euc (n+1))} (hK : IsConvexBody K)
    {z : Euc (n+1)} (hz : z ∈ K) (hw : 0 < width P K (P z))
    {v : LinearMap.ker P} (hv : ‖v‖ = 1) :
    ∃ d ∈ ({v, -v} : Finset (LinearMap.ker P)),
      ∀ u ∈ restrictedNormals P K z, inner ℝ u d ≤ -1 := by
  obtain ⟨w, hwf, hwz⟩ := exists_other_of_width_pos P hz hw
  have hPw : P w = P z := hwf.2
  let a : LinearMap.ker P := ⟨w - z, by
    rw [LinearMap.mem_ker, map_sub, hPw, sub_self]⟩
  have ha : a ≠ 0 := by
    intro h
    have hzero : w - z = 0 := congrArg Subtype.val h
    exact hwz (sub_eq_zero.mp hzero)
  have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  let d : LinearMap.ker P := ‖a‖⁻¹ • a
  have hd : ‖d‖ = 1 := by
    dsimp only [d]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
      inv_mul_cancel₀ hpos.ne']
  obtain ⟨e⟩ := ker_frame (r := 1) P hP
  refine ⟨d, ?_, ?_⟩
  · rw [Finset.mem_insert, Finset.mem_singleton]
    exact ker_unit_eq_or_neg e hd hv
  · intro u hu
    rcases hu with ⟨hu, N, hN, c, hc, hrep⟩
    have hsupport : c * inner ℝ u a ≤ 0 := by
      rw [← hrep a]
      change N (w - z) ≤ 0
      rw [map_sub]
      exact sub_nonpos.mpr (hN.2.2 w hwf.1)
    have hinner : inner ℝ u a ≤ 0 := by
      exact le_of_not_gt fun ht => hsupport.not_gt (mul_pos hc ht)
    have hdir : inner ℝ u d ≤ 0 := by
      dsimp only [d]
      rw [inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hpos).le hinner
    rcases ker_unit_eq_or_neg e hu hd with h | h
    · rw [h, real_inner_self_eq_norm_sq, hd] at hdir
      norm_num at hdir
    · rw [h, inner_neg_left, real_inner_self_eq_norm_sq, hd, one_pow]

end Projection
