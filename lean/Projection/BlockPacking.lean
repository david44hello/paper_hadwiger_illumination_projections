-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Blocks

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open Metric

private def SpherePacking {k : ℕ} (U : Finset (Eucl k)) : Prop :=
  (∀ x ∈ U, ‖x‖ = 1) ∧
    ∀ x ∈ U, ∀ y ∈ U, x ≠ y → 1 ≤ dist x y

private lemma packing_ball_ne_top {k : ℕ} (x : Eucl k) (r : ℝ) :
    volume (ball x r) ≠ ⊤ := by
  apply ne_of_lt
  apply lt_of_le_of_lt (measure_mono ball_subset_closedBall)
  exact (isCompact_closedBall x r).measure_lt_top

private lemma packing_ball_toReal {k : ℕ} [Nontrivial (Eucl k)]
    (x : Eucl k) (r : ℝ) (hr : 0 < r) :
    (volume (ball x r)).toReal =
      r ^ k * (volume (ball (0 : Eucl k) 1)).toReal := by
  rw [Measure.addHaar_ball] <;>
    simp [Eucl, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal,
      hr, hr.le, pow_nonneg hr.le]

private lemma packing_unit_ball_pos (k : ℕ) :
    0 < (volume (ball (0 : Eucl k) 1)).toReal := by
  apply ENNReal.toReal_pos
  · apply ne_of_gt
    apply IsOpen.measure_pos
    · exact isOpen_ball
    · exact ⟨0, mem_ball_self (by norm_num)⟩
  · exact packing_ball_ne_top _ _

private lemma packing_card_bound {k : ℕ} {U : Finset (Eucl k)}
    (hU : SpherePacking U) : U.card ≤ 3 ^ k := by
  by_cases hempty : U = ∅
  · simp [hempty]
  obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  have hw0 : w ≠ 0 := by
    apply norm_pos_iff.mp
    rw [hU.1 w hw]
    exact zero_lt_one
  letI : Nontrivial (Eucl k) := ⟨⟨w, 0, hw0⟩⟩
  let B : Eucl k → Set (Eucl k) := fun x => ball x (1 / 2)
  have hd : Set.PairwiseDisjoint (↑U : Set (Eucl k)) B := by
    intro x hx y hy hxy
    apply Set.disjoint_left.mpr
    intro z hzx hzy
    change dist z x < 1 / 2 at hzx
    change dist z y < 1 / 2 at hzy
    rw [dist_comm] at hzx
    have hsep := hU.2 x hx y hy hxy
    linarith [dist_triangle x z y]
  have hm : ∀ x ∈ U, MeasurableSet (B x) := by
    intro x _
    exact isOpen_ball.measurableSet
  have hsub : (⋃ x ∈ U, B x) ⊆ ball (0 : Eucl k) (3 / 2) := by
    intro z hz
    obtain ⟨x, hxz⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hx, hzx⟩ := Set.mem_iUnion.mp hxz
    change dist z x < 1 / 2 at hzx
    apply mem_ball.mpr
    have hx0 : dist x 0 = 1 := by
      rw [dist_zero_right, hU.1 x hx]
    linarith [dist_triangle z x 0]
  have heq : volume (⋃ x ∈ U, B x) = ∑ x ∈ U, volume (B x) := by
    apply measure_biUnion_finset <;> assumption
  have hsum : (∑ x ∈ U, volume (B x)).toReal =
      ∑ x ∈ U, (volume (B x)).toReal := by
    apply ENNReal.toReal_sum
    intro x _
    exact packing_ball_ne_top x _
  have hreal := ENNReal.toReal_mono
    (packing_ball_ne_top (0 : Eucl k) (3 / 2)) (measure_mono hsub)
  rw [heq, hsum, packing_ball_toReal (0 : Eucl k) (3 / 2) (by norm_num)] at hreal
  have hsmall (x : Eucl k) : (volume (B x)).toReal =
      (1 / 2 : ℝ) ^ k * (volume (ball (0 : Eucl k) 1)).toReal :=
    packing_ball_toReal x (1 / 2) (by norm_num)
  simp only [hsmall, Finset.sum_const, nsmul_eq_mul] at hreal
  have hpos : 0 < (1 / 2 : ℝ) ^ k * (volume (ball (0 : Eucl k) 1)).toReal :=
    mul_pos (by positivity) (packing_unit_ball_pos k)
  have hc : (U.card : ℝ) ≤ 3 ^ k := by
    apply le_of_mul_le_mul_right _ hpos
    calc
      _ ≤ (3 / 2 : ℝ) ^ k * (volume (ball (0 : Eucl k) 1)).toReal := hreal
      _ = (3 : ℝ) ^ k *
          ((1 / 2 : ℝ) ^ k * (volume (ball (0 : Eucl k) 1)).toReal) := by
        rw [← mul_assoc, ← mul_pow]
        norm_num
  exact_mod_cast hc

private lemma maximal_sphere_packing (k : ℕ) :
    ∃ U : Finset (Eucl k), SpherePacking U ∧
      ∀ V : Finset (Eucl k), SpherePacking V → V.card ≤ U.card := by
  let S := (Finset.range (3 ^ k + 1)).filter
    (fun n => ∃ V : Finset (Eucl k), SpherePacking V ∧ V.card = n)
  have hmem (V : Finset (Eucl k)) (hV : SpherePacking V) : V.card ∈ S := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (packing_card_bound hV)),
      V, hV, rfl⟩
  have hS : S.Nonempty := by
    exact ⟨_, hmem ∅ (by simp [SpherePacking])⟩
  obtain ⟨U, hU, hcard⟩ := (Finset.mem_filter.mp (S.max'_mem hS)).2
  refine ⟨U, hU, ?_⟩
  intro V hV
  rw [hcard]
  exact Finset.le_max' S _ (hmem V hV)

private lemma maximal_packing_covers {k : ℕ} {U : Finset (Eucl k)}
    (hU : SpherePacking U)
    (hmax : ∀ V : Finset (Eucl k), SpherePacking V → V.card ≤ U.card)
    (z : Eucl k) (hz : ‖z‖ = 1) :
    ∃ x ∈ U, dist z x < 1 := by
  by_contra hn
  have hfar : ∀ x ∈ U, 1 ≤ dist z x := by
    intro x hx
    exact le_of_not_gt (fun h => hn ⟨x, hx, h⟩)
  have hnew : z ∉ U := by
    intro hzu
    have h := hfar z hzu
    rw [dist_self] at h
    exact (not_le_of_gt zero_lt_one) h
  have hins : SpherePacking (insert z U) := by
    constructor
    · intro x hx
      rcases Finset.mem_insert.mp hx with hx | hx
      · subst x
        exact hz
      · exact hU.1 x hx
    · intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with hx | hx
      · subst x
        rcases Finset.mem_insert.mp hy with hy | hy
        · subst y
          exact (hxy rfl).elim
        · exact hfar y hy
      · rcases Finset.mem_insert.mp hy with hy | hy
        · subst y
          rw [dist_comm]
          exact hfar x hx
        · exact hU.2 x hx y hy hxy
  have hc := hmax (insert z U) hins
  rw [Finset.card_insert_of_notMem hnew] at hc
  omega

private lemma packing_inner_bound {k : ℕ} {z x : Eucl k}
    (hz : ‖z‖ = 1) (hx : ‖x‖ = 1) (hd : dist z x < 1) :
    1 ≤ 2 * ⟪z, x⟫ := by
  rw [dist_eq_norm] at hd
  have hsq := pow_le_pow_left₀ (norm_nonneg (z - x)) hd.le 2
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    hz, hx] at hsq
  linarith [real_inner_comm x z]

private lemma packing_normalize {k : ℕ} (hk : 1 ≤ k) (y : Eucl k) :
    ∃ z : Eucl k, ‖z‖ = 1 ∧ y = ‖y‖ • z := by
  by_cases hy : y = 0
  · subst y
    let e : OrthonormalBasis (Fin k) ℝ (Eucl k) :=
      EuclideanSpace.basisFun (Fin k) ℝ
    exact ⟨e ⟨0, hk⟩, e.orthonormal.1 _, by simp⟩
  · have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    refine ⟨‖y‖⁻¹ • y, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
        inv_mul_cancel₀ hpos.ne']
    · rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

theorem packed_net {k : ℕ} (hk : 1 ≤ k) :
    ∃ U : Finset (Eucl k), U.card ≤ 3^k ∧ BlockNet U 4 := by
  obtain ⟨U, hU, hmax⟩ := maximal_sphere_packing k
  refine ⟨U, packing_card_bound hU, hU.1, ?_⟩
  intro y
  obtain ⟨z, hz, hyz⟩ := packing_normalize hk y
  obtain ⟨x, hx, hd⟩ := maximal_packing_covers hU hmax z hz
  refine ⟨x, hx, ?_⟩
  have hh := packing_inner_bound hz (hU.1 x hx) hd
  have hi : ‖y‖ ≤ 2 * ⟪y, x⟫ := by
    calc
      ‖y‖ = ‖y‖ * 1 := (mul_one _).symm
      _ ≤ ‖y‖ * (2 * ⟪z, x⟫) :=
        mul_le_mul_of_nonneg_left hh (norm_nonneg y)
      _ = 2 * ⟪‖y‖ • z, x⟫ := by
        rw [real_inner_smul_left]
        ring
      _ = 2 * ⟪y, x⟫ := by rw [← hyz]
  calc
    ‖y‖ ^ 2 ≤ (2 * ⟪y, x⟫) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg y) hi 2
    _ = 4 * ⟪y, x⟫ ^ 2 := by ring

end Projection
