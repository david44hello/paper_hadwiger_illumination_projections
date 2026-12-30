-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.LargeFaces
public import Projection.BlockPacking

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic
variable {n r p : ℕ}

open Metric

private def FacePacking (U : Finset (Eucl r)) : Prop :=
  (∀ x ∈ U, ‖x‖ = 1) ∧
    ∀ x ∈ U, ∀ y ∈ U, x ≠ y → (r : ℝ)⁻¹ ≤ dist x y

private lemma face_ball_ne_top (x : Eucl r) (t : ℝ) :
    volume (ball x t) ≠ ⊤ := by
  exact ne_of_lt (lt_of_le_of_lt (measure_mono ball_subset_closedBall)
    (isCompact_closedBall x t).measure_lt_top)

private lemma face_ball_toReal [Nontrivial (Eucl r)]
    (x : Eucl r) (t : ℝ) (ht : 0 < t) :
    (volume (ball x t)).toReal =
      t ^ r * (volume (ball (0 : Eucl r) 1)).toReal := by
  have hdim : Module.finrank ℝ (Eucl r) = r := by
    simp [Eucl]
  rw [Measure.addHaar_ball] <;>
    simp [hdim, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal, ht.le, ht, pow_nonneg ht.le] <;> ring

private lemma face_unit_ball_pos (r : ℕ) :
    0 < (volume (ball (0 : Eucl r) 1)).toReal := by
  have hp : 0 < volume (ball (0 : Eucl r) 1) := by
    exact isOpen_ball.measure_pos (μ := (volume : Measure (Eucl r)))
      ⟨0, mem_ball_self zero_lt_one⟩
  exact ENNReal.toReal_pos hp.ne' (face_ball_ne_top _ _)

private lemma face_packing_card (hr : 1 ≤ r) {U : Finset (Eucl r)}
    (hU : FacePacking U) : U.card ≤ (2*r+1)^r := by
  letI : NeZero r := ⟨by omega⟩
  have hr' : (0 : ℝ) < (r : ℝ) := by
    exact_mod_cast (show 0 < r from hr)
  let δ : ℝ := (r : ℝ)⁻¹ / 2
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  have hsep : δ + δ = (r : ℝ)⁻¹ := by
    dsimp [δ]
    ring
  have hscale : 1 + δ = (2 * (r : ℝ) + 1) * δ := by
    dsimp [δ]
    field_simp <;> ring
  let B : U → Set (Eucl r) := fun x => ball x.val δ
  have hdis : Pairwise (fun x y : U => Disjoint (B x) (B y)) := by
    intro x y hxy
    refine Set.disjoint_left.mpr ?_
    intro z hx hy
    have hx' : dist z x.val < δ := mem_ball.mp hx
    have hy' : dist z y.val < δ := mem_ball.mp hy
    have hne : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
    apply not_lt_of_ge (hU.2 x.val x.property y.val y.property hne)
    calc
      dist x.val y.val ≤ dist x.val z + dist z y.val :=
        dist_triangle _ _ _
      _ < δ + δ := add_lt_add (by rwa [dist_comm]) hy'
      _ = (r : ℝ)⁻¹ := hsep
  have hsub : (⋃ x : U, B x) ⊆ ball (0 : Eucl r) (1 + δ) := by
    intro z hz
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hz
    have hx' : dist z x.val < δ := mem_ball.mp hx
    apply mem_ball.mpr
    calc
      dist z 0 ≤ dist z x.val + dist x.val 0 := dist_triangle _ _ _
      _ = dist z x.val + 1 := by
        rw [dist_zero_right, hU.1 x.val x.property]
      _ < δ + 1 := add_lt_add_left hx' _
      _ = 1 + δ := add_comm _ _
  have hmeas : ∀ x : U, MeasurableSet (B x) :=
    fun _ => isOpen_ball.measurableSet
  have hfin : ∀ x ∈ (Finset.univ : Finset U), volume (B x) ≠ ⊤ :=
    fun x _ => face_ball_ne_top x.val δ
  have hvalue (x : U) :
      (volume (B x)).toReal =
        δ ^ r * (volume (ball (0 : Eucl r) 1)).toReal :=
    face_ball_toReal x.val δ hδ
  have hsum : (volume (⋃ x : U, B x)).toReal =
      (U.card : ℝ) * (δ ^ r * (volume (ball (0 : Eucl r) 1)).toReal) := by
    rw [measure_iUnion hdis hmeas, tsum_fintype, ENNReal.toReal_sum hfin]
    simp only [hvalue, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, nsmul_eq_mul]
  have hle : (volume (⋃ x : U, B x)).toReal ≤
      (volume (ball (0 : Eucl r) (1 + δ))).toReal :=
    ENNReal.toReal_mono (face_ball_ne_top _ _) (measure_mono hsub)
  rw [hsum, face_ball_toReal (0 : Eucl r) (1 + δ) (by positivity),
    hscale, mul_pow, mul_assoc] at hle
  have hreal : (U.card : ℝ) ≤ (2 * (r : ℝ) + 1) ^ r :=
    le_of_mul_le_mul_right hle (mul_pos (pow_pos hδ r) (face_unit_ball_pos r))
  exact_mod_cast hreal

private lemma maximal_face_packing (hr : 1 ≤ r) :
    ∃ U : Finset (Eucl r), FacePacking U ∧
      ∀ V : Finset (Eucl r), FacePacking V → V.card ≤ U.card := by
  let S : Finset ℕ := (Finset.range ((2*r+1)^r + 1)).filter
    (fun m => ∃ U : Finset (Eucl r), FacePacking U ∧ U.card = m)
  have hmem (U : Finset (Eucl r)) (hU : FacePacking U) : U.card ∈ S := by
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (face_packing_card hr hU)),
        U, hU, rfl⟩
  have hne : S.Nonempty := ⟨_, hmem ∅ (by simp [FacePacking])⟩
  obtain ⟨U, hU, hcard⟩ := (Finset.mem_filter.mp (S.max'_mem hne)).2
  refine ⟨U, hU, ?_⟩
  intro V hV
  rw [hcard]
  exact Finset.le_max' S _ (hmem V hV)

private lemma maximal_face_packing_covers {U : Finset (Eucl r)}
    (hU : FacePacking U)
    (hmax : ∀ V : Finset (Eucl r), FacePacking V → V.card ≤ U.card)
    (y : Eucl r) (hy : ‖y‖ = 1) :
    ∃ z ∈ U, ‖y-z‖ ≤ (r : ℝ)⁻¹ := by
  by_contra hn
  have hdist (z : Eucl r) (hz : z ∈ U) :
      (r : ℝ)⁻¹ < dist y z := by
    rw [dist_eq_norm]
    exact lt_of_not_ge (fun h => hn ⟨z, hz, h⟩)
  have hyU : y ∉ U := by
    intro h
    have h' := hdist y h
    rw [dist_self] at h'
    exact (not_lt_of_ge (by positivity : 0 ≤ (r : ℝ)⁻¹)) h'
  have hins : FacePacking (insert y U) := by
    constructor
    · intro x hx
      rcases Finset.mem_insert.mp hx with hxy | hxU
      · rw [hxy]
        exact hy
      · exact hU.1 x hxU
    · intro x hx z hz hxz
      rcases Finset.mem_insert.mp hx with hxy | hxU
      · rcases Finset.mem_insert.mp hz with hzy | hzU
        · exact (hxz (hxy.trans hzy.symm)).elim
        · rw [hxy]
          exact (hdist z hzU).le
      · rcases Finset.mem_insert.mp hz with hzy | hzU
        · rw [hzy, dist_comm]
          exact (hdist x hxU).le
        · exact hU.2 x hxU z hzU hxz
  have hbad := hmax (insert y U) hins
  rw [Finset.card_insert_of_notMem hyU] at hbad
  omega

theorem face_net (hr : 1 ≤ r) :
    ∃ N : Finset (Eucl r), N.card ≤ (2*r+1)^r ∧ (∀ z ∈ N, ‖z‖ = 1) ∧
      ∀ y : Eucl r, ‖y‖ = 1 → ∃ z ∈ N, ‖y-z‖ ≤ (r:ℝ)⁻¹ := by
  obtain ⟨N, hN, hmax⟩ := maximal_face_packing hr
  exact ⟨N, face_packing_card hr hN, hN.1,
    maximal_face_packing_covers hN hmax⟩

end Projection
