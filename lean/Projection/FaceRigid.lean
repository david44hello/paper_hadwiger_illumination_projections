-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.LargeFaces
public import Projection.ExtraLights

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic
variable {n r p : ℕ}

private lemma face_surjective
    (P : Euc (n+r) →ₗ[ℝ] Euc n) (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P) :
    Function.Surjective P := by
  have hk : Module.finrank ℝ (LinearMap.ker P) = r := by
    rw [← ι.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
  have hd := P.finrank_range_add_finrank_ker
  rw [hk, finrank_euclideanSpace_fin] at hd
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_euclideanSpace_fin]
  exact Nat.add_right_cancel hd

private lemma face_vertex_nonempty {B : Set (Euc n)}
    (hB : IsConvexBody B) (hp : IsPolytope B) :
    (vertSet B).Nonempty := by
  by_contra h
  have he : B.extremePoints ℝ = ∅ :=
    Set.not_nonempty_iff_eq_empty.mp h
  have hh := hp.convexHull_extremePoints
  rw [he, convexHull_empty] at hh
  exact hB.nonempty.ne_empty hh.symm

private lemma face_tilt_bound
    (P : Euc (n+r) →ₗ[ℝ] Euc n) (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P)
    {K : Set (Euc (n+r))} (hK : IsConvexBody K)
    {q : Euc n} {z₀ : Euc (n+r)} (hz₀ : z₀ ∈ fiber P K q)
    {L : Finset (Euc r)}
    (hu : ∀ d ∈ L, ‖d‖ = 1)
    (hl : ∀ z ∈ fiber P K q, ∃ d ∈ L, RelIlluminates (fiber P K q) (ι d) z) :
    minLights K (fiber P K q) ≤ L.card := by
  have hq : q ∈ P '' K := ⟨z₀, hz₀.1, hz₀.2⟩
  exact finite_tilt P ι hK hq hl

private lemma face_orthant_bound (hr : 0 < r)
    (P : Euc (n+r) →ₗ[ℝ] Euc n) (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P)
    {K : Set (Euc (n+r))} (hK : IsConvexBody K)
    {q : Euc n} (hf : HasFiberOrthantTransversal P K q) :
    minLights K (fiber P K q) ≤ 2^r := by
  obtain ⟨A, z₀, hz₀, hC⟩ := coordinates P ι hf
  choose v hv using open_cell_nonempty hr A
  have hne : (transversalSet v).Nonempty := by
    let s : Sign r := fun _ => false
    exact ⟨v s, Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩⟩
  have hu : ∀ d ∈ transversalSet v, ‖d‖ = 1 := by
    intro d hd
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hd
    exact (hv s).1
  have hi := hC.2.2 v ((cell_iff A v).mp hv)
  have hrel := local_from_cells P ι hz₀ rfl hC.2.1 hne hu hi
  calc
    minLights K (fiber P K q) ≤ (transversalSet v).card :=
      face_tilt_bound P ι hK hz₀ hu hrel
    _ ≤ (Finset.univ : Finset (Fin r → Bool)).card :=
      Finset.card_image_le
    _ = 2^r := by simp [Fintype.card_fun]

private lemma face_box_incompatible (hn : 1 ≤ n) (hr : 2 ≤ r)
    (P : Euc (n+r) →ₗ[ℝ] Euc n) (hP : Function.Surjective P)
    (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P)
    {K : Set (Euc (n+r))} (hK : IsConvexBody K)
    {q : Euc n} (hq : q ∈ vertSet (P '' K))
    (hbox : IsBoxFiber P ι K q)
    (hmin : 2^r ≤ minLights K (fiber P K q)) :
    ∀ x ∈ vertSet (fiber P K q), ∀ y ∈ vertSet (fiber P K q),
      x ≠ y → ¬ AreCompatible K x y := by
  intro x hx y hy hxy hc
  exact hmin.not_gt (box_saving P ι hK hbox hx hy hxy hc)

private lemma face_omission_arithmetic {a b c v : ℕ}
    (hv : 1 ≤ v) (hb : a ≤ b * (v - 1) + c) (hc : c ≤ b) :
    a ≤ b * v ∧ (a = b * v → b ≤ c) := by
  have hm : b ≤ b * v := by
    simpa using Nat.mul_le_mul_left b hv
  rw [Nat.mul_sub, Nat.mul_one] at hb
  omega

theorem from_omission (hn : 1 ≤ n) (hr : 2 ≤ r)
    (P : Euc (n+r) →ₗ[ℝ] Euc n) (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P)
    {K : Set (Euc (n+r))} (hK : IsConvexBody K)
    (hB : IsConvexBody (P '' K)) (hp : IsPolytope (P '' K))
    (hf : ∀ p ∈ vertSet (P '' K), HasFiberOrthantTransversal P K p)
    (hb : ∀ p ∈ vertSet (P '' K), illuminationNumber K ≤
      2^r * ((vertSet (P '' K)).ncard - 1) + minLights K (fiber P K p)) :
    BigConclusion (r := r) K (P '' K) := by
  have hr' : 1 ≤ r := by omega
  have hP := face_surjective P ι
  have hne := face_vertex_nonempty hB hp
  have hfin : (vertSet (P '' K)).Finite := hp.extremePoints_finite
  have hv : 1 ≤ (vertSet (P '' K)).ncard :=
    (Set.ncard_pos hfin).mpr hne
  have hlocal : ∀ q ∈ vertSet (P '' K),
      minLights K (fiber P K q) ≤ 2^r := by
    intro q hq
    exact face_orthant_bound hr' P ι hK (hf q hq)
  have hle : illuminationNumber K ≤ 2^r * (vertSet (P '' K)).ncard := by
    obtain ⟨q, hq⟩ := hne
    exact (face_omission_arithmetic hv (hb q hq) (hlocal q hq)).1
  have hrig : illuminationNumber K = 2^r * (vertSet (P '' K)).ncard →
      IsAffineProductWithBox (r := r) K (P '' K) := by
    intro he
    have hmin : ∀ q ∈ vertSet (P '' K),
        2^r ≤ minLights K (fiber P K q) := by
      intro q hq
      exact (face_omission_arithmetic hv (hb q hq) (hlocal q hq)).2 he
    have hbox : ∀ q ∈ vertSet (P '' K), IsBoxFiber P ι K q := by
      intro q hq
      exact forced_box hr P ι hK (hf q hq) (hmin q hq)
    apply product_rigidity hn hr' P hP ι hK hB hp hbox
    intro q hq
    exact face_box_incompatible hn hr P hP ι hK hq (hbox q hq) (hmin q hq)
  refine ⟨hle, hrig, ?_⟩
  intro hv'
  have hpow : 2^r * (vertSet (P '' K)).ncard ≤ 2^(n+r) := by
    rw [pow_add, Nat.mul_comm (2^n)]
    exact Nat.mul_le_mul_left _ hv'
  refine ⟨hle.trans hpow, ?_, ?_⟩
  · intro he
    have hprod := hrig (le_antisymm hle (hpow.trans he.ge))
    exact ((illuminationNumber_le_of_isAffineProductWithBox hn hr' hB hp hprod).2.2 hv').2.mp he
  · intro hpar
    exact IsParallelotope.illuminationNumber (by omega) hpar

end Projection
