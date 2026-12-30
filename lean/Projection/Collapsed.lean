-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Setup

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic

lemma collapsed_fiber_eq {n : ℕ} (P : Euc (n+1) →ₗ[ℝ] Euc n)
    {K : Set (Euc (n+1))} (hK : IsConvexBody K)
    {p : Euc n} (hw : ¬ 0 < width P K p)
    {x y : Euc (n+1)} (hx : x ∈ fiber P K p) (hy : y ∈ fiber P K p) :
    x = y := by
  have hF : IsCompact (fiber P K p) := by
    unfold fiber
    exact hK.isCompact.inter_right
      (isClosed_singleton.preimage P.continuous_of_finiteDimensional)
  have hd : dist x y ≤ width P K p :=
    Metric.dist_le_diam_of_mem hF.isBounded hx hy
  exact dist_eq_zero.mp (le_antisymm (hd.trans (le_of_not_gt hw)) dist_nonneg)

theorem collapsed_extreme {n : ℕ} (P : Euc (n+1) →ₗ[ℝ] Euc n) (hP : Function.Surjective P)
    {K : Set (Euc (n+1))} (hK : IsConvexBody K)
    {z : Euc (n+1)} (hz : z ∈ K.extremePoints ℝ) (hw : ¬ 0 < width P K (P z)) :
    P z ∈ vertSet (P '' K) := by
  refine ⟨⟨z, hz.1, rfl⟩, ?_⟩
  first
  | rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hseg
  | rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hseg
  rcases hseg with ⟨a, b, ha, hb, hab, he⟩
  have hf : a • x + b • y ∈ fiber P K (P z) := by
    refine ⟨hK.convex hx hy ha.le hb.le hab, ?_⟩
    change P (a • x + b • y) = P z
    rw [map_add, map_smul, map_smul]
    exact he
  have hz' : z ∈ fiber P K (P z) := ⟨hz.1, rfl⟩
  have heq : a • x + b • y = z :=
    collapsed_fiber_eq P hK hw hf hz'
  have hs : z ∈ openSegment ℝ x y :=
    ⟨a, b, ha, hb, hab, heq⟩
  have hext := hz.2
  first
  | exact congrArg P (@hext x hx y hy hs)
  | exact congrArg P (@hext x y hx hy hs)

theorem collapsed_light {n : ℕ} (P : Euc (n+1) →ₗ[ℝ] Euc n) (hP : Function.Surjective P)
    {K : Set (Euc (n+1))} (hK : IsConvexBody K)
    {p : Euc n} (hp : p ∈ vertSet (P '' K)) (hw : ¬ 0 < width P K p) :
    ∃ u, ∀ z ∈ fiber P K p, Illuminates K u z := by
  letI : Nontrivial (Euc (n+1)) := by
    refine ⟨⟨WithLp.toLp 2 (fun _ : Fin (n+1) => (1 : ℝ)), 0, ?_⟩⟩
    intro heq
    have h : (1 : ℝ) = 0 :=
      congrArg (fun v : Euc (n+1) => v 0) heq
    exact one_ne_zero h
  obtain ⟨x, hx, hpx⟩ := hp.1
  have hxf : x ∈ fiber P K p := ⟨hx, hpx⟩
  have hsub : fiber P K p ⊆ K := fun _ ht => ht.1
  obtain ⟨U, hU⟩ := exists_finset_illuminates_subset hK hsub
  obtain ⟨u, _, hu⟩ := hU x hxf
  refine ⟨u, ?_⟩
  intro z hz
  rw [collapsed_fiber_eq P hK hw hz hxf]
  exact hu

end Projection
