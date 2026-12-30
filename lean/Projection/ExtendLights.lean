-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.NormalList
public import Projection.FiberSpan
public import Projection.PosSimplex
public import Projection.PositiveRadius

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic
open scoped InnerProductSpace

private lemma fiber_span_le_kernel {n r : ℕ}
    (P : Euc (n+r) →ₗ[ℝ] Euc n) (K : Set (Euc (n+r))) (p : Euc n) :
    vectorSpan ℝ (fiber P K p) ≤ LinearMap.ker P := by
  unfold vectorSpan
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  have hx' : P x = p := hx.2
  have hy' : P y = p := hy.2
  change P (x - y) = 0
  rw [map_sub, hx', hy', sub_self]

private lemma finrank_comap_of_injective {r d : ℕ}
    (f : Euc r →ₗ[ℝ] Euc d) (hf : Function.Injective f)
    (V : Submodule ℝ (Euc d)) (hV : V ≤ LinearMap.range f) :
    Module.finrank ℝ (V.comap f) = Module.finrank ℝ V := by
  have hmap : (V.comap f).map f = V := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hx
    · intro x hx
      obtain ⟨y, rfl⟩ := hV hx
      exact ⟨y, hx, rfl⟩
  calc
    Module.finrank ℝ (V.comap f) =
        Module.finrank ℝ ((V.comap f).map f) :=
      ((V.comap f).equivMapOfInjective f hf).finrank_eq
    _ = Module.finrank ℝ V := by rw [hmap]

private lemma positive_on_comap {r d : ℕ}
    (f : Euc r →ₗ[ℝ] Euc d) (hf : Function.Injective f)
    (hi : ∀ y u : Euc r, inner ℝ (f y) (f u) = inner ℝ y u)
    {F : Set (Euc d)} (hc : IsCompact F) (hn : F.Nonempty)
    {L : Finset (Euc r)}
    (hl : ∀ z ∈ F, ∃ u ∈ L, RelIlluminates F (f u) z) :
    ∀ y ∈ (vectorSpan ℝ F).comap f, y ≠ 0 →
      ∃ u ∈ L, 0 < inner ℝ y u := by
  have hd : ∀ z ∈ F, ∃ u ∈ L.image f, RelIlluminates F u z := by
    intro z hz
    obtain ⟨u, hu, hzu⟩ := hl z hz
    exact ⟨f u, Finset.mem_image.mpr ⟨u, hu, rfl⟩, hzu⟩
  intro y hy hy0
  have hfy : f y ∈ vectorSpan ℝ F := hy
  have hfy0 : f y ≠ 0 := by
    intro he
    exact hy0 (hf (he.trans (map_zero f).symm))
  obtain ⟨u, hu, hpu⟩ := positive_at_max hc hn hd hfy hfy0
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
  rw [hi] at hpu
  exact ⟨v, hv, hpu⟩

private lemma positive_off_subspace {r : ℕ}
    (W : Submodule ℝ (Euc r)) {S : Finset (Euc r)}
    (hs : ∀ u ∈ S, u ∈ Wᗮ ∧ ‖u‖ = 1)
    (hspan : ∀ a ∈ Wᗮ, a ≠ 0 → ∃ u ∈ S, 0 < inner ℝ a u)
    {y : Euc r} (hy : y ∉ W) :
    ∃ u ∈ S, 0 < inner ℝ y u := by
  have hmem : y ∈ W ⊔ Wᗮ := by
    rw [W.sup_orthogonal_of_hasOrthogonalProjection]
    exact Submodule.mem_top
  obtain ⟨w, hw, z, hz, rfl⟩ := Submodule.mem_sup.mp hmem
  have hz0 : z ≠ 0 := by
    intro he
    apply hy
    rwa [he, add_zero]
  obtain ⟨u, hu, hzu⟩ := hspan z hz hz0
  have huW : u ∈ Wᗮ := (hs u hu).1
  rw [Submodule.mem_orthogonal] at huW
  refine ⟨u, hu, ?_⟩
  rw [inner_add_left, huW w hw, zero_add]
  exact hzu

private lemma complete_subspace {r : ℕ}
    (W : Submodule ℝ (Euc r)) {L : Finset (Euc r)}
    (hu : ∀ u ∈ L, ‖u‖ = 1)
    (hL : ∀ y ∈ W, y ≠ 0 → ∃ u ∈ L, 0 < inner ℝ y u) :
    ∃ D : Finset (Euc r), L ⊆ D ∧ (∀ u ∈ D, ‖u‖ = 1) ∧
      D.card ≤ L.card +
        (if Module.finrank ℝ W = r then 0 else r - Module.finrank ℝ W + 1) ∧
      ∀ y : Euc r, y ≠ 0 → ∃ u ∈ D, 0 < inner ℝ y u := by
  have hdim : Module.finrank ℝ (Euc r) = r := by
    simp [Euc]
  by_cases he : Module.finrank ℝ W = r
  · have htop : W = ⊤ :=
      Submodule.eq_top_of_finrank_eq (he.trans hdim.symm)
    refine ⟨L, fun _ hx => hx, hu, by simp [he], ?_⟩
    intro y hy
    exact hL y (by rw [htop]; exact Submodule.mem_top) hy
  · obtain ⟨S, hSc, hSu, hSp⟩ := simplex_spans Wᗮ
    refine ⟨L ∪ S, ?_, ?_, ?_, ?_⟩
    · intro u huL
      exact Finset.mem_union.mpr (Or.inl huL)
    · intro u hud
      rcases Finset.mem_union.mp hud with huL | huS
      · exact hu u huL
      · exact (hSu u huS).2
    · rw [if_neg he]
      have hd : Module.finrank ℝ W + Module.finrank ℝ Wᗮ = r :=
        W.finrank_add_finrank_orthogonal.trans hdim
      have horth : r - Module.finrank ℝ W = Module.finrank ℝ Wᗮ :=
        (congrArg (fun t : ℕ => t - Module.finrank ℝ W) hd.symm).trans
          (Nat.add_sub_cancel_left _ _)
      have hle : S.card ≤ r - Module.finrank ℝ W + 1 := by
        rw [horth]
        exact hSc
      exact (Finset.card_union_le L S).trans (add_le_add le_rfl hle)
    · intro y hy
      by_cases hyW : y ∈ W
      · obtain ⟨u, huL, hpu⟩ := hL y hyW hy
        exact ⟨u, Finset.mem_union.mpr (Or.inl huL), hpu⟩
      · obtain ⟨u, huS, hpu⟩ := positive_off_subspace W hSu hSp hyW
        exact ⟨u, Finset.mem_union.mpr (Or.inr huS), hpu⟩

theorem complete_span {n r : ℕ} (P : Euc (n+r) →ₗ[ℝ] Euc n)
    (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P)
    {K : Set (Euc (n+r))} (hK : IsConvexBody K)
    (hr : 0 < r) {p : Euc n} (hp : p ∈ P '' K) (hpos : 0 < fiberDim P K p)
    {L : Finset (Euc r)} (hc : L.card ≤ relCount (fiber P K p)) (hu : ∀ d ∈ L, ‖d‖ = 1)
    (hl : ∀ z ∈ fiber P K p, ∃ d ∈ L, RelIlluminates (fiber P K p) (ι d) z) :
    ∃ D, VertexList P ι K p D ∧ 0 < centeredInradius D := by
  let f : Euc r →ₗ[ℝ] Euc (n+r) :=
    (LinearMap.ker P).subtype.comp ι.toLinearEquiv.toLinearMap
  have hf : Function.Injective f := by
    intro x y hxy
    apply ι.injective
    exact Subtype.ext hxy
  have hi : ∀ y u : Euc r, inner ℝ (f y) (f u) = inner ℝ y u := by
    intro y u
    exact ι.inner_map_map y u
  have hrange : vectorSpan ℝ (fiber P K p) ≤ LinearMap.range f := by
    refine le_trans (fiber_span_le_kernel P K p) ?_
    intro x hx
    let v : LinearMap.ker P := ⟨x, hx⟩
    refine ⟨ι.symm v, ?_⟩
    exact congrArg (fun t : LinearMap.ker P => t.val) (ι.apply_symm_apply v)
  let W := (vectorSpan ℝ (fiber P K p)).comap f
  have hdim : Module.finrank ℝ W = fiberDim P K p :=
    finrank_comap_of_injective f hf (vectorSpan ℝ (fiber P K p)) hrange
  have hcompact : IsCompact (fiber P K p) := by
    exact hK.isCompact.inter_right
      (isClosed_singleton.preimage P.continuous_of_finiteDimensional)
  have hnonempty : (fiber P K p).Nonempty := by
    obtain ⟨x, hx, hxp⟩ := hp
    exact ⟨x, hx, hxp⟩
  have hL : ∀ y ∈ W, y ≠ 0 → ∃ u ∈ L, 0 < inner ℝ y u :=
    positive_on_comap f hf hi hcompact hnonempty (L := L) hl
  obtain ⟨D, hsub, hunit, hcard, hspan⟩ := complete_subspace W hu hL
  obtain ⟨hne, hradius⟩ := positive_radius hr hspan
  refine ⟨D, ⟨hne, hunit, ?_, ?_⟩, hradius⟩
  · rw [if_neg hpos.ne', Nat.add_zero]
    unfold charge
    rw [hdim] at hcard
    exact hcard.trans (add_le_add hc le_rfl)
  · intro _ z hz
    obtain ⟨u, huL, hzu⟩ := hl z hz
    exact ⟨u, hsub huL, hzu⟩

end Projection
