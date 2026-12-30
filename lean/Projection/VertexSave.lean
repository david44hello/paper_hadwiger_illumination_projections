-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Setup
public import HadwigerChromatic.Core.DanzerGrunbaum

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic

private lemma box_cube_image {n r : ℕ} (P : Euc (n+r) →ₗ[ℝ] Euc n)
    (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P)
    {K : Set (Euc (n+r))} {p : Euc n} (hp : IsBoxFiber P ι K p) :
    ∃ f : Euc r →ᵃ[ℝ] Euc (n+r), f '' unitCube r = fiber P K p := by
  obtain ⟨z₀, hz₀, e, he⟩ := hp
  let L : Euc r →ₗ[ℝ] Euc (n+r) :=
    (LinearMap.ker P).subtype.comp ι.toLinearMap
  let f : Euc r →ᵃ[ℝ] Euc (n+r) :=
    AffineMap.const ℝ (Euc r) z₀ + L.toAffineMap.comp e.toAffineMap
  refine ⟨f, ?_⟩
  change (fun v => z₀ + (ι (e v) : Euc (n+r))) '' unitCube r = fiber P K p
  have hz₀P : P z₀ = p := hz₀.2
  ext z
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hv' : e v ∈ ι ⁻¹' fiberInKer P K z₀ := by
      rw [← he]
      exact ⟨v, hv, rfl⟩
    refine ⟨hv', ?_⟩
    change P (z₀ + (ι (e v) : Euc (n+r))) = p
    have hker : P (ι (e v) : Euc (n+r)) = 0 := (ι (e v)).property
    rw [map_add, hker, add_zero, hz₀P]
  · intro hz
    have hzP : P z = p := hz.2
    have hker : z - z₀ ∈ LinearMap.ker P := by
      rw [LinearMap.mem_ker, map_sub, hzP, hz₀P, sub_self]
    obtain ⟨w, hw⟩ := ι.surjective ⟨z - z₀, hker⟩
    have heq : z₀ + (ι w : Euc (n+r)) = z := by
      rw [hw]
      change z₀ + (z - z₀) = z
      abel
    have hw' : w ∈ e '' unitCube r := by
      rw [he]
      change z₀ + (ι w : Euc (n+r)) ∈ K
      rw [heq]
      exact hz.1
    obtain ⟨v, hv, rfl⟩ := hw'
    exact ⟨v, hv, heq⟩

private lemma cube_image_hull {r d : ℕ} (f : Euc r →ᵃ[ℝ] Euc d) :
    ∃ S : Finset (Euc d), S.card ≤ 2 ^ r ∧
      f '' unitCube r = convexHull ℝ (S : Set (Euc d)) := by
  let S : Finset (Euc d) :=
    Finset.univ.image (fun b : Fin r → Bool => f (cubeCorner b))
  have hS : (S : Set (Euc d)) = f '' (unitCube r).extremePoints ℝ := by
    rw [unitCube_extremePoints_eq]
    ext z
    change z ∈ Finset.univ.image (fun b : Fin r → Bool => f (cubeCorner b)) ↔ _
    rw [Finset.mem_image]
    constructor
    · rintro ⟨b, _, rfl⟩
      exact ⟨cubeCorner b, ⟨b, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
      exact ⟨b, Finset.mem_univ _, rfl⟩
  refine ⟨S, ?_, ?_⟩
  · calc
      S.card ≤ (Finset.univ : Finset (Fin r → Bool)).card :=
        Finset.card_image_le
      _ = 2 ^ r := by simp [Fintype.card_fun]
  · rw [hS, ← AffineMap.image_convexHull,
      (unitCube_isPolytope r).convexHull_extremePoints]

private lemma illuminated_part_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK : Convex ℝ K) (U : Finset E) :
    Convex ℝ {z ∈ K | ∃ u ∈ U, Illuminates K u z} := by
  intro x hx y hy a b ha hb hab
  refine ⟨hK hx.1 hy.1 ha hb hab, ?_⟩
  rcases ha.eq_or_lt with ha₀ | ha₀
  · have hb₁ : b = 1 := by linarith
    rw [← ha₀, hb₁, zero_smul, one_smul, zero_add]
    exact hy.2
  · obtain ⟨u, hu, hux⟩ := hx.2
    refine ⟨u, hu, ?_⟩
    let w : Fin 2 → ℝ := ![a, b]
    let v : Fin 2 → E := ![x, y]
    have hw₀ : ∀ i, 0 ≤ w i := by
      intro i
      fin_cases i
      · exact ha
      · exact hb
    have hw₁ : ∑ i, w i = 1 := by
      rw [Fin.sum_univ_two]
      exact hab
    have hv : ∀ i, v i ∈ K := by
      intro i
      fin_cases i
      · exact hx.1
      · exact hy.1
    have h := illuminates_convexComb hK (w := w) (z := v)
      (i₀ := 0) (u := u) hw₀ hw₁ hv ha₀ hux
    rw [Fin.sum_univ_two] at h
    exact h

private lemma saving_on_hull {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK : IsConvexBody K)
    {S : Finset E} (hS : (S : Set E) ⊆ K)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S)
    (hne : x ≠ y) (hc : AreCompatible K x y) :
    minLights K (convexHull ℝ (S : Set E)) < S.card := by
  classical
  obtain ⟨u, hux, huy⟩ := hc
  obtain ⟨c, hci⟩ := hK.interior_nonempty
  let g : E → E := fun z => if Illuminates K u z then u else c - z
  have hg : ∀ z : E, Illuminates K (g z) z := by
    intro z
    by_cases hz : Illuminates K u z
    · simpa only [g, if_pos hz] using hz
    · have hcz : c ≠ z := by
        intro heq
        apply hz
        rw [← heq]
        exact illuminates_of_mem_interior hux.1 hci
      rw [show g z = c - z by simp [g, hz]]
      refine ⟨sub_ne_zero.mpr hcz, 1, zero_lt_one, ?_⟩
      rw [one_smul, add_comm, sub_add_cancel]
      exact hci
  let U : Finset E := (S.erase y).image g
  have hu : u ∈ U := by
    exact Finset.mem_image.mpr
      ⟨x, Finset.mem_erase.mpr ⟨hne, hx⟩, by simp [g, hux]⟩
  have hsub : (S : Set E) ⊆ {z ∈ K | ∃ v ∈ U, Illuminates K v z} := by
    intro z hz
    refine ⟨hS hz, ?_⟩
    by_cases hzy : z = y
    · subst z
      exact ⟨u, hu, huy⟩
    · exact ⟨g z, Finset.mem_image.mpr
        ⟨z, Finset.mem_erase.mpr ⟨hzy, hz⟩, rfl⟩, hg z⟩
  have hU : IlluminatesSet K U (convexHull ℝ (S : Set E)) := by
    intro z hz
    exact (convexHull_min hsub (illuminated_part_convex hK.convex U) hz).2
  calc
    minLights K (convexHull ℝ (S : Set E)) ≤ U.card :=
      minLights_le_of_illuminatesSet hU
    _ ≤ (S.erase y).card := Finset.card_image_le
    _ < S.card := Finset.card_erase_lt_of_mem hy

theorem box_saving {n r : ℕ} (P : Euc (n+r) →ₗ[ℝ] Euc n)
    (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P)
    {K : Set (Euc (n+r))} (hK : IsConvexBody K)
    {p : Euc n} (hp : IsBoxFiber P ι K p)
    {x y : Euc (n+r)} (hx : x ∈ vertSet (fiber P K p)) (hy : y ∈ vertSet (fiber P K p))
    (hne : x ≠ y) (hc : AreCompatible K x y) :
    minLights K (fiber P K p) < 2^r := by
  obtain ⟨f, hf⟩ := box_cube_image P ι hp
  obtain ⟨S, hcard, hHull⟩ := cube_image_hull f
  have hF : fiber P K p = convexHull ℝ (S : Set (Euc (n+r))) :=
    hf.symm.trans hHull
  have hS : (S : Set (Euc (n+r))) ⊆ K := by
    intro z hz
    have hz' : z ∈ fiber P K p := by
      rw [hF]
      exact subset_convexHull ℝ (S : Set (Euc (n+r))) hz
    exact hz'.1
  have hvert : vertSet (fiber P K p) ⊆ (S : Set (Euc (n+r))) := by
    rw [hF, vertSet]
    apply extremePoints_convexHull_subset
  have hxS : x ∈ S := hvert hx
  have hyS : y ∈ S := hvert hy
  rw [hF]
  exact lt_of_lt_of_le (saving_on_hull hK hS hxS hyS hne hc) hcard

end Projection
