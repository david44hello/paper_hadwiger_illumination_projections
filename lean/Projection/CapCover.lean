-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.TiltCover
public import Projection.PositiveRadius
public import Projection.PointLight

@[expose] public section
noncomputable section

open Set Filter MeasureTheory HadwigerChromatic
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {n r : ℕ}

/-- A local choice consists of directions which may be tilted and fixed
ambient lights. Only the directions to tilt enter the inradius. -/
def HasLocalList (P : Euc (n+r) →ₗ[ℝ] Euc n) (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P)
    (K : Set (Euc (n+r))) (p : Euc n) (β : ℝ) (N : ℕ) : Prop :=
  ∃ (D : Finset (Euc r)) (W : Finset (Euc (n+r))),
    (∀ d ∈ D, ‖d‖ = 1) ∧
    (∀ z ∈ fiber P K p, (∃ w ∈ W, Illuminates K w z) ∨
      ∃ d ∈ D, RelIlluminates (fiber P K p) (ι d) z) ∧
    D.card + W.card ≤ N ∧ D.Nonempty ∧ Real.sin β < centeredInradius D

def Margin (P : Euc (n+r) →ₗ[ℝ] Euc n) (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P)
    (K : Set (Euc (n+r))) (D : Finset (Euc r)) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K.extremePoints ℝ, P z ∉ vertSet (P '' K) →
    ∃ d ∈ D, ∀ a ∈ restrictedNormals P K z, inner ℝ a (ι d) ≤ -δ

def MarginList (P : Euc (n+r) →ₗ[ℝ] Euc n) (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P)
    (K : Set (Euc (n+r))) (p : Euc n) (N : ℕ) : Prop :=
  ∃ (D : Finset (Euc r)) (W : Finset (Euc (n+r))),
    (∀ d ∈ D, ‖d‖ = 1) ∧
    (∀ z ∈ fiber P K p, (∃ w ∈ W, Illuminates K w z) ∨
      ∃ d ∈ D, RelIlluminates (fiber P K p) (ι d) z) ∧
    D.card + W.card ≤ N ∧ Margin P ι K D

theorem margin_budget (hn : 1 ≤ n) (hr : 0 < r)
    (P : Euc (n+r) →ₗ[ℝ] Euc n) (hP : Function.Surjective P)
    (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P) {K : Set (Euc (n+r))} (hK : IsConvexBody K)
    (hB : IsConvexBody (P '' K)) (hpoly : IsPolytope (P '' K))
    {V : Finset (Euc n)} (hV : (V : Set (Euc n)) = vertSet (P '' K))
    (N : Euc n → ℕ) {S : Finset (Euc n)} (hs : S ⊆ V) (hit : Hits P K S)
    (hli : ∀ p ∈ S, MarginList P ι K p (N p)) :
    illuminationNumber K ≤ ∑ p ∈ V, if p ∈ S then N p else minLights K (fiber P K p) := by
  have memV (p : Euc n) : p ∈ V ↔ p ∈ vertSet (P '' K) := by rw [← hV, Finset.mem_coe]
  letI : NeZero (n+r) := ⟨by omega⟩
  have aux (p : Euc n) (_ : p ∈ V) :
    ∃ (D : Finset (Euc r)) (W : Finset (Euc (n+r))),
      (∀ d ∈ D, ‖d‖ = 1) ∧
      (∀ z ∈ fiber P K p, (∃ w ∈ W, Illuminates K w z) ∨
        ∃ d ∈ D, RelIlluminates (fiber P K p) (ι d) z) ∧
      (D.card + W.card ≤ if p ∈ S then N p else minLights K (fiber P K p)) ∧
      (p ∈ S → Margin P ι K D) ∧ (p ∉ S → D = ∅) := by
    by_cases h : p ∈ S
    · obtain ⟨D, W, hd, hw, hc, hm⟩ := hli p h
      exact ⟨D, W, hd, hw, by simpa [h] using hc, fun _ => hm, fun h' => (h' h).elim⟩
    · obtain ⟨W, hc, hw⟩ := exists_minLights_attained (X := fiber P K p) hK (fun _ h => h.1)
      exact ⟨∅, W, by simp, fun z hz => Or.inl (hw z hz), by simp [h, hc],
        fun hx => (h hx).elim, fun _ => rfl⟩
  choose! D W hu hver hsize hm he using aux
  refine (tilt_cover hn P hP ι hK hB hpoly V hV D W hu hver ?_).trans (Finset.sum_le_sum hsize)
  intro z x hz hnz hx hxK
  have hchoice : (∃ p ∈ V, ∃ w ∈ W p, Illuminates K w x) ∨
      ∃ p ∈ S, p ∈ minExposedFace (P '' K) (P x) := by
    by_cases h : P x ∈ vertSet (P '' K)
    · by_cases hsx : P x ∈ S
      · exact Or.inr ⟨P x, hsx, fun _ hF => hF.2⟩
      · have hv := (memV _).mpr h
        left
        refine ⟨P x, hv, ?_⟩
        rcases hver _ hv x ⟨hxK, rfl⟩ with hlight | ⟨d, hd, _⟩
        · exact hlight
        · simp [he _ hv hsx] at hd
    · right
      apply hit (P x) _ h
      exact mem_closure_of_tendsto ((P.continuous_of_finiteDimensional.tendsto x).comp hx)
        (Eventually.of_forall fun j => ⟨z j, ⟨hz j, hnz j⟩, rfl⟩)
  rcases hchoice with hfixed | ⟨p, hp, hface⟩
  · exact Or.inl hfixed
  have hv := hs hp
  obtain ⟨δ, hδ, hmar⟩ := hm p hv hp
  exact Or.inr ⟨p, hv, hface, δ, hδ,
    (Eventually.of_forall fun j => hmar (z j) (hz j) (hnz j)).frequently⟩

theorem cap_budget (hn : 1 ≤ n) (hr : 0 < r)
    (P : Euc (n+r) →ₗ[ℝ] Euc n) (hP : Function.Surjective P)
    (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P) {K : Set (Euc (n+r))} (hK : IsConvexBody K)
    (hB : IsConvexBody (P '' K)) (hpoly : IsPolytope (P '' K))
    {V : Finset (Euc n)} (hV : (V : Set (Euc n)) = vertSet (P '' K))
    {β : ℝ} (hb : 0 ≤ β) (hupp : β < Real.pi/2)
    (hcap : ∀ z ∈ K.extremePoints ℝ, P z ∉ vertSet (P '' K) → HasCapRadiusBound P K z β)
    (N : Euc n → ℕ) {S : Finset (Euc n)} (hs : S ⊆ V) (hit : Hits P K S)
    (hli : ∀ p ∈ S, HasLocalList P ι K p β (N p)) :
    illuminationNumber K ≤ ∑ p ∈ V, if p ∈ S then N p else minLights K (fiber P K p) := by
  apply margin_budget hn hr P hP ι hK hB hpoly hV N hs hit
  intro p hp
  obtain ⟨D, W, hu, hw, hc, hne, hrad⟩ := hli p hp
  exact ⟨D, W, hu, hw, hc, _, margin_positive hb hupp hrad,
    fun z hz hnz => cap_margin_test P ι hb hupp (hcap z hz hnz) hne hu hrad le_rfl⟩

/-- The positive-span cap estimate of Theorem 1.5(a), with a separate
budget at each retained vertex and the actual ambient minimum elsewhere. -/
theorem cap_omission (hn : 1 ≤ n) (hr : 0 < r)
    (P : Euc (n+r) →ₗ[ℝ] Euc n) (hP : Function.Surjective P)
    (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P) {K : Set (Euc (n+r))} (hK : IsConvexBody K)
    (hB : IsConvexBody (P '' K)) (hpoly : IsPolytope (P '' K))
    {V : Finset (Euc n)} (hV : (V : Set (Euc n)) = vertSet (P '' K))
    {β : ℝ} (ht : Tolerates P ι K β) {S : Finset (Euc n)} (hs : S ⊆ V) (hit : Hits P K S) :
    illuminationNumber K ≤ ∑ p ∈ V, if p ∈ S then charge P K p else minLights K (fiber P K p) := by
  refine cap_budget hn hr P hP ι hK hB hpoly hV ht.1 ht.2.1 ht.2.2.1 (charge P K) hs hit ?_
  intro p hp
  have h : p ∈ vertSet (P '' K) := by rw [← hV]; exact hs hp
  obtain ⟨D, ⟨hd, hu, hsize, hrel⟩, hrad⟩ := ht.2.2.2 p h
  by_cases hzero : fiberDim P K p = 0
  · obtain ⟨w, hw⟩ := zero_dim_ambient hr P hK h.1 hzero
    exact ⟨D, {w}, hu, fun z hz => Or.inl ⟨w, by simp, hw z hz⟩,
      by simpa [hzero] using hsize, hd, hrad⟩
  · exact ⟨D, ∅, hu, fun z hz => Or.inr (hrel (Nat.pos_of_ne_zero hzero) z hz),
      by simpa [hzero] using hsize, hd, hrad⟩

end Projection
