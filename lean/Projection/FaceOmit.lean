-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.FaceChoice
public import Projection.FaceRigid
public import Projection.FaceMargin

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic

variable {n r p : ℕ}

private theorem often_index {X : Type} (f : Finset X) (P : X → ℕ → Prop)
    (h : ∀ᶠ j in atTop, ∃ x ∈ f, P x j) :
    ∃ x ∈ f, ∃ᶠ j in atTop, P x j := by
  by_contra! hno
  have hh : ∀ᶠ j in atTop, ∀ x ∈ f, ¬ P x j := by
    apply (eventually_all_finset f).mpr
    intro x hx
    simpa only [not_frequently] using hno x hx
  obtain ⟨j,⟨x,hx,hx'⟩,h'⟩ := (h.and hh).exists
  exact h' x hx hx'

theorem large_omit (hn : 1 ≤ n) (hr : 1 ≤ r) (hp : 0 < p)
    (P : Euc (n+r) →ₗ[ℝ] Euc n) (hP : Function.Surjective P)
    (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P) {K : Set (Euc (n+r))} (hK : IsConvexBody K)
    (hB : IsConvexBody (P '' K)) (hpoly : IsPolytope (P '' K))
    {V : Finset (Euc n)} {F : Finset (Finset (Euc n))}
    (hF : FaceData P K V F) (hf : LargeFaces r p F)
    (horth : ∀ x ∈ vertSet (P '' K), HasFiberOrthantTransversal P K x)
    {β θ γ : ℝ} (hb : 0 ≤ β) (ht : β < θ) (ht' : θ < Real.pi/2)
    (hcap : LimitCaps P K β) (hγ : γ < radius false r p 0)
    (hδ : Real.sin θ < γ - (r:ℝ)⁻¹) (q : Euc n) (hq : q ∈ vertSet (P '' K)) :
    illuminationNumber K ≤ 2^r * ((vertSet (P '' K)).ncard - 1) + minLights K (fiber P K q) := by
  obtain ⟨L,hl,hnet⟩ := choose_family hr hp P ι hF hf horth hγ q
  letI : NeZero (n+r) := ⟨by omega⟩
  obtain ⟨W,hw,hw'⟩ := exists_minLights_attained (X := fiber P K q) hK (fun _ h => h.1)
  let D := fun x => if x = q then ∅ else L x
  let A := fun x => if x = q then W else ∅
  have unit (x) (hx : x ∈ V) (d) (hd : d ∈ D x) : ‖d‖ = 1 := by
    by_cases h : x = q
    · simp [D,h] at hd
    · exact (hl x hx).1 d (by simpa [D,h] using hd)
  have hlocal (x) (hx : x ∈ V) (z) (hz : z ∈ fiber P K x) :
      (∃ w ∈ A x, Illuminates K w z) ∨
      ∃ d ∈ D x, RelIlluminates (fiber P K x) (ι d) z := by
    by_cases h : x = q
    · subst x
      exact Or.inl (by simpa [A] using hw' z hz)
    · exact Or.inr (by simpa [D,h] using (hl x hx).2.2 z hz)
  have hmem (x : Euc n) : x ∈ V ↔ x ∈ vertSet (P '' K) := by rw [← hF.1]; rfl
  have hq' := (hmem q).mpr hq
  refine le_trans (tilt_cover hn P hP ι hK hB hpoly V hF.1 D A unit hlocal ?_) ?_
  · intro z x hz hnz hzx hx
    by_cases h : P x = q
    · left
      exact ⟨q,hq',by simpa [A] using hw' x ⟨hx,h⟩⟩
    right
    by_cases hv : P x ∈ vertSet (P '' K)
    · have hv' := (hmem _).mpr hv
      have hfull := (local_forms P ι (horth _ hv)).1
      refine ⟨P x,hv',fun _ h => h.2,?_⟩
      rw [show D (P x) = L (P x) from if_neg h]
      exact vertex_margin P ι hK hpoly hz hzx hx hv hfull (hl _ hv')
    have hlm := mem_closure_of_tendsto ((P.continuous_of_finiteDimensional.tendsto x).comp hzx)
      (Eventually.of_forall fun j =>
        (show P (z j) ∈ P '' {u ∈ K.extremePoints ℝ | P u ∉ vertSet (P '' K)} from
          ⟨z j,⟨hz j,hnz j⟩,rfl⟩))
    obtain ⟨f,hf',hface⟩ := hF.2.2 _ hlm hv
    let U := f.biUnion D
    have hsub : f ⊆ V := hF.2.1 f hf'
    have hsup (y : Euc r) (hy : ‖y‖ = 1) :
        ∃ u ∈ U, γ-(r:ℝ)⁻¹ ≤ ⟪y,u⟫ := by
      obtain ⟨a,ha,ha',u,hu,hu'⟩ := hnet f hf' y hy
      exact ⟨u,Finset.mem_biUnion.mpr ⟨a,ha,by simpa [D,ha'] using hu⟩,hu'⟩
    let y := EuclideanSpace.single (⟨0,hr⟩ : Fin r) (1:ℝ)
    obtain ⟨u,hu,_⟩ := hsup y (by simp [y])
    have hu' : U.Nonempty := ⟨u,hu⟩
    have hunit (v) (hv : v ∈ U) : ‖v‖ = 1 := by
      obtain ⟨a,ha,hv'⟩ := Finset.mem_biUnion.mp hv
      exact unit a (hsub ha) v hv'
    have hrad := le_centeredInradius_of_forall hr hu' hsup
    let δ := Real.cos (Real.arccos (γ-(r:ℝ)⁻¹) + θ)
    have hm : ∀ᶠ j in atTop, ∃ a ∈ f, ∃ d ∈ D a,
        ∀ u ∈ restrictedNormals P K (z j), inner ℝ u (ι d) ≤ -δ := by
      filter_upwards [hcap z x hz hnz hzx hv θ ht ht'] with j hj
      obtain ⟨d,hd,hm⟩ := cap_margin_test P ι (hb.trans ht.le) ht' hj hu' hunit hδ hrad
      obtain ⟨a,ha,hd'⟩ := Finset.mem_biUnion.mp hd
      exact ⟨a,ha,d,hd',hm⟩
    obtain ⟨a,ha,hh⟩ := often_index f (fun a j => ∃ d ∈ D a,
      ∀ u ∈ restrictedNormals P K (z j), inner ℝ u (ι d) ≤ -δ) hm
    exact ⟨a,hsub ha,hface a ha,δ,margin_positive (hb.trans ht.le) ht' hδ,hh⟩
  · rw [← Finset.sum_erase_add _ _ hq']
    have hsum : (∑ a ∈ V.erase q, ((D a).card + (A a).card)) ≤
        ∑ _a ∈ V.erase q, 2^r := by
      refine Finset.sum_le_sum ?_
      intro a ha
      obtain ⟨h₁,h₂⟩ := Finset.mem_erase.mp ha
      simpa [D,A,h₁] using (hl a h₂).2.1
    rw [Finset.sum_const,smul_eq_mul, Finset.card_erase_of_mem hq',Nat.mul_comm] at hsum
    rw [← Set.ncard_coe_finset V,hF.1] at hsum
    exact Nat.add_le_add hsum (by simp [D,A,hw])

theorem large_faces_bound (hn : 1 ≤ n) (hr : 2 ≤ r) (hp : 0 < p)
    (P : Euc (n+r) →ₗ[ℝ] Euc n) (hP : Function.Surjective P)
    {K : Set (Euc (n+r))} (hK : IsConvexBody K)
    (hB : IsConvexBody (P '' K)) (hpoly : IsPolytope (P '' K))
    {V : Finset (Euc n)} {F : Finset (Finset (Euc n))}
    (hF : FaceData P K V F) (hf : LargeFaces r p F)
    (horth : ∀ x ∈ vertSet (P '' K), HasFiberOrthantTransversal P K x)
    {β θ γ : ℝ} (hb : 0 ≤ β) (ht : β < θ) (ht' : θ < Real.pi/2)
    (hcap : LimitCaps P K β) (hγ : γ < radius false r p 0)
    (hδ : Real.sin θ < γ - (r:ℝ)⁻¹) :
    BigConclusion (r := r) K (P '' K) := by
  obtain ⟨ι⟩ := ker_frame P hP
  exact from_omission hn hr P ι hK hB hpoly horth
    (large_omit hn (by omega) hp P hP ι hK hB hpoly hF hf horth hb ht ht' hcap hγ hδ)

end Projection
