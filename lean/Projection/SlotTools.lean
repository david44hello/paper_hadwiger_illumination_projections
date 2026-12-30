-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.IntervalKeys
public import Projection.HalfFace
public import Projection.MarkedList
public import Projection.AvoidPoint

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic

variable {n : ℕ} {P : Euc (n+1) →ₗ[ℝ] Euc n}
    {Q : Set (Euc (n+1))} {B : Set (Euc n)}

theorem realize {ι : Type} (hQ : IsConvexBody Q) (hp : IsPolytope Q)
    (L : Finset ι) (color : ι → Bool) (d : ℕ → ι → Euc (n+1))
    (slot : vertSet Q → ι) (hs : Function.Injective slot) (hm : ∀ x, slot x ∈ L)
    (hv : ∀ x : vertSet Q, ∀ᶠ k in atTop, Illuminates Q (d k (slot x)) x.val)
    (he : ∀ x y : vertSet Q, (polytopeGraph Q).Adj x y → ∀ p : Bool,
      ∀ᶠ k in atTop, ∃ i ∈ L, color i = p ∧ Illuminates Q (d k i) (half x.val y.val)) :
    ∃ b : ℕ, HasTwoListBaseCover Q b ∧ (vertSet Q).ncard + b = L.card := by
  letI : Fintype (vertSet Q) := hp.extremePoints_finite.fintype
  have hev : ∀ᶠ k in atTop, ∀ x : vertSet Q, Illuminates Q (d k (slot x)) x.val :=
    eventually_all.mpr hv
  have hee : ∀ᶠ k in atTop, ∀ x y : vertSet Q, (polytopeGraph Q).Adj x y →
      ∀ p, ∃ i ∈ L, color i = p ∧ Illuminates Q (d k i) (half x.val y.val) := by
    refine eventually_all.mpr fun x => eventually_all.mpr fun y => ?_
    by_cases ha : (polytopeGraph Q).Adj x y
    · exact (eventually_all.mpr (he x y ha)).mono fun k hk _ => hk
    · exact Eventually.of_forall fun _ h => (ha h).elim
  obtain ⟨k,hk,hk'⟩ := (hev.and hee).exists
  refine pack_lists hp L color (d k) slot hs hm hk ?_
  intro z hz p
  obtain ⟨x,y,hxy,hx,hy⟩ := exists_edge_in_minExposedFace hQ hp hz.1 hz.2
  obtain ⟨i,hi,hi',hl⟩ := hk' x y hxy p
  exact ⟨i,hi,hi',half_light hQ hz.1 x y hx hy hl⟩

theorem survives_groups {b : ℕ} (hB : IsConvexBody B)
    {color : vertSet B → Bool} {ec : Fin b → Bool} {ed : Fin b → Euc n}
    (hpair : PairSource B color ec ed) {D : Finset (vertSet B × Bool)}
    (hone : ∀ x y p, (x,p) ∈ D → (y,p) ∈ D → color x = color y → x = y) :
    Survives B color ec ed D := by
  intro u v hne p hu hv c
  obtain ⟨_,hx,hy⟩ := half_in_face hB u.2.1 v.2.1
  by_cases h₁ : color u = c
  · exact Or.inl ⟨u,hu,h₁,hx⟩
  by_cases h₂ : color v = c
  · exact Or.inl ⟨v,hv,h₂,hy⟩
  have eq (a b c : Bool) : a ≠ c → b ≠ c → a = b := by decide +revert
  have eq' (a b c : Bool) : a ≠ b → b ≠ c → a = c := by decide +revert
  rcases hpair u v hne (eq _ _ _ h₁ h₂) with ⟨r,t,hrt,hr,ht,hr',ht'⟩ | ⟨j,hj,hl⟩
  · have hr₁ := eq' _ _ _ hr h₁
    have ht₁ := eq' _ _ _ ht h₁
    by_cases h : (r,p) ∈ D
    · exact Or.inl ⟨t,fun h' => hrt (hone r t p h h' (hr₁.trans ht₁.symm)),ht₁,ht'⟩
    · exact Or.inl ⟨r,h,hr₁,hr'⟩
  · exact Or.inr ⟨j,eq' _ _ _ hj h₁,hl⟩

theorem bipartite_source (hB : IsConvexBody B) (hp : IsPolytope B)
    (color : vertSet B → Bool)
    (hcolor : ∀ u v, (polytopeGraph B).Adj u v → color u ≠ color v) :
    PairSource B color (Fin.elim0 : Fin 0 → Bool) Fin.elim0 := by
  intro u v huv he
  left
  obtain ⟨hm,hu,hv⟩ := half_in_face hB u.2.1 v.2.1
  let F := minExposedFace B (half u.1 v.1)
  have hF : IsExposedFace B F := minExposedFace_isExposedFace hp hm
  obtain ⟨x,y,hxy,hx,hy⟩ := exists_edge_in_minExposedFace hB hp hm (by
    intro hext
    have hu' : u.val = half u.val v.val :=
      hext.2 u.2.1 v.2.1 (show half u.val v.val ∈ openSegment ℝ u.val v.val from
        ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,by rw [half,smul_add]⟩)
    apply huv
    apply Subtype.ext
    unfold half at hu'
    linear_combination (norm := module) 2 • hu')
  obtain ⟨p,hpF,hp'⟩ : ∃ p : vertSet B, p.val ∈ F ∧ color p ≠ color u := by
    by_cases hh : color x = color u
    · exact ⟨y,hy,fun h => hcolor x y hxy (hh.trans h.symm)⟩
    · exact ⟨x,hx,hh⟩
  have hu' : u ≠ p := fun h => hp' (congrArg color h.symm)
  have hv' : v ≠ p := fun h => hp' ((congrArg color h.symm).trans he.symm)
  obtain ⟨r,t,hadj,hr,ht,hrp,htp⟩ := avoid_point hB hp hF hu hv huv p hu' hv'
  by_cases hh : color r = color u
  · exact ⟨p,t,htp.symm,hp',fun h => hcolor r t hadj (hh.trans h.symm),hpF,ht⟩
  · exact ⟨p,r,hrp.symm,hp',hh,hpF,hr⟩

end Projection
