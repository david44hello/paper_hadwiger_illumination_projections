-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.FaceSelect
public import Projection.BadFraction
public import Projection.FaceNet
public import Projection.FaceOptions
public import Projection.FaceForms

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic

variable {n r p : ℕ}

/-- Choose one of p possibilities at each vertex simultaneously for every
face and every net direction. Removing q costs at most one vertex per face. -/
theorem face_selection {X : Type} (V : Finset X) (q : X)
    {F : Finset (Finset X)} (hsub : ∀ f ∈ F, f ⊆ V)
    (hf : LargeFaces r p F) (hp : 0 < p)
    {N : Finset (Eucl r)} (hN : N.card ≤ (2*r+1)^r)
    (hit : X → Eucl r → Fin p) :
    ∃ g : X → Fin p, ∀ f ∈ F, ∀ y ∈ N, ∃ x ∈ f, x ≠ q ∧ g x = hit x y := by
  letI : NeZero p := ⟨hp.ne'⟩
  let S (f : Finset X) := V.attach.filter fun x => x.val ∈ f.erase q
  have hcard (f) (h : f ∈ F) : r^3*p ≤ (S f).card := by
    have he : (S f).image Subtype.val = f.erase q := by
      ext x
      constructor
      · rintro hx
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_filter.mp hu).2
      · intro hx
        let u : ↥V := ⟨x,hsub f h (Finset.mem_erase.mp hx).2⟩
        exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,hx⟩,rfl⟩
    have h₀ := Finset.card_image_le (s := S f) (f := Subtype.val)
    rw [he] at h₀
    have h₁ := hf.1 f h
    by_cases hq : q ∈ f
    · rw [Finset.card_erase_of_mem hq] at h₀
      omega
    · rw [Finset.erase_eq_of_notMem hq] at h₀
      omega
  let bad (fy : Finset X × Eucl r) :=
    Finset.univ.filter fun g : ↥V → Fin p => ∀ x ∈ S fy.1, g x ≠ hit x.val fy.2
  have hsize : ((F ×ˢ N).card:ℝ) * exp (-(r:ℝ)^3) < 1 := by
    rw [Finset.card_product,Nat.cast_mul]
    have hn : (N.card:ℝ) ≤ (2*(r:ℝ)+1)^r := by exact_mod_cast hN
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg F.card)) (exp_pos _).le) hf.2
  obtain ⟨g,hg⟩ := finite_avoid (F ×ˢ N) bad hsize (fun fy hfy => by
    have hh := bad_fraction (S fy.1) hp (hcard fy.1 (Finset.mem_product.mp hfy).1)
      (fun x => hit x.val fy.2)
    dsimp only at hh
    simp only [Fintype.card_fun,Fintype.card_fin] at hh ⊢
    refine le_trans (le_of_eq ?_) hh
    congr 2
    ext g
    simp only [bad,Finset.mem_filter,Finset.mem_univ])
  refine ⟨fun x => if hx : x ∈ V then g ⟨x,hx⟩ else 0,?_⟩
  intro f h y hy
  have h' := hg (f,y) (Finset.mem_product.mpr ⟨h,hy⟩)
  change g ∉ Finset.univ.filter (fun g : ↥V → Fin p => ∀ x ∈ S f, g x ≠ hit x.val y) at h'
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,not_forall,ne_eq,
    Classical.not_not] at h'
  obtain ⟨u,hu,hgu⟩ := h'
  obtain ⟨huq,huf⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hu).2
  exact ⟨u.val,huf,huq,by simpa [u.property] using hgu⟩

theorem choose_family (hr : 1 ≤ r) (hp : 0 < p)
    (P : Euc (n+r) →ₗ[ℝ] Euc n) (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P)
    {K : Set (Euc (n+r))} {V : Finset (Euc n)} {F : Finset (Finset (Euc n))}
    (hF : FaceData P K V F) (hf : LargeFaces r p F)
    (horth : ∀ x ∈ vertSet (P '' K), HasFiberOrthantTransversal P K x)
    {γ : ℝ} (hγ : γ < radius false r p 0) (q : Euc n) :
    ∃ L : Euc n → Finset (Euc r), (∀ x ∈ V, LitAt P ι K x (L x)) ∧
      ∀ f ∈ F, ∀ y : Eucl r, ‖y‖ = 1 →
        ∃ x ∈ f, x ≠ q ∧ ∃ u ∈ L x, γ - (r:ℝ)⁻¹ ≤ ⟪y,u⟫ := by
  letI : NeZero p := ⟨hp.ne'⟩
  obtain ⟨N,hN,hn,hnet⟩ := face_net hr
  have aux (x : Euc n) (hx : x ∈ V) :
      ∃ v : Fin p → Sign r → Eucl r, (∀ i, LitAt P ι K x (transversalSet (v i))) ∧
        ∀ z ∈ N, ∃ i s, γ ≤ ⟪z,v i s⟫ := by
    have hx' : x ∈ vertSet (P '' K) := by rw [← hF.1]; exact hx
    obtain ⟨_,A,hA⟩ := local_forms P ι (horth x hx')
    obtain ⟨v,hv,hs⟩ := repeated_lights hr hp hγ A
    exact ⟨v,fun i => hA _ (hv i),fun z hz => hs z (hn z hz)⟩
  choose! v hv hs using aux
  have chooseIndex (x : Euc n) (z : Eucl r) :
      ∃ i : Fin p, x ∈ V → z ∈ N → ∃ s, γ ≤ ⟪z,v x i s⟫ := by
    by_cases h : x ∈ V ∧ z ∈ N
    · obtain ⟨i,hi⟩ := hs x h.1 z h.2
      exact ⟨i,fun _ _ => hi⟩
    exact ⟨0,fun hx hz => (h ⟨hx,hz⟩).elim⟩
  choose hit hhit using chooseIndex
  obtain ⟨g,hg⟩ := face_selection V q hF.2.1 hf hp hN hit
  refine ⟨fun x => transversalSet (v x (g x)),fun x hx => hv x hx _,?_⟩
  intro f hface y hy
  obtain ⟨z,hz,hd⟩ := hnet y hy
  obtain ⟨x,hx,hxq,hxe⟩ := hg f hface z hz
  have hx' := hF.2.1 f hface hx
  obtain ⟨s,hs'⟩ := hhit x z hx' hz
  rw [← hxe] at hs'
  let u := v x (g x) s
  have hmem : u ∈ transversalSet (v x (g x)) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  refine ⟨x,hx,hxq,u,hmem,?_⟩
  have hu := (hv x hx' (g x)).1 u hmem
  have h := abs_real_inner_le_norm (y-z) u
  rw [inner_sub_left,hu,mul_one] at h
  change γ ≤ ⟪z,u⟫ at hs'
  linarith [(abs_le.mp (h.trans hd)).1]

end Projection
