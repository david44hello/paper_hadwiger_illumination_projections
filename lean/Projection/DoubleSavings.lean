-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.ColumnSavings
public import Projection.SurvivePair
public import Projection.HamEdges
public import Projection.HamAffine
public import Projection.ParityOffers
public import Projection.Downward

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic

variable {n : ℕ} {P : Euc (n+1) →ₗ[ℝ] Euc n}
    {Q : Set (Euc (n+1))} {B : Set (Euc n)}

variable {b : ℕ} {V : Finset (Corner n)} {φ : Euc n ≃ᵃ[ℝ] Euc n}
    {code : vertSet B → Corner n} {paint : Corner n → Bool}

theorem survive_removed (hB : IsConvexBody B) (m : BinaryModel V φ B code)
    (hs : SeparatedHoles V paint)
    {ec : Fin b → Bool} {ed : Fin b → Euc n} (h : ParityOffers V φ B ec ed)
    {D : Finset (vertSet B × Bool)} (hD : ∀ x p, (x,p) ∈ D → Removed V paint p (code x)) :
    Survives B (fun x => parity (code x)) ec ed D := by
  intro u v huv p hu hv c
  obtain ⟨_,hu',hv'⟩ := half_in_face hB u.2.1 v.2.1
  by_cases h₁ : parity (code u) = c
  · exact Or.inl ⟨u,hu,h₁,hu'⟩
  by_cases h₂ : parity (code v) = c
  · exact Or.inl ⟨v,hv,h₂,hv'⟩
  have he : parity (code u) = parity (code v) :=
    (show ∀ a b c : Bool, a ≠ c → b ≠ c → a = b by decide) _ _ _ h₁ h₂
  have hne := m.injective.ne huv
  have hb (t : Bool) (ht : t ≠ parity (code u)) : t = c :=
    (show ∀ a b c : Bool, a ≠ b → b ≠ c → a = c by decide) _ _ _ ht h₁
  rcases h _ (m.mem u) _ (m.mem v) hne he with ⟨r,hr,t,ht,hp,hp',hsum⟩|⟨j,hj,hj'⟩
  · obtain ⟨a,ha,l,hl,ha',hs',hmiss⟩ :=
      survive_pair hs (m.mem u) (m.mem v) hne he hr ht hp hp' hsum p
    obtain ⟨x,rfl⟩ := m.onto a ha
    obtain ⟨y,rfl⟩ := m.onto l hl
    refine Or.inl ⟨x,fun h' => hmiss (hD x p h'),hb _ ha',?_⟩
    rw [← model_half m hs']
    exact (half_in_face hB x.2.1 y.2.1).2.1
  · rw [m.value,m.value] at hj'
    exact Or.inr ⟨j,hb _ hj,hj'⟩

theorem affected_model (m : BinaryModel V φ B code)
    (hs : SeparatedHoles V paint)
    (hφ : B = φ '' convexHull ℝ (bits '' (V : Set (Corner n))))
    {x y : vertSet B} (hadj : (polytopeGraph B).Adj x y)
    (hc : parity (code x) = parity (code y)) : Affected V (code x) := by
  let C := convexHull ℝ (bits '' (V : Set (Corner n)))
  have hv : vertSet C = bits '' (V : Set (Corner n)) := binary_vertices V
  let p (u : vertSet B) : vertSet C :=
    ⟨bits (code u),by rw [hv]; exact ⟨_,m.mem u,rfl⟩⟩
  have ha := transported_adj φ hφ (p := p x) (q := p y) (m.value x) (m.value y) hadj
  exact affected_edge hs hv ha rfl rfl hc

/-- Under the distance-two and distance-four assumptions the number of
removed slots equals the number of affected singles marked twice. -/
theorem double_slack (hn : 1 ≤ n) (H : IntervalHull P Q B) (m : BinaryModel V φ B code)
    (hs : SeparatedHoles V paint)
    (hφ : B = φ '' convexHull ℝ (bits '' (V : Set (Corner n))))
    {ec : Fin b → Bool} {ed : Fin b → Euc n} (h : ParityOffers V φ B ec ed) :
    ∃ k, HasTwoListBaseCover Q k ∧ 2*slack B b ≤ slack Q k := by
  let T := H.singles.filter (fun x => Affected V (code x))
  let χ := fun x => parity (code x)
  have ht : ProperOnSingles H T χ := by
    refine ⟨Finset.filter_subset _ _,?_⟩
    intro x hx y _ hnx _ hadj heq
    exact hnx (Finset.mem_filter.mpr ⟨hx,affected_model m hs hφ hadj heq⟩)
  have hex (x : ↥T) : ∃ i, toggle (code x.val) i ∈ missing V :=
    (Finset.mem_filter.mp x.2).2
  choose idx hidx using hex
  let g (x : ↥T) := (x.val, paint (toggle (code x.val) (idx x)))
  let D := T.attach.image g
  have hcard : D.card = T.card := by
    have hi : Function.Injective g := fun _ _ h => Subtype.ext (congrArg Prod.fst h)
    rw [show D = T.attach.image g from rfl,Finset.card_image_of_injective _ hi,Finset.card_attach]
  have hsub : D ⊆ marks H.singles T χ := by
    intro xp hxp
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hxp
    exact (marks_mem ht.1 χ x.val _).mpr ⟨ht.1 x.2,Or.inl x.2⟩
  have hr (x p) (hxp : (x,p) ∈ D) : Removed V paint p (code x) := by
    obtain ⟨y,_,he⟩ := Finset.mem_image.mp hxp
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨idx y,hidx y,rfl⟩
  obtain ⟨k,hk,hs'⟩ := interval_remove hn H ht hsub (survive_removed H.target m hs h hr)
  rw [hcard,sub_add_cancel] at hs'
  exact ⟨k,hk,hs'⟩

theorem double_saving (hn : 1 ≤ n) (H : IntervalHull P Q B) (m : BinaryModel V φ B code)
    (hs : SeparatedHoles V paint)
    (hφ : B = φ '' convexHull ℝ (bits '' (V : Set (Corner n))))
    {ec : Fin b → Bool} {ed : Fin b → Euc n} (h : ParityOffers V φ B ec ed)
    (L : Euc (n+2) →ₗ[ℝ] Euc (n+1)) (hL : Function.Surjective L)
    {K : Set (Euc (n+2))} (hK : IsConvexBody K) (he : L '' K = Q) :
    (illuminationNumber K:ℤ) + 2*slack B b + ((shortCount L K + 1)/2:ℕ) ≤ 2^(n+2) := by
  obtain ⟨k,hk,hl⟩ := double_slack hn H m hs hφ h
  have hq : IsPolytope (L '' K) := he.symm ▸ H.poly
  have hcover : HasTwoListBaseCover (L '' K) k := by rw [he]; exact hk
  have hu := lift_two_lists L hL hK hq hcover
  rw [he] at hu
  unfold slack at hl ⊢
  rw [pow_succ (2:ℤ) (n+1)]
  omega

end Projection
