-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.SlotTools
public import Projection.ColumnMove
public import Projection.ColumnUnique
public import Projection.ColumnLift
public import Projection.ColumnSlots
public import Projection.MarkGroups
public import Projection.DescendEdge
public import Projection.CoreTower

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic

variable {n : ℕ} {P : Euc (n+1) →ₗ[ℝ] Euc n}
    {Q : Set (Euc (n+1))} {B : Set (Euc n)}

variable {b : ℕ}

theorem orient_unit (v : LinearMap.ker P) (hv : ‖v‖ = 1) (s : Bool) :
    ‖orient v s‖ = 1 := by cases s <;> simp [orient,hv]

theorem endpoint_tags (H : IntervalHull P Q B) (v : LinearMap.ker P)
    (hv : ‖v‖ = 1) :
    ∃ s : vertSet Q → Bool,
      (∀ x, H.base x ∉ H.singles → CanMove Q x.val (orient v (s x)).val) ∧
      ∀ x y, H.base x = H.base y → s x = s y → x = y := by
  have htag (x : vertSet Q) : ∃ c, H.base x ∉ H.singles → CanMove Q x.val (orient v c).val := by
    by_cases h : H.base x ∈ H.singles
    · exact ⟨false,fun hx => (hx h).elim⟩
    have hw : 0 < width P Q (P x.val) := not_not.mp (mt (H.mem_singles (H.base x)).mpr h)
    obtain ⟨c,hc⟩ := choose_move H v hv x.2.1 hw
    exact ⟨c,fun _ => hc⟩
  choose s hs using htag
  refine ⟨s,hs,?_⟩
  intro x y hxy he
  by_cases h : H.base x ∈ H.singles
  · apply Subtype.ext
    exact collapsed_fiber_eq P H.source ((H.mem_singles _).mp h)
      ⟨x.2.1,rfl⟩ ⟨y.2.1,congrArg Subtype.val hxy.symm⟩
  · have hy := hs y (hxy ▸ h)
    rw [← he] at hy
    exact same_move H hxy (orient_unit v hv _) (hs x h) hy

def pickSlot (H : IntervalHull P Q B) (χ color : vertSet B → Bool)
    (s : vertSet Q → Bool) (x : vertSet Q) : Slot B b :=
  if H.base x ∈ H.singles then Sum.inr (Sum.inr (H.base x,χ (H.base x)))
  else Sum.inl (H.base x, xor (color (H.base x)) (s x))

theorem picks_injective (H : IntervalHull P Q B) (χ color : vertSet B → Bool)
    {s : vertSet Q → Bool} (hs : ∀ x y, H.base x = H.base y → s x = s y → x = y) :
    Function.Injective (pickSlot (b := b) H χ color s) := by
  intro x y he
  unfold pickSlot at he
  split_ifs at he with hx hy hy
  · have heq := congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj he))
    apply Subtype.ext
    exact collapsed_fiber_eq P H.source ((H.mem_singles _).mp hx)
      ⟨x.2.1,rfl⟩ ⟨y.2.1,congrArg Subtype.val heq.symm⟩
  · obtain ⟨h,h'⟩ := Prod.mk.inj (Sum.inl.inj he)
    apply hs x y h
    rw [h] at h'
    exact (show ∀ a b c : Bool, xor a b = xor a c → b = c by decide) _ _ _ h'

theorem slot_endpoint (H : IntervalHull P Q B)
    {T : Finset (vertSet B)} {χ : vertSet B → Bool} (hT : ProperOnSingles H T χ)
    (color : vertSet B → Bool) (d : vertSet B → Euc n)
    (ec : Fin b → Bool) (ed : Fin b → Euc n) (f : vertSet B → Euc (n+1))
    (v : LinearMap.ker P) (lift : Euc n → Euc (n+1))
    (hv : ‖v‖ = 1) (hlift : ∀ u, P (lift u) = u)
    (hd : ∀ u : vertSet B, Illuminates B (d u) u.val)
    (hf : ∀ x : vertSet Q, H.base x ∈ H.singles → Illuminates Q (f (H.base x)) x.val)
    (D : Finset (vertSet B × Bool)) (hD : D ⊆ marks H.singles T χ)
    {s : vertSet Q → Bool} (hs : ∀ x, H.base x ∉ H.singles →
      CanMove Q x.val (orient v (s x)).val) (x : vertSet Q) :
    pickSlot H χ color s x ∈ slotList H b T χ D ∧
    ∀ᶠ k in atTop, Illuminates Q
      (slotDirection color d ec ed f v lift k (pickSlot H χ color s x)) x.val := by
  unfold pickSlot
  split_ifs with h
  · exact ⟨(slot_single_mem H T χ D _).mpr ((marks_mem hT.1 χ _ _).mpr ⟨h,Or.inr rfl⟩),
      Eventually.of_forall fun _ => hf x h⟩
  · refine ⟨(slot_vert_mem H T χ D _).mpr
      (fun h' => h ((marks_mem hT.1 χ _ _).mp (hD h')).1),?_⟩
    have hm := move_margin H (orient_unit v hv _) (hs x h)
    have hh := tilt_along H lift hlift x.2.1 (hd (H.base x)) (orient_unit v hv _) hm
    simpa only [slotDirection,show ∀ a c : Bool, xor a (xor a c) = c by decide] using hh

theorem slot_edge (H : IntervalHull P Q B)
    {T : Finset (vertSet B)} {χ : vertSet B → Bool} (hT : ProperOnSingles H T χ)
    (color : vertSet B → Bool) (d : vertSet B → Euc n)
    (ec : Fin b → Bool) (ed : Fin b → Euc n) (f : vertSet B → Euc (n+1))
    (v : LinearMap.ker P) (lift : Euc n → Euc (n+1))
    (hv : ‖v‖ = 1) (hlift : ∀ u, P (lift u) = u)
    (hd : ∀ u : vertSet B, Illuminates B (d u) u.val)
    (hf : ∀ x : vertSet Q, H.base x ∈ H.singles → Illuminates Q (f (H.base x)) x.val)
    (D : Finset (vertSet B × Bool)) (hD : D ⊆ marks H.singles T χ)
    (hkeep : Survives B color ec ed D)
    {s : vertSet Q → Bool} (hs : ∀ x, H.base x ∉ H.singles →
      CanMove Q x.val (orient v (s x)).val)
    (hinj : ∀ x y, H.base x = H.base y → s x = s y → x = y)
    (x y : vertSet Q) (hadj : (polytopeGraph Q).Adj x y) (p : Bool) :
    ∀ᶠ k in atTop, ∃ i ∈ slotList H b T χ D, slotColor i = p ∧
      Illuminates Q (slotDirection color d ec ed f v lift k i) (half x.val y.val) := by
  let F := slotDirection color d ec ed f v lift
  let L := slotList H b T χ D
  let m := half x.val y.val
  obtain ⟨hm,hx,hy⟩ := half_in_face H.source x.2.1 y.2.1
  have hpoint (z : vertSet Q) (hz : z.val ∈ minExposedFace Q m)
      (i : Slot B b) (hi : i ∈ L) (hcol : slotColor i = p)
      (he : ∀ᶠ k in atTop, Illuminates Q (F k i) z.val) :
      ∀ᶠ k in atTop, ∃ j ∈ L, slotColor j = p ∧ Illuminates Q (F k j) m :=
    he.mono fun k h => ⟨i,hi,hcol,illuminates_of_minExposedFace H.source
      (H.source.extremePoints_subset_frontier z.2) hm hz h⟩
  have hmarked (z : vertSet Q) (hz : z.val ∈ minExposedFace Q m)
      (h : (H.base z,p) ∈ marks H.singles T χ) :
      ∀ᶠ k in atTop, ∃ j ∈ L, slotColor j = p ∧ Illuminates Q (F k j) m :=
    hpoint z hz (.inr (.inr (H.base z,p))) ((slot_single_mem H T χ D _).mpr h) rfl
      (Eventually.of_forall fun _ => hf z ((marks_mem hT.1 χ _ _).mp h).1)
  by_cases hmx : (H.base x,p) ∈ marks H.singles T χ
  · exact hmarked x hx hmx
  by_cases hmy : (H.base y,p) ∈ marks H.singles T χ
  · exact hmarked y hy hmy
  have hne : x ≠ y := fun he => hadj.1 (congrArg Subtype.val he)
  by_cases hxy : H.base x = H.base y
  · have hnx : H.base x ∉ H.singles := by
      intro h
      apply hne
      apply Subtype.ext
      exact collapsed_fiber_eq P H.source ((H.mem_singles _).mp h)
        ⟨x.2.1,rfl⟩ ⟨y.2.1,congrArg Subtype.val hxy.symm⟩
    have hy' : H.base y ∉ H.singles := hxy ▸ hnx
    have hdiff : s x ≠ s y := fun h => hne (hinj _ _ hxy h)
    have htag : slotColor (pickSlot (b := b) H χ color s x) = p ∨
        slotColor (pickSlot (b := b) H χ color s y) = p := by
      simp only [pickSlot,ite_eq_right hnx,ite_eq_right hy',slotColor,hxy]
      exact (show ∀ a b c d : Bool, a ≠ b → xor c a = d ∨ xor c b = d by decide)
        _ _ _ _ hdiff
    have he := slot_endpoint H hT color d ec ed f v lift hv hlift hd hf D hD hs
    rcases htag with h|h
    · exact hpoint x hx _ (he x).1 h (he x).2
    · exact hpoint y hy _ (he y).1 h (he y).2
  have hp : P m = half (H.base x).val (H.base y).val := by
    simp [m,half,IntervalHull.base]
  by_cases hw : 0 < width P Q (P m)
  · obtain ⟨a,ha⟩ := choose_move H v hv hm hw
    have htilt (u) (hu : Illuminates B u (P m)) :=
      tilt_along H lift hlift hm hu (orient_unit v hv a)
        (move_margin H (orient_unit v hv a) ha)
    have hcancel : xor (xor a p) p = a := by cases a <;> cases p <;> decide
    rcases hkeep (H.base x) (H.base y) hxy p (fun h => hmx (hD h))
      (fun h => hmy (hD h)) (xor a p) with ⟨r,hr,hc,hr'⟩ | ⟨j,hc,hl⟩
    · have hlight : Illuminates B (d r) (P m) := by
        rw [hp]
        letI : Nontrivial (Euc n) := ⟨⟨d r,0,(hd r).1⟩⟩
        exact illuminates_of_minExposedFace H.target
          (H.target.extremePoints_subset_frontier r.2)
          (half_in_face H.target (H.base x).2.1 (H.base y).2.1).1 hr' (hd r)
      filter_upwards [htilt _ hlight] with k hk
      refine ⟨.inl (r,p),(slot_vert_mem H T χ D _).mpr hr,rfl,?_⟩
      simpa only [slotDirection,hc,hcancel] using hk
    · rw [← hp] at hl
      filter_upwards [htilt _ hl] with k hk
      refine ⟨.inr (.inl (j,p)),slot_extra_mem H T χ D _,rfl,?_⟩
      simpa only [slotDirection,hc,hcancel] using hk
  · have had := descend_edge H hadj hxy hw
    have hsing (z : vertSet Q) (hz : z = x ∨ z = y) : H.base z ∈ H.singles := by
      rw [H.mem_singles]
      intro hwz
      obtain ⟨w,hw',hwne⟩ := exists_other_of_width_pos P z.2.1 hwz
      have hmid (u t : Euc (n+1)) (hu : u ∈ Q) (ht : t ∈ Q) 
          (he' : P u + P t = P x.val + P y.val) : half u t = m := by
        apply collapsed_fiber_eq P H.source hw
        · exact ⟨(half_in_face H.source hu ht).1,by change P (half u t) = P m; simp only [m,half,map_smul,map_add,he']⟩
        · exact ⟨hm,rfl⟩
      have he : P w = P z := hw'.2
      rcases hz with rfl|rfl
      · have heq := hmid w y.val hw'.1 y.2.1 (by rw [he])
        exact hwne (add_right_cancel (smul_right_injective _ (by norm_num : (1/2:ℝ) ≠ 0) heq))
      · have heq := hmid w x.val hw'.1 x.2.1 (by rw [he,add_comm])
        have hsum : w + x.val = x.val + z.val := smul_right_injective _
          (by norm_num : (1/2:ℝ) ≠ 0) heq
        exact hwne (add_right_cancel (hsum.trans (add_comm _ _)))
    have hx' := hsing x (Or.inl rfl)
    have hy' := hsing y (Or.inr rfl)
    rw [marks_mem hT.1] at hmx hmy
    have h₁ := not_or.mp (fun h => hmx ⟨hx',h⟩)
    have h₂ := not_or.mp (fun h => hmy ⟨hy',h⟩)
    exact (hT.2 _ hx' _ hy' h₁.1 h₂.1 had
      ((show ∀ a b c : Bool, a ≠ c → b ≠ c → a = b by decide) _ _ _ h₁.2 h₂.2)).elim

end Projection
