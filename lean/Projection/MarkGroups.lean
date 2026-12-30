-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.IntervalHull

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

theorem marks_mem {V : Type} {Z T : Finset V} (hT : T ⊆ Z) (χ : V → Bool) (x : V) (p : Bool) :
    (x,p) ∈ marks Z T χ ↔ Marked Z T χ x p := by
  unfold marks Marked
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
      cases he
      exact ⟨hy, Or.inr rfl⟩
    · obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
      cases he
      exact ⟨hT hy, Or.inl hy⟩
  · rintro ⟨hx, hp⟩
    apply Finset.mem_union.mpr
    by_cases he : χ x = p
    · exact Or.inl (Finset.mem_image.mpr ⟨x, hx, Prod.ext rfl he⟩)
    · have ht : x ∈ T := hp.resolve_right he
      have hflip : (!χ x) = p := by
        revert he
        cases χ x <;> cases p <;> simp
      exact Or.inr (Finset.mem_image.mpr ⟨x, ht, Prod.ext rfl hflip⟩)

theorem group_pick {V : Type} (Z T : Finset V) (χ color : V → Bool) :
    ∃ D : Finset (V × Bool), D ⊆ marks Z T χ ∧ D.card = (groups Z T χ color).card ∧
      ∀ x y p, (x,p) ∈ D → (y,p) ∈ D → color x = color y → x = y := by
  let G := groups Z T χ color
  let f : V × Bool → Bool × Bool := fun xp => (xp.2, color xp.1)
  have hpre : ∀ g : ↥G, ∃ a ∈ marks Z T χ, f a = g.val := by
    intro g
    exact Finset.mem_image.mp (show g.val ∈ (marks Z T χ).image f from g.property)
  choose pick hpick hright using hpre
  have hinj : Function.Injective pick := by
    intro a b hab
    apply Subtype.ext
    exact (hright a).symm.trans ((congrArg f hab).trans (hright b))
  refine ⟨G.attach.image pick, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp ha
    exact hpick g
  · calc
      (G.attach.image pick).card = G.attach.card :=
        Finset.card_image_iff.mpr hinj.injOn
      _ = (groups Z T χ color).card := by simp only [Finset.card_attach, G]
  · intro x y p hx hy hxy
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hx
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hy
    have hab : a = b := by
      apply Subtype.ext
      rw [← hright a, ← hright b, ha, hb]
      exact Prod.ext rfl hxy
    exact congrArg Prod.fst (ha.symm.trans ((congrArg pick hab).trans hb))

end Projection
