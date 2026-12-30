-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.IntervalHull

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic

variable {n : ℕ} {P : Euc (n+1) →ₗ[ℝ] Euc n}
    {Q : Set (Euc (n+1))} {B : Set (Euc n)}

variable {b : ℕ}

abbrev Slot (B : Set (Euc n)) (b : ℕ) :=
  (vertSet B × Bool) ⊕ ((Fin b × Bool) ⊕ (vertSet B × Bool))

def slotColor : Slot B b → Bool
  | .inl x => x.2
  | .inr (.inl x) => x.2
  | .inr (.inr x) => x.2

def slotDirection (color : vertSet B → Bool) (d : vertSet B → Euc n)
    (ec : Fin b → Bool) (ed : Fin b → Euc n) (f : vertSet B → Euc (n+1))
    (v : LinearMap.ker P) (lift : Euc n → Euc (n+1)) (k : ℕ) :
    Slot B b → Euc (n+1)
  | .inl (x,p) => (orient v (xor (color x) p)).val + (1/((k:ℝ)+1)) • lift (d x)
  | .inr (.inl (j,p)) => (orient v (xor (ec j) p)).val + (1/((k:ℝ)+1)) • lift (ed j)
  | .inr (.inr (x,_)) => f x

def slotList (H : IntervalHull P Q B) (b : ℕ) (T : Finset (vertSet B))
    (χ : vertSet B → Bool) (D : Finset (vertSet B × Bool)) : Finset (Slot B b) :=
  letI : Fintype (vertSet B) := H.basePoly.extremePoints_finite.fintype
  (Finset.univ \ D).disjSum (Finset.univ.disjSum (marks H.singles T χ))

private theorem marks_card {V : Type} (Z T : Finset V) (χ : V → Bool) :
    (marks Z T χ).card ≤ Z.card + T.card :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)

theorem slot_count (H : IntervalHull P Q B) (T : Finset (vertSet B))
    (χ : vertSet B → Bool) (D : Finset (vertSet B × Bool)) :
    (slotList H b T χ D).card + D.card ≤
      2*(vertSet B).ncard + 2*b + H.singles.card + T.card := by
  letI : Fintype (vertSet B) := H.basePoly.extremePoints_finite.fintype
  have hmark := marks_card H.singles T χ
  have hD := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D)
  rw [Finset.card_univ,Fintype.card_prod,Fintype.card_bool] at hD
  rw [slotList,Finset.card_disjSum,Finset.card_disjSum,
    Finset.card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    ← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  omega

@[simp] theorem slot_vert_mem (H : IntervalHull P Q B) (T : Finset (vertSet B))
    (χ : vertSet B → Bool) (D : Finset (vertSet B × Bool)) (xp) :
    Sum.inl xp ∈ slotList H b T χ D ↔ xp ∉ D := by
  letI : Fintype (vertSet B) := H.basePoly.extremePoints_finite.fintype
  simp [slotList]

@[simp] theorem slot_extra_mem (H : IntervalHull P Q B) (T : Finset (vertSet B))
    (χ : vertSet B → Bool) (D : Finset (vertSet B × Bool)) (jp) :
    Sum.inr (Sum.inl jp) ∈ slotList H b T χ D := by
  letI : Fintype (vertSet B) := H.basePoly.extremePoints_finite.fintype
  simp [slotList]

@[simp] theorem slot_single_mem (H : IntervalHull P Q B) (T : Finset (vertSet B))
    (χ : vertSet B → Bool) (D : Finset (vertSet B × Bool)) (xp) :
    Sum.inr (Sum.inr xp) ∈ slotList H b T χ D ↔ xp ∈ marks H.singles T χ := by
  letI : Fintype (vertSet B) := H.basePoly.extremePoints_finite.fintype
  simp [slotList]

end Projection
