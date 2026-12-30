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

theorem slot_bound (H : IntervalHull P Q B) (s : vertSet Q → Bool)
    (h : ∀ x y, H.base x = H.base y → s x = s y → x = y) :
    (vertSet Q).ncard + H.singles.card ≤ 2*(vertSet B).ncard := by
  classical
  letI : Fintype (vertSet Q) := H.poly.extremePoints_finite.fintype
  letI : Fintype (vertSet B) := H.basePoly.extremePoints_finite.fintype
  let tag : vertSet Q → Bool :=
    fun x => if H.base x ∈ H.singles then false else s x
  let f : Sum (vertSet Q) ↥H.singles → vertSet B × Bool :=
    Sum.elim (fun x => (H.base x, tag x)) (fun u => (u.1, true))
  have hleft : ∀ x y : vertSet Q,
      (H.base x, tag x) = (H.base y, tag y) → x = y := by
    intro x y he
    have hb : H.base x = H.base y := congrArg Prod.fst he
    have ht : tag x = tag y := congrArg Prod.snd he
    by_cases hx : H.base x ∈ H.singles
    · have hw := (H.mem_singles (H.base x)).mp hx
      have hy : P y.1 = (H.base x).1 :=
        congrArg (fun u : vertSet B => u.1) hb.symm
      apply Subtype.ext
      exact collapsed_fiber_eq P H.source hw
        ⟨x.2.1, rfl⟩ ⟨y.2.1, hy⟩
    · have hy : H.base y ∉ H.singles := by
        rw [← hb]
        exact hx
      apply h x y hb
      simpa only [tag, if_neg hx, if_neg hy] using ht
  have hsep : ∀ (x : vertSet Q) (u : ↥H.singles),
      (H.base x, tag x) ≠ (u.1, true) := by
    intro x u he
    have hb : H.base x = u.1 := congrArg Prod.fst he
    have ht : tag x = true := congrArg Prod.snd he
    have hx : H.base x ∈ H.singles := by
      rw [hb]
      exact u.2
    have ht' : tag x = false := if_pos hx
    have hbad : false = true := ht'.symm.trans ht
    cases hbad
  have hinj : Function.Injective f := by
    rintro (x | u) (y | v) he
    · exact congrArg Sum.inl (hleft x y he)
    · exact (hsep x v he).elim
    · exact (hsep y u he.symm).elim
    · change (u.1, true) = (v.1, true) at he
      have huv : u.1 = v.1 := congrArg Prod.fst he
      exact congrArg Sum.inr (Subtype.ext huv)
  have hQ : Fintype.card (vertSet Q) = (vertSet Q).ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hB : Fintype.card (vertSet B) = (vertSet B).ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  rw [Nat.mul_comm]
  simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe,
    Fintype.card_bool, hQ, hB] using Fintype.card_le_of_injective f hinj

end Projection
