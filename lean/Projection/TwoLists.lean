-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Line
public import Projection.Shorter
public import Projection.FinAverage
public import Projection.Composition

@[expose] public section
noncomputable section

open Set Filter MeasureTheory HadwigerChromatic
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic.ThreeDim

/-- The two-list lifting estimate of Lemma 3.5(b). The ceiling is
written using natural-number division. -/
theorem lift_two_lists {n : ℕ} (P : Euc (n+1) →ₗ[ℝ] Euc n) (hP : Function.Surjective P)
    {K : Set (Euc (n+1))} (hK : IsConvexBody K)
    (hpoly : IsPolytope (P '' K)) {b : ℕ} (hl : HasTwoListBaseCover (P '' K) b) :
    illuminationNumber K + (shortCount P K + 1) / 2 ≤ 2 * (vertSet (P '' K)).ncard + b := by
  let V := vertSet (P '' K)
  letI : Fintype V := hpoly.extremePoints_finite.fintype
  let zero : V → Prop := fun p => ¬ 0 < width P K p.1
  let mid : V → Prop := fun p => 0 < width P K p.1 ∧ short P K p.1
  obtain ⟨v, d, e, h, hd, he⟩ := hl
  have dis : ∀ p, zero p → ¬ mid p := fun _ hz hm => hz hm.1
  obtain ⟨c, hc⟩ := two_cost_average v zero mid dis e
  let W := Finset.univ.filter fun p : V => v p = c ∨ (¬zero p ∧ ¬mid p)
  let Z := Finset.univ.filter fun p : V => zero p ∨ (mid p ∧ v p ≠ c)
  let E := Finset.univ.filter fun j => e j = c
  let H := W.image d ∪ E.image h
  have hcard : H.card ≤ W.card + E.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  have hf : ∀ p ∈ Z, ∃ w, ∀ z ∈ fiber P K p.1, Illuminates K w z := by
    intro p hp
    rcases (Finset.mem_filter.mp hp).2 with hx | ⟨hx, _⟩
    · exact collapsed_light P hP hK p.2 hx
    · exact short_light P hP hK p.2 hx.2
  have hz : ∀ p : V, zero p → p ∈ Z := fun p hzero =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ p, Or.inl hzero⟩
  have hW (p : V) (hp : v p = c) : d p ∈ H :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem d
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hp⟩))
  have hh : ∀ p : V, p ∉ Z → ∃ u ∈ H, Illuminates (P '' K) u p.1 := by
    intro p hp
    refine ⟨d p, ?_, hd p⟩
    by_cases hv : v p = c
    · exact hW p hv
    · apply Finset.mem_union_left
      apply Finset.mem_image_of_mem
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨fun h0 => hp (hz p h0), ?_⟩⟩
      exact fun hm => hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hm,hv⟩⟩)
  have hnv : ∀ x ∈ P '' K \ V, ∃ u ∈ H, Illuminates (P '' K) u x := by
    intro x hx
    rcases he x hx c with ⟨p, hp, hu⟩ | ⟨j, hj, hu⟩
    · exact ⟨d p, hW p hp, hu⟩
    · exact ⟨h j, Finset.mem_union_right _ (Finset.mem_image_of_mem h
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)), hu⟩
  have h₁ := (lift_line P hP hK Z H hf hz hh hnv).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hcard) Z.card)
  rw [count_intermediate P, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact (Nat.add_le_add_right h₁ _).trans hc

/-- Line-projection bound for every binary-cube tower. -/
theorem lift_tower {n : ℕ} (P : Euc (n+1) →ₗ[ℝ] Euc n) (hP : Function.Surjective P)
    {K : Set (Euc (n+1))} (hK : IsConvexBody K)
    (hpoly : IsPolytope (P '' K)) (ht : IsBinaryCubeTower (P '' K)) :
    illuminationNumber K + (shortCount P K + 1) / 2 ≤ 2^(n+1) := by
  obtain ⟨b, hl, hb⟩ := thm_closed_cap_part_d ht
  simpa [pow_succ, Nat.mul_comm] using (lift_two_lists P hP hK hpoly hl).trans hb

/-- The illumination upper bounds in both parts of Theorem 1.1,
strict whenever an intermediate-length vertex fiber occurs. -/
theorem line_projections {n : ℕ} (hn : 1 ≤ n)
    (P : Euc (n+1) →ₗ[ℝ] Euc n) (hP : Function.Surjective P)
    {K : Set (Euc (n+1))} (hK : IsConvexBody K)
    (hq : IsCombinatorialCube (P '' K) ∨ IsAffineBinaryPolytope (P '' K)) :
    illuminationNumber K + (shortCount P K + 1) / 2 ≤ 2^(n+1) ∧
    illuminationNumber K ≤ 2^(n+1) ∧
    (0 < shortCount P K → illuminationNumber K < 2^(n+1)) ∧
    (IsParallelotope K → illuminationNumber K = 2^(n+1)) := by
  have h : illuminationNumber K + (shortCount P K + 1) / 2 ≤ 2^(n+1) := by
    rcases hq with hc | hb
    · exact lift_tower P hP hK hc.2.1 (.cube hn hc)
    · exact lift_tower P hP hK hb.2.1 (.binary hn hb)
  exact ⟨h, by omega, by omega, fun hp => IsParallelotope.illuminationNumber (by omega) hp⟩

end Projection
