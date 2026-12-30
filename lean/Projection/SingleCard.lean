-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Setup

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic

theorem hit_erase {n r : ℕ} {P : Euc (n+r) →ₗ[ℝ] Euc n}
    {K : Set (Euc (n+r))} (hB : IsConvexBody (P '' K)) (hpoly : IsPolytope (P '' K))
    {V : Finset (Euc n)} (hV : (V : Set (Euc n)) = vertSet (P '' K)) (p : Euc n) :
    Hits P K (V.erase p) := by
  intro x hx hnv
  have hsub :
      P '' {z ∈ K.extremePoints ℝ | P z ∉ vertSet (P '' K)} ⊆ P '' K := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hz.1.1, rfl⟩
  have hxB : x ∈ P '' K := closure_minimal hsub hB.isClosed hx
  obtain ⟨a, b, hab, ha, hb⟩ :=
    exists_edge_in_minExposedFace hB hpoly hxB hnv
  have hne : a.val ≠ b.val := hab.1
  have hmem : ∀ v : vertSet (P '' K), v.val ∈ V := by
    intro v
    change v.val ∈ (V : Set (Euc n))
    rw [hV]
    exact v.property
  by_cases hap : a.val = p
  · have hbp : b.val ≠ p := fun he => hne (hap.trans he.symm)
    exact ⟨b.val, Finset.mem_erase.mpr ⟨hbp, hmem b⟩, hb⟩
  · exact ⟨a.val, Finset.mem_erase.mpr ⟨hap, hmem a⟩, ha⟩

theorem single_forces {n r : ℕ} {P : Euc (n+r) →ₗ[ℝ] Euc n}
    {K : Set (Euc (n+r))} (hB : IsConvexBody (P '' K)) (hpoly : IsPolytope (P '' K))
    {V : Finset (Euc n)} (hV : (V : Set (Euc n)) = vertSet (P '' K))
    (hv : V.card ≤ 2^n) {C A : Euc n → ℕ} (hc : ∀ p ∈ V, C p ≤ 2^r)
    (h : ∀ S : Finset (Euc n), S ⊆ V → Hits P K S →
      illuminationNumber K ≤ ∑ p ∈ V, if p ∈ S then C p else A p) :
    illuminationNumber K ≤ 2^(n+r) ∧
    (illuminationNumber K = 2^(n+r) → ∀ p ∈ V, 2^r ≤ A p) := by
  have hsum : (∑ _p ∈ V, (2 : ℕ)^r) ≤ 2^(n+r) := by
    calc
      (∑ _p ∈ V, (2 : ℕ)^r) = V.card * 2^r := by
        simp [smul_eq_mul]
      _ ≤ 2^n * 2^r := Nat.mul_le_mul_right _ hv
      _ = 2^(n+r) := (pow_add 2 n r).symm
  have hAll : Hits P K V := by
    intro x hx hnv
    obtain ⟨q, hq, hface⟩ := hit_erase hB hpoly hV 0 x hx hnv
    exact ⟨q, (Finset.mem_erase.mp hq).2, hface⟩
  constructor
  · calc
      illuminationNumber K ≤ ∑ p ∈ V, if p ∈ V then C p else A p :=
        h V (by intro p hp; exact hp) hAll
      _ ≤ ∑ _p ∈ V, (2 : ℕ)^r := by
        apply Finset.sum_le_sum
        intro p hp
        rw [if_pos hp]
        exact hc p hp
      _ ≤ 2^(n+r) := hsum
  · intro heq p hp
    by_contra hsmall
    have hlt : A p < 2^r := lt_of_not_ge hsmall
    have hstrict :
        (∑ q ∈ V, if q ∈ V.erase p then C q else A q) <
          ∑ _q ∈ V, (2 : ℕ)^r := by
      apply Finset.sum_lt_sum
      · intro q hq
        by_cases hqp : q = p
        · subst q
          simpa using hlt.le
        · rw [if_pos (Finset.mem_erase.mpr ⟨hqp, hq⟩)]
          exact hc q hq
      · refine ⟨p, hp, ?_⟩
        simpa using hlt
    have hbound := h (V.erase p) (Finset.erase_subset p V)
      (hit_erase hB hpoly hV p)
    have hcontra : illuminationNumber K < 2^(n+r) :=
      lt_of_le_of_lt hbound (lt_of_lt_of_le hstrict hsum)
    exact (ne_of_lt hcontra) heq

end Projection
