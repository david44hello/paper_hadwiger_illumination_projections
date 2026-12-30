-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Composition

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic

lemma illuminates_of_minExposedFace {n : ℕ}
    {B : Set (Euc n)} (hB : IsConvexBody B)
    {p x u : Euc n} (hp : p ∈ frontier B) (hx : x ∈ B)
    (hface : p ∈ minExposedFace B x) (hu : Illuminates B u p) :
    Illuminates B u x := by
  by_cases hxi : x ∈ interior B
  · exact illuminates_of_mem_interior hu.1 hxi
  have hxf : x ∈ frontier B := by
    rw [hB.frontier_eq_sdiff]
    exact ⟨hx, hxi⟩
  apply (illuminates_iff_forall_outwardNormal_neg hB hxf hu.1).2
  intro N hN
  let F : Set (Euc n) := {z ∈ B | ∀ w ∈ B, N w ≤ N z}
  have hF : IsExposedFace B F := by
    exact ⟨fun _ hz => hz.1, N, rfl⟩
  have hxF : x ∈ F := ⟨hx, hN.2.2⟩
  have hpF : p ∈ F := by
    unfold minExposedFace at hface
    exact Set.mem_sInter.mp hface F ⟨hF, hxF⟩
  have hNp : IsOutwardNormal B p N := ⟨hpF.1, hN.2.1, hpF.2⟩
  exact (illuminates_iff_forall_outwardNormal_neg hB hp hu.1).1 hu N hNp

theorem bipartite_deletion_lists {n : ℕ} (hn : 1 ≤ n) {B : Set (Euc n)}
    (hB : IsConvexBody B) (hpoly : IsPolytope B)
    (T : Finset (vertSet B)) (color : vertSet B → Bool)
    (h : ∀ p q, p ∉ T → q ∉ T → (polytopeGraph B).Adj p q → color p ≠ color q) :
    HasTwoListBaseCover B T.card := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨y, hy⟩ := hB.interior_nonempty
  let vDir : vertSet B → Euc n := fun p => y - p.1
  have hfront : ∀ p : vertSet B, p.1 ∈ frontier B :=
    fun p => hB.extremePoints_subset_frontier p.2
  have hv : ∀ p : vertSet B, Illuminates B (vDir p) p.1 := by
    intro p
    have hp := hfront p
    rw [hB.frontier_eq_sdiff] at hp
    have hne : y ≠ p.1 := by
      intro he
      exact hp.2 (he ▸ hy)
    refine ⟨sub_ne_zero.mpr hne, 1, zero_lt_one, ?_⟩
    change p.1 + (1 : ℝ) • (y - p.1) ∈ interior B
    rw [one_smul, add_comm, sub_add_cancel]
    exact hy
  let extra : Fin T.card → vertSet B := fun i => (T.equivFin.symm i).1
  refine ⟨color, vDir, (fun i => !(color (extra i))),
    (fun i => vDir (extra i)), hv, ?_⟩
  intro x hx c
  obtain ⟨p, q, hadj, hp, hq⟩ :=
    exists_edge_in_minExposedFace hB hpoly hx.1 hx.2
  have hlight : ∀ r : vertSet B, r.1 ∈ minExposedFace B x →
      Illuminates B (vDir r) x := by
    intro r hr
    exact illuminates_of_minExposedFace hB (hfront r) hx.1 hr (hv r)
  by_cases hpc : color p = c
  · exact Or.inl ⟨p, hpc, hlight p hp⟩
  by_cases hqc : color q = c
  · exact Or.inl ⟨q, hqc, hlight q hq⟩
  right
  have hbool : ∀ a b d : Bool, a ≠ d → b ≠ d → a = b ∧ (!a) = d := by
    decide
  obtain ⟨heq, hflip⟩ := hbool (color p) (color q) c hpc hqc
  have hdel : ∃ r : vertSet B, r ∈ T ∧ color r = color p ∧
      r.1 ∈ minExposedFace B x := by
    by_cases hpT : p ∈ T
    · exact ⟨p, hpT, rfl, hp⟩
    have hqT : q ∈ T := by
      by_contra hqT
      exact h p q hpT hqT hadj heq
    exact ⟨q, hqT, heq.symm, hq⟩
  obtain ⟨r, hrT, hrc, hrface⟩ := hdel
  let j : Fin T.card := T.equivFin ⟨r, hrT⟩
  have hj : extra j = r := by
    simp [extra, j]
  refine ⟨j, ?_⟩
  change (!(color (extra j))) = c ∧ Illuminates B (vDir (extra j)) x
  rw [hj, hrc]
  exact ⟨hflip, hlight r hrface⟩

end Projection
