-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.IntervalHull
public import Projection.CoreTower
public import Projection.HalfFace

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic HadwigerChromatic.ThreeDim
variable {n : ℕ} {B : Set (Euc n)}

private lemma bool_eq_of_ne_same {a b c : Bool} (ha : a ≠ c) (hb : b ≠ c) :
    a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem lists_of_pair {b : ℕ} (hn : 1 ≤ n) (hB : IsConvexBody B) (hp : IsPolytope B)
    {color : vertSet B → Bool} {ec : Fin b → Bool} {ed : Fin b → Euc n}
    (h : PairSource B color ec ed) :
    HasTwoListBaseCover B b := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨y, hy⟩ := hB.interior_nonempty
  let d : vertSet B → Euc n := fun p => y - p.1
  have hfr (p : vertSet B) : p.1 ∈ frontier B :=
    hB.extremePoints_subset_frontier p.2
  have hd (p : vertSet B) : Illuminates B (d p) p.1 := by
    change Illuminates B (y - p.1) p.1
    refine ⟨sub_ne_zero.mpr ?_, 1, zero_lt_one, ?_⟩
    · intro he
      have hfp := hfr p
      rw [hB.frontier_eq_sdiff] at hfp
      exact hfp.2 (he ▸ hy)
    · rw [one_smul, add_comm, sub_add_cancel]
      exact hy
  refine ⟨color, d, ec, ed, hd, ?_⟩
  intro x hx c
  obtain ⟨p, q, hadj, hpx, hqx⟩ :=
    exists_edge_in_minExposedFace hB hp hx.1 hx.2
  obtain ⟨hm, hpm, hqm⟩ :=
    half_in_face hB (hB.frontier_subset (hfr p)) (hB.frontier_subset (hfr q))
  have serve (r : vertSet B) (hr : r.1 ∈ minExposedFace B (half p.1 q.1)) :
      Illuminates B (d r) x := by
    apply half_light hB hx.1 p q hpx hqx
    exact illuminates_of_minExposedFace hB (hfr r) hm hr (hd r)
  by_cases hpc : color p = c
  · exact Or.inl ⟨p, hpc, serve p hpm⟩
  by_cases hqc : color q = c
  · exact Or.inl ⟨q, hqc, serve q hqm⟩
  have heq : color p = color q := bool_eq_of_ne_same hpc hqc
  rcases h p q hadj.ne heq with
    ⟨r, t, _, hr, _, hrm, _⟩ | ⟨i, hi, hil⟩
  · exact Or.inl ⟨r, bool_eq_of_ne_same hr (Ne.symm hpc), serve r hrm⟩
  · exact Or.inr ⟨i, bool_eq_of_ne_same hi (Ne.symm hpc),
      half_light hB hx.1 p q hpx hqx hil⟩

end Projection
