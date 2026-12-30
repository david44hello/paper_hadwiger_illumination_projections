-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.CutSigns
public import Projection.CutBoth
public import Projection.CutOpen

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r : ℕ}

/-- Count sign cells by the coordinate sections that meet an open convex set.
J is the set of coordinates already fixed to zero. -/
theorem section_count (A : Forms r) {C : Set (Eucl r)}
    (ho : IsOpen C) (hc : Convex ℝ C) (U J : Finset (Fin r)) (hd : Disjoint U J) :
    (openCells A C U J).card = (sectionsMet A C U J).card := by
  induction U using Finset.induction_on generalizing J with
  | empty =>
    have he : openCells A C ∅ J = sectionsMet A C ∅ J := by
      ext s
      simp only [openCells,sectionsMet,Finset.mem_filter,Finset.mem_powerset]
      by_cases h : s = ∅
      · subst s
        simp
      · simp [h]
    rw [he]
  | @insert i U hi ih =>
    have h := Finset.disjoint_insert_left.mp hd
    have he : sideCells A C U J i true ∩ sideCells A C U J i false =
        openCells A C U (insert i J) := by
      refine Finset.Subset.antisymm (meet_both A hc) ?_
      exact fun _ hx => Finset.mem_inter.mpr
        ⟨split_zero A ho hi h.1 true hx,split_zero A ho hi h.1 false hx⟩
    have hcard := Finset.card_union_add_card_inter
      (sideCells A C U J i true) (sideCells A C U J i false)
    rw [he,at_least_one A ho hi h.1,ih J h.2,ih _ (Finset.disjoint_insert_right.mpr ⟨hi,h.2⟩)]
      at hcard
    rw [open_split A hi,sections_split A hi]
    omega

theorem orthant_count (A : Forms r) {C : Set (Eucl r)} (ho : IsOpen C) (hc : Convex ℝ C) :
    (openCells A C Finset.univ ∅).card = (sectionsMet A C Finset.univ ∅).card :=
  section_count A ho hc _ _ (by simp)

end Projection
