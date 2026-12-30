-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Blocks
public import Projection.AxisFill

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private theorem block_opposite_twice {r : ℕ} (s : Sign r) :
    opposite (opposite s) = s := by
  funext i
  simp [opposite]

private theorem block_cell_neg {r : ℕ} {A : Forms r} {s : Sign r}
    {u : Eucl r} (hu : InCell A s u) :
    InCell A (opposite s) (-u) := by
  refine ⟨by rw [norm_neg, hu.1], ?_⟩
  intro i
  have hi := hu.2 i
  rw [map_neg, Pi.neg_apply]
  cases h : s i <;> simpa [opposite, h] using hi

theorem place_cells {r : ℕ} (hr : 0 < r) {A : Forms r} {S : Finset (Sign r × Eucl r)}
    (hs : Cells A S) {ε : ℝ} (hε : 0 < ε) :
    ∃ v, Transversal true A v ∧ ∀ u ∈ S, ‖v u.1 - u.2‖ < ε := by
  classical
  obtain ⟨e, he⟩ := adapted A
  obtain ⟨d, hd, _⟩ := axis_placement hr A e he hε
  let p (s : Sign r) : Prop := ∃ i : ↥S, i.val.1 = s
  have hdisj (s : Sign r) (h : p s) : ¬ p (opposite s) := by
    obtain ⟨i, hi⟩ := h
    rintro ⟨j, hj⟩
    exact hs.2.2 j.val j.property i.val i.property
      (hj.trans (congrArg opposite hi).symm)
  have hfill (s : Sign r) :
      ∃ x : Eucl r, InCell A s x ∧
        ∀ u ∈ S, u.1 = s → ‖x - u.2‖ < ε := by
    by_cases h : p s
    · obtain ⟨i, hi⟩ := h
      subst s
      obtain ⟨x, hx, hclose⟩ := perturb_cell A (hs.1 i.val i.property) hε
      refine ⟨x, hx, ?_⟩
      intro u hu heq
      rw [hs.2.1 u hu i.val i.property heq]
      exact hclose
    · refine ⟨d s, hd.1 s, ?_⟩
      intro u hu heq
      exact (h ⟨⟨u, hu⟩, heq⟩).elim
  choose w hw using hfill
  let v (s : Sign r) : Eucl r :=
    if p s then w s
    else if p (opposite s) then -w (opposite s)
    else d s
  refine ⟨v, ⟨?_, ?_⟩, ?_⟩
  · intro s
    dsimp only [v]
    split
    · exact (hw s).1
    · split
      · have h := block_cell_neg (hw (opposite s)).1
        rw [block_opposite_twice] at h
        exact h
      · exact hd.1 s
  · intro _ s
    by_cases h : p s
    · simp only [v, block_opposite_twice, if_pos h, if_neg (hdisj s h)]
    · by_cases k : p (opposite s)
      · simp only [v, block_opposite_twice, if_pos k, if_neg h, neg_neg]
      · simp only [v, block_opposite_twice, if_neg h, if_neg k, hd.2 rfl s]
  · intro u hu
    have h : p u.1 := ⟨⟨u, hu⟩, rfl⟩
    simpa only [v, if_pos h] using (hw u.1).2 u hu rfl

end Projection
