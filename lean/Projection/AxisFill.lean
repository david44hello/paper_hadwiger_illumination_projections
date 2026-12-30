-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.PerturbCell
public import Projection.CellMatch

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private theorem axis_opposite_twice {r : ℕ} (s : Sign r) :
    opposite (opposite s) = s := by
  funext i
  simp [opposite]

private theorem axis_cell_neg {r : ℕ} {A : Forms r} {s : Sign r}
    {u : Eucl r} (hu : InCell A s u) :
    InCell A (opposite s) (-u) := by
  refine ⟨(norm_neg u).trans hu.1, ?_⟩
  intro i
  have hi := hu.2 i
  rw [map_neg, Pi.neg_apply]
  cases hsi : s i <;> simp [opposite, hsi] at hi ⊢ <;> linarith

private theorem axis_default_transversal {r : ℕ} (hr : 0 < r) (A : Forms r) :
    ∃ f, Transversal true A f := by
  choose w hw using open_cell_nonempty hr A
  let k : Fin r := ⟨0, hr⟩
  let f : Sign r → Eucl r :=
    fun t => if t k then w t else -w (opposite t)
  refine ⟨f, ?_, ?_⟩
  · intro t
    dsimp only [f]
    split
    · exact hw t
    · simpa only [axis_opposite_twice] using
        axis_cell_neg (hw (opposite t))
  · intro _ t
    dsimp only [f]
    rw [axis_opposite_twice]
    cases ht : t k <;> simp [opposite, ht]

theorem axis_placement {r : ℕ} (hr : 0 < r) (A : Forms r)
    (e : OrthonormalBasis (Fin r) ℝ (Eucl r))
    (h : ∀ i j, i < j → A (e i) j = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ v, Transversal true A v ∧ ∀ i, ∃ s, ‖v s - e i‖ < ε := by
  obtain ⟨s, hs, hinj, hdis⟩ := distinct_labels hr A e h
  choose x hx hnear using fun i => perturb_cell A (hs i) hε
  obtain ⟨f, hfcell, hfsymm⟩ := axis_default_transversal hr A
  let v : Sign r → Eucl r := fun t =>
    if ht : ∃ i, s i = t then
      x (Classical.choose ht)
    else if ho : ∃ i, s i = opposite t then
      -x (Classical.choose ho)
    else
      f t
  have hv : ∀ i, v (s i) = x i := by
    intro i
    have hit : ∃ j, s j = s i := ⟨i, rfl⟩
    dsimp only [v]
    rw [dif_pos hit]
    exact congrArg x (hinj (Classical.choose_spec hit))
  have hvo : ∀ i, v (opposite (s i)) = -x i := by
    intro i
    have miss : ¬ ∃ j, s j = opposite (s i) := by
      rintro ⟨j, hj⟩
      exact hdis j i hj
    have hit : ∃ j, s j = opposite (opposite (s i)) :=
      ⟨i, (axis_opposite_twice (s i)).symm⟩
    have hj : Classical.choose hit = i :=
      hinj ((Classical.choose_spec hit).trans (axis_opposite_twice (s i)))
    dsimp only [v]
    rw [dif_neg miss, dif_pos hit, hj]
  have hvf : ∀ t, (¬ ∃ i, s i = t) → (¬ ∃ i, s i = opposite t) →
      v t = f t := by
    intro t ht ho
    dsimp only [v]
    rw [dif_neg ht, dif_neg ho]
  have hboth : ∀ t, InCell A t (v t) ∧ v (opposite t) = -v t := by
    intro t
    by_cases ht : ∃ i, s i = t
    · obtain ⟨i, rfl⟩ := ht
      rw [hv i, hvo i]
      exact ⟨hx i, rfl⟩
    · by_cases ho : ∃ i, s i = opposite t
      · obtain ⟨i, hi⟩ := ho
        have he : t = opposite (s i) := by
          rw [hi, axis_opposite_twice]
        rw [he, axis_opposite_twice, hv i, hvo i, neg_neg]
        exact ⟨axis_cell_neg (hx i), rfl⟩
      · have hoo : ¬ ∃ i, s i = opposite (opposite t) := by
          rw [axis_opposite_twice]
          exact ht
        rw [hvf t ht ho, hvf (opposite t) ho hoo]
        exact ⟨hfcell t, hfsymm rfl t⟩
  refine ⟨v, ⟨fun t => (hboth t).1, fun _ t => (hboth t).2⟩, ?_⟩
  intro i
  refine ⟨s i, ?_⟩
  rw [hv i]
  exact hnear i

end Projection
