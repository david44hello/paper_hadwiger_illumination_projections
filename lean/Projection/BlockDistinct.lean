-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Blocks

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

theorem fresh_label {r h : ℕ} (hh : h < r) (A : Forms r)
    {S : Finset (Sign r × Eucl r)} (hs : S.card < 2^h)
    {v : Eucl r} (hu : ‖v‖ = 1) (hz : ∀ j : Fin r, r ≤ h+j.val → A v j = 0) :
    ∃ s, InClosedCell A s v ∧ ∀ u ∈ S, s ≠ u.1 ∧ s ≠ opposite u.1 := by
  classical
  let z : Fin r := ⟨0, by omega⟩
  let fixed : Sign r := fun j => decide (0 ≤ A v j)
  let label : Sign h → Sign r := fun β j =>
    if hj : h + j.val < r then fixed j
    else β ⟨j.val - (r - h), by omega⟩
  let tail : Sign r → Sign h := fun s i =>
    s ⟨r - h + i.val, by omega⟩
  have hfixed (β : Sign h) (j : Fin r) (hj : h + j.val < r) :
      label β j = fixed j := by
    simp only [label, dif_pos hj]
  have recover (β : Sign h) : tail (label β) = β := by
    funext i
    let j : Fin r := ⟨r - h + i.val, by omega⟩
    have hj : ¬ h + j.val < r := by
      dsimp [j]
      omega
    change label β j = β i
    dsimp only [label]
    rw [dif_neg hj]
    apply congrArg β
    apply Fin.ext
    change (r - h + i.val) - (r - h) = i.val
    omega
  let forbidden : Sign r × Eucl r → Sign h := fun u =>
    tail (if u.1 z = fixed z then u.1 else opposite u.1)
  have hcard :
      (S.image forbidden).card < (Finset.univ : Finset (Sign h)).card := by
    calc
      (S.image forbidden).card ≤ S.card := Finset.card_image_le
      _ < 2 ^ h := hs
      _ = (Finset.univ : Finset (Sign h)).card := by
        simp [Sign, Fintype.card_fun]
  have hex : ∃ β : Sign h, β ∉ S.image forbidden := by
    by_contra! hall
    have hsub : (Finset.univ : Finset (Sign h)) ⊆ S.image forbidden := by
      intro β _
      exact hall β
    exact (not_le_of_gt hcard) (Finset.card_le_card hsub)
  obtain ⟨β, hβ⟩ := hex
  have hzero : label β z = fixed z := by
    apply hfixed
    simpa [z] using hh
  refine ⟨label β, ⟨hu, ?_⟩, ?_⟩
  · intro j
    by_cases hj : h + j.val < r
    · rw [hfixed β j hj]
      by_cases ha : 0 ≤ A v j
      · simp [fixed, ha]
      · have ha' : A v j ≤ 0 := (lt_of_not_ge ha).le
        simp [fixed, ha, ha']
    · simp [hz j (le_of_not_gt hj)]
  · intro u huS
    have hne : forbidden u ≠ β := by
      intro heq
      exact hβ (Finset.mem_image.mpr ⟨u, huS, heq⟩)
    constructor
    · intro he
      have hmatch : u.1 z = fixed z := by
        rw [← he]
        exact hzero
      apply hne
      dsimp only [forbidden]
      rw [if_pos hmatch, ← he]
      exact recover β
    · intro he
      have hop : opposite u.1 z = fixed z := by
        rw [← he]
        exact hzero
      have hm : u.1 z ≠ fixed z := by
        rw [← hop]
        change u.1 z ≠ (!(u.1 z))
        cases u.1 z <;> decide
      apply hne
      dsimp only [forbidden]
      rw [if_neg hm, ← he]
      exact recover β

end Projection
