-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Sections

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r : ℕ} (A : Forms r) {C : Set (Eucl r)} {U J : Finset (Fin r)} {i : Fin r}

private theorem filter_split (hi : i ∉ U)
    (P Q R : Finset (Fin r) → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (hp : ∀ s ⊆ U, P (insert i s) ↔ Q s)
    (hn : ∀ s ⊆ U, P s ↔ R s) :
    ((insert i U).powerset.filter P).card =
      (U.powerset.filter Q).card + (U.powerset.filter R).card := by
  have hmiss {s : Finset (Fin r)} (hs : s ∈ U.powerset) : i ∉ s := by
    intro his
    exact hi ((Finset.mem_powerset.mp hs) his)
  have heq : (insert i U).powerset.filter P =
      ((U.powerset.filter Q).image fun s => insert i s) ∪
        U.powerset.filter R := by
    ext s
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_powerset]
    constructor
    · rintro ⟨hs, hps⟩
      by_cases his : i ∈ s
      · have hsu : s.erase i ⊆ U := by
          intro j hj
          obtain ⟨hne, hjs⟩ := Finset.mem_erase.mp hj
          exact (Finset.mem_insert.mp (hs hjs)).resolve_left hne
        have he : insert i (s.erase i) = s := Finset.insert_erase his
        left
        refine ⟨s.erase i, ⟨hsu, (hp _ hsu).mp ?_⟩, he⟩
        rw [he]
        exact hps
      · have hsu : s ⊆ U := by
          intro j hj
          rcases Finset.mem_insert.mp (hs hj) with hji | hju
          · exact (his (hji ▸ hj)).elim
          · exact hju
        exact Or.inr ⟨hsu, (hn s hsu).mp hps⟩
    · rintro (⟨t, ⟨ht, hq⟩, rfl⟩ | ⟨hs, hr⟩)
      · refine ⟨?_, (hp t ht).mpr hq⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with hji | hjt
        · exact Finset.mem_insert.mpr (Or.inl hji)
        · exact Finset.mem_insert.mpr (Or.inr (ht hjt))
      · refine ⟨?_, (hn s hs).mpr hr⟩
        intro j hj
        exact Finset.mem_insert.mpr (Or.inr (hs hj))
  have hc : ((U.powerset.filter Q).image fun s => insert i s).card =
      (U.powerset.filter Q).card := by
    apply Finset.card_image_iff.mpr
    intro s hs t ht h
    have hsi : i ∉ s := hmiss (Finset.mem_filter.mp hs).1
    have hti : i ∉ t := hmiss (Finset.mem_filter.mp ht).1
    have he := congrArg (fun v : Finset (Fin r) => v.erase i) h
    simpa only [Finset.erase_insert hsi, Finset.erase_insert hti] using he
  have hd : Disjoint ((U.powerset.filter Q).image fun s => insert i s)
      (U.powerset.filter R) := by
    apply Finset.disjoint_left.mpr
    intro s hs ht
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hs
    exact hmiss (Finset.mem_filter.mp ht).1 (Finset.mem_insert_self i t)
  rw [heq, Finset.card_union_of_disjoint hd, hc]

theorem open_split (hi : i ∉ U) :
    (openCells A C (insert i U) J).card =
      (sideCells A C U J i true).card + (sideCells A C U J i false).card := by
  unfold openCells sideCells
  apply filter_split hi
  · intro s _
    have hrest (x : Eucl r) :
        (∀ j ∈ U, if j ∈ insert i s then 0 < A x j else A x j < 0) ↔
        (∀ j ∈ U, if j ∈ s then 0 < A x j else A x j < 0) := by
      refine forall_congr' fun j => forall_congr' fun hj => ?_
      have hji : j ≠ i := by
        intro h
        exact hi (h ▸ hj)
      simp [hji]
    simp only [Finset.forall_mem_insert, hrest]
    simp [and_comm, and_left_comm, and_assoc]
  · intro s hs
    have his : i ∉ s := fun h => hi (hs h)
    simp [Finset.forall_mem_insert, his, and_comm, and_left_comm, and_assoc]

theorem sections_split (hi : i ∉ U) :
    (sectionsMet A C (insert i U) J).card =
      (sectionsMet A C U (insert i J)).card + (sectionsMet A C U J).card := by
  unfold sectionsMet
  apply filter_split hi
  · intro s _
    have heq : J ∪ insert i s = insert i J ∪ s := by
      ext j
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    rw [heq]
  · intro s _
    exact Iff.rfl

end Projection
