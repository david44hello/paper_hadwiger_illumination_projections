-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.BlockDistinct

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private theorem cells_insert_fresh {r : ℕ} (hr : 0 < r) {A : Forms r}
    {S : Finset (Sign r × Eucl r)} (hs : Cells A S)
    {s : Sign r} {z : Eucl r} (hz : InClosedCell A s z)
    (hf : ∀ u ∈ S, s ≠ u.1 ∧ s ≠ opposite u.1) :
    Cells A (insert (s, z) S) := by
  have hself : s ≠ opposite s := by
    intro he
    let i : Fin r := ⟨0, hr⟩
    have hi := congrFun he i
    change s i = Bool.not (s i) at hi
    cases e : s i <;> simp [e] at hi
  have hinv : opposite (opposite s) = s := by
    funext i
    simp [opposite]
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact hz
    · exact hs.1 u hu
  · intro u hu v hv he
    rcases Finset.mem_insert.mp hu with rfl | hu
    · rcases Finset.mem_insert.mp hv with rfl | hv
      · rfl
      · exact ((hf v hv).1 he).elim
    · rcases Finset.mem_insert.mp hv with rfl | hv
      · exact ((hf u hu).1 he.symm).elim
      · exact hs.2.1 u hu v hv he
  · intro u hu v hv
    rcases Finset.mem_insert.mp hu with rfl | hu
    · rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hself
      · exact (hf v hv).2
    · rcases Finset.mem_insert.mp hv with rfl | hv
      · intro he
        apply (hf u hu).2
        exact hinv.symm.trans (congrArg opposite he.symm)
      · exact hs.2.2 u hu v hv

theorem add_many {r h k : ℕ} (hh : h < r) (A : Forms r)
    (U : Finset (Eucl k)) (emb : Eucl k → Eucl r)
    (hu : ∀ x ∈ U, ‖emb x‖ = 1 ∧ ∀ j : Fin r, r ≤ h+j.val → A (emb x) j = 0)
    {S : Finset (Sign r × Eucl r)} (hs : Cells A S) (hb : S.card + U.card ≤ 2^h) :
    ∃ V, Cells A V ∧ S ⊆ V ∧ V.card ≤ S.card + U.card ∧
      ∀ x ∈ U, ∃ u ∈ V, u.2 = emb x := by
  classical
  revert hu hb
  induction U using Finset.induction_on with
  | empty =>
    intro _ _
    exact ⟨S, hs, by simp, by simp, by simp⟩
  | @insert x U hx ih =>
    intro hu hb
    rw [Finset.card_insert_of_notMem hx] at hb
    obtain ⟨V, hV, hSV, hcard, hcov⟩ :=
      ih (fun y hy => hu y (Finset.mem_insert.mpr (Or.inr hy))) (by omega)
    have hlt : V.card < 2^h := by omega
    obtain ⟨hx1, hx0⟩ := hu x (Finset.mem_insert_self x U)
    obtain ⟨s, hcell, hf⟩ := fresh_label hh A hlt hx1 hx0
    refine ⟨insert (s, emb x) V,
      cells_insert_fresh (by omega) hV hcell hf, ?_, ?_, ?_⟩
    · intro u huS
      exact Finset.mem_insert.mpr (Or.inr (hSV huS))
    · have hn : (s, emb x) ∉ V := by
        intro hm
        exact (hf _ hm).1 rfl
      rw [Finset.card_insert_of_notMem hn, Finset.card_insert_of_notMem hx]
      omega
    · intro y hy
      rcases Finset.mem_insert.mp hy with he | hy
      · subst y
        exact ⟨(s, emb x), Finset.mem_insert_self _ _, rfl⟩
      · obtain ⟨u, hum, hue⟩ := hcov y hy
        exact ⟨u, Finset.mem_insert.mpr (Or.inr hum), hue⟩

end Projection
