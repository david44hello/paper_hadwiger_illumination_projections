-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.MeanProject

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r h T : ℕ} {A : Forms r} {δ : ℝ}

/-- Vectors on which Frank–Wolfe can act at a stage. -/
def Feasible (A : Forms r) (h : ℕ) (x : Eucl r) :=
  ∃ u : Eucl r, ‖u‖ ≤ 1 ∧ avgProject A h u = x

def ApproxHull (S : Finset (Sign r × Eucl r)) (ξ : ℝ) (x : Eucl r) :=
  ∃ a ∈ rayHull S, ‖x - a‖ ≤ ξ

theorem approx_mono {S V : Finset (Sign r × Eucl r)} (h : S ⊆ V) {x : Eucl r} {ξ : ℝ}
    (hx : ApproxHull S ξ x) : ApproxHull V ξ x := by
  obtain ⟨a,ha,hn⟩ := hx
  have hs : (S : Set (Sign r × Eucl r)) ⊆ ↑V := fun _ hp => h hp
  exact ⟨a,convexHull_mono (Set.union_subset_union
    (Set.image_mono hs) (Set.image_mono hs)) ha,hn⟩

theorem sample_batch (hr : 1 ≤ r) (hh : h ≤ r) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    {S₀ : Finset (Sign r × Eucl r)} (hS₀ : StrictCells A S₀)
    (hT : 0 < T) (U : Finset (Eucl r)) (hu : ∀ x ∈ U, Feasible A h x)
    (hb : 2 * (↑(S₀.card + U.card * T):ℝ) ≤ δ / 2 * (Nat.choose r h : ℝ)) :
    ∃ S : Finset (Sign r × Eucl r), StrictCells A S ∧ S₀ ⊆ S ∧ S.card ≤ S₀.card + U.card * T ∧
      ∀ x ∈ U, ApproxHull S (√(2*δ + 4/T)) x := by
  induction U using Finset.induction_on with
  | empty => exact ⟨S₀,hS₀,Finset.Subset.refl _,by simp,by simp⟩
  | @insert x U hx ih =>
    rw [Finset.card_insert_of_notMem hx, Nat.add_mul,one_mul] at hb ⊢
    obtain ⟨S,hS,hsub,hcard,happ⟩ :=
      ih (fun y hy => hu y (Finset.mem_insert_of_mem hy)) (le_trans (by apply mul_le_mul_of_nonneg_left _ (by norm_num); apply Nat.cast_le.mpr; omega) hb)
    obtain ⟨u,hn,rfl⟩ := hu x (Finset.mem_insert_self _ _)
    have hb' : 2 * ((S.card:ℝ) + T) ≤ δ / 2 * (Nat.choose r h : ℝ) := by
      rw [← Nat.cast_add]
      exact le_trans (by apply mul_le_mul_of_nonneg_left _ (by norm_num); apply Nat.cast_le.mpr; omega) hb
    obtain ⟨V,hV,hSV,hVcard,a,ha,hnear⟩ :=
      frank_wolfe hr hn hh _ (good_project A u h) hδ hδ' hS hT hb'
    refine ⟨V,hV,hsub.trans hSV,by omega,?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|hy
    · rw [avg_apply]
      exact ⟨a,ha,hnear⟩
    · exact approx_mono hSV (happ y hy)

theorem sample_stages (hr : 1 ≤ r) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    {S₀ : Finset (Sign r × Eucl r)} (hS₀ : StrictCells A S₀)
    (hT : 0 < T) (H : ℕ → ℕ) (U : ℕ → Finset (Eucl r)) (N : ℕ)
    (hh : ∀ j < N, H j ≤ r)
    (hu : ∀ j < N, ∀ x ∈ U j, Feasible A (H j) x)
    (hb : ∀ j < N, 2 * (↑(S₀.card + ∑ i ∈ Finset.range (j+1), (U i).card * T):ℝ) ≤
      δ / 2 * (Nat.choose r (H j) : ℝ)) :
    ∃ S : Finset (Sign r × Eucl r), StrictCells A S ∧ S₀ ⊆ S ∧
      S.card ≤ S₀.card + ∑ i ∈ Finset.range N, (U i).card * T ∧
      ∀ j < N, ∀ x ∈ U j, ApproxHull S (√(2*δ + 4/T)) x := by
  induction N with
  | zero => exact ⟨S₀,hS₀,Finset.Subset.refl _,by simp,by simp⟩
  | succ N ih =>
    obtain ⟨S,hS,hsub,hcard,happ⟩ :=
      ih (fun j hj => hh j (by omega)) (fun j hj => hu j (by omega)) (fun j hj => hb j (by omega))
    have b := hb N (by omega)
    rw [Finset.sum_range_succ] at b ⊢
    obtain ⟨V,hV,hSV,hVcard,hnear⟩ :=
      sample_batch hr (hh N (by omega)) hδ hδ' hS hT (U N) (hu N (by omega))
        (le_trans (by apply mul_le_mul_of_nonneg_left _ (by norm_num); apply Nat.cast_le.mpr; omega) b)
    refine ⟨V,hV,hsub.trans hSV,by omega,?_⟩
    intro j hj x hx
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
    · exact approx_mono hSV (happ j hj x hx)
    · exact hnear x hx

end Projection
