-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Sections

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r : ℕ} (A : Forms r) {C : Set (Eucl r)} {U J : Finset (Fin r)} {i : Fin r}

private lemma exists_small_step (ho : IsOpen C) {x : Eucl r} (hx : x ∈ C)
    (v : Eucl r) : ∃ t : ℝ, 0 < t ∧ x + t • v ∈ C := by
  have hc : Continuous (fun t : ℝ => x + t • v) := by
    fun_prop
  have hz : (0 : ℝ) ∈ (fun t : ℝ => x + t • v) ⁻¹' C := by
    simpa using hx
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • v ∈ C :=
    (ho.preimage hc).mem_nhds hz
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t :=
    self_mem_nhdsWithin
  exact (hpos.and (hnear.filter_mono nhdsWithin_le_nhds)).exists

theorem split_zero (ho : IsOpen C) (hi : i ∉ U) (hj : i ∉ J) (b : Bool) :
    openCells A C U (insert i J) ⊆ sideCells A C U J i b := by
  intro s hs
  obtain ⟨hsU, x, hx, hxJ, hxU⟩ := Finset.mem_filter.mp hs
  have hxi : A x i = 0 := hxJ i (Finset.mem_insert_self _ _)
  let d : ℝ := if b then 1 else -1
  let v : Eucl r := A.symm (Pi.single i d)
  obtain ⟨t, ht, htC⟩ := exists_small_step ho hx v
  have hA : A (x + t • v) = A x + t • (Pi.single i d : Fin r → ℝ) := by
    simp only [v, map_add, map_smul, LinearEquiv.apply_symm_apply]
  have hsame (j : Fin r) (hne : j ≠ i) :
      A (x + t • v) j = A x j := by
    simp [hA, Pi.single_eq_of_ne hne]
  have hnew : A (x + t • v) i = t * d := by
    simp [hA, hxi]
  refine Finset.mem_filter.mpr ⟨hsU, x + t • v, htC, ?_, ?_, ?_⟩
  · intro j hj'
    have hne : j ≠ i := by
      rintro rfl
      exact hj hj'
    rw [hsame j hne]
    exact hxJ j (Finset.mem_insert_of_mem hj')
  · intro j hj'
    have hne : j ≠ i := by
      rintro rfl
      exact hi hj'
    rw [hsame j hne]
    exact hxU j hj'
  · rw [hnew]
    dsimp only [d]
    cases b <;> simp [ht]

theorem at_least_one (ho : IsOpen C) (hi : i ∉ U) (hj : i ∉ J) :
    sideCells A C U J i true ∪ sideCells A C U J i false = openCells A C U J := by
  apply Finset.ext
  intro s
  rw [Finset.mem_union]
  constructor
  · have forget (b : Bool) (hs : s ∈ sideCells A C U J i b) :
        s ∈ openCells A C U J := by
      obtain ⟨hsU, x, hx, hxJ, hxU, _⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨hsU, x, hx, hxJ, hxU⟩
    intro hs
    exact hs.elim (forget true) (forget false)
  · intro hs
    obtain ⟨hsU, x, hx, hxJ, hxU⟩ := Finset.mem_filter.mp hs
    rcases lt_trichotomy (A x i) 0 with hneg | hzero | hpos
    · right
      exact Finset.mem_filter.mpr ⟨hsU, x, hx, hxJ, hxU, by simpa using hneg⟩
    · left
      have hs' : s ∈ openCells A C U (insert i J) := by
        refine Finset.mem_filter.mpr ⟨hsU, x, hx, ?_, hxU⟩
        intro j hj'
        rcases Finset.mem_insert.mp hj' with rfl | hj''
        · exact hzero
        · exact hxJ j hj''
      exact split_zero A ho hi hj true hs'
    · left
      exact Finset.mem_filter.mpr ⟨hsU, x, hx, hxJ, hxU, by simpa using hpos⟩

end Projection
