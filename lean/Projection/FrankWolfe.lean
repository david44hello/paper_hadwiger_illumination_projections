-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Many

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r h B : ℕ} {A : Forms r} {m : Eucl r} {δ : ℝ}

/-- Maintain an average in the symmetric convex hull. A new choice uses
a pair of previously unused opposite sign cells. -/
theorem sample_depth (hr : 1 ≤ r) (hδ : 0 < δ)
    (hm : ‖m‖ ≤ 1) (hc : ManyCells A m δ B)
    {S₀ : Finset (Sign r × Eucl r)} (hS₀ : StrictCells A S₀)
    (j : ℕ) (hb : 2 * (S₀.card + j) ≤ B) :
    ∃ S : Finset (Sign r × Eucl r), StrictCells A S ∧ S₀ ⊆ S ∧ S.card ≤ S₀.card + j ∧
      ∃ x : Eucl r, (j = 0 → x = 0) ∧ (0 < j → (j:ℝ)⁻¹ • x ∈ rayHull S) ∧
        ‖(j:ℝ) • m - x‖ ≤ 2*j ∧ ‖(j:ℝ) • m - x‖^2 ≤ 2*δ*j^2 + 4*j := by
  induction j with
  | zero => exact ⟨S₀,hS₀,Finset.Subset.refl _,by omega,0,by simp⟩
  | succ j ih =>
    obtain ⟨S,hS,hsub,hcard,x,hzero,havg,he,herr⟩ := ih (by omega)
    let e := (j:ℝ) • m - x
    obtain ⟨s,v,hpos,hv,hcell,hf,hgain⟩ := pick_region hr hδ hc S (by omega) e
    obtain ⟨hT,hST,hvT⟩ := insert_ray hr hS hpos hv hcell hf
    refine ⟨_,hT,hsub.trans (Finset.subset_insert _ _),?_,x+v,by simp,?_,?_,?_⟩
    · exact (Finset.card_insert_le _ _).trans (by omega)
    · intro _
      rw [Nat.cast_succ]
      exact combine_step hST hvT hzero havg
    · rw [Nat.cast_succ,add_smul,one_smul,show (j:ℝ) • m + m - (x+v) = e + (m - v) by
        dsimp [e]; abel]
      have he' : ‖e‖ ≤ 2*j := he
      linarith only [he',hm,hv,norm_add_le e (m-v),norm_sub_le m v]
    · rw [Nat.cast_succ,add_smul,one_smul,show (j:ℝ) • m + m - (x+v) = e + m - v by
        dsimp [e]; abel]
      have hstep := frank_step (j:=j) hm hv.le he hδ hgain
      change ‖e + m - v‖ ^ 2 ≤ ‖e‖ ^ 2 + _ + _ at hstep
      change ‖e‖^2 ≤ _ at herr
      linarith only [hstep,herr,hδ]

theorem frank_wolfe (hr : 1 ≤ r) {u : Eucl r} (hu : ‖u‖ ≤ 1) (hh : h ≤ r)
    (v : Finset (Fin r) → Eucl r) (hv : goodCut A u h v)
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    {S₀ : Finset (Sign r × Eucl r)} (hS₀ : StrictCells A S₀)
    {T : ℕ} (hT : 0 < T) (hb : 2 * ((S₀.card : ℝ) + T) ≤ δ / 2 * (Nat.choose r h : ℝ)) :
    ∃ S : Finset (Sign r × Eucl r), StrictCells A S ∧ S₀ ⊆ S ∧ S.card ≤ S₀.card + T ∧
      ∃ a ∈ rayHull S, ‖sampleMean h v - a‖ ≤ √(2*δ + 4/T) := by
  obtain ⟨hm,hc⟩ := many_cells (B := 2 * (S₀.card + T)) hu hh v hv hδ hδ' (by
    push_cast; exact hb)
  obtain ⟨S,hS,hsub,hcard,x,_,ha,_,herr⟩ :=
    sample_depth hr hδ hm hc hS₀ T le_rfl
  refine ⟨S,hS,hsub,hcard,_,ha hT,?_⟩
  have hp : (0:ℝ) < T := by exact_mod_cast hT
  apply Real.le_sqrt_of_sq_le
  have he : (T:ℝ) • sampleMean h v - x =
      (T:ℝ) • (sampleMean h v - (T:ℝ)⁻¹ • x) := by
    rw [smul_sub,smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
  rw [he,norm_smul,Real.norm_of_nonneg hp.le,mul_pow] at herr
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  refine herr.trans_eq ?_
  field_simp

end Projection
