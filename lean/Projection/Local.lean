-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerChromatic.Defs

public import Projection.DistanceOne

@[expose] public section
noncomputable section

open Set Filter MeasureTheory HadwigerChromatic
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open Metric
variable {d : ℕ} {K L : Set (Euc d)}

private theorem nearby_box (hK : IsConvexBody K) (hL : IsConvexBody L)
    (hk : closedBall (0 : Euc d) 1 ⊆ K) (hl : closedBall (0 : Euc d) 1 ⊆ L)
    {δ : ℝ} (hδ : 0 < δ) (h : hausdorffDist K L < δ) (hbox : IsParallelotope K) :
    bm L (unitCube d) ≤ (1+δ)^2 := by
  obtain ⟨e,he⟩ := hbox
  have hp : 0 < 1+δ := by linarith
  let A : Euc d →L[ℝ] Euc d := (1+δ) • e.linear.toContinuousLinearEquiv.toContinuousLinearMap
  let a : Euc d := (1+δ) • e 0
  have hA (x : Euc d) : A x + a = (1+δ) • e x := by
    have he' : e x = e.linear x + e 0 := by
      simpa [vadd_eq_add] using e.map_vadd' (0 : Euc d) x
    rw [he', smul_add]; rfl
  apply csInf_le
  · exact ⟨1,fun _ ⟨_,_,_,hs⟩ => hs.1⟩
  refine ⟨A,a,0,by nlinarith,?_,?_,?_⟩
  · constructor
    · intro x y hxy
      have hh := (hA x).symm.trans ((congrArg (· + a) hxy).trans (hA y))
      exact e.injective (smul_right_injective _ hp.ne' hh)
    · intro y
      refine ⟨e.linear.symm ((1+δ)⁻¹ • y), ?_⟩
      change (1+δ) • e.linear (e.linear.symm _) = y
      rw [e.linear.apply_symm_apply, smul_inv_smul₀ hp.ne']
  · intro y hy
    have hmem := shrink_into hL hK hk hδ (by rwa [hausdorffDist_comm]) hy
    rw [← he] at hmem
    obtain ⟨x,hx,hxy⟩ := hmem
    exact ⟨x,hx,(hA x).trans (by rw [hxy, smul_inv_smul₀ hp.ne'])⟩
  · intro x hx
    have hxK : e x ∈ K := by rw [← he]; exact mem_image_of_mem _ hx
    refine ⟨_,shrink_into hK hL hl hδ h hxK,?_⟩
    rw [hA, add_zero, sq, mul_smul, smul_inv_smul₀ hp.ne']

/-- Both limiting cases of the stability argument, on the normalized
class of bodies containing the unit ball. -/
theorem sharp_neighborhood (hd : 3 ≤ d) (localCube : LocalCube d)
    (hK : IsConvexBody K) (hk : closedBall (0 : Euc d) 1 ⊆ K) (hs : Sharp K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ L : Set (Euc d), IsConvexBody L →
      closedBall (0 : Euc d) 1 ⊆ L → hausdorffDist K L < δ → Sharp L := by
  by_cases h : IsParallelotope K
  · obtain ⟨η,hη,hlocal⟩ := localCube
    let δ := min 1 (η/3)
    have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
    have hsq : (1+δ)^2 ≤ 1+η := by
      have h₁ : δ ≤ 1 := min_le_left _ _
      have h₂ : δ ≤ η/3 := min_le_right _ _
      nlinarith
    refine ⟨δ,hδ,?_⟩
    intro L hL hl hdist
    by_cases he : bm L (unitCube d) = 1
    · have hbox := box_of_bm_one hL hl he
      have hi := IsParallelotope.illuminationNumber (by omega) hbox
      exact ⟨hi.le,fun _ => hbox, fun _ => hi⟩
    · have hi := hlocal L hL he ((nearby_box hK hL hk hl hδ hdist h).trans hsq)
      have hpos : 0 < (2:ℕ)^d := by positivity
      exact ⟨by omega, fun _ => by omega, IsParallelotope.illuminationNumber (by omega)⟩
  · obtain ⟨δ,hδ,hupper⟩ := upper_semicontinuous hK (by omega) hk
    refine ⟨δ,hδ,fun L hL hl hdist => ?_⟩
    have hlt := (hupper L hL hl hdist).trans_lt (lt_of_le_of_ne hs.1 (mt hs.2.mp h))
    exact ⟨hlt.le,fun he => (hlt.ne he).elim, IsParallelotope.illuminationNumber (by omega)⟩

end Projection
