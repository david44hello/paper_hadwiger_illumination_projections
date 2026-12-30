-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Weights
public import Projection.Downward

@[expose] public section
noncomputable section

open Set Filter MeasureTheory HadwigerChromatic
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic.ThreeDim
variable {n : ℕ} {V : Finset (Corner n)} {B : Set (Euc n)}

theorem independent_lists (hn : 1 ≤ n) (hd : IndependentMissing V)
    {W : Weights n} (hbal : Balanced V W)
    (hB : IsConvexBody B) (hv : vertSet B = bits '' (V : Set (Corner n))) :
    StrongMidpointCover B 0 (missing V).card := by
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨p,hp⟩ := hB.interior_nonempty
  obtain ⟨u,hu⟩ := exists_ne (0 : Euc n)
  let e := (missing V).equivFin.symm
  let dir (w : Corner n) := if weighted W p w = 0 then u else weighted W p w
  refine ⟨∅, fun i => parity (e i).1, fun i => dir (e i).1, by simp, ?_⟩
  intro x y hne heq
  obtain ⟨A,hA,hx⟩ := (show x.val ∈ bits '' (V : Set (Corner n)) from hv ▸ x.property)
  obtain ⟨C,hC,hy⟩ := (show y.val ∈ bits '' (V : Set (Corner n)) from hv ▸ y.property)
  rw [← hx, ← hy, bits_parity, bits_parity] at heq
  have ne : A ≠ C := fun h => hne (Subtype.ext (hx.symm.trans ((congrArg bits h).trans hy)))
  have vert (w : Corner n) (hw : w ∈ V) : bits w ∈ vertSet B := by
    rw [hv]; exact ⟨w,hw,rfl⟩
  by_cases hpair : exchangePossible V A C
  · obtain ⟨R,hR,S,hS,h₁,h₂,hs⟩ := hpair
    left
    refine ⟨⟨_,vert R hR⟩,⟨_,vert S hS⟩,?_,?_,?_⟩ <;> simp [← hx, ← hy,bits_parity,h₁,h₂,hs]
  obtain ⟨w,hw,t,hpar,hs,hgood⟩ := weighted_pair hd hbal ne heq hpair
  have hcol : parity w = !(parity A) := by
    revert hpar
    cases parity w <;> cases parity A <;> decide
  right; right; right
  refine ⟨e.symm ⟨w,hw⟩,by simp [← hx,bits_parity,hcol],?_⟩
  simp only [e.apply_symm_apply, ← hx, ← hy]
  let m := (1/2 : ℝ) • (bits A + bits C)
  have hm : m ∈ B := by
    dsimp only [m]; rw [smul_add]
    exact hB.1 (vert A hA).1 (vert C hC).1 (by norm_num) (by norm_num) (by norm_num)
  have hnz : dir w ≠ 0 := by dsimp [dir]; split_ifs <;> assumption
  by_cases hmi : m ∈ interior B
  · exact illuminates_of_mem_interior hnz hmi
  have hmf : m ∈ frontier B := by rw [hB.frontier_eq_sdiff]; exact ⟨hm,hmi⟩
  apply (illuminates_iff_forall_outwardNormal_neg hB hmf hnz).mpr
  intro g hg
  have hneg : g (p-m) < 0 := by
    have hlight : Illuminates B (p-m) m := by
      have hpm : p ≠ m := fun hh => hmi (hh ▸ hp)
      exact ⟨sub_ne_zero.mpr hpm,1,one_pos,by simpa using hp⟩
    exact (illuminates_iff_forall_outwardNormal_neg hB hmf hlight.1).mp hlight g hg
  rw [map_sub] at hneg
  have hs' : g (bits w) + g (bits t) = g m + g m := by
    rw [← map_add, hs]
    dsimp [m]
    rw [map_smul,smul_eq_mul]
    ring
  have hg' := weighted_neg hd hw hgood g (sub_neg.mp hneg)
    (fun a ha => hg.2.2 _ (vert a ha).1) hs'
  have hw' : weighted W p w ≠ 0 := by
    intro h'
    rw [h',map_zero] at hg'
    exact lt_irrefl _ hg'
  simpa [dir,hw'] using hg'

end Projection
