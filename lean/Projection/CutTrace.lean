-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.MeanProject

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r h : ℕ} {A : Forms r} {e : OrthonormalBasis (Fin r) ℝ (Eucl r)} {w : Fin r → ℝ}

private lemma cutPlane_finrank (A : Forms r) (S : Finset (Fin r)) :
    Module.finrank ℝ (cutPlane A S) = r - S.card := by
  let L : Eucl r →ₗ[ℝ] (↥S → ℝ) :=
    { toFun := fun x i => A x i.val
      map_add' := by
        intro x y
        funext i
        simp
      map_smul' := by
        intro c x
        funext i
        simp }
  have hsurj : Function.Surjective L := by
    intro y
    let z : Fin r → ℝ := fun j => if hj : j ∈ S then y ⟨j, hj⟩ else 0
    refine ⟨A.symm z, ?_⟩
    funext i
    change A (A.symm z) i.val = y i
    rw [A.apply_symm_apply]
    simp [z, i.property]
  have hker : LinearMap.ker L = cutPlane A S := by
    apply Submodule.ext
    intro x
    rw [LinearMap.mem_ker]
    change L x = 0 ↔ ∀ j ∈ S, A x j = 0
    constructor
    · intro hx j hj
      exact congrFun hx ⟨j, hj⟩
    · intro hx
      funext i
      exact hx i.val i.property
  have hrange : Module.finrank ℝ (LinearMap.range L) = S.card := by
    rw [LinearMap.range_eq_top.mpr hsurj]
    simp [Module.finrank_pi]
  have hfull : Module.finrank ℝ (Eucl r) = r := by
    simp [Eucl]
  have hdim := L.finrank_range_add_finrank_ker
  rw [hrange, hker, hfull] at hdim
  omega

private lemma cutProject_mem (A : Forms r) (S : Finset (Fin r)) (x : Eucl r) :
    cutProject A S x ∈ cutPlane A S := by
  change (cutPlane A S).starProjection x ∈ cutPlane A S
  apply Submodule.starProjection_apply_mem

private lemma cutProject_fix (A : Forms r) (S : Finset (Fin r))
    (x : Eucl r) (hx : x ∈ cutPlane A S) :
    cutProject A S x = x := by
  change (cutPlane A S).starProjection x = x
  rw [Submodule.starProjection_eq_self_iff]
  exact hx

private lemma cutProject_range (A : Forms r) (S : Finset (Fin r)) :
    LinearMap.range (cutProject A S) = cutPlane A S := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact cutProject_mem A S x
  · intro x hx
    exact ⟨x, cutProject_fix A S x hx⟩

theorem cut_trace (A : Forms r) (S : Finset (Fin r)) :
    LinearMap.trace ℝ (Eucl r) (cutProject A S) = ((r - S.card : ℕ):ℝ) := by
  have hp : LinearMap.IsProj (LinearMap.range (cutProject A S)) (cutProject A S) := by
    rw [cutProject_range A S]
    exact ⟨cutProject_mem A S, cutProject_fix A S⟩
  have hd : Module.finrank ℝ (LinearMap.range (cutProject A S)) = r - S.card :=
    (congrArg (fun P : Submodule ℝ (Eucl r) => Module.finrank ℝ P)
      (cutProject_range A S)).trans (cutPlane_finrank A S)
  exact hp.trace.trans (congrArg (fun n : ℕ => (n : ℝ)) hd)

end Projection
