-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.FrankWolfe

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r h : ℕ}

def cutPlane (A : Forms r) (S : Finset (Fin r)) : Submodule ℝ (Eucl r) where
  carrier := {x | cutAxes A S x}
  zero_mem' := by intro i _; simp
  add_mem' := by
    intro x y hx hy i hi
    simp [hx i hi,hy i hi]
  smul_mem' := by
    intro c x hx i hi
    simp [hx i hi]

def cutProject (A : Forms r) (S : Finset (Fin r)) : Module.End ℝ (Eucl r) :=
  (cutPlane A S).starProjection.toLinearMap

def avgProject (A : Forms r) (h : ℕ) : Module.End ℝ (Eucl r) :=
  let F := Finset.powersetCard h (Finset.univ : Finset (Fin r))
  (F.card:ℝ)⁻¹ • ∑ s ∈ F, cutProject A s

def loss (A : Forms r) (h : ℕ) : Module.End ℝ (Eucl r) :=
  LinearMap.id - avgProject A h

theorem good_project (A : Forms r) (u : Eucl r) (h : ℕ) :
    goodCut A u h (fun S => cutProject A S u) := by
  intro s _
  exact ⟨(cutPlane A s).starProjection_apply_mem u,(cutPlane A s).norm_starProjection_apply_le u⟩

theorem avg_apply (A : Forms r) (u : Eucl r) (h : ℕ) :
    avgProject A h u = sampleMean h (fun S => cutProject A S u) := by
  simp only [avgProject,sampleMean, LinearMap.smul_apply,LinearMap.sum_apply]

def LowBand (e : OrthonormalBasis (Fin r) ℝ (Eucl r)) (w : Fin r → ℝ) (t : ℝ) :
    Submodule ℝ (Eucl r) where
  carrier := {x | ∀ i, t < w i → ⟪e i,x⟫ = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i hi
    rw [inner_add_right,hx i hi,hy i hi,add_zero]
  smul_mem' := by
    intro c x hx i hi
    rw [inner_smul_right,hx i hi,mul_zero]

end Projection
