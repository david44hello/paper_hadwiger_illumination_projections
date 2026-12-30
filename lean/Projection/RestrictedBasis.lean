-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.DyadicLayers
public import Projection.BlockPlacement

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r q N k : ℕ} {A : Forms r} {P : Module.End ℝ (Eucl r)}

open InnerProductSpace in
theorem restricted_basis (A : Forms r) (V : Submodule ℝ (Eucl r))
    (hv : Module.finrank ℝ V = k) (hk : k ≤ r) :
    ∃ e : OrthonormalBasis (Fin k) ℝ V, ∀ i j, i < j →
      A (e i : Eucl r) (Fin.castLE hk j) = 0 := by
  letI : CompleteSpace V := FiniteDimensional.complete ℝ V
  let L (i : Fin k) : V →ₗ[ℝ] ℝ :=
    { toFun := fun x => A (x : Eucl r) (Fin.castLE hk i.rev)
      map_add' := by
        intro x y
        simp
      map_smul' := by
        intro c x
        simp }
  let F (i : Fin k) : V →L[ℝ] ℝ := (L i).toContinuousLinearMap
  let f (i : Fin k) : V := (toDual ℝ V).symm (F i)
  have hrepr (i : Fin k) (x : V) :
      ⟪x, f i⟫ = A (x : Eucl r) (Fin.castLE hk i.rev) := by
    rw [real_inner_comm]
    exact congrArg (fun g : V →L[ℝ] ℝ => g x)
      ((toDual ℝ V).apply_symm_apply (F i))
  have hd : Module.finrank ℝ V = Fintype.card (Fin k) := by
    simpa using hv
  let b : OrthonormalBasis (Fin k) ℝ V := by
    apply gramSchmidtOrthonormalBasis <;>
      first | exact f | exact hd | exact hd.symm
  have hzero (i j : Fin k) (hij : i < j) :
      ⟪b j, f i⟫ = 0 := by
    dsimp only [b]
    apply gramSchmidtOrthonormalBasis_inv_triangular <;> assumption
  let σ : Fin k ≃ Fin k :=
    ⟨Fin.rev, Fin.rev, by intro i; simp, by intro i; simp⟩
  refine ⟨b.reindex σ, ?_⟩
  intro i j hij
  have hji : j.rev < i.rev := by
    simp only [Fin.lt_def, Fin.val_rev]
    omega
  have h := hzero j.rev i.rev hji
  rw [hrepr, Fin.rev_rev] at h
  rw [OrthonormalBasis.reindex_apply]
  exact h

end Projection
