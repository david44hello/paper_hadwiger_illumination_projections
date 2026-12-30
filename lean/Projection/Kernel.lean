-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Transport
public import Projection.Orthant

@[expose] public section
noncomputable section

open Set Filter MeasureTheory HadwigerChromatic
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

/- Coordinate equivalence used by the antipodal hull argument. -/
/-- Linear equivalence induced by `r` linearly independent linear forms on `ℝ^r`:
`v ↦ (f 0 v, ..., f (r-1) v)`. -/
def formsLinearEquiv {r : ℕ}
    {f : Fin r → (Euc r →ₗ[ℝ] ℝ)} (hf : LinearIndependent ℝ f) :
    Euc r ≃ₗ[ℝ] (Fin r → ℝ) := by
  let L : Euc r →ₗ[ℝ] (Fin r → ℝ) :=
    { toFun := fun v i => f i v
      map_add' := fun u v => funext fun i => map_add (f i) u v
      map_smul' := fun c v => funext fun i => map_smul (f i) c v }
  have hfin : Module.finrank ℝ (Euc r) = Module.finrank ℝ (Fin r → ℝ) := by
    rw [finrank_euclideanSpace_fin, Module.finrank_fin_fun]
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · ext i; exact Fin.elim0 i
    · haveI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
      have hcard : Fintype.card (Fin r) = Module.finrank ℝ (Euc r →ₗ[ℝ] ℝ) := by
        change Fintype.card (Fin r) = Module.finrank ℝ (Module.Dual ℝ (Euc r))
        rw [Fintype.card_fin, Subspace.dual_finrank_eq, finrank_euclideanSpace_fin]
      let b := basisOfLinearIndependentOfCardEqFinrank hf hcard
      have hfv : ∀ i, f i v = 0 := fun i => congrFun hv i
      have hall : ∀ g : Euc r →ₗ[ℝ] ℝ, g v = 0 := by
        intro g
        have hg : g = ∑ i : Fin r, b.repr g i • f i := by
          have := (b.sum_repr g).symm
          simpa [b] using this
        rw [hg]
        simp [hfv]
      have hnorm : inner ℝ v v = 0 := by
        let g : Euc r →ₗ[ℝ] ℝ :=
          { toFun := fun w => inner ℝ v w
            map_add' := fun x y => inner_add_right v x y
            map_smul' := fun c x => by simp [inner_smul_right] }
        exact hall g
      exact inner_self_eq_zero.mp hnorm
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj
  exact LinearEquiv.ofBijective L ⟨hinj, hsurj⟩

theorem formsLinearEquiv_apply {r : ℕ}
    {f : Fin r → (Euc r →ₗ[ℝ] ℝ)} (hf : LinearIndependent ℝ f) (v : Euc r) (i : Fin r) :
    formsLinearEquiv hf v i = f i v := rfl

/-- The transverse illumination condition expressed in the linear
coordinates used by the extremal radius. -/
theorem coordinates {n r : ℕ} (P : Euc (n+r) →ₗ[ℝ] Euc n)
    (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P)
    {K : Set (Euc (n+r))} {p : Euc n} (h : HasFiberOrthantTransversal P K p) :
    ∃ (A : Forms r) (z₀ : Euc (n+r)), z₀ ∈ fiber P K p ∧
      IsOrthantTransversalBody (fun i => (LinearMap.proj i).comp A.toLinearMap)
        (ι ⁻¹' fiberInKer P K z₀) := by
  obtain ⟨f, z₀, hz, hf, hb⟩ := transport_orthantTransversal P ι h
  refine ⟨formsLinearEquiv hf, z₀, hz, ?_⟩
  have he : (fun i => (LinearMap.proj i).comp (formsLinearEquiv hf).toLinearMap) = f := by
    funext i; ext v; exact formsLinearEquiv_apply hf _ _
  rw [he]
  exact ⟨hf, hb⟩

end Projection
