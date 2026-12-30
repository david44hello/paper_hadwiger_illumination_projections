-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.DyadicLayers

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r q N k : ℕ} {A : Forms r} {P : Module.End ℝ (Eucl r)}

open scoped InnerProductSpace

private lemma slice_subspace (S : Submodule ℝ (Eucl r)) {d : ℕ}
    (hd : d ≤ Module.finrank ℝ S) :
    ∃ W : Submodule ℝ (Eucl r), W ≤ S ∧ Module.finrank ℝ W = d := by
  let b := Module.finBasis ℝ S
  let f : Fin d → Eucl r := fun i => (b (Fin.castLE hd i) : Eucl r)
  have hi : Function.Injective (Fin.castLE hd) := by
    intro i j hij
    apply Fin.ext
    exact congrArg (fun x : Fin (Module.finrank ℝ S) => x.val) hij
  have hf : LinearIndependent ℝ f := by
    exact (b.linearIndependent.comp _ hi).map' S.subtype
      (LinearMap.ker_eq_bot.mpr (by
        intro x y hxy
        exact Subtype.ext hxy))
  refine ⟨Submodule.span ℝ (Set.range f), ?_, ?_⟩
  · apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    exact (b (Fin.castLE hd i)).property
  · simpa using finrank_span_eq_card hf

private lemma slice_orthogonal_finrank (U W : Submodule ℝ (Eucl r))
    (hWU : W ≤ U) :
    Module.finrank ℝ ↥(U ⊓ Wᗮ) + Module.finrank ℝ W =
      Module.finrank ℝ U := by
  have htop : U ⊔ Wᗮ = ⊤ := by
    apply top_unique
    calc
      ⊤ = W ⊔ Wᗮ := W.sup_orthogonal_of_hasOrthogonalProjection.symm
      _ ≤ U ⊔ Wᗮ := sup_le (hWU.trans le_sup_left) le_sup_right
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq U Wᗮ
  rw [htop] at hsum
  have ht : Module.finrank ℝ ↥(⊤ : Submodule ℝ (Eucl r)) =
      Module.finrank ℝ (Eucl r) := by simp
  have horth := W.finrank_add_finrank_orthogonal
  omega

theorem find_slice (U V : Submodule ℝ (Eucl r)) {d : ℕ}
    (h : d + (r - Module.finrank ℝ V) ≤ Module.finrank ℝ U) :
    ∃ W : Submodule ℝ (Eucl r), W ≤ U ∧ W ≤ V ∧ Module.finrank ℝ W = d ∧
     Module.finrank ℝ ↥(U ⊓ Wᗮ) + d = Module.finrank ℝ U := by
  have hU : Module.finrank ℝ U ≤ r := by
    simpa [Eucl] using U.finrank_le
  have hc := codim_two U V
  have hd : d ≤ Module.finrank ℝ ↥(U ⊓ V) := by omega
  obtain ⟨W, hW, hw⟩ := slice_subspace (U ⊓ V) hd
  have hWU : W ≤ U := hW.trans inf_le_left
  have hWV : W ≤ V := hW.trans inf_le_right
  refine ⟨W, hWU, hWV, hw, ?_⟩
  rw [← hw]
  exact slice_orthogonal_finrank U W hWU

end Projection
