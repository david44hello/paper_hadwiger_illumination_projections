-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.MeanProject

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r h : ℕ} {A : Forms r} {e : OrthonormalBasis (Fin r) ℝ (Eucl r)} {w : Fin r → ℝ}

theorem low_size (e : OrthonormalBasis (Fin r) ℝ (Eucl r)) (w : Fin r → ℝ)
    (hw : ∀ i, w i ∈ Icc 0 1) {t : ℝ} (ht : 0 < t) :
    ((r - Module.finrank ℝ (LowBand e w t) : ℕ):ℝ) ≤ (∑ i, w i)/t := by
  let S : Finset (Fin r) := Finset.univ.filter (fun i => t < w i)
  let L : Eucl r →ₗ[ℝ] (↥S → ℝ) :=
    { toFun := fun x i => ⟪e i.val, x⟫
      map_add' := by
        intro x y
        funext i
        change ⟪e i.val, x + y⟫ = ⟪e i.val, x⟫ + ⟪e i.val, y⟫
        rw [inner_add_right]
      map_smul' := by
        intro c x
        funext i
        change ⟪e i.val, c • x⟫ = c * ⟪e i.val, x⟫
        rw [inner_smul_right] }
  have hker : LinearMap.ker L = LowBand e w t := by
    apply Submodule.ext
    intro x
    rw [LinearMap.mem_ker]
    change L x = 0 ↔ ∀ i, t < w i → ⟪e i, x⟫ = 0
    constructor
    · intro hx i hi
      have hiS : i ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      exact congrFun hx (⟨i, hiS⟩ : ↥S)
    · intro hx
      funext i
      exact hx i.val (Finset.mem_filter.mp i.property).2
  have hdim := LinearMap.finrank_range_add_finrank_ker L
  have hedim : Module.finrank ℝ (Eucl r) = r := by
    simp [Eucl, finrank_euclideanSpace]
  rw [hker, hedim] at hdim
  have hrange : Module.finrank ℝ (LinearMap.range L) ≤ S.card := by
    calc
      _ ≤ Module.finrank ℝ (↥S → ℝ) := (LinearMap.range L).finrank_le
      _ = S.card := by simp [Module.finrank_pi]
  have hcodim : r - Module.finrank ℝ (LowBand e w t) ≤ S.card := by
    omega
  apply (le_div_iff₀ ht).2
  calc
    _ ≤ (S.card : ℝ) * t :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcodim) ht.le
    _ = ∑ _i ∈ S, t := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ S, w i := by
      apply Finset.sum_le_sum
      intro i hi
      exact le_of_lt (Finset.mem_filter.mp hi).2
    _ ≤ ∑ i, w i :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ S) (fun i _ _ => (hw i).1)

end Projection
