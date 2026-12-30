-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Kernel

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic

theorem orthant_box {r : ℕ} {f : Fin r → (Euc r →ₗ[ℝ] ℝ)}
    (hf : LinearIndependent ℝ f) {C : Set (Euc r)}
    {a b : Fin r → ℝ} (hab : ∀ i, a i < b i)
    (he : C = {v : Euc r | ∀ i, f i v ∈ Set.Icc (a i) (b i)}) :
    IsParallelotope C := by
  let g : Fin r → (Euc r →ₗ[ℝ] ℝ) :=
    fun i => (b i - a i)⁻¹ • f i
  have hg : LinearIndependent ℝ g := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro c hc i
    have hsum : ∑ j : Fin r, (c j * (b j - a j)⁻¹) • f j = 0 := by
      simpa only [g, smul_smul] using hc
    have hi := Fintype.linearIndependent_iff.mp hf
      (fun j => c j * (b j - a j)⁻¹) hsum i
    exact (mul_eq_zero.mp hi).resolve_right
      (inv_ne_zero (sub_pos.mpr (hab i)).ne')
  let e : Euc r ≃ₗ[ℝ] Euc r :=
    (formsLinearEquiv hg).trans (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm
  let t : Euc r := WithLp.toLp 2 (fun i => a i / (b i - a i))
  let Φ : Euc r ≃ᵃ[ℝ] Euc r :=
    { toFun := fun v => e v - t
      invFun := fun w => e.symm (w + t)
      left_inv := by
        intro v
        simp
      right_inv := by
        intro w
        simp
      linear := e
      map_vadd' := by
        intro p v
        simp [vadd_eq_add, add_sub_assoc] }
  have hΦ (v : Euc r) (i : Fin r) :
      Φ v i = (f i v - a i) / (b i - a i) := by
    change formsLinearEquiv hg v i - a i / (b i - a i) =
      (f i v - a i) / (b i - a i)
    rw [formsLinearEquiv_apply]
    change (b i - a i)⁻¹ * f i v - a i / (b i - a i) =
      (f i v - a i) / (b i - a i)
    simp only [div_eq_mul_inv]
    ring
  have hpre : Φ ⁻¹' unitCube r = C := by
    rw [he]
    apply Set.ext
    intro v
    change (∀ i : Fin r, Φ v i ∈ Set.Icc (0 : ℝ) 1) ↔
      ∀ i : Fin r, f i v ∈ Set.Icc (a i) (b i)
    refine forall_congr' fun i => ?_
    have hi : 0 < b i - a i := sub_pos.mpr (hab i)
    rw [hΦ, Set.mem_Icc, Set.mem_Icc, le_div_iff₀ hi, div_le_iff₀ hi,
      zero_mul, one_mul]
    constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith
  refine ⟨Φ.symm, ?_⟩
  rw [← hpre]
  apply Set.ext
  intro v
  constructor
  · rintro ⟨w, hw, rfl⟩
    change Φ (Φ.symm w) ∈ unitCube r
    rw [Φ.apply_symm_apply]
    exact hw
  · intro hv
    exact ⟨Φ v, hv, Φ.symm_apply_apply v⟩

end Projection
