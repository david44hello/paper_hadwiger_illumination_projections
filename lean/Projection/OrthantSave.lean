-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Kernel
public import Projection.PerturbCell
public import Projection.FormBridge
public import HadwigerChromatic.Core.DanzerGrunbaum

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic

private lemma exists_adjacent_direction {r : ℕ} (hr : 2 ≤ r)
    {f : Fin r → (Euc r →ₗ[ℝ] ℝ)} (hf : LinearIndependent ℝ f)
    (σ₀ : Fin r → Bool) (i : Fin r) :
    ∃ b : Euc r, ‖b‖ = 1 ∧ f i b = 0 ∧
      ∀ j, j ≠ i → 0 < signVal (σ₀ j) * f j b := by
  let A : Forms r := formsLinearEquiv hf
  let w : Fin r → ℝ := fun j => if j = i then 0 else signVal (σ₀ j)
  let x : Euc r := A.symm w
  have hx : ∀ j, f j x = w j := by
    intro j
    rw [← formsLinearEquiv_apply hf]
    exact congrFun (A.apply_symm_apply w) j
  have hpos : ∀ j, j ≠ i → 0 < signVal (σ₀ j) * f j x := by
    intro j hji
    have hw : w j = signVal (σ₀ j) := by simp [w, hji]
    rw [hx j, hw]
    cases σ₀ j <;> simp [signVal]
  haveI : Nontrivial (Fin r) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by
      rw [Fintype.card_fin]
      omega)
  obtain ⟨j, hji⟩ := exists_ne i
  have hx0 : x ≠ 0 := by
    intro h
    have hp := hpos j hji
    simp [h] at hp
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  refine ⟨‖x‖⁻¹ • x, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne']
  · rw [map_smul, hx i]
    simp [w]
  · intro k hki
    rw [map_smul, smul_eq_mul, mul_left_comm]
    exact mul_pos (inv_pos.mpr hn) (hpos k hki)

theorem save_list {r : ℕ} (hr : 2 ≤ r)
    {f : Fin r → (Euc r →ₗ[ℝ] ℝ)} {F : Set (Euc r)}
    (hF : IsOrthantTransversalBody f F)
    (hnotbox : ¬ ∃ a b : Fin r → ℝ, (∀ i, a i < b i) ∧
      F = {v : Euc r | ∀ i, f i v ∈ Set.Icc (a i) (b i)}) :
    ∃ L : Finset (Euc r), L.Nonempty ∧ L.card < 2^r ∧
      (∀ u ∈ L, ‖u‖ = 1) ∧ IlluminatesSet F L (frontier F) := by
  obtain ⟨σ₀, hsave⟩ := orthant_missing_corner_saving hr hF hnotbox
  let A : Forms r := formsLinearEquiv hF.1
  choose L_far hfar using open_cell_nonempty (show 0 < r by omega) A
  have htrans : IsOrthantTransversal f L_far := by
    have ht := (cell_iff A L_far).mp hfar
    intro σ
    refine ⟨(ht σ).1, ?_⟩
    intro i
    rw [← formsLinearEquiv_apply hF.1]
    exact (ht σ).2 i
  choose b_adj hb_adj using exists_adjacent_direction hr hF.1 σ₀
  obtain ⟨L, hL, _, _, hill⟩ :=
    hsave L_far (fun σ _ => htrans σ) b_adj hb_adj 1 zero_lt_one
  have hcard : (Finset.univ.erase σ₀).card = 2 ^ r - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ σ₀), Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hpow : 1 < (2 : ℕ) ^ r := by
    exact one_lt_pow₀ (by norm_num) (by omega)
  refine ⟨(Finset.univ.erase σ₀).image L, ?_, ?_, ?_, hill⟩
  · have hne : (Finset.univ.erase σ₀).Nonempty := by
      apply Finset.card_pos.mp
      omega
    obtain ⟨σ, hσ⟩ := hne
    exact ⟨L σ, Finset.mem_image_of_mem L hσ⟩
  · apply lt_of_le_of_lt Finset.card_image_le
    omega
  · intro u hu
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hu
    exact (hL σ (Finset.mem_erase.mp hσ).1).1

end Projection
