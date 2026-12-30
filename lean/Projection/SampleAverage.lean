-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Sampling

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r h B : ℕ} {A : Forms r} {m : Eucl r} {δ : ℝ}

theorem sample_average {u : Eucl r} (hu : ‖u‖ ≤ 1) (hh : h ≤ r)
    (v : Finset (Fin r) → Eucl r) (hv : goodCut A u h v)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    let F := Finset.powersetCard h (Finset.univ : Finset (Fin r))
    let a := (F.card:ℝ)⁻¹ • ∑ s ∈ F, v s
    ‖a‖ ≤ 1 ∧ ∀ y : Eucl r, ‖y‖ = 1 →
      δ / 2 * (Nat.choose r h : ℝ) ≤
        ((F.filter fun s => ⟪y,a⟫ - δ < ⟪y,v s⟫).card:ℝ) := by
  intro F a
  have hcard : F.card = Nat.choose r h := by
    simp [F, Finset.card_powersetCard]
  have hpos : 0 < F.card := by
    rw [hcard]
    exact Nat.choose_pos hh
  have hposR : (0 : ℝ) < (F.card : ℝ) := by
    exact_mod_cast hpos
  have hnorm : ∀ s ∈ F, ‖v s‖ ≤ 1 := by
    intro s hs
    exact (hv s hs).2.trans hu
  constructor
  · unfold a
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hposR)]
    calc
      (F.card : ℝ)⁻¹ * ‖∑ s ∈ F, v s‖
          ≤ (F.card : ℝ)⁻¹ * ∑ s ∈ F, ‖v s‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_pos.mpr hposR).le
      _ ≤ (F.card : ℝ)⁻¹ * ∑ _s ∈ F, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hnorm) (inv_pos.mpr hposR).le
      _ = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hposR.ne']
  · intro y hy
    letI : Nonempty ↥F := by
      obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
      exact ⟨⟨s, hs⟩⟩
    let w : ↥F → ℝ := fun s => ⟪y, v s.val⟫
    have hw : ∀ s, |w s| ≤ 1 := by
      intro s
      calc
        |w s| ≤ ‖y‖ * ‖v s.val‖ := abs_real_inner_le_norm y (v s.val)
        _ ≤ 1 := by
          rw [hy, one_mul]
          exact hnorm s.val s.property
    have hc : Fintype.card ↥F = F.card := Fintype.card_coe F
    have hsum : (∑ s : ↥F, w s) = ∑ s ∈ F, ⟪y, v s⟫ := by
      change (∑ s ∈ F.attach, ⟪y, v s.val⟫) = _
      exact Finset.sum_attach F (fun s => ⟪y, v s⟫)
    have hmean : (∑ s : ↥F, w s) / (Fintype.card ↥F : ℝ) = ⟪y, a⟫ := by
      rw [hsum, hc, div_eq_inv_mul]
      unfold a
      rw [inner_smul_right, inner_sum]
    have hfrac :
        δ / 2 * (Fintype.card ↥F : ℝ) ≤
          ((Finset.univ.filter fun s : ↥F =>
            (∑ i, w i) / (Fintype.card ↥F : ℝ) - δ < w s).card : ℝ) :=
      good_fraction w hw hδ hδ'
    rw [hmean, hc, hcard] at hfrac
    let G := Finset.univ.filter fun s : ↥F => ⟪y, a⟫ - δ < w s
    have himage :
        G.image Subtype.val = F.filter fun s => ⟪y, a⟫ - δ < ⟪y, v s⟫ := by
      ext s
      simp only [G, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t.property, ht⟩
      · rintro ⟨hs, ht⟩
        exact ⟨⟨s, hs⟩, ht, rfl⟩
    have hG : (G.image Subtype.val).card = G.card :=
      Finset.card_image_of_injective G Subtype.val_injective
    rw [← himage, hG]
    exact hfrac

end Projection
