-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Orthant

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r n h k : ℕ}

theorem frank_step {a e v : Eucl r} {δ : ℝ} {j : ℕ}
    (ha : ‖a‖ ≤ 1) (hv : ‖v‖ ≤ 1) (he : ‖e‖ ≤ 2*j)
    (hδ : 0 < δ)
    (hgain : ⟪e, a⟫ - δ * ‖e‖ ≤ ⟪e,v⟫) :
    ‖e + a - v‖^2 ≤ ‖e‖^2 + 4*δ*j + 4 := by
  have hav : ‖a - v‖ ≤ 2 := by
    linarith [norm_sub_le a v]
  have hav2 : ‖a - v‖ ^ 2 ≤ (2 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hav 2
  have hδe := mul_le_mul_of_nonneg_left he hδ.le
  rw [add_sub_assoc, norm_add_sq_real, inner_sub_right]
  linarith only [hav2, hgain, hδe]

theorem good_fraction {ι : Type} [Fintype ι] [Nonempty ι] (w : ι → ℝ)
    (hw : ∀ i, |w i| ≤ 1) {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) :
    let m := (∑ i, w i) / Fintype.card ι
    δ/2 * (Fintype.card ι:ℝ) ≤ (Finset.univ.filter fun i => m-δ < w i).card := by
  intro m
  have hcard : 0 < Fintype.card ι := Fintype.card_pos
  have hc : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    exact_mod_cast hcard
  have hm : m * (Fintype.card ι : ℝ) = ∑ i, w i :=
    div_mul_cancel₀ _ hc.ne'
  by_cases ht : m - δ < -1
  · have hall : (Finset.univ.filter fun i => m - δ < w i) = Finset.univ := by
      ext i
      constructor
      · intro hi
        exact (Finset.mem_filter.mp hi).1
      · intro hi
        exact Finset.mem_filter.mpr ⟨hi, ht.trans_le (abs_le.mp (hw i)).1⟩
    rw [hall, Finset.card_univ]
    linarith only [mul_le_mul_of_nonneg_right hd' hc.le, hc]
  · have ht' : -1 ≤ m - δ := le_of_not_gt ht
    have hsum :
        (∑ i, (w i - (m - δ))) ≤
          ∑ i, if m - δ < w i then (2 : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs with hi
      · linarith only [ht', (abs_le.mp (hw i)).2]
      · exact sub_nonpos.mpr (le_of_not_gt hi)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hsum
    linarith only [hm, hsum]

end Projection
