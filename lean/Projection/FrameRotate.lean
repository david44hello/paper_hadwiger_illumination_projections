-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Frames

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic
variable {n r k : ℕ}

theorem rotate_frame {D : Finset (Eucl r)} {γ : ℝ} (hD : FrameSet D k γ)
    {x : Eucl r} (hx : ‖x‖ = 1) :
    ∃ S : Finset (Eucl r), FrameSet S k γ ∧ x ∈ S ∧ -x ∈ S := by
  obtain ⟨d, hd⟩ := hD.1
  by_cases he : d = x
  · subst x
    exact ⟨D, hD, hd, hD.2.2.2.1 d hd⟩
  obtain ⟨_, hk, hu, hn, hs⟩ := hD
  let v : Eucl r := d - x
  have hv : ⟪v, v⟫ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr he))
  let f : Eucl r → Eucl r := fun y =>
    y - (2 * ⟪v, y⟫ / ⟪v, v⟫) • v
  have hfd : f d = x := by
    have hcoeff : 2 * ⟪v, d⟫ = ⟪v, v⟫ := by
      dsimp only [v]
      simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq,
        hu d hd, hx, show ⟪x, d⟫ = ⟪d, x⟫ from real_inner_comm _ _]
      ring
    dsimp only [f]
    rw [hcoeff, div_self hv, one_smul]
    exact sub_sub_cancel d x
  have hneg (y : Eucl r) : f (-y) = -f y := by
    dsimp only [f]
    rw [inner_neg_right, mul_neg, neg_div, neg_smul]
    abel
  have hadj (y u : Eucl r) : ⟪f y, u⟫ = ⟪y, f u⟫ := by
    dsimp only [f]
    conv_lhs => rw [inner_sub_left, real_inner_smul_left]
    conv_rhs => rw [inner_sub_right, inner_smul_right]
    rw [show ⟪y, v⟫ = ⟪v, y⟫ from real_inner_comm _ _]
    ring
  have hinv (y : Eucl r) : f (f y) = y := by
    have hflip : ⟪v, f y⟫ = -⟪v, y⟫ := by
      dsimp only [f]
      rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hv]
      ring
    change f y - (2 * ⟪v, f y⟫ / ⟪v, v⟫) • v = y
    rw [hflip, mul_neg, neg_div, neg_smul, sub_neg_eq_add]
    exact sub_add_cancel _ _
  have hunit (y : Eucl r) (hy : ‖y‖ = 1) : ‖f y‖ = 1 := by
    have h := hadj y (f y)
    simp only [hinv, real_inner_self_eq_norm_sq, hy] at h
    nlinarith [norm_nonneg (f y)]
  have hxS : x ∈ D.image f :=
    Finset.mem_image.mpr ⟨d, hd, hfd⟩
  have hnegS (u : Eucl r) (hu' : u ∈ D.image f) : -u ∈ D.image f := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu'
    exact Finset.mem_image.mpr ⟨-a, hn a ha, hneg a⟩
  refine ⟨D.image f, ⟨⟨x, hxS⟩, Finset.card_image_le.trans hk, ?_, hnegS, ?_⟩,
    hxS, hnegS x hxS⟩
  · intro u hu'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu'
    exact hunit a (hu a ha)
  · intro y hy
    obtain ⟨a, ha, hya⟩ := hs (f y) (hunit y hy)
    refine ⟨f a, ?_, ?_⟩
    · change f a ∈ D.image f
      exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
    · rw [← hadj y a]
      exact hya

end Projection
