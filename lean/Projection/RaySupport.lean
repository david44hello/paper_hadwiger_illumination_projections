-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.MeanProject

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r h : ℕ} {A : Forms r} {e : OrthonormalBasis (Fin r) ℝ (Eucl r)} {w : Fin r → ℝ}

private lemma ray_halfspace_convex (y : Eucl r) (c : ℝ) :
    Convex ℝ {z : Eucl r | ⟪y,z⟫ < c} := by
  intro u hu v hv a b ha hb hab
  change ⟪y,u⟫ < c at hu
  change ⟪y,v⟫ < c at hv
  change ⟪y,a • u + b • v⟫ < c
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  have hsum : a * c + b * c = c := by
    rw [← add_mul, hab, one_mul]
  rcases eq_or_lt_of_le ha with ha0 | ha'
  · have hb1 : b = 1 := by linarith
    rw [← ha0, hb1, zero_mul, one_mul, zero_add]
    exact hv
  · have hu' := mul_lt_mul_of_pos_left hu ha'
    have hv' := mul_le_mul_of_nonneg_left hv.le hb
    linarith only [hu', hv', hsum]

theorem ray_support {S : Finset (Sign r × Eucl r)} {x y : Eucl r}
    (hx : x ∈ rayHull S) (hy : ‖y‖ = 1) {m : Eucl r} {ξ : ℝ}
    (hn : ‖m - x‖ ≤ ξ) :
    ∃ p ∈ S, ⟪y,m⟫ - ξ ≤ |⟪y,p.2⟫| := by
  by_contra h
  have hbad : ∀ p ∈ S, |⟪y,p.2⟫| < ⟪y,m⟫ - ξ := by
    intro p hp
    exact lt_of_not_ge (fun hp' => h ⟨p, hp, hp'⟩)
  have hsub : rayHull S ⊆ {z : Eucl r | ⟪y,z⟫ < ⟪y,m⟫ - ξ} := by
    unfold rayHull
    refine convexHull_min ?_ (ray_halfspace_convex y (⟪y,m⟫ - ξ))
    rintro z (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · change ⟪y,p.2⟫ < ⟪y,m⟫ - ξ
      exact lt_of_le_of_lt (le_abs_self _) (hbad p hp)
    · change ⟪y,-p.2⟫ < ⟪y,m⟫ - ξ
      rw [inner_neg_right]
      exact lt_of_le_of_lt (neg_le_abs _) (hbad p hp)
  have hx' : ⟪y,x⟫ < ⟪y,m⟫ - ξ := hsub hx
  have hbound := abs_real_inner_le_norm y (m - x)
  rw [hy, one_mul, inner_sub_right] at hbound
  have hle : ⟪y,m⟫ - ⟪y,x⟫ ≤ ξ :=
    (le_abs_self _).trans (hbound.trans hn)
  linarith only [hx', hle]

end Projection
