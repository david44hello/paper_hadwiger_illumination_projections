-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Restriction

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic

private lemma not_fixed_bit {n : ℕ} {V : Finset (Corner n)} {B : Set (Euc n)}
    (h : IsConvexBody B) (hull : B = convexHull ℝ (bits '' (V : Set (Corner n))))
    (i : Fin n) (c : ℝ) (hfix : ∀ A ∈ V, bits A i = c) : False := by
  have hsub : B ⊆ {x : Euc n | x i = c} := by
    rw [hull]
    refine convexHull_min ?_ ?_
    · rintro _ ⟨A, hA, rfl⟩
      exact hfix A hA
    · intro x hx y hy a b _ _ hab
      change x i = c at hx
      change y i = c at hy
      change a * x i + b * y i = c
      rw [hx, hy, ← add_mul, hab, one_mul]
  obtain ⟨z, hz⟩ := h.interior_nonempty
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  let e : Euc n := EuclideanSpace.single i (1 : ℝ)
  have he : ‖e‖ = 1 := by
    simp [e]
  have hei : e i = 1 := by
    simp [e]
  have hw : z + (r / 2) • e ∈ Metric.ball z r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos (half_pos hr), he, mul_one]
    exact half_lt_self hr
  have hz' : z i = c := hsub (interior_subset hz)
  have hw' : z i + (r / 2) * e i = c := hsub (hball hw)
  rw [hei, mul_one, hz'] at hw'
  linarith

theorem all_bits {n : ℕ} {V : Finset (Corner n)} {B : Set (Euc n)}
    (h : IsConvexBody B) (hull : B = convexHull ℝ (bits '' (V : Set (Corner n)))) :
    V.Nonempty ∧ ∀ i : Fin n, ∃ A ∈ V, ∃ C ∈ V, i ∈ A ∧ i ∉ C := by
  constructor
  · by_contra hV
    have h0 : V = ∅ := Finset.not_nonempty_iff_eq_empty.mp hV
    have hB : B = ∅ := by
      simp [hull, h0]
    exact h.nonempty.ne_empty hB
  · intro i
    have hone : ∃ A ∈ V, i ∈ A := by
      by_contra hn
      apply not_fixed_bit h hull i 0
      intro A hA
      have hi : i ∉ A := fun hi => hn ⟨A, hA, hi⟩
      change (if i ∈ A then (1 : ℝ) else 0) = 0
      exact if_neg hi
    have hzero : ∃ C ∈ V, i ∉ C := by
      by_contra hn
      apply not_fixed_bit h hull i 1
      intro C hC
      have hi : i ∈ C := by
        by_contra hi
        exact hn ⟨C, hC, hi⟩
      change (if i ∈ C then (1 : ℝ) else 0) = 1
      exact if_pos hi
    obtain ⟨A, hA, hiA⟩ := hone
    obtain ⟨C, hC, hiC⟩ := hzero
    exact ⟨A, hA, C, hC, hiA, hiC⟩

end Projection
