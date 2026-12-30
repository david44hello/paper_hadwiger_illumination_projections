-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Setup

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic

theorem fiber_dim_le {n r : ℕ} (P : Euc (n+r) →ₗ[ℝ] Euc n)
    (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P)
    {K : Set (Euc (n+r))} (hK : IsConvexBody K)
    (p : Euc n) : fiberDim P K p ≤ r := by
  have hle : vectorSpan ℝ (fiber P K p) ≤ LinearMap.ker P := by
    simp only [vectorSpan, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have hx' : P x = p := hx.2
    have hy' : P y = p := hy.2
    change P (x - y) = 0
    rw [map_sub, hx', hy', sub_self]
  calc
    fiberDim P K p ≤ Module.finrank ℝ (LinearMap.ker P) :=
      Submodule.finrank_mono hle
    _ = Module.finrank ℝ (Euc r) := ι.toLinearEquiv.finrank_eq.symm
    _ = r := by simp [Euc]

private lemma exists_negative_step_of_mem_intrinsicInterior
    {d : ℕ} {F : Set (Euc d)} {w a : Euc d}
    (hw : w ∈ intrinsicInterior ℝ F)
    (ha : a ∈ vectorSpan ℝ F) (ha0 : a ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ (-t) • a + w ∈ F := by
  rcases hw with ⟨x, hx, rfl⟩
  obtain ⟨ε, hε, hball⟩ :=
    Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hnorm : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  let t : ℝ := (ε / 2) / ‖a‖
  have ht : 0 < t := div_pos (half_pos hε) hnorm
  have hv : (-t) • a ∈ (affineSpan ℝ F).direction := by
    rw [direction_affineSpan]
    exact (vectorSpan ℝ F).smul_mem (-t) ha
  have hx' : (x : Euc d) ∈ affineSpan ℝ F := x.property
  have hy : (-t) • a +ᵥ (x : Euc d) ∈ affineSpan ℝ F := by
    apply AffineSubspace.vadd_mem_of_mem_direction <;> assumption
  let y : affineSpan ℝ F := ⟨(-t) • a + (x : Euc d), hy⟩
  have hyball : y ∈ Metric.ball x ε := by
    rw [Metric.mem_ball]
    change dist ((-t) • a + (x : Euc d)) (x : Euc d) < ε
    rw [dist_eq_norm, add_sub_cancel_right, norm_smul, norm_neg,
      Real.norm_eq_abs, abs_of_pos ht]
    have hmul : t * ‖a‖ = ε / 2 := div_mul_cancel₀ _ hnorm.ne'
    rw [hmul]
    exact half_lt_self hε
  exact ⟨t, ht, hball hyball⟩

theorem positive_at_max {d : ℕ} {F : Set (Euc d)} (hc : IsCompact F) (hn : F.Nonempty)
    {D : Finset (Euc d)} (hD : ∀ z ∈ F, ∃ u ∈ D, RelIlluminates F u z)
    {a : Euc d} (ha : a ∈ vectorSpan ℝ F) (ha0 : a ≠ 0) :
    ∃ u ∈ D, 0 < inner ℝ a u := by
  have hcont : Continuous (fun x : Euc d => inner ℝ a x) :=
    continuous_const.inner continuous_id
  obtain ⟨z, hz, hmin⟩ := hc.exists_isMinOn hn hcont.continuousOn
  obtain ⟨u, hu, _, s, hs, hw⟩ := hD z hz
  obtain ⟨t, ht, hy⟩ :=
    exists_negative_step_of_mem_intrinsicInterior hw ha ha0
  refine ⟨u, hu, ?_⟩
  have hle : inner ℝ a z ≤ inner ℝ a ((-t) • a + (z + s • u)) :=
    hmin hy
  rw [inner_add_right, inner_smul_right, inner_add_right, inner_smul_right] at hle
  have haa : 0 < inner ℝ a a := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr ha0) 2
  have hsu : 0 < s * inner ℝ a u := by
    linarith only [hle, mul_pos ht haa]
  exact pos_of_mul_pos_right hsu hs.le

end Projection
