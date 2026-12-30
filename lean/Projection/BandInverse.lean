-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.MeanProject

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r h : ℕ} {A : Forms r} {e : OrthonormalBasis (Fin r) ℝ (Eucl r)} {w : Fin r → ℝ}

private lemma band_expand (e : OrthonormalBasis (Fin r) ℝ (Eucl r))
    (x : Eucl r) :
    (∑ i, ⟪e i,x⟫ • e i) = x := by
  simpa only [e.repr_apply_apply] using e.sum_repr x

private lemma band_coord (e : OrthonormalBasis (Fin r) ℝ (Eucl r))
    (c : Fin r → ℝ) (i : Fin r) :
    ⟪e i, ∑ j, c j • e j⟫ = c i := by
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_right, real_inner_self_eq_norm_sq,
      e.orthonormal.1 i, one_pow, mul_one]
  · intro j _ hji
    rw [inner_smul_right, e.orthonormal.2 hji.symm, mul_zero]
  · simp

private lemma band_map_sum {P : Module.End ℝ (Eucl r)}
    (he : ∀ i, P (e i) = w i • e i) (c : Fin r → ℝ) :
    P (∑ i, c i • e i) = ∑ i, (c i * w i) • e i := by
  simp only [map_sum, map_smul, he, smul_smul]

private lemma band_norm (e : OrthonormalBasis (Fin r) ℝ (Eucl r))
    (x : Eucl r) :
    ‖x‖^2 = ∑ i, ⟪e i,x⟫^2 := by
  calc
    ‖x‖^2 = ⟪x,x⟫ := by rw [real_inner_self_eq_norm_sq]
    _ = ⟪∑ i, ⟪e i,x⟫ • e i, x⟫ := by rw [band_expand e x]
    _ = ∑ i, ⟪e i,x⟫^2 := by
      simp only [sum_inner, real_inner_smul_left, pow_two]

private lemma band_energy {P : Module.End ℝ (Eucl r)}
    (he : ∀ i, P (e i) = w i • e i) (x : Eucl r) :
    ⟪P x,x⟫ = ∑ i, w i * ⟪e i,x⟫^2 := by
  calc
    ⟪P x,x⟫ = ⟪P (∑ i, ⟪e i,x⟫ • e i), x⟫ := by
      rw [band_expand e x]
    _ = ∑ i, w i * ⟪e i,x⟫^2 := by
      rw [band_map_sum he, sum_inner]
      apply Finset.sum_congr rfl
      intro i _
      rw [real_inner_smul_left]
      ring

private lemma band_scalar (a t : ℝ) (ht : 0 ≤ t)
    (ha : 1/8 < t → a = 0) :
    a / (1-t) - a / (1-t) * t = a ∧
      (a / (1-t))^2 ≤ a^2 + 4 * (t * a^2) := by
  by_cases h : t ≤ 1/8
  · have hp : 0 < 1-t := by linarith
    have hmul : a / (1-t) * (1-t) = a :=
      div_mul_cancel₀ a hp.ne'
    have hsq : t^2 ≤ t/8 := by
      nlinarith [mul_le_mul_of_nonneg_left h ht]
    have hbound : 1 ≤ (1 + 4*t) * (1-t)^2 := by
      nlinarith [pow_nonneg ht 3]
    constructor
    · simpa only [mul_sub, mul_one] using hmul
    · calc
        (a / (1-t))^2
            ≤ (a / (1-t))^2 * ((1 + 4*t) * (1-t)^2) := by
              simpa only [mul_one] using
                mul_le_mul_of_nonneg_left hbound (sq_nonneg (a / (1-t)))
        _ = (a / (1-t) * (1-t))^2 * (1 + 4*t) := by ring
        _ = a^2 + 4 * (t * a^2) := by
          rw [hmul]
          ring
  · rw [ha (lt_of_not_ge h)]
    simp

theorem low_inverse {P : Module.End ℝ (Eucl r)}
    (he : ∀ i, P (e i) = w i • e i) (hw : ∀ i, w i ∈ Icc 0 1)
    {x : Eucl r} (hx : x ∈ LowBand e w (1/8)) :
    ∃ u : Eucl r, u - P u = x ∧ ‖u‖^2 ≤ ‖x‖^2 + 4 * ⟪P x,x⟫ := by
  change ∀ i, 1/8 < w i → ⟪e i,x⟫ = 0 at hx
  let c : Fin r → ℝ := fun i => ⟪e i,x⟫ / (1 - w i)
  let u : Eucl r := ∑ i, c i • e i
  have hc (i : Fin r) :
      c i - c i * w i = ⟪e i,x⟫ ∧
        (c i)^2 ≤ ⟪e i,x⟫^2 + 4 * (w i * ⟪e i,x⟫^2) :=
    band_scalar ⟪e i,x⟫ (w i) (hw i).1 (hx i)
  refine ⟨u, ?_, ?_⟩
  · calc
      u - P u = (∑ i, c i • e i) - ∑ i, (c i * w i) • e i := by
        unfold u
        rw [band_map_sum he]
      _ = ∑ i, ⟪e i,x⟫ • e i := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [← sub_smul, (hc i).1]
      _ = x := band_expand e x
  · rw [band_norm e u, band_norm e x, band_energy he x,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hu : ⟪e i,u⟫ = c i := band_coord e c i
    rw [hu]
    exact (hc i).2

end Projection
