-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.StageBasis
public import Projection.BandInverse

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r q h : ℕ} {A : Forms r}
    {e : OrthonormalBasis (Fin r) ℝ (Eucl r)} {w : Fin r → ℝ}

theorem band_feasible (he : ∀ i, loss A h (e i) = w i • e i) (hw : ∀ i, w i ∈ Icc 0 1)
    {x : Eucl r} (hx : x ∈ LowBand e w (1/8)) (hy : ‖x‖^2 + 4*⟪loss A h x,x⟫ ≤ 1) :
    Feasible A h x := by
  obtain ⟨u,hu,h'⟩ := low_inverse he hw hx
  change u - (u - avgProject A h u) = x at hu
  rw [sub_sub_cancel] at hu
  exact ⟨u,by nlinarith [h'.trans hy],hu⟩

theorem sum_orthogonal_norm_sq (x : Fin q → Eucl r) (hx : Pairwise fun i j => ⟪x i,x j⟫ = 0) :
    ‖∑ i, x i‖^2 = ∑ i, ‖x i‖^2 := by
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [inner_sum,Finset.sum_eq_single i, real_inner_self_eq_norm_sq]
  · intro j _ h
    exact hx h.symm
  · simp

theorem sum_decay (q : ℕ) : (∑ i : Fin q, decay i.val) ≤ 5 := by
  rw [Fin.sum_univ_eq_sum_range]
  unfold decay
  rw [geom_sum_eq (by norm_num : (4/5:ℝ) ≠ 1)]
  norm_num
  nlinarith [pow_nonneg (show (0:ℝ) ≤ 4/5 by norm_num) q]

theorem band_sum {P : Module.End ℝ (Eucl r)} (x : Fin q → Eucl r)
    (ho : Pairwise fun i j => ⟪x i,x j⟫ = 0)
    (hc : ∀ i j, ⟪P (x i),x j⟫ ≤
        decay i.val * decay j.val * (‖x i‖^2 + ‖x j‖^2) / 16) :
    ‖∑ i, x i‖^2 + 4*⟪P (∑ i, x i),∑ i, x i⟫ ≤
      ∑ i, (1 + 3 * decay i.val) * ‖x i‖^2 := by
  let D := ∑ i : Fin q, decay i.val
  let X := ∑ i, decay i.val * ‖x i‖^2
  have hX : 0 ≤ X := Finset.sum_nonneg fun i _ =>
    mul_nonneg (decay_bounds _).1.le (sq_nonneg _)
  have hb : 16 * ⟪P (∑ i, x i),∑ i, x i⟫ ≤ X*D + D*X := by
    rw [map_sum,sum_inner,Finset.mul_sum]
    unfold X D
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [inner_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => by linarith only [hc i j]
  have hd : D ≤ 5 := sum_decay q
  have ht : (∑ i, (1 + 3 * decay i.val) * ‖x i‖^2) = (∑ i, ‖x i‖^2) + 3 * X := by
    unfold X
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [ht, sum_orthogonal_norm_sq x ho]
  linarith only [hb,hX,mul_le_mul_of_nonneg_left hd hX]

theorem block_price (b : Eucl q) (hb : ‖b‖ = 1) (d : Fin q → Eucl r)
    (hd : ∀ i, ‖d i‖ = 1) :
    (∑ i, (1 + 3 * decay i.val) * ‖(unitScale i.val * b i) • d i‖^2) = 1 := by
  calc
    _ = ∑ i, (b i)^2 := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [norm_smul,hd i,mul_one,Real.norm_eq_abs,sq_abs,mul_pow,
        ← mul_assoc,(unitScale_bounds _).2.2,one_mul]
    _ = ‖b‖^2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp
    _ = 1 := by rw [hb,one_pow]

end Projection
