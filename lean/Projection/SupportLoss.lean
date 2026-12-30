-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Schedule
public import Projection.StageOrder
public import Projection.CutBinomial

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r q N k : ℕ} {A : Forms r} {P : Module.End ℝ (Eucl r)}

private lemma support_error_bounds {n ξ : ℝ} (hn : 1 ≤ n)
    (hx : 0 ≤ ξ) (hx' : ξ * n^3 ≤ 3) :
    n * ξ ≤ 3 ∧ ξ ≤ 3 := by
  have hn0 : 0 ≤ n := by linarith
  have hn2 : 1 ≤ n^2 := by
    linarith only [hn, sq_nonneg (n - 1)]
  have hn3 : n ≤ n^3 := by
    calc
      n = 1 * n := (one_mul n).symm
      _ ≤ n^2 * n := mul_le_mul_of_nonneg_right hn2 hn0
      _ = n^3 := by ring
  have hnx : n * ξ ≤ 3 := by
    calc
      n * ξ = ξ * n := mul_comm _ _
      _ ≤ ξ * n^3 := mul_le_mul_of_nonneg_left hn3 hx
      _ ≤ 3 := hx'
  refine ⟨hnx, ?_⟩
  linarith only [hnx, mul_le_mul_of_nonneg_right hn hx]

private lemma support_square_bound {n H ξ : ℝ} (hn : 1 ≤ n)
    (hH : H ∈ Icc 0 1) (hx : 0 ≤ ξ) (hx' : ξ * n^3 ≤ 3) :
    n * (H + ξ)^2 ≤ n * H^2 + 15 := by
  obtain ⟨hnx, hx3⟩ := support_error_bounds hn hx hx'
  have hn0 : 0 ≤ n := by linarith
  have h5 : 2 * H + ξ ≤ 5 := by
    linarith only [hH.2, hx3]
  calc
    n * (H + ξ)^2 = n * H^2 + n * ξ * (2 * H + ξ) := by ring
    _ ≤ n * H^2 + n * ξ * 5 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left h5 (mul_nonneg hn0 hx))
    _ ≤ n * H^2 + 15 := by linarith only [hnx]

theorem support_loss {n q H ξ g D : ℝ} (hn : 1 ≤ n) (hq : 0 ≤ q) (hH : H ∈ Icc 0 1)
    (hx : 0 ≤ ξ) (hx' : ξ * n^3 ≤ 3)
    (hg : q^2 - 1 ≤ g * q^2)
    (he : g ≤ D * (H+ξ)^2) (hd : D * q^2 ≤ n * (q+3000)) :
    q - 3015 ≤ n * H^2 := by
  have h15 := support_square_bound hn hH hx hx'
  have hpos : 0 < q + 3000 := by linarith only [hq]
  have hbound : q^2 - 1 ≤ (q + 3000) * (n * H^2 + 15) := by
    calc
      q^2 - 1 ≤ g * q^2 := hg
      _ ≤ D * (H + ξ)^2 * q^2 :=
        mul_le_mul_of_nonneg_right he (sq_nonneg q)
      _ = D * q^2 * (H + ξ)^2 := by ring
      _ ≤ n * (q + 3000) * (H + ξ)^2 :=
        mul_le_mul_of_nonneg_right hd (sq_nonneg (H + ξ))
      _ = (q + 3000) * (n * (H + ξ)^2) := by ring
      _ ≤ (q + 3000) * (n * H^2 + 15) :=
        mul_le_mul_of_nonneg_left h15 hpos.le
  have hfinal : q - 3000 ≤ n * H^2 + 15 := by
    apply le_of_mul_le_mul_left _ hpos
    calc
      (q + 3000) * (q - 3000) = q^2 - 9000000 := by ring
      _ ≤ q^2 - 1 := by linarith
      _ ≤ (q + 3000) * (n * H^2 + 15) := hbound
  linarith only [hfinal]

end Projection
