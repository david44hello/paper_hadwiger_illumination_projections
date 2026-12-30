-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.HarmonicFlag

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r : ℕ}

theorem flag_order {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1)
    (hs : (r:ℝ)^2 * δ < 1) {x : Eucl r} {i m j k : Fin r}
    (hi : i < m) (hj : x j ≠ 0) (hk : x k ≠ 0)
    (ha : |termAt δ x i k| ≤ (r:ℝ) * |termAt δ x i j|)
    (hb : |termAt δ x m j| ≤ (r:ℝ) * |termAt δ x m k|) :
    k ≤ j := by
  by_contra h
  have hjk : j < k := lt_of_not_ge h
  let A := (i.val + 1) * k.val + (m.val + 1) * j.val
  let B := (i.val + 1) * j.val + (m.val + 1) * k.val
  have hgap : A + 1 ≤ B := by
    obtain ⟨a, hma⟩ := Nat.exists_eq_add_of_le
      (show i.val + 1 ≤ m.val from hi)
    obtain ⟨b, hkb⟩ := Nat.exists_eq_add_of_le
      (show j.val + 1 ≤ k.val from hjk)
    calc
      A + 1 ≤ A + 1 + (a + b + a * b) := Nat.le_add_right _ _
      _ = B := by
        dsimp [A, B]
        rw [hma, hkb]
        ring
  have hpow : δ ^ B ≤ δ ^ A * δ := by
    rw [← pow_succ]
    exact pow_le_pow_of_le_one hd.le hd'.le hgap
  have hmul := mul_le_mul ha hb (abs_nonneg _)
    (mul_nonneg (Nat.cast_nonneg r) (abs_nonneg _))
  simp only [termAt, abs_mul, abs_pow, abs_of_pos hd, ← pow_mul] at hmul
  have hle : δ ^ A * (|x j| * |x k|) ≤
      (r : ℝ) ^ 2 * (δ ^ B * (|x j| * |x k|)) := by
    dsimp [A, B]
    rw [pow_add, pow_add]
    convert hmul using 1 <;> ring
  have hx : 0 < |x j| * |x k| :=
    mul_pos (abs_pos.mpr hj) (abs_pos.mpr hk)
  have hp : 0 < δ ^ A * (|x j| * |x k|) :=
    mul_pos (pow_pos hd _) hx
  apply (not_lt_of_ge hle)
  calc
    (r : ℝ) ^ 2 * (δ ^ B * (|x j| * |x k|))
        ≤ (r : ℝ) ^ 2 * (δ ^ A * δ * (|x j| * |x k|)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hpow hx.le) (sq_nonneg _)
    _ = (r : ℝ) ^ 2 * δ * (δ ^ A * (|x j| * |x k|)) := by ring
    _ < 1 * (δ ^ A * (|x j| * |x k|)) :=
      mul_lt_mul_of_pos_right hs hp
    _ = δ ^ A * (|x j| * |x k|) := one_mul _

end Projection
