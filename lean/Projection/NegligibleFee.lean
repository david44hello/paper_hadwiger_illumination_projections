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

private lemma fee_step (q : ℕ) (hq : 100 ≤ q) :
    (256 + 12288 * (q + 1 + 2^35)) * (q + 1)^2 ≤
      (256 + 12288 * (q + 2^35)) * q^2 * 2 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hq
  ring_nf
  omega

private lemma fee_bound (q : ℕ) (hq : 100 ≤ q) :
    (256 + 12288 * (q + 2^35)) * q^2 ≤ 2^q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ q hq ih =>
    rw [pow_succ 2 q]
    exact (fee_step q hq).trans (Nat.mul_le_mul_right 2 ih)

theorem negligible_fee :
    ∀ᶠ N : ℕ in atTop, (256 + 12288 * (Nat.log 2 N + 2^35)) * (Nat.log 2 N)^2 ≤ N := by
  filter_upwards [eventually_ge_atTop (2^100 : ℕ)] with N hN
  have hpos : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have hlog : 100 ≤ Nat.log 2 N := by
    apply Nat.le_log_of_pow_le <;> first | exact hN | omega
  exact (fee_bound (Nat.log 2 N) hlog).trans (Nat.pow_log_le_self 2 hpos.ne')

end Projection
