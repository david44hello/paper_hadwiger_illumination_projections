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

theorem budget_nat {s f : ℕ} (hs : s < N)
    (ho : 4 * N^6 * (256 + N * stageOverhead N * N^6) ≤ 2^(N/2))
    (hf : f ≤ 256 + N * (stageOverhead N * 2^stageBudget N s) * N^6) :
    4 * N^6 * f ≤ 2^((N-s+8)*2^s) := by
  have hN := (stage_order (s := s) le_rfl hs).2.1
  have hexp : N/2 + stageBudget N s ≤ (N-s+8)*2^s := by
    unfold stageBudget
    omega
  have hone : 1 ≤ (2 : ℕ)^stageBudget N s :=
    one_le_pow₀ (by decide : (1 : ℕ) ≤ 2)
  have h256 : 256 ≤ 256 * (2 : ℕ)^stageBudget N s := by
    simpa only [mul_one] using Nat.mul_le_mul_left 256 hone
  have hf' : f ≤ (256 + N * stageOverhead N * N^6) * 2^stageBudget N s := by
    calc
      f ≤ 256 + N * (stageOverhead N * 2^stageBudget N s) * N^6 := hf
      _ ≤ 256 * 2^stageBudget N s +
          N * (stageOverhead N * 2^stageBudget N s) * N^6 :=
        Nat.add_le_add h256 le_rfl
      _ = (256 + N * stageOverhead N * N^6) * 2^stageBudget N s := by
        ring
  calc
    4 * N^6 * f ≤
        4 * N^6 * ((256 + N * stageOverhead N * N^6) * 2^stageBudget N s) :=
      Nat.mul_le_mul_left _ hf'
    _ = 4 * N^6 * (256 + N * stageOverhead N * N^6) * 2^stageBudget N s := by
      rw [← mul_assoc]
    _ ≤ 2^(N/2) * 2^stageBudget N s :=
      Nat.mul_le_mul_right _ ho
    _ = 2^(N/2 + stageBudget N s) := by rw [pow_add]
    _ ≤ 2^((N-s+8)*2^s) :=
      pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) hexp

end Projection
