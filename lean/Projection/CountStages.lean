-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Amortized
public import Projection.NegligibleFee
public import Projection.CalendarIndex
public import Projection.BudgetNat
public import Projection.CapCost

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r N : ℕ} {A : Forms r}

def Cheap (N : ℕ) :=
  4 * N^6 * (256 + N * stageOverhead N * N^6) ≤ 2^(N/2)

def SmallFee (N : ℕ) :=
  (256 + 12288 * (Nat.log 2 N + 2^35)) * (Nat.log 2 N)^2 ≤ N

theorem size_bound (hn : 1 ≤ N) (hr : 256 * 2^N ≤ r) (ho : Cheap N)
    {L : LayerFrame A N} {U : ℕ → Finset (Eucl r)} (ht : ∀ s < N, StageTargets L s (U s))
    {m : ℕ} (hm : m ≤ 256) :
    (∀ s < N, 2 * (↑(m + ∑ j ∈ Finset.range (s+1), (U j).card * N^6):ℝ) ≤
        (↑(N^6:ℕ):ℝ)⁻¹ / 2 * (Nat.choose r (2^s) : ℝ)) ∧
      2 * (m + ∑ j ∈ Finset.range N, (U j).card * N^6) < 2^(r-1) := by
  have h (s) (hs : s < N) := budget_nat hs ho (Nat.add_le_add hm (targets_count ht hs))
  constructor
  · intro s hs
    have hx := (h s hs).trans (budget_choose hs hr)
    let f := m + ∑ j ∈ Finset.range (s+1), (U j).card * N^6
    have hx' : (4:ℝ) * ↑(N^6:ℕ) * f ≤ Nat.choose r (2^s) := by exact_mod_cast hx
    have hp : (0:ℝ) < ↑(N^6:ℕ) := by positivity
    apply le_of_mul_le_mul_left _ hp
    conv_rhs => rw [← mul_assoc,← mul_div_assoc,mul_inv_cancel₀ hp.ne']
    change _ * (2 * (f:ℝ)) ≤ _
    linarith only [hx']
  · have hlast : N-1 < N := by omega
    have hz := h _ hlast
    rw [Nat.sub_add_cancel hn] at hz
    have hp : 0 < (2:ℕ)^N := by positivity
    have he := (stage_order le_rfl hlast).2.2
    have hle : 2 ≤ 4 * N^6 := by
      have hpow : 0 < N^6 := by positivity
      omega
    refine lt_of_le_of_lt ((Nat.mul_le_mul_right _ hle).trans hz) ?_
    exact Nat.pow_lt_pow_right (by decide) (by omega)

end Projection
