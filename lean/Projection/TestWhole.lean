-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.SuffixTests
public import Projection.ScaledTest

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

theorem test_whole_le {μ : Measure ℝ} {c b : ℝ} {z : ℝ → ℝ}
    (hμ : Prob μ) (hb : 0 < b)
    (hz : ContinuousOn z (Icc 0 1)) (hr : MapsTo z (Icc 0 1) (Ico 0 1))
    (hcost : cost z ≤ 2*b) :
    reward μ z ≤ testValue c b μ := by
  have hid : Tendsto (fun r : ℝ => r) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun r : ℝ => r * reward μ z)
      (𝓝[<] (1 : ℝ)) (𝓝 (reward μ z)) := by
    simpa only [one_mul] using hid.mul_const (reward μ z)
  apply le_of_tendsto hlim
  have hpos : Ioi (0 : ℝ) ∈ 𝓝[<] (1 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)
  filter_upwards [hpos, self_mem_nhdsWithin] with r hr₀ hr₁
  have h₀ : 0 ≤ r := (show 0 < r from hr₀).le
  have h₁ : r < 1 := hr₁
  have hadm : Admissible c b (fun x => r * z x) := by
    refine ⟨continuousOn_const.mul hz, ?_,
      Or.inl (scaling_cost hz hr hb hcost h₀ h₁)⟩
    intro x hx
    obtain ⟨hx₀, hx₁⟩ := hr hx
    exact ⟨mul_nonneg h₀ hx₀,
      lt_of_le_of_lt (mul_le_of_le_one_left hx₀ h₁.le) hx₁⟩
  simpa only [reward, integral_const_mul] using admissible_reward_le hμ hadm

end Projection
