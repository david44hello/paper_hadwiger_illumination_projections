-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.IntervalHull

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic

variable {n : ℕ} {P : Euc (n+1) →ₗ[ℝ] Euc n}
    {Q : Set (Euc (n+1))} {B : Set (Euc n)}

theorem tilt_along (H : IntervalHull P Q B) (lift : Euc n → Euc (n+1))
    (hlift : ∀ u, P (lift u) = u) {z : Euc (n+1)} (hz : z ∈ Q)
    {u : Euc n} (hu : Illuminates B u (P z))
    {d : LinearMap.ker P} (hd : ‖d‖ = 1)
    (hm : ∀ w ∈ restrictedNormals P Q z, inner ℝ w d ≤ -1) :
    ∀ᶠ k : ℕ in atTop, Illuminates Q (d.val + (1/((k:ℝ)+1)) • lift u) z := by
  have hpos : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1) := by
    intro k
    positivity
  by_cases hi : z ∈ interior Q
  · apply Filter.Eventually.of_forall
    intro k
    refine illuminates_of_mem_interior ?_ hi
    intro he
    have hker : P d.val = 0 := d.property
    have h := congrArg P he
    rw [map_add, hker, zero_add, map_smul, hlift u, map_zero] at h
    exact (smul_ne_zero (hpos k).ne' hu.1) h
  · have hfr : z ∈ frontier Q := by
      rw [H.source.frontier_eq_sdiff]
      exact ⟨hz, hi⟩
    have hu' : Illuminates (P '' Q) u (P z) := by
      rw [H.image]
      exact hu
    have htend : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact inward_tilt_limit_test P H.onto H.source
      (z := fun _ : ℕ => z) (z_lim := z)
      (fun _ => hfr) tendsto_const_nhds hu' (hlift u)
      (d := fun _ : ℕ => d) (fun _ => hd)
      (c := 1) zero_lt_one (Filter.Eventually.of_forall fun _ => hm)
      (ε := fun k : ℕ => 1 / ((k : ℝ) + 1)) hpos htend

end Projection
