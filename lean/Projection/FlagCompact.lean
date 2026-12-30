-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.HarmonicFlag

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r : ℕ}

theorem compact_flag {R : ℝ} (v : ℕ → Sign r → Eucl r)
    (hu : ∀ k s, ‖v k s‖ = 1)
    (hs : ∀ k, Supports (Set.range (v k)) R)
    (he : ∀ k s (i : Fin r), i.val < (changes s).card → |v k s i| ≤ 1/((k:ℝ)+1)) :
    ∃ x, flagLimit (r := r) x ∧ Supports (Set.range x) R := by
  let K : Set (Sign r → Eucl r) :=
    Set.pi Set.univ (fun _ : Sign r => Metric.closedBall (0 : Eucl r) 1)
  have hK : IsCompact K := by
    apply isCompact_univ_pi
    intro s
    exact isCompact_closedBall _ _
  have hv : ∀ k, v k ∈ K := by
    intro k s _
    simp [Metric.mem_closedBall, hu]
  obtain ⟨x, _, φ, hφ, hlim⟩ := hK.tendsto_subseq hv
  have hconv : ∀ s, Tendsto (fun n => v (φ n) s) atTop (𝓝 (x s)) := by
    intro s
    exact tendsto_pi_nhds.mp hlim s
  refine ⟨x, ?_, ?_⟩
  · intro s
    constructor
    · have hn : Tendsto (fun n => ‖v (φ n) s‖) atTop (𝓝 ‖x s‖) :=
        (hconv s).norm
      simp only [hu] at hn
      exact tendsto_nhds_unique hn tendsto_const_nhds
    · intro i hi
      have hc : Continuous (fun z : Eucl r => z i) :=
        (EuclideanSpace.proj i : Eucl r →L[ℝ] ℝ).continuous
      have ha : Tendsto (fun n => |v (φ n) s i|) atTop (𝓝 |x s i|) :=
        ((hc.tendsto (x s)).comp (hconv s)).abs
      have hb : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hz : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
        hb.comp hφ.tendsto_atTop
      have hle : |x s i| ≤ 0 :=
        le_of_tendsto_of_tendsto ha hz
          (Eventually.of_forall fun n => he (φ n) s i hi)
      exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
  · intro y hy
    by_contra h
    have hlt : ∀ s, ⟪y, x s⟫ < R := by
      intro s
      exact lt_of_not_ge fun hge => h ⟨x s, Set.mem_range_self s, hge⟩
    have hev : ∀ᶠ n in atTop, ∀ s, ⟪y, v (φ n) s⟫ < R := by
      rw [Filter.eventually_all]
      intro s
      have hc : Continuous (fun z : Eucl r => ⟪y, z⟫) := by
        fun_prop
      exact ((hc.tendsto (x s)).comp (hconv s)).eventually
        (gt_mem_nhds (hlt s))
    obtain ⟨n, hn⟩ := hev.exists
    obtain ⟨u, ⟨s, rfl⟩, hge⟩ := hs (φ n) y hy
    exact (hn s).not_ge hge

end Projection
