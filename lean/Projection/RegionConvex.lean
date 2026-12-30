-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Sampling

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r h B : ℕ} {A : Forms r} {m : Eucl r} {δ : ℝ}

theorem region_open (m y : Eucl r) (δ : ℝ) :
    IsOpen (goodRegion m y δ) ∧ Convex ℝ (goodRegion m y δ) := by
  have hreg : goodRegion m y δ =
      Metric.ball (0 : Eucl r) 1 ∩
        {v : Eucl r | ⟪y,m⟫ - δ < ⟪y,v⟫} := by
    ext v
    simp only [goodRegion, mem_setOf_eq, mem_inter_iff, Metric.mem_ball,
      dist_zero_right]
  rw [hreg]
  have hc : Continuous (fun v : Eucl r => ⟪y,v⟫) := by
    fun_prop
  refine ⟨Metric.isOpen_ball.inter (isOpen_lt continuous_const hc),
    (convex_ball _ _).inter ?_⟩
  intro x hx z hz a b ha hb hab
  change ⟪y,m⟫ - δ < ⟪y,x⟫ at hx
  change ⟪y,m⟫ - δ < ⟪y,z⟫ at hz
  change ⟪y,m⟫ - δ < ⟪y,a • x + b • z⟫
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  calc
    ⟪y,m⟫ - δ < min ⟪y,x⟫ ⟪y,z⟫ := lt_min hx hz
    _ = a * min ⟪y,x⟫ ⟪y,z⟫ + b * min ⟪y,x⟫ ⟪y,z⟫ := by
      rw [← add_mul, hab, one_mul]
    _ ≤ a * ⟪y,x⟫ + b * ⟪y,z⟫ :=
      add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)

theorem region_cut {u : Eucl r} {S : Finset (Fin r)} {y : Eucl r}
    (hu : cutAxes A S u) (hn : ‖u‖ ≤ 1) (hg : ⟪y,m⟫ - δ < ⟪y,u⟫) :
    ∃ z ∈ goodRegion m y δ, cutAxes A S z := by
  have hid : Tendsto (fun a : ℝ => a) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun a : ℝ => a * ⟪y,u⟫)
      (𝓝[<] (1 : ℝ)) (𝓝 (1 * ⟪y,u⟫)) :=
    hid.mul tendsto_const_nhds
  have hg' : ⟪y,m⟫ - δ < 1 * ⟪y,u⟫ := by
    rwa [one_mul]
  have hgain : ∀ᶠ a : ℝ in 𝓝[<] (1 : ℝ), ⟪y,m⟫ - δ < a * ⟪y,u⟫ :=
    ht.eventually (eventually_gt_nhds hg')
  have hpos : ∀ᶠ a : ℝ in 𝓝[<] (1 : ℝ), 0 < a :=
    hid.eventually (eventually_gt_nhds zero_lt_one)
  have hlt : ∀ᶠ a : ℝ in 𝓝[<] (1 : ℝ), a < 1 :=
    self_mem_nhdsWithin
  obtain ⟨a, ha, ha', hga⟩ := (hpos.and (hlt.and hgain)).exists
  refine ⟨a • u, ⟨?_, ?_⟩, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg ha.le]
    exact lt_of_le_of_lt (mul_le_of_le_one_right ha.le hn) ha'
  · rw [inner_smul_right]
    exact hga
  · intro j hj
    rw [map_smul, Pi.smul_apply, hu j hj, smul_zero]

end Projection
