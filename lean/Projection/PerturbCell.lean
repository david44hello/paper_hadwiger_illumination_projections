-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Orthant

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private theorem exists_strict_direction {r : ℕ} (A : Forms r) (s : Sign r) :
    ∃ w : Eucl r, ∀ i, if s i then 0 < A w i else A w i < 0 := by
  refine ⟨A.symm (fun i => if s i then (1 : ℝ) else -1), ?_⟩
  intro i
  rw [LinearEquiv.apply_symm_apply]
  split_ifs <;> norm_num

private theorem normalize_in_cell {r : ℕ} (A : Forms r) {s : Sign r}
    {x : Eucl r} (hx : x ≠ 0)
    (hs : ∀ i, if s i then 0 < A x i else A x i < 0) :
    InCell A s (‖x‖⁻¹ • x) := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hp : 0 < ‖x‖⁻¹ := inv_pos.mpr hn
  refine ⟨?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp, inv_mul_cancel₀ hn.ne']
  · intro i
    have hi := hs i
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    split_ifs at hi ⊢
    · exact mul_pos hp hi
    · exact mul_neg_of_pos_of_neg hp hi

theorem perturb_cell {r : ℕ} (A : Forms r) {s : Sign r} {u : Eucl r}
    (hu : InClosedCell A s u) {ε : ℝ} (hε : 0 < ε) :
    ∃ v, InCell A s v ∧ ‖v-u‖ < ε := by
  obtain ⟨w, hw⟩ := exists_strict_direction A s
  let x : ℝ → Eucl r := fun t => u + t • w
  have hx : Tendsto x (𝓝[>] (0 : ℝ)) (𝓝 u) := by
    have hc : Continuous x := by
      unfold x
      fun_prop
    have hx0 : x 0 = u := by simp [x]
    rw [← hx0]
    exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hnu : 0 < ‖u‖ := by
    rw [hu.1]
    exact zero_lt_one
  have hn : Tendsto (fun t => ‖x t‖) (𝓝[>] (0 : ℝ)) (𝓝 ‖u‖) :=
    hx.norm
  have hv : Tendsto (fun t => ‖x t‖⁻¹ • x t) (𝓝[>] (0 : ℝ)) (𝓝 u) := by
    simpa only [hu.1, inv_one, one_smul] using (hn.inv₀ hnu.ne').smul hx
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖(‖x t‖⁻¹ • x t) - u‖ < ε := by
    simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp hv ε hε)
  have hnorm : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < ‖x t‖ :=
    hn.eventually (show ∀ᶠ y in 𝓝 ‖u‖, 0 < y from Ioi_mem_nhds hnu)
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t :=
    self_mem_nhdsWithin
  obtain ⟨t, ht, ht₀, hclose⟩ := (hpos.and (hnorm.and hnear)).exists
  refine ⟨‖x t‖⁻¹ • x t, normalize_in_cell A (norm_pos_iff.mp ht₀) ?_, hclose⟩
  intro i
  have hui := hu.2 i
  have hwi := hw i
  dsimp only [x]
  rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs at hui hwi ⊢
  · exact add_pos_of_nonneg_of_pos hui (mul_pos ht hwi)
  · exact add_neg_of_nonpos_of_neg hui (mul_neg_of_pos_of_neg ht hwi)

theorem open_cell_nonempty {r : ℕ} (hr : 0 < r) (A : Forms r) (s : Sign r) :
    ∃ v, InCell A s v := by
  obtain ⟨w, hw⟩ := exists_strict_direction A s
  have hw₀ : w ≠ 0 := by
    intro h
    have hi := hw ⟨0, hr⟩
    simp [h] at hi
  exact ⟨‖w‖⁻¹ • w, normalize_in_cell A hw₀ hw⟩

end Projection
