-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Frames

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic
variable {n r k : ℕ}
theorem perturb_chord {C : Set (Eucl r)} (hC : IsConvexBody C) {x y : Eucl r}
    (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) {ε : ℝ} (hε : 0 < ε) :
    ∃ v, ‖v‖ = 1 ∧ Illuminates C v x ∧ ‖v - ‖y-x‖⁻¹ • (y-x)‖ < ε := by
  have hyx : y - x ≠ 0 := sub_ne_zero.mpr hne.symm
  let f : Eucl r → Eucl r := fun z => ‖z - x‖⁻¹ • (z - x)
  have hc : ContinuousAt (fun z : Eucl r => z - x) y :=
    continuousAt_id.sub continuousAt_const
  have hf : ContinuousAt f y :=
    (hc.norm.inv₀ (norm_ne_zero_iff.mpr hyx)).smul hc
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hf ε hε
  have hy' : y ∈ closure (interior C) := by
    rw [hC.closure_interior_eq]
    exact hy
  obtain ⟨z, hz, hdist⟩ := Metric.mem_closure_iff.mp hy' (min δ ‖y - x‖)
    (lt_min hδ (norm_pos_iff.mpr hyx))
  have hzy : dist z y < δ := by
    simpa only [dist_comm] using (lt_min_iff.mp hdist).1
  have hzx : z - x ≠ 0 := by
    apply sub_ne_zero.mpr
    intro heq
    have hlt : dist y z < ‖y - x‖ := by
      simpa only [dist_comm] using (lt_min_iff.mp hdist).2
    rw [heq, dist_eq_norm] at hlt
    exact (lt_irrefl _) hlt
  have hpos : 0 < ‖z - x‖ := norm_pos_iff.mpr hzx
  have hill : Illuminates C (z - x) x := by
    refine ⟨hzx, 1, one_pos, ?_⟩
    rw [one_smul, add_comm, sub_add_cancel]
    exact hz
  refine ⟨f z, ?_, illuminates_smul_pos (inv_pos.mpr hpos) hill, ?_⟩
  · dsimp only [f]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
      inv_mul_cancel₀ hpos.ne']
  · change ‖f z - f y‖ < ε
    rw [← dist_eq_norm]
    apply hclose
    exact hzy

end Projection
