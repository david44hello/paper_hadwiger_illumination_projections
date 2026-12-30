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

theorem choose_move (H : IntervalHull P Q B)
    (v : LinearMap.ker P) (hv : ‖v‖ = 1) {z : Euc (n+1)}
    (hz : z ∈ Q) (hw : 0 < width P Q (P z)) :
    ∃ s : Bool, CanMove Q z (orient v s).val := by
  obtain ⟨e⟩ := ker_frame (r := 1) P H.onto
  obtain ⟨w, hwf, hwne⟩ := exists_other_of_width_pos P hz hw
  have hwP : P w = P z := hwf.2
  let a : LinearMap.ker P :=
    ⟨w - z, by rw [LinearMap.mem_ker, map_sub, hwP, sub_self]⟩
  have ha : a ≠ 0 := by
    intro h
    have heq : w - z = 0 :=
      congrArg (fun x : LinearMap.ker P => x.val) h
    exact hwne (sub_eq_zero.mp heq)
  have ht : 0 < ‖a‖ := norm_pos_iff.mpr ha
  let d : LinearMap.ker P := ‖a‖⁻¹ • a
  have hd : ‖d‖ = 1 := by
    dsimp only [d]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht),
      inv_mul_cancel₀ ht.ne']
  have hda : ‖a‖ • d = a := by
    dsimp only [d]
    rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  have hstep : ‖a‖ • d.val = w - z := by
    change (‖a‖ • d : LinearMap.ker P).val = a.val
    rw [hda]
  obtain ⟨s, hs⟩ : ∃ s : Bool, d = orient v s := by
    rcases ker_unit_eq_or_neg e hd hv with h | h
    · exact ⟨false, by simpa [orient] using h⟩
    · exact ⟨true, by simpa [orient] using h⟩
  refine ⟨s, ‖a‖, ht, ?_⟩
  rw [← hs, hstep, add_comm z (w - z), sub_add_cancel]
  exact hwf.1

theorem move_margin (H : IntervalHull P Q B) {z : Euc (n+1)}
    {d : LinearMap.ker P} (hd : ‖d‖ = 1) (hm : CanMove Q z d.val) :
    ∀ u ∈ restrictedNormals P Q z, inner ℝ u d ≤ -1 := by
  obtain ⟨e⟩ := ker_frame (r := 1) P H.onto
  obtain ⟨t, ht, hzt⟩ := hm
  intro u hu
  obtain ⟨hu, N, hN, c, hc, hrep⟩ := hu
  have hle := hN.2.2 _ hzt
  rw [map_add, map_smul, smul_eq_mul, hrep d] at hle
  have hself : inner ℝ d d = 1 := by
    rw [real_inner_self_eq_norm_sq, hd, one_pow]
  rcases ker_unit_eq_or_neg e hu hd with h | h
  · rw [h, hself, mul_one] at hle
    exact False.elim ((lt_add_of_pos_right (N z) (mul_pos ht hc)).not_ge hle)
  · exact le_of_eq (by rw [h, inner_neg_left, hself])

end Projection
