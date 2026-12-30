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

private lemma eq_of_vertex_move
    {x y d : Euc (n+1)} (hx : x ∈ Q.extremePoints ℝ) (hy : y ∈ Q)
    (hm : CanMove Q x d) {s : ℝ} (hs : 0 < s)
    (hsub : x - y = s • d) : x = y := by
  obtain ⟨t, ht, hz⟩ := hm
  have hst : 0 < s + t := add_pos hs ht
  have hsum : t / (s + t) + s / (s + t) = 1 := by
    rw [← add_div, add_comm t s, div_self hst.ne']
  have hseg : x ∈ openSegment ℝ y (x + t • d) := by
    refine ⟨t / (s + t), s / (s + t), div_pos ht hst,
      div_pos hs hst, hsum, ?_⟩
    have hy' : y = x - s • d := by
      rw [← hsub, sub_sub_cancel]
    have hcoeff : t / (s + t) * s = s / (s + t) * t := by
      ring
    calc
      (t / (s + t)) • y + (s / (s + t)) • (x + t • d) =
          (t / (s + t)) • x + (s / (s + t)) • x := by
            rw [hy', smul_sub, smul_add, smul_smul, smul_smul, hcoeff]
            abel
      _ = x := by rw [← add_smul, hsum, one_smul]
  first
  | exact (hx.2 hy hz hseg).symm
  | exact hx.2 hy hz hseg
  | exact (hx.2 y hy _ hz hseg).symm
  | exact hx.2 y hy _ hz hseg

theorem same_move (H : IntervalHull P Q B)
    {x y : vertSet Q} (hxy : H.base x = H.base y)
    {d : LinearMap.ker P} (hd : ‖d‖ = 1)
    (hx : CanMove Q x.val d.val) (hy : CanMove Q y.val d.val) :
    x = y := by
  apply Subtype.ext
  by_contra hne
  have hp : P x.val = P y.val := congrArg Subtype.val hxy
  let v : LinearMap.ker P := ⟨x.val - y.val, by
    rw [LinearMap.mem_ker, map_sub, hp, sub_self]⟩
  have hv : 0 < ‖v‖ := by
    change 0 < ‖x.val - y.val‖
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hu : ‖(‖v‖)⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv),
      inv_mul_cancel₀ hv.ne']
  have hscale : ‖v‖ • ((‖v‖)⁻¹ • v) = v := by
    rw [smul_smul, mul_inv_cancel₀ hv.ne', one_smul]
  obtain ⟨e⟩ := ker_frame (r := 1) P H.onto
  rcases ker_unit_eq_or_neg e hu hd with h | h
  · rw [h] at hscale
    have hsub : x.val - y.val = ‖v‖ • d.val :=
      congrArg Subtype.val hscale.symm
    exact hne (eq_of_vertex_move x.property y.property.1 hx hv hsub)
  · rw [h, smul_neg] at hscale
    have hsub : x.val - y.val = -(‖v‖ • d.val) :=
      congrArg Subtype.val hscale.symm
    have hrev : y.val - x.val = ‖v‖ • d.val := by
      rw [← neg_sub, hsub, neg_neg]
    exact hne (eq_of_vertex_move y.property x.property.1 hy hv hrev).symm

end Projection
