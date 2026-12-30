-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.MixedBound
public import HadwigerChromatic.ThreeDim.EightColors

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic HadwigerChromatic.ThreeDim

variable {n : ℕ} {P : Euc (n+3) →ₗ[ℝ] Euc n}
  {K : Set (Euc (n+3))} {β : ℝ}

private theorem cap_interval {z : Euc (n+3)} (hu : β ≤ Real.pi)
    (hc : HasCapRadiusBound P K z β) : capRadius P K z ∈ Icc (0:ℝ) β := by
  unfold capRadius
  split
  · let T := {b : ℝ | 0 ≤ b ∧ b ≤ Real.pi ∧ HasCapRadiusBound P K z b}
    have ht : β ∈ T := ⟨hc.1,hu,hc⟩
    have hl : ∀ x ∈ T, 0 ≤ x := fun _ hx => hx.1
    exact ⟨le_csInf ⟨_,ht⟩ hl,csInf_le ⟨0,hl⟩ ht⟩
  · exact ⟨le_rfl,hc.1⟩

theorem cap_three (hn : 1 ≤ n) (hP : Function.Surjective P) (hK : IsConvexBody K)
    (hB : IsConvexBody (P '' K)) (hp : IsPolytope (P '' K))
    (hv : (vertSet (P '' K)).ncard ≤ 2^n)
    (hf : ∀ p ∈ vertSet (P '' K), HasFullFiber P K p → HasFiberOrthantTransversal P K p)
    (hb : β < Real.arcsin (Real.sqrt (3/7)))
    (hc : ∀ z ∈ K.extremePoints ℝ, P z ∉ vertSet (P '' K) → HasCapRadiusBound P K z β)
    (h : IsAffineBinaryPolytope (P '' K) ∨
      ((polytopeGraph (P '' K)).induce {p | fiberDim P K p.1 = 0}).Colorable 7) :
    Sharp K := by
  rcases h with hbin | hcol
  · exact binary_three hn P hP hK hbin hf hb.le hc
  have hβ : β < Real.arcsin R_const := hb
  obtain ⟨β',hβ',hc'⟩ := thm_eight_colors_proof.2.2
  have hle : β ≤ Real.pi := by linarith [hβ.trans_le (Real.arcsin_le_pi_div_two _),Real.pi_pos]
  have hlim (z : ℕ → Euc (n+3)) (hz : ∀ i, z i ∈ K.extremePoints ℝ ∧
      P (z i) ∉ vertSet (P '' K)) :
      limsup (fun i => capRadius P K (z i)) atTop ≤ β := by
    have hi (i) := cap_interval hle (hc (z i) (hz i).1 (hz i).2)
    rw [Filter.limsup_eq]
    apply csInf_le
    · refine ⟨0,fun x hx => ?_⟩
      obtain ⟨i,hi'⟩ := Filter.Eventually.exists hx
      exact (hi i).1.trans hi'
    · exact Eventually.of_forall fun i => (hi i).2
  have he := hc' hn P hP K hK hB hp hv hf
    (fun z _ hz _ => ⟨fun _ => (hlim z hz).trans_lt hβ,
      fun _ _ => (hlim z hz).trans (hβ.trans hβ').le⟩)
  exact ⟨(he.2 hcol).1,(he.2 hcol).2.1⟩

/-- The three-dimensional case of Theorem 1.6(d)(ii). All fibers of
smaller affine dimension are admitted without a bound on the relative count. -/
theorem mixed_three (hn : 1 ≤ n) (hP : Function.Surjective P)
    (ι : Euc 3 ≃ₗᵢ[ℝ] LinearMap.ker P) (hK : IsConvexBody K)
    (hB : IsConvexBody (P '' K)) (hp : IsPolytope (P '' K))
    (hv : (vertSet (P '' K)).ncard ≤ 2^n)
    (hb : 0 ≤ β) (hβ : β < Real.arcsin (Real.sqrt 3)⁻¹)
    (hc : ∀ z ∈ K.extremePoints ℝ, P z ∉ vertSet (P '' K) → HasCapRadiusBound P K z β)
    (hf : ∀ p ∈ vertSet (P '' K), HasFullFiber P K p → MixedFiber P ι K p 6) :
    Sharp K := by
  have hu := hβ.trans_le (Real.arcsin_le_pi_div_two _)
  have hle : (Real.sqrt 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
    exact Real.one_le_sqrt.mpr (by norm_num))
  have hsin : Real.sin β < (Real.sqrt 3)⁻¹ := by
    have h := Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos],hu.le⟩
      ⟨Real.neg_pi_div_two_le_arcsin _,Real.arcsin_le_pi_div_two _⟩ hβ
    have hn : -1 ≤ (Real.sqrt 3)⁻¹ := (by norm_num : (-1:ℝ) ≤ 0).trans (by positivity)
    rwa [Real.sin_arcsin hn hle] at h
  have hs : Real.sin β < R_const := by
    refine hsin.trans ?_
    change (Real.sqrt 3)⁻¹ < Real.sqrt (3/7)
    have hh : ((Real.sqrt 3)⁻¹)^2 < (Real.sqrt (3/7))^2 := by
      rw [inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
        Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3/7)]
      norm_num
    exact lt_of_not_ge fun h => hh.not_ge (pow_le_pow_left₀ (by positivity) h 2)
  have ha := axis_frame (r := 3) (by decide)
  have haux (p) (h : p ∈ vertSet (P '' K)) :
      HasLocalList P ι K p β (2^3) ∧
      (2^3 ≤ minLights K (fiber P K p) → IsBoxFiber P ι K p) := by
    by_cases hf' : HasFullFiber P K p
    · rcases hf p h hf' with ho | hl | hshort
      · refine ⟨?_,forced_box (by decide) P ι hK ho⟩
        simpa using orthant_list (by decide) P ι ho (m := 0)
          (hsin.trans_le (basic_inradius (by decide : 0 < 3) false))
      · obtain ⟨h₁,h₂⟩ := ambient_frame (by decide) P ι hK h.1 ha hsin hl (by decide)
        exact ⟨h₁,fun h' => (h₂.not_ge h').elim⟩
      · obtain ⟨h₁,h₂⟩ := short_poly_list (by decide) (by decide : 2 < 6)
          P ι hK ha hsin hshort
        exact ⟨h₁,fun h' => (h₂.not_ge h').elim⟩
    by_cases hd : fiberDim P K p = 0
    · have hrel : relCount (fiber P K p) = 1 := by
        unfold fiberDim at hd
        simp [relCount,hd]
      obtain ⟨h₁,h₂⟩ := ambient_frame (by decide) P ι hK h.1 ha hsin
        (by rw [hrel]; norm_num) (by decide)
      exact ⟨h₁,fun h' => (h₂.not_ge h').elim⟩
    obtain ⟨o,ho,ho'⟩ := h.1
    obtain ⟨hl,W,hw,hw'⟩ := lower_dimensional_lists P hP ι hK
      (p := p) (o := o) ⟨ho,ho'⟩ (Nat.pos_of_ne_zero hd) hf'
    obtain ⟨D,⟨hcard,hunit,hrel⟩,hrad⟩ :=
      hl ((R_const - Real.sin β) / 2) (by linarith)
    have hne : D.Nonempty := Finset.card_pos.mp (by rw [hcard]; decide)
    have hmin := (minLights_le_of_illuminatesSet hw').trans hw
    refine ⟨⟨D,∅,hunit,fun z hz => Or.inr (hrel z hz),by simp [hcard],hne,by linarith⟩,
      fun h' => ?_⟩
    omega
  exact budget_rigidity hn (by decide) P hP ι hK hB hp hv hb hu hc
    (fun p h => (haux p h).1) (fun p h => (haux p h).2)

end Projection
