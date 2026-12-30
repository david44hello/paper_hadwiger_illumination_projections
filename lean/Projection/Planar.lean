-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.ExtraLights
public import HadwigerChromatic.Core.PlanarCross

@[expose] public section
noncomputable section

open Set Filter MeasureTheory HadwigerChromatic
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

/- Planar gap estimates adapted from the chromatic-number proof. -/
private lemma empty_arc_zero (a : ℝ) : openArcDeg a 0 = ∅ := by
  ext u
  simp [openArcDeg]


private lemma gap_candidates_nonempty (L : Finset (Euc 2)) :
    {g : ℝ | 0 ≤ g ∧ g ≤ 360 ∧
      ∃ a : ℝ, Disjoint (L : Set (Euc 2)) (openArcDeg a g)}.Nonempty := by
  exact ⟨0, le_rfl, by norm_num, 0, by simp [empty_arc_zero]⟩


private lemma gap_le_of_hits {L : Finset (Euc 2)} {g : ℝ}
    (h : ∀ a t : ℝ, g < t → t ≤ 360 →
      ∃ u ∈ L, u ∈ openArcDeg a t) :
    circularGapDeg L ≤ g := by
  apply csSup_le (gap_candidates_nonempty L)
  rintro t ⟨_, ht, a, ha⟩
  by_contra! hgt
  obtain ⟨u, hu, hu'⟩ := h a t hgt ht
  exact Set.disjoint_left.mp ha hu hu'


private lemma periodic_ray (x : ℝ) (k : ℤ) :
    unitVecDeg (x + (k : ℝ) * 360) = unitVecDeg x := by
  have hp : Function.Periodic unitVecDeg 360 := unitVecDeg_periodic
  simpa [zsmul_eq_mul] using hp.zsmul k x


private lemma cross_gap {θ ε : ℝ} {f : Fin 4 → ℝ}
    (hf : ∀ i : Fin 4, |f i - (θ + 90 * (i : ℝ))| < ε) :
    circularGapDeg (Finset.univ.image fun i => unitVecDeg (f i)) ≤ 90 + 2 * ε := by
  apply gap_le_of_hits
  intro a t ht _
  let k : ℤ := ⌊(a + ε - θ) / 360⌋
  have hk₀ : (k : ℝ) ≤ (a + ε - θ) / 360 := Int.floor_le _
  have hk₁ : (a + ε - θ) / 360 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  let b := a + ε - (k : ℝ) * 360
  have hb₀ : θ ≤ b := by dsimp [b]; linarith
  have hb₁ : b < θ + 360 := by dsimp [b]; linarith
  have aux : ∀ (i : Fin 4) (j : ℤ),
      a + ε ≤ θ + 90 * (i : ℝ) + (j : ℝ) * 360 →
      θ + 90 * (i : ℝ) + (j : ℝ) * 360 ≤ a + ε + 90 →
      ∃ u ∈ Finset.univ.image (fun i => unitVecDeg (f i)), u ∈ openArcDeg a t := by
    intro i j hlo hhi
    obtain ⟨h₀, h₁⟩ := abs_lt.mp (hf i)
    refine ⟨unitVecDeg (f i), Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
      f i + (j : ℝ) * 360, ⟨by linarith, by linarith⟩, (periodic_ray _ _).symm⟩
  by_cases h₁ : b ≤ θ + 90
  · apply aux 1 k <;> norm_num <;> dsimp [b] at * <;> linarith
  by_cases h₂ : b ≤ θ + 180
  · apply aux 2 k <;> norm_num <;> dsimp [b] at * <;> linarith
  by_cases h₃ : b ≤ θ + 270
  · apply aux 3 k <;> norm_num <;> dsimp [b] at * <;> linarith
  · apply aux 0 (k + 1) <;> norm_num <;> dsimp [b] at * <;> linarith


theorem planar_list {C : Set (Euc 2)} (hC : IsConvexBody C) {β : ℝ}
    (hb : 0 ≤ β) (hβ : β < Real.pi/4) :
    ∃ L : Finset (Euc 2), IsFourUnitIllum C L ∧ L.Nonempty ∧ Real.sin β < centeredInradius L := by
  have h₀ : Real.sin β < Real.cos (degToRad ((90 + 2 * 0) / 2)) := by
    rw [← Real.cos_pi_div_two_sub]
    apply Real.cos_lt_cos_of_nonneg_of_le_pi
    · unfold degToRad; positivity
    · linarith [Real.pi_pos]
    · unfold degToRad; linarith
  let g := fun e : ℝ => Real.cos (degToRad ((90+2*e)/2))
  have hcont : Continuous g := by unfold g degToRad; fun_prop
  have hsmall : ∀ᶠ e in 𝓝[>] (0:ℝ), Real.sin β < g e :=
    (hcont.continuousWithinAt.eventually (lt_mem_nhds h₀))
  obtain ⟨e, hsin, he₀, he₁⟩ :=
    (hsmall.and ((show ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e from self_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))))).exists
  obtain ⟨θ, hθ⟩ := planar_orthogonal_cross hC
  obtain ⟨f, δ, hδ, hf, hserve⟩ := hθ e he₀
  let L := Finset.univ.image (fun i => unitVecDeg (f i))
  have hn : L.Nonempty := ⟨unitVecDeg (f 0), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  refine ⟨L, ⟨Finset.card_image_le.trans (by simp), ?_, hserve f (by intro i; simpa using hδ)⟩,
    hn, hsin.trans_le (cos_half_gap_le_centeredInradius hn (by linarith) (by linarith)
      (cross_gap hf))⟩
  intro u hu
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
  exact unitVecDeg_norm _

end Projection
