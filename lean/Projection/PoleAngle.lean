-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Polar

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private lemma angle_of_unit (x y : ℝ) (hxy : x ^ 2 + y ^ 2 = 1) :
    ∃ t : ℝ, t ∈ Ico 0 (2 * Real.pi) ∧ Real.cos t = x ∧ Real.sin t = y := by
  have hx : -1 ≤ x := by
    nlinarith [sq_nonneg (x + 1), sq_nonneg y]
  have hx' : x ≤ 1 := by
    nlinarith [sq_nonneg (x - 1), sq_nonneg y]
  have hc : Real.cos (Real.arccos x) = x := Real.cos_arccos hx hx'
  have hs : Real.sin (Real.arccos x) = |y| := by
    rw [Real.sin_arccos, show 1 - x ^ 2 = y ^ 2 by linarith,
      Real.sqrt_sq_eq_abs]
  have hlo : 0 ≤ Real.arccos x := by
    apply Real.arccos_nonneg
  have hhi : Real.arccos x ≤ Real.pi := by
    apply Real.arccos_le_pi
  rcases le_or_gt 0 y with hy | hy
  · exact ⟨Real.arccos x, ⟨hlo, by linarith [Real.pi_pos]⟩,
      hc, hs.trans (abs_of_nonneg hy)⟩
  · have hp : 0 < Real.arccos x := by
      apply lt_of_le_of_ne hlo
      intro hz
      rw [← hz, Real.sin_zero, abs_of_neg hy] at hs
      linarith
    refine ⟨2 * Real.pi - Real.arccos x,
      ⟨by linarith [Real.pi_pos], by linarith⟩, ?_, ?_⟩
    · rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi, hc]
      ring
    · rw [Real.sin_sub, Real.sin_two_pi, Real.cos_two_pi, hs, abs_of_neg hy]
      ring

private lemma equatorial_angle {v : Oct → Tri} (h : limiting v) (s : Oct)
    (hn : s ≠ north) (hs : s ≠ south) :
    ∃ t : ℝ, t ∈ Ico 0 (2 * Real.pi) ∧
      ∀ a, horizontal (v s) a = Real.cos (t - a) := by
  have hzero := h.2.2.2 s hn hs
  have hxy : (v s 1) ^ 2 + (v s 2) ^ 2 = 1 := by
    have hsq : ‖v s‖ ^ 2 = (1 : ℝ) := by
      rw [h.1 s, one_pow]
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sq_sqrt] at hsq
    · simpa [Real.norm_eq_abs, sq_abs, hzero] using hsq
    · positivity
  obtain ⟨t, ht, hc, hsin⟩ := angle_of_unit (v s 1) (v s 2) hxy
  refine ⟨t, ht, ?_⟩
  intro a
  rw [horizontal, Real.cos_sub, hc, hsin]

theorem equatorial_angles {v : Oct → Tri} (h : limiting v) :
    ∃ θ : Fin 6 → ℝ, (∀ i, θ i ∈ Ico 0 (2*Real.pi)) ∧
      ∀ s, s ≠ north → s ≠ south → ∃ i, ∀ a, horizontal (v s) a = Real.cos (θ i - a) := by
  have hne : south ≠ north := by
    intro he
    have he0 := congrFun he 0
    simp [south, north] at he0
  let S : Finset Oct := (Finset.univ.erase north).erase south
  have hmem (s : Oct) : s ∈ S ↔ s ≠ south ∧ s ≠ north := by
    simp [S]
  have hOct : Fintype.card Oct = 8 := by
    simp [Oct, Sign, Fintype.card_fun]
  have hcard : Fintype.card ↥S = 6 := by
    rw [Fintype.card_coe]
    dsimp only [S]
    have hSouth : south ∈ (Finset.univ.erase north : Finset Oct) :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hSouth,
      Finset.card_erase_of_mem (Finset.mem_univ north),
      Finset.card_univ, hOct]
  let e : ↥S ≃ Fin 6 := Fintype.equivFinOfCardEq hcard
  have hangle : ∀ s : ↥S, ∃ t : ℝ, t ∈ Ico 0 (2 * Real.pi) ∧
      ∀ a, horizontal (v s.val) a = Real.cos (t - a) := by
    intro s
    obtain ⟨hs, hn⟩ := (hmem s.val).mp s.property
    exact equatorial_angle h s.val hn hs
  choose θ hθ using hangle
  refine ⟨fun i => θ (e.symm i), fun i => (hθ (e.symm i)).1, ?_⟩
  intro s hn hs
  let t : ↥S := ⟨s, (hmem s).mpr ⟨hs, hn⟩⟩
  refine ⟨e t, ?_⟩
  intro a
  change horizontal (v s) a = Real.cos (θ (e.symm (e t)) - a)
  rw [e.symm_apply_apply]
  exact (hθ t).2 a

end Projection
