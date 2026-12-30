-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Cutoff
public import Projection.StrictProfile

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private lemma suffix_indicator_integral {t : ℝ} (ht : 0 ≤ t) (g : ℝ → ℝ) :
    (∫ x in Icc (0 : ℝ) 1, (Icc t 1).indicator g x) =
      ∫ x in Icc t 1, g x := by
  have hi : Icc t (1 : ℝ) ∩ Icc 0 1 = Icc t 1 := by
    ext x
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, ht.trans hx.1, hx.2⟩⟩
  rw [integral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc, hi]

private lemma suffix_indicator_surplus {W : ℝ → ℝ} {t u : ℝ}
    (ht : 0 ≤ t) (hu : 0 < u) :
    (∫ x in Icc (0 : ℝ) 1, max ((Icc t 1).indicator W x - u) 0) =
      surplus W t u := by
  have hfun :
      (fun x => max ((Icc t 1).indicator W x - u) 0) =
        (Icc t 1).indicator (fun x => max (W x - u) 0) := by
    funext x
    by_cases hx : x ∈ Icc t 1
    · simp only [Set.indicator_of_mem hx]
    · simp only [Set.indicator, if_neg hx, zero_sub,
        max_eq_right (neg_nonpos.mpr hu.le)]
  rw [hfun]
  exact suffix_indicator_integral ht (fun x => max (W x - u) 0)

theorem suffix_spec {W : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hw : IntegrableOn W (Icc t 1)) (hn : ∀ x ∈ Icc t 1, 0 ≤ W x)
    (hm : 1 < ∫ x in Icc t 1, W x) :
    0 < suffixRoot W t ∧ surplus W t (suffixRoot W t) = 1 ∧
    ∀ u, 0 < u → surplus W t u = 1 → u = suffixRoot W t := by
  let w := (Icc t 1).indicator W
  have hw' : Integrable w volume := by
    exact (integrable_indicator_iff measurableSet_Icc).mpr hw
  have hn' : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ w x := by
    intro x _
    by_cases hx : x ∈ Icc t 1
    · simpa only [w, Set.indicator_of_mem hx] using hn x hx
    · simp only [w, Set.indicator, if_neg hx, le_refl]
  have hm' : 1 < ∫ x in Icc (0 : ℝ) 1, w x := by
    change 1 < ∫ x in Icc (0 : ℝ) 1, (Icc t 1).indicator W x
    rw [suffix_indicator_integral ht W]
    exact hm
  obtain ⟨s, ⟨hs, hval⟩, huniq⟩ :=
    positive_part_root (w := w) hw'.integrableOn hn' hm'
  have hsval : surplus W t s = 1 := by
    exact (suffix_indicator_surplus (W := W) ht hs).symm.trans hval
  have hunique : ∀ u, 0 < u → surplus W t u = 1 → u = s := by
    intro u hu he
    exact huniq u ⟨hu, (suffix_indicator_surplus (W := W) ht hu).trans he⟩
  have hset : {u : ℝ | 0 < u ∧ surplus W t u = 1} = {s} := by
    ext u
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      exact hunique u h.1 h.2
    · rintro rfl
      exact ⟨hs, hsval⟩
  have hroot : suffixRoot W t = s := by
    unfold suffixRoot
    rw [hset, csInf_singleton]
  rw [hroot]
  exact ⟨hs, hsval, hunique⟩

end Projection
