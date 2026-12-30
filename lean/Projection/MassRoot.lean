-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Backward
public import Projection.StrictProfile

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

theorem threshold_spec {W : ℝ → ℝ} {q : ℝ}
    (hw : IntegrableOn (truncate W q) (Icc 0 1))
    (hn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ truncate W q x)
    (hm : 1 < ∫ x in Icc (0:ℝ) 1, truncate W q x) :
    0 < threshold W q ∧ surplus (truncate W q) 0 (threshold W q) = 1 ∧
    ∀ t, 0 < t → surplus (truncate W q) 0 t = 1 → t = threshold W q := by
  obtain ⟨s, hs, hu⟩ := positive_part_root hw hn hm
  have hset : {u : ℝ | 0 < u ∧ surplus (truncate W q) 0 u = 1} = {s} := by
    ext u
    change (0 < u ∧ surplus (truncate W q) 0 u = 1) ↔ u = s
    constructor
    · intro h
      exact hu u h
    · rintro rfl
      exact hs
  have hth : threshold W q = s := by
    unfold threshold
    rw [hset, csInf_singleton]
  rw [hth]
  exact ⟨hs.1, hs.2, fun t ht he => hu t ⟨ht, he⟩⟩

private lemma unit_integral_eq_const {g : ℝ → ℝ} {a : ℝ}
    (hg : ∀ x ∈ Icc (0 : ℝ) 1, g x = a) :
    (∫ x in Icc (0 : ℝ) 1, g x) = a := by
  calc
    _ = ∫ _x in Icc (0 : ℝ) 1, a := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro x hx
      exact hg x hx
    _ = a := by
      simp [setIntegral_const, Measure.real, Real.volume_Icc]

theorem final_threshold {W : ℝ → ℝ} {T B : ℝ} (ht : T ∈ Ioo 0 1)
    (hB : B ∈ Ioo 0 1) (he : ∀ x ∈ Icc T 1, W x = 1/B) :
    threshold W T = 1/B - 1 ∧ clipRate W T = -log (1-B)/2 := by
  have htr : ∀ x ∈ Icc (0 : ℝ) 1, truncate W T x = 1 / B := by
    intro x hx
    exact he (max x T) ⟨le_max_right _ _, max_le hx.2 ht.2.le⟩
  have hdiv : 1 < 1 / B := by
    apply (lt_div_iff₀ hB.1).2
    simpa using hB.2
  have hw : IntegrableOn (truncate W T) (Icc 0 1) := by
    have hc : ContinuousOn (fun _ : ℝ => 1 / B) (Icc 0 1) :=
      continuousOn_const
    have hcont : ContinuousOn (truncate W T) (Icc 0 1) := by
      apply hc.congr
      intro x hx
      exact htr x hx
    exact hcont.integrableOn_Icc
  have hn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ truncate W T x := by
    intro x hx
    rw [htr x hx]
    exact zero_le_one.trans hdiv.le
  have hm : 1 < ∫ x in Icc (0 : ℝ) 1, truncate W T x := by
    rw [unit_integral_eq_const htr]
    exact hdiv
  have hsur : surplus (truncate W T) 0 (1 / B - 1) = 1 := by
    unfold surplus
    apply unit_integral_eq_const
    intro x hx
    rw [htr x hx, sub_sub_cancel, max_eq_left zero_le_one]
  have hth : threshold W T = 1 / B - 1 :=
    ((threshold_spec hw hn hm).2.2 _ (sub_pos.mpr hdiv) hsur).symm
  refine ⟨hth, ?_⟩
  have hpos : 0 < 1 - B := sub_pos.mpr hB.2
  have hlog : log (1 - B) ≤ 0 :=
    (Real.log_neg hpos (sub_lt_self _ hB.1)).le
  have hratio : 1 / B / (1 / B - 1) = (1 - B)⁻¹ := by
    apply (div_eq_iff (sub_pos.mpr hdiv).ne').2
    have hb : B ≠ 0 := hB.1.ne'
    have hd : 1 - B ≠ 0 := hpos.ne'
    field_simp <;> ring
  have htail : tailLog (truncate W T) 0 (1 / B - 1) = -log (1 - B) := by
    unfold tailLog
    apply unit_integral_eq_const
    intro x hx
    rw [htr x hx, hratio, Real.log_inv, max_eq_left (neg_nonneg.mpr hlog)]
  rw [clipRate, hth, htail]

end Projection
