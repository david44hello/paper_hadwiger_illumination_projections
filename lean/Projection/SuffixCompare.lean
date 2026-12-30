-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Cutoff

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private lemma suffix_integrable_of_one {μ : Measure ℝ} {g : ℝ → ℝ}
    (h : (∫ x, g x ∂μ) = 1) : Integrable g μ := by
  by_contra hn
  exact one_ne_zero (h.symm.trans (integral_undef hn))

theorem suffix_compare {W V : ℝ → ℝ} {a b r s : ℝ} (hab : a ≤ b)
    (hw : IntegrableOn W (Icc a 1)) (hv : IntegrableOn V (Icc b 1))
    (hm : ∀ x ∈ Icc b 1, V x ≤ W x)
    (hr : surplus W a r = 1) (hs : surplus V b s = 1) : s ≤ r := by
  by_contra! hrs
  let F : ℝ → ℝ := fun x => max (W x - r) 0
  let G : ℝ → ℝ := fun x => max (V x - s) 0
  change (∫ x in Icc a 1, F x) = 1 at hr
  change (∫ x in Icc b 1, G x) = 1 at hs
  have hsub : Icc b (1 : ℝ) ⊆ Icc a 1 := by
    intro x hx
    exact ⟨hab.trans hx.1, hx.2⟩
  have hμ : volume.restrict (Icc b 1) ≤ volume.restrict (Icc a 1) :=
    Measure.restrict_mono hsub le_rfl
  have hFa : Integrable F (volume.restrict (Icc a 1)) :=
    suffix_integrable_of_one hr
  have hFb : Integrable F (volume.restrict (Icc b 1)) :=
    hFa.mono_measure hμ
  have hG : Integrable G (volume.restrict (Icc b 1)) :=
    suffix_integrable_of_one hs
  have hFn : 0 ≤ᵐ[volume.restrict (Icc a 1)] F := by
    exact Eventually.of_forall fun x => le_max_right (W x - r) 0
  have hle : (∫ x in Icc b 1, F x) ≤ 1 := by
    calc
      (∫ x in Icc b 1, F x) ≤ ∫ x in Icc a 1, F x :=
        integral_mono_measure hμ hFn hFa
      _ = 1 := hr
  have hd : 0 ≤ᵐ[volume.restrict (Icc b 1)] (fun x => F x - G x) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    change 0 ≤ max (W x - r) 0 - max (V x - s) 0
    exact sub_nonneg.mpr (max_le_max (sub_le_sub (hm x hx) hrs.le) le_rfl)
  have hzero : (∫ x in Icc b 1, (F x - G x)) = 0 := by
    apply le_antisymm
    · rw [integral_sub hFb hG, hs]
      exact sub_nonpos.mpr hle
    · exact integral_nonneg_of_ae hd
  have heq := (integral_eq_zero_iff_of_nonneg_ae hd (hFb.sub hG)).mp hzero
  have hGzero : G =ᵐ[volume.restrict (Icc b 1)] (fun _ => (0 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, heq] with x hx he
    change max (W x - r) 0 - max (V x - s) 0 = 0 at he
    change max (V x - s) 0 = 0
    apply max_eq_right
    by_contra! hp
    rw [max_eq_left hp.le] at he
    linarith [hm x hx, le_max_left (W x - r) 0]
  have hcontra := integral_congr_ae hGzero
  rw [hs, integral_zero] at hcontra
  exact one_ne_zero hcontra

end Projection
