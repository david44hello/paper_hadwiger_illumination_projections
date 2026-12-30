-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.ClippedRate
public import Projection.Jensen
public import Projection.Peak
public import Projection.IntegralTestBound

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

namespace BackwardSolution

variable {c T : ℝ} {R s W : ℝ → ℝ}

theorem restricted_bound (hs : BackwardSolution c T R s W) (hc : 0 ≤ c)
    (he : ∀ t ∈ Ioc 0 T, tailLog W t (s t) = 2*(binEntropy t+c))
    {q t : ℝ} (hq : q ∈ Icc 0 T) (ht : t ∈ Ioc (0:ℝ) (1/2))
    {z : ℝ → ℝ} (hz : ContinuousOn z (Icc 0 1)) (hr : MapsTo z (Icc 0 1) (Ico 0 1))
    (hcost : (∫ x in Icc t 1, f (z x)) ≤ 2*(binEntropy t+c)) :
    (∫ x in Icc t 1, truncate W q x * z x) ≤ 1 := by
  have ht1 : t < 1 := by linarith [ht.2]
  have hT1 : T < 1 := by linarith [hs.time.2]
  have hsub : Icc t 1 ⊆ Icc (0:ℝ) 1 := fun _ hx => ⟨ht.1.le.trans hx.1,hx.2⟩
  rcases le_total t T with h | h
  · obtain ⟨hw,hp⟩ := hs.profile_on ht.1
    have hc' : ContinuousOn (truncate W q) (Icc t 1) :=
      hs.weight.comp (continuousOn_id.sup continuousOn_const) (fun x hx =>
        ⟨(ht.1.trans_le hx.1).trans_le (le_max_left _ _),max_le hx.2 (hq.2.trans hT1.le)⟩)
    have heq := hs.equation t ⟨ht.1,h⟩
    rw [← he t ⟨ht.1,h⟩] at hcost
    refine le_trans ?_ (test_bound ht.1.le (hs.pos t ⟨ht.1,h⟩)
      (fun x hx => hp x ⟨hx.1.le,hx.2⟩) (hw.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      hz hr hcost heq)
    refine setIntegral_mono_on (hc'.mul (hz.mono hsub)).integrableOn_Icc
      (hw.mul (hz.mono hsub)).integrableOn_Icc measurableSet_Icc ?_
    intro x hx
    refine mul_le_mul_of_nonneg_right ?_ (hr (hsub hx)).1
    rcases le_total q x with hq' | hq'
    · simp [truncate,max_eq_left hq']
    · have hx' := ht.1.trans_le hx.1
      rw [truncate,max_eq_right hq']
      exact hs.decreasing.2.antitoneOn ⟨hx',hq'.trans hq.2⟩ ⟨hx'.trans_le hq',hq.2⟩ hq'
  · have hcut : (∫ x in Icc t 1, truncate W q x * z x) =
        (1 / peak c) * ∫ x in Icc t 1, z x := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Icc
      intro x hx
      simp only [truncate,max_eq_left (hq.2.trans (h.trans hx.1)),hs.terminal x ⟨h.trans hx.1,hx.2⟩]
    rw [hcut,one_div,inv_mul_le_iff₀ (peak_between hc).1,mul_one]
    have hb : (∫ x in Icc t 1, z x) ≤ curve c t := tail_upper ⟨ht.1.le,ht1⟩ hz hr hcost
    obtain ⟨u,_,hmax,hstrict,_⟩ := curve_maximum hc
    rw [hmax]
    rcases eq_or_ne t u with rfl | hne
    · exact hb
    · exact hb.trans (hstrict t ⟨ht.1.le,ht.2⟩ hne).le

end BackwardSolution

end Projection
