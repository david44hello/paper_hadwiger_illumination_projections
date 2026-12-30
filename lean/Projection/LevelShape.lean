-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.SuffixTests

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

theorem level_shape {a l T : ℝ} {z : ℝ → ℝ}
    (ha : a ≤ l) (hl : l ≤ T) (ht : T ≤ 1)
    (hz : TailTest a l T z) (u : ℝ) :
    {x | u < z x} ∩ Icc a 1 = ∅ ∨ {x | u < z x} ∩ Icc a 1 = Icc a 1 ∨
      ∃ r ∈ Icc l T, {x | u < z x} ∩ Icc a 1 = Ico a r := by
  obtain ⟨hc, _, hanti, hinit, hfinal⟩ := hz
  have haT : a ≤ T := ha.trans hl
  have ha1 : a ≤ 1 := haT.trans ht
  by_cases hu : z a ≤ u
  · left
    ext x
    constructor
    · intro hx
      have hxa : z x ≤ z a := hanti ⟨le_rfl, ha1⟩ hx.2 hx.2.1
      exact False.elim ((not_lt_of_ge (hxa.trans hu)) hx.1)
    · intro hx
      exact False.elim hx
  right
  have hua : u < z a := lt_of_not_ge hu
  by_cases huT : u < z T
  · left
    ext x
    constructor
    · intro hx
      exact hx.2
    · intro hx
      refine ⟨?_, hx⟩
      change u < z x
      rcases le_total x T with hxT | hTx
      · exact huT.trans_le (hanti hx ⟨haT, ht⟩ hxT)
      · rw [hfinal x ⟨hTx, hx.2⟩]
        exact huT
  right
  have hTu : z T ≤ u := le_of_not_gt huT
  have hc' : ContinuousOn z (Icc l T) := by
    apply hc.mono
    intro x hx
    exact ⟨ha.trans hx.1, hx.2.trans ht⟩
  have hcont : Continuous (fun x : Icc l T => z (x : ℝ)) :=
    continuousOn_iff_continuous_restrict.mp hc'
  let S : Set (Icc l T) := {x | z (x : ℝ) ≤ u}
  have hclosed : IsClosed S := by
    unfold S
    exact isClosed_le hcont continuous_const
  have hcompact : IsCompact S := hclosed.isCompact
  have hne : S.Nonempty := ⟨⟨T, hl, le_rfl⟩, hTu⟩
  obtain ⟨r, hr, hmin⟩ := hcompact.exists_isMinOn hne
    (show ContinuousOn (fun x : Icc l T => (x : ℝ)) S from
      continuous_subtype_val.continuousOn)
  have hru : z (r : ℝ) ≤ u := hr
  have hmin' : ∀ y ∈ S, (r : ℝ) ≤ (y : ℝ) :=
    Filter.eventually_principal.mp hmin
  have hra : a ≤ (r : ℝ) := ha.trans r.property.1
  have hr1 : (r : ℝ) ≤ 1 := r.property.2.trans ht
  refine ⟨(r : ℝ), r.property, ?_⟩
  ext x
  constructor
  · intro hx
    refine ⟨hx.2.1, ?_⟩
    by_contra h
    have hrx : (r : ℝ) ≤ x := le_of_not_gt h
    have hxz : z x ≤ z (r : ℝ) :=
      hanti ⟨hra, hr1⟩ hx.2 hrx
    exact (not_lt_of_ge (hxz.trans hru)) hx.1
  · intro hx
    refine ⟨?_, hx.1, hx.2.le.trans hr1⟩
    change u < z x
    rcases le_total x l with hxl | hlx
    · rw [hinit x ⟨hx.1, hxl⟩]
      exact hua
    · by_contra h
      have hxu : z x ≤ u := le_of_not_gt h
      have hxT : x ≤ T := hx.2.le.trans r.property.2
      have hrx : (r : ℝ) ≤ x :=
        hmin' ⟨x, hlx, hxT⟩ hxu
      exact (not_lt_of_ge hrx) hx.2

end Projection
