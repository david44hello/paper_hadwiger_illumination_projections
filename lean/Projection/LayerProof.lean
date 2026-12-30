-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.LevelIntegral
public import Projection.LevelShape
public import Projection.ExcessMax
public import Projection.MeasureWeight
public import Projection.TestTail
public import Projection.TestWhole

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private theorem excess_interval {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {p a r : ℝ} (ha : a ≤ r) (hr : r ≤ 1)
    (he : excess μ ν p r ≤ excess μ ν p a) :
    p * ν.real (Ico a r) ≤ μ.real (Ico a r) := by
  have h (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
      ρ.real (Ico a r) + ρ.real (Icc r 1) = ρ.real (Icc a 1) := by
    have hu : Ico a r ∪ Icc r 1 = Icc a 1 := by
      ext x
      simp only [mem_union,mem_Ico,mem_Icc]
      constructor
      · rintro (h|h)
        · exact ⟨h.1,h.2.le.trans hr⟩
        · exact ⟨ha.trans h.1,h.2⟩
      · intro hx
        rcases lt_or_ge x r with h | h
        · exact Or.inl ⟨hx.1,h⟩
        · exact Or.inr ⟨h,hx.2⟩
    have hd : Disjoint (Ico a r) (Icc r 1) := Set.disjoint_left.mpr
      (fun _ hx hy => hx.2.not_ge hy.1)
    rw [← measureReal_union hd measurableSet_Icc,hu]
  unfold excess at he
  rw [← h μ, ← h ν] at he
  linarith

/-- A maximizing suffix gives every decreasing test on that suffix a
nonnegative excess, by comparison of its strict superlevel sets. -/
theorem dominating_suffix {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {p q T a l : ℝ} (hp : 0 ≤ p)
    (ha : a ≤ l) (hl : l ≤ T) (hq : q ≤ l) (ht : T ≤ 1)
    (hm : IsMaxOn (excess μ ν p) (CutSet q T) a)
    (h₀ : 0 ≤ excess μ ν p a)
    {z : ℝ → ℝ} (hz : TailTest a l T z) :
    p * (∫ x in Icc a 1, z x ∂ν) ≤ ∫ x in Icc a 1, z x ∂μ := by
  refine level_dominance hz.1 hp hz.2.1 ?_
  intro u
  rcases level_shape ha hl ht hz u with h | h | ⟨r,hr,h⟩
  · simp [h]
  · rw [h]
    exact sub_nonneg.mp h₀
  · rw [h]
    exact excess_interval (ha.trans hr.1) (hr.2.trans ht)
      (hm (show r ∈ CutSet q T from Or.inr ⟨hq.trans hr.1,hr.2⟩))

private theorem opt_tail {w : ℝ → ℝ} {a l T s : ℝ}
    (ha : a ≤ l) (hl : l ≤ T) (hT : T ≤ 1) (hs : 0 < s)
    (hw : ContinuousOn w (Icc a 1)) (hp : ∀ x ∈ Icc a 1, 0 < w x)
    (hm : AntitoneOn w (Icc a 1)) (hi : ∀ x ∈ Icc a l, w x = w a)
    (hf : ∀ x ∈ Icc T 1, w x = w T) :
    TailTest a l T (optTest w s) := by
  refine ⟨clipped_test_continuous hw hp,fun x hx => (optimal_test (hp x hx) hs).1,
    ?_,fun x hx => by simp only [optTest,hi x hx],fun x hx => by simp only [optTest,hf x hx]⟩
  intro x hx y hy hxy
  exact max_le_max (sub_le_sub_left (div_le_div_of_nonneg_left hs.le (hp y hy)
    (hm hx hy hxy)) _) le_rfl

/-- Apply the layer comparison to the optimal test on the maximizing suffix. -/
theorem layer_lower {w : ℝ → ℝ} {q T c b : ℝ}
    (hT : T ∈ Ioo 0 (1/2)) (hq : q ∈ Ioc 0 T) (hc : 0 ≤ c) (hb : 0 < b)
    (hw : ContinuousOn w (Icc 0 1)) (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < w x)
    (hm : AntitoneOn w (Icc 0 1)) (hi : ∀ x ∈ Icc (0:ℝ) q, w x = w 0)
    (hf : ∀ x ∈ Icc T 1, w x = w T)
    (hu : ∃ s, 0 < s ∧ surplus w 0 s = 1 ∧ tailLog w 0 s = 2*b)
    (he : ∀ t ∈ Icc q T, ∃ s, 0 < s ∧ surplus w t s = 1 ∧
      tailLog w t s = 2*(binEntropy t+c))
    {μ : Measure ℝ} (hμ : Prob μ) :
    1 ≤ testValue c b μ * (∫ x in Icc (0:ℝ) 1, w x) := by
  letI : IsProbabilityMeasure μ := hμ.1
  let ν := weightMeasure w
  obtain ⟨hfin,hna⟩ := weight_finite hw
  letI : IsFiniteMeasure ν := hfin
  letI : NullSingletonClass ν := hna
  have ht : T < 1 := by linarith [hT.2]
  have hmass : ν.real (Icc 0 1) = ∫ x in Icc (0:ℝ) 1, w x := by
    simpa [ν, setIntegral_const] using
      (weight_pair (z := fun _ => (1:ℝ)) le_rfl hw hp)
  have hpos : 0 < testValue c b μ := by
    have hbase : 0 < base b := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    exact hbase.trans_le (base_le_testValue hb hμ)
  rw [← hmass]
  by_contra! h
  have hc' : ContinuousWithinAt (fun p : ℝ => p * ν.real (Icc 0 1))
      (Ioi (testValue c b μ)) (testValue c b μ) :=
    (continuous_id.mul continuous_const).continuousWithinAt
  have hp' : ∀ᶠ p : ℝ in 𝓝[>] (testValue c b μ), testValue c b μ < p := self_mem_nhdsWithin
  obtain ⟨p, h₁, h₂⟩ := (hp'.and (hc'.eventually (gt_mem_nhds h))).exists
  change p * ν.real (Icc 0 1) < 1 at h₂
  obtain ⟨a,ha,hmax⟩ := excess_max (μ := μ) (ν := ν) q T p
  have h₀ : 0 ≤ excess μ ν p a := by
    refine le_trans ?_ (hmax (show (0:ℝ) ∈ CutSet q T from Or.inl rfl))
    simp only [excess,Measure.real,hμ.2,ENNReal.toReal_one]
    exact sub_nonneg.mpr h₂.le
  have hcompare (l s : ℝ) (ha₀ : 0 ≤ a) (hal : a ≤ l) (hl : l ≤ T)
      (hql : q ≤ l) (hin : ∀ x ∈ Icc a l, w x = w a)
      (hs : 0 < s) (hroot : surplus w a s = 1)
      (had : (∫ x in Icc a 1, f (optTest w s x)) = tailLog w a s →
        (∫ x in Icc a 1, optTest w s x ∂μ) ≤ testValue c b μ) : False := by
    have hsub : Icc a 1 ⊆ Icc (0:ℝ) 1 := fun _ h => ⟨ha₀.trans h.1,h.2⟩
    have hz := opt_tail hal hl ht.le hs (hw.mono hsub)
      (fun x hx => hp x (hsub hx)) (hm.mono hsub) hin hf
    have htest := dominating_suffix (hpos.trans h₁).le hal hl hql ht.le hmax h₀ hz
    have hre : (∫ x in Icc a 1, optTest w s x ∂ν) = 1 := by
      rw [show ν = weightMeasure w from rfl, weight_pair ha₀ hw hp]
      refine Eq.trans ?_ hroot
      exact setIntegral_congr_fun measurableSet_Icc (fun x hx => (optimal_test (hp x (hsub hx)) hs).2.1)
    rw [hre, mul_one] at htest
    exact h₁.not_ge (htest.trans (had (setIntegral_congr_fun measurableSet_Icc
      (fun x hx => (optimal_test (hp x (hsub hx)) hs).2.2))))
  rcases ha with ha | ha
  · subst a
    obtain ⟨s,hs,hs',htail⟩ := hu
    refine hcompare q s le_rfl hq.1.le hq.2 le_rfl hi hs hs' ?_
    intro hcost
    exact test_whole_le hμ hb (clipped_test_continuous hw hp)
      (fun x hx => (optimal_test (hp x hx) hs).1) (hcost.trans htail).le
  · obtain ⟨s,hs,hs',htail⟩ := he a ha
    have ha₀ := hq.1.trans_le ha.1
    have hsub : Icc a 1 ⊆ Icc (0:ℝ) 1 := fun _ h => ⟨ha₀.le.trans h.1,h.2⟩
    refine hcompare a s ha₀.le le_rfl ha.2 ha.1
      (fun x hx => congrArg w (le_antisymm hx.2 hx.1)) hs hs' ?_
    intro hcost
    exact test_tail_le hμ hc ⟨ha₀,ha.2.trans hT.2.le⟩
      (clipped_test_continuous (hw.mono hsub) (fun x hx => hp x (hsub hx)))
      (fun x hx => (optimal_test (hp x (hsub hx)) hs).1) (hcost.trans htail).le

end Projection
