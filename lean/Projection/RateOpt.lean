-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Rate
public import Projection.ValueBounds

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private abbrev RateInterval := ↥(Icc (0 : ℝ) 1)

private def clipToInterval (x : ℝ) : RateInterval :=
  ⟨max 0 (min x 1), le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

private theorem continuous_clipToInterval : Continuous clipToInterval := by
  unfold clipToInterval
  fun_prop

private theorem coe_clipToInterval {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (clipToInterval x : ℝ) = x := by
  change max 0 (min x 1) = x
  rw [min_eq_left hx.2, max_eq_right hx.1]

private theorem map_probability {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] {g : α → β} (hg : Measurable g) :
    IsProbabilityMeasure (μ.map g) := by
  constructor
  rw [Measure.map_apply hg MeasurableSet.univ, preimage_univ, measure_univ]

private def intervalLaw (ν : ProbabilityMeasure RateInterval) : Measure ℝ :=
  (ν : Measure RateInterval).map (Subtype.val : RateInterval → ℝ)

private theorem intervalLaw_prob (ν : ProbabilityMeasure RateInterval) :
    Prob (intervalLaw ν) := by
  unfold intervalLaw
  constructor
  · exact map_probability _ measurable_subtype_coe
  · rw [Measure.map_apply measurable_subtype_coe measurableSet_Icc]
    have h : (Subtype.val : RateInterval → ℝ) ⁻¹' Icc (0 : ℝ) 1 = univ :=
      Set.eq_univ_of_forall fun x => x.property
    rw [h, measure_univ]

private theorem prob_ae_interval {μ : Measure ℝ} (hμ : Prob μ) :
    ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1 := by
  letI : IsProbabilityMeasure μ := hμ.1
  rw [ae_iff]
  change μ (Icc (0 : ℝ) 1)ᶜ = 0
  rw [measure_compl measurableSet_Icc (measure_ne_top μ _),
    measure_univ, hμ.2, tsub_self]

private theorem exists_intervalLaw {μ : Measure ℝ} (hμ : Prob μ) :
    ∃ ν : ProbabilityMeasure RateInterval, intervalLaw ν = μ := by
  letI : IsProbabilityMeasure μ := hμ.1
  let ν : ProbabilityMeasure RateInterval :=
    ⟨μ.map clipToInterval, map_probability μ continuous_clipToInterval.measurable⟩
  refine ⟨ν, ?_⟩
  change (μ.map clipToInterval).map (Subtype.val : RateInterval → ℝ) = μ
  rw [Measure.map_map measurable_subtype_coe continuous_clipToInterval.measurable]
  calc
    _ = μ.map (id : ℝ → ℝ) := by
      apply Measure.map_congr
      filter_upwards [prob_ae_interval hμ] with x hx
      exact coe_clipToInterval hx
    _ = μ := by rw [Measure.map_id]

private theorem reward_intervalLaw {c b : ℝ} {z : ℝ → ℝ}
    (hz : Admissible c b z) (ν : ProbabilityMeasure RateInterval) :
    reward (intervalLaw ν) z = ∫ x : RateInterval, z x ∂(ν : Measure RateInterval) := by
  have hrestrict : Continuous (fun x : RateInterval => z (x : ℝ)) :=
    continuousOn_iff_continuous_restrict.mp hz.1
  have hfull : Continuous (fun x : ℝ => z (clipToInterval x : ℝ)) :=
    hrestrict.comp continuous_clipToInterval
  calc
    reward (intervalLaw ν) z =
        ∫ x : ℝ, z (clipToInterval x : ℝ) ∂(intervalLaw ν) := by
      rw [reward, ← integral_indicator measurableSet_Icc]
      apply integral_congr_ae
      filter_upwards [prob_ae_interval (intervalLaw_prob ν)] with x hx
      rw [Set.indicator_of_mem hx, coe_clipToInterval hx]
    _ = ∫ x : RateInterval, z x ∂(ν : Measure RateInterval) := by
      unfold intervalLaw
      rw [integral_map measurable_subtype_coe.aemeasurable hfull.aestronglyMeasurable]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => congrArg z (coe_clipToInterval x.property)

private theorem continuous_reward_intervalLaw {c b : ℝ} {z : ℝ → ℝ}
    (hz : Admissible c b z) :
    Continuous (fun ν : ProbabilityMeasure RateInterval => reward (intervalLaw ν) z) := by
  let g : BoundedContinuousFunction RateInterval ℝ :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x => z (x : ℝ), continuousOn_iff_continuous_restrict.mp hz.1⟩
  have h : Continuous (fun ν : ProbabilityMeasure RateInterval =>
      ∫ x : RateInterval, g x ∂(ν : Measure RateInterval)) := by
    rw [continuous_iff_continuousAt]
    intro ν
    have ht : Tendsto (id : ProbabilityMeasure RateInterval → ProbabilityMeasure RateInterval)
        (𝓝 ν) (𝓝 ν) := tendsto_id
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht) g
  simp_rw [reward_intervalLaw hz]
  exact h

private theorem zero_test_admissible {c b : ℝ} (hb : 0 < b) :
    Admissible c b (fun _ => 0) := by
  refine ⟨continuousOn_const, fun _ _ => ⟨le_rfl, zero_lt_one⟩, Or.inl ?_⟩
  simpa [cost, f] using (mul_pos (by norm_num : (0 : ℝ) < 2) hb)

private theorem testValue_le_of_forall {c b t : ℝ} (hb : 0 < b)
    {μ : Measure ℝ} (h : ∀ z, Admissible c b z → reward μ z ≤ t) :
    testValue c b μ ≤ t := by
  unfold testValue
  refine csSup_le ⟨_, _, zero_test_admissible (c := c) hb, rfl⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  exact h z hz

private theorem value_mem_closure {c b : ℝ} (hb : 0 < b) :
    value c b ∈ closure {v | ∃ μ, Prob μ ∧ testValue c b μ = v} := by
  let A : Set ℝ := {v | ∃ μ, Prob μ ∧ testValue c b μ = v}
  have hne : A.Nonempty := by
    have hd : Prob (Measure.dirac (0 : ℝ)) := by
      refine ⟨inferInstance, ?_⟩
      simp [Measure.dirac_apply]
    exact ⟨_, Measure.dirac (0 : ℝ), hd, rfl⟩
  have heq : value c b = sInf A := by
    rw [value, if_neg hb.ne']
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hlt : sInf A < value c b + ε := by
    rw [← heq]
    exact lt_add_of_pos_right _ hε
  obtain ⟨t, ht, ht'⟩ := exists_lt_of_csInf_lt hne hlt
  refine ⟨t, ht, ?_⟩
  rcases ht with ⟨μ, hμ, rfl⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [value_le_testValue (c := c) hb hμ]

private theorem closed_projection_interval
    {K : Set (ℝ × ProbabilityMeasure RateInterval)} (hK : IsClosed K) :
    IsClosed (Prod.fst '' K) := by
  have hcl : closure (Prod.fst '' K) ⊆ Prod.fst '' K := by
    intro t ht
    let B : Set (ℝ × ProbabilityMeasure RateInterval) :=
      Icc (t - 1) (t + 1) ×ˢ (univ : Set (ProbabilityMeasure RateInterval))
    have hB : IsCompact B := isCompact_Icc.prod isCompact_univ
    have hclosed : IsClosed (Prod.fst '' (B ∩ K)) :=
      ((hB.inter_right hK).image continuous_fst).isClosed
    have hm : t ∈ closure (Prod.fst '' (B ∩ K)) := by
      rw [Metric.mem_closure_iff] at ht ⊢
      intro ε hε
      obtain ⟨s, ⟨p, hp, rfl⟩, hd⟩ :=
        ht (min ε 1) (lt_min hε zero_lt_one)
      obtain ⟨hdε, hd1⟩ := lt_min_iff.mp hd
      have hbound : p.1 ∈ Icc (t - 1) (t + 1) := by
        rw [Real.dist_eq, abs_lt] at hd1
        constructor <;> linarith
      have hpB : p ∈ B := ⟨hbound, Set.mem_univ _⟩
      exact ⟨p.1, ⟨p, ⟨hpB, hp⟩, rfl⟩, hdε⟩
    rw [hclosed.closure_eq] at hm
    obtain ⟨p, hp, he⟩ := hm
    exact ⟨p, hp.2, he⟩
  have heq : closure (Prod.fst '' K) = Prod.fst '' K :=
    Set.Subset.antisymm hcl subset_closure
  rw [← heq]
  exact isClosed_closure

private theorem closed_upper_values {c b : ℝ} (hb : 0 < b) :
    IsClosed {t : ℝ | ∃ μ, Prob μ ∧ testValue c b μ ≤ t} := by
  let K : Set (ℝ × ProbabilityMeasure RateInterval) :=
    ⋂ (z : ℝ → ℝ) (_hz : Admissible c b z),
      {p : ℝ × ProbabilityMeasure RateInterval | reward (intervalLaw p.2) z ≤ p.1}
  have hK : IsClosed K := by
    refine isClosed_iInter fun z => isClosed_iInter fun hz => ?_
    exact isClosed_le ((continuous_reward_intervalLaw hz).comp continuous_snd)
      continuous_fst
  have heq : {t : ℝ | ∃ μ, Prob μ ∧ testValue c b μ ≤ t} = Prod.fst '' K := by
    ext t
    constructor
    · rintro ⟨μ, hμ, ht⟩
      obtain ⟨ν, rfl⟩ := exists_intervalLaw hμ
      refine ⟨(t, ν), ?_, rfl⟩
      simp only [K, mem_iInter, mem_setOf_eq]
      exact fun z hz => (admissible_reward_le hμ hz).trans ht
    · rintro ⟨⟨s, ν⟩, hν, hs⟩
      change s = t at hs
      subst s
      simp only [K, mem_iInter, mem_setOf_eq] at hν
      exact ⟨intervalLaw ν, intervalLaw_prob ν, testValue_le_of_forall hb hν⟩
  rw [heq]
  exact closed_projection_interval hK

theorem value_attained {c b : ℝ} (hb : 0 < b) :
    ∃ μ, Prob μ ∧ testValue c b μ = value c b := by
  have hsub : {v | ∃ μ, Prob μ ∧ testValue c b μ = v} ⊆
      {t : ℝ | ∃ μ, Prob μ ∧ testValue c b μ ≤ t} := by
    rintro _ ⟨μ, hμ, rfl⟩
    exact ⟨μ, hμ, le_rfl⟩
  have hm := closure_minimal hsub (closed_upper_values (c := c) hb)
    (value_mem_closure (c := c) hb)
  obtain ⟨μ, hμ, hle⟩ := hm
  exact ⟨μ, hμ, le_antisymm hle (value_le_testValue hb hμ)⟩

end Projection
