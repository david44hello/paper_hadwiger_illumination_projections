-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.OrderedFixed
public import Projection.SuffixSpec
public import Projection.SuffixCompare
public import Projection.SuffixRegular
public import Projection.JoinIntegrable
public import Projection.WallBounds
public import Projection.EntropyDerivative
public import Projection.EntropyConst

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

/-- First solve the bounded equation in the order interval. The threshold
itself can exceed the barrier but its use in the weight is capped. -/
theorem truncated_fixed {T C : ℝ} {R M : ℝ → ℝ}
    (ht : T < 1) (hc : 0 < C) (hm : 1 < (1-T)*C)
    (hr : ContinuousOn R (Ioc 0 T)) (hp : ∀ x ∈ Ioc 0 T, 0 < R x)
    (hM : AntitoneOn M (Ioc 0 T)) (hm0 : ∀ x ∈ Ioc 0 T, 0 ≤ M x) :
    ∃ v s : ℝ → ℝ, Barrier T M v ∧ ContinuousOn s (Ioc 0 T) ∧
      ∀ t ∈ Ioc 0 T, 0 < s t ∧ v t = min (s t) (M t) ∧
        surplus (joinWeight T C R v) t (s t) = 1 := by
  let J := joinWeight T C R
  let S (v : ℝ → ℝ) := suffixRoot (J v)
  let F (v : ℝ → ℝ) (t : ℝ) := min (S v t) (M t)
  have prof (v) (hv : Barrier T M v) (a) (ha : a ∈ Ioc 0 T) :=
    joined_profile ht hc hm hr hp hv a ha
  have spec (v) (hv : Barrier T M v) (a) (ha : a ∈ Ioc 0 T) :
      0 < S v a ∧ surplus (J v) a (S v a) = 1 ∧
      ∀ u, 0 < u → surplus (J v) a u = 1 → u = S v a := by
    obtain ⟨h₁,h₂,h₃⟩ := prof v hv a ha
    exact suffix_spec ha.1.le h₁ h₂ h₃
  have anti (v) (hv : Barrier T M v) : AntitoneOn (S v) (Ioc 0 T) := by
    intro a ha b hb hab
    exact suffix_compare hab (prof v hv a ha).1 (prof v hv b hb).1 (fun _ _ => le_rfl)
      (spec v hv a ha).2.1 (spec v hv b hb).2.1
  have step (v) (hv : Barrier T M v) : Barrier T M (F v) := by
    refine ⟨fun _ ha _ hb h => min_le_min (anti v hv ha hb h) (hM ha hb h), ?_⟩
    exact fun a ha => ⟨le_min (spec v hv a ha).1.le (hm0 a ha), min_le_right _ _⟩
  have mono (v w) (hv : Barrier T M v) (hw : Barrier T M w)
      (hvw : ∀ t ∈ Ioc 0 T, v t ≤ w t) (a) (ha : a ∈ Ioc 0 T) : F v a ≤ F w a := by
    refine min_le_min (suffix_compare (le_refl a) (prof w hw a ha).1 (prof v hv a ha).1
      ?_ (spec w hw a ha).2.1 (spec v hv a ha).2.1) le_rfl
    intro x hx
    by_cases hxT : x < T
    · have h : x ∈ Ioc 0 T := ⟨ha.1.trans_le hx.1, hxT.le⟩
      simpa [joinWeight,hxT] using mul_le_mul_of_nonneg_left (hvw x h) (hp x h).le
    · simp [joinWeight,hxT]
  obtain ⟨v,hv,hfix⟩ := ordered_fixed hm0 F step mono
  refine ⟨v,S v,hv,?_,fun t h => ⟨(spec v hv t h).1,hfix h,(spec v hv t h).2.1⟩⟩
  exact suffix_regular ht (fun a ha => (prof v hv a ha).1)
    (fun a ha => (spec v hv a ha).1) (fun a ha => (spec v hv a ha).2.1)
    (fun a ha => (spec v hv a ha).2.2) (anti v hv)

theorem suffix_entropy {T a c : ℝ} {R W s : ℝ → ℝ}
    (ht : T ∈ Ioo 0 (1/2)) (ha : a ∈ Ioc 0 T)
    (hR : ∀ t ∈ Ioo (0 : ℝ) (1/2), 1 < R t ∧ R t - 1 - log (R t) = 2 * log ((1-t)/t))
    (hw : ContinuousOn W (Ioc 0 1)) (hp : ∀ x ∈ Ioc (0:ℝ) 1, 0 < W x)
    (hs : ContinuousOn s (Ioc 0 T)) (hs0 : ∀ x ∈ Ioc 0 T, 0 < s x)
    (he : ∀ t ∈ Ioc 0 T, surplus W t (s t) = 1)
    (hT : tailLog W T (s T) = 2*(binEntropy T+c))
    (hfactor : ∀ t ∈ Ioo a T, W t = R t * s t) :
    tailLog W a (s a) = 2*(binEntropy a+c) := by
  have hT1 : T < 1 := by linarith [ht.2]
  have sub : Icc a T ⊆ Ioc (0:ℝ) T := fun _ h => ⟨ha.1.trans_le h.1,h.2⟩
  have sub' : Icc a 1 ⊆ Ioc (0:ℝ) 1 := fun _ h => ⟨ha.1.trans_le h.1,h.2⟩
  refine entropy_of_derivative ha.2 hT1.le ha.1
    ⟨hw.mono sub',fun x hx => hp x (sub' hx)⟩ (hs.mono sub)
    (fun x hx => hs0 x (sub hx)) hT ?_
  intro t h
  have h0 := ha.1.trans h.1
  have h' : t ∈ Ioc (0:ℝ) T := ⟨h0,h.2.le⟩
  have hN : Ioc (0:ℝ) T ∈ 𝓝 t := Ioc_mem_nhds h0 h.2
  have hd := entropy_derivative (s := s) ⟨h0,h.2.trans hT1⟩ hw hp
    (hs.continuousAt hN) (hs0 t h') (Filter.eventually_of_mem hN he)
  obtain ⟨hr,hlog⟩ := hR t ⟨h0,h.2.trans ht.2⟩
  have ht0 := hs0 t h'
  have hcost : -integrand (W t) (s t) = 2 * log ((1-t)/t) := by
    have hpos := mul_lt_mul_of_pos_right hr ht0
    rw [integrand,hfactor t h, mul_div_cancel_right₀ _ ht0.ne',
      max_eq_left (Real.log_nonneg hr.le),
      max_eq_left (sub_nonneg.mpr (by simpa using hpos.le)),
      sub_div, mul_div_cancel_right₀ _ ht0.ne', div_self ht0.ne']
    linarith
  exact hcost ▸ hd

private theorem no_contact {T : ℝ} {s M : ℝ → ℝ}
    (hs : ContinuousOn s (Ioc 0 T)) (hm : ContinuousOn M (Ioc 0 T))
    (hb : ∀ a ∈ Ioc 0 T, (∀ t ∈ Ioo a T, s t < M t) → s a < M a) :
    ∀ a ∈ Ioc 0 T, s a < M a := by
  intro a ha
  by_contra! h
  have sub : Icc a T ⊆ Ioc (0:ℝ) T := fun _ hx => ⟨ha.1.trans_le hx.1,hx.2⟩
  let Z := {t ∈ Icc a T | M t ≤ s t}
  have hz : IsCompact Z := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_le (hm.mono sub) (hs.mono sub)) (fun _ hx => hx.1)
  obtain ⟨z,hz',hmx⟩ := hz.exists_isMaxOn (show Z.Nonempty from
    ⟨a,⟨le_rfl,ha.2⟩,h⟩) continuousOn_id
  apply hz'.2.not_gt
  apply hb z (sub hz'.1)
  intro t h
  by_contra! he
  exact h.1.not_ge (hmx (show t ∈ Z from ⟨⟨hz'.1.1.trans h.1.le,h.2.le⟩,he⟩))

/-- Construct the global solution by order completeness and remove the cutoff
using the entropy estimate at the last possible contact. -/
theorem backward_exists {T c : ℝ} {R : ℝ → ℝ} (hc : 0 ≤ c)
    (ht : T ∈ Ioo 0 (1/2)) (hb : peak c = curve c T)
    (hR : ∀ t ∈ Ioo (0 : ℝ) (1/2), 1 < R t ∧ R t - 1 - log (R t) = 2 * log ((1-t)/t))
    (hrt : R T = exp (budget c T)) :
    ∃ s W : ℝ → ℝ, BackwardSolution c T R s W ∧
      ∀ t ∈ Ioc 0 T, tailLog W t (s t) = 2*(binEntropy t+c) := by
  have hT1 : T < 1 := by linarith [ht.2]
  have ht' : T ∈ Ioc (0:ℝ) T := ⟨ht.1, le_rfl⟩
  have hsub : Ioc (0:ℝ) T ⊆ Ioo 0 (1/2) := fun _ h => ⟨h.1,h.2.trans_lt ht.2⟩
  have hr := (R_continuous hR).mono hsub
  have hp (x) (hx : x ∈ Ioc 0 T) := zero_lt_one.trans (hR x (hsub hx)).1
  have hB : 0 < peak c := by
    obtain ⟨h₁,_,he⟩ := critical_properties hc
    rw [he, base, sub_pos]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  let C := 1 / peak c
  let u := C - 1/(1-T)
  have hC : 0 < C := div_pos one_pos hB
  obtain ⟨hu,hCu,hmu,heu⟩ := terminal_conditions ht hB hb hrt
  change 0 < u at hu
  change C = R T * u at hCu
  have hm : 1 < (1-T)*C := by
    have h : 1/(1-T) < C := sub_pos.mp hu
    rw [mul_comm]
    exact (div_lt_iff₀ (sub_pos.mpr hT1)).mp h
  obtain ⟨hmc,hma,hmp⟩ := wall_bounds ht hc
  obtain ⟨v,s,_,hs,he⟩ := truncated_fixed hT1 hC hm hr hp hma
    (fun t h => (hmp t h).1.le)
  let W := joinWeight T C R v
  have hterm (x) (hx : x ∈ Icc T 1) : W x = C := ite_eq_right (not_lt.mpr hx.1)
  have hs0 (x) (hx : x ∈ Ioc 0 T) := (he x hx).1
  have heq (x) (hx : x ∈ Ioc 0 T) : surplus W x (s x) = 1 := (he x hx).2.2
  have hst : s T = u := by
    have hmass : surplus (fun _ => C) T (s T) = 1 := by
      rw [← heq T ht']
      exact setIntegral_congr_fun measurableSet_Icc (fun x hx => by simp only [hterm x hx])
    have hcint : IntegrableOn (fun _ => C) (Icc T 1) := continuousOn_const.integrableOn_Icc
    exact le_antisymm (suffix_compare le_rfl hcint hcint (fun _ _ => le_rfl) hmu hmass)
      (suffix_compare le_rfl hcint hcint (fun _ _ => le_rfl) hmass hmu)
  have hEt : tailLog W T (s T) = 2*(binEntropy T+c) := by
    rw [hst, ← heu]
    exact setIntegral_congr_fun measurableSet_Icc (fun x hx => by simp only [hterm x hx,C,u])
  have hvt : C = R T * v T := by
    have hw : profileDomain (fun _ => C) T := ⟨continuousOn_const,fun _ _ => hC⟩
    have hlt : u < wall c T := below_wall hc ht hw hu hmu heu
    rw [(he T ht').2.1, hst, min_eq_left hlt.le]
    exact hCu
  have hvc : ContinuousOn v (Ioc 0 T) :=
    (hs.inf hmc).congr (fun x hx => (he x hx).2.1)
  have hwp (x) (hx : x ∈ Ioc (0:ℝ) 1) : 0 < W x := by
    by_cases h : x < T
    · have hm' : x ∈ Ioc (0:ℝ) T := ⟨hx.1,h.le⟩
      change 0 < joinWeight T C R v x
      rw [joinWeight, ite_eq_left h, (he x hm').2.1]
      exact mul_pos (hp x hm') (lt_min (hs0 x hm') (hmp x hm').1)
    · exact (hterm x ⟨le_of_not_gt h,hx.2⟩).symm ▸ hC
  have hw : ContinuousOn W (Ioc 0 1) := by
    have hmin : ContinuousOn (fun x : ℝ => min x T) (Ioc 0 1) :=
      continuousOn_id.inf continuousOn_const
    refine ((hr.mul hvc).comp hmin (fun x hx => ⟨lt_min hx.1 ht.1,min_le_right _ _⟩)).congr ?_
    intro x hx
    by_cases h : x < T
    · simp [W,joinWeight,h,min_eq_left h.le]
    · simp only [W,joinWeight,ite_eq_right h,Function.comp_apply,min_eq_right (le_of_not_gt h)]
      exact hvt
  have hlt : ∀ t ∈ Ioc 0 T, s t < wall c t := by
    refine no_contact hs hmc ?_
    intro a ha h
    have sub : Icc a 1 ⊆ Ioc (0:ℝ) 1 := fun _ hx => ⟨ha.1.trans_le hx.1,hx.2⟩
    refine below_wall hc (hsub ha) ⟨hw.mono sub,fun x hx => hwp x (sub hx)⟩
      (hs0 a ha) (heq a ha) (suffix_entropy ht ha hR hw hwp hs hs0 heq hEt ?_)
    intro x hx
    have h' : x ∈ Ioc (0:ℝ) T := ⟨ha.1.trans hx.1,hx.2.le⟩
    simp only [W,joinWeight,ite_eq_left hx.2,(he x h').2.1,min_eq_left (h x hx).le]
  have hfactor (t) (h : t ∈ Ioc 0 T) : W t = R t * s t := by
    rcases h.2.eq_or_lt with h' | h'
    · subst t
      rw [hst, hterm T ⟨le_rfl,hT1.le⟩]
      exact hCu
    · simp only [W,joinWeight,ite_eq_left h',(he t h).2.1,min_eq_left (hlt t h).le]
  exact ⟨s,W,⟨ht,hR,hs0,hs,hw,hterm,hfactor,heq⟩,fun a ha =>
    suffix_entropy ht ha hR hw hwp hs hs0 heq hEt
      (fun _ hx => hfactor _ ⟨ha.1.trans hx.1,hx.2.le⟩)⟩

end Projection
