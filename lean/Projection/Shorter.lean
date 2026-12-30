-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Setup

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic

lemma one_multiple (u v : Euc 1) (hv : v ≠ 0) :
    ∃ t : ℝ, u = t • v := by
  have hv0 : v 0 ≠ 0 := by
    intro h
    apply hv
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact h
  refine ⟨u 0 / v 0, ?_⟩
  ext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  change u 0 = u 0 / v 0 * v 0
  exact (div_mul_cancel₀ _ hv0).symm

lemma ker_multiple {n : ℕ}
    (P : Euc (n+1) →ₗ[ℝ] Euc n) (hP : Function.Surjective P)
    {u v : Euc (n+1)} (hu : P u = 0) (hv : P v = 0) (hne : v ≠ 0) :
    ∃ t : ℝ, u = t • v := by
  obtain ⟨ι⟩ := ker_frame P hP
  let U : LinearMap.ker P := ⟨u, LinearMap.mem_ker.mpr hu⟩
  let V : LinearMap.ker P := ⟨v, LinearMap.mem_ker.mpr hv⟩
  have hV : ι.symm V ≠ 0 := by
    intro he
    have hz : V = 0 :=
      ι.symm.injective (he.trans (map_zero ι.symm).symm)
    have hz' := congrArg (fun w : LinearMap.ker P => (w : Euc (n+1))) hz
    exact hne hz'
  obtain ⟨t, ht⟩ := one_multiple (ι.symm U) (ι.symm V) hV
  have ht' : U = t • V := by
    apply ι.symm.injective
    rw [map_smul]
    exact ht
  refine ⟨t, ?_⟩
  exact congrArg (fun w : LinearMap.ker P => (w : Euc (n+1))) ht'

lemma fiber_sub_zero {n : ℕ}
    {P : Euc (n+1) →ₗ[ℝ] Euc n} {K : Set (Euc (n+1))}
    {p : Euc n} {x y : Euc (n+1)}
    (hx : x ∈ fiber P K p) (hy : y ∈ fiber P K p) :
    P (x - y) = 0 := by
  have hx' : P x = p := hx.2
  have hy' : P y = p := hy.2
  rw [map_sub, hx', hy', sub_self]

lemma compact_endpoints {E : Type*} [MetricSpace E]
    {F : Set E} (hF : IsCompact F) (hne : F.Nonempty) :
    ∃ a ∈ F, ∃ b ∈ F, ∀ z ∈ F, ∀ w ∈ F, dist z w ≤ dist b a := by
  have hcont : Continuous (fun w : E × E => dist w.1 w.2) :=
    continuous_fst.dist continuous_snd
  obtain ⟨w, hw, hmax⟩ :=
    (hF.prod hF).exists_isMaxOn (hne.prod hne) hcont.continuousOn
  refine ⟨w.2, hw.2, w.1, hw.1, ?_⟩
  intro z hz v hv
  exact hmax (show (z, v) ∈ F ×ˢ F from ⟨hz, hv⟩)

lemma fiber_segment_coord {n : ℕ}
    (P : Euc (n+1) →ₗ[ℝ] Euc n) (hP : Function.Surjective P)
    {K : Set (Euc (n+1))} {p : Euc n} {a b : Euc (n+1)}
    (ha : a ∈ fiber P K p) (hb : b ∈ fiber P K p)
    (hmax : ∀ x ∈ fiber P K p, ∀ y ∈ fiber P K p, dist x y ≤ dist b a)
    {z : Euc (n+1)} (hz : z ∈ fiber P K p) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ z - a = s • (b - a) := by
  have hza := hmax z hz a ha
  have hzb := hmax z hz b hb
  rw [dist_eq_norm, dist_eq_norm] at hza hzb
  by_cases hba : b - a = 0
  · rw [hba, norm_zero] at hza
    have he : z - a = 0 :=
      norm_eq_zero.mp (le_antisymm hza (norm_nonneg _))
    exact ⟨0, le_rfl, zero_le_one, by rw [he, zero_smul]⟩
  obtain ⟨s, hs⟩ :=
    ker_multiple P hP (fiber_sub_zero hz ha) (fiber_sub_zero hb ha) hba
  have hs' : z - b = (s - 1) • (b - a) := by
    rw [sub_smul, one_smul, ← hs]
    abel
  have hbound (r : ℝ) (hr : ‖r • (b - a)‖ ≤ ‖b - a‖) :
      |r| ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs] at hr
    by_contra! h
    have hlt := mul_lt_mul_of_pos_right h (norm_pos_iff.mpr hba)
    rw [one_mul] at hlt
    exact (not_lt_of_ge hr) hlt
  rw [hs] at hza
  rw [hs'] at hzb
  have hs₁ := abs_le.mp (hbound s hza)
  have hs₂ := abs_le.mp (hbound (s - 1) hzb)
  exact ⟨s, by linarith [hs₂.1], hs₁.2, hs⟩

private lemma shrink_difference {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK : IsConvexBody K)
    {c d : E} (hc : c ∈ K) (hd : d ∈ K)
    {t : ℝ} (ht : |t| < 1) :
    ∃ x ∈ interior K, ∃ y ∈ interior K, y - x = t • (d - c) := by
  obtain ⟨o, ho⟩ := hK.interior_nonempty
  let f : E → E := fun w => w + (1 - |t|) • (o - w)
  have hf (w : E) (hw : w ∈ K) : f w ∈ interior K := by
    have hw' : w + (1 : ℝ) • (o - w) ∈ interior K := by
      rw [one_smul, show w + (o - w) = o by abel]
      exact ho
    exact Illuminates.mono hK.convex hw one_pos hw'
      (sub_pos.mpr ht) (sub_le_self _ (abs_nonneg t))
  have hdiff : f d - f c = |t| • (d - c) := by
    dsimp only [f]
    simp only [sub_smul, one_smul, smul_sub]
    abel
  rcases le_total 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0] at hdiff
    exact ⟨f c, hf c hc, f d, hf d hd, hdiff⟩
  · rw [abs_of_nonpos ht0, neg_smul] at hdiff
    refine ⟨f d, hf d hd, f c, hf c hc, ?_⟩
    calc
      f c - f d = -(f d - f c) := by abel
      _ = t • (d - c) := by rw [hdiff, neg_neg]

theorem short_light {n : ℕ} (P : Euc (n+1) →ₗ[ℝ] Euc n) (hP : Function.Surjective P)
    {K : Set (Euc (n+1))} (hK : IsConvexBody K)
    {p : Euc n} (hp : p ∈ vertSet (P '' K)) (hs : short P K p) :
    ∃ u, ∀ z ∈ fiber P K p, Illuminates K u z := by
  have hpK : p ∈ P '' K := hp.1
  obtain ⟨a₀, ha₀, hpa₀⟩ := hpK
  have hne : (fiber P K p).Nonempty := ⟨a₀, ha₀, hpa₀⟩
  have hcompact : IsCompact (fiber P K p) :=
    hK.isCompact.inter_right
      (isClosed_singleton.preimage P.continuous_of_finiteDimensional)
  obtain ⟨a, ha, b, hb, hmax⟩ := compact_endpoints hcompact hne
  obtain ⟨q, _, hlt⟩ := hs
  have hle : dist b a ≤ width P K p :=
    Metric.dist_le_diam_of_mem hcompact.isBounded hb ha
  have hlong : ∃ d ∈ fiber P K q, ∃ c ∈ fiber P K q, dist b a < dist d c := by
    by_contra! h
    have hdiam : width P K q ≤ dist b a :=
      Metric.diam_le_of_forall_dist_le dist_nonneg h
    exact (not_le_of_gt (lt_of_le_of_lt hle hlt)) hdiam
  obtain ⟨d, hd, c, hc, hdc⟩ := hlong
  rw [dist_eq_norm, dist_eq_norm] at hdc
  have hdc0 : d - c ≠ 0 :=
    norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) hdc)
  obtain ⟨t, ht⟩ :=
    ker_multiple P hP (fiber_sub_zero hb ha) (fiber_sub_zero hd hc) hdc0
  have ht1 : |t| < 1 := by
    rw [ht, norm_smul, Real.norm_eq_abs] at hdc
    by_contra! h
    have hmul := mul_le_mul_of_nonneg_right h (norm_nonneg (d - c))
    rw [one_mul] at hmul
    exact (not_le_of_gt hdc) hmul
  obtain ⟨x, hx, y, hy, hxy⟩ := shrink_difference hK hc.1 hd.1 ht1
  have heq : b - a = y - x := ht.trans hxy.symm
  have htranslate : ∀ z ∈ fiber P K p, z + (x - a) ∈ interior K := by
    intro z hz
    obtain ⟨s, hs0, hs1, hsz⟩ :=
      fiber_segment_coord P hP ha hb hmax hz
    have hcomb : (1 - s) • x + s • y ∈ interior K :=
      hK.convex.interior hx hy (sub_nonneg.mpr hs1) hs0 (sub_add_cancel 1 s)
    have he : z + (x - a) = (1 - s) • x + s • y := by
      calc
        z + (x - a) = x + (z - a) := by abel
        _ = x + s • (y - x) := by rw [hsz, heq]
        _ = (1 - s) • x + s • y := by
          rw [sub_smul, one_smul, smul_sub]
          abel
    rw [he]
    exact hcomb
  by_cases hu : x - a = 0
  · refine ⟨d - c, ?_⟩
    intro z hz
    apply illuminates_of_mem_interior hdc0
    simpa only [hu, add_zero] using htranslate z hz
  · refine ⟨x - a, ?_⟩
    intro z hz
    refine ⟨hu, 1, one_pos, ?_⟩
    rw [one_smul]
    exact htranslate z hz

end Projection
