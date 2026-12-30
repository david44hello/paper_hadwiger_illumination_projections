-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.IntervalHull

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic

variable {n : ℕ} {P : Euc (n+1) →ₗ[ℝ] Euc n}
    {Q : Set (Euc (n+1))} {B : Set (Euc n)}

private def edgeLine (u v : Euc n) : Set (Euc n) :=
  {z | z - u ∈ Submodule.span ℝ ({v - u} : Set (Euc n))}

private lemma mix_to_half {u v z : Euc n} {t : ℝ}
    (hz : z - u = t • (v - u)) (ht : 1 / 2 ≤ t) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ a • z + (1 - a) • u = half u v := by
  have ht' : 0 < t := by linarith
  let a := (1 / 2 : ℝ) / t
  have ha : 0 < a := div_pos (by norm_num) ht'
  have ha' : a ≤ 1 := (div_le_one ht').mpr ht
  have hat : a * t = 1 / 2 := div_mul_cancel₀ _ ht'.ne'
  refine ⟨a, ha, ha', ?_⟩
  calc
    a • z + (1 - a) • u = a • (z - u) + u := by module
    _ = half u v := by
      rw [hz, smul_smul, hat, half]
      module

private lemma line_lift_contradiction
    (hQ : IsConvexBody Q) {x y z : Euc (n+1)}
    (hx : x ∈ Q) (hy : y ∈ Q) (hz : z ∈ Q)
    (f : Euc (n+1) →ₗ[ℝ] ℝ)
    (hmax : ∀ w ∈ Q, f w ≤ f x) (hfy : f y = f x)
    (hlt : f z < f x)
    (hw : ¬ 0 < width P Q (P (half x y)))
    (hline : P z ∈ edgeLine (P x) (P y)) : False := by
  change P z - P x ∈ Submodule.span ℝ ({P y - P x} : Set (Euc n)) at hline
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hline
  have hmix : ∃ w ∈ Q, ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧
      a • P z + (1 - a) • P w = half (P x) (P y) := by
    rcases le_total (1 / 2 : ℝ) t with ht' | ht'
    · obtain ⟨a, ha, ha', he⟩ := mix_to_half ht.symm ht'
      exact ⟨x, hx, a, ha, ha', he⟩
    · have hrev : P z - P y = (1 - t) • (P x - P y) := by
        rw [sub_eq_iff_eq_add.mp ht.symm]
        module
      obtain ⟨a, ha, ha', he⟩ := mix_to_half hrev (by linarith)
      refine ⟨y, hy, a, ha, ha', ?_⟩
      simpa only [half, add_comm (P y) (P x)] using he
  obtain ⟨w, hwQ, a, ha, ha', he⟩ := hmix
  have hm : half x y ∈ Q := by
    rw [half, smul_add]
    exact hQ.convex hx hy (by norm_num) (by norm_num) (by norm_num)
  have hm' : a • z + (1 - a) • w ∈ Q :=
    hQ.convex hz hwQ ha.le (sub_nonneg.mpr ha') (by ring)
  have hp : P (a • z + (1 - a) • w) = P (half x y) := by
    rw [map_add, map_smul, map_smul, he]
    simp only [half, map_smul, map_add]
  have heq : a • z + (1 - a) • w = half x y :=
    collapsed_fiber_eq P hQ hw ⟨hm', hp⟩ ⟨hm, rfl⟩
  have hval := congrArg f heq
  simp only [half, map_add, map_smul, smul_eq_mul, hfy] at hval
  linarith only [hval, mul_lt_mul_of_pos_left hlt ha,
    mul_le_mul_of_nonneg_left (hmax w hwQ) (sub_nonneg.mpr ha')]

private lemma strict_combination_lt {a b s t c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hs : s < c) (ht : t < c) :
    a * s + b * t < c := by
  calc
    a * s + b * t ≤ a * max s t + b * max s t :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
    _ = max s t := by rw [← add_mul, hab, one_mul]
    _ < c := max_lt_iff.mpr ⟨hs, ht⟩

private lemma edgeLine_disjoint (H : IntervalHull P Q B)
    {x y : Euc (n+1)} (f : Euc (n+1) →ₗ[ℝ] ℝ)
    (hf : {z ∈ Q | ∀ w ∈ Q, f w ≤ f z} = segment ℝ x y)
    (hw : ¬ 0 < width P Q (P (half x y))) :
    Disjoint (convexHull ℝ (vertSet B \ segment ℝ (P x) (P y)))
      (edgeLine (P x) (P y)) := by
  have hx : x ∈ segment ℝ x y := by
    exact ⟨1, 0, by norm_num, by norm_num, by norm_num, by simp⟩
  have hy : y ∈ segment ℝ x y := by
    exact ⟨0, 1, by norm_num, by norm_num, by norm_num, by simp⟩
  rw [← hf] at hx hy
  have hfy : f y = f x := le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
  have hsub : convexHull ℝ (vertSet B \ segment ℝ (P x) (P y)) ⊆
      P '' {z ∈ Q | f z < f x} := by
    refine convexHull_min ?_ ?_
    · rintro p ⟨hp, hp'⟩
      have hpB : p ∈ B := hp.1
      rw [← H.image] at hpB
      obtain ⟨z, hz, rfl⟩ := hpB
      refine ⟨z, ⟨hz, lt_of_le_of_ne (hx.2 z hz) ?_⟩, rfl⟩
      intro he
      have hseg : z ∈ segment ℝ x y := by
        rw [← hf]
        exact ⟨hz, fun w hwQ => (hx.2 w hwQ).trans he.ge⟩
      apply hp'
      obtain ⟨a, b, ha, hb, hab, heq⟩ := hseg
      refine ⟨a, b, ha, hb, hab, ?_⟩
      simpa only [map_add, map_smul] using congrArg P heq
    · rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩ _ ⟨w, ⟨hwQ, hw'⟩, rfl⟩ a b ha hb hab
      refine ⟨a • z + b • w, ⟨H.source.convex hz hwQ ha hb hab, ?_⟩, ?_⟩
      · simp only [map_add, map_smul, smul_eq_mul]
        exact strict_combination_lt ha hb hab hz' hw'
      · rw [map_add, map_smul, map_smul]
  apply Set.disjoint_left.mpr
  intro p hp hpL
  obtain ⟨z, ⟨hz, hz'⟩, rfl⟩ := hsub hp
  exact line_lift_contradiction H.source hx.1 hy.1 hz f hx.2 hfy hz' hw hpL

private lemma separate_edgeLine {C : Set (Euc n)} {u v : Euc n}
    (hC : IsPolytope C) (hd : Disjoint C (edgeLine u v)) :
    ∃ g : Euc n →ₗ[ℝ] ℝ, g v = g u ∧ ∀ z ∈ C, g z < g u := by
  by_cases hne : C.Nonempty
  · let D := Submodule.span ℝ ({v - u} : Set (Euc n))
    have hclosed : IsClosed (edgeLine u v) := by
      have hc : Continuous (fun z : Euc n => z - u) :=
        continuous_id.sub continuous_const
      exact D.closed_of_finiteDimensional.preimage hc
    have hconv : Convex ℝ (edgeLine u v) := by
      intro p hp q hq a b _ _ hab
      change p - u ∈ D at hp
      change q - u ∈ D at hq
      change a • p + b • q - u ∈ D
      have he : a • p + b • q - u = a • (p - u) + b • (q - u) := by
        calc
          _ = a • p + b • q - (a + b) • u := by rw [hab, one_smul]
          _ = _ := by module
      rw [he]
      exact D.add_mem (D.smul_mem a hp) (D.smul_mem b hq)
    obtain ⟨f, c, d, hc, hcd, hd'⟩ :=
      geometric_hahn_banach_compact_closed hC.convex hC.isCompact hconv hclosed hd
    let g : Euc n →ₗ[ℝ] ℝ := f.toLinearMap
    have hbound (t : ℝ) : d < g u + t * (g v - g u) := by
      have hm : u + t • (v - u) ∈ edgeLine u v := by
        change u + t • (v - u) - u ∈ D
        rw [add_sub_cancel_left]
        exact D.smul_mem t (Submodule.subset_span (Set.mem_singleton _))
      have hf : d < g (u + t • (v - u)) := hd' _ hm
      simpa only [map_add, map_smul, map_sub, smul_eq_mul] using hf
    have hu : d < g u := by simpa using hbound 0
    refine ⟨g, ?_, fun z hz => (hc z hz).trans (hcd.trans hu)⟩
    by_contra hneq
    have h := hbound ((d - g u) / (g v - g u))
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hneq)] at h
    linarith
  · exact ⟨0, rfl, fun z hz => (hne ⟨z, hz⟩).elim⟩

private lemma segment_maximizers {u v : Euc n}
    (hB : IsPolytope B) (hu : u ∈ B) (hv : v ∈ B)
    (g : Euc n →ₗ[ℝ] ℝ) (hg : g v = g u)
    (hlt : ∀ z ∈ vertSet B \ segment ℝ u v, g z < g u) :
    {z ∈ B | ∀ w ∈ B, g w ≤ g z} = segment ℝ u v := by
  have hseg (z : Euc n) (hz : z ∈ segment ℝ u v) : g z = g u := by
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    simp only [map_add, map_smul, smul_eq_mul, hg]
    rw [← add_mul, hab, one_mul]
  have hbound : B ⊆ {z | g z ≤ g u} := by
    rw [← hB.convexHull_extremePoints]
    refine convexHull_min ?_ ?_
    · intro z hz
      by_cases hs : z ∈ segment ℝ u v
      · exact (hseg z hs).le
      · exact (hlt z ⟨hz, hs⟩).le
    · intro z hz w hw a b ha hb hab
      change g z ≤ g u at hz
      change g w ≤ g u at hw
      change g (a • z + b • w) ≤ g u
      simp only [map_add, map_smul, smul_eq_mul]
      calc
        a * g z + b * g w ≤ a * g u + b * g u :=
          add_le_add (mul_le_mul_of_nonneg_left hz ha)
            (mul_le_mul_of_nonneg_left hw hb)
        _ = g u := by rw [← add_mul, hab, one_mul]
  let F := {z ∈ B | ∀ w ∈ B, g w ≤ g z}
  have hF : IsExposedFace B F := ⟨fun _ hz => hz.1, g, rfl⟩
  apply Set.Subset.antisymm
  · change F ⊆ segment ℝ u v
    have hgen := (exposedFace_isPolytope_and_verts hB hF).1
    rw [hgen]
    refine convexHull_min ?_ (by apply convex_segment)
    intro z hz
    by_contra hs
    exact (hlt z ⟨hz.1, hs⟩).not_ge (hz.2.2 u hu)
  · intro z hz
    refine ⟨hB.convex.segment_subset hu hv hz, fun w hw => ?_⟩
    rw [hseg z hz]
    exact hbound hw

theorem descend_edge (H : IntervalHull P Q B) {x y : vertSet Q}
    (hadj : (polytopeGraph Q).Adj x y) (hxy : H.base x ≠ H.base y)
    (hw : ¬ 0 < width P Q (P (half x.val y.val))) :
    (polytopeGraph B).Adj (H.base x) (H.base y) := by
  obtain ⟨f, hf⟩ := hadj.2
  let S := vertSet B \ segment ℝ (P x.val) (P y.val)
  have hfin : S.Finite :=
    H.basePoly.extremePoints_finite.subset Set.sdiff_subset
  have hC : IsPolytope (convexHull ℝ S) :=
    ⟨hfin.toFinset, by rw [hfin.coe_toFinset]⟩
  have hd : Disjoint (convexHull ℝ S) (edgeLine (P x.val) (P y.val)) :=
    edgeLine_disjoint H f hf hw
  obtain ⟨g, hg, hlt⟩ := separate_edgeLine hC hd
  have hu : P x.val ∈ B := (H.vertices _ x.property).1
  have hv : P y.val ∈ B := (H.vertices _ y.property).1
  refine ⟨fun he => hxy (Subtype.ext he), g, ?_⟩
  exact segment_maximizers H.basePoly hu hv g hg
    (fun z hz => hlt z (subset_convexHull ℝ S hz))

end Projection
