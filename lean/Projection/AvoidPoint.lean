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

private lemma vertex_peak (hB : IsConvexBody B) (hp : IsPolytope B)
    (q : vertSet B) :
    ∃ g : Euc n →ₗ[ℝ] ℝ, ∀ z ∈ vertSet B, z ≠ q.val → g z < g q.val := by
  let S : Set (Euc n) := {z ∈ vertSet B | z ≠ q.val}
  have hV : (vertSet B).Finite := hp.extremePoints_finite
  have hS : S.Finite := hV.subset (fun _ hz => hz.1)
  have hc : Convex ℝ {z ∈ B | z ≠ q.val} := by
    intro a ha b hb r s hr hs hrs
    refine ⟨hB.convex ha.1 hb.1 hr hs hrs, ?_⟩
    intro he
    rcases eq_or_lt_of_le hr with hr0 | hrpos
    · have hs1 : s = 1 := by linarith
      exact hb.2 (by simpa [← hr0, hs1] using he)
    rcases eq_or_lt_of_le hs with hs0 | hspos
    · have hr1 : r = 1 := by linarith
      exact ha.2 (by simpa [← hs0, hr1] using he)
    have hseg : q.val ∈ openSegment ℝ a b :=
      ⟨r, s, hrpos, hspos, hrs, he⟩
    have hext := q.property.2 ha.1 hb.1 hseg
    have hna : a ≠ q.val := ha.2
    have hnb : b ≠ q.val := hb.2
    have hne : a ≠ b := by
      intro hab
      subst b
      rw [← add_smul, hrs, one_smul] at he
      exact hna he
    grind
  have hsub : S ⊆ {z ∈ B | z ≠ q.val} := by
    intro z hz
    exact ⟨hz.1.1, hz.2⟩
  have hnot : q.val ∉ convexHull ℝ S := by
    intro h
    exact (convexHull_min hsub hc h).2 rfl
  have hpoly : IsPolytope (convexHull ℝ S) := by
    refine ⟨hS.toFinset, ?_⟩
    rw [hS.coe_toFinset]
  obtain ⟨g, c, hg, hq⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ S)
      hpoly.isCompact.isClosed hnot
  refine ⟨g.toLinearMap, ?_⟩
  intro z hz hn
  have hzS : z ∈ S := ⟨hz, hn⟩
  have hzc := hg z (subset_convexHull ℝ S hzS)
  change g z < g q.val
  linarith only [hzc, hq]

private lemma tilt_to_tie {S : Set (Euc n)} (hS : S.Finite)
    {u p : Euc n} (hpS : p ∈ S) (hup : u ≠ p)
    (f g : Euc n →ₗ[ℝ] ℝ) (hfp : f p < f u)
    (hg : ∀ z ∈ S, z ≠ u → g z < g u)
    (hbetter : ∃ z ∈ S, f u < f z) :
    ∃ (l : Euc n →ₗ[ℝ] ℝ) (v : Euc n),
      v ∈ S ∧ u ≠ v ∧ l p < l u ∧
      (∀ z ∈ S, l z ≤ l u) ∧ l v = l u := by
  let T : Set (Euc n) := {z ∈ S | f u < f z}
  have hT : T.Finite := hS.subset (fun _ hz => hz.1)
  have hne : hT.toFinset.Nonempty := by
    obtain ⟨z, hz, hz'⟩ := hbetter
    exact ⟨z, hT.mem_toFinset.mpr ⟨hz, hz'⟩⟩
  let R : Euc n → ℝ := fun z => (g u - g z) / (f z - f u)
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image hT.toFinset R hne
  have hvT : v ∈ T := hT.mem_toFinset.mp hv
  have hvS : v ∈ S := hvT.1
  have hfv : f u < f v := hvT.2
  have huv : u ≠ v := by
    intro e
    exact (ne_of_lt hfv) (congrArg f e)
  have hgv : g v < g u := hg v hvS huv.symm
  let t : ℝ := R v
  have ht : 0 < t := div_pos (sub_pos.mpr hgv) (sub_pos.mpr hfv)
  have htv : t * (f v - f u) = g u - g v := by
    exact div_mul_cancel₀ _ (sub_pos.mpr hfv).ne'
  refine ⟨g + t • f, v, hvS, huv, ?_, ?_, ?_⟩
  · change g p + t * f p < g u + t * f u
    exact add_lt_add (hg p hpS hup.symm) (mul_lt_mul_of_pos_left hfp ht)
  · intro z hz
    change g z + t * f z ≤ g u + t * f u
    by_cases hzf : f u < f z
    · have hzT : z ∈ T := ⟨hz, hzf⟩
      have hle : t ≤ (g u - g z) / (f z - f u) :=
        hmin z (hT.mem_toFinset.mpr hzT)
      have hm := (le_div_iff₀ (sub_pos.mpr hzf)).mp hle
      linarith only [hm]
    · have hgz : g z ≤ g u := by
        by_cases e : z = u
        · exact le_of_eq (congrArg g e)
        · exact (hg z hz e).le
      exact add_le_add hgz (mul_le_mul_of_nonneg_left (le_of_not_gt hzf) ht.le)
  · change g v + t * f v = g u + t * f u
    linarith only [htv]

private lemma edge_of_avoiding_face (hp : IsPolytope B)
    {F G : Set (Euc n)} (hG : IsExposedFace B G) (hGF : G ⊆ F)
    (p : vertSet B) (hpg : p.val ∉ G)
    {a b : Euc n} (ha : a ∈ vertSet B ∩ G) (hb : b ∈ vertSet B ∩ G)
    (hab : a ≠ b) :
    ∃ u v : vertSet B, (polytopeGraph B).Adj u v ∧ u.val ∈ F ∧ v.val ∈ F ∧ u ≠ p ∧ v ≠ p := by
  have hV : (vertSet B).Finite := hp.extremePoints_finite
  have hfin : (vertSet B ∩ G).Finite := hV.subset Set.inter_subset_left
  have hpair : ({a, b} : Set (Euc n)) ⊆ vertSet B ∩ G := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact ha
    · exact hb
  have hcard : 2 ≤ (vertSet B ∩ G).ncard := by
    have h := Set.ncard_le_ncard hpair hfin
    rw [Set.ncard_pair hab] at h
    exact h
  obtain ⟨u, v, hadj, hu, hv⟩ :=
    exists_edge_in_exposedFace_of_two_verts hp _ G hG rfl hcard
  refine ⟨u, v, hadj, hGF hu, hGF hv, ?_, ?_⟩
  · intro e
    subst u
    exact hpg hu
  · intro e
    subst v
    exact hpg hv

private lemma edge_of_two_maxima (hp : IsPolytope B)
    {F : Set (Euc n)} (hf : IsExposedFace B F)
    (p : vertSet B) (l : Euc n →ₗ[ℝ] ℝ)
    {a b : Euc n} (ha : a ∈ vertSet B ∩ F) (hb : b ∈ vertSet B ∩ F)
    (hab : a ≠ b) (hlt : l p.val < l a)
    (hmax : ∀ z ∈ vertSet B ∩ F, l z ≤ l a) (heq : l b = l a) :
    ∃ u v : vertSet B, (polytopeGraph B).Adj u v ∧ u.val ∈ F ∧ v.val ∈ F ∧ u ≠ p ∧ v ≠ p := by
  have hc : Convex ℝ {z : Euc n | l z ≤ l a} := by
    intro x hx y hy r s hr hs hrs
    change l x ≤ l a at hx
    change l y ≤ l a at hy
    change l (r • x + s • y) ≤ l a
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    calc
      r * l x + s * l y ≤ r * l a + s * l a :=
        add_le_add (mul_le_mul_of_nonneg_left hx hr)
          (mul_le_mul_of_nonneg_left hy hs)
      _ = l a := by rw [← add_mul, hrs, one_mul]
  have hsub : vertSet B ∩ F ⊆ {z : Euc n | l z ≤ l a} :=
    fun z hz => hmax z hz
  have hhull := (exposedFace_isPolytope_and_verts hp hf).1
  have hbound : ∀ z ∈ F, l z ≤ l a := by
    intro z hz
    have hz' : z ∈ convexHull ℝ (vertSet B ∩ F) := by
      rw [← hhull]
      exact hz
    exact convexHull_min hsub hc hz'
  let G : Set (Euc n) := {z ∈ F | ∀ w ∈ F, l w ≤ l z}
  have hGF : G ⊆ F := fun _ hz => hz.1
  have hG : IsExposedFace F G := ⟨hGF, l, rfl⟩
  have hGB : IsExposedFace B G := exposedFace_of_exposedFace_polytope hp hf hG
  have haG : a ∈ G := ⟨ha.2, hbound⟩
  have hbG : b ∈ G := by
    refine ⟨hb.2, ?_⟩
    intro w hw
    rw [heq]
    exact hbound w hw
  have hpg : p.val ∉ G := by
    intro h
    exact (not_le.mpr hlt) (h.2 a ha.2)
  exact edge_of_avoiding_face hp hGB hGF p hpg
    ⟨ha.1, haG⟩ ⟨hb.1, hbG⟩ hab

theorem avoid_point (hB : IsConvexBody B) (hp : IsPolytope B)
    {F : Set (Euc n)} (hf : IsExposedFace B F)
    {x y : vertSet B} (hx : x.val ∈ F) (hy : y.val ∈ F) (hxy : x ≠ y)
    (p : vertSet B) (hxp : x ≠ p) (hyp : y ≠ p) :
    ∃ u v : vertSet B, (polytopeGraph B).Adj u v ∧ u.val ∈ F ∧ v.val ∈ F ∧ u ≠ p ∧ v ≠ p := by
  let S := vertSet B ∩ F
  have hV : (vertSet B).Finite := hp.extremePoints_finite
  have hS : S.Finite := hV.subset Set.inter_subset_left
  have hxS : x.val ∈ S := ⟨x.property, hx⟩
  have hyS : y.val ∈ S := ⟨y.property, hy⟩
  have hxy' : x.val ≠ y.val := fun e => hxy (Subtype.ext e)
  by_cases hpf : p.val ∈ F
  · have hpS : p.val ∈ S := ⟨p.property, hpf⟩
    obtain ⟨k, hk⟩ := vertex_peak hB hp p
    let f : Euc n →ₗ[ℝ] ℝ := -k
    have hfp (u : vertSet B) (hne : u ≠ p) : f p.val < f u.val := by
      change -k p.val < -k u.val
      exact neg_lt_neg (hk u.val u.property (fun e => hne (Subtype.ext e)))
    by_cases hbetter : ∃ u : vertSet B,
        u.val ∈ S ∧ u ≠ p ∧ ∃ z ∈ S, f u.val < f z
    · obtain ⟨u, hu, hup, hw⟩ := hbetter
      obtain ⟨g, hg⟩ := vertex_peak hB hp u
      have hup' : u.val ≠ p.val := fun e => hup (Subtype.ext e)
      have hgS : ∀ z ∈ S, z ≠ u.val → g z < g u.val :=
        fun z hz => hg z hz.1
      obtain ⟨l, v, hv, huv, hlt, hmax, heq⟩ :=
        tilt_to_tie hS hpS hup' f g (hfp u hup) hgS hw
      exact edge_of_two_maxima hp hf p l hu hv huv hlt hmax heq
    · have hmax (u : vertSet B) (hu : u.val ∈ S) (hne : u ≠ p) :
          ∀ z ∈ S, f z ≤ f u.val := by
        intro z hz
        exact le_of_not_gt (fun h => hbetter ⟨u, hu, hne, z, hz, h⟩)
      have hmaxx := hmax x hxS hxp
      have hmaxy := hmax y hyS hyp
      have heq : f y.val = f x.val :=
        le_antisymm (hmaxx y.val hyS) (hmaxy x.val hxS)
      exact edge_of_two_maxima hp hf p f hxS hyS hxy' (hfp x hxp) hmaxx heq
  · exact edge_of_avoiding_face hp hf (Set.Subset.rfl) p hpf hxS hyS hxy'

end Projection
