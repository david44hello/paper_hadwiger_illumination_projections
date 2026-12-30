-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.TwoLists

@[expose] public section
noncomputable section

open Set Filter MeasureTheory HadwigerChromatic
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {n : ℕ} {P : Euc (n+1) →ₗ[ℝ] Euc n} {K : Set (Euc (n+1))} {p : Euc n}

private theorem diameter_pair (hK : IsConvexBody K) (hp : p ∈ P '' K) :
    ∃ a ∈ fiber P K p, ∃ b ∈ fiber P K p,
      dist b a = width P K p ∧
      ∀ x ∈ fiber P K p, ∀ y ∈ fiber P K p, dist x y ≤ dist b a := by
  obtain ⟨x, hx, he⟩ := hp
  have hc : IsCompact (fiber P K p) :=
    hK.isCompact.inter_right (isClosed_singleton.preimage P.continuous_of_finiteDimensional)
  obtain ⟨a, ha, b, hb, hm⟩ := compact_endpoints hc ⟨x,hx,he⟩
  exact ⟨a,ha,b,hb,le_antisymm (Metric.dist_le_diam_of_mem hc.isBounded hb ha)
    (Metric.diam_le_of_forall_dist_le dist_nonneg hm),hm⟩

private theorem coord_segment {a b z : Euc (n+1)}
    {t : ℝ} (he : z-a = t • (b-a)) :
    (1-t) • a + t • b = z := by
  rw [sub_smul, one_smul]
  rw [smul_sub] at he
  calc
    _ = a + (t • b - t • a) := by abel
    _ = z := by rw [← he]; abel

theorem column_box (hP : Function.Surjective P) (hK : IsConvexBody K)
    (ι : Euc 1 ≃ₗᵢ[ℝ] LinearMap.ker P) (hp : p ∈ P '' K) (hw : 0 < width P K p) :
    IsBoxFiber P ι K p := by
  obtain ⟨a, ha, b, hb, hd, hm⟩ := diameter_pair hK hp
  let v : Euc 1 := ι.symm ⟨b-a, LinearMap.mem_ker.mpr (fiber_sub_zero hb ha)⟩
  have he : (ι v : Euc (n+1)) = b-a := by simp [v]
  have hv : v ≠ 0 := by
    intro e
    rw [← hd, dist_eq_norm, ← he, e, map_zero, Submodule.coe_zero, norm_zero] at hw
    exact lt_irrefl _ hw
  let L : Euc 1 →ₗ[ℝ] Euc 1 :=
    { toFun := fun u => u 0 • v
      map_add' := by intros; simp [add_smul]
      map_smul' := by intros; simp [smul_smul] }
  have hsur : Function.Surjective L := by
    intro u
    obtain ⟨t,ht⟩ := one_multiple u v hv
    exact ⟨WithLp.toLp 2 (fun _ => t), ht.symm⟩
  let e := LinearEquiv.ofBijective L ⟨LinearMap.injective_iff_surjective.mpr hsur, hsur⟩
  refine ⟨a,ha,e.toAffineEquiv,?_⟩
  have heq (u : Euc 1) : (ι (e u) : Euc (n+1)) = u 0 • (b-a) := by
    change (ι (u 0 • v) : Euc (n+1)) = _
    rw [map_smul, Submodule.coe_smul_of_tower, he]
  ext u
  constructor
  · rintro ⟨t,ht,rfl⟩
    change a + (ι (e t) : Euc (n+1)) ∈ K
    rw [heq, ← coord_segment (show a + t 0 • (b-a) - a = t 0 • (b-a) by abel)]
    exact hK.1 ha.1 hb.1 (sub_nonneg.mpr (ht 0).2) (ht 0).1 (by ring)
  · intro hu
    have hx : a + (ι u : Euc (n+1)) ∈ fiber P K p :=
      ⟨hu, by change P (_ + _) = p; rw [map_add, ha.2, (ι u).2, add_zero]⟩
    obtain ⟨t, ht, ht', ht₀⟩ := fiber_segment_coord P hP ha hb hm hx
    let w : Euc 1 := WithLp.toLp 2 (fun _ => t)
    refine ⟨w, fun _ => ⟨ht,ht'⟩, ?_⟩
    apply ι.injective
    apply Subtype.ext
    change (ι (e w) : Euc (n+1)) = _
    rw [heq]
    change t • (b-a) = _
    rw [← ht₀]
    abel

theorem maximal_incompatible (hP : Function.Surjective P) (hK : IsConvexBody K)
    (hp : p ∈ P '' K) (hmax : ¬short P K p)
    {x y : Euc (n+1)} (hx : x ∈ vertSet (fiber P K p)) (hy : y ∈ vertSet (fiber P K p))
    (hne : x ≠ y) : ¬ AreCompatible K x y := by
  obtain ⟨a,ha,b,hb,hd,hm⟩ := diameter_pair hK hp
  have endpoint (z : Euc (n+1)) (hz : z ∈ vertSet (fiber P K p)) : z = a ∨ z = b := by
    obtain ⟨t,ht,ht',he⟩ := fiber_segment_coord P hP ha hb hm hz.1
    rcases ht.eq_or_lt with h|h
    · rw [← h, zero_smul] at he
      exact Or.inl (sub_eq_zero.mp he)
    rcases ht'.eq_or_lt with h'|h'
    · rw [h', one_smul] at he
      exact Or.inr (by simpa using he)
    have heq := hz.2 ha hb ⟨1-t,t,sub_pos.mpr h',h,by ring,coord_segment he⟩
    exact Or.inl heq.symm
  have hdist : dist x y = width P K p := by
    rcases endpoint x hx with rfl|rfl <;> rcases endpoint y hy with rfl|rfl
    · contradiction
    · exact (dist_comm _ _).trans hd
    · exact hd
    · contradiction
  intro h
  obtain ⟨v,hv,w,hw,hwv⟩ :=
    (areCompatible_iff_sub_mem_interior_sub hK hx.1.1 hy.1.1 hne).mp h
  change v - w = x - y at hwv
  have hpw : P (v-w) = 0 := by rw [hwv]; exact fiber_sub_zero hx.1 hy.1
  have hpos : 0 < ‖v-w‖ := by rw [hwv, ← dist_eq_norm]; exact dist_pos.mpr hne
  have hc : Continuous (fun t : ℝ => v + t • (v-w)) := by fun_prop
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, v + t • (v-w) ∈ interior K :=
    (hc.continuousWithinAt.eventually (isOpen_interior.mem_nhds (by simpa using hv)))
  obtain ⟨t, htv, ht⟩ := (he.and (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)).exists
  change 0 < t at ht
  have hf : v + t • (v-w) ∈ fiber P K (P w) := by
    refine ⟨interior_subset htv, ?_⟩
    change P (_ + _) = _
    rw [map_add, map_smul, hpw, smul_zero, add_zero]
    rwa [map_sub, sub_eq_zero] at hpw
  have hcomp : IsCompact (fiber P K (P w)) :=
    hK.isCompact.inter_right (isClosed_singleton.preimage P.continuous_of_finiteDimensional)
  apply hmax
  refine ⟨P w, ⟨w,interior_subset hw,rfl⟩, lt_of_lt_of_le ?_
    (Metric.dist_le_diam_of_mem hcomp.isBounded hf ⟨interior_subset hw,rfl⟩)⟩
  rw [← hdist, dist_eq_norm, ← hwv, dist_eq_norm,
    show v + t • (v-w) - w = (1+t) • (v-w) by rw [add_smul, one_smul]; abel,
    norm_smul, Real.norm_of_nonneg (by positivity)]
  nlinarith

end Projection
