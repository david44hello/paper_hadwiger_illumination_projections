-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Planar

@[expose] public section
noncomputable section

open Set Filter MeasureTheory HadwigerChromatic
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {n : ℕ} {P : Euc (n+2) →ₗ[ℝ] Euc n}
variable {K : Set (Euc (n+2))} {p : Euc n}

private theorem full_in_coordinates (ι : Euc 2 ≃ₗᵢ[ℝ] LinearMap.ker P)
    (hfull : HasFullFiber P K p) :
    ∃ z₀ ∈ fiber P K p, IsConvexBody (ι ⁻¹' fiberInKer P K z₀) := by
  obtain ⟨z₀,hz₀,hb⟩ := hfull
  refine ⟨z₀,hz₀,?_⟩
  have he : ι ⁻¹' fiberInKer P K z₀ = ι.symm.toLinearEquiv.toAffineEquiv '' fiberInKer P K z₀ := by
    ext x
    constructor
    · intro hx
      exact ⟨ι x,hx,ι.symm_apply_apply x⟩
    · rintro ⟨y,hy,rfl⟩
      change ι (ι.symm y) ∈ fiberInKer P K z₀
      rwa [ι.apply_symm_apply]
  rw [he]
  exact hb.affine_image _

theorem planar_local (ι : Euc 2 ≃ₗᵢ[ℝ] LinearMap.ker P)
    (hfull : HasFullFiber P K p) {β : ℝ} (hb : 0 ≤ β) (hβ : β < Real.pi/4) :
    HasLocalList P ι K p β 4 := by
  obtain ⟨z₀,hz₀,hbody⟩ := full_in_coordinates ι hfull
  obtain ⟨L, ⟨hc,hu,hl⟩,hne,hg⟩ := planar_list hbody hb hβ
  have hrel := local_from_cells P ι hz₀ rfl hbody hne hu hl
  exact ⟨L, ∅, hu, fun z hz => Or.inr (hrel z hz), by simpa using hc, hne, hg⟩

theorem full_plane_forced (ι : Euc 2 ≃ₗᵢ[ℝ] LinearMap.ker P)
    (hK : IsConvexBody K) (hfull : HasFullFiber P K p)
    (h : 4 ≤ minLights K (fiber P K p)) : IsBoxFiber P ι K p := by
  obtain ⟨z₀,hz₀,hbody⟩ := full_in_coordinates ι hfull
  refine ⟨z₀,hz₀,?_⟩
  by_contra hnot
  obtain ⟨u,v,w,hu,hv,hw,hl⟩ := (levi_planar_illumination hbody).2.2 hnot
  let L : Finset (Euc 2) := {u,v,w}
  have hne : L.Nonempty := ⟨u, by simp [L]⟩
  have hunit : ∀ d ∈ L, ‖d‖ = 1 := by
    simp only [L, Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl|rfl|rfl) <;> assumption
  have hle := finite_tilt P ι hK (p := p) ⟨z₀,hz₀.1,hz₀.2⟩
    (local_from_cells P ι hz₀ rfl hbody hne hunit hl)
  have hcard : L.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (by simp)))
  omega

/-- Under uniform normal spread strictly below a right angle and
full-dimensional planar vertex fibers, every base has the 4v bound. -/
theorem planar_full (hn : 1 ≤ n) (hP : Function.Surjective P)
    (hK : IsConvexBody K) (hB : IsConvexBody (P '' K)) (hpoly : IsPolytope (P '' K))
    (hf : ∀ p ∈ vertSet (P '' K), HasFullFiber P K p)
    {β : ℝ} (hb : 0 ≤ β) (hu : β < Real.pi/4)
    (hcap : ∀ z ∈ K.extremePoints ℝ, P z ∉ vertSet (P '' K) → HasCapRadiusBound P K z β) :
    illuminationNumber K ≤ 4 * (vertSet (P '' K)).ncard ∧
    (illuminationNumber K = 4 * (vertSet (P '' K)).ncard →
      IsAffineProductWithBox (r := 2) K (P '' K)) ∧
    ((vertSet (P '' K)).ncard ≤ 2^n → Sharp K) := by
  obtain ⟨ι⟩ := ker_frame P hP
  have hhu : β < Real.pi/2 := by linarith [Real.pi_pos]
  have hfin : (vertSet (P '' K)).Finite := hpoly.extremePoints_finite
  let V := hfin.toFinset
  have hV : (V : Set (Euc n)) = vertSet (P '' K) := hfin.coe_toFinset
  have he (S : Finset (Euc n)) (hs : S ⊆ V) (hh : Hits P K S) :
      illuminationNumber K ≤ ∑ p ∈ V, if p ∈ S then 4 else minLights K (fiber P K p) :=
    cap_budget hn (by decide) P hP ι hK hB hpoly hV hb hhu hcap (fun _ => 4) hs hh
      fun p hp => planar_local ι (hf p (hfin.mem_toFinset.mp (hs hp))) hb hu
  have hsum : (∑ _p ∈ V, (4:ℕ)) = 4 * (vertSet (P '' K)).ncard := by
    rw [← hV, Set.ncard_coe_finset]; simp [Nat.mul_comm]
  have hhit : Hits P K V := by
    intro x hx hv
    obtain ⟨q,hq,hxq⟩ := hit_erase hB hpoly hV 0 x hx hv
    exact ⟨q, (Finset.mem_erase.mp hq).2, hxq⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← hsum]
    refine (he V (Finset.Subset.refl _) hhit).trans ?_
    apply Finset.sum_le_sum
    intro p hp
    simp [hp]
  · intro heq
    have hall (p : Euc n) (hp : p ∈ vertSet (P '' K)) : 4 ≤ minLights K (fiber P K p) := by
      have hp' := hfin.mem_toFinset.mpr hp
      have h := he _ (Finset.erase_subset p V) (hit_erase hB hpoly hV p)
      rw [heq, ← hsum] at h
      by_contra! ht
      apply h.not_gt
      apply Finset.sum_lt_sum
      · intro q hq
        by_cases hqp : q = p
        · subst q; simpa using ht.le
        · simp [hq,hqp]
      · exact ⟨p,hp',by simpa using ht⟩
    have hbox := fun p hp => full_plane_forced ι hK (hf p hp) (hall p hp)
    exact product_rigidity hn (by decide) P hP ι hK hB hpoly hbox
      fun p hp _ hx _ hy hne hc => (hall p hp).not_gt (box_saving P ι hK (hbox p hp) hx hy hne hc)
  · intro hv
    exact budget_rigidity hn (by decide) P hP ι hK hB hpoly hv hb hhu hcap
      (fun p hp => planar_local ι (hf p hp) hb hu)
      (fun p hp => full_plane_forced ι hK (hf p hp))

end Projection
