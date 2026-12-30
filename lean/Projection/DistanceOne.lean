-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Sandwich

@[expose] public section
noncomputable section

open Set Filter MeasureTheory HadwigerChromatic
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open Metric
variable {d : ℕ} {K : Set (Euc d)}

private theorem box_surj (hball : closedBall (0 : Euc d) 1 ⊆ K)
    {A : Euc d →L[ℝ] Euc d} {a : Euc d} (hin : K ⊆ (fun x => A x + a) '' unitCube d) :
    Function.Surjective A := by
  have unit (y : Euc d) (hy : ‖y‖ ≤ 1) : ∃ v, A v = y := by
    obtain ⟨z,_,hz⟩ := hin (hball (mem_closedBall_self zero_le_one))
    obtain ⟨x,_,hx⟩ := hin (hball (show y ∈ closedBall 0 1 by simpa using hy))
    change A x + a = y at hx
    change A z + a = 0 at hz
    exact ⟨x-z, by rw [map_sub, ← add_sub_add_right_eq_sub (A x) (A z) a, hx, hz, sub_zero]⟩
  intro y
  by_cases he : y = 0
  · exact ⟨0, by simp [he]⟩
  obtain ⟨v,hv⟩ := unit (‖y‖⁻¹ • y) (by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr he)])
  exact ⟨‖y‖ • v, by rw [map_smul,hv,smul_inv_smul₀ (norm_ne_zero_iff.mpr he)]⟩

private theorem box_limit (hK : IsConvexBody K) (hball : closedBall (0 : Euc d) 1 ⊆ K)
    {A : ℕ → Euc d →L[ℝ] Euc d} {a b : ℕ → Euc d} {t : ℕ → ℝ}
    (h : ∀ k, Sandwich K (unitCube d) (t k) (A k) (a k) (b k))
    {B : Euc d →L[ℝ] Euc d} {u w : Euc d}
    (hA : Tendsto A atTop (𝓝 B)) (ha : Tendsto a atTop (𝓝 u))
    (hb : Tendsto b atTop (𝓝 w)) (ht : Tendsto t atTop (𝓝 1)) :
    IsParallelotope K := by
  have eval : Continuous (fun p : (Euc d →L[ℝ] Euc d) × Euc d => p.1 p.2) := by fun_prop
  have hin : K ⊆ (fun x => B x + u) '' unitCube d := by
    intro z hz
    choose x hx he using fun k => (h k).2.2.1 hz
    obtain ⟨q,hq,φ,hφ,hxq⟩ := (witness_unitCube_isConvexBody d).1.isCompact.tendsto_subseq hx
    have hφ' := hφ.tendsto_atTop
    have ht₁ := ((eval.tendsto (B,q)).comp ((hA.comp hφ').prodMk_nhds hxq)).add (ha.comp hφ')
    have ht₂ : Tendsto (fun k => A (φ k) (x (φ k)) + a (φ k)) atTop (𝓝 z) := by
      have eq : (fun k => A (φ k) (x (φ k)) + a (φ k)) = fun _ => z := funext (fun k => he (φ k))
      rw [eq]
      exact tendsto_const_nhds
    exact ⟨q,hq,tendsto_nhds_unique ht₁ ht₂⟩
  have hout (x : Euc d) (hx : x ∈ unitCube d) : B x + u - w ∈ K := by
    choose z hz he using fun k => (h k).2.2.2 x hx
    obtain ⟨q,hq,φ,hφ,hzq⟩ := hK.isCompact.tendsto_subseq hz
    have hφ' := hφ.tendsto_atTop
    have ht₁ := (((eval.tendsto (B,x)).comp ((hA.comp hφ').prodMk_nhds (tendsto_const_nhds (x := x)))).add
      (ha.comp hφ')).sub (hb.comp hφ')
    have ht₂ : Tendsto (fun k => A (φ k) x + a (φ k) - b (φ k)) atTop (𝓝 q) := by
      have h' := (ht.comp hφ').smul hzq
      rw [one_smul] at h'
      exact h'.congr (fun k => by simp only [Function.comp_apply, he, add_sub_cancel_right])
    have heq : B x + u - w = q := tendsto_nhds_unique ht₁ ht₂
    rwa [heq]
  have hw : w = 0 := by
    obtain ⟨x,hx,hmin⟩ := hK.isCompact.exists_isMinOn hK.nonempty
      (show Continuous (fun z => inner ℝ w z) from continuous_const.inner continuous_id).continuousOn
    obtain ⟨y,hy,he⟩ := hin hx
    have hm : inner ℝ w x ≤ inner ℝ w (B y + u - w) := hmin (hout y hy)
    change B y + u = x at he
    rw [he, inner_sub_right, real_inner_self_eq_norm_sq] at hm
    exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖w‖])
  have hsur := box_surj hball hin
  let e := LinearEquiv.ofBijective B.toLinearMap
    ⟨LinearMap.injective_iff_surjective.mpr hsur, hsur⟩
  let f := e.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ (Euc d) u)
  have hf (x : Euc d) : f x = B x + u := by
    change u + B x = _
    exact add_comm _ _
  refine ⟨f, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [hf]
    simpa [hw] using hout x hx
  · intro y hy
    obtain ⟨x,hx,he⟩ := hin hy
    exact ⟨x,hx,(hf x).trans he⟩

/-- Distance one from a cube forces an affine cube. The normalization
hypothesis is available for every member of the sequence in Section 6. -/
theorem box_of_bm_one (hK : IsConvexBody K) (hball : closedBall (0 : Euc d) 1 ⊆ K)
    (h : bm K (unitCube d) = 1) : IsParallelotope K := by
  have hne : (factors K (unitCube d)).Nonempty := by
    by_contra! hn
    rw [bm, hn, Real.sInf_empty] at h
    norm_num at h
  let ε (k : ℕ) := 1 / ((k:ℝ)+1)
  have choose_sandwich (k : ℕ) : ∃ t A a b, Sandwich K (unitCube d) t A a b ∧ t < 1 + ε k := by
    have hlt : sInf (factors K (unitCube d)) < 1 + ε k :=
      h.trans_lt (lt_add_of_pos_right _ (by dsimp [ε]; positivity))
    obtain ⟨t,⟨A,a,b,hs⟩,ht⟩ := exists_lt_of_csInf_lt hne hlt
    exact ⟨t,A,a,b,hs,ht⟩
  choose t A a b hs ht using choose_sandwich
  have htend : Tendsto t atTop (𝓝 1) := by
    have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := (1:ℝ))).add he)
      (fun k => (hs k).1) (fun k => (ht k).le)
  obtain ⟨R,hR⟩ := hK.isCompact.isBounded.exists_norm_le
  have hbd (k) : ‖A k‖ ≤ 8*R ∧ ‖a k‖ ≤ 4*R ∧ ‖b k‖ ≤ 2*R := by
    have he : ε k ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
    exact bounded_comparisons hR (hball (mem_closedBall_self zero_le_one))
      (hs k) (by linarith [ht k])
  have hc := (isCompact_closedBall (0 : Euc d →L[ℝ] Euc d) (8*R)).prod
    ((isCompact_closedBall (0 : Euc d) (4*R)).prod (isCompact_closedBall (0 : Euc d) (2*R)))
  obtain ⟨⟨B,u,w⟩,_,φ,hφ,hlim⟩ := hc.tendsto_subseq
    (x := fun k => (A k,a k,b k)) (by intro k; simpa using hbd k)
  have h₁ : Tendsto (fun k => A (φ k)) atTop (𝓝 B) :=
    (continuous_fst.tendsto (B,u,w)).comp hlim
  have h₂ : Tendsto (fun k => a (φ k)) atTop (𝓝 u) :=
    ((continuous_fst.comp continuous_snd).tendsto (B,u,w)).comp hlim
  have h₃ : Tendsto (fun k => b (φ k)) atTop (𝓝 w) :=
    ((continuous_snd.comp continuous_snd).tendsto (B,u,w)).comp hlim
  exact box_limit hK hball (fun k => hs (φ k)) h₁ h₂ h₃ (htend.comp hφ.tendsto_atTop)

end Projection
