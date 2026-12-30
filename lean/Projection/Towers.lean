-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerChromatic.Defs

public import Projection.CoreTower
public import Projection.TwoLists

@[expose] public section
noncomputable section

open Set Filter MeasureTheory HadwigerChromatic
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private theorem vertex_positive {n : ℕ} {B : Set (Euc n)}
    (hc : IsConvexBody B) (hp : IsPolytope B) : (0 : ℤ) < (vertSet B).ncard := by
  have hne : (vertSet B).Nonempty := by
    by_contra! h
    have hn := hc.nonempty
    have heq : B.extremePoints ℝ = ∅ := h
    rw [← hp.convexHull_extremePoints, heq, convexHull_empty] at hn
    exact not_nonempty_empty hn
  have h : 0 < (vertSet B).ncard := (Set.ncard_pos hp.extremePoints_finite).mpr hne
  exact_mod_cast h

theorem preserve_slack {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    {Q : Set (Euc (n+r))} {B : Set (Euc n)} {A : Set (Euc r)}
    (hf : IsNormalFanComposition Q B A) {a b : ℕ}
    (ha : HasTwoListBaseCover A a) (hb : HasTwoListBaseCover B b)
    (hA : 0 ≤ slack A a) (hB : 0 ≤ slack B b) :
    let e := (vertSet A).ncard * b + (vertSet B).ncard * a
    HasTwoListBaseCover Q e ∧ 0 ≤ slack Q e ∧
      (0 < slack A a ∨ 0 < slack B b → 0 < slack Q e) := by
  obtain ⟨_, hl, he⟩ := composition hn hr hf ha hb
  have hvB := vertex_positive hf.2.2.1 hf.2.2.2.1
  have hvA := vertex_positive hf.2.2.2.2.1 hf.2.2.2.2.2.1
  have h₁ : 0 ≤ (2 : ℤ)^n - (vertSet B).ncard := by unfold slack at hB; omega
  have h₂ : 0 ≤ (2 : ℤ)^r - (vertSet A).ncard := by unfold slack at hA; omega
  have h₃ := mul_nonneg (mul_nonneg (by norm_num : (0 : ℤ) ≤ 2) h₂) h₁
  have h₄ := mul_nonneg hvA.le hB
  have h₅ := mul_nonneg hvB.le hA
  dsimp only at he ⊢
  rw [he]
  refine ⟨hl, add_nonneg (add_nonneg h₄ h₅) h₃, fun h => ?_⟩
  rcases h with h | h
  · exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos h₄ (mul_pos hvB h)) h₃
  · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos hvA h) h₅) h₃

theorem binary_cube_factor {n : ℕ} {B : Set (Euc n)} (h : IsBinaryCubeTower B) :
    ∃ b, Tower B b (0 < slack B b) := by
  obtain ⟨b, hb, he⟩ := ThreeDim.thm_closed_cap_part_d h
  refine ⟨b,.lists hb ?_⟩
  unfold slack
  zify at he
  omega

theorem Tower.cover {n b : ℕ} {B : Set (Euc n)} {x : Prop} (h : Tower B b x) :
    HasTwoListBaseCover B b ∧ 0 ≤ slack B b ∧ (x → 0 < slack B b) := by
  induction h with
  | lists hl h => exact ⟨hl, h, id⟩
  | graph hn hc hp T color h hb =>
    refine ⟨bipartite_deletion_lists hn hc hp T color h, ?_, id⟩
    unfold slack
    zify at hb
    omega
  | compose hn hr hf _ _ ihB ihA =>
    obtain ⟨hl, h₀, h₁⟩ := preserve_slack hn hr hf ihA.1 ihB.1 ihA.2.1 ihB.2.1
    exact ⟨hl, h₀, fun h => h₁ (h.symm.imp ihA.2.2 ihB.2.2)⟩

theorem tower_estimate {n : ℕ} (P : Euc (n+1) →ₗ[ℝ] Euc n) (hP : Function.Surjective P)
    {K : Set (Euc (n+1))} (hK : IsConvexBody K)
    (hp : IsPolytope (P '' K)) {b : ℕ} {x : Prop} (ht : Tower (P '' K) b x) :
    (illuminationNumber K : ℤ) + ((shortCount P K + 1) / 2 : ℕ) ≤
        2 * (2 : ℤ)^n - slack (P '' K) b ∧
      (x → illuminationNumber K < 2^(n+1)) := by
  obtain ⟨hl,_,hs⟩ := ht.cover
  have hi := lift_two_lists P hP hK hp hl
  unfold slack at *
  zify at hi
  refine ⟨by omega, fun hx => ?_⟩
  have := hs hx
  rw [pow_succ]
  zify
  omega

end Projection
