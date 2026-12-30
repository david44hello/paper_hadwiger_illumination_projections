-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.MeanProject

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r h : ℕ} {A : Forms r} {e : OrthonormalBasis (Fin r) ℝ (Eucl r)} {w : Fin r → ℝ}

private lemma cutProject_inner_self (A : Forms r) (s : Finset (Fin r))
    (x : Eucl r) :
    ⟪cutProject A s x, x⟫ = ‖cutProject A s x‖ ^ 2 := by
  let K := cutPlane A s
  change ⟪K.starProjection x, x⟫ = ‖K.starProjection x‖ ^ 2
  have hm : K.starProjection x ∈ K := by
    change cutAxes A s (cutProject A s x)
    exact (good_project A x s.card s
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, rfl⟩)).1
  have hz : ⟪K.starProjection x, x - K.starProjection x⟫ = 0 := by
    rw [real_inner_comm]
    apply Submodule.starProjection_inner_eq_zero
    exact hm
  rw [inner_sub_right, sub_eq_zero] at hz
  exact hz.trans (real_inner_self_eq_norm_sq _)

private lemma avgProject_symmetric (A : Forms r) (h : ℕ) :
    (avgProject A h).IsSymmetric := by
  intro x y
  rw [avg_apply, avg_apply]
  simp only [sampleMean, real_inner_smul_left, inner_smul_right,
    sum_inner, inner_sum]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro s _
  change ⟪(cutPlane A s).starProjection x, y⟫ =
    ⟪x, (cutPlane A s).starProjection y⟫
  rw [Submodule.inner_starProjection_left_eq_right]

private lemma avgProject_inner_bounds (A : Forms r) (h : ℕ) (hh : h ≤ r)
    (x : Eucl r) :
    0 ≤ ⟪avgProject A h x, x⟫ ∧ ⟪avgProject A h x, x⟫ ≤ ‖x‖ ^ 2 := by
  let F := Finset.powersetCard h (Finset.univ : Finset (Fin r))
  have hcard : 0 < F.card := by
    simpa only [F, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin] using Nat.choose_pos hh
  have hc : 0 < (F.card : ℝ) := by
    exact_mod_cast hcard
  have havg : ⟪avgProject A h x, x⟫ =
      (F.card : ℝ)⁻¹ * ∑ s ∈ F, ‖cutProject A s x‖ ^ 2 := by
    rw [avg_apply]
    change ⟪(F.card : ℝ)⁻¹ • (∑ s ∈ F, cutProject A s x), x⟫ = _
    rw [real_inner_smul_left, sum_inner]
    exact congrArg (fun t : ℝ => (F.card : ℝ)⁻¹ * t)
      (Finset.sum_congr rfl fun s _ => cutProject_inner_self A s x)
  rw [havg]
  constructor
  · exact mul_nonneg (inv_nonneg.mpr hc.le)
      (Finset.sum_nonneg fun s _ => sq_nonneg _)
  · calc
      (F.card : ℝ)⁻¹ * ∑ s ∈ F, ‖cutProject A s x‖ ^ 2
          ≤ (F.card : ℝ)⁻¹ * ∑ _s ∈ F, ‖x‖ ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hc.le)
            refine Finset.sum_le_sum ?_
            intro s _
            have hn : ‖cutProject A s x‖ ≤ ‖x‖ := by
              change ‖(cutPlane A s).starProjection x‖ ≤ ‖x‖
              apply Submodule.norm_starProjection_apply_le
            exact pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ = ‖x‖ ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hc.ne', one_mul]

theorem loss_positive (A : Forms r) (h : ℕ) (hh : h ≤ r) :
    (loss A h).IsSymmetric ∧
      ∀ x : Eucl r, 0 ≤ ⟪loss A h x,x⟫ ∧ ⟪loss A h x,x⟫ ≤ ‖x‖^2 := by
  constructor
  · intro x y
    change ⟪x - avgProject A h x, y⟫ = ⟪x, y - avgProject A h y⟫
    rw [inner_sub_left, inner_sub_right, avgProject_symmetric A h x y]
  · intro x
    obtain ⟨hlo, hhi⟩ := avgProject_inner_bounds A h hh x
    change 0 ≤ ⟪x - avgProject A h x, x⟫ ∧
      ⟪x - avgProject A h x, x⟫ ≤ ‖x‖ ^ 2
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
    exact ⟨sub_nonneg.mpr hhi, sub_le_self _ hlo⟩

end Projection
