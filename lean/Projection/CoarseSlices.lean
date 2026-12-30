-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.DyadicLayers
public import Projection.FindSlice
public import Projection.BlockPlacement

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r q N k : ℕ} {A : Forms r} {P : Module.End ℝ (Eucl r)}

open scoped InnerProductSpace

private lemma coarse_projection_mem (S : Submodule ℝ (Eucl r))
    (y : Eucl r) : S.starProjection y ∈ S := by
  exact (S.orthogonalProjectionOnto y).property

private lemma coarse_inner_projection (S : Submodule ℝ (Eucl r))
    (y z : Eucl r) (hz : z ∈ S) :
    ⟪z, S.starProjection y⟫ = ⟪z, y⟫ := by
  have h : ⟪z, y - S.starProjection y⟫ = 0 :=
    (S.sub_starProjection_mem_orthogonal y) z hz
  rw [inner_sub_right] at h
  exact (sub_eq_zero.mp h).symm

private lemma coarse_projection_split (V W : Submodule ℝ (Eucl r))
    (hWV : W ≤ V) (y : Eucl r) :
    V.starProjection y =
      W.starProjection y + (V ⊓ Wᗮ).starProjection y := by
  have hw : W.starProjection y ∈ W := coarse_projection_mem W y
  have hpart : V.starProjection y - W.starProjection y ∈ V ⊓ Wᗮ := by
    refine ⟨V.sub_mem (coarse_projection_mem V y) (hWV hw), ?_⟩
    intro z hz
    rw [inner_sub_right, coarse_inner_projection V y z (hWV hz),
      coarse_inner_projection W y z hz, sub_self]
  have heq : V.starProjection y - W.starProjection y =
      (V ⊓ Wᗮ).starProjection y := by
    symm
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact hpart
    · intro z hz
      have hzw : ⟪z, W.starProjection y⟫ = 0 := by
        rw [real_inner_comm]
        exact hz.2 _ hw
      rw [real_inner_comm, inner_sub_right, inner_sub_right,
        coarse_inner_projection V y z hz.1, hzw, sub_zero, sub_self]
  exact (sub_eq_iff_eq_add.mp heq).trans (add_comm _ _)

private lemma coarse_energy_split (V W : Submodule ℝ (Eucl r))
    (hWV : W ≤ V) (y : Eucl r) :
    ‖V.starProjection y‖^2 =
      ‖W.starProjection y‖^2 + ‖(V ⊓ Wᗮ).starProjection y‖^2 := by
  have hm : (V ⊓ Wᗮ).starProjection y ∈ V ⊓ Wᗮ :=
    coarse_projection_mem (V ⊓ Wᗮ) y
  have ho : ⟪W.starProjection y, (V ⊓ Wᗮ).starProjection y⟫ = 0 :=
    hm.2 _ (coarse_projection_mem W y)
  rw [coarse_projection_split V W hWV y, norm_add_sq_real, ho]
  ring

private lemma coarse_not_le_orthogonal (W : Submodule ℝ (Eucl r))
    (hw : 0 < Module.finrank ℝ W) : ¬ W ≤ Wᗮ := by
  intro h
  have hbot : W = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    have hxx : ⟪x, x⟫ = 0 := (h hx) x hx
    have hx0 : x = 0 := inner_self_eq_zero.mp hxx
    rw [hx0]
    exact (⊥ : Submodule ℝ (Eucl r)).zero_mem
  rw [hbot] at hw
  simp at hw

private lemma coarse_slice_zero (V : Submodule ℝ (Eucl r)) (d k : ℕ)
    (hV : Module.finrank ℝ V = 0) :
    ∃ U : Finset (Submodule ℝ (Eucl r)), U.card ≤ k ∧
      (∀ W ∈ U, W ≤ V ∧ 0 < Module.finrank ℝ W ∧ Module.finrank ℝ W ≤ d) ∧
      ∀ y : Eucl r, ‖V.starProjection y‖^2 ≤ ∑ W ∈ U, ‖W.starProjection y‖^2 := by
  have hbot : V = ⊥ := by
    apply le_antisymm
    · have heq : (⊥ : Submodule ℝ (Eucl r)) = V := by
        apply Submodule.eq_of_le_of_finrank_le bot_le
        simp [hV]
      exact heq.ge
    · exact bot_le
  subst V
  refine ⟨∅, by simp, by simp, ?_⟩
  intro y
  have hz : (⊥ : Submodule ℝ (Eucl r)).starProjection y = 0 := by
    simpa using coarse_projection_mem (⊥ : Submodule ℝ (Eucl r)) y
  simp [hz]

theorem coarse_slice (V : Submodule ℝ (Eucl r)) (d : ℕ) (hd : 1 ≤ d)
    (hV : Module.finrank ℝ V ≤ k*d) :
    ∃ U : Finset (Submodule ℝ (Eucl r)), U.card ≤ k ∧
      (∀ W ∈ U, W ≤ V ∧ 0 < Module.finrank ℝ W ∧ Module.finrank ℝ W ≤ d) ∧
      ∀ y : Eucl r, ‖V.starProjection y‖^2 ≤ ∑ W ∈ U, ‖W.starProjection y‖^2 := by
  induction k generalizing V with
  | zero =>
    exact coarse_slice_zero V d 0 (by simpa using hV)
  | succ k ih =>
    by_cases hzero : Module.finrank ℝ V = 0
    · exact coarse_slice_zero V d (k + 1) hzero
    by_cases hsmall : Module.finrank ℝ V ≤ d
    · refine ⟨{V}, by simp, ?_, ?_⟩
      · intro W hW
        obtain rfl := Finset.mem_singleton.mp hW
        exact ⟨le_rfl, Nat.pos_of_ne_zero hzero, hsmall⟩
      · intro y
        simp
    have htop : Module.finrank ℝ ↥(⊤ : Submodule ℝ (Eucl r)) = r := by
      simp [Eucl]
    have hfind : d + (r - Module.finrank ℝ ↥(⊤ : Submodule ℝ (Eucl r))) ≤
        Module.finrank ℝ V := by
      rw [htop, Nat.sub_self, Nat.add_zero]
      omega
    obtain ⟨W, hWV, _, hdim, hrem⟩ := find_slice V ⊤ (d := d) hfind
    rw [Nat.succ_mul] at hV
    have hbound : Module.finrank ℝ ↥(V ⊓ Wᗮ) ≤ k * d := by
      omega
    obtain ⟨U, hcard, hspaces, henergy⟩ := ih (V ⊓ Wᗮ) hbound
    have hwpos : 0 < Module.finrank ℝ W := by omega
    have hfresh : W ∉ U := by
      intro hW
      exact coarse_not_le_orthogonal W hwpos ((hspaces W hW).1.trans inf_le_right)
    refine ⟨insert W U, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hfresh]
      exact Nat.succ_le_succ hcard
    · intro Z hZ
      rcases Finset.mem_insert.mp hZ with rfl | hZU
      · exact ⟨hWV, hwpos, hdim.le⟩
      · obtain ⟨hsub, hpos, hle⟩ := hspaces Z hZU
        exact ⟨hsub.trans inf_le_left, hpos, hle⟩
    · intro y
      rw [Finset.sum_insert hfresh, coarse_energy_split V W hWV y]
      exact add_le_add (le_refl _) (henergy y)

end Projection
