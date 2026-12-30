-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Frames

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic
variable {n r k : ℕ}
theorem replace_pair {D : Finset (Eucl r)} {γ ε : ℝ} (hD : FrameSet D k γ)
    {x u v : Eucl r} (hx : x ∈ D) (hx' : -x ∈ D)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hε : 0 < ε) (hu' : ‖u-x‖ < ε) (hv' : ‖v-(-x)‖ < ε) :
    ∃ S : Finset (Eucl r), S.card ≤ k ∧ u ∈ S ∧ v ∈ S ∧
      (∀ d ∈ S, ‖d‖ = 1) ∧ Supports (S : Set (Eucl r)) (γ-ε) := by
  obtain ⟨_, hcard, hunit, _, hsupp⟩ := hD
  have hne : -x ≠ x := by
    intro heq
    have hi : ⟪x, -x⟫ = ⟪x, x⟫ :=
      congrArg (fun z : Eucl r => ⟪x, z⟫) heq
    rw [inner_neg_right, real_inner_self_eq_norm_sq, hunit x hx] at hi
    norm_num at hi
  have hneg : -x ∈ D.erase x := Finset.mem_erase.mpr ⟨hne, hx'⟩
  let T := (D.erase x).erase (-x)
  have ht : T.card + 1 = (D.erase x).card :=
    Finset.card_erase_add_one hneg
  refine ⟨insert u (insert v T), ?_, by simp, by simp, ?_, ?_⟩
  · calc
      (insert u (insert v T)).card ≤ (insert v T).card + 1 :=
        Finset.card_insert_le _ _
      _ ≤ T.card + 1 + 1 :=
        Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ = D.card := by rw [ht, Finset.card_erase_add_one hx]
      _ ≤ k := hcard
  · intro d hd
    simp only [Finset.mem_insert, T, Finset.mem_erase] at hd
    rcases hd with rfl | rfl | ⟨_, _, hd⟩
    · exact hu
    · exact hv
    · exact hunit d hd
  · intro y hy
    obtain ⟨d, hd, hdy⟩ := hsupp y hy
    change d ∈ D at hd
    have perturb (w : Eucl r) (hw : ‖w - d‖ < ε) :
        γ - ε ≤ ⟪y, w⟫ := by
      have hb := abs_real_inner_le_norm y (w - d)
      rw [hy, one_mul, inner_sub_right] at hb
      have hl := (abs_le.mp hb).1
      linarith only [hl, hw, hdy]
    by_cases hdx : d = x
    · subst d
      exact ⟨u, by simp, perturb u hu'⟩
    by_cases hdn : d = -x
    · subst d
      exact ⟨v, by simp, perturb v hv'⟩
    refine ⟨d, ?_, (sub_le_self γ hε.le).trans hdy⟩
    change d ∈ insert u (insert v T)
    simp [T, hdx, hdn, hd]

end Projection
