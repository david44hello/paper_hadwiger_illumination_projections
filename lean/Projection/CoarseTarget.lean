-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.LayerFrame
public import Projection.CoarseSlices

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r s N : ℕ} {A : Forms r}

theorem LayerFrame.coarse (L : LayerFrame A N) (hs : s < N) (hr : 2^s ≤ r) :
    ∃ U : Finset (Eucl r), U.card ≤ 768 * 3^(2^s) ∧
      (∀ x ∈ U, Feasible A (2^s) x) ∧ CoarseControl (L.E s) U := by
  obtain ⟨Z,hZ,hsub,henergy⟩ := coarse_slice (L.E s) (2^s) (Nat.succ_le_of_lt (by positivity)) (L.dims s hs).2
  choose! D hD using fun W hW => mesh_space W (hsub W hW).2.1 (by decide : 1 ≤ 1)
  let f := fun x : Eucl r => unitScale 0 • x
  let U := Z.biUnion (fun W => (D W).image f)
  have hmem (W) (hW : W ∈ Z) (x) (hx : x ∈ D W) : f x ∈ U :=
    Finset.mem_biUnion.mpr ⟨W,hW, Finset.mem_image_of_mem f hx⟩
  refine ⟨U,?_,?_,?_⟩
  · apply le_trans Finset.card_biUnion_le
    calc
      _ ≤ ∑ _ ∈ Z, (3:ℕ)^(2^s) := by
        apply Finset.sum_le_sum
        intro W hW
        exact Finset.card_image_le.trans ((hD W hW).2.1.trans
          (Nat.pow_le_pow_right (by decide) (hsub W hW).2.2))
      _ = Z.card * 3^(2^s) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hZ
  · intro x hx
    obtain ⟨W,hW,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
    have hm : d ∈ L.E s := (hsub W hW).1 ((hD W hW).2.2.1 _ hd).1
    have hp := L.band le_rfl hs hm
    rw [Nat.sub_self] at hp
    have hf := block_feasible hr (L.axes s hs).2.2 (L.axes s hs).1
      (WithLp.toLp 2 (fun _ : Fin 1 => (1:ℝ))) (by
        rw [EuclideanSpace.norm_eq]; simp)
      (fun _ => d) (fun _ => ((hD W hW).2.2.1 _ hd).2)
      (by intro i j hij; exact (hij (Subsingleton.elim i j)).elim)
      (by intro i; fin_cases i; exact hp)
    simpa [blockVector,f] using hf
  · intro y H hH hy
    refine le_trans (henergy y) ?_
    calc
      _ ≤ ∑ _ ∈ Z, 16 * H^2 := by
        apply Finset.sum_le_sum
        intro W hW
        obtain ⟨d,hd,hg⟩ := mesh_hits (hD W hW) le_rfl y
        have hl := hy _ (hmem W hW d hd)
        change ⟪y, unitScale 0 • d⟫ ≤ H at hl
        have hc : unitScale 0 = 1/2 := by
          norm_num [unitScale,decay,show (1:ℝ)+3=2^2 by norm_num]
        rw [inner_smul_right,hc] at hl
        norm_num at hg
        have hbound : ‖W.starProjection y‖ ≤ 4*H := by linarith
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) hbound 2]
      _ = (Z.card:ℝ) * (16 * H^2) := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := by
        have hz : (Z.card:ℝ) ≤ 768 := by exact_mod_cast hZ
        nlinarith [mul_le_mul_of_nonneg_right hz (sq_nonneg H)]

end Projection
