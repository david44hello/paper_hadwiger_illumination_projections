-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Frames
public import Projection.BlockSum
public import Projection.BlockEmbed
public import Projection.BlockPacking

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic
variable {r n h k : ℕ}

theorem free_block (A : Forms r) (e : OrthonormalBasis (Fin r) ℝ (Eucl r))
    (he : ∀ i j, i < j → A (e i) j = 0) (hk : h+k ≤ r) (hk' : 0 < k) :
    ∃ S : Finset (Eucl r), S.card ≤ 2*3^k ∧ (∀ d ∈ S, ‖d‖ = 1) ∧
      (∀ d ∈ S, -d ∈ S) ∧
      ∀ y : Eucl r, ∃ d ∈ S, 0 ≤ ⟪y,d⟫ ∧
        energy e (h+k) y ≤ energy e h y + 4 * ⟪y,d⟫^2 := by
  obtain ⟨U, hcard, hnet⟩ := packed_net (k := k) hk'
  let D : Finset (Eucl r) := U.image (embedBlock e hk)
  let N : Finset (Eucl r) := D.image (fun d => -d)
  let S : Finset (Eucl r) := D ∪ N
  have hDcard : D.card ≤ 3^k := by
    exact le_trans Finset.card_image_le hcard
  have hNcard : N.card ≤ 3^k := by
    exact le_trans Finset.card_image_le hDcard
  have hDunit : ∀ d ∈ D, ‖d‖ = 1 := by
    intro d hd
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
    exact (embed_unit A e he hk x (hnet.1 x hx)).1
  have hsymm : ∀ d ∈ S, -d ∈ S := by
    intro d hd
    rcases Finset.mem_union.mp hd with hd | hd
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨d, hd, rfl⟩))
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hd
      apply Finset.mem_union.mpr
      left
      simpa only [neg_neg] using hu
  refine ⟨S, ?_, ?_, hsymm, ?_⟩
  · calc
      S.card ≤ D.card + N.card := Finset.card_union_le D N
      _ ≤ 3^k + 3^k := Nat.add_le_add hDcard hNcard
      _ = 2*3^k := (two_mul _).symm
  · intro d hd
    rcases Finset.mem_union.mp hd with hd | hd
    · exact hDunit d hd
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hd
      simpa only [norm_neg] using hDunit u hu
  · intro y
    let z : Eucl k := WithLp.toLp 2 (fun i => ⟪y, e (ReverseIndex hk i)⟫)
    obtain ⟨hsum, hinner⟩ := block_sum e hk y
    obtain ⟨x, hx, hbound⟩ := hnet.2 z
    let d := embedBlock e hk x
    have hd : d ∈ S := by
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
    have henergy :
        energy e (h+k) y ≤ energy e h y + 4 * ⟪y,d⟫^2 := by
      change energy e (h+k) y ≤ energy e h y + 4 * ⟪y,embedBlock e hk x⟫^2
      rw [hsum, hinner x]
      exact add_le_add (le_refl _) hbound
    rcases le_total 0 ⟪y,d⟫ with hpos | hneg
    · exact ⟨d, hd, hpos, henergy⟩
    · refine ⟨-d, hsymm d hd, ?_, ?_⟩
      · rw [inner_neg_right]
        exact neg_nonneg.mpr hneg
      · rw [inner_neg_right]
        simpa only [pow_two, neg_mul_neg] using henergy

end Projection
