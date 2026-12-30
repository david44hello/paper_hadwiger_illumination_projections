-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Orthant
public import HadwigerChromatic.Core.FiberTilt

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic

private lemma neg_triple (a b c : ℝ) :
    -(WithLp.toLp 2 ![a, b, c] : Euc 3) =
      WithLp.toLp 2 ![-a, -b, -c] := by
  ext i
  fin_cases i <;> rfl

private def hexEquator (k : Fin 6) : Euc 3 :=
  WithLp.toLp 2 ![Real.cos ((k : ℝ) * Real.pi / 3),
    Real.sin ((k : ℝ) * Real.pi / 3), 0]

private lemma hexEquator_step (k j : Fin 6) (h : j.val = k.val + 3) :
    hexEquator j = -hexEquator k := by
  have hang : (j : ℝ) * Real.pi / 3 =
      (k : ℝ) * Real.pi / 3 + Real.pi := by
    change (j.val : ℝ) * Real.pi / 3 =
      (k.val : ℝ) * Real.pi / 3 + Real.pi
    rw [h, Nat.cast_add]
    norm_num <;> ring
  unfold hexEquator
  rw [hang, Real.cos_add_pi, Real.sin_add_pi, neg_triple, neg_zero]

private lemma hexEquator_opposite (k : Fin 6) :
    ∃ j : Fin 6, hexEquator j = -hexEquator k := by
  by_cases hk : k.val < 3
  · let j : Fin 6 := ⟨k.val + 3, by omega⟩
    exact ⟨j, hexEquator_step k j rfl⟩
  · let j : Fin 6 := ⟨k.val - 3, by omega⟩
    have hkj : hexEquator k = -hexEquator j := by
      apply hexEquator_step
      change k.val = k.val - 3 + 3
      omega
    exact ⟨j, by rw [hkj, neg_neg]⟩

private lemma regHexBipyramid_neg_mem {u : Euc 3}
    (hu : u ∈ regHexBipyramid) : -u ∈ regHexBipyramid := by
  simp only [regHexBipyramid, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hu ⊢
  rcases hu with (rfl | rfl) | ⟨k, rfl⟩
  · left
    right
    rw [neg_triple, neg_zero]
  · left
    left
    rw [neg_triple, neg_zero, neg_neg]
  · right
    exact hexEquator_opposite k

private lemma regHexBipyramid_image_neg_mem
    (U : Euc 3 ≃ₗᵢ[ℝ] Euc 3) {u : Euc 3}
    (hu : u ∈ regHexBipyramid.image U) :
    -u ∈ regHexBipyramid.image U := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
  exact Finset.mem_image.mpr ⟨-x, regHexBipyramid_neg_mem hx, map_neg U x⟩

private lemma sign_opposite_of_neg {r : ℕ} {A : Forms r}
    {s t : Sign r} {u : Eucl r}
    (hs : InCell A s u) (ht : InCell A t (-u)) :
    t = opposite s := by
  funext i
  have hsi := hs.2 i
  have hti := ht.2 i
  rw [map_neg, Pi.neg_apply] at hti
  unfold opposite
  cases h₁ : s i <;> cases h₂ : t i <;>
    simp [h₁, h₂] at hsi hti ⊢ <;> linarith

theorem hex_opposite {v : Sign 3 → Eucl 3} {A : Forms 3}
    (hv : ∀ s, InCell A s (v s)) (U : Euc 3 ≃ₗᵢ[ℝ] Euc 3)
    (he : transversalSet v = regHexBipyramid.image U) :
    Transversal true A v := by
  refine ⟨hv, fun _ s => ?_⟩
  have hs : v s ∈ regHexBipyramid.image U := by
    rw [← he]
    unfold transversalSet
    exact Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩
  have hneg : -v s ∈ transversalSet v := by
    rw [he]
    exact regHexBipyramid_image_neg_mem U hs
  unfold transversalSet at hneg
  obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hneg
  have hcell : InCell A t (-v s) := by
    rw [← ht]
    exact hv t
  have hop : t = opposite s := sign_opposite_of_neg (hv s) hcell
  rw [← hop]
  exact ht

end Projection
