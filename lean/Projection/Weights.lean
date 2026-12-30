-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Diagonal

@[expose] public section
noncomputable section

open Set Filter MeasureTheory HadwigerChromatic
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {n : ℕ} {V : Finset (Corner n)} {A B w t : Corner n}

abbrev Weights (n : ℕ) := Corner n → Fin n → ℕ

def lightEnd (W : Weights n) (w t : Corner n) : Prop :=
  (differing w t).card = 2 → 2 * (∑ i ∈ differing w t, W w i) < ∑ i, W w i

def Balanced (V : Finset (Corner n)) (W : Weights n) : Prop :=
  ∀ w ∈ missing V, ∀ t ∈ missing V, lightEnd W w t ∨ lightEnd W t w

theorem uniform_balanced (hn : 5 ≤ n) (V : Finset (Corner n)) :
    Balanced V (fun _ _ => 1) := by
  intro w _ t _
  left
  intro h
  simp [h]
  omega

def weighted (W : Weights n) (p : Euc n) (w : Corner n) :=
  (∑ i, (W w i : ℝ) • (bits (toggle w i) - bits w)) + (1/2 : ℝ) • (p - bits w)

theorem weighted_neg {W : Weights n} (hd : IndependentMissing V)
    (hw : w ∈ missing V) (hgood : t ∈ missing V → lightEnd W w t)
    (g : Euc n →ₗ[ℝ] ℝ) {H : ℝ} {p : Euc n} (hp : g p < H)
    (hm : ∀ a ∈ V, g (bits a) ≤ H)
    (hs : g (bits w) + g (bits t) = H+H) : g (weighted W p w) < 0 := by
  let R := differing w t
  let f (i : Fin n) := g (bits (toggle w i) - bits w)
  let δ := H - g (bits w)
  have hi (i) : f i ≤ δ := by
    dsimp [f,δ]
    rw [map_sub]
    linarith [hm _ (hd w hw i)]
  have he : g (weighted W p w) = (∑ i, (W w i:ℝ) * f i) + (1/2) * (g p - g (bits w)) := by
    simp only [weighted, map_add, map_sum, map_smul, smul_eq_mul, f,map_sub]
  rw [he]
  by_cases h : H ≤ g (bits w)
  · have hsum : ∑ i, (W w i:ℝ) * f i ≤ 0 :=
      Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (by positivity)
        ((hi i).trans (sub_nonpos.mpr h))
    linarith
  have ht : t ∈ missing V := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
    intro htv
    linarith [hm t htv]
  have hδ : 0 < δ := sub_pos.mpr (lt_of_not_ge h)
  have hc := hgood ht (square_diagonal hd hw ht g hm hs (lt_of_not_ge h))
  have hc' : 2 * (∑ i ∈ R, (W w i:ℝ)) + 1 ≤ ∑ i, (W w i:ℝ) := by
    exact_mod_cast (show 2 * (∑ i ∈ R, W w i) + 1 ≤ ∑ i, W w i from hc)
  have ho (i) (hout : i ∉ R) : f i ≤ -δ := by
    have hi' : i ∈ w ↔ i ∈ t := by simpa [R,differing] using hout
    dsimp [f,δ]
    rw [flip_diff hi',map_sub]
    linarith [hm _ (hd t ht i)]
  have hsum : ∑ i, (W w i:ℝ) * f i ≤ -δ := by
    calc
      ∑ i, (W w i:ℝ) * f i ≤
          ∑ i, ((if i ∈ R then (W w i:ℝ) else 0) * (2*δ) - (W w i:ℝ) * δ) := by
        apply Finset.sum_le_sum
        intro i _
        split_ifs with hin
        · nlinarith [mul_le_mul_of_nonneg_left (hi i) (Nat.cast_nonneg (α := ℝ) (W w i))]
        · nlinarith [mul_le_mul_of_nonneg_left (ho i hin) (Nat.cast_nonneg (α := ℝ) (W w i))]
      _ = (∑ i ∈ R, (W w i:ℝ)) * (2*δ) - (∑ i, (W w i:ℝ)) * δ := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_filter]
        simp
      _ ≤ -δ := by nlinarith [mul_le_mul_of_nonneg_right hc' hδ.le]
  dsimp only [δ] at hsum
  linarith

theorem weighted_pair {W : Weights n} (hd : IndependentMissing V)
    (hbal : Balanced V W) (hne : A ≠ B) (he : parity A = parity B)
    (h : ¬ exchangePossible V A B) :
    ∃ w ∈ missing V, ∃ t, parity w ≠ parity A ∧
      bits w + bits t = bits A + bits B ∧ (t ∈ missing V → lightEnd W w t) := by
  obtain ⟨w,hw,t,hp,hq,hs⟩ := complementary_missing hne he h
  by_cases ht : t ∈ missing V
  · rcases hbal w hw t ht with h₁|h₂
    · exact ⟨w,hw,t,hp,hs,fun _ => h₁⟩
    · exact ⟨t,ht,w,hq,(add_comm _ _).trans hs,fun _ => h₂⟩
  · exact ⟨w,hw,t,hp,hs,fun h' => (ht h').elim⟩

end Projection
