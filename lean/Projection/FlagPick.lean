-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.HarmonicFlag

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r : ℕ}

private lemma flag_matches_iff (b : Bool) (a : ℝ) :
    Matches b a ↔ 0 < signFactor b * a := by
  cases b <;> simp [Matches, signFactor]

private lemma flag_abs_signFactor_mul (b : Bool) (a : ℝ) :
    |signFactor b * a| = |a| := by
  cases b <;> simp [signFactor]

private lemma flag_signed_bound (f : Fin r → ℝ) (i : Fin r)
    (hs : 0 < ∑ k, f k) :
    ∃ j : Fin r, 0 < f j ∧
      ∀ l, |f l| ≤ (r : ℝ) * |f j| := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin r)) f ⟨i, Finset.mem_univ i⟩
  have hmax (k : Fin r) : f k ≤ f j :=
    hj k (Finset.mem_univ k)
  have hpos : 0 < f j := by
    by_contra! hn
    exact (not_le_of_gt hs)
      (Finset.sum_nonpos fun k _ => (hmax k).trans hn)
  refine ⟨j, hpos, ?_⟩
  intro l
  have hs' : 0 < (∑ k ∈ Finset.univ.erase l, f k) + f l := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ l)]
    exact hs
  have hle : (∑ k ∈ Finset.univ.erase l, f k) ≤
      ∑ _k ∈ Finset.univ.erase l, f j :=
    Finset.sum_le_sum fun k _ => hmax k
  have hn : 0 ≤ ∑ _k ∈ Finset.univ.erase l, f j :=
    Finset.sum_nonneg fun _ _ => hpos.le
  have htot : (∑ _k ∈ Finset.univ.erase l, f j) + f j =
      (r : ℝ) * f j := by
    calc
      _ = ∑ _k : Fin r, f j :=
        Finset.sum_erase_add Finset.univ (fun _ : Fin r => f j)
          (Finset.mem_univ l)
      _ = _ := by simp [nsmul_eq_mul]
  rw [abs_of_pos hpos, abs_le]
  constructor
  · linarith only [hs', hle, hpos, htot]
  · linarith only [hmax l, hn, htot]

theorem flag_pick {δ : ℝ} (hd : 0 < δ) (x : Eucl r) (i : Fin r) (b : Bool)
    (hb : Matches b (flagEval δ x i)) :
    ∃ j : Fin r, Matches b (x j) ∧
      ∀ l, |termAt δ x i l| ≤ (r:ℝ) * |termAt δ x i j| := by
  have hs : 0 < ∑ k : Fin r, signFactor b * termAt δ x i k := by
    rw [← Finset.mul_sum]
    exact (flag_matches_iff b (flagEval δ x i)).mp hb
  obtain ⟨j, hj, hbound⟩ :=
    flag_signed_bound (fun k => signFactor b * termAt δ x i k) i hs
  refine ⟨j, ?_, ?_⟩
  · apply (flag_matches_iff b (x j)).mpr
    have hp : 0 < (δ ^ (i.val + 1)) ^ j.val :=
      pow_pos (pow_pos hd _) _
    have he : 0 < (δ ^ (i.val + 1)) ^ j.val * (signFactor b * x j) := by
      rw [mul_left_comm]
      exact hj
    exact pos_of_mul_pos_right he hp.le
  · intro l
    simpa only [flag_abs_signFactor_mul] using hbound l

end Projection
