-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.LargeFaces

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

theorem bad_fraction {X : Type} [Fintype X] (F : Finset X)
    {r p : ℕ} (hp : 0 < p) (hF : r^3*p ≤ F.card) (hit : X → Fin p) :
    let bad := Finset.univ.filter (fun g : X → Fin p => ∀ x ∈ F, g x ≠ hit x)
    (bad.card:ℝ) ≤ (Fintype.card (X → Fin p):ℝ) * exp (-(r:ℝ)^3) := by
  intro bad
  have hp1 : 1 ≤ p := hp
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hp1R : 1 ≤ (p : ℝ) := by exact_mod_cast hp1
  let A : X → Finset (Fin p) := fun x =>
    if x ∈ F then Finset.univ.erase (hit x) else Finset.univ
  have hbad : bad = Fintype.piFinset A := by
    apply Finset.ext
    intro g
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and,
      Fintype.mem_piFinset]
    constructor
    · intro hg x
      by_cases hx : x ∈ F
      · simp [A, hx, hg x hx]
      · simp [A, hx]
    · intro hg x hx
      simpa [A, hx] using hg x
  let w : X → ℝ := fun x =>
    if x ∈ F then 1 - 1 / (p : ℝ) else 1
  have hmul : (p : ℝ) * (1 - 1 / (p : ℝ)) = (p : ℝ) - 1 := by
    rw [mul_sub, mul_one, ← mul_div_assoc, mul_one, div_self hpR.ne']
  have hA (x : X) : ((A x).card : ℝ) = (p : ℝ) * w x := by
    by_cases hx : x ∈ F
    · simp only [A, w, if_pos hx,
        Finset.card_erase_of_mem (Finset.mem_univ (hit x)),
        Finset.card_univ, Fintype.card_fin, Nat.cast_sub hp1,
        Nat.cast_one, hmul]
    · simp [A, w, hx]
  have hw : (∏ x : X, w x) = (1 - 1 / (p : ℝ)) ^ F.card := by
    calc
      _ = ∏ x ∈ F, w x := by
        symm
        apply Finset.prod_subset (Finset.subset_univ F)
        intro x _ hx
        simp [w, hx]
      _ = ∏ _x ∈ F, (1 - 1 / (p : ℝ)) := by
        apply Finset.prod_congr rfl
        intro x hx
        simp [w, hx]
      _ = _ := by rw [Finset.prod_const]
  have hcount : (bad.card : ℝ) =
      (p : ℝ) ^ Fintype.card X * (1 - 1 / (p : ℝ)) ^ F.card := by
    rw [hbad, Fintype.card_piFinset, Nat.cast_prod]
    calc
      _ = ∏ x : X, (p : ℝ) * w x := by
        apply Finset.prod_congr rfl
        intro x _
        exact hA x
      _ = _ := by
        rw [Finset.prod_mul_distrib, hw, Finset.prod_const, Finset.card_univ]
  have hbase : 0 ≤ 1 - 1 / (p : ℝ) := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hpR).mpr
    simpa using hp1R
  have hstep : 1 - 1 / (p : ℝ) ≤ exp (-(1 / (p : ℝ))) := by
    rw [sub_eq_add_neg, add_comm]
    exact Real.add_one_le_exp _
  have hsize : (r : ℝ)^3 * (p : ℝ) ≤ (F.card : ℝ) := by
    exact_mod_cast hF
  rw [hcount, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ exp (-(1 / (p : ℝ))) ^ F.card :=
      pow_le_pow_left₀ hbase hstep _
    _ = exp ((F.card : ℝ) * (-(1 / (p : ℝ)))) := by
      rw [Real.exp_nat_mul]
    _ ≤ exp (-(r : ℝ)^3) := by
      apply Real.exp_le_exp.mpr
      rw [mul_neg, ← mul_div_assoc, mul_one, neg_le_neg_iff]
      exact (le_div_iff₀ hpR).mpr hsize

end Projection
