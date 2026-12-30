-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.DyadicLayers
public import Projection.BlockPlacement

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r q N k : ℕ} {A : Forms r} {P : Module.End ℝ (Eucl r)}

private lemma restricted_not_self (b : Bool) : (!b) ≠ b := by
  cases b <;> decide

private lemma restricted_raw_sign (x : ℝ) :
    if decide (0 ≤ x) then 0 ≤ x else x ≤ 0 := by
  by_cases hx : 0 ≤ x
  · simp [hx]
  · simp [hx, (lt_of_not_ge hx).le]

private lemma restricted_labels (hpos : 0 < k) (raw : Fin k → Sign k) :
    ∃ t : Fin k → Sign k, (∀ i j, ¬ i < j → t i j = raw i j) ∧
      Function.Injective t ∧ ∀ i j, t i ≠ opposite (t j) := by
  let z : Fin k := ⟨0, hpos⟩
  let t : Fin k → Sign k := fun i j =>
    if i < j then
      if raw i z = raw j z then !(raw j j) else raw j j
    else raw i j
  have hbase (i : Fin k) : t i z = raw i z := by
    have hz : ¬ i < z := Nat.not_lt_zero i.val
    simp only [t, if_neg hz]
  have hdiag (j : Fin k) : t j j = raw j j := by
    simp [t]
  have hdiff (i j : Fin k) (hij : i < j) :
      t i ≠ t j ∧ t i ≠ opposite (t j) := by
    constructor
    · intro h
      have hz : raw i z = raw j z := by
        simpa only [hbase] using congrFun h z
      have hj := congrFun h j
      rw [hdiag] at hj
      simp only [t, if_pos hij, if_pos hz] at hj
      exact restricted_not_self _ hj
    · intro h
      have hz : raw i z = !(raw j z) := by
        simpa only [opposite, hbase] using congrFun h z
      have hne : raw i z ≠ raw j z := by
        rw [hz]
        exact restricted_not_self _
      have hj := congrFun h j
      change t i j = !(t j j) at hj
      rw [hdiag] at hj
      simp only [t, if_pos hij, if_neg hne] at hj
      exact restricted_not_self _ hj.symm
  refine ⟨t, ?_, ?_, ?_⟩
  · intro i j hij
    simp only [t, if_neg hij]
  · intro i j h
    rcases lt_trichotomy i j with hij | hij | hij
    · exact ((hdiff i j hij).1 h).elim
    · exact hij
    · exact ((hdiff j i hij).1 h.symm).elim
  · intro i j h
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (hdiff i j hij).2 h
    · subst j
      exact restricted_not_self (t i z) (congrFun h z).symm
    · apply (hdiff j i hij).2
      rw [h]
      funext a
      simp [opposite]

theorem restricted_signs (A : Forms r) (V : Submodule ℝ (Eucl r))
    (hk : k ≤ r) (hpos : 0 < k)
    (e : OrthonormalBasis (Fin k) ℝ V)
    (he : ∀ i j, i < j → A (e i : Eucl r) (Fin.castLE hk j) = 0) :
    ∃ s : Fin k → Sign r, (∀ i, InClosedCell A (s i) (e i : Eucl r)) ∧
      Function.Injective s ∧ ∀ i j, s i ≠ opposite (s j) := by
  let raw : Fin k → Sign k := fun i j =>
    decide (0 ≤ A (e i : Eucl r) (Fin.castLE hk j))
  obtain ⟨t, hraw, ht, hn⟩ := restricted_labels hpos raw
  let s : Fin k → Sign r := fun i j =>
    if hj : j.val < k then t i ⟨j.val, hj⟩
    else decide (0 ≤ A (e i : Eucl r) j)
  have hs (i j : Fin k) : s i (Fin.castLE hk j) = t i j := by
    change (if hj : j.val < k then t i ⟨j.val, hj⟩
      else decide (0 ≤ A (e i : Eucl r) (Fin.castLE hk j))) = t i j
    rw [dif_pos j.isLt]
  refine ⟨s, ?_, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_⟩
    · change ‖e i‖ = 1
      exact e.orthonormal.1 i
    · intro j
      by_cases hj : j.val < k
      · let l : Fin k := ⟨j.val, hj⟩
        have hcast : Fin.castLE hk l = j := rfl
        rw [← hcast, hs]
        by_cases hil : i < l
        · simp [he i l hil]
        · rw [hraw i l hil]
          exact restricted_raw_sign (A (e i : Eucl r) (Fin.castLE hk l))
      · simp only [s, dif_neg hj]
        exact restricted_raw_sign (A (e i : Eucl r) j)
  · intro i j h
    apply ht
    funext l
    simpa only [hs] using congrFun h (Fin.castLE hk l)
  · intro i j h
    apply hn i j
    funext l
    simpa only [opposite, hs] using congrFun h (Fin.castLE hk l)

end Projection
