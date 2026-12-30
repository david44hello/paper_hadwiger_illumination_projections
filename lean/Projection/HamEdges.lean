-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Hamming
public import Projection.Sparse

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {n : ℕ} {V : Finset (Corner n)} {paint : Corner n → Bool}

open HadwigerChromatic

private lemma exists_bit_disagreement {x y : Corner n} (hne : x ≠ y) :
    ∃ i : Fin n, ¬ (i ∈ x ↔ i ∈ y) := by
  by_contra h
  apply hne
  apply Finset.ext
  intro i
  by_contra hi
  exact h ⟨i, hi⟩

private lemma hamming_two_toggles (y : Corner n) {i j : Fin n} (hij : i ≠ j) :
    hamming (toggle y i) (toggle y j) = 2 := by
  have hd : differences (toggle y i) (toggle y j) = ({i, j} : Corner n) := by
    apply Finset.ext
    intro k
    rw [mem_differences, Finset.mem_insert, Finset.mem_singleton]
    by_cases hki : k = i
    · subst k
      rw [toggled_bit, other_bit hij y]
      by_cases hi : i ∈ y <;> simp [hi]
    by_cases hkj : k = j
    · subst k
      rw [other_bit hij.symm y, toggled_bit]
      by_cases hj : j ∈ y <;> simp [hj]
    rw [other_bit hki y, other_bit hkj y]
    simp [hki, hkj]
  unfold hamming
  rw [hd]
  simp [hij]

theorem affected_edge (hs : SeparatedHoles V paint) {B : Set (Euc n)}
    (hV : vertSet B = bits '' (V : Set (Corner n)))
    {p q : vertSet B} (hpq : (polytopeGraph B).Adj p q)
    {x y : Corner n} (hx : bits x = p.1) (hy : bits y = q.1)
    (hc : parity x = parity y) : Affected V x := by
  have hr : RigidPair V x y := edge_rigid hV hpq hx hy
  have hxy : x ≠ y := by
    intro h
    exact hpq.1 (hx.symm.trans ((congrArg bits h).trans hy))
  by_contra hna
  have hmiss : ∀ k : Fin n, ¬ (k ∈ x ↔ k ∈ y) → toggle y k ∈ missing V := by
    intro k hk
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro hky
    have hkx : toggle x k ∈ V := by
      by_contra hn
      exact hna ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩⟩
    apply toggle_parity x k
    rcases hr _ hkx _ hky (flip_sum hk) with h | h
    · exact congrArg parity h
    · exact (congrArg parity h).trans hc.symm
  obtain ⟨i, hi⟩ := exists_bit_disagreement hxy
  have hty : toggle x i ≠ y := by
    intro h
    exact toggle_parity x i ((congrArg parity h).trans hc.symm)
  obtain ⟨j, hj⟩ := exists_bit_disagreement hty
  have hji : j ≠ i := by
    intro h
    subst j
    rw [toggled_bit] at hj
    by_cases hix : i ∈ x <;> simp [hix] at hi hj <;> contradiction
  rw [other_bit hji x] at hj
  exact (hs _ (hmiss i hi) _ (hmiss j hj)).1
    (hamming_two_toggles y hji.symm)

end Projection
