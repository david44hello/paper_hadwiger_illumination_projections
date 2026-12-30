-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

theorem cyclic_order (θ : Fin 6 → ℝ) (hθ : ∀ i, θ i ∈ Ico 0 (2*Real.pi)) :
    ∃ u : ℕ → ℝ, u 6 = u 0 + 2*Real.pi ∧
      ∀ i : ℕ, i < 6 → u i ≤ u (i+1) ∧ u (i+1) - u i ≤ 2*Real.pi ∧
      ∀ j : Fin 6, θ j ∈ Icc (u (i+1)) (u i + 2*Real.pi) ∨
        θ j ∈ Icc (u (i+1) - 2*Real.pi) (u i) := by
  let σ : Equiv.Perm (Fin 6) := Tuple.sort θ
  let v : Fin 6 → ℝ := fun k => θ (σ k)
  have hv : Monotone v := Tuple.monotone_sort θ
  have hb (k : Fin 6) : 0 ≤ v k ∧ v k < 2*Real.pi := hθ (σ k)
  have hsurj (j : Fin 6) : ∃ k : Fin 6, θ j = v k := by
    obtain ⟨k, hk⟩ := σ.surjective j
    exact ⟨k, congrArg θ hk.symm⟩
  let u : ℕ → ℝ := fun i =>
    if h : i < 6 then v ⟨i, h⟩ else v 0 + 2*Real.pi
  have hu (i : ℕ) (hi : i < 6) : u i = v ⟨i, hi⟩ := by
    simp only [u, dif_pos hi]
  have hu6 : u 6 = v 0 + 2*Real.pi := by
    simp [u]
  refine ⟨u, ?_, ?_⟩
  · rw [hu6, hu 0 (by decide)] <;> rfl
  intro i hi
  rw [hu i hi]
  by_cases hn : i + 1 < 6
  · rw [hu (i + 1) hn]
    have hle : (⟨i, hi⟩ : Fin 6) ≤ ⟨i + 1, hn⟩ := Nat.le_succ i
    have hlo := (hb ⟨i, hi⟩).1
    have hhi := (hb ⟨i + 1, hn⟩).2
    refine ⟨hv hle, by linarith, ?_⟩
    intro j
    obtain ⟨k, hk⟩ := hsurj j
    rw [hk]
    by_cases hki : k.val ≤ i
    · right
      have hk' : k ≤ (⟨i, hi⟩ : Fin 6) := hki
      exact ⟨by linarith [(hb k).1], hv hk'⟩
    · left
      have hk' : (⟨i + 1, hn⟩ : Fin 6) ≤ k := by
        change i + 1 ≤ k.val
        omega
      exact ⟨hv hk', by linarith [(hb k).2]⟩
  · have he : i + 1 = 6 := by omega
    rw [he, hu6]
    have hmin (k : Fin 6) : v 0 ≤ v k := hv (Fin.zero_le k)
    refine ⟨?_, ?_, ?_⟩
    · linarith [(hb ⟨i, hi⟩).2, (hb 0).1]
    · linarith [hmin ⟨i, hi⟩]
    · intro j
      obtain ⟨k, hk⟩ := hsurj j
      rw [hk]
      right
      have hki : k ≤ (⟨i, hi⟩ : Fin 6) := by
        change k.val ≤ i
        omega
      exact ⟨by linarith [hmin k], hv hki⟩

end Projection
