-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Cutoff

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

theorem ordered_fixed {T : ℝ} {M : ℝ → ℝ}
    (hm : ∀ t ∈ Ioc 0 T, 0 ≤ M t)
    (F : (ℝ → ℝ) → (ℝ → ℝ))
    (hf : ∀ v, Barrier T M v → Barrier T M (F v))
    (hmono : ∀ v w, Barrier T M v → Barrier T M w →
      (∀ t ∈ Ioc 0 T, v t ≤ w t) → ∀ t ∈ Ioc 0 T, F v t ≤ F w t) :
    ∃ v, Barrier T M v ∧ EqOn v (F v) (Ioc 0 T) := by
  let S : (ℝ → ℝ) → Prop := fun v =>
    Barrier T M v ∧ ∀ t ∈ Ioc 0 T, v t ≤ F v t
  let z : ℝ → ℝ := fun _ => 0
  have hz : Barrier T M z := by
    constructor
    · intro a ha b hb hab
      exact le_rfl
    · intro t ht
      exact ⟨le_rfl, hm t ht⟩
  have hzS : S z := by
    exact ⟨hz, fun t ht => ((hf z hz).2 t ht).1⟩
  let A : ℝ → Set ℝ := fun t => {x | ∃ v : ℝ → ℝ, S v ∧ v t = x}
  have hne (t : ℝ) : (A t).Nonempty := by
    exact ⟨z t, z, hzS, rfl⟩
  have hbound (t : ℝ) (ht : t ∈ Ioc 0 T) :
      ∀ x ∈ A t, x ≤ M t := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := hx
    exact (hv.1.2 t ht).2
  have hbdd (t : ℝ) (ht : t ∈ Ioc 0 T) : BddAbove (A t) := by
    refine ⟨M t, ?_⟩
    intro x hx
    exact hbound t ht x hx
  let u : ℝ → ℝ := fun t => sSup (A t)
  have hle (v : ℝ → ℝ) (hv : S v) :
      ∀ t ∈ Ioc 0 T, v t ≤ u t := by
    intro t ht
    exact le_csSup (hbdd t ht) ⟨v, hv, rfl⟩
  have hu : Barrier T M u := by
    constructor
    · intro a ha b hb hab
      refine csSup_le (hne b) ?_
      intro x hx
      obtain ⟨v, hv, rfl⟩ := hx
      exact (hv.1.1 ha hb hab).trans (hle v hv a ha)
    · intro t ht
      exact ⟨hle z hzS t ht, csSup_le (hne t) (hbound t ht)⟩
  have hsub : ∀ t ∈ Ioc 0 T, u t ≤ F u t := by
    intro t ht
    refine csSup_le (hne t) ?_
    intro x hx
    obtain ⟨v, hv, rfl⟩ := hx
    exact (hv.2 t ht).trans (hmono v u hv.1 hu (hle v hv) t ht)
  have hFu : Barrier T M (F u) := hf u hu
  have hFuS : S (F u) := by
    exact ⟨hFu, hmono u (F u) hu hFu hsub⟩
  refine ⟨u, hu, ?_⟩
  intro t ht
  exact le_antisymm (hsub t ht) (hle (F u) hFuS t ht)

end Projection
