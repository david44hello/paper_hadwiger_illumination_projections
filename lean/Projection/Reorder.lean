-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Restriction

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private lemma extend_retained_on {d k : ℕ} (f : Fin d ↪ Fin (d+k))
    (s : Finset (Fin d)) :
    ∃ e : Equiv.Perm (Fin (d+k)), ∀ i ∈ s, e (i.castAdd k) = f i := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨Equiv.refl _, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨e.trans (Equiv.swap (e (a.castAdd k)) (f a)), ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Equiv.swap_apply_left _ _
    · have hia : i ≠ a := by
        intro h
        exact ha (h ▸ hi)
      have h₁ : e (i.castAdd k) ≠ e (a.castAdd k) := by
        intro h
        have hv := congrArg (fun x : Fin (d+k) => x.val) (e.injective h)
        exact hia (Fin.ext hv)
      have h₂ : e (i.castAdd k) ≠ f a := by
        rw [he i hi]
        exact fun h => hia (f.injective h)
      change Equiv.swap (e (a.castAdd k)) (f a) (e (i.castAdd k)) = f i
      rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂, he i hi]

theorem extend_retained {d k : ℕ} (f : Fin d ↪ Fin (d+k)) :
    ∃ e : Equiv.Perm (Fin (d+k)), ∀ i, e (i.castAdd k) = f i := by
  obtain ⟨e, he⟩ := extend_retained_on f Finset.univ
  exact ⟨e, fun i => he i (Finset.mem_univ i)⟩

theorem ordered_corners {d k : ℕ} {V : Finset (Corner (d+k))}
    (f : Fin d ↪ Fin (d+k)) (e : Equiv.Perm (Fin (d+k))) (he : ∀ i, e (i.castAdd k) = f i) :
    let W := V.image (fun A => A.map e.symm.toEmbedding)
    (W.image (fun A => Finset.univ.filter fun i : Fin d => i.castAdd k ∈ A)) =
      V.image (restrictBits f) := by
  dsimp only
  rw [Finset.image_image]
  apply Finset.image_congr
  intro A _
  apply Finset.ext
  intro i
  simp only [Function.comp_apply, restrictBits, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_map]
  constructor
  · rintro ⟨j, hj, hji⟩
    change e.symm j = i.castAdd k at hji
    rw [← he i, ← hji, e.apply_symm_apply]
    exact hj
  · intro hi
    refine ⟨f i, hi, ?_⟩
    change e.symm (f i) = i.castAdd k
    rw [← he i, e.symm_apply_apply]

end Projection
