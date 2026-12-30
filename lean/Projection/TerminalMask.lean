-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Restriction
public import Projection.Diagonal

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private lemma mask_mem_restrict {n d : ℕ} (f : Fin d ↪ Fin n)
    (u : Corner n) (j : Fin d) :
    j ∈ restrictBits f u ↔ f j ∈ u := by
  simp [restrictBits]

private lemma mask_agreement {n : ℕ} {V : Finset (Corner n)} {J : Corner n}
    (h : ¬ projectsProperly V J) (w : Corner n) :
    ∃ u ∈ V, ∀ k ∈ J, (k ∈ u ↔ k ∈ w) := by
  by_contra hnone
  apply h
  refine ⟨w, ?_⟩
  intro u hu
  by_contra hbad
  apply hnone
  refine ⟨u, hu, ?_⟩
  intro k hk
  by_contra hne
  exact hbad ⟨k, hk, hne⟩

private lemma mask_eq_toggle {d : ℕ} {x y : Corner d} {i : Fin d}
    (hne : x ≠ y) (hoff : ∀ j : Fin d, j ≠ i → (j ∈ x ↔ j ∈ y)) :
    x = toggle y i := by
  have hflip : ¬ (i ∈ x ↔ i ∈ y) := by
    intro hi
    apply hne
    apply Finset.ext
    intro j
    by_cases hj : j = i
    · subst j
      exact hi
    · exact hoff j hj
  apply Finset.ext
  intro j
  by_cases hj : j = i
  · subst j
    rw [toggled_bit]
    constructor
    · intro hx hy
      exact hflip ⟨fun _ => hy, fun _ => hx⟩
    · intro hy
      by_contra hx
      exact hflip ⟨fun hx' => (hx hx').elim, fun hy' => (hy hy').elim⟩
  · exact (hoff j hj).trans (other_bit hj y).symm

theorem mask_independent {n d : ℕ} {V : Finset (Corner n)} {I : Corner n}
    (h : finalCoordinates V I) (f : Fin d ↪ Fin n) (hf : Set.range f = (I : Set (Fin n))) :
    (missing (V.image (restrictBits f))).Nonempty ∧
      IndependentMissing (V.image (restrictBits f)) := by
  have hI (j : Fin d) : f j ∈ I := by
    change f j ∈ (I : Set (Fin n))
    rw [← hf]
    exact ⟨j, rfl⟩
  constructor
  · obtain ⟨w, hw⟩ := h.1
    refine ⟨restrictBits f w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro hmem
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hmem
    obtain ⟨k, hk, hne⟩ := hw u hu
    have hr : k ∈ Set.range f := by
      rw [hf]
      exact hk
    obtain ⟨j, rfl⟩ := hr
    apply hne
    have hj : j ∈ restrictBits f u ↔ j ∈ restrictBits f w := by
      rw [heq]
    simpa only [mask_mem_restrict] using hj
  · intro y hy i
    obtain ⟨u, hu, hagree⟩ :=
      mask_agreement (h.2 (f i) (hI i)) (y.image f)
    have hne : restrictBits f u ≠ y := by
      intro heq
      exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_image.mpr ⟨u, hu, heq⟩)
    refine Finset.mem_image.mpr ⟨u, hu, mask_eq_toggle hne ?_⟩
    intro j hji
    have hj : f j ∈ I.erase (f i) :=
      Finset.mem_erase.mpr ⟨fun he => hji (f.injective he), hI j⟩
    rw [mask_mem_restrict]
    refine (hagree (f j) hj).trans ?_
    constructor
    · intro hmem
      obtain ⟨k, hk, he⟩ := Finset.mem_image.mp hmem
      have hkj : k = j := f.injective he
      subst k
      exact hk
    · intro hjy
      exact Finset.mem_image.mpr ⟨j, hjy, rfl⟩

end Projection
