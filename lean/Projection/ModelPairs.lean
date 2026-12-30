-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.ParityOffers
public import Projection.HalfFace

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic
variable {n b : ℕ} {V : Finset (Corner n)} {B : Set (Euc n)}

private lemma bits_double_eq {r x y : Corner n}
    (hs : bits r + bits r = bits x + bits y) : x = y := by
  apply Finset.ext
  intro i
  have hi := congrArg (fun z : Euc n => z i) hs
  change (if i ∈ r then (1 : ℝ) else 0) + (if i ∈ r then (1 : ℝ) else 0) =
    (if i ∈ x then (1 : ℝ) else 0) + (if i ∈ y then (1 : ℝ) else 0) at hi
  by_cases hx : i ∈ x <;> by_cases hy : i ∈ y <;> by_cases hr : i ∈ r <;>
    norm_num [hx, hy, hr] at hi <;> simp [hx, hy]

theorem offers_pair {φ : Euc n ≃ᵃ[ℝ] Euc n} {code : vertSet B → Corner n}
    (hB : IsConvexBody B) (m : BinaryModel V φ B code)
    {ec : Fin b → Bool} {ed : Fin b → Euc n} (h : ParityOffers V φ B ec ed) :
    PairSource B (fun x => parity (code x)) ec ed := by
  intro u v huv he
  have hne : code u ≠ code v := fun e => huv (m.injective e)
  rcases h (code u) (m.mem u) (code v) (m.mem v) hne he with
    ⟨a, ha, d, hd, hpa, hpd, hs⟩ | ⟨i, hi, hl⟩
  · obtain ⟨r, rfl⟩ := m.onto a ha
    obtain ⟨t, rfl⟩ := m.onto d hd
    have hrt : r ≠ t := by
      intro e
      rw [e] at hs
      exact hne (bits_double_eq hs)
    left
    refine ⟨r, t, hrt, hpa, hpd, ?_⟩
    rw [← model_half m hs]
    exact (half_in_face hB (x := r.val) (y := t.val) r.property.1 t.property.1).2
  · right
    rw [m.value u, m.value v] at hl
    exact ⟨i, hi, hl⟩

end Projection
