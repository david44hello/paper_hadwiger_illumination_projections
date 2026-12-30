-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerChromatic.Defs

public import Projection.Neighbors

@[expose] public section
noncomputable section

open Set Filter MeasureTheory HadwigerChromatic
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {n : ℕ} {V : Finset (Corner n)} {A B w t : Corner n}

def differing (w t : Corner n) : Finset (Fin n) :=
  Finset.univ.filter fun i => ¬ (i ∈ w ↔ i ∈ t)

def exchangePossible (V : Finset (Corner n)) (A B : Corner n) : Prop :=
  ∃ R ∈ V, ∃ S ∈ V, parity R ≠ parity A ∧ parity S ≠ parity A ∧
        bits R + bits S = bits A + bits B

theorem complementary_missing (hne : A ≠ B) (he : parity A = parity B)
    (h : ¬ exchangePossible V A B) :
    ∃ w ∈ missing V, ∃ t, parity w ≠ parity A ∧ parity t ≠ parity A ∧
      bits w + bits t = bits A + bits B := by
  obtain ⟨i,hi⟩ : ∃ i, ¬ (i ∈ A ↔ i ∈ B) := by
    by_contra! h
    exact hne (Finset.ext h)
  have hsum := flip_sum hi
  have hp := toggle_parity A i
  have hq : parity (toggle B i) ≠ parity A := by rw [he]; exact toggle_parity B i
  by_cases hw : toggle A i ∈ V
  · have ht : toggle B i ∉ V := fun ht => h ⟨_,hw,_,ht,hp,hq,hsum⟩
    exact ⟨_,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,ht⟩,toggle A i,hq,hp,(add_comm _ _).trans hsum⟩
  · exact ⟨_,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hw⟩,toggle B i,hp,hq,hsum⟩

theorem displacement_sum (w t : Corner n) :
    ∑ i ∈ differing w t, (bits (toggle w i) - bits w) = bits t - bits w := by
  ext j
  rw [show (∑ i ∈ differing w t, (bits (toggle w i) - bits w)) j =
      ∑ i ∈ differing w t, ((bits (toggle w i) - bits w) j) from by
        exact (map_sum (EuclideanSpace.proj j) _ _)]
  have hz (i : Fin n) (_ : i ∈ differing w t) (h : i ≠ j) :
      (bits (toggle w i) - bits w) j = 0 := by simp [bits,other_bit h.symm]
  by_cases hj : j ∈ differing w t
  · have h := (Finset.mem_filter.mp hj).2
    rw [Finset.sum_eq_single_of_mem j hj hz]
    by_cases ha : j ∈ w <;> by_cases hb : j ∈ t <;> simp_all [bits,toggled_bit]
  · have h : j ∈ w ↔ j ∈ t := by simpa [differing] using hj
    rw [Finset.sum_eq_zero (fun i hi => hz i hi (fun he => hj (he ▸ hi)))]
    simp [bits,h]

/-- At a support where the selected missing corner lies strictly below
the maximum, the complementary pair must be a square diagonal. -/
theorem square_diagonal (hd : IndependentMissing V) (hw : w ∈ missing V)
    (ht : t ∈ missing V) (g : Euc n →ₗ[ℝ] ℝ) {H : ℝ}
    (hm : ∀ a ∈ V, g (bits a) ≤ H)
    (hs : g (bits w) + g (bits t) = H+H) (hlo : g (bits w) < H) :
    (differing w t).card = 2 := by
  have hsum : g (bits t - bits w) = ∑ _i ∈ differing w t, (H - g (bits w)) := by
    rw [← displacement_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have he := congrArg g (flip_sum (Finset.mem_filter.mp hi).2)
    rw [map_add, map_add] at he
    rw [map_sub]
    linarith [hm _ (hd w hw i),hm _ (hd t ht i)]
  rw [map_sub, Finset.sum_const, nsmul_eq_mul] at hsum
  have heq : ((differing w t).card : ℝ) = 2 := by
    apply mul_right_cancel₀ (sub_pos.mpr hlo).ne'
    linarith
  exact_mod_cast heq

end Projection
