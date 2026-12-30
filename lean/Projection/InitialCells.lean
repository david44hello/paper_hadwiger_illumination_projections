-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.LayerFrame
public import Projection.RestrictedBasis
public import Projection.RestrictedSigns
public import Projection.InitialEnergy

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r k : ℕ} {A : Forms r}

def SupportMax (y : Eucl r) (S : Finset (Sign r × Eucl r)) (H : ℝ) :=
  ∀ p ∈ S, |⟪y,p.2⟫| ≤ H

theorem init_cells (A : Forms r) (V : Submodule ℝ (Eucl r))
    (hd : Module.finrank ℝ V = k) (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (Sign r × Eucl r), StrictCells A S ∧ S.Nonempty ∧ S.card ≤ k ∧
      ∀ y : Eucl r, ‖y‖ = 1 → ∀ H, SupportMax y S H →
        ‖V.starProjection y‖^2 ≤ (k:ℝ) * (H+ε)^2 := by
  have hkr : k ≤ r := by simpa [Eucl,hd] using V.finrank_le
  obtain ⟨e,he⟩ := restricted_basis A V hd hkr
  obtain ⟨s,hs,hinj,hanti⟩ := restricted_signs A V hkr hk e he
  choose v hv hnear using fun i => perturb_cell A (hs i) hε
  let f := fun i => (s i,v i)
  let S := Finset.univ.image f
  have hmem (i) : (s i, v i) ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ i)
  have hstrict (p : Sign r × Eucl r) (hp : p ∈ S) : InCell A p.1 p.2 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact hv i
  have hS : StrictCells A S := by
    refine ⟨⟨?_,?_,?_⟩,hstrict⟩
    · intro p hp
      refine ⟨(hstrict p hp).1,fun i => ?_⟩
      have h := (hstrict p hp).2 i
      by_cases hi : p.1 i = true
      · rw [if_pos hi] at h ⊢; exact h.le
      · rw [if_neg hi] at h ⊢; exact h.le
    · intro p hp q hq h
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
      exact congrArg f (hinj h)
    · intro p hp q hq
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
      exact hanti i j
  refine ⟨S,hS,⟨_,hmem ⟨0,hk⟩⟩,Finset.card_image_le.trans (by simp),?_⟩
  intro y hy H hh
  rw [initial_energy V e y]
  calc
    _ ≤ ∑ _i : Fin k, (H+ε)^2 := by
      apply Finset.sum_le_sum
      intro i _
      have h := abs_real_inner_le_norm y (v i - (e i : Eucl r))
      rw [hy,one_mul,inner_sub_right] at h
      have h' : |⟪y,v i⟫| ≤ H := hh _ (hmem i)
      rw [← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      have ha := abs_le.mp h'
      have hb := abs_lt.mp (h.trans_lt (hnear i))
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    _ = _ := by simp

end Projection
