-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.DyadicLayers

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r q N k : ℕ} {A : Forms r} {P : Module.End ℝ (Eucl r)}

private lemma layer_sum_add (hr : 256 * 2^N ≤ r)
    (d j : ℕ) (hd : j + 1 + d = N) :
    (∑ i ∈ Finset.Ico j N, layerDim r N i) + 256 * 2^j = r := by
  induction d generalizing j with
  | zero =>
    have hlast : j + 1 = N := by omega
    have hs : Finset.Ico j N = {j} := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_singleton]
      omega
    rw [hs, Finset.sum_singleton, layerDim, if_pos hlast]
    rw [← hlast, pow_succ] at hr
    omega
  | succ d ih =>
    have hne : j + 1 ≠ N := by omega
    have hs : Finset.Ico j N = insert j (Finset.Ico (j + 1) N) := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnot : j ∉ Finset.Ico (j + 1) N := by
      simp
    have hdim : layerDim r N j = 256 * 2^j := by
      rw [layerDim, if_neg hne]
    have h := ih (j + 1) (by omega)
    rw [pow_succ] at h
    rw [hs, Finset.sum_insert hnot, hdim]
    omega

theorem layer_dimension (hN : 0 < N)
    (hr : 256 * 2^N ≤ r) (hr' : r < 512 * 2^N) :
    (∀ j < N, 1 ≤ layerDim r N j ∧ layerDim r N j ≤ 768 * 2^j) ∧
      ∀ j < N, (∑ i ∈ Finset.Ico j N, layerDim r N i) = r - 256 * 2^j := by
  constructor
  · intro j hj
    have hp : 0 < (2 : ℕ)^j := by positivity
    by_cases hlast : j + 1 = N
    · rw [layerDim, if_pos hlast]
      rw [← hlast, pow_succ] at hr hr'
      omega
    · rw [layerDim, if_neg hlast]
      omega
  · intro j hj
    have h := layer_sum_add hr (N - (j + 1)) j (by omega)
    omega

end Projection
