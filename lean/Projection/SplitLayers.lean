-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.BlockFeasible
public import Projection.FindSlice
public import Projection.WeightCard
public import Projection.WindowLoss

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r N : ℕ}
open scoped InnerProductSpace

def remainingRank (r N t : ℕ) := if t = N then r else 256 * 2^t

theorem split_layers {V : ℕ → Submodule ℝ (Eucl r)} (hr : 256 * 2^N ≤ r)
    (hv : ∀ j < N, r - Module.finrank ℝ (V j) ≤ 256 * 2^j)
    (henergy : ∀ U W : Submodule ℝ (Eucl r), W ≤ U → ∀ y : Eucl r,
      ‖U.starProjection y‖^2 =
        ‖W.starProjection y‖^2 + ‖(U ⊓ Wᗮ : Submodule ℝ (Eucl r)).starProjection y‖^2)
    (n : ℕ) (hn : n ≤ N) (hN : 0 < N)
    (U : Submodule ℝ (Eucl r)) (hU : Module.finrank ℝ U = remainingRank r N n) :
    ∃ (F : Submodule ℝ (Eucl r)) (E : ℕ → Submodule ℝ (Eucl r)),
      Module.finrank ℝ F = 256 ∧ F ≤ U ∧ PerpLayers E n ∧
      (∀ j < n, E j ≤ U ∧ E j ≤ V j ∧ Module.finrank ℝ (E j) = layerDim r N j) ∧
      ∀ y : Eucl r, ‖U.starProjection y‖^2 =
        ‖F.starProjection y‖^2 + ∑ j ∈ Finset.range n, ‖(E j).starProjection y‖^2 := by
  induction n generalizing U with
  | zero =>
    refine ⟨U,fun _ => ⊥,?_,le_rfl,by simp [PerpLayers],by simp,by simp⟩
    simpa [remainingRank,hN.ne] using hU
  | succ n ih =>
    have hn' : n < N := hn
    have hn0 : 256 * 2^n ≤ r := le_trans (by gcongr) hr
    have hdim : layerDim r N n + 256 * 2^n = Module.finrank ℝ U := by
      rw [hU,remainingRank,layerDim]
      split
      · omega
      · rw [pow_succ]; omega
    have hc := hv n hn'
    obtain ⟨W,hWU,hWV,hw,hleft⟩ :=
      find_slice U (V n) (d := layerDim r N n) (by omega)
    let L := (U ⊓ Wᗮ : Submodule ℝ (Eucl r))
    have hl : Module.finrank ℝ L = remainingRank r N n := by
      rw [remainingRank,if_neg hn'.ne]
      unfold L
      omega
    obtain ⟨F,E,hF,hFL,horth,hE,hpow⟩ := ih hn'.le L hl
    let D := fun j => if j = n then W else E j
    have hDn : D n = W := if_pos rfl
    have hDj (j : ℕ) (hj : j < n) : D j = E j := if_neg hj.ne
    have hsub : L ≤ U := inf_le_left
    have hmem {j} (hj : j < n) {x} (hx : x ∈ D j) : x ∈ Wᗮ := by
      rw [hDj _ hj] at hx
      exact ((hE _ hj).1 hx).2
    refine ⟨F,D,hF,hFL.trans hsub,?_,?_,?_⟩
    · intro i hi j hj hij x hx y hy
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj|rfl
        · rw [hDj i hi] at hx
          rw [hDj j hj] at hy
          exact horth i hi j hj hij x hx y hy
        · rw [hDn] at hy
          rw [real_inner_comm]
          exact (Submodule.mem_orthogonal _ _).mp (hmem hi hx) y hy
      · have hj' : j < i := by omega
        rw [hDn] at hx
        exact (Submodule.mem_orthogonal _ _).mp (hmem hj' hy) x hx
    · intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj|rfl
      · rw [hDj j hj]
        exact ⟨(hE j hj).1.trans hsub,(hE j hj).2⟩
      · rw [hDn]
        exact ⟨hWU,hWV,hw⟩
    · intro y
      have hs : (∑ j ∈ Finset.range n, ‖(D j).starProjection y‖^2) =
          ∑ j ∈ Finset.range n, ‖(E j).starProjection y‖^2 :=
        Finset.sum_congr rfl fun j hj => by rw [hDj j (Finset.mem_range.mp hj)]
      rw [henergy U W hWU y, Finset.sum_range_succ, hs, hDn, hpow y]
      ring

end Projection
