-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.BandTarget
public import Projection.MeshSpace
public import Projection.LossCross
public import Projection.LayerCost
public import Projection.LayerDimension

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r q h : ℕ} {A : Forms r}
    {e : OrthonormalBasis (Fin r) ℝ (Eucl r)} {w : Fin r → ℝ}

/-- The weight keeps the inverse under the unit norm budget, even
when the average loss operator does not preserve individual layers. -/
theorem block_feasible (hh : h ≤ r)
    (he : ∀ i, loss A h (e i) = w i • e i) (hw : ∀ i, w i ∈ Icc 0 1)
    (b : Eucl q) (hb : ‖b‖ = 1) (d : Fin q → Eucl r) (hd : ∀ i, ‖d i‖ = 1)
    (ho : Pairwise fun i j => ⟪d i,d j⟫ = 0)
    (hl : ∀ i, d i ∈ LowBand e w (cutoff i.val)) :
    Feasible A h (blockVector b d) := by
  let x := fun i : Fin q => (unitScale i.val * b i) • d i
  have hx (i : Fin q) : x i ∈ LowBand e w (cutoff i.val) :=
    (LowBand e w (cutoff i.val)).smul_mem _ (hl i)
  have ho' : Pairwise fun i j => ⟪x i,x j⟫ = 0 := by
    intro i j hij
    simp [x,real_inner_smul_left,inner_smul_right,ho hij]
  have hm : (∑ i, x i) ∈ LowBand e w (1/8) := by
    apply Submodule.sum_mem
    intro i _
    change ∀ k, 1 / 8 < w k → ⟪e k, x i⟫ = 0
    exact fun k hk => hx i k ((cutoff_bounds _).2.trans_lt hk)
  apply band_feasible he hw hm
  obtain ⟨hs,hp⟩ := loss_positive A h hh
  have hc := fun i j => loss_cross hs (fun x => (hp x).1)
    (low_energy he (hx i)) (low_energy he (hx j))
  exact (band_sum x ho' hc).trans_eq (block_price b hb d hd)

def StageAxes (A : Forms r) (N : ℕ)
    (e : ℕ → OrthonormalBasis (Fin r) ℝ (Eucl r)) (w : ℕ → Fin r → ℝ) :=
  ∀ j < N, (∀ i, w j i ∈ Icc 0 1) ∧ (∑ i, w j i) = (2:ℝ)^j ∧
    ∀ i, loss A (2^j) (e j i) = w j i • e j i

theorem stage_axes (A : Forms r) {N : ℕ} (hr : 2^N ≤ r) :
    ∃ e w, StageAxes A N e w := by
  have h (j : ℕ) : min (2^j) r ≤ r := min_le_right _ _
  choose e w he using fun j => stage_basis A (h j)
  refine ⟨e,w,fun j hj => ?_⟩
  have he' := he j
  rw [min_eq_left (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hj.le) hr)] at he'
  push_cast at he'
  exact he'

theorem room_for_layer {N : ℕ}
    {E : ℕ → OrthonormalBasis (Fin r) ℝ (Eucl r)} {W : ℕ → Fin r → ℝ}
    (hs : StageAxes A N E W) (t : ℕ) (ht : t < N) :
    r - Module.finrank ℝ (layerSpace E W t) ≤ 256 * 2^t := by
  have h := layer_band_bound E W t (fun j hj => (hs j (hj.trans_lt ht)).1)
    (fun j hj => (hs j (hj.trans_lt ht)).2.1)
  exact_mod_cast h.trans (layer_cost t)

end Projection
