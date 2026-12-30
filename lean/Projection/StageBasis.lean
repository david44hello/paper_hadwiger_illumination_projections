-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.DyadicLayers
public import Projection.CutTrace
public import Projection.LossPositive
public import Projection.EigenData
public import Projection.BandSize
public import Projection.BandEnergy
public import Projection.RaySupport

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r h : ℕ}

theorem loss_trace (A : Forms r) (hh : h ≤ r) :
    LinearMap.trace ℝ (Eucl r) (loss A h) = h := by
  let F := Finset.powersetCard h (Finset.univ : Finset (Fin r))
  have hcount : 0 < F.card := by simpa [F] using Nat.choose_pos hh
  have hc : (F.card:ℝ) ≠ 0 := by positivity
  have he : (∑ s ∈ F, LinearMap.trace ℝ (Eucl r) (cutProject A s)) =
      (F.card:ℝ) * ((r:ℝ) - h) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl ?_
    intro s hs
    rw [cut_trace, (Finset.mem_powersetCard.mp hs).2, Nat.cast_sub hh]
  change LinearMap.trace ℝ (Eucl r) (LinearMap.id -
    (F.card:ℝ)⁻¹ • ∑ s ∈ F, cutProject A s) = _
  rw [map_sub, LinearMap.trace_id, map_smul,map_sum,he,smul_eq_mul,← mul_assoc,
    inv_mul_cancel₀ hc,one_mul]
  simp [Eucl]

theorem stage_basis (A : Forms r) (hh : h ≤ r) :
    ∃ (e : OrthonormalBasis (Fin r) ℝ (Eucl r)) (w : Fin r → ℝ),
      (∀ i, w i ∈ Icc 0 1) ∧ (∑ i, w i) = h ∧
        ∀ i, loss A h (e i) = w i • e i := by
  obtain ⟨hs,hp⟩ := loss_positive A h hh
  rw [← loss_trace A hh]
  exact eigen_data hs hp

theorem layer_band_bound (e : ℕ → OrthonormalBasis (Fin r) ℝ (Eucl r))
    (w : ℕ → Fin r → ℝ) (t : ℕ) (hw : ∀ j ≤ t, ∀ i, w j i ∈ Icc 0 1)
    (hs : ∀ j ≤ t, (∑ i, w j i) = (2:ℝ)^j) :
    ((r - Module.finrank ℝ (layerSpace e w t) : ℕ):ℝ) ≤
      ∑ j ∈ Finset.range (t+1), (2:ℝ)^j / cutoff (t-j) := by
  let V := fun j => LowBand (e j) (w j) (cutoff (t-j))
  have hle := codim_many (Finset.range (t+1)) V
  apply le_trans (Nat.cast_le.mpr hle)
  rw [Nat.cast_sum]
  refine Finset.sum_le_sum ?_
  intro j hj
  have hj' : j ≤ t := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [← hs j hj']
  exact low_size _ _ (hw j hj') (cutoff_bounds _).1

end Projection
