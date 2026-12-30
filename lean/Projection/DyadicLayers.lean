-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.CodimMany
public import Projection.UnitGrid
public import Projection.SampleStages

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r : ℕ}

def decay (i : ℕ) : ℝ := (4/5:ℝ)^i
def cutoff (i : ℕ) : ℝ := (decay i)^2 / 8
def unitScale (i : ℕ) : ℝ := (√(1 + 3 * decay i))⁻¹
def netScale (q i : ℕ) : ℕ := 2^(q-i)
def windowWeight (q i : ℕ) : ℝ :=
  (unitScale i * (1 - ((netScale q i:ℝ)⁻¹)^2 / 2))^2

def layerSpace (e : ℕ → OrthonormalBasis (Fin r) ℝ (Eucl r))
    (w : ℕ → Fin r → ℝ) (t : ℕ) : Submodule ℝ (Eucl r) :=
  ⨅ j ∈ Finset.range (t+1), LowBand (e j) (w j) (cutoff (t-j))

def layerDim (r N t : ℕ) := if t + 1 = N then r - 256 * 2^t else 256 * 2^t

def PerpLayers (E : ℕ → Submodule ℝ (Eucl r)) (N : ℕ) :=
  ∀ i < N, ∀ j < N, i ≠ j → ∀ x ∈ E i, ∀ y ∈ E j, ⟪x,y⟫ = 0

def SphereMesh (V : Submodule ℝ (Eucl r)) (k : ℕ) (D : Finset (Eucl r)) :=
  D.Nonempty ∧ D.card ≤ (2*k+1)^Module.finrank ℝ V ∧ (∀ x ∈ D, x ∈ V ∧ ‖x‖ = 1) ∧
    ∀ y ∈ V, ‖y‖ = 1 → ∃ x ∈ D, ‖y - x‖ ≤ (k:ℝ)⁻¹

def blockVector {q : ℕ} (b : Eucl q) (d : Fin q → Eucl r) :=
  ∑ i, (unitScale i.val * b i) • d i

def LowLoss (P : Module.End ℝ (Eucl r)) (V : Submodule ℝ (Eucl r)) (i : ℕ) :=
  ∀ x ∈ V, ⟪P x,x⟫ ≤ cutoff i * ‖x‖^2

theorem decay_bounds (i : ℕ) : 0 < decay i ∧ decay i ≤ 1 :=
  ⟨pow_pos (by norm_num : (0:ℝ) < 4/5) i,pow_le_one₀ (by norm_num) (by norm_num)⟩

theorem cutoff_bounds (i : ℕ) : 0 < cutoff i ∧ cutoff i ≤ 1/8 := by
  unfold cutoff
  have h := decay_bounds i
  exact ⟨by have := h.1; positivity, by nlinarith [h.1, h.2]⟩

theorem unitScale_bounds (i : ℕ) : 0 < unitScale i ∧ unitScale i ≤ 1 ∧
    (1 + 3 * decay i) * unitScale i ^ 2 = 1 := by
  have hd := (decay_bounds i).1
  unfold unitScale
  refine ⟨by positivity, inv_le_one_of_one_le₀ ?_, ?_⟩
  · simpa using Real.sqrt_le_sqrt (show 1 ≤ 1 + 3 * decay i by linarith)
  · rw [inv_pow,Real.sq_sqrt (by positivity),mul_inv_cancel₀ (by positivity)]

end Projection
