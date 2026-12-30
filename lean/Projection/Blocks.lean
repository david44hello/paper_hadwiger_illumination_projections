-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerChromatic.Defs

public import Projection.Orthant
public import Projection.BlockCost
public import Projection.Flag

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

/-- Choose one representative from each antipodal pair of directions. -/
def BlockNet {k : ℕ} (U : Finset (Eucl k)) (C : ℝ) : Prop :=
  (∀ x ∈ U, ‖x‖ = 1) ∧
    ∀ y : Eucl k, ∃ x ∈ U, ‖y‖^2 ≤ C * ⟪y,x⟫^2

def ReverseIndex {r h k : ℕ} (hk : h+k ≤ r) (i : Fin k) : Fin r :=
  ⟨r - (h+1+i.val),by omega⟩

def embedBlock {r h k : ℕ} (e : OrthonormalBasis (Fin r) ℝ (Eucl r))
    (hk : h+k ≤ r) (x : Eucl k) : Eucl r :=
  ∑ i : Fin k, x i • e (ReverseIndex hk i)

def energy {r : ℕ} (e : OrthonormalBasis (Fin r) ℝ (Eucl r)) (h : ℕ)
    (y : Eucl r) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin r => r ≤ h + i.val), ⟪y,e i⟫^2

/-- Prescribed opposite pairs. Only a representative of each pair is stored. -/
def Cells {r : ℕ} (A : Forms r) (S : Finset (Sign r × Eucl r)) : Prop :=
  (∀ u ∈ S, InClosedCell A u.1 u.2) ∧
  (∀ u ∈ S, ∀ v ∈ S, u.1 = v.1 → u = v) ∧
  (∀ u ∈ S, ∀ v ∈ S, u.1 ≠ opposite v.1)

def Controls {r : ℕ} (e : OrthonormalBasis (Fin r) ℝ (Eucl r))
    (h : ℕ) (S : Finset (Sign r × Eucl r)) (C : ℝ) : Prop :=
  ∀ (y : Eucl r) (t : ℝ), (∀ u ∈ S, ⟪y,u.2⟫^2 ≤ t^2) →
    energy e h y ≤ C * t^2

end Projection
