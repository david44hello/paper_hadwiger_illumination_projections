-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerChromatic.Defs

public import Projection.Direction
public import Projection.Collapsed

@[expose] public section
noncomputable section

open Set Filter MeasureTheory HadwigerChromatic
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {n : ℕ}

variable {P : Euc (n+1) →ₗ[ℝ] Euc n} {Q : Set (Euc (n+1))} {B : Set (Euc n)}

@[simp] theorem IntervalHull.mem_singles (H : IntervalHull P Q B) (p : vertSet B) :
    p ∈ H.singles ↔ ¬ 0 < width P Q p.1 := by
  letI : Fintype (vertSet B) := H.basePoly.extremePoints_finite.fintype
  exact Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ p,h⟩⟩

def orient (v : LinearMap.ker P) (s : Bool) := if s then -v else v

def CanMove (Q : Set (Euc (n+1))) (z : Euc (n+1)) (d : Euc (n+1)) : Prop :=
  ∃ t : ℝ, 0 < t ∧ z + t • d ∈ Q

def Marked {V : Type} (Z T : Finset V) (χ : V → Bool) (x : V) (p : Bool) :=
  x ∈ Z ∧ (x ∈ T ∨ χ x = p)

def PairSource {b : ℕ} (B : Set (Euc n)) (color : vertSet B → Bool)
    (ec : Fin b → Bool) (ed : Fin b → Euc n) : Prop :=
  ∀ u v : vertSet B, u ≠ v → color u = color v →
    (∃ r t : vertSet B, r ≠ t ∧ color r ≠ color u ∧ color t ≠ color u ∧
      r.1 ∈ minExposedFace B (half u.1 v.1) ∧ t.1 ∈ minExposedFace B (half u.1 v.1)) ∨
    ∃ i, ec i ≠ color u ∧ Illuminates B (ed i) (half u.1 v.1)

def Survives {b : ℕ} (B : Set (Euc n)) (color : vertSet B → Bool)
    (ec : Fin b → Bool) (ed : Fin b → Euc n) (D : Finset (vertSet B × Bool)) : Prop :=
  ∀ u v : vertSet B, u ≠ v → ∀ p, (u,p) ∉ D → (v,p) ∉ D → ∀ c,
    (∃ r : vertSet B, (r,p) ∉ D ∧ color r = c ∧ r.1 ∈ minExposedFace B (half u.1 v.1)) ∨
    ∃ i, ec i = c ∧ Illuminates B (ed i) (half u.1 v.1)

end Projection
