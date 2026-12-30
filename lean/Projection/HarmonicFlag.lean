-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerChromatic.Defs

public import Projection.Orthant

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r : ℕ}

/-- The change positions of a sign sequence. -/
def changes (s : Sign r) : Finset (Fin r) :=
  Finset.univ.filter fun i => ∃ j : Fin r, j.val + 1 = i.val ∧ s j ≠ s i

def runs (s : Sign r) := (changes s).card + 1

def flagEval (δ : ℝ) (x : Eucl r) (i : Fin r) :=
  ∑ j : Fin r, (δ^(i.val+1))^j.val * x j

def termAt (δ : ℝ) (x : Eucl r) (i j : Fin r) :=
  (δ^(i.val+1))^j.val * x j

def Matches (s : Bool) (a : ℝ) := if s then 0 < a else a < 0

def signFactor (s : Bool) : ℝ := if s then 1 else -1

def splitWidth (r : ℕ) := 8 * log (2*r)

def phaseWeight (s : Sign r) := splitWidth r * runs s

def tailPart (s : Sign r) (v : Eucl r) (i : Fin r) :=
  if phaseWeight s < (i.val+1:ℝ) then v i else 0

def tailLength (s : Sign r) (v : Eucl r) :=
  √(∑ i, tailPart s v i ^ 2)

def coefficient (s : Sign r) (v : Eucl r) (i : Fin r) :=
  phaseWeight s * tailPart s v i / (tailLength s v * √(i.val+1:ℝ))

def signedSum (a : Fin r → ℝ) (s : Sign r) := ∑ i, signFactor (s i) * a i

def flagLimit (v : Sign r → Eucl r) :=
  ∀ s, ‖v s‖ = 1 ∧ ∀ i : Fin r, i.val < (changes s).card → v s i = 0

def headSet (s : Sign r) :=
  Finset.univ.filter fun i : Fin r =>
    (changes s).card ≤ i.val ∧ (i.val+1:ℝ) ≤ phaseWeight s

def testVector (s : Sign r) : Eucl r :=
  WithLp.toLp 2 (fun i => signFactor (s i) / √(i.val+1:ℝ))

end Projection
