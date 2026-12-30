-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.SmallCube

@[expose] public section
noncomputable section

open Set Filter MeasureTheory HadwigerChromatic
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic.ThreeDim
variable {d n : ℕ}

/-- Coordinate deletion after enumerating the retained coordinates first. -/
def retain (d k : ℕ) : Euc (d+k) →ₗ[ℝ] Euc d :=
  { toFun := fun x => WithLp.toLp 2 (fun i : Fin d => x (i.castAdd k))
    map_add' := by intros; ext; rfl
    map_smul' := by intros; ext; rfl }

def retainBits (d k : ℕ) (A : Corner (d+k)) : Corner d :=
  Finset.univ.filter fun i => i.castAdd k ∈ A

def BinaryCoordinates (B : Set (Euc n)) :=
  ∀ x ∈ vertSet B, ∀ i : Fin n, x i = 0 ∨ x i = 1

def Gain (B : Set (Euc n)) (g : ℕ) :=
  ∃ z e : ℕ, StrongMidpointCover B z e ∧ z + e + 2 * (vertSet B).ncard + g ≤ 2 * 2^n

theorem lift_gain (hn : 1 ≤ n) {B : Set (Euc (n+1))} (hB : IsConvexBody B)
    (hp : IsPolytope B) (hb : BinaryCoordinates B) (g : ℕ)
    (hstep : ∀ C : Set (Euc n), C = deleteLast n '' B → IsConvexBody C → IsPolytope C →
      BinaryCoordinates C → Gain C g) : Gain B (2*g) := by
  cases n with
  | zero => omega
  | succ n =>
    have hsub : B ⊆ unitCube (n+1+1) := by
      rw [← hp.convexHull_extremePoints]
      apply convexHull_min _ (witness_unitCube_isConvexBody _).1.1
      intro x hx i
      rcases hb x hx i with he|he <;> simp [he]
    exact strong_lift B hB hp hb hsub g hstep

theorem retain_gain (hd : 1 ≤ d) (k : ℕ) {B : Set (Euc (d+k))}
    (hB : IsConvexBody B) (hp : IsPolytope B) (hb : BinaryCoordinates B)
    {V : Finset (Corner d)} (hV : vertSet (retain d k '' B) = bits '' (V : Set (Corner d)))
    (hi : IndependentMissing V) : Gain B (2^k * (missing V).card) := by
  induction k with
  | zero =>
    have he : retain d 0 '' B = B := by
      have he : ⇑(retain d 0) = id := by funext x; ext i; rfl
      rw [he,Set.image_id]
    rw [he] at hV
    obtain ⟨z,e,hcov,hbudget⟩ := terminal_lists hd hi hB hV
    refine ⟨z,e,hcov,?_⟩
    rw [hV, Set.ncard_image_of_injective _ bits_injective, Set.ncard_coe_finset, pow_zero,one_mul]
    have := count_missing V
    simp only [Nat.add_zero]
    omega
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    apply lift_gain (n := d+k) (by omega) hB hp hb
    intro C he hC hCp hCb
    apply ih hC hCp hCb
    rw [he, Set.image_image]
    exact hV

theorem retain_hull (d k : ℕ) (V : Finset (Corner (d+k))) :
    retain d k '' convexHull ℝ (bits '' (V : Set (Corner (d+k)))) =
      convexHull ℝ (bits '' (↑(V.image (retainBits d k)) : Set (Corner d))) := by
  rw [LinearMap.image_convexHull, Finset.coe_image,Set.image_image,Set.image_image]
  have he : (retain d k) ∘ bits = bits ∘ retainBits d k := by
    funext A; ext i
    change (if i.castAdd k ∈ A then (1:ℝ) else 0) = if i ∈ retainBits d k A then 1 else 0
    simp [retainBits]
  exact congrArg (convexHull ℝ) (congrArg (fun f => f '' (V : Set (Corner (d+k)))) he)

theorem deletion_lists (hd : 1 ≤ d) (k : ℕ)
    {V : Finset (Corner (d+k))} {B Q : Set (Euc (d+k))}
    (hB : IsConvexBody B) (hull : B = convexHull ℝ (bits '' (V : Set (Corner (d+k)))))
    (φ : Euc (d+k) ≃ᵃ[ℝ] Euc (d+k)) (hφ : Q = φ '' B)
    (hi : IndependentMissing (V.image (retainBits d k))) :
    IsPolytope Q ∧ ∃ b, HasTwoListBaseCover Q b ∧
      2 * (vertSet Q).ncard + b + 2^k * (missing (V.image (retainBits d k))).card ≤
        2 * 2^(d+k) := by
  have hb : BinaryCoordinates B := by
    intro x hx i
    rw [hull,binary_vertices] at hx
    obtain ⟨A,_,rfl⟩ := hx
    by_cases h : i ∈ A <;> simp [bits,h]
  have hp : IsPolytope B := ⟨V.image bits, by rwa [Finset.coe_image]⟩
  have hq : IsPolytope (Q) := by
    obtain ⟨S,hs⟩ := hp
    refine ⟨S.image φ, ?_⟩
    rw [hφ,hs,Finset.coe_image]
    exact AffineMap.image_convexHull φ.toAffineMap _
  have hv : vertSet (retain d k '' B) =
      bits '' (↑(V.image (retainBits d k)) : Set (Corner d)) := by
    rw [hull,retain_hull,binary_vertices]
  obtain ⟨z,e,hcov,hbudget⟩ := retain_gain hd k hB hp hb hv hi
  have hmark := marked_of_strongMidpoint (by omega) hB hp hcov
  obtain ⟨b,hb',hl⟩ := twoList_of_marked (marked_affine φ hmark)
  rw [← hφ] at hl
  refine ⟨hq,b,hl,?_⟩
  rw [hφ, affine_vertex_set', Set.ncard_image_of_injective _ φ.injective]
  omega

/-- Quantitative deletion estimate, with k deleted coordinates. The
original binary realization can use any ordering of its coordinates. -/
theorem deletion_saving (hd : 1 ≤ d) (k : ℕ)
    (P : Euc (d+k+1) →ₗ[ℝ] Euc (d+k)) (hP : Function.Surjective P)
    {K : Set (Euc (d+k+1))} (hK : IsConvexBody K)
    {V : Finset (Corner (d+k))} {B : Set (Euc (d+k))}
    (hB : IsConvexBody B) (hull : B = convexHull ℝ (bits '' (V : Set (Corner (d+k)))))
    (φ : Euc (d+k) ≃ᵃ[ℝ] Euc (d+k)) (hφ : P '' K = φ '' B)
    (hi : IndependentMissing (V.image (retainBits d k))) :
    illuminationNumber K + 2^k * (missing (V.image (retainBits d k))).card +
      (shortCount P K + 1) / 2 ≤ 2^(d+k+1) := by
  obtain ⟨hq,b,hl,hcost⟩ := deletion_lists hd k hB hull φ hφ hi
  have hbound := lift_two_lists P hP hK hq hl
  rw [pow_succ]
  omega

end Projection
