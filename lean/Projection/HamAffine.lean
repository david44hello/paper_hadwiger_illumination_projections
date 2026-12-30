-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Hamming
public import Projection.IntervalHull

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {n : ℕ} {V : Finset (Corner n)} {paint : Corner n → Bool}

open HadwigerChromatic

private lemma transported_apply (φ : Euc n ≃ᵃ[ℝ] Euc n) (x : Euc n) :
    φ x = φ.toAffineMap.linear x + φ 0 := by
  have h : φ.toAffineMap (x +ᵥ (0 : Euc n)) =
      φ.toAffineMap.linear x +ᵥ φ.toAffineMap (0 : Euc n) := by
    rw [AffineMap.map_vadd]
  change φ (x + 0) = φ.toAffineMap.linear x + φ 0 at h
  rwa [add_zero] at h

private lemma transported_combo (φ : Euc n ≃ᵃ[ℝ] Euc n)
    (x y : Euc n) (a b : ℝ) (hab : a + b = 1) :
    φ (a • x + b • y) = a • φ x + b • φ y := by
  rw [transported_apply φ (a • x + b • y), map_add, map_smul, map_smul,
    transported_apply φ x, transported_apply φ y, smul_add, smul_add]
  calc
    _ = (a • φ.toAffineMap.linear x + b • φ.toAffineMap.linear y) +
        (a • φ 0 + b • φ 0) := by
      rw [← add_smul, hab, one_smul]
    _ = _ := by abel

private lemma transported_segment (φ : Euc n ≃ᵃ[ℝ] Euc n)
    (x y z : Euc n) :
    φ z ∈ segment ℝ (φ x) (φ y) ↔ z ∈ segment ℝ x y := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, he⟩
    refine ⟨a, b, ha, hb, hab, ?_⟩
    apply φ.injective
    rw [transported_combo φ x y a b hab]
    exact he
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨a, b, ha, hb, hab, ?_⟩
    rw [transported_combo φ x y a b hab]

private lemma transported_max {B C : Set (Euc n)} (φ : Euc n ≃ᵃ[ℝ] Euc n)
    (he : C = φ '' B) (f : Euc n →ₗ[ℝ] ℝ) (z : Euc n) :
    z ∈ {x ∈ B | ∀ y ∈ B,
      (f.comp φ.toAffineMap.linear) y ≤ (f.comp φ.toAffineMap.linear) x} ↔
    φ z ∈ {x ∈ C | ∀ y ∈ C, f y ≤ f x} := by
  have hle (a b : Euc n) :
      (f.comp φ.toAffineMap.linear) a ≤ (f.comp φ.toAffineMap.linear) b ↔
        f (φ a) ≤ f (φ b) := by
    rw [transported_apply φ a, transported_apply φ b, map_add, map_add]
    simp only [LinearMap.comp_apply]
    constructor <;> intro h <;> linarith
  rw [he]
  constructor
  · rintro ⟨hz, hm⟩
    refine ⟨⟨z, hz, rfl⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact (hle w z).mp (hm w hw)
  · rintro ⟨⟨w, hw, hwz⟩, hm⟩
    have hwz' : w = z := φ.injective hwz
    subst w
    refine ⟨hw, ?_⟩
    intro y hy
    exact (hle y z).mpr (hm (φ y) ⟨y, hy, rfl⟩)

theorem transported_face {B C : Set (Euc n)} (φ : Euc n ≃ᵃ[ℝ] Euc n)
    (he : C = φ '' B) {x y : Euc n} (hx : x ∈ B) (hy : y ∈ B) :
    φ (half x y) = half (φ x) (φ y) ∧
      ∀ z ∈ minExposedFace B (half x y), φ z ∈ minExposedFace C (half (φ x) (φ y)) := by
  have hhalf : φ (half x y) = half (φ x) (φ y) := by
    unfold half
    rw [smul_add, transported_combo φ x y (1/2) (1/2) (by norm_num), smul_add]
  refine ⟨hhalf, ?_⟩
  intro z hz
  rw [← hhalf]
  unfold minExposedFace at hz ⊢
  apply Set.mem_sInter.mpr
  intro F hF
  obtain ⟨⟨_, f, hf⟩, hmem⟩ := hF
  rw [hf] at hmem ⊢
  let G : Set (Euc n) := {w ∈ B | ∀ t ∈ B,
    (f.comp φ.toAffineMap.linear) t ≤ (f.comp φ.toAffineMap.linear) w}
  have hG : IsExposedFace B G := by
    refine ⟨?_, f.comp φ.toAffineMap.linear, rfl⟩
    intro w hw
    exact hw.1
  have hmid : half x y ∈ G :=
    (transported_max φ he f (half x y)).mpr hmem
  have hzG : z ∈ G := Set.mem_sInter.mp hz G ⟨hG, hmid⟩
  exact (transported_max φ he f z).mp hzG

theorem transported_adj {B C : Set (Euc n)} (φ : Euc n ≃ᵃ[ℝ] Euc n)
    (he : C = φ '' B) {p q : vertSet B} {u v : vertSet C}
    (hu : φ p.val = u.val) (hv : φ q.val = v.val)
    (hadj : (polytopeGraph C).Adj u v) : (polytopeGraph B).Adj p q := by
  obtain ⟨hne, f, hf⟩ := hadj
  refine ⟨?_, f.comp φ.toAffineMap.linear, ?_⟩
  · intro hpq
    exact hne (hu.symm.trans ((congrArg φ hpq).trans hv))
  · apply Set.ext
    intro z
    rw [transported_max φ he f z, hf, ← hu, ← hv]
    exact transported_segment φ p.val q.val z

end Projection
