-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerChromatic.Defs
public import HadwigerChromatic.Core.Basic
public import HadwigerChromatic.Core.Witnesses
public import HadwigerChromatic.Core.Parallelotope
public import HadwigerChromatic.Core.FiberTilt
public import HadwigerChromatic.Core.DanzerGrunbaum
public import HadwigerChromatic.Core.PlanarCross
public import HadwigerChromatic.Core.FiberTiltBridge
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import HadwigerChromatic.ThreeDim.ClosedCapTower
public import Mathlib.Tactic

/-!
# Theorem 10.1 (`thm:closed-cap`): Rigid Hexagonal Bipyramids and Closed-Cap Illumination

Proves Section 12 (`sec:closed-cap`, including Lemmas `lem:deform` and `lem:schutte`) and the
binary-cube-tower two-list base cover bound of the paper (version 1).
-/

open Set Finset Filter Topology
open scoped RealInnerProductSpace Classical

@[expose] public section

namespace HadwigerChromatic.ThreeDim

/-! ## Section 1: Explicit 3D Geometry, Orthonormal Frames, and Part (a) -/

section PartA

/-- Construct a `LinearIsometryEquiv` on `Euc 3` from three orthonormal vectors `e₀, e₁, e₂`. -/
private noncomputable def frameEquiv3 (e₀ e₁ e₂ : Euc 3)
    (h0 : ‖e₀‖ = 1) (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1)
    (h01 : inner ℝ e₀ e₁ = 0) (h02 : inner ℝ e₀ e₂ = 0) (h12 : inner ℝ e₁ e₂ = 0) :
    Euc 3 ≃ₗᵢ[ℝ] Euc 3 := by
  let f : Euc 3 →ₗ[ℝ] Euc 3 :=
    { toFun := fun x => x 0 • e₀ + x 1 • e₁ + x 2 • e₂
      map_add' := fun x y => by simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := fun c x => by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, smul_add] }
  let g : Euc 3 →ₗ[ℝ] Euc 3 :=
    { toFun := fun y => WithLp.toLp 2 ![inner ℝ e₀ y, inner ℝ e₁ y, inner ℝ e₂ y]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [inner_add_right]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [inner_smul_right] }
  have h10 : inner ℝ e₁ e₀ = 0 := by rw [real_inner_comm]; exact h01
  have h20 : inner ℝ e₂ e₀ = 0 := by rw [real_inner_comm]; exact h02
  have h21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm]; exact h12
  have h00 : inner ℝ e₀ e₀ = 1 := by rw [real_inner_self_eq_norm_sq, h0, one_pow]
  have h11 : inner ℝ e₁ e₁ = 1 := by rw [real_inner_self_eq_norm_sq, h1, one_pow]
  have h22 : inner ℝ e₂ e₂ = 1 := by rw [real_inner_self_eq_norm_sq, h2, one_pow]
  have hgf : g.comp f = LinearMap.id := by
    ext x i
    fin_cases i <;>
      simp [g, f, inner_add_right, inner_smul_right, h0, h1, h2, h01, h02, h12, h10, h20, h21]
  have hfg : f.comp g = LinearMap.id := by
    have hsurj : Function.Surjective f := by
      have hinj : Function.Injective f := by
        intro x y hxy
        have h := LinearMap.congr_fun hgf x
        have h' := LinearMap.congr_fun hgf y
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at h h'
        rw [← h, ← h', hxy]
      exact LinearMap.injective_iff_surjective.mp hinj
    ext y
    obtain ⟨x, rfl⟩ := hsurj y
    have h := LinearMap.congr_fun hgf x
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h ⊢
    rw [h]
  have hnorm : ∀ x : Euc 3, ‖f x‖ = ‖x‖ := by
    intro x
    have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      change inner ℝ (x 0 • e₀ + x 1 • e₁ + x 2 • e₂) (x 0 • e₀ + x 1 • e₁ + x 2 • e₂) = _
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, h00, h11, h22, h01, h02, h12, h10, h20, h21, Real.norm_eq_abs, sq_abs]
      ring
    nlinarith [norm_nonneg (f x), norm_nonneg x]
  exact
    { toLinearEquiv := LinearEquiv.ofLinear f g hfg hgf
      norm_map' := hnorm }

private lemma frameEquiv3_apply (e₀ e₁ e₂ : Euc 3)
    (h0 : ‖e₀‖ = 1) (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1)
    (h01 : inner ℝ e₀ e₁ = 0) (h02 : inner ℝ e₀ e₂ = 0) (h12 : inner ℝ e₁ e₂ = 0)
    (x : Euc 3) :
    frameEquiv3 e₀ e₁ e₂ h0 h1 h2 h01 h02 h12 x = x 0 • e₀ + x 1 • e₁ + x 2 • e₂ := rfl

/-- Any linear isometry equivalence on `Euc 3` has determinant `1` or `-1`. -/
private lemma det_eq_one_or_neg_one (U : Euc 3 ≃ₗᵢ[ℝ] Euc 3) :
    LinearMap.det U.toLinearMap = 1 ∨ LinearMap.det U.toLinearMap = -1 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let M : Matrix (Fin 3) (Fin 3) ℝ := LinearMap.toMatrix b b U.toLinearMap
  have hdet : LinearMap.det U.toLinearMap = M.det := (LinearMap.det_toMatrix b U.toLinearMap).symm
  have hMTM : M.transpose * M = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    have hcol : ∀ k : Fin 3, (M k i) = (U (b i)) k := by
      intro k
      have h1 := LinearMap.toMatrix_apply b b U.toLinearMap k i
      simpa [M, b] using h1
    have hcol' : ∀ k : Fin 3, (M k j) = (U (b j)) k := by
      intro k
      have h1 := LinearMap.toMatrix_apply b b U.toLinearMap k j
      simpa [M, b] using h1
    simp_rw [hcol, hcol']
    have hinner : ∑ k : Fin 3, U (b i) k * U (b j) k = inner ℝ (U (b i)) (U (b j)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, mul_comm]
    rw [hinner, U.inner_map_map]
    change inner ℝ ((EuclideanSpace.basisFun (Fin 3) ℝ) i) ((EuclideanSpace.basisFun (Fin 3) ℝ) j) = _
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, real_inner_self_eq_norm_sq,
        (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 i, one_pow]
    · rw [if_neg hij]
      exact (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.2 hij
  have hsq : M.det ^ 2 = 1 := by
    calc M.det ^ 2 = M.det * M.det := sq M.det
      _ = M.transpose.det * M.det := by rw [Matrix.det_transpose]
      _ = (M.transpose * M).det := (Matrix.det_mul _ _).symm
      _ = (1 : Matrix (Fin 3) (Fin 3) ℝ).det := by rw [hMTM]
      _ = 1 := Matrix.det_one
  rw [hdet]
  exact sq_eq_one_iff.mp hsq

/-- Given an orthonormal frame `(e₀, e₁, e₂)` in `Euc 3`, either `(e₀, e₁, e₂)` or `(e₀, -e₁, e₂)`
defines a rotation (`IsRotation3`). -/
private lemma exists_frame_rotation3 (e₀ e₁ e₂ : Euc 3)
    (h0 : ‖e₀‖ = 1) (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1)
    (h01 : inner ℝ e₀ e₁ = 0) (h02 : inner ℝ e₀ e₂ = 0) (h12 : inner ℝ e₁ e₂ = 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∃ U : Euc 3 ≃ₗᵢ[ℝ] Euc 3, IsRotation3 U ∧
        ∀ x : Euc 3, U x = x 0 • e₀ + x 1 • (s • e₁) + x 2 • e₂ := by
  let U₁ := frameEquiv3 e₀ e₁ e₂ h0 h1 h2 h01 h02 h12
  rcases det_eq_one_or_neg_one U₁ with hpos | hneg
  · exact ⟨1, Or.inl rfl, U₁, hpos, fun x => by simp [U₁, frameEquiv3_apply]⟩
  · let U₂ := frameEquiv3 e₀ (-e₁) e₂ h0 (by rw [norm_neg, h1]) h2
      (by rw [inner_neg_right, h01, neg_zero]) h02 (by rw [inner_neg_left, h12, neg_zero])
    let R : Euc 3 ≃ₗᵢ[ℝ] Euc 3 :=
      frameEquiv3 (WithLp.toLp 2 ![1, 0, 0]) (WithLp.toLp 2 ![0, -1, 0]) (WithLp.toLp 2 ![0, 0, 1])
        (by rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three])
        (by rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three])
        (by rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three])
        (by rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three])
        (by rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three])
        (by rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three])
    have hcomp : U₂.toLinearMap = U₁.toLinearMap.comp R.toLinearMap := by
      ext x i
      change (U₂ x) i = (U₁ (R x)) i
      simp only [U₂, U₁, R, frameEquiv3_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, PiLp.neg_apply]
      ring
    have hdetR : LinearMap.det R.toLinearMap = -1 := by
      let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      rw [← LinearMap.det_toMatrix b R.toLinearMap, Matrix.det_fin_three]
      have hM : ∀ i j : Fin 3, LinearMap.toMatrix b b R.toLinearMap i j = (R (b j)) i := by
        intro i j; simpa [b] using LinearMap.toMatrix_apply b b R.toLinearMap i j
      simp [hM, R, frameEquiv3_apply, b]
    have hdet2 : IsRotation3 U₂ := by
      unfold IsRotation3
      rw [hcomp, LinearMap.det_comp, hneg, hdetR]
      norm_num
    exact ⟨-1, Or.inr rfl, U₂, hdet2, fun x => by simp [U₂, frameEquiv3_apply]⟩

/-- Rotation around the `x`-axis by angle `θ`. -/
private noncomputable def rotX (θ : ℝ) : Euc 3 ≃ₗᵢ[ℝ] Euc 3 :=
  frameEquiv3
    (WithLp.toLp 2 ![1, 0, 0])
    (WithLp.toLp 2 ![0, Real.cos θ, Real.sin θ])
    (WithLp.toLp 2 ![0, -Real.sin θ, Real.cos θ])
    (by rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three])
    (by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Real.norm_eq_abs, sq_abs, abs_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_add]
      rw [Real.cos_sq_add_sin_sq, Real.sqrt_one])
    (by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Real.norm_eq_abs, sq_abs, abs_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_add, neg_sq]
      rw [Real.sin_sq_add_cos_sq, Real.sqrt_one])
    (by rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three])
    (by rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three])
    (by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_three]; ring)

private lemma isRotation3_rotX (θ : ℝ) : IsRotation3 (rotX θ) := by
  unfold IsRotation3
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b (rotX θ).toLinearMap, Matrix.det_fin_three]
  have hM : ∀ i j : Fin 3, LinearMap.toMatrix b b (rotX θ).toLinearMap i j = (rotX θ (b j)) i := by
    intro i j; simpa [b] using LinearMap.toMatrix_apply b b (rotX θ).toLinearMap i j
  have hb0 : b 0 = WithLp.toLp 2 ![1, 0, 0] := by ext i; fin_cases i <;> simp [b]
  have hb1 : b 1 = WithLp.toLp 2 ![0, 1, 0] := by ext i; fin_cases i <;> simp [b]
  have hb2 : b 2 = WithLp.toLp 2 ![0, 0, 1] := by ext i; fin_cases i <;> simp [b]
  simp_rw [hM, hb0, hb1, hb2]
  simp only [rotX, frameEquiv3_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, zero_mul, one_mul, add_zero, zero_add, mul_zero, sub_zero, mul_neg,
    sub_neg_eq_add]
  have h1 : Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1 := by
    have := Real.cos_sq_add_sin_sq θ; nlinarith
  linarith

private lemma isRotation3_trans {U V : Euc 3 ≃ₗᵢ[ℝ] Euc 3}
    (hU : IsRotation3 U) (hV : IsRotation3 V) : IsRotation3 (U.trans V) := by
  unfold IsRotation3 at hU hV ⊢
  change LinearMap.det (V.toLinearMap.comp U.toLinearMap) = 1
  rw [LinearMap.det_comp, hV, hU, mul_one]

/-- Explicit trigonometric values for `regHexBipyramid` equatorial vertices `k ∈ Fin 6`. -/
private lemma cos_sin_hex (k : Fin 6) :
    (k = 0 ∧ Real.cos ((k : ℝ) * Real.pi / 3) = 1 ∧ Real.sin ((k : ℝ) * Real.pi / 3) = 0) ∨
    (k = 1 ∧ Real.cos ((k : ℝ) * Real.pi / 3) = 1 / 2 ∧ Real.sin ((k : ℝ) * Real.pi / 3) = Real.sqrt 3 / 2) ∨
    (k = 2 ∧ Real.cos ((k : ℝ) * Real.pi / 3) = -1 / 2 ∧ Real.sin ((k : ℝ) * Real.pi / 3) = Real.sqrt 3 / 2) ∨
    (k = 3 ∧ Real.cos ((k : ℝ) * Real.pi / 3) = -1 ∧ Real.sin ((k : ℝ) * Real.pi / 3) = 0) ∨
    (k = 4 ∧ Real.cos ((k : ℝ) * Real.pi / 3) = -1 / 2 ∧ Real.sin ((k : ℝ) * Real.pi / 3) = -Real.sqrt 3 / 2) ∨
    (k = 5 ∧ Real.cos ((k : ℝ) * Real.pi / 3) = 1 / 2 ∧ Real.sin ((k : ℝ) * Real.pi / 3) = -Real.sqrt 3 / 2) := by
  rcases k with ⟨k, hk⟩
  interval_cases k
  · left; refine ⟨rfl, ?_, ?_⟩ <;> simp
  · right; left; refine ⟨rfl, ?_, ?_⟩
    · simp [Real.cos_pi_div_three]
    · simp [Real.sin_pi_div_three]
  · right; right; left; refine ⟨rfl, ?_, ?_⟩
    · change Real.cos ((2 : ℝ) * Real.pi / 3) = -1 / 2
      have h : (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
    · change Real.sin ((2 : ℝ) * Real.pi / 3) = Real.sqrt 3 / 2
      have h : (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [h, Real.sin_pi_sub, Real.sin_pi_div_three]
  · right; right; right; left; refine ⟨rfl, ?_, ?_⟩
    · change Real.cos ((3 : ℝ) * Real.pi / 3) = -1
      have h : (3 : ℝ) * Real.pi / 3 = Real.pi := by ring
      rw [h, Real.cos_pi]
    · change Real.sin ((3 : ℝ) * Real.pi / 3) = 0
      have h : (3 : ℝ) * Real.pi / 3 = Real.pi := by ring
      rw [h, Real.sin_pi]
  · right; right; right; right; left; refine ⟨rfl, ?_, ?_⟩
    · change Real.cos ((4 : ℝ) * Real.pi / 3) = -1 / 2
      have h : (4 : ℝ) * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
      rw [h, Real.cos_add_pi, Real.cos_pi_div_three]; ring
    · change Real.sin ((4 : ℝ) * Real.pi / 3) = -Real.sqrt 3 / 2
      have h : (4 : ℝ) * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
      rw [h, Real.sin_add_pi, Real.sin_pi_div_three]; ring
  · right; right; right; right; right; refine ⟨rfl, ?_, ?_⟩
    · change Real.cos ((5 : ℝ) * Real.pi / 3) = 1 / 2
      have h : (5 : ℝ) * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 := by ring
      rw [h, Real.cos_two_pi_sub, Real.cos_pi_div_three]
    · change Real.sin ((5 : ℝ) * Real.pi / 3) = -Real.sqrt 3 / 2
      have h : (5 : ℝ) * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 := by ring
      rw [h, Real.sin_two_pi_sub, Real.sin_pi_div_three]; ring

/-- Explicit trigonometric values for `regHexBipyramidNormals` angles `((k : ℝ) + 1/2) * π / 3`. -/
private lemma cos_sin_hex_mid (k : Fin 6) :
    (k = 0 ∧ Real.cos (((k : ℝ) + 1 / 2) * Real.pi / 3) = Real.sqrt 3 / 2 ∧
      Real.sin (((k : ℝ) + 1 / 2) * Real.pi / 3) = 1 / 2) ∨
    (k = 1 ∧ Real.cos (((k : ℝ) + 1 / 2) * Real.pi / 3) = 0 ∧
      Real.sin (((k : ℝ) + 1 / 2) * Real.pi / 3) = 1) ∨
    (k = 2 ∧ Real.cos (((k : ℝ) + 1 / 2) * Real.pi / 3) = -Real.sqrt 3 / 2 ∧
      Real.sin (((k : ℝ) + 1 / 2) * Real.pi / 3) = 1 / 2) ∨
    (k = 3 ∧ Real.cos (((k : ℝ) + 1 / 2) * Real.pi / 3) = -Real.sqrt 3 / 2 ∧
      Real.sin (((k : ℝ) + 1 / 2) * Real.pi / 3) = -1 / 2) ∨
    (k = 4 ∧ Real.cos (((k : ℝ) + 1 / 2) * Real.pi / 3) = 0 ∧
      Real.sin (((k : ℝ) + 1 / 2) * Real.pi / 3) = -1) ∨
    (k = 5 ∧ Real.cos (((k : ℝ) + 1 / 2) * Real.pi / 3) = Real.sqrt 3 / 2 ∧
      Real.sin (((k : ℝ) + 1 / 2) * Real.pi / 3) = -1 / 2) := by
  rcases k with ⟨k, hk⟩
  interval_cases k
  · left; refine ⟨rfl, ?_, ?_⟩
    · simp only [Nat.cast_zero]
      have h : ((0 : ℝ) + 1 / 2) * Real.pi / 3 = Real.pi / 6 := by ring
      rw [h, Real.cos_pi_div_six]
    · simp only [Nat.cast_zero]
      have h : ((0 : ℝ) + 1 / 2) * Real.pi / 3 = Real.pi / 6 := by ring
      rw [h, Real.sin_pi_div_six]
  · right; left; refine ⟨rfl, ?_, ?_⟩
    · simp only [Nat.cast_one]
      have h : ((1 : ℝ) + 1 / 2) * Real.pi / 3 = Real.pi / 2 := by ring
      rw [h, Real.cos_pi_div_two]
    · simp only [Nat.cast_one]
      have h : ((1 : ℝ) + 1 / 2) * Real.pi / 3 = Real.pi / 2 := by ring
      rw [h, Real.sin_pi_div_two]
  · right; right; left; refine ⟨rfl, ?_, ?_⟩
    · change Real.cos (((2 : ℝ) + 1 / 2) * Real.pi / 3) = -Real.sqrt 3 / 2
      have h : ((2 : ℝ) + 1 / 2) * Real.pi / 3 = Real.pi - Real.pi / 6 := by ring
      rw [h, Real.cos_pi_sub, Real.cos_pi_div_six]; ring
    · change Real.sin (((2 : ℝ) + 1 / 2) * Real.pi / 3) = 1 / 2
      have h : ((2 : ℝ) + 1 / 2) * Real.pi / 3 = Real.pi - Real.pi / 6 := by ring
      rw [h, Real.sin_pi_sub, Real.sin_pi_div_six]
  · right; right; right; left; refine ⟨rfl, ?_, ?_⟩
    · change Real.cos (((3 : ℝ) + 1 / 2) * Real.pi / 3) = -Real.sqrt 3 / 2
      have h : ((3 : ℝ) + 1 / 2) * Real.pi / 3 = Real.pi / 6 + Real.pi := by ring
      rw [h, Real.cos_add_pi, Real.cos_pi_div_six]; ring
    · change Real.sin (((3 : ℝ) + 1 / 2) * Real.pi / 3) = -1 / 2
      have h : ((3 : ℝ) + 1 / 2) * Real.pi / 3 = Real.pi / 6 + Real.pi := by ring
      rw [h, Real.sin_add_pi, Real.sin_pi_div_six]; ring
  · right; right; right; right; left; refine ⟨rfl, ?_, ?_⟩
    · change Real.cos (((4 : ℝ) + 1 / 2) * Real.pi / 3) = 0
      have h : ((4 : ℝ) + 1 / 2) * Real.pi / 3 = Real.pi / 2 + Real.pi := by ring
      rw [h, Real.cos_add_pi, Real.cos_pi_div_two]; ring
    · change Real.sin (((4 : ℝ) + 1 / 2) * Real.pi / 3) = -1
      have h : ((4 : ℝ) + 1 / 2) * Real.pi / 3 = Real.pi / 2 + Real.pi := by ring
      rw [h, Real.sin_add_pi, Real.sin_pi_div_two]
  · right; right; right; right; right; refine ⟨rfl, ?_, ?_⟩
    · change Real.cos (((5 : ℝ) + 1 / 2) * Real.pi / 3) = Real.sqrt 3 / 2
      have h : ((5 : ℝ) + 1 / 2) * Real.pi / 3 = 2 * Real.pi - Real.pi / 6 := by ring
      rw [h, Real.cos_two_pi_sub, Real.cos_pi_div_six]
    · change Real.sin (((5 : ℝ) + 1 / 2) * Real.pi / 3) = -1 / 2
      have h : ((5 : ℝ) + 1 / 2) * Real.pi / 3 = 2 * Real.pi - Real.pi / 6 := by ring
      rw [h, Real.sin_two_pi_sub, Real.sin_pi_div_six]; ring

/-- Closed-form formula for `supportFunc regHexBipyramid y`! -/
private lemma supportFunc_regHexBipyramid (y : Euc 3) :
    supportFunc regHexBipyramid y =
      max |y 2| (max |y 0| (|y 0| / 2 + Real.sqrt 3 / 2 * |y 1|)) := by
  have hne : regHexBipyramid.Nonempty := by
    refine ⟨WithLp.toLp 2 ![0, 0, 1], ?_⟩
    simp [regHexBipyramid]
  unfold supportFunc
  rw [dif_pos hne]
  have hinner3 : ∀ a b c : ℝ, inner ℝ y (WithLp.toLp 2 ![a, b, c]) = y 0 * a + y 1 * b + y 2 * c := by
    intro a b c
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_three]
    ring
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro u hu
    simp only [regHexBipyramid, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and] at hu
    rcases hu with (rfl | rfl) | ⟨k, rfl⟩
    · rw [hinner3]; simp only [mul_zero, add_zero, zero_add, mul_one]
      exact le_trans (le_abs_self (y 2)) (le_max_left _ _)
    · rw [hinner3]; simp only [mul_zero, add_zero, zero_add, mul_neg, mul_one]
      exact le_trans (neg_le_abs (y 2)) (le_max_left _ _)
    · rw [hinner3]; simp only [mul_zero, add_zero]
      rcases cos_sin_hex k with ⟨_, hc, hs⟩ | ⟨_, hc, hs⟩ | ⟨_, hc, hs⟩ | ⟨_, hc, hs⟩ | ⟨_, hc, hs⟩ | ⟨_, hc, hs⟩
      · rw [hc, hs]; simp only [mul_one, mul_zero, add_zero]
        exact le_trans (le_abs_self (y 0)) ((le_max_left _ _).trans (le_max_right _ _))
      · rw [hc, hs]
        have h1 : y 0 * (1 / 2) + y 1 * (Real.sqrt 3 / 2) ≤ |y 0| / 2 + Real.sqrt 3 / 2 * |y 1| := by
          have h0 : y 0 ≤ |y 0| := le_abs_self (y 0)
          have h1' : y 1 ≤ |y 1| := le_abs_self (y 1)
          have hsq : 0 ≤ Real.sqrt 3 / 2 := by positivity
          nlinarith
        exact h1.trans ((le_max_right _ _).trans (le_max_right _ _))
      · rw [hc, hs]
        have h1 : y 0 * (-1 / 2) + y 1 * (Real.sqrt 3 / 2) ≤ |y 0| / 2 + Real.sqrt 3 / 2 * |y 1| := by
          have h0 : -y 0 ≤ |y 0| := neg_le_abs (y 0)
          have h1' : y 1 ≤ |y 1| := le_abs_self (y 1)
          have hsq : 0 ≤ Real.sqrt 3 / 2 := by positivity
          nlinarith
        exact h1.trans ((le_max_right _ _).trans (le_max_right _ _))
      · rw [hc, hs]; simp only [mul_neg, mul_one, mul_zero, add_zero]
        exact le_trans (neg_le_abs (y 0)) ((le_max_left _ _).trans (le_max_right _ _))
      · rw [hc, hs]
        have h1 : y 0 * (-1 / 2) + y 1 * (-Real.sqrt 3 / 2) ≤ |y 0| / 2 + Real.sqrt 3 / 2 * |y 1| := by
          have h0 : -y 0 ≤ |y 0| := neg_le_abs (y 0)
          have h1' : -y 1 ≤ |y 1| := neg_le_abs (y 1)
          have hsq : 0 ≤ Real.sqrt 3 / 2 := by positivity
          nlinarith
        exact h1.trans ((le_max_right _ _).trans (le_max_right _ _))
      · rw [hc, hs]
        have h1 : y 0 * (1 / 2) + y 1 * (-Real.sqrt 3 / 2) ≤ |y 0| / 2 + Real.sqrt 3 / 2 * |y 1| := by
          have h0 : y 0 ≤ |y 0| := le_abs_self (y 0)
          have h1' : -y 1 ≤ |y 1| := neg_le_abs (y 1)
          have hsq : 0 ≤ Real.sqrt 3 / 2 := by positivity
          nlinarith
        exact h1.trans ((le_max_right _ _).trans (le_max_right _ _))
  · have hmem_poleP : WithLp.toLp 2 ![0, 0, (1 : ℝ)] ∈ regHexBipyramid := by simp [regHexBipyramid]
    have hmem_poleN : WithLp.toLp 2 ![0, 0, (-1 : ℝ)] ∈ regHexBipyramid := by simp [regHexBipyramid]
    have hmem_eq : ∀ k : Fin 6, WithLp.toLp 2 ![Real.cos ((k : ℝ) * Real.pi / 3),
        Real.sin ((k : ℝ) * Real.pi / 3), 0] ∈ regHexBipyramid := by
      intro k
      simp only [regHexBipyramid, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      right; exact ⟨k, rfl⟩
    have hle_sup : ∀ u ∈ regHexBipyramid, inner ℝ y u ≤ regHexBipyramid.sup' hne (fun u => inner ℝ y u) :=
      fun u hu => Finset.le_sup' (f := fun u => inner ℝ y u) hu
    have h_abs2 : |y 2| ≤ regHexBipyramid.sup' hne (fun u => inner ℝ y u) := by
      rw [abs_le]
      -- use `max (y 2) (-y 2)`
      have hp := hle_sup _ hmem_poleP
      have hn := hle_sup _ hmem_poleN
      rw [hinner3] at hp hn
      simp only [mul_zero, add_zero, zero_add, mul_one, mul_neg] at hp hn
      exact ⟨by linarith, hp⟩
    have h_abs0 : |y 0| ≤ regHexBipyramid.sup' hne (fun u => inner ℝ y u) := by
      have h0 := hle_sup _ (hmem_eq 0)
      have h3 := hle_sup _ (hmem_eq 3)
      rw [hinner3] at h0 h3
      have hc0 : Real.cos (((0 : Fin 6) : ℝ) * Real.pi / 3) = 1 := by simp
      have hs0 : Real.sin (((0 : Fin 6) : ℝ) * Real.pi / 3) = 0 := by simp
      have hc3 : Real.cos (((3 : Fin 6) : ℝ) * Real.pi / 3) = -1 := by
        have : (((3 : Fin 6) : ℝ) * Real.pi / 3) = Real.pi := by norm_num
        rw [this, Real.cos_pi]
      have hs3 : Real.sin (((3 : Fin 6) : ℝ) * Real.pi / 3) = 0 := by
        have : (((3 : Fin 6) : ℝ) * Real.pi / 3) = Real.pi := by norm_num
        rw [this, Real.sin_pi]
      rw [hc0, hs0] at h0; rw [hc3, hs3] at h3
      simp only [mul_one, mul_zero, add_zero, mul_neg] at h0 h3
      exact abs_le.mpr ⟨by linarith, h0⟩
    have h_comb : |y 0| / 2 + Real.sqrt 3 / 2 * |y 1| ≤
        regHexBipyramid.sup' hne (fun u => inner ℝ y u) := by
      have h1 := hle_sup _ (hmem_eq 1)
      have h2 := hle_sup _ (hmem_eq 2)
      have h4 := hle_sup _ (hmem_eq 4)
      have h5 := hle_sup _ (hmem_eq 5)
      rw [hinner3] at h1 h2 h4 h5
      rcases cos_sin_hex 1 with ⟨h, _, _⟩ | ⟨_, hc1, hs1⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
      · exact absurd h (by decide)
      · rcases cos_sin_hex 2 with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, hc2, hs2⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · rcases cos_sin_hex 4 with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, hc4, hs4⟩ | ⟨h, _, _⟩
          · exact absurd h (by decide)
          · exact absurd h (by decide)
          · exact absurd h (by decide)
          · exact absurd h (by decide)
          · rcases cos_sin_hex 5 with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, hc5, hs5⟩
            · exact absurd h (by decide)
            · exact absurd h (by decide)
            · exact absurd h (by decide)
            · exact absurd h (by decide)
            · exact absurd h (by decide)
            · rw [hc1, hs1] at h1; rw [hc2, hs2] at h2; rw [hc4, hs4] at h4; rw [hc5, hs5] at h5
              rcases le_or_gt 0 (y 0) with hy0 | hy0 <;> rcases le_or_gt 0 (y 1) with hy1 | hy1
              · rw [abs_of_nonneg hy0, abs_of_nonneg hy1]; linarith
              · rw [abs_of_nonneg hy0, abs_of_neg hy1]; linarith
              · rw [abs_of_neg hy0, abs_of_nonneg hy1]; linarith
              · rw [abs_of_neg hy0, abs_of_neg hy1]; linarith
          · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    exact max_le h_abs2 (max_le h_abs0 h_comb)

private lemma R_const_pos : 0 < R_const := Real.sqrt_pos.mpr (by norm_num)

private lemma R_const_sq : R_const ^ 2 = 3 / 7 := Real.sq_sqrt (by norm_num)

/-- Every unit vector `y` satisfies `R_const ≤ supportFunc regHexBipyramid y`, with equality
iff `y ∈ regHexBipyramidNormals`. -/
private lemma supportFunc_regHexBipyramid_ge_and_eq :
    (∀ y : Euc 3, ‖y‖ = 1 → R_const ≤ supportFunc regHexBipyramid y) ∧
    {y : Euc 3 | ‖y‖ = 1 ∧ supportFunc regHexBipyramid y = R_const} =
      (regHexBipyramidNormals : Set (Euc 3)) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hR_eq : R_const = Real.sqrt 3 / Real.sqrt 7 := Real.sqrt_div (by norm_num) 7
  have hge : ∀ y : Euc 3, ‖y‖ = 1 → R_const ≤ supportFunc regHexBipyramid y := by
    intro y hy
    rw [supportFunc_regHexBipyramid]
    have hnorm : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
      have h1 := EuclideanSpace.norm_sq_eq y
      rw [hy, one_pow, Fin.sum_univ_three] at h1
      simp only [Real.norm_eq_abs, sq_abs] at h1
      linarith
    have hM_sq : (3 / 4 : ℝ) * (y 0 ^ 2 + y 1 ^ 2) ≤
        (max |y 0| (|y 0| / 2 + Real.sqrt 3 / 2 * |y 1|)) ^ 2 := by
      by_cases hcmp : |y 0| ≤ Real.sqrt 3 * |y 1|
      · have hle : |y 0| / 2 + Real.sqrt 3 / 2 * |y 1| ≤
            max |y 0| (|y 0| / 2 + Real.sqrt 3 / 2 * |y 1|) := le_max_right _ _
        have hnn : 0 ≤ |y 0| / 2 + Real.sqrt 3 / 2 * |y 1| := by positivity
        have hsq1 : (|y 0| / 2 + Real.sqrt 3 / 2 * |y 1|) ^ 2 ≤
            (max |y 0| (|y 0| / 2 + Real.sqrt 3 / 2 * |y 1|)) ^ 2 := by nlinarith
        have hsq2 : (3 / 4 : ℝ) * (y 0 ^ 2 + y 1 ^ 2) ≤
            (|y 0| / 2 + Real.sqrt 3 / 2 * |y 1|) ^ 2 := by
          have habs0 : |y 0| ^ 2 = y 0 ^ 2 := sq_abs (y 0)
          have habs1 : |y 1| ^ 2 = y 1 ^ 2 := sq_abs (y 1)
          have hprod : 0 ≤ |y 0| * (Real.sqrt 3 * |y 1| - |y 0|) :=
            mul_nonneg (abs_nonneg _) (by linarith)
          nlinarith
        linarith
      · have hle : |y 0| ≤ max |y 0| (|y 0| / 2 + Real.sqrt 3 / 2 * |y 1|) := le_max_left _ _
        have hgt : Real.sqrt 3 * |y 1| < |y 0| := not_le.mp hcmp
        have hsq1 : |y 0| ^ 2 ≤ (max |y 0| (|y 0| / 2 + Real.sqrt 3 / 2 * |y 1|)) ^ 2 := by
          nlinarith only [hle, abs_nonneg (y 0)]
        have hsq2 : (3 / 4 : ℝ) * (y 0 ^ 2 + y 1 ^ 2) ≤ |y 0| ^ 2 := by
          have habs0 : |y 0| ^ 2 = y 0 ^ 2 := sq_abs (y 0)
          have habs1 : |y 1| ^ 2 = y 1 ^ 2 := sq_abs (y 1)
          have h3 : (Real.sqrt 3 * |y 1|) ^ 2 ≤ |y 0| ^ 2 := by
            nlinarith only [hgt, mul_nonneg (Real.sqrt_nonneg 3) (abs_nonneg (y 1)), abs_nonneg (y 0)]
          have h3' : 3 * y 1 ^ 2 ≤ y 0 ^ 2 := by
            rw [mul_pow, hsq3, habs1, habs0] at h3; exact h3
          linarith only [h3', habs0]
        linarith only [hsq1, hsq2]
    by_cases h2 : R_const ≤ |y 2|
    · exact h2.trans (le_max_left _ _)
    · push_neg at h2
      have h2sq : y 2 ^ 2 < 3 / 7 := by
        have habs2 : |y 2| ^ 2 = y 2 ^ 2 := sq_abs (y 2)
        nlinarith [R_const_sq, abs_nonneg (y 2)]
      have hmax_nn : 0 ≤ max |y 0| (|y 0| / 2 + Real.sqrt 3 / 2 * |y 1|) :=
        le_trans (abs_nonneg (y 0)) (le_max_left _ _)
      have hR_le_M : R_const ≤ max |y 0| (|y 0| / 2 + Real.sqrt 3 / 2 * |y 1|) := by
        nlinarith [R_const_sq, R_const_pos]
      exact hR_le_M.trans (le_max_right _ _)
  refine ⟨hge, ?_⟩
  ext y
  simp only [Set.mem_setOf_eq, Finset.mem_coe, regHexBipyramidNormals, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hy, hsup⟩
    rw [supportFunc_regHexBipyramid] at hsup
    have hnorm : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
      have h1 := EuclideanSpace.norm_sq_eq y
      rw [hy, one_pow, Fin.sum_univ_three] at h1
      simp only [Real.norm_eq_abs, sq_abs] at h1
      linarith
    have hy2_le : |y 2| ≤ R_const := hsup ▸ le_max_left _ _
    have hM_le : max |y 0| (|y 0| / 2 + Real.sqrt 3 / 2 * |y 1|) ≤ R_const :=
      hsup ▸ le_max_right _ _
    have hy0_le : |y 0| ≤ R_const := (le_max_left _ _).trans hM_le
    have hcomb_le : |y 0| / 2 + Real.sqrt 3 / 2 * |y 1| ≤ R_const := (le_max_right _ _).trans hM_le
    have habs0 : |y 0| ^ 2 = y 0 ^ 2 := sq_abs (y 0)
    have habs1 : |y 1| ^ 2 = y 1 ^ 2 := sq_abs (y 1)
    have habs2 : |y 2| ^ 2 = y 2 ^ 2 := sq_abs (y 2)
    -- Show `|y 2| = R_const` and `y 0 ^ 2 + y 1 ^ 2 = 4 / 7`.
    have hy2_sq_le : y 2 ^ 2 ≤ 3 / 7 := by nlinarith [R_const_sq, abs_nonneg (y 2)]
    have hM_sq_ge : (3 / 4 : ℝ) * (y 0 ^ 2 + y 1 ^ 2) ≤ 3 / 7 := by
      have hcomb_sq : (|y 0| / 2 + Real.sqrt 3 / 2 * |y 1|) ^ 2 ≤ 3 / 7 := by
        have hnn : 0 ≤ |y 0| / 2 + Real.sqrt 3 / 2 * |y 1| := by positivity
        nlinarith only [hcomb_le, hnn, R_const_sq, R_const_pos]
      have hy0_sq : y 0 ^ 2 ≤ 3 / 7 := by
        nlinarith only [hy0_le, abs_nonneg (y 0), habs0, R_const_sq, R_const_pos]
      by_cases hcmp : |y 0| ≤ Real.sqrt 3 * |y 1|
      · have hprod : 0 ≤ |y 0| * (Real.sqrt 3 * |y 1| - |y 0|) :=
          mul_nonneg (abs_nonneg _) (by linarith only [hcmp])
        have hexp : (|y 0| / 2 + Real.sqrt 3 / 2 * |y 1|) ^ 2 =
            (3 / 4 : ℝ) * (y 0 ^ 2 + y 1 ^ 2) + (1 / 2 : ℝ) * (|y 0| * (Real.sqrt 3 * |y 1| - |y 0|)) := by
          nlinarith only [habs0, habs1, hsq3]
        linarith only [hcomb_sq, hexp, hprod]
      · have hgt : Real.sqrt 3 * |y 1| < |y 0| := not_le.mp hcmp
        have h3 : 3 * y 1 ^ 2 ≤ y 0 ^ 2 := by
          have : (Real.sqrt 3 * |y 1|) ^ 2 ≤ |y 0| ^ 2 := by
            nlinarith only [hgt, mul_nonneg (Real.sqrt_nonneg 3) (abs_nonneg (y 1)), abs_nonneg (y 0)]
          rw [mul_pow, hsq3, habs1, habs0] at this; exact this
        linarith only [hy0_sq, h3]
    have hy2_sq_eq : y 2 ^ 2 = 3 / 7 := by linarith only [hnorm, hy2_sq_le, hM_sq_ge]
    have hy01_sq : y 0 ^ 2 + y 1 ^ 2 = 4 / 7 := by linarith only [hnorm, hy2_sq_eq]
    have hy2_abs : |y 2| = Real.sqrt 3 / Real.sqrt 7 := by
      rw [← hR_eq]
      nlinarith only [habs2, hy2_sq_eq, R_const_sq, R_const_pos, abs_nonneg (y 2)]
    -- Determine `(|y 0|, |y 1|)`: either `(0, 2/√7)` or `(√3/√7, 1/√7)`.
    have hcase01 : (y 0 = 0 ∧ |y 1| = 2 / Real.sqrt 7) ∨
        (|y 0| = Real.sqrt 3 / Real.sqrt 7 ∧ |y 1| = 1 / Real.sqrt 7) := by
      have hcomb_sq : (|y 0| / 2 + Real.sqrt 3 / 2 * |y 1|) ^ 2 ≤ 3 / 7 := by
        have hnn : 0 ≤ |y 0| / 2 + Real.sqrt 3 / 2 * |y 1| := by positivity
        nlinarith only [hcomb_le, hnn, R_const_sq, R_const_pos]
      have hy0_sq : y 0 ^ 2 ≤ 3 / 7 := by
        nlinarith only [hy0_le, abs_nonneg (y 0), habs0, R_const_sq, R_const_pos]
      by_cases hcmp : |y 0| ≤ Real.sqrt 3 * |y 1|
      · have hprod : |y 0| * (Real.sqrt 3 * |y 1| - |y 0|) = 0 := by
          have hnn : 0 ≤ |y 0| * (Real.sqrt 3 * |y 1| - |y 0|) :=
            mul_nonneg (abs_nonneg _) (by linarith only [hcmp])
          have hexp : (|y 0| / 2 + Real.sqrt 3 / 2 * |y 1|) ^ 2 =
              (3 / 4 : ℝ) * (y 0 ^ 2 + y 1 ^ 2) + (1 / 2 : ℝ) * (|y 0| * (Real.sqrt 3 * |y 1| - |y 0|)) := by
            nlinarith only [habs0, habs1, hsq3]
          linarith only [hcomb_sq, hexp, hy01_sq, hnn]
        rcases mul_eq_zero.mp hprod with hy0_zero | hrat
        · left
          have hy0' : y 0 = 0 := abs_eq_zero.mp hy0_zero
          refine ⟨hy0', ?_⟩
          have h1 : |y 1| ^ 2 = (2 / Real.sqrt 7) ^ 2 := by
            rw [div_pow, hsq7, habs1]; nlinarith only [hy01_sq, hy0']
          have hp2 : (0 : ℝ) < 2 / Real.sqrt 7 := by positivity
          nlinarith only [h1, abs_nonneg (y 1), hp2]
        · right
          have hsq_eq : y 0 ^ 2 = 3 * y 1 ^ 2 := by
            have : |y 0| = Real.sqrt 3 * |y 1| := by linarith only [hrat]
            have : |y 0| ^ 2 = (Real.sqrt 3 * |y 1|) ^ 2 := congrArg (· ^ 2) this
            rw [mul_pow, hsq3, habs0, habs1] at this; exact this
          have hy1_sq : |y 1| ^ 2 = (1 / Real.sqrt 7) ^ 2 := by
            rw [div_pow, one_pow, hsq7, habs1]; linarith only [hy01_sq, hsq_eq]
          have hy0_sq' : |y 0| ^ 2 = (Real.sqrt 3 / Real.sqrt 7) ^ 2 := by
            rw [div_pow, hsq3, hsq7, habs0]; linarith only [hy01_sq, hsq_eq]
          have hp0 : (0 : ℝ) < Real.sqrt 3 / Real.sqrt 7 := by positivity
          have hp1 : (0 : ℝ) < 1 / Real.sqrt 7 := by positivity
          exact ⟨by nlinarith only [hy0_sq', abs_nonneg (y 0), hp0],
                 by nlinarith only [hy1_sq, abs_nonneg (y 1), hp1]⟩
      · right
        have hgt : Real.sqrt 3 * |y 1| < |y 0| := not_le.mp hcmp
        have h3 : 3 * y 1 ^ 2 ≤ y 0 ^ 2 := by
          have : (Real.sqrt 3 * |y 1|) ^ 2 ≤ |y 0| ^ 2 := by
            nlinarith only [hgt, mul_nonneg (Real.sqrt_nonneg 3) (abs_nonneg (y 1)), abs_nonneg (y 0)]
          rw [mul_pow, hsq3, habs1, habs0] at this; exact this
        have hsq_eq : y 0 ^ 2 = 3 * y 1 ^ 2 := by linarith only [hy0_sq, hy01_sq, h3]
        have hy1_sq : |y 1| ^ 2 = (1 / Real.sqrt 7) ^ 2 := by
          rw [div_pow, one_pow, hsq7, habs1]; linarith only [hy01_sq, hsq_eq]
        have hy0_sq' : |y 0| ^ 2 = (Real.sqrt 3 / Real.sqrt 7) ^ 2 := by
          rw [div_pow, hsq3, hsq7, habs0]; linarith only [hy01_sq, hsq_eq]
        have hp0 : (0 : ℝ) < Real.sqrt 3 / Real.sqrt 7 := by positivity
        have hp1 : (0 : ℝ) < 1 / Real.sqrt 7 := by positivity
        exact ⟨by nlinarith only [hy0_sq', abs_nonneg (y 0), hp0],
               by nlinarith only [hy1_sq, abs_nonneg (y 1), hp1]⟩
    -- Match signs to one of the 12 elements `(k, s) ∈ Fin 6 × Bool`.
    let b2 : Bool := decide (0 ≤ y 2)
    have hy2_sign : y 2 = signVal b2 * Real.sqrt 3 / Real.sqrt 7 := by
      dsimp [b2]
      rcases le_or_gt 0 (y 2) with h2p | h2n
      · rw [abs_of_nonneg h2p] at hy2_abs
        rw [decide_eq_true h2p]; simp [signVal, hy2_abs]
      · rw [abs_of_neg h2n] at hy2_abs
        rw [decide_eq_false (not_le.mpr h2n)]
        change y 2 = (-1 : ℝ) * Real.sqrt 3 / Real.sqrt 7
        rw [show (-1 : ℝ) * Real.sqrt 3 / Real.sqrt 7 = -(Real.sqrt 3 / Real.sqrt 7) by ring]
        linarith
    rcases hcase01 with ⟨hy0, hy1⟩ | ⟨hy0, hy1⟩
    · rcases le_or_gt 0 (y 1) with hy1p | hy1n
      · refine ⟨(1, b2), ?_⟩
        rw [abs_of_nonneg hy1p] at hy1
        rcases cos_sin_hex_mid 1 with ⟨h, _, _⟩ | ⟨_, hc, hs⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
        all_goals try exact absurd h (by decide)
        ext i; fin_cases i
        · change 2 * Real.cos (((1 : Fin 6) + 1 / 2 : ℝ) * Real.pi / 3) / Real.sqrt 7 = y 0
          rw [hc, hy0]; ring
        · change 2 * Real.sin (((1 : Fin 6) + 1 / 2 : ℝ) * Real.pi / 3) / Real.sqrt 7 = y 1
          rw [hs, hy1]; ring
        · change signVal b2 * Real.sqrt 3 / Real.sqrt 7 = y 2
          exact hy2_sign.symm
      · refine ⟨(4, b2), ?_⟩
        rw [abs_of_neg hy1n] at hy1
        have hy1' : y 1 = -(2 / Real.sqrt 7) := by linarith
        rcases cos_sin_hex_mid 4 with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, hc, hs⟩ | ⟨h, _, _⟩
        all_goals try exact absurd h (by decide)
        ext i; fin_cases i
        · change 2 * Real.cos (((4 : Fin 6) + 1 / 2 : ℝ) * Real.pi / 3) / Real.sqrt 7 = y 0
          rw [hc, hy0]; ring
        · change 2 * Real.sin (((4 : Fin 6) + 1 / 2 : ℝ) * Real.pi / 3) / Real.sqrt 7 = y 1
          rw [hs, hy1']; ring
        · change signVal b2 * Real.sqrt 3 / Real.sqrt 7 = y 2
          exact hy2_sign.symm
    · rcases le_or_gt 0 (y 0) with hy0p | hy0n <;> rcases le_or_gt 0 (y 1) with hy1p | hy1n
      · refine ⟨(0, b2), ?_⟩
        rw [abs_of_nonneg hy0p] at hy0; rw [abs_of_nonneg hy1p] at hy1
        rcases cos_sin_hex_mid 0 with ⟨_, hc, hs⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
        all_goals try exact absurd h (by decide)
        ext i; fin_cases i
        · change 2 * Real.cos (((0 : Fin 6) + 1 / 2 : ℝ) * Real.pi / 3) / Real.sqrt 7 = y 0
          rw [hc, hy0]; ring
        · change 2 * Real.sin (((0 : Fin 6) + 1 / 2 : ℝ) * Real.pi / 3) / Real.sqrt 7 = y 1
          rw [hs, hy1]; ring
        · change signVal b2 * Real.sqrt 3 / Real.sqrt 7 = y 2
          exact hy2_sign.symm
      · refine ⟨(5, b2), ?_⟩
        rw [abs_of_nonneg hy0p] at hy0; rw [abs_of_neg hy1n] at hy1
        have hy1' : y 1 = -(1 / Real.sqrt 7) := by linarith
        rcases cos_sin_hex_mid 5 with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, hc, hs⟩
        all_goals try exact absurd h (by decide)
        ext i; fin_cases i
        · change 2 * Real.cos (((5 : Fin 6) + 1 / 2 : ℝ) * Real.pi / 3) / Real.sqrt 7 = y 0
          rw [hc, hy0]; ring
        · change 2 * Real.sin (((5 : Fin 6) + 1 / 2 : ℝ) * Real.pi / 3) / Real.sqrt 7 = y 1
          rw [hs, hy1']; ring
        · change signVal b2 * Real.sqrt 3 / Real.sqrt 7 = y 2
          exact hy2_sign.symm
      · refine ⟨(2, b2), ?_⟩
        rw [abs_of_neg hy0n] at hy0; rw [abs_of_nonneg hy1p] at hy1
        have hy0' : y 0 = -(Real.sqrt 3 / Real.sqrt 7) := by linarith
        rcases cos_sin_hex_mid 2 with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, hc, hs⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
        all_goals try exact absurd h (by decide)
        ext i; fin_cases i
        · change 2 * Real.cos (((2 : Fin 6) + 1 / 2 : ℝ) * Real.pi / 3) / Real.sqrt 7 = y 0
          rw [hc, hy0']; ring
        · change 2 * Real.sin (((2 : Fin 6) + 1 / 2 : ℝ) * Real.pi / 3) / Real.sqrt 7 = y 1
          rw [hs, hy1]; ring
        · change signVal b2 * Real.sqrt 3 / Real.sqrt 7 = y 2
          exact hy2_sign.symm
      · refine ⟨(3, b2), ?_⟩
        rw [abs_of_neg hy0n] at hy0; rw [abs_of_neg hy1n] at hy1
        have hy0' : y 0 = -(Real.sqrt 3 / Real.sqrt 7) := by linarith
        have hy1' : y 1 = -(1 / Real.sqrt 7) := by linarith
        rcases cos_sin_hex_mid 3 with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, hc, hs⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
        all_goals try exact absurd h (by decide)
        ext i; fin_cases i
        · change 2 * Real.cos (((3 : Fin 6) + 1 / 2 : ℝ) * Real.pi / 3) / Real.sqrt 7 = y 0
          rw [hc, hy0']; ring
        · change 2 * Real.sin (((3 : Fin 6) + 1 / 2 : ℝ) * Real.pi / 3) / Real.sqrt 7 = y 1
          rw [hs, hy1']; ring
        · change signVal b2 * Real.sqrt 3 / Real.sqrt 7 = y 2
          exact hy2_sign.symm
  · rintro ⟨⟨k, s⟩, rfl⟩
    have hsign_sq : signVal s ^ 2 = 1 := by cases s <;> simp [signVal]
    have hsign_abs : |signVal s| = 1 := by cases s <;> simp [signVal]
    have hnorm : ‖WithLp.toLp 2
        ![2 * Real.cos (((k : ℝ) + 1 / 2) * Real.pi / 3) / Real.sqrt 7,
          2 * Real.sin (((k : ℝ) + 1 / 2) * Real.pi / 3) / Real.sqrt 7,
          signVal s * Real.sqrt 3 / Real.sqrt 7]‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
      have hcs := Real.cos_sq_add_sin_sq (((k : ℝ) + 1 / 2) * Real.pi / 3)
      have hsum : (2 * Real.cos (((k : ℝ) + 1 / 2) * Real.pi / 3) / Real.sqrt 7) ^ 2 +
          (2 * Real.sin (((k : ℝ) + 1 / 2) * Real.pi / 3) / Real.sqrt 7) ^ 2 +
          (signVal s * Real.sqrt 3 / Real.sqrt 7) ^ 2 = 1 := by
        rw [div_pow, div_pow, div_pow, hsq7, mul_pow, mul_pow, mul_pow, hsign_sq, hsq3]
        nlinarith
      rw [hsum, Real.sqrt_one]
    refine ⟨hnorm, ?_⟩
    rw [supportFunc_regHexBipyramid]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    have h2 : |signVal s * Real.sqrt 3 / Real.sqrt 7| = R_const := by
      rw [abs_div, abs_mul, hsign_abs, one_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num)),
        abs_of_pos (Real.sqrt_pos.mpr (by norm_num)), hR_eq]
    rw [h2]
    have hpos17 : (0 : ℝ) < 1 / Real.sqrt 7 := by positivity
    have hpos27 : (0 : ℝ) < 2 / Real.sqrt 7 := by positivity
    have hA : |2 * (Real.sqrt 3 / 2) / Real.sqrt 7| = R_const := by
      rw [show (2 : ℝ) * (Real.sqrt 3 / 2) / Real.sqrt 7 = R_const by rw [hR_eq]; ring,
        abs_of_pos R_const_pos]
    have hAm : |2 * (-Real.sqrt 3 / 2) / Real.sqrt 7| = R_const := by
      rw [show (2 : ℝ) * (-Real.sqrt 3 / 2) / Real.sqrt 7 = -R_const by rw [hR_eq]; ring,
        abs_neg, abs_of_pos R_const_pos]
    have hB : |2 * (1 / 2) / Real.sqrt 7| = 1 / Real.sqrt 7 := by
      rw [show (2 : ℝ) * (1 / 2) / Real.sqrt 7 = 1 / Real.sqrt 7 by ring, abs_of_pos hpos17]
    have hBm : |2 * (-1 / 2) / Real.sqrt 7| = 1 / Real.sqrt 7 := by
      rw [show (2 : ℝ) * (-1 / 2) / Real.sqrt 7 = -(1 / Real.sqrt 7) by ring, abs_neg,
        abs_of_pos hpos17]
    have hC : |2 * (1 : ℝ) / Real.sqrt 7| = 2 / Real.sqrt 7 := by
      rw [mul_one, abs_of_pos hpos27]
    have hCm : |2 * (-1 : ℝ) / Real.sqrt 7| = 2 / Real.sqrt 7 := by
      rw [show (2 : ℝ) * (-1) / Real.sqrt 7 = -(2 / Real.sqrt 7) by ring, abs_neg,
        abs_of_pos hpos27]
    have h0 : |2 * (0 : ℝ) / Real.sqrt 7| = 0 := by simp
    have hEq1 : R_const / 2 + Real.sqrt 3 / 2 * (1 / Real.sqrt 7) = R_const := by rw [hR_eq]; ring
    have hEq2 : (0 : ℝ) / 2 + Real.sqrt 3 / 2 * (2 / Real.sqrt 7) = R_const := by rw [hR_eq]; ring
    rcases cos_sin_hex_mid k with ⟨_, hc, hs⟩ | ⟨_, hc, hs⟩ | ⟨_, hc, hs⟩ | ⟨_, hc, hs⟩ | ⟨_, hc, hs⟩ | ⟨_, hc, hs⟩
    · rw [hc, hs, hA, hB, hEq1, max_self, max_self]
    · rw [hc, hs, h0, hC, hEq2, max_eq_right R_const_pos.le, max_self]
    · rw [hc, hs, hAm, hB, hEq1, max_self, max_self]
    · rw [hc, hs, hAm, hBm, hEq1, max_self, max_self]
    · rw [hc, hs, h0, hCm, hEq2, max_eq_right R_const_pos.le, max_self]
    · rw [hc, hs, hA, hBm, hEq1, max_self, max_self]

private lemma centeredInradius_regHexBipyramid :
    centeredInradius regHexBipyramid = R_const := by
  have hne : regHexBipyramid.Nonempty := ⟨WithLp.toLp 2 ![0, 0, 1], by simp [regHexBipyramid]⟩
  have hge := supportFunc_regHexBipyramid_ge_and_eq.1
  have heq := supportFunc_regHexBipyramid_ge_and_eq.2
  apply le_antisymm
  · have hmem : WithLp.toLp 2
        ![2 * Real.cos (((0 : Fin 6) + 1 / 2 : ℝ) * Real.pi / 3) / Real.sqrt 7,
          2 * Real.sin (((0 : Fin 6) + 1 / 2 : ℝ) * Real.pi / 3) / Real.sqrt 7,
          signVal true * Real.sqrt 3 / Real.sqrt 7] ∈ (regHexBipyramidNormals : Set (Euc 3)) := by
      simp only [Finset.mem_coe, regHexBipyramidNormals, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨(0, true), rfl⟩
    rw [← heq] at hmem
    have hle := centeredInradius_le_supportFunc (L := regHexBipyramid) hmem.1
    linarith [hmem.2]
  · apply le_centeredInradius_of_forall (by omega) hne
    intro y hy
    have hsup := hge y hy
    unfold supportFunc at hsup
    rw [dif_pos hne] at hsup
    obtain ⟨d, hd, hdeq⟩ := Finset.exists_mem_eq_sup' hne (fun u => inner ℝ y u)
    exact ⟨d, hd, hdeq ▸ hsup⟩

/-- Helper: strict sign preservation for all 8 unit vectors of `regHexBipyramid` under small
operator-norm perturbations of `U₀`. -/
private lemma orthantTransversal_regHexBipyramid_open_ball
    (f : Fin 3 → (Euc 3 →ₗ[ℝ] ℝ)) (U₀ : Euc 3 ≃ₗᵢ[ℝ] Euc 3)
    (L₀ : (Fin 3 → Bool) → Euc 3)
    (hL₀_orth : IsOrthantTransversal f L₀)
    (hL₀_set : transversalSet L₀ = regHexBipyramid.image U₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ U : Euc 3 ≃ₗᵢ[ℝ] Euc 3, IsRotation3 U →
      ‖U.toContinuousLinearMap - U₀.toContinuousLinearMap‖ < δ →
      ∃ L : (Fin 3 → Bool) → Euc 3,
        IsOrthantTransversal f L ∧ transversalSet L = regHexBipyramid.image U := by
  have hL₀_img : ∀ σ, ∃ u ∈ regHexBipyramid, U₀ u = L₀ σ := by
    intro σ
    have hmem : L₀ σ ∈ regHexBipyramid.image U₀ := by
      rw [← hL₀_set]; exact Finset.mem_image_of_mem L₀ (Finset.mem_univ σ)
    exact Finset.mem_image.mp hmem
  choose uOf huOf_mem huOf_eq using hL₀_img
  have hhex_norm : ∀ u ∈ regHexBipyramid, ‖u‖ = 1 := by
    intro u hu
    simp only [regHexBipyramid, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and] at hu
    rcases hu with (rfl | rfl) | ⟨k, rfl⟩
    · rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp
    · rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp
    · rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Real.norm_eq_abs, sq_abs, abs_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero]
      rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]
  -- Continuity / operator norm of each `f i`.
  let fc : Fin 3 → (Euc 3 →L[ℝ] ℝ) := fun i => (f i).toContinuousLinearMap
  have hne_pairs : (Finset.univ : Finset ((Fin 3 → Bool) × Fin 3)).Nonempty :=
    ⟨(fun _ => true, 0), Finset.mem_univ _⟩
  let m₀ : ℝ := Finset.univ.inf' hne_pairs fun p => signVal (p.1 p.2) * f p.2 (L₀ p.1)
  have hm₀ : 0 < m₀ := (Finset.lt_inf'_iff hne_pairs).mpr fun p _ => (hL₀_orth p.1).2 p.2
  let M : ℝ := 1 + ∑ i : Fin 3, ‖fc i‖
  have hM : 0 < M := by
    have : 0 ≤ ∑ i : Fin 3, ‖fc i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    linarith
  let δ : ℝ := m₀ / (2 * M)
  refine ⟨δ, by positivity, fun U _ hU => ?_⟩
  let L : (Fin 3 → Bool) → Euc 3 := fun σ => U (uOf σ)
  refine ⟨L, fun σ => ?_, ?_⟩
  · refine ⟨by rw [U.norm_map]; exact hhex_norm _ (huOf_mem σ), fun i => ?_⟩
    have hdiff : |f i (L σ) - f i (L₀ σ)| < m₀ / 2 := by
      have h1 : f i (L σ) - f i (L₀ σ) = fc i ((U.toContinuousLinearMap - U₀.toContinuousLinearMap) (uOf σ)) := by
        simp [L, fc, huOf_eq σ, map_sub]
      rw [h1]
      calc |fc i ((U.toContinuousLinearMap - U₀.toContinuousLinearMap) (uOf σ))|
          = ‖fc i ((U.toContinuousLinearMap - U₀.toContinuousLinearMap) (uOf σ))‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fc i‖ * ‖(U.toContinuousLinearMap - U₀.toContinuousLinearMap) (uOf σ)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖fc i‖ * (‖U.toContinuousLinearMap - U₀.toContinuousLinearMap‖ * ‖uOf σ‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖fc i‖ * ‖U.toContinuousLinearMap - U₀.toContinuousLinearMap‖ := by
            rw [hhex_norm _ (huOf_mem σ), mul_one]
        _ ≤ ‖fc i‖ * δ := mul_le_mul_of_nonneg_left hU.le (norm_nonneg _)
        _ < M * δ := by
            have hlt : ‖fc i‖ < M := by
              have hle : ‖fc i‖ ≤ ∑ j : Fin 3, ‖fc j‖ :=
                Finset.single_le_sum (f := fun j => ‖fc j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
              linarith
            exact mul_lt_mul_of_pos_right hlt (by positivity)
        _ = m₀ / 2 := by dsimp [δ]; field_simp [hM.ne']
    have hm_le : m₀ ≤ signVal (σ i) * f i (L₀ σ) :=
      Finset.inf'_le (f := fun p : (Fin 3 → Bool) × Fin 3 => signVal (p.1 p.2) * f p.2 (L₀ p.1))
        (Finset.mem_univ (σ, i))
    have hsgn_abs : |signVal (σ i)| = 1 := by cases σ i <;> simp [signVal]
    have hstep : |signVal (σ i) * f i (L σ) - signVal (σ i) * f i (L₀ σ)| < m₀ / 2 := by
      rw [← mul_sub, abs_mul, hsgn_abs, one_mul]; exact hdiff
    linarith [(abs_lt.mp hstep).1]
  · ext y
    simp only [transversalSet, Finset.mem_image, Finset.mem_univ, true_and, L]
    constructor
    · rintro ⟨σ, rfl⟩; exact ⟨uOf σ, huOf_mem σ, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      have hU0u : U₀ u ∈ transversalSet L₀ := by
        rw [hL₀_set]; exact Finset.mem_image_of_mem U₀ hu
      obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hU0u
      refine ⟨σ, ?_⟩
      have heq : uOf σ = u := U₀.injective (by rw [huOf_eq σ, hσ])
      rw [heq]

/-- Helper: given three linearly independent unit vectors `g : Fin 3 → Euc 3`, there exist a
permutation `π` and signs `s : Fin 3 → ℝ` (`±1`) such that for `a = s 0 • g (π 0)`,
`b = s 1 • g (π 1)`, `c = s 2 • g (π 2)`: `⟪a, b⟫ > -1/2`, `-(⟪a, c⟫ - ⟪a, b⟫ ⟪b, c⟫) ≥ 0`,
and `-(⟪b, c⟫ - ⟪a, b⟫ ⟪a, c⟫) ≥ 0`. -/
private lemma exists_good_signed_perm (g : Fin 3 → Euc 3)
    (hg_norm : ∀ j, ‖g j‖ = 1) (hg_LI : LinearIndependent ℝ g) :
    ∃ (π : Equiv.Perm (Fin 3)) (s : Fin 3 → ℝ),
      (∀ k, s k = 1 ∨ s k = -1) ∧
      let a := s 0 • g (π 0)
      let b := s 1 • g (π 1)
      let c := s 2 • g (π 2)
      let h := inner ℝ a b
      let p := inner ℝ a c
      let q := inner ℝ b c;
      -(1 / 2 : ℝ) < h ∧
      0 ≤ -(p - h * q) ∧
      0 ≤ -(q - h * p) := by
  have hgram_pos : ∀ (x y z : Euc 3), ‖x‖ = 1 → ‖y‖ = 1 → ‖z‖ = 1 →
      LinearIndependent ℝ ![x, y, z] →
      0 < 1 - inner ℝ x y ^ 2 - inner ℝ x z ^ 2 - inner ℝ y z ^ 2 +
        2 * inner ℝ x y * inner ℝ x z * inner ℝ y z := by
    intro x y z hx hy hz hli
    set p := inner ℝ x y
    set q := inner ℝ x z
    set r := inner ℝ y z
    have hp_lt1 : p ^ 2 < 1 := by
      have hcs := abs_real_inner_le_norm x y
      rw [hx, hy, mul_one] at hcs
      have hne : |p| ≠ 1 := by
        intro heq
        have hxy : x = p • y := by
          have hsq : ‖x - p • y‖ ^ 2 = 0 := by
            rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, hx, hy]
            have : p ^ 2 = 1 := by rw [← sq_abs, heq]; norm_num
            nlinarith
          have h0 : x - p • y = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
          exact sub_eq_zero.mp h0
        have hcomb : ∑ i : Fin 3, (![1, -p, 0] : Fin 3 → ℝ) i • (![x, y, z] : Fin 3 → Euc 3) i = 0 := by
          rw [Fin.sum_univ_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, one_smul, neg_smul, zero_smul, add_zero]
          rw [hxy]; abel
        have h0 := Fintype.linearIndependent_iff.mp hli _ hcomb 0
        simp at h0
      have : |p| < 1 := lt_of_le_of_ne hcs hne
      nlinarith [sq_abs p, abs_nonneg p]
    let v : Euc 3 := (1 - p ^ 2) • z - (q - p * r) • x - (r - p * q) • y
    have hv_ne : v ≠ 0 := by
      intro h0
      have hcomb : ∑ i : Fin 3, (![-(q - p * r), -(r - p * q), 1 - p ^ 2] : Fin 3 → ℝ) i •
          (![x, y, z] : Fin 3 → Euc 3) i = 0 := by
        rw [Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        have heq : -(q - p * r) • x + -(r - p * q) • y + (1 - p ^ 2) • z = v := by
          dsimp [v]; module
        exact heq.trans h0
      have h2 := Fintype.linearIndependent_iff.mp hli _ hcomb 2
      simp at h2
      linarith
    have hv_pos : 0 < inner ℝ v v := real_inner_self_pos.mpr hv_ne
    have hvx : inner ℝ v x = 0 := by
      dsimp [v]
      rw [inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left, inner_smul_left,
        real_inner_self_eq_norm_sq, hx, one_pow, mul_one, real_inner_comm x z, real_inner_comm x y]
      simp only [RCLike.conj_to_real]; change (1 - p ^ 2) * q - (q - p * r) - (r - p * q) * p = 0; ring
    have hvy : inner ℝ v y = 0 := by
      dsimp [v]
      rw [inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left, inner_smul_left,
        real_inner_self_eq_norm_sq, hy, one_pow, mul_one, real_inner_comm y z]
      simp only [RCLike.conj_to_real]; change (1 - p ^ 2) * r - (q - p * r) * p - (r - p * q) = 0; ring
    have hvz : inner ℝ v z = 1 - p ^ 2 - q ^ 2 - r ^ 2 + 2 * p * q * r := by
      dsimp [v]
      rw [inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left, inner_smul_left,
        real_inner_self_eq_norm_sq, hz, one_pow, mul_one]
      simp only [RCLike.conj_to_real]; change (1 - p ^ 2) - (q - p * r) * q - (r - p * q) * r = _; ring
    have hvv : inner ℝ v v = (1 - p ^ 2) * (1 - p ^ 2 - q ^ 2 - r ^ 2 + 2 * p * q * r) := by
      conv_lhs => rhs; dsimp [v]
      rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, inner_smul_right,
        hvx, hvy, hvz]
      ring
    rw [hvv] at hv_pos
    nlinarith
  have hfrom_small : ∀ π : Equiv.Perm (Fin 3), |inner ℝ (g (π 0)) (g (π 1))| < 1 / 2 →
      ∃ s : Fin 3 → ℝ, (∀ k, s k = 1 ∨ s k = -1) ∧
        let a := s 0 • g (π 0)
        let b := s 1 • g (π 1)
        let c := s 2 • g (π 2);
        -(1 / 2 : ℝ) < inner ℝ a b ∧
        0 ≤ -(inner ℝ a c - inner ℝ a b * inner ℝ b c) ∧
        0 ≤ -(inner ℝ b c - inner ℝ a b * inner ℝ a c) := by
    intro π hsmall
    let h0 := inner ℝ (g (π 0)) (g (π 1))
    let p0 := inner ℝ (g (π 0)) (g (π 2))
    let q0 := inner ℝ (g (π 1)) (g (π 2))
    let α0 : ℝ := -(p0 - h0 * q0)
    let β0 : ℝ := -(q0 - h0 * p0)
    let s0 : ℝ := if 0 ≤ α0 then 1 else -1
    let s1 : ℝ := if 0 ≤ β0 then 1 else -1
    let s : Fin 3 → ℝ := fun k => match k with | 0 => s0 | 1 => s1 | 2 => 1
    have hs0 : s 0 = s0 := rfl
    have hs1 : s 1 = s1 := rfl
    have hs2 : s 2 = 1 := rfl
    refine ⟨s, fun k => by
      fin_cases k
      · dsimp [s, s0]; split_ifs <;> simp
      · dsimp [s, s1]; split_ifs <;> simp
      · left; rfl, ?_, ?_, ?_⟩
    · have hs0a : |s0| = 1 := by dsimp [s0]; split_ifs <;> norm_num
      have hs1a : |s1| = 1 := by dsimp [s1]; split_ifs <;> norm_num
      have habs : |inner ℝ (s 0 • g (π 0)) (s 1 • g (π 1))| = |h0| := by
        rw [hs0, hs1, inner_smul_left, inner_smul_right]
        simp only [RCLike.conj_to_real, abs_mul, hs0a, hs1a, one_mul, h0]
      linarith [(abs_lt.mp (habs.symm ▸ hsmall)).1]
    · have hs1sq : s1 * s1 = 1 := by dsimp [s1]; split_ifs <;> norm_num
      have hcalc : -(inner ℝ (s 0 • g (π 0)) (s 2 • g (π 2)) -
          inner ℝ (s 0 • g (π 0)) (s 1 • g (π 1)) * inner ℝ (s 1 • g (π 1)) (s 2 • g (π 2))) =
          s0 * α0 := by
        rw [hs0, hs1, hs2, one_smul, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_left]
        simp only [RCLike.conj_to_real, α0, h0, p0, q0]
        calc -(s0 * inner ℝ (g (π 0)) (g (π 2)) -
              s0 * (s1 * inner ℝ (g (π 0)) (g (π 1))) * (s1 * inner ℝ (g (π 1)) (g (π 2))))
            = s0 * (-(inner ℝ (g (π 0)) (g (π 2)) -
                (s1 * s1) * inner ℝ (g (π 0)) (g (π 1)) * inner ℝ (g (π 1)) (g (π 2)))) := by ring
          _ = s0 * (-(inner ℝ (g (π 0)) (g (π 2)) -
                inner ℝ (g (π 0)) (g (π 1)) * inner ℝ (g (π 1)) (g (π 2)))) := by rw [hs1sq, one_mul]
      rw [hcalc]
      dsimp [s0]; split_ifs with h <;> linarith
    · have hs0sq : s0 * s0 = 1 := by dsimp [s0]; split_ifs <;> norm_num
      have hcalc : -(inner ℝ (s 1 • g (π 1)) (s 2 • g (π 2)) -
          inner ℝ (s 0 • g (π 0)) (s 1 • g (π 1)) * inner ℝ (s 0 • g (π 0)) (s 2 • g (π 2))) =
          s1 * β0 := by
        rw [hs0, hs1, hs2, one_smul, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_left]
        simp only [RCLike.conj_to_real, β0, h0, p0, q0]
        calc -(s1 * inner ℝ (g (π 1)) (g (π 2)) -
              s0 * (s1 * inner ℝ (g (π 0)) (g (π 1))) * (s0 * inner ℝ (g (π 0)) (g (π 2))))
            = s1 * (-(inner ℝ (g (π 1)) (g (π 2)) -
                (s0 * s0) * inner ℝ (g (π 0)) (g (π 1)) * inner ℝ (g (π 0)) (g (π 2)))) := by ring
          _ = s1 * (-(inner ℝ (g (π 1)) (g (π 2)) -
                inner ℝ (g (π 0)) (g (π 1)) * inner ℝ (g (π 0)) (g (π 2)))) := by rw [hs0sq, one_mul]
      rw [hcalc]
      dsimp [s1]; split_ifs with h <;> linarith
  by_cases h01 : |inner ℝ (g 0) (g 1)| < 1 / 2
  · obtain ⟨s, hs⟩ := hfrom_small (Equiv.refl _) h01
    exact ⟨Equiv.refl _, s, hs⟩
  · by_cases h02 : |inner ℝ (g 0) (g 2)| < 1 / 2
    · let π : Equiv.Perm (Fin 3) := Equiv.swap 1 2
      have hπ0 : π 0 = 0 := by decide
      have hπ1 : π 1 = 2 := by decide
      have h' : |inner ℝ (g (π 0)) (g (π 1))| < 1 / 2 := by rw [hπ0, hπ1]; exact h02
      obtain ⟨s, hs⟩ := hfrom_small π h'
      exact ⟨π, s, hs⟩
    · by_cases h12 : |inner ℝ (g 1) (g 2)| < 1 / 2
      · let π : Equiv.Perm (Fin 3) := Equiv.swap 0 2
        have hπ0 : π 0 = 2 := by decide
        have hπ1 : π 1 = 1 := by decide
        have h' : |inner ℝ (g (π 0)) (g (π 1))| < 1 / 2 := by
          rw [hπ0, hπ1, real_inner_comm (g 1) (g 2)]; exact h12
        obtain ⟨s, hs⟩ := hfrom_small π h'
        exact ⟨π, s, hs⟩
      · push Not at h01 h02 h12
        let t1 : ℝ := if 0 ≤ inner ℝ (g 0) (g 1) then 1 else -1
        let t2 : ℝ := if 0 ≤ inner ℝ (g 0) (g 2) then 1 else -1
        let u0 := g 0
        let u1 := t1 • g 1
        let u2 := t2 • g 2
        have ht1 : t1 = 1 ∨ t1 = -1 := by dsimp [t1]; split_ifs <;> simp
        have ht2 : t2 = 1 ∨ t2 = -1 := by dsimp [t2]; split_ifs <;> simp
        have hu01 : 1 / 2 ≤ inner ℝ u0 u1 := by
          dsimp [u0, u1, t1]; rw [inner_smul_right]; split_ifs with h
          · rw [abs_of_nonneg h] at h01; linarith
          · rw [abs_of_neg (lt_of_not_ge h)] at h01; linarith
        have hu02 : 1 / 2 ≤ inner ℝ u0 u2 := by
          dsimp [u0, u2, t2]; rw [inner_smul_right]; split_ifs with h
          · rw [abs_of_nonneg h] at h02; linarith
          · rw [abs_of_neg (lt_of_not_ge h)] at h02; linarith
        have hu12_abs : 1 / 2 ≤ |inner ℝ u1 u2| := by
          have h1 : |t1| = 1 := by rcases ht1 with h | h <;> rw [h] <;> norm_num
          have h2 : |t2| = 1 := by rcases ht2 with h | h <;> rw [h] <;> norm_num
          have : |inner ℝ u1 u2| = |inner ℝ (g 1) (g 2)| := by
            dsimp [u1, u2]; rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
              abs_mul, abs_mul, h1, h2, one_mul, one_mul]
          linarith
        have hu_LI : LinearIndependent ℝ ![u0, u1, u2] := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          have hc' : ∑ i : Fin 3, (![c 0, c 1 * t1, c 2 * t2] : Fin 3 → ℝ) i • g i = 0 := by
            rw [Fin.sum_univ_three] at hc ⊢
            simpa [u0, u1, u2, mul_smul] using hc
          have h0 := Fintype.linearIndependent_iff.mp hg_LI _ hc'
          intro i
          fin_cases i
          · exact h0 0
          · have := h0 1; simp at this; exact this.resolve_right (by rcases ht1 with h | h <;> rw [h] <;> norm_num)
          · have := h0 2; simp at this; exact this.resolve_right (by rcases ht2 with h | h <;> rw [h] <;> norm_num)
        have hu0_n : ‖u0‖ = 1 := hg_norm 0
        have hu1_n : ‖u1‖ = 1 := by
          dsimp [u1]; rw [norm_smul, Real.norm_eq_abs, hg_norm 1, mul_one]
          rcases ht1 with h | h <;> rw [h] <;> norm_num
        have hu2_n : ‖u2‖ = 1 := by
          dsimp [u2]; rw [norm_smul, Real.norm_eq_abs, hg_norm 2, mul_one]
          rcases ht2 with h | h <;> rw [h] <;> norm_num
        have hgram := hgram_pos u0 u1 u2 hu0_n hu1_n hu2_n hu_LI
        have hu12 : 1 / 2 ≤ inner ℝ u1 u2 := by
          by_contra hlt
          push Not at hlt
          have hneg : inner ℝ u1 u2 ≤ -(1 / 2) := by
            rcases le_or_gt 0 (inner ℝ u1 u2) with hp | hn
            · rw [abs_of_nonneg hp] at hu12_abs; linarith
            · rw [abs_of_neg hn] at hu12_abs; linarith
          have hprod : inner ℝ u0 u1 * inner ℝ u0 u2 * inner ℝ u1 u2 ≤ -(1 / 8) := by
            have h1 : 1 / 4 ≤ inner ℝ u0 u1 * inner ℝ u0 u2 := by nlinarith
            nlinarith
          nlinarith
        have hlt1 : ∀ (x y : Euc 3), ‖x‖ = 1 → ‖y‖ = 1 → x ≠ y → inner ℝ x y < 1 := by
          intro x y hx hy hne
          have hpos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
          rw [norm_sub_sq_real, hx, hy] at hpos
          linarith
        have hu01_lt : inner ℝ u0 u1 < 1 := hlt1 u0 u1 hu0_n hu1_n fun h => by
          have := hu_LI.injective (show (![u0, u1, u2] : Fin 3 → Euc 3) 0 = ![u0, u1, u2] 1 from h)
          exact absurd this (by decide)
        have hu02_lt : inner ℝ u0 u2 < 1 := hlt1 u0 u2 hu0_n hu2_n fun h => by
          have := hu_LI.injective (show (![u0, u1, u2] : Fin 3 → Euc 3) 0 = ![u0, u1, u2] 2 from h)
          exact absurd this (by decide)
        have hu12_lt : inner ℝ u1 u2 < 1 := hlt1 u1 u2 hu1_n hu2_n fun h => by
          have := hu_LI.injective (show (![u0, u1, u2] : Fin 3 → Euc 3) 1 = ![u0, u1, u2] 2 from h)
          exact absurd this (by decide)
        let tvec : Fin 3 → ℝ := fun k => match k with | 0 => 1 | 1 => t1 | 2 => t2
        have hpick : ∀ (π : Equiv.Perm (Fin 3)),
            inner ℝ (tvec (π 0) • g (π 0)) (tvec (π 1) • g (π 1)) ≤
              inner ℝ (tvec (π 0) • g (π 0)) (tvec (π 2) • g (π 2)) →
            inner ℝ (tvec (π 0) • g (π 0)) (tvec (π 1) • g (π 1)) ≤
              inner ℝ (tvec (π 1) • g (π 1)) (tvec (π 2) • g (π 2)) →
            1 / 2 ≤ inner ℝ (tvec (π 0) • g (π 0)) (tvec (π 1) • g (π 1)) →
            inner ℝ (tvec (π 0) • g (π 0)) (tvec (π 2) • g (π 2)) < 1 →
            inner ℝ (tvec (π 1) • g (π 1)) (tvec (π 2) • g (π 2)) < 1 →
            ∃ s : Fin 3 → ℝ, (∀ k, s k = 1 ∨ s k = -1) ∧
              let a := s 0 • g (π 0)
              let b := s 1 • g (π 1)
              let c := s 2 • g (π 2);
              -(1 / 2 : ℝ) < inner ℝ a b ∧
              0 ≤ -(inner ℝ a c - inner ℝ a b * inner ℝ b c) ∧
              0 ≤ -(inner ℝ b c - inner ℝ a b * inner ℝ a c) := by
          intro π hle1 hle2 hge12 hlt1' hlt2'
          let s : Fin 3 → ℝ := fun k => match k with
            | 0 => -tvec (π 0)
            | 1 => -tvec (π 1)
            | 2 => tvec (π 2)
          have htvec : ∀ k : Fin 3, tvec k = 1 ∨ tvec k = -1 := fun k => by
            fin_cases k
            · left; rfl
            · exact ht1
            · exact ht2
          have hs0 : s 0 = -tvec (π 0) := rfl
          have hs1 : s 1 = -tvec (π 1) := rfl
          have hs2 : s 2 = tvec (π 2) := rfl
          refine ⟨s, fun k => by
            fin_cases k
            · rw [hs0]; rcases htvec (π 0) with h | h <;> rw [h] <;> simp
            · rw [hs1]; rcases htvec (π 1) with h | h <;> rw [h] <;> simp
            · rw [hs2]; exact htvec (π 2), ?_, ?_, ?_⟩
          · have : inner ℝ (s 0 • g (π 0)) (s 1 • g (π 1)) =
                inner ℝ (tvec (π 0) • g (π 0)) (tvec (π 1) • g (π 1)) := by
              rw [hs0, hs1, neg_smul, neg_smul, inner_neg_left, inner_neg_right, neg_neg]
            linarith
          · have h1 : inner ℝ (s 0 • g (π 0)) (s 2 • g (π 2)) =
                -inner ℝ (tvec (π 0) • g (π 0)) (tvec (π 2) • g (π 2)) := by
              rw [hs0, hs2, neg_smul, inner_neg_left]
            have h2 : inner ℝ (s 1 • g (π 1)) (s 2 • g (π 2)) =
                -inner ℝ (tvec (π 1) • g (π 1)) (tvec (π 2) • g (π 2)) := by
              rw [hs1, hs2, neg_smul, inner_neg_left]
            have h3 : inner ℝ (s 0 • g (π 0)) (s 1 • g (π 1)) =
                inner ℝ (tvec (π 0) • g (π 0)) (tvec (π 1) • g (π 1)) := by
              rw [hs0, hs1, neg_smul, neg_smul, inner_neg_left, inner_neg_right, neg_neg]
            rw [h1, h2, h3]; nlinarith
          · have h1 : inner ℝ (s 0 • g (π 0)) (s 2 • g (π 2)) =
                -inner ℝ (tvec (π 0) • g (π 0)) (tvec (π 2) • g (π 2)) := by
              rw [hs0, hs2, neg_smul, inner_neg_left]
            have h2 : inner ℝ (s 1 • g (π 1)) (s 2 • g (π 2)) =
                -inner ℝ (tvec (π 1) • g (π 1)) (tvec (π 2) • g (π 2)) := by
              rw [hs1, hs2, neg_smul, inner_neg_left]
            have h3 : inner ℝ (s 0 • g (π 0)) (s 1 • g (π 1)) =
                inner ℝ (tvec (π 0) • g (π 0)) (tvec (π 1) • g (π 1)) := by
              rw [hs0, hs1, neg_smul, neg_smul, inner_neg_left, inner_neg_right, neg_neg]
            rw [h1, h2, h3]; nlinarith
        have ht0 : tvec 0 • g 0 = u0 := by simp [tvec, u0]
        have ht1' : tvec 1 • g 1 = u1 := by simp [tvec, u1]
        have ht2' : tvec 2 • g 2 = u2 := by simp [tvec, u2]
        by_cases hm1 : inner ℝ u0 u1 ≤ inner ℝ u0 u2 ∧ inner ℝ u0 u1 ≤ inner ℝ u1 u2
        · let π : Equiv.Perm (Fin 3) := Equiv.refl _
          have hπ0 : π 0 = 0 := rfl
          have hπ1 : π 1 = 1 := rfl
          have hπ2 : π 2 = 2 := rfl
          obtain ⟨s, hs⟩ := hpick π
            (by rw [hπ0, hπ1, hπ2, ht0, ht1', ht2']; exact hm1.1)
            (by rw [hπ0, hπ1, hπ2, ht0, ht1', ht2']; exact hm1.2)
            (by rw [hπ0, hπ1, ht0, ht1']; exact hu01)
            (by rw [hπ0, hπ2, ht0, ht2']; exact hu02_lt)
            (by rw [hπ1, hπ2, ht1', ht2']; exact hu12_lt)
          exact ⟨π, s, hs⟩
        · by_cases hm2 : inner ℝ u0 u2 ≤ inner ℝ u0 u1 ∧ inner ℝ u0 u2 ≤ inner ℝ u1 u2
          · let π : Equiv.Perm (Fin 3) := Equiv.swap 1 2
            have hπ0 : π 0 = 0 := by decide
            have hπ1 : π 1 = 2 := by decide
            have hπ2 : π 2 = 1 := by decide
            obtain ⟨s, hs⟩ := hpick π
              (by rw [hπ0, hπ1, hπ2, ht0, ht1', ht2']; exact hm2.1)
              (by rw [hπ0, hπ1, hπ2, ht0, ht1', ht2', real_inner_comm u1 u2]; exact hm2.2)
              (by rw [hπ0, hπ1, ht0, ht2']; exact hu02)
              (by rw [hπ0, hπ2, ht0, ht1']; exact hu01_lt)
              (by rw [hπ1, hπ2, ht1', ht2', real_inner_comm u1 u2]; exact hu12_lt)
            exact ⟨π, s, hs⟩
          · let π : Equiv.Perm (Fin 3) := Equiv.swap 0 2
            have hπ0 : π 0 = 2 := by decide
            have hπ1 : π 1 = 1 := by decide
            have hπ2 : π 2 = 0 := by decide
            have hm3a : inner ℝ u1 u2 ≤ inner ℝ u0 u2 := by
              by_contra h; push Not at h
              by_cases h' : inner ℝ u0 u2 ≤ inner ℝ u0 u1
              · exact hm2 ⟨h', h.le⟩
              · exact hm1 ⟨(not_le.mp h').le, by linarith⟩
            have hm3b : inner ℝ u1 u2 ≤ inner ℝ u0 u1 := by
              by_contra h; push Not at h
              by_cases h' : inner ℝ u0 u1 ≤ inner ℝ u0 u2
              · exact hm1 ⟨h', h.le⟩
              · exact hm2 ⟨(not_le.mp h').le, by linarith⟩
            obtain ⟨s, hs⟩ := hpick π
              (by rw [hπ0, hπ1, hπ2, ht0, ht1', ht2', real_inner_comm u1 u2, real_inner_comm u0 u2]; exact hm3a)
              (by rw [hπ0, hπ1, hπ2, ht0, ht1', ht2', real_inner_comm u1 u2, real_inner_comm u0 u1]; exact hm3b)
              (by rw [hπ0, hπ1, ht1', ht2', real_inner_comm u1 u2]; exact hu12)
              (by rw [hπ0, hπ2, ht0, ht2', real_inner_comm u0 u2]; exact hu02_lt)
              (by rw [hπ1, hπ2, ht0, ht1', real_inner_comm u0 u1]; exact hu01_lt)
            exact ⟨π, s, hs⟩

private lemma orthonormal_tilt (t0 : ℝ) (x y : Euc 3)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : inner ℝ x y = 0) :
    ‖Real.cos t0 • x - Real.sin t0 • y‖ = 1 ∧
    ‖Real.sin t0 • x + Real.cos t0 • y‖ = 1 ∧
    inner ℝ (Real.cos t0 • x - Real.sin t0 • y) (Real.sin t0 • x + Real.cos t0 • y) = 0 := by
  have hxx : inner ℝ x x = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  have hyy : inner ℝ y y = 1 := by rw [real_inner_self_eq_norm_sq, hy, one_pow]
  have hyx : inner ℝ y x = 0 := by rw [real_inner_comm, hxy]
  refine ⟨?_, ?_, ?_⟩
  · have hsq : ‖Real.cos t0 • x - Real.sin t0 • y‖ ^ 2 = 1 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        hx, hy, mul_one, mul_one, sq_abs, sq_abs, inner_smul_left, inner_smul_right, hxy]
      simp only [mul_zero, sub_zero]; exact Real.cos_sq_add_sin_sq t0
    nlinarith [norm_nonneg (Real.cos t0 • x - Real.sin t0 • y)]
  · have hsq : ‖Real.sin t0 • x + Real.cos t0 • y‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        hx, hy, mul_one, mul_one, sq_abs, sq_abs, inner_smul_left, inner_smul_right, hxy]
      simp only [mul_zero, add_zero]; exact Real.sin_sq_add_cos_sq t0
    nlinarith [norm_nonneg (Real.sin t0 • x + Real.cos t0 • y)]
  · rw [inner_sub_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      inner_smul_right, inner_smul_right, hxx, hyy, hxy, hyx]
    simp only [RCLike.conj_to_real]; ring

/-- Helper: given linearly independent unit vectors `a, b, c` with `⟪a, b⟫ > -1/2` and
nonnegative normal coefficients `-(p - h q) ≥ 0`, `-(q - h p) ≥ 0`, produce a rotation `U₀`
mapping the 8 vertices of `regHexBipyramid` to explicit `(a, b, c)`-combinations covering all 8
sign patterns strictly. -/
private lemma tilted_hex_from_basis (a b c : Euc 3)
    (ha_norm : ‖a‖ = 1) (hb_norm : ‖b‖ = 1) (hc_norm : ‖c‖ = 1)
    (habc_LI : LinearIndependent ℝ ![a, b, c])
    (hh_gt : -(1 / 2 : ℝ) < inner ℝ a b)
    (hαn_nn : 0 ≤ -(inner ℝ a c - inner ℝ a b * inner ℝ b c))
    (hβn_nn : 0 ≤ -(inner ℝ b c - inner ℝ a b * inner ℝ a c)) :
    ∃ (U₀ : Euc 3 ≃ₗᵢ[ℝ] Euc 3), IsRotation3 U₀ ∧
      ∃ (p_ppp p_ppm p_mpm p_pmm : Euc 3),
        (∀ p ∈ ({p_ppp, -p_ppp, p_ppm, -p_ppm, p_mpm, -p_mpm, p_pmm, -p_pmm} : Finset (Euc 3)),
          p ∈ regHexBipyramid) ∧
        (∃ xa xb xc : ℝ, 0 < xa ∧ 0 < xb ∧ 0 < xc ∧ U₀ p_ppp = xa • a + xb • b + xc • c) ∧
        (∃ xa xb xc : ℝ, 0 < xa ∧ 0 < xb ∧ xc < 0 ∧ U₀ p_ppm = xa • a + xb • b + xc • c) ∧
        (∃ xa xb xc : ℝ, xa < 0 ∧ 0 < xb ∧ xc < 0 ∧ U₀ p_mpm = xa • a + xb • b + xc • c) ∧
        (∃ xa xb xc : ℝ, 0 < xa ∧ xb < 0 ∧ xc < 0 ∧ U₀ p_pmm = xa • a + xb • b + xc • c) := by
  let h : ℝ := inner ℝ a b
  let p : ℝ := inner ℝ a c
  let q : ℝ := inner ℝ b c
  have hab_lt1 : h < 1 := by
    have hne : a ≠ b := fun heq => by
      have := habc_LI.injective (show (![a, b, c] : Fin 3 → Euc 3) 0 = ![a, b, c] 1 from heq)
      exact absurd this (by decide)
    have hpos : 0 < ‖a - b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    rw [norm_sub_sq_real, ha_norm, hb_norm] at hpos
    linarith
  have h1mh2 : 0 < 1 - h ^ 2 := by nlinarith
  let n₀ : Euc 3 := -(p - h * q) • a + -(q - h * p) • b + (1 - h ^ 2) • c
  have hn₀_ne : n₀ ≠ 0 := by
    intro h0
    have hcomb : ∑ i : Fin 3, (![-(p - h * q), -(q - h * p), 1 - h ^ 2] : Fin 3 → ℝ) i •
        (![a, b, c] : Fin 3 → Euc 3) i = 0 := by
      rw [Fin.sum_univ_three]
      simpa [n₀] using h0
    have h2 := Fintype.linearIndependent_iff.mp habc_LI _ hcomb 2
    simp at h2; linarith
  have hn₀_pos : 0 < ‖n₀‖ := norm_pos_iff.mpr hn₀_ne
  let n : Euc 3 := (‖n₀‖)⁻¹ • n₀
  have hn_norm : ‖n‖ = 1 := by
    dsimp [n]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn₀_pos),
      inv_mul_cancel₀ hn₀_pos.ne']
  have haa : inner ℝ a a = 1 := by rw [real_inner_self_eq_norm_sq, ha_norm, one_pow]
  have hbb : inner ℝ b b = 1 := by rw [real_inner_self_eq_norm_sq, hb_norm, one_pow]
  have hba : inner ℝ b a = h := real_inner_comm a b
  have hca : inner ℝ c a = p := real_inner_comm a c
  have hcb : inner ℝ c b = q := real_inner_comm b c
  have hna : inner ℝ n a = 0 := by
    dsimp [n, n₀]
    rw [inner_smul_left, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
      inner_smul_left, haa, hba, hca]
    simp only [RCLike.conj_to_real]; ring
  have hnb : inner ℝ n b = 0 := by
    dsimp [n, n₀]
    rw [inner_smul_left, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
      inner_smul_left, hbb, hcb]
    simp only [RCLike.conj_to_real]; change _ * (-(p - h * q) * h + -(q - h * p) * 1 + (1 - h ^ 2) * q) = 0; ring
  have hab_add_sq : ‖a + b‖ ^ 2 = 2 * (1 + h) := by
    rw [norm_add_sq_real, ha_norm, hb_norm]; dsimp [h]; ring
  have hab_sub_sq : ‖b - a‖ ^ 2 = 2 * (1 - h) := by
    rw [norm_sub_sq_real, ha_norm, hb_norm, hba]; ring
  have hab_add_pos : 0 < ‖a + b‖ := by
    have : 0 < ‖a + b‖ ^ 2 := by rw [hab_add_sq]; linarith
    exact lt_of_le_of_ne (norm_nonneg _) (fun h0 => by rw [← h0] at this; norm_num at this)
  have hab_sub_pos : 0 < ‖b - a‖ := by
    have : 0 < ‖b - a‖ ^ 2 := by rw [hab_sub_sq]; linarith
    exact lt_of_le_of_ne (norm_nonneg _) (fun h0 => by rw [← h0] at this; norm_num at this)
  let v : Euc 3 := (‖a + b‖)⁻¹ • (a + b)
  let w : Euc 3 := (‖b - a‖)⁻¹ • (b - a)
  have hv_norm : ‖v‖ = 1 := by
    dsimp [v]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hab_add_pos),
      inv_mul_cancel₀ hab_add_pos.ne']
  have hw_norm : ‖w‖ = 1 := by
    dsimp [w]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hab_sub_pos),
      inv_mul_cancel₀ hab_sub_pos.ne']
  have hvw : inner ℝ v w = 0 := by
    dsimp [v, w]
    rw [inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right, inner_sub_right,
      haa, hbb, hba]
    simp only [RCLike.conj_to_real]; change _ * (_ * (h - 1 + (1 - h))) = 0; ring
  have hvn : inner ℝ v n = 0 := by
    dsimp [v]; rw [inner_smul_left, inner_add_left, real_inner_comm n a, real_inner_comm n b, hna, hnb]
    simp
  have hwn : inner ℝ w n = 0 := by
    dsimp [w]; rw [inner_smul_left, inner_sub_left, real_inner_comm n b, real_inner_comm n a, hna, hnb]
    simp
  let na : ℝ := (‖n₀‖)⁻¹ * (-(p - h * q))
  let nb : ℝ := (‖n₀‖)⁻¹ * (-(q - h * p))
  let nc : ℝ := (‖n₀‖)⁻¹ * (1 - h ^ 2)
  have hna_nn : 0 ≤ na := mul_nonneg (inv_nonneg.mpr hn₀_pos.le) hαn_nn
  have hnb_nn : 0 ≤ nb := mul_nonneg (inv_nonneg.mpr hn₀_pos.le) hβn_nn
  have hnc_pos : 0 < nc := mul_pos (inv_pos.mpr hn₀_pos) h1mh2
  have hn_eq : n = na • a + nb • b + nc • c := by
    dsimp [n, n₀, na, nb, nc]; simp only [smul_add, smul_smul]
  let va : ℝ := (‖a + b‖)⁻¹
  let wa : ℝ := (‖b - a‖)⁻¹
  have hva_pos : 0 < va := inv_pos.mpr hab_add_pos
  have hwa_pos : 0 < wa := inv_pos.mpr hab_sub_pos
  have hv_eq : v = va • a + va • b + (0 : ℝ) • c := by
    dsimp [v, va]; simp only [smul_add, zero_smul, add_zero]
  have hw_eq : w = (-wa) • a + wa • b + (0 : ℝ) • c := by
    dsimp [w, wa]; rw [smul_sub, zero_smul, add_zero, neg_smul]; abel
  have hva_lt : va < Real.sqrt 3 * wa := by
    have hsq : va ^ 2 < (Real.sqrt 3 * wa) ^ 2 := by
      dsimp [va, wa]
      rw [mul_pow, Real.sq_sqrt (by norm_num), inv_pow, inv_pow, hab_add_sq, hab_sub_sq]
      have hpos1 : 0 < 2 * (1 + h) := by linarith
      have hpos2 : 0 < 2 * (1 - h) := by linarith
      rw [show (2 * (1 + h))⁻¹ = 1 / (2 * (1 + h)) by ring,
        show (3 : ℝ) * (2 * (1 - h))⁻¹ = 3 / (2 * (1 - h)) by ring,
        div_lt_div_iff₀ hpos1 hpos2]
      linarith
    have hsum_pos : 0 < va + Real.sqrt 3 * wa := by positivity
    nlinarith [hsq, hsum_pos]
  let δ1 : ℝ := (Real.sqrt 3 * wa - va) / 2
  have hδ1_pos : 0 < δ1 := by dsimp [δ1]; linarith
  -- Choose a tiny `t0 ∈ (0, π/4)` by continuity of `sin, cos` at `0`!
  have hex_t0 : ∃ t0 : ℝ, 0 < t0 ∧ t0 < Real.pi / 2 ∧
      Real.sin t0 * max na nb < Real.cos t0 * va ∧
      Real.sin t0 * max na nb < Real.cos t0 * δ1 := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), Real.sin t * max na nb < Real.cos t * va :=
      (isOpen_lt (Real.continuous_sin.mul continuous_const)
        (Real.continuous_cos.mul continuous_const)).mem_nhds
        (by change Real.sin 0 * max na nb < Real.cos 0 * va; simp [hva_pos])
    have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), Real.sin t * max na nb < Real.cos t * δ1 :=
      (isOpen_lt (Real.continuous_sin.mul continuous_const)
        (Real.continuous_cos.mul continuous_const)).mem_nhds
        (by change Real.sin 0 * max na nb < Real.cos 0 * δ1; simp [hδ1_pos])
    obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp (h1.and h2)
    let t0 : ℝ := min (r / 2) (Real.pi / 4)
    have ht0_pos : 0 < t0 := lt_min (half_pos hr_pos) (by positivity)
    have ht0_lt_pi2 : t0 < Real.pi / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
    have ht0_ball : t0 ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
    exact ⟨t0, ht0_pos, ht0_lt_pi2, (hr ht0_ball).1, (hr ht0_ball).2⟩
  obtain ⟨t0, ht0_pos, ht0_lt_pi2, hsin_Mn_va, hsin_Mn_δ1⟩ := hex_t0
  have hsin_pos : 0 < Real.sin t0 := Real.sin_pos_of_pos_of_lt_pi ht0_pos (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos t0 := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht0_lt_pi2⟩
  have h_cos_le1 : Real.cos t0 ≤ 1 := Real.cos_le_one t0
  obtain ⟨he1'_norm, he3'_norm, he13⟩ := orthonormal_tilt t0 v n hv_norm hn_norm hvn
  let e1' : Euc 3 := Real.cos t0 • v - Real.sin t0 • n
  let e3' : Euc 3 := Real.sin t0 • v + Real.cos t0 • n
  have he1w : inner ℝ e1' w = 0 := by
    have hnw : inner ℝ n w = 0 := by rw [real_inner_comm]; exact hwn
    have h1 : inner ℝ (Real.cos t0 • v) w = 0 := by rw [inner_smul_left (x := v), hvw, mul_zero]
    have h2 : inner ℝ (Real.sin t0 • n) w = 0 := by rw [inner_smul_left (x := n), hnw, mul_zero]
    change inner ℝ (Real.cos t0 • v - Real.sin t0 • n) w = 0
    rw [inner_sub_left, h1, h2, sub_self]
  have hw3 : inner ℝ w e3' = 0 := by
    have hwv : inner ℝ w v = 0 := by rw [real_inner_comm]; exact hvw
    have h1 : inner ℝ w (Real.sin t0 • v) = 0 := by rw [inner_smul_right (y := v), hwv, mul_zero]
    have h2 : inner ℝ w (Real.cos t0 • n) = 0 := by rw [inner_smul_right (y := n), hwn, mul_zero]
    change inner ℝ w (Real.sin t0 • v + Real.cos t0 • n) = 0
    rw [inner_add_right, h1, h2, add_zero]
  obtain ⟨sw, hsw, U₀, hU₀_rot, hU₀_apply⟩ :=
    exists_frame_rotation3 e1' w e3' he1'_norm hw_norm he3'_norm he1w he13 hw3
  let p_ppp : Euc 3 := WithLp.toLp 2 ![0, 0, 1]
  let p_ppm : Euc 3 := WithLp.toLp 2 ![1, 0, 0]
  let p_mpm : Euc 3 := WithLp.toLp 2 ![1 / 2, sw * (Real.sqrt 3 / 2), 0]
  let p_pmm : Euc 3 := WithLp.toLp 2 ![1 / 2, -sw * (Real.sqrt 3 / 2), 0]
  have hp_mem : ∀ p ∈ ({p_ppp, -p_ppp, p_ppm, -p_ppm, p_mpm, -p_mpm, p_pmm, -p_pmm} : Finset (Euc 3)),
      p ∈ regHexBipyramid := by
    have hmem_eq : ∀ k : Fin 6, WithLp.toLp 2 ![Real.cos ((k : ℝ) * Real.pi / 3),
        Real.sin ((k : ℝ) * Real.pi / 3), 0] ∈ regHexBipyramid := fun k => by
      simp only [regHexBipyramid, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      right; exact ⟨k, rfl⟩
    have hneg_eq : ∀ a1 a2 a3 : ℝ, -(WithLp.toLp 2 ![a1, a2, a3] : Euc 3) =
        WithLp.toLp 2 ![-a1, -a2, -a3] := fun a1 a2 a3 => by ext i; fin_cases i <;> simp
    have hp1 : p_ppp ∈ regHexBipyramid := by simp [regHexBipyramid, p_ppp]
    have hp2 : -p_ppp ∈ regHexBipyramid := by dsimp [p_ppp]; rw [hneg_eq]; simp [regHexBipyramid]
    have hp3 : p_ppm ∈ regHexBipyramid := by
      convert hmem_eq 0 using 1; ext i; fin_cases i <;> simp [p_ppm]
    have hp4 : -p_ppm ∈ regHexBipyramid := by
      have hm := hmem_eq 3
      rcases cos_sin_hex 3 with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, hc, hs⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
      all_goals try exact absurd h (by decide)
      rw [hc, hs] at hm
      convert hm using 1; dsimp [p_ppm]; rw [hneg_eq]; ext i; fin_cases i <;> simp
    have h1_mem : WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2, 0] ∈ regHexBipyramid := by
      have hm := hmem_eq 1
      rcases cos_sin_hex 1 with ⟨h, _, _⟩ | ⟨_, hc, hs⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
      all_goals try exact absurd h (by decide)
      rw [hc, hs] at hm; exact hm
    have h2_mem : WithLp.toLp 2 ![-1 / 2, Real.sqrt 3 / 2, 0] ∈ regHexBipyramid := by
      have hm := hmem_eq 2
      rcases cos_sin_hex 2 with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, hc, hs⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
      all_goals try exact absurd h (by decide)
      rw [hc, hs] at hm; exact hm
    have h4_mem : WithLp.toLp 2 ![-1 / 2, -Real.sqrt 3 / 2, 0] ∈ regHexBipyramid := by
      have hm := hmem_eq 4
      rcases cos_sin_hex 4 with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, hc, hs⟩ | ⟨h, _, _⟩
      all_goals try exact absurd h (by decide)
      rw [hc, hs] at hm; exact hm
    have h5_mem : WithLp.toLp 2 ![1 / 2, -Real.sqrt 3 / 2, 0] ∈ regHexBipyramid := by
      have hm := hmem_eq 5
      rcases cos_sin_hex 5 with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, hc, hs⟩
      all_goals try exact absurd h (by decide)
      rw [hc, hs] at hm; exact hm
    have hp5 : p_mpm ∈ regHexBipyramid := by
      rcases hsw with rfl | rfl
      · simpa [p_mpm] using h1_mem
      · simpa [p_mpm, neg_div] using h5_mem
    have hp6 : -p_mpm ∈ regHexBipyramid := by
      dsimp [p_mpm]; rw [hneg_eq]
      rcases hsw with rfl | rfl
      · convert h4_mem using 1; ext i; fin_cases i <;> simp <;> ring
      · convert h2_mem using 1; ext i; fin_cases i <;> simp <;> ring
    have hp7 : p_pmm ∈ regHexBipyramid := by
      rcases hsw with rfl | rfl
      · simpa [p_pmm, neg_div] using h5_mem
      · simpa [p_pmm] using h1_mem
    have hp8 : -p_pmm ∈ regHexBipyramid := by
      dsimp [p_pmm]; rw [hneg_eq]
      rcases hsw with rfl | rfl
      · convert h2_mem using 1; ext i; fin_cases i <;> simp <;> ring
      · convert h4_mem using 1; ext i; fin_cases i <;> simp <;> ring
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hp1
    · exact hp2
    · exact hp3
    · exact hp4
    · exact hp5
    · exact hp6
    · exact hp7
    · exact hp8
  have hU_ppp : U₀ p_ppp =
      (Real.sin t0 * va + Real.cos t0 * na) • a +
      (Real.sin t0 * va + Real.cos t0 * nb) • b +
      (Real.cos t0 * nc) • c := by
    rw [hU₀_apply]; dsimp [p_ppp, e3']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, zero_smul, one_smul, zero_add]
    rw [hv_eq, hn_eq]; module
  have hU_ppm : U₀ p_ppm =
      (Real.cos t0 * va - Real.sin t0 * na) • a +
      (Real.cos t0 * va - Real.sin t0 * nb) • b +
      (-(Real.sin t0 * nc)) • c := by
    rw [hU₀_apply]; dsimp [p_ppm, e1']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, zero_smul, one_smul, add_zero]
    rw [hv_eq, hn_eq]; module
  have hsw_sq : sw * sw = 1 := by rcases hsw with rfl | rfl <;> norm_num
  have hU_mpm : U₀ p_mpm =
      ((1 / 2) * (Real.cos t0 * va - Real.sin t0 * na) - (Real.sqrt 3 / 2) * wa) • a +
      ((1 / 2) * (Real.cos t0 * va - Real.sin t0 * nb) + (Real.sqrt 3 / 2) * wa) • b +
      (-((1 / 2) * Real.sin t0 * nc)) • c := by
    rw [hU₀_apply]; dsimp [p_mpm, e1']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, zero_smul, add_zero]
    rcases hsw with rfl | rfl
    · simp only [one_mul, one_smul]; rw [hv_eq, hn_eq, hw_eq]; module
    · simp only [neg_mul, one_mul, neg_smul, neg_neg]; rw [hv_eq, hn_eq, hw_eq]; module
  have hU_pmm : U₀ p_pmm =
      ((1 / 2) * (Real.cos t0 * va - Real.sin t0 * na) + (Real.sqrt 3 / 2) * wa) • a +
      ((1 / 2) * (Real.cos t0 * va - Real.sin t0 * nb) - (Real.sqrt 3 / 2) * wa) • b +
      (-((1 / 2) * Real.sin t0 * nc)) • c := by
    rw [hU₀_apply]; dsimp [p_pmm, e1']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, zero_smul, add_zero]
    rcases hsw with rfl | rfl
    · simp only [one_mul, one_smul]; rw [hv_eq, hn_eq, hw_eq]; module
    · simp only [neg_mul, one_mul, neg_neg, neg_smul]; rw [hv_eq, hn_eq, hw_eq]; module
  have h_na_le : na ≤ max na nb := le_max_left _ _
  have h_nb_le : nb ≤ max na nb := le_max_right _ _
  have hcos_va_le : Real.cos t0 * va ≤ va := by nlinarith only [h_cos_le1, hva_pos]
  have hc_mpm_a : (1 / 2) * (Real.cos t0 * va - Real.sin t0 * na) - (Real.sqrt 3 / 2) * wa < 0 := by
    have h1 : 0 ≤ Real.sin t0 * na := mul_nonneg hsin_pos.le hna_nn
    linarith only [hcos_va_le, h1, hva_lt]
  have hc_mpm_b : 0 < (1 / 2) * (Real.cos t0 * va - Real.sin t0 * nb) + (Real.sqrt 3 / 2) * wa := by
    have h1 : Real.sin t0 * nb ≤ Real.sin t0 * max na nb := mul_le_mul_of_nonneg_left h_nb_le hsin_pos.le
    have h2 : 0 < Real.cos t0 * va - Real.sin t0 * nb := by linarith only [h1, hsin_Mn_va]
    have h3 : 0 < Real.sqrt 3 / 2 * wa := by positivity
    linarith only [h2, h3]
  have hc_pmm_a : 0 < (1 / 2) * (Real.cos t0 * va - Real.sin t0 * na) + (Real.sqrt 3 / 2) * wa := by
    have h1 : Real.sin t0 * na ≤ Real.sin t0 * max na nb := mul_le_mul_of_nonneg_left h_na_le hsin_pos.le
    have h2 : 0 < Real.cos t0 * va - Real.sin t0 * na := by linarith only [h1, hsin_Mn_va]
    have h3 : 0 < Real.sqrt 3 / 2 * wa := by positivity
    linarith only [h2, h3]
  have hc_pmm_b : (1 / 2) * (Real.cos t0 * va - Real.sin t0 * nb) - (Real.sqrt 3 / 2) * wa < 0 := by
    have h1 : 0 ≤ Real.sin t0 * nb := mul_nonneg hsin_pos.le hnb_nn
    linarith only [hcos_va_le, h1, hva_lt]
  have hc_ppm_a : 0 < Real.cos t0 * va - Real.sin t0 * na := by
    have h1 : Real.sin t0 * na ≤ Real.sin t0 * max na nb := mul_le_mul_of_nonneg_left h_na_le hsin_pos.le
    linarith only [h1, hsin_Mn_va]
  have hc_ppm_b : 0 < Real.cos t0 * va - Real.sin t0 * nb := by
    have h1 : Real.sin t0 * nb ≤ Real.sin t0 * max na nb := mul_le_mul_of_nonneg_left h_nb_le hsin_pos.le
    linarith only [h1, hsin_Mn_va]
  have h1a : 0 < Real.sin t0 * va + Real.cos t0 * na :=
    add_pos_of_pos_of_nonneg (mul_pos hsin_pos hva_pos) (mul_nonneg hcos_pos.le hna_nn)
  have h1b : 0 < Real.sin t0 * va + Real.cos t0 * nb :=
    add_pos_of_pos_of_nonneg (mul_pos hsin_pos hva_pos) (mul_nonneg hcos_pos.le hnb_nn)
  have h1c : 0 < Real.cos t0 * nc := mul_pos hcos_pos hnc_pos
  have h2c : -(Real.sin t0 * nc) < 0 := neg_lt_zero.mpr (mul_pos hsin_pos hnc_pos)
  have h3c : -((1 / 2) * Real.sin t0 * nc) < 0 := neg_lt_zero.mpr (by positivity)
  refine ⟨U₀, hU₀_rot, p_ppp, p_ppm, p_mpm, p_pmm, hp_mem,
    ⟨_, _, _, h1a, h1b, h1c, hU_ppp⟩,
    ⟨_, _, _, hc_ppm_a, hc_ppm_b, h2c, hU_ppm⟩,
    ⟨_, _, _, hc_mpm_a, hc_mpm_b, h3c, hU_mpm⟩,
    ⟨_, _, _, hc_pmm_a, hc_pmm_b, h3c, hU_pmm⟩⟩

/-- **Theorem 10.1(a) (SO(3) placement of `regHexBipyramid` in open orthants):**
For any linearly independent triple of linear forms `f` on `ℝ^3`, there exists a rotation `U₀`
and `δ > 0` such that every rotation `U` within `δ` of `U₀` sends `regHexBipyramid` bijectively
into the 8 open orthants of `f`. -/
private theorem regHexBipyramid_orthant_placement (f : Fin 3 → (Euc 3 →ₗ[ℝ] ℝ))
    (hf : LinearIndependent ℝ f) :
    ∃ U₀ : Euc 3 ≃ₗᵢ[ℝ] Euc 3, IsRotation3 U₀ ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ U : Euc 3 ≃ₗᵢ[ℝ] Euc 3, IsRotation3 U →
        ‖U.toContinuousLinearMap - U₀.toContinuousLinearMap‖ < δ →
        ∃ L : (Fin 3 → Bool) → Euc 3,
          IsOrthantTransversal f L ∧ transversalSet L = regHexBipyramid.image U := by
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ (Module.Dual ℝ (Euc 3)) := by
    rw [Fintype.card_fin, Subspace.dual_finrank_eq, finrank_euclideanSpace_fin]
  let bF : Module.Basis (Fin 3) ℝ (Module.Dual ℝ (Euc 3)) :=
    basisOfLinearIndependentOfCardEqFinrank hf hcard
  have hbF_eq : ∀ i, bF i = f i := fun i => congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hf hcard) i
  have hdual_ex : ∀ j : Fin 3, ∃ w : Euc 3, ∀ i : Fin 3, f i w = if i = j then 1 else 0 := by
    intro j
    let φ : Module.Dual ℝ (Euc 3) →ₗ[ℝ] ℝ := bF.constr ℝ (fun i => if i = j then 1 else 0)
    refine ⟨(Module.evalEquiv ℝ (Euc 3)).symm φ, fun i => ?_⟩
    have h1 : f i ((Module.evalEquiv ℝ (Euc 3)).symm φ) = φ (bF i) := by
      change (Module.evalEquiv ℝ (Euc 3)) ((Module.evalEquiv ℝ (Euc 3)).symm φ) (f i) = φ (bF i)
      rw [LinearEquiv.apply_symm_apply, hbF_eq]
    rw [h1, Module.Basis.constr_basis]
  choose bDual hbDual using hdual_ex
  have hbDual_ne : ∀ j : Fin 3, bDual j ≠ 0 := fun j h0 => by
    have h1 := hbDual j j; rw [h0, map_zero, if_pos rfl] at h1; norm_num at h1
  let g : Fin 3 → Euc 3 := fun j => (‖bDual j‖)⁻¹ • bDual j
  have hg_norm : ∀ j, ‖g j‖ = 1 := fun j => by
    have hpos : 0 < ‖bDual j‖ := norm_pos_iff.mpr (hbDual_ne j)
    simp [g, norm_smul, inv_mul_cancel₀ hpos.ne']
  have hg_LI : LinearIndependent ℝ g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h1 := congrArg (f i) hc
    rw [map_sum, map_zero] at h1
    have h2 : ∑ j : Fin 3, f i (c j • g j) = c i * (‖bDual i‖)⁻¹ := by
      rw [Finset.sum_eq_single i]
      · simp [g, map_smul, smul_eq_mul, hbDual]
      · intro j _ hji; simp [g, map_smul, smul_eq_mul, hbDual, hji.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [h2] at h1
    exact (mul_eq_zero.mp h1).resolve_right (inv_ne_zero (norm_ne_zero_iff.mpr (hbDual_ne i)))
  have hf_coord : ∀ (π : Equiv.Perm (Fin 3)) (s : Fin 3 → ℝ) (α β γ : ℝ) (k : Fin 3),
      f (π k) ((α * s 0) • g (π 0) + (β * s 1) • g (π 1) + (γ * s 2) • g (π 2)) =
        (if k = 0 then α * s 0 else if k = 1 then β * s 1 else γ * s 2) * (‖bDual (π k)‖)⁻¹ := by
    intro π s α β γ k
    simp only [map_add, map_smul, smul_eq_mul, g, hbDual]
    fin_cases k
    · have h01 : π 0 ≠ π 1 := fun h => by have := π.injective h; exact absurd this (by decide)
      have h02 : π 0 ≠ π 2 := fun h => by have := π.injective h; exact absurd this (by decide)
      simp [h01, h02]
    · have h10 : π 1 ≠ π 0 := fun h => by have := π.injective h; exact absurd this (by decide)
      have h12 : π 1 ≠ π 2 := fun h => by have := π.injective h; exact absurd this (by decide)
      simp [h10, h12]
    · have h20 : π 2 ≠ π 0 := fun h => by have := π.injective h; exact absurd this (by decide)
      have h21 : π 2 ≠ π 1 := fun h => by have := π.injective h; exact absurd this (by decide)
      simp [h20, h21]
  obtain ⟨π, s, hs_sign, hh_gt, hαn_nn, hβn_nn⟩ := exists_good_signed_perm g hg_norm hg_LI
  let a : Euc 3 := s 0 • g (π 0)
  let b : Euc 3 := s 1 • g (π 1)
  let c : Euc 3 := s 2 • g (π 2)
  have ha_norm : ‖a‖ = 1 := by
    dsimp [a]; rw [norm_smul, Real.norm_eq_abs, hg_norm]; rcases hs_sign 0 with h | h <;> rw [h] <;> norm_num
  have hb_norm : ‖b‖ = 1 := by
    dsimp [b]; rw [norm_smul, Real.norm_eq_abs, hg_norm]; rcases hs_sign 1 with h | h <;> rw [h] <;> norm_num
  have hc_norm : ‖c‖ = 1 := by
    dsimp [c]; rw [norm_smul, Real.norm_eq_abs, hg_norm]; rcases hs_sign 2 with h | h <;> rw [h] <;> norm_num
  have habc_LI : LinearIndependent ℝ ![a, b, c] := by
    rw [Fintype.linearIndependent_iff]
    intro d hd
    have hd' : ∀ k : Fin 3, d k * s k = 0 := by
      intro k
      have h1 := congrArg (f (π k)) hd
      rw [Fin.sum_univ_three, map_zero] at h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, a, b, c, smul_smul] at h1
      rw [hf_coord π s (d 0) (d 1) (d 2) k] at h1
      have hinv_ne : (‖bDual (π k)‖)⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr (hbDual_ne (π k)))
      have h2 := (mul_eq_zero.mp h1).resolve_right hinv_ne
      fin_cases k <;> simpa using h2
    intro k
    exact (mul_eq_zero.mp (hd' k)).resolve_right (by rcases hs_sign k with h | h <;> rw [h] <;> norm_num)
  obtain ⟨U₀, hU₀_rot, p_ppp, p_ppm, p_mpm, p_pmm, hp_mem,
      ⟨x1a, x1b, x1c, hx1a, hx1b, hx1c, hU_ppp⟩,
      ⟨x2a, x2b, x2c, hx2a, hx2b, hx2c, hU_ppm⟩,
      ⟨x3a, x3b, x3c, hx3a, hx3b, hx3c, hU_mpm⟩,
      ⟨x4a, x4b, x4c, hx4a, hx4b, hx4c, hU_pmm⟩⟩ :=
    tilted_hex_from_basis a b c ha_norm hb_norm hc_norm habc_LI hh_gt hαn_nn hβn_nn
  have hcoord_to_f : ∀ (x : Euc 3) (xa xb xc : ℝ),
      x = xa • a + xb • b + xc • c →
      ∀ (σ : Fin 3 → Bool),
        (0 < signVal (σ (π 0)) * (xa * s 0)) →
        (0 < signVal (σ (π 1)) * (xb * s 1)) →
        (0 < signVal (σ (π 2)) * (xc * s 2)) →
        x ∈ openOrthant f σ := by
    intro x xa xb xc hx σ h0 h1 h2 i
    obtain ⟨k, rfl⟩ : ∃ k : Fin 3, i = π k := ⟨π.symm i, (π.apply_symm_apply i).symm⟩
    have hfx : f (π k) x = (if k = 0 then xa * s 0 else if k = 1 then xb * s 1 else xc * s 2) *
        (‖bDual (π k)‖)⁻¹ := by
      rw [hx]
      simpa [a, b, c, smul_smul] using hf_coord π s xa xb xc k
    rw [hfx, ← mul_assoc]
    have hinv_pos : 0 < (‖bDual (π k)‖)⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (hbDual_ne (π k)))
    refine mul_pos ?_ hinv_pos
    fin_cases k
    · simpa using h0
    · simpa using h1
    · simpa using h2
  -- Map each orthant `σ : Fin 3 → Bool` to its unique matching vertex `L₀ σ ∈ regHexBipyramid.image U₀`!
  let sBool : Fin 3 → Bool := fun k => decide (0 < s k)
  have hsBool : ∀ k, signVal (sBool k) = s k := fun k => by
    dsimp [sBool]; rcases hs_sign k with h | h <;> rw [h] <;> simp [signVal]
  let pickPre : (Fin 3 → Bool) → Euc 3 := fun σ =>
    let b0 := σ (π 0) == sBool 0
    let b1 := σ (π 1) == sBool 1
    let b2 := σ (π 2) == sBool 2
    match b0, b1, b2 with
    | true,  true,  true  => p_ppp
    | false, false, false => -p_ppp
    | true,  true,  false => p_ppm
    | false, false, true  => -p_ppm
    | false, true,  false => p_mpm
    | true,  false, true  => -p_mpm
    | true,  false, false => p_pmm
    | false, true,  true  => -p_pmm
  let L₀ : (Fin 3 → Bool) → Euc 3 := fun σ => U₀ (pickPre σ)
  have hpick_mem : ∀ σ, pickPre σ ∈ regHexBipyramid := fun σ => by
    apply hp_mem
    dsimp [pickPre]
    cases (σ (π 0) == sBool 0) <;> cases (σ (π 1) == sBool 1) <;> cases (σ (π 2) == sBool 2) <;> simp
  have hL₀_orth : IsOrthantTransversal f L₀ := by
    intro σ
    have hnormL : ‖L₀ σ‖ = 1 := by
      rw [U₀.norm_map]
      have hmem_norm : ∀ u ∈ regHexBipyramid, ‖u‖ = 1 := by
        intro u hu
        simp only [regHexBipyramid, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_image, Finset.mem_univ, true_and] at hu
        rcases hu with (rfl | rfl) | ⟨k, rfl⟩
        · rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp
        · rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp
        · rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons, Real.norm_eq_abs, sq_abs, abs_zero, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, add_zero]
          rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]
      exact hmem_norm (pickPre σ) (hpick_mem σ)
    refine ⟨hnormL, ?_⟩
    have hbeq : ∀ k : Fin 3, signVal (σ (π k)) * s k = if (σ (π k) == sBool k) then 1 else -1 := by
      intro k; rw [← hsBool k]
      cases σ (π k) <;> cases sBool k <;> simp [signVal]
    have hmul_sgn : ∀ (k : Fin 3) (x : ℝ),
        signVal (σ (π k)) * (x * s k) = (if (σ (π k) == sBool k) then 1 else -1) * x := by
      intro k x; rw [← hbeq k]; ring
    dsimp [L₀, pickPre]
    cases hb0 : (σ (π 0) == sBool 0) <;>
    cases hb1 : (σ (π 1) == sBool 1) <;>
    cases hb2 : (σ (π 2) == sBool 2)
    · -- f, f, f -> -p_ppp
      refine hcoord_to_f (U₀ (-p_ppp)) (-x1a) (-x1b) (-x1c) (by rw [map_neg, hU_ppp]; module) σ ?_ ?_ ?_
      all_goals (rw [hmul_sgn]; simp only [hb0, hb1, hb2, Bool.false_eq_true, ↓reduceIte]; linarith)
    · -- f, f, t -> -p_ppm
      refine hcoord_to_f (U₀ (-p_ppm)) (-x2a) (-x2b) (-x2c) (by rw [map_neg, hU_ppm]; module) σ ?_ ?_ ?_
      all_goals (rw [hmul_sgn]; simp only [hb0, hb1, hb2, Bool.false_eq_true, ↓reduceIte]; linarith)
    · -- f, t, f -> p_mpm
      refine hcoord_to_f (U₀ p_mpm) x3a x3b x3c hU_mpm σ ?_ ?_ ?_
      all_goals (rw [hmul_sgn]; simp only [hb0, hb1, hb2, Bool.false_eq_true, ↓reduceIte]; linarith)
    · -- f, t, t -> -p_pmm
      refine hcoord_to_f (U₀ (-p_pmm)) (-x4a) (-x4b) (-x4c) (by rw [map_neg, hU_pmm]; module) σ ?_ ?_ ?_
      all_goals (rw [hmul_sgn]; simp only [hb0, hb1, hb2, Bool.false_eq_true, ↓reduceIte]; linarith)
    · -- t, f, f -> p_pmm
      refine hcoord_to_f (U₀ p_pmm) x4a x4b x4c hU_pmm σ ?_ ?_ ?_
      all_goals (rw [hmul_sgn]; simp only [hb0, hb1, hb2, Bool.false_eq_true, ↓reduceIte]; linarith)
    · -- t, f, t -> -p_mpm
      refine hcoord_to_f (U₀ (-p_mpm)) (-x3a) (-x3b) (-x3c) (by rw [map_neg, hU_mpm]; module) σ ?_ ?_ ?_
      all_goals (rw [hmul_sgn]; simp only [hb0, hb1, hb2, Bool.false_eq_true, ↓reduceIte]; linarith)
    · -- t, t, f -> p_ppm
      refine hcoord_to_f (U₀ p_ppm) x2a x2b x2c hU_ppm σ ?_ ?_ ?_
      all_goals (rw [hmul_sgn]; simp only [hb0, hb1, hb2, Bool.false_eq_true, ↓reduceIte]; linarith)
    · -- t, t, t -> p_ppp
      refine hcoord_to_f (U₀ p_ppp) x1a x1b x1c hU_ppp σ ?_ ?_ ?_
      all_goals (rw [hmul_sgn]; simp only [hb0, hb1, hb2, Bool.false_eq_true, ↓reduceIte]; linarith)
  -- Show `transversalSet L₀ = regHexBipyramid.image U₀` by cardinality (`8 = 8`) and subset!
  have hL₀_sub : transversalSet L₀ ⊆ regHexBipyramid.image U₀ := by
    intro y hy
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image_of_mem U₀ (hpick_mem σ)
  have hL₀_inj : Function.Injective L₀ := by
    intro σ₁ σ₂ heq
    ext i
    have h1 := (hL₀_orth σ₁).2 i
    have h2 := (hL₀_orth σ₂).2 i
    rw [heq] at h1
    cases hσ1 : σ₁ i <;> cases hσ2 : σ₂ i <;> simp [signVal, hσ1, hσ2] at h1 h2 ⊢ <;> linarith
  have hL₀_card : (transversalSet L₀).card = 8 := by
    rw [transversalSet, Finset.card_image_of_injective _ hL₀_inj]
    simp [Fintype.card_pi]
  have hhex_card : (regHexBipyramid.image U₀).card ≤ 8 := by
    calc (regHexBipyramid.image U₀).card ≤ regHexBipyramid.card := Finset.card_image_le
      _ ≤ ({WithLp.toLp 2 ![0, 0, (1 : ℝ)], WithLp.toLp 2 ![0, 0, -1]} : Finset (Euc 3)).card +
          (Finset.univ.image (fun k : Fin 6 =>
            WithLp.toLp 2 ![Real.cos ((k : ℝ) * Real.pi / 3),
              Real.sin ((k : ℝ) * Real.pi / 3), 0])).card := Finset.card_union_le _ _
      _ ≤ 2 + 6 := by
          have h1 : ({WithLp.toLp 2 ![0, 0, (1 : ℝ)], WithLp.toLp 2 ![0, 0, -1]} : Finset (Euc 3)).card ≤ 2 :=
            (Finset.card_insert_le _ _).trans (by simp)
          have h2 : (Finset.univ.image (fun k : Fin 6 =>
              WithLp.toLp 2 ![Real.cos ((k : ℝ) * Real.pi / 3),
                Real.sin ((k : ℝ) * Real.pi / 3), 0])).card ≤ 6 :=
            Finset.card_image_le.trans (by simp)
          omega
      _ = 8 := by norm_num
  have hL₀_set : transversalSet L₀ = regHexBipyramid.image U₀ :=
    Finset.eq_of_subset_of_card_le hL₀_sub (by omega)
  exact ⟨U₀, hU₀_rot, orthantTransversal_regHexBipyramid_open_ball f U₀ L₀ hL₀_orth hL₀_set⟩

end PartA

/-! ## Section 2: Lemma `lem:schutte` (Rational Split Eight-Point Covering) -/

section Schutte

/-- A finite set `D ⊆ S^2` is polar-covering if `max_{d ∈ D} |⟪d, n⟫| > 1/2` for all unit `n`. -/
private def IsPolarCovering (D : Finset (Euc 3)) : Prop :=
  ∀ n : Euc 3, ‖n‖ = 1 → ∃ d ∈ D, (1 / 2 : ℝ) < |inner ℝ d n|

/-- Explicit rational four-point sets `T₀, T₁ ⊂ S^2` from Lemma `lem:schutte`. -/
private noncomputable def schutteT0 : Finset (Euc 3) :=
  { WithLp.toLp 2 ![-(24 / 145 : ℝ), 143 / 145, 0],
    WithLp.toLp 2 ![(24 / 145 : ℝ), 0, 143 / 145],
    WithLp.toLp 2 ![(4 / 5 : ℝ), 3 / 5, 0],
    WithLp.toLp 2 ![(4 / 5 : ℝ), -(3 / 5), 0] }

private noncomputable def schutteT1 : Finset (Euc 3) :=
  { WithLp.toLp 2 ![-(24 / 145 : ℝ), -(143 / 145), 0],
    WithLp.toLp 2 ![(24 / 145 : ℝ), 0, -(143 / 145)],
    WithLp.toLp 2 ![-(4 / 5 : ℝ), 0, 3 / 5],
    WithLp.toLp 2 ![-(4 / 5 : ℝ), 0, -(3 / 5)] }

private lemma schutteT0_unit : ∀ u ∈ schutteT0, ‖u‖ = 1 := by
  intro u hu
  simp only [schutteT0, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl <;>
    (rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num)

private lemma schutteT1_unit : ∀ u ∈ schutteT1, ‖u‖ = 1 := by
  intro u hu
  simp only [schutteT1, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl <;>
    (rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num)

private lemma schutteT0_card_le : schutteT0.card ≤ 4 := by
  unfold schutteT0
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans (by simp)) 1)) 1)

private lemma schutteT1_card_le : schutteT1.card ≤ 4 := by
  unfold schutteT1
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans (by simp)) 1)) 1)

private lemma schutte_union_inradius : R_const < centeredInradius (schutteT0 ∪ schutteT1) := by
  let ρ : ℝ := Real.sqrt (10 / 23)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by norm_num)
  have hρ_sq : ρ ^ 2 = 10 / 23 := Real.sq_sqrt (by norm_num)
  have hR_lt_ρ : R_const < ρ := by
    apply Real.sqrt_lt_sqrt (by norm_num); norm_num
  have hne : (schutteT0 ∪ schutteT1).Nonempty :=
    ⟨WithLp.toLp 2 ![4 / 5, 3 / 5, 0], by simp [schutteT0]⟩
  suffices hle : ρ ≤ centeredInradius (schutteT0 ∪ schutteT1) by linarith
  apply le_centeredInradius_of_forall (by omega) hne
  intro u hu
  by_contra h
  push Not at h
  have hdot : ∀ v ∈ schutteT0 ∪ schutteT1, inner ℝ u v < ρ := h
  have hinner3 : ∀ a b c : ℝ, inner ℝ u (WithLp.toLp 2 ![a, b, c]) = u 0 * a + u 1 * b + u 2 * c := by
    intro a b c
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_three]; ring
  let X : ℝ := u 0 / ρ
  let Y : ℝ := u 1 / ρ
  let Z : ℝ := u 2 / ρ
  have hnorm_u : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    have h1 := EuclideanSpace.norm_sq_eq u
    rw [hu, one_pow, Fin.sum_univ_three] at h1
    simp only [Real.norm_eq_abs, sq_abs] at h1; linarith
  have hXYZ_sq : X ^ 2 + Y ^ 2 + Z ^ 2 = 23 / 10 := by
    dsimp [X, Y, Z]
    rw [div_pow, div_pow, div_pow, hρ_sq]
    have : (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) / (10 / 23) = 23 / 10 := by rw [hnorm_u]; norm_num
    linarith
  have hbound_raw : ∀ a b c : ℝ, WithLp.toLp 2 ![a, b, c] ∈ schutteT0 ∪ schutteT1 →
      a * X + b * Y + c * Z < 1 := by
    intro a b c hmem
    have h1 := hdot _ hmem
    rw [hinner3] at h1
    have h2 : (u 0 * a + u 1 * b + u 2 * c) / ρ < 1 := (div_lt_one hρ_pos).mpr h1
    have h3 : a * X + b * Y + c * Z = (u 0 * a + u 1 * b + u 2 * c) / ρ := by
      dsimp [X, Y, Z]; ring
    linarith
  have h1 := hbound_raw (-(24/145)) (143/145) 0 (by simp [schutteT0])
  have h2 := hbound_raw (24/145) 0 (143/145) (by simp [schutteT0])
  have h3 := hbound_raw (4/5) (3/5) 0 (by simp [schutteT0])
  have h4 := hbound_raw (4/5) (-(3/5)) 0 (by simp [schutteT0])
  have h5 := hbound_raw (-(24/145)) (-(143/145)) 0 (by simp [schutteT1])
  have h6 := hbound_raw (24/145) 0 (-(143/145)) (by simp [schutteT1])
  have h7 := hbound_raw (-(4/5)) 0 (3/5) (by simp [schutteT1])
  have h8 := hbound_raw (-(4/5)) 0 (-(3/5)) (by simp [schutteT1])
  -- Reduce to the `0 ≤ A` half-space (either `(A, B, C) = (X, Y, Z)` or `(-X, -Z, -Y)`).
  have hcore : ∀ A B C : ℝ, 0 ≤ A →
      A ^ 2 + B ^ 2 + C ^ 2 = 23 / 10 →
      (4/5) * A + (3/5) * B < 1 → (4/5) * A - (3/5) * B < 1 →
      -(24/145) * A + (143/145) * B < 1 → -(24/145) * A - (143/145) * B < 1 →
      (24/145) * A + (143/145) * C < 1 → (24/145) * A - (143/145) * C < 1 → False := by
    intro A B C hA hsq hb1 hb2 hb3 hb4 hb5 hb6
    have hA_le : A < 5 / 4 := by linarith
    have hZ_sq : C ^ 2 ≤ ((145 - 24 * A) / 143) ^ 2 := by nlinarith
    by_cases hA_mid : A ≤ 10 / 23
    · have hY_sq : B ^ 2 ≤ ((145 + 24 * A) / 143) ^ 2 := by nlinarith only [hb3, hb4]
      have hAsq : A ^ 2 ≤ (10 / 23 : ℝ) ^ 2 := by nlinarith only [hA, hA_mid]
      have hsum : A ^ 2 + ((145 + 24 * A) / 143) ^ 2 + ((145 - 24 * A) / 143) ^ 2 =
          2 * (145 / 143 : ℝ) ^ 2 + (1 + 2 * (24 / 143 : ℝ) ^ 2) * A ^ 2 := by ring
      linarith only [hsq, hY_sq, hZ_sq, hAsq, hsum]
    · have hY_sq : B ^ 2 ≤ ((5 - 4 * A) / 3) ^ 2 := by nlinarith only [hb1, hb2]
      have hprod_nn : 0 ≤ (A - 10 / 23) * (5 / 4 - A) :=
        mul_nonneg (by linarith only [hA_mid]) (by linarith only [hA_le])
      have hquad : A ^ 2 + ((5 - 4 * A) / 3) ^ 2 + ((145 - 24 * A) / 143) ^ 2 < 23 / 10 := by
        nlinarith only [hprod_nn, hA_mid, hA_le]
      linarith only [hsq, hY_sq, hZ_sq, hquad]
  rcases le_or_gt 0 X with hX | hX
  · exact hcore X Y Z hX hXYZ_sq (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
  · exact hcore (-X) (-Z) (-Y) (by linarith) (by nlinarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)

private lemma schutteT0_polar_covering : IsPolarCovering schutteT0 := by
  intro n hn
  by_contra h
  push Not at h
  have hinner3 : ∀ a b c : ℝ, inner ℝ (WithLp.toLp 2 ![a, b, c]) n = a * n 0 + b * n 1 + c * n 2 := by
    intro a b c
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_three]; ring
  let X : ℝ := 2 * n 0
  let Y : ℝ := 2 * n 1
  let Z : ℝ := 2 * n 2
  have hnorm_n : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    have h1 := EuclideanSpace.norm_sq_eq n
    rw [hn, one_pow, Fin.sum_univ_three] at h1
    simp only [Real.norm_eq_abs, sq_abs] at h1; linarith
  have hXYZ_sq : X ^ 2 + Y ^ 2 + Z ^ 2 = 4 := by dsimp [X, Y, Z]; linarith
  have hbound : ∀ a b c : ℝ, WithLp.toLp 2 ![a, b, c] ∈ schutteT0 → |a * X + b * Y + c * Z| ≤ 1 := by
    intro a b c hmem
    have h1 := h _ hmem
    rw [hinner3] at h1
    have h2 : a * X + b * Y + c * Z = 2 * (a * n 0 + b * n 1 + c * n 2) := by dsimp [X, Y, Z]; ring
    rw [h2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have h1 := abs_le.mp (hbound (-(24/145)) (143/145) 0 (by simp [schutteT0]))
  have h2 := abs_le.mp (hbound (24/145) 0 (143/145) (by simp [schutteT0]))
  have h3 := abs_le.mp (hbound (4/5) (3/5) 0 (by simp [schutteT0]))
  have h4 := abs_le.mp (hbound (4/5) (-(3/5)) 0 (by simp [schutteT0]))
  have hX_le : |X| ≤ 5 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hY_le1 : |Y| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hX_le, (abs_le.mp hX_le).1, (abs_le.mp hX_le).2],
    by linarith [hX_le, (abs_le.mp hX_le).1, (abs_le.mp hX_le).2]⟩
  have hZ_le : |Z| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hX_le, (abs_le.mp hX_le).1, (abs_le.mp hX_le).2],
    by linarith [hX_le, (abs_le.mp hX_le).1, (abs_le.mp hX_le).2]⟩
  have hX2 : X ^ 2 = |X| ^ 2 := (sq_abs X).symm
  have hY2 : Y ^ 2 = |Y| ^ 2 := (sq_abs Y).symm
  have hZ2 : Z ^ 2 = |Z| ^ 2 := (sq_abs Z).symm
  by_cases hXm : |X| ≤ 5 / 8
  · nlinarith [abs_nonneg X, abs_nonneg Y, abs_nonneg Z]
  · have hY_le2 : |Y| ≤ 5 / 6 := by
      have h34 : (4 / 5 : ℝ) * |X| + (3 / 5 : ℝ) * |Y| ≤ 1 := by
        rcases le_or_gt 0 X with hx | hx <;> rcases le_or_gt 0 Y with hy | hy
        · rw [abs_of_nonneg hx, abs_of_nonneg hy]; linarith
        · rw [abs_of_nonneg hx, abs_of_neg hy]; linarith
        · rw [abs_of_neg hx, abs_of_nonneg hy]; linarith
        · rw [abs_of_neg hx, abs_of_neg hy]; linarith
      linarith
    nlinarith [abs_nonneg X, abs_nonneg Y, abs_nonneg Z]

private lemma schutteT1_polar_covering : IsPolarCovering schutteT1 := by
  intro n hn
  let n' : Euc 3 := WithLp.toLp 2 ![-n 0, -n 2, -n 1]
  have hn' : ‖n'‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    have h1 := EuclideanSpace.norm_sq_eq n
    rw [hn, one_pow, Fin.sum_univ_three] at h1
    simp only [Real.norm_eq_abs, sq_abs] at h1
    simp only [n', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Real.norm_eq_abs, abs_neg, sq_abs]
    have : n 0 ^ 2 + n 2 ^ 2 + n 1 ^ 2 = 1 := by linarith
    rw [this, Real.sqrt_one]
  obtain ⟨d0, hd0, hgt⟩ := schutteT0_polar_covering n' hn'
  let d1 : Euc 3 := WithLp.toLp 2 ![-d0 0, -d0 2, -d0 1]
  have hd1_mem : d1 ∈ schutteT1 := by
    simp only [schutteT0, Finset.mem_insert, Finset.mem_singleton] at hd0
    simp only [schutteT1, Finset.mem_insert, Finset.mem_singleton]
    rcases hd0 with rfl | rfl | rfl | rfl
    · right; left; ext i; fin_cases i <;> simp [d1]
    · left; ext i; fin_cases i <;> simp [d1]
    · right; right; right; ext i; fin_cases i <;> simp [d1]
    · right; right; left; ext i; fin_cases i <;> simp [d1]
  have hinner_eq : inner ℝ d1 n = inner ℝ d0 n' := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_three, d1, n']; ring
  exact ⟨d1, hd1_mem, hinner_eq.symm ▸ hgt⟩

end Schutte

/-! ## Section 3: Lemma `lem:deform` (Adjacent-Face Deformation of `regHexBipyramid`) -/

section Deform

/-- Core 10-line cone-support lemma: if `‖N‖ = ‖y‖ = 1`, `r < ⟪N, v_i⟫` for `i = 0, 1, 2`, and
`y = ∑ i, c_i • v_i` with `c_i ≥ 0` and `∑ c_i > 0`, then `r < ⟪y, v_i⟫` for some `i`. -/
private lemma cone_support_gt {r : ℝ} {N y : Euc 3} {v : Fin 3 → Euc 3} {c : Fin 3 → ℝ}
    (hN : ‖N‖ = 1) (hy : ‖y‖ = 1)
    (hNv : ∀ i, r < inner ℝ N (v i))
    (hc : ∀ i, 0 ≤ c i) (hcsum : 0 < ∑ i, c i)
    (hyc : y = ∑ i, c i • v i) :
    ∃ i : Fin 3, r < inner ℝ y (v i) := by
  by_contra h
  push Not at h
  have hex : ∃ i₀ : Fin 3, 0 < c i₀ := by
    by_contra hall; push Not at hall
    have hle : ∑ i : Fin 3, c i ≤ 0 := Finset.sum_nonpos fun i _ => hall i
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  have h1 : r * ∑ i : Fin 3, c i < inner ℝ N y := by
    rw [hyc, inner_sum, Finset.mul_sum]
    apply Finset.sum_lt_sum
    · intro i _
      rw [inner_smul_right]
      exact mul_le_mul_of_nonneg_left (hNv i).le (hc i) |> fun h' => by linarith
    · refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
      rw [inner_smul_right]
      have := mul_lt_mul_of_pos_left (hNv i₀) hi₀
      linarith
  have hcs : inner ℝ N y ≤ 1 := by
    have := real_inner_le_norm N y; rw [hN, hy, mul_one] at this; exact this
  have h2 : 1 ≤ r * ∑ i : Fin 3, c i := by
    have hyy : inner ℝ y y = 1 := by rw [real_inner_self_eq_norm_sq, hy, one_pow]
    rw [← hyy, Finset.mul_sum]
    conv_lhs => rhs; rw [hyc]
    rw [inner_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [inner_smul_right]
    have := mul_le_mul_of_nonneg_left (h i) (hc i)
    linarith
  linarith

/-- Explicit 3x3 determinant of three column vectors in `Euc 3`. -/
private def det3 (a b c : Euc 3) : ℝ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0)

/-- Cramer's rule in `Euc 3`: if `det3 v₀ v₁ v₂ ≠ 0`, any `y` is an explicit linear combination
of `v₀, v₁, v₂`. -/
private lemma cramer3 (v₀ v₁ v₂ y : Euc 3) (hdet : det3 v₀ v₁ v₂ ≠ 0) :
    y = (det3 y v₁ v₂ / det3 v₀ v₁ v₂) • v₀ +
        (det3 v₀ y v₂ / det3 v₀ v₁ v₂) • v₁ +
        (det3 v₀ v₁ y / det3 v₀ v₁ v₂) • v₂ := by
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  fin_cases i <;>
    (field_simp [hdet]; dsimp [det3]; ring)

private lemma continuous_det3 {α : Type*} [TopologicalSpace α]
    {a b c : α → Euc 3} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun x => det3 (a x) (b x) (c x)) := by
  have hcoord : ∀ (f : α → Euc 3) (i : Fin 3), Continuous f → Continuous (fun x => f x i) :=
    fun f i hf => (EuclideanSpace.proj i).continuous.comp hf
  unfold det3
  have ha0 := hcoord a 0 ha; have ha1 := hcoord a 1 ha; have ha2 := hcoord a 2 ha
  have hb0 := hcoord b 0 hb; have hb1 := hcoord b 1 hb; have hb2 := hcoord b 2 hb
  have hc0 := hcoord c 0 hc; have hc1 := hcoord c 1 hc; have hc2 := hcoord c 2 hc
  fun_prop

/-- Rotation in the `xy`-plane by angle `θ` (fixes `z`). -/
private noncomputable def rotZ (θ : ℝ) : Euc 3 ≃ₗᵢ[ℝ] Euc 3 :=
  frameEquiv3
    (WithLp.toLp 2 ![Real.cos θ, Real.sin θ, 0])
    (WithLp.toLp 2 ![-Real.sin θ, Real.cos θ, 0])
    (WithLp.toLp 2 ![0, 0, 1])
    (by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Real.norm_eq_abs, sq_abs, abs_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero]
      rw [Real.cos_sq_add_sin_sq, Real.sqrt_one])
    (by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Real.norm_eq_abs, sq_abs, abs_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero, neg_sq]
      rw [Real.sin_sq_add_cos_sq, Real.sqrt_one])
    (by rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three])
    (by rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three]; ring)
    (by rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three])
    (by rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three])

private lemma rotZ_apply_coord (θ : ℝ) (x : Euc 3) :
    rotZ θ x = WithLp.toLp 2 ![x 0 * Real.cos θ - x 1 * Real.sin θ,
      x 0 * Real.sin θ + x 1 * Real.cos θ, x 2] := by
  ext i
  fin_cases i <;>
    (simp [rotZ, frameEquiv3_apply]; try ring)

/-- Reflection across the `xy`-plane `(x, y, z) ↦ (x, y, -z)`. -/
private noncomputable def reflZ : Euc 3 ≃ₗᵢ[ℝ] Euc 3 :=
  frameEquiv3
    (WithLp.toLp 2 ![1, 0, 0])
    (WithLp.toLp 2 ![0, 1, 0])
    (WithLp.toLp 2 ![0, 0, -1])
    (by rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three])
    (by rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three])
    (by rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three])
    (by rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three])
    (by rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three])
    (by rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three])

private lemma reflZ_preserves_hex : regHexBipyramid.image reflZ = regHexBipyramid := by
  have h1 : ∀ u ∈ regHexBipyramid, reflZ u ∈ regHexBipyramid := by
    intro u hu
    simp only [regHexBipyramid, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and] at hu ⊢
    rcases hu with (rfl | rfl) | ⟨k, rfl⟩
    · left; right; ext i; fin_cases i <;> simp [reflZ, frameEquiv3_apply]
    · left; left; ext i; fin_cases i <;> simp [reflZ, frameEquiv3_apply]
    · right; refine ⟨k, ?_⟩; ext i; fin_cases i <;> simp [reflZ, frameEquiv3_apply]
  apply Finset.eq_of_subset_of_card_le
  · intro y hy; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy; exact h1 u hu
  · rw [Finset.card_image_of_injective _ reflZ.injective]

private lemma rotZ_hex_preserves (m : ℕ) :
    regHexBipyramid.image (rotZ ((m : ℝ) * Real.pi / 3)) = regHexBipyramid := by
  have h1 : ∀ u ∈ regHexBipyramid, rotZ ((m : ℝ) * Real.pi / 3) u ∈ regHexBipyramid := by
    intro u hu
    simp only [regHexBipyramid, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and] at hu ⊢
    rcases hu with (rfl | rfl) | ⟨k, rfl⟩
    · left; left; rw [rotZ_apply_coord]; ext i; fin_cases i <;> simp
    · left; right; rw [rotZ_apply_coord]; ext i; fin_cases i <;> simp
    · right
      let j : Fin 6 := ⟨(k.val + m) % 6, Nat.mod_lt _ (by decide)⟩
      refine ⟨j, ?_⟩
      rw [rotZ_apply_coord]
      have hdiv : ((k.val + m : ℕ) : ℝ) = ((j.val : ℝ) + 6 * ((k.val + m) / 6 : ℕ)) := by
        have hq := Nat.mod_add_div (k.val + m) 6
        have hq' : ((k.val + m : ℕ) : ℝ) = (((k.val + m) % 6 + 6 * ((k.val + m) / 6) : ℕ) : ℝ) := by
          exact_mod_cast hq.symm
        push_cast at hq'; simpa [j] using hq'
      have hang : (k : ℝ) * Real.pi / 3 + (m : ℝ) * Real.pi / 3 =
          (j : ℝ) * Real.pi / 3 + ((k.val + m) / 6 : ℕ) * (2 * Real.pi) := by
        have hkm : (k : ℝ) + (m : ℝ) = ((k.val + m : ℕ) : ℝ) := by push_cast; ring
        calc (k : ℝ) * Real.pi / 3 + (m : ℝ) * Real.pi / 3
            = ((k : ℝ) + (m : ℝ)) * Real.pi / 3 := by ring
          _ = ((j.val : ℝ) + 6 * ((k.val + m) / 6 : ℕ)) * Real.pi / 3 := by rw [hkm, hdiv]
          _ = (j : ℝ) * Real.pi / 3 + ((k.val + m) / 6 : ℕ) * (2 * Real.pi) := by ring
      ext i; fin_cases i
      · dsimp
        rw [← Real.cos_add, hang, Real.cos_periodic.nat_mul]
      · dsimp
        rw [show Real.cos ((k : ℝ) * Real.pi / 3) * Real.sin ((m : ℝ) * Real.pi / 3) +
              Real.sin ((k : ℝ) * Real.pi / 3) * Real.cos ((m : ℝ) * Real.pi / 3) =
              Real.sin ((k : ℝ) * Real.pi / 3 + (m : ℝ) * Real.pi / 3) by
            rw [Real.sin_add]; ring, hang, Real.sin_periodic.nat_mul]
      · simp
  apply Finset.eq_of_subset_of_card_le
  · intro y hy; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy; exact h1 u hu
  · rw [Finset.card_image_of_injective _ (rotZ _).injective]

/-- Symmetry of `regHexBipyramid` moving any unit vector `d` with `1/2 < |d 2| < 1` into the
standard sector `1/2 < d' 2 < 1`, `0 ≤ d' 0`, and `√(1 - d' 2 ^ 2) / 2 ≤ d' 1`. -/
private lemma exists_hex_symmetry_to_sector (d : Euc 3) (hd_norm : ‖d‖ = 1)
    (hd_lo : (1 / 2 : ℝ) < |d 2|) (hd_hi : |d 2| < 1) :
    ∃ S : Euc 3 ≃ₗᵢ[ℝ] Euc 3, regHexBipyramid.image S = regHexBipyramid ∧
      let d' := S d
      (1 / 2 : ℝ) < d' 2 ∧ d' 2 < 1 ∧ 0 ≤ d' 0 ∧
      Real.sqrt (1 - d' 2 ^ 2) / 2 ≤ d' 1 := by
  -- First orient `z > 0` using `1` or `reflZ`.
  let Sz : Euc 3 ≃ₗᵢ[ℝ] Euc 3 := if 0 ≤ d 2 then LinearIsometryEquiv.refl ℝ (Euc 3) else reflZ
  have hSz_pres : regHexBipyramid.image Sz = regHexBipyramid := by
    dsimp [Sz]; split_ifs
    · simp
    · exact reflZ_preserves_hex
  let d1 : Euc 3 := Sz d
  have hd1_norm : ‖d1‖ = 1 := by rw [Sz.norm_map, hd_norm]
  have hd1_z : d1 2 = |d 2| := by
    dsimp [d1, Sz]; split_ifs with hz
    · rw [abs_of_nonneg hz]; rfl
    · rw [abs_of_neg (lt_of_not_ge hz)]; simp [reflZ, frameEquiv3_apply]
  have hd1_lo : 1 / 2 < d1 2 := hd1_z.symm ▸ hd_lo
  have hd1_hi : d1 2 < 1 := hd1_z.symm ▸ hd_hi
  have hd1_sq : d1 0 ^ 2 + d1 1 ^ 2 = 1 - d1 2 ^ 2 := by
    have h1 : ‖d1‖ ^ 2 = d1 0 ^ 2 + d1 1 ^ 2 + d1 2 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_three]; ring
    rw [hd1_norm, one_pow] at h1; linarith
  let r : ℝ := Real.sqrt (1 - d1 2 ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by nlinarith)
  have hr_sq : r ^ 2 = 1 - d1 2 ^ 2 := Real.sq_sqrt (by nlinarith)
  let x : ℝ := d1 0 / r
  let y : ℝ := d1 1 / r
  have hxy : x ^ 2 + y ^ 2 = 1 := by
    dsimp [x, y]; rw [div_pow, div_pow, ← add_div, hd1_sq, ← hr_sq, div_self (pow_ne_zero 2 hr_pos.ne')]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  -- Find `m ∈ {0, 1, 2, 3, 4, 5}` such that `rotZ (m * π / 3)` sends `(x, y)` into `{x' ≥ 0, y' ≥ 1/2}`.
  have hex_m : ∃ m : Fin 6,
      0 ≤ x * Real.cos ((m : ℝ) * Real.pi / 3) - y * Real.sin ((m : ℝ) * Real.pi / 3) ∧
      (1 / 2 : ℝ) ≤ x * Real.sin ((m : ℝ) * Real.pi / 3) + y * Real.cos ((m : ℝ) * Real.pi / 3) := by
    have hcase_pos : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → (1 / 2 : ℝ) ≤ b → a ≤ 0 →
        0 ≤ a * (1 / 2) - b * (-Real.sqrt 3 / 2) ∧
        (1 / 2 : ℝ) ≤ a * (-Real.sqrt 3 / 2) + b * (1 / 2) := by
      intro a b hab hb ha
      have ha_ge : -Real.sqrt 3 * b ≤ a := by
        have hsq' : a ^ 2 ≤ (Real.sqrt 3 * b) ^ 2 := by rw [mul_pow, hsq3]; nlinarith
        have hnn : 0 ≤ Real.sqrt 3 * b := mul_nonneg (Real.sqrt_nonneg 3) (by linarith)
        nlinarith [hsq', hnn]
      have h1 : 0 ≤ a * (1 / 2) - b * (-Real.sqrt 3 / 2) := by
        have h1a : a * (1 / 2) - b * (-Real.sqrt 3 / 2) = (a + Real.sqrt 3 * b) / 2 := by ring
        have h1b : -(Real.sqrt 3 * b) ≤ a := by linarith [ha_ge]
        linarith
      have h2 : (1 / 2 : ℝ) ≤ a * (-Real.sqrt 3 / 2) + b * (1 / 2) := by
        have hsq : 1 ≤ (-Real.sqrt 3 * a + b) ^ 2 := by
          have hnn : 0 ≤ -(Real.sqrt 3 * a * b) := by nlinarith [Real.sqrt_nonneg 3]
          nlinarith [hsq3]
        have hpos : 0 ≤ -Real.sqrt 3 * a + b := by nlinarith [Real.sqrt_nonneg 3]
        nlinarith
      exact ⟨h1, h2⟩
    have hcase_mid : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → |b| ≤ 1 / 2 → a ≤ 0 →
        0 ≤ a * (-1 / 2) - b * (-Real.sqrt 3 / 2) ∧
        (1 / 2 : ℝ) ≤ a * (-Real.sqrt 3 / 2) + b * (-1 / 2) := by
      intro a b hab hb ha
      have hb_sq : b ^ 2 ≤ 1 / 4 := by nlinarith [sq_abs b, abs_nonneg b]
      have ha_sq : 3 / 4 ≤ a ^ 2 := by linarith
      have ha_le : a ≤ -(Real.sqrt 3 / 2) := by
        have : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, hsq3]; norm_num
        nlinarith [Real.sqrt_nonneg 3]
      have hb_le : b ≤ 1 / 2 := (abs_le.mp hb).2
      have hb_ge : -(1 / 2) ≤ b := (abs_le.mp hb).1
      constructor <;> nlinarith [Real.sqrt_nonneg 3]
    rcases le_or_gt (1 / 2) y with hyhi | hylo
    · rcases le_or_gt 0 x with hx | hx
      · refine ⟨0, ?_, ?_⟩ <;> simp <;> linarith
      · refine ⟨5, ?_⟩
        rcases cos_sin_hex 5 with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, hc, hs⟩
        all_goals try exact absurd h (by decide)
        rw [hc, hs]; exact hcase_pos x y hxy hyhi hx.le
    · rcases le_or_gt y (-(1 / 2)) with hyneg | hymid
      · rcases le_or_gt 0 x with hx | hx
        · refine ⟨2, ?_⟩
          rcases cos_sin_hex 2 with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, hc, hs⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
          all_goals try exact absurd h (by decide)
          rw [hc, hs]
          have h := hcase_pos (-x) (-y) (by nlinarith) (by linarith) (by linarith)
          exact ⟨by linarith [h.1], by linarith [h.2]⟩
        · refine ⟨3, ?_⟩
          rcases cos_sin_hex 3 with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, hc, hs⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
          all_goals try exact absurd h (by decide)
          rw [hc, hs]; exact ⟨by linarith, by linarith⟩
      · have habs : |y| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        rcases le_or_gt 0 x with hx | hx
        · refine ⟨1, ?_⟩
          rcases cos_sin_hex 1 with ⟨h, _, _⟩ | ⟨_, hc, hs⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
          all_goals try exact absurd h (by decide)
          rw [hc, hs]
          have h := hcase_mid (-x) (-y) (by nlinarith) (by rw [abs_neg]; exact habs) (by linarith)
          exact ⟨by linarith [h.1], by linarith [h.2]⟩
        · refine ⟨4, ?_⟩
          rcases cos_sin_hex 4 with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, hc, hs⟩ | ⟨h, _, _⟩
          all_goals try exact absurd h (by decide)
          rw [hc, hs]; exact hcase_mid x y hxy habs hx.le
  obtain ⟨m, hm0, hm1⟩ := hex_m
  let S : Euc 3 ≃ₗᵢ[ℝ] Euc 3 := Sz.trans (rotZ ((m.val : ℝ) * Real.pi / 3))
  refine ⟨S, ?_, ?_, ?_, ?_, ?_⟩
  · have himg : regHexBipyramid.image S = (regHexBipyramid.image Sz).image (rotZ ((m.val : ℝ) * Real.pi / 3)) := by
      ext u; simp [S]
    rw [himg, hSz_pres, rotZ_hex_preserves m.val]
  · change (rotZ ((m.val : ℝ) * Real.pi / 3) d1) 2 > 1 / 2
    rw [rotZ_apply_coord]; simpa using hd1_lo
  · change (rotZ ((m.val : ℝ) * Real.pi / 3) d1) 2 < 1
    rw [rotZ_apply_coord]; simpa using hd1_hi
  · change 0 ≤ (rotZ ((m.val : ℝ) * Real.pi / 3) d1) 0
    rw [rotZ_apply_coord]
    simp only [Matrix.cons_val_zero, Matrix.head_cons]
    have hmul := mul_nonneg hm0 hr_pos.le
    have hcalc : (x * Real.cos ((m.val : ℝ) * Real.pi / 3) - y * Real.sin ((m.val : ℝ) * Real.pi / 3)) * r =
        d1 0 * Real.cos ((m.val : ℝ) * Real.pi / 3) - d1 1 * Real.sin ((m.val : ℝ) * Real.pi / 3) := by
      dsimp [x, y]; field_simp [hr_pos.ne']
    linarith
  · change Real.sqrt (1 - (rotZ ((m.val : ℝ) * Real.pi / 3) d1) 2 ^ 2) / 2 ≤
      (rotZ ((m.val : ℝ) * Real.pi / 3) d1) 1
    rw [rotZ_apply_coord]
    simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hmul := mul_le_mul_of_nonneg_right hm1 hr_pos.le
    have hcalc : (x * Real.sin ((m.val : ℝ) * Real.pi / 3) + y * Real.cos ((m.val : ℝ) * Real.pi / 3)) * r =
        d1 0 * Real.sin ((m.val : ℝ) * Real.pi / 3) + d1 1 * Real.cos ((m.val : ℝ) * Real.pi / 3) := by
      dsimp [x, y]; field_simp [hr_pos.ne']
    have hhalf : r / 2 = (1 / 2 : ℝ) * r := by ring
    change r / 2 ≤ d1 0 * Real.sin ((m.val : ℝ) * Real.pi / 3) + d1 1 * Real.cos ((m.val : ℝ) * Real.pi / 3)
    linarith [hmul, hcalc, hhalf]

/-- Azimuth shift coefficients `ω = ![0, 2, 4, 3, 2, 1]` for `lem:deform`. -/
private def deformOmega (k : Fin 6) : ℝ :=
  match k with
  | 0 => 0
  | 1 => 2
  | 2 => 4
  | 3 => 3
  | 4 => 2
  | 5 => 1

/-- Explicit unit-length perturbed equatorial vertex `u_k(ε)` for `lem:deform`. -/
private noncomputable def deformEqVert (ε : ℝ) (k : Fin 6) : Euc 3 :=
  if k = 1 then
    WithLp.toLp 2 ![Real.cos (2 * ε) * Real.cos (Real.pi / 3 + 2 * ε),
      Real.cos (2 * ε) * Real.sin (Real.pi / 3 + 2 * ε),
      -Real.sin (2 * ε)]
  else
    WithLp.toLp 2 ![Real.cos ((k : ℝ) * Real.pi / 3 + ε * deformOmega k),
      Real.sin ((k : ℝ) * Real.pi / 3 + ε * deformOmega k), 0]

private lemma deformEqVert_unit (ε : ℝ) (k : Fin 6) : ‖deformEqVert ε k‖ = 1 := by
  unfold deformEqVert
  split_ifs
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Real.norm_eq_abs, sq_abs, neg_sq]
    have hsum : (Real.cos (2 * ε) * Real.cos (Real.pi / 3 + 2 * ε)) ^ 2 +
        (Real.cos (2 * ε) * Real.sin (Real.pi / 3 + 2 * ε)) ^ 2 + Real.sin (2 * ε) ^ 2 = 1 := by
      have h1 := Real.cos_sq_add_sin_sq (Real.pi / 3 + 2 * ε)
      have h2 := Real.cos_sq_add_sin_sq (2 * ε)
      nlinarith
    rw [hsum, Real.sqrt_one]
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Real.norm_eq_abs, sq_abs, abs_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]

private lemma deformEqVert_zero (k : Fin 6) :
    deformEqVert 0 k = WithLp.toLp 2 ![Real.cos ((k : ℝ) * Real.pi / 3),
      Real.sin ((k : ℝ) * Real.pi / 3), 0] := by
  unfold deformEqVert
  split_ifs with hk
  · subst hk; ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp

private lemma continuous_deformEqVert (k : Fin 6) : Continuous (fun ε => deformEqVert ε k) := by
  have hpi : Continuous (fun ε => (deformEqVert ε k).ofLp) := by
    rw [continuous_pi_iff]
    intro i
    unfold deformEqVert
    split_ifs
    · fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] <;> fun_prop
    · fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] <;> fun_prop
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp hpi

/-- First-order velocity `Δ_k` of `deformEqVert ε k` at `ε = 0`. -/
private noncomputable def deformEqDeriv (k : Fin 6) : Euc 3 :=
  WithLp.toLp 2 ![-deformOmega k * Real.sin ((k : ℝ) * Real.pi / 3),
    deformOmega k * Real.cos ((k : ℝ) * Real.pi / 3),
    if k = 1 then -2 else 0]

private lemma hasDerivAt_inner_deformEqVert (N : Euc 3) (k : Fin 6) :
    HasDerivAt (fun ε => inner ℝ N (deformEqVert ε k)) (inner ℝ N (deformEqDeriv k)) 0 := by
  have hrew : (fun ε => inner ℝ N (deformEqVert ε k)) =
      fun ε => N 0 * (deformEqVert ε k) 0 + N 1 * (deformEqVert ε k) 1 + N 2 * (deformEqVert ε k) 2 := by
    ext ε; rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three]; ring
  rw [hrew]
  have hval : inner ℝ N (deformEqDeriv k) =
      N 0 * (deformEqDeriv k) 0 + N 1 * (deformEqDeriv k) 1 + N 2 * (deformEqDeriv k) 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three]; ring
  rw [hval]
  unfold deformEqVert deformEqDeriv
  split_ifs with hk
  · subst hk
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, deformOmega, Fin.val_one, Nat.cast_one, one_mul]
    have h2 : HasDerivAt (fun ε : ℝ => 2 * ε) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
    have ha : HasDerivAt (fun ε : ℝ => Real.pi / 3 + 2 * ε) 2 0 :=
      h2.const_add (Real.pi / 3)
    have hc2 : HasDerivAt (fun ε : ℝ => Real.cos (2 * ε)) 0 0 := by
      have := h2.cos; simpa using this
    have hs2 : HasDerivAt (fun ε : ℝ => Real.sin (2 * ε)) 2 0 := by
      have := h2.sin; simpa using this
    have hca : HasDerivAt (fun ε : ℝ => Real.cos (Real.pi / 3 + 2 * ε)) (-2 * Real.sin (Real.pi / 3)) 0 := by
      have := ha.cos; convert this using 1; simp only [mul_zero, add_zero]; ring
    have hsa : HasDerivAt (fun ε : ℝ => Real.sin (Real.pi / 3 + 2 * ε)) (2 * Real.cos (Real.pi / 3)) 0 := by
      have := ha.sin; convert this using 1; simp only [mul_zero, add_zero]; ring
    have h0 : HasDerivAt (fun ε : ℝ => Real.cos (2 * ε) * Real.cos (Real.pi / 3 + 2 * ε))
        (-2 * Real.sin (Real.pi / 3)) 0 := by
      have := hc2.fun_mul hca; convert this using 1; simp
    have h1 : HasDerivAt (fun ε : ℝ => Real.cos (2 * ε) * Real.sin (Real.pi / 3 + 2 * ε))
        (2 * Real.cos (Real.pi / 3)) 0 := by
      have := hc2.fun_mul hsa; convert this using 1; simp
    have h3 : HasDerivAt (fun ε : ℝ => -Real.sin (2 * ε)) (-2) 0 := hs2.neg
    have htot := ((h0.const_mul (N 0)).fun_add (h1.const_mul (N 1))).fun_add (h3.const_mul (N 2))
    convert htot using 1
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_zero, add_zero]
    have ha : HasDerivAt (fun ε : ℝ => (k : ℝ) * Real.pi / 3 + ε * deformOmega k) (deformOmega k) 0 := by
      have h1 : HasDerivAt (fun ε : ℝ => ε * deformOmega k) (deformOmega k) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (deformOmega k)
      exact h1.const_add ((k : ℝ) * Real.pi / 3)
    have h0 : HasDerivAt (fun ε : ℝ => Real.cos ((k : ℝ) * Real.pi / 3 + ε * deformOmega k))
        (-deformOmega k * Real.sin ((k : ℝ) * Real.pi / 3)) 0 := by
      have := ha.cos; convert this using 1; simp only [zero_mul, add_zero]; ring
    have h1 : HasDerivAt (fun ε : ℝ => Real.sin ((k : ℝ) * Real.pi / 3 + ε * deformOmega k))
        (deformOmega k * Real.cos ((k : ℝ) * Real.pi / 3)) 0 := by
      have := ha.sin; convert this using 1; simp only [zero_mul, add_zero]; ring
    have htot := (h0.const_mul (N 0)).fun_add (h1.const_mul (N 1))
    convert htot using 1

/-- Explicit face normal `N_{k, s}` of `regHexBipyramid`. -/
private noncomputable def hexFaceNormal (k : Fin 6) (s : Bool) : Euc 3 :=
  let θ := ((k : ℝ) + 1 / 2) * Real.pi / 3
  WithLp.toLp 2 ![2 * Real.cos θ / Real.sqrt 7,
    2 * Real.sin θ / Real.sqrt 7,
    signVal s * Real.sqrt 3 / Real.sqrt 7]

private lemma hexFaceNormal_norm (k : Fin 6) (s : Bool) : ‖hexFaceNormal k s‖ = 1 := by
  have hmem : hexFaceNormal k s ∈ (regHexBipyramidNormals : Set (Euc 3)) := by
    simp only [Finset.mem_coe, regHexBipyramidNormals, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨(k, s), rfl⟩
  rw [← supportFunc_regHexBipyramid_ge_and_eq.2] at hmem
  exact hmem.1

private lemma cos_sin_next_hex (k : Fin 6) :
    let k1 : Fin 6 := ⟨(k.val + 1) % 6, Nat.mod_lt _ (by decide)⟩
    Real.cos ((k1 : ℝ) * Real.pi / 3) = Real.cos (((k : ℝ) + 1) * Real.pi / 3) ∧
    Real.sin ((k1 : ℝ) * Real.pi / 3) = Real.sin (((k : ℝ) + 1) * Real.pi / 3) := by
  intro k1
  fin_cases k
  · simp [k1]
  · simp [k1]; norm_num
  · simp [k1]; norm_num
  · simp [k1]; norm_num
  · simp [k1]; norm_num
  · simp only [k1, Fin.val_mk, Nat.reduceAdd, Nat.mod_self, Nat.cast_zero, zero_mul, zero_div,
      Real.cos_zero, Real.sin_zero]
    have h5 : ((⟨5, by decide⟩ : Fin 6) : ℝ) = 5 := by norm_num
    rw [h5, show ((5 : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi by ring, Real.cos_two_pi, Real.sin_two_pi]
    exact ⟨rfl, rfl⟩

/-- For each of the 10 good faces `(k, s) ∉ {(0, true), (1, true)}`, there exists a tilted unit
normal `N(ε)` such that for all sufficiently small `ε > 0`, `R_const < ⟪N(ε), v_i(ε)⟫` for all
3 vertices `v_0(ε) = u_k(ε), v_1(ε) = u_{k+1}(ε), v_2(ε) = s e₃` of that face. -/
private lemma good_face_strict_inradius (k : Fin 6) (s : Bool)
    (hgood : ¬ (k = 0 ∧ s = true) ∧ ¬ (k = 1 ∧ s = true)) :
    let k1 : Fin 6 := ⟨(k.val + 1) % 6, Nat.mod_lt _ (by decide)⟩
    let pole : Euc 3 := WithLp.toLp 2 ![0, 0, signVal s]
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ N : Euc 3, ‖N‖ = 1 ∧
      R_const < inner ℝ N (deformEqVert ε k) ∧
      R_const < inner ℝ N (deformEqVert ε k1) ∧
      R_const < inner ℝ N pole := by
  intro k1 pole
  let N0 : Euc 3 := hexFaceNormal k s
  have hN0_norm : ‖N0‖ = 1 := hexFaceNormal_norm k s
  let θ : ℝ := ((k : ℝ) + 1 / 2) * Real.pi / 3
  let m_k : Euc 3 := WithLp.toLp 2 ![Real.cos θ, Real.sin θ, 0]
  let t_k : Euc 3 := WithLp.toLp 2 ![-Real.sin θ, Real.cos θ, 0]
  let a1 : ℝ := inner ℝ N0 (deformEqDeriv k)
  let a2 : ℝ := inner ℝ N0 (deformEqDeriv k1)
  let μ : ℝ := (2 / 7 : ℝ) * (a1 + a2)
  let δN : Euc 3 := (-(Real.sqrt 3 * μ / 2)) • m_k + (a1 - a2) • t_k + μ • pole
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have h7pos : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  have hR_eq : R_const = Real.sqrt 3 / Real.sqrt 7 := Real.sqrt_div (by norm_num) 7
  -- Exact trig evaluations of `k`, `k1`, and `θ` for all 6 values of `k`!
  have htrig :
      inner ℝ m_k (deformEqVert 0 k) = Real.sqrt 3 / 2 ∧
      inner ℝ m_k (deformEqVert 0 k1) = Real.sqrt 3 / 2 ∧
      inner ℝ t_k (deformEqVert 0 k) = -(1 / 2) ∧
      inner ℝ t_k (deformEqVert 0 k1) = 1 / 2 ∧
      inner ℝ N0 (deformEqVert 0 k) = R_const ∧
      inner ℝ N0 (deformEqVert 0 k1) = R_const ∧
      inner ℝ N0 pole = R_const ∧
      inner ℝ m_k pole = 0 ∧
      inner ℝ t_k pole = 0 ∧
      inner ℝ N0 δN = 0 ∧
      0 < μ := by
    have hinner3 : ∀ u v : Euc 3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := fun u v => by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three]; ring
    have hsign_sq : signVal s ^ 2 = 1 := by cases s <;> simp [signVal]
    have hmp : inner ℝ m_k pole = 0 := by rw [hinner3]; simp [m_k, pole]
    have htp : inner ℝ t_k pole = 0 := by rw [hinner3]; simp [t_k, pole]
    have hNp : inner ℝ N0 pole = R_const := by
      rw [hinner3]; simp only [N0, hexFaceNormal, pole, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_add, hR_eq]
      rw [show signVal s * Real.sqrt 3 / Real.sqrt 7 * signVal s =
        (signVal s ^ 2) * (Real.sqrt 3 / Real.sqrt 7) by ring, hsign_sq, one_mul]
    have hN_m : inner ℝ N0 m_k = 2 / Real.sqrt 7 := by
      rw [hinner3]; simp only [N0, hexFaceNormal, m_k, θ, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
      have hcs := Real.cos_sq_add_sin_sq θ
      calc 2 * Real.cos θ / Real.sqrt 7 * Real.cos θ + 2 * Real.sin θ / Real.sqrt 7 * Real.sin θ
          = 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) / Real.sqrt 7 := by ring
        _ = 2 / Real.sqrt 7 := by rw [hcs, mul_one]
    have hN_t : inner ℝ N0 t_k = 0 := by
      rw [hinner3]; simp only [N0, hexFaceNormal, t_k, θ, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]; ring
    have hN_δN : inner ℝ N0 δN = 0 := by
      dsimp [δN]
      rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
        hN_m, hN_t, hNp, hR_eq]
      ring
    -- Verify the angle differences `θ - k*π/3 = π/6` and `(k1)*π/3 - θ = π/6` by `fin_cases k`!
    have hmk : inner ℝ m_k (deformEqVert 0 k) = Real.sqrt 3 / 2 ∧
        inner ℝ m_k (deformEqVert 0 k1) = Real.sqrt 3 / 2 ∧
        inner ℝ t_k (deformEqVert 0 k) = -(1 / 2) ∧
        inner ℝ t_k (deformEqVert 0 k1) = 1 / 2 ∧
        a1 = (deformOmega k + (if k = 1 then -2 else 0) * signVal s * Real.sqrt 3) / Real.sqrt 7 ∧
        a2 = (-deformOmega k1 + (if k1 = 1 then -2 else 0) * signVal s * Real.sqrt 3) / Real.sqrt 7 := by
      rw [deformEqVert_zero, deformEqVert_zero]
      have hdiff1 : ((k : ℝ) * Real.pi / 3) - θ = -(Real.pi / 6) := by dsimp [θ]; ring
      have h_mk : inner ℝ m_k (WithLp.toLp 2 ![Real.cos ((k : ℝ) * Real.pi / 3),
          Real.sin ((k : ℝ) * Real.pi / 3), 0]) = Real.sqrt 3 / 2 := by
        rw [hinner3]; simp only [m_k, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
        rw [show Real.cos θ * Real.cos ((k : ℝ) * Real.pi / 3) + Real.sin θ * Real.sin ((k : ℝ) * Real.pi / 3) =
          Real.cos (((k : ℝ) * Real.pi / 3) - θ) by rw [Real.cos_sub]; ring,
          hdiff1, Real.cos_neg, Real.cos_pi_div_six]
      have h_tk : inner ℝ t_k (WithLp.toLp 2 ![Real.cos ((k : ℝ) * Real.pi / 3),
          Real.sin ((k : ℝ) * Real.pi / 3), 0]) = -(1 / 2) := by
        rw [hinner3]; simp only [t_k, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
        rw [show -Real.sin θ * Real.cos ((k : ℝ) * Real.pi / 3) + Real.cos θ * Real.sin ((k : ℝ) * Real.pi / 3) =
          Real.sin (((k : ℝ) * Real.pi / 3) - θ) by rw [Real.sin_sub]; ring,
          hdiff1, Real.sin_neg, Real.sin_pi_div_six]
      have hcos_k1 : Real.cos ((k1 : ℝ) * Real.pi / 3) = Real.cos (((k : ℝ) + 1) * Real.pi / 3) :=
        (cos_sin_next_hex k).1
      have hsin_k1 : Real.sin ((k1 : ℝ) * Real.pi / 3) = Real.sin (((k : ℝ) + 1) * Real.pi / 3) :=
        (cos_sin_next_hex k).2
      have hdiff2 : (((k : ℝ) + 1) * Real.pi / 3) - θ = Real.pi / 6 := by dsimp [θ]; ring
      have h_mk1 : inner ℝ m_k (WithLp.toLp 2 ![Real.cos ((k1 : ℝ) * Real.pi / 3),
          Real.sin ((k1 : ℝ) * Real.pi / 3), 0]) = Real.sqrt 3 / 2 := by
        rw [hinner3]; simp only [m_k, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero, hcos_k1, hsin_k1]
        rw [show Real.cos θ * Real.cos (((k : ℝ) + 1) * Real.pi / 3) +
            Real.sin θ * Real.sin (((k : ℝ) + 1) * Real.pi / 3) =
            Real.cos ((((k : ℝ) + 1) * Real.pi / 3) - θ) by rw [Real.cos_sub]; ring,
          hdiff2, Real.cos_pi_div_six]
      have h_tk1 : inner ℝ t_k (WithLp.toLp 2 ![Real.cos ((k1 : ℝ) * Real.pi / 3),
          Real.sin ((k1 : ℝ) * Real.pi / 3), 0]) = 1 / 2 := by
        rw [hinner3]; simp only [t_k, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero, hcos_k1, hsin_k1]
        rw [show -Real.sin θ * Real.cos (((k : ℝ) + 1) * Real.pi / 3) +
            Real.cos θ * Real.sin (((k : ℝ) + 1) * Real.pi / 3) =
            Real.sin ((((k : ℝ) + 1) * Real.pi / 3) - θ) by rw [Real.sin_sub]; ring,
          hdiff2, Real.sin_pi_div_six]
      have ha1_eq : a1 = (deformOmega k + (if k = 1 then -2 else 0) * signVal s * Real.sqrt 3) / Real.sqrt 7 := by
        dsimp [a1]; rw [hinner3]
        simp only [N0, hexFaceNormal, deformEqDeriv, θ, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        have hsin_eq : Real.sin θ * Real.cos ((k : ℝ) * Real.pi / 3) -
            Real.cos θ * Real.sin ((k : ℝ) * Real.pi / 3) = 1 / 2 := by
          rw [show Real.sin θ * Real.cos ((k : ℝ) * Real.pi / 3) - Real.cos θ * Real.sin ((k : ℝ) * Real.pi / 3) =
            -Real.sin (((k : ℝ) * Real.pi / 3) - θ) by rw [Real.sin_sub]; ring,
            hdiff1, Real.sin_neg, neg_neg, Real.sin_pi_div_six]
        have hstep : 2 * Real.cos θ / Real.sqrt 7 * (-deformOmega k * Real.sin ((k : ℝ) * Real.pi / 3)) +
            2 * Real.sin θ / Real.sqrt 7 * (deformOmega k * Real.cos ((k : ℝ) * Real.pi / 3)) =
            2 * deformOmega k * (Real.sin θ * Real.cos ((k : ℝ) * Real.pi / 3) -
              Real.cos θ * Real.sin ((k : ℝ) * Real.pi / 3)) / Real.sqrt 7 := by ring
        rw [hstep, hsin_eq]; ring
      have ha2_eq : a2 = (-deformOmega k1 + (if k1 = 1 then -2 else 0) * signVal s * Real.sqrt 3) / Real.sqrt 7 := by
        dsimp [a2]; rw [hinner3]
        simp only [N0, hexFaceNormal, deformEqDeriv, θ, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hcos_k1, hsin_k1]
        have hsin_eq : Real.sin θ * Real.cos (((k : ℝ) + 1) * Real.pi / 3) -
            Real.cos θ * Real.sin (((k : ℝ) + 1) * Real.pi / 3) = -(1 / 2) := by
          rw [show Real.sin θ * Real.cos (((k : ℝ) + 1) * Real.pi / 3) -
              Real.cos θ * Real.sin (((k : ℝ) + 1) * Real.pi / 3) =
            -Real.sin ((((k : ℝ) + 1) * Real.pi / 3) - θ) by rw [Real.sin_sub]; ring,
            hdiff2, Real.sin_pi_div_six]
        have hstep : 2 * Real.cos θ / Real.sqrt 7 * (-deformOmega k1 * Real.sin (((k : ℝ) + 1) * Real.pi / 3)) +
            2 * Real.sin θ / Real.sqrt 7 * (deformOmega k1 * Real.cos (((k : ℝ) + 1) * Real.pi / 3)) =
            2 * deformOmega k1 * (Real.sin θ * Real.cos (((k : ℝ) + 1) * Real.pi / 3) -
              Real.cos θ * Real.sin (((k : ℝ) + 1) * Real.pi / 3)) / Real.sqrt 7 := by ring
        rw [hstep, hsin_eq]; ring
      exact ⟨h_mk, h_mk1, h_tk, h_tk1, ha1_eq, ha2_eq⟩
    have hNk : inner ℝ N0 (deformEqVert 0 k) = R_const := by
      have h1 : N0 = (2 / Real.sqrt 7) • m_k + (Real.sqrt 3 / Real.sqrt 7) • pole := by
        ext i; fin_cases i <;> simp [N0, hexFaceNormal, m_k, pole, θ] <;> ring
      have hp0 : inner ℝ pole (deformEqVert 0 k) = 0 := by
        rw [deformEqVert_zero, hinner3]; simp [pole]
      rw [h1, inner_add_left, inner_smul_left, inner_smul_left, hmk.1, hp0]
      simp only [RCLike.conj_to_real, mul_zero, add_zero, hR_eq]; ring
    have hNk1 : inner ℝ N0 (deformEqVert 0 k1) = R_const := by
      have h1 : N0 = (2 / Real.sqrt 7) • m_k + (Real.sqrt 3 / Real.sqrt 7) • pole := by
        ext i; fin_cases i <;> simp [N0, hexFaceNormal, m_k, pole, θ] <;> ring
      have hp0 : inner ℝ pole (deformEqVert 0 k1) = 0 := by
        rw [deformEqVert_zero, hinner3]; simp [pole]
      rw [h1, inner_add_left, inner_smul_left, inner_smul_left, hmk.2.1, hp0]
      simp only [RCLike.conj_to_real, mul_zero, add_zero, hR_eq]; ring
    have hμ_pos : 0 < μ := by
      dsimp [μ]
      rw [hmk.2.2.2.2.1, hmk.2.2.2.2.2, ← add_div]
      have h3gt : (1 : ℝ) < Real.sqrt 3 := by
        have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num); nlinarith [Real.sqrt_nonneg 3]
      fin_cases k <;> cases s
      · -- (0, false)
        have hpos : 0 < deformOmega ⟨0, by decide⟩ +
            (if (⟨0, by decide⟩ : Fin 6) = 1 then -2 else 0) * signVal false * Real.sqrt 3 +
            (-deformOmega k1 + (if k1 = 1 then -2 else 0) * signVal false * Real.sqrt 3) := by
          simp [k1, deformOmega, signVal]; linarith
        exact mul_pos (by norm_num) (div_pos hpos h7pos)
      · exact absurd ⟨rfl, rfl⟩ hgood.1
      · -- (1, false)
        have hpos : 0 < deformOmega ⟨1, by decide⟩ +
            (if (⟨1, by decide⟩ : Fin 6) = 1 then -2 else 0) * signVal false * Real.sqrt 3 +
            (-deformOmega k1 + (if k1 = 1 then -2 else 0) * signVal false * Real.sqrt 3) := by
          simp [k1, deformOmega, signVal]; linarith
        exact mul_pos (by norm_num) (div_pos hpos h7pos)
      · exact absurd ⟨rfl, rfl⟩ hgood.2
      all_goals
        dsimp [k1, deformOmega, signVal]
        norm_num
        try positivity
    exact ⟨hmk.1, hmk.2.1, hmk.2.2.1, hmk.2.2.2.1, hNk, hNk1, hNp, hmp, htp, hN_δN, hμ_pos⟩
  obtain ⟨hmk, hmk1, htk, htk1, hNk, hNk1, hNp, hmp, htp, hN_δN, hμ_pos⟩ := htrig
  have hδ1 : inner ℝ δN (deformEqVert 0 k) + a1 = μ := by
    have hp0 : inner ℝ pole (deformEqVert 0 k) = 0 := by
      rw [deformEqVert_zero, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_three, pole]
    dsimp [δN]
    rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
      hmk, htk, hp0]
    simp only [RCLike.conj_to_real, mul_zero, add_zero]
    have hsq3' : -(Real.sqrt 3 * μ / 2) * (Real.sqrt 3 / 2) = -(3 / 4 : ℝ) * μ := by
      rw [show -(Real.sqrt 3 * μ / 2) * (Real.sqrt 3 / 2) = -(Real.sqrt 3 ^ 2) * μ / 4 by ring, hsq3]; ring
    rw [hsq3']; dsimp [μ]; ring
  have hδ2 : inner ℝ δN (deformEqVert 0 k1) + a2 = μ := by
    have hp0 : inner ℝ pole (deformEqVert 0 k1) = 0 := by
      rw [deformEqVert_zero, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_three, pole]
    dsimp [δN]
    rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
      hmk1, htk1, hp0]
    simp only [RCLike.conj_to_real, mul_zero, add_zero]
    have hsq3' : -(Real.sqrt 3 * μ / 2) * (Real.sqrt 3 / 2) = -(3 / 4 : ℝ) * μ := by
      rw [show -(Real.sqrt 3 * μ / 2) * (Real.sqrt 3 / 2) = -(Real.sqrt 3 ^ 2) * μ / 4 by ring, hsq3]; ring
    rw [hsq3']; dsimp [μ]; ring
  have hδ3 : inner ℝ δN pole = μ := by
    have hpp : inner ℝ pole pole = 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three, pole]
      cases s <;> simp [signVal]
    dsimp [δN]
    rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
      hmp, htp, hpp]
    simp only [RCLike.conj_to_real, mul_zero, zero_add, mul_one]
  -- Helper: if `g(0) = 0` and `HasDerivAt g c 0` with `0 < c`, then `∀ᶠ ε in 𝓝[>] 0, 0 < g ε`.
  have hpos_of_deriv : ∀ (g : ℝ → ℝ) (c : ℝ), g 0 = 0 → HasDerivAt g c 0 → 0 < c →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < g ε := by
    intro g c hg0 hgd hc
    have ht : Tendsto (fun ε : ℝ => ε⁻¹ * (g ε - g 0)) (𝓝[>] 0) (𝓝 c) := by
      simpa [smul_eq_mul] using hgd.tendsto_slope_zero_right
    have hev1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε⁻¹ * (g ε - g 0) :=
      ht.eventually (isOpen_lt continuous_const continuous_id |>.mem_nhds hc)
    have hev2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (0 : ℝ) < ε := self_mem_nhdsWithin
    filter_upwards [hev1, hev2] with ε h1 h2
    rw [hg0, sub_zero] at h1
    have := mul_pos h2 h1
    rwa [← mul_assoc, mul_inv_cancel₀ h2.ne', one_mul] at this
  -- Norm squared of `N0 + ε • δN`: `1 + ε^2 * ‖δN‖^2`!
  have hnorm_sq : ∀ ε : ℝ, ‖N0 + ε • δN‖ ^ 2 = 1 + ε ^ 2 * ‖δN‖ ^ 2 := fun ε => by
    rw [norm_add_sq_real, hN0_norm, one_pow, inner_smul_right, hN_δN, mul_zero, mul_zero, add_zero,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hnorm_pos : ∀ ε : ℝ, 0 < ‖N0 + ε • δN‖ := fun ε => by
    have h1 : 0 < ‖N0 + ε • δN‖ ^ 2 := by rw [hnorm_sq]; positivity
    exact lt_of_le_of_ne (norm_nonneg _) (fun h0 => by rw [← h0] at h1; norm_num at h1)
  -- For any `v : ℝ → Euc 3` with `⟪N0, v 0⟫ = R_const`, `HasDerivAt (⟪N0, v ·⟫) a 0`,
  -- `HasDerivAt (⟪δN, v ·⟫) b 0`, and `⟪δN, v 0⟫ + a = μ`, we get `R_const < ⟪N(ε), v ε⟫` eventually!
  have hvert_gt : ∀ (v : ℝ → Euc 3) (a b : ℝ),
      inner ℝ N0 (v 0) = R_const →
      HasDerivAt (fun ε => inner ℝ N0 (v ε)) a 0 →
      HasDerivAt (fun ε => inner ℝ δN (v ε)) b 0 →
      inner ℝ δN (v 0) + a = μ →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        R_const < inner ℝ ((‖N0 + ε • δN‖)⁻¹ • (N0 + ε • δN)) (v ε) := by
    intro v a b hv0 hda hdb hμeq
    let f : ℝ → ℝ := fun ε => inner ℝ N0 (v ε) + ε * inner ℝ δN (v ε)
    have hf_eq : ∀ ε, f ε = inner ℝ (N0 + ε • δN) (v ε) := fun ε => by
      dsimp only [f]; symm; rw [inner_add_left, real_inner_smul_left]
    have hf0 : f 0 = R_const := by dsimp [f]; rw [zero_mul, add_zero, hv0]
    have hfd : HasDerivAt f μ 0 := by
      have hmul : HasDerivAt (fun ε : ℝ => ε * inner ℝ δN (v ε)) (1 * inner ℝ δN (v 0) + 0 * b) 0 :=
        (hasDerivAt_id (0 : ℝ)).fun_mul hdb
      rw [one_mul, zero_mul, add_zero] at hmul
      have hadd := hda.fun_add hmul
      rwa [show a + inner ℝ δN (v 0) = μ by linarith] at hadd
    have hf_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < f ε :=
      (hfd.continuousAt.eventually ((isOpen_lt continuous_const continuous_id).mem_nhds
        (show (0 : ℝ) < f 0 by rw [hf0]; exact R_const_pos))).filter_mono nhdsWithin_le_nhds
    let g : ℝ → ℝ := fun ε => f ε ^ 2 - R_const ^ 2 * (1 + ε ^ 2 * ‖δN‖ ^ 2)
    have hg0 : g 0 = 0 := by dsimp [g]; rw [hf0]; ring
    have hgd : HasDerivAt g (2 * R_const * μ) 0 := by
      have h1 := hfd.pow 2
      rw [hf0, show ((2 : ℕ) : ℝ) * R_const ^ (2 - 1) * μ = 2 * R_const * μ by norm_num] at h1
      have hsq : HasDerivAt (fun ε : ℝ => ε ^ 2) ((2 : ℕ) * (0 : ℝ) ^ (2 - 1) * 1) 0 :=
        (hasDerivAt_id (0 : ℝ)).fun_pow 2
      have h2 := ((hsq.mul_const (‖δN‖ ^ 2)).const_add 1).const_mul (R_const ^ 2)
      have hsub := h1.fun_sub h2
      rwa [show 2 * R_const * μ - R_const ^ 2 * (((2 : ℕ) : ℝ) * (0 : ℝ) ^ (2 - 1) * 1 * ‖δN‖ ^ 2) =
        2 * R_const * μ by norm_num] at hsub
    have hg_pos := hpos_of_deriv g (2 * R_const * μ) hg0 hgd
      (mul_pos (mul_pos (by norm_num) R_const_pos) hμ_pos)
    filter_upwards [hf_pos, hg_pos] with ε hfp hgp
    rw [inner_smul_left]; simp only [RCLike.conj_to_real]
    dsimp [g] at hgp
    rw [← hnorm_sq ε] at hgp
    rw [← hf_eq ε]
    have hlt : R_const * ‖N0 + ε • δN‖ < f ε := by
      nlinarith [hnorm_pos ε, R_const_pos, hfp]
    have := mul_lt_mul_of_pos_left hlt (inv_pos.mpr (hnorm_pos ε))
    rwa [show ‖N0 + ε • δN‖⁻¹ * (R_const * ‖N0 + ε • δN‖) = R_const by
      field_simp [(hnorm_pos ε).ne']] at this
  have hev1 := hvert_gt (fun ε => deformEqVert ε k) a1 (inner ℝ δN (deformEqDeriv k))
    hNk (hasDerivAt_inner_deformEqVert N0 k) (hasDerivAt_inner_deformEqVert δN k) hδ1
  have hev2 := hvert_gt (fun ε => deformEqVert ε k1) a2 (inner ℝ δN (deformEqDeriv k1))
    hNk1 (hasDerivAt_inner_deformEqVert N0 k1) (hasDerivAt_inner_deformEqVert δN k1) hδ2
  have hev3 := hvert_gt (fun _ => pole) 0 0 hNp
    (hasDerivAt_const 0 _) (hasDerivAt_const 0 _) (by linarith [hδ3])
  filter_upwards [hev1, hev2, hev3] with ε h1 h2 h3
  refine ⟨(‖N0 + ε • δN‖)⁻¹ • (N0 + ε • δN), ?_, h1, h2, h3⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hnorm_pos ε)),
    inv_mul_cancel₀ (hnorm_pos ε).ne']

/-- Any unit `d` in the standard sector strictly beats the two top face normals `N_0^+, N_1^+`. -/
private lemma std_d_beats_top_normals (d : Euc 3) (hd_norm : ‖d‖ = 1)
    (hd_lo : (1 / 2 : ℝ) < d 2) (hd_hi : d 2 < 1)
    (hd_x : 0 ≤ d 0) (hd_y : Real.sqrt (1 - d 2 ^ 2) / 2 ≤ d 1) :
    R_const < inner ℝ d (hexFaceNormal 0 true) ∧
      R_const < inner ℝ d (hexFaceNormal 1 true) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hR_eq : R_const = Real.sqrt 3 / Real.sqrt 7 := Real.sqrt_div (by norm_num) 7
  have hd_sq : d 0 ^ 2 + d 1 ^ 2 = 1 - d 2 ^ 2 := by
    have h1 : ‖d‖ ^ 2 = d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_three]; ring
    rw [hd_norm, one_pow] at h1; linarith
  let r : ℝ := Real.sqrt (1 - d 2 ^ 2)
  have hd_y' : r / 2 ≤ d 1 := hd_y
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by nlinarith)
  have hr_sq : r ^ 2 = 1 - d 2 ^ 2 := Real.sq_sqrt (by nlinarith)
  have hcore : Real.sqrt 3 < r + Real.sqrt 3 * d 2 := by
    have h1 : 3 < (r + Real.sqrt 3 * d 2) ^ 2 := by
      have hlt : 1 - d 2 ^ 2 < Real.sqrt 3 * d 2 * r := by
        have hsq_lt : (1 - d 2 ^ 2) ^ 2 < (Real.sqrt 3 * d 2 * r) ^ 2 := by
          rw [mul_pow, mul_pow, hsq3, hr_sq]
          have h1m : 0 < 1 - d 2 ^ 2 := by nlinarith
          have h4t : 1 - d 2 ^ 2 < 3 * d 2 ^ 2 := by nlinarith
          nlinarith
        have hpos3 : 0 ≤ Real.sqrt 3 * d 2 * r := by positivity
        nlinarith [hsq_lt, hpos3]
      nlinarith [hr_sq, hsq3]
    have hrpos : 0 ≤ r + Real.sqrt 3 * d 2 := by positivity
    nlinarith [Real.sqrt_nonneg 3, hsq3, hrpos]
  have hinner3 : ∀ a b c : ℝ, inner ℝ d (WithLp.toLp 2 ![a, b, c]) = d 0 * a + d 1 * b + d 2 * c := by
    intro a b c; rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_three]; ring
  constructor
  · dsimp only [hexFaceNormal]
    rcases cos_sin_hex_mid 0 with ⟨_, hc, hs⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
    all_goals try exact absurd h (by decide)
    rw [hc, hs, hinner3]
    simp only [signVal, ↓reduceIte, one_mul]
    have hcomb : r ≤ Real.sqrt 3 * d 0 + d 1 := by
      have hd1_pos : 0 ≤ d 1 := by linarith [hr_pos, hd_y']
      have hsq_le : r ^ 2 ≤ (Real.sqrt 3 * d 0 + d 1) ^ 2 := by
        have hnn : 0 ≤ Real.sqrt 3 * d 0 * d 1 :=
          mul_nonneg (mul_nonneg (Real.sqrt_nonneg 3) hd_x) hd1_pos
        nlinarith [hr_sq, hd_sq, hsq3, hnn]
      have hpos : 0 ≤ Real.sqrt 3 * d 0 + d 1 :=
        add_nonneg (mul_nonneg (Real.sqrt_nonneg 3) hd_x) hd1_pos
      nlinarith [hr_pos, hpos, hsq_le]
    rw [hR_eq, show d 0 * (2 * (Real.sqrt 3 / 2) / Real.sqrt 7) +
        d 1 * (2 * (1 / 2) / Real.sqrt 7) + d 2 * (Real.sqrt 3 / Real.sqrt 7) =
        (Real.sqrt 3 * d 0 + d 1 + Real.sqrt 3 * d 2) / Real.sqrt 7 by ring]
    exact div_lt_div_of_pos_right (by linarith) (Real.sqrt_pos.mpr (by norm_num))
  · dsimp only [hexFaceNormal]
    rcases cos_sin_hex_mid 1 with ⟨h, _, _⟩ | ⟨_, hc, hs⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
    all_goals try exact absurd h (by decide)
    rw [hc, hs, hinner3]
    simp only [signVal, ↓reduceIte, one_mul, mul_zero, zero_div, zero_add]
    rw [hR_eq, show d 1 * (2 * 1 / Real.sqrt 7) + d 2 * (Real.sqrt 3 / Real.sqrt 7) =
        (2 * d 1 + Real.sqrt 3 * d 2) / Real.sqrt 7 by ring]
    exact div_lt_div_of_pos_right (by linarith) (Real.sqrt_pos.mpr (by norm_num))

/-- Nonzero determinant and strictly positive Cramer coordinates of `hexFaceNormal k s` in the
basis `(u_k, u_{k+1}, s e_3)` of its face. -/
private lemma hexFace_det3_and_cramer (k : Fin 6) (s : Bool) :
    let k1 : Fin 6 := ⟨(k.val + 1) % 6, Nat.mod_lt _ (by decide)⟩
    let pole : Euc 3 := WithLp.toLp 2 ![0, 0, signVal s]
    let v0 : Euc 3 := deformEqVert 0 k
    let v1 : Euc 3 := deformEqVert 0 k1
    let y : Euc 3 := hexFaceNormal k s
    det3 v0 v1 pole ≠ 0 ∧
      0 < det3 y v1 pole / det3 v0 v1 pole ∧
      0 < det3 v0 y pole / det3 v0 v1 pole ∧
      0 < det3 v0 v1 y / det3 v0 v1 pole := by
  intro k1 pole v0 v1 y
  have hcos_k1 := (cos_sin_next_hex k).1
  have hsin_k1 := (cos_sin_next_hex k).2
  have hdet0 : det3 v0 v1 pole = signVal s * (Real.sqrt 3 / 2) := by
    dsimp [v0, v1, det3, pole]
    rw [deformEqVert_zero, deformEqVert_zero]
    dsimp
    rw [hcos_k1, hsin_k1]
    have hsin_diff : Real.sin (((k : ℝ) + 1) * Real.pi / 3) * Real.cos ((k : ℝ) * Real.pi / 3) -
        Real.cos (((k : ℝ) + 1) * Real.pi / 3) * Real.sin ((k : ℝ) * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [show Real.sin (((k : ℝ) + 1) * Real.pi / 3) * Real.cos ((k : ℝ) * Real.pi / 3) -
          Real.cos (((k : ℝ) + 1) * Real.pi / 3) * Real.sin ((k : ℝ) * Real.pi / 3) =
          Real.sin ((((k : ℝ) + 1) * Real.pi / 3) - ((k : ℝ) * Real.pi / 3)) by rw [Real.sin_sub],
        show (((k : ℝ) + 1) * Real.pi / 3) - ((k : ℝ) * Real.pi / 3) = Real.pi / 3 by ring,
        Real.sin_pi_div_three]
    linear_combination signVal s * hsin_diff
  have hdet0_ne : det3 v0 v1 pole ≠ 0 := by
    rw [hdet0]; apply mul_ne_zero
    · cases s <;> simp [signVal]
    · positivity
  have hy_comb : y = (2 / (7 * R_const)) • v0 + (2 / (7 * R_const)) • v1 +
      (3 / (7 * R_const)) • pole := by
    dsimp [y, v0, v1, hexFaceNormal, pole]
    rw [deformEqVert_zero, deformEqVert_zero]
    have hR_eq : R_const = Real.sqrt 3 / Real.sqrt 7 := Real.sqrt_div (by norm_num) 7
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    have h3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h7ne : Real.sqrt 7 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    let θ : ℝ := ((k : ℝ) + 1 / 2) * Real.pi / 3
    have hcos_sum : Real.cos ((k : ℝ) * Real.pi / 3) + Real.cos (((k : ℝ) + 1) * Real.pi / 3) =
        Real.sqrt 3 * Real.cos θ := by
      have ha : (k : ℝ) * Real.pi / 3 = θ - Real.pi / 6 := by dsimp [θ]; ring
      have hb : ((k : ℝ) + 1) * Real.pi / 3 = θ + Real.pi / 6 := by dsimp [θ]; ring
      rw [ha, hb, Real.cos_sub, Real.cos_add, Real.cos_pi_div_six]; ring
    have hsin_sum : Real.sin ((k : ℝ) * Real.pi / 3) + Real.sin (((k : ℝ) + 1) * Real.pi / 3) =
        Real.sqrt 3 * Real.sin θ := by
      have ha : (k : ℝ) * Real.pi / 3 = θ - Real.pi / 6 := by dsimp [θ]; ring
      have hb : ((k : ℝ) + 1) * Real.pi / 3 = θ + Real.pi / 6 := by dsimp [θ]; ring
      rw [ha, hb, Real.sin_sub, Real.sin_add, Real.cos_pi_div_six]; ring
    have hcoeff : 2 / (7 * R_const) * Real.sqrt 3 = 2 / Real.sqrt 7 := by
      rw [hR_eq]
      calc 2 / (7 * (Real.sqrt 3 / Real.sqrt 7)) * Real.sqrt 3
          = 2 * Real.sqrt 7 * Real.sqrt 3 / (7 * Real.sqrt 3) := by field_simp [h3ne, h7ne]
        _ = 2 * Real.sqrt 7 / 7 := by field_simp [h3ne]
        _ = 2 / Real.sqrt 7 := by field_simp [h7ne]; nlinarith [hsq7]
    have hcoeff3 : 3 / (7 * R_const) = Real.sqrt 3 / Real.sqrt 7 := by
      rw [hR_eq]
      calc 3 / (7 * (Real.sqrt 3 / Real.sqrt 7))
          = 3 * Real.sqrt 7 / (7 * Real.sqrt 3) := by field_simp [h3ne, h7ne]
        _ = Real.sqrt 3 / Real.sqrt 7 := by field_simp [h3ne, h7ne]; nlinarith [hsq3, hsq7]
    ext i; fin_cases i
    · dsimp; rw [hcos_k1, mul_zero, add_zero, ← mul_add, hcos_sum]
      calc 2 * Real.cos θ / Real.sqrt 7 = (2 / Real.sqrt 7) * Real.cos θ := by ring
        _ = (2 / (7 * R_const) * Real.sqrt 3) * Real.cos θ := by rw [hcoeff]
        _ = 2 / (7 * R_const) * (Real.sqrt 3 * Real.cos θ) := by ring
    · dsimp; rw [hsin_k1, mul_zero, add_zero, ← mul_add, hsin_sum]
      calc 2 * Real.sin θ / Real.sqrt 7 = (2 / Real.sqrt 7) * Real.sin θ := by ring
        _ = (2 / (7 * R_const) * Real.sqrt 3) * Real.sin θ := by rw [hcoeff]
        _ = 2 / (7 * R_const) * (Real.sqrt 3 * Real.sin θ) := by ring
    · dsimp; rw [hcoeff3]; ring
  have h1 : det3 y v1 pole = (2 / (7 * R_const)) * det3 v0 v1 pole := by
    rw [hy_comb]; unfold det3; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have h2 : det3 v0 y pole = (2 / (7 * R_const)) * det3 v0 v1 pole := by
    rw [hy_comb]; unfold det3; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have h3 : det3 v0 v1 y = (3 / (7 * R_const)) * det3 v0 v1 pole := by
    rw [hy_comb]; unfold det3; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hRpos := R_const_pos
  refine ⟨hdet0_ne, ?_, ?_, ?_⟩
  · rw [h1, mul_div_cancel_right₀ _ hdet0_ne]; positivity
  · rw [h2, mul_div_cancel_right₀ _ hdet0_ne]; positivity
  · rw [h3, mul_div_cancel_right₀ _ hdet0_ne]; positivity

/-- Standard-position `lem:deform`: given a unit vector `d` in the standard sector
(`1/2 < d 2 < 1`, `0 ≤ d 0`, `√(1 - d 2 ^ 2)/2 ≤ d 1`), for all sufficiently small `ε > 0`
the deformed bipyramid union `{d}` has centered inradius strictly greater than `R_const`. -/
private lemma deform_regHexBipyramid_std (d : Euc 3) (hd_norm : ‖d‖ = 1)
    (hd_lo : (1 / 2 : ℝ) < d 2) (hd_hi : d 2 < 1)
    (hd_x : 0 ≤ d 0) (hd_y : Real.sqrt (1 - d 2 ^ 2) / 2 ≤ d 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      R_const < centeredInradius
        (({WithLp.toLp 2 ![0, 0, (1 : ℝ)], WithLp.toLp 2 ![0, 0, -1], d} : Finset (Euc 3)) ∪
          Finset.univ.image (deformEqVert ε)) := by
  let Pset : ℝ → Finset (Euc 3) := fun ε =>
    ({WithLp.toLp 2 ![0, 0, (1 : ℝ)], WithLp.toLp 2 ![0, 0, -1], d} : Finset (Euc 3)) ∪
      Finset.univ.image (deformEqVert ε)
  have hd_beats_top := std_d_beats_top_normals d hd_norm hd_lo hd_hi hd_x hd_y
  -- Combine the finitely many `good_face_strict_inradius` events into one `ε₀ > 0`!
  have hall_good : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ p : Fin 6 × Bool, (¬ (p.1 = 0 ∧ p.2 = true) ∧ ¬ (p.1 = 1 ∧ p.2 = true)) →
        let k1 : Fin 6 := ⟨(p.1.val + 1) % 6, Nat.mod_lt _ (by decide)⟩
        let pole : Euc 3 := WithLp.toLp 2 ![0, 0, signVal p.2]
        ∃ N : Euc 3, ‖N‖ = 1 ∧
          R_const < inner ℝ N (deformEqVert ε p.1) ∧
          R_const < inner ℝ N (deformEqVert ε k1) ∧
          R_const < inner ℝ N pole := by
    rw [Filter.eventually_all]
    rintro ⟨k, s⟩
    by_cases hgood : ¬ (k = 0 ∧ s = true) ∧ ¬ (k = 1 ∧ s = true)
    · exact (good_face_strict_inradius k s hgood).mono fun ε hε _ => hε
    · exact Filter.Eventually.of_forall fun _ h => absurd h hgood
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hall_good
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := hall_good
  -- Proof by contradiction along a sequence `ε_m → 0⁺`!
  by_contra hnot
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnot
  push Not at hnot
  have hex_seq : ∀ m : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε < min ε₀ (1 / ((m : ℝ) + 1)) ∧
      centeredInradius (Pset ε) ≤ R_const := by
    intro m
    obtain ⟨ε, hε_ball, hε_pos, hε_le⟩ := hnot (min ε₀ (1 / ((m : ℝ) + 1))) (lt_min hε₀_pos (by positivity))
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos] at hε_ball
    exact ⟨ε, hε_pos, hε_ball, hε_le⟩
  choose ε hε_pos hε_lt hε_rad using hex_seq
  have hε_tend : Tendsto ε atTop (𝓝 0) :=
    squeeze_zero (fun m => (hε_pos m).le) (fun m => (hε_lt m).le.trans (min_le_right _ _))
      tendsto_one_div_add_atTop_nhds_zero_nat
  -- For each `m`, compactness of `S^2` gives a minimizer `y m ∈ S^2` with `supportFunc (Pset (ε m)) (y m) ≤ R_const`!
  have hex_y : ∀ m : ℕ, ∃ y : Euc 3, ‖y‖ = 1 ∧ ∀ u ∈ Pset (ε m), inner ℝ y u ≤ R_const := by
    intro m
    have hcomp : IsCompact (Metric.sphere (0 : Euc 3) 1) := isCompact_sphere _ _
    have hne : (Metric.sphere (0 : Euc 3) 1).Nonempty :=
      ⟨WithLp.toLp 2 ![0, 0, 1], by simp [Metric.mem_sphere, EuclideanSpace.norm_eq, Fin.sum_univ_three]⟩
    obtain ⟨y, hy_sph, hy_min⟩ := hcomp.exists_isMinOn hne (continuous_supportFunc (Pset (ε m))).continuousOn
    have hy_norm : ‖y‖ = 1 := by simpa [Metric.mem_sphere] using hy_sph
    have hsup_eq : supportFunc (Pset (ε m)) y = centeredInradius (Pset (ε m)) := by
      apply le_antisymm
      · apply le_csInf
        · exact ⟨supportFunc (Pset (ε m)) y, y, hy_norm, rfl⟩
        · rintro _ ⟨w, hw, rfl⟩
          exact hy_min (by simpa [Metric.mem_sphere] using hw)
      · exact centeredInradius_le_supportFunc hy_norm
    have hPne : (Pset (ε m)).Nonempty := ⟨WithLp.toLp 2 ![0, 0, 1], by simp [Pset]⟩
    refine ⟨y, hy_norm, fun u hu => ?_⟩
    have hle : inner ℝ y u ≤ supportFunc (Pset (ε m)) y := by
      unfold supportFunc; rw [dif_pos hPne]
      exact Finset.le_sup' (f := fun v => inner ℝ y v) hu
    linarith [hε_rad m]
  choose y hy_norm hy_le using hex_y
  -- Extract a convergent subsequence `y (φ m) → y_lim ∈ S^2`.
  have hcomp : IsCompact (Metric.sphere (0 : Euc 3) 1) := isCompact_sphere _ _
  obtain ⟨y_lim, hy_lim_sph, φ, hφ_mono, hy_tend⟩ :=
    hcomp.tendsto_subseq (fun m => show y m ∈ Metric.sphere (0 : Euc 3) 1 by
      simpa [Metric.mem_sphere] using hy_norm m)
  have hy_lim_norm : ‖y_lim‖ = 1 := by simpa [Metric.mem_sphere] using hy_lim_sph
  have hε_sub : Tendsto (fun m => ε (φ m)) atTop (𝓝 0) :=
    hε_tend.comp hφ_mono.tendsto_atTop
  -- Pass to the limit: `supportFunc regHexBipyramid y_lim ≤ R_const` AND `inner ℝ y_lim d ≤ R_const`!
  have hy_lim_d : inner ℝ y_lim d ≤ R_const :=
    le_of_tendsto (hy_tend.inner tendsto_const_nhds)
      (Eventually.of_forall fun m => hy_le (φ m) d (by simp [Pset]))
  have hy_lim_hex : supportFunc regHexBipyramid y_lim ≤ R_const := by
    have hne : regHexBipyramid.Nonempty := ⟨WithLp.toLp 2 ![0, 0, 1], by simp [regHexBipyramid]⟩
    unfold supportFunc; rw [dif_pos hne, Finset.sup'_le_iff]
    intro u hu
    simp only [regHexBipyramid, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and] at hu
    rcases hu with (rfl | rfl) | ⟨k, rfl⟩
    · exact le_of_tendsto (hy_tend.inner tendsto_const_nhds)
        (Eventually.of_forall fun m => hy_le (φ m) _ (by simp [Pset]))
    · exact le_of_tendsto (hy_tend.inner tendsto_const_nhds)
        (Eventually.of_forall fun m => hy_le (φ m) _ (by simp [Pset]))
    · have hvt : Tendsto (fun m => deformEqVert (ε (φ m)) k) atTop (𝓝 (deformEqVert 0 k)) :=
        ((continuous_deformEqVert k).tendsto 0).comp hε_sub
      rw [deformEqVert_zero] at hvt
      exact le_of_tendsto (hy_tend.inner hvt)
        (Eventually.of_forall fun m => hy_le (φ m) _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ k))))
  -- Hence `y_lim ∈ regHexBipyramidNormals`, so `y_lim = hexFaceNormal k s`!
  have hy_lim_eq : supportFunc regHexBipyramid y_lim = R_const :=
    le_antisymm hy_lim_hex (supportFunc_regHexBipyramid_ge_and_eq.1 y_lim hy_lim_norm)
  have hy_lim_norm_mem : y_lim ∈ (regHexBipyramidNormals : Set (Euc 3)) := by
    rw [← supportFunc_regHexBipyramid_ge_and_eq.2]; exact ⟨hy_lim_norm, hy_lim_eq⟩
  simp only [Finset.mem_coe, regHexBipyramidNormals, Finset.mem_image, Finset.mem_univ, true_and] at hy_lim_norm_mem
  obtain ⟨⟨k, s⟩, hks_eq⟩ := hy_lim_norm_mem
  have hy_lim_is : y_lim = hexFaceNormal k s := hks_eq.symm
  -- Exclude `(0, true)` and `(1, true)` using `d`!
  have hgood : ¬ (k = 0 ∧ s = true) ∧ ¬ (k = 1 ∧ s = true) := by
    constructor
    · rintro ⟨rfl, rfl⟩
      rw [hy_lim_is, real_inner_comm] at hy_lim_d
      linarith [hd_beats_top.1]
    · rintro ⟨rfl, rfl⟩
      rw [hy_lim_is, real_inner_comm] at hy_lim_d
      linarith [hd_beats_top.2]
  -- On the good face `(k, s)`, Cramer's rule gives strictly positive cone coordinates for `y (φ m)`!
  let k1 : Fin 6 := ⟨(k.val + 1) % 6, Nat.mod_lt _ (by decide)⟩
  let pole : Euc 3 := WithLp.toLp 2 ![0, 0, signVal s]
  let v0 : ℝ → Euc 3 := fun t => deformEqVert t k
  let v1 : ℝ → Euc 3 := fun t => deformEqVert t k1
  obtain ⟨hdet0_ne, hcram0_1, hcram0_2, hcram0_3⟩ := hexFace_det3_and_cramer k s
  have hcram0 :
      0 < det3 y_lim (v1 0) pole / det3 (v0 0) (v1 0) pole ∧
      0 < det3 (v0 0) y_lim pole / det3 (v0 0) (v1 0) pole ∧
      0 < det3 (v0 0) (v1 0) y_lim / det3 (v0 0) (v1 0) pole := by
    rw [hy_lim_is]
    exact ⟨hcram0_1, hcram0_2, hcram0_3⟩
  -- Continuity along `(y (φ m), ε (φ m)) → (y_lim, 0)` gives `det ≠ 0` and all 3 Cramer coeffs `> 0` eventually!
  have hv0_t : Tendsto (fun m => v0 (ε (φ m))) atTop (𝓝 (v0 0)) :=
    ((continuous_deformEqVert k).tendsto 0).comp hε_sub
  have hv1_t : Tendsto (fun m => v1 (ε (φ m))) atTop (𝓝 (v1 0)) :=
    ((continuous_deformEqVert k1).tendsto 0).comp hε_sub
  have hdet_t : Tendsto (fun m => det3 (v0 (ε (φ m))) (v1 (ε (φ m))) pole) atTop
      (𝓝 (det3 (v0 0) (v1 0) pole)) :=
    ((continuous_det3 continuous_fst continuous_snd continuous_const).tendsto (v0 0, v1 0)).comp
      (hv0_t.prodMk_nhds hv1_t)
  have hc0_t : Tendsto (fun m => det3 (y (φ m)) (v1 (ε (φ m))) pole /
      det3 (v0 (ε (φ m))) (v1 (ε (φ m))) pole) atTop
      (𝓝 (det3 y_lim (v1 0) pole / det3 (v0 0) (v1 0) pole)) :=
    (((continuous_det3 continuous_fst continuous_snd continuous_const).tendsto (y_lim, v1 0)).comp
      (hy_tend.prodMk_nhds hv1_t)).div hdet_t hdet0_ne
  have hc1_t : Tendsto (fun m => det3 (v0 (ε (φ m))) (y (φ m)) pole /
      det3 (v0 (ε (φ m))) (v1 (ε (φ m))) pole) atTop
      (𝓝 (det3 (v0 0) y_lim pole / det3 (v0 0) (v1 0) pole)) :=
    (((continuous_det3 continuous_fst continuous_snd continuous_const).tendsto (v0 0, y_lim)).comp
      (hv0_t.prodMk_nhds hy_tend)).div hdet_t hdet0_ne
  have hc2_t : Tendsto (fun m => det3 (v0 (ε (φ m))) (v1 (ε (φ m))) (y (φ m)) /
      det3 (v0 (ε (φ m))) (v1 (ε (φ m))) pole) atTop
      (𝓝 (det3 (v0 0) (v1 0) y_lim / det3 (v0 0) (v1 0) pole)) :=
    (((continuous_det3 (continuous_fst.comp continuous_fst) (continuous_snd.comp continuous_fst)
      continuous_snd).tendsto ((v0 0, v1 0), y_lim)).comp
      ((hv0_t.prodMk_nhds hv1_t).prodMk_nhds hy_tend)).div hdet_t hdet0_ne
  have hev_det : ∀ᶠ m in atTop, det3 (v0 (ε (φ m))) (v1 (ε (φ m))) pole ≠ 0 :=
    hdet_t.eventually (isOpen_ne.mem_nhds hdet0_ne)
  have hev_c0 : ∀ᶠ m in atTop,
      0 < det3 (y (φ m)) (v1 (ε (φ m))) pole / det3 (v0 (ε (φ m))) (v1 (ε (φ m))) pole :=
    hc0_t.eventually (isOpen_lt continuous_const continuous_id |>.mem_nhds hcram0.1)
  have hev_c1 : ∀ᶠ m in atTop,
      0 < det3 (v0 (ε (φ m))) (y (φ m)) pole / det3 (v0 (ε (φ m))) (v1 (ε (φ m))) pole :=
    hc1_t.eventually (isOpen_lt continuous_const continuous_id |>.mem_nhds hcram0.2.1)
  have hev_c2 : ∀ᶠ m in atTop,
      0 < det3 (v0 (ε (φ m))) (v1 (ε (φ m))) (y (φ m)) / det3 (v0 (ε (φ m))) (v1 (ε (φ m))) pole :=
    hc2_t.eventually (isOpen_lt continuous_const continuous_id |>.mem_nhds hcram0.2.2)
  obtain ⟨m, hdetm, hc0m, hc1m, hc2m⟩ := (hev_det.and (hev_c0.and (hev_c1.and hev_c2))).exists
  have hεm_ball : dist (ε (φ m)) 0 < ε₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (hε_pos (φ m))]
    exact (hε_lt (φ m)).trans_le (min_le_left _ _)
  obtain ⟨N, hN_norm, hNv0, hNv1, hNv2⟩ := hε₀ hεm_ball (hε_pos (φ m)) (k, s) hgood
  let vs : Fin 3 → Euc 3 := ![v0 (ε (φ m)), v1 (ε (φ m)), pole]
  let cs : Fin 3 → ℝ :=
    ![det3 (y (φ m)) (v1 (ε (φ m))) pole / det3 (v0 (ε (φ m))) (v1 (ε (φ m))) pole,
      det3 (v0 (ε (φ m))) (y (φ m)) pole / det3 (v0 (ε (φ m))) (v1 (ε (φ m))) pole,
      det3 (v0 (ε (φ m))) (v1 (ε (φ m))) (y (φ m)) / det3 (v0 (ε (φ m))) (v1 (ε (φ m))) pole]
  have hy_eq_sum : y (φ m) = ∑ i : Fin 3, cs i • vs i := by
    rw [Fin.sum_univ_three]
    simpa [cs, vs] using cramer3 (v0 (ε (φ m))) (v1 (ε (φ m))) pole (y (φ m)) hdetm
  obtain ⟨i, hi_gt⟩ := cone_support_gt hN_norm (hy_norm (φ m))
    (fun i => by fin_cases i <;> simpa [vs] using ‹_›)
    (fun i => by fin_cases i <;> dsimp [cs] <;> linarith)
    (by rw [Fin.sum_univ_three]; dsimp [cs]; linarith)
    hy_eq_sum
  have hi_le : inner ℝ (y (φ m)) (vs i) ≤ R_const := by
    fin_cases i
    · exact hy_le (φ m) (v0 (ε (φ m))) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
    · exact hy_le (φ m) (v1 (ε (φ m))) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k1)))
    · apply hy_le (φ m) pole
      cases s <;> simp [Pset, pole, signVal]
  linarith

/-- **Lemma `lem:deform` (Full version, arbitrary orientation `U₀` and polar-covering `D`):** -/
private theorem deform_regHexBipyramid (D : Finset (Euc 3))
    (hD_pol : IsPolarCovering D) (hD_unit : ∀ d ∈ D, ‖d‖ = 1)
    (U₀ : Euc 3 ≃ₗᵢ[ℝ] Euc 3)
    (hU₀_avoid : ∀ d ∈ D, |inner ℝ d (U₀ (WithLp.toLp 2 ![0, 0, 1]))| < 1)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ P : Euc 3 → Euc 3,
      (∀ u ∈ regHexBipyramid, ‖P u‖ = 1) ∧
      (∀ u ∈ regHexBipyramid, ‖P u - U₀ u‖ < δ) ∧
      R_const < centeredInradius (regHexBipyramid.image P ∪ D) := by
  let e3 : Euc 3 := WithLp.toLp 2 ![0, 0, 1]
  have he3_norm : ‖e3‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp [e3]
  have hUe3_norm : ‖U₀ e3‖ = 1 := by rw [U₀.norm_map, he3_norm]
  obtain ⟨d, hdD, hd_gt⟩ := hD_pol (U₀ e3) hUe3_norm
  have hd_lt : |inner ℝ d (U₀ e3)| < 1 := hU₀_avoid d hdD
  let d' : Euc 3 := U₀.symm d
  have hd'_norm : ‖d'‖ = 1 := by rw [U₀.symm.norm_map]; exact hD_unit d hdD
  have hd'_z : d' 2 = inner ℝ d (U₀ e3) := by
    have h1 : inner ℝ d (U₀ e3) = inner ℝ d' e3 := by
      have := U₀.symm.inner_map_map d (U₀ e3)
      simpa [d'] using this.symm
    rw [h1, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_three, e3]
  obtain ⟨S, hS_pres, hdS_lo, hdS_hi, hdS_x, hdS_y⟩ :=
    exists_hex_symmetry_to_sector d' hd'_norm (hd'_z.symm ▸ hd_gt) (hd'_z.symm ▸ hd_lt)
  have hstd := deform_regHexBipyramid_std (S d') (by rw [S.norm_map, hd'_norm])
    hdS_lo hdS_hi hdS_x hdS_y
  -- Continuity of `deformEqVert ε k` at `0`: pick `ε > 0` small enough that all 6 vertices move `< δ`!
  have hclose : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ k : Fin 6, ‖deformEqVert ε k - deformEqVert 0 k‖ < δ := by
    rw [Filter.eventually_all]
    intro k
    have hc : Continuous (fun ε => ‖deformEqVert ε k - deformEqVert 0 k‖) :=
      ((continuous_deformEqVert k).sub continuous_const).norm
    exact nhdsWithin_le_nhds ((isOpen_lt hc continuous_const).mem_nhds (by simpa using hδ))
  obtain ⟨ε, hε_rad, hε_close⟩ := (hstd.and hclose).exists
  -- Map each `u ∈ regHexBipyramid` via `S`, apply the standard deformation, then map back via `U₀ ∘ S⁻¹`!
  let deformStd : Euc 3 → Euc 3 := fun v =>
    if h : ∃ k : Fin 6, v = deformEqVert 0 k then deformEqVert ε (Classical.choose h) else v
  have hdeformStd_eq : ∀ k : Fin 6, deformStd (deformEqVert 0 k) = deformEqVert ε k := by
    intro k
    have hex : ∃ j : Fin 6, deformEqVert 0 k = deformEqVert 0 j := ⟨k, rfl⟩
    let j : Fin 6 := Classical.choose hex
    have hj : deformEqVert 0 k = deformEqVert 0 j := Classical.choose_spec hex
    have hkeq : j = k := by
      have h1 : deformEqVert 0 k = deformEqVert 0 j := hj
      rw [deformEqVert_zero, deformEqVert_zero] at h1
      have hc : Real.cos ((k : ℝ) * Real.pi / 3) = Real.cos ((j : ℝ) * Real.pi / 3) :=
        congrArg (fun x : Euc 3 => x 0) h1
      have hs : Real.sin ((k : ℝ) * Real.pi / 3) = Real.sin ((j : ℝ) * Real.pi / 3) :=
        congrArg (fun x : Euc 3 => x 1) h1
      by_contra hne
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      rcases cos_sin_hex k with ⟨hk, hck, hsk⟩ | ⟨hk, hck, hsk⟩ | ⟨hk, hck, hsk⟩ |
          ⟨hk, hck, hsk⟩ | ⟨hk, hck, hsk⟩ | ⟨hk, hck, hsk⟩ <;>
        rcases cos_sin_hex j with ⟨hj', hcj, hsj⟩ | ⟨hj', hcj, hsj⟩ |
            ⟨hj', hcj, hsj⟩ | ⟨hj', hcj, hsj⟩ | ⟨hj', hcj, hsj⟩ | ⟨hj', hcj, hsj⟩
      all_goals
        first
        | exact hne (hj'.trans hk.symm)
        | (rw [hck, hcj] at hc; rw [hsk, hsj] at hs; linarith)
    dsimp only [deformStd]; rw [dif_pos hex]; exact congrArg (deformEqVert ε) hkeq
  have hdeformStd_poleP : deformStd (WithLp.toLp 2 ![0, 0, 1]) = WithLp.toLp 2 ![0, 0, 1] := by
    unfold deformStd; rw [dif_neg]
    rintro ⟨k, hk⟩; rw [deformEqVert_zero] at hk
    have := congrArg (fun x : Euc 3 => x 2) hk; simp at this
  have hdeformStd_poleN : deformStd (WithLp.toLp 2 ![0, 0, -1]) = WithLp.toLp 2 ![0, 0, -1] := by
    unfold deformStd; rw [dif_neg]
    rintro ⟨k, hk⟩; rw [deformEqVert_zero] at hk
    have := congrArg (fun x : Euc 3 => x 2) hk; simp at this
  let T : Euc 3 ≃ₗᵢ[ℝ] Euc 3 := S.symm.trans U₀
  let P : Euc 3 → Euc 3 := fun u => T (deformStd (S u))
  refine ⟨P, ?_, ?_, ?_⟩
  · intro u hu
    have hSu : S u ∈ regHexBipyramid := by rw [← hS_pres]; exact Finset.mem_image_of_mem S hu
    rw [show ‖P u‖ = ‖deformStd (S u)‖ from T.norm_map _]
    simp only [regHexBipyramid, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and] at hSu
    rcases hSu with (h | h) | ⟨k, hk⟩
    · rw [h, hdeformStd_poleP, EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp
    · rw [h, hdeformStd_poleN, EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp
    · rw [← hk, ← deformEqVert_zero k, hdeformStd_eq k]; exact deformEqVert_unit ε k
  · intro u hu
    have hSu : S u ∈ regHexBipyramid := by rw [← hS_pres]; exact Finset.mem_image_of_mem S hu
    have hdiff : P u - U₀ u = T (deformStd (S u) - S u) := by
      simp [P, T, map_sub]
    rw [hdiff, T.norm_map]
    simp only [regHexBipyramid, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and] at hSu
    rcases hSu with (h | h) | ⟨k, hk⟩
    · rw [h, hdeformStd_poleP, sub_self, norm_zero]; exact hδ
    · rw [h, hdeformStd_poleN, sub_self, norm_zero]; exact hδ
    · rw [← hk, ← deformEqVert_zero k, hdeformStd_eq k]; exact hε_close k
  · -- Inradius is invariant under the isometry `T` and monotone under adding points of `D`!
    let Qstd : Finset (Euc 3) :=
      ({WithLp.toLp 2 ![0, 0, (1 : ℝ)], WithLp.toLp 2 ![0, 0, -1], S d'} : Finset (Euc 3)) ∪
        Finset.univ.image (deformEqVert ε)
    have hQsub : Qstd.image T ⊆ regHexBipyramid.image P ∪ D := by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      simp only [Qstd, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_univ, true_and] at hv
      rw [Finset.mem_union]
      rcases hv with (rfl | rfl | rfl) | ⟨k, rfl⟩
      · left
        have hmem : WithLp.toLp 2 ![0, 0, (1 : ℝ)] ∈ regHexBipyramid.image S := by
          rw [hS_pres]; simp [regHexBipyramid]
        obtain ⟨u, hu, hSu⟩ := Finset.mem_image.mp hmem
        exact Finset.mem_image.mpr ⟨u, hu, by simp [P, hSu, hdeformStd_poleP]⟩
      · left
        have hmem : WithLp.toLp 2 ![0, 0, (-1 : ℝ)] ∈ regHexBipyramid.image S := by
          rw [hS_pres]; simp [regHexBipyramid]
        obtain ⟨u, hu, hSu⟩ := Finset.mem_image.mp hmem
        exact Finset.mem_image.mpr ⟨u, hu, by simp [P, hSu, hdeformStd_poleN]⟩
      · right
        have : T (S d') = d := by simp [T, d']
        rwa [this]
      · left
        have hmem : deformEqVert 0 k ∈ regHexBipyramid.image S := by
          rw [hS_pres, deformEqVert_zero]
          simp only [regHexBipyramid, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          right; exact ⟨k, rfl⟩
        obtain ⟨u, hu, hSu⟩ := Finset.mem_image.mp hmem
        exact Finset.mem_image.mpr ⟨u, hu, by simp [P, hSu, hdeformStd_eq k]⟩
    have hQne : Qstd.Nonempty := ⟨WithLp.toLp 2 ![0, 0, 1], by simp [Qstd]⟩
    have hne_big : (regHexBipyramid.image P ∪ D).Nonempty := ⟨d, Finset.mem_union_right _ hdD⟩
    have hle : centeredInradius Qstd ≤ centeredInradius (regHexBipyramid.image P ∪ D) := by
      apply le_centeredInradius_of_forall (by omega) hne_big
      intro y hy
      obtain ⟨v, hv, hge⟩ := exists_mem_ge_centeredInradius hQne
        (show ‖T.symm y‖ = 1 by rw [T.symm.norm_map, hy])
      refine ⟨T v, hQsub (Finset.mem_image_of_mem T hv), ?_⟩
      have heq : inner ℝ y (T v) = inner ℝ (T.symm y) v := by
        have := T.symm.inner_map_map y (T v); simpa using this.symm
      rwa [heq]
    linarith [hε_rad]

end Deform

namespace ClosedCapBC

private lemma R_const_pos' : 0 < R_const := by
  unfold R_const; positivity

private lemma R_const_lt_one' : R_const < 1 := by
  have h1 : R_const ^ 2 = 3 / 7 := Real.sq_sqrt (by norm_num)
  nlinarith [R_const_pos']

private lemma interior_image_of_surjective_linear' {n r : ℕ}
    (π : Euc (n + r) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
    {K : Set (Euc (n + r))} {y : Euc (n + r)} (hy : y ∈ interior K) :
    π y ∈ interior (π '' K) := by
  have hopen : IsOpenMap π :=
    ContinuousLinearMap.isOpenMap (LinearMap.toContinuousLinearMap π) hπ
  exact interior_maximal (Set.image_mono interior_subset) (hopen _ isOpen_interior) ⟨y, hy, rfl⟩

/-! ### Section 1: Basic `Euc 3` cross product, orthonormal frame, and axis rotation -/

private noncomputable def cross3 (u v : Euc 3) : Euc 3 :=
  WithLp.toLp 2 ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

private lemma inner_eq_3 (x y : Euc 3) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three]; ring

private lemma norm_sq_3 (x : Euc 3) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_3]; ring

private lemma cross3_inner_left (u v : Euc 3) : inner ℝ u (cross3 u v) = 0 := by
  rw [inner_eq_3]; dsimp [cross3]; ring

private lemma cross3_inner_right (u v : Euc 3) : inner ℝ v (cross3 u v) = 0 := by
  rw [inner_eq_3]; dsimp [cross3]; ring

private lemma cross3_norm_sq (u v : Euc 3) :
    ‖cross3 u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - (inner ℝ u v) ^ 2 := by
  rw [norm_sq_3, norm_sq_3, norm_sq_3, inner_eq_3]; dsimp [cross3]; ring

/-- Build a rotation `R : Euc 3 ≃ₗᵢ[ℝ] Euc 3` around a unit axis `w` by angle `θ`.
Specifically, given an orthonormal triple `(w, w₁, w₂)` (with `w₂ = cross3 w w₁`),
`rotAxis w w₁ w₂ θ` fixes `w` and rotates the `(w₁, w₂)`-plane by `θ`. -/
private noncomputable def rotAxisLM (w w₁ w₂ : Euc 3) (θ : ℝ) : Euc 3 →ₗ[ℝ] Euc 3 :=
  { toFun := fun x =>
      (inner ℝ w x) • w +
      (Real.cos θ * inner ℝ w₁ x - Real.sin θ * inner ℝ w₂ x) • w₁ +
      (Real.sin θ * inner ℝ w₁ x + Real.cos θ * inner ℝ w₂ x) • w₂
    map_add' := fun x y => by
      simp only [inner_add_right]
      module
    map_smul' := fun c x => by
      simp only [inner_smul_right, RingHom.id_apply]
      module }

private lemma ortho3_decomp (w w₁ w₂ : Euc 3)
    (hw : ‖w‖ = 1) (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1)
    (h01 : inner ℝ w w₁ = 0) (h02 : inner ℝ w w₂ = 0) (h12 : inner ℝ w₁ w₂ = 0)
    (x : Euc 3) :
    x = (inner ℝ w x) • w + (inner ℝ w₁ x) • w₁ + (inner ℝ w₂ x) • w₂ := by
  have h10 : inner ℝ w₁ w = 0 := by rw [real_inner_comm]; exact h01
  have h20 : inner ℝ w₂ w = 0 := by rw [real_inner_comm]; exact h02
  have h21 : inner ℝ w₂ w₁ = 0 := by rw [real_inner_comm]; exact h12
  have h00 : inner ℝ w w = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
  have h11 : inner ℝ w₁ w₁ = 1 := by rw [real_inner_self_eq_norm_sq, hw₁, one_pow]
  have h22 : inner ℝ w₂ w₂ = 1 := by rw [real_inner_self_eq_norm_sq, hw₂, one_pow]
  let b : Fin 3 → Euc 3 := ![w, w₁, w₂]
  have hli : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hdot : ∀ k : Fin 3, inner ℝ (b k) (∑ j : Fin 3, c j • b j) = c k := fun k => by
      rw [inner_sum, Fin.sum_univ_three]
      simp only [inner_smul_right]
      fin_cases k
      · change c 0 * inner ℝ w w + c 1 * inner ℝ w w₁ + c 2 * inner ℝ w w₂ = c 0
        rw [h00, h01, h02]; ring
      · change c 0 * inner ℝ w₁ w + c 1 * inner ℝ w₁ w₁ + c 2 * inner ℝ w₁ w₂ = c 1
        rw [h10, h11, h12]; ring
      · change c 0 * inner ℝ w₂ w + c 1 * inner ℝ w₂ w₁ + c 2 * inner ℝ w₂ w₂ = c 2
        rw [h20, h21, h22]; ring
    have h0 := hdot i
    rw [hc, inner_zero_right] at h0
    exact h0.symm
  have hcard : Module.finrank ℝ (Euc 3) = Fintype.card (Fin 3) := by simp
  let B : Module.Basis (Fin 3) ℝ (Euc 3) := basisOfLinearIndependentOfCardEqFinrank hli hcard.symm
  have hx_eq : x = (B.repr x 0) • w + (B.repr x 1) • w₁ + (B.repr x 2) • w₂ := by
    have h := (B.sum_repr x).symm
    rw [Fin.sum_univ_three] at h
    have hB0 : B 0 = w := by simp [B, b]
    have hB1 : B 1 = w₁ := by simp [B, b]
    have hB2 : B 2 = w₂ := by simp [B, b]
    rw [hB0, hB1, hB2] at h
    exact h
  have hc0 : inner ℝ w x = B.repr x 0 := by
    conv_lhs => rw [hx_eq]
    rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
      h00, h01, h02]; ring
  have hc1 : inner ℝ w₁ x = B.repr x 1 := by
    conv_lhs => rw [hx_eq]
    rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
      h10, h11, h12]; ring
  have hc2 : inner ℝ w₂ x = B.repr x 2 := by
    conv_lhs => rw [hx_eq]
    rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
      h20, h21, h22]; ring
  rw [hc0, hc1, hc2, ← hx_eq]

private noncomputable def rotAxisEquiv (w w₁ w₂ : Euc 3)
    (hw : ‖w‖ = 1) (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1)
    (h01 : inner ℝ w w₁ = 0) (h02 : inner ℝ w w₂ = 0) (h12 : inner ℝ w₁ w₂ = 0)
    (θ : ℝ) : Euc 3 ≃ₗᵢ[ℝ] Euc 3 :=
  { toLinearEquiv :=
      LinearEquiv.ofLinear (rotAxisLM w w₁ w₂ θ) (rotAxisLM w w₁ w₂ (-θ))
        (by
          ext x
          simp only [LinearMap.comp_apply, LinearMap.id_apply, rotAxisLM, LinearMap.coe_mk, AddHom.coe_mk]
          have h10 : inner ℝ w₁ w = 0 := by rw [real_inner_comm]; exact h01
          have h20 : inner ℝ w₂ w = 0 := by rw [real_inner_comm]; exact h02
          have h21 : inner ℝ w₂ w₁ = 0 := by rw [real_inner_comm]; exact h12
          have h00 : inner ℝ w w = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
          have h11 : inner ℝ w₁ w₁ = 1 := by rw [real_inner_self_eq_norm_sq, hw₁, one_pow]
          have h22 : inner ℝ w₂ w₂ = 1 := by rw [real_inner_self_eq_norm_sq, hw₂, one_pow]
          simp only [inner_add_right, real_inner_smul_right, h00, h11, h22, h01, h02, h12, h10, h20, h21,
            mul_one, mul_zero, add_zero, zero_add, Real.cos_neg, Real.sin_neg]
          have hcs := Real.cos_sq_add_sin_sq θ
          have hc1 : Real.cos θ * (Real.cos θ * inner ℝ w₁ x - -Real.sin θ * inner ℝ w₂ x) -
              Real.sin θ * (-Real.sin θ * inner ℝ w₁ x + Real.cos θ * inner ℝ w₂ x) = inner ℝ w₁ x := by
            linear_combination inner ℝ w₁ x * hcs
          have hc2 : Real.sin θ * (Real.cos θ * inner ℝ w₁ x - -Real.sin θ * inner ℝ w₂ x) +
              Real.cos θ * (-Real.sin θ * inner ℝ w₁ x + Real.cos θ * inner ℝ w₂ x) = inner ℝ w₂ x := by
            linear_combination inner ℝ w₂ x * hcs
          rw [hc1, hc2]
          have hdec := ortho3_decomp w w₁ w₂ hw hw₁ hw₂ h01 h02 h12 x
          conv_rhs => rw [hdec])
        (by
          ext x
          simp only [LinearMap.comp_apply, LinearMap.id_apply, rotAxisLM, LinearMap.coe_mk, AddHom.coe_mk]
          have h10 : inner ℝ w₁ w = 0 := by rw [real_inner_comm]; exact h01
          have h20 : inner ℝ w₂ w = 0 := by rw [real_inner_comm]; exact h02
          have h21 : inner ℝ w₂ w₁ = 0 := by rw [real_inner_comm]; exact h12
          have h00 : inner ℝ w w = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
          have h11 : inner ℝ w₁ w₁ = 1 := by rw [real_inner_self_eq_norm_sq, hw₁, one_pow]
          have h22 : inner ℝ w₂ w₂ = 1 := by rw [real_inner_self_eq_norm_sq, hw₂, one_pow]
          simp only [inner_add_right, real_inner_smul_right, h00, h11, h22, h01, h02, h12, h10, h20, h21,
            mul_one, mul_zero, add_zero, zero_add, Real.cos_neg, Real.sin_neg]
          have hcs := Real.cos_sq_add_sin_sq θ
          have hc1 : Real.cos θ * (Real.cos θ * inner ℝ w₁ x - Real.sin θ * inner ℝ w₂ x) -
              -Real.sin θ * (Real.sin θ * inner ℝ w₁ x + Real.cos θ * inner ℝ w₂ x) = inner ℝ w₁ x := by
            linear_combination inner ℝ w₁ x * hcs
          have hc2 : -Real.sin θ * (Real.cos θ * inner ℝ w₁ x - Real.sin θ * inner ℝ w₂ x) +
              Real.cos θ * (Real.sin θ * inner ℝ w₁ x + Real.cos θ * inner ℝ w₂ x) = inner ℝ w₂ x := by
            linear_combination inner ℝ w₂ x * hcs
          rw [hc1, hc2]
          have hdec := ortho3_decomp w w₁ w₂ hw hw₁ hw₂ h01 h02 h12 x
          conv_rhs => rw [hdec])
    norm_map' := by
      intro x
      have h10 : inner ℝ w₁ w = 0 := by rw [real_inner_comm]; exact h01
      have h20 : inner ℝ w₂ w = 0 := by rw [real_inner_comm]; exact h02
      have h21 : inner ℝ w₂ w₁ = 0 := by rw [real_inner_comm]; exact h12
      have h00 : inner ℝ w w = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
      have h11 : inner ℝ w₁ w₁ = 1 := by rw [real_inner_self_eq_norm_sq, hw₁, one_pow]
      have h22 : inner ℝ w₂ w₂ = 1 := by rw [real_inner_self_eq_norm_sq, hw₂, one_pow]
      have hsq : ‖rotAxisLM w w₁ w₂ θ x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
        have hx := ortho3_decomp w w₁ w₂ hw hw₁ hw₂ h01 h02 h12 x
        conv_rhs => rw [hx]
        simp only [rotAxisLM, LinearMap.coe_mk, AddHom.coe_mk, inner_add_left, inner_add_right,
          real_inner_smul_left, real_inner_smul_right, h00, h11, h22, h01, h02, h12,
          h10, h20, h21, mul_one, mul_zero, add_zero, zero_add]
        have hcs := Real.cos_sq_add_sin_sq θ
        linear_combination ((inner ℝ w₁ x) ^ 2 + (inner ℝ w₂ x) ^ 2) * hcs
      change ‖rotAxisLM w w₁ w₂ θ x‖ = ‖x‖
      nlinarith [hsq, norm_nonneg (rotAxisLM w w₁ w₂ θ x), norm_nonneg x] }

private lemma rotAxisEquiv_apply (w w₁ w₂ : Euc 3)
    (hw : ‖w‖ = 1) (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1)
    (h01 : inner ℝ w w₁ = 0) (h02 : inner ℝ w w₂ = 0) (h12 : inner ℝ w₁ w₂ = 0)
    (θ : ℝ) (x : Euc 3) :
    rotAxisEquiv w w₁ w₂ hw hw₁ hw₂ h01 h02 h12 θ x = rotAxisLM w w₁ w₂ θ x := rfl

private lemma rotAxisEquiv_isRotation3 (w w₁ w₂ : Euc 3)
    (hw : ‖w‖ = 1) (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1)
    (h01 : inner ℝ w w₁ = 0) (h02 : inner ℝ w w₂ = 0) (h12 : inner ℝ w₁ w₂ = 0)
    (θ : ℝ) :
    IsRotation3 (rotAxisEquiv w w₁ w₂ hw hw₁ hw₂ h01 h02 h12 θ) := by
  unfold IsRotation3
  have h10 : inner ℝ w₁ w = 0 := by rw [real_inner_comm]; exact h01
  have h20 : inner ℝ w₂ w = 0 := by rw [real_inner_comm]; exact h02
  have h21 : inner ℝ w₂ w₁ = 0 := by rw [real_inner_comm]; exact h12
  have h00 : inner ℝ w w = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
  have h11 : inner ℝ w₁ w₁ = 1 := by rw [real_inner_self_eq_norm_sq, hw₁, one_pow]
  have h22 : inner ℝ w₂ w₂ = 1 := by rw [real_inner_self_eq_norm_sq, hw₂, one_pow]
  let v : Fin 3 → Euc 3 := ![w, w₁, w₂]
  let e : (Fin 3 → ℝ) ≃ₗ[ℝ] Euc 3 :=
    LinearEquiv.ofLinear
      { toFun := fun c => c 0 • w + c 1 • w₁ + c 2 • w₂
        map_add' := fun a b => by simp only [Pi.add_apply]; module
        map_smul' := fun r a => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; module }
      { toFun := fun x i => inner ℝ (v i) x
        map_add' := fun x y => by ext i; exact inner_add_right _ _ _
        map_smul' := fun r x => by ext i; simp [inner_smul_right] }
      (by
        ext x
        simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
          v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons]
        have hdec := ortho3_decomp w w₁ w₂ hw hw₁ hw₂ h01 h02 h12 x
        conv_rhs => rw [hdec])
      (by
        ext c i
        simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk]
        fin_cases i <;>
          (dsimp [v]; simp only [inner_add_right, real_inner_smul_right, h00, h11, h22, h01, h02, h12,
            h10, h20, h21, mul_one, mul_zero, add_zero, zero_add]))
  let b : Module.Basis (Fin 3) ℝ (Euc 3) := (Pi.basisFun ℝ (Fin 3)).map e
  rw [← LinearMap.det_toMatrix b]
  have hb_apply : ∀ j : Fin 3, b j = v j := fun j => by
    fin_cases j <;> simp [b, e, v, Pi.basisFun_apply]
  have hbrepr : ∀ (y : Euc 3) (i : Fin 3), b.repr y i = inner ℝ (v i) y := fun y i => by
    simp [b, e]
  have hM : LinearMap.toMatrix b b (rotAxisEquiv w w₁ w₂ hw hw₁ hw₂ h01 h02 h12 θ).toLinearMap =
      !![1, 0, 0; 0, Real.cos θ, -Real.sin θ; 0, Real.sin θ, Real.cos θ] := by
    ext i j
    rw [LinearMap.toMatrix_apply, hbrepr, hb_apply]
    change inner ℝ (v i) (rotAxisEquiv w w₁ w₂ hw hw₁ hw₂ h01 h02 h12 θ (v j)) = _
    rw [rotAxisEquiv_apply]
    fin_cases i <;> fin_cases j <;>
      (dsimp [v, rotAxisLM]; simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Matrix.empty_val', Matrix.cons_val_fin_one, inner_add_right, real_inner_smul_right,
        h00, h11, h22, h01, h02, h12, h10, h20, h21]; ring)
  rw [hM]
  simp [Matrix.det_fin_three]
  nlinarith [Real.cos_sq_add_sin_sq θ]

/-- Any rotation `U₀` can be perturbed within `δ > 0` to a rotation `U` such that `A.image U`
is disjoint from a finite set `B` of unit vectors (assuming `A` consists of unit vectors). -/
private lemma exists_rot_avoid_finite (U₀ : Euc 3 ≃ₗᵢ[ℝ] Euc 3) (hU₀ : IsRotation3 U₀)
    {δ : ℝ} (hδ : 0 < δ) (A B : Finset (Euc 3)) (hA : ∀ a ∈ A, ‖a‖ = 1) :
    ∃ U : Euc 3 ≃ₗᵢ[ℝ] Euc 3, IsRotation3 U ∧
      ‖U.toContinuousLinearMap - U₀.toContinuousLinearMap‖ < δ ∧
      Disjoint (A.image U) B := by
  let A' : Finset (Euc 3) := A.image U₀
  have hA' : ∀ v ∈ A', ‖v‖ = 1 := by
    intro v hv; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    rw [U₀.norm_map]; exact hA a ha
  -- Pick `t ∈ ℝ` such that `w0(t) = ![1, t, t^2]` is not collinear with any `v ∈ A'`.
  let badT : Set ℝ := ⋃ v ∈ (A' : Set (Euc 3)), {t : ℝ | ∃ c : ℝ, WithLp.toLp 2 ![1, t, t ^ 2] = c • v}
  have hbadT_fin : badT.Finite := by
    apply Set.Finite.biUnion A'.finite_toSet
    intro v _
    have hsub : {t : ℝ | ∃ c : ℝ, WithLp.toLp 2 ![1, t, t ^ 2] = c • v} ⊆ {v 1 / v 0} := by
      intro t ⟨c, hcv⟩
      have h0 : (1 : ℝ) = c * v 0 := congrArg (fun x : Euc 3 => x 0) hcv
      have h1 : t = c * v 1 := congrArg (fun x : Euc 3 => x 1) hcv
      have hv0 : v 0 ≠ 0 := fun hz => by rw [hz, mul_zero] at h0; norm_num at h0
      simp only [Set.mem_singleton_iff]
      have hc : c = 1 / v 0 := by field_simp [hv0]; linarith
      rw [hc] at h1; field_simp [hv0] at h1 ⊢; linarith
    exact (Set.finite_singleton _).subset hsub
  obtain ⟨t₀, ht₀⟩ := (Set.infinite_univ.diff hbadT_fin).nonempty
  let w0 : Euc 3 := WithLp.toLp 2 ![1, t₀, t₀ ^ 2]
  have hw0_ne : ‖w0‖ ≠ 0 := by
    intro h0
    have := norm_eq_zero.mp h0
    have h := congrArg (fun x : Euc 3 => x 0) this
    simp [w0] at h
  let w : Euc 3 := (‖w0‖)⁻¹ • w0
  have hw : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (lt_of_le_of_ne (norm_nonneg _) hw0_ne.symm)),
      inv_mul_cancel₀ hw0_ne]
  have hw_not_col : ∀ v ∈ A', |inner ℝ w v| < 1 := by
    intro v hv
    have hv1 := hA' v hv
    have hle : |inner ℝ w v| ≤ 1 := by
      have := abs_real_inner_le_norm w v; rwa [hw, hv1, mul_one] at this
    apply lt_of_le_of_ne hle
    intro heq
    have hsq : ‖w - (inner ℝ w v) • v‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hw, norm_smul, Real.norm_eq_abs, hv1, mul_one, inner_smul_right]
      have : (inner ℝ w v) ^ 2 = 1 := by rw [← sq_abs, heq]; norm_num
      nlinarith
    have hsub0 : w - (inner ℝ w v) • v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hweq : w = (inner ℝ w v) • v := sub_eq_zero.mp hsub0
    apply ht₀.2
    refine Set.mem_biUnion hv ⟨‖w0‖ * inner ℝ w v, ?_⟩
    change w0 = (‖w0‖ * inner ℝ w v) • v
    calc w0 = ‖w0‖ • ((‖w0‖)⁻¹ • w0) := by rw [smul_smul, mul_inv_cancel₀ hw0_ne, one_smul]
      _ = ‖w0‖ • ((inner ℝ w v) • v) := by exact congrArg (‖w0‖ • ·) hweq
      _ = (‖w0‖ * inner ℝ w v) • v := by rw [smul_smul]
  -- Pick `w₁ ⟂ w` unit and `w₂ = cross3 w w₁`.
  let ref : Euc 3 := if w 0 = 0 ∧ w 1 = 0 then WithLp.toLp 2 ![1, 0, 0] else WithLp.toLp 2 ![0, 0, 1]
  have hcross_ne : cross3 w ref ≠ 0 := by
    intro h0
    have hc0 : w 1 * ref 2 - w 2 * ref 1 = 0 := congrArg (fun x : Euc 3 => x 0) h0
    have hc1 : w 2 * ref 0 - w 0 * ref 2 = 0 := congrArg (fun x : Euc 3 => x 1) h0
    have hc2 : w 0 * ref 1 - w 1 * ref 0 = 0 := congrArg (fun x : Euc 3 => x 2) h0
    dsimp [ref] at hc0 hc1 hc2
    split_ifs at hc0 hc1 hc2 with h
    · have hwsq := norm_sq_3 w
      rw [hw, one_pow, h.1, h.2] at hwsq
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, mul_zero, mul_one, sub_zero, zero_sub, neg_eq_zero] at hc1
      nlinarith
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, mul_zero, mul_one, sub_zero, zero_sub, neg_eq_zero] at hc0 hc1
      exact h ⟨hc1, hc0⟩
  set w₁ : Euc 3 := (‖cross3 w ref‖)⁻¹ • cross3 w ref with hw₁_def
  have hw₁ : ‖w₁‖ = 1 := by
    have hne : ‖cross3 w ref‖ ≠ 0 := norm_ne_zero_iff.mpr hcross_ne
    rw [hw₁_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (lt_of_le_of_ne (norm_nonneg _) hne.symm)),
      inv_mul_cancel₀ hne]
  have h01 : inner ℝ w w₁ = 0 := by
    rw [hw₁_def, inner_smul_right, cross3_inner_left, mul_zero]
  set w₂ : Euc 3 := cross3 w w₁ with hw₂_def
  have hw₂ : ‖w₂‖ = 1 := by
    have hsq := cross3_norm_sq w w₁
    rw [hw, hw₁, h01] at hsq
    rw [hw₂_def]
    nlinarith [norm_nonneg (cross3 w w₁)]
  have h02 : inner ℝ w w₂ = 0 := cross3_inner_left w w₁
  have h12 : inner ℝ w₁ w₂ = 0 := cross3_inner_right w w₁
  let R : ℝ → (Euc 3 ≃ₗᵢ[ℝ] Euc 3) := rotAxisEquiv w w₁ w₂ hw hw₁ hw₂ h01 h02 h12
  -- Show `‖(U₀.trans (R θ)) - U₀‖ ≤ 2 * (|cos θ - 1| + |sin θ|)` (so small `θ` gives `< δ`)!
  have hnorm_diff : ∀ θ : ℝ, ‖(U₀.trans (R θ)).toContinuousLinearMap - U₀.toContinuousLinearMap‖ ≤
      2 * (|Real.cos θ - 1| + |Real.sin θ|) := by
    intro θ
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    have hy : ‖U₀ x‖ = ‖x‖ := U₀.norm_map x
    set y : Euc 3 := U₀ x
    have hsub : ((U₀.trans (R θ)).toContinuousLinearMap - U₀.toContinuousLinearMap) x =
        ((Real.cos θ - 1) * inner ℝ w₁ y - Real.sin θ * inner ℝ w₂ y) • w₁ +
        (Real.sin θ * inner ℝ w₁ y + (Real.cos θ - 1) * inner ℝ w₂ y) • w₂ := by
      have h1 : ((U₀.trans (R θ)).toContinuousLinearMap - U₀.toContinuousLinearMap) x =
          R θ y - y := rfl
      rw [h1]
      dsimp only [R]
      rw [rotAxisEquiv_apply]
      conv_lhs => rhs; rw [ortho3_decomp w w₁ w₂ hw hw₁ hw₂ h01 h02 h12 y]
      dsimp [rotAxisLM]; module
    rw [hsub, ← hy]
    have h1 : |inner ℝ w₁ y| ≤ ‖y‖ := by have := abs_real_inner_le_norm w₁ y; rwa [hw₁, one_mul] at this
    have h2 : |inner ℝ w₂ y| ≤ ‖y‖ := by have := abs_real_inner_le_norm w₂ y; rwa [hw₂, one_mul] at this
    have hn1 : ‖((Real.cos θ - 1) * inner ℝ w₁ y - Real.sin θ * inner ℝ w₂ y) • w₁‖ =
        |(Real.cos θ - 1) * inner ℝ w₁ y - Real.sin θ * inner ℝ w₂ y| := by
      rw [norm_smul ((Real.cos θ - 1) * inner ℝ w₁ y - Real.sin θ * inner ℝ w₂ y) w₁,
        hw₁, mul_one, Real.norm_eq_abs]
    have hn2 : ‖(Real.sin θ * inner ℝ w₁ y + (Real.cos θ - 1) * inner ℝ w₂ y) • w₂‖ =
        |Real.sin θ * inner ℝ w₁ y + (Real.cos θ - 1) * inner ℝ w₂ y| := by
      rw [norm_smul (Real.sin θ * inner ℝ w₁ y + (Real.cos θ - 1) * inner ℝ w₂ y) w₂,
        hw₂, mul_one, Real.norm_eq_abs]
    calc ‖((Real.cos θ - 1) * inner ℝ w₁ y - Real.sin θ * inner ℝ w₂ y) • w₁ +
          (Real.sin θ * inner ℝ w₁ y + (Real.cos θ - 1) * inner ℝ w₂ y) • w₂‖
        ≤ ‖((Real.cos θ - 1) * inner ℝ w₁ y - Real.sin θ * inner ℝ w₂ y) • w₁‖ +
          ‖(Real.sin θ * inner ℝ w₁ y + (Real.cos θ - 1) * inner ℝ w₂ y) • w₂‖ := norm_add_le _ _
      _ = |(Real.cos θ - 1) * inner ℝ w₁ y - Real.sin θ * inner ℝ w₂ y| +
          |Real.sin θ * inner ℝ w₁ y + (Real.cos θ - 1) * inner ℝ w₂ y| := by rw [hn1, hn2]
      _ ≤ (|Real.cos θ - 1| * |inner ℝ w₁ y| + |Real.sin θ| * |inner ℝ w₂ y|) +
          (|Real.sin θ| * |inner ℝ w₁ y| + |Real.cos θ - 1| * |inner ℝ w₂ y|) := by
            gcongr
            · exact (abs_sub _ _).trans (by rw [abs_mul, abs_mul])
            · exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ (|Real.cos θ - 1| * ‖y‖ + |Real.sin θ| * ‖y‖) +
          (|Real.sin θ| * ‖y‖ + |Real.cos θ - 1| * ‖y‖) := by gcongr
      _ = 2 * (|Real.cos θ - 1| + |Real.sin θ|) * ‖y‖ := by ring
  -- Continuity at `θ = 0` gives `θ₀ ∈ (0, 1]` such that `∀ θ ∈ (0, θ₀), ‖U(θ) - U₀‖ < δ`.
  have hcont : Continuous (fun θ : ℝ => 2 * (|Real.cos θ - 1| + |Real.sin θ|)) := by fun_prop
  have h0 : 2 * (|Real.cos 0 - 1| + |Real.sin 0|) < δ := by simpa using hδ
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.isOpen_iff.mp (isOpen_lt hcont continuous_const) 0 h0
  let θ₀ : ℝ := min r₀ (Real.pi / 2)
  have hθ₀_pos : 0 < θ₀ := lt_min hr₀_pos (half_pos Real.pi_pos)
  -- For each `(v, b) ∈ A' × B`, `{θ ∈ (0, θ₀) | R θ v = b}` has at most 1 element!
  let badθ : Set ℝ := ⋃ v ∈ (A' : Set (Euc 3)), ⋃ b ∈ (B : Set (Euc 3)),
    {θ ∈ Set.Ioo (0 : ℝ) θ₀ | R θ v = b}
  have hbadθ_fin : badθ.Finite := by
    apply Set.Finite.biUnion A'.finite_toSet; intro v hv
    apply Set.Finite.biUnion B.finite_toSet; intro b _
    -- Show `{θ ∈ Ioo 0 θ₀ | R θ v = b}` is a subsingleton!
    apply Set.Subsingleton.finite
    intro θ₁ h₁ θ₂ h₂
    have h10 : inner ℝ w₁ w = 0 := by rw [real_inner_comm]; exact h01
    have h20 : inner ℝ w₂ w = 0 := by rw [real_inner_comm]; exact h02
    have h21 : inner ℝ w₂ w₁ = 0 := by rw [real_inner_comm]; exact h12
    have h00 : inner ℝ w w = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
    have h11 : inner ℝ w₁ w₁ = 1 := by rw [real_inner_self_eq_norm_sq, hw₁, one_pow]
    have h22 : inner ℝ w₂ w₂ = 1 := by rw [real_inner_self_eq_norm_sq, hw₂, one_pow]
    have heq : R θ₁ v = R θ₂ v := h₁.2.trans h₂.2.symm
    have he1 : inner ℝ w₁ (R θ₁ v) = inner ℝ w₁ (R θ₂ v) := congrArg (inner ℝ w₁) heq
    have he2 : inner ℝ w₂ (R θ₁ v) = inner ℝ w₂ (R θ₂ v) := congrArg (inner ℝ w₂) heq
    dsimp only [R] at he1 he2
    rw [rotAxisEquiv_apply, rotAxisEquiv_apply] at he1 he2
    simp only [rotAxisLM, LinearMap.coe_mk, AddHom.coe_mk, inner_add_right, inner_smul_right,
      h00, h11, h22, h01, h02, h12, h10, h20, h21, mul_one, mul_zero, add_zero, zero_add] at he1 he2
    set p := inner ℝ w₁ v
    set q := inner ℝ w₂ v
    have hpq_pos : 0 < p ^ 2 + q ^ 2 := by
      have hv_dec := ortho3_decomp w w₁ w₂ hw hw₁ hw₂ h01 h02 h12 v
      have hnsq : 1 = (inner ℝ w v) ^ 2 + p ^ 2 + q ^ 2 := by
        have h1 : ‖v‖ ^ 2 = 1 := by rw [hA' v hv, one_pow]
        rw [← real_inner_self_eq_norm_sq] at h1
        conv_lhs at h1 => rw [hv_dec]
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, h00, h11, h22, h01, h02, h12, h10, h20, h21, mul_one, mul_zero,
          add_zero, zero_add] at h1
        linarith
      have hlt := hw_not_col v hv
      have hsq_lt : (inner ℝ w v) ^ 2 < 1 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (inner ℝ w v)]
      linarith
    have hcos_eq : Real.cos θ₁ = Real.cos θ₂ := by
      have hcomb : (p ^ 2 + q ^ 2) * (Real.cos θ₁ - Real.cos θ₂) = 0 := by
        linear_combination p * he1 + q * he2
      rcases mul_eq_zero.mp hcomb with h0 | h0
      · linarith
      · linarith
    have hθ₁_mem : θ₁ ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨h₁.1.1.le, (h₁.1.2.trans_le (min_le_right _ _)).le.trans (by linarith [Real.pi_pos])⟩
    have hθ₂_mem : θ₂ ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨h₂.1.1.le, (h₂.1.2.trans_le (min_le_right _ _)).le.trans (by linarith [Real.pi_pos])⟩
    exact Real.injOn_cos hθ₁_mem hθ₂_mem hcos_eq
  obtain ⟨θ, hθ_Ioo, hθ_good⟩ := ((Set.Ioo_infinite hθ₀_pos).diff hbadθ_fin).nonempty
  refine ⟨U₀.trans (R θ), ?_, ?_, ?_⟩
  · unfold IsRotation3
    have hcomp : (U₀.trans (R θ)).toLinearMap = (R θ).toLinearMap.comp U₀.toLinearMap := rfl
    rw [hcomp, LinearMap.det_comp, rotAxisEquiv_isRotation3, hU₀, mul_one]
  · refine (hnorm_diff θ).trans_lt ?_
    apply hr₀
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hθ_Ioo.1]
    exact hθ_Ioo.2.trans_le (min_le_left _ _)
  · rw [Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxA
    apply hθ_good
    exact Set.mem_biUnion (Finset.mem_image_of_mem U₀ ha)
      (Set.mem_biUnion hxB ⟨hθ_Ioo, rfl⟩)

/-! ### Section 2: Disjoint minimizing normals implies `R_const < centeredInradius (A ∪ B)` + perturbation stability -/

private lemma inradius_union_gt_of_disjoint_normals (U₁ U₂ : Euc 3 ≃ₗᵢ[ℝ] Euc 3)
    (hdisj : Disjoint (regHexBipyramidNormals.image U₁) (regHexBipyramidNormals.image U₂)) :
    R_const < centeredInradius (regHexBipyramid.image U₁ ∪ regHexBipyramid.image U₂) := by
  let S : Finset (Euc 3) := regHexBipyramid.image U₁ ∪ regHexBipyramid.image U₂
  have hhex_ne : regHexBipyramid.Nonempty := ⟨WithLp.toLp 2 ![0, 0, 1], by simp [regHexBipyramid]⟩
  have hSne : S.Nonempty := hhex_ne.image U₁ |>.mono Finset.subset_union_left
  have hcomp : IsCompact (Metric.sphere (0 : Euc 3) 1) := isCompact_sphere _ _
  have hsph_ne : (Metric.sphere (0 : Euc 3) 1).Nonempty := by
    refine ⟨WithLp.toLp 2 ![0, 0, 1], ?_⟩
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq := norm_sq_3 (WithLp.toLp 2 ![0, 0, (1 : ℝ)])
    dsimp at hsq
    nlinarith [norm_nonneg (WithLp.toLp 2 ![0, 0, (1 : ℝ)])]
  obtain ⟨y, hy_sph, hy_min⟩ := hcomp.exists_isMinOn hsph_ne (continuous_supportFunc S).continuousOn
  have hy_norm : ‖y‖ = 1 := by simpa [Metric.mem_sphere] using hy_sph
  have hrad_eq : centeredInradius S = supportFunc S y := by
    apply le_antisymm (centeredInradius_le_supportFunc hy_norm)
    apply le_centeredInradius_of_forall (by decide) hSne
    intro w hw
    have hle : supportFunc S y ≤ supportFunc S w := hy_min (by simpa [Metric.mem_sphere] using hw)
    have hne : S.Nonempty := hSne
    obtain ⟨u, huS, hu_eq⟩ := Finset.exists_mem_eq_sup' hne (fun v => inner ℝ w v)
    refine ⟨u, huS, ?_⟩
    have hsup : supportFunc S w = inner ℝ w u := by unfold supportFunc; rw [dif_pos hne, hu_eq]
    linarith
  rw [hrad_eq]
  have hge1 : supportFunc regHexBipyramid (U₁.symm y) ≤ supportFunc S y := by
    unfold supportFunc; rw [dif_pos hhex_ne, dif_pos hSne, Finset.sup'_le_iff]
    intro u hu
    have hmem : U₁ u ∈ S := Finset.mem_union_left _ (Finset.mem_image_of_mem U₁ hu)
    have heq : inner ℝ (U₁.symm y) u = inner ℝ y (U₁ u) := by
      have := U₁.symm.inner_map_map y (U₁ u); simpa using this
    rw [heq]; exact Finset.le_sup' (f := fun v => inner ℝ y v) hmem
  have hge2 : supportFunc regHexBipyramid (U₂.symm y) ≤ supportFunc S y := by
    unfold supportFunc; rw [dif_pos hhex_ne, dif_pos hSne, Finset.sup'_le_iff]
    intro u hu
    have hmem : U₂ u ∈ S := Finset.mem_union_right _ (Finset.mem_image_of_mem U₂ hu)
    have heq : inner ℝ (U₂.symm y) u = inner ℝ y (U₂ u) := by
      have := U₂.symm.inner_map_map y (U₂ u); simpa using this
    rw [heq]; exact Finset.le_sup' (f := fun v => inner ℝ y v) hmem
  have h1_ge : R_const ≤ supportFunc regHexBipyramid (U₁.symm y) :=
    supportFunc_regHexBipyramid_ge_and_eq.1 _ (by rw [U₁.symm.norm_map, hy_norm])
  have h2_ge : R_const ≤ supportFunc regHexBipyramid (U₂.symm y) :=
    supportFunc_regHexBipyramid_ge_and_eq.1 _ (by rw [U₂.symm.norm_map, hy_norm])
  by_contra hle
  push Not at hle
  have heq1 : supportFunc regHexBipyramid (U₁.symm y) = R_const := le_antisymm (hge1.trans hle) h1_ge
  have heq2 : supportFunc regHexBipyramid (U₂.symm y) = R_const := le_antisymm (hge2.trans hle) h2_ge
  have hm1 : U₁.symm y ∈ regHexBipyramidNormals := by
    have : U₁.symm y ∈ (regHexBipyramidNormals : Set (Euc 3)) := by
      rw [← supportFunc_regHexBipyramid_ge_and_eq.2]
      exact ⟨by rw [U₁.symm.norm_map, hy_norm], heq1⟩
    exact this
  have hm2 : U₂.symm y ∈ regHexBipyramidNormals := by
    have : U₂.symm y ∈ (regHexBipyramidNormals : Set (Euc 3)) := by
      rw [← supportFunc_regHexBipyramid_ge_and_eq.2]
      exact ⟨by rw [U₂.symm.norm_map, hy_norm], heq2⟩
    exact this
  have hy1 : y ∈ regHexBipyramidNormals.image U₁ :=
    Finset.mem_image.mpr ⟨U₁.symm y, hm1, U₁.apply_symm_apply y⟩
  have hy2 : y ∈ regHexBipyramidNormals.image U₂ :=
    Finset.mem_image.mpr ⟨U₂.symm y, hm2, U₂.apply_symm_apply y⟩
  exact Finset.disjoint_left.mp hdisj hy1 hy2

private lemma centeredInradius_perturb {A : Finset (Euc 3)} (hAne : A.Nonempty)
    (P₁ P₂ : Euc 3 → Euc 3) {ε : ℝ} (hε : ∀ u ∈ A, ‖P₂ u - P₁ u‖ ≤ ε) :
    centeredInradius (A.image P₁) - ε ≤ centeredInradius (A.image P₂) := by
  apply le_centeredInradius_of_forall (by decide) (hAne.image P₂)
  intro y hy
  obtain ⟨v, hv, hge⟩ := exists_mem_ge_centeredInradius (hAne.image P₁) hy
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
  refine ⟨P₂ u, Finset.mem_image_of_mem P₂ hu, ?_⟩
  have hcs : |inner ℝ y (P₁ u - P₂ u)| ≤ ε := by
    calc |inner ℝ y (P₁ u - P₂ u)| ≤ ‖y‖ * ‖P₁ u - P₂ u‖ := abs_real_inner_le_norm _ _
      _ = ‖P₂ u - P₁ u‖ := by rw [hy, one_mul, norm_sub_rev]
      _ ≤ ε := hε u hu
  have hsub : inner ℝ y (P₁ u) - inner ℝ y (P₂ u) ≤ ε := by
    rw [← inner_sub_right]; exact (le_abs_self _).trans hcs
  linarith

/-! ### Section 3: Polar-covering triple in free open orthants (`exists_polar_triple_in_free_orthants`) -/

private lemma exists_dual_gram_schmidt
    (f : Fin 3 → (Euc 3 →ₗ[ℝ] ℝ)) (hf : LinearIndependent ℝ f) :
    ∃ (a : Fin 3 → Euc 3) (e0 e1 e2 : Euc 3),
      (∀ i j : Fin 3, f i (a j) = if i = j then 1 else 0) ∧
      ‖e0‖ = 1 ∧ ‖e1‖ = 1 ∧ ‖e2‖ = 1 ∧
      inner ℝ e0 e1 = 0 ∧ inner ℝ e0 e2 = 0 ∧ inner ℝ e1 e2 = 0 ∧
      f 0 e0 ≠ 0 ∧ f 1 e0 = 0 ∧ f 2 e0 = 0 ∧
      f 1 e1 ≠ 0 ∧ f 2 e1 = 0 ∧ f 2 e2 ≠ 0 := by
  have hcard : Module.finrank ℝ (Module.Dual ℝ (Euc 3)) = Fintype.card (Fin 3) := by
    simp [Subspace.dual_finrank_eq]
  let fb : Module.Basis (Fin 3) ℝ (Module.Dual ℝ (Euc 3)) :=
    basisOfLinearIndependentOfCardEqFinrank hf hcard.symm
  let Φlm : Euc 3 →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun x i => f i x
      map_add' := fun x y => by ext i; exact map_add (f i) x y
      map_smul' := fun c x => by ext i; exact map_smul (f i) c x }
  have hΦ_inj : Function.Injective Φlm := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    by_contra hne
    obtain ⟨g, hgx⟩ : ∃ g : Module.Dual ℝ (Euc 3), g x ≠ 0 := by
      refine ⟨(innerSL ℝ x).toLinearMap, ?_⟩
      simp [real_inner_self_eq_norm_sq, hne]
    have hspan : g ∈ Submodule.span ℝ (Set.range f) := by
      have := fb.mem_span g
      rwa [show Set.range fb = Set.range f by ext; simp [fb]] at this
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hspan
    obtain ⟨c, hc⟩ := hspan
    apply hgx
    rw [← hc, Finsupp.sum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i _ => by
      simp only [LinearMap.smul_apply, smul_eq_mul]
      have hfi : f i x = 0 := congrFun hx i
      rw [hfi, mul_zero]
  let Φ : Euc 3 ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    LinearEquiv.ofBijective Φlm
      ⟨hΦ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp hΦ_inj⟩
  let a : Fin 3 → Euc 3 := fun j => Φ.symm (Pi.single j (1 : ℝ))
  have hfa : ∀ i j : Fin 3, f i (a j) = if i = j then 1 else 0 := fun i j => by
    change Φ (a j) i = if i = j then 1 else 0
    dsimp only [a]
    rw [Φ.apply_symm_apply, Pi.single_apply]
  have ha_ne : ∀ j : Fin 3, a j ≠ 0 := fun j h0 => by
    have := hfa j j; rw [h0, map_zero] at this; simp at this
  set e0 : Euc 3 := (‖a 0‖)⁻¹ • a 0 with he0_def
  have he0_norm : ‖e0‖ = 1 := by
    have hne : ‖a 0‖ ≠ 0 := norm_ne_zero_iff.mpr (ha_ne 0)
    rw [he0_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (lt_of_le_of_ne (norm_nonneg _) hne.symm)),
      inv_mul_cancel₀ hne]
  have hf_e0 : f 0 e0 ≠ 0 ∧ f 1 e0 = 0 ∧ f 2 e0 = 0 := by
    refine ⟨?_, by simp [he0_def, hfa], by simp [he0_def, hfa]⟩
    simp only [he0_def, map_smul, hfa, ↓reduceIte, smul_eq_mul, mul_one]
    exact inv_ne_zero (norm_ne_zero_iff.mpr (ha_ne 0))
  set u1 : Euc 3 := a 1 - (inner ℝ e0 (a 1)) • e0 with hu1_def
  have hu1_ne : u1 ≠ 0 := by
    intro h0
    have h := congrArg (f 1) h0
    simp only [hu1_def, map_sub, map_smul, hfa, ↓reduceIte, hf_e0.2.1, smul_eq_mul,
      mul_zero, sub_zero, map_zero] at h
    norm_num at h
  set e1 : Euc 3 := (‖u1‖)⁻¹ • u1 with he1_def
  have he1_norm : ‖e1‖ = 1 := by
    have hne : ‖u1‖ ≠ 0 := norm_ne_zero_iff.mpr hu1_ne
    rw [he1_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (lt_of_le_of_ne (norm_nonneg _) hne.symm)),
      inv_mul_cancel₀ hne]
  have h01 : inner ℝ e0 e1 = 0 := by
    rw [he1_def, hu1_def, inner_smul_right, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, he0_norm, one_pow, mul_one, sub_self, mul_zero]
  have hf_e1 : f 1 e1 ≠ 0 ∧ f 2 e1 = 0 := by
    refine ⟨?_, by simp [he1_def, hu1_def, hfa, hf_e0.2.2]⟩
    simp only [he1_def, hu1_def, map_smul, map_sub, hfa, ↓reduceIte, hf_e0.2.1, smul_eq_mul,
      mul_zero, sub_zero, mul_one]
    exact inv_ne_zero (norm_ne_zero_iff.mpr hu1_ne)
  set u2 : Euc 3 := a 2 - (inner ℝ e0 (a 2)) • e0 - (inner ℝ e1 (a 2)) • e1 with hu2_def
  have hu2_ne : u2 ≠ 0 := by
    intro h0
    have h := congrArg (f 2) h0
    simp only [hu2_def, map_sub, map_smul, hfa, ↓reduceIte, hf_e0.2.2, hf_e1.2, smul_eq_mul,
      mul_zero, sub_zero, map_zero] at h
    norm_num at h
  set e2 : Euc 3 := (‖u2‖)⁻¹ • u2 with he2_def
  have he2_norm : ‖e2‖ = 1 := by
    have hne : ‖u2‖ ≠ 0 := norm_ne_zero_iff.mpr hu2_ne
    rw [he2_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (lt_of_le_of_ne (norm_nonneg _) hne.symm)),
      inv_mul_cancel₀ hne]
  have h02 : inner ℝ e0 e2 = 0 := by
    have h00 : inner ℝ e0 e0 = 1 := by rw [real_inner_self_eq_norm_sq, he0_norm, one_pow]
    have hu : inner ℝ e0 u2 = 0 := by
      rw [hu2_def, inner_sub_right, inner_sub_right,
        real_inner_smul_right (x := e0) (r := inner ℝ e0 (a 2)),
        real_inner_smul_right (x := e0) (r := inner ℝ e1 (a 2)), h00, h01]
      ring
    rw [he2_def, real_inner_smul_right (x := e0) (r := (‖u2‖)⁻¹), hu, mul_zero]
  have h12 : inner ℝ e1 e2 = 0 := by
    have h11 : inner ℝ e1 e1 = 1 := by rw [real_inner_self_eq_norm_sq, he1_norm, one_pow]
    have h10 : inner ℝ e1 e0 = 0 := by rw [real_inner_comm]; exact h01
    have hu : inner ℝ e1 u2 = 0 := by
      rw [hu2_def, inner_sub_right, inner_sub_right,
        real_inner_smul_right (x := e1) (r := inner ℝ e0 (a 2)),
        real_inner_smul_right (x := e1) (r := inner ℝ e1 (a 2)), h10, h11]
      ring
    rw [he2_def, real_inner_smul_right (x := e1) (r := (‖u2‖)⁻¹), hu, mul_zero]
  have hf_e2 : f 2 e2 ≠ 0 := by
    simp only [he2_def, hu2_def, map_smul, map_sub, hfa, ↓reduceIte, hf_e0.2.2, hf_e1.2,
      smul_eq_mul, mul_zero, sub_zero, mul_one]
    exact inv_ne_zero (norm_ne_zero_iff.mpr hu2_ne)
  exact ⟨a, e0, e1, e2, hfa, he0_norm, he1_norm, he2_norm, h01, h02, h12,
    hf_e0.1, hf_e0.2.1, hf_e0.2.2, hf_e1.1, hf_e1.2, hf_e2⟩

private lemma polar_covering_of_close_ortho
    (e0 e1 e2 : Euc 3) (he0_norm : ‖e0‖ = 1) (he1_norm : ‖e1‖ = 1) (he2_norm : ‖e2‖ = 1)
    (h01 : inner ℝ e0 e1 = 0) (h02 : inner ℝ e0 e2 = 0) (h12 : inner ℝ e1 e2 = 0)
    (s0 s1 s2 : Bool) (d0 d1 d2 : Euc 3)
    (hd0 : ‖d0 - signVal s0 • e0‖ < (1 / Real.sqrt 3 - 1 / 2) / 2)
    (hd1 : ‖d1 - signVal s1 • e1‖ < (1 / Real.sqrt 3 - 1 / 2) / 2)
    (hd2 : ‖d2 - signVal s2 • e2‖ < (1 / Real.sqrt 3 - 1 / 2) / 2) :
    IsPolarCovering {d0, d1, d2} := by
  let η : ℝ := (1 / Real.sqrt 3 - 1 / 2) / 2
  intro n hn
  have hdec := ortho3_decomp e0 e1 e2 he0_norm he1_norm he2_norm h01 h02 h12 n
  have hnsq : (inner ℝ e0 n) ^ 2 + (inner ℝ e1 n) ^ 2 + (inner ℝ e2 n) ^ 2 = 1 := by
    have h1 : ‖n‖ ^ 2 = 1 := by rw [hn, one_pow]
    rw [← real_inner_self_eq_norm_sq] at h1
    conv_lhs at h1 => rw [hdec]
    have h10 : inner ℝ e1 e0 = 0 := by rw [real_inner_comm]; exact h01
    have h20 : inner ℝ e2 e0 = 0 := by rw [real_inner_comm]; exact h02
    have h21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm]; exact h12
    have h00 : inner ℝ e0 e0 = 1 := by rw [real_inner_self_eq_norm_sq, he0_norm, one_pow]
    have h11 : inner ℝ e1 e1 = 1 := by rw [real_inner_self_eq_norm_sq, he1_norm, one_pow]
    have h22 : inner ℝ e2 e2 = 1 := by rw [real_inner_self_eq_norm_sq, he2_norm, one_pow]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, h00, h11, h22, h01, h02, h12, h10, h20, h21, mul_one, mul_zero,
      add_zero, zero_add] at h1
    linarith
  have hmax : (1 / Real.sqrt 3 : ℝ) ≤ |inner ℝ e0 n| ∨
      (1 / Real.sqrt 3 : ℝ) ≤ |inner ℝ e1 n| ∨ (1 / Real.sqrt 3 : ℝ) ≤ |inner ℝ e2 n| := by
    by_contra hall; push Not at hall
    have hsq : (1 / Real.sqrt 3 : ℝ) ^ 2 = 1 / 3 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have h0 : (inner ℝ e0 n) ^ 2 < 1 / 3 := by
      rw [← sq_abs]; nlinarith [hall.1, abs_nonneg (inner ℝ e0 n)]
    have h1 : (inner ℝ e1 n) ^ 2 < 1 / 3 := by
      rw [← sq_abs]; nlinarith [hall.2.1, abs_nonneg (inner ℝ e1 n)]
    have h2 : (inner ℝ e2 n) ^ 2 < 1 / 3 := by
      rw [← sq_abs]; nlinarith [hall.2.2, abs_nonneg (inner ℝ e2 n)]
    linarith
  have hstep : ∀ (s : Bool) (e d : Euc 3), ‖d - signVal s • e‖ < η →
      1 / Real.sqrt 3 ≤ |inner ℝ e n| → 1 / 2 < |inner ℝ d n| := by
    intro s e d hlt hge
    have hdiff : |inner ℝ d n - signVal s * inner ℝ e n| < η := by
      rw [show inner ℝ d n - signVal s * inner ℝ e n = inner ℝ (d - signVal s • e) n by
        rw [inner_sub_left, real_inner_smul_left]]
      calc |inner ℝ (d - signVal s • e) n| ≤ ‖d - signVal s • e‖ * ‖n‖ := abs_real_inner_le_norm _ _
        _ = ‖d - signVal s • e‖ := by rw [hn, mul_one]
        _ < η := hlt
    have hsabs : |signVal s * inner ℝ e n| = |inner ℝ e n| := by
      rw [abs_mul]; cases s <;> simp [signVal]
    have htri : |inner ℝ e n| - |inner ℝ d n| ≤ |inner ℝ d n - signVal s * inner ℝ e n| := by
      rw [← hsabs, abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
    have h3 : Real.sqrt 3 < 2 := by
      have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num); nlinarith [Real.sqrt_nonneg 3]
    have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hlt3 : (1 / 2 : ℝ) < 1 / Real.sqrt 3 := by
      rw [one_div_lt_one_div (by norm_num) h3p]; exact h3
    dsimp [η] at hdiff; linarith
  rcases hmax with h | h | h
  · exact ⟨d0, by simp, hstep s0 e0 d0 hd0 h⟩
  · exact ⟨d1, by simp, hstep s1 e1 d1 hd1 h⟩
  · exact ⟨d2, by simp, hstep s2 e2 d2 hd2 h⟩

private lemma normalize_close_of_small {e v : Euc 3} {η : ℝ}
    (he : ‖e‖ = 1) (hη : 0 < η) (hv : ‖v‖ < min (1 / 2) (η / 5)) :
    e + v ≠ 0 ∧ ‖(‖e + v‖)⁻¹ • (e + v) - e‖ < η := by
  have hv1 : ‖v‖ < 1 / 2 := hv.trans_le (min_le_left _ _)
  have hv2 : ‖v‖ < η / 5 := hv.trans_le (min_le_right _ _)
  have hlow : 1 / 2 < ‖e + v‖ := by
    have h2 := norm_sub_norm_le e (e + v)
    rw [he, sub_add_cancel_left, norm_neg] at h2
    linarith
  have hne : e + v ≠ 0 := fun h0 => by rw [h0, norm_zero] at hlow; linarith
  refine ⟨hne, ?_⟩
  have hdiff : (‖e + v‖)⁻¹ • (e + v) - e = (‖e + v‖)⁻¹ • (v + (1 - ‖e + v‖) • e) := by
    rw [smul_add, smul_add, sub_smul, one_smul, smul_sub, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
    abel
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith))]
  have habs : |1 - ‖e + v‖| ≤ ‖v‖ := by
    rw [abs_le]
    have h1 : ‖e + v‖ ≤ 1 + ‖v‖ := (norm_add_le e v).trans (by rw [he])
    have h2 : 1 - ‖v‖ ≤ ‖e + v‖ := by
      have := norm_sub_norm_le e (e + v); rw [he, sub_add_cancel_left, norm_neg] at this; linarith
    exact ⟨by linarith, by linarith⟩
  have hnum : ‖v + (1 - ‖e + v‖) • e‖ ≤ 2 * ‖v‖ := by
    calc ‖v + (1 - ‖e + v‖) • e‖ ≤ ‖v‖ + ‖(1 - ‖e + v‖) • e‖ := norm_add_le _ _
      _ = ‖v‖ + |1 - ‖e + v‖| := by rw [norm_smul, Real.norm_eq_abs, he, mul_one]
      _ ≤ 2 * ‖v‖ := by linarith
  have hinv : (‖e + v‖)⁻¹ < 2 := by
    rw [inv_lt_comm₀ (by linarith) (by norm_num)]; linarith
  calc (‖e + v‖)⁻¹ * ‖v + (1 - ‖e + v‖) • e‖ ≤ (‖e + v‖)⁻¹ * (2 * ‖v‖) := by gcongr
    _ ≤ 2 * (2 * ‖v‖) := by nlinarith [norm_nonneg v]
    _ < η := by linarith

private lemma exists_polar_triple_in_free_orthants
    (f : Fin 3 → (Euc 3 →ₗ[ℝ] ℝ)) (hf : LinearIndependent ℝ f)
    (S : Finset (Fin 3 → Bool))
    (hS : ∀ σ : Fin 3 → Bool, σ ∈ S ∨ (fun i => !(σ i)) ∈ S) :
    ∃ (σ₀ σ₁ σ₂ : Fin 3 → Bool) (d₀ d₁ d₂ : Euc 3),
      σ₀ ∈ S ∧ σ₁ ∈ S ∧ σ₂ ∈ S ∧
      σ₀ ≠ σ₁ ∧ σ₀ ≠ σ₂ ∧ σ₁ ≠ σ₂ ∧
      ‖d₀‖ = 1 ∧ d₀ ∈ openOrthant f σ₀ ∧
      ‖d₁‖ = 1 ∧ d₁ ∈ openOrthant f σ₁ ∧
      ‖d₂‖ = 1 ∧ d₂ ∈ openOrthant f σ₂ ∧
      IsPolarCovering {d₀, d₁, d₂} := by
  obtain ⟨a, e0, e1, e2, hfa, he0_norm, he1_norm, he2_norm, h01, h02, h12,
    hfe0_0, hfe0_1, hfe0_2, hfe1_1, hfe1_2, hfe2_2⟩ := exists_dual_gram_schmidt f hf
  let η : ℝ := (1 / Real.sqrt 3 - 1 / 2) / 2
  have hη_pos : 0 < η := by
    dsimp [η]
    have h3 : Real.sqrt 3 < 2 := by
      have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num); nlinarith [Real.sqrt_nonneg 3]
    have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hlt : (1 / 2 : ℝ) < 1 / Real.sqrt 3 := by
      rw [one_div_lt_one_div (by norm_num) h3p]; exact h3
    linarith
  let M : ℝ := 1 + ‖a 0‖ + ‖a 1‖ + ‖a 2‖
  have hM_pos : 0 < M := by positivity
  let ε : ℝ := min (min (1 / 2) (η / 5) / (4 * M))
    (min (min |f 0 e0| |f 1 e1|) |f 2 e2| / 4)
  have hε_pos : 0 < ε := by
    dsimp [ε]
    have h0 : 0 < |f 0 e0| := abs_pos.mpr hfe0_0
    have h1 : 0 < |f 1 e1| := abs_pos.mpr hfe1_1
    have h2 : 0 < |f 2 e2| := abs_pos.mpr hfe2_2
    have hm : 0 < min (1 / 2) (η / 5) := lt_min (by norm_num) (by positivity)
    exact lt_min (div_pos hm (by positivity)) (div_pos (lt_min (lt_min h0 h1) h2) (by norm_num))
  have hchoose_sign : ∀ (τ : Fin 3 → Bool) (u : Euc 3), u ∈ openOrthant f τ →
      ∃ (sgn : Bool) (σ : Fin 3 → Bool), σ ∈ S ∧
        signVal sgn • u ∈ openOrthant f σ ∧ (σ = τ ∨ σ = fun i => !(τ i)) := by
    intro τ u hu
    rcases hS τ with h | h
    · exact ⟨true, τ, h, by simpa [signVal] using hu, Or.inl rfl⟩
    · refine ⟨false, fun i => !(τ i), h, ?_, Or.inr rfl⟩
      intro i; have hi := hu i
      simp only [signVal, Bool.false_eq_true, ↓reduceIte, map_smul, smul_eq_mul, neg_one_mul]
      by_cases hti : τ i = true
      · simp [hti, signVal] at hi ⊢; linarith
      · have hti' : τ i = false := Bool.eq_false_iff.mpr hti
        simp [hti', signVal] at hi ⊢; linarith
  -- Step k = 2:
  let s20 : ℝ := if 0 ≤ f 0 e2 then ε else -ε
  let s21 : ℝ := if 0 ≤ f 1 e2 then ε else -ε
  let v2_raw : Euc 3 := e2 + s20 • a 0 + s21 • a 1
  have hv2_small : ‖s20 • a 0 + s21 • a 1‖ < min (1 / 2) (η / 5) := by
    have hs20 : |s20| = ε := by dsimp [s20]; split_ifs <;> simp [abs_of_pos hε_pos]
    have hs21 : |s21| = ε := by dsimp [s21]; split_ifs <;> simp [abs_of_pos hε_pos]
    calc ‖s20 • a 0 + s21 • a 1‖ ≤ ‖s20 • a 0‖ + ‖s21 • a 1‖ := norm_add_le _ _
      _ = ε * ‖a 0‖ + ε * ‖a 1‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hs20, hs21]
      _ ≤ ε * M := by dsimp [M]; nlinarith [norm_nonneg (a 2)]
      _ ≤ (min (1 / 2) (η / 5) / (4 * M)) * M := by gcongr; exact min_le_left _ _
      _ = min (1 / 2) (η / 5) / 4 := by field_simp [hM_pos.ne']
      _ < min (1 / 2) (η / 5) := by
          have : 0 < min (1 / 2) (η / 5) := lt_min (by norm_num) (by positivity); linarith
  have hv2_cl := normalize_close_of_small he2_norm hη_pos hv2_small
  have hu2_eq : v2_raw = e2 + (s20 • a 0 + s21 • a 1) := by dsimp [v2_raw]; abel
  have hu2_ne' : ‖v2_raw‖ ≠ 0 := by rw [hu2_eq]; exact norm_ne_zero_iff.mpr hv2_cl.1
  have hu2_pos : 0 < ‖v2_raw‖ := lt_of_le_of_ne (norm_nonneg _) hu2_ne'.symm
  let u2_unit : Euc 3 := (‖v2_raw‖)⁻¹ • v2_raw
  have hu2_norm : ‖u2_unit‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu2_pos), inv_mul_cancel₀ hu2_ne']
  have hu2_nz : ∀ i : Fin 3, f i u2_unit ≠ 0 := by
    intro i; dsimp [u2_unit, v2_raw]; rw [map_smul, smul_eq_mul]
    apply mul_ne_zero (inv_ne_zero hu2_ne')
    fin_cases i
    · have : f 0 (e2 + s20 • a 0 + s21 • a 1) = f 0 e2 + s20 := by simp [hfa]
      change f 0 (e2 + s20 • a 0 + s21 • a 1) ≠ 0; rw [this]
      dsimp [s20]; split_ifs <;> linarith
    · have : f 1 (e2 + s20 • a 0 + s21 • a 1) = f 1 e2 + s21 := by simp [hfa]
      change f 1 (e2 + s20 • a 0 + s21 • a 1) ≠ 0; rw [this]
      dsimp [s21]; split_ifs <;> linarith
    · have : f 2 (e2 + s20 • a 0 + s21 • a 1) = f 2 e2 := by simp [hfa]
      change f 2 (e2 + s20 • a 0 + s21 • a 1) ≠ 0; rw [this]; exact hfe2_2
  let τ2 : Fin 3 → Bool := fun i => decide (0 < f i u2_unit)
  have hτ2_orth : u2_unit ∈ openOrthant f τ2 := by
    intro i; dsimp [τ2]
    rcases lt_or_gt_of_ne (hu2_nz i) with h | h
    · simp [signVal, not_lt.mpr h.le]; linarith
    · simp [signVal, h]
  obtain ⟨sgn2, σ₂, hσ₂S, hd2_orth, hσ₂_pair⟩ := hchoose_sign τ2 u2_unit hτ2_orth
  let d₂ : Euc 3 := signVal sgn2 • u2_unit
  have hd2_norm : ‖d₂‖ = 1 := by
    dsimp [d₂]; rw [norm_smul, Real.norm_eq_abs, hu2_norm, mul_one]; cases sgn2 <;> simp [signVal]
  have hd2_close : ‖d₂ - signVal sgn2 • e2‖ < η := by
    dsimp [d₂]; rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    have hs : |signVal sgn2| = 1 := by cases sgn2 <;> simp [signVal]
    rw [hs, one_mul]; dsimp [u2_unit]; rw [hu2_eq]; exact hv2_cl.2
  -- Step k = 1:
  let s10 : ℝ := if 0 ≤ f 0 e1 then ε else -ε
  let mk1 : Bool → Euc 3 := fun b => e1 + s10 • a 0 + (signVal b * ε) • a 2
  have hmk1_small : ∀ b : Bool, ‖s10 • a 0 + (signVal b * ε) • a 2‖ < min (1 / 2) (η / 5) := by
    intro b
    have hs10 : |s10| = ε := by dsimp [s10]; split_ifs <;> simp [abs_of_pos hε_pos]
    have hsb : |signVal b * ε| = ε := by rw [abs_mul, abs_of_pos hε_pos]; cases b <;> simp [signVal]
    calc ‖s10 • a 0 + (signVal b * ε) • a 2‖ ≤ ‖s10 • a 0‖ + ‖(signVal b * ε) • a 2‖ := norm_add_le _ _
      _ = ε * ‖a 0‖ + ε * ‖a 2‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hs10, hsb]
      _ ≤ ε * M := by dsimp [M]; nlinarith [norm_nonneg (a 1)]
      _ ≤ (min (1 / 2) (η / 5) / (4 * M)) * M := by gcongr; exact min_le_left _ _
      _ = min (1 / 2) (η / 5) / 4 := by field_simp [hM_pos.ne']
      _ < min (1 / 2) (η / 5) := by
          have : 0 < min (1 / 2) (η / 5) := lt_min (by norm_num) (by positivity); linarith
  let τ1_of : Bool → (Fin 3 → Bool) := fun b i => decide (0 < f i (mk1 b))
  have hτ1_diff : τ1_of true ≠ τ1_of false ∧ τ1_of true ≠ (fun i => !(τ1_of false i)) := by
    have hf1_eq : ∀ b, f 1 (mk1 b) = f 1 e1 := fun b => by simp [mk1, hfa]
    have hf2_eq : ∀ b, f 2 (mk1 b) = signVal b * ε := fun b => by simp [mk1, hfa, hfe1_2]
    constructor
    · intro h
      have h2 := congrFun h 2
      simp only [τ1_of, hf2_eq, signVal, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul] at h2
      have hp : 0 < ε := hε_pos
      have hn : ¬ (0 < -ε) := by linarith
      simp [hp, hn] at h2
    · intro h
      have h1 := congrFun h 1
      simp only [τ1_of, hf1_eq] at h1
      cases decide (0 < f 1 e1) <;> simp at h1
  have hex_b1 : ∃ b : Bool, τ1_of b ≠ τ2 ∧ τ1_of b ≠ (fun i => !(τ2 i)) := by
    by_cases h : τ1_of true ≠ τ2 ∧ τ1_of true ≠ (fun i => !(τ2 i))
    · exact ⟨true, h⟩
    · refine ⟨false, ?_, ?_⟩
      · intro hfeq; apply h; constructor
        · intro ht; exact hτ1_diff.1 (ht.trans hfeq.symm)
        · intro ht; exact hτ1_diff.2 (by rw [ht, hfeq])
      · intro hfeq; apply h; constructor
        · intro ht; exact hτ1_diff.2 (by ext i; have := congrFun hfeq i; have := congrFun ht i; simp_all)
        · intro ht; exact hτ1_diff.1 (ht.trans hfeq.symm)
  obtain ⟨b1, hb1_ne1, hb1_ne2⟩ := hex_b1
  have hv1_cl := normalize_close_of_small he1_norm hη_pos (hmk1_small b1)
  have hv1_eq : mk1 b1 = e1 + (s10 • a 0 + (signVal b1 * ε) • a 2) := by dsimp [mk1]; abel
  have hv1_ne : ‖mk1 b1‖ ≠ 0 := by rw [hv1_eq]; exact norm_ne_zero_iff.mpr hv1_cl.1
  have hv1_pos : 0 < ‖mk1 b1‖ := lt_of_le_of_ne (norm_nonneg _) hv1_ne.symm
  let u1_unit : Euc 3 := (‖mk1 b1‖)⁻¹ • mk1 b1
  have hu1_norm : ‖u1_unit‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv1_pos), inv_mul_cancel₀ hv1_ne]
  have hu1_orth : u1_unit ∈ openOrthant f (τ1_of b1) := by
    intro i
    have hnz : f i (mk1 b1) ≠ 0 := by
      fin_cases i
      · have : f 0 (mk1 b1) = f 0 e1 + s10 := by simp [mk1, hfa]
        change f 0 (mk1 b1) ≠ 0; rw [this]; dsimp [s10]; split_ifs <;> linarith
      · have : f 1 (mk1 b1) = f 1 e1 := by simp [mk1, hfa]
        change f 1 (mk1 b1) ≠ 0; rw [this]; exact hfe1_1
      · have : f 2 (mk1 b1) = signVal b1 * ε := by simp [mk1, hfa, hfe1_2]
        change f 2 (mk1 b1) ≠ 0; rw [this]
        apply mul_ne_zero; cases b1 <;> simp [signVal]; exact hε_pos.ne'
    dsimp [u1_unit, τ1_of]; rw [map_smul, smul_eq_mul]
    have hinv : 0 < (‖mk1 b1‖)⁻¹ := inv_pos.mpr hv1_pos
    rcases lt_or_gt_of_ne hnz with h | h
    · simp only [not_lt.mpr h.le, decide_false, signVal, Bool.false_eq_true, ↓reduceIte, neg_one_mul]
      nlinarith
    · simp only [h, decide_true, signVal, ↓reduceIte, one_mul]
      exact mul_pos hinv h
  obtain ⟨sgn1, σ₁, hσ₁S, hd1_orth, hσ₁_pair⟩ := hchoose_sign (τ1_of b1) u1_unit hu1_orth
  let d₁ : Euc 3 := signVal sgn1 • u1_unit
  have hd1_norm : ‖d₁‖ = 1 := by
    dsimp [d₁]; rw [norm_smul, Real.norm_eq_abs, hu1_norm, mul_one]; cases sgn1 <;> simp [signVal]
  have hd1_close : ‖d₁ - signVal sgn1 • e1‖ < η := by
    dsimp [d₁]; rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    have hs : |signVal sgn1| = 1 := by cases sgn1 <;> simp [signVal]
    rw [hs, one_mul]; dsimp [u1_unit]; rw [hv1_eq]; exact hv1_cl.2
  -- Step k = 0:
  let mk0 : Bool × Bool → Euc 3 := fun p => e0 + (signVal p.1 * ε) • a 1 + (signVal p.2 * ε) • a 2
  let τ0_of : Bool × Bool → (Fin 3 → Bool) := fun p i => decide (0 < f i (mk0 p))
  have hτ0_inj : ∀ p q : Bool × Bool, p ≠ q →
      τ0_of p ≠ τ0_of q ∧ τ0_of p ≠ (fun i => !(τ0_of q i)) := by
    intro p q hpq
    have hf0_eq : ∀ r : Bool × Bool, f 0 (mk0 r) = f 0 e0 := fun r => by simp [mk0, hfa]
    have hf1_eq : ∀ r : Bool × Bool, f 1 (mk0 r) = signVal r.1 * ε := fun r => by simp [mk0, hfa, hfe0_1]
    have hf2_eq : ∀ r : Bool × Bool, f 2 (mk0 r) = signVal r.2 * ε := fun r => by simp [mk0, hfa, hfe0_2]
    constructor
    · intro h; apply hpq
      have h1 := congrFun h 1; have h2 := congrFun h 2
      simp only [τ0_of, hf1_eq, hf2_eq] at h1 h2
      ext
      · cases hp1 : p.1 <;> cases hq1 : q.1 <;>
          simp [hp1, hq1, signVal, hε_pos, show ¬ (0 < -ε) by linarith] at h1 ⊢
      · cases hp2 : p.2 <;> cases hq2 : q.2 <;>
          simp [hp2, hq2, signVal, hε_pos, show ¬ (0 < -ε) by linarith] at h2 ⊢
    · intro h
      have h0 := congrFun h 0
      simp only [τ0_of, hf0_eq] at h0
      cases decide (0 < f 0 e0) <;> simp at h0
  have hex_p0 : ∃ p : Bool × Bool,
      τ0_of p ≠ σ₁ ∧ τ0_of p ≠ (fun i => !(σ₁ i)) ∧
      τ0_of p ≠ σ₂ ∧ τ0_of p ≠ (fun i => !(σ₂ i)) := by
    by_contra hall; push Not at hall
    let hit1 : Bool × Bool → Prop := fun p => τ0_of p = σ₁ ∨ τ0_of p = (fun i => !(σ₁ i))
    let hit2 : Bool × Bool → Prop := fun p => τ0_of p = σ₂ ∨ τ0_of p = (fun i => !(σ₂ i))
    have hcov : ∀ p : Bool × Bool, hit1 p ∨ hit2 p := by
      intro p
      by_cases h1 : τ0_of p = σ₁; · exact Or.inl (Or.inl h1)
      by_cases h2 : τ0_of p = (fun i => !(σ₁ i)); · exact Or.inl (Or.inr h2)
      by_cases h3 : τ0_of p = σ₂; · exact Or.inr (Or.inl h3)
      exact Or.inr (Or.inr (hall p h1 h2 h3))
    have hcard1 : (Finset.univ.filter hit1).card ≤ 1 := by
      rw [Finset.card_le_one]; intro p hp q hq; by_contra hne
      rcases (Finset.mem_filter.mp hp).2 with h1 | h1 <;>
        rcases (Finset.mem_filter.mp hq).2 with h2 | h2
      · exact (hτ0_inj p q hne).1 (h1.trans h2.symm)
      · exact (hτ0_inj p q hne).2 (by rw [h1, h2]; ext i; simp)
      · exact (hτ0_inj p q hne).2 (by rw [h1, h2])
      · exact (hτ0_inj p q hne).1 (h1.trans h2.symm)
    have hcard2 : (Finset.univ.filter hit2).card ≤ 1 := by
      rw [Finset.card_le_one]; intro p hp q hq; by_contra hne
      rcases (Finset.mem_filter.mp hp).2 with h1 | h1 <;>
        rcases (Finset.mem_filter.mp hq).2 with h2 | h2
      · exact (hτ0_inj p q hne).1 (h1.trans h2.symm)
      · exact (hτ0_inj p q hne).2 (by rw [h1, h2]; ext i; simp)
      · exact (hτ0_inj p q hne).2 (by rw [h1, h2])
      · exact (hτ0_inj p q hne).1 (h1.trans h2.symm)
    have htot : (Finset.univ : Finset (Bool × Bool)).card ≤
        (Finset.univ.filter hit1).card + (Finset.univ.filter hit2).card := by
      calc (Finset.univ : Finset (Bool × Bool)).card
          ≤ ((Finset.univ.filter hit1) ∪ (Finset.univ.filter hit2)).card := by
            apply Finset.card_le_card; intro p _; rw [Finset.mem_union]
            rcases hcov p with h | h
            · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        _ ≤ (Finset.univ.filter hit1).card + (Finset.univ.filter hit2).card := Finset.card_union_le _ _
    have h4 : (Finset.univ : Finset (Bool × Bool)).card = 4 := by decide
    omega
  obtain ⟨p0, hp0_1, hp0_1', hp0_2, hp0_2'⟩ := hex_p0
  have hmk0_small : ‖(signVal p0.1 * ε) • a 1 + (signVal p0.2 * ε) • a 2‖ < min (1 / 2) (η / 5) := by
    have hs1 : |signVal p0.1 * ε| = ε := by rw [abs_mul, abs_of_pos hε_pos]; cases p0.1 <;> simp [signVal]
    have hs2 : |signVal p0.2 * ε| = ε := by rw [abs_mul, abs_of_pos hε_pos]; cases p0.2 <;> simp [signVal]
    calc ‖(signVal p0.1 * ε) • a 1 + (signVal p0.2 * ε) • a 2‖
        ≤ ‖(signVal p0.1 * ε) • a 1‖ + ‖(signVal p0.2 * ε) • a 2‖ := norm_add_le _ _
      _ = ε * ‖a 1‖ + ε * ‖a 2‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hs1, hs2]
      _ ≤ ε * M := by dsimp [M]; nlinarith [norm_nonneg (a 0)]
      _ ≤ (min (1 / 2) (η / 5) / (4 * M)) * M := by gcongr; exact min_le_left _ _
      _ = min (1 / 2) (η / 5) / 4 := by field_simp [hM_pos.ne']
      _ < min (1 / 2) (η / 5) := by
          have : 0 < min (1 / 2) (η / 5) := lt_min (by norm_num) (by positivity); linarith
  have hv0_cl := normalize_close_of_small he0_norm hη_pos hmk0_small
  have hv0_eq : mk0 p0 = e0 + ((signVal p0.1 * ε) • a 1 + (signVal p0.2 * ε) • a 2) := by dsimp [mk0]; abel
  have hv0_ne : ‖mk0 p0‖ ≠ 0 := by rw [hv0_eq]; exact norm_ne_zero_iff.mpr hv0_cl.1
  have hv0_pos : 0 < ‖mk0 p0‖ := lt_of_le_of_ne (norm_nonneg _) hv0_ne.symm
  let u0_unit : Euc 3 := (‖mk0 p0‖)⁻¹ • mk0 p0
  have hu0_norm : ‖u0_unit‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv0_pos), inv_mul_cancel₀ hv0_ne]
  have hu0_orth : u0_unit ∈ openOrthant f (τ0_of p0) := by
    intro i
    have hnz : f i (mk0 p0) ≠ 0 := by
      fin_cases i
      · have : f 0 (mk0 p0) = f 0 e0 := by simp [mk0, hfa]
        change f 0 (mk0 p0) ≠ 0; rw [this]; exact hfe0_0
      · have : f 1 (mk0 p0) = signVal p0.1 * ε := by simp [mk0, hfa, hfe0_1]
        change f 1 (mk0 p0) ≠ 0; rw [this]
        apply mul_ne_zero; cases p0.1 <;> simp [signVal]; exact hε_pos.ne'
      · have : f 2 (mk0 p0) = signVal p0.2 * ε := by simp [mk0, hfa, hfe0_2]
        change f 2 (mk0 p0) ≠ 0; rw [this]
        apply mul_ne_zero; cases p0.2 <;> simp [signVal]; exact hε_pos.ne'
    dsimp [u0_unit, τ0_of]; rw [map_smul, smul_eq_mul]
    have hinv : 0 < (‖mk0 p0‖)⁻¹ := inv_pos.mpr hv0_pos
    rcases lt_or_gt_of_ne hnz with h | h
    · simp only [not_lt.mpr h.le, decide_false, signVal, Bool.false_eq_true, ↓reduceIte, neg_one_mul]
      nlinarith
    · simp only [h, decide_true, signVal, ↓reduceIte, one_mul]
      exact mul_pos hinv h
  obtain ⟨sgn0, σ₀, hσ₀S, hd0_orth, hσ₀_pair⟩ := hchoose_sign (τ0_of p0) u0_unit hu0_orth
  let d₀ : Euc 3 := signVal sgn0 • u0_unit
  have hd0_norm : ‖d₀‖ = 1 := by
    dsimp [d₀]; rw [norm_smul, Real.norm_eq_abs, hu0_norm, mul_one]; cases sgn0 <;> simp [signVal]
  have hd0_close : ‖d₀ - signVal sgn0 • e0‖ < η := by
    dsimp [d₀]; rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    have hs : |signVal sgn0| = 1 := by cases sgn0 <;> simp [signVal]
    rw [hs, one_mul]; dsimp [u0_unit]; rw [hv0_eq]; exact hv0_cl.2
  have h01_ne : σ₀ ≠ σ₁ := by
    rcases hσ₀_pair with rfl | rfl
    · exact hp0_1
    · intro h; apply hp0_1'; ext i; have := congrFun h i; simp_all
  have h02_ne : σ₀ ≠ σ₂ := by
    rcases hσ₀_pair with rfl | rfl
    · exact hp0_2
    · intro h; apply hp0_2'; ext i; have := congrFun h i; simp_all
  have h12_ne : σ₁ ≠ σ₂ := by
    rcases hσ₁_pair with rfl | rfl <;> rcases hσ₂_pair with rfl | rfl
    · exact hb1_ne1
    · exact hb1_ne2
    · intro h; apply hb1_ne2; ext i; have := congrFun h i; simp_all
    · intro h; apply hb1_ne1; ext i; have := congrFun h i; simp_all
  exact ⟨σ₀, σ₁, σ₂, d₀, d₁, d₂, hσ₀S, hσ₁S, hσ₂S, h01_ne, h02_ne, h12_ne,
    hd0_norm, hd0_orth, hd1_norm, hd1_orth, hd2_norm, hd2_orth,
    polar_covering_of_close_ortho e0 e1 e2 he0_norm he1_norm he2_norm h01 h02 h12
      sgn0 sgn1 sgn2 d₀ d₁ d₂ hd0_close hd1_close hd2_close⟩

/-! ### Section 4: Building a family of deformed regular hexagonal bipyramids (`build_bipyramid_family`) -/

private lemma regHexBipyramidNormals_unit : ∀ u ∈ regHexBipyramidNormals, ‖u‖ = 1 := by
  intro u hu
  have hmem : u ∈ (regHexBipyramidNormals : Set (Euc 3)) := hu
  rw [← supportFunc_regHexBipyramid_ge_and_eq.2] at hmem
  exact hmem.1

private lemma regHexBipyramid_card_le_eight : regHexBipyramid.card ≤ 8 := by
  unfold regHexBipyramid
  refine (Finset.card_union_le _ _).trans ?_
  have h1 : ({WithLp.toLp 2 ![0, 0, (1 : ℝ)], WithLp.toLp 2 ![0, 0, -1]} : Finset (Euc 3)).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  have h2 : (Finset.univ.image (fun k : Fin 6 =>
      WithLp.toLp 2 ![Real.cos ((k : ℝ) * Real.pi / 3),
        Real.sin ((k : ℝ) * Real.pi / 3), 0])).card ≤ 6 :=
    Finset.card_image_le.trans (by simp)
  omega

private lemma openOrthant_ball_around_transversal
    (f : Fin 3 → (Euc 3 →ₗ[ℝ] ℝ)) (L : (Fin 3 → Bool) → Euc 3)
    (hL : IsOrthantTransversal f L) :
    ∃ η : ℝ, 0 < η ∧ ∀ (σ : Fin 3 → Bool) (v : Euc 3),
      ‖v - L σ‖ < η → v ∈ openOrthant f σ := by
  let W : (Fin 3 → Bool) → Set (Euc 3) := fun σ => openOrthant f σ
  have hopen : ∀ σ, IsOpen (W σ) := by
    intro σ
    have heq : W σ = ⋂ i : Fin 3, {v : Euc 3 | 0 < signVal (σ i) * f i v} := by
      ext v; simp [W, openOrthant]
    rw [heq]
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_lt continuous_const (continuous_const.mul (f i).continuous_of_finiteDimensional)
  have hex : ∀ σ : Fin 3 → Bool, ∃ η : ℝ, 0 < η ∧ ∀ v, ‖v - L σ‖ < η → v ∈ W σ := by
    intro σ
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp (hopen σ) (L σ) (hL σ).2
    refine ⟨η, hη, fun v hv => hball ?_⟩
    rwa [Metric.mem_ball, dist_eq_norm]
  choose η hη_pos hη using hex
  have hne : (Finset.univ : Finset (Fin 3 → Bool)).Nonempty := Finset.univ_nonempty
  let η₀ : ℝ := (Finset.univ : Finset (Fin 3 → Bool)).inf' hne η
  refine ⟨η₀, (Finset.lt_inf'_iff hne).mpr (fun σ _ => hη_pos σ), fun σ v hv => ?_⟩
  exact hη σ v (hv.trans_le (Finset.inf'_le η (Finset.mem_univ σ)))

private lemma build_bipyramid_family {α : Type*} [DecidableEq α]
    (S : Finset α)
    (f : α → Fin 3 → (Euc 3 →ₗ[ℝ] ℝ)) (hf : ∀ p ∈ S, LinearIndependent ℝ (f p))
    (D : α → Finset (Euc 3))
    (hD_pol : ∀ p ∈ S, IsPolarCovering (D p))
    (hD_unit : ∀ p ∈ S, ∀ d ∈ D p, ‖d‖ = 1) :
    ∃ L : α → Finset (Euc 3),
      (∀ p ∈ S, (L p).card ≤ 8) ∧
      (∀ p ∈ S, ∀ u ∈ L p, ‖u‖ = 1) ∧
      (∀ p ∈ S, ∃ Lf : (Fin 3 → Bool) → Euc 3,
        IsOrthantTransversal (f p) Lf ∧ transversalSet Lf = L p) ∧
      (∀ p ∈ S, R_const < centeredInradius (L p ∪ D p)) ∧
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q → R_const < centeredInradius (L p ∪ L q)) := by
  let e3 : Euc 3 := WithLp.toLp 2 ![0, 0, 1]
  have he3_norm : ‖e3‖ = 1 := by
    have hsq := norm_sq_3 e3; dsimp [e3] at hsq; nlinarith [norm_nonneg e3]
  -- Step 1: Inductively pick rotations `U p` (`p ∈ S`) in the open orthant ball with pairwise disjoint
  -- minimizing normal sets AND `U p e3 ∉ D p ∪ (-D p)`.
  have hex_U : ∃ U : α → (Euc 3 ≃ₗᵢ[ℝ] Euc 3),
      (∀ p ∈ S, ∃ Lf : (Fin 3 → Bool) → Euc 3,
        IsOrthantTransversal (f p) Lf ∧ transversalSet Lf = regHexBipyramid.image (U p)) ∧
      (∀ p ∈ S, ∀ d ∈ D p, |inner ℝ d (U p e3)| < 1) ∧
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q →
        Disjoint (regHexBipyramidNormals.image (U p)) (regHexBipyramidNormals.image (U q))) := by
    induction S using Finset.induction_on with
    | empty =>
        exact ⟨fun _ => LinearIsometryEquiv.refl ℝ (Euc 3), by simp, by simp, by simp⟩
    | @insert a s ha_not ih =>
        obtain ⟨U_s, hUs_tr, hUs_av, hUs_disj⟩ :=
          ih (fun p hp => hf p (Finset.mem_insert_of_mem hp))
             (fun p hp => hD_pol p (Finset.mem_insert_of_mem hp))
             (fun p hp => hD_unit p (Finset.mem_insert_of_mem hp))
        obtain ⟨U₀, hU₀_rot, δ, hδ_pos, hU₀_ball⟩ :=
          regHexBipyramid_orthant_placement (f a) (hf a (Finset.mem_insert_self a s))
        let A : Finset (Euc 3) := insert e3 regHexBipyramidNormals
        have hA_unit : ∀ u ∈ A, ‖u‖ = 1 := by
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu
          · exact he3_norm
          · exact regHexBipyramidNormals_unit u hu
        let B : Finset (Euc 3) :=
          (s.biUnion fun q => regHexBipyramidNormals.image (U_s q)) ∪
          (D a ∪ (D a).image (fun d => -d))
        obtain ⟨Ua, hUa_rot, hUa_ball, hUa_disj⟩ :=
          exists_rot_avoid_finite U₀ hU₀_rot hδ_pos A B hA_unit
        let U : α → (Euc 3 ≃ₗᵢ[ℝ] Euc 3) := Function.update U_s a Ua
        refine ⟨U, ?_, ?_, ?_⟩
        · intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hp
          · simp only [U, Function.update_self]
            exact hU₀_ball Ua hUa_rot hUa_ball
          · have hne : p ≠ a := fun h => ha_not (h ▸ hp)
            simp only [U, Function.update_of_ne hne]
            exact hUs_tr p hp
        · intro p hp d hd
          rcases Finset.mem_insert.mp hp with hpa | hp
          · rw [hpa]
            simp only [U, Function.update_self]
            have hd1 := hD_unit a (Finset.mem_insert_self a s) d (hpa ▸ hd)
            have hUa1 : ‖Ua e3‖ = 1 := by rw [Ua.norm_map, he3_norm]
            have hle : |inner ℝ d (Ua e3)| ≤ 1 := by
              have := abs_real_inner_le_norm d (Ua e3); rwa [hd1, hUa1, mul_one] at this
            apply lt_of_le_of_ne hle
            intro heq
            have hmemA : Ua e3 ∈ A.image Ua :=
              Finset.mem_image_of_mem Ua (Finset.mem_insert_self _ _)
            have hmemB : Ua e3 ∈ B := by
              rcases eq_or_eq_neg_of_abs_eq heq with h1 | h1
              · have hsq : ‖Ua e3 - d‖ ^ 2 = 0 := by
                  rw [norm_sub_sq_real, hUa1, hd1, real_inner_comm d (Ua e3), h1]; ring
                have heq_vec : Ua e3 = d := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
                exact Finset.mem_union_right _ (Finset.mem_union_left _ (heq_vec.symm ▸ (hpa ▸ hd)))
              · have hsq : ‖Ua e3 + d‖ ^ 2 = 0 := by
                  rw [norm_add_sq_real, hUa1, hd1, real_inner_comm d (Ua e3), h1]; ring
                have heq_vec : Ua e3 = -d := eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
                exact Finset.mem_union_right _ (Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨d, hpa ▸ hd, heq_vec.symm⟩))
            exact Finset.disjoint_left.mp hUa_disj hmemA hmemB
          · have hne : p ≠ a := fun h => ha_not (h ▸ hp)
            simp only [U, Function.update_of_ne hne]
            exact hUs_av p hp d hd
        · intro p hp q hq hpq
          rcases Finset.mem_insert.mp hp with rfl | hp' <;>
            rcases Finset.mem_insert.mp hq with rfl | hq'
          · exact absurd rfl hpq
          · have hqa : q ≠ p := fun h => ha_not (h ▸ hq')
            simp only [U, Function.update_self, Function.update_of_ne hqa]
            rw [Finset.disjoint_left]
            intro x hxp hxq
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hxp
            exact Finset.disjoint_left.mp hUa_disj
              (Finset.mem_image_of_mem Ua (Finset.mem_insert_of_mem hu))
              (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨q, hq', hxq⟩))
          · have hpa : p ≠ q := fun h => ha_not (h ▸ hp')
            simp only [U, Function.update_self, Function.update_of_ne hpa]
            rw [Finset.disjoint_right]
            intro x hxq hxp
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hxq
            exact Finset.disjoint_left.mp hUa_disj
              (Finset.mem_image_of_mem Ua (Finset.mem_insert_of_mem hu))
              (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p, hp', hxp⟩))
          · have hpa : p ≠ a := fun h => ha_not (h ▸ hp')
            have hqa : q ≠ a := fun h => ha_not (h ▸ hq')
            simp only [U, Function.update_of_ne hpa, Function.update_of_ne hqa]
            exact hUs_disj p hp' q hq' hpq
  obtain ⟨U, hU_tr, hU_av, hU_disj⟩ := hex_U
  -- Step 2: Uniform positive gap across all distinct pairs in `S`!
  let pairs : Finset (α × α) := (S ×ˢ S).filter (fun pq => pq.1 ≠ pq.2)
  have hpair_gt : ∀ pq ∈ pairs,
      R_const < centeredInradius (regHexBipyramid.image (U pq.1) ∪ regHexBipyramid.image (U pq.2)) := by
    intro pq hpq
    have hmem := Finset.mem_filter.mp hpq
    have h1 := (Finset.mem_product.mp hmem.1).1
    have h2 := (Finset.mem_product.mp hmem.1).2
    exact inradius_union_gt_of_disjoint_normals (U pq.1) (U pq.2) (hU_disj pq.1 h1 pq.2 h2 hmem.2)
  have hex_gap : ∃ g : ℝ, 0 < g ∧ ∀ pq ∈ pairs,
      R_const + g ≤ centeredInradius (regHexBipyramid.image (U pq.1) ∪ regHexBipyramid.image (U pq.2)) := by
    by_cases hne : pairs.Nonempty
    · let g : ℝ := pairs.inf' hne (fun pq =>
        centeredInradius (regHexBipyramid.image (U pq.1) ∪ regHexBipyramid.image (U pq.2)) - R_const)
      refine ⟨g, (Finset.lt_inf'_iff hne).mpr (fun pq hpq => sub_pos.mpr (hpair_gt pq hpq)), ?_⟩
      intro pq hpq
      have hle : g ≤ centeredInradius (regHexBipyramid.image (U pq.1) ∪ regHexBipyramid.image (U pq.2)) - R_const :=
        Finset.inf'_le _ hpq
      linarith
    · exact ⟨1, zero_lt_one, fun pq hpq => absurd ⟨pq, hpq⟩ hne⟩
  obtain ⟨gap, hgap_pos, hgap⟩ := hex_gap
  -- Step 3: For each `p ∈ S`, deform `U p` against `D p` within `min (η_p) (gap / 3)`!
  have hex_P : ∀ p : {p // p ∈ S}, ∃ P : Euc 3 → Euc 3,
      (∀ u ∈ regHexBipyramid, ‖P u‖ = 1) ∧
      (∀ u ∈ regHexBipyramid, ‖P u - U p.1 u‖ < gap / 3) ∧
      (∃ Lf : (Fin 3 → Bool) → Euc 3,
        IsOrthantTransversal (f p.1) Lf ∧ transversalSet Lf = regHexBipyramid.image P) ∧
      R_const < centeredInradius (regHexBipyramid.image P ∪ D p.1) := by
    rintro ⟨p, hp⟩
    obtain ⟨Lf₀, hLf₀_tr, hLf₀_set⟩ := hU_tr p hp
    obtain ⟨η, hη_pos, hη⟩ := openOrthant_ball_around_transversal (f p) Lf₀ hLf₀_tr
    let δ : ℝ := min η (gap / 3)
    have hδ_pos : 0 < δ := lt_min hη_pos (by positivity)
    obtain ⟨P, hP_unit, hP_close, hP_rad⟩ :=
      deform_regHexBipyramid (D p) (hD_pol p hp) (hD_unit p hp) (U p) (hU_av p hp) δ hδ_pos
    refine ⟨P, hP_unit, fun u hu => (hP_close u hu).trans_le (min_le_right _ _), ?_, hP_rad⟩
    -- Map `Lf₀ σ = U p u` to `P u` via `u = (U p).symm (Lf₀ σ) ∈ regHexBipyramid`!
    let Lf : (Fin 3 → Bool) → Euc 3 := fun σ => P ((U p).symm (Lf₀ σ))
    have hpre : ∀ σ, (U p).symm (Lf₀ σ) ∈ regHexBipyramid := by
      intro σ
      have hm : Lf₀ σ ∈ regHexBipyramid.image (U p) := by
        rw [← hLf₀_set]; exact Finset.mem_image_of_mem _ (Finset.mem_univ σ)
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hm
      have : (U p).symm (Lf₀ σ) = u := by rw [← heq]; exact (U p).symm_apply_apply u
      rwa [this]
    have hLf_tr : IsOrthantTransversal (f p) Lf := by
      intro σ
      refine ⟨hP_unit _ (hpre σ), hη σ (Lf σ) ?_⟩
      have hclose := hP_close _ (hpre σ)
      rw [(U p).apply_symm_apply] at hclose
      exact hclose.trans_le (min_le_left _ _)
    have hLf_set : transversalSet Lf = regHexBipyramid.image P := by
      ext y
      simp only [transversalSet, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨σ, rfl⟩
        exact ⟨(U p).symm (Lf₀ σ), hpre σ, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        have hm : U p u ∈ transversalSet Lf₀ := by
          rw [hLf₀_set]; exact Finset.mem_image_of_mem (U p) hu
        obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hm
        exact ⟨σ, by dsimp [Lf]; rw [hσ, (U p).symm_apply_apply]⟩
    exact ⟨Lf, hLf_tr, hLf_set⟩
  choose P hP_unit hP_close hP_tr hP_rad using hex_P
  let L : α → Finset (Euc 3) := fun p =>
    if h : p ∈ S then regHexBipyramid.image (P ⟨p, h⟩) else ∅
  refine ⟨L, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; simp only [L, dif_pos hp]
    exact Finset.card_image_le.trans regHexBipyramid_card_le_eight
  · intro p hp u hu; simp only [L, dif_pos hp] at hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    exact hP_unit ⟨p, hp⟩ v hv
  · intro p hp; simp only [L, dif_pos hp]; exact hP_tr ⟨p, hp⟩
  · intro p hp; simp only [L, dif_pos hp]; exact hP_rad ⟨p, hp⟩
  · intro p hp q hq hpq
    simp only [L, dif_pos hp, dif_pos hq]
    have hne_hex : regHexBipyramid.Nonempty := ⟨e3, by simp [regHexBipyramid, e3]⟩
    have hne_un : (regHexBipyramid.image (P ⟨p, hp⟩) ∪ regHexBipyramid.image (P ⟨q, hq⟩)).Nonempty :=
      (hne_hex.image _).mono Finset.subset_union_left
    have hbase := hgap (p, q) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpq⟩)
    -- Any unit `y` has some `u` in `regHexBipyramid.image (U p) ∪ regHexBipyramid.image (U q)` with `⟪y, u⟫ ≥ R + gap`,
    -- and its perturbed version `u'` satisfies `‖u' - u‖ < gap / 3`, so `⟪y, u'⟫ ≥ R + 2*gap/3 > R`!
    have hle : R_const + 2 * gap / 3 ≤
        centeredInradius (regHexBipyramid.image (P ⟨p, hp⟩) ∪ regHexBipyramid.image (P ⟨q, hq⟩)) := by
      apply le_centeredInradius_of_forall (by decide) hne_un
      intro y hy
      have hne_old : (regHexBipyramid.image (U p) ∪ regHexBipyramid.image (U q)).Nonempty :=
        (hne_hex.image _).mono Finset.subset_union_left
      obtain ⟨w, hw, hge⟩ := exists_mem_ge_centeredInradius hne_old hy
      rcases Finset.mem_union.mp hw with hw | hw
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
        refine ⟨P ⟨p, hp⟩ u, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu), ?_⟩
        have hcs : inner ℝ y (U p u) - inner ℝ y (P ⟨p, hp⟩ u) ≤ gap / 3 := by
          rw [← inner_sub_right]
          calc inner ℝ y (U p u - P ⟨p, hp⟩ u) ≤ ‖y‖ * ‖U p u - P ⟨p, hp⟩ u‖ := real_inner_le_norm _ _
            _ = ‖P ⟨p, hp⟩ u - U p u‖ := by rw [hy, one_mul, norm_sub_rev]
            _ ≤ gap / 3 := (hP_close ⟨p, hp⟩ u hu).le
        linarith
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
        refine ⟨P ⟨q, hq⟩ u, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu), ?_⟩
        have hcs : inner ℝ y (U q u) - inner ℝ y (P ⟨q, hq⟩ u) ≤ gap / 3 := by
          rw [← inner_sub_right]
          calc inner ℝ y (U q u - P ⟨q, hq⟩ u) ≤ ‖y‖ * ‖U q u - P ⟨q, hq⟩ u‖ := real_inner_le_norm _ _
            _ = ‖P ⟨q, hq⟩ u - U q u‖ := by rw [hy, one_mul, norm_sub_rev]
            _ ≤ gap / 3 := (hP_close ⟨q, hq⟩ u hu).le
        linarith
    linarith

/-! ### Section 5: Fiber isometry transport, cap margin, and Householder rotation -/

private lemma ker_isometry_3 {n : ℕ} (π : Euc (n + 3) →ₗ[ℝ] Euc n)
    (hπ : Function.Surjective π) :
    Nonempty (Euc 3 ≃ₗᵢ[ℝ] LinearMap.ker π) := by
  have hker_dim : Module.finrank ℝ (LinearMap.ker π) = 3 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker π
    have hrange : LinearMap.range π = ⊤ := LinearMap.range_eq_top.mpr hπ
    rw [hrange, finrank_top, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hrn
    omega
  exact ⟨((stdOrthonormalBasis ℝ (LinearMap.ker π)).reindex (finCongr hker_dim)).repr.symm⟩

private lemma transport_orthantTransversal {n : ℕ}
    (π : Euc (n + 3) →ₗ[ℝ] Euc n)
    (ι : Euc 3 ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + 3))} {p : Euc n}
    (hort : HasFiberOrthantTransversal π K p) :
    ∃ f : Fin 3 → (Euc 3 →ₗ[ℝ] ℝ), HasFiberOrthantTransversalWith π K p ι f := by
  obtain ⟨ι_p, f_p, z₀, hz₀, hf_ind, hbody, htrans⟩ := hort
  let U : Euc 3 ≃ₗᵢ[ℝ] Euc 3 := ι.trans ι_p.symm
  let f' : Fin 3 → (Euc 3 →ₗ[ℝ] ℝ) := fun i => (f_p i).comp U.toLinearMap
  have hpre : ι ⁻¹' fiberInKer π K z₀ = U.symm '' (ι_p ⁻¹' fiberInKer π K z₀) := by
    ext v; simp only [Set.mem_preimage, Set.mem_image, U]
    constructor
    · intro hv; exact ⟨ι_p.symm (ι v), by simpa using hv, by simp⟩
    · rintro ⟨w, hw, rfl⟩; simpa using hw
  refine ⟨f', z₀, hz₀, ?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : ∑ i : Fin 3, g i • f_p i = 0 := by
      ext v
      have := congrArg (fun φ : Euc 3 →ₗ[ℝ] ℝ => φ (U.symm v)) hg
      simpa [f', U] using this
    exact Fintype.linearIndependent_iff.mp hf_ind g hg'
  · rw [hpre]
    exact hbody.affine_image U.symm.toLinearEquiv.toAffineEquiv
  · intro L hL
    let L' : (Fin 3 → Bool) → Euc 3 := fun σ => U (L σ)
    have hL' : IsOrthantTransversal f_p L' := fun σ => by
      refine ⟨by rw [U.norm_map]; exact (hL σ).1, fun i => ?_⟩
      simpa [L', f'] using (hL σ).2 i
    have hill' := htrans L' hL'
    have hfr : frontier (ι ⁻¹' fiberInKer π K z₀) =
        U.symm '' frontier (ι_p ⁻¹' fiberInKer π K z₀) := by
      rw [hpre]
      exact ((affineEquivHomeo U.symm.toLinearEquiv.toAffineEquiv).image_frontier _).symm
    have hint : interior (ι ⁻¹' fiberInKer π K z₀) =
        U.symm '' interior (ι_p ⁻¹' fiberInKer π K z₀) := by
      rw [hpre]
      exact ((affineEquivHomeo U.symm.toLinearEquiv.toAffineEquiv).image_interior _).symm
    intro x hx
    rw [hfr] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    obtain ⟨u', hu', hu'_ne, t, ht, hwt⟩ := hill' w hw
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hu'
    refine ⟨L σ, Finset.mem_image_of_mem L (Finset.mem_univ σ), ?_, t, ht, ?_⟩
    · intro h0; apply hu'_ne; simp [L', h0]
    · rw [hint]
      refine ⟨w + t • L' σ, hwt, ?_⟩
      simp [L', map_add, map_smul]

private lemma relIlluminates_of_illuminates_fiberInKer {n : ℕ}
    (π : Euc (n + 3) →ₗ[ℝ] Euc n)
    (ι : Euc 3 ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + 3))} {p : Euc n} {z₀ z : Euc (n + 3)}
    (hz₀ : z₀ ∈ fiber π K p) (hz : z ∈ fiber π K p)
    (hbody : IsConvexBody (ι ⁻¹' fiberInKer π K z₀))
    {d : Euc 3}
    (hill : Illuminates (ι ⁻¹' fiberInKer π K z₀) d
      (ι.symm ⟨z - z₀, by rw [LinearMap.mem_ker, map_sub, hz.2, hz₀.2, sub_self]⟩)) :
    RelIlluminates (fiber π K p) (ι d).1 z := by
  let x : Euc 3 := ι.symm ⟨z - z₀, by rw [LinearMap.mem_ker, map_sub, hz.2, hz₀.2, sub_self]⟩
  obtain ⟨hd_ne, t, ht, hxt⟩ := hill
  have hker_ne : (ι d).1 ≠ 0 := fun h0 => hd_ne (ι.injective (Subtype.ext (by simpa using h0)))
  refine ⟨hker_ne, t, ht, ?_⟩
  have hfib_eq : fiber π K p = (fun v : Euc 3 => z₀ + (ι v).1) '' (ι ⁻¹' fiberInKer π K z₀) := by
    ext q
    constructor
    · intro hq
      have hkq : q - z₀ ∈ LinearMap.ker π := by
        rw [LinearMap.mem_ker, map_sub, hq.2, hz₀.2, sub_self]
      refine ⟨ι.symm ⟨q - z₀, hkq⟩, ?_, ?_⟩
      · change z₀ + (ι (ι.symm ⟨q - z₀, hkq⟩)).1 ∈ K
        simp [hq.1]
      · simp
    · rintro ⟨v, hv, rfl⟩
      exact ⟨hv, by change π (z₀ + (ι v).1) = p; rw [map_add, hz₀.2, LinearMap.mem_ker.mp (ι v).2, add_zero]⟩
  have hspan : affineSpan ℝ (fiber π K p) =
      AffineSubspace.mk' z₀ (LinearMap.ker π) := by
    apply le_antisymm
    · rw [affineSpan_le]
      intro q hq
      change q -ᵥ z₀ ∈ LinearMap.ker π
      rw [vsub_eq_sub, LinearMap.mem_ker, map_sub, hq.2, hz₀.2, sub_self]
    · intro q hq
      change q -ᵥ z₀ ∈ LinearMap.ker π at hq
      rw [vsub_eq_sub] at hq
      let v : Euc 3 := ι.symm ⟨q - z₀, hq⟩
      obtain ⟨v₀, hv₀⟩ := hbody.interior_nonempty
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hv₀
      obtain ⟨r₀, hr₀, hball₀⟩ := hv₀
      have hv₀_fib : z₀ + (ι v₀).1 ∈ fiber π K p :=
        ⟨hball₀ (Metric.mem_ball_self hr₀),
          by change π (z₀ + (ι v₀).1) = p; rw [map_add, hz₀.2, LinearMap.mem_ker.mp (ι v₀).2, add_zero]⟩
      by_cases hveq : v = v₀
      · have hqv : q = z₀ + (ι v₀).1 := by
          have : (ι v).1 = q - z₀ := by simp [v]
          rw [← hveq, this, add_sub_cancel]
        rw [hqv]; exact subset_affineSpan ℝ _ hv₀_fib
      · have hpos : 0 < ‖v - v₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hveq)
        let s : ℝ := r₀ / (2 * ‖v - v₀‖)
        have hs : 0 < s := by positivity
        let w : Euc 3 := v₀ + s • (v - v₀)
        have hw_fib : z₀ + (ι w).1 ∈ fiber π K p := by
          refine ⟨hball₀ ?_,
            by change π (z₀ + (ι w).1) = p; rw [map_add, hz₀.2, LinearMap.mem_ker.mp (ι w).2, add_zero]⟩
          rw [Metric.mem_ball, dist_eq_norm]
          simp only [w, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
          have : s * ‖v - v₀‖ = r₀ / 2 := by dsimp [s]; field_simp [hpos.ne']
          linarith
        have hcomb : q = s⁻¹ • ((z₀ + (ι w).1) -ᵥ (z₀ + (ι v₀).1)) +ᵥ (z₀ + (ι v₀).1) := by
          have hv1 : (ι v).1 = q - z₀ := by simp [v]
          simp only [w, map_add, map_smul, map_sub, Submodule.coe_add, Submodule.coe_smul,
            Submodule.coe_sub, vsub_eq_sub, vadd_eq_add, hv1]
          have hsub : z₀ + ((ι v₀).1 + s • (q - z₀ - (ι v₀).1)) - (z₀ + (ι v₀).1) =
              s • (q - z₀ - (ι v₀).1) := by abel
          rw [hsub, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]; abel
        rw [hcomb]
        exact AffineSubspace.smul_vsub_vadd_mem (affineSpan ℝ (fiber π K p)) s⁻¹
          (subset_affineSpan ℝ _ hw_fib) (subset_affineSpan ℝ _ hv₀_fib)
          (subset_affineSpan ℝ _ hv₀_fib)
  have hzt_eq : z + t • (ι d).1 = z₀ + (ι (x + t • d)).1 := by
    have hx : z₀ + (ι x).1 = z := by simp [x]
    rw [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul, ← add_assoc, hx]
  have hzt_span : z + t • (ι d).1 ∈ affineSpan ℝ (fiber π K p) := by
    rw [hspan]
    change (z + t • (ι d).1) -ᵥ z₀ ∈ LinearMap.ker π
    rw [vsub_eq_sub, hzt_eq, add_sub_cancel_left]
    exact (ι (x + t • d)).2
  refine ⟨⟨z + t • (ι d).1, hzt_span⟩, ?_, rfl⟩
  rw [mem_interior_iff_mem_nhds] at hxt ⊢
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp hxt
  rw [nhds_induced]
  refine ⟨Metric.ball (z + t • (ι d).1) r, Metric.ball_mem_nhds _ hr_pos, ?_⟩
  rintro ⟨q, hq_span⟩ hq_ball
  change q ∈ fiber π K p
  have hkq : q - z₀ ∈ LinearMap.ker π := by
    rw [hspan] at hq_span
    simpa [vsub_eq_sub] using hq_span
  let v : Euc 3 := ι.symm ⟨q - z₀, hkq⟩
  have hdist : dist v (x + t • d) < r := by
    have h1 : (ι (v - (x + t • d))).1 = q - (z + t • (ι d).1) := by
      rw [map_sub, Submodule.coe_sub, hzt_eq]
      have hv1 : (ι v).1 = q - z₀ := by simp [v]
      rw [hv1]; abel
    rw [dist_eq_norm, ← ι.norm_map]
    change ‖(ι (v - (x + t • d))).1‖ < r
    rw [h1, ← dist_eq_norm]
    exact Metric.mem_ball.mp hq_ball
  have hv_mem : v ∈ ι ⁻¹' fiberInKer π K z₀ := hball hdist
  rw [hfib_eq]
  refine ⟨v, hv_mem, ?_⟩
  change z₀ + (ι v).1 = q
  have h1 : (ι v).1 = q - z₀ := by simp [v]
  rw [h1, add_sub_cancel]

private lemma cap_cos_positive {γ : ℝ} (hγ : R_const < γ) (hγ₁ : γ ≤ 1) :
    0 < Real.cos (Real.arccos γ + Real.arcsin R_const) := by
  have hR0 : 0 < R_const := R_const_pos'
  have hR1 : R_const < 1 := R_const_lt_one'
  have h1 : Real.arccos γ < Real.arccos R_const :=
    Real.arccos_lt_arccos (by linarith) hγ hγ₁
  have h2 : Real.arccos R_const + Real.arcsin R_const = Real.pi / 2 := by
    rw [Real.arccos_eq_pi_div_two_sub_arcsin]; ring
  have hlo : -(Real.pi / 2) < Real.arccos γ + Real.arcsin R_const := by
    linarith [Real.arccos_nonneg γ, Real.arcsin_nonneg.mpr hR0.le, Real.pi_pos]
  have hhi : Real.arccos γ + Real.arcsin R_const < Real.pi / 2 := by linarith
  exact Real.cos_pos_of_mem_Ioo ⟨hlo, hhi⟩

private lemma strict_margin_cap {n : ℕ} (π : Euc (n + 3) →ₗ[ℝ] Euc n)
    (ι : Euc 3 ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + 3))} {z : Euc (n + 3)}
    (hcap : HasCapRadiusBound π K z (Real.arcsin R_const))
    {L : Finset (Euc 3)} (hLne : L.Nonempty) (hLunit : ∀ d ∈ L, ‖d‖ = 1)
    {γ : ℝ} (hγ : R_const < γ) (hγle : γ ≤ centeredInradius L) :
    ∃ d ∈ L, ∀ u ∈ restrictedNormals π K z,
      inner ℝ u (ι d) ≤ -Real.cos (Real.arccos γ + Real.arcsin R_const) := by
  have hβ0 : 0 ≤ Real.arcsin R_const := Real.arcsin_nonneg.mpr R_const_pos'.le
  have hβlt : Real.arcsin R_const < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr R_const_lt_one'
  have hsin : Real.sin (Real.arcsin R_const) = R_const :=
    Real.sin_arcsin (by linarith [R_const_pos']) R_const_lt_one'.le
  exact cap_margin_test π ι hβ0 hβlt hcap hLne hLunit (by rw [hsin]; exact hγ) hγle

private lemma householder_unit_to_unit (u v : Euc 3) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ U : Euc 3 ≃ₗᵢ[ℝ] Euc 3, U u = v := by
  by_cases huv : u = v
  · exact ⟨LinearIsometryEquiv.refl ℝ (Euc 3), huv⟩
  let w : Euc 3 := u - v
  have hw_ne : w ≠ 0 := sub_ne_zero.mpr huv
  have hnw2_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
  let reflLM : Euc 3 →ₗ[ℝ] Euc 3 :=
    { toFun := fun x => x - (2 * inner ℝ w x / ‖w‖ ^ 2) • w
      map_add' := fun x y => by
        rw [inner_add_right]
        have : 2 * (inner ℝ w x + inner ℝ w y) / ‖w‖ ^ 2 =
            2 * inner ℝ w x / ‖w‖ ^ 2 + 2 * inner ℝ w y / ‖w‖ ^ 2 := by ring
        rw [this, add_smul]; abel
      map_smul' := fun c x => by
        rw [inner_smul_right, RingHom.id_apply]
        have : 2 * (c * inner ℝ w x) / ‖w‖ ^ 2 = c * (2 * inner ℝ w x / ‖w‖ ^ 2) := by ring
        rw [this, mul_smul, ← smul_sub] }
  have hnorm : ∀ x : Euc 3, ‖reflLM x‖ = ‖x‖ := by
    intro x
    have hsq : ‖reflLM x‖ ^ 2 = ‖x‖ ^ 2 := by
      dsimp [reflLM]
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right, real_inner_comm x w]
      field_simp [hnw2_pos.ne']
      ring
    nlinarith [norm_nonneg (reflLM x), norm_nonneg x]
  have hinv : ∀ x : Euc 3, reflLM (reflLM x) = x := by
    intro x
    dsimp [reflLM]
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hcoef : 2 * (inner ℝ w x - 2 * inner ℝ w x / ‖w‖ ^ 2 * ‖w‖ ^ 2) / ‖w‖ ^ 2 =
        -(2 * inner ℝ w x / ‖w‖ ^ 2) := by
      field_simp [hnw2_pos.ne']; ring
    rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]
  let U : Euc 3 ≃ₗᵢ[ℝ] Euc 3 :=
    { toLinearEquiv := LinearEquiv.ofLinear reflLM reflLM (LinearMap.ext hinv) (LinearMap.ext hinv)
      norm_map' := hnorm }
  refine ⟨U, ?_⟩
  change u - (2 * inner ℝ w u / ‖w‖ ^ 2) • w = v
  have hcoef : 2 * inner ℝ w u / ‖w‖ ^ 2 = 1 := by
    have h1 : ‖w‖ ^ 2 = 2 - 2 * inner ℝ u v := by
      dsimp [w]
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm v u, hu, hv]
      ring
    have h2 : inner ℝ w u = 1 - inner ℝ u v := by
      dsimp [w]
      rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm v u, hu]
      ring
    rw [div_eq_iff hnw2_pos.ne', h1, h2]; ring
  rw [hcoef, one_smul]; dsimp [w]; abel

private lemma centeredInradius_image_isometry (U : Euc 3 ≃ₗᵢ[ℝ] Euc 3) (L : Finset (Euc 3)) :
    centeredInradius (L.image U) = centeredInradius L := by
  by_cases hne : L.Nonempty
  · apply le_antisymm
    · apply le_centeredInradius_of_forall (by decide) hne
      intro y hy
      obtain ⟨w, hw, hge⟩ := exists_mem_ge_centeredInradius (hne.image U)
        (show ‖U y‖ = 1 by rw [U.norm_map, hy])
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      exact ⟨u, hu, by rwa [U.inner_map_map] at hge⟩
    · apply le_centeredInradius_of_forall (by decide) (hne.image U)
      intro y hy
      obtain ⟨u, hu, hge⟩ := exists_mem_ge_centeredInradius hne
        (show ‖U.symm y‖ = 1 by rw [U.symm.norm_map, hy])
      refine ⟨U u, Finset.mem_image_of_mem U hu, ?_⟩
      have heq : inner ℝ y (U u) = inner ℝ (U.symm y) u := by
        have := U.symm.inner_map_map y (U u); simpa using this.symm
      rwa [heq]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.image_empty]

private lemma isPolarCovering_image_isometry (U : Euc 3 ≃ₗᵢ[ℝ] Euc 3) {D : Finset (Euc 3)}
    (hD : IsPolarCovering D) : IsPolarCovering (D.image U) := by
  intro n hn
  obtain ⟨d, hd, hgt⟩ := hD (U.symm n) (by rw [U.symm.norm_map, hn])
  refine ⟨U d, Finset.mem_image_of_mem U hd, ?_⟩
  have heq : inner ℝ (U d) n = inner ℝ d (U.symm n) := by
    have := U.symm.inner_map_map (U d) n; simpa using this.symm
  rwa [heq]

private lemma affineEquiv_sum_smul {d : ℕ} {ι : Type*} [Fintype ι]
    (e : Euc d ≃ᵃ[ℝ] Euc d) (w : ι → ℝ) (hw : ∑ i, w i = 1) (f : ι → Euc d) :
    ∑ i, w i • e (f i) = e (∑ i, w i • f i) := by
  have he : ∀ x : Euc d, e x = e.linear x + e 0 := fun x => by
    simpa [vadd_eq_add] using e.map_vadd' (0 : Euc d) x
  have h0 : ∑ i, w i • e 0 = e 0 := by rw [← Finset.sum_smul, hw, one_smul]
  rw [he (∑ i, w i • f i), map_sum, ← h0, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [he (f i), smul_add, map_smul]

private lemma formsDualBasis3 {f : Fin 3 → (Euc 3 →ₗ[ℝ] ℝ)} (hf : LinearIndependent ℝ f) :
    ∃ a : Fin 3 → Euc 3, ∀ i j : Fin 3, f i (a j) = if i = j then 1 else 0 := by
  obtain ⟨a, _, _, _, hfa, _⟩ := exists_dual_gram_schmidt f hf
  exact ⟨a, hfa⟩

/-! ### Section 6: Full-fiber non-rigid saving (`full_nonrigid_lists` and `all_full_bound`) -/

private def RigidFibers {n : ℕ} (π : Euc (n + 3) →ₗ[ℝ] Euc n)
    (K : Set (Euc (n + 3))) : Prop :=
  ∃ ι : Euc 3 ≃ₗᵢ[ℝ] LinearMap.ker π,
    (∀ p ∈ vertSet (π '' K), IsBoxFiber π ι K p) ∧
    ∀ p ∈ vertSet (π '' K), ∀ x ∈ vertSet (fiber π K p),
      ∀ y ∈ vertSet (fiber π K p), x ≠ y → ¬ AreCompatible K x y

private lemma full_nonrigid_lists {n : ℕ} (hn : 1 ≤ n)
    (π : Euc (n + 3) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
    {K : Set (Euc (n + 3))} (hK : IsConvexBody K)
    (hB_body : IsConvexBody (π '' K)) (hB_poly : IsPolytope (π '' K))
    (hfull : ∀ p ∈ vertSet (π '' K), HasFullFiber π K p)
    (hort : ∀ p ∈ vertSet (π '' K), HasFullFiber π K p →
      HasFiberOrthantTransversal π K p)
    (hnrig : ¬ RigidFibers π K) :
    ∃ (ι : Euc 3 ≃ₗᵢ[ℝ] LinearMap.ker π)
      (L : Euc n → Finset (Euc 3)) (W : Euc n → Finset (Euc (n + 3))),
      (∀ p ∈ vertSet (π '' K), ∀ d ∈ L p, ‖d‖ = 1) ∧
      (∀ p ∈ vertSet (π '' K), ∀ z ∈ fiber π K p,
        (∃ w ∈ W p, Illuminates K w z) ∨
        (∃ d ∈ L p, RelIlluminates (fiber π K p) (ι d) z)) ∧
      (∀ p q : vertSet (π '' K), (polytopeGraph (π '' K)).Adj p q →
        (L p.1 ∪ L q.1).Nonempty) ∧
      (∀ p q : vertSet (π '' K), (polytopeGraph (π '' K)).Adj p q →
        R_const < centeredInradius (L p.1 ∪ L q.1)) ∧
      (∀ p ∈ vertSet (π '' K), (L p).card + (W p).card ≤ 8) ∧
      (∃ p ∈ vertSet (π '' K), (L p).card + (W p).card < 8) := by
  obtain ⟨ι⟩ := ker_isometry_3 π hπ
  have htr_ex : ∀ p : vertSet (π '' K),
      ∃ f : Fin 3 → (Euc 3 →ₗ[ℝ] ℝ), HasFiberOrthantTransversalWith π K p.1 ι f :=
    fun p => transport_orthantTransversal π ι (hort p.1 p.2 (hfull p.1 p.2))
  choose fVert hfVert using htr_ex
  -- Build a single special vertex `p₀` with `(D₀, W₀)` satisfying `D₀.card + W₀.card ≤ 7`,
  -- `IsPolarCovering D₀`, and covering `fiber π K p₀`.
  have hspecial : ∃ (p₀ : vertSet (π '' K)) (D₀ : Finset (Euc 3)) (W₀ : Finset (Euc (n + 3))),
      D₀.card + W₀.card ≤ 7 ∧
      D₀.Nonempty ∧
      (∀ d ∈ D₀, ‖d‖ = 1) ∧
      IsPolarCovering D₀ ∧
      (∀ z ∈ fiber π K p₀.1,
        (∃ w ∈ W₀, Illuminates K w z) ∨
        (∃ d ∈ D₀, RelIlluminates (fiber π K p₀.1) (ι d) z)) := by
    by_cases hall_box : ∀ p ∈ vertSet (π '' K), IsBoxFiber π ι K p
    · -- Case 2: All fibers are boxes, so some fiber `p₀` has two compatible vertices!
      have hex_comp : ∃ p₀ ∈ vertSet (π '' K), ∃ x ∈ vertSet (fiber π K p₀),
          ∃ y ∈ vertSet (fiber π K p₀), x ≠ y ∧ AreCompatible K x y := by
        by_contra hno
        push Not at hno
        exact hnrig ⟨ι, hall_box, hno⟩
      obtain ⟨p₀, hp₀, hcomp⟩ := hex_comp
      obtain ⟨z₀, e, hz₀, he_img, b₁, b₂, hdist1, hcompat⟩ :=
        parallelotope_fiber_adjacent_compatible hn (by decide : 1 ≤ 3) π hπ ι hK
          (hall_box p₀ hp₀) hcomp
      obtain ⟨w₀, hw₀_1, hw₀_2⟩ := hcompat
      let f_box : Fin 3 → (Euc 3 →ₗ[ℝ] ℝ) :=
        fun i => (EuclideanSpace.proj i).toLinearMap.comp e.linear.symm.toLinearMap
      have hf_box : LinearIndependent ℝ f_box := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        intro i
        have := congrArg (fun φ : Euc 3 →ₗ[ℝ] ℝ => φ (e.linear (WithLp.toLp 2 (Pi.single i (1 : ℝ))))) hg
        simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
          LinearMap.zero_apply, f_box, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.symm_apply_apply] at this
        have hsum : ∑ j : Fin 3, g j * (EuclideanSpace.proj j (WithLp.toLp 2 (Pi.single i (1 : ℝ)))) = g i := by
          rw [Finset.sum_eq_single i]
          · change g i * (WithLp.toLp 2 (Pi.single i (1 : ℝ)) : Euc 3) i = g i; simp
          · intro j _ hji
            change g j * (WithLp.toLp 2 (Pi.single i (1 : ℝ)) : Euc 3) j = 0
            simp [Pi.single_eq_of_ne hji]
          · intro h; exact absurd (Finset.mem_univ i) h
        exact hsum.symm.trans this
      let flip : (Fin 3 → Bool) → (Fin 3 → Bool) := fun b i => !(b i)
      let S_free : Finset (Fin 3 → Bool) := (Finset.univ.erase (flip b₁)).erase (flip b₂)
      have hS_free_half : ∀ σ : Fin 3 → Bool, σ ∈ S_free ∨ flip σ ∈ S_free := by
        intro σ
        by_contra hneither
        push Not at hneither
        have h1 : σ = flip b₁ ∨ σ = flip b₂ := by
          by_contra hc; push Not at hc
          exact hneither.1 (Finset.mem_erase.mpr ⟨hc.2, Finset.mem_erase.mpr ⟨hc.1, Finset.mem_univ _⟩⟩)
        have h2 : flip σ = flip b₁ ∨ flip σ = flip b₂ := by
          by_contra hc; push Not at hc
          exact hneither.2 (Finset.mem_erase.mpr ⟨hc.2, Finset.mem_erase.mpr ⟨hc.1, Finset.mem_univ _⟩⟩)
        have hne_flip : ∀ τ : Fin 3 → Bool, flip τ ≠ τ := fun τ heq => by
          have := congrFun heq 0; cases h : τ 0 <;> simp [flip, h] at this
        have hflip_inv : ∀ τ : Fin 3 → Bool, flip (flip τ) = τ := fun τ => by
          ext i; simp [flip]
        have hb12 : b₂ = flip b₁ := by
          rcases h1 with rfl | rfl <;> rcases h2 with h2' | h2'
          · exact absurd h2' (hne_flip _)
          · ext i; have := congrFun h2' i; simp only [flip] at this ⊢
            cases h1' : b₁ i <;> cases h2'' : b₂ i <;> simp_all
          · ext i; have := congrFun h2' i; simp only [flip] at this ⊢
            cases h1' : b₁ i <;> cases h2'' : b₂ i <;> simp_all
          · exact absurd h2' (hne_flip _)
        have hcard3 : (Finset.univ.filter fun i : Fin 3 => b₁ i ≠ b₂ i).card = 3 := by
          have hall : Finset.univ.filter (fun i : Fin 3 => b₁ i ≠ b₂ i) = Finset.univ := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, hb12, flip]
            cases b₁ i <;> decide
          rw [hall]; simp
        omega
      obtain ⟨σ₀, σ₁, σ₂, d₀, d₁, d₂, hσ₀S, hσ₁S, hσ₂S, h01, h02, h12,
        hd0_u, hd0_o, hd1_u, hd1_o, hd2_u, hd2_o, hpol3⟩ :=
        exists_polar_triple_in_free_orthants f_box hf_box S_free hS_free_half
      -- For every remaining `σ ∈ S_free`, pick a unit vector in `openOrthant f_box σ`.
      obtain ⟨eDual, heDual⟩ := formsDualBasis3 hf_box
      have hpick : ∀ σ : Fin 3 → Bool, ∃ d : Euc 3, ‖d‖ = 1 ∧ d ∈ openOrthant f_box σ := by
        intro σ
        let w : Euc 3 := ∑ i : Fin 3, signVal (σ i) • eDual i
        have hfw : ∀ i : Fin 3, f_box i w = signVal (σ i) := fun i => by
          simp only [w, map_sum, map_smul, smul_eq_mul, heDual]
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [hji.symm]
          · intro h; exact absurd (Finset.mem_univ i) h
        have hw_ne : w ≠ 0 := fun h0 => by
          have h := hfw 0; rw [h0, map_zero] at h; cases h' : σ 0 <;> simp [signVal, h'] at h
        have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
        refine ⟨‖w‖⁻¹ • w, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw_pos.ne'],
          fun i => ?_⟩
        rw [map_smul, smul_eq_mul, hfw i]
        have hsq : signVal (σ i) * signVal (σ i) = 1 := by cases σ i <;> simp [signVal]
        nlinarith [inv_pos.mpr hw_pos]
      choose d_arb hd_arb_u hd_arb_o using hpick
      let dMap : (Fin 3 → Bool) → Euc 3 := fun σ =>
        if σ = σ₀ then d₀ else if σ = σ₁ then d₁ else if σ = σ₂ then d₂ else d_arb σ
      have hdMap_u : ∀ σ, ‖dMap σ‖ = 1 := fun σ => by
        dsimp only [dMap]
        split_ifs
        · exact hd0_u
        · exact hd1_u
        · exact hd2_u
        · exact hd_arb_u σ
      have hdMap_o : ∀ σ, dMap σ ∈ openOrthant f_box σ := fun σ => by
        dsimp only [dMap]
        split_ifs with h1' h2' h3'
        · rwa [h1']
        · rwa [h2']
        · rwa [h3']
        · exact hd_arb_o σ
      let D₀ : Finset (Euc 3) := S_free.image dMap
      have hD₀_card : D₀.card ≤ 6 := by
        have hSf_card : S_free.card ≤ 6 := by
          have hb_ne : flip b₁ ≠ flip b₂ := by
            intro h
            have heq : b₁ = b₂ := by ext i; have := congrFun h i; simp [flip] at this; exact this
            have h0 : (Finset.univ.filter fun i : Fin 3 => b₁ i ≠ b₂ i).card = 0 := by simp [heq]
            omega
          have h1 : (Finset.univ.erase (flip b₁)).card = 7 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
            decide
          have h2 : flip b₂ ∈ Finset.univ.erase (flip b₁) :=
            Finset.mem_erase.mpr ⟨hb_ne.symm, Finset.mem_univ _⟩
          dsimp [S_free]
          rw [Finset.card_erase_of_mem h2, h1]
        exact Finset.card_image_le.trans hSf_card
      have hD₀_pol : IsPolarCovering D₀ := by
        intro u hu
        obtain ⟨d, hd, hgt⟩ := hpol3 u hu
        refine ⟨d, ?_, hgt⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl | rfl
        · exact Finset.mem_image.mpr ⟨σ₀, hσ₀S, by simp [dMap]⟩
        · exact Finset.mem_image.mpr ⟨σ₁, hσ₁S, by simp [dMap, h01.symm]⟩
        · exact Finset.mem_image.mpr ⟨σ₂, hσ₂S, by simp [dMap, h02.symm, h12.symm]⟩
      have hbody_p₀ : IsConvexBody (ι ⁻¹' fiberInKer π K z₀) := by
        rw [← he_img]; exact (witness_unitCube_isConvexBody 3).1.affine_image e
      refine ⟨⟨p₀, hp₀⟩, D₀, {w₀}, by simp; omega,
        ⟨dMap σ₀, Finset.mem_image_of_mem dMap hσ₀S⟩,
        fun d hd => by obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hd; exact hdMap_u σ,
        hD₀_pol, ?_⟩
      -- Show every `z ∈ fiber π K p₀` is illuminated by `w₀` in `K` or relatively by some `d ∈ D₀`!
      intro z hz
      have hkz : z - z₀ ∈ LinearMap.ker π := by
        rw [LinearMap.mem_ker, map_sub, hz.2, hz₀.2, sub_self]
      let x : Euc 3 := ι.symm ⟨z - z₀, hkz⟩
      have hx_mem : x ∈ ι ⁻¹' fiberInKer π K z₀ := by
        change z₀ + (ι x).1 ∈ K; simp [x, hz.1]
      have hy_cube : e.symm x ∈ unitCube 3 := by
        rw [← he_img] at hx_mem
        obtain ⟨y, hy, hyx⟩ := hx_mem
        rwa [← hyx, AffineEquiv.symm_apply_apply]
      -- Express `e.symm x ∈ unitCube 3` as a convex combination of `cubeCorner b` (`b : Fin 3 → Bool`)!
      let wB : (Fin 3 → Bool) → ℝ := fun b =>
        ∏ i : Fin 3, if b i then (e.symm x) i else 1 - (e.symm x) i
      have hwB_nn : ∀ b, 0 ≤ wB b := fun b =>
        Finset.prod_nonneg fun i _ => by
          have hi := hy_cube i
          split_ifs <;> linarith [hi.1, hi.2]
      have hwB_sum : ∑ b : Fin 3 → Bool, wB b = 1 := by
        have hfact : ∀ (s : Fin 3 → ℝ),
            (∑ b : Fin 3 → Bool, ∏ i : Fin 3, if b i then s i else 1 - s i) =
            ∏ i : Fin 3, (s i + (1 - s i)) := by
          intro s
          have h1 : ∏ i : Fin 3, (s i + (1 - s i)) =
              (s 0 + (1 - s 0)) * (s 1 + (1 - s 1)) * (s 2 + (1 - s 2)) := by
            rw [Fin.prod_univ_three]
          have h2 : ∑ b : Fin 3 → Bool, ∏ i : Fin 3, (if b i then s i else 1 - s i) =
              ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
                (if b0 then s 0 else 1 - s 0) * (if b1 then s 1 else 1 - s 1) *
                (if b2 then s 2 else 1 - s 2) := by
            let eq3 : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
              { toFun := fun b => (b 0, b 1, b 2)
                invFun := fun t => ![t.1, t.2.1, t.2.2]
                left_inv := fun b => by ext i; fin_cases i <;> rfl
                right_inv := fun ⟨a, b, c⟩ => rfl }
            rw [Fintype.sum_equiv eq3 _ (fun t =>
              (if t.1 then s 0 else 1 - s 0) * (if t.2.1 then s 1 else 1 - s 1) *
              (if t.2.2 then s 2 else 1 - s 2))]
            · simp only [Fintype.sum_prod_type]
            · intro b; rw [Fin.prod_univ_three]; dsimp [eq3]
          rw [h1, h2]; simp [Fintype.sum_bool]; ring
        rw [hfact]; simp
      have hcomb_cube : ∑ b : Fin 3 → Bool, wB b • cubeCorner b = e.symm x := by
        ext i
        simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        -- Coordinate `i` of `∑ wB b * cubeCorner b i` equals `(e.symm x) i`!
        let s : Fin 3 → ℝ := fun j => (e.symm x) j
        let eq3 : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
          { toFun := fun b => (b 0, b 1, b 2)
            invFun := fun t => ![t.1, t.2.1, t.2.2]
            left_inv := fun b => by ext j; fin_cases j <;> rfl
            right_inv := fun ⟨a, b, c⟩ => rfl }
        have hstep : ∑ b : Fin 3 → Bool, wB b * cubeCorner b i =
            ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
              ((if b0 then s 0 else 1 - s 0) * (if b1 then s 1 else 1 - s 1) *
              (if b2 then s 2 else 1 - s 2)) *
              cubeCorner ![b0, b1, b2] i := by
          rw [Fintype.sum_equiv eq3 _ (fun t =>
            ((if t.1 then s 0 else 1 - s 0) * (if t.2.1 then s 1 else 1 - s 1) *
            (if t.2.2 then s 2 else 1 - s 2)) * cubeCorner ![t.1, t.2.1, t.2.2] i)]
          · simp only [Fintype.sum_prod_type]
          · intro b
            have hb : ![b 0, b 1, b 2] = b := by ext j; fin_cases j <;> rfl
            dsimp only [eq3, wB, s]
            rw [Fin.prod_univ_three]
            exact congrArg (fun c : Fin 3 → Bool =>
              ((if b 0 = true then (e.symm x) 0 else 1 - (e.symm x) 0) *
                (if b 1 = true then (e.symm x) 1 else 1 - (e.symm x) 1) *
                (if b 2 = true then (e.symm x) 2 else 1 - (e.symm x) 2)) *
              (cubeCorner c).ofLp i) hb.symm
        rw [hstep]
        fin_cases i <;> simp [Fintype.sum_bool, cubeCorner, s] <;> ring
      have hcomb_x : ∑ b : Fin 3 → Bool, wB b • e (cubeCorner b) = x := by
        rw [affineEquiv_sum_smul e wB hwB_sum cubeCorner, hcomb_cube]
        exact e.apply_symm_apply x
      have hcomb_z : ∑ b : Fin 3 → Bool, wB b • (z₀ + (ι (e (cubeCorner b))).1) = z := by
        have h1 : z₀ + (ι x).1 = z := by simp [x]
        have h2 : (ι x).1 = ∑ b : Fin 3 → Bool, wB b • (ι (e (cubeCorner b))).1 := by
          rw [← hcomb_x]
          change ((LinearMap.ker π).subtype.comp ι.toLinearMap) (∑ b : Fin 3 → Bool, wB b • e (cubeCorner b)) = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [map_smul]; rfl
        have hsum_z0 : ∑ b : Fin 3 → Bool, wB b • z₀ = z₀ := by
          rw [← Finset.sum_smul, hwB_sum, one_smul]
        calc ∑ b : Fin 3 → Bool, wB b • (z₀ + (ι (e (cubeCorner b))).1)
            = ∑ b : Fin 3 → Bool, (wB b • z₀ + wB b • (ι (e (cubeCorner b))).1) :=
              Finset.sum_congr rfl fun b _ => smul_add _ _ _
          _ = (∑ b : Fin 3 → Bool, wB b • z₀) + ∑ b : Fin 3 → Bool, wB b • (ι (e (cubeCorner b))).1 :=
              Finset.sum_add_distrib
          _ = z₀ + (ι x).1 := by rw [hsum_z0, ← h2]
          _ = z := h1
      by_cases hw1 : 0 < wB b₁ ∨ 0 < wB b₂
      · left
        refine ⟨w₀, Finset.mem_singleton_self w₀, ?_⟩
        rw [← hcomb_z]
        rcases hw1 with hpos | hpos
        · exact illuminates_convexComb hK.convex hwB_nn hwB_sum
            (fun b => by
              have hmem : e (cubeCorner b) ∈ ι ⁻¹' fiberInKer π K z₀ := by
                rw [← he_img]; exact Set.mem_image_of_mem e (cubeCorner_mem_unitCube b)
              exact hmem) hpos hw₀_1
        · exact illuminates_convexComb hK.convex hwB_nn hwB_sum
            (fun b => by
              have hmem : e (cubeCorner b) ∈ ι ⁻¹' fiberInKer π K z₀ := by
                rw [← he_img]; exact Set.mem_image_of_mem e (cubeCorner_mem_unitCube b)
              exact hmem) hpos hw₀_2
      · push Not at hw1
        have hex_pos : ∃ b : Fin 3 → Bool, b ≠ b₁ ∧ b ≠ b₂ ∧ 0 < wB b := by
          by_contra hno; push Not at hno
          have h0 : ∀ b : Fin 3 → Bool, wB b = 0 := fun b => by
            by_cases hb1 : b = b₁
            · subst hb1; linarith [hwB_nn b, hw1.1]
            · by_cases hb2 : b = b₂
              · subst hb2; linarith [hwB_nn b, hw1.2]
              · linarith [hwB_nn b, hno b hb1 hb2]
          have : ∑ b : Fin 3 → Bool, wB b = 0 := Finset.sum_eq_zero fun b _ => h0 b
          linarith
        obtain ⟨b, hb1, hb2, hwb_pos⟩ := hex_pos
        have hflip_mem : flip b ∈ S_free := by
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
          · intro h; apply hb2; ext i; have := congrFun h i; simp [flip] at this; exact this
          · intro h; apply hb1; ext i; have := congrFun h i; simp [flip] at this; exact this
        right
        refine ⟨dMap (flip b), Finset.mem_image_of_mem dMap hflip_mem, ?_⟩
        apply relIlluminates_of_illuminates_fiberInKer π ι hz₀ hz hbody_p₀
        -- Show `dMap (flip b)` illuminates `e (cubeCorner b)` in `e '' unitCube 3`, hence `x`!
        have hcorner_ill : Illuminates (ι ⁻¹' fiberInKer π K z₀) (dMap (flip b)) (e (cubeCorner b)) := by
          let v : Euc 3 := e.linear.symm (dMap (flip b))
          have hv_sign : ∀ i : Fin 3, 0 < signVal (!(b i)) * v i := hdMap_o (flip b)
          have hnorm_pos : 0 < ‖v‖ + 1 := by positivity
          let t : ℝ := 1 / (2 * (‖v‖ + 1))
          have ht_pos : 0 < t := by positivity
          have hne_d : dMap (flip b) ≠ 0 := by
            intro h0; have := hdMap_u (flip b); rw [h0, norm_zero] at this; norm_num at this
          refine ⟨hne_d, t, ht_pos, ?_⟩
          rw [← he_img]
          change e (cubeCorner b) + t • dMap (flip b) ∈ interior (⇑(affineEquivHomeo e) '' unitCube 3)
          rw [← (affineEquivHomeo e).image_interior]
          refine ⟨cubeCorner b + t • v, ?_, ?_⟩
          · -- Show `cubeCorner b + t • v ∈ interior (unitCube 3)`!
            have hopen_Ioo : IsOpen {y : Euc 3 | ∀ i : Fin 3, y i ∈ Set.Ioo (0 : ℝ) 1} := by
              have : {y : Euc 3 | ∀ i : Fin 3, y i ∈ Set.Ioo (0 : ℝ) 1} =
                  ⋂ i : Fin 3, (fun y : Euc 3 => y i) ⁻¹' Set.Ioo 0 1 := by ext y; simp
              rw [this]
              exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous
            have hsub_cube : {y : Euc 3 | ∀ i : Fin 3, y i ∈ Set.Ioo (0 : ℝ) 1} ⊆ unitCube 3 :=
              fun y hy i => Set.Ioo_subset_Icc_self (hy i)
            refine interior_maximal hsub_cube hopen_Ioo ?_
            intro i
            have hvi_le : |v i| ≤ ‖v‖ := by
              have := PiLp.norm_apply_le v i
              simpa [Real.norm_eq_abs] using this
            have htvi : t * |v i| < 1 / 2 := by
              calc t * |v i| ≤ t * ‖v‖ := mul_le_mul_of_nonneg_left hvi_le ht_pos.le
                _ < t * (‖v‖ + 1) := by nlinarith
                _ = 1 / 2 := by dsimp [t]; field_simp [hnorm_pos.ne']
            have hsign := hv_sign i
            have hbi_eq : (cubeCorner b + t • v) i = cubeCorner b i + t * v i := by simp
            rw [hbi_eq]
            cases hbi : b i
            · simp only [hbi, Bool.not_false, signVal, ↓reduceIte, one_mul] at hsign
              simp only [cubeCorner, hbi, Bool.false_eq_true, ↓reduceIte, zero_add]
              rw [abs_of_pos hsign] at htvi
              exact ⟨mul_pos ht_pos hsign, by linarith⟩
            · simp only [hbi, Bool.not_true, signVal, Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hsign
              simp only [cubeCorner, hbi, ↓reduceIte]
              have hneg : v i < 0 := by linarith
              rw [abs_of_neg hneg] at htvi
              exact ⟨by linarith, by nlinarith⟩
          · change e (cubeCorner b + t • v) = e (cubeCorner b) + t • dMap (flip b)
            have h1 : e (t • v + cubeCorner b) = e.linear (t • v) + e (cubeCorner b) := by
              simpa [vadd_eq_add] using e.map_vadd' (cubeCorner b) (t • v)
            rw [add_comm (cubeCorner b), h1, map_smul, LinearEquiv.apply_symm_apply, add_comm]
        have hx_eq : ι.symm ⟨z - z₀, hkz⟩ = ∑ b' : Fin 3 → Bool, wB b' • e (cubeCorner b') :=
          hcomb_x.symm
        rw [hx_eq]
        exact illuminates_convexComb hbody_p₀.convex hwB_nn hwB_sum
          (fun b' => by rw [← he_img]; exact Set.mem_image_of_mem e (cubeCorner_mem_unitCube b'))
          hwb_pos hcorner_ill
    · -- Case 1: Some vertex `p₀` is NOT a box fiber (`¬ IsBoxFiber π ι K p₀`).
      push Not at hall_box
      obtain ⟨p₀, hp₀, hnotbox_p₀⟩ := hall_box
      obtain ⟨z₀, hz₀, hf_ind, hbody_p₀, htrans_p₀⟩ := hfVert ⟨p₀, hp₀⟩
      let f₀ := fVert ⟨p₀, hp₀⟩
      let F₀ := ι ⁻¹' fiberInKer π K z₀
      obtain ⟨eDual, heDual₀⟩ := formsDualBasis3 hf_ind
      have heDual : ∀ i j : Fin 3, f₀ i (eDual j) = if i = j then 1 else 0 := heDual₀
      have hnot_Icc : ¬ ∃ a b : Fin 3 → ℝ, (∀ i, a i < b i) ∧
          F₀ = {v : Euc 3 | ∀ i, f₀ i v ∈ Set.Icc (a i) (b i)} := by
        rintro ⟨a, b, hab, hF_eq⟩
        apply hnotbox_p₀
        -- Construct affine equiv `Φ` sending `unitCube 3` to `F₀`!
        let L_to : Euc 3 →ₗ[ℝ] Euc 3 :=
          { toFun := fun y => ∑ i : Fin 3, ((b i - a i) * y i) • eDual i
            map_add' := fun x y => by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← add_smul]; congr 1; simp; ring
            map_smul' := fun c x => by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [smul_smul]; congr 1; simp; ring }
        let L_inv : Euc 3 →ₗ[ℝ] Euc 3 :=
          { toFun := fun v => WithLp.toLp 2 (fun i : Fin 3 => (b i - a i)⁻¹ * f₀ i v)
            map_add' := fun u v => by ext i; simp [mul_add]
            map_smul' := fun c u => by ext i; simp; ring }
        have hleft : L_inv.comp L_to = LinearMap.id := by
          ext y i
          change (b i - a i)⁻¹ * f₀ i (∑ j : Fin 3, ((b j - a j) * y j) • eDual j) = y i
          rw [map_sum, Finset.sum_eq_single i]
          · rw [map_smul, smul_eq_mul, heDual i i, if_pos rfl, mul_one]
            have hne : b i - a i ≠ 0 := (sub_pos.mpr (hab i)).ne'
            field_simp [hne]
          · intro j _ hji
            rw [map_smul, smul_eq_mul, heDual i j, if_neg hji.symm, mul_zero]
          · intro h; exact absurd (Finset.mem_univ i) h
        have hright : L_to.comp L_inv = LinearMap.id := by
          have hinj : Function.Injective L_to :=
            Function.LeftInverse.injective (g := L_inv) (fun y => congrArg (fun φ => φ y) hleft)
          have hsurj : Function.Surjective L_to :=
            (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj
          ext v
          obtain ⟨y, rfl⟩ := hsurj v
          have h1 : L_inv (L_to y) = y := congrArg (fun φ => φ y) hleft
          simp [LinearMap.comp_apply, h1]
        let Φ : Euc 3 ≃ᵃ[ℝ] Euc 3 :=
          (LinearEquiv.ofLinear L_to L_inv hright hleft).toAffineEquiv.trans
            (AffineEquiv.vaddConst ℝ (∑ i : Fin 3, a i • eDual i))
        have hΦ_eq : ∀ y : Euc 3,
            Φ y = (∑ j : Fin 3, ((b j - a j) * y j) • eDual j) + ∑ j : Fin 3, a j • eDual j := by
          intro y
          change (L_to y) +ᵥ (∑ j : Fin 3, a j • eDual j) = _
          rw [vadd_eq_add]; rfl
        refine ⟨z₀, hz₀, Φ, ?_⟩
        ext v
        constructor
        · rintro ⟨y, hy, rfl⟩
          change Φ y ∈ F₀
          rw [hF_eq]
          intro i
          rw [hΦ_eq y, map_add, map_sum, map_sum]
          have hs1 : ∑ j : Fin 3, f₀ i (((b j - a j) * y j) • eDual j) = (b i - a i) * y i := by
            rw [Finset.sum_eq_single i]
            · simp [map_smul, smul_eq_mul, heDual]
            · intro j _ hji; simp [map_smul, smul_eq_mul, heDual, hji.symm]
            · intro h; exact absurd (Finset.mem_univ i) h
          have hs2 : ∑ j : Fin 3, f₀ i (a j • eDual j) = a i := by
            rw [Finset.sum_eq_single i]
            · simp [map_smul, smul_eq_mul, heDual]
            · intro j _ hji; simp [map_smul, smul_eq_mul, heDual, hji.symm]
            · intro h; exact absurd (Finset.mem_univ i) h
          rw [hs1, hs2]
          have hyi := hy i
          have hpos : 0 < b i - a i := sub_pos.mpr (hab i)
          exact ⟨by nlinarith [hyi.1], by nlinarith [hyi.2]⟩
        · intro hv
          change v ∈ F₀ at hv
          rw [hF_eq] at hv
          let y : Euc 3 := WithLp.toLp 2 (fun i : Fin 3 => (f₀ i v - a i) / (b i - a i))
          refine ⟨y, fun i => ?_, ?_⟩
          · have hpos : 0 < b i - a i := sub_pos.mpr (hab i)
            exact ⟨div_nonneg (sub_nonneg.mpr (hv i).1) hpos.le,
              (div_le_one hpos).mpr (by linarith [(hv i).2])⟩
          · rw [hΦ_eq y]
            have heq_f : ∀ i : Fin 3,
                f₀ i ((∑ j : Fin 3, ((b j - a j) * y j) • eDual j) + ∑ j : Fin 3, a j • eDual j) = f₀ i v := by
              intro i
              rw [map_add, map_sum, map_sum]
              have hs1 : ∑ j : Fin 3, f₀ i (((b j - a j) * y j) • eDual j) = f₀ i v - a i := by
                rw [Finset.sum_eq_single i]
                · rw [map_smul, smul_eq_mul, heDual i i, if_pos rfl, mul_one]
                  change (b i - a i) * ((f₀ i v - a i) / (b i - a i)) = f₀ i v - a i
                  have hne : b i - a i ≠ 0 := (sub_pos.mpr (hab i)).ne'
                  field_simp [hne]
                · intro j _ hji; simp [map_smul, smul_eq_mul, heDual, hji.symm]
                · intro h; exact absurd (Finset.mem_univ i) h
              have hs2 : ∑ j : Fin 3, f₀ i (a j • eDual j) = a i := by
                rw [Finset.sum_eq_single i]
                · simp [map_smul, smul_eq_mul, heDual]
                · intro j _ hji; simp [map_smul, smul_eq_mul, heDual, hji.symm]
                · intro h; exact absurd (Finset.mem_univ i) h
              rw [hs1, hs2]; ring
            have hLinv_eq : L_inv ((∑ j : Fin 3, ((b j - a j) * y j) • eDual j) + ∑ j : Fin 3, a j • eDual j) = L_inv v := by
              ext i; simp only [L_inv, LinearMap.coe_mk, AddHom.coe_mk]; rw [heq_f i]
            have hLinv_inj : Function.Injective L_inv := by
              intro u₁ u₂ hu
              have := congrArg L_to hu
              have h1 := congrArg (fun φ : Euc 3 →ₗ[ℝ] Euc 3 => φ u₁) hright
              have h2 := congrArg (fun φ : Euc 3 →ₗ[ℝ] Euc 3 => φ u₂) hright
              simpa [LinearMap.comp_apply] using h1.symm.trans (this.trans h2)
            exact hLinv_inj hLinv_eq
      obtain ⟨σ_omit, hsave⟩ := orthant_missing_corner_saving (r := 3) (by decide)
        ⟨hf_ind, hbody_p₀, htrans_p₀⟩ hnot_Icc
      let S_far : Finset (Fin 3 → Bool) :=
        Finset.univ.filter fun σ => 2 ≤ (Finset.univ.filter fun i => σ i ≠ σ_omit i).card
      have hS_far_half : ∀ σ : Fin 3 → Bool, σ ∈ S_far ∨ (fun i => !(σ i)) ∈ S_far := by
        intro σ
        let A := Finset.univ.filter fun i : Fin 3 => σ i ≠ σ_omit i
        let B := Finset.univ.filter fun i : Fin 3 => !(σ i) ≠ σ_omit i
        have hdisj : Disjoint A B := by
          rw [Finset.disjoint_left]
          intro i hiA hiB
          have h1 := (Finset.mem_filter.mp hiA).2
          have h2 := (Finset.mem_filter.mp hiB).2
          cases hσ : σ i <;> cases hso : σ_omit i <;> simp_all
        have hunion : A ∪ B = Finset.univ := by
          ext i; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          cases σ i <;> cases σ_omit i <;> decide
        have hsum : A.card + B.card = 3 := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion]; simp
        by_cases hA : 2 ≤ A.card
        · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩
        · right
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hB_eq : (Finset.univ.filter fun i : Fin 3 => (fun j => !(σ j)) i ≠ σ_omit i) = B := by
            ext i; simp [B]
          rw [hB_eq]; omega
      obtain ⟨τ₀, τ₁, τ₂, d₀, d₁, d₂, hτ₀S, hτ₁S, hτ₂S, h01, h02, h12,
        hd0_u, hd0_o, hd1_u, hd1_o, hd2_u, hd2_o, hpol3⟩ :=
        exists_polar_triple_in_free_orthants f₀ hf_ind S_far hS_far_half
      have hpick : ∀ σ : Fin 3 → Bool, ∃ d : Euc 3, ‖d‖ = 1 ∧ d ∈ openOrthant f₀ σ := by
        intro σ
        let w : Euc 3 := ∑ i : Fin 3, signVal (σ i) • eDual i
        have hfw : ∀ i : Fin 3, f₀ i w = signVal (σ i) := fun i => by
          simp only [w, map_sum, map_smul, smul_eq_mul, heDual]
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [hji.symm]
          · intro h; exact absurd (Finset.mem_univ i) h
        have hw_ne : w ≠ 0 := fun h0 => by
          have h := hfw 0; rw [h0, map_zero] at h; cases h' : σ 0 <;> simp [signVal, h'] at h
        have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
        refine ⟨‖w‖⁻¹ • w, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw_pos.ne'],
          fun i => ?_⟩
        rw [map_smul, smul_eq_mul, hfw i]
        have hsq : signVal (σ i) * signVal (σ i) = 1 := by cases σ i <;> simp [signVal]
        nlinarith [inv_pos.mpr hw_pos]
      choose d_arb hd_arb_u hd_arb_o using hpick
      let L_far : (Fin 3 → Bool) → Euc 3 := fun σ =>
        if σ = τ₀ then d₀ else if σ = τ₁ then d₁ else if σ = τ₂ then d₂ else d_arb σ
      have hL_far : ∀ σ, 2 ≤ (Finset.univ.filter fun i => σ i ≠ σ_omit i).card →
          ‖L_far σ‖ = 1 ∧ L_far σ ∈ openOrthant f₀ σ := by
        intro σ _
        dsimp only [L_far]
        split_ifs with h1' h2' h3'
        · exact ⟨hd0_u, h1' ▸ hd0_o⟩
        · exact ⟨hd1_u, h2' ▸ hd1_o⟩
        · exact ⟨hd2_u, h3' ▸ hd2_o⟩
        · exact ⟨hd_arb_u σ, hd_arb_o σ⟩
      let b_adj : Fin 3 → Euc 3 := fun i =>
        let w : Euc 3 := ∑ j ∈ Finset.univ.erase i, signVal (σ_omit j) • eDual j
        ‖w‖⁻¹ • w
      have hb_adj : ∀ i : Fin 3, ‖b_adj i‖ = 1 ∧ f₀ i (b_adj i) = 0 ∧
          ∀ j, j ≠ i → 0 < signVal (σ_omit j) * f₀ j (b_adj i) := by
        intro i
        let w : Euc 3 := ∑ j ∈ Finset.univ.erase i, signVal (σ_omit j) • eDual j
        have hfw : ∀ k : Fin 3, f₀ k w = if k = i then 0 else signVal (σ_omit k) := fun k => by
          dsimp [w]
          rw [map_sum]
          by_cases hki : k = i
          · subst hki; rw [if_pos rfl]
            exact Finset.sum_eq_zero fun j hj => by
              rw [map_smul, smul_eq_mul, heDual, if_neg (Finset.mem_erase.mp hj).1.symm, mul_zero]
          · rw [if_neg hki, Finset.sum_eq_single k]
            · simp [map_smul, smul_eq_mul, heDual]
            · intro j _ hjk; simp [map_smul, smul_eq_mul, heDual, hjk.symm]
            · intro h; exact absurd (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩) h
        have hex_ne : ∃ k : Fin 3, k ≠ i := by
          fin_cases i
          · exact ⟨1, by decide⟩
          · exact ⟨0, by decide⟩
          · exact ⟨0, by decide⟩
        obtain ⟨k, hki⟩ := hex_ne
        have hw_ne : w ≠ 0 := fun h0 => by
          have h := hfw k; rw [h0, map_zero, if_neg hki] at h
          cases h' : σ_omit k <;> simp [signVal, h'] at h
        have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
        refine ⟨by dsimp [b_adj]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw_pos.ne'],
          by dsimp [b_adj]; rw [map_smul, smul_eq_mul, hfw i, if_pos rfl, mul_zero],
          fun j hji => ?_⟩
        dsimp [b_adj]
        rw [map_smul, smul_eq_mul, hfw j, if_neg hji]
        have hsq : signVal (σ_omit j) * signVal (σ_omit j) = 1 := by cases σ_omit j <;> simp [signVal]
        nlinarith [inv_pos.mpr hw_pos]
      obtain ⟨L₀, hL₀_orth, hL₀_far, _, hL₀_ill⟩ := hsave L_far hL_far b_adj hb_adj 1 one_pos
      let D₀ : Finset (Euc 3) := (Finset.univ.erase σ_omit).image L₀
      have hτ_ne : ∀ τ ∈ S_far, τ ≠ σ_omit := fun τ hτ heq => by
        have h2 := (Finset.mem_filter.mp hτ).2
        simp [heq] at h2
      have hD₀_card : D₀.card ≤ 7 := by
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; decide
      have hD₀_pol : IsPolarCovering D₀ := by
        intro u hu
        obtain ⟨d, hd, hgt⟩ := hpol3 u hu
        refine ⟨d, ?_, hgt⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl | rfl
        · refine Finset.mem_image.mpr ⟨τ₀, Finset.mem_erase.mpr ⟨hτ_ne τ₀ hτ₀S, Finset.mem_univ _⟩, ?_⟩
          rw [hL₀_far τ₀ (Finset.mem_filter.mp hτ₀S).2]; simp [L_far]
        · refine Finset.mem_image.mpr ⟨τ₁, Finset.mem_erase.mpr ⟨hτ_ne τ₁ hτ₁S, Finset.mem_univ _⟩, ?_⟩
          rw [hL₀_far τ₁ (Finset.mem_filter.mp hτ₁S).2]; simp [L_far, h01.symm]
        · refine Finset.mem_image.mpr ⟨τ₂, Finset.mem_erase.mpr ⟨hτ_ne τ₂ hτ₂S, Finset.mem_univ _⟩, ?_⟩
          rw [hL₀_far τ₂ (Finset.mem_filter.mp hτ₂S).2]; simp [L_far, h02.symm, h12.symm]
      refine ⟨⟨p₀, hp₀⟩, D₀, ∅, by simp; exact hD₀_card,
        ⟨L₀ τ₀, Finset.mem_image_of_mem L₀ (Finset.mem_erase.mpr ⟨hτ_ne τ₀ hτ₀S, Finset.mem_univ _⟩)⟩,
        fun d hd => by
          obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hd
          exact (hL₀_orth σ (Finset.mem_erase.mp hσ).1).1,
        hD₀_pol, ?_⟩
      intro z hz
      right
      have hkz : z - z₀ ∈ LinearMap.ker π := by
        rw [LinearMap.mem_ker, map_sub, hz.2, hz₀.2, sub_self]
      let x : Euc 3 := ι.symm ⟨z - z₀, hkz⟩
      have hx_mem : x ∈ F₀ := by change z₀ + (ι x).1 ∈ K; simp [x, hz.1]
      by_cases hx_int : x ∈ interior F₀
      · refine ⟨L₀ τ₀, Finset.mem_image_of_mem L₀ (Finset.mem_erase.mpr ⟨hτ_ne τ₀ hτ₀S, Finset.mem_univ _⟩), ?_⟩
        apply relIlluminates_of_illuminates_fiberInKer π ι hz₀ hz hbody_p₀
        apply illuminates_of_mem_interior _ hx_int
        intro h0
        have h1 := (hL₀_orth τ₀ (hτ_ne τ₀ hτ₀S)).1
        rw [h0, norm_zero] at h1; norm_num at h1
      · have hx_fr : x ∈ frontier F₀ := by rw [hbody_p₀.frontier_eq_sdiff]; exact ⟨hx_mem, hx_int⟩
        obtain ⟨d, hdD, hd_ill⟩ := hL₀_ill x hx_fr
        exact ⟨d, hdD, relIlluminates_of_illuminates_fiberInKer π ι hz₀ hz hbody_p₀ hd_ill⟩
  -- Now run `build_bipyramid_family` on all OTHER vertices `S := Vfin.erase p₀` against `D₀`!
  obtain ⟨p₀, D₀, W₀, hcard0, hD₀_ne, hD₀_unit, hD₀_pol, hcov0⟩ := hspecial
  letI : Fintype (vertSet (π '' K)) := hB_poly.extremePoints_finite.fintype
  let S : Finset (vertSet (π '' K)) := Finset.univ.erase p₀
  have hf_ind_all : ∀ p ∈ S, LinearIndependent ℝ (fVert p) := fun p _ => (hfVert p).choose_spec.2.1
  obtain ⟨L_S, hLS_card, hLS_unit, hLS_tr, hLS_D₀, hLS_pair⟩ :=
    build_bipyramid_family S fVert hf_ind_all (fun _ => D₀) (fun _ _ => hD₀_pol) (fun _ _ => hD₀_unit)
  let L : Euc n → Finset (Euc 3) := fun p =>
    if hp : p ∈ vertSet (π '' K) then
      if (⟨p, hp⟩ : vertSet (π '' K)) = p₀ then D₀ else L_S ⟨p, hp⟩
    else ∅
  let W : Euc n → Finset (Euc (n + 3)) := fun p =>
    if hp : p ∈ vertSet (π '' K) then
      if (⟨p, hp⟩ : vertSet (π '' K)) = p₀ then W₀ else ∅
    else ∅
  refine ⟨ι, L, W, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp d hd
    simp only [L, dif_pos hp] at hd
    split_ifs at hd with h
    · exact hD₀_unit d hd
    · exact hLS_unit ⟨p, hp⟩ (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩) d hd
  · intro p hp z hz
    by_cases h : (⟨p, hp⟩ : vertSet (π '' K)) = p₀
    · have hp_eq : p = p₀.1 := congrArg Subtype.val h
      simp only [L, W, dif_pos hp, if_pos h]
      rw [hp_eq] at hz ⊢
      exact hcov0 z hz
    · right
      simp only [L, dif_pos hp, if_neg h]
      have hpS : (⟨p, hp⟩ : vertSet (π '' K)) ∈ S := Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩
      obtain ⟨Lf, hLf_tr, hLf_eq⟩ := hLS_tr ⟨p, hp⟩ hpS
      obtain ⟨z₀, hz₀, _, hbody, htrans⟩ := hfVert ⟨p, hp⟩
      have hill_set := htrans Lf hLf_tr
      rw [hLf_eq] at hill_set
      have hkz : z - z₀ ∈ LinearMap.ker π := by
        rw [LinearMap.mem_ker, map_sub, hz.2, hz₀.2, sub_self]
      let x : Euc 3 := ι.symm ⟨z - z₀, hkz⟩
      have hx_mem : x ∈ ι ⁻¹' fiberInKer π K z₀ := by change z₀ + (ι x).1 ∈ K; simp [x, hz.1]
      by_cases hx_int : x ∈ interior (ι ⁻¹' fiberInKer π K z₀)
      · have hne : (L_S ⟨p, hp⟩).Nonempty := by
          rw [← hLf_eq]; exact ⟨Lf (fun _ => false), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
        obtain ⟨d, hd⟩ := hne
        refine ⟨d, hd, relIlluminates_of_illuminates_fiberInKer π ι hz₀ hz hbody ?_⟩
        apply illuminates_of_mem_interior _ hx_int
        intro h0; have := hLS_unit ⟨p, hp⟩ hpS d hd; rw [h0, norm_zero] at this; norm_num at this
      · have hx_fr : x ∈ frontier (ι ⁻¹' fiberInKer π K z₀) := by
          rw [hbody.frontier_eq_sdiff]; exact ⟨hx_mem, hx_int⟩
        obtain ⟨d, hd, hd_ill⟩ := hill_set x hx_fr
        exact ⟨d, hd, relIlluminates_of_illuminates_fiberInKer π ι hz₀ hz hbody hd_ill⟩
  · intro p q hpq
    by_cases hp : p = p₀
    · simp only [L, dif_pos p.2, if_pos hp]
      exact hD₀_ne.mono Finset.subset_union_left
    · simp only [L, dif_pos p.2, if_neg hp]
      have hpS : p ∈ S := Finset.mem_erase.mpr ⟨hp, Finset.mem_univ _⟩
      obtain ⟨Lf, _, hLf_eq⟩ := hLS_tr p hpS
      have hne : (L_S p).Nonempty := by
        rw [← hLf_eq]; exact ⟨Lf (fun _ => false), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      exact hne.mono Finset.subset_union_left
  · intro p q hpq
    have hne : p ≠ q := hpq.ne
    simp only [L, dif_pos p.2, dif_pos q.2]
    by_cases hp : p = p₀
    · have hq : q ≠ p₀ := fun h => hne (hp.trans h.symm)
      rw [if_pos hp, if_neg hq, Finset.union_comm]
      exact hLS_D₀ q (Finset.mem_erase.mpr ⟨hq, Finset.mem_univ _⟩)
    · by_cases hq : q = p₀
      · rw [if_neg hp, if_pos hq]
        exact hLS_D₀ p (Finset.mem_erase.mpr ⟨hp, Finset.mem_univ _⟩)
      · rw [if_neg hp, if_neg hq]
        exact hLS_pair p (Finset.mem_erase.mpr ⟨hp, Finset.mem_univ _⟩)
          q (Finset.mem_erase.mpr ⟨hq, Finset.mem_univ _⟩) hne
  · intro p hp
    simp only [L, W, dif_pos hp]
    split_ifs with h
    · omega
    · simp only [Finset.card_empty, add_zero]
      exact hLS_card ⟨p, hp⟩ (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)
  · refine ⟨p₀.1, p₀.2, ?_⟩
    simp only [L, W, dif_pos p₀.2, ↓reduceIte]
    omega

/-! ### Section 7: Lower-rank fiber fixed lights (`lower_rank_fixed_lights`) -/

private lemma convex_interior_nonempty_of_span_eq_top {d : ℕ} {C : Set (Euc d)}
    (hC : Convex ℝ C) (h0 : (0 : Euc d) ∈ C) (hspan : Submodule.span ℝ C = ⊤) :
    (interior C).Nonempty := by
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨0, ?_⟩
    have hCu : C = Set.univ := by ext x; simp [Subsingleton.elim x 0, h0]
    rw [hCu, interior_univ]; trivial
  obtain ⟨s, hs_sub, hs_sp, hs_li⟩ := exists_linearIndependent ℝ C
  have hsp_top : Submodule.span ℝ s = ⊤ := hs_sp.trans hspan
  let B0 : Module.Basis s ℝ (Euc d) :=
    Module.Basis.mk hs_li (by rw [Subtype.range_coe_subtype, Set.setOf_mem_eq]; exact le_of_eq hsp_top.symm)
  have hs_card : Nat.card s = d := by
    have h1 := Module.finrank_eq_nat_card_basis B0
    rw [finrank_euclideanSpace_fin] at h1
    exact h1.symm
  haveI : Finite s := Nat.finite_of_card_ne_zero (by omega)
  haveI : Fintype s := Fintype.ofFinite s
  have hs_fcard : Fintype.card s = d := by rw [← Nat.card_eq_fintype_card]; exact hs_card
  let eI : Fin d ≃ s := (Fintype.equivFinOfCardEq hs_fcard).symm
  let v : Fin d → Euc d := fun i => (eI i).1
  have hv_mem : ∀ i, v i ∈ C := fun i => hs_sub (eI i).2
  have hv_li : LinearIndependent ℝ v := hs_li.comp eI eI.injective
  have hv_sp : Submodule.span ℝ (Set.range v) = ⊤ := by
    have : Set.range v = s := by
      ext x; constructor
      · rintro ⟨i, rfl⟩; exact (eI i).2
      · intro hx; exact ⟨eI.symm ⟨x, hx⟩, by simp [v]⟩
    rw [this, hsp_top]
  let B : Module.Basis (Fin d) ℝ (Euc d) := Module.Basis.mk hv_li (le_of_eq hv_sp.symm)
  let T : Euc d ≃ₗ[ℝ] Euc d :=
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.equiv B (Equiv.refl (Fin d))
  have hT_apply : ∀ x : Euc d, T x = ∑ i : Fin d, x i • v i := by
    intro x
    have hx : x = ∑ i : Fin d, x i • (EuclideanSpace.basisFun (Fin d) ℝ).toBasis i := by
      ext j
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        OrthonormalBasis.coe_toBasis]
      rw [Finset.sum_eq_single j]
      · simp [EuclideanSpace.basisFun_apply]
      · intro i _ hij; simp [EuclideanSpace.basisFun_apply, hij]
      · intro h; exact absurd (Finset.mem_univ j) h
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    have hBi : T ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis i) = v i := by
      change ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.equiv B (Equiv.refl (Fin d)))
        ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis i) = v i
      rw [Module.Basis.equiv_apply]
      simp [B, Module.Basis.mk_apply]
    rw [hBi]
  let U : Set (Euc d) := {x : Euc d | (∀ i : Fin d, 0 < x i) ∧ ∑ i : Fin d, x i < 1}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {x : Euc d | ∀ i : Fin d, 0 < x i} := by
      have : {x : Euc d | ∀ i : Fin d, 0 < x i} =
          ⋂ i : Fin d, (fun x : Euc d => x i) ⁻¹' Set.Ioi 0 := by ext x; simp
      rw [this]
      exact isOpen_iInter_of_finite fun i => isOpen_Ioi.preimage (EuclideanSpace.proj i).continuous
    have h2 : IsOpen {x : Euc d | ∑ i : Fin d, x i < 1} := by
      have hcont : Continuous (fun x : Euc d => ∑ i : Fin d, x i) := by fun_prop
      exact isOpen_lt hcont continuous_const
    exact h1.inter h2
  have hU_ne : U.Nonempty := by
    let x₀ : Euc d := WithLp.toLp 2 (fun _ : Fin d => (1 : ℝ) / ((d : ℝ) + 1))
    refine ⟨x₀, fun i => by dsimp [x₀]; positivity, ?_⟩
    simp only [x₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    rw [mul_one_div, div_lt_one hd_pos]; linarith
  have hTU_sub : T '' U ⊆ C := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hT_apply]
    -- `∑ x i • v i = (1 - ∑ x i) • 0 + ∑ x i • v i` is a convex combination of `{0} ∪ {v i}` in `C`!
    let w : Option (Fin d) → ℝ := fun o =>
      match o with
      | none => 1 - ∑ i : Fin d, x i
      | some i => x i
    let pts : Option (Fin d) → Euc d := fun o =>
      match o with
      | none => 0
      | some i => v i
    have hw_nn : ∀ o, 0 ≤ w o := by
      rintro (_ | i)
      · exact sub_nonneg.mpr hx.2.le
      · exact (hx.1 i).le
    have hw_sum : ∑ o : Option (Fin d), w o = 1 := by
      rw [Fintype.sum_option]; dsimp [w]; ring
    have hpts : ∀ o, pts o ∈ C := by
      rintro (_ | i)
      · exact h0
      · exact hv_mem i
    have hcomb : ∑ o : Option (Fin d), w o • pts o = ∑ i : Fin d, x i • v i := by
      rw [Fintype.sum_option]; simp [w, pts]
    rw [← hcomb]
    exact hC.sum_mem (fun o _ => hw_nn o) hw_sum (fun o _ => hpts o)
  have hTU_open : IsOpen (T '' U) := by
    change IsOpen (⇑(affineEquivHomeo T.toAffineEquiv) '' U)
    exact (affineEquivHomeo T.toAffineEquiv).isOpenMap U hU_open
  obtain ⟨x₀, hx₀⟩ := hU_ne
  exact ⟨T x₀, interior_maximal hTU_sub hTU_open (Set.mem_image_of_mem T hx₀)⟩

private lemma lower_rank_dim_le_two {n : ℕ}
    (π : Euc (n + 3) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
    (ι : Euc 3 ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + 3))} (hK : IsConvexBody K)
    {p : Euc n} (hp : p ∈ π '' K) (hnotfull : ¬ HasFullFiber π K p) :
    Module.finrank ℝ (vectorSpan ℝ (fiber π K p)) ≤ 2 := by
  have hsub : vectorSpan ℝ (fiber π K p) ≤ LinearMap.ker π := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    change π (a - b) = 0
    rw [map_sub, ha.2, hb.2, sub_self]
  have hker_dim : Module.finrank ℝ (LinearMap.ker π) = 3 := by
    rw [← ι.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
  have hle3 : Module.finrank ℝ (vectorSpan ℝ (fiber π K p)) ≤ 3 :=
    (Submodule.finrank_mono hsub).trans hker_dim.le
  by_contra hgt
  have heq3 : Module.finrank ℝ (vectorSpan ℝ (fiber π K p)) = 3 := by omega
  have hveq : vectorSpan ℝ (fiber π K p) = LinearMap.ker π :=
    Submodule.eq_of_le_of_finrank_eq hsub (by rw [heq3, hker_dim])
  obtain ⟨z₀, hz₀K, hz₀π⟩ := hp
  have hz₀ : z₀ ∈ fiber π K p := ⟨hz₀K, hz₀π⟩
  let C : Set (Euc 3) := ι ⁻¹' fiberInKer π K z₀
  have hC_conv : Convex ℝ C := by
    intro a ha b hb s t hs ht hst
    change z₀ + (ι (s • a + t • b)).1 ∈ K
    have hcomb : z₀ + (ι (s • a + t • b)).1 = s • (z₀ + (ι a).1) + t • (z₀ + (ι b).1) := by
      rw [map_add, map_smul, map_smul, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul,
        smul_add, smul_add]
      have hz : s • z₀ + t • z₀ = z₀ := by rw [← add_smul, hst, one_smul]
      calc z₀ + (s • (ι a).1 + t • (ι b).1)
          = (s • z₀ + t • z₀) + (s • (ι a).1 + t • (ι b).1) := by rw [hz]
        _ = (s • z₀ + s • (ι a).1) + (t • z₀ + t • (ι b).1) := by abel
    rw [hcomb]; exact hK.convex ha hb hs ht hst
  have h0C : (0 : Euc 3) ∈ C := by
    change z₀ + (ι 0).1 ∈ K; simpa using hz₀K
  have hspanC : Submodule.span ℝ C = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv_ker : (ι v).1 ∈ vectorSpan ℝ (fiber π K p) := by rw [hveq]; exact (ι v).2
    -- `vectorSpan ℝ (fiber π K p) ≤ Submodule.span ℝ {z - z₀ | z ∈ fiber π K p}`
    have hspan_sub : vectorSpan ℝ (fiber π K p) ≤
        Submodule.span ℝ ((fun w : Euc 3 => (ι w).1) '' C) := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      have ha_k : a - z₀ ∈ LinearMap.ker π := by
        rw [LinearMap.mem_ker, map_sub, ha.2, hz₀π, sub_self]
      have hb_k : b - z₀ ∈ LinearMap.ker π := by
        rw [LinearMap.mem_ker, map_sub, hb.2, hz₀π, sub_self]
      have ha_mem : a - z₀ ∈ (fun w : Euc 3 => (ι w).1) '' C :=
        ⟨ι.symm ⟨a - z₀, ha_k⟩, by change z₀ + (ι (ι.symm ⟨a - z₀, ha_k⟩)).1 ∈ K; simp [ha.1], by simp⟩
      have hb_mem : b - z₀ ∈ (fun w : Euc 3 => (ι w).1) '' C :=
        ⟨ι.symm ⟨b - z₀, hb_k⟩, by change z₀ + (ι (ι.symm ⟨b - z₀, hb_k⟩)).1 ∈ K; simp [hb.1], by simp⟩
      have hdiff : a -ᵥ b = (a - z₀) - (b - z₀) := by rw [vsub_eq_sub]; abel
      change a -ᵥ b ∈ Submodule.span ℝ ((fun w : Euc 3 => (ι w).1) '' C)
      rw [hdiff]
      exact Submodule.sub_mem _ (Submodule.subset_span ha_mem) (Submodule.subset_span hb_mem)
    have h1 := hspan_sub hv_ker
    have hmap := Submodule.map_span ((LinearMap.ker π).subtype.comp ι.toLinearMap) C
    change (ι v).1 ∈ Submodule.span ℝ (((LinearMap.ker π).subtype.comp ι.toLinearMap) '' C) at h1
    rw [← hmap] at h1
    obtain ⟨w, hw, hw_eq⟩ := h1
    have hwv : w = v := ι.injective (Subtype.ext hw_eq)
    rwa [← hwv]
  obtain ⟨x₀, hx₀⟩ := convex_interior_nonempty_of_span_eq_top hC_conv h0C hspanC
  have heq_fib : fiberInKer π K z₀ = ι '' C := by
    ext y
    constructor
    · intro hy
      refine ⟨ι.symm y, ?_, by simp⟩
      change z₀ + (ι (ι.symm y)).1 ∈ K
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact hy
    · rintro ⟨w, hw, rfl⟩; exact hw
  apply hnotfull
  refine ⟨z₀, hz₀, ⟨?_, ?_, ?_⟩⟩
  · intro a ha b hb s t hs ht hst
    change z₀ + (s • a + t • b).1 ∈ K
    have hcomb : z₀ + (s • a + t • b).1 = s • (z₀ + a.1) + t • (z₀ + b.1) := by
      rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, smul_add, smul_add]
      have hz : s • z₀ + t • z₀ = z₀ := by rw [← add_smul, hst, one_smul]
      calc z₀ + (s • a.1 + t • b.1)
          = (s • z₀ + t • z₀) + (s • a.1 + t • b.1) := by rw [hz]
        _ = (s • z₀ + s • a.1) + (t • z₀ + t • b.1) := by abel
    rw [hcomb]; exact hK.convex ha hb hs ht hst
  · rw [heq_fib]
    have hC_comp : IsCompact C := by
      have hC_closed : IsClosed C := by
        have hcont : Continuous (fun w : Euc 3 => z₀ + (ι w).1) :=
          continuous_const.add (continuous_subtype_val.comp ι.continuous)
        exact hK.isCompact.isClosed.preimage hcont
      obtain ⟨R, hR⟩ := hK.isCompact.isBounded.subset_closedBall z₀
      have hC_bdd : Bornology.IsBounded C := by
        refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨R, fun w hw => ?_⟩
        have hmem : dist (z₀ + (ι w).1) z₀ ≤ R := Metric.mem_closedBall.mp (hR hw)
        rw [dist_eq_norm, add_sub_cancel_left] at hmem
        rw [Metric.mem_closedBall, dist_eq_norm, sub_zero, ← ι.norm_map]
        exact hmem
      exact Metric.isCompact_of_isClosed_isBounded hC_closed hC_bdd
    exact hC_comp.image ι.continuous
  · rw [heq_fib]
    change (interior (⇑ι.toHomeomorph '' C)).Nonempty
    rw [← ι.toHomeomorph.image_interior]
    exact ⟨ι x₀, Set.mem_image_of_mem ι.toHomeomorph hx₀⟩

private lemma relIlluminates_of_illuminates_subspace2 {n : ℕ}
    {F : Set (Euc (n + 3))} {z₀ : Euc (n + 3)} (hz₀ : z₀ ∈ F)
    (V : Submodule ℝ (Euc (n + 3))) (hV : V = vectorSpan ℝ F)
    (e2 : Euc 2 ≃ₗᵢ[ℝ] V)
    {C : Set (Euc 2)} (hC_body : IsConvexBody C)
    (hF_eq : F = (fun x : Euc 2 => z₀ + (e2 x).1) '' C)
    {x u : Euc 2} (hill : Illuminates C u x) :
    RelIlluminates F (e2 u).1 (z₀ + (e2 x).1) := by
  rcases hill with ⟨hu_ne, s, hs, hxs⟩
  have heu_ne : (e2 u).1 ≠ 0 := fun h0 =>
    hu_ne (e2.injective (Subtype.ext (by simpa using h0)))
  refine ⟨heu_ne, s, hs, ?_⟩
  have hspan : affineSpan ℝ F = AffineSubspace.mk' z₀ V := by
    apply le_antisymm
    · rw [affineSpan_le]; intro q hq; rw [hV]; exact vsub_mem_vectorSpan ℝ hq hz₀
    · intro q hq
      change q -ᵥ z₀ ∈ V at hq; rw [vsub_eq_sub] at hq
      let v : Euc 2 := e2.symm ⟨q - z₀, hq⟩
      obtain ⟨v₀, hv₀⟩ := hC_body.interior_nonempty
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hv₀
      obtain ⟨r₀, hr₀, hball₀⟩ := hv₀
      have hv₀_fib : z₀ + (e2 v₀).1 ∈ F := by
        rw [hF_eq]; exact ⟨v₀, hball₀ (Metric.mem_ball_self hr₀), rfl⟩
      by_cases hveq : v = v₀
      · have hqv : q = z₀ + (e2 v₀).1 := by
          have : (e2 v).1 = q - z₀ := by simp [v]
          rw [← hveq, this, add_sub_cancel]
        rw [hqv]; exact subset_affineSpan ℝ _ hv₀_fib
      · have hpos : 0 < ‖v - v₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hveq)
        let t : ℝ := r₀ / (2 * ‖v - v₀‖)
        have ht : 0 < t := by positivity
        let w : Euc 2 := v₀ + t • (v - v₀)
        have hw_fib : z₀ + (e2 w).1 ∈ F := by
          rw [hF_eq]
          refine ⟨w, hball₀ ?_, rfl⟩
          rw [Metric.mem_ball, dist_eq_norm]
          simp only [w, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
          have : t * ‖v - v₀‖ = r₀ / 2 := by dsimp [t]; field_simp [hpos.ne']
          linarith
        have hcomb : q = t⁻¹ • ((z₀ + (e2 w).1) -ᵥ (z₀ + (e2 v₀).1)) +ᵥ (z₀ + (e2 v₀).1) := by
          have hv1 : (e2 v).1 = q - z₀ := by simp [v]
          simp only [w, map_add, map_smul, map_sub, Submodule.coe_add, Submodule.coe_smul,
            Submodule.coe_sub, vsub_eq_sub, vadd_eq_add, hv1]
          have hsub : z₀ + ((e2 v₀).1 + t • (q - z₀ - (e2 v₀).1)) - (z₀ + (e2 v₀).1) =
              t • (q - z₀ - (e2 v₀).1) := by abel
          rw [hsub, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]; abel
        rw [hcomb]
        exact AffineSubspace.smul_vsub_vadd_mem (affineSpan ℝ F) t⁻¹
          (subset_affineSpan ℝ _ hw_fib) (subset_affineSpan ℝ _ hv₀_fib)
          (subset_affineSpan ℝ _ hv₀_fib)
  have hzt_eq : z₀ + (e2 x).1 + s • (e2 u).1 = z₀ + (e2 (x + s • u)).1 := by
    rw [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul, add_assoc]
  have hzt_sp : z₀ + (e2 x).1 + s • (e2 u).1 ∈ affineSpan ℝ F := by
    rw [hspan]; change _ -ᵥ z₀ ∈ V; rw [vsub_eq_sub, hzt_eq, add_sub_cancel_left]
    exact (e2 (x + s • u)).2
  refine ⟨⟨z₀ + (e2 x).1 + s • (e2 u).1, hzt_sp⟩, ?_, rfl⟩
  rw [mem_interior_iff_mem_nhds] at hxs ⊢
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp hxs
  rw [nhds_induced]
  refine ⟨Metric.ball (z₀ + (e2 x).1 + s • (e2 u).1) r, Metric.ball_mem_nhds _ hr_pos, ?_⟩
  rintro ⟨q, hq_sp⟩ hq_ball
  change q ∈ F
  have hqV : q - z₀ ∈ V := by rw [hspan] at hq_sp; simpa [vsub_eq_sub] using hq_sp
  let v : Euc 2 := e2.symm ⟨q - z₀, hqV⟩
  have hdist : dist v (x + s • u) < r := by
    have h1 : (e2 (v - (x + s • u))).1 = q - (z₀ + (e2 x).1 + s • (e2 u).1) := by
      rw [map_sub, Submodule.coe_sub, hzt_eq]
      have hv1 : (e2 v).1 = q - z₀ := by simp [v]
      rw [hv1]; abel
    rw [dist_eq_norm, ← e2.norm_map]
    change ‖(e2 (v - (x + s • u))).1‖ < r
    rw [h1]
    exact dist_eq_norm q (z₀ + (e2 x).1 + s • (e2 u).1) ▸ Metric.mem_ball.mp hq_ball
  rw [hF_eq]
  refine ⟨v, hball hdist, ?_⟩
  change z₀ + (e2 v).1 = q
  have hv1 : (e2 v).1 = q - z₀ := by simp [v]
  rw [hv1, add_sub_cancel]

/-- Refined lower-rank fiber illumination: for any vertex `p ∈ vertSet (π '' K)` with
`¬ HasFullFiber π K p`, EITHER `≤ 3` fixed ambient lights illuminate all of `fiber π K p` in `K`,
OR `fiber π K p` is a 2D parallelogram admitting a corner `c₀ ∈ fiber π K p`, a unit kernel
diagonal `u_diag ∈ S²`, and `≤ 3` fixed ambient lights illuminating `fiber π K p \ {c₀}` while
`ι u_diag + λ • (y - c₀)` illuminates `c₀` for every `y ∈ interior K` and every `λ > 0`. -/
private lemma lower_rank_fixed_lights {n : ℕ} (hn : 1 ≤ n)
    (π : Euc (n + 3) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
    (ι : Euc 3 ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + 3))} (hK : IsConvexBody K)
    (hB_body : IsConvexBody (π '' K))
    {p : Euc n} (hp : p ∈ vertSet (π '' K)) (hnotfull : ¬ HasFullFiber π K p) :
    (∃ W : Finset (Euc (n + 3)), W.card ≤ 3 ∧ ∀ z ∈ fiber π K p, ∃ w ∈ W, Illuminates K w z) ∨
    (∃ (c₀ : Euc (n + 3)) (u_diag : Euc 3) (W : Finset (Euc (n + 3))),
      c₀ ∈ fiber π K p ∧ ‖u_diag‖ = 1 ∧ W.card ≤ 3 ∧
      (∀ z ∈ fiber π K p, z ≠ c₀ → ∃ w ∈ W, Illuminates K w z) ∧
      (∀ y ∈ interior K, ∀ lam : ℝ, 0 < lam →
        Illuminates K ((ι u_diag).1 + lam • (y - c₀)) c₀)) := by
  have : Nontrivial (Euc n) := by
    refine ⟨⟨0, WithLp.toLp 2 (Pi.single ⟨0, hn⟩ (1 : ℝ)), fun h => ?_⟩⟩
    have := congrArg (fun v : Euc n => v ⟨0, hn⟩) h; simp at this
  have hdim_le := lower_rank_dim_le_two π hπ ι hK hp.1 hnotfull
  obtain ⟨z₀, hz₀K, hz₀π⟩ := hp.1
  have hz₀ : z₀ ∈ fiber π K p := ⟨hz₀K, hz₀π⟩
  obtain ⟨y₀, hy₀⟩ := hK.interior_nonempty
  have hp_fr : p ∈ frontier (π '' K) := hB_body.extremePoints_subset_frontier hp
  have hill_pt : ∀ z ∈ fiber π K p, Illuminates K (y₀ - z) z := by
    intro z hz
    have hne : y₀ - z ≠ 0 := by
      intro h0
      have hyz : y₀ = z := sub_eq_zero.mp h0
      have hπy : π y₀ ∈ interior (π '' K) := interior_image_of_surjective_linear' π hπ hy₀
      rw [hyz, hz.2] at hπy
      exact hp_fr.2 hπy
    exact ⟨hne, 1, one_pos, by simpa [add_sub_cancel] using hy₀⟩
  set V : Submodule ℝ (Euc (n + 3)) := vectorSpan ℝ (fiber π K p)
  have hF_comp : IsCompact (fiber π K p) :=
    hK.isCompact.inter_right (isClosed_singleton.preimage π.continuous_of_finiteDimensional)
  have hF_conv : Convex ℝ (fiber π K p) := by
    intro a ha b hb s t hs ht hst
    refine ⟨hK.convex ha.1 hb.1 hs ht hst, ?_⟩
    change π (s • a + t • b) = p
    rw [map_add, map_smul, map_smul, ha.2, hb.2, ← add_smul, hst, one_smul]
  -- Case split on `Module.finrank ℝ V ∈ {0, 1, 2}`
  by_cases hdim0 : Module.finrank ℝ V = 0
  · left
    refine ⟨{y₀ - z₀}, by simp, fun z hz => ⟨y₀ - z₀, Finset.mem_singleton_self _, ?_⟩⟩
    have hbot : V = ⊥ := Submodule.finrank_eq_zero.mp hdim0
    have hdiff : z - z₀ ∈ V := vsub_mem_vectorSpan ℝ hz hz₀
    rw [hbot, Submodule.mem_bot] at hdiff
    have hzz : z = z₀ := sub_eq_zero.mp hdiff
    rw [hzz]; exact hill_pt z₀ hz₀
  · by_cases hdim1 : Module.finrank ℝ V = 1
    · left
      let e1 : Euc 1 ≃ₗᵢ[ℝ] V :=
        ((stdOrthonormalBasis ℝ V).reindex (finCongr hdim1)).repr.symm
      let v1 : Euc (n + 3) := (e1 (WithLp.toLp 2 ![1])).1
      have hv1_norm : ‖v1‖ = 1 := by
        have h1 : ‖(WithLp.toLp 2 ![1] : Euc 1)‖ = 1 := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp
        have h2 := e1.norm_map (WithLp.toLp 2 ![1])
        rwa [h1] at h2
      have hcoord : ∀ z ∈ fiber π K p, z - z₀ = inner ℝ v1 (z - z₀) • v1 := by
        intro z hz
        have hmemV : z - z₀ ∈ V := vsub_mem_vectorSpan ℝ hz hz₀
        let c : ℝ := (e1.symm ⟨z - z₀, hmemV⟩) 0
        have heq_vec : e1.symm ⟨z - z₀, hmemV⟩ = c • WithLp.toLp 2 ![1] := by
          ext i; fin_cases i; simp [c]
        have hz_eq : z - z₀ = c • v1 := by
          have := congrArg (fun x => (e1 x).1) heq_vec
          simpa [v1] using this
        rw [hz_eq, inner_smul_right, real_inner_self_eq_norm_sq, hv1_norm, one_pow, mul_one]
      let f1 : Euc (n + 3) → ℝ := fun z => inner ℝ v1 (z - z₀)
      have hf1_cont : Continuous f1 := continuous_const.inner (continuous_id.sub continuous_const)
      obtain ⟨a, haF, ha_min⟩ := hF_comp.exists_isMinOn ⟨z₀, hz₀⟩ hf1_cont.continuousOn
      obtain ⟨b, hbF, hb_max⟩ := hF_comp.exists_isMaxOn ⟨z₀, hz₀⟩ hf1_cont.continuousOn
      refine ⟨{y₀ - a, y₀ - b}, (Finset.card_insert_le _ _).trans (by simp), fun z hz => ?_⟩
      by_cases hab : f1 a = f1 b
      · have hza : z = a := by
          have h1 : f1 z = f1 a := le_antisymm (hab ▸ hb_max hz) (ha_min hz)
          have h2 := hcoord z hz; have h3 := hcoord a haF
          dsimp only [f1] at h1
          rw [h1] at h2
          exact sub_left_inj.mp (h2.trans h3.symm)
        rw [hza]; exact ⟨y₀ - a, Finset.mem_insert_self _ _, hill_pt a haF⟩
      · have hlt : f1 a < f1 b := lt_of_le_of_ne (ha_min hbF) hab
        let t : ℝ := (f1 z - f1 a) / (f1 b - f1 a)
        have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr (ha_min hz)) (sub_pos.mpr hlt).le
        have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right (hb_max hz) _)
        have hz_comb : z = (1 - t) • a + t • b := by
          have h1 : z - z₀ = (1 - t) • (a - z₀) + t • (b - z₀) := by
            rw [hcoord z hz, hcoord a haF, hcoord b hbF, smul_smul, smul_smul, ← add_smul]
            congr 1
            have hne : inner ℝ v1 (b - z₀) - inner ℝ v1 (a - z₀) ≠ 0 := (sub_pos.mpr hlt).ne'
            dsimp only [t, f1]; field_simp [hne]; ring
          rw [smul_sub, smul_sub] at h1
          have h2 : (1 - t) • z₀ + t • z₀ = z₀ := by rw [← add_smul, sub_add_cancel, one_smul]
          have h3 : z = z₀ + ((1 - t) • a + t • b - ((1 - t) • z₀ + t • z₀)) := by
            calc z = z₀ + (z - z₀) := (add_sub_cancel z₀ z).symm
              _ = z₀ + ((1 - t) • a - (1 - t) • z₀ + (t • b - t • z₀)) := by rw [h1]
              _ = z₀ + ((1 - t) • a + t • b - ((1 - t) • z₀ + t • z₀)) := by abel
          rw [h3, h2]; abel
        by_cases ht_pos : 0 < t
        · refine ⟨y₀ - b, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
          rw [hz_comb]
          have hsum := illuminates_convexComb hK.convex
            (w := ![1 - t, t]) (z := ![a, b])
            (fun i => by fin_cases i; exact sub_nonneg.mpr ht1; exact ht0)
            (by simp [Fin.sum_univ_two])
            (fun i => by fin_cases i; exact haF.1; exact hbF.1)
            (i₀ := 1) ht_pos (hill_pt b hbF)
          simpa [Fin.sum_univ_two] using hsum
        · have ht_zero : t = 0 := le_antisymm (not_lt.mp ht_pos) ht0
          rw [hz_comb, ht_zero, sub_zero, one_smul, zero_smul, add_zero]
          exact ⟨y₀ - a, Finset.mem_insert_self _ _, hill_pt a haF⟩
    · -- `Module.finrank ℝ V = 2`!
      have hdim2 : Module.finrank ℝ V = 2 := by omega
      let e2 : Euc 2 ≃ₗᵢ[ℝ] V :=
        ((stdOrthonormalBasis ℝ V).reindex (finCongr hdim2)).repr.symm
      let C : Set (Euc 2) := {x : Euc 2 | z₀ + (e2 x).1 ∈ fiber π K p}
      have hC_conv : Convex ℝ C := by
        intro a ha b hb s t hs ht hst
        change z₀ + (e2 (s • a + t • b)).1 ∈ fiber π K p
        have hcomb : z₀ + (e2 (s • a + t • b)).1 = s • (z₀ + (e2 a).1) + t • (z₀ + (e2 b).1) := by
          rw [map_add, map_smul, map_smul, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul,
            smul_add, smul_add]
          have hz : s • z₀ + t • z₀ = z₀ := by rw [← add_smul, hst, one_smul]
          calc z₀ + (s • (e2 a).1 + t • (e2 b).1)
              = (s • z₀ + t • z₀) + (s • (e2 a).1 + t • (e2 b).1) := by rw [hz]
            _ = (s • z₀ + s • (e2 a).1) + (t • z₀ + t • (e2 b).1) := by abel
        rw [hcomb]; exact hF_conv ha hb hs ht hst
      have h0C : (0 : Euc 2) ∈ C := by change z₀ + (e2 0).1 ∈ fiber π K p; simpa using hz₀
      have hC_comp : IsCompact C := by
        have hclosed : IsClosed C :=
          hF_comp.isClosed.preimage (continuous_const.add (continuous_subtype_val.comp e2.continuous))
        obtain ⟨R, hR⟩ := hF_comp.isBounded.subset_closedBall z₀
        have hbdd : Bornology.IsBounded C := by
          refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨R, fun x hx => ?_⟩
          have hm : dist (z₀ + (e2 x).1) z₀ ≤ R := Metric.mem_closedBall.mp (hR hx)
          rw [dist_eq_norm, add_sub_cancel_left] at hm
          rw [Metric.mem_closedBall, dist_eq_norm, sub_zero, ← e2.norm_map]
          exact hm
        exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd
      have hspanC : Submodule.span ℝ C = ⊤ := by
        rw [eq_top_iff]
        intro v _
        have hvV : (e2 v).1 ∈ V := (e2 v).2
        have hsub : V ≤ Submodule.span ℝ ((fun x : Euc 2 => (e2 x).1) '' C) := by
          change vectorSpan ℝ (fiber π K p) ≤ Submodule.span ℝ ((fun x : Euc 2 => (e2 x).1) '' C)
          rw [vectorSpan_def, Submodule.span_le]
          rintro _ ⟨a, ha, b, hb, rfl⟩
          have haV : a - z₀ ∈ V := vsub_mem_vectorSpan ℝ ha hz₀
          have hbV : b - z₀ ∈ V := vsub_mem_vectorSpan ℝ hb hz₀
          have ha_mem : a - z₀ ∈ (fun x : Euc 2 => (e2 x).1) '' C :=
            ⟨e2.symm ⟨a - z₀, haV⟩, by change z₀ + (e2 (e2.symm ⟨a - z₀, haV⟩)).1 ∈ fiber π K p; simp [ha], by simp⟩
          have hb_mem : b - z₀ ∈ (fun x : Euc 2 => (e2 x).1) '' C :=
            ⟨e2.symm ⟨b - z₀, hbV⟩, by change z₀ + (e2 (e2.symm ⟨b - z₀, hbV⟩)).1 ∈ fiber π K p; simp [hb], by simp⟩
          have hdiff : a -ᵥ b = (a - z₀) - (b - z₀) := by rw [vsub_eq_sub]; abel
          change a -ᵥ b ∈ Submodule.span ℝ ((fun x : Euc 2 => (e2 x).1) '' C)
          rw [hdiff]
          exact Submodule.sub_mem _ (Submodule.subset_span ha_mem) (Submodule.subset_span hb_mem)
        have h1 := hsub hvV
        have hmap := Submodule.map_span (V.subtype.comp e2.toLinearMap) C
        change (e2 v).1 ∈ Submodule.span ℝ ((V.subtype.comp e2.toLinearMap) '' C) at h1
        rw [← hmap] at h1
        obtain ⟨w, hw, hw_eq⟩ := h1
        have hwv : w = v := e2.injective (Subtype.ext hw_eq)
        rwa [← hwv]
      have hC_body : IsConvexBody C :=
        ⟨hC_conv, hC_comp, convex_interior_nonempty_of_span_eq_top hC_conv h0C hspanC⟩
      have hV_le_ker : V ≤ LinearMap.ker π := by
        change vectorSpan ℝ (fiber π K p) ≤ LinearMap.ker π
        rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨a, ha, b, hb, rfl⟩
        change π (a - b) = 0; rw [map_sub, ha.2, hb.2, sub_self]
      have hF_eq_img : fiber π K p = (fun x : Euc 2 => z₀ + (e2 x).1) '' C := by
        ext z
        constructor
        · intro hz
          have hzV : z - z₀ ∈ V := vsub_mem_vectorSpan ℝ hz hz₀
          exact ⟨e2.symm ⟨z - z₀, hzV⟩, by change z₀ + (e2 _).1 ∈ fiber π K p; simp [hz], by simp⟩
        · rintro ⟨x, hx, rfl⟩; exact hx
      by_cases hpar : IsParallelotope C
      · -- 2D parallelogram: drop corner `c₀` and provide diagonal ray `u_diag`!
        right
        obtain ⟨φ, hφ_eq⟩ := hpar
        let c : (Fin 2 → Bool) → Euc (n + 3) := fun b => z₀ + (e2 (φ (cubeCorner b))).1
        have hc_mem : ∀ b, c b ∈ fiber π K p := fun b => by
          change φ (cubeCorner b) ∈ C
          rw [← hφ_eq]; exact Set.mem_image_of_mem φ (cubeCorner_mem_unitCube b)
        let b0 : Fin 2 → Bool := fun _ => false
        let b3 : Fin 2 → Bool := fun _ => true
        let c₀ : Euc (n + 3) := c b0
        let c₃ : Euc (n + 3) := c b3
        have hc_ne : c₃ ≠ c₀ := by
          intro h
          have h1 : (e2 (φ (cubeCorner b3))).1 = (e2 (φ (cubeCorner b0))).1 := add_left_cancel h
          have h2 : cubeCorner b3 = cubeCorner b0 := φ.injective (e2.injective (Subtype.ext h1))
          have h3 := congrArg (fun v : Euc 2 => v 0) h2
          simp [cubeCorner, b0, b3] at h3
        have hdiag_ker : c₃ - c₀ ∈ LinearMap.ker π := by
          rw [LinearMap.mem_ker, map_sub, (hc_mem b3).2, (hc_mem b0).2, sub_self]
        let L_len : ℝ := ‖c₃ - c₀‖
        have hL_pos : 0 < L_len := norm_pos_iff.mpr (sub_ne_zero.mpr hc_ne)
        let u_diag : Euc 3 := ι.symm ⟨L_len⁻¹ • (c₃ - c₀), Submodule.smul_mem _ _ hdiag_ker⟩
        have hu_norm : ‖u_diag‖ = 1 := by
          rw [show ‖u_diag‖ = ‖(⟨L_len⁻¹ • (c₃ - c₀), Submodule.smul_mem _ _ hdiag_ker⟩ : LinearMap.ker π)‖ from
            ι.symm.norm_map _]
          change ‖L_len⁻¹ • (c₃ - c₀)‖ = 1
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL_pos), inv_mul_cancel₀ hL_pos.ne']
        have hu_val : (ι u_diag).1 = L_len⁻¹ • (c₃ - c₀) := by simp [u_diag]
        let W : Finset (Euc (n + 3)) := (Finset.univ.erase b0).image (fun b => y₀ - c b)
        have hW_card : W.card ≤ 3 := by
          refine Finset.card_image_le.trans ?_
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; decide
        refine ⟨c₀, u_diag, W, hc_mem b0, hu_norm, hW_card, ?_, ?_⟩
        · intro z hz hzc0
          rw [hF_eq_img] at hz
          obtain ⟨x, hxC, rfl⟩ := hz
          have hy_cube : φ.symm x ∈ unitCube 2 := by
            rw [← hφ_eq] at hxC; obtain ⟨y, hy, hyx⟩ := hxC
            rwa [← hyx, AffineEquiv.symm_apply_apply]
          let wB : (Fin 2 → Bool) → ℝ := fun b =>
            ∏ i : Fin 2, if b i then (φ.symm x) i else 1 - (φ.symm x) i
          have hwB_nn : ∀ b, 0 ≤ wB b := fun b =>
            Finset.prod_nonneg fun i _ => by
              have hi := hy_cube i; split_ifs <;> linarith [hi.1, hi.2]
          have hwB_sum : ∑ b : Fin 2 → Bool, wB b = 1 := by
            let eq2 : (Fin 2 → Bool) ≃ Bool × Bool :=
              { toFun := fun b => (b 0, b 1)
                invFun := fun t => ![t.1, t.2]
                left_inv := fun b => by ext i; fin_cases i <;> rfl
                right_inv := fun ⟨_, _⟩ => rfl }
            rw [Fintype.sum_equiv eq2 _ (fun t =>
              (if t.1 then (φ.symm x) 0 else 1 - (φ.symm x) 0) *
              (if t.2 then (φ.symm x) 1 else 1 - (φ.symm x) 1))]
            · simp [Fintype.sum_prod_type, Fintype.sum_bool]; ring
            · intro b; dsimp [wB, eq2]; rw [Fin.prod_univ_two]
          have hcomb_cube : ∑ b : Fin 2 → Bool, wB b • cubeCorner b = φ.symm x := by
            ext i
            simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
            let eq2 : (Fin 2 → Bool) ≃ Bool × Bool :=
              { toFun := fun b => (b 0, b 1)
                invFun := fun t => ![t.1, t.2]
                left_inv := fun b => by ext j; fin_cases j <;> rfl
                right_inv := fun ⟨_, _⟩ => rfl }
            rw [Fintype.sum_equiv eq2 _ (fun t =>
              ((if t.1 then (φ.symm x) 0 else 1 - (φ.symm x) 0) *
              (if t.2 then (φ.symm x) 1 else 1 - (φ.symm x) 1)) * cubeCorner ![t.1, t.2] i)]
            · fin_cases i <;> simp [Fintype.sum_prod_type, Fintype.sum_bool, cubeCorner] <;> ring
            · intro b
              have hb : ![b 0, b 1] = b := by ext j; fin_cases j <;> rfl
              dsimp only [eq2, wB]
              rw [Fin.prod_univ_two]
              exact congrArg (fun c : Fin 2 → Bool =>
                ((if b 0 = true then (φ.symm x) 0 else 1 - (φ.symm x) 0) *
                  (if b 1 = true then (φ.symm x) 1 else 1 - (φ.symm x) 1)) *
                (cubeCorner c).ofLp i) hb.symm
          have hcomb_x : ∑ b : Fin 2 → Bool, wB b • φ (cubeCorner b) = x := by
            rw [affineEquiv_sum_smul φ wB hwB_sum cubeCorner, hcomb_cube]
            exact φ.apply_symm_apply x
          have hcomb_z : ∑ b : Fin 2 → Bool, wB b • c b = z₀ + (e2 x).1 := by
            have h2 : (e2 x).1 = ∑ b : Fin 2 → Bool, wB b • (e2 (φ (cubeCorner b))).1 := by
              rw [← hcomb_x]
              change (V.subtype.comp e2.toLinearMap) (∑ b : Fin 2 → Bool, wB b • φ (cubeCorner b)) = _
              rw [map_sum]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [map_smul]; rfl
            have hsum_z0 : ∑ b : Fin 2 → Bool, wB b • z₀ = z₀ := by
              rw [← Finset.sum_smul, hwB_sum, one_smul]
            rw [h2, ← hsum_z0, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun b _ => smul_add _ _ _
          have hex_pos : ∃ b : Fin 2 → Bool, b ≠ b0 ∧ 0 < wB b := by
            by_contra hno; push Not at hno
            have hw0 : ∀ b ≠ b0, wB b = 0 := fun b hb => le_antisymm (hno b hb) (hwB_nn b)
            have hwb0 : wB b0 = 1 := by
              have h1 := hwB_sum
              rw [Finset.sum_eq_single b0 (fun b _ hb => hw0 b hb) (fun h => absurd (Finset.mem_univ b0) h)] at h1
              exact h1
            have hz_eq : z₀ + (e2 x).1 = c₀ := by
              rw [← hcomb_z, Finset.sum_eq_single b0 (fun b _ hb => by rw [hw0 b hb, zero_smul])
                (fun h => absurd (Finset.mem_univ b0) h), hwb0, one_smul]
            exact hzc0 hz_eq
          obtain ⟨b, hb_ne, hwb_pos⟩ := hex_pos
          refine ⟨y₀ - c b, Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hb_ne, Finset.mem_univ _⟩), ?_⟩
          change Illuminates K (y₀ - c b) (z₀ + (e2 x).1)
          rw [← hcomb_z]
          exact illuminates_convexComb hK.convex hwB_nn hwB_sum (fun b' => (hc_mem b').1)
            hwb_pos (hill_pt (c b) (hc_mem b))
        · -- Diagonal ray illuminates `c₀` for EVERY `y ∈ interior K` and EVERY `lam > 0`!
          intro y hy lam hlam
          have hdir_ne : (ι u_diag).1 + lam • (y - c₀) ≠ 0 := by
            intro h0
            have h1 := congrArg π h0
            rw [map_add, LinearMap.mem_ker.mp (ι u_diag).2, zero_add, map_smul, map_sub,
              (hc_mem b0).2, map_zero] at h1
            have h2 : π y - p = 0 := (smul_eq_zero.mp h1).resolve_left hlam.ne'
            have hπy : π y ∈ interior (π '' K) := interior_image_of_surjective_linear' π hπ hy
            rw [sub_eq_zero.mp h2] at hπy
            exact hp_fr.2 hπy
          have hdenom_pos : 0 < 1 + L_len * lam := by positivity
          let t : ℝ := L_len / (1 + L_len * lam)
          have ht_pos : 0 < t := div_pos hL_pos hdenom_pos
          refine ⟨hdir_ne, t, ht_pos, ?_⟩
          have hcomb : c₀ + t • ((ι u_diag).1 + lam • (y - c₀)) =
              (L_len * lam / (1 + L_len * lam)) • y + (1 / (1 + L_len * lam)) • c₃ := by
            rw [hu_val, smul_add, smul_smul, smul_smul, smul_sub, smul_sub]
            have h1 : t * L_len⁻¹ = 1 / (1 + L_len * lam) := by
              dsimp [t]; field_simp [hL_pos.ne', hdenom_pos.ne']
            have h2 : t * lam = L_len * lam / (1 + L_len * lam) := by
              dsimp [t]; field_simp [hdenom_pos.ne']
            rw [h1, h2]
            have h3 : (1 : ℝ) - 1 / (1 + L_len * lam) - L_len * lam / (1 + L_len * lam) = 0 := by
              field_simp [hdenom_pos.ne']; ring
            calc c₀ + ((1 / (1 + L_len * lam)) • c₃ - (1 / (1 + L_len * lam)) • c₀ +
                    ((L_len * lam / (1 + L_len * lam)) • y - (L_len * lam / (1 + L_len * lam)) • c₀))
                = (1 - 1 / (1 + L_len * lam) - L_len * lam / (1 + L_len * lam)) • c₀ +
                    (L_len * lam / (1 + L_len * lam)) • y + (1 / (1 + L_len * lam)) • c₃ := by
                  rw [sub_smul, sub_smul, one_smul]; abel
              _ = (L_len * lam / (1 + L_len * lam)) • y + (1 / (1 + L_len * lam)) • c₃ := by
                  rw [h3, zero_smul, zero_add]
          rw [hcomb]
          have hseg : (L_len * lam / (1 + L_len * lam)) • y + (1 / (1 + L_len * lam)) • c₃ ∈
              openSegment ℝ y c₃ :=
            ⟨L_len * lam / (1 + L_len * lam), 1 / (1 + L_len * lam),
              by positivity, by positivity, by field_simp [hdenom_pos.ne']; ring, rfl⟩
          exact hK.convex.openSegment_interior_closure_subset_interior hy
            (subset_closure (hc_mem b3).1) hseg
      · -- Non-parallelogram 2D fiber: 3 relative lights via `levi_planar_illumination` + `inward_tilt_relative_fiber`!
        left
        obtain ⟨u₁, u₂, u₃, hu₁, hu₂, hu₃, hU3⟩ := (levi_planar_illumination hC_body).2.2 hpar
        let U3 : Finset (Euc 2) := {u₁, u₂, u₃}
        have hU3_card : U3.card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
        have hU3_unit : ∀ u ∈ U3, ‖u‖ = 1 := by
          intro u hu
          simp only [U3, Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl <;> assumption
        -- For every `z ∈ fiber π K p`, `inward_tilt_relative_fiber` gives an open neighborhood `Uz` and `εz > 0`
        have hloc : ∀ z ∈ fiber π K p, ∃ (u : Euc 2) (_ : u ∈ U3) (Uz : Set (Euc (n + 3))) (εz : ℝ),
            IsOpen Uz ∧ z ∈ Uz ∧ 0 < εz ∧
            ∀ ε : ℝ, 0 < ε → ε < εz → ∀ w ∈ fiber π K p ∩ Uz,
              Illuminates K ((e2 u).1 + ε • (y₀ - z₀)) w := by
          intro z hz
          rw [hF_eq_img] at hz
          obtain ⟨x, hxC, rfl⟩ := hz
          have hex_u : ∃ u ∈ U3, Illuminates C u x := by
            by_cases hx_int : x ∈ interior C
            · refine ⟨u₁, Finset.mem_insert_self _ _, illuminates_of_mem_interior ?_ hx_int⟩
              intro h0; rw [h0, norm_zero] at hu₁; norm_num at hu₁
            · exact hU3 x (by rw [hC_body.frontier_eq_sdiff]; exact ⟨hxC, hx_int⟩)
          obtain ⟨u, huU3, hu_ill⟩ := hex_u
          have hrel := relIlluminates_of_illuminates_subspace2 hz₀ V rfl e2 hC_body hF_eq_img hu_ill
          let dk : LinearMap.ker π := ⟨(e2 u).1, hV_le_ker (e2 u).2⟩
          obtain ⟨Uz, εz, hUz_open, hz_Uz, hεz_pos, hUz_ok⟩ :=
            inward_tilt_relative_fiber π hK hz₀ hy₀ hxC (d := dk) hrel
          exact ⟨u, huU3, Uz, εz, hUz_open, hz_Uz, hεz_pos, hUz_ok⟩
        choose uLoc huLoc ULoc εLoc hULoc_open hz_ULoc hεLoc_pos hULoc_ok using fun z : fiber π K p =>
          hloc z.1 z.2
        obtain ⟨T, hT_cov⟩ := hF_comp.elim_finite_subcover (fun z : fiber π K p => ULoc z)
          (fun z => hULoc_open z) (fun w hw => Set.mem_iUnion.mpr ⟨⟨w, hw⟩, hz_ULoc ⟨w, hw⟩⟩)
        have hex_ε : ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ T, ε < εLoc z := by
          by_cases hTne : T.Nonempty
          · let m : ℝ := T.inf' hTne εLoc
            have hm_pos : 0 < m := (Finset.lt_inf'_iff hTne).mpr fun z _ => hεLoc_pos z
            exact ⟨m / 2, half_pos hm_pos, fun z hz => by linarith [Finset.inf'_le εLoc hz]⟩
          · exact ⟨1, one_pos, fun z hz => absurd ⟨z, hz⟩ hTne⟩
        obtain ⟨ε, hε_pos, hε_lt⟩ := hex_ε
        refine ⟨U3.image (fun u => (e2 u).1 + ε • (y₀ - z₀)), Finset.card_image_le.trans hU3_card, ?_⟩
        intro w hw
        have hw_u := hT_cov hw
        simp only [Set.mem_iUnion, exists_prop] at hw_u
        obtain ⟨z, hzT, hwUz⟩ := hw_u
        exact ⟨(e2 (uLoc z)).1 + ε • (y₀ - z₀), Finset.mem_image_of_mem _ (huLoc z),
          hULoc_ok z ε hε_pos (hε_lt z hzT) w ⟨hw, hwUz⟩⟩

private lemma lower_rank_four_fixed_lights {n : ℕ} (hn : 1 ≤ n)
    (π : Euc (n + 3) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
    (ι : Euc 3 ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + 3))} (hK : IsConvexBody K)
    (hB_body : IsConvexBody (π '' K))
    {p : Euc n} (hp : p ∈ vertSet (π '' K)) (hnotfull : ¬ HasFullFiber π K p) :
    ∃ W : Finset (Euc (n + 3)), W.card ≤ 4 ∧ ∀ z ∈ fiber π K p, ∃ w ∈ W, Illuminates K w z := by
  rcases lower_rank_fixed_lights hn π hπ ι hK hB_body hp hnotfull with
    ⟨W, hWc, hWcov⟩ | ⟨c₀, u_diag, W, hc₀, _, hWc, hWcov, hdiag⟩
  · exact ⟨W, by omega, hWcov⟩
  · obtain ⟨y₀, hy₀⟩ := hK.interior_nonempty
    let w₀ : Euc (n + 3) := (ι u_diag).1 + (1 : ℝ) • (y₀ - c₀)
    refine ⟨insert w₀ W, (Finset.card_insert_le _ _).trans (by omega), fun z hz => ?_⟩
    by_cases hzc : z = c₀
    · rw [hzc]; exact ⟨w₀, Finset.mem_insert_self _ _, hdiag y₀ hy₀ 1 one_pos⟩
    · obtain ⟨w, hwW, hwill⟩ := hWcov z hz hzc
      exact ⟨w, Finset.mem_insert_of_mem hwW, hwill⟩

/-! ### Section 8: General single-scale and two-scale inward-tilt criteria -/

private lemma exists_interior_preimage {n : ℕ}
    (π : Euc (n + 3) →ₗ[ℝ] Euc n)
    {K : Set (Euc (n + 3))} (hK : IsConvexBody K)
    {q : Euc n} (hq : q ∈ interior (π '' K)) :
    ∃ y ∈ interior K, π y = q := by
  obtain ⟨y_int, hy_int⟩ := hK.interior_nonempty
  set q_int : Euc n := π y_int
  have hcont : Continuous (fun t : ℝ => q + t • (q - q_int)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h0 : q + (0 : ℝ) • (q - q_int) ∈ interior (π '' K) := by simpa using hq
  have hnhds : (fun t : ℝ => q + t • (q - q_int)) ⁻¹' interior (π '' K) ∈ 𝓝 (0 : ℝ) :=
    hcont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds h0)
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let ε : ℝ := r / 2
  have hε_pos : 0 < ε := half_pos hr_pos
  have hq'_mem : q + ε • (q - q_int) ∈ π '' K := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    exact half_lt_self hr_pos
  obtain ⟨z', hz'K, hz'π⟩ := hq'_mem
  have hdenom : 0 < 1 + ε := by linarith
  let y : Euc (n + 3) := (ε / (1 + ε)) • y_int + (1 / (1 + ε)) • z'
  refine ⟨y, ?_, ?_⟩
  · have hseg : y ∈ openSegment ℝ y_int z' :=
      ⟨ε / (1 + ε), 1 / (1 + ε), by positivity, by positivity, by field_simp [hdenom.ne']; ring, rfl⟩
    exact hK.convex.openSegment_interior_closure_subset_interior hy_int (subset_closure hz'K) hseg
  · dsimp [y]
    rw [map_add, map_smul, map_smul, hz'π]
    change (ε / (1 + ε)) • q_int + (1 / (1 + ε)) • (q + ε • (q - q_int)) = q
    rw [smul_add, smul_smul, smul_sub]
    have h1 : 1 / (1 + ε) * ε = ε / (1 + ε) := by ring
    have h2 : 1 / (1 + ε) + ε / (1 + ε) = 1 := by field_simp [hdenom.ne']
    rw [h1]
    calc (ε / (1 + ε)) • q_int + ((1 / (1 + ε)) • q + ((ε / (1 + ε)) • q - (ε / (1 + ε)) • q_int))
        = (1 / (1 + ε) + ε / (1 + ε)) • q := by rw [add_smul]; abel
      _ = q := by rw [h2, one_smul]

private lemma illuminates_smul_iff {n : ℕ} {B : Set (Euc n)} {u x : Euc n} {t : ℝ} (ht : 0 < t) :
    Illuminates B (t • u) x ↔ Illuminates B u x := by
  constructor
  · rintro ⟨htu, s, hs, hxs⟩
    refine ⟨fun hu => htu (by rw [hu, smul_zero]), s * t, mul_pos hs ht, ?_⟩
    rwa [mul_smul]
  · rintro ⟨hu, s, hs, hxs⟩
    refine ⟨smul_ne_zero ht.ne' hu, s / t, div_pos hs ht, ?_⟩
    rwa [smul_smul, div_mul_cancel₀ s ht.ne']

private lemma centeredInradius_le_one_of_unit {L : Finset (Euc 3)}
    (hLne : L.Nonempty) (hLunit : ∀ d ∈ L, ‖d‖ = 1) :
    centeredInradius L ≤ 1 := by
  have he1 : ‖(WithLp.toLp 2 ![1, 0, 0] : Euc 3)‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp
  obtain ⟨d, hd, hge⟩ := exists_mem_ge_centeredInradius hLne he1
  have hle : inner ℝ (WithLp.toLp 2 ![1, 0, 0] : Euc 3) d ≤ 1 := by
    have := real_inner_le_norm (WithLp.toLp 2 ![1, 0, 0] : Euc 3) d
    rwa [he1, hLunit d hd, mul_one] at this
  linarith

private lemma not_isOutwardNormal_of_mem_interior' {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} {z : E} (hz : z ∈ interior K) {f : E →ₗ[ℝ] ℝ}
    (hf : IsOutwardNormal K z f) : False := by
  have hex : ∃ v : E, f v ≠ 0 := by
    by_contra h; push Not at h; exact hf.2.1 (LinearMap.ext fun v => h v)
  obtain ⟨v, hv⟩ := hex
  let w : E := if 0 < f v then v else -v
  have hw_pos : 0 < f w := by
    dsimp [w]; split_ifs with h
    · exact h
    · rw [map_neg]; exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hv)
  have hcont : Continuous (fun t : ℝ => z + t • w) := continuous_const.add (continuous_id.smul continuous_const)
  have hnhds : (fun t : ℝ => z + t • w) ⁻¹' interior K ∈ 𝓝 (0 : ℝ) :=
    hcont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (by simpa using hz))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hmem : z + (r / 2) • w ∈ K := interior_subset (hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; exact half_lt_self hr))
  have hle := hf.2.2 _ hmem
  rw [map_add, map_smul, smul_eq_mul] at hle
  nlinarith [half_pos hr]

private lemma fiber_normal_margin_of_full' {n r : ℕ}
    (π : Euc (n + r) →ₗ[ℝ] Euc n) (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + r))}
    {p : Euc n} (hfull : HasFullFiber π K p)
    {z : Euc (n + r)} (hz : z ∈ fiber π K p)
    {d : Euc r}
    (hd_rel : RelIlluminates (fiber π K p) (ι d : Euc (n + r)) z) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ a : LinearMap.ker π, ‖a‖ = 1 →
        (∀ w ∈ fiber π K p, inner ℝ (a : Euc (n + r)) (w - z) ≤ 0) →
        inner ℝ a (ι d) ≤ -c₁ := by
  obtain ⟨z₀, hz₀, hbody⟩ := hfull
  let F : Set (LinearMap.ker π) := fiberInKer π K z₀
  let x : LinearMap.ker π := ⟨z - z₀, by
    rw [LinearMap.mem_ker, map_sub, show π z = p from hz.2, show π z₀ = p from hz₀.2, sub_self]⟩
  have hx_ill : Illuminates F (ι d) x := by
    rcases hd_rel with ⟨hd_ne, s, hs, hzs_int⟩
    obtain ⟨⟨q₀, hq₀_sp⟩, hq₀_int, hq₀_eq⟩ := hzs_int
    have hq₀_eq' : q₀ = z + s • (ι d : Euc (n + r)) := hq₀_eq
    rw [mem_interior_iff_mem_nhds, nhds_induced] at hq₀_int
    obtain ⟨V, hV_nhds, hV_sub⟩ := hq₀_int
    obtain ⟨rV, hrV_pos, hballV⟩ := Metric.mem_nhds_iff.mp hV_nhds
    refine ⟨by intro h0; apply hd_ne; simp [h0], s, hs, ?_⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨rV, hrV_pos, fun v hv => ?_⟩
    have hv_dist : dist (z₀ + (v : Euc (n + r))) q₀ < rV := by
      have h1 : (z₀ + (v : Euc (n + r))) - q₀ = ((v - (x + s • ι d) : LinearMap.ker π) : Euc (n + r)) := by
        rw [hq₀_eq']; simp [x]; abel
      rw [dist_eq_norm, h1]
      simpa [Metric.mem_ball, dist_eq_norm] using hv
    have hv_span : z₀ + (v : Euc (n + r)) ∈ affineSpan ℝ (fiber π K p) := by
      obtain ⟨v₀, hv₀⟩ := hbody.interior_nonempty
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hv₀
      obtain ⟨r₀, hr₀, hball₀⟩ := hv₀
      have hv₀_fib : z₀ + (v₀ : Euc (n + r)) ∈ fiber π K p :=
        ⟨hball₀ (Metric.mem_ball_self hr₀),
          show π (z₀ + (v₀ : Euc (n + r))) = p by rw [map_add, v₀.2, add_zero]; exact hz₀.2⟩
      by_cases hveq : v = v₀
      · rw [hveq]; exact subset_affineSpan ℝ _ hv₀_fib
      · have hpos : 0 < ‖v - v₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hveq)
        let t : ℝ := r₀ / (2 * ‖v - v₀‖)
        have ht : 0 < t := by positivity
        let w : LinearMap.ker π := v₀ + t • (v - v₀)
        have hw_fib : z₀ + (w : Euc (n + r)) ∈ fiber π K p := by
          refine ⟨hball₀ ?_, show π (z₀ + (w : Euc (n + r))) = p by
            rw [map_add, w.2, add_zero]; exact hz₀.2⟩
          rw [Metric.mem_ball, dist_eq_norm]
          simp only [w, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
          have : t * ‖v - v₀‖ = r₀ / 2 := by
            dsimp [t]
            have hne : ‖(v : Euc (n + r)) - (v₀ : Euc (n + r))‖ ≠ 0 :=
              norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h => hveq (Subtype.ext h))
            change (r₀ / (2 * ‖(v : Euc (n + r)) - (v₀ : Euc (n + r))‖)) *
              ‖(v : Euc (n + r)) - (v₀ : Euc (n + r))‖ = r₀ / 2
            field_simp [hne]
          linarith
        have hcomb : z₀ + (v : Euc (n + r)) =
            t⁻¹ • ((z₀ + (w : Euc (n + r))) -ᵥ (z₀ + (v₀ : Euc (n + r)))) +ᵥ (z₀ + (v₀ : Euc (n + r))) := by
          simp only [w, vsub_eq_sub, vadd_eq_add, Submodule.coe_add, Submodule.coe_smul_of_tower,
            Submodule.coe_sub]
          have hsub : z₀ + ((v₀ : Euc (n + r)) + t • ((v : Euc (n + r)) - (v₀ : Euc (n + r)))) -
              (z₀ + (v₀ : Euc (n + r))) = t • ((v : Euc (n + r)) - (v₀ : Euc (n + r))) := by abel
          rw [hsub, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]; abel
        rw [hcomb]
        exact AffineSubspace.smul_vsub_vadd_mem (affineSpan ℝ (fiber π K p)) t⁻¹
          (subset_affineSpan ℝ _ hw_fib) (subset_affineSpan ℝ _ hv₀_fib)
          (subset_affineSpan ℝ _ hv₀_fib)
    have hmem : z₀ + (v : Euc (n + r)) ∈ fiber π K p :=
      hV_sub (show (⟨z₀ + (v : Euc (n + r)), hv_span⟩ : affineSpan ℝ (fiber π K p)) ∈ Subtype.val ⁻¹' V from
        hballV hv_dist)
    exact hmem.1
  let S_n : Set (LinearMap.ker π) :=
    {a | ‖a‖ = 1 ∧ ∀ w ∈ fiber π K p, inner ℝ (a : Euc (n + r)) (w - z) ≤ 0}
  by_cases hSne : S_n.Nonempty
  · have hScomp : IsCompact S_n := by
      refine (isCompact_sphere (0 : LinearMap.ker π) 1).of_isClosed_subset ?_ (fun a ha => by
        simp [Metric.mem_sphere, dist_eq_norm, ha.1])
      have : S_n = Metric.sphere (0 : LinearMap.ker π) 1 ∩
          ⋂ w ∈ fiber π K p, {a : LinearMap.ker π | inner ℝ (a : Euc (n + r)) (w - z) ≤ 0} := by
        ext a; simp [S_n, Metric.mem_sphere, dist_eq_norm]
      rw [this]
      exact Metric.isClosed_sphere.inter (isClosed_biInter fun w _ =>
        isClosed_le (continuous_subtype_val.inner continuous_const) continuous_const)
    obtain ⟨a₀, ha₀_mem, ha₀_max⟩ :=
      hScomp.exists_isMaxOn hSne
        (Continuous.continuousOn (f := fun a : LinearMap.ker π => inner ℝ a (ι d))
          (continuous_id.inner continuous_const))
    have hneg : inner ℝ a₀ (ι d) < 0 := by
      let N : LinearMap.ker π →ₗ[ℝ] ℝ := (InnerProductSpace.toDual ℝ (LinearMap.ker π) a₀).toLinearMap
      have hNout : IsOutwardNormal F x N := by
        refine ⟨by simpa [F, fiberInKer, x] using hz.1, ?_, fun v hv => ?_⟩
        · intro h0
          have := congrArg (fun f : LinearMap.ker π →ₗ[ℝ] ℝ => f a₀) h0
          simp only [N, ContinuousLinearMap.coe_coe, InnerProductSpace.toDual_apply_apply,
            real_inner_self_eq_norm_sq, ha₀_mem.1, one_pow, LinearMap.zero_apply] at this
          norm_num at this
        · change inner ℝ a₀ v ≤ inner ℝ a₀ x
          have hsub : inner ℝ a₀ (v - x) ≤ 0 := by
            have hw : z₀ + (v : Euc (n + r)) ∈ fiber π K p :=
              ⟨hv, show π (z₀ + (v : Euc (n + r))) = p by rw [map_add, v.2, add_zero]; exact hz₀.2⟩
            have h1 := ha₀_mem.2 (z₀ + (v : Euc (n + r))) hw
            have hdiff : z₀ + (v : Euc (n + r)) - z = ((v - x : LinearMap.ker π) : Euc (n + r)) := by
              simp [x]; abel
            rw [hdiff] at h1; exact h1
          rw [inner_sub_right] at hsub; linarith
      by_cases hxint : x ∈ interior F
      · exact False.elim (not_isOutwardNormal_of_mem_interior' hxint hNout)
      · have hxfr : x ∈ frontier F := by
          rw [hbody.frontier_eq_sdiff]; exact ⟨hNout.1, hxint⟩
        exact (illuminates_iff_forall_outwardNormal_neg hbody hxfr hx_ill.1).mp hx_ill N hNout
    exact ⟨-inner ℝ a₀ (ι d), neg_pos.mpr hneg, fun a ha1 ha2 => by
      have hle : inner ℝ a (ι d) ≤ inner ℝ a₀ (ι d) := ha₀_max ⟨ha1, ha2⟩
      linarith⟩
  · exact ⟨1, one_pos, fun a ha1 ha2 => absurd ⟨a, ha1, ha2⟩ hSne⟩

private lemma fiber_normal_margin_eventually {n : ℕ}
    (π : Euc (n + 3) →ₗ[ℝ] Euc n) (ι : Euc 3 ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + 3))} (hK : IsConvexBody K) (hB_poly : IsPolytope (π '' K))
    {q : Euc n} (hq : q ∈ vertSet (π '' K)) (hfull_q : HasFullFiber π K q)
    {z_seq : ℕ → Euc (n + 3)} {z_lim : Euc (n + 3)}
    (hz_fr : ∀ k, z_seq k ∈ frontier K) (hz_tend : Tendsto z_seq atTop (𝓝 z_lim))
    (hz_q : z_lim ∈ fiber π K q)
    {d : Euc 3} (_hd_norm : ‖d‖ = 1) (hd_rel : RelIlluminates (fiber π K q) (ι d).1 z_lim) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ᶠ k in atTop, ∀ u ∈ restrictedNormals π K (z_seq k), inner ℝ u (ι d) ≤ -c₁ := by
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := fiber_normal_margin_of_full' π ι hfull_q hz_q hd_rel
  refine ⟨c₁ / 2, half_pos hc₁_pos, ?_⟩
  by_contra hnot_mar
  have hfreq : ∃ᶠ k in atTop, ∃ u ∈ restrictedNormals π K (z_seq k), -(c₁ / 2) < inner ℝ u (ι d) := by
    have := Filter.not_eventually.mp hnot_mar
    exact this.mono fun k hk => by push Not at hk; exact hk
  obtain ⟨ψ, hψ_mono, hψ⟩ := Filter.extraction_of_frequently_atTop hfreq
  choose u hu_mem hu_gt using hψ
  have hsph : IsCompact (Metric.sphere (0 : LinearMap.ker π) 1) := isCompact_sphere _ _
  have hu_sph : ∀ t, u t ∈ Metric.sphere (0 : LinearMap.ker π) 1 := fun t => by
    simp [Metric.mem_sphere, dist_eq_norm, (hu_mem t).1]
  obtain ⟨a_lim, _, ρ, hρ_mono, ha_tend⟩ := hsph.tendsto_subseq hu_sph
  have hlim := fiber_normal_limit π hK hB_poly hq (fun s => hz_fr (ψ (ρ s)))
    (hz_tend.comp (hψ_mono.tendsto_atTop.comp hρ_mono.tendsto_atTop)) hz_q
    (fun s => hu_mem (ρ s)) ha_tend
  have hle := hc₁ a_lim hlim.1 hlim.2
  have hge : -(c₁ / 2) ≤ inner ℝ a_lim (ι d) :=
    ge_of_tendsto (ha_tend.inner tendsto_const_nhds) (Eventually.of_forall fun s => (hu_gt (ρ s)).le)
  linarith

/-- Generalized single-scale inward-tilt criterion supporting arbitrary occurrence indices `I`,
fixed ambient lights `W`, and lower-rank vertex fibers. -/
private lemma inward_tilt_general {n : ℕ} (hn : 1 ≤ n)
    (π : Euc (n + 3) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
    (ι : Euc 3 ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + 3))} (hK : IsConvexBody K)
    (hB_poly : IsPolytope (π '' K))
    (hcap : ∀ z ∈ K.extremePoints ℝ, π z ∉ vertSet (π '' K) →
      HasCapRadiusBound π K z (Real.arcsin R_const))
    {I : Type*} [Fintype I]
    (L : I → Finset (Euc 3)) (r : I → Euc (n + 3))
    (W : Finset (Euc (n + 3)))
    (hL_unit : ∀ i, ∀ d ∈ L i, ‖d‖ = 1)
    (hvert : ∀ p ∈ vertSet (π '' K), ∀ z ∈ fiber π K p,
      (∃ w ∈ W, Illuminates K w z) ∨
      (HasFullFiber π K p ∧ ∃ i : I, Illuminates (π '' K) (π (r i)) p ∧
        ∃ d ∈ L i, RelIlluminates (fiber π K p) (ι d).1 z))
    (hnonvert : ∀ x ∈ (π '' K) \ vertSet (π '' K),
      ∃ S : Finset I, (∀ i ∈ S, Illuminates (π '' K) (π (r i)) x) ∧
        (S.biUnion L).Nonempty ∧ R_const < centeredInradius (S.biUnion L)) :
    illuminationNumber K ≤ (∑ i : I, (L i).card) + W.card := by
  let U : ℝ → Finset (Euc (n + 3)) := fun ε =>
    (Finset.univ.biUnion fun i : I => (L i).image fun d => (ι d).1 + ε • r i) ∪ W
  have hU_card : ∀ ε, (U ε).card ≤ (∑ i : I, (L i).card) + W.card := fun ε =>
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => Finset.card_image_le)) _)
  suffices hEx : ∃ ε : ℝ, 0 < ε ∧ IlluminatesSet K (U ε) (K.extremePoints ℝ) by
    obtain ⟨ε, _, hUill⟩ := hEx
    exact (illuminationNumber_le_of_illuminates_extremePoints hK hUill).trans (hU_card ε)
  by_contra hno
  push Not at hno
  have hchoose_z : ∀ j : ℕ, ∃ z ∈ K.extremePoints ℝ,
      ∀ v ∈ U (1 / ((j : ℝ) + 1)), ¬ Illuminates K v z := by
    intro j
    have hnot := hno (1 / ((j : ℝ) + 1)) (by positivity)
    unfold IlluminatesSet at hnot; push Not at hnot; exact hnot
  choose z hz_ext hz_unlit using hchoose_z
  have hz_fr : ∀ j, z j ∈ frontier K := fun j => hK.extremePoints_subset_frontier (hz_ext j)
  have hFcomp : IsCompact (frontier K) :=
    hK.isCompact.of_isClosed_subset isClosed_frontier hK.frontier_subset
  obtain ⟨z_lim, hz_lim_fr, φ, hφ_mono, hz_tend⟩ := hFcomp.tendsto_subseq hz_fr
  let ε : ℕ → ℝ := fun k => 1 / ((φ k : ℝ) + 1)
  have hε_pos : ∀ k, 0 < ε k := fun k => by dsimp [ε]; positivity
  have hε_tend : Tendsto ε atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
  have hπz_lim : π z_lim ∈ π '' K := ⟨z_lim, hK.frontier_subset hz_lim_fr, rfl⟩
  by_cases hv : π z_lim ∈ vertSet (π '' K)
  · have hz_q : z_lim ∈ fiber π K (π z_lim) := ⟨hK.frontier_subset hz_lim_fr, rfl⟩
    rcases hvert (π z_lim) hv z_lim hz_q with ⟨w, hwW, hwill⟩ | ⟨hfull_q, i, hri, d, hdL, hd_rel⟩
    · obtain ⟨k, hk⟩ := (hz_tend.eventually ((isOpen_illuminated_points K w).mem_nhds hwill)).exists
      exact hz_unlit (φ k) w (Finset.mem_union_right _ hwW) hk
    · obtain ⟨c₁, hc₁_pos, hmar⟩ := fiber_normal_margin_eventually π ι hK hB_poly hv hfull_q
        (fun k => hz_fr (φ k)) hz_tend hz_q (hL_unit i d hdL) hd_rel
      have hev := inward_tilt_limit_test π hπ hK (fun k => hz_fr (φ k)) hz_tend hri rfl
        (fun _ => by rw [ι.norm_map]; exact hL_unit i d hdL) hc₁_pos hmar hε_pos hε_tend
      obtain ⟨k, hk⟩ := hev.exists
      have hmem : (ι d).1 + ε k • r i ∈ U (ε k) :=
        Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hdL⟩)
      exact hz_unlit (φ k) _ hmem hk
  · obtain ⟨S, hS_ill, hSL_ne, hSL_rad⟩ := hnonvert (π z_lim) ⟨hπz_lim, hv⟩
    have hSL_unit : ∀ d ∈ S.biUnion L, ‖d‖ = 1 := fun d hd => by
      obtain ⟨i, _, hdi⟩ := Finset.mem_biUnion.mp hd; exact hL_unit i d hdi
    have hγ_le1 : centeredInradius (S.biUnion L) ≤ 1 :=
      centeredInradius_le_one_of_unit hSL_ne hSL_unit
    set c : ℝ := Real.cos (Real.arccos (centeredInradius (S.biUnion L)) + Real.arcsin R_const)
    have hc_pos : 0 < c := cap_cos_positive hSL_rad hγ_le1
    have hVclosed : IsClosed (vertSet (π '' K)) := hB_poly.extremePoints_finite.isClosed
    have hπ_tend : Tendsto (fun k => π (z (φ k))) atTop (𝓝 (π z_lim)) :=
      (π.continuous_of_finiteDimensional.tendsto z_lim).comp hz_tend
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hπ_tend.eventually (hVclosed.isOpen_compl.mem_nhds hv))
    let Cand := Σ i : {i // i ∈ S}, {d // d ∈ L i.1}
    have hpick : ∀ t : ℕ, ∃ x : Cand,
        ∀ u ∈ restrictedNormals π K (z (φ (t + N₀))), inner ℝ u (ι x.2.1) ≤ -c := by
      intro t
      have hnv_t : π (z (φ (t + N₀))) ∉ vertSet (π '' K) := hN₀ (t + N₀) (Nat.le_add_left N₀ t)
      obtain ⟨d, hdSL, hmar⟩ := strict_margin_cap π ι (hcap _ (hz_ext _) hnv_t)
        hSL_ne hSL_unit hSL_rad le_rfl
      obtain ⟨i, hiS, hdLi⟩ := Finset.mem_biUnion.mp hdSL
      exact ⟨⟨⟨i, hiS⟩, ⟨d, hdLi⟩⟩, hmar⟩
    choose pick hpick_spec using hpick
    have hex_inf : ∃ x₀ : Cand, ∃ᶠ t in atTop, pick t = x₀ := by
      by_contra hnone; push Not at hnone
      obtain ⟨t, ht⟩ := (Filter.eventually_all.mpr hnone).exists
      exact ht (pick t) rfl
    obtain ⟨⟨⟨i₀, hi₀S⟩, ⟨d₀, hd₀L⟩⟩, hx₀_freq⟩ := hex_inf
    obtain ⟨ρ, hρ_mono, hρ_eq⟩ := Filter.extraction_of_frequently_atTop hx₀_freq
    have hmar_sub : ∀ s : ℕ, ∀ u ∈ restrictedNormals π K (z (φ (ρ s + N₀))),
        inner ℝ u (ι d₀) ≤ -c := fun s => by
      have h := hpick_spec (ρ s); rw [hρ_eq s] at h; exact h
    have hev := inward_tilt_limit_test π hπ hK
      (fun s => hz_fr (φ (ρ s + N₀)))
      ((hz_tend.comp (tendsto_add_atTop_nat N₀)).comp hρ_mono.tendsto_atTop)
      (hS_ill i₀ hi₀S) rfl
      (fun _ => by rw [ι.norm_map]; exact hL_unit i₀ d₀ hd₀L) hc_pos
      (Eventually.of_forall hmar_sub)
      (fun s => hε_pos (ρ s + N₀))
      ((hε_tend.comp (tendsto_add_atTop_nat N₀)).comp hρ_mono.tendsto_atTop)
    obtain ⟨s, hs⟩ := hev.exists
    have hmem : (ι d₀).1 + ε (ρ s + N₀) • r i₀ ∈ U (ε (ρ s + N₀)) :=
      Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ i₀, Finset.mem_image_of_mem _ hd₀L⟩)
    exact hz_unlit (φ (ρ s + N₀)) _ hmem hs

/-- Two-scale `(λ, ε)` inward-tilt criterion for the all-parallelogram case of Theorem 10.1(c),
separating one special diagonal ray `(u_spec, r_spec)` at `p₀` with tilt `λ > 0` from all other
rays tilted with `ε > 0`. -/
private lemma inward_tilt_two_scale {n : ℕ} (hn : 1 ≤ n)
    (π : Euc (n + 3) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
    (ι : Euc 3 ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + 3))} (hK : IsConvexBody K)
    (hB_poly : IsPolytope (π '' K))
    (hcap : ∀ z ∈ K.extremePoints ℝ, π z ∉ vertSet (π '' K) →
      HasCapRadiusBound π K z (Real.arcsin R_const))
    {I : Type*} [Fintype I]
    (L : I → Finset (Euc 3)) (r : I → Euc (n + 3))
    (W : Finset (Euc (n + 3)))
    (p₀ : Euc n) (u_spec : Euc 3) (r_spec : Euc (n + 3))
    (hu_spec_unit : ‖u_spec‖ = 1)
    (hr_spec_p₀ : Illuminates (π '' K) (π r_spec) p₀)
    (hL_unit : ∀ i, ∀ d ∈ L i, ‖d‖ = 1)
    (hspec_cov : ∀ lam : ℝ, 0 < lam → ∀ z ∈ fiber π K p₀,
      (∃ w ∈ W, Illuminates K w z) ∨ Illuminates K ((ι u_spec).1 + lam • r_spec) z)
    (hvert : ∀ p ∈ vertSet (π '' K), p ≠ p₀ → ∀ z ∈ fiber π K p,
      (∃ w ∈ W, Illuminates K w z) ∨
      (HasFullFiber π K p ∧ ∃ i : I, Illuminates (π '' K) (π (r i)) p ∧
        ∃ d ∈ L i, RelIlluminates (fiber π K p) (ι d).1 z))
    (hnonvert : ∀ x ∈ (π '' K) \ vertSet (π '' K),
      ∃ (S : Finset I) (useSpec : Bool),
        (∀ i ∈ S, Illuminates (π '' K) (π (r i)) x) ∧
        (useSpec = true → Illuminates (π '' K) (π r_spec) x) ∧
        let M := S.biUnion L ∪ (if useSpec then {u_spec} else ∅)
        M.Nonempty ∧ R_const < centeredInradius M) :
    illuminationNumber K ≤ (∑ i : I, (L i).card) + 1 + W.card := by
  let U : ℝ → ℝ → Finset (Euc (n + 3)) := fun lam ε =>
    insert ((ι u_spec).1 + lam • r_spec)
      ((Finset.univ.biUnion fun i : I => (L i).image fun d => (ι d).1 + ε • r i) ∪ W)
  have hU_card : ∀ lam ε, (U lam ε).card ≤ (∑ i : I, (L i).card) + 1 + W.card := fun lam ε => by
    have h1 : (U lam ε).card ≤
        ((Finset.univ.biUnion fun i : I => (L i).image fun d => (ι d).1 + ε • r i) ∪ W).card + 1 :=
      Finset.card_insert_le _ _
    have h2 : ((Finset.univ.biUnion fun i : I => (L i).image fun d => (ι d).1 + ε • r i) ∪ W).card ≤
        (∑ i : I, (L i).card) + W.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_biUnion_le (s := (Finset.univ : Finset I))).trans
          (Finset.sum_le_sum fun i _ => Finset.card_image_le)) _)
    omega
  suffices hEx : ∃ lam ε : ℝ, 0 < lam ∧ 0 < ε ∧ IlluminatesSet K (U lam ε) (K.extremePoints ℝ) by
    obtain ⟨lam, ε, _, _, hUill⟩ := hEx
    exact (illuminationNumber_le_of_illuminates_extremePoints hK hUill).trans (hU_card lam ε)
  -- Uniform positive cap margin `c₀ > 0` across all valid `(S, useSpec)` pairs!
  let Mof : Finset I × Bool → Finset (Euc 3) := fun sb =>
    sb.1.biUnion L ∪ (if sb.2 then {u_spec} else ∅)
  let Good : Finset (Finset I × Bool) :=
    Finset.univ.filter fun sb => (Mof sb).Nonempty ∧ R_const < centeredInradius (Mof sb)
  have hM_unit : ∀ sb, ∀ d ∈ Mof sb, ‖d‖ = 1 := fun sb d hd => by
    rcases Finset.mem_union.mp hd with hd | hd
    · obtain ⟨i, _, hdi⟩ := Finset.mem_biUnion.mp hd; exact hL_unit i d hdi
    · cases hsb : sb.2
      · simp [hsb] at hd
      · simp only [hsb, ↓reduceIte, Finset.mem_singleton] at hd; rw [hd]; exact hu_spec_unit
  have hex_c0 : ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ sb ∈ Good, ∀ z ∈ K.extremePoints ℝ, π z ∉ vertSet (π '' K) →
        ∃ d ∈ Mof sb, ∀ u ∈ restrictedNormals π K z, inner ℝ u (ι d) ≤ -c₀ := by
    by_cases hGne : Good.Nonempty
    · let γ₀ : ℝ := Good.inf' hGne fun sb => centeredInradius (Mof sb)
      have hγ₀_gt : R_const < γ₀ :=
        (Finset.lt_inf'_iff hGne).mpr fun sb hsb => (Finset.mem_filter.mp hsb).2.2
      obtain ⟨sb₀, hsb₀⟩ := hGne
      have hγ₀_le1 : γ₀ ≤ 1 :=
        (Finset.inf'_le (fun sb => centeredInradius (Mof sb)) hsb₀).trans
          (centeredInradius_le_one_of_unit (Finset.mem_filter.mp hsb₀).2.1 (hM_unit sb₀))
      refine ⟨Real.cos (Real.arccos γ₀ + Real.arcsin R_const), cap_cos_positive hγ₀_gt hγ₀_le1,
        fun sb hsb z hz hnv => ?_⟩
      exact strict_margin_cap π ι (hcap z hz hnv) (Finset.mem_filter.mp hsb).2.1 (hM_unit sb)
        hγ₀_gt (Finset.inf'_le (fun sb => centeredInradius (Mof sb)) hsb)
    · exact ⟨1, one_pos, fun sb hsb => absurd ⟨sb, hsb⟩ hGne⟩
  obtain ⟨c₀, hc₀_pos, hc₀_spec⟩ := hex_c0
  by_contra hno
  push Not at hno
  let lam : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  let eps : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hlam_pos : ∀ j, 0 < lam j := fun j => by dsimp [lam]; positivity
  have heps_pos : ∀ k, 0 < eps k := fun k => by dsimp [eps]; positivity
  have hlam_tend : Tendsto lam atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hchoose_z : ∀ j k : ℕ, ∃ z ∈ K.extremePoints ℝ,
      ∀ v ∈ U (lam j) (eps k), ¬ Illuminates K v z := by
    intro j k
    have hnot := hno (lam j) (eps k) (hlam_pos j) (heps_pos k)
    unfold IlluminatesSet at hnot; push Not at hnot; exact hnot
  choose z hz_ext hz_unlit using hchoose_z
  have hz_fr : ∀ j k, z j k ∈ frontier K := fun j k => hK.extremePoints_subset_frontier (hz_ext j k)
  have hFcomp : IsCompact (frontier K) :=
    hK.isCompact.of_isClosed_subset isClosed_frontier hK.frontier_subset
  have hVclosed : IsClosed (vertSet (π '' K)) := hB_poly.extremePoints_finite.isClosed
  -- For each fixed `j`, extract a point `zStar j = z j (k_j)` with `k_j ≥ j` where `u_spec` has margin `≤ -c₀`!
  have hdiag_step : ∀ j : ℕ, ∃ k : ℕ, j ≤ k ∧
      ∀ u ∈ restrictedNormals π K (z j k), inner ℝ u (ι u_spec) ≤ -c₀ := by
    intro j
    obtain ⟨z_j, hz_j_fr, φ, hφ_mono, hzj_tend⟩ := hFcomp.tendsto_subseq (hz_fr j)
    have hπzj : π z_j ∈ π '' K := ⟨z_j, hK.frontier_subset hz_j_fr, rfl⟩
    have hεφ_tend : Tendsto (fun m => eps (φ m)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
    have hnot_p0 : π z_j ≠ p₀ := by
      intro hp0
      have hzf : z_j ∈ fiber π K p₀ := ⟨hK.frontier_subset hz_j_fr, hp0⟩
      rcases hspec_cov (lam j) (hlam_pos j) z_j hzf with ⟨w, hwW, hwill⟩ | hspec_ill
      · obtain ⟨m, hm⟩ := (hzj_tend.eventually ((isOpen_illuminated_points K w).mem_nhds hwill)).exists
        exact hz_unlit j (φ m) w (Finset.mem_insert_of_mem (Finset.mem_union_right _ hwW)) hm
      · obtain ⟨m, hm⟩ :=
          (hzj_tend.eventually ((isOpen_illuminated_points K _).mem_nhds hspec_ill)).exists
        exact hz_unlit j (φ m) _ (Finset.mem_insert_self _ _) hm
    have hnot_vert : π z_j ∉ vertSet (π '' K) := by
      intro hv
      have hzf : z_j ∈ fiber π K (π z_j) := ⟨hK.frontier_subset hz_j_fr, rfl⟩
      rcases hvert (π z_j) hv hnot_p0 z_j hzf with ⟨w, hwW, hwill⟩ | ⟨hfull_q, i, hri, d, hdL, hd_rel⟩
      · obtain ⟨m, hm⟩ := (hzj_tend.eventually ((isOpen_illuminated_points K w).mem_nhds hwill)).exists
        exact hz_unlit j (φ m) w (Finset.mem_insert_of_mem (Finset.mem_union_right _ hwW)) hm
      · obtain ⟨c₁, hc₁_pos, hmar⟩ := fiber_normal_margin_eventually π ι hK hB_poly hv hfull_q
          (fun m => hz_fr j (φ m)) hzj_tend hzf (hL_unit i d hdL) hd_rel
        have hev := inward_tilt_limit_test π hπ hK (fun m => hz_fr j (φ m)) hzj_tend hri rfl
          (fun _ => by rw [ι.norm_map]; exact hL_unit i d hdL) hc₁_pos hmar
          (fun m => heps_pos (φ m)) hεφ_tend
        obtain ⟨m, hm⟩ := hev.exists
        have hmem : (ι d).1 + eps (φ m) • r i ∈ U (lam j) (eps (φ m)) :=
          Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hdL⟩))
        exact hz_unlit j (φ m) _ hmem hm
    obtain ⟨S, useSpec, hS_ill, _, hM_ne, hM_rad⟩ := hnonvert (π z_j) ⟨hπzj, hnot_vert⟩
    have hsb_good : (S, useSpec) ∈ Good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM_ne, hM_rad⟩
    -- No `(i, d)` with `i ∈ S, d ∈ L i` can win infinitely often as `m → ∞`!
    have hno_eps_freq : ∀ (i : I), i ∈ S → ∀ d ∈ L i,
        ¬ (∃ᶠ m in atTop, ∀ u ∈ restrictedNormals π K (z j (φ m)), inner ℝ u (ι d) ≤ -c₀) := by
      intro i hiS d hdL hfreq
      obtain ⟨ρ, hρ_mono, hρ_mar⟩ := Filter.extraction_of_frequently_atTop hfreq
      have hev := inward_tilt_limit_test π hπ hK
        (fun s => hz_fr j (φ (ρ s))) (hzj_tend.comp hρ_mono.tendsto_atTop)
        (hS_ill i hiS) rfl (fun _ => by rw [ι.norm_map]; exact hL_unit i d hdL) hc₀_pos
        (Eventually.of_forall hρ_mar)
        (fun s => heps_pos (φ (ρ s))) (hεφ_tend.comp hρ_mono.tendsto_atTop)
      obtain ⟨s, hs⟩ := hev.exists
      have hmem : (ι d).1 + eps (φ (ρ s)) • r i ∈ U (lam j) (eps (φ (ρ s))) :=
        Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hdL⟩))
      exact hz_unlit j (φ (ρ s)) _ hmem hs
    have hev_no_eps : ∀ᶠ m in atTop, ∀ i ∈ S, ∀ d ∈ L i,
        ¬ (∀ u ∈ restrictedNormals π K (z j (φ m)), inner ℝ u (ι d) ≤ -c₀) := by
      let Pairs : Finset (Σ i : {i // i ∈ S}, {d // d ∈ L i.1}) := Finset.univ
      have hall : ∀ x : Σ i : {i // i ∈ S}, {d // d ∈ L i.1},
          ∀ᶠ m in atTop, ¬ (∀ u ∈ restrictedNormals π K (z j (φ m)), inner ℝ u (ι x.2.1) ≤ -c₀) :=
        fun x => Filter.not_frequently.mp (hno_eps_freq x.1.1 x.1.2 x.2.1 x.2.2)
      exact (Filter.eventually_all.mpr hall).mono fun m hm i hiS d hdL => hm ⟨⟨i, hiS⟩, ⟨d, hdL⟩⟩
    have hπ_tend : Tendsto (fun m => π (z j (φ m))) atTop (𝓝 (π z_j)) :=
      (π.continuous_of_finiteDimensional.tendsto z_j).comp hzj_tend
    have hev_nv : ∀ᶠ m in atTop, π (z j (φ m)) ∉ vertSet (π '' K) :=
      hπ_tend.eventually (hVclosed.isOpen_compl.mem_nhds hnot_vert)
    have hev_ge : ∀ᶠ m in atTop, j ≤ m := Filter.eventually_ge_atTop j
    obtain ⟨m, hm_ge, hm_nv, hm_no_eps⟩ := (hev_ge.and (hev_nv.and hev_no_eps)).exists
    obtain ⟨d, hdM, hd_mar⟩ := hc₀_spec (S, useSpec) hsb_good (z j (φ m)) (hz_ext j (φ m)) hm_nv
    rcases Finset.mem_union.mp hdM with hdSL | hdSpec
    · obtain ⟨i, hiS, hdLi⟩ := Finset.mem_biUnion.mp hdSL
      exact absurd hd_mar (hm_no_eps i hiS d hdLi)
    · have hd_eq : d = u_spec := by
        cases huse : useSpec
        · simp [huse] at hdSpec
        · simp only [huse, ↓reduceIte, Finset.mem_singleton] at hdSpec; exact hdSpec
      rw [hd_eq] at hd_mar
      exact ⟨φ m, hm_ge.trans (hφ_mono.id_le m), hd_mar⟩
  choose kDiag hkDiag_ge hkDiag_mar using hdiag_step
  -- Pass to a convergent subsequence of `zStar j := z j (kDiag j)` as `j → ∞`!
  obtain ⟨zStar_lim, hzStar_fr, ψ, hψ_mono, hzStar_tend⟩ :=
    hFcomp.tendsto_subseq (fun j => hz_fr j (kDiag j))
  have hlamψ_tend : Tendsto (fun m => lam (ψ m)) atTop (𝓝 0) :=
    hlam_tend.comp hψ_mono.tendsto_atTop
  have hepsψ_tend : Tendsto (fun m => eps (kDiag (ψ m))) atTop (𝓝 0) := by
    refine squeeze_zero (fun m => (heps_pos _).le) (fun m => ?_) hlamψ_tend
    dsimp [eps, lam]
    have hle : (ψ m : ℝ) + 1 ≤ (kDiag (ψ m) : ℝ) + 1 := by
      have := hkDiag_ge (ψ m); exact_mod_cast Nat.add_le_add_right this 1
    exact one_div_le_one_div_of_le (by positivity) hle
  have hπzStar : π zStar_lim ∈ π '' K := ⟨zStar_lim, hK.frontier_subset hzStar_fr, rfl⟩
  by_cases hp0 : π zStar_lim = p₀
  · -- Case A: `π zStar_lim = p₀`! `u_spec` ALREADY has margin `≤ -c₀` at every `z (ψ m) (kDiag (ψ m))`!
    have hev := inward_tilt_limit_test π hπ hK
      (fun m => hz_fr (ψ m) (kDiag (ψ m))) hzStar_tend
      (hp0.symm ▸ hr_spec_p₀) rfl
      (fun _ => by rw [ι.norm_map]; exact hu_spec_unit) hc₀_pos
      (Eventually.of_forall fun m => hkDiag_mar (ψ m))
      (fun m => hlam_pos (ψ m)) hlamψ_tend
    obtain ⟨m, hm⟩ := hev.exists
    exact hz_unlit (ψ m) (kDiag (ψ m)) _ (Finset.mem_insert_self _ _) hm
  · by_cases hv : π zStar_lim ∈ vertSet (π '' K)
    · -- Case B: `π zStar_lim ∈ vertSet (π '' K) \ {p₀}`
      have hzf : zStar_lim ∈ fiber π K (π zStar_lim) := ⟨hK.frontier_subset hzStar_fr, rfl⟩
      rcases hvert (π zStar_lim) hv hp0 zStar_lim hzf with ⟨w, hwW, hwill⟩ | ⟨hfull_q, i, hri, d, hdL, hd_rel⟩
      · obtain ⟨m, hm⟩ := (hzStar_tend.eventually ((isOpen_illuminated_points K w).mem_nhds hwill)).exists
        exact hz_unlit (ψ m) (kDiag (ψ m)) w (Finset.mem_insert_of_mem (Finset.mem_union_right _ hwW)) hm
      · obtain ⟨c₁, hc₁_pos, hmar⟩ := fiber_normal_margin_eventually π ι hK hB_poly hv hfull_q
          (fun m => hz_fr (ψ m) (kDiag (ψ m))) hzStar_tend hzf (hL_unit i d hdL) hd_rel
        have hev := inward_tilt_limit_test π hπ hK
          (fun m => hz_fr (ψ m) (kDiag (ψ m))) hzStar_tend hri rfl
          (fun _ => by rw [ι.norm_map]; exact hL_unit i d hdL) hc₁_pos hmar
          (fun m => heps_pos (kDiag (ψ m))) hepsψ_tend
        obtain ⟨m, hm⟩ := hev.exists
        have hmem : (ι d).1 + eps (kDiag (ψ m)) • r i ∈ U (lam (ψ m)) (eps (kDiag (ψ m))) :=
          Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hdL⟩))
        exact hz_unlit (ψ m) (kDiag (ψ m)) _ hmem hm
    · -- Case C: `π zStar_lim ∉ vertSet (π '' K)`
      obtain ⟨S, useSpec, hS_ill, hSpec_ill, hM_ne, hM_rad⟩ := hnonvert (π zStar_lim) ⟨hπzStar, hv⟩
      have hsb_good : (S, useSpec) ∈ Good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM_ne, hM_rad⟩
      have hπ_tend : Tendsto (fun m => π (z (ψ m) (kDiag (ψ m)))) atTop (𝓝 (π zStar_lim)) :=
        (π.continuous_of_finiteDimensional.tendsto zStar_lim).comp hzStar_tend
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hπ_tend.eventually (hVclosed.isOpen_compl.mem_nhds hv))
      let Cand := Option (Σ i : {i // i ∈ S}, {d // d ∈ L i.1})
      have hpick : ∀ t : ℕ, ∃ x : Cand,
          match x with
          | none => useSpec = true ∧
              ∀ u ∈ restrictedNormals π K (z (ψ (t + N₀)) (kDiag (ψ (t + N₀)))), inner ℝ u (ι u_spec) ≤ -c₀
          | some ⟨i, d⟩ =>
              ∀ u ∈ restrictedNormals π K (z (ψ (t + N₀)) (kDiag (ψ (t + N₀)))), inner ℝ u (ι d.1) ≤ -c₀ := by
        intro t
        have hnv_t := hN₀ (t + N₀) (Nat.le_add_left N₀ t)
        obtain ⟨d, hdM, hd_mar⟩ := hc₀_spec (S, useSpec) hsb_good _ (hz_ext _ _) hnv_t
        rcases Finset.mem_union.mp hdM with hdSL | hdSpec
        · obtain ⟨i, hiS, hdLi⟩ := Finset.mem_biUnion.mp hdSL
          exact ⟨some ⟨⟨i, hiS⟩, ⟨d, hdLi⟩⟩, hd_mar⟩
        · cases huse : useSpec
          · simp [huse] at hdSpec
          · simp only [huse, ↓reduceIte, Finset.mem_singleton] at hdSpec
            exact ⟨none, rfl, hdSpec ▸ hd_mar⟩
      choose pick hpick_spec using hpick
      have hex_inf : ∃ x₀ : Cand, ∃ᶠ t in atTop, pick t = x₀ := by
        by_contra hnone; push Not at hnone
        obtain ⟨t, ht⟩ := (Filter.eventually_all.mpr hnone).exists
        exact ht (pick t) rfl
      obtain ⟨x₀, hx₀_freq⟩ := hex_inf
      obtain ⟨ρ, hρ_mono, hρ_eq⟩ := Filter.extraction_of_frequently_atTop hx₀_freq
      rcases x₀ with _ | ⟨⟨i₀, hi₀S⟩, ⟨d₀, hd₀L⟩⟩
      · have hspec_t : ∀ s : ℕ, useSpec = true ∧
            ∀ u ∈ restrictedNormals π K (z (ψ (ρ s + N₀)) (kDiag (ψ (ρ s + N₀)))),
              inner ℝ u (ι u_spec) ≤ -c₀ := fun s => by
          have h := hpick_spec (ρ s); rw [hρ_eq s] at h; exact h
        have hev := inward_tilt_limit_test π hπ hK
          (fun s => hz_fr (ψ (ρ s + N₀)) (kDiag (ψ (ρ s + N₀))))
          ((hzStar_tend.comp (tendsto_add_atTop_nat N₀)).comp hρ_mono.tendsto_atTop)
          (hSpec_ill (hspec_t 0).1) rfl
          (fun _ => by rw [ι.norm_map]; exact hu_spec_unit) hc₀_pos
          (Eventually.of_forall fun s => (hspec_t s).2)
          (fun s => hlam_pos (ψ (ρ s + N₀)))
          ((hlamψ_tend.comp (tendsto_add_atTop_nat N₀)).comp hρ_mono.tendsto_atTop)
        obtain ⟨s, hs⟩ := hev.exists
        exact hz_unlit (ψ (ρ s + N₀)) (kDiag (ψ (ρ s + N₀))) _ (Finset.mem_insert_self _ _) hs
      · have hmar_sub : ∀ s : ℕ, ∀ u ∈ restrictedNormals π K (z (ψ (ρ s + N₀)) (kDiag (ψ (ρ s + N₀)))),
            inner ℝ u (ι d₀) ≤ -c₀ := fun s => by
          have h := hpick_spec (ρ s); rw [hρ_eq s] at h; exact h
        have hev := inward_tilt_limit_test π hπ hK
          (fun s => hz_fr (ψ (ρ s + N₀)) (kDiag (ψ (ρ s + N₀))))
          ((hzStar_tend.comp (tendsto_add_atTop_nat N₀)).comp hρ_mono.tendsto_atTop)
          (hS_ill i₀ hi₀S) rfl
          (fun _ => by rw [ι.norm_map]; exact hL_unit i₀ d₀ hd₀L) hc₀_pos
          (Eventually.of_forall hmar_sub)
          (fun s => heps_pos (kDiag (ψ (ρ s + N₀))))
          ((hepsψ_tend.comp (tendsto_add_atTop_nat N₀)).comp hρ_mono.tendsto_atTop)
        obtain ⟨s, hs⟩ := hev.exists
        have hmem : (ι d₀).1 + eps (kDiag (ψ (ρ s + N₀))) • r i₀ ∈
            U (lam (ψ (ρ s + N₀))) (eps (kDiag (ψ (ρ s + N₀)))) :=
          Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ i₀, Finset.mem_image_of_mem _ hd₀L⟩))
        exact hz_unlit (ψ (ρ s + N₀)) (kDiag (ψ (ρ s + N₀))) _ hmem hs

/-! ### Section 9: Assembly of Parts (b) and (c) of Theorem 10.1 (`thm:closed-cap`) -/

private lemma all_full_bound {n : ℕ} (hn : 1 ≤ n)
    (π : Euc (n + 3) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
    {K : Set (Euc (n + 3))} (hK : IsConvexBody K)
    (hB_body : IsConvexBody (π '' K)) (hB_poly : IsPolytope (π '' K))
    (hfull : ∀ p ∈ vertSet (π '' K), HasFullFiber π K p)
    (hort : ∀ p ∈ vertSet (π '' K), HasFullFiber π K p → HasFiberOrthantTransversal π K p)
    (hcap : ∀ z ∈ K.extremePoints ℝ, π z ∉ vertSet (π '' K) →
      HasCapRadiusBound π K z (Real.arcsin R_const)) :
    illuminationNumber K ≤ 8 * (vertSet (π '' K)).ncard ∧
      (illuminationNumber K < 8 * (vertSet (π '' K)).ncard ∨
        IsAffineProductWithBox (r := 3) K (π '' K)) := by
  by_cases hrig : RigidFibers π K
  · obtain ⟨ι, hbox, hantip⟩ := hrig
    have hp := product_rigidity hn (by decide : 1 ≤ 3) π hπ ι hK hB_body hB_poly hbox hantip
    obtain ⟨_, hb, _⟩ := illuminationNumber_le_of_isAffineProductWithBox
      hn (by decide : 1 ≤ 3) hB_body hB_poly hp
    exact ⟨by simpa using hb, Or.inr hp⟩
  · obtain ⟨ι, L, W, hu, hrel, hne, hr, hc, hs⟩ :=
      full_nonrigid_lists hn π hπ hK hB_body hB_poly hfull hort hrig
    letI : Fintype (vertSet (π '' K)) := hB_poly.extremePoints_finite.fintype
    have hlifts : ∀ p : vertSet (π '' K), ∃ r_p : Euc (n + 3),
        Illuminates (π '' K) (π r_p) p.1 ∧
        ∀ x ∈ π '' K, p.1 ∈ minExposedFace (π '' K) x → Illuminates (π '' K) (π r_p) x := by
      intro p
      obtain ⟨z₀, _, y, _, hp_ill, hface_ill⟩ := exists_vertex_inward_lift hn π hπ hK hB_body hB_poly p.2
      exact ⟨y - z₀, hp_ill, hface_ill⟩
    choose rV hrV_p hrV_face using hlifts
    let W_all : Finset (Euc (n + 3)) := Finset.univ.biUnion fun p : vertSet (π '' K) => W p.1
    have hbound := inward_tilt_general hn π hπ ι hK hB_poly hcap
      (I := vertSet (π '' K)) (fun p => L p.1) rV W_all
      (fun p d hd => hu p.1 p.2 d hd)
      (fun p hp z hz => by
        rcases hrel p hp z hz with ⟨w, hwW, hwill⟩ | ⟨d, hdL, hd_rel⟩
        · exact Or.inl ⟨w, Finset.mem_biUnion.mpr ⟨⟨p, hp⟩, Finset.mem_univ _, hwW⟩, hwill⟩
        · exact Or.inr ⟨hfull p hp, ⟨p, hp⟩, hrV_p ⟨p, hp⟩, d, hdL, hd_rel⟩)
      (fun x hx => by
        obtain ⟨p, q, hpq, hp_f, hq_f⟩ := exists_edge_in_minExposedFace hB_body hB_poly hx.1 hx.2
        refine ⟨{p, q}, ?_, ?_, ?_⟩
        · intro v hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with hvp | hvq
          · rw [hvp]; exact hrV_face p x hx.1 hp_f
          · rw [hvq]; exact hrV_face q x hx.1 hq_f
        · have heq : ({p, q} : Finset (vertSet (π '' K))).biUnion (fun v => L v.1) = L p.1 ∪ L q.1 := by
            ext d; simp
          rw [heq]; exact hne p q hpq
        · have heq : ({p, q} : Finset (vertSet (π '' K))).biUnion (fun v => L v.1) = L p.1 ∪ L q.1 := by
            ext d; simp
          rw [heq]; exact hr p q hpq)
    have hW_le : W_all.card ≤ ∑ p : vertSet (π '' K), (W p.1).card := Finset.card_biUnion_le
    have hsum_lt : (∑ p : vertSet (π '' K), (L p.1).card) + W_all.card <
        8 * (vertSet (π '' K)).ncard := by
      have h1 : (∑ p : vertSet (π '' K), (L p.1).card) + W_all.card ≤
          ∑ p : vertSet (π '' K), ((L p.1).card + (W p.1).card) := by
        rw [Finset.sum_add_distrib]; exact Nat.add_le_add_left hW_le _
      obtain ⟨p₀, hp₀, hp₀_lt⟩ := hs
      have h2 : ∑ p : vertSet (π '' K), ((L p.1).card + (W p.1).card) <
          ∑ _p : vertSet (π '' K), (8 : ℕ) :=
        Finset.sum_lt_sum (fun p _ => hc p.1 p.2) ⟨⟨p₀, hp₀⟩, Finset.mem_univ _, hp₀_lt⟩
      have hcard : (Finset.univ : Finset (vertSet (π '' K))).card = (vertSet (π '' K)).ncard := by
        rw [Finset.card_univ, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      simp only [Finset.sum_const, smul_eq_mul, hcard] at h2
      linarith
    have hlt := lt_of_le_of_lt hbound hsum_lt
    exact ⟨hlt.le, Or.inl hlt⟩

private lemma independent_lower_rank_bound {n : ℕ} (hn : 1 ≤ n)
    (π : Euc (n + 3) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
    {K : Set (Euc (n + 3))} (hK : IsConvexBody K)
    (hB_body : IsConvexBody (π '' K)) (hB_poly : IsPolytope (π '' K))
    (hort : ∀ p ∈ vertSet (π '' K), HasFullFiber π K p → HasFiberOrthantTransversal π K p)
    (hind : ∀ p q : vertSet (π '' K), ¬ HasFullFiber π K p.1 → ¬ HasFullFiber π K q.1 →
      ¬ (polytopeGraph (π '' K)).Adj p q)
    (hcap : ∀ z ∈ K.extremePoints ℝ, π z ∉ vertSet (π '' K) →
      HasCapRadiusBound π K z (Real.arcsin R_const)) :
    illuminationNumber K + {p ∈ vertSet (π '' K) | ¬ HasFullFiber π K p}.ncard ≤
      8 * (vertSet (π '' K)).ncard := by
  obtain ⟨ι⟩ := ker_isometry_3 π hπ
  letI : Fintype (vertSet (π '' K)) := hB_poly.extremePoints_finite.fintype
  -- Standard orthonormal triple `D_std = {e1, e2, e3}` is polar-covering (`max |e_k · n| ≥ 1/√3 > 1/2`)!
  let e1 : Euc 3 := WithLp.toLp 2 ![1, 0, 0]
  let e2 : Euc 3 := WithLp.toLp 2 ![0, 1, 0]
  let e3' : Euc 3 := WithLp.toLp 2 ![0, 0, 1]
  let D_std : Finset (Euc 3) := {e1, e2, e3'}
  have hD_card : D_std.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
  have hD_ne : D_std.Nonempty := ⟨e1, Finset.mem_insert_self _ _⟩
  have hD_unit : ∀ d ∈ D_std, ‖d‖ = 1 := by
    intro d hd
    simp only [D_std, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl <;>
      (rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp [e1, e2, e3'])
  have hD_pol : IsPolarCovering D_std := by
    intro y hy
    have hsq : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
      have := norm_sq_3 y; rw [hy, one_pow] at this; exact this.symm
    by_cases h0 : (1 / 2 : ℝ) < |y 0|
    · exact ⟨e1, Finset.mem_insert_self _ _, by rw [inner_eq_3]; simpa [e1] using h0⟩
    · by_cases h1 : (1 / 2 : ℝ) < |y 1|
      · exact ⟨e2, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), by rw [inner_eq_3]; simpa [e2] using h1⟩
      · refine ⟨e3', Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), ?_⟩
        have hy0 : y 0 ^ 2 ≤ 1 / 4 := by
          have := not_lt.mp h0; rw [← sq_abs]; nlinarith [abs_nonneg (y 0)]
        have hy1 : y 1 ^ 2 ≤ 1 / 4 := by
          have := not_lt.mp h1; rw [← sq_abs]; nlinarith [abs_nonneg (y 1)]
        have hy2 : 1 / 4 < y 2 ^ 2 := by linarith
        have hgt : (1 / 2 : ℝ) < |y 2| := by
          rw [← sq_abs] at hy2; nlinarith [abs_nonneg (y 2)]
        rw [inner_eq_3]; simpa [e3'] using hgt
  -- Build deformed regular hexagonal bipyramids on all full-fiber vertices `S_full` against `D_std`!
  let S_full : Finset (vertSet (π '' K)) := Finset.univ.filter fun p => HasFullFiber π K p.1
  have hf_ex : ∀ p : {p : vertSet (π '' K) // p ∈ S_full},
      ∃ f : Fin 3 → (Euc 3 →ₗ[ℝ] ℝ), HasFiberOrthantTransversalWith π K p.1.1 ι f :=
    fun p => transport_orthantTransversal π ι (hort p.1.1 p.1.2 (Finset.mem_filter.mp p.2).2)
  choose fFull hfFull using hf_ex
  let fAll : vertSet (π '' K) → Fin 3 → (Euc 3 →ₗ[ℝ] ℝ) := fun p =>
    if h : p ∈ S_full then fFull ⟨p, h⟩ else fun _ => 0
  have hfAll_ind : ∀ p ∈ S_full, LinearIndependent ℝ (fAll p) := fun p hp => by
    simp only [fAll, dif_pos hp]; exact (hfFull ⟨p, hp⟩).choose_spec.2.1
  obtain ⟨L_full, hLf_card, hLf_unit, hLf_tr, hLf_D, hLf_pair⟩ :=
    build_bipyramid_family S_full fAll hfAll_ind (fun _ => D_std) (fun _ _ => hD_pol) (fun _ _ => hD_unit)
  -- Fixed ambient lights (`≤ 4` each) on all lower-rank vertices!
  have hW_ex : ∀ p : vertSet (π '' K), ∃ W : Finset (Euc (n + 3)),
      (HasFullFiber π K p.1 → W = ∅) ∧
      (¬ HasFullFiber π K p.1 → W.card ≤ 4 ∧ ∀ z ∈ fiber π K p.1, ∃ w ∈ W, Illuminates K w z) := by
    intro p
    by_cases hf : HasFullFiber π K p.1
    · exact ⟨∅, fun _ => rfl, fun h => absurd hf h⟩
    · obtain ⟨W, hWc, hWcov⟩ := lower_rank_four_fixed_lights hn π hπ ι hK hB_body p.2 hf
      exact ⟨W, fun h => absurd h hf, fun _ => ⟨hWc, hWcov⟩⟩
  choose W_v hWv_full hWv_low using hW_ex
  -- Vertex inward lifts
  have hlifts : ∀ p : vertSet (π '' K), ∃ r_p : Euc (n + 3),
      Illuminates (π '' K) (π r_p) p.1 ∧
      ∀ x ∈ π '' K, p.1 ∈ minExposedFace (π '' K) x → Illuminates (π '' K) (π r_p) x := by
    intro p
    obtain ⟨z₀, _, y, _, hp_ill, hface_ill⟩ := exists_vertex_inward_lift hn π hπ hK hB_body hB_poly p.2
    exact ⟨y - z₀, hp_ill, hface_ill⟩
  choose rV hrV_p hrV_face using hlifts
  let L_v : vertSet (π '' K) → Finset (Euc 3) := fun p =>
    if p ∈ S_full then L_full p else D_std
  let W_all : Finset (Euc (n + 3)) := Finset.univ.biUnion W_v
  have hbound := inward_tilt_general hn π hπ ι hK hB_poly hcap
    (I := vertSet (π '' K)) L_v rV W_all
    (fun p d hd => by
      dsimp only [L_v] at hd
      split_ifs at hd with hp
      · exact hLf_unit p hp d hd
      · exact hD_unit d hd)
    (fun p hp z hz => by
      let pv : vertSet (π '' K) := ⟨p, hp⟩
      by_cases hf : HasFullFiber π K p
      · right
        have hpS : pv ∈ S_full := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
        obtain ⟨Lf, hLf_trans, hLf_eq⟩ := hLf_tr pv hpS
        obtain ⟨z₀, hz₀, _, hbody, htrans⟩ := hfFull ⟨pv, hpS⟩
        have hLf_trans' : IsOrthantTransversal (fFull ⟨pv, hpS⟩) Lf := by
          simpa [fAll, hpS] using hLf_trans
        have hill_set := htrans Lf hLf_trans'
        rw [hLf_eq] at hill_set
        refine ⟨hf, pv, hrV_p pv, ?_⟩
        have hkz : z - z₀ ∈ LinearMap.ker π := by
          rw [LinearMap.mem_ker, map_sub, hz.2, hz₀.2, sub_self]
        let x : Euc 3 := ι.symm ⟨z - z₀, hkz⟩
        have hx_mem : x ∈ ι ⁻¹' fiberInKer π K z₀ := by change z₀ + (ι x).1 ∈ K; simp [x, hz.1]
        by_cases hx_int : x ∈ interior (ι ⁻¹' fiberInKer π K z₀)
        · have hne : (L_full pv).Nonempty := by
            rw [← hLf_eq]; exact ⟨Lf (fun _ => false), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
          obtain ⟨d, hd⟩ := hne
          refine ⟨d, by simp [L_v, hpS, hd], relIlluminates_of_illuminates_fiberInKer π ι hz₀ hz hbody ?_⟩
          apply illuminates_of_mem_interior _ hx_int
          intro h0; have := hLf_unit pv hpS d hd; rw [h0, norm_zero] at this; norm_num at this
        · have hx_fr : x ∈ frontier (ι ⁻¹' fiberInKer π K z₀) := by
            rw [hbody.frontier_eq_sdiff]; exact ⟨hx_mem, hx_int⟩
          obtain ⟨d, hd, hd_ill⟩ := hill_set x hx_fr
          exact ⟨d, by simp [L_v, hpS, hd], relIlluminates_of_illuminates_fiberInKer π ι hz₀ hz hbody hd_ill⟩
      · left
        obtain ⟨w, hw, hwill⟩ := (hWv_low pv hf).2 z hz
        exact ⟨w, Finset.mem_biUnion.mpr ⟨pv, Finset.mem_univ _, hw⟩, hwill⟩)
    (fun x hx => by
      obtain ⟨p, q, hpq, hp_f, hq_f⟩ := exists_edge_in_minExposedFace hB_body hB_poly hx.1 hx.2
      refine ⟨{p, q}, ?_, ?_, ?_⟩
      · intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with hvp | hvq
        · rw [hvp]; exact hrV_face p x hx.1 hp_f
        · rw [hvq]; exact hrV_face q x hx.1 hq_f
      · have heq : ({p, q} : Finset (vertSet (π '' K))).biUnion L_v = L_v p ∪ L_v q := by ext d; simp
        rw [heq]
        by_cases hp : p ∈ S_full
        · obtain ⟨Lf, _, hLf_eq⟩ := hLf_tr p hp
          have hne : (L_full p).Nonempty := by
            rw [← hLf_eq]; exact ⟨Lf (fun _ => false), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
          simp only [L_v, if_pos hp]; exact hne.mono Finset.subset_union_left
        · simp only [L_v, if_neg hp]; exact hD_ne.mono Finset.subset_union_left
      · have heq : ({p, q} : Finset (vertSet (π '' K))).biUnion L_v = L_v p ∪ L_v q := by ext d; simp
        rw [heq]
        by_cases hp : p ∈ S_full
        · by_cases hq : q ∈ S_full
          · simp only [L_v, if_pos hp, if_pos hq]
            exact hLf_pair p hp q hq hpq.ne
          · simp only [L_v, if_pos hp, if_neg hq]
            exact hLf_D p hp
        · by_cases hq : q ∈ S_full
          · simp only [L_v, if_neg hp, if_pos hq, Finset.union_comm]
            exact hLf_D q hq
          · exfalso
            have hp' : ¬ HasFullFiber π K p.1 := fun h => hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have hq' : ¬ HasFullFiber π K q.1 := fun h => hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            exact hind p q hp' hq' hpq)
  -- Budget arithmetic: `(L_v p).card + (W_v p).card + (if ¬ full then 1 else 0) ≤ 8` for every `p`!
  let S_low : Finset (vertSet (π '' K)) := Finset.univ.filter fun p => ¬ HasFullFiber π K p.1
  have hlow_card : S_low.card = {p ∈ vertSet (π '' K) | ¬ HasFullFiber π K p}.ncard := by
    have hfin : {p ∈ vertSet (π '' K) | ¬ HasFullFiber π K p}.Finite :=
      hB_poly.extremePoints_finite.subset fun _ h => h.1
    rw [Set.ncard_eq_toFinset_card _ hfin]
    have heq : S_low.image Subtype.val = hfin.toFinset := by
      ext x; simp only [Finset.mem_image, S_low, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.Finite.mem_toFinset, Set.mem_setOf_eq]
      exact ⟨fun ⟨⟨y, hy⟩, hny, hxy⟩ => hxy ▸ ⟨hy, hny⟩, fun ⟨hx, hnx⟩ => ⟨⟨x, hx⟩, hnx, rfl⟩⟩
    rw [← heq, Finset.card_image_of_injective _ Subtype.val_injective]
  have hW_le : W_all.card ≤ ∑ p : vertSet (π '' K), (W_v p).card := Finset.card_biUnion_le
  have hper : ∀ p : vertSet (π '' K),
      (L_v p).card + (W_v p).card + (if p ∈ S_low then 1 else 0) ≤ 8 := by
    intro p
    by_cases hf : HasFullFiber π K p.1
    · have hpS : p ∈ S_full := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
      have hpL : p ∉ S_low := by simp [S_low, hf]
      simp only [L_v, if_pos hpS, if_neg hpL, hWv_full p hf, Finset.card_empty, add_zero]
      exact hLf_card p hpS
    · have hpS : p ∉ S_full := by simp [S_full, hf]
      have hpL : p ∈ S_low := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
      simp only [L_v, if_neg hpS, if_pos hpL]
      have h1 := (hWv_low p hf).1
      omega
  have hsum : (∑ p : vertSet (π '' K), (L_v p).card) + (∑ p : vertSet (π '' K), (W_v p).card) +
      S_low.card ≤ 8 * (vertSet (π '' K)).ncard := by
    have hcard_low : S_low.card = ∑ p : vertSet (π '' K), if p ∈ S_low then 1 else 0 := by
      simp [Finset.sum_boole]
    rw [hcard_low, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    calc ∑ p : vertSet (π '' K), ((L_v p).card + (W_v p).card + if p ∈ S_low then 1 else 0)
        ≤ ∑ _p : vertSet (π '' K), (8 : ℕ) := Finset.sum_le_sum fun p _ => hper p
      _ = 8 * (vertSet (π '' K)).ncard := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_coe_set_eq,
            Nat.card_eq_fintype_card, mul_comm]
  rw [← hlow_card]
  omega

private lemma two_list_lower_rank_bound {n : ℕ} (hn : 1 ≤ n)
    (π : Euc (n + 3) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
    {K : Set (Euc (n + 3))} (hK : IsConvexBody K)
    (hB_body : IsConvexBody (π '' K)) (hB_poly : IsPolytope (π '' K))
    (hort : ∀ p ∈ vertSet (π '' K), HasFullFiber π K p → HasFiberOrthantTransversal π K p)
    (hlow : ∃ p ∈ vertSet (π '' K), ¬ HasFullFiber π K p)
    {b : ℕ} (hcov : HasTwoListBaseCover (π '' K) b)
    (hcap : ∀ z ∈ K.extremePoints ℝ, π z ∉ vertSet (π '' K) →
      HasCapRadiusBound π K z (Real.arcsin R_const)) :
    illuminationNumber K < 8 * (vertSet (π '' K)).ncard + 4 * b := by
  obtain ⟨ι⟩ := ker_isometry_3 π hπ
  letI : Fintype (vertSet (π '' K)) := hB_poly.extremePoints_finite.fintype
  obtain ⟨vColor, vDir, eColor, eDir, hvDir_ill, hcov_nv⟩ := hcov
  -- Lift all base directions `vDir` and `eDir` via surjectivity of `π`
  have hvLift : ∀ p : vertSet (π '' K), ∃ r : Euc (n + 3), π r = vDir p := fun p => hπ (vDir p)
  choose rV hrV using hvLift
  have heLift : ∀ j : Fin b, ∃ r : Euc (n + 3), π r = eDir j := fun j => hπ (eDir j)
  choose rE hrE using heLift
  let S_full : Finset (vertSet (π '' K)) := Finset.univ.filter fun p => HasFullFiber π K p.1
  have hf_ex : ∀ p : {p : vertSet (π '' K) // p ∈ S_full},
      ∃ f : Fin 3 → (Euc 3 →ₗ[ℝ] ℝ), HasFiberOrthantTransversalWith π K p.1.1 ι f :=
    fun p => transport_orthantTransversal π ι (hort p.1.1 p.1.2 (Finset.mem_filter.mp p.2).2)
  choose fFull hfFull using hf_ex
  let fAll : vertSet (π '' K) → Fin 3 → (Euc 3 →ₗ[ℝ] ℝ) := fun p =>
    if h : p ∈ S_full then fFull ⟨p, h⟩ else fun _ => 0
  have hfAll_ind : ∀ p ∈ S_full, LinearIndependent ℝ (fAll p) := fun p hp => by
    simp only [fAll, dif_pos hp]; exact (hfFull ⟨p, hp⟩).choose_spec.2.1
  -- Check whether SOME lower-rank vertex admits `≤ 3` fixed ambient lights covering its entire fiber!
  by_cases hex3 : ∃ p₀ : vertSet (π '' K), ¬ HasFullFiber π K p₀.1 ∧
      ∃ W₀ : Finset (Euc (n + 3)), W₀.card ≤ 3 ∧
        ∀ z ∈ fiber π K p₀.1, ∃ w ∈ W₀, Illuminates K w z
  · -- Case A: Single-scale `inward_tilt_general` with unrotated `(schutteT0, schutteT1)`!
    obtain ⟨p₀, hp₀_low, W₀, hW₀_card, hW₀_cov⟩ := hex3
    let T : Bool → Finset (Euc 3) := fun c => if c then schutteT1 else schutteT0
    have hT_unit : ∀ c, ∀ d ∈ T c, ‖d‖ = 1 := fun c => by cases c; exact schutteT0_unit; exact schutteT1_unit
    have hT_card : ∀ c, (T c).card ≤ 4 := fun c => by cases c; exact schutteT0_card_le; exact schutteT1_card_le
    have hT_pol : ∀ c, IsPolarCovering (T c) := fun c => by
      cases c; exact schutteT0_polar_covering; exact schutteT1_polar_covering
    have hT_ne : ∀ c, (T c).Nonempty := fun c => by
      cases c
      · exact ⟨WithLp.toLp 2 ![-(24 / 145 : ℝ), 143 / 145, 0], by simp [T, schutteT0]⟩
      · exact ⟨WithLp.toLp 2 ![-(24 / 145 : ℝ), -(143 / 145), 0], by simp [T, schutteT1]⟩
    obtain ⟨L_full, hLf_card, hLf_unit, hLf_tr, hLf_D, hLf_pair⟩ :=
      build_bipyramid_family S_full fAll hfAll_ind (fun p => T (!(vColor p)))
        (fun p _ => hT_pol _) (fun p _ => hT_unit _)
    have hW_ex : ∀ p : vertSet (π '' K), ∃ W : Finset (Euc (n + 3)),
        (HasFullFiber π K p.1 → W = ∅) ∧
        (p = p₀ → W = W₀) ∧
        (¬ HasFullFiber π K p.1 → W.card ≤ 4 ∧ ∀ z ∈ fiber π K p.1, ∃ w ∈ W, Illuminates K w z) := by
      intro p
      by_cases hpe : p = p₀
      · subst hpe
        exact ⟨W₀, fun hf => absurd hf hp₀_low, fun _ => rfl, fun _ => ⟨by omega, hW₀_cov⟩⟩
      · by_cases hf : HasFullFiber π K p.1
        · exact ⟨∅, fun _ => rfl, fun h => absurd h hpe, fun h => absurd hf h⟩
        · obtain ⟨W, hWc, hWcov⟩ := lower_rank_four_fixed_lights hn π hπ ι hK hB_body p.2 hf
          exact ⟨W, fun h => absurd h hf, fun h => absurd h hpe, fun _ => ⟨hWc, hWcov⟩⟩
    choose W_v hWv_full hWv_p0 hWv_low using hW_ex
    let L_occ : vertSet (π '' K) ⊕ Fin b → Finset (Euc 3) := fun o =>
      match o with
      | Sum.inl p => if p ∈ S_full then L_full p else T (vColor p)
      | Sum.inr j => T (eColor j)
    let r_occ : vertSet (π '' K) ⊕ Fin b → Euc (n + 3) := fun o =>
      match o with
      | Sum.inl p => rV p
      | Sum.inr j => rE j
    let W_all : Finset (Euc (n + 3)) := Finset.univ.biUnion W_v
    have hbound := inward_tilt_general hn π hπ ι hK hB_poly hcap
      (I := vertSet (π '' K) ⊕ Fin b) L_occ r_occ W_all
      (fun o d hd => by
        rcases o with p | j
        · dsimp only [L_occ] at hd
          split_ifs at hd with hp
          · exact hLf_unit p hp d hd
          · exact hT_unit _ d hd
        · exact hT_unit _ d hd)
      (fun p hp z hz => by
        let pv : vertSet (π '' K) := ⟨p, hp⟩
        by_cases hf : HasFullFiber π K p
        · right
          have hpS : pv ∈ S_full := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
          obtain ⟨Lf, hLf_trans, hLf_eq⟩ := hLf_tr pv hpS
          obtain ⟨z₀, hz₀, _, hbody, htrans⟩ := hfFull ⟨pv, hpS⟩
          have hill_set := htrans Lf (by simpa [fAll, hpS] using hLf_trans)
          rw [hLf_eq] at hill_set
          refine ⟨hf, Sum.inl pv, by simpa [r_occ, hrV] using hvDir_ill pv, ?_⟩
          have hkz : z - z₀ ∈ LinearMap.ker π := by
            rw [LinearMap.mem_ker, map_sub, hz.2, hz₀.2, sub_self]
          let x : Euc 3 := ι.symm ⟨z - z₀, hkz⟩
          have hx_mem : x ∈ ι ⁻¹' fiberInKer π K z₀ := by change z₀ + (ι x).1 ∈ K; simp [x, hz.1]
          by_cases hx_int : x ∈ interior (ι ⁻¹' fiberInKer π K z₀)
          · have hne : (L_full pv).Nonempty := by
              rw [← hLf_eq]; exact ⟨Lf (fun _ => false), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
            obtain ⟨d, hd⟩ := hne
            refine ⟨d, by simp [L_occ, hpS, hd], relIlluminates_of_illuminates_fiberInKer π ι hz₀ hz hbody ?_⟩
            apply illuminates_of_mem_interior _ hx_int
            intro h0; have := hLf_unit pv hpS d hd; rw [h0, norm_zero] at this; norm_num at this
          · have hx_fr : x ∈ frontier (ι ⁻¹' fiberInKer π K z₀) := by
              rw [hbody.frontier_eq_sdiff]; exact ⟨hx_mem, hx_int⟩
            obtain ⟨d, hd, hd_ill⟩ := hill_set x hx_fr
            exact ⟨d, by simp [L_occ, hpS, hd], relIlluminates_of_illuminates_fiberInKer π ι hz₀ hz hbody hd_ill⟩
        · left
          obtain ⟨w, hw, hwill⟩ := (hWv_low pv hf).2 z hz
          exact ⟨w, Finset.mem_biUnion.mpr ⟨pv, Finset.mem_univ _, hw⟩, hwill⟩)
      (fun x hx => by
        -- Pick one color-`false` and one color-`true` serving occurrence from `hcov_nv`!
        have hpick_c : ∀ c : Bool, ∃ o : vertSet (π '' K) ⊕ Fin b,
            (match o with | Sum.inl p => vColor p = c | Sum.inr j => eColor j = c) ∧
            Illuminates (π '' K) (π (r_occ o)) x := fun c => by
          rcases hcov_nv x hx c with ⟨p, hpc, hpi⟩ | ⟨j, hjc, hji⟩
          · exact ⟨Sum.inl p, hpc, by simpa [r_occ, hrV] using hpi⟩
          · exact ⟨Sum.inr j, hjc, by simpa [r_occ, hrE] using hji⟩
        obtain ⟨o₀, ho₀c, ho₀_ill⟩ := hpick_c false
        obtain ⟨o₁, ho₁c, ho₁_ill⟩ := hpick_c true
        refine ⟨{o₀, o₁}, ?_, ?_, ?_⟩
        · intro o ho; simp only [Finset.mem_insert, Finset.mem_singleton] at ho
          rcases ho with rfl | rfl; exact ho₀_ill; exact ho₁_ill
        · have heq : ({o₀, o₁} : Finset _).biUnion L_occ = L_occ o₀ ∪ L_occ o₁ := by ext d; simp
          rw [heq]
          have hne0 : (L_occ o₀).Nonempty := by
            rcases o₀ with p | j
            · dsimp only [L_occ]; split_ifs with hp
              · obtain ⟨Lf, _, hLf_eq⟩ := hLf_tr p hp
                rw [← hLf_eq]; exact ⟨Lf (fun _ => false), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
              · exact hT_ne _
            · exact hT_ne _
          exact hne0.mono Finset.subset_union_left
        · have heq : ({o₀, o₁} : Finset _).biUnion L_occ = L_occ o₀ ∪ L_occ o₁ := by ext d; simp
          rw [heq]
          rcases o₀ with p | j <;> rcases o₁ with q | k
          · simp only at ho₀c ho₁c
            have hpq : p ≠ q := fun h => by rw [h, ho₁c] at ho₀c; cases ho₀c
            dsimp only [L_occ]
            by_cases hp : p ∈ S_full <;> by_cases hq : q ∈ S_full
            · rw [if_pos hp, if_pos hq]; exact hLf_pair p hp q hq hpq
            · rw [if_pos hp, if_neg hq, ho₁c]
              have h := hLf_D p hp; rw [ho₀c] at h; exact h
            · rw [if_neg hp, if_pos hq, ho₀c, Finset.union_comm]
              have h := hLf_D q hq; rw [ho₁c] at h; exact h
            · rw [if_neg hp, if_neg hq, ho₀c, ho₁c]; exact schutte_union_inradius
          · simp only at ho₀c ho₁c
            dsimp only [L_occ]
            by_cases hp : p ∈ S_full
            · rw [if_pos hp, ho₁c]; have h := hLf_D p hp; rw [ho₀c] at h; exact h
            · rw [if_neg hp, ho₀c, ho₁c]; exact schutte_union_inradius
          · simp only at ho₀c ho₁c
            dsimp only [L_occ]
            by_cases hq : q ∈ S_full
            · rw [if_pos hq, ho₀c, Finset.union_comm]; have h := hLf_D q hq; rw [ho₁c] at h; exact h
            · rw [if_neg hq, ho₀c, ho₁c]; exact schutte_union_inradius
          · simp only at ho₀c ho₁c
            dsimp only [L_occ]; rw [ho₀c, ho₁c]; exact schutte_union_inradius)
    -- Strict budget arithmetic: `p₀` uses `≤ 4 + 3 = 7 < 8`, all others `≤ 8`, extras `≤ 4`!
    have hsum_occ : ∑ o : vertSet (π '' K) ⊕ Fin b, (L_occ o).card =
        (∑ p : vertSet (π '' K), (L_occ (Sum.inl p)).card) + ∑ j : Fin b, (L_occ (Sum.inr j)).card :=
      Fintype.sum_sum_type _
    have hW_le : W_all.card ≤ ∑ p : vertSet (π '' K), (W_v p).card := Finset.card_biUnion_le
    have hE_le : ∑ j : Fin b, (L_occ (Sum.inr j)).card ≤ 4 * b := by
      calc ∑ j : Fin b, (L_occ (Sum.inr j)).card
          ≤ ∑ _j : Fin b, (4 : ℕ) := Finset.sum_le_sum fun j _ => hT_card (eColor j)
        _ = 4 * b := by simp [mul_comm]
    have hV_lt : ∑ p : vertSet (π '' K), ((L_occ (Sum.inl p)).card + (W_v p).card) <
        8 * (vertSet (π '' K)).ncard := by
      have hper : ∀ p : vertSet (π '' K), (L_occ (Sum.inl p)).card + (W_v p).card ≤ 8 := fun p => by
        dsimp only [L_occ]
        by_cases hf : HasFullFiber π K p.1
        · have hpS : p ∈ S_full := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
          rw [if_pos hpS, hWv_full p hf, Finset.card_empty, add_zero]; exact hLf_card p hpS
        · have hpS : p ∉ S_full := by simp [S_full, hf]
          rw [if_neg hpS]; have := hT_card (vColor p); have := (hWv_low p hf).1; omega
      have hlt0 : (L_occ (Sum.inl p₀)).card + (W_v p₀).card < 8 := by
        have hpS : p₀ ∉ S_full := by simp [S_full, hp₀_low]
        dsimp only [L_occ]; rw [if_neg hpS, hWv_p0 p₀ rfl]
        have := hT_card (vColor p₀); omega
      have hsum_lt := Finset.sum_lt_sum (fun p _ => hper p) ⟨p₀, Finset.mem_univ _, hlt0⟩
      have hcard : (Finset.univ : Finset (vertSet (π '' K))).card = (vertSet (π '' K)).ncard := by
        rw [Finset.card_univ, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      simpa [Finset.sum_const, smul_eq_mul, hcard, mul_comm] using hsum_lt
    rw [hsum_occ] at hbound
    rw [Finset.sum_add_distrib] at hV_lt
    omega
  · -- Case B: Every lower-rank vertex is a 2D parallelogram! Use two-scale `(λ, ε)` at one `p₀`!
    push Not at hex3
    obtain ⟨p₀_val, hp₀_mem, hp₀_low⟩ := hlow
    let p₀ : vertSet (π '' K) := ⟨p₀_val, hp₀_mem⟩
    have hpar_p0 := lower_rank_fixed_lights hn π hπ ι hK hB_body hp₀_mem hp₀_low
    have hdiag_data : ∃ (c₀ : Euc (n + 3)) (u_diag : Euc 3) (W₀ : Finset (Euc (n + 3))),
        c₀ ∈ fiber π K p₀.1 ∧ ‖u_diag‖ = 1 ∧ W₀.card ≤ 3 ∧
        (∀ z ∈ fiber π K p₀.1, z ≠ c₀ → ∃ w ∈ W₀, Illuminates K w z) ∧
        (∀ y ∈ interior K, ∀ lam : ℝ, 0 < lam →
          Illuminates K ((ι u_diag).1 + lam • (y - c₀)) c₀) := by
      rcases hpar_p0 with ⟨W₀, hW₀c, hW₀cov⟩ | h
      · obtain ⟨z, hz, hno⟩ := hex3 p₀ hp₀_low W₀ hW₀c
        obtain ⟨w, hw, hwill⟩ := hW₀cov z hz
        exact absurd hwill (hno w hw)
      · exact h
    obtain ⟨c₀, u_diag, W₀, hc₀_fib, hu_diag_unit, hW₀_card, hW₀_cov, hdiag_ill⟩ := hdiag_data
    -- Rotate `(schutteT0, schutteT1)` by Householder isometry `U` so `u_diag ∈ T (vColor p₀)`!
    let t_pick : Euc 3 :=
      if vColor p₀ then WithLp.toLp 2 ![-(24 / 145 : ℝ), -(143 / 145), 0]
      else WithLp.toLp 2 ![-(24 / 145 : ℝ), 143 / 145, 0]
    have ht_pick_mem : t_pick ∈ (if vColor p₀ then schutteT1 else schutteT0) := by
      cases h : vColor p₀ <;> simp [t_pick, h, schutteT0, schutteT1]
    have ht_pick_unit : ‖t_pick‖ = 1 := by
      cases h : vColor p₀
      · exact schutteT0_unit _ (by simpa [h] using ht_pick_mem)
      · exact schutteT1_unit _ (by simpa [h] using ht_pick_mem)
    obtain ⟨U, hU_eq⟩ := householder_unit_to_unit t_pick u_diag ht_pick_unit hu_diag_unit
    let T : Bool → Finset (Euc 3) := fun c => (if c then schutteT1 else schutteT0).image U
    have hT_unit : ∀ c, ∀ d ∈ T c, ‖d‖ = 1 := fun c d hd => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hd
      rw [U.norm_map]; cases c; exact schutteT0_unit u hu; exact schutteT1_unit u hu
    have hT_card : ∀ c, (T c).card ≤ 4 := fun c =>
      Finset.card_image_le.trans (by cases c; exact schutteT0_card_le; exact schutteT1_card_le)
    have hT_pol : ∀ c, IsPolarCovering (T c) := fun c =>
      isPolarCovering_image_isometry U (by cases c; exact schutteT0_polar_covering; exact schutteT1_polar_covering)
    have hT_ne : ∀ c, (T c).Nonempty := fun c => by
      cases c
      · exact ⟨U (WithLp.toLp 2 ![-(24 / 145 : ℝ), 143 / 145, 0]),
          Finset.mem_image_of_mem U (by simp [schutteT0])⟩
      · exact ⟨U (WithLp.toLp 2 ![-(24 / 145 : ℝ), -(143 / 145), 0]),
          Finset.mem_image_of_mem U (by simp [schutteT1])⟩
    have hT_union : R_const < centeredInradius (T false ∪ T true) := by
      have heq : T false ∪ T true = (schutteT0 ∪ schutteT1).image U := by
        ext d; simp [T, Finset.image_union]
      rw [heq, centeredInradius_image_isometry]; exact schutte_union_inradius
    have hu_in_T : u_diag ∈ T (vColor p₀) := by
      rw [← hU_eq]; exact Finset.mem_image_of_mem U ht_pick_mem
    -- Construct inward lift `r₀ = y₀ - c₀` with `y₀ ∈ interior K` and `π r₀ = t₀ • vDir p₀` (`t₀ > 0`)!
    obtain ⟨_, t₀, ht₀_pos, ht₀_int⟩ := hvDir_ill p₀
    obtain ⟨y₀, hy₀_int, hy₀_π⟩ := exists_interior_preimage π hK ht₀_int
    let r₀ : Euc (n + 3) := y₀ - c₀
    have hr₀_π : π r₀ = t₀ • vDir p₀ := by
      dsimp [r₀]; rw [map_sub, hy₀_π, hc₀_fib.2, add_sub_cancel_left]
    have hr₀_ill_iff : ∀ x : Euc n, Illuminates (π '' K) (π r₀) x ↔ Illuminates (π '' K) (vDir p₀) x :=
      fun x => by rw [hr₀_π]; exact illuminates_smul_iff ht₀_pos
    -- Build deformed regular hexagonal bipyramids on `S_full` against `T (!(vColor p))`!
    obtain ⟨L_full, hLf_card, hLf_unit, hLf_tr, hLf_D, hLf_pair⟩ :=
      build_bipyramid_family S_full fAll hfAll_ind (fun p => T (!(vColor p)))
        (fun p _ => hT_pol _) (fun p _ => hT_unit _)
    have hW_ex : ∀ p : vertSet (π '' K), ∃ W : Finset (Euc (n + 3)),
        (HasFullFiber π K p.1 → W = ∅) ∧
        (p = p₀ → W = W₀) ∧
        (p ≠ p₀ → ¬ HasFullFiber π K p.1 → W.card ≤ 4 ∧ ∀ z ∈ fiber π K p.1, ∃ w ∈ W, Illuminates K w z) := by
      intro p
      by_cases hpe : p = p₀
      · subst hpe
        exact ⟨W₀, fun hf => absurd hf hp₀_low, fun _ => rfl, fun h => absurd rfl h⟩
      · by_cases hf : HasFullFiber π K p.1
        · exact ⟨∅, fun _ => rfl, fun h => absurd h hpe, fun _ h => absurd hf h⟩
        · obtain ⟨W, hWc, hWcov⟩ := lower_rank_four_fixed_lights hn π hπ ι hK hB_body p.2 hf
          exact ⟨W, fun h => absurd h hf, fun h => absurd h hpe, fun _ _ => ⟨hWc, hWcov⟩⟩
    choose W_v hWv_full hWv_p0 hWv_low using hW_ex
    let L_occ : vertSet (π '' K) ⊕ Fin b → Finset (Euc 3) := fun o =>
      match o with
      | Sum.inl p =>
          if p = p₀ then (T (vColor p₀)).erase u_diag
          else if p ∈ S_full then L_full p else T (vColor p)
      | Sum.inr j => T (eColor j)
    let r_occ : vertSet (π '' K) ⊕ Fin b → Euc (n + 3) := fun o =>
      match o with
      | Sum.inl p => if p = p₀ then r₀ else rV p
      | Sum.inr j => rE j
    let W_all : Finset (Euc (n + 3)) := Finset.univ.biUnion W_v
    have hbound := inward_tilt_two_scale hn π hπ ι hK hB_poly hcap
      (I := vertSet (π '' K) ⊕ Fin b) L_occ r_occ W_all
      p₀.1 u_diag r₀ hu_diag_unit ((hr₀_ill_iff p₀.1).mpr (hvDir_ill p₀))
      (fun o d hd => by
        rcases o with p | j
        · dsimp only [L_occ] at hd
          split_ifs at hd with hpe hp
          · exact hT_unit _ d (Finset.mem_of_mem_erase hd)
          · exact hLf_unit p hp d hd
          · exact hT_unit _ d hd
        · exact hT_unit _ d hd)
      (fun lam hlam z hz => by
        by_cases hzc : z = c₀
        · right; rw [hzc]; exact hdiag_ill y₀ hy₀_int lam hlam
        · left
          obtain ⟨w, hw, hwill⟩ := hW₀_cov z hz hzc
          exact ⟨w, Finset.mem_biUnion.mpr ⟨p₀, Finset.mem_univ _, by rw [hWv_p0 p₀ rfl]; exact hw⟩, hwill⟩)
      (fun p hp hp_ne z hz => by
        let pv : vertSet (π '' K) := ⟨p, hp⟩
        have hpv_ne : pv ≠ p₀ := fun h => hp_ne (congrArg Subtype.val h)
        by_cases hf : HasFullFiber π K p
        · right
          have hpS : pv ∈ S_full := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
          obtain ⟨Lf, hLf_trans, hLf_eq⟩ := hLf_tr pv hpS
          obtain ⟨z₀, hz₀, _, hbody, htrans⟩ := hfFull ⟨pv, hpS⟩
          have hill_set := htrans Lf (by simpa [fAll, hpS] using hLf_trans)
          rw [hLf_eq] at hill_set
          refine ⟨hf, Sum.inl pv, by simpa [r_occ, hpv_ne, hrV] using hvDir_ill pv, ?_⟩
          have hkz : z - z₀ ∈ LinearMap.ker π := by
            rw [LinearMap.mem_ker, map_sub, hz.2, hz₀.2, sub_self]
          let x : Euc 3 := ι.symm ⟨z - z₀, hkz⟩
          have hx_mem : x ∈ ι ⁻¹' fiberInKer π K z₀ := by change z₀ + (ι x).1 ∈ K; simp [x, hz.1]
          by_cases hx_int : x ∈ interior (ι ⁻¹' fiberInKer π K z₀)
          · have hne : (L_full pv).Nonempty := by
              rw [← hLf_eq]; exact ⟨Lf (fun _ => false), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
            obtain ⟨d, hd⟩ := hne
            refine ⟨d, by simp [L_occ, hpv_ne, hpS, hd],
              relIlluminates_of_illuminates_fiberInKer π ι hz₀ hz hbody ?_⟩
            apply illuminates_of_mem_interior _ hx_int
            intro h0; have := hLf_unit pv hpS d hd; rw [h0, norm_zero] at this; norm_num at this
          · have hx_fr : x ∈ frontier (ι ⁻¹' fiberInKer π K z₀) := by
              rw [hbody.frontier_eq_sdiff]; exact ⟨hx_mem, hx_int⟩
            obtain ⟨d, hd, hd_ill⟩ := hill_set x hx_fr
            exact ⟨d, by simp [L_occ, hpv_ne, hpS, hd],
              relIlluminates_of_illuminates_fiberInKer π ι hz₀ hz hbody hd_ill⟩
        · left
          obtain ⟨w, hw, hwill⟩ := (hWv_low pv hpv_ne hf).2 z hz
          exact ⟨w, Finset.mem_biUnion.mpr ⟨pv, Finset.mem_univ _, hw⟩, hwill⟩)
      (fun x hx => by
        have hpick_c : ∀ c : Bool, ∃ o : vertSet (π '' K) ⊕ Fin b,
            (match o with | Sum.inl p => vColor p = c | Sum.inr j => eColor j = c) ∧
            Illuminates (π '' K) (π (r_occ o)) x := fun c => by
          rcases hcov_nv x hx c with ⟨p, hpc, hpi⟩ | ⟨j, hjc, hji⟩
          · refine ⟨Sum.inl p, hpc, ?_⟩
            dsimp only [r_occ]; split_ifs with hpe
            · subst hpe; exact (hr₀_ill_iff x).mpr hpi
            · rwa [hrV]
          · exact ⟨Sum.inr j, hjc, by simpa [r_occ, hrE] using hji⟩
        obtain ⟨o₀, ho₀c, ho₀_ill⟩ := hpick_c false
        obtain ⟨o₁, ho₁c, ho₁_ill⟩ := hpick_c true
        let useSpec : Bool := decide (o₀ = Sum.inl p₀ ∨ o₁ = Sum.inl p₀)
        let L_full_or_T : vertSet (π '' K) ⊕ Fin b → Finset (Euc 3) := fun o =>
          match o with
          | Sum.inl p => if p ∈ S_full then L_full p else T (vColor p)
          | Sum.inr j => T (eColor j)
        have hM_eq : ({o₀, o₁} : Finset _).biUnion L_occ ∪ (if useSpec then {u_diag} else ∅) =
            L_full_or_T o₀ ∪ L_full_or_T o₁ := by
          have hbi : ({o₀, o₁} : Finset _).biUnion L_occ = L_occ o₀ ∪ L_occ o₁ := by ext d; simp
          rw [hbi]
          have hp0_notS : p₀ ∉ S_full := fun h => hp₀_low (Finset.mem_filter.mp h).2
          have ho_ne : o₀ ≠ o₁ := by
            intro h
            rcases o₀ with p | j <;> rcases o₁ with q | k
            · cases h; exact Bool.false_ne_true (ho₀c.symm.trans ho₁c)
            · cases h
            · cases h
            · cases h; exact Bool.false_ne_true (ho₀c.symm.trans ho₁c)
          have hL_ne : ∀ o, o ≠ Sum.inl p₀ → L_occ o = L_full_or_T o := by
            intro o ho
            rcases o with q | k
            · have hq : q ≠ p₀ := fun h => ho (congrArg Sum.inl h)
              simp only [L_occ, L_full_or_T, if_neg hq]
            · rfl
          by_cases h0 : o₀ = Sum.inl p₀
          · subst h0
            have huse : useSpec = true := decide_eq_true (Or.inl rfl)
            have hL0 : L_occ (Sum.inl p₀) = (T (vColor p₀)).erase u_diag := by simp only [L_occ, ↓reduceIte]
            have hL0' : L_full_or_T (Sum.inl p₀) = T (vColor p₀) := by simp only [L_full_or_T, if_neg hp0_notS]
            rw [huse, if_pos rfl, hL0, hL0', hL_ne o₁ ho_ne.symm]
            ext d; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
            constructor
            · rintro ((⟨_, hd⟩ | hd) | rfl); exact Or.inl hd; exact Or.inr hd; exact Or.inl hu_in_T
            · rintro (hd | hd)
              · by_cases hdu : d = u_diag; exact Or.inr hdu; exact Or.inl (Or.inl ⟨hdu, hd⟩)
              · exact Or.inl (Or.inr hd)
          · by_cases h1 : o₁ = Sum.inl p₀
            · subst h1
              have huse : useSpec = true := decide_eq_true (Or.inr rfl)
              have hL1 : L_occ (Sum.inl p₀) = (T (vColor p₀)).erase u_diag := by simp only [L_occ, ↓reduceIte]
              have hL1' : L_full_or_T (Sum.inl p₀) = T (vColor p₀) := by simp only [L_full_or_T, if_neg hp0_notS]
              rw [huse, if_pos rfl, hL_ne o₀ h0, hL1, hL1']
              ext d; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
              constructor
              · rintro ((hd | ⟨_, hd⟩) | rfl); exact Or.inl hd; exact Or.inr hd; exact Or.inr hu_in_T
              · rintro (hd | hd)
                · exact Or.inl (Or.inl hd)
                · by_cases hdu : d = u_diag; exact Or.inr hdu; exact Or.inl (Or.inr ⟨hdu, hd⟩)
            · have huse : useSpec = false := decide_eq_false (by push Not; exact ⟨h0, h1⟩)
              rw [huse, if_neg Bool.false_ne_true, Finset.union_empty, hL_ne o₀ h0, hL_ne o₁ h1]
        refine ⟨{o₀, o₁}, useSpec, ?_, ?_, ?_, ?_⟩
        · intro o ho; simp only [Finset.mem_insert, Finset.mem_singleton] at ho
          rcases ho with rfl | rfl; exact ho₀_ill; exact ho₁_ill
        · intro huse
          have hdisj : o₀ = Sum.inl p₀ ∨ o₁ = Sum.inl p₀ := of_decide_eq_true huse
          rcases hdisj with rfl | rfl
          · simpa [r_occ] using ho₀_ill
          · simpa [r_occ] using ho₁_ill
        · rw [hM_eq]
          have hne0 : (L_full_or_T o₀).Nonempty := by
            rcases o₀ with p | j
            · dsimp only [L_full_or_T]; split_ifs with hp
              · obtain ⟨Lf, _, hLf_eq⟩ := hLf_tr p hp
                rw [← hLf_eq]; exact ⟨Lf (fun _ => false), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
              · exact hT_ne _
            · exact hT_ne _
          exact hne0.mono Finset.subset_union_left
        · rw [hM_eq]
          rcases o₀ with p | j <;> rcases o₁ with q | k
          · simp only at ho₀c ho₁c
            have hpq : p ≠ q := fun h => by rw [h, ho₁c] at ho₀c; cases ho₀c
            dsimp only [L_full_or_T]
            by_cases hp : p ∈ S_full <;> by_cases hq : q ∈ S_full
            · rw [if_pos hp, if_pos hq]; exact hLf_pair p hp q hq hpq
            · rw [if_pos hp, if_neg hq, ho₁c]; have h := hLf_D p hp; rw [ho₀c] at h; exact h
            · rw [if_neg hp, if_pos hq, ho₀c, Finset.union_comm]; have h := hLf_D q hq; rw [ho₁c] at h; exact h
            · rw [if_neg hp, if_neg hq, ho₀c, ho₁c]; exact hT_union
          · simp only at ho₀c ho₁c; dsimp only [L_full_or_T]
            by_cases hp : p ∈ S_full
            · rw [if_pos hp, ho₁c]; have h := hLf_D p hp; rw [ho₀c] at h; exact h
            · rw [if_neg hp, ho₀c, ho₁c]; exact hT_union
          · simp only at ho₀c ho₁c; dsimp only [L_full_or_T]
            by_cases hq : q ∈ S_full
            · rw [if_pos hq, ho₀c, Finset.union_comm]; have h := hLf_D q hq; rw [ho₁c] at h; exact h
            · rw [if_neg hq, ho₀c, ho₁c]; exact hT_union
          · simp only at ho₀c ho₁c; dsimp only [L_full_or_T]; rw [ho₀c, ho₁c]; exact hT_union)
    -- Strict budget arithmetic: `p₀` uses `≤ 3 + 1 + 3 = 7 < 8`, all others `≤ 8`, extras `≤ 4`!
    have hsum_occ : ∑ o : vertSet (π '' K) ⊕ Fin b, (L_occ o).card =
        (∑ p : vertSet (π '' K), (L_occ (Sum.inl p)).card) + ∑ j : Fin b, (L_occ (Sum.inr j)).card :=
      Fintype.sum_sum_type _
    have hW_le : W_all.card ≤ ∑ p : vertSet (π '' K), (W_v p).card := Finset.card_biUnion_le
    have hE_le : ∑ j : Fin b, (L_occ (Sum.inr j)).card ≤ 4 * b := by
      calc ∑ j : Fin b, (L_occ (Sum.inr j)).card
          ≤ ∑ _j : Fin b, (4 : ℕ) := Finset.sum_le_sum fun j _ => hT_card (eColor j)
        _ = 4 * b := by simp [mul_comm]
    have hV_lt : (∑ p : vertSet (π '' K), ((L_occ (Sum.inl p)).card + (W_v p).card)) + 1 <
        8 * (vertSet (π '' K)).ncard := by
      have hper : ∀ p : vertSet (π '' K),
          (L_occ (Sum.inl p)).card + (W_v p).card + (if p = p₀ then 1 else 0) ≤ 8 := fun p => by
        dsimp only [L_occ]
        by_cases hpe : p = p₀
        · rw [hpe, if_pos rfl, if_pos rfl, hWv_p0 p₀ rfl, Finset.card_erase_of_mem hu_in_T]
          have := hT_card (vColor p₀); omega
        · rw [if_neg hpe, if_neg hpe, add_zero]
          by_cases hf : HasFullFiber π K p.1
          · have hpS : p ∈ S_full := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
            rw [if_pos hpS, hWv_full p hf, Finset.card_empty, add_zero]; exact hLf_card p hpS
          · have hpS : p ∉ S_full := by simp [S_full, hf]
            rw [if_neg hpS]; have := hT_card (vColor p); have := (hWv_low p hpe hf).1; omega
      have hlt0 : (L_occ (Sum.inl p₀)).card + (W_v p₀).card + (if p₀ = p₀ then 1 else 0) < 8 := by
        dsimp only [L_occ]
        rw [if_pos rfl, if_pos rfl, hWv_p0 p₀ rfl, Finset.card_erase_of_mem hu_in_T]
        have := hT_card (vColor p₀); omega
      have hsum_lt := Finset.sum_lt_sum (fun p _ => hper p) ⟨p₀, Finset.mem_univ _, hlt0⟩
      have hcard : (Finset.univ : Finset (vertSet (π '' K))).card = (vertSet (π '' K)).ncard := by
        rw [Finset.card_univ, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      have hsum1 : ∑ p : vertSet (π '' K), (if p = p₀ then (1 : ℕ) else 0) = 1 := by
        simp
      rw [Finset.sum_add_distrib, hsum1] at hsum_lt
      simpa [Finset.sum_const, smul_eq_mul, hcard, mul_comm] using hsum_lt
    rw [hsum_occ] at hbound
    rw [Finset.sum_add_distrib] at hV_lt
    omega

private lemma compare_to_cube {n : ℕ} (hn : 1 ≤ n)
    {K : Set (Euc (n + 3))} {B : Set (Euc n)}
    (hB : IsConvexBody B) (hpoly : IsPolytope B)
    {b : ℕ}
    (hbound : illuminationNumber K ≤ 8 * (vertSet B).ncard + 4 * b)
    (hstrict : illuminationNumber K < 8 * (vertSet B).ncard + 4 * b ∨
      (b = 0 ∧ IsAffineProductWithBox (r := 3) K B))
    (hbudget : 2 * (vertSet B).ncard + b ≤ 2 * 2 ^ n) :
    illuminationNumber K ≤ 2 ^ (n + 3) ∧
      (illuminationNumber K = 2 ^ (n + 3) ↔ IsParallelotope K) := by
  have hv : (vertSet B).ncard ≤ 2 ^ n := by omega
  have hp : 2 ^ (n + 3) = 8 * 2 ^ n := by rw [pow_add]; ring
  have hbudget' : 8 * (vertSet B).ncard + 4 * b ≤ 2 ^ (n + 3) := by rw [hp]; omega
  refine ⟨hbound.trans hbudget', ?_⟩
  constructor
  · intro heq
    rcases hstrict with hlt | ⟨_, hprod⟩
    · exact False.elim ((ne_of_lt (hlt.trans_le hbudget')) heq)
    · exact ((illuminationNumber_le_of_isAffineProductWithBox
        hn (by decide : 1 ≤ 3) hB hpoly hprod).2.2 hv).2.mp heq
  · intro hpar
    exact hpar.illuminationNumber (by omega)

/-- **Part (b) of Theorem 10.1 (`thm:closed-cap`).** -/
private lemma thm_closed_cap_part_b {n : ℕ} (hn : 1 ≤ n)
    (π : Euc (n + 3) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
    (K : Set (Euc (n + 3))) (hK : IsConvexBody K)
    (hB_body : IsConvexBody (π '' K)) (hB_poly : IsPolytope (π '' K))
    (hv : (vertSet (π '' K)).ncard ≤ 2 ^ n)
    (hfull : ∀ p ∈ vertSet (π '' K), HasFullFiber π K p → HasFiberOrthantTransversal π K p)
    (hind : ∀ p q : vertSet (π '' K), ¬ HasFullFiber π K p.1 → ¬ HasFullFiber π K q.1 →
      ¬ (polytopeGraph (π '' K)).Adj p q)
    (hcap : ∀ z ∈ K.extremePoints ℝ, π z ∉ vertSet (π '' K) →
      HasCapRadiusBound π K z (Real.arcsin R_const)) :
    let ℓ := {p ∈ vertSet (π '' K) | ¬ HasFullFiber π K p}.ncard
    illuminationNumber K + ℓ ≤ 8 * (vertSet (π '' K)).ncard ∧
    illuminationNumber K ≤ 2 ^ (n + 3) ∧
    (illuminationNumber K = 2 ^ (n + 3) ↔ IsParallelotope K) := by
  dsimp only
  by_cases hall : ∀ p ∈ vertSet (π '' K), HasFullFiber π K p
  · obtain ⟨hb, hs⟩ := all_full_bound hn π hπ hK hB_body hB_poly hall hfull hcap
    have hzero : {p ∈ vertSet (π '' K) | ¬ HasFullFiber π K p}.ncard = 0 := by
      have : {p ∈ vertSet (π '' K) | ¬ HasFullFiber π K p} = ∅ := by
        ext p; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        exact fun hp => hp.2 (hall p hp.1)
      rw [this, Set.ncard_empty]
    rw [hzero, Nat.add_zero]
    refine ⟨hb, compare_to_cube hn (K := K) hB_body hB_poly (b := 0)
      (by simpa using hb) ?_ (by omega)⟩
    rcases hs with hs | hs
    · exact Or.inl (by simpa using hs)
    · exact Or.inr ⟨rfl, hs⟩
  · push Not at hall
    have hb := independent_lower_rank_bound hn π hπ hK hB_body hB_poly hfull hind hcap
    have hpos : 0 < {p ∈ vertSet (π '' K) | ¬ HasFullFiber π K p}.ncard := by
      have hfin : {p ∈ vertSet (π '' K) | ¬ HasFullFiber π K p}.Finite :=
        hB_poly.extremePoints_finite.subset fun _ h => h.1
      obtain ⟨p, hp, hnp⟩ := hall
      exact (Set.ncard_pos hfin).mpr ⟨p, hp, hnp⟩
    refine ⟨hb, compare_to_cube hn (K := K) hB_body hB_poly (b := 0)
      (by omega) (Or.inl (by omega)) (by omega)⟩

/-- **Part (c) of Theorem 10.1 (`thm:closed-cap`).** -/
private lemma thm_closed_cap_part_c {n : ℕ} (hn : 1 ≤ n)
    (π : Euc (n + 3) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
    (K : Set (Euc (n + 3))) (hK : IsConvexBody K)
    (hB_body : IsConvexBody (π '' K)) (hB_poly : IsPolytope (π '' K))
    (hfull : ∀ p ∈ vertSet (π '' K), HasFullFiber π K p → HasFiberOrthantTransversal π K p)
    {b : ℕ} (hcov : HasTwoListBaseCover (π '' K) b)
    (hcap : ∀ z ∈ K.extremePoints ℝ, π z ∉ vertSet (π '' K) →
      HasCapRadiusBound π K z (Real.arcsin R_const)) :
    illuminationNumber K ≤ 8 * (vertSet (π '' K)).ncard + 4 * b ∧
    (illuminationNumber K < 8 * (vertSet (π '' K)).ncard + 4 * b ∨
      (b = 0 ∧ IsAffineProductWithBox (r := 3) K (π '' K))) ∧
    (2 * (vertSet (π '' K)).ncard + b ≤ 2 * 2 ^ n →
      illuminationNumber K ≤ 2 ^ (n + 3) ∧
      (illuminationNumber K = 2 ^ (n + 3) ↔ IsParallelotope K)) := by
  have hmain :
      illuminationNumber K ≤ 8 * (vertSet (π '' K)).ncard + 4 * b ∧
      (illuminationNumber K < 8 * (vertSet (π '' K)).ncard + 4 * b ∨
        (b = 0 ∧ IsAffineProductWithBox (r := 3) K (π '' K))) := by
    by_cases hall : ∀ p ∈ vertSet (π '' K), HasFullFiber π K p
    · obtain ⟨hb, hs⟩ := all_full_bound hn π hπ hK hB_body hB_poly hall hfull hcap
      refine ⟨by omega, ?_⟩
      by_cases hb0 : b = 0
      · rcases hs with hs | hs
        · exact Or.inl (by omega)
        · exact Or.inr ⟨hb0, hs⟩
      · exact Or.inl (by omega)
    · push Not at hall
      have hs := two_list_lower_rank_bound hn π hπ hK hB_body hB_poly hfull hall hcov hcap
      exact ⟨hs.le, Or.inl hs⟩
  exact ⟨hmain.1, hmain.2, compare_to_cube hn hB_body hB_poly hmain.1 hmain.2⟩

end ClosedCapBC

theorem thm_closed_cap_proof :
    (centeredInradius regHexBipyramid = R_const ∧
      {y : Euc 3 | ‖y‖ = 1 ∧ supportFunc regHexBipyramid y = R_const} =
        (regHexBipyramidNormals : Set (Euc 3)) ∧
      ∀ f : Fin 3 → (Euc 3 →ₗ[ℝ] ℝ), LinearIndependent ℝ f →
        ∃ U₀ : Euc 3 ≃ₗᵢ[ℝ] Euc 3, IsRotation3 U₀ ∧
          ∃ δ : ℝ, 0 < δ ∧ ∀ U : Euc 3 ≃ₗᵢ[ℝ] Euc 3, IsRotation3 U →
            ‖U.toContinuousLinearMap - U₀.toContinuousLinearMap‖ < δ →
            ∃ L : (Fin 3 → Bool) → Euc 3,
              IsOrthantTransversal f L ∧ transversalSet L = regHexBipyramid.image U) ∧
    (∀ {n : ℕ} (hn : 1 ≤ n) (π : Euc (n + 3) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
      (K : Set (Euc (n + 3))) (hK : IsConvexBody K)
      (hB_body : IsConvexBody (π '' K)) (hB_poly : IsPolytope (π '' K))
      (hv : (vertSet (π '' K)).ncard ≤ 2 ^ n)
      (hfull : ∀ p ∈ vertSet (π '' K), HasFullFiber π K p → HasFiberOrthantTransversal π K p)
      (hind : ∀ p q : vertSet (π '' K), ¬ HasFullFiber π K p.1 → ¬ HasFullFiber π K q.1 →
        ¬ (polytopeGraph (π '' K)).Adj p q)
      (hcap : ∀ z ∈ K.extremePoints ℝ, π z ∉ vertSet (π '' K) →
        HasCapRadiusBound π K z (Real.arcsin R_const)),
      let ℓ := {p ∈ vertSet (π '' K) | ¬ HasFullFiber π K p}.ncard
      illuminationNumber K + ℓ ≤ 8 * (vertSet (π '' K)).ncard ∧
      illuminationNumber K ≤ 2 ^ (n + 3) ∧
      (illuminationNumber K = 2 ^ (n + 3) ↔ IsParallelotope K)) ∧
    (∀ {n : ℕ} (hn : 1 ≤ n) (π : Euc (n + 3) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
      (K : Set (Euc (n + 3))) (hK : IsConvexBody K)
      (hB_body : IsConvexBody (π '' K)) (hB_poly : IsPolytope (π '' K))
      (hfull : ∀ p ∈ vertSet (π '' K), HasFullFiber π K p → HasFiberOrthantTransversal π K p)
      {b : ℕ} (hcov : HasTwoListBaseCover (π '' K) b)
      (hcap : ∀ z ∈ K.extremePoints ℝ, π z ∉ vertSet (π '' K) →
        HasCapRadiusBound π K z (Real.arcsin R_const)),
      illuminationNumber K ≤ 8 * (vertSet (π '' K)).ncard + 4 * b ∧
      (illuminationNumber K < 8 * (vertSet (π '' K)).ncard + 4 * b ∨
        (b = 0 ∧ IsAffineProductWithBox (r := 3) K (π '' K))) ∧
      (2 * (vertSet (π '' K)).ncard + b ≤ 2 * 2 ^ n →
        illuminationNumber K ≤ 2 ^ (n + 3) ∧
        (illuminationNumber K = 2 ^ (n + 3) ↔ IsParallelotope K))) ∧
    (∀ {n : ℕ} {B : Set (Euc n)}, IsBinaryCubeTower B →
      ∃ b : ℕ, HasTwoListBaseCover B b ∧ 2 * (vertSet B).ncard + b ≤ 2 * 2 ^ n) := by
  refine ⟨⟨centeredInradius_regHexBipyramid, supportFunc_regHexBipyramid_ge_and_eq.2,
    regHexBipyramid_orthant_placement⟩, ?_, ?_, ?_⟩
  · intro n hn π hπ K hK hB_body hB_poly hv hfull hind hcap
    exact ClosedCapBC.thm_closed_cap_part_b hn π hπ K hK hB_body hB_poly hv hfull hind hcap
  · intro n hn π hπ K hK hB_body hB_poly hfull b hcov hcap
    exact ClosedCapBC.thm_closed_cap_part_c hn π hπ K hK hB_body hB_poly hfull hcov hcap
  · intro n B h
    exact thm_closed_cap_part_d h

end HadwigerChromatic.ThreeDim
