-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Blocks

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private def circlePoint (t : ℝ) : Eucl 2 :=
  WithLp.toLp 2 ![Real.cos t, Real.sin t]

private lemma circle_inner (y x : Eucl 2) :
    ⟪y,x⟫ = y 0 * x 0 + y 1 * x 1 := by
  change (∑ i : Fin 2, ⟪y i, x i⟫) = _
  simp only [Fin.sum_univ_two, Real.inner_apply] <;> ring

private lemma circle_norm_sq (y : Eucl 2) :
    ‖y‖ ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, circle_inner]
  ring

private lemma circle_unit (t : ℝ) :
    ‖circlePoint t‖ = 1 := by
  have he : ‖circlePoint t‖ ^ 2 = 1 := by
    rw [circle_norm_sq]
    change Real.cos t ^ 2 + Real.sin t ^ 2 = 1
    rw [add_comm, Real.sin_sq_add_cos_sq]
  nlinarith [norm_nonneg (circlePoint t)]

private lemma circle_polar (y : Eucl 2) :
    ∃ θ : ℝ, ∀ t : ℝ,
      ⟪y, circlePoint t⟫ ^ 2 = ‖y‖ ^ 2 * Real.cos (θ - t) ^ 2 := by
  let z : ℂ := ⟨y 0, y 1⟩
  have h0 : ‖z‖ * Real.cos z.arg = y 0 :=
    Complex.norm_mul_cos_arg z
  have h1 : ‖z‖ * Real.sin z.arg = y 1 :=
    Complex.norm_mul_sin_arg z
  have hn : ‖y‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [circle_norm_sq, ← h0, ← h1, mul_pow, mul_pow, ← mul_add,
      add_comm (Real.cos z.arg ^ 2), Real.sin_sq_add_cos_sq, mul_one]
  refine ⟨z.arg, fun t => ?_⟩
  have hi : ⟪y, circlePoint t⟫ = ‖z‖ * Real.cos (z.arg - t) := by
    rw [circle_inner, Real.cos_sub]
    change y 0 * Real.cos t + y 1 * Real.sin t = _
    rw [← h0, ← h1]
    ring
  rw [hi, mul_pow, hn]

private lemma circle_cos_sq_period (x : ℝ) (n : ℤ) :
    Real.cos (x + (n : ℝ) * Real.pi) ^ 2 = Real.cos x ^ 2 := by
  have hp : Function.Periodic (fun t : ℝ => Real.cos t ^ 2) Real.pi := by
    intro t
    simp only [Real.cos_add_pi, neg_sq]
  exact hp.int_mul n x

private lemma circle_round (θ d : ℝ) (hd : 0 < d) :
    ∃ n : ℤ, |θ - (n : ℝ) * d| ≤ d / 2 := by
  let n : ℤ := ⌊θ / d + 1 / 2⌋
  have hlo : (n : ℝ) ≤ θ / d + 1 / 2 := Int.floor_le _
  have hhi : θ / d + 1 / 2 < (n : ℝ) + 1 := Int.lt_floor_add_one _
  have h₁ : ((n : ℝ) - 1 / 2) * d ≤ θ :=
    (le_div_iff₀ hd).mp (by linarith)
  have h₂ : θ < ((n : ℝ) + 1 / 2) * d :=
    (div_lt_iff₀ hd).mp (by linarith)
  refine ⟨n, abs_le.mpr ⟨?_, ?_⟩⟩ <;> linarith

private lemma circle_reduce (N : ℕ) (hN : 0 < N) (θ : ℝ) :
    ∃ j : Fin N, ∃ u : ℝ,
      |u| ≤ Real.pi / (N : ℝ) / 2 ∧
      Real.cos (θ - (j.val : ℝ) * (Real.pi / (N : ℝ))) ^ 2 =
        Real.cos u ^ 2 := by
  let d : ℝ := Real.pi / (N : ℝ)
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNZ : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
  have hd : 0 < d := div_pos Real.pi_pos hNR
  obtain ⟨n, hn⟩ := circle_round θ d hd
  have hnonneg : 0 ≤ n % (N : ℤ) :=
    Int.emod_nonneg n hNZ.ne'
  have hlt : n % (N : ℤ) < (N : ℤ) :=
    Int.emod_lt_of_pos n hNZ
  let j : Fin N := ⟨(n % (N : ℤ)).toNat, by omega⟩
  let q : ℤ := n / (N : ℤ)
  have hj : (j.val : ℤ) = n % (N : ℤ) :=
    Int.toNat_of_nonneg hnonneg
  have hdiv : (j.val : ℤ) + (N : ℤ) * q = n := by
    rw [hj]
    exact Int.emod_add_mul_ediv n (N : ℤ)
  have he : (j.val : ℝ) + (N : ℝ) * (q : ℝ) = (n : ℝ) := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using
      congrArg (fun a : ℤ => (a : ℝ)) hdiv
  have hdN : d * (N : ℝ) = Real.pi :=
    div_mul_cancel₀ _ hNR.ne'
  have hangle : θ - (j.val : ℝ) * d =
      (θ - (n : ℝ) * d) + (q : ℝ) * Real.pi := by
    rw [← he, ← hdN]
    ring
  refine ⟨j, θ - (n : ℝ) * d, hn, ?_⟩
  change Real.cos (θ - (j.val : ℝ) * d) ^ 2 = _
  rw [hangle, circle_cos_sq_period]

private lemma circle_cos_bound {u ε : ℝ} (hu : |u| ≤ ε)
    (he : ε < Real.pi / 2) :
    1 ≤ (Real.cos ε ^ 2)⁻¹ * Real.cos u ^ 2 := by
  have hep : 0 ≤ ε := (abs_nonneg u).trans hu
  have hp : 0 < Real.cos ε := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · linarith [Real.pi_pos]
    · exact he
  have hc : Real.cos ε ≤ Real.cos u := by
    have hm := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg u)
      (show ε ≤ Real.pi by linarith [Real.pi_pos]) hu
    rcases le_total 0 u with h | h
    · rwa [abs_of_nonneg h] at hm
    · rwa [abs_of_nonpos h, Real.cos_neg] at hm
  calc
    (1 : ℝ) = (Real.cos ε ^ 2)⁻¹ * Real.cos ε ^ 2 :=
      (inv_mul_cancel₀ (pow_ne_zero 2 hp.ne')).symm
    _ ≤ (Real.cos ε ^ 2)⁻¹ * Real.cos u ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hc 2)
        (by positivity)

theorem circle_net {h : ℕ} (hh : 2 ≤ h) :
    ∃ U : Finset (Eucl 2), U.card ≤ 2^(h-1) ∧ BlockNet U (blockPrice h 2) := by
  let N : ℕ := 2 ^ (h - 1)
  have hN : 1 < N := by
    change (2 : ℕ) ^ 1 ≤ 2 ^ (h - 1)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hNR : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNp : (0 : ℝ) < (N : ℝ) := by linarith
  have hpow : (2 : ℝ) ^ h = (N : ℝ) * 2 := by
    dsimp [N]
    push_cast
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ h)]
  have hrad : Real.pi / (N : ℝ) / 2 = Real.pi / 2 ^ h := by
    rw [hpow]
    field_simp <;> ring
  have hsmall : Real.pi / (N : ℝ) / 2 < Real.pi / 2 := by
    have h' : Real.pi / (N : ℝ) < Real.pi := by
      apply (div_lt_iff₀ hNp).mpr
      simpa only [mul_one] using
        mul_lt_mul_of_pos_left hNR Real.pi_pos
    linarith
  let f : Fin N → Eucl 2 :=
    fun j => circlePoint ((j.val : ℝ) * (Real.pi / (N : ℝ)))
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · calc
      (Finset.univ.image f).card ≤
          (Finset.univ : Finset (Fin N)).card := Finset.card_image_le
      _ = N := by simp
  · constructor
    · intro x hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
      exact circle_unit _
    · intro y
      obtain ⟨θ, hθ⟩ := circle_polar y
      obtain ⟨j, u, hu, hcos⟩ := circle_reduce N (by omega) θ
      refine ⟨f j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, ?_⟩
      have hb := circle_cos_bound hu hsmall
      rw [hrad] at hb
      have hin : ⟪y, f j⟫ ^ 2 = ‖y‖ ^ 2 * Real.cos u ^ 2 := by
        dsimp only [f]
        rw [hθ, hcos]
      have hprice : blockPrice h 2 =
          (Real.cos (Real.pi / 2 ^ h) ^ 2)⁻¹ := by
        simp [blockPrice]
      calc
        ‖y‖ ^ 2 = ‖y‖ ^ 2 * 1 := (mul_one _).symm
        _ ≤ ‖y‖ ^ 2 *
            ((Real.cos (Real.pi / 2 ^ h) ^ 2)⁻¹ * Real.cos u ^ 2) :=
          mul_le_mul_of_nonneg_left hb (sq_nonneg _)
        _ = blockPrice h 2 * ⟪y, f j⟫ ^ 2 := by
          rw [hin, hprice]
          ring

end Projection
