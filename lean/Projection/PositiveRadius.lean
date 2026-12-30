-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Setup

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic

theorem positive_radius {r : ℕ} (hr : 0 < r)
    {D : Finset (Euc r)}
    (h : ∀ y : Euc r, y ≠ 0 → ∃ u ∈ D, 0 < inner ℝ y u) :
    D.Nonempty ∧ 0 < centeredInradius D := by
  have hs : (Metric.sphere (0 : Euc r) 1).Nonempty := by
    refine ⟨EuclideanSpace.single (⟨0, hr⟩ : Fin r) (1 : ℝ), ?_⟩
    simp [Metric.mem_sphere]
  obtain ⟨x, hx, hmin⟩ :=
    (isCompact_sphere (0 : Euc r) 1).exists_isMinOn hs
      (continuous_supportFunc D).continuousOn
  have hx1 : ‖x‖ = 1 := by
    simpa [Metric.mem_sphere] using hx
  have hx0 : x ≠ 0 := by
    intro he
    simp [he] at hx1
  obtain ⟨u, hu, hpos⟩ := h x hx0
  have hD : D.Nonempty := ⟨u, hu⟩
  have hp : 0 < supportFunc D x := by
    rw [supportFunc, dif_pos hD]
    exact hpos.trans_le (Finset.le_sup' (fun v => inner ℝ x v) hu)
  refine ⟨hD, hp.trans_le ?_⟩
  apply le_centeredInradius_of_forall hr hD
  intro y hy
  have hymem : y ∈ Metric.sphere (0 : Euc r) 1 := by
    simpa [Metric.mem_sphere] using hy
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image D (fun v => inner ℝ y v) hD
  refine ⟨v, hv, ?_⟩
  calc
    supportFunc D x ≤ supportFunc D y := hmin hymem
    _ ≤ inner ℝ y v := by
      rw [supportFunc, dif_pos hD]
      apply Finset.sup'_le
      exact hmax

theorem margin_positive {β γ : ℝ} (hb : 0 ≤ β) (hu : β < Real.pi/2)
    (h : Real.sin β < γ) : 0 < Real.cos (Real.arccos γ + β) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · linarith [Real.pi_pos, Real.arccos_nonneg γ]
  · by_cases hγ : 1 ≤ γ
    · rw [Real.arccos_of_one_le hγ, zero_add]
      exact hu
    have hs : 0 ≤ Real.sin β :=
      Real.sin_nonneg_of_nonneg_of_le_pi hb (by linarith [Real.pi_pos])
    have hlt : Real.arccos γ < Real.arccos (Real.sin β) := by
      apply Real.arccos_lt_arccos <;> linarith
    have heq : Real.arccos (Real.sin β) = Real.pi / 2 - β := by
      rw [← Real.cos_pi_div_two_sub β]
      apply Real.arccos_cos <;> linarith [Real.pi_pos]
    linarith

end Projection
