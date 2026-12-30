-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Lower
public import Projection.HexCancel
public import Projection.HexSort
public import Projection.HexGap
public import Projection.PoleEstimate
public import Projection.PoleForms
public import Projection.PoleTests
public import Projection.PoleCompact
public import Projection.PoleAngle

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

/-- The six planar directions cannot support a disk of radius greater than
√3/2 even after translating its center. In this application its center is
determined by the horizontal component of the positive pole. -/
private theorem no_polar_limit {v : Oct → Tri} (hv : limiting v) (hs : support3 v) : False := by
  obtain ⟨θ, hθ, hangle⟩ := equatorial_angles hv
  obtain ⟨u, h6, horder⟩ := cyclic_order θ hθ
  let X := 3 / 4 * v north 1
  let Y := 3 / 4 * v north 2
  let q (i : ℕ) := u i - 4 * (X * sin (u i) - Y * cos (u i))
  have step (i : ℕ) (hi : i < 6) : q (i+1) - q i < Real.pi / 3 := by
    obtain ⟨hle, hsize, hrest⟩ := horder i hi
    rcases hle.eq_or_lt with he|hlt
    · dsimp [q]
      rw [he, sub_self]
      positivity
    let a := (u i + u (i+1))/2
    obtain ⟨ha, _, s, hn, hp, hw⟩ := polar_saving hv hs
      (fun s => norm_horizontal _ (hv.1 s)) a
    obtain ⟨j, hj⟩ := hangle s hn hp
    rw [hj a] at hw
    have hu := hw.trans_le (gap_inner hlt.le hsize (hrest j))
    have hpos : 0 < cos ((u (i+1)-u i)/2) := by
      have hsqrt : 1 < sqrt 3 := by
        have := sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
        nlinarith [sqrt_nonneg (3:ℝ)]
      linarith [(abs_lt.mp ha).2]
    have hlen : u (i+1)-u i < Real.pi := by
      by_contra! h
      have hc := cos_le_cos_of_nonneg_of_le_pi (div_nonneg pi_pos.le (by norm_num))
        (show (u (i+1)-u i)/2 ≤ Real.pi by linarith)
        (show Real.pi/2 ≤ (u (i+1)-u i)/2 by linarith)
      rw [cos_pi_div_two] at hc
      exact hpos.not_ge hc
    have hbound := cancel_sector (X := X) (Y := Y) hlt hlen (by
      dsimp [X,Y]
      dsimp [horizontal,a] at hu
      linarith) gap_bound
    dsimp [q]
    linarith
  have hq : q 6 = q 0 + 2*Real.pi := by
    dsimp [q]
    rw [h6, sin_add_two_pi, cos_add_two_pi]
    ring
  have hsum : q 6 - q 0 < ∑ _i ∈ Finset.range 6, Real.pi / 3 := by
    rw [← Finset.sum_range_sub q]
    exact Finset.sum_lt_sum_of_nonempty (by simp) fun i hi => step i (Finset.mem_range.mp hi)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  norm_num at hsum
  linarith

private theorem placement_at {s : Bool} {R : ℝ} (h : R < single s 3) (A : Forms 3) :
    ∃ v, Transversal s A v ∧ Supports (Set.range v) R := by
  let S (B : Fin 1 → Forms 3) := {ρ | Achievable s B 0 ρ}
  have hne (B : Fin 1 → Forms 3) : Real.sqrt (3/7) ∈ S B := by
    obtain ⟨v,hv,hs⟩ := hex_placement (B 0)
    refine ⟨fun _ => v, ∅, ?_, by simp [Extras], ?_⟩
    · intro i
      rw [Subsingleton.elim i 0]
      exact relax hv s
    · intro y hy
      obtain ⟨w, hw, hwy⟩ := hs y hy
      exact ⟨w, Or.inl (Set.mem_iUnion.mpr ⟨0,hw⟩), hwy⟩
  have hbd : BddBelow (Set.range fun B => sSup (S B)) := by
    refine ⟨Real.sqrt (3/7), ?_⟩
    rintro _ ⟨B, rfl⟩
    exact le_csSup ⟨1, fun _ hρ => achievable_le_one (by decide : 0 < 3) hρ⟩ (hne B)
  have hlt : R < sSup (S (fun _ => A)) :=
    h.trans_le (csInf_le hbd ⟨fun _ => A,rfl⟩)
  obtain ⟨ρ, hρ, hR⟩ := exists_lt_of_lt_csSup ⟨_, hne (fun _ => A)⟩ hlt
  obtain ⟨w,L,hw,hL,hS⟩ := hρ
  have hempty := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hL.1)
  subst L
  refine ⟨w 0, hw 0, fun y hy => ?_⟩
  obtain ⟨u,hu,huy⟩ := hS y hy
  refine ⟨u, ?_, hR.le.trans huy⟩
  rcases hu with hu | hu
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hu
    rwa [Subsingleton.elim i 0] at hi
  · simp at hu

/-- Theorem 1.6(a). Both optima have the same value. -/
theorem exact_three (s : Bool) : single s 3 = Real.sqrt (3/7) := by
  refine le_antisymm ?_ (hex_inradius s)
  by_contra! hh
  obtain ⟨R,hr,hR⟩ := exists_between hh
  let ε (k : ℕ) := 1 / ((k : ℝ)+1)
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose A hA using fun k => polar_forms (ε k) (by dsimp [ε]; positivity)
  choose v hv hs using fun k => placement_at hR (A k)
  have unit (k σ) : ‖v k σ‖ = 1 := ((hv k).1 σ).1
  obtain ⟨x,φ,hφ,hlim,hx⟩ := compact_oct v unit hs
  refine no_polar_limit (limit_labels (he.comp hφ.tendsto_atTop) hlim
    (fun k => unit (φ k)) ?_) (scaled_support hr hx)
  intro k σ i
  simp only [Function.comp_apply, ← hA]
  exact ((hv (φ k)).1 σ).2 i

end Projection
