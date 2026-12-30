-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.OneStage
public import Projection.WindowFee

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r s N : ℕ} {A : Forms r}

def tolerance (N : ℕ) := √(2 * ((↑(N^6 : ℕ):ℝ)⁻¹) + 4 / (↑(N^6 : ℕ):ℝ))

def logTarget (N : ℕ) := √(((Nat.log 2 N:ℝ) - 3015) / N)

theorem frames_total (L : LayerFrame A N) (hn : 1 ≤ N) (y : Eucl r) (hy : ‖y‖ = 1)
    {U : ℕ → Finset (Eucl r)} (ht : ∀ s < N, StageTargets L s (U s))
    {H : ℝ} (hH : 0 ≤ H) (hinit : ‖L.F.starProjection y‖^2 ≤ 256 * H^2)
    (hb : ∀ s < N, DotBound y (U s) H) :
    windowFactor (N^3) ≤ totalCost N * H^2 := by
  let Y := fun t => ‖(L.E t).starProjection y‖^2
  have hw := windowFactor_bounds (show 1 ≤ N^3 from Nat.succ_le_of_lt (by positivity))
  have hsum := stage_energy (N := N) hw Y (fun _ => sq_nonneg _)
    (fun s hs => (ht s hs).2.2.1 y H hH (hb s hs))
    (fun s hs => (ht s hs).2.2.2 y H hH (hb s hs))
  have he := L.energy y
  rw [hy,one_pow] at he
  change 1 = ‖L.F.starProjection y‖^2 + ∑ t ∈ Finset.range N, Y t at he
  calc
    windowFactor (N^3) = windowFactor (N^3) *
        (‖L.F.starProjection y‖^2 + ∑ t ∈ Finset.range N, Y t) := by rw [← he,mul_one]
    _ ≤ _ := by
      rw [mul_add,totalCost]
      have hp := (mul_le_of_le_one_left (sq_nonneg _) hw.2).trans hinit
      linarith only [hp,hsum]

theorem cost_bound (hn : 1 ≤ N)
    (hsmall : (256 + 12288 * (Nat.log 2 N + 2^35)) * (Nat.log 2 N)^2 ≤ N) :
    totalCost N * (Nat.log 2 N:ℝ)^2 ≤ N * ((Nat.log 2 N:ℝ) + 3000) := by
  have h : (256 + 12288 * ((Nat.log 2 N:ℝ) + 2^35)) * (Nat.log 2 N:ℝ)^2 ≤ N := by
    exact_mod_cast hsmall
  rw [totalCost,add_mul]
  linarith only [h,fee_bound hn,show (0:ℝ) ≤ N by positivity]

theorem realize_support (L : LayerFrame A N) (hn : 1 ≤ N)
    {U : ℕ → Finset (Eucl r)} (ht : ∀ s < N, StageTargets L s (U s))
    {S : Finset (Sign r × Eucl r)} (hne : S.Nonempty) (hs : StrictCells A S)
    (hi : ∀ y : Eucl r, ‖y‖ = 1 → ∀ H, SupportMax y S H →
      ‖L.F.starProjection y‖^2 ≤ (256:ℝ) * (H + tolerance N)^2)
    (ha : ∀ s < N, ∀ x ∈ U s, ApproxHull S (tolerance N) x)
    (hc : ∀ H : ℝ, H ∈ Icc (0:ℝ) 1 →
      windowFactor (N^3) ≤ totalCost N * (H + tolerance N)^2 → logTarget N ≤ H) :
    ∀ y : Eucl r, ‖y‖ = 1 → ∃ p ∈ S, logTarget N ≤ |⟪y,p.2⟫| := by
  intro y hy
  obtain ⟨p,hp,hmax⟩ := S.exists_max_image (fun p => |⟪y,p.2⟫|) hne
  let H := |⟪y,p.2⟫|
  have hh : H ∈ Icc (0:ℝ) 1 := by
    refine ⟨abs_nonneg _,(abs_real_inner_le_norm _ _).trans ?_⟩
    rw [hy,(hs.2 p hp).1,one_mul]
  refine ⟨p,hp,hc H hh (frames_total L hn y hy ht (add_nonneg hh.1 (Real.sqrt_nonneg _))
    (hi y hy H hmax) ?_)⟩
  intro s h x hx
  obtain ⟨a,ham,hnear⟩ := ha s h x hx
  obtain ⟨b,hb,hb'⟩ := ray_support ham hy hnear
  exact sub_le_iff_le_add.mp (hb'.trans (hmax _ hb))

end Projection
