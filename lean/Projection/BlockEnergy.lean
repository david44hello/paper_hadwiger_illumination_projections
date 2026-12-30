-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.BlockSum

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

theorem extend_control {r h k : ℕ} (e : OrthonormalBasis (Fin r) ℝ (Eucl r))
    {S V : Finset (Sign r × Eucl r)} {D C : ℝ} {U : Finset (Eucl k)}
    (hk : h+k ≤ r) (hC : 0 < C) (hu : BlockNet U C)
    (hs : Controls e h S D) (hsv : S ⊆ V)
    (hV : ∀ x ∈ U, ∃ u ∈ V, u.2 = embedBlock e hk x) :
    Controls e (h+k) V (D+C) := by
  intro y t ht
  let z : Eucl k := WithLp.toLp 2 (fun i : Fin k => ⟪y, e (ReverseIndex hk i)⟫)
  have hsum : energy e (h+k) y = energy e h y + ‖z‖^2 :=
    (block_sum e hk y).1
  have hold : energy e h y ≤ D * t^2 :=
    hs y t (fun u huS => ht u (hsv huS))
  obtain ⟨x, hx, hz⟩ := hu.2 z
  obtain ⟨u, huV, heq⟩ := hV x hx
  have hinner : ⟪y, embedBlock e hk x⟫ = ⟪z, x⟫ :=
    (block_sum e hk y).2 x
  have hxt := ht u huV
  rw [heq, hinner] at hxt
  have hnew : ‖z‖^2 ≤ C * t^2 :=
    hz.trans (mul_le_mul_of_nonneg_left hxt hC.le)
  rw [hsum, add_mul]
  exact add_le_add hold hnew

theorem controls_all {r : ℕ} (e : OrthonormalBasis (Fin r) ℝ (Eucl r))
    {S : Finset (Sign r × Eucl r)} {C : ℝ} (hs : Controls e r S C)
    (y : Eucl r) (hy : ‖y‖ = 1) :
    ∃ u ∈ S, 1 ≤ C * ⟪y,u.2⟫^2 := by
  by_cases hS : S.Nonempty
  · obtain ⟨u, hu, hmax⟩ :=
      Finset.exists_max_image S (fun v : Sign r × Eucl r => ⟪y,v.2⟫^2) hS
    refine ⟨u, hu, ?_⟩
    have hbound := hs y ⟪y,u.2⟫ hmax
    simpa only [energy_end, hy, one_pow] using hbound
  · have hbound := hs y 0 (fun u hu => (hS ⟨u, hu⟩).elim)
    rw [energy_end, hy] at hbound
    norm_num at hbound

end Projection
