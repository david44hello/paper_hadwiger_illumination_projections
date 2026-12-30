-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.CountStages
public import Projection.SupportLoss
public import Projection.FactorSlack

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r N : ℕ} {A : Forms r}

theorem log_control (hn : 1 ≤ N) (hf : SmallFee N) (H : ℝ) (hH : H ∈ Icc (0:ℝ) 1)
    (h : windowFactor (N^3) ≤ totalCost N * (H+tolerance N)^2) : logTarget N ≤ H := by
  obtain ⟨hξ,hg⟩ := factor_slack hn
  have h' := support_loss (n:=N) (q:=Nat.log 2 N) (ξ:=tolerance N)
    (by exact_mod_cast hn) (by positivity) hH (Real.sqrt_nonneg _) hξ hg h (cost_bound hn hf)
  unfold logTarget
  exact Real.sqrt_le_iff.mpr ⟨hH.1,(div_le_iff₀ (by positivity : (0:ℝ)<N)).mpr (by
    rw [mul_comm]; exact h')⟩

theorem sparse_frame (A : Forms r) (hn : 1 ≤ N) (hr : 256 * 2^N ≤ r)
    (hr' : r < 512 * 2^N) (ho : Cheap N) (hf : SmallFee N) :
    ∃ (v : Sign r → Eucl r) (L : Finset (Sign r)), Transversal true A v ∧
      L.card < 2^(r-1) ∧ (∀ s ∈ L, opposite s ∈ L) ∧
      Supports (v '' (L : Set (Sign r))) (logTarget N) := by
  obtain ⟨F⟩ := build_frame A hn hr hr'
  have hr0 : 1 ≤ r := by
    have h : 0 < (2:ℕ)^N := by positivity
    omega
  have hp (s) (hs : s < N) : 2^s ≤ r :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) hs.le).trans (by omega)
  choose! U ht using fun s hs => F.targets hs (hp s hs)
  have hξ : 0 < tolerance N := by unfold tolerance; positivity
  obtain ⟨S,hS,hne,hc,hi⟩ := init_cells A F.F F.rank (by decide) hξ
  obtain ⟨hb,hfinal⟩ := size_bound hn hr ho ht hc
  have hT : 0 < N^6 := by positivity
  have h1 : (1:ℝ) ≤ ↑(N^6:ℕ) := by exact_mod_cast hT
  obtain ⟨V,hV,hSV,hcard,ha⟩ :=
    sample_stages hr0 (inv_pos.mpr (zero_lt_one.trans_le h1))
      (inv_le_one_of_one_le₀ h1) hS hT (fun s => 2^s) U N hp
      (fun s hs => (ht s hs).2.1) hb
  have hsup := realize_support F hn ht (hne.mono hSV) hV
    (fun y hy H h => by simpa using hi y hy H (fun p hp => h p (hSV hp))) ha (log_control hn hf)
  obtain ⟨v,L,hv,hL,hanti,hh⟩ := prescribed_cells hr0 hV hsup
  exact ⟨v,L,hv,by omega,hanti,hh⟩

end Projection
