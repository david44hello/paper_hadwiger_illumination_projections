-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerChromatic.Defs

public import Projection.BlockSteps
public import Projection.BlockLog
public import Projection.BlockTotalsBound
public import Projection.BlockGain
public import Projection.BlockFresh
public import Projection.BlockArithmetic
public import Projection.BlockEnergy
public import Projection.BlockPlacement
public import Projection.BlockSupport
public import Projection.BlockEmbed
public import Projection.BlockCircle
public import Projection.BlockPacking
public import Projection.BlockAxis
public import Projection.RadiusTools

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private theorem net_for_step {h k : ℕ} (hk : 0 < k) (hh : k = 2 → 2 ≤ h)
    (h₃ : 3 ≤ k → 2*k ≤ h) :
    ∃ U : Finset (Eucl k), pairBudget h + U.card ≤ 2^h ∧ BlockNet U (blockPrice h k) := by
  obtain ⟨hadd,hpow,hk3,_,_⟩ := net_budget hk hh h₃
  have build (U : Finset (Eucl k)) (hU : U.card ≤ (if k = 1 then 1 else 2^(h-1)))
      (hn : BlockNet U (blockPrice h k)) :
      ∃ V : Finset (Eucl k), pairBudget h + V.card ≤ 2^h ∧ BlockNet V (blockPrice h k) :=
    ⟨U,(Nat.add_le_add_left hU _).trans hadd,hn⟩
  by_cases htwo : k = 2
  · subst k
    obtain ⟨U,hU,hn⟩ := circle_net (hh rfl)
    exact build U hU hn
  by_cases hsmall : k ≤ 3
  · obtain ⟨U,hU,hn⟩ := axis_net hk
    have he : blockPrice h k = k := by
      rw [blockPrice,ite_eq_right htwo,min_eq_left]
      exact_mod_cast (show k ≤ 4 by omega)
    refine build U ?_ (he.symm ▸ hn)
    split
    · omega
    · exact hU.trans (hk3 (by omega))
  · obtain ⟨U,hU,hn⟩ := packed_net hk
    have he : blockPrice h k = 4 := by
      rw [blockPrice,ite_eq_right htwo,min_eq_right]
      exact_mod_cast (show 4 ≤ k by omega)
    refine build U ?_ ?_
    · rw [ite_eq_right (show k ≠ 1 by omega)]
      exact hU.trans (hpow (by omega))
    · rwa [he]

/-- Process the remaining axes. The last block contains at least two of them,
giving a factor of two to spare in the count of prescribed orthants. -/
private theorem complete_blocks {r : ℕ} (A : Forms r)
    (e : OrthonormalBasis (Fin r) ℝ (Eucl r)) (he : ∀ i j, i < j → A (e i) j = 0)
    {h d : ℕ} (hr : h+d = r) (hv : ValidStage h d)
    {S : Finset (Sign r × Eucl r)} (hs : Cells A S) (hb : S.card ≤ pairBudget h)
    {D : ℝ} (hD : Controls e h S D) :
    ∃ V, Cells A V ∧ V.card ≤ 2^(r-2) ∧ Controls e r V (D+blockTotal h d) := by
  induction d using Nat.strong_induction_on generalizing h S D with
  | ind d ih =>
    let k := nextBlock h d
    obtain ⟨hk,hkd,hnext,hlast,hh,h₃,_,hfirst⟩ := step_size hv.1 hv.2.1 hv.2.2
    have hkr : h+k ≤ r := by unfold k; omega
    have hk0 : 0 < k := hk
    obtain ⟨U,hU,hnet⟩ := net_for_step hk0 hh h₃
    obtain ⟨V,hV,hsV,hcard,hlabel⟩ :=
      add_many (show h < r by omega) A U (embedBlock e hkr)
        (fun x hx => embed_unit A e he hkr x (hnet.1 x hx)) hs
        ((Nat.add_le_add_right hb _).trans hU)
    have hcount := hcard.trans ((Nat.add_le_add_right hb _).trans hU)
    have hcontrol := extend_control e hkr (price_bounds hk0 hh).1 hnet hD hsV hlabel
    obtain ⟨_,_,_,hbudget,hfinal⟩ := net_budget hk0 hh h₃
    rw [blockTotal_step hk hkd,← add_assoc]
    rcases hnext with hn | hn
    · have heq : h+k = r := by unfold k; omega
      rw [show d - nextBlock h d = 0 by omega,blockTotal_zero,add_zero]
      have hfin := hcount.trans (hfinal (hlast hn))
      rw [heq] at hfin hcontrol
      exact ⟨V,hV,hfin,hcontrol⟩
    · have hd : d-k < d := by omega
      exact ih (d-k) hd (h := h+k) (by unfold k; omega)
        ⟨hn,by unfold k; omega,hfirst⟩ hV (hcount.trans hbudget) hcontrol

theorem finite_prescription {r : ℕ} (hr : 4 ≤ r) :
    Prescribed r (√(Ablock r))⁻¹ := by
  intro A ε hε
  obtain ⟨e,he⟩ := adapted A
  have hv : ValidStage 0 r := ⟨by omega,by omega,by omega⟩
  have hs : Cells A ∅ := by simp [Cells]
  have hc : Controls e 0 ∅ 0 := by
    intro y t _
    have hh : (Finset.univ.filter (fun i : Fin r => r ≤ 0 + i.val)) = ∅ := by
      ext i
      simp [not_le.mpr i.isLt]
    rw [energy,hh,Finset.sum_empty,zero_mul]
  obtain ⟨S,hS,hcard,hcon⟩ := complete_blocks A e he (Nat.zero_add r) hv hs
    (by simp) hc
  rw [zero_add] at hcon
  obtain ⟨v,hv',hnear⟩ := place_cells (by omega) hS hε
  let P := S.image Prod.fst
  let L := P ∪ P.image opposite
  refine ⟨v,L,hv',?_,?_,?_⟩
  · have h1 : P.card ≤ S.card := Finset.card_image_le
    have h2 : (P.image opposite).card ≤ P.card := Finset.card_image_le
    have h3 := Finset.card_union_le P (P.image opposite)
    have h4 : 2^(r-1) = (2:ℕ)^(r-2)*2 := by
      rw [show r-1 = r-2+1 by omega,pow_succ]
    change (P ∪ P.image opposite).card ≤ _
    omega
  · intro t ht
    rcases Finset.mem_union.mp ht with h | h
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ h))
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
      have heq : opposite (opposite u) = u := by ext i; simp [opposite]
      rw [heq]
      exact Finset.mem_union.mpr (Or.inl hu)
  · have h := support_cells hv' (block_totals_bound hv).1 hnear (controls_all e hcon)
    simpa only [L,P,Ablock,Finset.coe_union,Finset.coe_image] using h

/-- Theorem 1.6(b), with the count of the prescribed orthants. -/
theorem finite_block_bound {r : ℕ} (hr : 4 ≤ r) :
    0 < Ablock r ∧ Ablock r ≤ min (r:ℝ) (4*(4+(⌈Real.logb (4/3) (r:ℝ)⌉₊:ℝ))) ∧
      (5 ≤ r → Ablock r < r) ∧ (√(Ablock r))⁻¹ ≤ single true r ∧
      Prescribed r (√(Ablock r))⁻¹ := by
  have hv : ValidStage 0 r := ⟨by omega,by omega,by omega⟩
  obtain ⟨hp,h₁,h₂⟩ := block_totals_bound hv
  have hn := block_count_log hr (block_growth (h := 2) le_rfl (by omega : 2 ≤ r-2))
  have hc : (blockCount 0 r:ℝ) ≤ 4+(⌈Real.logb (4/3) (r:ℝ)⌉₊:ℝ) := by exact_mod_cast hn
  refine ⟨hp,le_min h₁ (h₂.trans (mul_le_mul_of_nonneg_left hc (by norm_num))),
    fun h => block_gain h (fun _ _ hh => (block_totals_bound hh).2.1),?_,finite_prescription hr⟩
  refine le_single_of_placements (by omega) ?_
  intro A ε hε
  obtain ⟨v,L,hv',_,_,hS⟩ := finite_prescription hr A ε hε
  refine ⟨v,hv',?_⟩
  intro y hy
  obtain ⟨u,⟨t,_,rfl⟩,hu⟩ := hS y hy
  exact ⟨v t,⟨t,rfl⟩,hu⟩

end Projection
