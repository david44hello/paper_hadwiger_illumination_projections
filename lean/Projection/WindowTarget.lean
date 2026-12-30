-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Schedule
public import Projection.LayerEnergy
public import Projection.FewLights
public import Projection.MeshHits
public import Projection.VectorHits
public import Projection.CutBinomial

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r N q k s : ℕ} {A : Forms r}
    {e : OrthonormalBasis (Fin r) ℝ (Eucl r)} {w : Fin r → ℝ}

theorem block_control {V : ℕ → Submodule ℝ (Eucl r)}
    {D : Fin q → Finset (Eucl r)} {B : Finset (Eucl q)} (hk : 1 ≤ k)
    (hd : ∀ i, SphereMesh (V (s+i.val)) (netScale q i.val) (D i))
    (hunit : ∀ b ∈ B, ‖b‖ = 1)
    (hb : ∀ y : Eucl q, ‖y‖ = 1 → ∃ b ∈ B, ‖y-b‖ ≤ (k:ℝ)⁻¹)
    {U : Finset (Eucl r)}
    (hu : ∀ b ∈ B, ∀ d : Fin q → Eucl r, (∀ i, d i ∈ D i) → blockVector b d ∈ U) :
    WindowControl V s q k U := by
  intro y H hH hy
  choose d hmem hs using fun i => mesh_hits (hd i) (netScale_pos _ _) y
  let c : Eucl q := WithLp.toLp 2 (fun i => unitScale i.val * ⟪y,d i⟫)
  have hab : ∀ b ∈ B, ⟪b,c⟫ ≤ H := by
    intro b h
    refine le_trans ?_ (hy _ (hu b h d hmem))
    rw [PiLp.inner_apply,blockVector,inner_sum]
    refine le_of_eq (Finset.sum_congr rfl ?_)
    intro i _
    change ⟪b i,unitScale i.val * ⟪y,d i⟫⟫ = ⟪y,(unitScale i.val * b i) • d i⟫
    rw [Real.inner_apply,inner_smul_right]
    ring
  apply le_trans _ (vector_hits hk hb hunit hH hab)
  refine mul_le_mul_of_nonneg_left ?_ (windowFactor_bounds hk).1
  rw [EuclideanSpace.norm_sq_eq,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum
  intro i _
  change windowWeight q i.val * _ ≤ ‖unitScale i.val * ⟪y,d i⟫‖^2
  rw [Real.norm_eq_abs,sq_abs,windowWeight,← mul_pow,mul_assoc]
  have hn : (1:ℝ) ≤ netScale q i.val := by exact_mod_cast netScale_pos q i.val
  have hsq : ((netScale q i.val:ℝ)⁻¹)^2 ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hn)
  have ha := (unitScale_bounds i.val).1
  have hx : 0 ≤ 1 - ((netScale q i.val:ℝ)⁻¹)^2 / 2 := by linarith
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hs i) ha.le) 2

theorem make_window (V : ℕ → Submodule ℝ (Eucl r)) (hq : 1 ≤ q) (hk : 1 ≤ k)
    (ho : PerpLayers V N) (hs : s+q ≤ N)
    (hdim : ∀ j < N, 0 < Module.finrank ℝ (V j) ∧ Module.finrank ℝ (V j) ≤ 768 * 2^j)
    (hr : 2^s ≤ r) (he : ∀ i, loss A (2^s) (e i) = w i • e i)
    (hw : ∀ i, w i ∈ Icc 0 1) (hl : ∀ i : Fin q, V (s + i.val) ≤ LowBand e w (cutoff i.val)) :
    ∃ U : Finset (Eucl r), U.card ≤ (2*k+1)^q * 2^(4608 * 2^s * 2^q) ∧
      (∀ x ∈ U, Feasible A (2^s) x) ∧ WindowControl V s q k U := by
  obtain ⟨B,hcard,hunit,hb⟩ := unitgrid_net hq hk
  choose D hd using fun i : Fin q => mesh_space (V (s+i.val))
    (hdim _ (by omega)).1 (netScale_pos q i.val)
  obtain ⟨U,hc,hu⟩ := block_card (B := B) (D := D)
  refine ⟨U,hc.trans (Nat.mul_le_mul hcard ?_),?_,block_control hk hd hunit hb ?_⟩
  · have hd' := weight_card q s (fun i => Module.finrank ℝ (V (s+i.val)))
        (fun i => (hdim _ (by omega)).2)
    exact le_trans (Finset.prod_le_prod' fun i _ => (hd i).2.1) hd'
  · intro x hx
    obtain ⟨b,hb',d,hmem,rfl⟩ := (hu x).mp hx
    have hm (i : Fin q) := (hd i).2.2.1 (d i) (hmem i)
    refine block_feasible hr he hw b (hunit b hb') d (fun i => (hm i).2) ?_
      (fun i => hl i (hm i).1)
    intro i j hij
    exact ho _ (by omega) _ (by omega) (by omega) _ (hm i).1 _ (hm j).1
  · exact fun b hb' d hd' => (hu _).mpr ⟨b,hb',d,hd',rfl⟩

end Projection
