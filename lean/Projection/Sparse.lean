-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Neighbors

@[expose] public section
noncomputable section

open Set Filter MeasureTheory HadwigerChromatic
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {n : ℕ} {V : Finset (Corner n)} {A C w t : Corner n} {B : Set (Euc n)}

/-- A half unit of the interior-point displacement suffices because the
number of good flips exceeds the number of exceptional ones by at least one. -/
def sparseDirection (V : Finset (Corner n)) (p : Euc n) (w : Corner n) :=
  (∑ i ∈ present V w, (bits (toggle w i) - bits w)) + (1/2 : ℝ) • (p - bits w)

private lemma majority_sum (R E : Finset (Fin n)) (f : Fin n → ℝ)
    {δ : ℝ} (hd : 0 < δ) (hc : 2 * E.card < R.card)
    (hi : ∀ i ∈ R, f i ≤ δ) (ho : ∀ i ∈ R, i ∉ E → f i ≤ -δ) :
    ∑ i ∈ R, f i ≤ -δ := by
  have hcard : (R.filter (· ∈ E)).card ≤ E.card := Finset.card_le_card
    (fun _ h => (Finset.mem_filter.mp h).2)
  have hreal : (2:ℝ) * (R.filter (· ∈ E)).card + 1 ≤ R.card := by
    exact_mod_cast (show 2 * (R.filter (· ∈ E)).card + 1 ≤ R.card by omega)
  calc
    ∑ i ∈ R, f i ≤ ∑ i ∈ R, ((if i ∈ E then 2*δ else 0) - δ) := by
      apply Finset.sum_le_sum
      intro i h
      split_ifs with he
      · linarith [hi i h]
      · simpa using ho i h he
    _ = (R.filter (· ∈ E)).card * (2 * δ) - R.card * δ := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const]
      simp
    _ ≤ -δ := by nlinarith [mul_le_mul_of_nonneg_right hreal hd.le]

theorem sparse_neg {Δ : ℕ} (hd : MissingDegree V Δ) (hn : 3*Δ+4 < n)
    (h : RigidPair V A C) (hw : w ∈ missing V)
    (hs : bits w + bits t = bits A + bits C)
    (g : Euc n →ₗ[ℝ] ℝ) {p : Euc n} {H : ℝ} (hp : g p < H)
    (hm : ∀ a ∈ V, g (bits a) ≤ H)
    (ha : g (bits A) = H) (hc : g (bits C) = H) :
    g (sparseDirection V p w) < 0 := by
  let f (i : Fin n) := g (bits (toggle w i) - bits w)
  have hi (i) (hi : i ∈ present V w) : f i ≤ H - g (bits w) := by
    dsimp only [f]
    rw [map_sub]
    linarith [hm _ (Finset.mem_filter.mp hi).2]
  unfold sparseDirection
  rw [map_add, map_sum, map_smul, smul_eq_mul, map_sub]
  by_cases hge : H ≤ g (bits w)
  · have hsum : ∑ i ∈ present V w, f i ≤ 0 :=
      Finset.sum_nonpos fun i hi' => (hi i hi').trans (sub_nonpos.mpr hge)
    dsimp only [f] at hsum
    linarith
  have hδ := sub_pos.mpr (lt_of_not_ge hge)
  have ht : g (bits w) + g (bits t) = H + H := by
    rw [← map_add, hs, map_add, ha, hc]
  have htm : t ∈ missing V := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
    intro hm'
    linarith [hm t hm']
  obtain ⟨E,he,hgood⟩ := bad_flips hd h htm hs
  have hsize : 2 * E.card < (present V w).card := by
    have := present_bound hd hw
    omega
  have ho (i) (hi' : i ∈ present V w) (hout : i ∉ E) : f i ≤ -(H-g (bits w)) := by
    obtain ⟨ht',hdiff⟩ := hgood i hi' hout
    dsimp only [f]
    rw [hdiff,map_sub]
    linarith [hm _ ht']
  have hsum := majority_sum _ _ f hδ hsize hi ho
  dsimp only [f] at hsum
  linarith

theorem edge_rigid (hV : vertSet B = bits '' (V : Set (Corner n)))
    {p q : vertSet B} (hpq : (polytopeGraph B).Adj p q)
    (hx : bits A = p.1) (hy : bits C = q.1) : RigidPair V A C := by
  intro R hR S hS he
  have hvr : bits R ∈ vertSet B := by rw [hV]; exact ⟨_,hR,rfl⟩
  have hvs : bits S ∈ vertSet B := by rw [hV]; exact ⟨_,hS,rfl⟩
  obtain ⟨_, f, hf⟩ := hpq
  have hp : p.1 ∈ {z ∈ B | ∀ y ∈ B, f y ≤ f z} := by rw [hf]; exact left_mem_segment ℝ _ _
  have hq : q.1 ∈ {z ∈ B | ∀ y ∈ B, f y ≤ f z} := by rw [hf]; exact right_mem_segment ℝ _ _
  have hsum : f (bits R) + f (bits S) = f p.1 + f q.1 := by
    rw [← map_add, he, hx, hy, map_add]
  have hr : bits R ∈ segment ℝ p.1 q.1 := by
    rw [← hf]
    exact ⟨hvr.1,fun y hy => by linarith [hp.2 y hy, hq.2 _ hvs.1]⟩
  obtain ⟨a,b,ha,hb,h₁,h₂⟩ := hr
  rcases ha.eq_or_lt with h0 | ha
  · rw [← h0, zero_add] at h₁
    rw [← h0,h₁,zero_smul,one_smul,zero_add] at h₂
    exact Or.inr (bits_injective (h₂.symm.trans hy.symm))
  rcases hb.eq_or_lt with h0 | hb
  · rw [← h0, add_zero] at h₁
    rw [← h0,h₁,zero_smul,one_smul,add_zero] at h₂
    exact Or.inl (bits_injective (h₂.symm.trans hx.symm))
  exact Or.inl (bits_injective ((hvr.2 p.2.1 q.2.1 ⟨a,b,ha,hb,h₁,h₂⟩).symm.trans hx.symm))

end Projection
