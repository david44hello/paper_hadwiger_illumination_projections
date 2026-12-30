-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.SecondOrder
public import Projection.FreeBlock
public import Projection.FreeCount
public import Projection.MixedBound

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic

theorem half_capacity {r : ℕ} (hr : 32 ≤ r) : FrameBound r (2^(r-1)) (1/4) := by
  intro t ht
  let A : Forms r := WithLp.linearEquiv 2 ℝ (Fin r → ℝ)
  obtain ⟨e,he⟩ := adapted A
  obtain ⟨S,hS,hs,hs',h₁⟩ := free_block A e he
    (by omega : 0+r/2 ≤ r) (by omega)
  obtain ⟨T,hT,hu,hu',h₂⟩ := free_block A e he
    (by omega : r/2+(r-r/2) ≤ r) (by omega)
  let U := S ∪ T
  have hne : U.Nonempty := by
    obtain ⟨d,hd,_⟩ := h₁ 0
    exact ⟨d,Finset.mem_union_left _ hd⟩
  refine ⟨U,hne,(Finset.card_union_le _ _).trans
    ((Nat.add_le_add hS hT).trans (half_count hr)),?_,?_,?_⟩
  · intro d hd
    exact (Finset.mem_union.mp hd).elim (hs d) (hu d)
  · intro d hd
    exact Finset.mem_union.mpr ((Finset.mem_union.mp hd).imp (hs' d) (hu' d))
  · intro y hy
    obtain ⟨a,ha,hpos,hb⟩ := h₁ y
    obtain ⟨b,hb',hpos',hc⟩ := h₂ y
    have hzero : energy e 0 y = 0 := by
      have hh : (Finset.univ.filter (fun i : Fin r => r ≤ 0 + i.val)) = ∅ := by
        ext i
        simp [not_le.mpr i.isLt]
      rw [energy,hh,Finset.sum_empty]
    rw [hzero,Nat.zero_add] at hb
    rw [show r/2+(r-r/2) = r by omega,energy_end,hy] at hc
    by_cases h : t ≤ ⟪y,a⟫
    · exact ⟨a,Finset.mem_union_left _ ha,h⟩
    · refine ⟨b,Finset.mem_union_right _ hb',?_⟩
      by_contra! h'
      have ha' := lt_trans (lt_of_not_ge h) ht
      have hb'' := lt_trans h' ht
      nlinarith [sq_lt_sq' (by linarith : -(1/4:ℝ) < ⟪y,a⟫) ha',
        sq_lt_sq' (by linarith : -(1/4:ℝ) < ⟪y,b⟫) hb'']


private lemma ratio_sqrt_lt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x < y ^ 2) : √x < y := by
  calc
    √x < √(y ^ 2) := Real.sqrt_lt_sqrt hx hxy
    _ = y := Real.sqrt_sq hy

private lemma ratio_log_div_atTop :
    Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact lt_of_lt_of_le ha
      (div_nonneg (Real.log_nonneg hx.le) (by linarith))
  · intro b hb
    have hb' : 0 < b / 2 := by positivity
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      eventually_gt_atTop (-log (b / 2) / (b / 2))] with x hx hlarge
    have hlarge' := (div_lt_iff₀ hb').mp hlarge
    have hbound := Real.log_le_sub_one_of_pos (mul_pos hb' hx)
    rw [Real.log_mul hb'.ne' hx.ne'] at hbound
    apply (div_lt_iff₀ hx).2
    linarith only [hbound, hlarge']

theorem order_ratio :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop,
      0 < log (log (r:ℝ)) - C ∧
      √((log (log (r:ℝ))-C) / log r) < 1/4 ∧
      (0 ≤ single false r → √((log (log (r:ℝ))-C) / log r) < single false r) := by
  obtain ⟨M, hM, hbound⟩ := second_order false
  have hC : 0 < M + 1 := by linarith
  refine ⟨M + 1, hC, ?_⟩
  have hlog : Tendsto (fun r : ℕ => log (r : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun r : ℕ => log (log (r : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hratio : Tendsto (fun r : ℕ => log (log (r : ℝ)) / log (r : ℝ))
      atTop (𝓝 0) :=
    ratio_log_div_atTop.comp hlog
  have hsmall : ∀ᶠ r : ℕ in atTop,
      log (log (r : ℝ)) / log (r : ℝ) < (1 / 4 : ℝ) ^ 2 :=
    (tendsto_order.1 hratio).2 _ (by norm_num)
  filter_upwards [hbound, hlog.eventually (eventually_gt_atTop (0 : ℝ)),
    hloglog.eventually (eventually_gt_atTop (M + 1)), hsmall] with r hb hL hll hs
  have hnum : 0 < log (log (r : ℝ)) - (M + 1) :=
    sub_pos.mpr hll
  have hnonneg : 0 ≤ (log (log (r : ℝ)) - (M + 1)) / log (r : ℝ) :=
    div_nonneg hnum.le hL.le
  refine ⟨hnum, ?_, ?_⟩
  · apply ratio_sqrt_lt hnonneg (by norm_num)
    exact lt_of_le_of_lt
      (div_le_div_of_nonneg_right (sub_le_self _ hC.le) hL.le) hs
  · intro hr
    apply ratio_sqrt_lt hnonneg hr
    apply (div_lt_iff₀ hL).2
    linarith only [(abs_le.mp hb).1]



theorem cap_for_large_kernel :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop, ∀ (n : ℕ), 1 ≤ n →
      ∀ P : Euc (n+r) →ₗ[ℝ] Euc n, Function.Surjective P →
      ∀ K : Set (Euc (n+r)), IsConvexBody K →
        IsConvexBody (P '' K) → IsPolytope (P '' K) →
        (vertSet (P '' K)).ncard ≤ 2^n →
        (∀ x ∈ vertSet (P '' K), HasFiberOrthantTransversal P K x ∨
          relCount (fiber P K x) ≤ 2^(r-1)) →
        ∀ β : ℝ, 0 ≤ β → β < √((log (log (r:ℝ))-C) / log r) →
        (∀ z ∈ K.extremePoints ℝ, P z ∉ vertSet (P '' K) → HasCapRadiusBound P K z β) →
        Sharp K := by
  obtain ⟨C,hC,hlim⟩ := order_ratio
  refine ⟨C,hC,?_⟩
  filter_upwards [hlim,eventually_ge_atTop (32:ℕ)] with r hhr hr
  intro n hn P hP K hK hB hp hv hf β hb hβ hcap
  obtain ⟨ι⟩ := ker_frame P hP
  have hpos : 0 ≤ single false r := le_trans (by positivity) (basic_inradius (by omega) false)
  have hrad := hhr.2.2 hpos
  have hfr : FrameBound r (2^(r-1)) (√((log (log (r:ℝ))-C) / log r)) :=
    fun t ht => half_capacity hr t (ht.trans hhr.2.1)
  obtain ⟨_,h₂,h₃⟩ := mixed_budget (by omega : 4 ≤ r)
  refine mixed_cap hn (by omega) h₂ P hP ι hK hB hp hv hb
    (by linarith [hβ.trans hhr.2.1,Real.pi_gt_three]) hcap ?_ hfr hrad.le
    ((Real.sin_le hb).trans_lt hβ)
  intro p hbp
  rcases hf p hbp with ho|hs
  · exact Or.inl ho
  · exact Or.inr (Or.inl (by omega))

end Projection
