-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.SparseFrame
public import Projection.DyadicCompare
public import Projection.HarmonicAsym
public import Projection.Lower

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

/-- The lower construction uses strictly fewer than half the open orthants,
including opposites. Its value is a uniform lower bound for every basis. -/
theorem sparse_asymptotic :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop, ∃ R : ℝ, 0 ≤ R ∧
      log (log (r:ℝ)) - C ≤ R^2 * log r ∧
      ∀ A : Forms r, ∃ (v : Sign r → Eucl r) (L : Finset (Sign r)),
        Transversal true A v ∧ L.card < 2^(r-1) ∧
        (∀ s ∈ L, opposite s ∈ L) ∧ Supports (v '' (L : Set (Sign r))) R := by
  refine ⟨3017,by norm_num,?_⟩
  filter_upwards [calendar_index,calendar_tends.eventually overhead_small,
    calendar_tends.eventually negligible_fee,
    calendar_tends.eventually (eventually_ge_atTop (9:ℕ))] with r h ho hf hn
  let N := Nat.log 2 r - 8
  have hn' : 9 ≤ N := hn
  exact ⟨logTarget N, Real.sqrt_nonneg _, dyadic_compare h.1 h.2 hn',
    fun A => sparse_frame A (by omega : 1 ≤ N) h.1 h.2 ho hf⟩

/-- Both estimates in Theorem 1.6(c), with a bounded error independent
of the collection of linear forms. -/
theorem second_order (s : Bool) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop,
      |(single s r)^2 * log r - log (log (r:ℝ))| ≤ C := by
  obtain ⟨C,hC,h⟩ := sparse_asymptotic
  refine ⟨max C (2+log 16),lt_of_lt_of_le hC (le_max_left _ _),?_⟩
  filter_upwards [h,eventually_ge_atTop (2:ℕ)] with r ha hr
  obtain ⟨R,hR,hbound,hA⟩ := ha
  have hl : R ≤ single s r := by
    apply le_single_of_placements (by omega)
    intro A ε hε
    obtain ⟨v,L,hv,_,_,hu⟩ := hA A
    refine ⟨v,relax hv s,?_⟩
    intro y hy
    obtain ⟨u,⟨i,_,rfl⟩,hg⟩ := hu y hy
    exact ⟨_,⟨i,rfl⟩,(sub_le_self _ hε.le).trans hg⟩
  have hp : 0 ≤ log (r:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ r))
  have hu := explicit_order_upper hr s (hR.trans hl)
  have hlo := hbound.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR hl 2) hp)
  exact abs_le.mpr ⟨by linarith [le_max_left C (2+log 16)],
    by linarith [le_max_right C (2+log 16)]⟩

end Projection
