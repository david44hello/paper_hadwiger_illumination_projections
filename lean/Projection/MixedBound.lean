-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.FrameRotate
public import Projection.FrameShift
public import Projection.FramePairs
public import Projection.FrameExtend
public import Projection.FrameAxis
public import Projection.FrameBlocks
public import Projection.AmbientFrame
public import Projection.CapBinary
public import Projection.ExtraLights

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic

variable {r n k : ℕ} {β R : ℝ}

/-- Rotate a prescribed pair along a vertex chord and perturb its ends
independently. This saves two places in the additional vertex list. -/
theorem chord_list (hr : 1 ≤ r) (hfr : FrameBound r k R) (hβ : Real.sin β < R)
    {C : Set (Eucl r)} (hC : IsConvexBody C) (hp : IsPolytope C) :
    ∃ L : Finset (Eucl r), L.Nonempty ∧ L.card + 2 ≤ k + (vertSet C).ncard ∧
      (∀ d ∈ L, ‖d‖ = 1) ∧ IlluminatesSet C L (frontier C) ∧
      Real.sin β < centeredInradius L := by
  obtain ⟨γ,hg,hg'⟩ := exists_between hβ
  obtain ⟨D,hD⟩ := hfr γ hg'
  obtain ⟨x,hx,y,hy,hne⟩ := two_vertices hr hC hp
  let ε := (γ - Real.sin β)/2
  have hε : 0 < ε := by unfold ε; linarith
  let d := ‖y-x‖⁻¹ • (y-x)
  have hd : ‖d‖ = 1 := by
    have h := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
    unfold d
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),
      inv_mul_cancel₀ h.ne']
  obtain ⟨S,hS,hs,hs'⟩ := rotate_frame hD hd
  obtain ⟨u,hu,hux,hud⟩ := perturb_chord hC hx.1 hy.1 hne hε
  obtain ⟨v,hv,hvy,hvd⟩ := perturb_chord hC hy.1 hx.1 hne.symm hε
  have he : ‖x-y‖⁻¹ • (x-y) = -d := by
    unfold d
    rw [← neg_sub y x,norm_neg,smul_neg]
  rw [he] at hvd
  obtain ⟨A,ha,hu',hv',hn,hcover⟩ := replace_pair hS hs hs' hu hv hε hud hvd
  obtain ⟨L,hl,huL,hcard,hlit⟩ := extend_vertices hr hC hp hx hy hne hn
    ⟨u,hu',hux⟩ ⟨v,hv',hvy⟩
  have hneL : L.Nonempty := ⟨u,hl hu'⟩
  refine ⟨L,hneL,hcard.trans (Nat.add_le_add_right ha _),huL,hlit,?_⟩
  refine lt_of_lt_of_le (show Real.sin β < γ-ε by unfold ε; linarith)
    (le_centeredInradius_of_forall hr hneL ?_)
  intro z hz
  obtain ⟨a,ha',hz'⟩ := hcover z hz
  exact ⟨a,hl ha',hz'⟩

theorem short_poly_list (hr : 0 < r) (hk : 2 < k)
    (P : Euc (n+r) →ₗ[ℝ] Euc n) (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P)
    {K : Set (Euc (n+r))} (hK : IsConvexBody K) {p : Euc n}
    (hfr : FrameBound r k R) (hβ : Real.sin β < R) (hs : ShortPoly P ι K p k) :
    HasLocalList P ι K p β (2^r) ∧ minLights K (fiber P K p) < 2^r := by
  obtain ⟨z,hz,C,he,hC,hp,hcard⟩ := hs
  obtain ⟨L,hne,hl,hu,hcov,hrho⟩ := chord_list hr hfr hβ hC hp
  have hrel := local_from_cells P ι hz he hC hne hu hcov
  have hshort : minLights K (fiber P K p) ≤ (vertSet C).ncard := by
    letI : NeZero r := ⟨by omega⟩
    have hfin : (vertSet C).Finite := hp.extremePoints_finite
    obtain ⟨a,ha⟩ := hC.interior_nonempty
    let w (x : Eucl r) := ‖a-x‖⁻¹ • (a-x)
    have hdir (x) (hx : x ∈ vertSet C) : ‖w x‖ = 1 ∧ Illuminates C (w x) x := by
      have hx' := hC.extremePoints_subset_frontier hx
      rw [hC.frontier_eq_sdiff] at hx'
      have hh : a-x ≠ 0 := sub_ne_zero.mpr (fun h => hx'.2 (h ▸ ha))
      have hpos := norm_pos_iff.mpr hh
      have hv : Illuminates C (a-x) x := ⟨hh,1,one_pos,by simpa using ha⟩
      exact ⟨by simp only [w,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos),
        inv_mul_cancel₀ hpos.ne'],illuminates_smul_pos (inv_pos.mpr hpos) hv⟩
    let V := hfin.toFinset.image w
    have hmem (x) (hx : x ∈ vertSet C) : w x ∈ V :=
      Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr hx)
    have hv : IlluminatesSet C V C := illuminates_of_illuminates_extremePoints hC
      (fun x hx => ⟨w x,hmem x hx,(hdir x hx).2⟩)
    have hnV : V.Nonempty := by
      obtain ⟨x,hx,_⟩ := two_vertices hr hC hp
      exact ⟨_,hmem x hx⟩
    have hunit : ∀ d ∈ V, ‖d‖ = 1 := by
      intro d hd
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hd
      exact (hdir x (hfin.mem_toFinset.mp hx)).1
    have hs' := local_from_cells P ι hz he hC hnV hunit
      (fun x hx => hv x (hC.frontier_subset hx))
    apply (finite_tilt P ι hK ⟨z,hz.1,hz.2⟩ hs').trans
    exact Finset.card_image_le.trans (by rw [Set.ncard_eq_toFinset_card _ hfin])
  exact ⟨⟨L,∅,hu,fun x hx => Or.inr (hrel x hx),by simp; omega,hne,hrho⟩,by omega⟩

theorem mixed_cap (hn : 1 ≤ n) (hr : 2 ≤ r) (hk : 2 < k)
    (P : Euc (n+r) →ₗ[ℝ] Euc n) (hP : Function.Surjective P)
    (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P) {K : Set (Euc (n+r))} (hK : IsConvexBody K)
    (hB : IsConvexBody (P '' K)) (hpoly : IsPolytope (P '' K))
    (hv : (vertSet (P '' K)).ncard ≤ 2^n)
    (hb : 0 ≤ β) (hu : β < Real.pi/2)
    (hcap : ∀ z ∈ K.extremePoints ℝ, P z ∉ vertSet (P '' K) → HasCapRadiusBound P K z β)
    (hf : ∀ p ∈ vertSet (P '' K), MixedFiber P ι K p k)
    (hfr : FrameBound r k R) (hγ : R ≤ single false r) (ht : Real.sin β < R) :
    Sharp K := by
  have haux (p) (hp : p ∈ vertSet (P '' K)) :
      HasLocalList P ι K p β (2^r) ∧
      (2^r ≤ minLights K (fiber P K p) → IsBoxFiber P ι K p) := by
    rcases hf p hp with h|h|h
    · exact ⟨by simpa using orthant_list (m := 0) (by omega) P ι h (ht.trans_le hγ),
        forced_box hr P ι hK h⟩
    · obtain ⟨hl,hlt⟩ := ambient_frame (by omega) P ι hK hp.1 hfr ht h (by omega)
      exact ⟨hl,fun hu => (hlt.not_ge hu).elim⟩
    · obtain ⟨hl,hlt⟩ := short_poly_list (by omega) hk P ι hK hfr ht h
      exact ⟨hl,fun hu => (hlt.not_ge hu).elim⟩
  exact budget_rigidity hn hr P hP ι hK hB hpoly hv hb hu hcap
    (fun p hp => (haux p hp).1) (fun p hp => (haux p hp).2)

theorem mixed_budget (hr : 4 ≤ r) :
    2*r ≤ 2^(r-1) ∧ 2 < 2^(r-1) ∧ 2^(r-1) + 2^(r-1) = 2^r := by
  have h : 2*r ≤ 2^(r-1) := by
    induction r,hr using Nat.le_induction with
    | base => norm_num
    | succ r hr ih =>
      rw [show r+1-1 = r-1+1 by omega,pow_succ]
      omega
  exact ⟨h,by omega,by rw [← mul_two,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ r)]⟩

/-- Theorem 1.6(d)(ii) in dimensions at least four. Each fiber can
independently use the orthant, lower-rank, small relative, or polytope case. -/
theorem mixed_four (hn : 1 ≤ n) (hr : 4 ≤ r)
    (P : Euc (n+r) →ₗ[ℝ] Euc n) (hP : Function.Surjective P)
    (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P) {K : Set (Euc (n+r))} (hK : IsConvexBody K)
    (hB : IsConvexBody (P '' K)) (hpoly : IsPolytope (P '' K))
    (hv : (vertSet (P '' K)).ncard ≤ 2^n)
    (hb : 0 ≤ β)
    (hcap : ∀ z ∈ K.extremePoints ℝ, P z ∉ vertSet (P '' K) → HasCapRadiusBound P K z β)
    (hcase : (k = 2*r ∧ β < Real.arcsin (√(r:ℝ))⁻¹) ∨
      (k = 2^(r-1) ∧ β < Real.arcsin (√(Ablock r))⁻¹))
    (hf : ∀ p ∈ vertSet (P '' K), MixedFiber P ι K p k ∨
      (fiberDim P K p < r ∧ relCount (fiber P K p) ≤ 2^(fiberDim P K p))) :
    Sharp K := by
  obtain ⟨h₁,h₂,h₃⟩ := mixed_budget hr
  obtain ⟨R,hR,hg,hβ,hk,hk'⟩ :
      ∃ R, FrameBound r k R ∧ R ≤ single false r ∧ β < Real.arcsin R ∧
        2 < k ∧ k ≤ 2^(r-1) := by
    rcases hcase with ⟨rfl,h⟩ | ⟨rfl,h⟩
    · exact ⟨_,axis_frame (by omega),basic_inradius (by omega) false,h,by omega,h₁⟩
    · exact ⟨_,block_frame hr,block_nonsymmetric hr,h,h₂,le_rfl⟩
  have hu := hβ.trans_le (Real.arcsin_le_pi_div_two _)
  have hsin : Real.sin β < R := by
    have h := Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos],hu.le⟩
      ⟨Real.neg_pi_div_two_le_arcsin _,Real.arcsin_le_pi_div_two _⟩ hβ
    have hR0 : -1 ≤ R := by
      by_contra! hx
      rw [Real.arcsin_of_le_neg_one hx.le] at hβ
      linarith [Real.pi_pos]
    rcases le_total R 1 with hR1|hR1
    · rwa [Real.sin_arcsin hR0 hR1] at h
    · exact h.trans_le ((Real.sin_le_one _).trans hR1)
  refine mixed_cap hn (by omega) hk P hP ι hK hB hpoly hv hb hu hcap ?_ hR hg hsin
  intro p hp
  rcases hf p hp with h | ⟨hd,hs⟩
  · exact h
  · have hle : 2^(fiberDim P K p) ≤ (2:ℕ)^(r-1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact Or.inr (Or.inl (by omega))

end Projection
