-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Setup
public import Projection.TiltSequence

@[expose] public section
noncomputable section

open Set Filter MeasureTheory HadwigerChromatic
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

/-- The same small tilt works for all fibers. The limiting face condition
is only needed on sequences of extreme points above nonvertices. -/
theorem tilt_cover {n r : ℕ} (hn : 1 ≤ n)
    (P : Euc (n+r) →ₗ[ℝ] Euc n) (hP : Function.Surjective P)
    (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P) {K : Set (Euc (n+r))} (hK : IsConvexBody K)
    (hB : IsConvexBody (P '' K)) (hpoly : IsPolytope (P '' K))
    (V : Finset (Euc n)) (hV : (V : Set (Euc n)) = vertSet (P '' K))
    (L : Euc n → Finset (Euc r)) (W : Euc n → Finset (Euc (n+r)))
    (hunit : ∀ p ∈ V, ∀ d ∈ L p, ‖d‖ = 1)
    (hvert : ∀ p ∈ V, ∀ z ∈ fiber P K p,
      (∃ w ∈ W p, Illuminates K w z) ∨ ∃ d ∈ L p, RelIlluminates (fiber P K p) (ι d) z)
    (hlimit : ∀ (z : ℕ → Euc (n+r)) (x : Euc (n+r)),
      (∀ j, z j ∈ K.extremePoints ℝ) → (∀ j, P (z j) ∉ vertSet (P '' K)) →
      Tendsto z atTop (𝓝 x) → x ∈ K →
      (∃ p ∈ V, ∃ w ∈ W p, Illuminates K w x) ∨
      ∃ p ∈ V, p ∈ minExposedFace (P '' K) (P x) ∧ ∃ δ : ℝ, 0 < δ ∧
        ∃ᶠ j in atTop, ∃ d ∈ L p,
          ∀ a ∈ restrictedNormals P K (z j), inner ℝ a (ι d) ≤ -δ) :
    illuminationNumber K ≤ ∑ p ∈ V, ((L p).card + (W p).card) := by
  letI : NeZero (n+r) := ⟨by omega⟩
  have inV (p : Euc n) : p ∈ V ↔ p ∈ vertSet (P '' K) := by
    rw [← hV, Finset.mem_coe]
  choose b hb y hy _ hu using fun p : ↥V =>
    exists_vertex_inward_lift hn P hP hK hB hpoly ((inV p.1).mp p.2)
  let shift (p : ↥V) := y p - b p
  let U (t : ℝ) := V.attach.biUnion fun p =>
    ((L p.1).image fun d => (ι d : Euc (n+r)) + t • shift p) ∪ W p.1
  have fixed (p : Euc n) (hp : p ∈ V) (w : Euc (n+r)) (hw : w ∈ W p) (t : ℝ) : w ∈ U t :=
    Finset.mem_biUnion.mpr ⟨⟨p,hp⟩, Finset.mem_attach _ _, Finset.mem_union_right _ hw⟩
  have tilted (p : ↥V) (d : Euc r) (hd : d ∈ L p.1) (t : ℝ) :
      (ι d : Euc (n+r)) + t • shift p ∈ U t :=
    Finset.mem_biUnion.mpr ⟨p, Finset.mem_attach _ _,
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ hd)⟩
  suffices ∃ t, IlluminatesSet K (U t) (K.extremePoints ℝ) by
    obtain ⟨t, ht⟩ := this
    refine (illuminationNumber_le_of_illuminates_extremePoints hK ht).trans ?_
    apply Finset.card_biUnion_le.trans
    rw [← Finset.sum_attach V (fun p => (L p).card + (W p).card)]
    exact Finset.sum_le_sum fun _ _ =>
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _)
  by_contra no
  let ε (j : ℕ) := 1 / ((j : ℝ)+1)
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hpos (j) : 0 < ε j := by unfold ε; positivity
  have missed (j : ℕ) : ∃ x ∈ K.extremePoints ℝ, ∀ w ∈ U (ε j), ¬ Illuminates K w x := by
    have hm : ¬ IlluminatesSet K (U (ε j)) (K.extremePoints ℝ) := fun h => no ⟨_, h⟩
    unfold IlluminatesSet at hm
    push Not at hm
    exact hm
  choose z hz hm using missed
  have hav : ∀ᶠ j in atTop, P (z j) ∉ vertSet (P '' K) := by
    have ha : ∀ p : ↥V, ∀ᶠ j in atTop, P (z j) ≠ p.1 := by
      intro p
      by_contra hn'
      have hfr : ∃ᶠ j in atTop, P (z j) = p.1 := hn'
      obtain ⟨φ, hφ, hφp⟩ := extraction_of_frequently_atTop hfr
      have hf (i) : z (φ i) ∈ fiber P K p.1 := ⟨(hz _).1, hφp i⟩
      obtain ⟨i, hi⟩ := fixed_fiber_eventually P ι hK (hb p) (hy p) (hvert p.1 p.2) hf
        (fun i => hpos (φ i)) (he.comp hφ.tendsto_atTop)
      rcases hi with ⟨w, hw, hw'⟩ | ⟨d, hd, hd'⟩
      · exact hm (φ i) _ (fixed _ p.2 _ hw _) hw'
      · exact hm (φ i) _ (tilted p _ hd _) hd'
    filter_upwards [eventually_all.mpr ha] with j hj h
    exact hj ⟨_, (inV _).mpr h⟩ rfl
  obtain ⟨φ, hφ, hφz⟩ := extraction_of_frequently_atTop hav.frequently
  obtain ⟨x, hx, ψ, hψ, hxlim⟩ := hK.isCompact.tendsto_subseq
    (fun j => show z (φ j) ∈ K from (hz _).1)
  let σ := φ ∘ ψ
  have hσ := hφ.comp hψ
  have hxlim' : Tendsto (z ∘ σ) atTop (𝓝 x) := hxlim
  rcases hlimit (z ∘ σ) x (fun _ => hz _) (fun _ => hφz _) hxlim' hx with
    ⟨p, hp, w, hw, hwx⟩ | ⟨p, hp, hface, δ, hδ, hfreq⟩
  · obtain ⟨i, hi⟩ := (hxlim'.eventually ((isOpen_illuminated_points K w).mem_nhds hwx)).exists
    exact hm (σ i) _ (fixed p hp _ hw _) hi
  · obtain ⟨ρ, hρ, hmar⟩ := extraction_of_frequently_atTop hfreq
    choose d hd hneg using hmar
    let q : ↥V := ⟨p,hp⟩
    have hdir := hu q (P x) ⟨x, hx, rfl⟩ hface
    have hnorm (j) : ‖ι (d j)‖ = 1 := by rw [ι.norm_map, hunit p hp _ (hd j)]
    have hh := inward_tilt_limit_test P hP hK
      (fun j => hK.extremePoints_subset_frontier (hz (σ (ρ j))))
      (hxlim'.comp hρ.tendsto_atTop) hdir rfl hnorm hδ (Eventually.of_forall hneg)
      (fun j => hpos (σ (ρ j))) (he.comp (hσ.comp hρ).tendsto_atTop)
    obtain ⟨j, hj⟩ := hh.exists
    exact hm (σ (ρ j)) _ (tilted q _ (hd j) _) hj

end Projection
