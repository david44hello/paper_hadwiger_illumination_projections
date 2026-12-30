-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.LargeFaces

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic
variable {n r p : ℕ}

private lemma intrinsic_ball_translate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {y : E} (hy : y ∈ intrinsicInterior ℝ S) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ v : E, ‖v‖ < ε → ∀ w ∈ S, w + v ∈ S → y + v ∈ S := by
  obtain ⟨q, hq, rfl⟩ := hy
  obtain ⟨ε, hε, hball⟩ :=
    Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hq)
  refine ⟨ε, hε, ?_⟩
  intro v hv w hw hwv
  have hmem : (q : E) + v ∈ affineSpan ℝ S := by
    have h : (1 : ℝ) • ((w + v) -ᵥ w) +ᵥ (q : E) ∈ affineSpan ℝ S := by
      apply AffineSubspace.smul_vsub_vadd_mem
      · exact subset_affineSpan ℝ S hwv
      · exact subset_affineSpan ℝ S hw
      · exact q.property
    rw [add_comm (q : E) v]
    simpa only [vsub_eq_sub, vadd_eq_add, one_smul, add_sub_cancel_left] using h
  let q' : affineSpan ℝ S := ⟨(q : E) + v, hmem⟩
  have hdist : dist q' q < ε := by
    change dist ((q : E) + v) (q : E) < ε
    rw [dist_eq_norm, add_sub_cancel_left]
    exact hv
  exact hball (show q' ∈ Metric.ball q ε from hdist)

private lemma full_fiber_ball
    (P : Euc (n+r) →ₗ[ℝ] Euc n)
    {K : Set (Euc (n+r))} {q : Euc n}
    (hf : HasFullFiber P K q) :
    ∃ w ∈ fiber P K q, ∃ ρ : ℝ, 0 < ρ ∧
      ∀ v : LinearMap.ker P, ‖v‖ < ρ →
        w + (v : Euc (n+r)) ∈ fiber P K q := by
  obtain ⟨z₀, hz₀, hbody⟩ := hf
  obtain ⟨u, hu⟩ := hbody.interior_nonempty
  obtain ⟨ρ, hρ, hball⟩ :=
    Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu)
  have hmem (v : LinearMap.ker P) (hv : v ∈ fiberInKer P K z₀) :
      z₀ + (v : Euc (n+r)) ∈ fiber P K q := by
    refine ⟨hv, ?_⟩
    change P (z₀ + (v : Euc (n+r))) = q
    rw [map_add, LinearMap.mem_ker.mp v.property, add_zero]
    exact hz₀.2
  refine ⟨_, hmem u (interior_subset hu), ρ, hρ, ?_⟩
  intro v hv
  rw [add_assoc]
  apply hmem (u + v)
  apply hball
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
  exact hv

private lemma fiber_normal_margin_of_full
    (P : Euc (n+r) →ₗ[ℝ] Euc n)
    {K : Set (Euc (n+r))} {q : Euc n}
    (hf : HasFullFiber P K q)
    {x : Euc (n+r)} {d : LinearMap.ker P}
    (hd : RelIlluminates (fiber P K q) (d : Euc (n+r)) x) :
    ∃ c : ℝ, 0 < c ∧
      ∀ a : LinearMap.ker P, ‖a‖ = 1 →
        (∀ w ∈ fiber P K q, inner ℝ (a : Euc (n+r)) (w - x) ≤ 0) →
        inner ℝ a d ≤ -c := by
  obtain ⟨_, s, hs, hy⟩ := hd
  obtain ⟨ε, hε, hball⟩ := intrinsic_ball_translate hy
  obtain ⟨w, hw, ρ, hρ, hwball⟩ := full_fiber_ball P hf
  let t : ℝ := min ε ρ / 2
  have ht : 0 < t := half_pos (lt_min hε hρ)
  have htmin : t < min ε ρ := half_lt_self (lt_min hε hρ)
  have htε : t < ε := htmin.trans_le (min_le_left _ _)
  have htρ : t < ρ := htmin.trans_le (min_le_right _ _)
  refine ⟨t / s, div_pos ht hs, ?_⟩
  intro a ha hsupport
  have hnorm : ‖t • a‖ = t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, ha, mul_one]
  have hsmall : ‖(↑(t • a) : Euc (n+r))‖ < ε := by
    change ‖t • a‖ < ε
    rw [hnorm]
    exact htε
  have hw' := hwball (t • a) (by rw [hnorm]; exact htρ)
  have hy' := hball (↑(t • a) : Euc (n+r)) hsmall w hw hw'
  have hle := hsupport _ hy'
  change inner ℝ (a : Euc (n+r))
    (x + s • (d : Euc (n+r)) + t • (a : Euc (n+r)) - x) ≤ 0 at hle
  rw [add_assoc, add_sub_cancel_left, inner_add_right,
    inner_smul_right, inner_smul_right] at hle
  change s * inner ℝ a d + t * inner ℝ a a ≤ 0 at hle
  rw [real_inner_self_eq_norm_sq, ha, one_pow, mul_one] at hle
  rw [← neg_div, le_div_iff₀ hs]
  linarith only [hle]

theorem vertex_margin (P : Euc (n+r) →ₗ[ℝ] Euc n) (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P)
    {K : Set (Euc (n+r))} (hK : IsConvexBody K) (hp : IsPolytope (P '' K))
    {z : ℕ → Euc (n+r)} {x : Euc (n+r)}
    (hz : ∀ j, z j ∈ K.extremePoints ℝ) (hx : Tendsto z atTop (𝓝 x)) (hxK : x ∈ K)
    (hv : P x ∈ vertSet (P '' K)) (hf : HasFullFiber P K (P x))
    {D : Finset (Euc r)} (hd : LitAt P ι K (P x) D) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ j in atTop, ∃ d ∈ D,
      ∀ a ∈ restrictedNormals P K (z j), inner ℝ a (ι d) ≤ -δ := by
  have hxf : x ∈ fiber P K (P x) := ⟨hxK, rfl⟩
  obtain ⟨d, hdD, hrel⟩ := hd.2.2 x hxf
  obtain ⟨c, hc, hmargin⟩ := fiber_normal_margin_of_full P hf hrel
  letI : Nontrivial (Euc (n+r)) :=
    ⟨⟨(ι d : Euc (n+r)), 0, hrel.1⟩⟩
  have hfront : ∀ j, z j ∈ frontier K :=
    fun j => hK.extremePoints_subset_frontier (hz j)
  refine ⟨c / 2, half_pos hc, ?_⟩
  unfold Filter.Frequently
  intro hbad
  obtain ⟨N, hN⟩ := eventually_atTop.1 hbad
  have hchoose : ∀ j : ℕ, ∃ a ∈ restrictedNormals P K (z (j + N)),
      -(c / 2) < inner ℝ a (ι d) := by
    intro j
    by_contra hnone
    apply hN (j + N) (by omega)
    refine ⟨d, hdD, ?_⟩
    intro a ha
    exact le_of_not_gt (fun h => hnone ⟨a, ha, h⟩)
  choose a ha using hchoose
  have hasph : ∀ j, a j ∈ Metric.sphere (0 : LinearMap.ker P) 1 := by
    intro j
    rw [Metric.mem_sphere, dist_zero_right]
    exact (ha j).1.1
  letI : ProperSpace (LinearMap.ker P) :=
    FiniteDimensional.proper ℝ _
  obtain ⟨b, _, φ, hφ, hlim⟩ :=
    (isCompact_sphere (0 : LinearMap.ker P) 1).tendsto_subseq hasph
  have hidx : StrictMono (fun j => φ j + N) := by
    intro i j hij
    change φ i + N < φ j + N
    have hij' := hφ hij
    omega
  obtain ⟨hbunit, hbsupport⟩ :=
    fiber_normal_limit P hK hp hv
      (z := fun j => z (φ j + N))
      (a := fun j => a (φ j))
      (fun j => hfront (φ j + N))
      (hx.comp hidx.tendsto_atTop) hxf
      (fun j => (ha (φ j)).1) hlim
  have hupper := hmargin b hbunit hbsupport
  have hinner :
      Tendsto (fun j => inner ℝ (a (φ j)) (ι d)) atTop
        (𝓝 (inner ℝ b (ι d))) :=
    hlim.inner tendsto_const_nhds
  have hlower : -(c / 2) ≤ inner ℝ b (ι d) :=
    ge_of_tendsto hinner (Eventually.of_forall fun j => (ha (φ j)).2.le)
  linarith only [hc, hupper, hlower]

end Projection
