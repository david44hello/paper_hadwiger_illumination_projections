-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Polar

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

theorem compact_oct {R : ℝ} (v : ℕ → Oct → Tri)
    (hu : ∀ k s, ‖v k s‖ = 1)
    (hs : ∀ k, Supports (Set.range (v k)) R) :
    ∃ (x : Oct → Tri) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (v ∘ φ) atTop (𝓝 x) ∧
      Supports (Set.range x) R := by
  let K : Set (Oct → Tri) :=
    Set.univ.pi (fun _ => Metric.sphere (0 : Tri) 1)
  have hK : IsCompact K := by
    exact isCompact_univ_pi fun _ => isCompact_sphere (0 : Tri) 1
  have hv : ∀ k, v k ∈ K := by
    intro k s _
    simpa only [Metric.mem_sphere, dist_zero_right] using hu k s
  obtain ⟨x, _, φ, hφ, hlim⟩ := hK.tendsto_subseq hv
  refine ⟨x, φ, hφ, hlim, ?_⟩
  intro y hy
  by_contra h
  have hlt : ∀ s, ⟪y, x s⟫ < R := by
    intro s
    exact lt_of_not_ge fun hge => h ⟨x s, ⟨s, rfl⟩, hge⟩
  have hev : ∀ᶠ k in atTop, ∀ s, ⟪y, v (φ k) s⟫ < R := by
    refine Filter.eventually_all.mpr ?_
    intro s
    have ht : Tendsto (fun k => v (φ k) s) atTop (𝓝 (x s)) :=
      (tendsto_pi_nhds.mp hlim) s
    have hi : Tendsto (fun k => ⟪y, v (φ k) s⟫) atTop (𝓝 ⟪y, x s⟫) :=
      tendsto_const_nhds.inner ht
    have hR : ∀ᶠ z : ℝ in 𝓝 ⟪y, x s⟫, z < R :=
      Iio_mem_nhds (hlt s)
    exact hi.eventually hR
  obtain ⟨k, hk⟩ := hev.exists
  obtain ⟨u, ⟨s, rfl⟩, hge⟩ := hs (φ k) y hy
  exact (hk s).not_ge hge

end Projection
