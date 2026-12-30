-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Polar

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

theorem polar_forms (ε : ℝ) (hε : 0 < ε) :
    ∃ A : Forms 3, ∀ u i, A u i = row3 ε u i := by
  let B : (Fin 3 → ℝ) → Tri := fun w =>
    WithLp.toLp 2 ![w 0, (w 1 - w 0) / ε, (w 2 - w 0) / ε]
  have hl : Function.LeftInverse B (row3 ε) := by
    intro u
    ext i
    fin_cases i
    · rfl
    · change (u 0 + ε * u 1 - u 0) / ε = u 1
      rw [div_eq_iff hε.ne']
      ring
    · change (u 0 + ε * u 2 - u 0) / ε = u 2
      rw [div_eq_iff hε.ne']
      ring
  have hr : Function.RightInverse B (row3 ε) := by
    intro w
    funext i
    fin_cases i
    · rfl
    · change w 0 + ε * ((w 1 - w 0) / ε) = w 1
      field_simp [hε.ne'] <;> ring
    · change w 0 + ε * ((w 2 - w 0) / ε) = w 2
      field_simp [hε.ne'] <;> ring
  let A : Forms 3 :=
    { toFun := row3 ε
      invFun := B
      left_inv := hl
      right_inv := hr
      map_add' := by
        intro u w
        funext i
        fin_cases i
        · rfl
        · change (u 0 + w 0) + ε * (u 1 + w 1) =
            (u 0 + ε * u 1) + (w 0 + ε * w 1)
          ring
        · change (u 0 + w 0) + ε * (u 2 + w 2) =
            (u 0 + ε * u 2) + (w 0 + ε * w 2)
          ring
      map_smul' := by
        intro c u
        funext i
        fin_cases i
        · rfl
        · change c * u 0 + ε * (c * u 1) = c * (u 0 + ε * u 1)
          ring
        · change c * u 0 + ε * (c * u 2) = c * (u 0 + ε * u 2)
          ring }
  exact ⟨A, fun _ _ => rfl⟩

theorem limit_labels {v : ℕ → Oct → Tri} {x : Oct → Tri}
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 x))
    (hunit : ∀ k s, ‖v k s‖ = 1)
    (hs : ∀ k s i, if s i then 0 < row3 (ε k) (v k s) i else row3 (ε k) (v k s) i < 0) :
    limiting x := by
  have hvs (s : Oct) : Tendsto (fun k => v k s) atTop (𝓝 (x s)) :=
    tendsto_pi_nhds.mp hv s
  have hcoord (s : Oct) (i : Fin 3) :
      Tendsto (fun k => v k s i) atTop (𝓝 (x s i)) := by
    have hc : Continuous (fun u : Tri => u i) := by fun_prop
    exact (hc.tendsto (x s)).comp (hvs s)
  have hrow (s : Oct) (i : Fin 3) :
      Tendsto (fun k => row3 (ε k) (v k s) i) atTop (𝓝 (x s 0)) := by
    fin_cases i
    · exact hcoord s 0
    · simpa [row3] using (hcoord s 0).add (hε.mul (hcoord s 1))
    · simpa [row3] using (hcoord s 0).add (hε.mul (hcoord s 2))
  have hpos (s : Oct) (i : Fin 3) (hi : s i = true) : 0 ≤ x s 0 := by
    refine ge_of_tendsto (hrow s i) (Eventually.of_forall ?_)
    intro k
    apply le_of_lt
    simpa [hi] using hs k s i
  have hneg (s : Oct) (i : Fin 3) (hi : s i = false) : x s 0 ≤ 0 := by
    refine le_of_tendsto (hrow s i) (Eventually.of_forall ?_)
    intro k
    apply le_of_lt
    simpa [hi] using hs k s i
  refine ⟨?_, hpos north 0 rfl, hneg south 0 rfl, ?_⟩
  · intro s
    have hu : Tendsto (fun k => ‖v k s‖) atTop (𝓝 (1 : ℝ)) := by
      simp only [hunit]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (hvs s).norm hu
  · intro s hn hso
    apply le_antisymm
    · by_contra h
      apply hn
      funext i
      cases hi : s i with
      | false => exact (h (hneg s i hi)).elim
      | true => rfl
    · by_contra h
      apply hso
      funext i
      cases hi : s i with
      | false => rfl
      | true => exact (h (hpos s i hi)).elim

end Projection
