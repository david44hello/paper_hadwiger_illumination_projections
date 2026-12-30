-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.GlobalBackward
public import Projection.UniquenessODE
public import Projection.SuffixLipschitz
public import Projection.OptimizerLower

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

/-- The optimizer for a known solution. -/
theorem optimizer_exact {c T : ℝ} {R s W : ℝ → ℝ}
    (hs : BackwardSolution c T R s W) (hc : 0 ≤ c)
    (he : ∀ t ∈ Ioc 0 T, tailLog W t (s t) = 2*(binEntropy t+c))
    {q b : ℝ} (hq : ValidCut c T q) (hb : 0 < b) (heq : clipRate W q = b) :
    value c b = (cutMass W q)⁻¹ ∧
    ∃ μ : Measure ℝ, Prob μ ∧
      μ = (volume.restrict (Icc 0 1)).withDensity
        (fun x => ENNReal.ofReal (value c b * truncate W q x)) ∧
      testValue c b μ = value c b := by
  obtain ⟨μ,hμ,hform,hl,hu⟩ := hs.optimizer_upper hc he hq hb heq
  have hm := (hs.cut_data he hq).2.2.2
  have hlower : 1 ≤ value c b * cutMass W q := by
    rcases hq.1.1.eq_or_lt with h|h
    · subst q
      have hc' := hq.2 rfl
      have he' := (hs.at_zero he hc').2.symm.trans heq
      rw [← he']
      exact hs.optimizer_lower_zero hc' he
    · exact hs.optimizer_lower_pos hc he ⟨h,hq.1.2⟩ hb heq
  have hlower' : (cutMass W q)⁻¹ ≤ value c b := by
    rw [← one_div]
    exact (div_le_iff₀ hm).mpr hlower
  have hval := le_antisymm (hl.trans hu) hlower'
  exact ⟨hval,μ,hμ,by rw [hval]; exact hform,le_antisymm (hu.trans hlower') hl⟩

/-- Theorem 1.10. The scalar root and terminal time determine a unique
continuous solution. The last clause gives the minimizing probability law. -/
theorem backward {c : ℝ} (hc : 0 ≤ c) :
    ∃ (T : ℝ) (R s W : ℝ → ℝ),
      T ∈ Ioo (0 : ℝ) (1/2) ∧ peak c = curve c T ∧
      (∀ t ∈ Icc (0 : ℝ) (1/2), t ≠ T → curve c t < curve c T) ∧
      (∀ t ∈ Ioo (0 : ℝ) (1/2), ∀ u : ℝ, u = R t ↔
         1 < u ∧ u - 1 - log u = 2 * log ((1-t)/t)) ∧
      BackwardSolution c T R s W ∧
      (∀ s' W', BackwardSolution c T R s' W' → EqOn s s' (Ioc 0 T)) ∧
      (∀ a ∈ Ioc (0:ℝ) T, ∃ L : ℝ, 0 ≤ L ∧
        ∀ x ∈ Icc a T, ∀ y ∈ Icc a T, |s x - s y| ≤ L * |x-y|) ∧
      StrictAntiOn W (Ioc 0 T) ∧ (0 < c → IntegrableOn W (Ioc 0 1)) ∧
      (∀ t ∈ Ioc 0 T, tailLog W t (s t) = 2*(binEntropy t+c)) ∧
      (∀ q, ValidCut c T q → GoodThreshold W q) ∧
      (∀ b, 0 < b → b ∈ Icc c (critical c) →
        (∃! q, ValidCut c T q ∧ clipRate W q = b) ∧
        ∀ q, ValidCut c T q → clipRate W q = b →
          (q = 0 ↔ b = c ∧ 0 < c) ∧
          value c b = (cutMass W q)⁻¹ ∧
          ∃ μ : Measure ℝ, Prob μ ∧
            μ = (volume.restrict (Icc 0 1)).withDensity
              (fun x => ENNReal.ofReal (value c b * truncate W q x)) ∧
            testValue c b μ = value c b) := by
  obtain ⟨T,R,ht,hb,hmax,_,hr,hterm⟩ := backward_terminal hc
  obtain ⟨s,W,hs,he⟩ := backward_exists hc ht hb
    (fun t h => (hr t h (R t)).mp rfl) hterm
  refine ⟨T,R,s,W,ht,hb,hmax,hr,hs,fun _ _ h => backward_unique hs h,
    fun _ h => suffix_lipschitz hs h,hs.decreasing.2,
    fun h => W_integrable h hs he,he,fun _ h => (hs.cut_data he h).2.2.1,?_⟩
  intro b hb' hb''
  have huniq := hs.rate_inverse he hc hb' hb''
  refine ⟨huniq,?_⟩
  intro q hq heq
  refine ⟨?_,optimizer_exact hs hc he hq hb' heq⟩
  constructor
  · rintro rfl
    exact ⟨heq.symm.trans (hs.at_zero he (hq.2 rfl)).2,hq.2 rfl⟩
  · rintro ⟨hbc,hc'⟩
    exact huniq.unique (show ValidCut c T q ∧ clipRate W q = b from ⟨hq,heq⟩)
      (show ValidCut c T 0 ∧ clipRate W 0 = b from
        ⟨⟨⟨le_rfl,ht.1.le⟩,fun _ => hc'⟩,(hs.at_zero he hc').2.trans hbc.symm⟩)

end Projection
