-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- Adapted to export marked and midpoint cover constructions, affine transport and cube graph data.

public import HadwigerChromatic.Defs
public import HadwigerChromatic.Core.Basic
public import HadwigerChromatic.Core.Witnesses
public import HadwigerChromatic.Core.Parallelotope
public import HadwigerChromatic.Core.FiberTilt
public import HadwigerChromatic.Core.DanzerGrunbaum
public import HadwigerChromatic.Core.PlanarCross
public import HadwigerChromatic.Core.FiberTiltBridge
public import Mathlib.Tactic

/-!
# Binary-Cube Tower Two-List Base Cover (Theorem 10.1(d))

Supporting module for `HadwigerChromatic.ThreeDim.ClosedCap`: constructs two-list base covers
with `2 * |vert(B)| + b ≤ 2 * 2^n` for every binary-cube tower `IsBinaryCubeTower B`.
-/

open Set Finset Filter Topology
open scoped RealInnerProductSpace Classical

@[expose] public section

namespace HadwigerChromatic.ThreeDim

private lemma exposedFace_isPolytope_and_verts {n : ℕ} {B F : Set (Euc n)}
    (hB_poly : IsPolytope B) (hF : IsExposedFace B F) :
    F = convexHull ℝ (vertSet B ∩ F) ∧ vertSet F = vertSet B ∩ F := by
  obtain ⟨hFB, f, hf_eq⟩ := hF
  have hF_conv : Convex ℝ F := by
    rw [hf_eq]; intro a ha b hb α β hα hβ hαβ
    refine ⟨hB_poly.convex ha.1 hb.1 hα hβ hαβ, fun y hy => ?_⟩
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h1 : f y ≤ f a := ha.2 y hy
    have h2 : f y ≤ f b := hb.2 y hy
    have h3 : (α + β) * f y = f y := by rw [hαβ, one_mul]
    nlinarith
  have hF_comp : IsCompact F := by
    rw [hf_eq]
    refine IsCompact.of_isClosed_subset hB_poly.isCompact ?_ (fun _ hx => hx.1)
    have : {x ∈ B | ∀ y ∈ B, f y ≤ f x} = B ∩ ⋂ y ∈ B, {x | f y ≤ f x} := by ext x; simp
    rw [this]
    exact hB_poly.isCompact.isClosed.inter (isClosed_biInter fun y _ =>
      isClosed_le continuous_const f.continuous_of_finiteDimensional)
  have hv_eq : vertSet F = vertSet B ∩ F := by
    ext x; constructor
    · rintro ⟨hxF, hx_ext⟩
      refine ⟨⟨hFB hxF, fun a ha b hb hab => ?_⟩, hxF⟩
      obtain ⟨t, s, ht, hs, hts, hcomb⟩ := hab
      have hfx : ∀ y ∈ B, f y ≤ f x := (hf_eq ▸ hxF : x ∈ {z ∈ B | ∀ y ∈ B, f y ≤ f z}).2
      have hf_eq_ab : t * f a + s * f b = f x := by
        have := congrArg f hcomb; simpa [map_add, map_smul, smul_eq_mul] using this
      have h1 : f a ≤ f x := hfx a ha
      have h2 : f b ≤ f x := hfx b hb
      have hsum : t * (f x - f a) + s * (f x - f b) = 0 := by
        rw [mul_sub, mul_sub]
        have hts_f : t * f x + s * f x = f x := by rw [← add_mul, hts, one_mul]
        linarith
      have hfa : f a = f x := by
        have hnn1 : 0 ≤ t * (f x - f a) := mul_nonneg ht.le (sub_nonneg.mpr h1)
        have hnn2 : 0 ≤ s * (f x - f b) := mul_nonneg hs.le (sub_nonneg.mpr h2)
        have : t * (f x - f a) = 0 := by linarith
        rcases mul_eq_zero.mp this with ht0 | hdiff
        · exact absurd ht0 ht.ne'
        · linarith
      have hfb : f b = f x := by
        have hnn1 : 0 ≤ t * (f x - f a) := mul_nonneg ht.le (sub_nonneg.mpr h1)
        have hnn2 : 0 ≤ s * (f x - f b) := mul_nonneg hs.le (sub_nonneg.mpr h2)
        have : s * (f x - f b) = 0 := by linarith
        rcases mul_eq_zero.mp this with hs0 | hdiff
        · exact absurd hs0 hs.ne'
        · linarith
      have haF : a ∈ F := hf_eq ▸ ⟨ha, fun y hy => hfa.symm ▸ hfx y hy⟩
      have hbF : b ∈ F := hf_eq ▸ ⟨hb, fun y hy => hfb.symm ▸ hfx y hy⟩
      exact hx_ext haF hbF ⟨t, s, ht, hs, hts, hcomb⟩
    · rintro ⟨⟨_, hx_ext⟩, hxF⟩
      exact ⟨hxF, fun a ha b hb hab => hx_ext (hFB ha) (hFB hb) hab⟩
  have hfin : (vertSet B ∩ F).Finite := hB_poly.extremePoints_finite.subset Set.inter_subset_left
  have hcl := closure_convexHull_extremePoints hF_comp hF_conv
  rw [← hv_eq] at hfin
  have hch_comp : IsCompact (convexHull ℝ (vertSet F)) := hfin.isCompact_convexHull (𝕜 := ℝ)
  rw [hv_eq] at hch_comp
  change closure (convexHull ℝ (vertSet F)) = F at hcl
  rw [hv_eq, hch_comp.isClosed.closure_eq] at hcl
  exact ⟨hcl.symm, hv_eq⟩

/-- A marked two-color base cover of `B ⊆ ℝ^n` with `z` marked vertices and `e` extras.
Every vertex `p` has a color `vColor p` and a serving direction `vDir p` illuminating `p`.
Every nonvertex `x ∈ B \ vertSet B` is illuminated either by `vDir p` for some marked vertex `p ∈ Z`,
or by occurrences of both colors `true` and `false`. -/
def MarkedTwoColorCover {n : ℕ} (B : Set (Euc n)) (z e : ℕ) : Prop :=
  ∃ (vColor : vertSet B → Bool) (vDir : vertSet B → Euc n)
    (Z : Finset (vertSet B)) (eColor : Fin e → Bool) (eDir : Fin e → Euc n),
    Z.card ≤ z ∧
    (∀ p : vertSet B, Illuminates B (vDir p) p.1) ∧
    (∀ x ∈ B \ vertSet B,
      (∃ p ∈ Z, Illuminates B (vDir p) x) ∨
      (∀ c : Bool,
        (∃ p : vertSet B, vColor p = c ∧ Illuminates B (vDir p) x) ∨
        (∃ j : Fin e, eColor j = c ∧ Illuminates B (eDir j) x)))

/-- Duplicating each marked vertex's direction as an opposite-color extra turns a
`MarkedTwoColorCover B z e` into a `HasTwoListBaseCover B (z + e)`. -/
lemma twoList_of_marked {n z e : ℕ} {B : Set (Euc n)}
    (h : MarkedTwoColorCover B z e) :
    ∃ b : ℕ, b ≤ z + e ∧ HasTwoListBaseCover B b := by
  obtain ⟨vColor, vDir, Z, eColor, eDir, hZcard, hv, hnv⟩ := h
  let b : ℕ := Z.card + e
  have hb : b ≤ z + e := Nat.add_le_add_right hZcard e
  let eZ : Fin Z.card ≃ {p // p ∈ Z} := Z.equivFin.symm
  let eColor' : Fin b → Bool := fun k =>
    if hk : k.val < Z.card then
      !(vColor (eZ ⟨k.val, hk⟩).1)
    else
      eColor ⟨k.val - Z.card, by omega⟩
  let eDir' : Fin b → Euc n := fun k =>
    if hk : k.val < Z.card then
      vDir (eZ ⟨k.val, hk⟩).1
    else
      eDir ⟨k.val - Z.card, by omega⟩
  refine ⟨b, hb, vColor, vDir, eColor', eDir', hv, ?_⟩
  intro x hx c
  rcases hnv x hx with ⟨p, hpZ, hp_ill⟩ | hboth
  · by_cases hc : vColor p = c
    · exact Or.inl ⟨p, hc, hp_ill⟩
    · right
      let iZ : Fin Z.card := eZ.symm ⟨p, hpZ⟩
      let k : Fin b := ⟨iZ.val, Nat.lt_of_lt_of_le iZ.isLt (Nat.le_add_right _ _)⟩
      refine ⟨k, ?_, ?_⟩
      · simp only [eColor', k, iZ.isLt, ↓reduceDIte]
        have heq : eZ ⟨iZ.val, iZ.isLt⟩ = ⟨p, hpZ⟩ := eZ.apply_symm_apply ⟨p, hpZ⟩
        rw [heq]
        cases hp : vColor p <;> cases c <;> simp_all
      · simp only [eDir', k, iZ.isLt, ↓reduceDIte]
        have heq : eZ ⟨iZ.val, iZ.isLt⟩ = ⟨p, hpZ⟩ := eZ.apply_symm_apply ⟨p, hpZ⟩
        rw [heq]; exact hp_ill
  · rcases hboth c with ⟨p, hpc, hp_ill⟩ | ⟨j, hjc, hj_ill⟩
    · exact Or.inl ⟨p, hpc, hp_ill⟩
    · right
      let k : Fin b := ⟨Z.card + j.val, Nat.add_lt_add_left j.isLt Z.card⟩
      have hnot : ¬ (k.val < Z.card) := by dsimp [k]; omega
      refine ⟨k, ?_, ?_⟩
      · simp only [eColor', hnot, ↓reduceDIte, k, Nat.add_sub_cancel_left]; exact hjc
      · simp only [eDir', hnot, ↓reduceDIte, k, Nat.add_sub_cancel_left]; exact hj_ill

private lemma direction_serves_face' {n : ℕ}
    {B : Set (Euc n)} (hB : IsConvexBody B)
    {p x u : Euc n} (hp : p ∈ frontier B) (hx : x ∈ B)
    (hface : p ∈ minExposedFace B x) (hu : Illuminates B u p) :
    Illuminates B u x := by
  by_cases hi : x ∈ interior B
  · exact illuminates_of_mem_interior hu.1 hi
  have hfr : x ∈ frontier B := by rw [hB.frontier_eq_sdiff]; exact ⟨hx, hi⟩
  apply (illuminates_iff_forall_outwardNormal_neg hB hfr hu.1).mpr
  intro N hN
  let F := {y ∈ B | ∀ w ∈ B, N w ≤ N y}
  have hF : IsExposedFace B F := ⟨fun _ h => h.1, N, rfl⟩
  have hxF : x ∈ F := ⟨hx, hN.2.2⟩
  have hpF : p ∈ F := Set.mem_sInter.mp hface F ⟨hF, hxF⟩
  exact (illuminates_iff_forall_outwardNormal_neg hB hp hu.1).mp hu N
    ⟨hpF.1, hN.2.1, hpF.2⟩

private lemma interior_image_of_surjective_linear' {n r : ℕ}
    (π : Euc (n + r) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
    {K : Set (Euc (n + r))} {y : Euc (n + r)} (hy : y ∈ interior K) :
    π y ∈ interior (π '' K) := by
  have hopen : IsOpenMap π :=
    ContinuousLinearMap.isOpenMap (LinearMap.toContinuousLinearMap π) hπ
  exact interior_maximal (Set.image_mono interior_subset) (hopen _ isOpen_interior) ⟨y, hy, rfl⟩

private lemma marked_of_bipartite {n : ℕ} (hn : 1 ≤ n)
    {B : Set (Euc n)} (hB : IsConvexBody B) (hpoly : IsPolytope B)
    (color : vertSet B → Bool)
    (hcolor : ∀ p q : vertSet B, (polytopeGraph B).Adj p q → color p ≠ color q) :
    MarkedTwoColorCover B 0 0 := by
  have : Nontrivial (Euc n) := by
    refine ⟨⟨0, WithLp.toLp 2 (Pi.single ⟨0, hn⟩ (1 : ℝ)), fun h => ?_⟩⟩
    have := congrArg (fun v : Euc n => v ⟨0, hn⟩) h; simp at this
  obtain ⟨y, hy⟩ := hB.interior_nonempty
  let d : vertSet B → Euc n := fun p => y - p.1
  have hfr (p : vertSet B) : p.1 ∈ frontier B := hB.extremePoints_subset_frontier p.2
  have hd (p : vertSet B) : Illuminates B (d p) p.1 := by
    have hne : y ≠ p.1 := by
      intro he; have hp := hfr p; rw [hB.frontier_eq_sdiff] at hp; exact hp.2 (he ▸ hy)
    refine ⟨sub_ne_zero.mpr hne, 1, by norm_num, ?_⟩
    simpa [d] using hy
  refine ⟨color, d, ∅, Fin.elim0, Fin.elim0, by simp, hd, ?_⟩
  intro x hx
  right; intro c
  obtain ⟨p, q, hpq, hp, hq⟩ := exists_edge_in_minExposedFace hB hpoly hx.1 hx.2
  have hcp := hcolor p q hpq
  left
  by_cases hpc : color p = c
  · exact ⟨p, hpc, direction_serves_face' hB (hfr p) hx.1 hp (hd p)⟩
  · have hqc : color q = c := by cases hp' : color p <;> cases hq' : color q <;> cases c <;> simp_all
    exact ⟨q, hqc, direction_serves_face' hB (hfr q) hx.1 hq (hd q)⟩

/-! ### Affine invariance of `vertSet` and `MarkedTwoColorCover` -/

private lemma affine_weighted_pair' {n : ℕ}
    (e : Euc n ≃ᵃ[ℝ] Euc n) (u v : Euc n) (a b : ℝ) (hab : a + b = 1) :
    e (a • u + b • v) = a • e u + b • e v := by
  have he (x : Euc n) : e x = e.linear x + e 0 := by
    simpa [vadd_eq_add] using e.map_vadd' (0 : Euc n) x
  rw [he (a • u + b • v), he u, he v, map_add, map_smul, map_smul]
  have hc : a • e 0 + b • e 0 = e 0 := by rw [← add_smul, hab, one_smul]
  rw [smul_add, smul_add]
  calc a • e.linear u + b • e.linear v + e 0
      = a • e.linear u + b • e.linear v + (a • e 0 + b • e 0) := by rw [hc]
    _ = a • e.linear u + a • e 0 + (b • e.linear v + b • e 0) := by abel

private lemma affine_vertex_forward' {n : ℕ}
    (e : Euc n ≃ᵃ[ℝ] Euc n) {B : Set (Euc n)} {x : Euc n}
    (hx : x ∈ vertSet B) : e x ∈ vertSet (e '' B) := by
  refine ⟨Set.mem_image_of_mem e hx.1, ?_⟩
  intro y hy z hz hseg
  obtain ⟨y', hy', rfl⟩ := hy
  obtain ⟨z', hz', rfl⟩ := hz
  have hs : x ∈ openSegment ℝ y' z' := by
    obtain ⟨a, b, ha, hb, hab, he⟩ := hseg
    refine ⟨a, b, ha, hb, hab, e.injective ?_⟩
    rw [affine_weighted_pair' e y' z' a b hab]; exact he
  exact congrArg e (hx.2 hy' hz' hs)

private lemma affine_image_inverse' {n : ℕ} (e : Euc n ≃ᵃ[ℝ] Euc n)
    (B : Set (Euc n)) : e.symm '' (e '' B) = B := by
  ext x; constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy
  · intro hx; exact ⟨e x, Set.mem_image_of_mem _ hx, e.symm_apply_apply x⟩

private lemma affine_vertex_backward' {n : ℕ}
    (e : Euc n ≃ᵃ[ℝ] Euc n) {B : Set (Euc n)} {x : Euc n}
    (hx : x ∈ vertSet (e '' B)) : e.symm x ∈ vertSet B := by
  have h := affine_vertex_forward' e.symm hx; rwa [affine_image_inverse'] at h

lemma affine_vertex_set' {n : ℕ}
    (e : Euc n ≃ᵃ[ℝ] Euc n) (B : Set (Euc n)) :
    vertSet (e '' B) = e '' vertSet B := by
  ext x; constructor
  · intro hx; exact ⟨e.symm x, affine_vertex_backward' e hx, e.apply_symm_apply x⟩
  · rintro ⟨y, hy, rfl⟩; exact affine_vertex_forward' e hy

private lemma affine_light' {n : ℕ}
    (e : Euc n ≃ᵃ[ℝ] Euc n) {B : Set (Euc n)} {u x : Euc n}
    (h : Illuminates B u x) : Illuminates (e '' B) (e.linear u) (e x) := by
  obtain ⟨hu, t, ht, hx⟩ := h
  refine ⟨fun he => hu (e.linear.injective (by simpa using he)), t, ht, ?_⟩
  have hopen : IsOpen (e '' interior B) := (affineEquivHomeo e).isOpenMap _ isOpen_interior
  have hsub : e '' interior B ⊆ interior (e '' B) :=
    interior_maximal (Set.image_mono interior_subset) hopen
  apply hsub
  refine ⟨x + t • u, hx, ?_⟩
  have he : e (t • u + x) = e.linear (t • u) + e x := by
    simpa [vadd_eq_add] using e.map_vadd' x (t • u)
  rw [add_comm x, he, map_smul, add_comm]

lemma marked_affine {n z e : ℕ}
    (φ : Euc n ≃ᵃ[ℝ] Euc n) {B : Set (Euc n)}
    (h : MarkedTwoColorCover B z e) :
    MarkedTwoColorCover (φ '' B) z e := by
  obtain ⟨vc, vd, Z, ec, ed, hZc, hv, hnv⟩ := h
  let fwd : vertSet B ≃ vertSet (φ '' B) :=
    { toFun := fun p => ⟨φ p.1, affine_vertex_forward' φ p.2⟩
      invFun := fun p => ⟨φ.symm p.1, affine_vertex_backward' φ p.2⟩
      left_inv := fun p => Subtype.ext (φ.symm_apply_apply p.1)
      right_inv := fun p => Subtype.ext (φ.apply_symm_apply p.1) }
  refine ⟨fun p => vc (fwd.symm p), fun p => φ.linear (vd (fwd.symm p)),
    Z.image fwd, ec, fun j => φ.linear (ed j), Finset.card_image_le.trans hZc, ?_, ?_⟩
  · intro p
    have hp := affine_light' φ (hv (fwd.symm p))
    simpa [fwd] using hp
  · intro x hx
    obtain ⟨y, hyB, rfl⟩ := hx.1
    have hynv : y ∉ vertSet B := fun hy => hx.2 (affine_vertex_forward' φ hy)
    rcases hnv y ⟨hyB, hynv⟩ with ⟨p, hpZ, hp_ill⟩ | hboth
    · left
      refine ⟨fwd p, Finset.mem_image_of_mem fwd hpZ, ?_⟩
      simpa [fwd] using affine_light' φ hp_ill
    · right; intro c
      rcases hboth c with ⟨p, hpc, hp_ill⟩ | ⟨j, hjc, hj_ill⟩
      · left; exact ⟨fwd p, by simpa [fwd] using hpc, by simpa [fwd] using affine_light' φ hp_ill⟩
      · right; exact ⟨j, hjc, affine_light' φ hj_ill⟩

/-! ### Combinatorial cubes (`IsCombinatorialCube B`) -/

private lemma exposedFace_singleton_iff_mem_vertSet {n : ℕ}
    {B : Set (Euc n)} (hB : IsConvexBody B) (hpoly : IsPolytope B) (x : Euc n) :
    IsExposedFace B {x} ↔ x ∈ vertSet B := by
  constructor
  · rintro ⟨hsub, N, hN⟩
    have hxB : x ∈ B := hsub rfl
    refine ⟨hxB, ?_⟩
    intro y hy z hz hseg
    obtain ⟨a, b, ha, hb, hab, hxy⟩ := hseg
    have hmax : ∀ w ∈ B, N w ≤ N x := fun w hw => by
      have : x ∈ {u ∈ B | ∀ v ∈ B, N v ≤ N u} := by rw [← hN]; rfl
      exact this.2 w hw
    have hyN : N y ≤ N x := hmax y hy
    have hzN : N z ≤ N x := hmax z hz
    have hlin : a * N y + b * N z = N x := by
      have := congrArg N hxy
      simpa only [map_add, map_smul, smul_eq_mul] using this
    have hy_eq : N y = N x := by
      have h1 : a * N y ≤ a * N x := mul_le_mul_of_nonneg_left hyN ha.le
      have h2 : b * N z ≤ b * N x := mul_le_mul_of_nonneg_left hzN hb.le
      have hsum_eq : a * N x + b * N x = N x := by rw [← add_mul, hab, one_mul]
      have ha_eq : a * N y = a * N x := by linarith
      exact mul_left_cancel₀ ha.ne' ha_eq
    have hy_mem : y ∈ ({x} : Set (Euc n)) := by
      rw [hN]; exact ⟨hy, fun w hw => by rw [hy_eq]; exact hmax w hw⟩
    exact hy_mem
  · intro hx
    -- Every extreme point of a polytope is exposed!
    -- Indeed, `B = convexHull (vertSet B)`, and `x ∉ convexHull (vertSet B \ {x})`, which is compact & convex!
    let V : Finset (Euc n) := hpoly.extremePoints_finite.toFinset
    have hxV : x ∈ V := hpoly.extremePoints_finite.mem_toFinset.mpr hx
    let S : Set (Euc n) := convexHull ℝ ((V.erase x : Finset (Euc n)) : Set (Euc n))
    have hS_conv : Convex ℝ S := convex_convexHull ℝ _
    have hS_comp : IsCompact S := (V.erase x).finite_toSet.isCompact_convexHull (𝕜 := ℝ)
    have hx_notS : x ∉ S := by
      intro hxS
      dsimp only [S] at hxS
      rw [Finset.convexHull_eq] at hxS
      obtain ⟨w, hw0, hw1, hsum⟩ := hxS
      rw [Finset.centerMass_eq_of_sum_1 (V.erase x) id hw1] at hsum
      simp only [id_eq] at hsum
      have hx_mem_seg : ∀ y ∈ V.erase x, w y = 0 := by
        intro y hy
        by_contra hwy
        have hpos : 0 < w y := lt_of_le_of_ne (hw0 y hy) (Ne.symm hwy)
        have hne_yx : y ≠ x := (Finset.mem_erase.mp hy).1
        by_cases hw_eq1 : w y = 1
        · have hrest : ∀ z ∈ V.erase x, z ≠ y → w z = 0 := by
            intro z hz hzy
            have hle : w y + w z ≤ ∑ u ∈ V.erase x, w u := by
              have := Finset.sum_le_sum_of_subset_of_nonneg (s := {y, z}) (t := V.erase x)
                (by intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption)
                (fun u hu _ => hw0 u hu)
              rwa [Finset.sum_pair hzy.symm] at this
            linarith [hw0 z hz]
          have hxy : y = x := by
            rw [← hsum,
              Finset.sum_eq_single y (fun z hz hzy => by rw [hrest z hz hzy, zero_smul]) (fun h => absurd hy h),
              hw_eq1, one_smul]
          exact hne_yx hxy
        · have hlt1 : w y < 1 := lt_of_le_of_ne
            (by calc w y ≤ ∑ u ∈ V.erase x, w u := Finset.single_le_sum hw0 hy
                  _ = 1 := hw1) hw_eq1
          have h1m : 0 < 1 - w y := sub_pos.mpr hlt1
          let z : Euc n := (1 - w y)⁻¹ • ∑ u ∈ (V.erase x).erase y, w u • u
          have hzB : z ∈ B := by
            have hsum_er : ∑ u ∈ (V.erase x).erase y, (1 - w y)⁻¹ * w u = 1 := by
              rw [← Finset.mul_sum]
              have hadd := Finset.add_sum_erase (V.erase x) w hy
              have : ∑ u ∈ (V.erase x).erase y, w u = 1 - w y := by linarith
              rw [this, inv_mul_cancel₀ h1m.ne']
            have hz_eq : z = ∑ u ∈ (V.erase x).erase y, ((1 - w y)⁻¹ * w u) • u := by
              dsimp [z]; rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun u _ => by rw [smul_smul]
            rw [hz_eq]
            exact hB.convex.sum_mem (fun u hu => mul_nonneg (inv_nonneg.mpr h1m.le) (hw0 u (Finset.mem_of_mem_erase hu)))
              hsum_er (fun u hu => (hpoly.extremePoints_finite.mem_toFinset.mp
                (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))).1)
          have hx_comb : w y • y + (1 - w y) • z = x := by
            dsimp [z]
            rw [smul_smul, mul_inv_cancel₀ h1m.ne', one_smul]
            exact (Finset.add_sum_erase (V.erase x) (fun u => w u • u) hy).trans hsum
          have hyB : y ∈ B := (hpoly.extremePoints_finite.mem_toFinset.mp (Finset.mem_of_mem_erase hy)).1
          have hxy : y = x := hx.2 hyB hzB ⟨w y, 1 - w y, hpos, h1m, by ring, hx_comb⟩
          exact hne_yx hxy
      have h0 : ∑ y ∈ V.erase x, w y = 0 := Finset.sum_eq_zero hx_mem_seg
      linarith
    by_cases hSne : S.Nonempty
    · obtain ⟨f, u, v, hfu, huv, hfx⟩ :=
        geometric_hahn_banach_compact_closed hS_conv hS_comp (convex_singleton x) isClosed_singleton
          (Set.disjoint_singleton_right.mpr hx_notS)
      have hfx' : u < f x := huv.trans (hfx x rfl)
      refine ⟨Set.singleton_subset_iff.mpr hx.1, f.toLinearMap, ?_⟩
      ext y
      simp only [Set.mem_singleton_iff, Set.mem_setOf_eq, ContinuousLinearMap.coe_coe]
      constructor
      · intro hyx
        rw [hyx]
        refine ⟨hx.1, fun w hw => ?_⟩
        rw [← hpoly.convexHull_extremePoints] at hw
        have hVeq : (V : Set (Euc n)) = B.extremePoints ℝ := hpoly.extremePoints_finite.coe_toFinset
        rw [← hVeq, Finset.convexHull_eq] at hw
        obtain ⟨c, hc0, hc1, hcsum⟩ := hw
        rw [Finset.centerMass_eq_of_sum_1 V id hc1] at hcsum
        simp only [id_eq] at hcsum
        rw [← hcsum, map_sum]
        have hstep : ∑ z ∈ V, f (c z • z) = ∑ z ∈ V, c z * f z :=
          Finset.sum_congr rfl fun z _ => by rw [map_smul, smul_eq_mul]
        rw [hstep]
        have hle : ∑ z ∈ V, c z * f z ≤ ∑ z ∈ V, c z * f x := by
          apply Finset.sum_le_sum; intro z hz
          by_cases hzx : z = x
          · rw [hzx]
          · have hzS : z ∈ S := subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨hzx, hz⟩)
            exact mul_le_mul_of_nonneg_left ((hfu z hzS).le.trans hfx'.le) (hc0 z hz)
        rwa [← Finset.sum_mul, hc1, one_mul] at hle
      · rintro ⟨hyB, hymax⟩
        by_contra hyx
        rw [← hpoly.convexHull_extremePoints] at hyB
        have hVeq : (V : Set (Euc n)) = B.extremePoints ℝ := hpoly.extremePoints_finite.coe_toFinset
        rw [← hVeq, Finset.convexHull_eq] at hyB
        obtain ⟨c, hc0, hc1, hcsum⟩ := hyB
        rw [Finset.centerMass_eq_of_sum_1 V id hc1] at hcsum
        simp only [id_eq] at hcsum
        have hlt_all : ∀ z ∈ V, z ≠ x → f z < f x := fun z hz hzx =>
          (hfu z (subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨hzx, hz⟩))).trans hfx'
        have hex_other : ∃ z ∈ V, z ≠ x ∧ 0 < c z := by
          by_contra hall; push Not at hall
          have h0 : ∀ z ∈ V, z ≠ x → c z = 0 := fun z hz hzx => le_antisymm (hall z hz hzx) (hc0 z hz)
          have hcx : c x = 1 := by
            rw [← hc1, Finset.sum_eq_single x h0 (fun h => absurd hxV h)]
          have : y = x := by
            rw [← hcsum,
              Finset.sum_eq_single x (fun z hz hzx => by rw [h0 z hz hzx, zero_smul]) (fun h => absurd hxV h),
              hcx, one_smul]
          exact hyx this
        obtain ⟨z₀, hz₀V, hz₀x, hcz₀⟩ := hex_other
        have hfy_lt : f y < f x := by
          rw [← hcsum, map_sum]
          calc ∑ z ∈ V, f (c z • z) = ∑ z ∈ V, c z * f z := by
                  refine Finset.sum_congr rfl fun z _ => by rw [map_smul, smul_eq_mul]
            _ < ∑ z ∈ V, c z * f x := by
                  apply Finset.sum_lt_sum
                  · intro z hz
                    by_cases hzx : z = x
                    · subst hzx; exact le_rfl
                    · exact mul_le_mul_of_nonneg_left (hlt_all z hz hzx).le (hc0 z hz)
                  · exact ⟨z₀, hz₀V, mul_lt_mul_of_pos_left (hlt_all z₀ hz₀V hz₀x) hcz₀⟩
            _ = f x := by rw [← Finset.sum_mul, hc1, one_mul]
        have := hymax x hx.1
        linarith
    · -- `V.erase x = ∅`, so `B = {x}`
      have hBeq : B = {x} := by
        ext y; constructor
        · intro hyB
          rw [← hpoly.convexHull_extremePoints] at hyB
          have hVsub : vertSet B ⊆ {x} := by
            intro z hz
            by_contra hzx
            exact hSne ⟨z, subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨hzx, hpoly.extremePoints_finite.mem_toFinset.mpr hz⟩)⟩
          have : y ∈ convexHull ℝ ({x} : Set (Euc n)) := convexHull_mono hVsub hyB
          simpa using this
        · rintro rfl; exact hx.1
      refine ⟨Set.singleton_subset_iff.mpr hx.1, 0, ?_⟩
      ext y; simp [hBeq]

private lemma exposedFace_nonempty_of_compact {n : ℕ}
    {B F : Set (Euc n)} (hB : IsConvexBody B) (hF : IsExposedFace B F) :
    F.Nonempty := by
  obtain ⟨_, f, rfl⟩ := hF
  obtain ⟨x, hxB, hxmax⟩ :=
    hB.isCompact.exists_isMaxOn hB.nonempty f.continuous_of_finiteDimensional.continuousOn
  exact ⟨x, hxB, fun y hy => hxmax hy⟩

private lemma isMinimal_exposedFace_iff {n : ℕ}
    {B : Set (Euc n)} (hB : IsConvexBody B) (hpoly : IsPolytope B)
    (F : {F : Set (Euc n) // IsExposedFace B F}) :
    (∀ G : {G : Set (Euc n) // IsExposedFace B G}, G ≤ F → G = F) ↔
      ∃ p : vertSet B, F.1 = {p.1} := by
  constructor
  · intro hmin
    have hFne := exposedFace_nonempty_of_compact hB F.2
    have hF_hull := (exposedFace_isPolytope_and_verts hpoly F.2).1
    have hex : (vertSet B ∩ F.1).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, convexHull_empty] at hF_hull
      obtain ⟨x, hx⟩ := hFne
      rw [hF_hull] at hx; exact hx
    obtain ⟨p, hpV, hpF⟩ := hex
    let G : {G : Set (Euc n) // IsExposedFace B G} :=
      ⟨{p}, (exposedFace_singleton_iff_mem_vertSet hB hpoly p).mpr hpV⟩
    have hGF : G ≤ F := Set.singleton_subset_iff.mpr hpF
    have heq := hmin G hGF
    exact ⟨⟨p, hpV⟩, congrArg Subtype.val heq.symm⟩
  · rintro ⟨p, hFp⟩ G hGF
    apply Subtype.ext
    obtain ⟨x, hxG⟩ := exposedFace_nonempty_of_compact hB G.2
    have hxF : x ∈ F.1 := hGF hxG
    rw [hFp, Set.mem_singleton_iff] at hxF
    subst hxF
    exact Set.Subset.antisymm (show G.1 ⊆ F.1 from hGF)
      (by rw [hFp]; exact Set.singleton_subset_iff.mpr hxG)

private lemma adj_iff_exposed_two_atoms {n : ℕ}
    {B : Set (Euc n)} (hB : IsConvexBody B) (hpoly : IsPolytope B)
    (p q : vertSet B) :
    (polytopeGraph B).Adj p q ↔
      p ≠ q ∧ ∃ F : {F : Set (Euc n) // IsExposedFace B F},
        p.1 ∈ F.1 ∧ q.1 ∈ F.1 ∧
        ∀ r : vertSet B, r.1 ∈ F.1 → r = p ∨ r = q := by
  constructor
  · rintro ⟨hpq, f, hf⟩
    have hFexp : IsExposedFace B (segment ℝ p.1 q.1) :=
      ⟨hf ▸ (fun _ hx => hx.1), f, hf.symm⟩
    refine ⟨fun h => hpq (congrArg Subtype.val h), ⟨segment ℝ p.1 q.1, hFexp⟩,
      left_mem_segment ℝ p.1 q.1, right_mem_segment ℝ p.1 q.1, ?_⟩
    intro r hr
    by_contra hnot; push Not at hnot
    have hr_ne_p : r.1 ≠ p.1 := fun h => hnot.1 (Subtype.ext h)
    have hr_ne_q : r.1 ≠ q.1 := fun h => hnot.2 (Subtype.ext h)
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hr
    have ha_pos : 0 < a := lt_of_le_of_ne ha (fun h0 => by
      rw [← h0, zero_add] at hab; rw [← h0, hab, zero_smul, one_smul, zero_add] at hcomb
      exact hr_ne_q hcomb.symm)
    have hb_pos : 0 < b := lt_of_le_of_ne hb (fun h0 => by
      rw [← h0, add_zero] at hab; rw [← h0, hab, zero_smul, one_smul, add_zero] at hcomb
      exact hr_ne_p hcomb.symm)
    have hpeq := r.2.2 p.2.1 q.2.1 ⟨a, b, ha_pos, hb_pos, hab, hcomb⟩
    exact hr_ne_p hpeq.symm
  · rintro ⟨hpq, F, hpF, hqF, hall⟩
    have hne : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
    refine ⟨hne, ?_⟩
    have hverts : vertSet B ∩ F.1 = {p.1, q.1} := by
      ext x; constructor
      · rintro ⟨hxV, hxF⟩
        rcases hall ⟨x, hxV⟩ hxF with h | h
        · left; exact congrArg Subtype.val h
        · right; exact congrArg Subtype.val h
      · rintro (rfl | rfl)
        · exact ⟨p.2, hpF⟩
        · exact ⟨q.2, hqF⟩
    have hF_hull := (exposedFace_isPolytope_and_verts hpoly F.2).1
    rw [hverts, convexHull_pair] at hF_hull
    obtain ⟨_, f, hf⟩ := F.2
    exact ⟨f, hf.symm.trans hF_hull⟩

private lemma unitCube_vertSet_eq (n : ℕ) :
    vertSet (unitCube n) = Set.range (@cubeCorner n) := by
  ext x
  constructor
  · intro hx
    have hbit : ∀ i : Fin n, x i = 0 ∨ x i = 1 := by
      intro i
      by_contra hnot; push Not at hnot
      have hmem := hx.1 i
      have h0 : 0 < x i := lt_of_le_of_ne hmem.1 (Ne.symm hnot.1)
      have h1 : x i < 1 := lt_of_le_of_ne hmem.2 hnot.2
      let ε : ℝ := min (x i) (1 - x i) / 2
      have hε : 0 < ε := half_pos (lt_min h0 (sub_pos.mpr h1))
      let y : Euc n := WithLp.toLp 2 (Function.update x.ofLp i (x i + ε))
      let z : Euc n := WithLp.toLp 2 (Function.update x.ofLp i (x i - ε))
      have hy : y ∈ unitCube n := by
        intro j; dsimp [y]
        by_cases hj : j = i
        · subst hj; simp only [Function.update_self, Set.mem_Icc]
          have : ε ≤ (1 - x j) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
          exact ⟨by linarith, by linarith⟩
        · simp only [Function.update_of_ne hj]; exact hx.1 j
      have hz : z ∈ unitCube n := by
        intro j; dsimp [z]
        by_cases hj : j = i
        · subst hj; simp only [Function.update_self, Set.mem_Icc]
          have : ε ≤ x j / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
          exact ⟨by linarith, by linarith⟩
        · simp only [Function.update_of_ne hj]; exact hx.1 j
      have hmid : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z = x := by
        ext j; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, y, z]
        by_cases hj : j = i
        · subst hj; simp only [Function.update_self]; ring
        · simp only [Function.update_of_ne hj]; ring
      have hyeq := hx.2 hy hz ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hmid⟩
      have hi := congrArg (fun v : Euc n => v i) hyeq
      simp only [y, Function.update_self] at hi
      linarith
    refine ⟨fun i => decide (x i = 1), ?_⟩
    ext i
    dsimp [cubeCorner]
    rcases hbit i with h0 | h1
    · simp [h0]
    · simp [h1]
  · rintro ⟨b, rfl⟩
    refine ⟨cubeCorner_mem_unitCube b, ?_⟩
    intro y hy z hz ⟨a, c, ha, hc, hac, hcomb⟩
    ext i
    have hi := congrArg (fun v : Euc n => v i) hcomb
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi
    have hyi := hy i; have hzi := hz i
    dsimp [cubeCorner] at hi ⊢
    cases hb : b i <;> simp [hb] at hi ⊢ <;>
      nlinarith [hyi.1, hyi.2, hzi.1, hzi.2]

private lemma unitCube_adj_flip_parity {n : ℕ} (b₁ b₂ : Fin n → Bool)
    (hadj : (polytopeGraph (unitCube n)).Adj
      ⟨cubeCorner b₁, (unitCube_vertSet_eq n).symm ▸ Set.mem_range_self b₁⟩
      ⟨cubeCorner b₂, (unitCube_vertSet_eq n).symm ▸ Set.mem_range_self b₂⟩) :
    (Finset.univ.filter fun i => b₁ i ≠ b₂ i).card = 1 := by
  obtain ⟨hne, f, hf⟩ := hadj
  have hne_b : b₁ ≠ b₂ := fun h => hne (congrArg cubeCorner h)
  have hge1 : 1 ≤ (Finset.univ.filter fun i => b₁ i ≠ b₂ i).card := by
    rw [Finset.one_le_card]
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hne_b; ext i
    by_contra hi
    have : i ∈ Finset.univ.filter (fun j => b₁ j ≠ b₂ j) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    rw [hempty] at this; exact Finset.notMem_empty i this
  by_contra hnot1
  have hge2 : 2 ≤ (Finset.univ.filter fun i => b₁ i ≠ b₂ i).card := by omega
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter fun k => b₁ k ≠ b₂ k).card)
  have hi' : b₁ i ≠ b₂ i := (Finset.mem_filter.mp hi).2
  have hj' : b₁ j ≠ b₂ j := (Finset.mem_filter.mp hj).2
  let b₃ : Fin n → Bool := Function.update b₁ i (b₂ i)
  let b₄ : Fin n → Bool := Function.update b₂ i (b₁ i)
  have hsum : cubeCorner b₁ + cubeCorner b₂ = cubeCorner b₃ + cubeCorner b₄ := by
    ext k; simp only [PiLp.add_apply, cubeCorner, b₃, b₄]
    by_cases hk : k = i
    · subst hk; simp only [Function.update_self]; ring
    · simp only [Function.update_of_ne hk]
  have hmax : ∀ y ∈ unitCube n, f y ≤ f (cubeCorner b₁) := fun y hy => by
    have hm : cubeCorner b₁ ∈ {x ∈ unitCube n | ∀ w ∈ unitCube n, f w ≤ f x} := by
      rw [hf]; exact left_mem_segment ℝ _ _
    exact hm.2 y hy
  have hf2 : f (cubeCorner b₂) = f (cubeCorner b₁) := by
    have hm1 : cubeCorner b₂ ∈ {x ∈ unitCube n | ∀ w ∈ unitCube n, f w ≤ f x} := by
      rw [hf]; exact right_mem_segment ℝ _ _
    exact le_antisymm (hmax _ (cubeCorner_mem_unitCube b₂)) (hm1.2 _ (cubeCorner_mem_unitCube b₁))
  have hf3_le := hmax _ (cubeCorner_mem_unitCube b₃)
  have hf4_le := hmax _ (cubeCorner_mem_unitCube b₄)
  have hflin : f (cubeCorner b₁) + f (cubeCorner b₂) = f (cubeCorner b₃) + f (cubeCorner b₄) := by
    rw [← map_add, ← map_add, hsum]
  have hf3_eq : f (cubeCorner b₃) = f (cubeCorner b₁) := by linarith
  have hb3_seg : cubeCorner b₃ ∈ segment ℝ (cubeCorner b₁) (cubeCorner b₂) := by
    rw [← hf]
    exact ⟨cubeCorner_mem_unitCube b₃, fun w hw => by rw [hf3_eq]; exact hmax w hw⟩
  have hb3_ne1 : b₃ ≠ b₁ := fun h => hi' (by have := congrFun h i; simpa [b₃] using this.symm)
  have hb3_ne2 : b₃ ≠ b₂ := fun h => hj' (by have := congrFun h j; simpa [b₃, hij.symm] using this)
  have hb3_ext : cubeCorner b₃ ∈ vertSet (unitCube n) := (unitCube_vertSet_eq n).symm ▸ Set.mem_range_self b₃
  obtain ⟨a, c, ha, hc, hac, hcomb⟩ := hb3_seg
  have ha_pos : 0 < a := lt_of_le_of_ne ha (fun h0 => by
    rw [← h0, zero_add] at hac; rw [← h0, hac, zero_smul, one_smul, zero_add] at hcomb
    exact hb3_ne2 (cubeCorner_injective n hcomb.symm))
  have hc_pos : 0 < c := lt_of_le_of_ne hc (fun h0 => by
    rw [← h0, add_zero] at hac; rw [← h0, hac, zero_smul, one_smul, add_zero] at hcomb
    exact hb3_ne1 (cubeCorner_injective n hcomb.symm))
  have heq1 := hb3_ext.2 (cubeCorner_mem_unitCube b₁) (cubeCorner_mem_unitCube b₂) ⟨a, c, ha_pos, hc_pos, hac, hcomb⟩
  exact hb3_ne1 (cubeCorner_injective n heq1.symm)

lemma cube_graph_data {n : ℕ} (hn : 1 ≤ n) {B : Set (Euc n)}
    (h : IsCombinatorialCube B) :
    (vertSet B).ncard = 2 ^ n ∧
      ∃ color : vertSet B → Bool,
        ∀ p q : vertSet B, (polytopeGraph B).Adj p q → color p ≠ color q := by
  obtain ⟨hB, hpoly, ⟨φ⟩⟩ := h
  have hQ_body : IsConvexBody (unitCube n) := (witness_unitCube_isConvexBody n).1
  have hQ_poly : IsPolytope (unitCube n) := unitCube_isPolytope n
  -- Map each vertex `p : vertSet B` to its unique corner `ψ p : Fin n → Bool` via `φ {p}`!
  have hmap_atom : ∀ p : vertSet B, ∃ b : Fin n → Bool,
      (φ ⟨{p.1}, (exposedFace_singleton_iff_mem_vertSet hB hpoly p.1).mpr p.2⟩).1 = {cubeCorner b} := by
    intro p
    let Fp : {F : Set (Euc n) // IsExposedFace B F} :=
      ⟨{p.1}, (exposedFace_singleton_iff_mem_vertSet hB hpoly p.1).mpr p.2⟩
    have hmin_p : ∀ G, G ≤ Fp → G = Fp :=
      (isMinimal_exposedFace_iff hB hpoly Fp).mpr ⟨p, rfl⟩
    have hmin_q : ∀ G, G ≤ φ Fp → G = φ Fp := by
      intro G hG
      have h1 : φ.symm G ≤ Fp := by
        have := φ.symm.monotone hG; rwa [φ.symm_apply_apply] at this
      have h2 := hmin_p (φ.symm G) h1
      have h3 := congrArg φ h2
      rwa [φ.apply_symm_apply] at h3
    obtain ⟨q, hq⟩ := (isMinimal_exposedFace_iff hQ_body hQ_poly (φ Fp)).mp hmin_q
    have hqm : q.1 ∈ Set.range (@cubeCorner n) := (unitCube_vertSet_eq n) ▸ q.2
    obtain ⟨b, hb⟩ := hqm
    exact ⟨b, hq.trans (congrArg _ hb.symm)⟩
  choose ψ hψ using hmap_atom
  have hψ_bij : Function.Bijective ψ := by
    constructor
    · intro p₁ p₂ heq
      have h1 : (φ ⟨{p₁.1}, (exposedFace_singleton_iff_mem_vertSet hB hpoly p₁.1).mpr p₁.2⟩).1 =
          (φ ⟨{p₂.1}, (exposedFace_singleton_iff_mem_vertSet hB hpoly p₂.1).mpr p₂.2⟩).1 := by
        rw [hψ p₁, hψ p₂, heq]
      have h2 := φ.injective (Subtype.ext h1)
      have h3 : ({p₁.1} : Set (Euc n)) = {p₂.1} := congrArg Subtype.val h2
      exact Subtype.ext (Set.singleton_eq_singleton_iff.mp h3)
    · intro b
      let Fb : {F : Set (Euc n) // IsExposedFace (unitCube n) F} :=
        ⟨{cubeCorner b}, (exposedFace_singleton_iff_mem_vertSet hQ_body hQ_poly (cubeCorner b)).mpr
          ((unitCube_vertSet_eq n).symm ▸ Set.mem_range_self b)⟩
      have hmin_b : ∀ G, G ≤ Fb → G = Fb :=
        (isMinimal_exposedFace_iff hQ_body hQ_poly Fb).mpr
          ⟨⟨cubeCorner b, (unitCube_vertSet_eq n).symm ▸ Set.mem_range_self b⟩, rfl⟩
      have hmin_p : ∀ G, G ≤ φ.symm Fb → G = φ.symm Fb := by
        intro G hG
        have h1 : φ G ≤ Fb := by
          have := φ.monotone hG; rwa [φ.apply_symm_apply] at this
        have h2 := hmin_b (φ G) h1
        have h3 := congrArg φ.symm h2
        rwa [φ.symm_apply_apply] at h3
      obtain ⟨p, hp⟩ := (isMinimal_exposedFace_iff hB hpoly (φ.symm Fb)).mp hmin_p
      refine ⟨p, ?_⟩
      have heq : (φ ⟨{p.1}, (exposedFace_singleton_iff_mem_vertSet hB hpoly p.1).mpr p.2⟩).1 = {cubeCorner b} := by
        have hsub : (⟨{p.1}, (exposedFace_singleton_iff_mem_vertSet hB hpoly p.1).mpr p.2⟩ :
            {F : Set (Euc n) // IsExposedFace B F}) = φ.symm Fb := Subtype.ext hp.symm
        rw [hsub, φ.apply_symm_apply]
      rw [hψ p] at heq
      exact cubeCorner_injective n (Set.singleton_eq_singleton_iff.mp heq)
  letI : Fintype (vertSet B) := hpoly.extremePoints_finite.fintype
  have hcard : (vertSet B).ncard = 2 ^ n := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_of_bijective hψ_bij]
    simp
  refine ⟨hcard, fun p => decide ((Finset.univ.filter fun i => ψ p i = true).card % 2 = 0), ?_⟩
  intro p q hadj
  -- Show `ψ p` and `ψ q` are adjacent in `polytopeGraph (unitCube n)`!
  obtain ⟨hpq, F, hpF, hqF, hall⟩ := (adj_iff_exposed_two_atoms hB hpoly p q).mp hadj
  have hadj_Q : (polytopeGraph (unitCube n)).Adj
      ⟨cubeCorner (ψ p), (unitCube_vertSet_eq n).symm ▸ Set.mem_range_self (ψ p)⟩
      ⟨cubeCorner (ψ q), (unitCube_vertSet_eq n).symm ▸ Set.mem_range_self (ψ q)⟩ := by
    rw [adj_iff_exposed_two_atoms hQ_body hQ_poly]
    refine ⟨fun h => hpq (hψ_bij.1 (cubeCorner_injective n (congrArg Subtype.val h))), φ F, ?_, ?_, ?_⟩
    · have hle : (⟨{p.1}, (exposedFace_singleton_iff_mem_vertSet hB hpoly p.1).mpr p.2⟩ :
          {G : Set (Euc n) // IsExposedFace B G}) ≤ F := Set.singleton_subset_iff.mpr hpF
      have hle' := φ.monotone hle
      exact hle' (by rw [hψ p]; rfl)
    · have hle : (⟨{q.1}, (exposedFace_singleton_iff_mem_vertSet hB hpoly q.1).mpr q.2⟩ :
          {G : Set (Euc n) // IsExposedFace B G}) ≤ F := Set.singleton_subset_iff.mpr hqF
      have hle' := φ.monotone hle
      exact hle' (by rw [hψ q]; rfl)
    · intro r hr
      have hrm : r.1 ∈ Set.range (@cubeCorner n) := (unitCube_vertSet_eq n) ▸ r.2
      obtain ⟨b, hb⟩ := hrm
      obtain ⟨r₀, rfl⟩ := hψ_bij.2 b
      have hle' : φ ⟨{r₀.1}, (exposedFace_singleton_iff_mem_vertSet hB hpoly r₀.1).mpr r₀.2⟩ ≤ φ F := by
        show (φ _).1 ⊆ (φ F).1
        rw [hψ r₀, hb, Set.singleton_subset_iff]; exact hr
      have hle : (⟨{r₀.1}, (exposedFace_singleton_iff_mem_vertSet hB hpoly r₀.1).mpr r₀.2⟩ :
          {G : Set (Euc n) // IsExposedFace B G}) ≤ F := φ.le_iff_le.mp hle'
      rcases hall r₀ (hle rfl) with rfl | rfl
      · left; exact Subtype.ext hb.symm
      · right; exact Subtype.ext hb.symm
  have h1 := unitCube_adj_flip_parity (ψ p) (ψ q) hadj_Q
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
  have hi₀_diff : ψ p i₀ ≠ ψ q i₀ := by
    have : i₀ ∈ Finset.univ.filter (fun i => ψ p i ≠ ψ q i) := by rw [hi₀]; simp
    exact (Finset.mem_filter.mp this).2
  have hother : ∀ i, i ≠ i₀ → ψ p i = ψ q i := by
    intro i hi; by_contra hne
    have : i ∈ Finset.univ.filter (fun j => ψ p j ≠ ψ q j) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    rw [hi₀, Finset.mem_singleton] at this; exact hi this
  let Sp := Finset.univ.filter fun i => ψ p i = true
  let Sq := Finset.univ.filter fun i => ψ q i = true
  have hpar : Sp.card % 2 ≠ Sq.card % 2 := by
    cases hpi : ψ p i₀ <;> cases hqi : ψ q i₀
    · exact absurd (hpi.trans hqi.symm) hi₀_diff
    · have hSq : Sq = insert i₀ Sp := by
        ext i; simp only [Sp, Sq, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi : i = i₀
        · subst hi; simp [hpi, hqi]
        · simp [hi, hother i hi]
      have hnot : i₀ ∉ Sp := by simp [Sp, hpi]
      rw [hSq, Finset.card_insert_of_notMem hnot]; omega
    · have hSp : Sp = insert i₀ Sq := by
        ext i; simp only [Sp, Sq, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi : i = i₀
        · subst hi; simp [hpi, hqi]
        · simp [hi, hother i hi]
      have hnot : i₀ ∉ Sq := by simp [Sq, hqi]
      rw [hSp, Finset.card_insert_of_notMem hnot]; omega
    · exact absurd (hpi.trans hqi.symm) hi₀_diff
  intro heq
  have hiff : (Sp.card % 2 = 0) ↔ (Sq.card % 2 = 0) := by
    have := congrArg (· = true) heq
    simpa [Sp, Sq] using this
  omega

lemma marked_of_combinatorialCube {n : ℕ} (hn : 1 ≤ n) {B : Set (Euc n)}
    (h : IsCombinatorialCube B) :
    (vertSet B).ncard = 2 ^ n ∧ MarkedTwoColorCover B 0 0 := by
  obtain ⟨hc, color, hcolor⟩ := cube_graph_data hn h
  exact ⟨hc, marked_of_bipartite hn h.1 h.2.1 color hcolor⟩

/-! ### Binary polytopes (`IsAffineBinaryPolytope B`) via pure `n = 1 → n + 1` strong midpoint recursion -/

noncomputable def binParity {n : ℕ} (x : Euc n) : Bool :=
  decide ((Finset.univ.filter fun i : Fin n => x i = 1).card % 2 = 0)

def StrongMidpointCover {n : ℕ} (B : Set (Euc n)) (z e : ℕ) : Prop :=
  ∃ (Z : Finset (vertSet B)) (eColor : Fin e → Bool) (eDir : Fin e → Euc n),
    Z.card ≤ z ∧
    ∀ u w : vertSet B, u ≠ w → binParity u.1 = binParity w.1 →
      (∃ r s : vertSet B, binParity r.1 ≠ binParity u.1 ∧
        binParity s.1 ≠ binParity u.1 ∧ r.1 + s.1 = u.1 + w.1) ∨
      u ∈ Z ∨ w ∈ Z ∨
      ∃ j : Fin e, eColor j = !(binParity u.1) ∧
        Illuminates B (eDir j) ((1 / 2 : ℝ) • (u.1 + w.1))

private lemma not_mem_interior_of_outwardNormal {n : ℕ} {B : Set (Euc n)}
    {m : Euc n} {N : Euc n →ₗ[ℝ] ℝ} (hN : IsOutwardNormal B m N) :
    m ∉ interior B := by
  intro hmi
  obtain ⟨v, hv⟩ : ∃ v : Euc n, N v ≠ 0 := by
    by_contra h0; push Not at h0; exact hN.2.1 (LinearMap.ext h0)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior m hmi
  let c : ℝ := r / (2 * (‖v‖ + 1)) * (if 0 < N v then 1 else -1)
  let w : Euc n := m + c • v
  have hw_sub : w - m = c • v := by dsimp [w]; abel
  have hw_mem : w ∈ B := interior_subset (hr_ball (by
    rw [Metric.mem_ball, dist_eq_norm, hw_sub, norm_smul, Real.norm_eq_abs]
    have h1 : |if 0 < N v then (1 : ℝ) else -1| = 1 := by split_ifs <;> simp
    have hc_abs : |c| = r / (2 * (‖v‖ + 1)) := by
      dsimp [c]; rw [abs_mul, h1, mul_one, abs_of_pos (by positivity)]
    rw [hc_abs]
    have hlt : ‖v‖ < ‖v‖ + 1 := lt_add_one _
    calc r / (2 * (‖v‖ + 1)) * ‖v‖ < r / (2 * (‖v‖ + 1)) * (‖v‖ + 1) := by gcongr
      _ = r / 2 := by field_simp [show ‖v‖ + 1 ≠ 0 by positivity]
      _ < r := half_lt_self hr_pos))
  have hle := hN.2.2 w hw_mem
  dsimp only [w] at hle
  rw [map_add, map_smul, smul_eq_mul] at hle
  have hpos_coef : 0 < r / (2 * (‖v‖ + 1)) := by positivity
  have hcNv_pos : 0 < c * N v := by
    dsimp [c]; split_ifs with hpos
    · rw [mul_one]; exact mul_pos hpos_coef hpos
    · have hneg : N v < 0 := lt_of_le_of_ne (not_lt.mp hpos) hv
      nlinarith [mul_neg_of_pos_of_neg hpos_coef hneg]
  linarith

lemma marked_of_strongMidpoint {n z e : ℕ} (hn : 1 ≤ n) {B : Set (Euc n)}
    (hB : IsConvexBody B) (hpoly : IsPolytope B)
    (h : StrongMidpointCover B z e) :
    MarkedTwoColorCover B z e := by
  have : Nontrivial (Euc n) := by
    refine ⟨⟨0, WithLp.toLp 2 (Pi.single ⟨0, hn⟩ (1 : ℝ)), fun h => ?_⟩⟩
    have := congrArg (fun v : Euc n => v ⟨0, hn⟩) h; simp at this
  obtain ⟨Z, eColor, eDir, hZcard, hcov⟩ := h
  obtain ⟨y, hy⟩ := hB.interior_nonempty
  let vDir : vertSet B → Euc n := fun p => y - p.1
  have hfr (p : vertSet B) : p.1 ∈ frontier B := hB.extremePoints_subset_frontier p.2
  have hv (p : vertSet B) : Illuminates B (vDir p) p.1 := by
    have hne : y ≠ p.1 := by
      intro he; have hp := hfr p; rw [hB.frontier_eq_sdiff] at hp; exact hp.2 (he ▸ hy)
    refine ⟨sub_ne_zero.mpr hne, 1, by norm_num, ?_⟩
    simpa [vDir] using hy
  refine ⟨fun p => binParity p.1, vDir, Z, eColor, eDir, hZcard, hv, ?_⟩
  intro x hx
  obtain ⟨p, q, hpq, hp_face, hq_face⟩ := exists_edge_in_minExposedFace hB hpoly hx.1 hx.2
  by_cases hpar : binParity p.1 = binParity q.1
  · have hne : p ≠ q := fun h => hpq.1 (congrArg Subtype.val h)
    rcases hcov p q hne hpar with ⟨r, s, hr_par, _, hrs_eq⟩ | hpZ | hqZ | ⟨j, hjc, hj_ill⟩
    · -- Impossible! `[p, q]` is an exposed face, so `r + s = p + q` forces `r ∈ {p, q}`!
      exfalso
      obtain ⟨_, f, hf⟩ := hpq
      have hmax : ∀ v ∈ B, f v ≤ f p.1 := fun v hv => by
        have hm : p.1 ∈ {w ∈ B | ∀ u ∈ B, f u ≤ f w} := by rw [hf]; exact left_mem_segment ℝ _ _
        exact hm.2 v hv
      have hfq : f q.1 = f p.1 := by
        have hm : q.1 ∈ {w ∈ B | ∀ u ∈ B, f u ≤ f w} := by rw [hf]; exact right_mem_segment ℝ _ _
        exact le_antisymm (hmax q.1 q.2.1) (hm.2 p.1 p.2.1)
      have hfr_le := hmax r.1 r.2.1
      have hfs_le := hmax s.1 s.2.1
      have hlin : f r.1 + f s.1 = f p.1 + f q.1 := by rw [← map_add, ← map_add, hrs_eq]
      have hfr_eq : f r.1 = f p.1 := by linarith
      have hr_seg : r.1 ∈ segment ℝ p.1 q.1 := by
        rw [← hf]; exact ⟨r.2.1, fun u hu => by rw [hfr_eq]; exact hmax u hu⟩
      have hr_ne_p : r.1 ≠ p.1 := fun h => hr_par (by rw [h])
      have hr_ne_q : r.1 ≠ q.1 := fun h => hr_par (by rw [h, hpar])
      obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hr_seg
      have ha_pos : 0 < a := lt_of_le_of_ne ha (fun h0 => by
        rw [← h0, zero_add] at hab; rw [← h0, hab, zero_smul, one_smul, zero_add] at hcomb
        exact hr_ne_q hcomb.symm)
      have hb_pos : 0 < b := lt_of_le_of_ne hb (fun h0 => by
        rw [← h0, add_zero] at hab; rw [← h0, hab, zero_smul, one_smul, add_zero] at hcomb
        exact hr_ne_p hcomb.symm)
      exact hr_ne_p (r.2.2 p.2.1 q.2.1 ⟨a, b, ha_pos, hb_pos, hab, hcomb⟩).symm
    · exact Or.inl ⟨p, hpZ, direction_serves_face' hB (hfr p) hx.1 hp_face (hv p)⟩
    · exact Or.inl ⟨q, hqZ, direction_serves_face' hB (hfr q) hx.1 hq_face (hv q)⟩
    · right; intro c
      by_cases hpc : binParity p.1 = c
      · exact Or.inl ⟨p, hpc, direction_serves_face' hB (hfr p) hx.1 hp_face (hv p)⟩
      · right
        have hjc' : eColor j = c := by rw [hjc]; cases hc : binParity p.1 <;> cases c <;> simp_all
        refine ⟨j, hjc', ?_⟩
        -- Show `eDir j` illuminates `x` because `p, q ∈ minExposedFace B x` implies midpoint `m ∈ minExposedFace B x`!
        let m : Euc n := (1 / 2 : ℝ) • (p.1 + q.1)
        have hmB : m ∈ B := by
          have : m = (1 / 2 : ℝ) • p.1 + (1 / 2 : ℝ) • q.1 := by dsimp [m]; rw [smul_add]
          rw [this]; exact hB.convex p.2.1 q.2.1 (by norm_num) (by norm_num) (by norm_num)
        by_cases hxi : x ∈ interior B
        · exact illuminates_of_mem_interior hj_ill.1 hxi
        have hxfr : x ∈ frontier B := by rw [hB.frontier_eq_sdiff]; exact ⟨hx.1, hxi⟩
        apply (illuminates_iff_forall_outwardNormal_neg hB hxfr hj_ill.1).mpr
        intro N hN
        let F := {w ∈ B | ∀ u ∈ B, N u ≤ N w}
        have hF : IsExposedFace B F := ⟨fun _ hw => hw.1, N, rfl⟩
        have hxF : x ∈ F := ⟨hx.1, hN.2.2⟩
        have hpF : p.1 ∈ F := Set.mem_sInter.mp hp_face F ⟨hF, hxF⟩
        have hqF : q.1 ∈ F := Set.mem_sInter.mp hq_face F ⟨hF, hxF⟩
        have hmN : ∀ w ∈ B, N w ≤ N m := by
          intro w hw
          have hNp : N w ≤ N p.1 := hpF.2 w hw
          have hNq : N w ≤ N q.1 := hqF.2 w hw
          have hNm : N m = (1 / 2 : ℝ) * N p.1 + (1 / 2 : ℝ) * N q.1 := by
            dsimp [m]; rw [map_smul, map_add, smul_eq_mul]; ring
          linarith
        by_cases hmi : m ∈ interior B
        · exact absurd hmi (not_mem_interior_of_outwardNormal ⟨hmB, hN.2.1, hmN⟩)
        have hmfr : m ∈ frontier B := by rw [hB.frontier_eq_sdiff]; exact ⟨hmB, hmi⟩
        exact (illuminates_iff_forall_outwardNormal_neg hB hmfr hj_ill.1).mp hj_ill N ⟨hmB, hN.2.1, hmN⟩
  · right; intro c
    by_cases hpc : binParity p.1 = c
    · exact Or.inl ⟨p, hpc, direction_serves_face' hB (hfr p) hx.1 hp_face (hv p)⟩
    · have hqc : binParity q.1 = c := by
        revert hpc hpar; cases binParity p.1 <;> cases binParity q.1 <;> cases c <;> decide
      exact Or.inl ⟨q, hqc, direction_serves_face' hB (hfr q) hx.1 hq_face (hv q)⟩

/-- Helper for binary lifting: if `B ⊆ ℝ^{n+1}` is a convex body projecting onto `B' ⊆ ℝ^n`
via dropping the last coordinate, `m ∈ B`, `m + s • e_last ∈ B` (`s ≠ 0`), and `h` illuminates
`π m` in `B'`, then for all sufficiently small `δ > 0`, `(δ • h, s)` illuminates `m` in `B`. -/
lemma binary_lift_illuminates {n : ℕ}
    (π : Euc (n + 1) →ₗ[ℝ] Euc n) (lift : Euc n →ₗ[ℝ] Euc (n + 1)) (eLast : Euc (n + 1))
    (heLast_ne : eLast ≠ 0)
    (hπ_lift : ∀ v, π (lift v) = v) (hπ_eLast : π eLast = 0)
    (hdecomp : ∀ w : Euc (n + 1), w = lift (π w) + w (Fin.last n) • eLast)
    {B : Set (Euc (n + 1))} (hB : IsConvexBody B) (hB' : IsConvexBody (π '' B))
    {m : Euc (n + 1)} (hm : m ∈ B) {s : ℝ} (hs : s ≠ 0) (hm_shift : m + s • eLast ∈ B)
    {h : Euc n} (hh : Illuminates (π '' B) h (π m)) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      Illuminates B (δ • lift h + s • eLast) m := by
  have hdir_ne : ∀ δ : ℝ, 0 < δ → δ • lift h + s • eLast ≠ 0 := by
    intro δ hδ h0
    have hπ0 : π (δ • lift h + s • eLast) = 0 := by rw [h0, map_zero]
    rw [map_add, map_smul, map_smul, hπ_lift, hπ_eLast, smul_zero, add_zero] at hπ0
    rcases smul_eq_zero.mp hπ0 with hδ0 | hh0
    · linarith
    · exact hh.1 hh0
  by_cases hmi : m ∈ interior B
  · exact ⟨1, zero_lt_one, fun δ hδ _ => illuminates_of_mem_interior (hdir_ne δ hδ) hmi⟩
  have hmfr : m ∈ frontier B := by rw [hB.frontier_eq_sdiff]; exact ⟨hm, hmi⟩
  -- Proof by contradiction along a sequence `δ_k → 0⁺` with normalized outward normals `v_k ∈ S^n`!
  by_contra hno
  push Not at hno
  have hchoose : ∀ k : ℕ, ∃ (δ : ℝ) (v : Euc (n + 1)),
      0 < δ ∧ δ < 1 / ((k : ℝ) + 1) ∧ ‖v‖ = 1 ∧
      (∀ w ∈ B, inner ℝ v w ≤ inner ℝ v m) ∧
      0 ≤ inner ℝ v (δ • lift h + s • eLast) := by
    intro k
    obtain ⟨δ, hδ_pos, hδ_lt, hnot_ill⟩ := hno (1 / ((k : ℝ) + 1)) (by positivity)
    rw [illuminates_iff_forall_outwardNormal_neg hB hmfr (hdir_ne δ hδ_pos)] at hnot_ill
    push Not at hnot_ill
    obtain ⟨N, hN, hNge⟩ := hnot_ill
    let u0 : Euc (n + 1) := (InnerProductSpace.toDual ℝ (Euc (n + 1))).symm N.toContinuousLinearMap
    have hu0_eq : ∀ w : Euc (n + 1), inner ℝ u0 w = N w := fun w => by
      have := (InnerProductSpace.toDual ℝ (Euc (n + 1))).apply_symm_apply N.toContinuousLinearMap
      exact congrArg (fun f => f w) this
    have hu0_ne : u0 ≠ 0 := by
      intro h0; apply hN.2.1; ext w; rw [← hu0_eq, h0, inner_zero_left]; rfl
    have hu0_pos : 0 < ‖u0‖ := norm_pos_iff.mpr hu0_ne
    let v : Euc (n + 1) := (‖u0‖)⁻¹ • u0
    refine ⟨δ, v, hδ_pos, hδ_lt, ?_, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu0_pos), inv_mul_cancel₀ hu0_pos.ne']
    · intro w hw
      dsimp [v]; rw [real_inner_smul_left, real_inner_smul_left, hu0_eq, hu0_eq]
      exact mul_le_mul_of_nonneg_left (hN.2.2 w hw) (inv_nonneg.mpr hu0_pos.le)
    · dsimp [v]; rw [real_inner_smul_left, hu0_eq]
      exact mul_nonneg (inv_nonneg.mpr hu0_pos.le) hNge
  choose δ v hδ_pos hδ_lt hv_norm hv_sup hv_ge using hchoose
  have hδ_tend : Tendsto δ atTop (𝓝 0) :=
    squeeze_zero (fun k => (hδ_pos k).le) (fun k => (hδ_lt k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hcomp : IsCompact (Metric.sphere (0 : Euc (n + 1)) 1) := isCompact_sphere _ _
  obtain ⟨v_lim, hv_lim_sph, φ, hφ_mono, hv_tend⟩ :=
    hcomp.tendsto_subseq (fun k => by simpa [Metric.mem_sphere] using hv_norm k)
  have hv_lim_norm : ‖v_lim‖ = 1 := by simpa [Metric.mem_sphere] using hv_lim_sph
  have hv_s_le : ∀ k, inner ℝ (v k) (s • eLast) ≤ 0 := by
    intro k
    have h1 := hv_sup k (m + s • eLast) hm_shift
    rw [inner_add_right] at h1; linarith
  have hv_h_ge : ∀ k, 0 ≤ inner ℝ (v k) (lift h) := by
    intro k
    have h1 := hv_ge k
    rw [inner_add_right, real_inner_smul_right] at h1
    have h2 := hv_s_le k
    have h3 : 0 ≤ δ k * inner ℝ (v k) (lift h) := by linarith
    exact nonneg_of_mul_nonneg_right h3 (hδ_pos k)
  have hv_lim_sup : ∀ w ∈ B, inner ℝ v_lim w ≤ inner ℝ v_lim m := fun w hw =>
    le_of_tendsto_of_tendsto (hv_tend.inner tendsto_const_nhds) (hv_tend.inner tendsto_const_nhds)
      (Eventually.of_forall fun k => hv_sup (φ k) w hw)
  have hv_lim_s_ge : 0 ≤ inner ℝ v_lim (s • eLast) := by
    have hcomb : Tendsto (fun k => inner ℝ (v (φ k)) (δ (φ k) • lift h + s • eLast))
        atTop (𝓝 (inner ℝ v_lim ((0 : ℝ) • lift h + s • eLast))) :=
      hv_tend.inner (((hδ_tend.comp hφ_mono.tendsto_atTop).smul tendsto_const_nhds).add tendsto_const_nhds)
    rw [zero_smul, zero_add] at hcomb
    exact ge_of_tendsto hcomb (Eventually.of_forall fun k => hv_ge (φ k))
  have hv_lim_s_le : inner ℝ v_lim (s • eLast) ≤ 0 :=
    le_of_tendsto (hv_tend.inner tendsto_const_nhds) (Eventually.of_forall fun k => hv_s_le (φ k))
  have hv_lim_eLast : inner ℝ v_lim eLast = 0 := by
    have h0 : s * inner ℝ v_lim eLast = 0 := by
      rw [← real_inner_smul_right]; linarith
    exact (mul_eq_zero.mp h0).resolve_left hs
  have hv_lim_h_ge : 0 ≤ inner ℝ v_lim (lift h) :=
    ge_of_tendsto (hv_tend.inner tendsto_const_nhds) (Eventually.of_forall fun k => hv_h_ge (φ k))
  let N' : Euc n →ₗ[ℝ] ℝ := (innerSL ℝ v_lim).toLinearMap.comp lift
  have hN'_eq : ∀ w : Euc (n + 1), N' (π w) = inner ℝ v_lim w := fun w => by
    change inner ℝ v_lim (lift (π w)) = inner ℝ v_lim w
    conv_rhs => rw [hdecomp w]
    rw [inner_add_right, real_inner_smul_right, hv_lim_eLast, mul_zero, add_zero]
  have hN'_ne : N' ≠ 0 := by
    intro h0
    have hv0 : inner ℝ v_lim v_lim = 0 := by
      rw [← hN'_eq v_lim, h0, LinearMap.zero_apply]
    rw [real_inner_self_eq_norm_sq, hv_lim_norm, one_pow] at hv0
    norm_num at hv0
  have hN'_out : IsOutwardNormal (π '' B) (π m) N' := by
    refine ⟨Set.mem_image_of_mem π hm, hN'_ne, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    rw [hN'_eq w, hN'_eq m]
    exact hv_lim_sup w hw
  have hπm_not_int : π m ∉ interior (π '' B) := not_mem_interior_of_outwardNormal hN'_out
  have hπm_fr : π m ∈ frontier (π '' B) := by
    rw [hB'.frontier_eq_sdiff]; exact ⟨Set.mem_image_of_mem π hm, hπm_not_int⟩
  have hlt := (illuminates_iff_forall_outwardNormal_neg hB' hπm_fr hh.1).mp hh N' hN'_out
  have hN'_h : N' h = inner ℝ v_lim (lift h) := rfl
  linarith

lemma binary_vert_eq_of_mem {n : ℕ} {B : Set (Euc n)}
    (hsub : B ⊆ unitCube n) {x : Euc n} (hxB : x ∈ B) (hxbin : ∀ i : Fin n, x i = 0 ∨ x i = 1) :
    x ∈ vertSet B := by
  refine ⟨hxB, fun y hy z hz hseg => ?_⟩
  have hx_cube : x ∈ vertSet (unitCube n) := by
    rw [unitCube_vertSet_eq n]
    refine ⟨fun i => decide (x i = 1), ?_⟩
    ext i; dsimp [cubeCorner]
    rcases hxbin i with h | h <;> simp [h]
  exact hx_cube.2 (hsub hy) (hsub hz) hseg
/-- Delete the last coordinate of a binary realization. -/
def deleteLast (d : ℕ) : Euc (d + 1) →ₗ[ℝ] Euc d :=
  { toFun := fun x => WithLp.toLp 2 (fun i : Fin d => x i.castSucc)
    map_add' := fun x y => by ext i; rfl
    map_smul' := fun c x => by ext i; rfl }

/- Each coordinate lift doubles the saving in the two-list budget. -/
set_option maxHeartbeats 1000000 in
lemma strong_lift {m : ℕ} (B : Set (Euc (m+1+1)))
    (hB : IsConvexBody B) (hpoly : IsPolytope B)
    (hbin : ∀ x ∈ vertSet B, ∀ i : Fin (m+1+1), x i = 0 ∨ x i = 1)
    (hB_sub : B ⊆ unitCube (m+1+1)) (gain : ℕ)
    (ih : ∀ C : Set (Euc (m+1)), C = deleteLast (m+1) '' B →
      IsConvexBody C → IsPolytope C →
      (∀ x ∈ vertSet C, ∀ i : Fin (m+1), x i = 0 ∨ x i = 1) →
      ∃ z e : ℕ, StrongMidpointCover C z e ∧
        z + e + 2 * (vertSet C).ncard + gain ≤ 2 * 2 ^ (m+1)) :
    ∃ z e : ℕ, StrongMidpointCover B z e ∧
      z + e + 2 * (vertSet B).ncard + 2 * gain ≤ 2 * 2 ^ (m+1+1) := by
  let d : ℕ := m + 1
  have hd_ge : 1 ≤ d := Nat.succ_le_succ (Nat.zero_le m)
  let π : Euc (d + 1) →ₗ[ℝ] Euc d :=
    { toFun := fun x => WithLp.toLp 2 (fun i : Fin d => x i.castSucc)
      map_add' := fun x y => by ext i; rfl
      map_smul' := fun c x => by ext i; rfl }
  let lift : Euc d →ₗ[ℝ] Euc (d + 1) :=
    { toFun := fun x => WithLp.toLp 2 (Fin.snoc x.ofLp (0 : ℝ))
      map_add' := fun x y => by
        ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      map_smul' := fun c x => by
        ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp }
  let eLast : Euc (d + 1) := WithLp.toLp 2 (Pi.single (Fin.last d) (1 : ℝ))
  have heLast_ne : eLast ≠ 0 := fun h => by
    have := congrArg (fun x : Euc (d + 1) => x (Fin.last d)) h; simp [eLast] at this
  have hπ_lift : ∀ v : Euc d, π (lift v) = v := fun v => by
    ext i; simp [π, lift]
  have hπ_eLast : π eLast = 0 := by
    ext i; simp [π, eLast, Pi.single_apply, Fin.castSucc_ne_last]
  have hπ_surj : Function.Surjective π := fun v => ⟨lift v, hπ_lift v⟩
  have hdecomp : ∀ w : Euc (d + 1), w = lift (π w) + w (Fin.last d) • eLast := fun w => by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [π, lift, eLast]
    · simp [π, lift, eLast, Pi.single_apply, Fin.castSucc_ne_last]
  let B' : Set (Euc d) := π '' B
  have hB'_body : IsConvexBody B' :=
    ⟨hB.convex.linear_image π, hB.isCompact.image π.continuous_of_finiteDimensional,
      let ⟨y, hy⟩ := hB.interior_nonempty; ⟨π y, interior_image_of_surjective_linear' π hπ_surj hy⟩⟩
  have hB'_poly : IsPolytope B' := by
    obtain ⟨S, hShull⟩ := hpoly
    refine ⟨S.image π, ?_⟩
    rw [Finset.coe_image, ← LinearMap.image_convexHull, ← hShull]
  have hB'_sub : B' ⊆ unitCube d := by
    rintro _ ⟨w, hw, rfl⟩ i; exact hB_sub hw i.castSucc
  have hB'_bin : ∀ x ∈ vertSet B', ∀ i : Fin d, x i = 0 ∨ x i = 1 := by
    intro x hx i
    have hV_image : B' = convexHull ℝ (π '' vertSet B) := by
      simpa [B', vertSet, hpoly.convexHull_extremePoints] using
        LinearMap.image_convexHull π (B.extremePoints ℝ)
    have hVsub : vertSet B' ⊆ π '' vertSet B := by
      intro y hy; rw [hV_image] at hy; exact extremePoints_convexHull_subset hy
    obtain ⟨w, hwV, rfl⟩ := hVsub hx
    exact hbin w hwV i.castSucc
  obtain ⟨z', e', ⟨Z', eColor', eDir', hZ'card, hcov'⟩, hbud'⟩ := ih B' rfl hB'_body hB'_poly hB'_bin
  let extVec : Euc d → Bool → Euc (d + 1) := fun x σ =>
    lift x + (if σ then (1 : ℝ) else 0) • eLast
  have hext_π : ∀ x σ, π (extVec x σ) = x := fun x σ => by
    dsimp [extVec]; rw [map_add, hπ_lift, map_smul, hπ_eLast, smul_zero, add_zero]
  have hext_last : ∀ x σ, extVec x σ (Fin.last d) = if σ then 1 else 0 := fun x σ => by
    dsimp [extVec, lift, eLast]; simp [Fin.snoc_last, Pi.single_eq_same]
  have hext_cast : ∀ x σ (i : Fin d), extVec x σ i.castSucc = x i := fun x σ i => by
    dsimp [extVec, lift, eLast]; simp [Fin.snoc_castSucc, Pi.single_apply, Fin.castSucc_ne_last]
  have hext_par : ∀ x σ, binParity (extVec x σ) = Bool.xor (binParity x) σ := by
    intro x σ
    unfold binParity
    let Sx : Finset (Fin d) := Finset.univ.filter fun i => x i = 1
    let Sbig : Finset (Fin (d + 1)) := Finset.univ.filter fun i => extVec x σ i = 1
    have hcard_eq : Sbig.card = Sx.card + if σ then 1 else 0 := by
      have hdisj : Sbig = Sx.map ⟨Fin.castSucc, Fin.castSucc_injective d⟩ ∪
          (if σ then {Fin.last d} else ∅) := by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Sbig, Finset.mem_filter, Finset.mem_univ, true_and, hext_last,
            Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
          cases σ <;> simp [Fin.castSucc_ne_last]
        · simp only [Sbig, Sx, Finset.mem_filter, Finset.mem_univ, true_and, hext_cast,
            Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
          cases σ <;> simp [Fin.castSucc_ne_last]
      rw [hdisj, Finset.card_union_of_disjoint]
      · rw [Finset.card_map]; cases σ <;> simp
      · rw [Finset.disjoint_left]; intro i hi1 hi2
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi1
        cases σ <;> simp [Fin.castSucc_ne_last] at hi2
    change decide (Sbig.card % 2 = 0) = Bool.xor (decide (Sx.card % 2 = 0)) σ
    rw [hcard_eq]
    cases σ
    · simp
    · simp only [↓reduceIte, Bool.xor_true]
      by_cases h : Sx.card % 2 = 0
      · have h1 : (Sx.card + 1) % 2 ≠ 0 := by omega
        simp [h, h1]
      · have h1 : (Sx.card + 1) % 2 = 0 := by omega
        simp [h, h1]
  have hvert_proj : ∀ u : vertSet B, π u.1 ∈ vertSet B' := fun u =>
    binary_vert_eq_of_mem hB'_sub (Set.mem_image_of_mem π u.2.1) (fun i => hbin u.1 u.2 i.castSucc)
  have hvert_eq_ext : ∀ u : vertSet B, u.1 = extVec (π u.1) (decide (u.1 (Fin.last d) = 1)) := by
    intro u
    conv_lhs => rw [hdecomp u.1]
    dsimp [extVec]
    rcases hbin u.1 u.2 (Fin.last d) with h | h <;> simp [h]
  letI : Fintype (vertSet B) := hpoly.extremePoints_finite.fintype
  letI : Fintype (vertSet B') := hB'_poly.extremePoints_finite.fintype
  have hpre_ne : ∀ x : vertSet B', extVec x.1 false ∈ vertSet B ∨ extVec x.1 true ∈ vertSet B := by
    intro x
    have hV_image : B' = convexHull ℝ (π '' vertSet B) := by
      simpa [B', vertSet, hpoly.convexHull_extremePoints] using
        LinearMap.image_convexHull π (B.extremePoints ℝ)
    have hxm : x.1 ∈ π '' vertSet B := by
      have hx2 : x.1 ∈ (convexHull ℝ (π '' vertSet B)).extremePoints ℝ := by
        rw [← hV_image]; exact x.2
      exact extremePoints_convexHull_subset hx2
    obtain ⟨u, huV, huπ⟩ := hxm
    have hueq := hvert_eq_ext ⟨u, huV⟩
    rw [huπ] at hueq
    cases hb : decide (u (Fin.last d) = 1)
    · left; rw [hb] at hueq; exact hueq ▸ huV
    · right; rw [hb] at hueq; exact hueq ▸ huV
  let isDouble : vertSet B' → Prop := fun x =>
    extVec x.1 false ∈ vertSet B ∧ extVec x.1 true ∈ vertSet B
  let Singles : Finset (vertSet B') := Finset.univ.filter (fun x => ¬ isDouble x)
  have hv_count : 2 * Fintype.card (vertSet B') = Fintype.card (vertSet B) + Singles.card := by
    have hfib : ∀ x : vertSet B',
        (Finset.univ.filter (fun u : vertSet B => π u.1 = x.1)).card =
          if isDouble x then 2 else 1 := by
      intro x
      by_cases hd : isDouble x
      · rw [if_pos hd]
        let u0 : vertSet B := ⟨extVec x.1 false, hd.1⟩
        let u1 : vertSet B := ⟨extVec x.1 true, hd.2⟩
        have hne : u0 ≠ u1 := by
          intro h; have := congrArg (fun v : vertSet B => v.1 (Fin.last d)) h
          simp [u0, u1, hext_last] at this
        have hset : Finset.univ.filter (fun u : vertSet B => π u.1 = x.1) = {u0, u1} := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · intro hπu
            have heq := hvert_eq_ext u; rw [hπu] at heq
            cases hb : decide (u.1 (Fin.last d) = 1)
            · left; exact Subtype.ext (by rw [hb] at heq; exact heq)
            · right; exact Subtype.ext (by rw [hb] at heq; exact heq)
          · rintro (rfl | rfl) <;> simp [u0, u1, hext_π]
        rw [hset, Finset.card_pair hne]
      · rw [if_neg hd]
        rcases hpre_ne x with h0 | h1
        · have hnot1 : extVec x.1 true ∉ vertSet B := fun h1 => hd ⟨h0, h1⟩
          let u0 : vertSet B := ⟨extVec x.1 false, h0⟩
          have hset : Finset.univ.filter (fun u : vertSet B => π u.1 = x.1) = {u0} := by
            ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · intro hπu
              have heq := hvert_eq_ext u; rw [hπu] at heq
              cases hb : decide (u.1 (Fin.last d) = 1)
              · exact Subtype.ext (by rw [hb] at heq; exact heq)
              · rw [hb] at heq; exact absurd (heq ▸ u.2) hnot1
            · rintro rfl; exact hext_π x.1 false
          rw [hset, Finset.card_singleton]
        · have hnot0 : extVec x.1 false ∉ vertSet B := fun h0 => hd ⟨h0, h1⟩
          let u1 : vertSet B := ⟨extVec x.1 true, h1⟩
          have hset : Finset.univ.filter (fun u : vertSet B => π u.1 = x.1) = {u1} := by
            ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · intro hπu
              have heq := hvert_eq_ext u; rw [hπu] at heq
              cases hb : decide (u.1 (Fin.last d) = 1)
              · rw [hb] at heq; exact absurd (heq ▸ u.2) hnot0
              · exact Subtype.ext (by rw [hb] at heq; exact heq)
            · rintro rfl; exact hext_π x.1 true
          rw [hset, Finset.card_singleton]
    have hsum_v : Fintype.card (vertSet B) =
        ∑ x : vertSet B', (Finset.univ.filter (fun u : vertSet B => π u.1 = x.1)).card := by
      rw [← Finset.card_univ, ← Finset.card_biUnion]
      · congr 1; ext u; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and]
        exact ⟨fun _ => ⟨⟨π u.1, hvert_proj u⟩, rfl⟩, fun _ => trivial⟩
      · intro x _ y _ hxy
        rw [Function.onFun, Finset.disjoint_left]; intro u hu1 hu2
        exact hxy (Subtype.ext ((Finset.mem_filter.mp hu1).2.symm.trans (Finset.mem_filter.mp hu2).2))
    rw [hsum_v]
    have hsum_2 : ∑ x : vertSet B', (if isDouble x then 2 else 1) + Singles.card =
        ∑ _x : vertSet B', (2 : ℕ) := by
      have hS : Singles.card = ∑ x : vertSet B', (if isDouble x then 0 else 1) := by
        simp [Singles, Finset.card_filter]
      rw [hS, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> omega
    simp only [hfib]
    have h2 := hsum_2
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at h2
    omega
  let Z : Finset (vertSet B) := Finset.univ.filter (fun u : vertSet B =>
    ⟨π u.1, hvert_proj u⟩ ∈ Z' ∨ ⟨π u.1, hvert_proj u⟩ ∈ Singles)
  have hZ_card : Z.card ≤ 2 * z' + Singles.card := by
    let Z1 := Finset.univ.filter (fun u : vertSet B => ⟨π u.1, hvert_proj u⟩ ∈ Z')
    let Z2 := Finset.univ.filter (fun u : vertSet B => ⟨π u.1, hvert_proj u⟩ ∈ Singles)
    have hZsub : Z ⊆ Z1 ∪ Z2 := by
      intro u hu; rw [Finset.mem_union]
      rcases (Finset.mem_filter.mp hu).2 with h | h
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hZ1_le : Z1.card ≤ 2 * Z'.card := by
      have hpart : Z1.card = ∑ x ∈ Z', (Finset.univ.filter (fun u : vertSet B => π u.1 = x.1)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext u; simp only [Z1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
          constructor
          · intro h; exact ⟨⟨π u.1, hvert_proj u⟩, h, rfl⟩
          · rintro ⟨x, hx, hπu⟩; convert hx using 1; exact Subtype.ext hπu
        · intro x _ y _ hxy; rw [Function.onFun, Finset.disjoint_left]; intro u h1 h2
          exact hxy (Subtype.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
      rw [hpart]
      calc ∑ x ∈ Z', (Finset.univ.filter (fun u : vertSet B => π u.1 = x.1)).card
          ≤ ∑ _x ∈ Z', (2 : ℕ) := by
            apply Finset.sum_le_sum; intro x _
            calc (Finset.univ.filter (fun u : vertSet B => π u.1 = x.1)).card
                ≤ (Finset.univ : Finset Bool).card := by
                  apply Finset.card_le_card_of_injOn (fun u => decide (u.1 (Fin.last d) = 1))
                    (fun _ _ => Finset.mem_univ _)
                  intro u hu v hv heq
                  have huπ := (Finset.mem_filter.mp hu).2
                  have hvπ := (Finset.mem_filter.mp hv).2
                  have hu1 := hvert_eq_ext u; rw [huπ] at hu1
                  have hv1 := hvert_eq_ext v; rw [hvπ] at hv1
                  have heq' : decide (u.1 (Fin.last d) = 1) = decide (v.1 (Fin.last d) = 1) := heq
                  exact Subtype.ext (by rw [hu1, hv1, heq'])
              _ = 2 := by decide
        _ = 2 * Z'.card := by simp [mul_comm]
    have hZ2_le : Z2.card ≤ Singles.card := by
      have hinj : ∀ u ∈ Z2, ∀ v ∈ Z2, (⟨π u.1, hvert_proj u⟩ : vertSet B') = ⟨π v.1, hvert_proj v⟩ → u = v := by
        intro u hu v hv heq
        have hxS : ⟨π u.1, hvert_proj u⟩ ∈ Singles := (Finset.mem_filter.mp hu).2
        have hnd : ¬ isDouble ⟨π u.1, hvert_proj u⟩ := (Finset.mem_filter.mp hxS).2
        have hπeq : π u.1 = π v.1 := congrArg Subtype.val heq
        have hueq := hvert_eq_ext u
        have hveq := hvert_eq_ext v; rw [← hπeq] at hveq
        cases hbu : decide (u.1 (Fin.last d) = 1) <;> cases hbv : decide (v.1 (Fin.last d) = 1)
        · exact Subtype.ext (by rw [hbu] at hueq; rw [hbv] at hveq; exact hueq.trans hveq.symm)
        · rw [hbu] at hueq; rw [hbv] at hveq; exact absurd ⟨hueq ▸ u.2, hveq ▸ v.2⟩ hnd
        · rw [hbu] at hueq; rw [hbv] at hveq; exact absurd ⟨hveq ▸ v.2, hueq ▸ u.2⟩ hnd
        · exact Subtype.ext (by rw [hbu] at hueq; rw [hbv] at hveq; exact hueq.trans hveq.symm)
      calc Z2.card = (Z2.image (fun u : vertSet B => (⟨π u.1, hvert_proj u⟩ : vertSet B'))).card :=
            (Finset.card_image_of_injOn fun u hu v hv h => hinj u hu v hv h).symm
        _ ≤ Singles.card := Finset.card_le_card (by
            intro x hx; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
            exact (Finset.mem_filter.mp hu).2)
    calc Z.card ≤ (Z1 ∪ Z2).card := Finset.card_le_card hZsub
      _ ≤ Z1.card + Z2.card := Finset.card_union_le _ _
      _ ≤ 2 * z' + Singles.card := by omega
  obtain ⟨y', hy'⟩ := hB'_body.interior_nonempty
  let h_single : vertSet B' → Euc d := fun x => y' - x.1
  have hh_single : ∀ x : vertSet B', Illuminates B' (h_single x) x.1 := by
    intro x
    have hfr : x.1 ∈ frontier B' := hB'_body.extremePoints_subset_frontier x.2
    have hne : y' ≠ x.1 := fun h => by rw [hB'_body.frontier_eq_sdiff] at hfr; exact hfr.2 (h ▸ hy')
    refine ⟨sub_ne_zero.mpr hne, 1, by norm_num, ?_⟩
    simpa [h_single] using hy'
  let missingBit : vertSet B' → Bool := fun x => decide (extVec x.1 false ∈ vertSet B)
  have hmissing_spec : ∀ x ∈ Singles,
      extVec x.1 (missingBit x) ∉ vertSet B ∧ extVec x.1 (!(missingBit x)) ∈ vertSet B := by
    intro x hx
    have hnd : ¬ isDouble x := (Finset.mem_filter.mp hx).2
    rcases hpre_ne x with h0 | h1
    · have hnot1 : extVec x.1 true ∉ vertSet B := fun h1 => hnd ⟨h0, h1⟩
      simp [missingBit, h0, hnot1]
    · have hnot0 : extVec x.1 false ∉ vertSet B := fun h0 => hnd ⟨h0, h1⟩
      simp [missingBit, hnot0, h1]
  let allDirs : Finset (Euc d) := (Finset.univ.image eDir') ∪ (Singles.image h_single)
  have hgood_δ : ∀ (u w : vertSet B) (dir : Euc d),
      isDouble ⟨π u.1, hvert_proj u⟩ →
      isDouble ⟨π w.1, hvert_proj w⟩ →
      u.1 (Fin.last d) = w.1 (Fin.last d) →
      Illuminates B' dir ((1 / 2 : ℝ) • (π u.1 + π w.1)) →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
        Illuminates B (δ • lift dir + signVal (!decide (u.1 (Fin.last d) = 1)) • eLast)
          ((1 / 2 : ℝ) • (u.1 + w.1)) := by
    intro u w dir hd1 hd2 hsame_last hill
    generalize hσ_def : decide (u.1 (Fin.last d) = 1) = σ
    let m : Euc (d + 1) := (1 / 2 : ℝ) • (u.1 + w.1)
    have hmB : m ∈ B := by
      have : m = (1 / 2 : ℝ) • u.1 + (1 / 2 : ℝ) • w.1 := by dsimp [m]; rw [smul_add]
      rw [this]; exact hB.convex u.2.1 w.2.1 (by norm_num) (by norm_num) (by norm_num)
    have hm_π : π m = (1 / 2 : ℝ) • (π u.1 + π w.1) := by
      dsimp [m]; rw [map_smul, map_add]
    have hm_shift : m + signVal (!σ) • eLast ∈ B := by
      have h1 : extVec (π u.1) (!σ) ∈ B := by cases σ; exact hd1.2.1; exact hd1.1.1
      have h2 : extVec (π w.1) (!σ) ∈ B := by cases σ; exact hd2.2.1; exact hd2.1.1
      have heq : m + signVal (!σ) • eLast =
          (1 / 2 : ℝ) • extVec (π u.1) (!σ) + (1 / 2 : ℝ) • extVec (π w.1) (!σ) := by
        have hu_eq := hvert_eq_ext u; rw [hσ_def] at hu_eq
        have hw_eq := hvert_eq_ext w
        have hσ2 : decide (w.1 (Fin.last d) = 1) = σ := by rw [← hsame_last, hσ_def]
        rw [hσ2] at hw_eq
        dsimp only [m]
        conv_lhs => rw [hu_eq, hw_eq]
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hext_last]
          have heL : eLast (Fin.last d) = 1 := by simp [eLast]
          rw [heL]
          cases σ <;> simp [signVal] <;> ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hext_cast, eLast,
            Pi.single_apply, Fin.castSucc_ne_last, ↓reduceIte, mul_zero, add_zero]
          ring
      rw [heq]; exact hB.convex h1 h2 (by norm_num) (by norm_num) (by norm_num)
    have hs_ne : signVal (!σ) ≠ 0 := by cases σ <;> simp [signVal]
    exact binary_lift_illuminates π lift eLast heLast_ne hπ_lift hπ_eLast hdecomp hB hB'_body
      hmB hs_ne hm_shift (hm_π.symm ▸ hill)
  have hex_δ : ∃ δ : ℝ, 0 < δ ∧ ∀ (u w : vertSet B) (dir : Euc d),
      dir ∈ allDirs →
      isDouble ⟨π u.1, hvert_proj u⟩ →
      isDouble ⟨π w.1, hvert_proj w⟩ →
      u.1 (Fin.last d) = w.1 (Fin.last d) →
      Illuminates B' dir ((1 / 2 : ℝ) • (π u.1 + π w.1)) →
      Illuminates B (δ • lift dir + signVal (!decide (u.1 (Fin.last d) = 1)) • eLast)
        ((1 / 2 : ℝ) • (u.1 + w.1)) := by
    let P : ((vertSet B × vertSet B) × Euc d) → Prop := fun t =>
      isDouble ⟨π t.1.1.1, hvert_proj t.1.1⟩ ∧
      isDouble ⟨π t.1.2.1, hvert_proj t.1.2⟩ ∧
      t.1.1.1 (Fin.last d) = t.1.2.1 (Fin.last d) ∧
      Illuminates B' t.2 ((1 / 2 : ℝ) • (π t.1.1.1 + π t.1.2.1))
    have hchoose_t : ∀ t : (vertSet B × vertSet B) × Euc d, ∃ δ₀ : ℝ, 0 < δ₀ ∧
        (P t → ∀ δ : ℝ, 0 < δ → δ < δ₀ →
          Illuminates B (δ • lift t.2 + signVal (!decide (t.1.1.1 (Fin.last d) = 1)) • eLast)
            ((1 / 2 : ℝ) • (t.1.1.1 + t.1.2.1))) := by
      intro t
      by_cases ht : P t
      · obtain ⟨δ₀, hδ₀, hok⟩ := hgood_δ t.1.1 t.1.2 t.2 ht.1 ht.2.1 ht.2.2.1 ht.2.2.2
        exact ⟨δ₀, hδ₀, fun _ => hok⟩
      · exact ⟨1, zero_lt_one, fun h => absurd h ht⟩
    choose δ_of hδ_pos hδ_ok using hchoose_t
    let T : Finset ((vertSet B × vertSet B) × Euc d) := (Finset.univ ×ˢ Finset.univ) ×ˢ allDirs
    by_cases hne : T.Nonempty
    · let δ₀ : ℝ := T.inf' hne δ_of
      have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hne).mpr fun t _ => hδ_pos t
      refine ⟨δ₀ / 2, half_pos hδ₀_pos, fun u w dir hdir hd1 hd2 hsame hill => ?_⟩
      have ht_mem : ((u, w), dir) ∈ T :=
        Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hdir⟩
      exact hδ_ok ((u, w), dir) ⟨hd1, hd2, hsame, hill⟩ (δ₀ / 2) (half_pos hδ₀_pos)
        ((half_lt_self hδ₀_pos).trans_le (Finset.inf'_le δ_of ht_mem))
    · exact ⟨1, zero_lt_one, fun u w dir hdir _ _ _ _ =>
        absurd ⟨((u, w), dir), Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hdir⟩⟩ hne⟩
  obtain ⟨δ, hδ_pos, hδ_ok⟩ := hex_δ
  let eNew : ℕ := 2 * e' + Singles.card
  obtain ⟨eS⟩ : Nonempty (Fin Singles.card ≃ {x // x ∈ Singles}) := ⟨Singles.equivFin.symm⟩
  let eColor : Fin eNew → Bool := fun k =>
    if h1 : k.val < e' then
      Bool.xor (eColor' ⟨k.val, h1⟩) false
    else if h2 : k.val < 2 * e' then
      Bool.xor (eColor' ⟨k.val - e', by omega⟩) true
    else
      let x := (eS ⟨k.val - 2 * e', by omega⟩).1
      Bool.xor (binParity x.1) (missingBit x)
  let eDir : Fin eNew → Euc (d + 1) := fun k =>
    if h1 : k.val < e' then
      δ • lift (eDir' ⟨k.val, h1⟩) + signVal (!false) • eLast
    else if h2 : k.val < 2 * e' then
      δ • lift (eDir' ⟨k.val - e', by omega⟩) + signVal (!true) • eLast
    else
      let x := (eS ⟨k.val - 2 * e', by omega⟩).1
      δ • lift (h_single x) + signVal (!(missingBit x)) • eLast
  have hbud : (2 * z' + Singles.card) + eNew + 2 * (vertSet B).ncard + 2 * gain ≤ 2 * 2 ^ (d + 1) := by
    have hncB : (vertSet B).ncard = Fintype.card (vertSet B) := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    have hncB' : (vertSet B').ncard = Fintype.card (vertSet B') := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    rw [hncB]; rw [hncB'] at hbud'
    have hpow : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by rw [pow_succ]; ring
    change (2 * z' + Singles.card) + (2 * e' + Singles.card) + 2 * Fintype.card (vertSet B) + 2 * gain ≤ 2 * 2 ^ (m + 1 + 1)
    rw [hpow]; omega
  refine ⟨2 * z' + Singles.card, eNew, ⟨Z, eColor, eDir, hZ_card, ?_⟩, hbud⟩
  intro u w huw hpar
  let x : vertSet B' := ⟨π u.1, hvert_proj u⟩
  let y : vertSet B' := ⟨π w.1, hvert_proj w⟩
  by_cases huZ : u ∈ Z
  · exact Or.inr (Or.inl huZ)
  by_cases hwZ : w ∈ Z
  · exact Or.inr (Or.inr (Or.inl hwZ))
  have hx_notZ' : x ∉ Z' := fun h => huZ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩)
  have hy_notZ' : y ∉ Z' := fun h => hwZ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩)
  have hx_dbl : isDouble x := by
    by_contra hnd; exact huZ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩)⟩)
  have hy_dbl : isDouble y := by
    by_contra hnd; exact hwZ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩)⟩)
  set σu := decide (u.1 (Fin.last d) = 1)
  set σw := decide (w.1 (Fin.last d) = 1)
  have hu_eq : u.1 = extVec x.1 σu := hvert_eq_ext u
  have hw_eq : w.1 = extVec y.1 σw := hvert_eq_ext w
  by_cases hσ_eq : σu = σw
  · have hxy_ne : x ≠ y := by
      intro hxy; apply huw; apply Subtype.ext
      rw [hu_eq, hw_eq, congrArg Subtype.val hxy, hσ_eq]
    have hxy_par : binParity x.1 = binParity y.1 := by
      have h1 : binParity u.1 = Bool.xor (binParity x.1) σu := by rw [hu_eq, hext_par]
      have h2 : binParity w.1 = Bool.xor (binParity y.1) σw := by rw [hw_eq, hext_par]
      rw [h1, h2, hσ_eq] at hpar
      revert hpar; cases binParity x.1 <;> cases binParity y.1 <;> cases σw <;> decide
    have hsame_last : u.1 (Fin.last d) = w.1 (Fin.last d) := by
      rw [hu_eq, hw_eq, hext_last, hext_last, hσ_eq]
    rcases hcov' x y hxy_ne hxy_par with ⟨r, s, hr_par, hs_par, hrs_eq⟩ | hxZ' | hyZ' | ⟨j, hjc, hj_ill⟩
    · by_cases hr_in : extVec r.1 σu ∈ vertSet B ∧ extVec s.1 σu ∈ vertSet B
      · left
        refine ⟨⟨extVec r.1 σu, hr_in.1⟩, ⟨extVec s.1 σu, hr_in.2⟩, ?_, ?_, ?_⟩
        · rw [hext_par, hu_eq, hext_par]
          revert hr_par; cases binParity r.1 <;> cases binParity x.1 <;> cases σu <;> decide
        · rw [hext_par, hu_eq, hext_par]
          revert hs_par; cases binParity s.1 <;> cases binParity x.1 <;> cases σu <;> decide
        · rw [hu_eq, hw_eq]
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · change extVec r.1 σu (Fin.last d) + extVec s.1 σu (Fin.last d) =
              extVec x.1 σu (Fin.last d) + extVec y.1 σw (Fin.last d)
            rw [hext_last, hext_last, hext_last, hext_last, hσ_eq]
          · simp only [PiLp.add_apply, hext_cast]
            exact congrArg (fun v : Euc d => v j) hrs_eq
      · right; right; right
        have hex_miss : ∃ r₀ : vertSet B', r₀ ∈ Singles ∧ missingBit r₀ = σu ∧
            binParity r₀.1 ≠ binParity x.1 ∧
            Illuminates B' (h_single r₀) ((1 / 2 : ℝ) • (x.1 + y.1)) := by
          have hmid_ill : ∀ r₀ s₀ : vertSet B', r₀.1 + s₀.1 = x.1 + y.1 →
              Illuminates B' (h_single r₀) ((1 / 2 : ℝ) • (x.1 + y.1)) := by
            intro r₀ s₀ heq
            have hm_eq : (1 / 2 : ℝ) • (x.1 + y.1) = (1 / 2 : ℝ) • r₀.1 + (1 / 2 : ℝ) • s₀.1 := by
              rw [← heq, smul_add]
            rw [hm_eq]
            have hsum := illuminates_convexComb hB'_body.convex
              (w := ![1 / 2, 1 / 2]) (z := ![r₀.1, s₀.1])
              (fun i => by fin_cases i <;> norm_num) (by simp [Fin.sum_univ_two]; norm_num)
              (fun i => by fin_cases i; exact r₀.2.1; exact s₀.2.1)
              (i₀ := 0) (by norm_num) (hh_single r₀)
            simpa [Fin.sum_univ_two] using hsum
          by_cases hr_m : extVec r.1 σu ∉ vertSet B
          · have hrS : r ∈ Singles := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hd => hr_m (by cases σu; exact hd.1; exact hd.2)⟩
            have hmb : missingBit r = σu := by
              have hms := hmissing_spec r hrS
              by_contra hne
              have h1 : (!missingBit r) = σu := by revert hne; cases missingBit r <;> cases σu <;> decide
              have h2 := hms.2; rw [h1] at h2; exact hr_m h2
            exact ⟨r, hrS, hmb, hr_par, hmid_ill r s hrs_eq⟩
          · push Not at hr_m
            have hs_m : extVec s.1 σu ∉ vertSet B := fun hs_in => hr_in ⟨hr_m, hs_in⟩
            have hsS : s ∈ Singles := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hd => hs_m (by cases σu; exact hd.1; exact hd.2)⟩
            have hmb : missingBit s = σu := by
              have hms := hmissing_spec s hsS
              by_contra hne
              have h1 : (!missingBit s) = σu := by revert hne; cases missingBit s <;> cases σu <;> decide
              have h2 := hms.2; rw [h1] at h2; exact hs_m h2
            exact ⟨s, hsS, hmb, hs_par, hmid_ill s r (add_comm s.1 r.1 ▸ hrs_eq)⟩
        obtain ⟨r₀, hr₀S, hmb, hr₀_par, hr₀_ill⟩ := hex_miss
        let iS : Fin Singles.card := eS.symm ⟨r₀, hr₀S⟩
        let k : Fin eNew := ⟨2 * e' + iS.val, by dsimp [eNew]; omega⟩
        have hk1 : ¬ (k.val < e') := by dsimp [k]; omega
        have hk2 : ¬ (k.val < 2 * e') := by dsimp [k]; omega
        have hidx : (⟨k.val - 2 * e', by omega⟩ : Fin Singles.card) = iS := by
          ext; dsimp [k]; omega
        have hkeS : eS ⟨k.val - 2 * e', by omega⟩ = ⟨r₀, hr₀S⟩ := by
          rw [hidx]; exact eS.apply_symm_apply ⟨r₀, hr₀S⟩
        have hcol_k : eColor k = Bool.xor (binParity r₀.1) (missingBit r₀) := by
          dsimp only [eColor]
          rw [dif_neg hk1, dif_neg hk2, hkeS]
        have hdir_k : eDir k = δ • lift (h_single r₀) + signVal (!(missingBit r₀)) • eLast := by
          dsimp only [eDir]
          rw [dif_neg hk1, dif_neg hk2, hkeS]
        refine ⟨k, ?_, ?_⟩
        · rw [hcol_k, hmb, hu_eq, hext_par]
          revert hr₀_par; cases binParity r₀.1 <;> cases binParity x.1 <;> cases σu <;> decide
        · rw [hdir_k, hmb]
          exact hδ_ok u w (h_single r₀)
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hr₀S))
            hx_dbl hy_dbl hsame_last hr₀_ill
    · exact absurd hxZ' hx_notZ'
    · exact absurd hyZ' hy_notZ'
    · right; right; right
      cases hσu : σu
      · let k : Fin eNew := ⟨j.val, by dsimp [eNew]; omega⟩
        have hk1 : k.val < e' := j.isLt
        have hcol_k : eColor k = Bool.xor (eColor' j) false := by
          dsimp only [eColor]; rw [dif_pos hk1]
        have hdir_k : eDir k = δ • lift (eDir' j) + signVal (!false) • eLast := by
          dsimp only [eDir]; rw [dif_pos hk1]
        refine ⟨k, ?_, ?_⟩
        · rw [hcol_k, hjc, hu_eq, hext_par, hσu]; simp
        · rw [hdir_k]
          have hok := hδ_ok u w (eDir' j)
            (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
            hx_dbl hy_dbl hsame_last hj_ill
          have hσu' : decide (u.1 (Fin.last d) = 1) = false := hσu
          rwa [hσu'] at hok
      · let k : Fin eNew := ⟨e' + j.val, by dsimp [eNew]; omega⟩
        have hk1 : ¬ (k.val < e') := by dsimp [k]; omega
        have hk2 : k.val < 2 * e' := by dsimp [k]; omega
        have hidx : (⟨k.val - e', by omega⟩ : Fin e') = j := by ext; dsimp [k]; omega
        have hcol_k : eColor k = Bool.xor (eColor' j) true := by
          dsimp only [eColor]; rw [dif_neg hk1, dif_pos hk2, hidx]
        have hdir_k : eDir k = δ • lift (eDir' j) + signVal (!true) • eLast := by
          dsimp only [eDir]; rw [dif_neg hk1, dif_pos hk2, hidx]
        refine ⟨k, ?_, ?_⟩
        · rw [hcol_k, hjc, hu_eq, hext_par, hσu]
          cases binParity x.1 <;> decide
        · rw [hdir_k]
          have hok := hδ_ok u w (eDir' j)
            (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
            hx_dbl hy_dbl hsame_last hj_ill
          have hσu' : decide (u.1 (Fin.last d) = 1) = true := hσu
          rwa [hσu'] at hok
  · left
    have hsw_u : extVec x.1 σw ∈ vertSet B := by cases σw; exact hx_dbl.1; exact hx_dbl.2
    have hsw_w : extVec y.1 σu ∈ vertSet B := by cases σu; exact hy_dbl.1; exact hy_dbl.2
    refine ⟨⟨extVec x.1 σw, hsw_u⟩, ⟨extVec y.1 σu, hsw_w⟩, ?_, ?_, ?_⟩
    · rw [hext_par, hu_eq, hext_par]
      revert hσ_eq; cases binParity x.1 <;> cases σu <;> cases σw <;> decide
    · rw [hext_par, hpar, hw_eq, hext_par]
      revert hσ_eq; cases binParity y.1 <;> cases σu <;> cases σw <;> decide
    · rw [hu_eq, hw_eq]
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · change extVec x.1 σw (Fin.last d) + extVec y.1 σu (Fin.last d) =
          extVec x.1 σu (Fin.last d) + extVec y.1 σw (Fin.last d)
        rw [hext_last, hext_last, hext_last, hext_last]; ring
      · simp [hext_cast]

set_option maxHeartbeats 800000 in
lemma strongMidpoint_of_binary :
    ∀ {n : ℕ} (hn : 1 ≤ n) (B : Set (Euc n)),
      IsConvexBody B → IsPolytope B →
      (∀ x ∈ vertSet B, ∀ i : Fin n, x i = 0 ∨ x i = 1) →
      ∃ z e : ℕ, StrongMidpointCover B z e ∧ z + e + 2 * (vertSet B).ncard ≤ 2 * 2 ^ n := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ k ih =>
      intro _ B hB hpoly hbin
      have hB_sub : B ⊆ unitCube (k + 1) := by
        intro x hx
        rw [← hpoly.convexHull_extremePoints] at hx
        have hVsub : vertSet B ⊆ unitCube (k + 1) := fun v hv i => by
          rcases hbin v hv i with h0 | h1
          · rw [h0]; exact ⟨le_rfl, zero_le_one⟩
          · rw [h1]; exact ⟨zero_le_one, le_rfl⟩
        exact convexHull_min hVsub (witness_unitCube_isConvexBody (k + 1)).1.convex hx
      cases k with
      | zero =>
          have hcard_le : (vertSet B).ncard ≤ 2 := by
            have hsub : vertSet B ⊆ vertSet (unitCube 1) := fun x hx => by
              rw [unitCube_vertSet_eq 1]
              refine ⟨fun i => decide (x i = 1), ?_⟩
              ext i; dsimp [cubeCorner]; rcases hbin x hx i with h | h <;> simp [h]
            have hfin : (vertSet (unitCube 1)).Finite := (unitCube_isPolytope 1).extremePoints_finite
            calc (vertSet B).ncard ≤ (vertSet (unitCube 1)).ncard := Set.ncard_le_ncard hsub hfin
              _ = 2 := by
                  rw [unitCube_vertSet_eq 1, Set.ncard_range_of_injective (cubeCorner_injective 1)]
                  simp
          refine ⟨0, 0, ?_, by omega⟩
          refine ⟨∅, Fin.elim0, Fin.elim0, by simp, ?_⟩
          intro u w huw hpar
          exfalso
          have hu0 := hbin u.1 u.2 0
          have hw0 := hbin w.1 w.2 0
          have hpeq : u.1 0 = w.1 0 := by
            rcases hu0 with hu0 | hu0 <;> rcases hw0 with hw0 | hw0
            · rw [hu0, hw0]
            · exfalso
              have hpu : binParity u.1 = true := by
                unfold binParity
                have : (Finset.univ.filter fun i : Fin 1 => u.1 i = 1) = ∅ := by
                  ext i; fin_cases i; simp [hu0]
                rw [this]; decide
              have hpw : binParity w.1 = false := by
                unfold binParity
                have : (Finset.univ.filter fun i : Fin 1 => w.1 i = 1) = {0} := by
                  ext i; fin_cases i; simp [hw0]
                rw [this]; decide
              rw [hpu, hpw] at hpar; exact Bool.noConfusion hpar
            · exfalso
              have hpu : binParity u.1 = false := by
                unfold binParity
                have : (Finset.univ.filter fun i : Fin 1 => u.1 i = 1) = {0} := by
                  ext i; fin_cases i; simp [hu0]
                rw [this]; decide
              have hpw : binParity w.1 = true := by
                unfold binParity
                have : (Finset.univ.filter fun i : Fin 1 => w.1 i = 1) = ∅ := by
                  ext i; fin_cases i; simp [hw0]
                rw [this]; decide
              rw [hpu, hpw] at hpar; exact Bool.noConfusion hpar
            · rw [hu0, hw0]
          apply huw; apply Subtype.ext; ext i; fin_cases i; exact hpeq
      | succ m =>
          simpa using strong_lift B hB hpoly hbin hB_sub 0
            (fun C _ hc hp hb => by simpa using ih (by omega) C hc hp hb)

lemma marked_of_binary {n : ℕ} (hn : 1 ≤ n) {B : Set (Euc n)}
    (h : IsAffineBinaryPolytope B) :
    ∃ z e : ℕ, MarkedTwoColorCover B z e ∧ z + e + 2 * (vertSet B).ncard ≤ 2 * 2 ^ n := by
  obtain ⟨hB, hpoly, φ, B', hφ, hbin⟩ := h
  have hB'_body : IsConvexBody B' := by
    have h1 := hB.affine_image φ.symm
    rwa [← hφ, affine_image_inverse'] at h1
  have hB'_poly : IsPolytope B' := by
    obtain ⟨S, hShull⟩ := hpoly
    refine ⟨S.image φ.symm, ?_⟩
    have hcoe : (⇑φ.symm : Euc n → Euc n) = ⇑φ.symm.toAffineMap := rfl
    rw [Finset.coe_image, hcoe, ← AffineMap.image_convexHull, ← hcoe, ← hShull]
    exact (affine_image_inverse' φ B').symm.trans (by rw [hφ])
  obtain ⟨z, e, hsm, hbud⟩ := strongMidpoint_of_binary hn B' hB'_body hB'_poly hbin
  refine ⟨z, e, ?_, ?_⟩
  · rw [← hφ]; exact marked_affine φ (marked_of_strongMidpoint hn hB'_body hB'_poly hsm)
  · rw [← hφ, affine_vertex_set', Set.ncard_image_of_injective _ φ.injective]; exact hbud

/-! ## Step 4: Normal-Fan Composition and Binary-Cube Towers (Part d) -/

private def expFace {r : ℕ} (A : Set (Euc r)) (f : Euc r →ₗ[ℝ] ℝ) : Set (Euc r) :=
  {x ∈ A | ∀ y ∈ A, f y ≤ f x}

private lemma expFace_isExposed {r : ℕ} (A : Set (Euc r)) (f : Euc r →ₗ[ℝ] ℝ) :
    IsExposedFace A (expFace A f) :=
  ⟨fun _ h => h.1, f, rfl⟩

private lemma expFace_subset_iff_exists_pos_add_smul {r : ℕ}
    {A : Set (Euc r)} (hA : IsConvexBody A) (hApoly : IsPolytope A)
    (f₁ f₂ : Euc r →ₗ[ℝ] ℝ) :
    expFace A f₁ ⊆ expFace A f₂ ↔
      ∃ t₁ : ℝ, 0 < t₁ ∧ ∀ t : ℝ, 0 < t → t < t₁ →
        expFace A (f₂ + t • f₁) = expFace A f₁ := by
  let V : Finset (Euc r) := hApoly.extremePoints_finite.toFinset
  have hV_coe : (V : Set (Euc r)) = vertSet A := hApoly.extremePoints_finite.coe_toFinset
  have hA_hull : A = convexHull ℝ (V : Set (Euc r)) := by
    rw [hV_coe]; exact hApoly.convexHull_extremePoints.symm
  have hV_sub : ∀ v ∈ V, v ∈ A := fun v hv => (hApoly.extremePoints_finite.mem_toFinset.mp hv).1
  have hV_ne : V.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hAe : A = ∅ := by rw [hA_hull, h, Finset.coe_empty, convexHull_empty]
    obtain ⟨x, hx⟩ := hA.interior_nonempty
    exact Set.notMem_empty x (hAe ▸ interior_subset hx)
  let M₂ : ℝ := V.sup' hV_ne (fun v => f₂ v)
  have hf₂_le : ∀ y ∈ A, f₂ y ≤ M₂ := by
    intro y hy
    have hconv : Convex ℝ {z : Euc r | f₂ z ≤ M₂} := by
      intro a ha b hb s t hs ht hst
      change f₂ (s • a + t • b) ≤ M₂
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have h1 : s * f₂ a ≤ s * M₂ := mul_le_mul_of_nonneg_left ha hs
      have h2 : t * f₂ b ≤ t * M₂ := mul_le_mul_of_nonneg_left hb ht
      linarith [show s * M₂ + t * M₂ = M₂ by rw [← add_mul, hst, one_mul]]
    have hsub : (V : Set (Euc r)) ⊆ {z : Euc r | f₂ z ≤ M₂} := fun v hv =>
      Finset.le_sup' (fun w => f₂ w) hv
    rw [hA_hull] at hy
    exact convexHull_min hsub hconv hy
  let VF₂ : Finset (Euc r) := V.filter (fun v => f₂ v = M₂)
  have hVF₂_ne : VF₂.Nonempty := by
    obtain ⟨v, hv, hveq⟩ := Finset.exists_mem_eq_sup' hV_ne (fun v => f₂ v)
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hveq.symm⟩⟩
  let M₁₂ : ℝ := VF₂.sup' hVF₂_ne (fun v => f₁ v)
  obtain ⟨v₀, hv₀_mem, hv₀_eq⟩ := Finset.exists_mem_eq_sup' hVF₂_ne (fun v => f₁ v)
  have hv₀_V : v₀ ∈ V := (Finset.mem_filter.mp hv₀_mem).1
  have hv₀_f₂ : f₂ v₀ = M₂ := (Finset.mem_filter.mp hv₀_mem).2
  have hv₀_f₁ : f₁ v₀ = M₁₂ := hv₀_eq.symm
  have hF₂_iff : ∀ x ∈ A, x ∈ expFace A f₂ ↔ f₂ x = M₂ := by
    intro x hx
    constructor
    · intro hxf
      exact le_antisymm (hf₂_le x hx) (hv₀_f₂ ▸ hxf.2 v₀ (hV_sub v₀ hv₀_V))
    · intro hfx
      exact ⟨hx, fun y hy => hfx ▸ hf₂_le y hy⟩
  let Vout : Finset (Euc r) := V.filter (fun v => f₂ v < M₂)
  have hB₁_pos : 0 < V.sup' hV_ne (fun v => |f₁ v - M₁₂|) + 1 := by
    have ⟨v, hv⟩ := hV_ne
    have : 0 ≤ V.sup' hV_ne (fun v => |f₁ v - M₁₂|) :=
      le_trans (abs_nonneg _) (Finset.le_sup' (fun v => |f₁ v - M₁₂|) hv)
    linarith
  let B₁ : ℝ := V.sup' hV_ne (fun v => |f₁ v - M₁₂|) + 1
  have ht₀_ex : ∃ t₀ : ℝ, 0 < t₀ ∧
      ∀ v ∈ Vout, ∀ t : ℝ, 0 < t → t < t₀ → f₂ v + t * f₁ v < M₂ + t * M₁₂ := by
    by_cases hout : Vout.Nonempty
    · let gap : ℝ := Vout.inf' hout (fun v => M₂ - f₂ v)
      have hgap_pos : 0 < gap := by
        rw [Finset.lt_inf'_iff]
        intro v hv
        linarith [(Finset.mem_filter.mp hv).2]
      refine ⟨gap / (2 * B₁), by positivity, fun v hv t ht0 ht => ?_⟩
      have hgap_le : gap ≤ M₂ - f₂ v := Finset.inf'_le (fun w => M₂ - f₂ w) hv
      have hdiff_le : f₁ v - M₁₂ ≤ B₁ := by
        have hvV : v ∈ V := (Finset.mem_filter.mp hv).1
        have h1 : f₁ v - M₁₂ ≤ |f₁ v - M₁₂| := le_abs_self _
        have h2 : |f₁ v - M₁₂| ≤ V.sup' hV_ne (fun w => |f₁ w - M₁₂|) :=
          Finset.le_sup' (fun w => |f₁ w - M₁₂|) hvV
        dsimp [B₁]; linarith
      have htB : t * (f₁ v - M₁₂) ≤ t * B₁ := mul_le_mul_of_nonneg_left hdiff_le ht0.le
      have htB' : t * B₁ < gap / 2 := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * B₁)).mp ht
        linarith
      linarith
    · refine ⟨1, one_pos, fun v hv => absurd ⟨v, hv⟩ hout⟩
  obtain ⟨t₀, ht₀_pos, ht₀_spec⟩ := ht₀_ex
  have hface_eq : ∀ t : ℝ, 0 < t → t < t₀ →
      expFace A (f₂ + t • f₁) = {x ∈ expFace A f₂ | ∀ y ∈ expFace A f₂, f₁ y ≤ f₁ x} := by
    intro t ht0 ht
    have hv_le : ∀ v ∈ V, (f₂ + t • f₁) v ≤ M₂ + t * M₁₂ := by
      intro v hv
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      by_cases hlt : f₂ v < M₂
      · exact (ht₀_spec v (Finset.mem_filter.mpr ⟨hv, hlt⟩) t ht0 ht).le
      · have heq : f₂ v = M₂ := le_antisymm (Finset.le_sup' (fun w => f₂ w) hv) (not_lt.mp hlt)
        have hvf : v ∈ VF₂ := Finset.mem_filter.mpr ⟨hv, heq⟩
        have hf₁_le : f₁ v ≤ M₁₂ := Finset.le_sup' (fun w => f₁ w) hvf
        rw [heq]; nlinarith
    have hall_le : ∀ y ∈ A, (f₂ + t • f₁) y ≤ M₂ + t * M₁₂ := by
      intro y hy
      have hconv : Convex ℝ {z : Euc r | (f₂ + t • f₁) z ≤ M₂ + t * M₁₂} := by
        intro a ha b hb s₁ s₂ hs₁ hs₂ hsum
        change (f₂ + t • f₁) (s₁ • a + s₂ • b) ≤ M₂ + t * M₁₂
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have h1 : s₁ * (f₂ + t • f₁) a ≤ s₁ * (M₂ + t * M₁₂) := mul_le_mul_of_nonneg_left ha hs₁
        have h2 : s₂ * (f₂ + t • f₁) b ≤ s₂ * (M₂ + t * M₁₂) := mul_le_mul_of_nonneg_left hb hs₂
        linarith [show s₁ * (M₂ + t * M₁₂) + s₂ * (M₂ + t * M₁₂) = M₂ + t * M₁₂ by
          rw [← add_mul, hsum, one_mul]]
      rw [hA_hull] at hy
      exact convexHull_min (fun v hv => hv_le v (Finset.mem_coe.mp hv)) hconv hy
    have hv₀_val : (f₂ + t • f₁) v₀ = M₂ + t * M₁₂ := by
      simp [hv₀_f₂, hv₀_f₁]
    have hF₂_f₁_le : ∀ y ∈ expFace A f₂, f₁ y ≤ M₁₂ := by
      intro y hy
      have hy_val : (f₂ + t • f₁) y ≤ M₂ + t * M₁₂ := hall_le y hy.1
      have hy_f₂ : f₂ y = M₂ := (hF₂_iff y hy.1).mp hy
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hy_f₂] at hy_val
      nlinarith
    ext x
    constructor
    · intro hx
      have hx_val : (f₂ + t • f₁) x = M₂ + t * M₁₂ :=
        le_antisymm (hall_le x hx.1) (hv₀_val ▸ hx.2 v₀ (hV_sub v₀ hv₀_V))
      -- Express `x ∈ A = convexHull V` as a convex combination of `V` to force `f₂ x = M₂`.
      have hxA : x ∈ convexHull ℝ (V : Set (Euc r)) := hA_hull ▸ hx.1
      rw [Finset.convexHull_eq] at hxA
      obtain ⟨w, hw0, hw1, hwx⟩ := hxA
      have hxf₂ : f₂ x = M₂ := by
        rw [← hwx, Finset.centerMass_eq_of_sum_1 V id hw1, map_sum]
        have hsum_val : ∑ v ∈ V, w v * (f₂ + t • f₁) v = M₂ + t * M₁₂ := by
          have := congrArg (f₂ + t • f₁) hwx
          rw [Finset.centerMass_eq_of_sum_1 V id hw1, map_sum] at this
          simpa [map_smul, smul_eq_mul, hx_val] using this
        have hzero_out : ∀ v ∈ V, w v ≠ 0 → f₂ v = M₂ := by
          intro v hv hwv
          by_contra hne
          have hlt : f₂ v < M₂ := lt_of_le_of_ne (Finset.le_sup' (fun u => f₂ u) hv) hne
          have hstrict : (f₂ + t • f₁) v < M₂ + t * M₁₂ := by
            simpa [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] using
              ht₀_spec v (Finset.mem_filter.mpr ⟨hv, hlt⟩) t ht0 ht
          have hpos : 0 < w v := lt_of_le_of_ne (hw0 v hv) (Ne.symm hwv)
          have hlt_sum : ∑ u ∈ V, w u * (f₂ + t • f₁) u < ∑ u ∈ V, w u * (M₂ + t * M₁₂) :=
            Finset.sum_lt_sum (fun u hu => mul_le_mul_of_nonneg_left (hv_le u hu) (hw0 u hu))
              ⟨v, hv, mul_lt_mul_of_pos_left hstrict hpos⟩
          rw [← Finset.sum_mul, hw1, one_mul] at hlt_sum
          linarith
        calc ∑ v ∈ V, f₂ (w v • v)
            = ∑ v ∈ V, w v * f₂ v := by simp [map_smul, smul_eq_mul]
          _ = ∑ v ∈ V, w v * M₂ := Finset.sum_congr rfl fun v hv => by
                by_cases hwv : w v = 0
                · simp [hwv]
                · rw [hzero_out v hv hwv]
          _ = M₂ := by rw [← Finset.sum_mul, hw1, one_mul]
      have hxF₂ : x ∈ expFace A f₂ := (hF₂_iff x hx.1).mpr hxf₂
      have hxf₁ : f₁ x = M₁₂ := by
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hxf₂] at hx_val
        nlinarith
      exact ⟨hxF₂, fun y hy => hxf₁ ▸ hF₂_f₁_le y hy⟩
    · rintro ⟨hxF₂, hx_max⟩
      have hxf₂ : f₂ x = M₂ := (hF₂_iff x hxF₂.1).mp hxF₂
      have hv₀_F₂ : v₀ ∈ expFace A f₂ := (hF₂_iff v₀ (hV_sub v₀ hv₀_V)).mpr hv₀_f₂
      have hxf₁ : f₁ x = M₁₂ :=
        le_antisymm (hF₂_f₁_le x hxF₂) (hv₀_f₁ ▸ hx_max v₀ hv₀_F₂)
      refine ⟨hxF₂.1, fun y hy => ?_⟩
      have h1 : (f₂ + t • f₁) x = M₂ + t * M₁₂ := by simp [hxf₂, hxf₁]
      rw [h1]; exact hall_le y hy
  constructor
  · intro hsub
    refine ⟨t₀, ht₀_pos, fun t ht0 ht => ?_⟩
    rw [hface_eq t ht0 ht]
    obtain ⟨x₁, hx₁⟩ := exposedFace_nonempty_of_compact hA (expFace_isExposed A f₁)
    ext x
    constructor
    · rintro ⟨hxF₂, hmax⟩
      refine ⟨hxF₂.1, fun y hy => ?_⟩
      have h1 : f₁ x₁ ≤ f₁ x := hmax x₁ (hsub hx₁)
      have h2 : f₁ y ≤ f₁ x₁ := hx₁.2 y hy
      linarith
    · intro hxF₁
      exact ⟨hsub hxF₁, fun y hy => hxF₁.2 y hy.1⟩
  · rintro ⟨t₁, ht₁_pos, hspec⟩
    let t : ℝ := min t₀ t₁ / 2
    have ht0 : 0 < t := by dsimp [t]; positivity
    have ht_lt0 : t < t₀ := by dsimp [t]; linarith [min_le_left t₀ t₁]
    have ht_lt1 : t < t₁ := by dsimp [t]; linarith [min_le_right t₀ t₁]
    rw [← hspec t ht0 ht_lt1, hface_eq t ht0 ht_lt0]
    exact fun x hx => hx.1

private lemma hasSameNormalFan_face_subset_iff {r : ℕ}
    {A' A : Set (Euc r)} (hA' : IsConvexBody A') (hA'poly : IsPolytope A')
    (hA : IsConvexBody A) (hApoly : IsPolytope A) (hnf : HasSameNormalFan A' A)
    (f₁ f₂ : Euc r →ₗ[ℝ] ℝ) :
    expFace A' f₁ ⊆ expFace A' f₂ ↔ expFace A f₁ ⊆ expFace A f₂ := by
  rw [expFace_subset_iff_exists_pos_add_smul hA' hA'poly,
      expFace_subset_iff_exists_pos_add_smul hA hApoly]
  constructor
  · rintro ⟨t₁, ht₁, h⟩
    exact ⟨t₁, ht₁, fun t ht0 ht => (hnf (f₂ + t • f₁) f₁).mp (h t ht0 ht)⟩
  · rintro ⟨t₁, ht₁, h⟩
    exact ⟨t₁, ht₁, fun t ht0 ht => (hnf (f₂ + t • f₁) f₁).mpr (h t ht0 ht)⟩

private lemma hasSameNormalFan_vertEquiv {r : ℕ}
    {A' A : Set (Euc r)} (hA' : IsConvexBody A') (hA'poly : IsPolytope A')
    (hA : IsConvexBody A) (hApoly : IsPolytope A) (hnf : HasSameNormalFan A' A) :
    ∃ φ : vertSet A' ≃ vertSet A,
      ∀ (p' : vertSet A') (g : Euc r →ₗ[ℝ] ℝ),
        p'.1 ∈ expFace A' g ↔ (φ p').1 ∈ expFace A g := by
  have hsub := hasSameNormalFan_face_subset_iff hA' hA'poly hA hApoly hnf
  have hfwd : ∀ p' : vertSet A', ∃ a : vertSet A,
      ∀ g : Euc r →ₗ[ℝ] ℝ, p'.1 ∈ expFace A' g ↔ a.1 ∈ expFace A g := by
    intro p'
    have hexp : IsExposedFace A' {p'.1} :=
      (exposedFace_singleton_iff_mem_vertSet hA' hA'poly p'.1).mpr p'.2
    obtain ⟨_, f, hf⟩ := hexp
    have hf' : expFace A' f = {p'.1} := hf.symm
    let Fa : {F : Set (Euc r) // IsExposedFace A F} := ⟨expFace A f, expFace_isExposed A f⟩
    have hmin : ∀ G : {G : Set (Euc r) // IsExposedFace A G}, G ≤ Fa → G = Fa := by
      intro G hG
      obtain ⟨_, g, hg⟩ := G.2
      have hGg : G.1 = expFace A g := hg
      have hsubA : expFace A g ⊆ expFace A f := hGg ▸ hG
      have hsubA' : expFace A' g ⊆ expFace A' f := (hsub g f).mpr hsubA
      rw [hf'] at hsubA'
      obtain ⟨x, hx⟩ := exposedFace_nonempty_of_compact hA' (expFace_isExposed A' g)
      have heqA' : expFace A' g = expFace A' f := by
        rw [hf']
        ext y
        constructor
        · exact fun hy => hsubA' hy
        · rintro rfl
          have hxp : x = p'.1 := Set.mem_singleton_iff.mp (hsubA' hx)
          exact hxp ▸ hx
      exact Subtype.ext (hGg.trans ((hnf g f).mp heqA'))
    obtain ⟨a, ha⟩ := (isMinimal_exposedFace_iff hA hApoly Fa).mp hmin
    have hfa : expFace A f = {a.1} := ha
    refine ⟨a, fun g => ?_⟩
    calc p'.1 ∈ expFace A' g
        ↔ ({p'.1} : Set (Euc r)) ⊆ expFace A' g := Set.singleton_subset_iff.symm
      _ ↔ expFace A' f ⊆ expFace A' g := by rw [hf']
      _ ↔ expFace A f ⊆ expFace A g := hsub f g
      _ ↔ ({a.1} : Set (Euc r)) ⊆ expFace A g := by rw [hfa]
      _ ↔ a.1 ∈ expFace A g := Set.singleton_subset_iff
  have hnf_symm : HasSameNormalFan A A' := fun f₁ f₂ => (hnf f₁ f₂).symm
  have hbwd : ∀ a : vertSet A, ∃ p' : vertSet A',
      ∀ g : Euc r →ₗ[ℝ] ℝ, a.1 ∈ expFace A g ↔ p'.1 ∈ expFace A' g := by
    intro a
    have hexp : IsExposedFace A {a.1} :=
      (exposedFace_singleton_iff_mem_vertSet hA hApoly a.1).mpr a.2
    obtain ⟨_, f, hf⟩ := hexp
    have hf' : expFace A f = {a.1} := hf.symm
    let Fp : {F : Set (Euc r) // IsExposedFace A' F} := ⟨expFace A' f, expFace_isExposed A' f⟩
    have hmin : ∀ G : {G : Set (Euc r) // IsExposedFace A' G}, G ≤ Fp → G = Fp := by
      intro G hG
      obtain ⟨_, g, hg⟩ := G.2
      have hGg : G.1 = expFace A' g := hg
      have hsubA' : expFace A' g ⊆ expFace A' f := hGg ▸ hG
      have hsubA : expFace A g ⊆ expFace A f := (hsub g f).mp hsubA'
      rw [hf'] at hsubA
      obtain ⟨x, hx⟩ := exposedFace_nonempty_of_compact hA (expFace_isExposed A g)
      have heqA : expFace A g = expFace A f := by
        rw [hf']
        ext y
        constructor
        · exact fun hy => hsubA hy
        · rintro rfl
          have hxa : x = a.1 := Set.mem_singleton_iff.mp (hsubA hx)
          exact hxa ▸ hx
      exact Subtype.ext (hGg.trans ((hnf g f).mpr heqA))
    obtain ⟨p', hp'⟩ := (isMinimal_exposedFace_iff hA' hA'poly Fp).mp hmin
    have hfp : expFace A' f = {p'.1} := hp'
    refine ⟨p', fun g => ?_⟩
    calc a.1 ∈ expFace A g
        ↔ ({a.1} : Set (Euc r)) ⊆ expFace A g := Set.singleton_subset_iff.symm
      _ ↔ expFace A f ⊆ expFace A g := by rw [hf']
      _ ↔ expFace A' f ⊆ expFace A' g := (hsub f g).symm
      _ ↔ ({p'.1} : Set (Euc r)) ⊆ expFace A' g := by rw [hfp]
      _ ↔ p'.1 ∈ expFace A' g := Set.singleton_subset_iff
  choose toFun htoFun using hfwd
  choose invFun hinvFun using hbwd
  have hleft : Function.LeftInverse invFun toFun := by
    intro p'
    obtain ⟨_, f, hf⟩ := (exposedFace_singleton_iff_mem_vertSet hA' hA'poly p'.1).mpr p'.2
    have h1 : p'.1 ∈ expFace A' f := by unfold expFace; rw [← hf]; exact Set.mem_singleton _
    have h2 : (toFun p').1 ∈ expFace A f := (htoFun p' f).mp h1
    have h3 : (invFun (toFun p')).1 ∈ expFace A' f := (hinvFun (toFun p') f).mp h2
    unfold expFace at h3; rw [← hf] at h3
    exact Subtype.ext (Set.mem_singleton_iff.mp h3)
  have hright : Function.RightInverse invFun toFun := by
    intro a
    obtain ⟨_, f, hf⟩ := (exposedFace_singleton_iff_mem_vertSet hA hApoly a.1).mpr a.2
    have h1 : a.1 ∈ expFace A f := by unfold expFace; rw [← hf]; exact Set.mem_singleton _
    have h2 : (invFun a).1 ∈ expFace A' f := (hinvFun a f).mp h1
    have h3 : (toFun (invFun a)).1 ∈ expFace A f := (htoFun (invFun a) f).mp h2
    unfold expFace at h3; rw [← hf] at h3
    exact Subtype.ext (Set.mem_singleton_iff.mp h3)
  exact ⟨⟨toFun, invFun, hleft, hright⟩, htoFun⟩

private lemma illuminates_comp_eventually {n₁ n₂ : ℕ}
    {Q : Set (Euc (n₁ + n₂))} (hQ : IsConvexBody Q)
    (π : Euc (n₁ + n₂) →ₗ[ℝ] Euc n₁)
    (ι : Euc n₂ ≃ₗᵢ[ℝ] LinearMap.ker π)
    (σ : Euc n₁ →ₗ[ℝ] Euc (n₁ + n₂)) (hπσ : ∀ x, π (σ x) = x)
    {w : Euc (n₁ + n₂)} (hw : w ∈ Q)
    {u : Euc n₁} (hu : u ≠ 0) {v : Euc n₂} (hv : v ≠ 0)
    (hnorm : ∀ g : Euc (n₁ + n₂) →ₗ[ℝ] ℝ, IsOutwardNormal Q w g →
      let g_ker : Euc n₂ →ₗ[ℝ] ℝ := g.comp ((LinearMap.ker π).subtype.comp ι.toLinearMap)
      (g_ker = 0 → g (σ u) < 0) ∧ (g_ker ≠ 0 → g_ker v < 0)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      Illuminates Q (ε • σ u + (ι v).1) w := by
  have hdir_ne : ∀ ε : ℝ, 0 < ε → ε • σ u + (ι v).1 ≠ 0 := by
    intro ε hε heq
    have h1 := congrArg π heq
    simp only [map_add, map_smul, map_zero, hπσ, LinearMap.mem_ker.mp (ι v).2, add_zero] at h1
    exact (smul_ne_zero hε.ne' hu) h1
  by_cases hint : w ∈ interior Q
  · exact ⟨1, one_pos, fun ε hε _ => illuminates_of_mem_interior (hdir_ne ε hε) hint⟩
  have hfr : w ∈ frontier Q := by rw [hQ.frontier_eq_sdiff]; exact ⟨hw, hint⟩
  let S : Set (Euc (n₁ + n₂)) :=
    {y : Euc (n₁ + n₂) | ‖y‖ = 1 ∧ (∀ q ∈ Q, inner ℝ y q ≤ inner ℝ y w) ∧
      0 ≤ inner ℝ y (σ u)}
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {y : Euc (n₁ + n₂) | ‖y‖ = 1} :=
      isClosed_eq continuous_norm continuous_const
    have h2 : IsClosed {y : Euc (n₁ + n₂) | ∀ q ∈ Q, inner ℝ y q ≤ inner ℝ y w} := by
      have : {y : Euc (n₁ + n₂) | ∀ q ∈ Q, inner ℝ y q ≤ inner ℝ y w} =
          ⋂ q ∈ Q, {y : Euc (n₁ + n₂) | inner ℝ y q ≤ inner ℝ y w} := by ext; simp
      rw [this]
      exact isClosed_biInter fun q _ =>
        isClosed_le (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
    have h3 : IsClosed {y : Euc (n₁ + n₂) | (0 : ℝ) ≤ inner ℝ y (σ u)} :=
      isClosed_le continuous_const (continuous_id.inner continuous_const)
    exact h1.inter (h2.inter h3)
  have hS_compact : IsCompact S :=
    (isCompact_sphere (0 : Euc (n₁ + n₂)) 1).of_isClosed_subset hS_closed (fun y hy => by
      simpa [Metric.mem_sphere] using hy.1)
  have hS_neg : ∀ y ∈ S, inner ℝ y (ι v).1 < 0 := by
    intro y hy
    let g : Euc (n₁ + n₂) →ₗ[ℝ] ℝ := (innerSL ℝ y).toLinearMap
    have hg_ne : g ≠ 0 := by
      intro h0
      have hgy : g y = 0 := by rw [h0]; rfl
      have h1 : inner ℝ y y = 1 := by rw [real_inner_self_eq_norm_sq, hy.1, one_pow]
      change inner ℝ y y = 0 at hgy
      linarith
    have hg_out : IsOutwardNormal Q w g := ⟨hw, hg_ne, fun q hq => hy.2.1 q hq⟩
    have hng := hnorm g hg_out
    have hker_ne : g.comp ((LinearMap.ker π).subtype.comp ι.toLinearMap) ≠ 0 := by
      intro h0
      have hlt : g (σ u) < 0 := hng.1 h0
      have hge : 0 ≤ g (σ u) := hy.2.2
      linarith
    exact hng.2 hker_ne
  have hex_ε : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ y ∈ S, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      inner ℝ y (ε • σ u + (ι v).1) < 0 := by
    by_cases hSne : S.Nonempty
    · obtain ⟨y₀, hy₀S, hy₀_max⟩ :=
        hS_compact.exists_isMaxOn hSne
          (show ContinuousOn (fun y : Euc (n₁ + n₂) => inner ℝ y (ι v).1) S from
            (continuous_id.inner continuous_const).continuousOn)
      have hm_pos : 0 < -inner ℝ y₀ (ι v).1 := neg_pos.mpr (hS_neg y₀ hy₀S)
      let m : ℝ := -inner ℝ y₀ (ι v).1
      let M : ℝ := ‖σ u‖ + 1
      have hM_pos : 0 < M := by dsimp [M]; positivity
      refine ⟨m / M, by positivity, fun y hy ε hε0 hε => ?_⟩
      have h1 : inner ℝ y (ι v).1 ≤ -m := by
        have hle : inner ℝ y (ι v).1 ≤ inner ℝ y₀ (ι v).1 := hy₀_max hy
        dsimp [m]; linarith
      have h2 : inner ℝ y (σ u) ≤ ‖σ u‖ := by
        calc inner ℝ y (σ u) ≤ ‖y‖ * ‖σ u‖ := real_inner_le_norm y (σ u)
          _ = ‖σ u‖ := by rw [hy.1, one_mul]
      rw [inner_add_right, inner_smul_right]
      have h3 : ε * inner ℝ y (σ u) < m := by
        calc ε * inner ℝ y (σ u) ≤ ε * ‖σ u‖ := mul_le_mul_of_nonneg_left h2 hε0.le
          _ < ε * M := by dsimp [M]; nlinarith
          _ < (m / M) * M := by nlinarith
          _ = m := div_mul_cancel₀ m hM_pos.ne'
      linarith
    · refine ⟨1, one_pos, fun y hy => absurd ⟨y, hy⟩ hSne⟩
  obtain ⟨ε₀, hε₀_pos, hε₀_spec⟩ := hex_ε
  refine ⟨ε₀, hε₀_pos, fun ε hε0 hε => ?_⟩
  rw [illuminates_iff_forall_outwardNormal_neg hQ hfr (hdir_ne ε hε0)]
  intro g hg
  let y : Euc (n₁ + n₂) := (InnerProductSpace.toDual ℝ (Euc (n₁ + n₂))).symm g.toContinuousLinearMap
  have hy_eq : ∀ z, g z = inner ℝ y z := fun z => by
    have h1 := congrArg (fun f : Euc (n₁ + n₂) →L[ℝ] ℝ => f z)
      ((InnerProductSpace.toDual ℝ (Euc (n₁ + n₂))).apply_symm_apply g.toContinuousLinearMap)
    simpa [y, InnerProductSpace.toDual_apply_apply] using h1.symm
  have hy_ne : y ≠ 0 := by
    intro h0
    apply hg.2.1
    ext z; rw [hy_eq, h0, inner_zero_left]; rfl
  have hny_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
  let y' : Euc (n₁ + n₂) := ‖y‖⁻¹ • y
  have hy'_norm : ‖y'‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hny_pos), inv_mul_cancel₀ hny_pos.ne']
  have hy'_max : ∀ q ∈ Q, inner ℝ y' q ≤ inner ℝ y' w := by
    intro q hq
    simp only [y', inner_smul_left, RCLike.conj_to_real]
    exact mul_le_mul_of_nonneg_left (by rw [← hy_eq, ← hy_eq]; exact hg.2.2 q hq)
      (inv_pos.mpr hny_pos).le
  have hneg' : inner ℝ y' (ε • σ u + (ι v).1) < 0 := by
    by_cases hsu : 0 ≤ inner ℝ y' (σ u)
    · exact hε₀_spec y' ⟨hy'_norm, hy'_max, hsu⟩ ε hε0 hε
    · push Not at hsu
      have hv_le : inner ℝ y' (ι v).1 ≤ 0 := by
        have hng := hnorm g hg
        by_cases hker : g.comp ((LinearMap.ker π).subtype.comp ι.toLinearMap) = 0
        · have h0 : g (ι v).1 = 0 := congrArg (fun f => f v) hker
          have : inner ℝ y (ι v).1 = 0 := by rw [← hy_eq]; exact h0
          simp [y', inner_smul_left, this]
        · have hlt : g (ι v).1 < 0 := hng.2 hker
          have : inner ℝ y (ι v).1 < 0 := by rw [← hy_eq]; exact hlt
          simp only [y', inner_smul_left, RCLike.conj_to_real]
          exact (mul_neg_of_pos_of_neg (inv_pos.mpr hny_pos) this).le
      rw [inner_add_right, inner_smul_right]
      nlinarith
  rw [hy_eq]
  have heq : inner ℝ y (ε • σ u + (ι v).1) = ‖y‖ * inner ℝ y' (ε • σ u + (ι v).1) := by
    simp only [y', inner_smul_left, RCLike.conj_to_real]
    rw [← mul_assoc, mul_inv_cancel₀ hny_pos.ne', one_mul]
  rw [heq]
  exact mul_neg_of_pos_of_neg hny_pos hneg'

lemma marked_of_normalFanComposition {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    {Q : Set (Euc (n₁ + n₂))} {B' : Set (Euc n₁)} {A : Set (Euc n₂)}
    (hcomp : IsNormalFanComposition Q B' A)
    {zB eB zA eA : ℕ}
    (hMB : MarkedTwoColorCover B' zB eB) (hMA : MarkedTwoColorCover A zA eA) :
    ∃ zQ eQ : ℕ, MarkedTwoColorCover Q zQ eQ ∧
      (vertSet Q).ncard = (vertSet B').ncard * (vertSet A).ncard ∧
      zQ = (vertSet A).ncard * zB + (vertSet B').ncard * zA ∧
      eQ = (vertSet A).ncard * eB + (vertSet B').ncard * eA := by
  have : Nontrivial (Euc n₁) := by
    refine ⟨⟨0, WithLp.toLp 2 (Pi.single ⟨0, hn₁⟩ (1 : ℝ)), fun h => ?_⟩⟩
    have := congrArg (fun v : Euc n₁ => v ⟨0, hn₁⟩) h; simp at this
  have : Nontrivial (Euc n₂) := by
    refine ⟨⟨0, WithLp.toLp 2 (Pi.single ⟨0, hn₂⟩ (1 : ℝ)), fun h => ?_⟩⟩
    have := congrArg (fun v : Euc n₂ => v ⟨0, hn₂⟩) h; simp at this
  obtain ⟨hQ, hQpoly, hB, hBpoly, hA, hApoly, π, ι, hπ, hπQ, hvert_proj, hfib_nf⟩ := hcomp
  letI : Fintype (vertSet Q) := hQpoly.extremePoints_finite.fintype
  letI : Fintype (vertSet B') := hBpoly.extremePoints_finite.fintype
  letI : Fintype (vertSet A) := hApoly.extremePoints_finite.fintype
  -- Right inverse `σ` of `π`
  obtain ⟨σ, hσ_comp⟩ := LinearMap.exists_rightInverse_of_surjective π (LinearMap.range_eq_top.mpr hπ)
  have hπσ : ∀ x : Euc n₁, π (σ x) = x := fun x => congrArg (fun f => f x) hσ_comp
  -- For each `p : vertSet B'`, choose basepoint `z₀ p` and fiber normal-fan vertex equivalence `φ p`.
  have hfib_data : ∀ p : vertSet B',
      ∃ (z₀ : Euc (n₁ + n₂)) (_hz₀ : z₀ ∈ fiber π Q p.1),
        IsConvexBody (ι ⁻¹' fiberInKer π Q z₀) ∧
        IsPolytope (ι ⁻¹' fiberInKer π Q z₀) ∧
        HasSameNormalFan (ι ⁻¹' fiberInKer π Q z₀) A := by
    intro p
    obtain ⟨z₀, hz₀, hbody, hnf⟩ := hfib_nf p.1 p.2
    -- Show `fiber π Q p.1` is an exposed face of `Q`, hence a polytope, hence `ι ⁻¹' fiberInKer` is a polytope!
    obtain ⟨_, gp, hgp⟩ := (exposedFace_singleton_iff_mem_vertSet hB hBpoly p.1).mpr p.2
    let Gp : Euc (n₁ + n₂) →ₗ[ℝ] ℝ := gp.comp π
    have hF_eq : fiber π Q p.1 = expFace Q Gp := by
      ext x
      simp only [fiber, expFace, Gp, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_setOf_eq, LinearMap.comp_apply]
      constructor
      · rintro ⟨hxQ, hπx⟩
        refine ⟨hxQ, fun y hyQ => ?_⟩
        have hp_in : p.1 ∈ {x ∈ B' | ∀ y ∈ B', gp y ≤ gp x} := by rw [← hgp]; exact Set.mem_singleton _
        rw [hπx]; exact hp_in.2 (π y) (hπQ ▸ Set.mem_image_of_mem π hyQ)
      · rintro ⟨hxQ, hmax⟩
        refine ⟨hxQ, ?_⟩
        have hπx_in : π x ∈ {x ∈ B' | ∀ y ∈ B', gp y ≤ gp x} := by
          refine ⟨hπQ ▸ Set.mem_image_of_mem π hxQ, fun y hyB => ?_⟩
          rw [← hπQ] at hyB
          obtain ⟨q, hqQ, rfl⟩ := hyB
          exact hmax q hqQ
        rw [← hgp] at hπx_in
        exact Set.mem_singleton_iff.mp hπx_in
    have hF_exp : IsExposedFace Q (fiber π Q p.1) := hF_eq ▸ expFace_isExposed Q Gp
    have hF_hull := (exposedFace_isPolytope_and_verts hQpoly hF_exp).1
    have hfin_F : (vertSet Q ∩ fiber π Q p.1).Finite :=
      hQpoly.extremePoints_finite.subset Set.inter_subset_left
    let S_F : Finset (Euc (n₁ + n₂)) := hfin_F.toFinset
    have hSF_hull : fiber π Q p.1 = convexHull ℝ (S_F : Set (Euc (n₁ + n₂))) := by
      rw [hfin_F.coe_toFinset]; exact hF_hull
    -- Affine map sending `x ∈ fiber π Q p.1` to `ι.symm ⟨x - z₀, ...⟩`
    let projKer : Euc (n₁ + n₂) →ₗ[ℝ] LinearMap.ker π :=
      LinearMap.codRestrict (LinearMap.ker π) (LinearMap.id - σ.comp π) (fun x => by
        simp [LinearMap.mem_ker, hπσ])
    let affMap : Euc (n₁ + n₂) →ᵃ[ℝ] Euc n₂ :=
      (ι.symm.toLinearMap.comp projKer).toAffineMap.comp (AffineMap.const ℝ _ (-z₀) + AffineMap.id ℝ _)
    have hA'_poly : IsPolytope (ι ⁻¹' fiberInKer π Q z₀) := by
      refine ⟨S_F.image affMap, ?_⟩
      rw [Finset.coe_image, ← AffineMap.image_convexHull, ← hSF_hull]
      ext a
      constructor
      · intro ha
        refine ⟨z₀ + (ι a).1, ?_, ?_⟩
        · refine ⟨ha, ?_⟩
          change π (z₀ + (ι a).1) = p.1
          rw [map_add, LinearMap.mem_ker.mp (ι a).2, add_zero, hz₀.2]
        · have hsub : z₀ + (ι a).1 - z₀ = (ι a).1 := add_sub_cancel_left z₀ (ι a).1
          have hker : projKer (z₀ + (ι a).1 - z₀) = ι a := by
            apply Subtype.ext
            simp [projKer, hsub, LinearMap.mem_ker.mp (ι a).2]
          change ι.symm (projKer (-z₀ + (z₀ + (ι a).1))) = a
          rw [show -z₀ + (z₀ + (ι a).1) = z₀ + (ι a).1 - z₀ by abel, hker]
          simp
      · rintro ⟨x, hxF, rfl⟩
        have hker_x : x - z₀ ∈ LinearMap.ker π := by
          rw [LinearMap.mem_ker, map_sub, hxF.2, hz₀.2, sub_self]
        have hproj_eq : projKer (-z₀ + x) = ⟨x - z₀, hker_x⟩ := by
          apply Subtype.ext
          change (-z₀ + x) - σ (π (-z₀ + x)) = x - z₀
          rw [show -z₀ + x = x - z₀ by abel, map_sub, hxF.2, hz₀.2, sub_self, map_zero, sub_zero]
        change z₀ + (ι (ι.symm (projKer (-z₀ + x)))).1 ∈ Q
        rw [hproj_eq, LinearIsometryEquiv.apply_symm_apply]
        simpa [add_sub_cancel] using hxF.1
    exact ⟨z₀, hz₀, hbody, hA'_poly, hnf⟩
  choose z₀ hz₀ hA'_body hA'_poly hA'_nf using hfib_data
  have hφ_ex : ∀ p : vertSet B',
      ∃ φ : vertSet (ι ⁻¹' fiberInKer π Q (z₀ p)) ≃ vertSet A,
        ∀ (a' : vertSet (ι ⁻¹' fiberInKer π Q (z₀ p))) (g : Euc n₂ →ₗ[ℝ] ℝ),
          a'.1 ∈ expFace (ι ⁻¹' fiberInKer π Q (z₀ p)) g ↔ (φ a').1 ∈ expFace A g :=
    fun p => hasSameNormalFan_vertEquiv (hA'_body p) (hA'_poly p) hA hApoly (hA'_nf p)
  choose φ hφ using hφ_ex
  -- Bijection `eVert : vertSet Q ≃ vertSet B' × vertSet A`
  have hmem_fib_vert : ∀ q : vertSet Q,
      let p : vertSet B' := ⟨π q.1, hvert_proj q.1 q.2⟩
      ι.symm ⟨q.1 - z₀ p, by rw [LinearMap.mem_ker, map_sub, (hz₀ p).2, sub_self]⟩ ∈
        vertSet (ι ⁻¹' fiberInKer π Q (z₀ p)) := by
    intro q p
    let a' : Euc n₂ := ι.symm ⟨q.1 - z₀ p, by rw [LinearMap.mem_ker, map_sub, (hz₀ p).2, sub_self]⟩
    have ha'_eq : z₀ p + (ι a').1 = q.1 := by
      simp [a']
    refine ⟨by change z₀ p + (ι a').1 ∈ Q; rw [ha'_eq]; exact q.2.1, ?_⟩
    intro x hx y hy hseg
    have hxq : z₀ p + (ι x).1 ∈ Q := hx
    have hyq : z₀ p + (ι y).1 ∈ Q := hy
    have hsegQ : q.1 ∈ openSegment ℝ (z₀ p + (ι x).1) (z₀ p + (ι y).1) := by
      rcases hseg with ⟨s, t, hs, ht, hst, hcomb⟩
      refine ⟨s, t, hs, ht, hst, ?_⟩
      rw [← ha'_eq, show a' = s • x + t • y from hcomb.symm, smul_add, smul_add]
      have hlin : (ι (s • x + t • y)).1 = s • (ι x).1 + t • (ι y).1 := by
        simp [map_add, map_smul]
      rw [hlin]
      have hz : s • z₀ p + t • z₀ p = z₀ p := by rw [← add_smul, hst, one_smul]
      calc s • z₀ p + s • (ι x).1 + (t • z₀ p + t • (ι y).1)
          = (s • z₀ p + t • z₀ p) + (s • (ι x).1 + t • (ι y).1) := by abel
        _ = z₀ p + (s • (ι x).1 + t • (ι y).1) := by rw [hz]
    have hxy := q.2.2 hxq hyq hsegQ
    have h1 : (ι x).1 = (ι a').1 := add_left_cancel (hxy.trans ha'_eq.symm)
    exact ι.injective (Subtype.ext h1)
  have hlift_vert : ∀ (p : vertSet B') (a' : vertSet (ι ⁻¹' fiberInKer π Q (z₀ p))),
      z₀ p + (ι a'.1).1 ∈ vertSet Q := by
    intro p a'
    refine ⟨a'.2.1, ?_⟩
    intro x hx y hy hseg
    have hπw : π (z₀ p + (ι a'.1).1) = p.1 := by
      rw [map_add, (hz₀ p).2, LinearMap.mem_ker.mp (ι a'.1).2, add_zero]
    have hsegB : p.1 ∈ openSegment ℝ (π x) (π y) := by
      rcases hseg with ⟨s, t, hs, ht, hst, hcomb⟩
      exact ⟨s, t, hs, ht, hst, by rw [← map_smul, ← map_smul, ← map_add, hcomb, hπw]⟩
    have hπx : π x = p.1 := p.2.2 (hπQ ▸ Set.mem_image_of_mem π hx) (hπQ ▸ Set.mem_image_of_mem π hy) hsegB
    have hπy : π y = p.1 := p.2.2 (hπQ ▸ Set.mem_image_of_mem π hy) (hπQ ▸ Set.mem_image_of_mem π hx)
      (openSegment_symm ℝ (π x) (π y) ▸ hsegB)
    have hkx : x - z₀ p ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker, map_sub, hπx, (hz₀ p).2, sub_self]
    have hky : y - z₀ p ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker, map_sub, hπy, (hz₀ p).2, sub_self]
    let x' : Euc n₂ := ι.symm ⟨x - z₀ p, hkx⟩
    let y' : Euc n₂ := ι.symm ⟨y - z₀ p, hky⟩
    have hx' : x' ∈ ι ⁻¹' fiberInKer π Q (z₀ p) := by
      change z₀ p + (ι x').1 ∈ Q; simp [x', hx]
    have hy' : y' ∈ ι ⁻¹' fiberInKer π Q (z₀ p) := by
      change z₀ p + (ι y').1 ∈ Q; simp [y', hy]
    have hseg' : a'.1 ∈ openSegment ℝ x' y' := by
      rcases hseg with ⟨s, t, hs, ht, hst, hcomb⟩
      refine ⟨s, t, hs, ht, hst, ?_⟩
      apply ι.injective; apply Subtype.ext
      have h1 : (ι (s • x' + t • y')).1 = s • (x - z₀ p) + t • (y - z₀ p) := by
        simp [map_add, map_smul, x', y']
      rw [h1]
      have h2 : s • (x - z₀ p) + t • (y - z₀ p) = (s • x + t • y) - z₀ p := by
        rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hst, one_smul]
      rw [h2, hcomb, add_sub_cancel_left]
    have hxy' : x' = a'.1 := a'.2.2 hx' hy' hseg'
    have hsub_eq : x - z₀ p = (ι a'.1).1 := by
      have h := congrArg (fun u => (ι u).1) hxy'
      simpa [x'] using h
    calc x = z₀ p + (x - z₀ p) := (add_sub_cancel (z₀ p) x).symm
      _ = z₀ p + (ι a'.1).1 := by rw [hsub_eq]
  let toPA : vertSet Q → vertSet B' × vertSet A := fun q =>
    let p : vertSet B' := ⟨π q.1, hvert_proj q.1 q.2⟩
    (p, φ p ⟨ι.symm ⟨q.1 - z₀ p, by rw [LinearMap.mem_ker, map_sub, (hz₀ p).2, sub_self]⟩,
      hmem_fib_vert q⟩)
  let ofPA : vertSet B' × vertSet A → vertSet Q := fun pa =>
    ⟨z₀ pa.1 + (ι ((φ pa.1).symm pa.2).1).1, hlift_vert pa.1 ((φ pa.1).symm pa.2)⟩
  have heVert_left : Function.LeftInverse ofPA toPA := by
    intro q
    apply Subtype.ext
    dsimp only [ofPA, toPA]
    rw [Equiv.symm_apply_apply]
    simp
  have heVert_right : Function.RightInverse ofPA toPA := by
    rintro ⟨p, a⟩
    dsimp only [ofPA, toPA]
    have hp_eq : (⟨π (z₀ p + (ι ((φ p).symm a).1).1),
        hvert_proj _ (hlift_vert p ((φ p).symm a))⟩ : vertSet B') = p := by
      apply Subtype.ext
      change π (z₀ p + (ι ((φ p).symm a).1).1) = p.1
      rw [map_add, (hz₀ p).2, LinearMap.mem_ker.mp (ι ((φ p).symm a).1).2, add_zero]
    refine Prod.ext hp_eq ?_
    have h4 : ∀ (p' : vertSet B') (_ : p' = p)
        (hker' : z₀ p + (ι ((φ p).symm a).1).1 - z₀ p' ∈ LinearMap.ker π)
        (hmem' : ι.symm ⟨z₀ p + (ι ((φ p).symm a).1).1 - z₀ p', hker'⟩ ∈ vertSet (ι ⁻¹' fiberInKer π Q (z₀ p'))),
        φ p' ⟨ι.symm ⟨z₀ p + (ι ((φ p).symm a).1).1 - z₀ p', hker'⟩, hmem'⟩ = a := by
      intro p' hp' hker' hmem'
      subst hp'
      have heq : (⟨ι.symm ⟨z₀ p' + (ι ((φ p').symm a).1).1 - z₀ p', hker'⟩, hmem'⟩ :
          vertSet (ι ⁻¹' fiberInKer π Q (z₀ p'))) = (φ p').symm a := by
        apply Subtype.ext
        change ι.symm ⟨z₀ p' + (ι ((φ p').symm a).1).1 - z₀ p', hker'⟩ = ((φ p').symm a).1
        have : (⟨z₀ p' + (ι ((φ p').symm a).1).1 - z₀ p', hker'⟩ : LinearMap.ker π) = ι ((φ p').symm a).1 := by
          apply Subtype.ext; simp
        rw [this]; simp
      rw [heq]; exact Equiv.apply_symm_apply (φ p') a
    exact h4 _ hp_eq _ _
  let eVert : vertSet Q ≃ vertSet B' × vertSet A := ⟨toPA, ofPA, heVert_left, heVert_right⟩
  have hncard_Q : (vertSet Q).ncard = (vertSet B').ncard * (vertSet A).ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_congr eVert, Fintype.card_prod]
  -- Unpack marked covers of `B'` and `A`
  obtain ⟨vColB, vDirB, ZB, eColB, eDirB, hZB_card, hvB, hnvB⟩ := hMB
  obtain ⟨vColA, vDirA, ZA, eColA, eDirA, hZA_card, hvA, hnvA⟩ := hMA
  -- Helper: outward normal `g` of `Q` at `q ∈ vertSet Q` induces outward normals on `B'` and `A`
  have hnorm_at_vert : ∀ (q : vertSet Q) (g : Euc (n₁ + n₂) →ₗ[ℝ] ℝ),
      IsOutwardNormal Q q.1 g →
      let g_ker : Euc n₂ →ₗ[ℝ] ℝ := g.comp ((LinearMap.ker π).subtype.comp ι.toLinearMap)
      (g_ker = 0 → ∀ u : Euc n₁, Illuminates B' u (eVert q).1.1 → g (σ u) < 0) ∧
      (g_ker ≠ 0 → ∀ v : Euc n₂, Illuminates A v (eVert q).2.1 → g_ker v < 0) := by
    intro q g hg g_ker
    have hq_eq : q = ofPA (eVert q) := (heVert_left q).symm
    set p : vertSet B' := (eVert q).1
    set a : vertSet A := (eVert q).2
    have hq1 : q.1 = z₀ p + (ι ((φ p).symm a).1).1 := congrArg Subtype.val hq_eq
    have hπq : π q.1 = p.1 := by rw [hq1, map_add, (hz₀ p).2, LinearMap.mem_ker.mp (ι _).2, add_zero]
    constructor
    · intro hker0 u hu
      -- `g` vanishes on `ker π`, so `g = gB ∘ π` for `gB := g ∘ σ`
      let gB : Euc n₁ →ₗ[ℝ] ℝ := g.comp σ
      have hg_fac : ∀ x : Euc (n₁ + n₂), g x = gB (π x) := by
        intro x
        have hkx : x - σ (π x) ∈ LinearMap.ker π := by
          rw [LinearMap.mem_ker, map_sub, hπσ, sub_self]
        let a_x : Euc n₂ := ι.symm ⟨x - σ (π x), hkx⟩
        have h0 : g (x - σ (π x)) = 0 := by
          have := congrArg (fun f => f a_x) hker0
          simpa [g_ker, a_x] using this
        rw [map_sub] at h0
        change g x = g (σ (π x))
        linarith
      have hgB_ne : gB ≠ 0 := by
        intro h0; apply hg.2.1; ext x; rw [hg_fac, h0]; rfl
      have hgB_out : IsOutwardNormal B' p.1 gB := by
        refine ⟨p.2.1, hgB_ne, fun y hyB => ?_⟩
        rw [← hπQ] at hyB
        obtain ⟨x, hxQ, rfl⟩ := hyB
        rw [← hg_fac x, ← hπq, ← hg_fac q.1]
        exact hg.2.2 x hxQ
      exact (illuminates_iff_forall_outwardNormal_neg hB (hB.extremePoints_subset_frontier p.2) hu.1).mp
        hu gB hgB_out
    · intro hker_ne v hv
      have ha'_in : ((φ p).symm a).1 ∈ expFace (ι ⁻¹' fiberInKer π Q (z₀ p)) g_ker := by
        refine ⟨((φ p).symm a).2.1, fun y hy => ?_⟩
        have hle := hg.2.2 (z₀ p + (ι y).1) hy
        rw [hq1, map_add, map_add] at hle
        change g (ι y).1 ≤ g (ι ((φ p).symm a).1).1
        linarith
      have ha_in : a.1 ∈ expFace A g_ker := by
        have h := (hφ p ((φ p).symm a) g_ker).mp ha'_in
        rwa [Equiv.apply_symm_apply] at h
      have hgker_out : IsOutwardNormal A a.1 g_ker := ⟨ha_in.1, hker_ne, ha_in.2⟩
      exact (illuminates_iff_forall_outwardNormal_neg hA (hA.extremePoints_subset_frontier a.2) hv.1).mp
        hv g_ker hgker_out
  -- Helper: outward normal at a midpoint `m = (1/2) • (q₁.1 + q₂.1)`
  have hnorm_at_mid_diff : ∀ (q₁ q₂ : vertSet Q), (eVert q₁).1 ≠ (eVert q₂).1 →
      ∀ (u : Euc n₁), Illuminates B' u ((1 / 2 : ℝ) • ((eVert q₁).1.1 + (eVert q₂).1.1)) →
      ∀ (v : Euc n₂), Illuminates A v (eVert q₁).2.1 →
      ∀ g : Euc (n₁ + n₂) →ₗ[ℝ] ℝ, IsOutwardNormal Q ((1 / 2 : ℝ) • (q₁.1 + q₂.1)) g →
        let g_ker : Euc n₂ →ₗ[ℝ] ℝ := g.comp ((LinearMap.ker π).subtype.comp ι.toLinearMap)
        (g_ker = 0 → g (σ u) < 0) ∧ (g_ker ≠ 0 → g_ker v < 0) := by
    intro q₁ q₂ hne u hu v hv g hg g_ker
    have hq₁_max : g q₁.1 = g ((1 / 2 : ℝ) • (q₁.1 + q₂.1)) := by
      have h1 := hg.2.2 q₁.1 q₁.2.1
      have h2 := hg.2.2 q₂.1 q₂.2.1
      have hm : g ((1 / 2 : ℝ) • (q₁.1 + q₂.1)) = (1 / 2 : ℝ) * (g q₁.1 + g q₂.1) := by
        rw [map_smul, map_add, smul_eq_mul]
      linarith
    have hg_q₁ : IsOutwardNormal Q q₁.1 g := ⟨q₁.2.1, hg.2.1, fun y hy => hq₁_max ▸ hg.2.2 y hy⟩
    constructor
    · intro hker0
      let gB : Euc n₁ →ₗ[ℝ] ℝ := g.comp σ
      have hg_fac : ∀ x : Euc (n₁ + n₂), g x = gB (π x) := by
        intro x
        have hkx : x - σ (π x) ∈ LinearMap.ker π := by
          rw [LinearMap.mem_ker, map_sub, hπσ, sub_self]
        let a_x : Euc n₂ := ι.symm ⟨x - σ (π x), hkx⟩
        have h0 : g (x - σ (π x)) = 0 := by
          have := congrArg (fun f => f a_x) hker0
          simpa [g_ker, a_x] using this
        rw [map_sub] at h0
        change g x = g (σ (π x)); linarith
      have hgB_ne : gB ≠ 0 := by
        intro h0; apply hg.2.1; ext x; rw [hg_fac, h0]; rfl
      have hπq₁ : π q₁.1 = (eVert q₁).1.1 := rfl
      have hπq₂ : π q₂.1 = (eVert q₂).1.1 := rfl
      set mB : Euc n₁ := (1 / 2 : ℝ) • ((eVert q₁).1.1 + (eVert q₂).1.1)
      have hπm : π ((1 / 2 : ℝ) • (q₁.1 + q₂.1)) = mB := by
        rw [map_smul, map_add, hπq₁, hπq₂]
      have hmB_in : mB ∈ B' := hπQ ▸ hπm ▸ Set.mem_image_of_mem π hg.1
      have hgB_out : IsOutwardNormal B' mB gB := by
        refine ⟨hmB_in, hgB_ne, fun y hyB => ?_⟩
        rw [← hπQ] at hyB
        obtain ⟨x, hxQ, rfl⟩ := hyB
        rw [← hg_fac x, ← hπm, ← hg_fac]
        exact hg.2.2 x hxQ
      have hmB_fr : mB ∈ frontier B' := by
        rw [hB.frontier_eq_sdiff]
        exact ⟨hmB_in, not_mem_interior_of_outwardNormal hgB_out⟩
      exact (illuminates_iff_forall_outwardNormal_neg hB hmB_fr hu.1).mp hu gB hgB_out
    · intro hker_ne
      exact (hnorm_at_vert q₁ g hg_q₁).2 hker_ne v hv
  have hnorm_at_mid_same : ∀ (q₁ q₂ : vertSet Q), (eVert q₁).1 = (eVert q₂).1 →
      ∀ (u : Euc n₁), Illuminates B' u (eVert q₁).1.1 →
      ∀ (v : Euc n₂), Illuminates A v ((1 / 2 : ℝ) • ((eVert q₁).2.1 + (eVert q₂).2.1)) →
      ∀ g : Euc (n₁ + n₂) →ₗ[ℝ] ℝ, IsOutwardNormal Q ((1 / 2 : ℝ) • (q₁.1 + q₂.1)) g →
        let g_ker : Euc n₂ →ₗ[ℝ] ℝ := g.comp ((LinearMap.ker π).subtype.comp ι.toLinearMap)
        (g_ker = 0 → g (σ u) < 0) ∧ (g_ker ≠ 0 → g_ker v < 0) := by
    intro q₁ q₂ hsame u hu v hv g hg g_ker
    have hm_eq : g ((1 / 2 : ℝ) • (q₁.1 + q₂.1)) = (1 / 2 : ℝ) * (g q₁.1 + g q₂.1) := by
      rw [map_smul, map_add, smul_eq_mul]
    have hq₁_max : g q₁.1 = g ((1 / 2 : ℝ) • (q₁.1 + q₂.1)) := by
      linarith [hg.2.2 q₁.1 q₁.2.1, hg.2.2 q₂.1 q₂.2.1]
    have hq₂_max : g q₂.1 = g ((1 / 2 : ℝ) • (q₁.1 + q₂.1)) := by
      linarith [hg.2.2 q₁.1 q₁.2.1, hg.2.2 q₂.1 q₂.2.1]
    have hg_q₁ : IsOutwardNormal Q q₁.1 g := ⟨q₁.2.1, hg.2.1, fun y hy => hq₁_max ▸ hg.2.2 y hy⟩
    have hg_q₂ : IsOutwardNormal Q q₂.1 g := ⟨q₂.2.1, hg.2.1, fun y hy => hq₂_max ▸ hg.2.2 y hy⟩
    constructor
    · intro hker0
      exact (hnorm_at_vert q₁ g hg_q₁).1 hker0 u hu
    · intro hker_ne
      set p : vertSet B' := (eVert q₁).1
      have ha₁_in : (eVert q₁).2.1 ∈ expFace A g_ker := by
        have hq₁_eq : q₁.1 = z₀ p + (ι ((φ p).symm (eVert q₁).2).1).1 :=
          congrArg Subtype.val (heVert_left q₁).symm
        have ha' : ((φ p).symm (eVert q₁).2).1 ∈ expFace (ι ⁻¹' fiberInKer π Q (z₀ p)) g_ker := by
          refine ⟨((φ p).symm (eVert q₁).2).2.1, fun y hy => ?_⟩
          have hle := hg_q₁.2.2 (z₀ p + (ι y).1) hy
          rw [hq₁_eq, map_add, map_add] at hle
          change g (ι y).1 ≤ g (ι ((φ p).symm (eVert q₁).2).1).1; linarith
        have h := (hφ p ((φ p).symm (eVert q₁).2) g_ker).mp ha'
        rwa [Equiv.apply_symm_apply] at h
      have ha₂_in : (eVert q₂).2.1 ∈ expFace A g_ker := by
        set p₂ : vertSet B' := (eVert q₂).1
        have hq₂_eq : q₂.1 = z₀ p₂ + (ι ((φ p₂).symm (eVert q₂).2).1).1 :=
          congrArg Subtype.val (heVert_left q₂).symm
        have ha' : ((φ p₂).symm (eVert q₂).2).1 ∈ expFace (ι ⁻¹' fiberInKer π Q (z₀ p₂)) g_ker := by
          refine ⟨((φ p₂).symm (eVert q₂).2).2.1, fun y hy => ?_⟩
          have hle := hg_q₂.2.2 (z₀ p₂ + (ι y).1) hy
          rw [hq₂_eq, map_add, map_add] at hle
          change g (ι y).1 ≤ g (ι ((φ p₂).symm (eVert q₂).2).1).1; linarith
        have h := (hφ p₂ ((φ p₂).symm (eVert q₂).2) g_ker).mp ha'
        rwa [Equiv.apply_symm_apply] at h
      set mA : Euc n₂ := (1 / 2 : ℝ) • ((eVert q₁).2.1 + (eVert q₂).2.1)
      have hmA_in : mA ∈ A := by
        have h1 : mA = (1 / 2 : ℝ) • (eVert q₁).2.1 + (1 / 2 : ℝ) • (eVert q₂).2.1 := smul_add _ _ _
        rw [h1]; exact hA.convex ha₁_in.1 ha₂_in.1 (by norm_num) (by norm_num) (by norm_num)
      have hgker_out : IsOutwardNormal A mA g_ker := by
        refine ⟨hmA_in, hker_ne, fun y hy => ?_⟩
        have h1 := ha₁_in.2 y hy
        have h2 := ha₂_in.2 y hy
        dsimp [mA]; rw [map_smul, map_add, smul_eq_mul]; linarith
      have hmA_fr : mA ∈ frontier A := by
        rw [hA.frontier_eq_sdiff]
        exact ⟨hmA_in, not_mem_interior_of_outwardNormal hgker_out⟩
      exact (illuminates_iff_forall_outwardNormal_neg hA hmA_fr hv.1).mp hv g_ker hgker_out
  -- Finite pools of base and fiber directions
  let dirB_pool : Finset (Euc n₁) :=
    Finset.univ.image vDirB ∪ Finset.univ.image eDirB
  let dirA_pool : Finset (Euc n₂) :=
    Finset.univ.image vDirA ∪ Finset.univ.image eDirA
  -- Choose a single uniform `ε > 0` working across all vertices and all vertex-pair midpoints!
  have hex_ε : ∃ ε : ℝ, 0 < ε ∧
      (∀ q : vertSet Q,
        Illuminates Q (ε • σ (vDirB (eVert q).1) + (ι (vDirA (eVert q).2)).1) q.1) ∧
      (∀ q₁ q₂ : vertSet Q, (eVert q₁).1 ≠ (eVert q₂).1 →
        ∀ u ∈ dirB_pool, Illuminates B' u ((1 / 2 : ℝ) • ((eVert q₁).1.1 + (eVert q₂).1.1)) →
        Illuminates Q (ε • σ u + (ι (vDirA (eVert q₁).2)).1) ((1 / 2 : ℝ) • (q₁.1 + q₂.1))) ∧
      (∀ q₁ q₂ : vertSet Q, (eVert q₁).1 = (eVert q₂).1 →
        ∀ v ∈ dirA_pool, Illuminates A v ((1 / 2 : ℝ) • ((eVert q₁).2.1 + (eVert q₂).2.1)) →
        Illuminates Q (ε • σ (vDirB (eVert q₁).1) + (ι v).1) ((1 / 2 : ℝ) • (q₁.1 + q₂.1))) := by
    have h1 : ∀ q : vertSet Q, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        Illuminates Q (ε • σ (vDirB (eVert q).1) + (ι (vDirA (eVert q).2)).1) q.1 := by
      intro q
      exact illuminates_comp_eventually hQ π ι σ hπσ q.2.1
        (hvB (eVert q).1).1 (hvA (eVert q).2).1
        (fun g hg => ⟨fun h0 => (hnorm_at_vert q g hg).1 h0 _ (hvB _),
          fun hne => (hnorm_at_vert q g hg).2 hne _ (hvA _)⟩)
    choose ε₁ hε₁_pos hε₁_ok using h1
    have h2 : ∀ (x : vertSet Q × vertSet Q × Euc n₁), ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ ε : ℝ, 0 < ε → ε < ε₀ →
          ((eVert x.1).1 ≠ (eVert x.2.1).1 →
            Illuminates B' x.2.2 ((1 / 2 : ℝ) • ((eVert x.1).1.1 + (eVert x.2.1).1.1)) →
            Illuminates Q (ε • σ x.2.2 + (ι (vDirA (eVert x.1).2)).1)
              ((1 / 2 : ℝ) • (x.1.1 + x.2.1.1))) := by
      rintro ⟨q₁, q₂, u⟩
      by_cases hcond : (eVert q₁).1 ≠ (eVert q₂).1 ∧
          Illuminates B' u ((1 / 2 : ℝ) • ((eVert q₁).1.1 + (eVert q₂).1.1))
      · have hmQ : (1 / 2 : ℝ) • (q₁.1 + q₂.1) ∈ Q := by
          rw [smul_add]; exact hQ.convex q₁.2.1 q₂.2.1 (by norm_num) (by norm_num) (by norm_num)
        obtain ⟨ε₀, hε₀_pos, hε₀_ok⟩ := illuminates_comp_eventually hQ π ι σ hπσ hmQ
          hcond.2.1 (hvA (eVert q₁).2).1
          (hnorm_at_mid_diff q₁ q₂ hcond.1 u hcond.2 (vDirA (eVert q₁).2) (hvA _))
        exact ⟨ε₀, hε₀_pos, fun ε hε0 hε _ _ => hε₀_ok ε hε0 hε⟩
      · exact ⟨1, one_pos, fun _ _ _ h1 h2 => absurd ⟨h1, h2⟩ hcond⟩
    choose ε₂ hε₂_pos hε₂_ok using h2
    have h3 : ∀ (x : vertSet Q × vertSet Q × Euc n₂), ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ ε : ℝ, 0 < ε → ε < ε₀ →
          ((eVert x.1).1 = (eVert x.2.1).1 →
            Illuminates A x.2.2 ((1 / 2 : ℝ) • ((eVert x.1).2.1 + (eVert x.2.1).2.1)) →
            Illuminates Q (ε • σ (vDirB (eVert x.1).1) + (ι x.2.2).1)
              ((1 / 2 : ℝ) • (x.1.1 + x.2.1.1))) := by
      rintro ⟨q₁, q₂, v⟩
      by_cases hcond : (eVert q₁).1 = (eVert q₂).1 ∧
          Illuminates A v ((1 / 2 : ℝ) • ((eVert q₁).2.1 + (eVert q₂).2.1))
      · have hmQ : (1 / 2 : ℝ) • (q₁.1 + q₂.1) ∈ Q := by
          rw [smul_add]; exact hQ.convex q₁.2.1 q₂.2.1 (by norm_num) (by norm_num) (by norm_num)
        obtain ⟨ε₀, hε₀_pos, hε₀_ok⟩ := illuminates_comp_eventually hQ π ι σ hπσ hmQ
          (hvB (eVert q₁).1).1 hcond.2.1
          (hnorm_at_mid_same q₁ q₂ hcond.1 (vDirB (eVert q₁).1) (hvB _) v hcond.2)
        exact ⟨ε₀, hε₀_pos, fun ε hε0 hε _ _ => hε₀_ok ε hε0 hε⟩
      · exact ⟨1, one_pos, fun _ _ _ h1 h2 => absurd ⟨h1, h2⟩ hcond⟩
    choose ε₃ hε₃_pos hε₃_ok using h3
    let vals : Finset ℝ :=
      {1} ∪ Finset.univ.image ε₁ ∪
        ((Finset.univ ×ˢ (Finset.univ ×ˢ dirB_pool)).image ε₂) ∪
        ((Finset.univ ×ˢ (Finset.univ ×ˢ dirA_pool)).image ε₃)
    have hvals_ne : vals.Nonempty := ⟨1, by simp [vals]⟩
    have hvals_pos : ∀ r ∈ vals, 0 < r := by
      intro r hr
      simp only [vals, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_product, Finset.mem_univ, true_and] at hr
      rcases hr with ((rfl | ⟨q, rfl⟩) | ⟨x, _, rfl⟩) | ⟨x, _, rfl⟩
      · exact one_pos
      · exact hε₁_pos q
      · exact hε₂_pos x
      · exact hε₃_pos x
    let ε : ℝ := vals.inf' hvals_ne id / 2
    have hinf_pos : 0 < vals.inf' hvals_ne id := (Finset.lt_inf'_iff hvals_ne).mpr hvals_pos
    refine ⟨ε, by positivity, ?_, ?_, ?_⟩
    · intro q
      have hle : vals.inf' hvals_ne id ≤ ε₁ q :=
        Finset.inf'_le id (by simp [vals])
      exact hε₁_ok q ε (by positivity) (by dsimp [ε]; linarith)
    · intro q₁ q₂ hne u hu_mem hu_ill
      have hle : vals.inf' hvals_ne id ≤ ε₂ (q₁, q₂, u) :=
        Finset.inf'_le id (by
          simp only [vals, Finset.mem_union, Finset.mem_image, Finset.mem_product,
            Finset.mem_univ, true_and]
          left; right; exact ⟨(q₁, q₂, u), hu_mem, rfl⟩)
      exact hε₂_ok (q₁, q₂, u) ε (by positivity) (by dsimp [ε]; linarith) hne hu_ill
    · intro q₁ q₂ hsame v hv_mem hv_ill
      have hle : vals.inf' hvals_ne id ≤ ε₃ (q₁, q₂, v) :=
        Finset.inf'_le id (by
          simp only [vals, Finset.mem_union, Finset.mem_image, Finset.mem_product,
            Finset.mem_univ, true_and]
          right; exact ⟨(q₁, q₂, v), hv_mem, rfl⟩)
      exact hε₃_ok (q₁, q₂, v) ε (by positivity) (by dsimp [ε]; linarith) hsame hv_ill
  obtain ⟨ε, hε_pos, hε_vert, hε_diff, hε_same⟩ := hex_ε
  -- Assemble the marked two-color cover of `Q`
  let vColQ : vertSet Q → Bool := fun q => Bool.xor (vColB (eVert q).1) (vColA (eVert q).2)
  let vDirQ : vertSet Q → Euc (n₁ + n₂) := fun q =>
    ε • σ (vDirB (eVert q).1) + (ι (vDirA (eVert q).2)).1
  let ZQ : Finset (vertSet Q) :=
    Finset.univ.filter (fun q => (eVert q).1 ∈ ZB ∨ (eVert q).2 ∈ ZA)
  let zQ : ℕ := (vertSet A).ncard * zB + (vertSet B').ncard * zA
  let eQ : ℕ := (vertSet A).ncard * eB + (vertSet B').ncard * eA
  have hZQ_card : ZQ.card ≤ zQ := by
    have hsub : ZQ ⊆ (Finset.univ.filter (fun q : vertSet Q => (eVert q).1 ∈ ZB)) ∪
        (Finset.univ.filter (fun q : vertSet Q => (eVert q).2 ∈ ZA)) := by
      intro q hq
      rcases (Finset.mem_filter.mp hq).2 with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    have hcard1 : (Finset.univ.filter (fun q : vertSet Q => (eVert q).1 ∈ ZB)).card =
        ZB.card * Fintype.card (vertSet A) := by
      have heq : (Finset.univ.filter (fun q : vertSet Q => (eVert q).1 ∈ ZB)) =
          (ZB ×ˢ (Finset.univ : Finset (vertSet A))).image eVert.symm := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_product, Prod.exists]
        constructor
        · intro hq
          exact ⟨(eVert q).1, (eVert q).2, ⟨hq, trivial⟩, eVert.symm_apply_apply q⟩
        · rintro ⟨p, a, ⟨hp, _⟩, rfl⟩
          simpa using hp
      rw [heq, Finset.card_image_of_injective _ eVert.symm.injective, Finset.card_product,
        Finset.card_univ]
    have hcard2 : (Finset.univ.filter (fun q : vertSet Q => (eVert q).2 ∈ ZA)).card =
        Fintype.card (vertSet B') * ZA.card := by
      have heq : (Finset.univ.filter (fun q : vertSet Q => (eVert q).2 ∈ ZA)) =
          ((Finset.univ : Finset (vertSet B')) ×ˢ ZA).image eVert.symm := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_product, Prod.exists]
        constructor
        · intro hq
          exact ⟨(eVert q).1, (eVert q).2, hq, eVert.symm_apply_apply q⟩
        · rintro ⟨p, a, ha, rfl⟩
          simpa using ha
      rw [heq, Finset.card_image_of_injective _ eVert.symm.injective, Finset.card_product,
        Finset.card_univ]
    have hncA : Fintype.card (vertSet A) = (vertSet A).ncard := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    have hncB : Fintype.card (vertSet B') = (vertSet B').ncard := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    calc ZQ.card
        ≤ (Finset.univ.filter (fun q : vertSet Q => (eVert q).1 ∈ ZB)).card +
            (Finset.univ.filter (fun q : vertSet Q => (eVert q).2 ∈ ZA)).card :=
          (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      _ = (vertSet A).ncard * ZB.card + (vertSet B').ncard * ZA.card := by
          rw [hcard1, hcard2, hncA, hncB, mul_comm ZB.card]
      _ ≤ zQ := by
          dsimp [zQ]
          exact Nat.add_le_add (Nat.mul_le_mul_left _ hZB_card) (Nat.mul_le_mul_left _ hZA_card)
  -- Index extras via `(vertSet A × Fin eB) ⊕ (vertSet B' × Fin eA) ≃ Fin eQ`
  have heQ_card : Fintype.card ((vertSet A × Fin eB) ⊕ (vertSet B' × Fin eA)) = eQ := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, eQ]
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card]
  let eIdx : Fin eQ ≃ (vertSet A × Fin eB) ⊕ (vertSet B' × Fin eA) :=
    (Fintype.equivFinOfCardEq heQ_card).symm
  let eColQ : Fin eQ → Bool := fun j =>
    match eIdx j with
    | Sum.inl (a, jB) => Bool.xor (eColB jB) (vColA a)
    | Sum.inr (p, jA) => Bool.xor (vColB p) (eColA jA)
  let eDirQ : Fin eQ → Euc (n₁ + n₂) := fun j =>
    match eIdx j with
    | Sum.inl (a, jB) => ε • σ (eDirB jB) + (ι (vDirA a)).1
    | Sum.inr (p, jA) => ε • σ (vDirB p) + (ι (eDirA jA)).1
  refine ⟨zQ, eQ, ⟨vColQ, vDirQ, ZQ, eColQ, eDirQ, hZQ_card, hε_vert, ?_⟩, hncard_Q, rfl, rfl⟩
  -- Nonvertex coverage of `Q`
  intro w hw
  by_cases hw_int : w ∈ interior Q
  · -- Any vertex direction is nonzero (since `π(ε • σ u + ι v) = ε • u ≠ 0`), so any two opposite-color?
    -- Wait: what if all vertices have the same color? Even simpler: `w` is an interior point,
    -- wait: we don't even need two colors if `w ∈ interior Q`, wait—`MarkedTwoColorCover` needs
    -- EITHER a marked vertex OR both colors! Instead, just use `exists_edge_in_minExposedFace`
    -- ONLY when `w ∈ frontier Q`? Wait: if `w ∈ interior Q`, `exists_edge_in_minExposedFace` STILL WORKS
    -- because `minExposedFace Q w = Q` and `Q` has an edge! Let's check!
    obtain ⟨q₁, q₂, hq_adj, hq₁_face, hq₂_face⟩ := exists_edge_in_minExposedFace hQ hQpoly hw.1 hw.2
    have hq_ne : q₁ ≠ q₂ := hq_adj.ne
    have hlift_mid : ∀ d : Euc (n₁ + n₂),
        Illuminates Q d ((1 / 2 : ℝ) • (q₁.1 + q₂.1)) → Illuminates Q d w :=
      fun d hd => illuminates_of_mem_interior hd.1 hw_int
    by_cases hsame : (eVert q₁).1 = (eVert q₂).1
    · have ha_ne : (eVert q₁).2 ≠ (eVert q₂).2 := fun ha =>
        hq_ne (eVert.injective (Prod.ext hsame ha))
      set mA : Euc n₂ := (1 / 2 : ℝ) • ((eVert q₁).2.1 + (eVert q₂).2.1)
      have hmA_nv : mA ∈ A \ vertSet A := by
        refine ⟨by rw [show mA = (1 / 2 : ℝ) • (eVert q₁).2.1 + (1 / 2 : ℝ) • (eVert q₂).2.1 from smul_add _ _ _]
                   exact hA.convex (eVert q₁).2.2.1 (eVert q₂).2.2.1 (by norm_num) (by norm_num) (by norm_num),
                fun hmem => ha_ne (Subtype.ext (by
                  have hseg : mA ∈ openSegment ℝ (eVert q₁).2.1 (eVert q₂).2.1 :=
                    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, (smul_add _ _ _).symm⟩
                  have h1 := hmem.2 (eVert q₁).2.2.1 (eVert q₂).2.2.1 hseg
                  have h2 := hmem.2 (eVert q₂).2.2.1 (eVert q₁).2.2.1
                    (openSegment_symm ℝ (eVert q₁).2.1 (eVert q₂).2.1 ▸ hseg)
                  exact h1.trans h2.symm))⟩
      rcases hnvA mA hmA_nv with ⟨a₀, ha₀Z, ha₀_ill⟩ | hbothA
      · left
        let q₀ : vertSet Q := eVert.symm ((eVert q₁).1, a₀)
        refine ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (by simp [q₀, ha₀Z])⟩, ?_⟩
        apply hlift_mid
        have hdir : vDirQ q₀ = ε • σ (vDirB (eVert q₁).1) + (ι (vDirA a₀)).1 := by simp [vDirQ, q₀]
        rw [hdir]
        exact hε_same q₁ q₂ hsame (vDirA a₀)
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a₀))) ha₀_ill
      · right; intro c
        rcases hbothA (Bool.xor (vColB (eVert q₁).1) c) with ⟨a₀, ha₀c, ha₀_ill⟩ | ⟨jA, hjAc, hjA_ill⟩
        · left
          let q₀ : vertSet Q := eVert.symm ((eVert q₁).1, a₀)
          refine ⟨q₀, ?_, ?_⟩
          · simp only [vColQ, q₀, Equiv.apply_symm_apply, ha₀c]
            cases vColB (eVert q₁).1 <;> cases c <;> decide
          · apply hlift_mid
            have hdir : vDirQ q₀ = ε • σ (vDirB (eVert q₁).1) + (ι (vDirA a₀)).1 := by simp [vDirQ, q₀]
            rw [hdir]
            exact hε_same q₁ q₂ hsame (vDirA a₀)
              (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a₀))) ha₀_ill
        · right
          let j : Fin eQ := eIdx.symm (Sum.inr ((eVert q₁).1, jA))
          refine ⟨j, ?_, ?_⟩
          · simp only [eColQ, j, Equiv.apply_symm_apply, hjAc]
            cases vColB (eVert q₁).1 <;> cases c <;> decide
          · apply hlift_mid
            have hdir : eDirQ j = ε • σ (vDirB (eVert q₁).1) + (ι (eDirA jA)).1 := by
              simp [eDirQ, j]
            rw [hdir]
            exact hε_same q₁ q₂ hsame (eDirA jA)
              (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ jA))) hjA_ill
    · set mB : Euc n₁ := (1 / 2 : ℝ) • ((eVert q₁).1.1 + (eVert q₂).1.1)
      have hmB_nv : mB ∈ B' \ vertSet B' := by
        refine ⟨by rw [show mB = (1 / 2 : ℝ) • (eVert q₁).1.1 + (1 / 2 : ℝ) • (eVert q₂).1.1 from smul_add _ _ _]
                   exact hB.convex (eVert q₁).1.2.1 (eVert q₂).1.2.1 (by norm_num) (by norm_num) (by norm_num),
                fun hmem => hsame (Subtype.ext (by
                  have hseg : mB ∈ openSegment ℝ (eVert q₁).1.1 (eVert q₂).1.1 :=
                    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, (smul_add _ _ _).symm⟩
                  have h1 := hmem.2 (eVert q₁).1.2.1 (eVert q₂).1.2.1 hseg
                  have h2 := hmem.2 (eVert q₂).1.2.1 (eVert q₁).1.2.1
                    (openSegment_symm ℝ (eVert q₁).1.1 (eVert q₂).1.1 ▸ hseg)
                  exact h1.trans h2.symm))⟩
      rcases hnvB mB hmB_nv with ⟨p₀, hp₀Z, hp₀_ill⟩ | hbothB
      · left
        let q₀ : vertSet Q := eVert.symm (p₀, (eVert q₁).2)
        refine ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (by simp [q₀, hp₀Z])⟩, ?_⟩
        apply hlift_mid
        have hdir : vDirQ q₀ = ε • σ (vDirB p₀) + (ι (vDirA (eVert q₁).2)).1 := by simp [vDirQ, q₀]
        rw [hdir]
        exact hε_diff q₁ q₂ hsame (vDirB p₀)
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ p₀))) hp₀_ill
      · right; intro c
        rcases hbothB (Bool.xor c (vColA (eVert q₁).2)) with ⟨p₀, hp₀c, hp₀_ill⟩ | ⟨jB, hjBc, hjB_ill⟩
        · left
          let q₀ : vertSet Q := eVert.symm (p₀, (eVert q₁).2)
          refine ⟨q₀, ?_, ?_⟩
          · simp only [vColQ, q₀, Equiv.apply_symm_apply, hp₀c]
            cases vColA (eVert q₁).2 <;> cases c <;> decide
          · apply hlift_mid
            have hdir : vDirQ q₀ = ε • σ (vDirB p₀) + (ι (vDirA (eVert q₁).2)).1 := by simp [vDirQ, q₀]
            rw [hdir]
            exact hε_diff q₁ q₂ hsame (vDirB p₀)
              (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ p₀))) hp₀_ill
        · right
          let j : Fin eQ := eIdx.symm (Sum.inl ((eVert q₁).2, jB))
          refine ⟨j, ?_, ?_⟩
          · simp only [eColQ, j, Equiv.apply_symm_apply, hjBc]
            cases vColA (eVert q₁).2 <;> cases c <;> decide
          · apply hlift_mid
            have hdir : eDirQ j = ε • σ (eDirB jB) + (ι (vDirA (eVert q₁).2)).1 := by
              simp [eDirQ, j]
            rw [hdir]
            exact hε_diff q₁ q₂ hsame (eDirB jB)
              (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ jB))) hjB_ill
  · -- `w ∈ frontier Q \ vertSet Q`
    have hw_fr : w ∈ frontier Q := by rw [hQ.frontier_eq_sdiff]; exact ⟨hw.1, hw_int⟩
    obtain ⟨q₁, q₂, hq_adj, hq₁_face, hq₂_face⟩ := exists_edge_in_minExposedFace hQ hQpoly hw.1 hw.2
    have hq_ne : q₁ ≠ q₂ := hq_adj.ne
    have hlift_mid : ∀ d : Euc (n₁ + n₂),
        Illuminates Q d ((1 / 2 : ℝ) • (q₁.1 + q₂.1)) → Illuminates Q d w := by
      intro d hd
      rw [illuminates_iff_forall_outwardNormal_neg hQ hw_fr hd.1]
      intro N hN
      let F := {y ∈ Q | ∀ z ∈ Q, N z ≤ N y}
      have hF : IsExposedFace Q F := ⟨fun _ h => h.1, N, rfl⟩
      have hq₁F : q₁.1 ∈ F := Set.mem_sInter.mp hq₁_face F ⟨hF, ⟨hw.1, hN.2.2⟩⟩
      have hq₂F : q₂.1 ∈ F := Set.mem_sInter.mp hq₂_face F ⟨hF, ⟨hw.1, hN.2.2⟩⟩
      have hm_in : (1 / 2 : ℝ) • (q₁.1 + q₂.1) ∈ Q := by
        rw [smul_add]; exact hQ.convex q₁.2.1 q₂.2.1 (by norm_num) (by norm_num) (by norm_num)
      have hNm : IsOutwardNormal Q ((1 / 2 : ℝ) • (q₁.1 + q₂.1)) N := by
        refine ⟨hm_in, hN.2.1, fun y hy => ?_⟩
        rw [map_smul, map_add, smul_eq_mul]; linarith [hq₁F.2 y hy, hq₂F.2 y hy]
      have hm_fr : (1 / 2 : ℝ) • (q₁.1 + q₂.1) ∈ frontier Q := by
        rw [hQ.frontier_eq_sdiff]; exact ⟨hm_in, not_mem_interior_of_outwardNormal hNm⟩
      exact (illuminates_iff_forall_outwardNormal_neg hQ hm_fr hd.1).mp hd N hNm
    by_cases hsame : (eVert q₁).1 = (eVert q₂).1
    · have ha_ne : (eVert q₁).2 ≠ (eVert q₂).2 := fun ha =>
        hq_ne (eVert.injective (Prod.ext hsame ha))
      set mA : Euc n₂ := (1 / 2 : ℝ) • ((eVert q₁).2.1 + (eVert q₂).2.1)
      have hmA_nv : mA ∈ A \ vertSet A := by
        refine ⟨by rw [show mA = (1 / 2 : ℝ) • (eVert q₁).2.1 + (1 / 2 : ℝ) • (eVert q₂).2.1 from smul_add _ _ _]
                   exact hA.convex (eVert q₁).2.2.1 (eVert q₂).2.2.1 (by norm_num) (by norm_num) (by norm_num),
                fun hmem => ha_ne (Subtype.ext (by
                  have hseg : mA ∈ openSegment ℝ (eVert q₁).2.1 (eVert q₂).2.1 :=
                    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, (smul_add _ _ _).symm⟩
                  have h1 := hmem.2 (eVert q₁).2.2.1 (eVert q₂).2.2.1 hseg
                  have h2 := hmem.2 (eVert q₂).2.2.1 (eVert q₁).2.2.1
                    (openSegment_symm ℝ (eVert q₁).2.1 (eVert q₂).2.1 ▸ hseg)
                  exact h1.trans h2.symm))⟩
      rcases hnvA mA hmA_nv with ⟨a₀, ha₀Z, ha₀_ill⟩ | hbothA
      · left
        let q₀ : vertSet Q := eVert.symm ((eVert q₁).1, a₀)
        refine ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (by simp [q₀, ha₀Z])⟩, ?_⟩
        apply hlift_mid
        have hdir : vDirQ q₀ = ε • σ (vDirB (eVert q₁).1) + (ι (vDirA a₀)).1 := by simp [vDirQ, q₀]
        rw [hdir]
        exact hε_same q₁ q₂ hsame (vDirA a₀)
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a₀))) ha₀_ill
      · right; intro c
        rcases hbothA (Bool.xor (vColB (eVert q₁).1) c) with ⟨a₀, ha₀c, ha₀_ill⟩ | ⟨jA, hjAc, hjA_ill⟩
        · left
          let q₀ : vertSet Q := eVert.symm ((eVert q₁).1, a₀)
          refine ⟨q₀, ?_, ?_⟩
          · simp only [vColQ, q₀, Equiv.apply_symm_apply, ha₀c]
            cases vColB (eVert q₁).1 <;> cases c <;> decide
          · apply hlift_mid
            have hdir : vDirQ q₀ = ε • σ (vDirB (eVert q₁).1) + (ι (vDirA a₀)).1 := by simp [vDirQ, q₀]
            rw [hdir]
            exact hε_same q₁ q₂ hsame (vDirA a₀)
              (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a₀))) ha₀_ill
        · right
          let j : Fin eQ := eIdx.symm (Sum.inr ((eVert q₁).1, jA))
          refine ⟨j, ?_, ?_⟩
          · simp only [eColQ, j, Equiv.apply_symm_apply, hjAc]
            cases vColB (eVert q₁).1 <;> cases c <;> decide
          · apply hlift_mid
            have hdir : eDirQ j = ε • σ (vDirB (eVert q₁).1) + (ι (eDirA jA)).1 := by
              simp [eDirQ, j]
            rw [hdir]
            exact hε_same q₁ q₂ hsame (eDirA jA)
              (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ jA))) hjA_ill
    · set mB : Euc n₁ := (1 / 2 : ℝ) • ((eVert q₁).1.1 + (eVert q₂).1.1)
      have hmB_nv : mB ∈ B' \ vertSet B' := by
        refine ⟨by rw [show mB = (1 / 2 : ℝ) • (eVert q₁).1.1 + (1 / 2 : ℝ) • (eVert q₂).1.1 from smul_add _ _ _]
                   exact hB.convex (eVert q₁).1.2.1 (eVert q₂).1.2.1 (by norm_num) (by norm_num) (by norm_num),
                fun hmem => hsame (Subtype.ext (by
                  have hseg : mB ∈ openSegment ℝ (eVert q₁).1.1 (eVert q₂).1.1 :=
                    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, (smul_add _ _ _).symm⟩
                  have h1 := hmem.2 (eVert q₁).1.2.1 (eVert q₂).1.2.1 hseg
                  have h2 := hmem.2 (eVert q₂).1.2.1 (eVert q₁).1.2.1
                    (openSegment_symm ℝ (eVert q₁).1.1 (eVert q₂).1.1 ▸ hseg)
                  exact h1.trans h2.symm))⟩
      rcases hnvB mB hmB_nv with ⟨p₀, hp₀Z, hp₀_ill⟩ | hbothB
      · left
        let q₀ : vertSet Q := eVert.symm (p₀, (eVert q₁).2)
        refine ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (by simp [q₀, hp₀Z])⟩, ?_⟩
        apply hlift_mid
        have hdir : vDirQ q₀ = ε • σ (vDirB p₀) + (ι (vDirA (eVert q₁).2)).1 := by simp [vDirQ, q₀]
        rw [hdir]
        exact hε_diff q₁ q₂ hsame (vDirB p₀)
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ p₀))) hp₀_ill
      · right; intro c
        rcases hbothB (Bool.xor c (vColA (eVert q₁).2)) with ⟨p₀, hp₀c, hp₀_ill⟩ | ⟨jB, hjBc, hjB_ill⟩
        · left
          let q₀ : vertSet Q := eVert.symm (p₀, (eVert q₁).2)
          refine ⟨q₀, ?_, ?_⟩
          · simp only [vColQ, q₀, Equiv.apply_symm_apply, hp₀c]
            cases vColA (eVert q₁).2 <;> cases c <;> decide
          · apply hlift_mid
            have hdir : vDirQ q₀ = ε • σ (vDirB p₀) + (ι (vDirA (eVert q₁).2)).1 := by simp [vDirQ, q₀]
            rw [hdir]
            exact hε_diff q₁ q₂ hsame (vDirB p₀)
              (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ p₀))) hp₀_ill
        · right
          let j : Fin eQ := eIdx.symm (Sum.inl ((eVert q₁).2, jB))
          refine ⟨j, ?_, ?_⟩
          · simp only [eColQ, j, Equiv.apply_symm_apply, hjBc]
            cases vColA (eVert q₁).2 <;> cases c <;> decide
          · apply hlift_mid
            have hdir : eDirQ j = ε • σ (eDirB jB) + (ι (vDirA (eVert q₁).2)).1 := by
              simp [eDirQ, j]
            rw [hdir]
            exact hε_diff q₁ q₂ hsame (eDirB jB)
              (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ jB))) hjB_ill

private lemma marked_of_binaryCubeTower {n : ℕ} {B : Set (Euc n)}
    (ht : IsBinaryCubeTower B) :
    ∃ z e : ℕ, MarkedTwoColorCover B z e ∧ z + e + 2 * (vertSet B).ncard ≤ 2 * 2 ^ n := by
  induction ht with
  | binary hn h => exact marked_of_binary hn h
  | cube hn h =>
    obtain ⟨hc, hM⟩ := marked_of_combinatorialCube hn h
    exact ⟨0, 0, hM, by omega⟩
  | affine e _ he ih =>
    obtain ⟨z, ex, hM, hbud⟩ := ih
    refine ⟨z, ex, ?_, ?_⟩
    · rw [← he]; exact marked_affine e hM
    · rw [← he, affine_vertex_set', Set.ncard_image_of_injective _ e.injective]; exact hbud
  | comp hn₁ hn₂ _ _ hcomp ihB ihA =>
    obtain ⟨zB, eB, hMB, hbudB⟩ := ihB
    obtain ⟨zA, eA, hMA, hbudA⟩ := ihA
    obtain ⟨zQ, eQ, hMQ, hvQ, hzQ, heQ⟩ := marked_of_normalFanComposition hn₁ hn₂ hcomp hMB hMA
    refine ⟨zQ, eQ, hMQ, ?_⟩
    rw [hvQ, hzQ, heQ, pow_add]
    zify at hbudB hbudA ⊢
    nlinarith

/-- **Part (d) of Theorem 10.1 (`thm:closed-cap`):** every binary-cube tower admits a
two-list base cover with `2 * |vert(B)| + b ≤ 2 * 2^n`. -/
theorem thm_closed_cap_part_d {n : ℕ} {B : Set (Euc n)} (ht : IsBinaryCubeTower B) :
    ∃ b : ℕ, HasTwoListBaseCover B b ∧ 2 * (vertSet B).ncard + b ≤ 2 * 2 ^ n := by
  obtain ⟨z, e, hM, hbud⟩ := marked_of_binaryCubeTower ht
  obtain ⟨b, hb_le, hcov⟩ := twoList_of_marked hM
  exact ⟨b, hcov, by omega⟩

end HadwigerChromatic.ThreeDim
