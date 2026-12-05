module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald M. Davis, "Geodesic complexity of a
   tetrahedron", arXiv:2306.11059, https://arxiv.org/abs/2306.11059. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11059.Symmetry

import all Papers.arxiv_2306_11059.ExpandedCutLocus

/-!
# Lower Bound on the Geodesic Complexity of the Regular Tetrahedron

This module formalizes Section 4 of Donald M. Davis,
*Geodesic complexity of a tetrahedron* (`arXiv:2306.11059v1`): no geodesic motion-planning
partition of `TetraOrbifold` of size `3` exists, so `3 ≤ Topology.geodesicComplexity TetraOrbifold`.

## Main declarations

- `Papers.arxiv_2306_11059.not_nonempty_geodesicMotionPlanningPartition_three`:
  `TetraOrbifold` admits no `Topology.GeodesicMotionPlanningPartition` of size `3`.
- `Papers.arxiv_2306_11059.three_le_geodesicComplexity_tetraOrbifold`:
  the normalized geodesic complexity satisfies
  `(3 : ℕ∞) ≤ Topology.geodesicComplexity TetraOrbifold`.

## Source correspondence

- `arXiv:2306.11059v1`, Section 4 (`\label{lowersec}`, `main.tex`).

## Formalization Notes

None.
-/

public section

open Filter Metric MulAction Set Topology
open scoped unitInterval

namespace Papers.arxiv_2306_11059

/-! ### Partition reindexing, isometry conjugation, and symmetrization at $(M, B_0)$ -/

private noncomputable def reindexPartition {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (P : Topology.GeodesicMotionPlanningPartition X n) (perm : Fin n ≃ Fin n) :
    Topology.GeodesicMotionPlanningPartition X n where
  sets i := P.sets (perm.symm i)
  pairwiseDisjoint := fun _ _ hij ↦ P.pairwiseDisjoint (fun h ↦ hij (perm.symm.injective h))
  iUnion_eq := by
    ext q; simp only [mem_iUnion, mem_univ, iff_true]
    have hq : q ∈ ⋃ i, P.sets i := P.iUnion_eq.symm ▸ mem_univ q
    rcases mem_iUnion.mp hq with ⟨i, hi⟩
    exact ⟨perm i, by simpa using hi⟩
  locallyCompact i := P.locallyCompact (perm.symm i)
  rules i := P.rules (perm.symm i)
  isGeodesicRule i := P.isGeodesicRule (perm.symm i)

private lemma reindexPartition_rules_apply {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (P : Topology.GeodesicMotionPlanningPartition X n) (perm : Fin n ≃ Fin n)
    {i j : Fin n} (hij : perm.symm i = j) {q : X × X} (hq : q ∈ P.sets j)
    (hq' : q ∈ (reindexPartition P perm).sets i) :
    (reindexPartition P perm).rules i ⟨q, hq'⟩ = P.rules j ⟨q, hq⟩ := by
  subst hij; rfl

private noncomputable def mapPartitionIso {n : ℕ}
    (P : Topology.GeodesicMotionPlanningPartition TetraOrbifold n)
    (e : TetraOrbifold ≃ᵢ TetraOrbifold) :
    Topology.GeodesicMotionPlanningPartition TetraOrbifold n :=
  let fInv : TetraOrbifold × TetraOrbifold → TetraOrbifold × TetraOrbifold :=
    fun q ↦ (e.symm q.1, e.symm q.2)
  let hfInv : Continuous fInv :=
    (e.symm.continuous.comp continuous_fst).prodMk (e.symm.continuous.comp continuous_snd)
  let sets' : Fin n → Set (TetraOrbifold × TetraOrbifold) := fun i ↦ fInv ⁻¹' P.sets i
  let post : C(C(I, TetraOrbifold), C(I, TetraOrbifold)) :=
    ⟨fun γ ↦ (⟨e, e.continuous⟩ : C(TetraOrbifold, TetraOrbifold)).comp γ,
      ContinuousMap.continuous_postcomp _⟩
  { sets := sets'
    pairwiseDisjoint := fun _ _ hij ↦ disjoint_left.mpr fun _ h₁ h₂ ↦
      Set.disjoint_left.mp (P.pairwiseDisjoint hij) h₁ h₂
    iUnion_eq := by
      dsimp only [sets']
      rw [← Set.preimage_iUnion, P.iUnion_eq, Set.preimage_univ]
    locallyCompact := fun i ↦ by
      have : LocallyCompactSpace (P.sets i) := P.locallyCompact i
      have hmem : ∀ p : P.sets i, (e p.1.1, e p.1.2) ∈ sets' i := fun p ↦ by
        change (e.symm (e p.1.1), e.symm (e p.1.2)) ∈ P.sets i
        simp [p.2]
      let he : sets' i ≃ₜ P.sets i :=
        { toFun := fun q ↦ ⟨fInv q.1, q.2⟩
          invFun := fun p ↦ ⟨(e p.1.1, e p.1.2), hmem p⟩
          left_inv := fun _ ↦ Subtype.ext (Prod.ext (e.apply_symm_apply _) (e.apply_symm_apply _))
          right_inv := fun _ ↦ Subtype.ext (Prod.ext (e.symm_apply_apply _) (e.symm_apply_apply _))
          continuous_toFun := (hfInv.comp continuous_subtype_val).subtype_mk _
          continuous_invFun :=
            ((e.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
              (e.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk hmem }
      exact he.isClosedEmbedding.locallyCompactSpace
    rules := fun i ↦
      let back : C(sets' i, P.sets i) :=
        ⟨fun q ↦ ⟨fInv q.1, q.2⟩, (hfInv.comp continuous_subtype_val).subtype_mk _⟩
      post.comp ((P.rules i).comp back)
    isGeodesicRule := fun i ↦ by
      refine ⟨fun q ↦ ?_, fun q ↦ ?_⟩
      · have hq := (P.isGeodesicRule i).1 ⟨fInv q.1, q.2⟩
        constructor
        · change e (P.rules i ⟨fInv q.1, q.2⟩ 0) = q.1.1
          rw [hq.1]; exact e.apply_symm_apply q.1.1
        · change e (P.rules i ⟨fInv q.1, q.2⟩ 1) = q.1.2
          rw [hq.2]; exact e.apply_symm_apply q.1.2
      · exact (liftTetraIso_preserves_geodesicPaths e _).mpr
          ((P.isGeodesicRule i).2 ⟨fInv q.1, q.2⟩) }

private lemma mem_mapPartitionIso_sets {n : ℕ}
    (P : Topology.GeodesicMotionPlanningPartition TetraOrbifold n)
    (e : TetraOrbifold ≃ᵢ TetraOrbifold) (i : Fin n) {p₁ p₂ : TetraOrbifold}
    (h : (p₁, p₂) ∈ P.sets i) :
    (e p₁, e p₂) ∈ (mapPartitionIso P e).sets i := by
  simpa [mapPartitionIso] using h

private lemma mapPartitionIso_rules_apply {n : ℕ}
    (P : Topology.GeodesicMotionPlanningPartition TetraOrbifold n)
    (e : TetraOrbifold ≃ᵢ TetraOrbifold) (i : Fin n) {p₁ p₂ : TetraOrbifold}
    (h : (p₁, p₂) ∈ P.sets i) :
    (mapPartitionIso P e).rules i ⟨(e p₁, e p₂), mem_mapPartitionIso_sets P e i h⟩ =
      (⟨e, e.continuous⟩ : C(TetraOrbifold, TetraOrbifold)).comp (P.rules i ⟨(p₁, p₂), h⟩) := by
  ext t
  dsimp only [mapPartitionIso, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  exact congrArg (fun q : P.sets i ↦ e (P.rules i q t))
    (Subtype.ext (Prod.ext (e.symm_apply_apply p₁) (e.symm_apply_apply p₂)))

private lemma reduce_to_down (P : Topology.GeodesicMotionPlanningPartition TetraOrbifold 3) :
    ∃ P₀ : Topology.GeodesicMotionPlanningPartition TetraOrbifold 3,
      ∃ h0 : (⟦ptMidAC⟧, ⟦ptMidBD⟧) ∈ P₀.sets 0,
        P₀.rules 0 ⟨(⟦ptMidAC⟧, ⟦ptMidBD⟧), h0⟩ = lineMapPath ptMidAC ptBDown := by
  obtain ⟨i₀, hi₀⟩ := P.toLocallyCompactPartition.exists_mem_sets (⟦ptMidAC⟧, ⟦ptMidBD⟧)
  let perm := Equiv.swap i₀ (0 : Fin 3)
  let P₁ := reindexPartition P perm
  have hi₀' : (⟦ptMidAC⟧, ⟦ptMidBD⟧) ∈ P.sets i₀ := hi₀
  have h1 : (⟦ptMidAC⟧, ⟦ptMidBD⟧) ∈ P₁.sets 0 := by
    simpa [P₁, reindexPartition, perm] using hi₀'
  have hrule_end := (P₁.isGeodesicRule 0).1 ⟨(⟦ptMidAC⟧, ⟦ptMidBD⟧), h1⟩
  have hrule_geo := (P₁.isGeodesicRule 0).2 ⟨(⟦ptMidAC⟧, ⟦ptMidBD⟧), h1⟩
  rcases four_geodesicPaths_ptMidAC_ptMidBD hrule_geo hrule_end.1 hrule_end.2 with
    hDown | hUp | hLeft | hRight
  · exact ⟨P₁, h1, hDown⟩
  · let P₂ := mapPartitionIso P₁ orbRot180M
    have h2 : (⟦ptMidAC⟧, ⟦ptMidBD⟧) ∈ P₂.sets 0 := by
      have hm := mem_mapPartitionIso_sets P₁ orbRot180M 0 h1
      rwa [orbRot180M_ptMidAC, orbRot180M_ptMidBD] at hm
    refine ⟨P₂, h2, ?_⟩
    have hr := mapPartitionIso_rules_apply P₁ orbRot180M 0 h1
    simp only [orbRot180M_ptMidAC, orbRot180M_ptMidBD, hUp,
      orbRot180M_comp_lineMapPath_bUp] at hr
    exact hr
  · let P₂ := mapPartitionIso P₁ orbReflAC
    have h2 : (⟦ptMidAC⟧, ⟦ptMidBD⟧) ∈ P₂.sets 0 := by
      have hm := mem_mapPartitionIso_sets P₁ orbReflAC 0 h1
      rwa [orbReflAC_ptMidAC, orbReflAC_ptMidBD] at hm
    refine ⟨P₂, h2, ?_⟩
    have hr := mapPartitionIso_rules_apply P₁ orbReflAC 0 h1
    simp only [orbReflAC_ptMidAC, orbReflAC_ptMidBD, hLeft,
      orbReflAC_comp_lineMapPath_bLeft] at hr
    exact hr
  · let P₂ := mapPartitionIso P₁ orbReflAC
    have h2 : (⟦ptMidAC⟧, ⟦ptMidBD⟧) ∈ P₂.sets 0 := by
      have hm := mem_mapPartitionIso_sets P₁ orbReflAC 0 h1
      rwa [orbReflAC_ptMidAC, orbReflAC_ptMidBD] at hm
    have hr2 : P₂.rules 0 ⟨(⟦ptMidAC⟧, ⟦ptMidBD⟧), h2⟩ = lineMapPath ptMidAC ptBUp := by
      have hr := mapPartitionIso_rules_apply P₁ orbReflAC 0 h1
      simp only [orbReflAC_ptMidAC, orbReflAC_ptMidBD, hRight,
        orbReflAC_comp_lineMapPath_bRight] at hr
      exact hr
    let P₃ := mapPartitionIso P₂ orbRot180M
    have h3 : (⟦ptMidAC⟧, ⟦ptMidBD⟧) ∈ P₃.sets 0 := by
      have hm := mem_mapPartitionIso_sets P₂ orbRot180M 0 h2
      rwa [orbRot180M_ptMidAC, orbRot180M_ptMidBD] at hm
    refine ⟨P₃, h3, ?_⟩
    have hr := mapPartitionIso_rules_apply P₂ orbRot180M 0 h2
    simp only [orbRot180M_ptMidAC, orbRot180M_ptMidBD, hr2,
      orbRot180M_comp_lineMapPath_bUp] at hr
    exact hr

/-! ### Continuity of `lineMapPath`, convexity of $G_P$, and path distinctness -/

private lemma vec2_eq_smul_add (x y : ℝ) : vec2 x y = x • vec2 1 0 + y • vec2 0 1 := by
  ext i; fin_cases i <;> simp

private lemma continuous_vec2 : Continuous (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) := by
  have h : (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) = fun p ↦ p.1 • vec2 1 0 + p.2 • vec2 0 1 :=
    funext fun p ↦ vec2_eq_smul_add p.1 p.2
  rw [h]; fun_prop

private lemma continuous_lineMapPath :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      lineMapPath p.1 p.2) := by
  let f : C((EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) × I, TetraOrbifold) :=
    ⟨fun p ↦ (⟦AffineMap.lineMap p.1.1 p.1.2 (p.2 : ℝ)⟧ : TetraOrbifold),
      continuous_quotient_mk'.comp (by simp only [AffineMap.lineMap_apply_module]; fun_prop)⟩
  have h : (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      lineMapPath p.1 p.2) = f.curry := by
    ext p t; rfl
  rw [h]; exact f.curry.continuous

private lemma tendsto_lineMapPath {ι : Type*} {F : Filter ι}
    {x : ι → EuclideanSpace ℝ (Fin 2)} {y : ι → EuclideanSpace ℝ (Fin 2)}
    {x₀ y₀ : EuclideanSpace ℝ (Fin 2)} (hx : Tendsto x F (𝓝 x₀)) (hy : Tendsto y F (𝓝 y₀)) :
    Tendsto (fun i ↦ lineMapPath (x i) (y i)) F (𝓝 (lineMapPath x₀ y₀)) := by
  have h := (continuous_lineMapPath.continuousAt (x := (x₀, y₀))).tendsto.comp (hx.prodMk_nhds hy)
  exact h

private lemma sqrt3_pos_lb : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
private lemma mul_sqrt3_sqrt3 : Real.sqrt 3 * Real.sqrt 3 = 3 := by
  rw [← sq]; exact Real.sq_sqrt (by norm_num)

private lemma pointP_inOpenHexagon {x α : ℝ} (h : InInteriorACM x α) :
    inOpenHexagon x α (pointP x α) := by
  rcases h with ⟨hx0, hx1, hα_lo, hα_hi⟩
  have h1α : 0 < 1 - α := by linarith
  have hα : 0 < α := by linarith
  have hp1 : (pointP x α) 0 = x := rfl
  have hp2 : (pointP x α) 1 * Real.sqrt 3 = 3 * α := by
    change α * Real.sqrt 3 * Real.sqrt 3 = 3 * α; rw [mul_assoc, mul_sqrt3_sqrt3]; ring
  refine ⟨by linarith, by linarith, ?_, ?_, ?_, ?_⟩ <;> rw [hp1, hp2]
  · nlinarith [sq_nonneg x, sq_pos_of_pos h1α]
  · nlinarith [sq_nonneg (2 - x), sq_pos_of_pos h1α]
  · nlinarith [sq_pos_of_pos hx0, sq_pos_of_pos hα]
  · nlinarith [sq_pos_of_pos (by linarith : 0 < 1 - x), sq_pos_of_pos hα]

private lemma affine_combo_nonneg {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : 0 ≤ (1 - s) * a + s * b :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr hs1) ha) (mul_nonneg hs0 hb)

private lemma affine_combo_pos {a b ε : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (h0 : 0 < ε) (h1 : ε ≤ 1) : 0 < (1 - ε) * a + ε * b :=
  add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h1) ha) (mul_pos h0 hb)

private lemma lineMap_coord (z₁ z₂ : EuclideanSpace ℝ (Fin 2)) (s : ℝ) (i : Fin 2) :
    AffineMap.lineMap z₁ z₂ s i = (1 - s) * z₁ i + s * z₂ i := by
  simp [AffineMap.lineMap_apply_module']; ring

private lemma inClosedHexagon_lineMap {x α s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {z₁ z₂ : EuclideanSpace ℝ (Fin 2)} (hz₁ : inClosedHexagon x α z₁)
    (hz₂ : inClosedHexagon x α z₂) :
    inClosedHexagon x α (AffineMap.lineMap z₁ z₂ s) := by
  rcases hz₁ with ⟨a1, a2, a3, a4, a5, a6⟩
  rcases hz₂ with ⟨b1, b2, b3, b4, b5, b6⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [lineMap_coord]
  · linarith [affine_combo_nonneg (sub_nonneg.mpr a1) (sub_nonneg.mpr b1) hs0 hs1]
  · linarith [affine_combo_nonneg (sub_nonneg.mpr a2) (sub_nonneg.mpr b2) hs0 hs1]
  · linarith [affine_combo_nonneg a3 b3 hs0 hs1]
  · linarith [affine_combo_nonneg a4 b4 hs0 hs1]
  · linarith [affine_combo_nonneg a5 b5 hs0 hs1]
  · linarith [affine_combo_nonneg a6 b6 hs0 hs1]

private lemma inOpenHexagon_lineMap {x α ε : ℝ} (h : InInteriorACM x α)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : inClosedHexagon x α z) (h0 : 0 < ε) (h1 : ε ≤ 1) :
    inOpenHexagon x α (AffineMap.lineMap z (pointP x α) ε) := by
  rcases hz with ⟨a1, a2, a3, a4, a5, a6⟩
  rcases pointP_inOpenHexagon h with ⟨b1, b2, b3, b4, b5, b6⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [lineMap_coord]
  · linarith [affine_combo_pos (sub_nonneg.mpr a1) (sub_pos.mpr b1) h0 h1]
  · linarith [affine_combo_pos (sub_nonneg.mpr a2) (sub_pos.mpr b2) h0 h1]
  · linarith [affine_combo_pos a3 b3 h0 h1]
  · linarith [affine_combo_pos a4 b4 h0 h1]
  · linarith [affine_combo_pos a5 b5 h0 h1]
  · linarith [affine_combo_pos a6 b6 h0 h1]

private lemma unique_geodesicPath_of_inOpenHexagon_eq {x α : ℝ} (h : InInteriorACM x α)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : inOpenHexagon x α z) {γ : C(I, TetraOrbifold)}
    (hγ : γ ∈ TauCeti.geodesicPaths TetraOrbifold)
    (hγ0 : γ 0 = (⟦pointP x α⟧ : TetraOrbifold)) (hγ1 : γ 1 = ⟦z⟧) :
    γ = lineMapPath (pointP x α) z := by
  have hdist := (dist_pointP_eq_of_inClosedHexagon h (inOpenHexagon_inClosedHexagon hz)).symm
  have hlm_mem : lineMapPath (pointP x α) z ∈ TauCeti.geodesicPaths TetraOrbifold :=
    lineMap_mem_geodesicPaths_of_dist_eq hdist
  exact (unique_geodesicPath_of_inOpenHexagon h hz).unique ⟨hγ, hγ0, hγ1⟩
    ⟨hlm_mem, lineMapPath_zero _ _, lineMapPath_one _ _⟩

private lemma ptA_inClosedHexagon {x α : ℝ} (h : InInteriorACM x α) :
    inClosedHexagon x α ptA := by
  rcases h with ⟨hx0, hx1, hα_lo, hα_hi⟩
  have h0 : ptA 0 = 0 := rfl
  have h1 : ptA 1 * Real.sqrt 3 = 3 := by
    change Real.sqrt 3 * Real.sqrt 3 = 3; exact mul_sqrt3_sqrt3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [h0]
  · linarith
  · linarith
  · rw [h1]; ring_nf; linarith
  · rw [h1]; nlinarith
  · rw [h1]; nlinarith
  · rw [h1]; nlinarith

private lemma ptDPlus_inClosedHexagon {x α : ℝ} (h : InInteriorACM x α) :
    inClosedHexagon x α ptDPlus := by
  rcases h with ⟨hx0, hx1, hα_lo, hα_hi⟩
  have h0 : ptDPlus 0 = 2 := rfl
  have h1 : ptDPlus 1 * Real.sqrt 3 = 3 := by
    change Real.sqrt 3 * Real.sqrt 3 = 3; exact mul_sqrt3_sqrt3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [h0]
  · linarith
  · linarith
  · rw [h1]; nlinarith
  · rw [h1]; ring_nf; linarith
  · rw [h1]; nlinarith
  · rw [h1]; nlinarith

private lemma strip_inClosedHexagon {x α y : ℝ} (h : InInteriorACM x α) (s : ℝ)
    (hs : s = 2 + x ∨ s = -2 + x) (hy_lo : (1 - x ^ 2) / (3 * α) ≤ y)
    (hy_hi : y ≤ 1 - x * (2 - x) / (3 * (1 - α))) :
    inClosedHexagon x α (vec2 s (Real.sqrt 3 * y)) := by
  rcases h with ⟨hx0, hx1, hα_lo, hα_hi⟩
  have hα : 0 < α := by linarith
  have h1α : 0 < 1 - α := by linarith
  have hy_lo' : 1 - x ^ 2 ≤ 3 * α * y := by
    have := mul_le_mul_of_nonneg_left hy_lo (by linarith : 0 ≤ 3 * α)
    rwa [mul_div_cancel₀ _ (by positivity)] at this
  have hy_hi' : x * (2 - x) ≤ (3 - 3 * y) * (1 - α) := by
    have hmul := mul_le_mul_of_nonneg_left hy_hi (by linarith : 0 ≤ 3 * (1 - α))
    have heq : 3 * (1 - α) * (1 - x * (2 - x) / (3 * (1 - α))) =
        3 * (1 - α) - x * (2 - x) := by field_simp
    rw [heq] at hmul; linarith
  have h0 : (vec2 s (Real.sqrt 3 * y)) 0 = s := rfl
  have h1 : (vec2 s (Real.sqrt 3 * y)) 1 * Real.sqrt 3 = 3 * y := by
    simp only [vec2_one]; rw [mul_comm (Real.sqrt 3) y, mul_assoc, mul_sqrt3_sqrt3, mul_comm]
  rcases hs with rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [h0]
  · linarith
  · linarith
  · rw [h1]; nlinarith
  · rw [h1]; nlinarith
  · rw [h1]; nlinarith
  · rw [h1]; nlinarith
  · linarith
  · linarith
  · rw [h1]; nlinarith
  · rw [h1]; nlinarith
  · rw [h1]; nlinarith
  · rw [h1]; nlinarith

private lemma yL_le_yU {x α : ℝ} (h : InInteriorACM x α) :
    (1 - x ^ 2) / (3 * α) ≤ 1 - x * (2 - x) / (3 * (1 - α)) := by
  rcases h with ⟨hx0, hx1, hα_lo, hα_hi⟩
  have hα : 0 < α := by linarith
  have h1α : 0 < 1 - α := by linarith
  rw [le_sub_iff_add_le, div_add_div _ _ (by positivity) (by positivity),
    div_le_one (by positivity)]
  nlinarith

private lemma uZero_inClosedHexagon {x α : ℝ} (h : InInteriorACM x α) :
    inClosedHexagon x α (uZero x α) := by
  rcases h with ⟨hx0, hx1, hα_lo, hα_hi⟩
  have h1α : 0 < 1 - α := by linarith
  have hα : 0 < α := by linarith
  have hq_nonneg : 0 ≤ x * (2 - x) / (3 * (1 - α)) := div_nonneg (by nlinarith) (by linarith)
  have hq_mul : (x * (2 - x) / (3 * (1 - α))) * (1 - α) = x * (2 - x) / 3 := by field_simp
  have h0 : (uZero x α) 0 = 2 - x := rfl
  have h1 : (uZero x α) 1 * Real.sqrt 3 = 3 * (1 + x * (2 - x) / (3 * (1 - α))) := by
    change Real.sqrt 3 * (1 + x * (2 - x) / (3 * (1 - α))) * Real.sqrt 3 = _
    rw [mul_comm (Real.sqrt 3) _, mul_assoc, mul_sqrt3_sqrt3, mul_comm]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [h0]
  · linarith
  · linarith
  · rw [h1]; nlinarith
  · rw [h1]; nlinarith
  · rw [h1]; nlinarith
  · rw [h1]; nlinarith

/-! ### Direction encoding, sequences, limits, and distinctness -/

private lemma pointP_def (x α : ℝ) : pointP x α = vec2 x (α * Real.sqrt 3) := rfl
private lemma uPlus_def (x α : ℝ) :
    uPlus x α = vec2 (2 + x) (Real.sqrt 3 * (1 - x * (2 - x) / (3 * (1 - α)))) := rfl
private lemma uMinus_def (x α : ℝ) :
    uMinus x α = vec2 (-2 + x) (Real.sqrt 3 * (1 - x * (2 - x) / (3 * (1 - α)))) := rfl
private lemma uZero_def (x α : ℝ) :
    uZero x α = vec2 (2 - x) (Real.sqrt 3 * (1 + x * (2 - x) / (3 * (1 - α)))) := rfl
private lemma lPlus_def (x α : ℝ) :
    lPlus x α = vec2 (2 + x) (Real.sqrt 3 * ((1 - x ^ 2) / (3 * α))) := rfl
private lemma lMinus_def (x α : ℝ) :
    lMinus x α = vec2 (-2 + x) (Real.sqrt 3 * ((1 - x ^ 2) / (3 * α))) := rfl

private inductive CutDir | up | right | left deriving DecidableEq

private noncomputable def uPt : CutDir → ℝ → ℝ → EuclideanSpace ℝ (Fin 2)
  | .up => uZero
  | .right => uPlus
  | .left => uMinus

private noncomputable def bPt : CutDir → EuclideanSpace ℝ (Fin 2)
  | .up => ptBUp
  | .right => ptBRight
  | .left => ptBLeft

private lemma uPt_at_half (d : CutDir) : uPt d (1 / 2) (1 / 2) = bPt d := by
  cases d <;> apply vec2_ext <;>
    simp [uPt, bPt, uZero_def, uPlus_def, uMinus_def, ptBUp_def, ptBRight_def, ptBLeft_def] <;> ring

private lemma bPt_mk_eq_ptMidBD (d : CutDir) : (⟦bPt d⟧ : TetraOrbifold) = ⟦ptMidBD⟧ := by
  cases d
  · rw [bPt, ← show trans 0 1 • ptMidBD = ptBUp from by
      apply vec2_ext <;> simp [ptMidBD_def, ptBUp_def] <;> ring]
    exact MulAction.orbitRel.Quotient.quotient_smul_eq
  · rw [bPt, ← show halfTurn 0 0 • ptMidBD = ptBRight from by
      apply vec2_ext <;> simp [ptMidBD_def, ptBRight_def] <;> ring]
    exact MulAction.orbitRel.Quotient.quotient_smul_eq
  · rw [bPt, ← show halfTurn (-1) 0 • ptMidBD = ptBLeft from by
      apply vec2_ext <;> simp [ptMidBD_def, ptBLeft_def] <;> ring]
    exact MulAction.orbitRel.Quotient.quotient_smul_eq

private lemma uPt_mk_eq_uZero (d : CutDir) (x α : ℝ) :
    (⟦uPt d x α⟧ : TetraOrbifold) = ⟦uZero x α⟧ := by
  cases d
  · rfl
  · rw [uPt, ← halfTurn_zero_one_smul_uZero]; exact MulAction.orbitRel.Quotient.quotient_smul_eq
  · rw [uPt, ← halfTurn_neg_one_one_smul_uZero]; exact MulAction.orbitRel.Quotient.quotient_smul_eq

private lemma lineMapPath_ptMidAC_bPt_ne_down (d : CutDir) :
    lineMapPath ptMidAC (bPt d) ≠ lineMapPath ptMidAC ptBDown := by
  intro heq
  have hy := eq_of_geodesicPath_eq_of_notMem_vertexLattice ptMidAC_notMem_vertexLattice
    (by rw [bPt_mk_eq_ptMidBD d, dist_ptMidAC_ptMidBD]; norm_num)
    (fun t ↦ by simpa [lineMapPath_apply] using congrArg (fun γ ↦ γ t) heq)
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hy
  cases d <;> simp [bPt, ptBDown_def, ptMidBD_def, ptBUp_def, ptBRight_def, ptBLeft_def] at h0 <;>
    norm_num at h0

private lemma uPt_inClosedHexagon (d : CutDir) {x α : ℝ} (h : InInteriorACM x α) :
    inClosedHexagon x α (uPt d x α) := by
  cases d
  · exact uZero_inClosedHexagon h
  · exact strip_inClosedHexagon h (2 + x) (Or.inl rfl) (yL_le_yU h) le_rfl
  · exact strip_inClosedHexagon h (-2 + x) (Or.inr rfl) (yL_le_yU h) le_rfl

private lemma lineMapPath_pointP_uPt_inj {x α : ℝ} (h : InInteriorACM x α) {d₁ d₂ : CutDir}
    (heq : lineMapPath (pointP x α) (uPt d₁ x α) = lineMapPath (pointP x α) (uPt d₂ x α)) :
    d₁ = d₂ := by
  have hne : pointP x α ≠ uPt d₁ x α := fun hp ↦ by
    rcases h with ⟨hx0, hx1, -, -⟩
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hp
    cases d₁ <;> simp [uPt, pointP_def, uZero_def, uPlus_def, uMinus_def] at h0; linarith
  have hpos : 0 < dist (⟦pointP x α⟧ : TetraOrbifold) ⟦uPt d₁ x α⟧ := by
    rw [dist_pointP_eq_of_inClosedHexagon h (uPt_inClosedHexagon d₁ h)]
    exact dist_pos.mpr hne
  have hy := eq_of_geodesicPath_eq_of_notMem_vertexLattice (pointP_notMem_vertexLattice h) hpos
    (fun t ↦ by simpa [lineMapPath_apply] using congrArg (fun γ ↦ γ t) heq)
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hy
  rcases h with ⟨hx0, hx1, -, -⟩
  cases d₁ <;> cases d₂ <;> first | rfl |
    (simp [uPt, uZero_def, uPlus_def, uMinus_def] at h0; linarith)

private noncomputable def seqX (n : ℕ) : ℝ := 1 / 2 - 1 / (6 * (n + 1 : ℝ))

private lemma seqX_inInteriorACM (n : ℕ) : InInteriorACM (seqX n) (1 / 2) := by
  have hn : (6 : ℝ) ≤ 6 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hinv_pos : 0 < 1 / (6 * ((n : ℝ) + 1)) := by positivity
  have hinv_le : 1 / (6 * ((n : ℝ) + 1)) ≤ 1 / 6 :=
    one_div_le_one_div_of_le (by norm_num) hn
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [seqX] <;> linarith

private lemma tendsto_seqX : Tendsto seqX atTop (𝓝 (1 / 2)) := by
  have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (6 * ((n : ℝ) + 1))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have h : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) - 1 / (6 * ((n : ℝ) + 1))) atTop
      (𝓝 ((1 / 2 : ℝ) - 0)) := tendsto_const_nhds.sub h0
  rw [sub_zero] at h
  exact h

private lemma pointP_at_half : pointP (1 / 2) (1 / 2) = ptMidAC := by
  apply vec2_ext <;> simp [pointP_def, ptMidAC_def]; ring

private lemma continuous_uPt_half (d : CutDir) : Continuous (fun x : ℝ ↦ uPt d x (1 / 2)) := by
  cases d <;> simp only [uPt, uZero_def, uPlus_def, uMinus_def] <;>
    exact continuous_vec2.comp (Continuous.prodMk (by fun_prop) (by fun_prop))

private lemma continuous_pointP_half : Continuous (fun x : ℝ ↦ pointP x (1 / 2)) := by
  simp only [pointP_def]
  exact continuous_vec2.comp (Continuous.prodMk (by fun_prop) (by fun_prop))

private lemma tendsto_pointP_half {ι : Type*} {F : Filter ι} {x : ι → ℝ} {x₀ : ℝ}
    (hx : Tendsto x F (𝓝 x₀)) :
    Tendsto (fun i ↦ pointP (x i) (1 / 2)) F (𝓝 (pointP x₀ (1 / 2))) :=
  (continuous_pointP_half.continuousAt (x := x₀)).tendsto.comp hx

private lemma tendsto_uPt_half (d : CutDir) {ι : Type*} {F : Filter ι} {x : ι → ℝ} {x₀ : ℝ}
    (hx : Tendsto x F (𝓝 x₀)) :
    Tendsto (fun i ↦ uPt d (x i) (1 / 2)) F (𝓝 (uPt d x₀ (1 / 2))) :=
  ((continuous_uPt_half d).continuousAt (x := x₀)).tendsto.comp hx

private noncomputable def tHi (m : ℕ) : ℝ := 1 - 1 / (m + 2 : ℝ)
private noncomputable def tLo (m : ℕ) : ℝ := 1 / (m + 2 : ℝ)

private lemma tLo_mem_Ioo (m : ℕ) : tLo m ∈ Set.Ioo (0 : ℝ) 1 := by
  have hm : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  exact ⟨by dsimp [tLo]; positivity,
    (one_div_le_one_div_of_le (by norm_num) hm).trans_lt (by norm_num)⟩

private lemma tHi_mem_Ioo (m : ℕ) : tHi m ∈ Set.Ioo (0 : ℝ) 1 := by
  rcases tLo_mem_Ioo m with ⟨ht0, ht1⟩
  exact ⟨by dsimp [tHi, tLo] at *; linarith, by dsimp [tHi, tLo] at *; linarith⟩

private lemma tendsto_tLo : Tendsto tLo atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma tendsto_tHi : Tendsto tHi atTop (𝓝 1) := by
  have h : Tendsto (fun m : ℕ ↦ 1 - tLo m) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub tendsto_tLo
  rw [sub_zero] at h
  exact h

private def otherDirs : CutDir → CutDir × CutDir
  | .left => (.right, .up)
  | .right => (.up, .left)
  | .up => (.right, .left)

private lemma otherDirs_fst_ne (d : CutDir) : (otherDirs d).1 ≠ d := by cases d <;> decide
private lemma otherDirs_snd_ne (d : CutDir) : (otherDirs d).2 ≠ d := by cases d <;> decide
private lemma otherDirs_ne (d : CutDir) : (otherDirs d).1 ≠ (otherDirs d).2 := by cases d <;> decide

private noncomputable def branchLiftA (dir₁ : CutDir) (x α : ℝ) (m : ℕ) :
    EuclideanSpace ℝ (Fin 2) :=
  match dir₁ with
  | .left => AffineMap.lineMap ptDPlus (uPlus x α) (tHi m)
  | .right => AffineMap.lineMap ptA (uZero x α) (tHi m)
  | .up => AffineMap.lineMap (uPlus x α) (lPlus x α) (tLo m)

private noncomputable def branchLiftB (dir₁ : CutDir) (x α : ℝ) (m : ℕ) :
    EuclideanSpace ℝ (Fin 2) :=
  match dir₁ with
  | .left => AffineMap.lineMap ptDPlus (uZero x α) (tHi m)
  | .right => AffineMap.lineMap ptA (uMinus x α) (tHi m)
  | .up => AffineMap.lineMap (uMinus x α) (lMinus x α) (tLo m)

private lemma branchLift_mk_eq (dir₁ : CutDir) (x α : ℝ) (m : ℕ) :
    (⟦branchLiftB dir₁ x α m⟧ : TetraOrbifold) = ⟦branchLiftA dir₁ x α m⟧ := by
  cases dir₁
  · have hg : trans (-1) 0 * trans 1 0 = 1 := by simpa using inv_mul_cancel (trans 1 0)
    have h : trans (-1) 0 • branchLiftA .up x α m = branchLiftB .up x α m := by
      simp only [branchLiftA, branchLiftB, smul_lineMap]
      rw [← trans_one_zero_smul_uMinus, ← trans_one_zero_smul_lMinus]
      simp only [← mul_smul, hg, one_smul]
    rw [← h]; exact MulAction.orbitRel.Quotient.quotient_smul_eq
  · have h : halfTurn (-1) 1 • branchLiftA .right x α m = branchLiftB .right x α m := by
      simp only [branchLiftA, branchLiftB, smul_lineMap, halfTurn_neg_one_one_smul_uZero]
      rw [show halfTurn (-1) 1 • ptA = ptA from by apply vec2_ext <;> simp [ptA_def] <;> ring]
    rw [← h]; exact MulAction.orbitRel.Quotient.quotient_smul_eq
  · have hg : halfTurn 0 1 * halfTurn 0 1 = 1 := by
      nth_rw 1 [← inv_halfTurn 0 1]
      exact inv_mul_cancel _
    have h : halfTurn 0 1 • branchLiftA .left x α m = branchLiftB .left x α m := by
      simp only [branchLiftA, branchLiftB, smul_lineMap, ← halfTurn_zero_one_smul_uZero]
      rw [← mul_smul, hg, one_smul,
        show halfTurn 0 1 • ptDPlus = ptDPlus from by
          apply vec2_ext <;> simp [ptDPlus_def]; ring]
    rw [← h]; exact MulAction.orbitRel.Quotient.quotient_smul_eq

private lemma two_geodesicPaths_branch (dir₁ : CutDir) {x α : ℝ} (h : InInteriorACM x α)
    (m : ℕ) {γ : C(I, TetraOrbifold)} (hγ : γ ∈ TauCeti.geodesicPaths TetraOrbifold)
    (hγ0 : γ 0 = (⟦pointP x α⟧ : TetraOrbifold))
    (hγ1 : γ 1 = ⟦branchLiftA dir₁ x α m⟧) :
    γ = lineMapPath (pointP x α) (branchLiftA dir₁ x α m) ∨
    γ = lineMapPath (pointP x α) (branchLiftB dir₁ x α m) := by
  cases dir₁
  · exact two_geodesicPaths_on_open_uPlus_lPlus h (tLo_mem_Ioo m).1 (tLo_mem_Ioo m).2 hγ hγ0 hγ1
  · exact two_geodesicPaths_on_open_a_uZero h (tHi_mem_Ioo m).1 (tHi_mem_Ioo m).2 hγ hγ0 hγ1
  · exact two_geodesicPaths_on_open_dPlus_uPlus h (tHi_mem_Ioo m).1 (tHi_mem_Ioo m).2 hγ hγ0 hγ1

private lemma branchLiftA_inClosedHexagon (dir₁ : CutDir) {x α : ℝ} (h : InInteriorACM x α)
    (m : ℕ) : inClosedHexagon x α (branchLiftA dir₁ x α m) := by
  cases dir₁
  · exact inClosedHexagon_lineMap (tLo_mem_Ioo m).1.le (tLo_mem_Ioo m).2.le
      (uPt_inClosedHexagon .right h)
      (strip_inClosedHexagon h (2 + x) (Or.inl rfl) le_rfl (yL_le_yU h))
  · exact inClosedHexagon_lineMap (tHi_mem_Ioo m).1.le (tHi_mem_Ioo m).2.le
      (ptA_inClosedHexagon h) (uPt_inClosedHexagon .up h)
  · exact inClosedHexagon_lineMap (tHi_mem_Ioo m).1.le (tHi_mem_Ioo m).2.le
      (ptDPlus_inClosedHexagon h) (uPt_inClosedHexagon .right h)

private lemma branchLiftB_inClosedHexagon (dir₁ : CutDir) {x α : ℝ} (h : InInteriorACM x α)
    (m : ℕ) : inClosedHexagon x α (branchLiftB dir₁ x α m) := by
  cases dir₁
  · exact inClosedHexagon_lineMap (tLo_mem_Ioo m).1.le (tLo_mem_Ioo m).2.le
      (uPt_inClosedHexagon .left h)
      (strip_inClosedHexagon h (-2 + x) (Or.inr rfl) le_rfl (yL_le_yU h))
  · exact inClosedHexagon_lineMap (tHi_mem_Ioo m).1.le (tHi_mem_Ioo m).2.le
      (ptA_inClosedHexagon h) (uPt_inClosedHexagon .left h)
  · exact inClosedHexagon_lineMap (tHi_mem_Ioo m).1.le (tHi_mem_Ioo m).2.le
      (ptDPlus_inClosedHexagon h) (uPt_inClosedHexagon .up h)

private lemma lineMapPath_branch_ne (dir₁ : CutDir) {x α : ℝ} (h : InInteriorACM x α) (m : ℕ) :
    lineMapPath (pointP x α) (branchLiftA dir₁ x α m) ≠
      lineMapPath (pointP x α) (branchLiftB dir₁ x α m) := by
  have hpos : 0 < dist (⟦pointP x α⟧ : TetraOrbifold) ⟦branchLiftA dir₁ x α m⟧ := by
    rw [dist_pointP_eq_of_inClosedHexagon h (branchLiftA_inClosedHexagon dir₁ h m)]
    refine dist_pos.mpr fun heq ↦ ?_
    rcases h with ⟨hx0, hx1, -, hα_hi⟩
    cases dir₁
    · have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq
      simp only [branchLiftA, lineMap_coord, pointP_def, uPlus_def, lPlus_def,
        vec2_zero] at h0
      linarith
    · have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) heq
      have ht := tHi_mem_Ioo m
      have hq : 0 < x * (2 - x) / (3 * (1 - α)) := div_pos (by nlinarith) (by linarith)
      have hgt : Real.sqrt 3 * α < Real.sqrt 3 * (1 + tHi m * (x * (2 - x) / (3 * (1 - α)))) :=
        mul_lt_mul_of_pos_left (by nlinarith [ht.1]) sqrt3_pos_lb
      simp only [branchLiftA, lineMap_coord, pointP_def, ptA_def, uZero_def, vec2_one] at h1
      linarith
    · have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq
      have ht := tHi_mem_Ioo m
      simp only [branchLiftA, lineMap_coord, pointP_def, ptDPlus_def, uPlus_def, vec2_zero] at h0
      nlinarith [ht.1, ht.2]
  intro heq
  have hy := eq_of_geodesicPath_eq_of_notMem_vertexLattice (pointP_notMem_vertexLattice h) hpos
    (fun t ↦ by simpa [lineMapPath_apply] using congrArg (fun γ ↦ γ t) heq)
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hy
  rcases h with ⟨hx0, hx1, -, -⟩
  cases dir₁
  · simp only [branchLiftA, branchLiftB, lineMap_coord, uPlus_def, lPlus_def, uMinus_def,
      lMinus_def, vec2_zero] at h0
    linarith
  · have ht := tHi_mem_Ioo m
    simp only [branchLiftA, branchLiftB, lineMap_coord, ptA_def, uZero_def, uMinus_def,
      vec2_zero] at h0
    nlinarith [ht.1]
  · have ht := tHi_mem_Ioo m
    simp only [branchLiftA, branchLiftB, lineMap_coord, ptDPlus_def, uPlus_def, uZero_def,
      vec2_zero] at h0
    nlinarith [ht.1]

private lemma tendsto_lineMap_vec {ι : Type*} {F : Filter ι}
    {a b : ι → EuclideanSpace ℝ (Fin 2)} {a₀ b₀ : EuclideanSpace ℝ (Fin 2)}
    {s : ι → ℝ} {s₀ : ℝ}
    (ha : Tendsto a F (𝓝 a₀)) (hb : Tendsto b F (𝓝 b₀)) (hs : Tendsto s F (𝓝 s₀)) :
    Tendsto (fun i ↦ AffineMap.lineMap (a i) (b i) (s i)) F
      (𝓝 (AffineMap.lineMap a₀ b₀ s₀)) := by
  simp only [AffineMap.lineMap_apply_module]
  exact ((tendsto_const_nhds.sub hs).smul ha).add (hs.smul hb)

private lemma continuous_lPlus_half : Continuous (fun x : ℝ ↦ lPlus x (1 / 2)) := by
  simp only [lPlus_def]
  exact continuous_vec2.comp (Continuous.prodMk (by fun_prop) (by fun_prop))

private lemma continuous_lMinus_half : Continuous (fun x : ℝ ↦ lMinus x (1 / 2)) := by
  simp only [lMinus_def]
  exact continuous_vec2.comp (Continuous.prodMk (by fun_prop) (by fun_prop))

private lemma tendsto_branchLiftA (dir₁ : CutDir) {ι : Type*} {F : Filter ι}
    {x : ι → ℝ} {x₀ : ℝ} (hx : Tendsto x F (𝓝 x₀)) {m : ι → ℕ} (hm : Tendsto m F atTop) :
    Tendsto (fun i ↦ branchLiftA dir₁ (x i) (1 / 2) (m i)) F
      (𝓝 (uPt (otherDirs dir₁).1 x₀ (1 / 2))) := by
  have ht0 : Tendsto (fun i ↦ tLo (m i)) F (𝓝 0) := tendsto_tLo.comp hm
  have ht1 : Tendsto (fun i ↦ tHi (m i)) F (𝓝 1) := tendsto_tHi.comp hm
  cases dir₁
  · have hl := (continuous_lPlus_half.continuousAt (x := x₀)).tendsto.comp hx
    simpa [branchLiftA, otherDirs, uPt] using
      tendsto_lineMap_vec (tendsto_uPt_half .right hx) hl ht0
  · simpa [branchLiftA, otherDirs, uPt] using
      tendsto_lineMap_vec tendsto_const_nhds (tendsto_uPt_half .up hx) ht1
  · simpa [branchLiftA, otherDirs, uPt] using
      tendsto_lineMap_vec tendsto_const_nhds (tendsto_uPt_half .right hx) ht1

private lemma tendsto_branchLiftB (dir₁ : CutDir) {ι : Type*} {F : Filter ι}
    {x : ι → ℝ} {x₀ : ℝ} (hx : Tendsto x F (𝓝 x₀)) {m : ι → ℕ} (hm : Tendsto m F atTop) :
    Tendsto (fun i ↦ branchLiftB dir₁ (x i) (1 / 2) (m i)) F
      (𝓝 (uPt (otherDirs dir₁).2 x₀ (1 / 2))) := by
  have ht0 : Tendsto (fun i ↦ tLo (m i)) F (𝓝 0) := tendsto_tLo.comp hm
  have ht1 : Tendsto (fun i ↦ tHi (m i)) F (𝓝 1) := tendsto_tHi.comp hm
  cases dir₁
  · have hl := (continuous_lMinus_half.continuousAt (x := x₀)).tendsto.comp hx
    simpa [branchLiftB, otherDirs, uPt] using
      tendsto_lineMap_vec (tendsto_uPt_half .left hx) hl ht0
  · simpa [branchLiftB, otherDirs, uPt] using
      tendsto_lineMap_vec tendsto_const_nhds (tendsto_uPt_half .left hx) ht1
  · simpa [branchLiftB, otherDirs, uPt] using
      tendsto_lineMap_vec tendsto_const_nhds (tendsto_uPt_half .up hx) ht1

/-! ### Core contradiction from the `down` configuration and lower bound -/

private lemma exists_ball_avoiding
    (P₁ : Topology.GeodesicMotionPlanningPartition TetraOrbifold 3)
    {i : Fin 3} {p q₀ : TetraOrbifold} (hq₀ : (p, q₀) ∈ P₁.sets i)
    {γ_target : C(I, TetraOrbifold)} (hne : P₁.rules i ⟨(p, q₀), hq₀⟩ ≠ γ_target) :
    ∃ (W : Set C(I, TetraOrbifold)) (δ : ℝ),
      IsOpen W ∧ γ_target ∈ W ∧ 0 < δ ∧
      ∀ q : TetraOrbifold, dist q q₀ < δ →
        ∀ hq : (p, q) ∈ P₁.sets i, P₁.rules i ⟨(p, q), hq⟩ ∉ W := by
  obtain ⟨V, W, hV_open, hW_open, hV_mem, hW_mem, hVW⟩ := t2_separation hne
  obtain ⟨O, hO_open, hO_eq⟩ :=
    isOpen_induced_iff.mp ((P₁.rules i).continuous.isOpen_preimage V hV_open)
  have hmemO : (p, q₀) ∈ O := by
    have h1 : (⟨(p, q₀), hq₀⟩ : P₁.sets i) ∈ (P₁.rules i) ⁻¹' V := hV_mem
    rwa [← hO_eq, Set.mem_preimage] at h1
  have hQ_open : IsOpen {q : TetraOrbifold | (p, q) ∈ O} :=
    hO_open.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.isOpen_iff.mp hQ_open q₀ hmemO
  refine ⟨W, δ, hW_open, hW_mem, hδ, fun q hq_dist hq_mem hW ↦ ?_⟩
  have hV : P₁.rules i ⟨(p, q), hq_mem⟩ ∈ V := by
    have hO_q : (⟨(p, q), hq_mem⟩ : P₁.sets i) ∈ Subtype.val ⁻¹' O :=
      hδ_ball (Metric.mem_ball.mpr hq_dist)
    rwa [hO_eq] at hO_q
  exact Set.disjoint_left.mp hVW hV hW

private lemma exists_sets_one_subseq
    (P : Topology.GeodesicMotionPlanningPartition TetraOrbifold 3)
    (h0 : (⟦ptMidAC⟧, ⟦ptMidBD⟧) ∈ P.sets 0)
    (hrule0 : P.rules 0 ⟨(⟦ptMidAC⟧, ⟦ptMidBD⟧), h0⟩ = lineMapPath ptMidAC ptBDown) :
    ∃ P₁ : Topology.GeodesicMotionPlanningPartition TetraOrbifold 3,
      ∃ h0₁ : (⟦ptMidAC⟧, ⟦ptMidBD⟧) ∈ P₁.sets 0,
        P₁.rules 0 ⟨(⟦ptMidAC⟧, ⟦ptMidBD⟧), h0₁⟩ = lineMapPath ptMidAC ptBDown ∧
        ∃ (φ : ℕ → ℕ) (dir₁ : CutDir), StrictMono φ ∧
          ∀ k, ∃ h1 : (⟦pointP (seqX (φ k)) (1 / 2)⟧, ⟦uZero (seqX (φ k)) (1 / 2)⟧) ∈ P₁.sets 1,
            P₁.rules 1 ⟨_, h1⟩ = lineMapPath (pointP (seqX (φ k)) (1 / 2))
              (uPt dir₁ (seqX (φ k)) (1 / 2)) := by
  have hnot0 : ∀ᶠ n in atTop,
      (⟦pointP (seqX n) (1 / 2)⟧, (⟦uZero (seqX n) (1 / 2)⟧ : TetraOrbifold)) ∉ P.sets 0 := by
    by_contra hfreq
    rw [not_eventually] at hfreq
    push Not at hfreq
    obtain ⟨ψ, hψ_mono, hψ⟩ := extraction_of_frequently_atTop hfreq
    have hx_sub : Tendsto (fun k ↦ seqX (ψ k)) atTop (𝓝 (1 / 2)) :=
      tendsto_seqX.comp hψ_mono.tendsto_atTop
    have hP_sub : Tendsto (fun k ↦ (⟦pointP (seqX (ψ k)) (1 / 2)⟧ : TetraOrbifold)) atTop
        (𝓝 ⟦ptMidAC⟧) := by
      rw [← pointP_at_half]
      exact continuous_quotient_mk'.continuousAt.tendsto.comp (tendsto_pointP_half hx_sub)
    have hU_sub : Tendsto (fun k ↦ (⟦uZero (seqX (ψ k)) (1 / 2)⟧ : TetraOrbifold)) atTop
        (𝓝 ⟦ptMidBD⟧) := by
      rw [← bPt_mk_eq_ptMidBD .up, ← uPt_at_half .up]
      exact continuous_quotient_mk'.continuousAt.tendsto.comp (tendsto_uPt_half .up hx_sub)
    let qsub : ℕ → P.sets 0 := fun k ↦ ⟨_, hψ k⟩
    have hq_tend : Tendsto qsub atTop (𝓝 ⟨(⟦ptMidAC⟧, ⟦ptMidBD⟧), h0⟩) :=
      tendsto_subtype_rng.mpr (hP_sub.prodMk_nhds hU_sub)
    have hrule_tend : Tendsto (fun k ↦ P.rules 0 (qsub k)) atTop
        (𝓝 (lineMapPath ptMidAC ptBDown)) :=
      hrule0 ▸ (P.rules 0).continuous.continuousAt.tendsto.comp hq_tend
    have hcases : ∀ k, ∃ d : CutDir,
        P.rules 0 (qsub k) = lineMapPath (pointP (seqX (ψ k)) (1 / 2))
          (uPt d (seqX (ψ k)) (1 / 2)) := fun k ↦ by
      have hend := (P.isGeodesicRule 0).1 (qsub k)
      have hgeo := (P.isGeodesicRule 0).2 (qsub k)
      rcases three_geodesicPaths_at_uZero (seqX_inInteriorACM (ψ k)) hgeo hend.1 hend.2 with
        h | h | h
      · exact ⟨.up, h⟩
      · exact ⟨.right, h⟩
      · exact ⟨.left, h⟩
    choose dFun hdFun using hcases
    have hfreq_all : ∃ᶠ k in atTop, dFun k = .up ∨ dFun k = .right ∨ dFun k = .left :=
      Frequently.of_forall fun k ↦ by cases dFun k <;> simp
    have hd_or := frequently_or_distrib.mp hfreq_all
    obtain ⟨d, hd_freq⟩ : ∃ d : CutDir, ∃ᶠ k in atTop, dFun k = d := by
      rcases hd_or with h | h
      · exact ⟨.up, h⟩
      · rcases frequently_or_distrib.mp h with h | h <;> [exact ⟨.right, h⟩; exact ⟨.left, h⟩]
    obtain ⟨θ, hθ_mono, hθ⟩ := extraction_of_frequently_atTop hd_freq
    have hlim1 := hrule_tend.comp hθ_mono.tendsto_atTop
    have hx_sub2 := hx_sub.comp hθ_mono.tendsto_atTop
    have hlim2 : Tendsto (fun j ↦ P.rules 0 (qsub (θ j))) atTop
        (𝓝 (lineMapPath ptMidAC (bPt d))) := by
      rw [show (fun j ↦ P.rules 0 (qsub (θ j))) =
          fun j ↦ lineMapPath (pointP (seqX (ψ (θ j))) (1 / 2))
            (uPt d (seqX (ψ (θ j))) (1 / 2)) from funext fun j ↦ by rw [hdFun (θ j), hθ j]]
      rw [← pointP_at_half, ← uPt_at_half d]
      exact tendsto_lineMapPath (tendsto_pointP_half hx_sub2) (tendsto_uPt_half d hx_sub2)
    exact lineMapPath_ptMidAC_bPt_ne_down d (tendsto_nhds_unique hlim2 hlim1)
  have hfreq12 :
      (∃ᶠ n in atTop,
        (⟦pointP (seqX n) (1 / 2)⟧, (⟦uZero (seqX n) (1 / 2)⟧ : TetraOrbifold)) ∈ P.sets 1) ∨
      (∃ᶠ n in atTop,
        (⟦pointP (seqX n) (1 / 2)⟧, (⟦uZero (seqX n) (1 / 2)⟧ : TetraOrbifold)) ∈ P.sets 2) := by
    refine frequently_or_distrib.mp (hnot0.frequently.mono fun n hn0 ↦ ?_)
    obtain ⟨i, hi⟩ := P.toLocallyCompactPartition.exists_mem_sets
      (⟦pointP (seqX n) (1 / 2)⟧, (⟦uZero (seqX n) (1 / 2)⟧ : TetraOrbifold))
    fin_cases i
    · exact absurd hi hn0
    · exact Or.inl hi
    · exact Or.inr hi
  suffices hgen : ∀ (P₁ : Topology.GeodesicMotionPlanningPartition TetraOrbifold 3)
      (h0₁ : (⟦ptMidAC⟧, ⟦ptMidBD⟧) ∈ P₁.sets 0),
      P₁.rules 0 ⟨(⟦ptMidAC⟧, ⟦ptMidBD⟧), h0₁⟩ = lineMapPath ptMidAC ptBDown →
      (∃ᶠ n in atTop,
        (⟦pointP (seqX n) (1 / 2)⟧, (⟦uZero (seqX n) (1 / 2)⟧ : TetraOrbifold)) ∈ P₁.sets 1) →
      ∃ (φ : ℕ → ℕ) (dir₁ : CutDir), StrictMono φ ∧
        ∀ k, ∃ h1 : (⟦pointP (seqX (φ k)) (1 / 2)⟧, ⟦uZero (seqX (φ k)) (1 / 2)⟧) ∈ P₁.sets 1,
          P₁.rules 1 ⟨_, h1⟩ = lineMapPath (pointP (seqX (φ k)) (1 / 2))
            (uPt dir₁ (seqX (φ k)) (1 / 2)) by
    rcases hfreq12 with hf1 | hf2
    · exact ⟨P, h0, hrule0, hgen P h0 hrule0 hf1⟩
    · let P₁ := reindexPartition P (Equiv.swap (1 : Fin 3) 2)
      have hswap0 : (Equiv.swap (1 : Fin 3) 2).symm 0 = 0 := by decide
      have hswap1 : (Equiv.swap (1 : Fin 3) 2).symm 1 = 2 := by decide
      have h0₁ : (⟦ptMidAC⟧, ⟦ptMidBD⟧) ∈ P₁.sets 0 := by
        dsimp only [P₁, reindexPartition]; rwa [hswap0]
      have hrule0₁ : P₁.rules 0 ⟨(⟦ptMidAC⟧, ⟦ptMidBD⟧), h0₁⟩ = lineMapPath ptMidAC ptBDown :=
        (reindexPartition_rules_apply P (Equiv.swap (1 : Fin 3) 2) hswap0 h0 h0₁).trans hrule0
      have hf1' : ∃ᶠ n in atTop,
          (⟦pointP (seqX n) (1 / 2)⟧, (⟦uZero (seqX n) (1 / 2)⟧ : TetraOrbifold)) ∈ P₁.sets 1 := by
        dsimp only [P₁, reindexPartition]; simpa only [hswap1] using hf2
      exact ⟨P₁, h0₁, hrule0₁, hgen P₁ h0₁ hrule0₁ hf1'⟩
  intro P₁ _ _ hf1
  obtain ⟨ψ, hψ_mono, hψ⟩ := extraction_of_frequently_atTop hf1
  have hcases : ∀ k, ∃ d : CutDir,
      P₁.rules 1 ⟨_, hψ k⟩ = lineMapPath (pointP (seqX (ψ k)) (1 / 2))
        (uPt d (seqX (ψ k)) (1 / 2)) := fun k ↦ by
    have hend := (P₁.isGeodesicRule 1).1 ⟨_, hψ k⟩
    have hgeo := (P₁.isGeodesicRule 1).2 ⟨_, hψ k⟩
    rcases three_geodesicPaths_at_uZero (seqX_inInteriorACM (ψ k)) hgeo hend.1 hend.2 with
      h | h | h
    · exact ⟨.up, h⟩
    · exact ⟨.right, h⟩
    · exact ⟨.left, h⟩
  choose dFun hdFun using hcases
  have hfreq_all : ∃ᶠ k in atTop, dFun k = .up ∨ dFun k = .right ∨ dFun k = .left :=
    Frequently.of_forall fun k ↦ by cases dFun k <;> simp
  obtain ⟨dir₁, hdir_freq⟩ : ∃ d : CutDir, ∃ᶠ k in atTop, dFun k = d := by
    rcases frequently_or_distrib.mp hfreq_all with h | h
    · exact ⟨.up, h⟩
    · rcases frequently_or_distrib.mp h with h | h <;> [exact ⟨.right, h⟩; exact ⟨.left, h⟩]
  obtain ⟨θ, hθ_mono, hθ⟩ := extraction_of_frequently_atTop hdir_freq
  refine ⟨ψ ∘ θ, dir₁, hψ_mono.comp hθ_mono, fun k ↦ ⟨hψ (θ k), ?_⟩⟩
  dsimp only [Function.comp_apply]; rw [hdFun (θ k), hθ k]

private lemma contradict_down
    (P : Topology.GeodesicMotionPlanningPartition TetraOrbifold 3)
    (h0 : (⟦ptMidAC⟧, ⟦ptMidBD⟧) ∈ P.sets 0)
    (hrule0 : P.rules 0 ⟨(⟦ptMidAC⟧, ⟦ptMidBD⟧), h0⟩ = lineMapPath ptMidAC ptBDown) :
    False := by
  obtain ⟨P₁, h0₁, hrule0₁, φ, dir₁, hφ_mono, hP₁_1⟩ := exists_sets_one_subseq P h0 hrule0
  let x' : ℕ → ℝ := fun n ↦ seqX (φ n)
  let P' : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ pointP (x' n) (1 / 2)
  let U' : ℕ → TetraOrbifold := fun n ↦ ⟦uZero (x' n) (1 / 2)⟧
  let Q : ℕ → ℕ → TetraOrbifold := fun n m ↦ ⟦branchLiftA dir₁ (x' n) (1 / 2) m⟧
  have hx'_ACM : ∀ n, InInteriorACM (x' n) (1 / 2) := fun n ↦ seqX_inInteriorACM (φ n)
  have hx'_tend : Tendsto x' atTop (𝓝 (1 / 2)) := tendsto_seqX.comp hφ_mono.tendsto_atTop
  have hP'_tend : Tendsto (fun n ↦ (⟦P' n⟧ : TetraOrbifold)) atTop (𝓝 ⟦ptMidAC⟧) := by
    rw [← pointP_at_half]
    exact continuous_quotient_mk'.continuousAt.tendsto.comp (tendsto_pointP_half hx'_tend)
  have hU'_tend : Tendsto U' atTop (𝓝 ⟦ptMidBD⟧) := by
    rw [← bPt_mk_eq_ptMidBD .up, ← uPt_at_half .up]
    exact continuous_quotient_mk'.continuousAt.tendsto.comp (tendsto_uPt_half .up hx'_tend)
  have hnot0 : ∃ N₁ : ℕ, ∀ n ≥ N₁, ∃ M₁ : ℕ, ∀ m ≥ M₁, (⟦P' n⟧, Q n m) ∉ P₁.sets 0 := by
    by_contra hall; push Not at hall
    have hdiag : ∀ k : ℕ, ∃ n ≥ k, ∃ m ≥ k, (⟦P' n⟧, Q n m) ∈ P₁.sets 0 := fun k ↦ by
      obtain ⟨n, hn, hm_all⟩ := hall k; obtain ⟨m, hm, hmem⟩ := hm_all k; exact ⟨n, hn, m, hm, hmem⟩
    choose nD hnD mD hmD hD_mem using hdiag
    have hn_top : Tendsto nD atTop atTop := tendsto_atTop_mono hnD tendsto_id
    have hm_top : Tendsto mD atTop atTop := tendsto_atTop_mono hmD tendsto_id
    have hx_diag : Tendsto (fun k ↦ x' (nD k)) atTop (𝓝 (1 / 2)) := hx'_tend.comp hn_top
    have hP_diag : Tendsto (fun k ↦ (⟦P' (nD k)⟧ : TetraOrbifold)) atTop (𝓝 ⟦ptMidAC⟧) :=
      hP'_tend.comp hn_top
    have hQ_diag : Tendsto (fun k ↦ Q (nD k) (mD k)) atTop (𝓝 ⟦ptMidBD⟧) := by
      rw [← bPt_mk_eq_ptMidBD (otherDirs dir₁).1, ← uPt_at_half (otherDirs dir₁).1]
      exact continuous_quotient_mk'.continuousAt.tendsto.comp
        (tendsto_branchLiftA dir₁ hx_diag hm_top)
    let qD : ℕ → P₁.sets 0 := fun k ↦ ⟨_, hD_mem k⟩
    have hqD_tend : Tendsto qD atTop (𝓝 ⟨(⟦ptMidAC⟧, ⟦ptMidBD⟧), h0₁⟩) :=
      tendsto_subtype_rng.mpr (hP_diag.prodMk_nhds hQ_diag)
    have hrule_diag : Tendsto (fun k ↦ P₁.rules 0 (qD k)) atTop
        (𝓝 (lineMapPath ptMidAC ptBDown)) :=
      hrule0₁ ▸ (P₁.rules 0).continuous.continuousAt.tendsto.comp hqD_tend
    have hfreqAB := frequently_or_distrib.mp (Frequently.of_forall (f := atTop) fun k ↦
      two_geodesicPaths_branch dir₁ (hx'_ACM (nD k)) (mD k) ((P₁.isGeodesicRule 0).2 (qD k))
        ((P₁.isGeodesicRule 0).1 (qD k)).1 ((P₁.isGeodesicRule 0).1 (qD k)).2)
    rcases hfreqAB with hfreqA | hfreqB
    · obtain ⟨θ, hθ_mono, hθ⟩ := extraction_of_frequently_atTop hfreqA
      have hx_sub := hx_diag.comp hθ_mono.tendsto_atTop
      have hm_sub := hm_top.comp hθ_mono.tendsto_atTop
      have h2 : Tendsto (fun j ↦ P₁.rules 0 (qD (θ j))) atTop
          (𝓝 (lineMapPath ptMidAC (bPt (otherDirs dir₁).1))) := by
        rw [show (fun j ↦ P₁.rules 0 (qD (θ j))) =
            fun j ↦ lineMapPath (P' (nD (θ j)))
              (branchLiftA dir₁ (x' (nD (θ j))) (1 / 2) (mD (θ j))) from funext hθ,
          ← pointP_at_half, ← uPt_at_half (otherDirs dir₁).1]
        exact tendsto_lineMapPath (tendsto_pointP_half hx_sub)
          (tendsto_branchLiftA dir₁ hx_sub hm_sub)
      exact lineMapPath_ptMidAC_bPt_ne_down _
        (tendsto_nhds_unique h2 (hrule_diag.comp hθ_mono.tendsto_atTop))
    · obtain ⟨θ, hθ_mono, hθ⟩ := extraction_of_frequently_atTop hfreqB
      have hx_sub := hx_diag.comp hθ_mono.tendsto_atTop
      have hm_sub := hm_top.comp hθ_mono.tendsto_atTop
      have h2 : Tendsto (fun j ↦ P₁.rules 0 (qD (θ j))) atTop
          (𝓝 (lineMapPath ptMidAC (bPt (otherDirs dir₁).2))) := by
        rw [show (fun j ↦ P₁.rules 0 (qD (θ j))) =
            fun j ↦ lineMapPath (P' (nD (θ j)))
              (branchLiftB dir₁ (x' (nD (θ j))) (1 / 2) (mD (θ j))) from funext hθ,
          ← pointP_at_half, ← uPt_at_half (otherDirs dir₁).2]
        exact tendsto_lineMapPath (tendsto_pointP_half hx_sub)
          (tendsto_branchLiftB dir₁ hx_sub hm_sub)
      exact lineMapPath_ptMidAC_bPt_ne_down _
        (tendsto_nhds_unique h2 (hrule_diag.comp hθ_mono.tendsto_atTop))
  obtain ⟨N₁, hN₁⟩ := hnot0
  have hmem2 : ∀ n ≥ N₁, ∃ M₂ : ℕ, ∀ m ≥ M₂, (⟦P' n⟧, Q n m) ∈ P₁.sets 2 := fun n hn ↦ by
    obtain ⟨M₁, hM₁⟩ := hN₁ n hn
    obtain ⟨h1_n, hrule1_n⟩ := hP₁_1 n
    have hnot1 : ∀ᶠ m in atTop, (⟦P' n⟧, Q n m) ∉ P₁.sets 1 := by
      by_contra hfreq
      rw [not_eventually] at hfreq; push Not at hfreq
      obtain ⟨ψ, hψ_mono, hψ⟩ := extraction_of_frequently_atTop hfreq
      have hQ_sub : Tendsto (fun k ↦ Q n (ψ k)) atTop (𝓝 (U' n)) := by
        rw [show U' n = ⟦uPt (otherDirs dir₁).1 (x' n) (1 / 2)⟧ from
          (uPt_mk_eq_uZero _ _ _).symm]
        exact continuous_quotient_mk'.continuousAt.tendsto.comp
          (tendsto_branchLiftA dir₁ tendsto_const_nhds hψ_mono.tendsto_atTop)
      let qS : ℕ → P₁.sets 1 := fun k ↦ ⟨_, hψ k⟩
      have hqS_tend : Tendsto qS atTop (𝓝 ⟨(⟦P' n⟧, U' n), h1_n⟩) :=
        tendsto_subtype_rng.mpr (tendsto_const_nhds.prodMk_nhds hQ_sub)
      have hrule_tend : Tendsto (fun k ↦ P₁.rules 1 (qS k)) atTop
          (𝓝 (lineMapPath (P' n) (uPt dir₁ (x' n) (1 / 2)))) :=
        hrule1_n ▸ (P₁.rules 1).continuous.continuousAt.tendsto.comp hqS_tend
      have hfreqAB := frequently_or_distrib.mp (Frequently.of_forall (f := atTop) fun k ↦
        two_geodesicPaths_branch dir₁ (hx'_ACM n) (ψ k) ((P₁.isGeodesicRule 1).2 (qS k))
          ((P₁.isGeodesicRule 1).1 (qS k)).1 ((P₁.isGeodesicRule 1).1 (qS k)).2)
      rcases hfreqAB with hfreqA | hfreqB
      · obtain ⟨θ, hθ_mono, hθ⟩ := extraction_of_frequently_atTop hfreqA
        have h2 : Tendsto (fun j ↦ P₁.rules 1 (qS (θ j))) atTop
            (𝓝 (lineMapPath (P' n) (uPt (otherDirs dir₁).1 (x' n) (1 / 2)))) := by
          rw [show (fun j ↦ P₁.rules 1 (qS (θ j))) =
              fun j ↦ lineMapPath (P' n) (branchLiftA dir₁ (x' n) (1 / 2) (ψ (θ j))) from
            funext hθ]
          exact tendsto_lineMapPath tendsto_const_nhds
            (tendsto_branchLiftA dir₁ tendsto_const_nhds
              (hψ_mono.tendsto_atTop.comp hθ_mono.tendsto_atTop))
        exact (otherDirs_fst_ne dir₁).symm (lineMapPath_pointP_uPt_inj (hx'_ACM n)
          (tendsto_nhds_unique (hrule_tend.comp hθ_mono.tendsto_atTop) h2))
      · obtain ⟨θ, hθ_mono, hθ⟩ := extraction_of_frequently_atTop hfreqB
        have h2 : Tendsto (fun j ↦ P₁.rules 1 (qS (θ j))) atTop
            (𝓝 (lineMapPath (P' n) (uPt (otherDirs dir₁).2 (x' n) (1 / 2)))) := by
          rw [show (fun j ↦ P₁.rules 1 (qS (θ j))) =
              fun j ↦ lineMapPath (P' n) (branchLiftB dir₁ (x' n) (1 / 2) (ψ (θ j))) from
            funext hθ]
          exact tendsto_lineMapPath tendsto_const_nhds
            (tendsto_branchLiftB dir₁ tendsto_const_nhds
              (hψ_mono.tendsto_atTop.comp hθ_mono.tendsto_atTop))
        exact (otherDirs_snd_ne dir₁).symm (lineMapPath_pointP_uPt_inj (hx'_ACM n)
          (tendsto_nhds_unique (hrule_tend.comp hθ_mono.tendsto_atTop) h2))
    obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp hnot1
    refine ⟨max M₁ M₂, fun m hm ↦ ?_⟩
    obtain ⟨i, hi⟩ := P₁.toLocallyCompactPartition.exists_mem_sets (⟦P' n⟧, Q n m)
    fin_cases i
    · exact absurd hi (hM₁ m (le_trans (le_max_left _ _) hm))
    · exact absurd hi (hM₂ m (le_trans (le_max_right _ _) hm))
    · exact hi
  have hbool_n : ∀ n ≥ N₁, ∃ useA : Bool, ∃ mSeq : ℕ → ℕ, Tendsto mSeq atTop atTop ∧
      ∀ k, ∃ h2 : (⟦P' n⟧, Q n (mSeq k)) ∈ P₁.sets 2,
        P₁.rules 2 ⟨_, h2⟩ = lineMapPath (P' n)
          (if useA then branchLiftA dir₁ (x' n) (1 / 2) (mSeq k)
           else branchLiftB dir₁ (x' n) (1 / 2) (mSeq k)) := fun n hn ↦ by
    obtain ⟨M₂, hM₂⟩ := hmem2 n hn
    have hfreqAB :
        (∃ᶠ m in atTop, ∃ hm : (⟦P' n⟧, Q n m) ∈ P₁.sets 2,
          P₁.rules 2 ⟨_, hm⟩ = lineMapPath (P' n) (branchLiftA dir₁ (x' n) (1 / 2) m)) ∨
        (∃ᶠ m in atTop, ∃ hm : (⟦P' n⟧, Q n m) ∈ P₁.sets 2,
          P₁.rules 2 ⟨_, hm⟩ = lineMapPath (P' n) (branchLiftB dir₁ (x' n) (1 / 2) m)) := by
      refine frequently_or_distrib.mp
        (Eventually.frequently (eventually_atTop.mpr ⟨M₂, fun m hm ↦ ?_⟩))
      have hm2 := hM₂ m hm
      rcases two_geodesicPaths_branch dir₁ (hx'_ACM n) m ((P₁.isGeodesicRule 2).2 ⟨_, hm2⟩)
          ((P₁.isGeodesicRule 2).1 ⟨_, hm2⟩).1 ((P₁.isGeodesicRule 2).1 ⟨_, hm2⟩).2 with
        hA | hB
      · exact Or.inl ⟨hm2, hA⟩
      · exact Or.inr ⟨hm2, hB⟩
    rcases hfreqAB with hfreqA | hfreqB
    · obtain ⟨ψ, hψ_mono, hψ⟩ := extraction_of_frequently_atTop hfreqA
      exact ⟨true, ψ, hψ_mono.tendsto_atTop, fun k ↦ by simpa using hψ k⟩
    · obtain ⟨ψ, hψ_mono, hψ⟩ := extraction_of_frequently_atTop hfreqB
      exact ⟨false, ψ, hψ_mono.tendsto_atTop, fun k ↦ by simpa using hψ k⟩
  have hfreq_bool :
      (∃ᶠ n in atTop, ∃ mSeq : ℕ → ℕ, Tendsto mSeq atTop atTop ∧
        ∀ k, ∃ h2 : (⟦P' n⟧, Q n (mSeq k)) ∈ P₁.sets 2,
          P₁.rules 2 ⟨_, h2⟩ = lineMapPath (P' n) (branchLiftA dir₁ (x' n) (1 / 2) (mSeq k))) ∨
      (∃ᶠ n in atTop, ∃ mSeq : ℕ → ℕ, Tendsto mSeq atTop atTop ∧
        ∀ k, ∃ h2 : (⟦P' n⟧, Q n (mSeq k)) ∈ P₁.sets 2,
          P₁.rules 2 ⟨_, h2⟩ = lineMapPath (P' n) (branchLiftB dir₁ (x' n) (1 / 2) (mSeq k))) := by
    refine frequently_or_distrib.mp
      (Eventually.frequently (eventually_atTop.mpr ⟨N₁, fun n hn ↦ ?_⟩))
    obtain ⟨useA, mSeq, hmSeq, h2⟩ := hbool_n n hn
    cases useA
    · exact Or.inr ⟨mSeq, hmSeq, by simpa using h2⟩
    · exact Or.inl ⟨mSeq, hmSeq, by simpa using h2⟩
  have hfinal_of_const : ∀ (dir₂ d_other : CutDir)
      (chosenLift otherLift : ℝ → ℝ → ℕ → EuclideanSpace ℝ (Fin 2)),
      d_other ≠ dir₁ → d_other ≠ dir₂ →
      (∀ n m, (⟦otherLift (x' n) (1 / 2) m⟧ : TetraOrbifold) = Q n m) →
      (∀ n m, inClosedHexagon (x' n) (1 / 2) (otherLift (x' n) (1 / 2) m)) →
      (∀ n m, lineMapPath (P' n) (chosenLift (x' n) (1 / 2) m) ≠
        lineMapPath (P' n) (otherLift (x' n) (1 / 2) m)) →
      (∀ n, Tendsto (fun m ↦ otherLift (x' n) (1 / 2) m) atTop
        (𝓝 (uPt d_other (x' n) (1 / 2)))) →
      (∀ {x : ℕ → ℝ} {m : ℕ → ℕ}, Tendsto x atTop (𝓝 (1 / 2)) → Tendsto m atTop atTop →
        Tendsto (fun j ↦ otherLift (x j) (1 / 2) (m j)) atTop (𝓝 (bPt d_other))) →
      (∃ᶠ n in atTop, ∃ mSeq : ℕ → ℕ, Tendsto mSeq atTop atTop ∧
        ∀ k, ∃ h2 : (⟦P' n⟧, Q n (mSeq k)) ∈ P₁.sets 2,
          P₁.rules 2 ⟨_, h2⟩ = lineMapPath (P' n) (chosenLift (x' n) (1 / 2) (mSeq k))) →
      False := by
    intro dir₂ d_other chosenLift otherLift hne₁ _ hmk_other hcl_other hpath_ne
      htend_fixed htend_diag hfreq_n
    obtain ⟨nSeq, hnSeq_mono, hnSeq⟩ := extraction_of_frequently_atTop hfreq_n
    have hdiag_choice : ∀ j : ℕ, ∃ (m_j : ℕ) (z_j : EuclideanSpace ℝ (Fin 2)),
        j ≤ m_j ∧
        inOpenHexagon (x' (nSeq j)) (1 / 2) z_j ∧
        dist (⟦z_j⟧ : TetraOrbifold) (U' (nSeq j)) < 1 / (j + 1 : ℝ) ∧
        (⟦P' (nSeq j)⟧, (⟦z_j⟧ : TetraOrbifold)) ∈ P₁.sets 0 ∧
        dist z_j (otherLift (x' (nSeq j)) (1 / 2) m_j) ≤
          (1 / (j + 1 : ℝ)) * dist (otherLift (x' (nSeq j)) (1 / 2) m_j) (P' (nSeq j)) := by
      intro j
      let n := nSeq j
      obtain ⟨mSeq, hmSeq_top, hmSeq_rule⟩ := hnSeq j
      obtain ⟨h1_n, hrule1_n⟩ := hP₁_1 n
      have hne_path₁ : P₁.rules 1 ⟨(⟦P' n⟧, U' n), h1_n⟩ ≠
          lineMapPath (P' n) (uPt d_other (x' n) (1 / 2)) := by
        rw [hrule1_n]
        exact fun heq ↦ hne₁.symm (lineMapPath_pointP_uPt_inj (hx'_ACM n) heq)
      obtain ⟨W₁, δ₁, hW₁_open, hW₁_mem, hδ₁, hW₁_avoid⟩ := exists_ball_avoiding P₁ h1_n hne_path₁
      have hQ_tend : Tendsto (fun k ↦ Q n (mSeq k)) atTop (𝓝 (U' n)) := by
        rw [show U' n = ⟦uPt d_other (x' n) (1 / 2)⟧ from (uPt_mk_eq_uZero _ _ _).symm]
        simp only [← hmk_other]
        exact continuous_quotient_mk'.continuousAt.tendsto.comp ((htend_fixed n).comp hmSeq_top)
      have hpath_tend : Tendsto (fun k ↦ lineMapPath (P' n) (otherLift (x' n) (1 / 2) (mSeq k)))
          atTop (𝓝 (lineMapPath (P' n) (uPt d_other (x' n) (1 / 2)))) :=
        tendsto_lineMapPath tendsto_const_nhds ((htend_fixed n).comp hmSeq_top)
      have hm_ev : ∀ᶠ k in atTop, j ≤ mSeq k ∧
          dist (Q n (mSeq k)) (U' n) < min (δ₁ / 2) (1 / (2 * (j + 1 : ℝ))) ∧
          lineMapPath (P' n) (otherLift (x' n) (1 / 2) (mSeq k)) ∈ W₁ :=
        (hmSeq_top.eventually (eventually_ge_atTop j)).and
          ((hQ_tend.eventually (Metric.ball_mem_nhds _ (lt_min (half_pos hδ₁) (by positivity)))).and
            (hpath_tend.eventually (hW₁_open.mem_nhds hW₁_mem)))
      obtain ⟨k_j, hkj_ge, hkj_dist, hkj_W₁⟩ := hm_ev.exists
      let m_j := mSeq k_j
      let z₀ := otherLift (x' n) (1 / 2) m_j
      let Q₀ := Q n m_j
      obtain ⟨h2_0, hrule2_0⟩ := hmSeq_rule k_j
      have hne_path₂ : P₁.rules 2 ⟨(⟦P' n⟧, Q₀), h2_0⟩ ≠ lineMapPath (P' n) z₀ := by
        rw [hrule2_0]; exact hpath_ne n m_j
      obtain ⟨W₂, δ₂, hW₂_open, hW₂_mem, hδ₂, hW₂_avoid⟩ := exists_ball_avoiding P₁ h2_0 hne_path₂
      let eps : ℕ → ℝ := fun ℓ ↦ 1 / (ℓ + 1 : ℝ)
      let z' : ℕ → EuclideanSpace ℝ (Fin 2) := fun ℓ ↦ AffineMap.lineMap z₀ (P' n) (eps ℓ)
      have heps_tend : Tendsto eps atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hz'_tend : Tendsto z' atTop (𝓝 z₀) := by
        simpa [z'] using tendsto_lineMap_vec (a₀ := z₀) (b₀ := P' n)
          tendsto_const_nhds tendsto_const_nhds heps_tend
      have hQ'_tend : Tendsto (fun ℓ ↦ (⟦z' ℓ⟧ : TetraOrbifold)) atTop (𝓝 Q₀) := by
        rw [show Q₀ = ⟦z₀⟧ from (hmk_other n m_j).symm]
        exact continuous_quotient_mk'.continuousAt.tendsto.comp hz'_tend
      have hpath'_tend : Tendsto (fun ℓ ↦ lineMapPath (P' n) (z' ℓ)) atTop
          (𝓝 (lineMapPath (P' n) z₀)) :=
        tendsto_lineMapPath tendsto_const_nhds hz'_tend
      have hℓ_ev : ∀ᶠ ℓ in atTop, j ≤ ℓ ∧
          dist (⟦z' ℓ⟧ : TetraOrbifold) Q₀ < min δ₂ (min (δ₁ / 2) (1 / (2 * (j + 1 : ℝ)))) ∧
          lineMapPath (P' n) (z' ℓ) ∈ W₁ ∩ W₂ :=
        (eventually_ge_atTop j).and
          ((hQ'_tend.eventually (Metric.ball_mem_nhds _
            (lt_min hδ₂ (lt_min (half_pos hδ₁) (by positivity))))).and
            (hpath'_tend.eventually ((hW₁_open.inter hW₂_open).mem_nhds ⟨hkj_W₁, hW₂_mem⟩)))
      obtain ⟨ℓ_j, hℓj_ge, hℓj_dist, hℓj_W₁, hℓj_W₂⟩ := hℓ_ev.exists
      have hz'_open : inOpenHexagon (x' n) (1 / 2) (z' ℓ_j) :=
        inOpenHexagon_lineMap (hx'_ACM n) (hcl_other n m_j) (by dsimp [eps]; positivity)
          (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) ℓ_j]) (by positivity))
      have hdist_U : dist (⟦z' ℓ_j⟧ : TetraOrbifold) (U' n) < 1 / (j + 1 : ℝ) := by
        have h1 : dist (⟦z' ℓ_j⟧ : TetraOrbifold) Q₀ < 1 / (2 * (j + 1 : ℝ)) :=
          hℓj_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        have h2 : dist Q₀ (U' n) < 1 / (2 * (j + 1 : ℝ)) := hkj_dist.trans_le (min_le_right _ _)
        have hsum : (1 : ℝ) / (2 * (j + 1 : ℝ)) + 1 / (2 * (j + 1 : ℝ)) = 1 / (j + 1 : ℝ) := by
          field_simp; ring
        linarith [dist_triangle (⟦z' ℓ_j⟧ : TetraOrbifold) Q₀ (U' n)]
      have hnot1 : (⟦P' n⟧, (⟦z' ℓ_j⟧ : TetraOrbifold)) ∉ P₁.sets 1 := fun hmem1 ↦ by
        have hball1 : dist (⟦z' ℓ_j⟧ : TetraOrbifold) (U' n) < δ₁ := by
          have h1 : dist (⟦z' ℓ_j⟧ : TetraOrbifold) Q₀ < δ₁ / 2 :=
            hℓj_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
          have h2 : dist Q₀ (U' n) < δ₁ / 2 := hkj_dist.trans_le (min_le_left _ _)
          linarith [dist_triangle (⟦z' ℓ_j⟧ : TetraOrbifold) Q₀ (U' n)]
        have heq := unique_geodesicPath_of_inOpenHexagon_eq (hx'_ACM n) hz'_open
          ((P₁.isGeodesicRule 1).2 ⟨_, hmem1⟩) ((P₁.isGeodesicRule 1).1 ⟨_, hmem1⟩).1
          ((P₁.isGeodesicRule 1).1 ⟨_, hmem1⟩).2
        exact hW₁_avoid _ hball1 hmem1 (heq ▸ hℓj_W₁)
      have hnot2 : (⟦P' n⟧, (⟦z' ℓ_j⟧ : TetraOrbifold)) ∉ P₁.sets 2 := fun hmem2 ↦ by
        have hball2 : dist (⟦z' ℓ_j⟧ : TetraOrbifold) Q₀ < δ₂ := hℓj_dist.trans_le (min_le_left _ _)
        have heq := unique_geodesicPath_of_inOpenHexagon_eq (hx'_ACM n) hz'_open
          ((P₁.isGeodesicRule 2).2 ⟨_, hmem2⟩) ((P₁.isGeodesicRule 2).1 ⟨_, hmem2⟩).1
          ((P₁.isGeodesicRule 2).1 ⟨_, hmem2⟩).2
        exact hW₂_avoid _ hball2 hmem2 (heq ▸ hℓj_W₂)
      have hmem0 : (⟦P' n⟧, (⟦z' ℓ_j⟧ : TetraOrbifold)) ∈ P₁.sets 0 := by
        obtain ⟨i, hi⟩ := P₁.toLocallyCompactPartition.exists_mem_sets
          (⟦P' n⟧, (⟦z' ℓ_j⟧ : TetraOrbifold))
        fin_cases i
        · exact hi
        · exact absurd hi hnot1
        · exact absurd hi hnot2
      have hdist_z : dist (z' ℓ_j) z₀ ≤ (1 / (j + 1 : ℝ)) * dist z₀ (P' n) := by
        have hd : dist (z' ℓ_j) z₀ = eps ℓ_j * dist z₀ (P' n) := by
          rw [dist_eq_norm, show z' ℓ_j - z₀ = eps ℓ_j • (P' n - z₀) from by
            simp only [z', AffineMap.lineMap_apply_module']; module,
            norm_smul, Real.norm_of_nonneg (by dsimp [eps]; positivity), ← dist_eq_norm,
            dist_comm (P' n) z₀]
        rw [hd]
        refine mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.succ_le_succ hℓj_ge)) dist_nonneg
      exact ⟨m_j, z' ℓ_j, hkj_ge, hz'_open, hdist_U, hmem0, hdist_z⟩
    choose m_j z_j hm_j hz_open hU_dist hz_mem0 hz_dist using hdiag_choice
    have hn_top : Tendsto nSeq atTop atTop := hnSeq_mono.tendsto_atTop
    have hm_top : Tendsto m_j atTop atTop := tendsto_atTop_mono hm_j tendsto_id
    have hx_sub : Tendsto (fun j ↦ x' (nSeq j)) atTop (𝓝 (1 / 2)) := hx'_tend.comp hn_top
    have hP_sub : Tendsto (fun j ↦ (⟦P' (nSeq j)⟧ : TetraOrbifold)) atTop (𝓝 ⟦ptMidAC⟧) :=
      hP'_tend.comp hn_top
    have hU_sub : Tendsto (fun j ↦ U' (nSeq j)) atTop (𝓝 ⟦ptMidBD⟧) :=
      hU'_tend.comp hn_top
    have hinv_tend : Tendsto (fun j : ℕ ↦ (1 : ℝ) / (j + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hQ_sub : Tendsto (fun j ↦ (⟦z_j j⟧ : TetraOrbifold)) atTop (𝓝 ⟦ptMidBD⟧) := by
      refine tendsto_iff_dist_tendsto_zero.mpr
        (squeeze_zero (g := fun j : ℕ ↦ 1 / (j + 1 : ℝ) + dist (U' (nSeq j)) ⟦ptMidBD⟧)
          (fun _ ↦ dist_nonneg) (fun j ↦ ?_) ?_)
      · exact (dist_triangle (⟦z_j j⟧ : TetraOrbifold) (U' (nSeq j)) ⟦ptMidBD⟧).trans
          (add_le_add (hU_dist j).le le_rfl)
      · simpa using hinv_tend.add (tendsto_iff_dist_tendsto_zero.mp hU_sub)
    have hother_tend : Tendsto (fun j ↦ otherLift (x' (nSeq j)) (1 / 2) (m_j j)) atTop
        (𝓝 (bPt d_other)) := htend_diag hx_sub hm_top
    have hP'_sub : Tendsto (fun j ↦ P' (nSeq j)) atTop (𝓝 ptMidAC) := by
      rw [← pointP_at_half]; exact tendsto_pointP_half hx_sub
    have hz_tend : Tendsto z_j atTop (𝓝 (bPt d_other)) := by
      refine tendsto_iff_dist_tendsto_zero.mpr
        (squeeze_zero (g := fun j : ℕ ↦ (1 / (j + 1 : ℝ)) *
            dist (otherLift (x' (nSeq j)) (1 / 2) (m_j j)) (P' (nSeq j)) +
          dist (otherLift (x' (nSeq j)) (1 / 2) (m_j j)) (bPt d_other))
          (fun _ ↦ dist_nonneg) (fun j ↦ ?_) ?_)
      · exact (dist_triangle (z_j j) (otherLift (x' (nSeq j)) (1 / 2) (m_j j)) (bPt d_other)).trans
          (add_le_add (hz_dist j) le_rfl)
      · have h1 : Tendsto (fun j : ℕ ↦ (1 / (j + 1 : ℝ)) *
            dist (otherLift (x' (nSeq j)) (1 / 2) (m_j j)) (P' (nSeq j))) atTop (𝓝 0) := by
          simpa using hinv_tend.mul (hother_tend.dist hP'_sub)
        have h2 : Tendsto (fun j : ℕ ↦ dist (otherLift (x' (nSeq j)) (1 / 2) (m_j j))
            (bPt d_other)) atTop (𝓝 0) := by
          simpa using hother_tend.dist (tendsto_const_nhds (x := bPt d_other))
        simpa using h1.add h2
    let qZ : ℕ → P₁.sets 0 := fun j ↦ ⟨_, hz_mem0 j⟩
    have hqZ_tend : Tendsto qZ atTop (𝓝 ⟨(⟦ptMidAC⟧, ⟦ptMidBD⟧), h0₁⟩) :=
      tendsto_subtype_rng.mpr (hP_sub.prodMk_nhds hQ_sub)
    have hlim1 : Tendsto (fun j ↦ P₁.rules 0 (qZ j)) atTop (𝓝 (lineMapPath ptMidAC ptBDown)) :=
      hrule0₁ ▸ (P₁.rules 0).continuous.continuousAt.tendsto.comp hqZ_tend
    have hlim2 : Tendsto (fun j ↦ P₁.rules 0 (qZ j)) atTop
        (𝓝 (lineMapPath ptMidAC (bPt d_other))) := by
      rw [show (fun j ↦ P₁.rules 0 (qZ j)) = fun j ↦ lineMapPath (P' (nSeq j)) (z_j j) from
        funext fun j ↦ unique_geodesicPath_of_inOpenHexagon_eq (hx'_ACM (nSeq j)) (hz_open j)
          ((P₁.isGeodesicRule 0).2 (qZ j)) ((P₁.isGeodesicRule 0).1 (qZ j)).1
          ((P₁.isGeodesicRule 0).1 (qZ j)).2]
      exact tendsto_lineMapPath hP'_sub hz_tend
    exact lineMapPath_ptMidAC_bPt_ne_down d_other (tendsto_nhds_unique hlim2 hlim1)
  rcases hfreq_bool with hA | hB
  · exact hfinal_of_const (otherDirs dir₁).1 (otherDirs dir₁).2
      (branchLiftA dir₁) (branchLiftB dir₁) (otherDirs_snd_ne dir₁) (otherDirs_ne dir₁).symm
      (fun n m ↦ branchLift_mk_eq dir₁ (x' n) (1 / 2) m)
      (fun n m ↦ branchLiftB_inClosedHexagon dir₁ (hx'_ACM n) m)
      (fun n m ↦ lineMapPath_branch_ne dir₁ (hx'_ACM n) m)
      (fun n ↦ tendsto_branchLiftB dir₁ tendsto_const_nhds tendsto_id)
      (fun hx hm ↦ by have h := tendsto_branchLiftB dir₁ hx hm; rwa [uPt_at_half] at h) hA
  · exact hfinal_of_const (otherDirs dir₁).2 (otherDirs dir₁).1
      (branchLiftB dir₁) (branchLiftA dir₁) (otherDirs_fst_ne dir₁) (otherDirs_ne dir₁)
      (fun _ _ ↦ rfl)
      (fun n m ↦ branchLiftA_inClosedHexagon dir₁ (hx'_ACM n) m)
      (fun n m ↦ (lineMapPath_branch_ne dir₁ (hx'_ACM n) m).symm)
      (fun n ↦ tendsto_branchLiftA dir₁ tendsto_const_nhds tendsto_id)
      (fun hx hm ↦ by have h := tendsto_branchLiftA dir₁ hx hm; rwa [uPt_at_half] at h) hB

/-- `TetraOrbifold` admits no geodesic motion-planning partition of size `3`. -/
theorem not_nonempty_geodesicMotionPlanningPartition_three :
    ¬ Nonempty (Topology.GeodesicMotionPlanningPartition TetraOrbifold 3) := by
  rintro ⟨P⟩
  obtain ⟨P₀, h0, hrule0⟩ := reduce_to_down P
  exact contradict_down P₀ h0 hrule0

/-- The normalized geodesic complexity of `TetraOrbifold` is at least `3`. -/
theorem three_le_geodesicComplexity_tetraOrbifold :
    (3 : ℕ∞) ≤ Topology.geodesicComplexity TetraOrbifold := by
  have : Nonempty TetraOrbifold := ⟨⟦0⟧⟩
  by_contra hlt
  rw [not_le] at hlt
  have hle2 : Topology.geodesicComplexity TetraOrbifold ≤ ((2 : ℕ) : ℕ∞) := by
    cases hgc : Topology.geodesicComplexity TetraOrbifold with
    | top => simp [hgc] at hlt
    | coe k =>
      rw [hgc] at hlt
      have hk : k < 3 := Nat.cast_lt.mp hlt
      exact_mod_cast Nat.le_of_lt_succ hk
  exact not_nonempty_geodesicMotionPlanningPartition_three
    (Topology.geodesicComplexity_le_natCast_iff.mp hle2)

end Papers.arxiv_2306_11059
