/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuya Inoue, Yusuke Nakamura, "Ehrhart
   theory on periodic graphs II: Stratified Ehrhart ring theory", arXiv:2310.19569,
   https://arxiv.org/abs/2310.19569, DOI: https://doi.org/10.5802/alco.445. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19569.SeparatingHalfspaces
public import Papers.arxiv_2310_19569.ThresholdGap
public import Papers.arxiv_2310_19569.TwoDimTriangulation

import Mathlib.Data.Finset.Sort

/-!
# Threshold Gap Inequality (Lemma 4.10) and Explicit Two-Dimensional Invariants

Formalizes the threshold gap inequality of Lemma 4.10 (re-exported from `ThresholdGap`) and the
explicit $2$-dimensional minimal boundary half-space cuts and closed-form separating weights of
Subsection 4.2 in Inoue–Nakamura (`arXiv:2310.19569`, Sections 4.1.5 and 4.2, `bound_v12.tex`
lines 1382–1497):

- **Section 4.1.5 (`\label{lem:rsineq}`, via `ThresholdGap`)**:
  `WeightedDirectedGraph.constructedCpx_le_alphaPrimeF_sub_alphaF` and
  `WeightedDirectedGraph.StratifiedInvariants.betaVertex_eq_alphaPrimeVal_sub_cpx`.
- **Section 4.2 (`\label{subsection:2dim}`, via `TwoDimTriangulation` and below)**:
  - Vertex ordering and triangulation: `twoDimOrderedVerts`, `tri2Dim`,
    `isRationalTriangulation_tri2Dim`, `isCycleAdaptedTriangulation_tri2Dim`.
  - Minimal boundary half-space cuts (`bound_v12.tex` lines 1467–1477): `twoDimLeftCut`,
    `twoDimRightCut`, `minFacetHalfspaceCuts_twoDimOrderedVerts_zero`,
    `minFacetHalfspaceCuts_twoDimOrderedVerts_interior`,
    `minFacetHalfspaceCuts_twoDimOrderedVerts_last`.
  - Closed-form separating weights $t_1, t_2 \in (0, 1)$ (`bound_v12.tex` lines 1482–1496):
    `twoDimScaleT1`, `twoDimScaleT1_mem_Ioo`, `twoDimScaleT1_satisfiesCondA`,
    `twoDimScaleT2`, `twoDimScaleT2_mem_Ioo`,
    `basisHalfspace_twoDimScaleT1_eq_twoDimScaleT2`, `twoDimScaleT2_satisfiesCondA`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2310_19569

open Set Finset Filter Topology Convex
open scoped BigOperators Pointwise NNReal ENNReal RealInnerProductSpace

namespace WeightedDirectedGraph

section TwoDimBoundaryAndWeights

variable {V E : Type*} (G : WeightedDirectedGraph V E) (L : Type*)
  [AddCommGroup L] [AddAction L V] [AddAction L E] [hG_per : G.IsPeriodicGraph L 2]

/-- Left boundary half-space cut $F^-_i := \{v_0, \ldots, v_i\}$ (`bound_v12.tex` line 1467,
zero-indexed). -/
noncomputable def twoDimLeftCut (hG : G.IsStronglyConnected)
    (σ : Set (LatticeReal L)) (i : Fin (G.twoDimVertCount L hG σ)) : Set (LatticeReal L) :=
  {z | ∃ j, j ≤ i ∧ G.twoDimOrderedVerts L hG σ j = z}

/-- Right boundary half-space cut $F^+_i := \{v_i, \ldots, v_{\ell - 1}\}$ (`bound_v12.tex`
line 1468, zero-indexed). -/
noncomputable def twoDimRightCut (hG : G.IsStronglyConnected)
    (σ : Set (LatticeReal L)) (i : Fin (G.twoDimVertCount L hG σ)) : Set (LatticeReal L) :=
  {z | ∃ j, i ≤ j ∧ G.twoDimOrderedVerts L hG σ j = z}

private lemma twoDimLeftCut_mem_facetHalfspaceCuts [Module.Free ℤ L] [Module.Finite ℤ L]
    (hG : G.IsStronglyConnected) [Nonempty V] {σ : Set (LatticeReal L)}
    (hσ : IsFacet (G.growthPolytope L) σ) (i : Fin (G.twoDimVertCount L hG σ)) :
    G.twoDimLeftCut L hG σ i ∈ G.facetHalfspaceCuts L σ (G.twoDimOrderedVerts L hG σ i) := by
  obtain ⟨d, hd_dir, hd_ne⟩ := G.twoDimFacetCoord_dir_ne_zero L hG hσ
  let ξ := G.twoDimFacetCoord L hG σ
  let v := G.twoDimOrderedVerts L hG σ
  have hv_mono : StrictMono (ξ ∘ v) := G.twoDimOrderedVerts_strictMono L hG σ
  have hξd : ξ d ≠ 0 := hd_ne
  refine (G.mem_facetHalfspaceCuts_iff L).mpr
    ⟨-ξ, fun _ ↦ ⟨d, hd_dir, by simp [hξd]⟩, ?_⟩
  ext z
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, LinearMap.neg_apply, neg_le_neg_iff,
    twoDimLeftCut]
  constructor
  · rintro ⟨j, hji, rfl⟩
    exact ⟨G.twoDimOrderedVerts_mem L hG σ j, hv_mono.monotone hji⟩
  · rintro ⟨hz, hle⟩
    rw [← Set.mem_inter_iff, ← G.range_twoDimOrderedVerts L hG hσ] at hz
    obtain ⟨j, rfl⟩ := hz
    exact ⟨j, hv_mono.le_iff_le.mp hle, rfl⟩

private lemma twoDimRightCut_mem_facetHalfspaceCuts [Module.Free ℤ L] [Module.Finite ℤ L]
    (hG : G.IsStronglyConnected) [Nonempty V] {σ : Set (LatticeReal L)}
    (hσ : IsFacet (G.growthPolytope L) σ) (i : Fin (G.twoDimVertCount L hG σ)) :
    G.twoDimRightCut L hG σ i ∈ G.facetHalfspaceCuts L σ (G.twoDimOrderedVerts L hG σ i) := by
  obtain ⟨d, hd_dir, hd_ne⟩ := G.twoDimFacetCoord_dir_ne_zero L hG hσ
  let ξ := G.twoDimFacetCoord L hG σ
  let v := G.twoDimOrderedVerts L hG σ
  have hv_mono : StrictMono (ξ ∘ v) := G.twoDimOrderedVerts_strictMono L hG σ
  refine (G.mem_facetHalfspaceCuts_iff L).mpr
    ⟨ξ, fun _ ↦ ⟨d, hd_dir, hd_ne⟩, ?_⟩
  ext z
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, twoDimRightCut]
  constructor
  · rintro ⟨j, hij, rfl⟩
    exact ⟨G.twoDimOrderedVerts_mem L hG σ j, hv_mono.monotone hij⟩
  · rintro ⟨hz, hle⟩
    rw [← Set.mem_inter_iff, ← G.range_twoDimOrderedVerts L hG hσ] at hz
    obtain ⟨j, rfl⟩ := hz
    exact ⟨j, hv_mono.le_iff_le.mp hle, rfl⟩

private lemma twoDim_facetHalfspaceCut_dichotomy [Module.Free ℤ L] [Module.Finite ℤ L]
    (hG : G.IsStronglyConnected) [Nonempty V] {σ : Set (LatticeReal L)}
    (hσ : IsFacet (G.growthPolytope L) σ) (i : Fin (G.twoDimVertCount L hG σ))
    {F : Set (LatticeReal L)}
    (hF : F ∈ G.facetHalfspaceCuts L σ (G.twoDimOrderedVerts L hG σ i)) :
    G.twoDimLeftCut L hG σ i ⊆ F ∨ G.twoDimRightCut L hG σ i ⊆ F := by
  obtain ⟨φ, hφ_nt, rfl⟩ := (G.mem_facetHalfspaceCuts_iff L).mp hF
  have hfr := G.twoDim_finrank_direction L hG hσ
  have hnt : Nontrivial (affineSpan ℝ σ).direction := Module.nontrivial_of_finrank_eq_succ hfr
  obtain ⟨d, hd_dir, hφd_ne⟩ := hφ_nt hnt
  let ξ := G.twoDimFacetCoord L hG σ
  let v := G.twoDimOrderedVerts L hG σ
  have hv_mono : StrictMono (ξ ∘ v) := G.twoDimOrderedVerts_strictMono L hG σ
  have hd_sub_ne : (⟨d, hd_dir⟩ : (affineSpan ℝ σ).direction) ≠ 0 := by
    intro h0
    have hd0 : d = 0 := congrArg Subtype.val h0
    exact hφd_ne (by rw [hd0, map_zero])
  have hspan : Submodule.span ℝ ({⟨d, hd_dir⟩} : Set (affineSpan ℝ σ).direction) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [hfr, finrank_span_singleton hd_sub_ne]
  have hcoord_slope : ∀ j : Fin (G.twoDimVertCount L hG σ),
      ∃ r : ℝ, v j - v i = r • d ∧
        φ (v j) - φ (v i) = r * φ d ∧
        ξ (v j) - ξ (v i) = r * ξ d := by
    intro j
    have hdiff_dir : v j - v i ∈ (affineSpan ℝ σ).direction := AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ σ (G.twoDimOrderedVerts_mem L hG σ j).2)
      (subset_affineSpan ℝ σ (G.twoDimOrderedVerts_mem L hG σ i).2)
    have hmem_span : (⟨v j - v i, hdiff_dir⟩ : (affineSpan ℝ σ).direction) ∈
        Submodule.span ℝ ({⟨d, hd_dir⟩} : Set (affineSpan ℝ σ).direction) := by
      rw [hspan]; trivial
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem_span
    have hv_eq : v j - v i = r • d := (congrArg Subtype.val hr).symm
    refine ⟨r, hv_eq, ?_, ?_⟩
    · rw [← map_sub φ, hv_eq, map_smul, smul_eq_mul]
    · rw [← map_sub ξ, hv_eq, map_smul, smul_eq_mul]
  have hξd_ne : ξ d ≠ 0 := by
    have hℓ2 := G.two_le_twoDimVertCount L hG hσ
    let j₀ : Fin (G.twoDimVertCount L hG σ) :=
      if hi0 : i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hj₀_ne : j₀ ≠ i := by
      dsimp only [j₀]; split_ifs with hi0
      · intro h; have : (1 : ℕ) = i.1 := congrArg Fin.val h; omega
      · intro h; exact hi0 (congrArg Fin.val h).symm
    obtain ⟨r, _, _, hξr⟩ := hcoord_slope j₀
    intro hξ0
    rw [hξ0, mul_zero, sub_eq_zero] at hξr
    exact hj₀_ne (hv_mono.injective hξr)
  let slope : ℝ := φ d / ξ d
  have hslope_eq : ∀ j : Fin (G.twoDimVertCount L hG σ),
      φ (v j) - φ (v i) = slope * (ξ (v j) - ξ (v i)) := by
    intro j
    obtain ⟨r, _, hφr, hξr⟩ := hcoord_slope j
    rw [hφr, hξr]
    dsimp only [slope]
    field_simp
  rcases le_total 0 slope with hsl_nn | hsl_np
  · right
    rintro _ ⟨j, hij, rfl⟩
    refine ⟨G.twoDimOrderedVerts_mem L hG σ j, ?_⟩
    have h1 := hslope_eq j
    have h2 : 0 ≤ ξ (v j) - ξ (v i) := sub_nonneg.mpr (hv_mono.monotone hij)
    change φ (v i) ≤ φ (v j)
    nlinarith
  · left
    rintro _ ⟨j, hji, rfl⟩
    refine ⟨G.twoDimOrderedVerts_mem L hG σ j, ?_⟩
    have h1 := hslope_eq j
    have h2 : ξ (v j) - ξ (v i) ≤ 0 := sub_nonpos.mpr (hv_mono.monotone hji)
    change φ (v i) ≤ φ (v j)
    nlinarith

/-- Minimal cuts at the left endpoint $v_0$: $\mathcal{H}''_{\sigma, v_0} = \{\{v_0\}\}$
(`bound_v12.tex` line 1474, zero-indexed). -/
theorem minFacetHalfspaceCuts_twoDimOrderedVerts_zero (hG : G.IsStronglyConnected) [Nonempty V]
    {σ : Set (LatticeReal L)} (hσ : IsFacet (G.growthPolytope L) σ) :
    G.minFacetHalfspaceCuts L σ
        (G.twoDimOrderedVerts L hG σ ⟨0, by have := G.two_le_twoDimVertCount L hG hσ; omega⟩) =
      {{G.twoDimOrderedVerts L hG σ ⟨0, by have := G.two_le_twoDimVertCount L hG hσ; omega⟩}} := by
  have : Module.Free ℤ L := hG_per.free_lattice
  have : Module.Finite ℤ L := hG_per.finite_lattice
  let i₀ : Fin (G.twoDimVertCount L hG σ) :=
    ⟨0, by have := G.two_le_twoDimVertCount L hG hσ; omega⟩
  have hleft_eq : G.twoDimLeftCut L hG σ i₀ = {G.twoDimOrderedVerts L hG σ i₀} := by
    ext z
    simp only [twoDimLeftCut, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨?_, fun hz ↦ ⟨i₀, le_rfl, hz.symm⟩⟩
    rintro ⟨j, hji, rfl⟩
    have hj0 : j = i₀ := Fin.ext (Nat.eq_zero_of_le_zero hji)
    rw [hj0]
  have hsub_all : ∀ F ∈ G.facetHalfspaceCuts L σ (G.twoDimOrderedVerts L hG σ i₀),
      {G.twoDimOrderedVerts L hG σ i₀} ⊆ F := by
    intro F hF
    rw [Set.singleton_subset_iff]
    have hmem : G.twoDimOrderedVerts L hG σ i₀ ∈ ({G.twoDimOrderedVerts L hG σ i₀} : Set _) := rfl
    rw [← hleft_eq] at hmem
    rcases G.twoDim_facetHalfspaceCut_dichotomy L hG hσ i₀ hF with hL | hR
    · exact hL hmem
    · exact hR ⟨i₀, le_rfl, rfl⟩
  have hmem_min : {G.twoDimOrderedVerts L hG σ i₀} ∈
      G.minFacetHalfspaceCuts L σ (G.twoDimOrderedVerts L hG σ i₀) := by
    refine (G.mem_minFacetHalfspaceCuts_iff L).mpr ⟨?_, fun F' hF' _ ↦ hsub_all F' hF'⟩
    rw [← hleft_eq]
    exact G.twoDimLeftCut_mem_facetHalfspaceCuts L hG hσ i₀
  ext F
  simp only [Set.mem_singleton_iff]
  refine ⟨fun hF ↦ ?_, fun hF ↦ ?_⟩
  · have hF_prop := (G.mem_minFacetHalfspaceCuts_iff L).mp hF
    have hm_prop := (G.mem_minFacetHalfspaceCuts_iff L).mp hmem_min
    exact Set.Subset.antisymm (hF_prop.2 _ hm_prop.1 (hsub_all F hF_prop.1)) (hsub_all F hF_prop.1)
  · rw [hF]
    exact hmem_min

/-- Minimal cuts at an interior vertex $v_i$ ($0 < i < \ell - 1$):
$\mathcal{H}''_{\sigma, v_i} = \{F^-_i, F^+_i\}$ (`bound_v12.tex` line 1475, zero-indexed). -/
theorem minFacetHalfspaceCuts_twoDimOrderedVerts_interior (hG : G.IsStronglyConnected) [Nonempty V]
    {σ : Set (LatticeReal L)} (hσ : IsFacet (G.growthPolytope L) σ)
    (i : Fin (G.twoDimVertCount L hG σ)) (hi0 : 0 < i.1)
    (hil : i.1 + 1 < G.twoDimVertCount L hG σ) :
    G.minFacetHalfspaceCuts L σ (G.twoDimOrderedVerts L hG σ i) =
      {G.twoDimLeftCut L hG σ i, G.twoDimRightCut L hG σ i} := by
  have : Module.Free ℤ L := hG_per.free_lattice
  have : Module.Finite ℤ L := hG_per.finite_lattice
  let v := G.twoDimOrderedVerts L hG σ
  have hnot_LR : ¬ (G.twoDimLeftCut L hG σ i ⊆ G.twoDimRightCut L hG σ i) := by
    intro hsub
    obtain ⟨j, hij, hvj⟩ := hsub ⟨⟨0, by omega⟩, Fin.le_def.mpr (Nat.zero_le i.1), rfl⟩
    have h0 : j.1 = 0 := congrArg Fin.val (G.twoDimOrderedVerts_injective L hG σ hvj)
    have : i.1 ≤ j.1 := hij
    omega
  have hnot_RL : ¬ (G.twoDimRightCut L hG σ i ⊆ G.twoDimLeftCut L hG σ i) := by
    intro hsub
    obtain ⟨j, hji, hvj⟩ := hsub
      ⟨⟨G.twoDimVertCount L hG σ - 1, by omega⟩, Fin.le_def.mpr (by dsimp only; omega), rfl⟩
    have hj_eq : j = ⟨G.twoDimVertCount L hG σ - 1, by omega⟩ :=
      G.twoDimOrderedVerts_injective L hG σ hvj
    have hl : j.1 = G.twoDimVertCount L hG σ - 1 := congrArg Fin.val hj_eq
    have : j.1 ≤ i.1 := hji
    omega
  have hL_min : G.twoDimLeftCut L hG σ i ∈ G.minFacetHalfspaceCuts L σ (v i) := by
    refine (G.mem_minFacetHalfspaceCuts_iff L).mpr
      ⟨G.twoDimLeftCut_mem_facetHalfspaceCuts L hG hσ i, fun F' hF' hsub ↦ ?_⟩
    rcases G.twoDim_facetHalfspaceCut_dichotomy L hG hσ i hF' with hL' | hR'
    · exact hL'
    · exact False.elim (hnot_RL (hR'.trans hsub))
  have hR_min : G.twoDimRightCut L hG σ i ∈ G.minFacetHalfspaceCuts L σ (v i) := by
    refine (G.mem_minFacetHalfspaceCuts_iff L).mpr
      ⟨G.twoDimRightCut_mem_facetHalfspaceCuts L hG hσ i, fun F' hF' hsub ↦ ?_⟩
    rcases G.twoDim_facetHalfspaceCut_dichotomy L hG hσ i hF' with hL' | hR'
    · exact False.elim (hnot_LR (hL'.trans hsub))
    · exact hR'
  ext F
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hF ↦ ?_, ?_⟩
  · have hF_prop := (G.mem_minFacetHalfspaceCuts_iff L).mp hF
    have hL_prop := (G.mem_minFacetHalfspaceCuts_iff L).mp hL_min
    have hR_prop := (G.mem_minFacetHalfspaceCuts_iff L).mp hR_min
    rcases G.twoDim_facetHalfspaceCut_dichotomy L hG hσ i hF_prop.1 with hL | hR
    · exact Or.inl (Set.Subset.antisymm (hF_prop.2 _ hL_prop.1 hL) hL)
    · exact Or.inr (Set.Subset.antisymm (hF_prop.2 _ hR_prop.1 hR) hR)
  · rintro (rfl | rfl)
    · exact hL_min
    · exact hR_min

/-- Minimal cuts at the right endpoint $v_{\ell - 1}$:
$\mathcal{H}''_{\sigma, v_{\ell - 1}} = \{\{v_{\ell - 1}\}\}$
(`bound_v12.tex` line 1476, zero-indexed). -/
theorem minFacetHalfspaceCuts_twoDimOrderedVerts_last (hG : G.IsStronglyConnected) [Nonempty V]
    {σ : Set (LatticeReal L)} (hσ : IsFacet (G.growthPolytope L) σ) :
    G.minFacetHalfspaceCuts L σ
        (G.twoDimOrderedVerts L hG σ
          ⟨G.twoDimVertCount L hG σ - 1, by have := G.two_le_twoDimVertCount L hG hσ; omega⟩) =
      {{G.twoDimOrderedVerts L hG σ
          ⟨G.twoDimVertCount L hG σ - 1, by have := G.two_le_twoDimVertCount L hG hσ; omega⟩}} := by
  have : Module.Free ℤ L := hG_per.free_lattice
  have : Module.Finite ℤ L := hG_per.finite_lattice
  let il : Fin (G.twoDimVertCount L hG σ) :=
    ⟨G.twoDimVertCount L hG σ - 1, by have := G.two_le_twoDimVertCount L hG hσ; omega⟩
  have hright_eq : G.twoDimRightCut L hG σ il = {G.twoDimOrderedVerts L hG σ il} := by
    ext z
    simp only [twoDimRightCut, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨?_, fun hz ↦ ⟨il, le_rfl, hz.symm⟩⟩
    rintro ⟨j, hij, rfl⟩
    have hj_eq : j = il := Fin.ext (le_antisymm (Nat.le_pred_of_lt j.2) hij)
    rw [hj_eq]
  have hsub_all : ∀ F ∈ G.facetHalfspaceCuts L σ (G.twoDimOrderedVerts L hG σ il),
      {G.twoDimOrderedVerts L hG σ il} ⊆ F := by
    intro F hF
    rw [Set.singleton_subset_iff]
    have hmem : G.twoDimOrderedVerts L hG σ il ∈ ({G.twoDimOrderedVerts L hG σ il} : Set _) := rfl
    rw [← hright_eq] at hmem
    rcases G.twoDim_facetHalfspaceCut_dichotomy L hG hσ il hF with hL | hR
    · exact hL ⟨il, le_rfl, rfl⟩
    · exact hR hmem
  have hmem_min : {G.twoDimOrderedVerts L hG σ il} ∈
      G.minFacetHalfspaceCuts L σ (G.twoDimOrderedVerts L hG σ il) := by
    refine (G.mem_minFacetHalfspaceCuts_iff L).mpr ⟨?_, fun F' hF' _ ↦ hsub_all F' hF'⟩
    rw [← hright_eq]
    exact G.twoDimRightCut_mem_facetHalfspaceCuts L hG hσ il
  ext F
  simp only [Set.mem_singleton_iff]
  refine ⟨fun hF ↦ ?_, fun hF ↦ ?_⟩
  · have hF_prop := (G.mem_minFacetHalfspaceCuts_iff L).mp hF
    have hm_prop := (G.mem_minFacetHalfspaceCuts_iff L).mp hmem_min
    exact Set.Subset.antisymm (hF_prop.2 _ hm_prop.1 (hsub_all F hF_prop.1)) (hsub_all F hF_prop.1)
  · rw [hF]
    exact hmem_min

private noncomputable def twoDimEdgeBasis [Module.Free ℤ L] [Module.Finite ℤ L]
    (hG : G.IsStronglyConnected) [Nonempty V] {σ : Set (LatticeReal L)}
    (hσ : IsFacet (G.growthPolytope L) σ) (i : Fin (G.twoDimVertCount L hG σ))
    (hi : 0 < i.1) : Module.Basis (Fin 2) ℝ (LatticeReal L) := by
  let v₀ := G.twoDimOrderedVerts L hG σ ⟨i.1 - 1, by omega⟩
  let v₁ := G.twoDimOrderedVerts L hG σ i
  have hne : v₀ ≠ v₁ := fun heq ↦ by
    have hinj := G.twoDimOrderedVerts_injective L hG σ heq
    have : i.1 - 1 = i.1 := congrArg Fin.val hinj
    omega
  let pts : Fin 2 → LatticeReal L := ![v₀, v₁]
  have haff : AffineIndependent ℝ pts := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw hsum j
    rw [Finset.univ.weightedVSub_eq_linear_combination (p := pts) hw] at hsum
    have h0 : w 0 + w 1 = 0 := by simpa [Fin.sum_univ_two] using hw
    have h1 : w 0 • v₀ + w 1 • v₁ = 0 := by simpa [pts, Fin.sum_univ_two] using hsum
    fin_cases j
    · have hw1 : w 1 = -w 0 := by linarith
      rw [hw1, neg_smul, ← sub_eq_add_neg, ← smul_sub] at h1
      rcases smul_eq_zero.mp h1 with hzero | hvec
      · exact hzero
      · exact False.elim (sub_ne_zero.mpr hne hvec)
    · have hw0 : w 0 = -w 1 := by linarith
      rw [hw0, neg_smul, add_comm, ← sub_eq_add_neg, ← smul_sub] at h1
      rcases smul_eq_zero.mp h1 with hzero | hvec
      · exact hzero
      · exact False.elim (sub_ne_zero.mpr hne.symm hvec)
  have hlin : LinearIndependent ℝ pts := by
    let P := G.growthPolytope L
    have hP := G.isPolytope_growthPolytope (L := L)
    have h0 := G.zero_mem_interior_growthPolytope (L := L) hG
    let φ_σ := facetFunctional P hP h0 σ hσ
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hpts_σ : ∀ k : Fin 2, pts k ∈ σ := by
      intro k; fin_cases k
      · exact (G.twoDimOrderedVerts_mem L hG σ _).2
      · exact (G.twoDimOrderedVerts_mem L hG σ _).2
    have hg_sum : ∑ k : Fin 2, g k = 0 := by
      have hφ := congrArg φ_σ hg
      rw [map_zero, map_sum] at hφ
      have h1 : ∀ k : Fin 2, φ_σ (g k • pts k) = g k := fun k ↦ by
        rw [map_smul, smul_eq_mul, facetFunctional_apply_of_mem hP h0 hσ (hpts_σ k), mul_one]
      simp_rw [h1] at hφ
      exact hφ
    have hwv : Finset.univ.weightedVSub pts g = 0 := by
      rw [Finset.univ.weightedVSub_eq_linear_combination (p := pts) hg_sum]
      exact hg
    exact fun k ↦ haff Finset.univ g hg_sum hwv k (Finset.mem_univ k)
  refine basisOfLinearIndependentOfCardEqFinrank hlin ?_
  rw [Fintype.card_fin, G.finrank_latticeReal (L := L)]

private lemma twoDimEdgeBasis_apply_zero [Module.Free ℤ L] [Module.Finite ℤ L]
    (hG : G.IsStronglyConnected) [Nonempty V] {σ : Set (LatticeReal L)}
    (hσ : IsFacet (G.growthPolytope L) σ) (i : Fin (G.twoDimVertCount L hG σ))
    (hi : 0 < i.1) :
    G.twoDimEdgeBasis L hG hσ i hi 0 = G.twoDimOrderedVerts L hG σ ⟨i.1 - 1, by omega⟩ := by
  dsimp only [twoDimEdgeBasis]
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  rfl

private lemma twoDimEdgeBasis_apply_one [Module.Free ℤ L] [Module.Finite ℤ L]
    (hG : G.IsStronglyConnected) [Nonempty V] {σ : Set (LatticeReal L)}
    (hσ : IsFacet (G.growthPolytope L) σ) (i : Fin (G.twoDimVertCount L hG σ))
    (hi : 0 < i.1) :
    G.twoDimEdgeBasis L hG hσ i hi 1 = G.twoDimOrderedVerts L hG σ i := by
  dsimp only [twoDimEdgeBasis]
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  rfl

private lemma mem_basisHalfspace_twoDimEdge_iff [Module.Free ℤ L] [Module.Finite ℤ L]
    (hG : G.IsStronglyConnected) [Nonempty V] {σ : Set (LatticeReal L)}
    (hσ : IsFacet (G.growthPolytope L) σ) (i : Fin (G.twoDimVertCount L hG σ))
    (hi : 0 < i.1) {α : ℝ} (hα : 0 < α) (z : LatticeReal L) :
    z ∈ basisHalfspace
      {G.twoDimOrderedVerts L hG σ ⟨i.1 - 1, by omega⟩,
       α • G.twoDimOrderedVerts L hG σ i} ↔
      (G.twoDimEdgeBasis L hG hσ i hi).coord 0 z +
        (G.twoDimEdgeBasis L hG hσ i hi).coord 1 z / α ≤ 1 := by
  let b := G.twoDimEdgeBasis L hG hσ i hi
  let u : Fin 2 → ℝˣ := ![1, Units.mk0 α hα.ne']
  let b' := b.unitsSMul u
  have hb'0 : b' 0 = G.twoDimOrderedVerts L hG σ ⟨i.1 - 1, by omega⟩ := by
    change (b.unitsSMul u) 0 = _
    rw [Module.Basis.unitsSMul_apply, G.twoDimEdgeBasis_apply_zero L hG hσ i hi]
    simp [u]
  have hb'1 : b' 1 = α • G.twoDimOrderedVerts L hG σ i := by
    change (b.unitsSMul u) 1 = _
    rw [Module.Basis.unitsSMul_apply, G.twoDimEdgeBasis_apply_one L hG hσ i hi]
    simp [u]
  have hrng : Set.range b' =
      {G.twoDimOrderedVerts L hG σ ⟨i.1 - 1, by omega⟩,
       α • G.twoDimOrderedVerts L hG σ i} := by
    ext y
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨k, rfl⟩
      fin_cases k
      · exact Or.inl hb'0
      · exact Or.inr hb'1
    · rintro (rfl | rfl)
      · exact ⟨0, hb'0⟩
      · exact ⟨1, hb'1⟩
  have hdecomp : z = b'.coord 0 z • b 0 + (b'.coord 1 z * α) • b 1 := by
    have hsum := b'.sum_repr z
    rw [Fin.sum_univ_two] at hsum
    have h0 : (b'.repr z) 0 • b' 0 = b'.coord 0 z • b 0 := by
      change (b'.repr z) 0 • (b.unitsSMul u) 0 = _
      rw [Module.Basis.unitsSMul_apply]
      simp [u]
    have h1 : (b'.repr z) 1 • b' 1 = (b'.coord 1 z * α) • b 1 := by
      change (b'.repr z) 1 • (b.unitsSMul u) 1 = _
      rw [Module.Basis.unitsSMul_apply]
      simp [u, mul_smul]
    rw [h0, h1] at hsum
    exact hsum.symm
  have hc0 : b.coord 0 z = b'.coord 0 z := by
    conv_lhs => rw [hdecomp]
    change (b.repr (b'.coord 0 z • b 0 + (b'.coord 1 z * α) • b 1)) 0 = b'.coord 0 z
    simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
    norm_num
  have hc1 : b.coord 1 z = b'.coord 1 z * α := by
    conv_lhs => rw [hdecomp]
    change (b.repr (b'.coord 0 z • b 0 + (b'.coord 1 z * α) • b 1)) 1 = b'.coord 1 z * α
    simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
    norm_num
  rw [← hrng, mem_basisHalfspace_range_basis_iff, Fin.sum_univ_two, hc0, hc1,
    mul_div_cancel_right₀ _ hα.ne']

private lemma twoDimEdgeBasis_coord_sum [Module.Free ℤ L] [Module.Finite ℤ L]
    (hG : G.IsStronglyConnected) [Nonempty V] {σ : Set (LatticeReal L)}
    (hσ : IsFacet (G.growthPolytope L) σ) (i : Fin (G.twoDimVertCount L hG σ))
    (hi : 0 < i.1) (z : LatticeReal L) :
    (G.twoDimEdgeBasis L hG hσ i hi).coord 0 z +
      (G.twoDimEdgeBasis L hG hσ i hi).coord 1 z =
      facetFunctional (G.growthPolytope L) (G.isPolytope_growthPolytope (L := L))
        (G.zero_mem_interior_growthPolytope (L := L) hG) σ hσ z := by
  let P := G.growthPolytope L
  have hP := G.isPolytope_growthPolytope (L := L)
  have h0 := G.zero_mem_interior_growthPolytope (L := L) hG
  let φ_σ := facetFunctional P hP h0 σ hσ
  let b := G.twoDimEdgeBasis L hG hσ i hi
  have hφ0 : φ_σ (b 0) = 1 := by
    rw [G.twoDimEdgeBasis_apply_zero L hG hσ i hi]
    exact facetFunctional_apply_of_mem hP h0 hσ (G.twoDimOrderedVerts_mem L hG σ _).2
  have hφ1 : φ_σ (b 1) = 1 := by
    rw [G.twoDimEdgeBasis_apply_one L hG hσ i hi]
    exact facetFunctional_apply_of_mem hP h0 hσ (G.twoDimOrderedVerts_mem L hG σ _).2
  have hsum := b.sum_repr z
  rw [Fin.sum_univ_two] at hsum
  conv_rhs => rw [← hsum]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hφ0, hφ1, mul_one, mul_one]
  rfl

private lemma twoDimEdgeBasis_coord1_pos_not_mem_facet [Module.Free ℤ L] [Module.Finite ℤ L]
    (hG : G.IsStronglyConnected) [Nonempty V] {σ : Set (LatticeReal L)}
    (hσ : IsFacet (G.growthPolytope L) σ) (i : Fin (G.twoDimVertCount L hG σ))
    (hi : 0 < i.1) {z : LatticeReal L}
    (hz : z ∈ Set.range (G.cycleNormMap L) \ G.twoDimRightCut L hG σ i)
    (hc1 : 0 < (G.twoDimEdgeBasis L hG hσ i hi).coord 1 z) :
    z ∉ σ := by
  intro hzσ
  have hz_rng : z ∈ Set.range (G.cycleNormMap L) ∩ σ := ⟨hz.1, hzσ⟩
  rw [← G.range_twoDimOrderedVerts L hG hσ] at hz_rng
  obtain ⟨j, rfl⟩ := hz_rng
  let b := G.twoDimEdgeBasis L hG hσ i hi
  let ξ := G.twoDimFacetCoord L hG σ
  let v := G.twoDimOrderedVerts L hG σ
  let P := G.growthPolytope L
  have hP := G.isPolytope_growthPolytope (L := L)
  have h0 := G.zero_mem_interior_growthPolytope (L := L) hG
  let φ_σ := facetFunctional P hP h0 σ hσ
  have hφ_vj : φ_σ (v j) = 1 := facetFunctional_apply_of_mem hP h0 hσ hzσ
  have hcsum := G.twoDimEdgeBasis_coord_sum L hG hσ i hi (v j)
  rw [hφ_vj] at hcsum
  have hdecomp := b.sum_repr (v j)
  rw [Fin.sum_univ_two, G.twoDimEdgeBasis_apply_zero L hG hσ i hi,
    G.twoDimEdgeBasis_apply_one L hG hσ i hi] at hdecomp
  have hξ_eq : ξ (v j) - ξ (v ⟨i.1 - 1, by omega⟩) =
      b.coord 1 (v j) * (ξ (v i) - ξ (v ⟨i.1 - 1, by omega⟩)) := by
    have h1 : ξ (v j) = b.coord 0 (v j) * ξ (v ⟨i.1 - 1, by omega⟩) +
        b.coord 1 (v j) * ξ (v i) := by
      conv_lhs => rw [← hdecomp]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      rfl
    have hc0 : b.coord 0 (v j) = 1 - b.coord 1 (v j) := by linarith
    rw [hc0] at h1
    linarith
  have hv_mono := G.twoDimOrderedVerts_strictMono L hG σ
  have hξ_step : 0 < ξ (v i) - ξ (v ⟨i.1 - 1, by omega⟩) :=
    sub_pos.mpr (hv_mono (Fin.lt_def.mpr (Nat.sub_lt hi zero_lt_one)))
  have hξ_lt : ξ (v ⟨i.1 - 1, by omega⟩) < ξ (v j) := by
    have : 0 < ξ (v j) - ξ (v ⟨i.1 - 1, by omega⟩) := by
      rw [hξ_eq]; exact mul_pos hc1 hξ_step
    linarith
  have hj_gt : i.1 - 1 < j.1 := hv_mono.lt_iff_lt.mp hξ_lt
  exact hz.2 ⟨j, Fin.le_def.mpr (by omega), rfl⟩

/-- Explicit parameter $t_1 \in (0, 1)$ for $a^{F^+_i}_{\Delta_{i-1}, v_i}$ in dimension $n = 2$
(`bound_v12.tex` line 1485, zero-indexed for $0 < i$). -/
noncomputable def twoDimScaleT1 (hG : G.IsStronglyConnected)
    (σ : Set (LatticeReal L)) (i : Fin (G.twoDimVertCount L hG σ))
    (hi : 0 < i.1) (ε : ℝ) : ℝ :=
  max ε (sInf {α : ℝ | 0 ≤ α ∧ α < 1 ∧
    Set.range (G.cycleNormMap L) \ G.twoDimRightCut L hG σ i ⊆
      basisHalfspace
        {G.twoDimOrderedVerts L hG σ ⟨i.1 - 1, by omega⟩,
         α • G.twoDimOrderedVerts L hG σ i}})

private lemma sInf_twoDimScaleT1_spec [Module.Free ℤ L] [Module.Finite ℤ L]
    (hG : G.IsStronglyConnected) [Nonempty V] {σ : Set (LatticeReal L)}
    (hσ : IsFacet (G.growthPolytope L) σ) (i : Fin (G.twoDimVertCount L hG σ))
    (hi : 0 < i.1) :
    let S : Set ℝ := {α : ℝ | 0 ≤ α ∧ α < 1 ∧
      Set.range (G.cycleNormMap L) \ G.twoDimRightCut L hG σ i ⊆
        basisHalfspace
          {G.twoDimOrderedVerts L hG σ ⟨i.1 - 1, by omega⟩,
           α • G.twoDimOrderedVerts L hG σ i}}
    sInf S ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ {t : ℝ}, 0 < t → sInf S ≤ t → t < 1 → t ∈ S := by
  classical
  let b := G.twoDimEdgeBasis L hG hσ i hi
  let P := G.growthPolytope L
  have hP := G.isPolytope_growthPolytope (L := L)
  have h0 := G.zero_mem_interior_growthPolytope (L := L) hG
  let φ_σ := facetFunctional P hP h0 σ hσ
  let R_off := ((G.finite_range_cycleNormMap (L := L)).toFinset).filter
    (· ∉ G.twoDimRightCut L hG σ i)
  let ratios : Finset ℝ := insert 0 (R_off.image fun z ↦
    if 0 < b.coord 1 z then b.coord 1 z / (1 - b.coord 0 z) else 0)
  have hrat_ne : ratios.Nonempty := Finset.insert_nonempty 0 _
  let α_min : ℝ := ratios.max' hrat_ne
  have hα_nn : 0 ≤ α_min := Finset.le_max' ratios 0 (Finset.mem_insert_self 0 _)
  have hrat_lt_one : ∀ z ∈ R_off, 0 < b.coord 1 z →
      0 < 1 - b.coord 0 z ∧ b.coord 1 z / (1 - b.coord 0 z) < 1 := by
    intro z hzR hc1
    have hz_mem : z ∈ Set.range (G.cycleNormMap L) \ G.twoDimRightCut L hG σ i := by
      have hz' := Finset.mem_filter.mp hzR
      exact ⟨(Set.Finite.mem_toFinset _).mp hz'.1, hz'.2⟩
    obtain ⟨q, hq⟩ := hz_mem.1
    have hzP : z ∈ P := hq ▸ G.cycleNormMap_mem_growthPolytope q
    have hφ_le : φ_σ z ≤ 1 := subset_le_one_of_facetFunctional hP h0 hσ hzP
    have hz_not_σ : z ∉ σ :=
      G.twoDimEdgeBasis_coord1_pos_not_mem_facet L hG hσ i hi hz_mem hc1
    have hφ_ne : φ_σ z ≠ 1 := fun h1 ↦
      hz_not_σ ((eq_inter_eq_one_of_facetFunctional hP h0 hσ).symm ▸ ⟨hzP, h1⟩)
    have hφ_lt : φ_σ z < 1 := lt_of_le_of_ne hφ_le hφ_ne
    have hcsum := G.twoDimEdgeBasis_coord_sum L hG hσ i hi z
    have hden : 0 < 1 - b.coord 0 z := by linarith
    refine ⟨hden, (div_lt_one hden).mpr (by linarith)⟩
  have hα_lt_one : α_min < 1 := by
    rw [Finset.max'_lt_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr_img
    · norm_num
    · obtain ⟨z, hzR, rfl⟩ := Finset.mem_image.mp hr_img
      split_ifs with hc1
      · exact (hrat_lt_one z hzR hc1).2
      · norm_num
  let S : Set ℝ := {α : ℝ | 0 ≤ α ∧ α < 1 ∧
    Set.range (G.cycleNormMap L) \ G.twoDimRightCut L hG σ i ⊆
      basisHalfspace
        {G.twoDimOrderedVerts L hG σ ⟨i.1 - 1, by omega⟩,
         α • G.twoDimOrderedVerts L hG σ i}}
  have hmem_S_of_ge : ∀ {α : ℝ}, 0 < α → α_min ≤ α → α < 1 → α ∈ S := by
    intro α hα hge hα_lt1
    refine ⟨hα.le, hα_lt1, fun z hz ↦ ?_⟩
    rw [G.mem_basisHalfspace_twoDimEdge_iff L hG hσ i hi hα]
    by_cases hc1 : 0 < b.coord 1 z
    · have hzR : z ∈ R_off := Finset.mem_filter.mpr
        ⟨(Set.Finite.mem_toFinset _).mpr hz.1, hz.2⟩
      have hden := (hrat_lt_one z hzR hc1).1
      have hrat_mem : b.coord 1 z / (1 - b.coord 0 z) ∈ ratios := by
        refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨z, hzR, ?_⟩)
        simp only [hc1, ↓reduceIte]
      have hrat_le : b.coord 1 z / (1 - b.coord 0 z) ≤ α :=
        (Finset.le_max' ratios _ hrat_mem).trans hge
      have h1 : b.coord 1 z ≤ α * (1 - b.coord 0 z) := (div_le_iff₀ hden).mp hrat_le
      have h2 : b.coord 1 z / α ≤ 1 - b.coord 0 z := (div_le_iff₀ hα).mpr (by linarith)
      linarith
    · push Not at hc1
      obtain ⟨q, hq⟩ := hz.1
      have hzP : z ∈ P := hq ▸ G.cycleNormMap_mem_growthPolytope q
      have hφ_le : φ_σ z ≤ 1 := subset_le_one_of_facetFunctional hP h0 hσ hzP
      have hcsum : b.coord 0 z + b.coord 1 z = φ_σ z := G.twoDimEdgeBasis_coord_sum L hG hσ i hi z
      have hdiv_le : b.coord 1 z / α ≤ b.coord 1 z := by
        rw [div_le_iff₀ hα]
        nlinarith [hα_lt1]
      change b.coord 0 z + b.coord 1 z / α ≤ 1
      linarith [hcsum, hφ_le, hdiv_le]
  have hge_of_mem_S : ∀ {α : ℝ}, α ∈ S → α_min ≤ α := by
    intro α ⟨hα_nn', _, hsub⟩
    rw [Finset.max'_le_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr_img
    · exact hα_nn'
    · obtain ⟨z, hzR, rfl⟩ := Finset.mem_image.mp hr_img
      split_ifs with hc1
      · have hzR' := Finset.mem_filter.mp hzR
        have hz_mem : z ∈ Set.range (G.cycleNormMap L) \ G.twoDimRightCut L hG σ i :=
          ⟨(Set.Finite.mem_toFinset _).mp hzR'.1, hzR'.2⟩
        have hzH := hsub hz_mem
        have hα_pos : 0 < α := by
          by_contra hle
          have hα0 : α = 0 := le_antisymm (not_lt.mp hle) hα_nn'
          subst hα0
          rw [zero_smul] at hzH
          obtain ⟨c, hc_supp, _, hc_eq⟩ := mem_basisHalfspace_iff.mp hzH
          have hc1_eq : b.coord 1 z = 0 := by
            rw [← hc_eq, Finsupp.sum, map_sum]
            refine Finset.sum_eq_zero fun x hx ↦ ?_
            have hx_mem := hc_supp hx
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx_mem
            rcases hx_mem with hx0 | hx1
            · rw [hx0, map_smul, ← G.twoDimEdgeBasis_apply_zero L hG hσ i hi]
              change c (b 0) * (b.repr (b 0)) 1 = 0
              simp [Module.Basis.repr_self]
            · rw [hx1, map_smul, LinearMap.map_zero, smul_eq_mul, mul_zero]
          linarith
        rw [G.mem_basisHalfspace_twoDimEdge_iff L hG hσ i hi hα_pos] at hzH
        have hden := (hrat_lt_one z hzR hc1).1
        have h1 : b.coord 1 z ≤ α * (1 - b.coord 0 z) := by
          have := (div_le_iff₀ hα_pos).mp (by linarith : b.coord 1 z / α ≤ 1 - b.coord 0 z)
          linarith
        exact (div_le_iff₀ hden).mpr h1
      · exact hα_nn'
  have hS_ne : S.Nonempty := ⟨(α_min + 1) / 2,
    hmem_S_of_ge (by linarith) (by linarith) (by linarith)⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1⟩
  have hsInf_eq : sInf S = α_min := by
    refine le_antisymm ?_ (le_csInf hS_ne fun α hα ↦ hge_of_mem_S hα)
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let δ' := min δ ((1 - α_min) / 2)
    have hδ'_pos : 0 < δ' := lt_min hδ (by linarith)
    have hδ'_le : δ' ≤ (1 - α_min) / 2 := min_le_right _ _
    have hmem : α_min + δ' ∈ S := hmem_S_of_ge (by linarith) (by linarith) (by linarith)
    calc
      sInf S ≤ α_min + δ' := csInf_le hS_bdd hmem
      _ ≤ α_min + δ := add_le_add_right (min_le_left _ _) _
  refine ⟨?_, fun ht hle ht1 ↦ hmem_S_of_ge ht (hsInf_eq ▸ hle) ht1⟩
  change sInf S ∈ Set.Ico 0 1
  rw [hsInf_eq]
  exact ⟨hα_nn, hα_lt_one⟩

/-- $t_1 \in (0, 1)$ for every $\varepsilon \in (0, 1)$ (`bound_v12.tex` line 1483). -/
theorem twoDimScaleT1_mem_Ioo (hG : G.IsStronglyConnected) [Nonempty V]
    {σ : Set (LatticeReal L)} (hσ : IsFacet (G.growthPolytope L) σ)
    (i : Fin (G.twoDimVertCount L hG σ)) (hi : 0 < i.1)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    G.twoDimScaleT1 L hG σ i hi ε ∈ Set.Ioo 0 1 := by
  have : Module.Free ℤ L := hG_per.free_lattice
  have : Module.Finite ℤ L := hG_per.finite_lattice
  have hsInf := (G.sInf_twoDimScaleT1_spec L hG hσ i hi).1
  dsimp only [twoDimScaleT1]
  exact ⟨lt_max_of_lt_left hε.1, max_lt hε.2 hsInf.2⟩

/-- $(a(v_{i-1}), a(v_i)) := (1, t_1)$ satisfies `(A1)` and `(A2)` on $(\Delta_{i-1}, v_i)$
with $F = F^+_i$ (`bound_v12.tex` lines 1489–1490, zero-indexed). -/
theorem twoDimScaleT1_satisfiesCondA [DecidableEq (LatticeReal L)]
    (hG : G.IsStronglyConnected) [Nonempty V]
    {σ : Set (LatticeReal L)} (hσ : IsFacet (G.growthPolytope L) σ)
    (i : Fin (G.twoDimVertCount L hG σ)) (hi : 0 < i.1)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    let Δ_prev := G.twoDimSimplex L hG σ ⟨i.1 - 1, by omega⟩
    let v_curr : Δ_prev.extremePoints ℝ :=
      ⟨G.twoDimOrderedVerts L hG σ i, by
        rw [G.extremePoints_twoDimSimplex L hG σ ⟨i.1 - 1, by omega⟩]
        right
        congr 1
        exact Fin.ext (Nat.sub_add_cancel hi).symm⟩
    G.SatisfiesCondA L v_curr (G.twoDimRightCut L hG σ i)
      (fun v' : Δ_prev.extremePoints ℝ ↦
        if v'.1 = G.twoDimOrderedVerts L hG σ ⟨i.1 - 1, by omega⟩ then 1
        else G.twoDimScaleT1 L hG σ i hi ε) := by
  have : Module.Free ℤ L := hG_per.free_lattice
  have : Module.Finite ℤ L := hG_per.finite_lattice
  intro Δ_prev v_curr
  let v_prev := G.twoDimOrderedVerts L hG σ ⟨i.1 - 1, by omega⟩
  let t₁ := G.twoDimScaleT1 L hG σ i hi ε
  have ht₁ := G.twoDimScaleT1_mem_Ioo L hG hσ i hi hε
  have hne : v_curr.1 ≠ v_prev := fun heq ↦ by
    have hinj := G.twoDimOrderedVerts_injective L hG σ heq
    have : i.1 = i.1 - 1 := congrArg Fin.val hinj
    omega
  refine (G.satisfiesCondA_def L v_curr _ _).mpr ⟨fun v' ↦ ?_, ?_, ?_⟩
  · split_ifs
    · exact ⟨zero_lt_one, le_rfl⟩
    · exact ⟨ht₁.1, ht₁.2.le⟩
  · change (if v_curr.1 = v_prev then (1 : ℝ) else t₁) ∈ Set.Ioo 0 1
    simp only [hne, ↓reduceIte]
    exact ht₁
  · have hrng :
        (Set.range fun v' : Δ_prev.extremePoints ℝ ↦
          (if v'.1 = v_prev then (1 : ℝ) else t₁) • v'.1) =
          {v_prev, t₁ • G.twoDimOrderedVerts L hG σ i} := by
      ext y
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨v', rfl⟩
        have hv' : v'.1 ∈ ({v_prev, G.twoDimOrderedVerts L hG σ ⟨(i.1 - 1) + 1, by omega⟩} :
            Set (LatticeReal L)) := by
          rw [← G.extremePoints_twoDimSimplex L hG σ ⟨i.1 - 1, by omega⟩]
          exact v'.2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv'
        rcases hv' with h0 | h1
        · left
          simp only [h0, ↓reduceIte, one_smul]
        · have hidx : (⟨(i.1 - 1) + 1, by omega⟩ : Fin (G.twoDimVertCount L hG σ)) = i :=
            Fin.ext (Nat.sub_add_cancel hi)
          rw [hidx] at h1
          right
          have hne' : G.twoDimOrderedVerts L hG σ i ≠ v_prev := hne
          simp only [h1, hne', ↓reduceIte]
      · rintro (rfl | rfl)
        · refine ⟨⟨v_prev, ?_⟩, ?_⟩
          · rw [G.extremePoints_twoDimSimplex L hG σ ⟨i.1 - 1, by omega⟩]
            exact Or.inl rfl
          · simp
        · refine ⟨v_curr, ?_⟩
          simp only [hne, ↓reduceIte]
          rfl
    rw [hrng]
    exact ((G.sInf_twoDimScaleT1_spec L hG hσ i hi).2 ht₁.1 (le_max_right ε _) ht₁.2).2.2

/-- Explicit parameter $t_2 \in (0, 1)$ for $a^{F^+_i}_{\Delta_i, v_i}$ solving
$H(v_{i-1}, t_1 v_i) = H(t_1 v_i, t_2 v_{i+1})$ in dimension $n = 2$
(`bound_v12.tex` line 1493, zero-indexed for $0 < i$ and $i + 1 < \ell$). -/
noncomputable def twoDimScaleT2 (hG : G.IsStronglyConnected)
    (σ : Set (LatticeReal L)) (i : Fin (G.twoDimVertCount L hG σ))
    (hi_pos : 0 < i.1) (hi_lt : i.1 + 1 < G.twoDimVertCount L hG σ) (ε : ℝ) : ℝ :=
  let ξ := G.twoDimFacetCoord L hG σ
  let v_prev := G.twoDimOrderedVerts L hG σ ⟨i.1 - 1, by omega⟩
  let v_curr := G.twoDimOrderedVerts L hG σ i
  let v_next := G.twoDimOrderedVerts L hG σ ⟨i.1 + 1, hi_lt⟩
  let lam := (ξ v_curr - ξ v_prev) / (ξ v_next - ξ v_prev)
  let t₁ := G.twoDimScaleT1 L hG σ i hi_pos ε
  (1 + (1 - t₁) / (lam * t₁))⁻¹

/-- $t_2 \in (0, 1)$ for every $\varepsilon \in (0, 1)$ (`bound_v12.tex` line 1491). -/
theorem twoDimScaleT2_mem_Ioo (hG : G.IsStronglyConnected) [Nonempty V]
    {σ : Set (LatticeReal L)} (hσ : IsFacet (G.growthPolytope L) σ)
    (i : Fin (G.twoDimVertCount L hG σ)) (hi_pos : 0 < i.1)
    (hi_lt : i.1 + 1 < G.twoDimVertCount L hG σ) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    G.twoDimScaleT2 L hG σ i hi_pos hi_lt ε ∈ Set.Ioo 0 1 := by
  have : Module.Free ℤ L := hG_per.free_lattice
  have : Module.Finite ℤ L := hG_per.finite_lattice
  let ξ := G.twoDimFacetCoord L hG σ
  let v_prev := G.twoDimOrderedVerts L hG σ ⟨i.1 - 1, by omega⟩
  let v_curr := G.twoDimOrderedVerts L hG σ i
  let v_next := G.twoDimOrderedVerts L hG σ ⟨i.1 + 1, hi_lt⟩
  let lam := (ξ v_curr - ξ v_prev) / (ξ v_next - ξ v_prev)
  let t₁ := G.twoDimScaleT1 L hG σ i hi_pos ε
  have ht₁ := G.twoDimScaleT1_mem_Ioo L hG hσ i hi_pos hε
  have hv_mono := G.twoDimOrderedVerts_strictMono L hG σ
  have h1 : 0 < ξ v_curr - ξ v_prev :=
    sub_pos.mpr (hv_mono (Fin.lt_def.mpr (Nat.sub_lt hi_pos zero_lt_one)))
  have h2 : ξ v_curr - ξ v_prev < ξ v_next - ξ v_prev :=
    sub_lt_sub_right (hv_mono (Fin.lt_def.mpr (Nat.lt_succ_self i.1))) _
  have hlam_pos : 0 < lam := div_pos h1 (h1.trans h2)
  have hratio_pos : 0 < (1 - t₁) / (lam * t₁) :=
    div_pos (sub_pos.mpr ht₁.2) (mul_pos hlam_pos ht₁.1)
  dsimp only [twoDimScaleT2]
  change (1 + (1 - t₁) / (lam * t₁))⁻¹ ∈ Set.Ioo 0 1
  exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩

/-- Equal half-space identity $H(v_{i-1}, t_1 v_i) = H(t_1 v_i, t_2 v_{i+1})$ in dimension
$n = 2$ (`bound_v12.tex` line 1493, zero-indexed). -/
theorem basisHalfspace_twoDimScaleT1_eq_twoDimScaleT2 (hG : G.IsStronglyConnected) [Nonempty V]
    {σ : Set (LatticeReal L)} (hσ : IsFacet (G.growthPolytope L) σ)
    (i : Fin (G.twoDimVertCount L hG σ)) (hi_pos : 0 < i.1)
    (hi_lt : i.1 + 1 < G.twoDimVertCount L hG σ) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    let v_prev := G.twoDimOrderedVerts L hG σ ⟨i.1 - 1, by omega⟩
    let v_curr := G.twoDimOrderedVerts L hG σ i
    let v_next := G.twoDimOrderedVerts L hG σ ⟨i.1 + 1, hi_lt⟩
    let t₁ := G.twoDimScaleT1 L hG σ i hi_pos ε
    let t₂ := G.twoDimScaleT2 L hG σ i hi_pos hi_lt ε
    basisHalfspace {v_prev, t₁ • v_curr} = basisHalfspace {t₁ • v_curr, t₂ • v_next} := by
  have : Module.Free ℤ L := hG_per.free_lattice
  have : Module.Finite ℤ L := hG_per.finite_lattice
  intro v_prev v_curr v_next t₁ t₂
  let ξ := G.twoDimFacetCoord L hG σ
  let lam := (ξ v_curr - ξ v_prev) / (ξ v_next - ξ v_prev)
  have ht₁ := G.twoDimScaleT1_mem_Ioo L hG hσ i hi_pos hε
  have ht₂ := G.twoDimScaleT2_mem_Ioo L hG hσ i hi_pos hi_lt hε
  have hv_mono := G.twoDimOrderedVerts_strictMono L hG σ
  have h1 : 0 < ξ v_curr - ξ v_prev :=
    sub_pos.mpr (hv_mono (Fin.lt_def.mpr (Nat.sub_lt hi_pos zero_lt_one)))
  have h2 : ξ v_curr - ξ v_prev < ξ v_next - ξ v_prev :=
    sub_lt_sub_right (hv_mono (Fin.lt_def.mpr (Nat.lt_succ_self i.1))) _
  have hden_ne : ξ v_next - ξ v_prev ≠ 0 := (h1.trans h2).ne'
  have hlam_pos : 0 < lam := div_pos h1 (h1.trans h2)
  have hlam_lt : lam < 1 := (div_lt_one (h1.trans h2)).mpr h2
  have h1m_ne : 1 - lam ≠ 0 := (sub_pos.mpr hlam_lt).ne'
  have hfr := G.twoDim_finrank_direction L hG hσ
  have hdiff_next_dir : v_next - v_prev ∈ (affineSpan ℝ σ).direction :=
    AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ σ (G.twoDimOrderedVerts_mem L hG σ _).2)
      (subset_affineSpan ℝ σ (G.twoDimOrderedVerts_mem L hG σ _).2)
  have hdiff_curr_dir : v_curr - v_prev ∈ (affineSpan ℝ σ).direction :=
    AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ σ (G.twoDimOrderedVerts_mem L hG σ _).2)
      (subset_affineSpan ℝ σ (G.twoDimOrderedVerts_mem L hG σ _).2)
  have hnext_sub_ne : (⟨v_next - v_prev, hdiff_next_dir⟩ : (affineSpan ℝ σ).direction) ≠ 0 := by
    intro h0
    have hvec : v_next - v_prev = 0 := congrArg Subtype.val h0
    have hξ0 := congrArg ξ hvec
    rw [map_sub, map_zero, sub_eq_zero] at hξ0
    linarith
  have hspan : Submodule.span ℝ
      ({⟨v_next - v_prev, hdiff_next_dir⟩} : Set (affineSpan ℝ σ).direction) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [hfr, finrank_span_singleton hnext_sub_ne]
  have hmem_span : (⟨v_curr - v_prev, hdiff_curr_dir⟩ : (affineSpan ℝ σ).direction) ∈
      Submodule.span ℝ ({⟨v_next - v_prev, hdiff_next_dir⟩} : Set (affineSpan ℝ σ).direction) := by
    rw [hspan]; trivial
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem_span
  have hcurr_sub : v_curr - v_prev = r • (v_next - v_prev) := (congrArg Subtype.val hr).symm
  have hr_eq : r = lam := by
    have hξr := congrArg ξ hcurr_sub
    rw [map_sub, map_smul, map_sub, smul_eq_mul] at hξr
    dsimp only [lam]
    rw [eq_div_iff hden_ne]
    exact hξr.symm
  have hv_prev_eq : v_prev = (1 - lam)⁻¹ • v_curr - (lam / (1 - lam)) • v_next := by
    have hrel : v_curr - v_prev = lam • (v_next - v_prev) := hr_eq ▸ hcurr_sub
    have hlin_rel : (1 - lam) • v_prev = v_curr - lam • v_next := by
      rw [sub_smul, one_smul]
      rw [smul_sub] at hrel
      have hrearr : v_prev - lam • v_prev =
          (v_curr - lam • v_next) - (v_curr - v_prev) + (lam • v_next - lam • v_prev) := by abel
      rw [hrearr, hrel, sub_add_cancel]
    have hsmul := congrArg ((1 - lam)⁻¹ • ·) hlin_rel
    rw [← mul_smul, inv_mul_cancel₀ h1m_ne, one_smul, smul_sub, ← mul_smul,
      inv_mul_eq_div] at hsmul
    exact hsmul
  have hi_next_pos : 0 < (⟨i.1 + 1, hi_lt⟩ : Fin (G.twoDimVertCount L hG σ)).1 := Nat.succ_pos i.1
  let b := G.twoDimEdgeBasis L hG hσ i hi_pos
  let b' := G.twoDimEdgeBasis L hG hσ ⟨i.1 + 1, hi_lt⟩ hi_next_pos
  let u' : Fin 2 → ℝˣ := ![Units.mk0 t₁ ht₁.1.ne', Units.mk0 t₂ ht₂.1.ne']
  let bs' := b'.unitsSMul u'
  have hbs'0_val : bs' 0 = t₁ • b' 0 := by
    change (b'.unitsSMul u') 0 = t₁ • b' 0
    rw [Module.Basis.unitsSMul_apply]
    rfl
  have hbs'1_val : bs' 1 = t₂ • b' 1 := by
    change (b'.unitsSMul u') 1 = t₂ • b' 1
    rw [Module.Basis.unitsSMul_apply]
    rfl
  have hb'0_val : b' 0 = v_curr := by
    rw [G.twoDimEdgeBasis_apply_zero L hG hσ ⟨i.1 + 1, hi_lt⟩ hi_next_pos]
    congr 1
  have hb'1_val : b' 1 = v_next :=
    G.twoDimEdgeBasis_apply_one L hG hσ ⟨i.1 + 1, hi_lt⟩ hi_next_pos
  have hrng' : Set.range bs' = {t₁ • v_curr, t₂ • v_next} := by
    ext y
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨k, rfl⟩
      fin_cases k
      · left; change bs' 0 = t₁ • v_curr; rw [hbs'0_val, hb'0_val]
      · right; change bs' 1 = t₂ • v_next; rw [hbs'1_val, hb'1_val]
    · rintro (rfl | rfl)
      · exact ⟨0, by rw [hbs'0_val, hb'0_val]⟩
      · exact ⟨1, by rw [hbs'1_val, hb'1_val]⟩
  ext z
  rw [G.mem_basisHalfspace_twoDimEdge_iff L hG hσ i hi_pos ht₁.1 z,
    ← hrng', mem_basisHalfspace_range_basis_iff, Fin.sum_univ_two]
  have hdecomp_b : z = b.coord 0 z • v_prev + b.coord 1 z • v_curr := by
    have hsum := b.sum_repr z
    rw [Fin.sum_univ_two, G.twoDimEdgeBasis_apply_zero L hG hσ i hi_pos,
      G.twoDimEdgeBasis_apply_one L hG hσ i hi_pos] at hsum
    exact hsum.symm
  have hdecomp_b' : z = (b.coord 0 z * (1 - lam)⁻¹ + b.coord 1 z) • b' 0 +
      (-(b.coord 0 z * (lam / (1 - lam)))) • b' 1 := by
    rw [hb'0_val, hb'1_val]
    conv_lhs => rw [hdecomp_b, hv_prev_eq]
    rw [smul_sub, ← mul_smul, ← mul_smul, neg_smul, sub_eq_add_neg, add_smul]
    abel
  have hdecomp_bs' : z = (bs'.coord 0 z * t₁) • b' 0 + (bs'.coord 1 z * t₂) • b' 1 := by
    have hsum := bs'.sum_repr z
    rw [Fin.sum_univ_two, hbs'0_val, hbs'1_val, ← mul_smul, ← mul_smul] at hsum
    exact hsum.symm
  have hbs'0 : bs'.coord 0 z = (b.coord 0 z * (1 - lam)⁻¹ + b.coord 1 z) / t₁ := by
    rw [eq_div_iff ht₁.1.ne']
    have hc := congrArg (b'.coord 0) (hdecomp_bs'.symm.trans hdecomp_b')
    change (b'.repr ((bs'.coord 0 z * t₁) • b' 0 + (bs'.coord 1 z * t₂) • b' 1)) 0 =
      (b'.repr ((b.coord 0 z * (1 - lam)⁻¹ + b.coord 1 z) • b' 0 +
        (-(b.coord 0 z * (lam / (1 - lam)))) • b' 1)) 0 at hc
    simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul] at hc
    norm_num at hc
    exact hc
  have hbs'1 : bs'.coord 1 z = (-(b.coord 0 z * (lam / (1 - lam)))) / t₂ := by
    rw [eq_div_iff ht₂.1.ne']
    have hc := congrArg (b'.coord 1) (hdecomp_bs'.symm.trans hdecomp_b')
    change (b'.repr ((bs'.coord 0 z * t₁) • b' 0 + (bs'.coord 1 z * t₂) • b' 1)) 1 =
      (b'.repr ((b.coord 0 z * (1 - lam)⁻¹ + b.coord 1 z) • b' 0 +
        (-(b.coord 0 z * (lam / (1 - lam)))) • b' 1)) 1 at hc
    simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul] at hc
    norm_num at hc
    exact hc
  have ht₂_div (x : ℝ) : x / t₂ = x * (1 + (1 - t₁) / (lam * t₁)) := by
    change x / (1 + (1 - t₁) / (lam * t₁))⁻¹ = x * (1 + (1 - t₁) / (lam * t₁))
    rw [div_inv_eq_mul]
  have hsum_eq : bs'.coord 0 z + bs'.coord 1 z = b.coord 0 z + b.coord 1 z / t₁ := by
    rw [hbs'0, hbs'1, ht₂_div]
    have hlam_ne : lam ≠ 0 := hlam_pos.ne'
    have ht₁_ne : t₁ ≠ 0 := ht₁.1.ne'
    field_simp
    ring
  rw [hsum_eq]

/-- $(a(v_i), a(v_{i+1})) := (t_1, t_2)$ satisfies `(A1)` and `(A2)` on $(\Delta_i, v_i)$
with $F = F^+_i$ (`bound_v12.tex` lines 1495–1496, zero-indexed). -/
theorem twoDimScaleT2_satisfiesCondA [DecidableEq (LatticeReal L)]
    (hG : G.IsStronglyConnected) [Nonempty V]
    {σ : Set (LatticeReal L)} (hσ : IsFacet (G.growthPolytope L) σ)
    (i : Fin (G.twoDimVertCount L hG σ)) (hi_pos : 0 < i.1)
    (hi_lt : i.1 + 1 < G.twoDimVertCount L hG σ) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    let Δ_curr := G.twoDimSimplex L hG σ ⟨i.1, by omega⟩
    let v_curr : Δ_curr.extremePoints ℝ :=
      ⟨G.twoDimOrderedVerts L hG σ i, by
        rw [G.extremePoints_twoDimSimplex L hG σ ⟨i.1, by omega⟩]
        exact Or.inl rfl⟩
    G.SatisfiesCondA L v_curr (G.twoDimRightCut L hG σ i)
      (fun v' : Δ_curr.extremePoints ℝ ↦
        if v'.1 = G.twoDimOrderedVerts L hG σ i
        then G.twoDimScaleT1 L hG σ i hi_pos ε
        else G.twoDimScaleT2 L hG σ i hi_pos hi_lt ε) := by
  have : Module.Free ℤ L := hG_per.free_lattice
  have : Module.Finite ℤ L := hG_per.finite_lattice
  intro Δ_curr v_curr
  let v_next := G.twoDimOrderedVerts L hG σ ⟨i.1 + 1, hi_lt⟩
  let t₁ := G.twoDimScaleT1 L hG σ i hi_pos ε
  let t₂ := G.twoDimScaleT2 L hG σ i hi_pos hi_lt ε
  have ht₁ := G.twoDimScaleT1_mem_Ioo L hG hσ i hi_pos hε
  have ht₂ := G.twoDimScaleT2_mem_Ioo L hG hσ i hi_pos hi_lt hε
  have hne : v_next ≠ v_curr.1 := fun heq ↦ by
    have hinj := G.twoDimOrderedVerts_injective L hG σ heq
    have : i.1 + 1 = i.1 := congrArg Fin.val hinj
    omega
  refine (G.satisfiesCondA_def L v_curr _ _).mpr ⟨fun v' ↦ ?_, ?_, ?_⟩
  · split_ifs
    · exact ⟨ht₁.1, ht₁.2.le⟩
    · exact ⟨ht₂.1, ht₂.2.le⟩
  · dsimp only [v_curr]
    simp only [↓reduceIte]
    exact ht₁
  · have hrng :
        (Set.range fun v' : Δ_curr.extremePoints ℝ ↦
          (if v'.1 = v_curr.1 then t₁ else t₂) • v'.1) =
          {t₁ • v_curr.1, t₂ • v_next} := by
      ext y
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨v', rfl⟩
        have hv' : v'.1 ∈ ({v_curr.1, v_next} : Set (LatticeReal L)) := by
          rw [← G.extremePoints_twoDimSimplex L hG σ ⟨i.1, by omega⟩]
          exact v'.2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv'
        rcases hv' with h0 | h1
        · left
          simp only [h0, ↓reduceIte]
        · right
          simp only [h1, hne, ↓reduceIte]
      · rintro (rfl | rfl)
        · exact ⟨v_curr, by simp only [↓reduceIte]⟩
        · refine ⟨⟨v_next, ?_⟩, ?_⟩
          · rw [G.extremePoints_twoDimSimplex L hG σ ⟨i.1, by omega⟩]
            exact Or.inr rfl
          · simp [hne]
    rw [hrng, ← G.basisHalfspace_twoDimScaleT1_eq_twoDimScaleT2 L hG hσ i hi_pos hi_lt hε]
    exact ((G.sInf_twoDimScaleT1_spec L hG hσ i hi_pos).2 ht₁.1 (le_max_right ε _) ht₁.2).2.2

end TwoDimBoundaryAndWeights

end WeightedDirectedGraph

end Papers.arxiv_2310_19569
