module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiu-Yuen Cheng, Zhongzi Wang,
   "Distributions of points on non-extensible closed curves in $\R^3$ realizing maximum
   energies", arXiv:2306.10488, https://arxiv.org/abs/2306.10488, DOI:
   https://doi.org/10.1007/s10711-023-00808-9. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.10488/README.md.
-/

public import Papers.arxiv_2306_10488.ExtremePolygon

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Coplanarity and Boundary Containment of Energy Maximizers

Formalization of Proposition `\label{convex2}` Parts (i) and (ii) from Shiu-Yuen Cheng and
Zhongzi Wang, *Distributions of points on non-extensible closed curves in $\mathbb{R}^3$ realizing
maximum energies* (`arXiv:2306.10488`). Every maximizer of `pairEnergyWithBot f` over
unit-bounded-edge `n`-gons (`2 ≤ n`, `f` strictly increasing on `(0, ∞)`) lies in a 2D affine
plane, and in `ℝ²` every vertex of a maximizer lies on the frontier of its convex hull. All results
are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2306.10488».nonempty_interior_convexHull_of_finrank_two`: any planar subset
  whose vector span has dimension `2` has convex hull with nonempty interior.
* `Papers.«arxiv-2306.10488».maximizer_coplanar`: Proposition 3.2(i), every maximizer in `ℝ³`
  is the isometric affine image of a planar `n`-gon.
* `Papers.«arxiv-2306.10488».maximizer_mem_frontier_hull`: Proposition 3.2(ii), every vertex of a
  planar maximizer lies in `frontier (q.hull ℝ)`.

## Source correspondence

* Section 3 (`Cheng-Wang_4.tex`, lines 390–475): Proposition `\label{convex2}` (i) and (ii).

-/

public section

open Filter Module Set
open scoped BigOperators Real RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_2306_10488

/-! ### 3D Supporting-Face Tilting, Coplanarity, and Boundary Containment -/

section CoplanarityAndBoundary

private lemma vectorSpan_le_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} {M : Submodule ℝ E} :
    vectorSpan ℝ s ≤ M ↔ ∀ x ∈ s, ∀ y ∈ s, x - y ∈ M := by
  rw [vectorSpan_def, Submodule.span_le]
  constructor
  · intro h x hx y hy; exact h ⟨x, hx, y, hy, rfl⟩
  · rintro h _ ⟨x, hx, y, hy, rfl⟩; exact h x hx y hy

private lemma finrank_orth_span_singleton {d : ℕ} {ν : EuclideanSpace ℝ (Fin d)} (hν : ν ≠ 0) :
    Module.finrank ℝ (ℝ ∙ ν)ᗮ + 1 = d := by
  have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ν)
  rw [finrank_span_singleton hν, finrank_euclideanSpace_fin] at h1
  omega

private lemma exists_supporting_plane_finrank_two {n : ℕ} (hn : 2 ≤ n)
    (poly : Polygon (EuclideanSpace ℝ (Fin 3)) n)
    (hfull : vectorSpan ℝ (Set.range poly) = ⊤) :
    ∃ (p₀ ν : EuclideanSpace ℝ (Fin 3)),
      ‖ν‖ = 1 ∧ (∀ i : Fin n, ⟪poly i - p₀, ν⟫ ≤ 0) ∧
      Module.finrank ℝ (vectorSpan ℝ (poly '' {i : Fin n | ⟪poly i - p₀, ν⟫ = 0})) = 2 ∧
      ∃ j₀ : Fin n, ⟪poly j₀ - p₀, ν⟫ < 0 := by
  have htilt : ∀ (i₀ : Fin n) (ν : EuclideanSpace ℝ (Fin 3)),
      ‖ν‖ = 1 → (∀ i : Fin n, ⟪poly i - poly i₀, ν⟫ ≤ 0) →
      Module.finrank ℝ (vectorSpan ℝ (poly '' {i : Fin n | ⟪poly i - poly i₀, ν⟫ = 0})) < 2 →
      ∃ ν' : EuclideanSpace ℝ (Fin 3),
        ‖ν'‖ = 1 ∧ (∀ i : Fin n, ⟪poly i - poly i₀, ν'⟫ ≤ 0) ∧
        Module.finrank ℝ (vectorSpan ℝ (poly '' {i : Fin n | ⟪poly i - poly i₀, ν⟫ = 0})) <
          Module.finrank ℝ (vectorSpan ℝ (poly '' {i : Fin n | ⟪poly i - poly i₀, ν'⟫ = 0})) := by
    intro i₀ ν hν hle hdim
    let p₀ := poly i₀
    let S : Set (Fin n) := {i : Fin n | ⟪poly i - p₀, ν⟫ = 0}
    let F : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := vectorSpan ℝ (poly '' S)
    have hF_dim : Module.finrank ℝ F < 2 := hdim
    let M : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := F ⊔ (ℝ ∙ ν)
    have hM_le : Module.finrank ℝ M ≤ 2 := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq F (ℝ ∙ ν)
      have h2 : Module.finrank ℝ (ℝ ∙ ν) = 1 :=
        finrank_span_singleton (fun h ↦ by rw [h, norm_zero] at hν; norm_num at hν)
      dsimp only [M]; omega
    have hM_orth_pos : 0 < Module.finrank ℝ Mᗮ := by
      have h1 := Submodule.finrank_add_finrank_orthogonal M
      rw [finrank_euclideanSpace_fin] at h1; omega
    obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ : ∃ w₀ ∈ Mᗮ, w₀ ≠ 0 := by
      have : Nontrivial Mᗮ := Module.nontrivial_of_finrank_pos hM_orth_pos
      obtain ⟨⟨w₀, hw₀⟩, hne⟩ := exists_ne (0 : Mᗮ)
      exact ⟨w₀, hw₀, fun h ↦ hne (Subtype.ext h)⟩
    let w₁ := ‖w₀‖⁻¹ • w₀
    have hw₁_norm : ‖w₁‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hw₀_ne)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀_ne)]
    have hw₁_mem : w₁ ∈ Mᗮ := Mᗮ.smul_mem _ hw₀_mem
    have hex_nz : ∃ i : Fin n, ⟪poly i - p₀, w₁⟫ ≠ 0 := by
      by_contra hall; push Not at hall
      have hle_orth : vectorSpan ℝ (Set.range poly) ≤ (ℝ ∙ w₁)ᗮ := by
        rw [vectorSpan_le_iff]
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left,
          show poly i - poly j = (poly i - p₀) - (poly j - p₀) by abel, inner_sub_left, hall i,
          hall j, sub_self]
      rw [hfull, top_le_iff] at hle_orth
      have hw₁_orth : w₁ ∈ (ℝ ∙ w₁)ᗮ := hle_orth.symm ▸ Submodule.mem_top
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_self_eq_norm_sq,
        hw₁_norm] at hw₁_orth
      norm_num at hw₁_orth
    obtain ⟨i_star, hi_star⟩ := hex_nz
    let w : EuclideanSpace ℝ (Fin 3) := if 0 < ⟪poly i_star - p₀, w₁⟫ then w₁ else -w₁
    have hw_norm : ‖w‖ = 1 := by dsimp only [w]; split_ifs <;> simp [hw₁_norm]
    have hw_mem : w ∈ Mᗮ := by
      dsimp only [w]
      split_ifs
      · exact hw₁_mem
      · exact Mᗮ.neg_mem hw₁_mem
    have hw_orth_ν : ⟪ν, w⟫ = 0 := (Submodule.mem_orthogonal M w).mp hw_mem ν
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self ν))
    have hw_orth_F : ∀ v ∈ F, ⟪v, w⟫ = 0 := fun v hv ↦
      (Submodule.mem_orthogonal M w).mp hw_mem v (Submodule.mem_sup_left hv)
    have hi_star_pos : 0 < ⟪poly i_star - p₀, w⟫ := by
      dsimp only [w]; split_ifs with h
      · exact h
      · rw [inner_neg_right]; exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hi_star)
    let T : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 < ⟪poly i - p₀, w⟫
    have hT_ne : T.Nonempty := ⟨i_star, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_star_pos⟩⟩
    have hT_neg : ∀ i ∈ T, ⟪poly i - p₀, ν⟫ < 0 := fun i hi ↦ by
      have hw_pos : 0 < ⟪poly i - p₀, w⟫ := (Finset.mem_filter.mp hi).2
      refine lt_of_le_of_ne (hle i) fun h0 ↦ ?_
      have hmemF : poly i - p₀ ∈ F := vsub_mem_vectorSpan ℝ ⟨i, h0, rfl⟩ ⟨i₀, by simp [S, p₀], rfl⟩
      linarith [hw_orth_F _ hmemF]
    let g : Fin n → ℝ := fun i ↦ -⟪poly i - p₀, ν⟫ / ⟪poly i - p₀, w⟫
    obtain ⟨j_star, hj_mem, hj_min⟩ := Finset.exists_min_image T g hT_ne
    let t₀ : ℝ := g j_star
    have hj_wpos : 0 < ⟪poly j_star - p₀, w⟫ := (Finset.mem_filter.mp hj_mem).2
    have ht₀_pos : 0 < t₀ := div_pos (neg_pos.mpr (hT_neg j_star hj_mem)) hj_wpos
    let ν_raw : EuclideanSpace ℝ (Fin 3) := ν + t₀ • w
    have hraw_pos : 0 < ‖ν_raw‖ := by
      have hsq : ‖ν_raw‖ ^ 2 = 1 + t₀ ^ 2 := by
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos ht₀_pos, hν, hw_norm,
          inner_smul_right, hw_orth_ν]; ring
      nlinarith [sq_nonneg t₀, norm_nonneg ν_raw]
    let ν' : EuclideanSpace ℝ (Fin 3) := ‖ν_raw‖⁻¹ • ν_raw
    have hν'_norm : ‖ν'‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hraw_pos),
        inv_mul_cancel₀ hraw_pos.ne']
    have hin_raw : ∀ i : Fin n,
        ⟪poly i - p₀, ν'⟫ = ‖ν_raw‖⁻¹ * (⟪poly i - p₀, ν⟫ + t₀ * ⟪poly i - p₀, w⟫) := fun i ↦ by
      rw [inner_smul_right, inner_add_right, inner_smul_right]
    have hle' : ∀ i : Fin n, ⟪poly i - p₀, ν'⟫ ≤ 0 := fun i ↦ by
      rw [hin_raw]
      refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) ?_
      by_cases hiT : i ∈ T
      · have hwi : 0 < ⟪poly i - p₀, w⟫ := (Finset.mem_filter.mp hiT).2
        linarith [(le_div_iff₀ hwi).mp (hj_min i hiT)]
      · have hwi : ⟪poly i - p₀, w⟫ ≤ 0 := by
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hiT; exact hiT
        nlinarith [hle i]
    let S' : Set (Fin n) := {i : Fin n | ⟪poly i - p₀, ν'⟫ = 0}
    let F' : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := vectorSpan ℝ (poly '' S')
    have hSS' : S ⊆ S' := fun i hi ↦ by
      change ⟪poly i - p₀, ν'⟫ = 0; rw [hin_raw]
      have hmemF : poly i - p₀ ∈ F := vsub_mem_vectorSpan ℝ ⟨i, hi, rfl⟩ ⟨i₀, by simp [S, p₀], rfl⟩
      rw [show ⟪poly i - p₀, ν⟫ = 0 from hi, hw_orth_F _ hmemF, mul_zero, add_zero, mul_zero]
    have hj_S' : j_star ∈ S' := by
      change ⟪poly j_star - p₀, ν'⟫ = 0; rw [hin_raw]; dsimp only [t₀, g]
      rw [div_mul_cancel₀ _ hj_wpos.ne', add_neg_cancel, mul_zero]
    have hlt_F : F < F' := lt_of_le_of_ne (vectorSpan_mono ℝ (Set.image_mono hSS')) fun heq ↦ by
      have hmemF : poly j_star - p₀ ∈ F :=
        heq.symm ▸ vsub_mem_vectorSpan ℝ ⟨j_star, hj_S', rfl⟩ ⟨i₀, hSS' (by simp [S, p₀]), rfl⟩
      linarith [hw_orth_F _ hmemF]
    exact ⟨ν', hν'_norm, hle', Submodule.finrank_lt_finrank_of_lt hlt_F⟩
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ 0
  have he0_norm : ‖e0‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
    (fun i ↦ ⟪poly i, e0⟫) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hle0 : ∀ i : Fin n, ⟪poly i - poly i₀, e0⟫ ≤ 0 := fun i ↦ by
    rw [inner_sub_left]; linarith [hi₀_max i (Finset.mem_univ i)]
  have hfin_le_two : ∀ ν : EuclideanSpace ℝ (Fin 3), ‖ν‖ = 1 →
      Module.finrank ℝ (vectorSpan ℝ (poly '' {i : Fin n | ⟪poly i - poly i₀, ν⟫ = 0})) ≤ 2 := by
    intro ν hν
    have hsub : vectorSpan ℝ (poly '' {i : Fin n | ⟪poly i - poly i₀, ν⟫ = 0}) ≤ (ℝ ∙ ν)ᗮ := by
      rw [vectorSpan_le_iff]
      rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left,
        show poly i - poly j = (poly i - poly i₀) - (poly j - poly i₀) by abel, inner_sub_left,
        hi, hj, sub_self]
    have hν_ne : ν ≠ 0 := fun h ↦ by rw [h, norm_zero] at hν; norm_num at hν
    have hdim := finrank_orth_span_singleton hν_ne
    exact (Submodule.finrank_mono hsub).trans (by omega)
  have hex_two : ∃ ν : EuclideanSpace ℝ (Fin 3),
      ‖ν‖ = 1 ∧ (∀ i : Fin n, ⟪poly i - poly i₀, ν⟫ ≤ 0) ∧
      Module.finrank ℝ (vectorSpan ℝ (poly '' {i : Fin n | ⟪poly i - poly i₀, ν⟫ = 0})) = 2 := by
    by_cases h0 :
        Module.finrank ℝ (vectorSpan ℝ (poly '' {i : Fin n | ⟪poly i - poly i₀, e0⟫ = 0})) = 2
    · exact ⟨e0, he0_norm, hle0, h0⟩
    · obtain ⟨ν₁, hν₁, hle₁, hlt₁⟩ :=
        htilt i₀ e0 he0_norm hle0 (lt_of_le_of_ne (hfin_le_two e0 he0_norm) h0)
      by_cases h1 :
          Module.finrank ℝ (vectorSpan ℝ (poly '' {i : Fin n | ⟪poly i - poly i₀, ν₁⟫ = 0})) = 2
      · exact ⟨ν₁, hν₁, hle₁, h1⟩
      · obtain ⟨ν₂, hν₂, hle₂, hlt₂⟩ :=
          htilt i₀ ν₁ hν₁ hle₁ (lt_of_le_of_ne (hfin_le_two ν₁ hν₁) h1)
        exact ⟨ν₂, hν₂, hle₂, le_antisymm (hfin_le_two ν₂ hν₂) (by omega)⟩
  obtain ⟨ν, hν, hle, hdim2⟩ := hex_two
  have hex_j0 : ∃ j₀ : Fin n, ⟪poly j₀ - poly i₀, ν⟫ < 0 := by
    by_contra hall; push Not at hall
    have hzero : ∀ i : Fin n, ⟪poly i - poly i₀, ν⟫ = 0 := fun i ↦ le_antisymm (hle i) (hall i)
    have hle_orth : vectorSpan ℝ (Set.range poly) ≤ (ℝ ∙ ν)ᗮ := by
      rw [vectorSpan_le_iff]
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left,
        show poly i - poly j = (poly i - poly i₀) - (poly j - poly i₀) by abel, inner_sub_left,
        hzero i, hzero j, sub_self]
    rw [hfull, top_le_iff] at hle_orth
    have hν_orth : ν ∈ (ℝ ∙ ν)ᗮ := hle_orth.symm ▸ Submodule.mem_top
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_self_eq_norm_sq, hν]
      at hν_orth
    norm_num at hν_orth
  exact ⟨poly i₀, ν, hν, hle, hdim2, hex_j0⟩

/-- Any subset of `EuclideanSpace ℝ (Fin 2)` whose vector span has dimension `2` has a convex
hull with nonempty interior. -/
theorem nonempty_interior_convexHull_of_finrank_two (S : Set (EuclideanSpace ℝ (Fin 2)))
    (hdim : Module.finrank ℝ (vectorSpan ℝ S) = 2) :
    (interior (convexHull ℝ S)).Nonempty := by
  have hne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, vectorSpan_empty, finrank_bot] at hdim; omega
  obtain ⟨x₀, hx₀⟩ := hne
  have hex_tri : ∃ x₁ ∈ S, ∃ x₂ ∈ S,
      EuclideanGeometry.stdPlaneOrientation.areaForm (x₁ - x₀) (x₂ - x₀) ≠ 0 := by
    by_contra hall; push Not at hall
    by_cases hsub : ∀ x ∈ S, x = x₀
    · have := Submodule.finrank_mono
        (show vectorSpan ℝ S ≤ ⊥ by rw [← vectorSpan_singleton ℝ x₀]; exact vectorSpan_mono ℝ hsub)
      rw [finrank_bot] at this; omega
    · push Not at hsub
      obtain ⟨x₁, hx₁, hne1⟩ := hsub
      let v := x₁ - x₀
      have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne1
      have hw_ne : rot90 v ≠ 0 := fun h ↦
        hv_ne (norm_eq_zero.mp (by rw [← rot90_norm, h, norm_zero]))
      have hle : vectorSpan ℝ S ≤ (ℝ ∙ rot90 v)ᗮ := by
        rw [vectorSpan_le_iff]
        intro a ha b hb
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left,
          show a - b = (a - x₀) - (b - x₀) by abel, inner_sub_left, inner_rot90, inner_rot90,
          hall x₁ hx₁ a ha, hall x₁ hx₁ b hb, sub_self]
      have hdim_w := finrank_orth_span_singleton hw_ne
      have := Submodule.finrank_mono hle
      omega
  obtain ⟨x₁, hx₁, x₂, hx₂, harea⟩ := hex_tri
  let tri : Polygon (EuclideanSpace ℝ (Fin 2)) 3 :=
    if 0 < EuclideanGeometry.stdPlaneOrientation.areaForm (x₁ - x₀) (x₂ - x₀)
    then ⟨![x₀, x₁, x₂]⟩ else ⟨![x₀, x₂, x₁]⟩
  have htri_strict : tri.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation := by
    rw [Polygon.isStrictlyPosConvex_iff]
    refine ⟨le_rfl, fun i k hki hkv ↦ ?_⟩
    rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub]
    dsimp only [tri]; split_ifs with hpos
    · fin_cases i <;> fin_cases k <;>
        simp_all [EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
      all_goals linarith
    · have hneg : EuclideanGeometry.stdPlaneOrientation.areaForm (x₁ - x₀) (x₂ - x₀) < 0 :=
        lt_of_le_of_ne (not_lt.mp hpos) harea
      fin_cases i <;> fin_cases k <;>
        simp_all [EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
      all_goals linarith
  have htri_sub : tri.hull ℝ ⊆ convexHull ℝ S := by
    rw [Polygon.hull_def, Polygon.vertexSet_def]
    refine convexHull_mono ?_
    rintro _ ⟨i, rfl⟩
    dsimp only [tri]; split_ifs <;> (fin_cases i <;> assumption)
  exact ⟨_, interior_mono htri_sub htri_strict.centroid_mem_interior_hull⟩

/-- Coplanarity of maximizers in `ℝ³`: every maximizer of `pairEnergyWithBot f` over
`IsUnitBoundedEdges` polygons in `ℝ³` (`2 ≤ n`, `StrictMonoOn f (Set.Ioi 0)`) lies in an affine
plane, i.e., is the isometric affine image of a planar `n`-gon. -/
theorem maximizer_coplanar {n : ℕ} (hn : 2 ≤ n) {f : ℝ → ℝ}
    (hf : StrictMonoOn f (Set.Ioi 0))
    {poly : Polygon (EuclideanSpace ℝ (Fin 3)) n} (hpoly : IsUnitBoundedEdges poly)
    (hmax : ∀ q : Polygon (EuclideanSpace ℝ (Fin 3)) n, IsUnitBoundedEdges q →
      pairEnergyWithBot f q ≤ pairEnergyWithBot f poly) :
    ∃ (ι : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3))
      (q : Polygon (EuclideanSpace ℝ (Fin 2)) n),
      Isometry ι ∧ poly = q.map ι := by
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := vectorSpan ℝ (Set.range poly)
  by_cases hdim : Module.finrank ℝ V ≤ 2
  · have hV_orth_pos : 0 < Module.finrank ℝ Vᗮ := by
      have h1 := Submodule.finrank_add_finrank_orthogonal V
      rw [finrank_euclideanSpace_fin] at h1; omega
    obtain ⟨u, hu_mem, hu_ne⟩ : ∃ u ∈ Vᗮ, u ≠ 0 := by
      have : Nontrivial Vᗮ := Module.nontrivial_of_finrank_pos hV_orth_pos
      obtain ⟨⟨u, hu⟩, hne⟩ := exists_ne (0 : Vᗮ)
      exact ⟨u, hu, fun h ↦ hne (Subtype.ext h)⟩
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := (ℝ ∙ u)ᗮ
    have hVW : V ≤ W := fun v hv ↦ Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
      ((Submodule.mem_orthogonal V u).mp hu_mem v hv)
    have hW_dim : Module.finrank ℝ W = 2 := by
      have h1 := finrank_orth_span_singleton hu_ne; dsimp only [W]; omega
    let b : OrthonormalBasis (Fin 2) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr hW_dim)
    let φ : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      W.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
    let p₀ : EuclideanSpace ℝ (Fin 3) := poly ⟨0, by omega⟩
    let ι : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      { toFun := fun x ↦ p₀ + φ x
        linear := φ.toLinearMap
        map_vadd' := fun x v ↦ by
          simp only [vadd_eq_add, map_add, LinearIsometry.coe_toLinearMap]; abel }
    have hι_iso : Isometry ι := Isometry.of_dist_eq fun x y ↦ by
      change dist (p₀ + φ x) (p₀ + φ y) = dist x y
      rw [dist_add_left, φ.isometry.dist_eq]
    have hmemW : ∀ i : Fin n, poly i - p₀ ∈ W := fun i ↦
      hVW (vsub_mem_vectorSpan ℝ ⟨i, rfl⟩ ⟨⟨0, by omega⟩, rfl⟩)
    let q : Polygon (EuclideanSpace ℝ (Fin 2)) n := ⟨fun i ↦ b.repr ⟨poly i - p₀, hmemW i⟩⟩
    refine ⟨ι, q, hι_iso, Polygon.ext fun i ↦ ?_⟩
    rw [Polygon.map_apply]
    change poly i = p₀ + (W.subtype (b.repr.symm (b.repr ⟨poly i - p₀, hmemW i⟩)))
    rw [LinearIsometryEquiv.symm_apply_apply]; simp
  · exfalso
    have hfull : V = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have hle3 : Module.finrank ℝ V ≤ 3 := by
        simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le V
      rw [finrank_euclideanSpace_fin]; omega
    obtain ⟨p₀, ν, hν, hle, hdim2, j₀, hj₀_neg⟩ := exists_supporting_plane_finrank_two hn poly hfull
    let S : Set (Fin n) := {i : Fin n | ⟪poly i - p₀, ν⟫ = 0}
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := (ℝ ∙ ν)ᗮ
    have hν_ne : ν ≠ 0 := fun h ↦ by rw [h, norm_zero] at hν; norm_num at hν
    have hW_dim : Module.finrank ℝ W = 2 := by
      have h1 := finrank_orth_span_singleton hν_ne; dsimp only [W]; omega
    let b : OrthonormalBasis (Fin 2) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr hW_dim)
    let b3 : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun r ↦ (b r : EuclideanSpace ℝ (Fin 3))
    have hb3_orth_ν : ∀ r : Fin 2, ⟪b3 r, ν⟫ = 0 := fun r ↦
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b r).property
    let ι : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      W.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
    have hι_apply : ∀ u : EuclideanSpace ℝ (Fin 2), ι u = u 0 • b3 0 + u 1 • b3 1 := fun u ↦ by
      change (b.repr.symm u : EuclideanSpace ℝ (Fin 3)) = _
      rw [← b.sum_repr_symm u, Fin.sum_univ_two]; rfl
    have hι_orth_ν : ∀ u : EuclideanSpace ℝ (Fin 2), ⟪ν, ι u⟫ = 0 := fun u ↦ by
      rw [hι_apply, inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm (b3 0) ν,
        real_inner_comm (b3 1) ν, hb3_orth_ν 0, hb3_orth_ν 1, mul_zero, mul_zero, add_zero]
    let proj : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) := fun x ↦
      ⟪x - p₀, b3 0⟫ • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        ⟪x - p₀, b3 1⟫ • EuclideanSpace.basisFun (Fin 2) ℝ 1
    have hproj_inner : ∀ (x : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 2)),
        ⟪x - p₀, ι u⟫ = ⟪proj x, u⟫ := fun x u ↦ by
      rw [hι_apply, inner_add_right, inner_smul_right, inner_smul_right]
      symm
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [proj, EuclideanSpace.basisFun_apply]
    have hι_proj_of_S : ∀ i ∈ S, ι (proj (poly i)) = poly i - p₀ := fun i hi ↦ by
      have hmemW : poly i - p₀ ∈ W := Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hi
      have hrepr : b.repr ⟨poly i - p₀, hmemW⟩ = proj (poly i) := by
        ext r; rw [OrthonormalBasis.repr_apply_apply]
        fin_cases r <;> simp [proj, b3, EuclideanSpace.basisFun_apply, real_inner_comm]
      change (b.repr.symm (proj (poly i)) : EuclideanSpace ℝ (Fin 3)) = poly i - p₀
      rw [← hrepr, LinearIsometryEquiv.symm_apply_apply]
    let q : Fin n → EuclideanSpace ℝ (Fin 2) := fun i ↦ proj (poly i)
    have hq_dim : Module.finrank ℝ (vectorSpan ℝ (q '' S)) = 2 := by
      have hmap_eq : (vectorSpan ℝ (q '' S)).map ι.toLinearMap = vectorSpan ℝ (poly '' S) := by
        refine le_antisymm ?_ ?_
        · rw [Submodule.map_le_iff_le_comap, vectorSpan_le_iff]
          rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
          rw [Submodule.mem_comap, LinearIsometry.coe_toLinearMap, map_sub,
            hι_proj_of_S i hi, hι_proj_of_S j hj,
            show (poly i - p₀) - (poly j - p₀) = poly i - poly j by abel]
          exact vsub_mem_vectorSpan ℝ ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩
        · rw [vectorSpan_le_iff]
          rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
          refine ⟨q i - q j, vsub_mem_vectorSpan ℝ ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩, ?_⟩
          rw [LinearIsometry.coe_toLinearMap, map_sub, hι_proj_of_S i hi, hι_proj_of_S j hj]; abel
      have hsub_fin : Module.finrank ℝ ((vectorSpan ℝ (q '' S)).map ι.toLinearMap) =
          Module.finrank ℝ (vectorSpan ℝ (q '' S)) := by
        rw [← LinearMap.range_domRestrict]
        exact (LinearEquiv.finrank_eq (LinearEquiv.ofInjective
          (ι.toLinearMap.domRestrict (vectorSpan ℝ (q '' S)))
          (fun x y h ↦ Subtype.ext (ι.injective h)))).symm
      rw [← hsub_fin, hmap_eq, hdim2]
    have hj₀_not_S : j₀ ∉ S := fun h ↦ hj₀_neg.ne h
    obtain ⟨p_L, w₂, a, k, hw₂_norm, hk1, hkn, hle_S, haS, ha_eq, hkS, hk_eq,
      ⟨s₁, hs₁_pos, hs₁_lt, hs₁_S, hs₁_neg⟩, ⟨s₂, hs₂_gt, hs₂_lt, hs₂_eq⟩⟩ :=
      exists_supporting_line_split_of_not_all_mem q (fun i ↦ i ∈ S)
        (nonempty_interior_convexHull_of_finrank_two (q '' S) hq_dim) hj₀_not_S
    let w₃ : EuclideanSpace ℝ (Fin 3) := ι w₂
    let a₀ : EuclideanSpace ℝ (Fin 3) := poly a
    have hw₃_norm : ‖w₃‖ = 1 := by rw [ι.norm_map, hw₂_norm]
    have hshift_ν : ∀ i : Fin n, ⟪poly i - a₀, ν⟫ = ⟪poly i - p₀, ν⟫ := fun i ↦ by
      rw [show poly i - a₀ = (poly i - p₀) - (a₀ - p₀) by abel, inner_sub_left,
        show ⟪a₀ - p₀, ν⟫ = 0 from haS, sub_zero]
    have hshift_w₃ : ∀ i : Fin n, ⟪poly i - a₀, w₃⟫ = ⟪q i - p_L, w₂⟫ := fun i ↦ by
      rw [show poly i - a₀ = (poly i - p₀) - (a₀ - p₀) by abel, inner_sub_left,
        hproj_inner (poly i) w₂, hproj_inner a₀ w₂,
        show ⟪q i - p_L, w₂⟫ = ⟪q i - q a, w₂⟫ by
          rw [show q i - p_L = (q i - q a) + (q a - p_L) by abel, inner_add_left, ha_eq, add_zero],
        inner_sub_left]
    classical
    let offS : Finset (Fin n) := Finset.univ.filter fun i ↦ i ∉ S
    have hoffS_ne : offS.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀_not_S⟩⟩
    let δ : ℝ := offS.inf' hoffS_ne fun i ↦ -⟪poly i - a₀, ν⟫
    have hδ_pos : 0 < δ := by
      rw [Finset.lt_inf'_iff]; intro i hi; rw [hshift_ν]
      exact neg_pos.mpr (lt_of_le_of_ne (hle i) (Finset.mem_filter.mp hi).2)
    let M : ℝ := 1 + ∑ i : Fin n, |⟪poly i - a₀, w₃⟫|
    have hM_pos : 0 < M := by
      have hsum_nn : 0 ≤ ∑ i : Fin n, |⟪poly i - a₀, w₃⟫| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    have hM_ge : ∀ i : Fin n, |⟪poly i - a₀, w₃⟫| ≤ M := fun i ↦ by
      have h1 : |⟪poly i - a₀, w₃⟫| ≤ ∑ j : Fin n, |⟪poly j - a₀, w₃⟫| :=
        Finset.single_le_sum (f := fun j ↦ |⟪poly j - a₀, w₃⟫|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ i)
      linarith
    let ε : ℝ := δ / (2 * M)
    have hε_pos : 0 < ε := div_pos hδ_pos (mul_pos two_pos hM_pos)
    let ν_raw : EuclideanSpace ℝ (Fin 3) := ν + ε • w₃
    have hraw_pos : 0 < ‖ν_raw‖ := by
      have hsq : ‖ν_raw‖ ^ 2 = 1 + ε ^ 2 := by
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos, hν, hw₃_norm,
          inner_smul_right, hι_orth_ν w₂]; ring
      nlinarith [sq_nonneg ε, norm_nonneg ν_raw]
    let ν_ε : EuclideanSpace ℝ (Fin 3) := ‖ν_raw‖⁻¹ • ν_raw
    have hν_ε_norm : ‖ν_ε‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hraw_pos),
        inv_mul_cancel₀ hraw_pos.ne']
    have hin_ε : ∀ i : Fin n,
        ⟪poly i - a₀, ν_ε⟫ = ‖ν_raw‖⁻¹ * (⟪poly i - a₀, ν⟫ + ε * ⟪poly i - a₀, w₃⟫) := fun i ↦ by
      rw [inner_smul_right, inner_add_right, inner_smul_right]
    have hoff_neg : ∀ i : Fin n, i ∉ S → ⟪poly i - a₀, ν_ε⟫ < 0 := fun i hi ↦ by
      rw [hin_ε]
      refine mul_neg_of_pos_of_neg (inv_pos.mpr hraw_pos) ?_
      have hδ_le : δ ≤ -⟪poly i - a₀, ν⟫ := Finset.inf'_le (fun j ↦ -⟪poly j - a₀, ν⟫)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      have hε_bound : ε * ⟪poly i - a₀, w₃⟫ ≤ δ / 2 := by
        have h1 : ε * ⟪poly i - a₀, w₃⟫ ≤ ε * M :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM_ge i)) hε_pos.le
        have h2 : ε * M = δ / 2 := by dsimp only [ε]; field_simp [hM_pos.ne']
        linarith
      linarith
    have hle_ε : ∀ i : Fin n, ⟪poly i - a₀, ν_ε⟫ ≤ 0 := fun i ↦ by
      by_cases hiS : i ∈ S
      · rw [hin_ε, hshift_ν, show ⟪poly i - p₀, ν⟫ = 0 from hiS, zero_add, hshift_w₃]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _))
          (mul_nonpos_of_nonneg_of_nonpos hε_pos.le (hle_S i hiS))
      · exact (hoff_neg i hiS).le
    have ha_ε : ⟪poly a - a₀, ν_ε⟫ = 0 := by simp [a₀]
    have hk_ε : ⟪poly ((finRotate n)^[k] a) - a₀, ν_ε⟫ = 0 := by
      rw [hin_ε, hshift_ν, show ⟪poly ((finRotate n)^[k] a) - p₀, ν⟫ = 0 from hkS, zero_add,
        hshift_w₃, hk_eq, mul_zero, mul_zero]
    have hs₁_ε : ⟪poly ((finRotate n)^[s₁] a) - a₀, ν_ε⟫ < 0 := by
      rw [hin_ε, hshift_ν, show ⟪poly ((finRotate n)^[s₁] a) - p₀, ν⟫ = 0 from hs₁_S, zero_add,
        hshift_w₃]
      exact mul_neg_of_pos_of_neg (inv_pos.mpr hraw_pos) (mul_neg_of_pos_of_neg hε_pos hs₁_neg)
    obtain ⟨poly', hpoly', hgt⟩ := exists_gt_pairEnergyWithBot_of_hyperplane_split hn hf hpoly
      (pairEnergyWithBot_ne_bot_of_isMax (by omega : 2 ≤ 3) hn hmax) hν_ε_norm hle_ε hk1 hkn ha_ε
      hk_ε ⟨s₁, hs₁_pos, hs₁_lt, hs₁_ε⟩ ⟨s₂, hs₂_gt, hs₂_lt, hs₂_eq.symm ▸ hoff_neg j₀ hj₀_not_S⟩
    exact (hmax poly' hpoly').not_gt hgt

private lemma not_mem_extremePoints_of_mem_interior' {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {K : Set E} {x : E} (hx : x ∈ interior K) :
    x ∉ K.extremePoints ℝ := by
  intro hex
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  let v : E := (r / (2 * ‖u‖)) • u
  have hv_norm : ‖v‖ = r / 2 := by
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hr_pos (mul_pos two_pos (norm_pos_iff.mpr hu)))]
    field_simp [norm_ne_zero_iff.mpr hu]
  have h1 : x + v ∈ K := interior_subset (hr_sub (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hv_norm]; linarith))
  have h2 : x - v ∈ K := interior_subset (hr_sub (by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hv_norm]; linarith))
  have hmid : x ∈ openSegment ℝ (x + v) (x - v) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  have heq : x + v = x := (mem_extremePoints.mp hex).2 _ h1 _ h2 hmid |>.1
  have hv0 : v = 0 := add_left_cancel (heq.trans (add_zero x).symm)
  rw [hv0, norm_zero] at hv_norm
  linarith

/-- Boundary containment of planar maximizers: for every maximizer `q` of `pairEnergyWithBot f`
over `IsUnitBoundedEdges` polygons in `ℝ²` (`2 ≤ n`, `StrictMonoOn f (Set.Ioi 0)`), every vertex
`q i` lies on the frontier of its convex hull `q.hull ℝ`. -/
theorem maximizer_mem_frontier_hull {n : ℕ} (hn : 2 ≤ n) {f : ℝ → ℝ}
    (hf : StrictMonoOn f (Set.Ioi 0))
    {q : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hq : IsUnitBoundedEdges q)
    (hmax : ∀ r : Polygon (EuclideanSpace ℝ (Fin 2)) n, IsUnitBoundedEdges r →
      pairEnergyWithBot f r ≤ pairEnergyWithBot f q)
    (i : Fin n) :
    q i ∈ frontier (q.hull ℝ) := by
  have hcomp : IsCompact (q.hull ℝ) := by
    rw [Polygon.hull_def, Polygon.vertexSet_def]
    exact (Set.finite_range q).isCompact.convexHull
  rw [frontier, hcomp.isClosed.closure_eq]
  refine ⟨by rw [Polygon.hull_def, Polygon.vertexSet_def]; exact subset_convexHull ℝ _ ⟨i, rfl⟩, ?_⟩
  intro hi_int
  let P : Fin n → Prop := fun j ↦ q j ∉ interior (q.hull ℝ)
  have hconv_eq : convexHull ℝ (q '' {j : Fin n | P j}) = q.hull ℝ := by
    refine le_antisymm ?_ ?_
    · rw [Polygon.hull_def, Polygon.vertexSet_def]
      exact convexHull_mono (Set.image_subset_range _ _)
    · have hE_sub : (q.hull ℝ).extremePoints ℝ ⊆ q '' {j : Fin n | P j} := fun x hx ↦ by
        obtain ⟨j, rfl⟩ : x ∈ Set.range q := by
          rw [Polygon.hull_def, Polygon.vertexSet_def] at hx
          exact extremePoints_convexHull_subset hx
        exact ⟨j, fun hint ↦ not_mem_extremePoints_of_mem_interior' hint hx, rfl⟩
      have hE_fin : ((q.hull ℝ).extremePoints ℝ).Finite := (Set.finite_range q).subset (by
        rw [Polygon.hull_def, Polygon.vertexSet_def]; exact extremePoints_convexHull_subset)
      have hK_eq : convexHull ℝ ((q.hull ℝ).extremePoints ℝ) = q.hull ℝ := by
        have hcl := closure_convexHull_extremePoints hcomp
          (by rw [Polygon.hull_def]; exact convex_convexHull ℝ _)
        rwa [hE_fin.isCompact.convexHull.isClosed.closure_eq] at hcl
      rw [← hK_eq]
      exact convexHull_mono hE_sub
  obtain ⟨p₀, w, a, k, hw_norm, hk1, hkn, hle_P, _, ha_eq, _, hk_eq,
    ⟨s₁, hs₁_pos, hs₁_lt, _, hs₁_neg⟩, ⟨s₂, hs₂_gt, hs₂_lt, hs₂_eq⟩⟩ :=
    exists_supporting_line_split_of_not_all_mem q P
      ⟨q i, hconv_eq.symm ▸ hi_int⟩ (not_not.mpr hi_int)
  have hle_hull : ∀ x ∈ q.hull ℝ, ⟪x - p₀, w⟫ ≤ 0 := by
    rw [← hconv_eq]
    refine convexHull_min (t := {x | ⟪x - p₀, w⟫ ≤ 0}) ?_ (convex_sublevel_inner p₀ w)
    rintro _ ⟨j, hj, rfl⟩; exact hle_P j hj
  have hle_all : ∀ j : Fin n, ⟪q j - p₀, w⟫ ≤ 0 := fun j ↦
    hle_hull (q j)
      (by rw [Polygon.hull_def, Polygon.vertexSet_def]; exact subset_convexHull ℝ _ ⟨j, rfl⟩)
  have hi_neg : ⟪q i - p₀, w⟫ < 0 := by
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior (q i) hi_int
    have hle_step := hle_hull (q i + (r / 2) • w) (interior_subset (hr_sub (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hr_pos), hw_norm, mul_one]; linarith)))
    rw [show q i + (r / 2) • w - p₀ = (q i - p₀) + (r / 2) • w by abel, inner_add_left,
      inner_smul_left, starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq, hw_norm]
      at hle_step
    linarith
  obtain ⟨q', hq', hgt⟩ := exists_gt_pairEnergyWithBot_of_hyperplane_split hn hf hq
    (pairEnergyWithBot_ne_bot_of_isMax le_rfl hn hmax) hw_norm hle_all hk1 hkn ha_eq hk_eq
    ⟨s₁, hs₁_pos, hs₁_lt, hs₁_neg⟩ ⟨s₂, hs₂_gt, hs₂_lt, hs₂_eq.symm ▸ hi_neg⟩
  exact (hmax q' hq').not_gt hgt

end CoplanarityAndBoundary

end Papers.arxiv_2306_10488
