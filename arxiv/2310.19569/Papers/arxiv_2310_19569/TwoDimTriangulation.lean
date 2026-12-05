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

import Mathlib.Data.Finset.Sort

/-!
# Explicit Two-Dimensional Facet Triangulation (Subsection 4.2)

Formalizes the vertex ordering and explicit $1$-dimensional triangulation of a facet $\sigma$ of
the growth polytope $P_\Gamma$ when $n = 2$ in Inoue–Nakamura (`arXiv:2310.19569`, Section 4.2,
`\label{subsection:2dim}`, `bound_v12.tex` lines 1448–1465):

- `WeightedDirectedGraph.twoDimFacetCoord`, `WeightedDirectedGraph.twoDimVertCount`,
  `WeightedDirectedGraph.twoDimOrderedVerts`, `WeightedDirectedGraph.twoDimSimplex`
- `WeightedDirectedGraph.tri2Dim`, `WeightedDirectedGraph.isRationalTriangulation_tri2Dim`,
  `WeightedDirectedGraph.isCycleAdaptedTriangulation_tri2Dim`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2310_19569

open Set Finset Filter Topology Convex PaperLib.Convex
open scoped BigOperators Pointwise NNReal ENNReal RealInnerProductSpace

namespace WeightedDirectedGraph

/-! ### 2. Explicit Two-Dimensional Invariants (`\label{subsection:2dim}`, Section 4.2) -/

section TwoDimInvariants

variable {V E : Type*} (G : WeightedDirectedGraph V E) (L : Type*)
  [AddCommGroup L] [AddAction L V] [AddAction L E] [hG_per : G.IsPeriodicGraph L 2]

/-- Affine dimension $\dim \sigma = 1$ of a facet of $P_\Gamma$ in dimension $n = 2$. -/
lemma twoDim_affineDim_facet [Module.Free ℤ L] [Module.Finite ℤ L]
    (hG : G.IsStronglyConnected) [Nonempty V] {σ : Set (LatticeReal L)}
    (hσ : IsFacet (G.growthPolytope L) σ) : affineDim σ = 1 := by
  have h0 := G.zero_mem_interior_growthPolytope (L := L) hG
  have h1 := hσ.2.2.2
  rw [affineDim_eq_finrank_of_zero_mem_interior h0, G.finrank_latticeReal (L := L)] at h1
  omega

/-- Vector-space rank $\dim_{\mathbb{R}}(\mathrm{aff}(\sigma)) = 1$ in dimension $n = 2$. -/
lemma twoDim_finrank_direction [Module.Free ℤ L] [Module.Finite ℤ L]
    (hG : G.IsStronglyConnected) [Nonempty V] {σ : Set (LatticeReal L)}
    (hσ : IsFacet (G.growthPolytope L) σ) :
    Module.finrank ℝ (affineSpan ℝ σ).direction = 1 := by
  have hdim := G.twoDim_affineDim_facet L hG hσ
  rw [affineDim_def] at hdim
  have hnat : Module.finrank ℝ (vectorSpan ℝ σ) = 1 := by exact_mod_cast hdim
  rwa [direction_affineSpan]

/-- Coordinate linear functional $\xi \colon L_{\mathbb{R}} \to_{\mathbb{R}} \mathbb{R}$
non-constant on the $1$-dimensional facet $\sigma$ in dimension $n = 2$
(`bound_v12.tex` Subsection 4.2, lines 1454–1464). -/
noncomputable def twoDimFacetCoord (hG : G.IsStronglyConnected)
    (σ : Set (LatticeReal L)) : LatticeReal L →ₗ[ℝ] ℝ := by
  classical
  let _ := hG
  have : Module.Free ℤ L := hG_per.free_lattice
  have : Module.Finite ℤ L := hG_per.finite_lattice
  let e := moduleTopologyEquivEuclidean (LatticeReal L)
  let d : LatticeReal L :=
    if hnt : Nontrivial (affineSpan ℝ σ).direction then
      (Classical.choose (exists_ne (0 : (affineSpan ℝ σ).direction))).1
    else 0
  exact (innerSL ℝ (e d)).toLinearMap.comp e.toLinearMap

/-- Existence of a direction vector $d \in \mathrm{aff}(\sigma)$ with $\xi(d) \neq 0$. -/
lemma twoDimFacetCoord_dir_ne_zero [Module.Free ℤ L] [Module.Finite ℤ L]
    (hG : G.IsStronglyConnected) [Nonempty V] {σ : Set (LatticeReal L)}
    (hσ : IsFacet (G.growthPolytope L) σ) :
    ∃ d ∈ (affineSpan ℝ σ).direction, G.twoDimFacetCoord L hG σ d ≠ 0 := by
  classical
  have hfr := G.twoDim_finrank_direction L hG hσ
  have hnt : Nontrivial (affineSpan ℝ σ).direction :=
    Module.nontrivial_of_finrank_eq_succ hfr
  dsimp only [twoDimFacetCoord]
  simp only [hnt, ↓reduceDIte]
  set u := Classical.choose (exists_ne (0 : (affineSpan ℝ σ).direction))
  have hu_ne : u.1 ≠ 0 := fun h0 ↦
    (Classical.choose_spec (exists_ne (0 : (affineSpan ℝ σ).direction))) (Subtype.ext h0)
  let e := moduleTopologyEquivEuclidean (LatticeReal L)
  refine ⟨u.1, u.2, ?_⟩
  change inner ℝ (e u.1) (e u.1) ≠ 0
  exact inner_self_ne_zero.mpr (e.map_ne_zero_iff.mpr hu_ne)

theorem twoDimFacetCoord_injOn_affineSpan (hG : G.IsStronglyConnected) [Nonempty V]
    {σ : Set (LatticeReal L)} (hσ : IsFacet (G.growthPolytope L) σ) :
    Set.InjOn (G.twoDimFacetCoord L hG σ) (affineSpan ℝ σ : Set (LatticeReal L)) := by
  have : Module.Free ℤ L := hG_per.free_lattice
  have : Module.Finite ℤ L := hG_per.finite_lattice
  obtain ⟨d, hd_dir, hd_ne⟩ := G.twoDimFacetCoord_dir_ne_zero L hG hσ
  have hfr := G.twoDim_finrank_direction L hG hσ
  have hd_sub_ne : (⟨d, hd_dir⟩ : (affineSpan ℝ σ).direction) ≠ 0 := fun h0 ↦ by
    have hd0 : d = 0 := congrArg Subtype.val h0
    exact hd_ne (by rw [hd0, map_zero])
  have hspan : Submodule.span ℝ ({⟨d, hd_dir⟩} : Set (affineSpan ℝ σ).direction) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [hfr, finrank_span_singleton hd_sub_ne]
  intro x hx y hy hxy
  have hdiff_dir : x - y ∈ (affineSpan ℝ σ).direction := AffineSubspace.vsub_mem_direction hx hy
  have hmem_span : (⟨x - y, hdiff_dir⟩ : (affineSpan ℝ σ).direction) ∈
      Submodule.span ℝ ({⟨d, hd_dir⟩} : Set (affineSpan ℝ σ).direction) := by
    rw [hspan]; trivial
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem_span
  have hxy_eq : x - y = r • d := (congrArg Subtype.val hr).symm
  have hξ_zero : G.twoDimFacetCoord L hG σ (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  rw [hxy_eq, map_smul, smul_eq_mul] at hξ_zero
  have hr0 : r = 0 := (mul_eq_zero.mp hξ_zero).resolve_right hd_ne
  rw [hr0, zero_smul] at hxy_eq
  exact sub_eq_zero.mp hxy_eq

private lemma twoDim_mem_convexHull_pair_iff_coord
    (hG : G.IsStronglyConnected) [Nonempty V] {σ : Set (LatticeReal L)}
    (hσ : IsFacet (G.growthPolytope L) σ) {x y z : LatticeReal L}
    (hx : x ∈ affineSpan ℝ σ) (hy : y ∈ affineSpan ℝ σ) (hz : z ∈ affineSpan ℝ σ)
    (hxz : G.twoDimFacetCoord L hG σ x < G.twoDimFacetCoord L hG σ z) :
    y ∈ convexHull ℝ ({x, z} : Set (LatticeReal L)) ↔
      G.twoDimFacetCoord L hG σ x ≤ G.twoDimFacetCoord L hG σ y ∧
        G.twoDimFacetCoord L hG σ y ≤ G.twoDimFacetCoord L hG σ z := by
  let ξ := G.twoDimFacetCoord L hG σ
  constructor
  · intro hy_conv
    have hsub : ({x, z} : Set (LatticeReal L)) ⊆ {w | ξ x ≤ ξ w ∧ ξ w ≤ ξ z} := by
      rintro w (rfl | rfl)
      · exact ⟨le_rfl, hxz.le⟩
      · exact ⟨hxz.le, le_rfl⟩
    have hconv : Convex ℝ {w : LatticeReal L | ξ x ≤ ξ w ∧ ξ w ≤ ξ z} := by
      intro u hu w hw a b ha hb hab
      change ξ x ≤ ξ (a • u + b • w) ∧ ξ (a • u + b • w) ≤ ξ z
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      refine ⟨?_, ?_⟩
      · calc
          ξ x = (a + b) * ξ x := by rw [hab, one_mul]
          _ = a * ξ x + b * ξ x := by ring
          _ ≤ a * ξ u + b * ξ w :=
            add_le_add (mul_le_mul_of_nonneg_left hu.1 ha) (mul_le_mul_of_nonneg_left hw.1 hb)
      · calc
          a * ξ u + b * ξ w ≤ a * ξ z + b * ξ z :=
            add_le_add (mul_le_mul_of_nonneg_left hu.2 ha) (mul_le_mul_of_nonneg_left hw.2 hb)
          _ = (a + b) * ξ z := by ring
          _ = ξ z := by rw [hab, one_mul]
    exact convexHull_min hsub hconv hy_conv
  · rintro ⟨hxy, hyz⟩
    let t : ℝ := (ξ y - ξ x) / (ξ z - ξ x)
    have hden : 0 < ξ z - ξ x := sub_pos.mpr hxz
    have ht_nn : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxy) hden.le
    have ht_le1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
    let w : LatticeReal L := (1 - t) • x + t • z
    have hw_conv : w ∈ convexHull ℝ ({x, z} : Set (LatticeReal L)) :=
      (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)) (sub_nonneg.mpr ht_le1) ht_nn (sub_add_cancel _ _)
    have hw_aff : w ∈ affineSpan ℝ σ :=
      convexHull_min (by rintro u (rfl | rfl) <;> assumption) (affineSpan ℝ σ).convex hw_conv
    have hξ_eq : ξ w = ξ y := by
      dsimp only [w, t]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
    have hwy : w = y := G.twoDimFacetCoord_injOn_affineSpan L hG hσ hw_aff hy hξ_eq
    rwa [← hwy]

/-- Number $\ell = \#(\mathrm{Im}(\nu) \cap \sigma) \ge 2$ of cycle-normalized vertices on a facet
$\sigma$ when $n = 2$ (`bound_v12.tex` line 1454). -/
noncomputable def twoDimVertCount (hG : G.IsStronglyConnected)
    (σ : Set (LatticeReal L)) : ℕ :=
  (((G.finite_range_cycleNormMap (L := L)).inter_of_left σ).toFinset.image
    (G.twoDimFacetCoord L hG σ)).card

theorem two_le_twoDimVertCount (hG : G.IsStronglyConnected) [Nonempty V]
    {σ : Set (LatticeReal L)} (hσ : IsFacet (G.growthPolytope L) σ) :
    2 ≤ G.twoDimVertCount L hG σ := by
  have : Module.Free ℤ L := hG_per.free_lattice
  have : Module.Finite ℤ L := hG_per.finite_lattice
  let S := ((G.finite_range_cycleNormMap (L := L)).inter_of_left σ).toFinset
  have hinj : Set.InjOn (G.twoDimFacetCoord L hG σ) (S : Set (LatticeReal L)) :=
    (G.twoDimFacetCoord_injOn_affineSpan L hG hσ).mono fun z hz ↦
      subset_affineSpan ℝ σ ((Set.Finite.mem_toFinset _).mp hz).2
  have hcard_eq : G.twoDimVertCount L hG σ = S.card := Finset.card_image_of_injOn hinj
  rw [hcard_eq]
  by_contra hlt
  have hle1 : S.card ≤ 1 := by omega
  have hsub : (S : Set (LatticeReal L)).Subsingleton := Finset.card_le_one.mp hle1
  have hσ_eq : σ = convexHull ℝ (S : Set (LatticeReal L)) := by
    rw [G.facet_eq_convexHull_cycleNormMap_inter hG hσ]
    congr 1; ext z; simp [S]
  have hσ_sub : σ.Subsingleton := by
    rw [hσ_eq]
    rcases hsub.eq_empty_or_singleton with h0 | ⟨x, hx⟩
    · rw [h0, convexHull_empty]; exact Set.subsingleton_empty
    · rw [hx, convexHull_singleton]; exact Set.subsingleton_singleton
  have hfr_zero : Module.finrank ℝ (affineSpan ℝ σ).direction = 0 := by
    rw [direction_affineSpan]
    have hbot : vectorSpan ℝ σ = ⊥ := by
      rcases hσ_sub.eq_empty_or_singleton with h0 | ⟨x, hx⟩
      · rw [h0, vectorSpan_empty]
      · rw [hx, vectorSpan_singleton]
    rw [hbot, finrank_bot]
  have hfr_one := G.twoDim_finrank_direction L hG hσ
  omega

/-- Ordered enumeration $v_0, v_1, \ldots, v_{\ell - 1}$ of $\mathrm{Im}(\nu) \cap \sigma$ in
strictly increasing order along $\sigma$ (`bound_v12.tex` line 1463, zero-indexed). -/
noncomputable def twoDimOrderedVerts (hG : G.IsStronglyConnected)
    (σ : Set (LatticeReal L)) (i : Fin (G.twoDimVertCount L hG σ)) : LatticeReal L := by
  classical
  let S := ((G.finite_range_cycleNormMap (L := L)).inter_of_left σ).toFinset
  let X := S.image (G.twoDimFacetCoord L hG σ)
  exact (Finset.mem_image.mp (X.orderEmbOfFin_mem rfl i)).choose

theorem twoDimOrderedVerts_mem (hG : G.IsStronglyConnected)
    (σ : Set (LatticeReal L)) (i : Fin (G.twoDimVertCount L hG σ)) :
    G.twoDimOrderedVerts L hG σ i ∈ Set.range (G.cycleNormMap L) ∩ σ := by
  classical
  let S := ((G.finite_range_cycleNormMap (L := L)).inter_of_left σ).toFinset
  let X := S.image (G.twoDimFacetCoord L hG σ)
  have hmem := (Finset.mem_image.mp (X.orderEmbOfFin_mem rfl i)).choose_spec.1
  exact (Set.Finite.mem_toFinset _).mp hmem

private lemma twoDimFacetCoord_twoDimOrderedVerts (hG : G.IsStronglyConnected)
    (σ : Set (LatticeReal L)) (i : Fin (G.twoDimVertCount L hG σ)) :
    G.twoDimFacetCoord L hG σ (G.twoDimOrderedVerts L hG σ i) =
      (((G.finite_range_cycleNormMap (L := L)).inter_of_left σ).toFinset.image
        (G.twoDimFacetCoord L hG σ)).orderEmbOfFin rfl i := by
  classical
  let S := ((G.finite_range_cycleNormMap (L := L)).inter_of_left σ).toFinset
  let X := S.image (G.twoDimFacetCoord L hG σ)
  exact (Finset.mem_image.mp (X.orderEmbOfFin_mem rfl i)).choose_spec.2

theorem twoDimOrderedVerts_strictMono (hG : G.IsStronglyConnected)
    (σ : Set (LatticeReal L)) :
    StrictMono (G.twoDimFacetCoord L hG σ ∘ G.twoDimOrderedVerts L hG σ) := by
  intro i j hij
  simp only [Function.comp_apply, G.twoDimFacetCoord_twoDimOrderedVerts L hG σ]
  let S := ((G.finite_range_cycleNormMap (L := L)).inter_of_left σ).toFinset
  let X := S.image (G.twoDimFacetCoord L hG σ)
  exact (X.orderEmbOfFin rfl).strictMono hij

theorem twoDimOrderedVerts_injective (hG : G.IsStronglyConnected)
    (σ : Set (LatticeReal L)) :
    Function.Injective (G.twoDimOrderedVerts L hG σ) := by
  intro i j hij
  exact (G.twoDimOrderedVerts_strictMono L hG σ).injective
    (by simp [Function.comp_apply, hij])

theorem range_twoDimOrderedVerts (hG : G.IsStronglyConnected) [Nonempty V]
    {σ : Set (LatticeReal L)} (hσ : IsFacet (G.growthPolytope L) σ) :
    Set.range (G.twoDimOrderedVerts L hG σ) = Set.range (G.cycleNormMap L) ∩ σ := by
  ext z
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨i, rfl⟩
    exact G.twoDimOrderedVerts_mem L hG σ i
  · let S := ((G.finite_range_cycleNormMap (L := L)).inter_of_left σ).toFinset
    let X := S.image (G.twoDimFacetCoord L hG σ)
    have hcard : X.card = G.twoDimVertCount L hG σ := rfl
    have hzX : G.twoDimFacetCoord L hG σ z ∈ X :=
      Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).mpr hz)
    obtain ⟨i, hi⟩ : G.twoDimFacetCoord L hG σ z ∈ Set.range (X.orderEmbOfFin hcard) := by
      rw [Finset.range_orderEmbOfFin X hcard]
      exact Finset.mem_coe.mpr hzX
    refine ⟨i, G.twoDimFacetCoord_injOn_affineSpan L hG hσ
      (subset_affineSpan ℝ σ (G.twoDimOrderedVerts_mem L hG σ i).2)
      (subset_affineSpan ℝ σ hz.2) ?_⟩
    rw [G.twoDimFacetCoord_twoDimOrderedVerts L hG σ]
    exact hi

/-- Consecutive $1$-simplex $\Delta_i := \mathrm{conv}(\{v_i, v_{i+1}\})$
(`bound_v12.tex` line 1464, zero-indexed for $0 \le i < \ell - 1$). -/
noncomputable def twoDimSimplex (hG : G.IsStronglyConnected)
    (σ : Set (LatticeReal L)) (i : Fin (G.twoDimVertCount L hG σ - 1)) :
    Set (LatticeReal L) :=
  convexHull ℝ
    ({G.twoDimOrderedVerts L hG σ ⟨i.1, by omega⟩,
      G.twoDimOrderedVerts L hG σ ⟨i.1 + 1, by omega⟩} : Set (LatticeReal L))

theorem twoDimSimplex_isAffineSimplex (hG : G.IsStronglyConnected)
    (σ : Set (LatticeReal L)) (i : Fin (G.twoDimVertCount L hG σ - 1)) :
    IsAffineSimplexOfDim 1 (G.twoDimSimplex L hG σ i) := by
  let v₀ := G.twoDimOrderedVerts L hG σ ⟨i.1, by omega⟩
  let v₁ := G.twoDimOrderedVerts L hG σ ⟨i.1 + 1, by omega⟩
  have hne : v₀ ≠ v₁ := fun heq ↦ by
    have hinj := G.twoDimOrderedVerts_injective L hG σ heq
    have : i.1 = i.1 + 1 := congrArg Fin.val hinj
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
  refine ⟨⟨pts, haff⟩, ?_⟩
  change convexHull ℝ ({v₀, v₁} : Set (LatticeReal L)) = convexHull ℝ (Set.range pts)
  congr 1; ext z; simp [pts, or_comm]

theorem extremePoints_twoDimSimplex (hG : G.IsStronglyConnected)
    (σ : Set (LatticeReal L)) (i : Fin (G.twoDimVertCount L hG σ - 1)) :
    (G.twoDimSimplex L hG σ i).extremePoints ℝ =
      {G.twoDimOrderedVerts L hG σ ⟨i.1, by omega⟩,
       G.twoDimOrderedVerts L hG σ ⟨i.1 + 1, by omega⟩} := by
  let v₀ := G.twoDimOrderedVerts L hG σ ⟨i.1, by omega⟩
  let v₁ := G.twoDimOrderedVerts L hG σ ⟨i.1 + 1, by omega⟩
  have hne : v₀ ≠ v₁ := fun heq ↦ by
    have hinj := G.twoDimOrderedVerts_injective L hG σ heq
    have : i.1 = i.1 + 1 := congrArg Fin.val hinj
    omega
  obtain ⟨s, hs⟩ := G.twoDimSimplex_isAffineSimplex L hG σ i
  rw [hs, extremePoints_closedSimplex]
  have hsub : Set.range s.points ⊆ ({v₀, v₁} : Set (LatticeReal L)) := by
    have h1 : (s.closedSimplex).extremePoints ℝ ⊆ ({v₀, v₁} : Set (LatticeReal L)) := by
      rw [← hs]
      exact extremePoints_convexHull_subset
    rwa [extremePoints_closedSimplex] at h1
  refine Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)
  rw [Set.ncard_range_of_injective s.independent.injective, Set.ncard_pair hne]
  simp

/-- Explicit $1$-dimensional triangulation $T_\sigma = \{\Delta_0, \ldots, \Delta_{\ell - 2}\}$ of
a facet $\sigma$ in dimension $n = 2$ (`bound_v12.tex` line 1455). -/
noncomputable def tri2Dim (hG : G.IsStronglyConnected)
    (σ : Set (LatticeReal L)) : Set (Set (LatticeReal L)) :=
  Set.range (G.twoDimSimplex L hG σ)

theorem isRationalTriangulation_tri2Dim (hG : G.IsStronglyConnected) [Nonempty V]
    {σ : Set (LatticeReal L)} (hσ : IsFacet (G.growthPolytope L) σ) :
    IsRationalTriangulation L σ (G.tri2Dim L hG σ) := by
  have : Module.Free ℤ L := hG_per.free_lattice
  have : Module.Finite ℤ L := hG_per.finite_lattice
  let ℓ := G.twoDimVertCount L hG σ
  have hℓ2 : 2 ≤ ℓ := G.two_le_twoDimVertCount L hG hσ
  let v := G.twoDimOrderedVerts L hG σ
  let ξ := G.twoDimFacetCoord L hG σ
  have hv_mem : ∀ j : Fin ℓ, v j ∈ Set.range (G.cycleNormMap L) ∩ σ :=
    G.twoDimOrderedVerts_mem L hG σ
  have hv_mono : StrictMono (ξ ∘ v) := G.twoDimOrderedVerts_strictMono L hG σ
  have hdim_σ : affineDim σ = 1 := G.twoDim_affineDim_facet L hG hσ
  refine (isRationalTriangulation_def L σ (G.tri2Dim L hG σ)).mpr ⟨⟨Set.finite_range _,
    fun Δ hΔ ↦ ?_, ?_, ?_⟩, fun Δ hΔ x hx ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := hΔ
    rw [hdim_σ]
    exact G.twoDimSimplex_isAffineSimplex L hG σ i
  · ext z
    refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · have hσ_eq : σ = convexHull ℝ (Set.range v) :=
        (G.facet_eq_convexHull_cycleNormMap_inter hG hσ).trans
          (congrArg (convexHull ℝ) (G.range_twoDimOrderedVerts L hG hσ).symm)
      have hsub_seg : Set.range v ⊆ convexHull ℝ ({v ⟨0, by omega⟩, v ⟨ℓ - 1, by omega⟩} :
          Set (LatticeReal L)) := by
        rintro _ ⟨j, rfl⟩
        rw [G.twoDim_mem_convexHull_pair_iff_coord L hG hσ
          (subset_affineSpan ℝ σ (hv_mem _).2) (subset_affineSpan ℝ σ (hv_mem j).2)
          (subset_affineSpan ℝ σ (hv_mem _).2)
          (hv_mono (Fin.lt_def.mpr (by dsimp only; omega)))]
        refine ⟨?_, ?_⟩
        · by_cases hj0 : j.1 = 0
          · have : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [this]
          · exact (hv_mono (Fin.lt_def.mpr (by dsimp only; omega))).le
        · by_cases hjl : j.1 = ℓ - 1
          · have : j = ⟨ℓ - 1, by omega⟩ := Fin.ext hjl; rw [this]
          · exact (hv_mono (Fin.lt_def.mpr (by dsimp only; omega))).le
      have hz_seg : z ∈ convexHull ℝ ({v ⟨0, by omega⟩, v ⟨ℓ - 1, by omega⟩} :
          Set (LatticeReal L)) :=
        convexHull_min hsub_seg (convex_convexHull ℝ _) (hσ_eq ▸ hz)
      obtain ⟨hlow, hhigh⟩ := (G.twoDim_mem_convexHull_pair_iff_coord L hG hσ
        (subset_affineSpan ℝ σ (hv_mem _).2) (subset_affineSpan ℝ σ hz)
        (subset_affineSpan ℝ σ (hv_mem _).2)
        (hv_mono (Fin.lt_def.mpr (by dsimp only; omega)))).mp hz_seg
      have hex_idx : ∃ (k : ℕ) (hk : k < ℓ - 1),
          ξ (v ⟨k, by omega⟩) ≤ ξ z ∧ ξ z ≤ ξ (v ⟨k + 1, by omega⟩) := by
        have hind : ∀ (m : ℕ) (hm : m ≤ ℓ - 1), ξ z ≤ ξ (v ⟨m, by omega⟩) →
            ∃ (k : ℕ) (hk : k < ℓ - 1),
              ξ (v ⟨k, by omega⟩) ≤ ξ z ∧ ξ z ≤ ξ (v ⟨k + 1, by omega⟩) := by
          intro m
          induction m with
          | zero =>
            intro _ hm0
            exact ⟨0, by omega, hlow,
              hm0.trans (hv_mono (Fin.lt_def.mpr (by dsimp only; omega))).le⟩
          | succ m ih =>
            intro hm_le hzm
            by_cases hzm' : ξ z ≤ ξ (v ⟨m, by omega⟩)
            · exact ih (by omega) hzm'
            · exact ⟨m, by omega, le_of_not_ge hzm', hzm⟩
        exact hind (ℓ - 1) le_rfl hhigh
      obtain ⟨k, hk, hzk1, hzk2⟩ := hex_idx
      rw [Set.mem_iUnion₂]
      refine ⟨G.twoDimSimplex L hG σ ⟨k, hk⟩, ⟨⟨k, hk⟩, rfl⟩, ?_⟩
      exact (G.twoDim_mem_convexHull_pair_iff_coord L hG hσ
        (subset_affineSpan ℝ σ (hv_mem _).2) (subset_affineSpan ℝ σ hz)
        (subset_affineSpan ℝ σ (hv_mem _).2)
        (hv_mono (Fin.lt_def.mpr (by dsimp only; omega)))).mpr ⟨hzk1, hzk2⟩
    · rw [Set.mem_iUnion₂] at hz
      obtain ⟨_, ⟨i, rfl⟩, hzi⟩ := hz
      refine convexHull_min ?_ (hσ.isFace.convex (G.convex_growthPolytope (L := L))) hzi
      rintro _ (rfl | rfl)
      · exact (hv_mem _).2
      · exact (hv_mem _).2
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    have hΔi_simp := G.twoDimSimplex_isAffineSimplex L hG σ i
    rw [hΔi_simp.isFace_iff_exists_subset_extremePoints, G.extremePoints_twoDimSimplex L hG σ i]
    let vi0 := v ⟨i.1, by omega⟩
    let vi1 := v ⟨i.1 + 1, by omega⟩
    let vj0 := v ⟨j.1, by omega⟩
    let vj1 := v ⟨j.1 + 1, by omega⟩
    have hmem_i : ∀ z ∈ G.twoDimSimplex L hG σ i,
        z ∈ affineSpan ℝ σ ∧ ξ vi0 ≤ ξ z ∧ ξ z ≤ ξ vi1 := by
      intro z hz
      have hz_aff : z ∈ affineSpan ℝ σ := convexHull_min
        (by rintro _ (rfl | rfl) <;> exact subset_affineSpan ℝ σ (hv_mem _).2)
        (affineSpan ℝ σ).convex hz
      exact ⟨hz_aff, (G.twoDim_mem_convexHull_pair_iff_coord L hG hσ
        (subset_affineSpan ℝ σ (hv_mem _).2) hz_aff
        (subset_affineSpan ℝ σ (hv_mem _).2)
        (hv_mono (Fin.lt_def.mpr (by dsimp only; omega)))).mp hz⟩
    have hmem_j : ∀ z ∈ G.twoDimSimplex L hG σ j,
        z ∈ affineSpan ℝ σ ∧ ξ vj0 ≤ ξ z ∧ ξ z ≤ ξ vj1 := by
      intro z hz
      have hz_aff : z ∈ affineSpan ℝ σ := convexHull_min
        (by rintro _ (rfl | rfl) <;> exact subset_affineSpan ℝ σ (hv_mem _).2)
        (affineSpan ℝ σ).convex hz
      exact ⟨hz_aff, (G.twoDim_mem_convexHull_pair_iff_coord L hG hσ
        (subset_affineSpan ℝ σ (hv_mem _).2) hz_aff
        (subset_affineSpan ℝ σ (hv_mem _).2)
        (hv_mono (Fin.lt_def.mpr (by dsimp only; omega)))).mp hz⟩
    rcases lt_trichotomy i.1 j.1 with hij | hij | hij
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hij) with hstep | hfar
      · refine ⟨{vi1}, Set.singleton_subset_iff.mpr (Or.inr rfl), ?_⟩
        rw [convexHull_singleton]
        ext z
        refine ⟨fun ⟨hzi, hzj⟩ ↦ ?_, fun hz ↦ ?_⟩
        · obtain ⟨hz_aff, _, hz_le⟩ := hmem_i z hzi
          obtain ⟨_, hz_ge, _⟩ := hmem_j z hzj
          have hvi1_vj0 : vi1 = vj0 := congrArg v (Fin.ext hstep)
          rw [← hvi1_vj0] at hz_ge
          exact G.twoDimFacetCoord_injOn_affineSpan L hG hσ hz_aff
            (subset_affineSpan ℝ σ (hv_mem _).2) (le_antisymm hz_le hz_ge)
        · rw [Set.mem_singleton_iff] at hz
          subst hz
          have hvi1_vj0 : vi1 = vj0 := congrArg v (Fin.ext hstep)
          have hmem_j : vi1 ∈ G.twoDimSimplex L hG σ j := by
            change vi1 ∈ convexHull ℝ ({vj0, vj1} : Set (LatticeReal L))
            rw [hvi1_vj0]
            exact subset_convexHull ℝ _ (Or.inl rfl)
          exact ⟨subset_convexHull ℝ _ (Or.inr rfl), hmem_j⟩
      · refine ⟨∅, Set.empty_subset _, ?_⟩
        rw [convexHull_empty]
        ext z
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hzi hzj
        have h1 := (hmem_i z hzi).2.2
        have h2 := (hmem_j z hzj).2.1
        have h3 : ξ vi1 < ξ vj0 := hv_mono (Fin.lt_def.mpr (by dsimp only; omega))
        linarith
    · have hij' : i = j := Fin.ext hij
      subst hij'
      refine ⟨{vi0, vi1}, Set.Subset.rfl, ?_⟩
      simp only [twoDimSimplex, vi0, vi1, v, Set.inter_self]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hij) with hstep | hfar
      · refine ⟨{vi0}, Set.singleton_subset_iff.mpr (Or.inl rfl), ?_⟩
        rw [convexHull_singleton]
        ext z
        refine ⟨fun ⟨hzi, hzj⟩ ↦ ?_, fun hz ↦ ?_⟩
        · obtain ⟨hz_aff, hz_ge, _⟩ := hmem_i z hzi
          obtain ⟨_, _, hz_le⟩ := hmem_j z hzj
          have hvi0_vj1 : vi0 = vj1 := congrArg v (Fin.ext hstep.symm)
          rw [← hvi0_vj1] at hz_le
          exact G.twoDimFacetCoord_injOn_affineSpan L hG hσ hz_aff
            (subset_affineSpan ℝ σ (hv_mem _).2) (le_antisymm hz_le hz_ge)
        · rw [Set.mem_singleton_iff] at hz
          subst hz
          have hvi0_vj1 : vi0 = vj1 := congrArg v (Fin.ext hstep.symm)
          have hmem_j : vi0 ∈ G.twoDimSimplex L hG σ j := by
            change vi0 ∈ convexHull ℝ ({vj0, vj1} : Set (LatticeReal L))
            rw [hvi0_vj1]
            exact subset_convexHull ℝ _ (Or.inr rfl)
          exact ⟨subset_convexHull ℝ _ (Or.inl rfl), hmem_j⟩
      · refine ⟨∅, Set.empty_subset _, ?_⟩
        rw [convexHull_empty]
        ext z
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hzi hzj
        have h1 := (hmem_i z hzi).2.1
        have h2 := (hmem_j z hzj).2.2
        have h3 : ξ vj1 < ξ vi0 := hv_mono (Fin.lt_def.mpr (by dsimp only; omega))
        linarith
  · obtain ⟨i, rfl⟩ := hΔ
    rw [G.extremePoints_twoDimSimplex L hG σ i] at hx
    rcases hx with hx0 | hx1
    · rw [hx0]
      obtain ⟨q, hq⟩ := (hv_mem ⟨i.1, by omega⟩).1
      dsimp only [v] at hq
      rw [← hq]
      exact G.cycleNormMap_mem_ratSpan (L := L) q
    · rw [hx1]
      obtain ⟨q, hq⟩ := (hv_mem ⟨i.1 + 1, by omega⟩).1
      dsimp only [v] at hq
      rw [← hq]
      exact G.cycleNormMap_mem_ratSpan (L := L) q

theorem isCycleAdaptedTriangulation_tri2Dim (hG : G.IsStronglyConnected) [Nonempty V]
    {σ : Set (LatticeReal L)} (hσ : IsFacet (G.growthPolytope L) σ) :
    G.IsCycleAdaptedTriangulation L σ (G.tri2Dim L hG σ) := by
  classical
  have : Module.Free ℤ L := hG_per.free_lattice
  have : Module.Finite ℤ L := hG_per.finite_lattice
  let ℓ := G.twoDimVertCount L hG σ
  have hℓ2 : 2 ≤ ℓ := G.two_le_twoDimVertCount L hG hσ
  let v := G.twoDimOrderedVerts L hG σ
  let ξ := G.twoDimFacetCoord L hG σ
  have hv_mem : ∀ j : Fin ℓ, v j ∈ Set.range (G.cycleNormMap L) ∩ σ :=
    G.twoDimOrderedVerts_mem L hG σ
  have hv_mono : StrictMono (ξ ∘ v) := G.twoDimOrderedVerts_strictMono L hG σ
  rw [G.isCycleAdaptedTriangulation_def L σ (G.tri2Dim L hG σ)]
  rintro _ ⟨i, rfl⟩ F hF_sub
  have hΔi_simp := G.twoDimSimplex_isAffineSimplex L hG σ i
  rw [hΔi_simp.isFace_iff_exists_subset_extremePoints, G.extremePoints_twoDimSimplex L hG σ i]
  let vi0 := v ⟨i.1, by omega⟩
  let vi1 := v ⟨i.1 + 1, by omega⟩
  have hmem_i : ∀ z ∈ G.twoDimSimplex L hG σ i,
      z ∈ affineSpan ℝ σ ∧ ξ vi0 ≤ ξ z ∧ ξ z ≤ ξ vi1 := by
    intro z hz
    have hz_aff : z ∈ affineSpan ℝ σ := convexHull_min
      (by rintro _ (rfl | rfl) <;> exact subset_affineSpan ℝ σ (hv_mem _).2)
      (affineSpan ℝ σ).convex hz
    exact ⟨hz_aff, (G.twoDim_mem_convexHull_pair_iff_coord L hG hσ
      (subset_affineSpan ℝ σ (hv_mem _).2) hz_aff
      (subset_affineSpan ℝ σ (hv_mem _).2) (hv_mono (Fin.lt_def.mpr (Nat.lt_succ_self i.1)))).mp hz⟩
  rcases F.eq_empty_or_nonempty with rfl | hF_ne
  · refine ⟨∅, Set.empty_subset _, ?_⟩
    simp
  · let J : Finset (Fin ℓ) := Finset.univ.filter fun j ↦ v j ∈ F
    have hJ_ne : J.Nonempty := by
      obtain ⟨z, hzF⟩ := hF_ne
      obtain ⟨j, rfl⟩ := (G.range_twoDimOrderedVerts L hG hσ) ▸ hF_sub hzF
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hzF⟩⟩
    let j_min : Fin ℓ := J.min' hJ_ne
    let j_max : Fin ℓ := J.max' hJ_ne
    have hj_min_F : v j_min ∈ F := (Finset.mem_filter.mp (Finset.min'_mem J hJ_ne)).2
    have hj_max_F : v j_max ∈ F := (Finset.mem_filter.mp (Finset.max'_mem J hJ_ne)).2
    have hj_minmax_le : j_min ≤ j_max := Finset.min'_le _ _ (Finset.max'_mem J hJ_ne)
    have hconvF_iff : ∀ z ∈ affineSpan ℝ σ,
        z ∈ convexHull ℝ F ↔ ξ (v j_min) ≤ ξ z ∧ ξ z ≤ ξ (v j_max) := by
      intro z hz_aff
      constructor
      · intro hz_conv
        have hsub : F ⊆ {w | ξ (v j_min) ≤ ξ w ∧ ξ w ≤ ξ (v j_max)} := by
          intro w hwF
          obtain ⟨j, rfl⟩ := (G.range_twoDimOrderedVerts L hG hσ) ▸ hF_sub hwF
          have hjJ : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hwF⟩
          exact ⟨hv_mono.monotone (Finset.min'_le J j hjJ),
            hv_mono.monotone (Finset.le_max' J j hjJ)⟩
        have hconv : Convex ℝ {w : LatticeReal L | ξ (v j_min) ≤ ξ w ∧ ξ w ≤ ξ (v j_max)} := by
          intro u hu w hw a b ha hb hab
          change ξ (v j_min) ≤ ξ (a • u + b • w) ∧ ξ (a • u + b • w) ≤ ξ (v j_max)
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          refine ⟨?_, ?_⟩
          · calc
              ξ (v j_min) = (a + b) * ξ (v j_min) := by rw [hab, one_mul]
              _ = a * ξ (v j_min) + b * ξ (v j_min) := by ring
              _ ≤ a * ξ u + b * ξ w :=
                add_le_add (mul_le_mul_of_nonneg_left hu.1 ha) (mul_le_mul_of_nonneg_left hw.1 hb)
          · calc
              a * ξ u + b * ξ w ≤ a * ξ (v j_max) + b * ξ (v j_max) :=
                add_le_add (mul_le_mul_of_nonneg_left hu.2 ha) (mul_le_mul_of_nonneg_left hw.2 hb)
              _ = (a + b) * ξ (v j_max) := by ring
              _ = ξ (v j_max) := by rw [hab, one_mul]
        exact convexHull_min hsub hconv hz_conv
      · rintro ⟨hz_ge, hz_le⟩
        rcases eq_or_lt_of_le hj_minmax_le with heq_idx | hlt_idx
        · have heq_v : v j_min = v j_max := congrArg v heq_idx
          rw [← heq_v] at hz_le
          have hzv : z = v j_min := G.twoDimFacetCoord_injOn_affineSpan L hG hσ hz_aff
            (subset_affineSpan ℝ σ (hv_mem j_min).2) (le_antisymm hz_le hz_ge)
          exact hzv ▸ subset_convexHull ℝ F hj_min_F
        · have hz_pair : z ∈ convexHull ℝ ({v j_min, v j_max} : Set (LatticeReal L)) :=
            (G.twoDim_mem_convexHull_pair_iff_coord L hG hσ
              (subset_affineSpan ℝ σ (hv_mem j_min).2) hz_aff
              (subset_affineSpan ℝ σ (hv_mem j_max).2) (hv_mono hlt_idx)).mpr ⟨hz_ge, hz_le⟩
          refine convexHull_mono ?_ hz_pair
          rintro _ (rfl | rfl)
          · exact hj_min_F
          · exact hj_max_F
    by_cases hdisj_hi : j_max.1 < i.1
    · refine ⟨∅, Set.empty_subset _, ?_⟩
      rw [convexHull_empty]
      ext z
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hzi hzF
      obtain ⟨hz_aff, hz_ge_i, _⟩ := hmem_i z hzi
      have hz_le_max := ((hconvF_iff z hz_aff).mp hzF).2
      have hstrict : ξ (v j_max) < ξ vi0 := hv_mono (Fin.lt_def.mpr (by dsimp only; omega))
      linarith
    · by_cases hdisj_lo : i.1 + 1 < j_min.1
      · refine ⟨∅, Set.empty_subset _, ?_⟩
        rw [convexHull_empty]
        ext z
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hzi hzF
        obtain ⟨hz_aff, _, hz_le_i⟩ := hmem_i z hzi
        have hz_ge_min := ((hconvF_iff z hz_aff).mp hzF).1
        have hstrict : ξ vi1 < ξ (v j_min) := hv_mono (Fin.lt_def.mpr (by dsimp only; omega))
        linarith
      · by_cases hleft_pt : j_max.1 = i.1
        · refine ⟨{vi0}, Set.singleton_subset_iff.mpr (Or.inl rfl), ?_⟩
          rw [convexHull_singleton]
          ext z
          refine ⟨fun ⟨hzi, hzF⟩ ↦ ?_, fun hz ↦ ?_⟩
          · obtain ⟨hz_aff, hz_ge_i, _⟩ := hmem_i z hzi
            have hz_le_max := ((hconvF_iff z hz_aff).mp hzF).2
            have hvmax_eq : v j_max = vi0 := congrArg v (Fin.ext hleft_pt)
            rw [hvmax_eq] at hz_le_max
            exact G.twoDimFacetCoord_injOn_affineSpan L hG hσ hz_aff
              (subset_affineSpan ℝ σ (hv_mem _).2) (le_antisymm hz_le_max hz_ge_i)
          · rw [Set.mem_singleton_iff] at hz
            subst hz
            have hvmax_eq : v j_max = vi0 := congrArg v (Fin.ext hleft_pt)
            refine ⟨subset_convexHull ℝ _ (Or.inl rfl), ?_⟩
            rw [hconvF_iff vi0 (subset_affineSpan ℝ σ (hv_mem _).2), hvmax_eq]
            exact ⟨hv_mono.monotone (Fin.le_def.mpr (by dsimp only; omega)), le_rfl⟩
        · by_cases hright_pt : j_min.1 = i.1 + 1
          · refine ⟨{vi1}, Set.singleton_subset_iff.mpr (Or.inr rfl), ?_⟩
            rw [convexHull_singleton]
            ext z
            refine ⟨fun ⟨hzi, hzF⟩ ↦ ?_, fun hz ↦ ?_⟩
            · obtain ⟨hz_aff, _, hz_le_i⟩ := hmem_i z hzi
              have hz_ge_min := ((hconvF_iff z hz_aff).mp hzF).1
              have hvmin_eq : v j_min = vi1 := congrArg v (Fin.ext hright_pt)
              rw [hvmin_eq] at hz_ge_min
              exact G.twoDimFacetCoord_injOn_affineSpan L hG hσ hz_aff
                (subset_affineSpan ℝ σ (hv_mem _).2) (le_antisymm hz_le_i hz_ge_min)
            · rw [Set.mem_singleton_iff] at hz
              subst hz
              have hvmin_eq : v j_min = vi1 := congrArg v (Fin.ext hright_pt)
              refine ⟨subset_convexHull ℝ _ (Or.inr rfl), ?_⟩
              rw [hconvF_iff vi1 (subset_affineSpan ℝ σ (hv_mem _).2), hvmin_eq]
              exact ⟨le_rfl, hv_mono.monotone (Fin.le_def.mpr (by dsimp only; omega))⟩
          · refine ⟨{vi0, vi1}, Set.Subset.rfl, ?_⟩
            ext z
            simp only [Set.mem_inter_iff]
            refine ⟨fun ⟨hzi, _⟩ ↦ hzi, fun hzi ↦ ⟨hzi, ?_⟩⟩
            obtain ⟨hz_aff, hz_ge_i, hz_le_i⟩ := hmem_i z hzi
            rw [hconvF_iff z hz_aff]
            exact ⟨(hv_mono.monotone (Fin.le_def.mpr (by dsimp only; omega))).trans hz_ge_i,
              hz_le_i.trans (hv_mono.monotone (Fin.le_def.mpr (by dsimp only; omega)))⟩

end TwoDimInvariants

end WeightedDirectedGraph

end Papers.arxiv_2310_19569
