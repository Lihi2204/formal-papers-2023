module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Paluzo-Hidalgo, Miguel A.
   Gutiérrez-Naranjo, Rocio Gonzalez-Diaz, "Trainable and Explainable Simplicial Map Neural
   Networks", arXiv:2306.00010 (v1), https://arxiv.org/abs/2306.00010, DOI:
   https://doi.org/10.1016/j.ins.2024.120474. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00010.BoundaryExtension

import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.SimplicialComplex.Carrier
import TauCeti.Analysis.Normed.Affine.Generic

/-!
# Algorithmic Cone-Simplex Bridge for Hypersphere Boundary Extension

Bridges the algorithmic radial-cone definition of $\xi_U(x)$ in Section 3
of Paluzo-Hidalgo, Gutiérrez-Naranjo, and Gonzalez-Diaz (`arXiv:2306.00010v1`)—using visible
boundary facets $\Gamma \subseteq \delta\mathrm{Del}(U)$ (`visibleBoundaryFacets`), radial
projections $w^x$ (`sphereProj`), and cone simplices $\langle w^x, \mu \rangle$—to the
Minkowski-gauge definition `extBaryCoord` used in `BoundaryExtension.lean`.

## Main declarations

- `Papers.arxiv_2306_00010.K_space_inner_finsetFacetNormal_le_zero`
- `Papers.arxiv_2306_00010.mem_visibleBoundaryFacets_of_mem_convexHull`
- `Papers.arxiv_2306_00010.coneSimplex_affineIndependent`
- `Papers.arxiv_2306_00010.mem_coneSimplex_of_notMem_space`
- `Papers.arxiv_2306_00010.coneSimplex_baryCoordFace_eq_extBaryCoord`
- `Papers.arxiv_2306_00010.exists_boundaryFacet_mem_convexHull_of_mem_frontier`
- `Papers.arxiv_2306_00010.exists_visibleBoundaryFacet_coneSimplex`

## Source correspondence

- `main.tex` (`arXiv:2306.00010v1`), Section `\ref{sec:unknown}`:
  - Step 1 ($\Gamma$ visibility): `K_space_inner_finsetFacetNormal_le_zero`,
    `mem_visibleBoundaryFacets_of_mem_convexHull`.
  - Steps 2–3 ($\sigma = \langle w^x, \mu \rangle$ and $\xi_U(x)$):
    `coneSimplex_affineIndependent`, `mem_coneSimplex_of_notMem_space`,
    `coneSimplex_baryCoordFace_eq_extBaryCoord`,
    `exists_boundaryFacet_mem_convexHull_of_mem_frontier`,
    `exists_visibleBoundaryFacet_coneSimplex`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_00010

open Finset Set Geometry
open PaperLib.EuclideanGeometry
open PaperLib.Geometry.SimplicialComplex
  (cofaces codimOneFaces oppositeVertex oppositeVertex_mem oppositeVertex_notMem
    insert_oppositeVertex_eq erase_oppositeVertex_eq mem_boundaryFacets_iff
    mem_boundaryFacets_iff_exists_singleton mem_codimOneFaces_iff mem_cofaces_iff
    mem_topSimplices_iff mem_affineSpan_iff_inner_finsetFacetNormal_eq_zero
    inner_finsetFacetNormal_lt_zero_of_mem_convexHull_sdiff
    inner_finsetFacetNormal_oppositeVertex_sub_lt_zero finsetFacetNormal_add_eq_zero_of_cofaces)
open scoped BigOperators InnerProductSpace

section ConeBridge

variable {n : ℕ}

private lemma centroid_notMem_convexHull_of_not_subset {K : SimplicialComplex ℝ (Euc n)}
    {μ τ : Finset (Euc n)} (hμ : μ ∈ K.faces) (hτ : τ ∈ K.faces) (hnot : ¬ μ ⊆ τ) :
    μ.centroid ℝ id ∉ convexHull ℝ (τ : Set (Euc n)) := by
  classical
  intro hqτ
  have hne : μ.Nonempty := K.nonempty_of_mem_faces hμ
  have hqμ : μ.centroid ℝ id ∈ convexHull ℝ (μ : Set (Euc n)) := μ.centroid_mem_convexHull hne
  have hq_inter : μ.centroid ℝ id ∈ convexHull ℝ ((μ ∩ τ : Finset (Euc n)) : Set (Euc n)) := by
    rw [Finset.coe_inter, ← K.convexHull_inter_convexHull hμ hτ]; exact ⟨hqμ, hqτ⟩
  obtain ⟨w, _, hw1, hwx⟩ := Finset.mem_convexHull'.mp hq_inter
  let w' : Euc n → ℝ := fun v ↦ if v ∈ μ ∩ τ then w v else 0
  have hw'1 : ∑ v ∈ μ, w' v = 1 := by
    rw [← Finset.sum_subset (Finset.inter_subset_left : μ ∩ τ ⊆ μ)
      (fun v _ hv ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hv)]
    exact (Finset.sum_congr rfl fun v hv ↦ ite_eq_left_iff.mpr fun h ↦ absurd hv h).trans hw1
  have hw'x : ∑ v ∈ μ, w' v • v = μ.centroid ℝ id := by
    rw [← Finset.sum_subset (Finset.inter_subset_left : μ ∩ τ ⊆ μ)
      (fun v _ hv ↦ by simp only [w', ite_eq_right_iff.mpr fun h ↦ absurd h hv, zero_smul])]
    exact (Finset.sum_congr rfl fun v hv ↦
      congrArg (· • v) (ite_eq_left_iff.mpr fun h ↦ absurd hv h)).trans hwx
  obtain ⟨v₀, hv₀μ, hv₀τ⟩ := Finset.not_subset.mp hnot
  have hc1 : ∑ _v ∈ μ, (μ.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hne.card_pos.ne')]
  have hcx : ∑ v ∈ μ, (μ.card : ℝ)⁻¹ • v = μ.centroid ℝ id := by
    change ∑ v ∈ μ, (μ.card : ℝ)⁻¹ • v = centerOfMass μ
    rw [centerOfMass_def hne, Finset.smul_sum]
  have h1 := baryCoordFace_unique (K.indep hμ) hqμ hw'1 hw'x v₀ hv₀μ
  have h2 := baryCoordFace_unique (K.indep hμ) hqμ hc1 hcx v₀ hv₀μ
  rw [show w' v₀ = 0 from by simp [w', hv₀τ]] at h1
  linarith [(inv_pos.mpr (Nat.cast_pos.mpr hne.card_pos) : (0 : ℝ) < (μ.card : ℝ)⁻¹)]

/-- For a finite convex pure `n`-dimensional simplicial complex `K` (`n ≥ 1`), the outward facet
normal `finsetFacetNormal T (SimplicialComplex.oppositeVertex T μ)` at `μ ∈ boundaryFacets K n`
with unique coface `T ∈ K.cofaces n μ` satisfies `⟪N, y - u₁⟫ ≤ 0` for every `y ∈ |K|` and
`u₁ ∈ μ` (Section 3). -/
theorem K_space_inner_finsetFacetNormal_le_zero
    {K : SimplicialComplex ℝ (Euc n)} [NeZero n]
    (hK : K.faces.Finite) (hpure : IsPureComplex K n) (hconv : Convex ℝ K.space)
    {μ T : Finset (Euc n)} (hμ : μ ∈ boundaryFacets K n) (hT : T ∈ cofaces K n μ)
    {u₁ y : Euc n} (hu₁ : u₁ ∈ μ) (hy : y ∈ K.space) :
    inner ℝ (finsetFacetNormal T (oppositeVertex T μ))
      (y - u₁) ≤ 0 := by
  obtain ⟨hμ_codim, T₀, hT₀⟩ := mem_boundaryFacets_iff_exists_singleton.mp hμ
  have hμ_faces : μ ∈ K.faces := (mem_codimOneFaces_iff.mp hμ_codim).1
  have hTeq : T = T₀ := Set.mem_singleton_iff.mp (hT₀ ▸ hT); subst hTeq
  let N := finsetFacetNormal T (oppositeVertex T μ)
  let q := μ.centroid ℝ id
  have hq_hull : q ∈ convexHull ℝ (μ : Set (Euc n)) :=
    μ.centroid_mem_convexHull (K.nonempty_of_mem_faces hμ_faces)
  have hq_inner := (mem_affineSpan_iff_inner_finsetFacetNormal_eq_zero hμ_codim hT
    (subset_affineSpan ℝ _ hu₁)).mp (convexHull_subset_affineSpan _ hq_hull)
  let S_other : Set (Finset (Euc n)) := {τ ∈ K.faces | ¬ μ ⊆ τ}
  let C_other : Set (Euc n) := ⋃ τ ∈ S_other, convexHull ℝ (τ : Set (Euc n))
  have hC_closed : IsClosed C_other :=
    (hK.subset fun _ (h : _ ∈ S_other) ↦ h.1).isClosed_biUnion fun τ _ ↦
      (τ.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hq_not : q ∉ C_other := by
    simp only [C_other, S_other, mem_iUnion, mem_sep_iff, exists_prop, not_exists, not_and]
    intro τ ⟨hτ, hnot⟩; exact centroid_notMem_convexHull_of_not_subset hμ_faces hτ hnot
  have hcont : Continuous (fun t : ℝ ↦ (1 - t) • q + t • y) := by fun_prop
  have hnhds : (fun t : ℝ ↦ (1 - t) • q + t • y) ⁻¹' C_otherᶜ ∈ nhds (0 : ℝ) :=
    hcont.continuousAt.preimage_mem_nhds (by
      simpa only [sub_zero, one_smul, zero_smul, add_zero] using
        hC_closed.isOpen_compl.mem_nhds hq_not)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let t : ℝ := min (1 / 2) (δ / 2); have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hδ_pos)
  let z : Euc n := (1 - t) • q + t • y
  have hz_not : z ∉ C_other := hball (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht_pos.le]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos))
  have hz_space : z ∈ K.space := hconv (K.convexHull_subset_space hμ_faces hq_hull) hy
    (sub_nonneg.mpr ((min_le_left _ _).trans (by norm_num))) ht_pos.le (by ring)
  obtain ⟨τ, hτ, hzτ⟩ := SimplicialComplex.mem_space_iff.mp hz_space
  have hμτ : μ ⊆ τ := by
    by_contra hnot; exact hz_not (mem_biUnion (⟨hτ, hnot⟩ : τ ∈ S_other) hzτ)
  obtain ⟨σ, hσ, hτσ, hσ_card⟩ := PreAbstractSimplicialComplex.IsPure.exists_coface hpure hτ
  have hσ_eq : σ = T :=
    Set.mem_singleton_iff.mp (hT₀ ▸ (mem_cofaces_iff.mpr
      ⟨mem_topSimplices_iff.mpr ⟨hσ, hσ_card⟩, hμτ.trans hτσ⟩ : σ ∈ cofaces K n μ))
  have hzT : z ∈ convexHull ℝ (T : Set (Euc n)) :=
    convexHull_mono (Finset.coe_subset.mpr (hσ_eq ▸ hτσ)) hzτ
  have hz_le : inner ℝ N (z - u₁) ≤ 0 := by
    by_cases hzμ : z ∈ convexHull ℝ (μ : Set (Euc n))
    · exact ((mem_affineSpan_iff_inner_finsetFacetNormal_eq_zero hμ_codim hT
        (subset_affineSpan ℝ _ hu₁)).mp (convexHull_subset_affineSpan _ hzμ)).le
    · exact (inner_finsetFacetNormal_lt_zero_of_mem_convexHull_sdiff hμ_codim hT
        (subset_affineSpan ℝ _ hu₁) ⟨hzT, hzμ⟩).le
  by_contra hlt; push Not at hlt
  have hz_sub : z - u₁ = (1 - t) • (q - u₁) + t • (y - u₁) := by
    ext i; simp only [z, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hz_pos : 0 < inner ℝ N (z - u₁) := by
    rw [hz_sub, inner_add_right, real_inner_smul_right, real_inner_smul_right, hq_inner,
      mul_zero, zero_add]; exact mul_pos ht_pos hlt
  linarith

private lemma inner_finsetFacetNormal_pos_of_mem_convexHull
    {K : SimplicialComplex ℝ (Euc n)} [NeZero n]
    (hK : K.faces.Finite) (hpure : IsPureComplex K n)
    (hconv : Convex ℝ K.space) (hzero : K.space ∈ nhds (0 : Euc n))
    {μ T : Finset (Euc n)} (hμ : μ ∈ boundaryFacets K n) (hT : T ∈ cofaces K n μ)
    {u₁ p : Euc n} (hu₁ : u₁ ∈ μ) (hpμ : p ∈ convexHull ℝ (μ : Set (Euc n))) :
    0 < inner ℝ (finsetFacetNormal T (oppositeVertex T μ))
      p := by
  have hμ_codim := (mem_boundaryFacets_iff.mp hμ).1
  have hμ_card : μ.card = n := (mem_codimOneFaces_iff.mp hμ_codim).2
  have hT_cof := mem_cofaces_iff.mp hT
  have hT_top := mem_topSimplices_iff.mp hT_cof.1
  let N := finsetFacetNormal T (oppositeVertex T μ)
  have hN_pos : 0 < ‖N‖ := norm_pos_iff.mpr (finsetFacetNormal_ne_zero
    (K.indep hT_top.1) hT_top.2 (oppositeVertex_mem hT_cof.2 hT_top.2 hμ_card))
  obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp hzero
  let y : Euc n := (ε / (2 * ‖N‖)) • N
  have hy_ball : y ∈ Metric.ball (0 : Euc n) ε := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (div_nonneg hε_pos.le (by positivity)),
      show ε / (2 * ‖N‖) * ‖N‖ = ε / 2 by field_simp [hN_pos.ne']]; exact half_lt_self hε_pos
  have hle := K_space_inner_finsetFacetNormal_le_zero hK hpure hconv hμ hT hu₁ (hball hy_ball)
  have hy_inn : inner ℝ N y = (ε / 2) * ‖N‖ := by
    dsimp only [y]; rw [real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hN_pos.ne']
  have hy_pos : 0 < inner ℝ N y := by rw [hy_inn]; positivity
  have hp_eq := (mem_affineSpan_iff_inner_finsetFacetNormal_eq_zero hμ_codim hT
    (subset_affineSpan ℝ _ hu₁)).mp (convexHull_subset_affineSpan _ hpμ)
  rw [inner_sub_right] at hle hp_eq; linarith

/-- Any boundary facet `μ ∈ boundaryFacets K n` whose convex hull contains `p(x)` belongs to
`visibleBoundaryFacets K x` for `x ∉ |K|` (Section 3, Step 1). -/
theorem mem_visibleBoundaryFacets_of_mem_convexHull
    {K : SimplicialComplex ℝ (Euc n)} [NeZero n]
    (hK : K.faces.Finite) (hpure : IsPureComplex K n)
    (hconv : Convex ℝ K.space) (hzero : K.space ∈ nhds (0 : Euc n))
    {x : Euc n} (hxK : x ∉ K.space) {μ : Finset (Euc n)}
    (hμ : μ ∈ boundaryFacets K n)
    (hpμ : (gauge K.space x)⁻¹ • x ∈ convexHull ℝ (μ : Set (Euc n))) :
    μ ∈ visibleBoundaryFacets K x := by
  obtain ⟨hμ_codim, T, hT_sing⟩ := mem_boundaryFacets_iff_exists_singleton.mp hμ
  have hμ_c := mem_codimOneFaces_iff.mp hμ_codim
  have hT : T ∈ cofaces K n μ := hT_sing ▸ Set.mem_singleton T
  have hT_cof := mem_cofaces_iff.mp hT
  have hT_top := mem_topSimplices_iff.mp hT_cof.1
  obtain ⟨u₁, hu₁⟩ := K.nonempty_of_mem_faces hμ_c.1
  let u₀ := oppositeVertex T μ
  let N := finsetFacetNormal T u₀
  have hu₀_not : u₀ ∉ μ := oppositeVertex_notMem hT_cof.2 hT_top.2 hμ_c.2
  have hins : insert u₀ μ ∈ K.faces := by
    rw [insert_oppositeVertex_eq hT_cof.2 hT_top.2 hμ_c.2]; exact hT_top.1
  have htan : ∀ v ∈ μ, ∀ w ∈ μ, inner ℝ N (v - w) = 0 := fun v hv w hw ↦
    (mem_affineSpan_iff_inner_finsetFacetNormal_eq_zero hμ_codim hT
      (subset_affineSpan ℝ _ hw)).mp (subset_affineSpan ℝ _ hv)
  have hu₀_neg : inner ℝ N (u₀ - u₁) < 0 :=
    inner_finsetFacetNormal_oppositeVertex_sub_lt_zero hμ_codim hT (subset_affineSpan ℝ _ hu₁)
  let p := (gauge K.space x)⁻¹ • x
  have hp_pos := inner_finsetFacetNormal_pos_of_mem_convexHull hK hpure hconv hzero hμ hT hu₁ hpμ
  have hp_eq := (mem_affineSpan_iff_inner_finsetFacetNormal_eq_zero hμ_codim hT
    (subset_affineSpan ℝ _ hu₁)).mp (convexHull_subset_affineSpan _ hpμ)
  have hg_gt : 1 < gauge K.space x := one_lt_gauge_of_notMem_space hK hconv hzero hxK
  have hx_decomp : x - u₁ = (gauge K.space x - 1) • p + (p - u₁) := by
    dsimp only [p]
    rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ (zero_lt_one.trans hg_gt).ne', one_smul]
    abel
  have hx_pos : 0 < inner ℝ N (x - u₁) := by
    rw [hx_decomp, inner_add_right, real_inner_smul_right, hp_eq, add_zero]
    exact mul_pos (sub_pos.mpr hg_gt) hp_pos
  exact ⟨hμ, u₀, u₁, N, hu₁, hins, hu₀_not, htan, mul_neg_of_neg_of_pos hu₀_neg hx_pos⟩

private lemma sphereProj_notMem_affineSpan
    {K : SimplicialComplex ℝ (Euc n)} [NeZero n]
    (hK : K.faces.Finite) (hpure : IsPureComplex K n)
    (hconv : Convex ℝ K.space) (hzero : K.space ∈ nhds (0 : Euc n))
    {R : ℝ} {x : Euc n} (hxB : x ∈ Metric.closedBall 0 R) (hxK : x ∉ K.space)
    {μ : Finset (Euc n)} (hμ : μ ∈ boundaryFacets K n)
    (hpμ : (gauge K.space x)⁻¹ • x ∈ convexHull ℝ (μ : Set (Euc n))) :
    sphereProj R x ∉ affineSpan ℝ (μ : Set (Euc n)) := by
  obtain ⟨hμ_codim, T, hT_sing⟩ := mem_boundaryFacets_iff_exists_singleton.mp hμ
  have hT : T ∈ cofaces K n μ := hT_sing ▸ Set.mem_singleton T
  obtain ⟨u₁, hu₁⟩ := K.nonempty_of_mem_faces (mem_codimOneFaces_iff.mp hμ_codim).1
  let N := finsetFacetNormal T (oppositeVertex T μ)
  let p := (gauge K.space x)⁻¹ • x
  have hp_pos := inner_finsetFacetNormal_pos_of_mem_convexHull hK hpure hconv hzero hμ hT hu₁ hpμ
  have hp_eq := (mem_affineSpan_iff_inner_finsetFacetNormal_eq_zero hμ_codim hT
    (subset_affineSpan ℝ _ hu₁)).mp (convexHull_subset_affineSpan _ hpμ)
  have hu₁_eq : inner ℝ N u₁ = inner ℝ N p := by rw [inner_sub_right] at hp_eq; linarith
  have hg_gt : 1 < gauge K.space x := one_lt_gauge_of_notMem_space hK hconv hzero hxK
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun h ↦ hxK (h ▸ mem_of_mem_nhds hzero)
  have hnorm_le : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hxB
  have hscale_ge : 1 ≤ R / ‖x‖ := (one_le_div hnorm_pos).mpr hnorm_le
  have hx_eq_smul : x = gauge K.space x • p := by
    dsimp only [p]; rw [smul_smul, mul_inv_cancel₀ (zero_lt_one.trans hg_gt).ne', one_smul]
  have hw_inn : inner ℝ N (sphereProj R x) = (R / ‖x‖) * (gauge K.space x * inner ℝ N p) := by
    rw [sphereProj_def, real_inner_smul_right]; conv_lhs => rhs; rw [hx_eq_smul,
      real_inner_smul_right]
  have hprod_gt : 1 < (R / ‖x‖) * gauge K.space x := by nlinarith
  intro hmem
  have h0 := (mem_affineSpan_iff_inner_finsetFacetNormal_eq_zero hμ_codim hT
    (subset_affineSpan ℝ _ hu₁)).mp hmem
  rw [inner_sub_right, hw_inn, hu₁_eq, ← mul_assoc] at h0; nlinarith

/-- The cone vertex `insert (sphereProj R x) μ` over a boundary facet `μ ∈ boundaryFacets K n`
containing `p(x) = (gauge K.space x)⁻¹ • x` is affinely independent (Section 3, Step 3). -/
theorem coneSimplex_affineIndependent
    {K : SimplicialComplex ℝ (Euc n)} [NeZero n]
    (hK : K.faces.Finite) (hpure : IsPureComplex K n)
    (hconv : Convex ℝ K.space) (hzero : K.space ∈ nhds (0 : Euc n))
    {R : ℝ} {x : Euc n} (hxB : x ∈ Metric.closedBall 0 R) (hxK : x ∉ K.space)
    {μ : Finset (Euc n)} (hμ : μ ∈ boundaryFacets K n)
    (hpμ : (gauge K.space x)⁻¹ • x ∈ convexHull ℝ (μ : Set (Euc n))) :
    AffineIndependent ℝ ((↑) : (insert (sphereProj R x) μ : Finset (Euc n)) → Euc n) := by
  have hnot_span := sphereProj_notMem_affineSpan hK hpure hconv hzero hxB hxK hμ hpμ
  have hind_on : AffineIndepOn ℝ id (μ : Set (Euc n)) := by
    simpa [AffineIndepOn] using
      K.indep (mem_codimOneFaces_iff.mp (mem_boundaryFacets_iff.mp hμ).1).1
  have hins : AffineIndepOn ℝ id (insert (sphereProj R x) (μ : Set (Euc n))) :=
    (hind_on.notMem_affineSpan_iff.mp (by simpa using hnot_span)).1
  rw [← Finset.coe_insert] at hins
  exact hins

/-- For `x ∈ Metric.closedBall 0 R \ K.space` with `p(x) ∈ convexHull ℝ μ`, `x` lies in the
convex hull of the cone simplex `insert (sphereProj R x) μ` (Section 3, Step 3). -/
theorem mem_coneSimplex_of_notMem_space
    {K : SimplicialComplex ℝ (Euc n)}
    (hK : K.faces.Finite) (hconv : Convex ℝ K.space) (hzero : K.space ∈ nhds (0 : Euc n))
    {R : ℝ} (hR : 0 < R) (hball : K.space ⊆ Metric.ball 0 R)
    {x : Euc n} (hxB : x ∈ Metric.closedBall 0 R) (hxK : x ∉ K.space)
    {μ : Finset (Euc n)} (hpμ : (gauge K.space x)⁻¹ • x ∈ convexHull ℝ (μ : Set (Euc n))) :
    x ∈ convexHull ℝ ((insert (sphereProj R x) μ : Finset (Euc n)) : Set (Euc n)) := by
  have hcomb := cone_convexCombination_eq hK hconv hzero hR hball hxB hxK
  have hbounds := extScaleFactor_bounds hK hconv hzero hR hball hxB hxK
  have hp_cone : (gauge K.space x)⁻¹ • x ∈
      convexHull ℝ ((insert (sphereProj R x) μ : Finset (Euc n)) : Set (Euc n)) :=
    convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _)) hpμ
  have hw_cone : sphereProj R x ∈
      convexHull ℝ ((insert (sphereProj R x) μ : Finset (Euc n)) : Set (Euc n)) :=
    subset_convexHull ℝ _ (by simp)
  have hy := (convex_convexHull ℝ _) hp_cone hw_cone hbounds.1
    (sub_nonneg.mpr hbounds.2.le) (by ring)
  rwa [hcomb] at hy

/-- Exact identification of cone-simplex barycentric coordinates
`baryCoordFace (insert (sphereProj R x) μ)` with `extBaryCoord K R x` on `μ`, vanishing outside
`μ`, and assigning `1 - extScaleFactor K R x` to `sphereProj R x` (Section 3). -/
theorem coneSimplex_baryCoordFace_eq_extBaryCoord
    {K : SimplicialComplex ℝ (Euc n)} [NeZero n]
    (hK : K.faces.Finite) (hpure : IsPureComplex K n)
    (hconv : Convex ℝ K.space) (hzero : K.space ∈ nhds (0 : Euc n))
    {R : ℝ} (hR : 0 < R) (hball : K.space ⊆ Metric.ball 0 R)
    {x : Euc n} (hxB : x ∈ Metric.closedBall 0 R) (hxK : x ∉ K.space)
    {μ : Finset (Euc n)} (hμ : μ ∈ boundaryFacets K n)
    (hpμ : (gauge K.space x)⁻¹ • x ∈ convexHull ℝ (μ : Set (Euc n)))
    (hind_cone : AffineIndependent ℝ ((↑) : (insert (sphereProj R x) μ : Finset (Euc n)) → Euc n))
    (hx_cone : x ∈ convexHull ℝ ((insert (sphereProj R x) μ : Finset (Euc n)) : Set (Euc n))) :
    (∀ u ∈ μ,
      baryCoordFace (insert (sphereProj R x) μ) hind_cone hx_cone u = extBaryCoord K R x u) ∧
    (∀ u ∉ μ, extBaryCoord K R x u = 0) ∧
    baryCoordFace (insert (sphereProj R x) μ) hind_cone hx_cone (sphereProj R x) =
      1 - extScaleFactor K R x := by
  classical
  have hμ_face := (mem_codimOneFaces_iff.mp (mem_boundaryFacets_iff.mp hμ).1).1
  have hw_not_mem : sphereProj R x ∉ μ := fun hw ↦
    sphereProj_notMem_affineSpan hK hpure hconv hzero hxB hxK hμ hpμ (subset_affineSpan ℝ _ hw)
  let lam := extScaleFactor K R x
  let w := sphereProj R x
  let c : Euc n → ℝ := fun v ↦
    if v = w then 1 - lam else if v ∈ μ then lam * baryCoordFace μ (K.indep hμ_face) hpμ v else 0
  have hc_on_μ : ∀ v ∈ μ, c v = lam * baryCoordFace μ (K.indep hμ_face) hpμ v := by
    intro v hv
    have hne : v ≠ w := fun h ↦ hw_not_mem (by change v = sphereProj R x at h; rw [← h]; exact hv)
    simp [c, hne, hv]
  have hc_w : c w = 1 - lam := by simp [c]
  have hc1 : ∑ v ∈ insert w μ, c v = 1 := by
    rw [Finset.sum_insert hw_not_mem, hc_w, Finset.sum_congr rfl hc_on_μ, ← Finset.mul_sum,
      sum_baryCoordFace_eq_one (K.indep hμ_face) hpμ, mul_one, sub_add_cancel]
  have hcx : ∑ v ∈ insert w μ, c v • v = x := by
    rw [Finset.sum_insert hw_not_mem, hc_w]
    have hμ_sum : ∑ v ∈ μ, c v • v = lam • ((gauge K.space x)⁻¹ • x) := by
      have hcongr : ∑ v ∈ μ, c v • v =
          ∑ v ∈ μ, lam • (baryCoordFace μ (K.indep hμ_face) hpμ v • v) :=
        Finset.sum_congr rfl fun v hv ↦ by rw [hc_on_μ v hv, smul_smul]
      rw [hcongr, ← Finset.smul_sum, sum_baryCoordFace_smul_eq (K.indep hμ_face) hpμ]
    rw [hμ_sum, add_comm]; exact cone_convexCombination_eq hK hconv hzero hR hball hxB hxK
  have huniq := baryCoordFace_unique hind_cone hx_cone hc1 hcx
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_, ?_⟩
  · rw [← huniq u (Finset.mem_insert_of_mem hu), hc_on_μ u hu,
      extBaryCoord_eq_of_notMem_space K R hxK, Pi.smul_apply, smul_eq_mul,
      baryCoordComplex_eq_baryCoordFace hμ_face hpμ]
  · rw [extBaryCoord_eq_of_notMem_space K R hxK, Pi.smul_apply, smul_eq_mul,
      baryCoordComplex_eq_baryCoordFace hμ_face hpμ,
      baryCoordFace_eq_zero_of_notMem (K.indep hμ_face) hpμ hu, mul_zero]
  · rw [← huniq w (Finset.mem_insert_self w μ), hc_w]

private lemma exists_nhds_halfspace_subset_convexHull
    {K : SimplicialComplex ℝ (Euc n)} [NeZero n]
    {F T : Finset (Euc n)} (hF : F ∈ codimOneFaces K n) (hT : T ∈ cofaces K n F)
    {q : Euc n} (hq : q ∈ intrinsicInterior ℝ (convexHull ℝ (F : Set (Euc n)))) :
    ∃ U ∈ nhds q, ∀ z ∈ U,
      inner ℝ (finsetFacetNormal T (oppositeVertex T F))
        (z - q) ≤ 0 →
      z ∈ convexHull ℝ (T : Set (Euc n)) := by
  have ⟨hF_face, hF_card⟩ := mem_codimOneFaces_iff.mp hF
  have ⟨hT_top, hFT⟩ := mem_cofaces_iff.mp hT
  have ⟨hT_face, hT_card⟩ := mem_topSimplices_iff.mp hT_top
  obtain ⟨s, hs⟩ :=
    exists_simplex_of_affineIndependent_of_card_eq (K.indep hT_face) hT_card
  let b : AffineBasis (Fin (n + 1)) ℝ (Euc n) :=
    ⟨s.points, s.independent, s.affineSpan_eq_top finrank_euclideanSpace_fin⟩
  let u₀ := oppositeVertex T F
  obtain ⟨i₀, -, hi₀⟩ := Finset.mem_image.mp (by
    rw [hs]; exact oppositeVertex_mem hFT hT_card hF_card)
  have hb_mem_F : ∀ j ≠ i₀, b j ∈ F := fun j hj ↦ by
    rw [← erase_oppositeVertex_eq hFT hT_card hF_card]
    refine Finset.mem_erase.mpr
      ⟨fun heq ↦ hj (s.independent.injective (heq.trans hi₀.symm)), ?_⟩
    rw [← hs]; exact Finset.mem_image_of_mem s.points (Finset.mem_univ j)
  have hq_hull : q ∈ convexHull ℝ (F : Set (Euc n)) := intrinsicInterior_subset hq
  have hw0 := (baryCoordFace_pos_iff_mem_intrinsicInterior (K.indep hF_face) hq_hull).mp hq
  have hF_img : (Finset.univ.erase i₀).image b = F := by
    ext v; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨fun ⟨j, hj, h⟩ ↦ h ▸ hb_mem_F j hj, fun hv ↦ ?_⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (by rw [hs]; exact hFT hv)
    refine ⟨j, fun hji ↦ oppositeVertex_notMem hFT hT_card hF_card ?_, rfl⟩
    change s.points j ∈ F at hv; rwa [hji, hi₀] at hv
  let w' : Fin (n + 1) → ℝ := fun j ↦
    if j = i₀ then 0 else baryCoordFace F (K.indep hF_face) hq_hull (b j)
  have hw'_sum : ∑ j, w' j = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), show w' i₀ = 0 from by simp [w'], zero_add]
    have hrest : ∑ j ∈ Finset.univ.erase i₀, w' j =
        ∑ v ∈ (Finset.univ.erase i₀).image b, baryCoordFace F (K.indep hF_face) hq_hull v := by
      rw [Finset.sum_image (fun a _ c _ hac ↦ b.ind.injective hac)]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [w', Finset.ne_of_mem_erase hj]
    rw [hF_img] at hrest; rw [hrest, sum_baryCoordFace_eq_one (K.indep hF_face) hq_hull]
  have hw'_comb : Finset.univ.affineCombination ℝ (⇑b) w' = q := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw'_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      show w' i₀ • b i₀ = 0 from by simp [w'], zero_add]
    have hrest : ∑ j ∈ Finset.univ.erase i₀, w' j • b j =
        ∑ v ∈ (Finset.univ.erase i₀).image b, baryCoordFace F (K.indep hF_face) hq_hull v • v := by
      rw [Finset.sum_image (fun a _ c _ hac ↦ b.ind.injective hac)]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [w', Finset.ne_of_mem_erase hj]
    rw [hF_img] at hrest; rw [hrest, sum_baryCoordFace_smul_eq (K.indep hF_face) hq_hull]
  let U : Set (Euc n) := ⋂ j ∈ Finset.univ.erase i₀, {z | 0 < b.coord j z}
  have hU_open : IsOpen U := isOpen_biInter_finset fun j _ ↦
    isOpen_lt continuous_const (AffineMap.continuous_of_finiteDimensional (b.coord j))
  have hU_mem : q ∈ U := mem_biInter fun j hj ↦ by
    have hne := Finset.ne_of_mem_erase hj
    have hev := b.coord_apply_combination_of_mem (Finset.mem_univ j) hw'_sum
    rw [hw'_comb] at hev; simp only [Set.mem_ofPred_eq, hev, w', hne, ↓reduceIte]
    exact hw0 (b j) (hb_mem_F j hne)
  refine ⟨U, hU_open.mem_nhds hU_mem, fun z hzU hz_le ↦ ?_⟩
  let N := finsetFacetNormal T u₀
  have hq_aff : q ∈ affineSpan ℝ (F : Set (Euc n)) := convexHull_subset_affineSpan _ hq_hull
  have hN_neg := inner_finsetFacetNormal_oppositeVertex_sub_lt_zero hF hT hq_aff
  have hz_sub : z - q = ∑ j, b.coord j z • (b j - q) := by
    have h1 := b.sum_coord_apply_eq_one z; have hc := b.linear_combination_coord_eq_self z
    simp_rw [smul_sub, Finset.sum_sub_distrib, hc, ← Finset.sum_smul, h1, one_smul]
  have hz_inn : inner ℝ N (z - q) = b.coord i₀ z * inner ℝ N (u₀ - q) := by
    rw [hz_sub, inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hrest : ∑ j ∈ Finset.univ.erase i₀, inner ℝ N (b.coord j z • (b j - q)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [real_inner_smul_right, (mem_affineSpan_iff_inner_finsetFacetNormal_eq_zero hF hT
          hq_aff).mp (subset_affineSpan ℝ _ (hb_mem_F j (Finset.ne_of_mem_erase hj))), mul_zero]
    rw [hrest, add_zero, real_inner_smul_right, show b i₀ = u₀ from hi₀]
  have hi₀_nonneg : 0 ≤ b.coord i₀ z := by nlinarith [hz_le, hz_inn, hN_neg]
  have hcoord_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))), 0 ≤ b.coord j z := fun j _ ↦ by
    by_cases hj : j = i₀
    · exact hj ▸ hi₀_nonneg
    · exact (Set.mem_iInter₂.mp hzU j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)).le
  have hz_comb := affineCombination_mem_convexHull (R := ℝ) (v := ⇑b) hcoord_nonneg
    (b.sum_coord_apply_eq_one z)
  rw [b.affineCombination_coord_eq_self z] at hz_comb
  have hrange : Set.range (⇑b) = (T : Set (Euc n)) := by
    rw [← hs, Finset.coe_image, Finset.coe_univ, Set.image_univ]; rfl
  rwa [← hrange]

private lemma mem_interior_of_mem_intrinsicInterior_of_two_cofaces
    {K : SimplicialComplex ℝ (Euc n)} [NeZero n]
    {F T₁ T₂ : Finset (Euc n)} (hF : F ∈ codimOneFaces K n)
    (hT₁ : T₁ ∈ cofaces K n F) (hT₂ : T₂ ∈ cofaces K n F) (hne : T₁ ≠ T₂)
    {q : Euc n} (hq : q ∈ intrinsicInterior ℝ (convexHull ℝ (F : Set (Euc n)))) :
    q ∈ interior K.space := by
  have hT₁_face := (mem_topSimplices_iff.mp (mem_cofaces_iff.mp hT₁).1).1
  have hT₂_face := (mem_topSimplices_iff.mp (mem_cofaces_iff.mp hT₂).1).1
  obtain ⟨U₁, hU₁, hsub₁⟩ := exists_nhds_halfspace_subset_convexHull hF hT₁ hq
  obtain ⟨U₂, hU₂, hsub₂⟩ := exists_nhds_halfspace_subset_convexHull hF hT₂ hq
  have hN₂ : finsetFacetNormal T₂ (oppositeVertex T₂ F) =
      -finsetFacetNormal T₁ (oppositeVertex T₁ F) :=
    eq_neg_of_add_eq_zero_right (finsetFacetNormal_add_eq_zero_of_cofaces hF hT₁ hT₂ hne)
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (Filter.inter_mem hU₁ hU₂) ?_)
  rintro z ⟨hz₁, hz₂⟩
  rcases le_total
      (inner ℝ (finsetFacetNormal T₁ (oppositeVertex T₁ F))
        (z - q)) 0
    with hle | hge
  · exact K.convexHull_subset_space hT₁_face (hsub₁ z hz₁ hle)
  · have hle₂ : inner ℝ
        (finsetFacetNormal T₂ (oppositeVertex T₂ F))
        (z - q) ≤ 0 := by rw [hN₂, inner_neg_left, neg_nonpos]; exact hge
    exact K.convexHull_subset_space hT₂_face (hsub₂ z hz₂ hle₂)

/-- Every point `p ∈ frontier K.space` of a finite convex pure `n`-dimensional simplicial complex
`K` (`n ≥ 1`) with `0 ∈ interior K.space` lies in `convexHull ℝ μ` for some boundary facet
`μ ∈ boundaryFacets K n` (Section 3, Step 3). -/
theorem exists_boundaryFacet_mem_convexHull_of_mem_frontier
    {K : SimplicialComplex ℝ (Euc n)} [NeZero n]
    (hK : K.faces.Finite) (hpure : IsPureComplex K n)
    (hconv : Convex ℝ K.space) (hzero : K.space ∈ nhds (0 : Euc n))
    {p : Euc n} (hp : p ∈ frontier K.space) :
    ∃ μ ∈ boundaryFacets K n, p ∈ convexHull ℝ (μ : Set (Euc n)) := by
  classical
  by_contra hnot; push Not at hnot
  let B : Set (Euc n) := ⋃ μ ∈ boundaryFacets K n, convexHull ℝ (μ : Set (Euc n))
  have hB_closed : IsClosed B :=
    (hK.subset fun _ h ↦ (mem_codimOneFaces_iff.mp (mem_boundaryFacets_iff.mp h).1).1)
      |>.isClosed_biUnion fun μ _ ↦ (μ.finite_toSet.isCompact_convexHull ℝ).isClosed
  obtain ⟨r, hr_pos, hr_ball⟩ :=
    Metric.mem_nhds_iff.mp (hB_closed.isOpen_compl.mem_nhds (by simpa [B] using hnot))
  have hcl_int : p ∈ closure (interior K.space) := by
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior
      ⟨0, mem_interior_iff_mem_nhds.mpr hzero⟩]; exact hp.1
  obtain ⟨y_in, hy_in_int, hy_in_ball⟩ :=
    Metric.mem_closure_iff.mp hcl_int (r / 2) (half_pos hr_pos)
  rw [dist_comm] at hy_in_ball
  let lowFaces : Set (Finset (Euc n)) := {F ∈ K.faces | F.card < n}
  have hlow_fin : lowFaces.Finite := hK.subset fun _ h ↦ h.1
  let : Countable lowFaces := hlow_fin.countable
  let A : lowFaces → AffineSubspace ℝ (Euc n) :=
    fun F ↦ affineSpan ℝ (insert y_in (F.1 : Set (Euc n)))
  have hA_ne_top : ∀ F : lowFaces, A F ≠ ⊤ := by
    rintro ⟨F, hF, hF_card⟩ htop
    have hne : F.Nonempty := K.nonempty_of_mem_faces hF
    have hcard_eq : Fintype.card F = (F.card - 1) + 1 := by
      rw [Fintype.card_coe]; have := hne.card_pos; omega
    have hrank_F : Module.finrank ℝ (vectorSpan ℝ (F : Set (Euc n))) = F.card - 1 := by
      rw [show (F : Set (Euc n)) = Set.range ((↑) : F → Euc n) from Subtype.range_coe.symm]
      exact (K.indep hF).finrank_vectorSpan hcard_eq
    have hrank_A : Module.finrank ℝ (A ⟨F, hF, hF_card⟩).direction ≤ F.card := by
      dsimp only [A]; rw [direction_affineSpan]
      have hle := finrank_vectorSpan_insert_le_set (k := ℝ) (F : Set (Euc n)) y_in
      rw [hrank_F] at hle; have := hne.card_pos; omega
    have htop_dir : (A ⟨F, hF, hF_card⟩).direction = ⊤ := by
      rw [htop, AffineSubspace.direction_top]
    rw [htop_dir, finrank_top, finrank_euclideanSpace_fin] at hrank_A; omega
  have hU_out_ne : (Metric.ball p (r / 2) \ K.space).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hp.2 (mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (Metric.ball_mem_nhds p (half_pos hr_pos)) fun z hz ↦ by
        by_contra hzK; exact Set.eq_empty_iff_forall_notMem.mp hemp z ⟨hz, hzK⟩))
  obtain ⟨y_out, ⟨hy_out_ball, hy_out_K⟩, hy_out_avoid⟩ :=
    AffineSubspace.exists_mem_open_genericLocus A hA_ne_top
      (Metric.isOpen_ball.sdiff (isClosed_space_of_finite hK)) hU_out_ne
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | AffineMap.lineMap y_in y_out t ∈ K.space}
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter ((isClosed_space_of_finite hK).preimage (by fun_prop))
  have hS_bdd : BddAbove S := ⟨1, fun _ (ht : _ ∈ S) ↦ ht.1.2⟩
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, by simpa using interior_subset hy_in_int⟩
  let tstar : ℝ := sSup S
  have htstar_mem : tstar ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ hS_bdd
  have hstep : ∀ t₀ ∈ Ico (0 : ℝ) 1, AffineMap.lineMap y_in y_out t₀ ∈ interior K.space →
      ∃ t₁, t₀ < t₁ ∧ t₁ ∈ S := by
    intro t₀ ht₀ ht₀_int
    have hcont : Continuous (AffineMap.lineMap y_in y_out : ℝ → Euc n) := by fun_prop
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp
      (hcont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds ht₀_int))
    let t₁ := min 1 (t₀ + min ((1 - t₀) / 2) (δ / 2))
    have ht₁_gt : t₀ < t₁ := lt_min ht₀.2
      (lt_add_of_pos_right _ (lt_min (half_pos (sub_pos.mpr ht₀.2)) (half_pos hδ_pos)))
    have ht₁_ball : t₁ ∈ Metric.ball t₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht₁_gt)]
      linarith [min_le_right 1 (t₀ + min ((1 - t₀) / 2) (δ / 2)),
        min_le_right ((1 - t₀) / 2) (δ / 2), half_lt_self hδ_pos]
    exact ⟨t₁, ht₁_gt, ⟨ht₀.1.trans ht₁_gt.le, min_le_left _ _⟩,
      interior_subset (hδ_sub ht₁_ball)⟩
  have htstar_pos : 0 < tstar := by
    have h0_int : AffineMap.lineMap y_in y_out (0 : ℝ) ∈ interior K.space := by
      simpa only [AffineMap.lineMap_apply_zero] using hy_in_int
    obtain ⟨t₁, ht₁_gt, ht₁_S⟩ := hstep 0 ⟨le_rfl, zero_lt_one⟩ h0_int
    exact ht₁_gt.trans_le (le_csSup hS_bdd ht₁_S)
  have htstar_lt1 : tstar < 1 := lt_of_le_of_ne htstar_mem.1.2 fun h1 ↦
    hy_out_K (by simpa [h1] using htstar_mem.2)
  let q : Euc n := AffineMap.lineMap y_in y_out tstar
  have hq_not_int : q ∉ interior K.space := by
    intro hq_int
    obtain ⟨t₂, ht₂_gt, ht₂_S⟩ := hstep tstar ⟨htstar_pos.le, htstar_lt1⟩ hq_int
    linarith [le_csSup hS_bdd ht₂_S]
  have hq_ball : q ∈ Metric.ball p r := Metric.ball_subset_ball (half_le_self hr_pos.le)
    ((convex_ball p (r / 2)).lineMap_mem (by simpa [Metric.mem_ball] using hy_in_ball)
      hy_out_ball htstar_mem.1)
  obtain ⟨F, ⟨hF, hqF⟩, -⟩ := K.existsUnique_mem_intrinsicInterior htstar_mem.2
  have hF_ge : n ≤ F.card := by
    by_contra hlt; push Not at hlt
    have hy_out_eq : y_out = AffineMap.lineMap y_in q tstar⁻¹ := by
      ext i; simp only [q, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]; field_simp [htstar_pos.ne']; ring
    exact hy_out_avoid ⟨F, hF, hlt⟩ (hy_out_eq ▸ AffineMap.lineMap_mem tstar⁻¹
      (subset_affineSpan ℝ _ (Set.mem_insert _ _))
      (affineSpan_mono ℝ (Set.subset_insert y_in _)
        (convexHull_subset_affineSpan _ (intrinsicInterior_subset hqF))))
  have hF_le : F.card ≤ n + 1 := hpure.card_le hF
  have hF_ne_top : F.card ≠ n + 1 := by
    intro htop
    obtain ⟨s, hs⟩ :=
      exists_simplex_of_affineIndependent_of_card_eq (K.indep hF) htop
    have hspan_hull : affineSpan ℝ (convexHull ℝ (F : Set (Euc n))) = ⊤ := by
      rw [affineSpan_convexHull, ← hs, Finset.coe_image, Finset.coe_univ, Set.image_univ]
      exact s.affineSpan_eq_top finrank_euclideanSpace_fin
    exact hq_not_int (interior_mono (K.convexHull_subset_space hF) (mem_interior_iff_mem_nhds.mpr
      (Filter.Eventually.mono (TauCeti.mem_intrinsicInterior_iff_eventually.mp hqF).2
        fun z hz ↦ hz (hspan_hull ▸ AffineSubspace.mem_top ℝ (Euc n) z))))
  have hF_codim : F ∈ codimOneFaces K n := mem_codimOneFaces_iff.mpr ⟨hF, by omega⟩
  obtain ⟨T₁, hT₁, hFT₁, hT₁_card⟩ := hpure.exists_coface hF
  have hT₁_cof : T₁ ∈ cofaces K n F :=
    mem_cofaces_iff.mpr ⟨mem_topSimplices_iff.mpr ⟨hT₁, hT₁_card⟩, hFT₁⟩
  obtain ⟨T₂, hT₂_cof, hne₁₂⟩ : ∃ T₂ ∈ cofaces K n F, T₁ ≠ T₂ := by
    by_contra hnone; push Not at hnone
    exact hr_ball hq_ball (mem_biUnion (mem_boundaryFacets_iff_exists_singleton.mpr
      ⟨hF_codim, T₁, Set.eq_singleton_iff_unique_mem.mpr ⟨hT₁_cof, fun T hT ↦ (hnone T hT).symm⟩⟩)
      (intrinsicInterior_subset hqF))
  exact hq_not_int
    (mem_interior_of_mem_intrinsicInterior_of_two_cofaces hF_codim hT₁_cof hT₂_cof hne₁₂ hqF)

/-- Full existential bridge for Section 3 (`main.tex:319-351`): for every point
`x ∈ Metric.closedBall 0 R \ K.space`, there exists a visible boundary facet
`μ ∈ visibleBoundaryFacets K x` containing `p(x) = (gauge K.space x)⁻¹ • x` whose cone simplex
`insert (sphereProj R x) μ` is affinely independent, contains `x` in its convex hull, and has
barycentric coordinates agreeing with `extBaryCoord K R x` on `μ` and `1 - extScaleFactor K R x`
at `sphereProj R x`. -/
theorem exists_visibleBoundaryFacet_coneSimplex
    {K : SimplicialComplex ℝ (Euc n)} [NeZero n]
    (hK : K.faces.Finite) (hpure : IsPureComplex K n)
    (hconv : Convex ℝ K.space) (hzero : K.space ∈ nhds (0 : Euc n))
    {R : ℝ} (hR : 0 < R) (hball : K.space ⊆ Metric.ball 0 R)
    {x : Euc n} (hxB : x ∈ Metric.closedBall 0 R) (hxK : x ∉ K.space) :
    ∃ μ ∈ visibleBoundaryFacets K x,
      (gauge K.space x)⁻¹ • x ∈ convexHull ℝ (μ : Set (Euc n)) ∧
      ∃ (hind : AffineIndependent ℝ ((↑) : (insert (sphereProj R x) μ : Finset (Euc n)) → Euc n))
        (hx : x ∈ convexHull ℝ ((insert (sphereProj R x) μ : Finset (Euc n)) : Set (Euc n))),
        (∀ u ∈ μ,
          baryCoordFace (insert (sphereProj R x) μ) hind hx u = extBaryCoord K R x u) ∧
        (∀ u ∉ μ, extBaryCoord K R x u = 0) ∧
        baryCoordFace (insert (sphereProj R x) μ) hind hx (sphereProj R x) =
          1 - extScaleFactor K R x := by
  obtain ⟨μ, hμ, hpμ⟩ := exists_boundaryFacet_mem_convexHull_of_mem_frontier hK hpure hconv hzero
    (radialBoundary_mem_frontier hK hconv hzero hxK)
  have hvis := mem_visibleBoundaryFacets_of_mem_convexHull hK hpure hconv hzero hxK hμ hpμ
  have hind := coneSimplex_affineIndependent hK hpure hconv hzero hxB hxK hμ hpμ
  have hx := mem_coneSimplex_of_notMem_space hK hconv hzero hR hball hxB hxK hpμ
  exact ⟨μ, hvis, hpμ, hind, hx,
    coneSimplex_baryCoordFace_eq_extBaryCoord hK hpure hconv hzero hR hball hxB hxK hμ hpμ hind hx⟩

end ConeBridge

end Papers.arxiv_2306_00010
