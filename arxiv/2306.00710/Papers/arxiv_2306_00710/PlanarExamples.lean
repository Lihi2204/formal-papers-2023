module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fabio V. Difonzo, "Set-Valued Analysis of
Generalized Barycentric Coordinates and Their Geometric Properties", arXiv:2306.00710 (v2),
https://arxiv.org/abs/2306.00710. Original paper copyright (c) 2023 Fabio V. Difonzo, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2306_00710.PolytopeStructure

import PaperLib.Geometry.Convex.MinkowskiCaratheodory
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Simplicial Smoothness and Planar Polytope Examples

Formalizes Section 3 (lines 254–295 and 310–311) of Fabio V. Difonzo, *Set-Valued Analysis of
Generalized Barycentric Coordinates and Their Geometric Properties* (`arXiv:2306.00710v2`): global
affinity, $C^\infty$ smoothness, and shared-face agreement of
`Papers.arxiv_2306_00710.simplicialCoords`;
codimension-one nullspace interval bounds $[a, b]$ and planar quadrilaterals
with the interior-diagonal witness `Papers.arxiv_2306_00710.diagQuadMatrix`; and planar pentagon
triangular blending.

## Main declarations

- `Papers.arxiv_2306_00710.exists_affineMap_simplicialCoords`,
  `Papers.arxiv_2306_00710.contDiff_simplicialCoords`,
  `Papers.arxiv_2306_00710.continuous_simplicialCoords`,
  `Papers.arxiv_2306_00710.contDiff_cyclicSimplicialCoords`,
  `Papers.arxiv_2306_00710.simplicialCoords_eq_of_mem_convexHull_inter`,
  `Papers.arxiv_2306_00710.simplicialCoords_unitSquareMatrix_three_eq_one_center`.
- `Papers.arxiv_2306_00710.posNullIdx`, `Papers.arxiv_2306_00710.negNullIdx`,
  `Papers.arxiv_2306_00710.posNullIdx_nonempty`, `Papers.arxiv_2306_00710.negNullIdx_nonempty`,
  `Papers.arxiv_2306_00710.lowerNullBound`, `Papers.arxiv_2306_00710.upperNullBound`,
  `Papers.arxiv_2306_00710.lowerNullBound_nonpos`,
  `Papers.arxiv_2306_00710.upperNullBound_nonneg`,
  `Papers.arxiv_2306_00710.mem_reducedGbcSet_fin_one_iff`,
  `Papers.arxiv_2306_00710.gbcSet_eq_convexHull_nullBound_endpoints`,
  `Papers.arxiv_2306_00710.nullMatrix_apply_ne_zero_of_affineIndependent_compl`,
  `Papers.arxiv_2306_00710.lowerNullBound_eq_zero_or_upperNullBound_eq_zero_simplicialCoords`,
  `Papers.arxiv_2306_00710.gbcSet_eq_convexHull_of_finrank_ker_eq_one_of_extremePoints_ne`,
  `Papers.arxiv_2306_00710.gbcSet_quad_eq_convexHull_of_ne`,
  `Papers.arxiv_2306_00710.gbcSet_quad_eq_convexHull_of_notMem_convexHull`,
  `Papers.arxiv_2306_00710.gbcSet_quad_eq_convexHull_of_edge_subset_frontier`,
  `Papers.arxiv_2306_00710.gbcSet_unitSquareMatrix_eq_convexHull`,
  `Papers.arxiv_2306_00710.diagQuadMatrix`,
  `Papers.arxiv_2306_00710.vertexPolytope_diagQuadMatrix`,
  `Papers.arxiv_2306_00710.gbcSet_diagQuadMatrix_center_ne_convexHull`.
- `Papers.arxiv_2306_00710.pos_pentagon_simplicialCoords_of_notMem_affineSpan`,
  `Papers.arxiv_2306_00710.span_ker_and_independent_pentagon_simplicialCoords`,
  `Papers.arxiv_2306_00710.existsUnique_pentagon_blending_coeffs`,
  `Papers.arxiv_2306_00710.gbcSet_pentagon_eq_convexHull_three_triangles`,
  `Papers.arxiv_2306_00710.pentagonMatrix_vertex_zero_collapse`,
  `Papers.arxiv_2306_00710.pentagonNearEdgePoint`,
  `Papers.arxiv_2306_00710.gbcSet_pentagonMatrix_pentagonNearEdgePoint`.

## Source correspondence

Source: `setValuedAnalysisBC_3.tex` (`arXiv:2306.00710v2`,
Section 3, lines 254–295 and 310–311).

- `\label{ex:quadR2}` (lines 254–271): `Papers.arxiv_2306_00710.posNullIdx`,
  `Papers.arxiv_2306_00710.negNullIdx`,
  `Papers.arxiv_2306_00710.lowerNullBound`, `Papers.arxiv_2306_00710.upperNullBound`,
  `Papers.arxiv_2306_00710.mem_reducedGbcSet_fin_one_iff`,
  `Papers.arxiv_2306_00710.gbcSet_eq_convexHull_nullBound_endpoints`,
  `Papers.arxiv_2306_00710.lowerNullBound_eq_zero_or_upperNullBound_eq_zero_simplicialCoords`,
  `Papers.arxiv_2306_00710.gbcSet_quad_eq_convexHull_of_ne`,
  `Papers.arxiv_2306_00710.gbcSet_quad_eq_convexHull_of_edge_subset_frontier`,
  `Papers.arxiv_2306_00710.gbcSet_unitSquareMatrix_eq_convexHull`,
  `Papers.arxiv_2306_00710.diagQuadMatrix`,
  `Papers.arxiv_2306_00710.gbcSet_diagQuadMatrix_center_ne_convexHull`.
- `\label{ex:pentaR2}` (lines 273–295):
  `Papers.arxiv_2306_00710.span_ker_and_independent_pentagon_simplicialCoords`,
  `Papers.arxiv_2306_00710.existsUnique_pentagon_blending_coeffs`,
  `Papers.arxiv_2306_00710.gbcSet_pentagon_eq_convexHull_three_triangles`,
  `Papers.arxiv_2306_00710.pentagonMatrix_vertex_zero_collapse`,
  `Papers.arxiv_2306_00710.pentagonNearEdgePoint`,
  `Papers.arxiv_2306_00710.gbcSet_pentagonMatrix_pentagonNearEdgePoint`.
- Section 3, lines 310–311: `Papers.arxiv_2306_00710.exists_affineMap_simplicialCoords`,
  `Papers.arxiv_2306_00710.contDiff_simplicialCoords`,
  `Papers.arxiv_2306_00710.continuous_simplicialCoords`,
  `Papers.arxiv_2306_00710.contDiff_cyclicSimplicialCoords`,
  `Papers.arxiv_2306_00710.simplicialCoords_eq_of_mem_convexHull_inter`,
  `Papers.arxiv_2306_00710.simplicialCoords_unitSquareMatrix_three_eq_one_center`.

## Formalization Notes

- **Example 3.5 (`\label{ex:quadR2}`, lines 259–270, `arXiv:2306.00710v2`)**: Holds unconditionally
  when $[v_1, v_2]$ is a boundary edge
  (`Papers.arxiv_2306_00710.gbcSet_quad_eq_convexHull_of_edge_subset_frontier`)
  or when $p \notin \mathrm{conv}\{v_1, v_2\}$, whereas if $[v_1, v_2]$ is an interior diagonal
  then $\tau^3(p) = \tau^4(p)$ on the open diagonal while $\dim \Lambda(p) = 1$
  (`Papers.arxiv_2306_00710.gbcSet_diagQuadMatrix_center_ne_convexHull`).
- **Example 3.6 (`\label{ex:pentaR2}`, lines 280–295, `arXiv:2306.00710v2`)**: Line 280 writes
  $\mathcal{P}_{124}, \mathcal{P}_{125}$ for $\mathcal{T}_{124}, \mathcal{T}_{125}$, line 294 writes
  $\tau_{234}, \tau_{345}$ for $\tau_{124}, \tau_{125}$, and index-$3$ nonnegativity yields
  $c + \bar{c} \le 1$ (`Papers.arxiv_2306_00710.existsUnique_pentagon_blending_coeffs`); linear
  independence requires
  $p \notin \mathrm{aff}\{v_1, v_2\}$
  (`Papers.arxiv_2306_00710.pentagonMatrix_vertex_zero_collapse`).
-/

public section

open Function Matrix Set Finset
open scoped Affine BigOperators

namespace Papers.arxiv_2306_00710

open Convex

/-! ### 1. Affinity, smoothness, and shared-face agreement of simplicial coordinates -/

section SimplicialSmoothness

variable {d n : ℕ} {V : Matrix (Fin d) (Fin n) ℝ}

/-- When `d < n`, `Z.card = n - d - 1`, and `{Vᵀ j : j ∉ Z}` is affinely independent,
`simplicialCoords V Z` is globally an affine map. -/
theorem exists_affineMap_simplicialCoords {Z : Finset (Fin n)} (hnd : d < n)
    (hZ : Z.card = n - d - 1)
    (haff : AffineIndependent ℝ (fun j : {j : Fin n // j ∉ Z} ↦ V.transpose j.1)) :
    ∃ A : (Fin d → ℝ) →ᵃ[ℝ] (Fin n → ℝ), ∀ p, simplicialCoords V Z p = A p := by
  have hbij := (bijective_simplicialSquareMatrix_iff_affineIndependent_compl hnd hZ).mpr haff
  let e := LinearEquiv.ofBijective (simplicialSquareMatrix V Z).mulVecLin hbij
  let rhsLin : (Fin d → ℝ) →ₗ[ℝ] ((Fin d ⊕ Unit) ⊕ Z → ℝ) :=
    { toFun := fun p r ↦ match r with | Sum.inl (Sum.inl k) => p k | _ => 0
      map_add' := fun p q ↦ by ext r; rcases r with (k | _) | _ <;> simp
      map_smul' := fun c p ↦ by ext r; rcases r with (k | _) | _ <;> simp }
  let rhsConst : (Fin d ⊕ Unit) ⊕ Z → ℝ := fun r ↦ match r with
    | Sum.inl (Sum.inr _) => 1 | _ => 0
  let rhsAff := AffineMap.const ℝ (Fin d → ℝ) rhsConst + rhsLin.toAffineMap
  refine ⟨e.symm.toLinearMap.toAffineMap.comp rhsAff, fun p ↦ ?_⟩
  have hrhs : rhsAff p = Sum.elim (gbcRhs p) 0 := by
    ext r; rcases r with (k | u) | z <;> simp [rhsAff, rhsConst, rhsLin]
  have hmul : simplicialSquareMatrix V Z *ᵥ (e.symm (rhsAff p)) = Sum.elim (gbcRhs p) 0 := by
    change e (e.symm (rhsAff p)) = Sum.elim (gbcRhs p) 0; rw [e.apply_symm_apply, hrhs]
  exact (eq_simplicialCoords_of_isSimplicialSol hnd hZ haff
    ((simplicialSquareMatrix_mulVec_eq_iff V Z p _).mp hmul)).symm

/-- When `d < n`, `Z.card = n - d - 1`, and `{Vᵀ j : j ∉ Z}` is affinely independent,
`simplicialCoords V Z` is smooth (`C^∞`) on `Fin d → ℝ`. -/
theorem contDiff_simplicialCoords {Z : Finset (Fin n)} (hnd : d < n) (hZ : Z.card = n - d - 1)
    (haff : AffineIndependent ℝ (fun j : {j : Fin n // j ∉ Z} ↦ V.transpose j.1)) :
    ContDiff ℝ ⊤ (simplicialCoords V Z) := by
  obtain ⟨A, hA⟩ := exists_affineMap_simplicialCoords hnd hZ haff
  have heq : simplicialCoords V Z = fun p ↦ A.linear.toContinuousLinearMap p + A 0 := by
    ext p i; rw [hA p]
    have hsub : A p -ᵥ A 0 = A.linear (p -ᵥ 0) := (A.linear_apply_vsub p 0).symm
    simp only [vsub_eq_sub, sub_zero] at hsub; change A p i = A.linear p i + A 0 i
    have hi := congr_fun hsub i; simp only [Pi.sub_apply] at hi; linarith
  have hlin : ContDiff ℝ ⊤ ⇑A.linear.toContinuousLinearMap :=
    A.linear.toContinuousLinearMap.contDiff
  rw [heq]; exact hlin.add contDiff_const

/-- When `d < n`, `Z.card = n - d - 1`, and `{Vᵀ j : j ∉ Z}` is affinely independent,
`simplicialCoords V Z` is continuous on `Fin d → ℝ`. -/
theorem continuous_simplicialCoords {Z : Finset (Fin n)} (hnd : d < n) (hZ : Z.card = n - d - 1)
    (haff : AffineIndependent ℝ (fun j : {j : Fin n // j ∉ Z} ↦ V.transpose j.1)) :
    Continuous (simplicialCoords V Z) := (contDiff_simplicialCoords hnd hZ haff).continuous

/-- When `d < n` and `{Vᵀ j : j ∉ cyclicZeroSet n d i}` is affinely independent,
`cyclicSimplicialCoords V i` is smooth (`C^∞`) on `Fin d → ℝ`. -/
theorem contDiff_cyclicSimplicialCoords (hnd : d < n) (i : Fin n)
    (haff : AffineIndependent ℝ
      (fun j : {j : Fin n // j ∉ cyclicZeroSet n d i} ↦ V.transpose j.1)) :
    ContDiff ℝ ⊤ (cyclicSimplicialCoords V i) :=
  contDiff_simplicialCoords hnd (card_cyclicZeroSet hnd i) haff

/-- Two affinely independent simplicial coordinate maps `simplicialCoords V Z₁` and
`simplicialCoords V Z₂` (`d < n`, `Z₁.card = Z₂.card = n - d - 1`) agree on the shared face
`convexHull ℝ (Vᵀ '' (Z₁ᶜ ∩ Z₂ᶜ))`. -/
theorem simplicialCoords_eq_of_mem_convexHull_inter {Z₁ Z₂ : Finset (Fin n)} {p : Fin d → ℝ}
    (hnd : d < n) (hZ₁ : Z₁.card = n - d - 1) (hZ₂ : Z₂.card = n - d - 1)
    (haff₁ : AffineIndependent ℝ (fun j : {j : Fin n // j ∉ Z₁} ↦ V.transpose j.1))
    (haff₂ : AffineIndependent ℝ (fun j : {j : Fin n // j ∉ Z₂} ↦ V.transpose j.1))
    (hp : p ∈ convexHull ℝ (V.transpose '' (((Z₁ᶜ ∩ Z₂ᶜ : Finset (Fin n)) : Set (Fin n))))) :
    simplicialCoords V Z₁ p = simplicialCoords V Z₂ p := by
  classical
  let S : Finset (Fin n) := Z₁ᶜ ∩ Z₂ᶜ
  have himg : V.transpose '' (S : Set (Fin n)) = Set.range (fun j : S ↦ V.transpose j.1) := by
    ext q; exact ⟨fun ⟨j, hj, hq⟩ ↦ ⟨⟨j, hj⟩, hq⟩, fun ⟨⟨j, hj⟩, hq⟩ ↦ ⟨j, hj, hq⟩⟩
  rw [himg, convexHull_range_eq_exists_affineCombination] at hp
  rcases hp with ⟨s, u, -, hu_sum, rfl⟩
  let σ : Fin n → ℝ := fun j ↦ if hj : j ∈ S then (if ⟨j, hj⟩ ∈ s then u ⟨j, hj⟩ else 0) else 0
  have hσ_out : ∀ j ∉ S, σ j = 0 := fun j hj ↦ by simp [σ, hj]
  have hσ_coe : ∀ x : S, σ x.1 = if x ∈ s then u x else 0 := fun ⟨j, hj⟩ ↦ by simp [σ, hj]
  have hsum_eq : ∀ {M : Type} [AddCommMonoid M] (g : Fin n → M),
      (∀ j ∉ S, g j = 0) → ∑ j : Fin n, g j = ∑ x : S, g x.1 := fun g hg ↦ by
    rw [← Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ hg j hj, ← Finset.sum_coe_sort S]
  have hσ_sum : ∑ j : Fin n, σ j = 1 := by
    rw [hsum_eq σ hσ_out]; simp_rw [hσ_coe]; rw [Finset.sum_ite_mem, Finset.univ_inter, hu_sum]
  have hσ_mul : V *ᵥ σ = s.affineCombination ℝ (fun j : S ↦ V.transpose j.1) u := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hu_sum, mulVec_eq_sum_transpose,
      hsum_eq (fun j ↦ σ j • V.transpose j) fun j hj ↦ by rw [hσ_out j hj, zero_smul]]
    simp_rw [hσ_coe, ite_smul, zero_smul]; rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hsol₁ : IsSimplicialSol V Z₁ _ σ := isSimplicialSol_iff.mpr ⟨⟨hσ_mul, hσ_sum⟩, fun j hj ↦
    hσ_out j fun hjS ↦ (Finset.mem_compl.mp (Finset.mem_inter.mp hjS).1) hj⟩
  have hsol₂ : IsSimplicialSol V Z₂ _ σ := isSimplicialSol_iff.mpr ⟨⟨hσ_mul, hσ_sum⟩, fun j hj ↦
    hσ_out j fun hjS ↦ (Finset.mem_compl.mp (Finset.mem_inter.mp hjS).2) hj⟩
  exact (eq_simplicialCoords_of_isSimplicialSol hnd hZ₁ haff₁ hsol₁).symm.trans
    (eq_simplicialCoords_of_isSimplicialSol hnd hZ₂ haff₂ hsol₂)

private lemma affineIndependent_unitSquareMatrix_compl_singleton (i : Fin 4) :
    AffineIndependent ℝ
      (fun j : {j : Fin 4 // j ∉ ({i} : Finset (Fin 4))} ↦ unitSquareMatrix.transpose j.1) := by
  have hcard : (({i}ᶜ : Finset (Fin 4))).card = 3 := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
  exact (affineIndependent_unitSquareMatrix_of_card_eq_three hcard).comp_embedding
    (Equiv.subtypeEquivRight fun j ↦ Finset.mem_compl.symm).toEmbedding

/-- Shared-boundary verification on `unitSquareMatrix` at `unitSquareCenter`. -/
theorem simplicialCoords_unitSquareMatrix_three_eq_one_center :
    unitSquareCenter ∈ convexHull ℝ
        (unitSquareMatrix.transpose '' ((({3}ᶜ ∩ {1}ᶜ : Finset (Fin 4)) : Set (Fin 4)))) ∧
      simplicialCoords unitSquareMatrix {3} unitSquareCenter =
        simplicialCoords unitSquareMatrix {1} unitSquareCenter ∧
      simplicialCoords unitSquareMatrix {3} unitSquareCenter = ![1 / 2, 0, 1 / 2, 0] := by
  let F := unitSquareMatrix.transpose '' ((({3}ᶜ ∩ {1}ᶜ : Finset (Fin 4)) : Set (Fin 4)))
  have hp_inter : unitSquareCenter ∈ convexHull ℝ F := by
    convert (convex_convexHull ℝ F) (subset_convexHull ℝ F ⟨0, by decide, rfl⟩)
      (subset_convexHull ℝ F ⟨2, by decide, rfl⟩) (a := (1 / 2 : ℝ)) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) using 1
    ext k; fin_cases k <;> simp
  have hval := eq_simplicialCoords_of_isSimplicialSol (V := unitSquareMatrix) (Z := {3})
    (p := unitSquareCenter) (σ := ![1 / 2, 0, 1 / 2, 0]) (by decide) (by decide)
    (affineIndependent_unitSquareMatrix_compl_singleton 3)
    (isSimplicialSol_iff.mpr ⟨⟨funext fun k ↦ by fin_cases k <;> simp,
      by norm_num [Fin.sum_univ_four]⟩, fun j hj ↦ by rw [Finset.mem_singleton.mp hj]; simp⟩)
  exact ⟨hp_inter, simplicialCoords_eq_of_mem_convexHull_inter (by decide) (by decide) (by decide)
    (affineIndependent_unitSquareMatrix_compl_singleton 3)
    (affineIndependent_unitSquareMatrix_compl_singleton 1) hp_inter, hval.symm⟩
end SimplicialSmoothness

/-! ### 2. Codimension-one nullspace interval bounds and planar quadrilaterals -/

section CodimensionOneAndQuadrilateral

section NullBounds

variable {d n : ℕ} {V : Matrix (Fin d) (Fin n) ℝ} {N : Matrix (Fin n) (Fin 1) ℝ}

/-- Index subset `{i : Fin n | 0 < N i 0}` of strictly positive entries of `N`. -/
noncomputable def posNullIdx (N : Matrix (Fin n) (Fin 1) ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ 0 < N i 0
theorem posNullIdx_def (N : Matrix (Fin n) (Fin 1) ℝ) :
    posNullIdx N = Finset.univ.filter fun i ↦ 0 < N i 0 := by rfl
@[simp, grind =] theorem mem_posNullIdx_iff {i : Fin n} :
    i ∈ posNullIdx N ↔ 0 < N i 0 := by simp [posNullIdx]

/-- Index subset `{i : Fin n | N i 0 < 0}` of strictly negative entries of `N`. -/
noncomputable def negNullIdx (N : Matrix (Fin n) (Fin 1) ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ N i 0 < 0
theorem negNullIdx_def (N : Matrix (Fin n) (Fin 1) ℝ) :
    negNullIdx N = Finset.univ.filter fun i ↦ N i 0 < 0 := by rfl
@[simp, grind =] theorem mem_negNullIdx_iff {i : Fin n} :
    i ∈ negNullIdx N ↔ N i 0 < 0 := by simp [negNullIdx]

private lemma sum_nullMatrix_eq_zero_and_exists_ne
    (hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = 1)
    (hN : LinearMap.range N.mulVecLin = LinearMap.ker (gbcMatrix V).mulVecLin) :
    (∑ i : Fin n, N i 0 = 0) ∧ ∃ i : Fin n, N i 0 ≠ 0 := by
  have hmem : N.mulVecLin ![1] ∈ LinearMap.ker (gbcMatrix V).mulVecLin := by
    rw [← hN]; exact LinearMap.mem_range_self _ ![1]
  have hcol : ∀ i : Fin n, (N *ᵥ ![1]) i = N i 0 := fun i ↦ by simp [Matrix.mulVec, dotProduct]
  have hsum : ∑ i : Fin n, N i 0 = 0 := by
    simpa [hcol] using ((mem_ker_gbcMatrix_mulVecLin_iff V (N *ᵥ ![1])).mp hmem).2
  have hne : N.mulVecLin ![1] ≠ 0 := fun h0 ↦ by
    have hinj := injective_mulVecLin_of_range_eq_ker hker hN (h0.trans (map_zero _).symm)
    have h1 := congr_fun hinj 0; norm_num at h1
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  exact ⟨hsum, i, by simpa [Matrix.mulVecLin_apply, hcol] using hi⟩

/-- When `finrank ker = 1` and `range N = ker`, `posNullIdx N` is nonempty. -/
theorem posNullIdx_nonempty (hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = 1)
    (hN : LinearMap.range N.mulVecLin = LinearMap.ker (gbcMatrix V).mulVecLin) :
    (posNullIdx N).Nonempty := by
  obtain ⟨hsum, i₀, hi₀⟩ := sum_nullMatrix_eq_zero_and_exists_ne hker hN; by_contra hemp
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ -N i 0 := fun i _ ↦ by
    have hnot : ¬ (0 < N i 0) := fun hp ↦ hemp ⟨i, mem_posNullIdx_iff.mpr hp⟩; linarith
  have hsum_neg : ∑ i : Fin n, -N i 0 = 0 := by rw [Finset.sum_neg_distrib, hsum, neg_zero]
  exact hi₀ (neg_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg hle).mp hsum_neg i₀ (Finset.mem_univ i₀)))

/-- When `finrank ker = 1` and `range N = ker`, `negNullIdx N` is nonempty. -/
theorem negNullIdx_nonempty (hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = 1)
    (hN : LinearMap.range N.mulVecLin = LinearMap.ker (gbcMatrix V).mulVecLin) :
    (negNullIdx N).Nonempty := by
  obtain ⟨hsum, i₀, hi₀⟩ := sum_nullMatrix_eq_zero_and_exists_ne hker hN; by_contra hemp
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ N i 0 := fun i _ ↦ by
    have hnot : ¬ (N i 0 < 0) := fun hn ↦ hemp ⟨i, mem_negNullIdx_iff.mpr hn⟩; linarith
  exact hi₀ ((Finset.sum_eq_zero_iff_of_nonneg hle).mp hsum i₀ (Finset.mem_univ i₀))

/-- Lower nullspace parameter bound `a := max {-w_i / N_{i,0} : N_{i,0} > 0}` (guarded by `0`). -/
noncomputable def lowerNullBound (N : Matrix (Fin n) (Fin 1) ℝ) (w : Fin n → ℝ) : ℝ :=
  if h : (posNullIdx N).Nonempty then (posNullIdx N).sup' h (fun i ↦ -w i / N i 0) else 0
theorem lowerNullBound_def (N : Matrix (Fin n) (Fin 1) ℝ) (w : Fin n → ℝ) : lowerNullBound N w =
    if h : (posNullIdx N).Nonempty then (posNullIdx N).sup' h (fun i ↦ -w i / N i 0) else 0 := by
  rfl

/-- Upper nullspace parameter bound `b := min {-w_i / N_{i,0} : N_{i,0} < 0}` (guarded by `0`). -/
noncomputable def upperNullBound (N : Matrix (Fin n) (Fin 1) ℝ) (w : Fin n → ℝ) : ℝ :=
  if h : (negNullIdx N).Nonempty then (negNullIdx N).inf' h (fun i ↦ -w i / N i 0) else 0
theorem upperNullBound_def (N : Matrix (Fin n) (Fin 1) ℝ) (w : Fin n → ℝ) : upperNullBound N w =
    if h : (negNullIdx N).Nonempty then (negNullIdx N).inf' h (fun i ↦ -w i / N i 0) else 0 := by
  rfl

/-- For any componentwise nonnegative `w`, `lowerNullBound N w ≤ 0`. -/
theorem lowerNullBound_nonpos (N : Matrix (Fin n) (Fin 1) ℝ) {w : Fin n → ℝ} (hw : 0 ≤ w) :
    lowerNullBound N w ≤ 0 := by
  rw [lowerNullBound_def]; split_ifs with h <;> [exact Finset.sup'_le h _ fun i hi ↦
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hw i)) (mem_posNullIdx_iff.mp hi).le;
    exact le_rfl]

/-- For any componentwise nonnegative `w`, `0 ≤ upperNullBound N w`. -/
theorem upperNullBound_nonneg (N : Matrix (Fin n) (Fin 1) ℝ) {w : Fin n → ℝ} (hw : 0 ≤ w) :
    0 ≤ upperNullBound N w := by
  rw [upperNullBound_def]; split_ifs with h <;> [exact Finset.le_inf' h _ fun i hi ↦
    div_nonneg_of_nonpos (neg_nonpos.mpr (hw i)) (mem_negNullIdx_iff.mp hi).le; exact le_rfl]

/-- Under `finrank ker = 1`, `range N = ker`, and feasibility of `τ p`, membership in
`reducedGbcSet N τ p` is equivalent to `c 0 ∈ [lowerNullBound, upperNullBound]`. -/
theorem mem_reducedGbcSet_fin_one_iff {τ : (Fin d → ℝ) → (Fin n → ℝ)} {p : Fin d → ℝ}
    (hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = 1)
    (hN : LinearMap.range N.mulVecLin = LinearMap.ker (gbcMatrix V).mulVecLin)
    (hτ : IsFeasibleGbc V p (τ p)) (c : Fin 1 → ℝ) :
    c ∈ reducedGbcSet N τ p ↔
      lowerNullBound N (τ p) ≤ c 0 ∧ c 0 ≤ upperNullBound N (τ p) := by
  have hpos_ne := posNullIdx_nonempty hker hN; have hneg_ne := negNullIdx_nonempty hker hN
  have hmul : ∀ i : Fin n, (N *ᵥ c) i = N i 0 * c 0 := fun i ↦ by simp [Matrix.mulVec, dotProduct]
  have hneg_div : ∀ i : Fin n, -τ p i / N i 0 = τ p i / -N i 0 := fun i ↦ by rw [div_neg, neg_div]
  rw [mem_reducedGbcSet_iff, Pi.le_def, lowerNullBound_def, upperNullBound_def]
  simp only [hpos_ne, hneg_ne, ↓reduceDIte, Finset.sup'_le_iff, Finset.le_inf'_iff,
    mem_posNullIdx_iff, mem_negNullIdx_iff, Pi.zero_apply, Pi.add_apply, hmul]
  refine ⟨fun hall ↦ ⟨fun i hi ↦ (div_le_iff₀ hi).mpr (by linarith [hall i]), fun i hi ↦ ?_⟩,
    fun ⟨hlo, hhi⟩ i ↦ ?_⟩
  · rw [hneg_div]; exact (le_div_iff₀ (neg_pos.mpr hi)).mpr (by linarith [hall i])
  · rcases lt_trichotomy (N i 0) 0 with hlt | hzero | hgt
    · have hb := hhi i hlt; rw [hneg_div] at hb
      linarith [(le_div_iff₀ (neg_pos.mpr hlt)).mp hb]
    · rw [hzero, zero_mul, add_zero]; exact hτ.apply_nonneg i
    · linarith [(div_le_iff₀ hgt).mp (hlo i hgt)]

/-- Under `finrank ker = 1`, `range N = ker`, and feasibility of `τ p`, `gbcSet V p` equals the
convex hull of `τ p + N *ᵥ ![lowerNullBound N (τ p)]` and `τ p + N *ᵥ ![upperNullBound N (τ p)]`. -/
theorem gbcSet_eq_convexHull_nullBound_endpoints {τ : (Fin d → ℝ) → (Fin n → ℝ)} {p : Fin d → ℝ}
    (hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = 1)
    (hN : LinearMap.range N.mulVecLin = LinearMap.ker (gbcMatrix V).mulVecLin)
    (hτ : IsFeasibleGbc V p (τ p)) :
    gbcSet V p = convexHull ℝ
      {τ p + N *ᵥ ![lowerNullBound N (τ p)], τ p + N *ᵥ ![upperNullBound N (τ p)]} := by
  let a := lowerNullBound N (τ p); let b := upperNullBound N (τ p)
  have hab : a ≤ b := (lowerNullBound_nonpos N hτ.nonneg).trans (upperNullBound_nonneg N hτ.nonneg)
  have hred : reducedGbcSet N τ p = convexHull ℝ ({![a], ![b]} : Set (Fin 1 → ℝ)) := by
    rw [convexHull_pair]; ext c; rw [mem_reducedGbcSet_fin_one_iff hker hN hτ c]
    change (a ≤ c 0 ∧ c 0 ≤ b) ↔ ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u + v = 1 ∧ u • ![a] + v • ![b] = c
    refine ⟨fun ⟨hlo, hhi⟩ ↦ ?_, fun ⟨u, v, hu, hv, huv, hcomb⟩ ↦ ?_⟩
    · rcases eq_or_lt_of_le hab with heq | hlt
      · refine ⟨1, 0, zero_le_one, le_rfl, add_zero 1, funext fun k ↦ ?_⟩
        fin_cases k; simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero]; linarith
      · have hba : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
        refine ⟨(b - c 0) / (b - a), (c 0 - a) / (b - a),
          div_nonneg (by linarith) (by linarith), div_nonneg (by linarith) (by linarith),
          by field_simp [hba]; ring, funext fun k ↦ ?_⟩
        fin_cases k; simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero]; field_simp [hba]; ring
    · have hc0 := congr_fun hcomb 0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at hc0
      have hua : (u + v) * a = a := by rw [huv, one_mul]
      have hub : (u + v) * b = b := by rw [huv, one_mul]
      exact ⟨by linarith [mul_le_mul_of_nonneg_left hab hv],
        by linarith [mul_le_mul_of_nonneg_left hab hu]⟩
  let f : (Fin 1 → ℝ) →ᵃ[ℝ] (Fin n → ℝ) :=
    AffineMap.const ℝ (Fin 1 → ℝ) (τ p) + N.mulVecLin.toAffineMap
  have hf_img : f '' reducedGbcSet N τ p = gbcSet V p := by
    rw [← affineGbcSet_eq_gbcSet hN hτ, affineGbcSet_def]; rfl
  rw [← hf_img, hred, f.image_convexHull, Set.image_pair]; rfl

/-- If `{Vᵀ j : j ∉ {i₀}}` is affinely independent and `N` spans the `1`-dimensional kernel of
`gbcMatrix V`, then `N i₀ 0 ≠ 0`. -/
theorem nullMatrix_apply_ne_zero_of_affineIndependent_compl {i₀ : Fin n}
    (hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = 1)
    (hN : LinearMap.range N.mulVecLin = LinearMap.ker (gbcMatrix V).mulVecLin)
    (haff : AffineIndependent ℝ (fun j : {j : Fin n // j ∉ ({i₀} : Finset (Fin n))} ↦
      V.transpose j.1)) : N i₀ 0 ≠ 0 := by
  intro hi0; let z : Fin n → ℝ := N *ᵥ ![1]
  have hz_ker : z ∈ LinearMap.ker (gbcMatrix V).mulVecLin := by
    rw [← hN]; exact LinearMap.mem_range_self _ ![1]
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, gbcMatrix_mulVec_eq_zero_iff] at hz_ker
  have hz_sq : z ∈ LinearMap.ker (simplicialSquareMatrix V {i₀}).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, simplicialSquareMatrix_mulVec_eq_zero_iff]
    refine ⟨hz_ker, fun j hj ↦ ?_⟩
    rw [Finset.mem_singleton.mp hj]; simpa [z, Matrix.mulVec, dotProduct] using hi0
  have hbot := (affineIndependent_compl_iff_ker_simplicialSquareMatrix_eq_bot V {i₀}).mp haff
  have hz0 : N.mulVecLin ![1] = 0 := (Submodule.mem_bot ℝ).mp (hbot ▸ hz_sq)
  have hc0 := injective_mulVecLin_of_range_eq_ker hker hN (hz0.trans (map_zero _).symm)
  have h1 := congr_fun hc0 0; norm_num at h1

/-- For any nonnegative affinely independent `σ = simplicialCoords V {i₀} p` (`finrank ker = 1`),
`0 < N i₀ 0 → lowerNullBound N σ = 0`, `N i₀ 0 < 0 → upperNullBound N σ = 0`, so one vanishes. -/
theorem lowerNullBound_eq_zero_or_upperNullBound_eq_zero_simplicialCoords {i₀ : Fin n}
    {p : Fin d → ℝ} (hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = 1)
    (hN : LinearMap.range N.mulVecLin = LinearMap.ker (gbcMatrix V).mulVecLin)
    (haff : AffineIndependent ℝ (fun j : {j : Fin n // j ∉ ({i₀} : Finset (Fin n))} ↦
      V.transpose j.1)) (hnn : 0 ≤ simplicialCoords V {i₀} p) :
    (0 < N i₀ 0 → lowerNullBound N (simplicialCoords V {i₀} p) = 0) ∧
      (N i₀ 0 < 0 → upperNullBound N (simplicialCoords V {i₀} p) = 0) ∧
      (lowerNullBound N (simplicialCoords V {i₀} p) = 0 ∨
        upperNullBound N (simplicialCoords V {i₀} p) = 0) := by
  let σ := simplicialCoords V {i₀} p
  have hσ0 : σ i₀ = 0 := simplicialCoords_apply_of_mem V {i₀} p (Finset.mem_singleton_self i₀)
  have hpos_imp : 0 < N i₀ 0 → lowerNullBound N σ = 0 := fun hpos ↦ by
    apply le_antisymm (lowerNullBound_nonpos N hnn)
    have hmem : i₀ ∈ posNullIdx N := mem_posNullIdx_iff.mpr hpos
    rw [lowerNullBound_def]; split_ifs with h
    · simpa only [hσ0, neg_zero, zero_div] using Finset.le_sup' (fun i ↦ -σ i / N i 0) hmem
    · exact False.elim (h ⟨i₀, hmem⟩)
  have hneg_imp : N i₀ 0 < 0 → upperNullBound N σ = 0 := fun hneg ↦ by
    apply le_antisymm _ (upperNullBound_nonneg N hnn)
    have hmem : i₀ ∈ negNullIdx N := mem_negNullIdx_iff.mpr hneg
    rw [upperNullBound_def]; split_ifs with h
    · simpa only [hσ0, neg_zero, zero_div] using Finset.inf'_le (fun i ↦ -σ i / N i 0) hmem
    · exact False.elim (h ⟨i₀, hmem⟩)
  have hne := nullMatrix_apply_ne_zero_of_affineIndependent_compl hker hN haff
  refine ⟨hpos_imp, hneg_imp, ?_⟩; rcases lt_trichotomy (N i₀ 0) 0 with hn | h0 | hp
  · exact Or.inr (hneg_imp hn)
  · exact False.elim (hne h0)
  · exact Or.inl (hpos_imp hp)

/-- Whenever `LinearMap.ker (gbcMatrix V).mulVecLin` has dimension `1`, any two distinct extreme
points `e₁ ≠ e₂` of `gbcSet V p` generate `gbcSet V p = convexHull ℝ {e₁, e₂}`. -/
theorem gbcSet_eq_convexHull_of_finrank_ker_eq_one_of_extremePoints_ne {p : Fin d → ℝ}
    {e₁ e₂ : Fin n → ℝ} (hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = 1)
    (he₁ : e₁ ∈ (gbcSet V p).extremePoints ℝ) (he₂ : e₂ ∈ (gbcSet V p).extremePoints ℝ)
    (hne : e₁ ≠ e₂) : gbcSet V p = convexHull ℝ {e₁, e₂} := by
  classical
  have hτ₁ : IsFeasibleGbc V p e₁ := mem_gbcSet_iff.mp (extremePoints_subset he₁)
  have hτ₂ : IsFeasibleGbc V p e₂ := mem_gbcSet_iff.mp (extremePoints_subset he₂)
  let v₀ : Fin n → ℝ := e₂ - e₁; have hv₀_ne : v₀ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hv₀_ker : v₀ ∈ LinearMap.ker (gbcMatrix V).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub,
      hτ₂.gbcMatrix_mulVec_eq, hτ₁.gbcMatrix_mulVec_eq, sub_self]
  let N' : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ ↦ v₀ i
  have hrange_span : LinearMap.range N'.mulVecLin = ℝ ∙ v₀ := by
    ext z; rw [LinearMap.mem_range, Submodule.mem_span_singleton]
    refine ⟨fun ⟨c, hc⟩ ↦ ⟨c 0, by
        rw [← hc]; ext i; simp [N', Matrix.mulVec, dotProduct, mul_comm]⟩,
      fun ⟨t, ht⟩ ↦ ⟨![t], by rw [← ht]; ext i; simp [N', Matrix.mulVec, dotProduct, mul_comm]⟩⟩
  have hN' : LinearMap.range N'.mulVecLin = LinearMap.ker (gbcMatrix V).mulVecLin := by
    rw [hrange_span]
    exact Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hv₀_ker)
      ((finrank_span_singleton hv₀_ne).trans hker.symm)
  have hconv := gbcSet_eq_convexHull_nullBound_endpoints (τ := fun _ ↦ e₁) hker hN' hτ₁
  let u₁ := e₁ + N' *ᵥ ![lowerNullBound N' e₁]; let u₂ := e₁ + N' *ᵥ ![upperNullBound N' e₁]
  have hext_sub : (gbcSet V p).extremePoints ℝ ⊆ ({u₁, u₂} : Set (Fin n → ℝ)) := by
    simpa only [u₁, u₂, ← hconv] using
      (extremePoints_convexHull_subset (𝕜 := ℝ) (A := ({u₁, u₂} : Set (Fin n → ℝ))))
  let S : Finset (Fin n → ℝ) := {u₁, u₂}; let T : Finset (Fin n → ℝ) := {e₁, e₂}
  have hTS : T ⊆ S := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Finset.mem_coe.mp (by simpa [S] using hext_sub he₁)
    · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_coe.mp (by simpa [S] using hext_sub he₂)
  have hcard : S.card ≤ T.card := by rw [Finset.card_pair hne]; exact Finset.card_insert_le u₁ {u₂}
  have hset : ({e₁, e₂} : Set (Fin n → ℝ)) = {u₁, u₂} := by
    simpa [T, S] using congr_arg (fun F : Finset (Fin n → ℝ) ↦ (F : Set (Fin n → ℝ)))
      (Finset.eq_of_subset_of_card_le hTS hcard)
  rw [hset]; exact hconv

end NullBounds

section QuadGeneralPosition

variable {V : Matrix (Fin 2) (Fin 4) ℝ} {p : Fin 2 → ℝ}
  (hgp : ∀ Z : Finset (Fin 4), Z.card = 1 →
    AffineIndependent ℝ (fun j : {j : Fin 4 // j ∉ Z} ↦ V.transpose j.1))

include hgp in
private lemma finrank_ker_gbcMatrix_quad_of_generalPosition :
    Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = 1 := by
  have hbij := (bijective_simplicialSquareMatrix_iff_affineIndependent_compl (by decide)
    (Z := ({0} : Finset (Fin 4))) (by decide)).mpr (hgp {0} (by decide))
  refine (finrank_ker_gbcMatrix_eq_iff_surjective V (by decide)).mpr fun y ↦ ?_
  obtain ⟨σ, hσ⟩ := hbij.2 (Sum.elim y 0)
  exact ⟨σ, funext fun r ↦ by simpa [Matrix.mulVecLin_apply] using congr_fun hσ (Sum.inl r)⟩

include hgp in
/-- On a planar quadrilateral `V : Matrix (Fin 2) (Fin 4) ℝ` in general position, if `p` belongs to
both triangles `{3}ᶜ` and `{2}ᶜ` and `simplicialCoords V {2} p ≠ simplicialCoords V {3} p`, then
`gbcSet V p = convexHull ℝ {simplicialCoords V {2} p, simplicialCoords V {3} p}`. -/
theorem gbcSet_quad_eq_convexHull_of_ne
    (hp₃ : p ∈ convexHull ℝ (V.transpose '' (({3}ᶜ : Finset (Fin 4)) : Set (Fin 4))))
    (hp₂ : p ∈ convexHull ℝ (V.transpose '' (({2}ᶜ : Finset (Fin 4)) : Set (Fin 4))))
    (hne : simplicialCoords V {2} p ≠ simplicialCoords V {3} p) :
    gbcSet V p = convexHull ℝ {simplicialCoords V {2} p, simplicialCoords V {3} p} := by
  have haff₂ := hgp {2} (by decide); have haff₃ := hgp {3} (by decide)
  have hnn₂ := (nonneg_simplicialCoords_iff_mem_convexHull (by decide) (by decide) haff₂ p).mpr hp₂
  have hnn₃ := (nonneg_simplicialCoords_iff_mem_convexHull (by decide) (by decide) haff₃ p).mpr hp₃
  exact gbcSet_eq_convexHull_of_finrank_ker_eq_one_of_extremePoints_ne
    (finrank_ker_gbcMatrix_quad_of_generalPosition hgp)
    (simplicialCoords_mem_extremePoints_gbcSet (by decide) (by decide) haff₂ hnn₂)
    (simplicialCoords_mem_extremePoints_gbcSet (by decide) (by decide) haff₃ hnn₃) hne

include hgp in
private lemma mem_convexHull_zero_one_of_simplicialCoords_quad_eq
    (hp₂ : p ∈ convexHull ℝ (V.transpose '' (({2}ᶜ : Finset (Fin 4)) : Set (Fin 4))))
    (heq : simplicialCoords V {2} p = simplicialCoords V {3} p) :
    p ∈ convexHull ℝ {V.transpose 0, V.transpose 1} := by
  let σ := simplicialCoords V {2} p; have haff₂ := hgp {2} (by decide)
  have hnn := (nonneg_simplicialCoords_iff_mem_convexHull (by decide) (by decide) haff₂ p).mpr hp₂
  have hσ2 : σ 2 = 0 := simplicialCoords_apply_of_mem V {2} p (Finset.mem_singleton_self 2)
  have hσ3 : σ 3 = 0 := by
    change simplicialCoords V {2} p 3 = 0; rw [heq]
    exact simplicialCoords_apply_of_mem V {3} p (Finset.mem_singleton_self 3)
  have hsum : σ 0 + σ 1 = 1 := by
    have hs := sum_simplicialCoords (by decide) (by decide) haff₂ p
    rw [Fin.sum_univ_four] at hs; change σ 0 + σ 1 + σ 2 + σ 3 = 1 at hs; linarith
  have hp_eq : σ 0 • V.transpose 0 + σ 1 • V.transpose 1 = p := by
    have hm := mulVec_simplicialCoords (by decide) (by decide) haff₂ p
    rw [mulVec_eq_sum_transpose, Fin.sum_univ_four] at hm
    change σ 0 • V.transpose 0 + σ 1 • V.transpose 1 + σ 2 • V.transpose 2 +
      σ 3 • V.transpose 3 = p at hm
    rwa [hσ2, hσ3, zero_smul, zero_smul, add_zero, add_zero] at hm
  rw [convexHull_pair]; exact ⟨σ 0, σ 1, hnn 0, hnn 1, hsum, hp_eq⟩

include hgp in
/-- On a planar quadrilateral in general position, if `p` belongs to `{3}ᶜ` and `{2}ᶜ` triangles and
`p ∉ convexHull ℝ {Vᵀ 0, Vᵀ 1}`, then `simplicialCoords V {2} p ≠ simplicialCoords V {3} p` and
`gbcSet V p` equals their segment. -/
theorem gbcSet_quad_eq_convexHull_of_notMem_convexHull
    (hp₃ : p ∈ convexHull ℝ (V.transpose '' (({3}ᶜ : Finset (Fin 4)) : Set (Fin 4))))
    (hp₂ : p ∈ convexHull ℝ (V.transpose '' (({2}ᶜ : Finset (Fin 4)) : Set (Fin 4))))
    (hnot : p ∉ convexHull ℝ {V.transpose 0, V.transpose 1}) :
    simplicialCoords V {2} p ≠ simplicialCoords V {3} p ∧
      gbcSet V p = convexHull ℝ {simplicialCoords V {2} p, simplicialCoords V {3} p} := by
  have hne : simplicialCoords V {2} p ≠ simplicialCoords V {3} p := fun heq ↦
    hnot (mem_convexHull_zero_one_of_simplicialCoords_quad_eq hgp hp₂ heq)
  exact ⟨hne, gbcSet_quad_eq_convexHull_of_ne hgp hp₃ hp₂ hne⟩

include hgp in
/-- On a planar quadrilateral in general position with distinct extreme-point columns and boundary
edge `[Vᵀ 0, Vᵀ 1] ⊆ frontier (vertexPolytope V)`, `gbcSet V p = convexHull ℝ
{simplicialCoords V {2} p, simplicialCoords V {3} p}` holds for all `p` in `{3}ᶜ ∩ {2}ᶜ`. -/
theorem gbcSet_quad_eq_convexHull_of_edge_subset_frontier
    (hinj : Function.Injective V.transpose)
    (hext : ∀ j : Fin 4, V.transpose j ∈ (vertexPolytope V).extremePoints ℝ)
    (hedge : convexHull ℝ {V.transpose 0, V.transpose 1} ⊆ frontier (vertexPolytope V))
    (hp₃ : p ∈ convexHull ℝ (V.transpose '' (({3}ᶜ : Finset (Fin 4)) : Set (Fin 4))))
    (hp₂ : p ∈ convexHull ℝ (V.transpose '' (({2}ᶜ : Finset (Fin 4)) : Set (Fin 4)))) :
    gbcSet V p = convexHull ℝ {simplicialCoords V {2} p, simplicialCoords V {3} p} := by
  by_cases hne : simplicialCoords V {2} p ≠ simplicialCoords V {3} p
  · exact gbcSet_quad_eq_convexHull_of_ne hgp hp₃ hp₂ hne
  · push Not at hne
    have hfr := hedge (mem_convexHull_zero_one_of_simplicialCoords_quad_eq hgp hp₂ hne)
    have hsub := (finrank_vectorSpan_gbcSet_eq_zero_of_frontier_fin_two (by decide)
      (finrank_ker_gbcMatrix_quad_of_generalPosition hgp) hinj hext hfr).1
    have hfeas₂ : simplicialCoords V {2} p ∈ gbcSet V p := mem_gbcSet_iff.mpr
      ((isFeasibleGbc_simplicialCoords_iff (by decide) (by decide) (hgp {2} (by decide)) p).mpr hp₂)
    rw [← hne, Set.pair_eq_singleton, convexHull_singleton]
    exact Set.eq_singleton_iff_unique_mem.mpr ⟨hfeas₂, fun w hw ↦ hsub hw hfeas₂⟩

end QuadGeneralPosition

/-- Instantiation on `unitSquareMatrix`: for every `p` in `{3}ᶜ`- and `{2}ᶜ`-triangles,
`gbcSet unitSquareMatrix p` equals the segment between `simplicialCoords` at `{2}` and `{3}`. -/
theorem gbcSet_unitSquareMatrix_eq_convexHull {p : Fin 2 → ℝ}
    (hp₃ : p ∈ convexHull ℝ
      (unitSquareMatrix.transpose '' (({3}ᶜ : Finset (Fin 4)) : Set (Fin 4))))
    (hp₂ : p ∈ convexHull ℝ
      (unitSquareMatrix.transpose '' (({2}ᶜ : Finset (Fin 4)) : Set (Fin 4)))) :
    gbcSet unitSquareMatrix p = convexHull ℝ
      {simplicialCoords unitSquareMatrix {2} p, simplicialCoords unitSquareMatrix {3} p} := by
  have hgp : ∀ Z : Finset (Fin 4), Z.card = 1 →
      AffineIndependent ℝ (fun j : {j : Fin 4 // j ∉ Z} ↦ unitSquareMatrix.transpose j.1) := by
    intro Z hZ; obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hZ
    exact affineIndependent_unitSquareMatrix_compl_singleton i
  refine gbcSet_quad_eq_convexHull_of_edge_subset_frontier hgp
    injective_transpose_unitSquareMatrix column_mem_extremePoints_unitSquareMatrix (fun q hq ↦ ?_)
    hp₃ hp₂
  have hP : q ∈ vertexPolytope unitSquareMatrix :=
    convexHull_min (by rintro _ (rfl | rfl) <;> exact column_mem_vertexPolytope _ _)
      (convex_vertexPolytope unitSquareMatrix) hq
  have hq1_le : q 1 ≤ 0 := convexHull_min (by rintro _ (rfl | rfl) <;> simp)
    ((convex_Iic 0).linear_preimage (LinearMap.proj 1)) hq
  rw [(isClosed_vertexPolytope unitSquareMatrix).frontier_eq]; refine ⟨hP, fun hint ↦ ?_⟩
  obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  let r : Fin 2 → ℝ := ![q 0, q 1 - ε / 2]
  have hr_ball : r ∈ Metric.ball q ε := Metric.mem_ball.mpr
    ((dist_pi_lt_iff hε_pos).mpr fun i ↦ by fin_cases i <;> (simp [r, abs_of_pos hε_pos]; linarith))
  have hr_mem : r ∈ Set.Icc (0 : Fin 2 → ℝ) 1 := by
    rw [← vertexPolytope_unitSquareMatrix]; exact hball hr_ball
  have hr1 : 0 ≤ r 1 := hr_mem.1 1
  simp only [r, Matrix.cons_val_one, Matrix.cons_val_zero] at hr1; linarith

/-- Non-cyclically labeled unit-square matrix with columns `(0, 0)`, `(1, 1)`, `(1, 0)`, `(0, 1)`.
-/
def diagQuadMatrix : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of fun
  | ⟨0, _⟩, j => ![0, 1, 1, 0] j | ⟨1, _⟩, j => ![0, 1, 0, 1] j
theorem diagQuadMatrix_def : diagQuadMatrix = Matrix.of fun
  | (⟨0, _⟩ : Fin 2), j => (![0, 1, 1, 0] : Fin 4 → ℝ) j | ⟨1, _⟩, j => ![0, 1, 0, 1] j := by rfl
@[simp, grind =] theorem diagQuadMatrix_zero (j : Fin 4) :
    diagQuadMatrix 0 j = ![0, 1, 1, 0] j := by rfl
@[simp, grind =] theorem diagQuadMatrix_one (j : Fin 4) :
    diagQuadMatrix 1 j = ![0, 1, 0, 1] j := by rfl
@[simp, grind =] theorem diagQuadMatrix_mulVec_apply (w : Fin 4 → ℝ) (i : Fin 2) :
    (diagQuadMatrix *ᵥ w) i = ![w 1 + w 2, w 1 + w 3] i := by
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private lemma transpose_diagQuadMatrix_eq_swap :
    diagQuadMatrix.transpose = unitSquareMatrix.transpose ∘ Equiv.swap (1 : Fin 4) 2 := by
  ext j i
  have hswap : Equiv.swap (1 : Fin 4) 2 j = ![0, 2, 1, 3] j := by fin_cases j <;> decide
  change diagQuadMatrix i j = unitSquareMatrix i (Equiv.swap (1 : Fin 4) 2 j)
  rw [hswap]; fin_cases j <;> fin_cases i <;> simp

/-- `vertexPolytope diagQuadMatrix` equals the unit square `Set.Icc (0 : Fin 2 → ℝ) 1`. -/
theorem vertexPolytope_diagQuadMatrix :
    vertexPolytope diagQuadMatrix = Set.Icc (0 : Fin 2 → ℝ) 1 := by
  have hrange : Set.range diagQuadMatrix.transpose = Set.range unitSquareMatrix.transpose := by
    rw [transpose_diagQuadMatrix_eq_swap]; ext q; simp only [Set.mem_range]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨Equiv.swap 1 2 j, hj⟩,
      fun ⟨j, hj⟩ ↦ ⟨Equiv.swap 1 2 j, by change unitSquareMatrix.transpose _ = q; simpa using hj⟩⟩
  rw [vertexPolytope_def, hrange, ← vertexPolytope_def, vertexPolytope_unitSquareMatrix]

/-- Interior-diagonal discrepancy witness on `diagQuadMatrix` at `unitSquareCenter`. -/
theorem gbcSet_diagQuadMatrix_center_ne_convexHull :
    Function.Injective diagQuadMatrix.transpose ∧
      (∀ j : Fin 4, diagQuadMatrix.transpose j ∈ (vertexPolytope diagQuadMatrix).extremePoints ℝ) ∧
      (∀ Z : Finset (Fin 4), Z.card = 1 →
        AffineIndependent ℝ (fun j : {j : Fin 4 // j ∉ Z} ↦ diagQuadMatrix.transpose j.1)) ∧
      Module.finrank ℝ (LinearMap.ker (gbcMatrix diagQuadMatrix).mulVecLin) = 1 ∧
      unitSquareCenter ∈ interior (vertexPolytope diagQuadMatrix) ∧
      unitSquareCenter ∈ convexHull ℝ
        (diagQuadMatrix.transpose '' (({3}ᶜ : Finset (Fin 4)) : Set (Fin 4))) ∧
      unitSquareCenter ∈ convexHull ℝ
        (diagQuadMatrix.transpose '' (({2}ᶜ : Finset (Fin 4)) : Set (Fin 4))) ∧
      simplicialCoords diagQuadMatrix {2} unitSquareCenter =
        simplicialCoords diagQuadMatrix {3} unitSquareCenter ∧
      gbcSet diagQuadMatrix unitSquareCenter ≠ convexHull ℝ
        {simplicialCoords diagQuadMatrix {2} unitSquareCenter,
          simplicialCoords diagQuadMatrix {3} unitSquareCenter} := by
  have hinj : Function.Injective diagQuadMatrix.transpose :=
    transpose_diagQuadMatrix_eq_swap ▸ injective_transpose_unitSquareMatrix.comp (Equiv.injective _)
  have hext : ∀ j : Fin 4,
      diagQuadMatrix.transpose j ∈ (vertexPolytope diagQuadMatrix).extremePoints ℝ := fun j ↦ by
    rw [vertexPolytope_diagQuadMatrix, ← vertexPolytope_unitSquareMatrix,
      transpose_diagQuadMatrix_eq_swap]; exact column_mem_extremePoints_unitSquareMatrix _
  have hgp : ∀ Z : Finset (Fin 4), Z.card = 1 →
      AffineIndependent ℝ (fun j : {j : Fin 4 // j ∉ Z} ↦ diagQuadMatrix.transpose j.1) := by
    intro Z hZ; obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hZ; let σ := Equiv.swap (1 : Fin 4) 2
    let emb : {j : Fin 4 // j ∉ ({i} : Finset (Fin 4))} ↪
        {j : Fin 4 // j ∉ ({σ i} : Finset (Fin 4))} :=
      ⟨fun j ↦ ⟨σ j.1, fun hj ↦ j.2 (Finset.mem_singleton.mpr
        (σ.injective (Finset.mem_singleton.mp hj)))⟩,
        fun a b h ↦ Subtype.ext (σ.injective (congr_arg Subtype.val h))⟩
    convert (affineIndependent_unitSquareMatrix_compl_singleton (σ i)).comp_embedding emb using 1
    ext ⟨j, _⟩ k; exact congr_fun (congr_fun transpose_diagQuadMatrix_eq_swap j) k
  have hint : unitSquareCenter ∈ interior (vertexPolytope diagQuadMatrix) := by
    rw [vertexPolytope_diagQuadMatrix, ← vertexPolytope_unitSquareMatrix]
    exact unitSquareCenter_mem_interior_vertexPolytope
  have hsol : ∀ i : Fin 4, i = 2 ∨ i = 3 →
      IsSimplicialSol diagQuadMatrix {i} unitSquareCenter ![1 / 2, 1 / 2, 0, 0] := fun i hi ↦
    isSimplicialSol_iff.mpr ⟨⟨funext fun k ↦ by fin_cases k <;> simp,
      by norm_num [Fin.sum_univ_four]⟩,
      fun j hj ↦ by rw [Finset.mem_singleton.mp hj]; rcases hi with rfl | rfl <;> simp⟩
  have hσ2 := eq_simplicialCoords_of_isSimplicialSol (by decide) (by decide) (hgp {2} (by decide))
    (hsol 2 (Or.inl rfl))
  have hσ3 := eq_simplicialCoords_of_isSimplicialSol (by decide) (by decide) (hgp {3} (by decide))
    (hsol 3 (Or.inr rfl))
  have hnn : (0 : Fin 4 → ℝ) ≤ ![1 / 2, 1 / 2, 0, 0] := fun j ↦ by fin_cases j <;> simp
  refine ⟨hinj, hext, hgp, finrank_ker_gbcMatrix_quad_of_generalPosition hgp, hint,
    (nonneg_simplicialCoords_iff_mem_convexHull (by decide) (by decide) (hgp {3} (by decide))
      unitSquareCenter).mp (hσ3 ▸ hnn),
    (nonneg_simplicialCoords_iff_mem_convexHull (by decide) (by decide) (hgp {2} (by decide))
      unitSquareCenter).mp (hσ2 ▸ hnn), hσ2.symm.trans hσ3, fun hconv ↦ ?_⟩
  have halt : (![0, 0, 1 / 2, 1 / 2] : Fin 4 → ℝ) ∈ gbcSet diagQuadMatrix unitSquareCenter :=
    mem_gbcSet_iff.mpr (isFeasibleGbc_iff.mpr ⟨⟨funext fun k ↦ by fin_cases k <;> simp,
      by norm_num [Fin.sum_univ_four]⟩, fun j ↦ by fin_cases j <;> simp⟩)
  rw [hconv, ← hσ2, ← hσ3, Set.pair_eq_singleton, convexHull_singleton,
    Set.mem_singleton_iff] at halt
  have h0 := congr_fun halt 0; norm_num at h0

end CodimensionOneAndQuadrilateral

/-! ### 3. Planar pentagon triangular blending -/

section PentagonBlending

private lemma pos_coord_of_notMem_affineSpan_zero_one {V : Matrix (Fin 2) (Fin 5) ℝ}
    {Z : Finset (Fin 5)} {p : Fin 2 → ℝ} {k : Fin 5} (hZ : Z.card = 2)
    (haff : AffineIndependent ℝ (fun j : {j : Fin 5 // j ∉ Z} ↦ V.transpose j.1))
    (hp : p ∈ convexHull ℝ (V.transpose '' ((Zᶜ : Finset (Fin 5)) : Set (Fin 5))))
    (hp_not_aff : p ∉ affineSpan ℝ ({V.transpose 0, V.transpose 1} : Set (Fin 2 → ℝ)))
    (hk_cover : ∀ j : Fin 5, j ≠ 0 → j ≠ 1 → j ≠ k → j ∈ Z) :
    0 < simplicialCoords V Z p k := by
  let σ := simplicialCoords V Z p
  have hnn := (nonneg_simplicialCoords_iff_mem_convexHull (by decide) hZ haff p).mpr hp
  refine (hnn k).lt_of_ne' fun hσk ↦ hp_not_aff ?_
  have hzero : ∀ j : Fin 5, j ≠ 0 → j ≠ 1 → σ j = 0 := fun j hj0 hj1 ↦ by
    by_cases hjk : j = k
    · exact hjk ▸ hσk
    · exact simplicialCoords_apply_of_mem V Z p (hk_cover j hj0 hj1 hjk)
  have h2 := hzero 2 (by decide) (by decide); have h3 := hzero 3 (by decide) (by decide)
  have h4 := hzero 4 (by decide) (by decide)
  have hsum : σ 0 = 1 - σ 1 := by
    have hs := sum_simplicialCoords (by decide) hZ haff p; rw [Fin.sum_univ_five] at hs
    change σ 0 + σ 1 + σ 2 + σ 3 + σ 4 = 1 at hs; linarith
  have hline : AffineMap.lineMap (V.transpose 0) (V.transpose 1) (σ 1) = p := by
    have hm := mulVec_simplicialCoords (by decide) hZ haff p
    rw [mulVec_eq_sum_transpose, Fin.sum_univ_five] at hm
    change σ 0 • V.transpose 0 + σ 1 • V.transpose 1 + σ 2 • V.transpose 2 +
      σ 3 • V.transpose 3 + σ 4 • V.transpose 4 = p at hm
    rw [h2, h3, h4, zero_smul, zero_smul, zero_smul, add_zero, add_zero, add_zero, hsum] at hm
    rwa [AffineMap.lineMap_apply_module]
  rw [← hline]
  exact AffineMap.lineMap_mem (σ 1) (mem_affineSpan ℝ (Set.mem_insert _ _))
    (mem_affineSpan ℝ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

section GeneralPentagon

variable {V : Matrix (Fin 2) (Fin 5) ℝ} {p : Fin 2 → ℝ}
  (haff₃₄ : AffineIndependent ℝ
    (fun j : {j : Fin 5 // j ∉ ({3, 4} : Finset (Fin 5))} ↦ V.transpose j.1))
  (haff₂₄ : AffineIndependent ℝ
    (fun j : {j : Fin 5 // j ∉ ({2, 4} : Finset (Fin 5))} ↦ V.transpose j.1))
  (haff₂₃ : AffineIndependent ℝ
    (fun j : {j : Fin 5 // j ∉ ({2, 3} : Finset (Fin 5))} ↦ V.transpose j.1))
  (hp₃₄ : p ∈ convexHull ℝ (V.transpose '' (({3, 4}ᶜ : Finset (Fin 5)) : Set (Fin 5))))
  (hp₂₄ : p ∈ convexHull ℝ (V.transpose '' (({2, 4}ᶜ : Finset (Fin 5)) : Set (Fin 5))))
  (hp₂₃ : p ∈ convexHull ℝ (V.transpose '' (({2, 3}ᶜ : Finset (Fin 5)) : Set (Fin 5))))
  (hp_not_aff : p ∉ affineSpan ℝ ({V.transpose 0, V.transpose 1} : Set (Fin 2 → ℝ)))

include haff₃₄ haff₂₄ haff₂₃ hp₃₄ hp₂₄ hp₂₃ hp_not_aff in
/-- On a planar `5`-vertex configuration, if `p` belongs to `{3, 4}ᶜ`, `{2, 4}ᶜ`, `{2, 3}ᶜ` and
`p ∉ affineSpan ℝ {Vᵀ 0, Vᵀ 1}`, then the unshared weights at indices `2, 3, 4` are positive. -/
theorem pos_pentagon_simplicialCoords_of_notMem_affineSpan :
    0 < simplicialCoords V {3, 4} p 2 ∧ 0 < simplicialCoords V {2, 4} p 3 ∧
      0 < simplicialCoords V {2, 3} p 4 :=
  ⟨pos_coord_of_notMem_affineSpan_zero_one (by decide) haff₃₄ hp₃₄ hp_not_aff
      (by intro j; fin_cases j <;> decide),
    pos_coord_of_notMem_affineSpan_zero_one (by decide) haff₂₄ hp₂₄ hp_not_aff
      (by intro j; fin_cases j <;> decide),
    pos_coord_of_notMem_affineSpan_zero_one (by decide) haff₂₃ hp₂₃ hp_not_aff
      (by intro j; fin_cases j <;> decide)⟩

include haff₃₄ haff₂₄ haff₂₃ hp₃₄ hp₂₄ hp₂₃ hp_not_aff in
/-- Kernel basis and independence theorem for pentagon triangular coordinates: under
`finrank ker = 2` and `p ∉ affineSpan ℝ {Vᵀ 0, Vᵀ 1}`, `![τ₁₂₄ - τ₁₂₃, τ₁₂₅ - τ₁₂₃]` is linearly
independent and spans `ker (gbcMatrix V)`, and `![τ₁₂₃, τ₁₂₄, τ₁₂₅]` is linearly and affinely
independent. -/
theorem span_ker_and_independent_pentagon_simplicialCoords
    (hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = 2) :
    LinearIndependent ℝ ![simplicialCoords V {2, 4} p - simplicialCoords V {3, 4} p,
        simplicialCoords V {2, 3} p - simplicialCoords V {3, 4} p] ∧
      Submodule.span ℝ {simplicialCoords V {2, 4} p - simplicialCoords V {3, 4} p,
          simplicialCoords V {2, 3} p - simplicialCoords V {3, 4} p} =
        LinearMap.ker (gbcMatrix V).mulVecLin ∧
      LinearIndependent ℝ ![simplicialCoords V {3, 4} p,
        simplicialCoords V {2, 4} p, simplicialCoords V {2, 3} p] ∧
      AffineIndependent ℝ ![simplicialCoords V {3, 4} p,
        simplicialCoords V {2, 4} p, simplicialCoords V {2, 3} p] := by
  obtain ⟨hpos2, hpos3, hpos4⟩ := pos_pentagon_simplicialCoords_of_notMem_affineSpan
    haff₃₄ haff₂₄ haff₂₃ hp₃₄ hp₂₄ hp₂₃ hp_not_aff
  have hz3_34 := simplicialCoords_apply_of_mem V {3, 4} p (j := 3) (by decide)
  have hz4_34 := simplicialCoords_apply_of_mem V {3, 4} p (j := 4) (by decide)
  have hz2_24 := simplicialCoords_apply_of_mem V {2, 4} p (j := 2) (by decide)
  have hz4_24 := simplicialCoords_apply_of_mem V {2, 4} p (j := 4) (by decide)
  have hz2_23 := simplicialCoords_apply_of_mem V {2, 3} p (j := 2) (by decide)
  have hz3_23 := simplicialCoords_apply_of_mem V {2, 3} p (j := 3) (by decide)
  let d₀ := simplicialCoords V {2, 4} p - simplicialCoords V {3, 4} p
  let d₁ := simplicialCoords V {2, 3} p - simplicialCoords V {3, 4} p
  have hli_d : LinearIndependent ℝ ![d₀, d₁] := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    have h3 := congr_fun hc 3; have h4 := congr_fun hc 4
    simp only [Fin.sum_univ_two, d₀, d₁, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
      Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul, hz3_34, hz4_34, hz4_24, hz3_23,
      sub_zero, sub_self, mul_zero, add_zero, zero_add] at h3 h4
    fin_cases i <;> [exact (mul_eq_zero.mp h3).resolve_right hpos3.ne';
      exact (mul_eq_zero.mp h4).resolve_right hpos4.ne']
  have hrange : Set.range ![d₀, d₁] = {d₀, d₁} := by
    ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨k, hk⟩ ↦ by fin_cases k <;> [exact Or.inl hk.symm; exact Or.inr hk.symm],
      by rintro (rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]⟩
  have hd₀_ker : d₀ ∈ LinearMap.ker (gbcMatrix V).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub,
      gbcMatrix_mulVec_simplicialCoords (by decide) (by decide) haff₂₄ p,
      gbcMatrix_mulVec_simplicialCoords (by decide) (by decide) haff₃₄ p, sub_self]
  have hd₁_ker : d₁ ∈ LinearMap.ker (gbcMatrix V).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub,
      gbcMatrix_mulVec_simplicialCoords (by decide) (by decide) haff₂₃ p,
      gbcMatrix_mulVec_simplicialCoords (by decide) (by decide) haff₃₄ p, sub_self]
  have hle : Submodule.span ℝ {d₀, d₁} ≤ LinearMap.ker (gbcMatrix V).mulVecLin := by
    rw [Submodule.span_le]; rintro x (rfl | rfl) <;> assumption
  have hfin : Module.finrank ℝ (Submodule.span ℝ {d₀, d₁}) = 2 := by
    rw [← hrange]; simpa using finrank_span_eq_card hli_d
  have hli_τ : LinearIndependent ℝ ![simplicialCoords V {3, 4} p,
      simplicialCoords V {2, 4} p, simplicialCoords V {2, 3} p] :=
    Fintype.linearIndependent_iff.mpr fun a ha i ↦ by
      have h2 := congr_fun ha 2; have h3 := congr_fun ha 3; have h4 := congr_fun ha 4
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, hz3_34, hz4_34, hz2_24, hz4_24,
        hz2_23, hz3_23, mul_zero, add_zero, zero_add] at h2 h3 h4
      fin_cases i
      · exact (mul_eq_zero.mp h2).resolve_right hpos2.ne'
      · exact (mul_eq_zero.mp h3).resolve_right hpos3.ne'
      · exact (mul_eq_zero.mp h4).resolve_right hpos4.ne'
  exact ⟨hli_d, Submodule.eq_of_le_of_finrank_eq hle (hfin.trans hker.symm), hli_τ,
    hli_τ.affineIndependent⟩

include haff₃₄ haff₂₄ haff₂₃ hp₃₄ hp₂₄ hp₂₃ hp_not_aff in
/-- Unique barycentric blending representation: every `w ∈ gbcSet V p` admits a unique
`c : Fin 2 → ℝ` with `0 ≤ c 0`, `0 ≤ c 1`, `c 0 + c 1 ≤ 1`, and
`w = (1 - c 0 - c 1) • τ₁₂₃ + c 0 • τ₁₂₄ + c 1 • τ₁₂₅`. -/
theorem existsUnique_pentagon_blending_coeffs
    (hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = 2)
    {w : Fin 5 → ℝ} (hw : w ∈ gbcSet V p) :
    ∃! c : Fin 2 → ℝ, 0 ≤ c 0 ∧ 0 ≤ c 1 ∧ c 0 + c 1 ≤ 1 ∧
      w = (1 - c 0 - c 1) • simplicialCoords V {3, 4} p +
        c 0 • simplicialCoords V {2, 4} p + c 1 • simplicialCoords V {2, 3} p := by
  let τ₁₂₃ := simplicialCoords V {3, 4} p; let τ₁₂₄ := simplicialCoords V {2, 4} p
  let τ₁₂₅ := simplicialCoords V {2, 3} p
  obtain ⟨hpos2, hpos3, hpos4⟩ := pos_pentagon_simplicialCoords_of_notMem_affineSpan
    haff₃₄ haff₂₄ haff₂₃ hp₃₄ hp₂₄ hp₂₃ hp_not_aff
  obtain ⟨hli, hspan, -, -⟩ := span_ker_and_independent_pentagon_simplicialCoords
    haff₃₄ haff₂₄ haff₂₃ hp₃₄ hp₂₄ hp₂₃ hp_not_aff hker
  rw [mem_gbcSet_iff] at hw
  have hdiff_ker : w - τ₁₂₃ ∈ Submodule.span ℝ {τ₁₂₄ - τ₁₂₃, τ₁₂₅ - τ₁₂₃} := by
    rw [hspan, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub,
      hw.gbcMatrix_mulVec_eq, gbcMatrix_mulVec_simplicialCoords (by decide) (by decide) haff₃₄ p,
      sub_self]
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hdiff_ker; let c : Fin 2 → ℝ := ![a, b]
  have hw_eq : w = (1 - c 0 - c 1) • τ₁₂₃ + c 0 • τ₁₂₄ + c 1 • τ₁₂₅ := by
    calc w = τ₁₂₃ + (w - τ₁₂₃) := by abel
      _ = τ₁₂₃ + (c 0 • (τ₁₂₄ - τ₁₂₃) + c 1 • (τ₁₂₅ - τ₁₂₃)) := by simp [c, hab]
      _ = (1 - c 0 - c 1) • τ₁₂₃ + c 0 • τ₁₂₄ + c 1 • τ₁₂₅ := by
        ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hw2 : w 2 = (1 - c 0 - c 1) * τ₁₂₃ 2 := by
    have hz2_24 := simplicialCoords_apply_of_mem V {2, 4} p (j := 2) (by decide)
    have hz2_23 := simplicialCoords_apply_of_mem V {2, 3} p (j := 2) (by decide)
    simpa [τ₁₂₃, τ₁₂₄, τ₁₂₅, hz2_24, hz2_23] using congr_fun hw_eq 2
  have hw3 : w 3 = c 0 * τ₁₂₄ 3 := by
    have hz3_34 := simplicialCoords_apply_of_mem V {3, 4} p (j := 3) (by decide)
    have hz3_23 := simplicialCoords_apply_of_mem V {2, 3} p (j := 3) (by decide)
    simpa [τ₁₂₃, τ₁₂₄, τ₁₂₅, hz3_34, hz3_23] using congr_fun hw_eq 3
  have hw4 : w 4 = c 1 * τ₁₂₅ 4 := by
    have hz4_34 := simplicialCoords_apply_of_mem V {3, 4} p (j := 4) (by decide)
    have hz4_24 := simplicialCoords_apply_of_mem V {2, 4} p (j := 4) (by decide)
    simpa [τ₁₂₃, τ₁₂₄, τ₁₂₅, hz4_34, hz4_24] using congr_fun hw_eq 4
  refine ⟨c, ⟨nonneg_of_mul_nonneg_left (hw3 ▸ hw.apply_nonneg 3) hpos3,
    nonneg_of_mul_nonneg_left (hw4 ▸ hw.apply_nonneg 4) hpos4,
    by linarith [nonneg_of_mul_nonneg_left (hw2 ▸ hw.apply_nonneg 2) hpos2], hw_eq⟩,
    fun c' ⟨_, _, _, hw_eq'⟩ ↦ ?_⟩
  have hzero : ∑ k : Fin 2, (c' k - c k) • ![τ₁₂₄ - τ₁₂₃, τ₁₂₅ - τ₁₂₃] k = 0 := by
    rw [Fin.sum_univ_two]; ext j; have hj := congr_fun (hw_eq'.symm.trans hw_eq) j
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj ⊢; linarith
  ext k; exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ hzero k)

include haff₃₄ haff₂₄ haff₂₃ hp₃₄ hp₂₄ hp₂₃ hp_not_aff in
/-- Triangular convex-hull blending and dimension theorem on a pentagon: under `finrank ker = 2` and
`p ∉ affineSpan ℝ {Vᵀ 0, Vᵀ 1}` in `{3, 4}ᶜ ∩ {2, 4}ᶜ ∩ {2, 3}ᶜ`, `gbcSet V p = convexHull ℝ
{τ₁₂₃, τ₁₂₄, τ₁₂₅}` and `Module.finrank ℝ (vectorSpan ℝ (gbcSet V p)) = 2`. -/
theorem gbcSet_pentagon_eq_convexHull_three_triangles
    (hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = 2) :
    gbcSet V p = convexHull ℝ
        {simplicialCoords V {3, 4} p, simplicialCoords V {2, 4} p, simplicialCoords V {2, 3} p} ∧
      Module.finrank ℝ (vectorSpan ℝ (gbcSet V p)) = 2 := by
  let τ₁₂₃ := simplicialCoords V {3, 4} p; let τ₁₂₄ := simplicialCoords V {2, 4} p
  let τ₁₂₅ := simplicialCoords V {2, 3} p; let S : Set (Fin 5 → ℝ) := {τ₁₂₃, τ₁₂₄, τ₁₂₅}
  have hfeas₃₄ := mem_gbcSet_iff.mpr
    ((isFeasibleGbc_simplicialCoords_iff (by decide) (by decide) haff₃₄ p).mpr hp₃₄)
  have hfeas₂₄ := mem_gbcSet_iff.mpr
    ((isFeasibleGbc_simplicialCoords_iff (by decide) (by decide) haff₂₄ p).mpr hp₂₄)
  have hfeas₂₃ := mem_gbcSet_iff.mpr
    ((isFeasibleGbc_simplicialCoords_iff (by decide) (by decide) haff₂₃ p).mpr hp₂₃)
  have hconv : gbcSet V p = convexHull ℝ S := by
    refine Set.Subset.antisymm (fun w hw ↦ ?_) (convexHull_min ?_ (convex_gbcSet V p))
    · obtain ⟨c, ⟨hc0, hc1, hcsum, rfl⟩, -⟩ := existsUnique_pentagon_blending_coeffs
        haff₃₄ haff₂₄ haff₂₃ hp₃₄ hp₂₄ hp₂₃ hp_not_aff hker hw
      have h1_mem : τ₁₂₃ ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
      have h2_mem : τ₁₂₄ ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
      have h3_mem : τ₁₂₅ ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
      rcases eq_or_lt_of_le (add_nonneg hc0 hc1) with hs0 | hs_pos
      · have hc0_z : c 0 = 0 := by linarith
        have hc1_z : c 1 = 0 := by linarith
        simpa [hc0_z, hc1_z, τ₁₂₃, S] using h1_mem
      · let s := c 0 + c 1
        have hs_add : c 0 / s + c 1 / s = 1 := by rw [← add_div, div_self hs_pos.ne']
        have hq := (convex_convexHull ℝ S) h2_mem h3_mem (div_nonneg hc0 hs_pos.le)
          (div_nonneg hc1 hs_pos.le) hs_add
        convert (convex_convexHull ℝ S) h1_mem hq (a := 1 - s) (b := s) (by linarith) hs_pos.le
          (by ring) using 1
        ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, s]
        field_simp [hs_pos.ne']; ring
    · rintro x (rfl | rfl | rfl) <;> assumption
  have hspan := (span_ker_and_independent_pentagon_simplicialCoords
    haff₃₄ haff₂₄ haff₂₃ hp₃₄ hp₂₄ hp₂₃ hp_not_aff hker).2.1
  have hker_le : LinearMap.ker (gbcMatrix V).mulVecLin ≤ vectorSpan ℝ (gbcSet V p) := by
    rw [← hspan, Submodule.span_le]; rintro x (rfl | rfl)
    · exact vsub_mem_vectorSpan ℝ hfeas₂₄ hfeas₃₄
    · exact vsub_mem_vectorSpan ℝ hfeas₂₃ hfeas₃₄
  exact ⟨hconv, by rw [le_antisymm (vectorSpan_gbcSet_le_ker V p) hker_le, hker]⟩

end GeneralPentagon

/-- Boundary collapse at vertex `v₀ = pentagonMatrix.transpose 0`: `v₀` lies in `{3, 4}ᶜ`,
`{2, 4}ᶜ`, `{2, 3}ᶜ` and `gbcSet pentagonMatrix v₀` equals their convex hull (singleton), while
`τ₁₂₃ = τ₁₂₄ = τ₁₂₅` are not linearly independent. -/
theorem pentagonMatrix_vertex_zero_collapse :
    let v₀ := pentagonMatrix.transpose 0
    v₀ ∈ convexHull ℝ (pentagonMatrix.transpose '' (({3, 4}ᶜ : Finset (Fin 5)) : Set (Fin 5))) ∧
      v₀ ∈ convexHull ℝ (pentagonMatrix.transpose '' (({2, 4}ᶜ : Finset (Fin 5)) : Set (Fin 5))) ∧
      v₀ ∈ convexHull ℝ (pentagonMatrix.transpose '' (({2, 3}ᶜ : Finset (Fin 5)) : Set (Fin 5))) ∧
      simplicialCoords pentagonMatrix {3, 4} v₀ = ![1, 0, 0, 0, 0] ∧
      simplicialCoords pentagonMatrix {2, 4} v₀ = ![1, 0, 0, 0, 0] ∧
      simplicialCoords pentagonMatrix {2, 3} v₀ = ![1, 0, 0, 0, 0] ∧
      ¬ LinearIndependent ℝ ![simplicialCoords pentagonMatrix {3, 4} v₀,
          simplicialCoords pentagonMatrix {2, 4} v₀, simplicialCoords pentagonMatrix {2, 3} v₀] ∧
      gbcSet pentagonMatrix v₀ = convexHull ℝ
        {simplicialCoords pentagonMatrix {3, 4} v₀, simplicialCoords pentagonMatrix {2, 4} v₀,
          simplicialCoords pentagonMatrix {2, 3} v₀} := by
  let v₀ := pentagonMatrix.transpose 0
  have hsol : ∀ Z : Finset (Fin 5), (0 : Fin 5) ∉ Z →
      IsSimplicialSol pentagonMatrix Z v₀ ![1, 0, 0, 0, 0] := fun Z h0Z ↦
    isSimplicialSol_iff.mpr ⟨⟨funext fun k ↦ by fin_cases k <;> simp [v₀],
      by norm_num [Fin.sum_univ_five]⟩, fun j hj ↦ by fin_cases j <;> simp_all⟩
  have h34 := (eq_simplicialCoords_of_isSimplicialSol (by decide) (by decide)
    (affineIndependent_pentagonMatrix_of_card_eq_two (by decide)) (hsol {3, 4} (by decide))).symm
  have h24 := (eq_simplicialCoords_of_isSimplicialSol (by decide) (by decide)
    (affineIndependent_pentagonMatrix_of_card_eq_two (by decide)) (hsol {2, 4} (by decide))).symm
  have h23 := (eq_simplicialCoords_of_isSimplicialSol (by decide) (by decide)
    (affineIndependent_pentagonMatrix_of_card_eq_two (by decide)) (hsol {2, 3} (by decide))).symm
  have hnn : (0 : Fin 5 → ℝ) ≤ ![1, 0, 0, 0, 0] := fun j ↦ by fin_cases j <;> simp
  have hp34 := (nonneg_simplicialCoords_iff_mem_convexHull (by decide) (by decide)
    (affineIndependent_pentagonMatrix_of_card_eq_two (by decide)) v₀).mp (h34.symm ▸ hnn)
  have hp24 := (nonneg_simplicialCoords_iff_mem_convexHull (by decide) (by decide)
    (affineIndependent_pentagonMatrix_of_card_eq_two (by decide)) v₀).mp (h24.symm ▸ hnn)
  have hp23 := (nonneg_simplicialCoords_iff_mem_convexHull (by decide) (by decide)
    (affineIndependent_pentagonMatrix_of_card_eq_two (by decide)) v₀).mp (h23.symm ▸ hnn)
  have hnot_li : ¬ LinearIndependent ℝ ![simplicialCoords pentagonMatrix {3, 4} v₀,
      simplicialCoords pentagonMatrix {2, 4} v₀, simplicialCoords pentagonMatrix {2, 3} v₀] :=
    fun hli ↦ by
      have hinj := hli.injective (a₁ := (0 : Fin 3)) (a₂ := 1) (by simp [h34, h24])
      norm_num at hinj
  have hfr : v₀ ∈ frontier (vertexPolytope pentagonMatrix) := by
    rw [(isClosed_vertexPolytope pentagonMatrix).frontier_eq]
    refine ⟨column_mem_vertexPolytope pentagonMatrix 0, fun hint ↦ ?_⟩
    obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    let r : Fin 2 → ℝ := ![2 + ε / 2, 0]
    have hr_ball : r ∈ Metric.ball v₀ ε := Metric.mem_ball.mpr ((dist_pi_lt_iff hε_pos).mpr
      fun i ↦ by fin_cases i <;> (simp [r, v₀, abs_of_pos hε_pos]; linarith))
    obtain ⟨w, hw⟩ := (mem_vertexPolytope_iff_gbcSet_nonempty pentagonMatrix r).mp (hball hr_ball)
    rw [mem_gbcSet_iff] at hw; have hr0 := congr_fun hw.mulVec_eq 0
    have hsum := hw.sum_eq_one; rw [Fin.sum_univ_five] at hsum
    simp only [pentagonMatrix_mulVec_apply, r, Matrix.cons_val_zero] at hr0
    linarith [hw.apply_nonneg 1, hw.apply_nonneg 2, hw.apply_nonneg 3, hw.apply_nonneg 4]
  have hsub := (finrank_vectorSpan_gbcSet_eq_zero_of_frontier_fin_two (by decide)
    finrank_ker_gbcMatrix_pentagonMatrix injective_transpose_pentagonMatrix
    column_mem_extremePoints_pentagonMatrix hfr).1
  have hfeas : (![1, 0, 0, 0, 0] : Fin 5 → ℝ) ∈ gbcSet pentagonMatrix v₀ :=
    mem_gbcSet_iff.mpr (isFeasibleGbc_iff_gbcMatrix.mpr
      ⟨(isSimplicialSol_iff_gbcMatrix.mp (hsol {3, 4} (by decide))).1, hnn⟩)
  have hconv : gbcSet pentagonMatrix v₀ = convexHull ℝ
      {simplicialCoords pentagonMatrix {3, 4} v₀, simplicialCoords pentagonMatrix {2, 4} v₀,
        simplicialCoords pentagonMatrix {2, 3} v₀} := by
    rw [h34, h24, h23, Set.pair_eq_singleton, Set.pair_eq_singleton, convexHull_singleton]
    exact Set.eq_singleton_iff_unique_mem.mpr ⟨hfeas, fun w hw ↦ hsub hw hfeas⟩
  exact ⟨hp34, hp24, hp23, h34, h24, h23, hnot_li, hconv⟩

/-- Interior point `(5/4, 1)` of `vertexPolytope pentagonMatrix` inside `{3, 4}ᶜ`, `{2, 4}ᶜ`,
`{2, 3}ᶜ` and outside `affineSpan ℝ {v₀, v₁}`. -/
noncomputable def pentagonNearEdgePoint : Fin 2 → ℝ := ![5 / 4, 1]
theorem pentagonNearEdgePoint_def : pentagonNearEdgePoint = ![5 / 4, 1] := by rfl
@[simp, grind =] theorem pentagonNearEdgePoint_apply (i : Fin 2) :
    pentagonNearEdgePoint i = ![5 / 4, 1] i := by rfl

/-- Concrete interior instantiation of pentagon triangular blending on `pentagonMatrix` at
`pentagonNearEdgePoint = (5/4, 1)`. -/
theorem gbcSet_pentagonMatrix_pentagonNearEdgePoint :
    pentagonNearEdgePoint ∈ interior (vertexPolytope pentagonMatrix) ∧
      pentagonNearEdgePoint ∉ affineSpan ℝ
        ({pentagonMatrix.transpose 0, pentagonMatrix.transpose 1} : Set (Fin 2 → ℝ)) ∧
      pentagonNearEdgePoint ∈ convexHull ℝ
        (pentagonMatrix.transpose '' (({3, 4}ᶜ : Finset (Fin 5)) : Set (Fin 5))) ∧
      pentagonNearEdgePoint ∈ convexHull ℝ
        (pentagonMatrix.transpose '' (({2, 4}ᶜ : Finset (Fin 5)) : Set (Fin 5))) ∧
      pentagonNearEdgePoint ∈ convexHull ℝ
        (pentagonMatrix.transpose '' (({2, 3}ᶜ : Finset (Fin 5)) : Set (Fin 5))) ∧
      LinearIndependent ℝ ![simplicialCoords pentagonMatrix {3, 4} pentagonNearEdgePoint,
        simplicialCoords pentagonMatrix {2, 4} pentagonNearEdgePoint,
        simplicialCoords pentagonMatrix {2, 3} pentagonNearEdgePoint] ∧
      gbcSet pentagonMatrix pentagonNearEdgePoint = convexHull ℝ
        {simplicialCoords pentagonMatrix {3, 4} pentagonNearEdgePoint,
          simplicialCoords pentagonMatrix {2, 4} pentagonNearEdgePoint,
          simplicialCoords pentagonMatrix {2, 3} pentagonNearEdgePoint} ∧
      Module.finrank ℝ (vectorSpan ℝ (gbcSet pentagonMatrix pentagonNearEdgePoint)) = 2 := by
  have hint : pentagonNearEdgePoint ∈ interior (vertexPolytope pentagonMatrix) := by
    let U : Set (Fin 2 → ℝ) := {q | 1 < q 0 ∧ q 0 < 11 / 8 ∧ 3 / 4 < q 1 ∧ q 1 < 9 / 8}
    have hU_open : IsOpen U := (isOpen_lt continuous_const (continuous_apply 0)).inter
      ((isOpen_lt (continuous_apply 0) continuous_const).inter
        ((isOpen_lt continuous_const (continuous_apply 1)).inter
          (isOpen_lt (continuous_apply 1) continuous_const)))
    refine interior_maximal (fun q hq ↦ ?_) hU_open (by norm_num [U])
    rcases hq with ⟨hq0_lo, hq0_hi, hq1_lo, hq1_hi⟩
    let w : Fin 5 → ℝ := ![q 0 - 1, (4 - 2 * q 0 + q 1) / 4, 0, 0, (4 - 2 * q 0 - q 1) / 4]
    refine (isFeasibleGbc_iff.mpr ⟨⟨funext fun k ↦ by fin_cases k <;> (simp [w]; ring),
      by simp [Fin.sum_univ_five, w]; ring⟩, fun j ↦ by fin_cases j <;> simp [w] <;> linarith⟩ :
      IsFeasibleGbc pentagonMatrix q w).mem_vertexPolytope
  have hnot_aff : pentagonNearEdgePoint ∉ affineSpan ℝ
      ({pentagonMatrix.transpose 0, pentagonMatrix.transpose 1} : Set (Fin 2 → ℝ)) := by
    intro hmem
    let L : AffineSubspace ℝ (Fin 2 → ℝ) :=
      { carrier := {q | 2 * q 0 + q 1 = 4}
        smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ ↦ by
          change 2 * p₁ 0 + p₁ 1 = 4 at hp₁; change 2 * p₂ 0 + p₂ 1 = 4 at hp₂
          change 2 * p₃ 0 + p₃ 1 = 4 at hp₃
          have hsub12 : 2 * (p₁ 0 - p₂ 0) + (p₁ 1 - p₂ 1) = 0 := by linarith
          calc 2 * (c * (p₁ 0 - p₂ 0) + p₃ 0) + (c * (p₁ 1 - p₂ 1) + p₃ 1)
              = c * (2 * (p₁ 0 - p₂ 0) + (p₁ 1 - p₂ 1)) + (2 * p₃ 0 + p₃ 1) := by ring
            _ = 4 := by rw [hsub12, hp₃]; ring }
    have hsub : affineSpan ℝ ({pentagonMatrix.transpose 0, pentagonMatrix.transpose 1} :
        Set (Fin 2 → ℝ)) ≤ L := by
      rw [affineSpan_le]; rintro q (rfl | rfl) <;> (change 2 * _ + _ = 4; simp; norm_num)
    have hpL : 2 * pentagonNearEdgePoint 0 + pentagonNearEdgePoint 1 = 4 := hsub hmem
    simp at hpL; norm_num at hpL
  have haff₃₄ := affineIndependent_pentagonMatrix_of_card_eq_two (Z := {3, 4}) (by decide)
  have haff₂₄ := affineIndependent_pentagonMatrix_of_card_eq_two (Z := {2, 4}) (by decide)
  have haff₂₃ := affineIndependent_pentagonMatrix_of_card_eq_two (Z := {2, 3}) (by decide)
  have h34 := eq_simplicialCoords_of_isSimplicialSol (by decide) (by decide) haff₃₄
    (p := pentagonNearEdgePoint) (σ := ![13 / 28, 13 / 28, 1 / 14, 0, 0])
    (isSimplicialSol_iff.mpr ⟨⟨funext fun k ↦ by fin_cases k <;> (simp; norm_num),
      by norm_num [Fin.sum_univ_five]⟩, fun j hj ↦ by fin_cases j <;> simp_all⟩)
  have h24 := eq_simplicialCoords_of_isSimplicialSol (by decide) (by decide) haff₂₄
    (p := pentagonNearEdgePoint) (σ := ![5 / 12, 19 / 36, 0, 1 / 18, 0])
    (isSimplicialSol_iff.mpr ⟨⟨funext fun k ↦ by fin_cases k <;> (simp; norm_num),
      by norm_num [Fin.sum_univ_five]⟩, fun j hj ↦ by fin_cases j <;> simp_all⟩)
  have h23 := eq_simplicialCoords_of_isSimplicialSol (by decide) (by decide) haff₂₃
    (p := pentagonNearEdgePoint) (σ := ![1 / 4, 5 / 8, 0, 0, 1 / 8])
    (isSimplicialSol_iff.mpr ⟨⟨funext fun k ↦ by fin_cases k <;> (simp; norm_num),
      by norm_num [Fin.sum_univ_five]⟩, fun j hj ↦ by fin_cases j <;> simp_all⟩)
  have hp34 := (nonneg_simplicialCoords_iff_mem_convexHull (by decide) (by decide) haff₃₄
    pentagonNearEdgePoint).mp (h34 ▸ fun j ↦ by fin_cases j <;> norm_num)
  have hp24 := (nonneg_simplicialCoords_iff_mem_convexHull (by decide) (by decide) haff₂₄
    pentagonNearEdgePoint).mp (h24 ▸ fun j ↦ by fin_cases j <;> norm_num)
  have hp23 := (nonneg_simplicialCoords_iff_mem_convexHull (by decide) (by decide) haff₂₃
    pentagonNearEdgePoint).mp (h23 ▸ fun j ↦ by fin_cases j <;> norm_num)
  have hspan := span_ker_and_independent_pentagon_simplicialCoords haff₃₄ haff₂₄ haff₂₃
    hp34 hp24 hp23 hnot_aff finrank_ker_gbcMatrix_pentagonMatrix
  have hbl := gbcSet_pentagon_eq_convexHull_three_triangles haff₃₄ haff₂₄ haff₂₃
    hp34 hp24 hp23 hnot_aff finrank_ker_gbcMatrix_pentagonMatrix
  exact ⟨hint, hnot_aff, hp34, hp24, hp23, hspan.2.2.1, hbl.1, hbl.2⟩

end PentagonBlending

end Papers.arxiv_2306_00710
