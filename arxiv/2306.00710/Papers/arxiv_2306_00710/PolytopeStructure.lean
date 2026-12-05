module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fabio V. Difonzo, "Set-Valued Analysis of
Generalized Barycentric Coordinates and Their Geometric Properties", arXiv:2306.00710 (v1),
https://arxiv.org/abs/2306.00710. Original paper copyright (c) 2023 Fabio V. Difonzo, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See Papers/arxiv_2306_00710/README.md. -/

public import Mathlib.Analysis.Convex.Intrinsic
public import Papers.arxiv_2306_00710.Setting

import PaperLib.Geometry.Convex.MinkowskiCaratheodory
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.OpenSimplex

/-!
# Polytope Structure and Simplicial Extreme Points of Generalized Barycentric Coordinates

Formalizes Section 3 (`Geometric structure of Λ(p) and Γ(p)`) of Fabio V.
Difonzo, *Set-Valued Analysis of Generalized Barycentric Coordinates and Their Geometric
Properties* (`arXiv:2306.00710v1`) for $V : \mathrm{Matrix}\;(\mathrm{Fin}\;d)\;(\mathrm{Fin}\;n)\;
\mathbb{R}$ ($d < n$, $\dim \ker [V; \mathbf{1}^\top] = n - d - 1$): circular zero sets
$\mathcal{I}_i \pmod n$, stacked simplicial systems and four-way invertibility, extreme-point
characterization of $\Lambda(p)$, polytopality and dimension bounds $\le n - d - 1$ for
$\Lambda(p)$ and $\Gamma(p)$, $(n - d)$-vertex Carathéodory representations, boundary zero-dimension
criteria and the 3D square-pyramid counterexample (`Papers.arxiv_2306_00710.pyramidMatrix`), and
the rational
general-position pentagon counterexample (`Papers.arxiv_2306_00710.pentagonMatrix`) paired with
repaired simplicial
convex-hull theorems.

## Main declarations

- `Papers.arxiv_2306_00710.cyclicZeroSet`, `Papers.arxiv_2306_00710.zeroDiagMatrix`,
  `Papers.arxiv_2306_00710.IsSimplicialSol`,
  `Papers.arxiv_2306_00710.simplicialSquareMatrix`,
  `Papers.arxiv_2306_00710.tfae_simplicialSquareMatrix`,
  `Papers.arxiv_2306_00710.simplicialCoords`,
  `Papers.arxiv_2306_00710.cyclicSimplicialCoords`,
  `Papers.arxiv_2306_00710.isFeasibleGbc_simplicialCoords_iff`,
  `Papers.arxiv_2306_00710.pos_simplicialCoords_iff_mem_intrinsicInterior`,
  `Papers.arxiv_2306_00710.simplicialCoords_mem_extremePoints_gbcSet`,
  `Papers.arxiv_2306_00710.mem_extremePoints_gbcSet_iff_exists_simplicialCoords`,
  `Papers.arxiv_2306_00710.finite_extremePoints_gbcSet`,
  `Papers.arxiv_2306_00710.isPolytope_gbcSet`,
  `Papers.arxiv_2306_00710.finrank_vectorSpan_gbcSet_le`,
  `Papers.arxiv_2306_00710.isPolytope_reducedGbcSet`,
  `Papers.arxiv_2306_00710.finrank_vectorSpan_reducedGbcSet_eq_gbcSet`,
  `Papers.arxiv_2306_00710.compact_convex_gbcSet_and_reducedGbcSet`,
  `Papers.arxiv_2306_00710.exists_finset_card_le_sub_mem_convexHull_gbcSet`,
  `Papers.arxiv_2306_00710.facet_reducing_of_supporting_functional`,
  `Papers.arxiv_2306_00710.gbcSet_subsingleton_of_supporting_functional`,
  `Papers.arxiv_2306_00710.finrank_vectorSpan_gbcSet_eq_zero_of_frontier_fin_two`,
  `Papers.arxiv_2306_00710.pyramidMatrix`,
  `Papers.arxiv_2306_00710.pyramidBaseCenter`,
  `Papers.arxiv_2306_00710.finrank_vectorSpan_gbcSet_pyramidBaseCenter`,
  `Papers.arxiv_2306_00710.exists_not_existsUnique_isSimplicialSol_pyramidMatrix`,
  `Papers.arxiv_2306_00710.pentagonMatrix`,
  `Papers.arxiv_2306_00710.pentagonZeroExtreme`,
  `Papers.arxiv_2306_00710.forall_not_nonneg_cyclicSimplicialCoords_pentagon_zero`,
  `Papers.arxiv_2306_00710.ncard_extremePoints_gbcSet_pentagon_zero`,
  `Papers.arxiv_2306_00710.not_exists_card_le_three_convexHull_eq_gbcSet_pentagon_zero`,
  `Papers.arxiv_2306_00710.disproof_thm_LambdaConvVertices`,
  `Papers.arxiv_2306_00710.gbcSet_eq_convexHull_feasible_simplicialCoords`,
  `Papers.arxiv_2306_00710.exists_simplicial_finset_card_le_sub_mem_convexHull`,
  `Papers.arxiv_2306_00710.exists_cyclic_finset_gbcSet_eq_convexHull_of_codim_one`.

## Source correspondence

Source: `setValuedAnalysisBC_3.tex` (`arXiv:2306.00710v1`,
Section 3 `\label{sec:geomProp}`, lines 172–253).

- `\label{prop:polytopes}` (lines 177–193): `Papers.arxiv_2306_00710.isPolytope_gbcSet`,
  `Papers.arxiv_2306_00710.finrank_vectorSpan_gbcSet_le`,
  `Papers.arxiv_2306_00710.isPolytope_reducedGbcSet`,
  `Papers.arxiv_2306_00710.finrank_vectorSpan_reducedGbcSet_eq_gbcSet`,
  `Papers.arxiv_2306_00710.finrank_vectorSpan_reducedGbcSet_le`.
- `\label{rem:polytopes}` (lines 195–198):
  `Papers.arxiv_2306_00710.exists_finset_card_le_sub_mem_convexHull_gbcSet`,
  `Papers.arxiv_2306_00710.facet_reducing_of_supporting_functional`,
  `Papers.arxiv_2306_00710.gbcSet_subsingleton_of_supporting_functional`,
  `Papers.arxiv_2306_00710.finrank_vectorSpan_gbcSet_eq_zero_of_frontier_fin_two`,
  `Papers.arxiv_2306_00710.pyramidMatrix`,
  `Papers.arxiv_2306_00710.pyramidBaseCenter_mem_frontier_vertexPolytope`,
  `Papers.arxiv_2306_00710.finrank_vectorSpan_gbcSet_pyramidBaseCenter`.
- Section 3 Corollary (lines 200–205):
  `Papers.arxiv_2306_00710.compact_convex_gbcSet_and_reducedGbcSet`.
- `\label{eq:VISigma}` (lines 208–228): `Papers.arxiv_2306_00710.cyclicZeroSet`,
  `Papers.arxiv_2306_00710.card_cyclicZeroSet`,
  `Papers.arxiv_2306_00710.zeroDiagMatrix`, `Papers.arxiv_2306_00710.IsSimplicialSol`,
  `Papers.arxiv_2306_00710.simplicialSquareMatrix`,
  `Papers.arxiv_2306_00710.tfae_simplicialSquareMatrix`,
  `Papers.arxiv_2306_00710.simplicialCoords`, `Papers.arxiv_2306_00710.cyclicSimplicialCoords`,
  `Papers.arxiv_2306_00710.simplicialCoords_apply_of_mem`,
  `Papers.arxiv_2306_00710.isFeasibleGbc_simplicialCoords_iff`,
  `Papers.arxiv_2306_00710.pos_simplicialCoords_iff_mem_intrinsicInterior`,
  `Papers.arxiv_2306_00710.exists_not_existsUnique_isSimplicialSol_pyramidMatrix`.
- `\label{thm:LambdaConvVertices}` (lines 230–252):
  `Papers.arxiv_2306_00710.simplicialCoords_mem_extremePoints_gbcSet`,
  `Papers.arxiv_2306_00710.mem_extremePoints_gbcSet_iff_exists_simplicialCoords`,
  `Papers.arxiv_2306_00710.finite_extremePoints_gbcSet`,
  `Papers.arxiv_2306_00710.pentagonMatrix`, `Papers.arxiv_2306_00710.pentagonZeroExtreme`,
  `Papers.arxiv_2306_00710.forall_not_nonneg_cyclicSimplicialCoords_pentagon_zero`,
  `Papers.arxiv_2306_00710.ncard_extremePoints_gbcSet_pentagon_zero`,
  `Papers.arxiv_2306_00710.not_exists_card_le_three_convexHull_eq_gbcSet_pentagon_zero`,
  `Papers.arxiv_2306_00710.disproof_thm_LambdaConvVertices`,
  `Papers.arxiv_2306_00710.gbcSet_eq_convexHull_feasible_simplicialCoords`,
  `Papers.arxiv_2306_00710.exists_simplicial_finset_card_le_sub_mem_convexHull`,
  `Papers.arxiv_2306_00710.exists_cyclic_finset_gbcSet_eq_convexHull_of_codim_one`.

## Formalization Notes

- **Remark 3.2 (line 196, `arXiv:2306.00710v1`)**: Claims $\dim \Lambda(p) = 0$ on all of
  $\partial P$; the facet-reducing property
  (`Papers.arxiv_2306_00710.facet_reducing_of_supporting_functional`) yields $\dim \Lambda(p) = 0$
  on affinely independent supporting faces and across $\partial P$ for planar polygons ($d = 2$)
  with distinct extreme-point columns, but the claim fails on non-simplicial facets in $d \ge 3$
  (`Papers.arxiv_2306_00710.finrank_vectorSpan_gbcSet_pyramidBaseCenter`).
- **Lines 212 and 224–227 (`arXiv:2306.00710v1`)**: Line 212 writes $n + 1 \equiv n$ for
  modulo-$n$ indexing; line 224 claims $\dim \ker [V; \mathbf{1}^\top] = n - d - 1$ alone makes
  `\label{eq:VISigma}` invertible for all $i$, refuted on `Papers.arxiv_2306_00710.pyramidMatrix`
  at $i = 4$
  (`Papers.arxiv_2306_00710.exists_not_existsUnique_isSimplicialSol_pyramidMatrix`); strict
  positivity on $Z^c$
  characterizes $p \in \mathrm{relint}\,\mathrm{conv}\{v_j : j \notin Z\}$.
- **Theorem 3.4 (`\label{thm:LambdaConvVertices}`, lines 230–252, `arXiv:2306.00710v1`)**: Claims
  $\Lambda(p) = \mathrm{conv}\{\sigma^i(p) : i \in I(p)\}$ with $|I(p)| = n - d$ and circular
  $\sigma^i(p) \ge 0$ (abstract line 109 states $\le n - d - 1$ vertices). At $p = 0 \in
  \mathrm{int}(P)$ for `Papers.arxiv_2306_00710.pentagonMatrix`, no circular $\sigma^i(0)$ is
  nonnegative and $\Lambda(0)$ has $5 > 3 = n - d$ extreme points
  (`Papers.arxiv_2306_00710.disproof_thm_LambdaConvVertices`); repaired by
  `Papers.arxiv_2306_00710.gbcSet_eq_convexHull_feasible_simplicialCoords`,
  `Papers.arxiv_2306_00710.exists_simplicial_finset_card_le_sub_mem_convexHull`, and
  `Papers.arxiv_2306_00710.exists_cyclic_finset_gbcSet_eq_convexHull_of_codim_one`. -/

public section

open Function Matrix Set Finset
open scoped Affine BigOperators

namespace Papers.arxiv_2306_00710

open Convex

/-! ### 1. Simplicial linear systems and simplicial barycentric coordinates -/

section SimplicialSystem

variable {d n : ℕ}

/-- Circularly contiguous zero-index subset `{i, i + 1, …, i + (n - d - 2)} mod n ⊆ Fin n`. -/
def cyclicZeroSet (n d : ℕ) (i : Fin n) : Finset (Fin n) :=
  (Finset.range (n - d - 1)).image fun k ↦ ⟨(i.val + k) % n, Nat.mod_lt _ i.pos⟩
theorem cyclicZeroSet_def (n d : ℕ) (i : Fin n) : cyclicZeroSet n d i =
    (Finset.range (n - d - 1)).image fun k ↦ ⟨(i.val + k) % n, Nat.mod_lt _ i.pos⟩ := by rfl
@[simp, grind =] theorem mem_cyclicZeroSet_iff {i j : Fin n} :
    j ∈ cyclicZeroSet n d i ↔ ∃ k < n - d - 1, (i.val + k) % n = j.val := by
  simp [cyclicZeroSet, Fin.ext_iff]

/-- When `d < n`, `cyclicZeroSet n d i` has cardinality `n - d - 1`. -/
theorem card_cyclicZeroSet (hnd : d < n) (i : Fin n) : (cyclicZeroSet n d i).card = n - d - 1 := by
  have hmod : ∀ a < 2 * n, a % n = if a < n then a else a - n := fun a ha ↦ by
    split_ifs with hlt <;> [exact Nat.mod_eq_of_lt hlt;
      exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))]
  rw [cyclicZeroSet_def, Finset.card_image_of_injOn, Finset.card_range]
  intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
  have hval : (i.val + k₁) % n = (i.val + k₂) % n := congr_arg Fin.val heq
  rw [hmod (i.val + k₁) (by omega), hmod (i.val + k₂) (by omega)] at hval
  split_ifs at hval <;> omega

/-- When `n - d - 1 = 1` (in particular `n = d + 2`), `cyclicZeroSet n d i` equals `{i}`. -/
theorem cyclicZeroSet_eq_singleton_of_sub_eq_one (h : n - d - 1 = 1) (i : Fin n) :
    cyclicZeroSet n d i = {i} := by
  ext j; simp [mem_cyclicZeroSet_iff, h, Nat.mod_eq_of_lt i.isLt, Fin.ext_iff, eq_comm]

/-- Diagonal `n × n` selector matrix with `1` in diagonal entries `j ∈ Z` and `0` elsewhere. -/
def zeroDiagMatrix (Z : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun j ↦ if j ∈ Z then 1 else 0
theorem zeroDiagMatrix_def (Z : Finset (Fin n)) :
    zeroDiagMatrix Z = Matrix.diagonal fun j ↦ if j ∈ Z then 1 else 0 := by rfl
@[simp, grind =] theorem zeroDiagMatrix_apply (Z : Finset (Fin n)) (j k : Fin n) :
    zeroDiagMatrix Z j k = if j = k then (if j ∈ Z then 1 else 0) else 0 := by
  simp [zeroDiagMatrix, Matrix.diagonal_apply]
@[simp, grind =] theorem zeroDiagMatrix_mulVec_apply (Z : Finset (Fin n)) (σ : Fin n → ℝ)
    (j : Fin n) : (zeroDiagMatrix Z *ᵥ σ) j = if j ∈ Z then σ j else 0 := by
  rw [zeroDiagMatrix_def, Matrix.mulVec_diagonal]; split_ifs <;> ring
@[simp, grind =] theorem zeroDiagMatrix_mulVec_eq_zero_iff {Z : Finset (Fin n)} {σ : Fin n → ℝ} :
    zeroDiagMatrix Z *ᵥ σ = 0 ↔ ∀ j ∈ Z, σ j = 0 := by
  rw [funext_iff]; simp only [zeroDiagMatrix_mulVec_apply, Pi.zero_apply]
  exact ⟨fun h j hj ↦ by simpa [hj] using h j, fun h j ↦ by split_ifs with hj <;> simp [h, hj]⟩

/-- Stacked simplicial barycentric-coordinate system `[V; 1ᵀ] σ = [p; 1]` and `I_Z σ = 0`. -/
def IsSimplicialSol (V : Matrix (Fin d) (Fin n) ℝ) (Z : Finset (Fin n))
    (p : Fin d → ℝ) (σ : Fin n → ℝ) : Prop :=
  gbcMatrix V *ᵥ σ = gbcRhs p ∧ zeroDiagMatrix Z *ᵥ σ = 0
theorem isSimplicialSol_def (V : Matrix (Fin d) (Fin n) ℝ) (Z : Finset (Fin n))
    (p : Fin d → ℝ) (σ : Fin n → ℝ) :
    IsSimplicialSol V Z p σ = (gbcMatrix V *ᵥ σ = gbcRhs p ∧ zeroDiagMatrix Z *ᵥ σ = 0) := by rfl
@[simp, grind =] theorem isSimplicialSol_iff {V : Matrix (Fin d) (Fin n) ℝ} {Z : Finset (Fin n)}
    {p : Fin d → ℝ} {σ : Fin n → ℝ} :
    IsSimplicialSol V Z p σ ↔ (V *ᵥ σ = p ∧ ∑ i, σ i = 1) ∧ ∀ j ∈ Z, σ j = 0 := by
  rw [isSimplicialSol_def, gbcMatrix_mulVec_eq_gbcRhs_iff, zeroDiagMatrix_mulVec_eq_zero_iff]
theorem isSimplicialSol_iff_gbcMatrix {V : Matrix (Fin d) (Fin n) ℝ} {Z : Finset (Fin n)}
    {p : Fin d → ℝ} {σ : Fin n → ℝ} :
    IsSimplicialSol V Z p σ ↔ gbcMatrix V *ᵥ σ = gbcRhs p ∧ ∀ j ∈ Z, σ j = 0 := by
  rw [isSimplicialSol_def, zeroDiagMatrix_mulVec_eq_zero_iff]

/-- Square-system matrix stacking `gbcMatrix V` over the nonzero selector rows indexed by `Z`. -/
def simplicialSquareMatrix (V : Matrix (Fin d) (Fin n) ℝ) (Z : Finset (Fin n)) :
    Matrix ((Fin d ⊕ Unit) ⊕ Z) (Fin n) ℝ := Matrix.of fun r j ↦
  Sum.elim (fun r₁ ↦ gbcMatrix V r₁ j) (fun r₂ : Z ↦ if r₂.1 = j then 1 else 0) r
theorem simplicialSquareMatrix_def (V : Matrix (Fin d) (Fin n) ℝ) (Z : Finset (Fin n)) :
    simplicialSquareMatrix V Z = Matrix.of fun r j ↦
      Sum.elim (fun r₁ ↦ gbcMatrix V r₁ j) (fun r₂ : Z ↦ if r₂.1 = j then 1 else 0) r := by rfl
@[simp, grind =] theorem simplicialSquareMatrix_apply_inl (V : Matrix (Fin d) (Fin n) ℝ)
    (Z : Finset (Fin n)) (r₁ : Fin d ⊕ Unit) (j : Fin n) :
    simplicialSquareMatrix V Z (Sum.inl r₁) j = gbcMatrix V r₁ j := by rfl
@[simp, grind =] theorem simplicialSquareMatrix_apply_inr (V : Matrix (Fin d) (Fin n) ℝ)
    (Z : Finset (Fin n)) (r₂ : Z) (j : Fin n) :
    simplicialSquareMatrix V Z (Sum.inr r₂) j = if r₂.1 = j then 1 else 0 := by rfl
@[simp, grind =] theorem simplicialSquareMatrix_mulVec_inl (V : Matrix (Fin d) (Fin n) ℝ)
    (Z : Finset (Fin n)) (σ : Fin n → ℝ) (r₁ : Fin d ⊕ Unit) :
    (simplicialSquareMatrix V Z *ᵥ σ) (Sum.inl r₁) = (gbcMatrix V *ᵥ σ) r₁ := by
  simp [Matrix.mulVec, dotProduct]
@[simp, grind =] theorem simplicialSquareMatrix_mulVec_inr (V : Matrix (Fin d) (Fin n) ℝ)
    (Z : Finset (Fin n)) (σ : Fin n → ℝ) (r₂ : Z) :
    (simplicialSquareMatrix V Z *ᵥ σ) (Sum.inr r₂) = σ r₂.1 := by simp [Matrix.mulVec, dotProduct]
theorem simplicialSquareMatrix_mulVec_eq_iff (V : Matrix (Fin d) (Fin n) ℝ)
    (Z : Finset (Fin n)) (p : Fin d → ℝ) (σ : Fin n → ℝ) :
    simplicialSquareMatrix V Z *ᵥ σ = Sum.elim (gbcRhs p) 0 ↔ IsSimplicialSol V Z p σ := by
  rw [funext_iff, Sum.forall, isSimplicialSol_iff_gbcMatrix, funext_iff, Subtype.forall]; simp
@[simp, grind =] theorem simplicialSquareMatrix_mulVec_eq_zero_iff (V : Matrix (Fin d) (Fin n) ℝ)
    (Z : Finset (Fin n)) (z : Fin n → ℝ) : simplicialSquareMatrix V Z *ᵥ z = 0 ↔
      (V *ᵥ z = 0 ∧ ∑ i, z i = 0) ∧ ∀ j ∈ Z, z j = 0 := by
  rw [funext_iff, Sum.forall, Subtype.forall, ← gbcMatrix_mulVec_eq_zero_iff, funext_iff]; simp
private lemma sum_compl_subtype_eq_sum_of_eq_zero_on {M : Type*} [AddCommMonoid M]
    (Z : Finset (Fin n)) (f : Fin n → M) (hf : ∀ j ∈ Z, f j = 0) :
    ∑ j : {j : Fin n // j ∉ Z}, f j.1 = ∑ j : Fin n, f j := by
  have hsub := Finset.sum_subset (Finset.subset_univ Zᶜ)
    fun j _ hj ↦ hf j (Finset.notMem_compl.mp hj)
  rw [← hsub, ← Finset.sum_coe_sort Zᶜ]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl.symm) _ _ fun _ ↦ rfl
private lemma linearIndependent_gbcMatrix_transpose_iff_affineIndependent
    (V : Matrix (Fin d) (Fin n) ℝ) (s : Set (Fin n)) :
    LinearIndepOn ℝ (fun j ↦ (gbcMatrix V).transpose j) s ↔
      AffineIndependent ℝ (fun j : s ↦ V.transpose j.1) := by
  classical
  let cols : s → Fin d → ℝ := fun j ↦ V.transpose j.1
  change LinearIndependent ℝ (fun j : s ↦ (gbcMatrix V).transpose j.1) ↔ AffineIndependent ℝ cols
  rw [Fintype.linearIndependent_iff, affineIndependent_iff_of_fintype]
  refine ⟨fun hli w hw_sum hw_vsub i ↦ ?_, fun haff w hw ↦ ?_⟩
  · rw [Finset.weightedVSub_eq_linear_combination Finset.univ hw_sum] at hw_vsub
    refine hli w (funext fun r ↦ ?_) i; rcases r with k | ⟨⟩
    · simpa [cols, Finset.sum_apply, Matrix.transpose_apply] using congr_fun hw_vsub k
    · simpa [Finset.sum_apply, Matrix.transpose_apply] using hw_sum
  · have hw_sum : ∑ i : s, w i = 0 := by
      simpa [Finset.sum_apply, Matrix.transpose_apply] using congr_fun hw (Sum.inr ())
    have hw_vsub : Finset.univ.weightedVSub cols w = 0 := by
      rw [Finset.weightedVSub_eq_linear_combination Finset.univ hw_sum]
      ext k; simpa [cols, Finset.sum_apply, Matrix.transpose_apply] using congr_fun hw (Sum.inl k)
    exact haff w hw_sum hw_vsub

/-- Columns `{Vᵀ j : j ∉ Z}` are affinely independent iff `(simplicialSquareMatrix V Z).mulVecLin`
has trivial kernel. -/
theorem affineIndependent_compl_iff_ker_simplicialSquareMatrix_eq_bot
    (V : Matrix (Fin d) (Fin n) ℝ) (Z : Finset (Fin n)) :
    AffineIndependent ℝ (fun j : {j : Fin n // j ∉ Z} ↦ V.transpose j.1) ↔
      LinearMap.ker (simplicialSquareMatrix V Z).mulVecLin = ⊥ := by
  let cols : {j : Fin n // j ∉ Z} → Fin d → ℝ := fun j ↦ V.transpose j.1
  change AffineIndependent ℝ cols ↔ _; rw [affineIndependent_iff_of_fintype, Submodule.eq_bot_iff]
  refine ⟨fun haff z hz ↦ ?_, fun hker w hw_sum hw_vsub j ↦ ?_⟩
  · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, simplicialSquareMatrix_mulVec_eq_zero_iff] at hz
    rcases hz with ⟨⟨hVz, hsum⟩, hzZ⟩; have hw_sum : ∑ j : {j : Fin n // j ∉ Z}, z j.1 = 0 :=
      (sum_compl_subtype_eq_sum_of_eq_zero_on Z z hzZ).trans hsum
    have hw_vsub : Finset.univ.weightedVSub cols (fun j ↦ z j.1) = 0 := by
      rw [Finset.weightedVSub_eq_linear_combination Finset.univ hw_sum]
      refine (sum_compl_subtype_eq_sum_of_eq_zero_on Z (fun j ↦ z j • V.transpose j)
        fun j hj ↦ by rw [hzZ j hj, zero_smul]).trans (by rwa [← mulVec_eq_sum_transpose])
    have hw0 := haff (fun j ↦ z j.1) hw_sum hw_vsub
    ext j; by_cases hj : j ∈ Z <;> [exact hzZ j hj; exact hw0 ⟨j, hj⟩]
  · rw [Finset.weightedVSub_eq_linear_combination Finset.univ hw_sum] at hw_vsub
    let z : Fin n → ℝ := fun k ↦ if hk : k ∉ Z then w ⟨k, hk⟩ else 0
    have hzZ : ∀ k ∈ Z, z k = 0 := fun k hk ↦ by simp [z, hk]
    have hz_mem : z ∈ LinearMap.ker (simplicialSquareMatrix V Z).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, simplicialSquareMatrix_mulVec_eq_zero_iff]
      refine ⟨⟨?_, ?_⟩, hzZ⟩
      · rw [mulVec_eq_sum_transpose, ← sum_compl_subtype_eq_sum_of_eq_zero_on Z
          (fun k ↦ z k • V.transpose k) (fun k hk ↦ by rw [hzZ k hk, zero_smul])]
        exact (Finset.sum_congr rfl fun k _ ↦ by simp [z, k.2, cols]).trans hw_vsub
      · rw [← sum_compl_subtype_eq_sum_of_eq_zero_on Z z hzZ]
        exact (Finset.sum_congr rfl fun k _ ↦ by simp [z, k.2]).trans hw_sum
    simpa [z, j.2] using congr_fun (hker z hz_mem) j.1

section SquareSimplicial

variable {V : Matrix (Fin d) (Fin n) ℝ} {Z : Finset (Fin n)}

/-- When `d < n` and `Z.card = n - d - 1`, `(simplicialSquareMatrix V Z).mulVecLin` is bijective
iff `{Vᵀ j : j ∉ Z}` is affinely independent. -/
theorem bijective_simplicialSquareMatrix_iff_affineIndependent_compl (hnd : d < n)
    (hZ : Z.card = n - d - 1) : Function.Bijective (simplicialSquareMatrix V Z).mulVecLin ↔
      AffineIndependent ℝ (fun j : {j : Fin n // j ∉ Z} ↦ V.transpose j.1) := by
  have hdim : Module.finrank ℝ (Fin n → ℝ) = Module.finrank ℝ ((Fin d ⊕ Unit) ⊕ Z → ℝ) := by
    simp only [Module.finrank_pi, Fintype.card_fin, Fintype.card_sum, Fintype.card_punit,
      Fintype.card_coe, hZ]; omega
  rw [affineIndependent_compl_iff_ker_simplicialSquareMatrix_eq_bot, LinearMap.ker_eq_bot]
  exact ⟨fun hbij ↦ hbij.1, fun hinj ↦
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩⟩

/-- When `d < n` and `Z.card = n - d - 1`, `{Vᵀ j : j ∉ Z}` is affinely independent iff
`IsSimplicialSol V Z p σ` admits a unique solution `σ` for every `p`. -/
theorem affineIndependent_compl_iff_existsUnique_isSimplicialSol (hnd : d < n)
    (hZ : Z.card = n - d - 1) :
    AffineIndependent ℝ (fun j : {j : Fin n // j ∉ Z} ↦ V.transpose j.1) ↔
      ∀ p : Fin d → ℝ, ∃! σ : Fin n → ℝ, IsSimplicialSol V Z p σ := by
  refine ⟨fun haff p ↦ ?_, fun hall ↦ ?_⟩
  · obtain ⟨σ, hσ, huniq⟩ := ((bijective_simplicialSquareMatrix_iff_affineIndependent_compl
      hnd hZ).mpr haff).existsUnique (Sum.elim (gbcRhs p) 0)
    rw [Matrix.mulVecLin_apply, simplicialSquareMatrix_mulVec_eq_iff] at hσ
    refine ⟨σ, hσ, fun σ' hσ' ↦ huniq σ' ?_⟩
    change (simplicialSquareMatrix V Z).mulVecLin σ' = Sum.elim (gbcRhs p) 0
    rwa [Matrix.mulVecLin_apply, simplicialSquareMatrix_mulVec_eq_iff]
  · rw [affineIndependent_compl_iff_ker_simplicialSquareMatrix_eq_bot, Submodule.eq_bot_iff]
    obtain ⟨σ₀, hσ₀, huniq⟩ := hall 0; rw [isSimplicialSol_def] at hσ₀; intro z hz
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, simplicialSquareMatrix_mulVec_eq_zero_iff,
      ← gbcMatrix_mulVec_eq_zero_iff, ← zeroDiagMatrix_mulVec_eq_zero_iff] at hz
    have hsol : IsSimplicialSol V Z 0 (σ₀ + z) := by
      rw [isSimplicialSol_def, Matrix.mulVec_add, Matrix.mulVec_add, hσ₀.1, hz.1, hσ₀.2, hz.2,
        add_zero, add_zero]; exact ⟨rfl, rfl⟩
    have heq := huniq (σ₀ + z) hsol; calc z = σ₀ + z - σ₀ := by abel
      _ = 0 := by rw [heq, sub_self]

/-- Four-way equivalence for square simplicial systems (`d < n`, `Z.card = n - d - 1`). -/
theorem tfae_simplicialSquareMatrix (V : Matrix (Fin d) (Fin n) ℝ) (Z : Finset (Fin n))
    (hnd : d < n) (hZ : Z.card = n - d - 1) :
    List.TFAE [AffineIndependent ℝ (fun j : {j : Fin n // j ∉ Z} ↦ V.transpose j.1),
      ∀ p : Fin d → ℝ, ∃! σ : Fin n → ℝ, IsSimplicialSol V Z p σ,
      Function.Bijective (simplicialSquareMatrix V Z).mulVecLin,
      LinearMap.ker (simplicialSquareMatrix V Z).mulVecLin = ⊥] := by
  tfae_have 1 ↔ 2 := affineIndependent_compl_iff_existsUnique_isSimplicialSol hnd hZ
  tfae_have 3 ↔ 1 := bijective_simplicialSquareMatrix_iff_affineIndependent_compl hnd hZ
  tfae_have 1 ↔ 4 := affineIndependent_compl_iff_ker_simplicialSquareMatrix_eq_bot V Z; tfae_finish

/-- Simplicial barycentric coordinate vector for `p` with zero-index set `Z`, equal to the unique
solution `σ` of `IsSimplicialSol V Z p σ` when it exists uniquely and `0` otherwise. -/
noncomputable def simplicialCoords (V : Matrix (Fin d) (Fin n) ℝ) (Z : Finset (Fin n))
    (p : Fin d → ℝ) : Fin n → ℝ := by
  classical exact if h : ∃! σ : Fin n → ℝ, IsSimplicialSol V Z p σ then h.choose else 0
theorem simplicialCoords_def (V : Matrix (Fin d) (Fin n) ℝ) (Z : Finset (Fin n)) (p : Fin d → ℝ) :
    simplicialCoords V Z p = by
      classical
      exact if h : ∃! σ : Fin n → ℝ, IsSimplicialSol V Z p σ then h.choose else 0 := by rfl

/-- Circularly indexed simplicial barycentric coordinates `σ^i(p)` for `cyclicZeroSet n d i`. -/
noncomputable abbrev cyclicSimplicialCoords (V : Matrix (Fin d) (Fin n) ℝ) (i : Fin n)
    (p : Fin d → ℝ) : Fin n → ℝ := simplicialCoords V (cyclicZeroSet n d i) p

/-- Every coordinate `j ∈ Z` of `simplicialCoords V Z p` vanishes. -/
theorem simplicialCoords_apply_of_mem (V : Matrix (Fin d) (Fin n) ℝ) (Z : Finset (Fin n))
    (p : Fin d → ℝ) {j : Fin n} (hj : j ∈ Z) : simplicialCoords V Z p j = 0 := by
  classical rw [simplicialCoords_def]
  split_ifs with h <;> [exact (isSimplicialSol_iff.mp h.choose_spec.1).2 j hj; rfl]

/-- When `d < n`, `Z.card = n - d - 1`, and `{Vᵀ j : j ∉ Z}` is affinely independent,
`simplicialCoords V Z p` solves `IsSimplicialSol V Z p`. -/
theorem isSimplicialSol_simplicialCoords (hnd : d < n) (hZ : Z.card = n - d - 1)
    (haff : AffineIndependent ℝ (fun j : {j : Fin n // j ∉ Z} ↦ V.transpose j.1))
    (p : Fin d → ℝ) : IsSimplicialSol V Z p (simplicialCoords V Z p) := by
  classical have hex := (affineIndependent_compl_iff_existsUnique_isSimplicialSol hnd hZ).mp haff p
  rw [simplicialCoords_def]; simp only [hex, ↓reduceDIte]; exact hex.choose_spec.1

/-- Uniqueness of `simplicialCoords V Z p` under `d < n`, `Z.card = n - d - 1`, and affine
independence of `{Vᵀ j : j ∉ Z}`. -/
theorem eq_simplicialCoords_of_isSimplicialSol {p : Fin d → ℝ} {σ : Fin n → ℝ} (hnd : d < n)
    (hZ : Z.card = n - d - 1)
    (haff : AffineIndependent ℝ (fun j : {j : Fin n // j ∉ Z} ↦ V.transpose j.1))
    (hσ : IsSimplicialSol V Z p σ) : σ = simplicialCoords V Z p := by
  classical have hex := (affineIndependent_compl_iff_existsUnique_isSimplicialSol hnd hZ).mp haff p
  rw [simplicialCoords_def]; simp only [hex, ↓reduceDIte]; exact hex.choose_spec.2 σ hσ

theorem gbcMatrix_mulVec_simplicialCoords (hnd : d < n) (hZ : Z.card = n - d - 1)
    (haff : AffineIndependent ℝ (fun j : {j : Fin n // j ∉ Z} ↦ V.transpose j.1))
    (p : Fin d → ℝ) : gbcMatrix V *ᵥ simplicialCoords V Z p = gbcRhs p :=
  (isSimplicialSol_simplicialCoords hnd hZ haff p).1
theorem mulVec_simplicialCoords (hnd : d < n) (hZ : Z.card = n - d - 1)
    (haff : AffineIndependent ℝ (fun j : {j : Fin n // j ∉ Z} ↦ V.transpose j.1))
    (p : Fin d → ℝ) : V *ᵥ simplicialCoords V Z p = p :=
  (isSimplicialSol_iff.mp (isSimplicialSol_simplicialCoords hnd hZ haff p)).1.1
theorem sum_simplicialCoords (hnd : d < n) (hZ : Z.card = n - d - 1)
    (haff : AffineIndependent ℝ (fun j : {j : Fin n // j ∉ Z} ↦ V.transpose j.1))
    (p : Fin d → ℝ) : ∑ i, simplicialCoords V Z p i = 1 :=
  (isSimplicialSol_iff.mp (isSimplicialSol_simplicialCoords hnd hZ haff p)).1.2
private lemma range_compl_subtype_eq_image (V : Matrix (Fin d) (Fin n) ℝ) (Z : Finset (Fin n)) :
    Set.range (fun j : {j : Fin n // j ∉ Z} ↦ V.transpose j.1) =
      (fun j ↦ V.transpose j) '' ((Zᶜ : Finset (Fin n)) : Set (Fin n)) := by
  rw [Finset.coe_compl]; ext q; simp
private lemma affineCombination_simplicialCoords (hnd : d < n) (hZ : Z.card = n - d - 1)
    (haff : AffineIndependent ℝ (fun j : {j : Fin n // j ∉ Z} ↦ V.transpose j.1))
    (p : Fin d → ℝ) : (∑ j : {j : Fin n // j ∉ Z}, simplicialCoords V Z p j.1 = 1) ∧
      Finset.univ.affineCombination ℝ (fun j : {j : Fin n // j ∉ Z} ↦ V.transpose j.1)
        (fun j ↦ simplicialCoords V Z p j.1) = p := by
  have hw_sum : ∑ j : {j : Fin n // j ∉ Z}, simplicialCoords V Z p j.1 = 1 :=
    (sum_compl_subtype_eq_sum_of_eq_zero_on Z (simplicialCoords V Z p)
      fun j hj ↦ simplicialCoords_apply_of_mem V Z p hj).trans (sum_simplicialCoords hnd hZ haff p)
  refine ⟨hw_sum, ?_⟩; rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum]
  refine (sum_compl_subtype_eq_sum_of_eq_zero_on Z
    (fun j ↦ simplicialCoords V Z p j • V.transpose j)
    fun j hj ↦ by rw [simplicialCoords_apply_of_mem V Z p hj, zero_smul]).trans
    (by rw [← mulVec_eq_sum_transpose]; exact mulVec_simplicialCoords hnd hZ haff p)
private lemma extend_compl_eq_simplicialCoords (hnd : d < n) (hZ : Z.card = n - d - 1)
    (haff : AffineIndependent ℝ (fun j : {j : Fin n // j ∉ Z} ↦ V.transpose j.1))
    (w : {j : Fin n // j ∉ Z} → ℝ) (hw_sum : ∑ j, w j = 1) :
    (fun j : Fin n ↦ if hj : j ∉ Z then w ⟨j, hj⟩ else 0) = simplicialCoords V Z
      (Finset.univ.affineCombination ℝ (fun j : {j : Fin n // j ∉ Z} ↦ V.transpose j.1) w) := by
  let σ' : Fin n → ℝ := fun j ↦ if hj : j ∉ Z then w ⟨j, hj⟩ else 0
  have hσ'Z : ∀ j ∈ Z, σ' j = 0 := fun j hj ↦ by simp [σ', hj]
  refine eq_simplicialCoords_of_isSimplicialSol hnd hZ haff
    (isSimplicialSol_iff.mpr ⟨⟨?_, ?_⟩, hσ'Z⟩)
  · rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum, mulVec_eq_sum_transpose,
      ← sum_compl_subtype_eq_sum_of_eq_zero_on Z (fun j ↦ σ' j • V.transpose j)
        (fun j hj ↦ by rw [hσ'Z j hj, zero_smul])]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [σ', j.2]
  · rw [← sum_compl_subtype_eq_sum_of_eq_zero_on Z σ' hσ'Z]
    exact (Finset.sum_congr rfl fun j _ ↦ by simp [σ', j.2]).trans hw_sum

/-- `simplicialCoords V Z p` is componentwise nonnegative iff `p ∈ convexHull ℝ (Vᵀ '' Zᶜ)`. -/
theorem nonneg_simplicialCoords_iff_mem_convexHull (hnd : d < n) (hZ : Z.card = n - d - 1)
    (haff : AffineIndependent ℝ (fun j : {j : Fin n // j ∉ Z} ↦ V.transpose j.1))
    (p : Fin d → ℝ) : 0 ≤ simplicialCoords V Z p ↔
      p ∈ convexHull ℝ (V.transpose '' ((Zᶜ : Finset (Fin n)) : Set (Fin n))) := by
  let cols : {j : Fin n // j ∉ Z} → Fin d → ℝ := fun j ↦ V.transpose j.1
  change 0 ≤ simplicialCoords V Z p ↔
    p ∈ convexHull ℝ ((fun j ↦ V.transpose j) '' ((Zᶜ : Finset (Fin n)) : Set (Fin n)))
  rw [← range_compl_subtype_eq_image V Z]
  change 0 ≤ simplicialCoords V Z p ↔ p ∈ convexHull ℝ (Set.range cols)
  refine ⟨fun hnn ↦ ?_, fun hp ↦ ?_⟩
  · obtain ⟨hw_sum, hw_comb⟩ := affineCombination_simplicialCoords hnd hZ haff p
    exact hw_comb ▸ affineCombination_mem_convexHull (fun j _ ↦ hnn j.1) hw_sum
  · rw [convexHull_range_eq_exists_affineCombination] at hp
    rcases hp with ⟨s, u, hu₀, hu₁, rfl⟩; classical
    let w : {j : Fin n // j ∉ Z} → ℝ := fun j ↦ if j ∈ s then u j else 0
    have hw_sum : ∑ j, w j = 1 := by simpa [w] using hu₁
    have hw_comb : s.affineCombination ℝ cols u = Finset.univ.affineCombination ℝ cols w := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hu₁,
        Finset.affineCombination_eq_linear_combination _ _ _ hw_sum]; simp [w, ite_smul]
    rw [hw_comb, ← extend_compl_eq_simplicialCoords hnd hZ haff w hw_sum]
    intro j; change 0 ≤ if hj : j ∉ Z then w ⟨j, hj⟩ else 0
    by_cases hj : j ∉ Z
    · by_cases hjs : ⟨j, hj⟩ ∈ s <;> [simpa [hj, w, hjs] using hu₀ ⟨j, hj⟩ hjs; simp [hj, w, hjs]]
    · simp [hj]

/-- `simplicialCoords V Z p` is feasible iff `p ∈ convexHull ℝ (Vᵀ '' Zᶜ)`. -/
theorem isFeasibleGbc_simplicialCoords_iff (hnd : d < n) (hZ : Z.card = n - d - 1)
    (haff : AffineIndependent ℝ (fun j : {j : Fin n // j ∉ Z} ↦ V.transpose j.1))
    (p : Fin d → ℝ) : IsFeasibleGbc V p (simplicialCoords V Z p) ↔
      p ∈ convexHull ℝ (V.transpose '' ((Zᶜ : Finset (Fin n)) : Set (Fin n))) := by
  rw [isFeasibleGbc_iff_gbcMatrix, gbcMatrix_mulVec_simplicialCoords hnd hZ haff p]
  exact ⟨fun h ↦ (nonneg_simplicialCoords_iff_mem_convexHull hnd hZ haff p).mp h.2,
    fun h ↦ ⟨rfl, (nonneg_simplicialCoords_iff_mem_convexHull hnd hZ haff p).mpr h⟩⟩

/-- Kept coordinates `simplicialCoords V Z p j` (`j ∉ Z`) are all strictly positive iff
`p ∈ intrinsicInterior ℝ (convexHull ℝ (Vᵀ '' Zᶜ))`. -/
theorem pos_simplicialCoords_iff_mem_intrinsicInterior (hnd : d < n) (hZ : Z.card = n - d - 1)
    (haff : AffineIndependent ℝ (fun j : {j : Fin n // j ∉ Z} ↦ V.transpose j.1))
    (p : Fin d → ℝ) : (∀ j ∉ Z, 0 < simplicialCoords V Z p j) ↔
      p ∈ intrinsicInterior ℝ
        (convexHull ℝ (V.transpose '' ((Zᶜ : Finset (Fin n)) : Set (Fin n)))) := by
  change (∀ j ∉ Z, 0 < simplicialCoords V Z p j) ↔ p ∈ intrinsicInterior ℝ
      (convexHull ℝ ((fun j ↦ V.transpose j) '' ((Zᶜ : Finset (Fin n)) : Set (Fin n))))
  rw [← range_compl_subtype_eq_image V Z, haff.mem_intrinsicInterior_convexHull_iff]
  refine ⟨fun hpos ↦ ?_, ?_⟩
  · obtain ⟨hw_sum, hw_comb⟩ := affineCombination_simplicialCoords hnd hZ haff p
    exact ⟨fun j ↦ simplicialCoords V Z p j.1, fun j ↦ hpos j.1 j.2, hw_sum, hw_comb⟩
  · rintro ⟨w, hw_pos, hw_sum, rfl⟩ j hj
    rw [← extend_compl_eq_simplicialCoords hnd hZ haff w hw_sum]; simpa [hj] using hw_pos ⟨j, hj⟩

end SquareSimplicial
end SimplicialSystem

/-! ### 2. Extreme-point characterization of `gbcSet` -/

section ExtremePoints

variable {d n : ℕ} {V : Matrix (Fin d) (Fin n) ℝ} {p : Fin d → ℝ}

/-- Every nonnegative affinely independent simplicial coordinate vector `simplicialCoords V Z p`
(`d < n`, `Z.card = n - d - 1`) is an extreme point of `gbcSet V p`. -/
theorem simplicialCoords_mem_extremePoints_gbcSet {Z : Finset (Fin n)} (hnd : d < n)
    (hZ : Z.card = n - d - 1)
    (haff : AffineIndependent ℝ (fun j : {j : Fin n // j ∉ Z} ↦ V.transpose j.1))
    (hnn : 0 ≤ simplicialCoords V Z p) :
    simplicialCoords V Z p ∈ (gbcSet V p).extremePoints ℝ := by
  rw [mem_extremePoints_iff_left]; refine ⟨mem_gbcSet_iff.mpr (isFeasibleGbc_iff_gbcMatrix.mpr
    ⟨gbcMatrix_mulVec_simplicialCoords hnd hZ haff p, hnn⟩), fun w₁ hw₁ w₂ hw₂ hseg ↦ ?_⟩
  rcases hseg with ⟨a, b, ha, hb, -, hcomb⟩; rw [mem_gbcSet_iff] at hw₁ hw₂
  refine eq_simplicialCoords_of_isSimplicialSol hnd hZ haff
    (isSimplicialSol_iff_gbcMatrix.mpr ⟨hw₁.gbcMatrix_mulVec_eq, fun j hj ↦ ?_⟩)
  have hj_eq : a * w₁ j + b * w₂ j = 0 := by
    simpa [simplicialCoords_apply_of_mem V Z p hj] using congr_fun hcomb j
  exact (mul_eq_zero.mp (((add_eq_zero_iff_of_nonneg (mul_nonneg ha.le (hw₁.apply_nonneg j))
    (mul_nonneg hb.le (hw₂.apply_nonneg j))).mp hj_eq).1)).resolve_left ha.ne'

/-- The support columns `{Vᵀ j : w j ≠ 0}` of any extreme point `w` of `gbcSet V p` are affinely
independent over `ℝ`. -/
theorem affineIndependent_support_of_mem_extremePoints_gbcSet {w : Fin n → ℝ}
    (hw : w ∈ (gbcSet V p).extremePoints ℝ) :
    AffineIndependent ℝ (fun j : {j : Fin n // w j ≠ 0} ↦ V.transpose j.1) := by
  classical
  rcases mem_extremePoints_iff_left.mp hw with ⟨hw_mem, hw_ext⟩
  rw [mem_gbcSet_iff] at hw_mem; let Z₀ := Finset.univ.filter fun j : Fin n ↦ w j = 0
  suffices AffineIndependent ℝ (fun j : {j : Fin n // j ∉ Z₀} ↦ V.transpose j.1) from
    this.comp_embedding (Equiv.subtypeEquivRight fun j ↦ by simp [Z₀]).toEmbedding
  rw [affineIndependent_compl_iff_ker_simplicialSquareMatrix_eq_bot, Submodule.eq_bot_iff]
  intro z hz; by_contra hz_ne; obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hz_ne
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, simplicialSquareMatrix_mulVec_eq_zero_iff,
    ← gbcMatrix_mulVec_eq_zero_iff] at hz; rcases hz with ⟨hz_ker, hzZ⟩
  let S : Finset (Fin n) := Finset.univ.filter fun j ↦ z j ≠ 0
  have hS_ne : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
  let ε : ℝ := S.inf' hS_ne fun j ↦ w j / |z j|
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff hS_ne).mpr fun j hj ↦ by
    have hzj : z j ≠ 0 := (Finset.mem_filter.mp hj).2
    have hwj_ne : w j ≠ 0 := fun hw0 ↦ hzj (hzZ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hw0⟩))
    exact div_pos ((hw_mem.apply_nonneg j).lt_of_ne' hwj_ne) (abs_pos.mpr hzj)
  have hbound : ∀ j : Fin n, ε * |z j| ≤ w j := fun j ↦ by
    by_cases hzj : z j = 0 <;> [simp [hzj, hw_mem.apply_nonneg j];
      exact (le_div_iff₀ (abs_pos.mpr hzj)).mp
        (Finset.inf'_le (fun k ↦ w k / |z k|) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hzj⟩))]
  have hplus : w + ε • z ∈ gbcSet V p := by
    rw [mem_gbcSet_iff, isFeasibleGbc_iff_gbcMatrix, Matrix.mulVec_add, Matrix.mulVec_smul,
      hw_mem.gbcMatrix_mulVec_eq, hz_ker, smul_zero, add_zero]; refine ⟨rfl, fun j ↦ ?_⟩
    have h1 := hbound j; have h2 : -ε * |z j| ≤ ε * z j := by nlinarith [neg_abs_le (z j)]
    simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  have hminus : w - ε • z ∈ gbcSet V p := by
    rw [mem_gbcSet_iff, isFeasibleGbc_iff_gbcMatrix, Matrix.mulVec_sub, Matrix.mulVec_smul,
      hw_mem.gbcMatrix_mulVec_eq, hz_ker, smul_zero, sub_zero]; refine ⟨rfl, fun j ↦ ?_⟩
    have h1 := hbound j; have h2 : ε * z j ≤ ε * |z j| :=
      mul_le_mul_of_nonneg_left (le_abs_self (z j)) hε_pos.le
    simp only [Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith
  have hseg : w ∈ openSegment ℝ (w + ε • z) (w - ε • z) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have heq := hw_ext (w + ε • z) hplus (w - ε • z) hminus hseg
  have hεz : ε • z = 0 := by calc ε • z = w + ε • z - w := by abel
    _ = 0 := by rw [heq, sub_self]
  exact hj₀ (congr_fun ((smul_eq_zero.mp hεz).resolve_left hε_pos.ne') j₀)
private lemma span_range_gbcMatrix_transpose_eq_range_mulVecLin (V : Matrix (Fin d) (Fin n) ℝ) :
    Submodule.span ℝ (Set.range fun j ↦ (gbcMatrix V).transpose j) =
      LinearMap.range (gbcMatrix V).mulVecLin := by
  ext y; rw [Submodule.mem_span_range_iff_exists_fun, LinearMap.mem_range]
  refine exists_congr fun w ↦ ?_
  suffices ∑ i, w i • (gbcMatrix V).transpose i = (gbcMatrix V).mulVecLin w by rw [this]
  ext r; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.transpose_apply, mul_comm]

/-- Every extreme point `w` of `gbcSet V p` equals `simplicialCoords V Z p` for some subset
`Z : Finset (Fin n)` of size `n - d - 1` with affinely independent complement columns. -/
theorem exists_simplicialCoords_of_mem_extremePoints_gbcSet {w : Fin n → ℝ} (hnd : d < n)
    (hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = n - d - 1)
    (hw : w ∈ (gbcSet V p).extremePoints ℝ) : ∃ Z : Finset (Fin n), Z.card = n - d - 1 ∧
      AffineIndependent ℝ (fun j : {j : Fin n // j ∉ Z} ↦ V.transpose j.1) ∧
      w = simplicialCoords V Z p ∧ 0 ≤ w := by
  classical
  have hw_feas : IsFeasibleGbc V p w := mem_gbcSet_iff.mp (extremePoints_subset hw)
  let g : Fin n → Fin d ⊕ Unit → ℝ := fun j ↦ (gbcMatrix V).transpose j
  let s : Set (Fin n) := {j | w j ≠ 0}
  have hs_lin : LinearIndepOn ℝ g s := (linearIndependent_gbcMatrix_transpose_iff_affineIndependent
    V s).mpr (affineIndependent_support_of_mem_extremePoints_gbcSet hw)
  let B_set : Set (Fin n) := hs_lin.extend (Set.subset_univ s)
  have hs_sub : s ⊆ B_set := hs_lin.subset_extend (Set.subset_univ s)
  have hB_lin : LinearIndepOn ℝ g B_set := hs_lin.linearIndepOn_extend (Set.subset_univ s)
  have hB_span : Submodule.span ℝ (g '' B_set) = ⊤ := by
    rw [hs_lin.span_image_extend_eq_span_image (Set.subset_univ s), Set.image_univ,
      span_range_gbcMatrix_transpose_eq_range_mulVecLin,
      LinearMap.range_eq_top.mpr ((finrank_ker_gbcMatrix_eq_iff_surjective V hnd).mp hker)]
  let B : Finset (Fin n) := B_set.toFinset; have hB_card : B.card = d + 1 := by
    have hli : LinearIndependent ℝ (fun j : B_set ↦ g j.1) := hB_lin
    have hspan_range : Submodule.span ℝ (Set.range fun j : B_set ↦ g j.1) = ⊤ := by
      simpa [Set.image_eq_range] using hB_span
    have hfin := finrank_span_eq_card hli; rw [hspan_range, finrank_top] at hfin
    simpa [B] using hfin.symm
  let Z : Finset (Fin n) := Bᶜ; have hZ_card : Z.card = n - d - 1 := by
    rw [Finset.card_compl, Fintype.card_fin, hB_card]; omega
  have hZ_aff : AffineIndependent ℝ (fun j : {j : Fin n // j ∉ Z} ↦ V.transpose j.1) :=
    ((linearIndependent_gbcMatrix_transpose_iff_affineIndependent V B_set).mp hB_lin).comp_embedding
      (Equiv.subtypeEquivRight fun j ↦ by simp [Z, B]).toEmbedding
  have hw_sol : IsSimplicialSol V Z p w := isSimplicialSol_iff_gbcMatrix.mpr
    ⟨hw_feas.gbcMatrix_mulVec_eq, fun j hj ↦ by
      have hj_not_B : j ∉ B_set := by simpa [Z, B] using hj
      by_contra hwj; exact hj_not_B (hs_sub hwj)⟩
  exact ⟨Z, hZ_card, hZ_aff, eq_simplicialCoords_of_isSimplicialSol hnd hZ_card hZ_aff hw_sol,
    hw_feas.nonneg⟩

/-- Exact characterization of the extreme points of `gbcSet V p` as nonnegative affinely
independent simplicial coordinate vectors `simplicialCoords V Z p` (`Z.card = n - d - 1`). -/
theorem mem_extremePoints_gbcSet_iff_exists_simplicialCoords {w : Fin n → ℝ} (hnd : d < n)
    (hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = n - d - 1) :
    w ∈ (gbcSet V p).extremePoints ℝ ↔ ∃ Z : Finset (Fin n), Z.card = n - d - 1 ∧
      AffineIndependent ℝ (fun j : {j : Fin n // j ∉ Z} ↦ V.transpose j.1) ∧
      w = simplicialCoords V Z p ∧ 0 ≤ w := by
  refine ⟨exists_simplicialCoords_of_mem_extremePoints_gbcSet hnd hker, ?_⟩
  rintro ⟨Z, hZ, haff, rfl, hnn⟩; exact simplicialCoords_mem_extremePoints_gbcSet hnd hZ haff hnn

/-- Under `d < n` and `Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = n - d - 1`, the
set of extreme points of `gbcSet V p` is finite. -/
theorem finite_extremePoints_gbcSet (hnd : d < n)
    (hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = n - d - 1)
    (p : Fin d → ℝ) : ((gbcSet V p).extremePoints ℝ).Finite := by
  refine (Set.finite_range fun Z : Finset (Fin n) ↦ simplicialCoords V Z p).subset fun w hw ↦ ?_
  obtain ⟨Z, -, -, rfl, -⟩ := exists_simplicialCoords_of_mem_extremePoints_gbcSet hnd hker hw
  exact Set.mem_range_self Z

end ExtremePoints

/-! ### 3. Polytopality, dimension bounds, and compact convex values -/

section PolytopeAndDimension

variable {d n : ℕ} {V : Matrix (Fin d) (Fin n) ℝ}

/-- `gbcSet V p` is a convex polytope in `Fin n → ℝ` for every `p : Fin d → ℝ`. -/
theorem isPolytope_gbcSet (hnd : d < n)
    (hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = n - d - 1)
    (p : Fin d → ℝ) : IsPolytope (gbcSet V p) := by
  rw [isPolytope_iff]; refine ⟨(finite_extremePoints_gbcSet hnd hker p).toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset]
  exact (isCompact_gbcSet V p).convexHull_extremePoints (convex_gbcSet V p)

/-- The direction `vectorSpan ℝ (gbcSet V p)` lies in `LinearMap.ker (gbcMatrix V).mulVecLin`. -/
theorem vectorSpan_gbcSet_le_ker (V : Matrix (Fin d) (Fin n) ℝ) (p : Fin d → ℝ) :
    vectorSpan ℝ (gbcSet V p) ≤ LinearMap.ker (gbcMatrix V).mulVecLin := by
  rw [vectorSpan_def, Submodule.span_le]; rintro z ⟨w₁, hw₁, w₂, hw₂, rfl⟩; dsimp only
  rw [mem_gbcSet_iff] at hw₁ hw₂; rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply,
    vsub_eq_sub, Matrix.mulVec_sub, hw₁.gbcMatrix_mulVec_eq, hw₂.gbcMatrix_mulVec_eq, sub_self]

/-- The affine dimension `Module.finrank ℝ (vectorSpan ℝ (gbcSet V p))` is at most `n - d - 1`. -/
theorem finrank_vectorSpan_gbcSet_le
    (hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = n - d - 1)
    (p : Fin d → ℝ) : Module.finrank ℝ (vectorSpan ℝ (gbcSet V p)) ≤ n - d - 1 :=
  (Submodule.finrank_mono (vectorSpan_gbcSet_le_ker V p)).trans_eq hker

/-- Under full nullspace rank and feasibility of `τ p`, `reducedGbcSet N τ p` is a convex polytope
in `Fin (n - d - 1) → ℝ`. -/
theorem isPolytope_reducedGbcSet {N : Matrix (Fin n) (Fin (n - d - 1)) ℝ}
    {τ : (Fin d → ℝ) → (Fin n → ℝ)} {p : Fin d → ℝ} (hnd : d < n)
    (hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = n - d - 1)
    (hN : LinearMap.range N.mulVecLin = LinearMap.ker (gbcMatrix V).mulVecLin)
    (hτ : IsFeasibleGbc V p (τ p)) : IsPolytope (reducedGbcSet N τ p) := by
  obtain ⟨g, hg⟩ := N.mulVecLin.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (injective_mulVecLin_of_range_eq_ker hker hN))
  have himg : g '' ((fun w ↦ w + (-τ p)) '' gbcSet V p) = reducedGbcSet N τ p := by
    rw [← affineGbcSet_eq_gbcSet hN hτ, affineGbcSet_def]; ext c; simp only [Set.mem_image]
    refine ⟨?_, fun hc ↦ ?_⟩
    · rintro ⟨_, ⟨_, ⟨c', hc', rfl⟩, rfl⟩, rfl⟩
      have hsub : τ p + N *ᵥ c' + -τ p = N.mulVecLin c' := by rw [Matrix.mulVecLin_apply]; abel
      have hgc : g (N.mulVecLin c') = c' := LinearMap.congr_fun hg c'
      rwa [hsub, hgc]
    · have hgc : g (N.mulVecLin c) = c := LinearMap.congr_fun hg c
      refine ⟨N.mulVecLin c, ⟨τ p + N *ᵥ c, ⟨c, hc, rfl⟩, ?_⟩, hgc⟩
      rw [Matrix.mulVecLin_apply]; abel
  rw [← himg]; exact ((isPolytope_gbcSet hnd hker p).translate (-τ p)).image_linearMap g

/-- Under full nullspace rank and feasibility of `τ p`, `reducedGbcSet N τ p` and `gbcSet V p`
have equal affine dimension. -/
theorem finrank_vectorSpan_reducedGbcSet_eq_gbcSet {m : ℕ} {N : Matrix (Fin n) (Fin m) ℝ}
    {τ : (Fin d → ℝ) → (Fin n → ℝ)} {p : Fin d → ℝ}
    (hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = m)
    (hN : LinearMap.range N.mulVecLin = LinearMap.ker (gbcMatrix V).mulVecLin)
    (hτ : IsFeasibleGbc V p (τ p)) : Module.finrank ℝ (vectorSpan ℝ (reducedGbcSet N τ p)) =
      Module.finrank ℝ (vectorSpan ℝ (gbcSet V p)) := by
  let f : (Fin m → ℝ) →ᵃ[ℝ] (Fin n → ℝ) :=
    AffineMap.const ℝ (Fin m → ℝ) (τ p) + N.mulVecLin.toAffineMap
  have hf_img : f '' reducedGbcSet N τ p = gbcSet V p := by
    rw [← affineGbcSet_eq_gbcSet hN hτ, affineGbcSet_def]; rfl
  have hmap : (vectorSpan ℝ (reducedGbcSet N τ p)).map N.mulVecLin = vectorSpan ℝ (gbcSet V p) := by
    rw [← (by simp [f] : f.linear = N.mulVecLin), f.map_vectorSpan, hf_img]
  rw [← hmap]; exact (Submodule.equivMapOfInjective N.mulVecLin
    (injective_mulVecLin_of_range_eq_ker hker hN) _) |>.finrank_eq

/-- The affine dimension `Module.finrank ℝ (vectorSpan ℝ (reducedGbcSet N τ p))` is at most
`n - d - 1`. -/
theorem finrank_vectorSpan_reducedGbcSet_le (N : Matrix (Fin n) (Fin (n - d - 1)) ℝ)
    (τ : (Fin d → ℝ) → (Fin n → ℝ)) (p : Fin d → ℝ) :
    Module.finrank ℝ (vectorSpan ℝ (reducedGbcSet N τ p)) ≤ n - d - 1 :=
  (Submodule.finrank_le (vectorSpan ℝ (reducedGbcSet N τ p))).trans_eq (by simp)

/-- Nonemptiness, unit-cube containment, compactness, and convexity of `gbcSet V p` and
`reducedGbcSet N τ p` whenever `τ p` is feasible at `p`. -/
theorem compact_convex_gbcSet_and_reducedGbcSet {N : Matrix (Fin n) (Fin (n - d - 1)) ℝ}
    {τ : (Fin d → ℝ) → (Fin n → ℝ)} {p : Fin d → ℝ}
    (hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = n - d - 1)
    (hN : LinearMap.range N.mulVecLin = LinearMap.ker (gbcMatrix V).mulVecLin)
    (hτ : IsFeasibleGbc V p (τ p)) : (gbcSet V p).Nonempty ∧ gbcSet V p ⊆ Set.Icc 0 1 ∧
      IsCompact (gbcSet V p) ∧ Convex ℝ (gbcSet V p) ∧ (reducedGbcSet N τ p).Nonempty ∧
      IsCompact (reducedGbcSet N τ p) ∧ Convex ℝ (reducedGbcSet N τ p) :=
  ⟨⟨τ p, mem_gbcSet_iff.mpr hτ⟩, gbcSet_subset_unitCube V p, isCompact_gbcSet V p,
    convex_gbcSet V p, ⟨0, zero_mem_reducedGbcSet_of_isFeasibleGbc N hτ⟩,
    isCompact_reducedGbcSet hker hN hτ, convex_reducedGbcSet N τ p⟩

end PolytopeAndDimension

/-! ### 4. Carathéodory bound, boundary zero-dimension criteria, and 3D pyramid counterexample -/

section BoundaryAndPyramid

/-- Every `w ∈ gbcSet V p` lies in the convex hull of at most `n - d` extreme points. -/
theorem exists_finset_card_le_sub_mem_convexHull_gbcSet {d n : ℕ}
    {V : Matrix (Fin d) (Fin n) ℝ} {p : Fin d → ℝ} {w : Fin n → ℝ} (hnd : d < n)
    (hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = n - d - 1)
    (hw : w ∈ gbcSet V p) : ∃ S : Finset (Fin n → ℝ),
      (S : Set (Fin n → ℝ)) ⊆ (gbcSet V p).extremePoints ℝ ∧ S.card ≤ n - d ∧
      w ∈ convexHull ℝ (S : Set (Fin n → ℝ)) := by
  rw [← (isCompact_gbcSet V p).convexHull_extremePoints (convex_gbcSet V p),
    convexHull_eq_union] at hw
  simp only [Set.mem_iUnion, exists_prop] at hw; obtain ⟨S, hS_sub, hS_aff, hwS⟩ := hw
  have hcard := AffineIndependent.card_le_finrank_succ hS_aff; rw [Fintype.card_coe] at hcard
  have hspan : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : S → Fin n → ℝ))) ≤ n - d - 1 :=
    (Submodule.finrank_mono (vectorSpan_mono ℝ
      (by rw [Subtype.range_coe]; exact hS_sub.trans extremePoints_subset))).trans
        (finrank_vectorSpan_gbcSet_le hker p)
  exact ⟨S, hS_sub, by omega, hwS⟩
/-- **Facet-reducing property**: if `φ : (Fin d → ℝ) →ₗ[ℝ] ℝ` attains its maximum on
`vertexPolytope V` at `p`, then every feasible generalized barycentric coordinate `w` at `p`
satisfies `w j = 0` for every vertex column `V.transpose j` with `φ (V.transpose j) ≠ φ p`
(formalizing the facet-reducing property referenced in Remark 3.2,
line 196). -/
theorem facet_reducing_of_supporting_functional {d n : ℕ} {V : Matrix (Fin d) (Fin n) ℝ}
    {p : Fin d → ℝ} {w : Fin n → ℝ} (hw : IsFeasibleGbc V p w) (φ : (Fin d → ℝ) →ₗ[ℝ] ℝ)
    (hmax : ∀ q ∈ vertexPolytope V, φ q ≤ φ p) {j : Fin n} (hj : φ (V.transpose j) ≠ φ p) :
    w j = 0 := by
  have hφp : ∑ i : Fin n, w i * φ (V.transpose i) = φ p := by
    rw [← hw.mulVec_eq, mulVec_eq_sum_transpose]; simp [map_sum, map_smul, smul_eq_mul]
  have hdiff : ∑ i : Fin n, w i * (φ p - φ (V.transpose i)) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw.sum_eq_one, one_mul, hφp, sub_self]
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ w i * (φ p - φ (V.transpose i)) :=
    fun i _ ↦ mul_nonneg (hw.apply_nonneg i)
      (sub_nonneg.mpr (hmax _ (column_mem_vertexPolytope V i)))
  exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff j
    (Finset.mem_univ j))).resolve_right (sub_ne_zero.mpr hj.symm)

/-- **Simplicial-face zero-dimension theorem**: if `φ : (Fin d → ℝ) →ₗ[ℝ] ℝ` satisfies
`φ q ≤ φ p` on `vertexPolytope V` and `{Vᵀ j : φ (Vᵀ j) = φ p}` is affinely independent, then
`gbcSet V p` is a subsingleton and `Module.finrank ℝ (vectorSpan ℝ (gbcSet V p)) = 0`. -/
theorem gbcSet_subsingleton_of_supporting_functional {d n : ℕ} {V : Matrix (Fin d) (Fin n) ℝ}
    {p : Fin d → ℝ} (φ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (hmax : ∀ q ∈ vertexPolytope V, φ q ≤ φ p)
    (haff : AffineIndependent ℝ
      (fun j : {j : Fin n // φ (V.transpose j) = φ p} ↦ V.transpose j.1)) :
    (gbcSet V p).Subsingleton ∧ Module.finrank ℝ (vectorSpan ℝ (gbcSet V p)) = 0 := by
  classical
  have hsub : (gbcSet V p).Subsingleton := fun w₁ hw₁ w₂ hw₂ ↦ by
    rw [mem_gbcSet_iff] at hw₁ hw₂
    let Z : Finset (Fin n) := Finset.univ.filter fun j ↦ φ (V.transpose j) ≠ φ p
    have hZ_aff : AffineIndependent ℝ (fun j : {j : Fin n // j ∉ Z} ↦ V.transpose j.1) :=
      haff.comp_embedding (Equiv.subtypeEquivRight fun j ↦ by simp [Z]).toEmbedding
    have hker := (affineIndependent_compl_iff_ker_simplicialSquareMatrix_eq_bot V Z).mp hZ_aff
    rw [Submodule.eq_bot_iff] at hker; refine sub_eq_zero.mp (hker (w₁ - w₂) ?_)
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, simplicialSquareMatrix_mulVec_eq_zero_iff]
    refine ⟨⟨by rw [Matrix.mulVec_sub, hw₁.mulVec_eq, hw₂.mulVec_eq, sub_self],
      by simp [Pi.sub_apply, Finset.sum_sub_distrib, hw₁.sum_eq_one, hw₂.sum_eq_one]⟩,
      fun j hj ↦ ?_⟩
    have hne : φ (V.transpose j) ≠ φ p := (Finset.mem_filter.mp hj).2
    simp [facet_reducing_of_supporting_functional hw₁ φ hmax hne,
      facet_reducing_of_supporting_functional hw₂ φ hmax hne]
  exact ⟨hsub, by rw [vectorSpan_of_subsingleton ℝ hsub, finrank_bot]⟩
private lemma card_le_two_of_extremePoints_ker_le_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {F : Set E} {K : Submodule ℝ E} (hK : Module.finrank ℝ K ≤ 1)
    {ι : Type*} [Fintype ι] {f : ι → E} (hf : Function.Injective f)
    (hext : ∀ i, f i ∈ F.extremePoints ℝ) (hsub : ∀ i j, f i - f j ∈ K) : Fintype.card ι ≤ 2 := by
  have hmid : ∀ {a b c : E}, a ∈ F → b ∈ F → c ∈ F.extremePoints ℝ → a ≠ c →
      ∀ u : ℝ, 0 < u → u < 1 → c = a + u • (b - a) → False :=
    fun {a b c} ha hb hc hac u hu0 hu1 heq ↦ hac ((mem_extremePoints_iff_left.mp hc).2 a ha b hb
      ⟨1 - u, u, by linarith, hu0, by ring, by rw [sub_smul, one_smul, heq, smul_sub]; abel⟩)
  by_contra! hgt; obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin]; omega : Fintype.card (Fin 3) ≤ Fintype.card ι)
  let x₀ := f (g 0); let x₁ := f (g 1); let x₂ := f (g 2)
  have hx01 : x₀ ≠ x₁ := fun h ↦ by have := g.injective (hf h); norm_num at this
  have hx02 : x₀ ≠ x₂ := fun h ↦ by have := g.injective (hf h); norm_num at this
  have hx12 : x₁ ≠ x₂ := fun h ↦ by have := g.injective (hf h); norm_num at this
  have hspan_eq : (ℝ ∙ (x₁ - x₀)) = K := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (hsub (g 1) (g 0)))
    (hK.trans_eq (finrank_span_singleton (sub_ne_zero.mpr hx01.symm)).symm)
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (hspan_eq.symm ▸ hsub (g 2) (g 0))
  have hx₂_eq : x₂ = x₀ + t • (x₁ - x₀) := by rw [ht, add_sub_cancel]
  have hF0 := extremePoints_subset (hext (g 0))
  have hF1 := extremePoints_subset (hext (g 1)); have hF2 := extremePoints_subset (hext (g 2))
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have h1t : (1 - t) ≠ 0 := by linarith
    have hu_pos : 0 < (1 - t)⁻¹ := inv_pos.mpr (by linarith)
    have hcomb : (1 - t)⁻¹ • x₂ + ((-t) * (1 - t)⁻¹) • x₁ = x₀ := (smul_right_inj h1t).mp <| by
      rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ h1t, one_smul,
        show (1 - t) * (-t * (1 - t)⁻¹) = -t by field_simp, hx₂_eq, neg_smul, smul_sub, sub_smul,
        one_smul]; abel
    exact hx02.symm ((mem_extremePoints_iff_left.mp (hext (g 0))).2 x₂ hF2 x₁ hF1
      ⟨(1 - t)⁻¹, (-t) * (1 - t)⁻¹, hu_pos, mul_pos (by linarith) hu_pos, by field_simp; ring,
        hcomb⟩)
  · simp at hx₂_eq; exact hx02 hx₂_eq.symm
  · rcases lt_trichotomy t 1 with ht_lt1 | rfl | ht_gt1
    · exact hmid hF0 hF1 (hext (g 2)) hx02 t ht_pos ht_lt1 hx₂_eq
    · rw [one_smul, add_sub_cancel] at hx₂_eq; exact hx12 hx₂_eq.symm
    · exact hmid hF0 hF2 (hext (g 1)) hx01 t⁻¹ (inv_pos.mpr ht_pos) (inv_lt_one_of_one_lt₀ ht_gt1)
        (by rw [← ht, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul, add_sub_cancel])

private lemma affineIndependent_of_card_le_two_of_injective {E : Type*} [AddCommGroup E]
    [Module ℝ E] {ι : Type*} [Fintype ι] {f : ι → E} (hcard : Fintype.card ι ≤ 2)
    (hf : Function.Injective f) : AffineIndependent ℝ f := by
  rcases le_or_gt (Fintype.card ι) 1 with hle1 | hgt1
  · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hle1
    exact affineIndependent_of_subsingleton ℝ f
  · let e : Fin 2 ≃ ι := (Fintype.equivFinOfCardEq (by omega : Fintype.card ι = 2)).symm
    have hg_aff : AffineIndependent ℝ (f ∘ e) := by
      rw [affineIndependent_iff_of_fintype]; intro w hw_sum hw_vsub
      rw [Finset.weightedVSub_eq_linear_combination Finset.univ hw_sum, Fin.sum_univ_two] at hw_vsub
      rw [Fin.sum_univ_two] at hw_sum; have hw1 : w 1 = -w 0 := by linarith
      have hdiff : w 0 • (f (e 0) - f (e 1)) = 0 := by
        rw [smul_sub, sub_eq_add_neg, ← neg_smul, ← hw1]; exact hw_vsub
      have hne : f (e 0) - f (e 1) ≠ 0 :=
        sub_ne_zero.mpr fun h ↦ by have := e.injective (hf h); norm_num at this
      have hw0 : w 0 = 0 := (smul_eq_zero.mp hdiff).resolve_right hne
      intro i; fin_cases i <;> (simp only [Fin.zero_eta, Fin.mk_one]; linarith)
    convert hg_aff.comp_embedding e.symm.toEmbedding using 1; ext i; simp

/-- **Planar polygon boundary theorem (`d = 2`)**: if `V : Matrix (Fin 2) (Fin n) ℝ` (`2 < n`,
`finrank ker = n - 3`) has pairwise distinct extreme-point columns, then at every boundary point
`p ∈ frontier (vertexPolytope V)`, `(gbcSet V p).Subsingleton` and
`Module.finrank ℝ (vectorSpan ℝ (gbcSet V p)) = 0`. -/
theorem finrank_vectorSpan_gbcSet_eq_zero_of_frontier_fin_two {n : ℕ}
    {V : Matrix (Fin 2) (Fin n) ℝ} (hn : 2 < n)
    (hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = n - 3)
    (hinj : Function.Injective V.transpose)
    (hext : ∀ j : Fin n, V.transpose j ∈ (vertexPolytope V).extremePoints ℝ)
    {p : Fin 2 → ℝ} (hp : p ∈ frontier (vertexPolytope V)) :
    (gbcSet V p).Subsingleton ∧ Module.finrank ℝ (vectorSpan ℝ (gbcSet V p)) = 0 := by
  let P := vertexPolytope V
  have hfr : p ∈ P \ interior P := by rwa [← (isClosed_vertexPolytope V).frontier_eq]
  obtain ⟨q₀, hq₀⟩ := interior_vertexPolytope_nonempty V hn (by omega); obtain ⟨l, hl_lt⟩ :=
    geometric_hahn_banach_open_point (convex_vertexPolytope V).interior isOpen_interior hfr.2
  have hmax : ∀ q ∈ P, l q ≤ l p := fun q hq ↦ closure_minimal (fun u hu ↦ (hl_lt u hu).le)
    (isClosed_le l.continuous continuous_const) <| by
      rw [(convex_vertexPolytope V).closure_interior_eq_closure_of_nonempty_interior ⟨q₀, hq₀⟩,
        (isClosed_vertexPolytope V).closure_eq]; exact hq
  let φ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := l.toLinearMap
  have hrange_pos : 1 ≤ Module.finrank ℝ (LinearMap.range φ) :=
    Submodule.one_le_finrank_iff.mpr fun hbot ↦ by
      have hmem : φ (p - q₀) ∈ (⊥ : Submodule ℝ ℝ) := by
        rw [← hbot]; exact LinearMap.mem_range_self φ (p - q₀)
      have h0 : l p - l q₀ = 0 := by simpa [φ, Submodule.mem_bot, map_sub] using hmem
      linarith [hl_lt q₀ hq₀]
  have hrn : Module.finrank ℝ (LinearMap.range φ) + Module.finrank ℝ (LinearMap.ker φ) = 2 := by
    simpa using LinearMap.finrank_range_add_finrank_ker φ
  let F : Set (Fin 2 → ℝ) := {x ∈ P | φ x = φ p}; let J := {j : Fin n // φ (V.transpose j) = φ p}
  have hf_inj : Function.Injective (fun j : J ↦ V.transpose j.1) := hinj.comp Subtype.val_injective
  have hf_ext : ∀ j : J, V.transpose j.1 ∈ F.extremePoints ℝ := fun j ↦
    mem_extremePoints_iff_left.mpr ⟨⟨column_mem_vertexPolytope V j.1, j.2⟩,
      fun x hx y hy hseg ↦ (mem_extremePoints_iff_left.mp (hext j.1)).2 x hx.1 y hy.1 hseg⟩
  have hf_sub : ∀ j₁ j₂ : J, V.transpose j₁.1 - V.transpose j₂.1 ∈ LinearMap.ker φ :=
    fun j₁ j₂ ↦ by rw [LinearMap.mem_ker, map_sub, j₁.2, j₂.2, sub_self]
  exact gbcSet_subsingleton_of_supporting_functional φ hmax
    (affineIndependent_of_card_le_two_of_injective
      (card_le_two_of_extremePoints_ker_le_one (by omega) hf_inj hf_ext hf_sub) hf_inj)

private lemma column_mem_extremePoints_of_strict_max {d n : ℕ} (V : Matrix (Fin d) (Fin n) ℝ)
    (j : Fin n) (φ : (Fin d → ℝ) →ₗ[ℝ] ℝ)
    (hstrict : ∀ k : Fin n, k ≠ j → φ (V.transpose k) < φ (V.transpose j)) :
    V.transpose j ∈ (vertexPolytope V).extremePoints ℝ := by
  have hle : ∀ x ∈ vertexPolytope V, φ x ≤ φ (V.transpose j) := by
    rw [vertexPolytope_def]; refine convexHull_min ?_ ((convex_Iic _).linear_preimage φ)
    rintro _ ⟨k, rfl⟩; by_cases hkj : k = j <;> [exact hkj ▸ le_rfl; exact (hstrict k hkj).le]
  rw [mem_extremePoints_iff_left]
  refine ⟨column_mem_vertexPolytope V j, fun x hx y hy ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
  have hφcomb : a * (φ (V.transpose j) - φ x) + b * (φ (V.transpose j) - φ y) = 0 := by
    have h := congr_arg φ hcomb; simp only [map_add, map_smul, smul_eq_mul] at h
    calc a * (φ (V.transpose j) - φ x) + b * (φ (V.transpose j) - φ y)
        = (a + b) * φ (V.transpose j) - (a * φ x + b * φ y) := by ring
      _ = 0 := by rw [hab, one_mul, h, sub_self]
  have hφx : φ x = φ (V.transpose j) := (sub_eq_zero.mp ((mul_eq_zero.mp
    (((add_eq_zero_iff_of_nonneg (mul_nonneg ha.le (sub_nonneg.mpr (hle x hx)))
      (mul_nonneg hb.le (sub_nonneg.mpr (hle y hy)))).mp hφcomb).1)).resolve_left ha.ne')).symm
  obtain ⟨w, hw⟩ := (mem_vertexPolytope_iff_gbcSet_nonempty V x).mp hx; rw [mem_gbcSet_iff] at hw
  have hwk0 : ∀ k ≠ j, w k = 0 := fun k hkj ↦
    facet_reducing_of_supporting_functional hw φ (fun q hq ↦ (hle q hq).trans_eq hφx.symm)
      (hφx ▸ (hstrict k hkj).ne)
  have hwj1 : w j = 1 := by
    rw [← hw.sum_eq_one, Finset.sum_eq_single j (fun k _ hk ↦ hwk0 k hk) (by simp)]
  rw [← hw.mulVec_eq, mulVec_eq_sum_transpose,
    Finset.sum_eq_single j (fun k _ hk ↦ by rw [hwk0 k hk, zero_smul]) (by simp), hwj1, one_smul]

/-- The `3 × 5` vertex matrix of the 3D square pyramid with base vertices
`(0, 0, 0)`, `(1, 0, 0)`, `(1, 1, 0)`, `(0, 1, 0)` and apex `(0, 0, 1)`. -/
def pyramidMatrix : Matrix (Fin 3) (Fin 5) ℝ := Matrix.of fun
  | ⟨0, _⟩, j => ![0, 1, 1, 0, 0] j | ⟨1, _⟩, j => ![0, 0, 1, 1, 0] j
  | ⟨2, _⟩, j => ![0, 0, 0, 0, 1] j
theorem pyramidMatrix_def : pyramidMatrix = Matrix.of fun
  | (⟨0, _⟩ : Fin 3), j => (![0, 1, 1, 0, 0] : Fin 5 → ℝ) j
  | ⟨1, _⟩, j => ![0, 0, 1, 1, 0] j | ⟨2, _⟩, j => ![0, 0, 0, 0, 1] j := by rfl
@[simp, grind =] theorem pyramidMatrix_zero (j : Fin 5) :
    pyramidMatrix 0 j = ![0, 1, 1, 0, 0] j := by rfl
@[simp, grind =] theorem pyramidMatrix_one (j : Fin 5) :
    pyramidMatrix 1 j = ![0, 0, 1, 1, 0] j := by rfl
@[simp, grind =] theorem pyramidMatrix_two (j : Fin 5) :
    pyramidMatrix 2 j = ![0, 0, 0, 0, 1] j := by rfl
@[simp, grind =] theorem pyramidMatrix_mulVec_apply (w : Fin 5 → ℝ) (i : Fin 3) :
    (pyramidMatrix *ᵥ w) i = ![w 1 + w 2, w 2 + w 3, w 4] i := by
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]

/-- The kernel of `(gbcMatrix pyramidMatrix).mulVecLin` has dimension `1` (`= 5 - 3 - 1`). -/
theorem finrank_ker_gbcMatrix_pyramidMatrix :
    Module.finrank ℝ (LinearMap.ker (gbcMatrix pyramidMatrix).mulVecLin) = 1 := by
  let v₀ : Fin 5 → ℝ := ![1, -1, 1, -1, 0]
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ by have := congr_fun h 0; norm_num [v₀] at this
  have hspan : LinearMap.ker (gbcMatrix pyramidMatrix).mulVecLin = ℝ ∙ v₀ := by
    ext z; rw [mem_ker_gbcMatrix_mulVecLin_iff, Submodule.mem_span_singleton]
    refine ⟨?_, fun ⟨c, hc⟩ ↦ hc ▸ ⟨funext fun i ↦ by fin_cases i <;> simp [v₀],
      by simp [Fin.sum_univ_five, v₀]⟩⟩
    rintro ⟨hVz, hsum⟩
    have h0 := congr_fun hVz 0; have h1 := congr_fun hVz 1; have h2 := congr_fun hVz 2
    simp only [pyramidMatrix_mulVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.zero_apply] at h0 h1 h2
    simp only [Matrix.cons_val] at h2; rw [Fin.sum_univ_five] at hsum
    exact ⟨z 0, funext fun j ↦ by fin_cases j <;> simp [v₀] <;> linarith⟩
  rw [hspan]; exact finrank_span_singleton hv₀_ne

/-- All `5` columns of `pyramidMatrix` are pairwise distinct. -/
theorem injective_transpose_pyramidMatrix : Function.Injective pyramidMatrix.transpose := by
  intro i j h; have h0 := congr_fun h 0; have h1 := congr_fun h 1; have h2 := congr_fun h 2
  fin_cases i <;> fin_cases j <;> simp at h0 h1 h2 ⊢

private def pyramidStrictDir : Fin 5 → Fin 3 → ℝ
  | ⟨0, _⟩ => ![-1, -1, -1] | ⟨1, _⟩ => ![1, -1, -1] | ⟨2, _⟩ => ![1, 1, -1]
  | ⟨3, _⟩ => ![-1, 1, -1]  | ⟨4, _⟩ => ![0, 0, 1]

/-- All `5` columns of `pyramidMatrix` are extreme points of `vertexPolytope pyramidMatrix`. -/
theorem column_mem_extremePoints_pyramidMatrix (j : Fin 5) :
    pyramidMatrix.transpose j ∈ (vertexPolytope pyramidMatrix).extremePoints ℝ := by
  let dir := pyramidStrictDir j; let φ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    dir 0 • LinearMap.proj 0 + dir 1 • LinearMap.proj 1 + dir 2 • LinearMap.proj 2
  refine column_mem_extremePoints_of_strict_max pyramidMatrix j φ fun k hk ↦ ?_
  (fin_cases j <;> fin_cases k <;>
    first | exact False.elim (hk rfl) | simp [φ, dir, pyramidStrictDir]); norm_num

/-- Center `(1/2, 1/2, 0)` of the square base facet of `pyramidMatrix`. -/
noncomputable def pyramidBaseCenter : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
theorem pyramidBaseCenter_def : pyramidBaseCenter = ![1 / 2, 1 / 2, 0] := by rfl
@[simp, grind =] theorem pyramidBaseCenter_apply (i : Fin 3) :
    pyramidBaseCenter i = ![1 / 2, 1 / 2, 0] i := by rfl

private lemma isFeasibleGbc_pyramidBase_first :
    IsFeasibleGbc pyramidMatrix pyramidBaseCenter ![1 / 2, 0, 1 / 2, 0, 0] :=
  isFeasibleGbc_iff.mpr ⟨⟨funext fun i ↦ by fin_cases i <;> simp,
    by norm_num [Fin.sum_univ_five]⟩, fun j ↦ by fin_cases j <;> simp⟩
private lemma isFeasibleGbc_pyramidBase_second :
    IsFeasibleGbc pyramidMatrix pyramidBaseCenter ![0, 1 / 2, 0, 1 / 2, 0] :=
  isFeasibleGbc_iff.mpr ⟨⟨funext fun i ↦ by fin_cases i <;> simp,
    by norm_num [Fin.sum_univ_five]⟩, fun j ↦ by fin_cases j <;> simp⟩

/-- The base center `pyramidBaseCenter` lies on `frontier (vertexPolytope pyramidMatrix)`. -/
theorem pyramidBaseCenter_mem_frontier_vertexPolytope :
    pyramidBaseCenter ∈ frontier (vertexPolytope pyramidMatrix) := by
  rw [(isClosed_vertexPolytope pyramidMatrix).frontier_eq]
  refine ⟨isFeasibleGbc_pyramidBase_first.mem_vertexPolytope, fun hint ↦ ?_⟩
  obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  let q : Fin 3 → ℝ := ![1 / 2, 1 / 2, -(ε / 2)]
  have hq_ball : q ∈ Metric.ball pyramidBaseCenter ε := Metric.mem_ball.mpr
    ((dist_pi_lt_iff hε_pos).mpr fun i ↦ by fin_cases i <;> (simp [q, abs_of_pos hε_pos]; linarith))
  obtain ⟨w, hw⟩ := (mem_vertexPolytope_iff_gbcSet_nonempty pyramidMatrix q).mp (hball hq_ball)
  rw [mem_gbcSet_iff] at hw; have hq2 : 0 ≤ q 2 := by
    rw [← hw.mulVec_eq, pyramidMatrix_mulVec_apply]; exact hw.apply_nonneg 4
  simp [q] at hq2; linarith

/-- At `pyramidBaseCenter ∈ frontier (vertexPolytope pyramidMatrix)`,
`Module.finrank ℝ (vectorSpan ℝ (gbcSet pyramidMatrix pyramidBaseCenter)) = 1` (`≠ 0`). -/
theorem finrank_vectorSpan_gbcSet_pyramidBaseCenter :
    Module.finrank ℝ (vectorSpan ℝ (gbcSet pyramidMatrix pyramidBaseCenter)) = 1 := by
  have hle := finrank_vectorSpan_gbcSet_le finrank_ker_gbcMatrix_pyramidMatrix pyramidBaseCenter
  let w₁ : Fin 5 → ℝ := ![1 / 2, 0, 1 / 2, 0, 0]; let w₂ : Fin 5 → ℝ := ![0, 1 / 2, 0, 1 / 2, 0]
  have hpos : 1 ≤ Module.finrank ℝ (vectorSpan ℝ (gbcSet pyramidMatrix pyramidBaseCenter)) :=
    Submodule.one_le_finrank_iff.mpr fun hbot ↦ by
      have hmem : w₁ -ᵥ w₂ ∈ (⊥ : Submodule ℝ (Fin 5 → ℝ)) := by
        rw [← hbot]; exact vsub_mem_vectorSpan ℝ
          (mem_gbcSet_iff.mpr isFeasibleGbc_pyramidBase_first)
          (mem_gbcSet_iff.mpr isFeasibleGbc_pyramidBase_second)
      have h0 := congr_fun ((Submodule.mem_bot ℝ).mp hmem) 0; norm_num [w₁, w₂] at h0
  omega

/-- Deleting vertex `4` (`cyclicZeroSet 5 3 4 = {4}`) leaves the `4` coplanar square-base vertices,
which are not affinely independent in `ℝ³`. -/
theorem not_affineIndependent_pyramidMatrix_cyclicZeroSet_four :
    ¬ AffineIndependent ℝ
      (fun j : {j : Fin 5 // j ∉ cyclicZeroSet 5 3 4} ↦ pyramidMatrix.transpose j.1) := by
  rw [affineIndependent_compl_iff_ker_simplicialSquareMatrix_eq_bot,
    cyclicZeroSet_eq_singleton_of_sub_eq_one rfl 4, Submodule.eq_bot_iff]
  intro hbot; let z : Fin 5 → ℝ := ![1, -1, 1, -1, 0]
  have hz_mem : z ∈ LinearMap.ker (simplicialSquareMatrix pyramidMatrix {4}).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, simplicialSquareMatrix_mulVec_eq_zero_iff]
    exact ⟨⟨funext fun i ↦ by fin_cases i <;> simp [z], by simp [Fin.sum_univ_five, z]⟩,
      fun j hj ↦ by rw [Finset.mem_singleton.mp hj]; simp [z]⟩
  have h0 := congr_fun (hbot z hz_mem) 0; norm_num [z] at h0

/-- For `i = 4` (`cyclicZeroSet 5 3 4 = {4}`), there exists `p ∈ vertexPolytope pyramidMatrix` for
which `IsSimplicialSol pyramidMatrix (cyclicZeroSet 5 3 4) p` does not have a unique solution. -/
theorem exists_not_existsUnique_isSimplicialSol_pyramidMatrix :
    ∃ p ∈ vertexPolytope pyramidMatrix,
      ¬ ∃! σ : Fin 5 → ℝ, IsSimplicialSol pyramidMatrix (cyclicZeroSet 5 3 4) p σ := by
  refine ⟨pyramidBaseCenter, isFeasibleGbc_pyramidBase_first.mem_vertexPolytope, ?_⟩
  rw [cyclicZeroSet_eq_singleton_of_sub_eq_one rfl 4]; rintro ⟨_, -, huniq⟩
  have h1 : IsSimplicialSol pyramidMatrix {4} pyramidBaseCenter ![1 / 2, 0, 1 / 2, 0, 0] :=
    isSimplicialSol_iff_gbcMatrix.mpr ⟨isFeasibleGbc_pyramidBase_first.gbcMatrix_mulVec_eq,
      fun j hj ↦ by rw [Finset.mem_singleton.mp hj]; simp⟩
  have h2 : IsSimplicialSol pyramidMatrix {4} pyramidBaseCenter ![0, 1 / 2, 0, 1 / 2, 0] :=
    isSimplicialSol_iff_gbcMatrix.mpr ⟨isFeasibleGbc_pyramidBase_second.gbcMatrix_mulVec_eq,
      fun j hj ↦ by rw [Finset.mem_singleton.mp hj]; simp⟩
  have h0 := congr_fun ((huniq _ h1).trans (huniq _ h2).symm) 0; norm_num at h0

end BoundaryAndPyramid

/-! ### 5. Rational general-position pentagon and repaired simplicial convex-hull theorems -/

section PentagonAndRepairs

/-- Rational `2 × 5` vertex matrix of a convex pentagon in general position with columns
`v₀ = (2, 0)`, `v₁ = (1, 2)`, `v₂ = (-2, 1)`, `v₃ = (-2, -1)`, and `v₄ = (1, -2)`. -/
def pentagonMatrix : Matrix (Fin 2) (Fin 5) ℝ := Matrix.of fun
  | ⟨0, _⟩, j => ![2, 1, -2, -2, 1] j | ⟨1, _⟩, j => ![0, 2, 1, -1, -2] j
theorem pentagonMatrix_def : pentagonMatrix = Matrix.of fun
  | (⟨0, _⟩ : Fin 2), j => (![2, 1, -2, -2, 1] : Fin 5 → ℝ) j
  | ⟨1, _⟩, j => ![0, 2, 1, -1, -2] j := by rfl
@[simp, grind =] theorem pentagonMatrix_zero (j : Fin 5) :
    pentagonMatrix 0 j = ![2, 1, -2, -2, 1] j := by rfl
@[simp, grind =] theorem pentagonMatrix_one (j : Fin 5) :
    pentagonMatrix 1 j = ![0, 2, 1, -1, -2] j := by rfl
@[simp, grind =] theorem pentagonMatrix_mulVec_apply (w : Fin 5 → ℝ) (i : Fin 2) :
    (pentagonMatrix *ᵥ w) i =
      ![2 * w 0 + w 1 - 2 * w 2 - 2 * w 3 + w 4, 2 * w 1 + w 2 - w 3 - 2 * w 4] i := by
  fin_cases i <;> (simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]; ring)

/-- All `5` columns of `pentagonMatrix` are pairwise distinct. -/
theorem injective_transpose_pentagonMatrix : Function.Injective pentagonMatrix.transpose := by
  intro i j h; have h0 := congr_fun h 0; have h1 := congr_fun h 1
  fin_cases i <;> fin_cases j <;> simp at h0 h1 ⊢ <;> linarith

private def pentagonStrictDir : Fin 5 → Fin 2 → ℝ
  | ⟨0, _⟩ => ![1, 0]   | ⟨1, _⟩ => ![0, 1] | ⟨2, _⟩ => ![-1, 1]
  | ⟨3, _⟩ => ![-1, -1] | ⟨4, _⟩ => ![0, -1]

/-- All `5` columns of `pentagonMatrix` are extreme points of `vertexPolytope pentagonMatrix`. -/
theorem column_mem_extremePoints_pentagonMatrix (j : Fin 5) :
    pentagonMatrix.transpose j ∈ (vertexPolytope pentagonMatrix).extremePoints ℝ := by
  let dir := pentagonStrictDir j
  let φ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := dir 0 • LinearMap.proj 0 + dir 1 • LinearMap.proj 1
  refine column_mem_extremePoints_of_strict_max pentagonMatrix j φ fun k hk ↦ ?_
  (fin_cases j <;> fin_cases k <;>
    first | exact False.elim (hk rfl) | simp [φ, dir, pentagonStrictDir]) <;> norm_num

/-- General-position property of `pentagonMatrix`: for every `2`-element zero-index set
`Z : Finset (Fin 5)`, the `3` remaining columns `{Vᵀ j : j ∉ Z}` are affinely independent. -/
theorem affineIndependent_pentagonMatrix_of_card_eq_two {Z : Finset (Fin 5)} (hZ : Z.card = 2) :
    AffineIndependent ℝ (fun j : {j : Fin 5 // j ∉ Z} ↦ pentagonMatrix.transpose j.1) := by
  rw [affineIndependent_compl_iff_ker_simplicialSquareMatrix_eq_bot, Submodule.eq_bot_iff]
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hZ; intro z hz
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, simplicialSquareMatrix_mulVec_eq_zero_iff] at hz
  rcases hz with ⟨⟨hVz, hsum⟩, hzZ⟩; have h0 := congr_fun hVz 0; have h1 := congr_fun hVz 1
  simp only [pentagonMatrix_mulVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.zero_apply] at h0 h1
  rw [Fin.sum_univ_five] at hsum; have hza : z a = 0 := hzZ a (Finset.mem_insert_self a {b})
  have hzb : z b = 0 := hzZ b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  ext j; fin_cases a <;> fin_cases b; all_goals first
    | exact False.elim (hab rfl)
    | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hza hzb; fin_cases j <;>
         (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply]; linarith))

/-- The kernel of `(gbcMatrix pentagonMatrix).mulVecLin` has dimension `2` (`= 5 - 2 - 1`). -/
theorem finrank_ker_gbcMatrix_pentagonMatrix :
    Module.finrank ℝ (LinearMap.ker (gbcMatrix pentagonMatrix).mulVecLin) = 2 := by
  refine (finrank_ker_gbcMatrix_eq_iff_surjective pentagonMatrix (by decide)).mpr fun y ↦ ?_
  have hbij := (bijective_simplicialSquareMatrix_iff_affineIndependent_compl (by decide)
    (Z := ({3, 4} : Finset (Fin 5))) (by decide)).mpr
      (affineIndependent_pentagonMatrix_of_card_eq_two (by decide))
  obtain ⟨σ, hσ⟩ := hbij.2 (Sum.elim y 0)
  exact ⟨σ, funext fun r ↦ by simpa [Matrix.mulVecLin_apply] using congr_fun hσ (Sum.inl r)⟩

/-- The origin `0 : Fin 2 → ℝ` lies in `interior (vertexPolytope pentagonMatrix)`. -/
theorem zero_mem_interior_vertexPolytope_pentagonMatrix :
    (0 : Fin 2 → ℝ) ∈ interior (vertexPolytope pentagonMatrix) := by
  let U : Set (Fin 2 → ℝ) := {q | |q 0| < 1 ∧ |q 1| < 1 / 4}; have hU_open : IsOpen U :=
    (isOpen_lt (continuous_abs.comp (continuous_apply 0)) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (continuous_apply 1)) continuous_const)
  refine interior_maximal (fun q hq ↦ ?_) hU_open (by norm_num [U])
  have hq0 := abs_lt.mp hq.1; have hq1 := abs_lt.mp hq.2
  let w : Fin 5 → ℝ := ![(2 + q 0) / 4, 0, (2 - q 0 + 4 * q 1) / 8, (2 - q 0 - 4 * q 1) / 8, 0]
  refine (isFeasibleGbc_iff.mpr ⟨⟨?_, ?_⟩, fun j ↦ ?_⟩ : IsFeasibleGbc pentagonMatrix q w)
    |>.mem_vertexPolytope
  · ext i; fin_cases i <;> (simp [w]; ring)
  · simp [Fin.sum_univ_five, w]; ring
  · fin_cases j <;> simp [w] <;> linarith

/-- The origin `0 : Fin 2 → ℝ` belongs to `vertexPolytope pentagonMatrix`. -/
theorem zero_mem_vertexPolytope_pentagonMatrix : (0 : Fin 2 → ℝ) ∈ vertexPolytope pentagonMatrix :=
  interior_subset zero_mem_interior_vertexPolytope_pentagonMatrix
private noncomputable def pentagonCyclicAtZero : Fin 5 → Fin 5 → ℝ
  | ⟨0, _⟩ => ![0, 0, 5 / 6, -1 / 2, 2 / 3] | ⟨1, _⟩ => ![5 / 7, 0, 0, 4 / 7, -2 / 7]
  | ⟨2, _⟩ => ![-1, 1, 0, 0, 1]             | ⟨3, _⟩ => ![5 / 7, -2 / 7, 4 / 7, 0, 0]
  | ⟨4, _⟩ => ![0, 2 / 3, -1 / 2, 5 / 6, 0]
private lemma eq_cyclicSimplicialCoords_pentagon_zero (i : Fin 5) :
    pentagonCyclicAtZero i = cyclicSimplicialCoords pentagonMatrix i 0 := by
  have hcard : (cyclicZeroSet 5 2 i).card = 2 := card_cyclicZeroSet (by decide) i
  have hcyc : cyclicZeroSet 5 2 0 = {0, 1} ∧ cyclicZeroSet 5 2 1 = {1, 2} ∧
      cyclicZeroSet 5 2 2 = {2, 3} ∧ cyclicZeroSet 5 2 3 = {3, 4} ∧
      cyclicZeroSet 5 2 4 = {4, 0} := by decide
  refine eq_simplicialCoords_of_isSimplicialSol (by decide) hcard
    (affineIndependent_pentagonMatrix_of_card_eq_two hcard) (isSimplicialSol_iff.mpr ⟨⟨?_, ?_⟩, ?_⟩)
  · ext r; fin_cases i <;> fin_cases r <;> simp [pentagonCyclicAtZero] <;> norm_num
  · fin_cases i <;> simp [Fin.sum_univ_five, pentagonCyclicAtZero] <;> norm_num
  · intro j hj; fin_cases i <;> fin_cases j <;> simp_all [pentagonCyclicAtZero]

/-- At `p = 0 ∈ interior (vertexPolytope pentagonMatrix)`, none of the `5` circularly contiguous
simplicial coordinate vectors `cyclicSimplicialCoords pentagonMatrix i 0` is nonnegative. -/
theorem forall_not_nonneg_cyclicSimplicialCoords_pentagon_zero (i : Fin 5) :
    ¬ (0 ≤ cyclicSimplicialCoords pentagonMatrix i 0) := by
  rw [← eq_cyclicSimplicialCoords_pentagon_zero i]; intro hnn
  have h := hnn (![3, 4, 0, 1, 2] i)
  fin_cases i <;> (simp [pentagonCyclicAtZero] at h; norm_num at h)

/-- The `5` distinct extreme points of `gbcSet pentagonMatrix 0`, corresponding to the `5`
non-contiguous diagonal zero-index pairs `{1, 4}`, `{0, 2}`, `{0, 3}`, `{2, 4}`, `{1, 3}`. -/
noncomputable def pentagonZeroExtreme : Fin 5 → Fin 5 → ℝ
  | ⟨0, _⟩ => ![1 / 2, 0, 1 / 4, 1 / 4, 0]  | ⟨1, _⟩ => ![0, 5 / 12, 0, 1 / 3, 1 / 4]
  | ⟨2, _⟩ => ![0, 1 / 4, 1 / 3, 0, 5 / 12] | ⟨3, _⟩ => ![1 / 3, 2 / 9, 0, 4 / 9, 0]
  | ⟨4, _⟩ => ![1 / 3, 0, 4 / 9, 0, 2 / 9]
theorem pentagonZeroExtreme_def : pentagonZeroExtreme = fun
  | ⟨0, _⟩ => (![1 / 2, 0, 1 / 4, 1 / 4, 0] : Fin 5 → ℝ)
  | ⟨1, _⟩ => ![0, 5 / 12, 0, 1 / 3, 1 / 4] | ⟨2, _⟩ => ![0, 1 / 4, 1 / 3, 0, 5 / 12]
  | ⟨3, _⟩ => ![1 / 3, 2 / 9, 0, 4 / 9, 0]  | ⟨4, _⟩ => ![1 / 3, 0, 4 / 9, 0, 2 / 9] := by rfl
private def pentagonDiagZeroSet : Fin 5 → Finset (Fin 5) :=
  ![{1, 4}, {0, 2}, {0, 3}, {2, 4}, {1, 3}]
private lemma eq_simplicialCoords_pentagonDiagZeroSet (k : Fin 5) :
    pentagonZeroExtreme k = simplicialCoords pentagonMatrix (pentagonDiagZeroSet k) 0 := by
  have hcard : (pentagonDiagZeroSet k).card = 2 := by fin_cases k <;> decide
  refine eq_simplicialCoords_of_isSimplicialSol (by decide) hcard
    (affineIndependent_pentagonMatrix_of_card_eq_two hcard) (isSimplicialSol_iff.mpr ⟨⟨?_, ?_⟩, ?_⟩)
  · ext r; fin_cases k <;> fin_cases r <;> simp [pentagonZeroExtreme] <;> norm_num
  · fin_cases k <;> simp [Fin.sum_univ_five, pentagonZeroExtreme] <;> norm_num
  · intro j hj; fin_cases k <;> fin_cases j <;> simp_all [pentagonDiagZeroSet, pentagonZeroExtreme]
private lemma nonneg_pentagonZeroExtreme (k : Fin 5) : 0 ≤ pentagonZeroExtreme k := fun j ↦ by
  fin_cases k <;> fin_cases j <;> simp [pentagonZeroExtreme] <;> norm_num

/-- All `5` vectors `pentagonZeroExtreme k` are pairwise distinct. -/
theorem injective_pentagonZeroExtreme : Function.Injective pentagonZeroExtreme := by
  intro a b h; have h0 := congr_fun h 0; have h1 := congr_fun h 1; have h2 := congr_fun h 2
  fin_cases a <;> fin_cases b <;> simp [pentagonZeroExtreme] at h0 h1 h2 ⊢

/-- Each `pentagonZeroExtreme k` is an extreme point of `gbcSet pentagonMatrix 0`. -/
theorem pentagonZeroExtreme_mem_extremePoints_gbcSet (k : Fin 5) :
    pentagonZeroExtreme k ∈ (gbcSet pentagonMatrix 0).extremePoints ℝ := by
  have hcard : (pentagonDiagZeroSet k).card = 2 := by fin_cases k <;> decide
  have hnn : 0 ≤ simplicialCoords pentagonMatrix (pentagonDiagZeroSet k) 0 := by
    rw [← eq_simplicialCoords_pentagonDiagZeroSet k]; exact nonneg_pentagonZeroExtreme k
  rw [eq_simplicialCoords_pentagonDiagZeroSet k]
  exact simplicialCoords_mem_extremePoints_gbcSet (by decide) hcard
    (affineIndependent_pentagonMatrix_of_card_eq_two hcard) hnn
private lemma card_eq_two_fin_five_classification : ∀ Z : Finset (Fin 5), Z.card = 2 →
    (∃ i : Fin 5, Z = cyclicZeroSet 5 2 i) ∨ (∃ k : Fin 5, Z = pentagonDiagZeroSet k) := by decide

/-- The extreme points of `gbcSet pentagonMatrix 0` equal `Set.range pentagonZeroExtreme`. -/
theorem extremePoints_gbcSet_pentagon_zero_eq_range :
    (gbcSet pentagonMatrix 0).extremePoints ℝ = Set.range pentagonZeroExtreme := by
  refine Set.Subset.antisymm (fun w hw ↦ ?_)
    (Set.range_subset_iff.mpr pentagonZeroExtreme_mem_extremePoints_gbcSet)
  obtain ⟨Z, hZ, -, rfl, hnn⟩ := (mem_extremePoints_gbcSet_iff_exists_simplicialCoords (by decide)
    finrank_ker_gbcMatrix_pentagonMatrix).mp hw
  rcases card_eq_two_fin_five_classification Z hZ with ⟨i, rfl⟩ | ⟨k, rfl⟩
  · exact False.elim (forall_not_nonneg_cyclicSimplicialCoords_pentagon_zero i hnn)
  · exact ⟨k, eq_simplicialCoords_pentagonDiagZeroSet k⟩

/-- At `p = 0`, `gbcSet pentagonMatrix 0` has `5` extreme points (`5 > 5 - 2 = 3`). -/
theorem ncard_extremePoints_gbcSet_pentagon_zero :
    ((gbcSet pentagonMatrix 0).extremePoints ℝ).ncard = 5 := by
  rw [extremePoints_gbcSet_pentagon_zero_eq_range,
    Set.ncard_range_of_injective injective_pentagonZeroExtreme, Nat.card_fin]

/-- For every `S : Finset (Fin 5 → ℝ)` of size `S.card ≤ 3` (`= 5 - 2`),
`convexHull ℝ (S : Set (Fin 5 → ℝ)) ≠ gbcSet pentagonMatrix 0`. -/
theorem not_exists_card_le_three_convexHull_eq_gbcSet_pentagon_zero
    {S : Finset (Fin 5 → ℝ)} (hS : S.card ≤ 3) :
    convexHull ℝ (S : Set (Fin 5 → ℝ)) ≠ gbcSet pentagonMatrix 0 := by
  intro heq; have hle := Set.ncard_le_ncard (heq ▸ extremePoints_convexHull_subset) S.finite_toSet
  rw [ncard_extremePoints_gbcSet_pentagon_zero, Set.ncard_coe_finset] at hle; omega

/-- **Full convex-hull generation over feasible affinely independent simplicial coordinates**:
`gbcSet V p` equals the convex hull of all nonnegative `simplicialCoords V Z p` over subsets `Z`
of size `n - d - 1` with affinely independent complement columns. -/
theorem gbcSet_eq_convexHull_feasible_simplicialCoords {d n : ℕ} {V : Matrix (Fin d) (Fin n) ℝ}
    (hnd : d < n) (hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = n - d - 1)
    (p : Fin d → ℝ) : let G := {σ : Fin n → ℝ | ∃ Z : Finset (Fin n), Z.card = n - d - 1 ∧
      AffineIndependent ℝ (fun j : {j : Fin n // j ∉ Z} ↦ V.transpose j.1) ∧
      σ = simplicialCoords V Z p ∧ 0 ≤ σ}
    G ⊆ (gbcSet V p).extremePoints ℝ ∧ gbcSet V p = convexHull ℝ G := by
  have hext : {σ : Fin n → ℝ | ∃ Z : Finset (Fin n), Z.card = n - d - 1 ∧
      AffineIndependent ℝ (fun j : {j : Fin n // j ∉ Z} ↦ V.transpose j.1) ∧
      σ = simplicialCoords V Z p ∧ 0 ≤ σ} = (gbcSet V p).extremePoints ℝ :=
    Set.ext fun _ ↦ (mem_extremePoints_gbcSet_iff_exists_simplicialCoords hnd hker).symm
  exact ⟨hext.le, hext ▸ ((isCompact_gbcSet V p).convexHull_extremePoints (convex_gbcSet V p)).symm⟩

/-- **Pointwise Carathéodory representation by simplicial vertices**: every `w ∈ gbcSet V p` lies
in the convex hull of at most `n - d` feasible affinely independent simplicial extreme points. -/
theorem exists_simplicial_finset_card_le_sub_mem_convexHull {d n : ℕ}
    {V : Matrix (Fin d) (Fin n) ℝ} {p : Fin d → ℝ} {w : Fin n → ℝ} (hnd : d < n)
    (hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = n - d - 1)
    (hw : w ∈ gbcSet V p) :
    ∃ S : Finset (Fin n → ℝ), S.card ≤ n - d ∧ w ∈ convexHull ℝ (S : Set (Fin n → ℝ)) ∧
      ∀ σ ∈ S, σ ∈ (gbcSet V p).extremePoints ℝ ∧ ∃ Z : Finset (Fin n), Z.card = n - d - 1 ∧
        AffineIndependent ℝ (fun j : {j : Fin n // j ∉ Z} ↦ V.transpose j.1) ∧
        σ = simplicialCoords V Z p ∧ 0 ≤ σ := by
  obtain ⟨S, hS_sub, hS_card, hwS⟩ := exists_finset_card_le_sub_mem_convexHull_gbcSet hnd hker hw
  exact ⟨S, hS_card, hwS, fun σ hσ ↦
    ⟨hS_sub hσ, (mem_extremePoints_gbcSet_iff_exists_simplicialCoords hnd hker).mp (hS_sub hσ)⟩⟩

/-- **Codimension-one circular simplicial convex-hull theorem (`n = d + 2`)**: when `n = d + 2` and
every `(d + 1)`-element column subset (`Z.card = 1`) is affinely independent, for every
`p ∈ vertexPolytope V` there exists `I : Finset (Fin n)` with `1 ≤ I.card ∧ I.card ≤ 2`
(and `I.card = 2` whenever `(gbcSet V p).Nontrivial`) such that `0 ≤ cyclicSimplicialCoords V i p`
and `cyclicSimplicialCoords V i p ∈ (gbcSet V p).extremePoints ℝ` for all `i ∈ I`, and
`gbcSet V p = convexHull ℝ ((fun i ↦ cyclicSimplicialCoords V i p) '' (I : Set (Fin n)))`. -/
theorem exists_cyclic_finset_gbcSet_eq_convexHull_of_codim_one {d n : ℕ}
    {V : Matrix (Fin d) (Fin n) ℝ} (hn : n = d + 2) (hgp : ∀ Z : Finset (Fin n), Z.card = 1 →
      AffineIndependent ℝ (fun j : {j : Fin n // j ∉ Z} ↦ V.transpose j.1))
    {p : Fin d → ℝ} (hp : p ∈ vertexPolytope V) :
    ∃ I : Finset (Fin n), (1 ≤ I.card ∧ I.card ≤ 2) ∧ ((gbcSet V p).Nontrivial → I.card = 2) ∧
      (∀ i ∈ I, 0 ≤ cyclicSimplicialCoords V i p ∧
        cyclicSimplicialCoords V i p ∈ (gbcSet V p).extremePoints ℝ) ∧
      gbcSet V p = convexHull ℝ ((fun i ↦ cyclicSimplicialCoords V i p) '' (I : Set (Fin n))) := by
  classical
  have hnd : d < n := by omega
  have hsub1 : n - d - 1 = 1 := by omega
  have hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = n - d - 1 := by
    let i₀ : Fin n := ⟨0, by omega⟩
    have hbij := (bijective_simplicialSquareMatrix_iff_affineIndependent_compl hnd
      (Z := {i₀}) (by rw [Finset.card_singleton, hsub1])).mpr (hgp {i₀} (Finset.card_singleton i₀))
    refine (finrank_ker_gbcMatrix_eq_iff_surjective V hnd).mpr fun y ↦ ?_
    obtain ⟨σ, hσ⟩ := hbij.2 (Sum.elim y 0)
    exact ⟨σ, funext fun r ↦ by simpa [Matrix.mulVecLin_apply] using congr_fun hσ (Sum.inl r)⟩
  let E_fin : Finset (Fin n → ℝ) := (finite_extremePoints_gbcSet hnd hker p).toFinset
  have hconv_E : convexHull ℝ (E_fin : Set (Fin n → ℝ)) = gbcSet V p := by
    rw [Set.Finite.coe_toFinset]
    exact (isCompact_gbcSet V p).convexHull_extremePoints (convex_gbcSet V p)
  have hE_ne : E_fin.Nonempty := by
    by_contra hE_emp
    rw [Finset.not_nonempty_iff_eq_empty.mp hE_emp, Finset.coe_empty, convexHull_empty] at hconv_E
    exact ((mem_vertexPolytope_iff_gbcSet_nonempty V p).mp hp).ne_empty hconv_E.symm
  have hE_le2 : E_fin.card ≤ 2 := by
    rw [← Fintype.card_coe]
    refine card_le_two_of_extremePoints_ker_le_one (hker.le.trans_eq hsub1) Subtype.val_injective
      (fun e ↦ (Set.Finite.mem_toFinset _).mp e.2) fun e₁ e₂ ↦ vectorSpan_gbcSet_le_ker V p
        (vsub_mem_vectorSpan ℝ (extremePoints_subset ((Set.Finite.mem_toFinset _).mp e₁.2))
          (extremePoints_subset ((Set.Finite.mem_toFinset _).mp e₂.2)))
  have hex_i : ∀ e ∈ E_fin, ∃ i : Fin n, cyclicSimplicialCoords V i p = e := fun e he ↦ by
    obtain ⟨Z, hZ_card, -, rfl, -⟩ := exists_simplicialCoords_of_mem_extremePoints_gbcSet hnd hker
      ((Set.Finite.mem_toFinset _).mp he)
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (hZ_card.trans hsub1); refine ⟨i, ?_⟩
    change simplicialCoords V (cyclicZeroSet n d i) p = simplicialCoords V {i} p
    rw [cyclicZeroSet_eq_singleton_of_sub_eq_one hsub1 i]
  let pick : (Fin n → ℝ) → Fin n := fun e ↦
    if he : e ∈ E_fin then (hex_i e he).choose else ⟨0, by omega⟩
  have hpick : ∀ e (he : e ∈ E_fin), cyclicSimplicialCoords V (pick e) p = e := fun e he ↦ by
    simp only [pick, he, ↓reduceDIte]; exact (hex_i e he).choose_spec
  let I : Finset (Fin n) := E_fin.image pick
  have hI_card : I.card = E_fin.card := Finset.card_image_of_injOn
    fun e₁ he₁ e₂ he₂ hpeq ↦ by rw [← hpick e₁ he₁, ← hpick e₂ he₂, hpeq]
  have hI_img : (fun i ↦ cyclicSimplicialCoords V i p) '' (I : Set (Fin n)) =
      (E_fin : Set (Fin n → ℝ)) := by
    ext e; simp only [I, Finset.coe_image, Set.mem_image, Finset.mem_coe]
    refine ⟨?_, fun he ↦ ⟨pick e, ⟨e, he, rfl⟩, hpick e he⟩⟩
    rintro ⟨i, ⟨e', he', rfl⟩, rfl⟩; rwa [hpick e' he']
  refine ⟨I, ⟨by have := hE_ne.card_pos; omega, by omega⟩, fun hnt ↦ ?_, fun i hi ↦ ?_,
    by rw [hI_img, hconv_E]⟩
  · by_contra hne2
    obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp (by have := hE_ne.card_pos; omega : E_fin.card = 1)
    rw [he₀, Finset.coe_singleton, convexHull_singleton] at hconv_E
    exact hnt.not_subsingleton (hconv_E ▸ Set.subsingleton_singleton)
  · have hmem_E : cyclicSimplicialCoords V i p ∈ (E_fin : Set (Fin n → ℝ)) := hI_img ▸ ⟨i, hi, rfl⟩
    have hext := (Set.Finite.mem_toFinset _).mp hmem_E
    exact ⟨(mem_gbcSet_iff.mp (extremePoints_subset hext)).nonneg, hext⟩

/-- Standing-hypotheses disproof of the circular `(n - d)`-vertex representation claim for
`gbcSet V p` (Theorem 3.4, lines 230–252) and the abstract
vertex-count claim (line 109), witnessed by `pentagonMatrix` at `p = 0`. -/
theorem disproof_thm_LambdaConvVertices :
    ∃ (d n : ℕ) (V : Matrix (Fin d) (Fin n) ℝ) (p : Fin d → ℝ),
      d < n ∧
      Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = n - d - 1 ∧
      Function.Injective V.transpose ∧
      (∀ j : Fin n, V.transpose j ∈ (vertexPolytope V).extremePoints ℝ) ∧
      (∀ Z : Finset (Fin n), Z.card = n - d - 1 →
        AffineIndependent ℝ (fun j : {j : Fin n // j ∉ Z} ↦ V.transpose j.1)) ∧
      p ∈ interior (vertexPolytope V) ∧
      (∀ i : Fin n, ¬ (0 ≤ cyclicSimplicialCoords V i p)) ∧
      (¬ ∃ I : Finset (Fin n), I.card = n - d ∧
        (∀ i ∈ I, 0 ≤ cyclicSimplicialCoords V i p ∧
          cyclicSimplicialCoords V i p ∈ (gbcSet V p).extremePoints ℝ) ∧
        gbcSet V p = convexHull ℝ
          ((fun i ↦ cyclicSimplicialCoords V i p) '' (I : Set (Fin n)))) ∧
      (∀ S : Finset (Fin n → ℝ), S.card ≤ n - d →
        convexHull ℝ (S : Set (Fin n → ℝ)) ≠ gbcSet V p) := by
  refine ⟨2, 5, pentagonMatrix, 0, by decide, finrank_ker_gbcMatrix_pentagonMatrix,
    injective_transpose_pentagonMatrix, column_mem_extremePoints_pentagonMatrix,
    fun Z hZ ↦ affineIndependent_pentagonMatrix_of_card_eq_two hZ,
    zero_mem_interior_vertexPolytope_pentagonMatrix,
    forall_not_nonneg_cyclicSimplicialCoords_pentagon_zero, ?_,
    fun S hS ↦ not_exists_card_le_three_convexHull_eq_gbcSet_pentagon_zero hS⟩
  rintro ⟨I, hI_card, hI_nn, -⟩
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  exact forall_not_nonneg_cyclicSimplicialCoords_pentagon_zero i (hI_nn i hi).1

end PentagonAndRepairs
end Papers.arxiv_2306_00710
