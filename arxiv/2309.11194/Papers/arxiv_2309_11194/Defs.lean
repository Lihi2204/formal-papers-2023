module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Audace A. V. Dossou-Olory, "The level
   matrix of a tree and its spectrum", arXiv:2309.11194, https://arxiv.org/abs/2309.11194.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Combinatorics.WeightedSpectrum.MatrixEnergy
public import PaperLib.LinearAlgebra.Matrix.SymmetricPerron
public import Mathlib.Combinatorics.SimpleGraph.Star

import PaperLib.Combinatorics.DistanceSpectrum.Starlike
import PaperLib.Combinatorics.SimpleGraph.GraphBurning
import PaperLib.LinearAlgebra.Matrix.EquitablePartition
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# The Level Matrix of a Rooted Tree, Concrete Example, and Basic Spectral Properties

This module formalizes the foundational definitions, structural characterizations, concrete
nine-vertex tree example, and initial spectral bounds for the level matrix of a rooted tree from
Audace A. V. Dossou-Olory, *"The level matrix of a tree and its spectrum"* (`arXiv:2309.11194`),
under standard Lean axioms.

Given a graph `G : SimpleGraph V` and a distinguished root vertex `r : V`, each vertex `v : V` has
level `vertexLevel G r v = G.dist r v`, and the level matrix `levelMatrix G r : Matrix V V ℝ` has
`(u, v)`-entry `|(vertexLevel G r u : ℝ) - (vertexLevel G r v : ℝ)|`. We develop:

1. **Rooted-tree levels and the level matrix**: `vertexLevel`, `maxLevel`, `levelMatrix`, symmetry,
   Hermitianness, zero trace, and invariance under graph isomorphisms.
2. **Rooted paths and rooted stars**: `IsRootedPath` (characterizing rooted trees with injective
   vertex levels) and `IsRootedStar` (characterizing rooted trees of maximum level at most `1`,
   whose level matrix coincides with their real adjacency matrix).
3. **Spectral and structural invariants**: decreasingly ordered eigenvalues `levelEigenvalues`,
   real spectrum `levelSpectrum`, spectral radius `levelSpectralRadius`, row sums `levelRowSum`,
   second row sums `secondLevelRowSum`, level index `levelIndex`, squared-difference sum
   `sumSqLevelDiff`, level energy `levelEnergy`, eigenvalue multiplicity `levelMultiplicity`, and
   the Rayleigh quotient `rayleighQuotient` with its unit-sphere variational characterizations.
4. **Nine-vertex rooted tree example**: `fig1Tree : SimpleGraph (Fin 9)` together with proofs that
   it is a tree and neither a rooted star nor a rooted path, its exact level vector and $9 \times 9$
   level matrix, and its characteristic polynomial $X^9 - 80 X^7 - 276 X^6 - 216 X^5$.
5. **Initial bounds, irreducibility, Perron vector, and distance-matrix comparison**: the maximum
   level eigenvalue bound, the Frobenius trace identity $\sum_i \lambda_i^2 = \sum_{u,v} l_{uv}^2$,
   the quadratic lower bound on the level spectral radius, irreducibility and the unit Perron
   vector `levelPerronVec` of `levelMatrix`, and entrywise comparison with `G.distanceMatrix ℝ`
   characterizing equality by ancestor comparability (entrywise) and `IsRootedPath` (globally).

## Main declarations

- **Levels and level matrix**: `vertexLevel`, `maxLevel`, `levelMatrix`, `isSymm_levelMatrix`,
  `isHermitian_levelMatrix`, `trace_levelMatrix`, `Iso.reindex_levelMatrix`.
- **Rooted paths and rooted stars**: `IsRootedPath`, `isRootedPath_pathGraph_zero`,
  `isRootedPath_pathGraph_last`, `isRootedPath_iff_exists_iso_endpoint`,
  `isRootedPath_iff_vertexLevel_injective`, `IsRootedStar`,
  `isRootedStar_iff_forall_ne_vertexLevel_eq_one`, `isRootedStar_iff_maxLevel_le_one`,
  `IsRootedStar.levelMatrix_eq_adjMatrix`.
- **Spectral and structural invariants**: `levelEigenvalues`, `sum_levelEigenvalues`,
  `levelSpectrum`, `levelSpectralRadius`, `levelRowSum`, `secondLevelRowSum`, `levelIndex`,
  `sumSqLevelDiff`, `levelEnergy`, `levelEnergy_eq_two_mul_sum_pos`, `levelMultiplicity`,
  `rayleighQuotient`, `sInf_rayleighQuotient_unitSphere_eq_minEigenvalue`,
  `sSup_rayleighQuotient_unitSphere_eq_maxEigenvalue`.
- **Example tree**: `fig1Tree`, `isTree_fig1Tree`, `not_isRootedStar_fig1Tree`,
  `not_isRootedPath_fig1Tree`, `vertexLevel_fig1Tree_eq`, `levelMatrix_fig1Tree_eq`,
  `charpoly_levelMatrix_fig1Tree`.
- **Basic spectral propositions and lemmas**:
  `abs_le_card_sub_one_mul_maxLevel_of_mem_levelSpectrum`,
  `levelSpectralRadius_eq_card_sub_one_mul_maxLevel_of_card_le_two`,
  `abs_levelEigenvalues_eq_card_sub_one_mul_maxLevel_of_card_le_two`,
  `abs_eq_card_sub_one_mul_maxLevel_of_mem_levelSpectrum_of_card_le_two`,
  `sum_sq_levelEigenvalues_eq_sumSqLevelDiff`,
  `sumSqLevelDiff_div_card_le_sq_levelSpectralRadius`,
  `sumSqLevelDiff_div_card_eq_sq_levelSpectralRadius_of_card_le_two`,
  `not_exists_bipartition_levelMatrix_eq_zero`, `isIrreducible_levelMatrix`, `levelPerronVec`,
  `levelSpectralRadius_pos`, `levelMatrix_le_distanceMatrix`,
  `levelMatrix_eq_distanceMatrix_iff_isAncestor`,
  `levelMatrix_eq_distanceMatrix_iff_isRootedPath`.

## Source correspondence

Corresponds to `arXiv:2309.11194v1` (`main.tex`):
- Section 1 (lines 75–135) and Figure 1 (`fig:standard-tree`, lines 87–140): `vertexLevel`,
  `levelMatrix`, `sum_levelEigenvalues`, `fig1Tree`, `isTree_fig1Tree`,
  `vertexLevel_fig1Tree_eq`, `levelMatrix_fig1Tree_eq`, `charpoly_levelMatrix_fig1Tree`.
- Section 2, Proposition 1 (lines 145–162): `maxLevel`,
  `abs_le_card_sub_one_mul_maxLevel_of_mem_levelSpectrum`,
  `abs_levelEigenvalues_le_card_sub_one_mul_maxLevel`,
  `levelSpectralRadius_eq_card_sub_one_mul_maxLevel_of_card_le_two`,
  `abs_levelEigenvalues_eq_card_sub_one_mul_maxLevel_of_card_le_two`,
  `abs_eq_card_sub_one_mul_maxLevel_of_mem_levelSpectrum_of_card_le_two`.
- Section 2, Proposition 2 (`Prop:traceLcarre`, lines 167–180) and `H(T)` (lines 457–460):
  `sumSqLevelDiff`, `sumSqLevelDiff_eq_two_mul_sum_lt`,
  `sum_sq_levelEigenvalues_eq_sumSqLevelDiff`, `sum_sq_levelEigenvalues_eq_two_mul_sum_lt`.
- Section 2, Rayleigh quotient (lines 182–188): `rayleighQuotient`,
  `rayleighQuotient_eq_of_mulVec_eq_smul`, `sInf_rayleighQuotient_unitSphere_eq`,
  `sInf_rayleighQuotient_unitSphere_eq_minEigenvalue`, `sSup_rayleighQuotient_unitSphere_eq`,
  `sSup_rayleighQuotient_unitSphere_eq_maxEigenvalue`.
- Subsection 2.1, Corollary 1 (lines 192–203): `levelSpectralRadius`,
  `sumSqLevelDiff_div_card_le_sq_levelSpectralRadius`,
  `sumSqLevelDiff_div_card_eq_sq_levelSpectralRadius_of_card_le_two`.
- Subsection 2.1, Lemma 1 and row-sum invariants (lines 215–229, 342):
  `not_exists_bipartition_levelMatrix_eq_zero`, `isIrreducible_levelMatrix`, `levelPerronVec`,
  `levelSpectralRadius_pos`, `levelIndex`, `levelRowSum`, `secondLevelRowSum`.
- Subsection 2.1, rooted stars, rooted paths, and Lemma 3 (`Lem:landd`, lines 347, 370–383):
  `IsRootedPath`, `IsRootedStar`, `levelMatrix_le_distanceMatrix`,
  `levelMatrix_eq_distanceMatrix_iff_isAncestor`,
  `levelMatrix_eq_distanceMatrix_iff_isRootedPath`.
- Subsection 2.2 (`Subs:multipli`, lines 546–550, 598): `levelEnergy`,
  `levelEnergy_eq_two_mul_sum_pos`, `two_mul_levelSpectralRadius_le_levelEnergy`,
  `levelEnergy_eq_two_mul_levelSpectralRadius_iff`, `levelMultiplicity`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2309_11194

/-! ### 1. Rooted-Tree Levels and the Level Matrix -/

section LevelsAndMatrix

variable {V W : Type*}

/-- The level `l(v)` of a vertex `v` in a graph `G` with respect to root `r`, defined as the
shortest-path distance `G.dist r v`. -/
noncomputable def vertexLevel (G : SimpleGraph V) (r v : V) : ℕ := G.dist r v

/-- Definitional expansion of `vertexLevel`. -/
theorem vertexLevel_def (G : SimpleGraph V) (r v : V) : vertexLevel G r v = G.dist r v := rfl

/-- The root vertex has level `0`. -/
@[simp, grind =]
theorem vertexLevel_self (G : SimpleGraph V) (r : V) : vertexLevel G r r = 0 := G.dist_self

/-- In a tree, a vertex has level `0` if and only if it is the root. -/
theorem vertexLevel_eq_zero_iff {G : SimpleGraph V} (hG : G.IsTree) {r v : V} :
    vertexLevel G r v = 0 ↔ v = r := by
  rw [vertexLevel_def, hG.connected.dist_eq_zero_iff, eq_comm]

/-- In a tree, every non-root vertex has strictly positive level. -/
theorem vertexLevel_pos_of_ne {G : SimpleGraph V} (hG : G.IsTree) {r v : V} (hv : v ≠ r) :
    0 < vertexLevel G r v := hG.connected.pos_dist_of_ne hv.symm

/-- Graph isomorphisms preserve vertex levels relative to the mapped root. -/
theorem Iso.vertexLevel_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (r v : V) :
    vertexLevel G r v = vertexLevel H (e r) (e v) := (e.dist_eq r v).symm

/-- The maximum level `l_{\max}(T)` of a finite rooted graph `(G, r)`, defined as the supremum of
`vertexLevel G r` over all vertices (`0` on an empty vertex type). -/
noncomputable def maxLevel [Fintype V] (G : SimpleGraph V) (r : V) : ℕ :=
  Finset.univ.sup (vertexLevel G r)

/-- Definitional expansion of `maxLevel`. -/
theorem maxLevel_def [Fintype V] (G : SimpleGraph V) (r : V) :
    maxLevel G r = Finset.univ.sup (vertexLevel G r) := rfl

/-- Every vertex has level at most `maxLevel G r`. -/
theorem vertexLevel_le_maxLevel [Fintype V] (G : SimpleGraph V) (r v : V) :
    vertexLevel G r v ≤ maxLevel G r := Finset.le_sup (f := vertexLevel G r) (Finset.mem_univ v)

/-- Some vertex of a finite rooted graph attains `maxLevel G r`. -/
theorem exists_vertexLevel_eq_maxLevel [Fintype V] [Nonempty V] (G : SimpleGraph V) (r : V) :
    ∃ v : V, vertexLevel G r v = maxLevel G r := by
  obtain ⟨v, _, hv⟩ := Finset.exists_max_image Finset.univ (vertexLevel G r) Finset.univ_nonempty
  exact ⟨v, le_antisymm (vertexLevel_le_maxLevel G r v) (Finset.sup_le fun u hu ↦ hv u hu)⟩

/-- In a finite rooted tree, `maxLevel G r = 0` holds if and only if `V` is subsingleton. -/
theorem maxLevel_eq_zero_iff [Fintype V] {G : SimpleGraph V} (hG : G.IsTree) {r : V} :
    maxLevel G r = 0 ↔ Subsingleton V := by
  refine ⟨fun h0 ↦ ⟨fun u v ↦ ?_⟩, fun _ ↦ le_antisymm (Finset.sup_le fun v _ ↦ ?_) (Nat.zero_le _)⟩
  · have hu := Nat.eq_zero_of_le_zero ((vertexLevel_le_maxLevel G r u).trans_eq h0)
    have hv := Nat.eq_zero_of_le_zero ((vertexLevel_le_maxLevel G r v).trans_eq h0)
    exact ((vertexLevel_eq_zero_iff hG).mp hu).trans ((vertexLevel_eq_zero_iff hG).mp hv).symm
  · rw [Subsingleton.elim v r, vertexLevel_self]

/-- On a nontrivial finite vertex type, the maximum level of a rooted tree is strictly positive. -/
theorem maxLevel_pos [Fintype V] [Nontrivial V] {G : SimpleGraph V} (hG : G.IsTree) (r : V) :
    0 < maxLevel G r :=
  Nat.pos_of_ne_zero fun h0 ↦ not_subsingleton V ((maxLevel_eq_zero_iff hG).mp h0)

/-- Graph isomorphisms preserve `maxLevel` relative to the mapped root. -/
theorem Iso.maxLevel_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r : V) : maxLevel G r = maxLevel H (e r) := by
  refine le_antisymm (Finset.sup_le fun v _ ↦ ?_) (Finset.sup_le fun w _ ↦ ?_)
  · rw [Iso.vertexLevel_eq e r v]; exact vertexLevel_le_maxLevel H (e r) (e v)
  · have hw := Iso.vertexLevel_eq e r (e.symm w); rw [e.apply_symm_apply] at hw
    exact hw ▸ vertexLevel_le_maxLevel G r (e.symm w)

/-- The level matrix `L(T)` of a graph `G` rooted at `r`, with `(u, v)`-entry equal to the
absolute difference `|(vertexLevel G r u : ℝ) - (vertexLevel G r v : ℝ)|`. -/
noncomputable def levelMatrix (G : SimpleGraph V) (r : V) : Matrix V V ℝ :=
  Matrix.of fun u v ↦ |(vertexLevel G r u : ℝ) - (vertexLevel G r v : ℝ)|

/-- Definitional expansion of `levelMatrix`. -/
theorem levelMatrix_def (G : SimpleGraph V) (r : V) :
    levelMatrix G r = Matrix.of fun u v ↦ |(vertexLevel G r u : ℝ) - (vertexLevel G r v : ℝ)| :=
  rfl

/-- Entrywise evaluation of `levelMatrix`. -/
@[simp, grind =]
theorem levelMatrix_apply (G : SimpleGraph V) (r u v : V) :
    levelMatrix G r u v = |(vertexLevel G r u : ℝ) - (vertexLevel G r v : ℝ)| := rfl

/-- Every diagonal entry of `levelMatrix G r` is `0`. -/
theorem levelMatrix_self (G : SimpleGraph V) (r v : V) : levelMatrix G r v v = 0 := by simp

/-- Symmetry of entries of `levelMatrix G r`. -/
theorem levelMatrix_comm (G : SimpleGraph V) (r u v : V) :
    levelMatrix G r u v = levelMatrix G r v u := by simp [abs_sub_comm]

/-- Every entry of `levelMatrix G r` is nonnegative. -/
theorem levelMatrix_nonneg (G : SimpleGraph V) (r u v : V) : 0 ≤ levelMatrix G r u v :=
  abs_nonneg _

/-- The level matrix `levelMatrix G r` is symmetric. -/
theorem isSymm_levelMatrix (G : SimpleGraph V) (r : V) : (levelMatrix G r).IsSymm :=
  Matrix.IsSymm.ext fun u v ↦ levelMatrix_comm G r v u

/-- The level matrix `levelMatrix G r` is Hermitian. -/
theorem isHermitian_levelMatrix (G : SimpleGraph V) (r : V) : (levelMatrix G r).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_levelMatrix G r)

/-- The trace of `levelMatrix G r` is `0`. -/
@[simp]
theorem trace_levelMatrix [Fintype V] (G : SimpleGraph V) (r : V) :
    (levelMatrix G r).trace = 0 := by simp [Matrix.trace]

/-- Reindexing `levelMatrix G r` along a graph isomorphism `e : G ≃g H` yields
`levelMatrix H (e r)`. -/
theorem Iso.reindex_levelMatrix {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (r : V) :
    (levelMatrix G r).reindex e.toEquiv e.toEquiv = levelMatrix H (e r) := by
  ext u v; rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  change levelMatrix G r (e.symm u) (e.symm v) = levelMatrix H (e r) u v
  have hu : vertexLevel G r (e.symm u) = vertexLevel H (e r) u := by
    simpa using Iso.vertexLevel_eq e r (e.symm u)
  have hv : vertexLevel G r (e.symm v) = vertexLevel H (e r) v := by
    simpa using Iso.vertexLevel_eq e r (e.symm v)
  simp only [levelMatrix_apply, hu, hv]

end LevelsAndMatrix

/-! ### 2. Rooted Paths and Rooted Stars -/

section RootedPathsAndStars

variable {V : Type*}

/-- A finite rooted graph `(G, r)` is a **rooted path** if there exists a graph isomorphism from
`G` to `SimpleGraph.pathGraph (Fintype.card V)` mapping the root `r` to endpoint `0`. -/
def IsRootedPath [Fintype V] (G : SimpleGraph V) (r : V) : Prop :=
  ∃ e : G ≃g SimpleGraph.pathGraph (Fintype.card V), (e r).val = 0

/-- Definitional expansion of `IsRootedPath`. -/
theorem isRootedPath_def [Fintype V] (G : SimpleGraph V) (r : V) :
    IsRootedPath G r ↔ ∃ e : G ≃g SimpleGraph.pathGraph (Fintype.card V), (e r).val = 0 :=
  Iff.rfl

private def pathGraphCardIso (n : ℕ) :
    SimpleGraph.pathGraph n ≃g SimpleGraph.pathGraph (Fintype.card (Fin n)) where
  toEquiv := finCongr (Fintype.card_fin n).symm
  map_rel_iff' := by intro i j; simp [SimpleGraph.pathGraph_adj]

/-- The path graph `SimpleGraph.pathGraph n` (`0 < n`) rooted at `0` is a rooted path. -/
theorem isRootedPath_pathGraph_zero {n : ℕ} (hn : 0 < n) :
    IsRootedPath (SimpleGraph.pathGraph n) ⟨0, hn⟩ := ⟨pathGraphCardIso n, rfl⟩

/-- The path graph `SimpleGraph.pathGraph n` (`0 < n`) rooted at its last vertex `n - 1` is a
rooted path. -/
theorem isRootedPath_pathGraph_last {n : ℕ} (hn : 0 < n) :
    IsRootedPath (SimpleGraph.pathGraph n) ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
  refine ⟨(TauCeti.pathGraphRevIso n).trans (pathGraphCardIso n), ?_⟩
  change ((TauCeti.pathGraphRevIso n) ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).val = 0
  rw [TauCeti.pathGraphRevIso_apply, Fin.val_rev]; dsimp only; omega

/-- A finite rooted graph `(G, r)` is a rooted path if and only if there is an isomorphism from `G`
to `SimpleGraph.pathGraph (Fintype.card V)` sending `r` to either endpoint (`0` or `|V| - 1`). -/
theorem isRootedPath_iff_exists_iso_endpoint [Fintype V] (G : SimpleGraph V) (r : V) :
    IsRootedPath G r ↔
      ∃ e : G ≃g SimpleGraph.pathGraph (Fintype.card V),
        (e r).val = 0 ∨ (e r).val + 1 = Fintype.card V := by
  refine ⟨fun ⟨e, h0⟩ ↦ ⟨e, Or.inl h0⟩, ?_⟩
  rintro ⟨e, h0 | hlast⟩
  · exact ⟨e, h0⟩
  · refine ⟨e.trans (TauCeti.pathGraphRevIso (Fintype.card V)), ?_⟩
    change ((TauCeti.pathGraphRevIso (Fintype.card V)) (e r)).val = 0
    rw [TauCeti.pathGraphRevIso_apply, Fin.val_rev]; omega

/-- Every rooted path is a tree. -/
theorem IsRootedPath.isTree [Fintype V] [Nonempty V] {G : SimpleGraph V} {r : V}
    (h : IsRootedPath G r) : G.IsTree :=
  let ⟨e, _⟩ := h; e.isTree_iff.mpr (SimpleGraph.isTree_pathGraph.mpr Fintype.card_ne_zero)

private lemma vertexLevel_eq_val_of_iso_pathGraph [Fintype V] {G : SimpleGraph V} {r : V}
    (e : G ≃g SimpleGraph.pathGraph (Fintype.card V)) (hr : (e r).val = 0) (v : V) :
    vertexLevel G r v = (e v).val := by
  rw [Iso.vertexLevel_eq e r v, vertexLevel_def, SimpleGraph.dist_pathGraph, hr]; omega

/-- A rooted path on `V` has maximum level `Fintype.card V - 1`. -/
theorem IsRootedPath.maxLevel_eq [Fintype V] {G : SimpleGraph V} {r : V} (h : IsRootedPath G r) :
    maxLevel G r = Fintype.card V - 1 := by
  have : Nonempty V := ⟨r⟩
  obtain ⟨e, hr⟩ := h
  refine le_antisymm (Finset.sup_le fun v _ ↦ ?_) ?_
  · rw [vertexLevel_eq_val_of_iso_pathGraph e hr v]; have := (e v).isLt; omega
  · let last : Fin (Fintype.card V) :=
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    have hlast : vertexLevel G r (e.symm last) = Fintype.card V - 1 := by
      rw [vertexLevel_eq_val_of_iso_pathGraph e hr (e.symm last), e.apply_symm_apply]
    exact hlast ▸ vertexLevel_le_maxLevel G r (e.symm last)

/-- In a rooted path `(G, r)`, the level map `vertexLevel G r` is injective. -/
theorem IsRootedPath.vertexLevel_injective [Fintype V] {G : SimpleGraph V} {r : V}
    (h : IsRootedPath G r) : Function.Injective (vertexLevel G r) := by
  obtain ⟨e, hr⟩ := h
  intro u v huv
  rw [vertexLevel_eq_val_of_iso_pathGraph e hr u,
    vertexLevel_eq_val_of_iso_pathGraph e hr v] at huv
  exact e.injective (Fin.ext huv)

/-- A finite rooted tree `(G, r)` is a rooted path if and only if `vertexLevel G r` is
injective. -/
theorem isRootedPath_iff_vertexLevel_injective [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) : IsRootedPath G r ↔ Function.Injective (vertexLevel G r) := by
  have : Nonempty V := ⟨r⟩
  refine ⟨IsRootedPath.vertexLevel_injective, fun hinj ↦ ?_⟩
  classical
  have hdeg_r : G.degree r ≤ 1 := by
    rw [← G.card_neighborFinset_eq_degree, ← Finset.card_image_of_injective _ hinj]
    have hsub : (G.neighborFinset r).image (vertexLevel G r) ⊆ {1} := fun k hk ↦ by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_singleton.mpr
        (SimpleGraph.dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset r w).mp hw))
    exact (Finset.card_le_card hsub).trans (by simp)
  have hdeg : ∀ v : V, G.degree v ≤ 2 := fun v ↦ by
    rw [← G.card_neighborFinset_eq_degree, ← Finset.card_image_of_injective _ hinj]
    have hsub : (G.neighborFinset v).image (vertexLevel G r) ⊆
        {vertexLevel G r v - 1, vertexLevel G r v + 1} := fun k hk ↦ by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hk
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases (hG.adj_iff_isChild_or_isChild (o := r)).mp
          ((G.mem_neighborFinset v w).mp hw) with hvw | hwv
      · exact Or.inr (hG.isChild_iff_adj_and_dist_eq.mp hvw).2
      · left; have hd := (hG.isChild_iff_adj_and_dist_eq.mp hwv).2
        rw [vertexLevel_def, vertexLevel_def]; omega
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  exact hG.exists_iso_pathGraph_start_zero hdeg hdeg_r

/-- A rooted graph `(G, r)` is a **rooted star** if `G` is the star graph centered at `r`. -/
def IsRootedStar (G : SimpleGraph V) (r : V) : Prop := G = SimpleGraph.starGraph r

/-- Definitional expansion of `IsRootedStar`. -/
theorem isRootedStar_def (G : SimpleGraph V) (r : V) :
    IsRootedStar G r ↔ G = SimpleGraph.starGraph r := Iff.rfl

/-- `IsRootedStar G r` holds iff `G = SimpleGraph.starGraph r`. -/
@[simp, grind =]
theorem isRootedStar_iff {G : SimpleGraph V} {r : V} :
    IsRootedStar G r ↔ G = SimpleGraph.starGraph r := Iff.rfl

/-- `SimpleGraph.starGraph r` rooted at its center `r` is a rooted star. -/
theorem isRootedStar_starGraph (r : V) : IsRootedStar (SimpleGraph.starGraph r) r := rfl

/-- Every rooted star is a tree. -/
theorem IsRootedStar.isTree {G : SimpleGraph V} {r : V} (h : IsRootedStar G r) : G.IsTree :=
  h.symm ▸ SimpleGraph.isTree_starGraph r

/-- A rooted tree `(G, r)` is a rooted star if and only if every non-root vertex has level `1`. -/
theorem isRootedStar_iff_forall_ne_vertexLevel_eq_one {G : SimpleGraph V} (hG : G.IsTree)
    (r : V) : IsRootedStar G r ↔ ∀ v, v ≠ r → vertexLevel G r v = 1 := by
  refine ⟨fun h v hv ↦ ?_, fun hlvl ↦ ?_⟩
  · rw [isRootedStar_iff.mp h, vertexLevel_def, SimpleGraph.dist_eq_one_iff_adj,
      SimpleGraph.starGraph_adj]
    exact ⟨hv.symm, Or.inl rfl⟩
  · rw [isRootedStar_iff]; ext u v; rw [SimpleGraph.starGraph_adj]
    refine ⟨fun hadj ↦ ⟨hadj.ne, ?_⟩, ?_⟩
    · by_contra hnr; push Not at hnr
      have hu1 : G.dist r u = 1 := hlvl u hnr.1
      have hv1 : G.dist r v = 1 := hlvl v hnr.2
      rcases (hG.adj_iff_isChild_or_isChild (o := r)).mp hadj with huv | hvu
      · have hd := (hG.isChild_iff_adj_and_dist_eq.mp huv).2; omega
      · have hd := (hG.isChild_iff_adj_and_dist_eq.mp hvu).2; omega
    · rintro ⟨hne, rfl | rfl⟩
      · exact SimpleGraph.dist_eq_one_iff_adj.mp (hlvl v hne.symm)
      · exact (SimpleGraph.dist_eq_one_iff_adj.mp (hlvl u hne)).symm

/-- A finite rooted tree `(G, r)` is a rooted star if and only if `maxLevel G r ≤ 1`. -/
theorem isRootedStar_iff_maxLevel_le_one [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (r : V) : IsRootedStar G r ↔ maxLevel G r ≤ 1 := by
  rw [isRootedStar_iff_forall_ne_vertexLevel_eq_one hG r]
  refine ⟨fun h ↦ Finset.sup_le fun v _ ↦ ?_, fun hle v hv ↦ ?_⟩
  · by_cases hvr : v = r
    · subst hvr; simp
    · exact (h v hvr).le
  · have := vertexLevel_pos_of_ne hG hv; have := (vertexLevel_le_maxLevel G r v).trans hle; omega

/-- On a nontrivial finite vertex type, a rooted star has maximum level `1`. -/
theorem IsRootedStar.maxLevel_eq_one [Fintype V] [Nontrivial V] {G : SimpleGraph V} {r : V}
    (h : IsRootedStar G r) : maxLevel G r = 1 := by
  have := (isRootedStar_iff_maxLevel_le_one h.isTree r).mp h; have := maxLevel_pos h.isTree r
  omega

/-- The level matrix of a rooted star coincides with its real adjacency matrix. -/
theorem IsRootedStar.levelMatrix_eq_adjMatrix {G : SimpleGraph V} {r : V} [DecidableRel G.Adj]
    (h : IsRootedStar G r) : levelMatrix G r = G.adjMatrix ℝ := by
  have hlvl := (isRootedStar_iff_forall_ne_vertexLevel_eq_one h.isTree r).mp h
  ext u v; simp only [levelMatrix_apply, SimpleGraph.adjMatrix_apply]
  by_cases hur : u = r
  · subst hur
    by_cases hvr : v = u
    · subst hvr; simp
    · have hadj : G.Adj u v := by
        rw [isRootedStar_iff.mp h, SimpleGraph.starGraph_adj]; exact ⟨Ne.symm hvr, Or.inl rfl⟩
      simp [hlvl v hvr, hadj]
  · by_cases hvr : v = r
    · subst hvr
      have hadj : G.Adj u v := by
        rw [isRootedStar_iff.mp h, SimpleGraph.starGraph_adj]; exact ⟨hur, Or.inr rfl⟩
      simp [hlvl u hur, hadj]
    · have hnadj : ¬ G.Adj u v := by
        rw [isRootedStar_iff.mp h, SimpleGraph.starGraph_adj]
        rintro ⟨_, rfl | rfl⟩ <;> contradiction
      simp [hlvl u hur, hlvl v hvr, hnadj]

end RootedPathsAndStars

/-! ### 3. Spectral and Structural Invariants -/

section SpectralAndStructuralInvariants

variable {V W : Type*} [Fintype V]

/-- The real eigenvalues `λ₁ ≥ λ₂ ≥ … ≥ λ_n` of `levelMatrix G r`, indexed in nonincreasing order
by `Fin (Fintype.card V)`. -/
noncomputable def levelEigenvalues (G : SimpleGraph V) (r : V) : Fin (Fintype.card V) → ℝ := by
  classical exact (isHermitian_levelMatrix G r).eigenvalues₀

/-- Unfolding `levelEigenvalues` under an explicit `[DecidableEq V]` instance. -/
theorem levelEigenvalues_def [DecidableEq V] (G : SimpleGraph V) (r : V) :
    levelEigenvalues G r = (isHermitian_levelMatrix G r).eigenvalues₀ := by
  unfold levelEigenvalues; cases Subsingleton.elim (Classical.decEq V) ‹DecidableEq V›; rfl

/-- The ordered eigenvalue tuple `levelEigenvalues G r` is antitone (nonincreasing). -/
theorem levelEigenvalues_antitone (G : SimpleGraph V) (r : V) :
    Antitone (levelEigenvalues G r) := by
  classical rw [levelEigenvalues_def]; exact (isHermitian_levelMatrix G r).eigenvalues₀_antitone

/-- The sum of all eigenvalues of `levelMatrix G r` is `0`. -/
theorem sum_levelEigenvalues (G : SimpleGraph V) (r : V) : ∑ i, levelEigenvalues G r i = 0 := by
  classical
  rw [levelEigenvalues_def]
  have hsum : ∑ i : Fin (Fintype.card V), (isHermitian_levelMatrix G r).eigenvalues₀ i =
      ∑ v : V, (isHermitian_levelMatrix G r).eigenvalues v :=
    (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _ fun _ ↦ rfl).symm
  rw [hsum]
  simpa [trace_levelMatrix G r] using (isHermitian_levelMatrix G r).trace_eq_sum_eigenvalues.symm

/-- Isomorphic rooted graphs have identical characteristic polynomials of their level matrices. -/
theorem Iso.charpoly_levelMatrix_eq [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (r : V) :
    (levelMatrix G r).charpoly = (levelMatrix H (e r)).charpoly := by
  rw [← Iso.reindex_levelMatrix e r, Matrix.charpoly_reindex]

/-- Isomorphic rooted graphs have equal ordered level eigenvalue tuples up to `Fin.cast`. -/
theorem Iso.levelEigenvalues_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r : V) :
    levelEigenvalues G r = levelEigenvalues H (e r) ∘ Fin.cast (Fintype.card_congr e.toEquiv) := by
  classical
  have hlist : List.ofFn (levelEigenvalues G r) = List.ofFn (levelEigenvalues H (e r)) := by
    rw [levelEigenvalues_def, levelEigenvalues_def,
      ← (isHermitian_levelMatrix G r).sort_roots_charpoly_eq_eigenvalues₀,
      ← (isHermitian_levelMatrix H (e r)).sort_roots_charpoly_eq_eigenvalues₀,
      Iso.charpoly_levelMatrix_eq e r]
  funext i
  have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
  have hiW : i.val < Fintype.card W := Fintype.card_congr e.toEquiv ▸ i.isLt
  simp only [List.getElem?_ofFn, i.isLt, hiW, ↓reduceDIte, Option.some.injEq] at hget
  exact hget.trans (congrArg (levelEigenvalues H (e r)) (Fin.ext rfl))

/-- The level spectrum of a finite rooted graph `(G, r)`, defined as the real spectrum of
`levelMatrix G r`. -/
noncomputable def levelSpectrum (G : SimpleGraph V) (r : V) : Set ℝ := by
  classical exact spectrum ℝ (levelMatrix G r)

/-- Definitional expansion of `levelSpectrum` under `[DecidableEq V]`. -/
theorem levelSpectrum_def [DecidableEq V] (G : SimpleGraph V) (r : V) :
    levelSpectrum G r = spectrum ℝ (levelMatrix G r) := by
  unfold levelSpectrum; cases Subsingleton.elim (Classical.decEq V) ‹DecidableEq V›; rfl

/-- A real number `μ` belongs to `levelSpectrum G r` if and only if `μ` appears among
`levelEigenvalues G r`. -/
theorem mem_levelSpectrum_iff_exists_levelEigenvalues {G : SimpleGraph V} {r : V} {μ : ℝ} :
    μ ∈ levelSpectrum G r ↔ ∃ i, levelEigenvalues G r i = μ := by
  classical
  rw [levelSpectrum_def, (isHermitian_levelMatrix G r).spectrum_real_eq_range_eigenvalues,
    levelEigenvalues_def, Set.mem_range]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨e.symm v, ?_⟩, fun ⟨i, hi⟩ ↦ ⟨e i, ?_⟩⟩
  · rw [← (isHermitian_levelMatrix G r).eigenvalues_apply_equivOfCardEq, e.apply_symm_apply, hv]
  · rw [(isHermitian_levelMatrix G r).eigenvalues_apply_equivOfCardEq, hi]

/-- Isomorphic rooted graphs have equal level spectra. -/
theorem Iso.levelSpectrum_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r : V) : levelSpectrum G r = levelSpectrum H (e r) := by
  ext μ
  rw [mem_levelSpectrum_iff_exists_levelEigenvalues, mem_levelSpectrum_iff_exists_levelEigenvalues,
    Iso.levelEigenvalues_eq e r]
  exact (finCongr (Fintype.card_congr e.toEquiv)).exists_congr_left

/-- The level spectral radius `ρ_L(T)` of a finite rooted graph `(G, r)`, defined as the real
spectral radius of `levelMatrix G r`. -/
noncomputable def levelSpectralRadius (G : SimpleGraph V) (r : V) : ℝ :=
  (levelMatrix G r).realSpectralRadius

/-- Definitional expansion of `levelSpectralRadius`. -/
theorem levelSpectralRadius_def (G : SimpleGraph V) (r : V) :
    levelSpectralRadius G r = (levelMatrix G r).realSpectralRadius := rfl

/-- The level spectral radius is always nonnegative. -/
theorem levelSpectralRadius_nonneg (G : SimpleGraph V) (r : V) : 0 ≤ levelSpectralRadius G r :=
  (levelMatrix G r).realSpectralRadius_nonneg

/-- `levelSpectralRadius G r` coincides with `Matrix.perronRoot (levelMatrix G r)`. -/
theorem levelSpectralRadius_eq_perronRoot (G : SimpleGraph V) (r : V) :
    levelSpectralRadius G r = Matrix.perronRoot (levelMatrix G r) := by
  rw [levelSpectralRadius_def, Matrix.realSpectralRadius_def, Matrix.perronRoot_def]; rfl

/-- On a nonempty finite vertex type, `levelSpectralRadius G r` equals the largest eigenvalue
`levelEigenvalues G r 0`. -/
theorem levelSpectralRadius_eq_levelEigenvalues_zero [Nonempty V] (G : SimpleGraph V) (r : V) :
    levelSpectralRadius G r = levelEigenvalues G r ⟨0, Fintype.card_pos⟩ := by
  classical
  rw [levelSpectralRadius_eq_perronRoot, levelEigenvalues_def,
    (isHermitian_levelMatrix G r).eigenvalues₀_zero_eq_perronRoot (levelMatrix_nonneg G r)]

/-- Every ordered level eigenvalue has absolute value at most `levelSpectralRadius G r`. -/
theorem abs_levelEigenvalues_le_levelSpectralRadius (G : SimpleGraph V) (r : V)
    (i : Fin (Fintype.card V)) : |levelEigenvalues G r i| ≤ levelSpectralRadius G r := by
  classical
  rw [levelEigenvalues_def, levelSpectralRadius_eq_perronRoot]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have h1 := (isHermitian_levelMatrix G r).abs_eigenvalues_le_perronRoot (e i)
  rwa [(isHermitian_levelMatrix G r).eigenvalues_apply_equivOfCardEq i] at h1

/-- Every element of `levelSpectrum G r` has absolute value at most `levelSpectralRadius G r`. -/
theorem abs_le_levelSpectralRadius_of_mem_levelSpectrum {G : SimpleGraph V} {r : V} {μ : ℝ}
    (hμ : μ ∈ levelSpectrum G r) : |μ| ≤ levelSpectralRadius G r := by
  obtain ⟨i, rfl⟩ := mem_levelSpectrum_iff_exists_levelEigenvalues.mp hμ
  exact abs_levelEigenvalues_le_levelSpectralRadius G r i

/-- Graph isomorphisms preserve `levelSpectralRadius`. -/
theorem Iso.levelSpectralRadius_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r : V) : levelSpectralRadius G r = levelSpectralRadius H (e r) := by
  have : Nonempty V := ⟨r⟩; have : Nonempty W := ⟨e r⟩
  rw [levelSpectralRadius_eq_levelEigenvalues_zero, levelSpectralRadius_eq_levelEigenvalues_zero,
    Iso.levelEigenvalues_eq e r]; rfl

/-- The `u`-th row sum `L_u(T) = ∑ v, levelMatrix G r u v` of the level matrix. -/
noncomputable def levelRowSum (G : SimpleGraph V) (r u : V) : ℝ := ∑ v : V, levelMatrix G r u v

/-- Definitional expansion of `levelRowSum`. -/
theorem levelRowSum_def (G : SimpleGraph V) (r u : V) :
    levelRowSum G r u = ∑ v : V, levelMatrix G r u v := rfl

/-- Graph isomorphisms preserve `levelRowSum`. -/
theorem Iso.levelRowSum_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r u : V) : levelRowSum G r u = levelRowSum H (e r) (e u) :=
  Fintype.sum_equiv e.toEquiv _ _ fun _ ↦ by simp [levelMatrix_apply, Iso.vertexLevel_eq e r]

/-- The second-iterated level row sum `Q_u(T) = ∑ v, levelMatrix G r u v * levelRowSum G r v`. -/
noncomputable def secondLevelRowSum (G : SimpleGraph V) (r u : V) : ℝ :=
  ∑ v : V, levelMatrix G r u v * levelRowSum G r v

/-- Definitional expansion of `secondLevelRowSum`. -/
theorem secondLevelRowSum_def (G : SimpleGraph V) (r u : V) :
    secondLevelRowSum G r u = ∑ v : V, levelMatrix G r u v * levelRowSum G r v := rfl

/-- Summing `secondLevelRowSum G r u` over all vertices `u` recovers `∑ v, levelRowSum G r v ^ 2`.
-/
theorem sum_secondLevelRowSum_eq_sum_levelRowSum_sq (G : SimpleGraph V) (r : V) :
    ∑ u : V, secondLevelRowSum G r u = ∑ v : V, levelRowSum G r v ^ 2 := by
  simp only [secondLevelRowSum_def]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← Finset.sum_mul, sq]; congr 1
  exact Finset.sum_congr rfl fun u _ ↦ levelMatrix_comm G r u v

/-- The level index `LI(T)` of a finite rooted graph `(G, r)`, defined as half the sum of all
entries of `levelMatrix G r`. -/
noncomputable def levelIndex (G : SimpleGraph V) (r : V) : ℝ :=
  (∑ u : V, ∑ v : V, levelMatrix G r u v) / 2

/-- Definitional expansion of `levelIndex`. -/
theorem levelIndex_def (G : SimpleGraph V) (r : V) :
    levelIndex G r = (∑ u : V, ∑ v : V, levelMatrix G r u v) / 2 := rfl

/-- Twice `levelIndex G r` equals the sum of all row sums `levelRowSum G r u`. -/
theorem two_mul_levelIndex_eq_sum_levelRowSum (G : SimpleGraph V) (r : V) :
    2 * levelIndex G r = ∑ u : V, levelRowSum G r u := by
  simp only [levelIndex_def, levelRowSum_def]; ring

/-- Graph isomorphisms preserve `levelIndex`. -/
theorem Iso.levelIndex_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r : V) : levelIndex G r = levelIndex H (e r) := by
  have h2 : 2 * levelIndex G r = 2 * levelIndex H (e r) := by
    rw [two_mul_levelIndex_eq_sum_levelRowSum, two_mul_levelIndex_eq_sum_levelRowSum]
    exact Fintype.sum_equiv e.toEquiv _ _ fun u ↦ Iso.levelRowSum_eq e r u
  linarith

/-- The sum of squared level differences `H(T) = ∑ u, ∑ v, levelMatrix G r u v ^ 2`. -/
noncomputable def sumSqLevelDiff (G : SimpleGraph V) (r : V) : ℝ :=
  ∑ u : V, ∑ v : V, levelMatrix G r u v ^ 2

/-- Definitional expansion of `sumSqLevelDiff`. -/
theorem sumSqLevelDiff_def (G : SimpleGraph V) (r : V) :
    sumSqLevelDiff G r = ∑ u : V, ∑ v : V, levelMatrix G r u v ^ 2 := rfl

/-- `sumSqLevelDiff G r` is always nonnegative. -/
theorem sumSqLevelDiff_nonneg (G : SimpleGraph V) (r : V) : 0 ≤ sumSqLevelDiff G r :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Graph isomorphisms preserve `sumSqLevelDiff`. -/
theorem Iso.sumSqLevelDiff_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r : V) : sumSqLevelDiff G r = sumSqLevelDiff H (e r) :=
  Fintype.sum_equiv e.toEquiv _ _ fun _ ↦
    Fintype.sum_equiv e.toEquiv _ _ fun _ ↦ by simp [levelMatrix_apply, Iso.vertexLevel_eq e r]

/-- On `Fin n`, `sumSqLevelDiff G r` equals twice the sum of `levelMatrix G r i j ^ 2` over
strictly ordered pairs `i < j`. -/
theorem sumSqLevelDiff_eq_two_mul_sum_lt {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) :
    sumSqLevelDiff G r =
      2 * ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        levelMatrix G r p.1 p.2 ^ 2 := by
  rw [sumSqLevelDiff_def, ← Fintype.sum_prod_type']
  set f : Fin n × Fin n → ℝ := fun p ↦ levelMatrix G r p.1 p.2 ^ 2
  set Slt := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  set Snot := Finset.univ.filter (fun p : Fin n × Fin n ↦ ¬ p.1 < p.2)
  have hsplit :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin n × Fin n ↦ p.1 < p.2) f).symm
  set Seq := Snot.filter (fun p : Fin n × Fin n ↦ p.1 = p.2)
  set Sgt := Snot.filter (fun p : Fin n × Fin n ↦ ¬ p.1 = p.2)
  have hsplit2 :=
    (Finset.sum_filter_add_sum_filter_not Snot (fun p : Fin n × Fin n ↦ p.1 = p.2) f).symm
  have hdiag : ∑ p ∈ Seq, f p = 0 :=
    Finset.sum_eq_zero fun p hp ↦ by simp [f, (Finset.mem_filter.mp hp).2]
  have hgt : ∑ p ∈ Sgt, f p = ∑ p ∈ Slt, f p := by
    refine Finset.sum_bij (fun p _ ↦ p.swap) (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun q hq ↦ ?_) (fun p _ ↦ by dsimp only [f, Prod.swap]; rw [levelMatrix_comm])
    · obtain ⟨hnotlt, hne⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hnotlt).2) (Ne.symm hne)⟩
    · have hqlt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
      exact ⟨q.swap, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mpr hqlt.le⟩, hqlt.ne'⟩,
        Prod.swap_swap q⟩
  rw [hsplit, hsplit2, hdiag, zero_add, hgt, two_mul]

/-- The level energy `E_L(T)` of a finite rooted graph `(G, r)`, defined as the sum of the absolute
values of its level eigenvalues. -/
noncomputable def levelEnergy (G : SimpleGraph V) (r : V) : ℝ :=
  ∑ i : Fin (Fintype.card V), |levelEigenvalues G r i|

/-- Definitional expansion of `levelEnergy`. -/
theorem levelEnergy_def (G : SimpleGraph V) (r : V) :
    levelEnergy G r = ∑ i : Fin (Fintype.card V), |levelEigenvalues G r i| := rfl

/-- `levelEnergy G r` agrees with the Hermitian matrix energy of `levelMatrix G r`. -/
theorem levelEnergy_eq_matrixEnergy [DecidableEq V] (G : SimpleGraph V) (r : V) :
    levelEnergy G r = (isHermitian_levelMatrix G r).energy := by
  rw [levelEnergy_def, levelEigenvalues_def,
    (isHermitian_levelMatrix G r).energy_eq_sum_eigenvalues₀]

/-- Since the level eigenvalues sum to `0`, `levelEnergy G r` equals twice the sum of the strictly
positive level eigenvalues. -/
theorem levelEnergy_eq_two_mul_sum_pos (G : SimpleGraph V) (r : V) :
    levelEnergy G r =
      2 * ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < levelEigenvalues G r i),
        levelEigenvalues G r i := by
  have hpt : ∀ i : Fin (Fintype.card V),
      |levelEigenvalues G r i| + levelEigenvalues G r i =
        if 0 < levelEigenvalues G r i then 2 * levelEigenvalues G r i else 0 := fun i ↦ by
    split_ifs with hpos
    · rw [abs_of_pos hpos]; ring
    · rw [abs_of_nonpos (not_lt.mp hpos)]; ring
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ ↦ hpt i
  rw [Finset.sum_add_distrib, sum_levelEigenvalues G r, add_zero, ← Finset.sum_filter,
    ← Finset.mul_sum] at hsum
  exact hsum

/-- Twice `levelSpectralRadius G r` is bounded above by `levelEnergy G r`. -/
theorem two_mul_levelSpectralRadius_le_levelEnergy (G : SimpleGraph V) (r : V) :
    2 * levelSpectralRadius G r ≤ levelEnergy G r := by
  have : Nonempty V := ⟨r⟩
  by_cases hpos : 0 < levelSpectralRadius G r
  · rw [levelEnergy_eq_two_mul_sum_pos, levelSpectralRadius_eq_levelEigenvalues_zero G r]
    rw [levelSpectralRadius_eq_levelEigenvalues_zero G r] at hpos
    have hmem : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V)) ∈
        Finset.univ.filter (fun i ↦ 0 < levelEigenvalues G r i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
    have hle := Finset.single_le_sum (fun _ hi ↦ (Finset.mem_filter.mp hi).2.le) hmem
    linarith
  · rw [le_antisymm (not_lt.mp hpos) (levelSpectralRadius_nonneg G r), mul_zero, levelEnergy_def]
    exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Graph isomorphisms preserve `levelEnergy`. -/
theorem Iso.levelEnergy_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r : V) : levelEnergy G r = levelEnergy H (e r) := by
  rw [levelEnergy_def, levelEnergy_def, Iso.levelEigenvalues_eq e r]
  exact Fintype.sum_equiv (finCongr (Fintype.card_congr e.toEquiv)) _ _ fun _ ↦ rfl

/-- The multiplicity `\mathrm{mul}_T(\mu)` of `μ` as an eigenvalue of `levelMatrix G r`. -/
noncomputable def levelMultiplicity (G : SimpleGraph V) (r : V) (μ : ℝ) : ℕ :=
  (Finset.univ.filter fun i ↦ levelEigenvalues G r i = μ).card

/-- Definitional expansion of `levelMultiplicity`. -/
theorem levelMultiplicity_def (G : SimpleGraph V) (r : V) (μ : ℝ) :
    levelMultiplicity G r μ = (Finset.univ.filter fun i ↦ levelEigenvalues G r i = μ).card := rfl

/-- `levelMultiplicity G r μ` equals the root multiplicity of `μ` in `(levelMatrix G r).charpoly`.
-/
theorem levelMultiplicity_eq_rootMultiplicity_charpoly [DecidableEq V] (G : SimpleGraph V)
    (r : V) (μ : ℝ) :
    levelMultiplicity G r μ = (levelMatrix G r).charpoly.rootMultiplicity μ := by
  rw [← Polynomial.count_roots, (isHermitian_levelMatrix G r).roots_charpoly_eq_eigenvalues₀,
    ← levelEigenvalues_def, levelMultiplicity_def, Multiset.count_map, Finset.card_def,
    Finset.filter_val]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)

/-- Graph isomorphisms preserve `levelMultiplicity`. -/
theorem Iso.levelMultiplicity_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r : V) (μ : ℝ) : levelMultiplicity G r μ = levelMultiplicity H (e r) μ := by
  rw [levelMultiplicity_def, levelMultiplicity_def, Iso.levelEigenvalues_eq e r]
  refine Finset.card_bij (fun i _ ↦ Fin.cast (Fintype.card_congr e.toEquiv) i)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ (finCongr (Fintype.card_congr e.toEquiv)).injective h) (fun j hj ↦ ?_)
  exact ⟨Fin.cast (Fintype.card_congr e.toEquiv).symm j,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩, by simp⟩

/-- The Rayleigh quotient `R(M, x) = (x ⬝ᵥ (M *ᵥ x)) / (x ⬝ᵥ x)` of a real square matrix `M` at
vector `x`. -/
noncomputable def rayleighQuotient (M : Matrix V V ℝ) (x : V → ℝ) : ℝ :=
  (x ⬝ᵥ (M *ᵥ x)) / (x ⬝ᵥ x)

/-- Definitional expansion of `rayleighQuotient`. -/
theorem rayleighQuotient_def (M : Matrix V V ℝ) (x : V → ℝ) :
    rayleighQuotient M x = (x ⬝ᵥ (M *ᵥ x)) / (x ⬝ᵥ x) := rfl

/-- If `x ≠ 0` is an eigenvector of `M` with eigenvalue `μ`, then `rayleighQuotient M x = μ`. -/
theorem rayleighQuotient_eq_of_mulVec_eq_smul {M : Matrix V V ℝ} {x : V → ℝ} {μ : ℝ}
    (hx : x ≠ 0) (hMx : M *ᵥ x = μ • x) : rayleighQuotient M x = μ := by
  have hpos : 0 < x ⬝ᵥ x := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := x)).mpr hx
  rw [rayleighQuotient_def, hMx, dotProduct_smul, smul_eq_mul, mul_div_cancel_right₀ μ hpos.ne']

/-- On the Euclidean unit sphere `{x | x ⬝ᵥ x = 1}`, `rayleighQuotient M` has the same image as
the quadratic form `x ↦ x ⬝ᵥ (M *ᵥ x)`. -/
theorem image_rayleighQuotient_unitSphere (M : Matrix V V ℝ) :
    rayleighQuotient M '' {x : V → ℝ | x ⬝ᵥ x = 1} =
      (fun x : V → ℝ ↦ x ⬝ᵥ (M *ᵥ x)) '' {x : V → ℝ | x ⬝ᵥ x = 1} :=
  Set.image_congr fun x hx ↦ by rw [rayleighQuotient_def, Set.mem_ofPred_eq.mp hx, div_one]

/-- On the Euclidean unit sphere, the infimum of `rayleighQuotient M` equals the infimum of
`x ⬝ᵥ (M *ᵥ x)`. -/
theorem sInf_rayleighQuotient_unitSphere_eq (M : Matrix V V ℝ) :
    sInf (rayleighQuotient M '' {x : V → ℝ | x ⬝ᵥ x = 1}) =
      sInf ((fun x : V → ℝ ↦ x ⬝ᵥ (M *ᵥ x)) '' {x : V → ℝ | x ⬝ᵥ x = 1}) := by
  rw [image_rayleighQuotient_unitSphere]

/-- On the Euclidean unit sphere, the supremum of `rayleighQuotient M` equals the supremum of
`x ⬝ᵥ (M *ᵥ x)`. -/
theorem sSup_rayleighQuotient_unitSphere_eq (M : Matrix V V ℝ) :
    sSup (rayleighQuotient M '' {x : V → ℝ | x ⬝ᵥ x = 1}) =
      sSup ((fun x : V → ℝ ↦ x ⬝ᵥ (M *ᵥ x)) '' {x : V → ℝ | x ⬝ᵥ x = 1}) := by
  rw [image_rayleighQuotient_unitSphere]

/-- For a real symmetric matrix `M` on a nonempty finite index type, the infimum of
`x ⬝ᵥ (M *ᵥ x)` over unit vectors equals `hM.minEigenvalue`. -/
theorem sInf_dotProduct_mulVec_unitSphere_eq_minEigenvalue [Nonempty V] {M : Matrix V V ℝ}
    (hM : M.IsSymm) :
    sInf ((fun x : V → ℝ ↦ x ⬝ᵥ (M *ᵥ x)) '' {x : V → ℝ | x ⬝ᵥ x = 1}) = hM.minEigenvalue := by
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · obtain ⟨v, hv1, heig⟩ := hM.exists_unit_eigenvector_minEigenvalue
    refine ⟨v, hv1, ?_⟩
    change v ⬝ᵥ (M *ᵥ v) = _; rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one]
  · rintro _ ⟨x, hx1, rfl⟩
    have hlo := hM.minEigenvalue_mul_dotProduct_le x
    rwa [Set.mem_ofPred_eq.mp hx1, mul_one] at hlo

/-- For a real symmetric matrix `M` on a nonempty finite index type, the infimum of
`rayleighQuotient M` over unit vectors equals `hM.minEigenvalue`. -/
theorem sInf_rayleighQuotient_unitSphere_eq_minEigenvalue [Nonempty V] {M : Matrix V V ℝ}
    (hM : M.IsSymm) :
    sInf (rayleighQuotient M '' {x : V → ℝ | x ⬝ᵥ x = 1}) = hM.minEigenvalue := by
  rw [sInf_rayleighQuotient_unitSphere_eq, sInf_dotProduct_mulVec_unitSphere_eq_minEigenvalue hM]

/-- For a real symmetric matrix `M` on a nonempty finite index type, the supremum of
`x ⬝ᵥ (M *ᵥ x)` over unit vectors equals `hM.maxEigenvalue`. -/
theorem sSup_dotProduct_mulVec_unitSphere_eq_maxEigenvalue [Nonempty V] {M : Matrix V V ℝ}
    (hM : M.IsSymm) :
    sSup ((fun x : V → ℝ ↦ x ⬝ᵥ (M *ᵥ x)) '' {x : V → ℝ | x ⬝ᵥ x = 1}) = hM.maxEigenvalue := by
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · obtain ⟨v, hv1, heig⟩ := hM.exists_unit_eigenvector_maxEigenvalue
    refine ⟨v, hv1, ?_⟩
    change v ⬝ᵥ (M *ᵥ v) = _; rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one]
  · rintro _ ⟨x, hx1, rfl⟩
    have hhi := hM.dotProduct_mulVec_le_maxEigenvalue_mul x
    rwa [Set.mem_ofPred_eq.mp hx1, mul_one] at hhi

/-- For a real symmetric matrix `M` on a nonempty finite index type, the supremum of
`rayleighQuotient M` over unit vectors equals `hM.maxEigenvalue`. -/
theorem sSup_rayleighQuotient_unitSphere_eq_maxEigenvalue [Nonempty V] {M : Matrix V V ℝ}
    (hM : M.IsSymm) :
    sSup (rayleighQuotient M '' {x : V → ℝ | x ⬝ᵥ x = 1}) = hM.maxEigenvalue := by
  rw [sSup_rayleighQuotient_unitSphere_eq, sSup_dotProduct_mulVec_unitSphere_eq_maxEigenvalue hM]

end SpectralAndStructuralInvariants

/-! ### 4. Nine-Vertex Rooted Tree Example -/

section Fig1Tree

/-- The nine-vertex example tree (`v₁, …, v₉` indexed `0, …, 8`, rooted at `0`) with undirected
edges `{0, 1}`, `{1, 2}`, `{2, 7}`, `{2, 8}`, `{0, 5}`, `{5, 4}`, `{5, 6}`, `{6, 3}`. -/
def fig1Tree : SimpleGraph (Fin 9) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 7) ∨ (u = 7 ∧ v = 2) ∨ (u = 2 ∧ v = 8) ∨ (u = 8 ∧ v = 2) ∨
    (u = 0 ∧ v = 5) ∨ (u = 5 ∧ v = 0) ∨ (u = 5 ∧ v = 4) ∨ (u = 4 ∧ v = 5) ∨
    (u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 5) ∨ (u = 6 ∧ v = 3) ∨ (u = 3 ∧ v = 6)
  symm := ⟨fun u v h ↦ by revert h; fin_cases u <;> fin_cases v <;> decide⟩
  loopless := ⟨fun v ↦ by fin_cases v <;> decide⟩

/-- Decidability of adjacency in `fig1Tree`. -/
instance instDecidableRelFig1TreeAdj : DecidableRel fig1Tree.Adj := fun u v ↦ by
  unfold fig1Tree; dsimp only; exact inferInstance

private def fig1Path : ∀ v : Fin 9, fig1Tree.Walk 0 v
  | ⟨0, _⟩ => .nil
  | ⟨1, _⟩ => .cons (v := 1) (by decide) .nil
  | ⟨2, _⟩ => .cons (v := 1) (by decide) (.cons (v := 2) (by decide) .nil)
  | ⟨3, _⟩ => .cons (v := 5) (by decide)
      (.cons (v := 6) (by decide) (.cons (v := 3) (by decide) .nil))
  | ⟨4, _⟩ => .cons (v := 5) (by decide) (.cons (v := 4) (by decide) .nil)
  | ⟨5, _⟩ => .cons (v := 5) (by decide) .nil
  | ⟨6, _⟩ => .cons (v := 5) (by decide) (.cons (v := 6) (by decide) .nil)
  | ⟨7, _⟩ => .cons (v := 1) (by decide)
      (.cons (v := 2) (by decide) (.cons (v := 7) (by decide) .nil))
  | ⟨8, _⟩ => .cons (v := 1) (by decide)
      (.cons (v := 2) (by decide) (.cons (v := 8) (by decide) .nil))

private lemma fig1Path_isPath (v : Fin 9) : (fig1Path v).IsPath := by
  fin_cases v <;> simp [fig1Path, SimpleGraph.Walk.isPath_def]

/-- `fig1Tree` is a tree. -/
theorem isTree_fig1Tree : fig1Tree.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun u v ↦ ((fig1Path u).reachable.symm).trans (fig1Path v).reachable⟩, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← fig1Tree.edgeFinset_card]; decide

/-- Exact vertex levels `![0, 1, 2, 3, 2, 1, 2, 3, 3]` of `fig1Tree` rooted at `0`. -/
theorem vertexLevel_fig1Tree_eq : vertexLevel fig1Tree 0 = ![0, 1, 2, 3, 2, 1, 2, 3, 3] := by
  funext v
  rw [vertexLevel_def, ← isTree_fig1Tree.uniquePath_length_eq_dist 0 v,
    ← isTree_fig1Tree.uniquePath_eq_of_isPath (fig1Path_isPath v)]
  fin_cases v <;> rfl

/-- `fig1Tree` rooted at `0` is not a rooted star. -/
theorem not_isRootedStar_fig1Tree : ¬ IsRootedStar fig1Tree 0 := fun h ↦ by
  have h2 := (isRootedStar_iff_forall_ne_vertexLevel_eq_one isTree_fig1Tree 0).mp h 2 (by decide)
  rw [vertexLevel_fig1Tree_eq] at h2; norm_num at h2

/-- `fig1Tree` rooted at `0` is not a rooted path. -/
theorem not_isRootedPath_fig1Tree : ¬ IsRootedPath fig1Tree 0 := fun h ↦ by
  have h15 : vertexLevel fig1Tree 0 1 = vertexLevel fig1Tree 0 5 := by
    rw [vertexLevel_fig1Tree_eq]; rfl
  exact absurd (h.vertexLevel_injective h15) (by decide)

/-- Explicit $9 \times 9$ level matrix of `fig1Tree` rooted at `0`. -/
theorem levelMatrix_fig1Tree_eq :
    levelMatrix fig1Tree 0 =
      Matrix.of ![
        ![0, 1, 2, 3, 2, 1, 2, 3, 3],
        ![1, 0, 1, 2, 1, 0, 1, 2, 2],
        ![2, 1, 0, 1, 0, 1, 0, 1, 1],
        ![3, 2, 1, 0, 1, 2, 1, 0, 0],
        ![2, 1, 0, 1, 0, 1, 0, 1, 1],
        ![1, 0, 1, 2, 1, 0, 1, 2, 2],
        ![2, 1, 0, 1, 0, 1, 0, 1, 1],
        ![3, 2, 1, 0, 1, 2, 1, 0, 0],
        ![3, 2, 1, 0, 1, 2, 1, 0, 0]] := by
  ext i j; rw [levelMatrix_apply, vertexLevel_fig1Tree_eq]; fin_cases i <;> fin_cases j <;> norm_num

private abbrev fig1BlockSize : Fin 4 → ℕ
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 3

private def fig1LevelToFin9 : (Σ k : Fin 4, Fin (fig1BlockSize k)) → Fin 9
  | ⟨⟨0, _⟩, ⟨0, _⟩⟩ => 0 | ⟨⟨1, _⟩, ⟨0, _⟩⟩ => 1 | ⟨⟨1, _⟩, ⟨1, _⟩⟩ => 5
  | ⟨⟨2, _⟩, ⟨0, _⟩⟩ => 2 | ⟨⟨2, _⟩, ⟨1, _⟩⟩ => 4 | ⟨⟨2, _⟩, ⟨2, _⟩⟩ => 6
  | ⟨⟨3, _⟩, ⟨0, _⟩⟩ => 3 | ⟨⟨3, _⟩, ⟨1, _⟩⟩ => 7 | ⟨⟨3, _⟩, ⟨2, _⟩⟩ => 8

private def fin9ToFig1Level : Fin 9 → Σ k : Fin 4, Fin (fig1BlockSize k)
  | ⟨0, _⟩ => ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ | ⟨1, _⟩ => ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩
  | ⟨2, _⟩ => ⟨⟨2, by decide⟩, ⟨0, by decide⟩⟩ | ⟨3, _⟩ => ⟨⟨3, by decide⟩, ⟨0, by decide⟩⟩
  | ⟨4, _⟩ => ⟨⟨2, by decide⟩, ⟨1, by decide⟩⟩ | ⟨5, _⟩ => ⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩
  | ⟨6, _⟩ => ⟨⟨2, by decide⟩, ⟨2, by decide⟩⟩ | ⟨7, _⟩ => ⟨⟨3, by decide⟩, ⟨1, by decide⟩⟩
  | ⟨8, _⟩ => ⟨⟨3, by decide⟩, ⟨2, by decide⟩⟩

private def fig1LevelEquiv : (Σ k : Fin 4, Fin (fig1BlockSize k)) ≃ Fin 9 where
  toFun := fig1LevelToFin9
  invFun := fin9ToFig1Level
  left_inv := fun ⟨k, j⟩ ↦ by fin_cases k <;> fin_cases j <;> decide
  right_inv := fun v ↦ by fin_cases v <;> decide

private lemma vertexLevel_fig1LevelEquiv (u : Σ k : Fin 4, Fin (fig1BlockSize k)) :
    vertexLevel fig1Tree 0 (fig1LevelEquiv u) = u.1.val := by
  rcases u with ⟨k, j⟩; rw [vertexLevel_fig1Tree_eq]; fin_cases k <;> fin_cases j <;> rfl

/-- The characteristic polynomial of `levelMatrix fig1Tree 0` is
`X ^ 9 - 80 * X ^ 7 - 276 * X ^ 6 - 216 * X ^ 5`. -/
theorem charpoly_levelMatrix_fig1Tree :
    (levelMatrix fig1Tree 0).charpoly =
      Polynomial.X ^ 9 - 80 * Polynomial.X ^ 7 -
        276 * Polynomial.X ^ 6 - 216 * Polynomial.X ^ 5 := by
  let b : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ |(i.val : ℝ) - (j.val : ℝ)|
  have hre : (levelMatrix fig1Tree 0).reindex fig1LevelEquiv.symm fig1LevelEquiv.symm =
      Matrix.shiftedBlockEquitableMatrix fig1BlockSize 0 0 b := by
    ext u v
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, levelMatrix_apply,
      vertexLevel_fig1LevelEquiv, Matrix.shiftedBlockEquitableMatrix_apply, Pi.zero_apply, b,
      Matrix.of_apply]
    by_cases huv : u = v
    · subst huv; simp
    · by_cases hu1 : u.1 = v.1 <;> simp [huv, hu1]
  have hp : ∀ i : Fin 4, 1 ≤ fig1BlockSize i := fun i ↦ by fin_cases i <;> decide
  rw [← Matrix.charpoly_reindex fig1LevelEquiv.symm (levelMatrix fig1Tree 0), hre,
    Matrix.charpoly_shiftedBlockEquitableMatrix fig1BlockSize hp 0 0 b]
  let Q := Matrix.shiftedBlockEquitableQuotient fig1BlockSize 0 0 b
  have hQ_eq : Q = Matrix.of ![![0, 2, 6, 9], ![1, 0, 3, 6], ![2, 2, 0, 3], ![3, 4, 3, 0]] := by
    ext i j
    simp only [Q, Matrix.shiftedBlockEquitableQuotient_apply, Pi.zero_apply, b, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> norm_num [fig1BlockSize]
  have hQ : Q.charpoly =
      Polynomial.X ^ 4 - 80 * Polynomial.X ^ 2 - 276 * Polynomial.X - 216 := by
    rw [hQ_eq, Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Matrix.of_apply,
      Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
    norm_num [Fin.val_zero, Fin.val_one, Fin.val_two]; simp only [Polynomial.C_ofNat]; ring
  have hprod : (∏ i : Fin 4,
      (Polynomial.X - Polynomial.C ((0 : Fin 4 → ℝ) i - (0 : Fin 4 → ℝ) i)) ^
        (fig1BlockSize i - 1)) = Polynomial.X ^ 5 := by
    rw [Fin.prod_univ_four]
    simp only [Pi.zero_apply, sub_self, map_zero, sub_zero, fig1BlockSize]; ring
  change Q.charpoly * _ = _; rw [hQ, hprod]; ring

end Fig1Tree

/-! ### 5. Spectral Bounds, Irreducibility, Perron Vector, and Distance-Matrix Comparison -/

section BoundsIrreducibilityAndDistance

variable {V : Type*}

/-- Every eigenvalue `μ` in `levelSpectrum G r` satisfies
`|μ| ≤ (Fintype.card V - 1) * maxLevel G r`. -/
theorem abs_le_card_sub_one_mul_maxLevel_of_mem_levelSpectrum [Fintype V]
    {G : SimpleGraph V} {r : V} {μ : ℝ} (hμ : μ ∈ levelSpectrum G r) :
    |μ| ≤ ((Fintype.card V - 1 : ℕ) : ℝ) * maxLevel G r := by
  classical
  rw [levelSpectrum_def] at hμ
  obtain ⟨x, hx0, hLx⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  obtain ⟨v₀, hv₀_ne⟩ := Function.ne_iff.mp hx0
  obtain ⟨i₀, _, hi₀_max⟩ :=
    Finset.exists_max_image Finset.univ (fun j ↦ |x j|) ⟨v₀, Finset.mem_univ v₀⟩
  have hxi₀_pos : 0 < |x i₀| :=
    lt_of_lt_of_le (abs_pos.mpr hv₀_ne) (hi₀_max v₀ (Finset.mem_univ v₀))
  have hrow : |μ| * |x i₀| ≤ ((Fintype.card V - 1 : ℕ) : ℝ) * maxLevel G r * |x i₀| := by
    have heq := congrFun hLx i₀
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at heq
    calc |μ| * |x i₀| = |μ * x i₀| := (abs_mul μ (x i₀)).symm
      _ = |∑ j : V, levelMatrix G r i₀ j * x j| := by rw [heq]
      _ ≤ ∑ j : V, |levelMatrix G r i₀ j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : V, levelMatrix G r i₀ j * |x j| := Finset.sum_congr rfl fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (levelMatrix_nonneg G r i₀ j)]
      _ = ∑ j ∈ Finset.univ.erase i₀, levelMatrix G r i₀ j * |x j| := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
            levelMatrix_self, zero_mul, zero_add]
      _ ≤ ∑ _j ∈ Finset.univ.erase i₀, (maxLevel G r : ℝ) * |x i₀| := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul ?_
            (hi₀_max j (Finset.mem_univ j)) (abs_nonneg _) (Nat.cast_nonneg _)
          rw [levelMatrix_apply, abs_sub_le_iff]
          have : (vertexLevel G r i₀ : ℝ) ≤ maxLevel G r :=
            Nat.cast_le.mpr (vertexLevel_le_maxLevel G r i₀)
          have : (vertexLevel G r j : ℝ) ≤ maxLevel G r :=
            Nat.cast_le.mpr (vertexLevel_le_maxLevel G r j)
          have : (0 : ℝ) ≤ vertexLevel G r i₀ := Nat.cast_nonneg _
          have : (0 : ℝ) ≤ vertexLevel G r j := Nat.cast_nonneg _
          constructor <;> linarith
      _ = ((Fintype.card V - 1 : ℕ) : ℝ) * maxLevel G r * |x i₀| := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
            nsmul_eq_mul, mul_assoc]
  exact le_of_mul_le_mul_right hrow hxi₀_pos

/-- Every ordered level eigenvalue satisfies
`|levelEigenvalues G r i| ≤ (Fintype.card V - 1) * maxLevel G r`. -/
theorem abs_levelEigenvalues_le_card_sub_one_mul_maxLevel [Fintype V]
    (G : SimpleGraph V) (r : V) (i : Fin (Fintype.card V)) :
    |levelEigenvalues G r i| ≤ ((Fintype.card V - 1 : ℕ) : ℝ) * maxLevel G r :=
  abs_le_card_sub_one_mul_maxLevel_of_mem_levelSpectrum
    (mem_levelSpectrum_iff_exists_levelEigenvalues.mpr ⟨i, rfl⟩)

/-- The level spectral radius satisfies
`levelSpectralRadius G r ≤ (Fintype.card V - 1) * maxLevel G r`. -/
theorem levelSpectralRadius_le_card_sub_one_mul_maxLevel [Fintype V]
    (G : SimpleGraph V) (r : V) :
    levelSpectralRadius G r ≤ ((Fintype.card V - 1 : ℕ) : ℝ) * maxLevel G r := by
  have : Nonempty V := ⟨r⟩
  refine (le_abs_self _).trans ?_
  rw [levelSpectralRadius_eq_levelEigenvalues_zero]
  exact abs_levelEigenvalues_le_card_sub_one_mul_maxLevel G r _

/-- When `G` is a tree on at most `2` vertices, `levelSpectralRadius G r` attains
`(Fintype.card V - 1) * maxLevel G r`. -/
theorem levelSpectralRadius_eq_card_sub_one_mul_maxLevel_of_card_le_two [Fintype V]
    {G : SimpleGraph V} (hG : G.IsTree) (r : V) (hcard : Fintype.card V ≤ 2) :
    levelSpectralRadius G r = ((Fintype.card V - 1 : ℕ) : ℝ) * maxLevel G r := by
  classical
  have : Nonempty V := hG.connected.nonempty
  have hpos := Fintype.card_pos (α := V)
  rcases (show Fintype.card V = 1 ∨ Fintype.card V = 2 by omega) with hc | hc
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hc.le
    have hL0 : levelMatrix G r = 0 := by
      ext u v; rw [Subsingleton.elim u v, levelMatrix_self, Matrix.zero_apply]
    rw [levelSpectralRadius_def, hL0, Matrix.realSpectralRadius_zero, hc]; simp
  · have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨w, hwr⟩ := exists_ne r
    have huniv : (Finset.univ : Finset V) = {r, w} :=
      (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_pair hwr.symm, Finset.card_univ, hc])).symm
    have hstar : IsRootedStar G r := by
      rw [isRootedStar_iff_forall_ne_vertexLevel_eq_one hG r]; intro v hvr
      rcases Finset.mem_insert.mp (huniv ▸ Finset.mem_univ v) with rfl | hvw
      · exact absurd rfl hvr
      · rw [Finset.mem_singleton.mp hvw, vertexLevel_def, SimpleGraph.dist_eq_one_iff_adj]
        obtain ⟨p⟩ := hG.connected.preconnected r w
        cases p with
        | nil => exact absurd rfl hwr.symm
        | @cons _ z _ hadj _ =>
          rcases Finset.mem_insert.mp (huniv ▸ Finset.mem_univ z) with rfl | hzw
          · exact absurd rfl hadj.ne
          · rwa [Finset.mem_singleton.mp hzw] at hadj
    have hw1 := (isRootedStar_iff_forall_ne_vertexLevel_eq_one hG r).mp hstar w hwr
    have heig : levelMatrix G r *ᵥ (fun _ ↦ (1 : ℝ)) = (1 : ℝ) • (fun _ ↦ (1 : ℝ)) := by
      ext u; simp only [Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul]
      rw [huniv, Finset.sum_pair hwr.symm]
      rcases Finset.mem_insert.mp (huniv ▸ Finset.mem_univ u) with hu_eq | huw
      · rw [hu_eq]; simp [levelMatrix_apply, hw1]
      · rw [Finset.mem_singleton.mp huw]; simp [levelMatrix_apply, hw1]
    rw [levelSpectralRadius_def,
      Matrix.realSpectralRadius_eq_of_mulVec_eq_smul (levelMatrix_nonneg G r)
        (fun _ ↦ zero_lt_one) heig, hc, hstar.maxLevel_eq_one]
    norm_num

/-- When `G` is a tree on at most `2` vertices, every ordered eigenvalue of `levelMatrix G r`
satisfies `|levelEigenvalues G r i| = (Fintype.card V - 1) * maxLevel G r`. -/
theorem abs_levelEigenvalues_eq_card_sub_one_mul_maxLevel_of_card_le_two [Fintype V]
    {G : SimpleGraph V} (hG : G.IsTree) (r : V) (hcard : Fintype.card V ≤ 2)
    (i : Fin (Fintype.card V)) :
    |levelEigenvalues G r i| = ((Fintype.card V - 1 : ℕ) : ℝ) * maxLevel G r := by
  have : Nonempty V := ⟨r⟩
  have hρ := levelSpectralRadius_eq_card_sub_one_mul_maxLevel_of_card_le_two hG r hcard
  have h0_eq : levelEigenvalues G r ⟨0, Fintype.card_pos⟩ = levelSpectralRadius G r :=
    (levelSpectralRadius_eq_levelEigenvalues_zero G r).symm
  have h0_abs : |levelEigenvalues G r ⟨0, Fintype.card_pos⟩| =
      ((Fintype.card V - 1 : ℕ) : ℝ) * maxLevel G r := by
    rw [h0_eq, abs_of_nonneg (levelSpectralRadius_nonneg G r), hρ]
  have hpos := Fintype.card_pos (α := V)
  rcases (show Fintype.card V = 1 ∨ Fintype.card V = 2 by omega) with hc | hc
  · have hi0 : i = ⟨0, Fintype.card_pos⟩ := Fin.ext (by omega)
    rwa [hi0]
  · rcases (show i.val = 0 ∨ i.val = 1 by omega) with hi0 | hi1
    · have hi_eq : i = ⟨0, Fintype.card_pos⟩ := Fin.ext hi0
      rwa [hi_eq]
    · have hi_eq : i = ⟨1, by omega⟩ := Fin.ext hi1
      have hsum := sum_levelEigenvalues G r
      have huniv : (Finset.univ : Finset (Fin (Fintype.card V))) =
          {⟨0, Fintype.card_pos⟩, ⟨1, by omega⟩} := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, Fin.ext_iff]
        omega
      rw [huniv, Finset.sum_pair (by simp [Fin.ext_iff])] at hsum
      have h1_neg : levelEigenvalues G r ⟨1, by omega⟩ =
          -levelEigenvalues G r ⟨0, Fintype.card_pos⟩ := by linarith
      rw [hi_eq, h1_neg, abs_neg, h0_abs]

/-- When `G` is a tree on at most `2` vertices, every eigenvalue `μ ∈ levelSpectrum G r` satisfies
`|μ| = (Fintype.card V - 1) * maxLevel G r`. -/
theorem abs_eq_card_sub_one_mul_maxLevel_of_mem_levelSpectrum_of_card_le_two [Fintype V]
    {G : SimpleGraph V} (hG : G.IsTree) {r : V} (hcard : Fintype.card V ≤ 2) {μ : ℝ}
    (hμ : μ ∈ levelSpectrum G r) :
    |μ| = ((Fintype.card V - 1 : ℕ) : ℝ) * maxLevel G r := by
  obtain ⟨i, rfl⟩ := mem_levelSpectrum_iff_exists_levelEigenvalues.mp hμ
  exact abs_levelEigenvalues_eq_card_sub_one_mul_maxLevel_of_card_le_two hG r hcard i

/-- The sum of squares of the eigenvalues of `levelMatrix G r` equals `sumSqLevelDiff G r`. -/
theorem sum_sq_levelEigenvalues_eq_sumSqLevelDiff [Fintype V] (G : SimpleGraph V) (r : V) :
    ∑ i, levelEigenvalues G r i ^ 2 = sumSqLevelDiff G r := by
  classical
  let L := levelMatrix G r
  let hH := isHermitian_levelMatrix G r
  have hsum : ∑ i : Fin (Fintype.card V), levelEigenvalues G r i ^ 2 =
      ∑ v : V, hH.eigenvalues v ^ 2 := by
    rw [levelEigenvalues_def]
    exact (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _
      fun _ ↦ rfl).symm
  have hspec : L * L =
      Unitary.conjStarAlgAut ℝ _ hH.eigenvectorUnitary
        (Matrix.diagonal fun v ↦ hH.eigenvalues v ^ 2) := by
    have h1 := hH.spectral_theorem
    calc L * L = _ := congrArg₂ (· * ·) h1 h1
      _ = Unitary.conjStarAlgAut ℝ _ hH.eigenvectorUnitary
            (Matrix.diagonal (fun v ↦ (hH.eigenvalues v : ℝ)) *
              Matrix.diagonal (fun v ↦ (hH.eigenvalues v : ℝ))) := (map_mul _ _ _).symm
      _ = _ := by rw [Matrix.diagonal_mul_diagonal]; congr 1; funext v; simp [sq]
  have htr1 : (L * L).trace = ∑ v : V, hH.eigenvalues v ^ 2 := by
    rw [hspec, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm, ← mul_assoc,
      Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
  have htr2 : (L * L).trace = sumSqLevelDiff G r := by
    rw [Matrix.trace, sumSqLevelDiff_def]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun v _ ↦ by
      change levelMatrix G r u v * levelMatrix G r v u = levelMatrix G r u v ^ 2
      rw [levelMatrix_comm G r v u, sq]
  rw [hsum, ← htr1, htr2]

/-- On `Fin n`, the sum of squared level eigenvalues equals twice the sum of squared level
differences over strictly ordered pairs `i < j`. -/
theorem sum_sq_levelEigenvalues_eq_two_mul_sum_lt {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) :
    ∑ i, levelEigenvalues G r i ^ 2 =
      2 * ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        levelMatrix G r p.1 p.2 ^ 2 := by
  rw [sum_sq_levelEigenvalues_eq_sumSqLevelDiff, sumSqLevelDiff_eq_two_mul_sum_lt]

/-- Quadratic lower bound on the level spectral radius:
`sumSqLevelDiff G r / Fintype.card V ≤ levelSpectralRadius G r ^ 2`. -/
theorem sumSqLevelDiff_div_card_le_sq_levelSpectralRadius [Fintype V]
    (G : SimpleGraph V) (r : V) :
    sumSqLevelDiff G r / (Fintype.card V : ℝ) ≤ levelSpectralRadius G r ^ 2 := by
  have : Nonempty V := ⟨r⟩
  rw [div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos), ← sum_sq_levelEigenvalues_eq_sumSqLevelDiff]
  calc ∑ i : Fin (Fintype.card V), levelEigenvalues G r i ^ 2
      ≤ ∑ _i : Fin (Fintype.card V), levelSpectralRadius G r ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ (sq_abs (levelEigenvalues G r i)).symm ▸
          pow_le_pow_left₀ (abs_nonneg _) (abs_levelEigenvalues_le_levelSpectralRadius G r i) 2
    _ = levelSpectralRadius G r ^ 2 * Fintype.card V := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- When `G` is a tree on at most `2` vertices,
`sumSqLevelDiff G r / Fintype.card V = levelSpectralRadius G r ^ 2`. -/
theorem sumSqLevelDiff_div_card_eq_sq_levelSpectralRadius_of_card_le_two [Fintype V]
    {G : SimpleGraph V} (hG : G.IsTree) (r : V) (hcard : Fintype.card V ≤ 2) :
    sumSqLevelDiff G r / (Fintype.card V : ℝ) = levelSpectralRadius G r ^ 2 := by
  have : Nonempty V := hG.connected.nonempty
  have hpos := Fintype.card_pos (α := V)
  rw [← sum_sq_levelEigenvalues_eq_sumSqLevelDiff]
  rcases (show Fintype.card V = 1 ∨ Fintype.card V = 2 by omega) with hc | hc
  · have hρ : levelSpectralRadius G r = 0 := by
      rw [levelSpectralRadius_eq_card_sub_one_mul_maxLevel_of_card_le_two hG r hcard, hc]; simp
    have h0 : ∀ i : Fin (Fintype.card V), levelEigenvalues G r i = 0 := fun i ↦
      abs_nonpos_iff.mp (hρ ▸ abs_levelEigenvalues_le_levelSpectralRadius G r i)
    simp [h0, hρ]
  · let e : Fin 2 ≃ Fin (Fintype.card V) := finCongr hc.symm
    have htr : levelEigenvalues G r (e 0) + levelEigenvalues G r (e 1) = 0 := by
      have h2 := Fintype.sum_equiv e (fun j ↦ levelEigenvalues G r (e j))
        (levelEigenvalues G r) fun _ ↦ rfl
      rwa [Fin.sum_univ_two, sum_levelEigenvalues] at h2
    have hsq : ∑ i : Fin (Fintype.card V), levelEigenvalues G r i ^ 2 =
        levelEigenvalues G r (e 0) ^ 2 + levelEigenvalues G r (e 1) ^ 2 := by
      have h2 := Fintype.sum_equiv e (fun j ↦ levelEigenvalues G r (e j) ^ 2)
        (fun i ↦ levelEigenvalues G r i ^ 2) fun _ ↦ rfl
      rw [Fin.sum_univ_two] at h2; exact h2.symm
    have he0 : levelEigenvalues G r (e 0) = levelSpectralRadius G r := by
      rw [levelSpectralRadius_eq_levelEigenvalues_zero G r]; rfl
    have he1 : levelEigenvalues G r (e 1) = -levelSpectralRadius G r := by linarith
    rw [hsq, he0, he1, hc]; ring

/-- The vertex set of a rooted tree `(G, r)` admits no bipartition into two disjoint nonempty
subsets `U, W` across which all entries of `levelMatrix G r` vanish. -/
theorem not_exists_bipartition_levelMatrix_eq_zero {G : SimpleGraph V} (hG : G.IsTree) (r : V) :
    ¬ ∃ U W : Set V, U.Nonempty ∧ W.Nonempty ∧ Disjoint U W ∧ U ∪ W = Set.univ ∧
      ∀ u ∈ U, ∀ w ∈ W, levelMatrix G r u w = 0 := by
  rintro ⟨U, W, ⟨u₀, hu₀⟩, ⟨w₀, hw₀⟩, hdisj, huniv, hzero⟩
  rcases (huniv.symm ▸ Set.mem_univ r : r ∈ U ∪ W) with hrU | hrW
  · have hw0 := hzero r hrU w₀ hw₀
    simp only [levelMatrix_apply, vertexLevel_self, Nat.cast_zero, zero_sub, abs_neg,
      abs_eq_zero, Nat.cast_eq_zero] at hw0
    exact Set.disjoint_left.mp hdisj hrU (((vertexLevel_eq_zero_iff hG).mp hw0) ▸ hw₀)
  · have hu0 := hzero u₀ hu₀ r hrW
    simp only [levelMatrix_apply, vertexLevel_self, Nat.cast_zero, sub_zero,
      abs_eq_zero, Nat.cast_eq_zero] at hu0
    exact Set.disjoint_left.mp hdisj (((vertexLevel_eq_zero_iff hG).mp hu0) ▸ hu₀) hrW

/-- On any nontrivial vertex type, the level matrix of a rooted tree is irreducible. -/
theorem isIrreducible_levelMatrix [Nontrivial V] {G : SimpleGraph V} (hG : G.IsTree) (r : V) :
    (levelMatrix G r).IsIrreducible := by
  refine ⟨levelMatrix_nonneg G r, fun u v ↦ ?_⟩
  let _ : Quiver V := Matrix.toQuiver (levelMatrix G r)
  have hpos_r : ∀ x : V, x ≠ r → 0 < levelMatrix G r r x := fun x hx ↦ by
    rw [levelMatrix_apply, vertexLevel_self, Nat.cast_zero, zero_sub, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_pos.mpr (vertexLevel_pos_of_ne hG hx)
  have hpos_l : ∀ x : V, x ≠ r → 0 < levelMatrix G r x r := fun x hx ↦
    levelMatrix_comm G r x r ▸ hpos_r x hx
  by_cases hur : u = r
  · rw [hur]
    by_cases hvr : v = r
    · rw [hvr]; obtain ⟨w, hwr⟩ := exists_ne r
      let p₁ : Quiver.Path r w := Quiver.Path.nil.cons (PLift.up (hpos_r w hwr))
      exact ⟨p₁.cons (PLift.up (hpos_l w hwr)), Nat.zero_lt_succ 1⟩
    · let p₁ : Quiver.Path r v := Quiver.Path.nil.cons (PLift.up (hpos_r v hvr))
      exact ⟨p₁, Nat.zero_lt_succ 0⟩
  · by_cases hvr : v = r
    · rw [hvr]; let p₁ : Quiver.Path u r := Quiver.Path.nil.cons (PLift.up (hpos_l u hur))
      exact ⟨p₁, Nat.zero_lt_succ 0⟩
    · let p₁ : Quiver.Path u r := Quiver.Path.nil.cons (PLift.up (hpos_l u hur))
      exact ⟨p₁.cons (PLift.up (hpos_r v hvr)), Nat.zero_lt_succ 1⟩

/-- The canonical strictly positive Euclidean-unit Perron eigenvector of `levelMatrix G r` for a
nontrivial finite rooted tree `(G, r)`. -/
noncomputable def levelPerronVec [Fintype V] (G : SimpleGraph V) (r : V) : V → ℝ :=
  Matrix.perronVec (levelMatrix G r)

/-- Definitional expansion of `levelPerronVec`. -/
theorem levelPerronVec_def [Fintype V] (G : SimpleGraph V) (r : V) :
    levelPerronVec G r = Matrix.perronVec (levelMatrix G r) := rfl

/-- Every coordinate of `levelPerronVec G r` is strictly positive on a nontrivial rooted tree. -/
theorem levelPerronVec_pos [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.IsTree) (r v : V) : 0 < levelPerronVec G r v :=
  Matrix.perronVec_pos (isIrreducible_levelMatrix hG r) v

/-- `levelPerronVec G r` has Euclidean unit norm `levelPerronVec G r ⬝ᵥ levelPerronVec G r = 1`. -/
@[simp]
theorem levelPerronVec_dotProduct_self [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) : levelPerronVec G r ⬝ᵥ levelPerronVec G r = 1 :=
  Matrix.perronVec_dotProduct_self (isIrreducible_levelMatrix hG r)

/-- `levelPerronVec G r` is an eigenvector of `levelMatrix G r` for `levelSpectralRadius G r`. -/
theorem levelMatrix_mulVec_levelPerronVec [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) :
    levelMatrix G r *ᵥ levelPerronVec G r = levelSpectralRadius G r • levelPerronVec G r := by
  rw [levelPerronVec_def, levelSpectralRadius_eq_perronRoot]
  exact Matrix.mulVec_perronVec (isIrreducible_levelMatrix hG r)

/-- Any nonnegative unit eigenvector of `levelMatrix G r` equals `levelPerronVec G r`. -/
theorem eq_levelPerronVec_of_mulVec_eq_of_nonneg_norm [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.IsTree) (r : V) {v : V → ℝ} {μ : ℝ}
    (hv_nn : 0 ≤ v) (hv_norm : v ⬝ᵥ v = 1) (heig : levelMatrix G r *ᵥ v = μ • v) :
    v = levelPerronVec G r :=
  Matrix.eq_perronVec_of_mulVec_eq_of_nonneg_norm (isIrreducible_levelMatrix hG r)
    hv_nn hv_norm heig

/-- The Rayleigh quotient of `levelMatrix G r` at `levelPerronVec G r` equals
`levelSpectralRadius G r`. -/
theorem rayleighQuotient_levelMatrix_levelPerronVec [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.IsTree) (r : V) :
    rayleighQuotient (levelMatrix G r) (levelPerronVec G r) = levelSpectralRadius G r :=
  rayleighQuotient_eq_of_mulVec_eq_smul
    (fun h0 ↦ (levelPerronVec_pos hG r r).ne' (congrFun h0 r))
    (levelMatrix_mulVec_levelPerronVec hG r)

/-- On a nontrivial finite vertex type, the level spectral radius of a rooted tree is strictly
positive. -/
theorem levelSpectralRadius_pos [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) : 0 < levelSpectralRadius G r := by
  obtain ⟨w, hwr⟩ := exists_ne r
  have heig := congrFun (levelMatrix_mulVec_levelPerronVec hG r) r
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at heig
  have hterm_pos : 0 < levelMatrix G r r w * levelPerronVec G r w := by
    refine mul_pos ?_ (levelPerronVec_pos hG r w)
    rw [levelMatrix_apply, vertexLevel_self, Nat.cast_zero, zero_sub, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_pos.mpr (vertexLevel_pos_of_ne hG hwr)
  have hsum_pos : 0 < ∑ v : V, levelMatrix G r r v * levelPerronVec G r v :=
    lt_of_lt_of_le hterm_pos <| Finset.single_le_sum
      (fun v _ ↦ mul_nonneg (levelMatrix_nonneg G r r v) (levelPerronVec_pos hG r v).le)
      (Finset.mem_univ w)
  exact pos_of_mul_pos_left (heig ▸ hsum_pos) (levelPerronVec_pos hG r r).le

/-- For a nontrivial finite rooted tree, `levelEnergy G r = 2 * levelSpectralRadius G r` holds if
and only if `levelMatrix G r` has exactly one strictly positive eigenvalue. -/
theorem levelEnergy_eq_two_mul_levelSpectralRadius_iff [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.IsTree) {r : V} :
    levelEnergy G r = 2 * levelSpectralRadius G r ↔
      (Finset.univ.filter fun i ↦ 0 < levelEigenvalues G r i).card = 1 := by
  classical
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  have hρ_eq : levelSpectralRadius G r = levelEigenvalues G r i₀ :=
    levelSpectralRadius_eq_levelEigenvalues_zero G r
  have hi₀_pos : 0 < levelEigenvalues G r i₀ := hρ_eq ▸ levelSpectralRadius_pos hG r
  rw [levelEnergy_eq_two_mul_sum_pos, hρ_eq]
  set S := Finset.univ.filter fun i : Fin (Fintype.card V) ↦ 0 < levelEigenvalues G r i
  have hi₀_mem : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_pos⟩
  refine ⟨fun heq ↦ ?_, fun hcard ↦ ?_⟩
  · have hsum_eq : ∑ i ∈ S, levelEigenvalues G r i = levelEigenvalues G r i₀ := by linarith
    rw [← Finset.add_sum_erase S _ hi₀_mem] at hsum_eq
    have herase_zero : ∑ i ∈ S.erase i₀, levelEigenvalues G r i = 0 := by linarith
    have herase_empty : S.erase i₀ = ∅ := Finset.eq_empty_of_forall_notMem fun i hi ↦
      ((Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2).ne'
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ hj ↦
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2.le).mp herase_zero i hi)
    have hS : S = {i₀} := by rw [← Finset.insert_erase hi₀_mem, herase_empty]; rfl
    rw [hS, Finset.card_singleton]
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
    have hi₀_a : i₀ = a := Finset.mem_singleton.mp (ha ▸ hi₀_mem)
    rw [ha, ← hi₀_a, Finset.sum_singleton]

/-- In a rooted tree `(G, r)`, every entry of `levelMatrix G r` is bounded above by the
corresponding entry of `G.distanceMatrix ℝ`. -/
theorem levelMatrix_le_distanceMatrix {G : SimpleGraph V} (hG : G.IsTree) (r u v : V) :
    levelMatrix G r u v ≤ G.distanceMatrix ℝ u v := by
  rw [levelMatrix_apply, SimpleGraph.distanceMatrix_apply, vertexLevel_def, vertexLevel_def,
    abs_sub_le_iff]
  have h1 : G.dist r u ≤ G.dist r v + G.dist v u := hG.connected.dist_triangle
  have h2 : G.dist r v ≤ G.dist r u + G.dist u v := hG.connected.dist_triangle
  rw [@SimpleGraph.dist_comm _ G v u] at h1
  have h1' : (G.dist r u : ℝ) ≤ (G.dist r v : ℝ) + (G.dist u v : ℝ) := by exact_mod_cast h1
  have h2' : (G.dist r v : ℝ) ≤ (G.dist r u : ℝ) + (G.dist u v : ℝ) := by exact_mod_cast h2
  constructor <;> linarith

/-- In a rooted tree `(G, r)`, `levelMatrix G r u v = G.distanceMatrix ℝ u v` holds if and only if
`u` and `v` are comparable in the ancestor order (`hG.IsAncestor r u v ∨ hG.IsAncestor r v u`). -/
theorem levelMatrix_eq_distanceMatrix_iff_isAncestor {G : SimpleGraph V} (hG : G.IsTree)
    (r u v : V) :
    levelMatrix G r u v = G.distanceMatrix ℝ u v ↔
      hG.IsAncestor r u v ∨ hG.IsAncestor r v u := by
  rw [levelMatrix_apply, SimpleGraph.distanceMatrix_apply, vertexLevel_def, vertexLevel_def,
    hG.isAncestor_iff_dist_add_dist_eq, hG.isAncestor_iff_dist_add_dist_eq]
  refine ⟨fun heq ↦ ?_, fun hanc ↦ ?_⟩
  · rcases le_total (G.dist r u) (G.dist r v) with hle | hle
    · left; rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hle))] at heq
      have hlin : (G.dist r u : ℝ) + (G.dist u v : ℝ) = (G.dist r v : ℝ) := by linarith
      exact_mod_cast hlin
    · right; rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle))] at heq
      rw [@SimpleGraph.dist_comm _ G v u]
      have hlin : (G.dist r v : ℝ) + (G.dist u v : ℝ) = (G.dist r u : ℝ) := by linarith
      exact_mod_cast hlin
  · rcases hanc with huv | hvu
    · have huv' : (G.dist r u : ℝ) + (G.dist u v : ℝ) = (G.dist r v : ℝ) := by exact_mod_cast huv
      have hle : (G.dist r u : ℝ) - (G.dist r v : ℝ) ≤ 0 := by
        have : (0 : ℝ) ≤ G.dist u v := Nat.cast_nonneg _; linarith
      rw [abs_of_nonpos hle]; linarith
    · rw [@SimpleGraph.dist_comm _ G v u] at hvu
      have hvu' : (G.dist r v : ℝ) + (G.dist u v : ℝ) = (G.dist r u : ℝ) := by exact_mod_cast hvu
      have hge : 0 ≤ (G.dist r u : ℝ) - (G.dist r v : ℝ) := by
        have : (0 : ℝ) ≤ G.dist u v := Nat.cast_nonneg _; linarith
      rw [abs_of_nonneg hge]; linarith

/-- In a finite rooted tree `(G, r)`, `levelMatrix G r = G.distanceMatrix ℝ` holds if and only if
`(G, r)` is a rooted path. -/
theorem levelMatrix_eq_distanceMatrix_iff_isRootedPath [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) :
    levelMatrix G r = G.distanceMatrix ℝ ↔ IsRootedPath G r := by
  refine ⟨fun heq ↦ ?_, fun ⟨e, hr⟩ ↦ ?_⟩
  · rw [isRootedPath_iff_vertexLevel_injective hG r]; intro u v huv
    have h0 : levelMatrix G r u v = 0 := by simp [levelMatrix_apply, huv]
    rw [heq, SimpleGraph.distanceMatrix_apply, Nat.cast_eq_zero] at h0
    exact hG.connected.dist_eq_zero_iff.mp h0
  · ext u v
    rw [levelMatrix_apply, SimpleGraph.distanceMatrix_apply,
      vertexLevel_eq_val_of_iso_pathGraph e hr u, vertexLevel_eq_val_of_iso_pathGraph e hr v,
      ← e.dist_eq u v, SimpleGraph.dist_pathGraph]
    rcases le_total (e u).val (e v).val with hle | hle
    · have hsub : ((e u).val : ℝ) - ((e v).val : ℝ) ≤ 0 := sub_nonpos.mpr (Nat.cast_le.mpr hle)
      have hnat : Int.natAbs (((e u).val : ℤ) - ((e v).val : ℤ)) = (e v).val - (e u).val := by omega
      rw [abs_of_nonpos hsub, hnat, Nat.cast_sub hle]; ring
    · have hsub : 0 ≤ ((e u).val : ℝ) - ((e v).val : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hle)
      have hnat : Int.natAbs (((e u).val : ℤ) - ((e v).val : ℤ)) = (e u).val - (e v).val := by omega
      rw [abs_of_nonneg hsub, hnat, Nat.cast_sub hle]

end BoundsIrreducibilityAndDistance

end Papers.arxiv_2309_11194
