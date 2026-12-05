module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farzad Maghsoudi, Babak Miraftab, Sho Suda,
   "On Matrix Product Factorization of graphs", arXiv:2312.08615,
   https://arxiv.org/abs/2312.08615, DOI: https://doi.org/10.1007/s10801-024-01377-0. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.AssociationScheme.Defs
public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Preliminaries on Matrix Products of Graphs and MPF Factorizations

This module formalizes the preliminary definitions, examples, and structural lemmas for matrix
products of labeled simple graphs and matrix product factorizable (MPF) graphs from
Maghsoudi, Miraftab, and Suda (`arXiv:2312.08615`). All declarations live in
`Papers.arxiv_2312_08615` and are proved under standard Lean axioms.

1. **Vertex relabelings and classical adjacency matrices**: `relabel`, `relabelIso`,
   `isRegularOfDegree_relabel`, and `classicalAdjMatrix`.
2. **Matrix products of labeled graphs**: `matrixProductAdj`, `matrixProductDigraph`, and the
   6-vertex example (`exampleTwoTriangles`, `exampleThreeMatching`) demonstrating sensitivity
   to labelings.
3. **Graphical pairs, graphical matrix products, commutativity, and simultaneous diagonalization**:
   `IsGraphicalPair`, `graphicalProductDigraph`, `graphicalMatrixProduct`, commutativity, and
   orthogonal simultaneous diagonalizability over `ℝ`
   (`IsGraphicalPair.exists_orthogonal_simultaneous_diag`).
4. **Coloured diamonds and the diamond condition**: `HasAltTwoPath`,
   `IsColouredDiamondBetween`, `SatisfiesDiamondCondition`, the 2-colouring of $K_5$,
   looplessness via disjointness, and the diamond characterization of graphical pairs.
5. **Degrees, regularity, and component degree invariance**: multiplicativity of vertex degrees,
   preservation of regularity, and invariance of factor degrees along connected components.
6. **MPF graphs, labeling invariance, even edge count, and web graphs**: `IsMPF`,
   arbitrary-labeling and isomorphism invariance (`iso_isMPF_iff`), even edge counts, reusable
   edge-parity and trivial-MPF helpers (`even_card_of_involutive_ne`, `isMPF_bot`,
   `isMPF_of_subsingleton`), and `webGraph`.

## Main declarations

- `relabel`, `relabelIso`, `isRegularOfDegree_relabel`, `classicalAdjMatrix`
- `matrixProductAdj`, `matrixProductDigraph`, `exampleTwoTriangles`, `exampleThreeMatching`
- `IsGraphicalPair`, `graphicalProductDigraph`, `graphicalMatrixProduct`,
  `IsGraphicalPair.exists_orthogonal_simultaneous_diag`
- `HasAltTwoPath`, `IsColouredDiamondBetween`, `SatisfiesDiamondCondition`,
  `matrixProductDigraph_isLoopless_iff_disjoint`, `isGraphicalPair_iff_satisfiesDiamondCondition`,
  `isGraphicalPair_iff_satisfiesDiamondCondition_and_diag_le_one`
- `IsGraphicalPair.degree_graphicalMatrixProduct`,
  `IsGraphicalPair.isRegularOfDegree_graphicalMatrixProduct`,
  `IsGraphicalPair.degree_relabel_eq_of_adj_right`,
  `IsGraphicalPair.degree_relabel_eq_of_reachable_right`
- `IsMPF`, `IsMPF.exists_graphicalPair_of_labeling`, `isMPF_iff_exists_mul_classicalAdjMatrix`,
  `iso_isMPF_iff`, `isMPF_bot`, `isMPF_of_subsingleton`, `even_card_of_involutive_ne`,
  `IsMPF.even_card_edgeFinset`, `IsMPF.even_ncard_edgeSet`, `webGraph`,
  `card_edgeFinset_webGraph`

## Source correspondence

- `Matrix_multiplication.tex`:
  - Section 2, Definition 2.1 & Example 2.2:
    `matrixProductAdj`, `matrixProductDigraph`, `exampleTwoTriangles`, `exampleThreeMatching`,
    `matrixProductAdj_example_ne`, `matrixProductDigraph_example_ne`.
  - Section 2, Definitions 2.3–2.4, commutativity, & Remark 2.5: `IsGraphicalPair`,
    `graphicalProductDigraph`,
    `graphicalMatrixProduct`, `matrixProductAdj_comm_of_isGraphicalPair`,
    `graphicalProductDigraph_comm`, `graphicalMatrixProduct_comm`,
    `IsGraphicalPair.exists_orthogonal_simultaneous_diag`.
  - Section 2, Definition 2.6, Example 2.7, & Lemma 2.8: `HasAltTwoPath`,
    `IsColouredDiamondBetween`, `SatisfiesDiamondCondition`,
    `examplePentagram`, `satisfiesDiamondCondition_cycleGraph_five_examplePentagram`,
    `matrixProductDigraph_isLoopless_iff_disjoint`,
    `graphicalProductDigraph_isLoopless_iff_disjoint`,
    `isGraphicalPair_iff_satisfiesDiamondCondition`,
    `isGraphicalPair_iff_satisfiesDiamondCondition_and_diag_le_one`.
  - Section 2, Lemma 2.9, Corollary 2.10, & Lemma 2.11:
    `IsGraphicalPair.degree_graphicalMatrixProduct`,
    `IsGraphicalPair.isRegularOfDegree_graphicalMatrixProduct`,
    `IsGraphicalPair.degree_relabel_eq_of_adj_right`,
    `IsGraphicalPair.degree_relabel_eq_of_reachable_right`.
  - Section 3, Definition 3.1, Lemma 3.2, Theorem 3.3, & Definition 3.35: `IsMPF`,
    `IsMPF.exists_graphicalPair_of_labeling`, `isMPF_iff_exists_mul_classicalAdjMatrix`,
    `iso_isMPF_iff`, `IsMPF.even_card_edgeFinset`, `IsMPF.even_ncard_edgeSet`, `webGraph`,
    `card_edgeFinset_webGraph`.

## Formalization Notes

- In Lemma 2.8(2) (`\label{lem 3}`, lines 390–398), the forward implication from `IsGraphicalPair`
  to `SatisfiesDiamondCondition` holds unconditionally
  (`IsGraphicalPair.satisfiesDiamondCondition`), and the equivalence holds whenever `G` and `H`
  have disjoint relabeled edge sets, i.e., when $G \oplus H$ has no parallel edges
  (`isGraphicalPair_iff_satisfiesDiamondCondition`). When $G$ and $H$ share two edges incident to
  a common vertex, a coloured diamond (a 4-cycle with alternating colours) cannot reuse that vertex
  twice, so the unique-coloured-diamond condition alone does not prevent entries equal to $2$: on
  `Fin 4`, the $P_4$ paths `diamondCounterexampleG` ($1 - 0 - 3 - 2$) and
  `diamondCounterexampleH` ($0 - 3 - 2 - 1$) satisfy `SatisfiesDiamondCondition` (both in the
  simple-graph formulation and in $G \oplus H$ with disjoint-union edge set), whereas $A(G)A(H)$
  has $(0, 2)$-entry $2$, $(2, 0)$-entry $1$, and $(3, 3)$-entry $2$
  (`satisfiesDiamondCondition_and_not_isGraphicalPair_diamondCounterexample`). Adding the diagonal
  bound `∀ i, matrixProductAdj G g H h i i ≤ 1` yields the exact unconditional equivalence
  (`isGraphicalPair_iff_satisfiesDiamondCondition_and_diag_le_one`).
-/

public section

namespace Papers.arxiv_2312_08615

open Finset Function SimpleGraph
open scoped Matrix

/-! ### 1. Vertex Relabeling and Classical Adjacency Matrix -/

section RelabelAndClassicalAdjMatrix

variable {V I J : Type*}

/-- Transport a simple graph `G` along a bijection `g : V ≃ I` onto the label type `I`. -/
def relabel (G : SimpleGraph V) (g : V ≃ I) : SimpleGraph I := G.comap g.symm

/-- Definitional unfolding of `relabel`. -/
lemma relabel_def (G : SimpleGraph V) (g : V ≃ I) : relabel G g = G.comap g.symm := by rfl

/-- Adjacency in `relabel G g` pulls back along `g.symm`. -/
@[simp, grind =]
theorem relabel_adj (G : SimpleGraph V) (g : V ≃ I) (i j : I) :
    (relabel G g).Adj i j ↔ G.Adj (g.symm i) (g.symm j) := .rfl

/-- Applying `g` preserves and reflects adjacency into `relabel G g`. -/
theorem relabel_adj_apply (G : SimpleGraph V) (g : V ≃ I) (u v : V) :
    (relabel G g).Adj (g u) (g v) ↔ G.Adj u v := by simp

/-- Decidable adjacency on `G` transfers to `relabel G g`. -/
instance instDecidableRelRelabelAdj (G : SimpleGraph V) (g : V ≃ I) [DecidableRel G.Adj] :
    DecidableRel (relabel G g).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (G.Adj (g.symm i) (g.symm j)))

/-- Canonical graph isomorphism between `G` and `relabel G g`. -/
def relabelIso (G : SimpleGraph V) (g : V ≃ I) : G ≃g relabel G g where
  toEquiv := g
  map_rel_iff' := by simp

/-- Forward evaluation of `relabelIso`. -/
@[simp]
theorem relabelIso_apply (G : SimpleGraph V) (g : V ≃ I) (v : V) : relabelIso G g v = g v := by rfl

/-- Inverse evaluation of `relabelIso`. -/
@[simp]
theorem relabelIso_symm_apply (G : SimpleGraph V) (g : V ≃ I) (i : I) :
    (relabelIso G g).symm i = g.symm i := by rfl

/-- Relabeling by `Equiv.refl V` leaves `G` unchanged. -/
@[simp]
theorem relabel_refl (G : SimpleGraph V) : relabel G (Equiv.refl V) = G := by ext; simp

/-- Sequential relabelings compose via `Equiv.trans`. -/
theorem relabel_trans (G : SimpleGraph V) (g : V ≃ I) (e : I ≃ J) :
    relabel (relabel G g) e = relabel G (g.trans e) := by ext; simp

/-- Vertex degree in `relabel G g` at `i` equals `G.degree (g.symm i)`. -/
theorem degree_relabel [Fintype V] [Fintype I] (G : SimpleGraph V) (g : V ≃ I)
    [DecidableRel G.Adj] (i : I) : (relabel G g).degree i = G.degree (g.symm i) :=
  ((relabelIso G g).symm.degree_eq i).symm

/-- Regularity of degree `d` is preserved under vertex relabeling. -/
theorem isRegularOfDegree_relabel [Fintype V] [Fintype I] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hG : G.IsRegularOfDegree d) (g : V ≃ I) :
    (relabel G g).IsRegularOfDegree d :=
  fun i ↦ (degree_relabel G g i).trans (hG (g.symm i))

/-- Classical `{0, 1}`-valued adjacency matrix of `G` over `R` without `DecidableRel`
binders. -/
noncomputable def classicalAdjMatrix (R : Type*) [Zero R] [One R] (G : SimpleGraph V) :
    Matrix V V R :=
  @SimpleGraph.adjMatrix R V G (Classical.decRel G.Adj) _ _

/-- Definitional unfolding of `classicalAdjMatrix`. -/
lemma classicalAdjMatrix_def (R : Type*) [Zero R] [One R] (G : SimpleGraph V) :
    classicalAdjMatrix R G = @SimpleGraph.adjMatrix R V G (Classical.decRel G.Adj) _ _ := by rfl

/-- When `G.Adj` is decidable, `classicalAdjMatrix R G` agrees with `G.adjMatrix R`. -/
@[simp]
theorem classicalAdjMatrix_eq_adjMatrix (R : Type*) [Zero R] [One R] (G : SimpleGraph V)
    [DecidableRel G.Adj] : classicalAdjMatrix R G = G.adjMatrix R := by
  rw [classicalAdjMatrix_def]; congr

/-- Entrywise `ite` formula for `classicalAdjMatrix`. -/
theorem classicalAdjMatrix_apply (R : Type*) [Zero R] [One R] (G : SimpleGraph V) (i j : V) :
    classicalAdjMatrix R G i j = @ite R (G.Adj i j) (Classical.decRel G.Adj i j) 1 0 := by
  rw [classicalAdjMatrix_def]
  exact @SimpleGraph.adjMatrix_apply R V G (Classical.decRel G.Adj) i j _ _

/-- Adjacent vertices have entry `1` in `classicalAdjMatrix R G`. -/
@[simp]
theorem classicalAdjMatrix_apply_of_adj (R : Type*) [Zero R] [One R] {G : SimpleGraph V}
    {i j : V} (h : G.Adj i j) : classicalAdjMatrix R G i j = 1 := by
  simp [classicalAdjMatrix_apply, h]

/-- Non-adjacent vertices have entry `0` in `classicalAdjMatrix R G`. -/
@[simp]
theorem classicalAdjMatrix_apply_of_not_adj (R : Type*) [Zero R] [One R] {G : SimpleGraph V}
    {i j : V} (h : ¬ G.Adj i j) : classicalAdjMatrix R G i j = 0 := by
  simp [classicalAdjMatrix_apply, h]

/-- Every diagonal entry of `classicalAdjMatrix R G` is `0`. -/
theorem classicalAdjMatrix_apply_self (R : Type*) [Zero R] [One R] (G : SimpleGraph V) (i : V) :
    classicalAdjMatrix R G i i = 0 :=
  classicalAdjMatrix_apply_of_not_adj R (G.loopless.irrefl i)

/-- The diagonal of `classicalAdjMatrix R G` vanishes identically. -/
@[simp]
theorem classicalAdjMatrix_diag (R : Type*) [Zero R] [One R] (G : SimpleGraph V) :
    (classicalAdjMatrix R G).diag = 0 := by
  ext i; exact classicalAdjMatrix_apply_self R G i

/-- Transposing `classicalAdjMatrix R G` leaves it unchanged. -/
@[simp]
theorem transpose_classicalAdjMatrix (R : Type*) [Zero R] [One R] (G : SimpleGraph V) :
    (classicalAdjMatrix R G)ᵀ = classicalAdjMatrix R G := by classical simp

/-- `classicalAdjMatrix R G` is symmetric. -/
theorem isSymm_classicalAdjMatrix (R : Type*) [Zero R] [One R] (G : SimpleGraph V) :
    (classicalAdjMatrix R G).IsSymm :=
  transpose_classicalAdjMatrix R G

/-- Every entry of `classicalAdjMatrix R G` is `0` or `1`. -/
theorem isZeroOneMatrix_classicalAdjMatrix (R : Type*) [Zero R] [One R] (G : SimpleGraph V) :
    AssociationScheme.IsZeroOneMatrix (classicalAdjMatrix R G) := by
  rw [AssociationScheme.isZeroOneMatrix_iff]
  intro i j
  by_cases h : G.Adj i j
  · exact .inr (classicalAdjMatrix_apply_of_adj R h)
  · exact .inl (classicalAdjMatrix_apply_of_not_adj R h)

/-- `classicalAdjMatrix R G` satisfies `Matrix.IsAdjMatrix`. -/
theorem isAdjMatrix_classicalAdjMatrix (R : Type*) [Zero R] [One R] (G : SimpleGraph V) :
    (classicalAdjMatrix R G).IsAdjMatrix := by classical simp

/-- Relabeling `G` by `g : V ≃ I` reindexes its classical adjacency matrix by `g`. -/
theorem classicalAdjMatrix_relabel (R : Type*) [Zero R] [One R] (G : SimpleGraph V) (g : V ≃ I) :
    classicalAdjMatrix R (relabel G g) = (classicalAdjMatrix R G).reindex g g := by
  ext i j; by_cases h : G.Adj (g.symm i) (g.symm j) <;> simp [h]

end RelabelAndClassicalAdjMatrix

/-! ### 2. Matrix Product of Labeled Graphs and Sensitivity to Labelings -/

section MatrixProductAndLabelingExample

variable {V W I J : Type*}

/-- The `ℕ`-valued matrix product `A(G_g) A(H_h)` of two labeled simple graphs sharing index
`I`. -/
noncomputable def matrixProductAdj [Fintype I] (G : SimpleGraph V) (g : V ≃ I)
    (H : SimpleGraph W) (h : W ≃ I) : Matrix I I ℕ :=
  classicalAdjMatrix ℕ (relabel G g) * classicalAdjMatrix ℕ (relabel H h)

/-- Definitional unfolding of `matrixProductAdj`. -/
lemma matrixProductAdj_def [Fintype I] (G : SimpleGraph V) (g : V ≃ I)
    (H : SimpleGraph W) (h : W ≃ I) :
    matrixProductAdj G g H h =
      classicalAdjMatrix ℕ (relabel G g) * classicalAdjMatrix ℕ (relabel H h) := by rfl

/-- Entrywise sum formula for `matrixProductAdj`. -/
theorem matrixProductAdj_apply [Fintype I] (G : SimpleGraph V) (g : V ≃ I)
    (H : SimpleGraph W) (h : W ≃ I) (i j : I) :
    matrixProductAdj G g H h i j =
      ∑ k : I, classicalAdjMatrix ℕ (relabel G g) i k *
        classicalAdjMatrix ℕ (relabel H h) k j := by
  rw [matrixProductAdj_def]; exact Matrix.mul_apply ..

/-- Entry `(i, j)` of `matrixProductAdj G g H h` counts `(G, H)`-midpoints `k : I`. -/
theorem matrixProductAdj_apply_eq_card_filter [Fintype I] (G : SimpleGraph V) (g : V ≃ I)
    (H : SimpleGraph W) (h : W ≃ I) [DecidableRel G.Adj] [DecidableRel H.Adj] (i j : I) :
    matrixProductAdj G g H h i j =
      #(Finset.univ.filter fun k : I ↦ (relabel G g).Adj i k ∧ (relabel H h).Adj k j) := by
  rw [matrixProductAdj_apply]
  have hterm : ∀ k : I, classicalAdjMatrix ℕ (relabel G g) i k *
      classicalAdjMatrix ℕ (relabel H h) k j =
      if (relabel G g).Adj i k ∧ (relabel H h).Adj k j then 1 else 0 := fun k ↦ by
    by_cases hG : G.Adj (g.symm i) (g.symm k) <;>
      by_cases hH : H.Adj (h.symm k) (h.symm j) <;> simp [hG, hH]
  simp_rw [hterm]; simp

/-- `Set.ncard` evaluation of `matrixProductAdj G g H h i j` without decidability assumptions. -/
theorem matrixProductAdj_apply_eq_ncard [Fintype I] (G : SimpleGraph V) (g : V ≃ I)
    (H : SimpleGraph W) (h : W ≃ I) (i j : I) :
    matrixProductAdj G g H h i j =
      {k : I | (relabel G g).Adj i k ∧ (relabel H h).Adj k j}.ncard := by
  classical
  rw [matrixProductAdj_apply_eq_card_filter, ← Set.ncard_coe_finset]
  congr 1; ext; simp

/-- Composing both labelings with `e : I ≃ J` reindexes `matrixProductAdj` by `e`. -/
theorem matrixProductAdj_relabel_trans [Fintype I] [Fintype J] (G : SimpleGraph V) (g : V ≃ I)
    (H : SimpleGraph W) (h : W ≃ I) (e : I ≃ J) :
    matrixProductAdj G (g.trans e) H (h.trans e) = (matrixProductAdj G g H h).reindex e e := by
  ext j₁ j₂
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, matrixProductAdj_apply, matrixProductAdj_apply,
    ← relabel_trans, ← relabel_trans,
    classicalAdjMatrix_relabel ℕ (relabel G g) e,
    classicalAdjMatrix_relabel ℕ (relabel H h) e]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm fun k ↦
    classicalAdjMatrix ℕ (relabel G g) (e.symm j₁) k *
      classicalAdjMatrix ℕ (relabel H h) k (e.symm j₂)

/-- Transposing `matrixProductAdj G g H h` swaps the two labeled factor graphs. -/
@[simp]
theorem transpose_matrixProductAdj [Fintype I] (G : SimpleGraph V) (g : V ≃ I)
    (H : SimpleGraph W) (h : W ≃ I) :
    (matrixProductAdj G g H h)ᵀ = matrixProductAdj H h G g := by
  rw [matrixProductAdj_def, matrixProductAdj_def, Matrix.transpose_mul,
    transpose_classicalAdjMatrix, transpose_classicalAdjMatrix]

/-- Unweighted support digraph of `G {}_g ·_h H`, with arc `i → j` iff product entry is
positive. -/
def matrixProductDigraph [Fintype I] (G : SimpleGraph V) (g : V ≃ I)
    (H : SimpleGraph W) (h : W ≃ I) : Digraph I where
  Adj i j := 0 < matrixProductAdj G g H h i j

/-- Definitional unfolding of `matrixProductDigraph`. -/
lemma matrixProductDigraph_def [Fintype I] (G : SimpleGraph V) (g : V ≃ I)
    (H : SimpleGraph W) (h : W ≃ I) :
    matrixProductDigraph G g H h = ⟨fun i j ↦ 0 < matrixProductAdj G g H h i j⟩ := by rfl

/-- Arc characterization of `matrixProductDigraph`. -/
@[simp, grind =]
theorem matrixProductDigraph_adj [Fintype I] (G : SimpleGraph V) (g : V ≃ I)
    (H : SimpleGraph W) (h : W ≃ I) (i j : I) :
    (matrixProductDigraph G g H h).Adj i j ↔ 0 < matrixProductAdj G g H h i j := .rfl

/-- `(matrixProductDigraph G g H h).Adj i j` holds iff some `k : I` forms a `(G, H)`-walk. -/
theorem matrixProductDigraph_adj_iff_exists [Fintype I] (G : SimpleGraph V) (g : V ≃ I)
    (H : SimpleGraph W) (h : W ≃ I) (i j : I) :
    (matrixProductDigraph G g H h).Adj i j ↔
      ∃ k : I, (relabel G g).Adj i k ∧ (relabel H h).Adj k j := by
  classical
  rw [matrixProductDigraph_adj, matrixProductAdj_apply_eq_card_filter, Finset.card_pos]
  simp [Finset.Nonempty]

/-- Disjoint union of two triangles `{0, 1, 2}` and `{3, 4, 5}` on `Fin 6`. -/
def exampleTwoTriangles : SimpleGraph (Fin 6) where
  Adj i j := i ≠ j ∧ i.val / 3 = j.val / 3
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

/-- Adjacency characterization for `exampleTwoTriangles`. -/
@[simp, grind =]
theorem exampleTwoTriangles_adj (i j : Fin 6) :
    exampleTwoTriangles.Adj i j ↔ i ≠ j ∧ i.val / 3 = j.val / 3 := .rfl

/-- Decidable adjacency on `exampleTwoTriangles`. -/
instance instDecidableRelExampleTwoTrianglesAdj : DecidableRel exampleTwoTriangles.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ i.val / 3 = j.val / 3))

/-- Perfect matching `{0, 3}`, `{1, 4}`, `{2, 5}` of three edges on `Fin 6`. -/
def exampleThreeMatching : SimpleGraph (Fin 6) where
  Adj i j := i.val + 3 = j.val ∨ j.val + 3 = i.val
  symm.symm _ _ h := h.symm
  loopless.irrefl _ h := by omega

/-- Adjacency characterization for `exampleThreeMatching`. -/
@[simp, grind =]
theorem exampleThreeMatching_adj (i j : Fin 6) :
    exampleThreeMatching.Adj i j ↔ i.val + 3 = j.val ∨ j.val + 3 = i.val := .rfl

/-- Decidable adjacency on `exampleThreeMatching`. -/
instance instDecidableRelExampleThreeMatchingAdj : DecidableRel exampleThreeMatching.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i.val + 3 = j.val ∨ j.val + 3 = i.val))

/-- Relabeling permutation `0 ↦ 0, 1 ↦ 2, 2 ↦ 4, 3 ↦ 3, 4 ↦ 1, 5 ↦ 5` on `Fin 6`. -/
def exampleRelabelG : Equiv.Perm (Fin 6) where
  toFun := ![0, 2, 4, 3, 1, 5]
  invFun := ![0, 4, 1, 3, 2, 5]
  left_inv := by decide
  right_inv := by decide

/-- Forward evaluation of `exampleRelabelG`. -/
@[simp]
theorem exampleRelabelG_apply (i : Fin 6) :
    exampleRelabelG i = (![0, 2, 4, 3, 1, 5] : Fin 6 → Fin 6) i := by rfl

/-- Inverse evaluation of `exampleRelabelG`. -/
@[simp]
theorem exampleRelabelG_symm_apply (i : Fin 6) :
    exampleRelabelG.symm i = (![0, 4, 1, 3, 2, 5] : Fin 6 → Fin 6) i := by rfl

/-- Relabeling permutation `0 ↦ 0, 1 ↦ 1, 2 ↦ 2, 3 ↦ 3, 4 ↦ 5, 5 ↦ 4` on `Fin 6`. -/
def exampleRelabelH : Equiv.Perm (Fin 6) where
  toFun := ![0, 1, 2, 3, 5, 4]
  invFun := ![0, 1, 2, 3, 5, 4]
  left_inv := by decide
  right_inv := by decide

/-- Forward evaluation of `exampleRelabelH`. -/
@[simp]
theorem exampleRelabelH_apply (i : Fin 6) :
    exampleRelabelH i = (![0, 1, 2, 3, 5, 4] : Fin 6 → Fin 6) i := by rfl

/-- Inverse evaluation of `exampleRelabelH`. -/
@[simp]
theorem exampleRelabelH_symm_apply (i : Fin 6) :
    exampleRelabelH.symm i = (![0, 1, 2, 3, 5, 4] : Fin 6 → Fin 6) i := by rfl

/-- Under the identity labelings, `exampleTwoTriangles` and `exampleThreeMatching` have a
symmetric matrix product. -/
theorem isSymm_matrixProductAdj_example_refl :
    (matrixProductAdj exampleTwoTriangles (Equiv.refl (Fin 6))
      exampleThreeMatching (Equiv.refl (Fin 6))).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, matrixProductAdj_apply_eq_card_filter]
  revert i j; decide

/-- Under `exampleRelabelG` and `exampleRelabelH`, the matrix product is not symmetric. -/
theorem not_isSymm_matrixProductAdj_example_relabel :
    ¬ (matrixProductAdj exampleTwoTriangles exampleRelabelG
        exampleThreeMatching exampleRelabelH).IsSymm := by
  intro hsymm
  have h02 : matrixProductAdj exampleTwoTriangles exampleRelabelG
      exampleThreeMatching exampleRelabelH 0 2 = 1 := by
    rw [matrixProductAdj_apply_eq_card_filter]; decide
  have h20 : matrixProductAdj exampleTwoTriangles exampleRelabelG
      exampleThreeMatching exampleRelabelH 2 0 = 0 := by
    rw [matrixProductAdj_apply_eq_card_filter]; decide
  have heq := hsymm.apply 0 2
  omega

/-- Altering the vertex labelings yields distinct matrix products. -/
theorem matrixProductAdj_example_ne :
    matrixProductAdj exampleTwoTriangles (Equiv.refl (Fin 6))
      exampleThreeMatching (Equiv.refl (Fin 6)) ≠
    matrixProductAdj exampleTwoTriangles exampleRelabelG
      exampleThreeMatching exampleRelabelH :=
  fun heq ↦
    not_isSymm_matrixProductAdj_example_relabel (heq ▸ isSymm_matrixProductAdj_example_refl)

/-- Altering the vertex labelings yields distinct support digraphs. -/
theorem matrixProductDigraph_example_ne :
    matrixProductDigraph exampleTwoTriangles (Equiv.refl (Fin 6))
      exampleThreeMatching (Equiv.refl (Fin 6)) ≠
    matrixProductDigraph exampleTwoTriangles exampleRelabelG
      exampleThreeMatching exampleRelabelH := by
  intro heq
  have hiff := congrArg (fun D : Digraph (Fin 6) ↦ D.Adj 0 2) heq
  simp only [matrixProductDigraph_adj, matrixProductAdj_apply_eq_card_filter] at hiff
  revert hiff; decide

end MatrixProductAndLabelingExample

/-! ### 3. Graphical Pairs, Graphical Matrix Product & Simultaneous Diagonalization -/

section GraphicalPairsAndSimultaneousDiag

variable {V W I J : Type*}

/-- A pair `((G, g), (H, h))` is *graphical* if `matrixProductAdj G g H h` is symmetric and
`{0, 1}`-valued. -/
def IsGraphicalPair [Fintype I] (G : SimpleGraph V) (g : V ≃ I)
    (H : SimpleGraph W) (h : W ≃ I) : Prop :=
  (matrixProductAdj G g H h).IsSymm ∧ AssociationScheme.IsZeroOneMatrix (matrixProductAdj G g H h)

/-- Definitional unfolding of `IsGraphicalPair`. -/
lemma isGraphicalPair_def [Fintype I] (G : SimpleGraph V) (g : V ≃ I)
    (H : SimpleGraph W) (h : W ≃ I) :
    IsGraphicalPair G g H h =
      ((matrixProductAdj G g H h).IsSymm ∧
        AssociationScheme.IsZeroOneMatrix (matrixProductAdj G g H h)) := by rfl

/-- Characterization of `IsGraphicalPair`. -/
@[simp, grind =]
theorem isGraphicalPair_iff [Fintype I] {G : SimpleGraph V} {g : V ≃ I}
    {H : SimpleGraph W} {h : W ≃ I} :
    IsGraphicalPair G g H h ↔
      (matrixProductAdj G g H h).IsSymm ∧
        AssociationScheme.IsZeroOneMatrix (matrixProductAdj G g H h) := .rfl

/-- Symmetry of `matrixProductAdj G g H h` for a graphical pair. -/
theorem IsGraphicalPair.isSymm [Fintype I] {G : SimpleGraph V} {g : V ≃ I}
    {H : SimpleGraph W} {h : W ≃ I} (hpair : IsGraphicalPair G g H h) :
    (matrixProductAdj G g H h).IsSymm := hpair.1

/-- `{0, 1}`-valuedness of `matrixProductAdj G g H h` for a graphical pair. -/
theorem IsGraphicalPair.isZeroOneMatrix [Fintype I] {G : SimpleGraph V} {g : V ≃ I}
    {H : SimpleGraph W} {h : W ≃ I} (hpair : IsGraphicalPair G g H h) :
    AssociationScheme.IsZeroOneMatrix (matrixProductAdj G g H h) := hpair.2

/-- Every entry of `matrixProductAdj G g H h` for a graphical pair is at most `1`. -/
theorem IsGraphicalPair.matrixProductAdj_le_one [Fintype I] {G : SimpleGraph V} {g : V ≃ I}
    {H : SimpleGraph W} {h : W ≃ I} (hpair : IsGraphicalPair G g H h) (i j : I) :
    matrixProductAdj G g H h i j ≤ 1 := by
  rcases AssociationScheme.isZeroOneMatrix_iff.mp hpair.2 i j with h0 | h1 <;> omega

/-- Reindexing both labelings by `e : I ≃ J` preserves `IsGraphicalPair`. -/
theorem isGraphicalPair_relabel_trans [Fintype I] [Fintype J] (G : SimpleGraph V) (g : V ≃ I)
    (H : SimpleGraph W) (h : W ≃ I) (e : I ≃ J) :
    IsGraphicalPair G (g.trans e) H (h.trans e) ↔ IsGraphicalPair G g H h := by
  simp only [isGraphicalPair_iff, matrixProductAdj_relabel_trans,
    AssociationScheme.isZeroOneMatrix_iff]
  refine and_congr ?_ ⟨fun hzo i j ↦ ?_, fun hzo i j ↦ hzo (e.symm i) (e.symm j)⟩
  · refine ⟨fun hsymm ↦ ?_, fun hsymm ↦ hsymm.submatrix e.symm⟩
    ext i j; simpa using hsymm.apply (e i) (e j)
  · simpa using hzo (e i) (e j)

/-- Digraph of unit-weight arcs of `matrixProductAdj G g H h`, retaining diagonal self-loops. -/
def graphicalProductDigraph [Fintype I] (G : SimpleGraph V) (g : V ≃ I)
    (H : SimpleGraph W) (h : W ≃ I) : Digraph I where
  Adj i j := matrixProductAdj G g H h i j = 1

/-- Definitional unfolding of `graphicalProductDigraph`. -/
lemma graphicalProductDigraph_def [Fintype I] (G : SimpleGraph V) (g : V ≃ I)
    (H : SimpleGraph W) (h : W ≃ I) :
    graphicalProductDigraph G g H h = ⟨fun i j ↦ matrixProductAdj G g H h i j = 1⟩ := by rfl

/-- Arc characterization for `graphicalProductDigraph`. -/
@[simp, grind =]
theorem graphicalProductDigraph_adj [Fintype I] (G : SimpleGraph V) (g : V ≃ I)
    (H : SimpleGraph W) (h : W ≃ I) (i j : I) :
    (graphicalProductDigraph G g H h).Adj i j ↔ matrixProductAdj G g H h i j = 1 := .rfl

/-- For a graphical pair, `graphicalProductDigraph` coincides with `matrixProductDigraph`. -/
theorem IsGraphicalPair.graphicalProductDigraph_eq_matrixProductDigraph [Fintype I]
    {G : SimpleGraph V} {g : V ≃ I} {H : SimpleGraph W} {h : W ≃ I}
    (hpair : IsGraphicalPair G g H h) :
    graphicalProductDigraph G g H h = matrixProductDigraph G g H h := by
  ext i j
  simp only [graphicalProductDigraph_adj, matrixProductDigraph_adj]
  rcases AssociationScheme.isZeroOneMatrix_iff.mp hpair.2 i j with h0 | h1 <;> omega

/-- For a graphical pair, `graphicalProductDigraph G g H h` is loopless iff every diagonal entry
of `matrixProductAdj G g H h` vanishes. -/
theorem IsGraphicalPair.graphicalProductDigraph_isLoopless_iff_diag_eq_zero [Fintype I]
    {G : SimpleGraph V} {g : V ≃ I} {H : SimpleGraph W} {h : W ≃ I}
    (hpair : IsGraphicalPair G g H h) :
    (graphicalProductDigraph G g H h).IsLoopless ↔ ∀ i : I, matrixProductAdj G g H h i i = 0 := by
  rw [Digraph.isLoopless_iff]
  refine forall_congr' fun i ↦ ?_
  rw [graphicalProductDigraph_adj]
  rcases AssociationScheme.isZeroOneMatrix_iff.mp hpair.2 i i with h0 | h1 <;> omega

/-- Underlying loopless simple graph `G {}_g *_h H` of the graphical matrix product. -/
def graphicalMatrixProduct [Fintype I] (G : SimpleGraph V) (g : V ≃ I)
    (H : SimpleGraph W) (h : W ≃ I) : SimpleGraph I :=
  SimpleGraph.fromRel fun i j ↦ matrixProductAdj G g H h i j = 1

/-- Definitional unfolding of `graphicalMatrixProduct`. -/
lemma graphicalMatrixProduct_def [Fintype I] (G : SimpleGraph V) (g : V ≃ I)
    (H : SimpleGraph W) (h : W ≃ I) :
    graphicalMatrixProduct G g H h =
      SimpleGraph.fromRel (fun i j ↦ matrixProductAdj G g H h i j = 1) := by rfl

/-- Unconditional adjacency characterization for `graphicalMatrixProduct`. -/
@[simp, grind =]
theorem graphicalMatrixProduct_adj [Fintype I] (G : SimpleGraph V) (g : V ≃ I)
    (H : SimpleGraph W) (h : W ≃ I) (i j : I) :
    (graphicalMatrixProduct G g H h).Adj i j ↔
      i ≠ j ∧ (matrixProductAdj G g H h i j = 1 ∨ matrixProductAdj G g H h j i = 1) := .rfl

/-- Classical decidability of adjacency in `graphicalMatrixProduct G g H h`. -/
noncomputable instance instDecidableRelGraphicalMatrixProductAdj [Fintype I] [DecidableEq I]
    (G : SimpleGraph V) (g : V ≃ I) (H : SimpleGraph W) (h : W ≃ I) :
    DecidableRel (graphicalMatrixProduct G g H h).Adj :=
  fun i j ↦ inferInstanceAs (Decidable
    (i ≠ j ∧ (matrixProductAdj G g H h i j = 1 ∨ matrixProductAdj G g H h j i = 1)))

/-- Off-diagonal adjacency in `graphicalMatrixProduct G g H h` for a graphical pair. -/
theorem IsGraphicalPair.graphicalMatrixProduct_adj_of_ne [Fintype I] {G : SimpleGraph V}
    {g : V ≃ I} {H : SimpleGraph W} {h : W ≃ I} (hpair : IsGraphicalPair G g H h)
    {i j : I} (hne : i ≠ j) :
    (graphicalMatrixProduct G g H h).Adj i j ↔ matrixProductAdj G g H h i j = 1 := by
  rw [graphicalMatrixProduct_adj, hpair.isSymm.apply i j, or_self, and_iff_right hne]

/-- Full adjacency characterization of `graphicalMatrixProduct G g H h` for a loopless graphical
pair. -/
theorem IsGraphicalPair.graphicalMatrixProduct_adj_iff [Fintype I] {G : SimpleGraph V}
    {g : V ≃ I} {H : SimpleGraph W} {h : W ≃ I} (hpair : IsGraphicalPair G g H h)
    (hloop : (graphicalProductDigraph G g H h).IsLoopless) (i j : I) :
    (graphicalMatrixProduct G g H h).Adj i j ↔ matrixProductAdj G g H h i j = 1 := by
  by_cases hne : i = j
  · subst hne
    have h0 := (hpair.graphicalProductDigraph_isLoopless_iff_diag_eq_zero.mp hloop) i
    simp [h0]
  · exact hpair.graphicalMatrixProduct_adj_of_ne hne

/-- When a graphical pair is loopless, `classicalAdjMatrix ℕ (graphicalMatrixProduct G g H h)`
equals `matrixProductAdj G g H h`. -/
theorem IsGraphicalPair.classicalAdjMatrix_graphicalMatrixProduct [Fintype I] {G : SimpleGraph V}
    {g : V ≃ I} {H : SimpleGraph W} {h : W ≃ I} (hpair : IsGraphicalPair G g H h)
    (hloop : (graphicalProductDigraph G g H h).IsLoopless) :
    classicalAdjMatrix ℕ (graphicalMatrixProduct G g H h) = matrixProductAdj G g H h := by
  ext i j
  by_cases hadj : (graphicalMatrixProduct G g H h).Adj i j
  · rw [classicalAdjMatrix_apply_of_adj ℕ hadj,
      (hpair.graphicalMatrixProduct_adj_iff hloop i j).mp hadj]
  · rw [classicalAdjMatrix_apply_of_not_adj ℕ hadj]
    have hne1 : matrixProductAdj G g H h i j ≠ 1 :=
      mt (hpair.graphicalMatrixProduct_adj_iff hloop i j).mpr hadj
    exact ((AssociationScheme.isZeroOneMatrix_iff.mp hpair.2 i j).resolve_right hne1).symm

/-- `SimpleGraph.adjMatrix` version of `classicalAdjMatrix_graphicalMatrixProduct`. -/
theorem IsGraphicalPair.adjMatrix_graphicalMatrixProduct [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} {g : V ≃ I} {H : SimpleGraph W} {h : W ≃ I}
    (hpair : IsGraphicalPair G g H h) (hloop : (graphicalProductDigraph G g H h).IsLoopless) :
    (graphicalMatrixProduct G g H h).adjMatrix ℕ = matrixProductAdj G g H h := by
  rw [← classicalAdjMatrix_eq_adjMatrix, hpair.classicalAdjMatrix_graphicalMatrixProduct hloop]

/-- Symmetry of `matrixProductAdj G g H h` implies commutativity of the matrix product. -/
theorem matrixProductAdj_comm_of_isSymm [Fintype I] {G : SimpleGraph V} {g : V ≃ I}
    {H : SimpleGraph W} {h : W ≃ I} (hsymm : (matrixProductAdj G g H h).IsSymm) :
    matrixProductAdj G g H h = matrixProductAdj H h G g :=
  hsymm.eq.symm.trans (transpose_matrixProductAdj G g H h)

/-- `IsGraphicalPair` is symmetric in `(G, g)` and `(H, h)`. -/
theorem IsGraphicalPair.symm [Fintype I] {G : SimpleGraph V} {g : V ≃ I}
    {H : SimpleGraph W} {h : W ≃ I} (hpair : IsGraphicalPair G g H h) :
    IsGraphicalPair H h G g := by
  rw [isGraphicalPair_iff, ← matrixProductAdj_comm_of_isSymm hpair.1]; exact hpair

/-- Symmetric equivalence for `IsGraphicalPair`. -/
theorem isGraphicalPair_comm [Fintype I] (G : SimpleGraph V) (g : V ≃ I)
    (H : SimpleGraph W) (h : W ≃ I) :
    IsGraphicalPair G g H h ↔ IsGraphicalPair H h G g :=
  ⟨IsGraphicalPair.symm, IsGraphicalPair.symm⟩

/-- For any graphical pair, `matrixProductAdj G g H h = matrixProductAdj H h G g`. -/
theorem matrixProductAdj_comm_of_isGraphicalPair [Fintype I] {G : SimpleGraph V} {g : V ≃ I}
    {H : SimpleGraph W} {h : W ≃ I} (hpair : IsGraphicalPair G g H h) :
    matrixProductAdj G g H h = matrixProductAdj H h G g :=
  matrixProductAdj_comm_of_isSymm hpair.1

/-- For any graphical pair, `graphicalProductDigraph` is commutative. -/
theorem graphicalProductDigraph_comm [Fintype I] {G : SimpleGraph V} {g : V ≃ I}
    {H : SimpleGraph W} {h : W ≃ I} (hpair : IsGraphicalPair G g H h) :
    graphicalProductDigraph G g H h = graphicalProductDigraph H h G g := by
  ext i j; simp [matrixProductAdj_comm_of_isGraphicalPair hpair]

/-- `graphicalMatrixProduct` is symmetric in its two labeled factors. -/
theorem graphicalMatrixProduct_comm [Fintype I] (G : SimpleGraph V) (g : V ≃ I)
    (H : SimpleGraph W) (h : W ≃ I) :
    graphicalMatrixProduct G g H h = graphicalMatrixProduct H h G g := by
  ext i j
  have h1 : matrixProductAdj H h G g i j = matrixProductAdj G g H h j i := by
    rw [← transpose_matrixProductAdj]; rfl
  have h2 : matrixProductAdj H h G g j i = matrixProductAdj G g H h i j := by
    rw [← transpose_matrixProductAdj]; rfl
  simp only [graphicalMatrixProduct_adj, h1, h2, or_comm]

/-- For a graphical pair, the real adjacency matrices of `relabel G g` and `relabel H h`
commute. -/
theorem IsGraphicalPair.classicalAdjMatrix_real_mul_comm [Fintype I] {G : SimpleGraph V}
    {g : V ≃ I} {H : SimpleGraph W} {h : W ≃ I} (hpair : IsGraphicalPair G g H h) :
    classicalAdjMatrix ℝ (relabel G g) * classicalAdjMatrix ℝ (relabel H h) =
      classicalAdjMatrix ℝ (relabel H h) * classicalAdjMatrix ℝ (relabel G g) := by
  have hcast : ∀ K : SimpleGraph I,
      classicalAdjMatrix ℝ K = (classicalAdjMatrix ℕ K).map (Nat.castRingHom ℝ) := fun K ↦ by
    ext i j; by_cases hadj : K.Adj i j <;> simp [hadj]
  rw [hcast (relabel G g), hcast (relabel H h), ← Matrix.map_mul, ← Matrix.map_mul]
  exact congrArg (Matrix.map · (Nat.castRingHom ℝ)) (matrixProductAdj_comm_of_isGraphicalPair hpair)

/-- Commuting real symmetric matrices on `I` are simultaneously orthogonally diagonalizable. -/
private theorem exists_orthogonal_simultaneous_diag_of_comm [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (hAB : A * B = B * A) :
    ∃ (U : Matrix.orthogonalGroup I ℝ) (d₁ d₂ : I → ℝ),
      (U : Matrix I I ℝ)ᵀ * A * (U : Matrix I I ℝ) = Matrix.diagonal d₁ ∧
      (U : Matrix I I ℝ)ᵀ * B * (U : Matrix I I ℝ) = Matrix.diagonal d₂ := by
  classical
  let E := EuclideanSpace ℝ I
  let TA : E →ₗ[ℝ] E := Matrix.toEuclideanLin A
  let TB : E →ₗ[ℝ] E := Matrix.toEuclideanLin B
  have hAherm : A.IsHermitian := by simp [Matrix.IsHermitian, hA.eq]
  have hBherm : B.IsHermitian := by simp [Matrix.IsHermitian, hB.eq]
  have hTA : TA.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hAherm
  have hTB : TB.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hBherm
  have hComm : Commute TA TB := by
    ext x i; change (A *ᵥ (B *ᵥ x.ofLp)) i = (B *ᵥ (A *ᵥ x.ofLp)) i
    rw [Matrix.mulVec_mulVec, hAB, ← Matrix.mulVec_mulVec]
  let W : Module.End.Eigenvalues TA → Submodule ℝ E := fun μ ↦ Module.End.eigenspace TA μ
  have hinv : ∀ μ : Module.End.Eigenvalues TA, ∀ x ∈ W μ, TB x ∈ W μ := fun μ x hx ↦ by
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    calc TA (TB x) = (TA * TB) x := rfl
      _ = (TB * TA) x := by rw [hComm.eq]
      _ = TB (TA x) := rfl
      _ = (μ : ℝ) • TB x := by rw [hx, map_smul]
  have hTB_sub : ∀ μ : Module.End.Eigenvalues TA, (TB.restrict (hinv μ)).IsSymmetric :=
    fun μ ↦ hTB.restrict_invariant (hinv μ)
  let b_sub : ∀ μ : Module.End.Eigenvalues TA,
      OrthonormalBasis (Fin (Module.finrank ℝ (W μ))) ℝ (W μ) :=
    fun μ ↦ (hTB_sub μ).eigenvectorBasis rfl
  let b₀ : OrthonormalBasis
      (Σ μ : Module.End.Eigenvalues TA, Fin (Module.finrank ℝ (W μ))) ℝ E :=
    hTA.direct_sum_isInternal.collectedOrthonormalBasis hTA.orthogonalFamily_eigenspaces' b_sub
  have hcard : Fintype.card (Σ μ : Module.End.Eigenvalues TA, Fin (Module.finrank ℝ (W μ))) =
      Fintype.card I := by
    rw [← Module.finrank_eq_card_basis b₀.toBasis, finrank_euclideanSpace]
  let e : (Σ μ : Module.End.Eigenvalues TA, Fin (Module.finrank ℝ (W μ))) ≃ I :=
    Fintype.equivOfCardEq hcard
  let b : OrthonormalBasis I ℝ E := b₀.reindex e
  let d₁ : I → ℝ := fun i ↦ ((e.symm i).1 : ℝ)
  let d₂ : I → ℝ := fun i ↦ (hTB_sub (e.symm i).1).eigenvalues rfl (e.symm i).2
  have hb₀_eq : ∀ p, b₀ p = (b_sub p.1 p.2 : E) := fun p ↦ by
    simp [b₀, DirectSum.IsInternal.collectedOrthonormalBasis]
  have hbA : ∀ j : I, A *ᵥ (b j).ofLp = d₁ j • (b j).ofLp := fun j ↦ by
    have hmem : b j ∈ W (e.symm j).1 := by
      rw [OrthonormalBasis.reindex_apply, hb₀_eq]; exact (b_sub (e.symm j).1 (e.symm j).2).2
    exact congrArg WithLp.ofLp (Module.End.mem_eigenspace_iff.mp hmem)
  have hbB : ∀ j : I, B *ᵥ (b j).ofLp = d₂ j • (b j).ofLp := fun j ↦ by
    have hval : TB (b_sub (e.symm j).1 (e.symm j).2 : E) =
        d₂ j • (b_sub (e.symm j).1 (e.symm j).2 : E) :=
      congrArg Subtype.val ((hTB_sub (e.symm j).1).apply_eigenvectorBasis rfl (e.symm j).2)
    have hbj : b j = (b_sub (e.symm j).1 (e.symm j).2 : E) := by
      rw [OrthonormalBasis.reindex_apply, hb₀_eq]
    rw [hbj] at *; exact congrArg WithLp.ofLp hval
  let Umat : Matrix I I ℝ := (EuclideanSpace.basisFun I ℝ).toBasis.toMatrix b.toBasis
  have hUmem : Umat ∈ Matrix.orthogonalGroup I ℝ :=
    (EuclideanSpace.basisFun I ℝ).toMatrix_orthonormalBasis_mem_orthogonal b
  have horth : Umatᵀ * Umat = 1 := by simpa [Matrix.star_eq_conjTranspose] using hUmem.1
  have hUcol : ∀ j : I, Umat *ᵥ Pi.single j 1 = (b j).ofLp := fun j ↦ by
    ext i; rw [Matrix.mulVec_single_one]; rfl
  have hUtr : ∀ j : I, Umatᵀ *ᵥ (b j).ofLp = Pi.single j 1 := fun j ↦ by
    rw [← hUcol j, Matrix.mulVec_mulVec, horth, Matrix.one_mulVec]
  have hdiag : ∀ (M : Matrix I I ℝ) (d : I → ℝ),
      (∀ j : I, M *ᵥ (b j).ofLp = d j • (b j).ofLp) →
      Umatᵀ * M * Umat = Matrix.diagonal d := fun M d hM ↦ by
    refine Matrix.ext_of_mulVec_single fun j ↦ ?_
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUcol j, hM j,
      Matrix.mulVec_smul, hUtr j, Matrix.diagonal_mulVec_single]
    ext i; simp [Pi.single_apply]
  exact ⟨⟨Umat, hUmem⟩, d₁, d₂, hdiag A d₁ hbA, hdiag B d₂ hbB⟩

/-- For any graphical pair `((G, g), (H, h))`, the real adjacency matrices of `relabel G g` and
`relabel H h` are simultaneously orthogonally diagonalizable. -/
theorem IsGraphicalPair.exists_orthogonal_simultaneous_diag [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} {g : V ≃ I} {H : SimpleGraph W} {h : W ≃ I}
    (hpair : IsGraphicalPair G g H h) :
    ∃ (U : Matrix.orthogonalGroup I ℝ) (d₁ d₂ : I → ℝ),
      (U : Matrix I I ℝ)ᵀ * classicalAdjMatrix ℝ (relabel G g) * (U : Matrix I I ℝ) =
        Matrix.diagonal d₁ ∧
      (U : Matrix I I ℝ)ᵀ * classicalAdjMatrix ℝ (relabel H h) * (U : Matrix I I ℝ) =
        Matrix.diagonal d₂ :=
  exists_orthogonal_simultaneous_diag_of_comm
    (isSymm_classicalAdjMatrix ℝ (relabel G g))
    (isSymm_classicalAdjMatrix ℝ (relabel H h))
    hpair.classicalAdjMatrix_real_mul_comm

end GraphicalPairsAndSimultaneousDiag

/-! ### 4. Coloured Diamonds, Diamond Condition, and Characterization of Graphical Pairs -/

section ColouredDiamondsAndLemmaThree

variable {V W I : Type*}

/-- Distinct vertices `u ≠ v` joined by a 2-path with one edge in `G'` and one edge in `H'`. -/
def HasAltTwoPath (G' H' : SimpleGraph I) (u v : I) : Prop :=
  u ≠ v ∧ ∃ w : I, (G'.Adj u w ∧ H'.Adj w v) ∨ (H'.Adj u w ∧ G'.Adj w v)

/-- Definitional unfolding of `HasAltTwoPath`. -/
lemma hasAltTwoPath_def (G' H' : SimpleGraph I) (u v : I) :
    HasAltTwoPath G' H' u v =
      (u ≠ v ∧ ∃ w : I, (G'.Adj u w ∧ H'.Adj w v) ∨ (H'.Adj u w ∧ G'.Adj w v)) := by rfl

/-- Characterization of `HasAltTwoPath`. -/
@[simp, grind =]
theorem hasAltTwoPath_iff {G' H' : SimpleGraph I} {u v : I} :
    HasAltTwoPath G' H' u v ↔
      u ≠ v ∧ ∃ w : I, (G'.Adj u w ∧ H'.Adj w v) ∨ (H'.Adj u w ∧ G'.Adj w v) := .rfl

/-- `HasAltTwoPath` is symmetric in the endpoints `u` and `v`. -/
theorem HasAltTwoPath.symm {G' H' : SimpleGraph I} {u v : I} (h : HasAltTwoPath G' H' u v) :
    HasAltTwoPath G' H' v u := by
  rcases h with ⟨hne, w, ⟨hG, hH⟩ | ⟨hH, hG⟩⟩
  · exact ⟨hne.symm, w, .inr ⟨hH.symm, hG.symm⟩⟩
  · exact ⟨hne.symm, w, .inl ⟨hG.symm, hH.symm⟩⟩

/-- `(u, w, v, z)` forms an alternately coloured 4-cycle (*coloured diamond*) between `u` and
`v`. -/
def IsColouredDiamondBetween (G' H' : SimpleGraph I) (u v w z : I) : Prop :=
  u ≠ v ∧ w ≠ z ∧ G'.Adj u w ∧ H'.Adj w v ∧ G'.Adj v z ∧ H'.Adj z u

/-- Definitional unfolding of `IsColouredDiamondBetween`. -/
lemma isColouredDiamondBetween_def (G' H' : SimpleGraph I) (u v w z : I) :
    IsColouredDiamondBetween G' H' u v w z =
      (u ≠ v ∧ w ≠ z ∧ G'.Adj u w ∧ H'.Adj w v ∧ G'.Adj v z ∧ H'.Adj z u) := by rfl

/-- Characterization of `IsColouredDiamondBetween`. -/
@[simp, grind =]
theorem isColouredDiamondBetween_iff {G' H' : SimpleGraph I} {u v w z : I} :
    IsColouredDiamondBetween G' H' u v w z ↔
      u ≠ v ∧ w ≠ z ∧ G'.Adj u w ∧ H'.Adj w v ∧ G'.Adj v z ∧ H'.Adj z u := .rfl

/-- `(G', H')` satisfies the *diamond condition* if every pair joined by an alternating 2-path lies
on a unique coloured diamond. -/
def SatisfiesDiamondCondition (G' H' : SimpleGraph I) : Prop :=
  ∀ u v : I, HasAltTwoPath G' H' u v → ∃! p : I × I, IsColouredDiamondBetween G' H' u v p.1 p.2

/-- Definitional unfolding of `SatisfiesDiamondCondition`. -/
lemma satisfiesDiamondCondition_def (G' H' : SimpleGraph I) :
    SatisfiesDiamondCondition G' H' =
      ∀ u v : I, HasAltTwoPath G' H' u v →
        ∃! p : I × I, IsColouredDiamondBetween G' H' u v p.1 p.2 := by rfl

/-- Characterization of `SatisfiesDiamondCondition`. -/
@[simp, grind =]
theorem satisfiesDiamondCondition_iff {G' H' : SimpleGraph I} :
    SatisfiesDiamondCondition G' H' ↔
      ∀ u v : I, HasAltTwoPath G' H' u v →
        ∃! p : I × I, IsColouredDiamondBetween G' H' u v p.1 p.2 := .rfl

/-- Step-2 pentagram 5-cycle on `Fin 5`, complementary to `cycleGraph 5` inside $K_5$. -/
def examplePentagram : SimpleGraph (Fin 5) where
  Adj u v := u - v = 2 ∨ v - u = 2
  symm.symm _ _ h := h.symm
  loopless.irrefl u h := by revert u h; decide

/-- Adjacency characterization for `examplePentagram`. -/
@[simp, grind =]
theorem examplePentagram_adj (u v : Fin 5) :
    examplePentagram.Adj u v ↔ u - v = 2 ∨ v - u = 2 := .rfl

/-- Decidable adjacency on `examplePentagram`. -/
instance instDecidableRelExamplePentagramAdj : DecidableRel examplePentagram.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u - v = 2 ∨ v - u = 2))

/-- `cycleGraph 5` and `examplePentagram` are edge-disjoint on `Fin 5`. -/
theorem disjoint_cycleGraph_five_examplePentagram :
    Disjoint (cycleGraph 5) examplePentagram := by
  rw [SimpleGraph.disjoint_left]; decide

/-- `cycleGraph 5` and `examplePentagram` partition the edges of $K_5$. -/
theorem cycleGraph_five_sup_examplePentagram : cycleGraph 5 ⊔ examplePentagram = ⊤ := by
  ext u v; revert u v; decide

/-- The decomposition of $K_5$ into `cycleGraph 5` and `examplePentagram` satisfies the diamond
condition. -/
theorem satisfiesDiamondCondition_cycleGraph_five_examplePentagram :
    SatisfiesDiamondCondition (cycleGraph 5) examplePentagram := by
  simp only [satisfiesDiamondCondition_iff, hasAltTwoPath_iff, isColouredDiamondBetween_iff,
    ExistsUnique]
  decide

/-- `matrixProductDigraph G g H h` is loopless iff `relabel G g` and `relabel H h` are
disjoint. -/
theorem matrixProductDigraph_isLoopless_iff_disjoint [Fintype I] (G : SimpleGraph V) (g : V ≃ I)
    (H : SimpleGraph W) (h : W ≃ I) :
    (matrixProductDigraph G g H h).IsLoopless ↔ Disjoint (relabel G g) (relabel H h) := by
  rw [Digraph.isLoopless_iff, SimpleGraph.disjoint_left]
  refine ⟨fun hloop i j hG hH ↦ hloop i ?_, fun hdisj i hloop ↦ ?_⟩
  · rw [matrixProductDigraph_adj_iff_exists]; exact ⟨j, hG, hH.symm⟩
  · obtain ⟨j, hG, hH⟩ := (matrixProductDigraph_adj_iff_exists G g H h i i).mp hloop
    exact hdisj i j hG hH.symm

/-- For a graphical pair, `graphicalProductDigraph G g H h` is loopless iff `relabel G g` and
`relabel H h` are edge-disjoint. -/
theorem graphicalProductDigraph_isLoopless_iff_disjoint [Fintype I] {G : SimpleGraph V}
    {g : V ≃ I} {H : SimpleGraph W} {h : W ≃ I} (hpair : IsGraphicalPair G g H h) :
    (graphicalProductDigraph G g H h).IsLoopless ↔ Disjoint (relabel G g) (relabel H h) := by
  rw [hpair.graphicalProductDigraph_eq_matrixProductDigraph,
    matrixProductDigraph_isLoopless_iff_disjoint]

/-- `matrixProductAdj G g H h i j = 1` iff `(i, j)` has a unique `(G, H)`-midpoint. -/
private lemma matrixProductAdj_eq_one_iff_existsUnique [Fintype I] (G : SimpleGraph V) (g : V ≃ I)
    (H : SimpleGraph W) (h : W ≃ I) (i j : I) :
    matrixProductAdj G g H h i j = 1 ↔
      ∃! k : I, (relabel G g).Adj i k ∧ (relabel H h).Adj k j := by
  classical
  rw [matrixProductAdj_apply_eq_card_filter, Finset.card_eq_one]
  constructor
  · rintro ⟨k, hk⟩
    have hmem : ∀ x : I, (relabel G g).Adj i x ∧ (relabel H h).Adj x j ↔ x = k := fun x ↦ by
      simpa using Finset.ext_iff.mp hk x
    exact ⟨k, (hmem k).mpr rfl, fun x hx ↦ (hmem x).mp hx⟩
  · rintro ⟨k, hk, huniq⟩
    refine ⟨k, Finset.ext fun x ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨huniq x, fun hx ↦ hx ▸ hk⟩

/-- `matrixProductAdj G g H h k k ≤ 1` prevents `u ≠ v` from sharing `G`- and `H`-edges to `k`. -/
private lemma not_both_common_adj_of_diag_le_one [Fintype I] {G : SimpleGraph V} {g : V ≃ I}
    {H : SimpleGraph W} {h : W ≃ I} {u v k : I} (hne : u ≠ v)
    (hdiag : matrixProductAdj G g H h k k ≤ 1)
    (huG : (relabel G g).Adj k u) (huH : (relabel H h).Adj u k)
    (hvG : (relabel G g).Adj k v) (hvH : (relabel H h).Adj v k) : False := by
  classical
  rw [matrixProductAdj_apply_eq_card_filter] at hdiag
  set s : Finset I := Finset.univ.filter fun x : I ↦
    (relabel G g).Adj k x ∧ (relabel H h).Adj x k
  have hsub : ({u, v} : Finset I) ⊆ s := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hxu | hx'
    · rw [hxu]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, huG, huH⟩
    · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvG, hvH⟩
  have hcard : 2 ≤ s.card := by simpa [Finset.card_pair hne] using Finset.card_le_card hsub
  omega

/-- Every graphical pair unconditionally satisfies the diamond condition. -/
theorem IsGraphicalPair.satisfiesDiamondCondition [Fintype I] {G : SimpleGraph V} {g : V ≃ I}
    {H : SimpleGraph W} {h : W ≃ I} (hpair : IsGraphicalPair G g H h) :
    SatisfiesDiamondCondition (relabel G g) (relabel H h) := by
  intro u v ⟨hne, w₀, hw₀⟩
  have hMuv : matrixProductAdj G g H h u v = 1 := by
    rcases hw₀ with ⟨hG, hH⟩ | ⟨hH, hG⟩
    · have hpos := (matrixProductDigraph_adj_iff_exists G g H h u v).mpr ⟨w₀, hG, hH⟩
      have hle := hpair.matrixProductAdj_le_one u v
      rw [matrixProductDigraph_adj] at hpos; omega
    · have hpos := (matrixProductDigraph_adj_iff_exists G g H h v u).mpr ⟨w₀, hG.symm, hH.symm⟩
      have hle := hpair.matrixProductAdj_le_one v u
      have hsymm := hpair.isSymm.apply u v
      rw [matrixProductDigraph_adj] at hpos; omega
  have hMvu : matrixProductAdj G g H h v u = 1 := (hpair.isSymm.apply u v).trans hMuv
  obtain ⟨w, ⟨hwG, hwH⟩, hw_uniq⟩ :=
    (matrixProductAdj_eq_one_iff_existsUnique G g H h u v).mp hMuv
  obtain ⟨z, ⟨hzG, hzH⟩, hz_uniq⟩ :=
    (matrixProductAdj_eq_one_iff_existsUnique G g H h v u).mp hMvu
  have hwz : w ≠ z := fun heq ↦ by
    subst heq
    exact not_both_common_adj_of_diag_le_one hne (hpair.matrixProductAdj_le_one w w)
      hwG.symm hzH.symm hzG.symm hwH.symm
  refine ⟨(w, z), ⟨hne, hwz, hwG, hwH, hzG, hzH⟩, ?_⟩
  rintro ⟨w', z'⟩ ⟨_, _, hw'G, hw'H, hz'G, hz'H⟩
  exact Prod.ext (hw_uniq w' ⟨hw'G, hw'H⟩) (hz_uniq z' ⟨hz'G, hz'H⟩)

/-- Exact unconditional characterization of graphical pairs via the diamond condition together with
diagonal entries at most `1`. -/
theorem isGraphicalPair_iff_satisfiesDiamondCondition_and_diag_le_one [Fintype I]
    (G : SimpleGraph V) (g : V ≃ I) (H : SimpleGraph W) (h : W ≃ I) :
    IsGraphicalPair G g H h ↔
      SatisfiesDiamondCondition (relabel G g) (relabel H h) ∧
        ∀ i : I, matrixProductAdj G g H h i i ≤ 1 := by
  refine ⟨fun hpair ↦ ⟨hpair.satisfiesDiamondCondition, fun i ↦ hpair.matrixProductAdj_le_one i i⟩,
    fun ⟨hdiam, hdiag⟩ ↦ ?_⟩
  have hoff : ∀ {u v : I}, u ≠ v → 0 < matrixProductAdj G g H h u v →
      matrixProductAdj G g H h u v = 1 ∧ matrixProductAdj G g H h v u = 1 := by
    intro u v hne hpos
    obtain ⟨w, hwG, hwH⟩ := (matrixProductDigraph_adj_iff_exists G g H h u v).mp hpos
    obtain ⟨⟨w₀, z₀⟩, ⟨_, hwz₀, hw₀G, hw₀H, hz₀G, hz₀H⟩, huniq⟩ :=
      hdiam u v ⟨hne, w, .inl ⟨hwG, hwH⟩⟩
    have huv1 : matrixProductAdj G g H h u v = 1 := by
      rw [matrixProductAdj_eq_one_iff_existsUnique]
      refine ⟨w₀, ⟨hw₀G, hw₀H⟩, fun w' ⟨hw'G, hw'H⟩ ↦ ?_⟩
      by_cases hw'z : w' = z₀
      · subst hw'z
        exact False.elim (not_both_common_adj_of_diag_le_one hne (hdiag w')
          hw'G.symm hz₀H.symm hz₀G.symm hw'H.symm)
      · exact congrArg Prod.fst (huniq (w', z₀) ⟨hne, hw'z, hw'G, hw'H, hz₀G, hz₀H⟩)
    have hvu1 : matrixProductAdj G g H h v u = 1 := by
      rw [matrixProductAdj_eq_one_iff_existsUnique]
      refine ⟨z₀, ⟨hz₀G, hz₀H⟩, fun z' ⟨hz'G, hz'H⟩ ↦ ?_⟩
      by_cases hzw : w₀ = z'
      · subst hzw
        exact False.elim (not_both_common_adj_of_diag_le_one hne (hdiag w₀)
          hw₀G.symm hz'H.symm hz'G.symm hw₀H.symm)
      · exact congrArg Prod.snd (huniq (w₀, z') ⟨hne, hzw, hw₀G, hw₀H, hz'G, hz'H⟩)
    exact ⟨huv1, hvu1⟩
  rw [isGraphicalPair_iff]
  refine ⟨?_, ?_⟩
  · ext u v
    by_cases hne : u = v
    · subst hne; rfl
    · by_cases hvu : 0 < matrixProductAdj G g H h v u
      · obtain ⟨h1, h2⟩ := hoff (Ne.symm hne) hvu; exact h1.trans h2.symm
      · have hvu0 : matrixProductAdj G g H h v u = 0 := by omega
        have huv0 : matrixProductAdj G g H h u v = 0 := by
          by_contra huv_ne
          have := (hoff hne (by omega)).2; omega
        exact hvu0.trans huv0.symm
  · rw [AssociationScheme.isZeroOneMatrix_iff]
    intro u v
    by_cases hne : u = v
    · subst hne; have := hdiag u; omega
    · by_cases huv : 0 < matrixProductAdj G g H h u v
      · exact .inr (hoff hne huv).1
      · exact .inl (by omega)

/-- When `relabel G g` and `relabel H h` are edge-disjoint, `((G, g), (H, h))` is graphical iff
`(relabel G g, relabel H h)` satisfies the diamond condition. -/
theorem isGraphicalPair_iff_satisfiesDiamondCondition [Fintype I] {G : SimpleGraph V} {g : V ≃ I}
    {H : SimpleGraph W} {h : W ≃ I} (hdisj : Disjoint (relabel G g) (relabel H h)) :
    IsGraphicalPair G g H h ↔ SatisfiesDiamondCondition (relabel G g) (relabel H h) := by
  rw [isGraphicalPair_iff_satisfiesDiamondCondition_and_diag_le_one, and_iff_left]
  intro i
  have hloop := (matrixProductDigraph_isLoopless_iff_disjoint G g H h).mpr hdisj i
  rw [matrixProductDigraph_adj] at hloop; omega

/-- `cycleGraph 5` and `examplePentagram` form a graphical pair under identity labelings. -/
theorem isGraphicalPair_cycleGraph_five_examplePentagram :
    IsGraphicalPair (cycleGraph 5) (Equiv.refl (Fin 5)) examplePentagram (Equiv.refl (Fin 5)) := by
  rw [isGraphicalPair_iff_satisfiesDiamondCondition]
  · simpa using satisfiesDiamondCondition_cycleGraph_five_examplePentagram
  · simpa using disjoint_cycleGraph_five_examplePentagram

/-- First factor $P_4$ ($1 - 0 - 3 - 2$) on `Fin 4` witnessing sharpness of disjointness. -/
def diamondCounterexampleG : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 2 ∧ v = 3)

/-- Adjacency characterization for `diamondCounterexampleG`. -/
@[simp, grind =]
theorem diamondCounterexampleG_adj (u v : Fin 4) :
    diamondCounterexampleG.Adj u v ↔
      u ≠ v ∧ (((u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 2 ∧ v = 3)) ∨
        ((v = 0 ∧ u = 1) ∨ (v = 0 ∧ u = 3) ∨ (v = 2 ∧ u = 3))) := .rfl

/-- Second factor $P_4$ ($0 - 3 - 2 - 1$) on `Fin 4` sharing `{0, 3}` and `{2, 3}`. -/
def diamondCounterexampleH : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun u v ↦ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 3) ∨ (u = 2 ∧ v = 3)

/-- Adjacency characterization for `diamondCounterexampleH`. -/
@[simp, grind =]
theorem diamondCounterexampleH_adj (u v : Fin 4) :
    diamondCounterexampleH.Adj u v ↔
      u ≠ v ∧ (((u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 3) ∨ (u = 2 ∧ v = 3)) ∨
        ((v = 1 ∧ u = 2) ∨ (v = 0 ∧ u = 3) ∨ (v = 2 ∧ u = 3))) := .rfl

/-- Decidable adjacency on `diamondCounterexampleG`. -/
instance instDecidableRelDiamondCounterexampleGAdj : DecidableRel diamondCounterexampleG.Adj :=
  fun u v ↦ decidable_of_iff' _ (diamondCounterexampleG_adj u v)

/-- Decidable adjacency on `diamondCounterexampleH`. -/
instance instDecidableRelDiamondCounterexampleHAdj : DecidableRel diamondCounterexampleH.Adj :=
  fun u v ↦ decidable_of_iff' _ (diamondCounterexampleH_adj u v)

/-- `diamondCounterexampleG` and `diamondCounterexampleH` satisfy `SatisfiesDiamondCondition`, yet
their matrix product has entry `(0, 2)` equal to `2` and is not graphical. -/
theorem satisfiesDiamondCondition_and_not_isGraphicalPair_diamondCounterexample :
    SatisfiesDiamondCondition diamondCounterexampleG diamondCounterexampleH ∧
      ¬ IsGraphicalPair diamondCounterexampleG (Equiv.refl (Fin 4))
          diamondCounterexampleH (Equiv.refl (Fin 4)) := by
  refine ⟨?_, fun hpair ↦ ?_⟩
  · simp only [satisfiesDiamondCondition_iff, hasAltTwoPath_iff, isColouredDiamondBetween_iff,
      ExistsUnique]
    decide
  · have hle := hpair.matrixProductAdj_le_one 0 2
    rw [matrixProductAdj_apply_eq_card_filter] at hle
    revert hle; decide

end ColouredDiamondsAndLemmaThree

/-! ### 5. Vertex Degrees, Regularity, and Component Degree Invariance -/

section DegreesAndRegularity

variable {V W I : Type*}

/-- In a graphical pair, adjacent vertices in `relabel H h` have equal degrees in
`relabel G g`. -/
theorem IsGraphicalPair.degree_relabel_eq_of_adj_right [Fintype I] {G : SimpleGraph V}
    [DecidableRel G.Adj] {g : V ≃ I} {H : SimpleGraph W} {h : W ≃ I}
    (hpair : IsGraphicalPair G g H h) {u v : I} (huv : (relabel H h).Adj u v) :
    (relabel G g).degree u = (relabel G g).degree v := by
  classical
  have hfwd : ∀ x ∈ (relabel G g).neighborFinset u,
      ∃! y : I, (relabel G g).Adj v y ∧ (relabel H h).Adj y x := fun x hx ↦ by
    have hxG : (relabel G g).Adj u x := (mem_neighborFinset _ _ _).mp hx
    have hpos := (matrixProductDigraph_adj_iff_exists G g H h x v).mpr ⟨u, hxG.symm, huv⟩
    have hle := hpair.matrixProductAdj_le_one x v
    have hsymm := hpair.isSymm.apply x v
    rw [matrixProductDigraph_adj] at hpos
    exact (matrixProductAdj_eq_one_iff_existsUnique G g H h v x).mp (by omega)
  have hbwd : ∀ y ∈ (relabel G g).neighborFinset v,
      ∃! x : I, (relabel G g).Adj u x ∧ (relabel H h).Adj x y := fun y hy ↦ by
    have hyG : (relabel G g).Adj v y := (mem_neighborFinset _ _ _).mp hy
    have hpos := (matrixProductDigraph_adj_iff_exists G g H h y u).mpr ⟨v, hyG.symm, huv.symm⟩
    have hle := hpair.matrixProductAdj_le_one y u
    have hsymm := hpair.isSymm.apply y u
    rw [matrixProductDigraph_adj] at hpos
    exact (matrixProductAdj_eq_one_iff_existsUnique G g H h u y).mp (by omega)
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x hx ↦ (hfwd x hx).choose)
    (fun x hx ↦ (mem_neighborFinset _ _ _).mpr (hfwd x hx).choose_spec.1.1)
    (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_) (fun y hy ↦ ?_)
  · set y := (hfwd x₁ hx₁).choose
    have hx₁G := (mem_neighborFinset _ _ _).mp hx₁
    have hx₂G := (mem_neighborFinset _ _ _).mp hx₂
    have hy₁ := (hfwd x₁ hx₁).choose_spec.1
    have hy₂ : (relabel H h).Adj y x₂ := heq ▸ (hfwd x₂ hx₂).choose_spec.1.2
    obtain ⟨_, _, huniq⟩ := hbwd y ((mem_neighborFinset _ _ _).mpr hy₁.1)
    exact (huniq x₁ ⟨hx₁G, hy₁.2.symm⟩).trans (huniq x₂ ⟨hx₂G, hy₂.symm⟩).symm
  · obtain ⟨x, ⟨hxG, hxyH⟩, _⟩ := hbwd y hy
    have hx_mem := (mem_neighborFinset _ _ _).mpr hxG
    have hyG := (mem_neighborFinset _ _ _).mp hy
    exact ⟨x, hx_mem, ((hfwd x hx_mem).choose_spec.2 y ⟨hyG, hxyH.symm⟩).symm⟩

/-- Connected vertices in `relabel H h` have equal degrees in `relabel G g`. -/
theorem IsGraphicalPair.degree_relabel_eq_of_reachable_right [Fintype I] {G : SimpleGraph V}
    [DecidableRel G.Adj] {g : V ≃ I} {H : SimpleGraph W} {h : W ≃ I}
    (hpair : IsGraphicalPair G g H h) {u v : I} (hr : (relabel H h).Reachable u v) :
    (relabel G g).degree u = (relabel G g).degree v := by
  rcases hr with ⟨w⟩
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (hpair.degree_relabel_eq_of_adj_right hadj).trans ih

/-- Adjacent vertices in `relabel G g` have equal degrees in `relabel H h`. -/
theorem IsGraphicalPair.degree_relabel_eq_of_adj_left [Fintype I] {G : SimpleGraph V} {g : V ≃ I}
    {H : SimpleGraph W} [DecidableRel H.Adj] {h : W ≃ I}
    (hpair : IsGraphicalPair G g H h) {u v : I} (huv : (relabel G g).Adj u v) :
    (relabel H h).degree u = (relabel H h).degree v :=
  hpair.symm.degree_relabel_eq_of_adj_right huv

/-- Connected vertices in `relabel G g` have equal degrees in `relabel H h`. -/
theorem IsGraphicalPair.degree_relabel_eq_of_reachable_left [Fintype I] {G : SimpleGraph V}
    {g : V ≃ I} {H : SimpleGraph W} [DecidableRel H.Adj] {h : W ≃ I}
    (hpair : IsGraphicalPair G g H h) {u v : I} (hr : (relabel G g).Reachable u v) :
    (relabel H h).degree u = (relabel H h).degree v :=
  hpair.symm.degree_relabel_eq_of_reachable_right hr

/-- Row sum of `K.adjMatrix ℕ` at `v` equals `K.degree v`. -/
private lemma sum_adjMatrix_nat_row [Fintype I] (K : SimpleGraph I) [DecidableRel K.Adj] (v : I) :
    ∑ w : I, K.adjMatrix ℕ v w = K.degree v := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]; simp

/-- For a loopless graphical pair, `(graphicalMatrixProduct G g H h).degree v` equals
`(relabel G g).degree v * (relabel H h).degree v`. -/
theorem IsGraphicalPair.degree_graphicalMatrixProduct [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} {g : V ≃ I} {H : SimpleGraph W} {h : W ≃ I}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hpair : IsGraphicalPair G g H h) (hloop : (graphicalProductDigraph G g H h).IsLoopless)
    (v : I) :
    (graphicalMatrixProduct G g H h).degree v =
      (relabel G g).degree v * (relabel H h).degree v := by
  rw [← sum_adjMatrix_nat_row (graphicalMatrixProduct G g H h) v,
    hpair.adjMatrix_graphicalMatrixProduct hloop]
  simp only [matrixProductAdj_def, classicalAdjMatrix_eq_adjMatrix, Matrix.mul_apply]
  rw [Finset.sum_comm]
  calc ∑ u : I, ∑ w : I, (relabel G g).adjMatrix ℕ v u * (relabel H h).adjMatrix ℕ u w
      = ∑ u : I, (relabel G g).adjMatrix ℕ v u * ∑ w : I, (relabel H h).adjMatrix ℕ u w :=
        Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ u : I, (relabel G g).adjMatrix ℕ v u * (relabel H h).degree u :=
        Finset.sum_congr rfl fun u _ ↦ by rw [sum_adjMatrix_nat_row]
    _ = ∑ u ∈ (relabel G g).neighborFinset v, (relabel H h).degree u := by
        rw [neighborFinset_eq_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [adjMatrix_apply, ite_mul, one_mul, zero_mul]
    _ = ∑ _u ∈ (relabel G g).neighborFinset v, (relabel H h).degree v :=
        Finset.sum_congr rfl fun u hu ↦
          (hpair.degree_relabel_eq_of_adj_left ((mem_neighborFinset _ _ _).mp hu)).symm
    _ = (relabel G g).degree v * (relabel H h).degree v := by
        rw [Finset.sum_const, card_neighborFinset_eq_degree, smul_eq_mul]

/-- Pullback form of `degree_graphicalMatrixProduct` in terms of `G.degree (g.symm v)` and
`H.degree (h.symm v)`. -/
theorem IsGraphicalPair.degree_graphicalMatrixProduct_eq_mul_degree
    [Fintype V] [Fintype W] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} {g : V ≃ I} {H : SimpleGraph W} {h : W ≃ I}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hpair : IsGraphicalPair G g H h) (hloop : (graphicalProductDigraph G g H h).IsLoopless)
    (v : I) :
    (graphicalMatrixProduct G g H h).degree v =
      G.degree (g.symm v) * H.degree (h.symm v) := by
  rw [hpair.degree_graphicalMatrixProduct hloop v, degree_relabel, degree_relabel]

/-- If `G` is `d₁`-regular and `H` is `d₂`-regular in a loopless graphical pair, then
`graphicalMatrixProduct G g H h` is `(d₁ * d₂)`-regular. -/
theorem IsGraphicalPair.isRegularOfDegree_graphicalMatrixProduct
    [Fintype V] [Fintype W] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} {g : V ≃ I} {H : SimpleGraph W} {h : W ≃ I}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {d₁ d₂ : ℕ}
    (hpair : IsGraphicalPair G g H h) (hloop : (graphicalProductDigraph G g H h).IsLoopless)
    (hG : G.IsRegularOfDegree d₁) (hH : H.IsRegularOfDegree d₂) :
    (graphicalMatrixProduct G g H h).IsRegularOfDegree (d₁ * d₂) := by
  intro v
  rw [hpair.degree_graphicalMatrixProduct_eq_mul_degree hloop v, hG (g.symm v), hH (h.symm v)]

end DegreesAndRegularity

/-! ### 6. MPF Graphs, Labeling Invariance, Even Edge Count, and Web Graph Carrier -/

section MPFGraphsAndWebGraph

variable {V W I : Type*}

/-- A finite simple graph `X` on `V` is *matrix product factorizable* (*MPF*) if there exist simple
graphs `G, H` on `V` and labelings `g, h, x : V ≃ Fin (Fintype.card V)` forming a graphical pair
whose matrix product equals `classicalAdjMatrix ℕ (relabel X x)`. -/
def IsMPF [Fintype V] (X : SimpleGraph V) : Prop :=
  ∃ (G H : SimpleGraph V) (g h x : V ≃ Fin (Fintype.card V)),
    IsGraphicalPair G g H h ∧ matrixProductAdj G g H h = classicalAdjMatrix ℕ (relabel X x)

/-- Definitional unfolding of `IsMPF`. -/
lemma isMPF_def [Fintype V] (X : SimpleGraph V) :
    IsMPF X = ∃ (G H : SimpleGraph V) (g h x : V ≃ Fin (Fintype.card V)),
      IsGraphicalPair G g H h ∧
        matrixProductAdj G g H h = classicalAdjMatrix ℕ (relabel X x) := by rfl

/-- Characterization of `IsMPF`. -/
@[simp, grind =]
theorem isMPF_iff [Fintype V] {X : SimpleGraph V} :
    IsMPF X ↔ ∃ (G H : SimpleGraph V) (g h x : V ≃ Fin (Fintype.card V)),
      IsGraphicalPair G g H h ∧ matrixProductAdj G g H h = classicalAdjMatrix ℕ (relabel X x) :=
  .rfl

/-- Labeling invariance of MPF graphs: if `X` is MPF, then for *every* bijection `x : V ≃ I` there
exist `G, H : SimpleGraph V` and labelings `g, h : V ≃ I` forming a loopless graphical pair whose
graphical matrix product and `ℕ`-matrix product equal `relabel X x`. -/
theorem IsMPF.exists_graphicalPair_of_labeling [Fintype V] [Fintype I] {X : SimpleGraph V}
    (hX : IsMPF X) (x : V ≃ I) :
    ∃ (G H : SimpleGraph V) (g h : V ≃ I),
      IsGraphicalPair G g H h ∧
      (graphicalProductDigraph G g H h).IsLoopless ∧
      graphicalMatrixProduct G g H h = relabel X x ∧
      matrixProductAdj G g H h = classicalAdjMatrix ℕ (relabel X x) := by
  obtain ⟨G, H, g₀, h₀, x₀, hpair₀, hmat₀⟩ := hX
  let e : Fin (Fintype.card V) ≃ I := x₀.symm.trans x
  have hx : x₀.trans e = x := by ext v; simp [e]
  have hpair : IsGraphicalPair G (g₀.trans e) H (h₀.trans e) :=
    (isGraphicalPair_relabel_trans G g₀ H h₀ e).mpr hpair₀
  have hmat : matrixProductAdj G (g₀.trans e) H (h₀.trans e) =
      classicalAdjMatrix ℕ (relabel X x) := by
    rw [matrixProductAdj_relabel_trans, hmat₀, ← classicalAdjMatrix_relabel, relabel_trans, hx]
  have hloop : (graphicalProductDigraph G (g₀.trans e) H (h₀.trans e)).IsLoopless := by
    rw [hpair.graphicalProductDigraph_isLoopless_iff_diag_eq_zero]
    intro i; rw [hmat, classicalAdjMatrix_apply_self]
  have hgraph : graphicalMatrixProduct G (g₀.trans e) H (h₀.trans e) = relabel X x := by
    ext i j
    rw [hpair.graphicalMatrixProduct_adj_iff hloop i j, hmat]
    by_cases hadj : (relabel X x).Adj i j
    · rw [classicalAdjMatrix_apply_of_adj ℕ hadj]; exact ⟨fun _ ↦ hadj, fun _ ↦ rfl⟩
    · rw [classicalAdjMatrix_apply_of_not_adj ℕ hadj]; exact ⟨by omega, fun h ↦ (hadj h).elim⟩
  exact ⟨G, H, g₀.trans e, h₀.trans e, hpair, hloop, hgraph, hmat⟩

/-- Label-free matrix characterization: `X` is MPF iff its `ℕ`-adjacency matrix factors as the
product of the `ℕ`-adjacency matrices of two simple graphs on `V`. -/
theorem isMPF_iff_exists_mul_classicalAdjMatrix [Fintype V] (X : SimpleGraph V) :
    IsMPF X ↔
      ∃ G H : SimpleGraph V,
        classicalAdjMatrix ℕ G * classicalAdjMatrix ℕ H = classicalAdjMatrix ℕ X := by
  constructor
  · intro hX
    obtain ⟨G, H, g, h, _, _, _, hmat⟩ := hX.exists_graphicalPair_of_labeling (Equiv.refl V)
    rw [relabel_refl] at hmat; exact ⟨relabel G g, relabel H h, hmat⟩
  · rintro ⟨G, H, hmul⟩
    have hprod : matrixProductAdj G (Equiv.refl V) H (Equiv.refl V) = classicalAdjMatrix ℕ X := by
      simpa [matrixProductAdj_def] using hmul
    have hpair₀ : IsGraphicalPair G (Equiv.refl V) H (Equiv.refl V) := by
      rw [isGraphicalPair_iff, hprod]
      exact ⟨isSymm_classicalAdjMatrix ℕ X, isZeroOneMatrix_classicalAdjMatrix ℕ X⟩
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    refine ⟨G, H, e, e, e, ?_, ?_⟩
    · simpa using (isGraphicalPair_relabel_trans G (Equiv.refl V) H (Equiv.refl V) e).mpr hpair₀
    · simpa [hprod, classicalAdjMatrix_relabel] using
        matrixProductAdj_relabel_trans G (Equiv.refl V) H (Equiv.refl V) e

/-- Decidable `SimpleGraph.adjMatrix` counterpart of `isMPF_iff_exists_mul_classicalAdjMatrix`. -/
theorem isMPF_iff_exists_mul_adjMatrix [Fintype V] (X : SimpleGraph V) [DecidableRel X.Adj] :
    IsMPF X ↔
      ∃ (G H : SimpleGraph V) (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj),
        G.adjMatrix ℕ * H.adjMatrix ℕ = X.adjMatrix ℕ := by
  rw [isMPF_iff_exists_mul_classicalAdjMatrix]
  constructor
  · rintro ⟨G, H, hmul⟩; classical exact ⟨G, H, inferInstance, inferInstance, by simpa using hmul⟩
  · rintro ⟨G, H, _, _, hmul⟩; exact ⟨G, H, by simpa using hmul⟩

/-- Every edgeless graph on a finite vertex type is MPF (`0 * 0 = 0`). -/
theorem isMPF_bot [Fintype V] : IsMPF (⊥ : SimpleGraph V) := by
  rw [isMPF_iff_exists_mul_classicalAdjMatrix]
  refine ⟨⊥, ⊥, ?_⟩
  ext u v
  simp [Matrix.mul_apply]

/-- Every simple graph on a finite subsingleton vertex type is MPF. -/
theorem isMPF_of_subsingleton [Fintype V] [Subsingleton V] (X : SimpleGraph V) :
    IsMPF X := by
  have hbot : X = ⊥ := by
    ext u v
    simp [Subsingleton.elim u v]
  exact hbot ▸ isMPF_bot

/-- Helper transporting `IsMPF` forward along a graph isomorphism. -/
private lemma isMPF_imp_of_iso [Fintype V] [Fintype W] {X : SimpleGraph V} {Y : SimpleGraph W}
    (f : X ≃g Y) (hX : IsMPF X) : IsMPF Y := by
  let y : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let fe : V ≃ W := f.toEquiv
  obtain ⟨G, H, g, h, hpair, _, _, hmat⟩ :=
    hX.exists_graphicalPair_of_labeling (fe.trans y)
  have hrel : relabel X (fe.trans y) = relabel Y y := by
    ext i j
    simp only [relabel_adj, Equiv.symm_trans_apply]
    rw [← f.map_rel_iff]
    change Y.Adj (fe (fe.symm (y.symm i))) (fe (fe.symm (y.symm j))) ↔ _
    rw [fe.apply_symm_apply, fe.apply_symm_apply]
  have hfg : ∀ k : V ≃ Fin (Fintype.card W), fe.trans (fe.symm.trans k) = k :=
    fun k ↦ by ext v; simp
  have hmp : matrixProductAdj (relabel G fe) (fe.symm.trans g)
      (relabel H fe) (fe.symm.trans h) = matrixProductAdj G g H h := by
    rw [matrixProductAdj_def, matrixProductAdj_def,
      relabel_trans G fe, relabel_trans H fe, hfg g, hfg h]
  refine ⟨relabel G fe, relabel H fe, fe.symm.trans g, fe.symm.trans h, y, ?_, ?_⟩
  · rwa [isGraphicalPair_iff, hmp, ← isGraphicalPair_iff]
  · rw [hmp, hmat, hrel]

/-- Graph isomorphisms preserve and reflect `IsMPF`. -/
theorem iso_isMPF_iff [Fintype V] [Fintype W] {X : SimpleGraph V} {Y : SimpleGraph W}
    (e : X ≃g Y) : IsMPF X ↔ IsMPF Y :=
  ⟨isMPF_imp_of_iso e, isMPF_imp_of_iso e.symm⟩

/-- Any finite set admitting a fixed-point-free involution has even cardinality. -/
theorem even_card_of_involutive_ne {α : Type*} (s : Finset α) (f : α → α)
    (hmem : ∀ x ∈ s, f x ∈ s) (hinv : ∀ x ∈ s, f (f x) = x) (hne : ∀ x ∈ s, f x ≠ x) :
    Even s.card := by
  classical
  suffices ∀ n : ℕ, ∀ t : Finset α, t.card = n →
      (∀ x ∈ t, f x ∈ t) → (∀ x ∈ t, f (f x) = x) → (∀ x ∈ t, f x ≠ x) → Even n from
    this s.card s rfl hmem hinv hne
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t hcard ht_mem ht_inv ht_ne
    rcases t.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · subst hcard; exact Even.zero
    · set y := f x
      have hy_er : y ∈ t.erase x := Finset.mem_erase.mpr ⟨ht_ne x hx, ht_mem x hx⟩
      let t' := (t.erase x).erase y
      have hcard_er : (t.erase x).card + 1 = t.card := Finset.card_erase_add_one hx
      have hcard' : t'.card + 1 = (t.erase x).card := Finset.card_erase_add_one hy_er
      have ht'_mem : ∀ z ∈ t', f z ∈ t' := fun z hz ↦ by
        have hz_er := Finset.mem_of_mem_erase hz
        have hzy := Finset.ne_of_mem_erase hz
        have hzx := Finset.ne_of_mem_erase hz_er
        have hzt := Finset.mem_of_mem_erase hz_er
        refine Finset.mem_erase.mpr ⟨fun hfzy ↦ hzx ?_, Finset.mem_erase.mpr ⟨fun hfzx ↦ hzy ?_,
          ht_mem z hzt⟩⟩
        · rw [← ht_inv z hzt, hfzy, ht_inv x hx]
        · rw [← ht_inv z hzt, hfzx]
      have ht'_sub : ∀ z ∈ t', z ∈ t := fun z hz ↦
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
      have heven' := ih t'.card (by omega) t' rfl ht'_mem
        (fun z hz ↦ ht_inv z (ht'_sub z hz)) (fun z hz ↦ ht_ne z (ht'_sub z hz))
      have hn_eq : n = t'.card + 2 := by omega
      rw [hn_eq]; exact heven'.add ⟨1, rfl⟩

/-- Every MPF graph has an even number of edges (`X.edgeFinset.card`). -/
theorem IsMPF.even_card_edgeFinset [Fintype V] {X : SimpleGraph V} [DecidableRel X.Adj]
    (hX : IsMPF X) : Even X.edgeFinset.card := by
  classical
  obtain ⟨G, H, hmul⟩ := (isMPF_iff_exists_mul_classicalAdjMatrix X).mp hX
  have hprod : matrixProductAdj G (Equiv.refl V) H (Equiv.refl V) = classicalAdjMatrix ℕ X := by
    simpa [matrixProductAdj_def] using hmul
  have hpair : IsGraphicalPair G (Equiv.refl V) H (Equiv.refl V) := by
    rw [isGraphicalPair_iff, hprod]
    exact ⟨isSymm_classicalAdjMatrix ℕ X, isZeroOneMatrix_classicalAdjMatrix ℕ X⟩
  have hadj_iff : ∀ u v : V,
      X.Adj u v ↔ matrixProductAdj G (Equiv.refl V) H (Equiv.refl V) u v = 1 := fun u v ↦ by
    by_cases h : X.Adj u v <;> simp [hprod, h]
  have hmid : ∀ {u v : V}, X.Adj u v → ∃! w : V, G.Adj u w ∧ H.Adj w v := fun {u v} huv ↦ by
    simpa using (matrixProductAdj_eq_one_iff_existsUnique G (Equiv.refl V) H (Equiv.refl V)
      u v).mp ((hadj_iff u v).mp huv)
  let midVert : V → V → V := fun u v ↦
    if h : ∃ w : V, G.Adj u w ∧ H.Adj w v then h.choose else u
  have hmidVert_spec : ∀ {u v : V}, X.Adj u v →
      (G.Adj u (midVert u v) ∧ H.Adj (midVert u v) v) ∧
      ∀ w : V, G.Adj u w ∧ H.Adj w v → w = midVert u v := fun {u v} huv ↦ by
    obtain ⟨w₀, hw₀, huniq⟩ := hmid huv
    have hex : ∃ w : V, G.Adj u w ∧ H.Adj w v := ⟨w₀, hw₀⟩
    have hm : midVert u v = hex.choose := by simp [midVert, hex]
    refine ⟨hm ▸ hex.choose_spec, fun w hw ↦ ?_⟩
    rw [hm]; exact (huniq w hw).trans (huniq hex.choose hex.choose_spec).symm
  let phi : Sym2 V → Sym2 V :=
    Sym2.lift ⟨fun u v ↦ s(midVert u v, midVert v u), fun _ _ ↦ Sym2.eq_swap⟩
  have hphi_mk : ∀ u v : V, phi s(u, v) = s(midVert u v, midVert v u) := fun _ _ ↦ rfl
  have hdiamond : ∀ {u v : V}, X.Adj u v →
      midVert u v ≠ midVert v u ∧
      G.Adj u (midVert u v) ∧ H.Adj (midVert u v) v ∧
      G.Adj v (midVert v u) ∧ H.Adj (midVert v u) u ∧
      X.Adj (midVert u v) (midVert v u) := fun {u v} huv ↦ by
    obtain ⟨⟨hwG, hwH⟩, _⟩ := hmidVert_spec huv
    obtain ⟨⟨hzG, hzH⟩, _⟩ := hmidVert_spec huv.symm
    have hwz : midVert u v ≠ midVert v u := fun heq ↦ by
      have hzH' : H.Adj (midVert u v) u := heq ▸ hzH
      have hzG' : G.Adj v (midVert u v) := heq ▸ hzG
      exact not_both_common_adj_of_diag_le_one huv.ne
        (hpair.matrixProductAdj_le_one (midVert u v) (midVert u v))
        hwG.symm hzH'.symm hzG'.symm hwH.symm
    have hwz_pos := (matrixProductDigraph_adj_iff_exists G (Equiv.refl V) H (Equiv.refl V)
      (midVert u v) (midVert v u)).mpr ⟨u, hwG.symm, hzH.symm⟩
    rw [matrixProductDigraph_adj] at hwz_pos
    have hwz_le := hpair.matrixProductAdj_le_one (midVert u v) (midVert v u)
    exact ⟨hwz, hwG, hwH, hzG, hzH, (hadj_iff _ _).mpr (by omega)⟩
  have hmem : ∀ e ∈ X.edgeFinset, phi e ∈ X.edgeFinset := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [hphi_mk, X.mem_edgeFinset, X.mem_edgeSet]
      exact (hdiamond ((X.mem_edgeFinset).mp he)).2.2.2.2.2
  have hinv : ∀ e ∈ X.edgeFinset, phi (phi e) = e := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨_, hwG, hwH, hzG, hzH, hwz⟩ := hdiamond ((X.mem_edgeFinset).mp he)
      rw [hphi_mk, hphi_mk,
        ((hmidVert_spec hwz).2 u ⟨hwG.symm, hzH.symm⟩).symm,
        ((hmidVert_spec hwz.symm).2 v ⟨hzG.symm, hwH.symm⟩).symm]
  have hne : ∀ e ∈ X.edgeFinset, phi e ≠ e := by
    intro e he hfix
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨_, hwG, hwH, _, _, _⟩ := hdiamond ((X.mem_edgeFinset).mp he)
      rw [hphi_mk] at hfix
      rcases Sym2.eq_iff.mp hfix with ⟨hwu, _⟩ | ⟨hwv, _⟩
      · rw [hwu] at hwG; exact G.loopless.irrefl u hwG
      · rw [hwv] at hwH; exact H.loopless.irrefl v hwH
  exact even_card_of_involutive_ne X.edgeFinset phi hmem hinv hne

/-- `Set.ncard` version of `even_card_edgeFinset`, requiring no decidable-adjacency
assumption. -/
theorem IsMPF.even_ncard_edgeSet [Fintype V] {X : SimpleGraph V} (hX : IsMPF X) :
    Even X.edgeSet.ncard := by
  classical
  rw [← X.coe_edgeFinset, Set.ncard_coe_finset]
  exact hX.even_card_edgeFinset

/-- The web graph $W_{m, 2} = K_2 \mathbin{\square} C_m$ consisting of two copies of `cycleGraph m`
joined by matching spokes. -/
def webGraph (m : ℕ) : SimpleGraph (Fin 2 × Fin m) :=
  (⊤ : SimpleGraph (Fin 2)) □ cycleGraph m

/-- Definitional unfolding of `webGraph`. -/
lemma webGraph_def (m : ℕ) :
    webGraph m = (⊤ : SimpleGraph (Fin 2)) □ cycleGraph m := by rfl

/-- Adjacency characterization for `webGraph`. -/
@[simp, grind =]
theorem webGraph_adj {m : ℕ} {x y : Fin 2 × Fin m} :
    (webGraph m).Adj x y ↔
      (x.1 ≠ y.1 ∧ x.2 = y.2) ∨ ((cycleGraph m).Adj x.2 y.2 ∧ x.1 = y.1) := by
  simp [webGraph_def]

/-- Decidable adjacency on `webGraph m`. -/
instance instDecidableRelWebGraphAdj (m : ℕ) : DecidableRel (webGraph m).Adj :=
  fun x y ↦ inferInstanceAs (Decidable
    ((⊤ : SimpleGraph (Fin 2)).Adj x.1 y.1 ∧ x.2 = y.2 ∨
      (cycleGraph m).Adj x.2 y.2 ∧ x.1 = y.1))

/-- For `3 ≤ m`, the web graph `webGraph m` is `3`-regular. -/
theorem isRegularOfDegree_webGraph {m : ℕ} (hm : 3 ≤ m) : (webGraph m).IsRegularOfDegree 3 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm 3 k]
  have htop : ∀ a : Fin 2, (⊤ : SimpleGraph (Fin 2)).degree a = 1 := by decide
  let iso : webGraph (k + 3) ≃g ((⊤ : SimpleGraph (Fin 2)) □ cycleGraph (k + 3)) :=
    SimpleGraph.Iso.refl
  intro x
  rw [(iso.degree_eq x).symm, degree_boxProd, htop (iso x).1, cycleGraph_degree_three_le]

/-- For `3 ≤ m`, the web graph `webGraph m` has `3 * m` edges. -/
theorem card_edgeFinset_webGraph {m : ℕ} (hm : 3 ≤ m) :
    (webGraph m).edgeFinset.card = 3 * m := by
  have hreg := isRegularOfDegree_webGraph hm
  have hshake := (webGraph m).sum_degrees_eq_twice_card_edges
  simp only [hreg.degree_eq, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, smul_eq_mul] at hshake
  omega

end MPFGraphsAndWebGraph

end Papers.arxiv_2312_08615
