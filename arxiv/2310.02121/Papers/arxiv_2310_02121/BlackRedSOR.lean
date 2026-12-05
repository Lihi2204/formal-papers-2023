module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojan Crnković, Stefan Ivić, Mila Zovko,
   "Fast algorithm for centralized multi-agent maze exploration", arXiv:2310.02121 (v2),
   https://arxiv.org/abs/2310.02121, DOI: https://doi.org/10.3390/math14193613. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02121.Defs
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Black-Red Successive Over-Relaxation (BR SOR) for the Discrete Maze HEDAC System

This module formalizes the checkerboard Black-Red node partition, bipartite maze decoupling,
two-stage parallelizable Black-Red Successive Over-Relaxation (BR SOR) iteration operator,
equivalence with the canonical `Matrix.sorM` / `Matrix.sorN` / `Matrix.sorMatrix` splitting
under Black-before-Red node ordering, Kahan's necessary relaxation interval, and explicit
$\ell_\infty$ contraction and global convergence (covering under-relaxation, Gauss-Seidel
$\omega = 1$, and strict over-relaxation $1 < \omega < 2(4 + \alpha)/(8 + \alpha)$) from
Section 3.2 of Bojan Crnković, Stefan Ivić, and Mila Zovko, *Fast algorithm for centralized
multi-agent maze exploration* (`arXiv:2310.02121v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_02121.blackNodes`, `Papers.arxiv_2310_02121.redNodes`,
  `Papers.arxiv_2310_02121.IsGridMaze.adj_black_iff_red`,
  `Papers.arxiv_2310_02121.IsGridMaze.isBipartiteWith_black_red`: checkerboard partition and
  bipartite neighbor separation on `IsGridMaze`.
- `Papers.arxiv_2310_02121.hedacBlackStep`, `Papers.arxiv_2310_02121.hedacRedStep`,
  `Papers.arxiv_2310_02121.hedacBRSORStep`,
  `Papers.arxiv_2310_02121.hedacBRSORStep_apply_black`,
  `Papers.arxiv_2310_02121.hedacBRSORStep_apply_red`,
  `Papers.arxiv_2310_02121.hedacBlackStep_congr_on_redNodes`,
  `Papers.arxiv_2310_02121.hedacRedStep_congr_on_blackNodes`: two-stage BR SOR operator and
  within-color parallel decoupling.
- `Papers.arxiv_2310_02121.BlackRedNode`, `Papers.arxiv_2310_02121.blackRedNodeEquiv`,
  `Papers.arxiv_2310_02121.hedacMatrixBR`,
  `Papers.arxiv_2310_02121.hedacBRSORStep_eq_splittingStep_sor`,
  `Papers.arxiv_2310_02121.hedacBRSORStep_fixed_iff`,
  `Papers.arxiv_2310_02121.mem_Ioo_zero_two_of_spectralRadius_hedacBRSOR_lt_one`: canonical
  SOR splitting identification, fixed-point equivalence, and Kahan's barrier $0 < \omega < 2$.
- `Papers.arxiv_2310_02121.brSorContractionFactor`,
  `Papers.arxiv_2310_02121.one_lt_brSorOmegaUpperBound`,
  `Papers.arxiv_2310_02121.brSorContractionFactor_lt_one`,
  `Papers.arxiv_2310_02121.norm_hedacBRSORStep_sub_le`,
  `Papers.arxiv_2310_02121.hedacBRSORStep_tendsto`: explicit $\ell_\infty$ contraction and
  global convergence to `(hedacMatrix G α)⁻¹ *ᵥ s`.

## Source correspondence

- `arXiv:2310.02121v2`, Section 3.2:
  - Sets $B$ and $R$, bipartite neighbor separation: `blackNodes`, `redNodes`,
    `IsGridMaze.adj_black_iff_red`, `IsGridMaze.isBipartiteWith_black_red`,
    `neumannWeight_eq_zero_of_mem_blackNodes`, `neumannWeight_eq_zero_of_mem_redNodes`.
  - Equations (9) and (10):
    `hedacBlackStep`, `hedacRedStep`, `hedacBRSORStep`, `hedacBRSORStep_apply_black`,
    `hedacBRSORStep_apply_red`, `hedacBlackStep_congr_on_redNodes`,
    `hedacRedStep_congr_on_blackNodes`.
  - SOR matrix splitting, relaxation interval, and iterative convergence:
    `hedacBRSORStep_eq_splittingStep_sor`, `hedacBRSORStep_fixed_iff`,
    `mem_Ioo_zero_two_of_spectralRadius_hedacBRSOR_lt_one`, `one_lt_brSorOmegaUpperBound`,
    `norm_hedacBRSORStep_sub_le`, `hedacBRSORStep_tendsto`.
-/

public section

namespace Papers.arxiv_2310_02121

open Combinatorics.Grid
open scoped Matrix

section CheckerboardPartition

/-- Black checkerboard node subset $B = \{(i, j) \in V \mid (i + j) \bmod 2 = 0\}$ of `V`. -/
def blackNodes (V : Finset (ℤ × ℤ)) : Finset V :=
  Finset.univ.filter fun v : V ↦ (v.1.1 + v.1.2) % 2 = 0

/-- Definitional formula for `blackNodes`. -/
theorem blackNodes_def (V : Finset (ℤ × ℤ)) :
    blackNodes V = Finset.univ.filter fun v : V ↦ (v.1.1 + v.1.2) % 2 = 0 := by rfl

/-- Membership characterization for `blackNodes`. -/
@[simp]
theorem mem_blackNodes {V : Finset (ℤ × ℤ)} {v : V} :
    v ∈ blackNodes V ↔ (v.1.1 + v.1.2) % 2 = 0 := by simp [blackNodes]

/-- Red checkerboard node subset $R = \{(i, j) \in V \mid (i + j) \bmod 2 = 1\}$ of `V`. -/
def redNodes (V : Finset (ℤ × ℤ)) : Finset V :=
  Finset.univ.filter fun v : V ↦ (v.1.1 + v.1.2) % 2 = 1

/-- Definitional formula for `redNodes`. -/
theorem redNodes_def (V : Finset (ℤ × ℤ)) :
    redNodes V = Finset.univ.filter fun v : V ↦ (v.1.1 + v.1.2) % 2 = 1 := by rfl

/-- Membership characterization for `redNodes`. -/
@[simp]
theorem mem_redNodes {V : Finset (ℤ × ℤ)} {v : V} :
    v ∈ redNodes V ↔ (v.1.1 + v.1.2) % 2 = 1 := by simp [redNodes]

/-- A domain node belongs to `redNodes V` if and only if it does not belong to `blackNodes V`. -/
theorem mem_redNodes_iff_notMem_blackNodes {V : Finset (ℤ × ℤ)} (v : V) :
    v ∈ redNodes V ↔ v ∉ blackNodes V := by
  simp only [mem_redNodes, mem_blackNodes]; omega

/-- A domain node belongs to `blackNodes V` if and only if it does not belong to `redNodes V`. -/
theorem mem_blackNodes_iff_notMem_redNodes {V : Finset (ℤ × ℤ)} (v : V) :
    v ∈ blackNodes V ↔ v ∉ redNodes V := by
  simp only [mem_blackNodes, mem_redNodes]; omega

/-- The Black and Red node subsets of `V` are disjoint. -/
theorem disjoint_blackNodes_redNodes (V : Finset (ℤ × ℤ)) :
    Disjoint (blackNodes V) (redNodes V) :=
  Finset.disjoint_left.mpr fun v hv hr ↦ (mem_redNodes_iff_notMem_blackNodes v).mp hr hv

/-- Every node of `V` belongs to either `blackNodes V` or `redNodes V`. -/
theorem blackNodes_union_redNodes (V : Finset (ℤ × ℤ)) :
    blackNodes V ∪ redNodes V = Finset.univ := by
  ext v
  by_cases hv : v ∈ blackNodes V
  · simp [hv]
  · simp [hv, (mem_redNodes_iff_notMem_blackNodes v).mpr hv]

/-- Along any passable edge of a grid maze `G`, the endpoints have opposite checkerboard colors:
every neighbor of a Black node is Red, and every neighbor of a Red node is Black. -/
theorem IsGridMaze.adj_black_iff_red {V : Finset (ℤ × ℤ)} {G : SimpleGraph V}
    (hG : IsGridMaze G) {v w : V} (hadj : G.Adj v w) :
    (v ∈ blackNodes V ↔ w ∈ redNodes V) ∧ (v ∈ redNodes V ↔ w ∈ blackNodes V) := by
  have hgrid := gridGraphZ2_adj_iff.mp (hG.adj_gridGraphZ2 hadj)
  simp only [mem_blackNodes, mem_redNodes]
  rcases hgrid with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩ <;> omega

/-- Every orthogonal grid maze `G` on `V` is bipartite with respect to `{v | v ∈ blackNodes V}`
and `{v | v ∈ redNodes V}`. -/
theorem IsGridMaze.isBipartiteWith_black_red {V : Finset (ℤ × ℤ)} {G : SimpleGraph V}
    (hG : IsGridMaze G) :
    G.IsBipartiteWith {v : V | v ∈ blackNodes V} {v : V | v ∈ redNodes V} where
  disjoint := Set.disjoint_left.mpr fun v hv hr ↦ (mem_redNodes_iff_notMem_blackNodes v).mp hr hv
  mem_of_adj v w hadj := by
    have h := hG.adj_black_iff_red hadj
    by_cases hv : v ∈ blackNodes V
    · exact Or.inl ⟨hv, h.1.mp hv⟩
    · have hr : v ∈ redNodes V := (mem_redNodes_iff_notMem_blackNodes v).mpr hv
      exact Or.inr ⟨hr, h.2.mp hr⟩

/-- In a grid maze, the Neumann interface weight between any two Black nodes vanishes. -/
theorem neumannWeight_eq_zero_of_mem_blackNodes {V : Finset (ℤ × ℤ)} {G : SimpleGraph V}
    (hG : IsGridMaze G) {v w : V} (hv : v ∈ blackNodes V) (hw : w ∈ blackNodes V) :
    neumannWeight G v w.1 = 0 := by
  rcases Nat.eq_zero_or_pos (neumannWeight G v w.1) with h0 | hpos
  · exact h0
  · have hred := (hG.adj_black_iff_red ((neumannWeight_pos_iff_adj hG v w).mp hpos)).1.mp hv
    exact False.elim ((mem_redNodes_iff_notMem_blackNodes w).mp hred hw)

/-- In a grid maze, the Neumann interface weight between any two Red nodes vanishes. -/
theorem neumannWeight_eq_zero_of_mem_redNodes {V : Finset (ℤ × ℤ)} {G : SimpleGraph V}
    (hG : IsGridMaze G) {v w : V} (hv : v ∈ redNodes V) (hw : w ∈ redNodes V) :
    neumannWeight G v w.1 = 0 := by
  rcases Nat.eq_zero_or_pos (neumannWeight G v w.1) with h0 | hpos
  · exact h0
  · have hblack := (hG.adj_black_iff_red ((neumannWeight_pos_iff_adj hG v w).mp hpos)).2.mp hv
    exact False.elim ((mem_redNodes_iff_notMem_blackNodes w).mp hw hblack)

end CheckerboardPartition

section TwoStageOperator

/-- First half-step of Black-Red SOR: applies over-relaxed Jacobi averaging with parameter `ω` at
every Black node `v ∈ blackNodes V` while leaving all Red nodes unchanged. -/
noncomputable def hedacBlackStep {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (α ω : ℝ)
    (s u : V → ℝ) : V → ℝ :=
  fun v ↦ if v ∈ blackNodes V then u v + ω * (hedacJacobiStep G α s u v - u v) else u v

/-- Definitional formula for `hedacBlackStep`. -/
theorem hedacBlackStep_def {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (α ω : ℝ) (s u : V → ℝ) :
    hedacBlackStep G α ω s u =
      fun v ↦ if v ∈ blackNodes V then u v + ω * (hedacJacobiStep G α s u v - u v)
        else u v := by rfl

/-- Pointwise evaluation of `hedacBlackStep`. -/
@[simp]
theorem hedacBlackStep_apply {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (α ω : ℝ)
    (s u : V → ℝ) (v : V) :
    hedacBlackStep G α ω s u v =
      if v ∈ blackNodes V then u v + ω * (hedacJacobiStep G α s u v - u v) else u v := by rfl

/-- Second half-step of Black-Red SOR: applies over-relaxed Jacobi averaging with parameter `ω` at
every Red node `v ∈ redNodes V` while leaving all Black nodes unchanged. -/
noncomputable def hedacRedStep {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (α ω : ℝ)
    (s u : V → ℝ) : V → ℝ :=
  fun v ↦ if v ∈ redNodes V then u v + ω * (hedacJacobiStep G α s u v - u v) else u v

/-- Definitional formula for `hedacRedStep`. -/
theorem hedacRedStep_def {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (α ω : ℝ) (s u : V → ℝ) :
    hedacRedStep G α ω s u =
      fun v ↦ if v ∈ redNodes V then u v + ω * (hedacJacobiStep G α s u v - u v)
        else u v := by rfl

/-- Pointwise evaluation of `hedacRedStep`. -/
@[simp]
theorem hedacRedStep_apply {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (α ω : ℝ)
    (s u : V → ℝ) (v : V) :
    hedacRedStep G α ω s u v =
      if v ∈ redNodes V then u v + ω * (hedacJacobiStep G α s u v - u v) else u v := by rfl

/-- Full two-stage Black-Red Successive Over-Relaxation (BR SOR) sweep on `V`: updates all Black
nodes via `hedacBlackStep` and then updates all Red nodes via `hedacRedStep` using the newly
computed Black values. -/
noncomputable def hedacBRSORStep {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (α ω : ℝ)
    (s u : V → ℝ) : V → ℝ :=
  hedacRedStep G α ω s (hedacBlackStep G α ω s u)

/-- Definitional formula for `hedacBRSORStep`. -/
theorem hedacBRSORStep_def {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (α ω : ℝ) (s u : V → ℝ) :
    hedacBRSORStep G α ω s u = hedacRedStep G α ω s (hedacBlackStep G α ω s u) := by rfl

/-- At any Black node `v ∈ blackNodes V`, the full BR SOR sweep evaluates to the over-relaxed
stencil update using the previous iterate `u`. -/
theorem hedacBRSORStep_apply_black {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (α ω : ℝ)
    (s u : V → ℝ) {v : V} (hv : v ∈ blackNodes V) :
    hedacBRSORStep G α ω s u v =
      u v + ω * (((∑ w : V, (neumannWeight G v w.1 : ℝ) * u w) + s v) /
        ((neumannDegree G v : ℝ) + α) - u v) := by
  have hnotRed : v ∉ redNodes V := (mem_blackNodes_iff_notMem_redNodes v).mp hv
  simp [hedacBRSORStep, hv, hnotRed, hedacJacobiStep_apply]

/-- At any Red node `v ∈ redNodes V` of a grid maze `G`, the full BR SOR sweep evaluates to the
over-relaxed stencil update using the newly updated vector `hedacBRSORStep G α ω s u` on all
neighbors. -/
theorem hedacBRSORStep_apply_red {V : Finset (ℤ × ℤ)} {G : SimpleGraph V} (hG : IsGridMaze G)
    (α ω : ℝ) (s u : V → ℝ) {v : V} (hv : v ∈ redNodes V) :
    hedacBRSORStep G α ω s u v =
      u v + ω * (((∑ w : V, (neumannWeight G v w.1 : ℝ) * hedacBRSORStep G α ω s u w) + s v) /
        ((neumannDegree G v : ℝ) + α) - u v) := by
  have hnotBlack : v ∉ blackNodes V := (mem_redNodes_iff_notMem_blackNodes v).mp hv
  have hsum : ∑ w : V, (neumannWeight G v w.1 : ℝ) * hedacBlackStep G α ω s u w =
      ∑ w : V, (neumannWeight G v w.1 : ℝ) * hedacBRSORStep G α ω s u w := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : w ∈ redNodes V
    · rw [neumannWeight_eq_zero_of_mem_redNodes hG hv hw, Nat.cast_zero, zero_mul, zero_mul]
    · simp only [hedacBRSORStep_def, hedacRedStep_apply, hw, ↓reduceIte]
  conv_lhs =>
    rw [hedacBRSORStep_def, hedacRedStep_apply]
    simp only [hv, ↓reduceIte, hedacJacobiStep_apply]
    rw [hedacBlackStep_apply]
    simp only [hnotBlack, ↓reduceIte, hsum]

/-- Parallel decoupling of the Black half-step: at every node `v`, `hedacBlackStep G α ω s u v`
depends only on `u v` and the values of `u` on `redNodes V`, so all Black updates are mutually
independent and can be evaluated simultaneously in parallel. -/
theorem hedacBlackStep_congr_on_redNodes {V : Finset (ℤ × ℤ)} {G : SimpleGraph V}
    (hG : IsGridMaze G) (α ω : ℝ) (s : V → ℝ) {u₁ u₂ : V → ℝ} {v : V}
    (hv_eq : u₁ v = u₂ v) (hred : ∀ w ∈ redNodes V, u₁ w = u₂ w) :
    hedacBlackStep G α ω s u₁ v = hedacBlackStep G α ω s u₂ v := by
  by_cases hv : v ∈ blackNodes V
  · have hsum : ∑ w : V, (neumannWeight G v w.1 : ℝ) * u₁ w =
        ∑ w : V, (neumannWeight G v w.1 : ℝ) * u₂ w := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hw : w ∈ blackNodes V
      · rw [neumannWeight_eq_zero_of_mem_blackNodes hG hv hw, Nat.cast_zero, zero_mul, zero_mul]
      · rw [hred w ((mem_redNodes_iff_notMem_blackNodes w).mpr hw)]
    simp only [hedacBlackStep_apply, hv, ↓reduceIte, hv_eq, hedacJacobiStep_apply, hsum]
  · simp only [hedacBlackStep_apply, hv, ↓reduceIte, hv_eq]

/-- Parallel decoupling of the Red half-step: at every node `v`, `hedacRedStep G α ω s u v`
depends only on `u v` and the values of `u` on `blackNodes V`, so all Red updates are mutually
independent and can be evaluated simultaneously in parallel. -/
theorem hedacRedStep_congr_on_blackNodes {V : Finset (ℤ × ℤ)} {G : SimpleGraph V}
    (hG : IsGridMaze G) (α ω : ℝ) (s : V → ℝ) {u₁ u₂ : V → ℝ} {v : V}
    (hv_eq : u₁ v = u₂ v) (hblack : ∀ w ∈ blackNodes V, u₁ w = u₂ w) :
    hedacRedStep G α ω s u₁ v = hedacRedStep G α ω s u₂ v := by
  by_cases hv : v ∈ redNodes V
  · have hsum : ∑ w : V, (neumannWeight G v w.1 : ℝ) * u₁ w =
        ∑ w : V, (neumannWeight G v w.1 : ℝ) * u₂ w := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hw : w ∈ redNodes V
      · rw [neumannWeight_eq_zero_of_mem_redNodes hG hv hw, Nat.cast_zero, zero_mul, zero_mul]
      · rw [hblack w ((mem_blackNodes_iff_notMem_redNodes w).mpr hw)]
    simp only [hedacRedStep_apply, hv, ↓reduceIte, hv_eq, hedacJacobiStep_apply, hsum]
  · simp only [hedacRedStep_apply, hv, ↓reduceIte, hv_eq]

end TwoStageOperator

section MatrixSplittingEquivalence

/-- Index wrapper for maze nodes `V` equipped with a Black-before-Red linear order, placing every
Black node strictly before every Red node and breaking ties lexicographically by lattice
coordinates. -/
structure BlackRedNode (V : Finset (ℤ × ℤ)) where
  /-- Wraps a domain node `v : V` in `BlackRedNode V`. -/
  ofNode ::
  /-- Underlying domain node in `V`. -/
  node : V

/-- Canonical bijection between `V` and the Black-before-Red index type `BlackRedNode V`. -/
def blackRedNodeEquiv {V : Finset (ℤ × ℤ)} : V ≃ BlackRedNode V :=
  ⟨BlackRedNode.ofNode, BlackRedNode.node, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Applying `blackRedNodeEquiv.symm` to `x` extracts `x.node`. -/
@[simp]
theorem blackRedNodeEquiv_symm_apply {V : Finset (ℤ × ℤ)} (x : BlackRedNode V) :
    blackRedNodeEquiv.symm x = x.node := by rfl

/-- Applying `blackRedNodeEquiv` to `v` wraps `v` in `BlackRedNode.ofNode`. -/
@[simp]
theorem blackRedNodeEquiv_apply {V : Finset (ℤ × ℤ)} (v : V) :
    blackRedNodeEquiv v = BlackRedNode.ofNode v := by rfl

/-- Finite index instance on `BlackRedNode V` transported along `blackRedNodeEquiv`. -/
instance instFintypeBlackRedNode (V : Finset (ℤ × ℤ)) : Fintype (BlackRedNode V) :=
  Fintype.ofEquiv V blackRedNodeEquiv

/-- Nonemptiness of `BlackRedNode V` whenever the maze domain `V` is nonempty. -/
instance instNonemptyBlackRedNode {V : Finset (ℤ × ℤ)} [Nonempty V] :
    Nonempty (BlackRedNode V) :=
  Nonempty.map blackRedNodeEquiv ‹Nonempty V›

/-- Black-before-Red linear order on `BlackRedNode V` (which also supplies `DecidableEq`),
lifted along `(decide (v ∈ redNodes V), v.1)` on `Bool ×ₗ (ℤ ×ₗ ℤ)`. -/
instance instLinearOrderBlackRedNode (V : Finset (ℤ × ℤ)) : LinearOrder (BlackRedNode V) :=
  LinearOrder.lift'
    (fun x : BlackRedNode V ↦ toLex (decide (x.node ∈ redNodes V), toLex x.node.1))
    (fun x y hxy ↦ by
      have hcoord : x.node.1 = y.node.1 :=
        congr_arg ofLex (congr_arg Prod.snd (congr_arg ofLex hxy))
      cases x; cases y; congr; exact Subtype.ext hcoord)

/-- Under the Black-before-Red linear order on `BlackRedNode V`, every Black node strictly
precedes every Red node. -/
theorem blackRedNodeEquiv_lt_of_black_of_red {V : Finset (ℤ × ℤ)} {b r : V}
    (hb : b ∈ blackNodes V) (hr : r ∈ redNodes V) :
    blackRedNodeEquiv b < blackRedNodeEquiv r := by
  have hnb : b ∉ redNodes V := (mem_blackNodes_iff_notMem_redNodes b).mp hb
  change toLex (decide (b ∈ redNodes V), toLex b.1) < toLex (decide (r ∈ redNodes V), toLex r.1)
  rw [decide_eq_false hnb, decide_eq_true hr]
  exact Prod.Lex.left _ _ (by decide)

/-- Discrete HEDAC system matrix reindexed on `BlackRedNode V` so that all Black nodes precede all
Red nodes. -/
noncomputable def hedacMatrixBR {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (α : ℝ) :
    Matrix (BlackRedNode V) (BlackRedNode V) ℝ :=
  (hedacMatrix G α).submatrix blackRedNodeEquiv.symm blackRedNodeEquiv.symm

/-- Definitional formula for `hedacMatrixBR`. -/
theorem hedacMatrixBR_def {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (α : ℝ) :
    hedacMatrixBR G α =
      (hedacMatrix G α).submatrix blackRedNodeEquiv.symm blackRedNodeEquiv.symm := by rfl

/-- Entrywise evaluation of `hedacMatrixBR`. -/
@[simp]
theorem hedacMatrixBR_apply {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (α : ℝ)
    (i j : BlackRedNode V) :
    hedacMatrixBR G α i j =
      hedacMatrix G α (blackRedNodeEquiv.symm i) (blackRedNodeEquiv.symm j) := by rfl

private lemma hedacMatrixBR_diag_ne_zero {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) {α : ℝ}
    (hα : 0 < α) (i : BlackRedNode V) : hedacMatrixBR G α i i ≠ 0 := by
  rw [hedacMatrixBR_apply, hedacMatrix_apply_diag]
  exact (hedacDiag_pos G hα (blackRedNodeEquiv.symm i)).ne'

private lemma strictLowerNegPart_hedacMatrixBR_black {V : Finset (ℤ × ℤ)} {G : SimpleGraph V}
    (hG : IsGridMaze G) (α : ℝ) {v : V} (hv : v ∈ blackNodes V) (j : BlackRedNode V) :
    (hedacMatrixBR G α).strictLowerNegPart (blackRedNodeEquiv v) j = 0 := by
  rw [Matrix.strictLowerNegPart_apply]
  split_ifs with hlt
  · let w : V := blackRedNodeEquiv.symm j
    rw [show j = blackRedNodeEquiv w from (blackRedNodeEquiv.apply_symm_apply j).symm] at hlt
    have hw_black : w ∈ blackNodes V := by
      by_contra hw_nb
      exact lt_asymm hlt (blackRedNodeEquiv_lt_of_black_of_red hv
        ((mem_redNodes_iff_notMem_blackNodes w).mpr hw_nb))
    have hne : v ≠ w := fun hvw ↦ lt_irrefl _ (hvw ▸ hlt)
    rw [hedacMatrixBR_apply, Equiv.symm_apply_apply, hedacMatrix_apply_of_ne G α hne,
      neumannWeight_eq_zero_of_mem_blackNodes hG hv hw_black]
    simp
  · rfl

private lemma strictUpperNegPart_hedacMatrixBR_black {V : Finset (ℤ × ℤ)} {G : SimpleGraph V}
    (hG : IsGridMaze G) (α : ℝ) {v : V} (hv : v ∈ blackNodes V) (w : V) :
    (hedacMatrixBR G α).strictUpperNegPart (blackRedNodeEquiv v) (blackRedNodeEquiv w) =
      (neumannWeight G v w.1 : ℝ) := by
  rw [Matrix.strictUpperNegPart_apply]
  by_cases hw : w ∈ blackNodes V
  · rw [neumannWeight_eq_zero_of_mem_blackNodes hG hv hw]
    split_ifs with hlt
    · have hne : v ≠ w := fun hvw ↦ lt_irrefl _ (hvw ▸ hlt)
      rw [hedacMatrixBR_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        hedacMatrix_apply_of_ne G α hne, neumannWeight_eq_zero_of_mem_blackNodes hG hv hw]
      simp
    · simp
  · have hlt := blackRedNodeEquiv_lt_of_black_of_red hv
      ((mem_redNodes_iff_notMem_blackNodes w).mpr hw)
    have hne : v ≠ w := fun hvw ↦ hw (hvw ▸ hv)
    simp only [hlt, ↓reduceIte, hedacMatrixBR_apply, Equiv.symm_apply_apply,
      hedacMatrix_apply_of_ne G α hne, neg_neg]

private lemma strictUpperNegPart_hedacMatrixBR_red {V : Finset (ℤ × ℤ)} {G : SimpleGraph V}
    (hG : IsGridMaze G) (α : ℝ) {v : V} (hv : v ∈ redNodes V) (j : BlackRedNode V) :
    (hedacMatrixBR G α).strictUpperNegPart (blackRedNodeEquiv v) j = 0 := by
  rw [Matrix.strictUpperNegPart_apply]
  split_ifs with hlt
  · let w : V := blackRedNodeEquiv.symm j
    rw [show j = blackRedNodeEquiv w from (blackRedNodeEquiv.apply_symm_apply j).symm] at hlt
    have hw_red : w ∈ redNodes V := by
      by_contra hw_nr
      exact lt_asymm hlt (blackRedNodeEquiv_lt_of_black_of_red
        ((mem_blackNodes_iff_notMem_redNodes w).mpr hw_nr) hv)
    have hne : v ≠ w := fun hvw ↦ lt_irrefl _ (hvw ▸ hlt)
    rw [hedacMatrixBR_apply, Equiv.symm_apply_apply, hedacMatrix_apply_of_ne G α hne,
      neumannWeight_eq_zero_of_mem_redNodes hG hv hw_red]
    simp
  · rfl

private lemma strictLowerNegPart_hedacMatrixBR_red {V : Finset (ℤ × ℤ)} {G : SimpleGraph V}
    (hG : IsGridMaze G) (α : ℝ) {v : V} (hv : v ∈ redNodes V) (w : V) :
    (hedacMatrixBR G α).strictLowerNegPart (blackRedNodeEquiv v) (blackRedNodeEquiv w) =
      (neumannWeight G v w.1 : ℝ) := by
  rw [Matrix.strictLowerNegPart_apply]
  by_cases hw : w ∈ redNodes V
  · rw [neumannWeight_eq_zero_of_mem_redNodes hG hv hw]
    split_ifs with hlt
    · have hne : v ≠ w := fun hvw ↦ lt_irrefl _ (hvw ▸ hlt)
      rw [hedacMatrixBR_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        hedacMatrix_apply_of_ne G α hne, neumannWeight_eq_zero_of_mem_redNodes hG hv hw]
      simp
    · simp
  · have hlt := blackRedNodeEquiv_lt_of_black_of_red
      ((mem_blackNodes_iff_notMem_redNodes w).mpr hw) hv
    have hne : v ≠ w := fun hvw ↦ hw (hvw ▸ hv)
    simp only [hlt, ↓reduceIte, hedacMatrixBR_apply, Equiv.symm_apply_apply,
      hedacMatrix_apply_of_ne G α hne, neg_neg]

private lemma smul_diagPart_mulVec_apply {I : Type*} [Fintype I] [DecidableEq I]
    (c : ℝ) (A : Matrix I I ℝ) (x : I → ℝ) (i : I) :
    ((c • A.diagPart) *ᵥ x) i = c * A i i * x i := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
  · simp [Matrix.diagPart_apply_eq, mul_assoc]
  · intro j _ hji; simp [Matrix.diagPart_apply_ne A hji.symm]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private lemma hedacMatrixBR_mulVec_comp {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (α : ℝ)
    (u : V → ℝ) (i : BlackRedNode V) :
    (hedacMatrixBR G α *ᵥ (u ∘ blackRedNodeEquiv.symm)) i =
      (hedacMatrix G α *ᵥ u) (blackRedNodeEquiv.symm i) := by
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, ← blackRedNodeEquiv.symm.sum_comp]
  rfl

/-- Transporting the two-stage Black-Red SOR sweep `hedacBRSORStep G α ω s u` along
`blackRedNodeEquiv` agrees identically with the canonical stationary SOR splitting step
`Matrix.splittingStep ((hedacMatrixBR G α).sorM ω) ((hedacMatrixBR G α).sorN ω)`. -/
theorem hedacBRSORStep_eq_splittingStep_sor {V : Finset (ℤ × ℤ)} {G : SimpleGraph V}
    (hG : IsGridMaze G) {α ω : ℝ} (hα : 0 < α) (hω : ω ≠ 0) (s u : V → ℝ) :
    hedacBRSORStep G α ω s u ∘ blackRedNodeEquiv.symm =
      Matrix.splittingStep ((hedacMatrixBR G α).sorM ω) ((hedacMatrixBR G α).sorN ω)
        (s ∘ blackRedNodeEquiv.symm) (u ∘ blackRedNodeEquiv.symm) := by
  let M := (hedacMatrixBR G α).sorM ω
  let N := (hedacMatrixBR G α).sorN ω
  let y := hedacBRSORStep G α ω s u
  have hsplit : (hedacMatrixBR G α).IsMatrixSplitting M N :=
    Matrix.isMatrixSplitting_sor (hedacMatrixBR_diag_ne_zero G hα) hω
  have hdet : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hsplit.isUnit
  suffices hMy : M *ᵥ (y ∘ blackRedNodeEquiv.symm) =
      N *ᵥ (u ∘ blackRedNodeEquiv.symm) + (s ∘ blackRedNodeEquiv.symm) by
    rw [Matrix.splittingStep_def, ← hMy, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet,
      Matrix.one_mulVec]
  ext i
  let v : V := blackRedNodeEquiv.symm i
  rw [show i = blackRedNodeEquiv v from (blackRedNodeEquiv.apply_symm_apply i).symm]
  have hD_ne : (neumannDegree G v : ℝ) + α ≠ 0 := (hedacDiag_pos G hα v).ne'
  change (M *ᵥ (y ∘ blackRedNodeEquiv.symm)) (blackRedNodeEquiv v) =
    (N *ᵥ (u ∘ blackRedNodeEquiv.symm)) (blackRedNodeEquiv v) + s v
  rw [show M = ω⁻¹ • (hedacMatrixBR G α).diagPart - (hedacMatrixBR G α).strictLowerNegPart from
      Matrix.sorM_def _ _,
    show N = (ω⁻¹ - 1) • (hedacMatrixBR G α).diagPart +
      (hedacMatrixBR G α).strictUpperNegPart from Matrix.sorN_def _ _,
    Matrix.sub_mulVec, Matrix.add_mulVec, Pi.sub_apply, Pi.add_apply,
    smul_diagPart_mulVec_apply, smul_diagPart_mulVec_apply, hedacMatrixBR_apply,
    Function.comp_apply, Function.comp_apply, Equiv.symm_apply_apply, hedacMatrix_apply_diag]
  by_cases hv : v ∈ blackNodes V
  · have hL_zero : ((hedacMatrixBR G α).strictLowerNegPart *ᵥ (y ∘ blackRedNodeEquiv.symm))
        (blackRedNodeEquiv v) = 0 := by
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [strictLowerNegPart_hedacMatrixBR_black hG α hv j, zero_mul]
    have hU_sum : ((hedacMatrixBR G α).strictUpperNegPart *ᵥ (u ∘ blackRedNodeEquiv.symm))
        (blackRedNodeEquiv v) = ∑ w : V, (neumannWeight G v w.1 : ℝ) * u w := by
      rw [Matrix.mulVec, dotProduct, ← blackRedNodeEquiv.sum_comp]
      exact Finset.sum_congr rfl fun w _ ↦ by
        rw [strictUpperNegPart_hedacMatrixBR_black hG α hv w, Function.comp_apply,
          Equiv.symm_apply_apply]
    rw [hL_zero, hU_sum, sub_zero,
      show y v = _ from hedacBRSORStep_apply_black G α ω s u hv]
    field_simp [hω, hD_ne]; ring
  · have hv_red : v ∈ redNodes V := (mem_redNodes_iff_notMem_blackNodes v).mpr hv
    have hU_zero : ((hedacMatrixBR G α).strictUpperNegPart *ᵥ (u ∘ blackRedNodeEquiv.symm))
        (blackRedNodeEquiv v) = 0 := by
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [strictUpperNegPart_hedacMatrixBR_red hG α hv_red j, zero_mul]
    have hL_sum : ((hedacMatrixBR G α).strictLowerNegPart *ᵥ (y ∘ blackRedNodeEquiv.symm))
        (blackRedNodeEquiv v) = ∑ w : V, (neumannWeight G v w.1 : ℝ) * y w := by
      rw [Matrix.mulVec, dotProduct, ← blackRedNodeEquiv.sum_comp]
      exact Finset.sum_congr rfl fun w _ ↦ by
        rw [strictLowerNegPart_hedacMatrixBR_red hG α hv_red w, Function.comp_apply,
          Equiv.symm_apply_apply]
    rw [hU_zero, hL_sum, add_zero,
      show y v = _ from hedacBRSORStep_apply_red hG α ω s u hv_red]
    field_simp [hω, hD_ne]; ring

/-- For positive cooling parameter `0 < α` and nonzero relaxation parameter `ω ≠ 0`, fixed points
of `hedacBRSORStep G α ω s` coincide with exact solutions of `hedacMatrix G α *ᵥ u = s`. -/
theorem hedacBRSORStep_fixed_iff {V : Finset (ℤ × ℤ)} {G : SimpleGraph V} (hG : IsGridMaze G)
    {α ω : ℝ} (hα : 0 < α) (hω : ω ≠ 0) (s u : V → ℝ) :
    hedacBRSORStep G α ω s u = u ↔ hedacMatrix G α *ᵥ u = s := by
  have hsplit := Matrix.isMatrixSplitting_sor (hedacMatrixBR_diag_ne_zero G hα) hω
  have hcomp_iff : hedacBRSORStep G α ω s u = u ↔
      hedacBRSORStep G α ω s u ∘ blackRedNodeEquiv.symm = u ∘ blackRedNodeEquiv.symm :=
    ⟨fun h ↦ by rw [h], fun h ↦ funext fun v ↦ by simpa using congr_fun h (blackRedNodeEquiv v)⟩
  rw [hcomp_iff, hedacBRSORStep_eq_splittingStep_sor hG hα hω s u,
    Matrix.splittingStep_fixed_iff hsplit]
  refine ⟨fun h ↦ funext fun v ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩
  · have hv := congr_fun h (blackRedNodeEquiv v)
    rw [hedacMatrixBR_mulVec_comp] at hv; simpa using hv
  · rw [hedacMatrixBR_mulVec_comp, h]; rfl

/-- Kahan's necessary relaxation condition for Black-Red SOR on a nonempty maze domain: if the
spectral radius of the complexified Black-Red SOR iteration matrix is strictly less than `1`, then
the real relaxation parameter satisfies `0 < ω ∧ ω < 2`. -/
theorem mem_Ioo_zero_two_of_spectralRadius_hedacBRSOR_lt_one {V : Finset (ℤ × ℤ)} [Nonempty V]
    (G : SimpleGraph V) {α ω : ℝ} (hα : 0 < α)
    (hrho : spectralRadius ℂ (((hedacMatrixBR G α).map Complex.ofReal).sorMatrix (ω : ℂ)) < 1) :
    0 < ω ∧ ω < 2 := by
  refine Matrix.mem_Ioo_zero_two_of_spectralRadius_sorMatrix_lt_one (fun i ↦ ?_) hrho
  rw [Matrix.map_apply, Complex.ofReal_ne_zero]
  exact hedacMatrixBR_diag_ne_zero G hα i

end MatrixSplittingEquivalence

section ContractionAndConvergence

/-- Explicit $\ell_\infty$ contraction factor $|1 - \omega| + \frac{4\omega}{4 + \alpha}$ for a
two-stage Black-Red SOR sweep on any orthogonal maze with cooling parameter `α` and relaxation
parameter `ω`. -/
noncomputable def brSorContractionFactor (α ω : ℝ) : ℝ :=
  |1 - ω| + 4 * ω / (4 + α)

/-- Definitional formula for `brSorContractionFactor`. -/
theorem brSorContractionFactor_def (α ω : ℝ) :
    brSorContractionFactor α ω = |1 - ω| + 4 * ω / (4 + α) := by rfl

/-- For every `0 < α`, the relaxation threshold `2 * (4 + α) / (8 + α)` strictly exceeds `1`, so
the guaranteed contraction interval `(0, 2 * (4 + α) / (8 + α))` genuinely includes
under-relaxation (`0 < ω < 1`), Gauss-Seidel (`ω = 1`), and strict over-relaxation (`1 < ω`). -/
theorem one_lt_brSorOmegaUpperBound {α : ℝ} (hα : 0 < α) :
    1 < 2 * (4 + α) / (8 + α) := by
  rw [lt_div_iff₀ (by linarith)]; linarith

/-- For `0 < α` and `0 < ω < 2 * (4 + α) / (8 + α)`, `brSorContractionFactor α ω` lies in
`[0, 1)`. -/
theorem brSorContractionFactor_lt_one {α ω : ℝ} (hα : 0 < α) (hω_pos : 0 < ω)
    (hω_hi : ω < 2 * (4 + α) / (8 + α)) :
    0 ≤ brSorContractionFactor α ω ∧ brSorContractionFactor α ω < 1 := by
  have h4α : 0 < 4 + α := by linarith
  have h8α : 0 < 8 + α := by linarith
  refine ⟨add_nonneg (abs_nonneg _) (div_nonneg (by linarith) h4α.le), ?_⟩
  rw [brSorContractionFactor_def]
  rcases le_or_gt ω 1 with hle | hgt
  · rw [abs_of_nonneg (by linarith)]
    have hdiv : 4 * ω / (4 + α) < ω := (div_lt_iff₀ h4α).mpr (by nlinarith)
    linarith
  · rw [abs_of_neg (by linarith)]
    have hmul : ω * (8 + α) < 2 * (4 + α) := (lt_div_iff₀ h8α).mp hω_hi
    have hdiv : 4 * ω / (4 + α) < 2 - ω := (div_lt_iff₀ h4α).mpr (by nlinarith)
    linarith

private lemma degree_contraction_le_brSorContractionFactor {α ω : ℝ} (hα : 0 < α)
    (hω_pos : 0 < ω) {d : ℕ} (hd : d ≤ 4) :
    |1 - ω| + ω * (d : ℝ) / ((d : ℝ) + α) ≤ brSorContractionFactor α ω := by
  rw [brSorContractionFactor_def]
  have hd_le : (d : ℝ) ≤ 4 := by exact_mod_cast hd
  have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hdiv : ω * (d : ℝ) / ((d : ℝ) + α) ≤ 4 * ω / (4 + α) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have hprod : 0 ≤ (4 - (d : ℝ)) * (ω * α) := mul_nonneg (by linarith) (mul_pos hω_pos hα).le
    linarith
  linarith

private lemma abs_sorStencil_sub_le {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) {α ω : ℝ}
    (hα : 0 < α) (hω_pos : 0 < ω) (s : V → ℝ) (v : V) {u₁ u₂ z₁ z₂ : V → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hu : |u₁ v - u₂ v| ≤ M)
    (hz : ∀ w : V, neumannWeight G v w.1 ≠ 0 → |z₁ w - z₂ w| ≤ M) :
    |(u₁ v + ω * (((∑ w : V, (neumannWeight G v w.1 : ℝ) * z₁ w) + s v) /
        ((neumannDegree G v : ℝ) + α) - u₁ v)) -
      (u₂ v + ω * (((∑ w : V, (neumannWeight G v w.1 : ℝ) * z₂ w) + s v) /
        ((neumannDegree G v : ℝ) + α) - u₂ v))| ≤
      brSorContractionFactor α ω * M := by
  let D : ℝ := (neumannDegree G v : ℝ)
  have hD_pos : 0 < D + α := hedacDiag_pos G hα v
  have hsum_sub : ∑ w : V, (neumannWeight G v w.1 : ℝ) * (z₁ w - z₂ w) =
      (∑ w : V, (neumannWeight G v w.1 : ℝ) * z₁ w) -
        ∑ w : V, (neumannWeight G v w.1 : ℝ) * z₂ w := by
    simp_rw [mul_sub]; exact Finset.sum_sub_distrib _ _
  have hrewrite :
      (u₁ v + ω * (((∑ w : V, (neumannWeight G v w.1 : ℝ) * z₁ w) + s v) / (D + α) - u₁ v)) -
        (u₂ v + ω * (((∑ w : V, (neumannWeight G v w.1 : ℝ) * z₂ w) + s v) / (D + α) - u₂ v)) =
      (1 - ω) * (u₁ v - u₂ v) +
        ω * (∑ w : V, (neumannWeight G v w.1 : ℝ) * (z₁ w - z₂ w)) / (D + α) := by
    rw [hsum_sub]; field_simp [hD_pos.ne']; ring
  have hsum_abs : |∑ w : V, (neumannWeight G v w.1 : ℝ) * (z₁ w - z₂ w)| ≤ D * M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hle : ∑ w : V, |(neumannWeight G v w.1 : ℝ) * (z₁ w - z₂ w)| ≤
        ∑ w : V, (neumannWeight G v w.1 : ℝ) * M := by
      refine Finset.sum_le_sum fun w _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      by_cases hw0 : neumannWeight G v w.1 = 0
      · simp [hw0]
      · exact mul_le_mul_of_nonneg_left (hz w hw0) (Nat.cast_nonneg _)
    rw [← Finset.sum_mul, ← Nat.cast_sum, sum_univ_neumannWeight_eq_neumannDegree] at hle
    exact hle
  have hterm2 :
      |ω * (∑ w : V, (neumannWeight G v w.1 : ℝ) * (z₁ w - z₂ w)) / (D + α)| ≤
        (ω * D / (D + α)) * M := by
    rw [abs_div, abs_mul, abs_of_pos hω_pos, abs_of_pos hD_pos]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_abs hω_pos.le)
      hD_pos.le).trans_eq (by ring)
  rw [hrewrite]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left hu (abs_nonneg _)) hterm2).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right
    (degree_contraction_le_brSorContractionFactor hα hω_pos (neumannDegree_le_four G v)) hM

/-- Explicit $\ell_\infty$ contraction bound for Black-Red SOR: for `0 < α` and
`0 < ω < 2 * (4 + α) / (8 + α)`, `hedacBRSORStep G α ω s` is Lipschitz contractive in the
supremum norm with constant `brSorContractionFactor α ω < 1`. -/
theorem norm_hedacBRSORStep_sub_le {V : Finset (ℤ × ℤ)} {G : SimpleGraph V} (hG : IsGridMaze G)
    {α ω : ℝ} (hα : 0 < α) (hω_pos : 0 < ω) (hω_hi : ω < 2 * (4 + α) / (8 + α))
    (s u₁ u₂ : V → ℝ) :
    ‖hedacBRSORStep G α ω s u₁ - hedacBRSORStep G α ω s u₂‖ ≤
      brSorContractionFactor α ω * ‖u₁ - u₂‖ := by
  have hρ := brSorContractionFactor_lt_one hα hω_pos hω_hi
  have hM_nonneg : 0 ≤ ‖u₁ - u₂‖ := norm_nonneg _
  have hu_le : ∀ w : V, |u₁ w - u₂ w| ≤ ‖u₁ - u₂‖ := fun w ↦ by
    simpa [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (u₁ - u₂) w
  have hblack_le : ∀ b ∈ blackNodes V,
      |hedacBRSORStep G α ω s u₁ b - hedacBRSORStep G α ω s u₂ b| ≤
        brSorContractionFactor α ω * ‖u₁ - u₂‖ := fun b hb ↦ by
    rw [hedacBRSORStep_apply_black G α ω s u₁ hb, hedacBRSORStep_apply_black G α ω s u₂ hb]
    exact abs_sorStencil_sub_le G hα hω_pos s b hM_nonneg (hu_le b) fun w _ ↦ hu_le w
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hρ.1 hM_nonneg)]
  intro v
  rw [Pi.sub_apply, Real.norm_eq_abs]
  by_cases hv : v ∈ blackNodes V
  · exact hblack_le v hv
  · have hv_red : v ∈ redNodes V := (mem_redNodes_iff_notMem_blackNodes v).mpr hv
    rw [hedacBRSORStep_apply_red hG α ω s u₁ hv_red,
      hedacBRSORStep_apply_red hG α ω s u₂ hv_red]
    refine abs_sorStencil_sub_le G hα hω_pos s v hM_nonneg (hu_le v) fun w hw_ne ↦ ?_
    have hw_nr : w ∉ redNodes V := fun hr ↦
      hw_ne (neumannWeight_eq_zero_of_mem_redNodes hG hv_red hr)
    exact (hblack_le w ((mem_blackNodes_iff_notMem_redNodes w).mpr hw_nr)).trans
      (mul_le_of_le_one_left hM_nonneg hρ.2.le)

private lemma isStrictlyRowDiagDominant_hedacMatrix_aux {V : Finset (ℤ × ℤ)} (G : SimpleGraph V)
    {α : ℝ} (hα : 0 < α) : (hedacMatrix G α).IsStrictlyRowDiagDominant := by
  rw [Matrix.isStrictlyRowDiagDominant_iff]
  intro v
  rw [hedacMatrix_apply_diag, Real.norm_eq_abs, abs_of_pos (hedacDiag_pos G hα v),
    Matrix.offDiagRowSum_def]
  have hoff : ∑ w ∈ Finset.univ.erase v, ‖hedacMatrix G α v w‖ = (neumannDegree G v : ℝ) := by
    rw [← sum_univ_neumannWeight_eq_neumannDegree G v, Nat.cast_sum,
      ← Finset.add_sum_erase Finset.univ (fun w : V ↦ (neumannWeight G v w.1 : ℝ))
        (Finset.mem_univ v), neumannWeight_self, Nat.cast_zero, zero_add]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [hedacMatrix_apply_of_ne G α (Finset.ne_of_mem_erase hw).symm, norm_neg,
      Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  linarith [hoff]

/-- Global convergence of Black-Red SOR: for `0 < α`, `0 < ω < 2 * (4 + α) / (8 + α)`, and any
source `s : V → ℝ` and initial vector `u₀ : V → ℝ`, the iterates `(hedacBRSORStep G α ω s)^[r] u₀`
converge as `r → ∞` to the unique solution `(hedacMatrix G α)⁻¹ *ᵥ s` of the discrete HEDAC
system. -/
theorem hedacBRSORStep_tendsto {V : Finset (ℤ × ℤ)} {G : SimpleGraph V} (hG : IsGridMaze G)
    {α ω : ℝ} (hα : 0 < α) (hω_pos : 0 < ω) (hω_hi : ω < 2 * (4 + α) / (8 + α))
    (s u₀ : V → ℝ) :
    Filter.Tendsto (fun r : ℕ ↦ (hedacBRSORStep G α ω s)^[r] u₀)
      Filter.atTop (nhds ((hedacMatrix G α)⁻¹ *ᵥ s)) := by
  let u_star : V → ℝ := (hedacMatrix G α)⁻¹ *ᵥ s
  let ρ : ℝ := brSorContractionFactor α ω
  have hρ := brSorContractionFactor_lt_one hα hω_pos hω_hi
  have hA_det : IsUnit (hedacMatrix G α).det :=
    (hedacMatrix G α).isUnit_iff_isUnit_det.mp
      (isStrictlyRowDiagDominant_hedacMatrix_aux G hα).isUnit
  have hAu : hedacMatrix G α *ᵥ u_star = s := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA_det, Matrix.one_mulVec]
  have hfix : hedacBRSORStep G α ω s u_star = u_star :=
    (hedacBRSORStep_fixed_iff hG hα hω_pos.ne' s u_star).mpr hAu
  have herr : ∀ r : ℕ, ‖(hedacBRSORStep G α ω s)^[r] u₀ - u_star‖ ≤ ρ ^ r * ‖u₀ - u_star‖ := by
    intro r; induction r with
    | zero => simp
    | succ r ih =>
      have hstep : (hedacBRSORStep G α ω s)^[r + 1] u₀ - u_star =
          hedacBRSORStep G α ω s ((hedacBRSORStep G α ω s)^[r] u₀) -
            hedacBRSORStep G α ω s u_star := by rw [Function.iterate_succ_apply', hfix]
      rw [hstep, pow_succ', mul_assoc]
      exact (norm_hedacBRSORStep_sub_le hG hα hω_pos hω_hi s _ _).trans
        (mul_le_mul_of_nonneg_left ih hρ.1)
  have hpow : Filter.Tendsto (fun r : ℕ ↦ ρ ^ r * ‖u₀ - u_star‖) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1 hρ.2).mul_const ‖u₀ - u_star‖
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) herr hpow)

end ContractionAndConvergence

end Papers.arxiv_2310_02121
