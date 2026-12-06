module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Ghodousian, Mahdi Mollakazemiha,
   "Solving linear objective optimization problem subjected to novel max-min fuzzy relational
   equalities as a generalization of the vertex cover problem", arXiv:2309.12185,
   https://arxiv.org/abs/2309.12185v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2309_12185.FeasibleRegion

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.NormNum

/-!
# Linear Objective Optimization and Binary Optimality for Novel Max-Min Fuzzy Relational Equalities

This module formalizes global linear objective minimization and maximization over the feasible
region $S(\mathbf{A}, \mathbf{b}) = \{x \in [0, 1]^n \mid \mathbf{A} \otimes \mathbf{x} =
\mathbf{b}\}$ of novel max-min fuzzy relational equalities, candidate cell-extreme vectors indexed
by admissible selection triples, general existence of global optimal solutions, and binary
optimality when $\mathbf{b} = \mathbf{0}$, under standard Lean axioms.

## Main declarations

* `IsGlobalMin`, `IsGlobalMax`: global optimality predicates for minimizing or maximizing
  $\mathbf{c}^T \mathbf{x}$ over $S(\mathbf{A}, \mathbf{b})$, with `IsLeast` / `IsGreatest`
  characterizations and sign-duality `isGlobalMax_iff_isGlobalMin_neg`.
* `posObjSet`, `negObjSet`: nonnegative and negative objective index sets $J^+ = \{j \mid c_j \ge
  0\}$ and $J^- = \{j \mid c_j < 0\}$.
* `minCandidateVec`, `maxCandidateVec`: cell-extreme candidate vectors $\mathbf{x}_e$ associated
  with a selection triple $e = (\underline{e}, e', e'')$ for minimization and maximization.
* `dotProduct_minCandidateVec_le_of_mem_Icc`, `isGlobalMin_minCandidateVec`,
  `exists_admissibleTriple_isGlobalMin`: cell lower bound, reduction of global minimization to
  finite minimization over $T$, and unconditional existence of a global minimum whenever
  $S(\mathbf{A}, \mathbf{b}) \neq \varnothing$.
* `le_dotProduct_maxCandidateVec_of_mem_Icc`, `isGlobalMax_maxCandidateVec`,
  `exists_admissibleTriple_isGlobalMax`: cell upper bound, reduction of global maximization to
  finite maximization over $T$, and existence of a global maximum.
* `zero_mem_feasibleSet_zero`, `tripleLowerVec_zero`, `tripleUpperVec_zero_apply_eq_zero_or_one`,
  `exists_binary_isGlobalMin_zero`, `exists_binary_isGlobalMax_zero`: zero-right-hand-side
  structure and unconditional existence of $\{0, 1\}$-valued global optimal solutions for all
  objective vectors $\mathbf{c} \in \mathbb{R}^n$.
* `apply_eq_zero_or_one_of_isGlobalMin`, `apply_eq_zero_or_one_of_isGlobalMax`,
  `theorem5_counterexample`, `corollary8_counterexample`: sharp binary-optimality theorems for all
  global optima under $c_j \neq 0$, together with explicit $2 \times 2$ counterexamples when a
  coordinate of $\mathbf{c}$ vanishes.

## Source correspondence

* Section 1 (existence of global optimal solutions in the general case) and Section 4,
  Definition 12 and Theorem 4: `IsGlobalMin`, `posObjSet`, `negObjSet`, `minCandidateVec`,
  `dotProduct_minCandidateVec_le_of_mem_Icc`, `isGlobalMin_minCandidateVec`,
  `isGlobalMin_minCandidateVec_iff`,
  `isLeast_image_admissibleTripleSet_iff_isLeast_image_feasibleSet`,
  `exists_admissibleTriple_isGlobalMin`.
* Section 4, Corollary 7: `IsGlobalMax`, `maxCandidateVec`,
  `maxCandidateVec_eq_tripleUpperVec_of_nonneg`, `le_dotProduct_maxCandidateVec_of_mem_Icc`,
  `isGlobalMax_maxCandidateVec`, `isGlobalMax_maxCandidateVec_iff`,
  `isGreatest_image_admissibleTripleSet_iff_isGreatest_image_feasibleSet`,
  `exists_admissibleTriple_isGlobalMax`.
* Section 4, Theorem 5 and Corollary 8: `exists_binary_isGlobalMin_zero`,
  `exists_binary_isGlobalMax_zero`, `apply_eq_zero_or_one_of_isGlobalMin_of_ne_zero`,
  `apply_eq_zero_or_one_of_isGlobalMin`, `apply_eq_zero_or_one_of_isGlobalMax_of_ne_zero`,
  `apply_eq_zero_or_one_of_isGlobalMax`.

## Formalization Notes

* In Section 4, Theorem 5 and Corollary 8 (`arXiv:2309.12185v1`), the text asserts for arbitrary
  $\mathbf{c} \in \mathbb{R}^n$ (where Definition 12 sets $J^+ = \{j \mid c_j \ge 0\}$) that when
  $A_{ij} \in \{0, 1\}$ and $\mathbf{b} = \mathbf{0}$, every optimal solution $\mathbf{x}^*$ has
  binary coordinates $x_j^* \in \{0, 1\}$. In the last sentence of the proof of Theorem 5,
  replacing $x_{j_0}^*$ by $0$ for $j_0 \in J^+$ strictly decreases $\mathbf{c}^T \mathbf{x}$ only
  when $c_{j_0} > 0$; when $c_{j_0} = 0$, the objective value is unchanged and non-binary optimal
  solutions can occur (see `theorem5_counterexample` and `corollary8_counterexample`). Every
  candidate solution $\mathbf{x}_e$ remains binary for all $\mathbf{c} \in \mathbb{R}^n$
  (`exists_binary_isGlobalMin_zero`, `exists_binary_isGlobalMax_zero`), and all optimal solutions
  are binary whenever $c_j \neq 0$ for all $j$ (`apply_eq_zero_or_one_of_isGlobalMin`,
  `apply_eq_zero_or_one_of_isGlobalMax`).
-/

public section

namespace Papers.arxiv_2309_12185

/-! ### Global linear objective optimality predicates and coefficient sign sets -/

section LinearObjectiveAndSignSets

section OptimalityPredicates

variable {n : ℕ} [NeZero n]

/-- A vector $x^* \in \mathbb{R}^n$ is a global minimum of the linear objective
$\mathbf{c}^T \mathbf{x}$ over the feasible set $S(\mathbf{A}, \mathbf{b})$ if
$x^* \in S(\mathbf{A}, \mathbf{b})$ and $\mathbf{c}^T x^* \le \mathbf{c}^T x$ for every
$x \in S(\mathbf{A}, \mathbf{b})$. -/
def IsGlobalMin (A : Matrix (Fin n) (Fin n) ℝ) (b c xStar : Fin n → ℝ) : Prop :=
  xStar ∈ feasibleSet A b ∧ ∀ x ∈ feasibleSet A b, c ⬝ᵥ xStar ≤ c ⬝ᵥ x

theorem isGlobalMin_def (A : Matrix (Fin n) (Fin n) ℝ) (b c xStar : Fin n → ℝ) :
    IsGlobalMin A b c xStar =
      (xStar ∈ feasibleSet A b ∧ ∀ x ∈ feasibleSet A b, c ⬝ᵥ xStar ≤ c ⬝ᵥ x) := by rfl

@[simp, grind =]
theorem isGlobalMin_iff {A : Matrix (Fin n) (Fin n) ℝ} {b c xStar : Fin n → ℝ} :
    IsGlobalMin A b c xStar ↔
      xStar ∈ feasibleSet A b ∧ ∀ x ∈ feasibleSet A b, c ⬝ᵥ xStar ≤ c ⬝ᵥ x := by rfl

/-- Every global minimum belongs to the feasible set $S(\mathbf{A}, \mathbf{b})$. -/
theorem IsGlobalMin.mem_feasibleSet {A : Matrix (Fin n) (Fin n) ℝ} {b c xStar : Fin n → ℝ}
    (h : IsGlobalMin A b c xStar) : xStar ∈ feasibleSet A b := h.1

/-- Objective lower-bound inequality for a global minimum on $S(\mathbf{A}, \mathbf{b})$. -/
theorem IsGlobalMin.dotProduct_le {A : Matrix (Fin n) (Fin n) ℝ} {b c xStar x : Fin n → ℝ}
    (h : IsGlobalMin A b c xStar) (hx : x ∈ feasibleSet A b) : c ⬝ᵥ xStar ≤ c ⬝ᵥ x := h.2 x hx

/-- Any two global minima of the same problem achieve the same optimal objective value. -/
theorem IsGlobalMin.dotProduct_eq {A : Matrix (Fin n) (Fin n) ℝ} {b c x₁ x₂ : Fin n → ℝ}
    (h₁ : IsGlobalMin A b c x₁) (h₂ : IsGlobalMin A b c x₂) : c ⬝ᵥ x₁ = c ⬝ᵥ x₂ :=
  le_antisymm (h₁.dotProduct_le h₂.mem_feasibleSet) (h₂.dotProduct_le h₁.mem_feasibleSet)

/-- Any feasible point whose objective value does not exceed that of a global minimum is itself a
global minimum. -/
theorem IsGlobalMin.of_dotProduct_le {A : Matrix (Fin n) (Fin n) ℝ} {b c x₁ x₂ : Fin n → ℝ}
    (h₁ : IsGlobalMin A b c x₁) (hx₂ : x₂ ∈ feasibleSet A b) (hle : c ⬝ᵥ x₂ ≤ c ⬝ᵥ x₁) :
    IsGlobalMin A b c x₂ :=
  ⟨hx₂, fun _ hx ↦ hle.trans (h₁.dotProduct_le hx)⟩

/-- Characterization of `IsGlobalMin` via `IsLeast` on the image of $S(\mathbf{A}, \mathbf{b})$
under $\mathbf{x} \mapsto \mathbf{c}^T \mathbf{x}$. -/
theorem isGlobalMin_iff_mem_and_isLeast_image {A : Matrix (Fin n) (Fin n) ℝ}
    {b c xStar : Fin n → ℝ} :
    IsGlobalMin A b c xStar ↔
      xStar ∈ feasibleSet A b ∧ IsLeast ((c ⬝ᵥ ·) '' feasibleSet A b) (c ⬝ᵥ xStar) := by
  rw [isGlobalMin_iff]
  refine ⟨fun ⟨hx, hle⟩ ↦ ⟨hx, ⟨⟨xStar, hx, rfl⟩, ?_⟩⟩,
    fun ⟨hx, ⟨_, hlb⟩⟩ ↦ ⟨hx, fun x hx' ↦ hlb ⟨x, hx', rfl⟩⟩⟩
  rintro _ ⟨x, hx', rfl⟩
  exact hle x hx'

/-- For a feasible vector $x^* \in S(\mathbf{A}, \mathbf{b})$, global minimality is equivalent to
$\mathbf{c}^T x^*$ being the least element of $\{\mathbf{c}^T x \mid x \in S(\mathbf{A},
\mathbf{b})\}$. -/
theorem isGlobalMin_iff_isLeast_image {A : Matrix (Fin n) (Fin n) ℝ} {b c xStar : Fin n → ℝ}
    (hxStar : xStar ∈ feasibleSet A b) :
    IsGlobalMin A b c xStar ↔ IsLeast ((c ⬝ᵥ ·) '' feasibleSet A b) (c ⬝ᵥ xStar) := by
  rw [isGlobalMin_iff_mem_and_isLeast_image, and_iff_right hxStar]

/-- A vector $x^* \in \mathbb{R}^n$ is a global maximum of the linear objective
$\mathbf{c}^T \mathbf{x}$ over the feasible set $S(\mathbf{A}, \mathbf{b})$ if
$x^* \in S(\mathbf{A}, \mathbf{b})$ and $\mathbf{c}^T x \le \mathbf{c}^T x^*$ for every
$x \in S(\mathbf{A}, \mathbf{b})$. -/
def IsGlobalMax (A : Matrix (Fin n) (Fin n) ℝ) (b c xStar : Fin n → ℝ) : Prop :=
  xStar ∈ feasibleSet A b ∧ ∀ x ∈ feasibleSet A b, c ⬝ᵥ x ≤ c ⬝ᵥ xStar

theorem isGlobalMax_def (A : Matrix (Fin n) (Fin n) ℝ) (b c xStar : Fin n → ℝ) :
    IsGlobalMax A b c xStar =
      (xStar ∈ feasibleSet A b ∧ ∀ x ∈ feasibleSet A b, c ⬝ᵥ x ≤ c ⬝ᵥ xStar) := by rfl

@[simp, grind =]
theorem isGlobalMax_iff {A : Matrix (Fin n) (Fin n) ℝ} {b c xStar : Fin n → ℝ} :
    IsGlobalMax A b c xStar ↔
      xStar ∈ feasibleSet A b ∧ ∀ x ∈ feasibleSet A b, c ⬝ᵥ x ≤ c ⬝ᵥ xStar := by rfl

/-- Every global maximum belongs to the feasible set $S(\mathbf{A}, \mathbf{b})$. -/
theorem IsGlobalMax.mem_feasibleSet {A : Matrix (Fin n) (Fin n) ℝ} {b c xStar : Fin n → ℝ}
    (h : IsGlobalMax A b c xStar) : xStar ∈ feasibleSet A b := h.1

/-- Objective upper-bound inequality for a global maximum on $S(\mathbf{A}, \mathbf{b})$. -/
theorem IsGlobalMax.le_dotProduct {A : Matrix (Fin n) (Fin n) ℝ} {b c xStar x : Fin n → ℝ}
    (h : IsGlobalMax A b c xStar) (hx : x ∈ feasibleSet A b) : c ⬝ᵥ x ≤ c ⬝ᵥ xStar := h.2 x hx

/-- Any two global maxima of the same problem achieve the same optimal objective value. -/
theorem IsGlobalMax.dotProduct_eq {A : Matrix (Fin n) (Fin n) ℝ} {b c x₁ x₂ : Fin n → ℝ}
    (h₁ : IsGlobalMax A b c x₁) (h₂ : IsGlobalMax A b c x₂) : c ⬝ᵥ x₁ = c ⬝ᵥ x₂ :=
  le_antisymm (h₂.le_dotProduct h₁.mem_feasibleSet) (h₁.le_dotProduct h₂.mem_feasibleSet)

/-- Any feasible point whose objective value is at least that of a global maximum is itself a
global maximum. -/
theorem IsGlobalMax.of_le_dotProduct {A : Matrix (Fin n) (Fin n) ℝ} {b c x₁ x₂ : Fin n → ℝ}
    (h₁ : IsGlobalMax A b c x₁) (hx₂ : x₂ ∈ feasibleSet A b) (hle : c ⬝ᵥ x₁ ≤ c ⬝ᵥ x₂) :
    IsGlobalMax A b c x₂ :=
  ⟨hx₂, fun _ hx ↦ (h₁.le_dotProduct hx).trans hle⟩

/-- Characterization of `IsGlobalMax` via `IsGreatest` on the image of $S(\mathbf{A}, \mathbf{b})$
under $\mathbf{x} \mapsto \mathbf{c}^T \mathbf{x}$. -/
theorem isGlobalMax_iff_mem_and_isGreatest_image {A : Matrix (Fin n) (Fin n) ℝ}
    {b c xStar : Fin n → ℝ} :
    IsGlobalMax A b c xStar ↔
      xStar ∈ feasibleSet A b ∧ IsGreatest ((c ⬝ᵥ ·) '' feasibleSet A b) (c ⬝ᵥ xStar) := by
  rw [isGlobalMax_iff]
  refine ⟨fun ⟨hx, hle⟩ ↦ ⟨hx, ⟨⟨xStar, hx, rfl⟩, ?_⟩⟩,
    fun ⟨hx, ⟨_, hub⟩⟩ ↦ ⟨hx, fun x hx' ↦ hub ⟨x, hx', rfl⟩⟩⟩
  rintro _ ⟨x, hx', rfl⟩
  exact hle x hx'

/-- For a feasible vector $x^* \in S(\mathbf{A}, \mathbf{b})$, global maximality is equivalent to
$\mathbf{c}^T x^*$ being the greatest element of $\{\mathbf{c}^T x \mid x \in S(\mathbf{A},
\mathbf{b})\}$. -/
theorem isGlobalMax_iff_isGreatest_image {A : Matrix (Fin n) (Fin n) ℝ} {b c xStar : Fin n → ℝ}
    (hxStar : xStar ∈ feasibleSet A b) :
    IsGlobalMax A b c xStar ↔ IsGreatest ((c ⬝ᵥ ·) '' feasibleSet A b) (c ⬝ᵥ xStar) := by
  rw [isGlobalMax_iff_mem_and_isGreatest_image, and_iff_right hxStar]

/-- Sign duality between maximization and minimization: maximizing $\mathbf{c}^T \mathbf{x}$ over
$S(\mathbf{A}, \mathbf{b})$ is equivalent to minimizing $(-\mathbf{c})^T \mathbf{x}$. -/
theorem isGlobalMax_iff_isGlobalMin_neg {A : Matrix (Fin n) (Fin n) ℝ} {b c xStar : Fin n → ℝ} :
    IsGlobalMax A b c xStar ↔ IsGlobalMin A b (-c) xStar := by
  simp only [isGlobalMax_iff, isGlobalMin_iff, neg_dotProduct, neg_le_neg_iff]

/-- Sign duality between minimization and maximization: minimizing $\mathbf{c}^T \mathbf{x}$ over
$S(\mathbf{A}, \mathbf{b})$ is equivalent to maximizing $(-\mathbf{c})^T \mathbf{x}$. -/
theorem isGlobalMin_iff_isGlobalMax_neg {A : Matrix (Fin n) (Fin n) ℝ} {b c xStar : Fin n → ℝ} :
    IsGlobalMin A b c xStar ↔ IsGlobalMax A b (-c) xStar := by
  rw [isGlobalMax_iff_isGlobalMin_neg, neg_neg]

end OptimalityPredicates

section SignSets

variable {n : ℕ}

/-- Nonnegative objective coefficient index set $J^+ = \{j \mid c_j \ge 0\}$. -/
def posObjSet (c : Fin n → ℝ) : Set (Fin n) := {j | 0 ≤ c j}

/-- Negative objective coefficient index set $J^- = \{j \mid c_j < 0\}$. -/
def negObjSet (c : Fin n → ℝ) : Set (Fin n) := {j | c j < 0}

theorem posObjSet_def (c : Fin n → ℝ) : posObjSet c = {j | 0 ≤ c j} := by rfl

theorem negObjSet_def (c : Fin n → ℝ) : negObjSet c = {j | c j < 0} := by rfl

@[simp, grind =]
theorem mem_posObjSet_iff {c : Fin n → ℝ} {j : Fin n} : j ∈ posObjSet c ↔ 0 ≤ c j := by rfl

@[simp, grind =]
theorem mem_negObjSet_iff {c : Fin n → ℝ} {j : Fin n} : j ∈ negObjSet c ↔ c j < 0 := by rfl

/-- The index sets $J^+$ and $J^-$ are disjoint. -/
theorem disjoint_posObjSet_negObjSet (c : Fin n → ℝ) : Disjoint (posObjSet c) (negObjSet c) :=
  Set.disjoint_left.mpr fun _ hpos hneg ↦ (mem_negObjSet_iff.mp hneg).not_ge
    (mem_posObjSet_iff.mp hpos)

/-- The index sets $J^+$ and $J^-$ partition the full variable index set. -/
theorem posObjSet_union_negObjSet (c : Fin n → ℝ) : posObjSet c ∪ negObjSet c = Set.univ := by
  ext j
  simp only [Set.mem_union, mem_posObjSet_iff, mem_negObjSet_iff, Set.mem_univ, iff_true]
  exact le_or_gt 0 (c j)

theorem compl_posObjSet (c : Fin n → ℝ) : (posObjSet c)ᶜ = negObjSet c := by
  ext j; simp

theorem compl_negObjSet (c : Fin n → ℝ) : (negObjSet c)ᶜ = posObjSet c := by
  ext j; simp

theorem posObjSet_of_nonneg {c : Fin n → ℝ} (hc : 0 ≤ c) : posObjSet c = Set.univ :=
  Set.eq_univ_of_forall fun j ↦ mem_posObjSet_iff.mpr (hc j)

theorem negObjSet_of_nonneg {c : Fin n → ℝ} (hc : 0 ≤ c) : negObjSet c = ∅ :=
  Set.eq_empty_of_forall_notMem fun j hj ↦ (mem_negObjSet_iff.mp hj).not_ge (hc j)

end SignSets

end LinearObjectiveAndSignSets

/-! ### Candidate extreme solutions and global minimization over admissible triples -/

section MinimizationCandidates

variable {n : ℕ}

/-- Candidate optimal vector $\mathbf{x}_e$ for minimization associated with a selection triple
$e = (\underline{e}, e', e'')$, choosing the combined lower bound on $J^+$ ($c_j \ge 0$) and the
combined upper bound on $J^-$ ($c_j < 0$). -/
noncomputable def minCandidateVec (A : Matrix (Fin n) (Fin n) ℝ) (b c : Fin n → ℝ)
    (e : SelectionTriple A b) : Fin n → ℝ :=
  fun j ↦ @ite ℝ (0 ≤ c j) (Classical.propDecidable _)
    (tripleLowerVec A b e j) (tripleUpperVec A b e j)

theorem minCandidateVec_def (A : Matrix (Fin n) (Fin n) ℝ) (b c : Fin n → ℝ)
    (e : SelectionTriple A b) :
    minCandidateVec A b c e = fun j ↦ @ite ℝ (0 ≤ c j) (Classical.propDecidable _)
      (tripleLowerVec A b e j) (tripleUpperVec A b e j) := by rfl

@[simp, grind =]
theorem minCandidateVec_apply (A : Matrix (Fin n) (Fin n) ℝ) (b c : Fin n → ℝ)
    (e : SelectionTriple A b) (j : Fin n) :
    minCandidateVec A b c e j = @ite ℝ (0 ≤ c j) (Classical.propDecidable _)
      (tripleLowerVec A b e j) (tripleUpperVec A b e j) := by rfl

theorem minCandidateVec_apply_of_nonneg {A : Matrix (Fin n) (Fin n) ℝ} {b c : Fin n → ℝ}
    {e : SelectionTriple A b} {j : Fin n} (hcj : 0 ≤ c j) :
    minCandidateVec A b c e j = tripleLowerVec A b e j := by simp [hcj]

theorem minCandidateVec_apply_of_mem_posObjSet {A : Matrix (Fin n) (Fin n) ℝ} {b c : Fin n → ℝ}
    {e : SelectionTriple A b} {j : Fin n} (hj : j ∈ posObjSet c) :
    minCandidateVec A b c e j = tripleLowerVec A b e j :=
  minCandidateVec_apply_of_nonneg (mem_posObjSet_iff.mp hj)

theorem minCandidateVec_apply_of_neg {A : Matrix (Fin n) (Fin n) ℝ} {b c : Fin n → ℝ}
    {e : SelectionTriple A b} {j : Fin n} (hcj : c j < 0) :
    minCandidateVec A b c e j = tripleUpperVec A b e j := by simp [not_le.mpr hcj]

theorem minCandidateVec_apply_of_mem_negObjSet {A : Matrix (Fin n) (Fin n) ℝ} {b c : Fin n → ℝ}
    {e : SelectionTriple A b} {j : Fin n} (hj : j ∈ negObjSet c) :
    minCandidateVec A b c e j = tripleUpperVec A b e j :=
  minCandidateVec_apply_of_neg (mem_negObjSet_iff.mp hj)

/-- When $\mathbf{c} \ge \mathbf{0}$, the minimization candidate $\mathbf{x}_e$ coincides with the
combined cell lower bound
$\max\{\underline{X}_1, \underline{X}_2, \underline{X}_3(\underline{e})\}$. -/
theorem minCandidateVec_eq_tripleLowerVec_of_nonneg {A : Matrix (Fin n) (Fin n) ℝ}
    {b c : Fin n → ℝ} (hc : 0 ≤ c) (e : SelectionTriple A b) :
    minCandidateVec A b c e = tripleLowerVec A b e := by
  ext j; exact minCandidateVec_apply_of_nonneg (hc j)

/-- When $c_j < 0$ for all $j$, the minimization candidate $\mathbf{x}_e$ coincides with the
combined cell upper bound $\min\{\overline{X}_1, \overline{X}_2(e'), \overline{X}_3(e'')\}$. -/
theorem minCandidateVec_eq_tripleUpperVec_of_neg {A : Matrix (Fin n) (Fin n) ℝ}
    {b c : Fin n → ℝ} (hc : ∀ j, c j < 0) (e : SelectionTriple A b) :
    minCandidateVec A b c e = tripleUpperVec A b e := by
  ext j; exact minCandidateVec_apply_of_neg (hc j)

/-- For $b_i \in [0, 1]$, every minimization candidate vector belongs to $[0, 1]^n$. -/
theorem minCandidateVec_mem_Icc (A : Matrix (Fin n) (Fin n) ℝ) {b : Fin n → ℝ}
    (hb : ∀ i, b i ∈ Set.Icc 0 1) (c : Fin n → ℝ) (e : SelectionTriple A b) :
    minCandidateVec A b c e ∈ Set.Icc 0 1 := by
  have hlow := tripleLowerVec_mem_Icc A hb e
  have hupp := tripleUpperVec_mem_Icc A hb e
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> by_cases hcj : 0 ≤ c j
  · simpa [hcj] using hlow.1 j
  · simpa [hcj] using hupp.1 j
  · simpa [hcj] using hlow.2 j
  · simpa [hcj] using hupp.2 j

/-- For any admissible selection triple $e$, the minimization candidate $\mathbf{x}_e$ belongs to
the cell $[\underline{\boldsymbol{X}}(e), \overline{\boldsymbol{X}}(e)]$. -/
theorem minCandidateVec_mem_Icc_triple {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    (c : Fin n → ℝ) {e : SelectionTriple A b} (he : IsAdmissibleTriple A b e) :
    minCandidateVec A b c e ∈ Set.Icc (tripleLowerVec A b e) (tripleUpperVec A b e) := by
  have hle := isAdmissibleTriple_iff.mp he
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> by_cases hcj : 0 ≤ c j
  · simp [hcj]
  · simpa [hcj] using hle j
  · simpa [hcj] using hle j
  · simp [hcj]

/-- For $b_i \in [0, 1]$ and any admissible triple $e \in T$, $\mathbf{x}_e$ is a feasible solution
in $S(\mathbf{A}, \mathbf{b})$. -/
theorem minCandidateVec_mem_feasibleSet [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    (hb : ∀ i, b i ∈ Set.Icc 0 1) (c : Fin n → ℝ) {e : SelectionTriple A b}
    (he : e ∈ admissibleTripleSet A b) :
    minCandidateVec A b c e ∈ feasibleSet A b :=
  Icc_tripleLowerVec_tripleUpperVec_subset_feasibleSet hb e
    (minCandidateVec_mem_Icc_triple c (mem_admissibleTripleSet_iff.mp he))

/-- On each closed cell $[\underline{\boldsymbol{X}}(e), \overline{\boldsymbol{X}}(e)]$, the
candidate vector $\mathbf{x}_e$ minimizes the linear objective $\mathbf{c}^T \mathbf{x}$. -/
theorem dotProduct_minCandidateVec_le_of_mem_Icc {A : Matrix (Fin n) (Fin n) ℝ} {b c x : Fin n → ℝ}
    {e : SelectionTriple A b} (hx : x ∈ Set.Icc (tripleLowerVec A b e) (tripleUpperVec A b e)) :
    c ⬝ᵥ minCandidateVec A b c e ≤ c ⬝ᵥ x := by
  change ∑ j : Fin n, c j * minCandidateVec A b c e j ≤ ∑ j : Fin n, c j * x j
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hcj : 0 ≤ c j
  · rw [minCandidateVec_apply_of_nonneg hcj]
    exact mul_le_mul_of_nonneg_left (hx.1 j) hcj
  · rw [minCandidateVec_apply_of_neg (lt_of_not_ge hcj)]
    exact mul_le_mul_of_nonpos_left (hx.2 j) (lt_of_not_ge hcj).le

/-- For an admissible selection triple $e$, $\mathbf{c}^T \mathbf{x}_e$ is the least objective
value on the cell $[\underline{\boldsymbol{X}}(e), \overline{\boldsymbol{X}}(e)]$. -/
theorem isLeast_dotProduct_Icc_minCandidateVec {A : Matrix (Fin n) (Fin n) ℝ} {b c : Fin n → ℝ}
    {e : SelectionTriple A b} (he : IsAdmissibleTriple A b e) :
    IsLeast ((c ⬝ᵥ ·) '' Set.Icc (tripleLowerVec A b e) (tripleUpperVec A b e))
      (c ⬝ᵥ minCandidateVec A b c e) := by
  refine ⟨⟨minCandidateVec A b c e, minCandidateVec_mem_Icc_triple c he, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact dotProduct_minCandidateVec_le_of_mem_Icc hx

/-- If $e^* \in T$ minimizes $\mathbf{c}^T \mathbf{x}_e$ among all admissible triples $e \in T$,
then $\mathbf{x}_{e^*}$ is a global minimum of $\mathbf{c}^T \mathbf{x}$ over $S(\mathbf{A},
\mathbf{b})$. -/
theorem isGlobalMin_minCandidateVec [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} {b c : Fin n → ℝ}
    (hb : ∀ i, b i ∈ Set.Icc 0 1) {eStar : SelectionTriple A b}
    (heStar : eStar ∈ admissibleTripleSet A b)
    (hmin : ∀ e ∈ admissibleTripleSet A b,
      c ⬝ᵥ minCandidateVec A b c eStar ≤ c ⬝ᵥ minCandidateVec A b c e) :
    IsGlobalMin A b c (minCandidateVec A b c eStar) := by
  refine ⟨minCandidateVec_mem_feasibleSet hb c heStar, fun x hx ↦ ?_⟩
  rw [feasibleSet_eq_biUnion_admissibleTripleSet hb] at hx
  obtain ⟨e, he, hxCell⟩ := Set.mem_iUnion₂.mp hx
  exact (hmin e he).trans (dotProduct_minCandidateVec_le_of_mem_Icc hxCell)

/-- For $e^* \in T$, $\mathbf{x}_{e^*}$ is a global minimum over $S(\mathbf{A}, \mathbf{b})$ if and
only if $e^*$ minimizes $\mathbf{c}^T \mathbf{x}_e$ over $T$. -/
theorem isGlobalMin_minCandidateVec_iff [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} {b c : Fin n → ℝ}
    (hb : ∀ i, b i ∈ Set.Icc 0 1) {eStar : SelectionTriple A b}
    (heStar : eStar ∈ admissibleTripleSet A b) :
    IsGlobalMin A b c (minCandidateVec A b c eStar) ↔
      ∀ e ∈ admissibleTripleSet A b,
        c ⬝ᵥ minCandidateVec A b c eStar ≤ c ⬝ᵥ minCandidateVec A b c e :=
  ⟨fun hopt _ he ↦ hopt.dotProduct_le (minCandidateVec_mem_feasibleSet hb c he),
    isGlobalMin_minCandidateVec hb heStar⟩

/-- A real number $v$ is the least objective value among candidate vectors $\{\mathbf{x}_e \mid
e \in T\}$ if and only if $v$ is the least objective value on the entire feasible set
$S(\mathbf{A}, \mathbf{b})$. -/
theorem isLeast_image_minCandidateVec_iff [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {b c : Fin n → ℝ} (hb : ∀ i, b i ∈ Set.Icc 0 1) {v : ℝ} :
    IsLeast ((fun e ↦ c ⬝ᵥ minCandidateVec A b c e) '' admissibleTripleSet A b) v ↔
      IsLeast ((c ⬝ᵥ ·) '' feasibleSet A b) v := by
  constructor
  · rintro ⟨⟨eStar, heStar, rfl⟩, hlb⟩
    exact (isGlobalMin_iff_isLeast_image (minCandidateVec_mem_feasibleSet hb c heStar)).mp
      (isGlobalMin_minCandidateVec hb heStar fun e he ↦ hlb ⟨e, he, rfl⟩)
  · rintro ⟨⟨x, hx, rfl⟩, hlb⟩
    have hx' := hx
    rw [feasibleSet_eq_biUnion_admissibleTripleSet hb] at hx'
    obtain ⟨eStar, heStar, hxCell⟩ := Set.mem_iUnion₂.mp hx'
    have heq : c ⬝ᵥ minCandidateVec A b c eStar = c ⬝ᵥ x :=
      le_antisymm (dotProduct_minCandidateVec_le_of_mem_Icc hxCell)
        (hlb ⟨minCandidateVec A b c eStar, minCandidateVec_mem_feasibleSet hb c heStar, rfl⟩)
    refine ⟨⟨eStar, heStar, heq⟩, ?_⟩
    rintro _ ⟨e, he, rfl⟩
    exact hlb ⟨minCandidateVec A b c e, minCandidateVec_mem_feasibleSet hb c he, rfl⟩

/-- Equivalence between discrete minimization over $T$ and continuous minimization over
$S(\mathbf{A}, \mathbf{b})$ at $\mathbf{x}_{e^*}$. -/
theorem isLeast_image_admissibleTripleSet_iff_isLeast_image_feasibleSet [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {b c : Fin n → ℝ} (hb : ∀ i, b i ∈ Set.Icc 0 1)
    (eStar : SelectionTriple A b) :
    IsLeast ((fun e ↦ c ⬝ᵥ minCandidateVec A b c e) '' admissibleTripleSet A b)
        (c ⬝ᵥ minCandidateVec A b c eStar) ↔
      IsLeast ((c ⬝ᵥ ·) '' feasibleSet A b) (c ⬝ᵥ minCandidateVec A b c eStar) :=
  isLeast_image_minCandidateVec_iff hb

/-- Whenever $S(\mathbf{A}, \mathbf{b})$ is nonempty and $b_i \in [0, 1]$, there exists an
admissible selection triple $e^* \in T$ minimizing $\mathbf{c}^T \mathbf{x}_e$ on $T$ such that
$\mathbf{x}_{e^*}$ is a global minimum over $S(\mathbf{A}, \mathbf{b})$. -/
theorem exists_admissibleTriple_isGlobalMin [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} (hb : ∀ i, b i ∈ Set.Icc 0 1) (c : Fin n → ℝ)
    (hne : (feasibleSet A b).Nonempty) :
    ∃ eStar ∈ admissibleTripleSet A b,
      (∀ e ∈ admissibleTripleSet A b,
        c ⬝ᵥ minCandidateVec A b c eStar ≤ c ⬝ᵥ minCandidateVec A b c e) ∧
      IsGlobalMin A b c (minCandidateVec A b c eStar) := by
  have hTne : (admissibleTripleSet A b).Nonempty :=
    (feasibleSet_nonempty_iff_admissibleTripleSet_nonempty hb).mp hne
  obtain ⟨eStar, heStar, hmin_for⟩ := (admissibleTripleSet_finite A b).exists_minimalFor
    (fun e ↦ c ⬝ᵥ minCandidateVec A b c e) (admissibleTripleSet A b) hTne
  have hmin : ∀ e ∈ admissibleTripleSet A b,
      c ⬝ᵥ minCandidateVec A b c eStar ≤ c ⬝ᵥ minCandidateVec A b c e := fun e he ↦ by
    rcases le_total (c ⬝ᵥ minCandidateVec A b c eStar) (c ⬝ᵥ minCandidateVec A b c e) with h | h
    · exact h
    · exact hmin_for he h
  exact ⟨eStar, heStar, hmin, isGlobalMin_minCandidateVec hb heStar hmin⟩

/-- Every nonempty feasible region $S(\mathbf{A}, \mathbf{b})$ with $b_i \in [0, 1]$ admits a
global minimum of $\mathbf{c}^T \mathbf{x}$. -/
theorem exists_isGlobalMin [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    (hb : ∀ i, b i ∈ Set.Icc 0 1) (c : Fin n → ℝ) (hne : (feasibleSet A b).Nonempty) :
    ∃ xStar, IsGlobalMin A b c xStar := by
  obtain ⟨eStar, -, -, hopt⟩ := exists_admissibleTriple_isGlobalMin hb c hne
  exact ⟨minCandidateVec A b c eStar, hopt⟩

end MinimizationCandidates

/-! ### Candidate extreme solutions and global maximization over admissible triples -/

section MaximizationCandidates

variable {n : ℕ}

/-- Candidate optimal vector $\mathbf{x}_e$ for maximization associated with a selection triple
$e = (\underline{e}, e', e'')$, choosing the combined upper bound on $J^+$ ($c_j \ge 0$) and the
combined lower bound on $J^-$ ($c_j < 0$). -/
noncomputable def maxCandidateVec (A : Matrix (Fin n) (Fin n) ℝ) (b c : Fin n → ℝ)
    (e : SelectionTriple A b) : Fin n → ℝ :=
  fun j ↦ @ite ℝ (0 ≤ c j) (Classical.propDecidable _)
    (tripleUpperVec A b e j) (tripleLowerVec A b e j)

theorem maxCandidateVec_def (A : Matrix (Fin n) (Fin n) ℝ) (b c : Fin n → ℝ)
    (e : SelectionTriple A b) :
    maxCandidateVec A b c e = fun j ↦ @ite ℝ (0 ≤ c j) (Classical.propDecidable _)
      (tripleUpperVec A b e j) (tripleLowerVec A b e j) := by rfl

@[simp, grind =]
theorem maxCandidateVec_apply (A : Matrix (Fin n) (Fin n) ℝ) (b c : Fin n → ℝ)
    (e : SelectionTriple A b) (j : Fin n) :
    maxCandidateVec A b c e j = @ite ℝ (0 ≤ c j) (Classical.propDecidable _)
      (tripleUpperVec A b e j) (tripleLowerVec A b e j) := by rfl

theorem maxCandidateVec_apply_of_nonneg {A : Matrix (Fin n) (Fin n) ℝ} {b c : Fin n → ℝ}
    {e : SelectionTriple A b} {j : Fin n} (hcj : 0 ≤ c j) :
    maxCandidateVec A b c e j = tripleUpperVec A b e j := by simp [hcj]

theorem maxCandidateVec_apply_of_mem_posObjSet {A : Matrix (Fin n) (Fin n) ℝ} {b c : Fin n → ℝ}
    {e : SelectionTriple A b} {j : Fin n} (hj : j ∈ posObjSet c) :
    maxCandidateVec A b c e j = tripleUpperVec A b e j :=
  maxCandidateVec_apply_of_nonneg (mem_posObjSet_iff.mp hj)

theorem maxCandidateVec_apply_of_neg {A : Matrix (Fin n) (Fin n) ℝ} {b c : Fin n → ℝ}
    {e : SelectionTriple A b} {j : Fin n} (hcj : c j < 0) :
    maxCandidateVec A b c e j = tripleLowerVec A b e j := by simp [not_le.mpr hcj]

theorem maxCandidateVec_apply_of_mem_negObjSet {A : Matrix (Fin n) (Fin n) ℝ} {b c : Fin n → ℝ}
    {e : SelectionTriple A b} {j : Fin n} (hj : j ∈ negObjSet c) :
    maxCandidateVec A b c e j = tripleLowerVec A b e j :=
  maxCandidateVec_apply_of_neg (mem_negObjSet_iff.mp hj)

/-- When $\mathbf{c} \ge \mathbf{0}$, the maximization candidate $\mathbf{x}_e$ coincides with the
combined cell upper bound $\min\{\overline{X}_1, \overline{X}_2(e'), \overline{X}_3(e'')\}$. -/
theorem maxCandidateVec_eq_tripleUpperVec_of_nonneg {A : Matrix (Fin n) (Fin n) ℝ}
    {b c : Fin n → ℝ} (hc : 0 ≤ c) (e : SelectionTriple A b) :
    maxCandidateVec A b c e = tripleUpperVec A b e := by
  ext j; exact maxCandidateVec_apply_of_nonneg (hc j)

/-- For the all-ones objective $\mathbf{c} = \mathbf{1}$, the maximization candidate $\mathbf{x}_e$
equals the combined cell upper bound $\overline{\boldsymbol{X}}(e)$. -/
theorem maxCandidateVec_one (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (e : SelectionTriple A b) :
    maxCandidateVec A b 1 e = tripleUpperVec A b e :=
  maxCandidateVec_eq_tripleUpperVec_of_nonneg (fun _ ↦ zero_le_one) e

/-- When $c_j < 0$ for all $j$, the maximization candidate $\mathbf{x}_e$ coincides with the
combined cell lower bound
$\max\{\underline{X}_1, \underline{X}_2, \underline{X}_3(\underline{e})\}$. -/
theorem maxCandidateVec_eq_tripleLowerVec_of_neg {A : Matrix (Fin n) (Fin n) ℝ}
    {b c : Fin n → ℝ} (hc : ∀ j, c j < 0) (e : SelectionTriple A b) :
    maxCandidateVec A b c e = tripleLowerVec A b e := by
  ext j; exact maxCandidateVec_apply_of_neg (hc j)

/-- When $c_j \neq 0$ for all $j$, the maximization candidate for $\mathbf{c}$ equals the
minimization candidate for $-\mathbf{c}$. -/
theorem maxCandidateVec_eq_minCandidateVec_neg {A : Matrix (Fin n) (Fin n) ℝ} {b c : Fin n → ℝ}
    (hc : ∀ j, c j ≠ 0) (e : SelectionTriple A b) :
    maxCandidateVec A b c e = minCandidateVec A b (-c) e := by
  ext j
  rcases lt_or_gt_of_ne (hc j) with hneg | hpos
  · rw [maxCandidateVec_apply_of_neg hneg,
      minCandidateVec_apply_of_nonneg (neg_nonneg.mpr hneg.le)]
  · rw [maxCandidateVec_apply_of_nonneg hpos.le,
      minCandidateVec_apply_of_neg (neg_lt_zero.mpr hpos)]

/-- For any $\mathbf{c} \in \mathbb{R}^n$, the objective values of `maxCandidateVec A b c e` and
`minCandidateVec A b (-c) e` are negatives of one another. -/
theorem neg_dotProduct_minCandidateVec_neg (A : Matrix (Fin n) (Fin n) ℝ) (b c : Fin n → ℝ)
    (e : SelectionTriple A b) :
    (-c) ⬝ᵥ minCandidateVec A b (-c) e = -(c ⬝ᵥ maxCandidateVec A b c e) := by
  rw [neg_dotProduct, neg_inj]
  change ∑ j : Fin n, c j * minCandidateVec A b (-c) e j =
    ∑ j : Fin n, c j * maxCandidateVec A b c e j
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy (c j) 0 with hneg | hzero | hpos
  · rw [maxCandidateVec_apply_of_neg hneg,
      minCandidateVec_apply_of_nonneg (by simpa using hneg.le)]
  · simp [hzero]
  · rw [maxCandidateVec_apply_of_nonneg hpos.le,
      minCandidateVec_apply_of_neg (by simpa using hpos)]

/-- For $b_i \in [0, 1]$, every maximization candidate vector belongs to $[0, 1]^n$. -/
theorem maxCandidateVec_mem_Icc (A : Matrix (Fin n) (Fin n) ℝ) {b : Fin n → ℝ}
    (hb : ∀ i, b i ∈ Set.Icc 0 1) (c : Fin n → ℝ) (e : SelectionTriple A b) :
    maxCandidateVec A b c e ∈ Set.Icc 0 1 := by
  have hlow := tripleLowerVec_mem_Icc A hb e
  have hupp := tripleUpperVec_mem_Icc A hb e
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> by_cases hcj : 0 ≤ c j
  · simpa [hcj] using hupp.1 j
  · simpa [hcj] using hlow.1 j
  · simpa [hcj] using hupp.2 j
  · simpa [hcj] using hlow.2 j

/-- For any admissible selection triple $e$, the maximization candidate $\mathbf{x}_e$ belongs to
the cell $[\underline{\boldsymbol{X}}(e), \overline{\boldsymbol{X}}(e)]$. -/
theorem maxCandidateVec_mem_Icc_triple {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    (c : Fin n → ℝ) {e : SelectionTriple A b} (he : IsAdmissibleTriple A b e) :
    maxCandidateVec A b c e ∈ Set.Icc (tripleLowerVec A b e) (tripleUpperVec A b e) := by
  have hle := isAdmissibleTriple_iff.mp he
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> by_cases hcj : 0 ≤ c j
  · simpa [hcj] using hle j
  · simp [hcj]
  · simp [hcj]
  · simpa [hcj] using hle j

/-- For $b_i \in [0, 1]$ and any admissible triple $e \in T$, the maximization candidate
$\mathbf{x}_e$ is a feasible solution in $S(\mathbf{A}, \mathbf{b})$. -/
theorem maxCandidateVec_mem_feasibleSet [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    (hb : ∀ i, b i ∈ Set.Icc 0 1) (c : Fin n → ℝ) {e : SelectionTriple A b}
    (he : e ∈ admissibleTripleSet A b) :
    maxCandidateVec A b c e ∈ feasibleSet A b :=
  Icc_tripleLowerVec_tripleUpperVec_subset_feasibleSet hb e
    (maxCandidateVec_mem_Icc_triple c (mem_admissibleTripleSet_iff.mp he))

/-- On each closed cell $[\underline{\boldsymbol{X}}(e), \overline{\boldsymbol{X}}(e)]$, the
candidate vector $\mathbf{x}_e$ maximizes the linear objective $\mathbf{c}^T \mathbf{x}$. -/
theorem le_dotProduct_maxCandidateVec_of_mem_Icc {A : Matrix (Fin n) (Fin n) ℝ} {b c x : Fin n → ℝ}
    {e : SelectionTriple A b} (hx : x ∈ Set.Icc (tripleLowerVec A b e) (tripleUpperVec A b e)) :
    c ⬝ᵥ x ≤ c ⬝ᵥ maxCandidateVec A b c e := by
  change ∑ j : Fin n, c j * x j ≤ ∑ j : Fin n, c j * maxCandidateVec A b c e j
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hcj : 0 ≤ c j
  · rw [maxCandidateVec_apply_of_nonneg hcj]
    exact mul_le_mul_of_nonneg_left (hx.2 j) hcj
  · rw [maxCandidateVec_apply_of_neg (lt_of_not_ge hcj)]
    exact mul_le_mul_of_nonpos_left (hx.1 j) (lt_of_not_ge hcj).le

/-- For an admissible selection triple $e$, $\mathbf{c}^T \mathbf{x}_e$ is the greatest objective
value on the cell $[\underline{\boldsymbol{X}}(e), \overline{\boldsymbol{X}}(e)]$. -/
theorem isGreatest_dotProduct_Icc_maxCandidateVec {A : Matrix (Fin n) (Fin n) ℝ} {b c : Fin n → ℝ}
    {e : SelectionTriple A b} (he : IsAdmissibleTriple A b e) :
    IsGreatest ((c ⬝ᵥ ·) '' Set.Icc (tripleLowerVec A b e) (tripleUpperVec A b e))
      (c ⬝ᵥ maxCandidateVec A b c e) := by
  refine ⟨⟨maxCandidateVec A b c e, maxCandidateVec_mem_Icc_triple c he, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact le_dotProduct_maxCandidateVec_of_mem_Icc hx

/-- If $e^* \in T$ maximizes $\mathbf{c}^T \mathbf{x}_e$ among all admissible triples $e \in T$,
then $\mathbf{x}_{e^*}$ is a global maximum of $\mathbf{c}^T \mathbf{x}$ over $S(\mathbf{A},
\mathbf{b})$. -/
theorem isGlobalMax_maxCandidateVec [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} {b c : Fin n → ℝ}
    (hb : ∀ i, b i ∈ Set.Icc 0 1) {eStar : SelectionTriple A b}
    (heStar : eStar ∈ admissibleTripleSet A b)
    (hmax : ∀ e ∈ admissibleTripleSet A b,
      c ⬝ᵥ maxCandidateVec A b c e ≤ c ⬝ᵥ maxCandidateVec A b c eStar) :
    IsGlobalMax A b c (maxCandidateVec A b c eStar) := by
  refine ⟨maxCandidateVec_mem_feasibleSet hb c heStar, fun x hx ↦ ?_⟩
  rw [feasibleSet_eq_biUnion_admissibleTripleSet hb] at hx
  obtain ⟨e, he, hxCell⟩ := Set.mem_iUnion₂.mp hx
  exact (le_dotProduct_maxCandidateVec_of_mem_Icc hxCell).trans (hmax e he)

/-- For $e^* \in T$, $\mathbf{x}_{e^*}$ is a global maximum over $S(\mathbf{A}, \mathbf{b})$ if and
only if $e^*$ maximizes $\mathbf{c}^T \mathbf{x}_e$ over $T$. -/
theorem isGlobalMax_maxCandidateVec_iff [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} {b c : Fin n → ℝ}
    (hb : ∀ i, b i ∈ Set.Icc 0 1) {eStar : SelectionTriple A b}
    (heStar : eStar ∈ admissibleTripleSet A b) :
    IsGlobalMax A b c (maxCandidateVec A b c eStar) ↔
      ∀ e ∈ admissibleTripleSet A b,
        c ⬝ᵥ maxCandidateVec A b c e ≤ c ⬝ᵥ maxCandidateVec A b c eStar :=
  ⟨fun hopt _ he ↦ hopt.le_dotProduct (maxCandidateVec_mem_feasibleSet hb c he),
    isGlobalMax_maxCandidateVec hb heStar⟩

/-- A real number $v$ is the greatest objective value among maximization candidates $\{\mathbf{x}_e
\mid e \in T\}$ if and only if $v$ is the greatest objective value on $S(\mathbf{A}, \mathbf{b})$.
-/
theorem isGreatest_image_maxCandidateVec_iff [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {b c : Fin n → ℝ} (hb : ∀ i, b i ∈ Set.Icc 0 1) {v : ℝ} :
    IsGreatest ((fun e ↦ c ⬝ᵥ maxCandidateVec A b c e) '' admissibleTripleSet A b) v ↔
      IsGreatest ((c ⬝ᵥ ·) '' feasibleSet A b) v := by
  constructor
  · rintro ⟨⟨eStar, heStar, rfl⟩, hub⟩
    exact (isGlobalMax_iff_isGreatest_image (maxCandidateVec_mem_feasibleSet hb c heStar)).mp
      (isGlobalMax_maxCandidateVec hb heStar fun e he ↦ hub ⟨e, he, rfl⟩)
  · rintro ⟨⟨x, hx, rfl⟩, hub⟩
    have hx' := hx
    rw [feasibleSet_eq_biUnion_admissibleTripleSet hb] at hx'
    obtain ⟨eStar, heStar, hxCell⟩ := Set.mem_iUnion₂.mp hx'
    have heq : c ⬝ᵥ maxCandidateVec A b c eStar = c ⬝ᵥ x :=
      le_antisymm
        (hub ⟨maxCandidateVec A b c eStar, maxCandidateVec_mem_feasibleSet hb c heStar, rfl⟩)
        (le_dotProduct_maxCandidateVec_of_mem_Icc hxCell)
    refine ⟨⟨eStar, heStar, heq⟩, ?_⟩
    rintro _ ⟨e, he, rfl⟩
    exact hub ⟨maxCandidateVec A b c e, maxCandidateVec_mem_feasibleSet hb c he, rfl⟩

/-- Equivalence between discrete maximization over $T$ and continuous maximization over
$S(\mathbf{A}, \mathbf{b})$ at $\mathbf{x}_{e^*}$. -/
theorem isGreatest_image_admissibleTripleSet_iff_isGreatest_image_feasibleSet [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {b c : Fin n → ℝ} (hb : ∀ i, b i ∈ Set.Icc 0 1)
    (eStar : SelectionTriple A b) :
    IsGreatest ((fun e ↦ c ⬝ᵥ maxCandidateVec A b c e) '' admissibleTripleSet A b)
        (c ⬝ᵥ maxCandidateVec A b c eStar) ↔
      IsGreatest ((c ⬝ᵥ ·) '' feasibleSet A b) (c ⬝ᵥ maxCandidateVec A b c eStar) :=
  isGreatest_image_maxCandidateVec_iff hb

/-- Whenever $S(\mathbf{A}, \mathbf{b})$ is nonempty and $b_i \in [0, 1]$, there exists an
admissible selection triple $e^* \in T$ maximizing $\mathbf{c}^T \mathbf{x}_e$ on $T$ such that
$\mathbf{x}_{e^*}$ is a global maximum over $S(\mathbf{A}, \mathbf{b})$. -/
theorem exists_admissibleTriple_isGlobalMax [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} (hb : ∀ i, b i ∈ Set.Icc 0 1) (c : Fin n → ℝ)
    (hne : (feasibleSet A b).Nonempty) :
    ∃ eStar ∈ admissibleTripleSet A b,
      (∀ e ∈ admissibleTripleSet A b,
        c ⬝ᵥ maxCandidateVec A b c e ≤ c ⬝ᵥ maxCandidateVec A b c eStar) ∧
      IsGlobalMax A b c (maxCandidateVec A b c eStar) := by
  have hTne : (admissibleTripleSet A b).Nonempty :=
    (feasibleSet_nonempty_iff_admissibleTripleSet_nonempty hb).mp hne
  obtain ⟨eStar, heStar, hmax_for⟩ := (admissibleTripleSet_finite A b).exists_maximalFor
    (fun e ↦ c ⬝ᵥ maxCandidateVec A b c e) (admissibleTripleSet A b) hTne
  have hmax : ∀ e ∈ admissibleTripleSet A b,
      c ⬝ᵥ maxCandidateVec A b c e ≤ c ⬝ᵥ maxCandidateVec A b c eStar := fun e he ↦ by
    rcases le_total (c ⬝ᵥ maxCandidateVec A b c e) (c ⬝ᵥ maxCandidateVec A b c eStar) with h | h
    · exact h
    · exact hmax_for he h
  exact ⟨eStar, heStar, hmax, isGlobalMax_maxCandidateVec hb heStar hmax⟩

/-- Every nonempty feasible region $S(\mathbf{A}, \mathbf{b})$ with $b_i \in [0, 1]$ admits a
global maximum of $\mathbf{c}^T \mathbf{x}$. -/
theorem exists_isGlobalMax [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    (hb : ∀ i, b i ∈ Set.Icc 0 1) (c : Fin n → ℝ) (hne : (feasibleSet A b).Nonempty) :
    ∃ xStar, IsGlobalMax A b c xStar := by
  obtain ⟨eStar, -, -, hopt⟩ := exists_admissibleTriple_isGlobalMax hb c hne
  exact ⟨maxCandidateVec A b c eStar, hopt⟩

end MaximizationCandidates

/-! ### Binary optimality when $\mathbf{b} = \mathbf{0}$ and $A_{ij} \in \{0, 1\}$ -/

section BinaryOptimalityZeroRHS

private theorem zero_vec_mem_Icc {n : ℕ} (i : Fin n) :
    (0 : Fin n → ℝ) i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_rfl, zero_le_one⟩

private theorem nonneg_of_eq_zero_or_one {a : ℝ} (ha : a = 0 ∨ a = 1) : 0 ≤ a :=
  ha.elim (fun h ↦ h.symm.le) fun h ↦ h ▸ zero_le_one

private theorem min_eq_zero_or_one {a b : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    min a b = 0 ∨ min a b = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

private theorem min_three_eq_zero_iff {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    min a (min b d) = 0 ↔ a = 0 ∨ b = 0 ∨ d = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    have hpos : 0 < min a (min b d) :=
      lt_min (lt_of_le_of_ne ha hnot.1.symm)
        (lt_min (lt_of_le_of_ne hb hnot.2.1.symm) (lt_of_le_of_ne hd hnot.2.2.symm))
    exact hpos.ne' h
  · have hnonneg : 0 ≤ min a (min b d) := le_min ha (le_min hb hd)
    rcases h with rfl | rfl | rfl
    · exact le_antisymm (min_le_left _ _) hnonneg
    · exact le_antisymm ((min_le_right _ _).trans (min_le_left _ _)) hnonneg
    · exact le_antisymm ((min_le_right _ _).trans (min_le_right _ _)) hnonneg

private theorem dotProduct_update {n : ℕ} (c x : Fin n → ℝ) (j₀ : Fin n) (v : ℝ) :
    c ⬝ᵥ Function.update x j₀ v = c ⬝ᵥ x + c j₀ * (v - x j₀) := by
  suffices h : (∑ j : Fin n, c j * Function.update x j₀ v j) - (∑ j : Fin n, c j * x j) =
      c j₀ * (v - x j₀) by
    change ∑ j : Fin n, c j * Function.update x j₀ v j = (∑ j : Fin n, c j * x j) + _
    linarith
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j₀]
  · simp [mul_sub]
  · intro j _ hj
    simp [Function.update_of_ne hj]
  · intro h
    exact absurd (Finset.mem_univ j₀) h

section ZeroFeasibility

variable {n : ℕ} [NeZero n]

/-- Necessary and sufficient condition for the zero vector to satisfy $\mathbf{A} \otimes
\mathbf{0} = \mathbf{0}$: every row of $\mathbf{A}$ has at least one nonnegative entry. -/
theorem zero_mem_feasibleSet_zero_iff {A : Matrix (Fin n) (Fin n) ℝ} :
    (0 : Fin n → ℝ) ∈ feasibleSet A 0 ↔ ∀ i, ∃ j, 0 ≤ A i j := by
  rw [mem_feasibleSet_iff_forall_rowFeasibleSet]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · obtain ⟨j₀, hj₀, -⟩ := exists_mem_colGeSet_and_le_of_mem_rowFeasibleSet (h i)
    exact ⟨j₀, mem_colGeSet_iff.mp hj₀⟩
  · obtain ⟨j₀, hj₀⟩ := h i
    rw [mem_rowFeasibleSet_iff_le_and_exists]
    exact ⟨⟨le_rfl, fun _ ↦ zero_le_one⟩, fun j ↦ by simp, j₀, by simp [hj₀]⟩

/-- Necessary and sufficient condition for $S(\mathbf{A}, \mathbf{0})$ to be nonempty: every row of
$\mathbf{A}$ has at least one nonnegative entry. -/
theorem feasibleSet_zero_nonempty_iff {A : Matrix (Fin n) (Fin n) ℝ} :
    (feasibleSet A 0).Nonempty ↔ ∀ i, ∃ j, 0 ≤ A i j := by
  refine ⟨fun hne i ↦ ?_, fun h ↦ ⟨0, zero_mem_feasibleSet_zero_iff.mpr h⟩⟩
  obtain ⟨j, hj⟩ := colGeSet_nonempty_of_feasibleSet_nonempty hne i
  exact ⟨j, mem_colGeSet_iff.mp hj⟩

/-- For every matrix $\mathbf{A}$ with nonnegative entries, $\mathbf{0} \in S(\mathbf{A},
\mathbf{0})$. -/
theorem zero_mem_feasibleSet_zero {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    (0 : Fin n → ℝ) ∈ feasibleSet A 0 :=
  zero_mem_feasibleSet_zero_iff.mpr fun i ↦ ⟨0, hA i 0⟩

/-- For every matrix $\mathbf{A}$ with nonnegative entries, $S(\mathbf{A}, \mathbf{0})$ is
nonempty. -/
theorem feasibleSet_zero_nonempty {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    (feasibleSet A 0).Nonempty :=
  ⟨0, zero_mem_feasibleSet_zero hA⟩

/-- For every binary matrix $A_{ij} \in \{0, 1\}$, $\mathbf{0} \in S(\mathbf{A}, \mathbf{0})$. -/
theorem zero_mem_feasibleSet_zero_of_binary {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1) :
    (0 : Fin n → ℝ) ∈ feasibleSet A 0 :=
  zero_mem_feasibleSet_zero fun i j ↦ nonneg_of_eq_zero_or_one (hA i j)

/-- For every binary matrix $A_{ij} \in \{0, 1\}$, $S(\mathbf{A}, \mathbf{0})$ is nonempty. -/
theorem feasibleSet_zero_nonempty_of_binary {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1) :
    (feasibleSet A 0).Nonempty :=
  ⟨0, zero_mem_feasibleSet_zero_of_binary hA⟩

end ZeroFeasibility

section ZeroBoundVectors

variable {n : ℕ}

theorem rowLowerVec_zero (i : Fin n) : rowLowerVec (0 : Fin n → ℝ) i = 0 := by
  ext j; simp

theorem rowLowerVecPair_zero (i j : Fin n) : rowLowerVecPair (0 : Fin n → ℝ) i j = 0 := by
  ext k; simp

/-- When $\mathbf{b} = \mathbf{0}$ and $A_{ii} \ge 0$ for all $i$, the strict-lower diagonal index
set $I_3 = \{i \mid A_{ii} < 0\}$ is empty. -/
theorem rowLtSet_zero_eq_empty {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i, 0 ≤ A i i) :
    rowLtSet A 0 = ∅ := by
  ext i; simp [not_lt.mpr (hA i)]

/-- When $\mathbf{b} = \mathbf{0}$ and $A_{ij} \in \{0, 1\}$, $I_3 = \varnothing$. -/
theorem rowLtSet_zero_eq_empty_of_binary {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1) :
    rowLtSet A 0 = ∅ :=
  rowLtSet_zero_eq_empty fun i ↦ nonneg_of_eq_zero_or_one (hA i i)

@[simp, grind =]
theorem xLower1_zero (A : Matrix (Fin n) (Fin n) ℝ) : xLower1 A 0 = 0 :=
  le_antisymm (xLower1_le_iff.mpr ⟨le_rfl, fun i _ ↦ (rowLowerVec_zero i).le⟩)
    (zero_le_xLower1 A 0)

@[simp, grind =]
theorem xLower2_zero (A : Matrix (Fin n) (Fin n) ℝ) : xLower2 A 0 = 0 :=
  le_antisymm (xLower2_le_iff.mpr ⟨le_rfl, fun i _ ↦ (rowLowerVec_zero i).le⟩)
    (zero_le_xLower2 A 0)

@[simp, grind =]
theorem xLower3_zero (A : Matrix (Fin n) (Fin n) ℝ) (eLow : LowerChoice3 A 0) :
    xLower3 A 0 eLow = 0 :=
  le_antisymm (xLower3_le_iff.mpr ⟨le_rfl, fun i ↦ (rowLowerVecPair_zero i.1 (eLow i).1).le⟩)
    (zero_le_xLower3 A 0 eLow)

/-- When $\mathbf{b} = \mathbf{0}$, the combined cell lower bound $\underline{\boldsymbol{X}}(e)$
vanishes identically for every selection triple $e$. -/
theorem tripleLowerVec_zero (A : Matrix (Fin n) (Fin n) ℝ) (e : SelectionTriple A 0) :
    tripleLowerVec A 0 e = 0 := by
  rw [tripleLowerVec_def, xLower1_zero, xLower2_zero, xLower3_zero, sup_idem, sup_idem]

/-- When $\mathbf{b} = \mathbf{0}$, every selection triple $e$ is admissible. -/
theorem isAdmissibleTriple_zero (A : Matrix (Fin n) (Fin n) ℝ) (e : SelectionTriple A 0) :
    IsAdmissibleTriple A 0 e := by
  rw [isAdmissibleTriple_iff, tripleLowerVec_zero]
  exact (tripleUpperVec_mem_Icc A zero_vec_mem_Icc e).1

/-- When $\mathbf{b} = \mathbf{0}$, the admissible selection triple set $T$ equals the entire
selection space. -/
@[simp, grind =]
theorem admissibleTripleSet_zero (A : Matrix (Fin n) (Fin n) ℝ) :
    admissibleTripleSet A 0 = Set.univ :=
  Set.eq_univ_of_forall fun e ↦ mem_admissibleTripleSet_iff.mpr (isAdmissibleTriple_zero A e)

theorem rowUpperVec1_zero_apply_eq_zero_or_one (i j : Fin n) :
    rowUpperVec1 (0 : Fin n → ℝ) i j = 0 ∨ rowUpperVec1 (0 : Fin n → ℝ) i j = 1 := by
  by_cases h : j = i <;> simp [h]

theorem rowUpperVec2_zero_apply_eq_zero_or_one (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    rowUpperVec2 A 0 i j = 0 ∨ rowUpperVec2 A 0 i j = 1 := by
  by_cases h : (0 : ℝ) < A i j <;> simp [h]

/-- For $\mathbf{b} = \mathbf{0}$ and $A_{ij} \in \{0, 1\}$, the type-2 row upper vector satisfies
$\overline{X}(i, 2)_j = 1 - A_{ij}$. -/
theorem rowUpperVec2_zero_apply_of_binary {A : Matrix (Fin n) (Fin n) ℝ} {i j : Fin n}
    (hA : A i j = 0 ∨ A i j = 1) :
    rowUpperVec2 A 0 i j = 1 - A i j := by
  rcases hA with h0 | h1
  · simp [h0]
  · simp [h1]

theorem rowUpperBranch_zero_apply_eq_zero_or_one (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (t : Fin 2) (j : Fin n) :
    rowUpperBranch A 0 i t j = 0 ∨ rowUpperBranch A 0 i t j = 1 := by
  fin_cases t
  · simpa using rowUpperVec1_zero_apply_eq_zero_or_one i j
  · simpa using rowUpperVec2_zero_apply_eq_zero_or_one A i j

theorem xUpper1_zero_apply_eq_zero_or_one (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    xUpper1 A 0 j = 0 ∨ xUpper1 A 0 j = 1 := by
  rw [xUpper1_apply_eq_ite A zero_vec_mem_Icc j]
  by_cases hj : j ∈ rowGtSet A 0 <;> simp [hj]

theorem xUpper2_zero_apply_eq_zero_or_one (A : Matrix (Fin n) (Fin n) ℝ)
    (e' : UpperChoice2 A 0) (j : Fin n) :
    xUpper2 A 0 e' j = 0 ∨ xUpper2 A 0 e' j = 1 := by
  by_cases hall : ∀ i : rowEqSet A 0, rowUpperBranch A 0 i.1 (e' i) j = 1
  · right
    refine le_antisymm (xUpper2_le_one A 0 e' j) ?_
    rw [le_xUpper2_apply_iff]
    exact ⟨le_rfl, fun i ↦ (hall i).ge⟩
  · left
    push Not at hall
    obtain ⟨i, hi⟩ := hall
    have hi0 : rowUpperBranch A 0 i.1 (e' i) j = 0 :=
      (rowUpperBranch_zero_apply_eq_zero_or_one A i.1 (e' i) j).resolve_right hi
    exact le_antisymm ((xUpper2_le_rowUpperBranch A 0 e' i j).trans hi0.le)
      ((xUpper2_mem_Icc A zero_vec_mem_Icc e').1 j)

theorem xUpper3_zero_apply_eq_zero_or_one (A : Matrix (Fin n) (Fin n) ℝ)
    (e'' : UpperChoice3 A 0) (j : Fin n) :
    xUpper3 A 0 e'' j = 0 ∨ xUpper3 A 0 e'' j = 1 := by
  by_cases hall : ∀ i : rowLtSet A 0, rowUpperBranch A 0 i.1 (e'' i) j = 1
  · right
    refine le_antisymm (xUpper3_le_one A 0 e'' j) ?_
    rw [le_xUpper3_apply_iff]
    exact ⟨le_rfl, fun i ↦ (hall i).ge⟩
  · left
    push Not at hall
    obtain ⟨i, hi⟩ := hall
    have hi0 : rowUpperBranch A 0 i.1 (e'' i) j = 0 :=
      (rowUpperBranch_zero_apply_eq_zero_or_one A i.1 (e'' i) j).resolve_right hi
    exact le_antisymm ((xUpper3_le_rowUpperBranch A 0 e'' i j).trans hi0.le)
      ((xUpper3_mem_Icc A zero_vec_mem_Icc e'').1 j)

/-- When $\mathbf{b} = \mathbf{0}$, every coordinate of the combined cell upper bound
$\overline{\boldsymbol{X}}(e)$ belongs to $\{0, 1\}$. -/
theorem tripleUpperVec_zero_apply_eq_zero_or_one (A : Matrix (Fin n) (Fin n) ℝ)
    (e : SelectionTriple A 0) (j : Fin n) :
    tripleUpperVec A 0 e j = 0 ∨ tripleUpperVec A 0 e j = 1 := by
  rw [tripleUpperVec_apply]
  exact min_eq_zero_or_one
    (min_eq_zero_or_one (xUpper1_zero_apply_eq_zero_or_one A j)
      (xUpper2_zero_apply_eq_zero_or_one A e.2.1 j))
    (xUpper3_zero_apply_eq_zero_or_one A e.2.2 j)

/-- When $\mathbf{b} = \mathbf{0}$, every coordinate of every minimization candidate $\mathbf{x}_e$
belongs to $\{0, 1\}$ for arbitrary $\mathbf{c} \in \mathbb{R}^n$. -/
theorem minCandidateVec_zero_apply_eq_zero_or_one (A : Matrix (Fin n) (Fin n) ℝ)
    (c : Fin n → ℝ) (e : SelectionTriple A 0) (j : Fin n) :
    minCandidateVec A 0 c e j = 0 ∨ minCandidateVec A 0 c e j = 1 := by
  by_cases hcj : 0 ≤ c j
  · left
    rw [minCandidateVec_apply_of_nonneg hcj, tripleLowerVec_zero]
    rfl
  · rw [minCandidateVec_apply_of_neg (lt_of_not_ge hcj)]
    exact tripleUpperVec_zero_apply_eq_zero_or_one A e j

/-- When $\mathbf{b} = \mathbf{0}$, every coordinate of every maximization candidate $\mathbf{x}_e$
belongs to $\{0, 1\}$ for arbitrary $\mathbf{c} \in \mathbb{R}^n$. -/
theorem maxCandidateVec_zero_apply_eq_zero_or_one (A : Matrix (Fin n) (Fin n) ℝ)
    (c : Fin n → ℝ) (e : SelectionTriple A 0) (j : Fin n) :
    maxCandidateVec A 0 c e j = 0 ∨ maxCandidateVec A 0 c e j = 1 := by
  by_cases hcj : 0 ≤ c j
  · rw [maxCandidateVec_apply_of_nonneg hcj]
    exact tripleUpperVec_zero_apply_eq_zero_or_one A e j
  · left
    rw [maxCandidateVec_apply_of_neg (lt_of_not_ge hcj), tripleLowerVec_zero]
    rfl

end ZeroBoundVectors

section BinaryGlobalOptima

variable {n : ℕ} [NeZero n]

/-- For every nonnegative matrix $\mathbf{A}$ and every objective vector $\mathbf{c} \in
\mathbb{R}^n$ (with no nonvanishing assumption on $\mathbf{c}$), minimizing $\mathbf{c}^T
\mathbf{x}$ over $S(\mathbf{A}, \mathbf{0})$ admits a binary global minimum. -/
theorem exists_binary_isGlobalMin_zero_of_nonneg {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (c : Fin n → ℝ) :
    ∃ xStar, IsGlobalMin A 0 c xStar ∧ ∀ j, xStar j = 0 ∨ xStar j = 1 := by
  obtain ⟨eStar, -, -, hopt⟩ :=
    exists_admissibleTriple_isGlobalMin zero_vec_mem_Icc c (feasibleSet_zero_nonempty hA)
  exact ⟨minCandidateVec A 0 c eStar, hopt, minCandidateVec_zero_apply_eq_zero_or_one A c eStar⟩

/-- For every binary matrix $A_{ij} \in \{0, 1\}$ and every objective vector $\mathbf{c} \in
\mathbb{R}^n$, minimizing $\mathbf{c}^T \mathbf{x}$ over $S(\mathbf{A}, \mathbf{0})$ admits a
binary global minimum. -/
theorem exists_binary_isGlobalMin_zero {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1) (c : Fin n → ℝ) :
    ∃ xStar, IsGlobalMin A 0 c xStar ∧ ∀ j, xStar j = 0 ∨ xStar j = 1 :=
  exists_binary_isGlobalMin_zero_of_nonneg (fun i j ↦ nonneg_of_eq_zero_or_one (hA i j)) c

/-- For every nonnegative matrix $\mathbf{A}$ and every objective vector $\mathbf{c} \in
\mathbb{R}^n$ (with no nonvanishing assumption on $\mathbf{c}$), maximizing $\mathbf{c}^T
\mathbf{x}$ over $S(\mathbf{A}, \mathbf{0})$ admits a binary global maximum. -/
theorem exists_binary_isGlobalMax_zero_of_nonneg {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (c : Fin n → ℝ) :
    ∃ xStar, IsGlobalMax A 0 c xStar ∧ ∀ j, xStar j = 0 ∨ xStar j = 1 := by
  obtain ⟨eStar, -, -, hopt⟩ :=
    exists_admissibleTriple_isGlobalMax zero_vec_mem_Icc c (feasibleSet_zero_nonempty hA)
  exact ⟨maxCandidateVec A 0 c eStar, hopt, maxCandidateVec_zero_apply_eq_zero_or_one A c eStar⟩

/-- For every binary matrix $A_{ij} \in \{0, 1\}$ and every objective vector $\mathbf{c} \in
\mathbb{R}^n$, maximizing $\mathbf{c}^T \mathbf{x}$ over $S(\mathbf{A}, \mathbf{0})$ admits a
binary global maximum. -/
theorem exists_binary_isGlobalMax_zero {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1) (c : Fin n → ℝ) :
    ∃ xStar, IsGlobalMax A 0 c xStar ∧ ∀ j, xStar j = 0 ∨ xStar j = 1 :=
  exists_binary_isGlobalMax_zero_of_nonneg (fun i j ↦ nonneg_of_eq_zero_or_one (hA i j)) c

/-- Coordinatewise binary optimality for minimization when $\mathbf{b} = \mathbf{0}$: if
$A_{ij} \ge 0$ for all $i, j$ and $x^*$ is a global minimum of $\mathbf{c}^T \mathbf{x}$ over
$S(\mathbf{A}, \mathbf{0})$, then $x_{j_0}^* \in \{0, 1\}$ at every coordinate $j_0$ with
$c_{j_0} \neq 0$. -/
theorem apply_eq_zero_or_one_of_isGlobalMin_of_ne_zero {A : Matrix (Fin n) (Fin n) ℝ}
    {c xStar : Fin n → ℝ} (hA : ∀ i j, 0 ≤ A i j) (hopt : IsGlobalMin A 0 c xStar)
    {j₀ : Fin n} (hcj₀ : c j₀ ≠ 0) :
    xStar j₀ = 0 ∨ xStar j₀ = 1 := by
  obtain ⟨hxIcc, hzero⟩ := (mem_feasibleSet_zero_iff hA).mp hopt.mem_feasibleSet
  by_contra hnot
  push Not at hnot
  have hx_pos : 0 < xStar j₀ := lt_of_le_of_ne (hxIcc.1 j₀) hnot.1.symm
  have hx_lt1 : xStar j₀ < 1 := lt_of_le_of_ne (hxIcc.2 j₀) hnot.2
  rcases lt_or_gt_of_ne hcj₀ with hneg | hpos
  · let x' : Fin n → ℝ := Function.update xStar j₀ 1
    have hx'Icc : x' ∈ Set.Icc 0 1 := by
      refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩ <;> by_cases hk : k = j₀
      · simp [x', hk]
      · simpa [x', hk] using hxIcc.1 k
      · simp [x', hk]
      · simpa [x', hk] using hxIcc.2 k
    have hx'_feas : x' ∈ feasibleSet A 0 := by
      rw [mem_feasibleSet_zero_iff hA]
      refine ⟨hx'Icc, fun i j ↦ (min_three_eq_zero_iff (hA i j) (hx'Icc.1 i) (hx'Icc.1 j)).mpr ?_⟩
      rcases (min_three_eq_zero_iff (hA i j) (hxIcc.1 i) (hxIcc.1 j)).mp (hzero i j) with
        hAij | hxi | hxj
      · exact Or.inl hAij
      · have hij₀ : i ≠ j₀ := fun h ↦ hx_pos.ne' (h ▸ hxi)
        exact Or.inr (Or.inl (by simpa [x', hij₀] using hxi))
      · have hjj₀ : j ≠ j₀ := fun h ↦ hx_pos.ne' (h ▸ hxj)
        exact Or.inr (Or.inr (by simpa [x', hjj₀] using hxj))
    have hlt : c ⬝ᵥ x' < c ⬝ᵥ xStar := by
      have hupd := dotProduct_update c xStar j₀ 1
      have hprod : c j₀ * (1 - xStar j₀) < 0 :=
        mul_neg_of_neg_of_pos hneg (sub_pos.mpr hx_lt1)
      linarith
    exact hlt.not_ge (hopt.dotProduct_le hx'_feas)
  · let x' : Fin n → ℝ := Function.update xStar j₀ 0
    have hx'_le : x' ≤ xStar := fun k ↦ by
      by_cases hk : k = j₀
      · simpa [x', hk] using hxIcc.1 j₀
      · simp [x', hk]
    have hx'0 : (0 : Fin n → ℝ) ≤ x' := fun k ↦ by
      by_cases hk : k = j₀
      · simp [x', hk]
      · simpa [x', hk] using hxIcc.1 k
    have hx'_feas : x' ∈ feasibleSet A 0 := by
      rw [mem_feasibleSet_zero_iff hA]
      refine ⟨⟨hx'0, hx'_le.trans hxIcc.2⟩, fun i j ↦ le_antisymm ?_
        (le_min (hA i j) (le_min (hx'0 i) (hx'0 j)))⟩
      exact (min_le_min_left (A i j) (min_le_min (hx'_le i) (hx'_le j))).trans (hzero i j).le
    have hlt : c ⬝ᵥ x' < c ⬝ᵥ xStar := by
      have hupd := dotProduct_update c xStar j₀ 0
      have hprod : 0 < c j₀ * xStar j₀ := mul_pos hpos hx_pos
      linarith
    exact hlt.not_ge (hopt.dotProduct_le hx'_feas)

/-- Sharp binary optimality for global minimization when $A_{ij} \in \{0, 1\}$, $\mathbf{b} =
\mathbf{0}$, and $c_j \neq 0$ for all $j$: every global minimum $x^*$ satisfies $x_j^* \in
\{0, 1\}$ for all $j$. -/
theorem apply_eq_zero_or_one_of_isGlobalMin {A : Matrix (Fin n) (Fin n) ℝ}
    {c xStar : Fin n → ℝ} (hA : ∀ i j, A i j = 0 ∨ A i j = 1) (hc : ∀ j, c j ≠ 0)
    (hopt : IsGlobalMin A 0 c xStar) (j : Fin n) :
    xStar j = 0 ∨ xStar j = 1 :=
  apply_eq_zero_or_one_of_isGlobalMin_of_ne_zero
    (fun r k ↦ nonneg_of_eq_zero_or_one (hA r k)) hopt (hc j)

/-- Coordinatewise binary optimality for maximization when $\mathbf{b} = \mathbf{0}$: if
$A_{ij} \ge 0$ for all $i, j$ and $x^*$ is a global maximum of $\mathbf{c}^T \mathbf{x}$ over
$S(\mathbf{A}, \mathbf{0})$, then $x_{j_0}^* \in \{0, 1\}$ at every coordinate $j_0$ with
$c_{j_0} \neq 0$. -/
theorem apply_eq_zero_or_one_of_isGlobalMax_of_ne_zero {A : Matrix (Fin n) (Fin n) ℝ}
    {c xStar : Fin n → ℝ} (hA : ∀ i j, 0 ≤ A i j) (hopt : IsGlobalMax A 0 c xStar)
    {j₀ : Fin n} (hcj₀ : c j₀ ≠ 0) :
    xStar j₀ = 0 ∨ xStar j₀ = 1 :=
  apply_eq_zero_or_one_of_isGlobalMin_of_ne_zero hA
    (isGlobalMax_iff_isGlobalMin_neg.mp hopt) (neg_ne_zero.mpr hcj₀)

/-- Sharp binary optimality for global maximization when $A_{ij} \in \{0, 1\}$, $\mathbf{b} =
\mathbf{0}$, and $c_j \neq 0$ for all $j$: every global maximum $x^*$ satisfies $x_j^* \in
\{0, 1\}$ for all $j$. -/
theorem apply_eq_zero_or_one_of_isGlobalMax {A : Matrix (Fin n) (Fin n) ℝ}
    {c xStar : Fin n → ℝ} (hA : ∀ i j, A i j = 0 ∨ A i j = 1) (hc : ∀ j, c j ≠ 0)
    (hopt : IsGlobalMax A 0 c xStar) (j : Fin n) :
    xStar j = 0 ∨ xStar j = 1 :=
  apply_eq_zero_or_one_of_isGlobalMax_of_ne_zero
    (fun r k ↦ nonneg_of_eq_zero_or_one (hA r k)) hopt (hc j)

/-- Explicit $2 \times 2$ counterexample with binary matrix $A_{ij} \in \{0, 1\}$, right-hand side
$\mathbf{b} = \mathbf{0}$, and objective $\mathbf{c} = (1, 0)^T$, for which $\mathbf{x}^* =
(0, 1/2)^T$ is a global minimum of $\mathbf{c}^T \mathbf{x}$ over $S(\mathbf{A}, \mathbf{0})$ yet
$x_1^* = 1/2 \notin \{0, 1\}$. -/
theorem theorem5_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    let c : Fin 2 → ℝ := ![1, 0]
    let xStar : Fin 2 → ℝ := ![0, 1 / 2]
    (∀ i j, A i j = 0 ∨ A i j = 1) ∧ IsGlobalMin A 0 c xStar ∧
      ¬ (xStar 1 = 0 ∨ xStar 1 = 1) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  let c : Fin 2 → ℝ := ![1, 0]
  let xStar : Fin 2 → ℝ := ![0, 1 / 2]
  have hA : ∀ i j, A i j = 0 ∨ A i j = 1 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [A]
  have hA_nonneg : ∀ i j, 0 ≤ A i j := fun i j ↦ nonneg_of_eq_zero_or_one (hA i j)
  have hx_feas : xStar ∈ feasibleSet A 0 := by
    rw [mem_feasibleSet_zero_iff hA_nonneg]
    refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun i j ↦ ?_⟩
    · fin_cases i <;> simp [xStar]
    · fin_cases i
      · simp [xStar]
      · simp [xStar]; norm_num
    · fin_cases i <;> fin_cases j <;> simp [A, xStar]
  refine ⟨hA, ⟨hx_feas, fun x hx ↦ ?_⟩, ?_⟩
  · have hx0 : 0 ≤ x 0 := (mem_feasibleSet_iff.mp hx).1.1 0
    have hcxStar : c ⬝ᵥ xStar = 0 := by
      change ∑ i : Fin 2, c i * xStar i = 0
      simp [c, xStar, Fin.sum_univ_two]
    have hcx : c ⬝ᵥ x = x 0 := by
      change ∑ i : Fin 2, c i * x i = x 0
      simp [c, Fin.sum_univ_two]
    linarith
  · simp

/-- Explicit $2 \times 2$ counterexample with binary matrix $A_{ij} \in \{0, 1\}$, right-hand side
$\mathbf{b} = \mathbf{0}$, and objective $\mathbf{c} = (-1, 0)^T$, for which $\mathbf{x}^* =
(0, 1/2)^T$ is a global maximum of $\mathbf{c}^T \mathbf{x}$ over $S(\mathbf{A}, \mathbf{0})$ yet
$x_1^* = 1/2 \notin \{0, 1\}$. -/
theorem corollary8_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    let c : Fin 2 → ℝ := ![-1, 0]
    let xStar : Fin 2 → ℝ := ![0, 1 / 2]
    (∀ i j, A i j = 0 ∨ A i j = 1) ∧ IsGlobalMax A 0 c xStar ∧
      ¬ (xStar 1 = 0 ∨ xStar 1 = 1) := by
  obtain ⟨hA, hmin, hnot⟩ := theorem5_counterexample
  refine ⟨hA, isGlobalMax_iff_isGlobalMin_neg.mpr ?_, hnot⟩
  have hneg : -![(-1 : ℝ), 0] = ![1, 0] := by
    ext i; fin_cases i <;> simp
  rwa [hneg]

end BinaryGlobalOptima

end BinaryOptimalityZeroRHS

attribute [nolint defsWithUnderscore]
  IsGlobalMin
  IsGlobalMax
  posObjSet
  negObjSet
  minCandidateVec
  maxCandidateVec

end Papers.arxiv_2309_12185
