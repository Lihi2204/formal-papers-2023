module

public import Papers.arxiv_2305_04932.Counterexamples
public import Papers.arxiv_2305_04932.GroupInvertibilityAndTrivialRange
public import Papers.arxiv_2305_04932.LyapunovSteinIdempotency
public import Papers.arxiv_2305_04932.MMatrixPreliminaries
public import Papers.arxiv_2305_04932.OperatorPreliminaries
public import Papers.arxiv_2305_04932.ZOperatorsAndStability

/-!
# On an Analogue of a Property of Singular $M$-matrices, for the Lyapunov and the Stein Operators

Formalization of:
* **Title**: On an Analogue of a Property of Singular $M$-matrices, for the Lyapunov and the
  Stein Operators
* **Authors**: A. M. Encinas, Samir Mondal, K. C. Sivakumar
* **Source**: `arXiv:2305.04932v1` (`main.tex`, CC0 1.0)

## Overview and Scope

This umbrella module re-exports the complete Lean 4 formalization of `arXiv:2305.04932v1` across
six modules strictly isolated inside `namespace Papers.«arxiv-2305.04932»`, and provides the
consolidating summary theorem (`Matrix.summary_table_trivialRangeMonotonicity`) for the
four-by-two classification table at the end of Section 4. Every theorem, lemma, proposition,
corollary, and counterexample is proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero additional axioms.

1. **Matrix group inverses, nonsingular $M$-matrices, and singular irreducible $M$-matrices**
   (`Papers.«arxiv-2305.04932».MMatrixPreliminaries`): matrix group inverse characterizations,
   positive stability, monotonicity and inverse nonnegativity, the seven-way Berman–Plemmons
   equivalence for nonsingular $M$-matrices (with the repaired spectral-shift inequality
   `perronRoot B < s` and a `2 × 2` counterexample to the printed `s < perronRoot B` typo),
   the five-part characterization of singular irreducible $M$-matrices, Plemmons' group-inverse
   characterization of range monotonicity, and trivial range monotonicity of singular irreducible
   $M$-matrices (`\label{trivrangemon}`).
2. **Proper cones, $Z$-operators, and positive-stable Lyapunov/Stein characterizations**
   (`Papers.«arxiv-2305.04932».ZOperatorsAndStability`): regularity of inner dual cones in
   finite-dimensional real Hilbert spaces, self-duality of $\mathbb{R}^n_+$ and $\mathcal{S}^n_+$,
   cone-orthogonality characterizations of $Z$-matrices, $Z$-operators on
   `Matrix.SymmFrobenius ι`, the symmetric Lyapunov operator `Matrix.lyapunovSymmMap` ($L_A$) and
   Stein operator `Matrix.steinSymmMap` ($S_A$), positive stable $Z$-operators, the Gowda–Song
   continuous-time Lyapunov equivalence (`\label{lyapunovcase}`), and the Gowda–Parthasarathy
   discrete-time Stein equivalence (`\label{steincase}`).
3. **Symmetric operator range monotonicity, standard basis, algebraic actions, and group
   inverses** (`Papers.«arxiv-2305.04932».OperatorPreliminaries`): range monotonicity and trivial
   range monotonicity on `Matrix.SymmFrobenius ι`, squared-operator equivalences, implied group
   invertibility, range monotonicity of idempotent operators (`\label{idemrangemonotone}`),
   upper-triangular symmetric basis `{E_{ij}}`, algebraic characterizations of $L_A^2 = L_A$ and
   $S_A^2 = S_A$, Robert's four-way characterization of operator group invertibility
   (`\label{rob}`), group invertibility of normal operators, and generalized $k$-potent operators
   (`\label{idemtripo}`, with the $\alpha \ne 0$ hypothesis repair and `2 × 2` counterexample when
   $\alpha = 0$).
4. **Lyapunov and Stein idempotency and $2 \times 2$ range-monotonicity examples**
   (`Papers.«arxiv-2305.04932».LyapunovSteinIdempotency`): Examples 3.1 and 3.2
   (`\label{remstein}`), algebraic properties of $L_A$ and $S_A$ (`\label{Ly:properties1}`,
   `\label{Ly:properties}`), definitions and spectral/algebraic characterizations of
   $L$-idempotency (`\label{Ly:ch}`) and $S$-idempotency (`\label{St:ch}`), and range monotonicity
   for idempotent Lyapunov and Stein operators (`\label{idem_result}`).
5. **Group invertibility and trivial range monotonicity of $L_A$ and $S_A$**
   (`Papers.«arxiv-2305.04932».GroupInvertibilityAndTrivialRange`): adjoint identities
   $L_A^* = L_{A^\top}$ and $S_A^* = S_{A^\top}$, existence of $L_A^\#$ and $S_A^\#$ when
   $A^2 = -I$, $A^2 = I$, $A^\top = -A$, or $A^\top = A$ (`\label{gpinvexist}`, including the
   group inverse $S_A^\# = \frac{1}{4} S_A$ when $A^2 = -I$), nonnegative stability and Schur
   semi-stability (`\label{remlyapunov}`), trivial range monotonicity for $A^2 = -I$, $A^2 = I$,
   and $A^\top = -A$ (`\label{trangemonotone}`), inverse and group-inverse corollaries, and
   illustrative $2 \times 2$ examples (`\label{illus_st(a)}`, `\label{illus_st(b)}`,
   `\label{illus_lyst}`).
6. **Counterexamples and higher-order block extensions**
   (`Papers.«arxiv-2305.04932».Counterexamples`): involutory Lyapunov counterexamples for $n = 2$
   and all $n \ge 2$ (`\label{invlyo}`), skew-symmetric Stein behavior for $n = 1$ and $n = 2$
   (`\label{skewssteinorder2}`), skew-symmetric Stein counterexamples for $n = 3$, $n = 4$,
   $n = 5$, and all $n \ge 3$ (`\label{skewsstein1}`, `\label{skewsstein2}`,
   `\label{skewsstein3}`), and the symmetric Stein counterexample for $n = 2$
   (`\label{symstein}`).

## Main declarations

* `Papers.«arxiv-2305.04932».Matrix.summary_table_trivialRangeMonotonicity` (this umbrella).
* `Papers.«arxiv-2305.04932».Matrix.IsZMatrix.nonsingularMMatrix_tfae`,
  `Papers.«arxiv-2305.04932».Matrix.IsSingularMMatrix.singularIrreducible_properties`,
  `Matrix.IsSingularMMatrix.isTriviallyRangeMonotone_of_isBlockIrreducible`
  (`MMatrixPreliminaries`).
* `Papers.«arxiv-2305.04932».Matrix.lyapunovSymmMap`,
  `Papers.«arxiv-2305.04932».Matrix.steinSymmMap`,
  `Papers.«arxiv-2305.04932».Matrix.lyapunovSymmMap_posDef_tfae`,
  `Papers.«arxiv-2305.04932».Matrix.steinSymmMap_posDef_tfae`,
  `Papers.«arxiv-2305.04932».Matrix.isPositiveStableZOperator_lyapunovSymmMap_iff`,
  `Papers.«arxiv-2305.04932».Matrix.isPositiveStableZOperator_steinSymmMap_iff`
  (`ZOperatorsAndStability`).
* `Papers.«arxiv-2305.04932».Matrix.SymmFrobenius.IsRangeMonotoneOp`,
  `Papers.«arxiv-2305.04932».Matrix.SymmFrobenius.IsTriviallyRangeMonotoneOp`,
  `Papers.«arxiv-2305.04932».Module.End.isGroupInvertible_tfae`,
  `Papers.«arxiv-2305.04932».Module.End.isGroupInvertible_iff_of_pow_eq_smul`
  (`OperatorPreliminaries`).
* `Papers.«arxiv-2305.04932».Matrix.IsLyapunovIdempotent`,
  `Papers.«arxiv-2305.04932».Matrix.isLyapunovIdempotent_iff_eq_zero_or_half_smul_one`,
  `Papers.«arxiv-2305.04932».Matrix.IsSteinIdempotent`,
  `Papers.«arxiv-2305.04932».Matrix.isSteinIdempotent_iff_sq_eq_self_or_neg`
  (`LyapunovSteinIdempotency`).
* `Papers.«arxiv-2305.04932».Matrix.isGroupInvertible_lyapunovSymmMap_and_steinSymmMap`,
  `Matrix.isTriviallyRangeMonotoneOp_lyapunovSymmMap_and_steinSymmMap_of_sq_eq_neg_one`,
  `Papers.«arxiv-2305.04932».Matrix.isTriviallyRangeMonotoneOp_steinSymmMap_of_sq_eq_one`,
  `Papers.«arxiv-2305.04932».Matrix.isTriviallyRangeMonotoneOp_lyapunovSymmMap_of_transpose_eq_neg`
  (`GroupInvertibilityAndTrivialRange`).
* `Papers.«arxiv-2305.04932».Matrix.exists_involutory_lyapunov_not_rangeMonotone`,
  `Matrix.not_isUnit_and_isTriviallyRangeMonotoneOp_steinSymmMap_skewFinTwo`,
  `Papers.«arxiv-2305.04932».Matrix.exists_skew_stein_not_triviallyRangeMonotone`,
  `Papers.«arxiv-2305.04932».Matrix.exists_symm_stein_not_rangeMonotone_fin_two`
  (`Counterexamples`).

## Source correspondence

Anchored to `main.tex` (`arXiv:2305.04932v1`):
* Section 1 (Introduction, lines 247–350): `\label{matrixcase}`, `\label{berplthm}`,
  `\label{trivrangemon}`.
* Section 2 (Preliminaries, lines 352–405): `\label{lyapunovcase}`, `\label{steincase}`.
* Section 3 (Main Results, lines 407–1086): `\label{remstein}`, `\label{idemrangemonotone}`,
  `\label{Ly:properties1}`, `\label{Ly:ch}`, `\label{Ly:properties}`, `\label{St:ch}`,
  `\label{idem_result}`, `\label{rob}`, `\label{idemtripo}`, `\label{gpinvexist}`,
  `\label{remlyapunov}`, `\label{trangemonotone}`, `\label{illus_st(a)}`, `\label{illus_st(b)}`,
  `\label{illus_lyst}`.
* Section 4 (Counterexamples, lines 1088–1302): `\label{cex}`, `\label{invlyo}`,
  `\label{skewssteinorder2}`, `\label{skewsstein1}`, `\label{skewsstein2}`,
  `\label{skewsstein3}`, `\label{symstein}`, and the summary classification table (lines
  1281–1301).
-/

public section

namespace Papers.arxiv_2305_04932

open scoped _root_.Matrix

namespace Matrix

/-- **Consolidation of the Section 4 summary classification table (`main.tex`, lines 1281–1301)**:
summarizes trivial range monotonicity of `lyapunovSymmMap A` ($L_A$) and `steinSymmMap A` ($S_A$)
across the four matrix classes ($A^2 = -I$, $A^2 = I$, $A^\top = -A$, and $A^\top = A$):
1. When $A^2 = -I$, both $L_A$ and $S_A$ are trivially range monotone for every finite order.
2. When $A^2 = I$, $S_A$ is trivially range monotone for every finite order, while for every
   $n \ge 2$ there exists an involutory matrix $A \in M_n(\mathbb{R})$ such that $L_A$ is not
   trivially range monotone.
3. When $A^\top = -A$, $L_A$ is trivially range monotone for every finite order; $S_A$ is
   trivially range monotone for the normalized $2 \times 2$ skew-symmetric matrices
   $\pm\begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$, whereas for every $n \ge 3$ there exists a
   skew-symmetric matrix $A \in M_n(\mathbb{R})$ such that $S_A$ is not trivially range monotone.
4. When $A^\top = A$, for every $n \ge 2$ there exists a symmetric matrix $A \in M_n(\mathbb{R})$
   such that $L_A$ is not trivially range monotone, and for $n = 2$ there exists a symmetric
   matrix $A \in M_2(\mathbb{R})$ such that $S_A$ is not trivially range monotone. -/
theorem summary_table_trivialRangeMonotonicity :
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ), A ^ 2 = -1 →
      SymmFrobenius.IsTriviallyRangeMonotoneOp (lyapunovSymmMap A) ∧
        SymmFrobenius.IsTriviallyRangeMonotoneOp (steinSymmMap A)) ∧
    ((∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ), A ^ 2 = 1 →
        SymmFrobenius.IsTriviallyRangeMonotoneOp (steinSymmMap A)) ∧
      ∀ n ≥ 2, ∃ A : Matrix (Fin n) (Fin n) ℝ,
        A ^ 2 = 1 ∧ ¬ SymmFrobenius.IsTriviallyRangeMonotoneOp (lyapunovSymmMap A)) ∧
    ((∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ), Aᵀ = -A →
        SymmFrobenius.IsTriviallyRangeMonotoneOp (lyapunovSymmMap A)) ∧
      (∀ A : Matrix (Fin 2) (Fin 2) ℝ, A = skewFinTwoPos ∨ A = skewFinTwoNeg →
        SymmFrobenius.IsTriviallyRangeMonotoneOp (steinSymmMap A)) ∧
      ∀ n ≥ 3, ∃ A : Matrix (Fin n) (Fin n) ℝ,
        Aᵀ = -A ∧ ¬ SymmFrobenius.IsTriviallyRangeMonotoneOp (steinSymmMap A)) ∧
    ((∀ n ≥ 2, ∃ A : Matrix (Fin n) (Fin n) ℝ,
        Aᵀ = A ∧ ¬ SymmFrobenius.IsTriviallyRangeMonotoneOp (lyapunovSymmMap A)) ∧
      ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
        Aᵀ = A ∧ ¬ SymmFrobenius.IsTriviallyRangeMonotoneOp (steinSymmMap A)) := by
  refine ⟨fun _ hA ↦
      isTriviallyRangeMonotoneOp_lyapunovSymmMap_and_steinSymmMap_of_sq_eq_neg_one hA,
    ⟨fun _ hA ↦ isTriviallyRangeMonotoneOp_steinSymmMap_of_sq_eq_one hA,
      fun n hn ↦ let ⟨A, hsq, _, _, hnot⟩ := exists_involutory_lyapunov_not_rangeMonotone n hn
        ⟨A, hsq, hnot⟩⟩,
    ⟨fun _ hA ↦ isTriviallyRangeMonotoneOp_lyapunovSymmMap_of_transpose_eq_neg hA,
      fun _ hA ↦ (not_isUnit_and_isTriviallyRangeMonotoneOp_steinSymmMap_skewFinTwo hA).2,
      exists_skew_stein_not_triviallyRangeMonotone⟩,
    ⟨fun n hn ↦ let ⟨A, _, hT, _, hnot⟩ := exists_involutory_lyapunov_not_rangeMonotone n hn
        ⟨A, hT, hnot⟩,
      let ⟨A, hT, _, _, hnot⟩ := exists_symm_stein_not_rangeMonotone_fin_two;
        ⟨A, hT, hnot⟩⟩⟩

end Matrix

end Papers.arxiv_2305_04932
