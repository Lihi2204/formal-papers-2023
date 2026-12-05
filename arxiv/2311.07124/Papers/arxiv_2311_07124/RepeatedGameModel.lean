module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daizhan Cheng, Changxi Li, "Design of
   zero-determinant strategies and its application to networked repeated games",
   arXiv:2311.07124, https://arxiv.org/abs/2311.07124v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_07124/README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import PaperLib.LinearAlgebra.SemiTensorProduct.Basic
public import PaperLib.LinearAlgebra.SemiTensorProduct.LexUnfolding
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic

import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution
import Mathlib.Tactic

/-!
# Semi-Tensor Structure Matrices and Profile Evolutionary Equations for Repeated Finite Games

This module formalizes the semi-tensor product (STP) algebraic representation of finite mappings,
conditionally independent stochastic transitions, finite non-cooperative games
$\mathcal{G}_{[n; k_1, \dots, k_n]}$, strategy evolutionary equations (SEE), and profile
evolutionary equations (PEE) under standard Lean axioms, corresponding to Subsections 2.1–2.2
and the primitivity criteria of Subsection 2.3 in Cheng and Li (`arXiv:2311.07124v1`).

## Main declarations

* `Papers.arxiv_2311_07124.deltaVec`, `Papers.arxiv_2311_07124.IsLogicalMatrix`,
  `Papers.arxiv_2311_07124.IsColRandomMatrix`: standard basis vectors $\delta_m^j \in \Delta_m$,
  logical matrices $\mathcal{L}_{m \times n}$, column-random matrices $\Upsilon_{m \times n}$,
  their bridge to `Matrix.colStochastic`, and STP vector evaluations via `Matrix.semiTensor`.
* `Papers.arxiv_2311_07124.structureMatrix`,
  `Papers.arxiv_2311_07124.existsUnique_structureMatrix`,
  `Papers.arxiv_2311_07124.errata_prop2_1_3_dim_mismatch`: unique logical structure matrix
  $M_f \in \mathcal{L}_{n \times m}$ of $f : \mathcal{D}_m \to \mathcal{D}_n$, and counterexample
  showing why $M_f \in \mathcal{L}_{m \times n}$ fails when $m \ne n$.
* `Papers.arxiv_2311_07124.lexKhatriRao`,
  `Papers.arxiv_2311_07124.existsUnique_multiStructureMatrix`,
  `Papers.arxiv_2311_07124.condIndepJointDist`,
  `Papers.arxiv_2311_07124.existsUnique_stochasticStructureMatrix`,
  `Papers.arxiv_2311_07124.errata_cor1_2_4_arity_mismatch`: lexicographic $m$-fold Khatri–Rao
  product $M_1 * \dots * M_m$, deterministic/stochastic multi-variable structure matrices, and
  counterexample to the $n$-fold product typo when $m \ne n$.
* `Papers.arxiv_2311_07124.FiniteGame`, `Papers.arxiv_2311_07124.FiniteGame.payoffRowVec`,
  `Papers.arxiv_2311_07124.seeStep`, `Papers.arxiv_2311_07124.peeMatrix`,
  `Papers.arxiv_2311_07124.peeOrbit`: finite games $\mathcal{G}_{[n; k_1, \dots, k_n]}$, unique
  payoff row vectors $V_i^c$, SEE, and PEE dynamics.
* `Papers.arxiv_2311_07124.twoByTwoStrategy`, `Papers.arxiv_2311_07124.twoByTwoPeeMatrix`,
  `Papers.arxiv_2311_07124.pressDysonMatrix`,
  `Papers.arxiv_2311_07124.errata_ex1_2_6_col_index`,
  `Papers.arxiv_2311_07124.not_isPrimitive_peeMatrix_boundary_example`,
  `Papers.arxiv_2311_07124.isPrimitive_peeMatrix_of_pos`: $2 \times 2$ memory-one PEE matrix,
  Press–Dyson equivalence, boundary non-primitivity witness, and strict-positivity primitivity.

## Source correspondence

* Section 1 notation (`main.tex` lines 202–221): `deltaVec`, `IsLogicalMatrix`, `IsColRandomMatrix`,
  `isColRandomMatrix_iff_mem_colStochastic`.
* Definition `\label{d2.1.1}` and Remark `\label{r2.1.2}`: `Matrix.semiTensor`,
  `Matrix.semiTensor_eq_mul`, `Matrix.semiTensor_assoc`, `Matrix.semiTensor_add_left`,
  `Matrix.semiTensor_add_right`, `semiTensor_stpColMat`, `stpRowMat_semiTensor_stpColMat`.
* Proposition `\label{p2.1.3}` (repaired $\mathcal{L}_{n \times m}$): `structureMatrix`,
  `existsUnique_structureMatrix`, `existsUnique_structureMatrix_unconstrained`,
  `existsUnique_structureMatrix_semiTensor`.
* Corollary `\label{c1.2.4}` (repaired $m$-fold) and Footnote `*`: `lexKhatriRao`,
  `lexKhatriRao_col_eq_iteratedSemiTensorVec`, `isLogicalMatrix_lexKhatriRao`,
  `existsUnique_multiStructureMatrix`.
* Corollary `\label{c1.2.5}` (repaired $m$-fold): `isColRandomMatrix_lexKhatriRao`,
  `condIndepJointDist`, `condIndepJointDist_marginal`, `existsUnique_stochasticStructureMatrix`.
* Definition `\label{d2.2.1}` and eqs. (2.2.1)–(2.2.701): `FiniteGame`, `FiniteGame.payoffRowVec`,
  `FiniteGame.existsUnique_payoffRowVec`, `seeStep`, `peeMatrix`,
  `peeMatrix_mulVec_marginal_eq_seeStep`, `peeOrbit`, `peeMatrix_mem_colStochastic`,
  `isProbDist_peeOrbit`.
* Example `\label{e1.2.6}` and Remark `\label{r1.2.7}`: `twoByTwoStrategy`, `twoByTwoPeeMatrix`,
  `twoByTwoPeeMatrix_col_entries`, `pressDysonSwap`, `pressDysonMatrix`,
  `transpose_reindex_twoByTwoPeeMatrix_eq_pressDysonMatrix`.
* Remark `\label{r2.3.2}`(i)–(ii): `not_isPrimitive_peeMatrix_boundary_example`,
  `peeMatrix_pos_of_pos`, `isPrimitive_peeMatrix_of_pos`, `isPrimitive_peeMatrix_of_mem_Ioo`.

## Formalization Notes

* Proposition `\label{p2.1.3}` (`arXiv:2311.07124v1`, p. 3): states
  $M_f \in \mathcal{L}_{m \times n}$ for $f : \mathcal{D}_m \to \mathcal{D}_n$; $f(x) = M_f x$
  requires $M_f \in \mathcal{L}_{n \times m}$ (`errata_prop2_1_3_dim_mismatch`).
* Corollaries `\label{c1.2.4}` and `\label{c1.2.5}` (`arXiv:2311.07124v1`, p. 3): write $M_F =
  M_1 * \dots * M_n$ instead of $M_1 * \dots * M_m \in \mathcal{M}_{\rho \times \kappa}$
  (`errata_cor1_2_4_arity_mismatch`).
* Example `\label{e1.2.6}`, eq. (2.2.8) (`arXiv:2311.07124v1`, p. 5): entry $(4, 4)$ of the second
  matrix writes $p^4_{1,2} p^1_{2,2}$ for $p^4_{1,2} p^4_{2,2}$, and the third matrix repeats
  $(p_1, p_2), (q_1, q_2)$ instead of $(p_1, \dots, p_4), (q_1, \dots, q_4)$
  (`errata_ex1_2_6_col_index`).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2311_07124

/-! ### 1. Standard basis vectors, logical matrices, column-random matrices, and STP actions -/

/-- Canonical standard basis vector $\delta_m^j \in \Delta_m \subset \mathbb{R}^m$ with entry $1$
at coordinate $j$ and $0$ elsewhere. -/
def deltaVec (m : ℕ) (j : Fin m) : Fin m → ℝ := Pi.single j 1
/-- Definitional expansion of `deltaVec`. -/
theorem deltaVec_def (m : ℕ) (j : Fin m) : deltaVec m j = Pi.single j 1 := rfl
/-- Coordinate evaluation of `deltaVec m j` at `i : Fin m`. -/
@[simp, grind =] theorem deltaVec_apply (m : ℕ) (j i : Fin m) :
    deltaVec m j i = if i = j then 1 else 0 := by rw [deltaVec_def, Pi.single_apply]
/-- Evaluating `deltaVec m j` at `j` returns $1$. -/
theorem deltaVec_self (m : ℕ) (j : Fin m) : deltaVec m j j = 1 := by simp
/-- Evaluating `deltaVec m j` at `i ≠ j` returns $0$. -/
theorem deltaVec_ne (m : ℕ) {j i : Fin m} (h : i ≠ j) : deltaVec m j i = 0 := by simp [h]
/-- Distinct indices in `Fin m` produce distinct basis vectors `deltaVec m j`. -/
theorem deltaVec_injective {m : ℕ} : Function.Injective (deltaVec m) := fun j₁ _ h ↦ by
  simpa using congr_fun h j₁
/-- Every standard basis vector $\delta_m^j$ is a probability distribution on `Fin m`. -/
theorem isProbDist_deltaVec (m : ℕ) (j : Fin m) : ProbabilityTheory.IsProbDist (deltaVec m j) :=
  ProbabilityTheory.isProbDist_pi_single j
/-- Multiplying a matrix $M$ on the right by $\delta_m^j$ extracts column $j$ of $M$. -/
@[simp, grind =] theorem mulVec_deltaVec {m n : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) :
    M *ᵥ deltaVec m j = fun r ↦ M r j := by rw [deltaVec_def, Matrix.mulVec_single_one]; rfl
/-- Taking the dot product of $v \in \mathbb{R}^m$ with $\delta_m^j$ extracts coordinate $j$. -/
@[simp, grind =] theorem dotProduct_deltaVec {m : ℕ} (v : Fin m → ℝ) (j : Fin m) :
    v ⬝ᵥ deltaVec m j = v j := by rw [deltaVec_def, dotProduct_single_one]

/-- Iterated row-major Kronecker product of basis vectors $\delta_{k_i}^{s_i}$ equals the encoded
profile basis vector $\delta_\kappa^{\mathrm{lex}(s)}$ where $\kappa = \prod_i k_i$. -/
theorem iteratedSemiTensorVec_deltaVec {n : ℕ} {k : Fin n → ℕ} (s : (i : Fin n) → Fin (k i)) :
    Matrix.iteratedSemiTensorVec (fun i ↦ deltaVec (k i) (s i)) =
      deltaVec (∏ i, k i) (Matrix.lexMultiIndexEquiv k s) := by
  ext r; rw [Matrix.iteratedSemiTensorVec_apply]
  by_cases hr : r = Matrix.lexMultiIndexEquiv k s
  · subst hr; simp
  · rw [deltaVec_ne _ hr]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp fun h ↦
      hr ((Matrix.lexMultiIndexEquiv k).symm_apply_eq.mp h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- For every family of marginal probability distributions $x_i$ on `Fin (k i)`, their iterated
semi-tensor product $\ltimes_{i=1}^n x_i$ is a probability distribution on `Fin (∏ i, k i)`. -/
theorem isProbDist_iteratedSemiTensorVec {n : ℕ} {k : Fin n → ℕ}
    {x : (i : Fin n) → Fin (k i) → ℝ} (hx : ∀ i, ProbabilityTheory.IsProbDist (x i)) :
    ProbabilityTheory.IsProbDist (Matrix.iteratedSemiTensorVec x) := by
  have heq : Matrix.iteratedSemiTensorVec x =
      ProbabilityTheory.prodTypeDist x ∘ (Matrix.lexMultiIndexEquiv k).symm := by ext r; simp
  rw [heq]
  exact (ProbabilityTheory.isProbDist_prodTypeDist hx).comp_equiv
    (Matrix.lexMultiIndexEquiv k).symm

/-- Left semi-tensor product of $M \in \mathcal{M}_{n \times m}$ with a column vector
`Matrix.stpColMat x` ($m \ne 0$) reindexes to `Matrix.stpColMat (M *ᵥ x)`. -/
theorem semiTensor_stpColMat {m n : ℕ} (hm : m ≠ 0) (M : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin m → ℝ) :
    Matrix.reindex
      (finCongr (by rw [Nat.lcm_self, Nat.div_self (Nat.pos_of_ne_zero hm), mul_one] :
        n * (Nat.lcm m m / m) = n))
      (finCongr (by rw [Nat.lcm_self, Nat.div_self (Nat.pos_of_ne_zero hm), mul_one] :
        1 * (Nat.lcm m m / m) = 1))
      (Matrix.semiTensor M (Matrix.stpColMat x)) = Matrix.stpColMat (M *ᵥ x) := by
  rw [Matrix.semiTensor_eq_mul hm]; ext r c; rw [Subsingleton.elim c 0]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Left semi-tensor product of a row vector `Matrix.stpRowMat v` with a column vector
`Matrix.stpColMat x` ($m \ne 0$) evaluates to the $1 \times 1$ matrix with entry `v ⬝ᵥ x`. -/
theorem stpRowMat_semiTensor_stpColMat {m : ℕ} (hm : m ≠ 0) (v x : Fin m → ℝ) :
    Matrix.reindex
      (finCongr (by rw [Nat.lcm_self, Nat.div_self (Nat.pos_of_ne_zero hm), mul_one] :
        1 * (Nat.lcm m m / m) = 1))
      (finCongr (by rw [Nat.lcm_self, Nat.div_self (Nat.pos_of_ne_zero hm), mul_one] :
        1 * (Nat.lcm m m / m) = 1))
      (Matrix.semiTensor (Matrix.stpRowMat v) (Matrix.stpColMat x)) =
      Matrix.of fun _ _ ↦ v ⬝ᵥ x := by
  rw [Matrix.semiTensor_eq_mul hm]; ext r c; rw [Subsingleton.elim r 0, Subsingleton.elim c 0]
  simp [Matrix.mul_apply, dotProduct]

/-- A real $m \times n$ matrix $L$ is a logical matrix ($L \in \mathcal{L}_{m \times n}$) if every
column of $L$ is a standard basis vector $\delta_m^r \in \Delta_m$. -/
def IsLogicalMatrix {m n : ℕ} (L : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ c : Fin n, ∃ r : Fin m, (fun i ↦ L i c) = deltaVec m r
/-- Definitional expansion of `IsLogicalMatrix`. -/
theorem isLogicalMatrix_def {m n : ℕ} (L : Matrix (Fin m) (Fin n) ℝ) :
    IsLogicalMatrix L = ∀ c : Fin n, ∃ r : Fin m, (fun i ↦ L i c) = deltaVec m r := rfl
/-- Column-wise characterization of `IsLogicalMatrix`. -/
@[grind =] theorem isLogicalMatrix_iff {m n : ℕ} {L : Matrix (Fin m) (Fin n) ℝ} :
    IsLogicalMatrix L ↔ ∀ c : Fin n, ∃ r : Fin m, (fun i ↦ L i c) = deltaVec m r := Iff.rfl
/-- The $m \times m$ identity matrix is a logical matrix. -/
theorem isLogicalMatrix_one (m : ℕ) : IsLogicalMatrix (1 : Matrix (Fin m) (Fin m) ℝ) :=
  fun c ↦ ⟨c, funext fun i ↦ by simp [Matrix.one_apply]⟩

/-- A real $m \times n$ matrix $A$ is a column-random matrix ($A \in \Upsilon_{m \times n}$) if
every column of $A$ is a probability distribution on `Fin m`. -/
def IsColRandomMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ c : Fin n, ProbabilityTheory.IsProbDist (fun r ↦ A r c)
/-- Definitional expansion of `IsColRandomMatrix`. -/
theorem isColRandomMatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    IsColRandomMatrix A = ∀ c : Fin n, ProbabilityTheory.IsProbDist (fun r ↦ A r c) := rfl
/-- Column-wise characterization of `IsColRandomMatrix`. -/
@[grind =] theorem isColRandomMatrix_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} :
    IsColRandomMatrix A ↔ ∀ c : Fin n, ProbabilityTheory.IsProbDist (fun r ↦ A r c) := Iff.rfl
/-- Every entry of a column-random matrix is nonnegative. -/
theorem IsColRandomMatrix.nonneg {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsColRandomMatrix A) (r : Fin m) (c : Fin n) : 0 ≤ A r c := (hA c).nonneg r
/-- Every column of a column-random matrix sums to $1$. -/
theorem IsColRandomMatrix.col_sum_eq_one {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsColRandomMatrix A) (c : Fin n) : ∑ r : Fin m, A r c = 1 := (hA c).sum_eq_one
/-- Every entry of a column-random matrix is at most $1$. -/
theorem IsColRandomMatrix.le_one {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsColRandomMatrix A) (r : Fin m) (c : Fin n) : A r c ≤ 1 := (hA c).le_one r
/-- Every logical matrix belongs to the class of column-random matrices
($\mathcal{L}_{m \times n} \subseteq \Upsilon_{m \times n}$). -/
theorem IsLogicalMatrix.isColRandomMatrix {m n : ℕ} {L : Matrix (Fin m) (Fin n) ℝ}
    (hL : IsLogicalMatrix L) : IsColRandomMatrix L := fun c ↦ by
  obtain ⟨r, hr⟩ := hL c; rw [hr]; exact isProbDist_deltaVec m r
/-- A square matrix $A \in \mathcal{M}_{m \times m}$ is column-random if and only if it belongs to
`Matrix.colStochastic ℝ (Fin m)`. -/
@[simp, grind =] theorem isColRandomMatrix_iff_mem_colStochastic {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} :
    IsColRandomMatrix A ↔ A ∈ Matrix.colStochastic ℝ (Fin m) := by
  rw [isColRandomMatrix_iff, Matrix.mem_colStochastic_iff_sum]
  simp only [ProbabilityTheory.isProbDist_iff, forall_and]
  exact and_congr_left' forall_comm

/-- Applying a rectangular column-random matrix $A \in \Upsilon_{m \times n}$ to a probability
distribution $x \in \Upsilon^n$ produces a probability distribution $A x \in \Upsilon^m$. -/
theorem IsColRandomMatrix.isProbDist_mulVec {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsColRandomMatrix A) {x : Fin n → ℝ} (hx : ProbabilityTheory.IsProbDist x) :
    ProbabilityTheory.IsProbDist (A *ᵥ x) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun r ↦ by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun c _ ↦ mul_nonneg (hA.nonneg r c) (hx.nonneg c), ?_⟩
  simp only [Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]
  calc ∑ c : Fin n, ∑ r : Fin m, A r c * x c
      = ∑ c : Fin n, (∑ r : Fin m, A r c) * x c :=
        Finset.sum_congr rfl fun c _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ c : Fin n, x c := Finset.sum_congr rfl fun c _ ↦ by rw [hA.col_sum_eq_one c, one_mul]
    _ = 1 := hx.sum_eq_one

/-! ### 2. Structure matrix of a finite mapping and dimension-mismatch errata witness -/

/-- The structure matrix $M_f \in \mathcal{L}_{n \times m}$ of a finite mapping
$f : \mathcal{D}_m \to \mathcal{D}_n$, whose $c$-th column is $\delta_n^{f(c)}$. -/
def structureMatrix {m n : ℕ} (f : Fin m → Fin n) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun r c ↦ deltaVec n (f c) r
/-- Definitional expansion of `structureMatrix`. -/
theorem structureMatrix_def {m n : ℕ} (f : Fin m → Fin n) :
    structureMatrix f = Matrix.of fun r c ↦ deltaVec n (f c) r := rfl
/-- Entrywise evaluation of `structureMatrix f`. -/
@[simp, grind =] theorem structureMatrix_apply {m n : ℕ} (f : Fin m → Fin n)
    (r : Fin n) (c : Fin m) :
    structureMatrix f r c = if r = f c then 1 else 0 := by simp [structureMatrix_def]
/-- Column $c$ of `structureMatrix f` equals $\delta_n^{f(c)}$. -/
theorem structureMatrix_col {m n : ℕ} (f : Fin m → Fin n) (c : Fin m) :
    (fun r ↦ structureMatrix f r c) = deltaVec n (f c) := rfl
/-- For every mapping $f : \mathrm{Fin}\,m \to \mathrm{Fin}\,n$, `structureMatrix f` is a logical
matrix in $\mathcal{L}_{n \times m}$. -/
theorem isLogicalMatrix_structureMatrix {m n : ℕ} (f : Fin m → Fin n) :
    IsLogicalMatrix (structureMatrix f) := fun c ↦ ⟨f c, rfl⟩
/-- Evaluating `structureMatrix f` on the basis vector $\delta_m^j$ yields $\delta_n^{f(j)}$. -/
@[grind =] theorem structureMatrix_mulVec_deltaVec {m n : ℕ} (f : Fin m → Fin n) (j : Fin m) :
    structureMatrix f *ᵥ deltaVec m j = deltaVec n (f j) := by
  rw [mulVec_deltaVec, structureMatrix_col]
/-- Composition of finite mappings corresponds to matrix multiplication of structure matrices. -/
theorem structureMatrix_comp {l m n : ℕ} (g : Fin m → Fin n) (f : Fin l → Fin m) :
    structureMatrix (g ∘ f) = structureMatrix g * structureMatrix f := by
  ext r c; simp [Matrix.mul_apply]
/-- The assignment $f \mapsto M_f$ from finite mappings $\mathrm{Fin}\,m \to \mathrm{Fin}\,n$ to
$n \times m$ matrices is injective. -/
theorem structureMatrix_injective {m n : ℕ} : Function.Injective (@structureMatrix m n) :=
  fun _ _ h ↦ funext fun c ↦ deltaVec_injective (by rw [← structureMatrix_col,
    ← structureMatrix_col, h])

/-- Canonical bijection between logical matrices in $\mathcal{L}_{n \times m}$ and finite mappings
$\mathrm{Fin}\,m \to \mathrm{Fin}\,n$. -/
noncomputable def logicalMatrixEquivFun (m n : ℕ) :
    {M : Matrix (Fin n) (Fin m) ℝ // IsLogicalMatrix M} ≃ (Fin m → Fin n) where
  toFun M c := (M.2 c).choose
  invFun f := ⟨structureMatrix f, isLogicalMatrix_structureMatrix f⟩
  left_inv M := Subtype.ext <| Matrix.ext fun r c ↦ by
    simpa [structureMatrix_apply, deltaVec_apply] using (congr_fun (M.2 c).choose_spec r).symm
  right_inv f := funext fun c ↦
    deltaVec_injective ((isLogicalMatrix_structureMatrix f c).choose_spec.symm)

/-- Any matrix $M \in \mathcal{M}_{n \times m}$ sending $\delta_m^j$ to $\delta_n^{f(j)}$ for all
$j \in \mathrm{Fin}\,m$ coincides with `structureMatrix f`. -/
theorem eq_structureMatrix_of_mulVec_deltaVec {m n : ℕ} {f : Fin m → Fin n}
    {M : Matrix (Fin n) (Fin m) ℝ}
    (hM : ∀ j : Fin m, M *ᵥ deltaVec m j = deltaVec n (f j)) : M = structureMatrix f := by
  ext r c; simpa [structureMatrix_apply, deltaVec_apply] using congr_fun (hM c) r
/-- Existence and uniqueness of the structure matrix $M_f \in \mathcal{L}_{n \times m}$
representing a finite mapping $f : \mathcal{D}_m \to \mathcal{D}_n$ via $M_f \delta_m^j =
\delta_n^{f(j)}$. -/
theorem existsUnique_structureMatrix {m n : ℕ} (f : Fin m → Fin n) :
    ∃! M : Matrix (Fin n) (Fin m) ℝ,
      IsLogicalMatrix M ∧ ∀ j : Fin m, M *ᵥ deltaVec m j = deltaVec n (f j) :=
  ⟨structureMatrix f, ⟨isLogicalMatrix_structureMatrix f, structureMatrix_mulVec_deltaVec f⟩,
    fun _ ⟨_, hM⟩ ↦ eq_structureMatrix_of_mulVec_deltaVec hM⟩
/-- Unconstrained uniqueness of the structure matrix over all real $n \times m$ matrices. -/
theorem existsUnique_structureMatrix_unconstrained {m n : ℕ} (f : Fin m → Fin n) :
    ∃! M : Matrix (Fin n) (Fin m) ℝ, ∀ j : Fin m, M *ᵥ deltaVec m j = deltaVec n (f j) :=
  ⟨structureMatrix f, structureMatrix_mulVec_deltaVec f, fun _ hM ↦
    eq_structureMatrix_of_mulVec_deltaVec hM⟩

/-- Semi-tensor product form of structure-matrix existence and uniqueness ($m \ne 0$): $M_f$ is
the unique matrix in $\mathcal{L}_{n \times m}$ satisfying $M_f \ltimes \delta_m^j =
\delta_n^{f(j)}$ as column matrices. -/
theorem existsUnique_structureMatrix_semiTensor {m n : ℕ} (hm : m ≠ 0) (f : Fin m → Fin n) :
    ∃! M : Matrix (Fin n) (Fin m) ℝ,
      IsLogicalMatrix M ∧
      ∀ j : Fin m,
        Matrix.reindex
          (finCongr (by rw [Nat.lcm_self, Nat.div_self (Nat.pos_of_ne_zero hm), mul_one] :
            n * (Nat.lcm m m / m) = n))
          (finCongr (by rw [Nat.lcm_self, Nat.div_self (Nat.pos_of_ne_zero hm), mul_one] :
            1 * (Nat.lcm m m / m) = 1))
          (Matrix.semiTensor M (Matrix.stpColMat (deltaVec m j))) =
          Matrix.stpColMat (deltaVec n (f j)) := by
  refine ⟨structureMatrix f, ⟨isLogicalMatrix_structureMatrix f, fun j ↦ ?_⟩, ?_⟩
  · rw [semiTensor_stpColMat hm, structureMatrix_mulVec_deltaVec]
  · rintro M ⟨-, hM⟩
    refine eq_structureMatrix_of_mulVec_deltaVec fun j ↦ funext fun r ↦ ?_
    have hj := hM j; rw [semiTensor_stpColMat hm] at hj
    simpa using congr_fun (congr_fun hj r) 0

/-- Dimension-mismatch counterexample on $m = 2, n = 3$: for $M \in \mathcal{M}_{2 \times 3}$ and
$x \in \mathcal{M}_{2 \times 1}$, the semi-tensor product $M \ltimes x$ has size $4 \times 3$
(neither $3$ rows nor $1$ column), and no injective assignment can represent mappings
$\mathrm{Fin}\,2 \to \mathrm{Fin}\,3$ (cardinality $3^2 = 9$) inside $\mathcal{L}_{2 \times 3}$
(cardinality $2^3 = 8$). -/
theorem errata_prop2_1_3_dim_mismatch :
    (2 * (Nat.lcm 3 2 / 3) = 4 ∧ 2 * (Nat.lcm 3 2 / 3) ≠ 3) ∧
    (1 * (Nat.lcm 3 2 / 2) = 3 ∧ 1 * (Nat.lcm 3 2 / 2) ≠ 1) ∧
    (∃ (M : Matrix (Fin 2) (Fin 3) ℝ) (x : Matrix (Fin 2) (Fin 1) ℝ),
      IsLogicalMatrix M ∧ x = Matrix.stpColMat (deltaVec 2 0) ∧
      Matrix.semiTensor M x ≠ 0) ∧
    ¬ ∃ ι : (Fin 2 → Fin 3) → {M : Matrix (Fin 2) (Fin 3) ℝ // IsLogicalMatrix M},
      Function.Injective ι := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · let M : Matrix (Fin 2) (Fin 3) ℝ := structureMatrix fun _ ↦ 0
    let x : Matrix (Fin 2) (Fin 1) ℝ := Matrix.stpColMat (deltaVec 2 0)
    refine ⟨M, x, isLogicalMatrix_structureMatrix _, rfl, fun hzero ↦ ?_⟩
    let cEq := (Nat.mul_div_cancel' (Nat.dvd_lcm_left 3 2)).trans
      (Nat.mul_div_cancel' (Nat.dvd_lcm_right 3 2)).symm
    let r₀ : Fin (2 * (Nat.lcm 3 2 / 3)) := finProdFinEquiv (0, ⟨0, by decide⟩)
    let c₀ : Fin (1 * (Nat.lcm 3 2 / 2)) := finProdFinEquiv (0, ⟨0, by decide⟩)
    let u₀ : Fin (3 * (Nat.lcm 3 2 / 3)) := finProdFinEquiv (0, ⟨0, by decide⟩)
    let v₀ : Fin (2 * (Nat.lcm 3 2 / 2)) := finProdFinEquiv (0, ⟨0, by decide⟩)
    have h00 : Matrix.semiTensor M x r₀ c₀ = 0 := by rw [hzero, Matrix.zero_apply]
    rw [Matrix.semiTensor_def, Matrix.mul_apply] at h00
    have hcast : Fin.cast cEq u₀ = v₀ := by ext; simp [u₀, v₀, finProdFinEquiv_apply_val]
    have hterm : PaperLib.Matrix.kroneckerReindex M
          (1 : Matrix (Fin (Nat.lcm 3 2 / 3)) _ ℝ) r₀ u₀ *
        (PaperLib.Matrix.kroneckerReindex x
          (1 : Matrix (Fin (Nat.lcm 3 2 / 2)) _ ℝ)).submatrix
          (Fin.cast cEq) id u₀ c₀ = 1 := by
      rw [Matrix.submatrix_apply, hcast]
      simp only [r₀, c₀, u₀, v₀, id_eq, Matrix.kroneckerReindex_eq_submatrix_kronecker,
        Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kronecker_apply]
      simp [M, x]
    have hnn : ∀ u : Fin (3 * (Nat.lcm 3 2 / 3)),
        0 ≤ PaperLib.Matrix.kroneckerReindex M
            (1 : Matrix (Fin (Nat.lcm 3 2 / 3)) _ ℝ) r₀ u *
          (PaperLib.Matrix.kroneckerReindex x
            (1 : Matrix (Fin (Nat.lcm 3 2 / 2)) _ ℝ)).submatrix
            (Fin.cast cEq) id u c₀ := fun u ↦ by
      obtain ⟨⟨a₁, a₂⟩, rfl⟩ := finProdFinEquiv.surjective u
      obtain ⟨⟨b₁, b₂⟩, hb⟩ := finProdFinEquiv.surjective
        (Fin.cast cEq (finProdFinEquiv (a₁, a₂)))
      rw [Matrix.submatrix_apply, ← hb]
      simp only [r₀, c₀, id_eq, Matrix.kroneckerReindex_eq_submatrix_kronecker,
        Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kronecker_apply]
      refine mul_nonneg (mul_nonneg ?_ ?_) (mul_nonneg ?_ ?_)
      · simp only [M, structureMatrix_apply]; split_ifs <;> norm_num
      · simp only [Matrix.one_apply]; split_ifs <;> norm_num
      · simp only [x, Matrix.stpColMat_apply, deltaVec_apply]; split_ifs <;> norm_num
      · simp only [Matrix.one_apply]; split_ifs <;> norm_num
    have hle := Finset.single_le_sum (fun u _ ↦ hnn u) (Finset.mem_univ u₀)
    linarith
  · rintro ⟨ι, hι⟩
    have hcard := Fintype.card_le_of_injective (logicalMatrixEquivFun 3 2 ∘ ι)
      ((logicalMatrixEquivFun 3 2).injective.comp hι)
    revert hcard; decide

/-! ### 3. Lexicographic Khatri–Rao product and multi-variable structure matrices -/

/-- Row-major (alphabetic) $m$-fold Khatri–Rao product $M_1 * \dots * M_m \in
\mathcal{M}_{\rho \times \kappa}$ ($\rho = \prod_{j=1}^m p_j$) obtained by reindexing the row space
of `Matrix.piKhatriRao M` along `Matrix.lexMultiIndexEquiv p`. -/
def lexKhatriRao {m : ℕ} {p : Fin m → ℕ} {κ : ℕ}
    (M : (j : Fin m) → Matrix (Fin (p j)) (Fin κ) ℝ) : Matrix (Fin (∏ j, p j)) (Fin κ) ℝ :=
  (Matrix.piKhatriRao M).submatrix (Matrix.lexMultiIndexEquiv p).symm id
/-- Definitional expansion of `lexKhatriRao`. -/
theorem lexKhatriRao_def {m : ℕ} {p : Fin m → ℕ} {κ : ℕ}
    (M : (j : Fin m) → Matrix (Fin (p j)) (Fin κ) ℝ) :
    lexKhatriRao M = (Matrix.piKhatriRao M).submatrix (Matrix.lexMultiIndexEquiv p).symm id := rfl
/-- Entrywise evaluation of `lexKhatriRao M` at row `r` and column `c`. -/
@[simp, grind =] theorem lexKhatriRao_apply {m : ℕ} {p : Fin m → ℕ} {κ : ℕ}
    (M : (j : Fin m) → Matrix (Fin (p j)) (Fin κ) ℝ) (r : Fin (∏ j, p j)) (c : Fin κ) :
    lexKhatriRao M r c = ∏ j : Fin m, M j ((Matrix.lexMultiIndexEquiv p).symm r j) c := rfl
/-- Evaluation of `lexKhatriRao M` at an encoded multi-index row `lexMultiIndexEquiv p b`. -/
@[grind =] theorem lexKhatriRao_lexMultiIndexEquiv {m : ℕ} {p : Fin m → ℕ} {κ : ℕ}
    (M : (j : Fin m) → Matrix (Fin (p j)) (Fin κ) ℝ) (b : (j : Fin m) → Fin (p j)) (c : Fin κ) :
    lexKhatriRao M (Matrix.lexMultiIndexEquiv p b) c = ∏ j : Fin m, M j (b j) c := by simp
/-- Each column $c$ of `lexKhatriRao M` equals the iterated semi-tensor product of the $c$-th
columns of $M_1, \dots, M_m$: $\mathrm{Col}_c(M_1 * \dots * M_m) = \ltimes_{j=1}^m
\mathrm{Col}_c(M_j)$. -/
theorem lexKhatriRao_col_eq_iteratedSemiTensorVec {m : ℕ} {p : Fin m → ℕ} {κ : ℕ}
    (M : (j : Fin m) → Matrix (Fin (p j)) (Fin κ) ℝ) (c : Fin κ) :
    (fun r ↦ lexKhatriRao M r c) = Matrix.iteratedSemiTensorVec (fun j a ↦ M j a c) := by
  ext r; simp
/-- Two-factor specialization of `lexKhatriRao`, matching `Matrix.khatriRao (M 0) (M 1)` along
`finProdFinEquiv`. -/
theorem lexKhatriRao_fin_two_apply {p : Fin 2 → ℕ} {κ : ℕ}
    (M : (j : Fin 2) → Matrix (Fin (p j)) (Fin κ) ℝ) (a : Fin (p 0)) (b : Fin (p 1)) (c : Fin κ) :
    lexKhatriRao M (finCongr (Fin.prod_univ_two p).symm (finProdFinEquiv (a, b))) c =
      (M 0).khatriRao (M 1) (a, b) c := by
  let idx : (j : Fin 2) → Fin (p j) := Fin.cons a (Fin.cons b finZeroElim)
  have hidx : Matrix.lexMultiIndexEquiv p idx =
      finCongr (Fin.prod_univ_two p).symm (finProdFinEquiv (a, b)) := by
    simpa [idx] using Matrix.lexMultiIndexEquiv_fin_two p idx
  rw [← hidx, lexKhatriRao_lexMultiIndexEquiv, Fin.prod_univ_two]; simp [idx]
/-- The lexicographic Khatri–Rao product of logical matrices is a logical matrix. -/
theorem isLogicalMatrix_lexKhatriRao {m : ℕ} {p : Fin m → ℕ} {κ : ℕ}
    {M : (j : Fin m) → Matrix (Fin (p j)) (Fin κ) ℝ} (hM : ∀ j, IsLogicalMatrix (M j)) :
    IsLogicalMatrix (lexKhatriRao M) := fun c ↦ by
  choose b hb using fun j ↦ hM j c
  refine ⟨Matrix.lexMultiIndexEquiv p b, ?_⟩
  rw [lexKhatriRao_col_eq_iteratedSemiTensorVec, show (fun j a ↦ M j a c) =
    fun j ↦ deltaVec (p j) (b j) from funext hb, iteratedSemiTensorVec_deltaVec]
/-- The lexicographic Khatri–Rao product of column-random matrices is a column-random matrix. -/
theorem isColRandomMatrix_lexKhatriRao {m : ℕ} {p : Fin m → ℕ} {κ : ℕ}
    {M : (j : Fin m) → Matrix (Fin (p j)) (Fin κ) ℝ} (hM : ∀ j, IsColRandomMatrix (M j)) :
    IsColRandomMatrix (lexKhatriRao M) := fun c ↦ by
  rw [lexKhatriRao_col_eq_iteratedSemiTensorVec]
  exact isProbDist_iteratedSemiTensorVec fun j ↦ hM j c

/-- Multi-variable deterministic structure matrix theorem: if $M_j \in
\mathcal{M}_{p_j \times \kappa}$ represents $f_j : \prod_{i=1}^n \mathcal{D}_{k_i} \to
\mathcal{D}_{p_j}$ via $M_j (\ltimes_{i=1}^n \delta_{k_i}^{x_i}) = \delta_{p_j}^{f_j(x)}$, then
$M_F = M_1 * \dots * M_m \in \mathcal{L}_{\rho \times \kappa}$ is logical and is the unique
$\rho \times \kappa$ matrix satisfying $M_F (\ltimes_{i=1}^n \delta_{k_i}^{x_i}) =
\ltimes_{j=1}^m \delta_{p_j}^{f_j(x)}$ for all $x$. -/
theorem existsUnique_multiStructureMatrix {n m : ℕ} {k : Fin n → ℕ} {p : Fin m → ℕ}
    (f : (j : Fin m) → ((i : Fin n) → Fin (k i)) → Fin (p j))
    (M : (j : Fin m) → Matrix (Fin (p j)) (Fin (∏ i, k i)) ℝ)
    (hM : ∀ (j : Fin m) (x : (i : Fin n) → Fin (k i)),
      M j *ᵥ Matrix.iteratedSemiTensorVec (fun i ↦ deltaVec (k i) (x i)) =
        deltaVec (p j) (f j x)) :
    IsLogicalMatrix (lexKhatriRao M) ∧
    (∀ x : (i : Fin n) → Fin (k i),
      lexKhatriRao M *ᵥ Matrix.iteratedSemiTensorVec (fun i ↦ deltaVec (k i) (x i)) =
        Matrix.iteratedSemiTensorVec (fun j ↦ deltaVec (p j) (f j x))) ∧
    ∃! M_F : Matrix (Fin (∏ j, p j)) (Fin (∏ i, k i)) ℝ,
      ∀ x : (i : Fin n) → Fin (k i),
        M_F *ᵥ Matrix.iteratedSemiTensorVec (fun i ↦ deltaVec (k i) (x i)) =
          Matrix.iteratedSemiTensorVec (fun j ↦ deltaVec (p j) (f j x)) := by
  have hcol : ∀ (j : Fin m) (x : (i : Fin n) → Fin (k i)),
      (fun a ↦ M j a (Matrix.lexMultiIndexEquiv k x)) = deltaVec (p j) (f j x) :=
    fun j x ↦ by simpa [iteratedSemiTensorVec_deltaVec] using hM j x
  have hM_log : ∀ j, IsLogicalMatrix (M j) := fun j c ↦ by
    obtain ⟨x, rfl⟩ := (Matrix.lexMultiIndexEquiv k).surjective c; exact ⟨f j x, hcol j x⟩
  have heval : ∀ x : (i : Fin n) → Fin (k i),
      lexKhatriRao M *ᵥ Matrix.iteratedSemiTensorVec (fun i ↦ deltaVec (k i) (x i)) =
        Matrix.iteratedSemiTensorVec (fun j ↦ deltaVec (p j) (f j x)) := fun x ↦ by
    rw [iteratedSemiTensorVec_deltaVec, mulVec_deltaVec, lexKhatriRao_col_eq_iteratedSemiTensorVec]
    exact congrArg Matrix.iteratedSemiTensorVec (funext fun j ↦ hcol j x)
  refine ⟨isLogicalMatrix_lexKhatriRao hM_log, heval, lexKhatriRao M, heval, fun N hN ↦ ?_⟩
  ext r c; obtain ⟨x, rfl⟩ := (Matrix.lexMultiIndexEquiv k).surjective c
  have hx := congr_fun (hN x) r; have hl := congr_fun (heval x) r
  rw [iteratedSemiTensorVec_deltaVec, mulVec_deltaVec] at hx hl
  exact hx.trans hl.symm

/-- Conditionally independent joint output distribution on `Fin (∏ j, p j)` induced by transition
matrices $M_j \in \mathcal{M}_{p_j \times \kappa}$ and input profile distribution
$x \in \mathbb{R}^\kappa$: at joint outcome $q = \mathrm{lex}(b_1, \dots, b_m)$,
$y_q = \sum_{r=1}^\kappa (\prod_{j=1}^m M_j(b_j, r)) x_r$. -/
def condIndepJointDist {m κ : ℕ} {p : Fin m → ℕ}
    (M : (j : Fin m) → Matrix (Fin (p j)) (Fin κ) ℝ) (x : Fin κ → ℝ) : Fin (∏ j, p j) → ℝ :=
  fun q ↦ ∑ r : Fin κ, (∏ j : Fin m, M j ((Matrix.lexMultiIndexEquiv p).symm q j) r) * x r
/-- Definitional expansion of `condIndepJointDist`. -/
theorem condIndepJointDist_def {m κ : ℕ} {p : Fin m → ℕ}
    (M : (j : Fin m) → Matrix (Fin (p j)) (Fin κ) ℝ) (x : Fin κ → ℝ) :
    condIndepJointDist M x =
      fun q ↦ ∑ r : Fin κ, (∏ j : Fin m, M j ((Matrix.lexMultiIndexEquiv p).symm q j) r) * x r :=
  rfl
/-- Coordinate evaluation of `condIndepJointDist M x` at `q : Fin (∏ j, p j)`. -/
@[simp, grind =] theorem condIndepJointDist_apply {m κ : ℕ} {p : Fin m → ℕ}
    (M : (j : Fin m) → Matrix (Fin (p j)) (Fin κ) ℝ) (x : Fin κ → ℝ) (q : Fin (∏ j, p j)) :
    condIndepJointDist M x q =
      ∑ r : Fin κ, (∏ j : Fin m, M j ((Matrix.lexMultiIndexEquiv p).symm q j) r) * x r := rfl
/-- Coordinate evaluation of `condIndepJointDist M x` at `Matrix.lexMultiIndexEquiv p b`. -/
@[grind =] theorem condIndepJointDist_lexMultiIndexEquiv {m κ : ℕ} {p : Fin m → ℕ}
    (M : (j : Fin m) → Matrix (Fin (p j)) (Fin κ) ℝ) (x : Fin κ → ℝ)
    (b : (j : Fin m) → Fin (p j)) :
    condIndepJointDist M x (Matrix.lexMultiIndexEquiv p b) =
      ∑ r : Fin κ, (∏ j : Fin m, M j (b j) r) * x r := by simp
/-- Linear representation of `condIndepJointDist M x` as `(lexKhatriRao M) *ᵥ x`. -/
theorem condIndepJointDist_eq_lexKhatriRao_mulVec {m κ : ℕ} {p : Fin m → ℕ}
    (M : (j : Fin m) → Matrix (Fin (p j)) (Fin κ) ℝ) (x : Fin κ → ℝ) :
    condIndepJointDist M x = lexKhatriRao M *ᵥ x := by ext q; simp [Matrix.mulVec, dotProduct]
/-- When each $M_j$ is column-random and $x$ is a probability distribution, the conditionally
independent joint output `condIndepJointDist M x` is a probability distribution. -/
theorem isProbDist_condIndepJointDist {m κ : ℕ} {p : Fin m → ℕ}
    {M : (j : Fin m) → Matrix (Fin (p j)) (Fin κ) ℝ} (hM : ∀ j, IsColRandomMatrix (M j))
    {x : Fin κ → ℝ} (hx : ProbabilityTheory.IsProbDist x) :
    ProbabilityTheory.IsProbDist (condIndepJointDist M x) := by
  rw [condIndepJointDist_eq_lexKhatriRao_mulVec]
  exact (isColRandomMatrix_lexKhatriRao hM).isProbDist_mulVec hx

/-- When every $M_l$ ($l = 1, \dots, m$) is column-random, marginalizing `condIndepJointDist M x`
onto coordinate $j$ recovers $y_j = M_j x$. -/
theorem condIndepJointDist_marginal {m κ : ℕ} {p : Fin m → ℕ}
    {M : (j : Fin m) → Matrix (Fin (p j)) (Fin κ) ℝ} (hM : ∀ j, IsColRandomMatrix (M j))
    (x : Fin κ → ℝ) (j : Fin m) :
    (fun a : Fin (p j) ↦
      ∑ q ∈ Finset.univ.filter (fun q ↦ (Matrix.lexMultiIndexEquiv p).symm q j = a),
        condIndepJointDist M x q) = M j *ᵥ x := by
  ext a; rw [Finset.sum_filter, ← (Matrix.lexMultiIndexEquiv p).sum_comp]
  simp only [Equiv.symm_apply_apply, condIndepJointDist_lexMultiIndexEquiv]
  rw [ProbabilityTheory.sum_typeProfile_eq_sum_otherTypes j, Finset.sum_eq_single a]
  · simp only [ProbabilityTheory.extendProfile_self, ↓reduceIte]
    rw [Finset.sum_comm]; simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_mul]; congr 1
    have hfact : ∀ bo : ProbabilityTheory.OtherTypes (fun l ↦ Fin (p l)) j,
        (∏ l : Fin m, M l (ProbabilityTheory.extendProfile j a bo l) r) =
          M j a r * ProbabilityTheory.otherTypeDist (fun l u ↦ M l u r) j bo :=
      fun bo ↦ ProbabilityTheory.prodTypeDist_extendProfile (fun l u ↦ M l u r) j a bo
    simp_rw [hfact, ← Finset.mul_sum,
      ProbabilityTheory.sum_otherTypeDist (fun l ↦ hM l r) j, mul_one]
  · intro b _ hb; exact Finset.sum_eq_zero fun bo _ ↦ by simp [hb]
  · simp

/-- Stochastic multi-variable structure matrix theorem: for column-random component transitions
$M_j \in \Upsilon_{p_j \times \kappa}$, the $m$-fold Khatri–Rao product $M_F = M_1 * \dots * M_m$
lies in $\Upsilon_{\rho \times \kappa}$, evaluates to the conditionally independent joint output
distribution (with $j$-th marginal $M_j x$), and is the unique $\rho \times \kappa$ matrix doing so
across all product input distributions $x = \ltimes_{i=1}^n x_i$ ($x_i \in \Upsilon^{k_i}$). -/
theorem existsUnique_stochasticStructureMatrix {n m : ℕ} {k : Fin n → ℕ} {p : Fin m → ℕ}
    (M : (j : Fin m) → Matrix (Fin (p j)) (Fin (∏ i, k i)) ℝ)
    (hM : ∀ j, IsColRandomMatrix (M j)) :
    IsColRandomMatrix (lexKhatriRao M) ∧
    (∀ x : (i : Fin n) → Fin (k i) → ℝ, (∀ i, ProbabilityTheory.IsProbDist (x i)) →
      ProbabilityTheory.IsProbDist (condIndepJointDist M (Matrix.iteratedSemiTensorVec x)) ∧
      (∀ j : Fin m,
        (fun a : Fin (p j) ↦
          ∑ q ∈ Finset.univ.filter (fun q ↦ (Matrix.lexMultiIndexEquiv p).symm q j = a),
            condIndepJointDist M (Matrix.iteratedSemiTensorVec x) q) =
          M j *ᵥ Matrix.iteratedSemiTensorVec x) ∧
      lexKhatriRao M *ᵥ Matrix.iteratedSemiTensorVec x =
        condIndepJointDist M (Matrix.iteratedSemiTensorVec x)) ∧
    ∃! M_F : Matrix (Fin (∏ j, p j)) (Fin (∏ i, k i)) ℝ,
      ∀ x : (i : Fin n) → Fin (k i) → ℝ, (∀ i, ProbabilityTheory.IsProbDist (x i)) →
        M_F *ᵥ Matrix.iteratedSemiTensorVec x =
          condIndepJointDist M (Matrix.iteratedSemiTensorVec x) := by
  refine ⟨isColRandomMatrix_lexKhatriRao hM, fun x hx ↦
    ⟨isProbDist_condIndepJointDist hM (isProbDist_iteratedSemiTensorVec hx),
      condIndepJointDist_marginal hM _, (condIndepJointDist_eq_lexKhatriRao_mulVec M _).symm⟩,
    lexKhatriRao M, fun x _ ↦ (condIndepJointDist_eq_lexKhatriRao_mulVec M _).symm, fun N hN ↦ ?_⟩
  ext r c; obtain ⟨s, rfl⟩ := (Matrix.lexMultiIndexEquiv k).surjective c
  have hNs := congr_fun
    (hN (fun i ↦ deltaVec (k i) (s i)) fun i ↦ isProbDist_deltaVec (k i) (s i)) r
  rw [condIndepJointDist_eq_lexKhatriRao_mulVec, iteratedSemiTensorVec_deltaVec,
    mulVec_deltaVec, mulVec_deltaVec] at hNs
  exact hNs

/-- Arity-mismatch counterexample on $n = 2, m = 3$ with $k = (2, 2)$ ($\kappa = 4$) and
$p = (2, 2, 2)$ ($\rho = 8$): the $n$-fold product $M_1 * M_2$ has row count $4 \ne 8$ and ignores
$M_3$, so two mappings $(f_1, f_2, f_3)$ and $(f_1, f_2, f_3')$ differing in component $3$ share
the same $2$-fold product while producing distinct joint output vectors in $\mathbb{R}^8$. -/
theorem errata_cor1_2_4_arity_mismatch :
    let k : Fin 2 → ℕ := fun _ ↦ 2
    let p : Fin 3 → ℕ := fun _ ↦ 2
    let f : (j : Fin 3) → ((i : Fin 2) → Fin (k i)) → Fin (p j) :=
      fun j x ↦ match j with | 0 => x 0 | 1 => x 1 | 2 => 0
    let f' : (j : Fin 3) → ((i : Fin 2) → Fin (k i)) → Fin (p j) :=
      fun j x ↦ match j with | 0 => x 0 | 1 => x 1 | 2 => 1
    let M : (j : Fin 3) → Matrix (Fin (p j)) (Fin (∏ i, k i)) ℝ :=
      fun j ↦ structureMatrix (f j ∘ (Matrix.lexMultiIndexEquiv k).symm)
    let M' : (j : Fin 3) → Matrix (Fin (p j)) (Fin (∏ i, k i)) ℝ :=
      fun j ↦ structureMatrix (f' j ∘ (Matrix.lexMultiIndexEquiv k).symm)
    k = ![2, 2] ∧ p = ![2, 2, 2] ∧
    (∏ i : Fin 2, k i) = 4 ∧ (∏ j : Fin 3, p j) = 8 ∧
    (∏ j : Fin 2, p (Fin.castLE (by decide) j)) = 4 ∧
    (∏ j : Fin 2, p (Fin.castLE (by decide) j)) ≠ (∏ j : Fin 3, p j) ∧
    (∀ j, IsLogicalMatrix (M j) ∧ IsLogicalMatrix (M' j)) ∧
    lexKhatriRao (fun j : Fin 2 ↦ M (Fin.castLE (by decide) j)) =
      lexKhatriRao (fun j : Fin 2 ↦ M' (Fin.castLE (by decide) j)) ∧
    Matrix.iteratedSemiTensorVec (fun j ↦ deltaVec (p j) (f j (fun _ ↦ 0))) ≠
      Matrix.iteratedSemiTensorVec (fun j ↦ deltaVec (p j) (f' j (fun _ ↦ 0))) := by
  dsimp only
  refine ⟨by funext i; fin_cases i <;> rfl, by funext j; fin_cases j <;> rfl,
    by decide, by decide, by decide, by decide,
    fun _ ↦ ⟨isLogicalMatrix_structureMatrix _, isLogicalMatrix_structureMatrix _⟩, ?_, ?_⟩
  · congr 1; funext j; fin_cases j <;> rfl
  · intro heq
    rw [iteratedSemiTensorVec_deltaVec, iteratedSemiTensorVec_deltaVec] at heq
    have hidx := (Matrix.lexMultiIndexEquiv (fun _ : Fin 3 ↦ 2)).injective (deltaVec_injective heq)
    have h2 := congr_fun hidx 2; simp at h2

/-! ### 4. Finite games, strategy evolutionary equations, and profile evolutionary equations -/

/-- A finite non-cooperative game $G \in \mathcal{G}_{[n; k_1, \dots, k_n]}$ with $n$ players,
action spaces $S_i = \mathrm{Fin}\,k_i$, and player payoff functions
$c_i : \prod_{m=1}^n S_m \to \mathbb{R}$. -/
@[ext]
structure FiniteGame (n : ℕ) (k : Fin n → ℕ) where
  /-- Payoff function $c_i(s)$ of player $i \in \mathrm{Fin}\,n$ at strategy profile $s$. -/
  payoff : Fin n → ((i : Fin n) → Fin (k i)) → ℝ
/-- Row-major vectorized payoff vector $V_i^c \in \mathbb{R}^\kappa$ ($\kappa = \prod_m k_m$) of
player $i$ in a finite game $G$. -/
def FiniteGame.payoffRowVec {n : ℕ} {k : Fin n → ℕ} (G : FiniteGame n k) (i : Fin n) :
    Fin (∏ m, k m) → ℝ := Matrix.lexVecEquiv k ℝ (G.payoff i)
/-- Definitional expansion of `FiniteGame.payoffRowVec`. -/
theorem FiniteGame.payoffRowVec_def {n : ℕ} {k : Fin n → ℕ} (G : FiniteGame n k) (i : Fin n) :
    G.payoffRowVec i = Matrix.lexVecEquiv k ℝ (G.payoff i) := rfl
/-- Coordinate evaluation of `FiniteGame.payoffRowVec` at `r : Fin (∏ m, k m)`. -/
theorem FiniteGame.payoffRowVec_apply {n : ℕ} {k : Fin n → ℕ} (G : FiniteGame n k) (i : Fin n)
    (r : Fin (∏ m, k m)) :
    G.payoffRowVec i r = G.payoff i ((Matrix.lexMultiIndexEquiv k).symm r) :=
  Matrix.lexVecEquiv_apply k (G.payoff i) r
/-- Evaluating `G.payoffRowVec i` at the lexicographic index of profile $s$ recovers $c_i(s)$. -/
@[simp, grind =] theorem FiniteGame.payoffRowVec_lexMultiIndexEquiv {n : ℕ} {k : Fin n → ℕ}
    (G : FiniteGame n k) (i : Fin n) (s : (m : Fin n) → Fin (k m)) :
    G.payoffRowVec i (Matrix.lexMultiIndexEquiv k s) = G.payoff i s := by
  simp [FiniteGame.payoffRowVec_def]
/-- Algebraic payoff identity $c_i(s) = V_i^c \cdot (\ltimes_{m=1}^n \delta_{k_m}^{s_m})$ on
pure action profiles. -/
theorem FiniteGame.payoffRowVec_dotProduct_deltaVec {n : ℕ} {k : Fin n → ℕ} (G : FiniteGame n k)
    (i : Fin n) (s : (m : Fin n) → Fin (k m)) :
    G.payoffRowVec i ⬝ᵥ Matrix.iteratedSemiTensorVec (fun m ↦ deltaVec (k m) (s m)) =
      G.payoff i s := by
  rw [iteratedSemiTensorVec_deltaVec, dotProduct_deltaVec, G.payoffRowVec_lexMultiIndexEquiv]
/-- For each player $i$, `G.payoffRowVec i` is the unique vector $V_i^c \in \mathbb{R}^\kappa$
satisfying $V_i^c \cdot (\ltimes_{m=1}^n \delta_{k_m}^{s_m}) = c_i(s)$ for every pure profile $s$.
-/
theorem FiniteGame.existsUnique_payoffRowVec {n : ℕ} {k : Fin n → ℕ} (G : FiniteGame n k)
    (i : Fin n) :
    ∃! v : Fin (∏ m, k m) → ℝ,
      ∀ s : (m : Fin n) → Fin (k m),
        v ⬝ᵥ Matrix.iteratedSemiTensorVec (fun m ↦ deltaVec (k m) (s m)) = G.payoff i s := by
  refine ⟨G.payoffRowVec i, G.payoffRowVec_dotProduct_deltaVec i, fun v hv ↦ funext fun r ↦ ?_⟩
  obtain ⟨s, rfl⟩ := (Matrix.lexMultiIndexEquiv k).surjective r
  have hs := hv s; rw [iteratedSemiTensorVec_deltaVec, dotProduct_deltaVec] at hs
  rw [hs, G.payoffRowVec_lexMultiIndexEquiv]

/-- Strategy evolutionary equation (SEE) step $x_i(t + 1) = L_i x(t)$ giving player $i$'s next-step
action distribution from profile distribution $x(t) \in \mathbb{R}^\kappa$. -/
def seeStep {n : ℕ} {k : Fin n → ℕ}
    (L : (i : Fin n) → Matrix (Fin (k i)) (Fin (∏ m, k m)) ℝ) (i : Fin n)
    (x : Fin (∏ m, k m) → ℝ) : Fin (k i) → ℝ := L i *ᵥ x
/-- Definitional expansion of `seeStep`. -/
theorem seeStep_def {n : ℕ} {k : Fin n → ℕ}
    (L : (i : Fin n) → Matrix (Fin (k i)) (Fin (∏ m, k m)) ℝ) (i : Fin n)
    (x : Fin (∏ m, k m) → ℝ) : seeStep L i x = L i *ᵥ x := rfl
/-- Coordinate evaluation of `seeStep L i x` at action `a : Fin (k i)`. -/
@[simp, grind =] theorem seeStep_apply {n : ℕ} {k : Fin n → ℕ}
    (L : (i : Fin n) → Matrix (Fin (k i)) (Fin (∏ m, k m)) ℝ) (i : Fin n)
    (x : Fin (∏ m, k m) → ℝ) (a : Fin (k i)) : seeStep L i x a = (L i *ᵥ x) a := rfl
/-- When player $i$'s strategy matrix $L_i$ is column-random and $x$ is a profile distribution,
`seeStep L i x` is a probability distribution on player $i$'s action space `Fin (k i)`. -/
theorem isProbDist_seeStep {n : ℕ} {k : Fin n → ℕ}
    {L : (i : Fin n) → Matrix (Fin (k i)) (Fin (∏ m, k m)) ℝ} {i : Fin n}
    (hLi : IsColRandomMatrix (L i)) {x : Fin (∏ m, k m) → ℝ}
    (hx : ProbabilityTheory.IsProbDist x) :
    ProbabilityTheory.IsProbDist (seeStep L i x) := hLi.isProbDist_mulVec hx

/-- Profile evolutionary equation (PEE) transition matrix $L = L_1 * L_2 * \dots * L_n \in
\mathcal{M}_{\kappa \times \kappa}$ assembled from the players' memory-one strategy matrices $L_i$.
-/
def peeMatrix {n : ℕ} {k : Fin n → ℕ}
    (L : (i : Fin n) → Matrix (Fin (k i)) (Fin (∏ m, k m)) ℝ) :
    Matrix (Fin (∏ m, k m)) (Fin (∏ m, k m)) ℝ := lexKhatriRao L
/-- Definitional expansion of `peeMatrix`. -/
theorem peeMatrix_def {n : ℕ} {k : Fin n → ℕ}
    (L : (i : Fin n) → Matrix (Fin (k i)) (Fin (∏ m, k m)) ℝ) : peeMatrix L = lexKhatriRao L :=
  rfl
/-- Entrywise evaluation of `peeMatrix L` at row `r` and column `c`. -/
@[simp, grind =] theorem peeMatrix_apply {n : ℕ} {k : Fin n → ℕ}
    (L : (i : Fin n) → Matrix (Fin (k i)) (Fin (∏ m, k m)) ℝ) (r c : Fin (∏ m, k m)) :
    peeMatrix L r c = ∏ i : Fin n, L i ((Matrix.lexMultiIndexEquiv k).symm r i) c := rfl
/-- Evaluation of `peeMatrix L` at an encoded target profile `Matrix.lexMultiIndexEquiv k s`. -/
@[grind =] theorem peeMatrix_lexMultiIndexEquiv {n : ℕ} {k : Fin n → ℕ}
    (L : (i : Fin n) → Matrix (Fin (k i)) (Fin (∏ m, k m)) ℝ)
    (s : (i : Fin n) → Fin (k i)) (c : Fin (∏ m, k m)) :
    peeMatrix L (Matrix.lexMultiIndexEquiv k s) c = ∏ i : Fin n, L i (s i) c := by simp
/-- Pure-strategy closure: if every player's memory-one rule $L_i$ is logical, then `peeMatrix L`
is a logical matrix in $\mathcal{L}_{\kappa \times \kappa}$. -/
theorem isLogicalMatrix_peeMatrix {n : ℕ} {k : Fin n → ℕ}
    {L : (i : Fin n) → Matrix (Fin (k i)) (Fin (∏ m, k m)) ℝ} (hL : ∀ i, IsLogicalMatrix (L i)) :
    IsLogicalMatrix (peeMatrix L) := isLogicalMatrix_lexKhatriRao hL
/-- Mixed-strategy closure: if every player's memory-one rule $L_i$ is column-random, then
`peeMatrix L` is a column-random matrix in $\Upsilon_{\kappa \times \kappa}$. -/
theorem isColRandomMatrix_peeMatrix {n : ℕ} {k : Fin n → ℕ}
    {L : (i : Fin n) → Matrix (Fin (k i)) (Fin (∏ m, k m)) ℝ}
    (hL : ∀ i, IsColRandomMatrix (L i)) :
    IsColRandomMatrix (peeMatrix L) := isColRandomMatrix_lexKhatriRao hL
/-- For mixed memory-one strategies $L_i \in \Upsilon_{k_i \times \kappa}$, `peeMatrix L` belongs
to `Matrix.colStochastic ℝ (Fin (∏ m, k m))`. -/
theorem peeMatrix_mem_colStochastic {n : ℕ} {k : Fin n → ℕ}
    {L : (i : Fin n) → Matrix (Fin (k i)) (Fin (∏ m, k m)) ℝ}
    (hL : ∀ i, IsColRandomMatrix (L i)) :
    peeMatrix L ∈ Matrix.colStochastic ℝ (Fin (∏ m, k m)) :=
  isColRandomMatrix_iff_mem_colStochastic.mp (isColRandomMatrix_peeMatrix hL)
/-- Marginalizing one PEE step `peeMatrix L *ᵥ x` onto player $i$'s coordinate recovers player
$i$'s SEE step `seeStep L i x`. -/
theorem peeMatrix_mulVec_marginal_eq_seeStep {n : ℕ} {k : Fin n → ℕ}
    {L : (i : Fin n) → Matrix (Fin (k i)) (Fin (∏ m, k m)) ℝ}
    (hL : ∀ i, IsColRandomMatrix (L i)) (x : Fin (∏ m, k m) → ℝ) (i : Fin n) :
    (fun a : Fin (k i) ↦
      ∑ q ∈ Finset.univ.filter (fun q ↦ (Matrix.lexMultiIndexEquiv k).symm q i = a),
        (peeMatrix L *ᵥ x) q) = seeStep L i x := by
  rw [peeMatrix_def, seeStep_def, ← condIndepJointDist_eq_lexKhatriRao_mulVec]
  exact condIndepJointDist_marginal hL x i

/-- Time-$t$ profile distribution $x(t) = L^t x_0$ generated by iterating the profile evolutionary
equation $x(t + 1) = L x(t)$ from initial profile distribution $x_0$. -/
def peeOrbit {n : ℕ} {k : Fin n → ℕ}
    (L : (i : Fin n) → Matrix (Fin (k i)) (Fin (∏ m, k m)) ℝ)
    (x₀ : Fin (∏ m, k m) → ℝ) (t : ℕ) : Fin (∏ m, k m) → ℝ := (peeMatrix L ^ t) *ᵥ x₀
/-- Definitional expansion of `peeOrbit`. -/
theorem peeOrbit_def {n : ℕ} {k : Fin n → ℕ}
    (L : (i : Fin n) → Matrix (Fin (k i)) (Fin (∏ m, k m)) ℝ)
    (x₀ : Fin (∏ m, k m) → ℝ) (t : ℕ) : peeOrbit L x₀ t = (peeMatrix L ^ t) *ᵥ x₀ := rfl
/-- At $t = 0$, the PEE orbit equals the initial profile distribution $x_0$. -/
@[simp, grind =] theorem peeOrbit_zero {n : ℕ} {k : Fin n → ℕ}
    (L : (i : Fin n) → Matrix (Fin (k i)) (Fin (∏ m, k m)) ℝ) (x₀ : Fin (∏ m, k m) → ℝ) :
    peeOrbit L x₀ 0 = x₀ := by simp [peeOrbit_def]
/-- One-step PEE evolution $x(t + 1) = L x(t)$ along `peeOrbit`. -/
@[simp, grind =] theorem peeOrbit_succ {n : ℕ} {k : Fin n → ℕ}
    (L : (i : Fin n) → Matrix (Fin (k i)) (Fin (∏ m, k m)) ℝ)
    (x₀ : Fin (∏ m, k m) → ℝ) (t : ℕ) :
    peeOrbit L x₀ (t + 1) = peeMatrix L *ᵥ peeOrbit L x₀ t := by
  rw [peeOrbit_def, peeOrbit_def, pow_succ', Matrix.mulVec_mulVec]
/-- Under column-random memory-one strategies $L_i$, the PEE orbit $x(t)$ remains a probability
distribution on action profiles for all $t \in \mathbb{N}$. -/
theorem isProbDist_peeOrbit {n : ℕ} {k : Fin n → ℕ}
    {L : (i : Fin n) → Matrix (Fin (k i)) (Fin (∏ m, k m)) ℝ}
    (hL : ∀ i, IsColRandomMatrix (L i)) {x₀ : Fin (∏ m, k m) → ℝ}
    (hx₀ : ProbabilityTheory.IsProbDist x₀) (t : ℕ) :
    ProbabilityTheory.IsProbDist (peeOrbit L x₀ t) := by
  induction t with
  | zero => simpa using hx₀
  | succ _ ih => rw [peeOrbit_succ]; exact (isColRandomMatrix_peeMatrix hL).isProbDist_mulVec ih

/-! ### 5. Two-player two-action repeated games, Press–Dyson form, and primitivity -/

/-- Canonical action-count tuple $k = (2, 2)$ for two-player binary-action games such as the
repeated Prisoner's Dilemma ($S_i = \{C, D\} \simeq \mathrm{Fin}\,2$). -/
abbrev twoByTwoActions : Fin 2 → ℕ := fun _ ↦ 2
/-- Equivalence identifying `Fin (∏ m : Fin 2, twoByTwoActions m)` with `Fin 4` in alphabetic order
$CC = 0, CD = 1, DC = 2, DD = 3$. -/
def twoByTwoProfileFinEquiv : Fin (∏ m : Fin 2, twoByTwoActions m) ≃ Fin 4 :=
  finCongr (by decide : (∏ m : Fin 2, twoByTwoActions m) = 4)
/-- Memory-one strategy pair $(L_1, L_2)$ for a $2 \times 2$ repeated game parameterized by
player $1$'s cooperation probabilities $p = (p_1, p_2, p_3, p_4)$ and player $2$'s cooperation
probabilities $q = (q_1, q_2, q_3, q_4)$ across alphabetic profiles $(CC, CD, DC, DD)$. -/
def twoByTwoStrategy (p q : Fin 4 → ℝ) :
    (i : Fin 2) → Matrix (Fin (twoByTwoActions i)) (Fin (∏ m : Fin 2, twoByTwoActions m)) ℝ
  | 0 => Matrix.of fun a c ↦
      if a = 0 then p (twoByTwoProfileFinEquiv c) else 1 - p (twoByTwoProfileFinEquiv c)
  | 1 => Matrix.of fun a c ↦
      if a = 0 then q (twoByTwoProfileFinEquiv c) else 1 - q (twoByTwoProfileFinEquiv c)
/-- Both matrices of `twoByTwoStrategy p q` are column-random if and only if all $p_r, q_r$ lie in
$[0, 1]$. -/
theorem isColRandomMatrix_twoByTwoStrategy_iff {p q : Fin 4 → ℝ} :
    (∀ i, IsColRandomMatrix (twoByTwoStrategy p q i)) ↔
      (∀ r, p r ∈ Set.Icc 0 1) ∧ (∀ r, q r ∈ Set.Icc 0 1) := by
  constructor
  · intro h; refine ⟨fun r ↦ ?_, fun r ↦ ?_⟩
    · have hp := h 0 (twoByTwoProfileFinEquiv.symm r)
      exact ⟨by simpa [twoByTwoStrategy] using hp.nonneg 0,
        sub_nonneg.mp (by simpa [twoByTwoStrategy] using hp.nonneg 1)⟩
    · have hq := h 1 (twoByTwoProfileFinEquiv.symm r)
      exact ⟨by simpa [twoByTwoStrategy] using hq.nonneg 0,
        sub_nonneg.mp (by simpa [twoByTwoStrategy] using hq.nonneg 1)⟩
  · rintro ⟨hp, hq⟩ i c; fin_cases i
    · rw [ProbabilityTheory.isProbDist_iff]
      refine ⟨fun a ↦ ?_, by simp [Fin.sum_univ_two, twoByTwoStrategy]⟩
      fin_cases a
      · simpa [twoByTwoStrategy] using (hp (twoByTwoProfileFinEquiv c)).1
      · simpa [twoByTwoStrategy] using sub_nonneg.mpr (hp (twoByTwoProfileFinEquiv c)).2
    · rw [ProbabilityTheory.isProbDist_iff]
      refine ⟨fun a ↦ ?_, by simp [Fin.sum_univ_two, twoByTwoStrategy]⟩
      fin_cases a
      · simpa [twoByTwoStrategy] using (hq (twoByTwoProfileFinEquiv c)).1
      · simpa [twoByTwoStrategy] using sub_nonneg.mpr (hq (twoByTwoProfileFinEquiv c)).2

/-- The $4 \times 4$ PEE transition matrix of `twoByTwoStrategy p q` on `Fin 4` in alphabetic
profile order $(CC, CD, DC, DD)$. -/
def twoByTwoPeeMatrix (p q : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (peeMatrix (twoByTwoStrategy p q)).reindex twoByTwoProfileFinEquiv twoByTwoProfileFinEquiv
/-- Definitional expansion of `twoByTwoPeeMatrix`. -/
theorem twoByTwoPeeMatrix_def (p q : Fin 4 → ℝ) :
    twoByTwoPeeMatrix p q =
      (peeMatrix (twoByTwoStrategy p q)).reindex twoByTwoProfileFinEquiv twoByTwoProfileFinEquiv :=
  rfl
private lemma lexSymm_twoByTwo_apply (a b : Fin 2) :
    (Matrix.lexMultiIndexEquiv twoByTwoActions).symm
      (twoByTwoProfileFinEquiv.symm ⟨2 * a.val + b.val, by omega⟩) = ![a, b] := by
  rw [Equiv.symm_apply_eq]; apply twoByTwoProfileFinEquiv.injective; ext
  simp only [twoByTwoProfileFinEquiv, Matrix.lexMultiIndexEquiv_fin_two, finCongr_apply,
    Fin.val_cast, finProdFinEquiv_apply_val, Matrix.cons_val_zero, Matrix.cons_val_one,
    Equiv.apply_symm_apply]
  ring
/-- Explicit $4 \times 4$ column entries of `twoByTwoPeeMatrix p q`: column $r \in \mathrm{Fin}\,4$
is $(p_r q_r,\; p_r(1 - q_r),\; (1 - p_r) q_r,\; (1 - p_r)(1 - q_r))^\top$. -/
theorem twoByTwoPeeMatrix_col_entries (p q : Fin 4 → ℝ) (r : Fin 4) :
    twoByTwoPeeMatrix p q 0 r = p r * q r ∧
    twoByTwoPeeMatrix p q 1 r = p r * (1 - q r) ∧
    twoByTwoPeeMatrix p q 2 r = (1 - p r) * q r ∧
    twoByTwoPeeMatrix p q 3 r = (1 - p r) * (1 - q r) := by
  let g : (Fin 2 → Fin 2) → ℝ := fun f ↦
    twoByTwoStrategy p q 0 (f 0) (twoByTwoProfileFinEquiv.symm r) *
      twoByTwoStrategy p q 1 (f 1) (twoByTwoProfileFinEquiv.symm r)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [g, twoByTwoPeeMatrix_def, peeMatrix_apply, Fin.prod_univ_two, twoByTwoStrategy] using
      congrArg g (lexSymm_twoByTwo_apply 0 0)
  · simpa [g, twoByTwoPeeMatrix_def, peeMatrix_apply, Fin.prod_univ_two, twoByTwoStrategy] using
      congrArg g (lexSymm_twoByTwo_apply 0 1)
  · simpa [g, twoByTwoPeeMatrix_def, peeMatrix_apply, Fin.prod_univ_two, twoByTwoStrategy] using
      congrArg g (lexSymm_twoByTwo_apply 1 0)
  · simpa [g, twoByTwoPeeMatrix_def, peeMatrix_apply, Fin.prod_univ_two, twoByTwoStrategy] using
      congrArg g (lexSymm_twoByTwo_apply 1 1)

/-- Permutation of `Fin 4` swapping middle states $1$ ($CD$) and $2$ ($DC$), converting between
alphabetic order $(CC, CD, DC, DD)$ and Press–Dyson order $(CC, DC, CD, DD)$. -/
def pressDysonSwap : Equiv.Perm (Fin 4) := Equiv.swap 1 2
/-- Press–Dyson row-stochastic Markov matrix on `Fin 4` in state order $(CC, DC, CD, DD)$, whose
row $s$ equals $(p'_s q'_s,\; (1 - p'_s) q'_s,\; p'_s(1 - q'_s),\; (1 - p'_s)(1 - q'_s))$. -/
def pressDysonMatrix (p' q' : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun s t ↦ match t with
    | 0 => p' s * q' s
    | 1 => (1 - p' s) * q' s
    | 2 => p' s * (1 - q' s)
    | 3 => (1 - p' s) * (1 - q' s)
/-- Conjugating `twoByTwoPeeMatrix p q` by `pressDysonSwap` (swapping $CD \leftrightarrow DC$) and
taking the transpose yields `pressDysonMatrix (p ∘ pressDysonSwap) (q ∘ pressDysonSwap)`. -/
theorem transpose_reindex_twoByTwoPeeMatrix_eq_pressDysonMatrix (p q : Fin 4 → ℝ) :
    ((twoByTwoPeeMatrix p q).reindex pressDysonSwap pressDysonSwap)ᵀ =
      pressDysonMatrix (p ∘ pressDysonSwap) (q ∘ pressDysonSwap) := by
  ext s t
  have ⟨h0, h1, h2, h3⟩ := twoByTwoPeeMatrix_col_entries p q (pressDysonSwap.symm s)
  have hswap : pressDysonSwap.symm = pressDysonSwap := Equiv.symm_swap 1 2
  fin_cases t
  · have ht : pressDysonSwap 0 = 0 := by decide
    simpa [hswap, ht, pressDysonMatrix] using h0
  · have ht : pressDysonSwap 1 = 2 := by decide
    simpa [hswap, ht, pressDysonMatrix] using h2
  · have ht : pressDysonSwap 2 = 1 := by decide
    simpa [hswap, ht, pressDysonMatrix] using h1
  · have ht : pressDysonSwap 3 = 3 := by decide
    simpa [hswap, ht, pressDysonMatrix] using h3
/-- When all cooperation probabilities lie in $[0, 1]$, `pressDysonMatrix` is row-stochastic. -/
theorem pressDysonMatrix_mem_rowStochastic {p q : Fin 4 → ℝ}
    (hp : ∀ r, p r ∈ Set.Icc 0 1) (hq : ∀ r, q r ∈ Set.Icc 0 1) :
    pressDysonMatrix (p ∘ pressDysonSwap) (q ∘ pressDysonSwap) ∈
      Matrix.rowStochastic ℝ (Fin 4) := by
  rw [← transpose_reindex_twoByTwoPeeMatrix_eq_pressDysonMatrix,
    Matrix.transpose_mem_rowStochastic_iff_mem_colStochastic,
    Matrix.reindex_mem_colStochastic_iff, twoByTwoPeeMatrix_def,
    Matrix.reindex_mem_colStochastic_iff]
  exact peeMatrix_mem_colStochastic (isColRandomMatrix_twoByTwoStrategy_iff.mpr ⟨hp, hq⟩)

/-- Column-index errata witness on $2 \times 2$ strategies: for interior cooperation probabilities
$p = (1/2, 1/3, 1/4, 1/5)$ and $q = (1/2, 1/2, 1/2, 1/2)$, both players' strategies are
column-random, yet `twoByTwoPeeMatrix p q` differs from the Kronecker-indexed matrix that repeats
$(p_1, p_2)$ and $(q_1, q_2)$ across all four columns. -/
theorem errata_ex1_2_6_col_index :
    let p : Fin 4 → ℝ := ![1 / 2, 1 / 3, 1 / 4, 1 / 5]
    let q : Fin 4 → ℝ := ![1 / 2, 1 / 2, 1 / 2, 1 / 2]
    let displayedThird : Matrix (Fin 4) (Fin 4) ℝ :=
      ![![p 0 * q 0, p 0 * q 1, p 1 * q 0, p 1 * q 1],
        ![p 0 * (1 - q 0), p 0 * (1 - q 1), p 1 * (1 - q 0), p 1 * (1 - q 1)],
        ![(1 - p 0) * q 0, (1 - p 0) * q 1, (1 - p 1) * q 0, (1 - p 1) * q 1],
        ![(1 - p 0) * (1 - q 0), (1 - p 0) * (1 - q 1),
          (1 - p 1) * (1 - q 0), (1 - p 1) * (1 - q 1)]]
    (∀ i, IsColRandomMatrix (twoByTwoStrategy p q i)) ∧
    twoByTwoPeeMatrix p q ≠ displayedThird := by
  dsimp only
  refine ⟨isColRandomMatrix_twoByTwoStrategy_iff.mpr ⟨fun r ↦ ?_, fun r ↦ ?_⟩, fun heq ↦ ?_⟩
  · fin_cases r <;> simp <;> norm_num
  · fin_cases r <;> simp <;> norm_num
  · have h01 := congr_fun (congr_fun heq 0) 1
    rw [(twoByTwoPeeMatrix_col_entries _ _ 1).1] at h01; norm_num at h01

/-- Boundary non-primitivity witness: when $p = (1/2, 0, 0, 0)$ and $q = (1/2, 1/2, 1/2, 0)$
(satisfying $p^2_{1,1} = p^3_{1,1} = p^4_{1,1} = p^4_{2,1} = 0$), both players' strategy matrices
are column-random, yet `peeMatrix (twoByTwoStrategy p q)` is not primitive because profile
$DD$ (state $3$) is absorbing. -/
theorem not_isPrimitive_peeMatrix_boundary_example :
    let p : Fin 4 → ℝ := ![1 / 2, 0, 0, 0]
    let q : Fin 4 → ℝ := ![1 / 2, 1 / 2, 1 / 2, 0]
    (∀ i, IsColRandomMatrix (twoByTwoStrategy p q i)) ∧
    p 1 = 0 ∧ p 2 = 0 ∧ p 3 = 0 ∧ q 3 = 0 ∧
    ¬ (peeMatrix (twoByTwoStrategy p q)).IsPrimitive := by
  dsimp only
  set p : Fin 4 → ℝ := ![1 / 2, 0, 0, 0]
  set q : Fin 4 → ℝ := ![1 / 2, 1 / 2, 1 / 2, 0]
  set L := peeMatrix (twoByTwoStrategy p q)
  refine ⟨isColRandomMatrix_twoByTwoStrategy_iff.mpr ⟨fun r ↦ ?_, fun r ↦ ?_⟩,
    rfl, rfl, rfl, rfl, ?_⟩
  · fin_cases r <;> simp [p]; norm_num
  · fin_cases r <;> simp [q] <;> norm_num
  · rintro ⟨-, s, -, hs_pos⟩
    let r₀ := twoByTwoProfileFinEquiv.symm 0
    let r₃ := twoByTwoProfileFinEquiv.symm 3
    have hfix_one : L *ᵥ deltaVec (∏ m : Fin 2, twoByTwoActions m) r₃ =
        deltaVec (∏ m : Fin 2, twoByTwoActions m) r₃ := by
      rw [mulVec_deltaVec]; ext u
      obtain ⟨v, rfl⟩ := twoByTwoProfileFinEquiv.symm.surjective u
      change twoByTwoPeeMatrix p q v 3 = deltaVec (∏ m : Fin 2, twoByTwoActions m) r₃ _
      have ⟨h0, h1, h2, h3⟩ := twoByTwoPeeMatrix_col_entries p q 3
      fin_cases v <;> dsimp
      · rw [h0]; simp [q, r₃]
      · rw [h1]; simp [p, r₃]
      · rw [h2]; simp [q, r₃]
      · rw [h3]; simp [p, q, r₃]
    have hfix_pow : ∀ t : ℕ, (L ^ t) *ᵥ deltaVec (∏ m : Fin 2, twoByTwoActions m) r₃ =
        deltaVec (∏ m : Fin 2, twoByTwoActions m) r₃ := fun t ↦ by
      induction t with
      | zero => simp
      | succ _ ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hfix_one]
    have h := congr_fun (hfix_pow s) r₀
    rw [mulVec_deltaVec] at h
    have hne : r₀ ≠ r₃ := by decide
    have hzero : (L ^ s) r₀ r₃ = 0 := by simpa [deltaVec_apply, hne] using h
    exact lt_irrefl 0 (hzero ▸ hs_pos r₀ r₃)

/-- If every entry of each player's strategy matrix $L_i$ is strictly positive, then every entry of
the PEE transition matrix `peeMatrix L` is strictly positive. -/
theorem peeMatrix_pos_of_pos {n : ℕ} {k : Fin n → ℕ}
    {L : (i : Fin n) → Matrix (Fin (k i)) (Fin (∏ m, k m)) ℝ}
    (hpos : ∀ i a r, 0 < L i a r) (r c : Fin (∏ m, k m)) : 0 < peeMatrix L r c := by
  rw [peeMatrix_apply]
  exact Finset.prod_pos fun i _ ↦ hpos i ((Matrix.lexMultiIndexEquiv k).symm r i) c
/-- Strict-positivity primitivity criterion: if $L_i(a, r) > 0$ for all players $i$, actions $a$,
and profiles $r$, then `peeMatrix L` is primitive (already at exponent $s = 1$). -/
theorem isPrimitive_peeMatrix_of_pos {n : ℕ} {k : Fin n → ℕ}
    {L : (i : Fin n) → Matrix (Fin (k i)) (Fin (∏ m, k m)) ℝ}
    (hpos : ∀ i a r, 0 < L i a r) : (peeMatrix L).IsPrimitive where
  nonneg r c := le_of_lt (peeMatrix_pos_of_pos hpos r c)
  exists_pos_pow := ⟨1, Nat.zero_lt_one, fun r c ↦ by
    rw [pow_one]; exact peeMatrix_pos_of_pos hpos r c⟩
/-- For any column-random strategy matrix $L_i$ on an action space of size $k_i \ge 2$, having all
entries in the open interval $(0, 1)$ is equivalent to having all entries strictly positive. -/
theorem mem_Ioo_iff_pos_of_isColRandomMatrix {m κ : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin m) (Fin κ) ℝ} (hA : IsColRandomMatrix A) :
    (∀ a r, A a r ∈ Set.Ioo 0 1) ↔ ∀ a r, 0 < A a r := by
  refine ⟨fun h a r ↦ (h a r).1, fun hpos a r ↦ ⟨hpos a r, ?_⟩⟩
  let b : Fin m := if a.val = 0 then ⟨1, hm⟩ else ⟨0, by omega⟩
  have hba : b ≠ a := fun heq ↦ by
    have hval := congrArg Fin.val heq
    by_cases ha0 : a.val = 0 <;> simp [b, ha0] at hval; omega
  have hpair : A a r + A b r ≤ ∑ c : Fin m, A c r := by
    simpa [Finset.sum_pair hba.symm] using
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {a, b}) fun c _ _ ↦ hA.nonneg c r
  linarith [hA.col_sum_eq_one r, hpos b r]
/-- Interior mixed-strategy primitivity theorem: if every $L_i$ is column-random and every
transition probability $p^r_{i,a}$ lies in $(0, 1)$, then `peeMatrix L` is column-stochastic,
strictly positive entrywise, and primitive. -/
theorem isPrimitive_peeMatrix_of_mem_Ioo {n : ℕ} {k : Fin n → ℕ}
    {L : (i : Fin n) → Matrix (Fin (k i)) (Fin (∏ m, k m)) ℝ}
    (hL : ∀ i, IsColRandomMatrix (L i)) (hIoo : ∀ i a r, L i a r ∈ Set.Ioo 0 1) :
    peeMatrix L ∈ Matrix.colStochastic ℝ (Fin (∏ m, k m)) ∧
    (∀ r c, 0 < peeMatrix L r c) ∧ (peeMatrix L).IsPrimitive :=
  ⟨peeMatrix_mem_colStochastic hL, peeMatrix_pos_of_pos fun i a r ↦ (hIoo i a r).1,
    isPrimitive_peeMatrix_of_pos fun i a r ↦ (hIoo i a r).1⟩

/-- Joint intended-domain non-vacuity witness: for any $n$-player action-count family $k$ with
$k_i \ge 2$ for every player $i$, the uniform memory-one strategy $L_i(a, r) = 1 / k_i$ inhabits
the interior hypotheses `IsColRandomMatrix` and `Set.Ioo 0 1` and yields a primitive
column-stochastic PEE transition matrix. -/
theorem exists_interior_mixed_strategy_isPrimitive (n : ℕ) (k : Fin n → ℕ) (hk : ∀ i, 2 ≤ k i) :
    ∃ L : (i : Fin n) → Matrix (Fin (k i)) (Fin (∏ m, k m)) ℝ,
      (∀ i, IsColRandomMatrix (L i)) ∧ (∀ i a r, L i a r ∈ Set.Ioo 0 1) ∧
      peeMatrix L ∈ Matrix.colStochastic ℝ (Fin (∏ m, k m)) ∧ (peeMatrix L).IsPrimitive := by
  let L : (i : Fin n) → Matrix (Fin (k i)) (Fin (∏ m, k m)) ℝ :=
    fun i ↦ Matrix.of fun _ _ ↦ (k i : ℝ)⁻¹
  have hk_pos : ∀ i, (0 : ℝ) < k i := fun i ↦ Nat.cast_pos.mpr (by have := hk i; omega)
  have hcol : ∀ i, IsColRandomMatrix (L i) := fun i _ ↦ ProbabilityTheory.isProbDist_iff.mpr
    ⟨fun _ ↦ inv_nonneg.mpr (hk_pos i).le, by simp [L, mul_inv_cancel₀ (hk_pos i).ne']⟩
  have hIoo : ∀ i a r, L i a r ∈ Set.Ioo 0 1 := fun i a r ↦
    (mem_Ioo_iff_pos_of_isColRandomMatrix (hk i) (hcol i)).mpr
      (fun _ _ ↦ inv_pos.mpr (hk_pos i)) a r
  have hprim := isPrimitive_peeMatrix_of_mem_Ioo hcol hIoo
  exact ⟨L, hcol, hIoo, hprim.1, hprim.2.2⟩

end Papers.arxiv_2311_07124
