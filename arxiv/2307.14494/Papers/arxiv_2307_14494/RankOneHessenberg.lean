module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanwen Zhang, Vladimir Rokhlin, "Finding
   roots of complex analytic functions via generalized colleague matrices", arXiv:2307.14494,
   https://arxiv.org/abs/2307.14494, DOI: https://doi.org/10.1007/s10444-024-10174-z. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hessenberg.Defs
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Complex Symmetric Plus Rank-One Lower Hessenberg and Triangular Matrices

This module develops the structural linear algebra underlying the $O(n^2)$ complex orthogonal QR
algorithm for generalized colleague matrices $C = A + p q^T \in \mathbb{C}^{n \times n}$,
where $A$ is complex symmetric ($A^T = A$) and $C$ is lower Hessenberg (class $\mathcal{F}$).

Specifically, we formalize:
1. The lower Hessenberg predicate `Matrix.IsLowerHessenberg` on `Matrix (Fin n) (Fin n) R`, its
   transpose duality with `Matrix.IsUpperHessenberg`, its relationship with
   `Matrix.IsLowerTriangular` via superdiagonal vanishing, and its algebraic closure properties.
2. The generator reconstruction `Matrix.symmFromGenerators` building a complex symmetric matrix
   $A \in \mathbb{C}^{n \times n}$ from its four generator vectors $(d, \tau, p, q)$, together with
   proofs that `symmFromGenerators d τ p q` is complex symmetric, that
   `symmFromGenerators d τ p q + vecMulVec p q` is lower Hessenberg, entrywise formulas for the
   rank-one update, and compatibility with scalar diagonal shifts $d \mapsto d - \mu$.
3. The complete entrywise determination and generator characterization of complex symmetric
   matrices $A$ whose rank-one update $A + p q^T$ is lower Hessenberg, accompanied by an explicit
   $3 \times 3$ counterexample to the subdiagonal index typo in the printed piecewise formula.
4. The upper Hessenberg entrywise representation of arbitrary complex matrices $B$ whose rank-one
   update $B + p q^T$ is lower triangular, accompanied by a non-symmetric $3 \times 3$ witness.

## Main declarations

* `Matrix.IsLowerHessenberg`: predicate that entries strictly above the superdiagonal vanish
  (`M i j = 0` whenever `(i : ℕ) + 1 < (j : ℕ)`).
* `Matrix.isLowerTriangular_iff_isLowerHessenberg_and_superdiag_eq_zero`: a matrix over `Fin n` is
  lower triangular if and only if it is lower Hessenberg and its superdiagonal vanishes.
* `Matrix.symmFromGenerators`: reconstructs a complex symmetric matrix in $\mathbb{C}^{n \times n}$
  from its diagonal $d$, superdiagonal $\tau$, and rank-one vectors $p, q$.
* `Matrix.isSymm_symmFromGenerators`: `symmFromGenerators d τ p q` is complex symmetric.
* `Matrix.isLowerHessenberg_symmFromGenerators_add_vecMulVec`:
  `symmFromGenerators d τ p q + vecMulVec p q` is lower Hessenberg.
* `Matrix.symmFromGenerators_sub_const`: shifting the diagonal generator by $-\mu$ subtracts
  $\mu I_n$ from `symmFromGenerators d τ p q`.
* `Matrix.symm_apply_of_add_vecMulVec_isLowerHessenberg`: five-branch piecewise formula for the
  entries of a complex symmetric matrix $A$ when $A + p q^T$ is lower Hessenberg.
* `Matrix.eq_symmFromGenerators_of_isSymm_of_isLowerHessenberg`: every complex symmetric $A$ with
  $A + p q^T$ lower Hessenberg equals `symmFromGenerators` applied to its diagonal, superdiagonal,
  and $(p, q)$.
* `Matrix.isSymm_and_isLowerHessenberg_iff_exists_generators`: characterization of class
  $\mathcal{F}$ via existence of diagonal and superdiagonal generators $(d, \tau)$.
* `Matrix.exists_counterexample_tridiag_subdiag_index`: explicit $3 \times 3$ witness showing that
  the subdiagonal entry at $j = i - 1$ equals $\tau_{i-1}$ (`τ 0`) rather than $\tau_i$ (`τ 1`).
* `Matrix.apply_of_add_vecMulVec_isLowerTriangular`: entrywise representation of the strictly upper
  triangular, diagonal, and subdiagonal parts of $B$ when $B + p q^T$ is lower triangular.
* `Matrix.exists_nonsymm_add_vecMulVec_isLowerTriangular`: explicit non-symmetric $3 \times 3$
  complex matrix $B$ and nonzero $p, q$ with $B + p q^T$ lower triangular.

## Source correspondence

* `\label{lem:tridiag}` (Eq. `\label{eq:structA}`):
  `Matrix.symm_apply_of_add_vecMulVec_isLowerHessenberg`,
  `Matrix.eq_symmFromGenerators_of_isSymm_of_isLowerHessenberg`,
  `Matrix.isSymm_and_isLowerHessenberg_iff_exists_generators`.
* `\label{lem:triang}` (Eq. `\label{eq:triang}`):
  `Matrix.apply_of_add_vecMulVec_isLowerTriangular`,
  `Matrix.exists_nonsymm_add_vecMulVec_isLowerTriangular`.
* Section 4.1 (`\label{sec:overview}`, Eq. `\label{eq:A}`):
  `Matrix.symmFromGenerators`, `Matrix.isSymm_symmFromGenerators`,
  `Matrix.isLowerHessenberg_symmFromGenerators_add_vecMulVec`.
* `\label{alg:qrshift}` (diagonal shift step):
  `Matrix.symmFromGenerators_sub_const`, `Matrix.symmFromGenerators_sub_const_add_vecMulVec`.

## Formalization Notes

* In `\label{lem:tridiag}`, Eq. `\label{eq:structA}` writes the subdiagonal case
  $j = i - 1$ ($1$-indexed) as $a_{ij} = \tau_i$, where $\tau_k = a_{k, k+1}$ ($1 \le k \le n - 1$)
  denotes the superdiagonal of $A$. By complex symmetry $A = A^T$, one has
  $a_{i, i-1} = a_{i-1, i} = \tau_{i-1} = \tau_j$ (and $\tau_n$ is out of range when $i = n$),
  matching Section 4.1 and the $2 \times 2$ block formula in
  `\label{alg:qrshift}`. `Matrix.exists_counterexample_tridiag_subdiag_index` provides a concrete
  $3 \times 3$ complex symmetric witness with nonzero $p, q$ and $\tau_0 = 1 \ne 2 = \tau_1$ for
  which $A_{1,0} = \tau_0 \ne \tau_1$. Similarly, in `\label{lem:triang}`, Eq. `\label{eq:triang}`
  writes $b_{ij} = \gamma_i$ for $j = i - 1$, whereas under Section 4.1's indexing
  $\gamma_k = b_{k+1, k}$ ($1 \le k \le n - 1$) of $\gamma \in \mathbb{C}^{n-1}$ the entry at
  $j = i - 1$ is $\gamma_{i-1} = \gamma_j$ (`γ ⟨j, _⟩`). In addition, `\label{lem:tridiag}` and
  Section 4.1 write $p, q \in \mathbb{C}^{n \times n}$ where column vectors $p, q \in \mathbb{C}^n$
  are meant.
-/

public section

namespace Matrix

/-! ### Lower Hessenberg matrices -/

/-- A square matrix `M` indexed by `Fin n` is lower Hessenberg if all entries strictly above the
superdiagonal vanish, i.e., `M i j = 0` whenever `(i : ℕ) + 1 < (j : ℕ)`. -/
def IsLowerHessenberg {n : ℕ} {R : Type*} [Zero R] (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ ⦃i j : Fin n⦄, (i : ℕ) + 1 < (j : ℕ) → M i j = 0

theorem isLowerHessenberg_def {n : ℕ} {R : Type*} [Zero R] (M : Matrix (Fin n) (Fin n) R) :
    M.IsLowerHessenberg = ∀ ⦃i j : Fin n⦄, (i : ℕ) + 1 < (j : ℕ) → M i j = 0 := by
  rfl

@[simp, grind =]
theorem isLowerHessenberg_iff {n : ℕ} {R : Type*} [Zero R] {M : Matrix (Fin n) (Fin n) R} :
    M.IsLowerHessenberg ↔ ∀ i j : Fin n, (i : ℕ) + 1 < (j : ℕ) → M i j = 0 :=
  ⟨fun h _ _ hij ↦ h hij, fun h _ _ hij ↦ h _ _ hij⟩

@[simp]
theorem isUpperHessenberg_transpose_iff {n : ℕ} {R : Type*} [Zero R]
    {M : Matrix (Fin n) (Fin n) R} :
    Mᵀ.IsUpperHessenberg ↔ M.IsLowerHessenberg := by
  rw [isUpperHessenberg_fin_iff, isLowerHessenberg_iff]
  exact ⟨fun h i j hij ↦ h j i hij, fun h i j hij ↦ h j i hij⟩

@[simp high]
theorem isLowerHessenberg_transpose_iff {n : ℕ} {R : Type*} [Zero R]
    {M : Matrix (Fin n) (Fin n) R} :
    Mᵀ.IsLowerHessenberg ↔ M.IsUpperHessenberg := by
  rw [← isUpperHessenberg_transpose_iff, transpose_transpose]

/-- Every lower triangular matrix indexed by `Fin n` is lower Hessenberg. -/
theorem IsLowerTriangular.isLowerHessenberg {n : ℕ} {R : Type*} [Zero R]
    {M : Matrix (Fin n) (Fin n) R} (h : M.IsLowerTriangular) :
    M.IsLowerHessenberg :=
  fun i j hij ↦ h (show i < j from Fin.lt_def.mpr (by omega))

/-- A square matrix indexed by `Fin n` is lower triangular if and only if it is lower Hessenberg
and all of its superdiagonal entries vanish. -/
theorem isLowerTriangular_iff_isLowerHessenberg_and_superdiag_eq_zero {n : ℕ} {R : Type*} [Zero R]
    {M : Matrix (Fin n) (Fin n) R} :
    M.IsLowerTriangular ↔
      M.IsLowerHessenberg ∧
        ∀ k : Fin (n - 1), M ⟨k, by omega⟩ ⟨(k : ℕ) + 1, by omega⟩ = 0 := by
  refine ⟨fun h ↦ ⟨h.isLowerHessenberg, fun k ↦ h (show (⟨k, by omega⟩ : Fin n) <
    ⟨(k : ℕ) + 1, by omega⟩ from Fin.lt_def.mpr (Nat.lt_succ_self k))⟩, ?_⟩
  rintro ⟨hH, hS⟩ i j hij
  change i < j at hij
  rw [Fin.lt_def] at hij
  obtain hgt | heq : (i : ℕ) + 1 < (j : ℕ) ∨ (i : ℕ) + 1 = (j : ℕ) := by omega
  · exact hH hgt
  · have hj : j = ⟨(i : ℕ) + 1, by omega⟩ := Fin.ext heq.symm
    rw [hj]
    exact hS ⟨i, by omega⟩

/-- The zero matrix is lower Hessenberg. -/
theorem isLowerHessenberg_zero {n : ℕ} {R : Type*} [Zero R] :
    (0 : Matrix (Fin n) (Fin n) R).IsLowerHessenberg :=
  fun _ _ _ ↦ rfl

/-- The identity matrix is lower Hessenberg. -/
theorem isLowerHessenberg_one {n : ℕ} {R : Type*} [Zero R] [One R] :
    (1 : Matrix (Fin n) (Fin n) R).IsLowerHessenberg :=
  fun _ _ hij ↦ one_apply_ne (Fin.ne_of_val_ne (by omega))

/-- Every diagonal matrix is lower Hessenberg. -/
theorem isLowerHessenberg_diagonal {n : ℕ} {R : Type*} [Zero R] (d : Fin n → R) :
    (diagonal d).IsLowerHessenberg :=
  fun _ _ hij ↦ diagonal_apply_ne d (Fin.ne_of_val_ne (by omega))

/-- Lower Hessenberg matrices are closed under addition. -/
theorem IsLowerHessenberg.add {n : ℕ} {R : Type*} [AddZeroClass R]
    {M N : Matrix (Fin n) (Fin n) R}
    (hM : M.IsLowerHessenberg) (hN : N.IsLowerHessenberg) :
    (M + N).IsLowerHessenberg := by
  intro i j hij
  rw [Matrix.add_apply, hM hij, hN hij, add_zero]

/-- Lower Hessenberg matrices are closed under subtraction. -/
theorem IsLowerHessenberg.sub {n : ℕ} {R : Type*} [SubNegZeroMonoid R]
    {M N : Matrix (Fin n) (Fin n) R}
    (hM : M.IsLowerHessenberg) (hN : N.IsLowerHessenberg) :
    (M - N).IsLowerHessenberg := by
  intro i j hij
  rw [Matrix.sub_apply, hM hij, hN hij, sub_zero]

/-- Lower Hessenberg matrices are closed under scalar multiplication. -/
theorem IsLowerHessenberg.smul {n : ℕ} {S R : Type*} [Zero R] [SMulZeroClass S R]
    (c : S) {M : Matrix (Fin n) (Fin n) R} (hM : M.IsLowerHessenberg) :
    (c • M).IsLowerHessenberg := by
  intro i j hij
  rw [Matrix.smul_apply, hM hij, smul_zero]

/-! ### Generator representation of complex symmetric matrices in class `ℱ` -/

/-- Reconstructs the complex symmetric matrix `A : Matrix (Fin n) (Fin n) ℂ` from its diagonal
`d : Fin n → ℂ`, its superdiagonal `τ : Fin (n - 1) → ℂ` (which also furnishes the subdiagonal by
complex symmetry), and the rank-one update vectors `p q : Fin n → ℂ`. -/
def symmFromGenerators {n : ℕ} (d : Fin n → ℂ) (τ : Fin (n - 1) → ℂ)
    (p q : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  of fun (i j : Fin n) ↦
    if (i : ℕ) + 1 < (j : ℕ) then -p i * q j
    else if h₁ : (i : ℕ) + 1 = (j : ℕ) then τ ⟨i, by omega⟩
    else if i = j then d i
    else if h₂ : (j : ℕ) + 1 = (i : ℕ) then τ ⟨j, by omega⟩
    else -q i * p j

theorem symmFromGenerators_def {n : ℕ} (d : Fin n → ℂ) (τ : Fin (n - 1) → ℂ)
    (p q : Fin n → ℂ) :
    symmFromGenerators d τ p q =
      of fun (i j : Fin n) ↦
        if (i : ℕ) + 1 < (j : ℕ) then -p i * q j
        else if h₁ : (i : ℕ) + 1 = (j : ℕ) then τ ⟨i, by omega⟩
        else if i = j then d i
        else if h₂ : (j : ℕ) + 1 = (i : ℕ) then τ ⟨j, by omega⟩
        else -q i * p j := by
  rfl

@[simp, grind =]
theorem symmFromGenerators_apply_gt {n : ℕ} (d : Fin n → ℂ) (τ : Fin (n - 1) → ℂ)
    (p q : Fin n → ℂ) {i j : Fin n} (h : (i : ℕ) + 1 < (j : ℕ)) :
    symmFromGenerators d τ p q i j = -p i * q j := by
  rw [symmFromGenerators_def, of_apply, ite_eq_left h]

@[simp, grind =]
theorem symmFromGenerators_apply_superdiag {n : ℕ} (d : Fin n → ℂ) (τ : Fin (n - 1) → ℂ)
    (p q : Fin n → ℂ) {i j : Fin n} (h : (i : ℕ) + 1 = (j : ℕ)) :
    symmFromGenerators d τ p q i j = τ ⟨i, by omega⟩ := by
  have hnot_gt : ¬ ((i : ℕ) + 1 < (j : ℕ)) := by omega
  rw [symmFromGenerators_def, of_apply, ite_eq_right hnot_gt, dite_eq_left h]

@[simp, grind =]
theorem symmFromGenerators_apply_diag {n : ℕ} (d : Fin n → ℂ) (τ : Fin (n - 1) → ℂ)
    (p q : Fin n → ℂ) (i : Fin n) :
    symmFromGenerators d τ p q i i = d i := by
  have hnot_gt : ¬ ((i : ℕ) + 1 < (i : ℕ)) := by omega
  have hnot_sup : ¬ ((i : ℕ) + 1 = (i : ℕ)) := by omega
  rw [symmFromGenerators_def, of_apply, ite_eq_right hnot_gt, dite_eq_right hnot_sup,
    ite_eq_left rfl]

@[simp, grind =]
theorem symmFromGenerators_apply_subdiag {n : ℕ} (d : Fin n → ℂ) (τ : Fin (n - 1) → ℂ)
    (p q : Fin n → ℂ) {i j : Fin n} (h : (j : ℕ) + 1 = (i : ℕ)) :
    symmFromGenerators d τ p q i j = τ ⟨j, by omega⟩ := by
  have hnot_gt : ¬ ((i : ℕ) + 1 < (j : ℕ)) := by omega
  have hnot_sup : ¬ ((i : ℕ) + 1 = (j : ℕ)) := by omega
  have hne : i ≠ j := Fin.ne_of_val_ne (by omega)
  rw [symmFromGenerators_def, of_apply, ite_eq_right hnot_gt, dite_eq_right hnot_sup,
    ite_eq_right hne, dite_eq_left h]

@[simp, grind =]
theorem symmFromGenerators_apply_lt {n : ℕ} (d : Fin n → ℂ) (τ : Fin (n - 1) → ℂ)
    (p q : Fin n → ℂ) {i j : Fin n} (h : (j : ℕ) + 1 < (i : ℕ)) :
    symmFromGenerators d τ p q i j = -q i * p j := by
  have hnot_gt : ¬ ((i : ℕ) + 1 < (j : ℕ)) := by omega
  have hnot_sup : ¬ ((i : ℕ) + 1 = (j : ℕ)) := by omega
  have hne : i ≠ j := Fin.ne_of_val_ne (by omega)
  have hnot_sub : ¬ ((j : ℕ) + 1 = (i : ℕ)) := by omega
  rw [symmFromGenerators_def, of_apply, ite_eq_right hnot_gt, dite_eq_right hnot_sup,
    ite_eq_right hne, dite_eq_right hnot_sub]

/-- Every matrix constructed via `symmFromGenerators` is complex symmetric (`Aᵀ = A`). -/
@[simp]
theorem isSymm_symmFromGenerators {n : ℕ} (d : Fin n → ℂ) (τ : Fin (n - 1) → ℂ)
    (p q : Fin n → ℂ) :
    (symmFromGenerators d τ p q).IsSymm := by
  refine IsSymm.ext fun i j ↦ ?_
  obtain hgt | hsup | heq | hsub | hlt :
      (i : ℕ) + 1 < (j : ℕ) ∨ (i : ℕ) + 1 = (j : ℕ) ∨
        (i : ℕ) = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) ∨ (j : ℕ) + 1 < (i : ℕ) := by omega
  · rw [symmFromGenerators_apply_lt d τ p q hgt, symmFromGenerators_apply_gt d τ p q hgt]
    ring
  · rw [symmFromGenerators_apply_subdiag d τ p q hsup,
      symmFromGenerators_apply_superdiag d τ p q hsup]
  · obtain rfl : i = j := Fin.ext heq
    rfl
  · rw [symmFromGenerators_apply_superdiag d τ p q hsub,
      symmFromGenerators_apply_subdiag d τ p q hsub]
  · rw [symmFromGenerators_apply_gt d τ p q hlt, symmFromGenerators_apply_lt d τ p q hlt]
    ring

/-- Adding the rank-one matrix `vecMulVec p q` to `symmFromGenerators d τ p q` produces a lower
Hessenberg matrix in class `ℱ`. -/
theorem isLowerHessenberg_symmFromGenerators_add_vecMulVec {n : ℕ} (d : Fin n → ℂ)
    (τ : Fin (n - 1) → ℂ) (p q : Fin n → ℂ) :
    (symmFromGenerators d τ p q + vecMulVec p q).IsLowerHessenberg := by
  intro i j hij
  rw [Matrix.add_apply, symmFromGenerators_apply_gt d τ p q hij, vecMulVec_apply]
  ring

/-- Entries strictly above the superdiagonal of `symmFromGenerators d τ p q + vecMulVec p q`
vanish. -/
theorem symmFromGenerators_add_vecMulVec_apply_gt {n : ℕ} (d : Fin n → ℂ)
    (τ : Fin (n - 1) → ℂ) (p q : Fin n → ℂ) {i j : Fin n} (h : (i : ℕ) + 1 < (j : ℕ)) :
    (symmFromGenerators d τ p q + vecMulVec p q) i j = 0 :=
  isLowerHessenberg_symmFromGenerators_add_vecMulVec d τ p q h

/-- Superdiagonal entries of `symmFromGenerators d τ p q + vecMulVec p q`. -/
theorem symmFromGenerators_add_vecMulVec_apply_superdiag {n : ℕ} (d : Fin n → ℂ)
    (τ : Fin (n - 1) → ℂ) (p q : Fin n → ℂ) {i j : Fin n} (h : (i : ℕ) + 1 = (j : ℕ)) :
    (symmFromGenerators d τ p q + vecMulVec p q) i j = τ ⟨i, by omega⟩ + p i * q j := by
  rw [Matrix.add_apply, symmFromGenerators_apply_superdiag d τ p q h, vecMulVec_apply]

/-- Diagonal entries of `symmFromGenerators d τ p q + vecMulVec p q`. -/
theorem symmFromGenerators_add_vecMulVec_apply_diag {n : ℕ} (d : Fin n → ℂ)
    (τ : Fin (n - 1) → ℂ) (p q : Fin n → ℂ) (i : Fin n) :
    (symmFromGenerators d τ p q + vecMulVec p q) i i = d i + p i * q i := by
  rw [Matrix.add_apply, symmFromGenerators_apply_diag, vecMulVec_apply]

/-- Subdiagonal entries of `symmFromGenerators d τ p q + vecMulVec p q`. -/
theorem symmFromGenerators_add_vecMulVec_apply_subdiag {n : ℕ} (d : Fin n → ℂ)
    (τ : Fin (n - 1) → ℂ) (p q : Fin n → ℂ) {i j : Fin n} (h : (j : ℕ) + 1 = (i : ℕ)) :
    (symmFromGenerators d τ p q + vecMulVec p q) i j = τ ⟨j, by omega⟩ + p i * q j := by
  rw [Matrix.add_apply, symmFromGenerators_apply_subdiag d τ p q h, vecMulVec_apply]

/-- Entries strictly below the subdiagonal of `symmFromGenerators d τ p q + vecMulVec p q`. -/
theorem symmFromGenerators_add_vecMulVec_apply_lt {n : ℕ} (d : Fin n → ℂ)
    (τ : Fin (n - 1) → ℂ) (p q : Fin n → ℂ) {i j : Fin n} (h : (j : ℕ) + 1 < (i : ℕ)) :
    (symmFromGenerators d τ p q + vecMulVec p q) i j = p i * q j - q i * p j := by
  rw [Matrix.add_apply, symmFromGenerators_apply_lt d τ p q h, vecMulVec_apply]
  ring

/-- Subtracting a scalar shift `μ` from the diagonal generator `d` subtracts `μ • 1` from
`symmFromGenerators d τ p q`, leaving `τ`, `p`, and `q` unchanged. -/
theorem symmFromGenerators_sub_const {n : ℕ} (d : Fin n → ℂ) (τ : Fin (n - 1) → ℂ)
    (p q : Fin n → ℂ) (μ : ℂ) :
    symmFromGenerators (fun i ↦ d i - μ) τ p q = symmFromGenerators d τ p q - μ • 1 := by
  ext i j
  obtain rfl | hne := eq_or_ne i j
  · simp
  · rw [Matrix.sub_apply, Matrix.smul_apply, one_apply_ne hne, smul_zero, sub_zero]
    obtain hgt | hsup | hsub | hlt :
        (i : ℕ) + 1 < (j : ℕ) ∨ (i : ℕ) + 1 = (j : ℕ) ∨
          (j : ℕ) + 1 = (i : ℕ) ∨ (j : ℕ) + 1 < (i : ℕ) := by
      have hval : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hne
      omega
    · simp [symmFromGenerators_apply_gt _ _ _ _ hgt]
    · simp [symmFromGenerators_apply_superdiag _ _ _ _ hsup]
    · simp [symmFromGenerators_apply_subdiag _ _ _ _ hsub]
    · simp [symmFromGenerators_apply_lt _ _ _ _ hlt]

/-- Shifting the diagonal generator `d` by `-μ` shifts the lower Hessenberg matrix
`symmFromGenerators d τ p q + vecMulVec p q` by `-μ • 1`. -/
theorem symmFromGenerators_sub_const_add_vecMulVec {n : ℕ} (d : Fin n → ℂ)
    (τ : Fin (n - 1) → ℂ) (p q : Fin n → ℂ) (μ : ℂ) :
    symmFromGenerators (fun i ↦ d i - μ) τ p q + vecMulVec p q =
      symmFromGenerators d τ p q + vecMulVec p q - μ • 1 := by
  rw [symmFromGenerators_sub_const, sub_add_eq_add_sub]

/-! ### Complex symmetric matrices with lower Hessenberg rank-one updates -/

/-- If `A : Matrix (Fin n) (Fin n) ℂ` is complex symmetric and `A + vecMulVec p q` is lower
Hessenberg, then every entry of `A` is determined by its diagonal `d`, its superdiagonal `τ`,
and the vectors `p` and `q` across all five index regions. -/
theorem symm_apply_of_add_vecMulVec_isLowerHessenberg {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {p q : Fin n → ℂ}
    (hA : A.IsSymm) (hH : (A + vecMulVec p q).IsLowerHessenberg) :
    let d : Fin n → ℂ := fun i ↦ A i i
    let τ : Fin (n - 1) → ℂ := fun k ↦ A ⟨k, by omega⟩ ⟨(k : ℕ) + 1, by omega⟩
    (∀ i j : Fin n, (i : ℕ) + 1 < (j : ℕ) → A i j = -p i * q j) ∧
    (∀ i j : Fin n, (h : (i : ℕ) + 1 = (j : ℕ)) → A i j = τ ⟨i, by omega⟩) ∧
    (∀ i : Fin n, A i i = d i) ∧
    (∀ i j : Fin n, (h : (j : ℕ) + 1 = (i : ℕ)) → A i j = τ ⟨j, by omega⟩) ∧
    (∀ i j : Fin n, (j : ℕ) + 1 < (i : ℕ) → A i j = -q i * p j) := by
  have hgt : ∀ i j : Fin n, (i : ℕ) + 1 < (j : ℕ) → A i j = -p i * q j := by
    intro i j hij
    have hzero : (A + vecMulVec p q) i j = 0 := hH hij
    rw [Matrix.add_apply, vecMulVec_apply] at hzero
    rw [eq_neg_of_add_eq_zero_left hzero, neg_mul]
  have hsup : ∀ i j : Fin n, (h : (i : ℕ) + 1 = (j : ℕ)) →
      A i j = A ⟨i, by omega⟩ ⟨(i : ℕ) + 1, by omega⟩ :=
    fun _ _ h ↦ congrArg₂ A rfl (Fin.ext h.symm)
  refine ⟨hgt, hsup, fun _ ↦ rfl, ?_, ?_⟩
  · intro i j h
    rw [← hA.apply i j]
    exact hsup j i h
  · intro i j hij
    rw [← hA.apply i j, hgt j i hij]
    ring

/-- Every complex symmetric matrix `A : Matrix (Fin n) (Fin n) ℂ` whose rank-one update
`A + vecMulVec p q` is lower Hessenberg coincides with `symmFromGenerators` applied to its
diagonal, its superdiagonal, and `(p, q)`. -/
theorem eq_symmFromGenerators_of_isSymm_of_isLowerHessenberg {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {p q : Fin n → ℂ}
    (hA : A.IsSymm) (hH : (A + vecMulVec p q).IsLowerHessenberg) :
    A = symmFromGenerators (fun i ↦ A i i)
      (fun k : Fin (n - 1) ↦ A ⟨k, by omega⟩ ⟨(k : ℕ) + 1, by omega⟩) p q := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := symm_apply_of_add_vecMulVec_isLowerHessenberg hA hH
  ext i j
  obtain hgt | hsup | heq | hsub | hlt :
      (i : ℕ) + 1 < (j : ℕ) ∨ (i : ℕ) + 1 = (j : ℕ) ∨
        (i : ℕ) = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) ∨ (j : ℕ) + 1 < (i : ℕ) := by omega
  · rw [h₁ i j hgt, symmFromGenerators_apply_gt _ _ _ _ hgt]
  · rw [h₂ i j hsup, symmFromGenerators_apply_superdiag _ _ _ _ hsup]
  · obtain rfl : i = j := Fin.ext heq
    rw [h₃ i, symmFromGenerators_apply_diag]
  · rw [h₄ i j hsub, symmFromGenerators_apply_subdiag _ _ _ _ hsub]
  · rw [h₅ i j hlt, symmFromGenerators_apply_lt _ _ _ _ hlt]

/-- A matrix `A : Matrix (Fin n) (Fin n) ℂ` is complex symmetric with `A + vecMulVec p q` lower
Hessenberg if and only if `A = symmFromGenerators d τ p q` for some diagonal `d` and superdiagonal
`τ`. -/
theorem isSymm_and_isLowerHessenberg_iff_exists_generators {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (p q : Fin n → ℂ) :
    A.IsSymm ∧ (A + vecMulVec p q).IsLowerHessenberg ↔
      ∃ (d : Fin n → ℂ) (τ : Fin (n - 1) → ℂ), A = symmFromGenerators d τ p q := by
  refine ⟨fun ⟨hA, hH⟩ ↦ ⟨_, _, eq_symmFromGenerators_of_isSymm_of_isLowerHessenberg hA hH⟩, ?_⟩
  rintro ⟨d, τ, rfl⟩
  exact ⟨isSymm_symmFromGenerators d τ p q,
    isLowerHessenberg_symmFromGenerators_add_vecMulVec d τ p q⟩

/-- Explicit `3 × 3` complex symmetric witness refuting the unshifted subdiagonal index `τ_i` in
the `j = i - 1` branch: there exist a complex symmetric matrix `A : Matrix (Fin 3) (Fin 3) ℂ`
and nonzero vectors `p, q : Fin 3 → ℂ` with `A + vecMulVec p q` lower Hessenberg whose
superdiagonal `τ k = A k (k + 1)` satisfies `τ 0 = 1` and `τ 1 = 2`, while at `(i, j) = (1, 0)`
(where `(j : ℕ) + 1 = (i : ℕ)`) one has `A 1 0 = τ 0` and `A 1 0 ≠ τ 1`. -/
theorem exists_counterexample_tridiag_subdiag_index :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℂ) (p q : Fin 3 → ℂ),
      p ≠ 0 ∧ q ≠ 0 ∧ A.IsSymm ∧ (A + vecMulVec p q).IsLowerHessenberg ∧
      let τ : Fin 2 → ℂ := fun k ↦ A ⟨k, by omega⟩ ⟨(k : ℕ) + 1, by omega⟩
      τ 0 = 1 ∧ τ 1 = 2 ∧
      ((0 : Fin 3) : ℕ) + 1 = ((1 : Fin 3) : ℕ) ∧
      A 1 0 = τ 0 ∧ A 1 0 ≠ τ 1 := by
  let p : Fin 3 → ℂ := ![0, 0, 1]
  let q : Fin 3 → ℂ := ![1, 2, 3]
  let A : Matrix (Fin 3) (Fin 3) ℂ := symmFromGenerators ![0, 0, 0] ![1, 2] p q
  let τ : Fin 2 → ℂ := fun k ↦ A ⟨k, by omega⟩ ⟨(k : ℕ) + 1, by omega⟩
  refine ⟨A, p, q, ?_, ?_, isSymm_symmFromGenerators _ _ _ _,
    isLowerHessenberg_symmFromGenerators_add_vecMulVec _ _ _ _, ?_⟩
  · intro hp
    have hp2 : p 2 = 0 := congrFun hp 2
    norm_num [p] at hp2
  · intro hq
    have hq0 : q 0 = 0 := congrFun hq 0
    norm_num [q] at hq0
  · change τ 0 = 1 ∧ τ 1 = 2 ∧ ((0 : Fin 3) : ℕ) + 1 = ((1 : Fin 3) : ℕ) ∧
      A 1 0 = τ 0 ∧ A 1 0 ≠ τ 1
    have hτ0 : τ 0 = 1 := by simp [τ, A]
    have hτ1 : τ 1 = 2 := by simp [τ, A]
    have hA10 : A 1 0 = 1 := by simp [A]
    refine ⟨hτ0, hτ1, rfl, hA10.trans hτ0.symm, ?_⟩
    rw [hA10, hτ1]
    norm_num

/-! ### Matrices with lower triangular rank-one updates -/

/-- If `B : Matrix (Fin n) (Fin n) ℂ` and `p q : Fin n → ℂ` satisfy that `B + vecMulVec p q` is
lower triangular, then the upper Hessenberg part of `B` (entries on and above the subdiagonal) is
determined entirely by its diagonal `d`, its subdiagonal `γ`, and the vectors `p` and `q`. -/
theorem apply_of_add_vecMulVec_isLowerTriangular {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℂ} {p q : Fin n → ℂ}
    (hL : (B + vecMulVec p q).IsLowerTriangular) :
    let d : Fin n → ℂ := fun i ↦ B i i
    let γ : Fin (n - 1) → ℂ := fun k ↦ B ⟨(k : ℕ) + 1, by omega⟩ ⟨k, by omega⟩
    (∀ i j : Fin n, i < j → B i j = -p i * q j) ∧
    (∀ i : Fin n, B i i = d i) ∧
    (∀ i j : Fin n, (h : (j : ℕ) + 1 = (i : ℕ)) → B i j = γ ⟨j, by omega⟩) := by
  refine ⟨?_, fun _ ↦ rfl, fun _ _ h ↦ congrArg₂ B (Fin.ext h.symm) rfl⟩
  intro i j hij
  have hzero : (B + vecMulVec p q) i j = 0 := hL hij
  rw [Matrix.add_apply, vecMulVec_apply] at hzero
  rw [eq_neg_of_add_eq_zero_left hzero, neg_mul]

/-- Non-degenerate `3 × 3` witness of a non-symmetric complex matrix `B` and nonzero vectors
`p, q : Fin 3 → ℂ` such that `B + vecMulVec p q` is lower triangular and `B` satisfies the
upper Hessenberg generator formulas. -/
theorem exists_nonsymm_add_vecMulVec_isLowerTriangular :
    ∃ (B : Matrix (Fin 3) (Fin 3) ℂ) (p q : Fin 3 → ℂ),
      p ≠ 0 ∧ q ≠ 0 ∧ ¬ B.IsSymm ∧ (B + vecMulVec p q).IsLowerTriangular ∧
      (∀ i j : Fin 3, i < j → B i j = -p i * q j) ∧
      (∀ i j : Fin 3, (h : (j : ℕ) + 1 = (i : ℕ)) →
        B i j = B ⟨(j : ℕ) + 1, by omega⟩ ⟨j, by omega⟩) := by
  let p : Fin 3 → ℂ := ![1, 2, 3]
  let q : Fin 3 → ℂ := ![1, 1, 1]
  let L : Matrix (Fin 3) (Fin 3) ℂ :=
    of fun i j ↦ if j ≤ i then ((i : ℕ) + (j : ℕ) + 1 : ℂ) else 0
  let B : Matrix (Fin 3) (Fin 3) ℂ := L - vecMulVec p q
  have hL : (B + vecMulVec p q).IsLowerTriangular := by
    intro i j hij
    have hnot_le : ¬ (j ≤ i) := not_le_of_gt hij
    simp [B, L, hnot_le]
  obtain ⟨hup, _, hsub⟩ := apply_of_add_vecMulVec_isLowerTriangular hL
  refine ⟨B, p, q, ?_, ?_, ?_, hL, hup, hsub⟩
  · intro hp
    have hp0 : p 0 = 0 := congrFun hp 0
    norm_num [p] at hp0
  · intro hq
    have hq0 : q 0 = 0 := congrFun hq 0
    norm_num [q] at hq0
  · intro hsymm
    have h01 : B 1 0 = B 0 1 := hsymm.apply 0 1
    norm_num [B, L, p, q, vecMulVec_apply] at h01

end Matrix

end
