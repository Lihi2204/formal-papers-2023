module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alaa Ibrahim, Bruno Salvy, "Positivity
   certificates for linear recurrences", arXiv:2306.05930, https://arxiv.org/abs/2306.05930.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Order.WithBot
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Data.Matrix.BirkhoffContraction

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Positivity Certificates of Linear Recurrences

Formalizes the foundational objects from Sections 1, 2, 3, and 4 of Alaa Ibrahim and Bruno Salvy,
*"Positivity certificates for linear recurrences"* (`arXiv:2306.05930`):

- P-finite scalar linear recurrences (`main.tex:53-55`), companion matrices (`main.tex:173-179`),
  matrix recurrences `U_{n+1} = A(n) U_n` (`main.tex:170`), and Poincaré-type recurrences
  (Definition 1, `main.tex:183-185`).
- Dominant and unique simple dominant eigenvalues (Definition 2, `main.tex:202-205`).
- Coordinatewise vector and matrix positivity / nonnegativity (Definition 3, `main.tex:266-268`).
- Hilbert's projective pseudo-metric via `TauCeti.hilbertProjectiveDist` (Definition 4,
  `main.tex:412-415`) and the convex cones `B_r(v)` (`main.tex:288-294`) and
  `C_r(v) = T⁻¹ B_r(v)` (`main.tex:296`), together with the exact finite-generator
  characterization of `B_r(v)` by its `2^d - 2` extreme rays.
- Positivity certificates `(T, r, N, m)` (`main.tex:284-308`) and their soundness proof by
  induction under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2306_05930.VecPos`, `VecNonneg`, `MatPos`, `MatNonneg`
- `Papers.arxiv_2306_05930.matRecSeq`, `matProd`
- `Papers.arxiv_2306_05930.IsPFiniteRecurrence`, `companionMatrix`, `shiftVec`
- `Papers.arxiv_2306_05930.IsPoincareType`
- `Papers.arxiv_2306_05930.IsDominantEigenvalue`, `IsUniqueSimpleDominantEigenvalue`,
  `HasUniqueSimpleDominantEigenvalue`
- `Papers.arxiv_2306_05930.hilbertDist`
- `Papers.arxiv_2306_05930.coneB`, `coneC`, `coneBGen`, `coneBGenIndex`
- `Papers.arxiv_2306_05930.PositivityCertificate`, `IsValidCertificate`

## Main results

- `Papers.arxiv_2306_05930.shiftVec_succ_eq_companionMatrix_mulVec`
- `Papers.arxiv_2306_05930.companionMatrix_mulVec_vandermonde`
- `Papers.arxiv_2306_05930.isReal_of_unique_dominant_eigenvalue`
- `Papers.arxiv_2306_05930.hilbertDist_eq_log_max_div_min`
- `Papers.arxiv_2306_05930.mem_coneB_iff_hilbertDist_le`
- `Papers.arxiv_2306_05930.card_coneBGenIndex`
- `Papers.arxiv_2306_05930.mem_coneB_iff_posComb_generators`
- `Papers.arxiv_2306_05930.mapsTo_coneB_iff_generators`
- `Papers.arxiv_2306_05930.coneC_subset_vecPos_iff_generators`
- `Papers.arxiv_2306_05930.IsValidCertificate.vecNonneg_matRecSeq`
-/

public section

namespace Papers.arxiv_2306_05930

open scoped BigOperators
open Filter Matrix Polynomial Topology

/-! ### 1. Coordinatewise Positivity and Nonnegativity (`main.tex:266-268`) -/

/-- A real vector is positive when every coordinate is strictly positive (`main.tex:266-268`). -/
def VecPos {ι : Type*} (v : ι → ℝ) : Prop :=
  ∀ i, 0 < v i

/-- A real vector is nonnegative when every coordinate is nonnegative (`main.tex:266-268`). -/
def VecNonneg {ι : Type*} (v : ι → ℝ) : Prop :=
  ∀ i, 0 ≤ v i

/-- A real matrix is positive when every entry is strictly positive (`main.tex:266-268`). -/
def MatPos {ι κ : Type*} (A : Matrix ι κ ℝ) : Prop :=
  ∀ i j, 0 < A i j

/-- A real matrix is nonnegative when every entry is nonnegative (`main.tex:266-268`). -/
def MatNonneg {ι κ : Type*} (A : Matrix ι κ ℝ) : Prop :=
  ∀ i j, 0 ≤ A i j

theorem vecPos_iff {ι : Type*} {v : ι → ℝ} : VecPos v ↔ ∀ i, 0 < v i := Iff.rfl

theorem vecNonneg_iff {ι : Type*} {v : ι → ℝ} : VecNonneg v ↔ ∀ i, 0 ≤ v i := Iff.rfl

theorem matPos_iff {ι κ : Type*} {A : Matrix ι κ ℝ} : MatPos A ↔ ∀ i j, 0 < A i j := Iff.rfl

theorem matNonneg_iff {ι κ : Type*} {A : Matrix ι κ ℝ} : MatNonneg A ↔ ∀ i j, 0 ≤ A i j := Iff.rfl

theorem VecPos.apply {ι : Type*} {v : ι → ℝ} (hv : VecPos v) (i : ι) : 0 < v i := hv i

theorem VecNonneg.apply {ι : Type*} {v : ι → ℝ} (hv : VecNonneg v) (i : ι) : 0 ≤ v i := hv i

theorem MatPos.apply {ι κ : Type*} {A : Matrix ι κ ℝ} (hA : MatPos A) (i : ι) (j : κ) :
    0 < A i j := hA i j

theorem MatNonneg.apply {ι κ : Type*} {A : Matrix ι κ ℝ} (hA : MatNonneg A) (i : ι) (j : κ) :
    0 ≤ A i j := hA i j

theorem VecPos.vecNonneg {ι : Type*} {v : ι → ℝ} (hv : VecPos v) : VecNonneg v :=
  fun i ↦ le_of_lt (hv i)

theorem MatPos.matNonneg {ι κ : Type*} {A : Matrix ι κ ℝ} (hA : MatPos A) : MatNonneg A :=
  fun i j ↦ le_of_lt (hA i j)

theorem VecPos.smul {ι : Type*} {v : ι → ℝ} {c : ℝ} (hc : 0 < c) (hv : VecPos v) :
    VecPos (c • v) :=
  fun i ↦ mul_pos hc (hv i)

theorem VecPos.add {ι : Type*} {u v : ι → ℝ} (hu : VecPos u) (hv : VecPos v) :
    VecPos (u + v) :=
  fun i ↦ add_pos (hu i) (hv i)

theorem VecPos.ne_zero {ι : Type*} [Nonempty ι] {v : ι → ℝ} (hv : VecPos v) : v ≠ 0 := by
  intro h
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hi := hv i
  rw [h, Pi.zero_apply] at hi
  exact lt_irrefl 0 hi

theorem MatPos.mulVec_vecPos {ι κ : Type*} [Fintype κ] [Nonempty κ]
    {A : Matrix ι κ ℝ} {v : κ → ℝ} (hA : MatPos A) (hv : VecPos v) :
    VecPos (A *ᵥ v) := by
  intro i
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_pos (fun j _ ↦ mul_pos (hA i j) (hv j)) Finset.univ_nonempty

theorem MatNonneg.mulVec_vecNonneg {ι κ : Type*} [Fintype κ]
    {A : Matrix ι κ ℝ} {v : κ → ℝ} (hA : MatNonneg A) (hv : VecNonneg v) :
    VecNonneg (A *ᵥ v) := by
  intro i
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (hv j)

theorem MatPos.mul_matPos {ι κ μ : Type*} [Fintype κ] [Nonempty κ]
    {A : Matrix ι κ ℝ} {B : Matrix κ μ ℝ} (hA : MatPos A) (hB : MatPos B) :
    MatPos (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Finset.sum_pos (fun k _ ↦ mul_pos (hA i k) (hB k j)) Finset.univ_nonempty

theorem MatPos.transpose {ι κ : Type*} {A : Matrix ι κ ℝ} (hA : MatPos A) : MatPos Aᵀ :=
  fun i j ↦ hA j i

theorem matPos_mulVec_pos_of_matNonneg_row_pos {ι κ : Type*} [Fintype κ]
    {A : Matrix ι κ ℝ} {v : κ → ℝ} (hA : MatNonneg A)
    (hrow : ∀ i, ∃ j, 0 < A i j) (hv : VecPos v) :
    VecPos (A *ᵥ v) := by
  intro i
  obtain ⟨j₀, hj₀⟩ := hrow i
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hA i j) (le_of_lt (hv j)))
    ⟨j₀, Finset.mem_univ j₀, mul_pos hj₀ (hv j₀)⟩

/-! ### 2. Matrix Recurrences, Matrix Factorials, and P-Finite Sequences -/

/-- The sequence `U_n` defined by the first-order matrix recurrence `U_{n+1} = A(n) U_n` with
initial condition `U_0` (`main.tex:170`). -/
def matRecSeq {ι R : Type*} [Fintype ι] [Semiring R]
    (A : ℕ → Matrix ι ι R) (U₀ : ι → R) : ℕ → ι → R
  | 0 => U₀
  | n + 1 => A n *ᵥ matRecSeq A U₀ n

@[simp]
theorem matRecSeq_zero {ι R : Type*} [Fintype ι] [Semiring R]
    (A : ℕ → Matrix ι ι R) (U₀ : ι → R) :
    matRecSeq A U₀ 0 = U₀ := (rfl)

@[simp]
theorem matRecSeq_succ {ι R : Type*} [Fintype ι] [Semiring R]
    (A : ℕ → Matrix ι ι R) (U₀ : ι → R) (n : ℕ) :
    matRecSeq A U₀ (n + 1) = A n *ᵥ matRecSeq A U₀ n := (rfl)

/-- The left matrix factorial `A(n-1) A(n-2) ⋯ A(0)` (with `matProd A 0 = 1`, `main.tex:180`). -/
def matProd {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (A : ℕ → Matrix ι ι R) : ℕ → Matrix ι ι R
  | 0 => 1
  | n + 1 => A n * matProd A n

@[simp]
theorem matProd_zero {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (A : ℕ → Matrix ι ι R) :
    matProd A 0 = 1 := (rfl)

@[simp]
theorem matProd_succ {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (A : ℕ → Matrix ι ι R) (n : ℕ) :
    matProd A (n + 1) = A n * matProd A n := (rfl)

/-- The `m`-step product `A(n + m - 1) ⋯ A(n)` (`main.tex:307, 483`). -/
def matStepProd {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (A : ℕ → Matrix ι ι R) (n : ℕ) : ℕ → Matrix ι ι R
  | 0 => 1
  | m + 1 => A (n + m) * matStepProd A n m

@[simp]
theorem matStepProd_zero {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (A : ℕ → Matrix ι ι R) (n : ℕ) :
    matStepProd A n 0 = 1 := (rfl)

@[simp]
theorem matStepProd_succ {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (A : ℕ → Matrix ι ι R) (n m : ℕ) :
    matStepProd A n (m + 1) = A (n + m) * matStepProd A n m := (rfl)

theorem matStepProd_one {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (A : ℕ → Matrix ι ι R) (n : ℕ) :
    matStepProd A n 1 = A n := by
  simp only [matStepProd_succ, matStepProd_zero, add_zero, mul_one]

/-- Recovery of `U_n` from initial conditions via the matrix factorial (`main.tex:180`). -/
theorem matRecSeq_eq_matProd_mulVec {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (A : ℕ → Matrix ι ι R) (U₀ : ι → R) (n : ℕ) :
    matRecSeq A U₀ n = matProd A n *ᵥ U₀ := by
  induction n with
  | zero => simp only [matRecSeq_zero, matProd_zero, Matrix.one_mulVec]
  | succ n ih => simp only [matRecSeq_succ, matProd_succ, ih, Matrix.mulVec_mulVec]

/-- Advancing `U_n` by `m` steps equals multiplication by `matStepProd A n m`. -/
theorem matRecSeq_add_eq_matStepProd_mulVec {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (A : ℕ → Matrix ι ι R) (U₀ : ι → R) (n m : ℕ) :
    matRecSeq A U₀ (n + m) = matStepProd A n m *ᵥ matRecSeq A U₀ n := by
  induction m with
  | zero => simp only [add_zero, matStepProd_zero, Matrix.one_mulVec]
  | succ m ih =>
    rw [← add_assoc, matRecSeq_succ, matStepProd_succ, ih, Matrix.mulVec_mulVec]

/-- Splitting a matrix factorial at an intermediate index `k ≤ n`. -/
theorem matProd_add_eq_matStepProd_mul_matProd {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Semiring R] (A : ℕ → Matrix ι ι R) (k m : ℕ) :
    matProd A (k + m) = matStepProd A k m * matProd A k := by
  induction m with
  | zero => simp only [add_zero, matStepProd_zero, one_mul]
  | succ m ih => rw [← add_assoc, matProd_succ, matStepProd_succ, ih, Matrix.mul_assoc]

/-- If every `A n` is a unit, then every matrix factorial `matProd A n` is a unit. -/
theorem isUnit_matProd {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {A : ℕ → Matrix ι ι R} (hA : ∀ n, IsUnit (A n)) (n : ℕ) :
    IsUnit (matProd A n) := by
  induction n with
  | zero => simp only [matProd_zero, isUnit_one]
  | succ n ih =>
    rw [matProd_succ]
    exact (hA n).mul ih

/-- A scalar sequence `u : ℕ → ℝ` satisfies the order-`d` P-finite linear recurrence
`p_d(n) u_{n+d} = ∑_{i < d} p_i(n) u_{n+i}` (`main.tex:53-55`). -/
def IsPFiniteRecurrence {d : ℕ} (p : Fin (d + 1) → ℝ[X]) (u : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, (p (Fin.last d)).eval (n : ℝ) ≠ 0) ∧
  ∀ n : ℕ, (p (Fin.last d)).eval (n : ℝ) * u (n + d) =
    ∑ i : Fin d, (p i.castSucc).eval (n : ℝ) * u (n + i.1)

/-- The sliding window vector `U_n = (u_n, u_{n+1}, ..., u_{n+d-1})^T` (`main.tex:168`). -/
def shiftVec (u : ℕ → ℝ) (d n : ℕ) : Fin d → ℝ :=
  fun i ↦ u (n + i.1)

@[simp]
theorem shiftVec_apply (u : ℕ → ℝ) (d n : ℕ) (i : Fin d) :
    shiftVec u d n i = u (n + i.1) := (rfl)

/-- The companion matrix `A(n)` associated to a P-finite recurrence of order `d`
(`main.tex:173-179`). -/
noncomputable def companionMatrix {d : ℕ} (p : Fin (d + 1) → ℝ[X]) (n : ℕ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    if i.1 + 1 < d then
      if j.1 = i.1 + 1 then 1 else 0
    else
      (p j.castSucc).eval (n : ℝ) / (p (Fin.last d)).eval (n : ℝ)

/-- Equivalence between a P-finite scalar recurrence and its first-order companion matrix
recurrence `U_{n+1} = A(n) U_n` (`main.tex:168-179`). -/
theorem shiftVec_succ_eq_companionMatrix_mulVec {d : ℕ} {p : Fin (d + 1) → ℝ[X]}
    {u : ℕ → ℝ} (hu : IsPFiniteRecurrence p u) (n : ℕ) :
    shiftVec u d (n + 1) = companionMatrix p n *ᵥ shiftVec u d n := by
  ext i
  rw [shiftVec_apply, Matrix.mulVec, dotProduct]
  by_cases hi : i.1 + 1 < d
  · have hsum : ∑ j : Fin d, companionMatrix p n i j * shiftVec u d n j =
        shiftVec u d n ⟨i.1 + 1, hi⟩ := by
      rw [Finset.sum_eq_single ⟨i.1 + 1, hi⟩]
      · simp [companionMatrix, hi]
      · intro j _ hj
        have hne : j.1 ≠ i.1 + 1 := fun h ↦ hj (Fin.ext h)
        simp [companionMatrix, hi, hne]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hsum, shiftVec_apply]
    congr 1
    simp only []
    omega
  · have hlast : i.1 + 1 = d := by omega
    have hpd : (p (Fin.last d)).eval (n : ℝ) ≠ 0 := hu.1 n
    have hsum : ∑ j : Fin d, companionMatrix p n i j * shiftVec u d n j =
        (∑ j : Fin d, (p j.castSucc).eval (n : ℝ) * u (n + j.1)) /
          (p (Fin.last d)).eval (n : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [companionMatrix, Matrix.of_apply, hi, ↓reduceIte, shiftVec_apply]
      ring
    rw [hsum, ← hu.2 n, mul_div_cancel_left₀ _ hpd]
    congr 1
    omega

/-- The constant companion matrix with last row `c : Fin d → ℝ` (`main.tex:173-179`). -/
def constCompanionMatrix {d : ℕ} (c : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    if i.1 + 1 < d then
      if j.1 = i.1 + 1 then 1 else 0
    else
      c j

theorem constCompanionMatrix_apply {d : ℕ} (c : Fin d → ℝ) (i j : Fin d) :
    constCompanionMatrix c i j =
      if i.1 + 1 < d then if j.1 = i.1 + 1 then 1 else 0 else c j := by rfl

/-- If `λ` is an eigenvalue of a companion matrix (equivalently `λ^d = ∑ c_j λ^j`), then
`(1, λ, ..., λ^{d-1})^T` is a corresponding eigenvector (`main.tex:278-279`). -/
theorem constCompanionMatrix_mulVec_geom {d : ℕ} (c : Fin d → ℝ) (lam : ℝ)
    (hlam : lam ^ d = ∑ j : Fin d, c j * lam ^ j.1) :
    constCompanionMatrix c *ᵥ (fun i : Fin d ↦ lam ^ i.1) =
      lam • (fun i : Fin d ↦ lam ^ i.1) := by
  ext i
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  by_cases hi : i.1 + 1 < d
  · rw [Finset.sum_eq_single ⟨i.1 + 1, hi⟩]
    · simp only [constCompanionMatrix, Matrix.of_apply, hi, ↓reduceIte, one_mul]
      rw [pow_succ']
    · intro j _ hj
      have hne : j.1 ≠ i.1 + 1 := fun h ↦ hj (Fin.ext h)
      simp [constCompanionMatrix, hi, hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · have hlast : i.1 + 1 = d := by omega
    have hsum : ∑ j : Fin d, constCompanionMatrix c i j * lam ^ j.1 =
        ∑ j : Fin d, c j * lam ^ j.1 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [constCompanionMatrix, hi]
    have hpow : lam ^ d = lam ^ (i.1 + 1) := congrArg (lam ^ ·) hlast.symm
    rw [hsum, ← hlam, hpow, pow_succ']

/-- For a positive eigenvalue `λ > 0`, the geometric eigenvector `(1, λ, ..., λ^{d-1})^T` of a
companion matrix is strictly positive (`main.tex:278-279`). -/
theorem vecPos_geom {d : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    VecPos (fun i : Fin d ↦ lam ^ i.1) :=
  fun i ↦ pow_pos hlam i.1

/-! ### 3. Poincaré Type and Dominant Eigenvalues (`main.tex:183-205`) -/

/-- Definition 1 (`main.tex:183-185`): A first-order linear matrix recurrence `U_{n+1} = A(n) U_n`
is of *Poincaré type* with limit matrix `A_lim` if `A(n) → A_lim` as `n → ∞`. -/
def IsPoincareType {ι 𝕜 : Type*} [TopologicalSpace 𝕜]
    (A : ℕ → Matrix ι ι 𝕜) (A_lim : Matrix ι ι 𝕜) : Prop :=
  Tendsto A atTop (𝓝 A_lim)

theorem isPoincareType_iff {ι 𝕜 : Type*} [TopologicalSpace 𝕜]
    {A : ℕ → Matrix ι ι 𝕜} {A_lim : Matrix ι ι 𝕜} :
    IsPoincareType A A_lim ↔ Tendsto A atTop (𝓝 A_lim) := Iff.rfl

theorem IsPoincareType.tendsto {ι 𝕜 : Type*} [TopologicalSpace 𝕜]
    {A : ℕ → Matrix ι ι 𝕜} {A_lim : Matrix ι ι 𝕜} (h : IsPoincareType A A_lim) :
    Tendsto A atTop (𝓝 A_lim) := h

/-- If `A(n) → A_lim`, then the `m`-step product `A(n+m-1) ⋯ A(n)` tends to `A_lim ^ m`. -/
theorem IsPoincareType.tendsto_matStepProd {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace 𝕜] [Semiring 𝕜] [ContinuousAdd 𝕜] [ContinuousMul 𝕜]
    {A : ℕ → Matrix ι ι 𝕜} {A_lim : Matrix ι ι 𝕜} (hA : IsPoincareType A A_lim) (m : ℕ) :
    Tendsto (fun n ↦ matStepProd A n m) atTop (𝓝 (A_lim ^ m)) := by
  induction m with
  | zero =>
    simp only [matStepProd_zero, pow_zero]
    exact tendsto_const_nhds
  | succ m ih =>
    simp only [matStepProd_succ, pow_succ']
    have hshift : Tendsto (fun n ↦ A (n + m)) atTop (𝓝 A_lim) :=
      hA.comp (tendsto_add_atTop_nat m)
    exact hshift.mul ih

/-- Definition 2 (`main.tex:202-205`): A complex number `μ` is a *dominant eigenvalue* of a
complex matrix `A` if it is a root of the characteristic polynomial of `A` of maximum modulus. -/
def IsDominantEigenvalue {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (μ : ℂ) : Prop :=
  A.charpoly.IsRoot μ ∧ ∀ ν : ℂ, A.charpoly.IsRoot ν → ‖ν‖ ≤ ‖μ‖

/-- Definition 2 (`main.tex:202-205`): `lam` is a *unique simple dominant eigenvalue* of a complex
matrix `A` if `lam ≠ 0`, `lam` is a simple root of `A.charpoly`, and every other complex root `ν`
of `A.charpoly` has strictly smaller modulus `‖ν‖ < ‖lam‖`. -/
def IsUniqueSimpleDominantEigenvalue {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (lam : ℂ) : Prop :=
  A.charpoly.rootMultiplicity lam = 1 ∧
  lam ≠ 0 ∧
  ∀ ν : ℂ, A.charpoly.IsRoot ν → ν ≠ lam → ‖ν‖ < ‖lam‖

/-- A real matrix `A` has a *unique simple dominant eigenvalue* `lam : ℝ` if `(lam : ℂ)` is a
unique simple dominant eigenvalue of `A.map Complex.ofReal`. -/
def HasUniqueSimpleDominantEigenvalue {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) : Prop :=
  IsUniqueSimpleDominantEigenvalue (A.map Complex.ofReal) (lam : ℂ)

theorem IsUniqueSimpleDominantEigenvalue.rootMultiplicity {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℂ} {lam : ℂ} (h : IsUniqueSimpleDominantEigenvalue A lam) :
    A.charpoly.rootMultiplicity lam = 1 := h.1

theorem IsUniqueSimpleDominantEigenvalue.ne_zero {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℂ} {lam : ℂ} (h : IsUniqueSimpleDominantEigenvalue A lam) :
    lam ≠ 0 := h.2.1

theorem IsUniqueSimpleDominantEigenvalue.norm_lt {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℂ} {lam : ℂ} (h : IsUniqueSimpleDominantEigenvalue A lam)
    {ν : ℂ} (hν : A.charpoly.IsRoot ν) (hne : ν ≠ lam) :
    ‖ν‖ < ‖lam‖ := h.2.2 ν hν hne

theorem isUniqueSimpleDominantEigenvalue_iff {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℂ} {lam : ℂ} :
    IsUniqueSimpleDominantEigenvalue A lam ↔
      A.charpoly.rootMultiplicity lam = 1 ∧ lam ≠ 0 ∧
      ∀ ν : ℂ, A.charpoly.IsRoot ν → ν ≠ lam → ‖ν‖ < ‖lam‖ := Iff.rfl

theorem hasUniqueSimpleDominantEigenvalue_iff {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {lam : ℝ} :
    HasUniqueSimpleDominantEigenvalue A lam ↔
      IsUniqueSimpleDominantEigenvalue (A.map Complex.ofReal) (lam : ℂ) := Iff.rfl

theorem HasUniqueSimpleDominantEigenvalue.toComplex {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {lam : ℝ} (h : HasUniqueSimpleDominantEigenvalue A lam) :
    IsUniqueSimpleDominantEigenvalue (A.map Complex.ofReal) (lam : ℂ) := h

theorem HasUniqueSimpleDominantEigenvalue.rootMultiplicity {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {lam : ℝ} (h : HasUniqueSimpleDominantEigenvalue A lam) :
    (A.map Complex.ofReal).charpoly.rootMultiplicity (lam : ℂ) = 1 := h.1

theorem HasUniqueSimpleDominantEigenvalue.ne_zero {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {lam : ℝ} (h : HasUniqueSimpleDominantEigenvalue A lam) :
    lam ≠ 0 := Complex.ofReal_ne_zero.mp h.2.1

theorem HasUniqueSimpleDominantEigenvalue.norm_lt {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {lam : ℝ} (h : HasUniqueSimpleDominantEigenvalue A lam)
    {ν : ℂ} (hν : (A.map Complex.ofReal).charpoly.IsRoot ν) (hne : ν ≠ (lam : ℂ)) :
    ‖ν‖ < ‖(lam : ℂ)‖ := h.2.2 ν hν hne

theorem IsUniqueSimpleDominantEigenvalue.isRoot {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {lam : ℂ}
    (h : IsUniqueSimpleDominantEigenvalue A lam) : A.charpoly.IsRoot lam := by
  have hne : A.charpoly.rootMultiplicity lam ≠ 0 := by rw [h.1]; exact one_ne_zero
  exact (Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic A).ne_zero).mp
    (Nat.pos_of_ne_zero hne)

theorem IsUniqueSimpleDominantEigenvalue.isDominant {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    {lam : ℂ} (h : IsUniqueSimpleDominantEigenvalue A lam) :
    IsDominantEigenvalue A lam := by
  refine ⟨h.isRoot, fun ν hν ↦ ?_⟩
  by_cases hEq : ν = lam
  · rw [hEq]
  · exact le_of_lt (h.2.2 ν hν hEq)

/-- If a real matrix `A` has a unique complex dominant eigenvalue `lam`, then `lam` is real
(`main.tex:494`). -/
theorem im_eq_zero_of_unique_dominant_eigenvalue {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {lam : ℂ} (hroot : (A.map Complex.ofReal).charpoly.IsRoot lam)
    (huniq : ∀ ν : ℂ, (A.map Complex.ofReal).charpoly.IsRoot ν → ν ≠ lam → ‖ν‖ < ‖lam‖) :
    lam.im = 0 := by
  have hmap : (A.map Complex.ofReal).charpoly = A.charpoly.map Complex.ofRealHom :=
    Matrix.charpoly_map A Complex.ofRealHom
  have hconj_root : (A.map Complex.ofReal).charpoly.IsRoot (starRingEnd ℂ lam) := by
    rw [hmap, Polynomial.IsRoot, Polynomial.eval_map] at hroot ⊢
    have hconj_eval : Polynomial.eval₂ Complex.ofRealHom (starRingEnd ℂ lam) A.charpoly =
        starRingEnd ℂ (Polynomial.eval₂ Complex.ofRealHom lam A.charpoly) := by
      induction A.charpoly using Polynomial.induction_on' with
      | add p q hp hq => simp [Polynomial.eval₂_add, map_add, hp, hq]
      | monomial n a => simp [Polynomial.eval₂_monomial, Complex.conj_ofReal]
    rw [hconj_eval, hroot, map_zero]
  by_contra him
  have hne : starRingEnd ℂ lam ≠ lam := by
    intro heq
    have h1 := congrArg Complex.im heq
    simp only [Complex.conj_im] at h1
    exact him (by linarith)
  have hlt := huniq (starRingEnd ℂ lam) hconj_root hne
  rw [Complex.norm_conj] at hlt
  exact lt_irrefl _ hlt

/-! ### 4. Hilbert's Projective Metric and Cones `B_r(v)`, `C_r(v)` (`main.tex:288-297, 412-422`) -/

/-- Definition 4 (`main.tex:412-415`): Hilbert's projective pseudo-metric on positive real vectors,
reusing `TauCeti.hilbertProjectiveDist`. -/
noncomputable abbrev hilbertDist {ι : Type*} (x y : ι → ℝ) : ℝ :=
  TauCeti.hilbertProjectiveDist x y

/-- Exact formula `d_H(x, y) = log (max_i (x_i / y_i) / min_i (x_i / y_i))` on `ℝ_{>0}^d`
(`main.tex:414`). -/
theorem hilbertDist_eq_log_sup_div_inf {ι : Type*} [Fintype ι] [Nonempty ι]
    {x y : ι → ℝ} (hx : VecPos x) (hy : VecPos y) :
    hilbertDist x y =
      Real.log ((Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i / y i)) /
        (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x i / y i))) := by
  set M := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i / y i) with hM_def
  set m := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x i / y i) with hm_def
  have hm_pos : 0 < m := by
    rw [Finset.lt_inf'_iff]
    exact fun i _ ↦ div_pos (hx i) (hy i)
  have hm_le_M : m ≤ M := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact (Finset.inf'_le (fun i ↦ x i / y i) (Finset.mem_univ i₀)).trans
      (Finset.le_sup' (fun i ↦ x i / y i) (Finset.mem_univ i₀))
  have hlog_nonneg : 0 ≤ Real.log (M / m) :=
    Real.log_nonneg ((one_le_div hm_pos).mpr hm_le_M)
  apply le_antisymm
  · refine TauCeti.hilbertProjectiveDist_le (fun i j ↦ ?_) hlog_nonneg
    have hratio : x i * y j / (y i * x j) = (x i / y i) / (x j / y j) := by
      have hyi : y i ≠ 0 := ne_of_gt (hy i)
      have hxj : x j ≠ 0 := ne_of_gt (hx j)
      have hyj : y j ≠ 0 := ne_of_gt (hy j)
      field_simp [hyi, hxj, hyj]
    rw [hratio]
    refine Real.log_le_log (div_pos (div_pos (hx i) (hy i)) (div_pos (hx j) (hy j))) ?_
    exact div_le_div₀ (le_of_lt (lt_of_lt_of_le hm_pos hm_le_M))
      (Finset.le_sup' (fun k ↦ x k / y k) (Finset.mem_univ i))
      hm_pos
      (Finset.inf'_le (fun k ↦ x k / y k) (Finset.mem_univ j))
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ x i / y i)
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ x i / y i)
    have hratio : M / m = x i₀ * y j₀ / (y i₀ * x j₀) := by
      rw [hM_def, hm_def, hi₀, hj₀]
      have hyi : y i₀ ≠ 0 := ne_of_gt (hy i₀)
      have hxj : x j₀ ≠ 0 := ne_of_gt (hx j₀)
      have hyj : y j₀ ≠ 0 := ne_of_gt (hy j₀)
      field_simp [hyi, hxj, hyj]
    rw [hratio]
    exact TauCeti.log_le_hilbertProjectiveDist x y i₀ j₀

/-- The convex cone `B_r(v)` (`main.tex:288-291`). For `r = ⊤` (`r = ∞`), this is `ℝ_{>0}^d`;
for finite `r : ℝ`, it is `{x ∈ ℝ_{>0}^d | ∀ i j, x_i v_j ≤ r x_j v_i}`. -/
def coneB {ι : Type*} (r : WithTop ℝ) (v : ι → ℝ) : Set (ι → ℝ) :=
  match r with
  | ⊤ => {x | VecPos x}
  | (r₀ : ℝ) => {x | VecPos x ∧ ∀ i j, x i * v j ≤ r₀ * x j * v i}

theorem mem_coneB_top {ι : Type*} {v x : ι → ℝ} :
    x ∈ coneB ⊤ v ↔ VecPos x := Iff.rfl

theorem mem_coneB_coe {ι : Type*} {r : ℝ} {v x : ι → ℝ} :
    x ∈ coneB (r : WithTop ℝ) v ↔ VecPos x ∧ ∀ i j, x i * v j ≤ r * x j * v i := Iff.rfl

/-- `B_r(v)` is always contained in `ℝ_{>0}^d`. -/
theorem coneB_subset_vecPos {ι : Type*} (r : WithTop ℝ) (v : ι → ℝ) :
    coneB r v ⊆ {x | VecPos x} := by
  cases r with
  | top => exact Set.Subset.rfl
  | coe r₀ => intro x hx; exact hx.1

/-- `v ∈ B_r(v)` whenever `v > 0` and `1 ≤ r` (or `r = ⊤`). -/
theorem self_mem_coneB {ι : Type*} {r : WithTop ℝ} {v : ι → ℝ} (hv : VecPos v)
    (hr : (1 : WithTop ℝ) ≤ r) : v ∈ coneB r v := by
  cases r with
  | top => exact hv
  | coe r₀ =>
    have hr₀ : (1 : ℝ) ≤ r₀ := WithTop.coe_le_coe.mp hr
    refine ⟨hv, fun i j ↦ ?_⟩
    have hnonneg : 0 ≤ v j * v i := mul_nonneg (le_of_lt (hv j)) (le_of_lt (hv i))
    calc v i * v j = 1 * (v j * v i) := by ring
      _ ≤ r₀ * (v j * v i) := mul_le_mul_of_nonneg_right hr₀ hnonneg
      _ = r₀ * v j * v i := by ring

/-- `B_r(v)` is closed under positive scalar multiplication. -/
theorem smul_mem_coneB {ι : Type*} {r : WithTop ℝ} {v x : ι → ℝ} {c : ℝ}
    (hc : 0 < c) (hx : x ∈ coneB r v) : c • x ∈ coneB r v := by
  cases r with
  | top => exact hx.smul hc
  | coe r₀ =>
    refine ⟨hx.1.smul hc, fun i j ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    have h := mul_le_mul_of_nonneg_left (hx.2 i j) (le_of_lt hc)
    linarith

/-- `B_r(v)` is closed under vector addition (hence a convex cone). -/
theorem add_mem_coneB {ι : Type*} {r : WithTop ℝ} {v x y : ι → ℝ}
    (hx : x ∈ coneB r v) (hy : y ∈ coneB r v) : x + y ∈ coneB r v := by
  cases r with
  | top => exact hx.add hy
  | coe r₀ =>
    refine ⟨hx.1.add hy.1, fun i j ↦ ?_⟩
    simp only [Pi.add_apply]
    have h1 := hx.2 i j
    have h2 := hy.2 i j
    linarith

/-- For finite `r ≥ 1` and `v > 0`, `B_r(v)` coincides with the closed Hilbert ball of radius
`log r` centered at `v` (`main.tex:421-422`). -/
theorem mem_coneB_iff_hilbertDist_le {ι : Type*} [Finite ι] {r : ℝ} (hr : 1 ≤ r)
    {v x : ι → ℝ} (hv : VecPos v) :
    x ∈ coneB (r : WithTop ℝ) v ↔ VecPos x ∧ hilbertDist x v ≤ Real.log r := by
  rw [mem_coneB_coe]
  constructor
  · rintro ⟨hx, hle⟩
    refine ⟨hx, TauCeti.hilbertProjectiveDist_le (fun i j ↦ ?_) (Real.log_nonneg hr)⟩
    have hpos : 0 < x i * v j / (v i * x j) :=
      div_pos (mul_pos (hx i) (hv j)) (mul_pos (hv i) (hx j))
    refine Real.log_le_log hpos ?_
    rw [div_le_iff₀ (mul_pos (hv i) (hx j))]
    calc x i * v j ≤ r * x j * v i := hle i j
      _ = r * (v i * x j) := by ring
  · rintro ⟨hx, hd⟩
    refine ⟨hx, fun i j ↦ ?_⟩
    have hlog := (TauCeti.log_le_hilbertProjectiveDist x v i j).trans hd
    have hpos : 0 < x i * v j / (v i * x j) :=
      div_pos (mul_pos (hx i) (hv j)) (mul_pos (hv i) (hx j))
    have hle : x i * v j / (v i * x j) ≤ r := by
      have := Real.exp_le_exp.mpr hlog
      rwa [Real.exp_log hpos, Real.exp_log (lt_of_lt_of_le zero_lt_one hr)] at this
    rw [div_le_iff₀ (mul_pos (hv i) (hx j))] at hle
    linarith

/-- Monotonicity of `B_r(v)` in the radius `r` when `v` is nonnegative. -/
theorem coneB_mono {ι : Type*} {r₁ r₂ : WithTop ℝ} (hr : r₁ ≤ r₂) {v : ι → ℝ}
    (hv : VecNonneg v) :
    coneB r₁ v ⊆ coneB r₂ v := by
  cases r₁ with
  | top =>
    cases r₂ with
    | top => exact Set.Subset.rfl
    | coe _ => exact absurd hr (by simp)
  | coe a =>
    cases r₂ with
    | top => intro x hx; exact hx.1
    | coe b =>
      have hab : a ≤ b := WithTop.coe_le_coe.mp hr
      intro x hx
      refine ⟨hx.1, fun i j ↦ (hx.2 i j).trans ?_⟩
      have hnonneg : 0 ≤ x j * v i := mul_nonneg (le_of_lt (hx.1 j)) (hv i)
      calc a * x j * v i = a * (x j * v i) := by ring
        _ ≤ b * (x j * v i) := mul_le_mul_of_nonneg_right hab hnonneg
        _ = b * x j * v i := by ring

/-- The transformed cone `C_r(v) = T⁻¹ B_r(v)` (`main.tex:296`), parameterized by the inverse
matrix `Tinv = T⁻¹`. -/
def coneC {ι : Type*} [Fintype ι] (Tinv : Matrix ι ι ℝ) (r : WithTop ℝ) (v : ι → ℝ) :
    Set (ι → ℝ) :=
  (fun y ↦ Tinv *ᵥ y) '' coneB r v

theorem mem_coneC_iff {ι : Type*} [Fintype ι] {Tinv : Matrix ι ι ℝ} {r : WithTop ℝ}
    {v x : ι → ℝ} :
    x ∈ coneC Tinv r v ↔ ∃ y ∈ coneB r v, Tinv *ᵥ y = x := Iff.rfl

theorem mem_coneC_iff_mulVec_mem_coneB {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T Tinv : Matrix ι ι ℝ} (hLT : Tinv * T = 1) (hRT : T * Tinv = 1)
    {r : WithTop ℝ} {v x : ι → ℝ} :
    x ∈ coneC Tinv r v ↔ T *ᵥ x ∈ coneB r v := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Matrix.mulVec_mulVec, hRT, Matrix.one_mulVec]
    exact hy
  · intro hx
    refine ⟨T *ᵥ x, hx, ?_⟩
    dsimp only
    rw [Matrix.mulVec_mulVec, hLT, Matrix.one_mulVec]

/-! ### 5. Finite Generators of `B_r(v)` (`main.tex:291-294, 310`) -/

/-- Index type for the `2^d - 2` proper nonempty subsets of `Fin d` generating `B_r(v)`
(`main.tex:291-294`). -/
abbrev coneBGenIndex (d : ℕ) : Type :=
  {S : Finset (Fin d) // S.Nonempty ∧ S ≠ Finset.univ}

/-- The `2^d - 2` generating rays of `B_r(v)`, choosing coordinate `i` to be `r * v i` for
`i ∈ S` and `v i` for `i ∉ S` (`main.tex:291-294`). -/
def coneBGen {d : ℕ} (r : ℝ) (v : Fin d → ℝ) (S : coneBGenIndex d) : Fin d → ℝ :=
  fun i ↦ if i ∈ S.1 then r * v i else v i

theorem coneBGen_apply {d : ℕ} (r : ℝ) (v : Fin d → ℝ) (S : coneBGenIndex d) (i : Fin d) :
    coneBGen r v S i = if i ∈ S.1 then r * v i else v i := by rfl

/-- The number of generators of `B_r(v)` is `2^d - 2` for `d ≥ 1` (`main.tex:292`). -/
theorem card_coneBGenIndex {d : ℕ} (hd : 1 ≤ d) :
    Fintype.card (coneBGenIndex d) = 2 ^ d - 2 := by
  classical
  have hne : (∅ : Finset (Fin d)) ≠ Finset.univ := by
    intro h
    have hmem : (⟨0, hd⟩ : Fin d) ∈ (∅ : Finset (Fin d)) := h ▸ Finset.mem_univ _
    exact Finset.notMem_empty _ hmem
  have hcard : Fintype.card (coneBGenIndex d) =
      (Finset.univ.filter fun S : Finset (Fin d) ↦ S.Nonempty ∧ S ≠ Finset.univ).card := by
    simp [Fintype.card_subtype]
  rw [hcard]
  have hfilt : (Finset.univ.filter fun S : Finset (Fin d) ↦ S.Nonempty ∧ S ≠ Finset.univ) =
      (Finset.univ : Finset (Finset (Fin d))) \ {∅, Finset.univ} := by
    ext S
    simp [Finset.nonempty_iff_ne_empty]
  rw [hfilt, Finset.card_sdiff]
  have hsub : ({∅, Finset.univ} : Finset (Finset (Fin d))) ⊆ Finset.univ :=
    Finset.subset_univ _
  rw [Finset.inter_eq_left.mpr hsub, Finset.card_pair hne, Finset.card_univ,
    Fintype.card_finset, Fintype.card_fin]

/-- Every generator `coneBGen r v S` lies in `B_r(v)` when `1 ≤ r` and `v > 0`. -/
theorem coneBGen_mem_coneB {d : ℕ} {r : ℝ} (hr : 1 ≤ r) {v : Fin d → ℝ} (hv : VecPos v)
    (S : coneBGenIndex d) :
    coneBGen r v S ∈ coneB (r : WithTop ℝ) v := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
  · simp only [coneBGen]
    split_ifs
    · exact mul_pos hr_pos (hv i)
    · exact hv i
  · simp only [coneBGen]
    have hvivj : 0 ≤ v i * v j := mul_nonneg (le_of_lt (hv i)) (le_of_lt (hv j))
    split_ifs
    · calc r * v i * v j = r * (v i * v j) := by ring
        _ ≤ r * (r * (v i * v j)) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hvivj hr) (le_of_lt hr_pos)
        _ = r * (r * v j) * v i := by ring
    · nlinarith
    · calc v i * v j ≤ r * (v i * v j) := le_mul_of_one_le_left hvivj hr
        _ ≤ r * (r * (v i * v j)) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hvivj hr) (le_of_lt hr_pos)
        _ = r * (r * v j) * v i := by ring
    · calc v i * v j ≤ r * (v i * v j) := le_mul_of_one_le_left hvivj hr
        _ = r * v j * v i := by ring

/-- Exact finite-generator characterization of `B_r(v)` for `d ≥ 2` and `r > 1`: a vector lies in
`B_r(v)` if and only if it is a nonzero nonnegative linear combination of the `2^d - 2` generators
`coneBGen r v S` (`main.tex:291-294`). -/
theorem mem_coneB_iff_posComb_generators {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr : 1 < r)
    {v x : Fin d → ℝ} (hv : VecPos v) :
    x ∈ coneB (r : WithTop ℝ) v ↔
      ∃ c : coneBGenIndex d → ℝ,
        (∀ S, 0 ≤ c S) ∧ (∃ S, 0 < c S) ∧ x = ∑ S : coneBGenIndex d, c S • coneBGen r v S := by
  classical
  have hr_pos : 0 < r := lt_trans zero_lt_one hr
  have hr1_pos : 0 < r - 1 := sub_pos.mpr hr
  have hrp_pos : 0 < r + 1 := by linarith
  constructor
  · rintro ⟨hx, hle⟩
    -- Normalize coordinates by `v` and sort them in nondecreasing order.
    let y : Fin d → ℝ := fun i ↦ x i / v i
    let σ : Equiv.Perm (Fin d) := Tuple.sort y
    let z : Fin d → ℝ := y ∘ σ
    have hz_mono : Monotone z := Tuple.monotone_sort y
    have hd0 : 0 < d := by omega
    have hdm1 : d - 1 < d := by omega
    -- Proper nonempty subsets `S_k = {i | k < (σ.symm i).1}` for `k < d - 1`.
    let Sstep : Fin (d - 1) → coneBGenIndex d := fun k ↦
      ⟨Finset.univ.filter fun i : Fin d ↦ k.1 < (σ.symm i).1,
        ⟨σ ⟨d - 1, hdm1⟩, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
          exact k.2⟩,
        by
          intro huniv
          have hmem : σ ⟨0, hd0⟩ ∈ Finset.univ.filter fun i : Fin d ↦ k.1 < (σ.symm i).1 := by
            rw [huniv]; exact Finset.mem_univ _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
            at hmem
          exact Nat.not_lt_zero k.1 hmem⟩
    -- Complementary singleton pair `{0}` and `univ \ {0}` expressing the all-ones vector.
    let Sbase : coneBGenIndex d :=
      ⟨{⟨0, hd0⟩}, Finset.singleton_nonempty _, by
        intro huniv
        have hmem : (⟨1, hd⟩ : Fin d) ∈ ({⟨0, hd0⟩} : Finset (Fin d)) := by
          rw [huniv]; exact Finset.mem_univ _
        rw [Finset.mem_singleton] at hmem
        have hval := congrArg Fin.val hmem
        exact Nat.one_ne_zero hval⟩
    let Scomp : coneBGenIndex d :=
      ⟨Finset.univ.erase ⟨0, hd0⟩,
        ⟨⟨1, hd⟩, Finset.mem_erase.mpr ⟨by intro h; exact Nat.one_ne_zero (congrArg Fin.val h),
          Finset.mem_univ _⟩⟩,
        by
          intro huniv
          have hmem : (⟨0, hd0⟩ : Fin d) ∈ Finset.univ.erase (⟨0, hd0⟩ : Fin d) := by
            rw [huniv]; exact Finset.mem_univ _
          exact (Finset.mem_erase.mp hmem).1 rfl⟩
    let z0 : ℝ := z ⟨0, hd0⟩
    let zMax : ℝ := z ⟨d - 1, hdm1⟩
    have hzMax_le : zMax ≤ r * z0 := by
      have h1 := hle (σ ⟨d - 1, hdm1⟩) (σ ⟨0, hd0⟩)
      have hv0 : 0 < v (σ ⟨0, hd0⟩) := hv _
      have hvd : 0 < v (σ ⟨d - 1, hdm1⟩) := hv _
      change x (σ ⟨d - 1, hdm1⟩) / v (σ ⟨d - 1, hdm1⟩) ≤
        r * (x (σ ⟨0, hd0⟩) / v (σ ⟨0, hd0⟩))
      rw [div_le_iff₀ hvd]
      have : r * (x (σ ⟨0, hd0⟩) / v (σ ⟨0, hd0⟩)) * v (σ ⟨d - 1, hdm1⟩) =
          (r * x (σ ⟨0, hd0⟩) * v (σ ⟨d - 1, hdm1⟩)) / v (σ ⟨0, hd0⟩) := by ring
      rw [this, le_div_iff₀ hv0]
      exact h1
    let c0 : ℝ := (r * z0 - zMax) / ((r - 1) * (r + 1))
    have hc0_nonneg : 0 ≤ c0 :=
      div_nonneg (sub_nonneg.mpr hzMax_le) (mul_nonneg (le_of_lt hr1_pos) (le_of_lt hrp_pos))
    let wStep : Fin (d - 1) → ℝ := fun k ↦
      (z ⟨k.1 + 1, by omega⟩ - z ⟨k.1, by omega⟩) / (r - 1)
    have hwStep_nonneg : ∀ k : Fin (d - 1), 0 ≤ wStep k := fun k ↦
      div_nonneg (sub_nonneg.mpr (hz_mono (show (⟨k.1, by omega⟩ : Fin d) ≤ ⟨k.1 + 1, by omega⟩
        by exact Nat.le_succ k.1))) (le_of_lt hr1_pos)
    let c : coneBGenIndex d → ℝ := fun S ↦
      (if S = Sbase then c0 else 0) +
      (if S = Scomp then c0 else 0) +
      ∑ k : Fin (d - 1), if Sstep k = S then wStep k else 0
    have hc_nonneg : ∀ S, 0 ≤ c S := fun S ↦ by
      refine add_nonneg (add_nonneg ?_ ?_) (Finset.sum_nonneg fun k _ ↦ ?_)
      · split_ifs <;> [exact hc0_nonneg; exact le_rfl]
      · split_ifs <;> [exact hc0_nonneg; exact le_rfl]
      · split_ifs <;> [exact hwStep_nonneg k; exact le_rfl]
    -- Show `x = ∑ S, c S • coneBGen r v S`.
    have hx_eq : x = ∑ S : coneBGenIndex d, c S • coneBGen r v S := by
      ext i
      rw [Finset.sum_apply]
      have hsum_eval : ∑ S : coneBGenIndex d, (c S • coneBGen r v S) i =
          c0 * (coneBGen r v Sbase i + coneBGen r v Scomp i) +
            ∑ k : Fin (d - 1), wStep k * coneBGen r v (Sstep k) i := by
        have h1 : ∀ S : coneBGenIndex d, (c S • coneBGen r v S) i =
            (if S = Sbase then c0 * coneBGen r v S i else 0) +
            (if S = Scomp then c0 * coneBGen r v S i else 0) +
            ∑ k : Fin (d - 1), if Sstep k = S then wStep k * coneBGen r v S i else 0 := by
          intro S
          simp only [c, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_mul]
          congr 1
          · congr 1 <;> split_ifs <;> ring
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            split_ifs <;> ring
        simp_rw [h1, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [Finset.sum_comm]
        have h2 : ∑ k : Fin (d - 1), ∑ S : coneBGenIndex d,
              (if Sstep k = S then wStep k * coneBGen r v S i else 0) =
            ∑ k : Fin (d - 1), wStep k * coneBGen r v (Sstep k) i := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_ite_eq]
          simp only [Finset.mem_univ, ↓reduceIte]
        rw [h2]
        ring
      rw [hsum_eval]
      -- Base pair sums to `(r + 1) * v i`.
      have hbase : coneBGen r v Sbase i + coneBGen r v Scomp i = (r + 1) * v i := by
        simp only [coneBGen, Sbase, Scomp, Finset.mem_singleton, Finset.mem_erase,
          Finset.mem_univ, and_true]
        by_cases hi0 : i = ⟨0, hd0⟩
        · simp [hi0]; ring
        · simp [hi0]; ring
      -- Telescoping sum for `y i`.
      have htele_step : ∀ k : Fin (d - 1),
          wStep k * coneBGen r v (Sstep k) i =
            ((z ⟨k.1 + 1, by omega⟩ - z ⟨k.1, by omega⟩) *
              (if k.1 < (σ.symm i).1 then (1 : ℝ) else 0) +
             (z ⟨k.1 + 1, by omega⟩ - z ⟨k.1, by omega⟩) / (r - 1)) * v i := by
        intro k
        simp only [coneBGen, Sstep, Finset.mem_filter, Finset.mem_univ, true_and, wStep]
        split_ifs
        · field_simp [ne_of_gt hr1_pos]
          ring
        · field_simp [ne_of_gt hr1_pos]
          ring
      simp_rw [htele_step, ← Finset.sum_mul, Finset.sum_add_distrib]
      have hfin2 : ∀ m : ℕ, (hm : m < d) →
          ∑ k ∈ Finset.range m,
            (if h : k + 1 < d then z ⟨k + 1, h⟩ - z ⟨k, by omega⟩ else 0) =
          z ⟨m, hm⟩ - z ⟨0, hd0⟩ := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          rw [Finset.sum_range_succ, ih (by omega)]
          simp only [hm, ↓reduceDIte]
          ring
      have hsum_all : ∑ k : Fin (d - 1), (z ⟨k.1 + 1, by omega⟩ - z ⟨k.1, by omega⟩) =
          zMax - z0 := by
        have hconv : ∑ k : Fin (d - 1), (z ⟨k.1 + 1, by omega⟩ - z ⟨k.1, by omega⟩) =
            ∑ k ∈ Finset.range (d - 1),
              (if h : k + 1 < d then z ⟨k + 1, h⟩ - z ⟨k, by omega⟩ else 0) := by
          rw [← Fin.sum_univ_eq_sum_range
            (fun k ↦ if h : k + 1 < d then z ⟨k + 1, h⟩ - z ⟨k, by omega⟩ else 0) (d - 1)]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hk : k.1 + 1 < d := by omega
          simp [hk]
        rw [hconv, hfin2 (d - 1) hdm1]
      have hsum_part : ∑ k : Fin (d - 1),
            (z ⟨k.1 + 1, by omega⟩ - z ⟨k.1, by omega⟩) *
              (if k.1 < (σ.symm i).1 then (1 : ℝ) else 0) =
          y i - z0 := by
        set p := (σ.symm i).1
        have hp : p < d := (σ.symm i).2
        have hconv : ∑ k : Fin (d - 1),
              (z ⟨k.1 + 1, by omega⟩ - z ⟨k.1, by omega⟩) *
                (if k.1 < p then (1 : ℝ) else 0) =
            ∑ k ∈ Finset.range p,
              (if h : k + 1 < d then z ⟨k + 1, h⟩ - z ⟨k, by omega⟩ else 0) := by
          have hrange : ∑ k : Fin (d - 1),
                (z ⟨k.1 + 1, by omega⟩ - z ⟨k.1, by omega⟩) *
                  (if k.1 < p then (1 : ℝ) else 0) =
              ∑ k ∈ Finset.range (d - 1),
                (if k < p then (if h : k + 1 < d then z ⟨k + 1, h⟩ - z ⟨k, by omega⟩ else 0)
                  else 0) := by
            rw [← Fin.sum_univ_eq_sum_range _ (d - 1)]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hk : k.1 + 1 < d := by omega
            split_ifs <;> simp
          rw [hrange, ← Finset.sum_filter]
          have hfilt : (Finset.range (d - 1)).filter (· < p) = Finset.range p := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_range]
            omega
          rw [hfilt]
        rw [hconv, hfin2 p hp]
        have hzp : z ⟨p, hp⟩ = y i := by
          change y (σ ⟨(σ.symm i).1, hp⟩) = y i
          simp [Fin.eta]
        rw [hzp]
      rw [hbase, hsum_part, ← Finset.sum_div, hsum_all]
      have hcancel : c0 * ((r + 1) * v i) + (y i - z0 + (zMax - z0) / (r - 1)) * v i =
          y i * v i := by
        simp only [c0]
        field_simp [ne_of_gt hr1_pos, ne_of_gt hrp_pos]
        ring
      rw [hcancel]
      exact (div_mul_cancel₀ (x i) (ne_of_gt (hv i))).symm
    -- At least one coefficient is strictly positive because `x ≠ 0`.
    have hc_pos : ∃ S, 0 < c S := by
      by_contra hnot
      push Not at hnot
      have hczero : ∀ S, c S = 0 := fun S ↦ le_antisymm (hnot S) (hc_nonneg S)
      have hx0 : x = 0 := by
        rw [hx_eq]
        simp [hczero]
      have : 0 < x ⟨0, hd0⟩ := hx ⟨0, hd0⟩
      rw [hx0, Pi.zero_apply] at this
      exact lt_irrefl 0 this
    exact ⟨c, hc_nonneg, hc_pos, hx_eq⟩
  · rintro ⟨c, hc_nn, ⟨S₀, hS₀⟩, rfl⟩
    have hgen_mem : ∀ S : coneBGenIndex d, coneBGen r v S ∈ coneB (r : WithTop ℝ) v :=
      coneBGen_mem_coneB (le_of_lt hr) hv
    refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
    · rw [Finset.sum_apply]
      refine Finset.sum_pos' (fun S _ ↦ ?_) ⟨S₀, Finset.mem_univ S₀, ?_⟩
      · exact mul_nonneg (hc_nn S) (le_of_lt ((hgen_mem S).1 i))
      · exact mul_pos hS₀ ((hgen_mem S₀).1 i)
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun S _ ↦ ?_
      have hS := (hgen_mem S).2 i j
      have hmul := mul_le_mul_of_nonneg_left hS (hc_nn S)
      linarith

/-- For `d ≥ 2` and finite `r > 1`, a linear map `M` maps `B_r(v)` into `B_r(v)` if and only if
it maps each of the `2^d - 2` generators of `B_r(v)` into `B_r(v)` (`main.tex:310, 392-393`). -/
theorem mapsTo_coneB_iff_generators {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr : 1 < r)
    {v : Fin d → ℝ} (hv : VecPos v) (M : Matrix (Fin d) (Fin d) ℝ) :
    (∀ x ∈ coneB (r : WithTop ℝ) v, M *ᵥ x ∈ coneB (r : WithTop ℝ) v) ↔
      ∀ S : coneBGenIndex d, M *ᵥ coneBGen r v S ∈ coneB (r : WithTop ℝ) v := by
  constructor
  · intro h S
    exact h _ (coneBGen_mem_coneB (le_of_lt hr) hv S)
  · intro hgen x hx
    obtain ⟨c, hc_nn, ⟨S₀, hS₀⟩, rfl⟩ :=
      (mem_coneB_iff_posComb_generators hd hr hv).mp hx
    have hlin : M *ᵥ (∑ S : coneBGenIndex d, c S • coneBGen r v S) =
        ∑ S : coneBGenIndex d, c S • (M *ᵥ coneBGen r v S) := by
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun S _ ↦ Matrix.mulVec_smul M (c S) _
    rw [hlin]
    refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
    · rw [Finset.sum_apply]
      refine Finset.sum_pos' (fun S _ ↦ ?_) ⟨S₀, Finset.mem_univ S₀, ?_⟩
      · exact mul_nonneg (hc_nn S) (le_of_lt ((hgen S).1 i))
      · exact mul_pos hS₀ ((hgen S₀).1 i)
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun S _ ↦ ?_
      have hmul := mul_le_mul_of_nonneg_left ((hgen S).2 i j) (hc_nn S)
      linarith

/-- For `d ≥ 2` and finite `r > 1`, `C_r(v) = T⁻¹ B_r(v) ⊆ ℝ_{>0}^d` if and only if
`T⁻¹ g > 0` for all `2^d - 2` generators `g` of `B_r(v)` (`main.tex:388`). -/
theorem coneC_subset_vecPos_iff_generators {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr : 1 < r)
    {v : Fin d → ℝ} (hv : VecPos v) (Tinv : Matrix (Fin d) (Fin d) ℝ) :
    coneC Tinv (r : WithTop ℝ) v ⊆ {x | VecPos x} ↔
      ∀ S : coneBGenIndex d, VecPos (Tinv *ᵥ coneBGen r v S) := by
  constructor
  · intro h S
    exact h ⟨coneBGen r v S, coneBGen_mem_coneB (le_of_lt hr) hv S, rfl⟩
  · rintro hgen _ ⟨y, hy, rfl⟩
    obtain ⟨c, hc_nn, ⟨S₀, hS₀⟩, rfl⟩ :=
      (mem_coneB_iff_posComb_generators hd hr hv).mp hy
    have hlin : Tinv *ᵥ (∑ S : coneBGenIndex d, c S • coneBGen r v S) =
        ∑ S : coneBGenIndex d, c S • (Tinv *ᵥ coneBGen r v S) := by
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun S _ ↦ Matrix.mulVec_smul Tinv (c S) _
    change VecPos (Tinv *ᵥ (∑ S : coneBGenIndex d, c S • coneBGen r v S))
    rw [hlin]
    intro i
    rw [Finset.sum_apply]
    refine Finset.sum_pos' (fun S _ ↦ ?_) ⟨S₀, Finset.mem_univ S₀, ?_⟩
    · exact mul_nonneg (hc_nn S) (le_of_lt (hgen S i))
    · exact mul_pos hS₀ (hgen S₀ i)

/-! ### 6. Positivity Certificates and Verification Soundness (`main.tex:284-308`) -/

/-- Cast a rational matrix to a real matrix. -/
def castMat {ι κ : Type*} (M : Matrix ι κ ℚ) : Matrix ι κ ℝ :=
  M.map ((↑) : ℚ → ℝ)

/-- Cast an extended rational radius `r : WithTop ℚ` (allowing `r = ⊤` for `r = ∞`) to
`WithTop ℝ`. -/
def castRadius (r : WithTop ℚ) : WithTop ℝ :=
  r.map ((↑) : ℚ → ℝ)

theorem castRadius_coe (q : ℚ) : castRadius (q : WithTop ℚ) = ((q : ℝ) : WithTop ℝ) := by rfl

theorem castRadius_top : castRadius ⊤ = ⊤ := by rfl

theorem castMat_apply {ι κ : Type*} (M : Matrix ι κ ℚ) (i : ι) (j : κ) :
    castMat M i j = (M i j : ℝ) := (rfl)

theorem castMat_det {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℚ) :
    (castMat M).det = (M.det : ℝ) := by
  simpa [castMat] using (RingHom.map_det (Rat.castHom ℝ) M).symm

theorem castMat_mul {ι κ μ : Type*} [Fintype κ] (A : Matrix ι κ ℚ) (B : Matrix κ μ ℚ) :
    castMat (A * B) = castMat A * castMat B := by
  ext i j
  simp only [castMat, Matrix.map_apply, Matrix.mul_apply, Rat.cast_sum, Rat.cast_mul]

theorem castMat_one {ι : Type*} [DecidableEq ι] :
    castMat (1 : Matrix ι ι ℚ) = (1 : Matrix ι ι ℝ) := by
  ext i j
  by_cases h : i = j <;> simp [castMat, Matrix.one_apply, h]

theorem castRadius_one_lt {r : WithTop ℚ} (hr : (1 : WithTop ℚ) < r) :
    (1 : WithTop ℝ) < castRadius r := by
  cases r with
  | top => simp [castRadius]
  | coe q =>
    simp only [castRadius, WithTop.map_coe]
    have hq : (1 : ℚ) < q := WithTop.coe_lt_coe.mp hr
    exact WithTop.coe_lt_coe.mpr (by exact_mod_cast hq)

/-- A positivity certificate `(T, r, N, m)` (`main.tex:284`), consisting of an invertible rational
matrix `T ∈ GL_d(ℚ)`, a rational radius `r > 1` or `r = ∞`, a threshold `N ∈ ℕ`, and a step size
`m ∈ ℕ_{>0}`. -/
@[ext]
structure PositivityCertificate (d : ℕ) where
  /-- Invertible rational change-of-basis matrix `T ∈ GL_d(ℚ)`. -/
  T : GL (Fin d) ℚ
  /-- Cone radius `r > 1` in `ℚ ∪ {∞}`. -/
  r : WithTop ℚ
  /-- Strict radius condition `r > 1`. -/
  hr : (1 : WithTop ℚ) < r
  /-- Threshold index `N ∈ ℕ` beyond which vectors remain inside `C_r(v)`. -/
  N : ℕ
  /-- Induction step period `m ∈ ℕ_{>0}`. -/
  m : ℕ
  /-- Positivity of the step size `m > 0`. -/
  hm : 0 < m

/-- The real change-of-basis matrix `T` associated to a certificate. -/
def PositivityCertificate.matReal {d : ℕ} (cert : PositivityCertificate d) :
    Matrix (Fin d) (Fin d) ℝ :=
  castMat (cert.T : Matrix (Fin d) (Fin d) ℚ)

/-- The real inverse matrix `T⁻¹` associated to a certificate. -/
def PositivityCertificate.invMatReal {d : ℕ} (cert : PositivityCertificate d) :
    Matrix (Fin d) (Fin d) ℝ :=
  castMat ((cert.T⁻¹ : GL (Fin d) ℚ) : Matrix (Fin d) (Fin d) ℚ)

/-- The real cone radius `r ∈ ℝ ∪ {∞}` associated to a certificate. -/
def PositivityCertificate.radiusReal {d : ℕ} (cert : PositivityCertificate d) : WithTop ℝ :=
  castRadius cert.r

theorem PositivityCertificate.matReal_eq_castMat {d : ℕ} (cert : PositivityCertificate d) :
    cert.matReal = castMat cert.T.val := by rfl

theorem PositivityCertificate.invMatReal_eq_castMat {d : ℕ} (cert : PositivityCertificate d) :
    cert.invMatReal = castMat (cert.T⁻¹ : GL (Fin d) ℚ).val := by rfl

theorem PositivityCertificate.radiusReal_eq_castRadius {d : ℕ} (cert : PositivityCertificate d) :
    cert.radiusReal = castRadius cert.r := by rfl

theorem PositivityCertificate.invMatReal_mul_matReal {d : ℕ} (cert : PositivityCertificate d) :
    cert.invMatReal * cert.matReal = 1 := by
  rw [PositivityCertificate.invMatReal, PositivityCertificate.matReal, ← castMat_mul]
  have h : ((cert.T⁻¹ : GL (Fin d) ℚ) : Matrix (Fin d) (Fin d) ℚ) *
      (cert.T : Matrix (Fin d) (Fin d) ℚ) = 1 := Units.inv_mul cert.T
  rw [h, castMat_one]

theorem PositivityCertificate.matReal_mul_invMatReal {d : ℕ} (cert : PositivityCertificate d) :
    cert.matReal * cert.invMatReal = 1 := by
  rw [PositivityCertificate.invMatReal, PositivityCertificate.matReal, ← castMat_mul]
  have h : (cert.T : Matrix (Fin d) (Fin d) ℚ) *
      ((cert.T⁻¹ : GL (Fin d) ℚ) : Matrix (Fin d) (Fin d) ℚ) = 1 := Units.mul_inv cert.T
  rw [h, castMat_one]

/-- Verification predicate for a positivity certificate `(T, r, N, m)` (`main.tex:299-308`):
1. **Sanity checks**: `λ > 0`, `e > 0` with `A_lim e = λ e`, `v = T e > 0`, and
   `C_r(v) = T⁻¹ B_r(v) ⊆ ℝ_{>0}^d`.
2. **Initialization**: `U_n ≥ 0` for all `n ≤ N`, and `U_{N+j} ∈ C_r(v)` for `0 ≤ j < m`.
3. **Induction step**: `A(n+m-1) ⋯ A(n)(C_r(v)) ⊆ C_r(v)` for all `n ≥ N`. -/
structure IsValidCertificate {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (A_lim : Matrix (Fin d) (Fin d) ℝ) (U₀ : Fin d → ℝ)
    (lam : ℝ) (e : Fin d → ℝ) (cert : PositivityCertificate d) : Prop where
  /-- Dominant eigenvalue is positive (`λ > 0`). -/
  lam_pos : 0 < lam
  /-- `e` is an eigenvector of `A_lim` for `λ`. -/
  eigvec : A_lim *ᵥ e = lam • e
  /-- `e` is coordinatewise positive (`e > 0`). -/
  e_pos : VecPos e
  /-- `v = T e` is coordinatewise positive (`v > 0`). -/
  v_pos : VecPos (cert.matReal *ᵥ e)
  /-- `C_r(v) = T⁻¹ B_r(v) ⊆ ℝ_{>0}^d`. -/
  coneC_pos : coneC cert.invMatReal cert.radiusReal (cert.matReal *ᵥ e) ⊆ {x | VecPos x}
  /-- Initial terms `U_0, ..., U_N` are nonnegative. -/
  init_nonneg : ∀ n ≤ cert.N, VecNonneg (matRecSeq A U₀ n)
  /-- `U_N, ..., U_{N+m-1}` lie inside `C_r(v)`. -/
  init_mem_coneC : ∀ j < cert.m,
    matRecSeq A U₀ (cert.N + j) ∈ coneC cert.invMatReal cert.radiusReal (cert.matReal *ᵥ e)
  /-- Induction step: the `m`-step product maps `C_r(v)` into itself for all `n ≥ N`. -/
  step_mapsTo : ∀ n ≥ cert.N, ∀ x ∈ coneC cert.invMatReal cert.radiusReal (cert.matReal *ᵥ e),
    matStepProd A n cert.m *ᵥ x ∈ coneC cert.invMatReal cert.radiusReal (cert.matReal *ᵥ e)

/-- **Certificate soundness** (`main.tex:304, 308`): a valid positivity certificate `(T, r, N, m)`
proves by induction that `U_n ∈ C_r(v) ⊆ ℝ_{>0}^d` for all `n ≥ N`. -/
theorem IsValidCertificate.mem_coneC_of_ge {d : ℕ} {A : ℕ → Matrix (Fin d) (Fin d) ℝ}
    {A_lim : Matrix (Fin d) (Fin d) ℝ} {U₀ : Fin d → ℝ} {lam : ℝ} {e : Fin d → ℝ}
    {cert : PositivityCertificate d} (hcert : IsValidCertificate A A_lim U₀ lam e cert)
    {n : ℕ} (hn : cert.N ≤ n) :
    matRecSeq A U₀ n ∈ coneC cert.invMatReal cert.radiusReal (cert.matReal *ᵥ e) := by
  have hstep : ∀ (j : ℕ), j < cert.m → ∀ q : ℕ,
      matRecSeq A U₀ (cert.N + j + q * cert.m) ∈
        coneC cert.invMatReal cert.radiusReal (cert.matReal *ᵥ e) := by
    intro j hj q
    induction q with
    | zero =>
      simpa using hcert.init_mem_coneC j hj
    | succ q ih =>
      have heq : cert.N + j + (q + 1) * cert.m = (cert.N + j + q * cert.m) + cert.m := by
        ring
      rw [heq, matRecSeq_add_eq_matStepProd_mulVec]
      exact hcert.step_mapsTo (cert.N + j + q * cert.m) (by omega) _ ih
  set k := n - cert.N
  have hk : n = cert.N + (k % cert.m) + (k / cert.m) * cert.m := by
    have hdiv := Nat.div_add_mod k cert.m
    have hmul : (k / cert.m) * cert.m = cert.m * (k / cert.m) := Nat.mul_comm _ _
    omega
  rw [hk]
  exact hstep (k % cert.m) (Nat.mod_lt k cert.hm) (k / cert.m)

/-- **Certificate soundness for tail positivity**: `U_n > 0` for all `n ≥ N`. -/
theorem IsValidCertificate.vecPos_of_ge {d : ℕ} {A : ℕ → Matrix (Fin d) (Fin d) ℝ}
    {A_lim : Matrix (Fin d) (Fin d) ℝ} {U₀ : Fin d → ℝ} {lam : ℝ} {e : Fin d → ℝ}
    {cert : PositivityCertificate d} (hcert : IsValidCertificate A A_lim U₀ lam e cert)
    {n : ℕ} (hn : cert.N ≤ n) :
    VecPos (matRecSeq A U₀ n) :=
  hcert.coneC_pos (hcert.mem_coneC_of_ge hn)

/-- **Certificate soundness for full positivity** (`main.tex:304, 308`): a valid positivity
certificate proves `U_n ≥ 0` for all `n ∈ ℕ`. -/
theorem IsValidCertificate.vecNonneg_matRecSeq {d : ℕ} {A : ℕ → Matrix (Fin d) (Fin d) ℝ}
    {A_lim : Matrix (Fin d) (Fin d) ℝ} {U₀ : Fin d → ℝ} {lam : ℝ} {e : Fin d → ℝ}
    {cert : PositivityCertificate d} (hcert : IsValidCertificate A A_lim U₀ lam e cert)
    (n : ℕ) :
    VecNonneg (matRecSeq A U₀ n) := by
  by_cases hn : n ≤ cert.N
  · exact hcert.init_nonneg n hn
  · exact (hcert.vecPos_of_ge (Nat.le_of_not_le hn)).vecNonneg

end Papers.arxiv_2306_05930

