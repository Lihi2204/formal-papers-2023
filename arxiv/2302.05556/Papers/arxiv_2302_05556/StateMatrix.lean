module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takayuki Ishizaki, Taichi Ichimura,
   Takahiro Kawaguchi, Yuichiro Yano, Yuko Hanado, "Higher-Order Allan Variance for Atomic
   Clocks of Arbitrary Order: Mathematical Foundation", arXiv:2302.05556 (v1),
   https://arxiv.org/abs/2302.05556, DOI: https://doi.org/10.1088/1681-7575/ad02fe. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2302_05556.Coefficients

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Atomic Clock State-Space Matrices, Matrix Exponentials, and Iterated Integrals

State-space matrix algebra, nilpotent drift matrix exponentials, Cayley-Hamilton annihilation,
discrete-time noise covariance integrals, and Cauchy's repeated integration formula for arbitrary
order atomic clock models (`arXiv:2302.05556v1`,
`manuscript4.0.tex`, Sections II–IV).

## Main declarations

- **Continuous-time state-space matrices**:
  - `Papers.«arxiv-2302.05556».clockDriftMatrix`,
    `Papers.«arxiv-2302.05556».clockDriftMatrix_def`,
    `Papers.«arxiv-2302.05556».clockDriftMatrix_apply`,
    `Papers.«arxiv-2302.05556».clockDriftMatrix_pow_apply`,
    `Papers.«arxiv-2302.05556».clockDriftMatrix_pow_eq_zero_of_le`.
  - `Papers.«arxiv-2302.05556».clockOutputMatrix`,
    `Papers.«arxiv-2302.05556».clockOutputMatrix_def`,
    `Papers.«arxiv-2302.05556».clockOutputMatrix_apply`,
    `Papers.«arxiv-2302.05556».clockOutputMatrix_mulVec_zero`,
    `Papers.«arxiv-2302.05556».clockOutputMatrix_mul_clockDriftMatrix_pow_apply`.
  - `Papers.«arxiv-2302.05556».clockNoiseCov`, `Papers.«arxiv-2302.05556».clockNoiseCov_def`,
    `Papers.«arxiv-2302.05556».clockNoiseCov_apply`,
    `Papers.«arxiv-2302.05556».clockNoiseCov_apply_same`,
    `Papers.«arxiv-2302.05556».clockNoiseCov_apply_of_ne`,
    `Papers.«arxiv-2302.05556».isSymm_clockNoiseCov`.
- **Discrete-time transition matrix and Vandermonde/binomial bridges**:
  - `Papers.«arxiv-2302.05556».clockTransitionMatrix`,
    `Papers.«arxiv-2302.05556».clockTransitionMatrix_def`,
    `Papers.«arxiv-2302.05556».clockTransitionMatrix_eq_sum`,
    `Papers.«arxiv-2302.05556».clockTransitionMatrix_apply`,
    `Papers.«arxiv-2302.05556».clockTransitionMatrix_apply_self`,
    `Papers.«arxiv-2302.05556».clockTransitionMatrix_apply_of_lt`,
    `Papers.«arxiv-2302.05556».clockTransitionMatrix_zero`,
    `Papers.«arxiv-2302.05556».clockTransitionMatrix_add`,
    `Papers.«arxiv-2302.05556».clockTransitionMatrix_pow`,
    `Papers.«arxiv-2302.05556».clockTransitionMatrix_pow_eq`,
    `Papers.«arxiv-2302.05556».clockOutputMatrix_mul_clockTransitionMatrix_pow_apply`.
  - `Papers.«arxiv-2302.05556».blockTriangular_clockTransitionMatrix`,
    `Papers.«arxiv-2302.05556».charpoly_clockTransitionMatrix`,
    `Papers.«arxiv-2302.05556».clockTransitionMatrix_sub_one_pow_eq_zero`,
    `Papers.«arxiv-2302.05556».sum_binomialAggWeights_smul_clockTransitionMatrix_pow_eq_zero`,
    `Papers.«arxiv-2302.05556».sum_smul_clockOutputMatrix_mul_clockTransitionMatrix_pow_apply`.
- **Discrete-time noise covariance and iterated time integrals**:
  - `Papers.«arxiv-2302.05556».allanStateCovCoeff`,
    `Papers.«arxiv-2302.05556».allanStateCovCoeff_def`,
    `Papers.«arxiv-2302.05556».allanStateCovCoeff_pos`,
    `Papers.«arxiv-2302.05556».allanStateCovCoeff_symm`,
    `Papers.«arxiv-2302.05556».allanStateCovCoeff_eq_div`.
  - `Papers.«arxiv-2302.05556».clockDiscreteNoiseCov`,
    `Papers.«arxiv-2302.05556».clockDiscreteNoiseCov_def`,
    `Papers.«arxiv-2302.05556».clockDiscreteNoiseCov_apply`,
    `Papers.«arxiv-2302.05556».isSymm_clockDiscreteNoiseCov`,
    `Papers.«arxiv-2302.05556».clockDiscreteNoiseCov_apply_eq`,
    `Papers.«arxiv-2302.05556».dotProduct_mulVec_clockDiscreteNoiseCov`.
  - `Papers.«arxiv-2302.05556».iteratedTimeIntegral`,
    `Papers.«arxiv-2302.05556».iteratedTimeIntegral_def`,
    `Papers.«arxiv-2302.05556».iteratedTimeIntegral_zero`,
    `Papers.«arxiv-2302.05556».iteratedTimeIntegral_succ`,
    `Papers.«arxiv-2302.05556».continuous_iteratedTimeIntegral`,
    `Papers.«arxiv-2302.05556».iteratedTimeIntegral_succ_eq_integral`.

## Source correspondence

Corresponds to `arXiv:2302.05556v1` (`manuscript4.0.tex`):
- Section II.A (`\eqref{eq:intmodel}`, `\eqref{eq:ssmodel}`, `\eqref{eq:ssmat}`, lines 220–296):
  `Papers.«arxiv-2302.05556».clockDriftMatrix`,
  `Papers.«arxiv-2302.05556».clockOutputMatrix`,
  `Papers.«arxiv-2302.05556».clockNoiseCov`,
  `Papers.«arxiv-2302.05556».iteratedTimeIntegral`,
  `Papers.«arxiv-2302.05556».iteratedTimeIntegral_succ_eq_integral`.
- Section II.B (`\eqref{eq:Atau}`, `\eqref{eq:defQk}`, `\eqref{eq:matAr}`, `\eqref{eq:CH}`,
  lines 374–420):
  `Papers.«arxiv-2302.05556».clockTransitionMatrix`,
  `Papers.«arxiv-2302.05556».clockDriftMatrix_pow_eq_zero_of_le`,
  `Papers.«arxiv-2302.05556».clockTransitionMatrix_eq_sum`,
  `Papers.«arxiv-2302.05556».clockTransitionMatrix_pow`,
  `Papers.«arxiv-2302.05556».blockTriangular_clockTransitionMatrix`,
  `Papers.«arxiv-2302.05556».charpoly_clockTransitionMatrix`,
  `Papers.«arxiv-2302.05556».clockTransitionMatrix_sub_one_pow_eq_zero`,
  `Papers.«arxiv-2302.05556».clockDiscreteNoiseCov`.
- Section III.B (`\label{thm:IIDG}`, lines 534–545, 604–627):
  `Papers.«arxiv-2302.05556».sum_binomialAggWeights_smul_clockTransitionMatrix_pow_eq_zero`,
  `Papers.«arxiv-2302.05556».sum_smul_clockOutputMatrix_mul_clockTransitionMatrix_pow_apply`.
- Section IV.B (`\label{thm:highallan}`, `\label{lem:xcov}`, `\eqref{eq:covxij}`,
  lines 850–924, 997–1088):
  `Papers.«arxiv-2302.05556».allanStateCovCoeff`,
  `Papers.«arxiv-2302.05556».clockDiscreteNoiseCov_apply_eq`,
  `Papers.«arxiv-2302.05556».dotProduct_mulVec_clockDiscreteNoiseCov`.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_05556

open scoped Matrix

/-! ### 1. Continuous-time state-space matrices -/

/-- The $n \times n$ superdiagonal nilpotent drift matrix $A$ of an $n$-th order atomic clock
state-space model, with $(i, j)$-entry $1$ when $i + 1 = j$ and $0$ otherwise. -/
def clockDriftMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i.1 + 1 = j.1 then 1 else 0

theorem clockDriftMatrix_def (n : ℕ) :
    clockDriftMatrix n = Matrix.of fun i j ↦ if i.1 + 1 = j.1 then 1 else 0 := by
  rfl

@[simp, grind =]
theorem clockDriftMatrix_apply (n : ℕ) (i j : Fin n) :
    clockDriftMatrix n i j = if i.1 + 1 = j.1 then 1 else 0 := by
  rfl

/-- Entrywise formula for powers of `clockDriftMatrix n`: the $(i, j)$-entry of $A^m$ is $1$ when
$i + m = j$ and $0$ otherwise. -/
theorem clockDriftMatrix_pow_apply (n m : ℕ) (i j : Fin n) :
    (clockDriftMatrix n ^ m) i j = if i.1 + m = j.1 then 1 else 0 := by
  induction m generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, add_zero, Fin.ext_iff]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp only [ih, clockDriftMatrix_apply]
    by_cases h : i.1 + (m + 1) = j.1
    · simp only [h, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨i.1 + m, by omega⟩]
      · have hkj : i.1 + m + 1 = j.1 := by omega
        simp only [↓reduceIte, hkj, mul_one]
      · intro k _ hk
        have hne : i.1 + m ≠ k.1 := fun heq ↦ hk (Fin.ext heq.symm)
        simp only [hne, ↓reduceIte, zero_mul]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hik : i.1 + m = k.1
      · have hkj : k.1 + 1 ≠ j.1 := by omega
        simp only [hik, hkj, ↓reduceIte, mul_zero]
      · simp only [hik, ↓reduceIte, zero_mul]

/-- Nilpotency of the drift matrix: $A^m = 0$ whenever $n \le m$. -/
theorem clockDriftMatrix_pow_eq_zero_of_le {n m : ℕ} (h : n ≤ m) :
    clockDriftMatrix n ^ m = 0 := by
  ext i j
  have hne : i.1 + m ≠ j.1 := by omega
  simp only [clockDriftMatrix_pow_apply, Matrix.zero_apply, hne, ↓reduceIte]

/-- The $1 \times n$ output row matrix $C = \begin{bmatrix} 1 & 0 & \cdots & 0 \end{bmatrix}$
selecting the first state coordinate of an $n$-th order atomic clock model. -/
def clockOutputMatrix (n : ℕ) : Matrix (Fin 1) (Fin n) ℝ :=
  Matrix.of fun _ j ↦ if j.1 = 0 then 1 else 0

theorem clockOutputMatrix_def (n : ℕ) :
    clockOutputMatrix n = Matrix.of fun _ j ↦ if j.1 = 0 then 1 else 0 := by
  rfl

@[simp, grind =]
theorem clockOutputMatrix_apply (n : ℕ) (i : Fin 1) (j : Fin n) :
    clockOutputMatrix n i j = if j.1 = 0 then 1 else 0 := by
  rfl

/-- Multiplying a state vector $x \in \mathbb{R}^n$ (with $1 \le n$) by `clockOutputMatrix n`
extracts its initial coordinate $x_0$. -/
theorem clockOutputMatrix_mulVec_zero {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    (clockOutputMatrix n *ᵥ x) 0 = x ⟨0, hn⟩ := by
  simp only [Matrix.mulVec, dotProduct, clockOutputMatrix_apply]
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · simp only [↓reduceIte, one_mul]
  · intro j _ hj
    have hj0 : j.1 ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
    simp only [hj0, ↓reduceIte, zero_mul]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- Entrywise formula for $C A^m$: the $(0, j)$-entry equals $1$ when $j = m$ and $0$ otherwise. -/
theorem clockOutputMatrix_mul_clockDriftMatrix_pow_apply (n m : ℕ) (j : Fin n) :
    (clockOutputMatrix n * clockDriftMatrix n ^ m) 0 j = if j.1 = m then 1 else 0 := by
  rw [Matrix.mul_apply]
  have hn : 0 < n := Nat.zero_lt_of_lt j.2
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · simp only [clockOutputMatrix_apply, clockDriftMatrix_pow_apply, ↓reduceIte, zero_add, one_mul,
      eq_comm]
  · intro k _ hk
    have hk0 : k.1 ≠ 0 := fun h0 ↦ hk (Fin.ext h0)
    simp only [clockOutputMatrix_apply, hk0, ↓reduceIte, zero_mul]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- The diagonal continuous-time white-noise covariance matrix
$Q = \mathrm{diag}(q_0^2, \dots, q_{n - 1}^2)$. -/
def clockNoiseCov {n : ℕ} (q : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ (q i) ^ 2

theorem clockNoiseCov_def {n : ℕ} (q : Fin n → ℝ) :
    clockNoiseCov q = Matrix.diagonal fun i ↦ (q i) ^ 2 := by
  rfl

/-- Entrywise formula for the diagonal noise covariance matrix `clockNoiseCov q`. -/
theorem clockNoiseCov_apply {n : ℕ} (q : Fin n → ℝ) (i j : Fin n) :
    clockNoiseCov q i j = if i = j then (q i) ^ 2 else 0 := by
  simp only [clockNoiseCov_def, Matrix.diagonal_apply]

@[simp, grind =]
theorem clockNoiseCov_apply_same {n : ℕ} (q : Fin n → ℝ) (i : Fin n) :
    clockNoiseCov q i i = (q i) ^ 2 := by
  simp only [clockNoiseCov_def, Matrix.diagonal_apply_eq]

/-- Off-diagonal entries of `clockNoiseCov q` vanish. -/
theorem clockNoiseCov_apply_of_ne {n : ℕ} (q : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    clockNoiseCov q i j = 0 := by
  simp only [clockNoiseCov_def, Matrix.diagonal_apply_ne _ hij]

/-- The noise covariance matrix `clockNoiseCov q` is symmetric. -/
theorem isSymm_clockNoiseCov {n : ℕ} (q : Fin n → ℝ) :
    (clockNoiseCov q).IsSymm :=
  Matrix.isSymm_diagonal _

/-! ### 2. Discrete-time transition matrix `clockTransitionMatrix` -/

/-- The discrete-time state-transition matrix $A_\tau = \exp(\tau A)$ for sampling period
$\tau \in \mathbb{R}$. -/
def clockTransitionMatrix (n : ℕ) (τ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  NormedSpace.exp (τ • clockDriftMatrix n)

theorem clockTransitionMatrix_def (n : ℕ) (τ : ℝ) :
    clockTransitionMatrix n τ = NormedSpace.exp (τ • clockDriftMatrix n) := by
  rfl

/-- Finite Taylor expansion of `clockTransitionMatrix n τ`: since $A^m = 0$ for $m \ge n$, the
matrix exponential truncates to $\sum_{m = 0}^{n - 1} (\tau^m / m!) A^m$. -/
theorem clockTransitionMatrix_eq_sum (n : ℕ) (τ : ℝ) :
    clockTransitionMatrix n τ =
      ∑ m ∈ Finset.range n, (τ ^ m / (m.factorial : ℝ)) • clockDriftMatrix n ^ m := by
  rw [clockTransitionMatrix_def, congr_fun (NormedSpace.exp_eq_tsum ℝ) (τ • clockDriftMatrix n)]
  rw [tsum_eq_sum (s := Finset.range n)]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [smul_pow, smul_smul, inv_mul_eq_div]
  · intro m hm
    have hnm : n ≤ m := Nat.le_of_not_lt (Finset.mem_range.not.mp hm)
    rw [smul_pow, clockDriftMatrix_pow_eq_zero_of_le hnm, smul_zero, smul_zero]

/-- Entrywise formula for `clockTransitionMatrix n τ`: upper triangular with $(i, j)$-entry
$\tau^{j - i} / (j - i)!$ for $i \le j$ and $0$ for $j < i$. -/
theorem clockTransitionMatrix_apply (n : ℕ) (τ : ℝ) (i j : Fin n) :
    clockTransitionMatrix n τ i j =
      if i ≤ j then τ ^ (j.1 - i.1) / ((j.1 - i.1).factorial : ℝ) else 0 := by
  rw [clockTransitionMatrix_eq_sum, Matrix.sum_apply]
  by_cases hij : i ≤ j
  · simp only [hij, ↓reduceIte]
    have hij_val : i.1 ≤ j.1 := hij
    have hm_mem : j.1 - i.1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single (j.1 - i.1)]
    · have hadd : i.1 + (j.1 - i.1) = j.1 := by omega
      simp only [Matrix.smul_apply, clockDriftMatrix_pow_apply, hadd, ↓reduceIte, smul_eq_mul,
        mul_one]
    · intro m _ hm
      have hne : i.1 + m ≠ j.1 := by omega
      simp only [Matrix.smul_apply, clockDriftMatrix_pow_apply, hne, ↓reduceIte, smul_eq_mul,
        mul_zero]
    · intro hnot
      exact False.elim (hnot hm_mem)
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hlt : j.1 < i.1 := not_le.mp hij
    have hne : i.1 + m ≠ j.1 := by omega
    simp only [Matrix.smul_apply, clockDriftMatrix_pow_apply, hne, ↓reduceIte, smul_eq_mul,
      mul_zero]

@[simp, grind =]
theorem clockTransitionMatrix_apply_self (n : ℕ) (τ : ℝ) (i : Fin n) :
    clockTransitionMatrix n τ i i = 1 := by
  simp only [clockTransitionMatrix_apply, le_refl, ↓reduceIte, Nat.sub_self, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one]

/-- Entries of `clockTransitionMatrix n τ` strictly below the main diagonal vanish. -/
theorem clockTransitionMatrix_apply_of_lt {n : ℕ} (τ : ℝ) {i j : Fin n} (hij : j < i) :
    clockTransitionMatrix n τ i j = 0 := by
  have hnot : ¬ i ≤ j := not_le_of_gt hij
  simp only [clockTransitionMatrix_apply, hnot, ↓reduceIte]

@[simp, grind =]
theorem clockTransitionMatrix_zero (n : ℕ) : clockTransitionMatrix n 0 = 1 := by
  simp only [clockTransitionMatrix_def, zero_smul, NormedSpace.exp_zero]

/-- One-parameter semigroup law $A_{s + t} = A_s A_t$ for the transition matrix. -/
theorem clockTransitionMatrix_add (n : ℕ) (s t : ℝ) :
    clockTransitionMatrix n (s + t) =
      clockTransitionMatrix n s * clockTransitionMatrix n t := by
  rw [clockTransitionMatrix_def, clockTransitionMatrix_def, clockTransitionMatrix_def, add_smul]
  exact Matrix.exp_add_of_commute _ _
    (((Commute.refl (clockDriftMatrix n)).smul_left s).smul_right t)

/-- Finite polynomial expansion of the $k$-th power $A_\tau^k = \sum_{m=0}^{n-1}
((\tau k)^m / m!) A^m$. -/
theorem clockTransitionMatrix_pow (n : ℕ) (τ : ℝ) (k : ℕ) :
    clockTransitionMatrix n τ ^ k =
      ∑ m ∈ Finset.range n, ((τ * (k : ℝ)) ^ m / (m.factorial : ℝ)) • clockDriftMatrix n ^ m := by
  rw [clockTransitionMatrix_def, ← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    mul_comm, ← clockTransitionMatrix_def, clockTransitionMatrix_eq_sum]

/-- Power identity $A_\tau^k = A_{\tau k}$ for the discrete-time transition matrix. -/
theorem clockTransitionMatrix_pow_eq (n : ℕ) (τ : ℝ) (k : ℕ) :
    clockTransitionMatrix n τ ^ k = clockTransitionMatrix n (τ * (k : ℝ)) := by
  rw [clockTransitionMatrix_def, ← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    mul_comm, ← clockTransitionMatrix_def]

/-- Entrywise formula for the observed $k$-step transition row $C A_\tau^k$: its $(0, j)$-entry
equals $(\tau k)^j / j!$. -/
theorem clockOutputMatrix_mul_clockTransitionMatrix_pow_apply (n : ℕ) (τ : ℝ) (k : ℕ)
    (j : Fin n) :
    (clockOutputMatrix n * clockTransitionMatrix n τ ^ k) 0 j =
      (τ * (k : ℝ)) ^ j.1 / (j.1.factorial : ℝ) := by
  rw [clockTransitionMatrix_pow_eq, Matrix.mul_apply]
  have hn : 0 < n := Nat.zero_lt_of_lt j.2
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · have hle : (⟨0, hn⟩ : Fin n) ≤ j := Fin.le_def.mpr (Nat.zero_le j.1)
    simp only [clockOutputMatrix_apply, clockTransitionMatrix_apply, hle, ↓reduceIte, Nat.sub_zero,
      one_mul]
  · intro i _ hi
    have hi0 : i.1 ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
    simp only [clockOutputMatrix_apply, hi0, ↓reduceIte, zero_mul]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- The transition matrix `clockTransitionMatrix n τ` is upper triangular. -/
theorem blockTriangular_clockTransitionMatrix (n : ℕ) (τ : ℝ) :
    (clockTransitionMatrix n τ).BlockTriangular id :=
  fun _ _ hij ↦ clockTransitionMatrix_apply_of_lt τ hij

/-- The characteristic polynomial of `clockTransitionMatrix n τ` equals $(X - 1)^n$. -/
theorem charpoly_clockTransitionMatrix (n : ℕ) (τ : ℝ) :
    (clockTransitionMatrix n τ).charpoly = (Polynomial.X - 1) ^ n := by
  rw [Matrix.charpoly_of_isUpperTriangular _ (blockTriangular_clockTransitionMatrix n τ)]
  simp only [clockTransitionMatrix_apply_self, map_one, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- Unipotent nilpotency $(A_\tau - I)^n = 0$ obtained from the Cayley-Hamilton theorem. -/
theorem clockTransitionMatrix_sub_one_pow_eq_zero (n : ℕ) (τ : ℝ) :
    (clockTransitionMatrix n τ - 1) ^ n = 0 := by
  have h := Matrix.aeval_self_charpoly (clockTransitionMatrix n τ)
  rwa [charpoly_clockTransitionMatrix, map_pow, map_sub, Polynomial.aeval_X, map_one] at h

/-- Binomial-weighted powers of `clockTransitionMatrix n τ` vanish whenever $n \le N$:
$\sum_{i = 0}^N \alpha_i A_\tau^{N - i} = (A_\tau - I)^N = 0$. -/
theorem sum_binomialAggWeights_smul_clockTransitionMatrix_pow_eq_zero {n N : ℕ} (h : n ≤ N)
    (τ : ℝ) :
    ∑ i : Fin (N + 1), binomialAggWeights N i • clockTransitionMatrix n τ ^ (N - i.1) = 0 := by
  let M := clockTransitionMatrix n τ
  have hpow : (M - 1) ^ N = 0 := by
    rw [← Nat.add_sub_of_le h, pow_add, clockTransitionMatrix_sub_one_pow_eq_zero, zero_mul]
  have hexp :
      (M - 1) ^ N =
        ∑ i : Fin (N + 1), binomialAggWeights N i • M ^ (N - i.1) := by
    rw [sub_eq_add_neg, ((Commute.one_right M).neg_right).add_pow, ← Fin.sum_univ_eq_sum_range,
      ← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : i.1 ≤ N := Nat.le_of_lt_succ i.2
    have hrev : (Fin.revPerm i).1 = N - i.1 := by
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
    rw [hrev, Nat.sub_sub_self hi, Nat.choose_symm hi, binomialAggWeights_apply]
    have h1 : (-1 : Matrix (Fin n) (Fin n) ℝ) ^ i.1 = ((-1 : ℝ) ^ i.1) • 1 := by
      symm
      rw [← Algebra.algebraMap_eq_smul_one, map_pow, map_neg, map_one]
    have h2 : (N.choose i.1 : Matrix (Fin n) (Fin n) ℝ) = (N.choose i.1 : ℝ) • 1 := by
      symm
      rw [← Algebra.algebraMap_eq_smul_one, map_natCast]
    rw [h1, h2, mul_smul_comm, mul_one, mul_smul_comm, mul_one, smul_smul, mul_comm]
  exact hexp.symm.trans hpow

/-- Vandermonde factorization of the aggregated output-transition row vector
$\sum_{i = 0}^N \alpha_i C A_\tau^{N - i}$ at column $m$. -/
theorem sum_smul_clockOutputMatrix_mul_clockTransitionMatrix_pow_apply (n N : ℕ) (τ : ℝ)
    (α : Fin (N + 1) → ℝ) (m : Fin n) :
    (∑ i : Fin (N + 1), α i • (clockOutputMatrix n * clockTransitionMatrix n τ ^ (N - i.1))) 0 m =
      τ ^ m.1 / (m.1.factorial : ℝ) * (clockVandermonde n N *ᵥ fun j ↦ α j.rev) m := by
  rw [Matrix.sum_apply, clockVandermonde_mulVec_rev_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, clockOutputMatrix_mul_clockTransitionMatrix_pow_apply,
    mul_pow]
  ring

/-! ### 3. State-covariance coefficients, discrete noise covariance, and iterated integrals -/

/-- The positive state-covariance coefficient
$\rho_{ij}^{(m)} = \bigl((m - i)! \, (m - j)! \, ((m - i) + (m - j) + 1)\bigr)^{-1}$. -/
def allanStateCovCoeff (i j m : ℕ) : ℝ :=
  (((m - i).factorial * (m - j).factorial * ((m - i) + (m - j) + 1) : ℕ) : ℝ)⁻¹

theorem allanStateCovCoeff_def (i j m : ℕ) :
    allanStateCovCoeff i j m =
      (((m - i).factorial * (m - j).factorial * ((m - i) + (m - j) + 1) : ℕ) : ℝ)⁻¹ := by
  rfl

/-- The state-covariance coefficient `allanStateCovCoeff i j m` is strictly positive for all
$i, j, m \in \mathbb{N}$. -/
theorem allanStateCovCoeff_pos (i j m : ℕ) : 0 < allanStateCovCoeff i j m := by
  rw [allanStateCovCoeff_def, inv_pos, Nat.cast_pos]
  exact Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.succ_pos _)

/-- Symmetry of `allanStateCovCoeff` in its first two indices. -/
theorem allanStateCovCoeff_symm (i j m : ℕ) :
    allanStateCovCoeff i j m = allanStateCovCoeff j i m := by
  simp only [allanStateCovCoeff_def]
  congr 2
  ring

/-- For $i \le m$ and $j \le m$, `allanStateCovCoeff i j m` equals
$1 / \bigl((m - i)! \, (m - j)! \, (2m - i - j + 1)\bigr)$. -/
theorem allanStateCovCoeff_eq_div {i j m : ℕ} (hi : i ≤ m) (hj : j ≤ m) :
    allanStateCovCoeff i j m =
      1 / (((m - i).factorial : ℝ) * ((m - j).factorial : ℝ) *
        (2 * (m : ℝ) - (i : ℝ) - (j : ℝ) + 1)) := by
  rw [allanStateCovCoeff_def, one_div]
  congr 1
  push_cast [Nat.cast_sub hi, Nat.cast_sub hj]
  ring

/-- The discrete-time process-noise covariance matrix
$Q_\tau = \int_0^\tau A_t Q A_t^{\mathsf{T}} \, dt$. -/
def clockDiscreteNoiseCov {n : ℕ} (q : Fin n → ℝ) (τ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    ∫ t in (0 : ℝ)..τ,
      (clockTransitionMatrix n t * clockNoiseCov q * (clockTransitionMatrix n t)ᵀ) i j

theorem clockDiscreteNoiseCov_def {n : ℕ} (q : Fin n → ℝ) (τ : ℝ) :
    clockDiscreteNoiseCov q τ =
      Matrix.of fun i j ↦
        ∫ t in (0 : ℝ)..τ,
          (clockTransitionMatrix n t * clockNoiseCov q * (clockTransitionMatrix n t)ᵀ) i j := by
  rfl

@[simp, grind =]
theorem clockDiscreteNoiseCov_apply {n : ℕ} (q : Fin n → ℝ) (τ : ℝ) (i j : Fin n) :
    clockDiscreteNoiseCov q τ i j =
      ∫ t in (0 : ℝ)..τ,
        (clockTransitionMatrix n t * clockNoiseCov q * (clockTransitionMatrix n t)ᵀ) i j := by
  rfl

private lemma clockTransitionMatrix_mul_clockNoiseCov_mul_transpose_apply {n : ℕ}
    (q : Fin n → ℝ) (t : ℝ) (i j : Fin n) :
    (clockTransitionMatrix n t * clockNoiseCov q * (clockTransitionMatrix n t)ᵀ) i j =
      ∑ m : Fin n, clockTransitionMatrix n t i m * (q m) ^ 2 * clockTransitionMatrix n t j m := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [clockNoiseCov_def, Matrix.mul_diagonal, Matrix.transpose_apply]

@[fun_prop]
private lemma continuous_clockTransitionMatrix_entry (n : ℕ) (i j : Fin n) :
    Continuous fun t : ℝ ↦ clockTransitionMatrix n t i j := by
  simp_rw [clockTransitionMatrix_apply]
  split_ifs <;> fun_prop

@[fun_prop]
private lemma continuous_clockDiscreteNoiseCov_integrand {n : ℕ} (q : Fin n → ℝ) (i j : Fin n) :
    Continuous fun t : ℝ ↦
      (clockTransitionMatrix n t * clockNoiseCov q * (clockTransitionMatrix n t)ᵀ) i j := by
  simp_rw [clockTransitionMatrix_mul_clockNoiseCov_mul_transpose_apply]
  fun_prop

/-- The discrete-time noise covariance matrix `clockDiscreteNoiseCov q τ` is symmetric. -/
theorem isSymm_clockDiscreteNoiseCov {n : ℕ} (q : Fin n → ℝ) (τ : ℝ) :
    (clockDiscreteNoiseCov q τ).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, clockDiscreteNoiseCov_apply, clockDiscreteNoiseCov_apply]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [clockTransitionMatrix_mul_clockNoiseCov_mul_transpose_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- Closed-form polynomial expression for each entry of `clockDiscreteNoiseCov q τ` in terms of
`allanStateCovCoeff`. -/
theorem clockDiscreteNoiseCov_apply_eq {n : ℕ} (q : Fin n → ℝ) (τ : ℝ) (i j : Fin n) :
    clockDiscreteNoiseCov q τ i j =
      ∑ m : Fin n,
        if max i.1 j.1 ≤ m.1 then
          allanStateCovCoeff i.1 j.1 m.1 * (q m) ^ 2 * τ ^ ((m.1 - i.1) + (m.1 - j.1) + 1)
        else 0 := by
  rw [clockDiscreteNoiseCov_apply]
  simp_rw [clockTransitionMatrix_mul_clockNoiseCov_mul_transpose_apply]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : max i.1 j.1 ≤ m.1
    · simp only [hm, ↓reduceIte]
      have hi : i ≤ m := Fin.le_def.mpr (le_of_max_le_left hm)
      have hj : j ≤ m := Fin.le_def.mpr (le_of_max_le_right hm)
      have hterm :
          (fun t : ℝ ↦
            clockTransitionMatrix n t i m * (q m) ^ 2 * clockTransitionMatrix n t j m) =
            fun t : ℝ ↦
              ((q m) ^ 2 / (((m.1 - i.1).factorial : ℝ) * ((m.1 - j.1).factorial : ℝ))) *
                t ^ ((m.1 - i.1) + (m.1 - j.1)) := by
        ext t
        simp only [clockTransitionMatrix_apply, hi, hj, ↓reduceIte, pow_add]
        ring
      rw [hterm, intervalIntegral.integral_const_mul, integral_pow,
        zero_pow (Nat.succ_ne_zero _), sub_zero, allanStateCovCoeff_def]
      push_cast
      simp only [mul_inv, div_eq_mul_inv]
      ring
    · simp only [hm, ↓reduceIte]
      have hterm :
          (fun t : ℝ ↦
            clockTransitionMatrix n t i m * (q m) ^ 2 * clockTransitionMatrix n t j m) =
            fun _ ↦ 0 := by
        ext t
        rw [clockTransitionMatrix_apply, clockTransitionMatrix_apply]
        by_cases hi : i ≤ m
        · have hj : ¬ j ≤ m := fun hj ↦ hm (max_le hi hj)
          simp only [hi, hj, ↓reduceIte, mul_zero]
        · simp only [hi, ↓reduceIte, zero_mul]
      rw [hterm, intervalIntegral.integral_zero]
  · intro m _
    exact (by fun_prop : Continuous _).intervalIntegrable _ _

/-- Quadratic-form integral identity $u^{\mathsf{T}} Q_\tau u = \sum_{m=0}^{n-1} q_m^2 \int_0^\tau
\bigl(\sum_{j \le m} u_j t^{m - j} / (m - j)!\bigr)^2 \, dt$. -/
theorem dotProduct_mulVec_clockDiscreteNoiseCov {n : ℕ} (q u : Fin n → ℝ) (τ : ℝ) :
    u ⬝ᵥ (clockDiscreteNoiseCov q τ *ᵥ u) =
      ∑ m : Fin n,
        (q m) ^ 2 *
          ∫ t in (0 : ℝ)..τ,
            (∑ j : Fin n,
              if j ≤ m then u j * t ^ (m.1 - j.1) / ((m.1 - j.1).factorial : ℝ) else 0) ^ 2 := by
  let B (t : ℝ) := clockTransitionMatrix n t * clockNoiseCov q * (clockTransitionMatrix n t)ᵀ
  simp only [dotProduct, Matrix.mulVec, clockDiscreteNoiseCov_apply]
  change (∑ i : Fin n, u i * ∑ j : Fin n, (∫ t in (0 : ℝ)..τ, B t i j) * u j) = _
  have hBcont : ∀ i j : Fin n, Continuous fun t : ℝ ↦ B t i j :=
    fun i j ↦ continuous_clockDiscreteNoiseCov_integrand q i j
  have hpull :
      (∑ i : Fin n, u i * ∑ j : Fin n, (∫ t in (0 : ℝ)..τ, B t i j) * u j) =
        ∫ t in (0 : ℝ)..τ, ∑ i : Fin n, ∑ j : Fin n, u i * u j * B t i j := by
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hmul :
            u i * ((∫ t in (0 : ℝ)..τ, B t i j) * u j) =
              (u i * u j) * ∫ t in (0 : ℝ)..τ, B t i j := by ring
        rw [hmul, ← intervalIntegral.integral_const_mul]
      · intro j _
        exact (by fun_prop : Continuous _).intervalIntegrable _ _
    · intro i _
      exact (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [hpull]
  have hpoint :
      (fun t : ℝ ↦ ∑ i : Fin n, ∑ j : Fin n, u i * u j * B t i j) =
        fun t : ℝ ↦
          ∑ m : Fin n, (q m) ^ 2 *
            (∑ j : Fin n,
              if j ≤ m then u j * t ^ (m.1 - j.1) / ((m.1 - j.1).factorial : ℝ) else 0) ^ 2 := by
    ext t
    have hswap :
        (∑ i : Fin n, ∑ j : Fin n, u i * u j * B t i j) =
          ∑ m : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            u i * u j *
              (clockTransitionMatrix n t i m * (q m) ^ 2 * clockTransitionMatrix n t j m) := by
      simp_rw [B, clockTransitionMatrix_mul_clockNoiseCov_mul_transpose_apply, Finset.mul_sum]
      exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hsq :
        (∑ j : Fin n,
          if j ≤ m then u j * t ^ (m.1 - j.1) / ((m.1 - j.1).factorial : ℝ) else 0) =
          ∑ j : Fin n, u j * clockTransitionMatrix n t j m := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [clockTransitionMatrix_apply]
      split_ifs <;> ring
    rw [hsq, pow_two (∑ j : Fin n, u j * clockTransitionMatrix n t j m), Finset.sum_mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hpoint, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun m _ ↦ intervalIntegral.integral_const_mul _ _
  · intro m _
    have hterm :
        ∀ j : Fin n,
          Continuous fun t : ℝ ↦
            if j ≤ m then u j * t ^ (m.1 - j.1) / ((m.1 - j.1).factorial : ℝ) else 0 :=
      fun j ↦ by split_ifs <;> fun_prop
    exact (by fun_prop : Continuous _).intervalIntegrable _ _

/-- The $k$-fold iterated integral $\int_0^t \int_0^{t_1} \cdots \int_0^{t_{k-1}} f(t_k) \,
dt_k \cdots dt_1$ of a function $f : \mathbb{R} \to \mathbb{R}$ from $0$ to $t$. -/
def iteratedTimeIntegral : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f, t => f t
  | k + 1, f, t => ∫ s in (0 : ℝ)..t, iteratedTimeIntegral k f s

theorem iteratedTimeIntegral_def (k : ℕ) (f : ℝ → ℝ) :
    iteratedTimeIntegral k f = (fun g t ↦ ∫ s in (0 : ℝ)..t, g s)^[k] f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    ext t
    rw [iteratedTimeIntegral, ih]

@[simp, grind =]
theorem iteratedTimeIntegral_zero (f : ℝ → ℝ) (t : ℝ) :
    iteratedTimeIntegral 0 f t = f t := by
  rfl

@[simp, grind =]
theorem iteratedTimeIntegral_succ (k : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    iteratedTimeIntegral (k + 1) f t = ∫ s in (0 : ℝ)..t, iteratedTimeIntegral k f s := by
  rfl

/-- If $f : \mathbb{R} \to \mathbb{R}$ is continuous, then its $k$-fold iterated integral
`iteratedTimeIntegral k f` is continuous for every $k \in \mathbb{N}$. -/
theorem continuous_iteratedTimeIntegral {f : ℝ → ℝ} (hf : Continuous f) (k : ℕ) :
    Continuous (iteratedTimeIntegral k f) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    change Continuous fun u ↦ ∫ s in (0 : ℝ)..u, iteratedTimeIntegral k f s
    exact (intervalIntegral.differentiable_integral_of_continuous ih).continuous

private lemma iteratedTimeIntegral_add_one_right (k : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    iteratedTimeIntegral (k + 1) f t =
      iteratedTimeIntegral k (iteratedTimeIntegral 1 f) t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [iteratedTimeIntegral_succ (k + 1), iteratedTimeIntegral_succ k]
    simp_rw [ih]

/-- Cauchy's formula for repeated integration: for continuous $f : \mathbb{R} \to \mathbb{R}$,
the $(k + 1)$-fold iterated integral over $[0, t]$ equals the single convolution integral
$\int_0^t \frac{(t - s)^k}{k!} f(s) \, ds$. -/
theorem iteratedTimeIntegral_succ_eq_integral {f : ℝ → ℝ} (hf : Continuous f) (k : ℕ) (t : ℝ) :
    iteratedTimeIntegral (k + 1) f t =
      ∫ s in (0 : ℝ)..t, (t - s) ^ k / (k.factorial : ℝ) * f s := by
  induction k generalizing f with
  | zero =>
    simp only [iteratedTimeIntegral_succ, iteratedTimeIntegral_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, one_mul]
  | succ k ih =>
    rw [iteratedTimeIntegral_add_one_right (k + 1) f t,
      ih (continuous_iteratedTimeIntegral hf 1)]
    let u : ℝ → ℝ := fun s ↦ (t - s) ^ (k + 1) / ((k + 1).factorial : ℝ)
    let u' : ℝ → ℝ := fun s ↦ -((t - s) ^ k / (k.factorial : ℝ))
    have hu : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt u (u' s) s := by
      intro s _
      have hpow :=
        (((hasDerivAt_const s t).fun_sub (hasDerivAt_id' s)).pow (k + 1)).div_const
          ((k + 1).factorial : ℝ)
      refine hpow.congr_deriv ?_
      dsimp only [u']
      rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hk1, hfac]
      ring
    have hv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (iteratedTimeIntegral 1 f) (f s) s :=
      fun s _ ↦ (hf.integral_hasStrictDerivAt 0 s).hasDerivAt
    have hu' : IntervalIntegrable u' MeasureTheory.volume 0 t :=
      (by fun_prop : Continuous u').intervalIntegrable 0 t
    have hv' : IntervalIntegrable f MeasureTheory.volume 0 t :=
      hf.intervalIntegrable 0 t
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    have hut : u t = 0 := by
      simp only [u, sub_self, zero_pow (Nat.succ_ne_zero k), zero_div]
    have hv0 : iteratedTimeIntegral 1 f 0 = 0 := by
      simp only [iteratedTimeIntegral_succ, intervalIntegral.integral_same]
    rw [hut, hv0, zero_mul, mul_zero, sub_self, zero_sub] at hibp
    have hneg :
        -(∫ s in (0 : ℝ)..t, u' s * iteratedTimeIntegral 1 f s) =
          ∫ s in (0 : ℝ)..t, (t - s) ^ k / (k.factorial : ℝ) * iteratedTimeIntegral 1 f s := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp only [u', neg_mul, neg_neg]
    exact (hibp.trans hneg).symm

end Papers.arxiv_2302_05556

end
