module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nabaneet Das, Subir K. Bhandari,
   "Correction Factor of FWER for Normal Distribution in Nearly Independent Setup",
   arXiv:2306.10546 (v1), https://arxiv.org/abs/2306.10546. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianComparison.Slepian
public import PaperLib.Probability.GaussianTail.SzarekWerner
public import PaperLib.Statistics.MultipleTesting.EValue
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Problem Setup, Correlation Summary Statistics, and Bonferroni Inclusion-Exclusion

This module formalizes in Lean with standard axioms the probability-theoretic and combinatorial
foundations for family-wise error rate ($\mathrm{FWER}$) analysis of one-sided simultaneous normal
testing in the nearly independent regime:

1. **Correlation matrices and equicorrelation matrices**: using the canonical correlation-matrix
   predicate `ProbabilityTheory.IsCorrelationMatrix` (from
   `PaperLib.Probability.GaussianComparison.Slepian`, positive semidefinite matrices with unit
   diagonal), its symmetry, $|R_{ij}| \le 1$, and principal submatrix closure, together with the
   equicorrelation matrix $M_n(\rho)$ (`equicorrMatrix`) and its sharp positive-semidefiniteness
   and positive-definiteness criteria $\rho \le 1$, $1 + (n - 1)\rho \ge 0$ (respectively strict).
2. **Off-diagonal correlation summary statistics and nearly independent sequences**: `offDiagSum`,
   mean correlation $\bar{\rho}$ (`meanCorr`), `meanAbsCorr`, `meanSqCorr`, `rmsCorr`,
   `maxOffDiagAbs`, closed-form evaluations on $I_n$ and $M_n(\rho)$, comparison inequalities
   $|\bar{\rho}| \le \mathrm{meanAbsCorr} \le \mathrm{rmsCorr} \le \mathrm{maxOffDiagAbs}$, and
   `IsNearlyIndependentSeq` implying $\bar{\rho}_n = O(n^{-\beta})$.
3. **Family-wise error rate, exact independence formula, and Bonferroni thresholds**:
   $\mathrm{FWER}(R, c) = \mathbb{P}(\exists i,\, X_i > c)$ for $X \sim \mathcal{N}(0, R)$
   (`fwer`), random-vector transport via `ProbabilityTheory.HasLaw`, canonical multiple-testing
   bridge to `Statistics.fwer` (`fwer_eq_statistics_fwer`), marginal tail identity
   $\mathbb{P}(X_i > c) = Q(c)$, exact independence formula $\mathrm{FWER}(I_n, c) =
   1 - (1 - Q(c))^n$, Poisson-exponential limit $\mathrm{FWER}(I_n, c_n) \to 1 - e^{-\alpha}$
   whenever $n Q(c_n) \to \alpha$, and Bonferroni critical threshold `bonferroniThreshold`.
4. **Inclusion-exclusion, truncated Bonferroni sums, and subset-pair double counting**: joint
   upper-tail probabilities `subsetJointTail`, coordinate-submatrix Gaussian pushforward,
   $K$-truncated inclusion-exclusion sums `fwerTruncated`, exact identity at $K \ge n$, alternating
   odd/even Bonferroni upper and lower bounds, $(K + 1)$-st homogeneous remainder bound, and the
   off-diagonal subset double-counting identity `sum_powersetCard_offDiag_eq`.

## Main declarations

- `Papers.«arxiv-2306.10546».equicorrMatrix`,
  `Papers.«arxiv-2306.10546».posSemidef_equicorrMatrix`,
  `Papers.«arxiv-2306.10546».posDef_equicorrMatrix`,
  `Papers.«arxiv-2306.10546».isCorrelationMatrix_equicorrMatrix`
- `Papers.«arxiv-2306.10546».offDiagSum`, `Papers.«arxiv-2306.10546».meanCorr`,
  `Papers.«arxiv-2306.10546».meanAbsCorr`, `Papers.«arxiv-2306.10546».meanSqCorr`,
  `Papers.«arxiv-2306.10546».rmsCorr`, `Papers.«arxiv-2306.10546».maxOffDiagAbs`,
  `Papers.«arxiv-2306.10546».maxOffDiagAbs_le_one_of_isCorrelationMatrix`,
  `Papers.«arxiv-2306.10546».IsNearlyIndependentSeq`,
  `Papers.«arxiv-2306.10546».IsNearlyIndependentSeq.isBigO_meanCorr`
- `Papers.«arxiv-2306.10546».fwer`, `Papers.«arxiv-2306.10546».fwer_eq_statistics_fwer`,
  `Papers.«arxiv-2306.10546».fwer_one`,
  `Papers.«arxiv-2306.10546».tendsto_fwer_one`, `Papers.«arxiv-2306.10546».bonferroniThreshold`,
  `Papers.«arxiv-2306.10546».gaussianQ_bonferroniThreshold`,
  `Papers.«arxiv-2306.10546».tendsto_fwer_one_bonferroniThreshold`
- `Papers.«arxiv-2306.10546».subsetJointTail`, `Papers.«arxiv-2306.10546».fwerTruncated`,
  `Papers.«arxiv-2306.10546».fwer_eq_fwerTruncated_of_le`,
  `Papers.«arxiv-2306.10546».fwer_eq_fwerTruncated_self`,
  `Papers.«arxiv-2306.10546».fwer_le_fwerTruncated_of_odd`,
  `Papers.«arxiv-2306.10546».fwerTruncated_le_fwer_of_even`,
  `Papers.«arxiv-2306.10546».abs_fwer_sub_fwerTruncated_le`,
  `Papers.«arxiv-2306.10546».sum_powersetCard_offDiag_eq`

## Source correspondence

`main.tex` (`arXiv:2306.10546v1`):
- Section 2 (lines 71–96): `fwer`, `fwer_eq_statistics_fwer`, `IsNearlyIndependentSeq`,
  `fwer_one`, `tendsto_fwer_one`, `bonferroniThreshold`, `gaussianQ_bonferroniThreshold`,
  `tendsto_fwer_one_bonferroniThreshold`.
- Section 3 (lines 98, 103, 125–128): `meanSqCorr`, `rmsCorr`, `meanAbsCorr`, `maxOffDiagAbs`,
  `equicorrMatrix`.
- Section 4 (lines 131, 137, 140, 168–170, 241–258): `meanCorr`,
  `IsNearlyIndependentSeq.isBigO_meanCorr`, `subsetJointTail`, `fwerTruncated`,
  `fwer_eq_fwerTruncated_self`, `fwer_le_fwerTruncated_of_odd`, `fwerTruncated_le_fwer_of_even`,
  `abs_fwer_sub_fwerTruncated_le`, `sum_powersetCard_offDiag_eq`.
-/

public section

namespace Papers.arxiv_2306_10546

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal RealInnerProductSpace

/-! ### 1. Correlation Matrices and Equicorrelation Matrices -/

/-- The $n \times n$ equicorrelation matrix $M_n(\rho)$ with unit diagonal and off-diagonal entries
equal to $\rho$. -/
def equicorrMatrix (n : ℕ) (ρ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else ρ

/-- Definitional unfolding of `equicorrMatrix`. -/
theorem equicorrMatrix_def (n : ℕ) (ρ : ℝ) :
    equicorrMatrix n ρ = Matrix.of fun i j ↦ if i = j then 1 else ρ := by rfl

/-- Entrywise formula for `equicorrMatrix`. -/
theorem equicorrMatrix_apply (n : ℕ) (ρ : ℝ) (i j : Fin n) :
    equicorrMatrix n ρ i j = if i = j then 1 else ρ := by rfl

/-- Every diagonal entry of `equicorrMatrix n ρ` is $1$. -/
@[simp, grind =]
theorem equicorrMatrix_apply_self (n : ℕ) (ρ : ℝ) (i : Fin n) :
    equicorrMatrix n ρ i i = 1 := by simp [equicorrMatrix]

/-- Every off-diagonal entry of `equicorrMatrix n ρ` is $\rho$. -/
theorem equicorrMatrix_apply_of_ne {n : ℕ} (ρ : ℝ) {i j : Fin n} (hij : i ≠ j) :
    equicorrMatrix n ρ i j = ρ := by simp [equicorrMatrix, hij]

/-- At correlation $\rho = 0$, the equicorrelation matrix is the identity matrix. -/
@[simp, grind =]
theorem equicorrMatrix_zero_corr (n : ℕ) : equicorrMatrix n 0 = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [equicorrMatrix]
  · simp [equicorrMatrix, hij, Matrix.one_apply_ne hij]

/-- The equicorrelation matrix $M_n(\rho)$ is symmetric. -/
theorem isSymm_equicorrMatrix (n : ℕ) (ρ : ℝ) : (equicorrMatrix n ρ).IsSymm := by
  ext i j
  by_cases hij : i = j
  · subst hij; rfl
  · simp [equicorrMatrix, hij, Ne.symm hij]

/-- The equicorrelation matrix $M_n(\rho)$ is Hermitian. -/
theorem isHermitian_equicorrMatrix (n : ℕ) (ρ : ℝ) : (equicorrMatrix n ρ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_equicorrMatrix n ρ)

/-- Quadratic form identity $x^\top M_n(\rho) x = (1 - \rho) \sum_i x_i^2 + \rho (\sum_i x_i)^2$. -/
theorem dotProduct_mulVec_equicorrMatrix {n : ℕ} (ρ : ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (equicorrMatrix n ρ *ᵥ x) =
      (1 - ρ) * (∑ i : Fin n, x i ^ 2) + ρ * (∑ i : Fin n, x i) ^ 2 := by
  have hentry : ∀ i j : Fin n,
      equicorrMatrix n ρ i j = (if i = j then 1 - ρ else 0) + ρ := fun i j ↦ by
    by_cases hij : i = j <;> simp [equicorrMatrix, hij]
  simp only [dotProduct, mulVec, hentry, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
  simp only [mul_add, Finset.sum_add_distrib]
  have hdiag : ∑ i : Fin n, x i * ((1 - ρ) * x i) = (1 - ρ) * ∑ i : Fin n, x i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hoff : ∑ i : Fin n, x i * (ρ * ∑ j : Fin n, x j) = ρ * (∑ i : Fin n, x i) ^ 2 := by
    rw [← Finset.sum_mul, sq]; ring
  rw [hdiag, hoff]

private lemma sq_sum_le_card_mul_sum_sq {n : ℕ} (x : Fin n → ℝ) :
    (∑ i : Fin n, x i) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, x i ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) x fun _ ↦ (1 : ℝ)
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hcs
  linarith

/-- The equicorrelation matrix $M_n(\rho)$ is positive semidefinite whenever $\rho \le 1$ and
$0 \le 1 + (n - 1)\rho$. -/
theorem posSemidef_equicorrMatrix {n : ℕ} {ρ : ℝ} (hρ₁ : ρ ≤ 1)
    (hρ₂ : 0 ≤ 1 + ((n : ℝ) - 1) * ρ) : (equicorrMatrix n ρ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_equicorrMatrix n ρ) fun x ↦ ?_
  change 0 ≤ x ⬝ᵥ (equicorrMatrix n ρ *ᵥ x)
  rw [dotProduct_mulVec_equicorrMatrix]
  have hsum_sq : 0 ≤ ∑ i : Fin n, x i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)
  by_cases hρ₀ : 0 ≤ ρ
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hρ₁) hsum_sq) (mul_nonneg hρ₀ (sq_nonneg _))
  · have hmul : ρ * ((n : ℝ) * ∑ i : Fin n, x i ^ 2) ≤ ρ * (∑ i : Fin n, x i) ^ 2 :=
      mul_le_mul_of_nonpos_left (sq_sum_le_card_mul_sum_sq x) (le_of_lt (not_le.mp hρ₀))
    have hlow : (1 + ((n : ℝ) - 1) * ρ) * ∑ i : Fin n, x i ^ 2 ≤
        (1 - ρ) * ∑ i : Fin n, x i ^ 2 + ρ * (∑ i : Fin n, x i) ^ 2 := by linarith
    exact le_trans (mul_nonneg hρ₂ hsum_sq) hlow

/-- The equicorrelation matrix $M_n(\rho)$ is positive semidefinite for every $\rho \in [0, 1]$. -/
theorem posSemidef_equicorrMatrix_of_nonneg {n : ℕ} {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    (equicorrMatrix n ρ).PosSemidef := by
  refine posSemidef_equicorrMatrix hρ₁ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp; linarith
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact add_nonneg zero_le_one (mul_nonneg (sub_nonneg.mpr hn1) hρ₀)

/-- The equicorrelation matrix $M_n(\rho)$ is positive definite whenever $\rho < 1$ and
$0 < 1 + (n - 1)\rho$. -/
theorem posDef_equicorrMatrix {n : ℕ} {ρ : ℝ} (hρ₁ : ρ < 1)
    (hρ₂ : 0 < 1 + ((n : ℝ) - 1) * ρ) : (equicorrMatrix n ρ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_equicorrMatrix n ρ) fun x hx ↦ ?_
  change 0 < x ⬝ᵥ (equicorrMatrix n ρ *ᵥ x)
  rw [dotProduct_mulVec_equicorrMatrix]
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  have hsum_pos : 0 < ∑ i : Fin n, x i ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg (x i)) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  by_cases hρ₀ : 0 ≤ ρ
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hρ₁) hsum_pos)
      (mul_nonneg hρ₀ (sq_nonneg _))
  · have hmul : ρ * ((n : ℝ) * ∑ i : Fin n, x i ^ 2) ≤ ρ * (∑ i : Fin n, x i) ^ 2 :=
      mul_le_mul_of_nonpos_left (sq_sum_le_card_mul_sum_sq x) (le_of_lt (not_le.mp hρ₀))
    have hlow : (1 + ((n : ℝ) - 1) * ρ) * ∑ i : Fin n, x i ^ 2 ≤
        (1 - ρ) * ∑ i : Fin n, x i ^ 2 + ρ * (∑ i : Fin n, x i) ^ 2 := by linarith
    exact lt_of_lt_of_le (mul_pos hρ₂ hsum_pos) hlow

/-- The equicorrelation matrix $M_n(\rho)$ is positive definite for every $\rho \in [0, 1)$. -/
theorem posDef_equicorrMatrix_of_nonneg {n : ℕ} {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    (equicorrMatrix n ρ).PosDef := by
  refine posDef_equicorrMatrix hρ₁ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp; linarith
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sub_nonneg.mpr hn1) hρ₀)

/-- The equicorrelation matrix $M_n(\rho)$ is a correlation matrix whenever $\rho \le 1$ and
$0 \le 1 + (n - 1)\rho$. -/
theorem isCorrelationMatrix_equicorrMatrix {n : ℕ} {ρ : ℝ} (hρ₁ : ρ ≤ 1)
    (hρ₂ : 0 ≤ 1 + ((n : ℝ) - 1) * ρ) : IsCorrelationMatrix (equicorrMatrix n ρ) := by
  exact ⟨posSemidef_equicorrMatrix hρ₁ hρ₂, equicorrMatrix_apply_self n ρ⟩

/-- The equicorrelation matrix $M_n(\rho)$ is a correlation matrix for every $\rho \in [0, 1]$. -/
theorem isCorrelationMatrix_equicorrMatrix_of_nonneg {n : ℕ} {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    IsCorrelationMatrix (equicorrMatrix n ρ) := by
  exact ⟨posSemidef_equicorrMatrix_of_nonneg hρ₀ hρ₁, equicorrMatrix_apply_self n ρ⟩

/-! ### 2. Off-Diagonal Summary Statistics and Nearly Independent Setup -/

/-- Sum of all off-diagonal entries $\sum_{i \neq j} R_{ij}$ of an $n \times n$ matrix. -/
def offDiagSum {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, R i j

/-- Definitional unfolding of `offDiagSum`. -/
theorem offDiagSum_def {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    offDiagSum R = ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, R i j := by
  rfl

private lemma univ_offDiag_eq_filter {n : ℕ} :
    (Finset.univ : Finset (Fin n)).offDiag =
      (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 ≠ p.2) := by
  ext p; simp

private lemma sum_univ_erase_eq_sum_offDiag {n : ℕ} (f : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, f i j) =
      ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, f p.1 p.2 := by
  rw [univ_offDiag_eq_filter, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j; simp [ne_comm]

/-- Representation of `offDiagSum` as a sum over `Finset.offDiag`. -/
theorem offDiagSum_eq_sum_offDiag {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    offDiagSum R = ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, R p.1 p.2 := by
  exact sum_univ_erase_eq_sum_offDiag R

private lemma card_univ_erase_fin {n : ℕ} (i : Fin n) :
    ((Finset.univ : Finset (Fin n)).erase i).card = n - 1 := by
  simp [Finset.card_erase_of_mem]

private lemma card_univ_offDiag_cast {n : ℕ} :
    (((Finset.univ : Finset (Fin n)).offDiag).card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
  rcases Nat.eq_zero_or_pos n with rfl | _
  · simp
  · rw [Nat.cast_sub (Nat.le_mul_self n), Nat.cast_mul]; ring

/-- The off-diagonal sum of the identity matrix vanishes. -/
@[simp, grind =]
theorem offDiagSum_one {n : ℕ} : offDiagSum (1 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  rw [offDiagSum_def]
  exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦
    Matrix.one_apply_ne (Finset.ne_of_mem_erase hj).symm

/-- Closed form $\sum_{i \neq j} M_n(\rho)_{ij} = n(n - 1)\rho$ for the equicorrelation matrix. -/
@[simp, grind =]
theorem offDiagSum_equicorrMatrix (n : ℕ) (ρ : ℝ) :
    offDiagSum (equicorrMatrix n ρ) = (n : ℝ) * ((n : ℝ) - 1) * ρ := by
  rw [offDiagSum_eq_sum_offDiag]
  have hcongr : ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, equicorrMatrix n ρ p.1 p.2 =
      ∑ _p ∈ (Finset.univ : Finset (Fin n)).offDiag, ρ :=
    Finset.sum_congr rfl fun p hp ↦
      equicorrMatrix_apply_of_ne ρ (Finset.mem_offDiag.mp hp).2.2
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_univ_offDiag_cast]

/-- Mean off-diagonal correlation $\bar{\rho} = \frac{1}{n(n-1)} \sum_{i \neq j} R_{ij}$. -/
noncomputable def meanCorr {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  offDiagSum R / ((n : ℝ) * ((n : ℝ) - 1))

/-- Definitional unfolding of `meanCorr`. -/
theorem meanCorr_def {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    meanCorr R = offDiagSum R / ((n : ℝ) * ((n : ℝ) - 1)) := by
  rfl

/-- Mean absolute off-diagonal correlation $\frac{1}{n(n-1)} \sum_{i \neq j} |R_{ij}|$. -/
noncomputable def meanAbsCorr {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |R i j|) / ((n : ℝ) * ((n : ℝ) - 1))

/-- Definitional unfolding of `meanAbsCorr`. -/
theorem meanAbsCorr_def {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    meanAbsCorr R =
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |R i j|) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  rfl

/-- Mean squared off-diagonal correlation $\frac{1}{n(n-1)} \sum_{i \neq j} R_{ij}^2$. -/
noncomputable def meanSqCorr {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (R i j) ^ 2) / ((n : ℝ) * ((n : ℝ) - 1))

/-- Definitional unfolding of `meanSqCorr`. -/
theorem meanSqCorr_def {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    meanSqCorr R =
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (R i j) ^ 2) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  rfl

/-- Root mean square (RMS) of the off-diagonal correlations
$\sqrt{\frac{1}{n(n-1)} \sum_{i \neq j} R_{ij}^2}$. -/
noncomputable def rmsCorr {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.sqrt (meanSqCorr R)

/-- Definitional unfolding of `rmsCorr`. -/
theorem rmsCorr_def {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    rmsCorr R = Real.sqrt (meanSqCorr R) := by
  rfl

/-- Maximum absolute off-diagonal entry $\max_{i \neq j} |R_{ij}|$ (equal to $0$ when $n \le 1$,
where there are no off-diagonal index pairs). -/
noncomputable def maxOffDiagAbs {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ((Finset.sup (Finset.univ : Finset (Fin n)).offDiag
    (fun p : Fin n × Fin n ↦ (⟨|R p.1 p.2|, abs_nonneg _⟩ : ℝ≥0)) : ℝ≥0) : ℝ)

/-- Definitional unfolding of `maxOffDiagAbs`. -/
theorem maxOffDiagAbs_def {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    maxOffDiagAbs R =
      ((Finset.sup (Finset.univ : Finset (Fin n)).offDiag
        (fun p : Fin n × Fin n ↦ (⟨|R p.1 p.2|, abs_nonneg _⟩ : ℝ≥0)) : ℝ≥0) : ℝ) := by
  rfl

/-- `maxOffDiagAbs` is always nonnegative. -/
theorem maxOffDiagAbs_nonneg {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ maxOffDiagAbs R := by
  rw [maxOffDiagAbs_def]
  exact NNReal.coe_nonneg _

/-- Upper-bound characterization of `maxOffDiagAbs`: for $B \ge 0$, every off-diagonal entry has
modulus at most $B$ if and only if `maxOffDiagAbs R ≤ B`. -/
theorem maxOffDiagAbs_le_iff {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} {B : ℝ} (hB : 0 ≤ B) :
    maxOffDiagAbs R ≤ B ↔ ∀ i j : Fin n, i ≠ j → |R i j| ≤ B := by
  have h1 : maxOffDiagAbs R ≤ B ↔
      Finset.sup (Finset.univ : Finset (Fin n)).offDiag
        (fun p : Fin n × Fin n ↦ (⟨|R p.1 p.2|, abs_nonneg _⟩ : ℝ≥0)) ≤ ⟨B, hB⟩ := by
    rw [maxOffDiagAbs_def]
    exact NNReal.coe_le_coe (r₂ := ⟨B, hB⟩)
  exact h1.trans (Finset.sup_le_iff.trans
    ⟨fun h i j hij ↦ NNReal.coe_le_coe.mp
        (h (i, j) (Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩)),
      fun h p hp ↦ NNReal.coe_le_coe.mp (h p.1 p.2 (Finset.mem_offDiag.mp hp).2.2)⟩)

/-- Every off-diagonal entry satisfies $|R_{ij}| \le \mathrm{maxOffDiagAbs}(R)$. -/
theorem abs_apply_le_maxOffDiagAbs {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n}
    (hij : i ≠ j) : |R i j| ≤ maxOffDiagAbs R :=
  (maxOffDiagAbs_le_iff (maxOffDiagAbs_nonneg R)).mp le_rfl i j hij

/-- When $n \le 1$, there are no off-diagonal pairs and `maxOffDiagAbs R = 0`. -/
theorem maxOffDiagAbs_of_le_one {n : ℕ} (hn : n ≤ 1) (R : Matrix (Fin n) (Fin n) ℝ) :
    maxOffDiagAbs R = 0 := by
  refine le_antisymm ((maxOffDiagAbs_le_iff le_rfl).mpr fun i j hij ↦ ?_) (maxOffDiagAbs_nonneg R)
  exact (hij (Fin.ext (by omega))).elim

/-- For any correlation matrix $R$, `maxOffDiagAbs R ≤ 1`. -/
theorem maxOffDiagAbs_le_one_of_isCorrelationMatrix {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : IsCorrelationMatrix R) : maxOffDiagAbs R ≤ 1 :=
  (maxOffDiagAbs_le_iff zero_le_one).mpr fun i j _ ↦ hR.abs_le_one i j

private lemma nat_pair_count_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < (n : ℝ) * ((n : ℝ) - 1) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

private lemma nat_pair_count_eq_zero_of_le_one {n : ℕ} (hn : n ≤ 1) :
    (n : ℝ) * ((n : ℝ) - 1) = 0 := by
  interval_cases n <;> norm_num

/-- Recovering `offDiagSum R` from `meanCorr R` for $n \ge 2$. -/
theorem offDiagSum_eq_mul_meanCorr {n : ℕ} (hn : 2 ≤ n) (R : Matrix (Fin n) (Fin n) ℝ) :
    offDiagSum R = (n : ℝ) * ((n : ℝ) - 1) * meanCorr R := by
  rw [meanCorr_def, mul_div_cancel₀ _ (nat_pair_count_pos hn).ne']

/-- Mean off-diagonal correlation of the identity matrix vanishes. -/
@[simp, grind =]
theorem meanCorr_one {n : ℕ} : meanCorr (1 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  simp [meanCorr_def]

/-- Mean absolute off-diagonal correlation of the identity matrix vanishes. -/
@[simp, grind =]
theorem meanAbsCorr_one {n : ℕ} : meanAbsCorr (1 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  rw [meanAbsCorr_def]
  have hzero : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      |(1 : Matrix (Fin n) (Fin n) ℝ) i j|) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ by
      simp [Matrix.one_apply_ne (Finset.ne_of_mem_erase hj).symm]
  rw [hzero, zero_div]

/-- Mean squared off-diagonal correlation of the identity matrix vanishes. -/
@[simp, grind =]
theorem meanSqCorr_one {n : ℕ} : meanSqCorr (1 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  rw [meanSqCorr_def]
  have hzero : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      ((1 : Matrix (Fin n) (Fin n) ℝ) i j) ^ 2) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ by
      simp [Matrix.one_apply_ne (Finset.ne_of_mem_erase hj).symm]
  rw [hzero, zero_div]

/-- Root mean square correlation of the identity matrix vanishes. -/
@[simp, grind =]
theorem rmsCorr_one {n : ℕ} : rmsCorr (1 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  simp [rmsCorr_def]

/-- Maximum off-diagonal entry of the identity matrix vanishes. -/
@[simp, grind =]
theorem maxOffDiagAbs_one {n : ℕ} : maxOffDiagAbs (1 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  refine le_antisymm ((maxOffDiagAbs_le_iff le_rfl).mpr fun i j hij ↦ ?_) (maxOffDiagAbs_nonneg _)
  simp [Matrix.one_apply_ne hij]

/-- For $n \ge 2$, the mean correlation of $M_n(\rho)$ is $\rho$. -/
@[simp, grind =]
theorem meanCorr_equicorrMatrix {n : ℕ} (hn : 2 ≤ n) (ρ : ℝ) :
    meanCorr (equicorrMatrix n ρ) = ρ := by
  rw [meanCorr_def, offDiagSum_equicorrMatrix, mul_div_cancel_left₀ _ (nat_pair_count_pos hn).ne']

/-- For $n \ge 2$, the mean absolute correlation of $M_n(\rho)$ is $|\rho|$. -/
@[simp, grind =]
theorem meanAbsCorr_equicorrMatrix {n : ℕ} (hn : 2 ≤ n) (ρ : ℝ) :
    meanAbsCorr (equicorrMatrix n ρ) = |ρ| := by
  rw [meanAbsCorr_def, sum_univ_erase_eq_sum_offDiag]
  have hcongr : ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, |equicorrMatrix n ρ p.1 p.2| =
      ∑ _p ∈ (Finset.univ : Finset (Fin n)).offDiag, |ρ| :=
    Finset.sum_congr rfl fun p hp ↦ by
      rw [equicorrMatrix_apply_of_ne ρ (Finset.mem_offDiag.mp hp).2.2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_univ_offDiag_cast,
    mul_div_cancel_left₀ _ (nat_pair_count_pos hn).ne']

/-- For $n \ge 2$, the mean squared correlation of $M_n(\rho)$ is $\rho^2$. -/
@[simp, grind =]
theorem meanSqCorr_equicorrMatrix {n : ℕ} (hn : 2 ≤ n) (ρ : ℝ) :
    meanSqCorr (equicorrMatrix n ρ) = ρ ^ 2 := by
  rw [meanSqCorr_def, sum_univ_erase_eq_sum_offDiag]
  have hcongr : ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, (equicorrMatrix n ρ p.1 p.2) ^ 2 =
      ∑ _p ∈ (Finset.univ : Finset (Fin n)).offDiag, ρ ^ 2 :=
    Finset.sum_congr rfl fun p hp ↦ by
      rw [equicorrMatrix_apply_of_ne ρ (Finset.mem_offDiag.mp hp).2.2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_univ_offDiag_cast,
    mul_div_cancel_left₀ _ (nat_pair_count_pos hn).ne']

/-- For $n \ge 2$, the RMS correlation of $M_n(\rho)$ is $|\rho|$. -/
@[simp, grind =]
theorem rmsCorr_equicorrMatrix {n : ℕ} (hn : 2 ≤ n) (ρ : ℝ) :
    rmsCorr (equicorrMatrix n ρ) = |ρ| := by
  rw [rmsCorr_def, meanSqCorr_equicorrMatrix hn, Real.sqrt_sq_eq_abs]

/-- For $n \ge 2$, the maximum absolute off-diagonal entry of $M_n(\rho)$ is $|\rho|$. -/
@[simp, grind =]
theorem maxOffDiagAbs_equicorrMatrix {n : ℕ} (hn : 2 ≤ n) (ρ : ℝ) :
    maxOffDiagAbs (equicorrMatrix n ρ) = |ρ| := by
  refine le_antisymm ((maxOffDiagAbs_le_iff (abs_nonneg ρ)).mpr fun i j hij ↦ ?_) ?_
  · rw [equicorrMatrix_apply_of_ne ρ hij]
  · let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    have hne : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
    have hle := abs_apply_le_maxOffDiagAbs (equicorrMatrix n ρ) hne
    rwa [equicorrMatrix_apply_of_ne ρ hne] at hle

/-- `meanAbsCorr` is always nonnegative. -/
theorem meanAbsCorr_nonneg {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ meanAbsCorr R := by
  by_cases hn : 2 ≤ n
  · exact div_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (nat_pair_count_pos hn).le
  · rw [meanAbsCorr_def, nat_pair_count_eq_zero_of_le_one (by omega), div_zero]

/-- `meanSqCorr` is always nonnegative. -/
theorem meanSqCorr_nonneg {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ meanSqCorr R := by
  by_cases hn : 2 ≤ n
  · exact div_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (nat_pair_count_pos hn).le
  · rw [meanSqCorr_def, nat_pair_count_eq_zero_of_le_one (by omega), div_zero]

/-- `rmsCorr` is always nonnegative. -/
theorem rmsCorr_nonneg {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ rmsCorr R := by
  rw [rmsCorr_def]
  exact Real.sqrt_nonneg _

/-- Triangle inequality $|\bar{\rho}| \le \mathrm{meanAbsCorr}(R)$ between mean correlation and
mean absolute correlation. -/
theorem abs_meanCorr_le_meanAbsCorr {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    |meanCorr R| ≤ meanAbsCorr R := by
  by_cases hn : 2 ≤ n
  · have hpos := nat_pair_count_pos hn
    rw [meanCorr_def, meanAbsCorr_def, abs_div, abs_of_pos hpos]
    refine div_le_div_of_nonneg_right ?_ hpos.le
    rw [offDiagSum_def]
    calc
      |∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, R i j|
        ≤ ∑ i : Fin n, |∑ j ∈ Finset.univ.erase i, R i j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |R i j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
  · have hz := nat_pair_count_eq_zero_of_le_one (by omega : n ≤ 1)
    simp [meanCorr_def, meanAbsCorr_def, hz]

/-- The mean absolute off-diagonal correlation never exceeds `maxOffDiagAbs`. -/
theorem meanAbsCorr_le_maxOffDiagAbs {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    meanAbsCorr R ≤ maxOffDiagAbs R := by
  by_cases hn : 2 ≤ n
  · have hpos := nat_pair_count_pos hn
    rw [meanAbsCorr_def, sum_univ_erase_eq_sum_offDiag, div_le_iff₀ hpos]
    calc
      ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, |R p.1 p.2|
        ≤ ∑ _p ∈ (Finset.univ : Finset (Fin n)).offDiag, maxOffDiagAbs R :=
        Finset.sum_le_sum fun p hp ↦
          abs_apply_le_maxOffDiagAbs R (Finset.mem_offDiag.mp hp).2.2
      _ = maxOffDiagAbs R * ((n : ℝ) * ((n : ℝ) - 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul, card_univ_offDiag_cast, mul_comm]
  · rw [meanAbsCorr_def, nat_pair_count_eq_zero_of_le_one (by omega), div_zero]
    exact maxOffDiagAbs_nonneg R

/-- The mean squared off-diagonal correlation never exceeds `maxOffDiagAbs R ^ 2`. -/
theorem meanSqCorr_le_sq_maxOffDiagAbs {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    meanSqCorr R ≤ maxOffDiagAbs R ^ 2 := by
  by_cases hn : 2 ≤ n
  · have hpos := nat_pair_count_pos hn
    rw [meanSqCorr_def, sum_univ_erase_eq_sum_offDiag, div_le_iff₀ hpos]
    calc
      ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, (R p.1 p.2) ^ 2
        ≤ ∑ _p ∈ (Finset.univ : Finset (Fin n)).offDiag, maxOffDiagAbs R ^ 2 :=
        Finset.sum_le_sum fun p hp ↦ by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (abs_apply_le_maxOffDiagAbs R (Finset.mem_offDiag.mp hp).2.2) 2
      _ = maxOffDiagAbs R ^ 2 * ((n : ℝ) * ((n : ℝ) - 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul, card_univ_offDiag_cast, mul_comm]
  · rw [meanSqCorr_def, nat_pair_count_eq_zero_of_le_one (by omega), div_zero]
    exact sq_nonneg _

/-- The RMS off-diagonal correlation never exceeds `maxOffDiagAbs`. -/
theorem rmsCorr_le_maxOffDiagAbs {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    rmsCorr R ≤ maxOffDiagAbs R := by
  rw [rmsCorr_def, ← Real.sqrt_sq (maxOffDiagAbs_nonneg R)]
  exact Real.sqrt_le_sqrt (meanSqCorr_le_sq_maxOffDiagAbs R)

/-- Cauchy–Schwarz comparison `meanAbsCorr R ≤ rmsCorr R` between mean absolute and RMS
off-diagonal correlations. -/
theorem meanAbsCorr_le_rmsCorr {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    meanAbsCorr R ≤ rmsCorr R := by
  by_cases hn : 2 ≤ n
  · have hpos := nat_pair_count_pos hn
    rw [rmsCorr_def, ← Real.sqrt_sq (meanAbsCorr_nonneg R)]
    refine Real.sqrt_le_sqrt ?_
    rw [meanAbsCorr_def, meanSqCorr_def, sum_univ_erase_eq_sum_offDiag,
      sum_univ_erase_eq_sum_offDiag, div_pow]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq ((Finset.univ : Finset (Fin n)).offDiag)
      (fun p ↦ |R p.1 p.2|) (fun _ ↦ (1 : ℝ))
    simp only [mul_one, sq_abs, one_pow, Finset.sum_const, nsmul_eq_mul,
      card_univ_offDiag_cast] at hcs
    rw [div_le_div_iff₀ (sq_pos_of_pos hpos) hpos]
    nlinarith
  · have hz := nat_pair_count_eq_zero_of_le_one (by omega : n ≤ 1)
    simp [meanAbsCorr_def, rmsCorr_def, meanSqCorr_def, hz]

/-- A sequence of correlation matrices $(R_n)_{n \in \mathbb{N}}$ is in the *nearly independent
setup* with exponent $\beta$ if every $R_n$ is a correlation matrix, $\beta > 0$, and
$\max_{i \neq j} |(R_n)_{ij}| = O(n^{-\beta})$ as $n \to \infty$. -/
def IsNearlyIndependentSeq (R : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ) (β : ℝ) : Prop :=
  (∀ n, IsCorrelationMatrix (R n)) ∧ 0 < β ∧
    Asymptotics.IsBigO Filter.atTop (fun n : ℕ ↦ maxOffDiagAbs (R n))
      (fun n : ℕ ↦ (n : ℝ) ^ (-β))

/-- Definitional unfolding of `IsNearlyIndependentSeq`. -/
theorem isNearlyIndependentSeq_def (R : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ) (β : ℝ) :
    IsNearlyIndependentSeq R β =
      ((∀ n, IsCorrelationMatrix (R n)) ∧ 0 < β ∧
        Asymptotics.IsBigO Filter.atTop (fun n : ℕ ↦ maxOffDiagAbs (R n))
          (fun n : ℕ ↦ (n : ℝ) ^ (-β))) := by
  rfl

/-- Characterization of `IsNearlyIndependentSeq`. -/
@[grind =]
theorem isNearlyIndependentSeq_iff {R : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {β : ℝ} :
    IsNearlyIndependentSeq R β ↔
      (∀ n, IsCorrelationMatrix (R n)) ∧ 0 < β ∧
        Asymptotics.IsBigO Filter.atTop (fun n : ℕ ↦ maxOffDiagAbs (R n))
          (fun n : ℕ ↦ (n : ℝ) ^ (-β)) := by
  rfl

/-- Each matrix in a nearly independent sequence is a correlation matrix. -/
theorem IsNearlyIndependentSeq.isCorrelationMatrix {R : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    {β : ℝ} (h : IsNearlyIndependentSeq R β) (n : ℕ) : IsCorrelationMatrix (R n) := by
  exact h.1 n

/-- The decay exponent $\beta$ in `IsNearlyIndependentSeq` is strictly positive. -/
theorem IsNearlyIndependentSeq.beta_pos {R : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    {β : ℝ} (h : IsNearlyIndependentSeq R β) : 0 < β := by
  exact h.2.1

/-- Asymptotic bound $\max_{i \neq j} |(R_n)_{ij}| = O(n^{-\beta})$ for a nearly independent
sequence. -/
theorem IsNearlyIndependentSeq.isBigO_maxOffDiagAbs {R : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    {β : ℝ} (h : IsNearlyIndependentSeq R β) :
    Asymptotics.IsBigO Filter.atTop (fun n : ℕ ↦ maxOffDiagAbs (R n))
      (fun n : ℕ ↦ (n : ℝ) ^ (-β)) := by
  exact h.2.2

/-- Under `IsNearlyIndependentSeq R β`, the mean absolute correlation satisfies
$\mathrm{meanAbsCorr}(R_n) = O(n^{-\beta})$. -/
theorem IsNearlyIndependentSeq.isBigO_meanAbsCorr {R : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    {β : ℝ} (h : IsNearlyIndependentSeq R β) :
    Asymptotics.IsBigO Filter.atTop (fun n : ℕ ↦ meanAbsCorr (R n)) (fun n : ℕ ↦ (n : ℝ) ^ (-β)) :=
  (Asymptotics.isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall fun n ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (meanAbsCorr_nonneg (R n)),
      abs_of_nonneg (maxOffDiagAbs_nonneg (R n)), one_mul]
    exact meanAbsCorr_le_maxOffDiagAbs (R n)⟩).trans h.isBigO_maxOffDiagAbs

/-- Under `IsNearlyIndependentSeq R β`, the mean correlation satisfies
$\bar{\rho}_n = O(n^{-\beta})$. -/
theorem IsNearlyIndependentSeq.isBigO_meanCorr {R : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    {β : ℝ} (h : IsNearlyIndependentSeq R β) :
    Asymptotics.IsBigO Filter.atTop (fun n : ℕ ↦ meanCorr (R n)) (fun n : ℕ ↦ (n : ℝ) ^ (-β)) :=
  (Asymptotics.isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall fun n ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (maxOffDiagAbs_nonneg (R n)), one_mul]
    exact (abs_meanCorr_le_meanAbsCorr (R n)).trans (meanAbsCorr_le_maxOffDiagAbs (R n))⟩).trans
    h.isBigO_maxOffDiagAbs

/-- Under `IsNearlyIndependentSeq R β`, the RMS correlation satisfies
$\mathrm{rmsCorr}(R_n) = O(n^{-\beta})$. -/
theorem IsNearlyIndependentSeq.isBigO_rmsCorr {R : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    {β : ℝ} (h : IsNearlyIndependentSeq R β) :
    Asymptotics.IsBigO Filter.atTop (fun n : ℕ ↦ rmsCorr (R n)) (fun n : ℕ ↦ (n : ℝ) ^ (-β)) :=
  (Asymptotics.isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall fun n ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (rmsCorr_nonneg (R n)),
      abs_of_nonneg (maxOffDiagAbs_nonneg (R n)), one_mul]
    exact rmsCorr_le_maxOffDiagAbs (R n)⟩).trans h.isBigO_maxOffDiagAbs

/-- The sequence of identity matrices satisfies `IsNearlyIndependentSeq` for every $\beta > 0$. -/
theorem isNearlyIndependentSeq_one {β : ℝ} (hβ : 0 < β) :
    IsNearlyIndependentSeq (fun n ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) β := by
  refine ⟨fun _ ↦ isCorrelationMatrix_one, hβ, ?_⟩
  simpa only [maxOffDiagAbs_one] using
    (Asymptotics.isBigO_zero (fun n : ℕ ↦ (n : ℝ) ^ (-β)) Filter.atTop)

/-- Non-degenerate intended-domain witness: the equicorrelation sequence
$M_n((n + 1)^{-\beta})$ with strictly positive decaying off-diagonal correlations satisfies
`IsNearlyIndependentSeq` for every $\beta > 0$. -/
theorem isNearlyIndependentSeq_equicorrMatrix_rpow {β : ℝ} (hβ : 0 < β) :
    IsNearlyIndependentSeq (fun n ↦ equicorrMatrix n (((n : ℝ) + 1) ^ (-β))) β := by
  refine ⟨fun n ↦ isCorrelationMatrix_equicorrMatrix_of_nonneg (by positivity) ?_, hβ, ?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
  · refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hpos : 0 ≤ ((n : ℝ) + 1) ^ (-β) := by positivity
    rw [maxOffDiagAbs_equicorrMatrix hn, abs_of_nonneg hpos, Real.norm_of_nonneg hpos,
      Real.norm_of_nonneg (by positivity), one_mul]
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    exact Real.rpow_le_rpow_of_nonpos hn_pos (by linarith) (by linarith)

/-! ### 3. Family-Wise Error Rate, Independence Formula, and Bonferroni Thresholds -/

noncomputable section

/-- The family-wise error rate $\mathrm{FWER}(R, c) = \mathbb{P}(\exists i,\, X_i > c)$ for a
centered multivariate normal vector $X \sim \mathcal{N}(0, R)$ under common one-sided critical
threshold $c$. -/
def fwer {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) : ℝ :=
  (ProbabilityTheory.multivariateGaussian 0 R).real {x | ∃ i : Fin n, c < x i}

/-- Definitional unfolding of `fwer`. -/
theorem fwer_def {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    fwer R c = (ProbabilityTheory.multivariateGaussian 0 R).real {x | ∃ i : Fin n, c < x i} := by
  rfl

private lemma measurableSet_coord_gt {n : ℕ} (i : Fin n) (c : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin n) | c < x i} :=
  measurableSet_Ioi.preimage (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable

private lemma measurableSet_exists_coord_gt {n : ℕ} (c : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin n) | ∃ i : Fin n, c < x i} := by
  have heq : {x : EuclideanSpace ℝ (Fin n) | ∃ i : Fin n, c < x i} =
      ⋃ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | c < x i} := by ext x; simp
  rw [heq]
  exact MeasurableSet.iUnion fun i ↦ measurableSet_coord_gt i c

private lemma measurableSet_forall_coord_le {n : ℕ} (c : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ≤ c} := by
  have heq : {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ≤ c} =
      ({x : EuclideanSpace ℝ (Fin n) | ∃ i : Fin n, c < x i})ᶜ := by ext x; simp
  rw [heq]
  exact (measurableSet_exists_coord_gt c).compl

private lemma probReal_le_one_aux {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (s : Set Ω) : μ.real s ≤ 1 := by
  have h := measureReal_mono (Set.subset_univ s) (measure_ne_top μ Set.univ)
  rwa [probReal_univ] at h

/-- In zero dimensions ($n = 0$), the rejection union is empty and $\mathrm{FWER}$ vanishes. -/
@[simp, grind =]
theorem fwer_zero_dim (R : Matrix (Fin 0) (Fin 0) ℝ) (c : ℝ) : fwer R c = 0 := by
  simp [fwer_def]

/-- $\mathrm{FWER}(R, c)$ is always nonnegative. -/
theorem fwer_nonneg {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) : 0 ≤ fwer R c := by
  rw [fwer_def]
  exact measureReal_nonneg

/-- $\mathrm{FWER}(R, c)$ never exceeds $1$. -/
theorem fwer_le_one {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) : fwer R c ≤ 1 := by
  rw [fwer_def]
  exact probReal_le_one_aux _ _

/-- Complementary orthant representation $1 - \mathrm{FWER}(R, c) =
\mathbb{P}(\forall i,\, X_i \le c)$. -/
theorem one_sub_fwer_eq_forall_le {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    1 - fwer R c =
      (ProbabilityTheory.multivariateGaussian 0 R).real {x | ∀ i : Fin n, x i ≤ c} := by
  let μ := ProbabilityTheory.multivariateGaussian 0 R
  have hcompl : {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ≤ c} =
      ({x : EuclideanSpace ℝ (Fin n) | ∃ i : Fin n, c < x i})ᶜ := by ext x; simp
  have hadd := measureReal_add_measureReal_compl (μ := μ) (measurableSet_exists_coord_gt c)
  rw [probReal_univ] at hadd
  rw [fwer_def, hcompl]
  linarith

/-- Complementary orthant formula $\mathrm{FWER}(R, c) =
1 - \mathbb{P}(\forall i,\, X_i \le c)$. -/
theorem fwer_eq_one_sub_forall_le {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    fwer R c =
      1 - (ProbabilityTheory.multivariateGaussian 0 R).real {x | ∀ i : Fin n, x i ≤ c} := by
  linarith [one_sub_fwer_eq_forall_le R c]

/-- $\mathrm{FWER}(R, c)$ is antitone in the threshold $c$. -/
theorem fwer_antitone {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) : Antitone (fwer R) := by
  intro c₁ c₂ hc
  rw [fwer_def, fwer_def]
  exact measureReal_mono (fun _ ⟨i, hi⟩ ↦ ⟨i, lt_of_le_of_lt hc hi⟩) (measure_ne_top _ _)

/-- Random-vector law bridge: if $X$ has law $\mathcal{N}(0, R)$ under $P$, then
$P(\exists i,\, X_i > c) = \mathrm{FWER}(R, c)$. -/
theorem fwer_eq_measureReal_of_hasLaw {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin n)} {R : Matrix (Fin n) (Fin n) ℝ}
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.multivariateGaussian 0 R) P) (c : ℝ) :
    P.real {ω | ∃ i : Fin n, c < X ω i} = fwer R c := by
  rw [fwer_def]
  exact hX.measureReal_eq (measurableSet_exists_coord_gt c)

private lemma measurePreserving_coord_multivariateGaussian {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : IsCorrelationMatrix R) (i : Fin n) :
    MeasurePreserving (fun x : EuclideanSpace ℝ (Fin n) ↦ x i)
      (ProbabilityTheory.multivariateGaussian 0 R) (ProbabilityTheory.gaussianReal 0 1) := by
  simpa [hR.diag_eq_one i] using
    ProbabilityTheory.measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin n))) hR.posSemidef (i := i)

/-- Canonical multiple-testing bridge: under the coordinate-wise standard normal null family
$H_i = \{\mu \mid (\mathrm{proj}_i)_* \mu = \mathcal{N}(0, 1)\}$ and one-sided rejection rule
$\widehat{S}(x) = \{i \mid x_i > c\}$, $\mathrm{FWER}(R, c)$ coincides with
`Statistics.fwer H (ProbabilityTheory.multivariateGaussian 0 R) Shat` for every correlation
matrix $R$. -/
theorem fwer_eq_statistics_fwer {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : IsCorrelationMatrix R) (c : ℝ) :
    let H : Fin n → Set (Measure (EuclideanSpace ℝ (Fin n))) :=
      fun i ↦ {μ | μ.map (fun x ↦ x i) = ProbabilityTheory.gaussianReal 0 1}
    let Shat : EuclideanSpace ℝ (Fin n) → Finset (Fin n) :=
      fun x ↦ Finset.univ.filter fun i ↦ c < x i
    fwer R c = Statistics.fwer H (ProbabilityTheory.multivariateGaussian 0 R) Shat := by
  intro H Shat
  have hnull : PaperLib.Statistics.trueNulls H (ProbabilityTheory.multivariateGaussian 0 R) =
    Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro i
    rw [PaperLib.Statistics.mem_trueNulls_iff]
    exact (measurePreserving_coord_multivariateGaussian hR i).map_eq
  rw [Statistics.fwer_eq_measureReal_nonempty_of_trueNulls_eq_univ H
    (ProbabilityTheory.multivariateGaussian 0 R) Shat hnull, fwer_def]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, Shat, Finset.filter_nonempty_iff, Finset.mem_univ, true_and]

/-- Marginal upper-tail identity: for any correlation matrix $R$ and coordinate $i$,
$\mathbb{P}(X_i > c) = Q(c)$ under $X \sim \mathcal{N}(0, R)$. -/
theorem measureReal_coord_gt_eq_gaussianQ {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : IsCorrelationMatrix R) (i : Fin n) (c : ℝ) :
    (ProbabilityTheory.multivariateGaussian 0 R).real {x | c < x i} =
      ProbabilityTheory.gaussianQ c := by
  have hmp := measurePreserving_coord_multivariateGaussian hR i
  have hpre : {x : EuclideanSpace ℝ (Fin n) | c < x i} =
      (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹' Set.Ioi c := rfl
  rw [hpre, MeasureTheory.measureReal_def,
    hmp.measure_preimage measurableSet_Ioi.nullMeasurableSet,
    ← MeasureTheory.measureReal_def, ← ProbabilityTheory.gaussianQ_eq_measureReal_Ioi]

private lemma gaussianReal_zero_one_measureReal_Iic (c : ℝ) :
    (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic c) =
      1 - ProbabilityTheory.gaussianQ c := by
  have hadd := measureReal_add_measureReal_compl
    (μ := ProbabilityTheory.gaussianReal 0 1) (s := Set.Ioi c) measurableSet_Ioi
  rw [probReal_univ, Set.compl_Ioi, ← ProbabilityTheory.gaussianQ_eq_measureReal_Ioi] at hadd
  linarith

/-- Exact independence formula $\mathrm{FWER}(I_n, c) = 1 - (1 - Q(c))^n$. -/
@[simp, grind =]
theorem fwer_one {n : ℕ} (c : ℝ) :
    fwer (1 : Matrix (Fin n) (Fin n) ℝ) c =
      1 - (1 - ProbabilityTheory.gaussianQ c) ^ n := by
  rw [fwer_eq_one_sub_forall_le, ProbabilityTheory.multivariateGaussian_zero_one,
    ← ProbabilityTheory.map_pi_eq_stdGaussian]
  congr 1
  rw [MeasureTheory.map_measureReal_apply (by fun_prop) (measurableSet_forall_coord_le c)]
  have hpre : WithLp.toLp 2 ⁻¹' {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ≤ c} =
      Set.univ.pi (fun _ : Fin n ↦ Set.Iic c) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Iic,
      forall_const]
  rw [hpre, MeasureTheory.measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← MeasureTheory.measureReal_def, gaussianReal_zero_one_measureReal_Iic]

/-- If $n Q(c_n) \to \alpha$ as $n \to \infty$, then $\alpha \ge 0$. -/
theorem nonneg_of_tendsto_mul_gaussianQ {c : ℕ → ℝ} {α : ℝ}
    (hc : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ProbabilityTheory.gaussianQ (c n))
      Filter.atTop (nhds α)) : 0 ≤ α :=
  ge_of_tendsto' hc fun n ↦
    mul_nonneg (Nat.cast_nonneg n) (ProbabilityTheory.gaussianQ_nonneg (c n))

/-- If $n Q(c_n) \to \alpha$, then $Q(c_n) \to 0$ as $n \to \infty$. -/
theorem tendsto_gaussianQ_zero_of_tendsto_mul {c : ℕ → ℝ} {α : ℝ}
    (hc : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ProbabilityTheory.gaussianQ (c n))
      Filter.atTop (nhds α)) :
    Filter.Tendsto (fun n : ℕ ↦ ProbabilityTheory.gaussianQ (c n))
      Filter.atTop (nhds 0) := by
  have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hprod := hc.mul hinv
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]

/-- Any threshold sequence $(c_n)$ whose Gaussian upper tail tends to $0$ satisfies
$c_n \to +\infty$. -/
theorem tendsto_atTop_of_tendsto_gaussianQ_zero {c : ℕ → ℝ}
    (hc : Filter.Tendsto (fun n : ℕ ↦ ProbabilityTheory.gaussianQ (c n))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto c Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  filter_upwards [hc.eventually (gt_mem_nhds (ProbabilityTheory.gaussianQ_pos B))] with n hn
  by_contra hnot
  exact not_lt_of_ge
    (ProbabilityTheory.strictAnti_gaussianQ.antitone (le_of_not_ge hnot)) hn

/-- Limiting independence $\mathrm{FWER}$: whenever $n Q(c_n) \to \alpha$ as $n \to \infty$,
$\mathrm{FWER}(I_n, c_n) = 1 - (1 - Q(c_n))^n \to 1 - e^{-\alpha}$. -/
theorem tendsto_fwer_one {c : ℕ → ℝ} {α : ℝ}
    (hc : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ProbabilityTheory.gaussianQ (c n))
      Filter.atTop (nhds α)) :
    Filter.Tendsto (fun n : ℕ ↦ fwer (1 : Matrix (Fin n) (Fin n) ℝ) (c n))
      Filter.atTop (nhds (1 - Real.exp (-α))) := by
  simp only [fwer_one]
  refine tendsto_const_nhds.sub ?_
  have hderiv : HasDerivAt (fun u : ℝ ↦ Real.log (1 - u)) (-1) 0 := by
    have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u) (0 - 1) 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id' (0 : ℝ))
    exact ((Real.hasDerivAt_log (by norm_num)).comp 0 hsub).congr_deriv (by ring)
  have hslope : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log (1 - t))
      (nhdsWithin 0 {0}ᶜ) (nhds (-1)) :=
    (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).congr'
      (Filter.Eventually.of_forall fun t ↦ by simp [smul_eq_mul])
  have hp_nhdsWithin : Filter.Tendsto (fun n ↦ ProbabilityTheory.gaussianQ (c n))
      Filter.atTop (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_gaussianQ_zero_of_tendsto_mul hc,
      Filter.Eventually.of_forall fun n ↦
        Set.mem_compl_singleton_iff.mpr (ProbabilityTheory.gaussianQ_pos (c n)).ne'⟩
  have hlog_lim : Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ) * Real.log (1 - ProbabilityTheory.gaussianQ (c n)))
      Filter.atTop (nhds (-α)) := by
    have hmul := hc.mul (hslope.comp hp_nhdsWithin)
    rw [mul_neg_one] at hmul
    refine hmul.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
    dsimp only [Function.comp_apply]
    have hne : ProbabilityTheory.gaussianQ (c n) ≠ 0 := (ProbabilityTheory.gaussianQ_pos (c n)).ne'
    field_simp [hne]
  refine ((Real.continuous_exp.tendsto (-α)).comp hlog_lim).congr'
    (Filter.Eventually.of_forall fun n ↦ ?_)
  dsimp only [Function.comp_apply]
  have h1p : 0 < 1 - ProbabilityTheory.gaussianQ (c n) :=
    sub_pos.mpr (ProbabilityTheory.gaussianQ_lt_one (c n))
  rw [← Real.log_pow, Real.exp_log (pow_pos h1p n)]

/-- The one-sided Bonferroni critical threshold $c_n(\alpha) = -z(\alpha / n)$ at nominal
family-wise significance level $\alpha$ for $n$ hypotheses, defined as the negated standard
Gaussian quantile at $\alpha / n$. -/
def bonferroniThreshold (α : ℝ) (n : ℕ) : ℝ :=
  -((ProbabilityTheory.gaussianReal 0 1).quantile (α / (n : ℝ)))

/-- Definitional unfolding of `bonferroniThreshold`. -/
theorem bonferroniThreshold_def (α : ℝ) (n : ℕ) :
    bonferroniThreshold α n =
      -((ProbabilityTheory.gaussianReal 0 1).quantile (α / (n : ℝ))) := by
  rfl

/-- Exact marginal tail evaluation $Q(c_n(\alpha)) = \alpha / n$ whenever $0 < \alpha < n$. -/
@[simp, grind =]
theorem gaussianQ_bonferroniThreshold {α : ℝ} {n : ℕ} (hα : 0 < α) (hn : α < (n : ℝ)) :
    ProbabilityTheory.gaussianQ (bonferroniThreshold α n) = α / (n : ℝ) := by
  rw [bonferroniThreshold_def]
  have hn_pos : (0 : ℝ) < n := hα.trans hn
  exact ProbabilityTheory.gaussianQ_neg_quantile_gaussianReal
    ⟨div_pos hα hn_pos, (div_lt_one hn_pos).mpr hn⟩

/-- Strict positivity $c_n(\alpha) > 0$ of the Bonferroni threshold whenever $0 < 2\alpha < n$. -/
theorem bonferroniThreshold_pos {α : ℝ} {n : ℕ} (hα : 0 < α) (hn : 2 * α < (n : ℝ)) :
    0 < bonferroniThreshold α n := by
  rw [bonferroniThreshold_def]
  have hn_pos : (0 : ℝ) < n := by linarith
  have hmem : α / (n : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    ⟨div_pos hα hn_pos, (div_lt_div_iff₀ hn_pos two_pos).mpr (by linarith)⟩
  exact neg_pos.mpr (ProbabilityTheory.quantile_gaussianReal_zero_one_lt_zero hmem)

/-- For $\alpha > 0$, the scaled marginal tail $n Q(c_n(\alpha))$ converges to $\alpha$ (and is
eventually equal to $\alpha$). -/
theorem tendsto_mul_gaussianQ_bonferroniThreshold {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ) * ProbabilityTheory.gaussianQ (bonferroniThreshold α n))
      Filter.atTop (nhds α) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop α] with n hn
  rw [gaussianQ_bonferroniThreshold hα hn, mul_div_cancel₀ α (hα.trans hn).ne']

/-- For $\alpha > 0$, the Bonferroni threshold diverges to $+\infty$ as $n \to \infty$. -/
theorem tendsto_bonferroniThreshold_atTop {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto (bonferroniThreshold α) Filter.atTop Filter.atTop :=
  tendsto_atTop_of_tendsto_gaussianQ_zero
    (tendsto_gaussianQ_zero_of_tendsto_mul (tendsto_mul_gaussianQ_bonferroniThreshold hα))

/-- Under independence, the Bonferroni procedure with nominal level $\alpha > 0$ has limiting
family-wise error rate $1 - e^{-\alpha}$. -/
theorem tendsto_fwer_one_bonferroniThreshold {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto
      (fun n : ℕ ↦ fwer (1 : Matrix (Fin n) (Fin n) ℝ) (bonferroniThreshold α n))
      Filter.atTop (nhds (1 - Real.exp (-α))) :=
  tendsto_fwer_one (tendsto_mul_gaussianQ_bonferroniThreshold hα)

/-! ### 4. Inclusion-Exclusion, Truncated Bonferroni Sums, and Double Counting -/

/-- Joint upper-tail probability $\mathbb{P}(\forall i \in S,\, X_i > c)$ for
$X \sim \mathcal{N}(0, R)$ and a finite coordinate subset $S \subseteq \{0, \dots, n - 1\}$. -/
def subsetJointTail {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (S : Finset (Fin n)) : ℝ :=
  (ProbabilityTheory.multivariateGaussian 0 R).real {x | ∀ i ∈ S, c < x i}

/-- Definitional unfolding of `subsetJointTail`. -/
theorem subsetJointTail_def {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (S : Finset (Fin n)) :
    subsetJointTail R c S =
      (ProbabilityTheory.multivariateGaussian 0 R).real {x | ∀ i ∈ S, c < x i} := by
  rfl

private lemma measurableSet_forall_mem_coord_gt {n : ℕ} (c : ℝ) (S : Finset (Fin n)) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin n) | ∀ i ∈ S, c < x i} := by
  have heq : {x : EuclideanSpace ℝ (Fin n) | ∀ i ∈ S, c < x i} =
      ⋂ i ∈ S, {x : EuclideanSpace ℝ (Fin n) | c < x i} := by ext x; simp
  rw [heq]
  exact Finset.measurableSet_biInter S fun i _ ↦ measurableSet_coord_gt i c

/-- `subsetJointTail` is nonnegative. -/
theorem subsetJointTail_nonneg {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (S : Finset (Fin n)) : 0 ≤ subsetJointTail R c S := by
  rw [subsetJointTail_def]
  exact measureReal_nonneg

/-- `subsetJointTail` never exceeds $1$. -/
theorem subsetJointTail_le_one {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (S : Finset (Fin n)) : subsetJointTail R c S ≤ 1 := by
  rw [subsetJointTail_def]
  exact probReal_le_one_aux _ _

/-- `subsetJointTail` is antitone with respect to subset inclusion. -/
theorem subsetJointTail_anti {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    {S₁ S₂ : Finset (Fin n)} (hS : S₁ ⊆ S₂) :
    subsetJointTail R c S₂ ≤ subsetJointTail R c S₁ := by
  rw [subsetJointTail_def, subsetJointTail_def]
  exact measureReal_mono (fun _ hx i hi ↦ hx i (hS hi)) (measure_ne_top _ _)

/-- On the empty subset, the joint upper-tail probability equals $1$. -/
@[simp, grind =]
theorem subsetJointTail_empty {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    subsetJointTail R c ∅ = 1 := by
  simp [subsetJointTail_def]

/-- On a singleton $\{i\}$, `subsetJointTail R c {i} = Q(c)` for any correlation matrix $R$. -/
@[grind =]
theorem subsetJointTail_singleton {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : IsCorrelationMatrix R) (c : ℝ) (i : Fin n) :
    subsetJointTail R c {i} = ProbabilityTheory.gaussianQ c := by
  have heq : {x : EuclideanSpace ℝ (Fin n) | ∀ j ∈ ({i} : Finset (Fin n)), c < x j} =
      {x : EuclideanSpace ℝ (Fin n) | c < x i} := by ext x; simp
  rw [subsetJointTail_def, heq, measureReal_coord_gt_eq_gaussianQ hR i c]

/-- Random-vector law bridge for `subsetJointTail`. -/
theorem subsetJointTail_eq_measureReal_of_hasLaw {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin n)} {R : Matrix (Fin n) (Fin n) ℝ}
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.multivariateGaussian 0 R) P)
    (c : ℝ) (S : Finset (Fin n)) :
    P.real {ω | ∀ i ∈ S, c < X ω i} = subsetJointTail R c S := by
  rw [subsetJointTail_def]
  exact hX.measureReal_eq (measurableSet_forall_mem_coord_gt c S)

/-- Coordinate extraction along `e : Fin k → Fin n` pushes $\mathcal{N}(0, R)$ forward to
$\mathcal{N}(0, R.\mathrm{submatrix}\, e\, e)$ whenever $R$ is positive semidefinite. -/
theorem measurePreserving_submatrix_multivariateGaussian {n k : ℕ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosSemidef) (e : Fin k → Fin n) :
    MeasurePreserving (fun x : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (fun j : Fin k ↦ x (e j)))
      (ProbabilityTheory.multivariateGaussian 0 R)
      (ProbabilityTheory.multivariateGaussian 0 (R.submatrix e e)) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    (EuclideanSpace.equiv (Fin k) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun j : Fin k ↦ EuclideanSpace.proj (𝕜 := ℝ) (e j))
  have hL_eq : (fun x : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (fun j : Fin k ↦ x (e j))) =
      ⇑L := by ext x j; rfl
  rw [hL_eq]
  refine ⟨L.measurable, ?_⟩
  apply ProbabilityTheory.IsGaussian.ext
  · simp only [id_eq, ProbabilityTheory.integral_id_multivariateGaussian]
    rw [ContinuousLinearMap.integral_id_map ProbabilityTheory.IsGaussian.integrable_id,
      ProbabilityTheory.integral_id_multivariateGaussian, map_zero]
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun (Fin k) ℝ).toBasis fun i j ↦ ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      ProbabilityTheory.covarianceBilin_apply_eq_cov, ProbabilityTheory.covariance_map]
    · have hcomp (r : Fin k) :
          (fun u : EuclideanSpace ℝ (Fin k) ↦
            ⟪(EuclideanSpace.basisFun (Fin k) ℝ).toBasis r, u⟫) ∘ ⇑L =
          fun x : EuclideanSpace ℝ (Fin n) ↦ x (e r) := by
        ext x; simp [L, PiLp.inner_apply]
      simp_rw [hcomp, ProbabilityTheory.covariance_eval_multivariateGaussian hR,
        ProbabilityTheory.covarianceBilin_multivariateGaussian (hR.submatrix e)]
      simp
    any_goals exact Measurable.aestronglyMeasurable (by fun_prop)
    · exact L.measurable.aemeasurable
    · exact ProbabilityTheory.IsGaussian.memLp_two_id

/-- Principal-submatrix reduction for `subsetJointTail`: for any injection `e : Fin k ↪ Fin n`,
the joint tail over `Finset.univ.map e` equals the positive-orthant tail of the $k$-dimensional
centered Gaussian with covariance `R.submatrix e e`. -/
theorem subsetJointTail_map_embedding {n k : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.PosSemidef) (c : ℝ) (e : Fin k ↪ Fin n) :
    subsetJointTail R c (Finset.univ.map e) =
      (ProbabilityTheory.multivariateGaussian 0 (R.submatrix e e)).real
        {y : EuclideanSpace ℝ (Fin k) | ∀ j : Fin k, c < y j} := by
  have hmp := measurePreserving_submatrix_multivariateGaussian hR e
  have hpre : {x : EuclideanSpace ℝ (Fin n) | ∀ i ∈ Finset.univ.map e, c < x i} =
      (fun x : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (fun j : Fin k ↦ x (e j))) ⁻¹'
        {y : EuclideanSpace ℝ (Fin k) | ∀ j : Fin k, c < y j} := by ext x; simp
  have hmeas : MeasurableSet {y : EuclideanSpace ℝ (Fin k) | ∀ j : Fin k, c < y j} := by
    simpa using measurableSet_forall_mem_coord_gt c (Finset.univ : Finset (Fin k))
  rw [subsetJointTail_def, hpre, MeasureTheory.measureReal_def,
    hmp.measure_preimage hmeas.nullMeasurableSet, ← MeasureTheory.measureReal_def]

/-- Order-embedding reduction of `subsetJointTail R c S` to a $|S|$-dimensional Gaussian orthant
probability. -/
theorem subsetJointTail_eq_orderEmbOfFin {n k : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.PosSemidef) (c : ℝ) {S : Finset (Fin n)} (hS : S.card = k) :
    subsetJointTail R c S =
      (ProbabilityTheory.multivariateGaussian 0
        (R.submatrix (S.orderEmbOfFin hS) (S.orderEmbOfFin hS))).real
        {y : EuclideanSpace ℝ (Fin k) | ∀ j : Fin k, c < y j} := by
  have hmap : (Finset.univ : Finset (Fin k)).map (S.orderEmbOfFin hS).toEmbedding = S := by
    ext x; simp
  have hemb := subsetJointTail_map_embedding hR c (S.orderEmbOfFin hS).toEmbedding
  rwa [hmap] at hemb

/-- Under independence ($R = I_n$), the joint tail of any subset $S$ factors as $Q(c)^{|S|}$. -/
@[simp, grind =]
theorem subsetJointTail_one {n : ℕ} (c : ℝ) (S : Finset (Fin n)) :
    subsetJointTail (1 : Matrix (Fin n) (Fin n) ℝ) c S =
      ProbabilityTheory.gaussianQ c ^ S.card := by
  rw [subsetJointTail_def, ProbabilityTheory.multivariateGaussian_zero_one,
    ← ProbabilityTheory.map_pi_eq_stdGaussian,
    MeasureTheory.map_measureReal_apply (by fun_prop) (measurableSet_forall_mem_coord_gt c S)]
  have hpre : WithLp.toLp 2 ⁻¹' {x : EuclideanSpace ℝ (Fin n) | ∀ i ∈ S, c < x i} =
      Set.univ.pi (fun i : Fin n ↦ if i ∈ S then Set.Ioi c else Set.univ) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const]
    refine ⟨fun h i ↦ ?_, fun h i hi ↦ ?_⟩
    · split_ifs with hi
      · exact h i hi
      · trivial
    · have hi' := h i; simp only [hi, ↓reduceIte] at hi'; exact hi'
  rw [hpre, MeasureTheory.measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  have hprod : (∏ i : Fin n,
      ((ProbabilityTheory.gaussianReal 0 1) (if i ∈ S then Set.Ioi c else Set.univ)).toReal) =
      ∏ i : Fin n, if i ∈ S then ProbabilityTheory.gaussianQ c else 1 :=
    Finset.prod_congr rfl fun i _ ↦ by
      split_ifs
      · rw [← MeasureTheory.measureReal_def, ← ProbabilityTheory.gaussianQ_eq_measureReal_Ioi]
      · simp
  rw [hprod, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- The $K$-truncated inclusion-exclusion approximation to $\mathrm{FWER}(R, c)$:
$\sum_{i=1}^{K} (-1)^{i-1} \sum_{|S| = i} \mathbb{P}(\forall u \in S,\, X_u > c)$. -/
def fwerTruncated {n : ℕ} (K : ℕ) (R : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 K,
    (-1 : ℝ) ^ (i - 1) *
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard i, subsetJointTail R c S

/-- Definitional unfolding of `fwerTruncated`. -/
theorem fwerTruncated_def {n : ℕ} (K : ℕ) (R : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    fwerTruncated K R c =
      ∑ i ∈ Finset.Icc 1 K,
        (-1 : ℝ) ^ (i - 1) *
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard i, subsetJointTail R c S := by
  rfl

/-- At truncation order $K = 0$, `fwerTruncated 0 R c = 0`. -/
@[simp, grind =]
theorem fwerTruncated_zero {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    fwerTruncated 0 R c = 0 := by
  simp [fwerTruncated_def]

/-- Step recurrence separating the $(K + 1)$-st homogeneous tail sum in `fwerTruncated`. -/
theorem fwerTruncated_succ {n : ℕ} (K : ℕ) (R : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    fwerTruncated (K + 1) R c =
      fwerTruncated K R c +
        (-1 : ℝ) ^ K *
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (K + 1), subsetJointTail R c S := by
  rw [fwerTruncated_def, fwerTruncated_def, Finset.sum_Icc_succ_top (Nat.le_add_left 1 K),
    Nat.add_sub_cancel]

/-- First-order Bonferroni sum: for any correlation matrix $R$,
`fwerTruncated 1 R c = n * Q(c)`. -/
theorem fwerTruncated_one_step {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : IsCorrelationMatrix R) (c : ℝ) :
    fwerTruncated 1 R c = (n : ℝ) * ProbabilityTheory.gaussianQ c := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, fwerTruncated_succ, fwerTruncated_zero, zero_add, pow_zero,
    one_mul, Finset.powersetCard_one, Finset.sum_map]
  simp [subsetJointTail_singleton hR c]

/-- Under independence ($R = I_n$), `fwerTruncated K 1 c` simplifies to the binomial polynomial
$\sum_{i=1}^K (-1)^{i-1} \binom{n}{i} Q(c)^i$. -/
theorem fwerTruncated_indep {n : ℕ} (K : ℕ) (c : ℝ) :
    fwerTruncated K (1 : Matrix (Fin n) (Fin n) ℝ) c =
      ∑ i ∈ Finset.Icc 1 K,
        (-1 : ℝ) ^ (i - 1) * (Nat.choose n i : ℝ) * ProbabilityTheory.gaussianQ c ^ i := by
  rw [fwerTruncated_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcongr : ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
      subsetJointTail (1 : Matrix (Fin n) (Fin n) ℝ) c S =
      ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
        ProbabilityTheory.gaussianQ c ^ i :=
    Finset.sum_congr rfl fun S hS ↦ by
      rw [subsetJointTail_one, (Finset.mem_powersetCard.mp hS).2]
  rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_assoc]

private def bonferroniRem (m K : ℕ) : ℝ :=
  (if m = 0 then 0 else 1) -
    ∑ i ∈ Finset.Icc 1 K, (-1 : ℝ) ^ (i - 1) * (Nat.choose m i : ℝ)

private lemma bonferroniRem_zero_left (K : ℕ) : bonferroniRem 0 K = 0 := by
  simp only [bonferroniRem, ↓reduceIte, zero_sub, neg_eq_zero]
  exact Finset.sum_eq_zero fun i hi ↦ by
    rw [Nat.choose_eq_zero_of_lt (Finset.mem_Icc.mp hi).1, Nat.cast_zero, mul_zero]

private lemma bonferroniRem_succ_left (d K : ℕ) :
    bonferroniRem (d + 1) K = (-1 : ℝ) ^ K * (Nat.choose d K : ℝ) := by
  induction K with
  | zero => simp [bonferroniRem]
  | succ K ih =>
    have hstep : bonferroniRem (d + 1) (K + 1) =
        bonferroniRem (d + 1) K - (-1 : ℝ) ^ K * (Nat.choose (d + 1) (K + 1) : ℝ) := by
      simp only [bonferroniRem, Finset.sum_Icc_succ_top (Nat.le_add_left 1 K), Nat.add_sub_cancel]
      ring
    rw [hstep, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]; ring

private def exceedanceSet {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ c < x i

private lemma indicator_exists_coord_gt_eq {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Set.indicator {y : EuclideanSpace ℝ (Fin n) | ∃ i : Fin n, c < y i}
        (1 : EuclideanSpace ℝ (Fin n) → ℝ) x =
      if (exceedanceSet c x).card = 0 then (0 : ℝ) else 1 := by
  by_cases hx : ∃ i : Fin n, c < x i
  · obtain ⟨i, hi⟩ := hx
    have hmem : x ∈ {y : EuclideanSpace ℝ (Fin n) | ∃ j : Fin n, c < y j} := ⟨i, hi⟩
    have hne : (exceedanceSet c x).card ≠ 0 :=
      Finset.card_ne_zero.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    simp [Set.indicator_of_mem hmem, hne]
  · have hzero : (exceedanceSet c x).card = 0 := by
      rw [Finset.card_eq_zero, exceedanceSet, Finset.filter_eq_empty_iff]
      exact fun i _ hi ↦ hx ⟨i, hi⟩
    have hnot : x ∉ {y : EuclideanSpace ℝ (Fin n) | ∃ j : Fin n, c < y j} := hx
    simp [Set.indicator_of_notMem hnot, hzero]

private lemma sum_indicator_powersetCard_eq_choose {n : ℕ} (c : ℝ) (i : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
      Set.indicator {y : EuclideanSpace ℝ (Fin n) | ∀ u ∈ S, c < y u}
        (1 : EuclideanSpace ℝ (Fin n) → ℝ) x) =
      (Nat.choose (exceedanceSet c x).card i : ℝ) := by
  have hind : ∀ S : Finset (Fin n),
      Set.indicator {y : EuclideanSpace ℝ (Fin n) | ∀ u ∈ S, c < y u}
          (1 : EuclideanSpace ℝ (Fin n) → ℝ) x =
        if S ⊆ exceedanceSet c x then (1 : ℝ) else 0 := fun S ↦ by
    have hmem_iff : (∀ u ∈ S, c < x u) ↔ S ⊆ exceedanceSet c x := by
      simp [exceedanceSet, Finset.subset_iff]
    by_cases hS : ∀ u ∈ S, c < x u
    · have hmem : x ∈ {y : EuclideanSpace ℝ (Fin n) | ∀ u ∈ S, c < y u} := hS
      simp [Set.indicator_of_mem hmem, hmem_iff.mp hS]
    · have hnot : x ∉ {y : EuclideanSpace ℝ (Fin n) | ∀ u ∈ S, c < y u} := hS
      have hnsub : ¬ S ⊆ exceedanceSet c x := fun hsub ↦ hS (hmem_iff.mpr hsub)
      simp [Set.indicator_of_notMem hnot, hnsub]
  simp_rw [hind, ← Finset.sum_filter]
  have hfilt : ((Finset.univ : Finset (Fin n)).powersetCard i).filter
      (fun S ↦ S ⊆ exceedanceSet c x) = (exceedanceSet c x).powersetCard i := by
    ext S; simp [Finset.mem_powersetCard, and_comm]
  rw [hfilt, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_one]

private lemma integrable_subset_indicator {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (S : Finset (Fin n)) :
    Integrable
      (Set.indicator {y : EuclideanSpace ℝ (Fin n) | ∀ u ∈ S, c < y u}
        (1 : EuclideanSpace ℝ (Fin n) → ℝ))
      (ProbabilityTheory.multivariateGaussian 0 R) :=
  (integrable_const (1 : ℝ)).indicator (measurableSet_forall_mem_coord_gt c S)

private lemma sum_powersetCard_subsetJointTail_eq_integral {n : ℕ}
    (R : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (i : ℕ) :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard i, subsetJointTail R c S) =
      ∫ x, (Nat.choose (exceedanceSet c x).card i : ℝ)
        ∂(ProbabilityTheory.multivariateGaussian 0 R) := by
  have hint_eq : ∀ S : Finset (Fin n),
      subsetJointTail R c S =
        ∫ x, Set.indicator {y : EuclideanSpace ℝ (Fin n) | ∀ u ∈ S, c < y u}
            (1 : EuclideanSpace ℝ (Fin n) → ℝ) x
          ∂(ProbabilityTheory.multivariateGaussian 0 R) := fun S ↦ by
    rw [subsetJointTail_def, MeasureTheory.integral_indicator_one
      (measurableSet_forall_mem_coord_gt c S)]
  simp_rw [hint_eq]
  rw [← integral_finsetSum _ fun S _ ↦ integrable_subset_indicator R c S]
  exact integral_congr_ae (Filter.Eventually.of_forall (sum_indicator_powersetCard_eq_choose c i))

private lemma integrable_choose_exceedance {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (i : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (Nat.choose (exceedanceSet c x).card i : ℝ))
      (ProbabilityTheory.multivariateGaussian 0 R) := by
  rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ (Nat.choose (exceedanceSet c x).card i : ℝ)) =
      fun x ↦ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
        Set.indicator {y : EuclideanSpace ℝ (Fin n) | ∀ u ∈ S, c < y u}
          (1 : EuclideanSpace ℝ (Fin n) → ℝ) x from
      funext fun x ↦ (sum_indicator_powersetCard_eq_choose c i x).symm]
  exact integrable_finsetSum _ fun S _ ↦ integrable_subset_indicator R c S

private lemma fwer_sub_fwerTruncated_eq_integral_bonferroniRem {n : ℕ} (K : ℕ)
    (R : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    fwer R c - fwerTruncated K R c =
      ∫ x, bonferroniRem (exceedanceSet c x).card K
        ∂(ProbabilityTheory.multivariateGaussian 0 R) := by
  let μ := ProbabilityTheory.multivariateGaussian 0 R
  have hfwer : fwer R c =
      ∫ x, (if (exceedanceSet c x).card = 0 then (0 : ℝ) else 1) ∂μ := by
    rw [fwer_def, ← MeasureTheory.integral_indicator_one (measurableSet_exists_coord_gt c)]
    exact integral_congr_ae (Filter.Eventually.of_forall (indicator_exists_coord_gt_eq c))
  have hfwer_int : Integrable (fun x ↦ if (exceedanceSet c x).card = 0 then (0 : ℝ) else 1) μ := by
    rw [show (fun x ↦ if (exceedanceSet c x).card = 0 then (0 : ℝ) else 1) =
        Set.indicator {y : EuclideanSpace ℝ (Fin n) | ∃ i : Fin n, c < y i}
          (1 : EuclideanSpace ℝ (Fin n) → ℝ) from
      funext fun x ↦ (indicator_exists_coord_gt_eq c x).symm]
    exact (integrable_const (1 : ℝ)).indicator (measurableSet_exists_coord_gt c)
  have htrunc : fwerTruncated K R c =
      ∫ x, (∑ i ∈ Finset.Icc 1 K, (-1 : ℝ) ^ (i - 1) *
        (Nat.choose (exceedanceSet c x).card i : ℝ)) ∂μ := by
    rw [fwerTruncated_def]
    simp_rw [sum_powersetCard_subsetJointTail_eq_integral R c, ← integral_const_mul]
    rw [← integral_finsetSum _ fun i _ ↦ (integrable_choose_exceedance R c i).const_mul _]
  rw [hfwer, htrunc, ← integral_sub hfwer_int
    (integrable_finsetSum _ fun i _ ↦ (integrable_choose_exceedance R c i).const_mul _)]
  rfl

/-- Exact inclusion-exclusion identity for $K \ge n$: all terms of order $> n$ vanish, so
`fwer R c = fwerTruncated K R c`. -/
theorem fwer_eq_fwerTruncated_of_le {n K : ℕ} (hnK : n ≤ K) (R : Matrix (Fin n) (Fin n) ℝ)
    (c : ℝ) : fwer R c = fwerTruncated K R c := by
  rw [← sub_eq_zero, fwer_sub_fwerTruncated_eq_integral_bonferroniRem]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  change bonferroniRem (exceedanceSet c x).card K = 0
  have hcard : (exceedanceSet c x).card ≤ n := by
    simpa using Finset.card_le_univ (exceedanceSet c x)
  rcases Nat.eq_zero_or_pos (exceedanceSet c x).card with hm0 | hmpos
  · rw [hm0, bonferroniRem_zero_left]
  · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hmpos.ne'
    rw [hd, bonferroniRem_succ_left, Nat.choose_eq_zero_of_lt (by omega : d < K),
      Nat.cast_zero, mul_zero]

/-- Exact full inclusion-exclusion expansion `fwer R c = fwerTruncated n R c`. -/
theorem fwer_eq_fwerTruncated_self {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    fwer R c = fwerTruncated n R c :=
  fwer_eq_fwerTruncated_of_le le_rfl R c

/-- Odd-order Bonferroni upper bound: whenever $K$ is odd,
$\mathrm{FWER}(R, c) \le \mathrm{fwerTruncated}_K(R, c)$. -/
theorem fwer_le_fwerTruncated_of_odd {n K : ℕ} (hK : Odd K) (R : Matrix (Fin n) (Fin n) ℝ)
    (c : ℝ) : fwer R c ≤ fwerTruncated K R c := by
  rw [← sub_nonpos, fwer_sub_fwerTruncated_eq_integral_bonferroniRem]
  refine integral_nonpos fun x ↦ ?_
  change bonferroniRem (exceedanceSet c x).card K ≤ 0
  rcases Nat.eq_zero_or_pos (exceedanceSet c x).card with hm0 | hmpos
  · rw [hm0, bonferroniRem_zero_left]
  · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hmpos.ne'
    rw [hd, bonferroniRem_succ_left, hK.neg_one_pow, neg_one_mul, neg_nonpos]
    exact Nat.cast_nonneg _

/-- Even-order Bonferroni lower bound: whenever $K$ is even,
$\mathrm{fwerTruncated}_K(R, c) \le \mathrm{FWER}(R, c)$. -/
theorem fwerTruncated_le_fwer_of_even {n K : ℕ} (hK : Even K) (R : Matrix (Fin n) (Fin n) ℝ)
    (c : ℝ) : fwerTruncated K R c ≤ fwer R c := by
  rw [← sub_nonneg, fwer_sub_fwerTruncated_eq_integral_bonferroniRem]
  refine integral_nonneg fun x ↦ ?_
  change 0 ≤ bonferroniRem (exceedanceSet c x).card K
  rcases Nat.eq_zero_or_pos (exceedanceSet c x).card with hm0 | hmpos
  · rw [hm0, bonferroniRem_zero_left]
  · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hmpos.ne'
    rw [hd, bonferroniRem_succ_left, hK.neg_one_pow, one_mul]
    exact Nat.cast_nonneg _

/-- Remainder bound for $K$-truncated inclusion-exclusion: for every $K \in \mathbb{N}$,
$|\mathrm{FWER}(R, c) - \mathrm{fwerTruncated}_K(R, c)| \le
\sum_{|S| = K + 1} \mathbb{P}(\forall u \in S,\, X_u > c)$. -/
theorem abs_fwer_sub_fwerTruncated_le {n : ℕ} (K : ℕ) (R : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    |fwer R c - fwerTruncated K R c| ≤
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (K + 1), subsetJointTail R c S := by
  have hsucc := fwerTruncated_succ K R c
  rcases Nat.even_or_odd K with hK | hK
  · have hlo := fwerTruncated_le_fwer_of_even hK R c
    have hhi := fwer_le_fwerTruncated_of_odd hK.add_one R c
    rw [hK.neg_one_pow, one_mul] at hsucc
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hhi := fwer_le_fwerTruncated_of_odd hK R c
    have hlo := fwerTruncated_le_fwer_of_even hK.add_one R c
    rw [hK.neg_one_pow, neg_one_mul] at hsucc
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Classical first-order Bonferroni union bound $\mathrm{FWER}(R, c) \le n Q(c)$ for any
correlation matrix $R$. -/
theorem fwer_le_mul_gaussianQ {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : IsCorrelationMatrix R) (c : ℝ) :
    fwer R c ≤ (n : ℝ) * ProbabilityTheory.gaussianQ c := by
  simpa only [fwerTruncated_one_step hR c] using fwer_le_fwerTruncated_of_odd odd_one R c

/-- Non-asymptotic Bonferroni family-wise error control: for any correlation matrix $R$ and
$0 < \alpha < n$, $\mathrm{FWER}(R, c_n(\alpha)) \le \alpha$. -/
theorem fwer_bonferroniThreshold_le {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : IsCorrelationMatrix R) {α : ℝ} (hα : 0 < α) (hn : α < (n : ℝ)) :
    fwer R (bonferroniThreshold α n) ≤ α := by
  calc
    fwer R (bonferroniThreshold α n)
      ≤ (n : ℝ) * ProbabilityTheory.gaussianQ (bonferroniThreshold α n) :=
      fwer_le_mul_gaussianQ hR _
    _ = α := by rw [gaussianQ_bonferroniThreshold hα hn, mul_div_cancel₀ α (hα.trans hn).ne']

private lemma card_powersetCard_containing_pair {n i : ℕ} (hi₂ : 2 ≤ i) {u v : Fin n}
    (huv : v ∈ (Finset.univ : Finset (Fin n)).erase u) :
    (((Finset.univ : Finset (Fin n)).powersetCard i).filter
      (fun S ↦ u ∈ S ∧ v ∈ S)).card = Nat.choose (n - 2) (i - 2) := by
  have hvu : v ≠ u := Finset.ne_of_mem_erase huv
  let rest : Finset (Fin n) := (Finset.univ.erase u).erase v
  have hcard_rest : rest.card = n - 2 := by
    rw [Finset.card_erase_of_mem huv, card_univ_erase_fin u, Nat.sub_sub]
  rw [← hcard_rest, ← Finset.card_powersetCard (i - 2) rest]
  refine Finset.card_nbij' (fun S ↦ (S.erase u).erase v) (fun T ↦ insert u (insert v T))
    ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
    rcases hS with ⟨⟨_, hScard⟩, huS, hvS⟩
    refine ⟨fun w hw ↦ ?_, ?_⟩
    · have hw1 := Finset.mem_erase.mp hw; have hw2 := Finset.mem_erase.mp hw1.2
      exact Finset.mem_erase.mpr ⟨hw1.1, Finset.mem_erase.mpr ⟨hw2.1, Finset.mem_univ w⟩⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvu, hvS⟩),
        Finset.card_erase_of_mem huS, hScard, Nat.sub_sub]
  · intro T hT
    simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.mem_filter] at hT ⊢
    rcases hT with ⟨hTsub, hTcard⟩
    have hv_not_T : v ∉ T := fun hvT ↦ (Finset.mem_erase.mp (hTsub hvT)).1 rfl
    have hu_not_T : u ∉ T := fun huT ↦
      (Finset.mem_erase.mp (Finset.mem_erase.mp (hTsub huT)).2).1 rfl
    have hu_not_ins : u ∉ insert v T := by simp [hvu.symm, hu_not_T]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self u _,
      Finset.mem_insert_of_mem (Finset.mem_insert_self v T)⟩
    rw [Finset.card_insert_of_notMem hu_not_ins, Finset.card_insert_of_notMem hv_not_T, hTcard]
    omega
  · intro S hS; dsimp only; simp only [Finset.mem_coe, Finset.mem_filter] at hS
    rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hvu, hS.2.2⟩), Finset.insert_erase hS.2.1]
  · intro T hT; dsimp only; simp only [Finset.mem_coe, Finset.mem_powersetCard] at hT
    have hv_not_T : v ∉ T := fun hvT ↦ (Finset.mem_erase.mp (hT.1 hvT)).1 rfl
    have hu_not_T : u ∉ T := fun huT ↦
      (Finset.mem_erase.mp (Finset.mem_erase.mp (hT.1 huT)).2).1 rfl
    rw [Finset.erase_insert (by simp [hvu.symm, hu_not_T]), Finset.erase_insert hv_not_T]

/-- Subset-pair double-counting identity: for $i \ge 2$, summing the off-diagonal entries of every
$i$-element principal submatrix yields $\binom{n - 2}{i - 2} \sum_{u \neq v} R_{uv}$. -/
theorem sum_powersetCard_offDiag_eq {n i : ℕ} (hi₂ : 2 ≤ i) (R : Matrix (Fin n) (Fin n) ℝ) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard i, (∑ u ∈ S, ∑ v ∈ S.erase u, R u v) =
      (Nat.choose (n - 2) (i - 2) : ℝ) * offDiagSum R := by
  have hinner : ∀ S : Finset (Fin n), (∑ u ∈ S, ∑ v ∈ S.erase u, R u v) =
      ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, if u ∈ S ∧ v ∈ S then R u v else 0 := fun S ↦ by
    trans ∑ u : Fin n, if u ∈ S then ∑ v ∈ S.erase u, R u v else 0
    · rw [Finset.sum_ite_mem, Finset.univ_inter]
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hu : u ∈ S
      · simp only [hu, ↓reduceIte, true_and]
        rw [← Finset.sum_filter]
        exact Finset.sum_congr (by ext v; simp [Finset.mem_erase]) fun _ _ ↦ rfl
      · simp [hu]
  simp_rw [hinner]
  rw [Finset.sum_comm, show (∑ x : Fin n, ∑ y ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
      ∑ v ∈ Finset.univ.erase x, if x ∈ y ∧ v ∈ y then R x v else 0) =
      ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
          if u ∈ S ∧ v ∈ S then R u v else 0 from Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm,
    offDiagSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    card_powersetCard_containing_pair hi₂ hv]

/-- Subset-pair double-counting identity expressed directly in terms of the mean correlation
$\bar{\rho}$ when $n \ge 2$ and $i \ge 2$. -/
theorem sum_powersetCard_offDiag_eq_mul_meanCorr {n i : ℕ} (hi₂ : 2 ≤ i) (hn : 2 ≤ n)
    (R : Matrix (Fin n) (Fin n) ℝ) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard i, (∑ u ∈ S, ∑ v ∈ S.erase u, R u v) =
      (Nat.choose (n - 2) (i - 2) : ℝ) * ((n : ℝ) * ((n : ℝ) - 1)) * meanCorr R := by
  rw [sum_powersetCard_offDiag_eq hi₂ R, offDiagSum_eq_mul_meanCorr hn R]; ring

end

end Papers.arxiv_2306_10546
