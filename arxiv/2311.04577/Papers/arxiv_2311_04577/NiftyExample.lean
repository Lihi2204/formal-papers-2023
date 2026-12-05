module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ['Pulak Swain', 'Akshay Kumar Ojha'],
   "Chance Constrained Robust Portfolio Optimization when the Perturbations Follow Normal and
   Exponential Distributions", arXiv:2311.04577 (v1), https://arxiv.org/abs/2311.04577. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_04577.NormalCounterpart
public import Papers.arxiv_2311_04577.ExponentialCounterpart
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Hypoexponential.Cdf

/-!
# Three-Sector Indian Stock Market Numerical Example and Dissimilarity Matrix

Formalization of Section 4 of Swain and Ojha (`arXiv:2311.04577v1`):
1. **Input parameters and positive definiteness of the covariance matrix** (Subsection 4.1,
   Table 1): nominal expected return vector `\mu^{(0)} = (2.609, -1.430, 6.329)ᵀ` and covariance
   matrix `\Sigma` for Nifty Bank, Nifty Infra, and Nifty IT (`niftyNominalReturn`,
   `niftyCovMatrix`), with proof that `niftyCovMatrix` is symmetric and strictly positive definite
   (`niftyCovMatrix_posDef`), hence the Markowitz variance objective is strictly convex.
2. **Explicit nominal, chance-constrained, normal SOCP, and exponential NLP formulations**
   (Subsections 4.2--4.3, `\eqref{eq20}`--`\eqref{eq23}`): instantiation of Theorem 1 and
   Theorem 3 for perturbation shifts `\mu^{(1)} = (0.2, 0, 0)ᵀ`, `\mu^{(2)} = (0, 0.1, 0)ᵀ`,
   `\mu^{(3)} = (0, 0, 0.3)ᵀ` and confidence level `\beta = 0.95`, together with concrete joint
   non-vacuity witnesses (`exists_niftyNormalFeasible`, `exists_niftyExpFeasible`) verifying all
   hypotheses of Theorems 1 and 3 on the 3-asset portfolio.
3. **Euclidean dissimilarity matrix analysis** (Subsection 4.4, Tables 2--4, equation `(24)`):
   metric properties (nonnegativity, zero diagonal, symmetry, and triangle inequality) of the
   Euclidean dissimilarity matrix `euclideanDissimilarityMatrix` and exact squared-distance
   identities on the reported optimal portfolio risk profiles (`niftyModelRisks`).

## Main declarations

* `Papers.«arxiv-2311.04577».niftyNominalReturn`,
  `Papers.«arxiv-2311.04577».niftyCovMatrix`,
  `Papers.«arxiv-2311.04577».niftyCovMatrix_isSymm`,
  `Papers.«arxiv-2311.04577».niftyCovMatrix_posDef`.
* `Papers.«arxiv-2311.04577».niftyShiftScale`,
  `Papers.«arxiv-2311.04577».niftyConfidence`,
  `Papers.«arxiv-2311.04577».niftyHalfVariance_eq`,
  `Papers.«arxiv-2311.04577».niftyNormalSOCPConstraint_iff`,
  `Papers.«arxiv-2311.04577».niftyExpConstraint_iff`.
* `Papers.«arxiv-2311.04577».exists_niftyNormalFeasible`,
  `Papers.«arxiv-2311.04577».exists_niftyExpFeasible`.
* `Papers.«arxiv-2311.04577».euclideanDissimilarityMatrix`,
  `Papers.«arxiv-2311.04577».euclideanDissimilarityMatrix_nonneg`,
  `Papers.«arxiv-2311.04577».euclideanDissimilarityMatrix_self`,
  `Papers.«arxiv-2311.04577».euclideanDissimilarityMatrix_symm`,
  `Papers.«arxiv-2311.04577».euclideanDissimilarityMatrix_triangle`,
  `Papers.«arxiv-2311.04577».niftyModelRisks`,
  `Papers.«arxiv-2311.04577».niftyDissimilarityMatrix_sq_entries`.

## Source correspondence

Compiled source `template.tex` (`arXiv:2311.04577v1`), Section
`\ref{sec4}` (lines 554--859):
* Subsection 4.1, Table `\ref{table1}` (lines 566--586): `niftyNominalReturn`, `niftyCovMatrix`,
  `niftyCovMatrix_isSymm`, `niftyCovMatrix_posDef`.
* Subsections 4.2--4.3, `\eqref{eq20}`--`\eqref{eq23}` (lines 587--788): `niftyShiftScale`,
  `niftyConfidence`, `niftyHalfVariance_eq`, `niftyNormalSOCPConstraint_iff`,
  `niftyExpConstraint_iff`, `exists_niftyNormalFeasible`, `exists_niftyExpFeasible`.
* Subsection 4.4, Tables `\ref{table2}`--`\ref{table4}` and matrix `D` (lines 611--858):
  `euclideanDissimilarityMatrix`, `euclideanDissimilarityMatrix_nonneg`,
  `euclideanDissimilarityMatrix_self`, `euclideanDissimilarityMatrix_symm`,
  `euclideanDissimilarityMatrix_triangle`, `niftyModelRisks`,
  `niftyDissimilarityMatrix_sq_entries`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped Matrix BigOperators

namespace Papers.arxiv_2311_04577

/-! ### 1. Three-Sector Input Parameters and Positive Definiteness (Table 1) -/

/-- Nominal quarterly expected return vector `\mu^{(0)} = (2.609, -1.430, 6.329)ᵀ` (in %) for
Nifty Bank, Nifty Infra, and Nifty IT (Table 1, `\label{table1}`). -/
noncomputable def niftyNominalReturn : Fin 3 → ℝ :=
  ![2609 / 1000, -143 / 100, 6329 / 1000]

/-- Nominal quarterly return covariance matrix `\Sigma` (in %) for Nifty Bank, Nifty Infra, and
Nifty IT (Table 1, `\label{table1}`). -/
noncomputable def niftyCovMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![24126 / 1000, -146 / 100, 11032 / 1000],
      ![-146 / 100, 8237 / 1000, 461 / 1000],
      ![11032 / 1000, 461 / 1000, 18034 / 1000]]

/-- Symmetry of the Nifty three-sector covariance matrix `niftyCovMatrix`. -/
theorem niftyCovMatrix_isSymm : niftyCovMatrix.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [niftyCovMatrix]

/-- Strict positive definiteness of `niftyCovMatrix`: `xᵀ \Sigma x > 0` for every nonzero
`x : Fin 3 →₀ ℝ`. -/
theorem niftyCovMatrix_posDef : niftyCovMatrix.PosDef := by
  refine ⟨niftyCovMatrix_isSymm, fun x hx ↦ ?_⟩
  have hquad :
      (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * niftyCovMatrix i j * xj) =
        (24126 / 1000 : ℝ) * x 0 ^ 2 + (8237 / 1000 : ℝ) * x 1 ^ 2 +
          (18034 / 1000 : ℝ) * x 2 ^ 2 + 2 * (-146 / 100 : ℝ) * x 0 * x 1 +
          2 * (11032 / 1000 : ℝ) * x 0 * x 2 + 2 * (461 / 1000 : ℝ) * x 1 * x 2 := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [Fin.sum_univ_three]
    repeat rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [star_trivial, Fin.sum_univ_three, niftyCovMatrix, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
    ring
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
    by_contra! hall
    exact hx (Finsupp.ext fun i ↦ by fin_cases i <;> simp [hall])
  have hsq_pos : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rcases hne with h0 | h1 | h2
    · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    · have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
    · have : 0 < x 2 ^ 2 := sq_pos_of_ne_zero h2
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  rw [hquad]
  nlinarith [sq_nonneg (x 0 - 3 / 50 * x 1 + 9 / 20 * x 2),
    sq_nonneg (x 0 - 3 / 10 * x 1),
    sq_nonneg (x 0 + 8 / 5 * x 2),
    sq_nonneg (x 1 + x 2),
    sq_nonneg (x 0 - x 1),
    sq_nonneg (x 0 + x 2)]

/-! ### 2. Explicit Nominal, Normal SOCP, and Exponential NLP Formulations -/

/-- Perturbation scale vector `(0.2, 0.1, 0.3)ᵀ` for `\mu^{(1)}, \mu^{(2)}, \mu^{(3)}`
(Subsection 4.3, lines 666--697). -/
noncomputable def niftyShiftScale : Fin 3 → ℝ :=
  ![1 / 5, 1 / 10, 3 / 10]

/-- Confidence level `\beta = 0.95` used in Section 4 (`\eqref{eq20}`, line 699). -/
noncomputable def niftyConfidence : ℝ := 19 / 20

/-- Explicit quadratic objective expansion (`\eqref{eq21}`, line 604) for the Nifty covariance
matrix. -/
theorem niftyHalfVariance_eq (x : Fin 3 → ℝ) :
    portfolioHalfVariance niftyCovMatrix x =
      (1 / 2 : ℝ) * ((24126 / 1000 : ℝ) * x 0 ^ 2 + (8237 / 1000 : ℝ) * x 1 ^ 2 +
        (18034 / 1000 : ℝ) * x 2 ^ 2 + 2 * (-146 / 100 : ℝ) * x 0 * x 1 +
        2 * (11032 / 1000 : ℝ) * x 0 * x 2 + 2 * (461 / 1000 : ℝ) * x 1 * x 2) := by
  simp only [portfolioHalfVariance_def, portfolioVariance_def,
    dotProduct, Matrix.mulVec, Fin.sum_univ_three, niftyCovMatrix, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
  ring

/-- Explicit SOCP constraint (`\eqref{eq22}`, line 716) for standard normal perturbations
`m = 0, s = 1` and `\beta = 0.95`. -/
theorem niftyNormalSOCPConstraint_iff (τ : ℝ) (x : Fin 3 → ℝ) :
    normalSOCPConstraint niftyNominalReturn niftyShiftScale (fun _ ↦ 0) (fun _ ↦ 1) τ
      niftyConfidence x ↔
      τ ≤ (2609 / 1000 : ℝ) * x 0 - (143 / 100 : ℝ) * x 1 + (6329 / 1000 : ℝ) * x 2 +
        √2 * Real.erfInv (-9 / 10 : ℝ) *
          √((1 / 25 : ℝ) * x 0 ^ 2 + (1 / 100 : ℝ) * x 1 ^ 2 + (9 / 100 : ℝ) * x 2 ^ 2) := by
  rw [normalSOCPConstraint_def]
  have hdot : niftyNominalReturn ⬝ᵥ x =
      (2609 / 1000 : ℝ) * x 0 - (143 / 100 : ℝ) * x 1 + (6329 / 1000 : ℝ) * x 2 := by
    simp only [dotProduct, Fin.sum_univ_three, niftyNominalReturn, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply]
    ring
  have hmean : normalPerturbationMean niftyShiftScale (fun _ ↦ (0 : ℝ)) x = 0 := by
    simp [normalPerturbationMean_def]
  have hstd : normalPerturbationStd niftyShiftScale (fun _ ↦ (1 : ℝ)) x =
      √((1 / 25 : ℝ) * x 0 ^ 2 + (1 / 100 : ℝ) * x 1 ^ 2 + (9 / 100 : ℝ) * x 2 ^ 2) := by
    rw [normalPerturbationStd_def, Fin.sum_univ_three]
    congr 1
    simp only [niftyShiftScale, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
    ring
  have hconf : 1 - 2 * niftyConfidence = (-9 / 10 : ℝ) := by
    norm_num [niftyConfidence]
  rw [hdot, hmean, hstd, hconf, add_zero]

/-- Explicit nonlinear constraint (`\eqref{eq23}`, lines 780--782) for unit-rate exponential
perturbations `\lambda = (1, 1, 1)ᵀ` and `\beta = 0.95`. -/
theorem niftyExpConstraint_iff (τ : ℝ) (x : Fin 3 → ℝ) :
    expRobustCounterpartConstraint niftyNominalReturn niftyShiftScale (fun _ ↦ 1) τ
      niftyConfidence x ↔
      ((1 / 25 : ℝ) * x 0 ^ 2 *
          (Real.exp (-((τ - ((2609 / 1000 : ℝ) * x 0 - (143 / 100 : ℝ) * x 1 +
            (6329 / 1000 : ℝ) * x 2)) / ((1 / 5 : ℝ) * x 0))) - 1)) /
          (-((1 / 5 : ℝ) * x 0 - (1 / 10 : ℝ) * x 1) *
            ((1 / 5 : ℝ) * x 0 - (3 / 10 : ℝ) * x 2)) +
        ((1 / 100 : ℝ) * x 1 ^ 2 *
          (Real.exp (-((τ - ((2609 / 1000 : ℝ) * x 0 - (143 / 100 : ℝ) * x 1 +
            (6329 / 1000 : ℝ) * x 2)) / ((1 / 10 : ℝ) * x 1))) - 1)) /
          (-((1 / 10 : ℝ) * x 1 - (1 / 5 : ℝ) * x 0) *
            ((1 / 10 : ℝ) * x 1 - (3 / 10 : ℝ) * x 2)) +
        ((9 / 100 : ℝ) * x 2 ^ 2 *
          (Real.exp (-((τ - ((2609 / 1000 : ℝ) * x 0 - (143 / 100 : ℝ) * x 1 +
            (6329 / 1000 : ℝ) * x 2)) / ((3 / 10 : ℝ) * x 2))) - 1)) /
          (-((3 / 10 : ℝ) * x 2 - (1 / 5 : ℝ) * x 0) *
            ((3 / 10 : ℝ) * x 2 - (1 / 10 : ℝ) * x 1)) ≤ (1 / 20 : ℝ) := by
  rw [expRobustCounterpartConstraint_def, expRobustCounterpartLHS_def, Fin.prod_univ_three,
    Fin.sum_univ_three]
  have he0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  have he1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
  have he2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
  rw [he0, he1, he2, Finset.prod_pair (by decide), Finset.prod_pair (by decide),
    Finset.prod_pair (by decide)]
  have hdot : niftyNominalReturn ⬝ᵥ x =
      (2609 / 1000 : ℝ) * x 0 - (143 / 100 : ℝ) * x 1 + (6329 / 1000 : ℝ) * x 2 := by
    simp only [dotProduct, Fin.sum_univ_three, niftyNominalReturn, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply]
    ring
  rw [hdot]
  simp only [Fintype.card_fin, Nat.cast_ofNat, niftyShiftScale, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, one_mul, niftyConfidence]
  norm_num
  have h0 : ((1 / 5 : ℝ) * x 0) ^ 2 = (1 / 25 : ℝ) * x 0 ^ 2 := by ring
  have h1 : ((1 / 10 : ℝ) * x 1) ^ 2 = (1 / 100 : ℝ) * x 1 ^ 2 := by ring
  have h2 : ((3 / 10 : ℝ) * x 2) ^ 2 = (9 / 100 : ℝ) * x 2 ^ 2 := by ring
  rw [h0, h1, h2]
  have hd0 :
      -((1 / 5 * x 0 - 1 / 10 * x 1) * (1 / 5 * x 0 - 3 / 10 * x 2)) =
        ((1 / 10 * x 1 - 1 / 5 * x 0) * (1 / 5 * x 0 - 3 / 10 * x 2)) := by ring
  have hd1 :
      -((1 / 10 * x 1 - 1 / 5 * x 0) * (1 / 10 * x 1 - 3 / 10 * x 2)) =
        ((1 / 5 * x 0 - 1 / 10 * x 1) * (1 / 10 * x 1 - 3 / 10 * x 2)) := by ring
  have hd2 :
      -((3 / 10 * x 2 - 1 / 5 * x 0) * (3 / 10 * x 2 - 1 / 10 * x 1)) =
        ((1 / 5 * x 0 - 3 / 10 * x 2) * (3 / 10 * x 2 - 1 / 10 * x 1)) := by ring
  rw [hd0, hd1, hd2]

/-! ### 3. Joint Intended-Domain Non-Vacuity Witnesses for Theorems 1 and 3 -/

private lemma integral_exp_neg_sq_ge_of_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (b - a) * Real.exp (-b ^ 2) ≤ ∫ t in a..b, Real.exp (-t ^ 2) := by
  have hmono : ∀ t ∈ Icc a b, Real.exp (-b ^ 2) ≤ Real.exp (-t ^ 2) := by
    intro t ht
    refine Real.exp_le_exp.mpr ?_
    have ht0 : 0 ≤ t := le_trans ha ht.1
    have hsq : t ^ 2 ≤ b ^ 2 := by nlinarith [ht.2]
    linarith
  have hconst : (∫ _ in a..b, Real.exp (-b ^ 2)) = (b - a) * Real.exp (-b ^ 2) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [← hconst]
  exact intervalIntegral.integral_mono_on hab intervalIntegrable_const
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2)).intervalIntegrable a b) hmono

private lemma one_sub_div_pow_le_exp_neg {u : ℝ} {n : ℕ} (hn : 0 < n) (hu : u ≤ n) :
    (1 - u / n) ^ n ≤ Real.exp (-u) := by
  have h1 : 1 - u / n ≤ Real.exp (-u / n) := by
    linarith [Real.add_one_le_exp (-u / n), show -u / (n : ℝ) = -(u / n) by ring]
  have h0 : 0 ≤ 1 - u / n := by
    rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr hn)]
    exact hu
  calc (1 - u / n) ^ n ≤ (Real.exp (-u / n)) ^ n := pow_le_pow_left₀ h0 h1 n
    _ = Real.exp (-u) := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp

private lemma exp_neg_le_quadratic {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  have hint : (∫ s in (0 : ℝ)..u, (Real.exp (-s) - (1 - s))) =
      1 - u + u ^ 2 / 2 - Real.exp (-u) := by
    have hd : ∀ s ∈ uIcc (0 : ℝ) u,
        HasDerivAt (fun x : ℝ ↦ -Real.exp (-x) - x + x ^ 2 / 2)
          (Real.exp (-s) - (1 - s)) s := by
      intro s _
      have h1 : HasDerivAt (fun x : ℝ ↦ -Real.exp (-x)) (Real.exp (-s)) s :=
        (((hasDerivAt_neg s).exp).neg).congr_deriv (by ring)
      have h2 : HasDerivAt (fun x : ℝ ↦ x) 1 s := hasDerivAt_id s
      have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) s s := by
        simpa using ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring)
      exact (h1.sub h2).add h3 |>.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-s) - (1 - s)).intervalIntegrable 0 u)]
    simp only [neg_zero, Real.exp_zero]
    ring
  have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..u, (Real.exp (-s) - (1 - s)) := by
    refine intervalIntegral.integral_nonneg hu fun s _ ↦ ?_
    linarith [Real.add_one_le_exp (-s)]
  linarith

private lemma cubic_le_exp_neg {u : ℝ} (hu : 0 ≤ u) :
    1 - u + u ^ 2 / 2 - u ^ 3 / 6 ≤ Real.exp (-u) := by
  have hint : (∫ s in (0 : ℝ)..u, (1 - s + s ^ 2 / 2 - Real.exp (-s))) =
      Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6) := by
    have hd : ∀ s ∈ uIcc (0 : ℝ) u,
        HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2 + x ^ 3 / 6 + Real.exp (-x))
          (1 - s + s ^ 2 / 2 - Real.exp (-s)) s := by
      intro s _
      have h1 : HasDerivAt (fun x : ℝ ↦ x) 1 s := hasDerivAt_id s
      have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) s s := by
        simpa using ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring)
      have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 6) (s ^ 2 / 2) s := by
        simpa using ((hasDerivAt_pow 3 s).div_const 6).congr_deriv (by ring)
      have h4 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-s)) s := by
        simpa using ((hasDerivAt_neg s).exp)
      exact ((h1.sub h2).add h3).add h4 |>.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun s : ℝ ↦ 1 - s + s ^ 2 / 2 - Real.exp (-s)).intervalIntegrable
        0 u)]
    simp only [neg_zero, Real.exp_zero]
    ring
  have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..u, (1 - s + s ^ 2 / 2 - Real.exp (-s)) := by
    refine intervalIntegral.integral_nonneg hu fun s hs ↦ ?_
    linarith [exp_neg_le_quadratic hs.1]
  linarith

private lemma erf_three_ge_nine_tenths : (9 / 10 : ℝ) ≤ TauCeti.Real.erf 3 := by
  rw [TauCeti.Real.erf_def]
  have hpi : √π < 178 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    have hpid2 : π < 3.15 := Real.pi_lt_d2
    norm_num at *
    linarith
  have hsplit : (∫ t in (0 : ℝ)..3, Real.exp (-t ^ 2)) =
      (∫ t in (0 : ℝ)..(5 / 2 : ℝ), Real.exp (-t ^ 2)) +
        (∫ t in (5 / 2 : ℝ)..3, Real.exp (-t ^ 2)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2)).intervalIntegrable 0 (5 / 2))
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2)).intervalIntegrable (5 / 2) 3)).symm
  have htail_nn : 0 ≤ ∫ t in (5 / 2 : ℝ)..3, Real.exp (-t ^ 2) :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦ (Real.exp_pos _).le
  have hsplit1 : (∫ t in (0 : ℝ)..(5 / 2 : ℝ), Real.exp (-t ^ 2)) =
      (∫ t in (0 : ℝ)..1, Real.exp (-t ^ 2)) +
        (∫ t in (1 : ℝ)..(5 / 2 : ℝ), Real.exp (-t ^ 2)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2)).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2)).intervalIntegrable 1 (5 / 2))).symm
  have h01 : (26 / 35 : ℝ) ≤ ∫ t in (0 : ℝ)..1, Real.exp (-t ^ 2) := by
    have hpoly : (∫ t in (0 : ℝ)..1, (1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6 : ℝ)) = 26 / 35 := by
      have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ s - s ^ 3 / 3 + s ^ 5 / 10 - s ^ 7 / 42)
            (1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6) t := by
        intro t _
        have h1 : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
        have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t := by
          simpa using ((hasDerivAt_pow 3 t).div_const 3).congr_deriv (by ring)
        have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 5 / 10) (t ^ 4 / 2) t := by
          simpa using ((hasDerivAt_pow 5 t).div_const 10).congr_deriv (by ring)
        have h4 : HasDerivAt (fun s : ℝ ↦ s ^ 7 / 42) (t ^ 6 / 6) t := by
          simpa using ((hasDerivAt_pow 7 t).div_const 42).congr_deriv (by ring)
        exact ((h1.sub h2).add h3).sub h4
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun t : ℝ ↦ 1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6).intervalIntegrable
          0 1)]
      norm_num
    rw [← hpoly]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous fun t : ℝ ↦ 1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6).intervalIntegrable
        0 1)
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2)).intervalIntegrable 0 1)
      fun t _ ↦ ?_
    have hc := cubic_le_exp_neg (sq_nonneg t)
    linarith [show (t ^ 2) ^ 2 / 2 = t ^ 4 / 2 by ring,
      show (t ^ 2) ^ 3 / 6 = t ^ 6 / 6 by ring]
  have h12 : (299 / 4800 : ℝ) ≤ ∫ t in (1 : ℝ)..(5 / 2 : ℝ), Real.exp (-t ^ 2) := by
    have hsplit_a : (∫ t in (1 : ℝ)..(5 / 2 : ℝ), Real.exp (-t ^ 2)) =
        (∫ t in (1 : ℝ)..(9 / 8 : ℝ), Real.exp (-t ^ 2)) +
          (∫ t in (9 / 8 : ℝ)..(5 / 2 : ℝ), Real.exp (-t ^ 2)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2)).intervalIntegrable 1 (9 / 8))
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2)).intervalIntegrable
          (9 / 8) (5 / 2))).symm
    have hsplit_b : (∫ t in (9 / 8 : ℝ)..(5 / 2 : ℝ), Real.exp (-t ^ 2)) =
        (∫ t in (9 / 8 : ℝ)..(5 / 4 : ℝ), Real.exp (-t ^ 2)) +
          (∫ t in (5 / 4 : ℝ)..(5 / 2 : ℝ), Real.exp (-t ^ 2)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2)).intervalIntegrable
          (9 / 8) (5 / 4))
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2)).intervalIntegrable
          (5 / 4) (5 / 2))).symm
    have hsplit_c : (∫ t in (5 / 4 : ℝ)..(5 / 2 : ℝ), Real.exp (-t ^ 2)) =
        (∫ t in (5 / 4 : ℝ)..(3 / 2 : ℝ), Real.exp (-t ^ 2)) +
          (∫ t in (3 / 2 : ℝ)..(5 / 2 : ℝ), Real.exp (-t ^ 2)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2)).intervalIntegrable
          (5 / 4) (3 / 2))
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2)).intervalIntegrable
          (3 / 2) (5 / 2))).symm
    have hsplit_d : (∫ t in (3 / 2 : ℝ)..(5 / 2 : ℝ), Real.exp (-t ^ 2)) =
        (∫ t in (3 / 2 : ℝ)..2, Real.exp (-t ^ 2)) +
          (∫ t in (2 : ℝ)..(5 / 2 : ℝ), Real.exp (-t ^ 2)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2)).intervalIntegrable (3 / 2) 2)
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2)).intervalIntegrable
          2 (5 / 2))).symm
    have ha := integral_exp_neg_sq_ge_of_Icc (a := (1 : ℝ)) (b := 9 / 8) zero_le_one (by norm_num)
    have hb := integral_exp_neg_sq_ge_of_Icc (a := (9 / 8 : ℝ)) (b := 5 / 4) (by norm_num)
      (by norm_num)
    have hc := integral_exp_neg_sq_ge_of_Icc (a := (5 / 4 : ℝ)) (b := 3 / 2) (by norm_num)
      (by norm_num)
    have hd := integral_exp_neg_sq_ge_of_Icc (a := (3 / 2 : ℝ)) (b := 2) (by norm_num) (by norm_num)
    have he_nn : 0 ≤ ∫ t in (2 : ℝ)..(5 / 2 : ℝ), Real.exp (-t ^ 2) :=
      intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦ (Real.exp_pos _).le
    have he1 : (1 / 5 : ℝ) ≤ Real.exp (-(9 / 8 : ℝ) ^ 2) := by
      have h := one_sub_div_pow_le_exp_neg (u := (9 / 8 : ℝ) ^ 2) (n := 4) (by norm_num)
        (by norm_num)
      exact le_trans (by norm_num) h
    have he2 : (1 / 8 : ℝ) ≤ Real.exp (-(5 / 4 : ℝ) ^ 2) := by
      have h := one_sub_div_pow_le_exp_neg (u := (5 / 4 : ℝ) ^ 2) (n := 4) (by norm_num)
        (by norm_num)
      exact le_trans (by norm_num) h
    have he3 : (1 / 15 : ℝ) ≤ Real.exp (-(3 / 2 : ℝ) ^ 2) := by
      have h := one_sub_div_pow_le_exp_neg (u := (3 / 2 : ℝ) ^ 2) (n := 8) (by norm_num)
        (by norm_num)
      exact le_trans (by norm_num) h
    have he4 : (1 / 100 : ℝ) ≤ Real.exp (-(2 : ℝ) ^ 2) := by
      have h := one_sub_div_pow_le_exp_neg (u := (2 : ℝ) ^ 2) (n := 16) (by norm_num) (by norm_num)
      exact le_trans (by norm_num) h
    linarith
  have hint_gt : (805 / 1000 : ℝ) ≤ ∫ t in (0 : ℝ)..3, Real.exp (-t ^ 2) := by
    linarith
  have hdiv : (2000 / 1780 : ℝ) < 2 / √π :=
    (div_lt_div_iff₀ (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos)).mpr (by linarith)
  nlinarith

/-- Joint intended-domain non-vacuity witness for Theorem 1 on the 3-sector Nifty portfolio at
`\tau = 2.0` (`2 : ℝ`) and `\beta = 0.95` (`19 / 20`): the strictly interior portfolio
`x = (1 / 10, 2 / 5, 1 / 2)` satisfies both the deterministic SOCP constraint (`\eqref{eq22}`) and
the Gaussian chance constraint (`\eqref{eq20}`). -/
theorem exists_niftyNormalFeasible :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ζ : Fin 3 → Ω → ℝ) (x : Fin 3 → ℝ),
      IsProbabilityMeasure P ∧
      iIndepFun ζ P ∧
      (∀ j, HasLaw (ζ j) (gaussianReal 0 1) P) ∧
      (∀ j, 0 < x j) ∧
      x ∈ normalRobustCounterpartFeasibleSet niftyNominalReturn niftyShiftScale
        (fun _ ↦ 0) (fun _ ↦ 1) (2 : ℝ) niftyConfidence ∧
      x ∈ chancePortfolioFeasibleSet P niftyNominalReturn (diagShiftVec niftyShiftScale)
        ζ (2 : ℝ) niftyConfidence := by
  let P : Measure (Fin 3 → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let ζ : Fin 3 → (Fin 3 → ℝ) → ℝ := fun j ω ↦ ω j
  let x : Fin 3 → ℝ := ![1 / 10, 2 / 5, 1 / 2]
  have hindep : iIndepFun ζ P := iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hζ : ∀ j, HasLaw (ζ j) (gaussianReal 0 1) P :=
    fun j ↦ (measurePreserving_eval (fun _ : Fin 3 ↦ gaussianReal 0 1) j).hasLaw
  have hζ' : ∀ j, HasLaw (ζ j) (gaussianReal (0 : ℝ) ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩) P := by
    intro j
    convert hζ j
    congr 1
    ext
    change (1 : ℝ) ^ 2 = 1
    norm_num
  have hx_pos : ∀ j, 0 < x j := fun j ↦ by fin_cases j <;> norm_num [x]
  have hprob : IsProbDist x := by
    rw [isProbDist_iff]
    exact ⟨fun j ↦ (hx_pos j).le, by rw [Fin.sum_univ_three]; norm_num [x]⟩
  have hβ : niftyConfidence ∈ Ioo (0 : ℝ) 1 := by
    norm_num [niftyConfidence]
  have hsocp : normalSOCPConstraint niftyNominalReturn niftyShiftScale
      (fun _ ↦ 0) (fun _ ↦ 1) (2 : ℝ) niftyConfidence x := by
    rw [niftyNormalSOCPConstraint_iff]
    have herf_bd : (-3 : ℝ) ≤ Real.erfInv (-9 / 10 : ℝ) := by
      rw [Real.le_erfInv_iff ⟨by norm_num, by norm_num⟩, TauCeti.Real.erf_neg]
      linarith [erf_three_ge_nine_tenths]
    have hsqrt2 : √2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_iff]
      norm_num
    have hstd_le :
        √((1 / 25 : ℝ) * x 0 ^ 2 + (1 / 100 : ℝ) * x 1 ^ 2 + (9 / 100 : ℝ) * x 2 ^ 2) ≤
          1 / 6 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
      norm_num
    have hstd_nn :
        0 ≤ √((1 / 25 : ℝ) * x 0 ^ 2 + (1 / 100 : ℝ) * x 1 ^ 2 + (9 / 100 : ℝ) * x 2 ^ 2) :=
      Real.sqrt_nonneg _
    have hprod_ge : (-3 : ℝ) * (1 / 4 : ℝ) ≤
        √2 * Real.erfInv (-9 / 10 : ℝ) *
          √((1 / 25 : ℝ) * x 0 ^ 2 + (1 / 100 : ℝ) * x 1 ^ 2 + (9 / 100 : ℝ) * x 2 ^ 2) := by
      have h1 : (-3 : ℝ) * (1 / 6 : ℝ) ≤
          Real.erfInv (-9 / 10 : ℝ) *
            √((1 / 25 : ℝ) * x 0 ^ 2 + (1 / 100 : ℝ) * x 1 ^ 2 + (9 / 100 : ℝ) * x 2 ^ 2) := by
        nlinarith
      nlinarith [Real.sqrt_nonneg 2]
    have hret : (2609 / 1000 : ℝ) * x 0 - (143 / 100 : ℝ) * x 1 + (6329 / 1000 : ℝ) * x 2 =
        28534 / 10000 := by
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
      norm_num
    linarith
  have hmem_socp : x ∈ normalRobustCounterpartFeasibleSet niftyNominalReturn niftyShiftScale
      (fun _ ↦ 0) (fun _ ↦ 1) (2 : ℝ) niftyConfidence := ⟨hprob, hsocp⟩
  have hmem_cc := hmem_socp
  rw [normalRobustCounterpartFeasibleSet_eq_chancePortfolioFeasibleSet hindep hζ' hβ] at hmem_cc
  exact ⟨Fin 3 → ℝ, inferInstance, P, ζ, x, inferInstance, hindep, hζ, hx_pos, hmem_socp, hmem_cc⟩

/-- Joint intended-domain non-vacuity witness for Theorem 3 on the 3-sector Nifty portfolio at
`\tau = 1.706` (`1706 / 1000`) and `\beta = 0.95` (`19 / 20`): the strictly interior portfolio
`x = (1 / 5, 1 / 2, 3 / 10)` has positive shifts, pairwise distinct effective exponential rates
`(25, 20, 100 / 9)`, and satisfies both the nonlinear deterministic constraint (`\eqref{eq23}`)
and the exponential chance constraint (`\eqref{eq20}`). -/
theorem exists_niftyExpFeasible :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ζ : Fin 3 → Ω → ℝ) (x : Fin 3 → ℝ),
      IsProbabilityMeasure P ∧
      iIndepFun ζ P ∧
      (∀ j, HasLaw (ζ j) (expMeasure 1) P) ∧
      (∀ j, 0 < x j) ∧
      x ∈ expRobustCounterpartFeasibleSet niftyNominalReturn niftyShiftScale (fun _ ↦ 1)
        (1706 / 1000 : ℝ) niftyConfidence ∧
      x ∈ chancePortfolioFeasibleSet P niftyNominalReturn (diagShiftVec niftyShiftScale)
        ζ (1706 / 1000 : ℝ) niftyConfidence := by
  let P : Measure (Fin 3 → ℝ) := Measure.pi fun _ ↦ expMeasure 1
  let ζ : Fin 3 → (Fin 3 → ℝ) → ℝ := fun j ω ↦ ω j
  let x : Fin 3 → ℝ := ![1 / 5, 1 / 2, 3 / 10]
  have hlam : ∀ _ : Fin 3, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  have _ : IsProbabilityMeasure (expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have _ : IsProbabilityMeasure P := Measure.pi.instIsProbabilityMeasure _
  have hindep : iIndepFun ζ P := iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hζ : ∀ j, HasLaw (ζ j) (expMeasure 1) P :=
    fun j ↦ (measurePreserving_eval (fun _ : Fin 3 ↦ expMeasure 1) j).hasLaw
  have hx_pos : ∀ j, 0 < x j := fun j ↦ by fin_cases j <;> norm_num [x]
  have hprob : IsProbDist x := by
    rw [isProbDist_iff]
    exact ⟨fun j ↦ (hx_pos j).le, by rw [Fin.sum_univ_three]; norm_num [x]⟩
  have hw : ∀ j, 0 < niftyShiftScale j * x j := fun j ↦ by
    fin_cases j <;> norm_num [niftyShiftScale, x]
  have hdiff : Pairwise fun k l ↦
      niftyShiftScale k * x k * 1 - niftyShiftScale l * x l * 1 ≠ 0 := by
    intro k l hkl
    fin_cases k <;> fin_cases l <;> simp_all [niftyShiftScale, x] <;> norm_num
  have hgap : niftyNominalReturn ⬝ᵥ x ≤ (1706 / 1000 : ℝ) := by
    simp only [dotProduct, Fin.sum_univ_three, niftyNominalReturn, x, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply]
    norm_num
  let w : Fin 3 → ℝ := fun j ↦ niftyShiftScale j * x j
  let r : Fin 3 → ℝ := fun j ↦ 1 / w j
  have hr : ∀ j, 0 < r j := fun j ↦ div_pos zero_lt_one (hw j)
  have hcdf_eq := cdf_weighted_exp_sum_eq_expRobustCounterpartLHS hlam hw hdiff hgap
  have hsum_law : HasLaw (fun ω ↦ ∑ j : Fin 3, ζ j ω * w j)
      (TauCeti.Probability.hypoexponentialMeasure r) P :=
    hasLaw_weighted_exp_sum (x := w) hindep hζ hw
  have hw0_law : HasLaw (fun ω ↦ ζ 0 ω * w 0) (expMeasure (r 0)) P := by
    have hmul := HasLaw.comp ⟨by fun_prop, TauCeti.Probability.expMeasure_map_const_mul (r := 1)
      (hw 0)⟩ (hζ 0)
    exact hmul.congr (Filter.Eventually.of_forall fun ω ↦ by dsimp [Function.comp]; ring)
  have hae_pos : ∀ᵐ ω ∂P, ∀ j : Fin 3, 0 < ζ j ω * w j := by
    rw [ae_all_iff]
    intro j
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hζ j)] with ω hω
    exact mul_pos hω (hw j)
  have hsubset : ∀ᵐ ω ∂P,
      ∑ j : Fin 3, ζ j ω * w j ≤ (1706 / 1000 : ℝ) - niftyNominalReturn ⬝ᵥ x →
        ζ 0 ω * w 0 ≤ (1706 / 1000 : ℝ) - niftyNominalReturn ⬝ᵥ x := by
    filter_upwards [hae_pos] with ω hω hle
    rw [Fin.sum_univ_three] at hle
    linarith [(hω 1).le, (hω 2).le]
  have hcdf_le_w0 :
      ProbabilityTheory.cdf (TauCeti.Probability.hypoexponentialMeasure r)
        ((1706 / 1000 : ℝ) - niftyNominalReturn ⬝ᵥ x) ≤
        ProbabilityTheory.cdf (expMeasure (r 0))
          ((1706 / 1000 : ℝ) - niftyNominalReturn ⬝ᵥ x) := by
    rw [← hsum_law.map_eq, ← hw0_law.map_eq, cdf_eq_real, cdf_eq_real,
      map_measureReal_apply_of_aemeasurable hsum_law.aemeasurable measurableSet_Iic,
      map_measureReal_apply_of_aemeasurable hw0_law.aemeasurable measurableSet_Iic]
    exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsubset)
  have hw0_cdf_le :
      ProbabilityTheory.cdf (expMeasure (r 0))
        ((1706 / 1000 : ℝ) - niftyNominalReturn ⬝ᵥ x) ≤ (1 / 20 : ℝ) := by
    have hz_nn : 0 ≤ (1706 / 1000 : ℝ) - niftyNominalReturn ⬝ᵥ x := sub_nonneg.mpr hgap
    rw [ProbabilityTheory.cdf_expMeasure_eq (hr 0), ite_eq_left hz_nn]
    have hexp_ge : 1 - r 0 * ((1706 / 1000 : ℝ) - niftyNominalReturn ⬝ᵥ x) ≤
        Real.exp (-(r 0 * ((1706 / 1000 : ℝ) - niftyNominalReturn ⬝ᵥ x))) := by
      linarith [Real.add_one_le_exp (-(r 0 * ((1706 / 1000 : ℝ) - niftyNominalReturn ⬝ᵥ x)))]
    have hnum : r 0 * ((1706 / 1000 : ℝ) - niftyNominalReturn ⬝ᵥ x) ≤ (1 / 20 : ℝ) := by
      dsimp [r, w]
      simp only [dotProduct, Fin.sum_univ_three, niftyNominalReturn, niftyShiftScale, x,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
      norm_num
    linarith
  have hcon : expRobustCounterpartConstraint niftyNominalReturn niftyShiftScale (fun _ ↦ 1)
      (1706 / 1000 : ℝ) niftyConfidence x := by
    rw [expRobustCounterpartConstraint_def, ← hcdf_eq]
    have hconf : 1 - niftyConfidence = (1 / 20 : ℝ) := by norm_num [niftyConfidence]
    linarith
  have hmem_exp : x ∈ expRobustCounterpartFeasibleSet niftyNominalReturn niftyShiftScale (fun _ ↦ 1)
      (1706 / 1000 : ℝ) niftyConfidence :=
    ⟨hprob, hw, hdiff, hgap, hcon⟩
  have hmem_cc :=
    (expRobustCounterpart_feasible_iff_chancePortfolio hindep hζ hlam hw hdiff hgap).mp hmem_exp
  exact ⟨Fin 3 → ℝ, inferInstance, P, ζ, x, inferInstance, hindep, hζ, hx_pos, hmem_exp, hmem_cc⟩

/-! ### 4. Euclidean Dissimilarity Matrix Analysis (Subsection 4.4, Tables 2--4) -/

/-- Euclidean dissimilarity matrix `D_{pq} = √(∑_{k : Fin n} (v p k - v q k)^2)` between `m`
risk-return profiles of length `n` (Subsection 4.4, p. 11). -/
noncomputable def euclideanDissimilarityMatrix {m n : ℕ} (v : Fin m → Fin n → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun p q ↦ √(∑ k : Fin n, (v p k - v q k) ^ 2)

/-- Definitional unfolding of `euclideanDissimilarityMatrix`. -/
theorem euclideanDissimilarityMatrix_def {m n : ℕ} (v : Fin m → Fin n → ℝ) :
    euclideanDissimilarityMatrix v =
      Matrix.of fun p q ↦ √(∑ k : Fin n, (v p k - v q k) ^ 2) := rfl

/-- Nonnegativity of every entry of `euclideanDissimilarityMatrix`. -/
theorem euclideanDissimilarityMatrix_nonneg {m n : ℕ} (v : Fin m → Fin n → ℝ)
    (p q : Fin m) :
    0 ≤ euclideanDissimilarityMatrix v p q :=
  Real.sqrt_nonneg _

/-- Zero diagonal of `euclideanDissimilarityMatrix`: `D_{pp} = 0`. -/
@[simp]
theorem euclideanDissimilarityMatrix_self {m n : ℕ} (v : Fin m → Fin n → ℝ) (p : Fin m) :
    euclideanDissimilarityMatrix v p p = 0 := by
  simp [euclideanDissimilarityMatrix_def]

/-- Symmetry of `euclideanDissimilarityMatrix`: `D_{pq} = D_{qp}`. -/
theorem euclideanDissimilarityMatrix_symm {m n : ℕ} (v : Fin m → Fin n → ℝ) (p q : Fin m) :
    euclideanDissimilarityMatrix v p q = euclideanDissimilarityMatrix v q p := by
  simp only [euclideanDissimilarityMatrix_def, Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Triangle inequality for `euclideanDissimilarityMatrix`: `D_{pr} ≤ D_{pq} + D_{qr}`. -/
theorem euclideanDissimilarityMatrix_triangle {m n : ℕ} (v : Fin m → Fin n → ℝ)
    (p q r : Fin m) :
    euclideanDissimilarityMatrix v p r ≤
      euclideanDissimilarityMatrix v p q + euclideanDissimilarityMatrix v q r := by
  let e : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦ WithLp.toLp 2 (v i)
  have hnorm : ∀ a b : Fin m,
      euclideanDissimilarityMatrix v a b = ‖e a - e b‖ := by
    intro a b
    rw [euclideanDissimilarityMatrix_def, Matrix.of_apply, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    rfl
  rw [hnorm p r, hnorm p q, hnorm q r]
  exact norm_sub_le_norm_sub_add_norm_sub (e p) (e q) (e r)

/-- Optimal portfolio risk profiles across the 11 target return levels
`\tau ∈ {1.5, 1.7, ..., 3.5}` for the Nominal (index `0`, Table 2), Robust Normal (index `1`,
Table 3), and Robust Exponential (index `2`, Table 4) models. -/
noncomputable def niftyModelRisks : Fin 3 → Fin 11 → ℝ :=
  ![![27788 / 10000, 28585 / 10000, 29535 / 10000, 30638 / 10000, 31893 / 10000,
      33301 / 10000, 34861 / 10000, 36574 / 10000, 38440 / 10000, 40459 / 10000, 42630 / 10000],
    ![28546 / 10000, 29547 / 10000, 30723 / 10000, 32075 / 10000, 33602 / 10000,
      35307 / 10000, 37188 / 10000, 39248 / 10000, 41485 / 10000, 43901 / 10000, 46494 / 10000],
    ![29906 / 10000, 30447 / 10000, 32087 / 10000, 32045 / 10000, 33701 / 10000,
      34324 / 10000, 35955 / 10000, 37287 / 10000, 38042 / 10000, 42021 / 10000, 45184 / 10000]]

/-- Exact squared pairwise Euclidean dissimilarities computed from the 4-decimal-place risk
tables (`niftyModelRisks`, Tables 2--4). -/
theorem niftyDissimilarityMatrix_sq_entries :
    (euclideanDissimilarityMatrix niftyModelRisks 0 1) ^ 2 = 60536128 / 100000000 ∧
      (euclideanDissimilarityMatrix niftyModelRisks 0 2) ^ 2 = 31587083 / 100000000 ∧
      (euclideanDissimilarityMatrix niftyModelRisks 1 2) ^ 2 = 27967645 / 100000000 := by
  have hr0 : niftyModelRisks 0 =
      ![27788 / 10000, 28585 / 10000, 29535 / 10000, 30638 / 10000, 31893 / 10000,
        33301 / 10000, 34861 / 10000, 36574 / 10000, 38440 / 10000, 40459 / 10000,
        42630 / 10000] := rfl
  have hr1 : niftyModelRisks 1 =
      ![28546 / 10000, 29547 / 10000, 30723 / 10000, 32075 / 10000, 33602 / 10000,
        35307 / 10000, 37188 / 10000, 39248 / 10000, 41485 / 10000, 43901 / 10000,
        46494 / 10000] := rfl
  have hr2 : niftyModelRisks 2 =
      ![29906 / 10000, 30447 / 10000, 32087 / 10000, 32045 / 10000, 33701 / 10000,
        34324 / 10000, 35955 / 10000, 37287 / 10000, 38042 / 10000, 42021 / 10000,
        45184 / 10000] := rfl
  simp only [euclideanDissimilarityMatrix_def, Matrix.of_apply, hr0, hr1, hr2]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine ⟨?_, ?_, ?_⟩
  · simp [Fin.sum_univ_succ]
    norm_num
  · simp [Fin.sum_univ_succ]
    norm_num
  · simp [Fin.sum_univ_succ]
    norm_num

end Papers.arxiv_2311_04577
