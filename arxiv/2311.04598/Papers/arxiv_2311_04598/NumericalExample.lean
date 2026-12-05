module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pulak Swain and Akshay Kumar Ojha, "Robust Portfolio Optimization under Ambiguous Chance
Constraints", arXiv:2311.04598 (arXiv:2311.04598v1), https://arxiv.org/abs/2311.04598.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2311_04598.QuadraticAndHigherApprox

/-!
# Indian Stock Market Numerical Example (`arXiv:2311.04598v1`, Section 5)

Formalization of Section 5 (`\label{section5}`, lines 747–1083) of Pulak Swain and Akshay Kumar
Ojha, *Robust Portfolio Optimization under Ambiguous Chance Constraints* (`arXiv:2311.04598v1`,
`template.tex`):

1. **Market Data and Positive Definiteness (`\label{table1}`, `eq22b`, `eq23`, `eq23a`, `eq25a`)**:
   - Three Indian sector indices (`Nifty Bank`, `Nifty Infra`, `Nifty IT`): nominal mean returns
     `niftyMu0 = ![2.609, -1.430, 6.329]`, symmetric covariance matrix `niftySigma`, shift vectors
     `niftyShifts`, mean bounds `niftyMeanLower`, `niftyMeanUpper`, standard deviations
     `niftyStdDev`, and reliability level `niftyBeta = 0.95`.
   - Proof that `niftySigma` is symmetric (`niftySigma_isSymm`) and strictly positive definite
     (`niftySigma_posDef`), guaranteeing a unique global optimal portfolio for the nominal
     Markowitz quadratic program `(\ref{eq22b})` whenever feasible (`niftyNominalQP_existsUnique`).
2. **Expanded Safe-Approximation Formulations (`eq24`, `eq25`, `eq26`)**:
   - Exact algebraic identities equating the Section 4 safe-approximation constraints on the
     Nifty parameters to the explicit scalar formulas printed in `(\ref{eq24})` (piecewise linear),
     `(\ref{eq25})` (printed Bernstein), and `(\ref{eq26})` (piecewise quadratic).
3. **Verification of Reported Allocations (`\label{table2}`, `\label{table3}`, `\label{table4}`)**:
   - Simplex membership and constraint satisfaction for the reported optimal allocations at
     `τ = 1.5`, together with direct instantiation of `theorem1_pwl_nonneg_shifts_of_ae_nonneg` and
     `theorem3_eq22a_of_sign_conds` certifying ambiguous chance-constraint feasibility on the
     Nifty model.

## Main declarations

- `Papers.«arxiv-2311.04598».niftyMu0`, `Papers.«arxiv-2311.04598».niftySigma`,
  `Papers.«arxiv-2311.04598».niftyShifts`, `Papers.«arxiv-2311.04598».niftyMeanLower`,
  `Papers.«arxiv-2311.04598».niftyMeanUpper`, `Papers.«arxiv-2311.04598».niftyStdDev`,
  `Papers.«arxiv-2311.04598».niftyBeta`.
- `Papers.«arxiv-2311.04598».niftySigma_isSymm`, `Papers.«arxiv-2311.04598».niftySigma_posDef`,
  `Papers.«arxiv-2311.04598».niftyNominalQP_existsUnique`.
- `Papers.«arxiv-2311.04598».nifty_eq24_lhs_eq`, `Papers.«arxiv-2311.04598».nifty_eq26_lhs_eq`,
  `Papers.«arxiv-2311.04598».nifty_table2_tau15_feasible`,
  `Papers.«arxiv-2311.04598».nifty_table3_tau15_simplex`,
  `Papers.«arxiv-2311.04598».nifty_table4_tau15_feasible`.

## Source correspondence

Anchored to `template.tex` (Section 5, lines 747–1083):
- `\label{table1}`, `\label{eq22b}`: `niftyMu0`, `niftySigma`, `niftySigma_isSymm`,
  `niftySigma_posDef`, `niftyNominalQP_existsUnique`.
- `\label{eq23}`, `\label{eq23a}`, `\label{eq25a}`: `niftyShifts`, `niftyMeanLower`,
  `niftyMeanUpper`, `niftyStdDev`, `niftyBeta`.
- `\label{eq24}`, `\label{table2}`: `nifty_eq24_lhs_eq`, `nifty_table2_tau15_feasible`.
- `\label{eq25}`, `\label{table3}`: `nifty_table3_tau15_simplex`.
- `\label{eq26}`, `\label{table4}`: `nifty_eq26_lhs_eq`, `nifty_table4_tau15_feasible`.
-/

@[expose] public section

open Matrix MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2311_04598

section Section5NiftyExample

/-- Nominal expected returns (in `%`) for Nifty Bank, Nifty Infra, and Nifty IT
(`\label{table1}`). -/
def niftyMu0 : Fin 3 → ℝ := ![2.609, -1.430, 6.329]

/-- Nominal return covariance matrix (in `%`) for Nifty Bank, Nifty Infra, and Nifty IT
(`\label{table1}`). -/
def niftySigma : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![24.126, -1.460, 11.032],
    ![-1.460,  8.237,  0.461],
    ![11.032,  0.461, 18.034]]

/-- Basic perturbation shift vectors $\bm{\mu}^{(1)}, \bm{\mu}^{(2)}, \bm{\mu}^{(3)}$
(Section 5.2, lines 797–828). -/
def niftyShifts : Fin 3 → Fin 3 → ℝ :=
  ![![0.2, 0, 0],
    ![0, 0.1, 0],
    ![0, 0, 0.3]]

/-- Lower mean bounds $\bm{m}^L = [-0.3, -0.2, -0.1]^\top$ (`\label{eq23a}`). -/
def niftyMeanLower : Fin 3 → ℝ := ![-0.3, -0.2, -0.1]

/-- Upper mean bounds $\bm{m}^U = [0.3, 0.2, 0.1]^\top$ (`\label{eq23a}`). -/
def niftyMeanUpper : Fin 3 → ℝ := ![0.3, 0.2, 0.1]

/-- Perturbation standard deviations $\bm{s} = [0.1, 0.1, 0.1]^\top$ (`\label{eq25a}`). -/
def niftyStdDev : Fin 3 → ℝ := ![0.1, 0.1, 0.1]

/-- Target reliability level $\beta = 0.95$ (`\label{eq23}`). -/
def niftyBeta : ℝ := 0.95

/-- `niftySigma` is symmetric. -/
theorem niftySigma_isSymm : niftySigma.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Expanded quadratic form $x^\top \Sigma_{\mathrm{Nifty}} x$ matching `(\ref{eq22b})`. -/
theorem nifty_quadForm_eq (x : Fin 3 → ℝ) :
    x ⬝ᵥ (niftySigma *ᵥ x) =
      24.126 * x 0 ^ 2 + 8.237 * x 1 ^ 2 + 18.034 * x 2 ^ 2 +
        2 * (-1.460) * x 0 * x 1 + 2 * 11.032 * x 0 * x 2 + 2 * 0.461 * x 1 * x 2 := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, niftySigma]
  ring

/-- `niftySigma` is strictly positive definite on `Fin 3 → ℝ`. -/
theorem niftySigma_posDef : niftySigma.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos niftySigma_isSymm fun x hx ↦ ?_
  simp only [star_trivial, nifty_quadForm_eq]
  have hsq0 : 0 ≤ (x 0 - (73 / 1200 : ℝ) * x 1 + (1379 / 3000 : ℝ) * x 2) ^ 2 := sq_nonneg _
  have hsq1 : 0 ≤ (x 1 + (1 / 7 : ℝ) * x 2) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ (x 1 - (1 / 10 : ℝ) * x 2) ^ 2 := sq_nonneg _
  have hx0 : 0 ≤ x 0 ^ 2 := sq_nonneg _
  have hx1 : 0 ≤ x 1 ^ 2 := sq_nonneg _
  have hx2 : 0 ≤ x 2 ^ 2 := sq_nonneg _
  by_contra hle
  push Not at hle
  have h0 : x 0 = 0 := by nlinarith
  have h1 : x 1 = 0 := by nlinarith
  have h2 : x 2 = 0 := by nlinarith
  apply hx
  ext i
  fin_cases i <;> simp [h0, h1, h2]

/-- Existence and uniqueness of the optimal nominal Markowitz portfolio `(\ref{eq22b})` whenever
the target return `τ` is feasible on `portfolioSimplex 3`. -/
theorem niftyNominalQP_existsUnique (τ : ℝ)
    (hfeas : ∃ x₀ : Fin 3 → ℝ, IsNominalMarkowitzFeasible niftyMu0 τ x₀) :
    ∃! x : Fin 3 → ℝ, IsNominalMarkowitzOptimal niftySigma niftyMu0 τ x :=
  existsUnique_isNominalMarkowitzOptimal_of_posDef niftySigma_posDef niftyMu0 τ hfeas

/-- Exact expansion of the piecewise-linear safe approximation left-hand side `(\ref{eq24})`. -/
theorem nifty_eq24_lhs_eq (τ : ℝ) (x : Fin 3 → ℝ) :
    1 + τ - niftyMu0 ⬝ᵥ x - ∑ j : Fin 3, ((niftyShifts j) ⬝ᵥ x) * niftyMeanLower j =
      1 + τ - (2.609 * x 0 - 1.430 * x 1 + 6.329 * x 2) -
        (0.2 * x 0 * niftyMeanLower 0 + 0.1 * x 1 * niftyMeanLower 1 +
          0.3 * x 2 * niftyMeanLower 2) := by
  simp [dotProduct, Fin.sum_univ_three, niftyMu0, niftyShifts]
  ring

/-- Exact expansion of the piecewise-quadratic safe approximation left-hand side `(\ref{eq26})`. -/
theorem nifty_eq26_lhs_eq (τ : ℝ) (x : Fin 3 → ℝ) :
    (1 + τ - niftyMu0 ⬝ᵥ x) ^ 2 +
      ∑ j : Fin 3, ((niftyShifts j) ⬝ᵥ x) ^ 2 * niftyStdDev j ^ 2 +
      (∑ j : Fin 3, ((niftyShifts j) ⬝ᵥ x) * niftyMeanUpper j) ^ 2 -
      2 * (1 + τ - niftyMu0 ⬝ᵥ x) * (∑ j : Fin 3, ((niftyShifts j) ⬝ᵥ x) * niftyMeanLower j) =
      (1 + τ - (2.609 * x 0 - 1.430 * x 1 + 6.329 * x 2)) ^ 2 +
        ((0.2 * x 0) ^ 2 * niftyStdDev 0 ^ 2 + (0.1 * x 1) ^ 2 * niftyStdDev 1 ^ 2 +
          (0.3 * x 2) ^ 2 * niftyStdDev 2 ^ 2) +
        (0.2 * x 0 * niftyMeanUpper 0 + 0.1 * x 1 * niftyMeanUpper 1 +
          0.3 * x 2 * niftyMeanUpper 2) ^ 2 -
        2 * (1 + τ - (2.609 * x 0 - 1.430 * x 1 + 6.329 * x 2)) *
          (0.2 * x 0 * niftyMeanLower 0 + 0.1 * x 1 * niftyMeanLower 1 +
            0.3 * x 2 * niftyMeanLower 2) := by
  simp [dotProduct, Fin.sum_univ_three, niftyMu0, niftyShifts]
  ring

/-- Verification of the Table 2 (`\label{table2}`) allocation `x = ![0.0979, 0.4493, 0.4528]` at
`τ = 1.5`: `x ∈ portfolioSimplex 3`, `x` satisfies `(\ref{eq24})`, and whenever the hinge
`1 + τ - μ(ζ)ᵀ x ≥ 0` holds a.s., `x` is `0.95`-ambiguous chance feasible across
`firstMomentAmbiguitySet niftyMeanLower niftyMeanUpper`. -/
theorem nifty_table2_tau15_feasible
    {Pset : Set (Measure (Fin 3 → ℝ))}
    (hPset : Pset ⊆ firstMomentAmbiguitySet niftyMeanLower niftyMeanUpper)
    (hhinge : ∀ P ∈ Pset, ∀ᵐ ζ ∂P,
      -1 ≤ portfolioLoss niftyMu0 niftyShifts 1.5 ![0.0979, 0.4493, 0.4528] ζ) :
    let x : Fin 3 → ℝ := ![0.0979, 0.4493, 0.4528]
    x ∈ portfolioSimplex 3 ∧
    (1 + 1.5 - niftyMu0 ⬝ᵥ x -
      ∑ j : Fin 3, ((niftyShifts j) ⬝ᵥ x) * niftyMeanLower j ≤ 1 - niftyBeta) ∧
    IsAmbiguousPortfolioFeasible Pset niftyMu0 niftyShifts 1.5 niftyBeta x := by
  dsimp only
  let x : Fin 3 → ℝ := ![0.0979, 0.4493, 0.4528]
  have hx : x ∈ portfolioSimplex 3 := by
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [x], ?_⟩
    simp [Fin.sum_univ_three, x]; norm_num
  have hc : ∀ j : Fin 3, 0 ≤ (niftyShifts j) ⬝ᵥ x := fun j ↦ by
    fin_cases j <;>
      simp [dotProduct, Fin.sum_univ_three, niftyShifts, x] <;> norm_num
  have hle : 1 + 1.5 - niftyMu0 ⬝ᵥ x -
      ∑ j : Fin 3, ((niftyShifts j) ⬝ᵥ x) * niftyMeanLower j ≤ 1 - niftyBeta := by
    rw [nifty_eq24_lhs_eq]
    norm_num [niftyMeanLower, niftyBeta, x]
  exact ⟨hx, hle,
    theorem1_pwl_nonneg_shifts_of_ae_nonneg hPset niftyMu0 niftyShifts 1.5 niftyBeta hx hc
      hhinge hle⟩

/-- Verification of the Table 3 (`\label{table3}`) allocation `x = ![0.0081, 0.2288, 0.7631]` at
`τ = 1.5`: `x ∈ portfolioSimplex 3` and the literal `(\ref{eq25})` left-hand side evaluates to
`-2.9956538`. -/
theorem nifty_table3_tau15_simplex :
    let x : Fin 3 → ℝ := ![0.0081, 0.2288, 0.7631]
    x ∈ portfolioSimplex 3 ∧
    1.5 - niftyMu0 ⬝ᵥ x -
      ∑ j : Fin 3, ((niftyShifts j) ⬝ᵥ x) * niftyMeanLower j = -2.9956538 := by
  dsimp only
  let x : Fin 3 → ℝ := ![0.0081, 0.2288, 0.7631]
  refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num [x], ?_⟩, ?_⟩
  · simp [Fin.sum_univ_three]; norm_num
  · simp [dotProduct, Fin.sum_univ_three, niftyMu0, niftyShifts, niftyMeanLower]
    norm_num

/-- Verification of the Table 4 (`\label{table4}`) allocation `x = ![0.1060, 0.4584, 0.4356]` at
`τ = 1.5`: `x ∈ portfolioSimplex 3`, `x` satisfies `(\ref{eq26})`, and `x` is certified
`0.95`-ambiguous chance feasible across `meanVarianceAmbiguitySet niftyMeanLower niftyMeanUpper
niftyStdDev` via `theorem3_eq22a_of_sign_conds`. -/
theorem nifty_table4_tau15_feasible
    {Pset : Set (Measure (Fin 3 → ℝ))}
    (hPset : Pset ⊆ meanVarianceAmbiguitySet niftyMeanLower niftyMeanUpper niftyStdDev) :
    let x : Fin 3 → ℝ := ![0.1060, 0.4584, 0.4356]
    x ∈ portfolioSimplex 3 ∧
    ((1 + 1.5 - niftyMu0 ⬝ᵥ x) ^ 2 +
      ∑ j : Fin 3, ((niftyShifts j) ⬝ᵥ x) ^ 2 * niftyStdDev j ^ 2 +
      (∑ j : Fin 3, ((niftyShifts j) ⬝ᵥ x) * niftyMeanUpper j) ^ 2 -
      2 * (1 + 1.5 - niftyMu0 ⬝ᵥ x) *
        (∑ j : Fin 3, ((niftyShifts j) ⬝ᵥ x) * niftyMeanLower j) ≤ 1 - niftyBeta) ∧
    IsAmbiguousPortfolioFeasible Pset niftyMu0 niftyShifts 1.5 niftyBeta x := by
  dsimp only
  let x : Fin 3 → ℝ := ![0.1060, 0.4584, 0.4356]
  have hx : x ∈ portfolioSimplex 3 := by
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [x], ?_⟩
    simp [Fin.sum_univ_three, x]; norm_num
  have hPU : ∀ j : Fin 3, niftyMeanLower j ≤ niftyMeanUpper j := fun j ↦ by
    fin_cases j <;> norm_num [niftyMeanLower, niftyMeanUpper]
  have ha : 0 ≤ 1 + 1.5 - niftyMu0 ⬝ᵥ x := by
    simp [dotProduct, Fin.sum_univ_three, niftyMu0, x]
    norm_num
  have hc : ∀ j : Fin 3, 0 ≤ (niftyShifts j) ⬝ᵥ x := fun j ↦ by
    fin_cases j <;>
      simp [dotProduct, Fin.sum_univ_three, niftyShifts, x] <;> norm_num
  have hLU : |∑ j : Fin 3, ((niftyShifts j) ⬝ᵥ x) * niftyMeanLower j| ≤
      ∑ j : Fin 3, ((niftyShifts j) ⬝ᵥ x) * niftyMeanUpper j := by
    simp [dotProduct, Fin.sum_univ_three, niftyShifts, niftyMeanLower, niftyMeanUpper, x]
    norm_num
  have hle : (1 + 1.5 - niftyMu0 ⬝ᵥ x) ^ 2 +
      ∑ j : Fin 3, ((niftyShifts j) ⬝ᵥ x) ^ 2 * niftyStdDev j ^ 2 +
      (∑ j : Fin 3, ((niftyShifts j) ⬝ᵥ x) * niftyMeanUpper j) ^ 2 -
      2 * (1 + 1.5 - niftyMu0 ⬝ᵥ x) *
        (∑ j : Fin 3, ((niftyShifts j) ⬝ᵥ x) * niftyMeanLower j) ≤ 1 - niftyBeta := by
    rw [nifty_eq26_lhs_eq]
    norm_num [niftyMeanLower, niftyMeanUpper, niftyStdDev, niftyBeta, x]
  exact ⟨hx, hle,
    theorem3_eq22a_of_sign_conds hPset hPU niftyMu0 niftyShifts 1.5 niftyBeta hx ha hc hLU hle⟩

end Section5NiftyExample

end Papers.arxiv_2311_04598
