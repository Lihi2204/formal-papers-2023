module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinchao Feng, Ming Zhong, "Learning
   Collective Behaviors from Observation", arXiv:2311.00875 (v1),
   https://arxiv.org/abs/2311.00875. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2311_00875.Models

/-!
# Gaussian Process Regression and Double-Kernel RKHS Representer Theorem

This module formalizes the second-order Newton-type interacting particle system, Gaussian process
prior covariance operators, negative log marginal likelihood (NLML), posterior mean and variance
predictors, the double-kernel GP--KRR representer theorem (Theorem 3.2 in Feng, Kulick, and
Tang, `arXiv:2311.00902` / Section 3.7 of `arXiv:2311.00875v1`), the second-order RKHS coercivity
condition (Definition 3.3), and a non-degenerate RKHS witness.

## Main declarations

- `Papers.arxiv_2311_00875.SecondOrderState`,
  `Papers.arxiv_2311_00875.secondOrderInteractionRhs`:
  second-order position--velocity state $(\mathbf{X}, \mathbf{V})$ and energy + alignment
  interaction right-hand side $\mathbf{f}_{\phi^E, \phi^A}(\mathbf{Y})$.
- `Papers.arxiv_2311_00875.obsRepresenterE`,
  `Papers.arxiv_2311_00875.obsRepresenterA`,
  `Papers.arxiv_2311_00875.inner_obsRepresenter_eq_secondOrderInteractionRhs`:
  Riesz evaluation representers in $\mathcal{H}_{K^E}$ and $\mathcal{H}_{K^A}$ for each
  observation coordinate $(m, l, i, c)$.
- `Papers.arxiv_2311_00875.gpCovMatrix`,
  `Papers.arxiv_2311_00875.regCovMatrix`,
  `Papers.arxiv_2311_00875.regCovMatrix_posDef`:
  induced observation covariance matrix $K_{\mathbf{f}_{\boldsymbol{\phi}}}(\mathbb{Y}, \mathbb{Y})$
  and strict positive definiteness of $K_{\mathbf{f}_{\boldsymbol{\phi}}} + \sigma^2 I$ for
  $\sigma \neq 0$.
- `Papers.arxiv_2311_00875.negLogMarginalLikelihood`,
  `Papers.arxiv_2311_00875.gpPosteriorMeanE`,
  `Papers.arxiv_2311_00875.gpPosteriorMeanA`,
  `Papers.arxiv_2311_00875.gpPosteriorVarE`,
  `Papers.arxiv_2311_00875.gpPosteriorVarA`,
  `Papers.arxiv_2311_00875.gpPosteriorVarE_le_prior`:
  negative log marginal likelihood, GP posterior mean and variance predictors, and variance
  reduction bound.
- `Papers.arxiv_2311_00875.regularizedEmpiricalRisk`,
  `Papers.arxiv_2311_00875.gpPosteriorMean_eq_rkhsMinimizer`:
  regularized double-kernel empirical risk $\mathcal{E}^{\lambda, M}$ and the representer theorem
  showing that the GP posterior mean $(\bar{\phi}^E, \bar{\phi}^A)$ under
  $\tilde{K}^{E,A} = \frac{\sigma^2 K^{E,A}}{MNL\lambda^{E,A}}$ coincides pointwise with the
  unique global minimizer of $\mathcal{E}^{\lambda, M}$ on
  $\mathcal{H}_{K^E} \times \mathcal{H}_{K^A}$.
- `Papers.arxiv_2311_00875.SatisfiesSecondOrderRKHSCoercivity`:
  second-order RKHS coercivity condition (Definition 3.3).
- `Papers.arxiv_2311_00875.exists_nontrivial_gpRepresenter_witness`:
  non-degenerate two-agent RKHS witness constructed via `Matrix.PosSemidef.rkhs`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2311.00875v1`):
- Section 3.7 (`\label{eq:2ndOrder}`, eqs. 626--629): `SecondOrderState`,
  `secondOrderInteractionRhs`.
- Section 3.7 (`\label{eq:likelihood}`, eqs. 657--660): `negLogMarginalLikelihood`.
- Section 3.7 (`\label{eq:estimated phi}`, eqs. 668--673):
  `gpPosteriorMeanE`, `gpPosteriorMeanA`, `gpPosteriorVarE`, `gpPosteriorVarA`.
- Section 3.7 (Theorem 3.2 in `feng2023data`, lines 708--713):
  `regularizedEmpiricalRisk`, `gpPosteriorMean_eq_rkhsMinimizer`.
- Section 3.7 (`\label{coercivityrkhs}`, Definition 3.3 in `feng2023data`, lines 717--723):
  `SatisfiesSecondOrderRKHSCoercivity`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix MeasureTheory
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2311_00875

/-! ### 1. Second-order Newton-type interacting particle system and RKHS representers -/

/-- Joint position--velocity configuration $(\mathbf{X}, \mathbf{V}) \in (\mathbb{R}^d)^N \times
(\mathbb{R}^d)^N$ for second-order interacting particle systems. -/
abbrev SecondOrderState (N d : ℕ) := SystemState N d × SystemState N d

/-- Second-order energy and alignment interaction vector field
$(\mathbf{f}_{\phi^E, \phi^A}(\mathbf{Y}))_i =
  \frac{1}{N}\sum_{i'=1}^N [\phi^E(\|\mathbf{x}_{i'} - \mathbf{x}_i\|)(\mathbf{x}_{i'} -
    \mathbf{x}_i) + \phi^A(\|\mathbf{x}_{i'} - \mathbf{x}_i\|)(\mathbf{v}_{i'} -
    \mathbf{v}_i)]$. -/
noncomputable def secondOrderInteractionRhs {N d : ℕ} (φE φA : ℝ → ℝ)
    (Y : SecondOrderState N d) : SystemState N d :=
  fun i ↦ ((N : ℝ)⁻¹) • ∑ i' : Fin N,
    (φE ‖Y.1 i' - Y.1 i‖ • (Y.1 i' - Y.1 i) + φA ‖Y.1 i' - Y.1 i‖ • (Y.2 i' - Y.2 i))

/-- Observation coordinate index $(m, l, i, c) \in \mathrm{Fin}\,M \times \mathrm{Fin}\,L \times
\mathrm{Fin}\,N \times \mathrm{Fin}\,d$. -/
abbrev ObsIdx (M L N d : ℕ) := Fin M × Fin L × Fin N × Fin d

/-- Riesz evaluation representer $u_{m,l,i,c}^E \in \mathcal{H}_{K^E}$ of the energy-kernel
contribution to observation coordinate $(m, l, i, c)$. -/
noncomputable def obsRepresenterE {M L N d : ℕ} (H_E : Type*)
    [NormedAddCommGroup H_E] [InnerProductSpace ℝ H_E] [CompleteSpace H_E] [RKHS ℝ H_E ℝ ℝ]
    (Y : Fin M → Fin L → SecondOrderState N d) (q : ObsIdx M L N d) : H_E :=
  ((N : ℝ)⁻¹) • ∑ i' : Fin N,
    (((Y q.1 q.2.1).1 i' - (Y q.1 q.2.1).1 q.2.2.1) q.2.2.2) •
      RKHS.kerFun H_E ‖(Y q.1 q.2.1).1 i' - (Y q.1 q.2.1).1 q.2.2.1‖ (1 : ℝ)

/-- Riesz evaluation representer $u_{m,l,i,c}^A \in \mathcal{H}_{K^A}$ of the alignment-kernel
contribution to observation coordinate $(m, l, i, c)$. -/
noncomputable def obsRepresenterA {M L N d : ℕ} (H_A : Type*)
    [NormedAddCommGroup H_A] [InnerProductSpace ℝ H_A] [CompleteSpace H_A] [RKHS ℝ H_A ℝ ℝ]
    (Y : Fin M → Fin L → SecondOrderState N d) (q : ObsIdx M L N d) : H_A :=
  ((N : ℝ)⁻¹) • ∑ i' : Fin N,
    (((Y q.1 q.2.1).2 i' - (Y q.1 q.2.1).2 q.2.2.1) q.2.2.2) •
      RKHS.kerFun H_A ‖(Y q.1 q.2.1).1 i' - (Y q.1 q.2.1).1 q.2.2.1‖ (1 : ℝ)

/-- Reproducing evaluation identity: the sum of inner products with `obsRepresenterE` and
`obsRepresenterA` equals the $(i, c)$ coordinate of `secondOrderInteractionRhs`. -/
theorem inner_obsRepresenter_eq_secondOrderInteractionRhs {M L N d : ℕ}
    {H_E H_A : Type*}
    [NormedAddCommGroup H_E] [InnerProductSpace ℝ H_E] [CompleteSpace H_E] [RKHS ℝ H_E ℝ ℝ]
    [NormedAddCommGroup H_A] [InnerProductSpace ℝ H_A] [CompleteSpace H_A] [RKHS ℝ H_A ℝ ℝ]
    (Y : Fin M → Fin L → SecondOrderState N d) (φE : H_E) (φA : H_A) (q : ObsIdx M L N d) :
    inner ℝ (obsRepresenterE H_E Y q) φE + inner ℝ (obsRepresenterA H_A Y q) φA =
      secondOrderInteractionRhs (fun r ↦ φE r) (fun r ↦ φA r)
        (Y q.1 q.2.1) q.2.2.1 q.2.2.2 := by
  simp only [obsRepresenterE, obsRepresenterA, secondOrderInteractionRhs,
    real_inner_smul_left, sum_inner, RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial,
    mul_one, PiLp.smul_apply, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul,
    Finset.sum_add_distrib, mul_add]
  simp_rw [mul_comm _ (φE _), mul_comm _ (φA _)]

/-! ### 2. Induced GP covariance matrices, NLML, and posterior mean / variance -/

/-- Induced operator covariance matrix
$K_{\mathbf{f}_{\boldsymbol{\phi}}}(\mathbb{Y}, \mathbb{Y})$ for rescaled prior kernels
$\tilde{K}^E = c_E K^E$ and $\tilde{K}^A = c_A K^A$. -/
noncomputable def gpCovMatrix {M L N d : ℕ} (H_E H_A : Type*)
    [NormedAddCommGroup H_E] [InnerProductSpace ℝ H_E] [CompleteSpace H_E] [RKHS ℝ H_E ℝ ℝ]
    [NormedAddCommGroup H_A] [InnerProductSpace ℝ H_A] [CompleteSpace H_A] [RKHS ℝ H_A ℝ ℝ]
    (cE cA : ℝ) (Y : Fin M → Fin L → SecondOrderState N d) :
    Matrix (ObsIdx M L N d) (ObsIdx M L N d) ℝ :=
  Matrix.of fun q₁ q₂ ↦
    cE * inner ℝ (obsRepresenterE H_E Y q₁) (obsRepresenterE H_E Y q₂) +
      cA * inner ℝ (obsRepresenterA H_A Y q₁) (obsRepresenterA H_A Y q₂)

/-- Regularized observation covariance matrix
$K_{\mathbf{f}_{\boldsymbol{\phi}}}(\mathbb{Y}, \mathbb{Y}) + \sigma^2 I$. -/
noncomputable def regCovMatrix {M L N d : ℕ} (H_E H_A : Type*)
    [NormedAddCommGroup H_E] [InnerProductSpace ℝ H_E] [CompleteSpace H_E] [RKHS ℝ H_E ℝ ℝ]
    [NormedAddCommGroup H_A] [InnerProductSpace ℝ H_A] [CompleteSpace H_A] [RKHS ℝ H_A ℝ ℝ]
    (cE cA σ : ℝ) (Y : Fin M → Fin L → SecondOrderState N d) :
    Matrix (ObsIdx M L N d) (ObsIdx M L N d) ℝ :=
  gpCovMatrix H_E H_A cE cA Y + (σ ^ 2) • (1 : Matrix (ObsIdx M L N d) (ObsIdx M L N d) ℝ)

/-- Quadratic-form identity for `gpCovMatrix`. -/
lemma quadForm_gpCovMatrix_eq {M L N d : ℕ} (H_E H_A : Type*)
    [NormedAddCommGroup H_E] [InnerProductSpace ℝ H_E] [CompleteSpace H_E] [RKHS ℝ H_E ℝ ℝ]
    [NormedAddCommGroup H_A] [InnerProductSpace ℝ H_A] [CompleteSpace H_A] [RKHS ℝ H_A ℝ ℝ]
    (cE cA : ℝ) (Y : Fin M → Fin L → SecondOrderState N d) (v : ObsIdx M L N d → ℝ) :
    star v ⬝ᵥ (gpCovMatrix H_E H_A cE cA Y).mulVec v =
      cE * ‖∑ q : ObsIdx M L N d, v q • obsRepresenterE H_E Y q‖ ^ 2 +
        cA * ‖∑ q : ObsIdx M L N d, v q • obsRepresenterA H_A Y q‖ ^ 2 := by
  have hstar : star v = v := rfl
  have hnormE :
      ‖∑ q : ObsIdx M L N d, v q • obsRepresenterE H_E Y q‖ ^ 2 =
        ∑ q₁ : ObsIdx M L N d, ∑ q₂ : ObsIdx M L N d,
          v q₁ * inner ℝ (obsRepresenterE H_E Y q₁) (obsRepresenterE H_E Y q₂) * v q₂ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  have hnormA :
      ‖∑ q : ObsIdx M L N d, v q • obsRepresenterA H_A Y q‖ ^ 2 =
        ∑ q₁ : ObsIdx M L N d, ∑ q₂ : ObsIdx M L N d,
          v q₁ * inner ℝ (obsRepresenterA H_A Y q₁) (obsRepresenterA H_A Y q₂) * v q₂ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  rw [hstar, dotProduct, hnormE, hnormA]
  simp only [Matrix.mulVec, gpCovMatrix, Matrix.of_apply, dotProduct, Finset.mul_sum,
    mul_add, add_mul, Finset.sum_add_distrib]
  congr 1 <;>
  · refine Finset.sum_congr rfl fun (q₁ : ObsIdx M L N d) _ ↦
      Finset.sum_congr rfl fun (q₂ : ObsIdx M L N d) _ ↦ ?_
    ring

/-- Strict positive definiteness of $K_{\mathbf{f}_{\boldsymbol{\phi}}} + \sigma^2 I$ whenever
$c_E, c_A \ge 0$ and $\sigma \neq 0$. -/
theorem regCovMatrix_posDef {M L N d : ℕ} (H_E H_A : Type*)
    [NormedAddCommGroup H_E] [InnerProductSpace ℝ H_E] [CompleteSpace H_E] [RKHS ℝ H_E ℝ ℝ]
    [NormedAddCommGroup H_A] [InnerProductSpace ℝ H_A] [CompleteSpace H_A] [RKHS ℝ H_A ℝ ℝ]
    {cE cA σ : ℝ} (hcE : 0 ≤ cE) (hcA : 0 ≤ cA) (hσ : σ ≠ 0)
    (Y : Fin M → Fin L → SecondOrderState N d) :
    (regCovMatrix H_E H_A cE cA σ Y).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · ext q₁ q₂
    simp only [Matrix.conjTranspose_apply, regCovMatrix, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, gpCovMatrix, Matrix.of_apply, star_trivial, real_inner_comm, eq_comm]
  · have hstar : star v = v := rfl
    have hsplit : star v ⬝ᵥ (regCovMatrix H_E H_A cE cA σ Y).mulVec v =
        (star v ⬝ᵥ (gpCovMatrix H_E H_A cE cA Y).mulVec v) +
          σ ^ 2 * ∑ q : ObsIdx M L N d, v q ^ 2 := by
      simp only [hstar, regCovMatrix, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun (q : ObsIdx M L N d) _ ↦ ?_
      ring
    rw [hsplit, quadForm_gpCovMatrix_eq]
    have h1 : 0 ≤ cE * ‖∑ q : ObsIdx M L N d, v q • obsRepresenterE H_E Y q‖ ^ 2 :=
      mul_nonneg hcE (sq_nonneg _)
    have h2 : 0 ≤ cA * ‖∑ q : ObsIdx M L N d, v q • obsRepresenterA H_A Y q‖ ^ 2 :=
      mul_nonneg hcA (sq_nonneg _)
    have hv_ne : ∃ q, v q ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv (funext hall)
    rcases hv_ne with ⟨q₀, hq₀⟩
    have hv_sq : 0 < ∑ q : ObsIdx M L N d, v q ^ 2 :=
      Finset.sum_pos' (fun q _ ↦ sq_nonneg (v q)) ⟨q₀, Finset.mem_univ q₀, sq_pos_of_ne_zero hq₀⟩
    have h3 : 0 < σ ^ 2 * ∑ q : ObsIdx M L N d, v q ^ 2 :=
      mul_pos (sq_pos_of_ne_zero hσ) hv_sq
    linarith

/-- Cross-covariance vector $K_{\phi^E, \mathbf{f}_{\boldsymbol{\phi}}}(r^*, \mathbb{Y})$
(`cE` times evaluation of the energy representers at $r^*$). -/
noncomputable def gpCrossCovE {M L N d : ℕ} (H_E : Type*)
    [NormedAddCommGroup H_E] [InnerProductSpace ℝ H_E] [CompleteSpace H_E] [RKHS ℝ H_E ℝ ℝ]
    (cE : ℝ) (Y : Fin M → Fin L → SecondOrderState N d) (rStar : ℝ) :
    ObsIdx M L N d → ℝ :=
  fun q ↦ cE * obsRepresenterE H_E Y q rStar

/-- Cross-covariance vector $K_{\phi^A, \mathbf{f}_{\boldsymbol{\phi}}}(r^*, \mathbb{Y})$
(`cA` times evaluation of the alignment representers at $r^*$). -/
noncomputable def gpCrossCovA {M L N d : ℕ} (H_A : Type*)
    [NormedAddCommGroup H_A] [InnerProductSpace ℝ H_A] [CompleteSpace H_A] [RKHS ℝ H_A ℝ ℝ]
    (cA : ℝ) (Y : Fin M → Fin L → SecondOrderState N d) (rStar : ℝ) :
    ObsIdx M L N d → ℝ :=
  fun q ↦ cA * obsRepresenterA H_A Y q rStar

/-- Negative log marginal likelihood (`\label{eq:likelihood}`, eqs. 657--660) for residual vector
$\mathbf{r} = \mathbf{m}\mathbb{Z} - \mathbf{F}_{\boldsymbol{\alpha}}(\mathbb{Y})$. -/
noncomputable def negLogMarginalLikelihood {M L N d : ℕ} (H_E H_A : Type*)
    [NormedAddCommGroup H_E] [InnerProductSpace ℝ H_E] [CompleteSpace H_E] [RKHS ℝ H_E ℝ ℝ]
    [NormedAddCommGroup H_A] [InnerProductSpace ℝ H_A] [CompleteSpace H_A] [RKHS ℝ H_A ℝ ℝ]
    (cE cA σ : ℝ) (Y : Fin M → Fin L → SecondOrderState N d)
    (resid : ObsIdx M L N d → ℝ) : ℝ :=
  let Kσ := regCovMatrix H_E H_A cE cA σ Y
  (2 : ℝ)⁻¹ * dotProduct resid (Kσ⁻¹.mulVec resid) +
    (2 : ℝ)⁻¹ * Real.log Kσ.det +
    ((d * N * M * L : ℝ) / 2) * Real.log (2 * Real.pi)

/-- GP posterior mean predictor $\bar{\phi}^E(r^*)$ (`\label{eq:estimated phi}`, eq. 668). -/
noncomputable def gpPosteriorMeanE {M L N d : ℕ} (H_E H_A : Type*)
    [NormedAddCommGroup H_E] [InnerProductSpace ℝ H_E] [CompleteSpace H_E] [RKHS ℝ H_E ℝ ℝ]
    [NormedAddCommGroup H_A] [InnerProductSpace ℝ H_A] [CompleteSpace H_A] [RKHS ℝ H_A ℝ ℝ]
    (cE cA σ : ℝ) (Y : Fin M → Fin L → SecondOrderState N d)
    (resid : ObsIdx M L N d → ℝ) (rStar : ℝ) : ℝ :=
  dotProduct (gpCrossCovE H_E cE Y rStar) ((regCovMatrix H_E H_A cE cA σ Y)⁻¹.mulVec resid)

/-- GP posterior mean predictor $\bar{\phi}^A(r^*)$ (`\label{eq:estimated phi}`, eq. 668). -/
noncomputable def gpPosteriorMeanA {M L N d : ℕ} (H_E H_A : Type*)
    [NormedAddCommGroup H_E] [InnerProductSpace ℝ H_E] [CompleteSpace H_E] [RKHS ℝ H_E ℝ ℝ]
    [NormedAddCommGroup H_A] [InnerProductSpace ℝ H_A] [CompleteSpace H_A] [RKHS ℝ H_A ℝ ℝ]
    (cE cA σ : ℝ) (Y : Fin M → Fin L → SecondOrderState N d)
    (resid : ObsIdx M L N d → ℝ) (rStar : ℝ) : ℝ :=
  dotProduct (gpCrossCovA H_A cA Y rStar) ((regCovMatrix H_E H_A cE cA σ Y)⁻¹.mulVec resid)

/-- GP posterior predictive variance $\mathrm{var}(\bar{\phi}^E)(r^*)$
(`\label{eq:estimated var phi}`, eq. 672). -/
noncomputable def gpPosteriorVarE {M L N d : ℕ} (H_E H_A : Type*)
    [NormedAddCommGroup H_E] [InnerProductSpace ℝ H_E] [CompleteSpace H_E] [RKHS ℝ H_E ℝ ℝ]
    [NormedAddCommGroup H_A] [InnerProductSpace ℝ H_A] [CompleteSpace H_A] [RKHS ℝ H_A ℝ ℝ]
    (cE cA σ : ℝ) (Y : Fin M → Fin L → SecondOrderState N d) (rStar : ℝ) : ℝ :=
  cE * RKHS.kernel H_E rStar rStar (1 : ℝ) -
    dotProduct (gpCrossCovE H_E cE Y rStar)
      ((regCovMatrix H_E H_A cE cA σ Y)⁻¹.mulVec (gpCrossCovE H_E cE Y rStar))

/-- GP posterior predictive variance $\mathrm{var}(\bar{\phi}^A)(r^*)$
(`\label{eq:estimated var phi}`, eq. 672). -/
noncomputable def gpPosteriorVarA {M L N d : ℕ} (H_E H_A : Type*)
    [NormedAddCommGroup H_E] [InnerProductSpace ℝ H_E] [CompleteSpace H_E] [RKHS ℝ H_E ℝ ℝ]
    [NormedAddCommGroup H_A] [InnerProductSpace ℝ H_A] [CompleteSpace H_A] [RKHS ℝ H_A ℝ ℝ]
    (cE cA σ : ℝ) (Y : Fin M → Fin L → SecondOrderState N d) (rStar : ℝ) : ℝ :=
  cA * RKHS.kernel H_A rStar rStar (1 : ℝ) -
    dotProduct (gpCrossCovA H_A cA Y rStar)
      ((regCovMatrix H_E H_A cE cA σ Y)⁻¹.mulVec (gpCrossCovA H_A cA Y rStar))

/-- Conditioning on observations never increases predictive variance:
$\mathrm{var}(\bar{\phi}^E)(r^*) \le \tilde{K}^E(r^*, r^*)$ whenever $c_E, c_A \ge 0$ and
$\sigma \neq 0$. -/
theorem gpPosteriorVarE_le_prior {M L N d : ℕ} (H_E H_A : Type*)
    [NormedAddCommGroup H_E] [InnerProductSpace ℝ H_E] [CompleteSpace H_E] [RKHS ℝ H_E ℝ ℝ]
    [NormedAddCommGroup H_A] [InnerProductSpace ℝ H_A] [CompleteSpace H_A] [RKHS ℝ H_A ℝ ℝ]
    {cE cA σ : ℝ} (hcE : 0 ≤ cE) (hcA : 0 ≤ cA) (hσ : σ ≠ 0)
    (Y : Fin M → Fin L → SecondOrderState N d) (rStar : ℝ) :
    gpPosteriorVarE H_E H_A cE cA σ Y rStar ≤ cE * RKHS.kernel H_E rStar rStar (1 : ℝ) := by
  unfold gpPosteriorVarE
  have hposdef := regCovMatrix_posDef H_E H_A hcE hcA hσ Y
  have hinv_posdef : (regCovMatrix H_E H_A cE cA σ Y)⁻¹.PosDef := hposdef.inv
  have hquad : 0 ≤ dotProduct (gpCrossCovE H_E cE Y rStar)
      ((regCovMatrix H_E H_A cE cA σ Y)⁻¹.mulVec (gpCrossCovE H_E cE Y rStar)) := by
    rcases eq_or_ne (gpCrossCovE H_E cE Y rStar) 0 with hzero | hne
    · simp [hzero]
    · have hstar : star (gpCrossCovE H_E cE Y rStar) = gpCrossCovE H_E cE Y rStar := rfl
      rw [← hstar]
      exact ((Matrix.posDef_iff_dotProduct_mulVec.mp hinv_posdef).2 hne).le
  linarith

/-! ### 3. Double-Kernel GP--KRR Representer Theorem (Theorem 3.2 in `feng2023data`) -/

/-- Regularized double-kernel empirical risk functional (`\label{regularizedrisk1}`, eq. 711)
on $\mathcal{H}_{K^E} \times \mathcal{H}_{K^A}$, normalized by $\frac{1}{MNL}$ across all
$(m, l, i, c)$ coordinates (matching the agent-averaged system norm $\|\cdot\|_{\mathcal{S}}^2$). -/
noncomputable def regularizedEmpiricalRisk {M L N d : ℕ}
    {H_E H_A : Type*}
    [NormedAddCommGroup H_E] [InnerProductSpace ℝ H_E] [RKHS ℝ H_E ℝ ℝ]
    [NormedAddCommGroup H_A] [InnerProductSpace ℝ H_A] [RKHS ℝ H_A ℝ ℝ]
    (Y : Fin M → Fin L → SecondOrderState N d) (resid : ObsIdx M L N d → ℝ)
    (lamE lamA : ℝ) (φE : H_E) (φA : H_A) : ℝ :=
  ((M * N * L : ℝ)⁻¹) * ∑ q : ObsIdx M L N d,
    (secondOrderInteractionRhs (fun r ↦ φE r) (fun r ↦ φA r)
      (Y q.1 q.2.1) q.2.2.1 q.2.2.2 - resid q) ^ 2 +
    lamE * ‖φE‖ ^ 2 + lamA * ‖φA‖ ^ 2

/-- **Double-Kernel GP--KRR Representer Theorem** (Theorem 3.2 in Feng, Kulick, and Tang,
`arXiv:2311.00902` / Section 3.7 of `arXiv:2311.00875v1`):
given $\sigma > 0$, $\lambda^E, \lambda^A > 0$, $M, N, L > 0$, and rescaled GP prior covariances
$c_E = \frac{\sigma^2}{MNL\lambda^E}$, $c_A = \frac{\sigma^2}{MNL\lambda^A}$, there exists a
**unique** global minimizer $(\hat{\phi}^E, \hat{\phi}^A) \in \mathcal{H}_{K^E} \times
\mathcal{H}_{K^A}$ of `regularizedEmpiricalRisk`, and for every $r^* \in \mathbb{R}$,
$\hat{\phi}^E(r^*) = \bar{\phi}^E(r^*)$ and $\hat{\phi}^A(r^*) = \bar{\phi}^A(r^*)$ coincide
pointwise with the GP posterior mean predictors. -/
theorem gpPosteriorMean_eq_rkhsMinimizer {M L N d : ℕ}
    (hM : 0 < M) (hN : 0 < N) (hL : 0 < L)
    (H_E H_A : Type*)
    [NormedAddCommGroup H_E] [InnerProductSpace ℝ H_E] [CompleteSpace H_E] [RKHS ℝ H_E ℝ ℝ]
    [NormedAddCommGroup H_A] [InnerProductSpace ℝ H_A] [CompleteSpace H_A] [RKHS ℝ H_A ℝ ℝ]
    {σ lamE lamA : ℝ} (hσ : 0 < σ) (hlamE : 0 < lamE) (hlamA : 0 < lamA)
    (Y : Fin M → Fin L → SecondOrderState N d) (resid : ObsIdx M L N d → ℝ) :
    let cE := σ ^ 2 / ((M : ℝ) * (N : ℝ) * (L : ℝ) * lamE)
    let cA := σ ^ 2 / ((M : ℝ) * (N : ℝ) * (L : ℝ) * lamA)
    ∃! p : H_E × H_A,
      (∀ ψE : H_E, ∀ ψA : H_A,
        regularizedEmpiricalRisk Y resid lamE lamA p.1 p.2 ≤
          regularizedEmpiricalRisk Y resid lamE lamA ψE ψA) ∧
      (∀ rStar : ℝ,
        p.1 rStar = gpPosteriorMeanE H_E H_A cE cA σ Y resid rStar ∧
        p.2 rStar = gpPosteriorMeanA H_E H_A cE cA σ Y resid rStar) := by
  dsimp only
  set cE : ℝ := σ ^ 2 / ((M : ℝ) * (N : ℝ) * (L : ℝ) * lamE)
  set cA : ℝ := σ ^ 2 / ((M : ℝ) * (N : ℝ) * (L : ℝ) * lamA)
  have hMNL_pos : (0 : ℝ) < (M : ℝ) * (N : ℝ) * (L : ℝ) := by positivity
  have hcE_pos : 0 < cE := div_pos (sq_pos_of_pos hσ) (mul_pos hMNL_pos hlamE)
  have hcA_pos : 0 < cA := div_pos (sq_pos_of_pos hσ) (mul_pos hMNL_pos hlamA)
  set Kσ := regCovMatrix H_E H_A cE cA σ Y
  have hposdef : Kσ.PosDef := regCovMatrix_posDef H_E H_A hcE_pos.le hcA_pos.le hσ.ne' Y
  have hunit : IsUnit Kσ.det := hposdef.det_pos.ne'.isUnit
  set α : ObsIdx M L N d → ℝ := Kσ⁻¹.mulVec resid
  set φHatE : H_E := cE • ∑ q : ObsIdx M L N d, α q • obsRepresenterE H_E Y q
  set φHatA : H_A := cA • ∑ q : ObsIdx M L N d, α q • obsRepresenterA H_A Y q
  have hKσ_α : Kσ.mulVec α = resid := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Kσ hunit, Matrix.one_mulVec]
  have hpred_sub : ∀ q : ObsIdx M L N d,
      inner ℝ (obsRepresenterE H_E Y q) φHatE + inner ℝ (obsRepresenterA H_A Y q) φHatA - resid q =
        -(σ ^ 2 * α q) := by
    intro q
    have h1 : inner ℝ (obsRepresenterE H_E Y q) φHatE + inner ℝ (obsRepresenterA H_A Y q) φHatA =
        (gpCovMatrix H_E H_A cE cA Y).mulVec α q := by
      simp only [φHatE, φHatA, real_inner_smul_right, inner_sum,
        Matrix.mulVec, dotProduct, gpCovMatrix, Matrix.of_apply, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun (q' : ObsIdx M L N d) _ ↦ ?_
      ring
    have h2 : Kσ.mulVec α q = (gpCovMatrix H_E H_A cE cA Y).mulVec α q + σ ^ 2 * α q := by
      simp [Kσ, regCovMatrix, Matrix.add_mulVec, Matrix.smul_mulVec]
    have h3 : (gpCovMatrix H_E H_A cE cA Y).mulVec α q + σ ^ 2 * α q = resid q := by
      rw [← h2, hKσ_α]
    linarith
  have hquad_expand : ∀ δE : H_E, ∀ δA : H_A,
      regularizedEmpiricalRisk Y resid lamE lamA (φHatE + δE) (φHatA + δA) -
        regularizedEmpiricalRisk Y resid lamE lamA φHatE φHatA =
      ((M * N * L : ℝ)⁻¹) * ∑ q : ObsIdx M L N d,
        (inner ℝ (obsRepresenterE H_E Y q) δE + inner ℝ (obsRepresenterA H_A Y q) δA) ^ 2 +
        lamE * ‖δE‖ ^ 2 + lamA * ‖δA‖ ^ 2 := by
    intro δE δA
    have hdata : ∀ q : ObsIdx M L N d,
        (secondOrderInteractionRhs (fun r ↦ (φHatE + δE) r) (fun r ↦ (φHatA + δA) r)
            (Y q.1 q.2.1) q.2.2.1 q.2.2.2 - resid q) ^ 2 -
          (secondOrderInteractionRhs (fun r ↦ φHatE r) (fun r ↦ φHatA r)
            (Y q.1 q.2.1) q.2.2.1 q.2.2.2 - resid q) ^ 2 =
        2 * (-(σ ^ 2 * α q)) *
            (inner ℝ (obsRepresenterE H_E Y q) δE + inner ℝ (obsRepresenterA H_A Y q) δA) +
          (inner ℝ (obsRepresenterE H_E Y q) δE + inner ℝ (obsRepresenterA H_A Y q) δA) ^ 2 := by
      intro q
      rw [← inner_obsRepresenter_eq_secondOrderInteractionRhs Y (φHatE + δE) (φHatA + δA) q,
        ← inner_obsRepresenter_eq_secondOrderInteractionRhs Y φHatE φHatA q]
      simp only [inner_add_right]
      have halg :
          (inner ℝ (obsRepresenterE H_E Y q) φHatE + inner ℝ (obsRepresenterE H_E Y q) δE +
              (inner ℝ (obsRepresenterA H_A Y q) φHatA + inner ℝ (obsRepresenterA H_A Y q) δA) -
            resid q) ^ 2 -
            (inner ℝ (obsRepresenterE H_E Y q) φHatE + inner ℝ (obsRepresenterA H_A Y q) φHatA -
              resid q) ^ 2 =
          2 * (inner ℝ (obsRepresenterE H_E Y q) φHatE + inner ℝ (obsRepresenterA H_A Y q) φHatA -
              resid q) *
              (inner ℝ (obsRepresenterE H_E Y q) δE + inner ℝ (obsRepresenterA H_A Y q) δA) +
            (inner ℝ (obsRepresenterE H_E Y q) δE + inner ℝ (obsRepresenterA H_A Y q) δA) ^ 2 := by
        ring
      rw [halg, hpred_sub q]
    have hnormE : ‖φHatE + δE‖ ^ 2 - ‖φHatE‖ ^ 2 =
        2 * inner ℝ φHatE δE + ‖δE‖ ^ 2 := by
      rw [norm_add_sq_real]
      ring
    have hnormA : ‖φHatA + δA‖ ^ 2 - ‖φHatA‖ ^ 2 =
        2 * inner ℝ φHatA δA + ‖δA‖ ^ 2 := by
      rw [norm_add_sq_real]
      ring
    have hcrossE : lamE * inner ℝ φHatE δE =
        ((M * N * L : ℝ)⁻¹) * ∑ q : ObsIdx M L N d,
          (σ ^ 2 * α q) * inner ℝ (obsRepresenterE H_E Y q) δE := by
      simp only [φHatE, real_inner_smul_left, sum_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hc : lamE * cE = ((M : ℝ) * (N : ℝ) * (L : ℝ))⁻¹ * σ ^ 2 := by
        dsimp only [cE]
        field_simp [hMNL_pos.ne', hlamE.ne']
      calc
        lamE * (cE * (α q * inner ℝ (obsRepresenterE H_E Y q) δE))
          = (lamE * cE) * (α q * inner ℝ (obsRepresenterE H_E Y q) δE) := by ring
        _ = ((M : ℝ) * (N : ℝ) * (L : ℝ))⁻¹ *
              (σ ^ 2 * α q * inner ℝ (obsRepresenterE H_E Y q) δE) := by
            rw [hc]
            ring
    have hcrossA : lamA * inner ℝ φHatA δA =
        ((M * N * L : ℝ)⁻¹) * ∑ q : ObsIdx M L N d,
          (σ ^ 2 * α q) * inner ℝ (obsRepresenterA H_A Y q) δA := by
      simp only [φHatA, real_inner_smul_left, sum_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hc : lamA * cA = ((M : ℝ) * (N : ℝ) * (L : ℝ))⁻¹ * σ ^ 2 := by
        dsimp only [cA]
        field_simp [hMNL_pos.ne', hlamA.ne']
      calc
        lamA * (cA * (α q * inner ℝ (obsRepresenterA H_A Y q) δA))
          = (lamA * cA) * (α q * inner ℝ (obsRepresenterA H_A Y q) δA) := by ring
        _ = ((M : ℝ) * (N : ℝ) * (L : ℝ))⁻¹ *
              (σ ^ 2 * α q * inner ℝ (obsRepresenterA H_A Y q) δA) := by
            rw [hc]
            ring
    simp only [regularizedEmpiricalRisk]
    have hdiff_eq :
        (((M * N * L : ℝ)⁻¹) * ∑ q : ObsIdx M L N d,
            (secondOrderInteractionRhs (fun r ↦ (φHatE + δE) r) (fun r ↦ (φHatA + δA) r)
              (Y q.1 q.2.1) q.2.2.1 q.2.2.2 - resid q) ^ 2 +
          lamE * ‖φHatE + δE‖ ^ 2 + lamA * ‖φHatA + δA‖ ^ 2) -
        (((M * N * L : ℝ)⁻¹) * ∑ q : ObsIdx M L N d,
            (secondOrderInteractionRhs (fun r ↦ φHatE r) (fun r ↦ φHatA r)
              (Y q.1 q.2.1) q.2.2.1 q.2.2.2 - resid q) ^ 2 +
          lamE * ‖φHatE‖ ^ 2 + lamA * ‖φHatA‖ ^ 2) =
        ((M * N * L : ℝ)⁻¹) * ∑ q : ObsIdx M L N d,
          ((secondOrderInteractionRhs (fun r ↦ (φHatE + δE) r) (fun r ↦ (φHatA + δA) r)
              (Y q.1 q.2.1) q.2.2.1 q.2.2.2 - resid q) ^ 2 -
            (secondOrderInteractionRhs (fun r ↦ φHatE r) (fun r ↦ φHatA r)
              (Y q.1 q.2.1) q.2.2.1 q.2.2.2 - resid q) ^ 2) +
        lamE * (‖φHatE + δE‖ ^ 2 - ‖φHatE‖ ^ 2) +
        lamA * (‖φHatA + δA‖ ^ 2 - ‖φHatA‖ ^ 2) := by
      simp only [Finset.sum_sub_distrib, mul_sub]
      ring
    rw [hdiff_eq]
    simp_rw [hdata]
    rw [hnormE, hnormA]
    have hsplit_sum :
        ((M * N * L : ℝ)⁻¹) * ∑ q : ObsIdx M L N d,
          (2 * (-(σ ^ 2 * α q)) *
              (inner ℝ (obsRepresenterE H_E Y q) δE + inner ℝ (obsRepresenterA H_A Y q) δA) +
            (inner ℝ (obsRepresenterE H_E Y q) δE + inner ℝ (obsRepresenterA H_A Y q) δA) ^ 2) =
        -2 * (((M * N * L : ℝ)⁻¹) * ∑ q : ObsIdx M L N d,
            (σ ^ 2 * α q) * inner ℝ (obsRepresenterE H_E Y q) δE) -
        2 * (((M * N * L : ℝ)⁻¹) * ∑ q : ObsIdx M L N d,
            (σ ^ 2 * α q) * inner ℝ (obsRepresenterA H_A Y q) δA) +
        ((M * N * L : ℝ)⁻¹) * ∑ q : ObsIdx M L N d,
          (inner ℝ (obsRepresenterE H_E Y q) δE + inner ℝ (obsRepresenterA H_A Y q) δA) ^ 2 := by
      simp only [Finset.sum_add_distrib, mul_add, sub_eq_add_neg, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      congr 1
      · congr 1 <;>
        · congr 1
          ext (q : ObsIdx M L N d)
          ring
    rw [hsplit_sum, ← hcrossE, ← hcrossA]
    ring
  have hmin : ∀ ψE : H_E, ∀ ψA : H_A,
      regularizedEmpiricalRisk Y resid lamE lamA φHatE φHatA ≤
        regularizedEmpiricalRisk Y resid lamE lamA ψE ψA := by
    intro ψE ψA
    have hstep := hquad_expand (ψE - φHatE) (ψA - φHatA)
    have heqE : φHatE + (ψE - φHatE) = ψE := add_sub_cancel φHatE ψE
    have heqA : φHatA + (ψA - φHatA) = ψA := add_sub_cancel φHatA ψA
    rw [heqE, heqA] at hstep
    have hnonneg : 0 ≤ ((M * N * L : ℝ)⁻¹) * ∑ q : ObsIdx M L N d,
        (inner ℝ (obsRepresenterE H_E Y q) (ψE - φHatE) +
          inner ℝ (obsRepresenterA H_A Y q) (ψA - φHatA)) ^ 2 +
        lamE * ‖ψE - φHatE‖ ^ 2 + lamA * ‖ψA - φHatA‖ ^ 2 :=
      add_nonneg
        (add_nonneg
          (mul_nonneg (inv_nonneg.mpr hMNL_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
          (mul_nonneg hlamE.le (sq_nonneg _)))
        (mul_nonneg hlamA.le (sq_nonneg _))
    linarith
  have heval : ∀ rStar : ℝ,
      φHatE rStar = gpPosteriorMeanE H_E H_A cE cA σ Y resid rStar ∧
      φHatA rStar = gpPosteriorMeanA H_E H_A cE cA σ Y resid rStar := by
    intro rStar
    refine ⟨?_, ?_⟩
    · simp only [φHatE, gpPosteriorMeanE, gpCrossCovE, dotProduct, RKHS.coe_smul, Pi.smul_apply,
        smul_eq_mul, α, Kσ]
      have hsum_eval : (∑ q : ObsIdx M L N d, α q • obsRepresenterE H_E Y q) rStar =
          ∑ q : ObsIdx M L N d, α q * obsRepresenterE H_E Y q rStar := by
        have hcoe : (⇑(∑ q : ObsIdx M L N d, α q • obsRepresenterE H_E Y q) : ℝ → ℝ) =
            ∑ q : ObsIdx M L N d, ⇑(α q • obsRepresenterE H_E Y q) :=
          map_sum (RKHS.coeCLM ℝ) _ _
        rw [hcoe, Finset.sum_apply]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        simp
      rw [hsum_eval, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      dsimp only [α, Kσ]
      ring
    · simp only [φHatA, gpPosteriorMeanA, gpCrossCovA, dotProduct, RKHS.coe_smul, Pi.smul_apply,
        smul_eq_mul, α, Kσ]
      have hsum_eval : (∑ q : ObsIdx M L N d, α q • obsRepresenterA H_A Y q) rStar =
          ∑ q : ObsIdx M L N d, α q * obsRepresenterA H_A Y q rStar := by
        have hcoe : (⇑(∑ q : ObsIdx M L N d, α q • obsRepresenterA H_A Y q) : ℝ → ℝ) =
            ∑ q : ObsIdx M L N d, ⇑(α q • obsRepresenterA H_A Y q) :=
          map_sum (RKHS.coeCLM ℝ) _ _
        rw [hcoe, Finset.sum_apply]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        simp
      rw [hsum_eval, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      dsimp only [α, Kσ]
      ring
  refine ⟨(φHatE, φHatA), ⟨hmin, heval⟩, fun ⟨ψE, ψA⟩ ⟨hψ_min, _⟩ ↦ ?_⟩
  have hle1 := hmin ψE ψA
  have hle2 := hψ_min φHatE φHatA
  have hzero : regularizedEmpiricalRisk Y resid lamE lamA ψE ψA -
      regularizedEmpiricalRisk Y resid lamE lamA φHatE φHatA = 0 :=
    sub_eq_zero.mpr (le_antisymm hle2 hle1)
  have hstep := hquad_expand (ψE - φHatE) (ψA - φHatA)
  have heqE : φHatE + (ψE - φHatE) = ψE := add_sub_cancel φHatE ψE
  have heqA : φHatA + (ψA - φHatA) = ψA := add_sub_cancel φHatA ψA
  rw [heqE, heqA, hzero] at hstep
  have hdata_nonneg : 0 ≤ ((M * N * L : ℝ)⁻¹) * ∑ q : ObsIdx M L N d,
      (inner ℝ (obsRepresenterE H_E Y q) (ψE - φHatE) +
        inner ℝ (obsRepresenterA H_A Y q) (ψA - φHatA)) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hMNL_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have ha_nonneg : 0 ≤ lamE * ‖ψE - φHatE‖ ^ 2 := mul_nonneg hlamE.le (sq_nonneg _)
  have hb_nonneg : 0 ≤ lamA * ‖ψA - φHatA‖ ^ 2 := mul_nonneg hlamA.le (sq_nonneg _)
  have ha_zero : lamE * ‖ψE - φHatE‖ ^ 2 = 0 := by linarith
  have hb_zero : lamA * ‖ψA - φHatA‖ ^ 2 = 0 := by linarith
  have hnormE_zero : ‖ψE - φHatE‖ ^ 2 = 0 := (mul_eq_zero.mp ha_zero).resolve_left hlamE.ne'
  have hnormA_zero : ‖ψA - φHatA‖ ^ 2 = 0 := (mul_eq_zero.mp hb_zero).resolve_left hlamA.ne'
  refine Prod.ext ?_ ?_
  · exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnormE_zero))
  · exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnormA_zero))

/-! ### 4. Second-order RKHS coercivity condition (Definition 3.3 in `feng2023data`) -/

/-- Second-order RKHS coercivity condition (`\label{coercivityrkhs}`, Definition 3.3 in
`feng2023data`): there exist constants $c_{\mathcal{H}_{K^E}}, c_{\mathcal{H}_{K^A}} > 0$
such that for all $(\varphi^E, \varphi^A) \in \mathcal{H}_{K^E} \times \mathcal{H}_{K^A}$,
$\|\mathbf{f}_{\boldsymbol{\varphi}}\|_{L^2(\rho_{\mathbf{Y}})}^2 \ge
  c_{\mathcal{H}_{K^E}} \|\varphi^E\|_{L^2(\tilde{\rho}_r^E)}^2 +
  c_{\mathcal{H}_{K^A}} \|\varphi^A\|_{L^2(\tilde{\rho}_r^A)}^2$. -/
def SatisfiesSecondOrderRKHSCoercivity {Ω : Type*} [MeasurableSpace Ω] (ρY : Measure Ω)
    {N d : ℕ} (Y : Ω → SecondOrderState N d)
    (ρE ρA : Measure ℝ) (H_E H_A : Type*)
    [NormedAddCommGroup H_E] [InnerProductSpace ℝ H_E] [RKHS ℝ H_E ℝ ℝ]
    [NormedAddCommGroup H_A] [InnerProductSpace ℝ H_A] [RKHS ℝ H_A ℝ ℝ]
    (cE cA : ℝ) : Prop :=
  0 < cE ∧ 0 < cA ∧ ∀ (φE : H_E) (φA : H_A),
    cE * (∫ r, (φE r) ^ 2 ∂ρE) + cA * (∫ r, (φA r) ^ 2 ∂ρA) ≤
      ∫ ω, systemNormSq (secondOrderInteractionRhs (fun r ↦ φE r) (fun r ↦ φA r) (Y ω)) ∂ρY

/-! ### 5. Non-degenerate two-agent RKHS witness -/

/-- Positive semidefinite rank-one exponential kernel $K(r, r') = \exp(-r)\exp(-r')$. -/
noncomputable def rankOneExpKernel (r r' : ℝ) : ℝ :=
  Real.exp (-r) * Real.exp (-r')

/-- Positive semidefiniteness of `rankOneExpKernel`. -/
lemma rankOneExpKernel_posSemidef : Matrix.PosSemidef rankOneExpKernel := by
  refine ⟨?_, fun x ↦ ?_⟩
  · ext r r'
    change star (rankOneExpKernel r' r) = rankOneExpKernel r r'
    simp [rankOneExpKernel, mul_comm]
  · simp only [rankOneExpKernel, star_trivial]
    have hsq :
        (x.sum fun i xi ↦ x.sum fun j xj ↦ xi * (Real.exp (-i) * Real.exp (-j)) * xj) =
          (x.sum fun i xi ↦ xi * Real.exp (-i)) ^ 2 := by
      rw [sq, Finsupp.sum_mul]
      refine Finsupp.sum_congr fun i _ ↦ ?_
      rw [Finsupp.mul_sum]
      refine Finsupp.sum_congr fun j _ ↦ ?_
      ring
    rw [hsq]
    exact sq_nonneg _

/-- Non-degenerate two-agent witness for `gpPosteriorMean_eq_rkhsMinimizer` using the canonical
`Matrix.PosSemidef.rkhs` Kolmogorov space on `rankOneExpKernel`. -/
theorem exists_nontrivial_gpRepresenter_witness :
    let _ : RKHS ℝ rankOneExpKernel_posSemidef.KolmogorovSpace ℝ ℝ :=
      rankOneExpKernel_posSemidef.rkhs
    ∃ (Y : Fin 1 → Fin 1 → SecondOrderState 2 1) (resid : ObsIdx 1 1 2 1 → ℝ),
      ∃! p : rankOneExpKernel_posSemidef.KolmogorovSpace ×
          rankOneExpKernel_posSemidef.KolmogorovSpace,
        (∀ ψE ψA : rankOneExpKernel_posSemidef.KolmogorovSpace,
          regularizedEmpiricalRisk Y resid 1 1 p.1 p.2 ≤
            regularizedEmpiricalRisk Y resid 1 1 ψE ψA) ∧
        (∀ rStar : ℝ,
          p.1 rStar = gpPosteriorMeanE
            rankOneExpKernel_posSemidef.KolmogorovSpace
            rankOneExpKernel_posSemidef.KolmogorovSpace
            ((1 : ℝ) ^ 2 / ((1 : ℝ) * (2 : ℝ) * (1 : ℝ) * 1))
            ((1 : ℝ) ^ 2 / ((1 : ℝ) * (2 : ℝ) * (1 : ℝ) * 1))
            1 Y resid rStar ∧
          p.2 rStar = gpPosteriorMeanA
            rankOneExpKernel_posSemidef.KolmogorovSpace
            rankOneExpKernel_posSemidef.KolmogorovSpace
            ((1 : ℝ) ^ 2 / ((1 : ℝ) * (2 : ℝ) * (1 : ℝ) * 1))
            ((1 : ℝ) ^ 2 / ((1 : ℝ) * (2 : ℝ) * (1 : ℝ) * 1))
            1 Y resid rStar) := by
  let instRKHS : RKHS ℝ rankOneExpKernel_posSemidef.KolmogorovSpace ℝ ℝ :=
    rankOneExpKernel_posSemidef.rkhs
  let X₀ : SystemState 2 1 := ![!₂[0], !₂[1]]
  let V₀ : SystemState 2 1 := ![!₂[1], !₂[0]]
  let Y : Fin 1 → Fin 1 → SecondOrderState 2 1 := fun _ _ ↦ (X₀, V₀)
  let resid : ObsIdx 1 1 2 1 → ℝ := fun _ ↦ 1
  refine ⟨Y, resid, ?_⟩
  simpa using gpPosteriorMean_eq_rkhsMinimizer (Nat.zero_lt_one) (by decide : 0 < 2)
    (Nat.zero_lt_one) rankOneExpKernel_posSemidef.KolmogorovSpace
    rankOneExpKernel_posSemidef.KolmogorovSpace (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) Y resid

end Papers.arxiv_2311_00875
