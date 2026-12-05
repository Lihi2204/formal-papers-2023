module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lachlan C. Astfalck, Adam M. Sykulski,
   Edward J. Cripps, "Debiasing Welch's Method for Spectral Density Estimation",
   arXiv:2312.13643 (v1), https://arxiv.org/abs/2312.13643. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13643.BiasedBases
public import Papers.arxiv_2312_13643.PeriodogramVariance
public import Papers.arxiv_2312_13643.QuadratureBounds

import Mathlib.Algebra.Order.Chebyshev

/-!
# Debiased Welch Estimator: WLS Fitting and Remark 2 Theory

Formalization of weighted least-squares (WLS) matrix solvers, Remark 2 wiring to `biasedBasisFFT`
and `welchEstimator` (including Lipschitz Riemann bias bounds, expectation-centered convergence, and
a $K = 2$ Gaussian white noise witness for `debiasedWelchPointEstimate`), and non-negative
projection from Sections 3.3–3.4 of `arXiv:2312.13643v1`, proved under standard Lean axioms. See
`QuadratureBounds.lean` for composite quadrature bounds, `EmpiricalWls.lean` for Equation (16)
empirical inverse-variance WLS consistency, and `ParametricModels.lean` for Sections 4–6 models.
-/

public section

open ComplexConjugate Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2312_13643

/-! ### Weighted least squares, non-negative projection, and linear estimator variance -/
section ModelFittingAndVariance

/-- The weighted least-squares (WLS) objective function on a discrete frequency grid. -/
noncomputable def wlsObjective {K : ℕ} (Ω_grid : Finset ℝ) (w : ℝ → ℝ) (I_bar : ℝ → ℝ)
    (B_check : Fin K → ℝ → ℝ) (ϑ : Fin K → ℝ) : ℝ :=
  ∑ ω ∈ Ω_grid, (w ω)⁻¹ * (I_bar ω - ∑ k : Fin K, ϑ k * B_check k ω) ^ 2
/-- Function-level definitional equality for `wlsObjective`. -/
lemma wlsObjective_def {K : ℕ} (Ω_grid : Finset ℝ) (w : ℝ → ℝ) (I_bar : ℝ → ℝ)
    (B_check : Fin K → ℝ → ℝ) :
    wlsObjective Ω_grid w I_bar B_check = fun ϑ : Fin K → ℝ ↦
      ∑ ω ∈ Ω_grid, (w ω)⁻¹ * (I_bar ω - ∑ k : Fin K, ϑ k * B_check k ω) ^ 2 := by rfl
/-- Pointwise evaluation of `wlsObjective`. -/
@[simp, grind =] lemma wlsObjective_apply {K : ℕ} (Ω_grid : Finset ℝ) (w : ℝ → ℝ) (I_bar : ℝ → ℝ)
    (B_check : Fin K → ℝ → ℝ) (ϑ : Fin K → ℝ) :
    wlsObjective Ω_grid w I_bar B_check ϑ =
      ∑ ω ∈ Ω_grid, (w ω)⁻¹ * (I_bar ω - ∑ k : Fin K, ϑ k * B_check k ω) ^ 2 := by rfl
/-- Nonnegativity of `wlsObjective` when the weights $w(\omega)$ are nonnegative on `Ω_grid`. -/
theorem wlsObjective_nonneg {K : ℕ} {Ω_grid : Finset ℝ} {w : ℝ → ℝ}
    (hw : ∀ ω ∈ Ω_grid, 0 ≤ w ω) (I_bar : ℝ → ℝ) (B_check : Fin K → ℝ → ℝ) (ϑ : Fin K → ℝ) :
    0 ≤ wlsObjective Ω_grid w I_bar B_check ϑ :=
  Finset.sum_nonneg fun ω hω ↦ mul_nonneg (inv_nonneg.mpr (hw ω hω)) (sq_nonneg _)
/-- Vanishing of `wlsObjective` for an exact fit on `Ω_grid`. -/
theorem wlsObjective_eq_zero_of_exact {K : ℕ} {Ω_grid : Finset ℝ} (w : ℝ → ℝ) {I_bar : ℝ → ℝ}
    {B_check : Fin K → ℝ → ℝ} {ϑ : Fin K → ℝ}
    (hexact : ∀ ω ∈ Ω_grid, I_bar ω = ∑ k : Fin K, ϑ k * B_check k ω) :
    wlsObjective Ω_grid w I_bar B_check ϑ = 0 := by
  rw [wlsObjective_apply]
  exact Finset.sum_eq_zero fun ω hω ↦ by rw [hexact ω hω, sub_self, sq, mul_zero, mul_zero]

private lemma wlsObjective_add_sub {K : ℕ} (Ω_grid : Finset ℝ) (w : ℝ → ℝ) (I_bar : ℝ → ℝ)
    (B_check : Fin K → ℝ → ℝ) (ϑ η : Fin K → ℝ) :
    wlsObjective Ω_grid w I_bar B_check (ϑ + η) - wlsObjective Ω_grid w I_bar B_check ϑ =
      2 * ∑ j : Fin K, η j * ∑ ω ∈ Ω_grid,
          (w ω)⁻¹ * B_check j ω * (∑ k : Fin K, ϑ k * B_check k ω - I_bar ω) +
        ∑ ω ∈ Ω_grid, (w ω)⁻¹ * (∑ k : Fin K, η k * B_check k ω) ^ 2 := by
  simp only [wlsObjective_apply, Pi.add_apply]
  have hdiff (ω : ℝ) :
      (w ω)⁻¹ * (I_bar ω - ∑ k : Fin K, (ϑ k + η k) * B_check k ω) ^ 2 -
          (w ω)⁻¹ * (I_bar ω - ∑ k : Fin K, ϑ k * B_check k ω) ^ 2 =
        2 * (∑ j : Fin K, η j * ((w ω)⁻¹ * B_check j ω *
            (∑ k : Fin K, ϑ k * B_check k ω - I_bar ω))) +
          (w ω)⁻¹ * (∑ k : Fin K, η k * B_check k ω) ^ 2 := by
    have hsplit : ∑ k : Fin K, (ϑ k + η k) * B_check k ω =
        (∑ k : Fin K, ϑ k * B_check k ω) + ∑ k : Fin K, η k * B_check k ω := by
      simp_rw [add_mul, Finset.sum_add_distrib]
    have hmul : (∑ j : Fin K, η j * ((w ω)⁻¹ * B_check j ω *
          (∑ k : Fin K, ϑ k * B_check k ω - I_bar ω))) =
        (w ω)⁻¹ * (∑ j : Fin K, η j * B_check j ω) *
          (∑ k : Fin K, ϑ k * B_check k ω - I_bar ω) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, hmul]; ring
  rw [← Finset.sum_sub_distrib]; simp_rw [hdiff, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1; congr 1; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum Ω_grid _ _).symm

/-- **First-order normal-equation characterization of global WLS minimizers.** For nonnegative
weights $w(\omega) \ge 0$ on $\Omega_{\mathrm{grid}}$, a coefficient vector $\vartheta$ minimizes
`wlsObjective` over $\mathbb{R}^K$ if and only if all WLS normal equations hold. -/
theorem wlsObjective_isMinOn_iff_normalEq {K : ℕ} (Ω_grid : Finset ℝ) {w : ℝ → ℝ}
    (hw : ∀ ω ∈ Ω_grid, 0 ≤ w ω) (I_bar : ℝ → ℝ) (B_check : Fin K → ℝ → ℝ) (ϑ : Fin K → ℝ) :
    IsMinOn (wlsObjective Ω_grid w I_bar B_check) Set.univ ϑ ↔
      ∀ j : Fin K, ∑ ω ∈ Ω_grid,
        (w ω)⁻¹ * B_check j ω * (∑ k : Fin K, ϑ k * B_check k ω - I_bar ω) = 0 := by
  rw [isMinOn_iff]; constructor
  · intro hmin j
    set G : ℝ := ∑ ω ∈ Ω_grid,
      (w ω)⁻¹ * B_check j ω * (∑ k : Fin K, ϑ k * B_check k ω - I_bar ω)
    set H : ℝ := ∑ ω ∈ Ω_grid, (w ω)⁻¹ * B_check j ω ^ 2
    have hH : 0 ≤ H :=
      Finset.sum_nonneg fun ω hω ↦ mul_nonneg (inv_nonneg.mpr (hw ω hω)) (sq_nonneg _)
    have hquad (t : ℝ) : 0 ≤ 2 * t * G + t ^ 2 * H := by
      let η : Fin K → ℝ := fun k ↦ if k = j then t else 0
      have hle := sub_nonneg.mpr (hmin (ϑ + η) (Set.mem_univ _))
      rw [wlsObjective_add_sub] at hle
      have h1 : ∑ k : Fin K, η k * ∑ ω ∈ Ω_grid,
            (w ω)⁻¹ * B_check k ω * (∑ i : Fin K, ϑ i * B_check i ω - I_bar ω) = t * G := by
        simp only [η, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, G]
      have h2 : ∑ ω ∈ Ω_grid, (w ω)⁻¹ * (∑ k : Fin K, η k * B_check k ω) ^ 2 = t ^ 2 * H := by
        simp only [η, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_pow,
          H, Finset.mul_sum]
        exact Finset.sum_congr rfl fun ω _ ↦ by ring
      linarith
    by_contra hG
    have hneg := hquad (-G / (H + 1)); have hden : 0 < H + 1 := by linarith
    have hval : 2 * (-G / (H + 1)) * G + (-G / (H + 1)) ^ 2 * H =
        -(G ^ 2 * (H + 2)) / (H + 1) ^ 2 := by field_simp [hden.ne']; ring
    rw [hval] at hneg
    have hlt : -(G ^ 2 * (H + 2)) / (H + 1) ^ 2 < 0 :=
      div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (sq_pos_of_ne_zero hG) (by linarith)))
        (sq_pos_of_pos hden)
    linarith
  · intro hgrad ϑ' _
    have hdiff := wlsObjective_add_sub Ω_grid w I_bar B_check ϑ (ϑ' - ϑ)
    rw [add_sub_cancel] at hdiff; simp only [Pi.sub_apply] at hdiff
    have h0 : ∑ j : Fin K, (ϑ' j - ϑ j) * ∑ ω ∈ Ω_grid,
        (w ω)⁻¹ * B_check j ω * (∑ k : Fin K, ϑ k * B_check k ω - I_bar ω) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hgrad j, mul_zero]
    have hnn : 0 ≤ ∑ ω ∈ Ω_grid, (w ω)⁻¹ * (∑ k : Fin K, (ϑ' k - ϑ k) * B_check k ω) ^ 2 :=
      Finset.sum_nonneg fun ω hω ↦ mul_nonneg (inv_nonneg.mpr (hw ω hω)) (sq_nonneg _)
    linarith

/-- Empirical weighted least-squares objective obtained by substituting $\bar{I}_L(\omega)^2$ for
the unknown Welch variance weight. -/
noncomputable def empiricalWlsObjective {K : ℕ} (Ω_grid : Finset ℝ) (I_bar : ℝ → ℝ)
    (B_check : Fin K → ℝ → ℝ) (ϑ : Fin K → ℝ) : ℝ :=
  ∑ ω ∈ Ω_grid, (I_bar ω) ^ (-2 : ℤ) * (I_bar ω - ∑ k : Fin K, ϑ k * B_check k ω) ^ 2
/-- Function-level definitional equality for `empiricalWlsObjective`. -/
lemma empiricalWlsObjective_def {K : ℕ} (Ω_grid : Finset ℝ) (I_bar : ℝ → ℝ)
    (B_check : Fin K → ℝ → ℝ) :
    empiricalWlsObjective Ω_grid I_bar B_check = fun ϑ : Fin K → ℝ ↦
      ∑ ω ∈ Ω_grid, (I_bar ω) ^ (-2 : ℤ) * (I_bar ω - ∑ k : Fin K, ϑ k * B_check k ω) ^ 2 := by
  rfl
/-- Pointwise evaluation of `empiricalWlsObjective`. -/
@[simp, grind =] lemma empiricalWlsObjective_apply {K : ℕ} (Ω_grid : Finset ℝ) (I_bar : ℝ → ℝ)
    (B_check : Fin K → ℝ → ℝ) (ϑ : Fin K → ℝ) :
    empiricalWlsObjective Ω_grid I_bar B_check ϑ =
      ∑ ω ∈ Ω_grid, (I_bar ω) ^ (-2 : ℤ) * (I_bar ω - ∑ k : Fin K, ϑ k * B_check k ω) ^ 2 := by
  rfl
/-- Equivalence between `empiricalWlsObjective` and `wlsObjective` with squared weights. -/
theorem empiricalWlsObjective_eq_wlsObjective_sq {K : ℕ} (Ω_grid : Finset ℝ) (I_bar : ℝ → ℝ)
    (B_check : Fin K → ℝ → ℝ) (ϑ : Fin K → ℝ) :
    empiricalWlsObjective Ω_grid I_bar B_check ϑ =
      wlsObjective Ω_grid (fun ω : ℝ ↦ (I_bar ω) ^ 2) I_bar B_check ϑ := by
  simp only [empiricalWlsObjective_apply, wlsObjective_apply]
  exact Finset.sum_congr rfl fun ω _ ↦ by rw [zpow_neg, zpow_two, ← sq]
/-- Nonnegativity of `empiricalWlsObjective`. -/
theorem empiricalWlsObjective_nonneg {K : ℕ} (Ω_grid : Finset ℝ) (I_bar : ℝ → ℝ)
    (B_check : Fin K → ℝ → ℝ) (ϑ : Fin K → ℝ) :
    0 ≤ empiricalWlsObjective Ω_grid I_bar B_check ϑ := by
  rw [empiricalWlsObjective_eq_wlsObjective_sq]
  exact wlsObjective_nonneg (fun ω _ ↦ sq_nonneg (I_bar ω)) I_bar B_check ϑ

/-- The $K \times K$ WLS normal-equation Gram matrix
$G_{j,k} = \sum_{\omega \in \Omega_{\mathrm{grid}}} w(\omega)^{-1} \check{B}_j(\omega)
\check{B}_k(\omega)$. -/
noncomputable def wlsGramMatrix {K : ℕ} (Ω_grid : Finset ℝ) (w : ℝ → ℝ)
    (B_check : Fin K → ℝ → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun j k ↦ ∑ ω ∈ Ω_grid, (w ω)⁻¹ * B_check j ω * B_check k ω
/-- Matrix-level definitional equality for `wlsGramMatrix`. -/
lemma wlsGramMatrix_def {K : ℕ} (Ω_grid : Finset ℝ) (w : ℝ → ℝ)
    (B_check : Fin K → ℝ → ℝ) :
    wlsGramMatrix Ω_grid w B_check =
      Matrix.of fun j k ↦ ∑ ω ∈ Ω_grid, (w ω)⁻¹ * B_check j ω * B_check k ω := by rfl
/-- Entrywise evaluation of `wlsGramMatrix`. -/
@[simp, grind =] lemma wlsGramMatrix_apply {K : ℕ} (Ω_grid : Finset ℝ) (w : ℝ → ℝ)
    (B_check : Fin K → ℝ → ℝ) (j k : Fin K) :
    wlsGramMatrix Ω_grid w B_check j k =
      ∑ ω ∈ Ω_grid, (w ω)⁻¹ * B_check j ω * B_check k ω := by rfl

/-- The weighted right-hand-side vector
$b_j = \sum_{\omega \in \Omega_{\mathrm{grid}}} w(\omega)^{-1} \check{B}_j(\omega)
\bar{I}(\omega)$. -/
noncomputable def wlsRhsVec {K : ℕ} (Ω_grid : Finset ℝ) (w : ℝ → ℝ) (I_bar : ℝ → ℝ)
    (B_check : Fin K → ℝ → ℝ) : Fin K → ℝ :=
  fun j ↦ ∑ ω ∈ Ω_grid, (w ω)⁻¹ * B_check j ω * I_bar ω
/-- Function-level definitional equality for `wlsRhsVec`. -/
lemma wlsRhsVec_def {K : ℕ} (Ω_grid : Finset ℝ) (w : ℝ → ℝ) (I_bar : ℝ → ℝ)
    (B_check : Fin K → ℝ → ℝ) :
    wlsRhsVec Ω_grid w I_bar B_check =
      fun j : Fin K ↦ ∑ ω ∈ Ω_grid, (w ω)⁻¹ * B_check j ω * I_bar ω := by rfl
/-- Entrywise evaluation of `wlsRhsVec`. -/
@[simp, grind =] lemma wlsRhsVec_apply {K : ℕ} (Ω_grid : Finset ℝ) (w : ℝ → ℝ) (I_bar : ℝ → ℝ)
    (B_check : Fin K → ℝ → ℝ) (j : Fin K) :
    wlsRhsVec Ω_grid w I_bar B_check j =
      ∑ ω ∈ Ω_grid, (w ω)⁻¹ * B_check j ω * I_bar ω := by rfl

/-- Closed-form weighted least-squares parameter estimator $\hat{\vartheta} = G^{-1} b$ for
`wlsObjective`. -/
noncomputable def wlsEstimator {K : ℕ} (Ω_grid : Finset ℝ) (w : ℝ → ℝ) (I_bar : ℝ → ℝ)
    (B_check : Fin K → ℝ → ℝ) : Fin K → ℝ :=
  Matrix.mulVec (wlsGramMatrix Ω_grid w B_check)⁻¹ (wlsRhsVec Ω_grid w I_bar B_check)
/-- Function-level definitional equality for `wlsEstimator`. -/
lemma wlsEstimator_def {K : ℕ} (Ω_grid : Finset ℝ) (w : ℝ → ℝ) (I_bar : ℝ → ℝ)
    (B_check : Fin K → ℝ → ℝ) :
    wlsEstimator Ω_grid w I_bar B_check =
      Matrix.mulVec (wlsGramMatrix Ω_grid w B_check)⁻¹ (wlsRhsVec Ω_grid w I_bar B_check) := by
  rfl
/-- Pointwise evaluation of `wlsEstimator` at parameter index $k$. -/
@[simp, grind =] lemma wlsEstimator_apply {K : ℕ} (Ω_grid : Finset ℝ) (w : ℝ → ℝ)
    (I_bar : ℝ → ℝ) (B_check : Fin K → ℝ → ℝ) (k : Fin K) :
    wlsEstimator Ω_grid w I_bar B_check k =
      Matrix.mulVec (wlsGramMatrix Ω_grid w B_check)⁻¹ (wlsRhsVec Ω_grid w I_bar B_check) k := by
  rfl

/-- Linear reconstruction weights
$c_k(\omega) = \sum_{j=0}^{K-1} (G^{-1})_{k,j} w(\omega)^{-1} \check{B}_j(\omega)$
representing `wlsEstimator` as a linear functional of `I_bar`. -/
noncomputable def wlsSolverWeights {K : ℕ} (Ω_grid : Finset ℝ) (w : ℝ → ℝ)
    (B_check : Fin K → ℝ → ℝ) (k : Fin K) (ω : ℝ) : ℝ :=
  ∑ j : Fin K, (wlsGramMatrix Ω_grid w B_check)⁻¹ k j * ((w ω)⁻¹ * B_check j ω)
/-- Function-level definitional equality for `wlsSolverWeights`. -/
lemma wlsSolverWeights_def {K : ℕ} (Ω_grid : Finset ℝ) (w : ℝ → ℝ)
    (B_check : Fin K → ℝ → ℝ) (k : Fin K) :
    wlsSolverWeights Ω_grid w B_check k = fun ω : ℝ ↦
      ∑ j : Fin K, (wlsGramMatrix Ω_grid w B_check)⁻¹ k j * ((w ω)⁻¹ * B_check j ω) := by rfl
/-- Pointwise evaluation of `wlsSolverWeights`. -/
@[simp, grind =] lemma wlsSolverWeights_apply {K : ℕ} (Ω_grid : Finset ℝ) (w : ℝ → ℝ)
    (B_check : Fin K → ℝ → ℝ) (k : Fin K) (ω : ℝ) :
    wlsSolverWeights Ω_grid w B_check k ω =
      ∑ j : Fin K, (wlsGramMatrix Ω_grid w B_check)⁻¹ k j * ((w ω)⁻¹ * B_check j ω) := by rfl

/-- Equivalence between the first-order WLS normal equations and the matrix equation
$G \vartheta = b$. -/
theorem wlsObjective_normalEq_iff_mulVec {K : ℕ} (Ω_grid : Finset ℝ) (w : ℝ → ℝ)
    (I_bar : ℝ → ℝ) (B_check : Fin K → ℝ → ℝ) (ϑ : Fin K → ℝ) :
    (∀ j : Fin K, ∑ ω ∈ Ω_grid,
        (w ω)⁻¹ * B_check j ω * (∑ k : Fin K, ϑ k * B_check k ω - I_bar ω) = 0) ↔
      Matrix.mulVec (wlsGramMatrix Ω_grid w B_check) ϑ = wlsRhsVec Ω_grid w I_bar B_check := by
  have hrow (j : Fin K) :
      (∑ ω ∈ Ω_grid, (w ω)⁻¹ * B_check j ω * (∑ k : Fin K, ϑ k * B_check k ω - I_bar ω)) =
        Matrix.mulVec (wlsGramMatrix Ω_grid w B_check) ϑ j -
          wlsRhsVec Ω_grid w I_bar B_check j := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]
      dsimp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [wlsGramMatrix_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun ω _ ↦ by ring
  simp_rw [hrow, sub_eq_zero]; exact funext_iff.symm

/-- **Global WLS optimality of `wlsEstimator`**: when $w(\omega) \ge 0$ on `Ω_grid` and the WLS
Gram matrix is invertible, `wlsEstimator` globally minimizes `wlsObjective`. -/
theorem wlsEstimator_isMinOn {K : ℕ} (Ω_grid : Finset ℝ) {w : ℝ → ℝ}
    (hw : ∀ ω ∈ Ω_grid, 0 ≤ w ω) (I_bar : ℝ → ℝ) (B_check : Fin K → ℝ → ℝ)
    (hdet : IsUnit (wlsGramMatrix Ω_grid w B_check).det) :
    IsMinOn (wlsObjective Ω_grid w I_bar B_check) Set.univ
      (wlsEstimator Ω_grid w I_bar B_check) := by
  rw [wlsObjective_isMinOn_iff_normalEq Ω_grid hw, wlsObjective_normalEq_iff_mulVec,
    wlsEstimator_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Uniqueness of the WLS global minimizer when the Gram matrix is nonsingular. -/
theorem wlsEstimator_eq_of_isMinOn {K : ℕ} (Ω_grid : Finset ℝ) {w : ℝ → ℝ}
    (hw : ∀ ω ∈ Ω_grid, 0 ≤ w ω) {I_bar : ℝ → ℝ} {B_check : Fin K → ℝ → ℝ}
    (hdet : IsUnit (wlsGramMatrix Ω_grid w B_check).det) {ϑ : Fin K → ℝ}
    (hmin : IsMinOn (wlsObjective Ω_grid w I_bar B_check) Set.univ ϑ) :
    ϑ = wlsEstimator Ω_grid w I_bar B_check := by
  have hmul := (wlsObjective_normalEq_iff_mulVec Ω_grid w I_bar B_check ϑ).mp
    ((wlsObjective_isMinOn_iff_normalEq Ω_grid hw I_bar B_check ϑ).mp hmin)
  calc ϑ = Matrix.mulVec (1 : Matrix (Fin K) (Fin K) ℝ) ϑ := (Matrix.one_mulVec ϑ).symm
    _ = Matrix.mulVec ((wlsGramMatrix Ω_grid w B_check)⁻¹ * wlsGramMatrix Ω_grid w B_check) ϑ := by
        rw [Matrix.nonsing_inv_mul _ hdet]
    _ = Matrix.mulVec (wlsGramMatrix Ω_grid w B_check)⁻¹
          (Matrix.mulVec (wlsGramMatrix Ω_grid w B_check) ϑ) :=
        (Matrix.mulVec_mulVec _ _ _).symm
    _ = wlsEstimator Ω_grid w I_bar B_check := by rw [hmul]; rfl

/-- Linear-functional representation of `wlsEstimator` in terms of `wlsSolverWeights`. -/
theorem wlsEstimator_eq_sum_wlsSolverWeights {K : ℕ} (Ω_grid : Finset ℝ) (w : ℝ → ℝ)
    (I_bar : ℝ → ℝ) (B_check : Fin K → ℝ → ℝ) (k : Fin K) :
    wlsEstimator Ω_grid w I_bar B_check k =
      ∑ ω ∈ Ω_grid, wlsSolverWeights Ω_grid w B_check k ω * I_bar ω := by
  rw [wlsEstimator_apply]
  dsimp only [Matrix.mulVec, dotProduct]
  simp_rw [wlsSolverWeights_apply, wlsRhsVec_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ω _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Biorthogonality of WLS solver weights**: when the Gram matrix is nonsingular, the weights
`wlsSolverWeights` satisfy the duality relation $\sum_{\omega \in \Omega_{\mathrm{grid}}}
c_k(\omega) \check{B}_j(\omega) = \delta_{j, k}$. -/
theorem wlsSolverWeights_biorthogonal {K : ℕ} (Ω_grid : Finset ℝ) (w : ℝ → ℝ)
    (B_check : Fin K → ℝ → ℝ) (hdet : IsUnit (wlsGramMatrix Ω_grid w B_check).det)
    (j k : Fin K) :
    ∑ ω ∈ Ω_grid, wlsSolverWeights Ω_grid w B_check k ω * B_check j ω =
      if j = k then 1 else 0 := by
  simp only [wlsSolverWeights_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hmat :
      ∑ m : Fin K, ∑ ω ∈ Ω_grid,
          (wlsGramMatrix Ω_grid w B_check)⁻¹ k m * ((w ω)⁻¹ * B_check m ω) * B_check j ω =
        ((wlsGramMatrix Ω_grid w B_check)⁻¹ * wlsGramMatrix Ω_grid w B_check) k j := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [wlsGramMatrix_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω _ ↦ by ring
  rw [hmat, Matrix.nonsing_inv_mul _ hdet, Matrix.one_apply]
  simp only [eq_comm]

/-- Scaling all WLS variance weights by a positive constant $c > 0$ (as motivated by Theorem 1b)
leaves `wlsEstimator` unchanged. -/
theorem wlsEstimator_const_mul_weights {K : ℕ} (Ω_grid : Finset ℝ) {w : ℝ → ℝ}
    (hw : ∀ ω ∈ Ω_grid, 0 ≤ w ω) (I_bar : ℝ → ℝ) {B_check : Fin K → ℝ → ℝ}
    (hdet : IsUnit (wlsGramMatrix Ω_grid w B_check).det) {c : ℝ} (hc : 0 < c) :
    wlsEstimator Ω_grid (fun ω ↦ c * w ω) I_bar B_check =
      wlsEstimator Ω_grid w I_bar B_check := by
  have hmin_w := wlsEstimator_isMinOn Ω_grid hw I_bar B_check hdet
  have hnorm := (wlsObjective_isMinOn_iff_normalEq Ω_grid hw I_bar B_check _).mp hmin_w
  have hmin_cw : IsMinOn (wlsObjective Ω_grid (fun ω ↦ c * w ω) I_bar B_check) Set.univ
      (wlsEstimator Ω_grid w I_bar B_check) := by
    rw [wlsObjective_isMinOn_iff_normalEq Ω_grid (fun ω hω ↦ mul_nonneg hc.le (hw ω hω))]
    intro j
    calc (∑ ω ∈ Ω_grid, (c * w ω)⁻¹ * B_check j ω *
            (∑ k : Fin K, wlsEstimator Ω_grid w I_bar B_check k * B_check k ω - I_bar ω))
        = c⁻¹ * ∑ ω ∈ Ω_grid, (w ω)⁻¹ * B_check j ω *
            (∑ k : Fin K, wlsEstimator Ω_grid w I_bar B_check k * B_check k ω - I_bar ω) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ ↦ ?_; rw [mul_inv]; ring
      _ = 0 := by rw [hnorm j, mul_zero]
  have hG : wlsGramMatrix Ω_grid (fun ω ↦ c * w ω) B_check =
      c⁻¹ • wlsGramMatrix Ω_grid w B_check := by
    ext j k; simp only [wlsGramMatrix_apply, Matrix.smul_apply, smul_eq_mul, mul_inv, mul_assoc,
      ← Finset.mul_sum]
  have hdet_cw : IsUnit (wlsGramMatrix Ω_grid (fun ω ↦ c * w ω) B_check).det := by
    rw [hG, Matrix.det_smul]
    exact (IsUnit.mk0 _ (pow_ne_zero _ (inv_ne_zero hc.ne'))).mul hdet
  exact (wlsEstimator_eq_of_isMinOn Ω_grid (fun ω hω ↦ mul_nonneg hc.le (hw ω hω))
    hdet_cw hmin_cw).symm

/-- Closed-form empirical WLS parameter estimator $\hat{\vartheta}$ solving Equation (16) with
empirical weights $\bar{I}(\omega)^{-2}$. -/
noncomputable def empiricalWlsEstimator {K : ℕ} (Ω_grid : Finset ℝ) (I_bar : ℝ → ℝ)
    (B_check : Fin K → ℝ → ℝ) : Fin K → ℝ :=
  wlsEstimator Ω_grid (fun ω ↦ (I_bar ω) ^ 2) I_bar B_check
/-- Function-level definitional equality for `empiricalWlsEstimator`. -/
lemma empiricalWlsEstimator_def {K : ℕ} (Ω_grid : Finset ℝ) (I_bar : ℝ → ℝ)
    (B_check : Fin K → ℝ → ℝ) :
    empiricalWlsEstimator Ω_grid I_bar B_check =
      wlsEstimator Ω_grid (fun ω ↦ (I_bar ω) ^ 2) I_bar B_check := by rfl
/-- Pointwise evaluation of `empiricalWlsEstimator`. -/
@[simp, grind =] lemma empiricalWlsEstimator_apply {K : ℕ} (Ω_grid : Finset ℝ) (I_bar : ℝ → ℝ)
    (B_check : Fin K → ℝ → ℝ) (k : Fin K) :
    empiricalWlsEstimator Ω_grid I_bar B_check k =
      wlsEstimator Ω_grid (fun ω ↦ (I_bar ω) ^ 2) I_bar B_check k := by rfl
/-- **Global optimality of `empiricalWlsEstimator`** for Equation (16) (`empiricalWlsObjective`)
when the empirical WLS Gram matrix is invertible. -/
theorem empiricalWlsEstimator_isMinOn {K : ℕ} (Ω_grid : Finset ℝ) (I_bar : ℝ → ℝ)
    (B_check : Fin K → ℝ → ℝ)
    (hdet : IsUnit (wlsGramMatrix Ω_grid (fun ω ↦ (I_bar ω) ^ 2) B_check).det) :
    IsMinOn (empiricalWlsObjective Ω_grid I_bar B_check) Set.univ
      (empiricalWlsEstimator Ω_grid I_bar B_check) := by
  have hfun : empiricalWlsObjective Ω_grid I_bar B_check =
      wlsObjective Ω_grid (fun ω ↦ (I_bar ω) ^ 2) I_bar B_check :=
    funext (empiricalWlsObjective_eq_wlsObjective_sq Ω_grid I_bar B_check)
  rw [hfun]
  exact wlsEstimator_isMinOn Ω_grid (fun ω _ ↦ sq_nonneg (I_bar ω)) I_bar B_check hdet
/-- Uniqueness of the global minimizer of Equation (16) when its Gram matrix is nonsingular. -/
theorem empiricalWlsEstimator_eq_of_isMinOn {K : ℕ} (Ω_grid : Finset ℝ) {I_bar : ℝ → ℝ}
    {B_check : Fin K → ℝ → ℝ}
    (hdet : IsUnit (wlsGramMatrix Ω_grid (fun ω ↦ (I_bar ω) ^ 2) B_check).det)
    {ϑ : Fin K → ℝ} (hmin : IsMinOn (empiricalWlsObjective Ω_grid I_bar B_check) Set.univ ϑ) :
    ϑ = empiricalWlsEstimator Ω_grid I_bar B_check := by
  have hfun : empiricalWlsObjective Ω_grid I_bar B_check =
      wlsObjective Ω_grid (fun ω ↦ (I_bar ω) ^ 2) I_bar B_check :=
    funext (empiricalWlsObjective_eq_wlsObjective_sq Ω_grid I_bar B_check)
  rw [hfun] at hmin
  exact wlsEstimator_eq_of_isMinOn Ω_grid (fun ω _ ↦ sq_nonneg (I_bar ω)) hdet hmin

/-- Unit-mass symmetric rectangular basis $\delta_j^{-1}\mathrm{symrect}(\omega;
\omega_j^{\mathrm{c}}, \delta_j)$ implicit in Section 3.3 line 215. -/
noncomputable def normalizedSymrect {Δ : ℝ} {K : ℕ} (P : FreqPartition Δ K) (j : Fin K)
    (ω : ℝ) : ℝ :=
  (P.width j)⁻¹ * symrect ω (P.center j) (P.width j)
/-- Function-level definitional equality for `normalizedSymrect`. -/
lemma normalizedSymrect_def {Δ : ℝ} {K : ℕ} (P : FreqPartition Δ K) (j : Fin K) :
    normalizedSymrect P j =
      fun ω : ℝ ↦ (P.width j)⁻¹ * symrect ω (P.center j) (P.width j) := by rfl
/-- Pointwise evaluation of `normalizedSymrect`. -/
@[simp, grind =] lemma normalizedSymrect_apply {Δ : ℝ} {K : ℕ} (P : FreqPartition Δ K)
    (j : Fin K) (ω : ℝ) :
    normalizedSymrect P j ω = (P.width j)⁻¹ * symrect ω (P.center j) (P.width j) := by rfl
/-- Interval integrability of `normalizedSymrect P j` on $[-\pi/\Delta, \pi/\Delta]$. -/
theorem intervalIntegrable_normalizedSymrect {Δ : ℝ} {K : ℕ} (P : FreqPartition Δ K) (j : Fin K) :
    IntervalIntegrable (normalizedSymrect P j) volume (-Real.pi / Δ) (Real.pi / Δ) :=
  (intervalIntegrable_symrect (P.width_pos j) (P.half_width_le_center j)
    (P.center_add_half_width_le j)).const_mul _

/-- **Discrepancy witness between §3.2 `symrect` and §3.3 line 215 normalization**: on the
one-bin regular partition `evenFreqPartition` at $\Delta = 1$, `symrect` evaluates to $1$ at the
bin center, whereas the line-215 relation $B_0(\omega_0^{\mathrm{c}}) = \delta_0^{-1}$ gives
$\pi^{-1} \ne 1$. -/
theorem symrect_center_ne_inv_width :
    let P := evenFreqPartition zero_lt_one one_pos
    symrect (P.center 0) (P.center 0) (P.width 0) = 1 ∧
      normalizedSymrect P 0 (P.center 0) = (P.width 0)⁻¹ ∧
      (P.width 0)⁻¹ = Real.pi⁻¹ ∧
      symrect (P.center 0) (P.center 0) (P.width 0) ≠ (P.width 0)⁻¹ := by
  intro P
  have hsym := symrect_center (P.width_pos 0) (P.half_width_le_center 0)
  have hw : P.width 0 = Real.pi := by
    rw [evenFreqPartition_width zero_lt_one one_pos 0]; simp
  refine ⟨hsym, by rw [normalizedSymrect_apply, hsym, mul_one], by rw [hw], ?_⟩
  rw [hsym, hw]
  exact ne_of_gt (inv_lt_one_of_one_lt₀ (by linarith [Real.two_le_pi]))

/-- The debiased Welch point estimator $\hat{I}(\omega_k) = \hat{a}_k / \delta_k$ at bin $k$. -/
noncomputable def debiasedWelchPointEstimate {K : ℕ} (hat_a : Fin K → ℝ) (δ : Fin K → ℝ)
    (k : Fin K) : ℝ := hat_a k / δ k
/-- Function-level definitional equality for `debiasedWelchPointEstimate`. -/
lemma debiasedWelchPointEstimate_def {K : ℕ} (hat_a : Fin K → ℝ) (δ : Fin K → ℝ) :
    debiasedWelchPointEstimate hat_a δ = fun k : Fin K ↦ hat_a k / δ k := by rfl
/-- Pointwise evaluation of `debiasedWelchPointEstimate` at bin index $k$. -/
@[simp, grind =] lemma debiasedWelchPointEstimate_apply {K : ℕ} (hat_a : Fin K → ℝ)
    (δ : Fin K → ℝ) (k : Fin K) :
    debiasedWelchPointEstimate hat_a δ k = hat_a k / δ k := by rfl
/-- Evaluating the unit-mass rectangular basis expansion at bin center $\omega_k^{\mathrm{c}}$
recovers `debiasedWelchPointEstimate`. -/
theorem basisSpectralExpansion_normalizedSymrect_center {Δ : ℝ} {K : ℕ} (P : FreqPartition Δ K)
    (hat_a : Fin K → ℝ) (k : Fin K) :
    basisSpectralExpansion
        (fun j ω ↦ (P.width j)⁻¹ * symrect ω (P.center j) (P.width j)) hat_a (P.center k) =
      debiasedWelchPointEstimate hat_a P.width k := by
  have hω : P.center k ∈ Set.Ioo (P.grid k.castSucc) (P.grid k.succ) :=
    ⟨by linarith [P.center_sub_half_width k, P.width_pos k],
     by linarith [P.center_add_half_width k, P.width_pos k]⟩
  rw [basisSpectralExpansion_apply, debiasedWelchPointEstimate_apply]
  simp_rw [symrect_eq_ite_on_bin P k _ hω, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ]
  simp [div_eq_mul_inv]

/-- Politis–Romano non-negative projection $\max(0, x)$ onto $[0, \infty)$. -/
def nonnegTrunc (x : ℝ) : ℝ := max 0 x
/-- Function-level definitional equality for `nonnegTrunc`. -/
lemma nonnegTrunc_def : nonnegTrunc = fun x : ℝ ↦ max 0 x := by rfl
/-- Pointwise evaluation of `nonnegTrunc`. -/
@[simp, grind =] lemma nonnegTrunc_apply (x : ℝ) : nonnegTrunc x = max 0 x := by rfl
/-- Nonnegativity of `nonnegTrunc`. -/
theorem nonnegTrunc_nonneg (x : ℝ) : 0 ≤ nonnegTrunc x := le_max_left 0 x
/-- Pointwise squared-error reduction of non-negative truncation for $f \ge 0$. -/
theorem sq_nonnegTrunc_sub_le_sq_sub {f : ℝ} (hf : 0 ≤ f) (x : ℝ) :
    (nonnegTrunc x - f) ^ 2 ≤ (x - f) ^ 2 := by
  rw [nonnegTrunc_apply]; rcases le_total 0 x with hx | hx
  · rw [max_eq_right hx]
  · rw [max_eq_left hx]; nlinarith
/-- Strict pointwise squared-error reduction when $x < 0$ and $f \ge 0$. -/
theorem sq_nonnegTrunc_sub_lt_sq_sub_of_neg {f x : ℝ} (hf : 0 ≤ f) (hx : x < 0) :
    (nonnegTrunc x - f) ^ 2 < (x - f) ^ 2 := by
  rw [nonnegTrunc_apply, max_eq_left hx.le]
  have hsq : 0 < x ^ 2 := sq_pos_of_ne_zero hx.ne; nlinarith
/-- **Mean-squared error reduction under non-negative projection.** Projecting any $L^2$ spectral
estimator onto $[0, \infty)$ via `nonnegTrunc` weakly reduces its mean squared error. -/
theorem integral_sq_nonnegTrunc_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f_hat : Ω → ℝ} {f : ℝ} (hf : 0 ≤ f) (hm : AEStronglyMeasurable f_hat P)
    (hint : Integrable (fun ω' : Ω ↦ (f_hat ω' - f) ^ 2) P) :
    (∫ ω', (nonnegTrunc (f_hat ω') - f) ^ 2 ∂P) ≤ ∫ ω', (f_hat ω' - f) ^ 2 ∂P := by
  have hm_trunc : AEStronglyMeasurable (fun ω' : Ω ↦ (nonnegTrunc (f_hat ω') - f) ^ 2) P :=
    ((continuous_const.max continuous_id).sub continuous_const |>.pow 2).comp_aestronglyMeasurable
      hm
  have hint_trunc : Integrable (fun ω' : Ω ↦ (nonnegTrunc (f_hat ω') - f) ^ 2) P :=
    hint.mono' hm_trunc (Eventually.of_forall fun ω' ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sq_nonnegTrunc_sub_le_sq_sub hf (f_hat ω'))
  exact integral_mono hint_trunc hint (fun ω' ↦ sq_nonnegTrunc_sub_le_sq_sub hf (f_hat ω'))

/-- **Linear unbiasedness of debiased basis estimators** under biorthogonal reconstruction weights
$\sum_{\omega \in \Omega_{\mathrm{grid}}} c_k(\omega) \check{B}_j(\omega) = \delta_{j, k}$. -/
theorem linearEstimator_unbiased {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {K : ℕ}
    (Ω_grid : Finset ℝ) (I_bar : ℝ → Ω → ℝ) (B_check : Fin K → ℝ → ℝ) (a : Fin K → ℝ)
    (c : Fin K → ℝ → ℝ) (k : Fin K) (hint : ∀ ω ∈ Ω_grid, Integrable (I_bar ω) P)
    (hexp : ∀ ω ∈ Ω_grid, (∫ ω', I_bar ω ω' ∂P) = ∑ j : Fin K, a j * B_check j ω)
    (horth : ∀ j : Fin K, ∑ ω ∈ Ω_grid, c k ω * B_check j ω = if j = k then 1 else 0) :
    (∫ ω', (∑ ω ∈ Ω_grid, c k ω * I_bar ω ω') ∂P) = a k := by
  rw [integral_finsetSum Ω_grid fun ω hω ↦ (hint ω hω).const_mul (c k ω)]
  have h1 : ∑ ω ∈ Ω_grid, (∫ ω', c k ω * I_bar ω ω' ∂P) =
      ∑ j : Fin K, a j * ∑ ω ∈ Ω_grid, c k ω * B_check j ω := by
    have h0 : ∑ ω ∈ Ω_grid, (∫ ω', c k ω * I_bar ω ω' ∂P) =
        ∑ ω ∈ Ω_grid, c k ω * (∫ ω', I_bar ω ω' ∂P) :=
      Finset.sum_congr rfl fun ω _ ↦ integral_const_mul _ _
    have hswap : ∑ ω ∈ Ω_grid, c k ω * (∫ ω', I_bar ω ω' ∂P) =
        ∑ ω ∈ Ω_grid, ∑ j : Fin K, a j * (c k ω * B_check j ω) :=
      Finset.sum_congr rfl fun ω hω ↦ by
        rw [hexp ω hω, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h0, hswap, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
  rw [h1]; simp_rw [horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

private lemma variance_const_mul_welch {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (c : ℝ) (Y : Ω → ℝ) :
    ProbabilityTheory.variance (fun ω' : Ω ↦ c * Y ω') P =
      c ^ 2 * ProbabilityTheory.variance Y P :=
  ProbabilityTheory.variance_smul c Y P

private lemma variance_finset_sum_le_card_mul_sum_variance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ι : Type*} (s : Finset ι) (Y : ι → Ω → ℝ)
    (hY : ∀ i ∈ s, MemLp (Y i) 2 P) :
    Var[fun ω' ↦ ∑ i ∈ s, Y i ω'; P] ≤ (s.card : ℝ) * ∑ i ∈ s, Var[Y i; P] := by
  have hsum_L2 : MemLp (fun ω' ↦ ∑ i ∈ s, Y i ω') 2 P := memLp_finsetSum s hY
  have hmean : (∫ ω', (∑ i ∈ s, Y i ω') ∂P) = ∑ i ∈ s, ∫ ω', Y i ω' ∂P :=
    integral_finsetSum s fun i hi ↦ (hY i hi).integrable one_le_two
  have hsq_int (i : ι) (hi : i ∈ s) : Integrable (fun ω' ↦ (Y i ω' - ∫ u, Y i u ∂P) ^ 2) P :=
    ((hY i hi).sub (memLp_const _)).integrable_sq
  have hsum_sq_int : Integrable (fun ω' ↦ (∑ i ∈ s, (Y i ω' - ∫ u, Y i u ∂P)) ^ 2) P := by
    simpa only [← hmean, Finset.sum_sub_distrib, Pi.sub_apply] using
      (hsum_L2.sub (memLp_const _)).integrable_sq
  rw [variance_eq_integral hsum_L2.aemeasurable, hmean]
  have hpt (ω' : Ω) : ((∑ i ∈ s, Y i ω') - ∑ i ∈ s, ∫ u, Y i u ∂P) ^ 2 ≤
      (s.card : ℝ) * ∑ i ∈ s, (Y i ω' - ∫ u, Y i u ∂P) ^ 2 := by
    rw [← Finset.sum_sub_distrib]; exact sq_sum_le_card_mul_sum_sq
  calc ∫ ω', ((∑ i ∈ s, Y i ω') - ∑ i ∈ s, ∫ u, Y i u ∂P) ^ 2 ∂P
      ≤ ∫ ω', (s.card : ℝ) * ∑ i ∈ s, (Y i ω' - ∫ u, Y i u ∂P) ^ 2 ∂P :=
        integral_mono (by simpa only [← Finset.sum_sub_distrib] using hsum_sq_int)
          ((MeasureTheory.integrable_finsetSum s hsq_int).const_mul _) hpt
    _ = (s.card : ℝ) * ∑ i ∈ s, Var[Y i; P] := by
        rw [integral_const_mul, integral_finsetSum s hsq_int]
        congr 1; exact Finset.sum_congr rfl fun i hi ↦
          (variance_eq_integral (hY i hi).aemeasurable).symm

/-- **Finite-sample $O(1/M)$ variance bound for linear combinations of Welch estimators.** Any
finite linear combination $\sum_{\omega \in \Omega_{\mathrm{grid}}} c_k(\omega)
\bar{I}_L(\omega; h)$ has variance bounded by $C / M$. -/
theorem variance_linearEstimator_welchEstimator_le_div_M {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsFourthOrderStationary X P) {Δ : ℝ} (hΔ : 0 ≤ Δ) (L : ℕ) {S : ℕ} (hS : 0 < S)
    {h : ℕ → ℝ} (hh : IsUnitTaper L h)
    (hγ : Summable (fun τ : ℤ ↦ |processAutocov X P τ|))
    (hK : Summable (fun q : ℤ × ℤ × ℤ ↦ |fourthCumulant X P q.1 q.2.1 q.2.2|))
    {K : ℕ} (Ω_grid : Finset ℝ) (c : Fin K → ℝ → ℝ) (k : Fin K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 0 < M →
      Var[fun ω' ↦ ∑ ω ∈ Ω_grid, c k ω * welchEstimator Δ M L S h (fun t ↦ X t ω') ω; P] ≤
        C / (M : ℝ) := by
  choose C_fun hC_nn hC_le using fun ω : ℝ ↦
    variance_welchEstimator_le_div_M hX hΔ L hS hh hγ hK ω
  let C : ℝ := (Ω_grid.card : ℝ) * ∑ ω ∈ Ω_grid, c k ω ^ 2 * C_fun ω
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun ω _ ↦ mul_nonneg (sq_nonneg _) (hC_nn ω))
  refine ⟨C, hC, fun M hM ↦ ?_⟩
  have hL2 (ω : ℝ) (_ : ω ∈ Ω_grid) :
      MemLp (fun ω' ↦ c k ω * welchEstimator Δ M L S h (fun t ↦ X t ω') ω) 2 P :=
    (hX.memLp_two_welchEstimator hΔ M L S h ω).const_mul (c k ω)
  calc Var[fun ω' ↦ ∑ ω ∈ Ω_grid, c k ω * welchEstimator Δ M L S h (fun t ↦ X t ω') ω; P]
      ≤ (Ω_grid.card : ℝ) * ∑ ω ∈ Ω_grid,
          Var[fun ω' ↦ c k ω * welchEstimator Δ M L S h (fun t ↦ X t ω') ω; P] :=
        variance_finset_sum_le_card_mul_sum_variance Ω_grid _ hL2
    _ = (Ω_grid.card : ℝ) * ∑ ω ∈ Ω_grid,
          c k ω ^ 2 * Var[fun ω' ↦ welchEstimator Δ M L S h (fun t ↦ X t ω') ω; P] := by
        congr 1; exact Finset.sum_congr rfl fun ω _ ↦ variance_const_mul_welch (c k ω) _
    _ ≤ (Ω_grid.card : ℝ) * ∑ ω ∈ Ω_grid, c k ω ^ 2 * (C_fun ω / (M : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ ↦
          mul_le_mul_of_nonneg_left (hC_le ω M hM) (sq_nonneg _)) (Nat.cast_nonneg _)
    _ = C / (M : ℝ) := by dsimp only [C]; simp_rw [← mul_div_assoc, ← Finset.sum_div]; ring

/-- **$O_p(M^{-1/2})$ convergence rate for linear combinations of Welch estimators.** Any finite
linear combination of Welch estimators converges to its expectation at rate $O_p(M^{-1/2})$. -/
theorem linearEstimator_welchEstimator_isBigOInProb {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsFourthOrderStationary X P) {Δ : ℝ} (hΔ : 0 ≤ Δ) (L : ℕ) {S : ℕ} (hS : 0 < S)
    {h : ℕ → ℝ} (hh : IsUnitTaper L h)
    (hγ : Summable (fun τ : ℤ ↦ |processAutocov X P τ|))
    (hK : Summable (fun q : ℤ × ℤ × ℤ ↦ |fourthCumulant X P q.1 q.2.1 q.2.2|))
    {K : ℕ} (Ω_grid : Finset ℝ) (c : Fin K → ℝ → ℝ) (k : Fin K) :
    IsBigOInProb P atTop
      (fun (M : ℕ) ω' ↦
        (∑ ω ∈ Ω_grid, c k ω * welchEstimator Δ M L S h (fun t ↦ X t ω') ω) -
          ∑ ω ∈ Ω_grid, c k ω * ∫ u, taperedPeriodogram Δ L h (fun t ↦ X t u) ω ∂P)
      (fun M : ℕ ↦ (M : ℝ) ^ (-(1 / 2 : ℝ))) := by
  let μ : ℝ := ∑ ω ∈ Ω_grid, c k ω * ∫ u, taperedPeriodogram Δ L h (fun t ↦ X t u) ω ∂P
  rcases variance_linearEstimator_welchEstimator_le_div_M
    hX hΔ L hS hh hγ hK Ω_grid c k with ⟨C, hC_nn, hC⟩
  refine isBigOInProb_of_L2_bound (.of_forall fun M ↦ ?_)
    ((eventually_gt_atTop 0).mono fun M hM ↦ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hM) _).ne')
    ⟨C, hC_nn, (eventually_gt_atTop 0).mono fun M hM ↦ ?_⟩
  · exact ((memLp_finsetSum Ω_grid fun ω _ ↦
      (hX.memLp_two_welchEstimator hΔ M L S h ω).const_mul _).sub (memLp_const μ)).integrable_sq
  · have hmean : (∫ ω', (∑ ω ∈ Ω_grid, c k ω *
          welchEstimator Δ M L S h (fun t ↦ X t ω') ω) ∂P) = μ := by
      rw [integral_finsetSum Ω_grid fun ω _ ↦
        ((hX.memLp_two_welchEstimator hΔ M L S h ω).integrable one_le_two).const_mul _]
      exact Finset.sum_congr rfl fun ω _ ↦ by
        rw [integral_const_mul,
          integral_welchEstimator_eq_integral_taperedPeriodogram hX hΔ hM L S]
    have hvar_eq : (∫ ω', ((∑ ω ∈ Ω_grid, c k ω *
          welchEstimator Δ M L S h (fun t ↦ X t ω') ω) - μ) ^ 2 ∂P) =
        Var[fun ω' ↦ ∑ ω ∈ Ω_grid, c k ω *
          welchEstimator Δ M L S h (fun t ↦ X t ω') ω; P] := by
      rw [variance_eq_integral (memLp_finsetSum Ω_grid fun ω _ ↦
        (hX.memLp_two_welchEstimator hΔ M L S h ω).const_mul _).aemeasurable, hmean]
    have hrpow_sq : ((M : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (M : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_pos.mpr hM).le,
        show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    rw [hvar_eq, hrpow_sq, ← div_eq_mul_inv]; exact hC M hM

/-- Autocovariance decomposition $\gamma(\tau) = \sum_k a_k \rho_k(\tau)$ from a basis expansion
$f(\omega) = \sum_k a_k B_k(\omega)$ on $[-\pi / \Delta, \pi / \Delta]$. -/
theorem processAutocov_eq_sum_basisAutocov_of_spectralDensity_eq {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {P : Measure Ω} (hX : IsFourthOrderStationary X P)
    {Δ : ℝ} (hΔ : 0 < Δ) (hγ : Summable (fun τ : ℤ ↦ |processAutocov X P τ|)) {K : ℕ}
    {B : Fin K → ℝ → ℝ}
    (hB_int : ∀ k : Fin K, IntervalIntegrable (B k) volume (-Real.pi / Δ) (Real.pi / Δ))
    {a : Fin K → ℝ}
    (hf : ∀ ω ∈ Set.Icc (-Real.pi / Δ) (Real.pi / Δ),
      spectralDensity Δ (processAutocov X P) ω = basisSpectralExpansion B a ω) (τ : ℤ) :
    processAutocov X P τ = ∑ k : Fin K, a k * basisAutocorr Δ (B k) τ := by
  have hle : -Real.pi / Δ ≤ Real.pi / Δ := by rw [neg_div]; linarith [div_pos Real.pi_pos hΔ]
  have hint_eq : (∫ ω in (-Real.pi / Δ)..(Real.pi / Δ),
      spectralDensity Δ (processAutocov X P) ω * Real.cos (ω * (τ : ℝ) * Δ)) =
    ∫ ω in (-Real.pi / Δ)..(Real.pi / Δ),
      basisSpectralExpansion B a ω * Real.cos (ω * (τ : ℝ) * Δ) :=
    intervalIntegral.integral_congr fun ω hω ↦ by
      rw [Set.uIcc_of_le hle] at hω; rw [hf ω hω]
  rw [← fourierInversion_spectralDensity_cos hΔ hX.processAutocov_neg hγ τ, hint_eq,
    ← basisAutocorr_apply, basisAutocorr_basisSpectralExpansion Δ hB_int a τ]

/-- **Exact basis-FFT expectation identity for Welch's estimator.** When $f(\omega) = \sum_{k=1}^K
a_k B_k(\omega)$ on $[-\pi/\Delta, \pi/\Delta]$, $\mathbb{E}[\bar{I}_L(\omega; h)] =
\sum_{k=1}^K a_k \check{B}_k(\omega; h)$. -/
theorem integral_welchEstimator_eq_basisExpansion_biasedBasisFFT {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P] (hX : IsFourthOrderStationary X P)
    {Δ : ℝ} (hΔ : 0 < Δ) {M L : ℕ} (hM : 0 < M) (S : ℕ) {h : ℕ → ℝ} (hh : IsUnitTaper L h)
    (hγ : Summable (fun τ : ℤ ↦ |processAutocov X P τ|)) {K : ℕ} {B : Fin K → ℝ → ℝ}
    (hB_int : ∀ k : Fin K, IntervalIntegrable (B k) volume (-Real.pi / Δ) (Real.pi / Δ))
    {a : Fin K → ℝ}
    (hf : ∀ ω ∈ Set.Icc (-Real.pi / Δ) (Real.pi / Δ),
      spectralDensity Δ (processAutocov X P) ω = basisSpectralExpansion B a ω) (ω : ℝ) :
    (∫ ω', welchEstimator Δ M L S h (fun t ↦ X t ω') ω ∂P) =
      ∑ k : Fin K, a k * biasedBasisFFT Δ L h (B k) ω := by
  rw [integral_welchEstimator_eq_expectedTaperedPeriodogramFFT hX hΔ.le hM S hh ω]
  have hγ_eq : processAutocov X P = fun τ : ℤ ↦ ∑ k : Fin K, a k * basisAutocorr Δ (B k) τ :=
    funext fun τ ↦ processAutocov_eq_sum_basisAutocov_of_spectralDensity_eq hX hΔ hγ hB_int hf τ
  rw [hγ_eq, expectedTaperedPeriodogramFFT_sum_basisAutocorr]

/-- **Remark 2 finite-sample unbiasedness of the WLS Welch estimator**: when $f(\omega) =
\sum_{k=1}^K a_k B_k(\omega)$ on $[-\pi/\Delta, \pi/\Delta]$ and the WLS Gram matrix on
`biasedBasisFFT` is invertible, $\mathbb{E}[\hat{\vartheta}_k] = a_k$. -/
theorem wlsEstimator_welchEstimator_unbiased {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → ℝ}
    {P : Measure Ω} [IsFiniteMeasure P] (hX : IsFourthOrderStationary X P) {Δ : ℝ} (hΔ : 0 < Δ)
    {M L : ℕ} (hM : 0 < M) (S : ℕ) {h : ℕ → ℝ} (hh : IsUnitTaper L h)
    (hγ : Summable (fun τ : ℤ ↦ |processAutocov X P τ|)) {K : ℕ} {B : Fin K → ℝ → ℝ}
    (hB_int : ∀ k : Fin K, IntervalIntegrable (B k) volume (-Real.pi / Δ) (Real.pi / Δ))
    {a : Fin K → ℝ}
    (hf : ∀ ω ∈ Set.Icc (-Real.pi / Δ) (Real.pi / Δ),
      spectralDensity Δ (processAutocov X P) ω = basisSpectralExpansion B a ω)
    (Ω_grid : Finset ℝ) (w : ℝ → ℝ)
    (hdet : IsUnit (wlsGramMatrix Ω_grid w (fun j ω ↦ biasedBasisFFT Δ L h (B j) ω)).det)
    (k : Fin K) :
    (∫ ω', wlsEstimator Ω_grid w (fun ω ↦ welchEstimator Δ M L S h (fun t ↦ X t ω') ω)
        (fun j ω ↦ biasedBasisFFT Δ L h (B j) ω) k ∂P) = a k := by
  let B_check : Fin K → ℝ → ℝ := fun j ω ↦ biasedBasisFFT Δ L h (B j) ω
  simp_rw [show ∀ ω', wlsEstimator Ω_grid w
      (fun ω ↦ welchEstimator Δ M L S h (fun t ↦ X t ω') ω)
      (fun j ω ↦ biasedBasisFFT Δ L h (B j) ω) k =
      ∑ ω ∈ Ω_grid, wlsSolverWeights Ω_grid w B_check k ω *
        welchEstimator Δ M L S h (fun t ↦ X t ω') ω from
    fun ω' ↦ wlsEstimator_eq_sum_wlsSolverWeights _ _ _ _ _]
  exact linearEstimator_unbiased Ω_grid (fun ω ω' ↦ welchEstimator Δ M L S h (fun t ↦ X t ω') ω)
    B_check a (wlsSolverWeights Ω_grid w B_check) k
    (fun ω _ ↦ (hX.memLp_two_welchEstimator hΔ.le M L S h ω).integrable one_le_two)
    (fun ω _ ↦ integral_welchEstimator_eq_basisExpansion_biasedBasisFFT hX hΔ hM S hh hγ hB_int
      hf ω)
    (fun j ↦ wlsSolverWeights_biorthogonal Ω_grid w B_check hdet j k)

/-- **Remark 2 finite-sample $O(1/M)$ variance bound** for the WLS Welch estimator
`wlsEstimator` built from `biasedBasisFFT` and `welchEstimator`. -/
theorem variance_wlsEstimator_welchEstimator_le_div_M {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsFourthOrderStationary X P) {Δ : ℝ} (hΔ : 0 ≤ Δ) (L : ℕ) {S : ℕ} (hS : 0 < S)
    {h : ℕ → ℝ} (hh : IsUnitTaper L h)
    (hγ : Summable (fun τ : ℤ ↦ |processAutocov X P τ|))
    (hK : Summable (fun q : ℤ × ℤ × ℤ ↦ |fourthCumulant X P q.1 q.2.1 q.2.2|))
    {K : ℕ} (Ω_grid : Finset ℝ) (w : ℝ → ℝ) (B : Fin K → ℝ → ℝ) (k : Fin K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 0 < M →
      Var[fun ω' ↦ wlsEstimator Ω_grid w (fun ω ↦ welchEstimator Δ M L S h (fun t ↦ X t ω') ω)
          (fun j ω ↦ biasedBasisFFT Δ L h (B j) ω) k; P] ≤ C / (M : ℝ) := by
  let B_check : Fin K → ℝ → ℝ := fun j ω ↦ biasedBasisFFT Δ L h (B j) ω
  rcases variance_linearEstimator_welchEstimator_le_div_M hX hΔ L hS hh hγ hK Ω_grid
    (wlsSolverWeights Ω_grid w B_check) k with ⟨C, hC_nn, hC⟩
  refine ⟨C, hC_nn, fun M hM ↦ ?_⟩
  simp_rw [show ∀ ω', wlsEstimator Ω_grid w
      (fun ω ↦ welchEstimator Δ M L S h (fun t ↦ X t ω') ω)
      (fun j ω ↦ biasedBasisFFT Δ L h (B j) ω) k =
      ∑ ω ∈ Ω_grid, wlsSolverWeights Ω_grid w B_check k ω *
        welchEstimator Δ M L S h (fun t ↦ X t ω') ω from
    fun ω' ↦ wlsEstimator_eq_sum_wlsSolverWeights _ _ _ _ _]
  exact hC M hM

/-- **Remark 2 $O_p(M^{-1/2})$ convergence rate** of `wlsEstimator` on `biasedBasisFFT` and
`welchEstimator` around the true basis coefficient $a_k$. -/
theorem wlsEstimator_welchEstimator_isBigOInProb {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsFourthOrderStationary X P) {Δ : ℝ} (hΔ : 0 < Δ) (L : ℕ) {S : ℕ} (hS : 0 < S)
    {h : ℕ → ℝ} (hh : IsUnitTaper L h)
    (hγ : Summable (fun τ : ℤ ↦ |processAutocov X P τ|))
    (hK : Summable (fun q : ℤ × ℤ × ℤ ↦ |fourthCumulant X P q.1 q.2.1 q.2.2|))
    {K : ℕ} (Ω_grid : Finset ℝ) (w : ℝ → ℝ) {B : Fin K → ℝ → ℝ}
    (hB_int : ∀ k : Fin K, IntervalIntegrable (B k) volume (-Real.pi / Δ) (Real.pi / Δ))
    {a : Fin K → ℝ}
    (hf : ∀ ω ∈ Set.Icc (-Real.pi / Δ) (Real.pi / Δ),
      spectralDensity Δ (processAutocov X P) ω = basisSpectralExpansion B a ω)
    (hdet : IsUnit (wlsGramMatrix Ω_grid w (fun j ω ↦ biasedBasisFFT Δ L h (B j) ω)).det)
    (k : Fin K) :
    IsBigOInProb P atTop
      (fun (M : ℕ) ω' ↦ wlsEstimator Ω_grid w
        (fun ω ↦ welchEstimator Δ M L S h (fun t ↦ X t ω') ω)
        (fun j ω ↦ biasedBasisFFT Δ L h (B j) ω) k - a k)
      (fun M : ℕ ↦ (M : ℝ) ^ (-(1 / 2 : ℝ))) := by
  let B_check : Fin K → ℝ → ℝ := fun j ω ↦ biasedBasisFFT Δ L h (B j) ω
  have hmean : ∑ ω ∈ Ω_grid, wlsSolverWeights Ω_grid w B_check k ω *
      ∫ u, taperedPeriodogram Δ L h (fun t ↦ X t u) ω ∂P = a k := by
    have hu := wlsEstimator_welchEstimator_unbiased hX hΔ one_pos S hh hγ hB_int hf Ω_grid w
      hdet k
    change (∫ ω', wlsEstimator Ω_grid w (fun ω ↦ welchEstimator Δ 1 L S h (fun t ↦ X t ω') ω)
      B_check k ∂P) = a k at hu
    simp_rw [wlsEstimator_eq_sum_wlsSolverWeights] at hu
    rw [integral_finsetSum Ω_grid fun ω _ ↦
      ((hX.memLp_two_welchEstimator hΔ.le 1 L S h ω).integrable one_le_two).const_mul _] at hu
    simpa only [integral_const_mul, welchEstimator_one] using hu
  simpa only [wlsEstimator_eq_sum_wlsSolverWeights, hmean] using
    linearEstimator_welchEstimator_isBigOInProb hX hΔ.le L hS hh hγ hK Ω_grid
      (wlsSolverWeights Ω_grid w B_check) k

private lemma spectralWindow_periodic_dw {Δ : ℝ} (hΔ : Δ ≠ 0) (n : ℕ) (h : ℕ → ℝ) :
    Function.Periodic (spectralWindow Δ n h) (2 * Real.pi / Δ) := fun ω ↦ by
  simp only [spectralWindow_eq_sum_taperAutocorrLag]; congr 3
  exact Finset.sum_congr rfl fun τ _ ↦ by
    rw [show (ω + 2 * Real.pi / Δ) * (τ : ℝ) * Δ =
      ω * (τ : ℝ) * Δ + (τ : ℕ) * (2 * Real.pi) by field_simp [hΔ], Real.cos_add_nat_mul_two_pi]

private lemma continuous_spectralWindow_dw (Δ : ℝ) (n : ℕ) (h : ℕ → ℝ) :
    Continuous (spectralWindow Δ n h) := by
  rw [spectralWindow_def]; fun_prop

private lemma basisAutocorr_normalizedSymrect {Δ : ℝ} {K : ℕ} (part : FreqPartition Δ K)
    (j : Fin K) (τ : ℤ) :
    basisAutocorr Δ (normalizedSymrect part j) τ =
      (part.width j)⁻¹ * basisAutocorr Δ (fun ω ↦ symrect ω (part.center j) (part.width j)) τ := by
  simp only [basisAutocorr_apply, normalizedSymrect_apply]
  rw [show (fun ω : ℝ ↦ (part.width j)⁻¹ * symrect ω (part.center j) (part.width j) *
      Real.cos (ω * (τ : ℝ) * Δ)) = fun ω : ℝ ↦ (part.width j)⁻¹ *
      (symrect ω (part.center j) (part.width j) * Real.cos (ω * (τ : ℝ) * Δ)) from
    funext fun _ ↦ mul_assoc _ _ _, intervalIntegral.integral_const_mul]; ring

/-- **Lipschitz Riemann-basis bias bound for Welch's estimator**: when the true spectral density
$f$ is $M_1$-Lipschitz on $[0, \pi / \Delta]$, replacing $f$ by its `normalizedSymrect` midpoint
Riemann approximation shifts $\mathbb{E}[\bar{I}_L(\omega; h)]$ at every $\omega \in \mathbb{R}$
by at most $M_1 \delta_{\max} / 2$. -/
theorem abs_integral_welchEstimator_sub_normalizedSymrect_biasedBasisFFT_le
    {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : IsFourthOrderStationary X P) {Δ : ℝ} (hΔ : 0 < Δ) {M L : ℕ} (hM : 0 < M) (S : ℕ)
    {h : ℕ → ℝ} (hh : IsUnitTaper L h)
    (hγ : Summable (fun τ : ℤ ↦ |processAutocov X P τ|)) {K : ℕ} (hK : 0 < K)
    (part : FreqPartition Δ K) {M₁ : ℝ} (hM₁ : 0 ≤ M₁)
    (hlip : ∀ x ∈ Set.Icc 0 (Real.pi / Δ), ∀ y ∈ Set.Icc 0 (Real.pi / Δ),
      |spectralDensity Δ (processAutocov X P) x - spectralDensity Δ (processAutocov X P) y| ≤
        M₁ * |x - y|)
    (ω : ℝ) :
    |(∫ ω', welchEstimator Δ M L S h (fun t ↦ X t ω') ω ∂P) -
        ∑ j : Fin K, (part.width j * spectralDensity Δ (processAutocov X P) (part.center j)) *
          biasedBasisFFT Δ L h (normalizedSymrect part j) ω| ≤
      M₁ * part.partitionMesh / 2 := by
  let f : ℝ → ℝ := spectralDensity Δ (processAutocov X P)
  let W : ℝ → ℝ := fun v ↦ spectralWindow Δ L h (ω - v)
  have hW_per := spectralWindow_periodic_dw hΔ.ne' L h
  have hW_cont : Continuous W := (continuous_spectralWindow_dw Δ L h).comp
    (continuous_const.sub continuous_id)
  have hf_cont : Continuous f := continuous_spectralDensity Δ hγ
  have hle : -Real.pi / Δ ≤ Real.pi / Δ := by rw [neg_div]; linarith [div_pos Real.pi_pos hΔ]
  have h_lhs : (∫ ω', welchEstimator Δ M L S h (fun t ↦ X t ω') ω ∂P) =
      ∫ v in (-Real.pi / Δ)..(Real.pi / Δ), f v * W v := by
    let g : ℝ → ℝ := fun v ↦ f v * spectralWindow Δ L h (ω - v)
    have hg_per : Function.Periodic g (2 * Real.pi / Δ) := fun v ↦ by
      dsimp only [g, f]
      have h1 := hW_per (ω - (v + 2 * Real.pi / Δ))
      rw [show ω - (v + 2 * Real.pi / Δ) + 2 * Real.pi / Δ = ω - v by ring] at h1
      rw [spectralDensity_periodic hΔ.ne', h1]
    rw [integral_welchEstimator_eq_conv_spectralWindow hX hΔ hM S hh hγ ω,
      show (fun u : ℝ ↦ f (ω - u) * spectralWindow Δ L h u) = fun u : ℝ ↦ g (ω - u) from
        funext fun u ↦ by dsimp only [g]; rw [sub_sub_cancel],
      intervalIntegral.integral_comp_sub_left g ω,
      show ω - (-Real.pi / Δ) = (ω - Real.pi / Δ) + 2 * Real.pi / Δ by ring,
      hg_per.intervalIntegral_add_eq (ω - Real.pi / Δ) (-Real.pi / Δ),
      show -Real.pi / Δ + 2 * Real.pi / Δ = Real.pi / Δ by ring]
  have h_term_int (j : Fin K) : IntervalIntegrable
      (fun v : ℝ ↦ (part.width j * f (part.center j)) * (normalizedSymrect part j v * W v))
      volume (-Real.pi / Δ) (Real.pi / Δ) :=
    ((intervalIntegrable_normalizedSymrect part j).mul_continuousOn
      hW_cont.continuousOn).const_mul _
  have h_sum_prod (v : ℝ) :
      (∑ j : Fin K, (part.width j * f (part.center j)) * (normalizedSymrect part j v * W v)) =
        midpointRiemannApprox part f v * W v := by
    rw [midpointRiemannApprox_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [normalizedSymrect_apply]
    have hwn := (part.width_pos j).ne'
    calc (part.width j * f (part.center j)) *
          ((part.width j)⁻¹ * symrect v (part.center j) (part.width j) * W v)
        = (part.width j * (part.width j)⁻¹) *
            (f (part.center j) * symrect v (part.center j) (part.width j) * W v) := by ring
      _ = f (part.center j) * symrect v (part.center j) (part.width j) * W v := by
          rw [mul_inv_cancel₀ hwn, one_mul]
  have h_rhs :
      (∑ j : Fin K, (part.width j * f (part.center j)) *
          biasedBasisFFT Δ L h (normalizedSymrect part j) ω) =
        ∫ v in (-Real.pi / Δ)..(Real.pi / Δ), midpointRiemannApprox part f v * W v := by
    have h_basis (j : Fin K) : biasedBasisFFT Δ L h (normalizedSymrect part j) ω =
        ∫ v in (-Real.pi / Δ)..(Real.pi / Δ), normalizedSymrect part j v * W v :=
      biasedBasisFFT_eq_integral_mul_spectralWindow hΔ hh
        (fun v ↦ by simp only [normalizedSymrect_apply, symrect_neg])
        (intervalIntegrable_normalizedSymrect part j) ω
    simp_rw [h_basis, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_finsetSum fun j _ ↦ h_term_int j]
    exact intervalIntegral.integral_congr fun v _ ↦ h_sum_prod v
  have hint_fW : IntervalIntegrable (fun v ↦ f v * W v) volume (-Real.pi / Δ) (Real.pi / Δ) :=
    (hf_cont.mul hW_cont).intervalIntegrable _ _
  have hint_apW : IntervalIntegrable (fun v ↦ midpointRiemannApprox part f v * W v)
      volume (-Real.pi / Δ) (Real.pi / Δ) := by
    have heq : (fun v : ℝ ↦ midpointRiemannApprox part f v * W v) =
        ∑ j : Fin K, fun v : ℝ ↦
          (part.width j * f (part.center j)) * (normalizedSymrect part j v * W v) := by
      ext v; simp only [Finset.sum_apply]; exact (h_sum_prod v).symm
    rw [heq]; exact IntervalIntegrable.sum Finset.univ fun j _ ↦ h_term_int j
  have hW_int : (∫ v in (-Real.pi / Δ)..(Real.pi / Δ), W v) = 1 := by
    dsimp only [W]
    rw [intervalIntegral.integral_comp_sub_left (spectralWindow Δ L h) ω,
      show ω - (-Real.pi / Δ) = (ω - Real.pi / Δ) + 2 * Real.pi / Δ by ring,
      hW_per.intervalIntegral_add_eq (ω - Real.pi / Δ) (-Real.pi / Δ),
      show -Real.pi / Δ + 2 * Real.pi / Δ = Real.pi / Δ by ring,
      integral_spectralWindow_of_isUnitTaper hΔ hh]
  have h_ae : ∀ᵐ v : ℝ ∂volume, v ≠ Real.pi / Δ := by
    rw [ae_iff]; simp only [Classical.not_not, Set.ofPred_eq_eq_singleton, measure_singleton]
  have hint_sub : IntegrableOn (fun v ↦ |(f v - midpointRiemannApprox part f v) * W v|)
      (Set.Ioc (-Real.pi / Δ) (Real.pi / Δ)) volume :=
    (hint_fW.sub hint_apW).abs.1.congr_fun
      (fun v _ ↦ congrArg abs (by dsimp only [f, W]; ring)) measurableSet_Ioc
  have h_mono : (∫ v in (-Real.pi / Δ)..(Real.pi / Δ),
        |(f v - midpointRiemannApprox part f v) * W v|) ≤
      ∫ v in (-Real.pi / Δ)..(Real.pi / Δ), (M₁ * part.partitionMesh / 2) * W v := by
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
    refine MeasureTheory.setIntegral_mono_ae_restrict hint_sub
      ((intervalIntegrable_const (c := M₁ * part.partitionMesh / 2)).mul_continuousOn
        hW_cont.continuousOn).1 ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [h_ae] with v hne hmem
    have hlip_v := abs_sub_midpointRiemannApprox_le_of_lipschitz hΔ hM₁ hK part
      (fun u ↦ spectralDensity_neg Δ (processAutocov X P) u) hlip
      ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩
    rw [abs_sub_comm] at hlip_v
    have hWn : 0 ≤ W v := spectralWindow_nonneg hΔ.le L h (ω - v)
    rw [abs_mul, abs_of_nonneg hWn]
    exact mul_le_mul_of_nonneg_right hlip_v hWn
  rw [h_lhs, h_rhs, ← intervalIntegral.integral_sub hint_fW hint_apW,
    show (fun v : ℝ ↦ f v * W v - midpointRiemannApprox part f v * W v) =
      fun v : ℝ ↦ (f v - midpointRiemannApprox part f v) * W v from funext fun _ ↦ by ring]
  calc |∫ v in (-Real.pi / Δ)..(Real.pi / Δ), (f v - midpointRiemannApprox part f v) * W v|
      ≤ ∫ v in (-Real.pi / Δ)..(Real.pi / Δ), |(f v - midpointRiemannApprox part f v) * W v| :=
        intervalIntegral.abs_integral_le_integral_abs hle
    _ ≤ ∫ v in (-Real.pi / Δ)..(Real.pi / Δ), (M₁ * part.partitionMesh / 2) * W v := h_mono
    _ = M₁ * part.partitionMesh / 2 := by
        rw [intervalIntegral.integral_const_mul, hW_int, mul_one]

/-- **Remark 2 finite-sample Riemann bias bound for `debiasedWelchPointEstimate`** on any
frequency partition: for a fourth-order stationary process with absolutely summable autocovariance
whose spectral density $f$ is $M_1$-Lipschitz on $[0, \pi / \Delta]$,
$|\mathbb{E}[\hat{I}(\omega_k^{\mathrm{c}})] - f(\omega_k^{\mathrm{c}})| \le
\bigl(\sum_{\omega \in \Omega_{\mathrm{grid}}} |c_k(\omega)| / \delta_k\bigr)
(M_1 \delta_{\max} / 2)$. -/
theorem debiasedWelchPointEstimate_wlsEstimator_bias_le {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P] (hX : IsFourthOrderStationary X P)
    {Δ : ℝ} (hΔ : 0 < Δ) {M L : ℕ} (hM : 0 < M) (S : ℕ) {h : ℕ → ℝ} (hh : IsUnitTaper L h)
    (hγ : Summable (fun τ : ℤ ↦ |processAutocov X P τ|)) {K : ℕ} (part : FreqPartition Δ K)
    {M₁ : ℝ} (hM₁ : 0 ≤ M₁)
    (hlip : ∀ x ∈ Set.Icc 0 (Real.pi / Δ), ∀ y ∈ Set.Icc 0 (Real.pi / Δ),
      |spectralDensity Δ (processAutocov X P) x - spectralDensity Δ (processAutocov X P) y| ≤
        M₁ * |x - y|)
    (Ω_grid : Finset ℝ) (w : ℝ → ℝ)
    (hdet : IsUnit (wlsGramMatrix Ω_grid w
      (fun j ω ↦ biasedBasisFFT Δ L h (normalizedSymrect part j) ω)).det) (k : Fin K) :
    |(∫ ω', debiasedWelchPointEstimate
        (wlsEstimator Ω_grid w (fun ω ↦ welchEstimator Δ M L S h (fun t ↦ X t ω') ω)
          (fun j ω ↦ biasedBasisFFT Δ L h (normalizedSymrect part j) ω))
        part.width k ∂P) -
      spectralDensity Δ (processAutocov X P) (part.center k)| ≤
      (∑ ω ∈ Ω_grid, |wlsSolverWeights Ω_grid w
          (fun j ω ↦ biasedBasisFFT Δ L h (normalizedSymrect part j) ω) k ω| /
        part.width k) * (M₁ * part.partitionMesh / 2) := by
  let B_check : Fin K → ℝ → ℝ := fun j ω ↦ biasedBasisFFT Δ L h (normalizedSymrect part j) ω
  let f : ℝ → ℝ := spectralDensity Δ (processAutocov X P)
  let a_true : Fin K → ℝ := fun j ↦ part.width j * f (part.center j)
  have hw_pos := part.width_pos k
  have h_lhs :
      (∫ ω', debiasedWelchPointEstimate
          (wlsEstimator Ω_grid w (fun ω ↦ welchEstimator Δ M L S h (fun t ↦ X t ω') ω) B_check)
          part.width k ∂P) =
        ∑ ω ∈ Ω_grid, (wlsSolverWeights Ω_grid w B_check k ω / part.width k) *
          ∫ ω', welchEstimator Δ M L S h (fun t ↦ X t ω') ω ∂P := by
    simp_rw [debiasedWelchPointEstimate_apply, wlsEstimator_eq_sum_wlsSolverWeights, Finset.sum_div,
      div_mul_eq_mul_div]
    rw [integral_finsetSum Ω_grid fun ω _ ↦ by
      simpa only [mul_div_right_comm] using
        ((hX.memLp_two_welchEstimator hΔ.le M L S h ω).integrable one_le_two).const_mul _]
    exact Finset.sum_congr rfl fun ω _ ↦ by
      simp_rw [mul_div_right_comm]; exact integral_const_mul _ _
  have h_rhs :
      spectralDensity Δ (processAutocov X P) (part.center k) =
        ∑ ω ∈ Ω_grid, (wlsSolverWeights Ω_grid w B_check k ω / part.width k) *
          ∑ j : Fin K, a_true j * B_check j ω := by
    have hsum :
        (∑ ω ∈ Ω_grid, (wlsSolverWeights Ω_grid w B_check k ω / part.width k) *
            ∑ j : Fin K, a_true j * B_check j ω) =
          (part.width k)⁻¹ * ∑ j : Fin K, a_true j *
            ∑ ω ∈ Ω_grid, wlsSolverWeights Ω_grid w B_check k ω * B_check j ω := by
      simp_rw [div_eq_inv_mul, mul_assoc, ← Finset.mul_sum]
      congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun ω _ ↦ by ring
    rw [hsum]
    simp_rw [wlsSolverWeights_biorthogonal Ω_grid w B_check hdet _ k, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    dsimp only [a_true, f]; rw [inv_mul_cancel_left₀ hw_pos.ne']
  rw [h_lhs, h_rhs, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun ω _ ↦ ?_).trans_eq
    (Finset.sum_mul _ _ _).symm)
  rw [← mul_sub, abs_mul, abs_div, abs_of_pos hw_pos]
  exact mul_le_mul_of_nonneg_left
    (abs_integral_welchEstimator_sub_normalizedSymrect_biasedBasisFFT_le hX hΔ hM S hh hγ
      (Fin.pos k) part hM₁ hlip ω) (div_nonneg (abs_nonneg _) hw_pos.le)

/-- **Exact Remark 2 unbiasedness of `debiasedWelchPointEstimate` for constant spectra**: when
$f$ is constant on $[0, \pi / \Delta]$ (e.g. white noise), $\mathbb{E}[\hat{I}(\omega_k)] =
f(\omega_k^{\mathrm{c}})$. -/
theorem debiasedWelchPointEstimate_wlsEstimator_unbiased_of_const_spectralDensity
    {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : IsFourthOrderStationary X P) {Δ : ℝ} (hΔ : 0 < Δ) {M L : ℕ} (hM : 0 < M) (S : ℕ)
    {h : ℕ → ℝ} (hh : IsUnitTaper L h)
    (hγ : Summable (fun τ : ℤ ↦ |processAutocov X P τ|)) {K : ℕ} (part : FreqPartition Δ K)
    (hconst : ∀ x ∈ Set.Icc 0 (Real.pi / Δ), ∀ y ∈ Set.Icc 0 (Real.pi / Δ),
      spectralDensity Δ (processAutocov X P) x = spectralDensity Δ (processAutocov X P) y)
    (Ω_grid : Finset ℝ) (w : ℝ → ℝ)
    (hdet : IsUnit (wlsGramMatrix Ω_grid w
      (fun j ω ↦ biasedBasisFFT Δ L h (normalizedSymrect part j) ω)).det) (k : Fin K) :
    (∫ ω', debiasedWelchPointEstimate
        (wlsEstimator Ω_grid w (fun ω ↦ welchEstimator Δ M L S h (fun t ↦ X t ω') ω)
          (fun j ω ↦ biasedBasisFFT Δ L h (normalizedSymrect part j) ω))
        part.width k ∂P) =
      spectralDensity Δ (processAutocov X P) (part.center k) := by
  have hb := debiasedWelchPointEstimate_wlsEstimator_bias_le hX hΔ hM S hh hγ part le_rfl
    (fun x hx y hy ↦ by rw [hconst x hx y hy, sub_self, abs_zero, zero_mul]) Ω_grid w hdet k
  simp only [zero_mul, zero_div, mul_zero] at hb
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hb)

/-- **Remark 2 finite-sample $O(1/M)$ variance bound for `debiasedWelchPointEstimate`**. -/
theorem variance_debiasedWelchPointEstimate_wlsEstimator_le_div_M {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (hX : IsFourthOrderStationary X P)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (L : ℕ) {S : ℕ} (hS : 0 < S) {h : ℕ → ℝ} (hh : IsUnitTaper L h)
    (hγ : Summable (fun τ : ℤ ↦ |processAutocov X P τ|))
    (hK : Summable (fun q : ℤ × ℤ × ℤ ↦ |fourthCumulant X P q.1 q.2.1 q.2.2|)) {K : ℕ}
    (part : FreqPartition Δ K) (Ω_grid : Finset ℝ) (w : ℝ → ℝ) (k : Fin K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 0 < M →
      Var[fun ω' ↦ debiasedWelchPointEstimate
          (wlsEstimator Ω_grid w (fun ω ↦ welchEstimator Δ M L S h (fun t ↦ X t ω') ω)
            (fun j ω ↦ biasedBasisFFT Δ L h (normalizedSymrect part j) ω))
          part.width k; P] ≤ C / (M : ℝ) := by
  rcases variance_wlsEstimator_welchEstimator_le_div_M hX hΔ L hS hh hγ hK Ω_grid w
    (normalizedSymrect part) k with ⟨C, hC_nn, hC⟩
  refine ⟨(part.width k)⁻¹ ^ 2 * C, by positivity, fun M hM ↦ ?_⟩
  simp_rw [debiasedWelchPointEstimate_apply, div_eq_inv_mul, variance_const_mul_welch]
  exact (mul_le_mul_of_nonneg_left (hC M hM) (sq_nonneg _)).trans_eq (by ring)

/-- **Remark 2 $O_p(M^{-1/2})$ concentration of `debiasedWelchPointEstimate`** around its
expectation using `wlsEstimator`, `biasedBasisFFT`, `normalizedSymrect`, and `welchEstimator`. -/
theorem debiasedWelchPointEstimate_wlsEstimator_isBigOInProb {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (hX : IsFourthOrderStationary X P)
    {Δ : ℝ} (hΔ : 0 < Δ) (L : ℕ) {S : ℕ} (hS : 0 < S) {h : ℕ → ℝ} (hh : IsUnitTaper L h)
    (hγ : Summable (fun τ : ℤ ↦ |processAutocov X P τ|))
    (hK : Summable (fun q : ℤ × ℤ × ℤ ↦ |fourthCumulant X P q.1 q.2.1 q.2.2|)) {K : ℕ}
    (part : FreqPartition Δ K) (Ω_grid : Finset ℝ) (w : ℝ → ℝ) (k : Fin K) :
    IsBigOInProb P atTop
      (fun (M : ℕ) ω' ↦ debiasedWelchPointEstimate
          (wlsEstimator Ω_grid w (fun ω ↦ welchEstimator Δ M L S h (fun t ↦ X t ω') ω)
            (fun j ω ↦ biasedBasisFFT Δ L h (normalizedSymrect part j) ω))
          part.width k -
        ∫ u, debiasedWelchPointEstimate
          (wlsEstimator Ω_grid w (fun ω ↦ welchEstimator Δ M L S h (fun t ↦ X t u) ω)
            (fun j ω ↦ biasedBasisFFT Δ L h (normalizedSymrect part j) ω))
          part.width k ∂P)
      (fun M : ℕ ↦ (M : ℝ) ^ (-(1 / 2 : ℝ))) := by
  let B_check : Fin K → ℝ → ℝ := fun j ω ↦ biasedBasisFFT Δ L h (normalizedSymrect part j) ω
  let c : Fin K → ℝ → ℝ := fun j ω ↦ wlsSolverWeights Ω_grid w B_check j ω / part.width j
  have h_eq (M : ℕ) (ω' : Ω) :
      debiasedWelchPointEstimate
          (wlsEstimator Ω_grid w (fun ω ↦ welchEstimator Δ M L S h (fun t ↦ X t ω') ω) B_check)
          part.width k =
        ∑ ω ∈ Ω_grid, c k ω * welchEstimator Δ M L S h (fun t ↦ X t ω') ω := by
    rw [debiasedWelchPointEstimate_apply, wlsEstimator_eq_sum_wlsSolverWeights, Finset.sum_div]
    exact Finset.sum_congr rfl fun ω _ ↦ by dsimp only [c]; ring
  have hmean {M : ℕ} (hM : 0 < M) :
      (∫ u, debiasedWelchPointEstimate
          (wlsEstimator Ω_grid w (fun ω ↦ welchEstimator Δ M L S h (fun t ↦ X t u) ω) B_check)
          part.width k ∂P) =
        ∑ ω ∈ Ω_grid, c k ω * ∫ u, taperedPeriodogram Δ L h (fun t ↦ X t u) ω ∂P := by
    simp_rw [h_eq M]
    rw [integral_finsetSum Ω_grid fun ω _ ↦
      ((hX.memLp_two_welchEstimator hΔ.le M L S h ω).integrable one_le_two).const_mul _]
    exact Finset.sum_congr rfl fun ω _ ↦ by
      rw [integral_const_mul,
        integral_welchEstimator_eq_integral_taperedPeriodogram hX hΔ.le hM L S]
  have hlin := linearEstimator_welchEstimator_isBigOInProb hX hΔ.le L hS hh hγ hK Ω_grid c k
  rw [isBigOInProb_iff] at hlin ⊢; intro ε hε
  rcases hlin ε hε with ⟨C, hC_pos, hev⟩
  refine ⟨C, hC_pos, (hev.and (eventually_gt_atTop 0)).mono fun M ⟨hM_ev, hM_pos⟩ ↦ ?_⟩
  have hset :
      {ω' : Ω | C * |(M : ℝ) ^ (-(1 / 2 : ℝ))| ≤
          |debiasedWelchPointEstimate (wlsEstimator Ω_grid w
              (fun ω ↦ welchEstimator Δ M L S h (fun t ↦ X t ω') ω) B_check) part.width k -
            ∫ u, debiasedWelchPointEstimate (wlsEstimator Ω_grid w
              (fun ω ↦ welchEstimator Δ M L S h (fun t ↦ X t u) ω) B_check) part.width k ∂P|} =
        {ω' : Ω | C * |(M : ℝ) ^ (-(1 / 2 : ℝ))| ≤
          |(∑ ω ∈ Ω_grid, c k ω * welchEstimator Δ M L S h (fun t ↦ X t ω') ω) -
            ∑ ω ∈ Ω_grid, c k ω * ∫ u, taperedPeriodogram Δ L h (fun t ↦ X t u) ω ∂P|} := by
    ext ω'; simp only [Set.mem_ofPred_eq, h_eq M ω', hmean hM_pos]
  rw [hset]; exact hM_ev

/-- **Combined Remark 2 error decomposition** around $f(\omega_k^{\mathrm{c}})$ for an
$M_1$-Lipschitz spectral density: the total estimation error splits into expectation-centered
fluctuation plus the $O(\delta_{\max})$ midpoint Riemann bias bound. -/
theorem abs_debiasedWelchPointEstimate_wlsEstimator_sub_spectralDensity_le {Ω : Type*}
    [MeasurableSpace Ω] {X : ℤ → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : IsFourthOrderStationary X P) {Δ : ℝ} (hΔ : 0 < Δ) {M L : ℕ} (hM : 0 < M) (S : ℕ)
    {h : ℕ → ℝ} (hh : IsUnitTaper L h)
    (hγ : Summable (fun τ : ℤ ↦ |processAutocov X P τ|)) {K : ℕ} (part : FreqPartition Δ K)
    {M₁ : ℝ} (hM₁ : 0 ≤ M₁)
    (hlip : ∀ x ∈ Set.Icc 0 (Real.pi / Δ), ∀ y ∈ Set.Icc 0 (Real.pi / Δ),
      |spectralDensity Δ (processAutocov X P) x - spectralDensity Δ (processAutocov X P) y| ≤
        M₁ * |x - y|)
    (Ω_grid : Finset ℝ) (w : ℝ → ℝ)
    (hdet : IsUnit (wlsGramMatrix Ω_grid w
      (fun j ω ↦ biasedBasisFFT Δ L h (normalizedSymrect part j) ω)).det)
    (k : Fin K) (ω' : Ω) :
    |debiasedWelchPointEstimate
          (wlsEstimator Ω_grid w (fun ω ↦ welchEstimator Δ M L S h (fun t ↦ X t ω') ω)
            (fun j ω ↦ biasedBasisFFT Δ L h (normalizedSymrect part j) ω))
          part.width k -
        spectralDensity Δ (processAutocov X P) (part.center k)| ≤
      |debiasedWelchPointEstimate
          (wlsEstimator Ω_grid w (fun ω ↦ welchEstimator Δ M L S h (fun t ↦ X t ω') ω)
            (fun j ω ↦ biasedBasisFFT Δ L h (normalizedSymrect part j) ω))
          part.width k -
        ∫ u, debiasedWelchPointEstimate
          (wlsEstimator Ω_grid w (fun ω ↦ welchEstimator Δ M L S h (fun t ↦ X t u) ω)
            (fun j ω ↦ biasedBasisFFT Δ L h (normalizedSymrect part j) ω))
          part.width k ∂P| +
        (∑ ω ∈ Ω_grid, |wlsSolverWeights Ω_grid w
            (fun j ω ↦ biasedBasisFFT Δ L h (normalizedSymrect part j) ω) k ω| /
          part.width k) * (M₁ * part.partitionMesh / 2) :=
  (abs_sub_le _
    (∫ u, debiasedWelchPointEstimate
      (wlsEstimator Ω_grid w (fun ω ↦ welchEstimator Δ M L S h (fun t ↦ X t u) ω)
        (fun j ω ↦ biasedBasisFFT Δ L h (normalizedSymrect part j) ω))
      part.width k ∂P)
    _).trans
    (add_le_add le_rfl (debiasedWelchPointEstimate_wlsEstimator_bias_le hX hΔ hM S hh hγ part hM₁
      hlip Ω_grid w hdet k))

/-- **$O_p(M^{-1/2})$ convergence of `debiasedWelchPointEstimate` to $f(\omega_k^{\mathrm{c}})$
for constant (white-noise) spectral densities.** -/
theorem debiasedWelchPointEstimate_wlsEstimator_isBigOInProb_of_const_spectralDensity
    {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsFourthOrderStationary X P) {Δ : ℝ} (hΔ : 0 < Δ) (L : ℕ) {S : ℕ} (hS : 0 < S)
    {h : ℕ → ℝ} (hh : IsUnitTaper L h)
    (hγ : Summable (fun τ : ℤ ↦ |processAutocov X P τ|))
    (hK : Summable (fun q : ℤ × ℤ × ℤ ↦ |fourthCumulant X P q.1 q.2.1 q.2.2|)) {K : ℕ}
    (part : FreqPartition Δ K)
    (hconst : ∀ x ∈ Set.Icc 0 (Real.pi / Δ), ∀ y ∈ Set.Icc 0 (Real.pi / Δ),
      spectralDensity Δ (processAutocov X P) x = spectralDensity Δ (processAutocov X P) y)
    (Ω_grid : Finset ℝ) (w : ℝ → ℝ)
    (hdet : IsUnit (wlsGramMatrix Ω_grid w
      (fun j ω ↦ biasedBasisFFT Δ L h (normalizedSymrect part j) ω)).det) (k : Fin K) :
    IsBigOInProb P atTop
      (fun (M : ℕ) ω' ↦ debiasedWelchPointEstimate
          (wlsEstimator Ω_grid w (fun ω ↦ welchEstimator Δ M L S h (fun t ↦ X t ω') ω)
            (fun j ω ↦ biasedBasisFFT Δ L h (normalizedSymrect part j) ω))
          part.width k -
        spectralDensity Δ (processAutocov X P) (part.center k))
      (fun M : ℕ ↦ (M : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have hbig := debiasedWelchPointEstimate_wlsEstimator_isBigOInProb hX hΔ L hS hh hγ hK part
    Ω_grid w k
  rw [isBigOInProb_iff] at hbig ⊢; intro ε hε
  rcases hbig ε hε with ⟨C, hC_pos, hev⟩
  refine ⟨C, hC_pos, (hev.and (eventually_gt_atTop 0)).mono fun M ⟨hM_ev, hM_pos⟩ ↦ ?_⟩
  simpa only [debiasedWelchPointEstimate_wlsEstimator_unbiased_of_const_spectralDensity hX hΔ
    hM_pos S hh hγ part hconst Ω_grid w hdet k] using hM_ev

/-- **Joint non-vacuity witness for Remark 2 rectangular-basis estimation (`K = 2`)** on
non-degenerate `gaussianWhiteNoiseProcess`: verifies $K = 2 > 0$, positive process variance
$\gamma(0) = 1$, invertible $2 \times 2$ WLS Gram matrix ($\det = 64 / \pi^6 \ne 0$) for
`evenFreqPartition` with $L = 2$ `uniformTaper`, constant unit spectral density, exact unbiasedness
$\mathbb{E}[\hat{I}(\omega_k^{\mathrm{c}})] = 1$, $\mathcal{O}(1/M)$ variance, and
$\mathcal{O}_p(M^{-1/2})$ convergence. -/
theorem debiasedWelchPointEstimate_gaussianWhiteNoise_witness :
    let part := evenFreqPartition zero_lt_one (by decide : 0 < 2)
    let B_check : Fin 2 → ℝ → ℝ :=
      fun j ω ↦ biasedBasisFFT 1 2 (uniformTaper 2) (normalizedSymrect part j) ω
    let Ω_grid : Finset ℝ := {0, Real.pi}
    let w : ℝ → ℝ := fun _ ↦ 1
    IsFourthOrderStationary gaussianWhiteNoiseProcess stdGaussianSpatialMeasure ∧
    processAutocov gaussianWhiteNoiseProcess stdGaussianSpatialMeasure 0 = 1 ∧
    IsUnit (wlsGramMatrix Ω_grid w B_check).det ∧
    (∀ k : Fin 2, ∀ M : ℕ, 0 < M →
      (∫ ω', debiasedWelchPointEstimate
          (wlsEstimator Ω_grid w (fun ω ↦ welchEstimator 1 M 2 2 (uniformTaper 2)
            (fun t ↦ gaussianWhiteNoiseProcess t ω') ω) B_check)
          part.width k ∂stdGaussianSpatialMeasure) = 1) ∧
    (∀ k : Fin 2, IsBigOInProb stdGaussianSpatialMeasure atTop
      (fun (M : ℕ) ω' ↦ debiasedWelchPointEstimate
          (wlsEstimator Ω_grid w (fun ω ↦ welchEstimator 1 M 2 2 (uniformTaper 2)
            (fun t ↦ gaussianWhiteNoiseProcess t ω') ω) B_check)
          part.width k - 1)
      (fun M : ℕ ↦ (M : ℝ) ^ (-(1 / 2 : ℝ)))) := by
  intro part B_check Ω_grid w
  have hK2 : (0 : ℕ) < 2 := by decide
  have hX := isFourthOrderStationary_gaussianWhiteNoiseProcess
  have hγ := summable_abs_processAutocov_gaussianWhiteNoiseProcess
  have hK : Summable (fun q : ℤ × ℤ × ℤ ↦
      |fourthCumulant gaussianWhiteNoiseProcess stdGaussianSpatialMeasure q.1 q.2.1 q.2.2|) := by
    simp_rw [fourthCumulant_gaussianWhiteNoiseProcess, abs_zero]; exact summable_zero
  have hf_eq (ω : ℝ) :
      spectralDensity 1 (processAutocov gaussianWhiteNoiseProcess stdGaussianSpatialMeasure) ω =
        1 := by
    simp only [spectralDensity_apply, one_mul, processAutocov_gaussianWhiteNoiseProcess,
      ite_mul, one_mul, zero_mul, tsum_ite_eq, Int.cast_zero, mul_zero, zero_mul, Real.cos_zero]
  have hw_eq (j : Fin 2) : part.width j = Real.pi / 2 := by
    rw [evenFreqPartition_width zero_lt_one hK2 j]; simp
  have hc0 : part.center 0 = Real.pi / 4 := by
    rw [evenFreqPartition_center zero_lt_one hK2 0]; simp; ring
  have hc1 : part.center 1 = 3 * Real.pi / 4 := by
    rw [evenFreqPartition_center zero_lt_one hK2 1]; simp; ring
  have hρ (j : Fin 2) (τ : ℤ) :
      basisAutocorr 1 (normalizedSymrect part j) τ =
        Real.pi⁻¹ * Approximation.normSinc ((τ : ℝ) / 4) * Real.cos (part.center j * (τ : ℝ)) := by
    rw [basisAutocorr_normalizedSymrect,
      basisAutocorr_symrect (part.width_pos j) (part.half_width_le_center j)
        (part.center_add_half_width_le j) τ, hw_eq j]
    have harg : (τ : ℝ) * 1 * (Real.pi / 2) / (2 * Real.pi) = (τ : ℝ) / 4 := by
      field_simp [Real.pi_ne_zero]; ring
    rw [harg, mul_one]; field_simp [Real.pi_ne_zero]
  have hρ0 (j : Fin 2) : basisAutocorr 1 (normalizedSymrect part j) 0 = Real.pi⁻¹ := by
    rw [hρ j 0]; simp [Approximation.normSinc_zero]
  have hsinc_quarter : Approximation.normSinc ((1 : ℤ) / 4) = 2 * Real.sqrt 2 / Real.pi := by
    rw [Int.cast_one, Approximation.normSinc_of_ne_zero (by norm_num),
      show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.sin_pi_div_four]
    field_simp [Real.pi_ne_zero]; ring
  have hρ0_1 : basisAutocorr 1 (normalizedSymrect part 0) 1 = 2 / Real.pi ^ 2 := by
    rw [hρ 0 1, hsinc_quarter, hc0, Int.cast_one, mul_one, Real.cos_pi_div_four]
    calc Real.pi⁻¹ * (2 * Real.sqrt 2 / Real.pi) * (Real.sqrt 2 / 2)
        = (Real.sqrt 2) ^ 2 / Real.pi ^ 2 := by ring
      _ = 2 / Real.pi ^ 2 := by rw [Real.sq_sqrt zero_le_two]
  have hρ1_1 : basisAutocorr 1 (normalizedSymrect part 1) 1 = -(2 / Real.pi ^ 2) := by
    rw [hρ 1 1, hsinc_quarter, hc1, Int.cast_one, mul_one,
      show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
    calc Real.pi⁻¹ * (2 * Real.sqrt 2 / Real.pi) * -(Real.sqrt 2 / 2)
        = -((Real.sqrt 2) ^ 2 / Real.pi ^ 2) := by ring
      _ = -(2 / Real.pi ^ 2) := by rw [Real.sq_sqrt zero_le_two]
  have hB_eval (j : Fin 2) (ω : ℝ) :
      B_check j ω = Real.pi⁻¹ + basisAutocorr 1 (normalizedSymrect part j) 1 * Real.cos ω := by
    dsimp only [B_check]
    rw [biasedBasisFFT_apply, expectedTaperedPeriodogramFFT_apply, one_mul,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [taperAutocorrLag_uniformTaper hK2 (by omega : 0 ≤ 2),
      taperAutocorrLag_uniformTaper hK2 (by omega : 1 ≤ 2), Nat.cast_zero, mul_zero,
      Real.cos_zero, mul_one, Nat.cast_one, hρ0 j]
    norm_num; ring
  let a : ℝ := Real.pi⁻¹ + 2 / Real.pi ^ 2
  let b : ℝ := Real.pi⁻¹ - 2 / Real.pi ^ 2
  have hB00 : B_check 0 0 = a := by rw [hB_eval, hρ0_1, Real.cos_zero]; dsimp [a]; ring
  have hB10 : B_check 1 0 = b := by rw [hB_eval, hρ1_1, Real.cos_zero]; dsimp [b]; ring
  have hB0p : B_check 0 Real.pi = b := by rw [hB_eval, hρ0_1, Real.cos_pi]; dsimp [b]; ring
  have hB1p : B_check 1 Real.pi = a := by rw [hB_eval, hρ1_1, Real.cos_pi]; dsimp [a]; ring
  have hdet_eq : (wlsGramMatrix Ω_grid w B_check).det = 64 / Real.pi ^ 6 := by
    rw [Matrix.det_fin_two]
    simp only [wlsGramMatrix_apply, Ω_grid, w, inv_one, one_mul,
      Finset.sum_pair Real.pi_ne_zero.symm, hB00, hB10, hB0p, hB1p]
    dsimp only [a, b]; field_simp [Real.pi_ne_zero]; ring
  have hdet : IsUnit (wlsGramMatrix Ω_grid w B_check).det := by
    rw [hdet_eq]; exact IsUnit.mk0 _ (by positivity)
  have hh2 := isUnitTaper_uniformTaper hK2
  have hconst : ∀ x ∈ Set.Icc 0 (Real.pi / 1), ∀ y ∈ Set.Icc 0 (Real.pi / 1),
      spectralDensity 1 (processAutocov gaussianWhiteNoiseProcess stdGaussianSpatialMeasure) x =
        spectralDensity 1 (processAutocov gaussianWhiteNoiseProcess stdGaussianSpatialMeasure) y :=
    fun x _ y _ ↦ by simp only [hf_eq]
  refine ⟨hX, by rw [processAutocov_gaussianWhiteNoiseProcess]; simp, hdet, fun k M hM ↦ ?_,
    fun k ↦ ?_⟩
  · simpa only [hf_eq] using
      debiasedWelchPointEstimate_wlsEstimator_unbiased_of_const_spectralDensity hX zero_lt_one hM 2
        hh2 hγ part hconst Ω_grid w hdet k
  · simpa only [hf_eq] using
      debiasedWelchPointEstimate_wlsEstimator_isBigOInProb_of_const_spectralDensity hX zero_lt_one 2
        hK2 hh2 hγ hK part hconst Ω_grid w hdet k

end ModelFittingAndVariance

end Papers.arxiv_2312_13643
