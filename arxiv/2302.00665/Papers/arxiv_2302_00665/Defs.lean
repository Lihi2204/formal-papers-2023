module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yalin Rao, Vivekananda Roy, "Necessary and
   sufficient conditions for posterior propriety for generalized linear mixed models",
   arXiv:2302.00665 (v1), https://arxiv.org/abs/2302.00665v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Geometry.Convex.Cone.Alternative
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Definitions and Analytical Machinery for GLMM Posterior Propriety

This module establishes the foundational definitions, matrix augmentation constructions,
likelihood and marginal normalizing constant functionals, and convex-geometric and integral lemmas
for posterior propriety in generalized linear mixed models (GLMMs) under an improper uniform prior
on fixed effects and gamma, power, or proper variance-component priors.

## Main declarations

* Random effects & block-diagonal covariance: `RandomIdx`, `totalRandomDim`, `randomBlock`,
  `randomBlockNormSq`, `blockDiagPrecision`, `blockDiagCov`, `posDef_blockDiagCov`,
  `inv_blockDiagCov`, `det_blockDiagCov`, and `multivariateGaussianPDFReal_blockDiagCov`.
* Observation partition & augmented design matrices: `idxSetI1`, `idxSetI2`, `idxSetI3`, `cardI3`,
  `augRowEquiv`, `augSourceIdx`, `augSign`, `matDelta`, `matStarDelta`, `matStarBinary`,
  `injective_mulVec_matStarDelta`, `injective_mulVec_fromCols_matStarDelta`,
  `exists_pos_vecMul_matStarDelta_iff_binary`, and `injective_mulVec_iff_rank_eq`.
* GLMM likelihoods, priors & marginal normalizing constants: `IsProperPosterior`, `posOrthant`,
  `gammaPowerPrior`, `binomialPMF`, `binomialCondLik`, `binomialLikelihood`,
  `marginalConstBinomialWithPrior`, `marginalConstBinomial`, `poissonPMF`, `poissonCondLik`,
  `poissonLikelihood`, `marginalConstPoissonWithPrior`, `marginalConstPoisson`,
  `poissonPseudoTrials`, `expFamilyCondLik`, `expFamilyLikelihood`, `marginalConstExpFamily`,
  `marginalConstBinomialWithPrior_pos`, `marginalConstBinomial_pos_of_cdf_mem_Ioo`,
  `marginalConstPoissonWithPrior_pos`, and `marginalConstPoisson_pos`.
* Convex-geometric & integral machinery: `chen_shao_norm_bound`,
  `exists_ne_zero_mulVec_nonpos_of_not_exists_pos`, `lintegral_eq_zero_or_top_of_monotone_ray`,
  `lintegral_rpow_mul_exp_neg_mul_Ioi_eq`, `lintegral_rpow_mul_exp_neg_mul_Ioi_eq_top`,
  `lintegral_student_kernel_lt_top`, and `lintegral_power_prior_box_lt_top`.

## Source correspondence

From `glmmpropriety_final.tex` (arXiv:2302.00665v1):

* Section 2 (, `\eqref{eq:disu}`, `\eqref{eq:dis_poisson}`,
  `\eqref{eq:general_likef}`, `\eqref{eq:tauprior}`): `RandomIdx`, `totalRandomDim`, `randomBlock`,
  `randomBlockNormSq`, `blockDiagPrecision`, `blockDiagCov`, `posOrthant`, `gammaPowerPrior`,
  `binomialPMF`, `poissonPMF`.
* Section 2.1 (, `\eqref{eq:cy}`): `idxSetI1`, `idxSetI2`, `idxSetI3`,
  `cardI3`, `augRowEquiv`, `augSourceIdx`, `augSign`, `matDelta`, `matStarDelta`,
  `binomialCondLik`, `binomialLikelihood`, `marginalConstBinomialWithPrior`,
  `marginalConstBinomial`, `IsProperPosterior`.
* Section 2.1.1: `matStarBinary`, `cardI3_eq_zero_of_binary`,
  `exists_pos_vecMul_matStarDelta_iff_binary`.
* Section 2.2: `poissonCondLik`, `poissonLikelihood`,
  `marginalConstPoissonWithPrior`, `marginalConstPoisson`, `poissonPseudoTrials`.
* Section 2.3: `injective_mulVec_fromCols_matStarDelta`,
  `lintegral_power_prior_box_lt_top`.
* Section 3 (, ,
  `\eqref{eq:general_expo_likef}`, `\eqref{eq:cy_expo}`): `expFamilyCondLik`,
  `expFamilyLikelihood`, `marginalConstExpFamily`, `exists_ne_zero_mulVec_nonpos_of_not_exists_pos`,
  `lintegral_eq_zero_or_top_of_monotone_ray`.
* Section 4 (, `\eqref{eq:L_nointegral}`):
  `multivariateGaussianPDFReal_blockDiagCov`, `marginalConstBinomialWithPrior`,
  `marginalConstPoissonWithPrior`.
* Appendix (`\eqref{eq:cy_binomial}`, `\eqref{eq:binosuff}`, `\eqref{eq:goodre}`):
  `chen_shao_norm_bound`, `lintegral_rpow_mul_exp_neg_mul_Ioi_eq`,
  `lintegral_rpow_mul_exp_neg_mul_Ioi_eq_top`, `lintegral_student_kernel_lt_top`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2302_00665

/-! ### 1. Block-Diagonal Gaussian Random Effects -/

section RandomEffects

/-- Dependent index type $\bigsqcup_{j=1}^r \{1, \dots, q_j\}$ for stacked random effects. -/
abbrev RandomIdx {r : ℕ} (q : Fin r → ℕ) := Σ j : Fin r, Fin (q j)

/-- Total random-effects dimension $q = \sum_{j=1}^r q_j$. -/
def totalRandomDim {r : ℕ} (q : Fin r → ℕ) : ℕ := ∑ j : Fin r, q j
lemma totalRandomDim_def {r : ℕ} (q : Fin r → ℕ) : totalRandomDim q = ∑ j : Fin r, q j := rfl
@[simp, grind =]
lemma totalRandomDim_apply {r : ℕ} (q : Fin r → ℕ) : totalRandomDim q = ∑ j : Fin r, q j := rfl

lemma card_randomIdx {r : ℕ} (q : Fin r → ℕ) : Fintype.card (RandomIdx q) = totalRandomDim q := by
  simp

/-- The $j$-th random-effects block $u_j \in \mathbb{R}^{q_j}$ extracted from $u$. -/
def randomBlock {r : ℕ} {q : Fin r → ℕ} (u : RandomIdx q → ℝ) (j : Fin r) : Fin (q j) → ℝ :=
  fun k ↦ u ⟨j, k⟩
lemma randomBlock_def {r : ℕ} {q : Fin r → ℕ} (u : RandomIdx q → ℝ) (j : Fin r) :
    randomBlock u j = fun k ↦ u ⟨j, k⟩ := rfl
@[simp, grind =]
lemma randomBlock_apply {r : ℕ} {q : Fin r → ℕ} (u : RandomIdx q → ℝ) (j : Fin r)
    (k : Fin (q j)) : randomBlock u j k = u ⟨j, k⟩ := rfl

/-- Squared Euclidean norm $u_j^\top u_j = \sum_{k=1}^{q_j} u_{jk}^2$ of the $j$-th block. -/
def randomBlockNormSq {r : ℕ} {q : Fin r → ℕ} (u : RandomIdx q → ℝ) (j : Fin r) : ℝ :=
  ∑ k : Fin (q j), (u ⟨j, k⟩) ^ 2
lemma randomBlockNormSq_def {r : ℕ} {q : Fin r → ℕ} (u : RandomIdx q → ℝ) (j : Fin r) :
    randomBlockNormSq u j = ∑ k : Fin (q j), (u ⟨j, k⟩) ^ 2 := rfl
@[simp, grind =]
lemma randomBlockNormSq_apply {r : ℕ} {q : Fin r → ℕ} (u : RandomIdx q → ℝ) (j : Fin r) :
    randomBlockNormSq u j = ∑ k : Fin (q j), (u ⟨j, k⟩) ^ 2 := rfl

lemma randomBlockNormSq_nonneg {r : ℕ} {q : Fin r → ℕ} (u : RandomIdx q → ℝ) (j : Fin r) :
    0 ≤ randomBlockNormSq u j :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma sum_randomBlockNormSq {r : ℕ} {q : Fin r → ℕ} (u : RandomIdx q → ℝ) :
    ∑ j : Fin r, randomBlockNormSq u j = ∑ idx : RandomIdx q, u idx ^ 2 := by
  simpa [randomBlockNormSq_def] using (Fintype.sum_sigma fun idx : RandomIdx q ↦ u idx ^ 2).symm

@[fun_prop]
lemma measurable_randomBlock {r : ℕ} {q : Fin r → ℕ} (j : Fin r) :
    Measurable (fun u : RandomIdx q → ℝ ↦ randomBlock u j) :=
  measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (⟨j, k⟩ : RandomIdx q)

@[fun_prop]
lemma measurable_randomBlockNormSq {r : ℕ} {q : Fin r → ℕ} (j : Fin r) :
    Measurable (fun u : RandomIdx q → ℝ ↦ randomBlockNormSq u j) := by
  unfold randomBlockNormSq; fun_prop

/-- Block-diagonal precision matrix $D(\tau) = \bigoplus_{j=1}^r \tau_j I_{q_j}$. -/
def blockDiagPrecision {r : ℕ} (q : Fin r → ℕ) (τ : Fin r → ℝ) :
    Matrix (RandomIdx q) (RandomIdx q) ℝ :=
  Matrix.diagonal (fun idx ↦ τ idx.1)
lemma blockDiagPrecision_def {r : ℕ} (q : Fin r → ℕ) (τ : Fin r → ℝ) :
    blockDiagPrecision q τ = Matrix.diagonal (fun idx ↦ τ idx.1) := rfl
@[simp, grind =]
lemma blockDiagPrecision_apply {r : ℕ} (q : Fin r → ℕ) (τ : Fin r → ℝ)
    (idx₁ idx₂ : RandomIdx q) :
    blockDiagPrecision q τ idx₁ idx₂ = if idx₁ = idx₂ then τ idx₁.1 else 0 := by
  classical
  simp [blockDiagPrecision_def, Matrix.diagonal_apply]

/-- Block-diagonal covariance matrix $D(\tau)^{-1} = \bigoplus_{j=1}^r \tau_j^{-1} I_{q_j}$. -/
def blockDiagCov {r : ℕ} (q : Fin r → ℕ) (τ : Fin r → ℝ) :
    Matrix (RandomIdx q) (RandomIdx q) ℝ :=
  Matrix.diagonal (fun idx ↦ (τ idx.1)⁻¹)
lemma blockDiagCov_def {r : ℕ} (q : Fin r → ℕ) (τ : Fin r → ℝ) :
    blockDiagCov q τ = Matrix.diagonal (fun idx ↦ (τ idx.1)⁻¹) := rfl
@[simp, grind =]
lemma blockDiagCov_apply {r : ℕ} (q : Fin r → ℕ) (τ : Fin r → ℝ)
    (idx₁ idx₂ : RandomIdx q) :
    blockDiagCov q τ idx₁ idx₂ = if idx₁ = idx₂ then (τ idx₁.1)⁻¹ else 0 := by
  classical
  simp [blockDiagCov_def, Matrix.diagonal_apply]

/-- Positive definiteness of $D(\tau)^{-1}$ when $\tau_j > 0$ for all $j$. -/
theorem posDef_blockDiagCov {r : ℕ} (q : Fin r → ℕ) {τ : Fin r → ℝ} (hτ : ∀ j, 0 < τ j) :
    (blockDiagCov q τ).PosDef := by
  classical
  exact Matrix.posDef_diagonal_iff.mpr fun idx ↦ inv_pos.mpr (hτ idx.1)

/-- Matrix inverse identity $(D(\tau)^{-1})^{-1} = D(\tau)$ when $\tau_j \ne 0$ for all $j$. -/
theorem inv_blockDiagCov {r : ℕ} (q : Fin r → ℕ) {τ : Fin r → ℝ} (hτ : ∀ j, τ j ≠ 0) :
    (blockDiagCov q τ)⁻¹ = blockDiagPrecision q τ := by
  classical
  refine Matrix.inv_eq_left_inv ?_
  rw [blockDiagPrecision_def, blockDiagCov_def, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [mul_inv_cancel₀ (hτ i.1)]
  · simp [hij]

/-- Determinant formula $\det(D(\tau)^{-1}) = \prod_{j=1}^r \tau_j^{-q_j}$. -/
theorem det_blockDiagCov {r : ℕ} (q : Fin r → ℕ) (τ : Fin r → ℝ) :
    (blockDiagCov q τ).det = ∏ j : Fin r, (τ j)⁻¹ ^ q j := by
  rw [blockDiagCov_def, Matrix.det_diagonal, Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun j _ ↦ by simp

/-- Closed-form factorization of the centred multivariate normal density with covariance
$D(\tau)^{-1}$ into blockwise precision powers and quadratic forms. -/
theorem multivariateGaussianPDFReal_blockDiagCov {r : ℕ} (q : Fin r → ℕ) {τ : Fin r → ℝ}
    (hτ : ∀ j, 0 < τ j) (u : RandomIdx q → ℝ) :
    TauCeti.Probability.multivariateGaussianPDFReal 0 (blockDiagCov q τ) (WithLp.toLp 2 u) =
      (2 * Real.pi) ^ (-(totalRandomDim q : ℝ) / 2) *
        ∏ j : Fin r, (τ j) ^ ((q j : ℝ) / 2) * Real.exp (-τ j * randomBlockNormSq u j / 2) := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only
  rw [card_randomIdx, det_blockDiagCov, inv_blockDiagCov q (fun j ↦ (hτ j).ne'), sub_zero]
  have hdet :
      (∏ j : Fin r, (τ j)⁻¹ ^ q j) ^ (-(1 : ℝ) / 2) = ∏ j : Fin r, (τ j) ^ ((q j : ℝ) / 2) := by
    have hpos : ∀ j : Fin r, 0 < (τ j)⁻¹ ^ q j := fun j ↦ pow_pos (inv_pos.mpr (hτ j)) _
    rw [Real.rpow_def_of_pos (Finset.prod_pos fun j _ ↦ hpos j),
      Real.log_prod (fun j _ ↦ (hpos j).ne'), Finset.sum_mul, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Real.log_pow, Real.log_inv, Real.rpow_def_of_pos (hτ j)]
    congr 1; ring
  have hquad :
      ⟪WithLp.toLp 2 u, (blockDiagPrecision q τ).toEuclideanLin (WithLp.toLp 2 u)⟫ =
        ∑ j : Fin r, τ j * randomBlockNormSq u j := by
    classical
    rw [PiLp.inner_apply, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [randomBlockNormSq_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hlin :
        ((blockDiagPrecision q τ).toEuclideanLin (WithLp.toLp 2 u)).ofLp ⟨j, k⟩ =
          τ j * u ⟨j, k⟩ := by
      change (blockDiagPrecision q τ *ᵥ u) ⟨j, k⟩ = _
      simp [blockDiagPrecision_def, Matrix.mulVec_diagonal]
    simp only [hlin, RCLike.inner_apply, conj_trivial]; ring
  have hexp :
      Real.exp (-⟪WithLp.toLp 2 u,
          (blockDiagPrecision q τ).toEuclideanLin (WithLp.toLp 2 u)⟫ / 2) =
        ∏ j : Fin r, Real.exp (-τ j * randomBlockNormSq u j / 2) := by
    rw [hquad, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_congr rfl fun j _ ↦ by congr 1; ring
  rw [hdet, hexp, mul_assoc, ← Finset.prod_mul_distrib]

end RandomEffects

/-! ### 2. Index Partition and Augmented Design Matrices -/

section AugmentedMatrices

/-- Index set $I_1 = \{i \in \{1, \dots, n\} : y_i = 0\}$ of zero responses. -/
def idxSetI1 {n : ℕ} (y : Fin n → ℕ) : Finset (Fin n) := Finset.univ.filter (fun i ↦ y i = 0)
lemma idxSetI1_def {n : ℕ} (y : Fin n → ℕ) :
    idxSetI1 y = Finset.univ.filter (fun i ↦ y i = 0) := rfl
@[simp, grind =]
lemma mem_idxSetI1 {n : ℕ} (y : Fin n → ℕ) (i : Fin n) : i ∈ idxSetI1 y ↔ y i = 0 := by
  simp [idxSetI1_def]

/-- Index set $I_2 = \{i \in \{1, \dots, n\} : y_i = m_i\}$ of maximal responses. -/
def idxSetI2 {n : ℕ} (m y : Fin n → ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ y i = m i)
lemma idxSetI2_def {n : ℕ} (m y : Fin n → ℕ) :
    idxSetI2 m y = Finset.univ.filter (fun i ↦ y i = m i) := rfl
@[simp, grind =]
lemma mem_idxSetI2 {n : ℕ} (m y : Fin n → ℕ) (i : Fin n) : i ∈ idxSetI2 m y ↔ y i = m i := by
  simp [idxSetI2_def]

/-- Index set $I_3 = \{i \in \{1, \dots, n\} : 1 \le y_i \le m_i - 1\}$ of interior
responses. -/
def idxSetI3 {n : ℕ} (m y : Fin n → ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ 1 ≤ y i ∧ y i ≤ m i - 1)
lemma idxSetI3_def {n : ℕ} (m y : Fin n → ℕ) :
    idxSetI3 m y = Finset.univ.filter (fun i ↦ 1 ≤ y i ∧ y i ≤ m i - 1) := rfl
@[simp, grind =]
lemma mem_idxSetI3 {n : ℕ} (m y : Fin n → ℕ) (i : Fin n) :
    i ∈ idxSetI3 m y ↔ 1 ≤ y i ∧ y i ≤ m i - 1 := by
  simp [idxSetI3_def]

/-- Cardinality $k = |I_3|$ of the interior response index set. -/
def cardI3 {n : ℕ} (m y : Fin n → ℕ) : ℕ := (idxSetI3 m y).card
lemma cardI3_def {n : ℕ} (m y : Fin n → ℕ) : cardI3 m y = (idxSetI3 m y).card := rfl
lemma cardI3_apply {n : ℕ} (m y : Fin n → ℕ) : cardI3 m y = (idxSetI3 m y).card := rfl

lemma disjoint_idxSetI1_idxSetI2 {n : ℕ} {m y : Fin n → ℕ} (hm : ∀ i, 0 < m i) :
    Disjoint (idxSetI1 y) (idxSetI2 m y) :=
  Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    rw [mem_idxSetI1] at h1; rw [mem_idxSetI2] at h2; have := hm i; omega

lemma disjoint_idxSetI1_idxSetI3 {n : ℕ} (m y : Fin n → ℕ) :
    Disjoint (idxSetI1 y) (idxSetI3 m y) :=
  Finset.disjoint_left.mpr fun i h1 h3 ↦ by
    rw [mem_idxSetI1] at h1; rw [mem_idxSetI3] at h3; omega

lemma disjoint_idxSetI2_idxSetI3 {n : ℕ} (m y : Fin n → ℕ) :
    Disjoint (idxSetI2 m y) (idxSetI3 m y) :=
  Finset.disjoint_left.mpr fun i h2 h3 ↦ by
    rw [mem_idxSetI2] at h2; rw [mem_idxSetI3] at h3; omega

lemma idxSetI1_union_I2_union_I3 {n : ℕ} {m y : Fin n → ℕ}
    (hm : ∀ i, 0 < m i) (hy : ∀ i, y i ≤ m i) :
    idxSetI1 y ∪ idxSetI2 m y ∪ idxSetI3 m y = Finset.univ := by
  ext i
  simp only [Finset.mem_union, mem_idxSetI1, mem_idxSetI2, mem_idxSetI3, Finset.mem_univ, iff_true]
  have hmi := hm i; have hyi := hy i; omega

lemma idxSetI3_eq_empty_of_binary {n : ℕ} {m y : Fin n → ℕ} (hm : ∀ i, m i = 1) :
    idxSetI3 m y = ∅ := by
  ext i; simp only [mem_idxSetI3, Finset.notMem_empty, iff_false]; have hmi := hm i; omega

@[simp, grind =]
lemma cardI3_eq_zero_of_binary {n : ℕ} {m y : Fin n → ℕ} (hm : ∀ i, m i = 1) :
    cardI3 m y = 0 := by rw [cardI3_def, idxSetI3_eq_empty_of_binary hm, Finset.card_empty]

/-- Order isomorphism enumerating the interior response indices $I_3$ by `Fin (cardI3 m y)`. -/
def augRowEquiv {n : ℕ} (m y : Fin n → ℕ) :
    Fin (cardI3 m y) ≃o {i : Fin n // i ∈ idxSetI3 m y} :=
  (idxSetI3 m y).orderIsoOfFin rfl
lemma augRowEquiv_def {n : ℕ} (m y : Fin n → ℕ) :
    augRowEquiv m y = (idxSetI3 m y).orderIsoOfFin rfl := rfl
lemma augRowEquiv_mem {n : ℕ} (m y : Fin n → ℕ) (j : Fin (cardI3 m y)) :
    (augRowEquiv m y j).1 ∈ idxSetI3 m y := (augRowEquiv m y j).2

/-- Map from augmented row indices $\ell \in \{1, \dots, n + k\}$ to original observation
indices $i \in \{1, \dots, n\}$, repeating the rows in $I_3$. -/
def augSourceIdx {n : ℕ} (m y : Fin n → ℕ) (ℓ : Fin (n + cardI3 m y)) : Fin n :=
  Fin.addCases id (fun j ↦ (augRowEquiv m y j).1) ℓ
lemma augSourceIdx_def {n : ℕ} (m y : Fin n → ℕ) (ℓ : Fin (n + cardI3 m y)) :
    augSourceIdx m y ℓ = Fin.addCases id (fun j ↦ (augRowEquiv m y j).1) ℓ := rfl
@[simp, grind =]
lemma augSourceIdx_castAdd {n : ℕ} (m y : Fin n → ℕ) (i : Fin n) :
    augSourceIdx m y (Fin.castAdd (cardI3 m y) i) = i := by
  rw [augSourceIdx_def, Fin.addCases_left]; rfl
@[simp, grind =]
lemma augSourceIdx_natAdd {n : ℕ} (m y : Fin n → ℕ) (j : Fin (cardI3 m y)) :
    augSourceIdx m y (Fin.natAdd n j) = (augRowEquiv m y j).1 := by
  rw [augSourceIdx_def, Fin.addCases_right]

/-- Sign multiplier $t_\ell \in \{-1, 1\}$ on the augmented rows: $1$ on $I_1 \cup I_3$,
$-1$ on $I_2$, and $-1$ on the $k$ duplicated rows. -/
def augSign {n : ℕ} (m y : Fin n → ℕ) (ℓ : Fin (n + cardI3 m y)) : ℝ :=
  Fin.addCases (fun i ↦ if y i = m i then -1 else 1) (fun _ ↦ -1) ℓ
lemma augSign_def {n : ℕ} (m y : Fin n → ℕ) (ℓ : Fin (n + cardI3 m y)) :
    augSign m y ℓ = Fin.addCases (fun i ↦ if y i = m i then -1 else 1) (fun _ ↦ -1) ℓ := rfl
@[simp, grind =]
lemma augSign_castAdd {n : ℕ} (m y : Fin n → ℕ) (i : Fin n) :
    augSign m y (Fin.castAdd (cardI3 m y) i) = if y i = m i then -1 else 1 := by
  rw [augSign_def, Fin.addCases_left]
@[simp, grind =]
lemma augSign_natAdd {n : ℕ} (m y : Fin n → ℕ) (j : Fin (cardI3 m y)) :
    augSign m y (Fin.natAdd n j) = -1 := by
  rw [augSign_def, Fin.addCases_right]

@[simp, grind =]
lemma augSign_sq {n : ℕ} (m y : Fin n → ℕ) (ℓ : Fin (n + cardI3 m y)) :
    augSign m y ℓ ^ 2 = 1 := by
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) ℓ
  · rw [augSign_castAdd]; split_ifs <;> norm_num
  · rw [augSign_natAdd]; norm_num

@[simp, grind =]
lemma abs_augSign {n : ℕ} (m y : Fin n → ℕ) (ℓ : Fin (n + cardI3 m y)) :
    |augSign m y ℓ| = 1 := by
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) ℓ
  · rw [augSign_castAdd]; split_ifs <;> norm_num
  · rw [augSign_natAdd]; norm_num

lemma augSign_ne_zero {n : ℕ} (m y : Fin n → ℕ) (ℓ : Fin (n + cardI3 m y)) :
    augSign m y ℓ ≠ 0 := by
  intro h; have := augSign_sq m y ℓ; rw [h] at this; norm_num at this

lemma augSign_castAdd_of_binary {n : ℕ} {m y : Fin n → ℕ} {i : Fin n}
    (hm : m i = 1) (hy : y i ≤ m i) :
    augSign m y (Fin.castAdd (cardI3 m y) i) = 1 - 2 * (y i : ℝ) := by
  rw [augSign_castAdd]
  have hy01 : y i = 0 ∨ y i = 1 := by omega
  rcases hy01 with hy0 | hy1
  · rw [ite_eq_right (by omega), hy0]; norm_num
  · rw [ite_eq_left (by omega), hy1]; norm_num

/-- Row-augmented matrix $M_\Delta = (M^\top : \breve{M}^\top)^\top$ appending the rows of $M$
indexed by $I_3$. -/
def matDelta {n : ℕ} {κ : Type*} (m y : Fin n → ℕ) (M : Matrix (Fin n) κ ℝ) :
    Matrix (Fin (n + cardI3 m y)) κ ℝ :=
  Matrix.of fun ℓ col ↦ M (augSourceIdx m y ℓ) col
lemma matDelta_def {n : ℕ} {κ : Type*} (m y : Fin n → ℕ) (M : Matrix (Fin n) κ ℝ) :
    matDelta m y M = Matrix.of fun ℓ col ↦ M (augSourceIdx m y ℓ) col := rfl
@[simp, grind =]
lemma matDelta_apply {n : ℕ} {κ : Type*} (m y : Fin n → ℕ) (M : Matrix (Fin n) κ ℝ)
    (ℓ : Fin (n + cardI3 m y)) (col : κ) :
    matDelta m y M ℓ col = M (augSourceIdx m y ℓ) col := rfl
lemma matDelta_castAdd {n : ℕ} {κ : Type*} (m y : Fin n → ℕ) (M : Matrix (Fin n) κ ℝ)
    (i : Fin n) (col : κ) : matDelta m y M (Fin.castAdd (cardI3 m y) i) col = M i col := by
  rw [matDelta_apply, augSourceIdx_castAdd]
lemma matDelta_natAdd {n : ℕ} {κ : Type*} (m y : Fin n → ℕ) (M : Matrix (Fin n) κ ℝ)
    (j : Fin (cardI3 m y)) (col : κ) :
    matDelta m y M (Fin.natAdd n j) col = M (augRowEquiv m y j).1 col := by
  rw [matDelta_apply, augSourceIdx_natAdd]

/-- Signed row-augmented matrix $M^*_\Delta$ whose $\ell$-th row is $t_\ell m_{\Delta\ell}^\top$. -/
def matStarDelta {n : ℕ} {κ : Type*} (m y : Fin n → ℕ) (M : Matrix (Fin n) κ ℝ) :
    Matrix (Fin (n + cardI3 m y)) κ ℝ :=
  Matrix.of fun ℓ col ↦ augSign m y ℓ * M (augSourceIdx m y ℓ) col
lemma matStarDelta_def {n : ℕ} {κ : Type*} (m y : Fin n → ℕ) (M : Matrix (Fin n) κ ℝ) :
    matStarDelta m y M = Matrix.of fun ℓ col ↦ augSign m y ℓ * M (augSourceIdx m y ℓ) col := rfl
@[simp, grind =]
lemma matStarDelta_apply {n : ℕ} {κ : Type*} (m y : Fin n → ℕ) (M : Matrix (Fin n) κ ℝ)
    (ℓ : Fin (n + cardI3 m y)) (col : κ) :
    matStarDelta m y M ℓ col = augSign m y ℓ * M (augSourceIdx m y ℓ) col := rfl
lemma matStarDelta_castAdd {n : ℕ} {κ : Type*} (m y : Fin n → ℕ) (M : Matrix (Fin n) κ ℝ)
    (i : Fin n) (col : κ) :
    matStarDelta m y M (Fin.castAdd (cardI3 m y) i) col =
      augSign m y (Fin.castAdd (cardI3 m y) i) * M i col := by
  rw [matStarDelta_apply, augSourceIdx_castAdd]
lemma matStarDelta_natAdd {n : ℕ} {κ : Type*} (m y : Fin n → ℕ) (M : Matrix (Fin n) κ ℝ)
    (j : Fin (cardI3 m y)) (col : κ) :
    matStarDelta m y M (Fin.natAdd n j) col = -M (augRowEquiv m y j).1 col := by
  rw [matStarDelta_apply, augSign_natAdd, augSourceIdx_natAdd, neg_one_mul]

lemma matStarDelta_mulVec_apply {n : ℕ} {κ : Type*} [Fintype κ] (m y : Fin n → ℕ)
    (M : Matrix (Fin n) κ ℝ) (v : κ → ℝ) (ℓ : Fin (n + cardI3 m y)) :
    (matStarDelta m y M *ᵥ v) ℓ = augSign m y ℓ * (M *ᵥ v) (augSourceIdx m y ℓ) := by
  simp only [Matrix.mulVec, dotProduct, matStarDelta_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun col _ ↦ by ring

lemma matStarDelta_fromCols {n : ℕ} {κ₁ κ₂ : Type*} (m y : Fin n → ℕ)
    (X : Matrix (Fin n) κ₁ ℝ) (Z : Matrix (Fin n) κ₂ ℝ) :
    matStarDelta m y (Matrix.fromCols X Z) =
      Matrix.fromCols (matStarDelta m y X) (matStarDelta m y Z) := by
  ext ℓ (col | col) <;> rfl

/-- Binary signed design matrix $M^*$ with $i$-th row $(1 - 2 y_i) m_i^\top$. -/
def matStarBinary {n : ℕ} {κ : Type*} (y : Fin n → ℕ) (M : Matrix (Fin n) κ ℝ) :
    Matrix (Fin n) κ ℝ :=
  Matrix.of fun i col ↦ (1 - 2 * (y i : ℝ)) * M i col
lemma matStarBinary_def {n : ℕ} {κ : Type*} (y : Fin n → ℕ) (M : Matrix (Fin n) κ ℝ) :
    matStarBinary y M = Matrix.of fun i col ↦ (1 - 2 * (y i : ℝ)) * M i col := rfl
@[simp, grind =]
lemma matStarBinary_apply {n : ℕ} {κ : Type*} (y : Fin n → ℕ) (M : Matrix (Fin n) κ ℝ)
    (i : Fin n) (col : κ) :
    matStarBinary y M i col = (1 - 2 * (y i : ℝ)) * M i col := rfl

/-- Full column rank of $M$ implies full column rank of $M^*_\Delta$. -/
theorem injective_mulVec_matStarDelta {n : ℕ} {κ : Type*} [Fintype κ] {m y : Fin n → ℕ}
    {M : Matrix (Fin n) κ ℝ} (hM : Function.Injective M.mulVec) :
    Function.Injective (matStarDelta m y M).mulVec := by
  intro v₁ v₂ hv; apply hM; ext i
  have hi := congrFun hv (Fin.castAdd (cardI3 m y) i)
  rw [matStarDelta_mulVec_apply, matStarDelta_mulVec_apply, augSourceIdx_castAdd] at hi
  exact mul_left_cancel₀ (augSign_ne_zero m y _) hi

/-- Full column rank of $(X, Z)$ implies full column rank of $(X^*_\Delta, Z^*_\Delta)$. -/
theorem injective_mulVec_fromCols_matStarDelta {n : ℕ} {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    {m y : Fin n → ℕ} {X : Matrix (Fin n) κ₁ ℝ} {Z : Matrix (Fin n) κ₂ ℝ}
    (hXZ : Function.Injective (Matrix.fromCols X Z).mulVec) :
    Function.Injective (Matrix.fromCols (matStarDelta m y X) (matStarDelta m y Z)).mulVec := by
  rw [← matStarDelta_fromCols]; exact injective_mulVec_matStarDelta hXZ

/-- For binary responses ($m_i = 1$, $y_i \le 1$), existence of $e > 0$ with
$e^\top M^*_\Delta = 0$ is equivalent to existence of $e > 0$ with $e^\top M^* = 0$. -/
theorem exists_pos_vecMul_matStarDelta_iff_binary {n : ℕ} {κ : Type*}
    {m y : Fin n → ℕ} (hm : ∀ i, m i = 1) (hy : ∀ i, y i ≤ m i)
    (M : Matrix (Fin n) κ ℝ) :
    (∃ e : Fin (n + cardI3 m y) → ℝ, (∀ ℓ, 0 < e ℓ) ∧ e ᵥ* matStarDelta m y M = 0) ↔
      (∃ e : Fin n → ℝ, (∀ i, 0 < e i) ∧ e ᵥ* matStarBinary y M = 0) := by
  have hk : cardI3 m y = 0 := cardI3_eq_zero_of_binary hm
  constructor
  · rintro ⟨e, he_pos, he_null⟩
    refine ⟨fun i ↦ e (Fin.castAdd (cardI3 m y) i), fun i ↦ he_pos _, ?_⟩
    ext col; have hcol := congrFun he_null col
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, Fin.sum_univ_add] at hcol ⊢
    rw [Finset.sum_eq_zero (fun j _ ↦ Fin.elim0 (hk ▸ j)), add_zero] at hcol
    convert hcol using 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [matStarDelta_castAdd, augSign_castAdd_of_binary (hm i) (hy i), matStarBinary_apply]
  · rintro ⟨e, he_pos, he_null⟩
    have hcast : n + cardI3 m y = n := by omega
    refine ⟨fun ℓ ↦ e (ℓ.cast hcast), fun ℓ ↦ he_pos _, ?_⟩
    ext col; have hcol := congrFun he_null col
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, Fin.sum_univ_add] at hcol ⊢
    rw [Finset.sum_eq_zero (fun j _ ↦ Fin.elim0 (hk ▸ j)), add_zero]
    convert hcol using 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (Fin.castAdd (cardI3 m y) i).cast hcast = i := Fin.ext rfl
    rw [hi, matStarDelta_castAdd, augSign_castAdd_of_binary (hm i) (hy i), matStarBinary_apply]

/-- A real $n \times p$ design matrix $X$ has injective multiplication map (`X.mulVec`) if and
only if $\mathrm{rank}(X) = p$. -/
theorem injective_mulVec_iff_rank_eq {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    Function.Injective X.mulVec ↔ X.rank = p := by
  have hrk := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
  rw [Module.finrank_pi ℝ, Fintype.card_fin, ← Matrix.rank] at hrk
  change Function.Injective X.mulVecLin ↔ X.rank = p
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  omega

end AugmentedMatrices

/-! ### 3. GLMM Likelihoods, Priors, and Marginal Normalizing Constants -/

section ModelsAndPriors

/-- Posterior propriety predicate $0 < c(y) < \infty$ for a marginal normalizing constant. -/
def IsProperPosterior (c : ℝ≥0∞) : Prop := 0 < c ∧ c < ⊤
lemma isProperPosterior_def (c : ℝ≥0∞) : IsProperPosterior c ↔ 0 < c ∧ c < ⊤ := Iff.rfl
@[simp, grind =]
lemma isProperPosterior_iff (c : ℝ≥0∞) : IsProperPosterior c ↔ 0 < c ∧ c < ⊤ := Iff.rfl

/-- Positive orthant $\mathbb{R}_+^r = \{\tau \in \mathbb{R}^r : \forall j, \tau_j > 0\}$. -/
def posOrthant (r : ℕ) : Set (Fin r → ℝ) := Set.pi Set.univ (fun _ ↦ Set.Ioi (0 : ℝ))
lemma posOrthant_def (r : ℕ) : posOrthant r = Set.pi Set.univ (fun _ ↦ Set.Ioi (0 : ℝ)) := rfl
@[simp, grind =]
lemma mem_posOrthant {r : ℕ} (τ : Fin r → ℝ) : τ ∈ posOrthant r ↔ ∀ j : Fin r, 0 < τ j := by
  simp [posOrthant_def, Set.mem_pi]

lemma measurableSet_posOrthant (r : ℕ) : MeasurableSet (posOrthant r) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi

lemma volume_posOrthant_pos (r : ℕ) : 0 < volume (posOrthant r) := by
  rw [posOrthant_def, volume_pi, Measure.pi_pi]
  exact CanonicallyOrderedAdd.prod_pos.mpr fun j _ ↦ by simp

/-- Independent gamma / power prior kernel
$\pi(\tau) = \prod_{j=1}^r \tau_j^{a_j - 1} e^{-\tau_j b_j}$ on $\tau \in \mathbb{R}_+^r$. -/
def gammaPowerPrior {r : ℕ} (a b : Fin r → ℝ) (τ : Fin r → ℝ) : ℝ :=
  ∏ j : Fin r, τ j ^ (a j - 1) * Real.exp (-τ j * b j)
lemma gammaPowerPrior_def {r : ℕ} (a b : Fin r → ℝ) (τ : Fin r → ℝ) :
    gammaPowerPrior a b τ = ∏ j : Fin r, τ j ^ (a j - 1) * Real.exp (-τ j * b j) := rfl
@[simp, grind =]
lemma gammaPowerPrior_apply {r : ℕ} (a b : Fin r → ℝ) (τ : Fin r → ℝ) :
    gammaPowerPrior a b τ = ∏ j : Fin r, τ j ^ (a j - 1) * Real.exp (-τ j * b j) := rfl

lemma gammaPowerPrior_nonneg {r : ℕ} (a b : Fin r → ℝ) {τ : Fin r → ℝ} (hτ : ∀ j, 0 ≤ τ j) :
    0 ≤ gammaPowerPrior a b τ :=
  Finset.prod_nonneg fun j _ ↦ mul_nonneg (Real.rpow_nonneg (hτ j) _) (Real.exp_nonneg _)

lemma gammaPowerPrior_pos {r : ℕ} (a b : Fin r → ℝ) {τ : Fin r → ℝ} (hτ : τ ∈ posOrthant r) :
    0 < gammaPowerPrior a b τ := by
  rw [mem_posOrthant] at hτ
  exact Finset.prod_pos fun j _ ↦ mul_pos (Real.rpow_pos_of_pos (hτ j) _) (Real.exp_pos _)

@[fun_prop]
lemma measurable_gammaPowerPrior {r : ℕ} (a b : Fin r → ℝ) : Measurable (gammaPowerPrior a b) := by
  unfold gammaPowerPrior; fun_prop

/-- Binomial probability mass function $\binom{m}{y} p^y (1 - p)^{m - y}$. -/
def binomialPMF (m y : ℕ) (prob : ℝ) : ℝ :=
  (Nat.choose m y : ℝ) * prob ^ y * (1 - prob) ^ (m - y)
lemma binomialPMF_def (m y : ℕ) (prob : ℝ) :
    binomialPMF m y prob = (Nat.choose m y : ℝ) * prob ^ y * (1 - prob) ^ (m - y) := rfl
@[simp, grind =]
lemma binomialPMF_apply (m y : ℕ) (prob : ℝ) :
    binomialPMF m y prob = (Nat.choose m y : ℝ) * prob ^ y * (1 - prob) ^ (m - y) := rfl

lemma binomialPMF_nonneg (m y : ℕ) {prob : ℝ} (h0 : 0 ≤ prob) (h1 : prob ≤ 1) :
    0 ≤ binomialPMF m y prob := by
  unfold binomialPMF; have h1p : 0 ≤ 1 - prob := sub_nonneg.mpr h1; positivity

lemma binomialPMF_pos {m y : ℕ} (hym : y ≤ m) {prob : ℝ} (h0 : 0 < prob) (h1 : prob < 1) :
    0 < binomialPMF m y prob := by
  unfold binomialPMF
  have hc : (0 : ℝ) < Nat.choose m y := Nat.cast_pos.mpr (Nat.choose_pos hym)
  have h1p : 0 < 1 - prob := sub_pos.mpr h1
  positivity

/-- Conditional binomial GLMM likelihood $\prod_{i=1}^n p(y_i \mid \beta, u)$. -/
def binomialCondLik {n p r : ℕ} {q : Fin r → ℕ} (F : ℝ → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    (m y : Fin n → ℕ) (β : Fin p → ℝ) (u : RandomIdx q → ℝ) : ℝ :=
  ∏ i : Fin n, binomialPMF (m i) (y i) (F ((X *ᵥ β) i + (Z *ᵥ u) i))
lemma binomialCondLik_def {n p r : ℕ} {q : Fin r → ℕ} (F : ℝ → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    (m y : Fin n → ℕ) (β : Fin p → ℝ) (u : RandomIdx q → ℝ) :
    binomialCondLik F X Z m y β u =
      ∏ i : Fin n, binomialPMF (m i) (y i) (F ((X *ᵥ β) i + (Z *ᵥ u) i)) := rfl
@[simp, grind =]
lemma binomialCondLik_apply {n p r : ℕ} {q : Fin r → ℕ} (F : ℝ → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    (m y : Fin n → ℕ) (β : Fin p → ℝ) (u : RandomIdx q → ℝ) :
    binomialCondLik F X Z m y β u =
      ∏ i : Fin n, binomialPMF (m i) (y i) (F ((X *ᵥ β) i + (Z *ᵥ u) i)) := rfl

lemma binomialCondLik_nonneg {n p r : ℕ} {q : Fin r → ℕ} {F : ℝ → ℝ}
    (hF : ∀ x, F x ∈ Set.Icc (0 : ℝ) 1) (X : Matrix (Fin n) (Fin p) ℝ)
    (Z : Matrix (Fin n) (RandomIdx q) ℝ) (m y : Fin n → ℕ) (β : Fin p → ℝ)
    (u : RandomIdx q → ℝ) : 0 ≤ binomialCondLik F X Z m y β u :=
  Finset.prod_nonneg fun i _ ↦ binomialPMF_nonneg (m i) (y i) (hF _).1 (hF _).2

lemma binomialCondLik_pos {n p r : ℕ} {q : Fin r → ℕ} {F : ℝ → ℝ}
    (hF : ∀ x, F x ∈ Set.Ioo (0 : ℝ) 1) (X : Matrix (Fin n) (Fin p) ℝ)
    (Z : Matrix (Fin n) (RandomIdx q) ℝ) {m y : Fin n → ℕ} (hy : ∀ i, y i ≤ m i)
    (β : Fin p → ℝ) (u : RandomIdx q → ℝ) : 0 < binomialCondLik F X Z m y β u :=
  Finset.prod_pos fun i _ ↦ binomialPMF_pos (hy i) (hF _).1 (hF _).2

/-- Marginalized binomial GLMM likelihood $L(\beta, \tau \mid y)$. -/
def binomialLikelihood {n p r : ℕ} {q : Fin r → ℕ} (F : ℝ → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    (m y : Fin n → ℕ) (β : Fin p → ℝ) (τ : Fin r → ℝ) : ℝ :=
  ∫ u : RandomIdx q → ℝ,
    binomialCondLik F X Z m y β u *
      multivariateGaussianPDFReal 0 (blockDiagCov q τ) (WithLp.toLp 2 u)
lemma binomialLikelihood_def {n p r : ℕ} {q : Fin r → ℕ} (F : ℝ → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ) (m y : Fin n → ℕ) :
    binomialLikelihood F X Z m y = fun β τ ↦ ∫ u : RandomIdx q → ℝ,
      binomialCondLik F X Z m y β u *
        multivariateGaussianPDFReal 0 (blockDiagCov q τ) (WithLp.toLp 2 u) := rfl
@[simp, grind =]
lemma binomialLikelihood_apply {n p r : ℕ} {q : Fin r → ℕ} (F : ℝ → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    (m y : Fin n → ℕ) (β : Fin p → ℝ) (τ : Fin r → ℝ) :
    binomialLikelihood F X Z m y β τ = ∫ u : RandomIdx q → ℝ,
      binomialCondLik F X Z m y β u *
        multivariateGaussianPDFReal 0 (blockDiagCov q τ) (WithLp.toLp 2 u) := rfl

/-- Marginal normalizing constant $c(y)$ for a binomial GLMM with general prior $\pi(\tau)$. -/
def marginalConstBinomialWithPrior {n p r : ℕ} {q : Fin r → ℕ} (F : ℝ → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    (m y : Fin n → ℕ) (π : (Fin r → ℝ) → ℝ) : ℝ≥0∞ :=
  ∫⁻ τ in posOrthant r, ∫⁻ β : Fin p → ℝ, ∫⁻ u : RandomIdx q → ℝ,
    ENNReal.ofReal (binomialCondLik F X Z m y β u *
      multivariateGaussianPDFReal 0 (blockDiagCov q τ) (WithLp.toLp 2 u) * π τ)
lemma marginalConstBinomialWithPrior_def {n p r : ℕ} {q : Fin r → ℕ} (F : ℝ → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ) (m y : Fin n → ℕ) :
    marginalConstBinomialWithPrior F X Z m y = fun π ↦
      ∫⁻ τ in posOrthant r, ∫⁻ β : Fin p → ℝ, ∫⁻ u : RandomIdx q → ℝ,
        ENNReal.ofReal (binomialCondLik F X Z m y β u *
          multivariateGaussianPDFReal 0 (blockDiagCov q τ) (WithLp.toLp 2 u) * π τ) := rfl
@[simp, grind =]
lemma marginalConstBinomialWithPrior_apply {n p r : ℕ} {q : Fin r → ℕ} (F : ℝ → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    (m y : Fin n → ℕ) (π : (Fin r → ℝ) → ℝ) :
    marginalConstBinomialWithPrior F X Z m y π =
      ∫⁻ τ in posOrthant r, ∫⁻ β : Fin p → ℝ, ∫⁻ u : RandomIdx q → ℝ,
        ENNReal.ofReal (binomialCondLik F X Z m y β u *
          multivariateGaussianPDFReal 0 (blockDiagCov q τ) (WithLp.toLp 2 u) * π τ) := rfl

/-- Marginal normalizing constant $c(y)$ for a binomial GLMM with gamma/power priors. -/
def marginalConstBinomial {n p r : ℕ} {q : Fin r → ℕ} (F : ℝ → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    (m y : Fin n → ℕ) (a b : Fin r → ℝ) : ℝ≥0∞ :=
  marginalConstBinomialWithPrior F X Z m y (gammaPowerPrior a b)
lemma marginalConstBinomial_def {n p r : ℕ} {q : Fin r → ℕ} (F : ℝ → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ) (m y : Fin n → ℕ) :
    marginalConstBinomial F X Z m y = fun a b ↦
      marginalConstBinomialWithPrior F X Z m y (gammaPowerPrior a b) := rfl
@[simp, grind =]
lemma marginalConstBinomial_apply {n p r : ℕ} {q : Fin r → ℕ} (F : ℝ → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    (m y : Fin n → ℕ) (a b : Fin r → ℝ) :
    marginalConstBinomial F X Z m y a b =
      marginalConstBinomialWithPrior F X Z m y (gammaPowerPrior a b) := rfl

/-- Poisson probability mass function $e^{-\lambda} \lambda^y / y!$. -/
def poissonPMF (y : ℕ) (rate : ℝ) : ℝ :=
  Real.exp (-rate) * rate ^ y / (Nat.factorial y : ℝ)
lemma poissonPMF_def (y : ℕ) :
    poissonPMF y = fun rate ↦ Real.exp (-rate) * rate ^ y / (Nat.factorial y : ℝ) := rfl
@[simp, grind =]
lemma poissonPMF_apply (y : ℕ) (rate : ℝ) :
    poissonPMF y rate = Real.exp (-rate) * rate ^ y / (Nat.factorial y : ℝ) := rfl

lemma poissonPMF_nonneg (y : ℕ) {rate : ℝ} (hr : 0 ≤ rate) : 0 ≤ poissonPMF y rate := by
  unfold poissonPMF
  have hf : (0 : ℝ) < Nat.factorial y := Nat.cast_pos.mpr (Nat.factorial_pos y)
  positivity

lemma poissonPMF_pos (y : ℕ) {rate : ℝ} (hr : 0 < rate) : 0 < poissonPMF y rate := by
  unfold poissonPMF
  have hf : (0 : ℝ) < Nat.factorial y := Nat.cast_pos.mpr (Nat.factorial_pos y)
  positivity

/-- Conditional Poisson GLMM likelihood $\prod_{i=1}^n p(y_i \mid \beta, u)$ with log link. -/
def poissonCondLik {n p r : ℕ} {q : Fin r → ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    (y : Fin n → ℕ) (β : Fin p → ℝ) (u : RandomIdx q → ℝ) : ℝ :=
  ∏ i : Fin n, poissonPMF (y i) (Real.exp ((X *ᵥ β) i + (Z *ᵥ u) i))
lemma poissonCondLik_def {n p r : ℕ} {q : Fin r → ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ) (y : Fin n → ℕ) :
    poissonCondLik X Z y = fun β u ↦
      ∏ i : Fin n, poissonPMF (y i) (Real.exp ((X *ᵥ β) i + (Z *ᵥ u) i)) := rfl
@[simp, grind =]
lemma poissonCondLik_apply {n p r : ℕ} {q : Fin r → ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    (y : Fin n → ℕ) (β : Fin p → ℝ) (u : RandomIdx q → ℝ) :
    poissonCondLik X Z y β u =
      ∏ i : Fin n, poissonPMF (y i) (Real.exp ((X *ᵥ β) i + (Z *ᵥ u) i)) := rfl

lemma poissonCondLik_nonneg {n p r : ℕ} {q : Fin r → ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    (y : Fin n → ℕ) (β : Fin p → ℝ) (u : RandomIdx q → ℝ) :
    0 ≤ poissonCondLik X Z y β u :=
  Finset.prod_nonneg fun i _ ↦ poissonPMF_nonneg (y i) (Real.exp_pos _).le

lemma poissonCondLik_pos {n p r : ℕ} {q : Fin r → ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    (y : Fin n → ℕ) (β : Fin p → ℝ) (u : RandomIdx q → ℝ) :
    0 < poissonCondLik X Z y β u :=
  Finset.prod_pos fun i _ ↦ poissonPMF_pos (y i) (Real.exp_pos _)

/-- Marginalized Poisson GLMM likelihood $L(\beta, \tau \mid y)$. -/
def poissonLikelihood {n p r : ℕ} {q : Fin r → ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    (y : Fin n → ℕ) (β : Fin p → ℝ) (τ : Fin r → ℝ) : ℝ :=
  ∫ u : RandomIdx q → ℝ,
    poissonCondLik X Z y β u * multivariateGaussianPDFReal 0 (blockDiagCov q τ) (WithLp.toLp 2 u)
lemma poissonLikelihood_def {n p r : ℕ} {q : Fin r → ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ) (y : Fin n → ℕ) :
    poissonLikelihood X Z y = fun β τ ↦ ∫ u : RandomIdx q → ℝ,
      poissonCondLik X Z y β u *
        multivariateGaussianPDFReal 0 (blockDiagCov q τ) (WithLp.toLp 2 u) := rfl
@[simp, grind =]
lemma poissonLikelihood_apply {n p r : ℕ} {q : Fin r → ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    (y : Fin n → ℕ) (β : Fin p → ℝ) (τ : Fin r → ℝ) :
    poissonLikelihood X Z y β τ = ∫ u : RandomIdx q → ℝ,
      poissonCondLik X Z y β u *
        multivariateGaussianPDFReal 0 (blockDiagCov q τ) (WithLp.toLp 2 u) := rfl

/-- Marginal normalizing constant $c(y)$ for a Poisson GLMM with general prior $\pi(\tau)$. -/
def marginalConstPoissonWithPrior {n p r : ℕ} {q : Fin r → ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    (y : Fin n → ℕ) (π : (Fin r → ℝ) → ℝ) : ℝ≥0∞ :=
  ∫⁻ τ in posOrthant r, ∫⁻ β : Fin p → ℝ, ∫⁻ u : RandomIdx q → ℝ,
    ENNReal.ofReal (poissonCondLik X Z y β u *
      multivariateGaussianPDFReal 0 (blockDiagCov q τ) (WithLp.toLp 2 u) * π τ)
lemma marginalConstPoissonWithPrior_def {n p r : ℕ} {q : Fin r → ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ) (y : Fin n → ℕ) :
    marginalConstPoissonWithPrior X Z y = fun π ↦
      ∫⁻ τ in posOrthant r, ∫⁻ β : Fin p → ℝ, ∫⁻ u : RandomIdx q → ℝ,
        ENNReal.ofReal (poissonCondLik X Z y β u *
          multivariateGaussianPDFReal 0 (blockDiagCov q τ) (WithLp.toLp 2 u) * π τ) := rfl
@[simp, grind =]
lemma marginalConstPoissonWithPrior_apply {n p r : ℕ} {q : Fin r → ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    (y : Fin n → ℕ) (π : (Fin r → ℝ) → ℝ) :
    marginalConstPoissonWithPrior X Z y π =
      ∫⁻ τ in posOrthant r, ∫⁻ β : Fin p → ℝ, ∫⁻ u : RandomIdx q → ℝ,
        ENNReal.ofReal (poissonCondLik X Z y β u *
          multivariateGaussianPDFReal 0 (blockDiagCov q τ) (WithLp.toLp 2 u) * π τ) := rfl

/-- Marginal normalizing constant $c(y)$ for a Poisson GLMM with gamma/power priors. -/
def marginalConstPoisson {n p r : ℕ} {q : Fin r → ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    (y : Fin n → ℕ) (a b : Fin r → ℝ) : ℝ≥0∞ :=
  marginalConstPoissonWithPrior X Z y (gammaPowerPrior a b)
lemma marginalConstPoisson_def {n p r : ℕ} {q : Fin r → ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ) (y : Fin n → ℕ) :
    marginalConstPoisson X Z y = fun a b ↦
      marginalConstPoissonWithPrior X Z y (gammaPowerPrior a b) := rfl
@[simp, grind =]
lemma marginalConstPoisson_apply {n p r : ℕ} {q : Fin r → ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    (y : Fin n → ℕ) (a b : Fin r → ℝ) :
    marginalConstPoisson X Z y a b =
      marginalConstPoissonWithPrior X Z y (gammaPowerPrior a b) := rfl

/-- Pseudo-trial counts $m_i = \max(y_{(n)}, 1)$ for Poisson GLMMs. -/
def poissonPseudoTrials {n : ℕ} (y : Fin n → ℕ) : Fin n → ℕ :=
  fun _ ↦ max (Finset.univ.sup y) 1
lemma poissonPseudoTrials_def {n : ℕ} (y : Fin n → ℕ) :
    poissonPseudoTrials y = fun _ ↦ max (Finset.univ.sup y) 1 := rfl
@[simp, grind =]
lemma poissonPseudoTrials_apply {n : ℕ} (y : Fin n → ℕ) (i : Fin n) :
    poissonPseudoTrials y i = max (Finset.univ.sup y) 1 := rfl

lemma poissonPseudoTrials_pos {n : ℕ} (y : Fin n → ℕ) (i : Fin n) :
    0 < poissonPseudoTrials y i := by simp

lemma le_poissonPseudoTrials {n : ℕ} (y : Fin n → ℕ) (i : Fin n) :
    y i ≤ poissonPseudoTrials y i := by
  simp only [poissonPseudoTrials_apply, le_max_iff]
  exact Or.inl (Finset.le_sup (Finset.mem_univ i))

lemma poissonPseudoTrials_eq_sup {n : ℕ} {y : Fin n → ℕ} (hy : ∃ i, 0 < y i) (i : Fin n) :
    poissonPseudoTrials y i = Finset.univ.sup y := by
  obtain ⟨i₀, hi₀⟩ := hy
  have hsup : 1 ≤ Finset.univ.sup y := hi₀.trans_le (Finset.le_sup (Finset.mem_univ i₀))
  simp [poissonPseudoTrials_apply, Nat.max_eq_left hsup]

lemma poissonPseudoTrials_eq_one_of_eq_zero {n : ℕ} {y : Fin n → ℕ} (hy : ∀ i, y i = 0)
    (i : Fin n) : poissonPseudoTrials y i = 1 := by
  have hsup : Finset.univ.sup y = 0 :=
    le_antisymm (Finset.sup_le fun j _ ↦ by simp [hy j]) (Nat.zero_le _)
  simp [poissonPseudoTrials_apply, hsup]

/-- Conditional exponential-family GLMM likelihood
$\prod_{i=1}^n \exp[y_i \theta(\eta_i) - b(\theta(\eta_i)) + d(y_i)]$ with unit dispersion. -/
def expFamilyCondLik {n p : ℕ} {κ : Type*} [Fintype κ]
    (b d θ : ℝ → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) κ ℝ)
    (y : Fin n → ℝ) (β : Fin p → ℝ) (u : κ → ℝ) : ℝ :=
  ∏ i : Fin n, Real.exp (y i * θ ((X *ᵥ β) i + (Z *ᵥ u) i) -
    b (θ ((X *ᵥ β) i + (Z *ᵥ u) i)) + d (y i))
lemma expFamilyCondLik_def {n p : ℕ} {κ : Type*} [Fintype κ]
    (b d θ : ℝ → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) κ ℝ) (y : Fin n → ℝ) :
    expFamilyCondLik b d θ X Z y = fun β u ↦
      ∏ i : Fin n, Real.exp (y i * θ ((X *ᵥ β) i + (Z *ᵥ u) i) -
        b (θ ((X *ᵥ β) i + (Z *ᵥ u) i)) + d (y i)) := rfl
@[simp, grind =]
lemma expFamilyCondLik_apply {n p : ℕ} {κ : Type*} [Fintype κ]
    (b d θ : ℝ → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) κ ℝ)
    (y : Fin n → ℝ) (β : Fin p → ℝ) (u : κ → ℝ) :
    expFamilyCondLik b d θ X Z y β u =
      ∏ i : Fin n, Real.exp (y i * θ ((X *ᵥ β) i + (Z *ᵥ u) i) -
        b (θ ((X *ᵥ β) i + (Z *ᵥ u) i)) + d (y i)) := rfl

lemma expFamilyCondLik_nonneg {n p : ℕ} {κ : Type*} [Fintype κ]
    (b d θ : ℝ → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) κ ℝ)
    (y : Fin n → ℝ) (β : Fin p → ℝ) (u : κ → ℝ) :
    0 ≤ expFamilyCondLik b d θ X Z y β u :=
  Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _

lemma expFamilyCondLik_pos {n p : ℕ} {κ : Type*} [Fintype κ]
    (b d θ : ℝ → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) κ ℝ)
    (y : Fin n → ℝ) (β : Fin p → ℝ) (u : κ → ℝ) :
    0 < expFamilyCondLik b d θ X Z y β u :=
  Finset.prod_pos fun _ _ ↦ Real.exp_pos _

/-- Marginalized exponential-family GLMM likelihood $L(\beta, \Psi \mid y)$. -/
def expFamilyLikelihood {n p : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b d θ : ℝ → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) κ ℝ)
    (y : Fin n → ℝ) (β : Fin p → ℝ) (Ψ : Matrix κ κ ℝ) : ℝ :=
  ∫ u : κ → ℝ,
    expFamilyCondLik b d θ X Z y β u *
      TauCeti.Probability.multivariateGaussianPDFReal 0 Ψ (WithLp.toLp 2 u)
lemma expFamilyLikelihood_def {n p : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b d θ : ℝ → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) κ ℝ) (y : Fin n → ℝ) :
    expFamilyLikelihood b d θ X Z y = fun β Ψ ↦ ∫ u : κ → ℝ,
      expFamilyCondLik b d θ X Z y β u *
        TauCeti.Probability.multivariateGaussianPDFReal 0 Ψ (WithLp.toLp 2 u) := rfl
@[simp, grind =]
lemma expFamilyLikelihood_apply {n p : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b d θ : ℝ → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) κ ℝ)
    (y : Fin n → ℝ) (β : Fin p → ℝ) (Ψ : Matrix κ κ ℝ) :
    expFamilyLikelihood b d θ X Z y β Ψ = ∫ u : κ → ℝ,
      expFamilyCondLik b d θ X Z y β u *
        TauCeti.Probability.multivariateGaussianPDFReal 0 Ψ (WithLp.toLp 2 u) := rfl

/-- Marginal normalizing constant $c(y)$ for an exponential-family GLMM. -/
def marginalConstExpFamily {n p : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b d θ : ℝ → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) κ ℝ)
    (y : Fin n → ℝ) (μΨ : Measure (Matrix κ κ ℝ)) : ℝ≥0∞ :=
  ∫⁻ Ψ, (∫⁻ β : Fin p → ℝ, ∫⁻ u : κ → ℝ,
    ENNReal.ofReal (expFamilyCondLik b d θ X Z y β u *
      TauCeti.Probability.multivariateGaussianPDFReal 0 Ψ (WithLp.toLp 2 u))) ∂μΨ
lemma marginalConstExpFamily_def {n p : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b d θ : ℝ → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) κ ℝ) (y : Fin n → ℝ) :
    marginalConstExpFamily b d θ X Z y = fun μΨ ↦
      ∫⁻ Ψ, (∫⁻ β : Fin p → ℝ, ∫⁻ u : κ → ℝ,
        ENNReal.ofReal (expFamilyCondLik b d θ X Z y β u *
          TauCeti.Probability.multivariateGaussianPDFReal 0 Ψ (WithLp.toLp 2 u))) ∂μΨ := rfl
@[simp, grind =]
lemma marginalConstExpFamily_apply {n p : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b d θ : ℝ → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) κ ℝ)
    (y : Fin n → ℝ) (μΨ : Measure (Matrix κ κ ℝ)) :
    marginalConstExpFamily b d θ X Z y μΨ =
      ∫⁻ Ψ, (∫⁻ β : Fin p → ℝ, ∫⁻ u : κ → ℝ,
        ENNReal.ofReal (expFamilyCondLik b d θ X Z y β u *
          TauCeti.Probability.multivariateGaussianPDFReal 0 Ψ (WithLp.toLp 2 u))) ∂μΨ := rfl

private lemma setLIntegral_pos_of_pos_on {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} (hμS : 0 < μ S) {f : α → ℝ≥0∞}
    (hf : Measurable f) (hf_pos : ∀ x ∈ S, 0 < f x) :
    0 < ∫⁻ x in S, f x ∂μ := by
  rw [lintegral_pos_iff_support hf, Measure.restrict_apply (measurableSet_support hf)]
  exact hμS.trans_le (measure_mono fun x hx ↦ ⟨Function.mem_support.mpr (hf_pos x hx).ne', hx⟩)

private lemma marginalConst_pos_of_condLik_pos {p r : ℕ} {q : Fin r → ℕ}
    {lik : (Fin p → ℝ) → (RandomIdx q → ℝ) → ℝ}
    (hlik_meas : Measurable (Function.uncurry lik))
    (hlik_nonneg : ∀ β u, 0 ≤ lik β u) (hlik_pos : ∀ β u, 0 < lik β u)
    {π : (Fin r → ℝ) → ℝ} (hπ_meas : Measurable π) (hπ_pos : ∀ τ ∈ posOrthant r, 0 < π τ) :
    0 < ∫⁻ τ in posOrthant r, ∫⁻ β : Fin p → ℝ, ∫⁻ u : RandomIdx q → ℝ,
      ENNReal.ofReal (lik β u *
        multivariateGaussianPDFReal 0 (blockDiagCov q τ) (WithLp.toLp 2 u) * π τ) := by
  let gaussClosed (τ : Fin r → ℝ) (u : RandomIdx q → ℝ) : ℝ :=
    (2 * Real.pi) ^ (-(totalRandomDim q : ℝ) / 2) *
      ∏ j : Fin r, (τ j) ^ ((q j : ℝ) / 2) * Real.exp (-τ j * randomBlockNormSq u j / 2)
  have hgauss_meas : Measurable (Function.uncurry gaussClosed) := by
    unfold Function.uncurry gaussClosed
    have hnorm := measurable_randomBlockNormSq (q := q)
    fun_prop
  let g (τ : Fin r → ℝ) (β : Fin p → ℝ) (u : RandomIdx q → ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (lik β u * gaussClosed τ u)
  have hinner_meas :
      Measurable (fun x : ((Fin r → ℝ) × (Fin p → ℝ)) × (RandomIdx q → ℝ) ↦
        g x.1.1 x.1.2 x.2) :=
    Measurable.ennreal_ofReal
      ((hlik_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul
        (hgauss_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  have hmid_meas := hinner_meas.lintegral_prod_right' (ν := volume)
  have hout_meas := hmid_meas.lintegral_prod_right' (ν := volume)
  have heq :
      (∫⁻ τ in posOrthant r, ∫⁻ β : Fin p → ℝ, ∫⁻ u : RandomIdx q → ℝ,
        ENNReal.ofReal (lik β u *
          multivariateGaussianPDFReal 0 (blockDiagCov q τ) (WithLp.toLp 2 u) * π τ)) =
        ∫⁻ τ in posOrthant r, (∫⁻ β : Fin p → ℝ, ∫⁻ u : RandomIdx q → ℝ, g τ β u) *
          ENNReal.ofReal (π τ) := by
    refine setLIntegral_congr_fun (measurableSet_posOrthant r) fun τ hτ ↦ ?_
    have hg_meas : ∀ β : Fin p → ℝ, Measurable (g τ β) := fun β ↦
      hinner_meas.comp ((measurable_const (a := (τ, β))).prodMk measurable_id)
    have h1 : ∀ β : Fin p → ℝ,
        (∫⁻ u : RandomIdx q → ℝ,
          ENNReal.ofReal (lik β u *
            multivariateGaussianPDFReal 0 (blockDiagCov q τ) (WithLp.toLp 2 u) * π τ)) =
        (∫⁻ u : RandomIdx q → ℝ, g τ β u) * ENNReal.ofReal (π τ) := fun β ↦ by
      have hg_eq :
          (∫⁻ u : RandomIdx q → ℝ,
            ENNReal.ofReal (lik β u *
              multivariateGaussianPDFReal 0 (blockDiagCov q τ) (WithLp.toLp 2 u) * π τ)) =
            ∫⁻ u : RandomIdx q → ℝ, g τ β u * ENNReal.ofReal (π τ) := by
        refine lintegral_congr fun u ↦ ?_
        have hgauss_nn : 0 ≤ gaussClosed τ u := by
          simp only [gaussClosed]
          rw [← multivariateGaussianPDFReal_blockDiagCov q ((mem_posOrthant τ).mp hτ) u]
          exact multivariateGaussianPDFReal_nonneg _ _ _
        rw [multivariateGaussianPDFReal_blockDiagCov q ((mem_posOrthant τ).mp hτ) u]
        exact ENNReal.ofReal_mul (mul_nonneg (hlik_nonneg β u) hgauss_nn)
      rw [hg_eq]
      exact lintegral_mul_const _ (hg_meas β)
    simp_rw [h1]
    exact lintegral_mul_const _ (hmid_meas.comp (measurable_const.prodMk measurable_id))
  rw [heq]
  have hvol_u : (0 : ℝ≥0∞) < volume (Set.univ : Set (RandomIdx q → ℝ)) := by
    rw [volume_pi, Measure.pi_univ]; exact CanonicallyOrderedAdd.prod_pos.mpr fun _ _ ↦ by simp
  have hvol_β : (0 : ℝ≥0∞) < volume (Set.univ : Set (Fin p → ℝ)) := by
    rw [volume_pi, Measure.pi_univ]; exact CanonicallyOrderedAdd.prod_pos.mpr fun _ _ ↦ by simp
  refine setLIntegral_pos_of_pos_on (volume_posOrthant_pos r)
    (hout_meas.mul hπ_meas.ennreal_ofReal) fun τ hτ ↦ ?_
  have hdet_pos : 0 < (blockDiagCov q τ).det :=
    (posDef_blockDiagCov q ((mem_posOrthant τ).mp hτ)).det_pos
  have hβ_pos : 0 < ∫⁻ β : Fin p → ℝ, ∫⁻ u : RandomIdx q → ℝ, g τ β u := by
    rw [← setLIntegral_univ]
    refine setLIntegral_pos_of_pos_on hvol_β
      (hmid_meas.comp (measurable_const.prodMk measurable_id)) fun β _ ↦ ?_
    rw [← setLIntegral_univ]
    refine setLIntegral_pos_of_pos_on hvol_u
      (hinner_meas.comp ((measurable_const (a := (τ, β))).prodMk measurable_id))
      fun u _ ↦ ?_
    simp only [g, gaussClosed]
    rw [← multivariateGaussianPDFReal_blockDiagCov q ((mem_posOrthant τ).mp hτ) u]
    exact ENNReal.ofReal_pos.mpr (mul_pos (hlik_pos β u)
      (multivariateGaussianPDFReal_pos hdet_pos _ _))
  exact pos_iff_ne_zero.mpr (mul_ne_zero hβ_pos.ne' (ENNReal.ofReal_pos.mpr (hπ_pos τ hτ)).ne')

private lemma measurable_linearPredictor {n p r : ℕ} {q : Fin r → ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ) (i : Fin n) :
    Measurable (fun x : (Fin p → ℝ) × (RandomIdx q → ℝ) ↦ (X *ᵥ x.1) i + (Z *ᵥ x.2) i) := by
  simp only [Matrix.mulVec, dotProduct]
  exact (Finset.measurable_sum _ fun k _ ↦
      measurable_const.mul ((measurable_pi_apply k).comp measurable_fst)).add
    (Finset.measurable_sum _ fun idx _ ↦
      measurable_const.mul ((measurable_pi_apply idx).comp measurable_snd))

/-- Strict positivity $0 < c(y)$ of the binomial GLMM marginal normalizing constant under a
prior $\pi$ positive on $\mathbb{R}_+^r$ and a link cdf $F$ taking values in $(0, 1)$. -/
theorem marginalConstBinomialWithPrior_pos {n p r : ℕ} {q : Fin r → ℕ} {F : ℝ → ℝ}
    (hF_meas : Measurable F) (hF : ∀ x, F x ∈ Set.Ioo (0 : ℝ) 1)
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    {m y : Fin n → ℕ} (hy : ∀ i, y i ≤ m i)
    {π : (Fin r → ℝ) → ℝ} (hπ_meas : Measurable π) (hπ_pos : ∀ τ ∈ posOrthant r, 0 < π τ) :
    0 < marginalConstBinomialWithPrior F X Z m y π := by
  refine marginalConst_pos_of_condLik_pos ?_
    (binomialCondLik_nonneg (fun x ↦ Set.Ioo_subset_Icc_self (hF x)) X Z m y)
    (binomialCondLik_pos hF X Z hy) hπ_meas hπ_pos
  unfold Function.uncurry binomialCondLik binomialPMF
  refine Finset.measurable_prod _ fun i _ ↦ ?_
  have hFl := hF_meas.comp (measurable_linearPredictor X Z i)
  fun_prop

/-- Strict positivity $0 < c(y)$ of the binomial GLMM marginal normalizing constant under
gamma/power priors when $y_i \le m_i$ and $F(\mathbb{R}) \subseteq (0, 1)$. -/
theorem marginalConstBinomial_pos_of_cdf_mem_Ioo {n p r : ℕ} {q : Fin r → ℕ} {F : ℝ → ℝ}
    (hF_meas : Measurable F) (hF : ∀ x, F x ∈ Set.Ioo (0 : ℝ) 1)
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    {m y : Fin n → ℕ} (hy : ∀ i, y i ≤ m i) (a b : Fin r → ℝ) :
    0 < marginalConstBinomial F X Z m y a b :=
  marginalConstBinomialWithPrior_pos hF_meas hF X Z hy
    (measurable_gammaPowerPrior a b) (fun _ hτ ↦ gammaPowerPrior_pos a b hτ)

/-- Strict positivity $0 < c(y)$ of the Poisson GLMM marginal normalizing constant under a
prior $\pi$ positive on $\mathbb{R}_+^r$. -/
theorem marginalConstPoissonWithPrior_pos {n p r : ℕ} {q : Fin r → ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    (y : Fin n → ℕ) {π : (Fin r → ℝ) → ℝ}
    (hπ_meas : Measurable π) (hπ_pos : ∀ τ ∈ posOrthant r, 0 < π τ) :
    0 < marginalConstPoissonWithPrior X Z y π := by
  refine marginalConst_pos_of_condLik_pos ?_
    (poissonCondLik_nonneg X Z y) (poissonCondLik_pos X Z y) hπ_meas hπ_pos
  unfold Function.uncurry poissonCondLik poissonPMF
  refine Finset.measurable_prod _ fun i _ ↦ ?_
  have hlin := measurable_linearPredictor X Z i
  fun_prop

/-- Strict positivity $0 < c(y)$ of the Poisson GLMM marginal normalizing constant under
gamma/power priors. -/
theorem marginalConstPoisson_pos {n p r : ℕ} {q : Fin r → ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    (y : Fin n → ℕ) (a b : Fin r → ℝ) :
    0 < marginalConstPoisson X Z y a b :=
  marginalConstPoissonWithPrior_pos X Z y
    (measurable_gammaPowerPrior a b) (fun _ hτ ↦ gammaPowerPrior_pos a b hτ)

end ModelsAndPriors

/-! ### 4. Core Convex-Geometric and Integral Machinery -/

section ConvexAndIntegrals

/-- Polyhedral $\ell_1$-norm bound: if $A$ has full column rank and admits $e > 0$ with
$e^\top A = 0$, then there exists $L > 0$ such that $A \beta \le w$ componentwise implies
$|\beta_j| \le L \sum_i |w_i|$ for all $j$. -/
theorem chen_shao_norm_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (hA : Function.Injective A.mulVec)
    (he : ∃ e : ι → ℝ, (∀ i, 0 < e i) ∧ e ᵥ* A = 0) :
    ∃ L > 0, ∀ (β : κ → ℝ) (w : ι → ℝ),
      (∀ i, (A *ᵥ β) i ≤ w i) → ∀ j, |β j| ≤ L * ∑ i, |w i| := by
  classical
  rcases isEmpty_or_nonempty κ with _ | ⟨⟨j₀⟩⟩
  · exact ⟨1, zero_lt_one, fun _ _ _ j ↦ isEmptyElim j⟩
  obtain ⟨e, he_pos, he_null⟩ := he
  let S : Set (EuclideanSpace ℝ κ) := Metric.sphere 0 1
  let f : EuclideanSpace ℝ κ → ℝ := fun x ↦ ∑ i : ι, max ((A *ᵥ x.ofLp) i) 0
  have hf_cont : Continuous f := by
    unfold f
    have hmul : ∀ i : ι, Continuous (fun x : EuclideanSpace ℝ κ ↦ (A *ᵥ x.ofLp) i) := fun i ↦ by
      simp only [Matrix.mulVec, dotProduct]; fun_prop
    fun_prop
  obtain ⟨x₀, hx₀S, hx₀_min⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ κ) 1).exists_isMinOn
      ⟨EuclideanSpace.single j₀ 1, by simp⟩ hf_cont.continuousOn
  have hm_pos : 0 < f x₀ := by
    rcases (Finset.sum_nonneg (s := Finset.univ) fun _ _ ↦ le_max_right _ _ : 0 ≤ f x₀).lt_or_eq
      with hlt | heq
    · exact hlt
    · exfalso
      have hnonpos : ∀ i : ι, (A *ᵥ x₀.ofLp) i ≤ 0 := fun i ↦ max_eq_right_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ le_max_right _ _)).mp heq.symm i
          (Finset.mem_univ i))
      have hdot : ∑ i : ι, e i * (A *ᵥ x₀.ofLp) i = 0 := by
        change e ⬝ᵥ (A *ᵥ x₀.ofLp) = 0
        rw [Matrix.dotProduct_mulVec, he_null, zero_dotProduct]
      have hAx₀ : A *ᵥ x₀.ofLp = 0 := by
        ext i
        have h0 := (Finset.sum_eq_zero_iff_of_nonpos fun i _ ↦
          mul_nonpos_of_nonneg_of_nonpos (he_pos i).le (hnonpos i)).mp hdot i (Finset.mem_univ i)
        exact (mul_eq_zero.mp h0).resolve_left (he_pos i).ne'
      have hx₀_zero : x₀ = 0 :=
        WithLp.ofLp_injective 2 (hA (hAx₀.trans (Matrix.mulVec_zero A).symm))
      have hnorm : ‖x₀‖ = 1 := mem_sphere_zero_iff_norm.mp hx₀S
      rw [hx₀_zero, norm_zero] at hnorm; norm_num at hnorm
  refine ⟨1 / f x₀, one_div_pos.mpr hm_pos, fun β w hw j ↦ ?_⟩
  by_cases hβ : β = 0
  · subst hβ; simp only [Pi.zero_apply, abs_zero]
    exact mul_nonneg (one_div_nonneg.mpr hm_pos.le) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  · let u : EuclideanSpace ℝ κ := WithLp.toLp 2 β
    have hu_norm : 0 < ‖u‖ := norm_pos_iff.mpr fun h ↦ hβ (congrArg WithLp.ofLp h)
    have hmin_u₁ : f x₀ ≤ f (‖u‖⁻¹ • u) := hx₀_min (by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_norm),
        inv_mul_cancel₀ hu_norm.ne'])
    have hhom : f (‖u‖⁻¹ • u) = ‖u‖⁻¹ * f u := by
      simp only [f, WithLp.ofLp_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [mul_max_of_nonneg ((A *ᵥ u.ofLp) i) 0 (inv_nonneg.mpr hu_norm.le), mul_zero]
    rw [hhom] at hmin_u₁
    have hnorm_le : ‖u‖ ≤ (1 / f x₀) * f u := by
      have h1 := mul_le_mul_of_nonneg_left hmin_u₁ hu_norm.le
      rw [← mul_assoc, mul_inv_cancel₀ hu_norm.ne', one_mul, mul_comm] at h1
      rwa [one_div, inv_mul_eq_div, le_div_iff₀' hm_pos]
    have hfu_le : f u ≤ ∑ i : ι, |w i| :=
      Finset.sum_le_sum fun i _ ↦ max_le ((hw i).trans (le_abs_self _)) (abs_nonneg _)
    exact (by simpa [u, Real.norm_eq_abs] using PiLp.norm_apply_le u j : |β j| ≤ ‖u‖).trans
      (hnorm_le.trans (mul_le_mul_of_nonneg_left hfu_le (one_div_nonneg.mpr hm_pos.le)))

/-- Gordan/Tucker cone separation alternative: if no strictly positive vector $e > 0$ satisfies
$e^\top A = 0$, then there exists a nonzero vector $v \ne 0$ such that $A v \le 0$
componentwise. -/
theorem exists_ne_zero_mulVec_nonpos_of_not_exists_pos {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (h : ¬ ∃ e : ι → ℝ, (∀ i, 0 < e i) ∧ e ᵥ* A = 0) :
    ∃ v : κ → ℝ, v ≠ 0 ∧ ∀ i, (A *ᵥ v) i ≤ 0 := by
  classical
  obtain ⟨x, y, hx, hsum, hy, hpos⟩ :=
    TauCeti.exists_nonneg_sum_smul_eq_zero_and_forall_coeff_add_dual_pos
      (K := ℝ) (V := κ → ℝ) (fun i : ι ↦ A i)
  let v : κ → ℝ := fun j ↦ -y (Pi.single j 1)
  have hy_eval : ∀ w : κ → ℝ, y w = -(w ⬝ᵥ v) := fun w ↦ by
    conv_lhs => rw [pi_eq_sum_univ' w]
    simp only [map_sum, map_smul, smul_eq_mul, dotProduct, v]
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  refine ⟨v, fun hv0 ↦ ?_, fun i ↦ ?_⟩
  · have hy0 : ∀ i : ι, y (A i) = 0 := fun i ↦ by rw [hy_eval, hv0, dotProduct_zero, neg_zero]
    exact h ⟨x, fun i ↦ by have hi := hpos i; rwa [hy0 i, add_zero] at hi,
      by ext j; simpa [Matrix.vecMul, dotProduct] using congrFun hsum j⟩
  · have hAi : (A *ᵥ v) i = -y (A i) := by rw [hy_eval (A i), neg_neg]; rfl
    rw [hAi]; exact neg_nonpos.mpr (hy i)

private lemma lintegral_real_eq_zero_or_top_of_mono_or_anti {g : ℝ → ℝ}
    (hg_nonneg : ∀ s, 0 ≤ g s)
    (hmono : (∀ s₁ s₂, s₁ ≤ s₂ → g s₁ ≤ g s₂) ∨ (∀ s₁ s₂, s₁ ≤ s₂ → g s₂ ≤ g s₁)) :
    (∫⁻ s : ℝ, ENNReal.ofReal (g s)) = 0 ∨ (∫⁻ s : ℝ, ENNReal.ofReal (g s)) = ⊤ := by
  by_cases hall : ∀ s : ℝ, g s = 0
  · left; simp [hall]
  · right; push Not at hall; obtain ⟨s₀, hs₀⟩ := hall
    have hc_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (g s₀) :=
      ENNReal.ofReal_pos.mpr (lt_of_le_of_ne (hg_nonneg s₀) (Ne.symm hs₀))
    rcases hmono with h_inc | h_dec
    · have hle : ENNReal.ofReal (g s₀) * volume (Set.Ici s₀) ≤
          ∫⁻ s : ℝ, ENNReal.ofReal (g s) := by
        rw [← setLIntegral_const]
        exact (setLIntegral_mono' measurableSet_Ici fun s hs ↦
          ENNReal.ofReal_le_ofReal (h_inc s₀ s hs)).trans (setLIntegral_le_lintegral _ _)
      rw [Real.volume_Ici, ENNReal.mul_top hc_pos.ne'] at hle; exact top_le_iff.mp hle
    · have hle : ENNReal.ofReal (g s₀) * volume (Set.Iic s₀) ≤
          ∫⁻ s : ℝ, ENNReal.ofReal (g s) := by
        rw [← setLIntegral_const]
        exact (setLIntegral_mono' measurableSet_Iic fun s hs ↦
          ENNReal.ofReal_le_ofReal (h_dec s s₀ hs)).trans (setLIntegral_le_lintegral _ _)
      rw [Real.volume_Iic, ENNReal.mul_top hc_pos.ne'] at hle; exact top_le_iff.mp hle

/-- Zero-or-infinity dichotomy for nonnegative measurable functions on $\mathbb{R}^p$ that are
monotone along some nonzero ray $h \ne 0$. -/
theorem lintegral_eq_zero_or_top_of_monotone_ray {p : ℕ} {f : (Fin p → ℝ) → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hray : ∃ h : Fin p → ℝ, h ≠ 0 ∧
      ∀ (x : Fin p → ℝ) (s₁ s₂ : ℝ), s₁ ≤ s₂ → f (x + s₁ • h) ≤ f (x + s₂ • h)) :
    (∫⁻ x : Fin p → ℝ, ENNReal.ofReal (f x)) = 0 ∨
      (∫⁻ x : Fin p → ℝ, ENNReal.ofReal (f x)) = ⊤ := by
  obtain ⟨h, hh_ne, hmono⟩ := hray
  cases p with
  | zero => exact absurd (Subsingleton.elim h 0) hh_ne
  | succ q =>
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hh_ne
    let h' : Fin (q + 1) → ℝ := (h j₀)⁻¹ • h
    have hh'j₀ : h' j₀ = 1 := by simp [h', inv_mul_cancel₀ hj₀]
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 1) ↦ ℝ) j₀
    let tail : Fin q → ℝ := fun k ↦ h' (j₀.succAbove k)
    have he_shear : ∀ (s : ℝ) (z : Fin q → ℝ),
        e.symm (s, z + s • tail) = e.symm (0, z) + (s • h' : Fin (q + 1) → ℝ) := fun s z ↦ by
      ext i
      by_cases hi : i = j₀
      · subst hi; simp [e, hh'j₀]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
        simp [e, tail]
    have hshift : ∀ s : ℝ,
        (∫⁻ z : Fin q → ℝ, ENNReal.ofReal (f (e.symm (s, z)))) =
          ∫⁻ z : Fin q → ℝ, ENNReal.ofReal (f (e.symm (0, z) + (s • h' : Fin (q + 1) → ℝ))) :=
      fun s ↦ by
        rw [← (measurePreserving_add_right volume (s • tail)).lintegral_comp_emb
          (MeasurableEquiv.addRight (s • tail)).measurableEmbedding]
        exact lintegral_congr fun z ↦ by simp [he_shear]
    have hint_eq :
        (∫⁻ x : Fin (q + 1) → ℝ, ENNReal.ofReal (f x)) =
          ∫⁻ z : Fin q → ℝ, ∫⁻ s : ℝ,
            ENNReal.ofReal (f (e.symm (0, z) + (s • h' : Fin (q + 1) → ℝ))) := by
      have hf_e : Measurable (fun p : ℝ × (Fin q → ℝ) ↦ ENNReal.ofReal (f (e.symm p))) :=
        (hf_meas.comp e.symm.measurable).ennreal_ofReal
      have hsmul : Measurable (fun p : ℝ × (Fin q → ℝ) ↦ (p.1 • h' : Fin (q + 1) → ℝ)) :=
        (measurable_fst : Measurable fun p : ℝ × (Fin q → ℝ) ↦ p.1).smul
          (measurable_const : Measurable fun _ : ℝ × (Fin q → ℝ) ↦ h')
      calc
        (∫⁻ x : Fin (q + 1) → ℝ, ENNReal.ofReal (f x))
            = ∫⁻ p : ℝ × (Fin q → ℝ), ENNReal.ofReal (f (e.symm p)) := by
          rw [← (volume_preserving_piFinSuccAbove (fun _ : Fin (q + 1) ↦ ℝ)
            j₀).symm.lintegral_comp_emb e.symm.measurableEmbedding]
        _ = ∫⁻ s : ℝ, ∫⁻ z : Fin q → ℝ, ENNReal.ofReal (f (e.symm (s, z))) :=
          lintegral_prod _ hf_e.aemeasurable
        _ = ∫⁻ s : ℝ, ∫⁻ z : Fin q → ℝ,
              ENNReal.ofReal (f (e.symm (0, z) + (s • h' : Fin (q + 1) → ℝ))) :=
          lintegral_congr hshift
        _ = ∫⁻ z : Fin q → ℝ, ∫⁻ s : ℝ,
              ENNReal.ofReal (f (e.symm (0, z) + (s • h' : Fin (q + 1) → ℝ))) := by
          rw [lintegral_lintegral_swap]
          exact (hf_meas.comp ((e.symm.measurable.comp
            ((measurable_const (a := (0 : ℝ))).prodMk measurable_snd)).add
            hsmul)).ennreal_ofReal.aemeasurable
    rw [hint_eq]
    let G : (Fin q → ℝ) → ℝ≥0∞ :=
      fun z ↦ ∫⁻ s : ℝ, ENNReal.ofReal (f (e.symm (0, z) + (s • h' : Fin (q + 1) → ℝ)))
    have hG_meas : Measurable G :=
      (Measurable.ennreal_ofReal (hf_meas.comp
        ((e.symm.measurable.comp (measurable_const.prodMk measurable_fst)).add
          ((measurable_snd : Measurable fun p : (Fin q → ℝ) × ℝ ↦ p.2).smul
            (measurable_const : Measurable fun _ : (Fin q → ℝ) × ℝ ↦
              h'))))).lintegral_prod_right' (ν := volume)
    have hG_dich : ∀ z : Fin q → ℝ, G z = 0 ∨ G z = ⊤ := fun z ↦ by
      refine lintegral_real_eq_zero_or_top_of_mono_or_anti (fun s ↦ hf_nonneg _) ?_
      rcases lt_trichotomy (h j₀) 0 with hneg | hzero | hpos
      · right; intro s₁ s₂ hs
        simpa [h', smul_smul] using hmono (e.symm (0, z)) _ _
          (mul_le_mul_of_nonpos_right hs (inv_nonpos.mpr hneg.le))
      · exact absurd hzero hj₀
      · left; intro s₁ s₂ hs
        simpa [h', smul_smul] using hmono (e.symm (0, z)) _ _
          (mul_le_mul_of_nonneg_right hs (inv_nonneg.mpr hpos.le))
    by_cases hsupp : volume {z : Fin q → ℝ | G z ≠ 0} = 0
    · left; refine lintegral_eq_zero_of_ae_eq_zero ?_
      rw [Filter.EventuallyEq, ae_iff]; simpa using hsupp
    · right
      have hS_meas : MeasurableSet {z : Fin q → ℝ | G z ≠ 0} :=
        (hG_meas (measurableSet_singleton 0)).compl
      have hle : ⊤ * volume {z : Fin q → ℝ | G z ≠ 0} ≤ ∫⁻ z : Fin q → ℝ, G z := by
        rw [← setLIntegral_const]
        exact (setLIntegral_mono' hS_meas fun z hz ↦
          le_of_eq ((hG_dich z).resolve_left hz).symm).trans (setLIntegral_le_lintegral _ _)
      rw [ENNReal.top_mul (pos_iff_ne_zero.mpr hsupp).ne'] at hle; exact top_le_iff.mp hle

/-- Gamma integral on $(0, \infty)$ in `ℝ≥0∞`: for $\alpha > 0$ and $c > 0$,
$\int_0^\infty t^{\alpha - 1} e^{-c t} \, dt = c^{-\alpha} \Gamma(\alpha)$. -/
theorem lintegral_rpow_mul_exp_neg_mul_Ioi_eq {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (α - 1) * Real.exp (-c * t))) =
      ENNReal.ofReal (c ^ (-α) * Real.Gamma α) := by
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (α - 1) * Real.exp (-c * t)) (Set.Ioi 0) := by
    simpa [neg_mul] using TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hα hc
  have hnonneg : (fun t : ℝ ↦ 0) ≤ᵐ[volume.restrict (Set.Ioi 0)]
      fun t : ℝ ↦ t ^ (α - 1) * Real.exp (-c * t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg]
  congr 1
  simp_rw [neg_mul]
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hα hc, one_div, Real.inv_rpow hc.le,
    ← Real.rpow_neg hc.le]

/-- Divergence of the gamma/power kernel on $(0, \infty)$ for $\alpha \le 0$ and $c \ge 0$:
$\int_0^\infty t^{\alpha - 1} e^{-c t} \, dt = \infty$. -/
theorem lintegral_rpow_mul_exp_neg_mul_Ioi_eq_top {α c : ℝ} (hα : α ≤ 0) (hc : 0 ≤ c) :
    (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (α - 1) * Real.exp (-c * t))) = ⊤ := by
  have hnot_int : ¬ IntegrableOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Set.Ioo 0 1) := by
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]; norm_num
  have htop_Ioo : (∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (-1 : ℝ))) = ⊤ := by
    by_contra hlt
    refine hnot_int ⟨(by fun_prop : Measurable fun t : ℝ ↦ t ^ (-1 : ℝ)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal]
    · exact lt_top_iff_ne_top.mpr hlt
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact Real.rpow_nonneg ht.1.le _
  have hle_Ioo :
      ENNReal.ofReal (Real.exp (-c)) * (∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (-1 : ℝ))) ≤
        ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (α - 1) * Real.exp (-c * t)) := by
    rw [← lintegral_const_mul _
      (by fun_prop : Measurable fun t : ℝ ↦ ENNReal.ofReal (t ^ (-1 : ℝ)))]
    refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc
      Real.exp (-c) * t ^ (-1 : ℝ) ≤ Real.exp (-c * t) * t ^ (α - 1) :=
        mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [ht.2]))
          (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (by linarith))
          (Real.rpow_nonneg ht.1.le _) (Real.exp_nonneg _)
      _ = t ^ (α - 1) * Real.exp (-c * t) := mul_comm _ _
  rw [htop_Ioo, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'] at hle_Ioo
  exact top_le_iff.mp (hle_Ioo.trans (lintegral_mono_set Set.Ioo_subset_Ioi_self))

/-- Finiteness of the multivariate Student-$t$ moment integral on $\mathbb{R}^{q_j}$ for
$q_j > 0$, $b_j > 0$, and $a_j > p / 2$. -/
theorem lintegral_student_kernel_lt_top {p q_j : ℕ} {a_j b_j : ℝ}
    (hq : 0 < q_j) (hb : 0 < b_j) (ha : (p : ℝ) / 2 < a_j) :
    (∫⁻ u : Fin q_j → ℝ,
      ENNReal.ofReal ((1 + ∑ k : Fin q_j, (u k) ^ 2) ^ ((p : ℝ) / 2) *
        (b_j + (∑ k : Fin q_j, (u k) ^ 2) / 2) ^ (-(a_j + (q_j : ℝ) / 2)))) < ⊤ := by
  have : Nonempty (Fin q_j) := ⟨⟨0, hq⟩⟩
  let g : ℝ → ℝ := fun r ↦
    (1 + r ^ 2) ^ ((p : ℝ) / 2) * (b_j + r ^ 2 / 2) ^ (-(a_j + (q_j : ℝ) / 2))
  have hrad_int : IntegrableOn (fun r : ℝ ↦ r ^ (q_j - 1) • g r) (Set.Ioi 0) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    refine IntegrableOn.union ?_ ?_
    · have hcont : ContinuousOn (fun r : ℝ ↦ r ^ (q_j - 1) • g r) (Set.Icc 0 1) :=
        ContinuousOn.smul (continuous_pow (q_j - 1)).continuousOn
          (ContinuousOn.mul
            (((continuous_const.add (continuous_pow 2)).continuousOn).rpow_const
              fun r _ ↦ Or.inl (by dsimp; linarith [sq_nonneg r]))
            (((continuous_const.add ((continuous_pow 2).div_const 2)).continuousOn).rpow_const
              fun r _ ↦ Or.inl (by dsimp; linarith [sq_nonneg r])))
      exact (hcont.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    · let C : ℝ := 2 ^ ((p : ℝ) / 2) * (1 / 2 : ℝ) ^ (-(a_j + (q_j : ℝ) / 2))
      refine ((integrableOn_Ioi_rpow_of_lt (a := (p : ℝ) - 2 * a_j - 1)
        (by linarith) zero_lt_one).const_mul C).mono'
        (Measurable.smul (measurable_id.pow_const _) (by unfold g; fun_prop)).aestronglyMeasurable
        ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 1 < r)
      have hr0 : 0 < r := zero_lt_one.trans hr
      have hr2 : 1 < r ^ 2 := by nlinarith
      have h1 : (1 + r ^ 2) ^ ((p : ℝ) / 2) ≤ 2 ^ ((p : ℝ) / 2) * r ^ (p : ℝ) := by
        calc
          (1 + r ^ 2) ^ ((p : ℝ) / 2) ≤ (2 * r ^ 2) ^ ((p : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
          _ = 2 ^ ((p : ℝ) / 2) * r ^ (p : ℝ) := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast r 2,
              ← Real.rpow_mul hr0.le]; congr 2; ring
      have hp_nn : (0 : ℝ) ≤ p := Nat.cast_nonneg p
      have hq_pos : (0 : ℝ) < q_j := Nat.cast_pos.mpr hq
      have h2 :
          (b_j + r ^ 2 / 2) ^ (-(a_j + (q_j : ℝ) / 2)) ≤
            (1 / 2 : ℝ) ^ (-(a_j + (q_j : ℝ) / 2)) * r ^ (-(2 * a_j + (q_j : ℝ))) := by
        calc
          (b_j + r ^ 2 / 2) ^ (-(a_j + (q_j : ℝ) / 2))
              ≤ ((1 / 2 : ℝ) * r ^ 2) ^ (-(a_j + (q_j : ℝ) / 2)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
          _ = (1 / 2 : ℝ) ^ (-(a_j + (q_j : ℝ) / 2)) * r ^ (-(2 * a_j + (q_j : ℝ))) := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast r 2,
              ← Real.rpow_mul hr0.le]; congr 2; ring
      have h3 : r ^ (q_j - 1) = r ^ ((q_j : ℝ) - 1) := by
        rw [← Real.rpow_natCast r (q_j - 1), Nat.cast_sub hq, Nat.cast_one]
      have hg_nonneg : 0 ≤ g r := mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg (by positivity) _)
      rw [Real.norm_of_nonneg (smul_nonneg (pow_nonneg hr0.le _) hg_nonneg), smul_eq_mul, h3]
      calc
        r ^ ((q_j : ℝ) - 1) * g r
            ≤ r ^ ((q_j : ℝ) - 1) * (2 ^ ((p : ℝ) / 2) * r ^ (p : ℝ)) *
              ((1 / 2 : ℝ) ^ (-(a_j + (q_j : ℝ) / 2)) * r ^ (-(2 * a_j + (q_j : ℝ)))) := by
          unfold g; rw [← mul_assoc]; gcongr
        _ = (2 ^ ((p : ℝ) / 2) * (1 / 2 : ℝ) ^ (-(a_j + (q_j : ℝ) / 2))) *
              (r ^ ((q_j : ℝ) - 1) * r ^ (p : ℝ) * r ^ (-(2 * a_j + (q_j : ℝ)))) := by ring
        _ = C * r ^ ((p : ℝ) - 2 * a_j - 1) := by
          have : r ^ ((q_j : ℝ) - 1) * r ^ (p : ℝ) * r ^ (-(2 * a_j + (q_j : ℝ))) =
              r ^ ((p : ℝ) - 2 * a_j - 1) := by
            rw [← Real.rpow_add hr0, ← Real.rpow_add hr0]; congr 1; ring
          dsimp [C]; rw [this]
  have heuc_int : Integrable (fun x : EuclideanSpace ℝ (Fin q_j) ↦ g ‖x‖) := by
    rw [MeasureTheory.integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin q_j)))]
    simpa [finrank_euclideanSpace_fin] using hrad_int
  have hpi_int : Integrable (fun u : Fin q_j → ℝ ↦ g ‖WithLp.toLp 2 u‖) :=
    ((PiLp.volume_preserving_toLp (Fin q_j)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin q_j → ℝ)).measurableEmbedding
      (g := fun x : EuclideanSpace ℝ (Fin q_j) ↦ g ‖x‖)).mpr heuc_int
  have hfin := hpi_int.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_ofReal] at hfin
  · refine hfin.trans_eq' (lintegral_congr fun u ↦ ?_)
    have hnorm : ‖WithLp.toLp 2 u‖ ^ 2 = ∑ k : Fin q_j, (u k) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
    simp [g, hnorm]
  · filter_upwards with u
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)

private lemma setLIntegral_ofReal_le_of_le_rpow {S : Set ℝ} (hS : MeasurableSet S)
    {f g : ℝ → ℝ} (hg : IntegrableOn g S)
    (hg_nn : ∀ τ ∈ S, 0 ≤ g τ) (hfg : ∀ τ ∈ S, f τ ≤ g τ) :
    (∫⁻ τ in S, ENNReal.ofReal (f τ)) ≤ ENNReal.ofReal (∫ τ in S, g τ) :=
  (setLIntegral_mono' hS fun τ hτ ↦ ENNReal.ofReal_le_ofReal (hfg τ hτ)).trans_eq
    (ofReal_integral_eq_lintegral_ofReal hg (ae_restrict_of_forall_mem hS hg_nn)).symm

/-- Box-truncated power-prior scale integral bound: for $q_j > 0$, $-q_j / 2 < a_j < 0$, and
$R \ge 0$, integrating $\tau^{a_j - 1} \int_{[-R, R]^{q_j}} \tau^{q_j / 2}
e^{-\tau \sum_k u_k^2 / 2} \, du$ over $\tau > 0$ is bounded by
$(2^{q_j} / (a_j + q_j / 2) + (2\pi)^{q_j / 2} / (-a_j)) R^{-2 a_j}$. -/
theorem lintegral_power_prior_box_lt_top {q_j : ℕ} {a_j R : ℝ}
    (hq : 0 < q_j) (ha_low : -(q_j : ℝ) / 2 < a_j) (ha_high : a_j < 0) (hR : 0 ≤ R) :
    (∫⁻ τ in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (τ ^ (a_j - 1) *
        (∫ u : Fin q_j → ℝ,
          (Set.pi Set.univ (fun _ : Fin q_j ↦ Set.Icc (-R) R)).indicator
            (fun u ↦ τ ^ ((q_j : ℝ) / 2) * Real.exp (-τ * (∑ k : Fin q_j, (u k) ^ 2) / 2)) u))) ≤
      ENNReal.ofReal ((2 ^ q_j / (a_j + (q_j : ℝ) / 2) +
        (2 * Real.pi) ^ ((q_j : ℝ) / 2) / (-a_j)) * R ^ (-2 * a_j)) := by
  rcases hR.lt_or_eq with hR_pos | rfl
  · let box : Set (Fin q_j → ℝ) := Set.pi Set.univ (fun _ : Fin q_j ↦ Set.Icc (-R) R)
    have hbox_meas : MeasurableSet box := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    let I : ℝ → ℝ := fun τ ↦
      ∫ u : Fin q_j → ℝ, box.indicator
        (fun u ↦ τ ^ ((q_j : ℝ) / 2) * Real.exp (-τ * (∑ k : Fin q_j, (u k) ^ 2) / 2)) u
    have hvol_box : volume box = ENNReal.ofReal ((2 * R) ^ q_j) := by
      rw [volume_pi, Measure.pi_pi]
      simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [show R - -R = 2 * R by ring, ← ENNReal.ofReal_pow (by positivity)]
    have hI_bound1 : ∀ τ : ℝ, 0 < τ → I τ ≤ 2 ^ q_j * R ^ q_j * τ ^ ((q_j : ℝ) / 2) := by
      intro τ hτ
      have hexp_le : ∀ u : Fin q_j → ℝ, Real.exp (-τ * (∑ k : Fin q_j, (u k) ^ 2) / 2) ≤ 1 := by
        intro u; rw [Real.exp_le_one_iff]
        have hsum_nn : 0 ≤ ∑ k : Fin q_j, (u k) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        nlinarith
      have hconst_int : IntegrableOn (fun _ : Fin q_j → ℝ ↦ τ ^ ((q_j : ℝ) / 2)) box :=
        integrableOn_const (by rw [hvol_box]; exact ENNReal.ofReal_ne_top)
      have hφ_int : IntegrableOn
          (fun u : Fin q_j → ℝ ↦ τ ^ ((q_j : ℝ) / 2) *
            Real.exp (-τ * (∑ k : Fin q_j, (u k) ^ 2) / 2)) box := by
        refine hconst_int.mono'
          (by fun_prop : Measurable fun u : Fin q_j → ℝ ↦
            τ ^ ((q_j : ℝ) / 2) *
              Real.exp (-τ * (∑ k : Fin q_j, (u k) ^ 2) / 2)).aestronglyMeasurable
          (ae_restrict_of_forall_mem hbox_meas fun u _ ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hτ.le _) (Real.exp_nonneg _))]
        exact mul_le_of_le_one_right (Real.rpow_nonneg hτ.le _) (hexp_le u)
      calc
        I τ = ∫ u in box, τ ^ ((q_j : ℝ) / 2) * Real.exp (-τ * (∑ k : Fin q_j, (u k) ^ 2) / 2) :=
          integral_indicator hbox_meas
        _ ≤ ∫ _ in box, τ ^ ((q_j : ℝ) / 2) :=
          setIntegral_mono_on hφ_int hconst_int hbox_meas fun u _ ↦
            mul_le_of_le_one_right (Real.rpow_nonneg hτ.le _) (hexp_le u)
        _ = 2 ^ q_j * R ^ q_j * τ ^ ((q_j : ℝ) / 2) := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, hvol_box,
            ENNReal.toReal_ofReal (by positivity), mul_pow]
    have hI_bound2 : ∀ τ : ℝ, 0 < τ → I τ ≤ (2 * Real.pi) ^ ((q_j : ℝ) / 2) := by
      intro τ hτ
      let φ : (Fin q_j → ℝ) → ℝ := fun u ↦
        τ ^ ((q_j : ℝ) / 2) * Real.exp (-τ * (∑ k : Fin q_j, (u k) ^ 2) / 2)
      have hφ_eq : φ = fun u : Fin q_j → ℝ ↦
          τ ^ ((q_j : ℝ) / 2) * ∏ k : Fin q_j, Real.exp (-(τ / 2) * (u k) ^ 2) := by
        ext u; simp only [φ]; congr 1
        rw [← Real.exp_sum]; congr 1; rw [Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      have hφ_int : Integrable φ := by
        rw [hφ_eq]
        exact (Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq (by linarith)).const_mul _
      calc
        I τ ≤ ∫ u : Fin q_j → ℝ, φ u :=
          integral_mono (hφ_int.indicator hbox_meas) hφ_int fun u ↦
            Set.indicator_le_self' (fun u _ ↦
              mul_nonneg (Real.rpow_nonneg hτ.le _) (Real.exp_nonneg _)) u
        _ = τ ^ ((q_j : ℝ) / 2) * (√(Real.pi / (τ / 2))) ^ q_j := by
          rw [hφ_eq, integral_const_mul,
            integral_fintype_prod_volume_eq_pow (f := fun t : ℝ ↦ Real.exp (-(τ / 2) * t ^ 2)),
            Fintype.card_fin, integral_gaussian (τ / 2)]
        _ = (2 * Real.pi) ^ ((q_j : ℝ) / 2) := by
          rw [show Real.pi / (τ / 2) = 2 * Real.pi / τ by ring, Real.sqrt_eq_rpow,
            ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            Real.div_rpow (by positivity) hτ.le,
            show (1 / 2 : ℝ) * (q_j : ℝ) = (q_j : ℝ) / 2 by ring,
            mul_div_assoc', mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hτ _).ne']
    let τ₀ : ℝ := R ^ (-2 : ℝ)
    have hτ₀_pos : 0 < τ₀ := Real.rpow_pos_of_pos hR_pos _
    have hpart1 :
        (∫⁻ τ in Set.Ioc (0 : ℝ) τ₀, ENNReal.ofReal (τ ^ (a_j - 1) * I τ)) ≤
          ENNReal.ofReal ((2 ^ q_j / (a_j + (q_j : ℝ) / 2)) * R ^ (-2 * a_j)) := by
      have hdom : IntegrableOn (fun τ : ℝ ↦ 2 ^ q_j * R ^ q_j * τ ^ (a_j + (q_j : ℝ) / 2 - 1))
          (Set.Ioc 0 τ₀) := by
        rw [integrableOn_Ioc_iff_integrableOn_Ioo]
        exact ((intervalIntegral.integrableOn_Ioo_rpow_iff hτ₀_pos).mpr
          (by linarith)).const_mul _
      refine (setLIntegral_ofReal_le_of_le_rpow measurableSet_Ioc hdom
        (fun τ hτ ↦ mul_nonneg (by positivity) (Real.rpow_nonneg hτ.1.le _))
        fun τ hτ ↦ ?_).trans_eq ?_
      · calc
          τ ^ (a_j - 1) * I τ ≤ τ ^ (a_j - 1) * (2 ^ q_j * R ^ q_j * τ ^ ((q_j : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left (hI_bound1 τ hτ.1) (Real.rpow_nonneg hτ.1.le _)
          _ = 2 ^ q_j * R ^ q_j * τ ^ (a_j + (q_j : ℝ) / 2 - 1) := by
            rw [mul_left_comm, ← Real.rpow_add hτ.1]; congr 2; ring
      · congr 1
        rw [← intervalIntegral.integral_of_le hτ₀_pos.le, intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero]
        have hτ₀_pow : τ₀ ^ (a_j + (q_j : ℝ) / 2 - 1 + 1) = R ^ (-2 * a_j - (q_j : ℝ)) := by
          dsimp [τ₀]; rw [← Real.rpow_mul hR_pos.le]; congr 1; ring
        have hR_comb : R ^ q_j * R ^ (-2 * a_j - (q_j : ℝ)) = R ^ (-2 * a_j) := by
          rw [← Real.rpow_natCast R q_j, ← Real.rpow_add hR_pos]; congr 1; ring
        rw [hτ₀_pow, show a_j + (q_j : ℝ) / 2 - 1 + 1 = a_j + (q_j : ℝ) / 2 by ring]
        calc
          2 ^ q_j * R ^ q_j * (R ^ (-2 * a_j - (q_j : ℝ)) / (a_j + (q_j : ℝ) / 2))
              = (2 ^ q_j / (a_j + (q_j : ℝ) / 2)) * (R ^ q_j * R ^ (-2 * a_j - (q_j : ℝ))) := by
            ring
          _ = (2 ^ q_j / (a_j + (q_j : ℝ) / 2)) * R ^ (-2 * a_j) := by rw [hR_comb]
    have hpart2 :
        (∫⁻ τ in Set.Ioi τ₀, ENNReal.ofReal (τ ^ (a_j - 1) * I τ)) ≤
          ENNReal.ofReal (((2 * Real.pi) ^ ((q_j : ℝ) / 2) / (-a_j)) * R ^ (-2 * a_j)) := by
      have hdom : IntegrableOn (fun τ : ℝ ↦ (2 * Real.pi) ^ ((q_j : ℝ) / 2) * τ ^ (a_j - 1))
          (Set.Ioi τ₀) :=
        (integrableOn_Ioi_rpow_of_lt (a := a_j - 1) (by linarith) hτ₀_pos).const_mul _
      refine (setLIntegral_ofReal_le_of_le_rpow measurableSet_Ioi hdom
        (fun τ hτ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (Real.rpow_nonneg (hτ₀_pos.trans hτ).le _))
        fun τ hτ ↦ ?_).trans_eq ?_
      · rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hI_bound2 τ (hτ₀_pos.trans hτ))
          (Real.rpow_nonneg (hτ₀_pos.trans hτ).le _)
      · congr 1
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hτ₀_pos]
        have hτ₀_pow : τ₀ ^ (a_j - 1 + 1) = R ^ (-2 * a_j) := by
          dsimp [τ₀]; rw [← Real.rpow_mul hR_pos.le]; congr 1; ring
        rw [hτ₀_pow, show a_j - 1 + 1 = a_j by ring]; ring
    rw [← Set.Ioc_union_Ioi_eq_Ioi hτ₀_pos.le,
      lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same]
    refine (add_le_add hpart1 hpart2).trans_eq ?_
    rw [← ENNReal.ofReal_add (mul_nonneg (div_nonneg (by positivity) (by linarith))
        (Real.rpow_nonneg hR_pos.le _))
      (mul_nonneg (div_nonneg (Real.rpow_nonneg (by positivity) _) (by linarith))
        (Real.rpow_nonneg hR_pos.le _))]
    congr 1; ring
  · have : Nonempty (Fin q_j) := ⟨⟨0, hq⟩⟩
    have hbox_zero : Set.pi Set.univ (fun _ : Fin q_j ↦ Set.Icc (-(0 : ℝ)) 0) = {0} := by
      ext u; simp [Set.mem_pi, funext_iff]
    have hzero_int : ∀ τ : ℝ,
        (∫ u : Fin q_j → ℝ,
          (Set.pi Set.univ (fun _ : Fin q_j ↦ Set.Icc (-(0 : ℝ)) 0)).indicator
            (fun u ↦ τ ^ ((q_j : ℝ) / 2) * Real.exp (-τ * (∑ k : Fin q_j, (u k) ^ 2) / 2)) u) =
          0 := fun τ ↦ by
      rw [hbox_zero, integral_indicator (measurableSet_singleton 0), setIntegral_measure_zero]
      exact measure_singleton 0
    simp only [hzero_int, mul_zero, ENNReal.ofReal_zero, lintegral_zero, zero_le]

end ConvexAndIntegrals

end Papers.arxiv_2302_00665
