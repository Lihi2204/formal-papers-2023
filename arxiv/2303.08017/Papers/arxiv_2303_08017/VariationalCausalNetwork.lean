module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christo Kurisummoottil Thomas and Walid Saad, "Reliable Beamforming at Terahertz Bands: Are Causal
Representations the Way Forward?", arXiv:2303.08017 (v1), https://arxiv.org/abs/2303.08017v1.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.LinearAlgebra.Matrix.Spark
public import PaperLib.Probability.GraphicalModel.BayesianNetwork
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Proposed Variational Causal Network (VCN) for Beamforming and Causality Dynamics

Formalizes Sections 3.3–3.6 of C. K. Thomas and W. Saad, *"Reliable Beamforming at Terahertz
Bands: Are Causal Representations the Way Forward?"* (`arXiv:2303.08017v1`) under standard Lean
axioms: generative trajectory factorization and integral marginal (Eq. (14)), mean-field factored
variational posterior, variational ELBO on canonical `InformationTheory.discreteKLDiv` (Eq. (15)),
causal graphical models (CGMs) and interventional factorizations over canonical `Digraph` and
`ProbabilityTheory.bayesianJointDist`, DFT beamforming codebook $\mathcal{C}$ on canonical
`Matrix.dftMatrix`, Hadamard-masked interventional causal state and beamformer transitions
(Eqs. (12)–(13)), and the sparsity-regularized multi-environment training objective (Eq. (16)) on
canonical `Real.sigmoid`.

## Main declarations

- `Papers.arxiv_2303_08017.vcnStepUserFactor`, `Papers.arxiv_2303_08017.vcnGenerativeIntegrand`,
  `Papers.arxiv_2303_08017.log_vcnGenerativeIntegrand`,
  `Papers.arxiv_2303_08017.vcnGenerativeMarginal`,
  `Papers.arxiv_2303_08017.vcnGenerativeMarginal_nonneg`: Eq. (14) generative factorization,
  additive log-likelihood decomposition, and Bochner-integral marginal.
- `Papers.arxiv_2303_08017.factoredVariationalPosterior`,
  `Papers.arxiv_2303_08017.sum_factoredVariationalPosterior_eq_one`,
  `Papers.arxiv_2303_08017.discreteKLDiv_factoredVariationalPosterior`: mean-field factored
  posterior, normalization, and additivity of `InformationTheory.discreteKLDiv`.
- `Papers.arxiv_2303_08017.singleStepElbo`, `Papers.arxiv_2303_08017.vcnElbo`,
  `Papers.arxiv_2303_08017.singleStepElbo_eq_log_marginal_sub_kl`,
  `Papers.arxiv_2303_08017.singleStepElbo_le_log_marginal`,
  `Papers.arxiv_2303_08017.singleStepElbo_eq_log_marginal_of_eq_posterior`,
  `Papers.arxiv_2303_08017.vcnElbo_le_sum_log_marginal`: Eq. (15) ELBO,
  log-marginal minus posterior-KL decomposition, and single-step and multi-step variational
  lower bounds.
- `Papers.arxiv_2303_08017.cgmObservationalJoint`,
  `Papers.arxiv_2303_08017.isProbDist_cgmObservationalJoint`,
  `Papers.arxiv_2303_08017.sum_cgmObservationalJoint_eq_one`,
  `Papers.arxiv_2303_08017.cgmInterventionalJoint`,
  `Papers.arxiv_2303_08017.cgmInterventionalJoint_eq_bayesianJointDist`,
  `Papers.arxiv_2303_08017.isProbDist_cgmInterventionalJoint`,
  `Papers.arxiv_2303_08017.sum_cgmInterventionalJoint_eq_one`,
  `Papers.arxiv_2303_08017.exists_nontrivial_cgm_dag_witness`: observational and interventional
  CGM factorizations grounded on `Digraph` and `ProbabilityTheory.bayesianJointDist`, with DAG
  normalization via `ProbabilityTheory.isProbDist_bayesianJointDist`.
- `Papers.arxiv_2303_08017.maskedCausalParent`,
  `Papers.arxiv_2303_08017.maskedCausalParent_congr_parents`,
  `Papers.arxiv_2303_08017.causalStateObsTransition`,
  `Papers.arxiv_2303_08017.causalStateIntervTransition`,
  `Papers.arxiv_2303_08017.dftCodebookMatrix`,
  `Papers.arxiv_2303_08017.sum_normSq_dftCodebookMatrix_col`,
  `Papers.arxiv_2303_08017.bfInterventionMask`, `Papers.arxiv_2303_08017.maskedBeamformer`,
  `Papers.arxiv_2303_08017.beamformerIntervTransition`: DFT beamforming codebook $\mathcal{C}$
  (`Matrix.dftMatrix`) and Eqs. (12)–(13) (`eq_ztrans`, `eq_Vk_CGm`).
- `Papers.arxiv_2303_08017.expectedGraphEdgeCount`,
  `Papers.arxiv_2303_08017.expectedIntervMaskCount`,
  `Papers.arxiv_2303_08017.vcnTrainingObjective`,
  `Papers.arxiv_2303_08017.vcnTrainingObjective_strictAnti_graphCard`,
  `Papers.arxiv_2303_08017.vcnTrainingObjective_strictAnti_intervCard`: Eq. (16) `Real.sigmoid`
  graph edge and intervention mask parameterization and sparsity-regularized multi-environment
  objective.

## Formalization notes

- In Eqs. (12)–(13) (`eq_ztrans`, `eq_Vk_CGm`, lines 492, 497) and line 547, $\prod_{i \neq I}^d$
  is shorthand for $\prod_{i \notin \mathcal{I}}$. Exponents $R_{ki}$ (resp. $Q_{ki}$) sit on
  non-intervened factors and $1 - R_{ki}$ (resp. $1 - Q_{ki}$) on intervened factors, so reduction
  to `cgmInterventionalJoint` uses $R_{ki} = 1$ ($i \notin \mathcal{I}$) and $R_{ki} = 0$
  ($i \in \mathcal{I}$) (`Papers.arxiv_2303_08017.causalStateIntervTransition_of_binary_mask`,
  `Papers.arxiv_2303_08017.beamformerIntervTransition_of_binary_mask`).
-/

public section

namespace Papers.arxiv_2303_08017

open Matrix MeasureTheory

/-! ### Generative trajectory factorization and factored variational posterior — Equation (14) -/

section GenerativeModelAndVariationalPosterior

/-- Single-step per-user generative likelihood factor inside the integrand of Eq. (14):
$p_{\boldsymbol{\theta}}(\boldsymbol{x}_k^t \mid \boldsymbol{z}_k^t)\,
p_{\boldsymbol{\theta}}(\boldsymbol{z}_k^t \mid \boldsymbol{z}_k^{t-1})\,
p_{\boldsymbol{\theta}}(\boldsymbol{y}_k^t \mid \mathcal{Z}^t, \mathcal{V}^t,
\boldsymbol{H}_k^t)\,
p_{\boldsymbol{\theta}}(\boldsymbol{V}_k^t \mid \boldsymbol{V}_k^{t-1},
\boldsymbol{H}_k^{0:t-1})$. -/
def vcnStepUserFactor (pXGivenZ pZTrans pYGivenZVH pVTrans : ℝ) : ℝ :=
  pXGivenZ * pZTrans * pYGivenZVH * pVTrans

theorem vcnStepUserFactor_def (pXGivenZ pZTrans pYGivenZVH pVTrans : ℝ) :
    vcnStepUserFactor pXGivenZ pZTrans pYGivenZVH pVTrans =
      pXGivenZ * pZTrans * pYGivenZVH * pVTrans := by rfl

/-- Nonnegativity of `vcnStepUserFactor` under nonnegative conditional factors. -/
theorem vcnStepUserFactor_nonneg {pXGivenZ pZTrans pYGivenZVH pVTrans : ℝ}
    (hX : 0 ≤ pXGivenZ) (hZ : 0 ≤ pZTrans) (hY : 0 ≤ pYGivenZVH) (hV : 0 ≤ pVTrans) :
    0 ≤ vcnStepUserFactor pXGivenZ pZTrans pYGivenZVH pVTrans := by
  rw [vcnStepUserFactor_def]
  exact mul_nonneg (mul_nonneg (mul_nonneg hX hZ) hY) hV

/-- Strict positivity of `vcnStepUserFactor` under strictly positive conditional factors. -/
theorem vcnStepUserFactor_pos {pXGivenZ pZTrans pYGivenZVH pVTrans : ℝ}
    (hX : 0 < pXGivenZ) (hZ : 0 < pZTrans) (hY : 0 < pYGivenZVH) (hV : 0 < pVTrans) :
    0 < vcnStepUserFactor pXGivenZ pZTrans pYGivenZVH pVTrans := by
  rw [vcnStepUserFactor_def]
  exact mul_pos (mul_pos (mul_pos hX hZ) hY) hV

/-- Additive log-likelihood decomposition of a strictly positive per-step per-user factor. -/
theorem log_vcnStepUserFactor {pXGivenZ pZTrans pYGivenZVH pVTrans : ℝ}
    (hX : 0 < pXGivenZ) (hZ : 0 < pZTrans) (hY : 0 < pYGivenZVH) (hV : 0 < pVTrans) :
    Real.log (vcnStepUserFactor pXGivenZ pZTrans pYGivenZVH pVTrans) =
      Real.log pXGivenZ + Real.log pZTrans + Real.log pYGivenZVH + Real.log pVTrans := by
  rw [vcnStepUserFactor_def, Real.log_mul (mul_pos (mul_pos hX hZ) hY).ne' hV.ne',
    Real.log_mul (mul_pos hX hZ).ne' hY.ne', Real.log_mul hX.ne' hZ.ne']

variable {τ κ : Type*}

/-- Complete multi-step multi-user trajectory generative integrand (Eq. (14)) across time steps
$t \in \tau$ and users $k \in \kappa$. -/
def vcnGenerativeIntegrand [Fintype τ] [Fintype κ]
    (pXGivenZ pZTrans pYGivenZVH pVTrans : τ → κ → ℝ) : ℝ :=
  ∏ t : τ, ∏ k : κ,
    vcnStepUserFactor (pXGivenZ t k) (pZTrans t k) (pYGivenZVH t k) (pVTrans t k)

theorem vcnGenerativeIntegrand_def [Fintype τ] [Fintype κ]
    (pXGivenZ pZTrans pYGivenZVH pVTrans : τ → κ → ℝ) :
    vcnGenerativeIntegrand pXGivenZ pZTrans pYGivenZVH pVTrans =
      ∏ t : τ, ∏ k : κ,
        vcnStepUserFactor (pXGivenZ t k) (pZTrans t k) (pYGivenZVH t k) (pVTrans t k) := by rfl

/-- Nonnegativity of `vcnGenerativeIntegrand` under nonnegative conditional densities. -/
theorem vcnGenerativeIntegrand_nonneg [Fintype τ] [Fintype κ]
    {pXGivenZ pZTrans pYGivenZVH pVTrans : τ → κ → ℝ}
    (hX : ∀ t k, 0 ≤ pXGivenZ t k) (hZ : ∀ t k, 0 ≤ pZTrans t k)
    (hY : ∀ t k, 0 ≤ pYGivenZVH t k) (hV : ∀ t k, 0 ≤ pVTrans t k) :
    0 ≤ vcnGenerativeIntegrand pXGivenZ pZTrans pYGivenZVH pVTrans := by
  rw [vcnGenerativeIntegrand_def]
  exact Finset.prod_nonneg fun t _ ↦ Finset.prod_nonneg fun k _ ↦
    vcnStepUserFactor_nonneg (hX t k) (hZ t k) (hY t k) (hV t k)

/-- Strict positivity of `vcnGenerativeIntegrand` under strictly positive conditional densities. -/
theorem vcnGenerativeIntegrand_pos [Fintype τ] [Fintype κ]
    {pXGivenZ pZTrans pYGivenZVH pVTrans : τ → κ → ℝ}
    (hX : ∀ t k, 0 < pXGivenZ t k) (hZ : ∀ t k, 0 < pZTrans t k)
    (hY : ∀ t k, 0 < pYGivenZVH t k) (hV : ∀ t k, 0 < pVTrans t k) :
    0 < vcnGenerativeIntegrand pXGivenZ pZTrans pYGivenZVH pVTrans := by
  rw [vcnGenerativeIntegrand_def]
  exact Finset.prod_pos fun t _ ↦ Finset.prod_pos fun k _ ↦
    vcnStepUserFactor_pos (hX t k) (hZ t k) (hY t k) (hV t k)

/-- **Additive log-likelihood decomposition of the VCN generative integrand** (Eq. (14)). -/
theorem log_vcnGenerativeIntegrand [Fintype τ] [Fintype κ]
    {pXGivenZ pZTrans pYGivenZVH pVTrans : τ → κ → ℝ}
    (hX : ∀ t k, 0 < pXGivenZ t k) (hZ : ∀ t k, 0 < pZTrans t k)
    (hY : ∀ t k, 0 < pYGivenZVH t k) (hV : ∀ t k, 0 < pVTrans t k) :
    Real.log (vcnGenerativeIntegrand pXGivenZ pZTrans pYGivenZVH pVTrans) =
      ∑ t : τ, ∑ k : κ,
        (Real.log (pXGivenZ t k) + Real.log (pZTrans t k) +
          Real.log (pYGivenZVH t k) + Real.log (pVTrans t k)) := by
  rw [vcnGenerativeIntegrand_def, Real.log_prod]
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Real.log_prod]
    · exact Finset.sum_congr rfl fun k _ ↦ log_vcnStepUserFactor (hX t k) (hZ t k) (hY t k) (hV t k)
    · exact fun k _ ↦ (vcnStepUserFactor_pos (hX t k) (hZ t k) (hY t k) (hV t k)).ne'
  · exact fun t _ ↦ (Finset.prod_pos fun k _ ↦
      vcnStepUserFactor_pos (hX t k) (hZ t k) (hY t k) (hV t k)).ne'

/-- Marginal observation-and-beamformer generative density (Eq. (14)) obtained by integrating the
trajectory integrand over the latent channel and causal-state measure $\mu$ on $\Omega$. -/
noncomputable def vcnGenerativeMarginal {Ω : Type*} [MeasurableSpace Ω] [Fintype τ] [Fintype κ]
    (μ : Measure Ω) (pXGivenZ pZTrans pYGivenZVH pVTrans : Ω → τ → κ → ℝ) : ℝ :=
  ∫ ω, vcnGenerativeIntegrand (pXGivenZ ω) (pZTrans ω) (pYGivenZVH ω) (pVTrans ω) ∂μ

theorem vcnGenerativeMarginal_def {Ω : Type*} [MeasurableSpace Ω] [Fintype τ] [Fintype κ]
    (μ : Measure Ω) (pXGivenZ pZTrans pYGivenZVH pVTrans : Ω → τ → κ → ℝ) :
    vcnGenerativeMarginal μ pXGivenZ pZTrans pYGivenZVH pVTrans =
      ∫ ω, vcnGenerativeIntegrand (pXGivenZ ω) (pZTrans ω) (pYGivenZVH ω) (pVTrans ω) ∂μ := by rfl

/-- Nonnegativity of `vcnGenerativeMarginal` via `MeasureTheory.integral_nonneg`. -/
theorem vcnGenerativeMarginal_nonneg {Ω : Type*} [MeasurableSpace Ω] [Fintype τ] [Fintype κ]
    (μ : Measure Ω) {pXGivenZ pZTrans pYGivenZVH pVTrans : Ω → τ → κ → ℝ}
    (hX : ∀ ω t k, 0 ≤ pXGivenZ ω t k) (hZ : ∀ ω t k, 0 ≤ pZTrans ω t k)
    (hY : ∀ ω t k, 0 ≤ pYGivenZVH ω t k) (hV : ∀ ω t k, 0 ≤ pVTrans ω t k) :
    0 ≤ vcnGenerativeMarginal μ pXGivenZ pZTrans pYGivenZVH pVTrans := by
  rw [vcnGenerativeMarginal_def]
  exact MeasureTheory.integral_nonneg fun ω ↦
    vcnGenerativeIntegrand_nonneg (hX ω) (hZ ω) (hY ω) (hV ω)

variable {α β : Type*}

/-- Mean-field factored variational posterior
$q_{\boldsymbol{\phi}}(\boldsymbol{z}_k^t, \boldsymbol{V}_k^t \mid \mathcal{H}^{0:t-1},
\mathcal{Z}^{0:t-1}) = q_{\boldsymbol{\phi}}(\boldsymbol{z}_k^t \mid \boldsymbol{Z}_k^{0:t-1})\,
q_{\boldsymbol{\phi}}(\boldsymbol{V}_k^t \mid \mathcal{H}^{0:t-1}, \mathcal{Z}^{0:t-1})$. -/
def factoredVariationalPosterior (qZ : α → ℝ) (qV : β → ℝ) (zv : α × β) : ℝ :=
  qZ zv.1 * qV zv.2

theorem factoredVariationalPosterior_def (qZ : α → ℝ) (qV : β → ℝ) :
    factoredVariationalPosterior qZ qV = fun zv ↦ qZ zv.1 * qV zv.2 := by rfl

@[simp, grind =]
theorem factoredVariationalPosterior_apply (qZ : α → ℝ) (qV : β → ℝ) (zv : α × β) :
    factoredVariationalPosterior qZ qV zv = qZ zv.1 * qV zv.2 := by rfl

/-- Nonnegativity of `factoredVariationalPosterior` under nonnegative marginal factors. -/
theorem factoredVariationalPosterior_nonneg {qZ : α → ℝ} {qV : β → ℝ}
    (hZ : ∀ z, 0 ≤ qZ z) (hV : ∀ v, 0 ≤ qV v) (zv : α × β) :
    0 ≤ factoredVariationalPosterior qZ qV zv := by
  rw [factoredVariationalPosterior_apply]; exact mul_nonneg (hZ zv.1) (hV zv.2)

/-- Strict positivity of `factoredVariationalPosterior` under strictly positive marginals. -/
theorem factoredVariationalPosterior_pos {qZ : α → ℝ} {qV : β → ℝ}
    (hZ : ∀ z, 0 < qZ z) (hV : ∀ v, 0 < qV v) (zv : α × β) :
    0 < factoredVariationalPosterior qZ qV zv := by
  rw [factoredVariationalPosterior_apply]; exact mul_pos (hZ zv.1) (hV zv.2)

/-- Total mass of `factoredVariationalPosterior` equals the product of the marginal sums. -/
theorem sum_factoredVariationalPosterior [Fintype α] [Fintype β]
    (qZ : α → ℝ) (qV : β → ℝ) :
    (∑ zv : α × β, factoredVariationalPosterior qZ qV zv) =
      (∑ z : α, qZ z) * (∑ v : β, qV v) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  exact Finset.sum_congr rfl fun z _ ↦ by simp [← Finset.mul_sum]

/-- Normalized marginals `qZ` and `qV` produce a normalized factored joint posterior. -/
theorem sum_factoredVariationalPosterior_eq_one [Fintype α] [Fintype β]
    {qZ : α → ℝ} {qV : β → ℝ}
    (hZ : ∑ z : α, qZ z = 1) (hV : ∑ v : β, qV v = 1) :
    ∑ zv : α × β, factoredVariationalPosterior qZ qV zv = 1 := by
  rw [sum_factoredVariationalPosterior, hZ, hV, mul_one]

/-- Marginalizing `factoredVariationalPosterior` over the beamformer recovers `qZ`. -/
theorem sum_snd_factoredVariationalPosterior [Fintype β]
    (qZ : α → ℝ) {qV : β → ℝ} (hV : ∑ v : β, qV v = 1) (z : α) :
    (∑ v : β, factoredVariationalPosterior qZ qV (z, v)) = qZ z := by
  simp [← Finset.mul_sum, hV]

/-- Marginalizing `factoredVariationalPosterior` over the causal state recovers `qV`. -/
theorem sum_fst_factoredVariationalPosterior [Fintype α]
    {qZ : α → ℝ} (hZ : ∑ z : α, qZ z = 1) (qV : β → ℝ) (v : β) :
    (∑ z : α, factoredVariationalPosterior qZ qV (z, v)) = qV v := by
  simp [← Finset.sum_mul, hZ]

end GenerativeModelAndVariationalPosterior

/-! ### Variational Evidence Lower Bound (ELBO) — Equation (15) -/

section EvidenceLowerBound

variable {ξ : Type*}

/-- **KL divergence additivity on factored variational distributions**: under $q(z, v) =
q_Z(z) q_V(v)$ and $p(z, v) = p_Z(z) p_V(v)$, `InformationTheory.discreteKLDiv` decomposes as
$\mathrm{KL}(q_Z \,\|\, p_Z) + \mathrm{KL}(q_V \,\|\, p_V)$. -/
theorem discreteKLDiv_factoredVariationalPosterior {α β : Type*} [Fintype α] [Fintype β]
    {qZ pZ : α → ℝ} {qV pV : β → ℝ}
    (hqZ : ∀ z, 0 < qZ z) (hqV : ∀ v, 0 < qV v)
    (hpZ : ∀ z, 0 < pZ z) (hpV : ∀ v, 0 < pV v)
    (hsumZ : ∑ z : α, qZ z = 1) (hsumV : ∑ v : β, qV v = 1) :
    InformationTheory.discreteKLDiv
        (factoredVariationalPosterior qZ qV)
        (factoredVariationalPosterior pZ pV) =
      InformationTheory.discreteKLDiv qZ pZ + InformationTheory.discreteKLDiv qV pV := by
  rw [InformationTheory.discreteKLDiv_eq_sum, Fintype.sum_prod_type]
  have hInner : ∀ z : α,
      (∑ v : β, factoredVariationalPosterior qZ qV (z, v) *
        Real.log (factoredVariationalPosterior qZ qV (z, v) /
          factoredVariationalPosterior pZ pV (z, v))) =
        qZ z * Real.log (qZ z / pZ z) + qZ z * InformationTheory.discreteKLDiv qV pV := by
    intro z
    have hPoint : ∀ v : β,
        factoredVariationalPosterior qZ qV (z, v) *
          Real.log (factoredVariationalPosterior qZ qV (z, v) /
            factoredVariationalPosterior pZ pV (z, v)) =
          (qZ z * Real.log (qZ z / pZ z)) * qV v + qZ z * (qV v * Real.log (qV v / pV v)) := by
      intro v
      simp only [factoredVariationalPosterior_apply]
      rw [mul_div_mul_comm,
        Real.log_mul (div_pos (hqZ z) (hpZ z)).ne' (div_pos (hqV v) (hpV v)).ne']
      ring
    simp_rw [hPoint]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsumV, mul_one,
      InformationTheory.discreteKLDiv_eq_sum]
  simp_rw [hInner]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsumZ, one_mul,
    ← InformationTheory.discreteKLDiv_eq_sum]

/-- Single-step per-user variational ELBO (Eq. (15)):
$B_{t,k}(q, p_{\mathrm{prior}}, \ell) = \mathbb{E}_q[\ell(\xi)] -
\mathrm{KL}(q \,\|\, p_{\mathrm{prior}})$. -/
noncomputable def singleStepElbo [Fintype ξ] (q pPrior logLik : ξ → ℝ) : ℝ :=
  (∑ x : ξ, q x * logLik x) - InformationTheory.discreteKLDiv q pPrior

theorem singleStepElbo_def [Fintype ξ] (q pPrior logLik : ξ → ℝ) :
    singleStepElbo q pPrior logLik =
      (∑ x : ξ, q x * logLik x) - InformationTheory.discreteKLDiv q pPrior := by rfl

/-- Multi-step multi-user variational ELBO $B(\boldsymbol{\theta}, \boldsymbol{\phi})$ summed over
time steps $t \in \tau$ and users $k \in \kappa$ (Eq. (15)). -/
noncomputable def vcnElbo {τ κ : Type*} [Fintype τ] [Fintype κ] [Fintype ξ]
    (q pPrior logLik : τ → κ → ξ → ℝ) : ℝ :=
  ∑ t : τ, ∑ k : κ, singleStepElbo (q t k) (pPrior t k) (logLik t k)

theorem vcnElbo_def {τ κ : Type*} [Fintype τ] [Fintype κ] [Fintype ξ]
    (q pPrior logLik : τ → κ → ξ → ℝ) :
    vcnElbo q pPrior logLik =
      ∑ t : τ, ∑ k : κ, singleStepElbo (q t k) (pPrior t k) (logLik t k) := by rfl

/-- **Exact Variational ELBO Decomposition Identity**: for Bayes posterior
$p_{\mathrm{post}}(x) = p_{\mathrm{prior}}(x) e^{\ell(x)} / p_{\mathrm{marg}}$, the ELBO equals
$\log p_{\mathrm{marg}} - \mathrm{KL}(q \,\|\, p_{\mathrm{post}})$. -/
theorem singleStepElbo_eq_log_marginal_sub_kl [Fintype ξ]
    {q pPrior logLik pPost : ξ → ℝ} {pMarginal : ℝ}
    (hq : ∀ x, 0 < q x) (hsum_q : ∑ x : ξ, q x = 1)
    (hpPrior : ∀ x, 0 < pPrior x) (hpMarginal : 0 < pMarginal)
    (hpPost : ∀ x, pPost x = (pPrior x * Real.exp (logLik x)) / pMarginal) :
    singleStepElbo q pPrior logLik =
      Real.log pMarginal - InformationTheory.discreteKLDiv q pPost := by
  have hTerm : ∀ x : ξ, q x * Real.log (q x / pPost x) =
      q x * Real.log (q x / pPrior x) + q x * Real.log pMarginal - q x * logLik x := by
    intro x
    have hEx : 0 < Real.exp (logLik x) := Real.exp_pos (logLik x)
    have hDiv : q x / pPost x = (q x / pPrior x) * (pMarginal / Real.exp (logLik x)) := by
      rw [hpPost x]; field_simp [(hpPrior x).ne', hEx.ne', hpMarginal.ne']
    have hLog : Real.log (q x / pPost x) =
        Real.log (q x / pPrior x) + Real.log pMarginal - logLik x := by
      rw [hDiv, Real.log_mul (div_pos (hq x) (hpPrior x)).ne' (div_pos hpMarginal hEx).ne',
        Real.log_div hpMarginal.ne' hEx.ne', Real.log_exp]
      ring
    rw [hLog]; ring
  have hKL : InformationTheory.discreteKLDiv q pPost =
      InformationTheory.discreteKLDiv q pPrior + Real.log pMarginal -
        ∑ x : ξ, q x * logLik x := by
    rw [InformationTheory.discreteKLDiv_eq_sum]
    simp_rw [hTerm]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_q, one_mul,
      InformationTheory.discreteKLDiv_eq_sum]
  rw [singleStepElbo_def]; linarith

/-- **Fundamental Variational Evidence Lower Bound Theorem** (Eq. (15)):
for any strictly positive normalized variational distribution $q$, the ELBO is bounded above by the
log marginal evidence $\log \sum_x p_{\mathrm{prior}}(x) e^{\ell(x)}$. -/
theorem singleStepElbo_le_log_marginal [Fintype ξ]
    {q pPrior logLik : ξ → ℝ} {pMarginal : ℝ}
    (hq : ∀ x, 0 < q x) (hsum_q : ∑ x : ξ, q x = 1)
    (hpPrior : ∀ x, 0 < pPrior x)
    (hpMarginal : pMarginal = ∑ x : ξ, pPrior x * Real.exp (logLik x)) :
    singleStepElbo q pPrior logLik ≤ Real.log pMarginal := by
  have hNonempty : Nonempty ξ := by
    by_contra hEmpty
    rw [not_nonempty_iff] at hEmpty
    have hZero : (∑ x : ξ, q x) = 0 := Finset.sum_of_isEmpty _
    linarith
  have hpMargPos : 0 < pMarginal := by
    rw [hpMarginal]
    exact Finset.sum_pos (fun x _ ↦ mul_pos (hpPrior x) (Real.exp_pos (logLik x)))
      Finset.univ_nonempty
  let pPost : ξ → ℝ := fun x ↦ (pPrior x * Real.exp (logLik x)) / pMarginal
  have hpPostPos : ∀ x, 0 < pPost x := fun x ↦
    div_pos (mul_pos (hpPrior x) (Real.exp_pos (logLik x))) hpMargPos
  have hsumPost : ∑ x : ξ, pPost x = 1 := by
    dsimp [pPost]
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← hpMarginal]
    exact mul_inv_cancel₀ hpMargPos.ne'
  have hDecomp := singleStepElbo_eq_log_marginal_sub_kl (logLik := logLik) (pPost := pPost)
    hq hsum_q hpPrior hpMargPos (fun _ ↦ rfl)
  have hKLNonneg : 0 ≤ InformationTheory.discreteKLDiv q pPost :=
    InformationTheory.discreteKLDiv_nonneg (fun x ↦ (hq x).le) (fun x ↦ (hpPostPos x).le)
      hsum_q hsumPost (fun x hx ↦ absurd hx (hpPostPos x).ne')
  linarith

/-- The ELBO attains $\log p_{\mathrm{marg}}$ when $q$ equals the exact Bayes posterior. -/
theorem singleStepElbo_eq_log_marginal_of_eq_posterior [Fintype ξ]
    {q pPrior logLik : ξ → ℝ} {pMarginal : ℝ}
    (hq : ∀ x, 0 < q x) (hsum_q : ∑ x : ξ, q x = 1)
    (hpPrior : ∀ x, 0 < pPrior x) (hpMarginal : 0 < pMarginal)
    (hEqPost : ∀ x, q x = (pPrior x * Real.exp (logLik x)) / pMarginal) :
    singleStepElbo q pPrior logLik = Real.log pMarginal := by
  rw [singleStepElbo_eq_log_marginal_sub_kl hq hsum_q hpPrior hpMarginal hEqPost,
    InformationTheory.discreteKLDiv_self, sub_zero]

/-- **Multi-Step Multi-User Variational Evidence Lower Bound** (Eq. (15)):
summing `singleStepElbo_le_log_marginal` over all time steps $t \in \tau$ and users $k \in \kappa$
bounds $B(\boldsymbol{\theta}, \boldsymbol{\phi})$ above by the sum of per-step log marginal
evidences $\sum_{t, k} \log p_{\mathrm{marg}}(t, k)$. -/
theorem vcnElbo_le_sum_log_marginal {τ κ : Type*} [Fintype τ] [Fintype κ] [Fintype ξ]
    {q pPrior logLik : τ → κ → ξ → ℝ} {pMarginal : τ → κ → ℝ}
    (hq : ∀ t k x, 0 < q t k x) (hsum_q : ∀ t k, ∑ x : ξ, q t k x = 1)
    (hpPrior : ∀ t k x, 0 < pPrior t k x)
    (hpMarginal : ∀ t k, pMarginal t k = ∑ x : ξ, pPrior t k x * Real.exp (logLik t k x)) :
    vcnElbo q pPrior logLik ≤ ∑ t : τ, ∑ k : κ, Real.log (pMarginal t k) := by
  rw [vcnElbo_def]
  exact Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun k _ ↦
    singleStepElbo_le_log_marginal (hq t k) (hsum_q t k) (hpPrior t k) (hpMarginal t k)

end EvidenceLowerBound

/-! ### Causal Graphical Models (CGMs), DAG normalization, and interventional factorizations -/

section CausalGraphicalModels

variable {V : Type*} {α : V → Type*}

/-- Observational causal graphical model (CGM) joint factorization over a directed graph
$G = (V, E)$ with parent sets $\mathrm{pa}(X_i) = G.\mathrm{inNeighborSet}\, i$:
$p(X_1, \dots, X_d) = \prod_{i} p_i(X_i \mid \mathrm{pa}(X_i))$, grounded on the canonical
`ProbabilityTheory.bayesianJointDist`. -/
def cgmObservationalJoint [Fintype V] (G : Digraph V)
    (K : ∀ i : V, (∀ j : G.inNeighborSet i, α j.1) → α i → ℝ) (x : ∀ i : V, α i) : ℝ :=
  ProbabilityTheory.bayesianJointDist G K x

theorem cgmObservationalJoint_def [Fintype V] (G : Digraph V)
    (K : ∀ i : V, (∀ j : G.inNeighborSet i, α j.1) → α i → ℝ) :
    cgmObservationalJoint G K = ProbabilityTheory.bayesianJointDist G K := by rfl

@[simp, grind =]
theorem cgmObservationalJoint_apply [Fintype V] (G : Digraph V)
    (K : ∀ i : V, (∀ j : G.inNeighborSet i, α j.1) → α i → ℝ) (x : ∀ i : V, α i) :
    cgmObservationalJoint G K x = ∏ i : V, K i (fun j ↦ x j.1) (x i) := by rfl

/-- Nonnegativity of `cgmObservationalJoint` under nonnegative conditional factors. -/
theorem cgmObservationalJoint_nonneg [Fintype V] {G : Digraph V}
    {K : ∀ i : V, (∀ j : G.inNeighborSet i, α j.1) → α i → ℝ}
    (hK : ∀ (i : V) (pa : ∀ j : G.inNeighborSet i, α j.1) (a : α i), 0 ≤ K i pa a)
    (x : ∀ i : V, α i) :
    0 ≤ cgmObservationalJoint G K x := by
  rw [cgmObservationalJoint_apply]
  exact Finset.prod_nonneg fun i _ ↦ hK i _ _

/-- **Observational CGM normalization**: for any finite acyclic causal DAG `G` over nonempty
finite coordinate spaces `α i` and conditional probability table family `K`,
`cgmObservationalJoint G K` is a valid `ProbabilityTheory.IsProbDist`, derived directly from
`ProbabilityTheory.isProbDist_bayesianJointDist`. -/
theorem isProbDist_cgmObservationalJoint [Fintype V] [∀ i, Fintype (α i)]
    [∀ i, Nonempty (α i)] [Fintype (∀ i, α i)] {G : Digraph V}
    {K : ∀ i : V, (∀ j : G.inNeighborSet i, α j.1) → α i → ℝ}
    (hG : G.IsAcyclic) (hK : ProbabilityTheory.IsCondProbTableFamily G K) :
    ProbabilityTheory.IsProbDist (cgmObservationalJoint G K) := by
  rw [cgmObservationalJoint_def]
  exact ProbabilityTheory.isProbDist_bayesianJointDist hG hK

/-- **Observational CGM total mass**: the observational joint distribution over any finite acyclic
causal DAG `G` sums to $1$ over `∀ i, α i`. -/
theorem sum_cgmObservationalJoint_eq_one [Fintype V] [∀ i, Fintype (α i)]
    [∀ i, Nonempty (α i)] [Fintype (∀ i, α i)] {G : Digraph V}
    {K : ∀ i : V, (∀ j : G.inNeighborSet i, α j.1) → α i → ℝ}
    (hG : G.IsAcyclic) (hK : ProbabilityTheory.IsCondProbTableFamily G K) :
    ∑ x : ∀ i : V, α i, cgmObservationalJoint G K x = 1 :=
  (isProbDist_cgmObservationalJoint hG hK).sum_eq_one

/-- Interventional CGM joint factorization over a directed graph $G = (V, E)$ under intervention
target set $\mathcal{I} \subseteq V$:
$\prod_{i \notin \mathcal{I}} p_i(X_i \mid \mathrm{pa}(X_i))
\prod_{i \in \mathcal{I}} p'_i(X_i \mid \mathrm{pa}(X_i))$. -/
def cgmInterventionalJoint [Fintype V] [DecidableEq V] (G : Digraph V) (I : Finset V)
    (K K' : ∀ i : V, (∀ j : G.inNeighborSet i, α j.1) → α i → ℝ) (x : ∀ i : V, α i) : ℝ :=
  (∏ i ∈ Finset.univ \ I, K i (fun j ↦ x j.1) (x i)) *
    (∏ i ∈ I, K' i (fun j ↦ x j.1) (x i))

theorem cgmInterventionalJoint_def [Fintype V] [DecidableEq V] (G : Digraph V) (I : Finset V)
    (K K' : ∀ i : V, (∀ j : G.inNeighborSet i, α j.1) → α i → ℝ) :
    cgmInterventionalJoint G I K K' = fun x ↦
      (∏ i ∈ Finset.univ \ I, K i (fun j ↦ x j.1) (x i)) *
        (∏ i ∈ I, K' i (fun j ↦ x j.1) (x i)) := by rfl

@[simp, grind =]
theorem cgmInterventionalJoint_apply [Fintype V] [DecidableEq V] (G : Digraph V) (I : Finset V)
    (K K' : ∀ i : V, (∀ j : G.inNeighborSet i, α j.1) → α i → ℝ) (x : ∀ i : V, α i) :
    cgmInterventionalJoint G I K K' x =
      (∏ i ∈ Finset.univ \ I, K i (fun j ↦ x j.1) (x i)) *
        (∏ i ∈ I, K' i (fun j ↦ x j.1) (x i)) := by rfl

@[simp, grind =]
theorem cgmInterventionalJoint_empty [Fintype V] [DecidableEq V] (G : Digraph V)
    (K K' : ∀ i : V, (∀ j : G.inNeighborSet i, α j.1) → α i → ℝ) :
    cgmInterventionalJoint G ∅ K K' = cgmObservationalJoint G K := by
  funext x
  rw [cgmInterventionalJoint_apply, cgmObservationalJoint_apply]
  simp

@[simp, grind =]
theorem cgmInterventionalJoint_univ [Fintype V] [DecidableEq V] (G : Digraph V)
    (K K' : ∀ i : V, (∀ j : G.inNeighborSet i, α j.1) → α i → ℝ) :
    cgmInterventionalJoint G Finset.univ K K' = cgmObservationalJoint G K' := by
  funext x
  rw [cgmInterventionalJoint_apply, cgmObservationalJoint_apply]
  simp

/-- Single-product `if`/`else` form of the interventional CGM joint factorization. -/
theorem cgmInterventionalJoint_eq_prod_ite [Fintype V] [DecidableEq V] (G : Digraph V)
    (I : Finset V) (K K' : ∀ i : V, (∀ j : G.inNeighborSet i, α j.1) → α i → ℝ)
    (x : ∀ i : V, α i) :
    cgmInterventionalJoint G I K K' x =
      ∏ i : V, if i ∈ I then K' i (fun j ↦ x j.1) (x i) else K i (fun j ↦ x j.1) (x i) := by
  rw [cgmInterventionalJoint_apply, ← Finset.prod_sdiff (Finset.subset_univ I)]
  congr 1
  · exact Finset.prod_congr rfl fun i hi ↦ by rw [Finset.mem_sdiff] at hi; simp [hi.2]
  · exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]

/-- **Interventional CGM as a canonical Bayesian joint distribution**: replacing the conditional
mechanisms on $\mathcal{I}$ by $K'$ yields `ProbabilityTheory.bayesianJointDist` on the same
directed graph $G$ with kernel `fun i ↦ if i ∈ I then K' i else K i`. -/
theorem cgmInterventionalJoint_eq_bayesianJointDist [Fintype V] [DecidableEq V] (G : Digraph V)
    (I : Finset V) (K K' : ∀ i : V, (∀ j : G.inNeighborSet i, α j.1) → α i → ℝ) :
    cgmInterventionalJoint G I K K' =
      ProbabilityTheory.bayesianJointDist G (fun i ↦ if i ∈ I then K' i else K i) := by
  funext x
  rw [cgmInterventionalJoint_eq_prod_ite, ProbabilityTheory.bayesianJointDist_apply]
  exact Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> rfl

/-- **Modular invariance of non-intervened mechanisms**: `cgmInterventionalJoint` depends on
`K'` only on intervened nodes $i \in \mathcal{I}$. -/
theorem cgmInterventionalJoint_congr_interv [Fintype V] [DecidableEq V] (G : Digraph V)
    (I : Finset V) (K : ∀ i : V, (∀ j : G.inNeighborSet i, α j.1) → α i → ℝ)
    {K'₁ K'₂ : ∀ i : V, (∀ j : G.inNeighborSet i, α j.1) → α i → ℝ}
    (hInterv : ∀ i ∈ I, K'₁ i = K'₂ i) :
    cgmInterventionalJoint G I K K'₁ = cgmInterventionalJoint G I K K'₂ := by
  funext x
  rw [cgmInterventionalJoint_apply, cgmInterventionalJoint_apply]
  congr 1
  exact Finset.prod_congr rfl fun i hi ↦ by rw [hInterv i hi]

/-- **Modular invariance under local interventions**: `cgmInterventionalJoint` depends on
`K` only on non-intervened nodes $i \notin \mathcal{I}$. -/
theorem cgmInterventionalJoint_congr_obs [Fintype V] [DecidableEq V] (G : Digraph V)
    (I : Finset V) {K₁ K₂ : ∀ i : V, (∀ j : G.inNeighborSet i, α j.1) → α i → ℝ}
    (K' : ∀ i : V, (∀ j : G.inNeighborSet i, α j.1) → α i → ℝ)
    (hObs : ∀ i ∉ I, K₁ i = K₂ i) :
    cgmInterventionalJoint G I K₁ K' = cgmInterventionalJoint G I K₂ K' := by
  funext x
  rw [cgmInterventionalJoint_apply, cgmInterventionalJoint_apply]
  congr 1
  exact Finset.prod_congr rfl fun i hi ↦ by
    rw [Finset.mem_sdiff] at hi
    rw [hObs i hi.2]

/-- **Interventional CGM normalization**: on any finite acyclic causal DAG `G`, replacing the
mechanisms on any target set `I` by valid conditional probability tables `K'` preserves the
`ProbabilityTheory.IsProbDist` property, derived via
`ProbabilityTheory.isProbDist_bayesianJointDist`. -/
theorem isProbDist_cgmInterventionalJoint [Fintype V] [DecidableEq V] [∀ i, Fintype (α i)]
    [∀ i, Nonempty (α i)] [Fintype (∀ i, α i)] {G : Digraph V} (I : Finset V)
    {K K' : ∀ i : V, (∀ j : G.inNeighborSet i, α j.1) → α i → ℝ}
    (hG : G.IsAcyclic)
    (hK : ProbabilityTheory.IsCondProbTableFamily G K)
    (hK' : ProbabilityTheory.IsCondProbTableFamily G K') :
    ProbabilityTheory.IsProbDist (cgmInterventionalJoint G I K K') := by
  rw [cgmInterventionalJoint_eq_bayesianJointDist]
  refine ProbabilityTheory.isProbDist_bayesianJointDist hG ?_
  intro i u
  by_cases hi : i ∈ I
  · simp only [hi, ↓reduceIte]
    exact hK' i u
  · simp only [hi, ↓reduceIte]
    exact hK i u

/-- **Interventional CGM total mass**: the interventional joint distribution over any finite
acyclic causal DAG `G` sums to $1$ over `∀ i, α i`. -/
theorem sum_cgmInterventionalJoint_eq_one [Fintype V] [DecidableEq V] [∀ i, Fintype (α i)]
    [∀ i, Nonempty (α i)] [Fintype (∀ i, α i)] {G : Digraph V} (I : Finset V)
    {K K' : ∀ i : V, (∀ j : G.inNeighborSet i, α j.1) → α i → ℝ}
    (hG : G.IsAcyclic)
    (hK : ProbabilityTheory.IsCondProbTableFamily G K)
    (hK' : ProbabilityTheory.IsCondProbTableFamily G K') :
    ∑ x : ∀ i : V, α i, cgmInterventionalJoint G I K K' x = 1 :=
  (isProbDist_cgmInterventionalJoint I hG hK hK').sum_eq_one

/-- **Non-vacuous two-node causal DAG witness**: on the acyclic two-node digraph `0 → 1` over
`Bool`, there exist valid observational and interventional CPT families `K`, `K'` such that both
`cgmObservationalJoint G K` and `cgmInterventionalJoint G {1} K K'` are valid probability
distributions and the intervention strictly changes the joint law. -/
theorem exists_nontrivial_cgm_dag_witness :
    ∃ (G : Digraph (Fin 2))
      (K K' : ∀ i : Fin 2, (G.inNeighborSet i → Bool) → Bool → ℝ),
      G.Adj 0 1 ∧ G.IsAcyclic ∧
      ProbabilityTheory.IsCondProbTableFamily (α := fun _ ↦ Bool) G K ∧
      ProbabilityTheory.IsCondProbTableFamily (α := fun _ ↦ Bool) G K' ∧
      ProbabilityTheory.IsProbDist (cgmObservationalJoint (α := fun _ ↦ Bool) G K) ∧
      ProbabilityTheory.IsProbDist (cgmInterventionalJoint (α := fun _ ↦ Bool) G {1} K K') ∧
      cgmInterventionalJoint (α := fun _ ↦ Bool) G {1} K K' ≠
        cgmObservationalJoint (α := fun _ ↦ Bool) G K := by
  let G : Digraph (Fin 2) := ⟨fun u v ↦ u = 0 ∧ v = 1⟩
  have hEdge : G.Adj 0 1 := ⟨rfl, rfl⟩
  have hMem : (0 : Fin 2) ∈ G.inNeighborSet 1 := hEdge
  have hAcyc : G.IsAcyclic := by
    rw [Digraph.isAcyclic_iff]
    intro v hv
    have hlt : ∀ {a b : Fin 2}, Relation.TransGen G.Adj a b → a < b := by
      intro a b hab
      induction hab with
      | single h =>
        rcases h with ⟨rfl, rfl⟩
        decide
      | tail _ h ih =>
        rcases h with ⟨rfl, rfl⟩
        exact ih.trans (by decide)
    exact lt_irrefl v (hlt hv)
  let K : ∀ i : Fin 2, (G.inNeighborSet i → Bool) → Bool → ℝ := fun i u a ↦
    match i with
    | 0 => 1 / 2
    | 1 => if a = u ⟨0, hMem⟩ then 3 / 4 else 1 / 4
  let K' : ∀ i : Fin 2, (G.inNeighborSet i → Bool) → Bool → ℝ := fun i _ a ↦
    match i with
    | 0 => 1 / 2
    | 1 => if a then 1 else 0
  have hK : ProbabilityTheory.IsCondProbTableFamily (α := fun _ ↦ Bool) G K := by
    intro i u
    rw [ProbabilityTheory.isProbDist_iff]
    fin_cases i
    · refine ⟨fun _ ↦ by norm_num [K], ?_⟩
      simp only [K, Fintype.sum_bool]
      norm_num
    · refine ⟨fun a ↦ by dsimp only [K]; split_ifs <;> norm_num, ?_⟩
      simp only [K, Fintype.sum_bool]
      cases u ⟨0, hMem⟩ <;> norm_num
  have hK' : ProbabilityTheory.IsCondProbTableFamily (α := fun _ ↦ Bool) G K' := by
    intro i u
    rw [ProbabilityTheory.isProbDist_iff]
    fin_cases i
    · refine ⟨fun _ ↦ by norm_num [K'], ?_⟩
      simp only [K', Fintype.sum_bool]
      norm_num
    · refine ⟨fun a ↦ by dsimp only [K']; split_ifs <;> norm_num, ?_⟩
      simp only [K', Fintype.sum_bool]
      norm_num
  have hObs : ProbabilityTheory.IsProbDist (cgmObservationalJoint (α := fun _ ↦ Bool) G K) :=
    isProbDist_cgmObservationalJoint hAcyc hK
  have hInt :
      ProbabilityTheory.IsProbDist (cgmInterventionalJoint (α := fun _ ↦ Bool) G {1} K K') :=
    isProbDist_cgmInterventionalJoint ({1} : Finset (Fin 2)) hAcyc hK hK'
  have hNe : cgmInterventionalJoint (α := fun _ ↦ Bool) G {1} K K' ≠
      cgmObservationalJoint (α := fun _ ↦ Bool) G K := by
    intro hEq
    have hVal := congr_fun hEq (fun _ ↦ false)
    rw [cgmInterventionalJoint_eq_prod_ite, cgmObservationalJoint_apply, Fin.prod_univ_two,
      Fin.prod_univ_two] at hVal
    have hL : (if (0 : Fin 2) ∈ ({1} : Finset (Fin 2)) then K' 0 (fun _ ↦ false) false
        else K 0 (fun _ ↦ false) false) *
      (if (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) then K' 1 (fun _ ↦ false) false
        else K 1 (fun _ ↦ false) false) = 0 := by
      simp [K, K']
    have hR : K 0 (fun _ ↦ false) false * K 1 (fun _ ↦ false) false = 3 / 8 := by
      simp [K]
      norm_num
    rw [hL, hR] at hVal
    norm_num at hVal
  exact ⟨G, K, K', hEdge, hAcyc, hK, hK', hObs, hInt, hNe⟩

end CausalGraphicalModels

/-! ### Interventional transition models for causal state and beamforming — Equations (12) & (13) -/

section InterventionalTransitionModels

variable {m d : Type*}

/-- Hadamard-masked parent causal representation $[\boldsymbol{M}_i \odot \boldsymbol{z}_k^{t-1}]$
for target coordinate $i \in d$, where $M_{ji}$ encodes whether $z_{k,j}^{t-1}$ causes
$z_{k,i}^t$. -/
def maskedCausalParent (M : Matrix d d ℝ) (i : d) (zPrev : d → ℝ) : d → ℝ :=
  fun j ↦ M j i * zPrev j

theorem maskedCausalParent_def (M : Matrix d d ℝ) (i : d) (zPrev : d → ℝ) :
    maskedCausalParent M i zPrev = fun j ↦ M j i * zPrev j := by rfl

@[simp, grind =]
theorem maskedCausalParent_apply (M : Matrix d d ℝ) (i : d) (zPrev : d → ℝ) (j : d) :
    maskedCausalParent M i zPrev j = M j i * zPrev j := by rfl

@[simp, grind =]
theorem maskedCausalParent_zero_matrix (i : d) (zPrev : d → ℝ) :
    maskedCausalParent (0 : Matrix d d ℝ) i zPrev = 0 := by ext j; simp

@[simp, grind =]
theorem maskedCausalParent_zero_state (M : Matrix d d ℝ) (i : d) :
    maskedCausalParent M i 0 = 0 := by ext j; simp

/-- Non-parent coordinates ($M_{ji} = 0$) vanish in $[\boldsymbol{M}_i \odot
\boldsymbol{z}_k^{t-1}]$. -/
theorem maskedCausalParent_vanishes_of_not_parent {M : Matrix d d ℝ} {i j : d}
    (zPrev : d → ℝ) (h : M j i = 0) : maskedCausalParent M i zPrev j = 0 := by simp [h]

/-- **Parent-set locality of Hadamard masking**: if `zPrev₁` and `zPrev₂` agree on all parent
coordinates `{j | M j i ≠ 0}`, then `maskedCausalParent M i zPrev₁ = maskedCausalParent M i zPrev₂`.
-/
theorem maskedCausalParent_congr_parents {M : Matrix d d ℝ} {i : d} {zPrev₁ zPrev₂ : d → ℝ}
    (hParents : ∀ j, M j i ≠ 0 → zPrev₁ j = zPrev₂ j) :
    maskedCausalParent M i zPrev₁ = maskedCausalParent M i zPrev₂ := by
  ext j; simp only [maskedCausalParent_apply]
  by_cases hM : M j i = 0
  · simp [hM]
  · rw [hParents j hM]

/-- Observational causal state transition distribution
$\prod_{i=1}^d p_i(z_{k,i}^t \mid [\boldsymbol{M}_i \odot \boldsymbol{z}_k^{t-1}])$. -/
def causalStateObsTransition [Fintype d]
    (M : Matrix d d ℝ) (pCoord : d → ℝ → (d → ℝ) → ℝ) (zCurr zPrev : d → ℝ) : ℝ :=
  ∏ i : d, pCoord i (zCurr i) (maskedCausalParent M i zPrev)

theorem causalStateObsTransition_def [Fintype d]
    (M : Matrix d d ℝ) (pCoord : d → ℝ → (d → ℝ) → ℝ) (zCurr zPrev : d → ℝ) :
    causalStateObsTransition M pCoord zCurr zPrev =
      ∏ i : d, pCoord i (zCurr i) (maskedCausalParent M i zPrev) := by rfl

/-- Full interventional causal transition distribution for $\boldsymbol{z}_k^t$ (`eq_ztrans`,
Eq. (12)). -/
noncomputable def causalStateIntervTransition [Fintype d] [DecidableEq d]
    (I : Finset d) (R_k : d → ℝ) (M : Matrix d d ℝ)
    (pCoord pInterv : d → ℝ → (d → ℝ) → ℝ) (zCurr zPrev : d → ℝ) : ℝ :=
  (∏ i ∈ Finset.univ \ I,
      (pCoord i (zCurr i) (maskedCausalParent M i zPrev)) ^ (R_k i)) *
    (∏ i ∈ I,
      (pInterv i (zCurr i) (maskedCausalParent M i zPrev)) ^ (1 - R_k i))

theorem causalStateIntervTransition_def [Fintype d] [DecidableEq d]
    (I : Finset d) (R_k : d → ℝ) (M : Matrix d d ℝ)
    (pCoord pInterv : d → ℝ → (d → ℝ) → ℝ) (zCurr zPrev : d → ℝ) :
    causalStateIntervTransition I R_k M pCoord pInterv zCurr zPrev =
      (∏ i ∈ Finset.univ \ I,
          (pCoord i (zCurr i) (maskedCausalParent M i zPrev)) ^ (R_k i)) *
        (∏ i ∈ I,
          (pInterv i (zCurr i) (maskedCausalParent M i zPrev)) ^ (1 - R_k i)) := by rfl

/-- Under binary indicator $R_{ki} = 0$ on $i \in \mathcal{I}$ and $1$ on $i \notin \mathcal{I}$,
Eq. (12) (`eq_ztrans`) reduces to `cgmInterventionalJoint` on the conditionally independent
time-$t$ slice `(⊥ : Digraph d)`. -/
theorem causalStateIntervTransition_of_binary_mask [Fintype d] [DecidableEq d]
    (I : Finset d) {R_k : d → ℝ} (hR : ∀ i, R_k i = if i ∈ I then 0 else 1)
    (M : Matrix d d ℝ) (pCoord pInterv : d → ℝ → (d → ℝ) → ℝ) (zCurr zPrev : d → ℝ) :
    causalStateIntervTransition I R_k M pCoord pInterv zCurr zPrev =
      cgmInterventionalJoint (α := fun _ : d ↦ ℝ) (⊥ : Digraph d) I
        (fun i _ zi ↦ pCoord i zi (maskedCausalParent M i zPrev))
        (fun i _ zi ↦ pInterv i zi (maskedCausalParent M i zPrev)) zCurr := by
  rw [causalStateIntervTransition_def, cgmInterventionalJoint_apply]
  congr 1
  · exact Finset.prod_congr rfl fun i hi ↦ by rw [Finset.mem_sdiff] at hi; simp [hR i, hi.2]
  · exact Finset.prod_congr rfl fun i hi ↦ by simp [hR i, hi]

/-- In an undisturbed environment ($\mathcal{I} = \emptyset$, $R_{ki} = 1$), Eq. (12) reduces to
`causalStateObsTransition`. -/
theorem causalStateIntervTransition_empty [Fintype d] [DecidableEq d]
    {R_k : d → ℝ} (hR : ∀ i, R_k i = 1)
    (M : Matrix d d ℝ) (pCoord pInterv : d → ℝ → (d → ℝ) → ℝ) (zCurr zPrev : d → ℝ) :
    causalStateIntervTransition ∅ R_k M pCoord pInterv zCurr zPrev =
      causalStateObsTransition M pCoord zCurr zPrev := by
  rw [causalStateIntervTransition_of_binary_mask ∅ (by intro i; simp [hR i]),
    cgmInterventionalJoint_empty, cgmObservationalJoint_apply, causalStateObsTransition_def]

/-- Normalized $M \times M$ DFT beamforming codebook matrix
$\mathcal{C} \in \mathbb{C}^{M \times M}$ (Section 3.3), reusing the canonical unitary DFT matrix
`Matrix.dftMatrix` from `PaperLib.LinearAlgebra.Matrix.Spark`. -/
noncomputable abbrev dftCodebookMatrix (M : ℕ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.dftMatrix M

/-- Every column of `dftCodebookMatrix M` ($M > 0$) has unit Euclidean norm squared:
$\sum_{a=0}^{M-1} |C_{a,b}|^2 = 1$, derived directly from unitarity of `Matrix.dftMatrix`
(`Matrix.dftMatrix_conjTranspose_mul_self`). -/
theorem sum_normSq_dftCodebookMatrix_col {M : ℕ} (hM : 0 < M) (b : Fin M) :
    ∑ a : Fin M, Complex.normSq (dftCodebookMatrix M a b) = 1 := by
  have : NeZero M := ⟨Nat.ne_of_gt hM⟩
  have hU := congr_fun (congr_fun (Matrix.dftMatrix_conjTranspose_mul_self M) b) b
  have hRe := congr_arg Complex.re hU
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Complex.one_re,
    Complex.re_sum] at hRe
  refine Eq.trans ?_ hRe
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

/-- Beamforming intervention mask matrix $\boldsymbol{N}_i \in \mathbb{C}^{M \times D}$: entries
equal $1$ except columns $j \in \mathcal{I}$, whose entries are $0$. -/
def bfInterventionMask [DecidableEq d] (I : Finset d) : Matrix m d ℂ :=
  Matrix.of fun _ j ↦ if j ∈ I then 0 else 1

theorem bfInterventionMask_def [DecidableEq d] (I : Finset d) :
    (bfInterventionMask I : Matrix m d ℂ) = Matrix.of fun _ j ↦ if j ∈ I then 0 else 1 := by rfl

@[simp, grind =]
theorem bfInterventionMask_apply [DecidableEq d] (I : Finset d) (r : m) (j : d) :
    (bfInterventionMask I : Matrix m d ℂ) r j = if j ∈ I then 0 else 1 := by rfl

/-- Elementwise Hadamard-masked previous beamformer $[\boldsymbol{N}_i \odot
\boldsymbol{V}_k^{t-1}] \in \mathbb{C}^{M \times D}$ (Eq. (13), `eq_Vk_CGm`). -/
def maskedBeamformer [DecidableEq d] (I : Finset d) (VPrev : Matrix m d ℂ) : Matrix m d ℂ :=
  bfInterventionMask I ⊙ VPrev

theorem maskedBeamformer_def [DecidableEq d] (I : Finset d) (VPrev : Matrix m d ℂ) :
    maskedBeamformer I VPrev = bfInterventionMask I ⊙ VPrev := by rfl

@[simp, grind =]
theorem maskedBeamformer_apply [DecidableEq d]
    (I : Finset d) (VPrev : Matrix m d ℂ) (r : m) (j : d) :
    maskedBeamformer I VPrev r j = if j ∈ I then 0 else VPrev r j := by
  rw [maskedBeamformer_def]; by_cases hj : j ∈ I <;> simp [hj]

@[simp, grind =]
theorem maskedBeamformer_empty [DecidableEq d] (VPrev : Matrix m d ℂ) :
    maskedBeamformer ∅ VPrev = VPrev := by ext r j; simp

@[simp, grind =]
theorem maskedBeamformer_univ [Fintype d] [DecidableEq d] (VPrev : Matrix m d ℂ) :
    maskedBeamformer Finset.univ VPrev = 0 := by ext r j; simp

/-- Every intervened column $j \in \mathcal{I}$ of `maskedBeamformer` is zeroed out. -/
theorem maskedBeamformer_apply_of_mem [DecidableEq d]
    {I : Finset d} (VPrev : Matrix m d ℂ) (r : m) {j : d} (hj : j ∈ I) :
    maskedBeamformer I VPrev r j = 0 := by simp [hj]

/-- Every non-intervened column $j \notin \mathcal{I}$ of `maskedBeamformer` preserves `VPrev`. -/
theorem maskedBeamformer_apply_of_notMem [DecidableEq d]
    {I : Finset d} (VPrev : Matrix m d ℂ) (r : m) {j : d} (hj : j ∉ I) :
    maskedBeamformer I VPrev r j = VPrev r j := by simp [hj]

/-- Full interventional causal transition distribution for transmit beamformer $\boldsymbol{V}_k^t$
(`eq_Vk_CGm`, Eq. (13)), with history dependence $(\mathcal{Z}^{t-1}, \mathcal{H}^{0:t-1})$
absorbed into per-column kernels `pCol` and `pColInterv`. -/
noncomputable def beamformerIntervTransition [Fintype d] [DecidableEq d]
    (I : Finset d) (Q_k : d → ℝ)
    (pCol pColInterv : d → (m → ℂ) → Matrix m d ℂ → ℝ)
    (VCurr VPrev : Matrix m d ℂ) : ℝ :=
  (∏ i ∈ Finset.univ \ I,
      (pCol i (fun r ↦ VCurr r i) (maskedBeamformer I VPrev)) ^ (Q_k i)) *
    (∏ i ∈ I,
      (pColInterv i (fun r ↦ VCurr r i) (maskedBeamformer I VPrev)) ^ (1 - Q_k i))

theorem beamformerIntervTransition_def [Fintype d] [DecidableEq d]
    (I : Finset d) (Q_k : d → ℝ)
    (pCol pColInterv : d → (m → ℂ) → Matrix m d ℂ → ℝ)
    (VCurr VPrev : Matrix m d ℂ) :
    beamformerIntervTransition I Q_k pCol pColInterv VCurr VPrev =
      (∏ i ∈ Finset.univ \ I,
          (pCol i (fun r ↦ VCurr r i) (maskedBeamformer I VPrev)) ^ (Q_k i)) *
        (∏ i ∈ I,
          (pColInterv i (fun r ↦ VCurr r i) (maskedBeamformer I VPrev)) ^ (1 - Q_k i)) := by rfl

/-- Under binary indicator $Q_{ki} = 0$ on $i \in \mathcal{I}$ and $1$ on $i \notin \mathcal{I}$,
Eq. (13) (`eq_Vk_CGm`) reduces to `cgmInterventionalJoint` on the conditionally independent
time-$t$ slice `(⊥ : Digraph d)`. -/
theorem beamformerIntervTransition_of_binary_mask [Fintype d] [DecidableEq d]
    (I : Finset d) {Q_k : d → ℝ} (hQ : ∀ i, Q_k i = if i ∈ I then 0 else 1)
    (pCol pColInterv : d → (m → ℂ) → Matrix m d ℂ → ℝ)
    (VCurr VPrev : Matrix m d ℂ) :
    beamformerIntervTransition I Q_k pCol pColInterv VCurr VPrev =
      cgmInterventionalJoint (α := fun _ : d ↦ m → ℂ) (⊥ : Digraph d) I
        (fun i _ col ↦ pCol i col (maskedBeamformer I VPrev))
        (fun i _ col ↦ pColInterv i col (maskedBeamformer I VPrev))
        (fun i r ↦ VCurr r i) := by
  rw [beamformerIntervTransition_def, cgmInterventionalJoint_apply]
  congr 1
  · exact Finset.prod_congr rfl fun i hi ↦ by rw [Finset.mem_sdiff] at hi; simp [hQ i, hi.2]
  · exact Finset.prod_congr rfl fun i hi ↦ by simp [hQ i, hi]

/-- When no columns are intervened ($\mathcal{I} = \emptyset$, $Q_{ki} = 1$), Eq. (13) reduces to
the unmasked observational column product. -/
theorem beamformerIntervTransition_empty [Fintype d] [DecidableEq d]
    {Q_k : d → ℝ} (hQ : ∀ i, Q_k i = 1)
    (pCol pColInterv : d → (m → ℂ) → Matrix m d ℂ → ℝ)
    (VCurr VPrev : Matrix m d ℂ) :
    beamformerIntervTransition ∅ Q_k pCol pColInterv VCurr VPrev =
      ∏ i : d, pCol i (fun r ↦ VCurr r i) VPrev := by
  rw [beamformerIntervTransition_of_binary_mask ∅ (by intro i; simp [hQ i]),
    cgmInterventionalJoint_empty, cgmObservationalJoint_apply]
  simp

end InterventionalTransitionModels

/-! ### Sigmoid Bernoulli graph parameterization and regularized training objective — Eq. (16) -/

section TrainingObjective

variable {d κ : Type*}

/-- Expected number of active edges $\mathbb{E}[|\mathcal{G}_k|] = \sum_{i,j} \sigma(\alpha_{ij})$
for independent $\mathrm{Bernoulli}(\sigma(\alpha_{ij}))$ causal graph edges, using Mathlib's
canonical logistic sigmoid `Real.sigmoid`. -/
noncomputable def expectedGraphEdgeCount [Fintype d] (alpha : Matrix d d ℝ) : ℝ :=
  ∑ i : d, ∑ j : d, Real.sigmoid (alpha i j)

theorem expectedGraphEdgeCount_def [Fintype d] (alpha : Matrix d d ℝ) :
    expectedGraphEdgeCount alpha = ∑ i : d, ∑ j : d, Real.sigmoid (alpha i j) := by rfl

/-- Nonnegativity of `expectedGraphEdgeCount`. -/
theorem expectedGraphEdgeCount_nonneg [Fintype d] (alpha : Matrix d d ℝ) :
    0 ≤ expectedGraphEdgeCount alpha := by
  rw [expectedGraphEdgeCount_def]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ (Real.sigmoid_pos (alpha i j)).le

/-- Strict positivity of `expectedGraphEdgeCount` on a nonempty coordinate set. -/
theorem expectedGraphEdgeCount_pos [Fintype d] [Nonempty d] (alpha : Matrix d d ℝ) :
    0 < expectedGraphEdgeCount alpha := by
  rw [expectedGraphEdgeCount_def]
  exact Finset.sum_pos
    (fun i _ ↦ Finset.sum_pos (fun j _ ↦ Real.sigmoid_pos (alpha i j)) Finset.univ_nonempty)
    Finset.univ_nonempty

/-- Strict upper bound `expectedGraphEdgeCount alpha < |d|²` on a nonempty coordinate set. -/
theorem expectedGraphEdgeCount_lt_card_sq [Fintype d] [Nonempty d] (alpha : Matrix d d ℝ) :
    expectedGraphEdgeCount alpha < (Fintype.card d : ℝ) ^ 2 := by
  rw [expectedGraphEdgeCount_def]
  have hInner : ∀ i ∈ (Finset.univ : Finset d),
      (∑ j : d, Real.sigmoid (alpha i j)) < (Fintype.card d : ℝ) := by
    intro i _
    calc (∑ j : d, Real.sigmoid (alpha i j))
      _ < ∑ _j : d, (1 : ℝ) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦
            Real.sigmoid_lt_one (alpha i j)
      _ = (Fintype.card d : ℝ) := by simp
  calc (∑ i : d, ∑ j : d, Real.sigmoid (alpha i j))
    _ < ∑ _i : d, (Fintype.card d : ℝ) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hInner
    _ = (Fintype.card d : ℝ) ^ 2 := by simp [sq]

/-- Expected number of active intervention mask entries
$\mathbb{E}[\|\boldsymbol{R}_k\|_0] = \sum_{i,j} \sigma(\beta_{ij})$ for independent
$\mathrm{Bernoulli}(\sigma(\beta_{ij}))$ intervention indicators parameterized by $\beta_{ij}$
(Section 3.5), using Mathlib's canonical logistic sigmoid `Real.sigmoid`. -/
noncomputable def expectedIntervMaskCount [Fintype d] (beta : Matrix d d ℝ) : ℝ :=
  ∑ i : d, ∑ j : d, Real.sigmoid (beta i j)

theorem expectedIntervMaskCount_def [Fintype d] (beta : Matrix d d ℝ) :
    expectedIntervMaskCount beta = ∑ i : d, ∑ j : d, Real.sigmoid (beta i j) := by rfl

/-- Nonnegativity of `expectedIntervMaskCount`. -/
theorem expectedIntervMaskCount_nonneg [Fintype d] (beta : Matrix d d ℝ) :
    0 ≤ expectedIntervMaskCount beta := by
  rw [expectedIntervMaskCount_def]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ (Real.sigmoid_pos (beta i j)).le

/-- Sparsity-regularized multi-environment VCN training objective across an undisturbed environment
($l = 0$) and $L$ intervened environments ($l = 1, \dots, L$) (Eq. (16)):
$\mathcal{L} = \sum_{l=0}^L \mathbb{E}_{\mathcal{G}, \mathcal{I}}[B_{(l)}] -
\sum_k \lambda_{\mathcal{G}_k} |\mathcal{G}_k| -
\sum_k \lambda_{\mathcal{I}_k} |\mathcal{I}_k|$. -/
def vcnTrainingObjective [Fintype κ]
    (L : ℕ) (expectedElbo : Fin (L + 1) → ℝ)
    (lamG lamI graphCard intervCard : κ → ℝ) : ℝ :=
  (∑ l : Fin (L + 1), expectedElbo l) -
    (∑ k : κ, lamG k * graphCard k) -
    (∑ k : κ, lamI k * intervCard k)

theorem vcnTrainingObjective_def [Fintype κ]
    (L : ℕ) (expectedElbo : Fin (L + 1) → ℝ)
    (lamG lamI graphCard intervCard : κ → ℝ) :
    vcnTrainingObjective L expectedElbo lamG lamI graphCard intervCard =
      (∑ l : Fin (L + 1), expectedElbo l) -
        (∑ k : κ, lamG k * graphCard k) -
        (∑ k : κ, lamI k * intervCard k) := by rfl

@[simp, grind =]
theorem vcnTrainingObjective_zero_penalties [Fintype κ]
    (L : ℕ) (expectedElbo : Fin (L + 1) → ℝ) (graphCard intervCard : κ → ℝ) :
    vcnTrainingObjective L expectedElbo 0 0 graphCard intervCard =
      ∑ l : Fin (L + 1), expectedElbo l := by
  rw [vcnTrainingObjective_def]; simp

/-- Under nonnegative penalty weights and cardinalities, `vcnTrainingObjective` is bounded above by
the unregularized multi-environment expected ELBO sum. -/
theorem vcnTrainingObjective_le_sum_expectedElbo [Fintype κ]
    (L : ℕ) (expectedElbo : Fin (L + 1) → ℝ)
    {lamG lamI graphCard intervCard : κ → ℝ}
    (hlamG : ∀ k, 0 ≤ lamG k) (hlamI : ∀ k, 0 ≤ lamI k)
    (hG : ∀ k, 0 ≤ graphCard k) (hI : ∀ k, 0 ≤ intervCard k) :
    vcnTrainingObjective L expectedElbo lamG lamI graphCard intervCard ≤
      ∑ l : Fin (L + 1), expectedElbo l := by
  rw [vcnTrainingObjective_def]
  have hPenG : 0 ≤ ∑ k : κ, lamG k * graphCard k :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hlamG k) (hG k)
  have hPenI : 0 ≤ ∑ k : κ, lamI k * intervCard k :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hlamI k) (hI k)
  linarith

/-- **Strict causal graph sparsity preference**: for fixed expected ELBO and intervention
cardinalities, strictly sparser causal graphs (with positive weight on a strictly smaller user
graph) achieve a strictly higher training objective $\mathcal{L}$. -/
theorem vcnTrainingObjective_strictAnti_graphCard [Fintype κ]
    (L : ℕ) (expectedElbo : Fin (L + 1) → ℝ)
    {lamG lamI graphCard₁ graphCard₂ intervCard : κ → ℝ}
    (hlamG : ∀ k, 0 ≤ lamG k)
    (hLe : ∀ k, graphCard₁ k ≤ graphCard₂ k)
    {k₀ : κ} (hlamG₀ : 0 < lamG k₀) (hLt₀ : graphCard₁ k₀ < graphCard₂ k₀) :
    vcnTrainingObjective L expectedElbo lamG lamI graphCard₂ intervCard <
      vcnTrainingObjective L expectedElbo lamG lamI graphCard₁ intervCard := by
  rw [vcnTrainingObjective_def, vcnTrainingObjective_def]
  have hSumLt :
      (∑ k : κ, lamG k * graphCard₁ k) < ∑ k : κ, lamG k * graphCard₂ k :=
    Finset.sum_lt_sum (fun k _ ↦ mul_le_mul_of_nonneg_left (hLe k) (hlamG k))
      ⟨k₀, Finset.mem_univ k₀, mul_lt_mul_of_pos_left hLt₀ hlamG₀⟩
  linarith

/-- **Strict intervention sparsity preference**: for fixed expected ELBO and causal graph
cardinalities, smaller intervention target cardinalities $|\mathcal{I}_k|$ (with positive penalty
weight $\lambda_{\mathcal{I}_{k_0}} > 0$ on a strictly smaller user intervention cardinality)
achieve a strictly higher training objective $\mathcal{L}$ (Eq. (16)). -/
theorem vcnTrainingObjective_strictAnti_intervCard [Fintype κ]
    (L : ℕ) (expectedElbo : Fin (L + 1) → ℝ)
    {lamG lamI graphCard intervCard₁ intervCard₂ : κ → ℝ}
    (hlamI : ∀ k, 0 ≤ lamI k)
    (hLe : ∀ k, intervCard₁ k ≤ intervCard₂ k)
    {k₀ : κ} (hlamI₀ : 0 < lamI k₀) (hLt₀ : intervCard₁ k₀ < intervCard₂ k₀) :
    vcnTrainingObjective L expectedElbo lamG lamI graphCard intervCard₂ <
      vcnTrainingObjective L expectedElbo lamG lamI graphCard intervCard₁ := by
  rw [vcnTrainingObjective_def, vcnTrainingObjective_def]
  have hSumLt :
      (∑ k : κ, lamI k * intervCard₁ k) < ∑ k : κ, lamI k * intervCard₂ k :=
    Finset.sum_lt_sum (fun k _ ↦ mul_le_mul_of_nonneg_left (hLe k) (hlamI k))
      ⟨k₀, Finset.mem_univ k₀, mul_lt_mul_of_pos_left hLt₀ hlamI₀⟩
  linarith

end TrainingObjective

end Papers.arxiv_2303_08017
