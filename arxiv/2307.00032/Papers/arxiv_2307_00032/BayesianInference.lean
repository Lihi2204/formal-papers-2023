module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Samarth Gupta, Saurabh Amin, "Uncertainty Informed Optimal Resource Allocation with Gaussian
Process based Bayesian Inference", arXiv:2307.00032 (v1), https://arxiv.org/abs/2307.00032.
Original paper copyright (c) 2023 Samarth Gupta, Saurabh Amin, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Sum

import TauCeti.Analysis.Convolution.Density

/-!
# Gaussian Process Bayesian Parameter Estimation for ODE Systems

Formalization of the Gaussian Process (GP) derivative conditioning, closed-form marginal
log-likelihood, Fast Gaussian Process-based Gradient Matching (FGPGM) posterior marginalization,
and Product of Experts (PoE) marginalization analysis for ODE parameter estimation from
Samarth Gupta and Saurabh Amin, *Uncertainty Informed Optimal Resource Allocation with Gaussian
Process based Bayesian Inference* (`arXiv:2307.00032v1`).

## Main declarations

* `gpCovMatrix`, `gpDerivLeftCovMatrix`, `gpDerivRightCovMatrix`, `gpDerivSecondCovMatrix`:
  GP state and state-derivative kernel matrices $C_\phi$, $C'_\phi$, ${}'C_\phi$, and $C''_\phi$.
* `gpJointCov`, `gpJointMean`:
  joint block covariance and mean of $(x_k, \dot{x}_k)$.
* `gpDerivCondMean`, `gpDerivCondCov`, `condDistrib_gpDeriv_given_state`:
  conditional Gaussian mean, Schur-complement covariance, and regular conditional distribution of
  $\dot{x}_k$ given $x_k$.
* `rbfKernel`, `affineLinearKernel`:
  smooth positive-definite kernels witnessing the cross-covariance transpose discrepancies in the
  printed conditional derivative mean and covariance formulas.
* `posDef_add_smul_one`, `multivariateGaussian_zero_conv_smul_one`,
  `log_multivariateGaussianPDFReal_add_smul_one`:
  closed-form GP marginal covariance positivity, convolution, and log-likelihood.
* `obsLikelihoodDensity`:
  multi-state Gaussian observation likelihood density.
* `integral_multivariateGaussianPDFReal_mul_smul_one`, `integral_poe_gradient_matching`:
  exact Gaussian gradient-matching convolution identities.
* `fgpgmUnnormalizedPosterior`, `fgpgmMarginalEvidence`, `fgpgmNormalizedPosterior`:
  FGPGM state-derivative marginalization, normalized posterior density, ratio cancellation, and
  unnormalized-integral witness.
* `poeJointSystemDensity`, `integral_poeJointSystemDensity`:
  Wenk et al.'s Product of Experts marginalization independence theorem.

## Source correspondence

* `Bayesian_inference.tex` (`sec: param_estimation_bayesian`):
  `eq:def_ode`, `eq:y_given_x_sigma`, `eq:gp`, `eq:joint_x_xdot`,
  `eq:graph_2`, `eq:graph_1`, `eq:equality_f1_f2`, `eq:fgpgm`.
* `supplement_icml.tex` (SI Sections 2–3): derivative kernel matrices (lines 20–29) and closed-form
  GP marginal log-likelihood `eq:likelihood`.
* `poe_approach.tex` (SI Section 10): `supp_eq:gp`, `supp_eq:graph_2`,
  `supp_eq:graph_1`, `supp_eq:poe`, `supp_eq:joint`,
  `supp_eq:joint_1`, `supp_eq:margianl_x_dot`, `supp_eq:int_def`,
  `supp_eq:x_given_theta_phi_gamma`, `supp_eq:system_joint`, and
  `supp_fig:poe_marginal` (lines 215–220).

## Formalization notes

1. **Conditional derivative mean and covariance cross-covariance transpose (`arXiv:2307.00032v1`,
   `Bayesian_inference.tex:120` and `poe_approach.tex:94`)**: Under the SI Section 2 definitions
   $C'_\phi(t, t') = \partial_t K(t, t') = \mathrm{Cov}(\dot{x}_k(t), x_k(t'))$ and
   ${}'C_\phi(t, t') = \partial_{t'} K(t, t') = \mathrm{Cov}(x_k(t), \dot{x}_k(t'))$ and the joint
   Gaussian block matrix `eq:joint_x_xdot`, conditioning $\dot{x}_k$ on $x_k$ gives
   $m_k = C'_\phi C_\phi^{-1} (x_k - \mu_k)$ and $A_k = C''_\phi - C'_\phi C_\phi^{-1} {}'C_\phi$,
   whereas `Bayesian_inference.tex:120` and `poe_approach.tex:94` print
   $m_k = {}'C_\phi C_\phi^{-1} (x_k - \mu_k)$ and
   $A_k = C''_\phi - {}'C_\phi C_\phi^{-1} C'_\phi$. For `rbfKernel` at $t = (0, 1)$, the printed
   mean equals $-m_k \neq m_k$ at $x = (0, 1)$; for `affineLinearKernel` at $t = (0, 1)$, the
   printed covariance has $(1, 1)$ entry $-12 < 0$ and is not positive semidefinite.
2. **Marginal normalizing constant in `eq:fgpgm` (`arXiv:2307.00032v1`,
   `Bayesian_inference.tex:390`)**: The right-hand side of `eq:fgpgm` is the unnormalized
   joint-conditional density, equal to the posterior density $p(x, \theta \mid y, \phi, \sigma,
   \lambda)$ up to division by the marginal evidence $Z(y)$.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder InnerProductSpace RealInnerProductSpace NNReal ENNReal Convolution

namespace Papers.arxiv_2307_00032

/-! ### GP state and derivative covariance matrices -/

section KernelMatrices

variable {ι : Type*}

/-- State covariance matrix $C_\phi$ of a scalar kernel $K$ evaluated at observation times $t$,
with entries $(i, j) \mapsto K(t_i, t_j)$. -/
def gpCovMatrix (K : ℝ → ℝ → ℝ) (t : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ K (t i) (t j)

lemma gpCovMatrix_def (K : ℝ → ℝ → ℝ) (t : ι → ℝ) :
    gpCovMatrix K t = Matrix.of fun i j ↦ K (t i) (t j) := rfl

@[simp, grind =]
lemma gpCovMatrix_apply (K : ℝ → ℝ → ℝ) (t : ι → ℝ) (i j : ι) :
    gpCovMatrix K t i j = K (t i) (t j) := rfl

/-- Left-derivative cross-covariance matrix $C'_\phi = \partial_t K$ at observation times $t$,
representing $\mathrm{Cov}(\dot{x}_k(t_i), x_k(t_j))$. -/
noncomputable def gpDerivLeftCovMatrix (K : ℝ → ℝ → ℝ) (t : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ deriv (fun s ↦ K s (t j)) (t i)

lemma gpDerivLeftCovMatrix_def (K : ℝ → ℝ → ℝ) (t : ι → ℝ) :
    gpDerivLeftCovMatrix K t = Matrix.of fun i j ↦ deriv (fun s ↦ K s (t j)) (t i) := rfl

@[simp, grind =]
lemma gpDerivLeftCovMatrix_apply (K : ℝ → ℝ → ℝ) (t : ι → ℝ) (i j : ι) :
    gpDerivLeftCovMatrix K t i j = deriv (fun s ↦ K s (t j)) (t i) := rfl

/-- Right-derivative cross-covariance matrix ${}'C_\phi = \partial_{t'} K$ at observation times $t$,
representing $\mathrm{Cov}(x_k(t_i), \dot{x}_k(t_j))$. -/
noncomputable def gpDerivRightCovMatrix (K : ℝ → ℝ → ℝ) (t : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ deriv (fun s' ↦ K (t i) s') (t j)

lemma gpDerivRightCovMatrix_def (K : ℝ → ℝ → ℝ) (t : ι → ℝ) :
    gpDerivRightCovMatrix K t = Matrix.of fun i j ↦ deriv (fun s' ↦ K (t i) s') (t j) := rfl

@[simp, grind =]
lemma gpDerivRightCovMatrix_apply (K : ℝ → ℝ → ℝ) (t : ι → ℝ) (i j : ι) :
    gpDerivRightCovMatrix K t i j = deriv (fun s' ↦ K (t i) s') (t j) := rfl

/-- Mixed second-derivative covariance matrix $C''_\phi = \partial_t \partial_{t'} K$ at observation
times $t$, representing $\mathrm{Cov}(\dot{x}_k(t_i), \dot{x}_k(t_j))$. -/
noncomputable def gpDerivSecondCovMatrix (K : ℝ → ℝ → ℝ) (t : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ deriv (fun s ↦ deriv (fun s' ↦ K s s') (t j)) (t i)

lemma gpDerivSecondCovMatrix_def (K : ℝ → ℝ → ℝ) (t : ι → ℝ) :
    gpDerivSecondCovMatrix K t =
      Matrix.of fun i j ↦ deriv (fun s ↦ deriv (fun s' ↦ K s s') (t j)) (t i) := rfl

@[simp, grind =]
lemma gpDerivSecondCovMatrix_apply (K : ℝ → ℝ → ℝ) (t : ι → ℝ) (i j : ι) :
    gpDerivSecondCovMatrix K t i j = deriv (fun s ↦ deriv (fun s' ↦ K s s') (t j)) (t i) := rfl

/-- For any symmetric kernel $K(s, s') = K(s', s)$, the state covariance matrix `gpCovMatrix K t`
is symmetric. -/
theorem isSymm_gpCovMatrix {K : ℝ → ℝ → ℝ} (hK : ∀ s s', K s s' = K s' s) (t : ι → ℝ) :
    (gpCovMatrix K t).IsSymm := by
  ext i j
  simp [Matrix.transpose_apply, hK]

/-- For any symmetric kernel $K(s, s') = K(s', s)$, the transpose of the right-derivative
cross-covariance ${}'C_\phi$ equals the left-derivative cross-covariance $C'_\phi$. -/
theorem transpose_gpDerivRightCovMatrix {K : ℝ → ℝ → ℝ} (hK : ∀ s s', K s s' = K s' s)
    (t : ι → ℝ) :
    (gpDerivRightCovMatrix K t)ᵀ = gpDerivLeftCovMatrix K t := by
  ext i j
  simp only [Matrix.transpose_apply, gpDerivRightCovMatrix_apply, gpDerivLeftCovMatrix_apply]
  have hfun : (fun s' ↦ K (t j) s') = fun s' ↦ K s' (t j) := funext fun s' ↦ hK (t j) s'
  rw [hfun]

/-- Joint block covariance matrix of $(x_k, \dot{x}_k)$ with blocks $C$, ${}'C$, $C'$, and $C''$. -/
def gpJointCov (C C_right C_left C_dd : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks C C_right C_left C_dd

lemma gpJointCov_def (C C_right C_left C_dd : Matrix ι ι ℝ) :
    gpJointCov C C_right C_left C_dd = Matrix.fromBlocks C C_right C_left C_dd := rfl

@[simp, grind =]
lemma gpJointCov_inl_inl (C C_right C_left C_dd : Matrix ι ι ℝ) (i j : ι) :
    gpJointCov C C_right C_left C_dd (Sum.inl i) (Sum.inl j) = C i j := rfl

@[simp, grind =]
lemma gpJointCov_inl_inr (C C_right C_left C_dd : Matrix ι ι ℝ) (i j : ι) :
    gpJointCov C C_right C_left C_dd (Sum.inl i) (Sum.inr j) = C_right i j := rfl

@[simp, grind =]
lemma gpJointCov_inr_inl (C C_right C_left C_dd : Matrix ι ι ℝ) (i j : ι) :
    gpJointCov C C_right C_left C_dd (Sum.inr i) (Sum.inl j) = C_left i j := rfl

@[simp, grind =]
lemma gpJointCov_inr_inr (C C_right C_left C_dd : Matrix ι ι ℝ) (i j : ι) :
    gpJointCov C C_right C_left C_dd (Sum.inr i) (Sum.inr j) = C_dd i j := rfl

/-- Joint mean vector $(\mu, 0)$ of $(x_k, \dot{x}_k)$ in `EuclideanSpace ℝ (ι ⊕ ι)`. -/
noncomputable def gpJointMean (μ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ (ι ⊕ ι) :=
  WithLp.toLp 2 (Sum.elim μ.ofLp 0)

lemma gpJointMean_def (μ : EuclideanSpace ℝ ι) :
    gpJointMean μ = WithLp.toLp 2 (Sum.elim μ.ofLp 0) := rfl

@[simp, grind =]
lemma gpJointMean_inl (μ : EuclideanSpace ℝ ι) (i : ι) :
    gpJointMean μ (Sum.inl i) = μ i := rfl

@[simp, grind =]
lemma gpJointMean_inr (μ : EuclideanSpace ℝ ι) (i : ι) :
    gpJointMean μ (Sum.inr i) = 0 := rfl

end KernelMatrices

/-! ### Conditional distribution of state derivatives given states -/

section SwapHelpers

variable {ι : Type*} [Fintype ι]

private noncomputable def swapSumVec (z : EuclideanSpace ℝ (ι ⊕ ι)) :
    EuclideanSpace ℝ (ι ⊕ ι) :=
  WithLp.toLp 2 fun k ↦ z (Equiv.sumComm ι ι k)

private lemma sumEquivProd_fst_swapSumVec (z : EuclideanSpace ℝ (ι ⊕ ι)) :
    (EuclideanSpace.sumEquivProd (swapSumVec z)).1 = (EuclideanSpace.sumEquivProd z).2 := by
  ext i
  rfl

private lemma sumEquivProd_snd_swapSumVec (z : EuclideanSpace ℝ (ι ⊕ ι)) :
    (EuclideanSpace.sumEquivProd (swapSumVec z)).2 = (EuclideanSpace.sumEquivProd z).1 := by
  ext i
  rfl

private lemma sumEquivProd_fst_swap_gpJointMean (μ : EuclideanSpace ℝ ι) :
    (EuclideanSpace.sumEquivProd (swapSumVec (gpJointMean μ))).1 = 0 := by
  ext i
  rfl

private lemma sumEquivProd_snd_swap_gpJointMean (μ : EuclideanSpace ℝ ι) :
    (EuclideanSpace.sumEquivProd (swapSumVec (gpJointMean μ))).2 = μ := by
  ext i
  rfl

end SwapHelpers

section ConditionalDerivative

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Conditional mean $m_k = C'_\phi C_\phi^{-1} (x_k - \mu_k)$ of the GP state derivative
$\dot{x}_k$ given state vector $x_k$. -/
noncomputable def gpDerivCondMean (μ : EuclideanSpace ℝ ι) (C C_left : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (C_left * C⁻¹).toEuclideanLin (x - μ)

lemma gpDerivCondMean_def (μ : EuclideanSpace ℝ ι) (C C_left : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    gpDerivCondMean μ C C_left x = (C_left * C⁻¹).toEuclideanLin (x - μ) := rfl

@[simp, grind =]
lemma gpDerivCondMean_self (μ : EuclideanSpace ℝ ι) (C C_left : Matrix ι ι ℝ) :
    gpDerivCondMean μ C C_left μ = 0 := by
  simp [gpDerivCondMean]

/-- Conditional covariance (Schur complement) $A_k = C''_\phi - C'_\phi C_\phi^{-1} {}'C_\phi$
of the GP state derivative $\dot{x}_k$ given state vector $x_k$. -/
noncomputable def gpDerivCondCov (C C_right C_left C_dd : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  C_dd - C_left * C⁻¹ * C_right

lemma gpDerivCondCov_def (C C_right C_left C_dd : Matrix ι ι ℝ) :
    gpDerivCondCov C C_right C_left C_dd = C_dd - C_left * C⁻¹ * C_right := rfl

@[simp, grind =]
lemma gpDerivCondCov_apply (C C_right C_left C_dd : Matrix ι ι ℝ) (i j : ι) :
    gpDerivCondCov C C_right C_left C_dd i j = (C_dd - C_left * C⁻¹ * C_right) i j := rfl

private lemma gaussianCondMean_swap_gpJoint (μ : EuclideanSpace ℝ ι)
    {C C_right C_left C_dd : Matrix ι ι ℝ} (hC : C.PosDef) (x : EuclideanSpace ℝ ι) :
    (swapSumVec (gpJointMean μ)).gaussianCondMean
        ((gpJointCov C C_right C_left C_dd).submatrix (Equiv.sumComm ι ι) (Equiv.sumComm ι ι)) x =
      gpDerivCondMean μ C C_left x := by
  have hSubInr : (((gpJointCov C C_right C_left C_dd).submatrix
      (Equiv.sumComm ι ι) (Equiv.sumComm ι ι)).submatrix Sum.inr Sum.inr) = C := by
    ext i j
    rfl
  have hS₂₂ : (((gpJointCov C C_right C_left C_dd).submatrix
      (Equiv.sumComm ι ι) (Equiv.sumComm ι ι)).submatrix Sum.inr Sum.inr).PosDef := by
    rwa [hSubInr]
  rw [EuclideanSpace.gaussianCondMean_of_posDef _ hS₂₂ x,
    sumEquivProd_fst_swap_gpJointMean, sumEquivProd_snd_swap_gpJointMean, zero_add]
  rfl

private lemma gaussianCondCov_swap_gpJoint
    {C C_right C_left C_dd : Matrix ι ι ℝ} (hC : C.PosDef) :
    ((gpJointCov C C_right C_left C_dd).submatrix
      (Equiv.sumComm ι ι) (Equiv.sumComm ι ι)).gaussianCondCov =
      gpDerivCondCov C C_right C_left C_dd := by
  have hSubInr : (((gpJointCov C C_right C_left C_dd).submatrix
      (Equiv.sumComm ι ι) (Equiv.sumComm ι ι)).submatrix Sum.inr Sum.inr) = C := by
    ext i j
    rfl
  have hS₂₂ : (((gpJointCov C C_right C_left C_dd).submatrix
      (Equiv.sumComm ι ι) (Equiv.sumComm ι ι)).submatrix Sum.inr Sum.inr).PosDef := by
    rwa [hSubInr]
  rw [Matrix.gaussianCondCov_of_posDef hS₂₂]
  rfl

/-- When the joint $(x_k, \dot{x}_k)$ covariance is positive semidefinite and the state covariance
$C$ is positive definite, the Schur-complement derivative covariance `gpDerivCondCov` is positive
semidefinite. -/
theorem posSemidef_gpDerivCondCov {C C_right C_left C_dd : Matrix ι ι ℝ}
    (hJoint : (gpJointCov C C_right C_left C_dd).PosSemidef) (hC : C.PosDef) :
    (gpDerivCondCov C C_right C_left C_dd).PosSemidef := by
  rw [← gaussianCondCov_swap_gpJoint (C_right := C_right) (C_left := C_left) (C_dd := C_dd) hC]
  exact Matrix.PosSemidef.gaussianCondCov (hJoint.submatrix (Equiv.sumComm ι ι))

/-- When the joint $(x_k, \dot{x}_k)$ covariance is positive definite, the Schur-complement
derivative covariance `gpDerivCondCov` is positive definite. -/
theorem posDef_gpDerivCondCov {C C_right C_left C_dd : Matrix ι ι ℝ}
    (hJoint : (gpJointCov C C_right C_left C_dd).PosDef) :
    (gpDerivCondCov C C_right C_left C_dd).PosDef := by
  have hC : C.PosDef := hJoint.submatrix Sum.inl_injective
  rw [← gaussianCondCov_swap_gpJoint (C_right := C_right) (C_left := C_left) (C_dd := C_dd) hC]
  exact Matrix.PosDef.gaussianCondCov (hJoint.submatrix (Equiv.sumComm ι ι).injective)

/-- For any random vector $Z = (x_k, \dot{x}_k)$ with joint Gaussian law
$\mathcal{N}(\mathrm{gpJointMean}(\mu), \mathrm{gpJointCov}(C, {}'C, C', C''))$ where the joint
covariance is positive semidefinite and $C$ is positive definite, the regular conditional
distribution of $\dot{x}_k$ given $x_k$ is almost surely
$\mathcal{N}(\mathrm{gpDerivCondMean}(\mu, C, C', x), \mathrm{gpDerivCondCov}(C, {}'C, C', C''))$.
-/
theorem condDistrib_gpDeriv_given_state {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (Z : Ω → EuclideanSpace ℝ (ι ⊕ ι)) (μ : EuclideanSpace ℝ ι)
    {C C_right C_left C_dd : Matrix ι ι ℝ}
    (hZ : HasLaw Z (multivariateGaussian (gpJointMean μ) (gpJointCov C C_right C_left C_dd)) P)
    (hJoint : (gpJointCov C C_right C_left C_dd).PosSemidef) (hC : C.PosDef) :
    ∀ᵐ x ∂P.map (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).1),
      condDistrib (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2)
        (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).1) P x =
        multivariateGaussian (gpDerivCondMean μ C C_left x)
          (gpDerivCondCov C C_right C_left C_dd) := by
  have hSwapMeas : Measurable (swapSumVec (ι := ι)) := by
    unfold swapSumVec
    fun_prop
  have hSwapLaw : HasLaw (fun ω ↦ swapSumVec (Z ω))
      (multivariateGaussian (swapSumVec (gpJointMean μ))
        ((gpJointCov C C_right C_left C_dd).submatrix (Equiv.sumComm ι ι) (Equiv.sumComm ι ι)))
      P := by
    refine ⟨hSwapMeas.aemeasurable.comp_aemeasurable hZ.aemeasurable, ?_⟩
    change P.map (swapSumVec ∘ Z) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hSwapMeas.aemeasurable hZ.aemeasurable, hZ.map_eq]
    exact TauCeti.Probability.map_comp_multivariateGaussian (gpJointMean μ) hJoint
      (Equiv.sumComm ι ι)
  have hS_swap : ((gpJointCov C C_right C_left C_dd).submatrix
      (Equiv.sumComm ι ι) (Equiv.sumComm ι ι)).PosSemidef :=
    hJoint.submatrix (Equiv.sumComm ι ι)
  have hCond := TauCeti.Probability.condDistrib_multivariateGaussian
    (fun ω ↦ swapSumVec (Z ω)) (swapSumVec (gpJointMean μ)) hSwapLaw hS_swap
  have hFst : (fun ω ↦ (EuclideanSpace.sumEquivProd (swapSumVec (Z ω))).1) =
      fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2 :=
    funext fun ω ↦ sumEquivProd_fst_swapSumVec (Z ω)
  have hSnd : (fun ω ↦ (EuclideanSpace.sumEquivProd (swapSumVec (Z ω))).2) =
      fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).1 :=
    funext fun ω ↦ sumEquivProd_snd_swapSumVec (Z ω)
  rw [hFst, hSnd] at hCond
  filter_upwards [hCond] with x hx
  rw [hx, EuclideanSpace.gaussianCondKernel_apply,
    gaussianCondMean_swap_gpJoint μ hC x, gaussianCondCov_swap_gpJoint hC]

end ConditionalDerivative

/-! ### Discrepancy counterexamples for printed cross-covariance transpose formulas -/

section DiscrepancyCounterexamples

/-- Squared-exponential (RBF) kernel $K_{\mathrm{RBF}}(s, s') = \exp(-(s - s')^2 / 2)$. -/
noncomputable def rbfKernel (s s' : ℝ) : ℝ :=
  Real.exp (-(s - s') ^ 2 / 2)

lemma rbfKernel_def (s s' : ℝ) :
    rbfKernel s s' = Real.exp (-(s - s') ^ 2 / 2) := rfl

@[simp, grind =]
lemma rbfKernel_self (s : ℝ) :
    rbfKernel s s = 1 := by
  simp [rbfKernel]

lemma rbfKernel_symm (s s' : ℝ) :
    rbfKernel s s' = rbfKernel s' s := by
  rw [rbfKernel, rbfKernel]
  congr 1
  ring

private lemma deriv_rbfKernel_left (s s' : ℝ) :
    deriv (fun u ↦ rbfKernel u s') s = -(s - s') * rbfKernel s s' := by
  have hInner : HasDerivAt (fun u ↦ -(u - s') ^ 2 / 2) (-(s - s')) s := by
    convert ((((hasDerivAt_id s).sub_const s').pow 2).neg.div_const 2) using 1
    · ext u
      simp
    · simp only [id_eq]
      ring
  have hExp : HasDerivAt (fun u ↦ rbfKernel u s') (rbfKernel s s' * -(s - s')) s := by
    simpa [rbfKernel] using hInner.exp
  rw [hExp.deriv]
  ring

private lemma deriv_rbfKernel_right (s s' : ℝ) :
    deriv (fun u' ↦ rbfKernel s u') s' = (s - s') * rbfKernel s s' := by
  have hInner : HasDerivAt (fun u' ↦ -(s - u') ^ 2 / 2) (s - s') s' := by
    convert ((((hasDerivAt_id s').const_sub s).pow 2).neg.div_const 2) using 1
    · ext u'
      simp
    · simp only [id_eq]
      ring
  have hExp : HasDerivAt (fun u' ↦ rbfKernel s u') (rbfKernel s s' * (s - s')) s' := by
    simpa [rbfKernel] using hInner.exp
  rw [hExp.deriv]
  ring

private lemma deriv_rbfKernel_second (s s' : ℝ) :
    deriv (fun u ↦ deriv (fun u' ↦ rbfKernel u u') s') s =
      (1 - (s - s') ^ 2) * rbfKernel s s' := by
  have hEq : (fun u ↦ deriv (fun u' ↦ rbfKernel u u') s') =
      fun u ↦ (u - s') * rbfKernel u s' :=
    funext fun u ↦ deriv_rbfKernel_right u s'
  rw [hEq]
  have h1 : HasDerivAt (fun u ↦ u - s') 1 s := by
    simpa using (hasDerivAt_id s).sub_const s'
  have h2 : HasDerivAt (fun u ↦ rbfKernel u s') (-(s - s') * rbfKernel s s') s := by
    have hInner : HasDerivAt (fun u ↦ -(u - s') ^ 2 / 2) (-(s - s')) s := by
      convert ((((hasDerivAt_id s).sub_const s').pow 2).neg.div_const 2) using 1
      · ext u; simp
      · simp only [id_eq]; ring
    convert hInner.exp using 1
    · ext u; rfl
    · rw [rbfKernel_def]; ring
  have hMul : HasDerivAt (fun u ↦ (u - s') * rbfKernel u s')
      (1 * rbfKernel s s' + (s - s') * (-(s - s') * rbfKernel s s')) s :=
    h1.mul h2
  rw [hMul.deriv]
  ring

private lemma gpCovMatrix_rbf_zero_one :
    gpCovMatrix rbfKernel ![0, 1] =
      Matrix.of ![![1, Real.exp (-1 / 2)], ![Real.exp (-1 / 2), 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gpCovMatrix, rbfKernel]

private lemma gpDerivLeftCovMatrix_rbf_zero_one :
    gpDerivLeftCovMatrix rbfKernel ![0, 1] =
      Matrix.of ![![0, Real.exp (-1 / 2)], ![-Real.exp (-1 / 2), 0]] := by
  ext i j
  rw [gpDerivLeftCovMatrix_apply, deriv_rbfKernel_left]
  fin_cases i <;> fin_cases j <;> simp [rbfKernel]

private lemma gpDerivRightCovMatrix_rbf_zero_one :
    gpDerivRightCovMatrix rbfKernel ![0, 1] =
      Matrix.of ![![0, -Real.exp (-1 / 2)], ![Real.exp (-1 / 2), 0]] := by
  ext i j
  rw [gpDerivRightCovMatrix_apply, deriv_rbfKernel_right]
  fin_cases i <;> fin_cases j <;> simp [rbfKernel]

private lemma gpDerivSecondCovMatrix_rbf_zero_one :
    gpDerivSecondCovMatrix rbfKernel ![0, 1] = Matrix.of ![![1, 0], ![0, 1]] := by
  ext i j
  rw [gpDerivSecondCovMatrix_apply, deriv_rbfKernel_second]
  fin_cases i <;> fin_cases j <;> simp [rbfKernel]

/-- At observation times $t = (0, 1)$, the state covariance matrix of `rbfKernel` is positive
definite. -/
theorem posDef_gpCovMatrix_rbfKernel_zero_one :
    (gpCovMatrix rbfKernel ![0, 1]).PosDef := by
  rw [gpCovMatrix_rbf_zero_one, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · simp only [star_trivial, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    set a := Real.exp (-1 / 2)
    have ha_pos : 0 < a := Real.exp_pos _
    have ha_lt_one : a < 1 := by
      rw [Real.exp_lt_one_iff]
      norm_num
    have ha_sq : a ^ 2 < 1 := by nlinarith
    have hDecomp : x 0 * (1 * x 0 + a * x 1) + x 1 * (a * x 0 + 1 * x 1) =
        (x 0 + a * x 1) ^ 2 + (1 - a ^ 2) * x 1 ^ 2 := by ring
    rw [hDecomp]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := by
        intro hx0
        apply hx
        ext k
        fin_cases k <;> assumption
      rw [hx1]
      simp only [mul_zero, add_zero, zero_pow two_ne_zero]
      exact sq_pos_of_ne_zero hx0
    · have h2 : 0 < (1 - a ^ 2) * x 1 ^ 2 := mul_pos (by linarith) (sq_pos_of_ne_zero hx1)
      linarith [sq_nonneg (x 0 + a * x 1)]

/-- At observation times $t = (0, 1)$, the joint $4 \times 4$ state-and-derivative covariance matrix
of `rbfKernel` is positive semidefinite (in fact positive definite). -/
theorem posSemidef_gpJointCov_rbfKernel_zero_one :
    (gpJointCov (gpCovMatrix rbfKernel ![0, 1]) (gpDerivRightCovMatrix rbfKernel ![0, 1])
      (gpDerivLeftCovMatrix rbfKernel ![0, 1])
      (gpDerivSecondCovMatrix rbfKernel ![0, 1])).PosSemidef := by
  let C := gpCovMatrix rbfKernel ![0, 1]
  let Cr := gpDerivRightCovMatrix rbfKernel ![0, 1]
  let Cl := gpDerivLeftCovMatrix rbfKernel ![0, 1]
  let Cdd := gpDerivSecondCovMatrix rbfKernel ![0, 1]
  have hC : C.PosDef := posDef_gpCovMatrix_rbfKernel_zero_one
  let _ : Invertible C := hC.isUnit.invertible
  have hCrH : Crᴴ = Cl := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Cr, Cl, gpDerivRightCovMatrix_rbf_zero_one, gpDerivLeftCovMatrix_rbf_zero_one]
  rw [gpJointCov_def]
  change (Matrix.fromBlocks C Cr Cl Cdd).PosSemidef
  rw [← hCrH, Matrix.PosDef.fromBlocks₁₁ Cr Cdd hC, hCrH]
  set a := Real.exp (-1 / 2) with ha_def
  have ha_pos : 0 < a := Real.exp_pos _
  have ha_lt_one : a < 1 := by rw [ha_def, Real.exp_lt_one_iff]; norm_num
  have hdetC : C.det = 1 - a ^ 2 := by
    dsimp only [C]
    rw [gpCovMatrix_rbf_zero_one, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ← ha_def]
    ring
  have hdet_pos : 0 < 1 - a ^ 2 := by nlinarith
  have hSchur : Cdd - Cl * C⁻¹ * Cr =
      Matrix.of ![![1 - a ^ 2 / (1 - a ^ 2), -a ^ 3 / (1 - a ^ 2)],
        ![-a ^ 3 / (1 - a ^ 2), 1 - a ^ 2 / (1 - a ^ 2)]] := by
    rw [Matrix.inv_def, hdetC]
    dsimp only [C, Cr, Cl, Cdd]
    rw [gpCovMatrix_rbf_zero_one, gpDerivLeftCovMatrix_rbf_zero_one,
      gpDerivRightCovMatrix_rbf_zero_one, gpDerivSecondCovMatrix_rbf_zero_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.adjugate_fin_two, Ring.inverse_eq_inv', ← ha_def] <;>
      ring
  rw [hSchur, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · simp only [star_trivial, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have ha_le : a ≤ 8 / 13 := by
      have hquad := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have hexp_half : (13 / 8 : ℝ) ≤ Real.exp (1 / 2) := by linarith
      have ha_inv : a = (Real.exp (1 / 2))⁻¹ := by
        rw [ha_def, ← Real.exp_neg]
        congr 1
        norm_num
      rw [ha_inv]
      have h138 : (8 / 13 : ℝ) = (13 / 8 : ℝ)⁻¹ := by norm_num
      rw [h138]
      exact inv_anti₀ (by norm_num) hexp_half
    set p := 1 - a ^ 2 / (1 - a ^ 2)
    set r := a ^ 3 / (1 - a ^ 2)
    have hr_nonneg : 0 ≤ r := div_nonneg (by positivity) hdet_pos.le
    have hp_sub_r : 0 ≤ p - r := by
      have hnum : p - r = (1 - 2 * a ^ 2 - a ^ 3) / (1 - a ^ 2) := by
        dsimp [p, r]
        field_simp [hdet_pos.ne']
        ring
      rw [hnum]
      apply div_nonneg _ hdet_pos.le
      have ha2_le : a ^ 2 ≤ (8 / 13) ^ 2 := by nlinarith
      have ha3_le : a ^ 3 ≤ (8 / 13) ^ 3 := by nlinarith
      linarith
    have hQuad : x 0 * (p * x 0 + (-a ^ 3 / (1 - a ^ 2)) * x 1) +
        x 1 * ((-a ^ 3 / (1 - a ^ 2)) * x 0 + p * x 1) =
        (p - r) * (x 0 ^ 2 + x 1 ^ 2) + r * (x 0 - x 1) ^ 2 := by
      dsimp [r]
      ring
    rw [hQuad]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 0 - x 1)]

/-- At $t = (0, 1)$, $\mu = 0$, and $x = (0, 1)$, the printed formula ${}'C_\phi C_\phi^{-1} x$
equals the negative of `gpDerivCondMean` for `rbfKernel`. -/
theorem rbfKernel_printed_mean_eq_neg_gpDerivCondMean :
    let t : Fin 2 → ℝ := ![0, 1]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    (gpDerivRightCovMatrix rbfKernel t * (gpCovMatrix rbfKernel t)⁻¹).toEuclideanLin x =
      -gpDerivCondMean 0 (gpCovMatrix rbfKernel t) (gpDerivLeftCovMatrix rbfKernel t) x := by
  intro t x
  have hNeg : gpDerivRightCovMatrix rbfKernel t = -gpDerivLeftCovMatrix rbfKernel t := by
    change gpDerivRightCovMatrix rbfKernel ![0, 1] = -gpDerivLeftCovMatrix rbfKernel ![0, 1]
    rw [gpDerivRightCovMatrix_rbf_zero_one, gpDerivLeftCovMatrix_rbf_zero_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [gpDerivCondMean_def, sub_zero, hNeg, Matrix.neg_mul, map_neg, LinearMap.neg_apply]

/-- Counterexample to the printed derivative conditional mean formula: for `rbfKernel` at
$t = (0, 1)$, $\mu = 0$, and $x = (0, 1)$, ${}'C_\phi C_\phi^{-1} (x - \mu) \neq
\mathrm{gpDerivCondMean}(\mu, C_\phi, C'_\phi, x)$. -/
theorem rbfKernel_printed_mean_ne_gpDerivCondMean :
    let t : Fin 2 → ℝ := ![0, 1]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    (gpDerivRightCovMatrix rbfKernel t * (gpCovMatrix rbfKernel t)⁻¹).toEuclideanLin x ≠
      gpDerivCondMean 0 (gpCovMatrix rbfKernel t) (gpDerivLeftCovMatrix rbfKernel t) x := by
  intro t x hEq
  have hNeg := rbfKernel_printed_mean_eq_neg_gpDerivCondMean
  dsimp only at hNeg
  rw [hNeg] at hEq
  have hZero : gpDerivCondMean 0 (gpCovMatrix rbfKernel ![0, 1])
      (gpDerivLeftCovMatrix rbfKernel ![0, 1]) (WithLp.toLp 2 ![0, 1]) 0 = 0 := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hEq
    simp only [PiLp.neg_apply, t, x] at h0
    linarith
  have hC : (gpCovMatrix rbfKernel ![0, 1]).PosDef := posDef_gpCovMatrix_rbfKernel_zero_one
  have hdet_ne : (gpCovMatrix rbfKernel ![0, 1]).det ≠ 0 := hC.det_pos.ne'
  rw [gpDerivCondMean_def, sub_zero] at hZero
  have hEval : ((gpDerivLeftCovMatrix rbfKernel ![0, 1] *
      (gpCovMatrix rbfKernel ![0, 1])⁻¹).toEuclideanLin (WithLp.toLp 2 ![0, 1])) 0 =
      Real.exp (-1 / 2) / (gpCovMatrix rbfKernel ![0, 1]).det := by
    change ((gpDerivLeftCovMatrix rbfKernel ![0, 1] *
      (gpCovMatrix rbfKernel ![0, 1])⁻¹) *ᵥ ![0, 1]) 0 = _
    rw [Matrix.inv_def, gpDerivLeftCovMatrix_rbf_zero_one, gpCovMatrix_rbf_zero_one]
    simp only [Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.smul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Ring.inverse_eq_inv', smul_eq_mul]
    ring
  rw [hEval] at hZero
  exact div_ne_zero (Real.exp_pos _).ne' hdet_ne hZero

/-- Smooth non-stationary positive-definite kernel $K_{\mathrm{aff}}(s, s') = 1 + 4 s s'$
corresponding to the random affine trajectory $x(s) = \xi_0 + 2 \xi_1 s$ with independent standard
Gaussian $\xi_0, \xi_1$. -/
def affineLinearKernel (s s' : ℝ) : ℝ :=
  1 + 4 * s * s'

lemma affineLinearKernel_def (s s' : ℝ) :
    affineLinearKernel s s' = 1 + 4 * s * s' := rfl

@[simp, grind =]
lemma affineLinearKernel_apply (s s' : ℝ) :
    affineLinearKernel s s' = 1 + 4 * s * s' := rfl

private lemma deriv_affineLinearKernel_left (s s' : ℝ) :
    deriv (fun u ↦ affineLinearKernel u s') s = 4 * s' := by
  have h : HasDerivAt (fun u ↦ 1 + 4 * u * s') (4 * s') s := by
    convert ((hasDerivAt_const s (1 : ℝ)).add
      (((hasDerivAt_id s).const_mul 4).mul_const s')) using 1
    · ext u; simp [mul_assoc]
    · ring
  exact h.deriv

private lemma deriv_affineLinearKernel_right (s s' : ℝ) :
    deriv (fun u' ↦ affineLinearKernel s u') s' = 4 * s := by
  have h : HasDerivAt (fun u' ↦ 1 + 4 * s * u') (4 * s) s' := by
    convert ((hasDerivAt_const s' (1 : ℝ)).add
      ((hasDerivAt_id s').const_mul (4 * s))) using 1
    · ext u'; simp
    · ring
  exact h.deriv

private lemma deriv_affineLinearKernel_second (s s' : ℝ) :
    deriv (fun u ↦ deriv (fun u' ↦ affineLinearKernel u u') s') s = 4 := by
  have hEq : (fun u ↦ deriv (fun u' ↦ affineLinearKernel u u') s') = fun u ↦ 4 * u :=
    funext fun u ↦ deriv_affineLinearKernel_right u s'
  rw [hEq]
  have h : HasDerivAt (fun u : ℝ ↦ 4 * u) 4 s := by
    simpa using (hasDerivAt_id s).const_mul 4
  exact h.deriv

private lemma gpCovMatrix_affineLinear_zero_one :
    gpCovMatrix affineLinearKernel ![0, 1] = Matrix.of ![![1, 1], ![1, 5]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gpCovMatrix, affineLinearKernel]
  norm_num

private lemma gpDerivLeftCovMatrix_affineLinear_zero_one :
    gpDerivLeftCovMatrix affineLinearKernel ![0, 1] = Matrix.of ![![0, 4], ![0, 4]] := by
  ext i j
  rw [gpDerivLeftCovMatrix_apply, deriv_affineLinearKernel_left]
  fin_cases i <;> fin_cases j <;> simp

private lemma gpDerivRightCovMatrix_affineLinear_zero_one :
    gpDerivRightCovMatrix affineLinearKernel ![0, 1] = Matrix.of ![![0, 0], ![4, 4]] := by
  ext i j
  rw [gpDerivRightCovMatrix_apply, deriv_affineLinearKernel_right]
  fin_cases i <;> fin_cases j <;> simp

private lemma gpDerivSecondCovMatrix_affineLinear_zero_one :
    gpDerivSecondCovMatrix affineLinearKernel ![0, 1] = Matrix.of ![![4, 4], ![4, 4]] := by
  ext i j
  rw [gpDerivSecondCovMatrix_apply, deriv_affineLinearKernel_second]
  fin_cases i <;> fin_cases j <;> simp

/-- At observation times $t = (0, 1)$, the state covariance matrix of `affineLinearKernel` equals
$\begin{bmatrix} 1 & 1 \\ 1 & 5 \end{bmatrix}$ and is positive definite. -/
theorem posDef_gpCovMatrix_affineLinearKernel_zero_one :
    (gpCovMatrix affineLinearKernel ![0, 1]).PosDef := by
  rw [gpCovMatrix_affineLinear_zero_one, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · simp only [star_trivial, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hEq : x 0 * (1 * x 0 + 1 * x 1) + x 1 * (1 * x 0 + 5 * x 1) =
        (x 0 + x 1) ^ 2 + 4 * x 1 ^ 2 := by ring
    rw [hEq]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := by
        intro hx0
        apply hx
        ext k
        fin_cases k <;> assumption
      rw [hx1]
      simp only [add_zero, zero_pow two_ne_zero, mul_zero]
      exact sq_pos_of_ne_zero hx0
    · have h2 : 0 < 4 * x 1 ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hx1)
      linarith [sq_nonneg (x 0 + x 1)]

/-- At observation times $t = (0, 1)$, the $4 \times 4$ joint covariance matrix of
`affineLinearKernel` factors as $B B^{\mathsf{H}}$ for the feature map of
$x(s) = \xi_0 + 2 \xi_1 s$, hence is positive semidefinite. -/
theorem posSemidef_gpJointCov_affineLinearKernel_zero_one :
    (gpJointCov (gpCovMatrix affineLinearKernel ![0, 1])
      (gpDerivRightCovMatrix affineLinearKernel ![0, 1])
      (gpDerivLeftCovMatrix affineLinearKernel ![0, 1])
      (gpDerivSecondCovMatrix affineLinearKernel ![0, 1])).PosSemidef := by
  let B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℝ := Matrix.of fun r c ↦
    match r, c with
    | Sum.inl 0, 0 => 1
    | Sum.inl 0, 1 => 0
    | Sum.inl 1, 0 => 1
    | Sum.inl 1, 1 => 2
    | Sum.inr _, 0 => 0
    | Sum.inr _, 1 => 2
  have hFact : gpJointCov (gpCovMatrix affineLinearKernel ![0, 1])
      (gpDerivRightCovMatrix affineLinearKernel ![0, 1])
      (gpDerivLeftCovMatrix affineLinearKernel ![0, 1])
      (gpDerivSecondCovMatrix affineLinearKernel ![0, 1]) = B * Bᴴ := by
    rw [gpCovMatrix_affineLinear_zero_one, gpDerivRightCovMatrix_affineLinear_zero_one,
      gpDerivLeftCovMatrix_affineLinear_zero_one, gpDerivSecondCovMatrix_affineLinear_zero_one]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.mul_apply, Fin.sum_univ_two, Function.swap] <;> norm_num
  rw [hFact]
  exact Matrix.posSemidef_self_mul_conjTranspose B

/-- For `affineLinearKernel` at $t = (0, 1)$, the $(1, 1)$ entry of the printed transposed
conditional covariance formula $C''_\phi - {}'C_\phi C_\phi^{-1} C'_\phi$ equals $-12$. -/
theorem affineLinearKernel_printed_cov_one_one_eq_neg_twelve :
    let t : Fin 2 → ℝ := ![0, 1]
    (gpDerivSecondCovMatrix affineLinearKernel t -
      gpDerivRightCovMatrix affineLinearKernel t * (gpCovMatrix affineLinearKernel t)⁻¹ *
        gpDerivLeftCovMatrix affineLinearKernel t) 1 1 = -12 := by
  intro t
  change (gpDerivSecondCovMatrix affineLinearKernel ![0, 1] -
    gpDerivRightCovMatrix affineLinearKernel ![0, 1] * (gpCovMatrix affineLinearKernel ![0, 1])⁻¹ *
      gpDerivLeftCovMatrix affineLinearKernel ![0, 1]) 1 1 = -12
  have hdet : (gpCovMatrix affineLinearKernel ![0, 1]).det = 4 := by
    rw [gpCovMatrix_affineLinear_zero_one, Matrix.det_fin_two]
    norm_num
  rw [Matrix.inv_def, hdet, gpCovMatrix_affineLinear_zero_one,
    gpDerivLeftCovMatrix_affineLinear_zero_one, gpDerivRightCovMatrix_affineLinear_zero_one,
    gpDerivSecondCovMatrix_affineLinear_zero_one]
  simp only [Matrix.adjugate_fin_two, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Ring.inverse_eq_inv', smul_eq_mul]
  norm_num

/-- Counterexample to the printed derivative conditional covariance formula: for
`affineLinearKernel` at $t = (0, 1)$, the matrix $C''_\phi - {}'C_\phi C_\phi^{-1} C'_\phi$ is not
positive semidefinite (whereas `gpDerivCondCov` is positive semidefinite). -/
theorem not_posSemidef_affineLinearKernel_printed_cov :
    let t : Fin 2 → ℝ := ![0, 1]
    ¬ (gpDerivSecondCovMatrix affineLinearKernel t -
      gpDerivRightCovMatrix affineLinearKernel t * (gpCovMatrix affineLinearKernel t)⁻¹ *
        gpDerivLeftCovMatrix affineLinearKernel t).PosSemidef := by
  intro t hPSD
  have hDiag := hPSD.diag_nonneg (i := (1 : Fin 2))
  have hVal := affineLinearKernel_printed_cov_one_one_eq_neg_twelve
  dsimp only at hVal
  linarith

end DiscrepancyCounterexamples

/-! ### Closed-form GP marginal log-likelihood and Gaussian convolution -/

section PosDefAddSmulOne

variable {ι : Type*} [DecidableEq ι]

/-- Adding isotropic positive observation variance $\sigma_{\mathrm{var}} I$ to a
positive-semidefinite kernel matrix $C$ produces a positive-definite covariance matrix. -/
theorem posDef_add_smul_one {C : Matrix ι ι ℝ} (hC : C.PosSemidef) {σ_var : ℝ}
    (hσ : 0 < σ_var) :
    (C + σ_var • (1 : Matrix ι ι ℝ)).PosDef :=
  Matrix.PosDef.posSemidef_add hC (Matrix.PosDef.one.smul hσ)

end PosDefAddSmulOne

section MarginalLogLikelihoodAndConvolution

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Convolving the zero-mean GP prior $\mathcal{N}(0, C)$ with isotropic observation noise
$\mathcal{N}(0, \sigma_{\mathrm{var}} I)$ yields $\mathcal{N}(0, C + \sigma_{\mathrm{var}} I)$. -/
theorem multivariateGaussian_zero_conv_smul_one {C : Matrix ι ι ℝ} (hC : C.PosSemidef)
    {σ_var : ℝ} (hσ : 0 < σ_var) :
    (multivariateGaussian 0 C) ∗ (multivariateGaussian 0 (σ_var • (1 : Matrix ι ι ℝ))) =
      multivariateGaussian 0 (C + σ_var • (1 : Matrix ι ι ℝ)) := by
  have h2 : (σ_var • (1 : Matrix ι ι ℝ)).PosSemidef := (Matrix.PosDef.one.smul hσ).posSemidef
  simpa only [zero_add] using
    TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian 0 0 hC h2

/-- Closed-form GP marginal log-likelihood: for positive-semidefinite $C$ and
$\sigma_{\mathrm{var}} > 0$, the log-density of $\mathcal{N}(0, C + \sigma_{\mathrm{var}} I)$ at
$y$ equals $-\frac{1}{2} \langle y, (C + \sigma_{\mathrm{var}} I)^{-1} y \rangle
- \frac{1}{2} \log \det(C + \sigma_{\mathrm{var}} I) - \frac{|\iota|}{2} \log(2\pi)$. -/
theorem log_multivariateGaussianPDFReal_add_smul_one {C : Matrix ι ι ℝ} (hC : C.PosSemidef)
    {σ_var : ℝ} (hσ : 0 < σ_var) (y : EuclideanSpace ℝ ι) :
    Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0
        (C + σ_var • (1 : Matrix ι ι ℝ)) y) =
      -(1 / 2 : ℝ) * ⟪y, (C + σ_var • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin y⟫_ℝ -
        (1 / 2 : ℝ) * Real.log (C + σ_var • (1 : Matrix ι ι ℝ)).det -
        (Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi) := by
  have hPos : (C + σ_var • (1 : Matrix ι ι ℝ)).PosDef := posDef_add_smul_one hC hσ
  have hDet : 0 < (C + σ_var • (1 : Matrix ι ι ℝ)).det := hPos.det_pos
  have hTwoPi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [sub_zero, Real.log_mul (mul_pos (Real.rpow_pos_of_pos hTwoPi _)
      (Real.rpow_pos_of_pos hDet _)).ne' (Real.exp_pos _).ne',
    Real.log_mul (Real.rpow_pos_of_pos hTwoPi _).ne' (Real.rpow_pos_of_pos hDet _).ne',
    Real.log_rpow hTwoPi, Real.log_rpow hDet, Real.log_exp]
  ring

private lemma continuous_multivariateGaussianPDFReal (m : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) :
    Continuous (TauCeti.Probability.multivariateGaussianPDFReal m S) := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  have hlin : Continuous (fun x : EuclideanSpace ℝ ι ↦ S⁻¹.toEuclideanLin (x - m)) :=
    S⁻¹.toEuclideanLin.toContinuousLinearMap.continuous.comp (continuous_id.sub continuous_const)
  fun_prop

private lemma integral_multivariateGaussianPDFReal_eq_one (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ∫ x, TauCeti.Probability.multivariateGaussianPDFReal m S x = 1 := by
  have hmeas := TauCeti.Probability.measurable_multivariateGaussianPDFReal m S
  have hnn : ∀ x, 0 ≤ TauCeti.Probability.multivariateGaussianPDFReal m S x :=
    TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S
  have hwd := TauCeti.Probability.multivariateGaussian_eq_withDensity hS m
  have hprob : IsProbabilityMeasure (volume.withDensity
      (TauCeti.Probability.multivariateGaussianPDF m S)) := by
    rw [← hwd]
    infer_instance
  have huniv := hprob.measure_univ
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
  simp only [TauCeti.Probability.multivariateGaussianPDF_def] at huniv
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnn)
    hmeas.aestronglyMeasurable, huniv, ENNReal.toReal_one]

private lemma integrable_multivariateGaussianPDFReal (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Integrable (TauCeti.Probability.multivariateGaussianPDFReal m S) volume := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_multivariateGaussianPDFReal_eq_one m hS]
  exact one_ne_zero

private lemma multivariateGaussianPDFReal_le_const (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ ι) :
    ‖TauCeti.Probability.multivariateGaussianPDFReal m S x‖ ≤
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) := by
  have hNonneg := TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S x
  rw [Real.norm_of_nonneg hNonneg, TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  have hInvPos : S⁻¹.PosDef := hS.inv
  have hQuadNonneg : 0 ≤ ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
      dotProduct_comm]
    simpa using hInvPos.posSemidef.re_dotProduct_nonneg (x - m).ofLp
  have hExpLe : Real.exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫_ℝ / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  have hConstPos : 0 ≤ (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) := by
    have hDet : 0 < S.det := hS.det_pos
    positivity
  exact mul_le_of_le_one_right hConstPos hExpLe

private lemma multivariateGaussianPDFReal_zero_symm (S : Matrix ι ι ℝ)
    (x y : EuclideanSpace ℝ ι) :
    TauCeti.Probability.multivariateGaussianPDFReal x S y =
      TauCeti.Probability.multivariateGaussianPDFReal 0 S (y - x) := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [sub_zero]

private lemma multivariateGaussianPDFReal_comm_args (S : Matrix ι ι ℝ)
    (x y : EuclideanSpace ℝ ι) :
    TauCeti.Probability.multivariateGaussianPDFReal x S y =
      TauCeti.Probability.multivariateGaussianPDFReal y S x := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  have hSub : y - x = -(x - y) := by abel
  rw [hSub, map_neg, inner_neg_left, inner_neg_right, neg_neg]

/-- Exact Gaussian gradient-matching convolution identity: for positive-definite $A$ and
$\lambda > 0$, integrating $\mathcal{N}(\dot{x} \mid m, A)\,
\mathcal{N}(f \mid \dot{x}, \lambda I)$ over $\dot{x}$ yields
$\mathcal{N}(f \mid m, A + \lambda I)$. -/
theorem integral_multivariateGaussianPDFReal_mul_smul_one {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {lam : ℝ} (hlam : 0 < lam) (m f : EuclideanSpace ℝ ι) :
    ∫ xdot, TauCeti.Probability.multivariateGaussianPDFReal m A xdot *
        TauCeti.Probability.multivariateGaussianPDFReal xdot (lam • (1 : Matrix ι ι ℝ)) f =
      TauCeti.Probability.multivariateGaussianPDFReal m (A + lam • (1 : Matrix ι ι ℝ)) f := by
  let L := lam • (1 : Matrix ι ι ℝ)
  have hL : L.PosDef := Matrix.PosDef.one.smul hlam
  have hAL : (A + L).PosDef := hA.add hL
  let p := TauCeti.Probability.multivariateGaussianPDFReal m A
  let q := TauCeti.Probability.multivariateGaussianPDFReal 0 L
  have hp_int : Integrable p volume := integrable_multivariateGaussianPDFReal m hA
  have hq_cont : Continuous q := continuous_multivariateGaussianPDFReal 0 L
  have hq_bdd : ∀ z, ‖q z‖ ≤ (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
      L.det ^ (-(1 : ℝ) / 2) := multivariateGaussianPDFReal_le_const 0 hL
  have hconv_ex : ConvolutionExists p q (ContinuousLinearMap.mul ℝ ℝ) volume :=
    convolutionExists_of_integrable_of_ae_norm_le (ContinuousLinearMap.mul ℝ ℝ)
      hp_int hq_cont.aestronglyMeasurable (Filter.Eventually.of_forall hq_bdd)
  have hconv_cont : Continuous (p ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] q) :=
    BddAbove.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℝ ℝ)
      ⟨_, Set.forall_mem_range.2 hq_bdd⟩ hp_int hq_cont
  have hp0 : 0 ≤ p := fun z ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg m A z
  have hq0 : 0 ≤ q := fun z ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 L z
  have hwd_conv :
      volume.withDensity (fun z ↦ ENNReal.ofReal (p z)) ∗
          volume.withDensity (fun z ↦ ENNReal.ofReal (q z)) =
        volume.withDensity (fun z ↦
          ENNReal.ofReal ((p ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] q) z)) :=
    conv_withDensity_ofReal_eq_withDensity_convolution
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal m A)
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 L)
      hp0 hq0 (Filter.Eventually.of_forall hconv_ex)
  have hwd_eq :
      volume.withDensity (fun z ↦
          ENNReal.ofReal ((p ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] q) z)) =
        volume.withDensity (fun z ↦ ENNReal.ofReal
          (TauCeti.Probability.multivariateGaussianPDFReal m (A + L) z)) := by
    rw [← hwd_conv]
    have hp_pdf : (fun z ↦ ENNReal.ofReal (p z)) =
        TauCeti.Probability.multivariateGaussianPDF m A :=
      (TauCeti.Probability.multivariateGaussianPDF_def m A).symm
    have hq_pdf : (fun z ↦ ENNReal.ofReal (q z)) =
        TauCeti.Probability.multivariateGaussianPDF 0 L :=
      (TauCeti.Probability.multivariateGaussianPDF_def 0 L).symm
    have hAL_pdf : (fun z ↦ ENNReal.ofReal
        (TauCeti.Probability.multivariateGaussianPDFReal m (A + L) z)) =
        TauCeti.Probability.multivariateGaussianPDF m (A + L) :=
      (TauCeti.Probability.multivariateGaussianPDF_def m (A + L)).symm
    rw [hp_pdf, hq_pdf, hAL_pdf,
      ← TauCeti.Probability.multivariateGaussian_eq_withDensity hA m,
      ← TauCeti.Probability.multivariateGaussian_eq_withDensity hL 0,
      TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian m 0
        hA.posSemidef hL.posSemidef, add_zero,
      TauCeti.Probability.multivariateGaussian_eq_withDensity hAL m]
  have hpt_eq : (p ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] q) =
      TauCeti.Probability.multivariateGaussianPDFReal m (A + L) := by
    refine continuous_eq_of_withDensity_ofReal_eq hconv_cont
      (continuous_multivariateGaussianPDFReal m (A + L)) (fun z ↦ ?_)
      (fun z ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg m (A + L) z) hwd_eq
    rw [convolution_def]
    exact integral_nonneg fun y ↦ mul_nonneg (hp0 y) (hq0 (z - y))
  have hf_eq := congrFun hpt_eq f
  rw [convolution_def] at hf_eq
  rw [← hf_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun xdot ↦ ?_)
  dsimp only [p, q, ContinuousLinearMap.mul_apply']
  rw [multivariateGaussianPDFReal_zero_symm L xdot f]

/-- Symmetric form of the Gaussian gradient-matching convolution identity, matching the Product of
Experts integrand $\int \mathcal{N}(\dot{x} \mid m, A)\, \mathcal{N}(\dot{x} \mid f, \lambda I)\,
d\dot{x} = \mathcal{N}(f \mid m, A + \lambda I)$. -/
theorem integral_poe_gradient_matching {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {lam : ℝ} (hlam : 0 < lam) (m f : EuclideanSpace ℝ ι) :
    ∫ xdot, TauCeti.Probability.multivariateGaussianPDFReal m A xdot *
        TauCeti.Probability.multivariateGaussianPDFReal f (lam • (1 : Matrix ι ι ℝ)) xdot =
      TauCeti.Probability.multivariateGaussianPDFReal m (A + lam • (1 : Matrix ι ι ℝ)) f := by
  have hcongr : (fun xdot ↦ TauCeti.Probability.multivariateGaussianPDFReal m A xdot *
        TauCeti.Probability.multivariateGaussianPDFReal f (lam • (1 : Matrix ι ι ℝ)) xdot) =
      fun xdot ↦ TauCeti.Probability.multivariateGaussianPDFReal m A xdot *
        TauCeti.Probability.multivariateGaussianPDFReal xdot (lam • (1 : Matrix ι ι ℝ)) f := by
    funext xdot
    rw [multivariateGaussianPDFReal_comm_args _ f xdot]
  rw [hcongr]
  exact integral_multivariateGaussianPDFReal_mul_smul_one hA hlam m f

end MarginalLogLikelihoodAndConvolution

/-! ### Observation likelihood, FGPGM posterior marginalization, and PoE independence -/

section ObservationLikelihoodDef

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

/-- Multi-state Gaussian observation likelihood density
$P(Y \mid X, \sigma) = \prod_k \prod_t \mathcal{N}(y_k(t) \mid x_k(t), \sigma^2)$. -/
noncomputable def obsLikelihoodDensity (X Y : κ → EuclideanSpace ℝ ι) (σ : ℝ) : ℝ :=
  ∏ k, ∏ i, gaussianPDFReal (X k i) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) (Y k i)

lemma obsLikelihoodDensity_def (X Y : κ → EuclideanSpace ℝ ι) (σ : ℝ) :
    obsLikelihoodDensity X Y σ =
      ∏ k, ∏ i, gaussianPDFReal (X k i) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) (Y k i) := rfl

@[simp, grind =]
lemma obsLikelihoodDensity_apply (X Y : κ → EuclideanSpace ℝ ι) (σ : ℝ) :
    obsLikelihoodDensity X Y σ =
      ∏ k, ∏ i, gaussianPDFReal (X k i) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) (Y k i) := rfl

end ObservationLikelihoodDef

section ObservationLikelihoodIso

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]

/-- When $\sigma \neq 0$, each state's product of scalar observation Gaussian densities equals the
isotropic multivariate Gaussian density $\mathcal{N}(y_k \mid x_k, \sigma^2 I)$, so
`obsLikelihoodDensity` factors as $\prod_k \mathcal{N}(y_k \mid x_k, \sigma^2 I)$. -/
theorem obsLikelihoodDensity_eq_prod_multivariateGaussianPDFReal (X Y : κ → EuclideanSpace ℝ ι)
    {σ : ℝ} (hσ : σ ≠ 0) :
    obsLikelihoodDensity X Y σ =
      ∏ k, TauCeti.Probability.multivariateGaussianPDFReal (X k)
        ((σ ^ 2) • (1 : Matrix ι ι ℝ)) (Y k) := by
  rw [obsLikelihoodDensity_def]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hTwoPi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hDet : ((σ ^ 2) • (1 : Matrix ι ι ℝ)).det = (σ ^ 2) ^ Fintype.card ι := by
    simp
  have hInv : ((σ ^ 2) • (1 : Matrix ι ι ℝ))⁻¹ = (σ ^ 2)⁻¹ • (1 : Matrix ι ι ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ hσ2.ne', one_smul]
  have hFactor : ∀ i : ι,
      gaussianPDFReal (X k i) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) (Y k i) =
        (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
          Real.exp (-(Y k i - X k i) ^ 2 / (2 * σ ^ 2)) := by
    intro i
    rw [gaussianPDFReal_def]
    rfl
  simp_rw [hFactor]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [hDet, hInv]
  have hConst : (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ ^ Fintype.card ι =
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
        ((σ ^ 2) ^ Fintype.card ι) ^ (-(1 : ℝ) / 2) := by
    have hInvSqrt : ∀ {u : ℝ}, 0 < u → (Real.sqrt u)⁻¹ ^ Fintype.card ι =
        u ^ (-(Fintype.card ι : ℝ) / 2) := by
      intro u hu
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hu.le, ← Real.rpow_mul_natCast hu.le]
      congr 1
      ring
    rw [Real.sqrt_mul hTwoPi.le, mul_inv, mul_pow, hInvSqrt hTwoPi, hInvSqrt hσ2,
      ← Real.rpow_natCast_mul hσ2.le]
    congr 2
    ring
  have hQuad : (∑ i : ι, -(Y k i - X k i) ^ 2 / (2 * σ ^ 2)) =
      -⟪Y k - X k, ((σ ^ 2)⁻¹ • (1 : Matrix ι ι ℝ)).toEuclideanLin (Y k - X k)⟫_ℝ / 2 := by
    rw [map_smul, Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply,
      real_inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, WithLp.ofLp_sub, Pi.sub_apply]
    rw [Finset.mul_sum]
    have hSum : (∑ x : ι, (σ ^ 2)⁻¹ * ((Y k x - X k x) * (Y k x - X k x))) =
        ∑ x : ι, (Y k x - X k x) ^ 2 / σ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hSum, ← Finset.sum_div]
    simp_rw [neg_div]
    rw [Finset.sum_neg_distrib, ← Finset.sum_div]
    ring
  rw [hConst, hQuad]

end ObservationLikelihoodIso

section FGPGM

variable {ι Θ : Type*} [Fintype ι] [DecidableEq ι]

/-- Unnormalized FGPGM posterior density over state trajectory $x$ and ODE parameters $\theta$:
$p(\theta)\, \mathcal{N}(x \mid \mu, C)\, \mathcal{N}(y \mid x, \sigma^2 I)\,
\mathcal{N}(f(x, \theta) \mid m(x), A + \lambda I)$. -/
noncomputable def fgpgmUnnormalizedPosterior (priorTheta : Θ → ℝ)
    (μ : EuclideanSpace ℝ ι) (C C_left A : Matrix ι ι ℝ)
    (odeField : EuclideanSpace ℝ ι → Θ → EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ ι) (σ lam : ℝ) (x : EuclideanSpace ℝ ι) (θ : Θ) : ℝ :=
  priorTheta θ *
    TauCeti.Probability.multivariateGaussianPDFReal μ C x *
    TauCeti.Probability.multivariateGaussianPDFReal x ((σ ^ 2) • (1 : Matrix ι ι ℝ)) y *
    TauCeti.Probability.multivariateGaussianPDFReal (gpDerivCondMean μ C C_left x)
      (A + lam • (1 : Matrix ι ι ℝ)) (odeField x θ)

lemma fgpgmUnnormalizedPosterior_def (priorTheta : Θ → ℝ)
    (μ : EuclideanSpace ℝ ι) (C C_left A : Matrix ι ι ℝ)
    (odeField : EuclideanSpace ℝ ι → Θ → EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ ι) (σ lam : ℝ) (x : EuclideanSpace ℝ ι) (θ : Θ) :
    fgpgmUnnormalizedPosterior priorTheta μ C C_left A odeField y σ lam x θ =
      priorTheta θ *
        TauCeti.Probability.multivariateGaussianPDFReal μ C x *
        TauCeti.Probability.multivariateGaussianPDFReal x ((σ ^ 2) • (1 : Matrix ι ι ℝ)) y *
        TauCeti.Probability.multivariateGaussianPDFReal (gpDerivCondMean μ C C_left x)
          (A + lam • (1 : Matrix ι ι ℝ)) (odeField x θ) := rfl

@[simp, grind =]
lemma fgpgmUnnormalizedPosterior_apply (priorTheta : Θ → ℝ)
    (μ : EuclideanSpace ℝ ι) (C C_left A : Matrix ι ι ℝ)
    (odeField : EuclideanSpace ℝ ι → Θ → EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ ι) (σ lam : ℝ) (x : EuclideanSpace ℝ ι) (θ : Θ) :
    fgpgmUnnormalizedPosterior priorTheta μ C C_left A odeField y σ lam x θ =
      priorTheta θ *
        TauCeti.Probability.multivariateGaussianPDFReal μ C x *
        TauCeti.Probability.multivariateGaussianPDFReal x ((σ ^ 2) • (1 : Matrix ι ι ℝ)) y *
        TauCeti.Probability.multivariateGaussianPDFReal (gpDerivCondMean μ C C_left x)
          (A + lam • (1 : Matrix ι ι ℝ)) (odeField x θ) := rfl

/-- Marginalizing $\dot{x}$ out of the FGPGM joint density after enforcing the Dirac constraints
$F_1 = f(x, \theta)$ and $F_2 = F_1$ yields `fgpgmUnnormalizedPosterior` identically. -/
theorem integral_fgpgm_joint_xdot_eq (priorTheta : Θ → ℝ)
    (μ : EuclideanSpace ℝ ι) (C C_left : Matrix ι ι ℝ) {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (odeField : EuclideanSpace ℝ ι → Θ → EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ ι) (σ : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ ι) (θ : Θ) :
    ∫ xdot, priorTheta θ *
        TauCeti.Probability.multivariateGaussianPDFReal μ C x *
        TauCeti.Probability.multivariateGaussianPDFReal (gpDerivCondMean μ C C_left x) A xdot *
        TauCeti.Probability.multivariateGaussianPDFReal x ((σ ^ 2) • (1 : Matrix ι ι ℝ)) y *
        TauCeti.Probability.multivariateGaussianPDFReal xdot
          (lam • (1 : Matrix ι ι ℝ)) (odeField x θ) =
      fgpgmUnnormalizedPosterior priorTheta μ C C_left A odeField y σ lam x θ := by
  have hRearr : (fun xdot ↦ priorTheta θ *
        TauCeti.Probability.multivariateGaussianPDFReal μ C x *
        TauCeti.Probability.multivariateGaussianPDFReal (gpDerivCondMean μ C C_left x) A xdot *
        TauCeti.Probability.multivariateGaussianPDFReal x ((σ ^ 2) • (1 : Matrix ι ι ℝ)) y *
        TauCeti.Probability.multivariateGaussianPDFReal xdot
          (lam • (1 : Matrix ι ι ℝ)) (odeField x θ)) =
      fun xdot ↦ (priorTheta θ *
        TauCeti.Probability.multivariateGaussianPDFReal μ C x *
        TauCeti.Probability.multivariateGaussianPDFReal x ((σ ^ 2) • (1 : Matrix ι ι ℝ)) y) *
        (TauCeti.Probability.multivariateGaussianPDFReal (gpDerivCondMean μ C C_left x) A xdot *
        TauCeti.Probability.multivariateGaussianPDFReal xdot
          (lam • (1 : Matrix ι ι ℝ)) (odeField x θ)) := by
    funext xdot
    ring
  rw [hRearr, integral_const_mul,
    integral_multivariateGaussianPDFReal_mul_smul_one hA hlam,
    fgpgmUnnormalizedPosterior_def]

/-- Marginal evidence (normalizing constant) $Z(y) = \int \int \tilde{p}(x, \theta \mid y)\,
d\nu(\theta)\, dx$ of the FGPGM unnormalized posterior. -/
noncomputable def fgpgmMarginalEvidence [MeasurableSpace Θ] (ν : Measure Θ)
    (priorTheta : Θ → ℝ) (μ : EuclideanSpace ℝ ι) (C C_left A : Matrix ι ι ℝ)
    (odeField : EuclideanSpace ℝ ι → Θ → EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ ι) (σ lam : ℝ) : ℝ :=
  ∫ x, ∫ θ, fgpgmUnnormalizedPosterior priorTheta μ C C_left A odeField y σ lam x θ ∂ν

lemma fgpgmMarginalEvidence_def [MeasurableSpace Θ] (ν : Measure Θ)
    (priorTheta : Θ → ℝ) (μ : EuclideanSpace ℝ ι) (C C_left A : Matrix ι ι ℝ)
    (odeField : EuclideanSpace ℝ ι → Θ → EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ ι) (σ lam : ℝ) :
    fgpgmMarginalEvidence ν priorTheta μ C C_left A odeField y σ lam =
      ∫ x, ∫ θ, fgpgmUnnormalizedPosterior priorTheta μ C C_left A odeField y σ lam x θ ∂ν := rfl

/-- Normalized FGPGM posterior density $p(x, \theta \mid y) = \tilde{p}(x, \theta \mid y) / Z(y)$
over $(x, \theta)$. -/
noncomputable def fgpgmNormalizedPosterior [MeasurableSpace Θ] (ν : Measure Θ)
    (priorTheta : Θ → ℝ) (μ : EuclideanSpace ℝ ι) (C C_left A : Matrix ι ι ℝ)
    (odeField : EuclideanSpace ℝ ι → Θ → EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ ι) (σ lam : ℝ) (x : EuclideanSpace ℝ ι) (θ : Θ) : ℝ :=
  fgpgmUnnormalizedPosterior priorTheta μ C C_left A odeField y σ lam x θ /
    fgpgmMarginalEvidence ν priorTheta μ C C_left A odeField y σ lam

lemma fgpgmNormalizedPosterior_def [MeasurableSpace Θ] (ν : Measure Θ)
    (priorTheta : Θ → ℝ) (μ : EuclideanSpace ℝ ι) (C C_left A : Matrix ι ι ℝ)
    (odeField : EuclideanSpace ℝ ι → Θ → EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ ι) (σ lam : ℝ) (x : EuclideanSpace ℝ ι) (θ : Θ) :
    fgpgmNormalizedPosterior ν priorTheta μ C C_left A odeField y σ lam x θ =
      fgpgmUnnormalizedPosterior priorTheta μ C C_left A odeField y σ lam x θ /
        fgpgmMarginalEvidence ν priorTheta μ C C_left A odeField y σ lam := rfl

@[simp, grind =]
lemma fgpgmNormalizedPosterior_apply [MeasurableSpace Θ] (ν : Measure Θ)
    (priorTheta : Θ → ℝ) (μ : EuclideanSpace ℝ ι) (C C_left A : Matrix ι ι ℝ)
    (odeField : EuclideanSpace ℝ ι → Θ → EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ ι) (σ lam : ℝ) (x : EuclideanSpace ℝ ι) (θ : Θ) :
    fgpgmNormalizedPosterior ν priorTheta μ C C_left A odeField y σ lam x θ =
      fgpgmUnnormalizedPosterior priorTheta μ C C_left A odeField y σ lam x θ /
        fgpgmMarginalEvidence ν priorTheta μ C C_left A odeField y σ lam := rfl

/-- Whenever the marginal evidence $Z(y)$ is strictly positive, the normalized FGPGM posterior
density integrates to $1$ over $(x, \theta)$. -/
theorem integral_fgpgmNormalizedPosterior_eq_one [MeasurableSpace Θ] (ν : Measure Θ)
    (priorTheta : Θ → ℝ) (μ : EuclideanSpace ℝ ι) (C C_left A : Matrix ι ι ℝ)
    (odeField : EuclideanSpace ℝ ι → Θ → EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ ι) (σ lam : ℝ)
    (hZ : 0 < fgpgmMarginalEvidence ν priorTheta μ C C_left A odeField y σ lam) :
    ∫ x, (∫ θ, fgpgmNormalizedPosterior ν priorTheta μ C C_left A odeField y σ lam x θ ∂ν) = 1 := by
  simp only [fgpgmNormalizedPosterior_def, integral_div]
  rw [← fgpgmMarginalEvidence_def, div_self hZ.ne']

/-- Metropolis–Hastings acceptance ratio invariance: when $Z(y) > 0$, the ratio of normalized FGPGM
posterior evaluations equals the ratio of unnormalized posterior evaluations, canceling $Z(y)$. -/
theorem fgpgmNormalizedPosterior_div_eq [MeasurableSpace Θ] (ν : Measure Θ)
    (priorTheta : Θ → ℝ) (μ : EuclideanSpace ℝ ι) (C C_left A : Matrix ι ι ℝ)
    (odeField : EuclideanSpace ℝ ι → Θ → EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ ι) (σ lam : ℝ)
    (hZ : 0 < fgpgmMarginalEvidence ν priorTheta μ C C_left A odeField y σ lam)
    (x₁ x₂ : EuclideanSpace ℝ ι) (θ₁ θ₂ : Θ) :
    fgpgmNormalizedPosterior ν priorTheta μ C C_left A odeField y σ lam x₁ θ₁ /
        fgpgmNormalizedPosterior ν priorTheta μ C C_left A odeField y σ lam x₂ θ₂ =
      fgpgmUnnormalizedPosterior priorTheta μ C C_left A odeField y σ lam x₁ θ₁ /
        fgpgmUnnormalizedPosterior priorTheta μ C C_left A odeField y σ lam x₂ θ₂ := by
  rw [fgpgmNormalizedPosterior_def, fgpgmNormalizedPosterior_def]
  exact div_div_div_cancel_right₀ hZ.ne' _ _

/-- Concrete `Fin 1` witness demonstrating that the unnormalized FGPGM right-hand side does not
integrate to $1$ without division by the marginal evidence $Z(y)$. -/
theorem fgpgmUnnormalizedPosterior_integral_ne_one_witness :
    let priorTheta : Unit → ℝ := fun _ ↦ 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := 1
    let C_left : Matrix (Fin 1) (Fin 1) ℝ := 0
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let odeField : EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    fgpgmMarginalEvidence (Measure.dirac ()) priorTheta 0 C C_left A odeField 0 1 1 ≠ 1 := by
  intro priorTheta C C_left A odeField
  rw [fgpgmMarginalEvidence_def]
  simp only [integral_dirac, fgpgmUnnormalizedPosterior_def, priorTheta, one_mul, one_pow,
    one_smul, odeField]
  have hCondZero : ∀ x : EuclideanSpace ℝ (Fin 1), gpDerivCondMean 0 C C_left x = 0 := by
    intro x
    simp [gpDerivCondMean, C_left]
  simp_rw [hCondZero]
  have hOnePos : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  set p2 := TauCeti.Probability.multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin 1))
    (A + (1 : Matrix (Fin 1) (Fin 1) ℝ)) (0 : EuclideanSpace ℝ (Fin 1))
  have hFactor : (fun x : EuclideanSpace ℝ (Fin 1) ↦
      TauCeti.Probability.multivariateGaussianPDFReal 0 C x *
        TauCeti.Probability.multivariateGaussianPDFReal x 1 0 * p2) =
      fun x ↦ p2 * (TauCeti.Probability.multivariateGaussianPDFReal 0 1 x *
        TauCeti.Probability.multivariateGaussianPDFReal x 1 0) := by
    funext x
    change TauCeti.Probability.multivariateGaussianPDFReal 0 1 x *
      TauCeti.Probability.multivariateGaussianPDFReal x 1 0 * p2 = _
    ring
  rw [hFactor, integral_const_mul]
  have hConv11 : (∫ x : EuclideanSpace ℝ (Fin 1),
      TauCeti.Probability.multivariateGaussianPDFReal 0 1 x *
        TauCeti.Probability.multivariateGaussianPDFReal x 1 0) = p2 := by
    simpa [one_smul, p2, A] using
      integral_multivariateGaussianPDFReal_mul_smul_one hOnePos one_pos
        (0 : EuclideanSpace ℝ (Fin 1)) 0
  rw [hConv11]
  have hp2_val : p2 = (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (2 : ℝ) ^ (-(1 : ℝ) / 2) := by
    dsimp [p2, A]
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only
    have hDet2 : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + 1).det = 2 := by
      have hTwo : (1 : Matrix (Fin 1) (Fin 1) ℝ) + 1 = (2 : ℝ) • 1 := by
        ext i j; fin_cases i; fin_cases j; simp; norm_num
      rw [hTwo, Matrix.det_smul, Fintype.card_fin, pow_one, Matrix.det_one, mul_one]
    rw [hDet2]
    simp
  have hTwoPiGt : (1 : ℝ) < 2 * Real.pi := by
    linarith [Real.two_le_pi]
  have hp2_lt : p2 < 1 := by
    rw [hp2_val]
    have h1 : (2 * Real.pi) ^ (-(1 : ℝ) / 2) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hTwoPiGt (by norm_num)
    have h2 : (2 : ℝ) ^ (-(1 : ℝ) / 2) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    have h1_pos : 0 < (2 * Real.pi) ^ (-(1 : ℝ) / 2) :=
      Real.rpow_pos_of_pos (by positivity) _
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(1 : ℝ) / 2)]
  have hp2_pos : 0 < p2 := by
    rw [hp2_val]
    exact mul_pos (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_pos_of_pos (by norm_num) _)
  nlinarith

end FGPGM

section PoEMarginalization

/-- Joint system density of a Product of Experts (PoE) graphical model with arrows from $(\theta, X,
\phi, \gamma)$ into $\dot{X}$, arrow from $\phi$ into $X$, and arrows from $(X, \sigma)$ into $Y$:
$p(\theta)\, p(\phi)\, p(\gamma)\, p(\sigma)\, p(X \mid \phi)\, p(\dot{X} \mid X, \theta, \phi,
\gamma)\, p(Y \mid X, \sigma)$. -/
def poeJointSystemDensity {XdotType XType YType Θ Φ Γ SigType : Type*}
    (pTheta : Θ → ℝ) (pPhi : Φ → ℝ) (pGamma : Γ → ℝ) (pSigma : SigType → ℝ)
    (pX : XType → Φ → ℝ) (pXdot : XdotType → XType → Θ → Φ → Γ → ℝ)
    (pY : YType → XType → SigType → ℝ)
    (Y : YType) (X : XType) (Xdot : XdotType) (θ : Θ) (φ : Φ) (γ : Γ) (σ : SigType) : ℝ :=
  pTheta θ * pPhi φ * pGamma γ * pSigma σ * pX X φ * pXdot Xdot X θ φ γ * pY Y X σ

lemma poeJointSystemDensity_def {XdotType XType YType Θ Φ Γ SigType : Type*}
    (pTheta : Θ → ℝ) (pPhi : Φ → ℝ) (pGamma : Γ → ℝ) (pSigma : SigType → ℝ)
    (pX : XType → Φ → ℝ) (pXdot : XdotType → XType → Θ → Φ → Γ → ℝ)
    (pY : YType → XType → SigType → ℝ)
    (Y : YType) (X : XType) (Xdot : XdotType) (θ : Θ) (φ : Φ) (γ : Γ) (σ : SigType) :
    poeJointSystemDensity pTheta pPhi pGamma pSigma pX pXdot pY Y X Xdot θ φ γ σ =
      pTheta θ * pPhi φ * pGamma γ * pSigma σ * pX X φ * pXdot Xdot X θ φ γ * pY Y X σ := rfl

@[simp, grind =]
lemma poeJointSystemDensity_apply {XdotType XType YType Θ Φ Γ SigType : Type*}
    (pTheta : Θ → ℝ) (pPhi : Φ → ℝ) (pGamma : Γ → ℝ) (pSigma : SigType → ℝ)
    (pX : XType → Φ → ℝ) (pXdot : XdotType → XType → Θ → Φ → Γ → ℝ)
    (pY : YType → XType → SigType → ℝ)
    (Y : YType) (X : XType) (Xdot : XdotType) (θ : Θ) (φ : Φ) (γ : Γ) (σ : SigType) :
    poeJointSystemDensity pTheta pPhi pGamma pSigma pX pXdot pY Y X Xdot θ φ γ σ =
      pTheta θ * pPhi φ * pGamma γ * pSigma σ * pX X φ * pXdot Xdot X θ φ γ * pY Y X σ := rfl

/-- **Wenk et al.'s PoE Marginalization Independence Theorem**: in any properly normalized directed
graphical model where $\dot{X}$ has no children and its conditional density `pXdot` integrates to
$1$ for every $(X, \theta, \phi, \gamma)$, marginalizing $\dot{X}$ out of `poeJointSystemDensity`
leaves $p(\theta) \cdot (p(\phi)\, p(\gamma)\, p(\sigma)\, p(X \mid \phi)\, p(Y \mid X, \sigma))$,
in which the $(X, Y)$ likelihood factor has zero dependence on the ODE parameters $\theta$. -/
theorem integral_poeJointSystemDensity {XdotType XType YType Θ Φ Γ SigType : Type*}
    [MeasurableSpace XdotType] (μXdot : Measure XdotType)
    (pTheta : Θ → ℝ) (pPhi : Φ → ℝ) (pGamma : Γ → ℝ) (pSigma : SigType → ℝ)
    (pX : XType → Φ → ℝ) (pXdot : XdotType → XType → Θ → Φ → Γ → ℝ)
    (pY : YType → XType → SigType → ℝ)
    (hNorm : ∀ X θ φ γ, ∫ Xdot, pXdot Xdot X θ φ γ ∂μXdot = 1)
    (Y : YType) (X : XType) (θ : Θ) (φ : Φ) (γ : Γ) (σ : SigType) :
    ∫ Xdot, poeJointSystemDensity pTheta pPhi pGamma pSigma pX pXdot pY Y X Xdot θ φ γ σ ∂μXdot =
      pTheta θ * (pPhi φ * pGamma γ * pSigma σ * pX X φ * pY Y X σ) := by
  have hFactor : (fun Xdot ↦
      poeJointSystemDensity pTheta pPhi pGamma pSigma pX pXdot pY Y X Xdot θ φ γ σ) =
      fun Xdot ↦ (pTheta θ * (pPhi φ * pGamma γ * pSigma σ * pX X φ * pY Y X σ)) *
        pXdot Xdot X θ φ γ := by
    funext Xdot
    rw [poeJointSystemDensity_def]
    ring
  rw [hFactor, integral_const_mul, hNorm X θ φ γ, mul_one]

/-- Version of Wenk et al.'s PoE marginalization theorem conditioned on fixed observation noise
$\sigma$ (matching the graphical model nodes $(\theta, \phi, \gamma, X, Y)$): marginalizing
$\dot{X}$ yields $p(\theta) \cdot (p(\phi)\, p(\gamma)\, p(X \mid \phi)\, p(Y \mid X, \sigma))$. -/
theorem integral_poeFixedSigmaDensity {XdotType XType YType Θ Φ Γ SigType : Type*}
    [MeasurableSpace XdotType] (μXdot : Measure XdotType)
    (pTheta : Θ → ℝ) (pPhi : Φ → ℝ) (pGamma : Γ → ℝ)
    (pX : XType → Φ → ℝ) (pXdot : XdotType → XType → Θ → Φ → Γ → ℝ)
    (pY : YType → XType → SigType → ℝ)
    (hNorm : ∀ X θ φ γ, ∫ Xdot, pXdot Xdot X θ φ γ ∂μXdot = 1)
    (Y : YType) (X : XType) (θ : Θ) (φ : Φ) (γ : Γ) (σ : SigType) :
    ∫ Xdot, pTheta θ * pPhi φ * pGamma γ * pX X φ * pXdot Xdot X θ φ γ * pY Y X σ ∂μXdot =
      pTheta θ * (pPhi φ * pGamma γ * pX X φ * pY Y X σ) := by
  simpa using integral_poeJointSystemDensity μXdot pTheta pPhi pGamma (fun _ ↦ 1)
    pX pXdot pY hNorm Y X θ φ γ σ

end PoEMarginalization

end Papers.arxiv_2307_00032
