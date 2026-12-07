module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuming Chen, Daniel Sanz-Alonso, Rebecca
   Willett, "Reduced-order autodifferentiable ensemble Kalman filters", arXiv:2301.11961v1,
   https://arxiv.org/abs/2301.11961, DOI: https://doi.org/10.1088/1361-6420/acff14. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11961.EnsembleKalmanRecursion
public import Papers.arxiv_2301_11961.EvaluationAndObservation
public import Papers.arxiv_2301_11961.FourierDecoder

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# ROAD-EnKF Algorithm, Reparameterization Trick, and Pathwise Differentiability

Formalizes Section 3.3 and the
training/test regularized pipeline of Section 4.3 (line 470)
in Yuming Chen, Daniel Sanz-Alonso, and Rebecca Willett, *Reduced-Order Autodifferentiable Ensemble
Kalman Filters* (`ROAD-EnKF.tex`):
1. **Reparameterization trick (Subsection 3.3, line 344)**:
   `reparamGaussianNoise L ε` maps a standard Gaussian sample $\varepsilon \sim \mathcal{N}(0, I)$
   to $L \varepsilon \sim \mathcal{N}(0, L L^\top)$ (`hasLaw_reparamGaussianNoise`) while preserving
   Fréchet differentiability with respect to parameter-dependent square-root factors $L(\theta)$
   (`differentiableAt_reparamGaussianNoise`).
2. **Matrix determinant and inverse differentiability on positive-definite matrices**:
   entrywise $\mathbb{R}$-differentiability of `Matrix.det`, `Matrix.adjugate`,
   `Real.log ∘ Matrix.det`, and `Matrix.inv` around any positive-definite matrix $A(\theta_0) \succ
   0$ (`differentiableAt_matrix_det`, `differentiableAt_matrix_inv_of_posDef`,
   `differentiableAt_log_matrix_det_of_posDef`).
3. **Pathwise Fréchet differentiability of EnKF trajectories and log-likelihoods
   (Subsection 3.3, line 362)**: proves both pointwise `DifferentiableAt ℝ` (under
   finite-horizon local differentiability along the `θ₀`-trajectory, accommodating Table 2 `relu`
   architectures) and global `Differentiable ℝ` of the single-step Kalman gain, analysis ensemble,
   innovation log-likelihood increment, sequential $T$-step trajectory `enkfParticles`, horizon-$T$
   estimator `enkfLogLikelihood`, mini-batch estimator `batchEnKFLogLikelihood`, and TBPTT
   subwindow objective `enkfSubwindowLogLikelihood` whenever $N \ge 2$ and $R_t(\theta_0) \succ 0$.
4. **Algorithm 2 & probabilistic pushforward interpretation
   (line 350)**: defines `augmentedReducedOrderSSM` for regularized training, stochastic
   gradient-ascent parameter updates `roadEnkfGradientStep` and `roadEnkfTrainIterates` (line 363),
   test-phase state reconstruction `roadEnkfReconstructParticles`, open-loop latent and
   decoded forecasting `roadEnkfOpenLoopLatentForecast` / `roadEnkfForecastParticles`
   (lines 367–368), pushforward of empirical particle measures (`map_empiricalParticleMeasure`),
   and joint non-vacuity witnesses `exists_differentiable_roadEnkf_witness` and
   `exists_differentiableAt_roadEnkf_relu_witness`.

## Main declarations

- Reparameterization & matrix calculus: `Papers.arxiv_2301_11961.reparamGaussianNoise`,
  `Papers.arxiv_2301_11961.hasLaw_reparamGaussianNoise`,
  `Papers.arxiv_2301_11961.differentiableAt_reparamGaussianNoise`,
  `Papers.arxiv_2301_11961.differentiableAt_matrix_det`,
  `Papers.arxiv_2301_11961.differentiableAt_matrix_adjugate`,
  `Papers.arxiv_2301_11961.differentiableAt_matrix_inv_of_posDef`,
  `Papers.arxiv_2301_11961.differentiableAt_log_matrix_det_of_posDef`.
- Pathwise EnKF differentiability:
  `Papers.arxiv_2301_11961.differentiableAt_enkfForecastStep`,
  `Papers.arxiv_2301_11961.differentiableAt_enkfKalmanGain_entry`,
  `Papers.arxiv_2301_11961.differentiableAt_enkfAnalysisStep`,
  `Papers.arxiv_2301_11961.differentiableAt_enkfLogLikelihoodStep`,
  `Papers.arxiv_2301_11961.differentiableAt_enkfParticles`,
  `Papers.arxiv_2301_11961.differentiableAt_enkfLogLikelihood`,
  `Papers.arxiv_2301_11961.differentiableAt_batchEnKFLogLikelihood`,
  `Papers.arxiv_2301_11961.differentiableAt_enkfSubwindowLogLikelihood`,
  `Papers.arxiv_2301_11961.differentiable_enkfParticles`,
  `Papers.arxiv_2301_11961.differentiable_enkfLogLikelihood`,
  `Papers.arxiv_2301_11961.differentiable_batchEnKFLogLikelihood`,
  `Papers.arxiv_2301_11961.differentiable_enkfSubwindowLogLikelihood`.
- Algorithm 2 & empirical pushforward:
  `Papers.arxiv_2301_11961.augmentedReducedOrderSSM`,
  `Papers.arxiv_2301_11961.posDef_augmentedReducedOrderSSM_R`,
  `Papers.arxiv_2301_11961.roadEnkfGradientStep`,
  `Papers.arxiv_2301_11961.roadEnkfTrainIterates`,
  `Papers.arxiv_2301_11961.roadEnkfReconstructParticles`,
  `Papers.arxiv_2301_11961.roadEnkfOpenLoopLatentForecast`,
  `Papers.arxiv_2301_11961.roadEnkfForecastParticles`,
  `Papers.arxiv_2301_11961.empiricalParticleMeasure`,
  `Papers.arxiv_2301_11961.map_empiricalParticleMeasure`,
  `Papers.arxiv_2301_11961.exists_differentiable_roadEnkf_witness`,
  `Papers.arxiv_2301_11961.exists_differentiableAt_roadEnkf_relu_witness`.

## Source correspondence

Corresponds to `ROAD-EnKF.tex`:
- Section 3.3 (lines 343–375) and Section 4.3 (line 470).

## Formalization Notes

None.
-/

public section

open Matrix MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2301_11961

/-! ### 1. Reparameterization Trick and Matrix Calculus on Positive-Definite Matrices -/

section ReparamAndMatrixCalculus

/-- Gaussian reparameterization map $\varepsilon \mapsto L \varepsilon$ transforming a standard
normal sample $\varepsilon \sim \mathcal{N}(0, I)$ into a correlated Gaussian perturbation
$\mathcal{N}(0, L L^\top)$ (`ROAD-EnKF.tex`, Section 3.3, line 344). -/
noncomputable def reparamGaussianNoise {d : Type*} [Fintype d] [DecidableEq d]
    (L : Matrix d d ℝ) (ε : EuclideanSpace ℝ d) : EuclideanSpace ℝ d :=
  L.toEuclideanLin ε

lemma reparamGaussianNoise_def {d : Type*} [Fintype d] [DecidableEq d]
    (L : Matrix d d ℝ) (ε : EuclideanSpace ℝ d) :
    reparamGaussianNoise L ε = L.toEuclideanLin ε := by rfl

@[simp, grind =] lemma reparamGaussianNoise_apply {d : Type*} [Fintype d] [DecidableEq d]
    (L : Matrix d d ℝ) (ε : EuclideanSpace ℝ d) :
    (reparamGaussianNoise L ε).ofLp = L.mulVec ε.ofLp := by
  simpa only [reparamGaussianNoise_def, Matrix.toLin'_apply] using
    Matrix.ofLp_toLpLin (p := 2) (q := 2) L ε

/-- **Gaussian Reparameterization Law**: if $\varepsilon \sim \mathcal{N}(0, I_d)$ under `P`, then
$L \varepsilon \sim \mathcal{N}(0, L L^\top)$ under `P`. -/
theorem hasLaw_reparamGaussianNoise {Ω d : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype d] [DecidableEq d] {ε : Ω → EuclideanSpace ℝ d}
    (hε : HasLaw ε (multivariateGaussian 0 (1 : Matrix d d ℝ)) P) (L : Matrix d d ℝ) :
    HasLaw (fun ω ↦ reparamGaussianNoise L (ε ω)) (multivariateGaussian 0 (L * Lᵀ)) P := by
  have h1 : (1 : Matrix d d ℝ).PosSemidef := Matrix.PosSemidef.one
  simpa only [reparamGaussianNoise_def, map_zero, add_zero, Matrix.mul_one] using
    HasLaw.affine_multivariateGaussian hε h1 L 0

private lemma differentiableAt_euclideanSpace_of_coord {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι]
    {f : E → EuclideanSpace ℝ ι} {θ₀ : E}
    (h : ∀ i, DifferentiableAt ℝ (fun θ ↦ (f θ).ofLp i) θ₀) :
    DifferentiableAt ℝ f θ₀ := by
  cases nonempty_fintype ι
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).comp_differentiableAt_iff.mp
    (differentiableAt_pi.mpr h)

private lemma differentiableAt_euclideanSpace_coord {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι]
    {f : E → EuclideanSpace ℝ ι} {θ₀ : E}
    (hf : DifferentiableAt ℝ f θ₀) (i : ι) :
    DifferentiableAt ℝ (fun θ ↦ (f θ).ofLp i) θ₀ := by
  cases nonempty_fintype ι
  exact differentiableAt_pi.mp
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).comp_differentiableAt_iff.mpr hf) i

/-- Pathwise Fréchet differentiability of `θ ↦ reparamGaussianNoise (L θ) ε` whenever each entry
of `L θ` is differentiable at `θ₀`. -/
theorem differentiableAt_reparamGaussianNoise {E d : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype d] [DecidableEq d]
    {L : E → Matrix d d ℝ} {θ₀ : E}
    (hL : ∀ i j, DifferentiableAt ℝ (fun θ ↦ L θ i j) θ₀) (ε : EuclideanSpace ℝ d) :
    DifferentiableAt ℝ (fun θ ↦ reparamGaussianNoise (L θ) ε) θ₀ := by
  refine differentiableAt_euclideanSpace_of_coord fun i ↦ ?_
  simp only [reparamGaussianNoise_apply, Matrix.mulVec, dotProduct]
  exact DifferentiableAt.fun_sum fun j _ ↦ (hL i j).mul_const (ε.ofLp j)

private lemma differentiableAt_finset_prod {E α : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset α) {f : α → E → ℝ} {θ₀ : E}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) θ₀) :
    DifferentiableAt ℝ (fun θ ↦ ∏ i ∈ s, f i θ) θ₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Entrywise $\mathbb{R}$-differentiability of `A : E → Matrix n n ℝ` implies differentiability
of the determinant `θ ↦ (A θ).det`. -/
theorem differentiableAt_matrix_det {E n : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype n] [DecidableEq n]
    {A : E → Matrix n n ℝ} {θ₀ : E}
    (hA : ∀ i j, DifferentiableAt ℝ (fun θ ↦ A θ i j) θ₀) :
    DifferentiableAt ℝ (fun θ ↦ (A θ).det) θ₀ := by
  simp_rw [Matrix.det_apply]
  refine DifferentiableAt.fun_sum fun σ _ ↦ ?_
  exact (differentiableAt_finset_prod Finset.univ fun i _ ↦ hA (σ i) i).const_smul
    (Equiv.Perm.sign σ : ℤ)

/-- Entrywise $\mathbb{R}$-differentiability of `A : E → Matrix n n ℝ` implies entrywise
differentiability of the adjugate matrix `θ ↦ (A θ).adjugate i j`. -/
theorem differentiableAt_matrix_adjugate {E n : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype n] [DecidableEq n]
    {A : E → Matrix n n ℝ} {θ₀ : E}
    (hA : ∀ i j, DifferentiableAt ℝ (fun θ ↦ A θ i j) θ₀) (i j : n) :
    DifferentiableAt ℝ (fun θ ↦ (A θ).adjugate i j) θ₀ := by
  simp_rw [Matrix.adjugate_apply]
  refine differentiableAt_matrix_det fun r c ↦ ?_
  by_cases hr : r = j
  · subst hr; simp [Matrix.updateRow_self, differentiableAt_const]
  · simp [Matrix.updateRow_ne hr, hA r c]

/-- Entrywise Fréchet differentiability of the matrix inverse `θ ↦ (A θ)⁻¹ i j` around any
point `θ₀` where `A θ₀` is positive definite (`(A θ₀).det > 0`). -/
theorem differentiableAt_matrix_inv_of_posDef {E n : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype n] [DecidableEq n]
    {A : E → Matrix n n ℝ} {θ₀ : E}
    (hA : ∀ i j, DifferentiableAt ℝ (fun θ ↦ A θ i j) θ₀)
    (hA₀ : (A θ₀).PosDef) (i j : n) :
    DifferentiableAt ℝ (fun θ ↦ (A θ)⁻¹ i j) θ₀ := by
  have hdet_ne : (A θ₀).det ≠ 0 := hA₀.det_pos.ne'
  have hinv_eq : (fun θ ↦ (A θ)⁻¹ i j) = fun θ ↦ ((A θ).det)⁻¹ * (A θ).adjugate i j := by
    funext θ; simp [Matrix.inv_def]
  rw [hinv_eq]
  exact ((differentiableAt_matrix_det hA).inv hdet_ne).mul
    (differentiableAt_matrix_adjugate hA i j)

/-- Fréchet differentiability of `θ ↦ Real.log (A θ).det` around any point `θ₀` where
`A θ₀` is positive definite. -/
theorem differentiableAt_log_matrix_det_of_posDef {E n : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype n] [DecidableEq n]
    {A : E → Matrix n n ℝ} {θ₀ : E}
    (hA : ∀ i j, DifferentiableAt ℝ (fun θ ↦ A θ i j) θ₀)
    (hA₀ : (A θ₀).PosDef) :
    DifferentiableAt ℝ (fun θ ↦ Real.log (A θ).det) θ₀ :=
  (differentiableAt_matrix_det hA).log hA₀.det_pos.ne'

end ReparamAndMatrixCalculus

/-! ### 2. Pathwise Fréchet Differentiability of Stochastic EnKF and Log-Likelihood -/

section EnKFDifferentiability

/-- Single-step forecast differentiability for `enkfForecastStep`. -/
theorem differentiableAt_enkfForecastStep {E dz : Type*} {N : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite dz]
    {G : E → EuclideanSpace ℝ dz → EuclideanSpace ℝ dz}
    {zPrev ζ : E → Fin N → EuclideanSpace ℝ dz} {θ₀ : E}
    (hG : ∀ n, DifferentiableAt ℝ (fun θ ↦ G θ (zPrev θ n)) θ₀)
    (hζ : ∀ n, DifferentiableAt ℝ (fun θ ↦ ζ θ n) θ₀) (n : Fin N) :
    DifferentiableAt ℝ (fun θ ↦ enkfForecastStep (G θ) (zPrev θ) (ζ θ) n) θ₀ := by
  cases nonempty_fintype dz
  simp only [enkfForecastStep_def]
  exact (hG n).add (hζ n)

private lemma differentiableAt_enkfInnovationCov_entry {E dz dy : Type*} {N : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite dy]
    {obsOp : E → EuclideanSpace ℝ dz → EuclideanSpace ℝ dy}
    {R : E → Matrix dy dy ℝ} {zf : E → Fin N → EuclideanSpace ℝ dz} {θ₀ : E}
    (hObs : ∀ n, DifferentiableAt ℝ (fun θ ↦ obsOp θ (zf θ n)) θ₀)
    (hR : ∀ i j, DifferentiableAt ℝ (fun θ ↦ R θ i j) θ₀) (i j : dy) :
    DifferentiableAt ℝ
      (fun θ ↦ enkfInnovationCov (enkfObsEnsemble (obsOp θ) (zf θ)) (R θ) i j) θ₀ := by
  have hy_coord : ∀ (n : Fin N) (k : dy),
      DifferentiableAt ℝ (fun θ ↦ enkfObsEnsemble (obsOp θ) (zf θ) n k) θ₀ := fun n k ↦ by
    simpa only [enkfObsEnsemble_apply] using differentiableAt_euclideanSpace_coord (hObs n) k
  have hmean : ∀ k : dy,
      DifferentiableAt ℝ (fun θ ↦ ensembleMean (enkfObsEnsemble (obsOp θ) (zf θ)) k) θ₀ := by
    intro k
    simp only [ensembleMean_apply]
    exact (DifferentiableAt.fun_sum fun n _ ↦ hy_coord n k).const_mul ((N : ℝ)⁻¹)
  simp only [enkfInnovationCov_apply, ensembleCovarianceMatrix_apply]
  refine (((DifferentiableAt.fun_sum fun n _ ↦
    ((hy_coord n i).sub (hmean i)).mul ((hy_coord n j).sub (hmean j))).const_mul
      (((N : ℝ) - 1)⁻¹)).add (hR i j))

/-- Entrywise Fréchet differentiability of the empirical EnKF Kalman gain
$\widehat{\mathcal{K}}(\theta) = \widehat{C}_{zy}(\theta)(\widehat{C}_{yy}(\theta) +
R(\theta))^{-1}$ for $N \ge 2$ and $R(\theta_0) \succ 0$. -/
theorem differentiableAt_enkfKalmanGain_entry {E dz dy : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite dz] [Fintype dy] [DecidableEq dy]
    {N : ℕ} (hN : 2 ≤ N)
    {obsOp : E → EuclideanSpace ℝ dz → EuclideanSpace ℝ dy}
    {R : E → Matrix dy dy ℝ} {zf : E → Fin N → EuclideanSpace ℝ dz} {θ₀ : E}
    (hzf : ∀ n, DifferentiableAt ℝ (fun θ ↦ zf θ n) θ₀)
    (hObs : ∀ n, DifferentiableAt ℝ (fun θ ↦ obsOp θ (zf θ n)) θ₀)
    (hR : ∀ i j, DifferentiableAt ℝ (fun θ ↦ R θ i j) θ₀)
    (hR₀ : (R θ₀).PosDef) (i : dz) (j : dy) :
    DifferentiableAt ℝ
      (fun θ ↦ enkfKalmanGain (fun m ↦ (zf θ m).ofLp)
        (enkfObsEnsemble (obsOp θ) (zf θ)) (R θ) i j) θ₀ := by
  have hz_coord : ∀ (n : Fin N) (k : dz),
      DifferentiableAt ℝ (fun θ ↦ (zf θ n).ofLp k) θ₀ :=
    fun n k ↦ differentiableAt_euclideanSpace_coord (hzf n) k
  have hy_coord : ∀ (n : Fin N) (k : dy),
      DifferentiableAt ℝ (fun θ ↦ enkfObsEnsemble (obsOp θ) (zf θ) n k) θ₀ := fun n k ↦ by
    simpa only [enkfObsEnsemble_apply] using differentiableAt_euclideanSpace_coord (hObs n) k
  have hz_mean : ∀ k : dz,
      DifferentiableAt ℝ (fun θ ↦ ensembleMean (fun m ↦ (zf θ m).ofLp) k) θ₀ := by
    intro k; simp only [ensembleMean_apply]
    exact (DifferentiableAt.fun_sum fun n _ ↦ hz_coord n k).const_mul ((N : ℝ)⁻¹)
  have hy_mean : ∀ k : dy,
      DifferentiableAt ℝ (fun θ ↦ ensembleMean (enkfObsEnsemble (obsOp θ) (zf θ)) k) θ₀ := by
    intro k; simp only [ensembleMean_apply]
    exact (DifferentiableAt.fun_sum fun n _ ↦ hy_coord n k).const_mul ((N : ℝ)⁻¹)
  have hCzy : ∀ (r : dz) (c : dy),
      DifferentiableAt ℝ
        (fun θ ↦ ensembleCrossCovarianceMatrix (fun m ↦ (zf θ m).ofLp)
          (enkfObsEnsemble (obsOp θ) (zf θ)) r c) θ₀ := by
    intro r c
    simp only [ensembleCrossCovarianceMatrix_apply]
    exact (DifferentiableAt.fun_sum fun n _ ↦
      ((hz_coord n r).sub (hz_mean r)).mul ((hy_coord n c).sub (hy_mean c))).const_mul
        (((N : ℝ) - 1)⁻¹)
  have hInnovPos :
      (enkfInnovationCov (enkfObsEnsemble (obsOp θ₀) (zf θ₀)) (R θ₀)).PosDef :=
    posDef_enkfInnovationCov hN _ hR₀
  have hInnovInv : ∀ (r c : dy),
      DifferentiableAt ℝ
        (fun θ ↦ (enkfInnovationCov (enkfObsEnsemble (obsOp θ) (zf θ)) (R θ))⁻¹ r c) θ₀ :=
    differentiableAt_matrix_inv_of_posDef
      (differentiableAt_enkfInnovationCov_entry hObs hR) hInnovPos
  simp only [enkfKalmanGain_apply, Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun k _ ↦ (hCzy i k).mul (hInnovInv k j)

/-- Fréchet differentiability of the single-step stochastic EnKF analysis particle
$z_t^n(\theta) = \widehat{z}_t^n(\theta) + \widehat{\mathcal{K}}_t(\theta)(y_t + \eta_t^n(\theta) -
\mathcal{H}_t(\theta, \widehat{z}_t^n(\theta)))$ for $N \ge 2$ and $R(\theta_0) \succ 0$. -/
theorem differentiableAt_enkfAnalysisStep {E dz dy : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite dz] [Fintype dy] [DecidableEq dy]
    {N : ℕ} (hN : 2 ≤ N)
    {obsOp : E → EuclideanSpace ℝ dz → EuclideanSpace ℝ dy}
    {R : E → Matrix dy dy ℝ} (y : EuclideanSpace ℝ dy)
    {zf : E → Fin N → EuclideanSpace ℝ dz}
    {η : E → Fin N → EuclideanSpace ℝ dy} {θ₀ : E}
    (hzf : ∀ n, DifferentiableAt ℝ (fun θ ↦ zf θ n) θ₀)
    (hObs : ∀ n, DifferentiableAt ℝ (fun θ ↦ obsOp θ (zf θ n)) θ₀)
    (hη : ∀ n, DifferentiableAt ℝ (fun θ ↦ η θ n) θ₀)
    (hR : ∀ i j, DifferentiableAt ℝ (fun θ ↦ R θ i j) θ₀)
    (hR₀ : (R θ₀).PosDef) (n : Fin N) :
    DifferentiableAt ℝ
      (fun θ ↦ enkfAnalysisStep (obsOp θ) (R θ) y (zf θ) (η θ) n) θ₀ := by
  refine differentiableAt_euclideanSpace_of_coord fun i ↦ ?_
  have hK := differentiableAt_enkfKalmanGain_entry hN hzf hObs hR hR₀ i
  have hres : ∀ j : dy,
      DifferentiableAt ℝ
        (fun θ ↦ y.ofLp j + (η θ n).ofLp j - enkfObsEnsemble (obsOp θ) (zf θ) n j) θ₀ := by
    intro j
    rw [show (fun θ ↦ y.ofLp j + (η θ n).ofLp j - enkfObsEnsemble (obsOp θ) (zf θ) n j) =
        fun θ ↦ y.ofLp j + (η θ n).ofLp j - (obsOp θ (zf θ n)).ofLp j from
      funext fun θ ↦ by rw [enkfObsEnsemble_apply]]
    exact ((differentiableAt_const (y.ofLp j)).add
      (differentiableAt_euclideanSpace_coord (hη n) j)).sub
      (differentiableAt_euclideanSpace_coord (hObs n) j)
  simp only [enkfAnalysisStep_ofLp, enkfAnalysisParticle_apply, Matrix.mulVec, dotProduct]
  exact (differentiableAt_euclideanSpace_coord (hzf n) i).add
    (DifferentiableAt.fun_sum fun j _ ↦ (hK j).mul (hres j))

/-- Fréchet differentiability of the single-step EnKF Gaussian innovation log-likelihood
$\ell_{\mathrm{EnKF}, t}(\theta) = \log \mathcal{N}(y_t; \widehat{\mathcal{H}}_t(\theta),
\widehat{C}_{yy,t}(\theta) + R_t(\theta))$ for $N \ge 2$ and $R(\theta_0) \succ 0$. -/
theorem differentiableAt_enkfLogLikelihoodStep {E dz dy : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype dy] [DecidableEq dy]
    {N : ℕ} (hN : 2 ≤ N)
    {obsOp : E → EuclideanSpace ℝ dz → EuclideanSpace ℝ dy}
    {R : E → Matrix dy dy ℝ} (y : EuclideanSpace ℝ dy)
    {zf : E → Fin N → EuclideanSpace ℝ dz} {θ₀ : E}
    (hObs : ∀ n, DifferentiableAt ℝ (fun θ ↦ obsOp θ (zf θ n)) θ₀)
    (hR : ∀ i j, DifferentiableAt ℝ (fun θ ↦ R θ i j) θ₀)
    (hR₀ : (R θ₀).PosDef) :
    DifferentiableAt ℝ
      (fun θ ↦ enkfLogLikelihoodStep (obsOp θ) (R θ) y (zf θ)) θ₀ := by
  have hy_coord : ∀ (n : Fin N) (k : dy),
      DifferentiableAt ℝ (fun θ ↦ enkfObsEnsemble (obsOp θ) (zf θ) n k) θ₀ := fun n k ↦ by
    simpa only [enkfObsEnsemble_apply] using differentiableAt_euclideanSpace_coord (hObs n) k
  have hmean : ∀ k : dy,
      DifferentiableAt ℝ (fun θ ↦ ensembleMean (enkfObsEnsemble (obsOp θ) (zf θ)) k) θ₀ := by
    intro k; simp only [ensembleMean_apply]
    exact (DifferentiableAt.fun_sum fun n _ ↦ hy_coord n k).const_mul ((N : ℝ)⁻¹)
  have hInnovEntry := differentiableAt_enkfInnovationCov_entry hObs hR
  have hInnovPos :
      (enkfInnovationCov (enkfObsEnsemble (obsOp θ₀) (zf θ₀)) (R θ₀)).PosDef :=
    posDef_enkfInnovationCov hN _ hR₀
  have hlogdet := differentiableAt_log_matrix_det_of_posDef hInnovEntry hInnovPos
  have hinv := differentiableAt_matrix_inv_of_posDef hInnovEntry hInnovPos
  have hquad : DifferentiableAt ℝ
      (fun θ ↦ dotProduct (y.ofLp - ensembleMean (enkfObsEnsemble (obsOp θ) (zf θ)))
        ((enkfInnovationCov (enkfObsEnsemble (obsOp θ) (zf θ)) (R θ))⁻¹ *ᵥ
          (y.ofLp - ensembleMean (enkfObsEnsemble (obsOp θ) (zf θ))))) θ₀ := by
    simp only [dotProduct, Matrix.mulVec, Pi.sub_apply]
    refine DifferentiableAt.fun_sum fun i _ ↦ ?_
    refine ((differentiableAt_const (y.ofLp i)).sub (hmean i)).mul ?_
    refine DifferentiableAt.fun_sum fun j _ ↦ ?_
    exact (hinv i j).mul ((differentiableAt_const (y.ofLp j)).sub (hmean j))
  simp only [enkfLogLikelihoodStep_def, gaussianInnovLogLikelihoodStep_def]
  exact (((differentiableAt_const ((Fintype.card dy : ℝ) * Real.log (2 * Real.pi))).add
    hlogdet).add hquad).const_mul (-(1 / 2 : ℝ))

private lemma differentiableAt_comp_pair_at {E X Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : E × X → Y} {x : E → X} {θ₀ : E}
    (hF : DifferentiableAt ℝ F (θ₀, x θ₀))
    (hx : DifferentiableAt ℝ x θ₀) :
    DifferentiableAt ℝ (fun θ ↦ F (θ, x θ)) θ₀ :=
  DifferentiableAt.comp θ₀ (hg := hF) (hf := differentiableAt_id.prodMk hx)

private lemma differentiableAt_finset_sum_real {E α : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset α) {f : α → E → ℝ} {θ₀ : E}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) θ₀) :
    DifferentiableAt ℝ (fun θ ↦ ∑ i ∈ s, f i θ) θ₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Pointwise Pathwise Fréchet Differentiability of EnKF Particle Trajectories**: at a parameter
point `θ₀`, for $N \ge 2$, positive-definite $R_s(\theta_0) \succ 0$ on $1 \le s \le t$, locally
$\mathbb{R}$-differentiable latent dynamics and combined observation maps along the `θ₀`-trajectory,
and $\mathbb{R}$-differentiable reparameterized perturbations at `θ₀`, every particle
$z_t^n(\theta)$ is `DifferentiableAt ℝ` at `θ₀`. -/
theorem differentiableAt_enkfParticles {E dz du dy : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite dz] [Fintype du] [DecidableEq du] [Fintype dy] [DecidableEq dy]
    {N : ℕ} (hN : 2 ≤ N)
    (M : E → ReducedOrderSSM dz du dy) (y : ℕ → EuclideanSpace ℝ dy)
    (z₀ : E → Fin N → EuclideanSpace ℝ dz)
    (ζ : E → ℕ → Fin N → EuclideanSpace ℝ dz)
    (η : E → ℕ → Fin N → EuclideanSpace ℝ dy)
    {θ₀ : E} (t : ℕ)
    (hG : ∀ s < t, ∀ k, DifferentiableAt ℝ
      (fun p : E × EuclideanSpace ℝ dz ↦ (M p.1).G p.2)
      (θ₀, enkfParticles (M θ₀) y (z₀ θ₀) (ζ θ₀) (η θ₀) s k))
    (hObs : ∀ s ∈ Finset.Icc 1 t, ∀ m, DifferentiableAt ℝ
      (fun p : E × EuclideanSpace ℝ dz ↦ (M p.1).combinedObsOp s p.2)
      (θ₀, enkfForecastParticles (M θ₀) y (z₀ θ₀) (ζ θ₀) (η θ₀) s m))
    (hz₀ : ∀ n, DifferentiableAt ℝ (fun θ ↦ z₀ θ n) θ₀)
    (hζ : ∀ s ∈ Finset.Icc 1 t, ∀ n, DifferentiableAt ℝ (fun θ ↦ ζ θ s n) θ₀)
    (hη : ∀ s ∈ Finset.Icc 1 t, ∀ n, DifferentiableAt ℝ (fun θ ↦ η θ s n) θ₀)
    (hR : ∀ s ∈ Finset.Icc 1 t, ∀ i j, DifferentiableAt ℝ (fun θ ↦ (M θ).R s i j) θ₀)
    (hR_pos : ∀ s ∈ Finset.Icc 1 t, ((M θ₀).R s).PosDef) :
    ∀ n, DifferentiableAt ℝ (fun θ ↦ enkfParticles (M θ) y (z₀ θ) (ζ θ) (η θ) t n) θ₀ := by
  let _ : Fintype dz := Fintype.ofFinite dz
  induction t with
  | zero => simp_rw [enkfParticles_zero]; exact hz₀
  | succ s ih =>
    have ih_s := ih
      (fun r hr ↦ hG r (Nat.lt_succ_of_lt hr))
      (fun r hr ↦ hObs r (Finset.Icc_subset_Icc_right (Nat.le_succ s) hr))
      (fun r hr ↦ hζ r (Finset.Icc_subset_Icc_right (Nat.le_succ s) hr))
      (fun r hr ↦ hη r (Finset.Icc_subset_Icc_right (Nat.le_succ s) hr))
      (fun r hr ↦ hR r (Finset.Icc_subset_Icc_right (Nat.le_succ s) hr))
      (fun r hr ↦ hR_pos r (Finset.Icc_subset_Icc_right (Nat.le_succ s) hr))
    have hs1 : s + 1 ∈ Finset.Icc 1 (s + 1) := Finset.mem_Icc.mpr ⟨Nat.succ_pos s, le_rfl⟩
    have hG_step : ∀ k, DifferentiableAt ℝ
        (fun θ' ↦ (M θ').G (enkfParticles (M θ') y (z₀ θ') (ζ θ') (η θ') s k)) θ₀ :=
      fun k ↦ differentiableAt_comp_pair_at (hG s (Nat.lt_succ_self s) k) (ih_s k)
    have hzf : ∀ m, DifferentiableAt ℝ
        (fun θ' ↦ enkfForecastStep (M θ').G
          (enkfParticles (M θ') y (z₀ θ') (ζ θ') (η θ') s) (ζ θ' (s + 1)) m) θ₀ := fun m ↦
      differentiableAt_enkfForecastStep hG_step (fun k ↦ hζ (s + 1) hs1 k) m
    have hObs_zf : ∀ m, DifferentiableAt ℝ
        (fun θ' ↦ (M θ').combinedObsOp (s + 1)
          (enkfForecastStep (M θ').G
            (enkfParticles (M θ') y (z₀ θ') (ζ θ') (η θ') s) (ζ θ' (s + 1)) m)) θ₀ := fun m ↦
      differentiableAt_comp_pair_at
        (by simpa only [enkfForecastParticles_succ] using hObs (s + 1) hs1 m) (hzf m)
    intro n
    simp_rw [enkfParticles_succ]
    exact differentiableAt_enkfAnalysisStep hN (y (s + 1)) hzf hObs_zf
      (fun m ↦ hη (s + 1) hs1 m) (fun i j ↦ hR (s + 1) hs1 i j) (hR_pos (s + 1) hs1) n

/-- **Pointwise Pathwise Autodiff Theorem (Subsection 3.3, line 362)**: at `θ₀`,
under the finite-horizon local hypotheses of `differentiableAt_enkfParticles`, the sequential
$T$-step EnKF data log-likelihood estimator $\theta \mapsto \mathcal{L}_{\mathrm{EnKF}}(\theta)$ is
`DifferentiableAt ℝ` at `θ₀` (accommodating piecewise-differentiable activations such as `relu`). -/
theorem differentiableAt_enkfLogLikelihood {E dz du dy : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite dz] [Fintype du] [DecidableEq du] [Fintype dy] [DecidableEq dy]
    {N : ℕ} (hN : 2 ≤ N)
    (M : E → ReducedOrderSSM dz du dy) (y : ℕ → EuclideanSpace ℝ dy)
    (z₀ : E → Fin N → EuclideanSpace ℝ dz)
    (ζ : E → ℕ → Fin N → EuclideanSpace ℝ dz)
    (η : E → ℕ → Fin N → EuclideanSpace ℝ dy)
    {θ₀ : E} (T : ℕ)
    (hG : ∀ s < T, ∀ k, DifferentiableAt ℝ
      (fun p : E × EuclideanSpace ℝ dz ↦ (M p.1).G p.2)
      (θ₀, enkfParticles (M θ₀) y (z₀ θ₀) (ζ θ₀) (η θ₀) s k))
    (hObs : ∀ s ∈ Finset.Icc 1 T, ∀ m, DifferentiableAt ℝ
      (fun p : E × EuclideanSpace ℝ dz ↦ (M p.1).combinedObsOp s p.2)
      (θ₀, enkfForecastParticles (M θ₀) y (z₀ θ₀) (ζ θ₀) (η θ₀) s m))
    (hz₀ : ∀ n, DifferentiableAt ℝ (fun θ ↦ z₀ θ n) θ₀)
    (hζ : ∀ s ∈ Finset.Icc 1 T, ∀ n, DifferentiableAt ℝ (fun θ ↦ ζ θ s n) θ₀)
    (hη : ∀ s ∈ Finset.Icc 1 T, ∀ n, DifferentiableAt ℝ (fun θ ↦ η θ s n) θ₀)
    (hR : ∀ s ∈ Finset.Icc 1 T, ∀ i j, DifferentiableAt ℝ (fun θ ↦ (M θ).R s i j) θ₀)
    (hR_pos : ∀ s ∈ Finset.Icc 1 T, ((M θ₀).R s).PosDef) :
    DifferentiableAt ℝ (fun θ ↦ enkfLogLikelihood (M θ) y (z₀ θ) (ζ θ) (η θ) T) θ₀ := by
  let _ : Fintype dz := Fintype.ofFinite dz
  simp_rw [enkfLogLikelihood_def]
  refine differentiableAt_finset_sum_real (Finset.Icc 1 T) fun t ht ↦ ?_
  have ht_pos : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have ht_le : t ≤ T := (Finset.mem_Icc.mp ht).2
  have hsub : Finset.Icc 1 (t - 1) ⊆ Finset.Icc 1 T :=
    Finset.Icc_subset_Icc_right (Nat.le_trans (Nat.sub_le t 1) ht_le)
  have hz_prev : ∀ k, DifferentiableAt ℝ
      (fun θ' ↦ enkfParticles (M θ') y (z₀ θ') (ζ θ') (η θ') (t - 1) k) θ₀ :=
    differentiableAt_enkfParticles hN M y z₀ ζ η (t - 1)
      (fun s hs ↦ hG s (by omega))
      (fun s hs ↦ hObs s (hsub hs)) hz₀
      (fun s hs ↦ hζ s (hsub hs))
      (fun s hs ↦ hη s (hsub hs))
      (fun s hs ↦ hR s (hsub hs))
      (fun s hs ↦ hR_pos s (hsub hs))
  have hG_step : ∀ k, DifferentiableAt ℝ
      (fun θ' ↦ (M θ').G (enkfParticles (M θ') y (z₀ θ') (ζ θ') (η θ') (t - 1) k)) θ₀ :=
    fun k ↦ differentiableAt_comp_pair_at (hG (t - 1) (by omega) k) (hz_prev k)
  have hzf : ∀ m, DifferentiableAt ℝ
      (fun θ' ↦ enkfForecastParticles (M θ') y (z₀ θ') (ζ θ') (η θ') t m) θ₀ := fun m ↦ by
    simp only [enkfForecastParticles_def]
    exact differentiableAt_enkfForecastStep hG_step (fun k ↦ hζ t ht k) m
  have hObs_zf : ∀ m, DifferentiableAt ℝ
      (fun θ' ↦ (M θ').combinedObsOp t
        (enkfForecastParticles (M θ') y (z₀ θ') (ζ θ') (η θ') t m)) θ₀ := fun m ↦
    differentiableAt_comp_pair_at (hObs t ht m) (hzf m)
  exact differentiableAt_enkfLogLikelihoodStep hN (y t) hObs_zf
    (fun i j ↦ hR t ht i j) (hR_pos t ht)

/-- Pointwise Fréchet differentiability of the mini-batch averaged EnKF log-likelihood
$\theta \mapsto \bar{\mathcal{L}}_{\mathrm{EnKF}}(\theta; \mathcal{I}_B)$ at `θ₀`. -/
theorem differentiableAt_batchEnKFLogLikelihood {E ι dz du dy : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite dz] [Fintype du] [DecidableEq du] [Fintype dy] [DecidableEq dy]
    {N : ℕ} (hN : 2 ≤ N)
    (M : E → ReducedOrderSSM dz du dy) (IB : Finset ι)
    (y : ι → ℕ → EuclideanSpace ℝ dy)
    (z₀ : E → ι → Fin N → EuclideanSpace ℝ dz)
    (ζ : E → ι → ℕ → Fin N → EuclideanSpace ℝ dz)
    (η : E → ι → ℕ → Fin N → EuclideanSpace ℝ dy)
    {θ₀ : E} (T : ℕ)
    (hG : ∀ i ∈ IB, ∀ s < T, ∀ k, DifferentiableAt ℝ
      (fun p : E × EuclideanSpace ℝ dz ↦ (M p.1).G p.2)
      (θ₀, enkfParticles (M θ₀) (y i) (z₀ θ₀ i) (ζ θ₀ i) (η θ₀ i) s k))
    (hObs : ∀ i ∈ IB, ∀ s ∈ Finset.Icc 1 T, ∀ m, DifferentiableAt ℝ
      (fun p : E × EuclideanSpace ℝ dz ↦ (M p.1).combinedObsOp s p.2)
      (θ₀, enkfForecastParticles (M θ₀) (y i) (z₀ θ₀ i) (ζ θ₀ i) (η θ₀ i) s m))
    (hz₀ : ∀ i ∈ IB, ∀ n, DifferentiableAt ℝ (fun θ ↦ z₀ θ i n) θ₀)
    (hζ : ∀ i ∈ IB, ∀ s ∈ Finset.Icc 1 T, ∀ n, DifferentiableAt ℝ (fun θ ↦ ζ θ i s n) θ₀)
    (hη : ∀ i ∈ IB, ∀ s ∈ Finset.Icc 1 T, ∀ n, DifferentiableAt ℝ (fun θ ↦ η θ i s n) θ₀)
    (hR : ∀ s ∈ Finset.Icc 1 T, ∀ i j, DifferentiableAt ℝ (fun θ ↦ (M θ).R s i j) θ₀)
    (hR_pos : ∀ s ∈ Finset.Icc 1 T, ((M θ₀).R s).PosDef) :
    DifferentiableAt ℝ (fun θ ↦ batchEnKFLogLikelihood (M θ) IB y (z₀ θ) (ζ θ) (η θ) T) θ₀ := by
  simp_rw [batchEnKFLogLikelihood_def]
  refine (differentiableAt_finset_sum_real IB fun i hi ↦ ?_).const_mul ((IB.card : ℝ)⁻¹)
  exact differentiableAt_enkfLogLikelihood hN M (y i) (fun θ' ↦ z₀ θ' i) (fun θ' ↦ ζ θ' i)
    (fun θ' ↦ η θ' i) T (hG i hi) (hObs i hi) (hz₀ i hi) (hζ i hi) (hη i hi) hR hR_pos

/-- Pointwise Fréchet differentiability of the TBPTT subwindow EnKF log-likelihood
$\theta \mapsto \mathcal{L}_{\mathrm{EnKF}}^{(t_0, t_1]}(\theta)$ at `θ₀`. -/
theorem differentiableAt_enkfSubwindowLogLikelihood {E dz du dy : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite dz] [Fintype du] [DecidableEq du] [Fintype dy] [DecidableEq dy]
    {N : ℕ} (hN : 2 ≤ N)
    (M : E → ReducedOrderSSM dz du dy) (y : ℕ → EuclideanSpace ℝ dy)
    (z₀ : E → Fin N → EuclideanSpace ℝ dz)
    (ζ : E → ℕ → Fin N → EuclideanSpace ℝ dz)
    (η : E → ℕ → Fin N → EuclideanSpace ℝ dy)
    {θ₀ : E} (t₀ t₁ : ℕ)
    (hG : ∀ s < t₁, ∀ k, DifferentiableAt ℝ
      (fun p : E × EuclideanSpace ℝ dz ↦ (M p.1).G p.2)
      (θ₀, enkfParticles (M θ₀) y (z₀ θ₀) (ζ θ₀) (η θ₀) s k))
    (hObs : ∀ s ∈ Finset.Icc 1 t₁, ∀ m, DifferentiableAt ℝ
      (fun p : E × EuclideanSpace ℝ dz ↦ (M p.1).combinedObsOp s p.2)
      (θ₀, enkfForecastParticles (M θ₀) y (z₀ θ₀) (ζ θ₀) (η θ₀) s m))
    (hz₀ : ∀ n, DifferentiableAt ℝ (fun θ ↦ z₀ θ n) θ₀)
    (hζ : ∀ s ∈ Finset.Icc 1 t₁, ∀ n, DifferentiableAt ℝ (fun θ ↦ ζ θ s n) θ₀)
    (hη : ∀ s ∈ Finset.Icc 1 t₁, ∀ n, DifferentiableAt ℝ (fun θ ↦ η θ s n) θ₀)
    (hR : ∀ s ∈ Finset.Icc 1 t₁, ∀ i j, DifferentiableAt ℝ (fun θ ↦ (M θ).R s i j) θ₀)
    (hR_pos : ∀ s ∈ Finset.Icc 1 t₁, ((M θ₀).R s).PosDef) :
    DifferentiableAt ℝ
      (fun θ ↦ enkfSubwindowLogLikelihood (M θ) y (z₀ θ) (ζ θ) (η θ) t₀ t₁) θ₀ := by
  let _ : Fintype dz := Fintype.ofFinite dz
  simp_rw [enkfSubwindowLogLikelihood_def]
  refine differentiableAt_finset_sum_real (Finset.Ioc t₀ t₁) fun t ht_ioc ↦ ?_
  have ht_pos : 1 ≤ t := by
    have := (Finset.mem_Ioc.mp ht_ioc).1
    omega
  have ht_le : t ≤ t₁ := (Finset.mem_Ioc.mp ht_ioc).2
  have ht : t ∈ Finset.Icc 1 t₁ := Finset.mem_Icc.mpr ⟨ht_pos, ht_le⟩
  have hsub : Finset.Icc 1 (t - 1) ⊆ Finset.Icc 1 t₁ :=
    Finset.Icc_subset_Icc_right (Nat.le_trans (Nat.sub_le t 1) ht_le)
  have hz_prev : ∀ k, DifferentiableAt ℝ
      (fun θ' ↦ enkfParticles (M θ') y (z₀ θ') (ζ θ') (η θ') (t - 1) k) θ₀ :=
    differentiableAt_enkfParticles hN M y z₀ ζ η (t - 1)
      (fun s hs ↦ hG s (by omega))
      (fun s hs ↦ hObs s (hsub hs)) hz₀
      (fun s hs ↦ hζ s (hsub hs))
      (fun s hs ↦ hη s (hsub hs))
      (fun s hs ↦ hR s (hsub hs))
      (fun s hs ↦ hR_pos s (hsub hs))
  have hG_step : ∀ k, DifferentiableAt ℝ
      (fun θ' ↦ (M θ').G (enkfParticles (M θ') y (z₀ θ') (ζ θ') (η θ') (t - 1) k)) θ₀ :=
    fun k ↦ differentiableAt_comp_pair_at (hG (t - 1) (by omega) k) (hz_prev k)
  have hzf : ∀ m, DifferentiableAt ℝ
      (fun θ' ↦ enkfForecastParticles (M θ') y (z₀ θ') (ζ θ') (η θ') t m) θ₀ := fun m ↦ by
    simp only [enkfForecastParticles_def]
    exact differentiableAt_enkfForecastStep hG_step (fun k ↦ hζ t ht k) m
  have hObs_zf : ∀ m, DifferentiableAt ℝ
      (fun θ' ↦ (M θ').combinedObsOp t
        (enkfForecastParticles (M θ') y (z₀ θ') (ζ θ') (η θ') t m)) θ₀ := fun m ↦
    differentiableAt_comp_pair_at (hObs t ht m) (hzf m)
  exact differentiableAt_enkfLogLikelihoodStep hN (y t) hObs_zf
    (fun i j ↦ hR t ht i j) (hR_pos t ht)

/-- **Pathwise Fréchet Differentiability of EnKF Particle Trajectories**: for $N \ge 2$,
positive-definite $R_t(\theta) \succ 0$, jointly $\mathbb{R}$-differentiable latent dynamics
$(\theta, z) \mapsto G_\alpha(z)$ and combined observation maps $(\theta, z) \mapsto
\mathcal{H}_{\gamma,t}(z)$, and $\mathbb{R}$-differentiable reparameterized perturbations
$(z_0(\theta), \zeta_t(\theta), \eta_t(\theta))$, every particle $z_t^n(\theta)$ is globally
`Differentiable ℝ` in $\theta$. -/
theorem differentiable_enkfParticles {E dz du dy : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite dz] [Fintype du] [DecidableEq du] [Fintype dy] [DecidableEq dy]
    {N : ℕ} (hN : 2 ≤ N)
    (M : E → ReducedOrderSSM dz du dy) (y : ℕ → EuclideanSpace ℝ dy)
    (z₀ : E → Fin N → EuclideanSpace ℝ dz)
    (ζ : E → ℕ → Fin N → EuclideanSpace ℝ dz)
    (η : E → ℕ → Fin N → EuclideanSpace ℝ dy)
    (hG : Differentiable ℝ (fun p : E × EuclideanSpace ℝ dz ↦ (M p.1).G p.2))
    (hObs : ∀ t, Differentiable ℝ (fun p : E × EuclideanSpace ℝ dz ↦ (M p.1).combinedObsOp t p.2))
    (hz₀ : ∀ n, Differentiable ℝ (fun θ ↦ z₀ θ n))
    (hζ : ∀ t n, Differentiable ℝ (fun θ ↦ ζ θ t n))
    (hη : ∀ t n, Differentiable ℝ (fun θ ↦ η θ t n))
    (hR : ∀ t i j, Differentiable ℝ (fun θ ↦ (M θ).R t i j))
    (hR_pos : ∀ θ t, ((M θ).R t).PosDef) :
    ∀ t n, Differentiable ℝ (fun θ ↦ enkfParticles (M θ) y (z₀ θ) (ζ θ) (η θ) t n) :=
  fun t n θ ↦ differentiableAt_enkfParticles hN M y z₀ ζ η t
    (fun _ _ _ ↦ hG _) (fun s _ _ ↦ hObs s _) (fun k ↦ hz₀ k θ)
    (fun s _ k ↦ hζ s k θ) (fun s _ k ↦ hη s k θ) (fun s _ i j ↦ hR s i j θ)
    (fun s _ ↦ hR_pos θ s) n

/-- **Main Pathwise Autodiff Theorem (Subsection 3.3, line 362)**: under the
hypotheses of `differentiable_enkfParticles`, the sequential $T$-step EnKF data log-likelihood
estimator $\theta \mapsto \mathcal{L}_{\mathrm{EnKF}}(\theta)$ is globally Fréchet differentiable
(`Differentiable ℝ`). -/
theorem differentiable_enkfLogLikelihood {E dz du dy : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite dz] [Fintype du] [DecidableEq du] [Fintype dy] [DecidableEq dy]
    {N : ℕ} (hN : 2 ≤ N)
    (M : E → ReducedOrderSSM dz du dy) (y : ℕ → EuclideanSpace ℝ dy)
    (z₀ : E → Fin N → EuclideanSpace ℝ dz)
    (ζ : E → ℕ → Fin N → EuclideanSpace ℝ dz)
    (η : E → ℕ → Fin N → EuclideanSpace ℝ dy)
    (hG : Differentiable ℝ (fun p : E × EuclideanSpace ℝ dz ↦ (M p.1).G p.2))
    (hObs : ∀ t, Differentiable ℝ (fun p : E × EuclideanSpace ℝ dz ↦ (M p.1).combinedObsOp t p.2))
    (hz₀ : ∀ n, Differentiable ℝ (fun θ ↦ z₀ θ n))
    (hζ : ∀ t n, Differentiable ℝ (fun θ ↦ ζ θ t n))
    (hη : ∀ t n, Differentiable ℝ (fun θ ↦ η θ t n))
    (hR : ∀ t i j, Differentiable ℝ (fun θ ↦ (M θ).R t i j))
    (hR_pos : ∀ θ t, ((M θ).R t).PosDef) (T : ℕ) :
    Differentiable ℝ (fun θ ↦ enkfLogLikelihood (M θ) y (z₀ θ) (ζ θ) (η θ) T) :=
  fun θ ↦ differentiableAt_enkfLogLikelihood hN M y z₀ ζ η T
    (fun _ _ _ ↦ hG _) (fun s _ _ ↦ hObs s _) (fun k ↦ hz₀ k θ)
    (fun s _ k ↦ hζ s k θ) (fun s _ k ↦ hη s k θ) (fun s _ i j ↦ hR s i j θ)
    (fun s _ ↦ hR_pos θ s)

/-- Global Fréchet differentiability of the mini-batch averaged EnKF log-likelihood
$\theta \mapsto \bar{\mathcal{L}}_{\mathrm{EnKF}}(\theta; \mathcal{I}_B)$ (Algorithm 2,
line 362). -/
theorem differentiable_batchEnKFLogLikelihood {E ι dz du dy : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite dz] [Fintype du] [DecidableEq du] [Fintype dy] [DecidableEq dy]
    {N : ℕ} (hN : 2 ≤ N)
    (M : E → ReducedOrderSSM dz du dy) (IB : Finset ι)
    (y : ι → ℕ → EuclideanSpace ℝ dy)
    (z₀ : E → ι → Fin N → EuclideanSpace ℝ dz)
    (ζ : E → ι → ℕ → Fin N → EuclideanSpace ℝ dz)
    (η : E → ι → ℕ → Fin N → EuclideanSpace ℝ dy)
    (hG : Differentiable ℝ (fun p : E × EuclideanSpace ℝ dz ↦ (M p.1).G p.2))
    (hObs : ∀ t, Differentiable ℝ (fun p : E × EuclideanSpace ℝ dz ↦ (M p.1).combinedObsOp t p.2))
    (hz₀ : ∀ i n, Differentiable ℝ (fun θ ↦ z₀ θ i n))
    (hζ : ∀ i t n, Differentiable ℝ (fun θ ↦ ζ θ i t n))
    (hη : ∀ i t n, Differentiable ℝ (fun θ ↦ η θ i t n))
    (hR : ∀ t i j, Differentiable ℝ (fun θ ↦ (M θ).R t i j))
    (hR_pos : ∀ θ t, ((M θ).R t).PosDef) (T : ℕ) :
    Differentiable ℝ (fun θ ↦ batchEnKFLogLikelihood (M θ) IB y (z₀ θ) (ζ θ) (η θ) T) :=
  fun θ ↦ differentiableAt_batchEnKFLogLikelihood hN M IB y z₀ ζ η T
    (fun _ _ _ _ _ ↦ hG _) (fun _ _ s _ _ ↦ hObs s _) (fun i _ n ↦ hz₀ i n θ)
    (fun i _ s _ n ↦ hζ i s n θ) (fun i _ s _ n ↦ hη i s n θ)
    (fun s _ i j ↦ hR s i j θ) (fun s _ ↦ hR_pos θ s)

/-- Global Fréchet differentiability of the TBPTT subwindow EnKF log-likelihood
$\theta \mapsto \mathcal{L}_{\mathrm{EnKF}}^{(t_0, t_1]}(\theta)$ (`ROAD-EnKF.tex`, Section 4.2,
line 416). -/
theorem differentiable_enkfSubwindowLogLikelihood {E dz du dy : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite dz] [Fintype du] [DecidableEq du] [Fintype dy] [DecidableEq dy]
    {N : ℕ} (hN : 2 ≤ N)
    (M : E → ReducedOrderSSM dz du dy) (y : ℕ → EuclideanSpace ℝ dy)
    (z₀ : E → Fin N → EuclideanSpace ℝ dz)
    (ζ : E → ℕ → Fin N → EuclideanSpace ℝ dz)
    (η : E → ℕ → Fin N → EuclideanSpace ℝ dy)
    (hG : Differentiable ℝ (fun p : E × EuclideanSpace ℝ dz ↦ (M p.1).G p.2))
    (hObs : ∀ t, Differentiable ℝ (fun p : E × EuclideanSpace ℝ dz ↦ (M p.1).combinedObsOp t p.2))
    (hz₀ : ∀ n, Differentiable ℝ (fun θ ↦ z₀ θ n))
    (hζ : ∀ t n, Differentiable ℝ (fun θ ↦ ζ θ t n))
    (hη : ∀ t n, Differentiable ℝ (fun θ ↦ η θ t n))
    (hR : ∀ t i j, Differentiable ℝ (fun θ ↦ (M θ).R t i j))
    (hR_pos : ∀ θ t, ((M θ).R t).PosDef) (t₀ t₁ : ℕ) :
    Differentiable ℝ (fun θ ↦ enkfSubwindowLogLikelihood (M θ) y (z₀ θ) (ζ θ) (η θ) t₀ t₁) :=
  fun θ ↦ differentiableAt_enkfSubwindowLogLikelihood hN M y z₀ ζ η t₀ t₁
    (fun _ _ _ ↦ hG _) (fun s _ _ ↦ hObs s _) (fun k ↦ hz₀ k θ)
    (fun s _ k ↦ hζ s k θ) (fun s _ k ↦ hη s k θ) (fun s _ i j ↦ hR s i j θ)
    (fun s _ ↦ hR_pos θ s)

end EnKFDifferentiability

/-! ### 3. Algorithm 2 (ROAD-EnKF), Regularized Training, and Probabilistic Pushforward -/

section RoadEnkfAlgorithm

/-- Augmented reduced-order SSM (`ROAD-EnKF.tex`, Section 4.3, line 470)
lifting the decoder to $z \mapsto [\mathcal{D}_\gamma(z)^\top, z^\top]^\top$ and observation noise
covariance to $R_t^{\mathrm{aug}} = \mathrm{diag}(R_t, \sigma^2 I_{d_z})$ for training-phase EnKF
likelihood regularization. -/
noncomputable def augmentedReducedOrderSSM {dz du dy : Type*} [DecidableEq dz]
    (M : ReducedOrderSSM dz du dy) (σ : ℝ) : ReducedOrderSSM dz (du ⊕ dz) (dy ⊕ dz) where
  G := M.G
  S := M.S
  D := fun z ↦ WithLp.toLp 2 (Sum.elim (M.D z).ofLp z.ofLp)
  H := fun t ↦ Matrix.fromBlocks (M.H t) 0 0 (1 : Matrix dz dz ℝ)
  R := fun t ↦ augmentedObsCov (M.R t) σ
  initLaw := M.initLaw

/-- The combined observation operator of `augmentedReducedOrderSSM M σ` coincides identically with
`augmentedObsOp (M.combinedObsOp t)`. -/
theorem augmentedReducedOrderSSM_combinedObsOp {dz du dy : Type*}
    [Fintype du] [DecidableEq du] [Fintype dz] [DecidableEq dz]
    (M : ReducedOrderSSM dz du dy) (σ : ℝ) (t : ℕ) (z : EuclideanSpace ℝ dz) :
    (augmentedReducedOrderSSM M σ).combinedObsOp t z = augmentedObsOp (M.combinedObsOp t) z := by
  ext idx
  have happly := congr_fun (Matrix.ofLp_toLpLin (p := 2) (q := 2)
    ((augmentedReducedOrderSSM M σ).H t) ((augmentedReducedOrderSSM M σ).D z)) idx
  rw [Matrix.toLin'_apply] at happly
  have happlyM := congr_fun (Matrix.ofLp_toLpLin (p := 2) (q := 2) (M.H t) (M.D z))
  cases idx with
  | inl i =>
    have hM := happlyM i
    rw [Matrix.toLin'_apply] at hM
    simp only [ReducedOrderSSM.combinedObsOp_apply, augmentedReducedOrderSSM] at happly ⊢
    rw [happly]
    simp [Matrix.fromBlocks_mulVec, hM]
  | inr j =>
    simp only [ReducedOrderSSM.combinedObsOp_apply, augmentedReducedOrderSSM] at happly ⊢
    rw [happly]
    simp [Matrix.fromBlocks_mulVec]

/-- Whenever $R_t \succ 0$ and $\sigma \ne 0$, the observation noise covariance of
`augmentedReducedOrderSSM M σ` is positive definite. -/
theorem posDef_augmentedReducedOrderSSM_R {dz du dy : Type*}
    [Finite dy] [Finite dz] [DecidableEq dz]
    {M : ReducedOrderSSM dz du dy} {t : ℕ} (hR : (M.R t).PosDef) {σ : ℝ} (hσ : σ ≠ 0) :
    ((augmentedReducedOrderSSM M σ).R t).PosDef :=
  posDef_augmentedObsCov hR hσ

/-- Single gradient-ascent parameter update $\theta^{k+1} = \theta^k + \eta \nabla_\theta
J(\theta^k)$ in Euclidean parameter space `EuclideanSpace ℝ dθ` (Algorithm 2,
line 363). -/
noncomputable def roadEnkfGradientStep {dθ : Type*} [DecidableEq dθ]
    (J : EuclideanSpace ℝ dθ → ℝ) (lr : ℝ) (θ : EuclideanSpace ℝ dθ) : EuclideanSpace ℝ dθ :=
  θ + lr • WithLp.toLp 2 (fun j : dθ ↦ fderiv ℝ J θ (EuclideanSpace.single j 1))

lemma roadEnkfGradientStep_def {dθ : Type*} [DecidableEq dθ]
    (J : EuclideanSpace ℝ dθ → ℝ) (lr : ℝ) (θ : EuclideanSpace ℝ dθ) :
    roadEnkfGradientStep J lr θ =
      θ + lr • WithLp.toLp 2 (fun j : dθ ↦ fderiv ℝ J θ (EuclideanSpace.single j 1)) := by rfl

/-- Multi-step SGD / gradient-ascent parameter trajectory $\{\theta^k\}_{k \ge 0}$ generated by
iterating `roadEnkfGradientStep` with step-indexed mini-batch objectives `J k`
(Algorithm 2, lines 358–364). -/
noncomputable def roadEnkfTrainIterates {dθ : Type*} [DecidableEq dθ]
    (J : ℕ → EuclideanSpace ℝ dθ → ℝ) (lr : ℝ) (θ₀ : EuclideanSpace ℝ dθ) :
    ℕ → EuclideanSpace ℝ dθ
  | 0 => θ₀
  | k + 1 => roadEnkfGradientStep (J k) lr (roadEnkfTrainIterates J lr θ₀ k)

@[simp, grind =] lemma roadEnkfTrainIterates_zero {dθ : Type*} [DecidableEq dθ]
    (J : ℕ → EuclideanSpace ℝ dθ → ℝ) (lr : ℝ) (θ₀ : EuclideanSpace ℝ dθ) :
    roadEnkfTrainIterates J lr θ₀ 0 = θ₀ := by rfl

@[simp, grind =] lemma roadEnkfTrainIterates_succ {dθ : Type*} [DecidableEq dθ]
    (J : ℕ → EuclideanSpace ℝ dθ → ℝ) (lr : ℝ) (θ₀ : EuclideanSpace ℝ dθ) (k : ℕ) :
    roadEnkfTrainIterates J lr θ₀ (k + 1) =
      roadEnkfGradientStep (J k) lr (roadEnkfTrainIterates J lr θ₀ k) := by rfl

/-- Test-phase state reconstruction ensemble $u_t^n = \mathcal{D}_\gamma(z_t^n)$ obtained by
decoding filtered latent particles $z_{0:T}^{1:N}$ (Algorithm 2, lines 366, 368). -/
def roadEnkfReconstructParticles {N : ℕ} {dz du : Type*}
    (D : EuclideanSpace ℝ dz → EuclideanSpace ℝ du)
    (zFilt : ℕ → Fin N → EuclideanSpace ℝ dz) (t : ℕ) (n : Fin N) : EuclideanSpace ℝ du :=
  D (zFilt t n)

@[simp, grind =] lemma roadEnkfReconstructParticles_apply {N : ℕ} {dz du : Type*}
    (D : EuclideanSpace ℝ dz → EuclideanSpace ℝ du)
    (zFilt : ℕ → Fin N → EuclideanSpace ℝ dz) (t : ℕ) (n : Fin N) :
    roadEnkfReconstructParticles D zFilt t n = D (zFilt t n) := by rfl

/-- Open-loop latent forecast recursion $z_{T+s}^n = G_\alpha(z_{T+s-1}^n) + \zeta_{T+s}^n$
starting from the terminal filtered ensemble $z_T^{1:N}$ (Algorithm 2, line 367). -/
def roadEnkfOpenLoopLatentForecast {N : ℕ} {dz : Type*}
    (G : EuclideanSpace ℝ dz → EuclideanSpace ℝ dz)
    (zT : Fin N → EuclideanSpace ℝ dz) (ζ : ℕ → Fin N → EuclideanSpace ℝ dz) (T : ℕ) :
    ℕ → Fin N → EuclideanSpace ℝ dz
  | 0 => zT
  | s + 1 => enkfForecastStep G (roadEnkfOpenLoopLatentForecast G zT ζ T s) (ζ (T + s + 1))

@[simp, grind =] lemma roadEnkfOpenLoopLatentForecast_zero {N : ℕ} {dz : Type*}
    (G : EuclideanSpace ℝ dz → EuclideanSpace ℝ dz)
    (zT : Fin N → EuclideanSpace ℝ dz) (ζ : ℕ → Fin N → EuclideanSpace ℝ dz) (T : ℕ) :
    roadEnkfOpenLoopLatentForecast G zT ζ T 0 = zT := by rfl

@[simp, grind =] lemma roadEnkfOpenLoopLatentForecast_succ {N : ℕ} {dz : Type*}
    (G : EuclideanSpace ℝ dz → EuclideanSpace ℝ dz)
    (zT : Fin N → EuclideanSpace ℝ dz) (ζ : ℕ → Fin N → EuclideanSpace ℝ dz) (T s : ℕ) :
    roadEnkfOpenLoopLatentForecast G zT ζ T (s + 1) =
      enkfForecastStep G (roadEnkfOpenLoopLatentForecast G zT ζ T s) (ζ (T + s + 1)) := by rfl

/-- Decoded multi-step state forecast ensemble $u_{T+s}^n = \mathcal{D}_\gamma(z_{T+s}^n)$ for
lead time $s \ge 1$ (Algorithm 2, line 368). -/
def roadEnkfForecastParticles {N : ℕ} {dz du : Type*}
    (G : EuclideanSpace ℝ dz → EuclideanSpace ℝ dz)
    (D : EuclideanSpace ℝ dz → EuclideanSpace ℝ du)
    (zT : Fin N → EuclideanSpace ℝ dz) (ζ : ℕ → Fin N → EuclideanSpace ℝ dz) (T s : ℕ) :
    Fin N → EuclideanSpace ℝ du :=
  fun n ↦ D (roadEnkfOpenLoopLatentForecast G zT ζ T s n)

@[simp, grind =] lemma roadEnkfForecastParticles_apply {N : ℕ} {dz du : Type*}
    (G : EuclideanSpace ℝ dz → EuclideanSpace ℝ dz)
    (D : EuclideanSpace ℝ dz → EuclideanSpace ℝ du)
    (zT : Fin N → EuclideanSpace ℝ dz) (ζ : ℕ → Fin N → EuclideanSpace ℝ dz) (T s : ℕ) (n : Fin N) :
    roadEnkfForecastParticles G D zT ζ T s n =
      D (roadEnkfOpenLoopLatentForecast G zT ζ T s n) := by rfl

/-- Equally weighted empirical particle measure $\frac{1}{N} \sum_{n=1}^N \delta_{x^n}$ on a
measurable space `α`. -/
noncomputable def empiricalParticleMeasure {N : ℕ} {α : Type*} [MeasurableSpace α]
    (x : Fin N → α) : Measure α :=
  (N : ℝ≥0∞)⁻¹ • ∑ n : Fin N, Measure.dirac (x n)

lemma empiricalParticleMeasure_def {N : ℕ} {α : Type*} [MeasurableSpace α] (x : Fin N → α) :
    empiricalParticleMeasure x = (N : ℝ≥0∞)⁻¹ • ∑ n : Fin N, Measure.dirac (x n) := by rfl

/-- **Probabilistic Pushforward of Empirical Particle Approximations (`ROAD-EnKF.tex`, Section 3.3,
line 350)**: pushing forward the empirical latent particle measure $\frac{1}{N}\sum_{n=1}^N
\delta_{z_t^n}$ through a measurable decoder $\mathcal{D}_\gamma$ yields the empirical state
particle measure $\frac{1}{N}\sum_{n=1}^N \delta_{\mathcal{D}_\gamma(z_t^n)}$ for both filtering
($0 \le t \le T$) and forecasting ($T + 1 \le t \le T + T_f$). -/
theorem map_empiricalParticleMeasure {N : ℕ} {dz du : Type*}
    [MeasurableSpace dz] [MeasurableSpace du]
    (z : Fin N → dz) {D : dz → du} (hD : Measurable D) :
    (empiricalParticleMeasure z).map D = empiricalParticleMeasure (fun n ↦ D (z n)) := by
  rw [empiricalParticleMeasure_def, empiricalParticleMeasure_def,
    Measure.map_smul (hf := hD.aemeasurable)]
  refine congrArg ((N : ℝ≥0∞)⁻¹ • ·) ?_
  induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
  | empty => simp
  | @insert n s hn ih =>
    rw [Finset.sum_insert hn, Finset.sum_insert hn,
      Measure.map_add _ _ hD, ih]
    simp [hD]

private lemma det_enkfInnovationCov_fin_two_ge_and_lt {dy : Type*} [Fintype dy] [DecidableEq dy]
    (yf : Fin 2 → dy → ℝ) {R : Matrix dy dy ℝ} (hR : R.PosDef) :
    R.det ≤ (enkfInnovationCov yf R).det ∧
      (yf 0 ≠ yf 1 → R.det < (enkfInnovationCov yf R).det) := by
  rw [det_enkfInnovationCov_eq_mul (by decide) yf hR.isUnit]
  let Y := normalizedAnomalyMatrix yf
  let A : Matrix (Fin 2) (Fin 2) ℝ := Yᵀ * R⁻¹ * Y
  have hA_psd : A.PosSemidef := by
    simpa [A, Matrix.mul_assoc, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hR.inv.posSemidef.mul_mul_conjTranspose_same Yᵀ
  have hcap_eq : enkfEnsembleCapacitance yf R = 1 + A := enkfEnsembleCapacitance_def yf R
  have h00 : 0 ≤ A 0 0 := hA_psd.diag_nonneg; have h11 : 0 ≤ A 1 1 := hA_psd.diag_nonneg
  have hdetA : 0 ≤ A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
    simpa [Matrix.det_fin_two] using hA_psd.det_nonneg
  have hdet_cap : (enkfEnsembleCapacitance yf R).det =
      1 + A 0 0 + A 1 1 + (A 0 0 * A 1 1 - A 0 1 * A 1 0) := by
    rw [hcap_eq, Matrix.det_fin_two]
    simp only [Matrix.add_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
    ring
  refine ⟨le_mul_of_one_le_left hR.det_pos.le (by linarith), fun hyf ↦ ?_⟩
  have hcol0 : (fun i : dy ↦ Y i 0) ≠ 0 := fun hzero ↦ hyf <| funext fun i ↦ by
    have hi := congr_fun hzero i
    simp only [Y, normalizedAnomalyMatrix_apply, ensembleMean_apply, Fin.sum_univ_two,
      Pi.zero_apply, show (Real.sqrt (((2 : ℕ) : ℝ) - 1))⁻¹ = 1 by norm_num, one_mul] at hi
    linarith
  have hA00_pos : 0 < A 0 0 := by
    have hv : dotProduct (fun i ↦ Y i 0) (R⁻¹ *ᵥ fun i ↦ Y i 0) = A 0 0 := by
      simp only [A, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [← hv]; simpa [dotProduct] using hR.inv.dotProduct_mulVec_pos hcol0
  exact lt_mul_of_one_lt_left hR.det_pos (by linarith)

private lemma dotProduct_inv_ge_of_mulVec_eq {dy : Type*} [Fintype dy] [DecidableEq dy]
    {A : Matrix dy dy ℝ} (hA : A.PosDef) (e u : dy → ℝ) (he : A *ᵥ e = e)
    (horth : dotProduct u e = 0) :
    dotProduct e e ≤ dotProduct (e + u) (A⁻¹ *ᵥ (e + u)) := by
  have he_inv : A⁻¹ *ᵥ e = e := by
    rw [← he, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA.det_pos.ne'.isUnit,
      Matrix.one_mulVec, he]
  have hsymm : (A⁻¹)ᵀ = A⁻¹ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.inv.isHermitian.eq
  have hcross : dotProduct e (A⁻¹ *ᵥ u) = 0 := by
    rwa [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, he_inv, dotProduct_comm]
  have hu : 0 ≤ dotProduct u (A⁻¹ *ᵥ u) := by
    simpa using hA.inv.posSemidef.dotProduct_mulVec_nonneg u
  rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, he_inv, hcross]; linarith

private lemma dotProduct_ensembleMean_eq_zero {dy : Type*} [Fintype dy]
    (yf : Fin 2 → dy → ℝ) (e : dy → ℝ) (h : ∀ n : Fin 2, dotProduct (yf n) e = 0) :
    dotProduct (ensembleMean yf) e = 0 := by
  simp only [ensembleMean_apply, dotProduct, Fin.sum_univ_two]
  have h0 := h 0; have h1 := h 1; simp only [dotProduct] at h0 h1
  calc ∑ i : dy, ((2 : ℝ)⁻¹ * (yf 0 i + yf 1 i)) * e i
      = (2 : ℝ)⁻¹ * (∑ i : dy, yf 0 i * e i + ∑ i : dy, yf 1 i * e i) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = 0 := by rw [h0, h1]; ring

private lemma enkfInnovationCov_mulVec_eq_of_orthog {dy : Type*} [Fintype dy]
    (yf : Fin 2 → dy → ℝ) (R : Matrix dy dy ℝ) (e : dy → ℝ)
    (heR : R *ᵥ e = e) (hyf_orth : ∀ n : Fin 2, dotProduct (yf n) e = 0) :
    enkfInnovationCov yf R *ᵥ e = e := by
  have hmean_orth := dotProduct_ensembleMean_eq_zero yf e hyf_orth
  have hcov_mul : ensembleCovarianceMatrix yf *ᵥ e = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, ensembleCovarianceMatrix_apply, Pi.zero_apply,
      show (((2 : ℕ) : ℝ) - 1)⁻¹ = (1 : ℝ) by norm_num, one_mul]
    have hsum : ∀ n : Fin 2, ∑ x : dy, (yf n x - ensembleMean yf x) * e x = 0 := fun n ↦ by
      have hn := hyf_orth n; have hm := hmean_orth
      simp only [dotProduct] at hn hm
      simp only [sub_mul, Finset.sum_sub_distrib, hn, hm, sub_self]
    calc ∑ x : dy,
          (∑ n : Fin 2, (yf n i - ensembleMean yf i) * (yf n x - ensembleMean yf x)) * e x
        = ∑ n : Fin 2, (yf n i - ensembleMean yf i) *
            ∑ x : dy, (yf n x - ensembleMean yf x) * e x := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := Finset.sum_eq_zero fun n _ ↦ by rw [hsum n, mul_zero]
  rw [enkfInnovationCov_def, Matrix.add_mulVec, hcov_mul, heR, zero_add]

private lemma enkfLogLikelihoodStep_bound_of_orthog {dz dy : Type*} [Fintype dy] [DecidableEq dy]
    (obsOp : EuclideanSpace ℝ dz → EuclideanSpace ℝ dy) {R : Matrix dy dy ℝ} (hR : R.PosDef)
    (y : EuclideanSpace ℝ dy) (zf : Fin 2 → EuclideanSpace ℝ dz)
    (heR : R *ᵥ y.ofLp = y.ofLp)
    (hobs_orth : ∀ n : Fin 2, dotProduct ((obsOp (zf n)).ofLp) y.ofLp = 0) :
    enkfLogLikelihoodStep obsOp R y zf ≤
      -(1 / 2 : ℝ) * ((Fintype.card dy : ℝ) * Real.log (2 * Real.pi) +
        Real.log R.det + dotProduct y.ofLp y.ofLp) ∧
    (obsOp (zf 0) ≠ obsOp (zf 1) → enkfLogLikelihoodStep obsOp R y zf <
      -(1 / 2 : ℝ) * ((Fintype.card dy : ℝ) * Real.log (2 * Real.pi) +
        Real.log R.det + dotProduct y.ofLp y.ofLp)) := by
  let yf := enkfObsEnsemble obsOp zf
  have hyf_orth : ∀ n : Fin 2, dotProduct (yf n) y.ofLp = 0 := fun n ↦ by
    simpa [yf, enkfObsEnsemble_apply] using hobs_orth n
  have hcov_pos : (enkfInnovationCov yf R).PosDef := posDef_enkfInnovationCov (by decide) yf hR
  have hcov_mul := enkfInnovationCov_mulVec_eq_of_orthog yf R y.ofLp heR hyf_orth
  have hmean_orth : dotProduct (-ensembleMean yf) y.ofLp = 0 := by
    simpa [dotProduct] using dotProduct_ensembleMean_eq_zero yf y.ofLp hyf_orth
  have hquad : dotProduct y.ofLp y.ofLp ≤ dotProduct (y.ofLp - ensembleMean yf)
      ((enkfInnovationCov yf R)⁻¹ *ᵥ (y.ofLp - ensembleMean yf)) := by
    simpa only [sub_eq_add_neg] using
      dotProduct_inv_ge_of_mulVec_eq hcov_pos y.ofLp (-ensembleMean yf) hcov_mul hmean_orth
  obtain ⟨hdet_le, hdet_lt⟩ := det_enkfInnovationCov_fin_two_ge_and_lt yf hR
  rw [enkfLogLikelihoodStep_def, gaussianInnovLogLikelihoodStep_def]
  change -(1 / 2 : ℝ) * (_ + Real.log (enkfInnovationCov yf R).det + _) ≤ _ ∧ _
  refine ⟨by linarith [Real.log_le_log hR.det_pos hdet_le], fun hne ↦ ?_⟩
  have hlt := Real.log_lt_log hR.det_pos (hdet_lt fun h ↦ hne (WithLp.ofLp_injective 2 (by
    simpa [yf, enkfObsEnsemble_apply] using h)))
  linarith

private lemma enkfLogLikelihoodStep_zero_ensemble_eq {dz dy : Type*} [Fintype dy] [DecidableEq dy]
    (obsOp : EuclideanSpace ℝ dz → EuclideanSpace ℝ dy) {R : Matrix dy dy ℝ} (hR : R.PosDef)
    (y : EuclideanSpace ℝ dy) (zf : Fin 2 → EuclideanSpace ℝ dz)
    (hzero : ∀ n : Fin 2, obsOp (zf n) = 0) (heR : R *ᵥ y.ofLp = y.ofLp) :
    enkfLogLikelihoodStep obsOp R y zf =
      -(1 / 2 : ℝ) * ((Fintype.card dy : ℝ) * Real.log (2 * Real.pi) +
        Real.log R.det + dotProduct y.ofLp y.ofLp) := by
  have hyf : enkfObsEnsemble obsOp zf = 0 := by ext n i; simp [enkfObsEnsemble_apply, hzero n]
  have hmean : ensembleMean (enkfObsEnsemble obsOp zf) = 0 := by
    ext i; simp [ensembleMean_apply, hyf]
  have hcov : enkfInnovationCov (enkfObsEnsemble obsOp zf) R = R := by
    ext i j; simp [enkfInnovationCov_apply, ensembleCovarianceMatrix_apply, hyf]
  have he_inv : R⁻¹ *ᵥ y.ofLp = y.ofLp := by
    rw [← heR, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hR.det_pos.ne'.isUnit,
      Matrix.one_mulVec, heR]
  rw [enkfLogLikelihoodStep_def, gaussianInnovLogLikelihoodStep_def, hcov, hmean, sub_zero, he_inv]

private lemma witness_logLikelihood_two_ne {du dy : Type*} [Fintype du] [DecidableEq du]
    [Fintype dy] [DecidableEq dy]
    (M₁ M₀ : ReducedOrderSSM (Fin 1) du dy) (y : ℕ → EuclideanSpace ℝ dy)
    (z₀ : Fin 2 → EuclideanSpace ℝ (Fin 1)) (ζ₁ ζ₀ : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1))
    (η₁ η₀ : ℕ → Fin 2 → EuclideanSpace ℝ dy)
    (hR₁ : ∀ t, (M₁.R t).PosDef) (hR₀ : ∀ t, M₀.R t = M₁.R t)
    (hy : ∀ t, M₁.R t *ᵥ (y t).ofLp = (y t).ofLp)
    (hobs₁ : ∀ t z, dotProduct (M₁.combinedObsOp t z).ofLp (y t).ofLp = 0)
    (hne : M₁.combinedObsOp 1 (enkfForecastParticles M₁ y z₀ ζ₁ η₁ 1 0) ≠
      M₁.combinedObsOp 1 (enkfForecastParticles M₁ y z₀ ζ₁ η₁ 1 1))
    (hG₀ : ∀ z, M₀.G z = 0) (hζ₀ : ∀ t n, ζ₀ t n = 0) (hobs₀ : ∀ t, M₀.combinedObsOp t 0 = 0) :
    enkfLogLikelihood M₁ y z₀ ζ₁ η₁ 2 ≠ enkfLogLikelihood M₀ y z₀ ζ₀ η₀ 2 := by
  have hzf0 (t : ℕ) (n : Fin 2) : enkfForecastParticles M₀ y z₀ ζ₀ η₀ t n = 0 := by
    simp [enkfForecastParticles_def, hG₀, hζ₀]
  have hstep0 (t : ℕ) : enkfLogLikelihoodStep (M₀.combinedObsOp t) (M₀.R t) (y t)
      (enkfForecastParticles M₀ y z₀ ζ₀ η₀ t) = -(1 / 2 : ℝ) *
        ((Fintype.card dy : ℝ) * Real.log (2 * Real.pi) +
          Real.log (M₁.R t).det + dotProduct (y t).ofLp (y t).ofLp) := by
    rw [enkfLogLikelihoodStep_zero_ensemble_eq _ (hR₀ t ▸ hR₁ t) (y t) _
      (fun n ↦ by rw [hzf0 t n, hobs₀ t]) (by rw [hR₀ t]; exact hy t), hR₀ t]
  have h1_lt := (enkfLogLikelihoodStep_bound_of_orthog (M₁.combinedObsOp 1) (hR₁ 1) (y 1)
    (enkfForecastParticles M₁ y z₀ ζ₁ η₁ 1) (hy 1) (fun n ↦ hobs₁ 1 _)).2 hne
  have h2_le := (enkfLogLikelihoodStep_bound_of_orthog (M₁.combinedObsOp 2) (hR₁ 2) (y 2)
    (enkfForecastParticles M₁ y z₀ ζ₁ η₁ 2) (hy 2) (fun n ↦ hobs₁ 2 _)).1
  rw [← hstep0 1] at h1_lt; rw [← hstep0 2] at h2_le
  simp only [enkfLogLikelihood_def, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) from by decide,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  exact ne_of_lt (by linarith)

private lemma combinedObsOp_eq_D_of_one {dz dy : Type*} [Fintype dy] [DecidableEq dy]
    (M : ReducedOrderSSM dz dy dy) {t : ℕ} (hH : M.H t = 1) (z : EuclideanSpace ℝ dz) :
    M.combinedObsOp t z = M.D z := by
  ext i; rw [ReducedOrderSSM.combinedObsOp_apply, hH]
  exact congr_fun ((Matrix.ofLp_toLpLin (p := 2) (q := 2)
    (1 : Matrix dy dy ℝ) (M.D z)).trans (Matrix.one_mulVec _)) i

private lemma witness_both_logLikelihood_two_ne
    (M₁ M₀ : ReducedOrderSSM (Fin 1) (Fin 2) (Fin 2))
    (y : ℕ → EuclideanSpace ℝ (Fin 2)) (z₀ : Fin 2 → EuclideanSpace ℝ (Fin 1))
    (ζ₁ ζ₀ : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1)) (η₁ η₀ : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2))
    (hR₁ : ∀ t, M₁.R t = 1) (hR₀ : ∀ t, M₀.R t = 1) (hH₁ : ∀ t, M₁.H t = 1)
    (hy_eq : ∀ t, y t = WithLp.toLp 2 ![1, -1])
    (hD_eq : ∀ z, (M₁.D z).ofLp 0 = (M₁.D z).ofLp 1)
    (hobs_ne : (M₁.D (enkfForecastParticles M₁ y z₀ ζ₁ η₁ 1 0)).ofLp 0 ≠
      (M₁.D (enkfForecastParticles M₁ y z₀ ζ₁ η₁ 1 1)).ofLp 0)
    (hz_ne : (enkfForecastParticles M₁ y z₀ ζ₁ η₁ 1 0).ofLp 0 ≠
      (enkfForecastParticles M₁ y z₀ ζ₁ η₁ 1 1).ofLp 0)
    (hG₀ : ∀ z, M₀.G z = 0) (hD₀ : ∀ z, M₀.D z = 0) (hζ₀ : ∀ t n, ζ₀ t n = 0) :
    enkfLogLikelihood M₁ y z₀ ζ₁ η₁ 2 ≠ enkfLogLikelihood M₀ y z₀ ζ₀ η₀ 2 ∧
      enkfLogLikelihood (augmentedReducedOrderSSM M₁ 2)
          (fun t ↦ (augmentedObsVec (y t) : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1))) z₀ ζ₁
          (fun t n ↦ (augmentedObsVec (η₁ t n) : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1))) 2 ≠
        enkfLogLikelihood (augmentedReducedOrderSSM M₀ 2)
          (fun t ↦ (augmentedObsVec (y t) : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1))) z₀ ζ₀
          (fun t n ↦ (augmentedObsVec (η₀ t n) : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1))) 2 := by
  have hR₁_pos : ∀ t, (M₁.R t).PosDef := fun t ↦ hR₁ t ▸ Matrix.PosDef.one
  have hR_aug_pos : ∀ t, ((augmentedReducedOrderSSM M₁ 2).R t).PosDef := fun t ↦
    posDef_augmentedReducedOrderSSM_R (hR₁_pos t) (by norm_num)
  have hy_mul : ∀ t, M₁.R t *ᵥ (y t).ofLp = (y t).ofLp := fun t ↦ by rw [hR₁ t, Matrix.one_mulVec]
  have hy_aug_mul : ∀ t, (augmentedReducedOrderSSM M₁ 2).R t *ᵥ
      ((augmentedObsVec (y t) : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1))).ofLp =
      ((augmentedObsVec (y t) : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1))).ofLp := fun t ↦ by
    ext idx; rcases idx with i | j
    · fin_cases i <;>
        simp [augmentedReducedOrderSSM, hR₁ t, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Fin.sum_univ_two, augmentedObsVec_inl]
    · simp [augmentedReducedOrderSSM, hR₁ t, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        augmentedObsVec_inr]
  have hobs_orth : ∀ t z, dotProduct (M₁.combinedObsOp t z).ofLp (y t).ofLp = 0 := fun t z ↦ by
    simp only [combinedObsOp_eq_D_of_one M₁ (hH₁ t), hy_eq t, dotProduct, Fin.sum_univ_two]
    change (M₁.D z).ofLp 0 * 1 + (M₁.D z).ofLp 1 * (-1) = 0; linarith [hD_eq z]
  have hobs_aug_orth : ∀ t z,
      dotProduct ((augmentedReducedOrderSSM M₁ 2).combinedObsOp t z).ofLp
        ((augmentedObsVec (y t) : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1))).ofLp = 0 := fun t z ↦ by
    rw [augmentedReducedOrderSSM_combinedObsOp]
    simp only [dotProduct, Fintype.sum_sum_type, augmentedObsOp_inl, augmentedObsVec_inl,
      augmentedObsOp_inr, augmentedObsVec_inr, mul_zero, Finset.sum_const_zero, add_zero]
    simpa [dotProduct] using hobs_orth t z
  have hobs₀ : ∀ t, M₀.combinedObsOp t 0 = 0 := fun t ↦ by
    ext i; rw [ReducedOrderSSM.combinedObsOp_apply, hD₀ 0]; simp
  have hobs_aug₀ : ∀ t, (augmentedReducedOrderSSM M₀ 2).combinedObsOp t 0 = 0 := fun t ↦ by
    rw [augmentedReducedOrderSSM_combinedObsOp]; ext idx; rcases idx with i | j
    · simpa [augmentedObsOp_inl, ReducedOrderSSM.combinedObsOp_apply] using
        congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp i) (hobs₀ t)
    · simp [augmentedObsOp_inr]
  refine ⟨witness_logLikelihood_two_ne M₁ M₀ y z₀ ζ₁ ζ₀ η₁ η₀ hR₁_pos
    (fun t ↦ by rw [hR₀ t, hR₁ t]) hy_mul hobs_orth ?_ hG₀ hζ₀ hobs₀,
    witness_logLikelihood_two_ne (augmentedReducedOrderSSM M₁ 2)
      (augmentedReducedOrderSSM M₀ 2) _ z₀ ζ₁ ζ₀ _ _ hR_aug_pos
      (fun t ↦ by simp [augmentedReducedOrderSSM, hR₀ t, hR₁ t]) hy_aug_mul hobs_aug_orth ?_
      hG₀ hζ₀ hobs_aug₀⟩
  · intro h; apply hobs_ne
    have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    rwa [combinedObsOp_eq_D_of_one M₁ (hH₁ 1), combinedObsOp_eq_D_of_one M₁ (hH₁ 1)] at hc
  · intro h; apply hz_ne
    have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) ↦ v.ofLp (Sum.inr 0)) h
    rw [augmentedReducedOrderSSM_combinedObsOp, augmentedReducedOrderSSM_combinedObsOp,
      augmentedObsOp_inr, augmentedObsOp_inr] at hc
    simpa [enkfForecastParticles_def, enkfParticles_zero, augmentedReducedOrderSSM] using hc

private lemma differentiableAt_augmentedObsOp {E dz du dy : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype dz] [DecidableEq dz]
    [Fintype du] [DecidableEq du] [Finite dy]
    (M : E → ReducedOrderSSM dz du dy) (σ : ℝ) (t : ℕ) {θ₀ : E} {z : EuclideanSpace ℝ dz}
    (hObs : DifferentiableAt ℝ (fun p : E × EuclideanSpace ℝ dz ↦ (M p.1).combinedObsOp t p.2)
      (θ₀, z)) :
    DifferentiableAt ℝ
      (fun p : E × EuclideanSpace ℝ dz ↦ (augmentedReducedOrderSSM (M p.1) σ).combinedObsOp t p.2)
      (θ₀, z) := by
  refine differentiableAt_euclideanSpace_of_coord fun idx ↦ ?_
  simp_rw [augmentedReducedOrderSSM_combinedObsOp]
  rcases idx with i | j
  · simpa only [augmentedObsOp_inl] using differentiableAt_euclideanSpace_coord hObs i
  · simpa only [augmentedObsOp_inr] using
      differentiableAt_euclideanSpace_coord (differentiableAt_snd (𝕜 := ℝ)) j

/-- **Intended-Domain Non-Vacuity Witness for Differentiable ROAD-EnKF**: exhibits a concrete
smooth parameterized reduced-order SSM (`dz = 1`, `du = 2`, `dy = 2`, `N = 2`, `T = 2`, `σ = 2`)
with positive-definite covariances `S` and `R`, non-constant nonlinear decoder `(M 1).D`,
globally Fréchet differentiable (`Differentiable ℝ`) unregularized and Tikhonov-regularized
sequential EnKF log-likelihood objectives, and strict objective variation between `θ = 0` and
`θ = 1`. -/
theorem exists_differentiable_roadEnkf_witness :
    ∃ (M : ℝ → ReducedOrderSSM (Fin 1) (Fin 2) (Fin 2))
      (y : ℕ → EuclideanSpace ℝ (Fin 2)) (z₀ : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 1))
      (ζ : ℝ → ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1))
      (η : ℝ → ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2)),
      (∀ θ, (M θ).S.PosDef) ∧ (∀ θ t, ((M θ).R t).PosDef) ∧
      (M 1).D (WithLp.toLp 2 ![1]) ≠ (M 1).D 0 ∧
      Differentiable ℝ (fun θ : ℝ ↦ enkfLogLikelihood (M θ) y (z₀ θ) (ζ θ) (η θ) 2) ∧
      Differentiable ℝ (fun θ : ℝ ↦
        enkfLogLikelihood (augmentedReducedOrderSSM (M θ) 2)
          (fun t ↦ (augmentedObsVec (y t) : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)))
          (z₀ θ) (ζ θ)
          (fun t n ↦ (augmentedObsVec (η θ t n) : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1))) 2) ∧
      enkfLogLikelihood (M 1) y (z₀ 1) (ζ 1) (η 1) 2 ≠
        enkfLogLikelihood (M 0) y (z₀ 0) (ζ 0) (η 0) 2 ∧
      enkfLogLikelihood (augmentedReducedOrderSSM (M 1) 2)
          (fun t ↦ (augmentedObsVec (y t) : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1))) (z₀ 1) (ζ 1)
          (fun t n ↦ (augmentedObsVec (η 1 t n) : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1))) 2 ≠
        enkfLogLikelihood (augmentedReducedOrderSSM (M 0) 2)
          (fun t ↦ (augmentedObsVec (y t) : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1))) (z₀ 0) (ζ 0)
          (fun t n ↦ (augmentedObsVec (η 0 t n) : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1))) 2 := by
  let M : ℝ → ReducedOrderSSM (Fin 1) (Fin 2) (Fin 2) := fun θ ↦
    { G := fun z ↦ WithLp.toLp 2 ![θ * z.ofLp 0], S := 1
      D := fun z ↦ WithLp.toLp 2 ![θ * (z.ofLp 0 + (z.ofLp 0) ^ 2),
        θ * (z.ofLp 0 + (z.ofLp 0) ^ 2)], H := fun _ ↦ 1, R := fun _ ↦ 1
      initLaw := multivariateGaussian 0 1 }
  let y : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, -1]
  let z₀ : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ n ↦
    WithLp.toLp 2 ![if n = 0 then (1 : ℝ) else -1]
  let ζ : ℝ → ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun θ _ n ↦
    WithLp.toLp 2 ![θ * (if n = 0 then (1 : ℝ) else 0)]
  let η : ℝ → ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ _ _ ↦ 0
  have hG : Differentiable ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ (M p.1).G p.2) := fun p ↦ by
    refine differentiableAt_euclideanSpace_of_coord fun i ↦ ?_; fin_cases i
    exact (differentiableAt_fst (𝕜 := ℝ)).mul
      (differentiableAt_euclideanSpace_coord (differentiableAt_snd (𝕜 := ℝ)) 0)
  have hObs : ∀ t, Differentiable ℝ
      (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ (M p.1).combinedObsOp t p.2) := fun t p ↦ by
    refine differentiableAt_euclideanSpace_of_coord fun i ↦ ?_
    have hp2 : DifferentiableAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ q.2.ofLp 0) p :=
      differentiableAt_euclideanSpace_coord (differentiableAt_snd (𝕜 := ℝ)) 0
    simp_rw [combinedObsOp_eq_D_of_one (M _) rfl]
    fin_cases i <;> exact (differentiableAt_fst (𝕜 := ℝ)).mul (hp2.add (hp2.pow 2))
  have hζ : ∀ t n, Differentiable ℝ (fun θ : ℝ ↦ ζ θ t n) := fun _ n _ ↦
    differentiableAt_euclideanSpace_of_coord fun i ↦ by
      fin_cases i; exact (differentiableAt_id (𝕜 := ℝ)).mul_const (if n = 0 then (1 : ℝ) else 0)
  have hR_pos : ∀ θ t, ((M θ).R t).PosDef := fun _ _ ↦ Matrix.PosDef.one
  have hR_aug_pos : ∀ θ t, ((augmentedReducedOrderSSM (M θ) 2).R t).PosDef :=
    fun θ t ↦ posDef_augmentedReducedOrderSSM_R (hR_pos θ t) (by norm_num)
  have hD_nonconst : (M 1).D (WithLp.toLp 2 ![1]) ≠ (M 1).D 0 := fun h ↦ by
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h; norm_num [M] at h0
  have hzf0 : enkfForecastParticles (M 1) y (z₀ 1) (ζ 1) (η 1) 1 0 = WithLp.toLp 2 ![2] := by
    ext i; fin_cases i; simp [enkfParticles_zero, M, z₀, ζ]; norm_num
  have hzf1 : enkfForecastParticles (M 1) y (z₀ 1) (ζ 1) (η 1) 1 1 = WithLp.toLp 2 ![-1] := by
    ext i; fin_cases i; simp [enkfParticles_zero, M, z₀, ζ]
  have hne := witness_both_logLikelihood_two_ne (M 1) (M 0) y (z₀ 1) (ζ 1) (ζ 0) (η 1) (η 0)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (by rw [hzf0, hzf1]; norm_num [M]) (by rw [hzf0, hzf1]; norm_num)
    (fun _ ↦ by ext i; fin_cases i; simp [M])
    (fun _ ↦ by ext i; fin_cases i <;> simp [M])
    (fun _ _ ↦ by ext i; fin_cases i; simp [ζ])
  exact ⟨M, y, z₀, ζ, η, fun _ ↦ Matrix.PosDef.one, hR_pos, hD_nonconst,
    differentiable_enkfLogLikelihood (by decide) M y z₀ ζ η hG hObs
      (fun _ ↦ differentiable_const _) hζ (fun _ _ ↦ differentiable_const _)
      (fun _ _ _ ↦ differentiable_const _) hR_pos 2,
    differentiable_enkfLogLikelihood (by decide) (fun θ ↦ augmentedReducedOrderSSM (M θ) 2)
      (fun t ↦ (augmentedObsVec (y t) : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1))) z₀ ζ
      (fun t n m ↦ (augmentedObsVec (η t n m) : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)))
      hG (fun t p ↦ differentiableAt_augmentedObsOp M 2 t (hObs t p))
      (fun _ ↦ differentiable_const _) hζ
      (fun _ _ ↦ differentiable_const (augmentedObsVec (0 : EuclideanSpace ℝ (Fin 2))))
      (fun _ i j ↦ differentiable_const (augmentedObsCov (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 i j))
      hR_aug_pos 2,
    hne.1, hne.2⟩

private lemma channelLayerNorm_normShift_two_pos {du : ℕ}
    (w : Fin 2 → Fin du → ℝ) (i : Fin 2) (x : Fin du) :
    0 < channelLayerNorm 1
      (fun j : Fin 2 ↦ if j.val = 0 then (1 : ℝ) else 0) (fun _ ↦ 2) w i x := by
  fin_cases i
  · simp only [channelLayerNorm_apply, ↓reduceIte, one_mul]
    set d : ℝ := w 0 x - channelMean w x
    have hvar_ge : d ^ 2 / 2 ≤ channelVar w x := by
      rw [channelVar_apply, Fin.sum_univ_two]
      have hd : d = w 0 x - channelMean w x := rfl
      have hsq : 0 ≤ (w 1 x - channelMean w x) ^ 2 := sq_nonneg _
      have h2 : ((2 : ℕ) : ℝ)⁻¹ = 1 / 2 := by norm_num
      rw [h2, ← hd]; linarith
    have hrad : 0 < channelVar w x + 1 :=
      add_pos_of_nonneg_of_pos (channelVar_nonneg w x) zero_lt_one
    have hsq_lt : d ^ 2 < (2 * Real.sqrt (channelVar w x + 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hrad.le]; nlinarith [sq_nonneg d]
    have hlt : -2 * Real.sqrt (channelVar w x + 1) < d := by
      by_contra hle; push Not at hle
      have hneg : 0 ≤ -d := by linarith [Real.sqrt_nonneg (channelVar w x + 1)]
      have hpos : 0 ≤ 2 * Real.sqrt (channelVar w x + 1) := by positivity
      nlinarith [show (-d) ^ 2 = d ^ 2 by ring]
    have hdiv := (lt_div_iff₀ (Real.sqrt_pos.mpr hrad)).mpr hlt
    change 0 < d / Real.sqrt (channelVar w x + 1) + 2; linarith
  · simp [channelLayerNorm_apply]

private lemma div_sqrt_sq_add_one_lt {u v : ℝ} (hu : 0 < u) (hvu : v < u) :
    v / Real.sqrt (v ^ 2 + 1) < u / Real.sqrt (u ^ 2 + 1) := by
  have hs1 : 0 < Real.sqrt (u ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hs2 : 0 < Real.sqrt (v ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  rw [div_lt_div_iff₀ hs2 hs1]
  by_cases hv : v ≤ 0
  · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hv hs1.le) (mul_pos hu hs2)
  · push Not at hv
    have hsq : (v * Real.sqrt (u ^ 2 + 1)) ^ 2 < (u * Real.sqrt (v ^ 2 + 1)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; nlinarith
    nlinarith [mul_pos hv hs1, mul_pos hu hs2]

private noncomputable def reluWitnessLayer (du : ℕ) (θ : ℝ) : FourierLayerParams 1 2 du where
  specWeight := 0
  convWeight := Matrix.of fun i _ ↦ if i.val = 0 then θ else 0
  convBias := 0
  normScale := fun i ↦ if i.val = 0 then 1 else 0
  normShift := fun _ ↦ 2
  normEps := 1

private noncomputable def reluWitnessLayers (du : ℕ) (θ : ℝ) : (l : Fin 1) →
    FourierLayerParams (channelSchedule (fun _ ↦ 2) l.castSucc)
      (channelSchedule (fun _ ↦ 2) l.succ) du
  | ⟨0, _⟩ => reluWitnessLayer du θ

private noncomputable def reluWitnessReadout (θ : ℝ) : ChannelReadoutParams 2 2 where
  weight1 := Matrix.of fun r c ↦ if r.val = 0 ∧ c.val = 0 then 1 else 0
  bias1 := fun r ↦ if r.val = 0 then 0 else 1
  weight2 := fun r ↦ if r.val = 0 then θ else 0
  bias2 := 0

private lemma reluWitnessLayers_diffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (du : ℕ) (f : E → ℝ) (θ₀ : E) (hf : DifferentiableAt ℝ f θ₀) (l : Fin 1) :
    FourierLayerParamsDiffAt (fun θ ↦ reluWitnessLayers du (f θ) l) θ₀ := by
  fin_cases l
  refine ⟨fun _ _ _ ↦ differentiableAt_const _, ?_, fun _ ↦ differentiableAt_const _,
    fun _ ↦ differentiableAt_const _, fun _ ↦ differentiableAt_const _, differentiableAt_const _⟩
  change ∀ (i : Fin 2) (j : Fin 1),
    DifferentiableAt ℝ (fun θ ↦ (reluWitnessLayer du (f θ)).convWeight i j) θ₀
  intro i _; fin_cases i
  · simpa [reluWitnessLayer] using hf
  · simp [reluWitnessLayer, differentiableAt_const]

private lemma reluWitnessReadout_diffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (θ₀ : E) (hf : DifferentiableAt ℝ f θ₀) :
    ChannelReadoutParamsDiffAt (fun θ ↦ reluWitnessReadout (f θ)) θ₀ :=
  ⟨fun _ _ ↦ differentiableAt_const _, fun _ ↦ differentiableAt_const _, fun r ↦ by
    fin_cases r <;> simp [reluWitnessReadout, hf, differentiableAt_const], differentiableAt_const _⟩

private lemma reluWitness_act_diff {du : ℕ} (v₀ : Fin 1 → Fin du → ℝ) :
    FourierLayerStackDiffAt relu (reluWitnessLayers du 1) v₀ ∧
      ∀ x (r : Fin 2), DifferentiableAt ℝ relu
        (((reluWitnessReadout 1).weight1.mulVec
          (fun c ↦ fourierLayerStack relu (reluWitnessLayers du 1) v₀ c x)) r +
          (reluWitnessReadout 1).bias1 r) := by
  have hpre : ∀ i x, 0 < fourierLayerPreAct (reluWitnessLayer du 1) v₀ i x := fun i x ↦ by
    rw [fourierLayerPreAct_apply]; exact channelLayerNorm_normShift_two_pos _ i x
  refine ⟨⟨fun i x ↦ differentiableAt_relu_of_ne_zero (hpre i x).ne', trivial⟩, fun x r ↦ ?_⟩
  refine differentiableAt_relu_of_ne_zero ?_
  erw [fourierLayerStack_succ, fourierLayerStack_zero]; fin_cases r
  · have hlay : fourierLayer relu (reluWitnessLayer du 1) v₀ 0 x =
        fourierLayerPreAct (reluWitnessLayer du 1) v₀ 0 x := by
      rw [fourierLayer_apply, ← fourierLayerPreAct_apply, relu_of_nonneg (hpre 0 x).le]
    change (∑ c : Fin 2, (reluWitnessReadout 1).weight1 0 c *
        fourierLayer relu (reluWitnessLayer du 1) v₀ c x) + (reluWitnessReadout 1).bias1 0 ≠ 0
    rw [Fin.sum_univ_two]
    simp only [reluWitnessReadout, Matrix.of_apply, Fin.val_zero, Fin.val_one, ↓reduceIte,
      and_self, one_mul, Nat.one_ne_zero, and_false, zero_mul, add_zero, hlay]
    exact (hpre 0 x).ne'
  · change (∑ c : Fin 2, (reluWitnessReadout 1).weight1 1 c *
        fourierLayer relu (reluWitnessLayer du 1) v₀ c x) + (reluWitnessReadout 1).bias1 1 ≠ 0
    simp [reluWitnessReadout]

private lemma reluWitness_one_formula {du : ℕ} (v₀ : Fin 1 → Fin du → ℝ) (x : Fin du) :
    channelTwoLayerMLP relu (reluWitnessReadout 1)
        (fourierLayerStack relu (reluWitnessLayers du 1) v₀) x =
      (v₀ 0 x / 2) / Real.sqrt ((v₀ 0 x / 2) ^ 2 + 1) + 2 := by
  have hpre_pos : 0 < fourierLayerPreAct (reluWitnessLayer du 1) v₀ 0 x := by
    rw [fourierLayerPreAct_apply]; exact channelLayerNorm_normShift_two_pos _ 0 x
  have hlay0 : fourierLayer relu (reluWitnessLayer du 1) v₀ 0 x =
      fourierLayerPreAct (reluWitnessLayer du 1) v₀ 0 x := by
    rw [fourierLayer_apply, ← fourierLayerPreAct_apply, relu_of_nonneg hpre_pos.le]
  let w := specConvLayer (reluWitnessLayer du 1).specWeight v₀ +
    oneByOneConv (reluWitnessLayer du 1).convWeight (reluWitnessLayer du 1).convBias v₀
  have hw0 : w 0 x = v₀ 0 x := by simp [w, reluWitnessLayer, Matrix.mulVec, dotProduct]
  have hw1 : w 1 x = 0 := by simp [w, reluWitnessLayer, Matrix.mulVec, dotProduct]
  have hmean : channelMean w x = v₀ 0 x / 2 := by
    rw [channelMean_apply, Fin.sum_univ_two, hw0, hw1]; ring
  have hvar : channelVar w x = (v₀ 0 x / 2) ^ 2 := by
    rw [channelVar_apply, Fin.sum_univ_two, hmean, hw0, hw1]; ring
  have hpre_eq : fourierLayerPreAct (reluWitnessLayer du 1) v₀ 0 x =
      (v₀ 0 x / 2) / Real.sqrt ((v₀ 0 x / 2) ^ 2 + 1) + 2 := by
    rw [fourierLayerPreAct_apply, channelLayerNorm_apply, hmean, hvar, show
      (specConvLayer (reluWitnessLayer du 1).specWeight v₀ + oneByOneConv
        (reluWitnessLayer du 1).convWeight (reluWitnessLayer du 1).convBias v₀) 0 x =
      v₀ 0 x from hw0]; simp [reluWitnessLayer]; ring
  have hmlp : channelTwoLayerMLP relu (reluWitnessReadout 1)
      (fourierLayerStack relu (reluWitnessLayers du 1) v₀) x =
      relu (fourierLayer relu (reluWitnessLayer du 1) v₀ 0 x) := by
    erw [channelTwoLayerMLP_apply, fourierLayerStack_succ, fourierLayerStack_zero]
    simp only [reluWitnessReadout, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Fin.val_zero, Fin.val_one, ↓reduceIte, and_self, one_mul, Nat.one_ne_zero, and_false,
      zero_mul, add_zero]
    rfl
  rw [hmlp, hlay0, relu_of_nonneg hpre_pos.le, hpre_eq]

/-- **Intended-Domain ReLU Non-Vacuity Witness for Pointwise Differentiable ROAD-EnKF**:
exhibits an explicit parameterized reduced-order SSM (`dz = 1`, `du = 2`, `dy = 2`, `N = 2`,
`T = 2`, `σ = 2`) with Appendix A `fourierDynamicsNet relu` and Table 2 `fourierNeuralDecoder relu`,
conjugate-symmetric weights, positive variance floors, positive-definite `S` and `R`,
non-constant `(M 1).D`, `DifferentiableAt ℝ` EnKF log-likelihoods at `θ₀ = 1`, and strict objective
variation between `θ = 0` and `θ = 1`. -/
theorem exists_differentiableAt_roadEnkf_relu_witness :
    ∃ (dynParams : ℝ → FourierDynamicsNetParams 1 1 (fun _ ↦ 2) 2)
      (decParams : ℝ → FourierNeuralDecoderParams 1 2 2 1 (fun _ ↦ 2) 2)
      (M : ℝ → ReducedOrderSSM (Fin 1) (Fin 2) (Fin 2))
      (y : ℕ → EuclideanSpace ℝ (Fin 2)) (z₀ : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 1))
      (ζ : ℝ → ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1))
      (η : ℝ → ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2)),
      (∀ θ, (M θ).G = fourierDynamicsNet relu (dynParams θ)) ∧
      (∀ θ, (M θ).D = fourierNeuralDecoder relu (decParams θ)) ∧
      (∀ l : Fin 1, IsWeightConjugateSymmetric ((dynParams 1).layers l).specWeight) ∧
      (∀ l : Fin 1, IsWeightConjugateSymmetric ((decParams 1).layers l).specWeight) ∧
      (∀ l : Fin 1, 0 < ((dynParams 1).layers l).normEps) ∧
      (∀ l : Fin 1, 0 < ((decParams 1).layers l).normEps) ∧
      (∀ θ, (M θ).S.PosDef) ∧ (∀ θ t, ((M θ).R t).PosDef) ∧
      (M 1).D (WithLp.toLp 2 ![1]) ≠ (M 1).D 0 ∧
      DifferentiableAt ℝ
        (fun θ : ℝ ↦ enkfLogLikelihood (M θ) y (z₀ θ) (ζ θ) (η θ) 2) 1 ∧
      DifferentiableAt ℝ (fun θ : ℝ ↦
        enkfLogLikelihood (augmentedReducedOrderSSM (M θ) 2)
          (fun t ↦ (augmentedObsVec (y t) : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)))
          (z₀ θ) (ζ θ)
          (fun t n ↦ (augmentedObsVec (η θ t n) : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1))) 2) 1 ∧
      enkfLogLikelihood (M 1) y (z₀ 1) (ζ 1) (η 1) 2 ≠
        enkfLogLikelihood (M 0) y (z₀ 0) (ζ 0) (η 0) 2 ∧
      enkfLogLikelihood (augmentedReducedOrderSSM (M 1) 2)
          (fun t ↦ (augmentedObsVec (y t) : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1))) (z₀ 1) (ζ 1)
          (fun t n ↦ (augmentedObsVec (η 1 t n) : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1))) 2 ≠
        enkfLogLikelihood (augmentedReducedOrderSSM (M 0) 2)
          (fun t ↦ (augmentedObsVec (y t) : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1))) (z₀ 0) (ζ 0)
          (fun t n ↦ (augmentedObsVec (η 0 t n) : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1))) 2 := by
  let dynParams : ℝ → FourierDynamicsNetParams 1 1 (fun _ ↦ 2) 2 := fun θ ↦
    { layers := reluWitnessLayers 1 θ, readout := reluWitnessReadout θ }
  let decParams : ℝ → FourierNeuralDecoderParams 1 2 2 1 (fun _ ↦ 2) 2 := fun θ ↦
    { liftWeight := Matrix.of fun m _ ↦ if m.val = 0 then (2 * θ : ℂ) else 0
      liftBias := 0, layers := reluWitnessLayers 2 θ, readout := reluWitnessReadout θ }
  let M : ℝ → ReducedOrderSSM (Fin 1) (Fin 2) (Fin 2) := fun θ ↦
    { G := fourierDynamicsNet relu (dynParams θ), S := 1
      D := fourierNeuralDecoder relu (decParams θ), H := fun _ ↦ 1, R := fun _ ↦ 1
      initLaw := multivariateGaussian 0 1 }
  let y : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, -1]
  let z₀ : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ n ↦
    WithLp.toLp 2 ![if n = 0 then (1 : ℝ) else -1]
  let ζ : ℝ → ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun θ _ n ↦
    WithLp.toLp 2 ![θ * (if n = 0 then (1 : ℝ) else 0)]
  let η : ℝ → ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ _ _ ↦ 0
  have hG_at : ∀ z, DifferentiableAt ℝ
      (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ (M p.1).G p.2) (1, z) := fun z ↦
    differentiableAt_fourierDynamicsNet_param
      (reluWitnessLayers_diffAt 1 Prod.fst (1, z) differentiableAt_fst)
      (reluWitnessReadout_diffAt Prod.fst (1, z) differentiableAt_fst)
      (fun l ↦ by fin_cases l; exact zero_lt_one) differentiableAt_snd
      (reluWitness_act_diff _).1 (reluWitness_act_diff _).2
  have hD_at : ∀ z, DifferentiableAt ℝ
      (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ (M p.1).D p.2) (1, z) := fun z ↦
    differentiableAt_fourierNeuralDecoder_param
      (fun m _ ↦ by
        by_cases hm : m.val = 0
        · simp only [decParams, Matrix.of_apply, hm, ↓reduceIte]
          exact ((Complex.ofRealCLM.differentiable _).comp (1, z)
            differentiableAt_fst).const_mul (2 : ℂ)
        · simp only [decParams, Matrix.of_apply, hm, ↓reduceIte]; exact differentiableAt_const _)
      (fun _ ↦ differentiableAt_const _)
      (reluWitnessLayers_diffAt 2 Prod.fst (1, z) differentiableAt_fst)
      (reluWitnessReadout_diffAt Prod.fst (1, z) differentiableAt_fst)
      (fun l ↦ by fin_cases l; exact zero_lt_one) differentiableAt_snd
      (reluWitness_act_diff _).1 (reluWitness_act_diff _).2
  have hObs_at : ∀ t z, DifferentiableAt ℝ
      (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ (M p.1).combinedObsOp t p.2) (1, z) := fun t z ↦ by
    simp_rw [combinedObsOp_eq_D_of_one (M _) rfl]; exact hD_at z
  have hζ : ∀ s ∈ Finset.Icc 1 2, ∀ n, DifferentiableAt ℝ (fun θ : ℝ ↦ ζ θ s n) 1 :=
    fun _ _ n ↦ differentiableAt_euclideanSpace_of_coord fun i ↦ by
      fin_cases i; exact (differentiableAt_id (𝕜 := ℝ)).mul_const (if n = 0 then (1 : ℝ) else 0)
  have hR_aug : ∀ s ∈ Finset.Icc 1 2, ∀ i j,
      DifferentiableAt ℝ (fun θ ↦ (augmentedReducedOrderSSM (M θ) 2).R s i j) 1 :=
    fun _ _ i j ↦ differentiableAt_const (augmentedObsCov (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 i j)
  have hR_aug_pos : ∀ s ∈ Finset.Icc 1 2, ((augmentedReducedOrderSSM (M 1) 2).R s).PosDef :=
    fun _ _ ↦ posDef_augmentedReducedOrderSSM_R Matrix.PosDef.one (by norm_num)
  have hlat_eq : ∀ θ z x,
      latentToInitialChannel 2 (decParams θ).liftWeight (decParams θ).liftBias z 0 x =
        θ * z.ofLp 0 := fun θ z x ↦ by
    have hhalf0 : (truncateOrZeroPad 2 (complexLinearLift (decParams θ).liftWeight
        (decParams θ).liftBias z)) ⟨0, by decide⟩ = (((2 * (θ * z.ofLp 0) : ℝ) : ℂ)) := by
      simp [truncateOrZeroPad_apply, complexLinearLift_apply, decParams]; ring
    have hhalf1 : (truncateOrZeroPad 2 (complexLinearLift (decParams θ).liftWeight
        (decParams θ).liftBias z)) ⟨1, by decide⟩ = 0 := by
      simp [truncateOrZeroPad_apply, complexLinearLift_apply, decParams]
    rw [latentToInitialChannel_apply, hermitianSpectrumFromLatent_def, spatialIDFT_apply,
      Fin.sum_univ_two, extendHalfSpectrum1D_apply, extendHalfSpectrum1D_apply]
    simp only [Fin.val_zero, Fin.val_one, show (0 : ℕ) ≤ 2 / 2 by decide, ↓reduceDIte,
      show (1 : ℕ) ≤ 2 / 2 by decide, realProjectSelfConjModes_apply, hhalf0, hhalf1,
      Complex.zero_re, Complex.ofReal_zero, zero_mul, Nat.cast_zero, mul_zero, zero_div,
      Complex.exp_zero, mul_one, Nat.cast_ofNat, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    norm_num; ring
  have hG1_formula : ∀ z : EuclideanSpace ℝ (Fin 1), ((M 1).G z).ofLp 0 =
      (z.ofLp 0 / 2) / Real.sqrt ((z.ofLp 0 / 2) ^ 2 + 1) + 2 := fun z ↦ by
    have hv := reluWitness_one_formula (stateToInitialChannel z) 0
    rw [stateToInitialChannel_apply] at hv
    change ((M 1).G z).ofLp 0 = _; dsimp only [M]; rw [fourierDynamicsNet_def]; exact hv
  have hD1_formula : ∀ z (x : Fin 2), ((M 1).D z).ofLp x =
      (z.ofLp 0 / 2) / Real.sqrt ((z.ofLp 0 / 2) ^ 2 + 1) + 2 := fun z x ↦ by
    have hv := reluWitness_one_formula
      (latentToInitialChannel 2 (decParams 1).liftWeight (decParams 1).liftBias z) x
    rw [hlat_eq 1 z x, one_mul] at hv
    change ((M 1).D z).ofLp x = _; dsimp only [M]; rw [fourierNeuralDecoder_def]; exact hv
  have hzf1_diff :
      (enkfForecastParticles (M 1) y (z₀ 1) (ζ 1) (η 1) 1 1).ofLp 0 <
        (enkfForecastParticles (M 1) y (z₀ 1) (ζ 1) (η 1) 1 0).ofLp 0 ∧
      0 < (enkfForecastParticles (M 1) y (z₀ 1) (ζ 1) (η 1) 1 0).ofLp 0 := by
    have h0 : (enkfForecastParticles (M 1) y (z₀ 1) (ζ 1) (η 1) 1 0).ofLp 0 =
        ((M 1).G (WithLp.toLp 2 ![1])).ofLp 0 + 1 := by simp [enkfParticles_zero, z₀, ζ]
    have h1 : (enkfForecastParticles (M 1) y (z₀ 1) (ζ 1) (η 1) 1 1).ofLp 0 =
        ((M 1).G (WithLp.toLp 2 ![-1])).ofLp 0 := by simp [enkfParticles_zero, z₀, ζ]
    rw [h0, h1, hG1_formula _, hG1_formula _]
    have ha : 0 < ((1 : ℝ) / 2) / Real.sqrt (((1 : ℝ) / 2) ^ 2 + 1) := by positivity
    have hb : (((-1 : ℝ) / 2) / Real.sqrt (((-1 : ℝ) / 2) ^ 2 + 1)) < 0 :=
      div_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.mpr (by positivity))
    simp only [Matrix.cons_val_zero]; constructor <;> linarith
  have hne := witness_both_logLikelihood_two_ne (M 1) (M 0) y (z₀ 1) (ζ 1) (ζ 0) (η 1) (η 0)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun z ↦ by rw [hD1_formula z 0, hD1_formula z 1])
    (by rw [hD1_formula _ 0, hD1_formula _ 0]
        have hdiv_lt := div_sqrt_sq_add_one_lt (half_pos hzf1_diff.2)
          (div_lt_div_of_pos_right hzf1_diff.1 (by norm_num))
        exact ne_of_gt (by linarith [hdiv_lt]))
    hzf1_diff.1.ne'
    (fun _ ↦ by
      ext x; fin_cases x; change (M 0).G _ 0 = 0; dsimp only [M]
      rw [fourierDynamicsNet_def, channelTwoLayerMLP_apply]; simp [dynParams, reluWitnessReadout])
    (fun _ ↦ by
      ext x; change (M 0).D _ x = 0; dsimp only [M]
      rw [fourierNeuralDecoder_def, channelTwoLayerMLP_apply]; simp [decParams, reluWitnessReadout])
    (fun _ _ ↦ by ext i; fin_cases i; simp [ζ])
  refine ⟨dynParams, decParams, M, y, z₀, ζ, η, fun _ ↦ rfl, fun _ ↦ rfl,
    fun l ↦ by
      fin_cases l; change IsWeightConjugateSymmetric (reluWitnessLayer 1 1).specWeight
      rw [isWeightConjugateSymmetric_def]; intro _ _ _; simp [reluWitnessLayer],
    fun l ↦ by
      fin_cases l; change IsWeightConjugateSymmetric (reluWitnessLayer 2 1).specWeight
      rw [isWeightConjugateSymmetric_def]; intro _ _ _; simp [reluWitnessLayer],
    fun l ↦ by fin_cases l; exact zero_lt_one, fun l ↦ by fin_cases l; exact zero_lt_one,
    fun _ ↦ Matrix.PosDef.one, fun _ _ ↦ Matrix.PosDef.one, fun h ↦ by
      have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
      rw [hD1_formula (WithLp.toLp 2 ![1]) 0, hD1_formula 0 0] at hc
      simp only [Matrix.cons_val_zero, PiLp.zero_apply, zero_div, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_add, Real.sqrt_one, div_one] at hc
      have hpos : 0 < ((1 : ℝ) / 2) / Real.sqrt (((1 : ℝ) / 2) ^ 2 + 1) := by positivity
      linarith,
    differentiableAt_enkfLogLikelihood (by decide) M y z₀ ζ η 2
      (fun _ _ _ ↦ hG_at _) (fun s _ _ ↦ hObs_at s _) (fun _ ↦ differentiableAt_const _) hζ
      (fun _ _ _ ↦ differentiableAt_const _) (fun _ _ _ _ ↦ differentiableAt_const _)
      fun _ _ ↦ Matrix.PosDef.one,
    differentiableAt_enkfLogLikelihood (by decide) (fun θ ↦ augmentedReducedOrderSSM (M θ) 2)
      (fun t ↦ (augmentedObsVec (y t) : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1))) z₀ ζ
      (fun t n m ↦ (augmentedObsVec (η t n m) : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1))) 2
      (fun _ _ _ ↦ hG_at _) (fun s _ _ ↦ differentiableAt_augmentedObsOp M 2 s (hObs_at s _))
      (fun _ ↦ differentiableAt_const _) hζ
      (fun _ _ _ ↦ differentiableAt_const (augmentedObsVec (0 : EuclideanSpace ℝ (Fin 2))))
      hR_aug hR_aug_pos,
    hne.1, hne.2⟩
end RoadEnkfAlgorithm
end Papers.arxiv_2301_11961
