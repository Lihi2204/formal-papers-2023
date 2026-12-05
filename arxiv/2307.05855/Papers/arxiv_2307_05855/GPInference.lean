module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
André L. Marchildon and David W. Zingg, "A Solution to the Ill-Conditioning of Gradient-Enhanced
Covariance Matrices for Gaussian Processes", arXiv:2307.05855 (v1),
https://arxiv.org/abs/2307.05855v1. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2307_05855.KernelPositivity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Gradient-Enhanced GP Evaluation, Marginal Likelihood MLE, Baseline & Rescaling Methods

This module formalizes the gradient-enhanced Gaussian process posterior mean and variance, proves
exact zero-nugget function and gradient interpolation at all training points together with
nonnegativity of the regularized posterior variance, establishes the covariance-form and
reduced-form marginal likelihood expressions and the global optimality of the closed-form
hyperparameter estimators for `β` and `σ_K²`, defines the 1D test function and upper-confidence
acquisition function, and formalizes baseline hyperparameter feasibility and the isotropic
rescaling method formulas.

## Main declarations

- `Papers.arxiv_2307_05855.gradOneVec`, `Papers.arxiv_2307_05855.gradKernelVec`,
  `Papers.arxiv_2307_05855.gradEvalVec`, `Papers.arxiv_2307_05855.gpMean`,
  `Papers.arxiv_2307_05855.gpVariance`, `Papers.arxiv_2307_05855.gpMean_eval_at_sample`,
  `Papers.arxiv_2307_05855.gpMean_hasDerivAt_at_sample`,
  `Papers.arxiv_2307_05855.gpVariance_eval_at_sample`,
  `Papers.arxiv_2307_05855.gpVariance_nonneg`.
- `Papers.arxiv_2307_05855.gpMarginalLikelihoodCov`,
  `Papers.arxiv_2307_05855.gpMarginalLikelihood`,
  `Papers.arxiv_2307_05855.gpMarginalLikelihoodCov_eq`, `Papers.arxiv_2307_05855.gpOptBeta`,
  `Papers.arxiv_2307_05855.gpOptSigmaKSq`, `Papers.arxiv_2307_05855.gpProfileLogLikelihood`,
  `Papers.arxiv_2307_05855.gpOptBeta_minimizes_quadratic`,
  `Papers.arxiv_2307_05855.log_gpMarginalLikelihood_at_opt_eq`,
  `Papers.arxiv_2307_05855.log_gpMarginalLikelihood_le_at_opt`,
  `Papers.arxiv_2307_05855.surrogateTestFunc1D`, `Papers.arxiv_2307_05855.gpUpperConfidence`,
  `Papers.arxiv_2307_05855.gpUpperConfidence_zero_omega`.
- `Papers.arxiv_2307_05855.l2_opNorm_gradKernelMatrix_le_of_abs_le_one`,
  `Papers.arxiv_2307_05855.baseline_feasible_of_small_gamma`,
  `Papers.arxiv_2307_05855.exists_pos_gamma_baseline_feasible`,
  `Papers.arxiv_2307_05855.rescaleMinDist`, `Papers.arxiv_2307_05855.rescaleMinDist_pos`,
  `Papers.arxiv_2307_05855.rescaleNugget`, `Papers.arxiv_2307_05855.euclidDist`,
  `Papers.arxiv_2307_05855.euclidDist_smul`,
  `Papers.arxiv_2307_05855.hasDerivAt_rescaled_input`.

## Source correspondence

- `Sections/paper_core.tex` (`arXiv:2307.05855v1`):
  - `Eq_surr_mu` (l. 131–132), `Eq_surr_sig` (l. 133–134), `Eq_def_kvecgrad_fgrad` (l. 141–155).
  - Marginal likelihood displays (l. 164–166), `Eq_hp_mu` (l. 175–176), `Eq_hp_sigK` (l. 177–178),
    `Eq_ln_lkd_final` (l. 184–185), `Eq_obj_surr_1d` (l. 214).
  - Zero-nugget exact function and gradient interpolation (Sec. 4.1, l. 311).
  - `Eq_optz_lkd` and baseline feasibility (Sec. 4.1, l. 345–350).
  - Rescaling method `v_{min,set}` (l. 360–361), isotropic rescaling (l. 369–375), and rescaling
    nugget (l. 378–379).
  - Upper-confidence acquisition function (Sec. 6.3, l. 645).

## Formalization Notes

None.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace Papers.arxiv_2307_05855

/-! ### GP Surrogate Mean, Variance, Interpolation, and Nonnegativity -/

section GpSurrogate

/-- The modified constant-mean indicator vector `1̂ = [1_{n_x}, 0_{n_x d}]ᵀ` (`Eq_surr_mu`). -/
def gradOneVec (n_x d : ℕ) : GradIdx n_x d → ℝ
  | Sum.inl _ => 1
  | Sum.inr _ => 0

/-- Definitional expansion of `gradOneVec`. -/
theorem gradOneVec_def (n_x d : ℕ) :
    gradOneVec n_x d = fun u ↦ match u with | Sum.inl _ => 1 | Sum.inr _ => 0 := by rfl

@[simp, grind =] theorem gradOneVec_inl (n_x d : ℕ) (a : Fin n_x) :
    gradOneVec n_x d (Sum.inl a) = 1 := by rfl

@[simp, grind =] theorem gradOneVec_inr (n_x d : ℕ) (p : Fin d × Fin n_x) :
    gradOneVec n_x d (Sum.inr p) = 0 := by rfl

/-- The gradient-augmented kernel vector `k_∇(x; X)` (`Eq_def_kvecgrad_fgrad`). -/
noncomputable def gradKernelVec {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ)
    (x : Fin d → ℝ) : GradIdx n_x d → ℝ
  | Sum.inl a => gaussianKernel γ (X a) x
  | Sum.inr (j, a) => gaussianKernelDerivLeft γ (X a) x j

/-- Definitional expansion of `gradKernelVec`. -/
theorem gradKernelVec_def {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ) (x : Fin d → ℝ) :
    gradKernelVec X γ x = fun u ↦ match u with
      | Sum.inl a => gaussianKernel γ (X a) x
      | Sum.inr (j, a) => gaussianKernelDerivLeft γ (X a) x j := by rfl

@[simp, grind =] theorem gradKernelVec_inl {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ)
    (x : Fin d → ℝ) (a : Fin n_x) :
    gradKernelVec X γ x (Sum.inl a) = gaussianKernel γ (X a) x := by rfl

@[simp, grind =] theorem gradKernelVec_inr {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ)
    (x : Fin d → ℝ) (j : Fin d) (a : Fin n_x) :
    gradKernelVec X γ x (Sum.inr (j, a)) = gaussianKernelDerivLeft γ (X a) x j := by rfl

/-- The gradient-augmented observation vector `f_∇(X)` assembling function values `f(X_a)` and
partial derivatives `∂f/∂x_j(X_a)` across all sample points (`Eq_def_kvecgrad_fgrad`). -/
def gradEvalVec {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (f : (Fin d → ℝ) → ℝ)
    (df : (Fin d → ℝ) → Fin d → ℝ) : GradIdx n_x d → ℝ
  | Sum.inl a => f (X a)
  | Sum.inr (j, a) => df (X a) j

/-- Definitional expansion of `gradEvalVec`. -/
theorem gradEvalVec_def {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (f : (Fin d → ℝ) → ℝ)
    (df : (Fin d → ℝ) → Fin d → ℝ) :
    gradEvalVec X f df = fun u ↦ match u with
      | Sum.inl a => f (X a)
      | Sum.inr (j, a) => df (X a) j := by rfl

@[simp, grind =] theorem gradEvalVec_inl {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ)
    (f : (Fin d → ℝ) → ℝ) (df : (Fin d → ℝ) → Fin d → ℝ) (a : Fin n_x) :
    gradEvalVec X f df (Sum.inl a) = f (X a) := by rfl

@[simp, grind =] theorem gradEvalVec_inr {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ)
    (f : (Fin d → ℝ) → ℝ) (df : (Fin d → ℝ) → Fin d → ℝ) (j : Fin d) (a : Fin n_x) :
    gradEvalVec X f df (Sum.inr (j, a)) = df (X a) j := by rfl

/-- Posterior mean `μ_f(x) = β + k_∇(x)ᵀ (K_∇ + η I)⁻¹ (f_∇ - β 1̂)` (`Eq_surr_mu`). -/
noncomputable def gpMean {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ) (η β : ℝ)
    (f_grad : GradIdx n_x d → ℝ) (x : Fin d → ℝ) : ℝ :=
  β + dotProduct (gradKernelVec X γ x)
    ((gradKernelMatrix X γ + η • (1 : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ))⁻¹ *ᵥ
      (f_grad - β • gradOneVec n_x d))

/-- Definitional expansion of `gpMean`. -/
theorem gpMean_def {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ) (η β : ℝ)
    (f_grad : GradIdx n_x d → ℝ) (x : Fin d → ℝ) :
    gpMean X γ η β f_grad x =
      β + dotProduct (gradKernelVec X γ x)
        ((gradKernelMatrix X γ + η • (1 : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ))⁻¹ *ᵥ
          (f_grad - β • gradOneVec n_x d)) := by rfl

/-- Posterior variance `σ_f²(x) = σ_K² (k(x, x) - k_∇(x)ᵀ (K_∇ + η I)⁻¹ k_∇(x))`
(`Eq_surr_sig`). -/
noncomputable def gpVariance {n_x d : ℕ} (σ_K : ℝ) (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ)
    (η : ℝ) (x : Fin d → ℝ) : ℝ :=
  σ_K ^ 2 * (gaussianKernel γ x x -
    dotProduct (gradKernelVec X γ x)
      ((gradKernelMatrix X γ + η • (1 : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ))⁻¹ *ᵥ
        gradKernelVec X γ x))

/-- Definitional expansion of `gpVariance`. -/
theorem gpVariance_def {n_x d : ℕ} (σ_K : ℝ) (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ)
    (η : ℝ) (x : Fin d → ℝ) :
    gpVariance σ_K X γ η x =
      σ_K ^ 2 * (gaussianKernel γ x x -
        dotProduct (gradKernelVec X γ x)
          ((gradKernelMatrix X γ + η • (1 : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ))⁻¹ *ᵥ
            gradKernelVec X γ x)) := by rfl

private lemma posDef_add_smul_one {n_x d : ℕ}
    {M : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ} (hM : M.PosSemidef) {η : ℝ} (hη : 0 < η) :
    (M + η • (1 : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ)).PosDef := by
  refine Matrix.PosDef.posSemidef_add hM (Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_)
  · ext i j; simp [Matrix.one_apply, eq_comm]
  · intro x hx
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have hxx : 0 < dotProduct x x :=
      Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
        ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using mul_pos hη hxx

private lemma col_dotProduct_inv_mulVec {n_x d : ℕ} {X : Fin n_x → Fin d → ℝ} {γ : Fin d → ℝ}
    (hK : (gradKernelMatrix X γ).PosDef) (w : GradIdx n_x d) (v : GradIdx n_x d → ℝ) :
    dotProduct (fun u ↦ gradKernelMatrix X γ u w) ((gradKernelMatrix X γ)⁻¹ *ᵥ v) = v w := by
  have hrow : (fun u ↦ gradKernelMatrix X γ u w) = (gradKernelMatrix X γ).row w := by
    ext u
    exact (isSymm_gradKernelMatrix X γ).apply w u
  have hdet : IsUnit (gradKernelMatrix X γ).det := isUnit_iff_ne_zero.mpr hK.det_pos.ne'
  rw [hrow, ← Matrix.mulVec_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mulVec]

private lemma gradKernelVec_eq_col_inl {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ)
    (a : Fin n_x) :
    gradKernelVec X γ (X a) = fun u ↦ gradKernelMatrix X γ u (Sum.inl a) := by
  ext u
  rcases u with b | ⟨i, b⟩ <;> simp

/-- **Exact zero-nugget function interpolation**: when `gradKernelMatrix X γ` is positive definite
and `η = 0`, the GP posterior mean reproduces the exact observed value at every sample point `X a`
independently of the prior mean parameter `β`. -/
theorem gpMean_eval_at_sample {n_x d : ℕ} {X : Fin n_x → Fin d → ℝ} {γ : Fin d → ℝ}
    (hK : (gradKernelMatrix X γ).PosDef) (β : ℝ) (f_grad : GradIdx n_x d → ℝ) (a : Fin n_x) :
    gpMean X γ 0 β f_grad (X a) = f_grad (Sum.inl a) := by
  rw [gpMean_def, zero_smul, add_zero, gradKernelVec_eq_col_inl,
    col_dotProduct_inv_mulVec hK (Sum.inl a)]
  simp

/-- **Exact zero-nugget gradient interpolation**: when `gradKernelMatrix X γ` is positive definite
and `η = 0`, the `i`-th partial derivative of the GP posterior mean at every sample point `X a`
reproduces the exact observed partial derivative `f_grad (Sum.inr (i, a))`. -/
theorem gpMean_hasDerivAt_at_sample {n_x d : ℕ} {X : Fin n_x → Fin d → ℝ} {γ : Fin d → ℝ}
    (hK : (gradKernelMatrix X γ).PosDef) (β : ℝ) (f_grad : GradIdx n_x d → ℝ)
    (a : Fin n_x) (i : Fin d) :
    HasDerivAt (fun t ↦ gpMean X γ 0 β f_grad (Function.update (X a) i t))
      (f_grad (Sum.inr (i, a))) (X a i) := by
  set c := (gradKernelMatrix X γ)⁻¹ *ᵥ (f_grad - β • gradOneVec n_x d)
  have hterm : ∀ u : GradIdx n_x d,
      HasDerivAt (fun t ↦ gradKernelVec X γ (Function.update (X a) i t) u * c u)
        (gradKernelMatrix X γ u (Sum.inr (i, a)) * c u) (X a i) := by
    rintro (b | ⟨j, b⟩)
    · simpa [gradKernelVec_inl, gradKernelMatrix_inl_inr] using
        (gaussianKernel_hasDerivAt_right γ (X b) (X a) i).mul_const (c (Sum.inl b))
    · simpa [gradKernelVec_inr, gradKernelMatrix_inr_inr] using
        (gaussianKernelDerivLeft_hasDerivAt_right γ (X b) (X a) j i).mul_const
          (c (Sum.inr (j, b)))
  have hsum := (hasDerivAt_const (X a i) β).add
    (HasDerivAt.sum fun u (_ : u ∈ Finset.univ) ↦ hterm u)
  have hderiv : 0 + ∑ u : GradIdx n_x d, gradKernelMatrix X γ u (Sum.inr (i, a)) * c u =
      f_grad (Sum.inr (i, a)) := by
    rw [zero_add]
    change dotProduct (fun u ↦ gradKernelMatrix X γ u (Sum.inr (i, a))) c =
      f_grad (Sum.inr (i, a))
    rw [col_dotProduct_inv_mulVec hK (Sum.inr (i, a))]
    simp
  rw [hderiv] at hsum
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  simp [gpMean_def, dotProduct, c]

/-- **Zero-nugget posterior variance at sample points**: when `gradKernelMatrix X γ` is positive
definite and `η = 0`, the posterior variance vanishes at every sample point `X a`. -/
theorem gpVariance_eval_at_sample {n_x d : ℕ} (σ_K : ℝ) {X : Fin n_x → Fin d → ℝ} {γ : Fin d → ℝ}
    (hK : (gradKernelMatrix X γ).PosDef) (a : Fin n_x) :
    gpVariance σ_K X γ 0 (X a) = 0 := by
  rw [gpVariance_def, zero_smul, add_zero, gradKernelVec_eq_col_inl,
    col_dotProduct_inv_mulVec hK (Sum.inl a)]
  simp

/-- **Nonnegativity of the regularized GP posterior variance**: for every `η > 0`, sample matrix
`X`, hyperparameters `γ`, amplitude `σ_K`, and query point `x`, `0 ≤ gpVariance σ_K X γ η x`. -/
theorem gpVariance_nonneg {n_x d : ℕ} (σ_K : ℝ) (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ)
    {η : ℝ} (hη : 0 < η) (x : Fin d → ℝ) :
    0 ≤ gpVariance σ_K X γ η x := by
  rw [gpVariance_def, gaussianKernel_self]
  refine mul_nonneg (sq_nonneg σ_K) (sub_nonneg.mpr ?_)
  set A := gradKernelMatrix X γ + η • (1 : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ)
  set k := gradKernelVec X γ x
  set u := A⁻¹ *ᵥ k
  have hA : A.PosDef := posDef_add_smul_one (posSemidef_gradKernelMatrix X γ) hη
  have hdet : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hKu : gradKernelMatrix X γ *ᵥ u = k - η • u := by
    have hAu : A *ᵥ u = k := by
      dsimp only [u]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    exact eq_sub_of_add_eq (by simpa [A, Matrix.add_mulVec, Matrix.smul_mulVec] using hAu)
  let X' : Fin (n_x + 1) → Fin d → ℝ := Fin.snoc X x
  let emb : Option (GradIdx n_x d) → GradIdx (n_x + 1) d
    | none => Sum.inl (Fin.last n_x)
    | some (Sum.inl a) => Sum.inl a.castSucc
    | some (Sum.inr (j, a)) => Sum.inr (j, a.castSucc)
  let M := (gradKernelMatrix X' γ).submatrix emb emb
  have hM : M.PosSemidef := (posSemidef_gradKernelMatrix X' γ).submatrix emb
  let z : Option (GradIdx n_x d) → ℝ := fun o ↦ Option.elim o 1 (fun p ↦ -u p)
  have hquad_nn : 0 ≤ dotProduct z (M *ᵥ z) := hM.dotProduct_mulVec_nonneg z
  have hM_nn : M none none = 1 := by simp [M, emb, X']
  have hM_sn : ∀ p : GradIdx n_x d, M (some p) none = k p := by
    rintro (a | ⟨j, a⟩) <;> simp [M, emb, X', k]
  have hM_ns : ∀ q : GradIdx n_x d, M none (some q) = k q := fun q ↦ by
    simpa [M] using ((isSymm_gradKernelMatrix X' γ).apply (emb (some q)) (emb none)).trans (hM_sn q)
  have hM_ss : ∀ p q : GradIdx n_x d, M (some p) (some q) = gradKernelMatrix X γ p q := by
    rintro (a | ⟨i, a⟩) (b | ⟨j, b⟩) <;> simp [M, emb, X']
  have hquad_eq : dotProduct z (M *ᵥ z) =
      1 - 2 * dotProduct k u + dotProduct u (gradKernelMatrix X γ *ᵥ u) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_option, z, Option.elim,
      hM_nn, hM_sn, hM_ns, hM_ss]
    have h1 : (∑ p : GradIdx n_x d, k p * -u p) = -(∑ p : GradIdx n_x d, k p * u p) := by
      simp only [mul_neg, Finset.sum_neg_distrib]
    have h2 : (∑ p : GradIdx n_x d, -u p *
          (k p * 1 + ∑ q : GradIdx n_x d, gradKernelMatrix X γ p q * -u q)) =
        -(∑ p : GradIdx n_x d, k p * u p) +
          ∑ p : GradIdx n_x d, u p * ∑ q : GradIdx n_x d, gradKernelMatrix X γ p q * u q := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [mul_neg, Finset.sum_neg_distrib]
      ring
    rw [h1, h2]
    ring
  rw [hquad_eq, hKu, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm u k] at hquad_nn
  have huu : 0 ≤ dotProduct u u := Finset.sum_nonneg fun p _ ↦ mul_self_nonneg (u p)
  linarith [mul_nonneg hη.le huu]

end GpSurrogate

/-! ### Marginal Likelihood, Closed-Form MLE, and Acquisition Function -/

section MarginalLikelihoodAndAcquisition

/-- Covariance-matrix form of the Gaussian process marginal likelihood using
`Σ_∇ = gradCovMatrix σ_K X γ η`. -/
noncomputable def gpMarginalLikelihoodCov {n_x d : ℕ} (σ_K : ℝ) (X : Fin n_x → Fin d → ℝ)
    (γ : Fin d → ℝ) (η β : ℝ) (f_grad : GradIdx n_x d → ℝ) : ℝ :=
  Real.exp (-(dotProduct (f_grad - β • gradOneVec n_x d)
      ((gradCovMatrix σ_K X γ η)⁻¹ *ᵥ (f_grad - β • gradOneVec n_x d))) / 2) /
    ((2 * Real.pi) ^ (((n_x : ℝ) * ((d : ℝ) + 1)) / 2) *
      Real.sqrt (gradCovMatrix σ_K X γ η).det)

/-- Definitional expansion of `gpMarginalLikelihoodCov`. -/
theorem gpMarginalLikelihoodCov_def {n_x d : ℕ} (σ_K : ℝ) (X : Fin n_x → Fin d → ℝ)
    (γ : Fin d → ℝ) (η β : ℝ) (f_grad : GradIdx n_x d → ℝ) :
    gpMarginalLikelihoodCov σ_K X γ η β f_grad =
      Real.exp (-(dotProduct (f_grad - β • gradOneVec n_x d)
          ((gradCovMatrix σ_K X γ η)⁻¹ *ᵥ (f_grad - β • gradOneVec n_x d))) / 2) /
        ((2 * Real.pi) ^ (((n_x : ℝ) * ((d : ℝ) + 1)) / 2) *
          Real.sqrt (gradCovMatrix σ_K X γ η).det) := by rfl

/-- Factored form of the Gaussian process marginal likelihood written in terms of `A = K_∇ + η I`
and variance parameter `σKSq = σ_K²`. -/
noncomputable def gpMarginalLikelihood {n_x d : ℕ} (A : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ)
    (β σKSq : ℝ) (f_grad : GradIdx n_x d → ℝ) : ℝ :=
  Real.exp (-(dotProduct (f_grad - β • gradOneVec n_x d)
      (A⁻¹ *ᵥ (f_grad - β • gradOneVec n_x d))) / (2 * σKSq)) /
    ((2 * Real.pi * σKSq) ^ (((n_x : ℝ) * ((d : ℝ) + 1)) / 2) * Real.sqrt A.det)

/-- Definitional expansion of `gpMarginalLikelihood`. -/
theorem gpMarginalLikelihood_def {n_x d : ℕ} (A : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ)
    (β σKSq : ℝ) (f_grad : GradIdx n_x d → ℝ) :
    gpMarginalLikelihood A β σKSq f_grad =
      Real.exp (-(dotProduct (f_grad - β • gradOneVec n_x d)
          (A⁻¹ *ᵥ (f_grad - β • gradOneVec n_x d))) / (2 * σKSq)) /
        ((2 * Real.pi * σKSq) ^ (((n_x : ℝ) * ((d : ℝ) + 1)) / 2) * Real.sqrt A.det) := by rfl

/-- Equivalence of the covariance-matrix and kernel-matrix marginal likelihood expressions when
`0 < σ_K` and `0 < η`. -/
theorem gpMarginalLikelihoodCov_eq {n_x d : ℕ} {σ_K : ℝ} (hσ : 0 < σ_K)
    (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ) {η : ℝ} (hη : 0 < η) (β : ℝ)
    (f_grad : GradIdx n_x d → ℝ) :
    gpMarginalLikelihoodCov σ_K X γ η β f_grad =
      gpMarginalLikelihood
        (gradKernelMatrix X γ + η • (1 : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ))
        β (σ_K ^ 2) f_grad := by
  set A := gradKernelMatrix X γ + η • (1 : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ)
  set r := f_grad - β • gradOneVec n_x d
  have hA : A.PosDef := posDef_add_smul_one (posSemidef_gradKernelMatrix X γ) hη
  have hdetA : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hσ2_pos : 0 < σ_K ^ 2 := sq_pos_of_pos hσ
  have hinv : (σ_K ^ 2 • A)⁻¹ = (σ_K ^ 2)⁻¹ • A⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hσ2_pos.ne', one_smul,
      Matrix.mul_nonsing_inv _ hdetA]
  have hcard : Fintype.card (GradIdx n_x d) = n_x * (d + 1) := by simp; ring
  have hexp : -(dotProduct r ((σ_K ^ 2 • A)⁻¹ *ᵥ r)) / 2 =
      -(dotProduct r (A⁻¹ *ᵥ r)) / (2 * σ_K ^ 2) := by
    rw [hinv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    field_simp [hσ2_pos.ne']
  have hdenom : (2 * Real.pi) ^ (((n_x : ℝ) * ((d : ℝ) + 1)) / 2) *
        Real.sqrt (σ_K ^ 2 • A).det =
      (2 * Real.pi * σ_K ^ 2) ^ (((n_x : ℝ) * ((d : ℝ) + 1)) / 2) * Real.sqrt A.det := by
    rw [Matrix.det_smul, hcard, Real.sqrt_mul (pow_nonneg hσ2_pos.le _)]
    have hsqrt_pow : Real.sqrt ((σ_K ^ 2) ^ (n_x * (d + 1))) =
        (σ_K ^ 2) ^ (((n_x : ℝ) * ((d : ℝ) + 1)) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hσ2_pos.le]
      congr 1; push_cast; ring
    rw [hsqrt_pow, ← mul_assoc, ← Real.mul_rpow (by positivity) hσ2_pos.le]
  rw [gpMarginalLikelihoodCov_def, gpMarginalLikelihood_def, gradCovMatrix_def]
  change Real.exp (-(dotProduct r ((σ_K ^ 2 • A)⁻¹ *ᵥ r)) / 2) /
      ((2 * Real.pi) ^ (((n_x : ℝ) * ((d : ℝ) + 1)) / 2) * Real.sqrt (σ_K ^ 2 • A).det) =
    Real.exp (-(dotProduct r (A⁻¹ *ᵥ r)) / (2 * σ_K ^ 2)) /
      ((2 * Real.pi * σ_K ^ 2) ^ (((n_x : ℝ) * ((d : ℝ) + 1)) / 2) * Real.sqrt A.det)
  rw [hexp, hdenom]

/-- Closed-form maximum-likelihood prior mean estimator `β* = (1̂ᵀ A⁻¹ f_∇) / (1̂ᵀ A⁻¹ 1̂)`
(`Eq_hp_mu`). -/
noncomputable def gpOptBeta {n_x d : ℕ} (A : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ)
    (f_grad : GradIdx n_x d → ℝ) : ℝ :=
  dotProduct (gradOneVec n_x d) (A⁻¹ *ᵥ f_grad) /
    dotProduct (gradOneVec n_x d) (A⁻¹ *ᵥ gradOneVec n_x d)

/-- Definitional expansion of `gpOptBeta`. -/
theorem gpOptBeta_def {n_x d : ℕ} (A : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ)
    (f_grad : GradIdx n_x d → ℝ) :
    gpOptBeta A f_grad =
      dotProduct (gradOneVec n_x d) (A⁻¹ *ᵥ f_grad) /
        dotProduct (gradOneVec n_x d) (A⁻¹ *ᵥ gradOneVec n_x d) := by rfl

/-- Closed-form maximum-likelihood variance estimator
`σ_K²* = (f_∇ - β 1̂)ᵀ A⁻¹ (f_∇ - β 1̂) / (n_x (d + 1))` (`Eq_hp_sigK`). -/
noncomputable def gpOptSigmaKSq {n_x d : ℕ} (A : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ)
    (f_grad : GradIdx n_x d → ℝ) (β : ℝ) : ℝ :=
  dotProduct (f_grad - β • gradOneVec n_x d) (A⁻¹ *ᵥ (f_grad - β • gradOneVec n_x d)) /
    ((n_x : ℝ) * ((d : ℝ) + 1))

/-- Definitional expansion of `gpOptSigmaKSq`. -/
theorem gpOptSigmaKSq_def {n_x d : ℕ} (A : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ)
    (f_grad : GradIdx n_x d → ℝ) (β : ℝ) :
    gpOptSigmaKSq A f_grad β =
      dotProduct (f_grad - β • gradOneVec n_x d) (A⁻¹ *ᵥ (f_grad - β • gradOneVec n_x d)) /
        ((n_x : ℝ) * ((d : ℝ) + 1)) := by rfl

/-- Reduced profile marginal log-likelihood `-(n_x (d + 1) ln(σ_K²) + ln(det A)) / 2`
(`Eq_ln_lkd_final`). -/
noncomputable def gpProfileLogLikelihood {n_x d : ℕ} (A : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ)
    (σKSq : ℝ) : ℝ :=
  -(((n_x : ℝ) * ((d : ℝ) + 1)) * Real.log σKSq + Real.log A.det) / 2

/-- Definitional expansion of `gpProfileLogLikelihood`. -/
theorem gpProfileLogLikelihood_def {n_x d : ℕ} (A : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ)
    (σKSq : ℝ) :
    gpProfileLogLikelihood A σKSq =
      -(((n_x : ℝ) * ((d : ℝ) + 1)) * Real.log σKSq + Real.log A.det) / 2 := by rfl

/-- **Global quadratic optimality of `gpOptBeta` (`Eq_hp_mu`)**: for any positive definite `A` and
`1 ≤ n_x`, `gpOptBeta A f_grad` minimizes `(f_∇ - β 1̂)ᵀ A⁻¹ (f_∇ - β 1̂)` over all `β ∈ ℝ`. -/
theorem gpOptBeta_minimizes_quadratic {n_x d : ℕ} (hn : 1 ≤ n_x)
    {A : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ} (hA : A.PosDef)
    (f_grad : GradIdx n_x d → ℝ) (β : ℝ) :
    dotProduct (f_grad - gpOptBeta A f_grad • gradOneVec n_x d)
        (A⁻¹ *ᵥ (f_grad - gpOptBeta A f_grad • gradOneVec n_x d)) ≤
      dotProduct (f_grad - β • gradOneVec n_x d) (A⁻¹ *ᵥ (f_grad - β • gradOneVec n_x d)) := by
  have hAinv : A⁻¹.PosDef := hA.inv
  have hsymm : A⁻¹.IsSymm := hAinv.isHermitian.isSymm
  let one := gradOneVec n_x d
  have hone_ne : one ≠ 0 := fun h0 ↦ by simpa [one] using congrFun h0 (Sum.inl ⟨0, hn⟩)
  have hden_pos : 0 < dotProduct one (A⁻¹ *ᵥ one) := hAinv.dotProduct_mulVec_pos hone_ne
  set βstar := gpOptBeta A f_grad
  have hcomm : ∀ u v : GradIdx n_x d → ℝ,
      dotProduct u (A⁻¹ *ᵥ v) = dotProduct v (A⁻¹ *ᵥ u) := fun u v ↦ by
    nth_rw 1 [← hsymm.eq]
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  have hlin : ∀ c : ℝ,
      dotProduct (f_grad - c • one) (A⁻¹ *ᵥ (f_grad - c • one)) =
        dotProduct f_grad (A⁻¹ *ᵥ f_grad) - 2 * c * dotProduct one (A⁻¹ *ᵥ f_grad) +
          c ^ 2 * dotProduct one (A⁻¹ *ᵥ one) := fun c ↦ by
    simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct,
      Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [hcomm f_grad one]; ring
  have hdiff : dotProduct (f_grad - β • one) (A⁻¹ *ᵥ (f_grad - β • one)) =
      dotProduct (f_grad - βstar • one) (A⁻¹ *ᵥ (f_grad - βstar • one)) +
        (β - βstar) ^ 2 * dotProduct one (A⁻¹ *ᵥ one) := by
    rw [hlin β, hlin βstar]
    have hbeta : βstar * dotProduct one (A⁻¹ *ᵥ one) = dotProduct one (A⁻¹ *ᵥ f_grad) := by
      dsimp only [βstar]; rw [gpOptBeta_def]; exact div_mul_cancel₀ _ hden_pos.ne'
    linear_combination (2 * β - 2 * βstar) * hbeta
  rw [hdiff]
  linarith [mul_nonneg (sq_nonneg (β - βstar)) hden_pos.le]

private lemma log_gpMarginalLikelihood_expand {n_x d : ℕ}
    {A : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ} (hA : A.PosDef) (β : ℝ) {σKSq : ℝ}
    (hσ : 0 < σKSq) (f_grad : GradIdx n_x d → ℝ) :
    Real.log (gpMarginalLikelihood A β σKSq f_grad) =
      -(dotProduct (f_grad - β • gradOneVec n_x d)
          (A⁻¹ *ᵥ (f_grad - β • gradOneVec n_x d))) / (2 * σKSq) -
        ((n_x : ℝ) * ((d : ℝ) + 1)) / 2 * (Real.log (2 * Real.pi) + Real.log σKSq) -
        Real.log A.det / 2 := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hbase : 0 < 2 * Real.pi * σKSq := mul_pos h2pi hσ
  have hrpow : 0 < (2 * Real.pi * σKSq) ^ (((n_x : ℝ) * ((d : ℝ) + 1)) / 2) :=
    Real.rpow_pos_of_pos hbase _
  have hsqrt : 0 < Real.sqrt A.det := Real.sqrt_pos.mpr hA.det_pos
  rw [gpMarginalLikelihood_def, Real.log_div (Real.exp_pos _).ne' (mul_pos hrpow hsqrt).ne',
    Real.log_exp, Real.log_mul hrpow.ne' hsqrt.ne', Real.log_rpow hbase,
    Real.log_mul h2pi.ne' hσ.ne', Real.log_sqrt hA.det_pos.le]
  ring

/-- **Exact profile log-likelihood identity (`Eq_ln_lkd_final`)**: substituting
`σKSq = gpOptSigmaKSq A f_grad β` into `Real.log (gpMarginalLikelihood A β σKSq f_grad)` yields
`gpProfileLogLikelihood` minus the constant `(n_x * (d + 1)) / 2 * (ln(2π) + 1)`. -/
theorem log_gpMarginalLikelihood_at_opt_eq {n_x d : ℕ} (hn : 1 ≤ n_x)
    {A : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ} (hA : A.PosDef)
    (f_grad : GradIdx n_x d → ℝ) (β : ℝ) (hσ : 0 < gpOptSigmaKSq A f_grad β) :
    Real.log (gpMarginalLikelihood A β (gpOptSigmaKSq A f_grad β) f_grad) =
      gpProfileLogLikelihood A (gpOptSigmaKSq A f_grad β) -
        ((n_x : ℝ) * ((d : ℝ) + 1)) / 2 * (Real.log (2 * Real.pi) + 1) := by
  set N : ℝ := (n_x : ℝ) * ((d : ℝ) + 1)
  set σstar := gpOptSigmaKSq A f_grad β
  have hN : 0 < N := mul_pos (Nat.cast_pos.mpr hn) (by positivity)
  have hQ : dotProduct (f_grad - β • gradOneVec n_x d)
      (A⁻¹ *ᵥ (f_grad - β • gradOneVec n_x d)) = N * σstar := by
    dsimp only [σstar]; rw [gpOptSigmaKSq_def]; exact (mul_div_cancel₀ _ hN.ne').symm
  rw [log_gpMarginalLikelihood_expand hA β hσ f_grad, gpProfileLogLikelihood_def, hQ]
  have hquad : -(N * σstar) / (2 * σstar) = -N / 2 := by field_simp [hσ.ne']
  change -(N * σstar) / (2 * σstar) - N / 2 * (Real.log (2 * Real.pi) + Real.log σstar) -
      Real.log A.det / 2 =
    -(N * Real.log σstar + Real.log A.det) / 2 - N / 2 * (Real.log (2 * Real.pi) + 1)
  rw [hquad]; ring

/-- **Joint global log-likelihood optimality of `(gpOptBeta, gpOptSigmaKSq)`**: for `1 ≤ n_x`,
positive definite `A`, and positive optimal variance `gpOptSigmaKSq A f_grad (gpOptBeta A f_grad)`,
the closed-form estimators maximize `Real.log (gpMarginalLikelihood A β σKSq f_grad)` over all
`β ∈ ℝ` and `σKSq > 0`. -/
theorem log_gpMarginalLikelihood_le_at_opt {n_x d : ℕ} (hn : 1 ≤ n_x)
    {A : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ} (hA : A.PosDef)
    (f_grad : GradIdx n_x d → ℝ) (β : ℝ) {σKSq : ℝ} (hσ : 0 < σKSq)
    (hσ_opt : 0 < gpOptSigmaKSq A f_grad (gpOptBeta A f_grad)) :
    Real.log (gpMarginalLikelihood A β σKSq f_grad) ≤
      Real.log (gpMarginalLikelihood A (gpOptBeta A f_grad)
        (gpOptSigmaKSq A f_grad (gpOptBeta A f_grad)) f_grad) := by
  set N : ℝ := (n_x : ℝ) * ((d : ℝ) + 1)
  set βstar := gpOptBeta A f_grad
  set σstar := gpOptSigmaKSq A f_grad βstar
  have hN : 0 < N := mul_pos (Nat.cast_pos.mpr hn) (by positivity)
  have hQ_min := gpOptBeta_minimizes_quadratic hn hA f_grad β
  have hQ_opt : dotProduct (f_grad - βstar • gradOneVec n_x d)
      (A⁻¹ *ᵥ (f_grad - βstar • gradOneVec n_x d)) = N * σstar := by
    dsimp only [σstar]; rw [gpOptSigmaKSq_def]; exact (mul_div_cancel₀ _ hN.ne').symm
  have hdiv_le : -(dotProduct (f_grad - β • gradOneVec n_x d)
        (A⁻¹ *ᵥ (f_grad - β • gradOneVec n_x d))) / (2 * σKSq) ≤
      -(N * σstar) / (2 * σKSq) :=
    div_le_div_of_nonneg_right (by linarith [hQ_min, hQ_opt]) (by positivity)
  have hlog_ineq := Real.log_le_sub_one_of_pos (div_pos hσ_opt hσ)
  rw [Real.log_div hσ_opt.ne' hσ.ne'] at hlog_ineq
  rw [log_gpMarginalLikelihood_expand hA β hσ f_grad,
    log_gpMarginalLikelihood_at_opt_eq hn hA f_grad βstar hσ_opt, gpProfileLogLikelihood_def]
  have hratio : -(N * σstar) / (2 * σKSq) = -(N / 2) * (σstar / σKSq) := by ring
  have hprod : N / 2 * (Real.log σstar - Real.log σKSq) ≤ N / 2 * (σstar / σKSq - 1) :=
    mul_le_mul_of_nonneg_left hlog_ineq (by positivity)
  change -(dotProduct (f_grad - β • gradOneVec n_x d)
        (A⁻¹ *ᵥ (f_grad - β • gradOneVec n_x d))) / (2 * σKSq) -
      N / 2 * (Real.log (2 * Real.pi) + Real.log σKSq) - Real.log A.det / 2 ≤
    -(N * Real.log σstar + Real.log A.det) / 2 - N / 2 * (Real.log (2 * Real.pi) + 1)
  linarith [hdiv_le, hratio, hprod]

/-- One-dimensional test objective `f(x) = sin(x) + sin(10 x / 3)` (`Eq_obj_surr_1d`). -/
noncomputable def surrogateTestFunc1D (x : ℝ) : ℝ :=
  Real.sin x + Real.sin (10 * x / 3)

/-- Definitional expansion of `surrogateTestFunc1D`. -/
theorem surrogateTestFunc1D_def (x : ℝ) :
    surrogateTestFunc1D x = Real.sin x + Real.sin (10 * x / 3) := by rfl

/-- Upper-confidence acquisition function `h(x) = μ_f(x) + ω σ_f(x)` with exploration weight `ω`. -/
noncomputable def gpUpperConfidence {n_x d : ℕ} (σ_K : ℝ) (X : Fin n_x → Fin d → ℝ)
    (γ : Fin d → ℝ) (η β : ℝ) (f_grad : GradIdx n_x d → ℝ) (ω : ℝ) (x : Fin d → ℝ) : ℝ :=
  gpMean X γ η β f_grad x + ω * Real.sqrt (gpVariance σ_K X γ η x)

/-- Definitional expansion of `gpUpperConfidence`. -/
theorem gpUpperConfidence_def {n_x d : ℕ} (σ_K : ℝ) (X : Fin n_x → Fin d → ℝ)
    (γ : Fin d → ℝ) (η β : ℝ) (f_grad : GradIdx n_x d → ℝ) (ω : ℝ) (x : Fin d → ℝ) :
    gpUpperConfidence σ_K X γ η β f_grad ω x =
      gpMean X γ η β f_grad x + ω * Real.sqrt (gpVariance σ_K X γ η x) := by rfl

/-- Pure-exploitation (`ω = 0`) specialization of `gpUpperConfidence`: `h(x) = μ_f(x)`. -/
@[simp, grind =]
theorem gpUpperConfidence_zero_omega {n_x d : ℕ} (σ_K : ℝ) (X : Fin n_x → Fin d → ℝ)
    (γ : Fin d → ℝ) (η β : ℝ) (f_grad : GradIdx n_x d → ℝ) (x : Fin d → ℝ) :
    gpUpperConfidence σ_K X γ η β f_grad 0 x = gpMean X γ η β f_grad x := by
  simp [gpUpperConfidence_def]

/-- For nonnegative exploration weight `ω ≥ 0`, `gpMean` lower-bounds `gpUpperConfidence`. -/
theorem gpMean_le_gpUpperConfidence {n_x d : ℕ} (σ_K : ℝ) (X : Fin n_x → Fin d → ℝ)
    (γ : Fin d → ℝ) (η β : ℝ) (f_grad : GradIdx n_x d → ℝ) {ω : ℝ} (hω : 0 ≤ ω)
    (x : Fin d → ℝ) :
    gpMean X γ η β f_grad x ≤ gpUpperConfidence σ_K X γ η β f_grad ω x := by
  rw [gpUpperConfidence_def]
  linarith [mul_nonneg hω (Real.sqrt_nonneg (gpVariance σ_K X γ η x))]

end MarginalLikelihoodAndAcquisition

/-! ### Baseline Feasibility and Isotropic Rescaling Method -/

section BaselineAndRescaling

/-- **Sample-block `ℓ₂` operator-norm bound for `gradKernelMatrix`**: whenever `|γ j| ≤ 1` for
all `j`, each sample point's `(d + 1) × (d + 1)` diagonal block is `diag(1, γ₁², …, γ_d²) ⪯ I`,
so PSD block Cauchy-Schwarz gives `‖gradKernelMatrix X γ‖ ≤ n_x` for every sample configuration
`X : Fin n_x → Fin d → ℝ`. -/
theorem l2_opNorm_gradKernelMatrix_le_of_abs_le_one {n_x d : ℕ}
    (X : Fin n_x → Fin d → ℝ) {γ : Fin d → ℝ} (hγ : ∀ j, |γ j| ≤ 1) :
    ‖gradKernelMatrix X γ‖ ≤ (n_x : ℝ) := by
  by_cases hn0 : n_x = 0
  · subst hn0
    have : IsEmpty (GradIdx 0 d) := isEmpty_sum.mpr ⟨Fin.isEmpty, inferInstance⟩
    have h0 : gradKernelMatrix X γ = 0 := Subsingleton.elim _ _
    simp [h0]
  have hn : 0 < n_x := Nat.pos_of_ne_zero hn0
  have : Nonempty (GradIdx n_x d) := ⟨Sum.inl ⟨0, hn⟩⟩
  set A := gradKernelMatrix X γ
  have hA : A.PosSemidef := posSemidef_gradKernelMatrix X γ
  have hsymm : A.IsSymm := isSymm_gradKernelMatrix X γ
  have hquad : ∀ v : GradIdx n_x d → ℝ, v ⬝ᵥ (A *ᵥ v) ≤ (n_x : ℝ) * (v ⬝ᵥ v) := by
    intro v
    let z : Fin n_x → GradIdx n_x d → ℝ := fun a u ↦
      match u with
      | Sum.inl b => if b = a then v (Sum.inl a) else 0
      | Sum.inr (j, b) => if b = a then v (Sum.inr (j, a)) else 0
    have hv_sum : (∑ a : Fin n_x, z a) = v := by
      funext u
      rw [Finset.sum_apply]
      rcases u with b | ⟨j, b⟩
      · simp [z]
      · simp [z]
    have hzz : ∀ a : Fin n_x,
        z a ⬝ᵥ z a = (v (Sum.inl a)) ^ 2 + ∑ j : Fin d, (v (Sum.inr (j, a))) ^ 2 := by
      intro a
      simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, z]
      simp [sq]
    have hvv : v ⬝ᵥ v = ∑ a : Fin n_x, z a ⬝ᵥ z a := by
      have hsum_v : v ⬝ᵥ v =
          (∑ a : Fin n_x, (v (Sum.inl a)) ^ 2) +
            ∑ j : Fin d, ∑ a : Fin n_x, (v (Sum.inr (j, a))) ^ 2 := by
        simp [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, sq]
      rw [hsum_v]
      simp only [hzz, Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_comm
    have hzAz : ∀ a : Fin n_x, z a ⬝ᵥ (A *ᵥ z a) ≤ z a ⬝ᵥ z a := by
      intro a
      have hzw : ∀ w : GradIdx n_x d → ℝ,
          z a ⬝ᵥ w = v (Sum.inl a) * w (Sum.inl a) +
            ∑ j : Fin d, v (Sum.inr (j, a)) * w (Sum.inr (j, a)) := by
        intro w
        simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, z]
        simp
      have hmul_inl : (A *ᵥ z a) (Sum.inl a) = v (Sum.inl a) := by
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, z]
        simp [A, gaussianKernel_self, gaussianKernelDerivRight_def]
      have hmul_inr :
          ∀ i : Fin d, (A *ᵥ z a) (Sum.inr (i, a)) = (γ i) ^ 2 * v (Sum.inr (i, a)) := by
        intro i
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, z]
        simp [A, gaussianKernelDerivLeft_def, gaussianKernelMixedDeriv_def, gaussianKernel_self]
      have hdiag_val : z a ⬝ᵥ (A *ᵥ z a) =
          (v (Sum.inl a)) ^ 2 + ∑ j : Fin d, (γ j) ^ 2 * (v (Sum.inr (j, a))) ^ 2 := by
        rw [hzw (A *ᵥ z a), hmul_inl]
        simp_rw [hmul_inr]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hdiag_val, hzz a]
      gcongr with j _
      have hsq : (γ j) ^ 2 ≤ 1 := by nlinarith [abs_le.mp (hγ j)]
      exact mul_le_of_le_one_left (sq_nonneg _) hsq
    have hcross : ∀ a b : Fin n_x,
        2 * (z a ⬝ᵥ (A *ᵥ z b)) ≤ z a ⬝ᵥ (A *ᵥ z a) + z b ⬝ᵥ (A *ᵥ z b) := by
      intro a b
      have h0 : 0 ≤ (z a - z b) ⬝ᵥ (A *ᵥ (z a - z b)) :=
        hA.dotProduct_mulVec_nonneg (z a - z b)
      have hsym_ab : z b ⬝ᵥ (A *ᵥ z a) = z a ⬝ᵥ (A *ᵥ z b) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm.eq, dotProduct_comm]
      have hexp : (z a - z b) ⬝ᵥ (A *ᵥ (z a - z b)) =
          z a ⬝ᵥ (A *ᵥ z a) + z b ⬝ᵥ (A *ᵥ z b) - 2 * (z a ⬝ᵥ (A *ᵥ z b)) := by
        simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, hsym_ab]
        ring
      linarith
    have htotal : 2 * (v ⬝ᵥ (A *ᵥ v)) ≤ 2 * (n_x : ℝ) * (v ⬝ᵥ v) := by
      have hexp_v : v ⬝ᵥ (A *ᵥ v) = ∑ a : Fin n_x, ∑ b : Fin n_x, z a ⬝ᵥ (A *ᵥ z b) := by
        conv_lhs => rw [← hv_sum]
        simp only [Matrix.mulVec_sum, dotProduct_sum, sum_dotProduct]
        exact Finset.sum_comm
      rw [hexp_v, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      calc
        ∑ a : Fin n_x, ∑ b : Fin n_x, 2 * (z a ⬝ᵥ (A *ᵥ z b))
          ≤ ∑ a : Fin n_x, ∑ b : Fin n_x, (z a ⬝ᵥ (A *ᵥ z a) + z b ⬝ᵥ (A *ᵥ z b)) :=
            Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hcross a b
        _ = 2 * (n_x : ℝ) * ∑ a : Fin n_x, z a ⬝ᵥ (A *ᵥ z a) := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
            ring
        _ ≤ 2 * (n_x : ℝ) * ∑ a : Fin n_x, z a ⬝ᵥ z a :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ hzAz a) (by positivity)
        _ = 2 * (n_x : ℝ) * (v ⬝ᵥ v) := by rw [← hvv]
    linarith
  rw [hA.l2_opNorm_eq_maxEigenvalue]
  obtain ⟨i, hi⟩ := hA.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
  let e := hA.isHermitian.eigenvectorBasis i
  have he_norm : ‖e‖ = 1 := hA.isHermitian.eigenvectorBasis.norm_eq_one i
  have he_dot : e.ofLp ⬝ᵥ e.ofLp = 1 := by
    have h := EuclideanSpace.norm_sq_eq e
    rw [he_norm, one_pow] at h
    simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using h.symm
  have he_eig : A *ᵥ e.ofLp = hA.isHermitian.eigenvalues i • e.ofLp :=
    hA.isHermitian.mulVec_eigenvectorBasis i
  have hval : e.ofLp ⬝ᵥ (A *ᵥ e.ofLp) = hA.isHermitian.maxEigenvalue := by
    rw [he_eig, dotProduct_smul, smul_eq_mul, he_dot, mul_one, hi]
  have hle := hquad e.ofLp
  rw [hval, he_dot, mul_one] at hle
  exact hle

/-- **Limiting baseline feasibility (`γ = 0`)**: whenever `etaK n_x κ_max ≤ η` (with `1 ≤ n_x`,
`σ_K ≠ 0`, and `1 < κ_max`), `γ = 0` satisfies `(gradCovMatrix σ_K X γ η).l2CondNumber ≤ κ_max`
uniformly for all sample configurations `X`. -/
theorem baseline_feasible_of_small_gamma {n_x d : ℕ} (hn : 1 ≤ n_x) {σ_K κ_max η : ℝ}
    (hσ : σ_K ≠ 0) (hκ : 1 < κ_max) (hη : etaK n_x κ_max ≤ η) (X : Fin n_x → Fin d → ℝ) :
    (gradCovMatrix σ_K X (fun _ ↦ 0) η).l2CondNumber ≤ κ_max := by
  refine l2CondNumber_gradCovMatrix_le hn hσ hκ X (fun _ ↦ 0) ?_
  simpa [etaKgTrace_def, etaK_def] using hη

/-- **Baseline feasibility in the positive domain `γ > 0` (`Eq_optz_lkd`)**: whenever
`etaK n_x κ_max ≤ η` (including the `η = n_x / (κ_max - 1)` boundary, with `1 ≤ n_x`, `σ_K ≠ 0`,
and `1 < κ_max`), there exists a strictly positive hyperparameter vector `γ > 0` satisfying
`(gradCovMatrix σ_K X γ η).l2CondNumber ≤ κ_max` simultaneously for all sample configurations
`X : Fin n_x → Fin d → ℝ`. -/
theorem exists_pos_gamma_baseline_feasible {n_x d : ℕ} (hn : 1 ≤ n_x) {σ_K κ_max η : ℝ}
    (hσ : σ_K ≠ 0) (hκ : 1 < κ_max) (hη : etaK n_x κ_max ≤ η) :
    ∃ γ : Fin d → ℝ, (∀ j, 0 < γ j) ∧
      ∀ X : Fin n_x → Fin d → ℝ, (gradCovMatrix σ_K X γ η).l2CondNumber ≤ κ_max := by
  refine ⟨fun _ ↦ 1, fun _ ↦ one_pos, fun X ↦ ?_⟩
  have hκ_sub : 0 < κ_max - 1 := sub_pos.mpr hκ
  have hn_pos : (0 : ℝ) < (n_x : ℝ) := Nat.cast_pos.mpr hn
  have hη_pos : 0 < η := lt_of_lt_of_le (by rw [etaK_def]; exact div_pos hn_pos hκ_sub) hη
  have hnorm : ‖gradKernelMatrix X (fun _ ↦ 1)‖ ≤ (n_x : ℝ) :=
    l2_opNorm_gradKernelMatrix_le_of_abs_le_one X fun _ ↦ by norm_num
  have hbound : ‖gradKernelMatrix X (fun _ ↦ 1)‖ / (κ_max - 1) ≤ η :=
    (div_le_div_of_nonneg_right hnorm hκ_sub.le).trans (by simpa [etaK_def] using hη)
  rw [gradCovMatrix_def]
  exact l2CondNumber_sq_smul_add_smul_one_le_opNorm
    (posSemidef_gradKernelMatrix X (fun _ ↦ 1)) hσ hκ hη_pos hbound

/-- Target minimum Euclidean distance `v_{min,set}(d, n_x)` for the isotropic rescaling method. -/
noncomputable def rescaleMinDist (d n_x : ℕ) : ℝ :=
  min (2 * Real.sqrt (d : ℝ))
    ((2 + Real.sqrt (4 + 2 * (Real.exp 1) ^ 2 *
      Real.log (((n_x : ℝ) - 1) * (1 + 2 * Real.sqrt (d : ℝ)) / 2))) / Real.exp 1)

/-- Definitional expansion of `rescaleMinDist`. -/
theorem rescaleMinDist_def (d n_x : ℕ) :
    rescaleMinDist d n_x =
      min (2 * Real.sqrt (d : ℝ))
        ((2 + Real.sqrt (4 + 2 * (Real.exp 1) ^ 2 *
          Real.log (((n_x : ℝ) - 1) * (1 + 2 * Real.sqrt (d : ℝ)) / 2))) / Real.exp 1) := by rfl

/-- For `2 ≤ n_x` and `1 ≤ d`, the logarithmic argument in `rescaleMinDist d n_x` is at least `1`
and `0 < rescaleMinDist d n_x`. -/
theorem rescaleMinDist_pos {d n_x : ℕ} (hn : 2 ≤ n_x) (hd : 1 ≤ d) :
    0 < rescaleMinDist d n_x := by
  rw [rescaleMinDist_def]
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hn1 : (1 : ℝ) ≤ (n_x : ℝ) - 1 := by
    have hn_cast : (2 : ℝ) ≤ (n_x : ℝ) := by exact_mod_cast hn
    linarith
  have hd_sqrt : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hd)
  have hlog_nn : 0 ≤ Real.log (((n_x : ℝ) - 1) * (1 + 2 * Real.sqrt (d : ℝ)) / 2) :=
    Real.log_nonneg (by nlinarith)
  have hsqrt_pos : 0 < Real.sqrt (4 + 2 * (Real.exp 1) ^ 2 *
      Real.log (((n_x : ℝ) - 1) * (1 + 2 * Real.sqrt (d : ℝ)) / 2)) :=
    Real.sqrt_pos.mpr (by positivity)
  exact lt_min (mul_pos zero_lt_two (Real.sqrt_pos.mpr hd_pos))
    (div_pos (by linarith) (Real.exp_pos 1))

/-- Required nugget `η_{K_∇}(d, n_x)` for the rescaling method as a function of `v_req` and
`κ_max`. -/
noncomputable def rescaleNugget (d n_x : ℕ) (v_req κ_max : ℝ) : ℝ :=
  (1 + ((n_x : ℝ) - 1) * (2 * Real.sqrt (d : ℝ) / v_req) *
    Real.exp (v_req / (2 * Real.sqrt (d : ℝ)) - 1)) / (κ_max - 1)

/-- Definitional expansion of `rescaleNugget`. -/
theorem rescaleNugget_def (d n_x : ℕ) (v_req κ_max : ℝ) :
    rescaleNugget d n_x v_req κ_max =
      (1 + ((n_x : ℝ) - 1) * (2 * Real.sqrt (d : ℝ) / v_req) *
        Real.exp (v_req / (2 * Real.sqrt (d : ℝ)) - 1)) / (κ_max - 1) := by rfl

/-- Strict lower bound `1 / (κ_max - 1) < rescaleNugget d n_x v_req κ_max` for `2 ≤ n_x`,
`1 ≤ d`, `0 < v_req`, and `1 < κ_max`. -/
theorem one_div_sub_lt_rescaleNugget {d n_x : ℕ} (hn : 2 ≤ n_x) (hd : 1 ≤ d)
    {v_req κ_max : ℝ} (hv : 0 < v_req) (hκ : 1 < κ_max) :
    1 / (κ_max - 1) < rescaleNugget d n_x v_req κ_max := by
  rw [rescaleNugget_def]
  have hn1 : 0 < (n_x : ℝ) - 1 := by
    have hn_cast : (2 : ℝ) ≤ (n_x : ℝ) := by exact_mod_cast hn
    linarith
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hterm_pos : 0 < ((n_x : ℝ) - 1) * (2 * Real.sqrt (d : ℝ) / v_req) *
      Real.exp (v_req / (2 * Real.sqrt (d : ℝ)) - 1) :=
    mul_pos (mul_pos hn1 (div_pos (mul_pos zero_lt_two hsqrt_pos) hv)) (Real.exp_pos _)
  exact div_lt_div_of_pos_right (by linarith) (sub_pos.mpr hκ)

/-- Euclidean distance `‖x - y‖₂ = √(∑ i, (x_i - y_i)²)` on `Fin d → ℝ`. -/
noncomputable def euclidDist {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin d, (x i - y i) ^ 2)

/-- Definitional expansion of `euclidDist`. -/
theorem euclidDist_def {d : ℕ} (x y : Fin d → ℝ) :
    euclidDist x y = Real.sqrt (∑ i : Fin d, (x i - y i) ^ 2) := by rfl

/-- `euclidDist` is nonnegative everywhere. -/
theorem euclidDist_nonneg {d : ℕ} (x y : Fin d → ℝ) : 0 ≤ euclidDist x y :=
  Real.sqrt_nonneg _

/-- Euclidean distance from any point to itself vanishes. -/
@[simp, grind =]
theorem euclidDist_self {d : ℕ} (x : Fin d → ℝ) : euclidDist x x = 0 := by
  simp [euclidDist_def]

/-- Isotropic scaling of Euclidean distance: for `0 ≤ τ`,
`euclidDist (τ • x) (τ • y) = τ * euclidDist x y`. -/
theorem euclidDist_smul {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (x y : Fin d → ℝ) :
    euclidDist (τ • x) (τ • y) = τ * euclidDist x y := by
  rw [euclidDist_def, euclidDist_def]
  have hsum : (∑ i : Fin d, ((τ • x) i - (τ • y) i) ^ 2) =
      τ ^ 2 * ∑ i : Fin d, (x i - y i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hsum, Real.sqrt_mul (sq_nonneg τ), Real.sqrt_sq hτ]

/-- Isotropic rescaling by `τ = v_target / v_init` maps any pair at initial Euclidean distance
`≥ v_init` (`v_init > 0`, `v_target ≥ 0`) to rescaled Euclidean distance `≥ v_target`, achieving
equality on pairs realizing `v_init`. -/
theorem rescale_minDist_achieved {n_x d : ℕ} (X_init : Fin n_x → Fin d → ℝ)
    {v_init v_target : ℝ} (hv_init : 0 < v_init) (hv_target : 0 ≤ v_target)
    (hmin : ∀ a b : Fin n_x, a ≠ b → v_init ≤ euclidDist (X_init a) (X_init b)) :
    let τ := v_target / v_init
    (∀ a b : Fin n_x, a ≠ b → v_target ≤ euclidDist (τ • X_init a) (τ • X_init b)) ∧
      (∀ a b : Fin n_x, euclidDist (X_init a) (X_init b) = v_init →
        euclidDist (τ • X_init a) (τ • X_init b) = v_target) := by
  intro τ
  have hτ : 0 ≤ τ := div_nonneg hv_target hv_init.le
  refine ⟨fun a b hab ↦ ?_, fun a b heq ↦ ?_⟩
  · rw [euclidDist_smul hτ]
    calc
      v_target = τ * v_init := (div_mul_cancel₀ v_target hv_init.ne').symm
      _ ≤ τ * euclidDist (X_init a) (X_init b) := mul_le_mul_of_nonneg_left (hmin a b hab) hτ
  · rw [euclidDist_smul hτ, heq]
    exact div_mul_cancel₀ v_target hv_init.ne'

/-- **Isotropic rescaling gradient chain rule**: under `x = τ • x_init` (`τ ≠ 0`), differentiating
the rescaled objective `x ↦ f(x / τ)` with respect to `x_i` at `τ • x_init` scales the initial
partial derivative `∂f/∂x_{init,i}` by `τ⁻¹`. -/
theorem hasDerivAt_rescaled_input {d : ℕ} {f : (Fin d → ℝ) → ℝ} {x_init : Fin d → ℝ}
    {i : Fin d} {df_i τ : ℝ} (hτ : τ ≠ 0)
    (hf : HasDerivAt (fun s ↦ f (Function.update x_init i s)) df_i (x_init i)) :
    HasDerivAt (fun t ↦ f (fun j ↦ Function.update (τ • x_init) i t j / τ))
      (τ⁻¹ * df_i) ((τ • x_init) i) := by
  have hlin : HasDerivAt (fun t : ℝ ↦ t / τ) τ⁻¹ (τ * x_init i) := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id (τ * x_init i)).mul_const τ⁻¹
  have hpt : τ * x_init i / τ = x_init i := mul_div_cancel_left₀ (x_init i) hτ
  have hcomp := (hpt ▸ hf).comp (τ * x_init i) hlin
  have hfun : (fun t ↦ f (fun j ↦ Function.update (τ • x_init) i t j / τ)) =
      (fun t ↦ f (Function.update x_init i (t / τ))) := by
    ext t; congr 1; ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji, mul_div_cancel_left₀ (x_init j) hτ]
  rw [hfun]
  simpa [Function.comp_def, mul_comm] using hcomp

end BaselineAndRescaling

end Papers.arxiv_2307_05855
