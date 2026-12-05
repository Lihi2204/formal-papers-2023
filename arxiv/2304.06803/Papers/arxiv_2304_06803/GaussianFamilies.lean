module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Burroni, Justin Domke, Daniel
   Sheldon, "Sample Average Approximation for Black-Box VI", arXiv:2304.06803 (v1),
   https://arxiv.org/abs/2304.06803v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.DissipativeExponential
public import PaperLib.Statistics.Bayesian.NaiveBayes
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2304_06803.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Papers.arxiv_2304_06803.ELBOAndSAA
import Papers.arxiv_2304_06803.GaussianUnboundedness
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Diagonal and Softplus-Cholesky Gaussian Variational Families

Formalizes the diagonal Gaussian variational family, the unconstrained `softplus` Cholesky
parameterization for dense-covariance Gaussian approximations, the exact gradient equivalence
between the naïve reparameterization SAA estimator and the closed-form-entropy SAA estimator, and
unboundedness of the unconstrained `softplus`-Cholesky SAA ELBO when $1 \le n < d$, from
Section 2 (`background.tex`, line 44), Section 5 (`experiments.tex`, lines 4–13), and Appendix E
(`appendix-addendum.tex`) of *Sample Average Approximation for Black-Box VI*
(`arXiv:2304.06803v1`), using only standard Lean axioms.

## Main declarations

* **Diagonal Gaussian variational family**: `diagGaussianApprox`, `diagGaussianApproxDensity`,
  `diagGaussianReparam`, `diagGaussianElbo`, `diagGaussianSaaElbo`,
  `diagGaussianApprox_eq_map_stdPi`, `log_diagGaussianApproxDensity_reparam`,
  `diagGaussianApprox_entropy`, `diagGaussianElbo_eq_integral_logWeight_reparam`,
  `logWeight_diagGaussian_sub_closedFormEntropy`,
  `fderiv_logWeight_diagGaussian_eq_fderiv_closedFormEntropy`,
  `gradient_logWeight_diagGaussian_eq_gradient_closedFormEntropy`,
  `diagGaussianSaaElbo_sub_closedFormEntropy`,
  `fderiv_diagGaussianSaaElbo_eq_fderiv_closedFormEntropy`,
  `gradient_diagGaussianSaaElbo_eq_gradient_closedFormEntropy`,
  `fderiv_diagGaussianSaaElbo_softplus_eq_fderiv_closedFormEntropy`,
  `gradient_logWeight_diagGaussian_softplus_eq_gradient_closedFormEntropy`,
  `gradient_diagGaussianSaaElbo_softplus_eq_gradient_closedFormEntropy`.
* **Dense-covariance `softplus` Cholesky parameterization and SAA equivalence**:
  `softplusCholesky`, `softplusCholesky_apply`, `softplusCholesky_diag`, `softplusCholesky_below`,
  `softplusCholesky_above`, `softplusCholesky_surjective`, `contDiff_softplusCholesky_coe`,
  `gaussianSaaElbo_sub_closedFormEntropy`, `fderiv_gaussianSaaElbo_eq_fderiv_closedFormEntropy`,
  `gradient_gaussianSaaElbo_eq_gradient_closedFormEntropy`,
  `fderiv_gaussianSaaElbo_softplus_eq_fderiv_closedFormEntropy`,
  `gradient_gaussianSaaElbo_softplus_eq_gradient_closedFormEntropy`,
  `gaussianSaaElbo_softplus_unboundedAbove`, `iSup_ereal_gaussianSaaElbo_softplus_eq_top`.

## Source correspondence

* `background.tex` (line 44): naïve reparameterization gradient
  estimator vs. closed-form-entropy gradient estimator.
* `experiments.tex` (lines 4–6, 12–13): diagonal Gaussian product
  family, `softplus`-enforced positive-diagonal Cholesky factor $L$ with
  $\Sigma = L L^{\mathrm{T}}$, and equivalence of the naïve and closed-form-entropy estimators
  for Gaussian variational families.
* `appendix-addendum.tex`: unboundedness
  of the unconstrained `softplus`-Cholesky dense Gaussian SAA ELBO when $1 \le n < d$.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_06803

open MeasureTheory ProbabilityTheory Real
open scoped ContDiff Gradient InnerProductSpace Matrix NNReal RealInnerProductSpace

section DiagonalGaussianFamily

/-- Diagonal Gaussian variational distribution $\prod_{i=0}^{d-1} \mathcal{N}(\mu_i, \sigma_i^2)$
on `Fin d → ℝ`, parameterized by coordinate means `μ` and standard deviations `σ`. -/
def diagGaussianApprox (d : ℕ) (μ σ : Fin d → ℝ) : Measure (Fin d → ℝ) :=
  Measure.pi fun i ↦ gaussianReal (μ i) (NNReal.mk ((σ i) ^ 2) (sq_nonneg _))

theorem diagGaussianApprox_def (d : ℕ) (μ σ : Fin d → ℝ) :
    diagGaussianApprox d μ σ =
      Measure.pi fun i ↦ gaussianReal (μ i) (NNReal.mk ((σ i) ^ 2) (sq_nonneg _)) := by
  unfold diagGaussianApprox; rfl

/-- Lebesgue density of the diagonal Gaussian variational distribution
$\prod_{i=0}^{d-1} \mathcal{N}(\mu_i, \sigma_i^2)$, realized via canonical
`ProbabilityTheory.diagonalGaussianPDFReal`. -/
def diagGaussianApproxDensity (d : ℕ) (μ σ : Fin d → ℝ) (z : Fin d → ℝ) : ℝ :=
  diagonalGaussianPDFReal μ (fun i ↦ NNReal.mk ((σ i) ^ 2) (sq_nonneg _)) z

theorem diagGaussianApproxDensity_def (d : ℕ) (μ σ : Fin d → ℝ) :
    diagGaussianApproxDensity d μ σ =
      diagonalGaussianPDFReal μ (fun i ↦ NNReal.mk ((σ i) ^ 2) (sq_nonneg _)) := by
  unfold diagGaussianApproxDensity; rfl

@[simp, grind =]
theorem diagGaussianApproxDensity_apply (d : ℕ) (μ σ : Fin d → ℝ) (z : Fin d → ℝ) :
    diagGaussianApproxDensity d μ σ z =
      diagonalGaussianPDFReal μ (fun i ↦ NNReal.mk ((σ i) ^ 2) (sq_nonneg _)) z := by
  unfold diagGaussianApproxDensity; rfl

/-- Positivity of the diagonal Gaussian density when all standard deviations are nonzero. -/
theorem diagGaussianApproxDensity_pos {d : ℕ} (μ : Fin d → ℝ) {σ : Fin d → ℝ}
    (hσ : ∀ i, σ i ≠ 0) (z : Fin d → ℝ) :
    0 < diagGaussianApproxDensity d μ σ z := by
  rw [diagGaussianApproxDensity_apply]
  refine diagonalGaussianPDFReal_pos μ (fun i ↦ ?_) z
  exact NNReal.coe_ne_zero.mp (pow_ne_zero 2 (hσ i))

/-- Coordinatewise reparameterization map $z_{\mu,\sigma}(\epsilon)_i = \mu_i + \sigma_i \epsilon_i$
for the diagonal Gaussian variational family. -/
def diagGaussianReparam (d : ℕ) (μ σ : Fin d → ℝ) (ε : Fin d → ℝ) (i : Fin d) : ℝ :=
  μ i + σ i * ε i

theorem diagGaussianReparam_def (d : ℕ) (μ σ : Fin d → ℝ) :
    diagGaussianReparam d μ σ = fun ε i ↦ μ i + σ i * ε i := by unfold diagGaussianReparam; rfl

@[simp, grind =]
theorem diagGaussianReparam_apply (d : ℕ) (μ σ : Fin d → ℝ) (ε : Fin d → ℝ) (i : Fin d) :
    diagGaussianReparam d μ σ ε i = μ i + σ i * ε i := by unfold diagGaussianReparam; rfl

/-- Evidence Lower Bound for the diagonal Gaussian variational family parameterized by
`θ = (μ, σ)`. -/
def diagGaussianElbo (d : ℕ) (p : (Fin d → ℝ) → ℝ) (θ : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  elbo (fun η ↦ diagGaussianApprox d η.1 η.2) p
    (fun η ↦ diagGaussianApproxDensity d η.1 η.2) θ

theorem diagGaussianElbo_def (d : ℕ) (p : (Fin d → ℝ) → ℝ)
    (θ : (Fin d → ℝ) × (Fin d → ℝ)) :
    diagGaussianElbo d p θ =
      elbo (fun η ↦ diagGaussianApprox d η.1 η.2) p
        (fun η ↦ diagGaussianApproxDensity d η.1 η.2) θ := by
  unfold diagGaussianElbo; rfl

/-- SAA ELBO training objective for the diagonal Gaussian variational family. -/
def diagGaussianSaaElbo (d : ℕ) {n : ℕ} (p : (Fin d → ℝ) → ℝ)
    (ε : Fin n → (Fin d → ℝ)) (θ : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  saaElbo p (fun η ↦ diagGaussianApproxDensity d η.1 η.2)
    (fun η ↦ diagGaussianReparam d η.1 η.2) ε θ

theorem diagGaussianSaaElbo_def (d : ℕ) {n : ℕ} (p : (Fin d → ℝ) → ℝ)
    (ε : Fin n → (Fin d → ℝ)) (θ : (Fin d → ℝ) × (Fin d → ℝ)) :
    diagGaussianSaaElbo d p ε θ =
      saaElbo p (fun η ↦ diagGaussianApproxDensity d η.1 η.2)
        (fun η ↦ diagGaussianReparam d η.1 η.2) ε θ := by
  unfold diagGaussianSaaElbo; rfl

theorem diagGaussianSaaElbo_apply (d : ℕ) {n : ℕ} (p : (Fin d → ℝ) → ℝ)
    (ε : Fin n → (Fin d → ℝ)) (θ : (Fin d → ℝ) × (Fin d → ℝ)) :
    diagGaussianSaaElbo d p ε θ = (n : ℝ)⁻¹ * ∑ i : Fin n,
      (Real.log (p (diagGaussianReparam d θ.1 θ.2 (ε i))) -
        Real.log (diagGaussianApproxDensity d θ.1 θ.2
          (diagGaussianReparam d θ.1 θ.2 (ε i)))) := by
  simp [diagGaussianSaaElbo_def]

/-- **Reparameterization pushforward for diagonal Gaussians**: pushing the $d$-dimensional product
standard normal distribution forward along `diagGaussianReparam d μ σ` yields
`diagGaussianApprox d μ σ`. -/
theorem diagGaussianApprox_eq_map_stdPi (d : ℕ) (μ σ : Fin d → ℝ) :
    (Measure.pi fun _ : Fin d ↦ gaussianReal (0 : ℝ) 1).map (diagGaussianReparam d μ σ) =
      diagGaussianApprox d μ σ := by
  have hfun : diagGaussianReparam d μ σ = fun ε i ↦ μ i + σ i * ε i :=
    diagGaussianReparam_def d μ σ
  rw [hfun, diagGaussianApprox_def]
  have hmeas : ∀ i : Fin d, Measurable (fun t : ℝ ↦ μ i + σ i * t) := fun i ↦ by fun_prop
  rw [Measure.pi_map_pi (f := fun i t ↦ μ i + σ i * t) fun i ↦ (hmeas i).aemeasurable]
  congr 1
  funext i
  have hcomp : (fun t : ℝ ↦ μ i + σ i * t) = (fun y : ℝ ↦ μ i + y) ∘ (fun t : ℝ ↦ σ i * t) :=
    rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add]
  simp

/-- **Reparameterized ELBO for the diagonal Gaussian family**: expresses `diagGaussianElbo` as an
expectation of the reparameterized log-weight under the product standard normal measure. -/
theorem diagGaussianElbo_eq_integral_logWeight_reparam (d : ℕ) (p : (Fin d → ℝ) → ℝ)
    (θ : (Fin d → ℝ) × (Fin d → ℝ))
    (hsm : AEStronglyMeasurable
      (fun z ↦ Real.log (p z) - Real.log (diagGaussianApproxDensity d θ.1 θ.2 z))
      (diagGaussianApprox d θ.1 θ.2)) :
    diagGaussianElbo d p θ =
      ∫ ε, logWeight p (fun η ↦ diagGaussianApproxDensity d η.1 η.2)
          (fun η ↦ diagGaussianReparam d η.1 η.2) θ ε
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal (0 : ℝ) 1) := by
  rw [diagGaussianElbo_def]
  have hmeas : Measurable (diagGaussianReparam d θ.1 θ.2) := by
    rw [diagGaussianReparam_def]
    exact Measurable.of_eval fun i ↦
      measurable_const.add (measurable_const.mul (measurable_pi_apply i))
  exact elbo_eq_integral_logWeight_reparam (diagGaussianApprox_eq_map_stdPi d θ.1 θ.2).symm
    hmeas.aemeasurable hsm

/-- **Reparameterized diagonal Gaussian log-density**: for strictly positive coordinate standard
deviations $\sigma_i > 0$,
$\ln q_{\mu,\sigma}(\mu + \sigma \odot \epsilon) = -\frac{d}{2}\ln(2\pi) - \sum_{i=0}^{d-1}
\ln \sigma_i - \frac{1}{2} \sum_{i=0}^{d-1} \epsilon_i^2$. -/
theorem log_diagGaussianApproxDensity_reparam {d : ℕ} (μ : Fin d → ℝ) {σ : Fin d → ℝ}
    (hσ : ∀ i, 0 < σ i) (ε : Fin d → ℝ) :
    Real.log (diagGaussianApproxDensity d μ σ (diagGaussianReparam d μ σ ε)) =
      -((d : ℝ) / 2) * Real.log (2 * π) - (∑ i : Fin d, Real.log (σ i)) -
        (∑ i : Fin d, (ε i) ^ 2) / 2 := by
  have hv : ∀ i : Fin d, NNReal.mk ((σ i) ^ 2) (sq_nonneg _) ≠ 0 := fun i ↦
    NNReal.coe_ne_zero.mp (pow_ne_zero 2 (hσ i).ne')
  rw [diagGaussianApproxDensity_apply, log_diagonalGaussianPDFReal μ hv]
  have hterm : ∀ i : Fin d,
      -(1 / 2 : ℝ) * Real.log (2 * π * (NNReal.mk ((σ i) ^ 2) (sq_nonneg _) : ℝ)) -
          (diagGaussianReparam d μ σ ε i - μ i) ^ 2 /
            (2 * (NNReal.mk ((σ i) ^ 2) (sq_nonneg _) : ℝ)) =
        -(1 / 2 : ℝ) * Real.log (2 * π) - Real.log (σ i) - (ε i) ^ 2 / 2 := fun i ↦ by
    simp only [NNReal.coe_mk, diagGaussianReparam_apply, add_sub_cancel_left]
    have hσi : 0 < σ i := hσ i
    have hσ2 : (σ i) ^ 2 ≠ 0 := pow_ne_zero 2 hσi.ne'
    rw [Real.log_mul (by positivity) hσ2, Real.log_pow, Nat.cast_ofNat]
    have hdiv : (σ i * ε i) ^ 2 / (2 * (σ i) ^ 2) = (ε i) ^ 2 / 2 := by
      rw [mul_pow]
      field_simp [hσi.ne']
    rw [hdiv]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_div]
  ring

private lemma integral_sq_gaussianReal_zero_one :
    ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have hmem : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have hvar := variance_eq_sub hmem
  rw [variance_fun_id_gaussianReal, integral_id_gaussianReal] at hvar
  simp only [Pi.pow_apply, NNReal.coe_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero] at hvar
  exact hvar.symm

private lemma integrable_and_integral_sum_sq_stdPi (d : ℕ) :
    let μ := Measure.pi fun _ : Fin d ↦ gaussianReal (0 : ℝ) 1
    Integrable (fun ε : Fin d → ℝ ↦ ∑ i : Fin d, (ε i) ^ 2) μ ∧
      ∫ ε : Fin d → ℝ, (∑ i : Fin d, (ε i) ^ 2) ∂μ = d := by
  intro μ
  have hmap_eval : ∀ i : Fin d, Measure.map (Function.eval i) μ = gaussianReal (0 : ℝ) 1 := by
    intro i
    rw [Measure.pi_map_eval]
    simp
  have hcoord_int : ∀ i : Fin d, Integrable (fun x : Fin d → ℝ ↦ (x i) ^ 2) μ := by
    intro i
    have h1 : Integrable (fun t : ℝ ↦ t ^ 2) (gaussianReal (0 : ℝ) 1) :=
      (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
    rw [← hmap_eval i] at h1
    exact h1.comp_measurable (measurable_pi_apply i)
  have hcoord_val : ∀ i : Fin d, ∫ x : Fin d → ℝ, (x i) ^ 2 ∂μ = 1 := by
    intro i
    have hmap := MeasureTheory.integral_map (μ := μ) (φ := fun f : Fin d → ℝ ↦ f i)
      (f := fun t : ℝ ↦ t ^ 2) (measurable_pi_apply i).aemeasurable
      (continuous_pow 2).measurable.aestronglyMeasurable
    rw [hmap_eval i, integral_sq_gaussianReal_zero_one] at hmap
    exact hmap.symm
  refine ⟨integrable_finsetSum Finset.univ fun i _ ↦ hcoord_int i, ?_⟩
  rw [integral_finsetSum Finset.univ fun i _ ↦ hcoord_int i]
  simp [hcoord_val]

/-- **Closed-form differential entropy of a diagonal Gaussian**: for $\sigma_i > 0$,
$-\int \ln q_{\mu,\sigma}(z)\, dq_{\mu,\sigma}(z) = \frac{d}{2}\ln(2\pi) +
\sum_{i=0}^{d-1} \ln \sigma_i + \frac{d}{2}$. -/
theorem diagGaussianApprox_entropy {d : ℕ} (μ : Fin d → ℝ) {σ : Fin d → ℝ}
    (hσ : ∀ i, 0 < σ i) :
    -∫ z, Real.log (diagGaussianApproxDensity d μ σ z) ∂(diagGaussianApprox d μ σ) =
      ((d : ℝ) / 2) * Real.log (2 * π) + (∑ i : Fin d, Real.log (σ i)) + (d : ℝ) / 2 := by
  have hrep_meas : Measurable (diagGaussianReparam d μ σ) := by
    rw [diagGaussianReparam_def]
    exact Measurable.of_eval fun i ↦
      measurable_const.add (measurable_const.mul (measurable_pi_apply i))
  have hlog_meas : Measurable (fun z ↦ Real.log (diagGaussianApproxDensity d μ σ z)) := by
    have hfun : (fun z ↦ Real.log (diagGaussianApproxDensity d μ σ z)) =
        fun z ↦ ∑ i : Fin d, (-(1 / 2 : ℝ) * Real.log (2 * π * (σ i) ^ 2) -
          (z i - μ i) ^ 2 / (2 * (σ i) ^ 2)) := by
      ext z
      have hv : ∀ i : Fin d, NNReal.mk ((σ i) ^ 2) (sq_nonneg _) ≠ 0 := fun i ↦
        NNReal.coe_ne_zero.mp (pow_ne_zero 2 (hσ i).ne')
      rw [diagGaussianApproxDensity_apply, log_diagonalGaussianPDFReal μ hv]
      rfl
    rw [hfun]
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.sub
        ((((measurable_pi_apply i).sub measurable_const).pow_const 2).div_const _)
  rw [← diagGaussianApprox_eq_map_stdPi d μ σ,
    integral_map hrep_meas.aemeasurable hlog_meas.aestronglyMeasurable]
  simp_rw [log_diagGaussianApproxDensity_reparam μ hσ]
  have hsum := integrable_and_integral_sum_sq_stdPi d
  dsimp only at hsum
  have hsub := integral_sub
    (integrable_const (-((d : ℝ) / 2) * Real.log (2 * π) - ∑ i : Fin d, Real.log (σ i)))
    (hsum.1.div_const 2)
  rw [hsub, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul,
    integral_div, hsum.2]
  ring

/-- **Constant offset between naïve log-weight and closed-form-entropy integrand (diagonal
Gaussian)**: for $\sigma_i > 0$,
$v_{\mu,\sigma}(\epsilon) - (\ln p(\mu + \sigma \odot \epsilon) + \mathbb{H}(q_{\mu,\sigma})) =
\frac{1}{2} \sum_{i=0}^{d-1} \epsilon_i^2 - \frac{d}{2}$, independent of $(\mu, \sigma)$. -/
theorem logWeight_diagGaussian_sub_closedFormEntropy {d : ℕ} (p : (Fin d → ℝ) → ℝ)
    (μ : Fin d → ℝ) {σ : Fin d → ℝ} (hσ : ∀ i, 0 < σ i) (ε : Fin d → ℝ) :
    logWeight p (fun η ↦ diagGaussianApproxDensity d η.1 η.2)
        (fun η ↦ diagGaussianReparam d η.1 η.2) (μ, σ) ε -
      (Real.log (p (diagGaussianReparam d μ σ ε)) +
        (-∫ z, Real.log (diagGaussianApproxDensity d μ σ z) ∂(diagGaussianApprox d μ σ))) =
      (∑ i : Fin d, (ε i) ^ 2) / 2 - (d : ℝ) / 2 := by
  rw [logWeight_apply, log_diagGaussianApproxDensity_reparam μ hσ, diagGaussianApprox_entropy μ hσ]
  ring

/-- **Equivalence of naïve and closed-form-entropy Fréchet derivatives (diagonal Gaussian)**:
for any parameterization $\theta : \Phi \to \mathbb{R}^d \times \mathbb{R}_{>0}^d$ on a real normed
space $\Phi$ and fixed noise $\epsilon$, the naïve log-weight and the closed-form-entropy objective
have identical Fréchet derivatives at every $\varphi_0 \in \Phi$. -/
theorem fderiv_logWeight_diagGaussian_eq_fderiv_closedFormEntropy {Φ : Type*}
    [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] (d : ℕ) (p : (Fin d → ℝ) → ℝ)
    (θ : Φ → (Fin d → ℝ) × (Fin d → ℝ)) (hσ : ∀ φ i, 0 < (θ φ).2 i)
    (φ₀ : Φ) (ε : Fin d → ℝ) :
    fderiv ℝ
        (fun φ ↦ logWeight p (fun η ↦ diagGaussianApproxDensity d η.1 η.2)
          (fun η ↦ diagGaussianReparam d η.1 η.2) (θ φ) ε) φ₀ =
      fderiv ℝ
        (fun φ ↦ Real.log (p (diagGaussianReparam d (θ φ).1 (θ φ).2 ε)) +
          (-∫ z, Real.log (diagGaussianApproxDensity d (θ φ).1 (θ φ).2 z)
            ∂(diagGaussianApprox d (θ φ).1 (θ φ).2))) φ₀ := by
  have hfun :
      (fun φ ↦ logWeight p (fun η ↦ diagGaussianApproxDensity d η.1 η.2)
        (fun η ↦ diagGaussianReparam d η.1 η.2) (θ φ) ε) =
      fun φ ↦ (Real.log (p (diagGaussianReparam d (θ φ).1 (θ φ).2 ε)) +
        (-∫ z, Real.log (diagGaussianApproxDensity d (θ φ).1 (θ φ).2 z)
          ∂(diagGaussianApprox d (θ φ).1 (θ φ).2))) +
        ((∑ i : Fin d, (ε i) ^ 2) / 2 - (d : ℝ) / 2) := by
    ext φ
    linarith [logWeight_diagGaussian_sub_closedFormEntropy p (θ φ).1 (hσ φ) ε]
  rw [hfun, fderiv_add_const]

/-- **Equivalence of naïve and closed-form-entropy gradients (diagonal Gaussian)**:
on any real Hilbert space $H$, the naïve reparameterized gradient estimator coincides pointwise
with the closed-form-entropy gradient estimator. -/
theorem gradient_logWeight_diagGaussian_eq_gradient_closedFormEntropy {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (d : ℕ)
    (p : (Fin d → ℝ) → ℝ) (θ : H → (Fin d → ℝ) × (Fin d → ℝ)) (hσ : ∀ φ i, 0 < (θ φ).2 i)
    (φ₀ : H) (ε : Fin d → ℝ) :
    gradient
        (fun φ ↦ logWeight p (fun η ↦ diagGaussianApproxDensity d η.1 η.2)
          (fun η ↦ diagGaussianReparam d η.1 η.2) (θ φ) ε) φ₀ =
      gradient
        (fun φ ↦ Real.log (p (diagGaussianReparam d (θ φ).1 (θ φ).2 ε)) +
          (-∫ z, Real.log (diagGaussianApproxDensity d (θ φ).1 (θ φ).2 z)
            ∂(diagGaussianApprox d (θ φ).1 (θ φ).2))) φ₀ := by
  simp only [gradient, fderiv_logWeight_diagGaussian_eq_fderiv_closedFormEntropy d p θ hσ]

/-- **Constant offset for $n$-sample diagonal Gaussian SAA ELBO**: for $n \ge 1$ and $\sigma_i > 0$,
the naïve SAA objective differs from the closed-form-entropy SAA objective by a constant depending
only on the noise batch $\boldsymbol{\epsilon}$. -/
theorem diagGaussianSaaElbo_sub_closedFormEntropy {d n : ℕ} (hn : 0 < n) (p : (Fin d → ℝ) → ℝ)
    (ε : Fin n → (Fin d → ℝ)) (μ : Fin d → ℝ) {σ : Fin d → ℝ} (hσ : ∀ i, 0 < σ i) :
    diagGaussianSaaElbo d p ε (μ, σ) -
      ((n : ℝ)⁻¹ * (∑ i : Fin n, Real.log (p (diagGaussianReparam d μ σ (ε i)))) +
        (-∫ z, Real.log (diagGaussianApproxDensity d μ σ z) ∂(diagGaussianApprox d μ σ))) =
      (n : ℝ)⁻¹ * (∑ i : Fin n, (∑ j : Fin d, (ε i j) ^ 2) / 2) - (d : ℝ) / 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [diagGaussianSaaElbo_apply]
  have hterm : ∀ i : Fin n,
      Real.log (p (diagGaussianReparam d μ σ (ε i))) -
          Real.log (diagGaussianApproxDensity d μ σ (diagGaussianReparam d μ σ (ε i))) =
        Real.log (p (diagGaussianReparam d μ σ (ε i))) +
          (-∫ z, Real.log (diagGaussianApproxDensity d μ σ z) ∂(diagGaussianApprox d μ σ)) +
          ((∑ j : Fin d, (ε i j) ^ 2) / 2 - (d : ℝ) / 2) := fun i ↦ by
    have h := logWeight_diagGaussian_sub_closedFormEntropy p μ hσ (ε i)
    simp only [logWeight_apply] at h
    linarith
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn0]
  ring

/-- **$n$-sample diagonal Gaussian SAA Fréchet derivative equivalence**: for $n \ge 1$, the Fréchet
derivative of the naïve diagonal Gaussian SAA ELBO equals that of the closed-form-entropy SAA
objective. -/
theorem fderiv_diagGaussianSaaElbo_eq_fderiv_closedFormEntropy {Φ : Type*}
    [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] (d : ℕ) {n : ℕ} (hn : 0 < n)
    (p : (Fin d → ℝ) → ℝ) (ε : Fin n → (Fin d → ℝ))
    (θ : Φ → (Fin d → ℝ) × (Fin d → ℝ)) (hσ : ∀ φ i, 0 < (θ φ).2 i) (φ₀ : Φ) :
    fderiv ℝ (fun φ ↦ diagGaussianSaaElbo d p ε (θ φ)) φ₀ =
      fderiv ℝ
        (fun φ ↦ (n : ℝ)⁻¹ *
            (∑ i : Fin n, Real.log (p (diagGaussianReparam d (θ φ).1 (θ φ).2 (ε i)))) +
          (-∫ z, Real.log (diagGaussianApproxDensity d (θ φ).1 (θ φ).2 z)
            ∂(diagGaussianApprox d (θ φ).1 (θ φ).2))) φ₀ := by
  have hfun :
      (fun φ ↦ diagGaussianSaaElbo d p ε (θ φ)) =
      fun φ ↦ ((n : ℝ)⁻¹ *
          (∑ i : Fin n, Real.log (p (diagGaussianReparam d (θ φ).1 (θ φ).2 (ε i)))) +
        (-∫ z, Real.log (diagGaussianApproxDensity d (θ φ).1 (θ φ).2 z)
          ∂(diagGaussianApprox d (θ φ).1 (θ φ).2))) +
        ((n : ℝ)⁻¹ * (∑ i : Fin n, (∑ j : Fin d, (ε i j) ^ 2) / 2) - (d : ℝ) / 2) := by
    ext φ
    linarith [diagGaussianSaaElbo_sub_closedFormEntropy hn p ε (θ φ).1 (hσ φ)]
  rw [hfun, fderiv_add_const]

/-- **$n$-sample diagonal Gaussian SAA gradient equivalence**: for $n \ge 1$ on any real Hilbert
space $H$, the gradient of the naïve diagonal Gaussian SAA ELBO equals the gradient of the
closed-form-entropy SAA objective. -/
theorem gradient_diagGaussianSaaElbo_eq_gradient_closedFormEntropy {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (d : ℕ) {n : ℕ} (hn : 0 < n)
    (p : (Fin d → ℝ) → ℝ) (ε : Fin n → (Fin d → ℝ))
    (θ : H → (Fin d → ℝ) × (Fin d → ℝ)) (hσ : ∀ φ i, 0 < (θ φ).2 i) (φ₀ : H) :
    gradient (fun φ ↦ diagGaussianSaaElbo d p ε (θ φ)) φ₀ =
      gradient
        (fun φ ↦ (n : ℝ)⁻¹ *
            (∑ i : Fin n, Real.log (p (diagGaussianReparam d (θ φ).1 (θ φ).2 (ε i)))) +
          (-∫ z, Real.log (diagGaussianApproxDensity d (θ φ).1 (θ φ).2 z)
            ∂(diagGaussianApprox d (θ φ).1 (θ φ).2))) φ₀ := by
  simp only [gradient, fderiv_diagGaussianSaaElbo_eq_fderiv_closedFormEntropy d hn p ε θ hσ]

/-- **$n$-sample diagonal Gaussian SAA Fréchet derivative equivalence under the unconstrained
`softplus` parameterization**: instantiates `fderiv_diagGaussianSaaElbo_eq_fderiv_closedFormEntropy`
on `φ = (μ, σRaw) ↦ (φ.1, fun i ↦ Real.softplus (φ.2 i))` via `Real.softplus_pos`. -/
theorem fderiv_diagGaussianSaaElbo_softplus_eq_fderiv_closedFormEntropy (d : ℕ) {n : ℕ}
    (hn : 0 < n) (p : (Fin d → ℝ) → ℝ) (ε : Fin n → (Fin d → ℝ))
    (φ₀ : (Fin d → ℝ) × (Fin d → ℝ)) :
    let θ : (Fin d → ℝ) × (Fin d → ℝ) → (Fin d → ℝ) × (Fin d → ℝ) :=
      fun φ ↦ (φ.1, fun i ↦ Real.softplus (φ.2 i))
    fderiv ℝ (fun φ ↦ diagGaussianSaaElbo d p ε (θ φ)) φ₀ =
      fderiv ℝ
        (fun φ ↦ (n : ℝ)⁻¹ *
            (∑ i : Fin n, Real.log (p (diagGaussianReparam d (θ φ).1 (θ φ).2 (ε i)))) +
          (-∫ z, Real.log (diagGaussianApproxDensity d (θ φ).1 (θ φ).2 z)
            ∂(diagGaussianApprox d (θ φ).1 (θ φ).2))) φ₀ :=
  fderiv_diagGaussianSaaElbo_eq_fderiv_closedFormEntropy d hn p ε
    (fun φ ↦ (φ.1, fun i ↦ Real.softplus (φ.2 i)))
    (fun φ i ↦ Real.softplus_pos (φ.2 i)) φ₀

/-- **Single-sample diagonal Gaussian gradient equivalence under the unconstrained `softplus`
parameterization**: instantiates `gradient_logWeight_diagGaussian_eq_gradient_closedFormEntropy` on
the $L^2$ product Hilbert space `WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))`.
-/
theorem gradient_logWeight_diagGaussian_softplus_eq_gradient_closedFormEntropy (d : ℕ)
    (p : (Fin d → ℝ) → ℝ)
    (φ₀ : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) (ε : Fin d → ℝ) :
    let θ : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
        (Fin d → ℝ) × (Fin d → ℝ) :=
      fun φ ↦ (φ.ofLp.1.ofLp, fun i ↦ Real.softplus (φ.ofLp.2 i))
    gradient
        (fun φ ↦ logWeight p (fun η ↦ diagGaussianApproxDensity d η.1 η.2)
          (fun η ↦ diagGaussianReparam d η.1 η.2) (θ φ) ε) φ₀ =
      gradient
        (fun φ ↦ Real.log (p (diagGaussianReparam d (θ φ).1 (θ φ).2 ε)) +
          (-∫ z, Real.log (diagGaussianApproxDensity d (θ φ).1 (θ φ).2 z)
            ∂(diagGaussianApprox d (θ φ).1 (θ φ).2))) φ₀ :=
  gradient_logWeight_diagGaussian_eq_gradient_closedFormEntropy d p
    (fun φ ↦ (φ.ofLp.1.ofLp, fun i ↦ Real.softplus (φ.ofLp.2 i)))
    (fun φ i ↦ Real.softplus_pos (φ.ofLp.2 i)) φ₀ ε

/-- **$n$-sample diagonal Gaussian SAA gradient equivalence under the unconstrained `softplus`
parameterization**: instantiates `gradient_diagGaussianSaaElbo_eq_gradient_closedFormEntropy` on the
$L^2$ product Hilbert space `WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))`. -/
theorem gradient_diagGaussianSaaElbo_softplus_eq_gradient_closedFormEntropy (d : ℕ) {n : ℕ}
    (hn : 0 < n) (p : (Fin d → ℝ) → ℝ) (ε : Fin n → (Fin d → ℝ))
    (φ₀ : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    let θ : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
        (Fin d → ℝ) × (Fin d → ℝ) :=
      fun φ ↦ (φ.ofLp.1.ofLp, fun i ↦ Real.softplus (φ.ofLp.2 i))
    gradient (fun φ ↦ diagGaussianSaaElbo d p ε (θ φ)) φ₀ =
      gradient
        (fun φ ↦ (n : ℝ)⁻¹ *
            (∑ i : Fin n, Real.log (p (diagGaussianReparam d (θ φ).1 (θ φ).2 (ε i)))) +
          (-∫ z, Real.log (diagGaussianApproxDensity d (θ φ).1 (θ φ).2 z)
            ∂(diagGaussianApprox d (θ φ).1 (θ φ).2))) φ₀ :=
  gradient_diagGaussianSaaElbo_eq_gradient_closedFormEntropy d hn p ε
    (fun φ ↦ (φ.ofLp.1.ofLp, fun i ↦ Real.softplus (φ.ofLp.2 i)))
    (fun φ i ↦ Real.softplus_pos (φ.ofLp.2 i)) φ₀

end DiagonalGaussianFamily

section SoftplusCholeskyAndDenseSAA

open scoped Matrix.Norms.Elementwise

/-- Unconstrained `softplus` Cholesky parameterization (`experiments.tex`, line 6): maps raw
diagonal coordinates `diagRaw : Fin d → ℝ` and strict lower-triangular entries `strictLower` to a
lower-triangular positive-diagonal matrix $L \in \mathcal{L}_+^d$ with $L_{ii} =
\mathrm{softplus}(\mathrm{diagRaw}_i) > 0$, $L_{ij} = \mathrm{strictLower}_{ij}$ for $j < i$, and
$L_{ij} = 0$ for $i < j$. -/
def softplusCholesky (d : ℕ) (diagRaw : Fin d → ℝ)
    (strictLower : Matrix (Fin d) (Fin d) ℝ) : TauCeti.PosDiagLowerTriangular d :=
  ⟨Matrix.of fun i j ↦
      if i = j then Real.softplus (diagRaw i)
      else if j < i then strictLower i j
      else 0,
    by
      intro i j hij
      have hne : i ≠ j := ne_of_lt hij
      have hnot : ¬ j < i := not_lt_of_gt hij
      simp [hne, hnot],
    by
      intro i
      simpa using Real.softplus_pos (diagRaw i)⟩

@[simp, grind =]
theorem softplusCholesky_apply (d : ℕ) (diagRaw : Fin d → ℝ)
    (strictLower : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    (softplusCholesky d diagRaw strictLower).1 i j =
      if i = j then Real.softplus (diagRaw i)
      else if j < i then strictLower i j
      else 0 := by
  unfold softplusCholesky; rfl

@[grind =]
theorem softplusCholesky_diag (d : ℕ) (diagRaw : Fin d → ℝ)
    (strictLower : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    (softplusCholesky d diagRaw strictLower).1 i i = Real.softplus (diagRaw i) := by
  simp [softplusCholesky_apply]

@[grind =]
theorem softplusCholesky_below (d : ℕ) (diagRaw : Fin d → ℝ)
    (strictLower : Matrix (Fin d) (Fin d) ℝ) {i j : Fin d} (hij : j < i) :
    (softplusCholesky d diagRaw strictLower).1 i j = strictLower i j := by
  simp [softplusCholesky_apply, ne_of_gt hij, hij]

@[grind =]
theorem softplusCholesky_above (d : ℕ) (diagRaw : Fin d → ℝ)
    (strictLower : Matrix (Fin d) (Fin d) ℝ) {i j : Fin d} (hij : i < j) :
    (softplusCholesky d diagRaw strictLower).1 i j = 0 := by
  simp [softplusCholesky_apply, ne_of_lt hij, not_lt_of_gt hij]

/-- **Surjectivity of the `softplus` Cholesky parameterization**: every lower-triangular matrix
with strictly positive diagonal lies in the image of `softplusCholesky d`. -/
theorem softplusCholesky_surjective (d : ℕ) (L : TauCeti.PosDiagLowerTriangular d) :
    ∃ (diagRaw : Fin d → ℝ) (strictLower : Matrix (Fin d) (Fin d) ℝ),
      softplusCholesky d diagRaw strictLower = L := by
  have hex : ∀ i : Fin d, ∃ r : ℝ, Real.softplus r = L.1 i i := fun i ↦ by
    have hmem : L.1 i i ∈ Set.range Real.softplus := by
      rw [Real.range_softplus]
      exact L.2.2 i
    exact hmem
  choose diagRaw hdiag using hex
  refine ⟨diagRaw, L.1, ?_⟩
  apply Subtype.ext
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [softplusCholesky_above d diagRaw L.1 hij, L.2.1 hij]
  · rw [softplusCholesky_diag d diagRaw L.1 i, hdiag i]
  · rw [softplusCholesky_below d diagRaw L.1 hij]

private lemma contDiff_softplus : ContDiff ℝ ∞ Real.softplus := by
  have hfun : Real.softplus = fun x : ℝ ↦ Real.log (1 + Real.exp x) := funext Real.softplus_def
  rw [hfun]
  exact (contDiff_const.add Real.contDiff_exp).log fun x ↦ by linarith [Real.exp_pos x]

/-- **$C^\infty$ smoothness of the `softplus` Cholesky parameterization**: the underlying matrix
of `softplusCholesky d diagRaw strictLower` is smooth in `(diagRaw, strictLower)`. -/
theorem contDiff_softplusCholesky_coe (d : ℕ) :
    ContDiff ℝ ∞
      (fun p : (Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ ↦
        (softplusCholesky d p.1 p.2).1) := by
  refine contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ ?_
  simp_rw [softplusCholesky_apply]
  split_ifs
  · exact contDiff_softplus.comp ((contDiff_apply ℝ (fun _ ↦ ℝ) i).comp contDiff_fst)
  · exact (contDiff_apply ℝ (fun _ ↦ ℝ) j).comp
      ((contDiff_apply ℝ (fun _ ↦ Fin d → ℝ) i).comp contDiff_snd)
  · exact contDiff_const

/-- **Constant offset for $n$-sample dense-covariance Gaussian SAA ELBO**: for $n \ge 1$ and any
noise batch $\boldsymbol{\epsilon}$, the naïve SAA objective
$\hat{\mathcal{L}}_{\boldsymbol{\epsilon}}(\theta)$ differs from the closed-form-entropy SAA
estimator $\frac{1}{n} \sum_{i=1}^n \ln p(z_\theta(\epsilon_i)) + \mathbb{H}(q_\theta)$ by the
$\theta$-independent constant $\frac{1}{n} \sum_{i=1}^n \frac{1}{2}\|\epsilon_i\|^2 -
\frac{d}{2}$. -/
theorem gaussianSaaElbo_sub_closedFormEntropy (d : ℕ) {n : ℕ} (hn : 0 < n)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (ε : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d) × TauCeti.PosDiagLowerTriangular d) :
    gaussianSaaElbo d p ε θ -
      ((n : ℝ)⁻¹ * (∑ i : Fin n, Real.log (p (gaussianReparam d θ (ε i)))) +
        (-∫ z, Real.log (gaussianApproxDensity d θ z) ∂(gaussianApprox d θ))) =
      (n : ℝ)⁻¹ * (∑ i : Fin n, ‖ε i‖ ^ 2 / 2) - (d : ℝ) / 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [gaussianSaaElbo_apply]
  have hterm : ∀ i : Fin n,
      Real.log (p (gaussianReparam d θ (ε i))) -
          Real.log (gaussianApproxDensity d θ (gaussianReparam d θ (ε i))) =
        Real.log (p (gaussianReparam d θ (ε i))) +
          (-∫ z, Real.log (gaussianApproxDensity d θ z) ∂(gaussianApprox d θ)) +
          (‖ε i‖ ^ 2 / 2 - (d : ℝ) / 2) := fun i ↦ by
    rw [log_gaussianApproxDensity_reparam, gaussianApprox_entropy]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn0]
  ring

/-- **$n$-sample dense-covariance Gaussian SAA Fréchet derivative equivalence**: for $n \ge 1$ and
any parameterization $\theta : \Phi \to \mathbb{R}^d \times \mathcal{L}_+^d$ on a real normed space
$\Phi$, the Fréchet derivative of the naïve SAA objective equals that of the closed-form-entropy
SAA objective. -/
theorem fderiv_gaussianSaaElbo_eq_fderiv_closedFormEntropy {Φ : Type*}
    [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] (d : ℕ) {n : ℕ} (hn : 0 < n)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (ε : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : Φ → EuclideanSpace ℝ (Fin d) × TauCeti.PosDiagLowerTriangular d) (φ₀ : Φ) :
    fderiv ℝ (fun φ ↦ gaussianSaaElbo d p ε (θ φ)) φ₀ =
      fderiv ℝ
        (fun φ ↦ (n : ℝ)⁻¹ * (∑ i : Fin n, Real.log (p (gaussianReparam d (θ φ) (ε i)))) +
          (-∫ z, Real.log (gaussianApproxDensity d (θ φ) z) ∂(gaussianApprox d (θ φ)))) φ₀ := by
  have hfun :
      (fun φ ↦ gaussianSaaElbo d p ε (θ φ)) =
      fun φ ↦ ((n : ℝ)⁻¹ * (∑ i : Fin n, Real.log (p (gaussianReparam d (θ φ) (ε i)))) +
        (-∫ z, Real.log (gaussianApproxDensity d (θ φ) z) ∂(gaussianApprox d (θ φ)))) +
        ((n : ℝ)⁻¹ * (∑ i : Fin n, ‖ε i‖ ^ 2 / 2) - (d : ℝ) / 2) := by
    ext φ
    linarith [gaussianSaaElbo_sub_closedFormEntropy d hn p ε (θ φ)]
  rw [hfun, fderiv_add_const]

/-- **$n$-sample dense-covariance Gaussian SAA gradient equivalence**: for $n \ge 1$ and any
parameterization $\theta : H \to \mathbb{R}^d \times \mathcal{L}_+^d$ on a real Hilbert space $H$,
the gradient of the naïve SAA objective coincides pointwise with the gradient of the
closed-form-entropy SAA objective. -/
theorem gradient_gaussianSaaElbo_eq_gradient_closedFormEntropy {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (d : ℕ) {n : ℕ} (hn : 0 < n)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (ε : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : H → EuclideanSpace ℝ (Fin d) × TauCeti.PosDiagLowerTriangular d) (φ₀ : H) :
    gradient (fun φ ↦ gaussianSaaElbo d p ε (θ φ)) φ₀ =
      gradient
        (fun φ ↦ (n : ℝ)⁻¹ * (∑ i : Fin n, Real.log (p (gaussianReparam d (θ φ) (ε i)))) +
          (-∫ z, Real.log (gaussianApproxDensity d (θ φ) z) ∂(gaussianApprox d (θ φ)))) φ₀ := by
  simp only [gradient, fderiv_gaussianSaaElbo_eq_fderiv_closedFormEntropy d hn p ε θ]

/-- **$n$-sample SAA Fréchet derivative equivalence under the unconstrained `softplus` Cholesky
parameterization**: instantiates `fderiv_gaussianSaaElbo_eq_fderiv_closedFormEntropy` on the
unconstrained parameter space `EuclideanSpace ℝ (Fin d) × (Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ`.
-/
theorem fderiv_gaussianSaaElbo_softplus_eq_fderiv_closedFormEntropy (d : ℕ) {n : ℕ} (hn : 0 < n)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (ε : Fin n → EuclideanSpace ℝ (Fin d))
    (φ₀ : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ) :
    let θ : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ →
        EuclideanSpace ℝ (Fin d) × TauCeti.PosDiagLowerTriangular d :=
      fun φ ↦ (φ.1, softplusCholesky d φ.2.1 φ.2.2)
    fderiv ℝ (fun φ ↦ gaussianSaaElbo d p ε (θ φ)) φ₀ =
      fderiv ℝ
        (fun φ ↦ (n : ℝ)⁻¹ * (∑ i : Fin n, Real.log (p (gaussianReparam d (θ φ) (ε i)))) +
          (-∫ z, Real.log (gaussianApproxDensity d (θ φ) z) ∂(gaussianApprox d (θ φ)))) φ₀ :=
  fderiv_gaussianSaaElbo_eq_fderiv_closedFormEntropy d hn p ε
    (fun φ ↦ (φ.1, softplusCholesky d φ.2.1 φ.2.2)) φ₀

/-- **$n$-sample SAA gradient equivalence under the unconstrained `softplus` Cholesky
parameterization**: instantiates `gradient_gaussianSaaElbo_eq_gradient_closedFormEntropy` on the
$L^2$ product Hilbert space
`WithLp 2 (EuclideanSpace ℝ (Fin d) × WithLp 2 (EuclideanSpace ℝ (Fin d) ×`
`EuclideanSpace ℝ (Fin d × Fin d)))`. -/
theorem gradient_gaussianSaaElbo_softplus_eq_gradient_closedFormEntropy (d : ℕ) {n : ℕ}
    (hn : 0 < n) (p : EuclideanSpace ℝ (Fin d) → ℝ) (ε : Fin n → EuclideanSpace ℝ (Fin d))
    (φ₀ : WithLp 2 (EuclideanSpace ℝ (Fin d) ×
      WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d × Fin d)))) :
    let θ : WithLp 2 (EuclideanSpace ℝ (Fin d) ×
          WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d × Fin d))) →
        EuclideanSpace ℝ (Fin d) × TauCeti.PosDiagLowerTriangular d :=
      fun φ ↦ (φ.ofLp.1, softplusCholesky d φ.ofLp.2.ofLp.1.ofLp
        (Matrix.of fun i j ↦ φ.ofLp.2.ofLp.2 (i, j)))
    gradient (fun φ ↦ gaussianSaaElbo d p ε (θ φ)) φ₀ =
      gradient
        (fun φ ↦ (n : ℝ)⁻¹ * (∑ i : Fin n, Real.log (p (gaussianReparam d (θ φ) (ε i)))) +
          (-∫ z, Real.log (gaussianApproxDensity d (θ φ) z) ∂(gaussianApprox d (θ φ)))) φ₀ :=
  gradient_gaussianSaaElbo_eq_gradient_closedFormEntropy d hn p ε
    (fun φ ↦ (φ.ofLp.1, softplusCholesky d φ.ofLp.2.ofLp.1.ofLp
      (Matrix.of fun i j ↦ φ.ofLp.2.ofLp.2 (i, j))))
    φ₀

/-- **Unboundedness of the unconstrained `softplus`-Cholesky dense Gaussian SAA ELBO**: for
$1 \le n < d$ and everywhere positive target density $p$, bridging `softplusCholesky_surjective`
to `gaussianSaaElbo_unboundedAbove` yields arbitrarily large objective values on the unconstrained
parameter space. -/
theorem gaussianSaaElbo_softplus_unboundedAbove {d n : ℕ} (hn : 0 < n) (hnd : n < d)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : ∀ z, 0 < p z)
    (ε : Fin n → EuclideanSpace ℝ (Fin d)) (M : ℝ) :
    ∃ φ : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ,
      M < gaussianSaaElbo d p ε (φ.1, softplusCholesky d φ.2.1 φ.2.2) := by
  obtain ⟨⟨μ, L⟩, hM⟩ := gaussianSaaElbo_unboundedAbove hn hnd hp ε M
  obtain ⟨diagRaw, strictLower, rfl⟩ := softplusCholesky_surjective d L
  exact ⟨(μ, diagRaw, strictLower), hM⟩

/-- **Extended-real supremum of the unconstrained `softplus`-Cholesky dense Gaussian SAA ELBO**:
for $1 \le n < d$ and positive target density $p$,
$\sup_\varphi \hat{\mathcal{L}}_{\boldsymbol{\epsilon}}(\mu,
\mathrm{softplusCholesky}(\mathrm{diagRaw}, L_{\mathrm{strict}})) = \infty$. -/
theorem iSup_ereal_gaussianSaaElbo_softplus_eq_top {d n : ℕ} (hn : 0 < n) (hnd : n < d)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : ∀ z, 0 < p z)
    (ε : Fin n → EuclideanSpace ℝ (Fin d)) :
    (⨆ φ : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ,
      (gaussianSaaElbo d p ε (φ.1, softplusCholesky d φ.2.1 φ.2.2) : EReal)) = ⊤ := by
  have hsurj : Function.Surjective
      (fun φ : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ ↦
        (φ.1, softplusCholesky d φ.2.1 φ.2.2)) := by
    rintro ⟨μ, L⟩
    obtain ⟨diagRaw, strictLower, rfl⟩ := softplusCholesky_surjective d L
    exact ⟨(μ, diagRaw, strictLower), rfl⟩
  rw [hsurj.iSup_comp (fun θ ↦ (gaussianSaaElbo d p ε θ : EReal))]
  exact iSup_ereal_gaussianSaaElbo_eq_top hn hnd hp ε

end SoftplusCholeskyAndDenseSAA

end Papers.arxiv_2304_06803
