module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. K. Anakha, V. M. Chacko, "Type I-Type II
   Mixture Censoring Scheme for Lifetime Data Analysis", arXiv:2308.11660 (v1),
   https://arxiv.org/abs/2308.11660, DOI: https://doi.org/10.1080/03610918.2025.2531153.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2308_11660.MaximumLikelihood
public import TauCeti.Probability.Distributions.Gamma.Basic

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gamma Priors and Joint Posterior Measure under T1–T2 Mixture Censoring

Formalizes the independent Gamma prior specification and joint Bayes posterior distribution of
Section 6 of K. K. Anakha and V. M. Chacko, *Type I-Type II Mixture Censoring Scheme for
Lifetime Data Analysis* (`arXiv:2308.11660v1`, `mixture.tex:269-293`, Eqs. (7)–(8)):

1. **Independent Gamma priors and joint prior kernel** (§6, Eq. (7), `mixture.tex:270-285`):
   - Domain-guarded Gamma prior kernels `gammaPriorKernel α β θ` ($\theta \ge 0$) and joint prior
     kernel `weibullJointPriorKernel α₁ β₁ α₂ β₂ γ δ` ($\gamma, \delta \ge 0$), bridged directly
     to Mathlib's `ProbabilityTheory.gammaPDFReal` and `(gammaMeasure α₁ β₁).prod
     (gammaMeasure α₂ β₂)` (`gammaMeasure_prod_gammaMeasure_eq_withDensity`).
2. **Joint posterior kernel, normalization, and integrability**
   (§6, Eq. (8), `mixture.tex:286-293`):
   - Domain-guarded joint posterior kernel `weibullJointPosteriorKernel` ($\gamma, \delta > 0$)
     and Bayes factorization `weibullCensoredLikelihood_mul_jointPriorKernel_eq`.
   - Finite-moment and finite-MGF integrability bounds (`0 < ∫⁻ < ⊤`) proving that
     `weibullJointPosteriorMeasure` (defined via `ProbabilityTheory.normalizedDensityMeasure`) is a
     true probability measure (`isProbabilityMeasure_weibullJointPosteriorMeasure`), identifying it
     with the Bayes posterior of the product Gamma prior under `weibullCensoredLikelihood`
     (`weibullJointPosteriorMeasure_eq_bayes_prior`), and establishing Bochner integrability of
     coordinate moments and exponential functions for squared-error and LINEX Bayes estimation.

## Main declarations

- `Papers.arxiv_2308_11660.gammaPriorKernel`,
  `Papers.arxiv_2308_11660.weibullJointPriorKernel`,
  `Papers.arxiv_2308_11660.gammaMeasure_prod_gammaMeasure_eq_withDensity`
- `Papers.arxiv_2308_11660.weibullJointPosteriorKernel`,
  `Papers.arxiv_2308_11660.weibullCensoredLikelihood_mul_jointPriorKernel_eq`,
  `Papers.arxiv_2308_11660.weibullJointPosteriorMeasure`,
  `Papers.arxiv_2308_11660.isProbabilityMeasure_weibullJointPosteriorMeasure`,
  `Papers.arxiv_2308_11660.ae_pos_weibullJointPosteriorMeasure`,
  `Papers.arxiv_2308_11660.weibullJointPosteriorMeasure_eq_bayes_prior`
- `Papers.arxiv_2308_11660.integrable_fst_weibullJointPosteriorMeasure`,
  `Papers.arxiv_2308_11660.integrable_sq_fst_weibullJointPosteriorMeasure`,
  `Papers.arxiv_2308_11660.integrable_exp_mul_fst_weibullJointPosteriorMeasure`,
  `Papers.arxiv_2308_11660.integrable_snd_weibullJointPosteriorMeasure`,
  `Papers.arxiv_2308_11660.integrable_sq_snd_weibullJointPosteriorMeasure`,
  `Papers.arxiv_2308_11660.integrable_exp_mul_snd_weibullJointPosteriorMeasure`

## Source correspondence

- `mixture.tex:274, 277, 283` (Eq. (7), independent Gamma priors and joint prior):
  `gammaPriorKernel`, `weibullJointPriorKernel`, `weibullJointPriorKernel_eq_mul`,
  `gammaPDFReal_eq_const_mul_gammaPriorKernel`, `gammaPDFReal_mul_gammaPDFReal_eq_priorKernel`,
  `gammaMeasure_prod_gammaMeasure_eq_withDensity`.
- `mixture.tex:288-292` (Eq. (8), joint posterior density kernel and Bayes theorem):
  `weibullJointPosteriorKernel`, `weibullCensoredLikelihood_mul_jointPriorKernel_eq`,
  `weibullJointPosteriorMeasure`, `lintegral_weibullJointPosteriorKernel_pos_and_lt_top`,
  `isProbabilityMeasure_weibullJointPosteriorMeasure`, `ae_pos_weibullJointPosteriorMeasure`,
  `weibullJointPosteriorMeasure_eq_bayes_prior`.
-/

public section

namespace Papers.arxiv_2308_11660

open Filter Finset Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal

/-! ### 1. Independent Gamma Priors and Joint Prior Kernel -/

section GammaPriors

/-- Unnormalized Gamma prior kernel $\pi(\theta) = \theta^{\alpha - 1} e^{-\beta \theta}$ for
$\theta \ge 0$, vanishing for $\theta < 0$ (`mixture.tex:274, 277`). -/
@[expose] noncomputable def gammaPriorKernel (α β θ : ℝ) : ℝ :=
  if 0 ≤ θ then θ ^ (α - 1) * Real.exp (-β * θ) else 0

/-- Definitional expansion of `gammaPriorKernel`. -/
theorem gammaPriorKernel_def (α β θ : ℝ) :
    gammaPriorKernel α β θ = if 0 ≤ θ then θ ^ (α - 1) * Real.exp (-β * θ) else 0 := rfl

/-- Evaluation of `gammaPriorKernel` for $\theta \ge 0$. -/
theorem gammaPriorKernel_of_nonneg (α β : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    gammaPriorKernel α β θ = θ ^ (α - 1) * Real.exp (-β * θ) :=
  ite_eq_left hθ

/-- `gammaPriorKernel` vanishes for $\theta < 0$. -/
theorem gammaPriorKernel_of_neg (α β : ℝ) {θ : ℝ} (hθ : θ < 0) :
    gammaPriorKernel α β θ = 0 :=
  ite_eq_right (not_le.mpr hθ)

/-- `gammaPriorKernel` is nonnegative everywhere. -/
theorem gammaPriorKernel_nonneg (α β θ : ℝ) : 0 ≤ gammaPriorKernel α β θ := by
  rw [gammaPriorKernel_def]
  split_ifs with hθ
  · exact mul_nonneg (Real.rpow_nonneg hθ _) (Real.exp_pos _).le
  · exact le_rfl

/-- `gammaPriorKernel` is strictly positive for $\theta > 0$. -/
theorem gammaPriorKernel_pos (α β : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    0 < gammaPriorKernel α β θ := by
  rw [gammaPriorKernel_of_nonneg α β hθ.le]
  exact mul_pos (Real.rpow_pos_of_pos hθ _) (Real.exp_pos _)

/-- Measurability of `gammaPriorKernel α β`. -/
@[fun_prop]
theorem measurable_gammaPriorKernel (α β : ℝ) : Measurable (gammaPriorKernel α β) := by
  refine Measurable.ite measurableSet_Ici ?_ measurable_const
  exact (measurable_id.pow_const _).mul ((measurable_const_mul (-β)).exp)

/-- For all $\theta \in \mathbb{R}$, Mathlib's normalized `ProbabilityTheory.gammaPDFReal α β θ`
equals the normalizing constant $\frac{\beta^\alpha}{\Gamma(\alpha)}$ times
`gammaPriorKernel α β θ`. -/
theorem gammaPDFReal_eq_const_mul_gammaPriorKernel (α β θ : ℝ) :
    gammaPDFReal α β θ = (β ^ α / Real.Gamma α) * gammaPriorKernel α β θ := by
  by_cases hθ : 0 ≤ θ
  · rw [gammaPDFReal, ite_eq_left hθ, gammaPriorKernel_of_nonneg α β hθ]
    have hexp : Real.exp (-(β * θ)) = Real.exp (-β * θ) := by congr 1; ring
    rw [hexp]
    ring
  · rw [gammaPDFReal, ite_eq_right hθ, gammaPriorKernel_of_neg α β (not_le.mp hθ), mul_zero]

/-- **Equation (7) (`mixture.tex:283`)**: the joint prior kernel of $(\gamma, \delta)$ under
independent $\mathrm{Gamma}(\alpha_1, \beta_1)$ and $\mathrm{Gamma}(\alpha_2, \beta_2)$ priors:
$\pi(\gamma, \delta) = \gamma^{\alpha_1 - 1} \delta^{\alpha_2 - 1}
e^{-\beta_1 \gamma - \beta_2 \delta}$ for $\gamma, \delta \ge 0$, vanishing elsewhere. -/
@[expose] noncomputable def weibullJointPriorKernel (α₁ β₁ α₂ β₂ γ δ : ℝ) : ℝ :=
  if 0 ≤ γ ∧ 0 ≤ δ then
    γ ^ (α₁ - 1) * δ ^ (α₂ - 1) * Real.exp (-β₁ * γ - β₂ * δ)
  else 0

/-- Definitional expansion of `weibullJointPriorKernel`. -/
theorem weibullJointPriorKernel_def (α₁ β₁ α₂ β₂ γ δ : ℝ) :
    weibullJointPriorKernel α₁ β₁ α₂ β₂ γ δ =
      if 0 ≤ γ ∧ 0 ≤ δ then
        γ ^ (α₁ - 1) * δ ^ (α₂ - 1) * Real.exp (-β₁ * γ - β₂ * δ)
      else 0 := rfl

/-- Evaluation of `weibullJointPriorKernel` for $\gamma, \delta \ge 0$. -/
theorem weibullJointPriorKernel_of_nonneg (α₁ β₁ α₂ β₂ : ℝ) {γ δ : ℝ}
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) :
    weibullJointPriorKernel α₁ β₁ α₂ β₂ γ δ =
      γ ^ (α₁ - 1) * δ ^ (α₂ - 1) * Real.exp (-β₁ * γ - β₂ * δ) :=
  ite_eq_left ⟨hγ, hδ⟩

/-- `weibullJointPriorKernel` is nonnegative everywhere on $\mathbb{R}^2$. -/
theorem weibullJointPriorKernel_nonneg (α₁ β₁ α₂ β₂ γ δ : ℝ) :
    0 ≤ weibullJointPriorKernel α₁ β₁ α₂ β₂ γ δ := by
  rw [weibullJointPriorKernel_def]
  split_ifs with h
  · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg h.1 _) (Real.rpow_nonneg h.2 _))
      (Real.exp_pos _).le
  · exact le_rfl

/-- The joint prior kernel factors everywhere as the product of the independent marginal Gamma
prior kernels $\pi_1(\gamma)$ and $\pi_2(\delta)$ (`mixture.tex:274-284`). -/
theorem weibullJointPriorKernel_eq_mul (α₁ β₁ α₂ β₂ γ δ : ℝ) :
    weibullJointPriorKernel α₁ β₁ α₂ β₂ γ δ =
      gammaPriorKernel α₁ β₁ γ * gammaPriorKernel α₂ β₂ δ := by
  by_cases hγ : 0 ≤ γ
  · by_cases hδ : 0 ≤ δ
    · rw [weibullJointPriorKernel_of_nonneg α₁ β₁ α₂ β₂ hγ hδ,
        gammaPriorKernel_of_nonneg α₁ β₁ hγ, gammaPriorKernel_of_nonneg α₂ β₂ hδ]
      have hexp : Real.exp (-β₁ * γ - β₂ * δ) =
          Real.exp (-β₁ * γ) * Real.exp (-β₂ * δ) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp]
      ring
    · have hnot : ¬ (0 ≤ γ ∧ 0 ≤ δ) := fun h ↦ hδ h.2
      rw [weibullJointPriorKernel_def, ite_eq_right hnot,
        gammaPriorKernel_of_neg α₂ β₂ (not_le.mp hδ), mul_zero]
  · have hnot : ¬ (0 ≤ γ ∧ 0 ≤ δ) := fun h ↦ hγ h.1
    rw [weibullJointPriorKernel_def, ite_eq_right hnot,
      gammaPriorKernel_of_neg α₁ β₁ (not_le.mp hγ), zero_mul]

/-- Joint measurability of `weibullJointPriorKernel` on $\mathbb{R} \times \mathbb{R}$. -/
@[fun_prop]
theorem measurable_weibullJointPriorKernel (α₁ β₁ α₂ β₂ : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ weibullJointPriorKernel α₁ β₁ α₂ β₂ p.1 p.2) := by
  simp_rw [weibullJointPriorKernel_eq_mul]
  exact ((measurable_gammaPriorKernel α₁ β₁).comp measurable_fst).mul
    ((measurable_gammaPriorKernel α₂ β₂).comp measurable_snd)

/-- For all $\gamma, \delta \in \mathbb{R}$, the product of the normalized Mathlib Gamma densities
`gammaPDFReal α₁ β₁ γ * gammaPDFReal α₂ β₂ δ` is proportional to `weibullJointPriorKernel`. -/
theorem gammaPDFReal_mul_gammaPDFReal_eq_priorKernel (α₁ β₁ α₂ β₂ γ δ : ℝ) :
    gammaPDFReal α₁ β₁ γ * gammaPDFReal α₂ β₂ δ =
      (β₁ ^ α₁ / Real.Gamma α₁) * (β₂ ^ α₂ / Real.Gamma α₂) *
        weibullJointPriorKernel α₁ β₁ α₂ β₂ γ δ := by
  rw [gammaPDFReal_eq_const_mul_gammaPriorKernel α₁ β₁ γ,
    gammaPDFReal_eq_const_mul_gammaPriorKernel α₂ β₂ δ,
    weibullJointPriorKernel_eq_mul]
  ring

/-- The product Gamma prior measure `(gammaMeasure α₁ β₁).prod (gammaMeasure α₂ β₂)` equals
Lebesgue measure on $\mathbb{R}^2$ weighted by `gammaPDFReal α₁ β₁ γ * gammaPDFReal α₂ β₂ δ`. -/
theorem gammaMeasure_prod_gammaMeasure_eq_withDensity {α₁ β₁ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (α₂ β₂ : ℝ) :
    (gammaMeasure α₁ β₁).prod (gammaMeasure α₂ β₂) =
      (volume : Measure (ℝ × ℝ)).withDensity (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (gammaPDFReal α₁ β₁ p.1 * gammaPDFReal α₂ β₂ p.2)) := by
  rw [gammaMeasure_eq_withDensity_ofReal, gammaMeasure_eq_withDensity_ofReal,
    prod_withDensity (measurable_gammaPDFReal α₁ β₁).ennreal_ofReal
      (measurable_gammaPDFReal α₂ β₂).ennreal_ofReal,
    ← Measure.volume_eq_prod]
  congr 1
  funext p
  exact (ENNReal.ofReal_mul (gammaPDFReal_nonneg hα₁ hβ₁ p.1)).symm

end GammaPriors

/-! ### 2. Joint Posterior Kernel, Measure Normalization, and Integrability -/

section JointPosterior

private lemma measurable_weibullQ (n w : ℕ) (x : Fin w → ℝ) (U : ℝ) :
    Measurable (weibullQ n w x U) := by
  have h : weibullQ n w x U = fun γ : ℝ ↦ (∑ i : Fin w, x i ^ γ) + (n - w : ℕ) * U ^ γ :=
    funext (weibullQ_def n w x U)
  rw [h]
  exact (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.pow measurable_id).add
    (measurable_const.mul (measurable_const.pow measurable_id))

/-- **Equation (8) (`mixture.tex:291`)**: the joint posterior density kernel of $(\gamma, \delta)$
given the T1–T2 censored data, supported on $\gamma, \delta > 0$:
$\pi(\gamma, \delta \mid \underline{X}) =
\gamma^{\alpha_1 + w - 1} \delta^{\alpha_2 + w - 1} \left(\prod_{i=1}^w x_i^{\gamma - 1}\right)
\exp\left(-\delta \left[\beta_2 + \sum_{i=1}^w x_i^\gamma + (n - w) U^\gamma\right] -
\beta_1 \gamma\right)$. -/
@[expose] noncomputable def weibullJointPosteriorKernel (n w : ℕ) (x : Fin w → ℝ) (U : ℝ)
    (α₁ β₁ α₂ β₂ γ δ : ℝ) : ℝ :=
  if 0 < γ ∧ 0 < δ then
    γ ^ (α₁ + (w : ℝ) - 1) * δ ^ (α₂ + (w : ℝ) - 1) * (∏ i : Fin w, x i ^ (γ - 1)) *
      Real.exp (-δ * (β₂ + weibullQ n w x U γ) - β₁ * γ)
  else 0

/-- Definitional expansion of `weibullJointPosteriorKernel`. -/
theorem weibullJointPosteriorKernel_def (n w : ℕ) (x : Fin w → ℝ) (U : ℝ)
    (α₁ β₁ α₂ β₂ γ δ : ℝ) :
    weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂ γ δ =
      if 0 < γ ∧ 0 < δ then
        γ ^ (α₁ + (w : ℝ) - 1) * δ ^ (α₂ + (w : ℝ) - 1) * (∏ i : Fin w, x i ^ (γ - 1)) *
          Real.exp (-δ * (β₂ + weibullQ n w x U γ) - β₁ * γ)
      else 0 := rfl

/-- Evaluation of `weibullJointPosteriorKernel` on $\gamma, \delta > 0$. -/
theorem weibullJointPosteriorKernel_of_pos (n w : ℕ) (x : Fin w → ℝ) (U : ℝ)
    (α₁ β₁ α₂ β₂ : ℝ) {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂ γ δ =
      γ ^ (α₁ + (w : ℝ) - 1) * δ ^ (α₂ + (w : ℝ) - 1) * (∏ i : Fin w, x i ^ (γ - 1)) *
        Real.exp (-δ * (β₂ + weibullQ n w x U γ) - β₁ * γ) :=
  ite_eq_left ⟨hγ, hδ⟩

/-- `weibullJointPosteriorKernel` vanishes outside $(0, \infty) \times (0, \infty)$. -/
theorem weibullJointPosteriorKernel_of_not_pos (n w : ℕ) (x : Fin w → ℝ) (U : ℝ)
    (α₁ β₁ α₂ β₂ : ℝ) {γ δ : ℝ} (h : ¬ (0 < γ ∧ 0 < δ)) :
    weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂ γ δ = 0 :=
  ite_eq_right h

/-- Nonnegativity of `weibullJointPosteriorKernel` when $x_i > 0$. -/
theorem weibullJointPosteriorKernel_nonneg (n w : ℕ) {x : Fin w → ℝ} (hx : ∀ i, 0 < x i)
    (U α₁ β₁ α₂ β₂ γ δ : ℝ) :
    0 ≤ weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂ γ δ := by
  rw [weibullJointPosteriorKernel_def]
  split_ifs with h
  · have hprod : 0 ≤ ∏ i : Fin w, x i ^ (γ - 1) :=
      Finset.prod_nonneg fun i _ ↦ (Real.rpow_pos_of_pos (hx i) _).le
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos h.1 _).le (Real.rpow_pos_of_pos h.2 _).le)
        hprod)
      (Real.exp_pos _).le
  · exact le_rfl

/-- Strict positivity of `weibullJointPosteriorKernel` for $\gamma, \delta > 0$ and $x_i > 0$. -/
theorem weibullJointPosteriorKernel_pos (n w : ℕ) {x : Fin w → ℝ} (hx : ∀ i, 0 < x i)
    (U α₁ β₁ α₂ β₂ : ℝ) {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    0 < weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂ γ δ := by
  rw [weibullJointPosteriorKernel_of_pos n w x U α₁ β₁ α₂ β₂ hγ hδ]
  have hprod : 0 < ∏ i : Fin w, x i ^ (γ - 1) :=
    Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hx i) _
  exact mul_pos
    (mul_pos (mul_pos (Real.rpow_pos_of_pos hγ _) (Real.rpow_pos_of_pos hδ _)) hprod)
    (Real.exp_pos _)

/-- Joint measurability of `weibullJointPosteriorKernel` on $\mathbb{R} \times \mathbb{R}$. -/
@[fun_prop]
theorem measurable_weibullJointPosteriorKernel (n w : ℕ) (x : Fin w → ℝ) (U α₁ β₁ α₂ β₂ : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂ p.1 p.2) := by
  have hS : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd)
  have hprod : Measurable (fun p : ℝ × ℝ ↦ ∏ i : Fin w, x i ^ (p.1 - 1)) :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      measurable_const.pow (measurable_fst.sub measurable_const)
  have hQ : Measurable (fun p : ℝ × ℝ ↦ weibullQ n w x U p.1) :=
    (measurable_weibullQ n w x U).comp measurable_fst
  refine Measurable.ite hS ?_ measurable_const
  exact (((measurable_fst.pow measurable_const).mul (measurable_snd.pow measurable_const)).mul
    hprod).mul (((measurable_snd.neg.mul (measurable_const.add hQ)).sub
      (measurable_const.mul measurable_fst)).exp)

/-- **Bayes Theorem posterior kernel factorization (Eq. (8), `mixture.tex:288-292`)**:
for $\gamma, \delta, x_i, U > 0$, the product of the T1–T2 censored likelihood
`weibullCensoredLikelihood` and the joint prior kernel `weibullJointPriorKernel` equals
`weibullJointPosteriorKernel`. -/
theorem weibullCensoredLikelihood_mul_jointPriorKernel_eq {n w : ℕ} {x : Fin w → ℝ}
    {U : ℝ} (α₁ β₁ α₂ β₂ : ℝ) {γ δ : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hx : ∀ i, 0 < x i) (hU : 0 < U) :
    weibullCensoredLikelihood n w x U γ δ * weibullJointPriorKernel α₁ β₁ α₂ β₂ γ δ =
      weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂ γ δ := by
  rw [weibullCensoredLikelihood_eq hγ hδ hx hU,
    weibullJointPriorKernel_of_nonneg α₁ β₁ α₂ β₂ hγ.le hδ.le,
    weibullJointPosteriorKernel_of_pos n w x U α₁ β₁ α₂ β₂ hγ hδ, weibullQ_def]
  have hγ_pow : γ ^ w * γ ^ (α₁ - 1) = γ ^ (α₁ + (w : ℝ) - 1) := by
    rw [← Real.rpow_natCast γ w, ← Real.rpow_add hγ]
    congr 1
    ring
  have hδ_pow : δ ^ w * δ ^ (α₂ - 1) = δ ^ (α₂ + (w : ℝ) - 1) := by
    rw [← Real.rpow_natCast δ w, ← Real.rpow_add hδ]
    congr 1
    ring
  calc γ ^ w * δ ^ w * (∏ i : Fin w, x i ^ (γ - 1)) *
        Real.exp (-δ * (∑ i : Fin w, x i ^ γ) - δ * (n - w : ℕ) * U ^ γ) *
        (γ ^ (α₁ - 1) * δ ^ (α₂ - 1) * Real.exp (-β₁ * γ - β₂ * δ))
      = (γ ^ w * γ ^ (α₁ - 1)) * (δ ^ w * δ ^ (α₂ - 1)) * (∏ i : Fin w, x i ^ (γ - 1)) *
          (Real.exp (-δ * (∑ i : Fin w, x i ^ γ) - δ * (n - w : ℕ) * U ^ γ) *
            Real.exp (-β₁ * γ - β₂ * δ)) := by ring
    _ = γ ^ (α₁ + (w : ℝ) - 1) * δ ^ (α₂ + (w : ℝ) - 1) * (∏ i : Fin w, x i ^ (γ - 1)) *
          Real.exp (-δ * (β₂ + ((∑ i : Fin w, x i ^ γ) + (n - w : ℕ) * U ^ γ)) - β₁ * γ) := by
        rw [hγ_pow, hδ_pow, ← Real.exp_add]
        congr 1
        ring

/-- **Joint posterior probability measure on $\mathbb{R} \times \mathbb{R}$** (Eq. (8),
`mixture.tex:291`), defined by normalizing `weibullJointPosteriorKernel` against Lebesgue measure
via `ProbabilityTheory.normalizedDensityMeasure`. -/
@[expose] noncomputable def weibullJointPosteriorMeasure (n w : ℕ) (x : Fin w → ℝ) (U : ℝ)
    (α₁ β₁ α₂ β₂ : ℝ) : Measure (ℝ × ℝ) :=
  normalizedDensityMeasure volume
    fun p : ℝ × ℝ ↦ ENNReal.ofReal (weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂ p.1 p.2)

/-- Definitional expansion of `weibullJointPosteriorMeasure`. -/
theorem weibullJointPosteriorMeasure_def (n w : ℕ) (x : Fin w → ℝ) (U : ℝ)
    (α₁ β₁ α₂ β₂ : ℝ) :
    weibullJointPosteriorMeasure n w x U α₁ β₁ α₂ β₂ =
      normalizedDensityMeasure volume
        fun p : ℝ × ℝ ↦ ENNReal.ofReal (weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂ p.1 p.2) :=
  rfl

private lemma weibullQ_nonneg (n w : ℕ) {x : Fin w → ℝ} (hx : ∀ i, 0 < x i)
    {U : ℝ} (hU : 0 ≤ U) (γ : ℝ) :
    0 ≤ weibullQ n w x U γ := by
  rw [weibullQ_def]
  exact add_nonneg (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hx i).le γ)
    (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hU γ))

private lemma lintegral_rpow_exp_neg_eq {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫⁻ t : ℝ, ENNReal.ofReal (if 0 < t then t ^ (a - 1) * Real.exp (-(r * t)) else 0)) =
      ENNReal.ofReal (Real.Gamma a / r ^ a) := by
  have hconst_pos : 0 < r ^ a / Real.Gamma a :=
    div_pos (Real.rpow_pos_of_pos hr _) (Real.Gamma_pos_of_pos ha)
  have h_ae : (fun t : ℝ ↦ ENNReal.ofReal (r ^ a / Real.Gamma a) *
      ENNReal.ofReal (if 0 < t then t ^ (a - 1) * Real.exp (-(r * t)) else 0)) =ᵐ[volume]
      gammaPDF a r := by
    filter_upwards [(volume : Measure ℝ).ae_ne 0] with t hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [ite_eq_right hlt.not_gt, ENNReal.ofReal_zero, mul_zero, gammaPDF_of_neg hlt]
    · rw [ite_eq_left hgt, ← ENNReal.ofReal_mul hconst_pos.le, gammaPDF_of_nonneg hgt.le]
      congr 1
      ring
  have hker_meas : Measurable
      (fun t : ℝ ↦ ENNReal.ofReal (if 0 < t then t ^ (a - 1) * Real.exp (-(r * t)) else 0)) :=
    (Measurable.ite measurableSet_Ioi
      ((measurable_id.pow_const (a - 1)).mul ((measurable_const_mul r).neg.exp))
      measurable_const).ennreal_ofReal
  have h1 : ENNReal.ofReal (r ^ a / Real.Gamma a) *
      (∫⁻ t : ℝ, ENNReal.ofReal (if 0 < t then t ^ (a - 1) * Real.exp (-(r * t)) else 0)) = 1 := by
    rw [← lintegral_const_mul _ hker_meas, lintegral_congr_ae h_ae,
      lintegral_gammaPDF_eq_one ha hr]
  have hinv : ENNReal.ofReal (r ^ a / Real.Gamma a)⁻¹ *
      (ENNReal.ofReal (r ^ a / Real.Gamma a) *
        ∫⁻ t : ℝ, ENNReal.ofReal (if 0 < t then t ^ (a - 1) * Real.exp (-(r * t)) else 0)) =
      ENNReal.ofReal (r ^ a / Real.Gamma a)⁻¹ * 1 := congrArg _ h1
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hconst_pos.le),
    inv_mul_cancel₀ hconst_pos.ne', ENNReal.ofReal_one, one_mul, mul_one, inv_div] at hinv
  exact hinv

private lemma prod_x_rpow_sub_one_le (n w : ℕ) {x : Fin w → ℝ} (hx : ∀ i, 0 < x i)
    {U : ℝ} (hU : 0 ≤ U) {β₂' γ : ℝ} (hβ₂' : 0 < β₂') :
    ∏ i : Fin w, x i ^ (γ - 1) ≤
      (∏ i : Fin w, (x i)⁻¹) * (β₂' + weibullQ n w x U γ) ^ w := by
  have hterm : ∀ i : Fin w, x i ^ (γ - 1) = (x i)⁻¹ * x i ^ γ := fun i ↦ by
    rw [Real.rpow_sub (hx i), Real.rpow_one, div_eq_inv_mul, mul_comm]
  simp_rw [hterm, Finset.prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ ↦ (inv_pos.mpr (hx i)).le)
  have hQ_ge : ∀ i : Fin w, x i ^ γ ≤ β₂' + weibullQ n w x U γ := fun i ↦ by
    have hxi_sum : x i ^ γ ≤ ∑ j : Fin w, x j ^ γ :=
      Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (hx j).le γ) (Finset.mem_univ i)
    have htail : 0 ≤ (n - w : ℕ) * U ^ γ :=
      mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hU γ)
    rw [weibullQ_def]
    linarith
  calc ∏ i : Fin w, x i ^ γ
      ≤ ∏ _i : Fin w, (β₂' + weibullQ n w x U γ) :=
        Finset.prod_le_prod₀ (fun i _ ↦ Real.rpow_nonneg (hx i).le γ) fun i _ ↦ hQ_ge i
    _ = (β₂' + weibullQ n w x U γ) ^ w := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma lintegral_jointPosterior_moment_lt_top (n w : ℕ) {x : Fin w → ℝ}
    (hx : ∀ i, 0 < x i) {U : ℝ} (hU : 0 ≤ U) {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {p q c₁ c₂ : ℝ} (_hp : 0 ≤ p) (_hq : 0 ≤ q) (hc₁ : c₁ < β₁) (hc₂ : c₂ < β₂) :
    (∫⁻ z : ℝ × ℝ, ENNReal.ofReal
      (z.1 ^ p * z.2 ^ q * Real.exp (c₁ * z.1 + c₂ * z.2) *
        weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂ z.1 z.2)) < ⊤ := by
  set β₁' := β₁ - c₁
  set β₂' := β₂ - c₂
  have hβ₁' : 0 < β₁' := sub_pos.mpr hc₁
  have hβ₂' : 0 < β₂' := sub_pos.mpr hc₂
  set Cx := ∏ i : Fin w, (x i)⁻¹
  have hCx : 0 ≤ Cx := Finset.prod_nonneg fun i _ ↦ (inv_pos.mpr (hx i)).le
  set a₁ := α₁ + (w : ℝ) + p
  set a₂ := α₂ + (w : ℝ) + q
  have ha₁ : 0 < a₁ := by positivity
  have ha₂ : 0 < a₂ := by positivity
  let g1 : ℝ → ℝ≥0∞ := fun γ ↦ ENNReal.ofReal (if 0 < γ then
    γ ^ (a₁ - 1) * Real.exp (-(β₁' * γ)) * (β₂' + weibullQ n w x U γ) ^ w else 0)
  let g2 : ℝ → ℝ → ℝ≥0∞ := fun γ δ ↦ ENNReal.ofReal (if 0 < δ then
    δ ^ (a₂ - 1) * Real.exp (-((β₂' + weibullQ n w x U γ) * δ)) else 0)
  have hbound : ∀ z : ℝ × ℝ,
      ENNReal.ofReal (z.1 ^ p * z.2 ^ q * Real.exp (c₁ * z.1 + c₂ * z.2) *
        weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂ z.1 z.2) ≤
      ENNReal.ofReal Cx * (g1 z.1 * g2 z.1 z.2) := by
    intro ⟨γ, δ⟩
    by_cases h : 0 < γ ∧ 0 < δ
    · have hγ : 0 < γ := h.1
      have hδ : 0 < δ := h.2
      have hQ_nn : 0 ≤ weibullQ n w x U γ := weibullQ_nonneg n w hx hU γ
      have hβ₂Q_pos : 0 < β₂' + weibullQ n w x U γ := add_pos_of_pos_of_nonneg hβ₂' hQ_nn
      have hg1 : 0 ≤ γ ^ (a₁ - 1) * Real.exp (-(β₁' * γ)) * (β₂' + weibullQ n w x U γ) ^ w :=
        mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hγ _).le (Real.exp_pos _).le)
          (pow_nonneg hβ₂Q_pos.le w)
      have hg2 : 0 ≤ δ ^ (a₂ - 1) * Real.exp (-((β₂' + weibullQ n w x U γ) * δ)) :=
        mul_nonneg (Real.rpow_pos_of_pos hδ _).le (Real.exp_pos _).le
      dsimp only [g1, g2]
      rw [ite_eq_left hγ, ite_eq_left hδ, ← ENNReal.ofReal_mul hg1, ← ENNReal.ofReal_mul hCx]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [weibullJointPosteriorKernel_of_pos n w x U α₁ β₁ α₂ β₂ hγ hδ]
      have hγ_pow : γ ^ p * γ ^ (α₁ + (w : ℝ) - 1) = γ ^ (a₁ - 1) := by
        rw [← Real.rpow_add hγ]
        congr 1
        dsimp only [a₁]
        ring
      have hδ_pow : δ ^ q * δ ^ (α₂ + (w : ℝ) - 1) = δ ^ (a₂ - 1) := by
        rw [← Real.rpow_add hδ]
        congr 1
        dsimp only [a₂]
        ring
      have hexp : Real.exp (c₁ * γ + c₂ * δ) *
            Real.exp (-δ * (β₂ + weibullQ n w x U γ) - β₁ * γ) =
          Real.exp (-(β₁' * γ)) * Real.exp (-((β₂' + weibullQ n w x U γ) * δ)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        dsimp only [β₁', β₂']
        ring
      have hle := prod_x_rpow_sub_one_le n w hx hU hβ₂' (γ := γ)
      calc γ ^ p * δ ^ q * Real.exp (c₁ * γ + c₂ * δ) *
            (γ ^ (α₁ + (w : ℝ) - 1) * δ ^ (α₂ + (w : ℝ) - 1) *
              (∏ i : Fin w, x i ^ (γ - 1)) *
              Real.exp (-δ * (β₂ + weibullQ n w x U γ) - β₁ * γ))
          = (∏ i : Fin w, x i ^ (γ - 1)) *
              ((γ ^ p * γ ^ (α₁ + (w : ℝ) - 1)) * (δ ^ q * δ ^ (α₂ + (w : ℝ) - 1)) *
                (Real.exp (c₁ * γ + c₂ * δ) *
                  Real.exp (-δ * (β₂ + weibullQ n w x U γ) - β₁ * γ))) := by ring
        _ ≤ (Cx * (β₂' + weibullQ n w x U γ) ^ w) *
              (γ ^ (a₁ - 1) * δ ^ (a₂ - 1) *
                (Real.exp (-(β₁' * γ)) * Real.exp (-((β₂' + weibullQ n w x U γ) * δ)))) := by
            rw [hγ_pow, hδ_pow, hexp]
            exact mul_le_mul_of_nonneg_right hle
              (mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hγ _).le
                (Real.rpow_pos_of_pos hδ _).le)
                (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
        _ = Cx * ((γ ^ (a₁ - 1) * Real.exp (-(β₁' * γ)) * (β₂' + weibullQ n w x U γ) ^ w) *
              (δ ^ (a₂ - 1) * Real.exp (-((β₂' + weibullQ n w x U γ) * δ)))) := by ring
    · rw [weibullJointPosteriorKernel_of_not_pos n w x U α₁ β₁ α₂ β₂ h, mul_zero,
        ENNReal.ofReal_zero]
      exact zero_le
  have hQ_meas : Measurable (weibullQ n w x U) := measurable_weibullQ n w x U
  have hmeas_g1 : Measurable g1 := by
    refine Measurable.ennreal_ofReal (Measurable.ite measurableSet_Ioi ?_ measurable_const)
    exact ((measurable_id.pow_const (a₁ - 1)).mul
      ((measurable_const_mul β₁').neg.exp)).mul
      ((measurable_const.add hQ_meas).pow_const w)
  have hmeas_g2 : Measurable (Function.uncurry g2) := by
    refine Measurable.ennreal_ofReal (Measurable.ite
      (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const)
    exact (measurable_snd.pow_const _).mul
      (((measurable_const.add (hQ_meas.comp measurable_fst)).mul measurable_snd).neg.exp)
  have hinner_meas : Measurable (fun z : ℝ × ℝ ↦ g1 z.1 * g2 z.1 z.2) :=
    (hmeas_g1.comp measurable_fst).mul hmeas_g2
  have h_inner : ∀ γ : ℝ, (∫⁻ δ : ℝ, g1 γ * g2 γ δ) ≤
      ENNReal.ofReal (Real.Gamma a₂ * β₂' ^ (-(α₂ + q))) *
        ENNReal.ofReal (if 0 < γ then γ ^ (a₁ - 1) * Real.exp (-(β₁' * γ)) else 0) := by
    intro γ
    by_cases hγ : 0 < γ
    · have hQ_nn : 0 ≤ weibullQ n w x U γ := weibullQ_nonneg n w hx hU γ
      have hr : 0 < β₂' + weibullQ n w x U γ := add_pos_of_pos_of_nonneg hβ₂' hQ_nn
      dsimp only [g1, g2]
      have hg2γ : Measurable (fun δ : ℝ ↦ ENNReal.ofReal (if 0 < δ then
          δ ^ (a₂ - 1) * Real.exp (-((β₂' + weibullQ n w x U γ) * δ)) else 0)) :=
        hmeas_g2.comp measurable_prodMk_left
      rw [lintegral_const_mul _ hg2γ, lintegral_rpow_exp_neg_eq ha₂ hr]
      have hfac1 : 0 ≤ γ ^ (a₁ - 1) * Real.exp (-(β₁' * γ)) :=
        mul_nonneg (Real.rpow_pos_of_pos hγ _).le (Real.exp_pos _).le
      have hfac3 : 0 ≤ Real.Gamma a₂ * β₂' ^ (-(α₂ + q)) :=
        mul_nonneg (Real.Gamma_pos_of_pos ha₂).le (Real.rpow_pos_of_pos hβ₂' _).le
      rw [ite_eq_left hγ, ite_eq_left hγ,
        ← ENNReal.ofReal_mul (mul_nonneg hfac1 (pow_nonneg hr.le w)), ← ENNReal.ofReal_mul hfac3]
      refine ENNReal.ofReal_le_ofReal ?_
      have hdiv_le : (β₂' + weibullQ n w x U γ) ^ w / (β₂' + weibullQ n w x U γ) ^ a₂ ≤
          β₂' ^ (-(α₂ + q)) := by
        rw [← Real.rpow_natCast (β₂' + weibullQ n w x U γ) w, ← Real.rpow_sub hr]
        have hexp_eq : (w : ℝ) - a₂ = -(α₂ + q) := by
          dsimp only [a₂]
          ring
        rw [hexp_eq, Real.rpow_neg hr.le, Real.rpow_neg hβ₂'.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hβ₂' (α₂ + q))
          (Real.rpow_le_rpow hβ₂'.le (by linarith) (by positivity))
      calc γ ^ (a₁ - 1) * Real.exp (-(β₁' * γ)) * (β₂' + weibullQ n w x U γ) ^ w *
            (Real.Gamma a₂ / (β₂' + weibullQ n w x U γ) ^ a₂)
          = Real.Gamma a₂ *
              ((β₂' + weibullQ n w x U γ) ^ w / (β₂' + weibullQ n w x U γ) ^ a₂) *
              (γ ^ (a₁ - 1) * Real.exp (-(β₁' * γ))) := by ring
        _ ≤ Real.Gamma a₂ * β₂' ^ (-(α₂ + q)) * (γ ^ (a₁ - 1) * Real.exp (-(β₁' * γ))) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hdiv_le (Real.Gamma_pos_of_pos ha₂).le) hfac1
    · dsimp only [g1, g2]
      simp [hγ]
  have houter_meas : Measurable (fun γ : ℝ ↦ ENNReal.ofReal
      (if 0 < γ then γ ^ (a₁ - 1) * Real.exp (-(β₁' * γ)) else 0)) :=
    (Measurable.ite measurableSet_Ioi
      ((measurable_id.pow_const (a₁ - 1)).mul ((measurable_const_mul β₁').neg.exp))
      measurable_const).ennreal_ofReal
  calc (∫⁻ z : ℝ × ℝ, ENNReal.ofReal
          (z.1 ^ p * z.2 ^ q * Real.exp (c₁ * z.1 + c₂ * z.2) *
            weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂ z.1 z.2))
      ≤ ∫⁻ z : ℝ × ℝ, ENNReal.ofReal Cx * (g1 z.1 * g2 z.1 z.2) := lintegral_mono hbound
    _ = ENNReal.ofReal Cx * ∫⁻ γ, ∫⁻ δ, g1 γ * g2 γ δ := by
        rw [lintegral_const_mul _ hinner_meas, Measure.volume_eq_prod,
          lintegral_prod _ hinner_meas.aemeasurable]
    _ ≤ ENNReal.ofReal Cx * ∫⁻ γ, ENNReal.ofReal (Real.Gamma a₂ * β₂' ^ (-(α₂ + q))) *
          ENNReal.ofReal (if 0 < γ then γ ^ (a₁ - 1) * Real.exp (-(β₁' * γ)) else 0) :=
        mul_le_mul_right (lintegral_mono h_inner) _
    _ = ENNReal.ofReal Cx * (ENNReal.ofReal (Real.Gamma a₂ * β₂' ^ (-(α₂ + q))) *
          ENNReal.ofReal (Real.Gamma a₁ / β₁' ^ a₁)) := by
        rw [lintegral_const_mul _ houter_meas, lintegral_rpow_exp_neg_eq ha₁ hβ₁']
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

/-- The Lebesgue normalizing constant $\int_{\mathbb{R}^2} \pi(\gamma, \delta \mid \underline{X})
\,d\gamma\,d\delta$ is strictly positive and finite. -/
theorem lintegral_weibullJointPosteriorKernel_pos_and_lt_top (n w : ℕ) {x : Fin w → ℝ}
    (hx : ∀ i, 0 < x i) {U : ℝ} (hU : 0 ≤ U) {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) :
    0 < (∫⁻ z : ℝ × ℝ,
        ENNReal.ofReal (weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂ z.1 z.2)) ∧
      (∫⁻ z : ℝ × ℝ,
        ENNReal.ofReal (weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂ z.1 z.2)) < ⊤ := by
  refine ⟨?_, ?_⟩
  · rw [lintegral_pos_iff_support
      (measurable_weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂).ennreal_ofReal]
    have hsub : (Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ)) ⊆ Function.support (fun z : ℝ × ℝ ↦
        ENNReal.ofReal (weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂ z.1 z.2)) := by
      intro ⟨γ, δ⟩ ⟨hγ, hδ⟩
      simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact weibullJointPosteriorKernel_pos n w hx U α₁ β₁ α₂ β₂ hγ hδ
    have hvol : 0 < (volume : Measure (ℝ × ℝ)) ((Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ))) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioi,
        ENNReal.top_mul ENNReal.top_ne_zero]
      exact pos_iff_ne_zero.mpr ENNReal.top_ne_zero
    exact hvol.trans_le (measure_mono hsub)
  · have h := lintegral_jointPosterior_moment_lt_top n w hx hU hα₁ hα₂
      (p := 0) (q := 0) (c₁ := 0) (c₂ := 0) le_rfl le_rfl hβ₁ hβ₂
    simpa only [Real.rpow_zero, zero_mul, add_zero, Real.exp_zero, mul_one, one_mul] using h

/-- For $\alpha_1, \beta_1, \alpha_2, \beta_2 > 0$, $x_i > 0$, and $U \ge 0$, the normalized joint
posterior `weibullJointPosteriorMeasure` is a probability measure. -/
theorem isProbabilityMeasure_weibullJointPosteriorMeasure (n w : ℕ) {x : Fin w → ℝ}
    (hx : ∀ i, 0 < x i) {U : ℝ} (hU : 0 ≤ U) {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) :
    IsProbabilityMeasure (weibullJointPosteriorMeasure n w x U α₁ β₁ α₂ β₂) := by
  have ⟨hpos, htop⟩ :=
    lintegral_weibullJointPosteriorKernel_pos_and_lt_top n w hx hU hα₁ hβ₁ hα₂ hβ₂
  exact isProbabilityMeasure_normalizedDensityMeasure hpos htop.ne

/-- Almost every $(\gamma, \delta)$ under `weibullJointPosteriorMeasure` satisfies
$0 < \gamma \wedge 0 < \delta$. -/
theorem ae_pos_weibullJointPosteriorMeasure (n w : ℕ) (x : Fin w → ℝ)
    (U α₁ β₁ α₂ β₂ : ℝ) :
    ∀ᵐ z ∂weibullJointPosteriorMeasure n w x U α₁ β₁ α₂ β₂, 0 < z.1 ∧ 0 < z.2 := by
  have hS : MeasurableSet {z : ℝ × ℝ | ¬ (0 < z.1 ∧ 0 < z.2)} :=
    ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd)).compl
  rw [ae_iff, weibullJointPosteriorMeasure_def, normalizedDensityMeasure_apply _ _ hS]
  have hzero : (∫⁻ z in {z : ℝ × ℝ | ¬ (0 < z.1 ∧ 0 < z.2)},
      ENNReal.ofReal (weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂ z.1 z.2)) = 0 := by
    refine (setLIntegral_eq_zero_iff hS
      (measurable_weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂).ennreal_ofReal).mpr ?_
    refine ae_of_all _ fun z hz ↦ ?_
    rw [mem_ofPred_eq] at hz
    rw [weibullJointPosteriorKernel_of_not_pos n w x U α₁ β₁ α₂ β₂ hz, ENNReal.ofReal_zero]
  rw [hzero, mul_zero]

/-- **Bayes Theorem measure normalization (Eq. (8), `mixture.tex:288-292`)**: normalizing the
product Gamma prior `(gammaMeasure α₁ β₁).prod (gammaMeasure α₂ β₂)` by the T1–T2 censored
likelihood `weibullCensoredLikelihood` yields `weibullJointPosteriorMeasure`. -/
theorem weibullJointPosteriorMeasure_eq_bayes_prior {n w : ℕ} {x : Fin w → ℝ}
    (hx : ∀ i, 0 < x i) {U : ℝ} (hU : 0 < U) {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) :
    normalizedDensityMeasure ((gammaMeasure α₁ β₁).prod (gammaMeasure α₂ β₂))
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal (weibullCensoredLikelihood n w x U p.1 p.2)) =
      weibullJointPosteriorMeasure n w x U α₁ β₁ α₂ β₂ := by
  set C := (β₁ ^ α₁ / Real.Gamma α₁) * (β₂ ^ α₂ / Real.Gamma α₂)
  have hC_pos : 0 < C :=
    mul_pos (div_pos (Real.rpow_pos_of_pos hβ₁ _) (Real.Gamma_pos_of_pos hα₁))
      (div_pos (Real.rpow_pos_of_pos hβ₂ _) (Real.Gamma_pos_of_pos hα₂))
  let π₀ : Measure (ℝ × ℝ) := (gammaMeasure α₁ β₁).prod (gammaMeasure α₂ β₂)
  let L : (ℝ × ℝ) → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (weibullCensoredLikelihood n w x U p.1 p.2)
  let L' : (ℝ × ℝ) → ℝ≥0∞ := fun p ↦
    if 0 < p.1 ∧ 0 < p.2 then
      ENNReal.ofReal (p.1 ^ w * p.2 ^ w * (∏ i : Fin w, x i ^ (p.1 - 1)) *
        Real.exp (-p.2 * (∑ i : Fin w, x i ^ p.1) - p.2 * (n - w : ℕ) * U ^ p.1))
    else 0
  let K : (ℝ × ℝ) → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂ p.1 p.2)
  let dπ : (ℝ × ℝ) → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (gammaPDFReal α₁ β₁ p.1 * gammaPDFReal α₂ β₂ p.2)
  have hS : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd)
  have hL'_meas : Measurable L' := by
    refine Measurable.ite hS ?_ measurable_const
    have hprod : Measurable (fun p : ℝ × ℝ ↦ ∏ i : Fin w, x i ^ (p.1 - 1)) :=
      Finset.measurable_prod Finset.univ fun i _ ↦
        measurable_const.pow (measurable_fst.sub measurable_const)
    have hsum : Measurable (fun p : ℝ × ℝ ↦ ∑ i : Fin w, x i ^ p.1) :=
      Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.pow measurable_fst
    exact (((((measurable_fst.pow_const w).mul (measurable_snd.pow_const w)).mul hprod).mul
      (((measurable_snd.neg.mul hsum).sub
        ((measurable_snd.mul measurable_const).mul (measurable_const.pow measurable_fst))).exp)))
      |>.ennreal_ofReal
  have hdπ_meas : Measurable dπ :=
    (((measurable_gammaPDFReal α₁ β₁).comp measurable_fst).mul
      ((measurable_gammaPDFReal α₂ β₂).comp measurable_snd)).ennreal_ofReal
  have hK_meas : Measurable K :=
    (measurable_weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂).ennreal_ofReal
  have hπ₀_eq : π₀ = (volume : Measure (ℝ × ℝ)).withDensity dπ :=
    gammaMeasure_prod_gammaMeasure_eq_withDensity hα₁ hβ₁ α₂ β₂
  have hLL' : L =ᵐ[π₀] L' := by
    filter_upwards [ae_mem_prod_Ioi_gammaMeasure (a := α₁) (r := β₁) (b := α₂) (s := β₂)]
      with ⟨γ, δ⟩ hmem
    have hγ : 0 < γ := hmem.1
    have hδ : 0 < δ := hmem.2
    dsimp only [L, L']
    rw [ite_eq_left ⟨hγ, hδ⟩, weibullCensoredLikelihood_eq hγ hδ hx hU]
  have hpt : ∀ z ∈ (Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ)), dπ z * L' z = ENNReal.ofReal C * K z := by
    intro ⟨γ, δ⟩ ⟨hγ, hδ⟩
    change γ > 0 at hγ
    change δ > 0 at hδ
    have hD_nn : 0 ≤ gammaPDFReal α₁ β₁ γ * gammaPDFReal α₂ β₂ δ :=
      mul_nonneg (gammaPDFReal_nonneg hα₁ hβ₁ γ) (gammaPDFReal_nonneg hα₂ hβ₂ δ)
    dsimp only [dπ, L', K]
    rw [ite_eq_left ⟨hγ, hδ⟩, ← ENNReal.ofReal_mul hD_nn, ← ENNReal.ofReal_mul hC_pos.le]
    congr 1
    rw [← weibullCensoredLikelihood_eq hγ hδ hx hU,
      gammaPDFReal_mul_gammaPDFReal_eq_priorKernel α₁ β₁ α₂ β₂ γ δ, mul_assoc,
      mul_comm (weibullJointPriorKernel α₁ β₁ α₂ β₂ γ δ) _,
      weibullCensoredLikelihood_mul_jointPriorKernel_eq α₁ β₁ α₂ β₂ hγ hδ hx hU]
  have hae_vol : (fun z : ℝ × ℝ ↦ dπ z * L' z) =ᵐ[volume] fun z ↦ ENNReal.ofReal C * K z := by
    have hae_ne0 : ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), z.1 ≠ 0 ∧ z.2 ≠ 0 := by
      have h1 : ∀ᵐ γ ∂(volume : Measure ℝ), γ ≠ 0 := (volume : Measure ℝ).ae_ne 0
      have h2 : ∀ᵐ δ ∂(volume : Measure ℝ), δ ≠ 0 := (volume : Measure ℝ).ae_ne 0
      rw [Measure.volume_eq_prod]
      exact (Measure.quasiMeasurePreserving_fst.ae h1).and
        (Measure.quasiMeasurePreserving_snd.ae h2)
    filter_upwards [hae_ne0] with ⟨γ, δ⟩ ⟨hγ0, hδ0⟩
    rcases lt_or_gt_of_ne hγ0 with hγneg | hγpos
    · have hnot : ¬ (0 < γ ∧ 0 < δ) := fun h ↦ hγneg.not_gt h.1
      simp only [dπ, K, gammaPDFReal, ite_eq_right (not_le.mpr hγneg), zero_mul,
        ENNReal.ofReal_zero, weibullJointPosteriorKernel_of_not_pos n w x U α₁ β₁ α₂ β₂ hnot,
        mul_zero]
    · rcases lt_or_gt_of_ne hδ0 with hδneg | hδpos
      · have hnot : ¬ (0 < γ ∧ 0 < δ) := fun h ↦ hδneg.not_gt h.2
        simp only [dπ, K, gammaPDFReal, ite_eq_right (not_le.mpr hδneg), mul_zero,
          ENNReal.ofReal_zero, zero_mul,
          weibullJointPosteriorKernel_of_not_pos n w x U α₁ β₁ α₂ β₂ hnot]
      · exact hpt (γ, δ) ⟨hγpos, hδpos⟩
  have hwd : π₀.withDensity L = ENNReal.ofReal C • (volume : Measure (ℝ × ℝ)).withDensity K := by
    have hmul : (fun z : ℝ × ℝ ↦ dπ z * L' z) = dπ * L' := rfl
    have hsmul : (fun z : ℝ × ℝ ↦ ENNReal.ofReal C * K z) = ENNReal.ofReal C • K := rfl
    rw [withDensity_congr_ae hLL', hπ₀_eq, ← withDensity_mul _ hdπ_meas hL'_meas, ← hmul,
      withDensity_congr_ae hae_vol, hsmul]
    exact withDensity_smul (μ := (volume : Measure (ℝ × ℝ))) (ENNReal.ofReal C) hK_meas
  have hZ : ∫⁻ z, L z ∂π₀ = ENNReal.ofReal C * ∫⁻ z, K z := by
    have hu := congrArg (fun m : Measure (ℝ × ℝ) ↦ m univ) hwd
    simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_apply,
      smul_eq_mul] using hu
  have hC_ne0 : ENNReal.ofReal C ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hC_pos
  have hC_top : ENNReal.ofReal C ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [normalizedDensityMeasure_def, weibullJointPosteriorMeasure_def, normalizedDensityMeasure_def,
    hwd, hZ, ENNReal.mul_inv (Or.inl hC_ne0) (Or.inl hC_top), smul_smul, mul_assoc,
    mul_comm (∫⁻ z, K z)⁻¹ (ENNReal.ofReal C), ← mul_assoc,
    ENNReal.inv_mul_cancel hC_ne0 hC_top, one_mul]

private lemma integrable_weibullJointPosteriorMeasure_of_bound (n w : ℕ) {x : Fin w → ℝ}
    (hx : ∀ i, 0 < x i) {U : ℝ} (hU : 0 ≤ U) {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    {p q c₁ c₂ : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hc₁ : c₁ < β₁) (hc₂ : c₂ < β₂)
    {f : ℝ × ℝ → ℝ} (hf : Measurable f)
    (hbound : ∀ γ δ, 0 < γ → 0 < δ → ‖f (γ, δ)‖ ≤ γ ^ p * δ ^ q * Real.exp (c₁ * γ + c₂ * δ)) :
    Integrable f (weibullJointPosteriorMeasure n w x U α₁ β₁ α₂ β₂) := by
  have ⟨hpos, htop⟩ :=
    lintegral_weibullJointPosteriorKernel_pos_and_lt_top n w hx hU hα₁ hβ₁ hα₂ hβ₂
  have hK_meas : Measurable
      (fun z : ℝ × ℝ ↦ ENNReal.ofReal (weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂ z.1 z.2)) :=
    (measurable_weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂).ennreal_ofReal
  rw [weibullJointPosteriorMeasure_def,
    integrable_normalizedDensityMeasure_iff hK_meas hpos htop.ne]
  refine ⟨(hK_meas.ennreal_toReal.mul hf).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  refine lt_of_le_of_lt (lintegral_mono fun ⟨γ, δ⟩ ↦ ?_)
    (lintegral_jointPosterior_moment_lt_top n w hx hU hα₁ hα₂ hp hq hc₁ hc₂)
  by_cases h : 0 < γ ∧ 0 < δ
  · have hK_nn : 0 ≤ weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂ γ δ :=
      weibullJointPosteriorKernel_nonneg n w hx U α₁ β₁ α₂ β₂ γ δ
    rw [ENNReal.toReal_ofReal hK_nn, norm_mul, Real.norm_of_nonneg hK_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    calc weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂ γ δ * ‖f (γ, δ)‖
        ≤ weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂ γ δ *
            (γ ^ p * δ ^ q * Real.exp (c₁ * γ + c₂ * δ)) :=
          mul_le_mul_of_nonneg_left (hbound γ δ h.1 h.2) hK_nn
      _ = γ ^ p * δ ^ q * Real.exp (c₁ * γ + c₂ * δ) *
            weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂ γ δ := by ring
  · simp [weibullJointPosteriorKernel_of_not_pos n w x U α₁ β₁ α₂ β₂ h]

/-- First moment integrability of $\gamma$ under `weibullJointPosteriorMeasure`. -/
theorem integrable_fst_weibullJointPosteriorMeasure (n w : ℕ) {x : Fin w → ℝ}
    (hx : ∀ i, 0 < x i) {U : ℝ} (hU : 0 ≤ U) {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) :
    Integrable (fun z : ℝ × ℝ ↦ z.1) (weibullJointPosteriorMeasure n w x U α₁ β₁ α₂ β₂) := by
  refine integrable_weibullJointPosteriorMeasure_of_bound n w hx hU hα₁ hβ₁ hα₂ hβ₂
    (p := 1) (q := 0) (c₁ := 0) (c₂ := 0) zero_le_one le_rfl hβ₁ hβ₂ measurable_fst
    fun γ δ hγ _ ↦ ?_
  simp [Real.norm_of_nonneg hγ.le]

/-- Second moment integrability of $\gamma$ under `weibullJointPosteriorMeasure`. -/
theorem integrable_sq_fst_weibullJointPosteriorMeasure (n w : ℕ) {x : Fin w → ℝ}
    (hx : ∀ i, 0 < x i) {U : ℝ} (hU : 0 ≤ U) {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) :
    Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2) (weibullJointPosteriorMeasure n w x U α₁ β₁ α₂ β₂) := by
  refine integrable_weibullJointPosteriorMeasure_of_bound n w hx hU hα₁ hβ₁ hα₂ hβ₂
    (p := 2) (q := 0) (c₁ := 0) (c₂ := 0) (by norm_num) le_rfl hβ₁ hβ₂
    (measurable_fst.pow_const 2) fun γ δ hγ _ ↦ ?_
  simp [Real.norm_of_nonneg (sq_nonneg γ)]

/-- Exponential moment integrability of $\exp(c_1 \gamma)$ ($c_1 < \beta_1$) under
`weibullJointPosteriorMeasure`. -/
theorem integrable_exp_mul_fst_weibullJointPosteriorMeasure (n w : ℕ) {x : Fin w → ℝ}
    (hx : ∀ i, 0 < x i) {U : ℝ} (hU : 0 ≤ U) {α₁ β₁ α₂ β₂ c₁ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) (hc₁ : c₁ < β₁) :
    Integrable (fun z : ℝ × ℝ ↦ Real.exp (c₁ * z.1))
      (weibullJointPosteriorMeasure n w x U α₁ β₁ α₂ β₂) := by
  refine integrable_weibullJointPosteriorMeasure_of_bound n w hx hU hα₁ hβ₁ hα₂ hβ₂
    (p := 0) (q := 0) (c₁ := c₁) (c₂ := 0) le_rfl le_rfl hc₁ hβ₂
    ((measurable_const_mul c₁).comp measurable_fst).exp fun γ δ _ _ ↦ ?_
  simp [Real.norm_of_nonneg (Real.exp_pos _).le]

/-- First moment integrability of $\delta$ under `weibullJointPosteriorMeasure`. -/
theorem integrable_snd_weibullJointPosteriorMeasure (n w : ℕ) {x : Fin w → ℝ}
    (hx : ∀ i, 0 < x i) {U : ℝ} (hU : 0 ≤ U) {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) :
    Integrable (fun z : ℝ × ℝ ↦ z.2) (weibullJointPosteriorMeasure n w x U α₁ β₁ α₂ β₂) := by
  refine integrable_weibullJointPosteriorMeasure_of_bound n w hx hU hα₁ hβ₁ hα₂ hβ₂
    (p := 0) (q := 1) (c₁ := 0) (c₂ := 0) le_rfl zero_le_one hβ₁ hβ₂ measurable_snd
    fun γ δ _ hδ ↦ ?_
  simp [Real.norm_of_nonneg hδ.le]

/-- Second moment integrability of $\delta$ under `weibullJointPosteriorMeasure`. -/
theorem integrable_sq_snd_weibullJointPosteriorMeasure (n w : ℕ) {x : Fin w → ℝ}
    (hx : ∀ i, 0 < x i) {U : ℝ} (hU : 0 ≤ U) {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) :
    Integrable (fun z : ℝ × ℝ ↦ z.2 ^ 2) (weibullJointPosteriorMeasure n w x U α₁ β₁ α₂ β₂) := by
  refine integrable_weibullJointPosteriorMeasure_of_bound n w hx hU hα₁ hβ₁ hα₂ hβ₂
    (p := 0) (q := 2) (c₁ := 0) (c₂ := 0) le_rfl (by norm_num) hβ₁ hβ₂
    (measurable_snd.pow_const 2) fun γ δ _ hδ ↦ ?_
  simp [Real.norm_of_nonneg (sq_nonneg δ)]

/-- Exponential moment integrability of $\exp(c_2 \delta)$ ($c_2 < \beta_2$) under
`weibullJointPosteriorMeasure`. -/
theorem integrable_exp_mul_snd_weibullJointPosteriorMeasure (n w : ℕ) {x : Fin w → ℝ}
    (hx : ∀ i, 0 < x i) {U : ℝ} (hU : 0 ≤ U) {α₁ β₁ α₂ β₂ c₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) (hc₂ : c₂ < β₂) :
    Integrable (fun z : ℝ × ℝ ↦ Real.exp (c₂ * z.2))
      (weibullJointPosteriorMeasure n w x U α₁ β₁ α₂ β₂) := by
  refine integrable_weibullJointPosteriorMeasure_of_bound n w hx hU hα₁ hβ₁ hα₂ hβ₂
    (p := 0) (q := 0) (c₁ := 0) (c₂ := c₂) le_rfl le_rfl hβ₁ hc₂
    ((measurable_const_mul c₂).comp measurable_snd).exp fun γ δ _ _ ↦ ?_
  simp [Real.norm_of_nonneg (Real.exp_pos _).le]

end JointPosterior

end Papers.arxiv_2308_11660
