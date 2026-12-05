module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Collin Drent, Melvin Drent, Geert-Jan van
   Houtum, "Optimal data pooling for shared learning in maintenance operations",
   arXiv:2308.12670 (v1), https://arxiv.org/abs/2308.12670v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.Distributions.NegativeBinomialOrder
public import Papers.arxiv_2308_12670.GammaPrior

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms

/-!
# Posterior Predictive Distributions and Stochastic Ordering (`arXiv:2308.12670v1`)

This module formalizes the negative-binomial posterior predictive distribution,
coordinate-versus-complement product reductions, linear-growth
integrability, and Lemma 1 (`\label{increasingStochastic}`, proved in Appendix A.1
`\label{proofLemma1}`) of Collin Drent, Melvin Drent, and Geert-Jan van Houtum, *Optimal data
pooling for shared learning in maintenance operations* (`arXiv:2308.12670v1`,
`paper.tex`).

## Main declarations

* `Papers.arxiv_2308_12670.posteriorPredictiveMeasure`,
  `Papers.arxiv_2308_12670.complementPosteriorPredictiveMeasure`: single-system and
  remaining-system negative-binomial posterior predictive measures on $\mathbb{N}$.
* `Papers.arxiv_2308_12670.bind_posteriorMeasure_clampedPoissonKernel`,
  `Papers.arxiv_2308_12670.gammaPoissonSeqUpdate_posterior`: conjugate Poisson–Gamma mixture
  identity and batch sequential updating along observation lists.
* `Papers.arxiv_2308_12670.integral_natCast_posteriorPredictiveMeasure`,
  `Papers.arxiv_2308_12670.integral_id_map_cast_complementPosteriorPredictiveMeasure`: closed-form
  first moments of the single-system and complement posterior predictive laws.
* `Papers.arxiv_2308_12670.map_coord_and_sum_erase_pi_posteriorPredictiveMeasure`,
  `Papers.arxiv_2308_12670.integral_pi_posteriorPredictiveMeasure_eq_prod`: coordinate-versus-sum
  product law and integral reduction for $N$ i.i.d. posterior predictive increments.
* `Papers.arxiv_2308_12670.integrable_of_abs_le_linear_posteriorPredictiveMeasure`,
  `Papers.arxiv_2308_12670.integrable_prod_of_abs_le_linear_posteriorPredictiveMeasure`:
  univariate and bivariate linear-growth integrability.
* `Papers.arxiv_2308_12670.posteriorPredictiveMeasure_stochastically_increasing`,
  `Papers.arxiv_2308_12670.integral_posteriorPredictiveMeasure_mono`,
  `Papers.arxiv_2308_12670.integral_posteriorPredictiveMeasure_anti`,
  `Papers.arxiv_2308_12670.complementPosteriorPredictiveMeasure_stochastically_increasing`,
  `Papers.arxiv_2308_12670.prod_posteriorPredictiveMeasure_stochastically_increasing`,
  `Papers.arxiv_2308_12670.integral_prod_posteriorPredictiveMeasure_mono`,
  `Papers.arxiv_2308_12670.integral_prod_posteriorPredictiveMeasure_anti`,
  `Papers.arxiv_2308_12670.integral_id_map_cast_posteriorPredictiveMeasure_strictMono`,
  `Papers.arxiv_2308_12670.exists_strict_posteriorPredictive_tail_increase`,
  `not_isStochasticallyDominated_posteriorPredictive_of_lt`: Lemma 1, univariate and bivariate
  expectation monotonicity/antitonicity,
  strict predictive mean monotonicity, and sharpness witnesses.

## Source correspondence

`paper.tex` (`arXiv:2308.12670v1`):
* Equation (2): `posteriorPredictiveMeasure`,
  `instIsProbabilityMeasurePosteriorPredictiveMeasure`, `complementPosteriorPredictiveMeasure`,
  `instIsProbabilityMeasureComplementPosteriorPredictiveMeasure`,
  `complementPosteriorPredictiveMeasure_one`, `bind_posteriorMeasure_clampedPoissonKernel`,
  `gammaPoissonSeqUpdate_posterior`, `integral_id_map_cast_posteriorPredictiveMeasure`,
  `integral_id_map_cast_complementPosteriorPredictiveMeasure`,
  `integral_natCast_posteriorPredictiveMeasure`,
  `map_coord_and_sum_erase_pi_posteriorPredictiveMeasure`,
  `integral_pi_posteriorPredictiveMeasure_eq_prod`.
* Lemma 1 and Appendix A.1:
  `posteriorPredictiveMeasure_stochastically_increasing`,
  `integral_posteriorPredictiveMeasure_mono`, `integral_posteriorPredictiveMeasure_anti`,
  `complementPosteriorPredictiveMeasure_stochastically_increasing`,
  `prod_posteriorPredictiveMeasure_stochastically_increasing`,
  `integral_prod_posteriorPredictiveMeasure_mono`,
  `integral_prod_posteriorPredictiveMeasure_anti`,
  `integral_id_map_cast_posteriorPredictiveMeasure_strictMono`,
  `exists_strict_posteriorPredictive_tail_increase`,
  `not_isStochasticallyDominated_posteriorPredictive_of_lt`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace Papers.arxiv_2308_12670

/-! ### Posterior Predictive Distributions and Conjugate Disintegration -/

/-- Posterior predictive distribution
$\mathrm{NB}(\alpha_0 + k, (\beta_0 + N \cdot t) / (\beta_0 + N \cdot t + 1))$ on $\mathbb{N}$
for a single system's next-period increment given cumulative increments $k$ at epoch $t$. -/
def posteriorPredictiveMeasure (prior : GammaPrior) (N t k : ℕ) : Measure ℕ :=
  TauCeti.Probability.negativeBinomialMeasure
    (posteriorAlpha prior k) (posteriorSuccessProb prior N t)

/-- Definitional equation for `posteriorPredictiveMeasure`. -/
theorem posteriorPredictiveMeasure_def (prior : GammaPrior) (N t k : ℕ) :
    posteriorPredictiveMeasure prior N t k =
      TauCeti.Probability.negativeBinomialMeasure
        (posteriorAlpha prior k) (posteriorSuccessProb prior N t) := rfl

/-- `posteriorPredictiveMeasure prior N t k` is a probability measure on $\mathbb{N}$. -/
instance instIsProbabilityMeasurePosteriorPredictiveMeasure (prior : GammaPrior) (N t k : ℕ) :
    IsProbabilityMeasure (posteriorPredictiveMeasure prior N t k) := by
  rw [posteriorPredictiveMeasure_def]
  exact TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
    (posteriorAlpha_pos prior k).le
    (posteriorSuccessProb_pos prior N t)
    (posteriorSuccessProb_le_one prior N t)

/-- Posterior predictive distribution
$\mathrm{NB}((N - 1)(\alpha_0 + k), (\beta_0 + N \cdot t) / (\beta_0 + N \cdot t + 1))$ on
$\mathbb{N}$ for the aggregate next-period increment of the remaining $N - 1$ systems. -/
def complementPosteriorPredictiveMeasure (prior : GammaPrior) (N t k : ℕ) : Measure ℕ :=
  TauCeti.Probability.negativeBinomialMeasure
    (((N - 1 : ℕ) : ℝ) * posteriorAlpha prior k) (posteriorSuccessProb prior N t)

/-- Definitional equation for `complementPosteriorPredictiveMeasure`. -/
theorem complementPosteriorPredictiveMeasure_def (prior : GammaPrior) (N t k : ℕ) :
    complementPosteriorPredictiveMeasure prior N t k =
      TauCeti.Probability.negativeBinomialMeasure
        (((N - 1 : ℕ) : ℝ) * posteriorAlpha prior k) (posteriorSuccessProb prior N t) := rfl

/-- `complementPosteriorPredictiveMeasure prior N t k` is a probability measure on
$\mathbb{N}$ (including $N = 1$, where it reduces to $\delta_0$). -/
instance instIsProbabilityMeasureComplementPosteriorPredictiveMeasure
    (prior : GammaPrior) (N t k : ℕ) :
    IsProbabilityMeasure (complementPosteriorPredictiveMeasure prior N t k) := by
  rw [complementPosteriorPredictiveMeasure_def]
  exact TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
    (mul_nonneg (Nat.cast_nonneg (N - 1)) (posteriorAlpha_pos prior k).le)
    (posteriorSuccessProb_pos prior N t)
    (posteriorSuccessProb_le_one prior N t)

/-- For $N = 1$ system, the complement posterior predictive law is the Dirac mass at $0$. -/
@[simp]
theorem complementPosteriorPredictiveMeasure_one (prior : GammaPrior) (t k : ℕ) :
    complementPosteriorPredictiveMeasure prior 1 t k = Measure.dirac 0 := by
  rw [complementPosteriorPredictiveMeasure_def, Nat.sub_self, Nat.cast_zero, zero_mul]
  exact TauCeti.Probability.negativeBinomialMeasure_zero
    (posteriorSuccessProb_pos prior 1 t) (posteriorSuccessProb_le_one prior 1 t)

/-- Mixing the Poisson likelihood kernel `ProbabilityTheory.clampedPoissonKernel` against
`posteriorMeasure prior N t k` produces `posteriorPredictiveMeasure prior N t k`. -/
theorem bind_posteriorMeasure_clampedPoissonKernel (prior : GammaPrior) (N t k : ℕ) :
    (posteriorMeasure prior N t k).bind ProbabilityTheory.clampedPoissonKernel =
      posteriorPredictiveMeasure prior N t k := by
  rw [posteriorMeasure_eq_gammaMeasure, posteriorAlpha_def, posteriorBeta_def,
    posteriorPredictiveMeasure_def, posteriorSuccessProb_def, posteriorAlpha_def,
    posteriorBeta_def]
  exact ProbabilityTheory.bind_gammaMeasure_clampedPoissonKernel_shift
    prior.alpha₀_pos prior.beta₀_pos k (Nat.cast_nonneg (N * t))

/-- Multi-observation sequential conjugate update: for any observation list `L : List ℕ` of
length `N * t` and total increment count `k`, folding `ProbabilityTheory.gammaPoissonUpdate`
from `(prior.alpha₀, prior.beta₀)` yields `(posteriorAlpha prior k, posteriorBeta prior N t)`,
posterior law `posteriorMeasure prior N t k`, and posterior predictive law
`posteriorPredictiveMeasure prior N t k`. -/
theorem gammaPoissonSeqUpdate_posterior (prior : GammaPrior) (N t k : ℕ)
    (L : List ℕ) (hlen : L.length = N * t) (hsum : L.sum = k) :
    ProbabilityTheory.gammaPoissonSeqUpdate (prior.alpha₀, prior.beta₀) L =
        (posteriorAlpha prior k, posteriorBeta prior N t) ∧
      ProbabilityTheory.gammaMeasure
          (ProbabilityTheory.gammaPoissonSeqUpdate (prior.alpha₀, prior.beta₀) L).1
          (ProbabilityTheory.gammaPoissonSeqUpdate (prior.alpha₀, prior.beta₀) L).2 =
        posteriorMeasure prior N t k ∧
      (ProbabilityTheory.gammaMeasure
          (ProbabilityTheory.gammaPoissonSeqUpdate (prior.alpha₀, prior.beta₀) L).1
          (ProbabilityTheory.gammaPoissonSeqUpdate (prior.alpha₀, prior.beta₀) L).2).bind
          ProbabilityTheory.clampedPoissonKernel =
        posteriorPredictiveMeasure prior N t k := by
  rw [posteriorAlpha_def, posteriorBeta_def, posteriorMeasure_eq_gammaMeasure,
    posteriorAlpha_def, posteriorBeta_def, posteriorPredictiveMeasure_def,
    posteriorSuccessProb_def, posteriorAlpha_def, posteriorBeta_def]
  exact ProbabilityTheory.gammaPoissonSeqUpdate_replicate_sum
    prior.alpha₀_pos prior.beta₀_pos L hlen hsum

private lemma integral_id_map_cast_nb_posteriorSuccessProb
    (prior : GammaPrior) (N t : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∫ x, x ∂((TauCeti.Probability.negativeBinomialMeasure r
        (posteriorSuccessProb prior N t)).map (Nat.cast : ℕ → ℝ)) =
      r / posteriorBeta prior N t := by
  rw [TauCeti.Probability.integral_id_map_cast_negativeBinomialMeasure hr
      (posteriorSuccessProb_pos prior N t) (posteriorSuccessProb_le_one prior N t),
    posteriorSuccessProb_def]
  have hβ : 0 < posteriorBeta prior N t := posteriorBeta_pos prior N t
  have hβ1 : 0 < posteriorBeta prior N t + 1 := by linarith
  field_simp [hβ.ne', hβ1.ne']
  ring

/-- Mean of the posterior predictive increment distribution:
$\mathbb{E}[Z] = \alpha_t / \beta_t = (\alpha_0 + k) / (\beta_0 + N \cdot t)$. -/
theorem integral_id_map_cast_posteriorPredictiveMeasure (prior : GammaPrior) (N t k : ℕ) :
    ∫ x, x ∂((posteriorPredictiveMeasure prior N t k).map (Nat.cast : ℕ → ℝ)) =
      posteriorAlpha prior k / posteriorBeta prior N t := by
  rw [posteriorPredictiveMeasure_def]
  exact integral_id_map_cast_nb_posteriorSuccessProb prior N t (posteriorAlpha_pos prior k).le

/-- Mean of the complement posterior predictive increment distribution:
$\mathbb{E}[K] = (N - 1)\alpha_t / \beta_t = (N - 1)(\alpha_0 + k) / (\beta_0 + N \cdot t)$. -/
theorem integral_id_map_cast_complementPosteriorPredictiveMeasure
    (prior : GammaPrior) (N t k : ℕ) :
    ∫ x, x ∂((complementPosteriorPredictiveMeasure prior N t k).map (Nat.cast : ℕ → ℝ)) =
      ((N - 1 : ℕ) : ℝ) * posteriorAlpha prior k / posteriorBeta prior N t := by
  rw [complementPosteriorPredictiveMeasure_def]
  exact integral_id_map_cast_nb_posteriorSuccessProb prior N t
    (mul_nonneg (Nat.cast_nonneg (N - 1)) (posteriorAlpha_pos prior k).le)

/-- Expectation of `(z : ℝ)` directly under `posteriorPredictiveMeasure prior N t k`. -/
theorem integral_natCast_posteriorPredictiveMeasure (prior : GammaPrior) (N t k : ℕ) :
    ∫ z : ℕ, (z : ℝ) ∂posteriorPredictiveMeasure prior N t k =
      posteriorAlpha prior k / posteriorBeta prior N t := by
  have hint :
      ∫ x : ℝ, id x ∂((posteriorPredictiveMeasure prior N t k).map (Nat.cast : ℕ → ℝ)) =
        posteriorAlpha prior k / posteriorBeta prior N t :=
    integral_id_map_cast_posteriorPredictiveMeasure prior N t k
  rw [MeasureTheory.integral_map Measurable.of_discrete.aemeasurable
    measurable_id.aestronglyMeasurable] at hint
  exact hint

/-- Expectation of `(z : ℝ)` directly under `complementPosteriorPredictiveMeasure prior N t k`. -/
theorem integral_natCast_complementPosteriorPredictiveMeasure
    (prior : GammaPrior) (N t k : ℕ) :
    ∫ z : ℕ, (z : ℝ) ∂complementPosteriorPredictiveMeasure prior N t k =
      ((N - 1 : ℕ) : ℝ) * posteriorAlpha prior k / posteriorBeta prior N t := by
  have hint :
      ∫ x : ℝ, id x
          ∂((complementPosteriorPredictiveMeasure prior N t k).map (Nat.cast : ℕ → ℝ)) =
        ((N - 1 : ℕ) : ℝ) * posteriorAlpha prior k / posteriorBeta prior N t :=
    integral_id_map_cast_complementPosteriorPredictiveMeasure prior N t k
  rw [MeasureTheory.integral_map Measurable.of_discrete.aemeasurable
    measurable_id.aestronglyMeasurable] at hint
  exact hint

/-- For $N$ i.i.d. posterior predictive increments drawn from
`posteriorPredictiveMeasure prior N t k`, the joint law of coordinate `i` and the sum of the
remaining $N - 1$ coordinates equals
`(posteriorPredictiveMeasure prior N t k).prod (complementPosteriorPredictiveMeasure prior N t k)`.
-/
theorem map_coord_and_sum_erase_pi_posteriorPredictiveMeasure
    (prior : GammaPrior) (N t k : ℕ) (i : Fin N) :
    (Measure.pi fun _ : Fin N ↦ posteriorPredictiveMeasure prior N t k).map
        (fun z : Fin N → ℕ ↦ (z i, ∑ j ∈ Finset.univ.erase i, z j)) =
      (posteriorPredictiveMeasure prior N t k).prod
        (complementPosteriorPredictiveMeasure prior N t k) := by
  rw [posteriorPredictiveMeasure_def, complementPosteriorPredictiveMeasure_def]
  exact ProbabilityTheory.map_coord_and_sum_erase_pi_negativeBinomialMeasure
    (posteriorAlpha_pos prior k).le
    (posteriorSuccessProb_pos prior N t)
    (posteriorSuccessProb_le_one prior N t) i

/-- Expectation of any bivariate observable `f (z i) (∑ j ≠ i, z j)` under $N$ i.i.d.
posterior predictive increments equals its expectation under the product measure
`(posteriorPredictiveMeasure prior N t k).prod (complementPosteriorPredictiveMeasure prior N t k)`.
-/
theorem integral_pi_posteriorPredictiveMeasure_eq_prod
    (prior : GammaPrior) (N t k : ℕ) (f : ℕ → ℕ → ℝ) (i : Fin N) :
    ∫ z : Fin N → ℕ, f (z i) (∑ j ∈ Finset.univ.erase i, z j)
        ∂(Measure.pi fun _ : Fin N ↦ posteriorPredictiveMeasure prior N t k) =
      ∫ zk : ℕ × ℕ, f zk.1 zk.2
        ∂((posteriorPredictiveMeasure prior N t k).prod
          (complementPosteriorPredictiveMeasure prior N t k)) := by
  rw [posteriorPredictiveMeasure_def, complementPosteriorPredictiveMeasure_def]
  exact ProbabilityTheory.integral_pi_negativeBinomialMeasure_eq_prod
    (posteriorAlpha_pos prior k).le
    (posteriorSuccessProb_pos prior N t)
    (posteriorSuccessProb_le_one prior N t)
    Measurable.of_discrete i

/-- Every observable `f : ℕ → ℝ` with at most linear growth `|f z| ≤ A + B * z` is integrable
with respect to `posteriorPredictiveMeasure prior N t k`. -/
theorem integrable_of_abs_le_linear_posteriorPredictiveMeasure
    (prior : GammaPrior) (N t k : ℕ) {f : ℕ → ℝ}
    (hf : ∃ A B : ℝ, ∀ z : ℕ, |f z| ≤ A + B * (z : ℝ)) :
    MeasureTheory.Integrable f (posteriorPredictiveMeasure prior N t k) := by
  rw [posteriorPredictiveMeasure_def]
  exact ProbabilityTheory.integrable_of_abs_le_linear_negativeBinomialMeasure
    (posteriorAlpha_pos prior k).le
    (posteriorSuccessProb_pos prior N t)
    (posteriorSuccessProb_le_one prior N t) hf

/-- Every bivariate observable `f : ℕ × ℕ → ℝ` with at most linear growth
`|f (z, m)| ≤ A + B * z + C * m` is integrable against the product of
`posteriorPredictiveMeasure prior N t k` and
`complementPosteriorPredictiveMeasure prior N t k`. -/
theorem integrable_prod_of_abs_le_linear_posteriorPredictiveMeasure
    (prior : GammaPrior) (N t k : ℕ) {f : ℕ × ℕ → ℝ}
    (hf : ∃ A B C : ℝ, ∀ z m : ℕ, |f (z, m)| ≤ A + B * (z : ℝ) + C * (m : ℝ)) :
    MeasureTheory.Integrable f
      ((posteriorPredictiveMeasure prior N t k).prod
        (complementPosteriorPredictiveMeasure prior N t k)) := by
  rw [posteriorPredictiveMeasure_def, complementPosteriorPredictiveMeasure_def]
  exact ProbabilityTheory.integrable_prod_of_abs_le_linear_negativeBinomialMeasure
    (posteriorAlpha_pos prior k).le
    (mul_nonneg (Nat.cast_nonneg (N - 1)) (posteriorAlpha_pos prior k).le)
    (posteriorSuccessProb_pos prior N t)
    (posteriorSuccessProb_le_one prior N t) hf

/-! ### Stochastic Monotonicity of the Posterior Predictive Distribution (Lemma 1) -/

/-- **Lemma 1**: For fixed prior, number of systems $N$, and
decision epoch $t$, the posterior predictive distribution is stochastically increasing in the
cumulative increment count $k$ in the usual first-order stochastic order (`0 ≤ k₁ ≤ k₂`). -/
theorem posteriorPredictiveMeasure_stochastically_increasing
    (prior : GammaPrior) (N t : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    ProbabilityTheory.IsStochasticallyDominated
      (posteriorPredictiveMeasure prior N t k₁)
      (posteriorPredictiveMeasure prior N t k₂) := by
  rw [posteriorPredictiveMeasure_def, posteriorPredictiveMeasure_def]
  exact ProbabilityTheory.isStochasticallyDominated_negativeBinomialMeasure
    (posteriorAlpha_pos prior k₁).le
    (posteriorAlpha_mono prior hk)
    (posteriorSuccessProb_pos prior N t)
    (posteriorSuccessProb_le_one prior N t)

/-- Expectation monotonicity for Lemma 1: if $k_1 \le k_2$
and $\varphi : \mathbb{N} \to \mathbb{R}$ is monotone and integrable against both posterior
predictive laws, then $\mathbb{E}[\varphi(Z(k_1))] \le \mathbb{E}[\varphi(Z(k_2))]$. -/
theorem integral_posteriorPredictiveMeasure_mono
    (prior : GammaPrior) (N t : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {φ : ℕ → ℝ} (hφ : Monotone φ)
    (h1 : MeasureTheory.Integrable φ (posteriorPredictiveMeasure prior N t k₁))
    (h2 : MeasureTheory.Integrable φ (posteriorPredictiveMeasure prior N t k₂)) :
    ∫ z, φ z ∂posteriorPredictiveMeasure prior N t k₁ ≤
      ∫ z, φ z ∂posteriorPredictiveMeasure prior N t k₂ :=
  (posteriorPredictiveMeasure_stochastically_increasing prior N t hk).integral_le_of_monotone
    hφ Measurable.of_discrete h1 h2

/-- Expectation antitonicity for Lemma 1: if $k_1 \le k_2$
and $\varphi : \mathbb{N} \to \mathbb{R}$ is antitone and integrable against both posterior
predictive laws, then $\mathbb{E}[\varphi(Z(k_2))] \le \mathbb{E}[\varphi(Z(k_1))]$. -/
theorem integral_posteriorPredictiveMeasure_anti
    (prior : GammaPrior) (N t : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {φ : ℕ → ℝ} (hφ : Antitone φ)
    (h1 : MeasureTheory.Integrable φ (posteriorPredictiveMeasure prior N t k₁))
    (h2 : MeasureTheory.Integrable φ (posteriorPredictiveMeasure prior N t k₂)) :
    ∫ z, φ z ∂posteriorPredictiveMeasure prior N t k₂ ≤
      ∫ z, φ z ∂posteriorPredictiveMeasure prior N t k₁ :=
  (posteriorPredictiveMeasure_stochastically_increasing prior N t hk).integral_le_of_antitone
    hφ Measurable.of_discrete h1 h2

/-- For fixed prior, $N$, and $t$, the complement posterior predictive distribution for the
remaining $N - 1$ systems is stochastically increasing in $k$ (`0 ≤ k₁ ≤ k₂`). -/
theorem complementPosteriorPredictiveMeasure_stochastically_increasing
    (prior : GammaPrior) (N t : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    ProbabilityTheory.IsStochasticallyDominated
      (complementPosteriorPredictiveMeasure prior N t k₁)
      (complementPosteriorPredictiveMeasure prior N t k₂) := by
  rw [complementPosteriorPredictiveMeasure_def, complementPosteriorPredictiveMeasure_def]
  exact ProbabilityTheory.isStochasticallyDominated_negativeBinomialMeasure
    (mul_nonneg (Nat.cast_nonneg (N - 1)) (posteriorAlpha_pos prior k₁).le)
    (mul_le_mul_of_nonneg_left (posteriorAlpha_mono prior hk) (Nat.cast_nonneg (N - 1)))
    (posteriorSuccessProb_pos prior N t)
    (posteriorSuccessProb_le_one prior N t)

/-- Joint bivariate stochastic dominance on $\mathbb{N} \times \mathbb{N}$: for fixed prior,
$N$, and $t$, the product law of `(Z, K)` (`posteriorPredictiveMeasure` paired with
`complementPosteriorPredictiveMeasure`) is stochastically increasing in $k$ (`0 ≤ k₁ ≤ k₂`). -/
theorem prod_posteriorPredictiveMeasure_stochastically_increasing
    (prior : GammaPrior) (N t : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    ProbabilityTheory.IsStochasticallyDominated
      ((posteriorPredictiveMeasure prior N t k₁).prod
        (complementPosteriorPredictiveMeasure prior N t k₁))
      ((posteriorPredictiveMeasure prior N t k₂).prod
        (complementPosteriorPredictiveMeasure prior N t k₂)) := by
  rw [posteriorPredictiveMeasure_def, posteriorPredictiveMeasure_def,
    complementPosteriorPredictiveMeasure_def, complementPosteriorPredictiveMeasure_def]
  exact ProbabilityTheory.isStochasticallyDominated_prod_negativeBinomialMeasure
    (posteriorAlpha_pos prior k₁).le
    (posteriorAlpha_mono prior hk)
    (mul_nonneg (Nat.cast_nonneg (N - 1)) (posteriorAlpha_pos prior k₁).le)
    (mul_le_mul_of_nonneg_left (posteriorAlpha_mono prior hk) (Nat.cast_nonneg (N - 1)))
    (posteriorSuccessProb_pos prior N t)
    (posteriorSuccessProb_le_one prior N t)

/-- Bivariate expectation monotonicity for $(Z, K)$: if $k_1 \le k_2$ and
$\varphi : \mathbb{N} \times \mathbb{N} \to \mathbb{R}$ is coordinatewise monotone and
integrable against both product laws, then $\mathbb{E}[\varphi(Z(k_1), K(k_1))] \le
\mathbb{E}[\varphi(Z(k_2), K(k_2))]$. -/
theorem integral_prod_posteriorPredictiveMeasure_mono
    (prior : GammaPrior) (N t : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {φ : ℕ × ℕ → ℝ} (hφ : Monotone φ)
    (h1 : MeasureTheory.Integrable φ
      ((posteriorPredictiveMeasure prior N t k₁).prod
        (complementPosteriorPredictiveMeasure prior N t k₁)))
    (h2 : MeasureTheory.Integrable φ
      ((posteriorPredictiveMeasure prior N t k₂).prod
        (complementPosteriorPredictiveMeasure prior N t k₂))) :
    ∫ zk, φ zk ∂((posteriorPredictiveMeasure prior N t k₁).prod
        (complementPosteriorPredictiveMeasure prior N t k₁)) ≤
      ∫ zk, φ zk ∂((posteriorPredictiveMeasure prior N t k₂).prod
        (complementPosteriorPredictiveMeasure prior N t k₂)) :=
  (prod_posteriorPredictiveMeasure_stochastically_increasing prior N t hk).integral_le_of_monotone
    hφ Measurable.of_discrete h1 h2

/-- Bivariate expectation antitonicity for $(Z, K)$: if $k_1 \le k_2$ and
$\varphi : \mathbb{N} \times \mathbb{N} \to \mathbb{R}$ is coordinatewise antitone and
integrable against both product laws, then $\mathbb{E}[\varphi(Z(k_2), K(k_2))] \le
\mathbb{E}[\varphi(Z(k_1), K(k_1))]$. -/
theorem integral_prod_posteriorPredictiveMeasure_anti
    (prior : GammaPrior) (N t : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {φ : ℕ × ℕ → ℝ} (hφ : Antitone φ)
    (h1 : MeasureTheory.Integrable φ
      ((posteriorPredictiveMeasure prior N t k₁).prod
        (complementPosteriorPredictiveMeasure prior N t k₁)))
    (h2 : MeasureTheory.Integrable φ
      ((posteriorPredictiveMeasure prior N t k₂).prod
        (complementPosteriorPredictiveMeasure prior N t k₂))) :
    ∫ zk, φ zk ∂((posteriorPredictiveMeasure prior N t k₂).prod
        (complementPosteriorPredictiveMeasure prior N t k₂)) ≤
      ∫ zk, φ zk ∂((posteriorPredictiveMeasure prior N t k₁).prod
        (complementPosteriorPredictiveMeasure prior N t k₁)) :=
  (prod_posteriorPredictiveMeasure_stochastically_increasing prior N t hk).integral_le_of_antitone
    hφ Measurable.of_discrete h1 h2

/-- For fixed prior, $N$, and $t$, the posterior predictive mean
$\mathbb{E}[Z(k)] = (\alpha_0 + k) / (\beta_0 + N \cdot t)$ is strictly increasing in $k$. -/
theorem integral_id_map_cast_posteriorPredictiveMeasure_strictMono
    (prior : GammaPrior) (N t : ℕ) :
    StrictMono fun k : ℕ ↦
      ∫ x, x ∂((posteriorPredictiveMeasure prior N t k).map (Nat.cast : ℕ → ℝ)) := by
  intro k₁ k₂ hk
  dsimp only
  rw [integral_id_map_cast_posteriorPredictiveMeasure,
    integral_id_map_cast_posteriorPredictiveMeasure]
  exact div_lt_div_of_pos_right
    (posteriorAlpha_strictMono prior hk) (posteriorBeta_pos prior N t)

/-- Closed-form strict upper-tail probability
`(posteriorPredictiveMeasure prior N t k).real {z | 0 < z}` as $1 - p^{\alpha_0 + k}$. -/
theorem posteriorPredictiveMeasure_real_Ioi_zero_eq (prior : GammaPrior) (N t k : ℕ) :
    (posteriorPredictiveMeasure prior N t k).real {z : ℕ | (0 : ℤ) < (z : ℤ)} =
      1 - Real.rpow (posteriorSuccessProb prior N t) (posteriorAlpha prior k) := by
  have hset : {z : ℕ | (0 : ℤ) < (z : ℤ)} = ({0} : Set ℕ)ᶜ := by
    ext z
    simp [Nat.pos_iff_ne_zero]
  rw [hset, measureReal_compl MeasurableSet.of_discrete, probReal_univ,
    posteriorPredictiveMeasure_def,
    TauCeti.Probability.negativeBinomialMeasure_real_singleton
      (posteriorAlpha_pos prior k).le
      (posteriorSuccessProb_pos prior N t)
      (posteriorSuccessProb_le_one prior N t) 0,
    TauCeti.Probability.negativeBinomialWeightReal_eq_coeff
      (posteriorAlpha_pos prior k).le 0]
  simp

/-- Strict monotonicity of the upper-tail probability `P(Z(k) > 0)` in $k$ for any prior, $N$,
and $t$. -/
theorem posteriorPredictiveMeasure_real_Ioi_zero_strictMono (prior : GammaPrior) (N t : ℕ) :
    StrictMono fun k : ℕ ↦
      (posteriorPredictiveMeasure prior N t k).real {z : ℕ | (0 : ℤ) < (z : ℤ)} := by
  intro k₁ k₂ hk
  dsimp only
  rw [posteriorPredictiveMeasure_real_Ioi_zero_eq, posteriorPredictiveMeasure_real_Ioi_zero_eq]
  have hrpow :
      Real.rpow (posteriorSuccessProb prior N t) (posteriorAlpha prior k₂) <
        Real.rpow (posteriorSuccessProb prior N t) (posteriorAlpha prior k₁) :=
    Real.rpow_lt_rpow_of_exponent_gt
      (posteriorSuccessProb_pos prior N t)
      (posteriorSuccessProb_lt_one prior N t)
      (posteriorAlpha_strictMono prior hk)
  linarith

/-- Non-vacuity witness for Lemma 1: there exist a prior,
system count $N$, epoch $t$, increment counts $k_1 < k_2$, and threshold $a \in \mathbb{Z}$
such that the strict upper-tail probability increases strictly. -/
theorem exists_strict_posteriorPredictive_tail_increase :
    ∃ (prior : GammaPrior) (N t k₁ k₂ : ℕ) (a : ℤ),
      k₁ < k₂ ∧
        (posteriorPredictiveMeasure prior N t k₁).real {z : ℕ | a < (z : ℤ)} <
          (posteriorPredictiveMeasure prior N t k₂).real {z : ℕ | a < (z : ℤ)} :=
  ⟨⟨1, 1, one_pos, one_pos⟩, 1, 0, 0, 1, 0, Nat.zero_lt_one,
    posteriorPredictiveMeasure_real_Ioi_zero_strictMono
      ⟨1, 1, one_pos, one_pos⟩ 1 0 Nat.zero_lt_one⟩

/-- Sharpness witness for Lemma 1: whenever $k_1 < k_2$,
`posteriorPredictiveMeasure prior N t k₂` is not stochastically dominated by
`posteriorPredictiveMeasure prior N t k₁`. -/
theorem not_isStochasticallyDominated_posteriorPredictive_of_lt
    (prior : GammaPrior) (N t : ℕ) {k₁ k₂ : ℕ} (hk : k₁ < k₂) :
    ¬ ProbabilityTheory.IsStochasticallyDominated
        (posteriorPredictiveMeasure prior N t k₂)
        (posteriorPredictiveMeasure prior N t k₁) := by
  intro hdom
  have h1 : MeasureTheory.Integrable (Nat.cast : ℕ → ℝ)
      (posteriorPredictiveMeasure prior N t k₁) :=
    integrable_of_abs_le_linear_posteriorPredictiveMeasure prior N t k₁
      ⟨0, 1, fun z ↦ by simp⟩
  have h2 : MeasureTheory.Integrable (Nat.cast : ℕ → ℝ)
      (posteriorPredictiveMeasure prior N t k₂) :=
    integrable_of_abs_le_linear_posteriorPredictiveMeasure prior N t k₂
      ⟨0, 1, fun z ↦ by simp⟩
  have hle := hdom.integral_le_of_monotone
    Nat.mono_cast Measurable.of_discrete h2 h1
  rw [integral_natCast_posteriorPredictiveMeasure,
    integral_natCast_posteriorPredictiveMeasure] at hle
  have hlt :
      posteriorAlpha prior k₁ / posteriorBeta prior N t <
        posteriorAlpha prior k₂ / posteriorBeta prior N t :=
    div_lt_div_of_pos_right (posteriorAlpha_strictMono prior hk) (posteriorBeta_pos prior N t)
  exact hlt.not_ge hle

end Papers.arxiv_2308_12670

end
