module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Sypherd, Nathan Stromberg, Richard
   Nock, Visar Berisha, Lalitha Sankar, "Smoothly Giving up: Robustness for Simple Models",
   arXiv:2302.09114 (v1), https://arxiv.org/abs/2302.09114v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.BiasedRademacher
public import PaperLib.Probability.ExtremeValue.AngularDependence
public import PaperLib.Statistics.Classification.AlphaLoss
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Robustness for Linear Models via Margin Alpha-Loss Upper Bounds

This module formalizes Section 4 (`\eqref{eq:cleanalpharisklogisticmodel}`–%
`\eqref{eq:taylorlagrangeupperboundsinequality}`) and Appendix A.2
(`\ref{appendix:taylorlagrangeupperbound}`, Lemmas 3 & 4 and Theorem 2) of Tyler Sypherd,
Nathan Stromberg, Richard Nock, Visar Berisha, and Lalitha Sankar, *Smoothly Giving up: Robustness
for Simple Models* (`arXiv:2302.09114v1`).

## Main declarations

- `paramBall`, `paramBall_def`, `mem_paramBall_iff`, `norm_le_sqrt_of_mem_Icc`,
  `abs_inner_smul_le_of_mem_paramBall`: Euclidean parameter ball $\mathbb{B}_d(r)$ in
  `EuclideanSpace ℝ (Fin d)` and normalized-feature margin bounds.
- `cleanAlphaRisk`, `noisyAlphaRisk`, `noisyAlphaRisk_eq_rademacher`, `cleanAlphaRiskGrad`,
  `noisyAlphaRiskGrad`, `hasGradientAt_cleanAlphaRisk`, `hasGradientAt_noisyAlphaRisk`,
  `inner_cleanAlphaRiskGrad_single`, `inner_noisyAlphaRiskGrad_single`,
  `noisyAlphaRiskGrad_one_eq`, `noisyAlphaRiskGrad_top_eq`: clean and noisy $\alpha$-risks,
  Rademacher representation via `ProbabilityTheory.biasedRademacherMeasure`, Fréchet gradients via
  dominated differentiation, coordinate partials, and $\alpha \in \{1, \top\}$ reductions.
- `lemma3_second_deriv_bound`, `lemma3_second_deriv_strictBound`, `lemma4_third_deriv_bound`,
  `lemma4_third_deriv_strictBound`: second- and third-derivative comparisons between $\alpha = \top$
  and $\alpha = 1$.
- `theorem_2_erratum_stationarity_top_unsatisfiable`,
  `theorem_2_erratum_stationarity_one_unsatisfiable`,
  `theorem_2_erratum_stationarity_unsatisfiable`, `theorem_2_erratum_third_deriv_not_antitone`:
  disproofs of the two statement/proof issues in `Theorem \ref{thm:taylorlagrangeupperbound}`.
- `theorem_2_repaired_grad_diff_bound`, `theorem_2_repaired_grad_bound_one_of_eq_zero`,
  `abs_marginAlphaLossDeriv3_top_lt_one_of_le`, `theorem_2_repaired_ratio_bound`,
  `theorem_2_nonvacuity_witness`, `theorem_2_nonvacuity_witness_two_dim`: repaired upper bounds
  (using `ProbabilityTheory.linftyNorm`) and concrete non-vacuity witnesses.

## Source correspondence

Anchored to `main.tex` (`arXiv:2302.09114v1`):

- Section 4:
  - Parameter ball $\mathbb{B}_d(r)$, $\ell_\infty$ norm (`ProbabilityTheory.linftyNorm`), and
    normalized-feature bound $\|X\|_2 \le \sqrt{d}$, $|\langle yx, \theta \rangle| \le r \sqrt{d}$:
    `paramBall`, `norm_le_sqrt_of_mem_Icc`, `abs_inner_smul_le_of_mem_paramBall`.
  - `\eqref{eq:cleanalpharisklogisticmodel}`–`\eqref{eq:noisyalpharisklogisticmodel}`:
    `cleanAlphaRisk`, `noisyAlphaRisk`, `noisyAlphaRisk_eq_rademacher` (via
    `ProbabilityTheory.biasedRademacherMeasure`).
  - `\eqref{eq:gradientofmarginbasedalphaloss}`–`\eqref{eq:gradientnoisyalphariskusefulform}`:
    `cleanAlphaRiskGrad`, `noisyAlphaRiskGrad`, `hasGradientAt_cleanAlphaRisk`,
    `hasGradientAt_noisyAlphaRisk`, `inner_cleanAlphaRiskGrad_single`,
    `inner_noisyAlphaRiskGrad_single`.
  - `Theorem \ref{thm:taylorlagrangeupperbound}` (`\eqref{eq:taylorlagrangeupperboundassumption}`–%
    `\eqref{eq:taylorlagrangeupperboundsinequality}`): `theorem_2_repaired_grad_diff_bound`,
    `theorem_2_repaired_grad_bound_one_of_eq_zero`, `theorem_2_repaired_ratio_bound`.
- Appendix A.2:
  - `Lemma \ref{lemma:secondderivativemarginalphalossbound}` and
    `Lemma \ref{lemma:thirdderivativemarginalphalossbound}`: `lemma3_second_deriv_bound`,
    `lemma3_second_deriv_strictBound`, `lemma4_third_deriv_bound`,
    `lemma4_third_deriv_strictBound`.
  - `\eqref{eq:noisyfirstorderequationforone}`, `\eqref{eq:noisyfirstorderequationforinfinity}`,
    `\eqref{eq:upperboundradiusone}`, and `\eqref{eq:upperboundradiusinfinity}`:
    `noisyAlphaRiskGrad_one_eq`, `noisyAlphaRiskGrad_top_eq`, `theorem_2_repaired_grad_diff_bound`.

## Formalization Notes

Two formal discrepancies occur in `Theorem \ref{thm:taylorlagrangeupperbound}` and its proof in
Appendix A.2 (`arXiv:2302.09114v1`):

1. **Unsatisfiability of the stationary-point condition in the high-margin regime**:
   `Theorem \ref{thm:taylorlagrangeupperbound}` assumes $0 < p < 1/2$,
   $\nabla_\theta R_1^p(\hat{\theta}^1) = \mathbf{0} =
   \nabla_\theta R_\infty^p(\hat{\theta}^\infty)$,
   and $\langle yx, \hat{\theta}^\infty \rangle \ge \langle yx, \hat{\theta}^1 \rangle >
   \ln(2 + \sqrt{3})$ across the support. Because
   $\nabla_\theta R_\infty^p(\theta) = (1 - 2p)\,\mathbb{E}[\tilde{l}^{\infty'}(\langle YX,
   \theta \rangle) YX]$ and $\tilde{l}^{\infty'}(z) = -\sigma(z)\sigma(-z) < 0$ for every
   $z \in \mathbb{R}$, taking the inner product with $\hat{\theta}^\infty$ yields
   $\langle \nabla_\theta R_\infty^p(\hat{\theta}^\infty), \hat{\theta}^\infty \rangle < 0$
   whenever $\langle YX, \hat{\theta}^\infty \rangle > \ln(2 + \sqrt{3})$ almost surely on a
   probability space (`theorem_2_erratum_stationarity_top_unsatisfiable`). Likewise, for
   $\alpha = 1$, $\tilde{l}^{1'}(z) + p = p - \sigma(-z) > 0$ for all $z > \ln(2 + \sqrt{3})$
   whenever $p \ge (3 - \sqrt{3})/6$, so $\nabla_\theta R_1^p(\hat{\theta}^1) \neq \mathbf{0}$ in
   that noise regime as well (`theorem_2_erratum_stationarity_one_unsatisfiable`). Replacing the
   stationarity hypothesis $\nabla_\theta R_\alpha^p(\hat{\theta}^\alpha) = \mathbf{0}$ with the
   gradient difference $\nabla_\theta R_\alpha^p(\theta^*) -
   \nabla_\theta R_\alpha^p(\hat{\theta}^\alpha)$ yields a non-vacuous theorem
   (`theorem_2_repaired_grad_diff_bound`, `theorem_2_nonvacuity_witness`) that reduces directly to
   $\nabla_\theta R_\alpha^p(\theta^*)$ whenever a stationary point exists (e.g., $\alpha = 1$ with
   $p < (3 - \sqrt{3})/6$ in `theorem_2_repaired_grad_bound_one_of_eq_zero`).
2. **Non-monotonicity of $|\tilde{l}^{\infty'''}(z)|$ on $(\ln(2 + \sqrt{3}), \infty)$**:
   Appendix A.2 asserts that $|\tilde{l}^{\infty'''}(z)|$ is monotonically decreasing for
   $z > \ln(2 + \sqrt{3})$. In fact, with $u = \sigma(z)\sigma(-z) \in (0, 1/6)$ for
   $z > \ln(2 + \sqrt{3})$, one has $|\tilde{l}^{\infty'''}(z)| = u(1 - 6u)$, which vanishes at
   $z = \ln(2 + \sqrt{3})$ ($u = 1/6$) and strictly increases on $(\ln(2 + \sqrt{3}),
   \ln(5 + 2\sqrt{6}))$ up to its local maximum $1/24$ at $u = 1/12$; concretely,
   $|\tilde{l}^{\infty'''}(\ln 4)| = 4/625 < 5/216 = |\tilde{l}^{\infty'''}(\ln 5)|$
   (`theorem_2_erratum_third_deriv_not_antitone`). Both conclusions of
   `Theorem \ref{thm:taylorlagrangeupperbound}` nevertheless hold: the $\alpha = \infty$
   gradient-difference bound follows from the first-order Mean Value Theorem using the strict
   antitonicity of $|\tilde{l}^{\infty''}|$ on $(\ln(2 + \sqrt{3}), \infty)$ together with
   $0 \le d r^2 |\tilde{l}^{\infty'''}(z_\infty^*)|$, and the strict ratio inequality
   `\eqref{eq:taylorlagrangeupperboundsinequality}` holds via the quadratic bound $w(1 - 6w) \le
   1/24$ (`theorem_2_repaired_ratio_bound`).
-/

public section

open Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2302_09114

/-! ### Linear model parameter ball, norms, and feature bounds -/

section LinearModelGeometry

/-- The Euclidean closed parameter ball $\mathbb{B}_d(r) := \{\theta \in \mathbb{R}^d :
\|\theta\|_2 \le r\}$. -/
noncomputable def paramBall (d : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.closedBall 0 r

/-- Definitional expansion of `paramBall`. -/
theorem paramBall_def (d : ℕ) (r : ℝ) :
    paramBall d r = Metric.closedBall 0 r := by
  rfl

/-- Membership in `paramBall d r` is equivalent to `‖θ‖ ≤ r`. -/
@[simp, grind =]
theorem mem_paramBall_iff {d : ℕ} {r : ℝ} {θ : EuclideanSpace ℝ (Fin d)} :
    θ ∈ paramBall d r ↔ ‖θ‖ ≤ r := by
  simp [paramBall_def]

/-- Any feature vector $x \in [0, 1]^d$ satisfies $\|x\|_2 \le \sqrt{d}$. -/
theorem norm_le_sqrt_of_mem_Icc {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin d, x.ofLp i ∈ Set.Icc 0 1) :
    ‖x‖ ≤ Real.sqrt d := by
  apply Real.le_sqrt_of_sq_le
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    ∑ i : Fin d, (x i) ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h1 : 0 ≤ x.ofLp i := (hx i).1
      have h2 : x.ofLp i ≤ 1 := (hx i).2
      change (x.ofLp i) ^ 2 ≤ 1
      nlinarith
    _ = d := by simp

/-- For any normalized feature vector $x \in [0, 1]^d$, binary label $y \in \{-1, +1\}$, and
parameter vector $\theta \in \mathbb{B}_d(r)$, the margin satisfies
$|\langle yx, \theta \rangle| \le r \sqrt{d}$. -/
theorem abs_inner_smul_le_of_mem_paramBall {d : ℕ} {r y : ℝ} {x θ : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin d, x.ofLp i ∈ Set.Icc 0 1) (hy : y = 1 ∨ y = -1)
    (hθ : θ ∈ paramBall d r) :
    |inner ℝ (y • x) θ| ≤ r * Real.sqrt d := by
  have hy1 : |y| = 1 := by
    rcases hy with rfl | rfl <;> norm_num
  have hx_norm : ‖x‖ ≤ Real.sqrt d := norm_le_sqrt_of_mem_Icc hx
  have hθ_norm : ‖θ‖ ≤ r := mem_paramBall_iff.mp hθ
  rw [← Real.norm_eq_abs]
  calc
    ‖inner ℝ (y • x) θ‖ ≤ ‖y • x‖ * ‖θ‖ := norm_inner_le_norm (y • x) θ
    _ = |y| * ‖x‖ * ‖θ‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ = ‖x‖ * ‖θ‖ := by rw [hy1, one_mul]
    _ ≤ Real.sqrt d * r :=
      mul_le_mul hx_norm hθ_norm (norm_nonneg θ) (Real.sqrt_nonneg d)
    _ = r * Real.sqrt d := mul_comm _ _

end LinearModelGeometry

/-! ### Rademacher label-flip measure, clean and noisy alpha-risks, and gradients -/

section RisksAndGradients

/-- The clean $\alpha$-risk $R_\alpha(\theta) := \mathbb{E}_{X, Y}[\tilde{l}^\alpha(\langle YX,
\theta \rangle)]$ under a linear model. -/
noncomputable def cleanAlphaRisk {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (α : ℝ≥0∞) (μ : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ ω, ProbabilityTheory.marginAlphaLoss α (inner ℝ (Y ω • X ω) θ) ∂μ

/-- Definitional expansion of `cleanAlphaRisk`. -/
theorem cleanAlphaRisk_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (α : ℝ≥0∞) (μ : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    cleanAlphaRisk α μ X Y θ =
      ∫ ω, ProbabilityTheory.marginAlphaLoss α (inner ℝ (Y ω • X ω) θ) ∂μ := by
  rfl

/-- The noisy $\alpha$-risk $R_\alpha^p(\theta) := (1 - p) R_\alpha(\theta) + p R_\alpha(-\theta)$
under symmetric label noise rate $p$. -/
noncomputable def noisyAlphaRisk {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (α : ℝ≥0∞) (p : ℝ) (μ : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 - p) * cleanAlphaRisk α μ X Y θ + p * cleanAlphaRisk α μ X Y (-θ)

/-- Definitional expansion of `noisyAlphaRisk`. -/
theorem noisyAlphaRisk_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (α : ℝ≥0∞) (p : ℝ) (μ : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    noisyAlphaRisk α p μ X Y θ =
      (1 - p) * cleanAlphaRisk α μ X Y θ + p * cleanAlphaRisk α μ X Y (-θ) := by
  rfl

/-- Equivalence of `noisyAlphaRisk` with the nested Rademacher expectation
$\mathbb{E}_{X, Y}[\mathbb{E}_{\tau \sim \mathrm{Rad}(p)}[\tilde{l}^\alpha(\langle -\tau YX,
\theta \rangle)]]$ over `ProbabilityTheory.biasedRademacherMeasure (2 * p - 1)`. -/
theorem noisyAlphaRisk_eq_rademacher {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (α : ℝ≥0∞) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (μ : Measure Ω)
    (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (h_int₁ : Integrable
      (fun ω ↦ ProbabilityTheory.marginAlphaLoss α (inner ℝ (Y ω • X ω) θ)) μ)
    (h_int₂ : Integrable
      (fun ω ↦ ProbabilityTheory.marginAlphaLoss α (inner ℝ (Y ω • X ω) (-θ))) μ) :
    noisyAlphaRisk α p μ X Y θ =
      ∫ ω, ∫ τ, ProbabilityTheory.marginAlphaLoss α (inner ℝ ((-τ) • (Y ω • X ω)) θ)
        ∂(ProbabilityTheory.biasedRademacherMeasure (2 * p - 1)) ∂μ := by
  have hq : 2 * p - 1 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h_inner (ω : Ω) :
      ∫ τ, ProbabilityTheory.marginAlphaLoss α (inner ℝ ((-τ) • (Y ω • X ω)) θ)
          ∂(ProbabilityTheory.biasedRademacherMeasure (2 * p - 1)) =
        (1 - p) * ProbabilityTheory.marginAlphaLoss α (inner ℝ (Y ω • X ω) θ) +
          p * ProbabilityTheory.marginAlphaLoss α (inner ℝ (Y ω • X ω) (-θ)) := by
    rw [ProbabilityTheory.integral_biasedRademacherMeasure hq]
    simp only [smul_eq_mul, neg_neg, one_smul, neg_one_smul, inner_neg_left, inner_neg_right]
    ring_nf
  simp_rw [h_inner]
  rw [integral_add (h_int₁.const_mul (1 - p)) (h_int₂.const_mul p),
    integral_const_mul, integral_const_mul, noisyAlphaRisk_def,
    cleanAlphaRisk_def, cleanAlphaRisk_def]

/-- Gradient of the clean $\alpha$-risk:
$\nabla_\theta R_\alpha(\theta) = \mathbb{E}_{X, Y}[\tilde{l}^{\alpha'}(\langle YX, \theta \rangle)
Y X]$. -/
noncomputable def cleanAlphaRiskGrad {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (α : ℝ≥0∞) (μ : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ ω, ProbabilityTheory.marginAlphaLossDeriv α (inner ℝ (Y ω • X ω) θ) • (Y ω • X ω) ∂μ

/-- Definitional expansion of `cleanAlphaRiskGrad`. -/
theorem cleanAlphaRiskGrad_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (α : ℝ≥0∞) (μ : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    cleanAlphaRiskGrad α μ X Y θ =
      ∫ ω, ProbabilityTheory.marginAlphaLossDeriv α (inner ℝ (Y ω • X ω) θ) • (Y ω • X ω) ∂μ := by
  rfl

/-- Gradient of the noisy $\alpha$-risk:
$\nabla_\theta R_\alpha^p(\theta) = \mathbb{E}_{X, Y}[((1 - p)\tilde{l}^{\alpha'}(\langle YX,
\theta \rangle) - p\tilde{l}^{\alpha'}(\langle -YX, \theta \rangle)) Y X]$. -/
noncomputable def noisyAlphaRiskGrad {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (α : ℝ≥0∞) (p : ℝ) (μ : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ ω, ((1 - p) * ProbabilityTheory.marginAlphaLossDeriv α (inner ℝ (Y ω • X ω) θ) -
    p * ProbabilityTheory.marginAlphaLossDeriv α (inner ℝ (-(Y ω • X ω)) θ)) • (Y ω • X ω) ∂μ

/-- Definitional expansion of `noisyAlphaRiskGrad`. -/
theorem noisyAlphaRiskGrad_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (α : ℝ≥0∞) (p : ℝ) (μ : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    noisyAlphaRiskGrad α p μ X Y θ =
      ∫ ω, ((1 - p) * ProbabilityTheory.marginAlphaLossDeriv α (inner ℝ (Y ω • X ω) θ) -
        p * ProbabilityTheory.marginAlphaLossDeriv α (inner ℝ (-(Y ω • X ω)) θ)) •
        (Y ω • X ω) ∂μ := by
  rfl

private lemma ae_norm_smul_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {μ : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX_norm : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ Real.sqrt d)
    {Y : Ω → ℝ} (hY_pm : ∀ ω, Y ω = 1 ∨ Y ω = -1) :
    ∀ᵐ ω ∂μ, ‖Y ω • X ω‖ ≤ Real.sqrt d := by
  filter_upwards [hX_norm] with ω hω
  have hy1 : |Y ω| = 1 := by
    rcases hY_pm ω with h | h <;> rw [h] <;> norm_num
  rw [norm_smul, Real.norm_eq_abs, hy1, one_mul]
  exact hω

private lemma integrable_smul_feature {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX_meas : AEStronglyMeasurable X μ)
    (hX_norm : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ Real.sqrt d)
    {Y : Ω → ℝ} (hY_meas : AEStronglyMeasurable Y μ)
    (hY_pm : ∀ ω, Y ω = 1 ∨ Y ω = -1) :
    Integrable (fun ω ↦ Y ω • X ω) μ :=
  (integrable_const (Real.sqrt d)).mono' (hY_meas.smul hX_meas) (ae_norm_smul_le hX_norm hY_pm)

private lemma continuous_marginAlphaLossDeriv (α : ℝ≥0∞) :
    Continuous (ProbabilityTheory.marginAlphaLossDeriv α) :=
  continuous_iff_continuousAt.mpr fun z ↦
    (ProbabilityTheory.hasDerivAt_marginAlphaLossDeriv α z).continuousAt

private lemma aestronglyMeasurable_margin_inner {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX_meas : AEStronglyMeasurable X μ)
    {Y : Ω → ℝ} (hY_meas : AEStronglyMeasurable Y μ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    AEStronglyMeasurable (fun ω ↦ inner ℝ (Y ω • X ω) θ) μ :=
  (continuous_id.inner continuous_const).comp_aestronglyMeasurable (hY_meas.smul hX_meas)

private lemma integrable_loss_feature {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {α : ℝ≥0∞} (hα : 0 < α) {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX_meas : AEStronglyMeasurable X μ)
    (hX_norm : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ Real.sqrt d)
    {Y : Ω → ℝ} (hY_meas : AEStronglyMeasurable Y μ)
    (hY_pm : ∀ ω, Y ω = 1 ∨ Y ω = -1)
    (θ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ ProbabilityTheory.marginAlphaLoss α (inner ℝ (Y ω • X ω) θ)) μ := by
  let R := Real.sqrt d * ‖θ‖
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    (ProbabilityTheory.continuous_marginAlphaLoss hα).continuousOn
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ ProbabilityTheory.marginAlphaLoss α (inner ℝ (Y ω • X ω) θ)) μ :=
    (ProbabilityTheory.continuous_marginAlphaLoss hα).comp_aestronglyMeasurable
      (aestronglyMeasurable_margin_inner hX_meas hY_meas θ)
  refine (integrable_const (max C 0)).mono' hmeas ?_
  filter_upwards [ae_norm_smul_le hX_norm hY_pm] with ω hω
  have hinner : inner ℝ (Y ω • X ω) θ ∈ Set.Icc (-R) R := by
    rw [Set.mem_Icc, ← abs_le, ← Real.norm_eq_abs]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hω (norm_nonneg θ))
  exact (hC _ hinner).trans (le_max_left C 0)

private lemma integrable_deriv_smul_feature {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (α : ℝ≥0∞) {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX_meas : AEStronglyMeasurable X μ)
    (hX_norm : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ Real.sqrt d)
    {Y : Ω → ℝ} (hY_meas : AEStronglyMeasurable Y μ)
    (hY_pm : ∀ ω, Y ω = 1 ∨ Y ω = -1)
    (θ : EuclideanSpace ℝ (Fin d)) :
    Integrable
      (fun ω ↦ ProbabilityTheory.marginAlphaLossDeriv α (inner ℝ (Y ω • X ω) θ) •
        (Y ω • X ω)) μ := by
  let R := Real.sqrt d * ‖θ‖
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    (continuous_marginAlphaLossDeriv α).continuousOn
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ ProbabilityTheory.marginAlphaLossDeriv α (inner ℝ (Y ω • X ω) θ) •
        (Y ω • X ω)) μ :=
    ((continuous_marginAlphaLossDeriv α).comp_aestronglyMeasurable
      (aestronglyMeasurable_margin_inner hX_meas hY_meas θ)).smul (hY_meas.smul hX_meas)
  refine (integrable_const (max C 0 * Real.sqrt d)).mono' hmeas ?_
  filter_upwards [ae_norm_smul_le hX_norm hY_pm] with ω hω
  have hinner : inner ℝ (Y ω • X ω) θ ∈ Set.Icc (-R) R := by
    rw [Set.mem_Icc, ← abs_le, ← Real.norm_eq_abs]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hω (norm_nonneg θ))
  rw [norm_smul]
  exact mul_le_mul ((hC _ hinner).trans (le_max_left C 0)) hω (norm_nonneg _)
    (le_max_right C 0)

private lemma integrable_noisy_deriv_smul_feature {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (α : ℝ≥0∞) (p : ℝ) {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX_meas : AEStronglyMeasurable X μ)
    (hX_norm : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ Real.sqrt d)
    {Y : Ω → ℝ} (hY_meas : AEStronglyMeasurable Y μ)
    (hY_pm : ∀ ω, Y ω = 1 ∨ Y ω = -1)
    (θ : EuclideanSpace ℝ (Fin d)) :
    Integrable
      (fun ω ↦ ((1 - p) * ProbabilityTheory.marginAlphaLossDeriv α (inner ℝ (Y ω • X ω) θ) -
        p * ProbabilityTheory.marginAlphaLossDeriv α (inner ℝ (-(Y ω • X ω)) θ)) •
        (Y ω • X ω)) μ := by
  have h1 := (integrable_deriv_smul_feature α hX_meas hX_norm hY_meas hY_pm θ).smul (1 - p)
  have h2 := (integrable_deriv_smul_feature α hX_meas hX_norm hY_meas hY_pm (-θ)).smul p
  refine (h1.sub h2).congr (Eventually.of_forall fun ω ↦ ?_)
  simp only [Pi.sub_apply, Pi.smul_apply, inner_neg_left, inner_neg_right, sub_smul, mul_smul]

/-- Under a probability measure with normalized features and $\{-1, +1\}$ labels, `cleanAlphaRisk`
is Fréchet differentiable at every $\theta \in \mathbb{R}^d$ with gradient `cleanAlphaRiskGrad`. -/
theorem hasGradientAt_cleanAlphaRisk {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {α : ℝ≥0∞} (hα : 0 < α) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX_meas : AEStronglyMeasurable X μ)
    (hX_norm : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ Real.sqrt d)
    {Y : Ω → ℝ} (hY_meas : AEStronglyMeasurable Y μ)
    (hY_pm : ∀ ω, Y ω = 1 ∨ Y ω = -1)
    (θ : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (cleanAlphaRisk α μ X Y) (cleanAlphaRiskGrad α μ X Y θ) θ := by
  let E := EuclideanSpace ℝ (Fin d)
  let F : E → Ω → ℝ := fun ϑ ω ↦ ProbabilityTheory.marginAlphaLoss α (inner ℝ (Y ω • X ω) ϑ)
  let g : E → Ω → E := fun ϑ ω ↦
    ProbabilityTheory.marginAlphaLossDeriv α (inner ℝ (Y ω • X ω) ϑ) • (Y ω • X ω)
  let F' : E → Ω → StrongDual ℝ E := fun ϑ ω ↦ InnerProductSpace.toDual ℝ E (g ϑ ω)
  let R := Real.sqrt d * (‖θ‖ + 1)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    (continuous_marginAlphaLossDeriv α).continuousOn
  have hF_meas : ∀ᶠ ϑ in 𝓝 θ, AEStronglyMeasurable (F ϑ) μ :=
    Eventually.of_forall fun ϑ ↦ (ProbabilityTheory.continuous_marginAlphaLoss hα)
      |>.comp_aestronglyMeasurable (aestronglyMeasurable_margin_inner hX_meas hY_meas ϑ)
  have hF_int : Integrable (F θ) μ :=
    integrable_loss_feature hα hX_meas hX_norm hY_meas hY_pm θ
  have hg_int : Integrable (g θ) μ :=
    integrable_deriv_smul_feature α hX_meas hX_norm hY_meas hY_pm θ
  have hF'_meas : AEStronglyMeasurable (F' θ) μ :=
    (InnerProductSpace.toDual ℝ E).continuous.comp_aestronglyMeasurable hg_int.aestronglyMeasurable
  have h_bound : ∀ᵐ ω ∂μ, ∀ ϑ ∈ Metric.ball θ 1, ‖F' ϑ ω‖ ≤ max C 0 * Real.sqrt d := by
    filter_upwards [ae_norm_smul_le hX_norm hY_pm] with ω hω ϑ hϑ
    have hϑ_norm : ‖ϑ‖ ≤ ‖θ‖ + 1 := by
      have hdist : ‖ϑ - θ‖ < 1 := by simpa [dist_eq_norm] using hϑ
      calc
        ‖ϑ‖ = ‖(ϑ - θ) + θ‖ := by abel_nf
        _ ≤ ‖ϑ - θ‖ + ‖θ‖ := norm_add_le _ _
        _ ≤ 1 + ‖θ‖ := by linarith
        _ = ‖θ‖ + 1 := add_comm _ _
    have hinner : inner ℝ (Y ω • X ω) ϑ ∈ Set.Icc (-R) R := by
      rw [Set.mem_Icc, ← abs_le, ← Real.norm_eq_abs]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul hω hϑ_norm (norm_nonneg ϑ)
        (Real.sqrt_nonneg d))
    rw [LinearIsometryEquiv.norm_map, norm_smul]
    exact mul_le_mul ((hC _ hinner).trans (le_max_left C 0)) hω (norm_nonneg _)
      (le_max_right C 0)
  have h_diff : ∀ᵐ ω ∂μ, ∀ ϑ ∈ Metric.ball θ 1, HasFDerivAt (F · ω) (F' ϑ ω) ϑ := by
    refine Eventually.of_forall fun ω ϑ _ ↦ ?_
    have hlin : HasFDerivAt (fun x : E ↦ inner ℝ (Y ω • X ω) x)
        (InnerProductSpace.toDual ℝ E (Y ω • X ω)) ϑ :=
      (InnerProductSpace.toDual ℝ E (Y ω • X ω)).hasFDerivAt
    have hcomp := (ProbabilityTheory.hasDerivAt_marginAlphaLoss hα
      (inner ℝ (Y ω • X ω) ϑ)).comp_hasFDerivAt ϑ hlin
    refine hcomp.congr_fderiv ?_
    ext w
    simp [F', g, inner_smul_left]
  have hfderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds θ zero_lt_one) hF_meas hF_int hF'_meas h_bound
    (integrable_const _) h_diff
  have hint_comm : ∫ ω, F' θ ω ∂μ = InnerProductSpace.toDual ℝ E (cleanAlphaRiskGrad α μ X Y θ) :=
    (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.integral_comp_comm (g θ)
  rw [hint_comm] at hfderiv
  exact hasGradientAt_iff_hasFDerivAt.mpr hfderiv

/-- Under a probability measure with normalized features and $\{-1, +1\}$ labels, `noisyAlphaRisk`
is Fréchet differentiable at every $\theta \in \mathbb{R}^d$ with gradient `noisyAlphaRiskGrad`. -/
theorem hasGradientAt_noisyAlphaRisk {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {α : ℝ≥0∞} (hα : 0 < α) (p : ℝ) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX_meas : AEStronglyMeasurable X μ)
    (hX_norm : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ Real.sqrt d)
    {Y : Ω → ℝ} (hY_meas : AEStronglyMeasurable Y μ)
    (hY_pm : ∀ ω, Y ω = 1 ∨ Y ω = -1)
    (θ : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (noisyAlphaRisk α p μ X Y) (noisyAlphaRiskGrad α p μ X Y θ) θ := by
  let E := EuclideanSpace ℝ (Fin d)
  have h1 := (hasGradientAt_cleanAlphaRisk hα hX_meas hX_norm hY_meas hY_pm θ).hasFDerivAt
  have h2 := (hasGradientAt_cleanAlphaRisk hα hX_meas hX_norm hY_meas hY_pm (-θ)).hasFDerivAt
  have h2_neg : HasFDerivAt (fun ϑ : E ↦ cleanAlphaRisk α μ X Y (-ϑ))
      (InnerProductSpace.toDual ℝ E (-cleanAlphaRiskGrad α μ X Y (-θ))) θ := by
    have hcomp := h2.comp θ (hasFDerivAt_id θ).neg
    refine hcomp.congr_fderiv ?_
    ext w
    dsimp only [E]
    simp
  have hsum : HasGradientAt (noisyAlphaRisk α p μ X Y)
      ((1 - p) • cleanAlphaRiskGrad α μ X Y θ + p • (-cleanAlphaRiskGrad α μ X Y (-θ))) θ := by
    have hsmul1 : HasFDerivAt (fun ϑ : E ↦ (1 - p) * cleanAlphaRisk α μ X Y ϑ)
        ((1 - p) • InnerProductSpace.toDual ℝ E (cleanAlphaRiskGrad α μ X Y θ)) θ :=
      h1.const_smul (1 - p)
    have hsmul2 : HasFDerivAt (fun ϑ : E ↦ p * cleanAlphaRisk α μ X Y (-ϑ))
        (p • InnerProductSpace.toDual ℝ E (-cleanAlphaRiskGrad α μ X Y (-θ))) θ :=
      h2_neg.const_smul p
    have hadd : HasFDerivAt (noisyAlphaRisk α p μ X Y)
        ((1 - p) • InnerProductSpace.toDual ℝ E (cleanAlphaRiskGrad α μ X Y θ) +
          p • InnerProductSpace.toDual ℝ E (-cleanAlphaRiskGrad α μ X Y (-θ))) θ :=
      hsmul1.add hsmul2
    have hdual : (1 - p) • InnerProductSpace.toDual ℝ E (cleanAlphaRiskGrad α μ X Y θ) +
          p • InnerProductSpace.toDual ℝ E (-cleanAlphaRiskGrad α μ X Y (-θ)) =
        InnerProductSpace.toDual ℝ E
          ((1 - p) • cleanAlphaRiskGrad α μ X Y θ + p • (-cleanAlphaRiskGrad α μ X Y (-θ))) := by
      ext w
      simp
    rw [hdual] at hadd
    exact hasGradientAt_iff_hasFDerivAt.mpr hadd
  have hg1 : Integrable
      (fun ω ↦ (1 - p) • (ProbabilityTheory.marginAlphaLossDeriv α (inner ℝ (Y ω • X ω) θ) •
        (Y ω • X ω))) μ :=
    (integrable_deriv_smul_feature α hX_meas hX_norm hY_meas hY_pm θ).smul (1 - p)
  have hg2 : Integrable
      (fun ω ↦ p • (ProbabilityTheory.marginAlphaLossDeriv α (inner ℝ (Y ω • X ω) (-θ)) •
        (Y ω • X ω))) μ :=
    (integrable_deriv_smul_feature α hX_meas hX_norm hY_meas hY_pm (-θ)).smul p
  have hgrad_eq : (1 - p) • cleanAlphaRiskGrad α μ X Y θ +
        p • (-cleanAlphaRiskGrad α μ X Y (-θ)) =
      noisyAlphaRiskGrad α p μ X Y θ := by
    rw [cleanAlphaRiskGrad_def, cleanAlphaRiskGrad_def, noisyAlphaRiskGrad_def,
      ← integral_smul, smul_neg, ← integral_smul, ← sub_eq_add_neg, ← integral_sub hg1 hg2]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    simp only [inner_neg_left, inner_neg_right, sub_smul, mul_smul]
  rwa [hgrad_eq] at hsum

private lemma inner_smul_single_one {d : ℕ} (c y : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) :
    inner ℝ (c • (y • x)) (EuclideanSpace.single i 1) = c * (y * x.ofLp i) := by
  rw [inner_smul_left, inner_smul_left, EuclideanSpace.inner_single_right]
  simp

/-- Coordinate partial derivative formula for `cleanAlphaRiskGrad` along the $i$-th standard basis
vector. -/
theorem inner_cleanAlphaRiskGrad_single {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (α : ℝ≥0∞) (μ : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (i : Fin d)
    (h_int : Integrable
      (fun ω ↦ ProbabilityTheory.marginAlphaLossDeriv α (inner ℝ (Y ω • X ω) θ) •
        (Y ω • X ω)) μ) :
    inner ℝ (cleanAlphaRiskGrad α μ X Y θ) (EuclideanSpace.single i 1) =
      ∫ ω, ProbabilityTheory.marginAlphaLossDeriv α (inner ℝ (Y ω • X ω) θ) *
        (Y ω * (X ω).ofLp i) ∂μ := by
  rw [cleanAlphaRiskGrad_def, real_inner_comm]
  have hcomm :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace.single i 1)).integral_comp_comm h_int
  change ∫ ω, inner ℝ (EuclideanSpace.single i 1)
      (ProbabilityTheory.marginAlphaLossDeriv α (inner ℝ (Y ω • X ω) θ) • (Y ω • X ω)) ∂μ =
    inner ℝ (EuclideanSpace.single i 1)
      (∫ ω, ProbabilityTheory.marginAlphaLossDeriv α (inner ℝ (Y ω • X ω) θ) •
        (Y ω • X ω) ∂μ) at hcomm
  rw [← hcomm]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [real_inner_comm, inner_smul_single_one]

/-- Coordinate partial derivative formula for `noisyAlphaRiskGrad` along the $i$-th standard basis
vector. -/
theorem inner_noisyAlphaRiskGrad_single {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (α : ℝ≥0∞) (p : ℝ) (μ : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (i : Fin d)
    (h_int : Integrable
      (fun ω ↦ ((1 - p) * ProbabilityTheory.marginAlphaLossDeriv α (inner ℝ (Y ω • X ω) θ) -
        p * ProbabilityTheory.marginAlphaLossDeriv α (inner ℝ (-(Y ω • X ω)) θ)) •
        (Y ω • X ω)) μ) :
    inner ℝ (noisyAlphaRiskGrad α p μ X Y θ) (EuclideanSpace.single i 1) =
      ∫ ω, ((1 - p) * ProbabilityTheory.marginAlphaLossDeriv α (inner ℝ (Y ω • X ω) θ) -
        p * ProbabilityTheory.marginAlphaLossDeriv α (inner ℝ (-(Y ω • X ω)) θ)) *
        (Y ω * (X ω).ofLp i) ∂μ := by
  rw [noisyAlphaRiskGrad_def, real_inner_comm]
  have hcomm :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace.single i 1)).integral_comp_comm h_int
  change ∫ ω, inner ℝ (EuclideanSpace.single i 1)
      (((1 - p) * ProbabilityTheory.marginAlphaLossDeriv α (inner ℝ (Y ω • X ω) θ) -
        p * ProbabilityTheory.marginAlphaLossDeriv α (inner ℝ (-(Y ω • X ω)) θ)) •
        (Y ω • X ω)) ∂μ =
    inner ℝ (EuclideanSpace.single i 1)
      (∫ ω, ((1 - p) * ProbabilityTheory.marginAlphaLossDeriv α (inner ℝ (Y ω • X ω) θ) -
        p * ProbabilityTheory.marginAlphaLossDeriv α (inner ℝ (-(Y ω • X ω)) θ)) •
        (Y ω • X ω) ∂μ) at hcomm
  rw [← hcomm]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [real_inner_comm, inner_smul_single_one]

/-- Logistic-loss ($\alpha = 1$) noisy gradient decomposition:
$\nabla_\theta R_1^p(\theta) = \nabla_\theta R_1(\theta) + p\,\mathbb{E}_{X, Y}[YX]$. -/
theorem noisyAlphaRiskGrad_one_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (p : ℝ) (μ : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → ℝ)
    (θ : EuclideanSpace ℝ (Fin d))
    (hv : Integrable (fun ω ↦ Y ω • X ω) μ) :
    noisyAlphaRiskGrad 1 p μ X Y θ =
      cleanAlphaRiskGrad 1 μ X Y θ + p • ∫ ω, Y ω • X ω ∂μ := by
  have h1_int : Integrable
      (fun ω ↦ ProbabilityTheory.marginAlphaLossDeriv 1 (inner ℝ (Y ω • X ω) θ) •
        (Y ω • X ω)) μ := by
    have hmeas : AEStronglyMeasurable
        (fun ω ↦ ProbabilityTheory.marginAlphaLossDeriv 1 (inner ℝ (Y ω • X ω) θ) •
          (Y ω • X ω)) μ :=
      ((continuous_marginAlphaLossDeriv 1).comp_aestronglyMeasurable
        ((continuous_id.inner continuous_const).comp_aestronglyMeasurable
          hv.aestronglyMeasurable)).smul hv.aestronglyMeasurable
    refine hv.mono hmeas (Eventually.of_forall fun ω ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    calc
      |ProbabilityTheory.marginAlphaLossDeriv 1 (inner ℝ (Y ω • X ω) θ)| * ‖Y ω • X ω‖ ≤
          1 * ‖Y ω • X ω‖ :=
        mul_le_mul_of_nonneg_right
          (ProbabilityTheory.abs_marginAlphaLossDeriv_le_one le_rfl _) (norm_nonneg _)
      _ = ‖Y ω • X ω‖ := one_mul _
  have hp_int : Integrable (fun ω ↦ p • (Y ω • X ω)) μ := hv.smul p
  have hpt (ω : Ω) :
      ((1 - p) * ProbabilityTheory.marginAlphaLossDeriv 1 (inner ℝ (Y ω • X ω) θ) -
        p * ProbabilityTheory.marginAlphaLossDeriv 1 (inner ℝ (-(Y ω • X ω)) θ)) •
        (Y ω • X ω) =
      ProbabilityTheory.marginAlphaLossDeriv 1 (inner ℝ (Y ω • X ω) θ) • (Y ω • X ω) +
        p • (Y ω • X ω) := by
    rw [inner_neg_left, ProbabilityTheory.marginAlphaLossDeriv_one_neg, ← add_smul]
    congr 1
    ring
  rw [noisyAlphaRiskGrad_def]
  simp_rw [hpt]
  rw [integral_add h1_int hp_int, integral_smul, cleanAlphaRiskGrad_def]

/-- Sigmoid-loss ($\alpha = \top$) noisy gradient scaling:
$\nabla_\theta R_\top^p(\theta) = (1 - 2p)\,\nabla_\theta R_\top(\theta)$. -/
theorem noisyAlphaRiskGrad_top_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (p : ℝ) (μ : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    noisyAlphaRiskGrad ⊤ p μ X Y θ =
      (1 - 2 * p) • cleanAlphaRiskGrad ⊤ μ X Y θ := by
  rw [noisyAlphaRiskGrad_def, cleanAlphaRiskGrad_def, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  simp only [inner_neg_left, ProbabilityTheory.marginAlphaLossDeriv_top_neg, two_mul,
    sub_smul, mul_smul, add_smul, one_smul]
  abel

end RisksAndGradients

/-! ### Second- and third-derivative comparison lemmas -/

section DerivativeComparisons

/-- Global second-derivative comparison between the sigmoid loss ($\alpha = \top$) and the
logistic loss ($\alpha = 1$): $|\tilde{l}^{\top''}(z)| \le |\tilde{l}^{1''}(z)|$ for all
$z \in \mathbb{R}$. -/
theorem lemma3_second_deriv_bound (z : ℝ) :
    |ProbabilityTheory.marginAlphaLossDeriv2 ⊤ z| ≤
      |ProbabilityTheory.marginAlphaLossDeriv2 1 z| :=
  ProbabilityTheory.abs_marginAlphaLossDeriv2_top_le_one z

/-- Strict global second-derivative domination: $|\tilde{l}^{\top''}(z)| < |\tilde{l}^{1''}(z)|$
for all $z \in \mathbb{R}$. -/
theorem lemma3_second_deriv_strictBound (z : ℝ) :
    |ProbabilityTheory.marginAlphaLossDeriv2 ⊤ z| <
      |ProbabilityTheory.marginAlphaLossDeriv2 1 z| :=
  ProbabilityTheory.abs_marginAlphaLossDeriv2_top_lt_one z

/-- Tail third-derivative comparison between the sigmoid loss ($\alpha = \top$) and the logistic
loss ($\alpha = 1$): $|\tilde{l}^{\top'''}(z)| \le |\tilde{l}^{1'''}(z)|$ for all $|z| > \log 2$. -/
theorem lemma4_third_deriv_bound {z : ℝ} (hz : Real.log 2 < |z|) :
    |ProbabilityTheory.marginAlphaLossDeriv3 ⊤ z| ≤
      |ProbabilityTheory.marginAlphaLossDeriv3 1 z| :=
  ProbabilityTheory.abs_marginAlphaLossDeriv3_top_le_one hz

/-- Strict tail third-derivative domination: $|\tilde{l}^{\top'''}(z)| < |\tilde{l}^{1'''}(z)|$
for all $|z| > \log 2$. -/
theorem lemma4_third_deriv_strictBound {z : ℝ} (hz : Real.log 2 < |z|) :
    |ProbabilityTheory.marginAlphaLossDeriv3 ⊤ z| <
      |ProbabilityTheory.marginAlphaLossDeriv3 1 z| :=
  ProbabilityTheory.abs_marginAlphaLossDeriv3_top_lt_one hz

end DerivativeComparisons

/-! ### Errata disproofs, repaired upper bounds, and non-vacuity witnesses -/

section TaylorLagrangeUpperBound

private lemma sqrt_three_lt_two : Real.sqrt 3 < 2 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma log_two_add_sqrt_three_pos : 0 < Real.log (2 + Real.sqrt 3) := by
  apply Real.log_pos
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

private lemma log_nine_lt_three : Real.log 9 < 3 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hexp_quarter : (5 / 4 : ℝ) ≤ Real.exp (1 / 4) := by
    linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
  calc
    (9 : ℝ) < (5 / 4 : ℝ) ^ 12 := by norm_num
    _ ≤ Real.exp (1 / 4) ^ 12 := pow_le_pow_left₀ (by norm_num) hexp_quarter 12
    _ = Real.exp 3 := by
      rw [← Real.exp_nat_mul]
      norm_num

private lemma log_two_add_sqrt_three_lt_log_nine : Real.log (2 + Real.sqrt 3) < Real.log 9 :=
  Real.log_lt_log (by positivity) (by linarith [sqrt_three_lt_two])

private lemma integral_pos_of_ae_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf_int : Integrable f μ)
    (hf_pos : ∀ᵐ ω ∂μ, 0 < f ω) :
    0 < ∫ ω, f ω ∂μ := by
  rw [integral_pos_iff_support_of_nonneg_ae (hf_pos.mono fun _ h ↦ h.le) hf_int]
  have hcompl : μ (Function.support f)ᶜ = 0 := by
    rw [ae_iff] at hf_pos
    refine measure_mono_null (fun ω hω ↦ ?_) hf_pos
    simp only [Set.mem_compl_iff, Function.mem_support, not_not] at hω
    simp [hω]
  have huniv : (1 : ℝ≥0∞) ≤ μ (Function.support f) := by
    calc
      (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
      _ = μ (Function.support f ∪ (Function.support f)ᶜ) := by rw [Set.union_compl_self]
      _ ≤ μ (Function.support f) + μ (Function.support f)ᶜ := measure_union_le _ _
      _ = μ (Function.support f) := by rw [hcompl, add_zero]
  exact zero_lt_one.trans_le huniv

/-- Erratum disproof for $\alpha = \top$: whenever $p < 1/2$, $\mu$ is a probability measure with
bounded features and $\{-1, +1\}$ labels, and $\langle YX, \theta \rangle > \ln(2 + \sqrt{3})$
almost surely, the noisy $\top$-risk gradient cannot vanish
(`noisyAlphaRiskGrad ⊤ p μ X Y θ ≠ 0`). -/
theorem theorem_2_erratum_stationarity_top_unsatisfiable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {p : ℝ} (hp : p < 1 / 2) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX_meas : AEStronglyMeasurable X μ)
    (hX_norm : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ Real.sqrt d)
    {Y : Ω → ℝ} (hY_meas : AEStronglyMeasurable Y μ)
    (hY_pm : ∀ ω, Y ω = 1 ∨ Y ω = -1)
    (θ : EuclideanSpace ℝ (Fin d))
    (hmargin : ∀ᵐ ω ∂μ, Real.log (2 + Real.sqrt 3) < inner ℝ (Y ω • X ω) θ) :
    noisyAlphaRiskGrad ⊤ p μ X Y θ ≠ 0 := by
  intro hgrad
  let g : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    ProbabilityTheory.marginAlphaLossDeriv ⊤ (inner ℝ (Y ω • X ω) θ) • (Y ω • X ω)
  have hg_int : Integrable g μ :=
    integrable_deriv_smul_feature ⊤ hX_meas hX_norm hY_meas hY_pm θ
  have hinner_int : Integrable (fun ω ↦ -inner ℝ θ (g ω)) μ :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) θ).integrable_comp hg_int).neg
  have hpos_ae : ∀ᵐ ω ∂μ, 0 < -inner ℝ θ (g ω) := by
    filter_upwards [hmargin] with ω hω
    have hz_pos : 0 < inner ℝ (Y ω • X ω) θ := log_two_add_sqrt_three_pos.trans hω
    have hd_neg : ProbabilityTheory.marginAlphaLossDeriv ⊤ (inner ℝ (Y ω • X ω) θ) < 0 :=
      ProbabilityTheory.marginAlphaLossDeriv_neg (by simp) _
    have h_eq : -inner ℝ θ (g ω) =
        (-ProbabilityTheory.marginAlphaLossDeriv ⊤ (inner ℝ (Y ω • X ω) θ)) *
          inner ℝ (Y ω • X ω) θ := by
      rw [real_inner_comm]
      simp only [g, inner_smul_left, RCLike.conj_to_real]
      ring
    rw [h_eq]
    exact mul_pos (neg_pos.mpr hd_neg) hz_pos
  have hint_pos : 0 < ∫ ω, -inner ℝ θ (g ω) ∂μ := integral_pos_of_ae_pos hinner_int hpos_ae
  have hcomm :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) θ).integral_comp_comm hg_int
  change ∫ ω, inner ℝ θ (g ω) ∂μ = inner ℝ θ (cleanAlphaRiskGrad ⊤ μ X Y θ) at hcomm
  have hclean_neg : inner ℝ (cleanAlphaRiskGrad ⊤ μ X Y θ) θ < 0 := by
    rw [real_inner_comm, ← hcomm]
    rw [integral_neg] at hint_pos
    linarith
  have h12p : 0 < 1 - 2 * p := by linarith
  have hnoisy_neg : inner ℝ (noisyAlphaRiskGrad ⊤ p μ X Y θ) θ < 0 := by
    rw [noisyAlphaRiskGrad_top_eq, inner_smul_left, RCLike.conj_to_real]
    exact mul_neg_of_pos_of_neg h12p hclean_neg
  rw [hgrad, inner_zero_left] at hnoisy_neg
  exact lt_irrefl 0 hnoisy_neg

/-- Erratum disproof for $\alpha = 1$: whenever $(3 - \sqrt{3})/6 \le p$, $\mu$ is a probability
measure with bounded features and $\{-1, +1\}$ labels, and
$\langle YX, \theta \rangle > \ln(2 + \sqrt{3})$ almost surely, the noisy $1$-risk gradient cannot
vanish (`noisyAlphaRiskGrad 1 p μ X Y θ ≠ 0`). -/
theorem theorem_2_erratum_stationarity_one_unsatisfiable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {p : ℝ} (hp : (3 - Real.sqrt 3) / 6 ≤ p) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX_meas : AEStronglyMeasurable X μ)
    (hX_norm : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ Real.sqrt d)
    {Y : Ω → ℝ} (hY_meas : AEStronglyMeasurable Y μ)
    (hY_pm : ∀ ω, Y ω = 1 ∨ Y ω = -1)
    (θ : EuclideanSpace ℝ (Fin d))
    (hmargin : ∀ᵐ ω ∂μ, Real.log (2 + Real.sqrt 3) < inner ℝ (Y ω • X ω) θ) :
    noisyAlphaRiskGrad 1 p μ X Y θ ≠ 0 := by
  intro hgrad
  let g : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    ((1 - p) * ProbabilityTheory.marginAlphaLossDeriv 1 (inner ℝ (Y ω • X ω) θ) -
      p * ProbabilityTheory.marginAlphaLossDeriv 1 (inner ℝ (-(Y ω • X ω)) θ)) • (Y ω • X ω)
  have hg_int : Integrable g μ :=
    integrable_noisy_deriv_smul_feature 1 p hX_meas hX_norm hY_meas hY_pm θ
  have hinner_int : Integrable (fun ω ↦ inner ℝ θ (g ω)) μ :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) θ).integrable_comp hg_int
  have hpos_ae : ∀ᵐ ω ∂μ, 0 < inner ℝ θ (g ω) := by
    filter_upwards [hmargin] with ω hω
    let z := inner ℝ (Y ω • X ω) θ
    have hz_pos : 0 < z := log_two_add_sqrt_three_pos.trans hω
    have hexp : 2 + Real.sqrt 3 < Real.exp z := by
      have harg : 0 < 2 + Real.sqrt 3 := by positivity
      simpa [Real.exp_log harg] using Real.exp_lt_exp.mpr hω
    have hdenom : 3 + Real.sqrt 3 < 1 + Real.exp z := by linarith
    have h3pos : 0 < 3 + Real.sqrt 3 := by positivity
    have hinv_lt : (1 + Real.exp z)⁻¹ < (3 + Real.sqrt 3)⁻¹ :=
      inv_strictAnti₀ h3pos hdenom
    have hfrac : (3 + Real.sqrt 3)⁻¹ = (3 - Real.sqrt 3) / 6 := by
      have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hne : 3 + Real.sqrt 3 ≠ 0 := h3pos.ne'
      field_simp [hne]
      linarith
    have hsig_lt : Real.sigmoid (-z) < (3 - Real.sqrt 3) / 6 := by
      rw [Real.sigmoid_def, neg_neg]
      exact hinv_lt.trans_eq hfrac
    have hcoeff : 0 < ProbabilityTheory.marginAlphaLossDeriv 1 z + p := by
      rw [ProbabilityTheory.marginAlphaLossDeriv_one]
      linarith
    have h_eq : inner ℝ θ (g ω) = (ProbabilityTheory.marginAlphaLossDeriv 1 z + p) * z := by
      rw [real_inner_comm]
      simp only [g, z, inner_smul_left, inner_neg_left, RCLike.conj_to_real,
        ProbabilityTheory.marginAlphaLossDeriv_one_neg]
      ring
    rw [h_eq]
    exact mul_pos hcoeff hz_pos
  have hint_pos : 0 < ∫ ω, inner ℝ θ (g ω) ∂μ := integral_pos_of_ae_pos hinner_int hpos_ae
  have hcomm :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) θ).integral_comp_comm hg_int
  change ∫ ω, inner ℝ θ (g ω) ∂μ = inner ℝ θ (noisyAlphaRiskGrad 1 p μ X Y θ) at hcomm
  rw [hcomm, hgrad, inner_zero_right] at hint_pos
  exact lt_irrefl 0 hint_pos

/-- Combined stationarity-unsatisfiability erratum disproof for $\alpha = \top$ (all $p < 1/2$)
and $\alpha = 1$ (all $p \ge (3 - \sqrt{3})/6$) in the high-margin region
$\langle YX, \theta \rangle > \ln(2 + \sqrt{3})$. -/
theorem theorem_2_erratum_stationarity_unsatisfiable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {p : ℝ} (hp : p < 1 / 2) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX_meas : AEStronglyMeasurable X μ)
    (hX_norm : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ Real.sqrt d)
    {Y : Ω → ℝ} (hY_meas : AEStronglyMeasurable Y μ)
    (hY_pm : ∀ ω, Y ω = 1 ∨ Y ω = -1)
    (θ : EuclideanSpace ℝ (Fin d))
    (hmargin : ∀ᵐ ω ∂μ, Real.log (2 + Real.sqrt 3) < inner ℝ (Y ω • X ω) θ) :
    noisyAlphaRiskGrad ⊤ p μ X Y θ ≠ 0 ∧
      ((3 - Real.sqrt 3) / 6 ≤ p → noisyAlphaRiskGrad 1 p μ X Y θ ≠ 0) :=
  ⟨theorem_2_erratum_stationarity_top_unsatisfiable hp hX_meas hX_norm hY_meas hY_pm θ hmargin,
   fun hp3 ↦
     theorem_2_erratum_stationarity_one_unsatisfiable hp3 hX_meas hX_norm hY_meas hY_pm θ hmargin⟩

/-- Erratum disproof for the third-derivative monotonicity claim: $z \mapsto
|\tilde{l}^{\top'''}(z)|$ is not antitone on $(\ln(2 + \sqrt{3}), \infty)$ (witnessed at
$\ln 4 < \ln 5$, where $|\tilde{l}^{\top'''}(\ln 4)| = 4/625 < 5/216 =
|\tilde{l}^{\top'''}(\ln 5)|$). -/
theorem theorem_2_erratum_third_deriv_not_antitone :
    ¬AntitoneOn (fun z : ℝ ↦ |ProbabilityTheory.marginAlphaLossDeriv3 ⊤ z|)
      (Set.Ioi (Real.log (2 + Real.sqrt 3))) := by
  intro hanti
  have hz1 : Real.log 4 ∈ Set.Ioi (Real.log (2 + Real.sqrt 3)) :=
    Real.log_lt_log (by positivity) (by linarith [sqrt_three_lt_two])
  have hz2 : Real.log 5 ∈ Set.Ioi (Real.log (2 + Real.sqrt 3)) :=
    Real.log_lt_log (by positivity) (by linarith [sqrt_three_lt_two])
  have hcomp := hanti hz1 hz2 (Real.log_le_log (by norm_num) (by norm_num))
  dsimp only at hcomp
  rw [ProbabilityTheory.marginAlphaLossDeriv3_top,
    ProbabilityTheory.marginAlphaLossDeriv3_top] at hcomp
  simp only [Real.sigmoid_def, neg_neg, Real.exp_neg,
    Real.exp_log (by norm_num : (0 : ℝ) < 4), Real.exp_log (by norm_num : (0 : ℝ) < 5)] at hcomp
  norm_num at hcomp

private lemma abs_marginAlphaLossDeriv_one_sub_le {z₀ a b : ℝ}
    (hz₀ : Real.log (2 + Real.sqrt 3) < z₀) (ha : z₀ ≤ a) (hab : a ≤ b) :
    |ProbabilityTheory.marginAlphaLossDeriv 1 b - ProbabilityTheory.marginAlphaLossDeriv 1 a| ≤
      |b - a| * |ProbabilityTheory.marginAlphaLossDeriv2 1 z₀| +
        ((b - a) ^ 2 / 2) * |ProbabilityTheory.marginAlphaLossDeriv3 1 z₀| := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  let f : ℝ → ℝ := ProbabilityTheory.marginAlphaLossDeriv 1
  have hf_eq : f = fun z ↦ -Real.sigmoid (-z) :=
    funext ProbabilityTheory.marginAlphaLossDeriv_one
  have hf_cont : ContDiff ℝ 2 f := by
    rw [hf_eq]
    exact ((contDiff_sigmoid.comp contDiff_neg).neg).of_le le_top
  obtain ⟨c, hc, htaylor⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := f)
    (x := b) (x₀ := a) (n := 1) hlt.ne hf_cont.contDiffOn
  have hc_ioo : c ∈ Set.Ioo a b := by
    simpa [Set.uIoo_of_le hlt.le] using hc
  have h_ucc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hlt.le
  have htaylor_eval : taylorWithinEval f 1 (Set.uIcc a b) a b =
      f a + (b - a) * ProbabilityTheory.marginAlphaLossDeriv2 1 a := by
    rw [h_ucc, taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_one]
    have hud : UniqueDiffWithinAt ℝ (Set.Icc a b) a :=
      (uniqueDiffOn_Icc hlt) a (Set.left_mem_Icc.mpr hlt.le)
    have hderiv_within : derivWithin f (Set.Icc a b) a =
        ProbabilityTheory.marginAlphaLossDeriv2 1 a :=
      (ProbabilityTheory.hasDerivAt_marginAlphaLossDeriv 1 a).hasDerivWithinAt.derivWithin hud
    rw [hderiv_within, smul_eq_mul]
    norm_num [Nat.factorial]
  have hiter2 : iteratedDeriv 2 f c = ProbabilityTheory.marginAlphaLossDeriv3 1 c := by
    change iteratedDeriv 2 (ProbabilityTheory.marginAlphaLossDeriv 1) c = _
    rw [← ProbabilityTheory.deriv_marginAlphaLoss zero_lt_one, ← iteratedDeriv_succ',
      ProbabilityTheory.iteratedDeriv_three_marginAlphaLoss zero_lt_one]
  have hrem : f b - f a =
      (b - a) * ProbabilityTheory.marginAlphaLossDeriv2 1 a +
        ProbabilityTheory.marginAlphaLossDeriv3 1 c * (b - a) ^ 2 / 2 := by
    rw [htaylor_eval, hiter2] at htaylor
    rw [Nat.factorial_two, Nat.cast_ofNat] at htaylor
    linarith
  have hd2_le : |ProbabilityTheory.marginAlphaLossDeriv2 1 a| ≤
      |ProbabilityTheory.marginAlphaLossDeriv2 1 z₀| := by
    rcases ha.eq_or_lt with rfl | hlt_a
    · exact le_rfl
    · exact (ProbabilityTheory.strictAntiOn_abs_marginAlphaLossDeriv2_one
        hz₀ (hz₀.trans hlt_a) hlt_a).le
  have hc_gt : z₀ < c := ha.trans_lt hc_ioo.1
  have hd3_le : |ProbabilityTheory.marginAlphaLossDeriv3 1 c| ≤
      |ProbabilityTheory.marginAlphaLossDeriv3 1 z₀| :=
    (ProbabilityTheory.strictAntiOn_abs_marginAlphaLossDeriv3_one
      hz₀ (hz₀.trans hc_gt) hc_gt).le
  have hsq_nonneg : |(b - a) ^ 2 / 2| = (b - a) ^ 2 / 2 := abs_of_nonneg (by positivity)
  calc
    |f b - f a| = |(b - a) * ProbabilityTheory.marginAlphaLossDeriv2 1 a +
        ((b - a) ^ 2 / 2) * ProbabilityTheory.marginAlphaLossDeriv3 1 c| := by
      rw [hrem]
      ring_nf
    _ ≤ |(b - a) * ProbabilityTheory.marginAlphaLossDeriv2 1 a| +
        |((b - a) ^ 2 / 2) * ProbabilityTheory.marginAlphaLossDeriv3 1 c| := abs_add_le _ _
    _ = |b - a| * |ProbabilityTheory.marginAlphaLossDeriv2 1 a| +
        ((b - a) ^ 2 / 2) * |ProbabilityTheory.marginAlphaLossDeriv3 1 c| := by
      rw [abs_mul, abs_mul, hsq_nonneg]
    _ ≤ |b - a| * |ProbabilityTheory.marginAlphaLossDeriv2 1 z₀| +
        ((b - a) ^ 2 / 2) * |ProbabilityTheory.marginAlphaLossDeriv3 1 z₀| := by
      gcongr

private lemma abs_marginAlphaLossDeriv_top_sub_le {z₀ a b : ℝ}
    (hz₀ : Real.log (2 + Real.sqrt 3) < z₀) (ha : z₀ ≤ a) (hab : a ≤ b) :
    |ProbabilityTheory.marginAlphaLossDeriv ⊤ b - ProbabilityTheory.marginAlphaLossDeriv ⊤ a| ≤
      |b - a| * |ProbabilityTheory.marginAlphaLossDeriv2 ⊤ z₀| +
        ((b - a) ^ 2 / 2) * |ProbabilityTheory.marginAlphaLossDeriv3 ⊤ z₀| := by
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := ProbabilityTheory.marginAlphaLossDeriv ⊤)
    (f' := ProbabilityTheory.marginAlphaLossDeriv2 ⊤)
    (C := |ProbabilityTheory.marginAlphaLossDeriv2 ⊤ z₀|)
    (a := a) (b := b)
    (fun x _ ↦ (ProbabilityTheory.hasDerivAt_marginAlphaLossDeriv ⊤ x).hasDerivWithinAt)
    (fun x hx ↦ by
      rw [Real.norm_eq_abs]
      have hzx : z₀ ≤ x := ha.trans hx.1
      rcases hzx.eq_or_lt with rfl | hlt_x
      · exact le_rfl
      · exact (ProbabilityTheory.strictAntiOn_abs_marginAlphaLossDeriv2_top
          hz₀ (hz₀.trans hlt_x) hlt_x).le)
    b (Set.right_mem_Icc.mpr hab)
  rw [Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr hab)] at hmvt
  have hnonneg : 0 ≤ ((b - a) ^ 2 / 2) * |ProbabilityTheory.marginAlphaLossDeriv3 ⊤ z₀| := by
    positivity
  linarith

private lemma linftyNorm_cleanGrad_sub_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {r z₀ : ℝ} (hr0 : 0 ≤ r) (α : ℝ≥0∞) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX_meas : AEStronglyMeasurable X μ)
    (hX_mem : ∀ᵐ ω ∂μ, ∀ i : Fin d, (X ω).ofLp i ∈ Set.Icc 0 1)
    {Y : Ω → ℝ} (hY_meas : AEStronglyMeasurable Y μ)
    (hY_pm : ∀ ω, Y ω = 1 ∨ Y ω = -1)
    {θ_hat θ_star : EuclideanSpace ℝ (Fin d)}
    (hθ_hat : θ_hat ∈ paramBall d r) (hθ_star : θ_star ∈ paramBall d r)
    (hmargin : ∀ᵐ ω ∂μ, z₀ ≤ inner ℝ (Y ω • X ω) θ_hat ∧
      inner ℝ (Y ω • X ω) θ_hat ≤ inner ℝ (Y ω • X ω) θ_star)
    (hpt : ∀ {a b : ℝ}, z₀ ≤ a → a ≤ b →
      |ProbabilityTheory.marginAlphaLossDeriv α b - ProbabilityTheory.marginAlphaLossDeriv α a| ≤
        |b - a| * |ProbabilityTheory.marginAlphaLossDeriv2 α z₀| +
          ((b - a) ^ 2 / 2) * |ProbabilityTheory.marginAlphaLossDeriv3 α z₀|) :
    ProbabilityTheory.linftyNorm
        (cleanAlphaRiskGrad α μ X Y θ_star - cleanAlphaRiskGrad α μ X Y θ_hat) ≤
      2 * (Real.sqrt d * r * |ProbabilityTheory.marginAlphaLossDeriv2 α z₀| +
        d * r ^ 2 * |ProbabilityTheory.marginAlphaLossDeriv3 α z₀|) := by
  have hX_norm : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ Real.sqrt d :=
    hX_mem.mono fun _ hω ↦ norm_le_sqrt_of_mem_Icc hω
  have h_int_star := integrable_deriv_smul_feature α hX_meas hX_norm hY_meas hY_pm θ_star
  have h_int_hat := integrable_deriv_smul_feature α hX_meas hX_norm hY_meas hY_pm θ_hat
  let K : ℝ := 2 * (Real.sqrt d * r * |ProbabilityTheory.marginAlphaLossDeriv2 α z₀| +
    d * r ^ 2 * |ProbabilityTheory.marginAlphaLossDeriv3 α z₀|)
  have hK_nonneg : 0 ≤ K := by
    have h1 : 0 ≤ Real.sqrt d * r * |ProbabilityTheory.marginAlphaLossDeriv2 α z₀| :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg d) hr0) (abs_nonneg _)
    have h2 : 0 ≤ (d : ℝ) * r ^ 2 * |ProbabilityTheory.marginAlphaLossDeriv3 α z₀| :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (sq_nonneg r)) (abs_nonneg _)
    linarith
  rw [ProbabilityTheory.linftyNorm_le_iff hK_nonneg]
  intro i
  have hcoord :
      (cleanAlphaRiskGrad α μ X Y θ_star - cleanAlphaRiskGrad α μ X Y θ_hat).ofLp i =
        ∫ ω, (ProbabilityTheory.marginAlphaLossDeriv α (inner ℝ (Y ω • X ω) θ_star) -
          ProbabilityTheory.marginAlphaLossDeriv α (inner ℝ (Y ω • X ω) θ_hat)) *
          (Y ω * (X ω).ofLp i) ∂μ := by
    have hsub : (cleanAlphaRiskGrad α μ X Y θ_star - cleanAlphaRiskGrad α μ X Y θ_hat).ofLp i =
        inner ℝ (cleanAlphaRiskGrad α μ X Y θ_star) (EuclideanSpace.single i 1) -
          inner ℝ (cleanAlphaRiskGrad α μ X Y θ_hat) (EuclideanSpace.single i 1) := by
      simp only [PiLp.sub_apply, EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul]
    have hci (θ : EuclideanSpace ℝ (Fin d))
        (h_int : Integrable (fun ω ↦ ProbabilityTheory.marginAlphaLossDeriv α
          (inner ℝ (Y ω • X ω) θ) • (Y ω • X ω)) μ) :
        Integrable (fun ω ↦ ProbabilityTheory.marginAlphaLossDeriv α
          (inner ℝ (Y ω • X ω) θ) * (Y ω * (X ω).ofLp i)) μ := by
      refine ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace.single i 1)).integrable_comp h_int).congr
        (Eventually.of_forall fun ω ↦ ?_)
      simp only [InnerProductSpace.toDual_apply_apply]
      rw [real_inner_comm, inner_smul_single_one]
    rw [hsub, inner_cleanAlphaRiskGrad_single α μ X Y θ_star i h_int_star,
      inner_cleanAlphaRiskGrad_single α μ X Y θ_hat i h_int_hat,
      ← integral_sub (hci θ_star h_int_star) (hci θ_hat h_int_hat)]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    ring
  have hθ_diff : ‖θ_star - θ_hat‖ ≤ 2 * r :=
    (norm_sub_le _ _).trans
      (by linarith [mem_paramBall_iff.mp hθ_star, mem_paramBall_iff.mp hθ_hat])
  have hae_bound : ∀ᵐ ω ∂μ,
      |(ProbabilityTheory.marginAlphaLossDeriv α (inner ℝ (Y ω • X ω) θ_star) -
        ProbabilityTheory.marginAlphaLossDeriv α (inner ℝ (Y ω • X ω) θ_hat)) *
        (Y ω * (X ω).ofLp i)| ≤ K := by
    filter_upwards [hX_mem, hX_norm, hmargin] with ω hω_mem hω_norm hω_m
    have hy1 : |Y ω| = 1 := by rcases hY_pm ω with h | h <;> rw [h] <;> norm_num
    have hyx_coord : |Y ω * (X ω).ofLp i| ≤ 1 := by
      rw [abs_mul, hy1, one_mul, abs_le]
      exact ⟨by linarith [(hω_mem i).1], (hω_mem i).2⟩
    have hyx_norm : ‖Y ω • X ω‖ ≤ Real.sqrt d := by
      rw [norm_smul, Real.norm_eq_abs, hy1, one_mul]; exact hω_norm
    let a := inner ℝ (Y ω • X ω) θ_hat
    let b := inner ℝ (Y ω • X ω) θ_star
    have hdiff_inner : |b - a| ≤ 2 * Real.sqrt d * r := by
      have heq : b - a = inner ℝ (Y ω • X ω) (θ_star - θ_hat) := by
        simp only [a, b, inner_sub_right]
      rw [heq, ← Real.norm_eq_abs]
      exact (norm_inner_le_norm _ _).trans
        ((mul_le_mul hyx_norm hθ_diff (norm_nonneg _) (Real.sqrt_nonneg d)).trans_eq (by ring))
    have hsq_inner : (b - a) ^ 2 / 2 ≤ 2 * d * r ^ 2 := by
      have hsq_abs : (b - a) ^ 2 ≤ (2 * Real.sqrt d * r) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff_inner 2
      have hsqrt_sq : Real.sqrt d ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
      have hexpand : (2 * Real.sqrt d * r) ^ 2 = 4 * d * r ^ 2 := by
        calc
          (2 * Real.sqrt d * r) ^ 2 = 4 * (Real.sqrt d ^ 2) * r ^ 2 := by ring
          _ = 4 * d * r ^ 2 := by rw [hsqrt_sq]
      linarith
    have hderiv_diff := hpt hω_m.1 hω_m.2
    rw [abs_mul]
    calc
      |ProbabilityTheory.marginAlphaLossDeriv α b - ProbabilityTheory.marginAlphaLossDeriv α a| *
          |Y ω * (X ω).ofLp i| ≤
        |ProbabilityTheory.marginAlphaLossDeriv α b - ProbabilityTheory.marginAlphaLossDeriv α a| *
          1 := mul_le_mul_of_nonneg_left hyx_coord (abs_nonneg _)
      _ ≤ |b - a| * |ProbabilityTheory.marginAlphaLossDeriv2 α z₀| +
          ((b - a) ^ 2 / 2) * |ProbabilityTheory.marginAlphaLossDeriv3 α z₀| := by
        simpa only [mul_one] using hderiv_diff
      _ ≤ (2 * Real.sqrt d * r) * |ProbabilityTheory.marginAlphaLossDeriv2 α z₀| +
          (2 * d * r ^ 2) * |ProbabilityTheory.marginAlphaLossDeriv3 α z₀| := by gcongr
      _ = K := by dsimp only [K]; ring
  rw [hcoord]
  calc
    |∫ ω, (ProbabilityTheory.marginAlphaLossDeriv α (inner ℝ (Y ω • X ω) θ_star) -
        ProbabilityTheory.marginAlphaLossDeriv α (inner ℝ (Y ω • X ω) θ_hat)) *
        (Y ω * (X ω).ofLp i) ∂μ| ≤
      ∫ ω, |(ProbabilityTheory.marginAlphaLossDeriv α (inner ℝ (Y ω • X ω) θ_star) -
        ProbabilityTheory.marginAlphaLossDeriv α (inner ℝ (Y ω • X ω) θ_hat)) *
        (Y ω * (X ω).ofLp i)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _ω, K ∂μ := integral_mono_ae
      (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace.single i 1)).integrable_comp (h_int_star.sub h_int_hat)).congr
        (Eventually.of_forall fun ω ↦ by
          simp only [InnerProductSpace.toDual_apply_apply]
          rw [real_inner_comm, Pi.sub_apply, inner_sub_left, inner_smul_single_one,
            inner_smul_single_one]
          ring)).norm
      (integrable_const K) hae_bound
    _ = K := by simp [probReal_univ]

/-- Repaired upper bound on the $\ell_\infty$ norm of the noisy $\alpha$-risk gradient difference
for $\alpha \in \{1, \top\}$ in the high-margin region:
$\|\nabla_\theta R_\alpha^p(\theta^*) - \nabla_\theta R_\alpha^p(\hat{\theta}^\alpha)\|_\infty /
C_\alpha \le \sqrt{d}\,r\,|\tilde{l}^{\alpha''}(z_\alpha^*)| +
d\,r^2\,|\tilde{l}^{\alpha'''}(z_\alpha^*)|$, where $C_1 = 2$ and $C_\top = 2 - 4p$. -/
theorem theorem_2_repaired_grad_diff_bound {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {r p z₁_star z_inf_star : ℝ} (hr : 0 < r) (hp : p < 1 / 2)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX_meas : AEStronglyMeasurable X μ)
    (hX_mem : ∀ᵐ ω ∂μ, ∀ i : Fin d, (X ω).ofLp i ∈ Set.Icc 0 1)
    {Y : Ω → ℝ} (hY_meas : AEStronglyMeasurable Y μ)
    (hY_pm : ∀ ω, Y ω = 1 ∨ Y ω = -1)
    {θ₁ θ_inf θ_star : EuclideanSpace ℝ (Fin d)}
    (hθ₁ : θ₁ ∈ paramBall d r) (hθ_inf : θ_inf ∈ paramBall d r)
    (hθ_star : θ_star ∈ paramBall d r)
    (hz₁ : Real.log (2 + Real.sqrt 3) < z₁_star) (hz_le : z₁_star ≤ z_inf_star)
    (hmargin : ∀ᵐ ω ∂μ, z₁_star ≤ inner ℝ (Y ω • X ω) θ₁ ∧
      inner ℝ (Y ω • X ω) θ₁ ≤ inner ℝ (Y ω • X ω) θ_inf ∧
      inner ℝ (Y ω • X ω) θ_inf ≤ inner ℝ (Y ω • X ω) θ_star)
    (hmargin_inf : ∀ᵐ ω ∂μ, z_inf_star ≤ inner ℝ (Y ω • X ω) θ_inf) :
    ProbabilityTheory.linftyNorm
          (noisyAlphaRiskGrad 1 p μ X Y θ_star - noisyAlphaRiskGrad 1 p μ X Y θ₁) / 2 ≤
        Real.sqrt d * r * |ProbabilityTheory.marginAlphaLossDeriv2 1 z₁_star| +
          d * r ^ 2 * |ProbabilityTheory.marginAlphaLossDeriv3 1 z₁_star| ∧
      ProbabilityTheory.linftyNorm
          (noisyAlphaRiskGrad ⊤ p μ X Y θ_star - noisyAlphaRiskGrad ⊤ p μ X Y θ_inf) /
          (2 - 4 * p) ≤
        Real.sqrt d * r * |ProbabilityTheory.marginAlphaLossDeriv2 ⊤ z_inf_star| +
          d * r ^ 2 * |ProbabilityTheory.marginAlphaLossDeriv3 ⊤ z_inf_star| := by
  have hX_norm : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ Real.sqrt d :=
    hX_mem.mono fun _ hω ↦ norm_le_sqrt_of_mem_Icc hω
  have hv_int : Integrable (fun ω ↦ Y ω • X ω) μ :=
    integrable_smul_feature hX_meas hX_norm hY_meas hY_pm
  have hmargin₁ : ∀ᵐ ω ∂μ, z₁_star ≤ inner ℝ (Y ω • X ω) θ₁ ∧
      inner ℝ (Y ω • X ω) θ₁ ≤ inner ℝ (Y ω • X ω) θ_star :=
    hmargin.mono fun _ h ↦ ⟨h.1, h.2.1.trans h.2.2⟩
  have hmargin_top : ∀ᵐ ω ∂μ, z_inf_star ≤ inner ℝ (Y ω • X ω) θ_inf ∧
      inner ℝ (Y ω • X ω) θ_inf ≤ inner ℝ (Y ω • X ω) θ_star := by
    filter_upwards [hmargin, hmargin_inf] with _ h1 h2
    exact ⟨h2, h1.2.2⟩
  have hbound₁ := linftyNorm_cleanGrad_sub_le hr.le 1 hX_meas hX_mem hY_meas hY_pm
    hθ₁ hθ_star hmargin₁ (fun ha hab ↦ abs_marginAlphaLossDeriv_one_sub_le hz₁ ha hab)
  have hbound_top := linftyNorm_cleanGrad_sub_le hr.le ⊤ hX_meas hX_mem hY_meas hY_pm
    hθ_inf hθ_star hmargin_top
    (fun ha hab ↦ abs_marginAlphaLossDeriv_top_sub_le (hz₁.trans_le hz_le) ha hab)
  refine ⟨?_, ?_⟩
  · rw [noisyAlphaRiskGrad_one_eq p μ X Y θ_star hv_int,
      noisyAlphaRiskGrad_one_eq p μ X Y θ₁ hv_int, add_sub_add_right_eq_sub]
    linarith
  · have h12p : 0 < 1 - 2 * p := by linarith
    have h24p : 0 < 2 - 4 * p := by linarith
    rw [noisyAlphaRiskGrad_top_eq p μ X Y θ_star, noisyAlphaRiskGrad_top_eq p μ X Y θ_inf,
      ← smul_sub, ProbabilityTheory.linftyNorm_smul, abs_of_pos h12p, div_le_iff₀ h24p]
    calc
      (1 - 2 * p) * ProbabilityTheory.linftyNorm (cleanAlphaRiskGrad ⊤ μ X Y θ_star -
          cleanAlphaRiskGrad ⊤ μ X Y θ_inf) ≤
        (1 - 2 * p) * (2 * (Real.sqrt d * r *
          |ProbabilityTheory.marginAlphaLossDeriv2 ⊤ z_inf_star| +
          d * r ^ 2 * |ProbabilityTheory.marginAlphaLossDeriv3 ⊤ z_inf_star|)) :=
        mul_le_mul_of_nonneg_left hbound_top h12p.le
      _ = (Real.sqrt d * r * |ProbabilityTheory.marginAlphaLossDeriv2 ⊤ z_inf_star| +
          d * r ^ 2 * |ProbabilityTheory.marginAlphaLossDeriv3 ⊤ z_inf_star|) * (2 - 4 * p) := by
        ring

/-- Repaired stationary-point upper bound for the logistic loss ($\alpha = 1$) in Theorem 2:
whenever $\nabla_\theta R_1^p(\hat{\theta}^1) = \mathbf{0}$ (satisfiable for
$0 < p < (3 - \sqrt{3})/6$; see `theorem_2_nonvacuity_witness`),
$\|\nabla_\theta R_1^p(\theta^*)\|_\infty / 2 \le
\sqrt{d}\,r\,|\tilde{l}^{1''}(z_1^*)| + d\,r^2\,|\tilde{l}^{1'''}(z_1^*)|$. -/
theorem theorem_2_repaired_grad_bound_one_of_eq_zero {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {r z₁_star : ℝ} (hr : 0 < r) (p : ℝ)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX_meas : AEStronglyMeasurable X μ)
    (hX_mem : ∀ᵐ ω ∂μ, ∀ i : Fin d, (X ω).ofLp i ∈ Set.Icc 0 1)
    {Y : Ω → ℝ} (hY_meas : AEStronglyMeasurable Y μ)
    (hY_pm : ∀ ω, Y ω = 1 ∨ Y ω = -1)
    {θ₁ θ_star : EuclideanSpace ℝ (Fin d)}
    (hθ₁ : θ₁ ∈ paramBall d r) (hθ_star : θ_star ∈ paramBall d r)
    (hstat₁ : noisyAlphaRiskGrad 1 p μ X Y θ₁ = 0)
    (hz₁ : Real.log (2 + Real.sqrt 3) < z₁_star)
    (hmargin₁ : ∀ᵐ ω ∂μ, z₁_star ≤ inner ℝ (Y ω • X ω) θ₁ ∧
      inner ℝ (Y ω • X ω) θ₁ ≤ inner ℝ (Y ω • X ω) θ_star) :
    ProbabilityTheory.linftyNorm (noisyAlphaRiskGrad 1 p μ X Y θ_star) / 2 ≤
      Real.sqrt d * r * |ProbabilityTheory.marginAlphaLossDeriv2 1 z₁_star| +
        d * r ^ 2 * |ProbabilityTheory.marginAlphaLossDeriv3 1 z₁_star| := by
  have hX_norm : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ Real.sqrt d :=
    hX_mem.mono fun _ hω ↦ norm_le_sqrt_of_mem_Icc hω
  have hv_int : Integrable (fun ω ↦ Y ω • X ω) μ :=
    integrable_smul_feature hX_meas hX_norm hY_meas hY_pm
  have hbound₁ := linftyNorm_cleanGrad_sub_le hr.le 1 hX_meas hX_mem hY_meas hY_pm
    hθ₁ hθ_star hmargin₁ (fun ha hab ↦ abs_marginAlphaLossDeriv_one_sub_le hz₁ ha hab)
  rw [← sub_zero (noisyAlphaRiskGrad 1 p μ X Y θ_star), ← hstat₁,
    noisyAlphaRiskGrad_one_eq p μ X Y θ_star hv_int,
    noisyAlphaRiskGrad_one_eq p μ X Y θ₁ hv_int, add_sub_add_right_eq_sub]
  linarith

/-- Strict tail third-derivative dominance across ordered high margins: for all
$z_\infty \ge z_1 > \ln(2 + \sqrt{3})$, $|\tilde{l}^{\top'''}(z_\infty)| <
|\tilde{l}^{1'''}(z_1)|$. -/
theorem abs_marginAlphaLossDeriv3_top_lt_one_of_le {z₁ z_inf : ℝ}
    (hz₁ : Real.log (2 + Real.sqrt 3) < z₁) (hz_le : z₁ ≤ z_inf) :
    |ProbabilityTheory.marginAlphaLossDeriv3 ⊤ z_inf| <
      |ProbabilityTheory.marginAlphaLossDeriv3 1 z₁| := by
  let u := Real.sigmoid z₁ * Real.sigmoid (-z₁)
  let w := Real.sigmoid z_inf * Real.sigmoid (-z_inf)
  have hu_pos : 0 < u := mul_pos (Real.sigmoid_pos z₁) (Real.sigmoid_pos (-z₁))
  have hw_pos : 0 < w := mul_pos (Real.sigmoid_pos z_inf) (Real.sigmoid_pos (-z_inf))
  have hw_le_u : w ≤ u := by
    rcases hz_le.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have h := ProbabilityTheory.strictAntiOn_abs_marginAlphaLossDeriv2_one
        hz₁ (hz₁.trans hlt) hlt
      dsimp only at h
      rw [ProbabilityTheory.marginAlphaLossDeriv2_one,
        ProbabilityTheory.marginAlphaLossDeriv2_one, abs_of_pos hw_pos, abs_of_pos hu_pos] at h
      exact h.le
  have hu_lt : u < 1 / 6 := by
    have hexp : 2 + Real.sqrt 3 < Real.exp z₁ := by
      simpa [Real.exp_log (by positivity : 0 < 2 + Real.sqrt 3)] using Real.exp_lt_exp.mpr hz₁
    have hsub : Real.sqrt 3 < Real.exp z₁ - 2 := by linarith
    have hsq : 3 < (Real.exp z₁ - 2) ^ 2 := by
      have h := pow_lt_pow_left₀ hsub (Real.sqrt_nonneg 3) (by decide : 2 ≠ 0)
      simpa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] using h
    let t := Real.exp z₁
    have ht_pos : 0 < t := Real.exp_pos z₁
    have ht_quad : 6 * t < (t + 1) ^ 2 := by dsimp only [t]; nlinarith
    have hu_eq : u = t / (t + 1) ^ 2 := by
      dsimp only [u, t]
      rw [Real.sigmoid_def, Real.sigmoid_def, neg_neg, Real.exp_neg]
      have h1 : 1 + (Real.exp z₁)⁻¹ ≠ 0 := by positivity
      have h2 : 1 + Real.exp z₁ ≠ 0 := by positivity
      field_simp [ht_pos.ne', h1, h2]
      ring
    rw [hu_eq, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hw_lt : w < 1 / 6 := hw_le_u.trans_lt hu_lt
  have htop_abs : |ProbabilityTheory.marginAlphaLossDeriv3 ⊤ z_inf| = w * (1 - 6 * w) := by
    have hsum : Real.sigmoid z_inf + Real.sigmoid (-z_inf) = 1 := by rw [Real.sigmoid_neg]; ring
    have hpoly : -Real.sigmoid z_inf ^ 2 + 4 * Real.sigmoid z_inf * Real.sigmoid (-z_inf) -
        Real.sigmoid (-z_inf) ^ 2 = 6 * w - 1 := by dsimp only [w]; nlinarith
    rw [ProbabilityTheory.marginAlphaLossDeriv3_top, hpoly]
    change |w * (6 * w - 1)| = w * (1 - 6 * w)
    rw [abs_of_neg (mul_neg_of_pos_of_neg hw_pos (by linarith))]
    ring
  let s₁ := Real.sigmoid z₁ - Real.sigmoid (-z₁)
  have hs₁_pos : 0 < s₁ :=
    sub_pos.mpr (Real.sigmoid_lt (by linarith [log_two_add_sqrt_three_pos.trans hz₁]))
  have hs₁_sq : s₁ ^ 2 = 1 - 4 * u := by
    have hsum : Real.sigmoid z₁ + Real.sigmoid (-z₁) = 1 := by rw [Real.sigmoid_neg]; ring
    dsimp only [s₁, u]; nlinarith
  have hone_abs : |ProbabilityTheory.marginAlphaLossDeriv3 1 z₁| = u * s₁ := by
    rw [ProbabilityTheory.marginAlphaLossDeriv3_one]
    have heq : Real.sigmoid z₁ * Real.sigmoid (-z₁) * (Real.sigmoid (-z₁) - Real.sigmoid z₁) =
        -(u * s₁) := by dsimp only [u, s₁]; ring
    rw [heq, abs_neg, abs_of_pos (mul_pos hu_pos hs₁_pos)]
  rw [htop_abs, hone_abs]
  by_cases hu_mid : u ≤ 1 / 12
  · have hw_le_poly : w * (1 - 6 * w) ≤ u * (1 - 6 * u) := by
      have hfactor : u * (1 - 6 * u) - w * (1 - 6 * w) = (u - w) * (1 - 6 * (u + w)) := by ring
      have hnonneg : 0 ≤ (u - w) * (1 - 6 * (u + w)) := mul_nonneg (by linarith) (by linarith)
      linarith
    have hs₁_gt : 1 - 6 * u < s₁ := by
      have hsq_lt : (1 - 6 * u) ^ 2 < s₁ ^ 2 := by
        rw [hs₁_sq]
        have hprod : 0 < 4 * u * (2 - 9 * u) := mul_pos (by linarith) (by linarith)
        nlinarith
      have h := sq_lt_sq.mp hsq_lt
      rwa [abs_of_pos (by linarith : 0 < 1 - 6 * u), abs_of_pos hs₁_pos] at h
    exact hw_le_poly.trans_lt (mul_lt_mul_of_pos_left hs₁_gt hu_pos)
  · push Not at hu_mid
    have hw_le_24 : w * (1 - 6 * w) ≤ 1 / 24 := by nlinarith [sq_nonneg (1 - 12 * w)]
    have hs₁_gt_half : 1 / 2 < s₁ := by
      have h := sq_lt_sq.mp (by rw [hs₁_sq]; linarith : (1 / 2 : ℝ) ^ 2 < s₁ ^ 2)
      rwa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos hs₁_pos] at h
    exact hw_le_24.trans_lt (by nlinarith)

/-- Repaired upper-bound ratio inequality: for all $d > 0$, $r > 0$, $p > 0$, and
$z_\infty \ge z_1 > \ln(2 + \sqrt{3})$, the ratio of the $\alpha = 1$ upper bound to the
$\alpha = \top$ upper bound strictly exceeds $1 - 2p$. -/
theorem theorem_2_repaired_ratio_bound {d : ℕ} (hd : 0 < d) {r p z₁ z_inf : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hz₁ : Real.log (2 + Real.sqrt 3) < z₁) (hz_le : z₁ ≤ z_inf) :
    1 - 2 * p <
      (Real.sqrt d * r * |ProbabilityTheory.marginAlphaLossDeriv2 1 z₁| +
          d * r ^ 2 * |ProbabilityTheory.marginAlphaLossDeriv3 1 z₁|) /
        (Real.sqrt d * r * |ProbabilityTheory.marginAlphaLossDeriv2 ⊤ z_inf| +
          d * r ^ 2 * |ProbabilityTheory.marginAlphaLossDeriv3 ⊤ z_inf|) := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hd2_lt : |ProbabilityTheory.marginAlphaLossDeriv2 ⊤ z_inf| <
      |ProbabilityTheory.marginAlphaLossDeriv2 1 z₁| := by
    have hle : |ProbabilityTheory.marginAlphaLossDeriv2 ⊤ z_inf| ≤
        |ProbabilityTheory.marginAlphaLossDeriv2 ⊤ z₁| := by
      rcases hz_le.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (ProbabilityTheory.strictAntiOn_abs_marginAlphaLossDeriv2_top
          hz₁ (hz₁.trans hlt) hlt).le
    exact hle.trans_lt (ProbabilityTheory.abs_marginAlphaLossDeriv2_top_lt_one z₁)
  have hd3_lt : |ProbabilityTheory.marginAlphaLossDeriv3 ⊤ z_inf| <
      |ProbabilityTheory.marginAlphaLossDeriv3 1 z₁| :=
    abs_marginAlphaLossDeriv3_top_lt_one_of_le hz₁ hz_le
  have hz_inf_pos : 0 < z_inf := (log_two_add_sqrt_three_pos.trans hz₁).trans_le hz_le
  have hd2_top_pos : 0 < |ProbabilityTheory.marginAlphaLossDeriv2 ⊤ z_inf| := by
    rw [ProbabilityTheory.marginAlphaLossDeriv2_top]
    exact abs_pos.mpr (mul_pos (mul_pos (Real.sigmoid_pos z_inf)
      (Real.sigmoid_pos (-z_inf))) (sub_pos.mpr (Real.sigmoid_lt (by linarith)))).ne'
  have hdenom_pos :
      0 < Real.sqrt d * r * |ProbabilityTheory.marginAlphaLossDeriv2 ⊤ z_inf| +
        d * r ^ 2 * |ProbabilityTheory.marginAlphaLossDeriv3 ⊤ z_inf| := by
    have h1 := mul_pos (mul_pos hsqrt_pos hr) hd2_top_pos
    have h2 : 0 ≤ (d : ℝ) * r ^ 2 * |ProbabilityTheory.marginAlphaLossDeriv3 ⊤ z_inf| := by
      positivity
    linarith
  have hnum_gt :
      Real.sqrt d * r * |ProbabilityTheory.marginAlphaLossDeriv2 ⊤ z_inf| +
          d * r ^ 2 * |ProbabilityTheory.marginAlphaLossDeriv3 ⊤ z_inf| <
        Real.sqrt d * r * |ProbabilityTheory.marginAlphaLossDeriv2 1 z₁| +
          d * r ^ 2 * |ProbabilityTheory.marginAlphaLossDeriv3 1 z₁| := by
    have h1 := mul_lt_mul_of_pos_left hd2_lt (mul_pos hsqrt_pos hr)
    have h2 := mul_lt_mul_of_pos_left hd3_lt (mul_pos hd_pos (sq_pos_of_pos hr))
    linarith
  have hone_lt := (one_lt_div hdenom_pos).mpr hnum_gt
  linarith

private lemma marginAlphaLossDeriv_one_log_nine :
    ProbabilityTheory.marginAlphaLossDeriv 1 (Real.log 9) = -1 / 10 ∧
      ProbabilityTheory.marginAlphaLossDeriv 1 (-Real.log 9) = -9 / 10 := by
  constructor
  · rw [ProbabilityTheory.marginAlphaLossDeriv_one, Real.sigmoid_def, neg_neg,
      Real.exp_log (by norm_num)]
    norm_num
  · rw [ProbabilityTheory.marginAlphaLossDeriv_one, neg_neg, Real.sigmoid_def, Real.exp_neg,
      Real.exp_log (by norm_num)]
    norm_num

/-- Concrete non-vacuity witness ($d = 1$, $r = 3$, $p = 1/10 < (3 - \sqrt{3})/6$, Dirac mass at
$(X, Y) = (1, 1)$, $\theta_1 = \ln 9$, $\theta_\infty = 3$, $\theta^* = 3$) simultaneously
satisfying all hypotheses of `theorem_2_repaired_grad_diff_bound` and
`theorem_2_repaired_ratio_bound` together with exact stationarity
`noisyAlphaRiskGrad 1 (1 / 10) μ X Y θ₁ = 0`. -/
theorem theorem_2_nonvacuity_witness :
    ∃ (d : ℕ) (r p : ℝ) (μ : Measure Unit)
      (X : Unit → EuclideanSpace ℝ (Fin d)) (Y : Unit → ℝ)
      (θ₁ θ_inf θ_star : EuclideanSpace ℝ (Fin d)) (z₁_star z_inf_star : ℝ),
      0 < d ∧ 0 < r ∧ 0 < p ∧ p < 1 / 2 ∧ p < (3 - Real.sqrt 3) / 6 ∧
      IsProbabilityMeasure μ ∧
      AEStronglyMeasurable X μ ∧
      AEStronglyMeasurable Y μ ∧
      (∀ᵐ ω ∂μ, ∀ i : Fin d, (X ω).ofLp i ∈ Set.Icc 0 1) ∧
      (∀ ω, Y ω = 1 ∨ Y ω = -1) ∧
      θ₁ ∈ paramBall d r ∧ θ_inf ∈ paramBall d r ∧ θ_star ∈ paramBall d r ∧
      Real.log (2 + Real.sqrt 3) < z₁_star ∧ z₁_star ≤ z_inf_star ∧
      (∀ᵐ ω ∂μ, z₁_star ≤ inner ℝ (Y ω • X ω) θ₁ ∧
        inner ℝ (Y ω • X ω) θ₁ ≤ inner ℝ (Y ω • X ω) θ_inf ∧
        inner ℝ (Y ω • X ω) θ_inf ≤ inner ℝ (Y ω • X ω) θ_star) ∧
      (∀ᵐ ω ∂μ, z_inf_star ≤ inner ℝ (Y ω • X ω) θ_inf) ∧
      noisyAlphaRiskGrad 1 p μ X Y θ₁ = 0 := by
  let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let θ₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (Real.log 9)
  let θ₃ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 3
  have hlog_pos : 0 < Real.log 9 := Real.log_pos (by norm_num)
  have hin1 : inner ℝ ((1 : ℝ) • x₀) θ₁ = Real.log 9 := by
    rw [one_smul]; simp [x₀, θ₁, EuclideanSpace.inner_single_left]
  have hin3 : inner ℝ ((1 : ℝ) • x₀) θ₃ = 3 := by
    rw [one_smul]; simp [x₀, θ₃, EuclideanSpace.inner_single_left]
  refine ⟨1, 3, 1 / 10, Measure.dirac (), fun _ ↦ x₀, fun _ ↦ 1,
    θ₁, θ₃, θ₃, Real.log 9, 3,
    Nat.one_pos, by norm_num, by norm_num, by norm_num, by linarith [sqrt_three_lt_two],
    inferInstance, aestronglyMeasurable_const, aestronglyMeasurable_const,
    ?_, fun _ ↦ Or.inl rfl, ?_, ?_, ?_,
    log_two_add_sqrt_three_lt_log_nine, log_nine_lt_three.le, ?_, ?_, ?_⟩
  · refine Eventually.of_forall fun _ i ↦ ?_
    fin_cases i; simp [x₀]
  · rw [mem_paramBall_iff, EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Real.norm_eq_abs, sq_abs, Real.sqrt_sq hlog_pos.le, θ₁, PiLp.single_eq_same]
    exact log_nine_lt_three.le
  · rw [mem_paramBall_iff, EuclideanSpace.norm_eq]; simp [θ₃]
  · rw [mem_paramBall_iff, EuclideanSpace.norm_eq]; simp [θ₃]
  · refine Eventually.of_forall fun _ ↦ ?_
    dsimp only
    exact ⟨hin1.ge, hin1.trans_le (log_nine_lt_three.le.trans_eq hin3.symm), le_rfl⟩
  · exact Eventually.of_forall fun _ ↦ hin3.ge
  · rw [noisyAlphaRiskGrad_def, integral_dirac]
    have hin_neg : inner ℝ (-((1 : ℝ) • x₀)) θ₁ = -Real.log 9 := by
      rw [inner_neg_left, hin1]
    rw [hin1, hin_neg, marginAlphaLossDeriv_one_log_nine.1, marginAlphaLossDeriv_one_log_nine.2]
    norm_num

/-- Multi-dimensional two-class non-vacuity witness ($d = 2$, $r = 5$, $p = 1/10$, uniform
distribution over two distinct labeled examples in $[0, 1]^2 \times \{-1, +1\}$, and three
distinct parameter vectors $\theta_1, \theta_\infty, \theta^* \in \mathbb{B}_2(5)$) satisfying all
hypotheses of `theorem_2_repaired_grad_diff_bound` together with
`noisyAlphaRiskGrad 1 (1 / 10) μ X Y θ₁ = 0`. -/
theorem theorem_2_nonvacuity_witness_two_dim :
    ∃ (r p : ℝ) (μ : Measure Bool)
      (X : Bool → EuclideanSpace ℝ (Fin 2)) (Y : Bool → ℝ)
      (θ₁ θ_inf θ_star : EuclideanSpace ℝ (Fin 2)) (z₁_star z_inf_star : ℝ),
      0 < r ∧ 0 < p ∧ p < 1 / 2 ∧
      IsProbabilityMeasure μ ∧
      AEStronglyMeasurable X μ ∧
      AEStronglyMeasurable Y μ ∧
      (∀ᵐ ω ∂μ, ∀ i : Fin 2, (X ω).ofLp i ∈ Set.Icc 0 1) ∧
      (∀ ω, Y ω = 1 ∨ Y ω = -1) ∧
      θ₁ ∈ paramBall 2 r ∧ θ_inf ∈ paramBall 2 r ∧ θ_star ∈ paramBall 2 r ∧
      θ₁ ≠ θ_inf ∧ θ_inf ≠ θ_star ∧
      Real.log (2 + Real.sqrt 3) < z₁_star ∧ z₁_star ≤ z_inf_star ∧
      (∀ᵐ ω ∂μ, z₁_star ≤ inner ℝ (Y ω • X ω) θ₁ ∧
        inner ℝ (Y ω • X ω) θ₁ ≤ inner ℝ (Y ω • X ω) θ_inf ∧
        inner ℝ (Y ω • X ω) θ_inf ≤ inner ℝ (Y ω • X ω) θ_star) ∧
      (∀ᵐ ω ∂μ, z_inf_star ≤ inner ℝ (Y ω • X ω) θ_inf) ∧
      noisyAlphaRiskGrad 1 p μ X Y θ₁ = 0 := by
  let μ : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  let X : Bool → EuclideanSpace ℝ (Fin 2) := fun b ↦
    if b then WithLp.toLp 2 ![0, 1] else WithLp.toLp 2 ![1, 0]
  let Y : Bool → ℝ := fun b ↦ if b then -1 else 1
  let θ₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.log 9, -Real.log 9]
  let θ_inf : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, -3]
  let θ_star : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, -(7 / 2)]
  have hlog_pos : 0 < Real.log 9 := Real.log_pos (by norm_num)
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1
  have hball (a b : ℝ) (hab : a ^ 2 + b ^ 2 ≤ 25) : WithLp.toLp 2 ![a, b] ∈ paramBall 2 5 := by
    rw [mem_paramBall_iff, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
    apply Real.le_sqrt_of_sq_le
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp
    linarith
  have hmargin₁ (b : Bool) : inner ℝ (Y b • X b) θ₁ = Real.log 9 := by
    cases b <;> simp [X, Y, θ₁, PiLp.inner_apply, Fin.sum_univ_two]
  have hmargin_i (b : Bool) : inner ℝ (Y b • X b) θ_inf = 3 := by
    cases b <;> simp [X, Y, θ_inf, PiLp.inner_apply, Fin.sum_univ_two]
  have hmargin_s (b : Bool) : 3 ≤ inner ℝ (Y b • X b) θ_star := by
    cases b <;> simp [X, Y, θ_star, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  refine ⟨5, 1 / 10, μ, X, Y, θ₁, θ_inf, θ_star, Real.log 9, 3,
    by norm_num, by norm_num, by norm_num, hprob,
    continuous_of_discreteTopology.aestronglyMeasurable,
    continuous_of_discreteTopology.aestronglyMeasurable,
    ?_, fun b ↦ by cases b <;> simp [Y],
    hball _ _ (by nlinarith [log_nine_lt_three]), hball _ _ (by norm_num),
    hball _ _ (by norm_num), ?_, ?_,
    log_two_add_sqrt_three_lt_log_nine, log_nine_lt_three.le, ?_, ?_, ?_⟩
  · refine Eventually.of_forall fun b i ↦ ?_
    cases b <;> fin_cases i <;> simp [X]
  · intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) heq
    simp [θ₁, θ_inf] at h0
    linarith [log_nine_lt_three]
  · intro heq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) heq
    simp [θ_inf, θ_star] at h1
    norm_num at h1
  · refine Eventually.of_forall fun b ↦ ?_
    exact ⟨(hmargin₁ b).ge,
      (hmargin₁ b).trans_le (log_nine_lt_three.le.trans_eq (hmargin_i b).symm),
      (hmargin_i b).le.trans (hmargin_s b)⟩
  · exact Eventually.of_forall fun b ↦ (hmargin_i b).ge
  · have hzero : (fun ω : Bool ↦
        ((1 - (1 / 10 : ℝ)) * ProbabilityTheory.marginAlphaLossDeriv 1 (inner ℝ (Y ω • X ω) θ₁) -
          (1 / 10 : ℝ) * ProbabilityTheory.marginAlphaLossDeriv 1 (inner ℝ (-(Y ω • X ω)) θ₁)) •
        (Y ω • X ω)) = 0 := by
      ext b : 1
      have hin1 := hmargin₁ b
      have hin_neg : inner ℝ (-(Y b • X b)) θ₁ = -Real.log 9 := by rw [inner_neg_left, hin1]
      simp only [Pi.zero_apply, hin1, hin_neg, marginAlphaLossDeriv_one_log_nine.1,
        marginAlphaLossDeriv_one_log_nine.2]
      norm_num
    rw [noisyAlphaRiskGrad_def, hzero]
    simp

end TaylorLagrangeUpperBound

end Papers.arxiv_2302_09114
