module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ante Bing, Donna Spiegelman, Daniel Nevo,
   Judith J. Lok, "Learn-As-you-GO (LAGO) Trials: Optimizing Treatments and Preventing Trial
   Failure Through Ongoing Learning", arXiv:2307.06552 (v1), https://arxiv.org/abs/2307.06552.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.QuantileConvergence
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2307_06552.Consistency
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import PaperLib.Order.Filter.LiminfLimsup
import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Confidence Sets for Optimal Interventions and Pointwise Confidence Intervals

This module formalizes Section 6 (`\section{Confidence sets and confidence bands}`) of Bing,
Spiegelman, Nevo, and Lok (`arXiv:2307.06552v1`) for pointwise
confidence intervals and optimal-intervention confidence sets (with simultaneous Scheffé
confidence bands formalized in `Papers.arxiv_2307_06552.ConfidenceBands`), together with a
genuine-carrier counterexample and sharp repair for the optimal-intervention confidence set:

1. **Pointwise Confidence Intervals (`CI_{g(μ)}`, `CI_μ`)**: sandwich variance estimator
   `lagoMeanVarEst`, linear-predictor confidence interval `lagoLinearPredCI`, inverse-link
   confidence interval `lagoMeanCI`, and asymptotic $1 - \alpha$ pointwise coverage
   (`tendsto_measureReal_mem_lagoLinearPredCI`, `tendsto_measureReal_mem_lagoMeanCI`).
2. **Optimal-Intervention Confidence Set (`CS(x^{opt})`), Binding Coverage, Erratum & Repair**:
   the inversion confidence set `lagoOptConfidenceSet`, exact asymptotic $1 - \alpha$ coverage when
   the outcome constraint binds (`tendsto_measureReal_mem_lagoOptConfidenceSet_of_glmMean_eq`,
   `tendsto_measureReal_mem_lagoOptConfidenceSet_linearCost`,
   `tendsto_measureReal_mem_lagoOptConfidenceSet_cubicCost2D`), the slack-optimum counterexample
   where coverage tends to $0$ (`tendsto_measureReal_mem_lagoOptConfidenceSet_eq_zero_of_slack`),
   and the sharp unconditional one-sided repair `lagoOptUpperConfidenceSet` achieving asymptotic
   coverage at least $1 - \alpha / 2 \ge 1 - \alpha$ everywhere on the feasible set
   (`le_liminf_measureReal_mem_lagoOptUpperConfidenceSet`).

## Main declarations

* `Papers.arxiv_2307_06552.lagoMeanVarEst`,
  `Papers.arxiv_2307_06552.lagoLinearPredCI`,
  `Papers.arxiv_2307_06552.lagoMeanCI`,
  `Papers.arxiv_2307_06552.tendsto_measureReal_mem_lagoLinearPredCI`,
  `Papers.arxiv_2307_06552.tendsto_measureReal_mem_lagoMeanCI`.
* `Papers.arxiv_2307_06552.lagoOptConfidenceSet`,
  `Papers.arxiv_2307_06552.tendsto_measureReal_mem_lagoOptConfidenceSet_of_glmMean_eq`,
  `Papers.arxiv_2307_06552.tendsto_measureReal_mem_lagoOptConfidenceSet_linearCost`,
  `Papers.arxiv_2307_06552.tendsto_measureReal_mem_lagoOptConfidenceSet_cubicCost2D`,
  `Papers.arxiv_2307_06552.isOptimalIntervention_lower_of_gt`,
  `Papers.arxiv_2307_06552.tendsto_measureReal_mem_lagoOptConfidenceSet_eq_zero_of_slack`,
  `Papers.arxiv_2307_06552.lagoOptUpperConfidenceSet`,
  `Papers.arxiv_2307_06552.le_liminf_measureReal_mem_lagoOptUpperConfidenceSet`.

## Source correspondence

From `main.tex` (`arXiv:2307.06552v1`):

* Section `\ref{confidence}`, lines 370–376:
  `lagoMeanVarEst`, `lagoLinearPredCI`, `lagoMeanCI`,
  `tendsto_measureReal_mem_lagoLinearPredCI`, `tendsto_measureReal_mem_lagoMeanCI`.
* Section `\ref{confidence}`, lines 375–379:
  `lagoOptConfidenceSet`, `tendsto_measureReal_mem_lagoOptConfidenceSet_of_glmMean_eq`,
  `tendsto_measureReal_mem_lagoOptConfidenceSet_linearCost`,
  `tendsto_measureReal_mem_lagoOptConfidenceSet_cubicCost2D`,
  `isOptimalIntervention_lower_of_gt`,
  `tendsto_measureReal_mem_lagoOptConfidenceSet_eq_zero_of_slack`,
  `lagoOptUpperConfidenceSet`, `le_liminf_measureReal_mem_lagoOptUpperConfidenceSet`.

## Formalization Notes

* **`arXiv:2307.06552v1` Section `\ref{confidence}`, lines 378–379 (`CS(x^{opt})`)**:
  The paper claims that $CS(\boldsymbol{x}^{\mathrm{opt}}) = \{\boldsymbol{x} \in [L, U] :
  \theta \in CI_{\mu}(\boldsymbol{x})\}$ contains $\boldsymbol{x}^{\mathrm{opt}}$ with
  asymptotic probability at least $1 - \alpha$ ($0.95$). This requires the target-outcome
  constraint to bind ($\mu(\boldsymbol{x}^{\mathrm{opt}}, \tilde{\boldsymbol{z}};
  \boldsymbol{\beta}^*) = \theta$, e.g. when $\mu(L, \tilde{\boldsymbol{z}};
  \boldsymbol{\beta}^*) \le \theta$ and cost is strictly increasing). When $\theta <
  \mu(L, \tilde{\boldsymbol{z}}; \boldsymbol{\beta}^*)$, the unique optimal intervention is
  $\boldsymbol{x}^{\mathrm{opt}} = L$ with slack outcome $\mu(L, \tilde{\boldsymbol{z}};
  \boldsymbol{\beta}^*) > \theta$, and its asymptotic inclusion probability in
  $CS(\boldsymbol{x}^{\mathrm{opt}})$ converges to $0 < 1 - \alpha$
  (`tendsto_measureReal_mem_lagoOptConfidenceSet_eq_zero_of_slack`). Replacing $\theta \in
  CI_{\mu}(\boldsymbol{x})$ by $\exists \mu \in CI_{\mu}(\boldsymbol{x}), \theta \le \mu$
  (`lagoOptUpperConfidenceSet`) yields unconditional asymptotic coverage at least
  $1 - \alpha / 2 \ge 1 - \alpha$ for all feasible interventions
  (`le_liminf_measureReal_mem_lagoOptUpperConfidenceSet`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal RealInnerProductSpace
open scoped Topology

namespace Papers.arxiv_2307_06552

/-! ### 1. Pointwise Linear-Predictor and Mean-Outcome Confidence Intervals -/

section PointwiseCI

/-- Every GLM design vector `(1, xᵀ, z̃ᵀ)ᵀ` is nonzero because its intercept coordinate equals
`1`. -/
theorem designVec_ne_zero {p q : ℕ} (x : EuclideanSpace ℝ (Fin p))
    (zTilde : EuclideanSpace ℝ (Fin q)) :
    designVec x zTilde ≠ 0 := by
  intro hzero
  have h1 := congr_arg (fun v : EuclideanSpace ℝ (ParamIdx p q) ↦ v (Sum.inl ())) hzero
  simp at h1

/-- For any positive-definite covariance matrix `SigmaMat` and any `(x, z̃)`, the design-vector
quadratic form `⟪designVec x zTilde, SigmaMat (designVec x zTilde)⟫_ℝ` is strictly positive. -/
theorem pos_inner_designVec_of_posDef {p q : ℕ}
    {SigmaMat : Matrix (ParamIdx p q) (ParamIdx p q) ℝ} (hSigma : SigmaMat.PosDef)
    (x : EuclideanSpace ℝ (Fin p)) (zTilde : EuclideanSpace ℝ (Fin q)) :
    0 < ⟪designVec x zTilde,
      Matrix.toEuclideanCLM (𝕜 := ℝ) SigmaMat (designVec x zTilde)⟫_ℝ := by
  have hne : (designVec x zTilde).ofLp ≠ 0 := fun h0 ↦
    designVec_ne_zero x zTilde (by ext i; exact congr_fun h0 i)
  have heq : ⟪designVec x zTilde,
        Matrix.toEuclideanCLM (𝕜 := ℝ) SigmaMat (designVec x zTilde)⟫_ℝ =
      star (designVec x zTilde).ofLp ⬝ᵥ SigmaMat *ᵥ (designVec x zTilde).ofLp := by
    rw [Matrix.inner_toEuclideanCLM]
    simp only [star_trivial]
  rw [heq]
  simpa only [RCLike.re_to_real] using hSigma.re_dotProduct_pos hne

/-- Estimated asymptotic variance $\hat{\sigma}^2_{\mu}(\hat{\beta}; x, \tilde{z}) =
n^{-1} (1, x^T, \tilde{z}^T) \hat{\Sigma} (1, x^T, \tilde{z}^T)^T$ for the linear predictor
`⟪designVec x zTilde, βHat⟫_ℝ`. -/
def lagoMeanVarEst {p q : ℕ} (n : ℕ)
    (SigmaHat : Matrix (ParamIdx p q) (ParamIdx p q) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (zTilde : EuclideanSpace ℝ (Fin q)) : ℝ :=
  (n : ℝ)⁻¹ *
    ⟪designVec x zTilde, Matrix.toEuclideanCLM (𝕜 := ℝ) SigmaHat (designVec x zTilde)⟫_ℝ

/-- Unfolding lemma for `lagoMeanVarEst`. -/
theorem lagoMeanVarEst_def {p q : ℕ} (n : ℕ)
    (SigmaHat : Matrix (ParamIdx p q) (ParamIdx p q) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (zTilde : EuclideanSpace ℝ (Fin q)) :
    lagoMeanVarEst n SigmaHat x zTilde =
      (n : ℝ)⁻¹ *
        ⟪designVec x zTilde, Matrix.toEuclideanCLM (𝕜 := ℝ) SigmaHat (designVec x zTilde)⟫_ℝ := by
  rfl

/-- Canceling the `n` factor against `lagoMeanVarEst` for `0 < n`. -/
theorem mul_lagoMeanVarEst {p q : ℕ} {n : ℕ} (hn : 0 < n)
    (SigmaHat : Matrix (ParamIdx p q) (ParamIdx p q) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (zTilde : EuclideanSpace ℝ (Fin q)) :
    (n : ℝ) * lagoMeanVarEst n SigmaHat x zTilde =
      ⟪designVec x zTilde, Matrix.toEuclideanCLM (𝕜 := ℝ) SigmaHat (designVec x zTilde)⟫_ℝ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [lagoMeanVarEst_def, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]

/-- Two-sided level-`1 - α` pointwise confidence interval $CI_{g(\mu)}$ for the linear predictor
$(1, x^T, \tilde{z}^T) \beta^*$ using the standard normal critical value
`stdNormalQuantile (1 - α / 2)`. -/
def lagoLinearPredCI {p q : ℕ} (n : ℕ) (α : ℝ)
    (βHat : EuclideanSpace ℝ (ParamIdx p q))
    (SigmaHat : Matrix (ParamIdx p q) (ParamIdx p q) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (zTilde : EuclideanSpace ℝ (Fin q)) : Set ℝ :=
  Set.Icc
    (⟪designVec x zTilde, βHat⟫_ℝ -
      stdNormalQuantile (1 - α / 2) * Real.sqrt (lagoMeanVarEst n SigmaHat x zTilde))
    (⟪designVec x zTilde, βHat⟫_ℝ +
      stdNormalQuantile (1 - α / 2) * Real.sqrt (lagoMeanVarEst n SigmaHat x zTilde))

/-- Unfolding lemma for `lagoLinearPredCI`. -/
theorem lagoLinearPredCI_def {p q : ℕ} (n : ℕ) (α : ℝ)
    (βHat : EuclideanSpace ℝ (ParamIdx p q))
    (SigmaHat : Matrix (ParamIdx p q) (ParamIdx p q) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (zTilde : EuclideanSpace ℝ (Fin q)) :
    lagoLinearPredCI n α βHat SigmaHat x zTilde =
      Set.Icc
        (⟪designVec x zTilde, βHat⟫_ℝ -
          stdNormalQuantile (1 - α / 2) * Real.sqrt (lagoMeanVarEst n SigmaHat x zTilde))
        (⟪designVec x zTilde, βHat⟫_ℝ +
          stdNormalQuantile (1 - α / 2) * Real.sqrt (lagoMeanVarEst n SigmaHat x zTilde)) := by
  rfl

/-- Membership characterization for `lagoLinearPredCI` in absolute-deviation form. -/
@[simp, grind =]
theorem mem_lagoLinearPredCI_iff {p q : ℕ} {n : ℕ} {α : ℝ}
    {βHat : EuclideanSpace ℝ (ParamIdx p q)}
    {SigmaHat : Matrix (ParamIdx p q) (ParamIdx p q) ℝ}
    {x : EuclideanSpace ℝ (Fin p)} {zTilde : EuclideanSpace ℝ (Fin q)} {η : ℝ} :
    η ∈ lagoLinearPredCI n α βHat SigmaHat x zTilde ↔
      |η - ⟪designVec x zTilde, βHat⟫_ℝ| ≤
        stdNormalQuantile (1 - α / 2) * Real.sqrt (lagoMeanVarEst n SigmaHat x zTilde) := by
  rw [lagoLinearPredCI_def, Set.mem_Icc, abs_sub_le_iff]
  constructor <;> intro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Two-sided level-`1 - α` pointwise confidence interval $CI_{\mu} = h(CI_{g(\mu)})$ for the
mean outcome $h(\langle (1, x^T, \tilde{z}^T)^T, \beta^* \rangle)$. -/
def lagoMeanCI {p q : ℕ} (h : ℝ → ℝ) (n : ℕ) (α : ℝ)
    (βHat : EuclideanSpace ℝ (ParamIdx p q))
    (SigmaHat : Matrix (ParamIdx p q) (ParamIdx p q) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (zTilde : EuclideanSpace ℝ (Fin q)) : Set ℝ :=
  h '' lagoLinearPredCI n α βHat SigmaHat x zTilde

/-- Unfolding lemma for `lagoMeanCI`. -/
theorem lagoMeanCI_def {p q : ℕ} (h : ℝ → ℝ) (n : ℕ) (α : ℝ)
    (βHat : EuclideanSpace ℝ (ParamIdx p q))
    (SigmaHat : Matrix (ParamIdx p q) (ParamIdx p q) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (zTilde : EuclideanSpace ℝ (Fin q)) :
    lagoMeanCI h n α βHat SigmaHat x zTilde =
      h '' lagoLinearPredCI n α βHat SigmaHat x zTilde := by
  rfl

/-- When the inverse link `h` is continuous and monotone and the interval radius is nonnegative,
`lagoMeanCI` equals the closed interval between the mapped endpoints. -/
theorem lagoMeanCI_eq_Icc {p q : ℕ} {h : ℝ → ℝ} (hh_cont : Continuous h)
    (hh_mono : Monotone h) (n : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (βHat : EuclideanSpace ℝ (ParamIdx p q))
    (SigmaHat : Matrix (ParamIdx p q) (ParamIdx p q) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (zTilde : EuclideanSpace ℝ (Fin q)) :
    lagoMeanCI h n α βHat SigmaHat x zTilde =
      Set.Icc
        (h (⟪designVec x zTilde, βHat⟫_ℝ -
          stdNormalQuantile (1 - α / 2) * Real.sqrt (lagoMeanVarEst n SigmaHat x zTilde)))
        (h (⟪designVec x zTilde, βHat⟫_ℝ +
          stdNormalQuantile (1 - α / 2) * Real.sqrt (lagoMeanVarEst n SigmaHat x zTilde))) := by
  have hq_nonneg : 0 ≤ stdNormalQuantile (1 - α / 2) := by
    rw [← stdNormalQuantile_one_half]
    exact (strictMonoOn_stdNormalQuantile.monotoneOn)
      ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hr_nonneg :
      0 ≤ stdNormalQuantile (1 - α / 2) * Real.sqrt (lagoMeanVarEst n SigmaHat x zTilde) :=
    mul_nonneg hq_nonneg (Real.sqrt_nonneg _)
  let a := ⟪designVec x zTilde, βHat⟫_ℝ -
    stdNormalQuantile (1 - α / 2) * Real.sqrt (lagoMeanVarEst n SigmaHat x zTilde)
  let b := ⟪designVec x zTilde, βHat⟫_ℝ +
    stdNormalQuantile (1 - α / 2) * Real.sqrt (lagoMeanVarEst n SigmaHat x zTilde)
  have hab : a ≤ b := by dsimp [a, b]; linarith
  ext y
  rw [lagoMeanCI_def, lagoLinearPredCI_def, Set.mem_image]
  constructor
  · rintro ⟨η, hη, rfl⟩
    exact ⟨hh_mono hη.1, hh_mono hη.2⟩
  · intro hy
    exact intermediate_value_Icc hab hh_cont.continuousOn hy

/-- Characterization of membership in `lagoMeanCI` via image preimage. -/
theorem mem_lagoMeanCI_iff {p q : ℕ} {h : ℝ → ℝ}
    {n : ℕ} {α : ℝ} {βHat : EuclideanSpace ℝ (ParamIdx p q)}
    {SigmaHat : Matrix (ParamIdx p q) (ParamIdx p q) ℝ}
    {x : EuclideanSpace ℝ (Fin p)} {zTilde : EuclideanSpace ℝ (Fin q)} {y : ℝ} :
    y ∈ lagoMeanCI h n α βHat SigmaHat x zTilde ↔
      ∃ η ∈ lagoLinearPredCI n α βHat SigmaHat x zTilde, h η = y :=
  Iff.rfl

/-- Specialization of `mem_lagoMeanCI_iff` at the true conditional mean
`glmMean h x zTilde βStar`: membership reduces to linear-predictor coverage. -/
@[simp]
theorem glmMean_mem_lagoMeanCI_iff {p q : ℕ} {h : ℝ → ℝ} (hh : StrictMono h)
    {n : ℕ} {α : ℝ} {βHat βStar : EuclideanSpace ℝ (ParamIdx p q)}
    {SigmaHat : Matrix (ParamIdx p q) (ParamIdx p q) ℝ}
    {x : EuclideanSpace ℝ (Fin p)} {zTilde : EuclideanSpace ℝ (Fin q)} :
    glmMean h x zTilde βStar ∈ lagoMeanCI h n α βHat SigmaHat x zTilde ↔
      ⟪designVec x zTilde, βStar⟫_ℝ ∈ lagoLinearPredCI n α βHat SigmaHat x zTilde := by
  rw [lagoMeanCI_def, glmMean_def]
  exact ⟨fun ⟨η, hη, heq⟩ ↦ hh.injective heq ▸ hη, fun hη ↦ ⟨_, hη, rfl⟩⟩

private lemma stdNormalQuantile_one_sub_half_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < stdNormalQuantile (1 - α / 2) := by
  rw [← stdNormalQuantile_one_half]
  exact strictMonoOn_stdNormalQuantile ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩
    (by linarith)

private lemma sqrt_inner_eq_sqrt_n_mul_var {p q n : ℕ} (hn : 0 < n)
    (SigmaHat : Matrix (ParamIdx p q) (ParamIdx p q) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (zTilde : EuclideanSpace ℝ (Fin q)) :
    Real.sqrt ⟪designVec x zTilde,
        Matrix.toEuclideanCLM (𝕜 := ℝ) SigmaHat (designVec x zTilde)⟫_ℝ =
      Real.sqrt n * Real.sqrt (lagoMeanVarEst n SigmaHat x zTilde) := by
  have hnonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  rw [← Real.sqrt_mul hnonneg, mul_lagoMeanVarEst hn]

private lemma abs_measureReal_sub_le_symmDiff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (A B : Set Ω) :
    |P.real B - P.real A| ≤ P.real (symmDiff B A) := by
  have h1 : P.real B ≤ P.real A + P.real (B \ A) :=
    (measureReal_mono (fun ω hω ↦ by
      by_cases ha : ω ∈ A <;> [exact Or.inl ha; exact Or.inr ⟨hω, ha⟩])
      (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have h2 : P.real A ≤ P.real B + P.real (A \ B) :=
    (measureReal_mono (fun ω hω ↦ by
      by_cases hb : ω ∈ B <;> [exact Or.inl hb; exact Or.inr ⟨hω, hb⟩])
      (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have h3 := measureReal_mono (μ := P)
    (Set.subset_union_left (s := B \ A) (t := A \ B)) (measure_ne_top _ _)
  have h4 := measureReal_mono (μ := P)
    (Set.subset_union_right (s := B \ A) (t := A \ B)) (measure_ne_top _ _)
  rw [Set.symmDiff_def]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma measureReal_sub_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A B : Set Ω) :
    P.real A - P.real B ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨by linarith [measureReal_nonneg (μ := P) (s := A), measureReal_le_one (μ := P) (s := B)],
   by linarith [measureReal_le_one (μ := P) (s := A), measureReal_nonneg (μ := P) (s := B)]⟩

private lemma measureReal_abs_le_of_tendsto_gaussianReal_std
    {ι Ω' : Type*} {Ω : ι → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ι) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter ι} [l.IsCountablyGenerated] {T : (m : ι) → Ω m → ℝ} {W : Ω' → ℝ}
    (hTW : TendstoInDistribution T l W P P')
    (hW : HasLaw W (gaussianReal 0 1) P')
    {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun m ↦ (P m).real {ω | |T m ω| ≤ q}) l
      (𝓝 (cdf (gaussianReal 0 1) q - cdf (gaussianReal 0 1) (-q))) := by
  have hUnif : Tendsto (fun m ↦ sSup (Set.range fun x : ℝ ↦
      |(P m).real {ω | T m ω ≤ x} - cdf (gaussianReal 0 1) x|)) l (𝓝 0) :=
    (tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub one_ne_zero
      hTW.forall_aemeasurable hW).mp hTW
  have hPt (x : ℝ) : Tendsto (fun m ↦ (P m).real {ω | T m ω ≤ x}) l
      (𝓝 (cdf (gaussianReal 0 1) x)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hUnif
    rw [Real.norm_eq_abs]
    have hbdd : BddAbove (Set.range fun y : ℝ ↦
        |(P m).real {ω | T m ω ≤ y} - cdf (gaussianReal 0 1) y|) := by
      convert bddAbove_range_abs_measureReal_le_sub (P m) (gaussianReal 0 1) (T m) id using 2
      ext y; simp only [cdf_eq_real, id_eq]; rfl
    exact le_csSup hbdd ⟨x, rfl⟩
  have hLtNeg : Tendsto (fun m ↦ (P m).real {ω | T m ω < -q}) l
      (𝓝 (cdf (gaussianReal 0 1) (-q))) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hcont : Continuous (cdf (gaussianReal 0 1)) := by
      have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
      exact Measure.continuous_cdf_of_noAtoms (gaussianReal 0 1)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont.continuousAt (ε / 2) (half_pos hε)
    have hDiff : |cdf (gaussianReal 0 1) (-q - δ / 2) - cdf (gaussianReal 0 1) (-q)| < ε / 2 := by
      simpa only [Real.dist_eq] using hδ (by
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ_pos)]; linarith)
    filter_upwards [(hPt (-q)).eventually (Metric.ball_mem_nhds _ (half_pos hε)),
      (hPt (-q - δ / 2)).eventually (Metric.ball_mem_nhds _ (half_pos hε))] with m hm1 hm2
    rw [Real.dist_eq] at hm1 hm2 ⊢
    have hLo : (P m).real {ω | T m ω ≤ -q - δ / 2} ≤ (P m).real {ω | T m ω < -q} :=
      measureReal_mono (fun ω (h : T m ω ≤ -q - δ / 2) ↦ by change T m ω < -q; linarith)
        (measure_ne_top _ _)
    have hHi : (P m).real {ω | T m ω < -q} ≤ (P m).real {ω | T m ω ≤ -q} :=
      measureReal_mono (fun ω (h : T m ω < -q) ↦ h.le) (measure_ne_top _ _)
    rw [abs_lt] at hm1 hm2 hDiff ⊢
    exact ⟨by linarith, by linarith⟩
  refine ((hPt q).sub hLtNeg).congr fun m ↦ ?_
  have hPart : {ω | T m ω ≤ q} = {ω | T m ω < -q} ∪ {ω | |T m ω| ≤ q} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, abs_le]
    exact ⟨fun h ↦ (lt_or_ge (T m ω) (-q)).imp id fun hge ↦ ⟨hge, h⟩,
      fun h ↦ h.elim (fun hlt ↦ le_trans hlt.le (neg_le_self hq)) And.right⟩
  have hDisj : Disjoint {ω | T m ω < -q} {ω | |T m ω| ≤ q} :=
    Set.disjoint_left.mpr fun ω hlt hle ↦ by
      simp only [Set.mem_ofPred_eq, abs_le] at hlt hle; linarith
  have hUnion := measureReal_union₀
    (nullMeasurableSet_le (hTW.forall_aemeasurable m).norm aemeasurable_const) hDisj.aedisjoint
    (measure_ne_top _ _) (measure_ne_top _ _)
  change (P m).real ({ω | T m ω < -q} ∪ {ω | |T m ω| ≤ q}) =
    (P m).real {ω | T m ω < -q} + (P m).real {ω | |T m ω| ≤ q} at hUnion
  rw [← hPart] at hUnion
  linarith

private lemma tendsto_measureReal_abs_designVec_matrix_sub_ge
    {ι : Type*} {Ω : ι → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ι) → Measure (Ω m)} [∀ m, IsFiniteMeasure (P m)]
    {l : Filter ι} {p q : ℕ}
    {SigmaHat : (m : ι) → Ω m → Matrix (ParamIdx p q) (ParamIdx p q) ℝ}
    {SigmaMat : Matrix (ParamIdx p q) (ParamIdx p q) ℝ}
    (hSigmaHat : ∀ j k : ParamIdx p q, ∀ δ > 0,
      Tendsto (fun m ↦ (P m).real {ω | δ ≤ |SigmaHat m ω j k - SigmaMat j k|}) l (𝓝 0))
    (x : EuclideanSpace ℝ (Fin p)) (zTilde : EuclideanSpace ℝ (Fin q))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ (P m).real {ω | ε ≤
      |⟪designVec x zTilde, Matrix.toEuclideanCLM (𝕜 := ℝ) (SigmaHat m ω) (designVec x zTilde)⟫_ℝ -
        ⟪designVec x zTilde,
          Matrix.toEuclideanCLM (𝕜 := ℝ) SigmaMat (designVec x zTilde)⟫_ℝ|})
      l (𝓝 0) := by
  let d := designVec x zTilde
  let M : ℝ := ‖d‖ ^ 2 + 1
  have hM : 0 < M := by positivity
  let δ : ℝ := ε / (((Fintype.card (ParamIdx p q) : ℝ) ^ 2 + 1) * M)
  have hδ : 0 < δ := by positivity
  have hEvent : ∀ m,
      {ω | ε ≤ |⟪d, Matrix.toEuclideanCLM (𝕜 := ℝ) (SigmaHat m ω) d⟫_ℝ -
        ⟪d, Matrix.toEuclideanCLM (𝕜 := ℝ) SigmaMat d⟫_ℝ|} ⊆
      ⋃ r : ParamIdx p q × ParamIdx p q, {ω | δ ≤ |SigmaHat m ω r.1 r.2 - SigmaMat r.1 r.2|} := by
    intro m ω hω
    by_contra hNot
    have hNot' :
        ∀ r : ParamIdx p q × ParamIdx p q, |SigmaHat m ω r.1 r.2 - SigmaMat r.1 r.2| < δ :=
      fun r ↦ by by_contra! hge; exact hNot (Set.mem_iUnion.mpr ⟨r, hge⟩)
    have hdiff :
        ⟪d, Matrix.toEuclideanCLM (𝕜 := ℝ) (SigmaHat m ω) d⟫_ℝ -
          ⟪d, Matrix.toEuclideanCLM (𝕜 := ℝ) SigmaMat d⟫_ℝ =
        ∑ j : ParamIdx p q, ∑ k : ParamIdx p q, d j * d k * (SigmaHat m ω j k - SigmaMat j k) := by
      rw [Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have hbound :
        |⟪d, Matrix.toEuclideanCLM (𝕜 := ℝ) (SigmaHat m ω) d⟫_ℝ -
          ⟪d, Matrix.toEuclideanCLM (𝕜 := ℝ) SigmaMat d⟫_ℝ| ≤
        ∑ j : ParamIdx p q, ∑ k : ParamIdx p q,
          |d j| * |d k| * |SigmaHat m ω j k - SigmaMat j k| := by
      rw [hdiff]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
        simp only [abs_mul, le_refl])
    have hterm : ∀ j k : ParamIdx p q,
        |d j| * |d k| * |SigmaHat m ω j k - SigmaMat j k| ≤ M * δ := fun j k ↦ by
      have hdj : |d j| ≤ ‖d‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le d j
      have hdk : |d k| ≤ ‖d‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le d k
      have hd_prod : |d j| * |d k| ≤ M := by
        calc |d j| * |d k| ≤ ‖d‖ * ‖d‖ := mul_le_mul hdj hdk (abs_nonneg _) (norm_nonneg _)
          _ = ‖d‖ ^ 2 := (sq ‖d‖).symm
          _ ≤ M := by dsimp [M]; linarith
      exact mul_le_mul hd_prod (hNot' (j, k)).le (abs_nonneg _) hM.le
    have hsum :
        ∑ j : ParamIdx p q, ∑ k : ParamIdx p q,
          |d j| * |d k| * |SigmaHat m ω j k - SigmaMat j k| < ε := by
      calc ∑ j : ParamIdx p q, ∑ k : ParamIdx p q,
              |d j| * |d k| * |SigmaHat m ω j k - SigmaMat j k|
          ≤ ∑ _j : ParamIdx p q, ∑ _k : ParamIdx p q, M * δ :=
            Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hterm j k
        _ = (Fintype.card (ParamIdx p q) : ℝ) ^ 2 * (M * δ) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
        _ < ((Fintype.card (ParamIdx p q) : ℝ) ^ 2 + 1) * (M * δ) := by nlinarith [mul_pos hM hδ]
        _ = ε := by
            dsimp [δ]
            have hC : ((Fintype.card (ParamIdx p q) : ℝ) ^ 2 + 1) ≠ 0 := by positivity
            field_simp [hC, hM.ne']
    exact not_le_of_gt (hbound.trans_lt hsum) hω
  refine squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun m ↦ (measureReal_mono (hEvent m) (measure_ne_top _ _)).trans
      (measureReal_iUnion_fintype_le _)) ?_
  simpa only [Finset.sum_const, nsmul_zero] using
    tendsto_finsetSum (Finset.univ : Finset (ParamIdx p q × ParamIdx p q)) fun r _ ↦
      hSigmaHat r.1 r.2 δ hδ

private lemma studentizedDesignPivot_tendsto
    {ι Ω' : Type*} {Ω : ι → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ι) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter ι} [l.IsCountablyGenerated] {p q : ℕ} {n : ι → ℕ}
    {βStar : EuclideanSpace ℝ (ParamIdx p q)}
    {SigmaMat : Matrix (ParamIdx p q) (ParamIdx p q) ℝ} (hSigma : SigmaMat.PosDef)
    {βHat : (m : ι) → Ω m → EuclideanSpace ℝ (ParamIdx p q)}
    {SigmaHat : (m : ι) → Ω m → Matrix (ParamIdx p q) (ParamIdx p q) ℝ}
    {Z : Ω' → EuclideanSpace ℝ (ParamIdx p q)}
    (hAN : TendstoInDistribution
      (fun m ω ↦ Real.sqrt (n m) • (βHat m ω - βStar)) l Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 SigmaMat) P')
    (hSigmaHat_meas : ∀ m, AEMeasurable (SigmaHat m) (P m))
    (hSigmaHat : ∀ j k : ParamIdx p q, ∀ ε > 0,
      Tendsto (fun m ↦ (P m).real {ω | ε ≤ |SigmaHat m ω j k - SigmaMat j k|}) l (𝓝 0))
    (x : EuclideanSpace ℝ (Fin p)) (zTilde : EuclideanSpace ℝ (Fin q))
    (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    let d := designVec x zTilde
    let c := Real.sqrt ⟪d, Matrix.toEuclideanCLM (𝕜 := ℝ) SigmaMat d⟫_ℝ
    let s := fun m ω ↦ Real.sqrt ⟪d, Matrix.toEuclideanCLM (𝕜 := ℝ) (SigmaHat m ω) d⟫_ℝ
    0 < c ∧
      (∀ ε > 0, Tendsto (fun m ↦ (P m).real {ω | ε ≤ |s m ω - c|}) l (𝓝 0)) ∧
      TendstoInDistribution
        (fun m ω ↦ (sgn * ⟪Real.sqrt (n m) • (βHat m ω - βStar), d⟫_ℝ) / s m ω)
        l (id : ℝ → ℝ) P (gaussianReal 0 1) := by
  let d := designVec x zTilde
  let u : EuclideanSpace ℝ (ParamIdx p q) := sgn • d
  let v : ℝ := ⟪d, Matrix.toEuclideanCLM (𝕜 := ℝ) SigmaMat d⟫_ℝ
  have hv_pos : 0 < v := pos_inner_designVec_of_posDef hSigma x zTilde
  let c : ℝ := Real.sqrt v
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hv_pos
  have hsgn_sq : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hdot : u.ofLp ⬝ᵥ SigmaMat.mulVec u.ofLp = c ^ 2 := by
    have hudot : u.ofLp ⬝ᵥ SigmaMat.mulVec u.ofLp =
        sgn ^ 2 * (d.ofLp ⬝ᵥ SigmaMat.mulVec d.ofLp) := by
      dsimp [u]; rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      ring
    rw [hudot, hsgn_sq, one_mul, Real.sq_sqrt hv_pos.le, ← Matrix.inner_toEuclideanCLM]
  have hNumDist : TendstoInDistribution
      (fun m ω ↦ ⟪Real.sqrt (n m) • (βHat m ω - βStar), u⟫_ℝ) l
      (fun ω' ↦ ⟪Z ω', u⟫_ℝ) P P' :=
    hAN.continuous_comp (continuous_id.inner continuous_const)
  have hNumDist' : TendstoInDistribution
      (fun m ω ↦ sgn * ⟪Real.sqrt (n m) • (βHat m ω - βStar), d⟫_ℝ) l
      (fun ω' ↦ ⟪Z ω', u⟫_ℝ) P P' :=
    hNumDist.congr (fun _ ↦ ae_of_all _ fun _ ↦ by dsimp [u]; rw [real_inner_smul_right])
      EventuallyEq.rfl
  have hZProjLaw : HasLaw (fun ω' ↦ ⟪Z ω', u⟫_ℝ) (gaussianReal 0 ⟨c ^ 2, sq_nonneg c⟩) P' := by
    have h0 := hasLaw_inner_right_multivariateGaussian hSigma.posSemidef hZ u
    rw [inner_zero_left] at h0
    have hvEq : (⟨u.ofLp ⬝ᵥ SigmaMat.mulVec u.ofLp,
        hSigma.posSemidef.dotProduct_mulVec_nonneg u.ofLp⟩ : ℝ≥0) =
        (⟨c ^ 2, sq_nonneg c⟩ : ℝ≥0) := Subtype.ext hdot
    exact hvEq ▸ h0
  let s (m : ι) (ω : Ω m) : ℝ :=
    Real.sqrt ⟪d, Matrix.toEuclideanCLM (𝕜 := ℝ) (SigmaHat m ω) d⟫_ℝ
  have hs_meas : ∀ m, AEMeasurable (s m) (P m) := fun m ↦ by
    have hclm : Continuous (fun M : Matrix (ParamIdx p q) (ParamIdx p q) ℝ ↦
        Matrix.toEuclideanCLM (𝕜 := ℝ) M d) :=
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (ParamIdx p q)) d).continuous.comp
        Matrix.continuous_toEuclideanCLM
    exact (Real.continuous_sqrt.comp (continuous_const.inner hclm)).measurable.comp_aemeasurable
      (hSigmaHat_meas m)
  have hs_prob : ∀ ε > 0, Tendsto (fun m ↦ (P m).real {ω | ε ≤ |s m ω - c|}) l (𝓝 0) := by
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
      (Real.continuous_sqrt.continuousAt (x := v)) ε hε
    refine squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun m ↦ measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _))
      (tendsto_measureReal_abs_designVec_matrix_sub_ge hSigmaHat x zTilde hδ_pos)
    by_contra hlt
    have hlt' : |⟪d, Matrix.toEuclideanCLM (𝕜 := ℝ) (SigmaHat m ω) d⟫_ℝ - v| < δ :=
      lt_of_not_ge hlt
    exact not_le_of_gt
      (by simpa only [s, c, Real.dist_eq] using hδ (by simpa only [Real.dist_eq] using hlt')) hω
  exact ⟨hc_pos, hs_prob,
    tendstoInDistribution_div_gaussianReal_std hc_pos hNumDist' hZProjLaw HasLaw.id hs_meas hs_prob⟩

/-- **Asymptotic pointwise `1 - α` coverage of `lagoLinearPredCI`**: under `α ∈ (0, 1)`, positive
definite asymptotic covariance `SigmaMat`, `0 < n m` eventually, asymptotic normality
`√(n m) • (βHat m - βStar) →_d multivariateGaussian 0 SigmaMat`, and entrywise consistency
`SigmaHat m →_P SigmaMat`, the linear-predictor confidence interval covers `(1, xᵀ, z̃ᵀ) β*` with
probability converging to `1 - α`. -/
theorem tendsto_measureReal_mem_lagoLinearPredCI
    {ι Ω' : Type*} {Ω : ι → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ι) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter ι} [l.IsCountablyGenerated] {p q : ℕ}
    {n : ι → ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {βStar : EuclideanSpace ℝ (ParamIdx p q)}
    {SigmaMat : Matrix (ParamIdx p q) (ParamIdx p q) ℝ} (hSigma : SigmaMat.PosDef)
    {βHat : (m : ι) → Ω m → EuclideanSpace ℝ (ParamIdx p q)}
    {SigmaHat : (m : ι) → Ω m → Matrix (ParamIdx p q) (ParamIdx p q) ℝ}
    {Z : Ω' → EuclideanSpace ℝ (ParamIdx p q)}
    (hn : ∀ᶠ m in l, 0 < n m)
    (hAN : TendstoInDistribution
      (fun m ω ↦ Real.sqrt (n m) • (βHat m ω - βStar)) l Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 SigmaMat) P')
    (hSigmaHat_meas : ∀ m, AEMeasurable (SigmaHat m) (P m))
    (hSigmaHat : ∀ j k : ParamIdx p q, ∀ ε > 0,
      Tendsto (fun m ↦ (P m).real {ω | ε ≤ |SigmaHat m ω j k - SigmaMat j k|}) l (𝓝 0))
    (x : EuclideanSpace ℝ (Fin p)) (zTilde : EuclideanSpace ℝ (Fin q)) :
    Tendsto (fun m ↦ (P m).real
      {ω | ⟪designVec x zTilde, βStar⟫_ℝ ∈
        lagoLinearPredCI (n m) α (βHat m ω) (SigmaHat m ω) x zTilde})
      l (𝓝 (1 - α)) := by
  let d := designVec x zTilde
  let c : ℝ := Real.sqrt ⟪d, Matrix.toEuclideanCLM (𝕜 := ℝ) SigmaMat d⟫_ℝ
  let s (m : ι) (ω : Ω m) : ℝ :=
    Real.sqrt ⟪d, Matrix.toEuclideanCLM (𝕜 := ℝ) (SigmaHat m ω) d⟫_ℝ
  obtain ⟨hc_pos, hs_prob, hRatio⟩ := studentizedDesignPivot_tendsto hSigma hAN hZ
    hSigmaHat_meas hSigmaHat x zTilde 1 (Or.inl rfl)
  have hRatio' : TendstoInDistribution
      (fun m ω ↦ ⟪Real.sqrt (n m) • (βHat m ω - βStar), d⟫_ℝ / s m ω)
      l (id : ℝ → ℝ) P (gaussianReal 0 1) := by simpa only [one_mul] using hRatio
  let q_crit : ℝ := stdNormalQuantile (1 - α / 2)
  have hCovPivot := measureReal_abs_le_of_tendsto_gaussianReal_std (q := q_crit) hRatio' HasLaw.id
    (stdNormalQuantile_one_sub_half_pos hα0 hα1).le
  have h1 : cdf (gaussianReal 0 1) q_crit = 1 - α / 2 :=
    cdf_gaussianReal_stdNormalQuantile (by linarith) (by linarith)
  have h2 : cdf (gaussianReal 0 1) (-q_crit) = α / 2 := by
    rw [cdf_gaussianReal_zero_one_neg, h1]; ring
  rw [h1, h2, show (1 - α / 2 : ℝ) - α / 2 = 1 - α from by ring] at hCovPivot
  let A (m : ι) : Set (Ω m) :=
    {ω | |⟪Real.sqrt (n m) • (βHat m ω - βStar), d⟫_ℝ / s m ω| ≤ q_crit}
  let B (m : ι) : Set (Ω m) :=
    {ω | ⟪d, βStar⟫_ℝ ∈ lagoLinearPredCI (n m) α (βHat m ω) (SigmaHat m ω) x zTilde}
  have hDiffProb : Tendsto (fun m ↦ |(P m).real (B m) - (P m).real (A m)|) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hs_prob (c / 2) (half_pos hc_pos)) (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    filter_upwards [hn] with m hm
    have hsqrt_pos : 0 < Real.sqrt (n m) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
    have hSymm : symmDiff (B m) (A m) ⊆ {ω | c / 2 ≤ |s m ω - c|} := by
      intro ω hω
      by_contra hlt
      simp only [Set.mem_ofPred_eq, not_le] at hlt
      have hs_pos : 0 < s m ω := by linarith [(abs_lt.mp hlt).1]
      have hden := sqrt_inner_eq_sqrt_n_mul_var hm (SigmaHat m ω) x zTilde
      have hnum : ⟪Real.sqrt (n m) • (βHat m ω - βStar), d⟫_ℝ =
          Real.sqrt (n m) * (⟪d, βHat m ω⟫_ℝ - ⟪d, βStar⟫_ℝ) := by
        rw [real_inner_smul_left, real_inner_comm _ _, inner_sub_right]
      have hIff : ω ∈ B m ↔ ω ∈ A m := by
        simp only [B, A, Set.mem_ofPred_eq, mem_lagoLinearPredCI_iff]
        dsimp only [s, q_crit]
        rw [hnum]
        dsimp only [d]
        rw [hden]
        have hdiv_eq :
            Real.sqrt (n m) *
                (⟪designVec x zTilde, βHat m ω⟫_ℝ - ⟪designVec x zTilde, βStar⟫_ℝ) /
              (Real.sqrt (n m) * Real.sqrt (lagoMeanVarEst (n m) (SigmaHat m ω) x zTilde)) =
            -(⟪designVec x zTilde, βStar⟫_ℝ - ⟪designVec x zTilde, βHat m ω⟫_ℝ) /
              Real.sqrt (lagoMeanVarEst (n m) (SigmaHat m ω) x zTilde) := by
          rw [mul_div_mul_left _ _ hsqrt_pos.ne']; ring
        have hsqrtVar_pos : 0 < Real.sqrt (lagoMeanVarEst (n m) (SigmaHat m ω) x zTilde) :=
          (mul_pos_iff_of_pos_left hsqrt_pos).mp (hden ▸ hs_pos)
        rw [hdiv_eq, abs_div, abs_neg, abs_of_pos hsqrtVar_pos, div_le_iff₀ hsqrtVar_pos]
      rcases hω with ⟨hb, hna⟩ | ⟨ha, hnb⟩
      · exact hna (hIff.mp hb)
      · exact hnb (hIff.mpr ha)
    exact (abs_measureReal_sub_le_symmDiff (P m) (A m) (B m)).trans
      (measureReal_mono hSymm (measure_ne_top _ _))
  have hDiff0 : Tendsto (fun m ↦ (P m).real (B m) - (P m).real (A m)) l (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hDiffProb)
  simpa only [zero_add] using (hDiff0.add hCovPivot).congr fun m ↦ by
    dsimp [B, A]; ring

/-- **Asymptotic pointwise `1 - α` coverage of `lagoMeanCI`**: when `h` is strictly increasing,
the inverse-link confidence interval `lagoMeanCI` covers `glmMean h x zTilde βStar` with
asymptotic probability `1 - α`. -/
theorem tendsto_measureReal_mem_lagoMeanCI
    {ι Ω' : Type*} {Ω : ι → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ι) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter ι} [l.IsCountablyGenerated] {p q : ℕ}
    {n : ι → ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {h : ℝ → ℝ} (hh : StrictMono h)
    {βStar : EuclideanSpace ℝ (ParamIdx p q)}
    {SigmaMat : Matrix (ParamIdx p q) (ParamIdx p q) ℝ} (hSigma : SigmaMat.PosDef)
    {βHat : (m : ι) → Ω m → EuclideanSpace ℝ (ParamIdx p q)}
    {SigmaHat : (m : ι) → Ω m → Matrix (ParamIdx p q) (ParamIdx p q) ℝ}
    {Z : Ω' → EuclideanSpace ℝ (ParamIdx p q)}
    (hn : ∀ᶠ m in l, 0 < n m)
    (hAN : TendstoInDistribution
      (fun m ω ↦ Real.sqrt (n m) • (βHat m ω - βStar)) l Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 SigmaMat) P')
    (hSigmaHat_meas : ∀ m, AEMeasurable (SigmaHat m) (P m))
    (hSigmaHat : ∀ j k : ParamIdx p q, ∀ ε > 0,
      Tendsto (fun m ↦ (P m).real {ω | ε ≤ |SigmaHat m ω j k - SigmaMat j k|}) l (𝓝 0))
    (x : EuclideanSpace ℝ (Fin p)) (zTilde : EuclideanSpace ℝ (Fin q)) :
    Tendsto (fun m ↦ (P m).real
      {ω | glmMean h x zTilde βStar ∈
        lagoMeanCI h (n m) α (βHat m ω) (SigmaHat m ω) x zTilde})
      l (𝓝 (1 - α)) := by
  simpa only [glmMean_mem_lagoMeanCI_iff hh] using
    tendsto_measureReal_mem_lagoLinearPredCI hα0 hα1 hSigma hn hAN hZ hSigmaHat_meas hSigmaHat
      x zTilde

end PointwiseCI

/-! ### 2. Optimal-Intervention Confidence Set, Erratum Counterexample, and Sharp Repair -/

section OptimalConfidenceSet

/-- Confidence set $CS(\boldsymbol{x}^{\mathrm{opt}}) = \{ \boldsymbol{x} \in [L, U] :
\theta \in CI_{\mu}(\boldsymbol{x}) \}$ for the optimal intervention package at target mean
outcome `θ` and center covariates `zTilde`. -/
def lagoOptConfidenceSet {p q : ℕ} (h : ℝ → ℝ) (L U : Fin p → ℝ) (n : ℕ) (α θ : ℝ)
    (βHat : EuclideanSpace ℝ (ParamIdx p q))
    (SigmaHat : Matrix (ParamIdx p q) (ParamIdx p q) ℝ)
    (zTilde : EuclideanSpace ℝ (Fin q)) : Set (EuclideanSpace ℝ (Fin p)) :=
  {x ∈ boxSet L U | θ ∈ lagoMeanCI h n α βHat SigmaHat x zTilde}

/-- Unfolding lemma for `lagoOptConfidenceSet`. -/
theorem lagoOptConfidenceSet_def {p q : ℕ} (h : ℝ → ℝ) (L U : Fin p → ℝ) (n : ℕ) (α θ : ℝ)
    (βHat : EuclideanSpace ℝ (ParamIdx p q))
    (SigmaHat : Matrix (ParamIdx p q) (ParamIdx p q) ℝ)
    (zTilde : EuclideanSpace ℝ (Fin q)) :
    lagoOptConfidenceSet h L U n α θ βHat SigmaHat zTilde =
      {x ∈ boxSet L U | θ ∈ lagoMeanCI h n α βHat SigmaHat x zTilde} := by rfl

/-- Membership characterization for `lagoOptConfidenceSet`. -/
@[simp, grind =]
theorem mem_lagoOptConfidenceSet_iff {p q : ℕ} {h : ℝ → ℝ} {L U : Fin p → ℝ}
    {n : ℕ} {α θ : ℝ} {βHat : EuclideanSpace ℝ (ParamIdx p q)}
    {SigmaHat : Matrix (ParamIdx p q) (ParamIdx p q) ℝ}
    {zTilde : EuclideanSpace ℝ (Fin q)} {x : EuclideanSpace ℝ (Fin p)} :
    x ∈ lagoOptConfidenceSet h L U n α θ βHat SigmaHat zTilde ↔
      x ∈ boxSet L U ∧ θ ∈ lagoMeanCI h n α βHat SigmaHat x zTilde := by rfl

/-- **Exact asymptotic `1 - α` coverage of `CS(x^{opt})` when the target constraint binds**:
if `xOpt ∈ boxSet L U` satisfies `glmMean h xOpt zTilde βStar = θ` and `h` is strictly increasing,
then `P_m(xOpt ∈ CS(x^{opt})) → 1 - α`. -/
theorem tendsto_measureReal_mem_lagoOptConfidenceSet_of_glmMean_eq
    {ι Ω' : Type*} {Ω : ι → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ι) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter ι} [l.IsCountablyGenerated] {p q : ℕ}
    {n : ι → ℕ} {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {h : ℝ → ℝ} (hh : StrictMono h) {L U : Fin p → ℝ}
    {zTilde : EuclideanSpace ℝ (Fin q)} {βStar : EuclideanSpace ℝ (ParamIdx p q)}
    {xOpt : EuclideanSpace ℝ (Fin p)}
    (hxOpt_box : xOpt ∈ boxSet L U)
    (hxOpt_bind : glmMean h xOpt zTilde βStar = θ)
    {SigmaMat : Matrix (ParamIdx p q) (ParamIdx p q) ℝ} (hSigma : SigmaMat.PosDef)
    {βHat : (m : ι) → Ω m → EuclideanSpace ℝ (ParamIdx p q)}
    {SigmaHat : (m : ι) → Ω m → Matrix (ParamIdx p q) (ParamIdx p q) ℝ}
    {Z : Ω' → EuclideanSpace ℝ (ParamIdx p q)}
    (hn : ∀ᶠ m in l, 0 < n m)
    (hAN : TendstoInDistribution
      (fun m ω ↦ Real.sqrt (n m) • (βHat m ω - βStar)) l Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 SigmaMat) P')
    (hSigmaHat_meas : ∀ m, AEMeasurable (SigmaHat m) (P m))
    (hSigmaHat : ∀ j k : ParamIdx p q, ∀ ε > 0,
      Tendsto (fun m ↦ (P m).real {ω | ε ≤ |SigmaHat m ω j k - SigmaMat j k|}) l (𝓝 0)) :
    Tendsto (fun m ↦ (P m).real
      {ω | xOpt ∈ lagoOptConfidenceSet h L U (n m) α θ (βHat m ω) (SigmaHat m ω) zTilde})
      l (𝓝 (1 - α)) := by
  have heq : ∀ m,
      {ω | xOpt ∈ lagoOptConfidenceSet h L U (n m) α θ (βHat m ω) (SigmaHat m ω) zTilde} =
      {ω | glmMean h xOpt zTilde βStar ∈
        lagoMeanCI h (n m) α (βHat m ω) (SigmaHat m ω) xOpt zTilde} := fun m ↦ by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_lagoOptConfidenceSet_iff, hxOpt_bind, hxOpt_box, true_and]
  simp_rw [heq]
  exact tendsto_measureReal_mem_lagoMeanCI hα0 hα1 hh hSigma hn hAN hZ hSigmaHat_meas
    hSigmaHat xOpt zTilde

/-- **Asymptotic `1 - α` coverage of `CS(x^{opt})` under positive linear costs**: when `L`
achieves mean outcome `≤ θ`, the constraint binds at every linear-cost optimal intervention `xOpt`,
so `CS(x^{opt})` covers `xOpt` with asymptotic probability `1 - α`. -/
theorem tendsto_measureReal_mem_lagoOptConfidenceSet_linearCost
    {ι Ω' : Type*} {Ω : ι → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ι) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter ι} [l.IsCountablyGenerated] {p q : ℕ}
    {n : ι → ℕ} {α θ c₀ : ℝ} {c : Fin p → ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {h : ℝ → ℝ} (hh_cont : Continuous h) (hh_mono : StrictMono h)
    (hc : ∀ r, 0 < c r) {L U : Fin p → ℝ}
    {zTilde : EuclideanSpace ℝ (Fin q)} {βStar : EuclideanSpace ℝ (ParamIdx p q)}
    {xOpt : EuclideanSpace ℝ (Fin p)}
    (hL : glmMean h (WithLp.toLp 2 L) zTilde βStar ≤ θ)
    (hxOpt : IsOptimalIntervention (linearCost c₀ c) h L U zTilde βStar θ xOpt)
    {SigmaMat : Matrix (ParamIdx p q) (ParamIdx p q) ℝ} (hSigma : SigmaMat.PosDef)
    {βHat : (m : ι) → Ω m → EuclideanSpace ℝ (ParamIdx p q)}
    {SigmaHat : (m : ι) → Ω m → Matrix (ParamIdx p q) (ParamIdx p q) ℝ}
    {Z : Ω' → EuclideanSpace ℝ (ParamIdx p q)}
    (hn : ∀ᶠ m in l, 0 < n m)
    (hAN : TendstoInDistribution
      (fun m ω ↦ Real.sqrt (n m) • (βHat m ω - βStar)) l Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 SigmaMat) P')
    (hSigmaHat_meas : ∀ m, AEMeasurable (SigmaHat m) (P m))
    (hSigmaHat : ∀ j k : ParamIdx p q, ∀ ε > 0,
      Tendsto (fun m ↦ (P m).real {ω | ε ≤ |SigmaHat m ω j k - SigmaMat j k|}) l (𝓝 0)) :
    Tendsto (fun m ↦ (P m).real
      {ω | xOpt ∈ lagoOptConfidenceSet h L U (n m) α θ (βHat m ω) (SigmaHat m ω) zTilde})
      l (𝓝 (1 - α)) :=
  tendsto_measureReal_mem_lagoOptConfidenceSet_of_glmMean_eq hα0 hα1 hh_mono hxOpt.1.1
    (glmMean_eq_of_isOptimalIntervention_linearCost hh_cont hc hL hxOpt)
    hSigma hn hAN hZ hSigmaHat_meas hSigmaHat

/-- **Asymptotic `1 - α` coverage of `CS(x^{opt})` under strictly increasing separable cubic
costs**: when `L` achieves mean outcome `≤ θ`, the constraint binds at every optimal solution
`xOpt` for `cubicCost2D`, giving exact asymptotic `1 - α` coverage. -/
theorem tendsto_measureReal_mem_lagoOptConfidenceSet_cubicCost2D
    {ι Ω' : Type*} {Ω : ι → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ι) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter ι} [l.IsCountablyGenerated] {q : ℕ}
    {n : ι → ℕ} {α θ c₀ a₁ a₂ a₃ b₁ b₂ b₃ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {h : ℝ → ℝ} (hh_cont : Continuous h) (hh_mono : StrictMono h)
    (ha₃ : 0 < a₃) (hadisc : a₂ ^ 2 < 3 * a₁ * a₃)
    (hb₃ : 0 < b₃) (hbdisc : b₂ ^ 2 < 3 * b₁ * b₃)
    {L U : Fin 2 → ℝ}
    {zTilde : EuclideanSpace ℝ (Fin q)} {βStar : EuclideanSpace ℝ (ParamIdx 2 q)}
    {xOpt : EuclideanSpace ℝ (Fin 2)}
    (hL : glmMean h (WithLp.toLp 2 L) zTilde βStar ≤ θ)
    (hxOpt : IsOptimalIntervention (cubicCost2D c₀ a₁ a₂ a₃ b₁ b₂ b₃) h L U zTilde βStar θ xOpt)
    {SigmaMat : Matrix (ParamIdx 2 q) (ParamIdx 2 q) ℝ} (hSigma : SigmaMat.PosDef)
    {βHat : (m : ι) → Ω m → EuclideanSpace ℝ (ParamIdx 2 q)}
    {SigmaHat : (m : ι) → Ω m → Matrix (ParamIdx 2 q) (ParamIdx 2 q) ℝ}
    {Z : Ω' → EuclideanSpace ℝ (ParamIdx 2 q)}
    (hn : ∀ᶠ m in l, 0 < n m)
    (hAN : TendstoInDistribution
      (fun m ω ↦ Real.sqrt (n m) • (βHat m ω - βStar)) l Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 SigmaMat) P')
    (hSigmaHat_meas : ∀ m, AEMeasurable (SigmaHat m) (P m))
    (hSigmaHat : ∀ j k : ParamIdx 2 q, ∀ ε > 0,
      Tendsto (fun m ↦ (P m).real {ω | ε ≤ |SigmaHat m ω j k - SigmaMat j k|}) l (𝓝 0)) :
    Tendsto (fun m ↦ (P m).real
      {ω | xOpt ∈ lagoOptConfidenceSet h L U (n m) α θ (βHat m ω) (SigmaHat m ω) zTilde})
      l (𝓝 (1 - α)) :=
  tendsto_measureReal_mem_lagoOptConfidenceSet_of_glmMean_eq hα0 hα1 hh_mono hxOpt.1.1
    (glmMean_eq_of_isOptimalIntervention_cubicCost2D hh_cont ha₃ hadisc hb₃ hbdisc hL hxOpt)
    hSigma hn hAN hZ hSigmaHat_meas hSigmaHat

/-- When the lower box corner `L` satisfies `θ < glmMean h (WithLp.toLp 2 L) zTilde βStar` and
`L ≤ U`, the lower corner `WithLp.toLp 2 L` is optimal for any positive linear cost `linearCost`.
-/
theorem isOptimalIntervention_lower_of_gt {p q : ℕ} {c₀ : ℝ} {c : Fin p → ℝ}
    {h : ℝ → ℝ} {L U : Fin p → ℝ} (hLU : ∀ r, L r ≤ U r) (hc : ∀ r, 0 < c r)
    {zTilde : EuclideanSpace ℝ (Fin q)} {βStar : EuclideanSpace ℝ (ParamIdx p q)} {θ : ℝ}
    (hL : θ < glmMean h (WithLp.toLp 2 L) zTilde βStar) :
    IsOptimalIntervention (linearCost c₀ c) h L U zTilde βStar θ (WithLp.toLp 2 L) := by
  refine ⟨⟨fun r ↦ ⟨le_rfl, hLU r⟩, hL.le⟩, fun x hx ↦ ?_⟩
  simp only [linearCost_apply]
  exact add_le_add_right (Finset.sum_le_sum fun r _ ↦
    mul_le_mul_of_nonneg_left (hx.1 r).1 (hc r).le) c₀

/-- **Section 6 Erratum 1 genuine-carrier counterexample** (`arXiv:2307.06552v1` Section
`\ref{confidence}`, lines 378–379): when `θ < glmMean h (WithLp.toLp 2 L) zTilde βStar` and
`L ≤ U`, the unique optimal intervention is the lower corner `xOpt = WithLp.toLp 2 L` with slack
outcome constraint, and its inclusion probability in `lagoOptConfidenceSet` converges to `0`
(strictly below `1 - α`). -/
theorem tendsto_measureReal_mem_lagoOptConfidenceSet_eq_zero_of_slack
    {ι : Type*} {Ω : ι → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ι) → Measure (Ω m)} [∀ m, IsFiniteMeasure (P m)]
    {l : Filter ι} {p q : ℕ} {n : ι → ℕ} {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {h : ℝ → ℝ} (hh_cont : Continuous h) {L U : Fin p → ℝ}
    {zTilde : EuclideanSpace ℝ (Fin q)} {βStar : EuclideanSpace ℝ (ParamIdx p q)}
    (hL_slack : θ < glmMean h (WithLp.toLp 2 L) zTilde βStar)
    {SigmaMat : Matrix (ParamIdx p q) (ParamIdx p q) ℝ}
    {βHat : (m : ι) → Ω m → EuclideanSpace ℝ (ParamIdx p q)}
    {SigmaHat : (m : ι) → Ω m → Matrix (ParamIdx p q) (ParamIdx p q) ℝ}
    (hn : Tendsto n l atTop)
    (hβHat : ∀ ε > 0, Tendsto (fun m ↦ (P m).real {ω | ε ≤ dist (βHat m ω) βStar}) l (𝓝 0))
    (hSigmaHat : ∀ j k : ParamIdx p q, ∀ ε > 0,
      Tendsto (fun m ↦ (P m).real {ω | ε ≤ |SigmaHat m ω j k - SigmaMat j k|}) l (𝓝 0)) :
    Tendsto (fun m ↦ (P m).real
      {ω | WithLp.toLp 2 L ∈
        lagoOptConfidenceSet h L U (n m) α θ (βHat m ω) (SigmaHat m ω) zTilde})
      l (𝓝 0) := by
  let xL : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 L
  let d := designVec xL zTilde
  let ηStar : ℝ := ⟪d, βStar⟫_ℝ
  let gap : ℝ := glmMean h xL zTilde βStar - θ
  have hgap : 0 < gap := sub_pos.mpr hL_slack
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hh_cont.continuousAt (x := ηStar)) gap hgap
  let q_crit : ℝ := stdNormalQuantile (1 - α / 2)
  have hq_pos : 0 < q_crit := stdNormalQuantile_one_sub_half_pos hα0 hα1
  let dNorm : ℝ := ‖d‖ + 1
  have hdNorm_pos : 0 < dNorm := by positivity
  let δβ : ℝ := (δ / 2) / dNorm
  let v : ℝ := ⟪d, Matrix.toEuclideanCLM (𝕜 := ℝ) SigmaMat d⟫_ℝ
  let M_rad : ℝ := |v| + 1
  have hM_rad_pos : 0 < M_rad := by positivity
  let N_bnd : ℝ := (2 * q_crit * Real.sqrt M_rad / δ) ^ 2 + 1
  have hev_n : ∀ᶠ m in l, 0 < n m ∧ N_bnd < (n m : ℝ) :=
    (hn.eventually (Ioi_mem_atTop 0)).and
      ((tendsto_natCast_atTop_atTop.comp hn).eventually (Ioi_mem_atTop N_bnd))
  have hQuadLim := tendsto_measureReal_abs_designVec_matrix_sub_ge hSigmaHat xL zTilde zero_lt_one
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using (hβHat δβ (by positivity)).add hQuadLim)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hev_n] with m ⟨hm_pos, hm_N⟩
  have hSub :
      {ω | xL ∈ lagoOptConfidenceSet h L U (n m) α θ (βHat m ω) (SigmaHat m ω) zTilde} ⊆
      {ω | δβ ≤ dist (βHat m ω) βStar} ∪
        {ω | 1 ≤ |⟪d, Matrix.toEuclideanCLM (𝕜 := ℝ) (SigmaHat m ω) d⟫_ℝ - v|} := by
    intro ω hω; by_contra hNot
    have hβ_lt : dist (βHat m ω) βStar < δβ := by
      by_contra! hge; exact hNot (Or.inl hge)
    have hQuad_lt : |⟪d, Matrix.toEuclideanCLM (𝕜 := ℝ) (SigmaHat m ω) d⟫_ℝ - v| < 1 := by
      by_contra! hge; exact hNot (Or.inr hge)
    obtain ⟨_, η, hη_mem, hη_eq⟩ := hω
    rw [mem_lagoLinearPredCI_iff] at hη_mem
    have hCenter : |⟪d, βHat m ω⟫_ℝ - ηStar| < δ / 2 := by
      rw [show ⟪d, βHat m ω⟫_ℝ - ηStar = ⟪d, βHat m ω - βStar⟫_ℝ from by
        dsimp [ηStar]; rw [← inner_sub_right]]
      calc |⟪d, βHat m ω - βStar⟫_ℝ|
          ≤ ‖d‖ * dist (βHat m ω) βStar := by rw [dist_eq_norm]; exact abs_real_inner_le_norm _ _
        _ < dNorm * δβ :=
            mul_lt_mul_of_nonneg_of_pos' (by dsimp [dNorm]; linarith) hβ_lt dist_nonneg hdNorm_pos
        _ = δ / 2 := by dsimp [δβ]; field_simp [hdNorm_pos.ne']
    have hQuad_le : ⟪d, Matrix.toEuclideanCLM (𝕜 := ℝ) (SigmaHat m ω) d⟫_ℝ ≤ M_rad := by
      have := (abs_lt.mp hQuad_lt).2; dsimp [M_rad]; linarith [le_abs_self v]
    have hVar_le : lagoMeanVarEst (n m) (SigmaHat m ω) xL zTilde ≤ M_rad / (n m : ℝ) := by
      rw [lagoMeanVarEst_def, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hQuad_le (Nat.cast_nonneg _)
    have hRad_lt : q_crit * Real.sqrt (lagoMeanVarEst (n m) (SigmaHat m ω) xL zTilde) < δ / 2 := by
      have hsq : Real.sqrt (lagoMeanVarEst (n m) (SigmaHat m ω) xL zTilde) ≤
          Real.sqrt M_rad / Real.sqrt (n m) :=
        (Real.sqrt_le_sqrt hVar_le).trans_eq (Real.sqrt_div hM_rad_pos.le (n m : ℝ))
      have hsqrt_gt : 2 * q_crit * Real.sqrt M_rad / δ < Real.sqrt (n m) := by
        have h1 : (2 * q_crit * Real.sqrt M_rad / δ) ^ 2 < (n m : ℝ) := by
          dsimp [N_bnd] at hm_N; linarith
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * q_crit * Real.sqrt M_rad / δ)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
      calc q_crit * Real.sqrt (lagoMeanVarEst (n m) (SigmaHat m ω) xL zTilde)
          ≤ q_crit * (Real.sqrt M_rad / Real.sqrt (n m)) := mul_le_mul_of_nonneg_left hsq hq_pos.le
        _ < q_crit * (Real.sqrt M_rad / (2 * q_crit * Real.sqrt M_rad / δ)) :=
            mul_lt_mul_of_pos_left (div_lt_div_of_pos_left (Real.sqrt_pos.mpr hM_rad_pos)
              (by positivity) hsqrt_gt) hq_pos
        _ = δ / 2 := by
            have hM_ne : Real.sqrt M_rad ≠ 0 := (Real.sqrt_pos.mpr hM_rad_pos).ne'
            field_simp [hq_pos.ne', hM_ne, hδ_pos.ne']
    have hη_dist : dist η ηStar < δ := by
      rw [Real.dist_eq]
      calc |η - ηStar| ≤ |η - ⟪d, βHat m ω⟫_ℝ| + |⟪d, βHat m ω⟫_ℝ - ηStar| := abs_sub_le _ _ _
        _ < δ / 2 + δ / 2 := add_lt_add_of_le_of_lt (hη_mem.trans_lt hRad_lt).le hCenter
        _ = δ := add_halves δ
    have hMeanDist : |h η - h ηStar| < gap := by simpa only [Real.dist_eq] using hδ hη_dist
    rw [hη_eq, show h ηStar = glmMean h xL zTilde βStar from rfl] at hMeanDist
    linarith [(abs_lt.mp hMeanDist).1]
  exact (measureReal_mono hSub (measure_ne_top _ _)).trans (measureReal_union_le _ _)

/-- **Sharp unconditional repair of the optimal-intervention confidence set**: replacing the
two-sided condition `θ ∈ CI_μ(x)` by the one-sided / upper-endpoint condition
`∃ μ ∈ CI_μ(x), θ ≤ μ` (i.e., the confidence interval intersects `[θ, ∞)`). -/
def lagoOptUpperConfidenceSet {p q : ℕ} (h : ℝ → ℝ) (L U : Fin p → ℝ) (n : ℕ) (α θ : ℝ)
    (βHat : EuclideanSpace ℝ (ParamIdx p q))
    (SigmaHat : Matrix (ParamIdx p q) (ParamIdx p q) ℝ)
    (zTilde : EuclideanSpace ℝ (Fin q)) : Set (EuclideanSpace ℝ (Fin p)) :=
  {x ∈ boxSet L U | ∃ μ ∈ lagoMeanCI h n α βHat SigmaHat x zTilde, θ ≤ μ}

/-- Unfolding lemma for `lagoOptUpperConfidenceSet`. -/
theorem lagoOptUpperConfidenceSet_def {p q : ℕ} (h : ℝ → ℝ) (L U : Fin p → ℝ) (n : ℕ) (α θ : ℝ)
    (βHat : EuclideanSpace ℝ (ParamIdx p q))
    (SigmaHat : Matrix (ParamIdx p q) (ParamIdx p q) ℝ)
    (zTilde : EuclideanSpace ℝ (Fin q)) :
    lagoOptUpperConfidenceSet h L U n α θ βHat SigmaHat zTilde =
      {x ∈ boxSet L U | ∃ μ ∈ lagoMeanCI h n α βHat SigmaHat x zTilde, θ ≤ μ} := by rfl

/-- Membership characterization for `lagoOptUpperConfidenceSet`. -/
@[simp, grind =]
theorem mem_lagoOptUpperConfidenceSet_iff {p q : ℕ} {h : ℝ → ℝ} {L U : Fin p → ℝ}
    {n : ℕ} {α θ : ℝ} {βHat : EuclideanSpace ℝ (ParamIdx p q)}
    {SigmaHat : Matrix (ParamIdx p q) (ParamIdx p q) ℝ}
    {zTilde : EuclideanSpace ℝ (Fin q)} {x : EuclideanSpace ℝ (Fin p)} :
    x ∈ lagoOptUpperConfidenceSet h L U n α θ βHat SigmaHat zTilde ↔
      x ∈ boxSet L U ∧ ∃ μ ∈ lagoMeanCI h n α βHat SigmaHat x zTilde, θ ≤ μ := by rfl

/-- `lagoOptConfidenceSet` is always contained in `lagoOptUpperConfidenceSet`. -/
theorem lagoOptConfidenceSet_subset_lagoOptUpperConfidenceSet {p q : ℕ} (h : ℝ → ℝ)
    (L U : Fin p → ℝ) (n : ℕ) (α θ : ℝ) (βHat : EuclideanSpace ℝ (ParamIdx p q))
    (SigmaHat : Matrix (ParamIdx p q) (ParamIdx p q) ℝ)
    (zTilde : EuclideanSpace ℝ (Fin q)) :
    lagoOptConfidenceSet h L U n α θ βHat SigmaHat zTilde ⊆
      lagoOptUpperConfidenceSet h L U n α θ βHat SigmaHat zTilde :=
  fun _ ⟨hx, hθ⟩ ↦ ⟨hx, θ, hθ, le_rfl⟩

/-- **Unconditional asymptotic `≥ 1 - α / 2` (hence `≥ 1 - α`) coverage of
`lagoOptUpperConfidenceSet`**: for **every** feasible intervention `xOpt ∈ feasibleSet h L U
zTilde βStar θ` (whether the mean constraint binds or is slack), the asymptotic inclusion
probability has `liminf ≥ 1 - α / 2` (and `≥ 1 - α`). -/
theorem le_liminf_measureReal_mem_lagoOptUpperConfidenceSet
    {ι Ω' : Type*} {Ω : ι → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ι) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {p q : ℕ}
    {n : ι → ℕ} {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {h : ℝ → ℝ} (hh : StrictMono h) {L U : Fin p → ℝ}
    {zTilde : EuclideanSpace ℝ (Fin q)} {βStar : EuclideanSpace ℝ (ParamIdx p q)}
    {xOpt : EuclideanSpace ℝ (Fin p)}
    (hxOpt_feas : xOpt ∈ feasibleSet h L U zTilde βStar θ)
    {SigmaMat : Matrix (ParamIdx p q) (ParamIdx p q) ℝ} (hSigma : SigmaMat.PosDef)
    {βHat : (m : ι) → Ω m → EuclideanSpace ℝ (ParamIdx p q)}
    {SigmaHat : (m : ι) → Ω m → Matrix (ParamIdx p q) (ParamIdx p q) ℝ}
    {Z : Ω' → EuclideanSpace ℝ (ParamIdx p q)}
    (hn : ∀ᶠ m in l, 0 < n m)
    (hAN : TendstoInDistribution
      (fun m ω ↦ Real.sqrt (n m) • (βHat m ω - βStar)) l Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 SigmaMat) P')
    (hSigmaHat_meas : ∀ m, AEMeasurable (SigmaHat m) (P m))
    (hSigmaHat : ∀ j k : ParamIdx p q, ∀ ε > 0,
      Tendsto (fun m ↦ (P m).real {ω | ε ≤ |SigmaHat m ω j k - SigmaMat j k|}) l (𝓝 0)) :
    1 - α / 2 ≤ Filter.liminf (fun m ↦ (P m).real
      {ω | xOpt ∈ lagoOptUpperConfidenceSet h L U (n m) α θ (βHat m ω) (SigmaHat m ω) zTilde})
      l := by
  let d := designVec xOpt zTilde
  let c : ℝ := Real.sqrt ⟪d, Matrix.toEuclideanCLM (𝕜 := ℝ) SigmaMat d⟫_ℝ
  let s (m : ι) (ω : Ω m) : ℝ :=
    Real.sqrt ⟪d, Matrix.toEuclideanCLM (𝕜 := ℝ) (SigmaHat m ω) d⟫_ℝ
  obtain ⟨hc_pos, hs_prob, hRatio⟩ := studentizedDesignPivot_tendsto hSigma hAN hZ
    hSigmaHat_meas hSigmaHat xOpt zTilde (-1) (Or.inr rfl)
  let T (m : ι) (ω : Ω m) : ℝ :=
    (-1 * ⟪Real.sqrt (n m) • (βHat m ω - βStar), d⟫_ℝ) / s m ω
  let q_crit : ℝ := stdNormalQuantile (1 - α / 2)
  have hq_pos : 0 < q_crit := stdNormalQuantile_one_sub_half_pos hα0 hα1
  have hUnif : Tendsto (fun m ↦ sSup (Set.range fun x : ℝ ↦
      |(P m).real {ω | T m ω ≤ x} - cdf (gaussianReal 0 1) x|)) l (𝓝 0) :=
    (tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub one_ne_zero
      hRatio.forall_aemeasurable HasLaw.id).mp hRatio
  have hOneSideLim : Tendsto (fun m ↦ (P m).real {ω | T m ω ≤ q_crit}) l (𝓝 (1 - α / 2)) := by
    rw [← cdf_gaussianReal_stdNormalQuantile (show 0 < 1 - α / 2 by linarith) (by linarith)]
    refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hUnif
    rw [Real.norm_eq_abs]
    have hbdd : BddAbove (Set.range fun y : ℝ ↦
        |(P m).real {ω | T m ω ≤ y} - cdf (gaussianReal 0 1) y|) := by
      convert bddAbove_range_abs_measureReal_le_sub (P m) (gaussianReal 0 1) (T m) id using 2
      ext y; simp only [cdf_eq_real, id_eq]; rfl
    exact le_csSup hbdd ⟨q_crit, rfl⟩
  let A (m : ι) : Set (Ω m) := {ω | T m ω ≤ q_crit}
  let B (m : ι) : Set (Ω m) :=
    {ω | xOpt ∈ lagoOptUpperConfidenceSet h L U (n m) α θ (βHat m ω) (SigmaHat m ω) zTilde}
  have hGoodLower : Tendsto (fun m ↦ (P m).real (A m) - (P m).real {ω | c / 2 ≤ |s m ω - c|})
      l (𝓝 (1 - α / 2)) := by
    simpa only [sub_zero] using hOneSideLim.sub (hs_prob (c / 2) (half_pos hc_pos))
  rw [← hGoodLower.liminf_eq]
  refine Filter.liminf_le_liminf_of_eventually_le_of_mem_Icc
    (Eventually.of_forall fun m ↦ measureReal_sub_mem_Icc (P m) (A m) {ω | c / 2 ≤ |s m ω - c|})
    (Eventually.of_forall fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩) ?_
  filter_upwards [hn] with m hm_pos
  have hsqrt_pos : 0 < Real.sqrt (n m) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm_pos)
  have hSub : A m ⊆ B m ∪ {ω | c / 2 ≤ |s m ω - c|} := by
    intro ω hω
    by_cases hs_bad : c / 2 ≤ |s m ω - c|
    · exact Or.inr hs_bad
    · refine Or.inl ?_
      have hs_pos : 0 < s m ω := by linarith [(abs_lt.mp (lt_of_not_ge hs_bad)).1]
      have hden := sqrt_inner_eq_sqrt_n_mul_var hm_pos (SigmaHat m ω) xOpt zTilde
      have hnum : -1 * ⟪Real.sqrt (n m) • (βHat m ω - βStar), d⟫_ℝ =
          Real.sqrt (n m) * (⟪d, βStar⟫_ℝ - ⟪d, βHat m ω⟫_ℝ) := by
        rw [real_inner_smul_left, real_inner_comm _ _, inner_sub_right]; ring
      have hsqrtVar_pos : 0 < Real.sqrt (lagoMeanVarEst (n m) (SigmaHat m ω) xOpt zTilde) :=
        (mul_pos_iff_of_pos_left hsqrt_pos).mp (hden ▸ hs_pos)
      have hStar_le : ⟪d, βStar⟫_ℝ ≤ ⟪d, βHat m ω⟫_ℝ +
          q_crit * Real.sqrt (lagoMeanVarEst (n m) (SigmaHat m ω) xOpt zTilde) := by
        have hdiv : T m ω = (⟪d, βStar⟫_ℝ - ⟪d, βHat m ω⟫_ℝ) /
            Real.sqrt (lagoMeanVarEst (n m) (SigmaHat m ω) xOpt zTilde) := by
          dsimp [T, s]; rw [hnum, hden, mul_div_mul_left _ _ hsqrt_pos.ne']
        have hT_le : T m ω ≤ q_crit := hω
        rw [hdiv, div_le_iff₀ hsqrtVar_pos] at hT_le
        linarith
      refine ⟨hxOpt_feas.1, ?_⟩
      let r : ℝ := q_crit * Real.sqrt (lagoMeanVarEst (n m) (SigmaHat m ω) xOpt zTilde)
      have hr_nn : 0 ≤ r := mul_nonneg hq_pos.le hsqrtVar_pos.le
      by_cases hLeft : ⟪d, βHat m ω⟫_ℝ - r ≤ ⟪d, βStar⟫_ℝ
      · refine ⟨glmMean h xOpt zTilde βStar, ?_, hxOpt_feas.2⟩
        rw [glmMean_mem_lagoMeanCI_iff hh, mem_lagoLinearPredCI_iff, abs_sub_le_iff]
        exact ⟨by linarith, by linarith⟩
      · refine ⟨h (⟪d, βHat m ω⟫_ℝ + r), ?_, ?_⟩
        · refine ⟨⟪d, βHat m ω⟫_ℝ + r, ?_, rfl⟩
          rw [mem_lagoLinearPredCI_iff]
          show |(⟪d, βHat m ω⟫_ℝ + r) - ⟪designVec xOpt zTilde, βHat m ω⟫_ℝ| ≤
            stdNormalQuantile (1 - α / 2) *
              Real.sqrt (lagoMeanVarEst (n m) (SigmaHat m ω) xOpt zTilde)
          simpa only [d, q_crit, add_sub_cancel_left, abs_of_nonneg hr_nn] using le_rfl
        · exact hxOpt_feas.2.trans (hh.monotone ((lt_of_not_ge hLeft).le.trans (by linarith)))
  have h1 := (measureReal_mono hSub (measure_ne_top _ _)).trans
    (measureReal_union_le (μ := P m) _ _)
  change (P m).real (A m) - (P m).real {ω | c / 2 ≤ |s m ω - c|} ≤ (P m).real (B m)
  linarith

end OptimalConfidenceSet

end Papers.arxiv_2307_06552
end

