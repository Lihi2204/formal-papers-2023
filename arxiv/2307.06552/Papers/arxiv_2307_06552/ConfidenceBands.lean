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

public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2307_06552.ConfidenceRegions
public import TauCeti.Probability.Distributions.ChiSquared.Quantile

import PaperLib.Order.Filter.LiminfLimsup
import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Statistics.Asymptotic.SalicruTest
import PaperLib.Statistics.Asymptotic.WaldWilks.Perturbation
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Simultaneous Scheffé Confidence Bands and Pointwise-Band Counterexample

This module formalizes the simultaneous confidence bands in Section 6 (eq. (8)) of Bing,
Spiegelman, Nevo, and Lok (`arXiv:2307.06552v1`), building on the pointwise confidence intervals
and variance estimators in `Papers.arxiv_2307_06552.ConfidenceRegions`, together with a
genuine-carrier counterexample for the mean-outcome confidence band formula on line 386:

1. **Scheffé Linear-Predictor & Mean-Outcome Bands (`CB_{g(μ)}`, `CB_μ`)**: definitions
   `lagoLinearPredBand`, `lagoMeanBand`, membership characterizations, and Cauchy–Schwarz ellipsoid
   duality (`abs_inner_le_sqrt_mul_mahalanobisForm`).
2. **Simultaneous Asymptotic Coverage**: uniform asymptotic coverage at least `1 - α` across all
   `(x, z̃)` simultaneously (`le_liminf_measureReal_forall_mem_lagoMeanBand`) and over any
   intervention box `boxSet L U` (`le_liminf_measureReal_forall_boxSet_mem_lagoMeanBand`).
3. **Counterexample (`g⁻¹(CI_{g(μ)})` under-coverage)**: genuine-carrier proof that using
   the pointwise univariate interval `lagoMeanCI` in place of the Scheffé band `lagoMeanBand`
   strictly under-covers below `1 - α` simultaneously on any nondegenerate intervention box
   (`simultaneous_coverage_lagoMeanCI_lt_one_sub_alpha`).

## Main declarations

* `Papers.arxiv_2307_06552.lagoLinearPredBand`,
  `Papers.arxiv_2307_06552.lagoMeanBand`,
  `Papers.arxiv_2307_06552.abs_inner_le_sqrt_mul_mahalanobisForm`,
  `Papers.arxiv_2307_06552.le_liminf_measureReal_forall_mem_lagoMeanBand`,
  `Papers.arxiv_2307_06552.le_liminf_measureReal_forall_boxSet_mem_lagoMeanBand`,
  `Papers.arxiv_2307_06552.simultaneous_coverage_lagoMeanCI_lt_one_sub_alpha`.

## Source correspondence

From `main.tex` (`arXiv:2307.06552v1`):

* Section 6, eq. (8), lines 381–387:
  `lagoLinearPredBand`, `lagoMeanBand`, `abs_inner_le_sqrt_mul_mahalanobisForm`,
  `le_liminf_measureReal_forall_mem_lagoMeanBand`,
  `le_liminf_measureReal_forall_boxSet_mem_lagoMeanBand`,
  `simultaneous_coverage_lagoMeanCI_lt_one_sub_alpha`.

## Formalization notes

* **`arXiv:2307.06552v1` Section 6, line 386 (`CB_{\mu}`)**:
  Line 386 writes `CB_\mu = g^{-1}(CI_{g(\mu)})` using the pointwise univariate critical
  interval $CI_{g(\mu)}$ instead of the Scheffé simultaneous band $CB_{g(\mu)}$ from
  eq. (8). Replacing $CB_{g(\mu)}$ by $CI_{g(\mu)}$ strictly under-covers below
  $1 - \alpha$ simultaneously on any nondegenerate intervention box (`1 ≤ p`, `∀ r, L r < U r`),
  as proved in `simultaneous_coverage_lagoMeanCI_lt_one_sub_alpha`. Using $g^{-1}(CB_{g(\mu)})$
  (`lagoMeanBand`) restores simultaneous asymptotic coverage at least $1 - \alpha$
  (`le_liminf_measureReal_forall_mem_lagoMeanBand`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal RealInnerProductSpace
open scoped Topology

namespace Papers.arxiv_2307_06552

section SimultaneousBands

/-- Simultaneous Scheffé confidence band $CB_{g(\mu)}$ (eq. (8)) for the linear
predictor $(1, x^T, \tilde{z}^T) \beta^*$ using the $\chi^2_{p+q+1}$ quantile
`(chiSquaredMeasure (p + q + 1)).quantile (1 - α)`. -/
def lagoLinearPredBand {p q : ℕ} (n : ℕ) (α : ℝ)
    (βHat : EuclideanSpace ℝ (ParamIdx p q))
    (SigmaHat : Matrix (ParamIdx p q) (ParamIdx p q) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (zTilde : EuclideanSpace ℝ (Fin q)) : Set ℝ :=
  Set.Icc
    (⟪designVec x zTilde, βHat⟫_ℝ -
      Real.sqrt ((chiSquaredMeasure ((p + q + 1 : ℕ) : ℝ)).quantile (1 - α) *
        lagoMeanVarEst n SigmaHat x zTilde))
    (⟪designVec x zTilde, βHat⟫_ℝ +
      Real.sqrt ((chiSquaredMeasure ((p + q + 1 : ℕ) : ℝ)).quantile (1 - α) *
        lagoMeanVarEst n SigmaHat x zTilde))

/-- Unfolding lemma for `lagoLinearPredBand`. -/
theorem lagoLinearPredBand_def {p q : ℕ} (n : ℕ) (α : ℝ)
    (βHat : EuclideanSpace ℝ (ParamIdx p q))
    (SigmaHat : Matrix (ParamIdx p q) (ParamIdx p q) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (zTilde : EuclideanSpace ℝ (Fin q)) :
    lagoLinearPredBand n α βHat SigmaHat x zTilde =
      Set.Icc
        (⟪designVec x zTilde, βHat⟫_ℝ -
          Real.sqrt ((chiSquaredMeasure ((p + q + 1 : ℕ) : ℝ)).quantile (1 - α) *
            lagoMeanVarEst n SigmaHat x zTilde))
        (⟪designVec x zTilde, βHat⟫_ℝ +
          Real.sqrt ((chiSquaredMeasure ((p + q + 1 : ℕ) : ℝ)).quantile (1 - α) *
            lagoMeanVarEst n SigmaHat x zTilde)) := by rfl

/-- Membership characterization for `lagoLinearPredBand`. -/
@[simp, grind =]
theorem mem_lagoLinearPredBand_iff {p q : ℕ} {n : ℕ} {α : ℝ}
    {βHat : EuclideanSpace ℝ (ParamIdx p q)}
    {SigmaHat : Matrix (ParamIdx p q) (ParamIdx p q) ℝ}
    {x : EuclideanSpace ℝ (Fin p)} {zTilde : EuclideanSpace ℝ (Fin q)} {η : ℝ} :
    η ∈ lagoLinearPredBand n α βHat SigmaHat x zTilde ↔
      |η - ⟪designVec x zTilde, βHat⟫_ℝ| ≤
        Real.sqrt ((chiSquaredMeasure ((p + q + 1 : ℕ) : ℝ)).quantile (1 - α) *
          lagoMeanVarEst n SigmaHat x zTilde) := by
  rw [lagoLinearPredBand_def, Set.mem_Icc, abs_sub_le_iff]
  constructor <;> intro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Simultaneous Scheffé confidence band $CB_{\mu} = h(CB_{g(\mu)})$ for the mean outcome,
using the Scheffé interval `lagoLinearPredBand` rather than the pointwise interval
`lagoLinearPredCI`. -/
def lagoMeanBand {p q : ℕ} (h : ℝ → ℝ) (n : ℕ) (α : ℝ)
    (βHat : EuclideanSpace ℝ (ParamIdx p q))
    (SigmaHat : Matrix (ParamIdx p q) (ParamIdx p q) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (zTilde : EuclideanSpace ℝ (Fin q)) : Set ℝ :=
  h '' lagoLinearPredBand n α βHat SigmaHat x zTilde

/-- Unfolding lemma for `lagoMeanBand`. -/
theorem lagoMeanBand_def {p q : ℕ} (h : ℝ → ℝ) (n : ℕ) (α : ℝ)
    (βHat : EuclideanSpace ℝ (ParamIdx p q))
    (SigmaHat : Matrix (ParamIdx p q) (ParamIdx p q) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (zTilde : EuclideanSpace ℝ (Fin q)) :
    lagoMeanBand h n α βHat SigmaHat x zTilde =
      h '' lagoLinearPredBand n α βHat SigmaHat x zTilde := by rfl

/-- Specialization of `lagoMeanBand` membership at `glmMean h x zTilde βStar` when `h` is
strictly monotone. -/
@[simp]
theorem glmMean_mem_lagoMeanBand_iff {p q : ℕ} {h : ℝ → ℝ} (hh : StrictMono h)
    {n : ℕ} {α : ℝ} {βHat βStar : EuclideanSpace ℝ (ParamIdx p q)}
    {SigmaHat : Matrix (ParamIdx p q) (ParamIdx p q) ℝ}
    {x : EuclideanSpace ℝ (Fin p)} {zTilde : EuclideanSpace ℝ (Fin q)} :
    glmMean h x zTilde βStar ∈ lagoMeanBand h n α βHat SigmaHat x zTilde ↔
      ⟪designVec x zTilde, βStar⟫_ℝ ∈ lagoLinearPredBand n α βHat SigmaHat x zTilde := by
  rw [lagoMeanBand_def, glmMean_def]
  exact ⟨fun ⟨η, hη, heq⟩ ↦ hh.injective heq ▸ hη, fun hη ↦ ⟨_, hη, rfl⟩⟩

/-- **Scheffé Cauchy–Schwarz ellipsoid duality lemma**: for any positive-definite real matrix
`S : Matrix ι ι ℝ` and any `v, δ : EuclideanSpace ℝ ι`,
`|⟪v, δ⟫_ℝ| ≤ √(⟪v, S.toEuclideanLin v⟫_ℝ * mahalanobisForm S δ)`. -/
theorem abs_inner_le_sqrt_mul_mahalanobisForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (v δ : EuclideanSpace ℝ ι) :
    |⟪v, δ⟫_ℝ| ≤ Real.sqrt (⟪v, S.toEuclideanLin v⟫_ℝ * mahalanobisForm S δ) := by
  let A : Matrix ι ι ℝ := CFC.sqrt S
  have hA_sq : A * A = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hA_herm : A.IsHermitian := hS.posDef_cfc_sqrt.isHermitian
  have hA_det : A.det ≠ 0 := hS.posDef_cfc_sqrt.det_pos.ne'
  have hid : A.toEuclideanLin (A⁻¹.toEuclideanLin δ) = δ := by
    rw [← Matrix.toEuclideanCLM_apply, ← Matrix.toEuclideanCLM_apply]
    exact Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hA_det δ
  have hinner : ⟪v, δ⟫_ℝ = ⟪A.toEuclideanLin v, A⁻¹.toEuclideanLin δ⟫_ℝ := by
    conv_lhs => rw [← hid]
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      hA_herm.eq]
  have hnorm_v : ‖A.toEuclideanLin v‖ ^ 2 = ⟪v, S.toEuclideanLin v⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hA_herm.eq]
    have hmul : A.toEuclideanLin (A.toEuclideanLin v) = S.toEuclideanLin v := by
      rw [← Matrix.toEuclideanCLM_apply, ← Matrix.toEuclideanCLM_apply,
        ← Matrix.toEuclideanCLM_apply, ← mul_apply_eq_comp, ← hA_sq]
      exact (ContinuousLinearMap.ext_iff.mp
        (map_mul (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)) A A) v).symm
    rw [hmul]
  have hnorm_δ : ‖A⁻¹.toEuclideanLin δ‖ ^ 2 = mahalanobisForm S δ :=
    (mahalanobisForm_eq_norm_sq_inv_cfcSqrt hS δ).symm
  calc |⟪v, δ⟫_ℝ|
      ≤ ‖A.toEuclideanLin v‖ * ‖A⁻¹.toEuclideanLin δ‖ := hinner ▸ abs_real_inner_le_norm _ _
    _ = Real.sqrt (‖A.toEuclideanLin v‖ ^ 2 * ‖A⁻¹.toEuclideanLin δ‖ ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
          Real.sqrt_sq (norm_nonneg _)]
    _ = Real.sqrt (⟪v, S.toEuclideanLin v⟫_ℝ * mahalanobisForm S δ) := by rw [hnorm_v, hnorm_δ]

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

private lemma measureReal_sub_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A B : Set Ω) :
    P.real A - P.real B ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨by linarith [measureReal_nonneg (μ := P) (s := A), measureReal_le_one (μ := P) (s := B)],
   by linarith [measureReal_le_one (μ := P) (s := A), measureReal_nonneg (μ := P) (s := B)]⟩

private lemma aemeasurable_mahalanobisForm {Ω I₀ : Type*} [MeasurableSpace Ω]
    [Fintype I₀] [DecidableEq I₀] {P : Measure Ω}
    {S : Ω → Matrix I₀ I₀ ℝ} {x : Ω → EuclideanSpace ℝ I₀}
    (hS : AEMeasurable S P) (hx : AEMeasurable x P) :
    AEMeasurable (fun ω ↦ mahalanobisForm (S ω) (x ω)) P := by
  have hinv : AEMeasurable (fun ω ↦ (S ω)⁻¹) P := measurable_inv.comp_aemeasurable hS
  have heq : (fun ω ↦ mahalanobisForm (S ω) (x ω)) =
      fun ω ↦ ∑ j : I₀, ∑ k : I₀, x ω j * ((S ω)⁻¹ j k * x ω k) := by
    ext ω
    simp only [mahalanobisForm_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [heq]
  refine Finset.aemeasurable_fun_sum _ fun j _ ↦ Finset.aemeasurable_fun_sum _ fun k _ ↦ ?_
  have hxj : AEMeasurable (fun ω ↦ x ω j) P :=
    (PiLp.continuous_apply 2 (fun _ : I₀ ↦ ℝ) j).measurable.comp_aemeasurable hx
  have hxk : AEMeasurable (fun ω ↦ x ω k) P :=
    (PiLp.continuous_apply 2 (fun _ : I₀ ↦ ℝ) k).measurable.comp_aemeasurable hx
  have hSjk : AEMeasurable (fun ω ↦ (S ω)⁻¹ j k) P :=
    (Matrix.measurable_apply (i := j) (j := k)).comp_aemeasurable hinv
  exact hxj.mul (hSjk.mul hxk)

private lemma tendsto_measureReal_not_posDef_zero {ι I₀ : Type*} [Finite I₀]
    {Ω : ι → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ι) → Measure (Ω m)} [∀ m, IsFiniteMeasure (P m)] {l : Filter ι}
    {SigmaMat : Matrix I₀ I₀ ℝ} (hSigma : SigmaMat.PosDef)
    {SigmaHat : (m : ι) → Ω m → Matrix I₀ I₀ ℝ}
    (hSigmaHat_herm : ∀ᶠ m in l, ∀ ω, (SigmaHat m ω).IsHermitian)
    (hSigmaHat : ∀ j k : I₀, ∀ ε > 0,
      Tendsto (fun m ↦ (P m).real {ω | ε ≤ |SigmaHat m ω j k - SigmaMat j k|}) l (𝓝 0)) :
    Tendsto (fun m ↦ (P m).real {ω | ¬ (SigmaHat m ω).PosDef}) l (𝓝 0) := by
  let _ : Fintype I₀ := Fintype.ofFinite I₀
  classical
  have hopen := TauCeti.isOpen_setOfPred_re_dotProduct_pos (ι := I₀) (𝕜 := ℝ)
  have hmem : SigmaMat ∈ {M : Matrix I₀ I₀ ℝ |
      ∀ v : I₀ → ℝ, v ≠ 0 → 0 < RCLike.re (star v ⬝ᵥ M *ᵥ v)} :=
    fun v hv ↦ hSigma.re_dotProduct_pos hv
  open scoped Matrix.Norms.Elementwise in
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hopen SigmaMat hmem
  open scoped Matrix.Norms.Elementwise in
  have hNormLim :
      Tendsto (fun m ↦ (P m).real {ω | δ / 2 ≤ ‖SigmaHat m ω - SigmaMat‖}) l (𝓝 0) :=
    (tendsto_measureReal_matrix_norm_sub_ge_iff_entrywise.mpr hSigmaHat) (δ / 2) (half_pos hδ_pos)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hNormLim
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hSigmaHat_herm] with m hm_herm
  refine measureReal_mono (fun ω hnot ↦ ?_) (measure_ne_top _ _)
  by_contra hlt
  simp only [Set.mem_ofPred_eq, not_le] at hlt
  open scoped Matrix.Norms.Elementwise in
  have hdist : dist (SigmaHat m ω) SigmaMat < δ := by
    rw [dist_eq_norm]; exact hlt.trans (half_lt_self hδ_pos)
  exact hnot (Matrix.PosDef.of_dotProduct_mulVec_pos (hm_herm ω) fun v hv ↦ by
    simpa only [RCLike.re_to_real] using hδ_ball hdist v hv)

private lemma mem_lagoLinearPredBand_of_mahalanobisForm_le {p q n : ℕ} {α c_chi : ℝ}
    (hn : 0 < n) {βStar βHat : EuclideanSpace ℝ (ParamIdx p q)}
    {SigmaHat : Matrix (ParamIdx p q) (ParamIdx p q) ℝ} (hpd : SigmaHat.PosDef)
    (hc_chi : mahalanobisForm SigmaHat (Real.sqrt n • (βHat - βStar)) ≤ c_chi)
    (hchi_eq : c_chi = (chiSquaredMeasure ((p + q + 1 : ℕ) : ℝ)).quantile (1 - α))
    (x : EuclideanSpace ℝ (Fin p)) (zTilde : EuclideanSpace ℝ (Fin q)) :
    ⟪designVec x zTilde, βStar⟫_ℝ ∈ lagoLinearPredBand n α βHat SigmaHat x zTilde := by
  rw [mem_lagoLinearPredBand_iff, ← hchi_eq]
  let d := designVec x zTilde
  have hcs := abs_inner_le_sqrt_mul_mahalanobisForm hpd d (Real.sqrt n • (βHat - βStar))
  have hquad_nn : 0 ≤ ⟪d, SigmaHat.toEuclideanLin d⟫_ℝ :=
    (pos_inner_designVec_of_posDef hpd x zTilde).le
  have hbound : |⟪d, Real.sqrt n • (βHat - βStar)⟫_ℝ| ≤
      Real.sqrt (c_chi * ⟪d, Matrix.toEuclideanCLM (𝕜 := ℝ) SigmaHat d⟫_ℝ) := by
    calc |⟪d, Real.sqrt n • (βHat - βStar)⟫_ℝ|
        ≤ Real.sqrt (⟪d, SigmaHat.toEuclideanLin d⟫_ℝ *
            mahalanobisForm SigmaHat (Real.sqrt n • (βHat - βStar))) := hcs
      _ ≤ Real.sqrt (⟪d, SigmaHat.toEuclideanLin d⟫_ℝ * c_chi) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hc_chi hquad_nn)
      _ = Real.sqrt (c_chi * ⟪d, Matrix.toEuclideanCLM (𝕜 := ℝ) SigmaHat d⟫_ℝ) := by
          rw [mul_comm, Matrix.toEuclideanCLM_apply]
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hlhs : |⟪d, Real.sqrt n • (βHat - βStar)⟫_ℝ| =
      Real.sqrt n * |⟪d, βStar⟫_ℝ - ⟪d, βHat⟫_ℝ| := by
    rw [real_inner_smul_right, abs_mul, abs_of_pos hsqrt_pos,
      ← abs_neg (⟪d, βHat - βStar⟫_ℝ), inner_sub_right, neg_sub]
  have hrhs : Real.sqrt (c_chi * ⟪d, Matrix.toEuclideanCLM (𝕜 := ℝ) SigmaHat d⟫_ℝ) =
      Real.sqrt n * Real.sqrt (c_chi * lagoMeanVarEst n SigmaHat x zTilde) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _), mul_left_comm, mul_lagoMeanVarEst hn]
  rw [hlhs, hrhs] at hbound
  exact le_of_mul_le_mul_left hbound hsqrt_pos

/-- **Simultaneous asymptotic `≥ 1 - α` coverage of the Scheffé confidence band `lagoMeanBand`**
across all intervention packages `x` and all center covariates `zTilde` simultaneously. -/
theorem le_liminf_measureReal_forall_mem_lagoMeanBand
    {ι Ω' : Type*} {Ω : ι → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ι) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {p q : ℕ}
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
    (hSigmaHat_herm : ∀ᶠ m in l, ∀ ω, (SigmaHat m ω).IsHermitian)
    (hSigmaHat : ∀ j k : ParamIdx p q, ∀ ε > 0,
      Tendsto (fun m ↦ (P m).real {ω | ε ≤ |SigmaHat m ω j k - SigmaMat j k|}) l (𝓝 0)) :
    1 - α ≤ Filter.liminf (fun m ↦ (P m).real
      {ω | ∀ (x : EuclideanSpace ℝ (Fin p)) (zTilde : EuclideanSpace ℝ (Fin q)),
        glmMean h x zTilde βStar ∈
          lagoMeanBand h (n m) α (βHat m ω) (SigmaHat m ω) x zTilde}) l := by
  let k_df : ℝ := ((p + q + 1 : ℕ) : ℝ)
  have hcard : Fintype.card (ParamIdx p q) = p + q + 1 := by
    change Fintype.card (Unit ⊕ Fin p ⊕ Fin q) = p + q + 1
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
    omega
  have hk_pos : 0 < k_df := by positivity
  let c_chi : ℝ := (chiSquaredMeasure k_df).quantile (1 - α)
  let W (ω' : Ω') : ℝ := mahalanobisForm SigmaMat (Z ω')
  have hW : HasLaw W (chiSquaredMeasure k_df) P' := by
    simpa only [hcard] using hasLaw_mahalanobisForm_multivariateGaussian_zero hSigma hZ
  have hOracleDist : TendstoInDistribution
      (fun m ω ↦ mahalanobisForm SigmaMat (Real.sqrt (n m) • (βHat m ω - βStar))) l W P P' := by
    have hcont : Continuous (mahalanobisForm SigmaMat) := by
      have heq : mahalanobisForm SigmaMat =
          fun x ↦ ‖(CFC.sqrt SigmaMat)⁻¹.toEuclideanLin x‖ ^ 2 :=
        funext (mahalanobisForm_eq_norm_sq_inv_cfcSqrt hSigma)
      rw [heq]; fun_prop
    exact hAN.continuous_comp hcont
  have hInvProb : ∀ j k : ParamIdx p q, ∀ ε > 0,
      Tendsto (fun m ↦ (P m).real {ω | ε ≤ |(SigmaHat m ω)⁻¹ j k - SigmaMat⁻¹ j k|}) l (𝓝 0) :=
    fun j k _ hε ↦ tendsto_measureReal_abs_sub_ge_of_continuousAt
      (continuousAt_matrix_inv SigmaMat (by
        rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hSigma.det_pos.ne'))
      hSigmaHat j k hε
  have hDiffChi : ∀ ε > 0, Tendsto (fun m ↦ (P m).real {ω | ε ≤
      |mahalanobisForm (SigmaHat m ω) (Real.sqrt (n m) • (βHat m ω - βStar)) -
        mahalanobisForm SigmaMat (Real.sqrt (n m) • (βHat m ω - βStar))|}) l (𝓝 0) :=
    fun _ hε ↦ tendsto_measureReal_abs_inner_matrix_diff_ge hAN hInvProb hε
  have hEstMeas : ∀ m, AEMeasurable
      (fun ω ↦ mahalanobisForm (SigmaHat m ω) (Real.sqrt (n m) • (βHat m ω - βStar))) (P m) :=
    fun m ↦ aemeasurable_mahalanobisForm (hSigmaHat_meas m) (hAN.forall_aemeasurable m)
  have hEstDist : TendstoInDistribution
      (fun m ω ↦ mahalanobisForm (SigmaHat m ω) (Real.sqrt (n m) • (βHat m ω - βStar))) l W P P' :=
    tendstoInDistribution_of_tendsto_measure_dist_ge hOracleDist hEstMeas fun ε hε ↦ by
      simpa only [Real.dist_eq] using hDiffChi ε hε
  have hEstChi := tendsto_measureReal_le_chiSquaredQuantile hk_pos hα0 hα1 hEstDist hW
  have hPosDefProb : Tendsto (fun m ↦ (P m).real {ω | ¬ (SigmaHat m ω).PosDef}) l (𝓝 0) :=
    tendsto_measureReal_not_posDef_zero hSigma hSigmaHat_herm hSigmaHat
  have hLowerLim : Tendsto (fun m ↦
      (P m).real {ω | mahalanobisForm (SigmaHat m ω)
          (Real.sqrt (n m) • (βHat m ω - βStar)) ≤ c_chi} -
        (P m).real {ω | ¬ (SigmaHat m ω).PosDef}) l (𝓝 (1 - α)) := by
    simpa only [sub_zero] using hEstChi.sub hPosDefProb
  rw [← hLowerLim.liminf_eq]
  refine Filter.liminf_le_liminf_of_eventually_le_of_mem_Icc
    (Eventually.of_forall fun m ↦ measureReal_sub_mem_Icc (P m) _ _)
    (Eventually.of_forall fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩) ?_
  filter_upwards [hn] with m hm_pos
  have hSub : {ω | mahalanobisForm (SigmaHat m ω)
      (Real.sqrt (n m) • (βHat m ω - βStar)) ≤ c_chi} ⊆
      {ω | ∀ (x : EuclideanSpace ℝ (Fin p)) (zTilde : EuclideanSpace ℝ (Fin q)),
        glmMean h x zTilde βStar ∈
          lagoMeanBand h (n m) α (βHat m ω) (SigmaHat m ω) x zTilde} ∪
      {ω | ¬ (SigmaHat m ω).PosDef} := by
    intro ω hω_chi
    by_cases hpd : (SigmaHat m ω).PosDef
    · refine Or.inl fun x zTilde ↦ ?_
      rw [glmMean_mem_lagoMeanBand_iff hh]
      exact mem_lagoLinearPredBand_of_mahalanobisForm_le hm_pos hpd hω_chi rfl x zTilde
    · exact Or.inr hpd
  have h1 := (measureReal_mono hSub (measure_ne_top _ _)).trans
    (measureReal_union_le (μ := P m) _ _)
  linarith

/-- Box-restricted simultaneous asymptotic `≥ 1 - α` coverage of `lagoMeanBand`: restricting `x`
to `boxSet L U` preserves asymptotic simultaneous coverage at least `1 - α`. -/
theorem le_liminf_measureReal_forall_boxSet_mem_lagoMeanBand
    {ι Ω' : Type*} {Ω : ι → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ι) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {p q : ℕ}
    {n : ι → ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {h : ℝ → ℝ} (hh : StrictMono h) (L U : Fin p → ℝ)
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
    (hSigmaHat_herm : ∀ᶠ m in l, ∀ ω, (SigmaHat m ω).IsHermitian)
    (hSigmaHat : ∀ j k : ParamIdx p q, ∀ ε > 0,
      Tendsto (fun m ↦ (P m).real {ω | ε ≤ |SigmaHat m ω j k - SigmaMat j k|}) l (𝓝 0)) :
    1 - α ≤ Filter.liminf (fun m ↦ (P m).real
      {ω | ∀ x ∈ boxSet L U, ∀ (zTilde : EuclideanSpace ℝ (Fin q)),
        glmMean h x zTilde βStar ∈
          lagoMeanBand h (n m) α (βHat m ω) (SigmaHat m ω) x zTilde}) l := by
  refine (le_liminf_measureReal_forall_mem_lagoMeanBand hα0 hα1 hh hSigma hn hAN hZ hSigmaHat_meas
    hSigmaHat_herm hSigmaHat).trans ?_
  refine Filter.liminf_le_liminf_of_eventually_le_of_mem_Icc
    (Eventually.of_forall fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
    (Eventually.of_forall fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩) ?_
  exact Eventually.of_forall fun m ↦ measureReal_mono (fun ω hω x _ zTilde ↦ hω x zTilde)
    (measure_ne_top _ _)

/-- **Section 6 genuine-carrier counterexample** (`arXiv:2307.06552v1` Section 6,
line 386): on any nondegenerate intervention box (`1 ≤ p`, `∀ r, L r < U r`)
with fixed covariates `zTilde`, strictly increasing `h`, `0 < α < 1`, `0 < n`, positive-definite
`SigmaMat`, and Gaussian estimator `√n • (βHat - βStar) ~ multivariateGaussian 0 SigmaMat`, the
pointwise-critical-value formula `g⁻¹(CI_{g(μ)})` (`lagoMeanCI`) strictly under-covers below
`1 - α` simultaneously over `boxSet L U`. -/
theorem simultaneous_coverage_lagoMeanCI_lt_one_sub_alpha
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p q : ℕ} (hp : 1 ≤ p) {n : ℕ} (hn : 0 < n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {h : ℝ → ℝ} (hh : StrictMono h) {L U : Fin p → ℝ} (hLU : ∀ r, L r < U r)
    (zTilde : EuclideanSpace ℝ (Fin q))
    {βStar : EuclideanSpace ℝ (ParamIdx p q)}
    {SigmaMat : Matrix (ParamIdx p q) (ParamIdx p q) ℝ} (hSigma : SigmaMat.PosDef)
    {βHat : Ω → EuclideanSpace ℝ (ParamIdx p q)}
    (hLaw : HasLaw (fun ω ↦ Real.sqrt n • (βHat ω - βStar))
      (multivariateGaussian 0 SigmaMat) P) :
    P.real {ω | ∀ x ∈ boxSet L U,
      glmMean h x zTilde βStar ∈ lagoMeanCI h n α (βHat ω) SigmaMat x zTilde} < 1 - α := by
  let xL : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 L
  let xU : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 U
  have hxL_box : xL ∈ boxSet L U := fun r ↦ ⟨le_rfl, (hLU r).le⟩
  have hxU_box : xU ∈ boxSet L U := fun r ↦ ⟨(hLU r).le, le_rfl⟩
  let d₁ : EuclideanSpace ℝ (ParamIdx p q) := designVec xL zTilde
  let d₂ : EuclideanSpace ℝ (ParamIdx p q) := designVec xU zTilde
  let q_crit : ℝ := stdNormalQuantile (1 - α / 2)
  have hq_pos : 0 < q_crit := stdNormalQuantile_one_sub_half_pos hα0 hα1
  let s₁ : ℝ := Real.sqrt ⟪d₁, Matrix.toEuclideanCLM (𝕜 := ℝ) SigmaMat d₁⟫_ℝ
  let s₂ : ℝ := Real.sqrt ⟪d₂, Matrix.toEuclideanCLM (𝕜 := ℝ) SigmaMat d₂⟫_ℝ
  have hs₁_pos : 0 < s₁ := Real.sqrt_pos.mpr (pos_inner_designVec_of_posDef hSigma xL zTilde)
  have hs₂_pos : 0 < s₂ := Real.sqrt_pos.mpr (pos_inner_designVec_of_posDef hSigma xU zTilde)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  let T : Ω → EuclideanSpace ℝ (ParamIdx p q) := fun ω ↦ Real.sqrt n • (βHat ω - βStar)
  let U₀ : Set (EuclideanSpace ℝ (ParamIdx p q)) :=
    {δ | |⟪d₁, δ⟫_ℝ| < q_crit * s₁ ∧ q_crit * s₂ < ⟪d₂, δ⟫_ℝ}
  let B₁ : Set (EuclideanSpace ℝ (ParamIdx p q)) := {δ | |⟪d₁, δ⟫_ℝ| ≤ q_crit * s₁}
  let E₁ : Set Ω := T ⁻¹' B₁
  let E_diff : Set Ω := T ⁻¹' U₀
  let S_sim : Set Ω := {ω | ∀ x ∈ boxSet L U,
    glmMean h x zTilde βStar ∈ lagoMeanCI h n α (βHat ω) SigmaMat x zTilde}
  have hCheck (x : EuclideanSpace ℝ (Fin p)) (ω : Ω) :
      glmMean h x zTilde βStar ∈ lagoMeanCI h n α (βHat ω) SigmaMat x zTilde ↔
        |⟪designVec x zTilde, T ω⟫_ℝ| ≤
          q_crit * Real.sqrt ⟪designVec x zTilde, Matrix.toEuclideanCLM (𝕜 := ℝ) SigmaMat
            (designVec x zTilde)⟫_ℝ := by
    rw [glmMean_mem_lagoMeanCI_iff hh, mem_lagoLinearPredCI_iff]
    have hden := sqrt_inner_eq_sqrt_n_mul_var hn SigmaMat x zTilde
    have hnum : |⟪designVec x zTilde, T ω⟫_ℝ| =
        Real.sqrt n * |⟪designVec x zTilde, βStar⟫_ℝ - ⟪designVec x zTilde, βHat ω⟫_ℝ| := by
      dsimp [T]
      rw [real_inner_smul_right, abs_mul, abs_of_pos hsqrt_pos,
        ← abs_neg (⟪designVec x zTilde, βHat ω - βStar⟫_ℝ), inner_sub_right, neg_sub]
    rw [hnum, hden, mul_left_comm _ (Real.sqrt n)]
    dsimp only [q_crit]
    exact (mul_le_mul_iff_of_pos_left hsqrt_pos).symm
  have hS_sub : S_sim ⊆ E₁ \ E_diff := by
    intro ω hω
    have h1 : |⟪d₁, T ω⟫_ℝ| ≤ q_crit * s₁ := (hCheck xL ω).mp (hω xL hxL_box)
    have h2 : |⟪d₂, T ω⟫_ℝ| ≤ q_crit * s₂ := (hCheck xU ω).mp (hω xU hxU_box)
    refine ⟨h1, fun hU ↦ not_le_of_gt hU.2 (le_trans (le_abs_self _) h2)⟩
  have hE_diff_sub : E_diff ⊆ E₁ := fun _ hω ↦ hω.1.le
  have hU₀_open : IsOpen U₀ := by
    have h1 : Continuous (fun δ : EuclideanSpace ℝ (ParamIdx p q) ↦ |⟪d₁, δ⟫_ℝ|) :=
      (continuous_const.inner continuous_id).abs
    have h2 : Continuous (fun δ : EuclideanSpace ℝ (ParamIdx p q) ↦ ⟪d₂, δ⟫_ℝ) :=
      continuous_const.inner continuous_id
    exact (isOpen_lt h1 continuous_const).inter (isOpen_lt continuous_const h2)
  have hE_diff_meas : NullMeasurableSet E_diff P :=
    hLaw.aemeasurable.nullMeasurableSet_preimage hU₀_open.measurableSet
  have hBound : P.real S_sim ≤ P.real E₁ - P.real E_diff := by
    have hmono := measureReal_mono hS_sub (measure_ne_top P (E₁ \ E_diff))
    have hsdiff : P.real (E₁ \ E_diff) = P.real E₁ - P.real E_diff := by
      have hpart := measureReal_inter_add_sdiff₀ (μ := P) (s := E₁) (t := E_diff) hE_diff_meas
        (measure_ne_top P E₁)
      rw [Set.inter_eq_right.mpr hE_diff_sub] at hpart; linarith
    linarith
  have hE₁_eq : P.real E₁ = 1 - α := by
    have h1_nn : 0 ≤ s₁ ^ 2 := sq_nonneg s₁
    let v₁ : ℝ≥0 := ⟨s₁ ^ 2, h1_nn⟩
    let Z_proj : Ω → ℝ := fun ω ↦ ⟪T ω, d₁⟫_ℝ
    have hZ_law : HasLaw Z_proj (gaussianReal 0 v₁) P := by
      have h0 := hasLaw_inner_right_multivariateGaussian hSigma.posSemidef hLaw d₁
      rw [inner_zero_left] at h0
      have hv : (⟨d₁.ofLp ⬝ᵥ SigmaMat.mulVec d₁.ofLp,
          hSigma.posSemidef.dotProduct_mulVec_nonneg d₁.ofLp⟩ : ℝ≥0) = v₁ := by
        ext; dsimp [s₁, v₁]
        rw [Real.sq_sqrt (pos_inner_designVec_of_posDef hSigma xL zTilde).le,
          ← Matrix.inner_toEuclideanCLM]
      exact hv ▸ h0
    have hE₁_eq_pre : E₁ = Z_proj ⁻¹' Set.Icc (-(q_crit * s₁)) (q_crit * s₁) := by
      ext ω
      simp only [E₁, B₁, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc, abs_le, Z_proj,
        real_inner_comm d₁ (T ω)]
    have hs1_pos_nn : v₁ ≠ 0 := fun h0 ↦
      hs₁_pos.ne' (sq_eq_zero_iff.mp (congr_arg NNReal.toReal h0))
    rw [hE₁_eq_pre, ← map_measureReal_apply_of_aemeasurable hZ_law.aemeasurable measurableSet_Icc,
      hZ_law.map_eq, measureReal_gaussianReal_eq_cdf_zero_one 0 hs1_pos_nn
        (by linarith [mul_pos hq_pos hs₁_pos]) Set.Ioo_subset_Icc_self Set.Subset.rfl]
    have hv₁_sqrt : Real.sqrt (v₁ : ℝ) = s₁ := Real.sqrt_sq hs₁_pos.le
    rw [sub_zero, sub_zero, hv₁_sqrt]
    have hpos_div : (q_crit * s₁) / s₁ = q_crit := mul_div_cancel_right₀ q_crit hs₁_pos.ne'
    have hneg_div : -(q_crit * s₁) / s₁ = -q_crit := by rw [neg_div, hpos_div]
    rw [hpos_div, hneg_div, cdf_gaussianReal_zero_one_neg,
      cdf_gaussianReal_stdNormalQuantile (by linarith) (by linarith)]
    ring
  have hU₀_ne : U₀.Nonempty := by
    let u : EuclideanSpace ℝ (ParamIdx p q) := d₂ - d₁
    let v₀ : EuclideanSpace ℝ (ParamIdx p q) := u - (⟪u, d₁⟫_ℝ / ‖d₁‖ ^ 2) • d₁
    have hd₁_ne : d₁ ≠ 0 := designVec_ne_zero xL zTilde
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0
      have hu_eq : u = (⟪u, d₁⟫_ℝ / ‖d₁‖ ^ 2) • d₁ := sub_eq_zero.mp h0
      have hinl : u (Sum.inl ()) = 0 := by simp [u, d₂, d₁, designVec_inl]
      have hc0 : ⟪u, d₁⟫_ℝ / ‖d₁‖ ^ 2 = 0 := by
        have h := congr_arg (fun w : EuclideanSpace ℝ (ParamIdx p q) ↦ w (Sum.inl ())) hu_eq
        simp only [hinl, PiLp.smul_apply, smul_eq_mul, d₁, designVec_inl, mul_one] at h
        exact h.symm
      rw [hc0, zero_smul] at hu_eq
      let r0 : Fin p := ⟨0, hp⟩
      have hr0 := congr_arg (fun w : EuclideanSpace ℝ (ParamIdx p q) ↦ w (Sum.inr (Sum.inl r0)))
        hu_eq
      simp only [u, d₂, d₁, xU, xL, PiLp.sub_apply, designVec_inr_inl, PiLp.zero_apply] at hr0
      exact (hLU r0).ne (sub_eq_zero.mp hr0).symm
    have hd₁_v₀ : ⟪d₁, v₀⟫_ℝ = 0 := by
      dsimp [v₀]
      rw [inner_sub_right, real_inner_smul_right, real_inner_comm d₁ u,
        real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hd₁_ne)),
        sub_self]
    have hd₂_v₀ : ⟪d₂, v₀⟫_ℝ = ‖v₀‖ ^ 2 := by
      have hd₂_eq : d₂ = d₁ + u := by dsimp [u]; abel
      have hu_eq : u = v₀ + (⟪u, d₁⟫_ℝ / ‖d₁‖ ^ 2) • d₁ := by dsimp [v₀]; abel
      rw [hd₂_eq, inner_add_left, hd₁_v₀, zero_add, hu_eq, inner_add_left, real_inner_smul_left,
        hd₁_v₀, mul_zero, add_zero, real_inner_self_eq_norm_sq]
    have hv₀_sq : 0 < ‖v₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv₀_ne)
    let t : ℝ := (q_crit * s₂ + 1) / ‖v₀‖ ^ 2
    refine ⟨t • v₀, ?_, ?_⟩
    · rw [real_inner_smul_right, hd₁_v₀, mul_zero, abs_zero]; exact mul_pos hq_pos hs₁_pos
    · rw [real_inner_smul_right, hd₂_v₀]
      have heq : t * ‖v₀‖ ^ 2 = q_crit * s₂ + 1 := div_mul_cancel₀ _ hv₀_sq.ne'
      linarith
  have hDiff_pos : 0 < P.real E_diff := by
    have hvol : (volume : Measure (EuclideanSpace ℝ (ParamIdx p q))).IsOpenPosMeasure := by
      have hhaar : Measure.IsAddHaarMeasure (volume : Measure (ParamIdx p q → ℝ)) :=
        isAddHaarMeasure_volume_pi (ParamIdx p q)
      rw [← (PiLp.volume_preserving_toLp (ι := ParamIdx p q)).map_eq]
      exact (PiLp.continuous_toLp 2 (fun _ : ParamIdx p q ↦ ℝ)).isOpenPosMeasure_map
        (WithLp.toLp_surjective 2)
    have hac : (volume : Measure (EuclideanSpace ℝ (ParamIdx p q))) ≪
        volume.withDensity (multivariateGaussianPDF 0 SigmaMat) := by
      rw [multivariateGaussianPDF_def]
      exact absolutelyContinuous_withDensity_ofReal
        (measurable_multivariateGaussianPDFReal 0 SigmaMat).aemeasurable
        (ae_of_all _ fun z ↦ multivariateGaussianPDFReal_pos hSigma.det_pos 0 z)
    have hOpenPos : (multivariateGaussian (0 : EuclideanSpace ℝ (ParamIdx p q))
        SigmaMat).IsOpenPosMeasure := by
      rw [multivariateGaussian_eq_withDensity hSigma 0]; exact hac.isOpenPosMeasure
    have hU₀_pos : 0 < (multivariateGaussian 0 SigmaMat) U₀ :=
      @IsOpen.measure_pos _ _ _ (multivariateGaussian 0 SigmaMat) hOpenPos U₀ hU₀_open hU₀_ne
    have hreal_pos : 0 < (multivariateGaussian 0 SigmaMat).real U₀ :=
      ENNReal.toReal_pos hU₀_pos.ne' (measure_ne_top _ _)
    rwa [← hLaw.map_eq,
      map_measureReal_apply_of_aemeasurable hLaw.aemeasurable hU₀_open.measurableSet] at hreal_pos
  linarith

end SimultaneousBands

end Papers.arxiv_2307_06552
end
