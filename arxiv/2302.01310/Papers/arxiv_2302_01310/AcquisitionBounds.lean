module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack M. Buckingham, Sebastian Rojas
   Gonzalez, Juergen Branke, "Knowledge Gradient for Multi-Objective Bayesian Optimization with
   Decoupled Evaluations", arXiv:2302.01310 (v3), https://arxiv.org/abs/2302.01310, DOI:
   https://doi.org/10.1007/978-981-96-3538-2_9. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01310.Acquisitions

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Deterministic GP-Measure Bounds and Non-Negativity for C-MOKG

Deterministic properties of the multi-objective knowledge gradient, cost-weighted C-MOKG, and
residual uncertainty for continuous-path Gaussian process measures, together with pointwise
stage-`n` non-negativity (`thm:cmokg-nonneg` / `thm:app-cmokg-nonneg`) from Appendix A.2 of
Buckingham, Rojas Gonzalez, and Branke (arXiv:2302.01310v3):

1. Continuous-path coordinate projections and one-step rank-1 kriging mean path wrappers
   (`coordPath`, `gpStepMeanCont`).
2. Deterministic GP-measure residual uncertainty non-negativity (`residUncertOf_nonneg`),
   norm and coordinate-supremum upper bounds, one-step disintegration upper bound
   (`mokgOf_le_residUncertOf`), and Lipschitz bounds in `λ` (`abs_mokgOf_sub_le`,
   `abs_cmokgOf_sub_le`, `abs_residUncertOf_sub_le`).
3. Non-negativity of MOKG, C-MOKG, and expectation-over-scalarizations C-MOKG (`mokgOf_nonneg`,
   `cmokgOf_nonneg`, `cmokgExpOf_nonneg`, `cmokgAt_nonneg`, `cmokgExpAt_nonneg`).
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory Optimization ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2302_01310

/-! ### 1. Continuous-Path Helpers and Deterministic GP-Measure Bounds -/

section DeterministicHelpers

variable {X : Type*} {M : ℕ}

private lemma maxScalarized_zero_lam [Nonempty X] (g : X → EuclideanSpace ℝ (Fin M)) :
    maxScalarized g 0 = 0 := by rw [maxScalarized_def]; simp [linearScalarize_apply]

/-- MOKG vanishes at the zero scalarization vector `λ = 0`. -/
theorem mokgOf_zero_lam [Nonempty X] (μ : X → EuclideanSpace ℝ (Fin M))
    (K : X → X → Matrix (Fin M) (Fin M) ℝ) (σ : Fin M → ℝ) (x : X) (m : Fin M) :
    mokgOf μ K σ x m 0 = 0 := by rw [mokgOf_def]; simp [maxScalarized_zero_lam]

section TopHelpers

variable [TopologicalSpace X]

private def evalCoordCLMPaper (x : X) (i : Fin M) :
    C(X, EuclideanSpace ℝ (Fin M)) →L[ℝ] ℝ where
  toFun γ := (γ x).ofLp i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp (continuous_eval_const x)

/-- Coordinate projection sending a continuous multi-output path `γ : C(X, ℝ^M)` to its `m`-th
scalar component `C(X, ℝ)`. -/
def coordPath (m : Fin M) (γ : C(X, EuclideanSpace ℝ (Fin M))) : C(X, ℝ) :=
  ⟨fun x ↦ (γ x).ofLp m, ((continuous_apply m).comp (PiLp.continuous_ofLp 2 _)).comp γ.continuous⟩

/-- Continuity of the `m`-th coordinate path projection `coordPath m`. -/
theorem continuous_coordPath [CompactSpace X] (m : Fin M) :
    Continuous (coordPath (X := X) m) :=
  ContinuousMap.continuous_of_continuous_uncurry _
    (((continuous_apply m).comp (PiLp.continuous_ofLp 2 _)).comp continuous_eval)

/-- Supremum norm domination `‖coordPath m γ‖ ≤ ‖γ‖`. -/
theorem norm_coordPath_le [CompactSpace X] (m : Fin M) (γ : C(X, EuclideanSpace ℝ (Fin M))) :
    ‖coordPath m γ‖ ≤ ‖γ‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg γ)).2 fun x ↦
    (PiLp.norm_apply_le (γ x) m).trans (ContinuousMap.norm_coe_le_norm γ x)

/-- Identification of the supremum norm of `coordPath m γ` with `⨆ x, |(γ x)_m|`. -/
theorem norm_coordPath_eq_iSup [CompactSpace X] [Nonempty X]
    (m : Fin M) (γ : C(X, EuclideanSpace ℝ (Fin M))) :
    ‖coordPath m γ‖ = ⨆ x : X, |(γ x).ofLp m| := by
  have hbdd : BddAbove (Set.range fun x : X ↦ |(γ x).ofLp m|) :=
    (isCompact_range (continuous_abs.comp (coordPath m γ).continuous)).bddAbove
  refine le_antisymm ((ContinuousMap.norm_le_of_nonempty _).2 fun x ↦ le_ciSup hbdd x)
    (ciSup_le fun x ↦ ?_)
  have hle := ContinuousMap.norm_coe_le_norm (coordPath m γ) x; rwa [Real.norm_eq_abs] at hle

private def gpStepDirCont {K : X → X → Matrix (Fin M) (Fin M) ℝ}
    (hK : Continuous fun p : X × X ↦ K p.1 p.2) (σ : Fin M → ℝ) (x : X) (m : Fin M) :
    C(X, EuclideanSpace ℝ (Fin M)) :=
  ⟨fun x' ↦ WithLp.toLp 2 fun i ↦ K x' x i m / (K x x m m + (σ m) ^ 2),
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      (((continuous_apply_apply i m).comp hK).comp
        (continuous_id.prodMk continuous_const)).div_const _)⟩

/-- Continuous-path bundle for the one-step rank-1 kriging posterior mean `gpStepMean` as a
function of the candidate scalar observation `y`. -/
def gpStepMeanCont {μ : X → EuclideanSpace ℝ (Fin M)}
    {K : X → X → Matrix (Fin M) (Fin M) ℝ} (hμ : Continuous μ)
    (hK : Continuous fun p : X × X ↦ K p.1 p.2) (σ : Fin M → ℝ) (x : X) (m : Fin M) (y : ℝ) :
    C(X, EuclideanSpace ℝ (Fin M)) :=
  ⟨μ, hμ⟩ + (y - (μ x).ofLp m) • gpStepDirCont hK σ x m

/-- Coercion of `gpStepMeanCont` equals `gpStepMean`. -/
theorem gpStepMeanCont_coe {μ : X → EuclideanSpace ℝ (Fin M)}
    {K : X → X → Matrix (Fin M) (Fin M) ℝ} (hμ : Continuous μ)
    (hK : Continuous fun p : X × X ↦ K p.1 p.2) (σ : Fin M → ℝ) (x : X) (m : Fin M) (y : ℝ) :
    (gpStepMeanCont hμ hK σ x m y : X → EuclideanSpace ℝ (Fin M)) =
      gpStepMean μ K x m ((σ m) ^ 2) y := by
  ext x' i
  change (μ x').ofLp i + (y - (μ x).ofLp m) * (K x' x i m / (K x x m m + (σ m) ^ 2)) =
    (μ x').ofLp i + (K x' x i m / (K x x m m + (σ m) ^ 2)) * (y - (μ x).ofLp m)
  ring

/-- Continuity of `y ↦ gpStepMeanCont hμ hK σ x m y` into `C(X, ℝ^M)`. -/
theorem continuous_gpStepMeanCont {μ : X → EuclideanSpace ℝ (Fin M)}
    {K : X → X → Matrix (Fin M) (Fin M) ℝ} (hμ : Continuous μ)
    (hK : Continuous fun p : X × X ↦ K p.1 p.2) (σ : Fin M → ℝ) (x : X) (m : Fin M) :
    Continuous (gpStepMeanCont hμ hK σ x m) :=
  continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)

/-- Residual uncertainty vanishes at the zero scalarization vector `λ = 0`. -/
theorem residUncertOf_zero_lam [Nonempty X]
    (ν : Measure C(X, EuclideanSpace ℝ (Fin M))) (μ : X → EuclideanSpace ℝ (Fin M)) :
    residUncertOf ν μ 0 = 0 := by rw [residUncertOf_def]; simp [maxScalarized_zero_lam]

end TopHelpers

end DeterministicHelpers

section DeterministicGPBounds

variable {X : Type*} {M : ℕ} [MetricSpace X] [CompactSpace X]
  {ν : Measure C(X, EuclideanSpace ℝ (Fin M))}
  {μ : X → EuclideanSpace ℝ (Fin M)} {K : X → X → Matrix (Fin M) (Fin M) ℝ}
  (hν : IsMeanCovMultiGaussianProcess
    (fun x (γ : C(X, EuclideanSpace ℝ (Fin M))) ↦ γ x) μ K ν)

include hν

private lemma isMeanCov_integral_eq_mean (x : X) :
    (∫ γ : C(X, EuclideanSpace ℝ (Fin M)), γ ∂ν) x = μ x := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  ext i
  have hev := (evalCoordCLMPaper x i).integral_comp_id_comm
    hν.hasGaussianLaw_continuousMap.integrable_continuousMap
  change evalCoordCLMPaper x i (∫ γ, γ ∂ν) = (μ x).ofLp i
  rw [← hev]; exact hν.integral_eval_coord x i

private lemma isMeanCov_continuous_mean : Continuous μ := by
  rw [show μ = (∫ γ : C(X, EuclideanSpace ℝ (Fin M)), γ ∂ν : C(X, EuclideanSpace ℝ (Fin M)))
    from funext fun x ↦ (isMeanCov_integral_eq_mean hν x).symm]
  exact (∫ γ : C(X, EuclideanSpace ℝ (Fin M)), γ ∂ν).continuous

private lemma isMeanCov_integrable_norm :
    Integrable (fun γ : C(X, EuclideanSpace ℝ (Fin M)) ↦ ‖γ‖) ν := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  exact (hν.hasGaussianLaw_continuousMap.memLp_norm_continuousMap (p := 1)
    (by simp)).integrable le_rfl

private lemma isMeanCov_integrable_linearScalarize (x : X) (lam : EuclideanSpace ℝ (Fin M)) :
    Integrable (fun γ : C(X, EuclideanSpace ℝ (Fin M)) ↦ linearScalarize lam (γ x)) ν := by
  have hcont : Continuous fun γ : C(X, EuclideanSpace ℝ (Fin M)) ↦ linearScalarize lam (γ x) := by
    simp_rw [linearScalarize_def]; exact continuous_const.inner (continuous_eval_const x)
  refine ((isMeanCov_integrable_norm hν).const_mul ‖lam‖).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun γ ↦ ?_)
  simpa [Real.norm_eq_abs] using (abs_linearScalarize_le_mul_norm lam (γ x)).trans
    (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm γ x) (norm_nonneg lam))

private lemma isMeanCov_integral_linearScalarize (x : X) (lam : EuclideanSpace ℝ (Fin M)) :
    ∫ γ, linearScalarize lam (γ x) ∂ν = linearScalarize lam (μ x) := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  let L : C(X, EuclideanSpace ℝ (Fin M)) →L[ℝ] ℝ := ∑ i : Fin M, lam i • evalCoordCLMPaper x i
  have hL : ∀ γ, L γ = linearScalarize lam (γ x) := fun γ ↦ by
    rw [linearScalarize_apply]
    simp only [L, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rfl
  simp_rw [← hL]
  rw [L.integral_comp_id_comm hν.hasGaussianLaw_continuousMap.integrable_continuousMap, hL,
    isMeanCov_integral_eq_mean hν x]

private lemma gpStep_disint_integral_eq (σ : Fin M → ℝ) (x : X) (m : Fin M)
    {κ : Kernel ℝ C(X, EuclideanSpace ℝ (Fin M))} [IsMarkovKernel κ]
    (hdisint : (ν.prod (gaussianReal 0 ((σ m) ^ 2).toNNReal)).map
        (fun p : C(X, EuclideanSpace ℝ (Fin M)) × ℝ ↦ ((p.1 x).ofLp m + p.2, p.1)) =
      (gaussianReal ((μ x).ofLp m) (K x x m m + (σ m) ^ 2).toNNReal) ⊗ₘ κ)
    {Φ : C(X, EuclideanSpace ℝ (Fin M)) → ℝ} (hΦ_cont : Continuous Φ) (hΦ_int : Integrable Φ ν) :
    Integrable (fun y : ℝ ↦ ∫ γ, Φ γ ∂κ y)
      (gaussianReal ((μ x).ofLp m) (K x x m m + (σ m) ^ 2).toNNReal) ∧
    ∫ y, (∫ γ, Φ γ ∂κ y) ∂gaussianReal ((μ x).ofLp m) (K x x m m + (σ m) ^ 2).toNNReal =
      ∫ γ, Φ γ ∂ν := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  let γLaw : Measure ℝ := gaussianReal ((μ x).ofLp m) (K x x m m + (σ m) ^ 2).toNNReal
  let obsMap : C(X, EuclideanSpace ℝ (Fin M)) × ℝ → ℝ × C(X, EuclideanSpace ℝ (Fin M)) :=
    fun p ↦ ((p.1 x).ofLp m + p.2, p.1)
  have hobs_meas : Measurable obsMap :=
    (((evalCoordCLMPaper x m).continuous.measurable.comp measurable_fst).add measurable_snd).prodMk
      measurable_fst
  have hint_prod := hΦ_int.comp_fst (gaussianReal 0 ((σ m) ^ 2).toNNReal)
  have hint_cp : Integrable (fun q : ℝ × C(X, EuclideanSpace ℝ (Fin M)) ↦ Φ q.2) (γLaw ⊗ₘ κ) := by
    rw [← hdisint]
    exact (integrable_map_measure (hΦ_cont.comp continuous_snd).aestronglyMeasurable
      hobs_meas.aemeasurable).2 hint_prod
  refine ⟨(((Measure.integrable_compProd_iff hint_cp.aestronglyMeasurable).1 hint_cp).2).mono'
    hΦ_cont.stronglyMeasurable.integral_kernel.aestronglyMeasurable
    (ae_of_all _ fun _ ↦ norm_integral_le_integral_norm _), ?_⟩
  rw [← Measure.integral_compProd hint_cp, ← hdisint]
  change ∫ q : ℝ × C(X, EuclideanSpace ℝ (Fin M)), Φ q.2
      ∂((ν.prod (gaussianReal 0 ((σ m) ^ 2).toNNReal)).map obsMap) = ∫ γ, Φ γ ∂ν
  rw [integral_map (f := fun q : ℝ × C(X, EuclideanSpace ℝ (Fin M)) ↦ Φ q.2)
    hobs_meas.aemeasurable (hΦ_cont.comp continuous_snd).aestronglyMeasurable]
  change ∫ p : C(X, EuclideanSpace ℝ (Fin M)) × ℝ, Φ p.1
    ∂(ν.prod (gaussianReal 0 ((σ m) ^ 2).toNNReal)) = ∫ γ, Φ γ ∂ν
  rw [integral_prod _ hint_prod]; simp [integral_const, probReal_univ]

section NonemptyDomain

variable [Nonempty X]

/-- Bochner integrability of the scalarized supremum `γ ↦ max_{x'} λ · γ(x')` under a
continuous-path multi-output GP measure `ν`. -/
theorem isMeanCov_integrable_maxScalarized (lam : EuclideanSpace ℝ (Fin M)) :
    Integrable (fun γ : C(X, EuclideanSpace ℝ (Fin M)) ↦ maxScalarized γ lam) ν := by
  refine ((isMeanCov_integrable_norm hν).const_mul ‖lam‖).mono'
    (continuous_maxScalarized_path lam).aestronglyMeasurable (ae_of_all _ fun γ ↦ ?_)
  simpa [Real.norm_eq_abs] using abs_maxScalarized_le_mul_norm γ lam

private lemma abs_maxScalarized_mean_sub_le (lam lam' : EuclideanSpace ℝ (Fin M)) :
    |maxScalarized μ lam' - maxScalarized μ lam| ≤ ‖lam - lam'‖ * ∫ γ, ‖γ‖ ∂ν := by
  let mCont : C(X, EuclideanSpace ℝ (Fin M)) := ∫ γ, γ ∂ν
  have hm_eq : ∀ u, maxScalarized μ u = maxScalarized mCont u := fun u ↦ by
    congr 1; exact funext fun x ↦ (isMeanCov_integral_eq_mean hν x).symm
  rw [hm_eq lam', hm_eq lam, norm_sub_rev]
  exact (abs_maxScalarized_sub_lam_le mCont lam' lam).trans
    (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _))

/-- Non-negativity of residual uncertainty for a continuous-path multi-output GP measure
(Jensen's inequality: `max_{x'} E[λ · γ(x')] ≤ E[max_{x'} λ · γ(x')]`). -/
theorem residUncertOf_nonneg (lam : EuclideanSpace ℝ (Fin M)) : 0 ≤ residUncertOf ν μ lam := by
  rw [residUncertOf_def, sub_nonneg]
  let mCont : C(X, EuclideanSpace ℝ (Fin M)) := ⟨μ, isMeanCov_continuous_mean hν⟩
  refine (maxScalarized_le_iff mCont lam _).2 fun x ↦ ?_
  rw [show linearScalarize lam (mCont x) = ∫ γ, linearScalarize lam (γ x) ∂ν from
    (isMeanCov_integral_linearScalarize hν x lam).symm]
  exact integral_mono (isMeanCov_integrable_linearScalarize hν x lam)
    (isMeanCov_integrable_maxScalarized hν lam) fun γ ↦ le_maxScalarized γ lam x

/-- Deterministic Lipschitz-style bound in `λ` for residual uncertainty
(`thm:app-cmokg-and-h-lipschitz`, part 2). -/
theorem abs_residUncertOf_sub_le (lam lam' : EuclideanSpace ℝ (Fin M)) :
    |residUncertOf ν μ lam - residUncertOf ν μ lam'| ≤ 2 * ‖lam - lam'‖ * ∫ γ, ‖γ‖ ∂ν := by
  have hsub : residUncertOf ν μ lam - residUncertOf ν μ lam' =
      (∫ γ, (maxScalarized γ lam - maxScalarized γ lam') ∂ν) +
        (maxScalarized μ lam' - maxScalarized μ lam) := by
    rw [residUncertOf_def, residUncertOf_def,
      integral_sub (isMeanCov_integrable_maxScalarized hν lam)
        (isMeanCov_integrable_maxScalarized hν lam')]; ring
  have h1 : |∫ γ, (maxScalarized γ lam - maxScalarized γ lam') ∂ν| ≤
      ‖lam - lam'‖ * ∫ γ, ‖γ‖ ∂ν :=
    le_trans (by simpa [Real.norm_eq_abs] using (norm_integral_le_integral_norm
      (fun γ : C(X, EuclideanSpace ℝ (Fin M)) ↦
        maxScalarized γ lam - maxScalarized γ lam')))
      ((integral_mono ((isMeanCov_integrable_maxScalarized hν lam).sub
        (isMeanCov_integrable_maxScalarized hν lam')).abs
        ((isMeanCov_integrable_norm hν).const_mul ‖lam - lam'‖)
        fun γ ↦ abs_maxScalarized_sub_lam_le γ lam lam').trans_eq (integral_const_mul _ _))
  rw [hsub]
  linarith [abs_add_le (∫ γ, (maxScalarized γ lam - maxScalarized γ lam') ∂ν)
    (maxScalarized μ lam' - maxScalarized μ lam), abs_maxScalarized_mean_sub_le hν lam lam']

/-- Norm-based absolute bound `|H(ν, μ; λ)| ≤ 2 ‖λ‖ E_ν[‖γ‖]` for a continuous-path GP measure. -/
theorem abs_residUncertOf_le_two_mul_integral_norm (lam : EuclideanSpace ℝ (Fin M)) :
    |residUncertOf ν μ lam| ≤ 2 * ‖lam‖ * ∫ γ, ‖γ‖ ∂ν := by
  simpa [residUncertOf_zero_lam] using abs_residUncertOf_sub_le hν lam 0

/-- Upper bound `H(ν, μ; λ) ≤ 2 ‖λ‖ E_ν[‖γ‖]` for a continuous-path GP measure. -/
theorem residUncertOf_le_two_mul_integral_norm (lam : EuclideanSpace ℝ (Fin M)) :
    residUncertOf ν μ lam ≤ 2 * ‖lam‖ * ∫ γ, ‖γ‖ ∂ν :=
  (le_abs_self _).trans (abs_residUncertOf_le_two_mul_integral_norm hν lam)

/-- Coordinate-supremum bound `H(ν, μ; λ) ≤ 2 ∑_m E_ν[sup_{x'} |γ_m(x')|]` for `λ ∈ Δ_M`
(`appendix.tex` lines 86–91). -/
theorem residUncertOf_le_two_mul_sum_coord {lam : EuclideanSpace ℝ (Fin M)}
    (hlam : lam ∈ Optimization.stdSimplex (Fin M)) :
    residUncertOf ν μ lam ≤ 2 * ∑ m : Fin M, ∫ γ, (⨆ x' : X, |(γ x').ofLp m|) ∂ν := by
  have hint_m : ∀ m : Fin M,
      Integrable (fun γ : C(X, EuclideanSpace ℝ (Fin M)) ↦ ⨆ x' : X, |(γ x').ofLp m|) ν := by
    intro m
    rw [show (fun γ : C(X, EuclideanSpace ℝ (Fin M)) ↦ ⨆ x' : X, |(γ x').ofLp m|) =
        fun γ ↦ ‖coordPath m γ‖ from funext fun γ ↦ (norm_coordPath_eq_iSup m γ).symm]
    refine (isMeanCov_integrable_norm hν).mono'
      (continuous_coordPath m).norm.aestronglyMeasurable (ae_of_all _ fun γ ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_coordPath_le m γ
  have hpoint : ∀ (γ : C(X, EuclideanSpace ℝ (Fin M))) (x' : X),
      |linearScalarize lam (γ x')| ≤ ∑ m : Fin M, ⨆ x'' : X, |(γ x'').ofLp m| := fun γ x' ↦
    (abs_linearScalarize_le_sum_abs hlam (γ x')).trans (Finset.sum_le_sum fun m _ ↦
      le_ciSup (isCompact_range (continuous_abs.comp (coordPath m γ).continuous)).bddAbove x')
  have hint_sum := integrable_finsetSum Finset.univ fun m _ ↦ hint_m m
  have hterm1 : ∫ γ, maxScalarized γ lam ∂ν ≤
      ∑ m : Fin M, ∫ γ, (⨆ x' : X, |(γ x').ofLp m|) ∂ν := by
    rw [← integral_finsetSum Finset.univ fun m _ ↦ hint_m m]
    refine integral_mono (isMeanCov_integrable_maxScalarized hν lam) hint_sum fun γ ↦ ?_
    obtain ⟨x', hx'⟩ := exists_eq_maxScalarized γ lam
    rw [← hx']; exact (le_abs_self _).trans (hpoint γ x')
  obtain ⟨x₀, hx₀⟩ := exists_eq_maxScalarized (⟨μ, isMeanCov_continuous_mean hν⟩ :
    C(X, EuclideanSpace ℝ (Fin M))) lam
  have hterm2 : -maxScalarized μ lam ≤ ∑ m : Fin M, ∫ γ, (⨆ x' : X, |(γ x').ofLp m|) ∂ν := by
    rw [show maxScalarized μ lam = linearScalarize lam (μ x₀) from hx₀.symm,
      ← isMeanCov_integral_linearScalarize hν x₀ lam,
      ← integral_finsetSum Finset.univ fun m _ ↦ hint_m m]
    exact (neg_le_abs _).trans (le_trans (by simpa [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm
        (fun γ : C(X, EuclideanSpace ℝ (Fin M)) ↦ linearScalarize lam (γ x₀))))
      (integral_mono (isMeanCov_integrable_linearScalarize hν x₀ lam).abs hint_sum
        fun γ ↦ hpoint γ x₀))
  rw [residUncertOf_def]; linarith

private lemma integrable_maxScalarized_gpStepMean_of_isMeanCov (σ : Fin M → ℝ) (x : X) (m : Fin M)
    (lam : EuclideanSpace ℝ (Fin M)) {κ : Kernel ℝ C(X, EuclideanSpace ℝ (Fin M))}
    [IsMarkovKernel κ]
    (hdisint : (ν.prod (gaussianReal 0 ((σ m) ^ 2).toNNReal)).map
        (fun p : C(X, EuclideanSpace ℝ (Fin M)) × ℝ ↦ ((p.1 x).ofLp m + p.2, p.1)) =
      (gaussianReal ((μ x).ofLp m) (K x x m m + (σ m) ^ 2).toNNReal) ⊗ₘ κ)
    (hκ_gp : ∀ y : ℝ, IsMeanCovMultiGaussianProcess
      (fun x' (γ : C(X, EuclideanSpace ℝ (Fin M))) ↦ γ x')
      (gpStepMean μ K x m ((σ m) ^ 2) y) (gpStepCov K x m ((σ m) ^ 2)) (κ y)) :
    Integrable (fun y : ℝ ↦ maxScalarized (gpStepMean μ K x m ((σ m) ^ 2) y) lam)
      (gaussianReal ((μ x).ofLp m) (K x x m m + (σ m) ^ 2).toNNReal) := by
  let meanY : ℝ → C(X, EuclideanSpace ℝ (Fin M)) := fun y ↦ ∫ γ, γ ∂κ y
  rw [show (fun y : ℝ ↦ maxScalarized (gpStepMean μ K x m ((σ m) ^ 2) y) lam) =
      fun y ↦ maxScalarized (meanY y) lam from
    funext fun y ↦ by congr 1; exact funext fun x' ↦ (isMeanCov_integral_eq_mean (hκ_gp y) x').symm]
  refine ((gpStep_disint_integral_eq hν σ x m hdisint continuous_norm
      (isMeanCov_integrable_norm hν)).1.const_mul ‖lam‖).mono'
    ((continuous_maxScalarized_path lam).comp_stronglyMeasurable
      stronglyMeasurable_id.integral_kernel).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (abs_maxScalarized_le_mul_norm (meanY y) lam).trans
    (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg lam))

/-- Deterministic residual uncertainty upper bound `α_MOKG(x, m; λ) ≤ H(ν, μ; λ)`
(`thm:app-hn-bigger-than-cmokg`). -/
theorem mokgOf_le_residUncertOf (σ : Fin M → ℝ) (x : X) (m : Fin M)
    (lam : EuclideanSpace ℝ (Fin M)) : mokgOf μ K σ x m lam ≤ residUncertOf ν μ lam := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  obtain ⟨κ, _, hdisint, hκ_gp⟩ := exists_gpStep_markovKernel ν hν x m (sq_nonneg (σ m))
  obtain ⟨hdis_int, hdis_eq⟩ := gpStep_disint_integral_eq hν σ x m hdisint
    (continuous_maxScalarized_path lam) (isMeanCov_integrable_maxScalarized hν lam)
  rw [mokgOf_def, residUncertOf_def]
  refine sub_le_sub_right ?_ _
  rw [← hdis_eq]
  refine integral_mono (integrable_maxScalarized_gpStepMean_of_isMeanCov hν σ x m lam hdisint
    hκ_gp) hdis_int fun y ↦ ?_
  have hnn := residUncertOf_nonneg (hκ_gp y) lam
  rwa [residUncertOf_def, sub_nonneg] at hnn

/-- Deterministic Lipschitz-style bound in `λ` for MOKG (`thm:app-cmokg-and-h-lipschitz`, part 1):
`|α_MOKG(x, m; λ) - α_MOKG(x, m; λ')| ≤ 2 ‖λ - λ'‖ E_ν[‖γ‖]`. -/
theorem abs_mokgOf_sub_le (σ : Fin M → ℝ) (x : X) (m : Fin M)
    (lam lam' : EuclideanSpace ℝ (Fin M)) :
    |mokgOf μ K σ x m lam - mokgOf μ K σ x m lam'| ≤ 2 * ‖lam - lam'‖ * ∫ γ, ‖γ‖ ∂ν := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  obtain ⟨κ, _, hdisint, hκ_gp⟩ := exists_gpStep_markovKernel ν hν x m (sq_nonneg (σ m))
  have hint1 := integrable_maxScalarized_gpStepMean_of_isMeanCov hν σ x m lam hdisint hκ_gp
  have hint2 := integrable_maxScalarized_gpStepMean_of_isMeanCov hν σ x m lam' hdisint hκ_gp
  obtain ⟨hnorm_int, hnorm_eq⟩ := gpStep_disint_integral_eq hν σ x m hdisint continuous_norm
    (isMeanCov_integrable_norm hν)
  let γLaw : Measure ℝ := gaussianReal ((μ x).ofLp m) (K x x m m + (σ m) ^ 2).toNNReal
  have hsub : mokgOf μ K σ x m lam - mokgOf μ K σ x m lam' =
      (∫ y, (maxScalarized (gpStepMean μ K x m ((σ m) ^ 2) y) lam -
        maxScalarized (gpStepMean μ K x m ((σ m) ^ 2) y) lam') ∂γLaw) +
      (maxScalarized μ lam' - maxScalarized μ lam) := by
    rw [mokgOf_def, mokgOf_def, integral_sub hint1 hint2]; ring
  have h1 : |∫ y, (maxScalarized (gpStepMean μ K x m ((σ m) ^ 2) y) lam -
        maxScalarized (gpStepMean μ K x m ((σ m) ^ 2) y) lam') ∂γLaw| ≤
      ‖lam - lam'‖ * ∫ γ, ‖γ‖ ∂ν := by
    refine le_trans (by simpa [Real.norm_eq_abs] using (norm_integral_le_integral_norm
      (fun y : ℝ ↦ maxScalarized (gpStepMean μ K x m ((σ m) ^ 2) y) lam -
        maxScalarized (gpStepMean μ K x m ((σ m) ^ 2) y) lam')))
      ((integral_mono (hint1.sub hint2).abs (hnorm_int.const_mul ‖lam - lam'‖) fun y ↦ ?_).trans_eq
        (by rw [integral_const_mul, hnorm_eq]))
    rw [Pi.sub_apply, show gpStepMean μ K x m ((σ m) ^ 2) y =
        (∫ γ : C(X, EuclideanSpace ℝ (Fin M)), γ ∂κ y) from
      funext fun x' ↦ (isMeanCov_integral_eq_mean (hκ_gp y) x').symm]
    exact (abs_maxScalarized_sub_lam_le _ lam lam').trans
      (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _))
  rw [hsub]
  linarith [abs_add_le
    (∫ y, (maxScalarized (gpStepMean μ K x m ((σ m) ^ 2) y) lam -
      maxScalarized (gpStepMean μ K x m ((σ m) ^ 2) y) lam') ∂γLaw)
    (maxScalarized μ lam' - maxScalarized μ lam), abs_maxScalarized_mean_sub_le hν lam lam']

/-- Deterministic Lipschitz-style bound in `λ` for cost-weighted C-MOKG
(`thm:app-cmokg-and-h-lipschitz`, part 1). -/
theorem abs_cmokgOf_sub_le (σ c : Fin M → ℝ) (x : X) {m : Fin M} (hc : 0 < c m)
    (lam lam' : EuclideanSpace ℝ (Fin M)) :
    |cmokgOf μ K σ c x m lam - cmokgOf μ K σ c x m lam'| ≤
      (2 / c m) * ‖lam - lam'‖ * ∫ γ, ‖γ‖ ∂ν := by
  rw [cmokgOf_def, cmokgOf_def, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hc)]
  exact (mul_le_mul_of_nonneg_left (abs_mokgOf_sub_le hν σ x m lam lam') (inv_nonneg.2 hc.le))
    |>.trans_eq (by ring)

end NonemptyDomain

end DeterministicGPBounds

section DeterministicNonneg

variable {X : Type*} {M : ℕ} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
  {μ : X → EuclideanSpace ℝ (Fin M)} {K : X → X → Matrix (Fin M) (Fin M) ℝ}

/-- Non-negativity of the multi-objective knowledge gradient `α_MOKG(x, m; λ) ≥ 0`
(`thm:cmokg-nonneg` / `thm:app-cmokg-nonneg`). -/
theorem mokgOf_nonneg (hμ : Continuous μ) (hK : Continuous fun p : X × X ↦ K p.1 p.2)
    (σ : Fin M → ℝ) (x : X) (m : Fin M) (lam : EuclideanSpace ℝ (Fin M)) :
    0 ≤ mokgOf μ K σ x m lam := by
  let μCont : C(X, EuclideanSpace ℝ (Fin M)) := ⟨μ, hμ⟩
  let gStep := gpStepMeanCont hμ hK σ x m
  let γLaw : Measure ℝ := gaussianReal ((μ x).ofLp m) (K x x m m + (σ m) ^ 2).toNNReal
  have hint_id : Integrable (fun y : ℝ ↦ y) γLaw :=
    (IsGaussian.hasGaussianLaw_id (μ := γLaw)).integrable
  have hint_sub : Integrable (fun y : ℝ ↦ y - (μ x).ofLp m) γLaw :=
    hint_id.sub (integrable_const _)
  have hint_max : Integrable (fun y : ℝ ↦ maxScalarized (gpStepMean μ K x m ((σ m) ^ 2) y) lam)
      γLaw := by
    refine (((integrable_const ‖μCont‖).add
        (hint_sub.abs.mul_const ‖gpStepDirCont hK σ x m‖)).const_mul ‖lam‖).mono'
      (by simp_rw [← gpStepMeanCont_coe hμ hK σ x m]
          exact ((continuous_maxScalarized_path lam).comp
            (continuous_gpStepMeanCont hμ hK σ x m)).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ ?_)
    rw [← gpStepMeanCont_coe hμ hK σ x m, Real.norm_eq_abs]
    refine (abs_maxScalarized_le_mul_norm (gStep y) lam).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg lam))
    calc ‖μCont + (y - (μ x).ofLp m) • gpStepDirCont hK σ x m‖
        ≤ ‖μCont‖ + ‖(y - (μ x).ofLp m) • gpStepDirCont hK σ x m‖ := norm_add_le _ _
      _ = ‖μCont‖ + |y - (μ x).ofLp m| * ‖gpStepDirCont hK σ x m‖ := by
          rw [norm_smul, Real.norm_eq_abs]
  rw [mokgOf_def, sub_nonneg]
  change maxScalarized μCont lam ≤
    ∫ y, maxScalarized (gpStepMean μ K x m ((σ m) ^ 2) y) lam ∂γLaw
  refine (maxScalarized_le_iff μCont lam _).2 fun x'' ↦ ?_
  let slope : ℝ := (∑ i : Fin M, lam i * K x'' x i m) / (K x x m m + (σ m) ^ 2)
  have haff : ∀ y : ℝ, linearScalarize lam (gpStepMean μ K x m ((σ m) ^ 2) y x'') =
      linearScalarize lam (μ x'') + slope * (y - (μ x).ofLp m) := fun y ↦ by
    rw [gpStepMean_scalarized_affine]; dsimp [slope]; ring
  have hint_eq : ∫ y, linearScalarize lam (gpStepMean μ K x m ((σ m) ^ 2) y x'') ∂γLaw =
      linearScalarize lam (μ x'') := by
    simp_rw [haff]
    rw [integral_add (integrable_const _) (hint_sub.const_mul slope), integral_const,
      probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
      integral_sub hint_id (integrable_const _), integral_id_gaussianReal, integral_const,
      probReal_univ, smul_eq_mul, one_mul, sub_self, mul_zero, add_zero]
  change linearScalarize lam (μ x'') ≤ _
  rw [← hint_eq]
  refine integral_mono
    (by simp_rw [haff]; exact (integrable_const _).add (hint_sub.const_mul slope))
    hint_max fun y ↦ ?_
  rw [← gpStepMeanCont_coe hμ hK σ x m y]; exact le_maxScalarized (gStep y) lam x''

/-- Non-negativity of cost-weighted C-MOKG (`thm:cmokg-nonneg` / `thm:app-cmokg-nonneg`). -/
theorem cmokgOf_nonneg (hμ : Continuous μ) (hK : Continuous fun p : X × X ↦ K p.1 p.2)
    (σ c : Fin M → ℝ) (hc : ∀ m, 0 < c m) (x : X) (m : Fin M)
    (lam : EuclideanSpace ℝ (Fin M)) : 0 ≤ cmokgOf μ K σ c x m lam := by
  rw [cmokgOf_def]; exact mul_nonneg (inv_nonneg.2 (hc m).le) (mokgOf_nonneg hμ hK σ x m lam)

/-- Non-negativity of expectation-over-scalarizations C-MOKG (`thm:cmokg-nonneg`). -/
theorem cmokgExpOf_nonneg (ρ : Measure (EuclideanSpace ℝ (Fin M)))
    (hμ : Continuous μ) (hK : Continuous fun p : X × X ↦ K p.1 p.2)
    (σ c : Fin M → ℝ) (hc : ∀ m, 0 < c m) (x : X) (m : Fin M) :
    0 ≤ cmokgExpOf ρ μ K σ c x m := by
  rw [cmokgExpOf_def]; exact integral_nonneg fun lam ↦ cmokgOf_nonneg hμ hK σ c hc x m lam

end DeterministicNonneg

/-! ### 2. Stage-`n` Pointwise Non-negativity -/

section StageNBasicNonneg

variable {X Ω : Type*} {M : ℕ} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
  {μ₀ : X → EuclideanSpace ℝ (Fin M)} {K₀ : X → X → Matrix (Fin M) (Fin M) ℝ}
  {f : Ω → C(X, EuclideanSpace ℝ (Fin M))}

/-- Pointwise (hence a.s.) non-negativity of stage-`n` C-MOKG (`thm:cmokg-nonneg` /
`thm:app-cmokg-nonneg`, `paper.tex` lines 295–303, `appendix.tex` lines 123–161). -/
theorem cmokgAt_nonneg (hμ₀ : Continuous μ₀) (hK₀ : Continuous fun p : X × X ↦ K₀ p.1 p.2)
    (σ c : Fin M → ℝ) (hc : ∀ m, 0 < c m)
    (lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M)) (εSeq : ℕ → Ω → Fin M → ℝ)
    (xRule : ∀ n, Hist M n → X) (mRule : ∀ n, Hist M n → Fin M)
    (n : ℕ) (ω : Ω) (x : X) (m : Fin M) (lam : EuclideanSpace ℝ (Fin M)) :
    0 ≤ cmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω x m lam := by
  rw [cmokgAt_def]
  exact cmokgOf_nonneg (continuous_postMean hμ₀ hK₀ σ xRule mRule n _)
    (continuous_postCov hK₀ σ xRule mRule n _) σ c hc x m lam

/-- Pointwise (hence a.s.) non-negativity of stage-`n` expectation-over-scalarizations C-MOKG. -/
theorem cmokgExpAt_nonneg (ρ : Measure (EuclideanSpace ℝ (Fin M)))
    (hμ₀ : Continuous μ₀) (hK₀ : Continuous fun p : X × X ↦ K₀ p.1 p.2)
    (σ c : Fin M → ℝ) (hc : ∀ m, 0 < c m)
    (lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M)) (εSeq : ℕ → Ω → Fin M → ℝ)
    (xRule : ∀ n, Hist M n → X) (mRule : ∀ n, Hist M n → Fin M)
    (n : ℕ) (ω : Ω) (x : X) (m : Fin M) :
    0 ≤ cmokgExpAt ρ f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω x m := by
  rw [cmokgExpAt_def]
  exact cmokgExpOf_nonneg ρ (continuous_postMean hμ₀ hK₀ σ xRule mRule n _)
    (continuous_postCov hK₀ σ xRule mRule n _) σ c hc x m

end StageNBasicNonneg

end Papers.arxiv_2302_01310
