module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T Helin, N Hyvönen, J Maaninen, J-P Puska,
   "Bayesian design of measurements for magnetorelaxometry imaging *", arXiv:2305.19940,
   https://arxiv.org/abs/2305.19940, DOI: https://doi.org/10.1088/1361-6420/ad07fd. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19940.CircularGeometry
public import Papers.arxiv_2305_19940.LaggedDiffusivity
public import Papers.arxiv_2305_19940.WolfeNewton

import PaperLib.Analysis.Matrix.LogDet
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Bayesian Expected Utility, Sequential MRXI Targets, and Edge-Promoting Sequential Design

Formalization under standard Lean axioms of Sections 1.2, 4.1, and 5 (`\label{sec:opti}`,
Algorithm 4
`\label{alg:basic_optimization}`) of Helin, Hyvönen, Maaninen, and Puska, *Bayesian design of
measurements for magnetorelaxometry imaging* (`arXiv:2305.19940`), together with the unified
cross-paper intended-domain joint non-vacuity theorem.

## Main declarations

* **Section 1.2**:
  `bayesianExpectedUtility`,
  `IsBayesianOptimalDesign`,
  `bayesianExpectedUtility_neg_quadLoss_eq`,
  `isBayesianOptimalDesign_neg_quadLoss_iff`,
  `integral_llr_multivariateGaussian_eq_toReal_klDiv`,
  `bayesianExpectedUtility_llr_eq`,
  `isBayesianOptimalDesign_llr_iff`.
* **Section 4.1**:
  `mrxiSeqPostCov`,
  `mrxiSeqPsiA`,
  `mrxiSeqTildePsiA`,
  `mrxiSeqPsiD`,
  `mrxiSimPostCov`,
  `mrxiSimPsiA`,
  `mrxiSimTildePsiA`,
  `mrxiSimPsiD`,
  `mrxiSeqCircularPostCov`,
  `posDef_mrxiSeqPostCov`,
  `mrxiSeqPostCov_le_prev`,
  `contDiff_mrxiSeqCircularPostCov`,
  `contDiff_mrxiSeqPsiA_circular`,
  `contDiff_mrxiSeqPsiD_circular`,
  `mrxiSeqCircularPostCov_add_two_pi_single`,
  `mrxiSeqCircularPostCov_orient_add_pi`,
  `bddBelow_range_mrxiSeqPsiA_circular`,
  `bddBelow_range_mrxiSeqPsiD_circular`,
  `hasDerivAt_bayesAOptCriterion_line`,
  `hasDerivAt_bayesDOptCriterion_line`.
* **Section 5 (Algorithm 4 `\label{alg:basic_optimization}`)**:
  `exhaustiveGridPoint`,
  `exhaustiveGridPoint_mem_periodicDesignCube`,
  `exhaustiveGridSearch`,
  `exhaustiveGridSearch_le`,
  `DesignSolver`,
  `OptimalityMode`,
  `laggedDiffStopCount`,
  `laggedDiffStopIter`,
  `laggedDiffStopCov`,
  `edgePromotingSequentialDesign`,
  `posDef_edgePromotingSequentialDesign_initCov`,
  `posDef_edgePromotingSequentialDesign_cov`,
  `edgePromotingSequentialDesign_inner_spec`,
  `edgePromotingSequentialDesign_exhaustive_min`.
* **Cross-paper witness**:
  `mrxi_joint_intended_domain_nonvacuity`.

## Source correspondence

Corresponds to `mrxi_opt.tex`:
* Section 1.2 (`\label{eq:OED_task}`, lines 101–115): `bayesianExpectedUtility`,
  `IsBayesianOptimalDesign`, `bayesianExpectedUtility_neg_quadLoss_eq`,
  `isBayesianOptimalDesign_neg_quadLoss_iff`, `bayesianExpectedUtility_llr_eq`,
  `isBayesianOptimalDesign_llr_iff`.
* Section 4.1 (`\label{ssec:A_optimality}`, lines 328–363): `mrxiSeqPostCov`, `mrxiSeqPsiA`,
  `mrxiSeqTildePsiA`, `mrxiSeqPsiD`, `mrxiSimPostCov`, `mrxiSimPsiA`, `mrxiSimTildePsiA`,
  `mrxiSimPsiD`, `mrxiSeqCircularPostCov`, `hasDerivAt_bayesAOptCriterion_line`,
  `hasDerivAt_bayesDOptCriterion_line`.
* Section 5 (`\label{sec:opti}`, lines 438–483) and Section 6
  (lines 484–510): `exhaustiveGridPoint`, `exhaustiveGridSearch`, `DesignSolver`,
  `OptimalityMode`, `laggedDiffStopCount`, `laggedDiffStopIter`, `laggedDiffStopCov`,
  `edgePromotingSequentialDesign`, `posDef_edgePromotingSequentialDesign_cov`,
  `edgePromotingSequentialDesign_inner_spec`, `edgePromotingSequentialDesign_exhaustive_min`,
  `mrxi_joint_intended_domain_nonvacuity`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_19940

open Electromagnetism Filter MeasureTheory Matrix Optimization ProbabilityTheory Real Set
  TopologicalSpace TauCeti TauCeti.Probability
open scoped BigOperators Distributions ENNReal InnerProductSpace MatrixOrder NNReal
  RealInnerProductSpace Topology

/-! ### 1. Section 1.2: General Bayesian Expected Utility -/

section GeneralBayesianOED
/-- General iterated Bayesian expected utility functional:
$$\mathbb{E}_{u,y}[U(p; u, y)] = \int_{\mathcal{Y}} \int_{\mathcal{U}}
  U(p; u, y)\, \pi(u \mid p, y)\, \pi(y \mid p)\, \mathrm{d}u\, \mathrm{d}y.$$ -/
noncomputable def bayesianExpectedUtility {p_ty Y_ty U_ty : Type*}
    [MeasurableSpace Y_ty] [MeasurableSpace U_ty]
    (π_marg : p_ty → Measure Y_ty) (π_post : p_ty → Y_ty → Measure U_ty)
    (U : p_ty → U_ty → Y_ty → ℝ) (p : p_ty) : ℝ :=
  ∫ y, (∫ u, U p u y ∂(π_post p y)) ∂(π_marg p)
lemma bayesianExpectedUtility_def {p_ty Y_ty U_ty : Type*}
    [MeasurableSpace Y_ty] [MeasurableSpace U_ty]
    (π_marg : p_ty → Measure Y_ty) (π_post : p_ty → Y_ty → Measure U_ty)
    (U : p_ty → U_ty → Y_ty → ℝ) (p : p_ty) :
    bayesianExpectedUtility π_marg π_post U p =
      ∫ y, (∫ u, U p u y ∂(π_post p y)) ∂(π_marg p) := rfl
/-- Bayesian optimal design predicate: `p_star` maximizes
`bayesianExpectedUtility π_marg π_post U` over the design set `S`. -/
def IsBayesianOptimalDesign {p_ty Y_ty U_ty : Type*}
    [MeasurableSpace Y_ty] [MeasurableSpace U_ty]
    (S : Set p_ty) (π_marg : p_ty → Measure Y_ty) (π_post : p_ty → Y_ty → Measure U_ty)
    (U : p_ty → U_ty → Y_ty → ℝ) (p_star : p_ty) : Prop :=
  IsMaxOn (bayesianExpectedUtility π_marg π_post U) S p_star
lemma isBayesianOptimalDesign_def {p_ty Y_ty U_ty : Type*}
    [MeasurableSpace Y_ty] [MeasurableSpace U_ty]
    (S : Set p_ty) (π_marg : p_ty → Measure Y_ty) (π_post : p_ty → Y_ty → Measure U_ty)
    (U : p_ty → U_ty → Y_ty → ℝ) (p_star : p_ty) :
    IsBayesianOptimalDesign S π_marg π_post U p_star =
      IsMaxOn (bayesianExpectedUtility π_marg π_post U) S p_star := rfl
@[simp, grind =] lemma isBayesianOptimalDesign_iff {p_ty Y_ty U_ty : Type*}
    [MeasurableSpace Y_ty] [MeasurableSpace U_ty]
    (S : Set p_ty) (π_marg : p_ty → Measure Y_ty) (π_post : p_ty → Y_ty → Measure U_ty)
    (U : p_ty → U_ty → Y_ty → ℝ) (p_star : p_ty) :
    IsBayesianOptimalDesign S π_marg π_post U p_star ↔
      IsMaxOn (bayesianExpectedUtility π_marg π_post U) S p_star := Iff.rfl

section LinearGaussianSpecialization
variable {p_ty nw nx ny : Type*} [Fintype nw] [Fintype nx] [DecidableEq nx]
  [Fintype ny] [DecidableEq ny]

/-- For a fixed measurement vector `y`, the posterior expectation of the negative `A`-weighted
squared estimation error `-‖A (u - m)‖²` under `N(m, postCov)` equals
`-bayesAOptCriterion A postCov`. -/
theorem integral_neg_norm_sq_postMean_eq_neg_bayesAOptCriterion
    (A : Matrix nw nx ℝ) (m : EuclideanSpace ℝ nx) {postCov : Matrix nx nx ℝ}
    (hCov : postCov.PosSemidef) :
    ∫ u, -(‖A.toEuclideanLin (u - m)‖ ^ 2) ∂(multivariateGaussian m postCov) =
      -bayesAOptCriterion A postCov := by
  classical
  have hB_herm : (Aᵀ * A).IsHermitian := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    simpa only [Matrix.mul_one] using
      (Matrix.PosSemidef.one.conjTranspose_mul_mul_same A).isHermitian
  have hnorm_eq : ∀ u : EuclideanSpace ℝ nx,
      ‖A.toEuclideanLin (u - m)‖ ^ 2 = ⟪u - m, (Aᵀ * A).toEuclideanLin (u - m)⟫ := fun u ↦ by
    rw [← real_inner_self_eq_norm_sq, ← Matrix.conjTranspose_eq_transpose_of_trivial A]
    have h1 := Matrix.inner_toEuclideanLin_toEuclideanLin A (1 : Matrix nw nw ℝ) (u - m)
    simpa only [Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_one] using h1
  have hpos_int : ∫ u, ‖A.toEuclideanLin (u - m)‖ ^ 2 ∂(multivariateGaussian m postCov) =
      bayesAOptCriterion A postCov := by
    simp_rw [hnorm_eq]
    rw [InformationTheory.integral_inner_toEuclideanLin_sub_eq_trace_add
        IsGaussian.memLp_two_id hB_herm m,
      integral_id_multivariateGaussian, covMatrix_multivariateGaussian m hCov,
      sub_self, map_zero, inner_zero_right, add_zero, bayesAOptCriterion_def,
      Matrix.mul_assoc, Matrix.trace_mul_comm Aᵀ, Matrix.mul_assoc]
  rw [integral_neg, hpos_int]

/-- **Negative Weighted Quadratic Loss Specialization**: for linear-Gaussian observations
(`Γ₀.PosDef`, `Γₙ.PosDef`), `bayesianExpectedUtility` with utility `U p u y = -‖A (u - m_post(p,
y))‖²` equals `-bayesAOptCriterion A (bayesLinearPostCov Γ₀ (K p) Γₙ)`. -/
theorem bayesianExpectedUtility_neg_quadLoss_eq
    (A : Matrix nw nx ℝ) (m₀ : EuclideanSpace ℝ nx) {Γ₀ : Matrix nx nx ℝ}
    (K : p_ty → Matrix ny nx ℝ) {Γₙ : Matrix ny ny ℝ} (hΓ₀ : Γ₀.PosDef) (hΓₙ : Γₙ.PosDef)
    (p : p_ty) :
    bayesianExpectedUtility
        (fun q ↦ multivariateGaussian ((K q).toEuclideanLin m₀) (K q * Γ₀ * (K q)ᵀ + Γₙ))
        (fun q y ↦ multivariateGaussian (bayesLinearPostMeanEuclid m₀ Γ₀ (K q) Γₙ y)
          (bayesLinearPostCov Γ₀ (K q) Γₙ))
        (fun q u y ↦ -‖A.toEuclideanLin (u - bayesLinearPostMeanEuclid m₀ Γ₀ (K q) Γₙ y)‖ ^ 2) p =
      -bayesAOptCriterion A (bayesLinearPostCov Γ₀ (K p) Γₙ) := by
  rw [bayesianExpectedUtility_def]
  have hCov := posSemidef_bayesLinearPostCov (K p) hΓ₀.posSemidef hΓₙ
  simp_rw [fun y ↦ integral_neg_norm_sq_postMean_eq_neg_bayesAOptCriterion A
    (bayesLinearPostMeanEuclid m₀ Γ₀ (K p) Γₙ y) hCov]
  rw [integral_const, probReal_univ, one_smul]

/-- **Equivalence of Bayesian Optimal Design under Negative Quadratic Loss and $A$-Optimality**:
maximizing `bayesianExpectedUtility` for negative `A`-weighted squared posterior error over `S`
is equivalent to minimizing `p ↦ bayesAOptCriterion A (bayesLinearPostCov Γ₀ (K p) Γₙ)` over `S`.
-/
theorem isBayesianOptimalDesign_neg_quadLoss_iff
    (S : Set p_ty) (A : Matrix nw nx ℝ) (m₀ : EuclideanSpace ℝ nx) {Γ₀ : Matrix nx nx ℝ}
    (K : p_ty → Matrix ny nx ℝ) {Γₙ : Matrix ny ny ℝ} (hΓ₀ : Γ₀.PosDef) (hΓₙ : Γₙ.PosDef)
    (p_star : p_ty) :
    IsBayesianOptimalDesign S
        (fun q ↦ multivariateGaussian ((K q).toEuclideanLin m₀) (K q * Γ₀ * (K q)ᵀ + Γₙ))
        (fun q y ↦ multivariateGaussian (bayesLinearPostMeanEuclid m₀ Γ₀ (K q) Γₙ y)
          (bayesLinearPostCov Γ₀ (K q) Γₙ))
        (fun q u y ↦ -‖A.toEuclideanLin (u - bayesLinearPostMeanEuclid m₀ Γ₀ (K q) Γₙ y)‖ ^ 2)
        p_star ↔
      IsMinOn (fun q ↦ bayesAOptCriterion A (bayesLinearPostCov Γ₀ (K q) Γₙ)) S p_star := by
  rw [isBayesianOptimalDesign_iff]
  have hEq : bayesianExpectedUtility
        (fun q ↦ multivariateGaussian ((K q).toEuclideanLin m₀) (K q * Γ₀ * (K q)ᵀ + Γₙ))
        (fun q y ↦ multivariateGaussian (bayesLinearPostMeanEuclid m₀ Γ₀ (K q) Γₙ y)
          (bayesLinearPostCov Γ₀ (K q) Γₙ))
        (fun q u y ↦ -‖A.toEuclideanLin (u - bayesLinearPostMeanEuclid m₀ Γ₀ (K q) Γₙ y)‖ ^ 2) =
      fun q ↦ -bayesAOptCriterion A (bayesLinearPostCov Γ₀ (K q) Γₙ) :=
    funext fun q ↦ bayesianExpectedUtility_neg_quadLoss_eq A m₀ K hΓ₀ hΓₙ q
  rw [hEq, isMaxOn_iff, isMinOn_iff]
  constructor <;> intro h q hq <;> linarith [h q hq]

/-- For nondegenerate multivariate Gaussian laws (`S₁.PosDef`, `S₂.PosDef`), the posterior
integral of `MeasureTheory.llr` equals `(InformationTheory.klDiv ...).toReal`. -/
theorem integral_llr_multivariateGaussian_eq_toReal_klDiv
    (m₁ m₂ : EuclideanSpace ℝ nx) {S₁ S₂ : Matrix nx nx ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    ∫ u, MeasureTheory.llr (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) u
        ∂(multivariateGaussian m₁ S₁) =
      (InformationTheory.klDiv (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂)).toReal :=
  (InformationTheory.toReal_klDiv_of_measure_eq
    (InformationTheory.multivariateGaussian_absolutelyContinuous_multivariateGaussian m₁ m₂ hS₁ hS₂)
    (by simp)).symm

/-- **Expected KL Information Gain Specialization**: for linear-Gaussian observations
(`Γ₀.PosDef`, `Γₙ.PosDef`), `bayesianExpectedUtility` with utility `U p u y = llr (π_post p y)
(multivariateGaussian m₀ Γ₀) u` equals `bayesExpectedInfoGain Γ₀ (bayesLinearPostCov Γ₀ (K p)
Γₙ)`. -/
theorem bayesianExpectedUtility_llr_eq
    (m₀ : EuclideanSpace ℝ nx) {Γ₀ : Matrix nx nx ℝ}
    (K : p_ty → Matrix ny nx ℝ) {Γₙ : Matrix ny ny ℝ} (hΓ₀ : Γ₀.PosDef) (hΓₙ : Γₙ.PosDef)
    (p : p_ty) :
    bayesianExpectedUtility
        (fun q ↦ multivariateGaussian ((K q).toEuclideanLin m₀) (K q * Γ₀ * (K q)ᵀ + Γₙ))
        (fun q y ↦ multivariateGaussian (bayesLinearPostMeanEuclid m₀ Γ₀ (K q) Γₙ y)
          (bayesLinearPostCov Γ₀ (K q) Γₙ))
        (fun q u y ↦ MeasureTheory.llr
          (multivariateGaussian (bayesLinearPostMeanEuclid m₀ Γ₀ (K q) Γₙ y)
            (bayesLinearPostCov Γ₀ (K q) Γₙ))
          (multivariateGaussian m₀ Γ₀) u) p =
      bayesExpectedInfoGain Γ₀ (bayesLinearPostCov Γ₀ (K p) Γₙ) ∧
      bayesExpectedInfoGain Γ₀ (bayesLinearPostCov Γ₀ (K p) Γₙ) =
        2⁻¹ * (Real.log Γ₀.det - bayesDOptCriterion (bayesLinearPostCov Γ₀ (K p) Γₙ)) := by
  refine ⟨?_, bayesExpectedInfoGain_def Γ₀ _⟩
  rw [bayesianExpectedUtility_def]
  have hCov := posDef_bayesLinearPostCov (K p) hΓ₀ hΓₙ
  simp_rw [fun y ↦ integral_llr_multivariateGaussian_eq_toReal_klDiv
    (bayesLinearPostMeanEuclid m₀ Γ₀ (K p) Γₙ y) m₀ hCov hΓ₀]
  exact integral_toReal_klDiv_bayesLinearPost_eq_bayesExpectedInfoGain m₀ (K p) hΓ₀ hΓₙ

/-- **Equivalence of Bayesian Optimal Design under KL Information Gain and $D$-Optimality**:
maximizing `bayesianExpectedUtility` for the posterior-to-prior log-likelihood ratio over `S`
is equivalent to minimizing `p ↦ bayesDOptCriterion (bayesLinearPostCov Γ₀ (K p) Γₙ)` over `S`. -/
theorem isBayesianOptimalDesign_llr_iff
    (S : Set p_ty) (m₀ : EuclideanSpace ℝ nx) {Γ₀ : Matrix nx nx ℝ}
    (K : p_ty → Matrix ny nx ℝ) {Γₙ : Matrix ny ny ℝ} (hΓ₀ : Γ₀.PosDef) (hΓₙ : Γₙ.PosDef)
    (p_star : p_ty) :
    IsBayesianOptimalDesign S
        (fun q ↦ multivariateGaussian ((K q).toEuclideanLin m₀) (K q * Γ₀ * (K q)ᵀ + Γₙ))
        (fun q y ↦ multivariateGaussian (bayesLinearPostMeanEuclid m₀ Γ₀ (K q) Γₙ y)
          (bayesLinearPostCov Γ₀ (K q) Γₙ))
        (fun q u y ↦ MeasureTheory.llr
          (multivariateGaussian (bayesLinearPostMeanEuclid m₀ Γ₀ (K q) Γₙ y)
            (bayesLinearPostCov Γ₀ (K q) Γₙ))
          (multivariateGaussian m₀ Γ₀) u) p_star ↔
      IsMinOn (fun q ↦ bayesDOptCriterion (bayesLinearPostCov Γ₀ (K q) Γₙ)) S p_star := by
  rw [isBayesianOptimalDesign_iff]
  have hEq : bayesianExpectedUtility
        (fun q ↦ multivariateGaussian ((K q).toEuclideanLin m₀) (K q * Γ₀ * (K q)ᵀ + Γₙ))
        (fun q y ↦ multivariateGaussian (bayesLinearPostMeanEuclid m₀ Γ₀ (K q) Γₙ y)
          (bayesLinearPostCov Γ₀ (K q) Γₙ))
        (fun q u y ↦ MeasureTheory.llr
          (multivariateGaussian (bayesLinearPostMeanEuclid m₀ Γ₀ (K q) Γₙ y)
            (bayesLinearPostCov Γ₀ (K q) Γₙ))
          (multivariateGaussian m₀ Γ₀) u) =
      fun q ↦ 2⁻¹ * (Real.log Γ₀.det - bayesDOptCriterion (bayesLinearPostCov Γ₀ (K q) Γₙ)) :=
    funext fun q ↦ (bayesianExpectedUtility_llr_eq m₀ K hΓ₀ hΓₙ q).1.trans
      (bayesianExpectedUtility_llr_eq m₀ K hΓ₀ hΓₙ q).2
  rw [hEq, isMaxOn_iff, isMinOn_iff]
  constructor <;> intro h q hq <;> linarith [h q hq]

end LinearGaussianSpecialization

end GeneralBayesianOED

/-! ### 2. Section 4.1: Simultaneous vs. Sequential MRXI Targets and First-Order Derivatives -/

section Section41TargetsAndCalculus

section TargetDefinitions
variable {d Nc Ns k : ℕ}
/-- One-step sequential posterior covariance matrix. -/
noncomputable def mrxiSeqPostCov (ω : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin d))
    (s σ : Fin Ns → EuclideanSpace ℝ (Fin d)) (Γ_prev : Matrix (Fin Nc) (Fin Nc) ℝ)
    (Γ_noise : Matrix (Fin Ns) (Fin Ns) ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : Matrix (Fin Nc) (Fin Nc) ℝ :=
  bayesLinearPostCov Γ_prev (mrxiSingleMatrix ω x s σ p) Γ_noise
lemma mrxiSeqPostCov_def (ω : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin d))
    (s σ : Fin Ns → EuclideanSpace ℝ (Fin d)) (Γ_prev : Matrix (Fin Nc) (Fin Nc) ℝ)
    (Γ_noise : Matrix (Fin Ns) (Fin Ns) ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    mrxiSeqPostCov ω x s σ Γ_prev Γ_noise p =
      bayesLinearPostCov Γ_prev (mrxiSingleMatrix ω x s σ p) Γ_noise := rfl
/-- One-step sequential $A$-optimality target. -/
noncomputable def mrxiSeqPsiA {nw : Type*} [Fintype nw] (A : Matrix nw (Fin Nc) ℝ)
    (ω : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin d)) (s σ : Fin Ns → EuclideanSpace ℝ (Fin d))
    (Γ_prev : Matrix (Fin Nc) (Fin Nc) ℝ) (Γ_noise : Matrix (Fin Ns) (Fin Ns) ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  bayesAOptCriterion A (mrxiSeqPostCov ω x s σ Γ_prev Γ_noise p)
lemma mrxiSeqPsiA_def {nw : Type*} [Fintype nw] (A : Matrix nw (Fin Nc) ℝ)
    (ω : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin d)) (s σ : Fin Ns → EuclideanSpace ℝ (Fin d))
    (Γ_prev : Matrix (Fin Nc) (Fin Nc) ℝ) (Γ_noise : Matrix (Fin Ns) (Fin Ns) ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    mrxiSeqPsiA A ω x s σ Γ_prev Γ_noise p =
      bayesAOptCriterion A (mrxiSeqPostCov ω x s σ Γ_prev Γ_noise p) := rfl
/-- One-step sequential ROI expected $L^2$-error target. -/
noncomputable def mrxiSeqTildePsiA (Ω : Set (EuclideanSpace ℝ (Fin 2))) (R : Set (Fin Nc))
    (ω : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin 2)) (s σ : Fin Ns → EuclideanSpace ℝ (Fin 2))
    (Γ_prev : Matrix (Fin Nc) (Fin Nc) ℝ) (Γ_noise : Matrix (Fin Ns) (Fin Ns) ℝ)
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  expectedL2ROIError Ω R (mrxiSeqPostCov ω x s σ Γ_prev Γ_noise p)
lemma mrxiSeqTildePsiA_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) (R : Set (Fin Nc))
    (ω : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin 2)) (s σ : Fin Ns → EuclideanSpace ℝ (Fin 2))
    (Γ_prev : Matrix (Fin Nc) (Fin Nc) ℝ) (Γ_noise : Matrix (Fin Ns) (Fin Ns) ℝ)
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    mrxiSeqTildePsiA Ω R ω x s σ Γ_prev Γ_noise p =
      expectedL2ROIError Ω R (mrxiSeqPostCov ω x s σ Γ_prev Γ_noise p) := rfl
/-- One-step sequential $D$-optimality target. -/
noncomputable def mrxiSeqPsiD (ω : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin d))
    (s σ : Fin Ns → EuclideanSpace ℝ (Fin d)) (Γ_prev : Matrix (Fin Nc) (Fin Nc) ℝ)
    (Γ_noise : Matrix (Fin Ns) (Fin Ns) ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  bayesDOptCriterion (mrxiSeqPostCov ω x s σ Γ_prev Γ_noise p)
lemma mrxiSeqPsiD_def (ω : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin d))
    (s σ : Fin Ns → EuclideanSpace ℝ (Fin d)) (Γ_prev : Matrix (Fin Nc) (Fin Nc) ℝ)
    (Γ_noise : Matrix (Fin Ns) (Fin Ns) ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    mrxiSeqPsiD ω x s σ Γ_prev Γ_noise p =
      bayesDOptCriterion (mrxiSeqPostCov ω x s σ Γ_prev Γ_noise p) := rfl
/-- Simultaneous multi-activation posterior covariance matrix. -/
noncomputable def mrxiSimPostCov (ω : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin d))
    (s σ : Fin Ns → EuclideanSpace ℝ (Fin d)) (Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ)
    (Γ_noise : Fin k → Matrix (Fin Ns) (Fin Ns) ℝ)
    (p : Fin k → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin Nc) (Fin Nc) ℝ :=
  bayesLinearPostCov Γ₀ (mrxiStackedMatrix ω x s σ p) (blockDiagNoiseCov Γ_noise)
lemma mrxiSimPostCov_def (ω : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin d))
    (s σ : Fin Ns → EuclideanSpace ℝ (Fin d)) (Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ)
    (Γ_noise : Fin k → Matrix (Fin Ns) (Fin Ns) ℝ)
    (p : Fin k → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    mrxiSimPostCov ω x s σ Γ₀ Γ_noise p =
      bayesLinearPostCov Γ₀ (mrxiStackedMatrix ω x s σ p) (blockDiagNoiseCov Γ_noise) := rfl
/-- Simultaneous multi-activation $A$-optimality target. -/
noncomputable def mrxiSimPsiA {nw : Type*} [Fintype nw] (A : Matrix nw (Fin Nc) ℝ)
    (ω : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin d)) (s σ : Fin Ns → EuclideanSpace ℝ (Fin d))
    (Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ) (Γ_noise : Fin k → Matrix (Fin Ns) (Fin Ns) ℝ)
    (p : Fin k → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  bayesAOptCriterion A (mrxiSimPostCov ω x s σ Γ₀ Γ_noise p)
lemma mrxiSimPsiA_def {nw : Type*} [Fintype nw] (A : Matrix nw (Fin Nc) ℝ)
    (ω : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin d)) (s σ : Fin Ns → EuclideanSpace ℝ (Fin d))
    (Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ) (Γ_noise : Fin k → Matrix (Fin Ns) (Fin Ns) ℝ)
    (p : Fin k → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    mrxiSimPsiA A ω x s σ Γ₀ Γ_noise p =
      bayesAOptCriterion A (mrxiSimPostCov ω x s σ Γ₀ Γ_noise p) := rfl
/-- Simultaneous multi-activation ROI expected $L^2$-error target. -/
noncomputable def mrxiSimTildePsiA (Ω : Set (EuclideanSpace ℝ (Fin 2))) (R : Set (Fin Nc))
    (ω : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin 2)) (s σ : Fin Ns → EuclideanSpace ℝ (Fin 2))
    (Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ) (Γ_noise : Fin k → Matrix (Fin Ns) (Fin Ns) ℝ)
    (p : Fin k → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  expectedL2ROIError Ω R (mrxiSimPostCov ω x s σ Γ₀ Γ_noise p)
lemma mrxiSimTildePsiA_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) (R : Set (Fin Nc))
    (ω : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin 2)) (s σ : Fin Ns → EuclideanSpace ℝ (Fin 2))
    (Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ) (Γ_noise : Fin k → Matrix (Fin Ns) (Fin Ns) ℝ)
    (p : Fin k → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    mrxiSimTildePsiA Ω R ω x s σ Γ₀ Γ_noise p =
      expectedL2ROIError Ω R (mrxiSimPostCov ω x s σ Γ₀ Γ_noise p) := rfl
/-- Simultaneous multi-activation $D$-optimality target. -/
noncomputable def mrxiSimPsiD (ω : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin d))
    (s σ : Fin Ns → EuclideanSpace ℝ (Fin d)) (Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ)
    (Γ_noise : Fin k → Matrix (Fin Ns) (Fin Ns) ℝ)
    (p : Fin k → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  bayesDOptCriterion (mrxiSimPostCov ω x s σ Γ₀ Γ_noise p)
lemma mrxiSimPsiD_def (ω : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin d))
    (s σ : Fin Ns → EuclideanSpace ℝ (Fin d)) (Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ)
    (Γ_noise : Fin k → Matrix (Fin Ns) (Fin Ns) ℝ)
    (p : Fin k → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    mrxiSimPsiD ω x s σ Γ₀ Γ_noise p =
      bayesDOptCriterion (mrxiSimPostCov ω x s σ Γ₀ Γ_noise p) := rfl
/-- Positive definiteness of `mrxiSeqPostCov` when `Γ_prev.PosDef` and `Γ_noise.PosDef`. -/
theorem posDef_mrxiSeqPostCov (ω : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin d))
    (s σ : Fin Ns → EuclideanSpace ℝ (Fin d)) {Γ_prev : Matrix (Fin Nc) (Fin Nc) ℝ}
    {Γ_noise : Matrix (Fin Ns) (Fin Ns) ℝ} (hΓ_prev : Γ_prev.PosDef) (hΓ_noise : Γ_noise.PosDef)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (mrxiSeqPostCov ω x s σ Γ_prev Γ_noise p).PosDef :=
  mrxiSeqPostCov_def .. ▸ posDef_bayesLinearPostCov _ hΓ_prev hΓ_noise
/-- Loewner variance reduction `mrxiSeqPostCov ... ≤ Γ_prev` when `Γ_prev.PosSemidef` and
`Γ_noise.PosDef`. -/
theorem mrxiSeqPostCov_le_prev (ω : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin d))
    (s σ : Fin Ns → EuclideanSpace ℝ (Fin d)) {Γ_prev : Matrix (Fin Nc) (Fin Nc) ℝ}
    {Γ_noise : Matrix (Fin Ns) (Fin Ns) ℝ} (hΓ_prev : Γ_prev.PosSemidef)
    (hΓ_noise : Γ_noise.PosDef) (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    mrxiSeqPostCov ω x s σ Γ_prev Γ_noise p ≤ Γ_prev :=
  mrxiSeqPostCov_def .. ▸ bayesLinearPostCov_le_self _ hΓ_prev hΓ_noise
/-- Positive definiteness of `mrxiSimPostCov` when `Γ₀.PosDef` and `∀ j, (Γ_noise j).PosDef`. -/
theorem posDef_mrxiSimPostCov (ω : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin d))
    (s σ : Fin Ns → EuclideanSpace ℝ (Fin d)) {Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ}
    {Γ_noise : Fin k → Matrix (Fin Ns) (Fin Ns) ℝ} (hΓ₀ : Γ₀.PosDef)
    (hΓ_noise : ∀ j, (Γ_noise j).PosDef)
    (p : Fin k → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (mrxiSimPostCov ω x s σ Γ₀ Γ_noise p).PosDef :=
  mrxiSimPostCov_def .. ▸ posDef_bayesLinearPostCov _ hΓ₀ (posDef_blockDiagNoiseCov hΓ_noise)
end TargetDefinitions

section OneStepCircularProperties
variable {Nc Ns : ℕ}

/-- One-step circular angular parametrization of the sequential posterior covariance (`ξ ∈ ℝ²`)
with sensors `(s, σ)` and arbitrary noise covariance `Γ_noise`. -/
noncomputable def mrxiSeqCircularPostCov (ω ρ : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin 2))
    (s σ : Fin Ns → EuclideanSpace ℝ (Fin 2)) (Γ_prev : Matrix (Fin Nc) (Fin Nc) ℝ)
    (Γ_noise : Matrix (Fin Ns) (Fin Ns) ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin Nc) (Fin Nc) ℝ :=
  mrxiSeqPostCov ω x s σ Γ_prev Γ_noise (angularActivation ρ (ξ 0) (ξ 1))
lemma mrxiSeqCircularPostCov_def (ω ρ : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin 2))
    (s σ : Fin Ns → EuclideanSpace ℝ (Fin 2)) (Γ_prev : Matrix (Fin Nc) (Fin Nc) ℝ)
    (Γ_noise : Matrix (Fin Ns) (Fin Ns) ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    mrxiSeqCircularPostCov ω ρ x s σ Γ_prev Γ_noise ξ =
      mrxiSeqPostCov ω x s σ Γ_prev Γ_noise (angularActivation ρ (ξ 0) (ξ 1)) := rfl

private lemma contDiff_mrxiSingleMatrix_angular (ω : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    {x : Fin Nc → EuclideanSpace ℝ (Fin 2)} (hx : ∀ j, ‖x j‖ ≤ ρ)
    (s σ : Fin Ns → EuclideanSpace ℝ (Fin 2)) :
    let _ := Matrix.normedAddCommGroup (m := Fin Ns) (n := Fin Nc) (α := ℝ)
    let _ := Matrix.normedSpace (R := ℝ) (m := Fin Ns) (n := Fin Nc) (α := ℝ)
    ContDiff ℝ ⊤ (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      mrxiSingleMatrix ω x s σ (angularActivation ρ (ξ 0) (ξ 1))) := by
  let _ : NormedAddCommGroup (Matrix (Fin Ns) (Fin Nc) ℝ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℝ (Matrix (Fin Ns) (Fin Nc) ℝ) := Matrix.normedSpace
  have hang : ContDiff ℝ ⊤ (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      angularActivation ρ (ξ 0) (ξ 1)) := by
    have h0 : ContDiff ℝ ⊤ (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ξ 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have h1 : ContDiff ℝ ⊤ (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ξ 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    exact ((contDiff_unitCircleVec.comp h0).const_smul ((11 / 10 : ℝ) * ρ)).prodMk
      (contDiff_unitCircleVec.comp h1)
  rw [contDiff_iff_contDiffAt]; intro ξ
  have hsep : ∀ j : Fin Nc, (angularActivation ρ (ξ 0) (ξ 1)).1 ≠ x j := fun j heq ↦ by
    have hge := sub_norm_ge_tenth_of_norm_le hρ.le (ξ 0) (hx j)
    change (1 / 10 : ℝ) * ρ ≤ ‖(angularActivation ρ (ξ 0) (ξ 1)).1 - x j‖ at hge
    rw [heq, sub_self, norm_zero] at hge; linarith
  exact ContDiffAt.comp ξ
    (g := fun q ↦ mrxiSingleMatrix ω x s σ q)
    (f := fun ζ : EuclideanSpace ℝ (Fin 2) ↦ angularActivation ρ (ζ 0) (ζ 1))
    (contDiffAt_mrxiSingleMatrix ω x s σ hsep) hang.contDiffAt

/-- Global real-analytic (`ContDiff ℝ ⊤`, hence `C^∞`) smoothness of `mrxiSeqCircularPostCov` on
`EuclideanSpace ℝ (Fin 2)` when `Γ_prev.PosDef`, `Γ_noise.PosDef`, `0 < ρ`, and `∀ j, ‖x j‖ ≤
ρ`. -/
theorem contDiff_mrxiSeqCircularPostCov (ω : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    {x : Fin Nc → EuclideanSpace ℝ (Fin 2)} (hx : ∀ j, ‖x j‖ ≤ ρ)
    (s σ : Fin Ns → EuclideanSpace ℝ (Fin 2))
    {Γ_prev : Matrix (Fin Nc) (Fin Nc) ℝ} {Γ_noise : Matrix (Fin Ns) (Fin Ns) ℝ}
    (hΓ_prev : Γ_prev.PosDef) (hΓ_noise : Γ_noise.PosDef) :
    let _ := Matrix.normedAddCommGroup (m := Fin Nc) (n := Fin Nc) (α := ℝ)
    let _ := Matrix.normedSpace (R := ℝ) (m := Fin Nc) (n := Fin Nc) (α := ℝ)
    ContDiff ℝ ⊤ (mrxiSeqCircularPostCov ω ρ x s σ Γ_prev Γ_noise) := by
  let _ : NormedAddCommGroup (Matrix (Fin Nc) (Fin Nc) ℝ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℝ (Matrix (Fin Nc) (Fin Nc) ℝ) := Matrix.normedSpace
  rw [funext (mrxiSeqCircularPostCov_def ω ρ x s σ Γ_prev Γ_noise)]; simp only [mrxiSeqPostCov_def]
  exact contDiff_bayesLinearPostCov (contDiff_mrxiSingleMatrix_angular ω hρ hx s σ) hΓ_prev hΓ_noise
/-- Global real-analytic (`ContDiff ℝ ⊤`, hence `C^∞`) smoothness of the one-step circular
$A$-optimality objective. -/
theorem contDiff_mrxiSeqPsiA_circular {nw : Type*} [Fintype nw] (A : Matrix nw (Fin Nc) ℝ)
    (ω : ℝ) {ρ : ℝ} (hρ : 0 < ρ) {x : Fin Nc → EuclideanSpace ℝ (Fin 2)} (hx : ∀ j, ‖x j‖ ≤ ρ)
    (s σ : Fin Ns → EuclideanSpace ℝ (Fin 2))
    {Γ_prev : Matrix (Fin Nc) (Fin Nc) ℝ} {Γ_noise : Matrix (Fin Ns) (Fin Ns) ℝ}
    (hΓ_prev : Γ_prev.PosDef) (hΓ_noise : Γ_noise.PosDef) :
    ContDiff ℝ ⊤ (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      mrxiSeqPsiA A ω x s σ Γ_prev Γ_noise (angularActivation ρ (ξ 0) (ξ 1))) := by
  simp only [mrxiSeqPsiA_def, mrxiSeqPostCov_def]
  exact contDiff_bayesAOptCriterion_bayesLinearPostCov A
    (contDiff_mrxiSingleMatrix_angular ω hρ hx s σ) hΓ_prev hΓ_noise
/-- Global real-analytic (`ContDiff ℝ ⊤`, hence `C^∞`) smoothness of the one-step circular
$D$-optimality objective. -/
theorem contDiff_mrxiSeqPsiD_circular (ω : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    {x : Fin Nc → EuclideanSpace ℝ (Fin 2)} (hx : ∀ j, ‖x j‖ ≤ ρ)
    (s σ : Fin Ns → EuclideanSpace ℝ (Fin 2))
    {Γ_prev : Matrix (Fin Nc) (Fin Nc) ℝ} {Γ_noise : Matrix (Fin Ns) (Fin Ns) ℝ}
    (hΓ_prev : Γ_prev.PosDef) (hΓ_noise : Γ_noise.PosDef) :
    ContDiff ℝ ⊤ (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      mrxiSeqPsiD ω x s σ Γ_prev Γ_noise (angularActivation ρ (ξ 0) (ξ 1))) := by
  simp only [mrxiSeqPsiD_def, mrxiSeqPostCov_def]
  exact contDiff_bayesDOptCriterion_bayesLinearPostCov
    (contDiff_mrxiSingleMatrix_angular ω hρ hx s σ) hΓ_prev hΓ_noise
/-- Coordinatewise `2π`-periodicity of `mrxiSeqCircularPostCov`. -/
@[simp] theorem mrxiSeqCircularPostCov_add_two_pi_single (ω ρ : ℝ)
    (x : Fin Nc → EuclideanSpace ℝ (Fin 2)) (s σ : Fin Ns → EuclideanSpace ℝ (Fin 2))
    (Γ_prev : Matrix (Fin Nc) (Fin Nc) ℝ) (Γ_noise : Matrix (Fin Ns) (Fin Ns) ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2)) (l : Fin 2) :
    mrxiSeqCircularPostCov ω ρ x s σ Γ_prev Γ_noise
        (ξ + (2 * Real.pi) • EuclideanSpace.single l 1) =
      mrxiSeqCircularPostCov ω ρ x s σ Γ_prev Γ_noise ξ := by
  rw [mrxiSeqCircularPostCov_def, mrxiSeqCircularPostCov_def]; congr 1
  fin_cases l <;>
    simp [angularActivation_def, PiLp.add_apply, PiLp.smul_apply, unitCircleVec_add_two_pi]
/-- Orientation-reversal (`+ π` on angle `ξ 1`) invariance of `mrxiSeqCircularPostCov`. -/
@[simp] theorem mrxiSeqCircularPostCov_orient_add_pi (ω ρ : ℝ)
    (x : Fin Nc → EuclideanSpace ℝ (Fin 2)) (s σ : Fin Ns → EuclideanSpace ℝ (Fin 2))
    (Γ_prev : Matrix (Fin Nc) (Fin Nc) ℝ) (Γ_noise : Matrix (Fin Ns) (Fin Ns) ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    mrxiSeqCircularPostCov ω ρ x s σ Γ_prev Γ_noise
        (ξ + Real.pi • EuclideanSpace.single 1 1) =
      mrxiSeqCircularPostCov ω ρ x s σ Γ_prev Γ_noise ξ := by
  rw [mrxiSeqCircularPostCov_def, mrxiSeqCircularPostCov_def,
    mrxiSeqPostCov_def, mrxiSeqPostCov_def]
  let ξ' : EuclideanSpace ℝ (Fin 2) := ξ + Real.pi • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hact : angularActivation ρ (ξ' 0) (ξ' 1) =
      ((angularActivation ρ (ξ 0) (ξ 1)).1, -(angularActivation ρ (ξ 0) (ξ 1)).2) := by
    simp [ξ', angularActivation_def, PiLp.add_apply, PiLp.smul_apply, unitCircleVec_add_pi]
  change bayesLinearPostCov Γ_prev (mrxiSingleMatrix ω x s σ (angularActivation ρ (ξ' 0) (ξ' 1)))
      Γ_noise = _
  rw [hact, mrxiSingleMatrix_neg_right, bayesLinearPostCov_neg]
private noncomputable def wrapFin2 (ξ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun l ↦ Int.fract (ξ l / (2 * Real.pi)) * (2 * Real.pi)
private lemma wrapFin2_mem (ξ : EuclideanSpace ℝ (Fin 2)) : wrapFin2 ξ ∈ periodicDesignCube 1 := by
  rw [mem_periodicDesignCube_iff]; intro l
  refine ⟨mul_nonneg (Int.fract_nonneg _) (by positivity), ?_⟩
  calc Int.fract (ξ l / (2 * Real.pi)) * (2 * Real.pi)
      ≤ 1 * (2 * Real.pi) := mul_le_mul_of_nonneg_right (Int.fract_lt_one _).le (by positivity)
    _ = 2 * Real.pi := one_mul _
private lemma angularActivation_wrapFin2 (ρ : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    angularActivation ρ (wrapFin2 ξ 0) (wrapFin2 ξ 1) = angularActivation ρ (ξ 0) (ξ 1) := by
  have hcoord : ∀ l : Fin 2, unitCircleVec (wrapFin2 ξ l) = unitCircleVec (ξ l) := fun l ↦ by
    have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
    have hfr := Int.fract_add_floor (ξ l / (2 * Real.pi))
    have hmul : (Int.fract (ξ l / (2 * Real.pi)) + (⌊ξ l / (2 * Real.pi)⌋ : ℝ)) *
        (2 * Real.pi) = ξ l := by rw [hfr, div_mul_cancel₀ _ hpi]
    have heq : wrapFin2 ξ l = ξ l + ((-⌊ξ l / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi) := by
      change Int.fract (ξ l / (2 * Real.pi)) * (2 * Real.pi) = _; push_cast; linarith
    rw [heq, unitCircleVec_add_int_mul_two_pi]
  simp only [angularActivation_def, hcoord 0, hcoord 1]
/-- Global lower-boundedness of the one-step circular $A$-optimality objective. -/
theorem bddBelow_range_mrxiSeqPsiA_circular {nw : Type*} [Fintype nw] (A : Matrix nw (Fin Nc) ℝ)
    (ω ρ : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin 2)) (s σ : Fin Ns → EuclideanSpace ℝ (Fin 2))
    {Γ_prev : Matrix (Fin Nc) (Fin Nc) ℝ} {Γ_noise : Matrix (Fin Ns) (Fin Ns) ℝ}
    (hΓ_prev : Γ_prev.PosDef) (hΓ_noise : Γ_noise.PosDef) :
    BddBelow (Set.range fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      mrxiSeqPsiA A ω x s σ Γ_prev Γ_noise (angularActivation ρ (ξ 0) (ξ 1))) := by
  refine ⟨0, ?_⟩; rintro _ ⟨ξ, rfl⟩; dsimp only; rw [mrxiSeqPsiA_def]
  exact bayesAOptCriterion_nonneg A (posDef_mrxiSeqPostCov ω x s σ hΓ_prev hΓ_noise _).posSemidef
/-- Global lower-boundedness (via minimizer attainment on `[0, 2π]²`) of the one-step circular
$D$-optimality objective. -/
theorem bddBelow_range_mrxiSeqPsiD_circular (ω : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    {x : Fin Nc → EuclideanSpace ℝ (Fin 2)} (hx : ∀ j, ‖x j‖ ≤ ρ)
    (s σ : Fin Ns → EuclideanSpace ℝ (Fin 2))
    {Γ_prev : Matrix (Fin Nc) (Fin Nc) ℝ} {Γ_noise : Matrix (Fin Ns) (Fin Ns) ℝ}
    (hΓ_prev : Γ_prev.PosDef) (hΓ_noise : Γ_noise.PosDef) :
    BddBelow (Set.range fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      mrxiSeqPsiD ω x s σ Γ_prev Γ_noise (angularActivation ρ (ξ 0) (ξ 1))) := by
  have hcont := (contDiff_mrxiSeqPsiD_circular ω hρ hx s σ hΓ_prev hΓ_noise).continuous
  have hne : (periodicDesignCube 1).Nonempty := ⟨0, fun _ ↦ ⟨le_rfl, by positivity⟩⟩
  obtain ⟨ξ_opt, _, hmin⟩ := (isCompact_periodicDesignCube 1).exists_isMinOn hne hcont.continuousOn
  refine ⟨mrxiSeqPsiD ω x s σ Γ_prev Γ_noise (angularActivation ρ (ξ_opt 0) (ξ_opt 1)), ?_⟩
  rintro _ ⟨ξ, rfl⟩; dsimp only
  have hwrap : mrxiSeqPsiD ω x s σ Γ_prev Γ_noise (angularActivation ρ (wrapFin2 ξ 0)
      (wrapFin2 ξ 1)) =
      mrxiSeqPsiD ω x s σ Γ_prev Γ_noise (angularActivation ρ (ξ 0) (ξ 1)) := by
    rw [angularActivation_wrapFin2]
  rw [← hwrap]; exact hmin (wrapFin2_mem ξ)
end OneStepCircularProperties

section FirstOrderMatrixDerivatives
open scoped Matrix.Norms.Operator

private lemma hasDerivAt_matrix_of_entries {m n : Type*} [Finite m] [Finite n]
    {A : ℝ → m → n → ℝ} {dA : m → n → ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun s ↦ A s i j) (dA i j) t) : HasDerivAt A dA t := by
  let _ := Fintype.ofFinite m; let _ := Fintype.ofFinite n
  rw [hasDerivAt_iff_hasFDerivAt]
  have hpi : HasFDerivAt A (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (dA i j)) t :=
    hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_pi.mpr fun j ↦ hasDerivAt_iff_hasFDerivAt.mp (h i j)
  convert hpi using 1; ext r; simp

private lemma hasDerivAt_matrix_inv_of_posDef {nx : Type*} [Fintype nx] [DecidableEq nx]
    {P : ℝ → Matrix nx nx ℝ} {dP : Matrix nx nx ℝ} {t : ℝ}
    (hP : HasDerivAt P dP t) (hpd : (P t).PosDef) :
    HasDerivAt (fun s ↦ (P s)⁻¹) (-(P t)⁻¹ * dP * (P t)⁻¹) t := by
  obtain ⟨u, hu⟩ := hpd.isUnit
  have hcomp := (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt_of_eq t hP hu
  have hinv_u : (↑u⁻¹ : Matrix nx nx ℝ) = (P t)⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hu, Ring.inverse_unit]
  have hval : (-ContinuousLinearMap.mulLeftRight ℝ (Matrix nx nx ℝ)
      (↑u⁻¹ : Matrix nx nx ℝ) (↑u⁻¹)) dP = -(P t)⁻¹ * dP * (P t)⁻¹ := by simp [hinv_u]
  rw [hval] at hcomp
  exact hcomp.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ Matrix.nonsing_inv_eq_ringInverse (P s))

private lemma hasDerivAt_precision_path {nx ny : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype ny] [DecidableEq ny] (Γ₀ : Matrix nx nx ℝ) (Γₙ : Matrix ny ny ℝ)
    {K : ℝ → Matrix ny nx ℝ} {dK : Matrix ny nx ℝ} {t : ℝ}
    (hK : ∀ i j, HasDerivAt (fun s ↦ K s i j) (dK i j) t) :
    HasDerivAt (fun s ↦ Γ₀⁻¹ + (K s)ᵀ * Γₙ⁻¹ * K s)
      (dKᵀ * Γₙ⁻¹ * K t + (K t)ᵀ * Γₙ⁻¹ * dK) t := by
  have hentries : ∀ a b : nx, HasDerivAt (fun s ↦ (Γ₀⁻¹ + (K s)ᵀ * Γₙ⁻¹ * K s) a b)
      ((dKᵀ * Γₙ⁻¹ * K t + (K t)ᵀ * Γₙ⁻¹ * dK) a b) t := fun a b ↦ by
    have hmul : ∀ i l : ny, HasDerivAt (fun s ↦ K s i a * Γₙ⁻¹ i l * K s l b)
        (dK i a * Γₙ⁻¹ i l * K t l b + K t i a * Γₙ⁻¹ i l * dK l b) t := fun i l ↦
      ((hK i a).mul_const (Γₙ⁻¹ i l)).mul (hK l b)
    have hsum : HasDerivAt (fun s ↦ Γ₀⁻¹ a b + ∑ l : ny, ∑ i : ny, K s i a * Γₙ⁻¹ i l * K s l b)
        (∑ l : ny, ∑ i : ny, (dK i a * Γₙ⁻¹ i l * K t l b + K t i a * Γₙ⁻¹ i l * dK l b)) t := by
      simpa only [zero_add] using (hasDerivAt_const t (Γ₀⁻¹ a b)).fun_add
        (HasDerivAt.fun_sum fun l _ ↦ HasDerivAt.fun_sum fun i _ ↦ hmul i l)
    refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    · simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
        Finset.sum_add_distrib]
  let toOp : (nx → nx → ℝ) →L[ℝ] Matrix nx nx ℝ :=
    { toLinearMap := (Matrix.ofLinearEquiv ℝ).toLinearMap
      cont := (continuous_id : Continuous (fun M : nx → nx → ℝ ↦ M)).matrixOf }
  exact toOp.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_matrix_of_entries
    (A := fun s a b ↦ (Γ₀⁻¹ + (K s)ᵀ * Γₙ⁻¹ * K s) a b)
    (dA := fun a b ↦ (dKᵀ * Γₙ⁻¹ * K t + (K t)ᵀ * Γₙ⁻¹ * dK) a b) hentries)

/-- **First-Order Directional Derivative of the $A$-Optimality Target**: along any entrywise
differentiable matrix path `s ↦ K(ξ + s • d)` with derivative `dK` at `t`, the directional
derivative of `s ↦ bayesAOptCriterion A (bayesLinearPostCov Γ₀ (K (ξ + s • d)) Γₙ)` equals
$-\mathrm{tr}(A \Sigma_{\mathrm{post}} (\mathrm{d}K^\top \Gamma_{\mathrm{n}}^{-1} K + K^\top
\Gamma_{\mathrm{n}}^{-1} \mathrm{d}K) \Sigma_{\mathrm{post}} A^\top) = -2\,\mathrm{tr}(A
\Sigma_{\mathrm{post}} K^\top \Gamma_{\mathrm{n}}^{-1} \mathrm{d}K \Sigma_{\mathrm{post}}
A^\top)$. -/
theorem hasDerivAt_bayesAOptCriterion_line {E nw nx ny : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype nw] [Fintype nx] [Fintype ny] [DecidableEq ny]
    (A : Matrix nw nx ℝ) {Γ₀ : Matrix nx nx ℝ} {Γₙ : Matrix ny ny ℝ}
    (hΓ₀ : Γ₀.PosDef) (hΓₙ : Γₙ.PosDef) (K : E → Matrix ny nx ℝ) (ξ d : E)
    {dK : Matrix ny nx ℝ} {t : ℝ}
    (hK : ∀ i j, HasDerivAt (fun s : ℝ ↦ K (ξ + s • d) i j) (dK i j) t) :
    let Kt := K (ξ + t • d)
    let postCov := bayesLinearPostCov Γ₀ Kt Γₙ
    let dPrec := dKᵀ * Γₙ⁻¹ * Kt + Ktᵀ * Γₙ⁻¹ * dK
    HasDerivAt
      (fun s : ℝ ↦ bayesAOptCriterion A (bayesLinearPostCov Γ₀ (K (ξ + s • d)) Γₙ))
      (-(A * postCov * dPrec * postCov * Aᵀ).trace) t ∧
      -(A * postCov * dPrec * postCov * Aᵀ).trace =
        -2 * (A * postCov * Ktᵀ * Γₙ⁻¹ * dK * postCov * Aᵀ).trace := by
  classical
  intro Kt postCov dPrec
  have hP_pos : (Γ₀⁻¹ + Ktᵀ * Γₙ⁻¹ * Kt).PosDef := by
    rw [← inv_bayesLinearPostCov_eq_precision Kt hΓ₀ hΓₙ]
    exact (posDef_bayesLinearPostCov Kt hΓ₀ hΓₙ).inv
  have hCov_eq : ∀ s : ℝ, bayesLinearPostCov Γ₀ (K (ξ + s • d)) Γₙ =
      (Γ₀⁻¹ + (K (ξ + s • d))ᵀ * Γₙ⁻¹ * K (ξ + s • d))⁻¹ :=
    fun s ↦ bayesLinearPostCov_eq_inv_precision (K (ξ + s • d)) hΓ₀ hΓₙ
  have hCov_inv := hasDerivAt_matrix_inv_of_posDef (hasDerivAt_precision_path Γ₀ Γₙ hK) hP_pos
  rw [(hCov_eq t).symm] at hCov_inv
  let L : Matrix nx nx ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ (A * M * Aᵀ).trace
      map_add' := fun M₁ M₂ ↦ by simp [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun r M ↦ by simp [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul]
      cont :=
        ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_trace }
  have hLcomp := (L.hasFDerivAt.comp_hasDerivAt t hCov_inv).congr_deriv (by
    change (A * (-postCov * dPrec * postCov) * Aᵀ).trace =
      -(A * postCov * dPrec * postCov * Aᵀ).trace
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_assoc])
  refine ⟨hLcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
    change bayesAOptCriterion A (bayesLinearPostCov Γ₀ (K (ξ + s • d)) Γₙ) =
      (A * (Γ₀⁻¹ + (K (ξ + s • d))ᵀ * Γₙ⁻¹ * K (ξ + s • d))⁻¹ * Aᵀ).trace
    rw [bayesAOptCriterion_def, hCov_eq s]), ?_⟩
  have hCov_symm : postCovᵀ = postCov :=
    (isSymm_bayesLinearPostCov Kt hΓ₀.isHermitian.isSymm hΓₙ.isHermitian.isSymm).eq
  have hΓn_inv_symm : Γₙ⁻¹ᵀ = Γₙ⁻¹ := hΓₙ.inv.isHermitian.isSymm.eq
  have htr_symm : (A * postCov * (dKᵀ * Γₙ⁻¹ * Kt) * postCov * Aᵀ).trace =
      (A * postCov * (Ktᵀ * Γₙ⁻¹ * dK) * postCov * Aᵀ).trace := by
    rw [← Matrix.trace_transpose (A * postCov * (dKᵀ * Γₙ⁻¹ * Kt) * postCov * Aᵀ)]; congr 1
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hCov_symm, hΓn_inv_symm,
      Matrix.mul_assoc]
  have hsplit : (A * postCov * dPrec * postCov * Aᵀ).trace =
      (A * postCov * (dKᵀ * Γₙ⁻¹ * Kt) * postCov * Aᵀ).trace +
        (A * postCov * (Ktᵀ * Γₙ⁻¹ * dK) * postCov * Aᵀ).trace := by
    dsimp only [dPrec]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
  rw [hsplit, htr_symm]; simp only [Matrix.mul_assoc]; ring

/-- **First-Order Directional Derivative of the $D$-Optimality Target**: along any entrywise
differentiable matrix path `s ↦ K(ξ + s • d)` with derivative `dK` at `t`, the directional
derivative of `s ↦ bayesDOptCriterion (bayesLinearPostCov Γ₀ (K (ξ + s • d)) Γₙ)` equals
$-\mathrm{tr}(\Sigma_{\mathrm{post}} (\mathrm{d}K^\top \Gamma_{\mathrm{n}}^{-1} K + K^\top
\Gamma_{\mathrm{n}}^{-1} \mathrm{d}K)) = -2\,\mathrm{tr}(\Sigma_{\mathrm{post}} K^\top
\Gamma_{\mathrm{n}}^{-1} \mathrm{d}K)$. -/
theorem hasDerivAt_bayesDOptCriterion_line {E nx ny : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype nx] [DecidableEq nx]
    [Fintype ny] [DecidableEq ny] {Γ₀ : Matrix nx nx ℝ} {Γₙ : Matrix ny ny ℝ}
    (hΓ₀ : Γ₀.PosDef) (hΓₙ : Γₙ.PosDef) (K : E → Matrix ny nx ℝ) (ξ d : E)
    {dK : Matrix ny nx ℝ} {t : ℝ}
    (hK : ∀ i j, HasDerivAt (fun s : ℝ ↦ K (ξ + s • d) i j) (dK i j) t) :
    let Kt := K (ξ + t • d)
    let postCov := bayesLinearPostCov Γ₀ Kt Γₙ
    let dPrec := dKᵀ * Γₙ⁻¹ * Kt + Ktᵀ * Γₙ⁻¹ * dK
    HasDerivAt
      (fun s : ℝ ↦ bayesDOptCriterion (bayesLinearPostCov Γ₀ (K (ξ + s • d)) Γₙ))
      (-(postCov * dPrec).trace) t ∧
      -(postCov * dPrec).trace = -2 * (postCov * Ktᵀ * Γₙ⁻¹ * dK).trace := by
  intro Kt postCov dPrec
  have hP_pos : (Γ₀⁻¹ + Ktᵀ * Γₙ⁻¹ * Kt).PosDef := by
    rw [← inv_bayesLinearPostCov_eq_precision Kt hΓ₀ hΓₙ]
    exact (posDef_bayesLinearPostCov Kt hΓ₀ hΓₙ).inv
  have hlog_det := (Matrix.hasFDerivAt_log_det_of_posDef hP_pos).comp_hasDerivAt t
    (hasDerivAt_precision_path Γ₀ Γₙ hK)
  have hneg := hlog_det.neg.congr_deriv (by
    change -(((Γ₀⁻¹ + Ktᵀ * Γₙ⁻¹ * Kt)⁻¹ * dPrec).trace) = -(postCov * dPrec).trace
    rw [(bayesLinearPostCov_eq_inv_precision Kt hΓ₀ hΓₙ).symm])
  refine ⟨hneg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
    change bayesDOptCriterion (bayesLinearPostCov Γ₀ (K (ξ + s • d)) Γₙ) =
      -Real.log (Γ₀⁻¹ + (K (ξ + s • d))ᵀ * Γₙ⁻¹ * K (ξ + s • d)).det
    rw [bayesDOptCriterion_def, bayesLinearPostCov_eq_inv_precision (K (ξ + s • d)) hΓ₀ hΓₙ,
      Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv]), ?_⟩
  have hCov_symm : postCovᵀ = postCov :=
    (isSymm_bayesLinearPostCov Kt hΓ₀.isHermitian.isSymm hΓₙ.isHermitian.isSymm).eq
  have hΓn_inv_symm : Γₙ⁻¹ᵀ = Γₙ⁻¹ := hΓₙ.inv.isHermitian.isSymm.eq
  have htr_symm : (postCov * (dKᵀ * Γₙ⁻¹ * Kt)).trace = (postCov * (Ktᵀ * Γₙ⁻¹ * dK)).trace := by
    rw [← Matrix.trace_transpose (postCov * (dKᵀ * Γₙ⁻¹ * Kt))]
    have hT : (postCov * (dKᵀ * Γₙ⁻¹ * Kt))ᵀ = (Ktᵀ * Γₙ⁻¹ * dK) * postCov := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hCov_symm, hΓn_inv_symm,
        Matrix.mul_assoc]
    rw [hT, Matrix.trace_mul_comm]
  have hsplit : (postCov * dPrec).trace =
      (postCov * (dKᵀ * Γₙ⁻¹ * Kt)).trace + (postCov * (Ktᵀ * Γₙ⁻¹ * dK)).trace := by
    dsimp only [dPrec]; rw [Matrix.mul_add, Matrix.trace_add]
  rw [hsplit, htr_symm]; simp only [Matrix.mul_assoc]; ring
end FirstOrderMatrixDerivatives
end Section41TargetsAndCalculus

/-! ### 3. Section 5: Exhaustive Grid Search & Algorithm 4 -/

section Algorithm4EdgePromotingDesign
/-- Equidistant $M \times M$ grid point on $[0, 2\pi) \times [0, 2\pi)$ used for exhaustive
two-angle search in edge-promoting sequential design. -/
noncomputable def exhaustiveGridPoint (M : ℕ) (ij : Fin M × Fin M) : EuclideanSpace ℝ (Fin 2) :=
  !₂[2 * Real.pi * (ij.1 : ℝ) / M, 2 * Real.pi * (ij.2 : ℝ) / M]
lemma exhaustiveGridPoint_def (M : ℕ) (ij : Fin M × Fin M) :
    exhaustiveGridPoint M ij =
      !₂[2 * Real.pi * (ij.1 : ℝ) / M, 2 * Real.pi * (ij.2 : ℝ) / M] := rfl
@[simp, grind =] lemma exhaustiveGridPoint_apply_zero (M : ℕ) (ij : Fin M × Fin M) :
    exhaustiveGridPoint M ij 0 = 2 * Real.pi * (ij.1 : ℝ) / M := rfl
@[simp, grind =] lemma exhaustiveGridPoint_apply_one (M : ℕ) (ij : Fin M × Fin M) :
    exhaustiveGridPoint M ij 1 = 2 * Real.pi * (ij.2 : ℝ) / M := rfl
/-- Every point of the $M \times M$ equidistant grid (`[NeZero M]`) lies in
`periodicDesignCube 1` (in fact in $[0, 2\pi)^2$). -/
theorem exhaustiveGridPoint_mem_periodicDesignCube (M : ℕ) [NeZero M] (ij : Fin M × Fin M) :
    exhaustiveGridPoint M ij ∈ periodicDesignCube 1 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  rw [mem_periodicDesignCube_iff]; intro l; fin_cases l
  · change 2 * Real.pi * (ij.1 : ℝ) / M ∈ Set.Icc 0 (2 * Real.pi)
    refine ⟨by positivity, (div_le_iff₀ hM_pos).mpr ?_⟩
    have hlt : (ij.1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast ij.1.isLt.le
    nlinarith [Real.pi_pos]
  · change 2 * Real.pi * (ij.2 : ℝ) / M ∈ Set.Icc 0 (2 * Real.pi)
    refine ⟨by positivity, (div_le_iff₀ hM_pos).mpr ?_⟩
    have hlt : (ij.2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast ij.2.isLt.le
    nlinarith [Real.pi_pos]
/-- Exhaustive grid search minimizing `Ψ : EuclideanSpace ℝ (Fin 2) → ℝ` over the $M \times M$
equidistant grid on $[0, 2\pi) \times [0, 2\pi)$ (`[NeZero M]`). -/
noncomputable def exhaustiveGridSearch (M : ℕ) [NeZero M]
    (Ψ : EuclideanSpace ℝ (Fin 2) → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let hne : (Finset.univ : Finset (Fin M × Fin M)).Nonempty :=
    ⟨(⟨0, NeZero.pos M⟩, ⟨0, NeZero.pos M⟩), Finset.mem_univ _⟩
  exhaustiveGridPoint M (Classical.choose (Finset.exists_min_image Finset.univ
    (fun ij ↦ Ψ (exhaustiveGridPoint M ij)) hne))
/-- Global grid-optimality of `exhaustiveGridSearch M Ψ`: for every grid index `ij : Fin M × Fin
M`, `Ψ (exhaustiveGridSearch M Ψ) ≤ Ψ (exhaustiveGridPoint M ij)`. -/
theorem exhaustiveGridSearch_le (M : ℕ) [NeZero M] (Ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ij : Fin M × Fin M) :
    Ψ (exhaustiveGridSearch M Ψ) ≤ Ψ (exhaustiveGridPoint M ij) := by
  let hne : (Finset.univ : Finset (Fin M × Fin M)).Nonempty :=
    ⟨(⟨0, NeZero.pos M⟩, ⟨0, NeZero.pos M⟩), Finset.mem_univ _⟩
  exact (Classical.choose_spec (Finset.exists_min_image Finset.univ
    (fun kl ↦ Ψ (exhaustiveGridPoint M kl)) hne)).2 ij (Finset.mem_univ ij)
/-- Membership of `exhaustiveGridSearch M Ψ` in `periodicDesignCube 1`. -/
theorem exhaustiveGridSearch_mem_periodicDesignCube (M : ℕ) [NeZero M]
    (Ψ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    exhaustiveGridSearch M Ψ ∈ periodicDesignCube 1 :=
  exhaustiveGridPoint_mem_periodicDesignCube M _
/-- Inner design-optimization solver choice for edge-promoting sequential design. -/
inductive DesignSolver where
  /-- Normalized gradient descent with Wolfe bisection. -/
  | gradientDescent (ε : ℝ) (nGD nWolfe : ℕ) (β₁ β₂ lam₀ : ℝ)
  /-- Eigenvalue-modified Newton's method with Wolfe
  bisection. -/
  | newton (ε δ : ℝ) (nNewton nWolfe : ℕ) (β₁ β₂ lam₀ : ℝ)
  /-- $M \times M$ equidistant exhaustive grid search on $[0, 2\pi) \times [0, 2\pi)$. -/
  | exhaustive (M : ℕ) [NeZero M]
  /-- Deterministic reference design skipping numerical optimization (uses `ξ_init`). -/
  | reference
/-- Optimality criterion mode for edge-promoting sequential design. -/
inductive OptimalityMode (Nc : ℕ) where
  /-- Weighted $A$-optimality with weight matrix `A : Matrix (Fin Nc) (Fin Nc) ℝ`. -/
  | aOptimal (A : Matrix (Fin Nc) (Fin Nc) ℝ)
  /-- $D$-optimality minimizing `log det Σ(ξ)`. -/
  | dOptimal
/-- Dispatch a `DesignSolver` on a smooth 2D objective `Ψ` from initial guess `ξ_init`. -/
noncomputable def runDesignSolver (solver : DesignSolver)
    (Ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (ξ_init : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  match solver with
  | .gradientDescent ε nGD nWolfe β₁ β₂ lam₀ =>
      gradientDescentRun Ψ ε β₁ β₂ nWolfe lam₀ nGD ξ_init
  | .newton ε δ nNewton nWolfe β₁ β₂ lam₀ =>
      newtonMethodRun Ψ ε δ β₁ β₂ nWolfe lam₀ nNewton ξ_init
  | @DesignSolver.exhaustive M _ => exhaustiveGridSearch M Ψ
  | .reference => ξ_init
@[simp] lemma runDesignSolver_exhaustive (M : ℕ) [NeZero M] (Ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ξ_init : EuclideanSpace ℝ (Fin 2)) :
    runDesignSolver (.exhaustive M) Ψ ξ_init = exhaustiveGridSearch M Ψ := rfl
@[simp] lemma runDesignSolver_reference (Ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ξ_init : EuclideanSpace ℝ (Fin 2)) :
    runDesignSolver .reference Ψ ξ_init = ξ_init := rfl
/-- Evaluate the one-step sequential circular optimality target selected by `mode` (`A`- or
`D`-optimality) from the current covariance `Γ_prev`. -/
noncomputable def seqDesignObjective {Nc Ns : ℕ} (mode : OptimalityMode Nc)
    (ω ρ : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin 2))
    (s σ : Fin Ns → EuclideanSpace ℝ (Fin 2)) (Γ_prev : Matrix (Fin Nc) (Fin Nc) ℝ)
    (Γ_noise : Matrix (Fin Ns) (Fin Ns) ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  match mode with
  | .aOptimal A => mrxiSeqPsiA A ω x s σ Γ_prev Γ_noise (angularActivation ρ (ξ 0) (ξ 1))
  | .dOptimal => mrxiSeqPsiD ω x s σ Γ_prev Γ_noise (angularActivation ρ (ξ 0) (ξ 1))
lemma seqDesignObjective_def {Nc Ns : ℕ} (mode : OptimalityMode Nc)
    (ω ρ : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin 2))
    (s σ : Fin Ns → EuclideanSpace ℝ (Fin 2)) (Γ_prev : Matrix (Fin Nc) (Fin Nc) ℝ)
    (Γ_noise : Matrix (Fin Ns) (Fin Ns) ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    seqDesignObjective mode ω ρ x s σ Γ_prev Γ_noise ξ =
      match mode with
      | .aOptimal A => mrxiSeqPsiA A ω x s σ Γ_prev Γ_noise (angularActivation ρ (ξ 0) (ξ 1))
      | .dOptimal => mrxiSeqPsiD ω x s σ Γ_prev Γ_noise (angularActivation ρ (ξ 0) (ξ 1)) := rfl

section LaggedDiffStopping
variable {d Nc : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))} {m : Type*}
  [Fintype m] [DecidableEq m]
/-- First inner lagged-diffusivity iteration index `J ≥ 1` where $|\Phi(c^{(J-1)}) -
\Phi(c^{(J)})| / \Phi(c^{(J)}) \le \tau$, defaulting to `1` if no witness exists. -/
noncomputable def laggedDiffStopCount (T γ τ : ℝ) (φ : Fin Nc → TauCeti.W1p0 volume Omega 2)
    (K_stack : Matrix m (Fin Nc) ℝ) (Γ_noise_stack : Matrix m m ℝ) (y_stack : m → ℝ)
    (c_init : Fin Nc → ℝ) : ℕ := by
  classical
  exact if h : ∃ j : ℕ, 1 ≤ j ∧
      |smoothedTVPrior T φ (laggedDiffIter T γ φ K_stack Γ_noise_stack y_stack c_init (j - 1)) -
          smoothedTVPrior T φ (laggedDiffIter T γ φ K_stack Γ_noise_stack y_stack c_init j)| /
        smoothedTVPrior T φ (laggedDiffIter T γ φ K_stack Γ_noise_stack y_stack c_init j) ≤ τ
    then Nat.find h
    else 1
/-- Terminated inner lagged-diffusivity MAP iterate $\widehat{c}_k = \widehat{c}_k^{(J)}$. -/
noncomputable def laggedDiffStopIter (T γ τ : ℝ) (φ : Fin Nc → TauCeti.W1p0 volume Omega 2)
    (K_stack : Matrix m (Fin Nc) ℝ) (Γ_noise_stack : Matrix m m ℝ) (y_stack : m → ℝ)
    (c_init : Fin Nc → ℝ) : Fin Nc → ℝ :=
  laggedDiffIter T γ φ K_stack Γ_noise_stack y_stack c_init
    (laggedDiffStopCount T γ τ φ K_stack Γ_noise_stack y_stack c_init)
lemma laggedDiffStopIter_def (T γ τ : ℝ) (φ : Fin Nc → TauCeti.W1p0 volume Omega 2)
    (K_stack : Matrix m (Fin Nc) ℝ) (Γ_noise_stack : Matrix m m ℝ) (y_stack : m → ℝ)
    (c_init : Fin Nc → ℝ) :
    laggedDiffStopIter T γ τ φ K_stack Γ_noise_stack y_stack c_init =
      laggedDiffIter T γ φ K_stack Γ_noise_stack y_stack c_init
        (laggedDiffStopCount T γ τ φ K_stack Γ_noise_stack y_stack c_init) := rfl
/-- Terminated inner lagged-diffusivity approximate Gaussian posterior covariance
$\Gamma_k = \Gamma_k^{(J)}$ evaluated at the penultimate iterate $\widehat{c}_k^{(J-1)}$. -/
noncomputable def laggedDiffStopCov (T γ τ : ℝ) (φ : Fin Nc → TauCeti.W1p0 volume Omega 2)
    (K_stack : Matrix m (Fin Nc) ℝ) (Γ_noise_stack : Matrix m m ℝ) (y_stack : m → ℝ)
    (c_init : Fin Nc → ℝ) : Matrix (Fin Nc) (Fin Nc) ℝ :=
  laggedDiffApproxCov T γ φ K_stack Γ_noise_stack
    (laggedDiffIter T γ φ K_stack Γ_noise_stack y_stack c_init
      (laggedDiffStopCount T γ τ φ K_stack Γ_noise_stack y_stack c_init - 1))
lemma laggedDiffStopCov_def (T γ τ : ℝ) (φ : Fin Nc → TauCeti.W1p0 volume Omega 2)
    (K_stack : Matrix m (Fin Nc) ℝ) (Γ_noise_stack : Matrix m m ℝ) (y_stack : m → ℝ)
    (c_init : Fin Nc → ℝ) :
    laggedDiffStopCov T γ τ φ K_stack Γ_noise_stack y_stack c_init =
      laggedDiffApproxCov T γ φ K_stack Γ_noise_stack
        (laggedDiffIter T γ φ K_stack Γ_noise_stack y_stack c_init
          (laggedDiffStopCount T γ τ φ K_stack Γ_noise_stack y_stack c_init - 1)) := rfl
/-- Complete specification of `laggedDiffStopCount`, `laggedDiffStopIter`, and
`laggedDiffStopCov`: under `0 < T`, `0 < γ`, `0 < τ`, nonempty bounded $\Omega$,
`LinearIndependent ℝ φ`, and `Γ_noise_stack.PosDef`, the stopping index `J ≥ 1` satisfies `0 <
Φ(c^{(J)})`, `ΔΦ ≤ τ`, monotone TV-MAP decrease `J(c^{(J)}) ≤ J(c_init)`, and
`(laggedDiffStopCov ...).PosDef`. -/
theorem laggedDiffStop_spec {T γ τ : ℝ} (hT : 0 < T) (hγ : 0 < γ) (hτ : 0 < τ)
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {φ : Fin Nc → TauCeti.W1p0 volume Omega 2} (hli : LinearIndependent ℝ φ)
    (K_stack : Matrix m (Fin Nc) ℝ) {Γ_noise_stack : Matrix m m ℝ} (hΓ : Γ_noise_stack.PosDef)
    (y_stack : m → ℝ) (c_init : Fin Nc → ℝ) :
    let J := laggedDiffStopCount T γ τ φ K_stack Γ_noise_stack y_stack c_init
    let c_prev := laggedDiffIter T γ φ K_stack Γ_noise_stack y_stack c_init (J - 1)
    let c_end := laggedDiffStopIter T γ τ φ K_stack Γ_noise_stack y_stack c_init
    1 ≤ J ∧ 0 < smoothedTVPrior T φ c_end ∧
      |smoothedTVPrior T φ c_prev - smoothedTVPrior T φ c_end| / smoothedTVPrior T φ c_end ≤ τ ∧
      tvMapObjective T γ φ K_stack Γ_noise_stack y_stack c_end ≤
        tvMapObjective T γ φ K_stack Γ_noise_stack y_stack c_init ∧
      (laggedDiffStopCov T γ τ φ K_stack Γ_noise_stack y_stack c_init).PosDef := by
  classical
  intro J c_prev c_end
  have hex := exists_stopping_step_smoothedTVPrior hT hγ hτ hOmega_ne hOmega_bdd hli
    K_stack hΓ y_stack c_init
  have hJ_eq : J = Nat.find hex := dite_eq_left hex
  have hspec := Nat.find_spec hex; rw [← hJ_eq] at hspec
  have hmono : ∀ n : ℕ,
      tvMapObjective T γ φ K_stack Γ_noise_stack y_stack
          (laggedDiffIter T γ φ K_stack Γ_noise_stack y_stack c_init n) ≤
        tvMapObjective T γ φ K_stack Γ_noise_stack y_stack c_init := by
    intro n; induction n with
    | zero => exact le_rfl
    | succ k ih =>
      rw [laggedDiffIter_succ]
      exact (tvMapObjective_laggedDiffStep_le hT hγ hOmega_bdd hli K_stack hΓ y_stack _).trans ih
  exact ⟨hspec.1, smoothedTVPrior_pos hT hOmega_ne hOmega_bdd φ c_end, hspec.2, hmono J,
    posDef_laggedDiffApproxCov hT hγ hOmega_bdd hli K_stack hΓ c_prev⟩
end LaggedDiffStopping

section Algorithm4Recursion
variable {Nc Ns : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin 2))}

/-- **Edge-promoting sequential Bayesian design**. Initializes $\widehat{c}_0 = \mathbf{1}$ and
$\Gamma_0 = \Theta(\mathbf{1})^{-1}$ and iterates one-step optimal design selection (`solver`,
`mode`) interleaved with inner lagged-diffusivity MAP estimation and Gaussian posterior
covariance update. -/
noncomputable def edgePromotingSequentialDesign
    (solver : DesignSolver) (mode : OptimalityMode Nc)
    (T γ τ ω ρ : ℝ) (φ : Fin Nc → TauCeti.W1p0 volume Omega 2)
    (x : Fin Nc → EuclideanSpace ℝ (Fin 2)) (s σ : Fin Ns → EuclideanSpace ℝ (Fin 2))
    (Γ_noise : ℕ → Matrix (Fin Ns) (Fin Ns) ℝ)
    (measureData : ℕ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → Fin Ns → ℝ)
    (ξ_init : ℕ → EuclideanSpace ℝ (Fin 2)) :
    (N_a : ℕ) →
      (Fin Nc → ℝ) × Matrix (Fin Nc) (Fin Nc) ℝ ×
        (Fin N_a → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
        (Fin N_a → EuclideanSpace ℝ (Fin 2))
  | 0 =>
      let c₀ : Fin Nc → ℝ := fun _ ↦ 1
      (c₀, (laggedDiffMatrix T φ c₀)⁻¹, Fin.elim0, Fin.elim0)
  | k + 1 =>
      let prev := edgePromotingSequentialDesign solver mode T γ τ ω ρ φ x s σ Γ_noise
        measureData ξ_init k
      let Ψ_k := seqDesignObjective mode ω ρ x s σ prev.2.1 (Γ_noise k)
      let ξ_k := runDesignSolver solver Ψ_k (ξ_init k)
      let p_k := angularActivation ρ (ξ_k 0) (ξ_k 1)
      let p_all := Fin.snoc (α := fun _ ↦ _) prev.2.2.1 p_k
      let ξ_all := Fin.snoc (α := fun _ ↦ _) prev.2.2.2 ξ_k
      let K_stack := stackedObsMatrix (fun j : Fin (k + 1) ↦ mrxiSingleMatrix ω x s σ (p_all j))
      let Γ_noise_stack := blockDiagNoiseCov (fun j : Fin (k + 1) ↦ Γ_noise j.1)
      let y_stack := stackedObsVec (fun j : Fin (k + 1) ↦ measureData j.1 (p_all j))
      (laggedDiffStopIter T γ τ φ K_stack Γ_noise_stack y_stack prev.1,
        laggedDiffStopCov T γ τ φ K_stack Γ_noise_stack y_stack prev.1, p_all, ξ_all)

@[simp] lemma edgePromotingSequentialDesign_zero_fst
    (solver : DesignSolver) (mode : OptimalityMode Nc) (T γ τ ω ρ : ℝ)
    (φ : Fin Nc → TauCeti.W1p0 volume Omega 2) (x : Fin Nc → EuclideanSpace ℝ (Fin 2))
    (s σ : Fin Ns → EuclideanSpace ℝ (Fin 2)) (Γ_noise : ℕ → Matrix (Fin Ns) (Fin Ns) ℝ)
    (measureData : ℕ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → Fin Ns → ℝ)
    (ξ_init : ℕ → EuclideanSpace ℝ (Fin 2)) :
    (edgePromotingSequentialDesign solver mode T γ τ ω ρ φ x s σ Γ_noise
        measureData ξ_init 0).1 = fun _ ↦ 1 := rfl
@[simp] lemma edgePromotingSequentialDesign_zero_cov
    (solver : DesignSolver) (mode : OptimalityMode Nc) (T γ τ ω ρ : ℝ)
    (φ : Fin Nc → TauCeti.W1p0 volume Omega 2) (x : Fin Nc → EuclideanSpace ℝ (Fin 2))
    (s σ : Fin Ns → EuclideanSpace ℝ (Fin 2)) (Γ_noise : ℕ → Matrix (Fin Ns) (Fin Ns) ℝ)
    (measureData : ℕ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → Fin Ns → ℝ)
    (ξ_init : ℕ → EuclideanSpace ℝ (Fin 2)) :
    (edgePromotingSequentialDesign solver mode T γ τ ω ρ φ x s σ Γ_noise
        measureData ξ_init 0).2.1 = (laggedDiffMatrix T φ (fun _ ↦ 1))⁻¹ := rfl

/-- Initialization covariance $\Gamma_0 = \Theta(\mathbf{1})^{-1}$ of
`edgePromotingSequentialDesign` is strictly positive definite. -/
theorem posDef_edgePromotingSequentialDesign_initCov
    (solver : DesignSolver) (mode : OptimalityMode Nc) {T : ℝ} (hT : 0 < T) (γ τ ω ρ : ℝ)
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {φ : Fin Nc → TauCeti.W1p0 volume Omega 2} (hli : LinearIndependent ℝ φ)
    (x : Fin Nc → EuclideanSpace ℝ (Fin 2)) (s σ : Fin Ns → EuclideanSpace ℝ (Fin 2))
    (Γ_noise : ℕ → Matrix (Fin Ns) (Fin Ns) ℝ)
    (measureData : ℕ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → Fin Ns → ℝ)
    (ξ_init : ℕ → EuclideanSpace ℝ (Fin 2)) :
    (edgePromotingSequentialDesign solver mode T γ τ ω ρ φ x s σ Γ_noise
        measureData ξ_init 0).2.1.PosDef :=
  (posDef_laggedDiffMatrix hT hOmega_bdd hli (fun _ ↦ 1)).inv

/-- **Sequential Posterior Covariance Invariant**: at EVERY stage `k : ℕ`, the approximate
Gaussian posterior covariance `Γ_k` produced by `edgePromotingSequentialDesign` is strictly
positive definite. -/
theorem posDef_edgePromotingSequentialDesign_cov
    (solver : DesignSolver) (mode : OptimalityMode Nc) {T γ : ℝ} (hT : 0 < T) (hγ : 0 < γ)
    (τ ω ρ : ℝ) (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {φ : Fin Nc → TauCeti.W1p0 volume Omega 2} (hli : LinearIndependent ℝ φ)
    (x : Fin Nc → EuclideanSpace ℝ (Fin 2)) (s σ : Fin Ns → EuclideanSpace ℝ (Fin 2))
    {Γ_noise : ℕ → Matrix (Fin Ns) (Fin Ns) ℝ} (hΓ_noise : ∀ m, (Γ_noise m).PosDef)
    (measureData : ℕ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → Fin Ns → ℝ)
    (ξ_init : ℕ → EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    (edgePromotingSequentialDesign solver mode T γ τ ω ρ φ x s σ Γ_noise
        measureData ξ_init k).2.1.PosDef := by
  cases k with
  | zero =>
    exact posDef_edgePromotingSequentialDesign_initCov solver mode hT γ τ ω ρ hOmega_bdd hli x s σ
      Γ_noise measureData ξ_init
  | succ k =>
    exact posDef_laggedDiffApproxCov hT hγ hOmega_bdd hli _
      (posDef_blockDiagNoiseCov fun j : Fin (k + 1) ↦ hΓ_noise j.1) _

/-- **Inner Lagged-Diffusivity Convergence & Stopping Correctness**: at EVERY stage `k + 1 ≥ 1`,
the inner lagged-diffusivity loop terminates at `J ≥ 1` with `0 < smoothedTVPrior T φ ĉ_{k+1}`,
`ΔΦ ≤ τ`, monotone TV-MAP energy reduction, and positive-definite covariance `Γ_{k+1}`. -/
theorem edgePromotingSequentialDesign_inner_spec
    (solver : DesignSolver) (mode : OptimalityMode Nc) {T γ τ : ℝ} (hT : 0 < T) (hγ : 0 < γ)
    (hτ : 0 < τ) (ω ρ : ℝ) (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {φ : Fin Nc → TauCeti.W1p0 volume Omega 2} (hli : LinearIndependent ℝ φ)
    (x : Fin Nc → EuclideanSpace ℝ (Fin 2)) (s σ : Fin Ns → EuclideanSpace ℝ (Fin 2))
    {Γ_noise : ℕ → Matrix (Fin Ns) (Fin Ns) ℝ} (hΓ_noise : ∀ m, (Γ_noise m).PosDef)
    (measureData : ℕ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → Fin Ns → ℝ)
    (ξ_init : ℕ → EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    let prev := edgePromotingSequentialDesign solver mode T γ τ ω ρ φ x s σ Γ_noise
      measureData ξ_init k
    let curr := edgePromotingSequentialDesign solver mode T γ τ ω ρ φ x s σ Γ_noise
      measureData ξ_init (k + 1)
    let K_stack := stackedObsMatrix (fun j : Fin (k + 1) ↦ mrxiSingleMatrix ω x s σ (curr.2.2.1 j))
    let Γ_noise_stack := blockDiagNoiseCov (fun j : Fin (k + 1) ↦ Γ_noise j.1)
    let y_stack := stackedObsVec (fun j : Fin (k + 1) ↦ measureData j.1 (curr.2.2.1 j))
    let J := laggedDiffStopCount T γ τ φ K_stack Γ_noise_stack y_stack prev.1
    let c_penult := laggedDiffIter T γ φ K_stack Γ_noise_stack y_stack prev.1 (J - 1)
    1 ≤ J ∧ 0 < smoothedTVPrior T φ curr.1 ∧
      |smoothedTVPrior T φ c_penult - smoothedTVPrior T φ curr.1| /
        smoothedTVPrior T φ curr.1 ≤ τ ∧
      tvMapObjective T γ φ K_stack Γ_noise_stack y_stack curr.1 ≤
        tvMapObjective T γ φ K_stack Γ_noise_stack y_stack prev.1 ∧
      curr.2.1.PosDef :=
  laggedDiffStop_spec hT hγ hτ hOmega_ne hOmega_bdd hli _
    (posDef_blockDiagNoiseCov fun j : Fin (k + 1) ↦ hΓ_noise j.1) _ _

/-- **Exhaustive Grid Search Step Optimality**: when `solver = DesignSolver.exhaustive M`
(`[NeZero M]`), at every stage `k + 1 ≥ 1`, the chosen angular pair `ξ_k` lies in
`periodicDesignCube 1` and minimizes `seqDesignObjective` over all $M^2$ grid points. -/
theorem edgePromotingSequentialDesign_exhaustive_min
    (M : ℕ) [NeZero M] (mode : OptimalityMode Nc) (T γ τ ω ρ : ℝ)
    (φ : Fin Nc → TauCeti.W1p0 volume Omega 2) (x : Fin Nc → EuclideanSpace ℝ (Fin 2))
    (s σ : Fin Ns → EuclideanSpace ℝ (Fin 2)) (Γ_noise : ℕ → Matrix (Fin Ns) (Fin Ns) ℝ)
    (measureData : ℕ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → Fin Ns → ℝ)
    (ξ_init : ℕ → EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    let prev := edgePromotingSequentialDesign (.exhaustive M) mode T γ τ ω ρ φ x s σ Γ_noise
      measureData ξ_init k
    let curr := edgePromotingSequentialDesign (.exhaustive M) mode T γ τ ω ρ φ x s σ Γ_noise
      measureData ξ_init (k + 1)
    let ξ_chosen := curr.2.2.2 (Fin.last k)
    ξ_chosen ∈ periodicDesignCube 1 ∧
      ∀ ij : Fin M × Fin M,
        seqDesignObjective mode ω ρ x s σ prev.2.1 (Γ_noise k) ξ_chosen ≤
          seqDesignObjective mode ω ρ x s σ prev.2.1 (Γ_noise k) (exhaustiveGridPoint M ij) := by
  intro prev curr ξ_chosen
  have hξ : ξ_chosen =
      exhaustiveGridSearch M (seqDesignObjective mode ω ρ x s σ prev.2.1 (Γ_noise k)) := by
    change Fin.snoc (α := fun _ ↦ _) prev.2.2.2
      (runDesignSolver (.exhaustive M) (seqDesignObjective mode ω ρ x s σ prev.2.1 (Γ_noise k))
        (ξ_init k)) (Fin.last k) = _
    rw [Fin.snoc_last, runDesignSolver_exhaustive]
  rw [hξ]; exact ⟨exhaustiveGridSearch_mem_periodicDesignCube M _, exhaustiveGridSearch_le M _⟩

end Algorithm4Recursion

end Algorithm4EdgePromotingDesign

/-! ### 4. Unified Cross-Paper Intended-Domain Joint Non-Vacuity Theorem -/

section UnifiedIntendedDomainWitness

private lemma exists_disjoint_ball_testFunction_pair
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    {x₀ x₁ : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r)
    (hB₀ : Metric.ball x₀ r ⊆ (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hB₁ : Metric.ball x₁ r ⊆ (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hdisj : Disjoint (Metric.ball x₀ r) (Metric.ball x₁ r)) :
    ∃ φ : Fin 2 → TauCeti.W1p0 volume Omega 2, LinearIndependent ℝ φ := by
  obtain ⟨g₀, hs₀, hc₀, hcd₀, _, hval₀⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
      (Metric.isOpen_ball (x := x₀) (ε := r) |>.mem_nhds (Metric.mem_ball_self hr))
  obtain ⟨g₁, hs₁, hc₁, hcd₁, _, hval₁⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
      (Metric.isOpen_ball (x := x₁) (ε := r) |>.mem_nhds (Metric.mem_ball_self hr))
  let ψ₀ : 𝓓(Omega, ℝ) := ⟨g₀, hcd₀, hc₀, hs₀.trans hB₀⟩
  let ψ₁ : 𝓓(Omega, ℝ) := ⟨g₁, hcd₁, hc₁, hs₁.trans hB₁⟩
  let emb : 𝓓(Omega, ℝ) →ₗ[ℝ] TauCeti.W1p0 volume Omega 2 :=
    (TauCeti.W1p.ofTestFunctionₗ volume Omega 2).codRestrict _
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule
  have hemb_ker : LinearMap.ker emb = ⊥ := LinearMap.ker_eq_bot.mpr fun ψ₁ ψ₂ h ↦
    TauCeti.W1p.ofTestFunctionₗ_injective (mu := volume) (Omega := Omega) (p := 2)
      (congrArg Subtype.val h)
  have hgx₀_zero : g₁ x₀ = 0 := by
    by_contra hne
    exact Set.disjoint_left.mp hdisj (Metric.mem_ball_self hr)
      (hs₁ (subset_tsupport g₁ (Function.mem_support.mpr hne)))
  have hgx₁_zero : g₀ x₁ = 0 := by
    by_contra hne
    exact Set.disjoint_left.mp hdisj
      (hs₀ (subset_tsupport g₀ (Function.mem_support.mpr hne))) (Metric.mem_ball_self hr)
  have hli_test : LinearIndependent ℝ (![ψ₀, ψ₁] : Fin 2 → 𝓓(Omega, ℝ)) := by
    refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
    have hcomb : c 0 • ψ₀ + c 1 • ψ₁ = 0 := by simpa [Fin.sum_univ_two] using hc
    have hc0 : c 0 = 0 := by
      have heval := congrArg (fun q : 𝓓(Omega, ℝ) ↦ q x₀) hcomb
      change c 0 * g₀ x₀ + c 1 * g₁ x₀ = 0 at heval
      rw [hval₀, hgx₀_zero, mul_one, mul_zero, add_zero] at heval; exact heval
    have hc1 : c 1 = 0 := by
      have heval := congrArg (fun q : 𝓓(Omega, ℝ) ↦ q x₁) hcomb
      change c 0 * g₀ x₁ + c 1 * g₁ x₁ = 0 at heval
      rw [hgx₁_zero, hval₁, mul_zero, mul_one, zero_add] at heval; exact heval
    intro i; fin_cases i <;> assumption
  exact ⟨emb ∘ ![ψ₀, ψ₁], hli_test.map' emb hemb_ker⟩

/-- **Unified Intended-Domain Joint Non-Vacuity Theorem**: on a concrete two-dimensional
circular MRXI configuration — domain $\Omega = B(0, 1/2) \subset \mathbb{R}^2$, exterior sensor
annulus $D = B(0, 1) \setminus \overline{B}(0, 11/20)$, $N_s = 36$ equiangular inward sensors on
radius $1.1\rho$, $N_c = 2$ interior pixels $x_0 = (-1/5, 0)$ and $x_1 = (1/5, 0)$ with nonempty
proper `leftHalfDiskROI`, two disjointly supported $H^1_0(\Omega)$ FEM basis functions, Gaussian
RBF prior ($\gamma = 1, \ell = 3/20$), smoothed TV parameters $T = 10^{-6}, \gamma_{\mathrm{TV}}
= 10, \tau = 10^{-3}$, isotropic noise $\eta = 1/10$, weak-Wolfe parameters $\beta_1 = 10^{-10},
\beta_2 = 9/10$, and $100 \times 100$ exhaustive grid — all continuous, discretized, Gaussian,
TV lagged-diffusivity, and sequential optimal-design hypotheses and conclusions hold jointly. -/
theorem mrxi_joint_intended_domain_nonvacuity :
    let ρ : ℝ := 1 / 2
    let ω : ℝ := 1
    let Ns : ℕ := 36
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[-1 / 5, 0], !₂[1 / 5, 0]]
    let Omega : Opens (EuclideanSpace ℝ (Fin 2)) :=
      ⟨planarDiskDomain ρ, Metric.isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin 2)))⟩
    let D : Set (EuclideanSpace ℝ (Fin 2)) :=
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 \
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (11 / 20)
    let Γ_rbf : Matrix (Fin 2) (Fin 2) ℝ := gaussianRBFCov 1 (3 / 20) x
    let T : ℝ := (10 : ℝ) ^ (-6 : ℤ)
    let γ_tv : ℝ := 10
    let τ : ℝ := (10 : ℝ) ^ (-3 : ℤ)
    let η : ℝ := 1 / 10
    let β₁ : ℝ := (10 : ℝ) ^ (-10 : ℤ)
    let β₂ : ℝ := 9 / 10
    ∃ (hDm : MeasurableSet D) (hΩm : MeasurableSet (Omega : Set (EuclideanSpace ℝ (Fin 2))))
      (hDbdd : Bornology.IsBounded D)
      (hDisj : Disjoint (closure D) (closure (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
      (ha : (angularActivation ρ 0 0).1 ∉ closure (Omega : Set (EuclideanSpace ℝ (Fin 2))))
      (φ : Fin 2 → TauCeti.W1p0 volume Omega 2),
      -- (a) Continuous operator compactness and kernel reciprocity
      IsCompactOperator
        (mrxiIntegralOp (equiangularSensorDir Ns ⟨0, by omega⟩)
          (angularActivation ρ 0 0).1 (angularActivation ρ 0 0).2 hDm hΩm
          (memLp_mrxiKernel_of_isBounded _ _ _ hDm hΩm hDbdd
            (isBounded_planarDiskDomain ρ) hDisj ha)) ∧
      (∀ w y, mrxiKernel (equiangularSensorDir Ns ⟨0, by omega⟩)
          (angularActivation ρ 0 0).1 (angularActivation ρ 0 0).2 w y =
        mrxiKernel (angularActivation ρ 0 0).2 w (equiangularSensorDir Ns ⟨0, by omega⟩)
          (angularActivation ρ 0 0).1 y) ∧
      -- (b) Gaussian RBF prior, proper ROI, simultaneous circular A/D targets & Eq. (1.2) bridges
      Γ_rbf.PosDef ∧
      leftHalfDiskROI x = {0} ∧
      (leftHalfDiskROI x).Nonempty ∧
      leftHalfDiskROI x ≠ Set.univ ∧
      ContDiff ℝ ⊤ (fun ξ : EuclideanSpace ℝ (Fin (2 * 2)) ↦
        bayesAOptCriterion (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (circularPostCov Γ_rbf ω ρ x Ns η ξ)) ∧
      ContDiff ℝ ⊤ (fun ξ : EuclideanSpace ℝ (Fin (2 * 2)) ↦
        bayesAOptCriterion (roiDiagMatrix (leftHalfDiskROI x))
          (circularPostCov Γ_rbf ω ρ x Ns η ξ)) ∧
      ContDiff ℝ ⊤ (fun ξ : EuclideanSpace ℝ (Fin (2 * 2)) ↦
        bayesDOptCriterion (circularPostCov Γ_rbf ω ρ x Ns η ξ)) ∧
      (∀ (ξ : EuclideanSpace ℝ (Fin (2 * 2))) (l : Fin (2 * 2)),
        circularPostCov Γ_rbf ω ρ x Ns η (ξ + (2 * Real.pi) • EuclideanSpace.single l 1) =
          circularPostCov Γ_rbf ω ρ x Ns η ξ) ∧
      (∀ (ξ : EuclideanSpace ℝ (Fin (2 * 2))) (m : Fin 2),
        circularPostCov Γ_rbf ω ρ x Ns η
            (ξ + Real.pi • EuclideanSpace.single (angularOrientIdx m) 1) =
          circularPostCov Γ_rbf ω ρ x Ns η ξ) ∧
      (∃ ξ_A ∈ periodicDesignCube 2,
        IsMinOn (fun ξ ↦ bayesAOptCriterion (roiDiagMatrix (leftHalfDiskROI x))
          (circularPostCov Γ_rbf ω ρ x Ns η ξ)) Set.univ ξ_A) ∧
      (∃ ξ_D ∈ periodicDesignCube 2,
        IsMinOn (fun ξ ↦ bayesDOptCriterion (circularPostCov Γ_rbf ω ρ x Ns η ξ))
          Set.univ ξ_D) ∧
      (∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : EuclideanSpace ℝ (Fin (2 * 2))),
        let K := fun ζ : EuclideanSpace ℝ (Fin (2 * 2)) ↦ circularStackedMatrix ω ρ x Ns ζ
        let Γₙ := isotropicNoiseCov (Fin 2 × Fin Ns) η
        bayesianExpectedUtility
            (fun ζ ↦ multivariateGaussian ((K ζ).toEuclideanLin 0) (K ζ * Γ_rbf * (K ζ)ᵀ + Γₙ))
            (fun ζ y ↦ multivariateGaussian (bayesLinearPostMeanEuclid 0 Γ_rbf (K ζ) Γₙ y)
              (circularPostCov Γ_rbf ω ρ x Ns η ζ))
            (fun ζ u y ↦ -‖A.toEuclideanLin (u - bayesLinearPostMeanEuclid 0 Γ_rbf (K ζ) Γₙ y)‖ ^ 2)
            ξ =
          -bayesAOptCriterion A (circularPostCov Γ_rbf ω ρ x Ns η ξ)) ∧
      (∀ (ξ : EuclideanSpace ℝ (Fin (2 * 2))),
        let K := fun ζ : EuclideanSpace ℝ (Fin (2 * 2)) ↦ circularStackedMatrix ω ρ x Ns ζ
        let Γₙ := isotropicNoiseCov (Fin 2 × Fin Ns) η
        bayesianExpectedUtility
            (fun ζ ↦ multivariateGaussian ((K ζ).toEuclideanLin 0) (K ζ * Γ_rbf * (K ζ)ᵀ + Γₙ))
            (fun ζ y ↦ multivariateGaussian (bayesLinearPostMeanEuclid 0 Γ_rbf (K ζ) Γₙ y)
              (circularPostCov Γ_rbf ω ρ x Ns η ζ))
            (fun ζ u y ↦ MeasureTheory.llr
              (multivariateGaussian (bayesLinearPostMeanEuclid 0 Γ_rbf (K ζ) Γₙ y)
                (circularPostCov Γ_rbf ω ρ x Ns η ζ))
              (multivariateGaussian 0 Γ_rbf) u)
            ξ =
          bayesExpectedInfoGain Γ_rbf (circularPostCov Γ_rbf ω ρ x Ns η ξ)) ∧
      -- (c) Linearly independent H¹₀(Ω) FEM basis, positive TV prior, SPD lagged diffusivity,
      -- and Algorithm 4 correctness across exhaustive 100×100, Newton, and GD solvers
      LinearIndependent ℝ φ ∧
      (∀ c : Fin 2 → ℝ, (laggedDiffMatrix T φ c).PosDef ∧ 0 < smoothedTVPrior T φ c) ∧
      (∀ (solver : DesignSolver),
        solver ∈ ({DesignSolver.exhaustive 100,
          DesignSolver.newton ((10 : ℝ) ^ (-5 : ℤ)) ((10 : ℝ) ^ (-5 : ℤ)) 50 15 β₁ β₂ 1,
          DesignSolver.gradientDescent ((10 : ℝ) ^ (-5 : ℤ)) 50 15 β₁ β₂ 1} : Set DesignSolver) →
        ∀ (N_a : ℕ)
          (measureData : ℕ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → Fin Ns → ℝ)
          (ξ_init : ℕ → EuclideanSpace ℝ (Fin 2)),
          let s := equiangularSensorPos Ns ρ
          let σ := equiangularSensorDir Ns
          let Γ_n : ℕ → Matrix (Fin Ns) (Fin Ns) ℝ := fun _ ↦ isotropicNoiseCov (Fin Ns) η
          (edgePromotingSequentialDesign solver (.aOptimal 1) T γ_tv τ ω ρ φ x s σ Γ_n
              measureData ξ_init N_a).2.1.PosDef ∧
          ∀ k : ℕ,
            let prev := edgePromotingSequentialDesign solver (.aOptimal 1) T γ_tv τ ω ρ φ x s σ
              Γ_n measureData ξ_init k
            let curr := edgePromotingSequentialDesign solver (.aOptimal 1) T γ_tv τ ω ρ φ x s σ
              Γ_n measureData ξ_init (k + 1)
            let K_stack := stackedObsMatrix (fun j : Fin (k + 1) ↦
              mrxiSingleMatrix ω x s σ (curr.2.2.1 j))
            let Γ_n_stack := blockDiagNoiseCov (fun j : Fin (k + 1) ↦ Γ_n j.1)
            let y_stack := stackedObsVec (fun j : Fin (k + 1) ↦ measureData j.1 (curr.2.2.1 j))
            let J := laggedDiffStopCount T γ_tv τ φ K_stack Γ_n_stack y_stack prev.1
            1 ≤ J ∧
              |smoothedTVPrior T φ (laggedDiffIter T γ_tv φ K_stack Γ_n_stack y_stack prev.1
                  (J - 1)) - smoothedTVPrior T φ curr.1| / smoothedTVPrior T φ curr.1 ≤ τ) := by
  intro ρ ω Ns x Omega D Γ_rbf T γ_tv τ η β₁ β₂
  have hρ : (0 : ℝ) < ρ := by norm_num [ρ]
  have hη : (0 : ℝ) < η := by norm_num [η]
  have hT : (0 : ℝ) < T := by positivity
  have hγ_tv : (0 : ℝ) < γ_tv := by norm_num [γ_tv]
  have hτ : (0 : ℝ) < τ := by positivity
  have hDm : MeasurableSet D := measurableSet_ball.diff measurableSet_closedBall
  have hΩm : MeasurableSet (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
    measurableSet_planarDiskDomain ρ
  have hDbdd : Bornology.IsBounded D := Metric.isBounded_ball.subset Set.sdiff_subset
  have hΩne : (Omega : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := ⟨0, Metric.mem_ball_self hρ⟩
  have hΩbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
    isBounded_planarDiskDomain ρ
  have hDisj : Disjoint (closure D) (closure (Omega : Set (EuclideanSpace ℝ (Fin 2)))) := by
    rw [Set.disjoint_left]; intro w hwD hwΩ
    have hD_sub : D ⊆ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (11 / 20))ᶜ := fun z hz ↦ by
      simp only [Set.mem_compl_iff, Metric.mem_ball, not_lt]
      have hnot : ¬ dist z 0 ≤ 11 / 20 := by simpa only [Metric.mem_closedBall] using hz.2
      linarith
    have hw_ge : (11 / 20 : ℝ) ≤ ‖w‖ := by
      have hw_compl := closure_minimal hD_sub Metric.isOpen_ball.isClosed_compl hwD
      simpa only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hw_compl
    have hw_le : ‖w‖ ≤ ρ := (mem_closure_planarDiskDomain_iff hρ).mp hwΩ
    dsimp only [ρ] at hw_le; linarith
  have ha : (angularActivation ρ 0 0).1 ∉ closure (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
    measurementCircle_notMem_closure_planarDiskDomain hρ 0
  have hnorm_x : ∀ j : Fin 2, ‖x j‖ = 1 / 5 := fun j ↦ by
    have hsq : ‖x j‖ ^ 2 = (1 / 5 : ℝ) ^ 2 := by
      fin_cases j
      · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [x]; norm_num
      · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [x]
    nlinarith [norm_nonneg (x j)]
  have hx_le : ∀ j : Fin 2, ‖x j‖ ≤ ρ := fun j ↦ by rw [hnorm_x j]; norm_num [ρ]
  have hx_inj : Function.Injective x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl |
      (exfalso; have h0 := congrArg (fun v ↦ v 0) hij; simp [x] at h0; norm_num at h0)
  have hΓ_rbf : Γ_rbf.PosDef := posDef_gaussianRBFCov one_pos (by norm_num) hx_inj
  have hB : ∀ j : Fin 2, Metric.ball (x j) (1 / 10) ⊆ (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
    fun j y hy ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have htri := norm_le_norm_add_norm_sub' y (x j); rw [hnorm_x j] at htri
      change y ∈ planarDiskDomain ρ; rw [mem_planarDiskDomain_iff]; dsimp only [ρ]; linarith
  have hB_disj : Disjoint (Metric.ball (x 0) (1 / 10)) (Metric.ball (x 1) (1 / 10)) := by
    rw [Set.disjoint_left]; intro y hy0 hy1
    have h0 : dist (x 0) y < 1 / 10 := by simpa [dist_comm] using Metric.mem_ball.mp hy0
    have h1 : dist y (x 1) < 1 / 10 := Metric.mem_ball.mp hy1
    have hd : dist (x 0) (x 1) = 2 / 5 := by
      have hsq : ‖x 0 - x 1‖ ^ 2 = (2 / 5 : ℝ) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [x]; norm_num
      rw [dist_eq_norm]; nlinarith [norm_nonneg (x 0 - x 1)]
    linarith [dist_triangle (x 0) y (x 1)]
  obtain ⟨φ, hli⟩ := exists_disjoint_ball_testFunction_pair (by norm_num) (hB 0) (hB 1) hB_disj
  have hROI_eq : leftHalfDiskROI x = {0} := by
    ext j; fin_cases j
    · simp [leftHalfDiskROI_def, x]; norm_num
    · simp [leftHalfDiskROI_def, x]
  have hROI_ne : (leftHalfDiskROI x).Nonempty := ⟨0, by rw [hROI_eq]; exact Set.mem_singleton 0⟩
  have hROI_proper : leftHalfDiskROI x ≠ Set.univ := fun heq ↦ by
    have h1 : (1 : Fin 2) ∈ leftHalfDiskROI x := heq ▸ Set.mem_univ 1
    rw [hROI_eq] at h1; simp at h1
  refine ⟨hDm, hΩm, hDbdd, hDisj, ha, φ,
    isCompactOperator_mrxiIntegralOp_of_isBounded _ _ _ hDm hΩm hDbdd hΩbdd hDisj ha,
    fun w y ↦ mrxiKernel_swap _ _ _ w y,
    hΓ_rbf, hROI_eq, hROI_ne, hROI_proper,
    contDiff_bayesAOptCriterion_circularPostCov 1 hΓ_rbf ω hρ hx_le Ns hη,
    contDiff_bayesAOptCriterion_circularPostCov (roiDiagMatrix (leftHalfDiskROI x))
      hΓ_rbf ω hρ hx_le Ns hη,
    contDiff_bayesDOptCriterion_circularPostCov hΓ_rbf ω hρ hx_le Ns hη,
    fun ξ l ↦ circularPostCov_add_two_pi_single Γ_rbf ω ρ x Ns η ξ l,
    fun ξ m ↦ circularPostCov_orient_add_pi Γ_rbf ω ρ x Ns η ξ m,
    exists_isMinOn_bayesAOptCriterion_circularPostCov (roiDiagMatrix (leftHalfDiskROI x))
      hΓ_rbf ω hρ hx_le Ns hη,
    exists_isMinOn_bayesDOptCriterion_circularPostCov hΓ_rbf ω hρ hx_le Ns hη,
    fun A ξ ↦ by
      simpa only [circularPostCov_def] using
        bayesianExpectedUtility_neg_quadLoss_eq A 0
          (fun ζ : EuclideanSpace ℝ (Fin (2 * 2)) ↦ circularStackedMatrix ω ρ x Ns ζ)
          hΓ_rbf (posDef_isotropicNoiseCov (Fin 2 × Fin Ns) hη) ξ,
    fun ξ ↦ by
      simpa only [circularPostCov_def] using
        (bayesianExpectedUtility_llr_eq 0
          (fun ζ : EuclideanSpace ℝ (Fin (2 * 2)) ↦ circularStackedMatrix ω ρ x Ns ζ)
          hΓ_rbf (posDef_isotropicNoiseCov (Fin 2 × Fin Ns) hη) ξ).1,
    hli,
    fun c ↦ ⟨posDef_laggedDiffMatrix hT hΩbdd hli c, smoothedTVPrior_pos hT hΩne hΩbdd φ c⟩,
    fun solver _ N_a measureData ξ_init ↦
      ⟨posDef_edgePromotingSequentialDesign_cov solver (.aOptimal 1) hT hγ_tv τ ω ρ hΩbdd hli x
          (equiangularSensorPos Ns ρ) (equiangularSensorDir Ns)
          (fun _ ↦ posDef_isotropicNoiseCov (Fin Ns) hη) measureData ξ_init N_a,
        fun k ↦
          let hsp := edgePromotingSequentialDesign_inner_spec solver (.aOptimal 1) hT hγ_tv hτ ω ρ
            hΩne hΩbdd hli x (equiangularSensorPos Ns ρ) (equiangularSensorDir Ns)
            (fun _ ↦ posDef_isotropicNoiseCov (Fin Ns) hη) measureData ξ_init k
          ⟨hsp.1, hsp.2.2.1⟩⟩⟩

end UnifiedIntendedDomainWitness

end Papers.arxiv_2305_19940
