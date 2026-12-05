module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Zhang, Christof Schütte, "Understanding
   recent deep-learning techniques for identifying collective variables of molecular dynamics",
   arXiv:2307.00365 (v1), https://arxiv.org/abs/2307.00365v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00365.Generator
public import Papers.arxiv_2307_00365.TransferOperator
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Probability.Kernel.CondDistrib

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Dynamics.BirkhoffSum.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.ParallelComp
import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.Probability.Density

/-!
# Autoencoders, Time-Lagged Disintegration, and Concrete 2D Molecular Potentials

Formalization under standard Lean axioms of the autoencoder and time-lagged autoencoder
framework from Section 3 and the concrete two-dimensional molecular dynamics examples from Section 4
of Zhang and Schütte (`arXiv:2307.00365v1`):

1. **Standard empirical autoencoder loss and PCA orthogonal-projection connection**: empirical
   reconstruction error `aeLoss`, nonnegativity `aeLoss_nonneg`, orthogonal linear encoder
   `linearEncoder` and decoder `linearDecoder` induced by a linear isometry
   $U : \mathbb{R}^k \to_{\mathrm{li}} \mathbb{R}^d$, orthogonal projection identification
   `aeLoss_linear_eq_proj` and `aeLoss_linear_eq_starProjection`, and the Pythagorean variance
   decomposition `aeLoss_linear_pythagorean`.
2. **Time-lagged empirical autoencoder loss and ergodic limit**: `timeLaggedAELoss`, zero-lag
   reduction `timeLaggedAELoss_zero`, almost-sure $N \to \infty$ ergodic convergence
   `timeLaggedAELoss_tendsto_of_ergodic` via Birkhoff's Pointwise Ergodic Theorem, and transition
   density expectation representation `integral_timeLaggedAELoss_eq_transition`.
3. **Conditional disintegration and optimal decoder characterization**: latent pushforward measure
   `latentMeasure`, level-set conditional kernel `levelSetCondMeasure`, time-lagged level-set
   pushforward kernel `timeLaggedLevelMeasure`, disintegrated loss identity
   `expectedTimeLaggedAELoss_eq_disintegrated`, conditional mean decoder `condMeanDecoder`,
   conditional variance `condVarTimeLagged`, bias-variance decomposition
   `expectedTimeLaggedAELoss_bias_variance`, `IsLeast` optimal decoder characterization and
   almost-everywhere uniqueness `isLeast_expectedTimeLaggedAELoss_decoder`, and the $\tau = 0$
   standard autoencoder specialization `isLeast_expectedAELoss_decoder_zero_lag`.
4. **Concrete 2D molecular potentials**: smooth potentials `example1Potential` ($\beta = 4$,
   $\epsilon = 0.5$) and `example2Potential` ($\beta = 3/2$), coercive quadratic lower bounds
   `example1Potential_lower_bound` and `example2Potential_lower_bound`, Boltzmann–Gibbs Lebesgue
   integrability, probability-measure certification `isProbabilityMeasure_gibbsMeasure_example1` and
   `isProbabilityMeasure_gibbsMeasure_example2`, and finite second-moment certification.

## Main declarations

* `Papers.arxiv_2307_00365.aeLoss`, `Papers.arxiv_2307_00365.aeLoss_nonneg`,
  `Papers.arxiv_2307_00365.linearEncoder`, `Papers.arxiv_2307_00365.linearDecoder`,
  `Papers.arxiv_2307_00365.aeLoss_linear_eq_proj`,
  `Papers.arxiv_2307_00365.aeLoss_linear_pythagorean`.
* `Papers.arxiv_2307_00365.timeLaggedAELoss`,
  `Papers.arxiv_2307_00365.timeLaggedAELoss_zero`,
  `Papers.arxiv_2307_00365.timeLaggedAELoss_tendsto_of_ergodic`,
  `Papers.arxiv_2307_00365.integral_timeLaggedAELoss_eq_transition`.
* `Papers.arxiv_2307_00365.latentMeasure`,
  `Papers.arxiv_2307_00365.levelSetCondMeasure`,
  `Papers.arxiv_2307_00365.timeLaggedLevelMeasure`,
  `Papers.arxiv_2307_00365.expectedTimeLaggedAELoss_eq_disintegrated`,
  `Papers.arxiv_2307_00365.condMeanDecoder`, `Papers.arxiv_2307_00365.condVarTimeLagged`,
  `Papers.arxiv_2307_00365.expectedTimeLaggedAELoss_bias_variance`,
  `Papers.arxiv_2307_00365.expectedTimeLaggedAELoss_ge_condVar`,
  `Papers.arxiv_2307_00365.isLeast_expectedTimeLaggedAELoss_decoder`,
  `Papers.arxiv_2307_00365.sInf_expectedTimeLaggedAELoss_eq`,
  `Papers.arxiv_2307_00365.isLeast_expectedAELoss_decoder_zero_lag`.
* `Papers.arxiv_2307_00365.example1Potential`,
  `Papers.arxiv_2307_00365.contDiff_example1Potential`,
  `Papers.arxiv_2307_00365.example1Potential_lower_bound`,
  `Papers.arxiv_2307_00365.integrable_gibbsDensity_example1`,
  `Papers.arxiv_2307_00365.isProbabilityMeasure_gibbsMeasure_example1`,
  `Papers.arxiv_2307_00365.integrable_norm_sq_gibbsMeasure_example1`,
  `Papers.arxiv_2307_00365.isLeast_expectedAELoss_decoder_example1`,
  `Papers.arxiv_2307_00365.example2Potential`,
  `Papers.arxiv_2307_00365.contDiff_example2Potential`,
  `Papers.arxiv_2307_00365.example2Potential_lower_bound`,
  `Papers.arxiv_2307_00365.integrable_gibbsDensity_example2`,
  `Papers.arxiv_2307_00365.isProbabilityMeasure_gibbsMeasure_example2`,
  `Papers.arxiv_2307_00365.integrable_norm_sq_gibbsMeasure_example2`,
  `Papers.arxiv_2307_00365.isLeast_expectedAELoss_decoder_example2`.

## Source correspondence

`draft.tex` (`arXiv:2307.00365v1`):
* Section 3:
  * Eqs. (19)–(20):
    `aeLoss`, `aeLoss_nonneg`, `linearEncoder`, `linearDecoder`, `aeLoss_linear_eq_proj`,
    `aeLoss_linear_pythagorean`.
  * Eqs. (21)–(22): `timeLaggedAELoss`,
    `timeLaggedAELoss_zero`, `timeLaggedAELoss_tendsto_of_ergodic`,
    `integral_timeLaggedAELoss_eq_transition`.
  * Eqs. (22)–(25): `latentMeasure`,
    `levelSetCondMeasure`, `timeLaggedLevelMeasure`,
    `expectedTimeLaggedAELoss_eq_disintegrated`, `condMeanDecoder`, `condVarTimeLagged`,
    `expectedTimeLaggedAELoss_bias_variance`, `isLeast_expectedTimeLaggedAELoss_decoder`,
    `isLeast_expectedAELoss_decoder_zero_lag`.
* Section 4:
  * Section 4.1: `example1Potential`, `contDiff_example1Potential`,
    `example1Potential_lower_bound`, `integrable_gibbsDensity_example1`,
    `isProbabilityMeasure_gibbsMeasure_example1`.
  * Section 4.2: `example2Potential`, `contDiff_example2Potential`,
    `example2Potential_lower_bound`, `integrable_gibbsDensity_example2`,
    `isProbabilityMeasure_gibbsMeasure_example2`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2307_00365

/-! ### 1. Standard Empirical Autoencoder Loss and PCA Connection -/

section StandardAutoencoder

variable {d k N : ℕ}

/-- Empirical reconstruction loss of an autoencoder $(f_{\mathrm{enc}}, f_{\mathrm{dec}})$ on a
dataset $(x^{(i)})_{i=0}^{N-1}$ in $\mathbb{R}^d$:
$\frac{1}{N} \sum_{i=0}^{N-1} \|f_{\mathrm{dec}}(f_{\mathrm{enc}}(x^{(i)})) - x^{(i)}\|^2$. -/
def aeLoss
    (f_enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    (f_dec : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, ‖f_dec (f_enc (x i)) - x i‖ ^ 2

/-- Definitional unfolding of `aeLoss`. -/
theorem aeLoss_def
    (f_enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    (f_dec : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    aeLoss f_enc f_dec x =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ‖f_dec (f_enc (x i)) - x i‖ ^ 2 := rfl

/-- Pointwise evaluation of `aeLoss`. -/
@[simp, grind =]
theorem aeLoss_apply
    (f_enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    (f_dec : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    aeLoss f_enc f_dec x =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ‖f_dec (f_enc (x i)) - x i‖ ^ 2 := rfl

/-- Nonnegativity of the empirical autoencoder reconstruction loss `aeLoss`. -/
theorem aeLoss_nonneg
    (f_enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    (f_dec : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    0 ≤ aeLoss f_enc f_dec x :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Linear PCA encoder $x \mapsto U^\top x$ associated with a linear isometry
$U : \mathbb{R}^k \to_{\mathrm{li}} \mathbb{R}^d$. -/
def linearEncoder
    (U : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) :=
  U.toContinuousLinearMap.adjoint

/-- Definitional unfolding of `linearEncoder`. -/
theorem linearEncoder_def
    (U : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    linearEncoder U = U.toContinuousLinearMap.adjoint := rfl

/-- Pointwise evaluation of `linearEncoder`. -/
@[simp, grind =]
theorem linearEncoder_apply
    (U : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    linearEncoder U x = U.toContinuousLinearMap.adjoint x := rfl

/-- Linear PCA decoder $z \mapsto U z$ associated with a linear isometry
$U : \mathbb{R}^k \to_{\mathrm{li}} \mathbb{R}^d$. -/
def linearDecoder
    (U : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d) :=
  U

/-- Definitional unfolding of `linearDecoder`. -/
theorem linearDecoder_def
    (U : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    linearDecoder U = U := rfl

/-- Pointwise evaluation of `linearDecoder`. -/
@[simp, grind =]
theorem linearDecoder_apply
    (U : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin k)) :
    linearDecoder U z = U z := rfl

private lemma inner_sub_linearDecoder_linearEncoder_eq_zero
    (U : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin k)) :
    ⟪v - U (U.toContinuousLinearMap.adjoint v), U z⟫_ℝ = 0 := by
  rw [inner_sub_left, U.inner_map_map, ContinuousLinearMap.adjoint_inner_left]
  change ⟪v, U z⟫_ℝ - ⟪v, U z⟫_ℝ = 0
  exact sub_self _

/-- For an isometric linear decoder $U$, the composition $U \circ U^\top$ is the orthogonal
projection onto the range of $U$. -/
theorem linearDecoder_comp_linearEncoder_eq_starProjection
    (U : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    U (U.toContinuousLinearMap.adjoint v) =
      (LinearMap.range U.toLinearMap).starProjection v := by
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    ⟨U.toContinuousLinearMap.adjoint v, rfl⟩ ?_
  rintro w ⟨z, rfl⟩
  exact inner_sub_linearDecoder_linearEncoder_eq_zero U v z

/-- Equivalence between the empirical autoencoder loss for `(linearEncoder U, linearDecoder U)` and
the PCA orthogonal projection residual
$\frac{1}{N} \sum_{i=0}^{N-1} \|x^{(i)} - U U^\top x^{(i)}\|^2$. -/
theorem aeLoss_linear_eq_proj
    (U : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    aeLoss (linearEncoder U) (linearDecoder U) x =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ‖x i - U (U.toContinuousLinearMap.adjoint (x i))‖ ^ 2 := by
  simp only [aeLoss_apply, linearDecoder_apply, linearEncoder_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [norm_sub_rev]

/-- Orthogonal-projection form of `aeLoss_linear_eq_proj` using `Submodule.starProjection`. -/
theorem aeLoss_linear_eq_starProjection
    (U : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    aeLoss (linearEncoder U) (linearDecoder U) x =
      (N : ℝ)⁻¹ *
        ∑ i : Fin N, ‖x i - (LinearMap.range U.toLinearMap).starProjection (x i)‖ ^ 2 := by
  rw [aeLoss_linear_eq_proj]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [linearDecoder_comp_linearEncoder_eq_starProjection]

/-- Pythagorean decomposition of the linear autoencoder reconstruction error and latent energy:
$\mathrm{Loss}^{\mathrm{AE}}(U^\top, U) + \frac{1}{N} \sum_{i=0}^{N-1} \|U^\top x^{(i)}\|^2 =
\frac{1}{N} \sum_{i=0}^{N-1} \|x^{(i)}\|^2$. -/
theorem aeLoss_linear_pythagorean
    (U : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    aeLoss (linearEncoder U) (linearDecoder U) x +
        (N : ℝ)⁻¹ * ∑ i : Fin N, ‖U.toContinuousLinearMap.adjoint (x i)‖ ^ 2 =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ‖x i‖ ^ 2 := by
  rw [aeLoss_linear_eq_proj, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have horth :
      ⟪x i - U (U.toContinuousLinearMap.adjoint (x i)),
        U (U.toContinuousLinearMap.adjoint (x i))⟫_ℝ = 0 :=
    inner_sub_linearDecoder_linearEncoder_eq_zero U (x i) _
  have hpyth :
      ‖(x i - U (U.toContinuousLinearMap.adjoint (x i))) +
          U (U.toContinuousLinearMap.adjoint (x i))‖ ^ 2 =
        ‖x i - U (U.toContinuousLinearMap.adjoint (x i))‖ ^ 2 +
          ‖U (U.toContinuousLinearMap.adjoint (x i))‖ ^ 2 := by
    simpa only [sq] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [sub_add_cancel, U.norm_map] at hpyth
  exact hpyth.symm

end StandardAutoencoder

/-! ### 2. Time-Lagged Empirical Autoencoder Loss and Ergodic Limit -/

section TimeLaggedAutoencoder

variable {d k : ℕ}

/-- Time-lagged empirical reconstruction loss of an autoencoder
$(f_{\mathrm{enc}}, f_{\mathrm{dec}})$ on a trajectory $(x^{(i)})_{i \ge 0}$ with integer lag
$j \ge 0$:
$\frac{1}{N - j} \sum_{i=0}^{N - j - 1}
\|f_{\mathrm{dec}}(f_{\mathrm{enc}}(x^{(i)})) - x^{(i+j)}\|^2$. -/
def timeLaggedAELoss
    (f_enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    (f_dec : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (N j : ℕ) : ℝ :=
  ((N - j : ℕ) : ℝ)⁻¹ * ∑ i : Fin (N - j), ‖f_dec (f_enc (x i.1)) - x (i.1 + j)‖ ^ 2

/-- Definitional unfolding of `timeLaggedAELoss`. -/
theorem timeLaggedAELoss_def
    (f_enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    (f_dec : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (N j : ℕ) :
    timeLaggedAELoss f_enc f_dec x N j =
      ((N - j : ℕ) : ℝ)⁻¹ *
        ∑ i : Fin (N - j), ‖f_dec (f_enc (x i.1)) - x (i.1 + j)‖ ^ 2 := rfl

/-- Pointwise evaluation of `timeLaggedAELoss`. -/
@[simp, grind =]
theorem timeLaggedAELoss_apply
    (f_enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    (f_dec : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (N j : ℕ) :
    timeLaggedAELoss f_enc f_dec x N j =
      ((N - j : ℕ) : ℝ)⁻¹ *
        ∑ i : Fin (N - j), ‖f_dec (f_enc (x i.1)) - x (i.1 + j)‖ ^ 2 := rfl

/-- Nonnegativity of `timeLaggedAELoss`. -/
theorem timeLaggedAELoss_nonneg
    (f_enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    (f_dec : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (N j : ℕ) :
    0 ≤ timeLaggedAELoss f_enc f_dec x N j :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- At zero lag ($j = 0$), `timeLaggedAELoss` reduces to `aeLoss`. -/
theorem timeLaggedAELoss_zero
    (f_enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    (f_dec : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (N : ℕ) :
    timeLaggedAELoss f_enc f_dec x N 0 = aeLoss f_enc f_dec (fun i : Fin N ↦ x i.1) := by
  simp [timeLaggedAELoss, aeLoss]

/-- Pointwise ergodic convergence ($N \to \infty$) of the time-lagged empirical autoencoder loss
along orbits of an ergodic probability-preserving transformation $T$ to the stationary expectation
$\mathbb{E}_{P}[\|f_{\mathrm{dec}}(f_{\mathrm{enc}}(X_0)) - X_0 \circ T^j\|^2]$. -/
theorem timeLaggedAELoss_tendsto_of_ergodic
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Ω → Ω} (hT : Ergodic T P)
    (f_enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    (f_dec : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (X₀ : Ω → EuclideanSpace ℝ (Fin d)) (j : ℕ)
    (hint : Integrable (fun ω ↦ ‖f_dec (f_enc (X₀ ω)) - X₀ (T^[j] ω)‖ ^ 2) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ timeLaggedAELoss f_enc f_dec (fun i ↦ X₀ (T^[i] ω)) N j)
      atTop (𝓝 (∫ ω', ‖f_dec (f_enc (X₀ ω')) - X₀ (T^[j] ω')‖ ^ 2 ∂P)) := by
  let g : Ω → ℝ := fun ω ↦ ‖f_dec (f_enc (X₀ ω)) - X₀ (T^[j] ω)‖ ^ 2
  filter_upwards [hT.ae_tendsto_birkhoffAverage_integral hint] with ω hω
  have hrew :
      (fun N : ℕ ↦ timeLaggedAELoss f_enc f_dec (fun i ↦ X₀ (T^[i] ω)) N j) =
        fun N : ℕ ↦ birkhoffAverage ℝ T g (N - j) ω := by
    ext N
    rw [timeLaggedAELoss_apply, birkhoffAverage, smul_eq_mul, birkhoffSum,
      ← Fin.sum_univ_eq_sum_range]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [g]
    rw [add_comm i.1 j, Function.iterate_add_apply]
  rw [hrew]
  exact hω.comp (tendsto_sub_atTop_nat j)

/-- Representation of the stationary time-lagged autoencoder expectation against a Markov kernel
`κ` when `(X₀ ω, X₀ (T^[j] ω))` has law `μ ⊗ₘ κ`. -/
theorem integral_timeLaggedAELoss_eq_kernel
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : Ω → Ω} (hT : Measurable T)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [SFinite μ]
    {f_enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)} (hf_enc : Measurable f_enc)
    {f_dec : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d)} (hf_dec : Measurable f_dec)
    {X₀ : Ω → EuclideanSpace ℝ (Fin d)} (hX₀ : Measurable X₀) {j : ℕ}
    {κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))} [IsMarkovKernel κ]
    (hjoint : P.map (fun ω ↦ (X₀ ω, X₀ (T^[j] ω))) = μ ⊗ₘ κ)
    (hint : Integrable (fun ω ↦ ‖f_dec (f_enc (X₀ ω)) - X₀ (T^[j] ω)‖ ^ 2) P) :
    ∫ ω', ‖f_dec (f_enc (X₀ ω')) - X₀ (T^[j] ω')‖ ^ 2 ∂P =
      ∫ x, (∫ y, ‖f_dec (f_enc x) - y‖ ^ 2 ∂κ x) ∂μ := by
  let F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q ↦ ‖f_dec (f_enc q.1) - q.2‖ ^ 2
  have hF_meas : Measurable F :=
    (((hf_dec.comp hf_enc).comp measurable_fst).sub measurable_snd).norm.pow_const 2
  have hpair_meas : Measurable (fun ω ↦ (X₀ ω, X₀ (T^[j] ω))) :=
    hX₀.prodMk (hX₀.comp (hT.iterate j))
  have hF_int : Integrable F (μ ⊗ₘ κ) := by
    have h1 : Integrable F (P.map (fun ω ↦ (X₀ ω, X₀ (T^[j] ω)))) :=
      (integrable_map_measure (μ := P) hF_meas.aestronglyMeasurable
        hpair_meas.aemeasurable).mpr hint
    rwa [hjoint] at h1
  change ∫ ω', F (X₀ ω', X₀ (T^[j] ω')) ∂P = ∫ x, (∫ y, F (x, y) ∂κ x) ∂μ
  rw [← integral_map hpair_meas.aemeasurable hF_meas.aestronglyMeasurable, hjoint,
    Measure.integral_compProd hF_int]

/-- Representation of the stationary time-lagged autoencoder expectation in terms of the Gibbs
measure $\mu = \mathrm{gibbsMeasure}\,V\,\beta$ and a Markov transition density $p(y \mid x)$. -/
theorem integral_timeLaggedAELoss_eq_transition
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : Ω → Ω} (hT : Measurable T)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    (hV : Continuous V) (hV_int : Integrable (gibbsDensity V β) volume)
    {f_enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)} (hf_enc : Measurable f_enc)
    {f_dec : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d)} (hf_dec : Measurable f_dec)
    {X₀ : Ω → EuclideanSpace ℝ (Fin d)} (hX₀ : Measurable X₀) {j : ℕ}
    {κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))} [IsMarkovKernel κ]
    {p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsTransitionDensity p)
    (hκ : ∀ x, κ x = volume.withDensity (fun y ↦ ENNReal.ofReal (p y x)))
    (hjoint : P.map (fun ω ↦ (X₀ ω, X₀ (T^[j] ω))) = (gibbsMeasure V β) ⊗ₘ κ)
    (hint : Integrable (fun ω ↦ ‖f_dec (f_enc (X₀ ω)) - X₀ (T^[j] ω)‖ ^ 2) P) :
    ∫ ω', ‖f_dec (f_enc (X₀ ω')) - X₀ (T^[j] ω')‖ ^ 2 ∂P =
      ∫ x, (∫ y, ‖f_dec (f_enc x) - y‖ ^ 2 * p y x) ∂(gibbsMeasure V β) := by
  have : IsProbabilityMeasure (gibbsMeasure V β) := isProbabilityMeasure_gibbsMeasure hV hV_int
  rw [integral_timeLaggedAELoss_eq_kernel hT hf_enc hf_dec hX₀ hjoint hint]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [hκ x, TauCeti.Probability.integral_withDensity_ofReal (ρ := fun y ↦ p y x)
    (hp.measurable_uncurry.comp (measurable_id.prodMk measurable_const)).aemeasurable
    (ae_of_all volume fun y ↦ hp.nonneg y x)]
  exact integral_congr_ae (ae_of_all volume fun y ↦ by dsimp only; rw [smul_eq_mul, mul_comm])

end TimeLaggedAutoencoder

/-! ### 3. Conditional Disintegration and Optimal Decoder Characterization -/

section ConditionalDisintegration

variable {d k : ℕ}

/-- Pushforward probability measure $\widetilde{\mu}^{f_{\mathrm{enc}}} = (f_{\mathrm{enc}})_* \mu$
on the latent space $\mathbb{R}^k$. -/
def latentMeasure (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (f_enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)) :
    Measure (EuclideanSpace ℝ (Fin k)) :=
  μ.map f_enc

/-- Definitional unfolding of `latentMeasure`. -/
theorem latentMeasure_def (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (f_enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)) :
    latentMeasure μ f_enc = μ.map f_enc := rfl

instance isFiniteMeasure_latentMeasure (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (f_enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)) :
    IsFiniteMeasure (latentMeasure μ f_enc) := by
  rw [latentMeasure_def]; infer_instance

/-- `latentMeasure μ f_enc` is a probability measure when `μ` is a probability measure and `f_enc`
is measurable. -/
theorem isProbabilityMeasure_latentMeasure
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {f_enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)} (hf_enc : Measurable f_enc) :
    IsProbabilityMeasure (latentMeasure μ f_enc) :=
  ⟨by rw [latentMeasure_def, Measure.map_apply hf_enc MeasurableSet.univ, preimage_univ,
    measure_univ]⟩

/-- Regular conditional probability kernel $z \mapsto \mu^{f_{\mathrm{enc}}}_z$ disintegrating
$\mu$ over the level sets $\{x \in \mathbb{R}^d \mid f_{\mathrm{enc}}(x) = z\}$. -/
def levelSetCondMeasure (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (f_enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)) :
    Kernel (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.condDistrib id f_enc μ

/-- Definitional unfolding of `levelSetCondMeasure`. -/
theorem levelSetCondMeasure_def (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (f_enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)) :
    levelSetCondMeasure μ f_enc = ProbabilityTheory.condDistrib id f_enc μ := rfl

instance isMarkovKernel_levelSetCondMeasure
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (f_enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)) :
    IsMarkovKernel (levelSetCondMeasure μ f_enc) := by
  rw [levelSetCondMeasure_def]; infer_instance

/-- Time-lagged conditional target kernel $z \mapsto \mu^{f_{\mathrm{enc}}}_{z, \tau}$ obtained by
composing the Markov transition kernel $\kappa$ with the level-set conditional measure
`levelSetCondMeasure μ f_enc`. -/
def timeLaggedLevelMeasure (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (f_enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) :
    Kernel (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin d)) :=
  Kernel.comp κ (levelSetCondMeasure μ f_enc)

/-- Definitional unfolding of `timeLaggedLevelMeasure`. -/
theorem timeLaggedLevelMeasure_def (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (f_enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) :
    timeLaggedLevelMeasure μ f_enc κ = Kernel.comp κ (levelSetCondMeasure μ f_enc) := rfl

/-- Pointwise evaluation of `timeLaggedLevelMeasure` as kernel-measure composition. -/
@[simp, grind =]
theorem timeLaggedLevelMeasure_apply (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (f_enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin k)) :
    timeLaggedLevelMeasure μ f_enc κ z = κ ∘ₘ levelSetCondMeasure μ f_enc z :=
  Kernel.comp_apply κ (levelSetCondMeasure μ f_enc) z

instance isSFiniteKernel_timeLaggedLevelMeasure
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (f_enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) [IsSFiniteKernel κ] :
    IsSFiniteKernel (timeLaggedLevelMeasure μ f_enc κ) := by
  rw [timeLaggedLevelMeasure_def]; infer_instance

instance isMarkovKernel_timeLaggedLevelMeasure
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (f_enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) [IsMarkovKernel κ] :
    IsMarkovKernel (timeLaggedLevelMeasure μ f_enc κ) := by
  rw [timeLaggedLevelMeasure_def]; infer_instance

private lemma map_prodMap_compProd_eq_compProd_timeLaggedLevelMeasure
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) [IsSFiniteKernel κ]
    {f_enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)} (hf_enc : Measurable f_enc) :
    (μ ⊗ₘ κ).map (Prod.map f_enc id) =
      (latentMeasure μ f_enc) ⊗ₘ (timeLaggedLevelMeasure μ f_enc κ) := by
  ext S hS
  rw [Measure.map_apply (hf_enc.prodMap measurable_id) hS,
    Measure.compProd_apply ((hf_enc.prodMap measurable_id) hS),
    Measure.compProd_apply hS]
  have hslice_eq :
      (fun x : EuclideanSpace ℝ (Fin d) ↦
          κ x (Prod.mk x ⁻¹' (Prod.map f_enc id ⁻¹' S))) =
        fun x ↦ κ x (Prod.mk (f_enc x) ⁻¹' S) := rfl
  rw [hslice_eq]
  have hcomp_eq :
      (fun z : EuclideanSpace ℝ (Fin k) ↦
          timeLaggedLevelMeasure μ f_enc κ z (Prod.mk z ⁻¹' S)) =
        fun z ↦ ∫⁻ x, κ x (Prod.mk z ⁻¹' S) ∂(levelSetCondMeasure μ f_enc z) := by
    ext z
    rw [timeLaggedLevelMeasure_def, Kernel.comp_apply' _ _ _ (measurable_prodMk_left hS)]
  rw [hcomp_eq]
  have hm_prod : Measurable
      (fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d) ↦
        κ q.2 (Prod.mk q.1 ⁻¹' S)) := by
    have ht : MeasurableSet
        {p : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) |
          (p.1.1, p.2) ∈ S} :=
      (measurable_fst.fst.prodMk measurable_snd) hS
    exact Kernel.measurable_kernel_prodMk_left
      (κ := Kernel.prodMkLeft (EuclideanSpace ℝ (Fin k)) κ) ht
  rw [← Measure.lintegral_compProd hm_prod, latentMeasure_def, levelSetCondMeasure_def,
    compProd_map_condDistrib hf_enc.aemeasurable measurable_id.aemeasurable,
    lintegral_map hm_prod (hf_enc.prodMk measurable_id)]
  rfl

/-- Disintegrated representation of the expected time-lagged autoencoder loss over the latent
distribution $\widetilde{\mu}^{f_{\mathrm{enc}}}$ and conditional target measures
$\mu^{f_{\mathrm{enc}}}_{z, \tau}$:
$\int \int \|f_{\mathrm{dec}}(f_{\mathrm{enc}}(x)) - y\|^2\,\mathrm{d}\kappa(x, y)\,
\mathrm{d}\mu(x) =
\int \int \|f_{\mathrm{dec}}(z) - y\|^2\,\mathrm{d}\mu^{f_{\mathrm{enc}}}_{z, \tau}(y)\,
\mathrm{d}\widetilde{\mu}^{f_{\mathrm{enc}}}(z)$. -/
theorem expectedTimeLaggedAELoss_eq_disintegrated
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))} [IsMarkovKernel κ]
    {f_enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)} (hf_enc : Measurable f_enc)
    {f_dec : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d)} (hf_dec : Measurable f_dec)
    (hint : Integrable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖f_dec (f_enc q.1) - q.2‖ ^ 2) (μ ⊗ₘ κ)) :
    ∫ x, (∫ y, ‖f_dec (f_enc x) - y‖ ^ 2 ∂κ x) ∂μ =
      ∫ z, (∫ y, ‖f_dec z - y‖ ^ 2 ∂(timeLaggedLevelMeasure μ f_enc κ z))
        ∂(latentMeasure μ f_enc) := by
  let F : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q ↦ ‖f_dec q.1 - q.2‖ ^ 2
  have hF_meas : Measurable F :=
    ((hf_dec.comp measurable_fst).sub measurable_snd).norm.pow_const 2
  have hmap := map_prodMap_compProd_eq_compProd_timeLaggedLevelMeasure μ κ hf_enc
  have hF_int :
      Integrable F ((latentMeasure μ f_enc) ⊗ₘ (timeLaggedLevelMeasure μ f_enc κ)) := by
    rw [← hmap]
    exact (integrable_map_measure hF_meas.aestronglyMeasurable
      (hf_enc.prodMap measurable_id).aemeasurable).mpr hint
  rw [← Measure.integral_compProd hint]
  change ∫ q, F (Prod.map f_enc id q) ∂(μ ⊗ₘ κ) =
    ∫ z, (∫ y, F (z, y) ∂(timeLaggedLevelMeasure μ f_enc κ z)) ∂(latentMeasure μ f_enc)
  rw [← integral_map (hf_enc.prodMap measurable_id).aemeasurable hF_meas.aestronglyMeasurable,
    hmap, Measure.integral_compProd hF_int]

/-- Optimal time-lagged conditional-mean decoder
$f^*_{\mathrm{dec}}(z) = \int y\,\mathrm{d}\mu^{f_{\mathrm{enc}}}_{z, \tau}(y)$. -/
def condMeanDecoder (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (f_enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin d) :=
  ∫ y, y ∂(timeLaggedLevelMeasure μ f_enc κ z)

/-- Definitional unfolding of `condMeanDecoder`. -/
theorem condMeanDecoder_def (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (f_enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) :
    condMeanDecoder μ f_enc κ = fun z ↦ ∫ y, y ∂(timeLaggedLevelMeasure μ f_enc κ z) := rfl

/-- Pointwise evaluation of `condMeanDecoder`. -/
@[simp, grind =]
theorem condMeanDecoder_apply (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (f_enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin k)) :
    condMeanDecoder μ f_enc κ z = ∫ y, y ∂(timeLaggedLevelMeasure μ f_enc κ z) := rfl

/-- Measurability of `condMeanDecoder μ f_enc κ` for any s-finite kernel `κ`. -/
theorem measurable_condMeanDecoder (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (f_enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) [IsSFiniteKernel κ] :
    Measurable (condMeanDecoder μ f_enc κ) :=
  (continuous_snd.stronglyMeasurable.integral_kernel_prod_right'
    (κ := timeLaggedLevelMeasure μ f_enc κ)).measurable

/-- Conditional trace variance
$\mathrm{Var}_{y \sim \mu^{f_{\mathrm{enc}}}_{z, \tau}}(y) =
\int \|y - f^*_{\mathrm{dec}}(z)\|^2\,\mathrm{d}\mu^{f_{\mathrm{enc}}}_{z, \tau}(y)$. -/
def condVarTimeLagged (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (f_enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∫ y, ‖y - condMeanDecoder μ f_enc κ z‖ ^ 2 ∂(timeLaggedLevelMeasure μ f_enc κ z)

/-- Definitional unfolding of `condVarTimeLagged`. -/
theorem condVarTimeLagged_def (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (f_enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) :
    condVarTimeLagged μ f_enc κ =
      fun z ↦ ∫ y, ‖y - condMeanDecoder μ f_enc κ z‖ ^ 2
        ∂(timeLaggedLevelMeasure μ f_enc κ z) := rfl

/-- Pointwise evaluation of `condVarTimeLagged`. -/
@[simp, grind =]
theorem condVarTimeLagged_apply (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (f_enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin k)) :
    condVarTimeLagged μ f_enc κ z =
      ∫ y, ‖y - condMeanDecoder μ f_enc κ z‖ ^ 2 ∂(timeLaggedLevelMeasure μ f_enc κ z) := rfl

/-- Nonnegativity of `condVarTimeLagged`. -/
theorem condVarTimeLagged_nonneg (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (f_enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin k)) :
    0 ≤ condVarTimeLagged μ f_enc κ z :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Measurability of `condVarTimeLagged μ f_enc κ` for any s-finite kernel `κ`. -/
theorem measurable_condVarTimeLagged (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (f_enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) [IsSFiniteKernel κ] :
    Measurable (condVarTimeLagged μ f_enc κ) := by
  have hm : Measurable
      (fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d) ↦
        ‖q.2 - condMeanDecoder μ f_enc κ q.1‖ ^ 2) :=
    (measurable_snd.sub ((measurable_condMeanDecoder μ f_enc κ).comp measurable_fst)).norm.pow_const
      2
  exact (hm.stronglyMeasurable.integral_kernel_prod_right'
    (κ := timeLaggedLevelMeasure μ f_enc κ)).measurable

private lemma fiberwise_bias_variance {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {ν : Measure E} [IsProbabilityMeasure ν]
    {c : E} (hc_int : Integrable (fun y ↦ ‖c - y‖ ^ 2) ν) :
    Integrable (fun y ↦ y) ν ∧
      Integrable (fun y ↦ ‖y - ∫ w, w ∂ν‖ ^ 2) ν ∧
      ∫ y, ‖c - y‖ ^ 2 ∂ν =
        (∫ y, ‖y - ∫ w, w ∂ν‖ ^ 2 ∂ν) + ‖c - ∫ w, w ∂ν‖ ^ 2 := by
  have hy_meas : AEStronglyMeasurable (fun y : E ↦ y) ν := measurable_id.aestronglyMeasurable
  have hy_sq_int : Integrable (fun y : E ↦ ‖y‖ ^ 2) ν := by
    refine ((hc_int.const_mul 2).add (integrable_const (2 * ‖c‖ ^ 2))).mono'
      (hy_meas.norm.pow 2) (ae_of_all ν fun y ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htri : ‖y‖ ≤ ‖c - y‖ + ‖c‖ := by
      rw [norm_sub_rev c y]
      simpa only [sub_add_cancel] using norm_add_le (y - c) c
    have hsq : (‖c - y‖ + ‖c‖) ^ 2 ≤ 2 * ‖c - y‖ ^ 2 + 2 * ‖c‖ ^ 2 := by
      nlinarith [sq_nonneg (‖c - y‖ - ‖c‖)]
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
  have hy_int : Integrable (fun y : E ↦ y) ν := by
    refine ((integrable_const (1 : ℝ)).add hy_sq_int).mono' hy_meas (ae_of_all ν fun y ↦ ?_)
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖y‖ - 1)]
  set m : E := ∫ w, w ∂ν
  have hm_sub_int : Integrable (fun y : E ↦ m - y) ν := (integrable_const m).sub hy_int
  have hvar_int : Integrable (fun y : E ↦ ‖y - m‖ ^ 2) ν := by
    refine ((hy_sq_int.const_mul 2).add (integrable_const (2 * ‖m‖ ^ 2))).mono'
      ((hy_meas.sub aestronglyMeasurable_const).norm.pow 2)
      (ae_of_all ν fun y ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htri : ‖y - m‖ ≤ ‖y‖ + ‖m‖ := norm_sub_le y m
    have hsq : (‖y‖ + ‖m‖) ^ 2 ≤ 2 * ‖y‖ ^ 2 + 2 * ‖m‖ ^ 2 := by
      nlinarith [sq_nonneg (‖y‖ - ‖m‖)]
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
  have hcross_int : Integrable (fun y : E ↦ 2 * ⟪c - m, m - y⟫_ℝ) ν :=
    ((innerSL ℝ (c - m)).integrable_comp hm_sub_int).const_mul 2
  have hcross_zero : ∫ y : E, 2 * ⟪c - m, m - y⟫_ℝ ∂ν = 0 := by
    rw [integral_const_mul]
    have hcomm := (innerSL ℝ (c - m)).integral_comp_comm hm_sub_int
    change 2 * ∫ y : E, (innerSL ℝ (c - m)) (m - y) ∂ν = 0
    rw [hcomm, integral_sub (integrable_const m) hy_int, integral_const, probReal_univ,
      one_smul, sub_self, map_zero, mul_zero]
  have hpt : (fun y : E ↦ ‖c - y‖ ^ 2) =
      fun y ↦ ‖y - m‖ ^ 2 + 2 * ⟪c - m, m - y⟫_ℝ + ‖c - m‖ ^ 2 := by
    ext y
    have hsplit : c - y = (c - m) + (m - y) := by abel
    rw [hsplit, norm_add_sq_real, norm_sub_rev m y]
    ring
  refine ⟨hy_int, hvar_int, ?_⟩
  rw [hpt,
    integral_add (f := fun y ↦ ‖y - m‖ ^ 2 + 2 * ⟪c - m, m - y⟫_ℝ) (g := fun _ ↦ ‖c - m‖ ^ 2)
      (hvar_int.add hcross_int) (integrable_const _),
    integral_add (f := fun y ↦ ‖y - m‖ ^ 2) (g := fun y ↦ 2 * ⟪c - m, m - y⟫_ℝ)
      hvar_int hcross_int,
    hcross_zero, add_zero, integral_const, probReal_univ, one_smul]

private lemma integrable_condVar_and_bias
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))} [IsMarkovKernel κ]
    {f_enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)} (hf_enc : Measurable f_enc)
    {f_dec : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d)} (hf_dec : Measurable f_dec)
    (hint : Integrable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖f_dec (f_enc q.1) - q.2‖ ^ 2) (μ ⊗ₘ κ)) :
    Integrable (condVarTimeLagged μ f_enc κ) (latentMeasure μ f_enc) ∧
      Integrable (fun z ↦ ‖f_dec z - condMeanDecoder μ f_enc κ z‖ ^ 2)
        (latentMeasure μ f_enc) ∧
      ∫ z, (∫ y, ‖f_dec z - y‖ ^ 2 ∂(timeLaggedLevelMeasure μ f_enc κ z))
          ∂(latentMeasure μ f_enc) =
        ∫ z, condVarTimeLagged μ f_enc κ z ∂(latentMeasure μ f_enc) +
          ∫ z, ‖f_dec z - condMeanDecoder μ f_enc κ z‖ ^ 2 ∂(latentMeasure μ f_enc) := by
  let μZ := latentMeasure μ f_enc
  let ν := timeLaggedLevelMeasure μ f_enc κ
  let F : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q ↦ ‖f_dec q.1 - q.2‖ ^ 2
  have hF_meas : Measurable F :=
    ((hf_dec.comp measurable_fst).sub measurable_snd).norm.pow_const 2
  have hmap := map_prodMap_compProd_eq_compProd_timeLaggedLevelMeasure μ κ hf_enc
  have hF_int : Integrable F (μZ ⊗ₘ ν) := by
    rw [← hmap]
    exact (integrable_map_measure hF_meas.aestronglyMeasurable
      (hf_enc.prodMap measurable_id).aemeasurable).mpr hint
  have hae_fiber : ∀ᵐ z ∂μZ, Integrable (fun y ↦ ‖f_dec z - y‖ ^ 2) (ν z) :=
    hF_int.ae_of_compProd
  have hL_int : Integrable (fun z ↦ ∫ y, ‖f_dec z - y‖ ^ 2 ∂(ν z)) μZ :=
    hF_int.integral_compProd
  have hae_eq :
      (fun z ↦ ∫ y, ‖f_dec z - y‖ ^ 2 ∂(ν z)) =ᵐ[μZ]
        fun z ↦
          condVarTimeLagged μ f_enc κ z + ‖f_dec z - condMeanDecoder μ f_enc κ z‖ ^ 2 := by
    filter_upwards [hae_fiber] with z hz
    exact (fiberwise_bias_variance hz).2.2
  have hvar_int : Integrable (condVarTimeLagged μ f_enc κ) μZ := by
    refine hL_int.mono' (measurable_condVarTimeLagged μ f_enc κ).aestronglyMeasurable ?_
    filter_upwards [hae_fiber] with z hz
    have hfv := (fiberwise_bias_variance hz).2.2
    have hnn : 0 ≤ condVarTimeLagged μ f_enc κ z := condVarTimeLagged_nonneg μ f_enc κ z
    rw [Real.norm_of_nonneg hnn]
    dsimp only [ν, condVarTimeLagged, condMeanDecoder] at hfv hnn ⊢
    linarith [sq_nonneg ‖f_dec z - ∫ w, w ∂(timeLaggedLevelMeasure μ f_enc κ z)‖]
  have hbias_meas : Measurable (fun z ↦ ‖f_dec z - condMeanDecoder μ f_enc κ z‖ ^ 2) :=
    (hf_dec.sub (measurable_condMeanDecoder μ f_enc κ)).norm.pow_const 2
  have hbias_int : Integrable (fun z ↦ ‖f_dec z - condMeanDecoder μ f_enc κ z‖ ^ 2) μZ := by
    refine hL_int.mono' hbias_meas.aestronglyMeasurable ?_
    filter_upwards [hae_fiber] with z hz
    have hfv := (fiberwise_bias_variance hz).2.2
    have hnn : 0 ≤ condVarTimeLagged μ f_enc κ z := condVarTimeLagged_nonneg μ f_enc κ z
    dsimp only [ν, condVarTimeLagged, condMeanDecoder] at hfv hnn ⊢
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    linarith
  exact ⟨hvar_int, hbias_int,
    (integral_congr_ae hae_eq).trans (integral_add hvar_int hbias_int)⟩

/-- Bias–variance decomposition for the disintegrated expected time-lagged autoencoder loss:
$\mathbb{E}_{z \sim \widetilde{\mu}^{f_{\mathrm{enc}}}}
[\mathbb{E}_{y \sim \mu^{f_{\mathrm{enc}}}_{z,\tau}} \|f_{\mathrm{dec}}(z) - y\|^2] =
\mathbb{E}_{z \sim \widetilde{\mu}^{f_{\mathrm{enc}}}}
[\mathrm{Var}_{\mu^{f_{\mathrm{enc}}}_{z,\tau}}(y)] +
\mathbb{E}_{z \sim \widetilde{\mu}^{f_{\mathrm{enc}}}}
[\|f_{\mathrm{dec}}(z) - f^*_{\mathrm{dec}}(z)\|^2]$. -/
theorem expectedTimeLaggedAELoss_bias_variance
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))} [IsMarkovKernel κ]
    {f_enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)} (hf_enc : Measurable f_enc)
    {f_dec : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d)} (hf_dec : Measurable f_dec)
    (hint : Integrable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖f_dec (f_enc q.1) - q.2‖ ^ 2) (μ ⊗ₘ κ)) :
    ∫ z, (∫ y, ‖f_dec z - y‖ ^ 2 ∂(timeLaggedLevelMeasure μ f_enc κ z))
        ∂(latentMeasure μ f_enc) =
      ∫ z, condVarTimeLagged μ f_enc κ z ∂(latentMeasure μ f_enc) +
        ∫ z, ‖f_dec z - condMeanDecoder μ f_enc κ z‖ ^ 2 ∂(latentMeasure μ f_enc) :=
  (integrable_condVar_and_bias hf_enc hf_dec hint).2.2

private lemma integrable_loss_iff_integrable_decoder_sq
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))} [IsMarkovKernel κ]
    {f_enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)} (hf_enc : Measurable f_enc)
    (hy_sq : Integrable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ‖q.2‖ ^ 2) (μ ⊗ₘ κ))
    {f_dec : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d)} (hf_dec : Measurable f_dec) :
    Integrable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ‖f_dec (f_enc q.1) - q.2‖ ^ 2) (μ ⊗ₘ κ) ↔
      Integrable (fun x ↦ ‖f_dec (f_enc x)‖ ^ 2) μ := by
  have hfst : (μ ⊗ₘ κ).fst = μ := Measure.fst_compProd μ κ
  have hdec_meas : Measurable (fun x ↦ ‖f_dec (f_enc x)‖ ^ 2) :=
    (hf_dec.comp hf_enc).norm.pow_const 2
  have hq1_iff :
      Integrable
          (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            ‖f_dec (f_enc q.1)‖ ^ 2) (μ ⊗ₘ κ) ↔
        Integrable (fun x ↦ ‖f_dec (f_enc x)‖ ^ 2) μ := by
    have h := (integrable_map_measure (μ := μ ⊗ₘ κ)
      hdec_meas.aestronglyMeasurable measurable_fst.aemeasurable).symm
    change Integrable (fun q ↦ ‖f_dec (f_enc q.1)‖ ^ 2) (μ ⊗ₘ κ) ↔
      Integrable (fun x ↦ ‖f_dec (f_enc x)‖ ^ 2) (μ ⊗ₘ κ).fst at h
    rwa [hfst] at h
  rw [← hq1_iff]
  have hloss_meas : Measurable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖f_dec (f_enc q.1) - q.2‖ ^ 2) :=
    (((hf_dec.comp hf_enc).comp measurable_fst).sub measurable_snd).norm.pow_const 2
  have hq1_meas : Measurable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖f_dec (f_enc q.1)‖ ^ 2) :=
    hdec_meas.comp measurable_fst
  refine ⟨fun hloss ↦ ?_, fun hq1 ↦ ?_⟩
  · refine ((hloss.const_mul 2).add (hy_sq.const_mul 2)).mono' hq1_meas.aestronglyMeasurable
      (ae_of_all _ fun q ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htri : ‖f_dec (f_enc q.1)‖ ≤ ‖f_dec (f_enc q.1) - q.2‖ + ‖q.2‖ := by
      simpa only [sub_add_cancel] using norm_add_le (f_dec (f_enc q.1) - q.2) q.2
    have hsq : (‖f_dec (f_enc q.1) - q.2‖ + ‖q.2‖) ^ 2 ≤
        2 * ‖f_dec (f_enc q.1) - q.2‖ ^ 2 + 2 * ‖q.2‖ ^ 2 := by
      nlinarith [sq_nonneg (‖f_dec (f_enc q.1) - q.2‖ - ‖q.2‖)]
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
  · refine ((hq1.const_mul 2).add (hy_sq.const_mul 2)).mono' hloss_meas.aestronglyMeasurable
      (ae_of_all _ fun q ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htri : ‖f_dec (f_enc q.1) - q.2‖ ≤ ‖f_dec (f_enc q.1)‖ + ‖q.2‖ :=
      norm_sub_le (f_dec (f_enc q.1)) q.2
    have hsq : (‖f_dec (f_enc q.1)‖ + ‖q.2‖) ^ 2 ≤
        2 * ‖f_dec (f_enc q.1)‖ ^ 2 + 2 * ‖q.2‖ ^ 2 := by
      nlinarith [sq_nonneg (‖f_dec (f_enc q.1)‖ - ‖q.2‖)]
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq

private lemma integrable_condMeanDecoder_sq
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))} [IsMarkovKernel κ]
    {f_enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)} (hf_enc : Measurable f_enc)
    (hy_sq : Integrable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ‖q.2‖ ^ 2) (μ ⊗ₘ κ)) :
    Integrable (fun x ↦ ‖condMeanDecoder μ f_enc κ (f_enc x)‖ ^ 2) μ := by
  let μZ := latentMeasure μ f_enc
  let ν := timeLaggedLevelMeasure μ f_enc κ
  have hmap := map_prodMap_compProd_eq_compProd_timeLaggedLevelMeasure μ κ hf_enc
  have hy_sq_Z : Integrable
      (fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d) ↦ ‖q.2‖ ^ 2) (μZ ⊗ₘ ν) := by
    rw [← hmap]
    exact (integrable_map_measure (measurable_snd.norm.pow_const 2).aestronglyMeasurable
      (hf_enc.prodMap measurable_id).aemeasurable).mpr hy_sq
  have hae_fiber : ∀ᵐ z ∂μZ, Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) (ν z) :=
    hy_sq_Z.ae_of_compProd
  have hmom_int : Integrable (fun z ↦ ∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 2 ∂(ν z)) μZ :=
    hy_sq_Z.integral_compProd
  have hm_Z_int : Integrable (fun z ↦ ‖condMeanDecoder μ f_enc κ z‖ ^ 2) μZ := by
    refine hmom_int.mono'
      ((measurable_condMeanDecoder μ f_enc κ).norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hae_fiber] with z hz
    have hz0 :
        Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖(0 : EuclideanSpace ℝ (Fin d)) - y‖ ^ 2)
          (ν z) := by
      simpa only [zero_sub, norm_neg] using hz
    have hfv := (fiberwise_bias_variance hz0).2.2
    simp only [zero_sub, norm_neg] at hfv
    rw [Real.norm_of_nonneg (sq_nonneg _), condMeanDecoder_apply]
    linarith [integral_nonneg (μ := ν z) fun y ↦ sq_nonneg ‖y - ∫ w, w ∂(ν z)‖]
  exact (integrable_map_measure
    ((measurable_condMeanDecoder μ f_enc κ).norm.pow_const 2).aestronglyMeasurable
    hf_enc.aemeasurable).mp hm_Z_int

/-- Optimal decoder characterization for the time-lagged autoencoder loss: for any measurable
encoder $f_{\mathrm{enc}}$ and square-integrable future state under $\mu \otimes \kappa$, the
conditional expectation decoder
$f^*_{\mathrm{dec}}(z) = \mathbb{E}_{y \sim \mu^{f_{\mathrm{enc}}}_{z,\tau}}[y]$
attains the minimum expected reconstruction error
$\int \mathrm{Var}_{\mu^{f_{\mathrm{enc}}}_{z,\tau}}(y)\,
\mathrm{d}\widetilde{\mu}^{f_{\mathrm{enc}}}(z)$
over all measurable decoders $f_{\mathrm{dec}}$ with
$f_{\mathrm{dec}} \circ f_{\mathrm{enc}} \in L^2(\mu)$,
and any minimizer agrees $\widetilde{\mu}^{f_{\mathrm{enc}}}$-almost everywhere with
$f^*_{\mathrm{dec}}$. -/
theorem isLeast_expectedTimeLaggedAELoss_decoder
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))} [IsMarkovKernel κ]
    {f_enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)} (hf_enc : Measurable f_enc)
    (hy_sq : Integrable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ‖q.2‖ ^ 2) (μ ⊗ₘ κ)) :
    IsLeast
      {L : ℝ | ∃ f_dec : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
        Measurable f_dec ∧ Integrable (fun x ↦ ‖f_dec (f_enc x)‖ ^ 2) μ ∧
        L = ∫ x, (∫ y, ‖f_dec (f_enc x) - y‖ ^ 2 ∂κ x) ∂μ}
      (∫ z, condVarTimeLagged μ f_enc κ z ∂(latentMeasure μ f_enc)) ∧
    (∀ f_dec : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
      Measurable f_dec → Integrable (fun x ↦ ‖f_dec (f_enc x)‖ ^ 2) μ →
      (∫ x, (∫ y, ‖f_dec (f_enc x) - y‖ ^ 2 ∂κ x) ∂μ =
        ∫ z, condVarTimeLagged μ f_enc κ z ∂(latentMeasure μ f_enc) ↔
        f_dec =ᵐ[latentMeasure μ f_enc] condMeanDecoder μ f_enc κ)) := by
  let m := condMeanDecoder μ f_enc κ
  have hm_meas : Measurable m := measurable_condMeanDecoder μ f_enc κ
  have hm_sq : Integrable (fun x ↦ ‖m (f_enc x)‖ ^ 2) μ :=
    integrable_condMeanDecoder_sq hf_enc hy_sq
  have hm_loss_int :
      Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖m (f_enc q.1) - q.2‖ ^ 2) (μ ⊗ₘ κ) :=
    (integrable_loss_iff_integrable_decoder_sq hf_enc hy_sq hm_meas).mpr hm_sq
  have hm_eq :
      ∫ x, (∫ y, ‖m (f_enc x) - y‖ ^ 2 ∂κ x) ∂μ =
        ∫ z, condVarTimeLagged μ f_enc κ z ∂(latentMeasure μ f_enc) := by
    rw [expectedTimeLaggedAELoss_eq_disintegrated hf_enc hm_meas hm_loss_int,
      expectedTimeLaggedAELoss_bias_variance hf_enc hm_meas hm_loss_int]
    simp [m]
  have huniq :
      ∀ f_dec : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
        Measurable f_dec → Integrable (fun x ↦ ‖f_dec (f_enc x)‖ ^ 2) μ →
        (∫ x, (∫ y, ‖f_dec (f_enc x) - y‖ ^ 2 ∂κ x) ∂μ =
          ∫ z, condVarTimeLagged μ f_enc κ z ∂(latentMeasure μ f_enc) ↔
          f_dec =ᵐ[latentMeasure μ f_enc] m) := by
    intro f_dec hf_dec hf_dec_sq
    have hloss_int := (integrable_loss_iff_integrable_decoder_sq hf_enc hy_sq hf_dec).mpr hf_dec_sq
    obtain ⟨_, hbias_int, hbv⟩ := integrable_condVar_and_bias hf_enc hf_dec hloss_int
    rw [expectedTimeLaggedAELoss_eq_disintegrated hf_enc hf_dec hloss_int, hbv]
    change (∫ z, condVarTimeLagged μ f_enc κ z ∂(latentMeasure μ f_enc)) +
        ∫ z, ‖f_dec z - m z‖ ^ 2 ∂(latentMeasure μ f_enc) =
      ∫ z, condVarTimeLagged μ f_enc κ z ∂(latentMeasure μ f_enc) ↔
      f_dec =ᵐ[latentMeasure μ f_enc] m
    rw [add_eq_left, integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hbias_int]
    refine ⟨fun hae ↦ hae.mono fun z hz ↦ ?_, fun hae ↦ hae.mono fun z hz ↦ ?_⟩
    · dsimp only [Pi.zero_apply] at hz
      rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hz
      exact hz
    · dsimp only [Pi.zero_apply]
      rw [hz, sub_self, norm_zero, sq_eq_zero_iff]
  refine ⟨⟨⟨m, hm_meas, hm_sq, hm_eq.symm⟩, ?_⟩, huniq⟩
  rintro L ⟨f_dec, hf_dec, hf_dec_sq, rfl⟩
  have hloss_int := (integrable_loss_iff_integrable_decoder_sq hf_enc hy_sq hf_dec).mpr hf_dec_sq
  rw [expectedTimeLaggedAELoss_eq_disintegrated hf_enc hf_dec hloss_int,
    expectedTimeLaggedAELoss_bias_variance hf_enc hf_dec hloss_int]
  linarith [integral_nonneg (μ := latentMeasure μ f_enc)
    fun z ↦ sq_nonneg ‖f_dec z - condMeanDecoder μ f_enc κ z‖]

/-- Zero-lag ($\tau = 0$, $\kappa = \mathrm{Kernel.id}$) specialization of
`isLeast_expectedTimeLaggedAELoss_decoder`: the optimal decoder for the standard autoencoder
objective $\int \|f_{\mathrm{dec}}(f_{\mathrm{enc}}(x)) - x\|^2\,\mathrm{d}\mu(x)$ is the
level-set conditional expectation $z \mapsto \int x\,\mathrm{d}\mu^{f_{\mathrm{enc}}}_z(x)$,
attaining the minimum $\int \mathrm{Var}_{\mu^{f_{\mathrm{enc}}}_z}(x)\,
\mathrm{d}\widetilde{\mu}^{f_{\mathrm{enc}}}(z)$ and unique
$\widetilde{\mu}^{f_{\mathrm{enc}}}$-almost everywhere. -/
theorem isLeast_expectedAELoss_decoder_zero_lag
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {f_enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)} (hf_enc : Measurable f_enc)
    (hx_sq : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) μ) :
    IsLeast
      {L : ℝ | ∃ f_dec : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
        Measurable f_dec ∧ Integrable (fun x ↦ ‖f_dec (f_enc x)‖ ^ 2) μ ∧
        L = ∫ x, ‖f_dec (f_enc x) - x‖ ^ 2 ∂μ}
      (∫ z, (∫ x, ‖x - ∫ w, w ∂(levelSetCondMeasure μ f_enc z)‖ ^ 2
        ∂(levelSetCondMeasure μ f_enc z)) ∂(latentMeasure μ f_enc)) ∧
    (∀ f_dec : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
      Measurable f_dec → Integrable (fun x ↦ ‖f_dec (f_enc x)‖ ^ 2) μ →
      (∫ x, ‖f_dec (f_enc x) - x‖ ^ 2 ∂μ =
        ∫ z, (∫ x, ‖x - ∫ w, w ∂(levelSetCondMeasure μ f_enc z)‖ ^ 2
          ∂(levelSetCondMeasure μ f_enc z)) ∂(latentMeasure μ f_enc) ↔
        f_dec =ᵐ[latentMeasure μ f_enc]
          fun z ↦ ∫ x, x ∂(levelSetCondMeasure μ f_enc z))) := by
  let κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) := Kernel.id
  have hy_sq :
      Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ‖q.2‖ ^ 2)
        (μ ⊗ₘ κ) := by
    rw [Measure.compProd_id]
    exact (integrable_map_measure (measurable_snd.norm.pow_const 2).aestronglyMeasurable
      (measurable_id.prodMk measurable_id).aemeasurable).mpr hx_sq
  have hker_eq : timeLaggedLevelMeasure μ f_enc κ = levelSetCondMeasure μ f_enc := by
    rw [timeLaggedLevelMeasure_def, Kernel.id_comp]
  have hmean_eq :
      condMeanDecoder μ f_enc κ = fun z ↦ ∫ x, x ∂(levelSetCondMeasure μ f_enc z) := by
    ext z
    rw [condMeanDecoder_apply, hker_eq]
  have hvar_eq :
      condVarTimeLagged μ f_enc κ =
        fun z ↦ ∫ x, ‖x - ∫ w, w ∂(levelSetCondMeasure μ f_enc z)‖ ^ 2
          ∂(levelSetCondMeasure μ f_enc z) := by
    ext z
    rw [condVarTimeLagged_apply, hker_eq, hmean_eq]
  have hloss_eq :
      ∀ f_dec : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
        (∫ x, (∫ y, ‖f_dec (f_enc x) - y‖ ^ 2 ∂κ x) ∂μ) =
          ∫ x, ‖f_dec (f_enc x) - x‖ ^ 2 ∂μ := fun f_dec ↦ by
    refine integral_congr_ae (ae_of_all μ fun x ↦ ?_)
    dsimp only
    rw [Kernel.id_apply, integral_dirac]
  have hmain := isLeast_expectedTimeLaggedAELoss_decoder (κ := κ) hf_enc hy_sq
  simpa only [hvar_eq, hmean_eq, hloss_eq] using hmain

/-- Lower bound on the expected time-lagged autoencoder loss by the conditional trace variance:
$\int \mathrm{Var}_{\mu^{f_{\mathrm{enc}}}_{z,\tau}}(y)\,
\mathrm{d}\widetilde{\mu}^{f_{\mathrm{enc}}}(z)
\le \int \int \|f_{\mathrm{dec}}(f_{\mathrm{enc}}(x)) - y\|^2\,\mathrm{d}\kappa(x, y)\,
\mathrm{d}\mu(x)$. -/
theorem expectedTimeLaggedAELoss_ge_condVar
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))} [IsMarkovKernel κ]
    {f_enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)} (hf_enc : Measurable f_enc)
    {f_dec : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d)} (hf_dec : Measurable f_dec)
    (hint : Integrable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖f_dec (f_enc q.1) - q.2‖ ^ 2) (μ ⊗ₘ κ)) :
    ∫ z, condVarTimeLagged μ f_enc κ z ∂(latentMeasure μ f_enc) ≤
      ∫ x, (∫ y, ‖f_dec (f_enc x) - y‖ ^ 2 ∂κ x) ∂μ := by
  rw [expectedTimeLaggedAELoss_eq_disintegrated hf_enc hf_dec hint,
    expectedTimeLaggedAELoss_bias_variance hf_enc hf_dec hint]
  linarith [integral_nonneg (μ := latentMeasure μ f_enc)
    fun z ↦ sq_nonneg ‖f_dec z - condMeanDecoder μ f_enc κ z‖]

/-- Infimum over measurable square-integrable decoders equals the expected conditional variance:
$\inf_{f_{\mathrm{dec}}} \mathbb{E}[\|f_{\mathrm{dec}}(f_{\mathrm{enc}}(x)) - y\|^2] =
\mathbb{E}_{z \sim \widetilde{\mu}^{f_{\mathrm{enc}}}}
[\mathrm{Var}_{\mu^{f_{\mathrm{enc}}}_{z,\tau}}(y)]$. -/
theorem sInf_expectedTimeLaggedAELoss_eq
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))} [IsMarkovKernel κ]
    {f_enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)} (hf_enc : Measurable f_enc)
    (hy_sq : Integrable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ‖q.2‖ ^ 2) (μ ⊗ₘ κ)) :
    sInf
      {L : ℝ | ∃ f_dec : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
        Measurable f_dec ∧ Integrable (fun x ↦ ‖f_dec (f_enc x)‖ ^ 2) μ ∧
        L = ∫ x, (∫ y, ‖f_dec (f_enc x) - y‖ ^ 2 ∂κ x) ∂μ} =
      ∫ z, condVarTimeLagged μ f_enc κ z ∂(latentMeasure μ f_enc) :=
  (isLeast_expectedTimeLaggedAELoss_decoder hf_enc hy_sq).1.csInf_eq

end ConditionalDisintegration

/-! ### 4. Section 4 Concrete 2D Molecular Potentials (Examples 1 & 2) -/

section Concrete2DPotentials

private def coordCLM (d : ℕ) (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i

private lemma contDiff_coord {d : ℕ} (i : Fin d) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) :=
  (coordCLM d i).contDiff

private lemma norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_two]

private lemma integrable_exp_neg_mul_norm_sq {d : ℕ} {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-b * ‖x‖ ^ 2)) volume := by
  have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b := (b : ℂ))
    (by simpa using hb) 0 (0 : EuclideanSpace ℝ (Fin d))
  have hre : Integrable
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        Complex.reCLM
          (Complex.exp (-(b : ℂ) * ‖x‖ ^ 2 + 0 * ⟪(0 : EuclideanSpace ℝ (Fin d)), x⟫_ℝ)))
      volume :=
    Complex.reCLM.integrable_comp hc
  refine hre.congr (ae_of_all volume fun x ↦ ?_)
  change (Complex.exp (-(b : ℂ) * (‖x‖ : ℂ) ^ 2 + 0 * ⟪(0 : EuclideanSpace ℝ (Fin d)), x⟫_ℝ)).re =
    Real.exp (-b * ‖x‖ ^ 2)
  rw [zero_mul, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
    ← Complex.ofReal_exp, Complex.ofReal_re]

private lemma integrable_gibbsDensity_of_quadratic_lower_bound {d : ℕ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : Continuous V)
    {β c M : ℝ} (hβ : 0 < β) (hc : 0 < c) (hbound : ∀ x, c * ‖x‖ ^ 2 - M ≤ V x) :
    Integrable (gibbsDensity V β) volume := by
  refine ((integrable_exp_neg_mul_norm_sq (d := d) (mul_pos hβ hc)).const_mul
    (Real.exp (β * M))).mono' (continuous_gibbsDensity hV).aestronglyMeasurable
    (ae_of_all volume fun x ↦ ?_)
  rw [Real.norm_of_nonneg (gibbsDensity_pos V β x).le, gibbsDensity_apply, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  nlinarith [hbound x]

private lemma integrable_norm_sq_gibbsMeasure_of_quadratic_lower_bound {d : ℕ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : Continuous V)
    {β c M : ℝ} (hβ : 0 < β) (hc : 0 < c) (hbound : ∀ x, c * ‖x‖ ^ 2 - M ≤ V x)
    (hint_V : Integrable (gibbsDensity V β) volume) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) (gibbsMeasure V β) := by
  have hZ : 0 < gibbsPartition V β := gibbsPartition_pos hV hint_V
  have hρ_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (gibbsPartition V β)⁻¹ * gibbsDensity V β x) :=
    (continuous_gibbsDensity hV).measurable.const_mul _
  have hρ_nn : ∀ x, 0 ≤ (gibbsPartition V β)⁻¹ * gibbsDensity V β x := fun x ↦
    mul_nonneg (inv_nonneg.mpr hZ.le) (gibbsDensity_pos V β x).le
  change Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)
    (volume.withDensity (fun x ↦ ENNReal.ofReal ((gibbsPartition V β)⁻¹ * gibbsDensity V β x)))
  rw [TauCeti.Probability.integrable_withDensity_ofReal_iff hρ_meas.aemeasurable
    (ae_of_all volume hρ_nn)]
  set a : ℝ := β * c
  have ha : 0 < a := mul_pos hβ hc
  have ha_half : 0 < a / 2 := half_pos ha
  have hmeas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        ((gibbsPartition V β)⁻¹ * gibbsDensity V β x) • ‖x‖ ^ 2) volume :=
    ((continuous_gibbsDensity hV).const_mul _).aestronglyMeasurable.smul
      (continuous_norm.pow 2).aestronglyMeasurable
  refine ((integrable_exp_neg_mul_norm_sq (d := d) ha_half).const_mul
    ((gibbsPartition V β)⁻¹ * Real.exp (β * M) * (2 / a))).mono' hmeas
    (ae_of_all volume fun x ↦ ?_)
  rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (hρ_nn x) (sq_nonneg _))]
  have hexp_u : a / 2 * ‖x‖ ^ 2 ≤ Real.exp (a / 2 * ‖x‖ ^ 2) := by
    linarith [Real.add_one_le_exp (a / 2 * ‖x‖ ^ 2)]
  have hnorm_le : ‖x‖ ^ 2 ≤ (2 / a) * Real.exp (a / 2 * ‖x‖ ^ 2) := by
    have h1 : ‖x‖ ^ 2 = (2 / a) * (a / 2 * ‖x‖ ^ 2) := by field_simp [ha.ne']
    nth_rw 1 [h1]
    exact mul_le_mul_of_nonneg_left hexp_u (by positivity)
  have hgibbs_le : gibbsDensity V β x ≤ Real.exp (β * M) * Real.exp (-a * ‖x‖ ^ 2) := by
    rw [gibbsDensity_apply, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [hbound x])
  have hprod_exp : Real.exp (-a * ‖x‖ ^ 2) * Real.exp (a / 2 * ‖x‖ ^ 2) =
      Real.exp (-(a / 2) * ‖x‖ ^ 2) := by
    rw [← Real.exp_add]
    ring_nf
  calc (gibbsPartition V β)⁻¹ * gibbsDensity V β x * ‖x‖ ^ 2
      ≤ (gibbsPartition V β)⁻¹ * (Real.exp (β * M) * Real.exp (-a * ‖x‖ ^ 2)) *
          ((2 / a) * Real.exp (a / 2 * ‖x‖ ^ 2)) := by gcongr
    _ = (gibbsPartition V β)⁻¹ * Real.exp (β * M) * (2 / a) *
          (Real.exp (-a * ‖x‖ ^ 2) * Real.exp (a / 2 * ‖x‖ ^ 2)) := by ring
    _ = (gibbsPartition V β)⁻¹ * Real.exp (β * M) * (2 / a) *
          Real.exp (-(a / 2) * ‖x‖ ^ 2) := by rw [hprod_exp]

/-- Two-dimensional curved double-well potential from Section 4.1 ($\epsilon = 0.5$, $\beta = 4$):
$V_1(x_1, x_2) = (x_1^2 - 1)^2 + 2 (x_1^2 + x_2 - 1)^2$. -/
def example1Potential (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0 ^ 2 - 1) ^ 2 + 2 * (x 0 ^ 2 + x 1 - 1) ^ 2

/-- Definitional unfolding of `example1Potential`. -/
theorem example1Potential_def (x : EuclideanSpace ℝ (Fin 2)) :
    example1Potential x = (x 0 ^ 2 - 1) ^ 2 + 2 * (x 0 ^ 2 + x 1 - 1) ^ 2 := rfl

/-- Pointwise evaluation of `example1Potential`. -/
@[simp, grind =]
theorem example1Potential_apply (x : EuclideanSpace ℝ (Fin 2)) :
    example1Potential x = (x 0 ^ 2 - 1) ^ 2 + 2 * (x 0 ^ 2 + x 1 - 1) ^ 2 := rfl

/-- Smoothness ($C^\infty$) of `example1Potential`. -/
theorem contDiff_example1Potential : ContDiff ℝ ⊤ example1Potential := by
  have hx0 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := contDiff_coord 0
  have hx1 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := contDiff_coord 1
  exact (((hx0.pow 2).sub contDiff_const).pow 2).add
    (contDiff_const.mul ((((hx0.pow 2).add hx1).sub contDiff_const).pow 2))

/-- Coercive quadratic lower bound for `example1Potential`:
$\frac{1}{3} \|x\|^2 - \frac{5}{12} \le V_1(x)$ for all $x \in \mathbb{R}^2$. -/
theorem example1Potential_lower_bound (x : EuclideanSpace ℝ (Fin 2)) :
    (3 : ℝ)⁻¹ * ‖x‖ ^ 2 - 5 / 12 ≤ example1Potential x := by
  rw [norm_sq_fin2, example1Potential_apply]
  nlinarith [sq_nonneg (18 * x 0 ^ 2 - 23), sq_nonneg (5 * x 1 + 6 * (x 0 ^ 2 - 1))]

/-- Lebesgue integrability of the Boltzmann–Gibbs weight $\exp(-4 V_1(x))$ on $\mathbb{R}^2$. -/
theorem integrable_gibbsDensity_example1 :
    Integrable (gibbsDensity example1Potential 4) volume :=
  integrable_gibbsDensity_of_quadratic_lower_bound contDiff_example1Potential.continuous
    (by norm_num) (by norm_num) example1Potential_lower_bound

/-- `gibbsMeasure example1Potential 4` is a probability measure on $\mathbb{R}^2$. -/
instance isProbabilityMeasure_gibbsMeasure_example1 :
    IsProbabilityMeasure (gibbsMeasure example1Potential 4) :=
  isProbabilityMeasure_gibbsMeasure contDiff_example1Potential.continuous
    integrable_gibbsDensity_example1

/-- Finite second moment $\int \|x\|^2\,\mathrm{d}\mu_1(x) < \infty$ for `example1Potential` at
inverse temperature $\beta = 4$. -/
theorem integrable_norm_sq_gibbsMeasure_example1 :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) (gibbsMeasure example1Potential 4) :=
  integrable_norm_sq_gibbsMeasure_of_quadratic_lower_bound contDiff_example1Potential.continuous
    (by norm_num) (by norm_num) example1Potential_lower_bound integrable_gibbsDensity_example1

/-- Optimal autoencoder decoder characterization for the concrete 2D curved double-well potential
`example1Potential` at inverse temperature $\beta = 4$. -/
theorem isLeast_expectedAELoss_decoder_example1 {k : ℕ}
    {f_enc : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin k)} (hf_enc : Measurable f_enc) :
    IsLeast
      {L : ℝ | ∃ f_dec : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin 2),
        Measurable f_dec ∧
        Integrable (fun x ↦ ‖f_dec (f_enc x)‖ ^ 2) (gibbsMeasure example1Potential 4) ∧
        L = ∫ x, ‖f_dec (f_enc x) - x‖ ^ 2 ∂(gibbsMeasure example1Potential 4)}
      (∫ z, (∫ x, ‖x - ∫ w, w ∂(levelSetCondMeasure (gibbsMeasure example1Potential 4) f_enc z)‖ ^ 2
        ∂(levelSetCondMeasure (gibbsMeasure example1Potential 4) f_enc z))
        ∂(latentMeasure (gibbsMeasure example1Potential 4) f_enc)) ∧
    (∀ f_dec : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin 2),
      Measurable f_dec →
      Integrable (fun x ↦ ‖f_dec (f_enc x)‖ ^ 2) (gibbsMeasure example1Potential 4) →
      (∫ x, ‖f_dec (f_enc x) - x‖ ^ 2 ∂(gibbsMeasure example1Potential 4) =
        ∫ z, (∫ x,
          ‖x - ∫ w, w ∂(levelSetCondMeasure (gibbsMeasure example1Potential 4) f_enc z)‖ ^ 2
          ∂(levelSetCondMeasure (gibbsMeasure example1Potential 4) f_enc z))
          ∂(latentMeasure (gibbsMeasure example1Potential 4) f_enc) ↔
        f_dec =ᵐ[latentMeasure (gibbsMeasure example1Potential 4) f_enc]
          fun z ↦ ∫ x, x ∂(levelSetCondMeasure (gibbsMeasure example1Potential 4) f_enc z))) :=
  isLeast_expectedAELoss_decoder_zero_lag hf_enc integrable_norm_sq_gibbsMeasure_example1

/-- Two-dimensional asymmetric double-well potential from Section 4.2 ($\beta = 1.5 = 3/2$):
$V_2(x_1, x_2) = \frac{e^{\frac{3}{2} x_2^2}}{1 + e^{5(x_1^2 - 1)}}
- 4 e^{-4(x_1 - 2)^2 - \frac{2}{5} x_2^2}
- 5 e^{-4(x_1 + 2)^2 - \frac{2}{5} x_2^2}
+ \frac{1}{5}(x_1^4 + x_2^4)
+ \frac{1}{2} e^{-2 x_1^2}$. -/
def example2Potential (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (3 / 2 * x 1 ^ 2) / (1 + Real.exp (5 * (x 0 ^ 2 - 1))) -
    4 * Real.exp (-4 * (x 0 - 2) ^ 2 - 2 / 5 * x 1 ^ 2) -
    5 * Real.exp (-4 * (x 0 + 2) ^ 2 - 2 / 5 * x 1 ^ 2) +
    1 / 5 * (x 0 ^ 4 + x 1 ^ 4) +
    1 / 2 * Real.exp (-2 * x 0 ^ 2)

/-- Definitional unfolding of `example2Potential`. -/
theorem example2Potential_def (x : EuclideanSpace ℝ (Fin 2)) :
    example2Potential x =
      Real.exp (3 / 2 * x 1 ^ 2) / (1 + Real.exp (5 * (x 0 ^ 2 - 1))) -
        4 * Real.exp (-4 * (x 0 - 2) ^ 2 - 2 / 5 * x 1 ^ 2) -
        5 * Real.exp (-4 * (x 0 + 2) ^ 2 - 2 / 5 * x 1 ^ 2) +
        1 / 5 * (x 0 ^ 4 + x 1 ^ 4) +
        1 / 2 * Real.exp (-2 * x 0 ^ 2) := rfl

/-- Pointwise evaluation of `example2Potential`. -/
@[simp, grind =]
theorem example2Potential_apply (x : EuclideanSpace ℝ (Fin 2)) :
    example2Potential x =
      Real.exp (3 / 2 * x 1 ^ 2) / (1 + Real.exp (5 * (x 0 ^ 2 - 1))) -
        4 * Real.exp (-4 * (x 0 - 2) ^ 2 - 2 / 5 * x 1 ^ 2) -
        5 * Real.exp (-4 * (x 0 + 2) ^ 2 - 2 / 5 * x 1 ^ 2) +
        1 / 5 * (x 0 ^ 4 + x 1 ^ 4) +
        1 / 2 * Real.exp (-2 * x 0 ^ 2) := rfl

/-- Smoothness ($C^\infty$) of `example2Potential`. -/
theorem contDiff_example2Potential : ContDiff ℝ ⊤ example2Potential := by
  have hx0 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := contDiff_coord 0
  have hx1 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := contDiff_coord 1
  have ht1 : ContDiff ℝ ⊤
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        Real.exp (3 / 2 * x 1 ^ 2) / (1 + Real.exp (5 * (x 0 ^ 2 - 1)))) :=
    ContDiff.div
      (Real.contDiff_exp.comp (contDiff_const.mul (hx1.pow 2)))
      (contDiff_const.add (Real.contDiff_exp.comp
        (contDiff_const.mul ((hx0.pow 2).sub contDiff_const))))
      (fun x ↦ ne_of_gt (by positivity))
  have ht2 : ContDiff ℝ ⊤
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        4 * Real.exp (-4 * (x 0 - 2) ^ 2 - 2 / 5 * x 1 ^ 2)) :=
    contDiff_const.mul (Real.contDiff_exp.comp
      ((contDiff_const.mul ((hx0.sub contDiff_const).pow 2)).sub
        (contDiff_const.mul (hx1.pow 2))))
  have ht3 : ContDiff ℝ ⊤
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        5 * Real.exp (-4 * (x 0 + 2) ^ 2 - 2 / 5 * x 1 ^ 2)) :=
    contDiff_const.mul (Real.contDiff_exp.comp
      ((contDiff_const.mul ((hx0.add contDiff_const).pow 2)).sub
        (contDiff_const.mul (hx1.pow 2))))
  have ht4 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 / 5 * (x 0 ^ 4 + x 1 ^ 4)) :=
    contDiff_const.mul ((hx0.pow 4).add (hx1.pow 4))
  have ht5 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 / 2 * Real.exp (-2 * x 0 ^ 2)) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul (hx0.pow 2)))
  exact (((ht1.sub ht2).sub ht3).add ht4).add ht5

/-- Coercive quadratic lower bound for `example2Potential`:
$\frac{1}{5} \|x\|^2 - \frac{91}{10} \le V_2(x)$ for all $x \in \mathbb{R}^2$. -/
theorem example2Potential_lower_bound (x : EuclideanSpace ℝ (Fin 2)) :
    (5 : ℝ)⁻¹ * ‖x‖ ^ 2 - 91 / 10 ≤ example2Potential x := by
  rw [norm_sq_fin2, example2Potential_apply]
  have h1 : 0 ≤ Real.exp (3 / 2 * x 1 ^ 2) / (1 + Real.exp (5 * (x 0 ^ 2 - 1))) := by positivity
  have h2 : Real.exp (-4 * (x 0 - 2) ^ 2 - 2 / 5 * x 1 ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x 0 - 2), sq_nonneg (x 1)])
  have h3 : Real.exp (-4 * (x 0 + 2) ^ 2 - 2 / 5 * x 1 ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x 0 + 2), sq_nonneg (x 1)])
  have h5 : 0 ≤ 1 / 2 * Real.exp (-2 * x 0 ^ 2) := by positivity
  nlinarith [sq_nonneg (x 0 ^ 2 - 1 / 2), sq_nonneg (x 1 ^ 2 - 1 / 2)]

/-- Lebesgue integrability of the Boltzmann–Gibbs weight $\exp(-\frac{3}{2} V_2(x))$ on
$\mathbb{R}^2$. -/
theorem integrable_gibbsDensity_example2 :
    Integrable (gibbsDensity example2Potential (3 / 2)) volume :=
  integrable_gibbsDensity_of_quadratic_lower_bound contDiff_example2Potential.continuous
    (by norm_num) (by norm_num) example2Potential_lower_bound

/-- `gibbsMeasure example2Potential (3 / 2)` is a probability measure on $\mathbb{R}^2$. -/
instance isProbabilityMeasure_gibbsMeasure_example2 :
    IsProbabilityMeasure (gibbsMeasure example2Potential (3 / 2)) :=
  isProbabilityMeasure_gibbsMeasure contDiff_example2Potential.continuous
    integrable_gibbsDensity_example2

/-- Finite second moment $\int \|x\|^2\,\mathrm{d}\mu_2(x) < \infty$ for `example2Potential` at
inverse temperature $\beta = 3/2$. -/
theorem integrable_norm_sq_gibbsMeasure_example2 :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2)
      (gibbsMeasure example2Potential (3 / 2)) :=
  integrable_norm_sq_gibbsMeasure_of_quadratic_lower_bound contDiff_example2Potential.continuous
    (by norm_num) (by norm_num) example2Potential_lower_bound integrable_gibbsDensity_example2

/-- Optimal autoencoder decoder characterization for the concrete 2D asymmetric double-well
potential `example2Potential` at inverse temperature $\beta = 3/2$. -/
theorem isLeast_expectedAELoss_decoder_example2 {k : ℕ}
    {f_enc : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin k)} (hf_enc : Measurable f_enc) :
    IsLeast
      {L : ℝ | ∃ f_dec : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin 2),
        Measurable f_dec ∧
        Integrable (fun x ↦ ‖f_dec (f_enc x)‖ ^ 2) (gibbsMeasure example2Potential (3 / 2)) ∧
        L = ∫ x, ‖f_dec (f_enc x) - x‖ ^ 2 ∂(gibbsMeasure example2Potential (3 / 2))}
      (∫ z, (∫ x,
        ‖x - ∫ w, w ∂(levelSetCondMeasure (gibbsMeasure example2Potential (3 / 2)) f_enc z)‖ ^ 2
        ∂(levelSetCondMeasure (gibbsMeasure example2Potential (3 / 2)) f_enc z))
        ∂(latentMeasure (gibbsMeasure example2Potential (3 / 2)) f_enc)) ∧
    (∀ f_dec : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin 2),
      Measurable f_dec →
      Integrable (fun x ↦ ‖f_dec (f_enc x)‖ ^ 2) (gibbsMeasure example2Potential (3 / 2)) →
      (∫ x, ‖f_dec (f_enc x) - x‖ ^ 2 ∂(gibbsMeasure example2Potential (3 / 2)) =
        ∫ z, (∫ x,
          ‖x - ∫ w, w ∂(levelSetCondMeasure (gibbsMeasure example2Potential (3 / 2)) f_enc z)‖ ^ 2
          ∂(levelSetCondMeasure (gibbsMeasure example2Potential (3 / 2)) f_enc z))
          ∂(latentMeasure (gibbsMeasure example2Potential (3 / 2)) f_enc) ↔
        f_dec =ᵐ[latentMeasure (gibbsMeasure example2Potential (3 / 2)) f_enc]
          fun z ↦
            ∫ x, x ∂(levelSetCondMeasure (gibbsMeasure example2Potential (3 / 2)) f_enc z))) :=
  isLeast_expectedAELoss_decoder_zero_lag hf_enc integrable_norm_sq_gibbsMeasure_example2

end Concrete2DPotentials

end Papers.arxiv_2307_00365

end
