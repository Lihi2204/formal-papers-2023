module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin Renganathan, Kade E. Carlson,
   "qPOTS: Efficient batch multiobjective Bayesian optimization via Pareto optimal Thompson
   sampling", arXiv:2310.15788, https://arxiv.org/abs/2310.15788. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2310_15788.Convergence

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Smooth Covariance Kernels and Gaussian Processes for `arXiv:2310.15788`

This module constructs the smooth covariance kernels and Gaussian process models used in the
theoretical analysis, intended-domain benchmarks, and discrepancy witnesses of Renganathan and
Carlson, *qPOTS: Efficient Batch Multiobjective Bayesian Optimization via Pareto Optimal Thompson
Sampling* (`arXiv:2310.15788`):

1. **Squared-exponential covariance kernel (`sqExpKernel`)**: unit-variance RBF kernel
   $k_{\mathrm{SE}}(x, y) = \exp(-\frac{1}{2} \|x - y\|^2)$ on `EuclideanSpace ℝ (Fin d)`
   (Assumption `ass:lipschitz`), with joint continuity, covariance-kernel positivity
   (`isCovarianceKernel_sqExp`), and strict positive definiteness on pairwise distinct sites
   (`posDef_kernelGramMatrix_sqExp`).
2. **Smooth stationary cosine Gaussian process (`cosKernel`, `stdGauss2D`, `cosGP`)**:
   $C^\infty$-path centered Gaussian process
   $f(x, \omega) = \omega_0 \cos(x_0) + \omega_1 \sin(x_0)$ with $C^\infty$ covariance
   $k(x, y) = \cos(x_0 - y_0)$ satisfying the global Lipschitz tail bound
   $\mathbb{P}(|f(x) - f(x')| > L \|x - x'\|) \le e^{-L^2 / 2}$ for all $L > 0$
   (`cosGP_ass_lipschitz`).
3. **$C^\infty$-transition local hybrid kernel (`smoothStep`, `localHybridKernel`)**:
   unit-variance $C^\infty$ covariance kernel
   $k(x, y) = \cos(\phi(x_0) - \phi(y_0)) \exp(-\frac{1}{4} \|x - y\|^2)$ built from
   `Real.smoothTransition`, whose canonical Gaussian process satisfies Assumption `ass:lipschitz`
   for all $L > 0$, has strictly positive definite Gram matrices on all pairwise distinct sites,
   and has exact posterior variance $1$ and zero posterior cross-covariance at $x_0 = 121$
   whenever all observations lie in $(-\infty, 1]$.

## Main declarations

- `Papers.arxiv_2310_15788.sqExpKernel`, `Papers.arxiv_2310_15788.isCovarianceKernel_sqExp`,
  `Papers.arxiv_2310_15788.posDef_kernelGramMatrix_sqExp`
- `Papers.arxiv_2310_15788.pt1D`, `Papers.arxiv_2310_15788.cosKernel`,
  `Papers.arxiv_2310_15788.contDiff_uncurry_cosKernel`,
  `Papers.arxiv_2310_15788.stdGauss2D`, `Papers.arxiv_2310_15788.cosGP`,
  `Papers.arxiv_2310_15788.isGaussianProcess_cosGP`,
  `Papers.arxiv_2310_15788.cosGP_ass_lipschitz`
- `Papers.arxiv_2310_15788.smoothStep`, `Papers.arxiv_2310_15788.contDiff_smoothStep`,
  `Papers.arxiv_2310_15788.localHybridKernel`,
  `Papers.arxiv_2310_15788.contDiff_uncurry_localHybridKernel`,
  `Papers.arxiv_2310_15788.isCovarianceKernel_localHybridKernel`,
  `Papers.arxiv_2310_15788.gpPosteriorVar_localHybridKernel_eq_one`,
  `Papers.arxiv_2310_15788.gpPosteriorCov_localHybridKernel_eq_zero`

## Source correspondence

All references are to `preprint.tex`:
- Section 3 (`\label{ass:lipschitz}`, lines 451–455): `sqExpKernel`, `cosGP`,
  `cosGP_ass_lipschitz`, `localHybridKernel`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` and `Counterexamples.lean`.
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology Matrix

namespace Papers.arxiv_2310_15788

/-! ### 1. Unit-Variance Squared-Exponential Kernel on `ℝ^d` -/

section SqExpKernel

/-- Unit-variance squared-exponential (RBF) covariance kernel
`k_SE(x, y) = exp (-(1 / 2) * ‖x - y‖ ^ 2)` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def sqExpKernel (d : ℕ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  RadialBasis.gaussianKernel (1 / 2 : ℝ) x y

/-- Definitional unfolding of `sqExpKernel`. -/
theorem sqExpKernel_def (d : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    sqExpKernel d x y = Real.exp (-(1 / 2 : ℝ) * ‖x - y‖ ^ 2) := rfl

/-- Diagonal evaluation `sqExpKernel d x x = 1`. -/
@[simp, grind =]
theorem sqExpKernel_self (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : sqExpKernel d x x = 1 :=
  RadialBasis.gaussianKernel_self (1 / 2 : ℝ) x

/-- Symmetry of `sqExpKernel`. -/
theorem sqExpKernel_symm (d : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    sqExpKernel d x y = sqExpKernel d y x :=
  RadialBasis.gaussianKernel_symm (1 / 2 : ℝ) x y

/-- Joint continuity of `sqExpKernel d`. -/
theorem continuous_uncurry_sqExpKernel (d : ℕ) :
    Continuous (Function.uncurry (sqExpKernel d)) :=
  Real.continuous_exp.comp
    (continuous_const.mul (((continuous_fst.sub continuous_snd).norm).pow 2))

/-- For any `n` pairwise distinct sites `sites : Fin n → ℝ^d`, the Gram matrix of
`sqExpKernel d` is strictly positive definite (`Matrix.PosDef`). -/
theorem posDef_kernelGramMatrix_sqExp {d n : ℕ} {sites : Fin n → EuclideanSpace ℝ (Fin d)}
    (hinj : Function.Injective sites) :
    (kernelGramMatrix (sqExpKernel d) sites).PosDef := by
  have hsymm : (kernelGramMatrix (sqExpKernel d) sites).IsHermitian := by
    ext i j; simp [kernelGramMatrix_apply, sqExpKernel_symm]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hsymm, fun c hc ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (hc (Subsingleton.elim c 0)).elim
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hcpd := RadialBasis.isStrictlyCPD_bot_gaussianKernel
      (V := EuclideanSpace ℝ (Fin d)) (t := (1 / 2 : ℝ)) (by norm_num)
    have hpos := (Matrix.isStrictlyCPD_iff.mp hcpd).2 m sites hinj c hc
      (fun p hp ↦ by rw [(Submodule.mem_bot ℝ).mp hp]; simp)
    have hquad : star c ⬝ᵥ (kernelGramMatrix (sqExpKernel d) sites *ᵥ c) =
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), c i * c j * sqExpKernel d (sites i) (sites j) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, kernelGramMatrix_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rwa [hquad]

/-- `sqExpKernel d` is a genuine positive-semidefinite covariance kernel on `ℝ^d`. -/
theorem isCovarianceKernel_sqExp (d : ℕ) : IsCovarianceKernel (sqExpKernel d) := by
  intro I
  classical
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  have hinj : Function.Injective (fun i : Fin (Fintype.card I) ↦ (e i).1) :=
    fun i j hij ↦ e.injective (Subtype.ext hij)
  have hsub : (Matrix.of fun a b : I ↦ sqExpKernel d a.1 b.1) =
      (kernelGramMatrix (sqExpKernel d) (fun i ↦ (e i).1)).submatrix e.symm e.symm := by
    ext a b; simp [Matrix.submatrix, kernelGramMatrix_apply]
  rw [hsub]
  exact (posDef_kernelGramMatrix_sqExp hinj).posSemidef.submatrix e.symm

end SqExpKernel

/-! ### 2. Smooth Stationary Cosine GP -/

section CosineGP

/-- Canonical embedding `t ↦ (t)` of `ℝ` into `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def pt1D (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ t)

/-- Coordinate evaluation of `pt1D`. -/
@[simp, grind =]
theorem pt1D_apply (t : ℝ) (i : Fin 1) : pt1D t i = t := rfl

/-- `pt1D` is continuous. -/
theorem continuous_pt1D : Continuous pt1D :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id)

/-- Euclidean norm of a difference of embedded points in `EuclideanSpace ℝ (Fin 1)`. -/
theorem norm_pt1D_sub (s t : ℝ) : ‖pt1D s - pt1D t‖ = |s - t| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

/-- Euclidean distance between embedded points in `EuclideanSpace ℝ (Fin 1)`. -/
theorem dist_pt1D (s t : ℝ) : dist (pt1D s) (pt1D t) = |s - t| := by
  rw [dist_eq_norm, norm_pt1D_sub]

/-- Stationary $C^\infty$ unit-variance covariance kernel $k(x, y) = \cos(x_0 - y_0)$ on
`EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def cosKernel (x y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.cos (x 0 - y 0)

/-- Definitional unfolding of `cosKernel`. -/
theorem cosKernel_def (x y : EuclideanSpace ℝ (Fin 1)) :
    cosKernel x y = Real.cos (x 0 - y 0) := rfl

/-- Diagonal evaluation `cosKernel x x = 1`. -/
@[simp, grind =]
theorem cosKernel_self (x : EuclideanSpace ℝ (Fin 1)) : cosKernel x x = 1 := by
  simp [cosKernel_def]

/-- `cosKernel` is a genuine covariance kernel on `EuclideanSpace ℝ (Fin 1)`. -/
theorem isCovarianceKernel_cosKernel : IsCovarianceKernel cosKernel := by
  let φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 ![Real.cos (x 0), Real.sin (x 0)]
  have heq : cosKernel = fun x y ↦ inner ℝ (φ x) (φ y) := by
    ext x y; rw [cosKernel_def, Real.cos_sub]
    simp [φ, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]
  rw [heq]
  exact isCovarianceKernel_inner φ

/-- Joint $C^\infty$ smoothness of `cosKernel`. -/
theorem contDiff_uncurry_cosKernel :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry cosKernel) := by
  have h0 : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ p.1 0 - p.2 0) := by
    have heq : (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ p.1 0 - p.2 0) =
        fun p ↦ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) p.1 -
          EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) p.2 := rfl
    rw [heq]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_fst).sub
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_snd)
  exact Real.contDiff_cos.comp h0

/-- The 2×2 identity kernel on `Fin 2` is a covariance kernel. -/
theorem isCovarianceKernel_eye2 :
    IsCovarianceKernel (fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else 0) := fun I ↦ by
  have heq : (Matrix.of fun i j : I ↦ if i.1 = j.1 then (1 : ℝ) else 0) = 1 := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · have hne : i.1 ≠ j.1 := fun h1 ↦ h (Subtype.ext h1)
      simp only [Matrix.of_apply, Matrix.one_apply_ne h, ite_eq_right_iff]
      exact fun heq ↦ (hne heq).elim
  exact heq ▸ Matrix.PosSemidef.one

/-- Canonical 2D standard Gaussian law `gaussianProcessLaw 0 I₂` on `Fin 2 → ℝ`. -/
noncomputable def stdGauss2D : Measure (Fin 2 → ℝ) :=
  gaussianProcessLaw (fun _ : Fin 2 ↦ 0) (fun i j : Fin 2 ↦ if i = j then 1 else 0)
    isCovarianceKernel_eye2

/-- `stdGauss2D` is a probability measure on `Fin 2 → ℝ`. -/
instance instIsProbabilityMeasureStdGauss2D : IsProbabilityMeasure stdGauss2D :=
  instIsProbabilityMeasureGaussianProcessLaw _ _ _

/-- Coordinate marginal of `stdGauss2D` is standard normal `gaussianReal 0 1`. -/
@[simp]
theorem stdGauss2D_map_coord (i : Fin 2) :
    stdGauss2D.map (fun ω : Fin 2 → ℝ ↦ ω i) = gaussianReal 0 1 := by
  simp [stdGauss2D]

/-- Smooth stationary GP sample paths `cosGP x ω = ω 0 * cos (x 0) + ω 1 * sin (x 0)`. -/
noncomputable def cosGP (x : EuclideanSpace ℝ (Fin 1)) (ω : Fin 2 → ℝ) : ℝ :=
  ω 0 * Real.cos (x 0) + ω 1 * Real.sin (x 0)

/-- Definitional unfolding of `cosGP`. -/
theorem cosGP_def (x : EuclideanSpace ℝ (Fin 1)) (ω : Fin 2 → ℝ) :
    cosGP x ω = ω 0 * Real.cos (x 0) + ω 1 * Real.sin (x 0) := rfl

/-- Every sample path `x ↦ cosGP x ω` is $C^\infty$ (in particular $C^2$). -/
theorem contDiff_cosGP_path (ω : Fin 2 → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 1) ↦ cosGP x ω) := by
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) =
        ⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) := by ext x; rfl
    rw [heq]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  exact (contDiff_const.mul (Real.contDiff_cos.comp h0)).add
    (contDiff_const.mul (Real.contDiff_sin.comp h0))

/-- `cosGP` is a Gaussian stochastic process under `stdGauss2D`. -/
theorem isGaussianProcess_cosGP : IsGaussianProcess cosGP stdGauss2D where
  hasGaussianLaw J := by
    classical
    let U : Finset (Fin 2) := Finset.univ
    let L : (↥U → ℝ) →L[ℝ] (J → ℝ) :=
      ContinuousLinearMap.pi fun x ↦
        Real.cos (x.1 0) • ContinuousLinearMap.proj (R := ℝ) ⟨0, Finset.mem_univ 0⟩ +
        Real.sin (x.1 0) • ContinuousLinearMap.proj (R := ℝ) ⟨1, Finset.mem_univ 1⟩
    have hG := ((isGaussianProcess_eval_gaussianProcessLaw (fun _ : Fin 2 ↦ 0)
      (fun i j : Fin 2 ↦ if i = j then 1 else 0) isCovarianceKernel_eye2).hasGaussianLaw
      U).map_fun L
    have heq : (fun ω : Fin 2 → ℝ ↦ L (U.restrict ω)) = fun ω ↦ J.restrict (cosGP · ω) := by
      ext ω x; simp [L, cosGP, mul_comm]
    rwa [heq] at hG

/-- Coordinate projections under `stdGauss2D` follow `gaussianReal 0 1`. -/
theorem hasLaw_coord_stdGauss2D (i : Fin 2) :
    HasLaw (fun ω : Fin 2 → ℝ ↦ ω i) (gaussianReal 0 1) stdGauss2D := by
  have h := hasLaw_eval_gaussianProcessLaw (fun _ : Fin 2 ↦ 0)
    (fun i j : Fin 2 ↦ if i = j then 1 else 0) isCovarianceKernel_eye2 i
  simpa [stdGauss2D] using h

/-- Linear combinations `a * ω 0 + b * ω 1` under `stdGauss2D` are centered Gaussian with
variance `a ^ 2 + b ^ 2`. -/
theorem hasGaussianLaw_lin2_stdGauss2D (a b : ℝ) :
    HasGaussianLaw (fun ω : Fin 2 → ℝ ↦ a * ω 0 + b * ω 1) stdGauss2D ∧
    stdGauss2D[fun ω : Fin 2 → ℝ ↦ a * ω 0 + b * ω 1] = 0 ∧
    Var[fun ω : Fin 2 → ℝ ↦ a * ω 0 + b * ω 1; stdGauss2D] = a ^ 2 + b ^ 2 := by
  let U : Finset (Fin 2) := Finset.univ
  let L : (↥U → ℝ) →L[ℝ] ℝ :=
    a • ContinuousLinearMap.proj (R := ℝ) ⟨0, Finset.mem_univ 0⟩ +
    b • ContinuousLinearMap.proj (R := ℝ) ⟨1, Finset.mem_univ 1⟩
  have hG := ((isGaussianProcess_eval_gaussianProcessLaw (fun _ : Fin 2 ↦ 0)
    (fun i j : Fin 2 ↦ if i = j then 1 else 0) isCovarianceKernel_eye2).hasGaussianLaw
    U).map_fun L
  have heq : (fun ω : Fin 2 → ℝ ↦ L (U.restrict ω)) = fun ω ↦ a * ω 0 + b * ω 1 := by
    ext ω; simp [L]
  rw [heq] at hG
  have h0_mem := (hasLaw_coord_stdGauss2D 0).hasGaussianLaw.memLp_two
  have h1_mem := (hasLaw_coord_stdGauss2D 1).hasGaussianLaw.memLp_two
  have hi (i : Fin 2) : stdGauss2D[fun ω : Fin 2 → ℝ ↦ ω i] = 0 := by simp [stdGauss2D]
  have hv (i : Fin 2) : Var[fun ω : Fin 2 → ℝ ↦ ω i; stdGauss2D] = 1 := by simp [stdGauss2D]
  have hc : cov[fun ω : Fin 2 → ℝ ↦ ω 0, fun ω : Fin 2 → ℝ ↦ ω 1; stdGauss2D] = 0 := by
    simp [stdGauss2D]
  have hmean : stdGauss2D[fun ω : Fin 2 → ℝ ↦ a * ω 0 + b * ω 1] = 0 := by
    have hadd := integral_add ((hasLaw_coord_stdGauss2D 0).hasGaussianLaw.integrable.const_mul a)
      ((hasLaw_coord_stdGauss2D 1).hasGaussianLaw.integrable.const_mul b)
    rw [show ∫ ω, a * ω 0 + b * ω 1 ∂stdGauss2D =
        ∫ ω, (a * ω 0 + b * ω 1) ∂stdGauss2D from rfl, hadd,
      integral_const_mul, integral_const_mul, hi 0, hi 1]; ring
  have hvar : Var[fun ω : Fin 2 → ℝ ↦ a * ω 0 + b * ω 1; stdGauss2D] = a ^ 2 + b ^ 2 := by
    rw [variance_fun_add (h0_mem.const_mul a) (h1_mem.const_mul b),
      variance_const_mul, variance_const_mul, hv 0, hv 1,
      covariance_const_mul_left, covariance_const_mul_right, hc]; ring
  exact ⟨hG, hmean, hvar⟩

/-- Every evaluation `cosGP x` has zero expectation under `stdGauss2D`. -/
theorem integral_cosGP (x : EuclideanSpace ℝ (Fin 1)) : stdGauss2D[cosGP x] = 0 := by
  have heq : cosGP x = fun ω : Fin 2 → ℝ ↦ Real.cos (x 0) * ω 0 + Real.sin (x 0) * ω 1 := by
    ext ω; simp only [cosGP]; ring
  rw [heq]; exact (hasGaussianLaw_lin2_stdGauss2D (Real.cos (x 0)) (Real.sin (x 0))).2.1

/-- Covariance of `cosGP` under `stdGauss2D` equals `cosKernel`. -/
theorem covariance_cosGP (x y : EuclideanSpace ℝ (Fin 1)) :
    cov[cosGP x, cosGP y; stdGauss2D] = cosKernel x y := by
  have h0_mem := (hasLaw_coord_stdGauss2D 0).hasGaussianLaw.memLp_two
  have h1_mem := (hasLaw_coord_stdGauss2D 1).hasGaussianLaw.memLp_two
  have hc (i j : Fin 2) :
      cov[fun ω : Fin 2 → ℝ ↦ ω i, fun ω : Fin 2 → ℝ ↦ ω j; stdGauss2D] =
        if i = j then 1 else 0 := by simp [stdGauss2D]
  let X0 : (Fin 2 → ℝ) → ℝ := fun ω ↦ Real.cos (x 0) * ω 0
  let X1 : (Fin 2 → ℝ) → ℝ := fun ω ↦ Real.sin (x 0) * ω 1
  let Y0 : (Fin 2 → ℝ) → ℝ := fun ω ↦ Real.cos (y 0) * ω 0
  let Y1 : (Fin 2 → ℝ) → ℝ := fun ω ↦ Real.sin (y 0) * ω 1
  have hx : cosGP x = X0 + X1 := by ext ω; simp [cosGP, X0, X1, mul_comm]
  have hy : cosGP y = Y0 + Y1 := by ext ω; simp [cosGP, Y0, Y1, mul_comm]
  rw [hx, hy, covariance_add_left (h0_mem.const_mul _) (h1_mem.const_mul _)
    ((h0_mem.const_mul _).add (h1_mem.const_mul _)),
    covariance_add_right (h0_mem.const_mul _) (h0_mem.const_mul _) (h1_mem.const_mul _),
    covariance_add_right (h1_mem.const_mul _) (h0_mem.const_mul _) (h1_mem.const_mul _)]
  dsimp only [X0, X1, Y0, Y1]
  rw [covariance_const_mul_left, covariance_const_mul_right, hc 0 0,
    covariance_const_mul_left, covariance_const_mul_right, hc 0 1,
    covariance_const_mul_left, covariance_const_mul_right, hc 1 0,
    covariance_const_mul_left, covariance_const_mul_right, hc 1 1]
  simp [cosKernel_def, Real.cos_sub]

/-- **`cosGP` satisfies the global Lipschitz tail bound**: for every `L > 0` and every `x, x'` in
`EuclideanSpace ℝ (Fin 1)`, `P(|cosGP x - cosGP x'| > L ‖x - x'‖) ≤ exp (-L ^ 2 / 2)`. -/
theorem cosGP_ass_lipschitz {L : ℝ} (hL : 0 < L) (x x' : EuclideanSpace ℝ (Fin 1)) :
    stdGauss2D.real {ω | L * ‖x - x'‖ < |cosGP x ω - cosGP x' ω|} ≤
      Real.exp (-L ^ 2 / 2) := by
  let a : ℝ := Real.cos (x 0) - Real.cos (x' 0)
  let b : ℝ := Real.sin (x 0) - Real.sin (x' 0)
  have hdiff : ∀ ω, cosGP x ω - cosGP x' ω = a * ω 0 + b * ω 1 := fun ω ↦ by
    simp only [cosGP, a, b]; ring
  simp_rw [hdiff]
  obtain ⟨hgauss, hmean, hvar⟩ := hasGaussianLaw_lin2_stdGauss2D a b
  have hnorm_eq : ‖x - x'‖ = |x 0 - x' 0| := by
    rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
  have hab_le : a ^ 2 + b ^ 2 ≤ ‖x - x'‖ ^ 2 := by
    have htrig : a ^ 2 + b ^ 2 = 4 * Real.sin ((x 0 - x' 0) / 2) ^ 2 := by
      have h1 := Real.cos_sq_add_sin_sq (x 0)
      have h2 := Real.cos_sq_add_sin_sq (x' 0)
      have h3 := Real.cos_sub (x 0) (x' 0)
      have h4 := Real.cos_two_mul ((x 0 - x' 0) / 2)
      have h5 := Real.cos_sq_add_sin_sq ((x 0 - x' 0) / 2)
      rw [show 2 * ((x 0 - x' 0) / 2) = x 0 - x' 0 by ring] at h4
      dsimp [a, b]; linear_combination h1 + h2 + 2 * h3 - 2 * h4 - 4 * h5
    have hsq_le : Real.sin ((x 0 - x' 0) / 2) ^ 2 ≤ ((x 0 - x' 0) / 2) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
    rw [htrig, hnorm_eq, sq_abs]; linarith
  exact prob_abs_gt_le_exp_of_hasGaussianLaw hgauss hmean (norm_nonneg _) hL.le (hvar ▸ hab_le)

end CosineGP

/-! ### 3. $C^\infty$-Transition Orthogonal Local Hybrid Kernel -/

section LocalHybridKernel

/-- $C^\infty$ transition function from `0` (on `t ≤ 1`) to `π / 2` (on `t ≥ 121`), constructed
from `Real.smoothTransition`. -/
noncomputable def smoothStep (t : ℝ) : ℝ :=
  (Real.pi / 2) * Real.smoothTransition ((t - 1) / 120)

/-- On `t ≤ 1`, `smoothStep t` vanishes identically. -/
theorem smoothStep_eq_zero_of_le {t : ℝ} (ht : t ≤ 1) : smoothStep t = 0 := by
  rw [smoothStep, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- At `t = 121`, `smoothStep 121 = π / 2`. -/
theorem smoothStep_far : smoothStep 121 = Real.pi / 2 := by
  rw [smoothStep, Real.smoothTransition.one_of_one_le (by norm_num), mul_one]

/-- `smoothStep` is $C^\infty$ smooth on `ℝ`. -/
theorem contDiff_smoothStep : ContDiff ℝ (⊤ : ℕ∞) smoothStep :=
  contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const 120))

private lemma hasDerivAt_expNegInvGlue_one (u : ℝ) :
    HasDerivAt expNegInvGlue (u⁻¹ ^ 2 * expNegInvGlue u) u := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) u

private lemma deriv_expNegInvGlue_bounds (u : ℝ) :
    0 ≤ u⁻¹ ^ 2 * expNegInvGlue u ∧ u⁻¹ ^ 2 * expNegInvGlue u ≤ 4 := by
  refine ⟨mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg u), ?_⟩
  rcases le_or_gt u 0 with hu | hu
  · simp [expNegInvGlue.zero_of_nonpos hu]
  · simp only [expNegInvGlue, hu.not_ge, ite_false]
    set y : ℝ := u⁻¹
    have hy : 0 < y := inv_pos.mpr hu
    have h1 : y / 2 ≤ Real.exp (y / 2) := by linarith [Real.add_one_le_exp (y / 2)]
    have h2 : y ^ 2 / 4 ≤ Real.exp y := by
      calc y ^ 2 / 4 = (y / 2) ^ 2 := by ring
        _ ≤ Real.exp (y / 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = Real.exp y := by rw [← Real.exp_nat_mul]; ring_nf
    have h3 : y ^ 2 * Real.exp (-y) ≤ 4 * (Real.exp y * Real.exp (-y)) := by
      nlinarith [Real.exp_pos (-y)]
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h3

private lemma denom_smoothTransition_ge (u : ℝ) :
    (1 / 9 : ℝ) ≤ expNegInvGlue u + expNegInvGlue (1 - u) := by
  have hexp2 : (1 / 9 : ℝ) ≤ Real.exp (-2) := by
    have he1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have he2 : Real.exp 2 < 9 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos 1]
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos 2) he2.le
  have hhalf : expNegInvGlue (1 / 2) = Real.exp (-2) := by norm_num [expNegInvGlue]
  rcases le_total (1 / 2 : ℝ) u with hu | hu
  · linarith [expNegInvGlue.monotone hu, expNegInvGlue.nonneg (1 - u)]
  · have hu' : (1 / 2 : ℝ) ≤ 1 - u := by linarith
    linarith [expNegInvGlue.monotone hu', expNegInvGlue.nonneg u]

private lemma norm_deriv_smoothTransition_le (u : ℝ) :
    ∃ d : ℝ, HasDerivAt Real.smoothTransition d u ∧ |d| ≤ 36 := by
  have hf1 := hasDerivAt_expNegInvGlue_one u
  have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) u :=
    ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by ring)
  have hf2 : HasDerivAt (fun s : ℝ ↦ expNegInvGlue (1 - s))
      (-((1 - u)⁻¹ ^ 2 * expNegInvGlue (1 - u))) u :=
    ((hasDerivAt_expNegInvGlue_one (1 - u)).comp u hsub).congr_deriv (by ring)
  set den : ℝ := expNegInvGlue u + expNegInvGlue (1 - u)
  have hden_pos : 0 < den := Real.smoothTransition.pos_denom u
  have hq := hf1.div (hf1.add hf2) hden_pos.ne'
  set num : ℝ := (u⁻¹ ^ 2 * expNegInvGlue u) * expNegInvGlue (1 - u) +
    expNegInvGlue u * ((1 - u)⁻¹ ^ 2 * expNegInvGlue (1 - u))
  have hq' : HasDerivAt Real.smoothTransition (num / den ^ 2) u := by
    refine hq.congr_deriv ?_
    dsimp [num, den]; ring
  obtain ⟨h1_nn, h1_le⟩ := deriv_expNegInvGlue_bounds u
  obtain ⟨h2_nn, h2_le⟩ := deriv_expNegInvGlue_bounds (1 - u)
  have he1 := expNegInvGlue.nonneg u
  have he2 := expNegInvGlue.nonneg (1 - u)
  have hnum_nn : 0 ≤ num := by dsimp [num]; positivity
  have hnum_le : num ≤ 4 * den := by dsimp [num, den]; nlinarith
  have hd_nn : 0 ≤ num / den ^ 2 := div_nonneg hnum_nn (sq_nonneg _)
  have hd_le : num / den ^ 2 ≤ 36 := by
    rw [div_le_iff₀ (sq_pos_of_pos hden_pos)]
    have hden_ge := denom_smoothTransition_ge u
    change (1 / 9 : ℝ) ≤ den at hden_ge
    nlinarith
  exact ⟨num / den ^ 2, hq', by rw [abs_of_nonneg hd_nn]; exact hd_le⟩

/-- `smoothStep` is `(3 / 5)`-Lipschitz on `ℝ`: `|smoothStep s - smoothStep t| ≤ (3 / 5) * |s - t|`.
-/
theorem abs_smoothStep_sub_le (s t : ℝ) :
    |smoothStep s - smoothStep t| ≤ (3 / 5 : ℝ) * |s - t| := by
  have hder : ∀ u : ℝ, ∃ d : ℝ, HasDerivAt smoothStep d u ∧ ‖d‖ ≤ 3 / 5 := fun u ↦ by
    obtain ⟨d₀, hd₀, hbd₀⟩ := norm_deriv_smoothTransition_le ((u - 1) / 120)
    have hlin : HasDerivAt (fun r : ℝ ↦ (r - 1) / 120) (1 / 120) u := by
      simpa using ((hasDerivAt_id u).sub_const 1).div_const 120
    have hd : HasDerivAt smoothStep ((Real.pi / 2) * (d₀ * (1 / 120))) u := by
      change HasDerivAt (fun y ↦ (Real.pi / 2) * ((Real.smoothTransition ∘
        fun r ↦ (r - 1) / 120) y)) ((Real.pi / 2) * (d₀ * (1 / 120))) u
      exact (hd₀.comp u hlin).const_mul (Real.pi / 2)
    refine ⟨(Real.pi / 2) * (d₀ * (1 / 120)), hd, ?_⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (by positivity : 0 < Real.pi / 2),
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 120)]
    have hpi : Real.pi < 4 := Real.pi_lt_four
    nlinarith [abs_nonneg d₀, Real.pi_pos]
  have hdiff : ∀ u : ℝ, DifferentiableAt ℝ smoothStep u := fun u ↦
    (hder u).choose_spec.1.differentiableAt
  have hbound : ∀ u : ℝ, ‖deriv smoothStep u‖ ≤ 3 / 5 := fun u ↦ by
    obtain ⟨d, hd, hbd⟩ := hder u
    rwa [hd.deriv]
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun u _ ↦ hdiff u) (fun u _ ↦ hbound u) convex_univ (Set.mem_univ t) (Set.mem_univ s)

/-- Unit-variance $C^\infty$ covariance kernel combining `smoothStep` and
`RadialBasis.gaussianKernel (1 / 4)`:
`localHybridKernel x y = cos(smoothStep(x₀) - smoothStep(y₀)) * exp(-(1 / 4) ‖x - y‖²)`. -/
noncomputable def localHybridKernel (x y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.cos (smoothStep (x 0) - smoothStep (y 0)) *
    RadialBasis.gaussianKernel (1 / 4 : ℝ) x y

/-- Joint $C^\infty$ smoothness of `localHybridKernel`. -/
theorem contDiff_uncurry_localHybridKernel :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry localHybridKernel) := by
  have hp1 : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ p.1 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_fst
  have hp2 : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ p.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_snd
  have heq : Function.uncurry localHybridKernel =
      fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        Real.cos (smoothStep (p.1 0) - smoothStep (p.2 0)) *
          Real.exp (-(1 / 4 : ℝ) * (p.1 0 - p.2 0) ^ 2) := by
    ext ⟨x, y⟩
    simp only [Function.uncurry_apply_pair, localHybridKernel, RadialBasis.gaussianKernel_def]
    congr 2
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, WithLp.ofLp_sub,
      Pi.sub_apply, Real.sq_sqrt (sq_nonneg _), sq_abs]
  rw [heq]
  exact (Real.contDiff_cos.comp ((contDiff_smoothStep.comp hp1).sub
    (contDiff_smoothStep.comp hp2))).mul
    (Real.contDiff_exp.comp (contDiff_const.mul ((hp1.sub hp2).pow 2)))

private lemma posDef_kernelGramMatrix_quarter {n : ℕ}
    {sites : Fin n → EuclideanSpace ℝ (Fin 1)} (hinj : Function.Injective sites) :
    (kernelGramMatrix (RadialBasis.gaussianKernel (1 / 4 : ℝ)) sites).PosDef := by
  have hsymm : (kernelGramMatrix (RadialBasis.gaussianKernel (1 / 4 : ℝ)) sites).IsHermitian := by
    ext i j; simp [kernelGramMatrix_apply, RadialBasis.gaussianKernel_symm]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hsymm, fun c hc ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (hc (Subsingleton.elim c 0)).elim
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hcpd := RadialBasis.isStrictlyCPD_bot_gaussianKernel
      (V := EuclideanSpace ℝ (Fin 1)) (t := (1 / 4 : ℝ)) (by norm_num)
    have hpos := (Matrix.isStrictlyCPD_iff.mp hcpd).2 m sites hinj c hc
      (fun p hp ↦ by rw [(Submodule.mem_bot ℝ).mp hp]; simp)
    have hquad : star c ⬝ᵥ
        (kernelGramMatrix (RadialBasis.gaussianKernel (1 / 4 : ℝ)) sites *ᵥ c) =
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          c i * c j * RadialBasis.gaussianKernel (1 / 4 : ℝ) (sites i) (sites j) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, kernelGramMatrix_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rwa [hquad]

private lemma isCovarianceKernel_quarter :
    IsCovarianceKernel (RadialBasis.gaussianKernel (1 / 4 : ℝ)
      (E := EuclideanSpace ℝ (Fin 1))) := fun I ↦ by
  classical
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  have hinj : Function.Injective (fun i : Fin (Fintype.card I) ↦ (e i).1) :=
    fun i j hij ↦ e.injective (Subtype.ext hij)
  have hsub : (Matrix.of fun a b : I ↦ RadialBasis.gaussianKernel (1 / 4 : ℝ) a.1 b.1) =
      (kernelGramMatrix (RadialBasis.gaussianKernel (1 / 4 : ℝ))
        (fun i ↦ (e i).1)).submatrix e.symm e.symm := by
    ext a b; simp [Matrix.submatrix, kernelGramMatrix_apply]
  rw [hsub]
  exact (posDef_kernelGramMatrix_quarter hinj).posSemidef.submatrix e.symm

private lemma isCovarianceKernel_rescale {α : Type*} {K : α → α → ℝ} (hK : IsCovarianceKernel K)
    (g : α → ℝ) : IsCovarianceKernel (fun x y ↦ g x * g y * K x y) := fun I ↦ by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.IsHermitian.ext fun i j ↦ by
      simp only [Matrix.of_apply, star_trivial, hK.symm i.1 j.1]
      ring) fun v ↦ ?_
  let w : I → ℝ := fun i ↦ g i.1 * v i
  have hquad : star v ⬝ᵥ ((Matrix.of fun i j : I ↦ g i.1 * g j.1 * K i.1 j.1) *ᵥ v) =
      star w ⬝ᵥ ((Matrix.of fun i j : I ↦ K i.1 j.1) *ᵥ w) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, w, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad]
  exact (hK I).dotProduct_mulVec_nonneg w

/-- `localHybridKernel` is a genuine positive-semidefinite covariance kernel. -/
theorem isCovarianceKernel_localHybridKernel : IsCovarianceKernel localHybridKernel := by
  have h1 := isCovarianceKernel_rescale isCovarianceKernel_quarter
    (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.cos (smoothStep (x 0)))
  have h2 := isCovarianceKernel_rescale isCovarianceKernel_quarter
    (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (smoothStep (x 0)))
  have heq : localHybridKernel = fun x y ↦
      (Real.cos (smoothStep (x 0)) * Real.cos (smoothStep (y 0)) *
        RadialBasis.gaussianKernel (1 / 4 : ℝ) x y) +
      (Real.sin (smoothStep (x 0)) * Real.sin (smoothStep (y 0)) *
        RadialBasis.gaussianKernel (1 / 4 : ℝ) x y) := by
    ext x y; simp only [localHybridKernel, Real.cos_sub]; ring
  rw [heq]
  exact h1.add h2

/-- Diagonal evaluation `localHybridKernel x x = 1`. -/
@[simp, grind =]
theorem localHybridKernel_self (x : EuclideanSpace ℝ (Fin 1)) : localHybridKernel x x = 1 := by
  simp [localHybridKernel, RadialBasis.gaussianKernel_self]

/-- The canonical centered GP with covariance `localHybridKernel` satisfies the global Gaussian
Lipschitz tail bound for every `L > 0`. -/
theorem lip_localHybridKernel {L : ℝ} (hL : 0 < L) (x x' : EuclideanSpace ℝ (Fin 1)) :
    (gaussianProcessLaw (fun _ ↦ 0) localHybridKernel isCovarianceKernel_localHybridKernel).real
      {ω | L * ‖x - x'‖ < |ω x - ω x'|} ≤ Real.exp (-L ^ 2 / 2) := by
  classical
  let P_hyb := gaussianProcessLaw (fun _ ↦ 0) localHybridKernel isCovarianceKernel_localHybridKernel
  let I : Finset (EuclideanSpace ℝ (Fin 1)) := {x, x'}
  let Lmap : (↥I → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) ⟨x, Finset.mem_insert_self x _⟩ -
    ContinuousLinearMap.proj (R := ℝ) ⟨x', Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have hG := ((isGaussianProcess_eval_gaussianProcessLaw (fun _ ↦ 0) localHybridKernel
    isCovarianceKernel_localHybridKernel).hasGaussianLaw I).map_fun Lmap
  have heq : (fun ω : EuclideanSpace ℝ (Fin 1) → ℝ ↦ Lmap (I.restrict ω)) =
      fun ω ↦ ω x - ω x' := by ext ω; simp [Lmap]
  rw [heq] at hG
  have hx_law := hasLaw_eval_gaussianProcessLaw (fun _ : EuclideanSpace ℝ (Fin 1) ↦ 0)
    localHybridKernel isCovarianceKernel_localHybridKernel x
  have hx'_law := hasLaw_eval_gaussianProcessLaw (fun _ : EuclideanSpace ℝ (Fin 1) ↦ 0)
    localHybridKernel isCovarianceKernel_localHybridKernel x'
  have hmean : ∫ ω : EuclideanSpace ℝ (Fin 1) → ℝ, (ω x - ω x') ∂P_hyb = 0 := by
    have hsub := integral_sub hx_law.hasGaussianLaw.integrable hx'_law.hasGaussianLaw.integrable
    dsimp only [P_hyb] at hsub ⊢
    rw [hsub, integral_eval_gaussianProcessLaw, integral_eval_gaussianProcessLaw, sub_self]
  let θ : ℝ := smoothStep (x 0) - smoothStep (x' 0)
  let E : ℝ := Real.exp (-(1 / 4 : ℝ) * ‖x - x'‖ ^ 2)
  have hvar_eq : Var[fun ω ↦ ω x - ω x'; P_hyb] =
      2 * (1 - E) + 2 * E * (1 - Real.cos θ) := by
    rw [variance_fun_sub hx_law.hasGaussianLaw.memLp_two hx'_law.hasGaussianLaw.memLp_two]
    rw [variance_eval_gaussianProcessLaw, variance_eval_gaussianProcessLaw,
      covariance_eval_gaussianProcessLaw, localHybridKernel_self, localHybridKernel_self]
    simp only [localHybridKernel, RadialBasis.gaussianKernel_def, θ, E]; ring
  have hexp_le : 2 * (1 - E) ≤ (1 / 2 : ℝ) * ‖x - x'‖ ^ 2 := by
    linarith [Real.add_one_le_exp (-(1 / 4 : ℝ) * ‖x - x'‖ ^ 2)]
  have hE_nn : 0 ≤ E := (Real.exp_pos _).le
  have hE_le1 : E ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x - x'‖])
  have hcos_nn : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
  have hcos_le : 2 * (1 - Real.cos θ) ≤ (1 / 2 : ℝ) * ‖x - x'‖ ^ 2 := by
    have hhalf : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h
      linarith [Real.cos_sq_add_sin_sq (θ / 2)]
    have hsq1 : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
    have hnorm_eq : ‖x - x'‖ = |x 0 - x' 0| := by
      rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
    have hsq2 : θ ^ 2 ≤ (9 / 25 : ℝ) * ‖x - x'‖ ^ 2 := by
      have habs : |θ| ≤ (3 / 5 : ℝ) * ‖x - x'‖ := by
        rw [hnorm_eq]; exact abs_smoothStep_sub_le (x 0) (x' 0)
      calc θ ^ 2 = |θ| ^ 2 := (sq_abs θ).symm
        _ ≤ ((3 / 5 : ℝ) * ‖x - x'‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = (9 / 25 : ℝ) * ‖x - x'‖ ^ 2 := by ring
    rw [hhalf]; nlinarith [sq_nonneg ‖x - x'‖]
  have hprod_le : 2 * E * (1 - Real.cos θ) ≤ 2 * (1 - Real.cos θ) := by nlinarith
  exact prob_abs_gt_le_exp_of_hasGaussianLaw hG hmean (norm_nonneg _) hL.le
    (by rw [hvar_eq]; linarith)

/-- For any pairwise distinct sites, the Gram matrix of `localHybridKernel` is positive definite. -/
theorem posDef_kernelGramMatrix_localHybridKernel {n : ℕ}
    {sites : Fin n → EuclideanSpace ℝ (Fin 1)} (hinj : Function.Injective sites) :
    (kernelGramMatrix localHybridKernel sites).PosDef := by
  have hpd_q := posDef_kernelGramMatrix_quarter hinj
  have hsymm : (kernelGramMatrix localHybridKernel sites).IsHermitian := by
    ext i j; simp [kernelGramMatrix_apply, isCovarianceKernel_localHybridKernel.symm]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hsymm, fun c hc ↦ ?_⟩
  let c₁ : Fin n → ℝ := fun i ↦ Real.cos (smoothStep ((sites i) 0)) * c i
  let c₂ : Fin n → ℝ := fun i ↦ Real.sin (smoothStep ((sites i) 0)) * c i
  have hsplit : star c ⬝ᵥ (kernelGramMatrix localHybridKernel sites *ᵥ c) =
      star c₁ ⬝ᵥ (kernelGramMatrix (RadialBasis.gaussianKernel (1 / 4 : ℝ)) sites *ᵥ c₁) +
      star c₂ ⬝ᵥ (kernelGramMatrix (RadialBasis.gaussianKernel (1 / 4 : ℝ)) sites *ᵥ c₂) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, kernelGramMatrix_apply,
      localHybridKernel, Real.cos_sub, c₁, c₂, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
  have hne : c₁ ≠ 0 ∨ c₂ ≠ 0 := by
    by_contra hboth
    rw [not_or, not_not, not_not] at hboth
    have h1 := congrFun hboth.1 i
    have h2 := congrFun hboth.2 i
    simp only [c₁, c₂, Pi.zero_apply] at h1 h2
    have hcs := Real.cos_sq_add_sin_sq (smoothStep ((sites i) 0))
    have hsq : c i ^ 2 = 0 := by nlinarith
    exact hi (sq_eq_zero_iff.mp hsq)
  rcases hne with h1 | h2
  · linarith [hpd_q.dotProduct_mulVec_pos h1, hpd_q.posSemidef.dotProduct_mulVec_nonneg c₂]
  · linarith [hpd_q.posSemidef.dotProduct_mulVec_nonneg c₁, hpd_q.dotProduct_mulVec_pos h2]

private lemma localHybridKernel_far_right {x : EuclideanSpace ℝ (Fin 1)} (hx : x 0 ≤ 1) :
    localHybridKernel x (pt1D 121) = 0 := by
  simp [localHybridKernel, smoothStep_eq_zero_of_le hx, smoothStep_far, Real.cos_neg,
    Real.cos_pi_div_two]

/-- Whenever all observation sites satisfy `x₀ ≤ 1`, the noiseless posterior variance of
`localHybridKernel` at `pt1D 121` equals `1`. -/
theorem gpPosteriorVar_localHybridKernel_eq_one {n : ℕ}
    {sites : Fin n → EuclideanSpace ℝ (Fin 1)} (hsites : ∀ i, (sites i) 0 ≤ 1) :
    gpPosteriorVar localHybridKernel sites 0 (pt1D 121) = 1 := by
  have hzero : kernelCrossVec localHybridKernel sites (pt1D 121) = 0 := by
    ext i
    rw [kernelCrossVec_apply, isCovarianceKernel_localHybridKernel.symm,
      localHybridKernel_far_right (hsites i), Pi.zero_apply]
  simp [gpPosteriorVar_def, hzero]

/-- Whenever all observation sites satisfy `x₀ ≤ 1` and `x 0 ≤ 1`, the noiseless posterior
covariance between `x` and `pt1D 121` vanishes identically. -/
theorem gpPosteriorCov_localHybridKernel_eq_zero {n : ℕ}
    {sites : Fin n → EuclideanSpace ℝ (Fin 1)} (hsites : ∀ i, (sites i) 0 ≤ 1)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x 0 ≤ 1) :
    gpPosteriorCov localHybridKernel sites 0 x (pt1D 121) = 0 := by
  have hzero : kernelCrossVec localHybridKernel sites (pt1D 121) = 0 := by
    ext i
    rw [kernelCrossVec_apply, isCovarianceKernel_localHybridKernel.symm,
      localHybridKernel_far_right (hsites i), Pi.zero_apply]
  simp [gpPosteriorCov_def, localHybridKernel_far_right hx, hzero]

end LocalHybridKernel

end Papers.arxiv_2310_15788
