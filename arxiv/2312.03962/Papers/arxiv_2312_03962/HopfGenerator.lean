module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter H. Baxendale, "Lyapunov exponents and
   shear-induced chaos for a Hopf bifurcation with additive noise", arXiv:2312.03962,
   https://arxiv.org/abs/2312.03962, DOI: https://doi.org/10.1007/s00440-024-01301-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03962.RadialBounds
public import PaperLib.Probability.Diffusion.Generator
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stochastic Hopf Vector Field, Variational Tangent Calculus, and Projective-Polar Generator

This module formalizes the two-dimensional normal-form drift and linearized tangent operator of the
stochastic Hopf bifurcation (`arXiv:2312.03962`), its orthogonal symmetries, rotating-frame drift
reduction, pathwise Furstenberg–Khasminskii tangent norm identity, and projective-polar diffusion
generator on `Set.Ioi (0 : ℝ) × AddCircle Real.pi`.

## Main declarations

* `Papers.«arxiv-2312.03962».hopfDrift`, `Papers.«arxiv-2312.03962».hopfLinearizedOp`,
  `Papers.«arxiv-2312.03962».hasFDerivAt_hopfDrift`, `Papers.«arxiv-2312.03962».hopfRot`,
  `Papers.«arxiv-2312.03962».hopfRefl`, `Papers.«arxiv-2312.03962».rotatingFrameDrift_eq`.
* `Papers.«arxiv-2312.03962».hopfQHat`, `Papers.«arxiv-2312.03962».hopfHHat`,
  `Papers.«arxiv-2312.03962».projectiveAngle`, `Papers.«arxiv-2312.03962».log_norm_tangent_eq`,
  `Papers.«arxiv-2312.03962».log_norm_tangent_div_eq`.
* `Papers.«arxiv-2312.03962».IsHopfSmooth`, `Papers.«arxiv-2312.03962».partialR`,
  `Papers.«arxiv-2312.03962».partialRR`, `Papers.«arxiv-2312.03962».partialPsi`,
  `Papers.«arxiv-2312.03962».partialPsiPsi`, `Papers.«arxiv-2312.03962».hopfGenerator`,
  `Papers.«arxiv-2312.03962».hopfGen0`, `Papers.«arxiv-2312.03962».hopfGen2`,
  `Papers.«arxiv-2312.03962».hopfReflPolar`,
  `Papers.«arxiv-2312.03962».IsHopfInvariantProbMeasure`.

## Source correspondence

* `\eqref{X}`, `\eqref{U}`, Section 1.1, `\eqref{b}`, `\eqref{dV2}` ↔ `hopfDrift`,
  `hopfLinearizedOp`, `hasFDerivAt_hopfDrift`, `hopfRot`, `hopfRefl`, `rotatingFrameDrift_eq`,
  `hopfGenerator_comp_hopfReflPolar`.
* Section 4.1 (`\label{sec FK}`), `\eqref{U2}`–`\eqref{norm}` ↔ `hopfLinearizedOp_polar`,
  `hopfQHat_eq`, `hopfQHat_eq_hopfQ`, `hopfHHat_eq`, `hopfHHat_sub_eq`, `projectiveAngle`,
  `log_norm_tangent_eq`, `log_norm_tangent_div_eq`.
* `\eqref{r}`, `\eqref{psi}`, Section 4.2 (`\label{sec adj}`), Section 9 (`L = L₀ + σ² L₂`) ↔
  `hopfGenerator`, `hopfGenerator_eq_hopfGen0_add`, `isDiffusionOperatorOn_hopfGenerator`,
  `bilinearCarreDuChamp_hopfGenerator`, `IsHopfInvariantProbMeasure`.

-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2312_03962

/-! ### Part 1: 2D Hopf normal-form vector field, linearized operator, and symmetries -/

private lemma euclidean2_ext {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by ext i; fin_cases i; exacts [h0, h1]

private lemma euclidean2_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma euclidean2_inner (x y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-- Deterministic drift vector field on `EuclideanSpace ℝ (Fin 2)` for the 2D Hopf normal form. -/
def hopfDrift (μ ω a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[μ * x 0 - ω * x 1, ω * x 0 + μ * x 1] +
    ‖x‖ ^ 2 • !₂[-a * x 0 - b * x 1, b * x 0 - a * x 1]

/-- Definitional expansion of `hopfDrift`. -/
theorem hopfDrift_def (μ ω a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    hopfDrift μ ω a b x = !₂[μ * x 0 - ω * x 1, ω * x 0 + μ * x 1] +
      ‖x‖ ^ 2 • !₂[-a * x 0 - b * x 1, b * x 0 - a * x 1] := rfl

/-- First coordinate of `hopfDrift`. -/
@[simp, grind =] theorem hopfDrift_apply_zero (μ ω a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    hopfDrift μ ω a b x 0 = μ * x 0 - ω * x 1 + ‖x‖ ^ 2 * (-a * x 0 - b * x 1) := rfl

/-- Second coordinate of `hopfDrift`. -/
@[simp, grind =] theorem hopfDrift_apply_one (μ ω a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    hopfDrift μ ω a b x 1 = ω * x 0 + μ * x 1 + ‖x‖ ^ 2 * (b * x 0 - a * x 1) := rfl

/-- `hopfDrift` vanishes at the origin. -/
@[simp] theorem hopfDrift_zero (μ ω a b : ℝ) : hopfDrift μ ω a b 0 = 0 :=
  euclidean2_ext (by simp) (by simp)

private def planarSpiralCLM (p q : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ !₂[p * u 0 - q * u 1, q * u 0 + p * u 1]
      map_add' := fun u v ↦ by refine euclidean2_ext ?_ ?_ <;> simp <;> ring
      map_smul' := fun c u ↦ by refine euclidean2_ext ?_ ?_ <;> simp <;> ring }

/-- Linearized variational operator of `hopfDrift` at `x ∈ EuclideanSpace ℝ (Fin 2)`. -/
def hopfLinearizedOp (μ ω a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ !₂[μ * u 0 - ω * u 1, ω * u 0 + μ * u 1] +
        ‖x‖ ^ 2 • !₂[-a * u 0 - b * u 1, b * u 0 - a * u 1] +
        (2 * inner ℝ x u) • !₂[-a * x 0 - b * x 1, b * x 0 - a * x 1]
      map_add' := fun u v ↦ by refine euclidean2_ext ?_ ?_ <;> simp [inner_add_right] <;> ring
      map_smul' := fun c u ↦ by refine euclidean2_ext ?_ ?_ <;> simp [inner_smul_right] <;> ring }

/-- Definitional expansion of `hopfLinearizedOp` on a tangent vector `u`. -/
theorem hopfLinearizedOp_def (μ ω a b : ℝ) (x u : EuclideanSpace ℝ (Fin 2)) :
    hopfLinearizedOp μ ω a b x u = !₂[μ * u 0 - ω * u 1, ω * u 0 + μ * u 1] +
      ‖x‖ ^ 2 • !₂[-a * u 0 - b * u 1, b * u 0 - a * u 1] +
      (2 * inner ℝ x u) • !₂[-a * x 0 - b * x 1, b * x 0 - a * x 1] := rfl

/-- Evaluation of `hopfLinearizedOp` at a tangent vector `u`. -/
@[simp, grind =] theorem hopfLinearizedOp_apply (μ ω a b : ℝ) (x u : EuclideanSpace ℝ (Fin 2)) :
    hopfLinearizedOp μ ω a b x u = !₂[μ * u 0 - ω * u 1, ω * u 0 + μ * u 1] +
      ‖x‖ ^ 2 • !₂[-a * u 0 - b * u 1, b * u 0 - a * u 1] +
      (2 * inner ℝ x u) • !₂[-a * x 0 - b * x 1, b * x 0 - a * x 1] := rfl

/-- First coordinate of `hopfLinearizedOp`. -/
@[simp] theorem hopfLinearizedOp_apply_zero (μ ω a b : ℝ) (x u : EuclideanSpace ℝ (Fin 2)) :
    hopfLinearizedOp μ ω a b x u 0 = μ * u 0 - ω * u 1 + ‖x‖ ^ 2 * (-a * u 0 - b * u 1) +
      (2 * inner ℝ x u) * (-a * x 0 - b * x 1) := rfl

/-- Second coordinate of `hopfLinearizedOp`. -/
@[simp] theorem hopfLinearizedOp_apply_one (μ ω a b : ℝ) (x u : EuclideanSpace ℝ (Fin 2)) :
    hopfLinearizedOp μ ω a b x u 1 = ω * u 0 + μ * u 1 + ‖x‖ ^ 2 * (b * u 0 - a * u 1) +
      (2 * inner ℝ x u) * (b * x 0 - a * x 1) := rfl

/-- Exact Fréchet derivative of `hopfDrift` at `x` is `hopfLinearizedOp`. -/
theorem hasFDerivAt_hopfDrift (μ ω a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (hopfDrift μ ω a b) (hopfLinearizedOp μ ω a b x) x := by
  let L₁ := planarSpiralCLM μ ω; let L₂ := planarSpiralCLM (-a) b
  have hdrift : hopfDrift μ ω a b = fun y ↦ L₁ y + ‖y‖ ^ 2 • L₂ y := by
    ext y i; fin_cases i
    · rfl
    · change hopfDrift μ ω a b y 1 = (L₁ y + ‖y‖ ^ 2 • L₂ y) 1
      dsimp [L₁, L₂, planarSpiralCLM]; ring
  rw [hdrift]
  refine (L₁.hasFDerivAt.add
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.smul L₂.hasFDerivAt)).congr_fderiv ?_
  ext u i; fin_cases i <;> simp [L₁, L₂, planarSpiralCLM] <;> ring

/-- Pointwise `fderiv` identity for `hopfDrift`. -/
@[simp] theorem fderiv_hopfDrift (μ ω a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (hopfDrift μ ω a b) x = hopfLinearizedOp μ ω a b x :=
  (hasFDerivAt_hopfDrift μ ω a b x).fderiv

private lemma polar_norm_sq (r φ : ℝ) :
    ‖(!₂[r * Real.cos φ, r * Real.sin φ] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = r ^ 2 := by
  rw [euclidean2_norm_sq]; dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination r ^ 2 * Real.cos_sq_add_sin_sq φ

/-- Polar variational matrix representation of `hopfLinearizedOp` at
`!₂[r * Real.cos φ, r * Real.sin φ]`. -/
theorem hopfLinearizedOp_polar (μ ω a b r φ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    hopfLinearizedOp μ ω a b !₂[r * Real.cos φ, r * Real.sin φ] u =
      WithLp.toLp 2 ((Matrix.of ![![μ, -ω], ![ω, μ]] +
        r ^ 2 • (Matrix.of ![![-a, -b], ![b, -a]] *
          Matrix.of ![![2 + Real.cos (2 * φ), Real.sin (2 * φ)],
            ![Real.sin (2 * φ), 2 - Real.cos (2 * φ)]])).mulVec u.ofLp) := by
  have hnorm := polar_norm_sq r φ
  refine euclidean2_ext ?_ ?_
  · change hopfLinearizedOp μ ω a b !₂[r * Real.cos φ, r * Real.sin φ] u 0 =
      ((Matrix.of ![![μ, -ω], ![ω, μ]] + r ^ 2 • (Matrix.of ![![-a, -b], ![b, -a]] *
        Matrix.of ![![2 + Real.cos (2 * φ), Real.sin (2 * φ)],
          ![Real.sin (2 * φ), 2 - Real.cos (2 * φ)]])).mulVec u.ofLp) 0
    rw [hopfLinearizedOp_apply_zero, hnorm, euclidean2_inner, Real.cos_two_mul', Real.sin_two_mul]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    linear_combination (-a * r ^ 2 * u 0 - b * r ^ 2 * u 1) * Real.cos_sq_add_sin_sq φ
  · change hopfLinearizedOp μ ω a b !₂[r * Real.cos φ, r * Real.sin φ] u 1 =
      ((Matrix.of ![![μ, -ω], ![ω, μ]] + r ^ 2 • (Matrix.of ![![-a, -b], ![b, -a]] *
        Matrix.of ![![2 + Real.cos (2 * φ), Real.sin (2 * φ)],
          ![Real.sin (2 * φ), 2 - Real.cos (2 * φ)]])).mulVec u.ofLp) 1
    rw [hopfLinearizedOp_apply_one, hnorm, euclidean2_inner, Real.cos_two_mul', Real.sin_two_mul]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    linear_combination (b * r ^ 2 * u 0 - a * r ^ 2 * u 1) * Real.cos_sq_add_sin_sq φ

/-- Counterclockwise orthogonal rotation through angle `τ` on `EuclideanSpace ℝ (Fin 2)`. -/
def hopfRot (τ : ℝ) : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := !₂[Real.cos τ * x 0 - Real.sin τ * x 1, Real.sin τ * x 0 + Real.cos τ * x 1]
  invFun x := !₂[Real.cos (-τ) * x 0 - Real.sin (-τ) * x 1,
    Real.sin (-τ) * x 0 + Real.cos (-τ) * x 1]
  map_add' x y := by refine euclidean2_ext ?_ ?_ <;> simp <;> ring
  map_smul' c x := by refine euclidean2_ext ?_ ?_ <;> simp <;> ring
  left_inv x := by
    refine euclidean2_ext ?_ ?_ <;>
      simp only [Real.cos_neg, Real.sin_neg, Matrix.cons_val_zero, Matrix.cons_val_one]
    · linear_combination x 0 * Real.cos_sq_add_sin_sq τ
    · linear_combination x 1 * Real.cos_sq_add_sin_sq τ
  right_inv x := by
    refine euclidean2_ext ?_ ?_ <;>
      simp only [Real.cos_neg, Real.sin_neg, Matrix.cons_val_zero, Matrix.cons_val_one]
    · linear_combination x 0 * Real.cos_sq_add_sin_sq τ
    · linear_combination x 1 * Real.cos_sq_add_sin_sq τ
  norm_map' x := by
    change ‖(!₂[Real.cos τ * x 0 - Real.sin τ * x 1,
      Real.sin τ * x 0 + Real.cos τ * x 1] : EuclideanSpace ℝ (Fin 2))‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), euclidean2_norm_sq, euclidean2_norm_sq]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.cos_sq_add_sin_sq τ

/-- Definitional evaluation of `hopfRot`. -/
theorem hopfRot_def (τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    hopfRot τ x = !₂[Real.cos τ * x 0 - Real.sin τ * x 1, Real.sin τ * x 0 + Real.cos τ * x 1] :=
  rfl

/-- First coordinate of `hopfRot`. -/
@[simp, grind =] theorem hopfRot_apply_zero (τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    hopfRot τ x 0 = Real.cos τ * x 0 - Real.sin τ * x 1 := rfl

/-- Second coordinate of `hopfRot`. -/
@[simp, grind =] theorem hopfRot_apply_one (τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    hopfRot τ x 1 = Real.sin τ * x 0 + Real.cos τ * x 1 := rfl

/-- Inverse of `hopfRot τ` is `hopfRot (-τ)`. -/
@[simp] theorem hopfRot_symm (τ : ℝ) : (hopfRot τ).symm = hopfRot (-τ) := by
  ext x i; fin_cases i <;> rfl

/-- Rotation by `0` is the identity linear isometry equivalence. -/
@[simp] theorem hopfRot_zero : hopfRot 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)) :=
  by ext x i; fin_cases i <;> simp

/-- Group law `R_{τ₁ + τ₂} x = R_{τ₁}(R_{τ₂} x)` for `hopfRot`. -/
theorem hopfRot_add (τ₁ τ₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    hopfRot (τ₁ + τ₂) x = hopfRot τ₁ (hopfRot τ₂ x) := by
  refine euclidean2_ext ?_ ?_ <;> simp [Real.cos_add, Real.sin_add] <;> ring

/-- Reflection across the horizontal axis `(x₀, x₁) ↦ (x₀, -x₁)` on `EuclideanSpace ℝ (Fin 2)`. -/
def hopfRefl : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := !₂[x 0, -x 1]
  invFun x := !₂[x 0, -x 1]
  map_add' x y := by exact euclidean2_ext (by simp) (by simp; ring)
  map_smul' c x := by exact euclidean2_ext (by simp) (by simp)
  left_inv x := by exact euclidean2_ext (by simp) (by simp)
  right_inv x := by exact euclidean2_ext (by simp) (by simp)
  norm_map' x := by
    change ‖(!₂[x 0, -x 1] : EuclideanSpace ℝ (Fin 2))‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), euclidean2_norm_sq, euclidean2_norm_sq]; simp

/-- Definitional evaluation of `hopfRefl`. -/
theorem hopfRefl_def (x : EuclideanSpace ℝ (Fin 2)) : hopfRefl x = !₂[x 0, -x 1] := rfl

/-- First coordinate of `hopfRefl`. -/
@[simp, grind =] theorem hopfRefl_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    hopfRefl x 0 = x 0 := rfl

/-- Second coordinate of `hopfRefl`. -/
@[simp, grind =] theorem hopfRefl_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    hopfRefl x 1 = -x 1 := rfl

/-- `hopfRefl` is self-inverse. -/
@[simp] theorem hopfRefl_symm : hopfRefl.symm = hopfRefl := rfl

/-- Involution property of `hopfRefl`. -/
@[simp] theorem hopfRefl_hopfRefl (x : EuclideanSpace ℝ (Fin 2)) : hopfRefl (hopfRefl x) = x :=
  hopfRefl.symm_apply_apply x

/-- Exact `SO(2)` rotational equivariance of `hopfDrift`. -/
theorem hopfDrift_hopfRot (μ ω a b τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    hopfDrift μ ω a b (hopfRot τ x) = hopfRot τ (hopfDrift μ ω a b x) := by
  have hn : ‖hopfRot τ x‖ = ‖x‖ := (hopfRot τ).norm_map x
  refine euclidean2_ext ?_ ?_ <;> simp [hn] <;> ring

/-- Exact `SO(2)` rotational equivariance of `hopfLinearizedOp`. -/
theorem hopfLinearizedOp_hopfRot (μ ω a b τ : ℝ) (x u : EuclideanSpace ℝ (Fin 2)) :
    hopfLinearizedOp μ ω a b (hopfRot τ x) (hopfRot τ u) =
      hopfRot τ (hopfLinearizedOp μ ω a b x u) := by
  have hn : ‖hopfRot τ x‖ = ‖x‖ := (hopfRot τ).norm_map x
  have hi : inner ℝ (hopfRot τ x) (hopfRot τ u) = inner ℝ x u := (hopfRot τ).inner_map_map x u
  refine euclidean2_ext ?_ ?_ <;> simp [hn, hi] <;> ring

/-- Reflection equivariance of `hopfDrift` under `(ω, b) ↦ (-ω, -b)`. -/
theorem hopfDrift_hopfRefl (μ ω a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    hopfDrift μ (-ω) a (-b) (hopfRefl x) = hopfRefl (hopfDrift μ ω a b x) := by
  have hn : ‖hopfRefl x‖ = ‖x‖ := hopfRefl.norm_map x
  exact euclidean2_ext (by simp [hn]) (by simp [hn]; ring)

/-- Reflection equivariance of `hopfLinearizedOp` under `(ω, b) ↦ (-ω, -b)`. -/
theorem hopfLinearizedOp_hopfRefl (μ ω a b : ℝ) (x u : EuclideanSpace ℝ (Fin 2)) :
    hopfLinearizedOp μ (-ω) a (-b) (hopfRefl x) (hopfRefl u) =
      hopfRefl (hopfLinearizedOp μ ω a b x u) := by
  have hn : ‖hopfRefl x‖ = ‖x‖ := hopfRefl.norm_map x
  have hi : inner ℝ (hopfRefl x) (hopfRefl u) = inner ℝ x u := hopfRefl.inner_map_map x u
  exact euclidean2_ext (by simp [hn, hi]) (by simp [hn, hi]; ring)

/-- Rotating-frame Itô drift reduction: conjugating the polar variational operator by `hopfRot (-φ)`
and subtracting `(ω + b r²) J v + (σ² / (2 r²)) v` yields a shear independent of `ω` and `φ`. -/
theorem rotatingFrameDrift_eq (μ ω a b σ r φ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    hopfRot (-φ)
        (hopfLinearizedOp μ ω a b !₂[r * Real.cos φ, r * Real.sin φ] (hopfRot φ v)) -
      (ω + b * r ^ 2) • !₂[-v 1, v 0] - (σ ^ 2 / (2 * r ^ 2)) • v =
    !₂[(μ - 3 * a * r ^ 2 - σ ^ 2 / (2 * r ^ 2)) * v 0,
      2 * b * r ^ 2 * v 0 + (μ - a * r ^ 2 - σ ^ 2 / (2 * r ^ 2)) * v 1] := by
  have hx : (!₂[r * Real.cos φ, r * Real.sin φ] : EuclideanSpace ℝ (Fin 2)) = hopfRot φ !₂[r, 0] :=
    euclidean2_ext (by simp; ring) (by simp; ring)
  have hconj : hopfRot (-φ)
      (hopfLinearizedOp μ ω a b !₂[r * Real.cos φ, r * Real.sin φ] (hopfRot φ v)) =
      hopfLinearizedOp μ ω a b !₂[r, 0] v := by
    rw [hx, hopfLinearizedOp_hopfRot, ← hopfRot_symm, LinearIsometryEquiv.symm_apply_apply]
  have hr : ‖(!₂[r, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = r ^ 2 := by rw [euclidean2_norm_sq]; simp
  rw [hconj]; refine euclidean2_ext ?_ ?_ <;> simp [hr, euclidean2_inner] <;> ring

/-! ### Part 2: Projective polar forms, projective angle, and pathwise tangent norm identity -/

/-- Polar Rayleigh-quotient quadratic form `Q̂(r, φ, θ) = ⟨e_θ, D X(r e_φ) e_θ⟩`. -/
def hopfQHat (μ ω a b r φ θ : ℝ) : ℝ :=
  inner ℝ !₂[Real.cos θ, Real.sin θ]
    (hopfLinearizedOp μ ω a b !₂[r * Real.cos φ, r * Real.sin φ] !₂[Real.cos θ, Real.sin θ])

/-- Definitional expansion of `hopfQHat`. -/
theorem hopfQHat_def (μ ω a b r φ θ : ℝ) :
    hopfQHat μ ω a b r φ θ = inner ℝ !₂[Real.cos θ, Real.sin θ]
      (hopfLinearizedOp μ ω a b !₂[r * Real.cos φ, r * Real.sin φ] !₂[Real.cos θ, Real.sin θ]) :=
  rfl

/-- Polar angular-velocity quadratic form `Ĥ(r, φ, θ) = ⟨J e_θ, D X(r e_φ) e_θ⟩`. -/
def hopfHHat (μ ω a b r φ θ : ℝ) : ℝ :=
  inner ℝ !₂[-Real.sin θ, Real.cos θ]
    (hopfLinearizedOp μ ω a b !₂[r * Real.cos φ, r * Real.sin φ] !₂[Real.cos θ, Real.sin θ])

/-- Definitional expansion of `hopfHHat`. -/
theorem hopfHHat_def (μ ω a b r φ θ : ℝ) :
    hopfHHat μ ω a b r φ θ = inner ℝ !₂[-Real.sin θ, Real.cos θ]
      (hopfLinearizedOp μ ω a b !₂[r * Real.cos φ, r * Real.sin φ] !₂[Real.cos θ, Real.sin θ]) :=
  rfl

/-- Explicit double-angle formula for `hopfQHat`, independent of `ω`. -/
theorem hopfQHat_eq (μ ω a b r φ θ : ℝ) :
    hopfQHat μ ω a b r φ θ =
      μ - 2 * a * r ^ 2 + r ^ 2 * (b * Real.sin (2 * (θ - φ)) - a * Real.cos (2 * (θ - φ))) := by
  rw [hopfQHat_def, euclidean2_inner, hopfLinearizedOp_apply_zero, hopfLinearizedOp_apply_one,
    polar_norm_sq, euclidean2_inner, Real.sin_two_mul, Real.sin_sub, Real.cos_two_mul, Real.cos_sub]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (μ - a * r ^ 2) * Real.cos_sq_add_sin_sq θ

/-- For `0 < r`, `hopfQHat` coincides with `hopfQ` at relative angle `θ - φ`. -/
theorem hopfQHat_eq_hopfQ (μ ω a b : ℝ) {r : ℝ} (hr : 0 < r) (φ θ : ℝ) :
    hopfQHat μ ω a b r φ θ = hopfQ μ a b (⟨r, hr⟩, ((θ - φ : ℝ) : AddCircle Real.pi)) := by
  rw [hopfQHat_eq, hopfQ_mk_eq_two_mul_sq]

/-- Explicit double-angle formula for `hopfHHat`. -/
theorem hopfHHat_eq (μ ω a b r φ θ : ℝ) :
    hopfHHat μ ω a b r φ θ =
      ω + 2 * b * r ^ 2 + r ^ 2 * (a * Real.sin (2 * (θ - φ)) + b * Real.cos (2 * (θ - φ))) := by
  rw [hopfHHat_def, euclidean2_inner, hopfLinearizedOp_apply_zero, hopfLinearizedOp_apply_one,
    polar_norm_sq, euclidean2_inner, Real.sin_two_mul, Real.sin_sub, Real.cos_two_mul, Real.cos_sub]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (ω + b * r ^ 2) * Real.cos_sq_add_sin_sq θ

/-- Subtracting `ω + b r²` from `hopfHHat` yields the projective angular drift. -/
theorem hopfHHat_sub_eq (μ ω a b r φ θ : ℝ) :
    hopfHHat μ ω a b r φ θ - (ω + b * r ^ 2) =
      2 * r ^ 2 * Real.cos (θ - φ) * (b * Real.cos (θ - φ) + a * Real.sin (θ - φ)) := by
  rw [hopfHHat_eq, Real.sin_two_mul, Real.cos_two_mul]; ring

/-- Projective angle of `v ∈ EuclideanSpace ℝ (Fin 2)` in `AddCircle Real.pi = ℝ / πℤ`. -/
def projectiveAngle (v : EuclideanSpace ℝ (Fin 2)) : AddCircle Real.pi :=
  ((Complex.arg ⟨v 0, v 1⟩ : ℝ) : AddCircle Real.pi)

/-- Definitional expansion of `projectiveAngle`. -/
theorem projectiveAngle_def (v : EuclideanSpace ℝ (Fin 2)) :
    projectiveAngle v = ((Complex.arg ⟨v 0, v 1⟩ : ℝ) : AddCircle Real.pi) := rfl

private lemma euclidean2_polar_arg {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    v = ‖v‖ • !₂[Real.cos (Complex.arg ⟨v 0, v 1⟩), Real.sin (Complex.arg ⟨v 0, v 1⟩)] := by
  let z : ℂ := ⟨v 0, v 1⟩
  have hz_norm : ‖z‖ = ‖v‖ := by
    rw [Complex.norm_def, Complex.normSq_mk, ← sq_eq_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _),
      Real.sq_sqrt (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)), euclidean2_norm_sq]; ring
  have hz : z ≠ 0 := by rw [← norm_ne_zero_iff, hz_norm]; exact norm_ne_zero_iff.mpr hv
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  refine euclidean2_ext ?_ ?_
  · change v 0 = ‖v‖ * Real.cos (Complex.arg z)
    rw [Complex.cos_arg hz, hz_norm]; change v 0 = ‖v‖ * (v 0 / ‖v‖); field_simp [hnv]
  · change v 1 = ‖v‖ * Real.sin (Complex.arg z)
    rw [Complex.sin_arg, hz_norm]; change v 1 = ‖v‖ * (v 1 / ‖v‖); field_simp [hnv]

/-- Projective angle of any nonzero scalar multiple `c • !₂[cos θ, sin θ]` equals `θ` modulo `π`. -/
theorem projectiveAngle_smul_unit {c : ℝ} (hc : c ≠ 0) (θ : ℝ) :
    projectiveAngle (c • !₂[Real.cos θ, Real.sin θ]) = (θ : AddCircle Real.pi) := by
  rw [projectiveAngle_def]
  let z : ℂ := ⟨(c • !₂[Real.cos θ, Real.sin θ] : EuclideanSpace ℝ (Fin 2)) 0,
    (c • !₂[Real.cos θ, Real.sin θ] : EuclideanSpace ℝ (Fin 2)) 1⟩
  have hz_re : z.re = c * Real.cos θ := rfl
  have hz_im : z.im = c * Real.sin θ := rfl
  have hz_norm : ‖z‖ = |c| := by
    rw [Complex.norm_def, Complex.normSq_mk]
    change Real.sqrt (z.re * z.re + z.im * z.im) = |c|
    rw [hz_re, hz_im, show c * Real.cos θ * (c * Real.cos θ) + c * Real.sin θ * (c * Real.sin θ) =
      c ^ 2 by linear_combination c ^ 2 * Real.cos_sq_add_sin_sq θ, Real.sqrt_sq_eq_abs]
  have hz_ne : z ≠ 0 := by rw [← norm_ne_zero_iff, hz_norm]; exact abs_ne_zero.mpr hc
  have hsin_sub : Real.sin (Complex.arg z - θ) = 0 := by
    rw [Real.sin_sub, Complex.sin_arg, Complex.cos_arg hz_ne, hz_re, hz_im, hz_norm]; ring
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin_sub
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  refine ⟨-k, ?_⟩
  rw [zsmul_eq_mul, Int.cast_neg, neg_mul]; change -((k : ℝ) * Real.pi) = -z.arg + θ; linarith

/-- Scale invariance (including negative scalars) of `projectiveAngle` for `c ≠ 0`. -/
@[simp] theorem projectiveAngle_smul {c : ℝ} (hc : c ≠ 0) (v : EuclideanSpace ℝ (Fin 2)) :
    projectiveAngle (c • v) = projectiveAngle v := by
  by_cases hv : v = 0; · simp [hv]
  conv_lhs => rw [euclidean2_polar_arg hv, smul_smul]
  exact projectiveAngle_smul_unit (mul_ne_zero hc (norm_ne_zero_iff.mpr hv)) _

/-- Rayleigh-quotient formula for `⟨u, D X(x) u⟩ / ‖u‖²` for nonzero `x, u`. -/
theorem inner_hopfLinearizedOp_div_norm_sq (μ ω a b : ℝ) {x u : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ 0) (hu : u ≠ 0) :
    inner ℝ u (hopfLinearizedOp μ ω a b x u) / ‖u‖ ^ 2 =
      hopfQ μ a b (⟨‖x‖, norm_pos_iff.mpr hx⟩, projectiveAngle u - projectiveAngle x) := by
  let φ := Complex.arg ⟨x 0, x 1⟩; let θ := Complex.arg ⟨u 0, u 1⟩
  have hx_eq : x = !₂[‖x‖ * Real.cos φ, ‖x‖ * Real.sin φ] := by
    conv_lhs => rw [euclidean2_polar_arg hx]
    exact euclidean2_ext rfl rfl
  have hu_eq : u = ‖u‖ • !₂[Real.cos θ, Real.sin θ] := euclidean2_polar_arg hu
  have hinner : inner ℝ u (hopfLinearizedOp μ ω a b x u) = ‖u‖ ^ 2 * hopfQHat μ ω a b ‖x‖ φ θ := by
    conv_lhs => rw [hu_eq, hx_eq]
    rw [map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      ← hopfQHat_def]; ring
  rw [hinner, mul_div_cancel_left₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)),
    hopfQHat_eq_hopfQ μ ω a b (norm_pos_iff.mpr hx), projectiveAngle_def, projectiveAngle_def]
  congr 1

private lemma continuous_hopfLinearizedOp (μ ω a b : ℝ) :
    Continuous (hopfLinearizedOp μ ω a b) := by
  let L₁ := planarSpiralCLM μ ω; let L₂ := planarSpiralCLM (-a) b
  have heq : hopfLinearizedOp μ ω a b =
      fun x ↦ L₁ + ‖x‖ ^ 2 • L₂ + (2 • innerSL ℝ x).smulRight (L₂ x) := by
    ext x u i; fin_cases i
    · simp [L₁, L₂, planarSpiralCLM]
    · simp [L₁, L₂, planarSpiralCLM]; ring
  rw [heq]
  exact (continuous_const.add ((continuous_norm.pow 2).smul continuous_const)).add
    ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2))).continuous.comp
      (continuous_const.smul (innerSL ℝ (E := EuclideanSpace ℝ (Fin 2))).continuous) |>.clm_apply
      L₂.continuous)

private lemma tangent_ne_zero_of_nonneg (μ ω a b t : ℝ)
    {X U : ℝ → EuclideanSpace ℝ (Fin 2)} (hX_cont : ContinuousOn X (Set.Icc 0 t))
    (hU_deriv : ∀ s ∈ Set.Icc 0 t, HasDerivAt U (hopfLinearizedOp μ ω a b (X s) (U s)) s)
    (hU0 : U 0 ≠ 0) : ∀ s ∈ Set.Icc 0 t, U s ≠ 0 := by
  have hL_cont : ContinuousOn (fun s ↦ ‖hopfLinearizedOp μ ω a b (X s)‖) (Set.Icc 0 t) :=
    continuous_norm.comp_continuousOn
      ((continuous_hopfLinearizedOp μ ω a b).comp_continuousOn hX_cont)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hL_cont
  let M : ℝ := max C 0
  let g : ℝ → ℝ := fun r ↦ Real.exp (2 * M * r) * ‖U r‖ ^ 2
  have hg_deriv : ∀ r ∈ Set.Icc 0 t, ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt g d r := fun r hr ↦ by
    have hMr : ‖hopfLinearizedOp μ ω a b (X r)‖ ≤ M := by
      have hCr : ‖‖hopfLinearizedOp μ ω a b (X r)‖‖ ≤ C := hC r hr
      rw [Real.norm_of_nonneg (norm_nonneg _)] at hCr
      exact hCr.trans (le_max_left C 0)
    have hcs : |2 * inner ℝ (U r) (hopfLinearizedOp μ ω a b (X r) (U r))| ≤ 2 * M * ‖U r‖ ^ 2 := by
      rw [abs_mul, abs_of_nonneg zero_le_two]
      have h1 := (abs_real_inner_le_norm (U r) (hopfLinearizedOp μ ω a b (X r) (U r))).trans
        (mul_le_mul_of_nonneg_left ((hopfLinearizedOp μ ω a b (X r)).le_opNorm (U r) |>.trans
          (mul_le_mul_of_nonneg_right hMr (norm_nonneg _))) (norm_nonneg _))
      nlinarith
    have hf : HasDerivAt (fun x ↦ ‖U x‖ ^ 2)
        (2 * inner ℝ (U r) (hopfLinearizedOp μ ω a b (X r) (U r))) r := by
      simpa [real_inner_comm] using (hU_deriv r hr).norm_sq
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (2 * M * x))
        (Real.exp (2 * M * r) * (2 * M)) r :=
      (((hasDerivAt_id r).const_mul (2 * M)).exp).congr_deriv (by dsimp only [id_eq]; ring)
    refine ⟨Real.exp (2 * M * r) *
      (2 * M * ‖U r‖ ^ 2 + 2 * inner ℝ (U r) (hopfLinearizedOp μ ω a b (X r) (U r))),
      mul_nonneg (Real.exp_nonneg _) (by
        linarith [neg_abs_le (2 * inner ℝ (U r) (hopfLinearizedOp μ ω a b (X r) (U r))), hcs]),
      (hexp.mul hf).congr_deriv (by ring)⟩
  intro s hs
  have hg_ge : g 0 ≤ g s := by
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos; · exact le_rfl
    by_contra hlt; push Not at hlt
    obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope g hs_pos
      (fun r hr ↦
        (hg_deriv r ⟨hr.1, hr.2.trans hs.2⟩).choose_spec.2.continuousAt.continuousWithinAt)
      (fun r hr ↦
        (hg_deriv r
          ⟨hr.1.le, hr.2.le.trans hs.2⟩).choose_spec.2.differentiableAt.differentiableWithinAt)
    obtain ⟨d, hd_nn, hd_at⟩ := hg_deriv c ⟨hc.1.le, hc.2.le.trans hs.2⟩
    linarith [hd_at.deriv ▸ hc_eq, div_neg_of_neg_of_pos (sub_neg.mpr hlt) (sub_pos.mpr hs_pos)]
  have hgs_pos : 0 < g s := (show 0 < g 0 by simp [g, norm_pos_iff.mpr hU0]).trans_le hg_ge
  intro hUs; simp [g, hUs] at hgs_pos

/-- Pathwise nonvanishing of solutions to the linearized Hopf ODE on `Set.uIcc 0 t`. -/
theorem tangent_ne_zero_of_mem_uIcc (μ ω a b t : ℝ) {X U : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hX_cont : ContinuousOn X (Set.uIcc 0 t))
    (hU_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt U (hopfLinearizedOp μ ω a b (X s) (U s)) s)
    (hU0 : U 0 ≠ 0) : ∀ s ∈ Set.uIcc 0 t, U s ≠ 0 := by
  rcases le_total 0 t with ht | ht
  · rw [Set.uIcc_of_le ht] at hX_cont hU_deriv ⊢
    exact tangent_ne_zero_of_nonneg μ ω a b t hX_cont hU_deriv hU0
  · rw [Set.uIcc_of_ge ht] at hX_cont hU_deriv ⊢
    intro s hs
    have hneg := tangent_ne_zero_of_nonneg (-μ) (-ω) (-a) (-b) (-t)
      (X := fun r ↦ X (-r)) (U := fun r ↦ U (-r))
      (hX_cont.comp continuous_neg.continuousOn fun r hr ↦ ⟨by linarith [hr.2], by linarith [hr.1]⟩)
      (fun r hr ↦ by
        have hmr : -r ∈ Set.Icc t 0 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
        have hd := (hU_deriv (-r) hmr).scomp r (hasDerivAt_neg r)
        refine hd.congr_deriv ?_; ext i; fin_cases i <;> simp <;> ring)
      (by simpa using hU0) (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    simpa using hneg

/-- Pathwise logarithmic tangent-norm identity `log ‖U t‖ = log ‖U 0‖ + ∫_0^t Q(‖X s‖, ψ_s) ds`. -/
theorem log_norm_tangent_eq (μ ω a b t : ℝ) {X U : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hX_cont : ContinuousOn X (Set.uIcc 0 t)) (hX_ne : ∀ s ∈ Set.uIcc 0 t, X s ≠ 0)
    (hU_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt U (hopfLinearizedOp μ ω a b (X s) (U s)) s)
    (hU0 : U 0 ≠ 0) :
    Real.log ‖U t‖ = Real.log ‖U 0‖ +
      ∫ s in (0 : ℝ)..t, if hXs : 0 < ‖X s‖ then
        hopfQ μ a b (⟨‖X s‖, hXs⟩, projectiveAngle (U s) - projectiveAngle (X s)) else 0 := by
  have hU_ne := tangent_ne_zero_of_mem_uIcc μ ω a b t hX_cont hU_deriv hU0
  have hU_cont : ContinuousOn U (Set.uIcc 0 t) := fun s hs ↦
    (hU_deriv s hs).continuousAt.continuousWithinAt
  let g : ℝ → ℝ := fun s ↦ inner ℝ (U s) (hopfLinearizedOp μ ω a b (X s) (U s)) / ‖U s‖ ^ 2
  have hlog_eq : (fun s : ℝ ↦ Real.log ‖U s‖) = fun s ↦ (1 / 2 : ℝ) * Real.log (‖U s‖ ^ 2) := by
    ext s; rw [Real.log_pow]; ring
  have hderiv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt (fun r ↦ Real.log ‖U r‖) (g s) s := fun s hs ↦ by
    rw [hlog_eq]
    have hns : HasDerivAt (fun r ↦ ‖U r‖ ^ 2)
        (2 * inner ℝ (U s) (hopfLinearizedOp μ ω a b (X s) (U s))) s := by
      simpa [real_inner_comm] using (hU_deriv s hs).norm_sq
    exact ((hns.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hU_ne s hs)))).const_mul
      (1 / 2 : ℝ)).congr_deriv (by dsimp only [g]; ring)
  have hg_cont : ContinuousOn g (Set.uIcc 0 t) :=
    (ContinuousOn.inner hU_cont
      (((continuous_hopfLinearizedOp μ ω a b).comp_continuousOn hX_cont).clm_apply hU_cont)).div
      ((continuous_norm.comp_continuousOn hU_cont).pow 2)
      fun s hs ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hU_ne s hs))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hg_cont.intervalIntegrable
  have hcongr : (∫ s in (0 : ℝ)..t, g s) = ∫ s in (0 : ℝ)..t, if hXs : 0 < ‖X s‖ then
      hopfQ μ a b (⟨‖X s‖, hXs⟩, projectiveAngle (U s) - projectiveAngle (X s)) else 0 := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hXs : 0 < ‖X s‖ := norm_pos_iff.mpr (hX_ne s hs)
    rw [dite_eq_left_of_eq_true (eq_true hXs)]
    exact inner_hopfLinearizedOp_div_norm_sq μ ω a b (hX_ne s hs) (hU_ne s hs)
  linarith [hftc, hcongr]

/-- Finite-time Furstenberg–Khasminskii time-averaged logarithmic tangent-norm identity. -/
theorem log_norm_tangent_div_eq (μ ω a b t : ℝ) {X U : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hX_cont : ContinuousOn X (Set.uIcc 0 t)) (hX_ne : ∀ s ∈ Set.uIcc 0 t, X s ≠ 0)
    (hU_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt U (hopfLinearizedOp μ ω a b (X s) (U s)) s)
    (hU0 : U 0 ≠ 0) :
    (1 / t) * Real.log ‖U t‖ = (1 / t) * Real.log ‖U 0‖ +
      (1 / t) * ∫ s in (0 : ℝ)..t, if hXs : 0 < ‖X s‖ then
        hopfQ μ a b (⟨‖X s‖, hXs⟩, projectiveAngle (U s) - projectiveAngle (X s)) else 0 := by
  rw [log_norm_tangent_eq μ ω a b t hX_cont hX_ne hU_deriv hU0, mul_add]

/-! ### Part 3: Smooth observables and partial derivatives on `(0, ∞) × AddCircle π` -/

/-- Positivity of `Real.pi` registered as a scoped `Fact` instance for `AddCircle Real.pi`. -/
scoped instance instFactPiPos : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩

private def hopfLift (F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ) (q : ℝ × ℝ) : ℝ :=
  if hr : 0 < q.1 then F (⟨q.1, hr⟩, (q.2 : AddCircle Real.pi)) else 0

private lemma hopfLift_of_pos (F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ) {q : ℝ × ℝ}
    (hq : 0 < q.1) : hopfLift F q = F (⟨q.1, hq⟩, (q.2 : AddCircle Real.pi)) :=
  dite_eq_left_of_eq_true (eq_true hq)

private lemma continuous_of_continuousOn_hopfLift {F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ}
    (h : ContinuousOn (hopfLift F) (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) : Continuous F := by
  have hqm := (IsOpenQuotientMap.id (X := Set.Ioi (0 : ℝ))).prodMap
    (QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples Real.pi))
  rw [← hqm.continuous_comp_iff]
  exact (h.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    fun x ↦ ⟨x.1.2, trivial⟩).congr fun x ↦ hopfLift_of_pos F (q := (x.1.1, x.2)) x.1.2

/-- `C^n` smoothness on `Set.Ioi (0 : ℝ) × AddCircle Real.pi` via the half-plane lift. -/
def IsHopfSmooth (n : WithTop ℕ∞) (F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ) : Prop :=
  ContDiffOn ℝ n
    (fun q : ℝ × ℝ ↦ if hr : 0 < q.1 then F (⟨q.1, hr⟩, (q.2 : AddCircle Real.pi)) else 0)
    (Set.Ioi (0 : ℝ) ×ˢ Set.univ)

/-- Definitional expansion of `IsHopfSmooth`. -/
theorem isHopfSmooth_def (n : WithTop ℕ∞) (F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ) :
    IsHopfSmooth n F = ContDiffOn ℝ n
      (fun q : ℝ × ℝ ↦ if hr : 0 < q.1 then F (⟨q.1, hr⟩, (q.2 : AddCircle Real.pi)) else 0)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := rfl

/-- Logical characterization of `IsHopfSmooth`. -/
@[grind =] theorem isHopfSmooth_iff (n : WithTop ℕ∞)
    (F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ) :
    IsHopfSmooth n F ↔ ContDiffOn ℝ n
      (fun q : ℝ × ℝ ↦ if hr : 0 < q.1 then F (⟨q.1, hr⟩, (q.2 : AddCircle Real.pi)) else 0)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := Iff.rfl

/-- Monotonicity of `IsHopfSmooth` in the regularity exponent. -/
theorem IsHopfSmooth.of_le {m n : WithTop ℕ∞} {F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ}
    (hF : IsHopfSmooth n F) (hmn : m ≤ n) : IsHopfSmooth m F := ContDiffOn.of_le hF hmn

/-- Every `IsHopfSmooth` observable is continuous on `(0, ∞) × AddCircle π`. -/
theorem IsHopfSmooth.continuous {n : WithTop ℕ∞} {F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ}
    (hF : IsHopfSmooth n F) : Continuous F :=
  continuous_of_continuousOn_hopfLift (ContDiffOn.continuousOn hF)

/-- Constant functions satisfy `IsHopfSmooth` of every order `n`. -/
@[simp] theorem isHopfSmooth_const (n : WithTop ℕ∞) (c : ℝ) :
    IsHopfSmooth n (fun _ : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦ c) :=
  (contDiffOn_const (c := c)).congr fun q hq ↦ dite_eq_left_of_eq_true (eq_true (hq.1 : 0 < q.1))

/-- Closure of `IsHopfSmooth` under addition. -/
theorem IsHopfSmooth.add {n : WithTop ℕ∞} {F G : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ}
    (hF : IsHopfSmooth n F) (hG : IsHopfSmooth n G) : IsHopfSmooth n (F + G) :=
  (ContDiffOn.add hF hG).congr fun q hq ↦ by
    have hr : 0 < q.1 := hq.1; simp [dite_eq_left_of_eq_true (eq_true hr)]

/-- Closure of `IsHopfSmooth` under negation. -/
theorem IsHopfSmooth.neg {n : WithTop ℕ∞} {F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ}
    (hF : IsHopfSmooth n F) : IsHopfSmooth n (-F) :=
  (ContDiffOn.neg hF).congr fun q hq ↦ by
    have hr : 0 < q.1 := hq.1; simp [dite_eq_left_of_eq_true (eq_true hr)]

/-- Closure of `IsHopfSmooth` under subtraction. -/
theorem IsHopfSmooth.sub {n : WithTop ℕ∞} {F G : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ}
    (hF : IsHopfSmooth n F) (hG : IsHopfSmooth n G) : IsHopfSmooth n (F - G) :=
  hF.add hG.neg

/-- Closure of `IsHopfSmooth` under scalar multiplication. -/
theorem IsHopfSmooth.smul {n : WithTop ℕ∞} (c : ℝ)
    {F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ} (hF : IsHopfSmooth n F) :
    IsHopfSmooth n (c • F) :=
  (ContDiffOn.const_smul c hF).congr fun q hq ↦ by
    have hr : 0 < q.1 := hq.1; simp [dite_eq_left_of_eq_true (eq_true hr)]

/-- Closure of `IsHopfSmooth` under pointwise multiplication. -/
theorem IsHopfSmooth.mul {n : WithTop ℕ∞} {F G : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ}
    (hF : IsHopfSmooth n F) (hG : IsHopfSmooth n G) : IsHopfSmooth n (F * G) :=
  (ContDiffOn.mul hF hG).congr fun q hq ↦ by
    have hr : 0 < q.1 := hq.1; simp [dite_eq_left_of_eq_true (eq_true hr)]

/-- Post-composition of an `IsHopfSmooth n` observable with `Φ ∈ C^n(ℝ)`. -/
theorem IsHopfSmooth.comp_contDiff {n : WithTop ℕ∞} {Φ : ℝ → ℝ}
    {F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ} (hΦ : ContDiff ℝ n Φ) (hF : IsHopfSmooth n F) :
    IsHopfSmooth n (Φ ∘ F) :=
  (hΦ.comp_contDiffOn hF).congr fun q hq ↦ by
    have hr : 0 < q.1 := hq.1; simp [dite_eq_left_of_eq_true (eq_true hr)]

/-- Radial lift: if `g` is `C^n` on `(0, ∞)`, then `(r, ψ) ↦ g r` satisfies `IsHopfSmooth n`. -/
theorem isHopfSmooth_fst_comp {n : WithTop ℕ∞} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ n g (Set.Ioi (0 : ℝ))) :
    IsHopfSmooth n (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦ g p.1.1) :=
  (hg.comp contDiff_fst.contDiffOn (fun q (hq : q ∈ Set.Ioi (0 : ℝ) ×ˢ Set.univ) ↦ hq.1)).congr
    fun q hq ↦ dite_eq_left_of_eq_true (eq_true (hq.1 : 0 < q.1))

/-- Angular lift: if `θ ↦ h (θ : AddCircle π)` is `C^n` on `ℝ`, then `(r, ψ) ↦ h ψ` is `C^n`. -/
theorem isHopfSmooth_snd_comp {n : WithTop ℕ∞} {h : AddCircle Real.pi → ℝ}
    (hh : ContDiff ℝ n (fun θ : ℝ ↦ h (θ : AddCircle Real.pi))) :
    IsHopfSmooth n (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦ h p.2) :=
  (hh.comp contDiff_snd).contDiffOn.congr fun q hq ↦
    dite_eq_left_of_eq_true (eq_true (hq.1 : 0 < q.1))

/-- Positive smoothness witness: `hopfQ` is `C^n` smooth of every order `n`. -/
theorem isHopfSmooth_hopfQ (μ a b : ℝ) (n : WithTop ℕ∞) : IsHopfSmooth n (hopfQ μ a b) := by
  have hsmooth : ContDiff ℝ n (fun q : ℝ × ℝ ↦
      μ - a * q.1 ^ 2 + q.1 ^ 2 * (b * Real.sin (2 * q.2) - a * (1 + Real.cos (2 * q.2)))) := by
    fun_prop
  exact hsmooth.contDiffOn.congr fun q hq ↦ by
    have hr : 0 < q.1 := hq.1; rw [dite_eq_left_of_eq_true (eq_true hr), hopfQ_mk]

/-- Negative smoothness witness: the radial step indicator is not `IsHopfSmooth n`. -/
theorem not_isHopfSmooth_ite_lt_one (n : WithTop ℕ∞) : ¬ IsHopfSmooth n
    (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦ if p.1.1 < 1 then (0 : ℝ) else 1) := by
  intro hs
  have hcont : Continuous (fun r : Set.Ioi (0 : ℝ) ↦ if r.1 < 1 then (0 : ℝ) else 1) :=
    hs.continuous.comp (continuous_id.prodMk (continuous_const (y := (0 : AddCircle Real.pi))))
  let seq : ℕ → Set.Ioi (0 : ℝ) := fun k ↦
    ⟨(1 + ((k : ℝ) + 1)⁻¹)⁻¹, show (0 : ℝ) < (1 + ((k : ℝ) + 1)⁻¹)⁻¹ by positivity⟩
  have hseq : Tendsto seq atTop (𝓝 ⟨1, zero_lt_one⟩) := by
    rw [tendsto_subtype_rng]
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) + ((k : ℝ) + 1)⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa using h0.inv₀ (by norm_num)
  have hlim := (hcont.tendsto ⟨1, zero_lt_one⟩).comp hseq
  have hlt : ∀ k : ℕ, (seq k).1 < 1 := fun k ↦
    inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 (by positivity))
  simp only [Function.comp_def, hlt, ↓reduceIte, lt_self_iff_false] at hlim
  exact one_ne_zero (tendsto_nhds_unique hlim tendsto_const_nhds)

/-- First radial partial derivative `∂_r F` on `(0, ∞) × AddCircle π`. -/
def partialR (F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ)
    (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) : ℝ :=
  deriv (fun r : ℝ ↦ if hr : 0 < r then F (⟨r, hr⟩, p.2) else 0) p.1.1

/-- Definitional expansion of `partialR`. -/
theorem partialR_def (F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ)
    (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    partialR F p = deriv (fun r : ℝ ↦ if hr : 0 < r then F (⟨r, hr⟩, p.2) else 0) p.1.1 := rfl

/-- Second radial partial derivative `∂_{rr} F` on `(0, ∞) × AddCircle π`. -/
def partialRR (F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ)
    (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) : ℝ :=
  deriv (fun r : ℝ ↦ if hr : 0 < r then partialR F (⟨r, hr⟩, p.2) else 0) p.1.1

/-- Definitional expansion of `partialRR`. -/
theorem partialRR_def (F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ)
    (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) : partialRR F p =
      deriv (fun r : ℝ ↦ if hr : 0 < r then partialR F (⟨r, hr⟩, p.2) else 0) p.1.1 := rfl

private lemma partialRR_eq_partialR (F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ) :
    partialRR F = partialR (partialR F) := rfl

/-- `partialRR F p` equals the iterated 1D `deriv` of the radial slice at `p.1.1`. -/
theorem partialRR_eq_deriv_deriv (F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ)
    (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) : partialRR F p =
      deriv (deriv (fun r : ℝ ↦ if hr : 0 < r then F (⟨r, hr⟩, p.2) else 0)) p.1.1 := by
  rw [partialRR_def]; refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [isOpen_Ioi.mem_nhds p.1.2] with r (hr : 0 < r)
  rw [dite_eq_left_of_eq_true (eq_true hr), partialR_def]

/-- First angular partial derivative `∂_ψ F` on `(0, ∞) × AddCircle π`. -/
def partialPsi (F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ)
    (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) : ℝ :=
  deriv (fun t : ℝ ↦ F (p.1, p.2 + (t : AddCircle Real.pi))) 0

/-- Definitional expansion of `partialPsi`. -/
theorem partialPsi_def (F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ)
    (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    partialPsi F p = deriv (fun t : ℝ ↦ F (p.1, p.2 + (t : AddCircle Real.pi))) 0 := rfl

/-- Second angular partial derivative `∂_{ψψ} F` on `(0, ∞) × AddCircle π`. -/
def partialPsiPsi (F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ)
    (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) : ℝ :=
  deriv (fun t : ℝ ↦ partialPsi F (p.1, p.2 + (t : AddCircle Real.pi))) 0

/-- Definitional expansion of `partialPsiPsi`. -/
theorem partialPsiPsi_def (F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ)
    (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) : partialPsiPsi F p =
      deriv (fun t : ℝ ↦ partialPsi F (p.1, p.2 + (t : AddCircle Real.pi))) 0 := rfl

private lemma partialPsiPsi_eq_partialPsi (F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ) :
    partialPsiPsi F = partialPsi (partialPsi F) := rfl

/-- Evaluation of `partialPsi F` at `(r, (θ : AddCircle π))` as an ordinary derivative in `θ`. -/
@[simp, grind =] theorem partialPsi_mk (F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ)
    (r : Set.Ioi (0 : ℝ)) (θ : ℝ) :
    partialPsi F (r, (θ : AddCircle Real.pi)) =
      deriv (fun φ : ℝ ↦ F (r, (φ : AddCircle Real.pi))) θ := by
  rw [partialPsi_def]
  have hshift : (fun t : ℝ ↦ F (r, (θ : AddCircle Real.pi) + (t : AddCircle Real.pi))) =
      fun t : ℝ ↦ F (r, ((t + θ : ℝ) : AddCircle Real.pi)) := by
    ext t; congr 2; rw [add_comm]; rfl
  rw [hshift, deriv_comp_add_const (fun φ : ℝ ↦ F (r, (φ : AddCircle Real.pi))) θ 0, zero_add]

/-- Evaluation of `partialPsiPsi F` at `(r, (θ : AddCircle π))` as an iterated `θ`-derivative. -/
@[simp, grind =] theorem partialPsiPsi_mk (F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ)
    (r : Set.Ioi (0 : ℝ)) (θ : ℝ) :
    partialPsiPsi F (r, (θ : AddCircle Real.pi)) =
      deriv (deriv (fun φ : ℝ ↦ F (r, (φ : AddCircle Real.pi)))) θ := by
  rw [partialPsiPsi_eq_partialPsi, partialPsi_mk]; congr 1; ext φ; exact partialPsi_mk F r φ

/-- Radial observable rule for `partialR`. -/
@[simp] theorem partialR_fst_comp (g : ℝ → ℝ) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    partialR (fun q ↦ g q.1.1) p = deriv g p.1.1 := by
  rw [partialR_def]; refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [isOpen_Ioi.mem_nhds p.1.2] with r (hr : 0 < r)
  exact dite_eq_left_of_eq_true (eq_true hr)

/-- Radial observable rule for `partialRR`. -/
@[simp] theorem partialRR_fst_comp (g : ℝ → ℝ) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    partialRR (fun q ↦ g q.1.1) p = deriv (deriv g) p.1.1 := by
  rw [partialRR_eq_partialR, show partialR (fun q : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦ g q.1.1) =
    fun q ↦ deriv g q.1.1 from funext (partialR_fst_comp g), partialR_fst_comp]

/-- `partialPsi` vanishes on purely radial observables. -/
@[simp] theorem partialPsi_fst_comp (g : ℝ → ℝ) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    partialPsi (fun q ↦ g q.1.1) p = 0 := by simp [partialPsi_def]

/-- `partialPsiPsi` vanishes on purely radial observables. -/
@[simp] theorem partialPsiPsi_fst_comp (g : ℝ → ℝ) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    partialPsiPsi (fun q ↦ g q.1.1) p = 0 := by
  rw [partialPsiPsi_eq_partialPsi,
    show partialPsi (fun q : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦ g q.1.1) = fun _ ↦ 0 from
      funext (partialPsi_fst_comp g), partialPsi_def, deriv_const]

/-- `partialR` vanishes on purely angular observables. -/
@[simp] theorem partialR_snd_comp (h : AddCircle Real.pi → ℝ)
    (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) : partialR (fun q ↦ h q.2) p = 0 := by
  rw [partialR_def]
  have hev : (fun r : ℝ ↦ if hr : 0 < r then h p.2 else 0) =ᶠ[𝓝 p.1.1] fun _ ↦ h p.2 := by
    filter_upwards [isOpen_Ioi.mem_nhds p.1.2] with r (hr : 0 < r)
    exact dite_eq_left_of_eq_true (eq_true hr)
  rw [hev.deriv_eq, deriv_const]

/-- `partialRR` vanishes on purely angular observables. -/
@[simp] theorem partialRR_snd_comp (h : AddCircle Real.pi → ℝ)
    (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) : partialRR (fun q ↦ h q.2) p = 0 := by
  rw [partialRR_eq_partialR,
    show partialR (fun q : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦ h q.2) = fun _ ↦ 0 from
      funext (partialR_snd_comp h)]
  exact partialR_snd_comp (fun _ ↦ 0) p

private lemma isOpen_hopfHalfPlane : IsOpen (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) :=
  isOpen_Ioi.prod isOpen_univ

private lemma contDiffAt_hopfLift {n : WithTop ℕ∞}
    {F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ} (hF : IsHopfSmooth n F) {q : ℝ × ℝ}
    (hq : 0 < q.1) : ContDiffAt ℝ n (hopfLift F) q :=
  ContDiffOn.contDiffAt hF (isOpen_hopfHalfPlane.mem_nhds ⟨hq, trivial⟩)

private lemma contDiffAt_radialSlice {n : WithTop ℕ∞}
    {F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ} (hF : IsHopfSmooth n F)
    (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    ContDiffAt ℝ n (fun r : ℝ ↦ if hr : 0 < r then F (⟨r, hr⟩, p.2) else 0) p.1.1 := by
  obtain ⟨r, ψ⟩ := p
  induction ψ using Quotient.inductionOn' with
  | h θ =>
    have hr : 0 < r.1 := r.2
    change ContDiffAt ℝ n (fun x : ℝ ↦ hopfLift F (x, θ)) r.1
    exact (contDiffAt_hopfLift hF (q := (r.1, θ)) hr).comp r.1
      (contDiff_id.prodMk contDiff_const).contDiffAt

private lemma contDiff_angularSlice {n : WithTop ℕ∞}
    {F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ} (hF : IsHopfSmooth n F) (r : Set.Ioi (0 : ℝ)) :
    ContDiff ℝ n (fun φ : ℝ ↦ F (r, (φ : AddCircle Real.pi))) := by
  have hr : 0 < r.1 := r.2
  rw [contDiff_iff_contDiffAt]; intro φ
  exact ((contDiffAt_hopfLift hF (q := (r.1, φ)) hr).comp φ
    (contDiff_const.prodMk contDiff_id).contDiffAt).congr_of_eventuallyEq
    (.of_forall fun x ↦ (hopfLift_of_pos F (q := (r.1, x)) hr).symm)

private lemma contDiff_radialLocalize {F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ}
    (hF : IsHopfSmooth 2 F) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧
      g =ᶠ[𝓝 p.1.1] (fun r : ℝ ↦ if hr : 0 < r then F (⟨r, hr⟩, p.2) else 0) := by
  have hr_pos : 0 < p.1.1 := p.1.2
  let bump : ContDiffBump p.1.1 :=
    { rIn := p.1.1 / 4, rOut := p.1.1 / 2, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  let fr : ℝ → ℝ := fun r ↦ if hr : 0 < r then F (⟨r, hr⟩, p.2) else 0
  refine ⟨fun r ↦ bump r * fr r, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]; intro x
    by_cases hx : 0 < x
    · exact bump.contDiff.contDiffAt.mul (contDiffAt_radialSlice hF (⟨x, hx⟩, p.2))
    · have hnot : x ∉ tsupport bump := by
        rw [bump.tsupport_eq, Metric.mem_closedBall, Real.dist_eq]
        intro hle; rw [abs_le] at hle; dsimp [bump] at hle; linarith
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport bump).isOpen_compl.mem_nhds hnot] with r hr
      simp [image_eq_zero_of_notMem_tsupport hr]
  · filter_upwards [Metric.ball_mem_nhds p.1.1 bump.rIn_pos] with r hr
    rw [bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hr), one_mul]

/-- If `IsHopfSmooth n F` with `m + 1 ≤ n`, then `partialR F` satisfies `IsHopfSmooth m`. -/
theorem IsHopfSmooth.partialR {m n : WithTop ℕ∞}
    {F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ} (hF : IsHopfSmooth n F) (hmn : m + 1 ≤ n) :
    IsHopfSmooth m (Papers.arxiv_2312_03962.partialR F) := by
  have h1 : (1 : WithTop ℕ∞) ≤ n := le_trans (by simp) hmn
  have hdf := ContDiffOn.fderivWithin hF isOpen_hopfHalfPlane.uniqueDiffOn hmn
  refine ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn hdf).congr
    fun q hq ↦ ?_
  have hr : 0 < q.1 := hq.1
  dsimp only [Function.comp_apply, ContinuousLinearMap.apply_apply]
  rw [fderivWithin_of_isOpen isOpen_hopfHalfPlane hq, dite_eq_left_of_eq_true (eq_true hr),
    partialR_def]
  have hd : DifferentiableAt ℝ (hopfLift F) q :=
    ((contDiffAt_hopfLift hF hr).of_le h1).differentiableAt one_ne_zero
  have hline : HasDerivAt (fun x : ℝ ↦ (x, q.2)) (1, 0) q.1 :=
    ((hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)).hasDerivAt
  exact (hd.hasFDerivAt.comp_hasDerivAt q.1 hline).deriv

/-- If `IsHopfSmooth n F` with `m + 1 ≤ n`, then `partialPsi F` satisfies `IsHopfSmooth m`. -/
theorem IsHopfSmooth.partialPsi {m n : WithTop ℕ∞}
    {F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ} (hF : IsHopfSmooth n F) (hmn : m + 1 ≤ n) :
    IsHopfSmooth m (Papers.arxiv_2312_03962.partialPsi F) := by
  have h1 : (1 : WithTop ℕ∞) ≤ n := le_trans (by simp) hmn
  have hdf := ContDiffOn.fderivWithin hF isOpen_hopfHalfPlane.uniqueDiffOn hmn
  refine ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp_contDiffOn hdf).congr
    fun q hq ↦ ?_
  have hr : 0 < q.1 := hq.1
  dsimp only [Function.comp_apply, ContinuousLinearMap.apply_apply]
  rw [fderivWithin_of_isOpen isOpen_hopfHalfPlane hq, dite_eq_left_of_eq_true (eq_true hr),
    partialPsi_mk, show (fun φ : ℝ ↦ F (⟨q.1, hr⟩, (φ : AddCircle Real.pi))) =
      fun φ : ℝ ↦ hopfLift F (q.1, φ) from
      funext fun φ ↦ (hopfLift_of_pos F (q := (q.1, φ)) hr).symm]
  have hd : DifferentiableAt ℝ (hopfLift F) q :=
    ((contDiffAt_hopfLift hF hr).of_le h1).differentiableAt one_ne_zero
  have hline : HasDerivAt (fun x : ℝ ↦ (q.1, x)) (0, 1) q.2 :=
    ((hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)).hasDerivAt
  exact (hd.hasFDerivAt.comp_hasDerivAt q.2 hline).deriv

/-- If `IsHopfSmooth n F` with `m + 2 ≤ n`, then `partialRR F` satisfies `IsHopfSmooth m`. -/
theorem IsHopfSmooth.partialRR {m n : WithTop ℕ∞}
    {F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ} (hF : IsHopfSmooth n F) (hmn : m + 2 ≤ n) :
    IsHopfSmooth m (Papers.arxiv_2312_03962.partialRR F) :=
  (hF.partialR (m := m + 1) (add_assoc m 1 1 ▸ hmn)).partialR le_rfl

/-- If `IsHopfSmooth n F` with `m + 2 ≤ n`, then `partialPsiPsi F` satisfies `IsHopfSmooth m`. -/
theorem IsHopfSmooth.partialPsiPsi {m n : WithTop ℕ∞}
    {F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ} (hF : IsHopfSmooth n F) (hmn : m + 2 ≤ n) :
    IsHopfSmooth m (Papers.arxiv_2312_03962.partialPsiPsi F) :=
  (hF.partialPsi (m := m + 1) (add_assoc m 1 1 ▸ hmn)).partialPsi le_rfl

/-! ### Part 4: Projective-polar diffusion generator `hopfGenerator` and operator calculus -/

/-- Autonomous radial Itô drift `μ r - a r³ + σ² / (2 r)` of the stochastic Hopf diffusion. -/
def hopfRadialDrift (μ a σ r : ℝ) : ℝ := μ * r - a * r ^ 3 + σ ^ 2 / (2 * r)

/-- Definitional expansion of `hopfRadialDrift`. -/
theorem hopfRadialDrift_def (μ a σ r : ℝ) :
    hopfRadialDrift μ a σ r = μ * r - a * r ^ 3 + σ ^ 2 / (2 * r) := rfl

/-- Pointwise evaluation of `hopfRadialDrift`. -/
@[simp, grind =] theorem hopfRadialDrift_apply (μ a σ r : ℝ) :
    hopfRadialDrift μ a σ r = μ * r - a * r ^ 3 + σ ^ 2 / (2 * r) := rfl

private lemma hopfPsiDriftRaw_wellDefined (a b r : ℝ) :
    ∀ θ₁ θ₂ : ℝ, QuotientAddGroup.leftRel (AddSubgroup.zmultiples Real.pi) θ₁ θ₂ →
      2 * r ^ 2 * Real.cos θ₁ * (b * Real.cos θ₁ + a * Real.sin θ₁) =
        2 * r ^ 2 * Real.cos θ₂ * (b * Real.cos θ₂ + a * Real.sin θ₂) := by
  intro θ₁ θ₂ hrel
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.leftRel_apply.mp hrel)
  have hθ₂ : 2 * θ₂ = 2 * θ₁ + k * (2 * Real.pi) := by
    linarith [show (k : ℝ) * Real.pi = -θ₁ + θ₂ by simpa [zsmul_eq_mul] using hk]
  have hdbl : ∀ θ : ℝ, 2 * r ^ 2 * Real.cos θ * (b * Real.cos θ + a * Real.sin θ) =
      r ^ 2 * (b * (1 + Real.cos (2 * θ)) + a * Real.sin (2 * θ)) := fun θ ↦ by
    rw [Real.cos_two_mul, Real.sin_two_mul]; ring
  rw [hdbl, hdbl, hθ₂, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- Projective angular drift `2 r² cos ψ (b cos ψ + a sin ψ)` on `(0, ∞) × AddCircle π`. -/
def hopfPsiDrift (a b : ℝ) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) : ℝ :=
  Quotient.liftOn' p.2 (fun θ ↦ 2 * p.1.1 ^ 2 * Real.cos θ * (b * Real.cos θ + a * Real.sin θ))
    (fun θ₁ θ₂ hrel ↦ by exact hopfPsiDriftRaw_wellDefined a b p.1.1 θ₁ θ₂ hrel)

/-- Definitional expansion of `hopfPsiDrift`. -/
theorem hopfPsiDrift_def (a b : ℝ) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    hopfPsiDrift a b p = Quotient.liftOn' p.2
      (fun θ ↦ 2 * p.1.1 ^ 2 * Real.cos θ * (b * Real.cos θ + a * Real.sin θ))
      (fun θ₁ θ₂ hrel ↦ by exact hopfPsiDriftRaw_wellDefined a b p.1.1 θ₁ θ₂ hrel) := rfl

/-- Evaluation of `hopfPsiDrift` at `(r, (θ : AddCircle π))`. -/
@[simp, grind =] theorem hopfPsiDrift_mk (a b : ℝ) (r : Set.Ioi (0 : ℝ)) (θ : ℝ) :
    hopfPsiDrift a b (r, (θ : AddCircle Real.pi)) =
      2 * r.1 ^ 2 * Real.cos θ * (b * Real.cos θ + a * Real.sin θ) := rfl

/-- Smoothness of `hopfPsiDrift` of every order `n`. -/
theorem isHopfSmooth_hopfPsiDrift (a b : ℝ) (n : WithTop ℕ∞) : IsHopfSmooth n (hopfPsiDrift a b) :=
  by
  have hsmooth : ContDiff ℝ n
      (fun q : ℝ × ℝ ↦ 2 * q.1 ^ 2 * Real.cos q.2 * (b * Real.cos q.2 + a * Real.sin q.2)) := by
    fun_prop
  exact hsmooth.contDiffOn.congr fun q hq ↦ by
    have hr : 0 < q.1 := hq.1; rw [dite_eq_left_of_eq_true (eq_true hr), hopfPsiDrift_mk]

/-- Continuity of `hopfPsiDrift` on `(0, ∞) × AddCircle π`. -/
@[continuity, fun_prop] theorem continuous_hopfPsiDrift (a b : ℝ) : Continuous (hopfPsiDrift a b) :=
  (isHopfSmooth_hopfPsiDrift a b 0).continuous

/-- Bridge from `hopfHHat` minus `ω + b r²` to `hopfPsiDrift` (`0 < r`). -/
theorem hopfHHat_sub_eq_hopfPsiDrift (μ ω a b : ℝ) {r : ℝ} (hr : 0 < r) (φ θ : ℝ) :
    hopfHHat μ ω a b r φ θ - (ω + b * r ^ 2) =
      hopfPsiDrift a b (⟨r, hr⟩, ((θ - φ : ℝ) : AddCircle Real.pi)) := by
  rw [hopfHHat_sub_eq, hopfPsiDrift_mk]

/-- Radial part `L_r F = (μ r - a r³ + σ² / (2 r)) ∂_r F + (σ² / 2) ∂_{rr} F`. -/
def hopfGenR (μ a σ : ℝ) (F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ)
    (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) : ℝ :=
  hopfRadialDrift μ a σ p.1.1 * partialR F p + (σ ^ 2 / 2) * partialRR F p

/-- Definitional expansion of `hopfGenR`. -/
theorem hopfGenR_def (μ a σ : ℝ) (F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ)
    (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    hopfGenR μ a σ F p = hopfRadialDrift μ a σ p.1.1 * partialR F p + (σ ^ 2 / 2) * partialRR F p :=
  rfl

/-- Pointwise evaluation of `hopfGenR`. -/
@[simp, grind =] theorem hopfGenR_apply (μ a σ : ℝ) (F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ)
    (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    hopfGenR μ a σ F p = hopfRadialDrift μ a σ p.1.1 * partialR F p + (σ ^ 2 / 2) * partialRR F p :=
  rfl

/-- Radial reduction of `hopfGenR` to `ProbabilityTheory.diffusionGenerator`. -/
theorem hopfGenR_fst_comp (μ a σ : ℝ) (g : ℝ → ℝ) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    hopfGenR μ a σ (fun q ↦ g q.1.1) p =
      ProbabilityTheory.diffusionGenerator (hopfRadialDrift μ a σ) (fun _ ↦ σ ^ 2) g p.1.1 := by
  rw [hopfGenR_apply, partialR_fst_comp, partialRR_fst_comp, diffusionGenerator_apply]; ring

/-- Angular part `L_ψ F = 2 r² cos ψ (b cos ψ + a sin ψ) ∂_ψ F + (σ² / (2 r²)) ∂_{ψψ} F`. -/
def hopfGenPsi (a b σ : ℝ) (F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ)
    (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) : ℝ :=
  hopfPsiDrift a b p * partialPsi F p + (σ ^ 2 / (2 * p.1.1 ^ 2)) * partialPsiPsi F p

/-- Definitional expansion of `hopfGenPsi`. -/
theorem hopfGenPsi_def (a b σ : ℝ) (F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ)
    (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    hopfGenPsi a b σ F p =
      hopfPsiDrift a b p * partialPsi F p + (σ ^ 2 / (2 * p.1.1 ^ 2)) * partialPsiPsi F p := rfl

/-- Pointwise evaluation of `hopfGenPsi`. -/
@[simp, grind =] theorem hopfGenPsi_apply (a b σ : ℝ) (F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ)
    (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    hopfGenPsi a b σ F p =
      hopfPsiDrift a b p * partialPsi F p + (σ ^ 2 / (2 * p.1.1 ^ 2)) * partialPsiPsi F p := rfl

private lemma hopfGenPsi_mk_eq_diffGen (a b σ : ℝ)
    (F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ) (r : Set.Ioi (0 : ℝ)) (θ : ℝ) :
    hopfGenPsi a b σ F (r, (θ : AddCircle Real.pi)) =
      diffusionGenerator (fun φ ↦ hopfPsiDrift a b (r, (φ : AddCircle Real.pi)))
        (fun _ ↦ σ ^ 2 / r.1 ^ 2) (fun φ ↦ F (r, (φ : AddCircle Real.pi))) θ := by
  rw [hopfGenPsi_apply, partialPsi_mk, partialPsiPsi_mk, diffusionGenerator_apply]; ring

private lemma hopfGenR_eq_diffGen_of_nhds (μ a σ : ℝ)
    {F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ} {g : ℝ → ℝ}
    {p : Set.Ioi (0 : ℝ) × AddCircle Real.pi}
    (hg : g =ᶠ[𝓝 p.1.1] fun r : ℝ ↦ if hr : 0 < r then F (⟨r, hr⟩, p.2) else 0) :
    hopfGenR μ a σ F p = diffusionGenerator (hopfRadialDrift μ a σ) (fun _ ↦ σ ^ 2) g p.1.1 := by
  rw [hopfGenR_apply, partialR_def, partialRR_eq_deriv_deriv, ← hg.deriv_eq, ← hg.deriv.deriv_eq,
    diffusionGenerator_apply]; ring

/-- Full projective-polar diffusion generator `L = L_r + L_ψ` on `(0, ∞) × AddCircle π`. -/
def hopfGenerator (μ a b σ : ℝ) (F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ)
    (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) : ℝ := hopfGenR μ a σ F p + hopfGenPsi a b σ F p

/-- Definitional expansion of `hopfGenerator`. -/
theorem hopfGenerator_def (μ a b σ : ℝ) (F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ)
    (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    hopfGenerator μ a b σ F p = hopfGenR μ a σ F p + hopfGenPsi a b σ F p := rfl

/-- Pointwise evaluation of `hopfGenerator`. -/
@[simp, grind =] theorem hopfGenerator_apply (μ a b σ : ℝ)
    (F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    hopfGenerator μ a b σ F p = hopfGenR μ a σ F p + hopfGenPsi a b σ F p := rfl

/-- `hopfGenerator` annihilates constant observables. -/
@[simp] theorem hopfGenerator_const (μ a b σ c : ℝ) : hopfGenerator μ a b σ (fun _ ↦ c) = 0 := by
  ext p; simp only [hopfGenerator_apply, hopfGenR_apply, hopfGenPsi_apply, Pi.zero_apply,
    partialR_snd_comp (fun _ ↦ c) p, partialRR_snd_comp (fun _ ↦ c) p,
    partialPsi_fst_comp (fun _ ↦ c) p, partialPsiPsi_fst_comp (fun _ ↦ c) p]; ring

/-- Radial observable reduction of `hopfGenerator` to `diffusionGenerator`. -/
theorem hopfGenerator_fst_comp (μ a b σ : ℝ) (g : ℝ → ℝ)
    (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    hopfGenerator μ a b σ (fun q ↦ g q.1.1) p =
      ProbabilityTheory.diffusionGenerator (hopfRadialDrift μ a σ) (fun _ ↦ σ ^ 2) g p.1.1 := by
  rw [hopfGenerator_apply, hopfGenR_fst_comp, hopfGenPsi_apply, partialPsi_fst_comp,
    partialPsiPsi_fst_comp]; ring

/-- Deterministic first-order transport part `L₀` of `hopfGenerator`. -/
def hopfGen0 (μ a b : ℝ) (F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ)
    (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) : ℝ :=
  (μ * p.1.1 - a * p.1.1 ^ 3) * partialR F p + hopfPsiDrift a b p * partialPsi F p

/-- Definitional expansion of `hopfGen0`. -/
theorem hopfGen0_def (μ a b : ℝ) (F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ)
    (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) : hopfGen0 μ a b F p =
      (μ * p.1.1 - a * p.1.1 ^ 3) * partialR F p + hopfPsiDrift a b p * partialPsi F p := rfl

/-- Pointwise evaluation of `hopfGen0`. -/
@[simp, grind =] theorem hopfGen0_apply (μ a b : ℝ) (F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ)
    (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) : hopfGen0 μ a b F p =
      (μ * p.1.1 - a * p.1.1 ^ 3) * partialR F p + hopfPsiDrift a b p * partialPsi F p := rfl

/-- Unit-noise second-order elliptic perturbation operator `L₂` of `hopfGenerator`. -/
def hopfGen2 (F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ)
    (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) : ℝ :=
  (1 / (2 * p.1.1)) * partialR F p + (1 / 2) * partialRR F p +
    (1 / (2 * p.1.1 ^ 2)) * partialPsiPsi F p

/-- Definitional expansion of `hopfGen2`. -/
theorem hopfGen2_def (F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ)
    (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) : hopfGen2 F p =
      (1 / (2 * p.1.1)) * partialR F p + (1 / 2) * partialRR F p +
        (1 / (2 * p.1.1 ^ 2)) * partialPsiPsi F p := rfl

/-- Pointwise evaluation of `hopfGen2`. -/
@[simp, grind =] theorem hopfGen2_apply (F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ)
    (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) : hopfGen2 F p =
      (1 / (2 * p.1.1)) * partialR F p + (1 / 2) * partialRR F p +
        (1 / (2 * p.1.1 ^ 2)) * partialPsiPsi F p := rfl

/-- Small-noise perturbative decomposition `L F = L₀ F + σ² L₂ F`. -/
theorem hopfGenerator_eq_hopfGen0_add (μ a b σ : ℝ) (F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ)
    (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    hopfGenerator μ a b σ F p = hopfGen0 μ a b F p + σ ^ 2 * hopfGen2 F p := by
  simp only [hopfGenerator_apply, hopfGenR_apply, hopfGenPsi_apply, hopfRadialDrift_apply,
    hopfGen0_apply, hopfGen2_apply]; ring

/-- Continuity of `hopfGenerator μ a b σ F` for `IsHopfSmooth 2 F`. -/
theorem IsHopfSmooth.continuous_hopfGenerator (μ a b σ : ℝ)
    {F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ} (hF : IsHopfSmooth 2 F) :
    Continuous (hopfGenerator μ a b σ F) := by
  have hr : Continuous (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦ p.1.1) :=
    continuous_subtype_val.comp continuous_fst
  have hr_ne : ∀ p : Set.Ioi (0 : ℝ) × AddCircle Real.pi, 2 * p.1.1 ≠ 0 :=
    fun p ↦ mul_ne_zero two_ne_zero p.1.2.ne'
  have hr2_ne : ∀ p : Set.Ioi (0 : ℝ) × AddCircle Real.pi, 2 * p.1.1 ^ 2 ≠ 0 :=
    fun p ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 p.1.2.ne')
  have hdriftR : Continuous (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦
      hopfRadialDrift μ a σ p.1.1) :=
    ((continuous_const.mul hr).sub (continuous_const.mul (hr.pow 3))).add
      (continuous_const.div (continuous_const.mul hr) hr_ne)
  exact ((hdriftR.mul (hF.partialR (m := 1) (by norm_num)).continuous).add
    (continuous_const.mul (hF.partialRR (m := 0) (by norm_num)).continuous)).add
    (((continuous_hopfPsiDrift a b).mul (hF.partialPsi (m := 1) (by norm_num)).continuous).add
      ((continuous_const.div (continuous_const.mul (hr.pow 2)) hr2_ne).mul
        (hF.partialPsiPsi (m := 0) (by norm_num)).continuous))

private lemma partialR_eq_zero_of_isOpen_zero {G : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ}
    {U : Set (Set.Ioi (0 : ℝ) × AddCircle Real.pi)} (hU : IsOpen U) (hG : ∀ q ∈ U, G q = 0) :
    ∀ q ∈ U, partialR G q = 0 := fun q hq ↦ by
  rw [partialR_def]
  have hmem : {r : Set.Ioi (0 : ℝ) | (r, q.2) ∈ U} ∈ 𝓝 q.1 :=
    (hU.preimage (continuous_id.prodMk continuous_const)).mem_nhds hq
  rw [nhds_subtype_eq_comap] at hmem; obtain ⟨V, hV_nhds, hV_sub⟩ := hmem
  have hev : (fun r : ℝ ↦ if hr : 0 < r then G (⟨r, hr⟩, q.2) else 0) =ᶠ[𝓝 q.1.1] fun _ ↦ 0 := by
    filter_upwards [Filter.inter_mem (isOpen_Ioi.mem_nhds q.1.2) hV_nhds] with r ⟨hr0, hrV⟩
    have hr : 0 < r := hr0; rw [dite_eq_left_of_eq_true (eq_true hr)]; exact hG _ (hV_sub hrV)
  rw [hev.deriv_eq, deriv_const]

private lemma partialPsi_eq_zero_of_isOpen_zero {G : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ}
    {U : Set (Set.Ioi (0 : ℝ) × AddCircle Real.pi)} (hU : IsOpen U) (hG : ∀ q ∈ U, G q = 0) :
    ∀ q ∈ U, partialPsi G q = 0 := fun q hq ↦ by
  rw [partialPsi_def]
  have hcont : Continuous (fun t : ℝ ↦ (q.1, q.2 + (t : AddCircle Real.pi))) :=
    continuous_const.prodMk (continuous_const.add QuotientAddGroup.continuous_mk)
  have hev : (fun t : ℝ ↦ G (q.1, q.2 + (t : AddCircle Real.pi))) =ᶠ[𝓝 0] fun _ ↦ 0 := by
    filter_upwards [(hU.preimage hcont).mem_nhds (by simpa using hq)] with t ht; exact hG _ ht
  rw [hev.deriv_eq, deriv_const]

/-- `hopfGenerator` preserves compact support on `(0, ∞) × AddCircle π`. -/
theorem HasCompactSupport.hopfGenerator (μ a b σ : ℝ)
    {F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ} (hF : HasCompactSupport F) :
    HasCompactSupport (Papers.arxiv_2312_03962.hopfGenerator μ a b σ F) := by
  have hU : IsOpen (tsupport F)ᶜ := (isClosed_tsupport F).isOpen_compl
  have h0 : ∀ q ∈ (tsupport F)ᶜ, F q = 0 := fun _ hq ↦ image_eq_zero_of_notMem_tsupport hq
  have hr1 := partialR_eq_zero_of_isOpen_zero hU h0
  have hr2 := partialR_eq_zero_of_isOpen_zero hU hr1
  have hp1 := partialPsi_eq_zero_of_isOpen_zero hU h0
  have hp2 := partialPsi_eq_zero_of_isOpen_zero hU hp1
  refine HasCompactSupport.of_support_subset_isCompact hF fun p hp ↦ ?_
  by_contra hnot; apply Function.mem_support.mp hp
  rw [hopfGenerator_apply, hopfGenR_apply, hopfGenPsi_apply, hr1 p hnot, partialRR_eq_partialR,
    hr2 p hnot, hp1 p hnot, partialPsiPsi_eq_partialPsi, hp2 p hnot]; ring

/-- Polar reflection `(r, ψ) ↦ (r, -ψ)` on `(0, ∞) × AddCircle π`. -/
def hopfReflPolar (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    Set.Ioi (0 : ℝ) × AddCircle Real.pi := (p.1, -p.2)

/-- Definitional expansion of `hopfReflPolar`. -/
theorem hopfReflPolar_def (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    hopfReflPolar p = (p.1, -p.2) := rfl

/-- Evaluation of `hopfReflPolar` on a pair `(r, ψ)`. -/
@[simp, grind =] theorem hopfReflPolar_apply (r : Set.Ioi (0 : ℝ)) (ψ : AddCircle Real.pi) :
    hopfReflPolar (r, ψ) = (r, -ψ) := rfl

/-- Involution property of `hopfReflPolar`. -/
@[simp] theorem hopfReflPolar_hopfReflPolar (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    hopfReflPolar (hopfReflPolar p) = p := by simp [hopfReflPolar_def]

private lemma partialPsi_comp_hopfReflPolar (F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ)
    (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    partialPsi (F ∘ hopfReflPolar) p = -partialPsi F (hopfReflPolar p) := by
  rw [partialPsi_def, partialPsi_def]
  have heq : (fun t : ℝ ↦ (F ∘ hopfReflPolar) (p.1, p.2 + (t : AddCircle Real.pi))) =
      fun t : ℝ ↦ F (p.1, -p.2 + ((-t : ℝ) : AddCircle Real.pi)) := by
    ext t; dsimp [hopfReflPolar]; congr 2; rw [neg_add]
  rw [heq, deriv_comp_neg (f := fun s : ℝ ↦ F (p.1, -p.2 + (s : AddCircle Real.pi))), neg_zero]; rfl

private lemma hopfPsiDrift_neg_b (a b : ℝ) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    hopfPsiDrift a (-b) p = -hopfPsiDrift a b (hopfReflPolar p) := by
  obtain ⟨r, ψ⟩ := p
  induction ψ using Quotient.inductionOn' with
  | h θ =>
    change hopfPsiDrift a (-b) (r, (θ : AddCircle Real.pi)) =
      -hopfPsiDrift a b (r, ((-θ : ℝ) : AddCircle Real.pi))
    rw [hopfPsiDrift_mk, hopfPsiDrift_mk, Real.cos_neg, Real.sin_neg]; ring

/-- Reflection equivariance of `hopfGenerator` under `b ↦ -b` and `ψ ↦ -ψ`. -/
theorem hopfGenerator_comp_hopfReflPolar (μ a b σ : ℝ)
    (F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    hopfGenerator μ a (-b) σ (F ∘ hopfReflPolar) p =
      hopfGenerator μ a b σ F (hopfReflPolar p) := by
  have hr1 : partialR (F ∘ hopfReflPolar) p = partialR F (hopfReflPolar p) := rfl
  have hr2 : partialRR (F ∘ hopfReflPolar) p = partialRR F (hopfReflPolar p) := rfl
  have hp1 := partialPsi_comp_hopfReflPolar F p
  have hp2 : partialPsiPsi (F ∘ hopfReflPolar) p = partialPsiPsi F (hopfReflPolar p) := by
    rw [partialPsiPsi_eq_partialPsi, partialPsi_def]
    have hfn : (fun t : ℝ ↦ partialPsi (F ∘ hopfReflPolar) (p.1, p.2 + (t : AddCircle Real.pi))) =
        -(fun t : ℝ ↦ (partialPsi F ∘ hopfReflPolar) (p.1, p.2 + (t : AddCircle Real.pi))) :=
      funext fun t ↦ partialPsi_comp_hopfReflPolar F _
    rw [hfn, deriv.neg, ← partialPsi_def, partialPsi_comp_hopfReflPolar (partialPsi F) p, neg_neg]
    rfl
  rw [hopfGenerator_apply, hopfGenerator_apply, hopfGenR_apply, hopfGenR_apply,
    hopfGenPsi_apply, hopfGenPsi_apply, hr1, hr2, hp1, hp2, hopfPsiDrift_neg_b]
  dsimp [hopfReflPolar]; ring

/-- Positive maximum principle for `hopfGenerator` on `IsHopfSmooth 2` observables. -/
theorem hopfGenerator_nonpos_of_isLocalMax (μ a b σ : ℝ)
    {u : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ} {p₀ : Set.Ioi (0 : ℝ) × AddCircle Real.pi}
    (hu : IsHopfSmooth 2 u) (hmax : IsLocalMax u p₀) : hopfGenerator μ a b σ u p₀ ≤ 0 := by
  obtain ⟨r₀, ψ₀⟩ := p₀; induction ψ₀ using Quotient.inductionOn' with
  | h θ₀ =>
    let q₀ : Set.Ioi (0 : ℝ) × AddCircle Real.pi := (r₀, (θ₀ : AddCircle Real.pi))
    obtain ⟨g, hg_c2, hg_ev⟩ := contDiff_radialLocalize hu q₀
    have hcontR : Continuous (fun r : Set.Ioi (0 : ℝ) ↦ (r, q₀.2)) :=
      continuous_id.prodMk continuous_const
    have hlocR : ∀ᶠ r : Set.Ioi (0 : ℝ) in 𝓝 r₀, u (r, q₀.2) ≤ u q₀ := hcontR.continuousAt hmax
    rw [nhds_subtype_eq_comap, Filter.eventually_comap] at hlocR
    have hg_val : g r₀.1 = u q₀ :=
      hg_ev.self_of_nhds.trans (dite_eq_left_of_eq_true (eq_true (r₀.2 : 0 < r₀.1)))
    have hg_max : IsLocalMax g r₀.1 := by
      filter_upwards [isOpen_Ioi.mem_nhds r₀.2, hlocR, hg_ev] with r (hr : 0 < r) hle hgr
      rw [hgr, hg_val, dite_eq_left_of_eq_true (eq_true hr)]; exact hle ⟨r, hr⟩ rfl
    have hcontPsi : Continuous (fun φ : ℝ ↦ (r₀, (φ : AddCircle Real.pi))) :=
      continuous_const.prodMk QuotientAddGroup.continuous_mk
    have hlocPsi : IsLocalMax (fun φ : ℝ ↦ u (r₀, (φ : AddCircle Real.pi))) θ₀ :=
      hcontPsi.continuousAt hmax
    change hopfGenerator μ a b σ u q₀ ≤ 0
    rw [hopfGenerator_apply, hopfGenR_eq_diffGen_of_nhds μ a σ hg_ev,
      show hopfGenPsi a b σ u q₀ = _ from hopfGenPsi_mk_eq_diffGen a b σ u r₀ θ₀]
    exact add_nonpos
      (diffusionGenerator_nonpos_of_isLocalMax_of_contDiff _ hg_c2 hg_max (by positivity))
      (diffusionGenerator_nonpos_of_isLocalMax_of_contDiff _ (contDiff_angularSlice hu r₀)
        hlocPsi (by positivity))

/-- Additivity of `hopfGenerator` on `IsHopfSmooth 2` observables. -/
theorem hopfGenerator_add (μ a b σ : ℝ) {F G : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ}
    (hF : IsHopfSmooth 2 F) (hG : IsHopfSmooth 2 G) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    hopfGenerator μ a b σ (F + G) p = hopfGenerator μ a b σ F p + hopfGenerator μ a b σ G p := by
  obtain ⟨r, ψ⟩ := p; induction ψ using Quotient.inductionOn' with
  | h θ =>
    let p₀ : Set.Ioi (0 : ℝ) × AddCircle Real.pi := (r, (θ : AddCircle Real.pi))
    obtain ⟨f, hf_c2, hf_ev⟩ := contDiff_radialLocalize hF p₀
    obtain ⟨g, hg_c2, hg_ev⟩ := contDiff_radialLocalize hG p₀
    have hfg_ev : (f + g) =ᶠ[𝓝 p₀.1.1]
        fun x : ℝ ↦ if hx : 0 < x then (F + G) (⟨x, hx⟩, p₀.2) else 0 := by
      filter_upwards [hf_ev, hg_ev] with x hfx hgx
      dsimp only [Pi.add_apply]; rw [hfx, hgx]; split_ifs <;> simp
    have hR : hopfGenR μ a σ (F + G) p₀ = hopfGenR μ a σ F p₀ + hopfGenR μ a σ G p₀ := by
      rw [hopfGenR_eq_diffGen_of_nhds μ a σ hfg_ev, hopfGenR_eq_diffGen_of_nhds μ a σ hf_ev,
        hopfGenR_eq_diffGen_of_nhds μ a σ hg_ev, diffusionGenerator_add _ _ hf_c2 hg_c2]
    have hPsi : hopfGenPsi a b σ (F + G) p₀ = hopfGenPsi a b σ F p₀ + hopfGenPsi a b σ G p₀ := by
      dsimp only [p₀]
      rw [hopfGenPsi_mk_eq_diffGen, hopfGenPsi_mk_eq_diffGen, hopfGenPsi_mk_eq_diffGen]
      exact diffusionGenerator_add _ _ (contDiff_angularSlice hF r) (contDiff_angularSlice hG r) θ
    change hopfGenerator μ a b σ (F + G) p₀ =
      hopfGenerator μ a b σ F p₀ + hopfGenerator μ a b σ G p₀
    rw [hopfGenerator_apply, hopfGenerator_apply, hopfGenerator_apply, hR, hPsi]; ring

/-- Scalar multiplication law for `hopfGenerator`. -/
theorem hopfGenerator_smul (μ a b σ c : ℝ) (F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ)
    (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    hopfGenerator μ a b σ (c • F) p = c * hopfGenerator μ a b σ F p := by
  have heq : (fun r : ℝ ↦ if hr : 0 < r then (c • F) (⟨r, hr⟩, p.2) else 0) =
      fun r : ℝ ↦ c * (if hr : 0 < r then F (⟨r, hr⟩, p.2) else 0) := by ext r; split_ifs <;> simp
  have hr1 : partialR (c • F) p = c * partialR F p := by
    rw [partialR_def, partialR_def, heq, deriv_const_mul_field]
  have hr2 : partialRR (c • F) p = c * partialRR F p := by
    rw [partialRR_eq_deriv_deriv, partialRR_eq_deriv_deriv, heq,
      show deriv (fun r : ℝ ↦ c * (if hr : 0 < r then F (⟨r, hr⟩, p.2) else 0)) =
        fun r ↦ c * deriv (fun x : ℝ ↦ if hx : 0 < x then F (⟨x, hx⟩, p.2) else 0) r from
        funext fun _ ↦ deriv_const_mul_field c, deriv_const_mul_field]
  have hp1 : ∀ q, partialPsi (c • F) q = c * partialPsi F q := fun q ↦ by
    rw [partialPsi_def, partialPsi_def]; exact deriv_const_mul_field c
  have hp2 : partialPsiPsi (c • F) p = c * partialPsiPsi F p := by
    rw [partialPsiPsi_def, partialPsiPsi_def,
      show (fun t : ℝ ↦ partialPsi (c • F) (p.1, p.2 + (t : AddCircle Real.pi))) =
        fun t : ℝ ↦ c * partialPsi F (p.1, p.2 + (t : AddCircle Real.pi)) from funext fun _ ↦ hp1 _,
      deriv_const_mul_field]
  rw [hopfGenerator_apply, hopfGenerator_apply, hopfGenR_apply, hopfGenR_apply,
    hopfGenPsi_apply, hopfGenPsi_apply, hr1, hr2, hp1 p, hp2]; ring

/-- Negation homogeneity of `hopfGenerator`. -/
theorem hopfGenerator_neg (μ a b σ : ℝ) (F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ)
    (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    hopfGenerator μ a b σ (-F) p = -hopfGenerator μ a b σ F p := by
  simpa [neg_one_smul] using hopfGenerator_smul μ a b σ (-1) F p

/-- Subtraction linearity of `hopfGenerator` on `IsHopfSmooth 2` observables. -/
theorem hopfGenerator_sub (μ a b σ : ℝ) {F G : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ}
    (hF : IsHopfSmooth 2 F) (hG : IsHopfSmooth 2 G) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    hopfGenerator μ a b σ (F - G) p = hopfGenerator μ a b σ F p - hopfGenerator μ a b σ G p := by
  rw [sub_eq_add_neg, hopfGenerator_add μ a b σ hF hG.neg p, hopfGenerator_neg, sub_eq_add_neg]

/-- Exact bilinear carré du champ formula for `hopfGenerator` on `IsHopfSmooth 2`
observables: `Γ_L(F, G)(r, ψ) = (σ² / 2) ∂_r F ∂_r G + (σ² / (2 r²)) ∂_ψ F ∂_ψ G`. -/
theorem bilinearCarreDuChamp_hopfGenerator (μ a b σ : ℝ)
    {F G : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ}
    (hF : IsHopfSmooth 2 F) (hG : IsHopfSmooth 2 G) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    ProbabilityTheory.bilinearCarreDuChamp (hopfGenerator μ a b σ) F G p =
      (σ ^ 2 / 2) * partialR F p * partialR G p +
        (σ ^ 2 / (2 * p.1.1 ^ 2)) * partialPsi F p * partialPsi G p := by
  obtain ⟨r, ψ⟩ := p; induction ψ using Quotient.inductionOn' with
  | h θ =>
    let p₀ : Set.Ioi (0 : ℝ) × AddCircle Real.pi := (r, (θ : AddCircle Real.pi))
    obtain ⟨f, hf_c2, hf_ev⟩ := contDiff_radialLocalize hF p₀
    obtain ⟨g, hg_c2, hg_ev⟩ := contDiff_radialLocalize hG p₀
    have hfg_ev : (f * g) =ᶠ[𝓝 p₀.1.1]
        fun x : ℝ ↦ if hx : 0 < x then (F * G) (⟨x, hx⟩, p₀.2) else 0 := by
      filter_upwards [hf_ev, hg_ev] with x hfx hgx
      dsimp only [Pi.mul_apply]; rw [hfx, hgx]; split_ifs <;> simp
    have hfv : f p₀.1.1 = F p₀ :=
      hf_ev.self_of_nhds.trans (dite_eq_left_of_eq_true (eq_true (r.2 : 0 < p₀.1.1)))
    have hgv : g p₀.1.1 = G p₀ :=
      hg_ev.self_of_nhds.trans (dite_eq_left_of_eq_true (eq_true (r.2 : 0 < p₀.1.1)))
    have hΓR : bilinearCarreDuChamp (hopfGenR μ a σ) F G p₀ =
        (σ ^ 2 / 2) * partialR F p₀ * partialR G p₀ := by
      rw [bilinearCarreDuChamp_apply, hopfGenR_eq_diffGen_of_nhds μ a σ hfg_ev,
        hopfGenR_eq_diffGen_of_nhds μ a σ hf_ev, hopfGenR_eq_diffGen_of_nhds μ a σ hg_ev,
        ← hfv, ← hgv, ← bilinearCarreDuChamp_apply,
        bilinearCarreDuChamp_diffusionGenerator _ _ hf_c2 hg_c2 p₀.1.1,
        partialR_def, partialR_def, ← hf_ev.deriv_eq, ← hg_ev.deriv_eq]; ring
    have hΓPsi : bilinearCarreDuChamp (hopfGenPsi a b σ) F G p₀ =
        (σ ^ 2 / (2 * p₀.1.1 ^ 2)) * partialPsi F p₀ * partialPsi G p₀ := by
      dsimp only [p₀]; rw [bilinearCarreDuChamp_apply, hopfGenPsi_mk_eq_diffGen,
        hopfGenPsi_mk_eq_diffGen, hopfGenPsi_mk_eq_diffGen]
      have h := bilinearCarreDuChamp_diffusionGenerator
        (fun φ ↦ hopfPsiDrift a b (r, (φ : AddCircle Real.pi))) (fun _ ↦ σ ^ 2 / r.1 ^ 2)
        (contDiff_angularSlice hF r) (contDiff_angularSlice hG r) θ
      rw [bilinearCarreDuChamp_apply] at h
      change (1 / 2 : ℝ) * (diffusionGenerator _ _
          ((fun φ : ℝ ↦ F (r, (φ : AddCircle Real.pi))) *
            (fun φ : ℝ ↦ G (r, (φ : AddCircle Real.pi)))) θ -
        F (r, (θ : AddCircle Real.pi)) *
          diffusionGenerator _ _ (fun φ : ℝ ↦ G (r, (φ : AddCircle Real.pi))) θ -
        G (r, (θ : AddCircle Real.pi)) *
          diffusionGenerator _ _ (fun φ : ℝ ↦ F (r, (φ : AddCircle Real.pi))) θ) = _
      rw [h, partialPsi_mk, partialPsi_mk]; ring
    change bilinearCarreDuChamp (hopfGenerator μ a b σ) F G p₀ = _
    have hsplit : bilinearCarreDuChamp (hopfGenerator μ a b σ) F G p₀ =
        bilinearCarreDuChamp (hopfGenR μ a σ) F G p₀ +
          bilinearCarreDuChamp (hopfGenPsi a b σ) F G p₀ := by
      simp only [bilinearCarreDuChamp_apply, hopfGenerator_apply]; ring
    rw [hsplit, hΓR, hΓPsi]

/-- Diagonal nonnegativity `0 ≤ Γ_L(F, F)(p)` for `hopfGenerator`. -/
theorem bilinearCarreDuChamp_hopfGenerator_self_nonneg (μ a b σ : ℝ)
    {F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ} (hF : IsHopfSmooth 2 F)
    (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    0 ≤ ProbabilityTheory.bilinearCarreDuChamp (hopfGenerator μ a b σ) F F p := by
  rw [bilinearCarreDuChamp_hopfGenerator μ a b σ hF hF p]
  nlinarith [sq_nonneg (partialR F p), sq_nonneg (partialPsi F p),
    show 0 ≤ σ ^ 2 / 2 by positivity, show 0 ≤ σ ^ 2 / (2 * p.1.1 ^ 2) by positivity]

/-- `hopfGenerator` satisfies `ProbabilityTheory.IsDiffusionOperatorOn` on
`{F | IsHopfSmooth 2 F}`. -/
theorem isDiffusionOperatorOn_hopfGenerator (μ a b σ : ℝ) :
    ProbabilityTheory.IsDiffusionOperatorOn (hopfGenerator μ a b σ)
      {F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ | IsHopfSmooth 2 F} := by
  rw [isDiffusionOperatorOn_iff]; intro F hF Φ hΦ p
  obtain ⟨r, ψ⟩ := p; induction ψ using Quotient.inductionOn' with
  | h θ =>
    let p₀ : Set.Ioi (0 : ℝ) × AddCircle Real.pi := (r, (θ : AddCircle Real.pi))
    obtain ⟨f, hf_c2, hf_ev⟩ := contDiff_radialLocalize hF p₀
    have hcomp_ev : (Φ ∘ f) =ᶠ[𝓝 p₀.1.1]
        fun x : ℝ ↦ if hx : 0 < x then (Φ ∘ F) (⟨x, hx⟩, p₀.2) else 0 := by
      filter_upwards [isOpen_Ioi.mem_nhds r.2, hf_ev] with x (hx : 0 < x) hfx
      dsimp only [Function.comp_apply]
      rw [hfx, dite_eq_left_of_eq_true (eq_true hx), dite_eq_left_of_eq_true (eq_true hx)]
    have hfv : f p₀.1.1 = F p₀ :=
      hf_ev.self_of_nhds.trans (dite_eq_left_of_eq_true (eq_true (r.2 : 0 < p₀.1.1)))
    have hR : hopfGenR μ a σ (Φ ∘ F) p₀ = deriv Φ (F p₀) * hopfGenR μ a σ F p₀ +
        deriv (deriv Φ) (F p₀) * ((σ ^ 2 / 2) * partialR F p₀ * partialR F p₀) := by
      rw [hopfGenR_eq_diffGen_of_nhds μ a σ hcomp_ev, hopfGenR_eq_diffGen_of_nhds μ a σ hf_ev,
        isDiffusionOperatorOn_diffusionGenerator _ _ hf_c2 hΦ p₀.1.1,
        bilinearCarreDuChamp_diffusionGenerator_self _ _ hf_c2 p₀.1.1, hfv,
        partialR_def, ← hf_ev.deriv_eq]; ring
    have hPsi : hopfGenPsi a b σ (Φ ∘ F) p₀ = deriv Φ (F p₀) * hopfGenPsi a b σ F p₀ +
        deriv (deriv Φ) (F p₀) *
          ((σ ^ 2 / (2 * p₀.1.1 ^ 2)) * partialPsi F p₀ * partialPsi F p₀) := by
      dsimp only [p₀]; rw [hopfGenPsi_mk_eq_diffGen, hopfGenPsi_mk_eq_diffGen]
      change diffusionGenerator _ _ (Φ ∘ fun φ : ℝ ↦ F (r, (φ : AddCircle Real.pi))) θ = _
      rw [isDiffusionOperatorOn_diffusionGenerator _ _ (contDiff_angularSlice hF r) hΦ θ,
        bilinearCarreDuChamp_diffusionGenerator_self _ _ (contDiff_angularSlice hF r) θ,
        partialPsi_mk]; ring
    change hopfGenerator μ a b σ (Φ ∘ F) p₀ = _
    rw [bilinearCarreDuChamp_hopfGenerator μ a b σ hF hF p₀,
      hopfGenerator_apply, hopfGenerator_apply, hR, hPsi]; ring

/-! ### Part 5: Invariant probability measure predicate on `(0, ∞) × AddCircle π` -/

/-- Infinitesimal stationarity predicate for a probability measure `ν` on
`Set.Ioi (0 : ℝ) × AddCircle Real.pi` with respect to `hopfGenerator μ a b σ`. -/
def IsHopfInvariantProbMeasure (μ a b σ : ℝ)
    (ν : Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi)) : Prop :=
  IsProbabilityMeasure ν ∧ ∀ φ : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ,
    IsHopfSmooth 2 φ → HasCompactSupport φ → ∫ p, hopfGenerator μ a b σ φ p ∂ν = 0

/-- Definitional expansion of `IsHopfInvariantProbMeasure`. -/
theorem isHopfInvariantProbMeasure_def (μ a b σ : ℝ)
    (ν : Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi)) :
    IsHopfInvariantProbMeasure μ a b σ ν = (IsProbabilityMeasure ν ∧
      ∀ φ : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ,
        IsHopfSmooth 2 φ → HasCompactSupport φ → ∫ p, hopfGenerator μ a b σ φ p ∂ν = 0) := rfl

/-- Logical characterization of `IsHopfInvariantProbMeasure`. -/
@[grind =] theorem isHopfInvariantProbMeasure_iff (μ a b σ : ℝ)
    (ν : Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi)) :
    IsHopfInvariantProbMeasure μ a b σ ν ↔ IsProbabilityMeasure ν ∧
      ∀ φ : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ,
        IsHopfSmooth 2 φ → HasCompactSupport φ → ∫ p, hopfGenerator μ a b σ φ p ∂ν = 0 := Iff.rfl

/-- Extracts `IsProbabilityMeasure ν` from `IsHopfInvariantProbMeasure`. -/
theorem IsHopfInvariantProbMeasure.isProbabilityMeasure {μ a b σ : ℝ}
    {ν : Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi)}
    (hν : IsHopfInvariantProbMeasure μ a b σ ν) : IsProbabilityMeasure ν := hν.1

/-- Generator-annihilation identity under `IsHopfInvariantProbMeasure`. -/
theorem IsHopfInvariantProbMeasure.integral_hopfGenerator_eq_zero {μ a b σ : ℝ}
    {ν : Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi)}
    (hν : IsHopfInvariantProbMeasure μ a b σ ν)
    {φ : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ}
    (hφ_smooth : IsHopfSmooth 2 φ) (hφ_supp : HasCompactSupport φ) :
    ∫ p, hopfGenerator μ a b σ φ p ∂ν = 0 := hν.2 φ hφ_smooth hφ_supp

/-- Positive witness: at the deterministic limit-cycle fixed point `(1, π / 2)` for `(μ, a, b, σ) =
(1, 1, 0, 0)`, the Dirac probability measure satisfies `IsHopfInvariantProbMeasure`. -/
theorem isHopfInvariantProbMeasure_dirac_zero_noise :
    IsHopfInvariantProbMeasure 1 1 0 0
      (Measure.dirac (⟨1, zero_lt_one⟩, ((Real.pi / 2 : ℝ) : AddCircle Real.pi))) := by
  refine ⟨Measure.dirac.isProbabilityMeasure, fun φ _ _ ↦ ?_⟩
  rw [integral_dirac, hopfGenerator_eq_hopfGen0_add]
  simp [hopfGen0_apply, hopfPsiDrift_mk, Real.cos_pi_div_two]

/-- Negative witness: for `σ ≠ 0`, `Measure.dirac (1, 0)` is not `IsHopfInvariantProbMeasure`. -/
theorem not_isHopfInvariantProbMeasure_dirac_of_ne_zero (μ a b : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    ¬ IsHopfInvariantProbMeasure μ a b σ
      (Measure.dirac (⟨1, zero_lt_one⟩, (0 : AddCircle Real.pi))) := by
  intro hinv
  let bump : ContDiffBump (1 : ℝ) :=
    { rIn := 1 / 4, rOut := 1 / 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let g : ℝ → ℝ := fun r ↦ bump r * (r - 1) ^ 2
  let φ : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ := fun p ↦ g p.1.1
  have hg_smooth : ContDiff ℝ 2 g := bump.contDiff.mul ((contDiff_id.sub contDiff_const).pow 2)
  have hφ_supp : HasCompactSupport φ := by
    let K : Set (Set.Ioi (0 : ℝ)) := Subtype.val ⁻¹' Set.Icc (1 / 2 : ℝ) (3 / 2)
    have hK : IsCompact K := by
      have heq : K = (fun x : Set.Icc (1 / 2 : ℝ) (3 / 2) ↦
          (⟨x.1, show (0 : ℝ) < x.1 by linarith [x.2.1]⟩ : Set.Ioi (0 : ℝ))) '' Set.univ := by
        ext r; exact ⟨fun hr ↦ ⟨⟨r.1, hr⟩, trivial, rfl⟩, fun ⟨x, _, hx⟩ ↦ hx ▸ x.2⟩
      rw [heq]; exact isCompact_univ.image (Continuous.subtype_mk continuous_subtype_val _)
    refine HasCompactSupport.of_support_subset_isCompact (hK.prod isCompact_univ) fun p hp ↦ ?_
    have hmem : p.1.1 ∈ Function.support bump := fun hzero ↦
      Function.mem_support.mp hp (by simp [φ, g, hzero])
    rw [bump.support_eq, Real.ball_eq_Ioo] at hmem; dsimp only [bump] at hmem
    exact ⟨⟨by linarith [hmem.1], by linarith [hmem.2]⟩, trivial⟩
  have hint := hinv.integral_hopfGenerator_eq_zero (isHopfSmooth_fst_comp hg_smooth.contDiffOn)
    hφ_supp
  rw [integral_dirac, hopfGenerator_fst_comp, diffusionGenerator_apply] at hint
  have hg_nhds : g =ᶠ[𝓝 (1 : ℝ)] fun r ↦ (r - 1) ^ 2 := by
    filter_upwards [Metric.ball_mem_nhds (1 : ℝ) bump.rIn_pos] with r hr
    dsimp [g]; rw [bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hr), one_mul]
  have hd1 : deriv g 1 = 0 := by rw [hg_nhds.deriv_eq]; simp
  have hd2 : deriv (deriv g) 1 = 2 := by
    rw [hg_nhds.deriv.deriv_eq, show deriv (fun r : ℝ ↦ (r - 1) ^ 2) = fun r ↦ 2 * (r - 1) from
      funext fun _ ↦ by simp]; simp
  change hopfRadialDrift μ a σ 1 * deriv g 1 + 1 / 2 * σ ^ 2 * deriv (deriv g) 1 = 0 at hint
  rw [hd1, hd2] at hint; exact pow_ne_zero 2 hσ (by linarith)

end Papers.arxiv_2312_03962
