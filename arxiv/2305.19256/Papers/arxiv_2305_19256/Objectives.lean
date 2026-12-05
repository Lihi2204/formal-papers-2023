/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giannis Daras, Kulin Shah, Yuval Dagan,
   Aravind Gollakota, Alexandros G. Dimakis, Adam Klivans, "Ambient Diffusion: Learning Clean
   Distributions from Corrupted Data", arXiv:2305.19256 (v1), https://arxiv.org/abs/2305.19256.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Bochner.VitaliCaratheodory
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Ambient Diffusion Objectives, Sampling Rules, and Naive Objective Non-Uniqueness

This module formalizes the core mathematical definitions and Section 3 structural properties of
*Ambient Diffusion: Learning Clean Distributions from Corrupted Data* (`arXiv:2305.19256v1`):

- Linear measurement action `mulVecEuclid` on `EuclideanSpace ℝ (Fin n)` with inner-product and
  quadratic-form identities (`‖A x‖ ^ 2 = ⟪x, (Aᵀ * A) x⟫`).
- The standard denoising score-matching objective `denoiseObjective` (Section 2, Eq. 1).
- The naive corrupted score-matching objective `naiveCorruptedObjective` (Section 3.1) and its
  non-uniqueness along `\ker(A)`
  (`naiveCorruptedObjective_eq_of_ae_mulVec_eq`, `naiveCorruptedObjective_add_ker`).
- The Ambient Diffusion further-corrupted objective `ambientCorruptedObjective` (Section 3.1).
- The Fixed Mask Sampler update rule `fixedMaskStep` (Section 3.2) and the Reconstruction
  Guidance Sampler update rule
  `reconstructionGuidanceStep` (Section 3.2, Eq. 9), together with their convexity and
  consistency-invariance reduction lemmas.

## Main declarations

- `Papers.arxiv_2305_19256.mulVecEuclid`: action of `Matrix (Fin m) (Fin n) ℝ` on
  `EuclideanSpace ℝ (Fin n)`.
- `Papers.arxiv_2305_19256.denoiseObjective`: denoising score-matching loss `J(h)`.
- `Papers.arxiv_2305_19256.naiveCorruptedObjective`: naive corrupted objective
  `J_naive^{corr}(h)`.
- `Papers.arxiv_2305_19256.ambientCorruptedObjective`: Ambient Diffusion objective
  `J^{corr}(h)`.
- `Papers.arxiv_2305_19256.fixedMaskStep`: Fixed Mask Sampler update step.
- `Papers.arxiv_2305_19256.reconstructionGuidanceStep`: Reconstruction Guidance Sampler update
  step.
- `Papers.arxiv_2305_19256.naiveCorruptedObjective_eq_of_ae_mulVec_eq` and
  `Papers.arxiv_2305_19256.naiveCorruptedObjective_add_ker`: kernel non-identifiability of the
  naive corrupted objective.
- `Papers.arxiv_2305_19256.fixedMaskStep_mem_segment` and
  `Papers.arxiv_2305_19256.reconstructionGuidanceStep_of_mask_invariant`: sampler properties.

## Source correspondence

- `main.tex` (`arXiv:2305.19256v1`):
  - Section 2, Eq. (1): `denoiseObjective`.
  - Section 3.1, `\label{eq:naive-objective}`: `naiveCorruptedObjective`,
    `naiveCorruptedObjective_eq_of_ae_mulVec_eq`, `naiveCorruptedObjective_add_ker`.
  - Section 3.1, `\label{eq:opt}`: `ambientCorruptedObjective`.
  - Section 3.2, `\label{eq:fixed_mask_update_rule}`: `fixedMaskStep`,
    `fixedMaskStep_weights_sum`, `fixedMaskStep_mem_segment`, `fixedMaskStep_sub_self`,
    `fixedMaskStep_zero_next`.
  - Section 3.2, Eq. (9): `reconstructionGuidanceStep`,
    `reconstructionGuidanceStep_zero_weight`, `reconstructionGuidanceStep_of_mask_invariant`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_19256

open MeasureTheory Real
open scoped Matrix RealInnerProductSpace

section LinearAction

/-- Action of a real `m × n` matrix `A` on `EuclideanSpace ℝ (Fin n)` landing in
`EuclideanSpace ℝ (Fin m)`. -/
def mulVecEuclid {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (A *ᵥ x.ofLp)

/-- Defining formula for `mulVecEuclid`. -/
theorem mulVecEuclid_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    mulVecEuclid A x = WithLp.toLp 2 (A *ᵥ x.ofLp) := rfl

@[simp]
theorem mulVecEuclid_ofLp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (mulVecEuclid A x).ofLp = A *ᵥ x.ofLp := rfl

@[simp]
theorem mulVecEuclid_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    mulVecEuclid A x i = ∑ j : Fin n, A i j * x j := by
  simp [mulVecEuclid, Matrix.mulVec, dotProduct]

@[simp]
theorem mulVecEuclid_zero_matrix {m n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    mulVecEuclid (0 : Matrix (Fin m) (Fin n) ℝ) x = 0 := by
  ext i
  simp

@[simp]
theorem mulVecEuclid_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    mulVecEuclid A (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  ext i
  simp

@[simp]
theorem mulVecEuclid_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    mulVecEuclid (1 : Matrix (Fin n) (Fin n) ℝ) x = x := by
  ext i
  simp [Matrix.one_apply]

@[simp]
theorem mulVecEuclid_add {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    mulVecEuclid A (x + y) = mulVecEuclid A x + mulVecEuclid A y := by
  ext i
  simp [mul_add, Finset.sum_add_distrib]

@[simp]
theorem mulVecEuclid_sub {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    mulVecEuclid A (x - y) = mulVecEuclid A x - mulVecEuclid A y := by
  ext i
  simp [mul_sub, Finset.sum_sub_distrib]

@[simp]
theorem mulVecEuclid_smul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    mulVecEuclid A (c • x) = c • mulVecEuclid A x := by
  ext i
  simp [mul_left_comm, Finset.mul_sum]

@[simp]
theorem mulVecEuclid_mul {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    mulVecEuclid (A * B) x = mulVecEuclid A (mulVecEuclid B x) := by
  ext i
  simp only [mulVecEuclid_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Bundled continuous linear map version of `mulVecEuclid A`. -/
def mulVecCLM {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap.comp
    ((Matrix.mulVecLin A).comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap)
    |>.toContinuousLinearMap

@[simp]
theorem mulVecCLM_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    mulVecCLM A x = mulVecEuclid A x := rfl

@[fun_prop]
theorem continuous_mulVecEuclid {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Continuous (mulVecEuclid A) :=
  (mulVecCLM A).continuous

@[fun_prop]
theorem measurable_mulVecEuclid {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Measurable (mulVecEuclid A) :=
  (continuous_mulVecEuclid A).measurable

/-- Joint continuity of `(A, x) ↦ mulVecEuclid A x`. -/
@[fun_prop]
theorem continuous_mulVecEuclid_uncurry {m n : ℕ} :
    Continuous (fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
      mulVecEuclid p.1 p.2) := by
  have hpi : Continuous (fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
      fun i : Fin m ↦ ∑ j : Fin n, p.1 i j * p.2 j) := by
    refine continuous_pi fun i ↦ ?_
    have hterm : ∀ j : Fin n, Continuous (fun p : Matrix (Fin m) (Fin n) ℝ ×
        EuclideanSpace ℝ (Fin n) ↦ p.1 i j * p.2 j) := fun j ↦ by
      have h1 : Continuous (fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
          p.1 i j) := (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
      have h2 : Continuous (fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
          p.2 j) := (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).comp continuous_snd
      exact h1.mul h2
    fun_prop
  exact (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toContinuousLinearEquiv.continuous.comp hpi

@[fun_prop]
theorem measurable_mulVecEuclid_uncurry {m n : ℕ} :
    Measurable (fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
      mulVecEuclid p.1 p.2) :=
  continuous_mulVecEuclid_uncurry.measurable

/-- Transpose adjunction identity `⟪A x, y⟫ = ⟪x, Aᵀ y⟫` in `EuclideanSpace`. -/
theorem inner_mulVecEuclid_left {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪mulVecEuclid A x, y⟫ = ⟪x, mulVecEuclid Aᵀ y⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mulVecEuclid_apply,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Quadratic form identity `‖A x‖ ^ 2 = ⟪x, (Aᵀ * A) x⟫` in `EuclideanSpace`. -/
theorem norm_mulVecEuclid_sq_eq_inner_transpose_mul {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖mulVecEuclid A x‖ ^ 2 = ⟪x, mulVecEuclid (Aᵀ * A) x⟫ := by
  rw [← real_inner_self_eq_norm_sq, inner_mulVecEuclid_left, mulVecEuclid_mul]

/-- Bilinear polarization `⟪A u, A v⟫ = ⟪u, (Aᵀ * A) v⟫` in `EuclideanSpace`. -/
theorem inner_mulVecEuclid_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪mulVecEuclid A u, mulVecEuclid A v⟫ = ⟪u, mulVecEuclid (Aᵀ * A) v⟫ := by
  rw [inner_mulVecEuclid_left, mulVecEuclid_mul]

end LinearAction

section Objectives

/-- Standard denoising score-matching objective (Section 2, Eq. 1):
`J(h) = (1 / 2) * 𝔼_{(x₀, xₜ)} [‖h(xₜ) - x₀‖ ^ 2]`. -/
def denoiseObjective {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ∫ p, ‖h p.2 - p.1‖ ^ 2 ∂μ

/-- Defining formula for `denoiseObjective`. -/
theorem denoiseObjective_def {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    denoiseObjective μ h = (1 / 2 : ℝ) * ∫ p, ‖h p.2 - p.1‖ ^ 2 ∂μ := rfl

theorem denoiseObjective_nonneg {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    0 ≤ denoiseObjective μ h := by
  rw [denoiseObjective_def]
  exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Naive corrupted score-matching objective (Section 3.1):
`J_naive^{corr}(h) = (1 / 2) * 𝔼_{(x₀, xₜ, A)} [‖A (h(A, A xₜ) - x₀)‖ ^ 2]`.
Here `ω.1 = (x₀, xₜ)` and `ω.2 = A`. -/
def naiveCorruptedObjective {m n : ℕ}
    (μ : Measure ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      Matrix (Fin m) (Fin n) ℝ))
    (h : Matrix (Fin m) (Fin n) ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) :
    ℝ :=
  (1 / 2 : ℝ) *
    ∫ ω, ‖mulVecEuclid ω.2 (h ω.2 (mulVecEuclid ω.2 ω.1.2) - ω.1.1)‖ ^ 2 ∂μ

/-- Defining formula for `naiveCorruptedObjective`. -/
theorem naiveCorruptedObjective_def {m n : ℕ}
    (μ : Measure ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      Matrix (Fin m) (Fin n) ℝ))
    (h : Matrix (Fin m) (Fin n) ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) :
    naiveCorruptedObjective μ h =
      (1 / 2 : ℝ) *
        ∫ ω, ‖mulVecEuclid ω.2 (h ω.2 (mulVecEuclid ω.2 ω.1.2) - ω.1.1)‖ ^ 2 ∂μ := rfl

theorem naiveCorruptedObjective_nonneg {m n : ℕ}
    (μ : Measure ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      Matrix (Fin m) (Fin n) ℝ))
    (h : Matrix (Fin m) (Fin n) ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) :
    0 ≤ naiveCorruptedObjective μ h := by
  rw [naiveCorruptedObjective_def]
  exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Section 3.1 kernel invariance of `naiveCorruptedObjective`: if `A h'(A, A xₜ) = A h(A, A xₜ)`
almost surely, then `J_naive^{corr}(h') = J_naive^{corr}(h)`. In particular, any `h'` agreeing
with `𝔼[x₀ | A xₜ, A]` on `range(Aᵀ)` achieves the exact same naive objective value regardless
of its behavior on `\ker(A)`. -/
theorem naiveCorruptedObjective_eq_of_ae_mulVec_eq {m n : ℕ}
    {μ : Measure ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      Matrix (Fin m) (Fin n) ℝ)}
    {h h' : Matrix (Fin m) (Fin n) ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hae : ∀ᵐ ω ∂μ,
      mulVecEuclid ω.2 (h' ω.2 (mulVecEuclid ω.2 ω.1.2)) =
        mulVecEuclid ω.2 (h ω.2 (mulVecEuclid ω.2 ω.1.2))) :
    naiveCorruptedObjective μ h' = naiveCorruptedObjective μ h := by
  simp only [naiveCorruptedObjective_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hae] with ω hω
  simp only [mulVecEuclid_sub, hω]

/-- Perturbing a predictor in `naiveCorruptedObjective` by any vector field `v` taking values in
`\ker(A)` leaves the naive objective value completely unchanged. -/
theorem naiveCorruptedObjective_add_ker {m n : ℕ}
    (μ : Measure ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      Matrix (Fin m) (Fin n) ℝ))
    (h v : Matrix (Fin m) (Fin n) ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (hv : ∀ A y, mulVecEuclid A (v A y) = 0) :
    naiveCorruptedObjective μ (fun A y ↦ h A y + v A y) = naiveCorruptedObjective μ h := by
  refine naiveCorruptedObjective_eq_of_ae_mulVec_eq (ae_of_all _ fun ω ↦ ?_)
  simp [hv]

/-- Ambient Diffusion further-corrupted objective (Section 3.1):
`J^{corr}(h) = (1 / 2) * 𝔼_{(x₀, xₜ, A, Ã)} [‖A (h(Ã, Ã xₜ) - x₀)‖ ^ 2]`.
Here `ω.1 = (x₀, xₜ)` and `ω.2 = (A, Ã)`. -/
def ambientCorruptedObjective {m k n : ℕ}
    (μ : Measure ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin k) (Fin n) ℝ)))
    (h : Matrix (Fin k) (Fin n) ℝ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)) :
    ℝ :=
  (1 / 2 : ℝ) *
    ∫ ω, ‖mulVecEuclid ω.2.1 (h ω.2.2 (mulVecEuclid ω.2.2 ω.1.2) - ω.1.1)‖ ^ 2 ∂μ

/-- Defining formula for `ambientCorruptedObjective`. -/
theorem ambientCorruptedObjective_def {m k n : ℕ}
    (μ : Measure ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin k) (Fin n) ℝ)))
    (h : Matrix (Fin k) (Fin n) ℝ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)) :
    ambientCorruptedObjective μ h =
      (1 / 2 : ℝ) *
        ∫ ω, ‖mulVecEuclid ω.2.1
          (h ω.2.2 (mulVecEuclid ω.2.2 ω.1.2) - ω.1.1)‖ ^ 2 ∂μ := rfl

theorem ambientCorruptedObjective_nonneg {m k n : ℕ}
    (μ : Measure ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin k) (Fin n) ℝ)))
    (h : Matrix (Fin k) (Fin n) ℝ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)) :
    0 ≤ ambientCorruptedObjective μ h := by
  rw [ambientCorruptedObjective_def]
  exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Invariance of `ambientCorruptedObjective` under almost-everywhere equality of `h(Ã, Ã xₜ)`. -/
theorem ambientCorruptedObjective_eq_of_ae_eq {m k n : ℕ}
    {μ : Measure ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin k) (Fin n) ℝ))}
    {h h' : Matrix (Fin k) (Fin n) ℝ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    (hae : ∀ᵐ ω ∂μ,
      h' ω.2.2 (mulVecEuclid ω.2.2 ω.1.2) = h ω.2.2 (mulVecEuclid ω.2.2 ω.1.2)) :
    ambientCorruptedObjective μ h' = ambientCorruptedObjective μ h := by
  simp only [ambientCorruptedObjective_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hae] with ω hω
  rw [hω]

end Objectives

section Sampling

/-- Fixed Mask Sampler discretized reverse diffusion step (Section 3.2):
`x_{t - Δt} = γ_t x_t + (1 - γ_t) x̂_0`, where `γ_t = σ_{t - Δt} / σ_t`. -/
def fixedMaskStep {n : ℕ} (σ_curr σ_next : ℝ)
    (x_t x_hat : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (σ_next / σ_curr) • x_t + (1 - σ_next / σ_curr) • x_hat

/-- Defining formula for `fixedMaskStep`. -/
theorem fixedMaskStep_def {n : ℕ} (σ_curr σ_next : ℝ)
    (x_t x_hat : EuclideanSpace ℝ (Fin n)) :
    fixedMaskStep σ_curr σ_next x_t x_hat =
      (σ_next / σ_curr) • x_t + (1 - σ_next / σ_curr) • x_hat := rfl

/-- The affine combination weights in `fixedMaskStep` always sum to `1`. -/
theorem fixedMaskStep_weights_sum (σ_curr σ_next : ℝ) :
    σ_next / σ_curr + (1 - σ_next / σ_curr) = 1 := by
  ring

/-- When `0 ≤ σ_{t - Δt} ≤ σ_t` and `0 < σ_t`, the Fixed Mask Sampler update `fixedMaskStep`
lies in the closed line segment between `x_t` and `x̂_0`. -/
theorem fixedMaskStep_mem_segment {n : ℕ} {σ_curr σ_next : ℝ}
    (hcurr : 0 < σ_curr) (hnext_nonneg : 0 ≤ σ_next) (hle : σ_next ≤ σ_curr)
    (x_t x_hat : EuclideanSpace ℝ (Fin n)) :
    fixedMaskStep σ_curr σ_next x_t x_hat ∈ segment ℝ x_t x_hat := by
  refine ⟨σ_next / σ_curr, 1 - σ_next / σ_curr, div_nonneg hnext_nonneg hcurr.le, ?_,
    fixedMaskStep_weights_sum σ_curr σ_next, rfl⟩
  rw [sub_nonneg, div_le_one hcurr]
  exact hle

/-- Increment identity `fixedMaskStep σ_curr σ_next x_t x_hat - x_t = (1 - γ_t) • (x̂_0 - x_t)`. -/
theorem fixedMaskStep_sub_self {n : ℕ} (σ_curr σ_next : ℝ)
    (x_t x_hat : EuclideanSpace ℝ (Fin n)) :
    fixedMaskStep σ_curr σ_next x_t x_hat - x_t =
      (1 - σ_next / σ_curr) • (x_hat - x_t) := by
  rw [fixedMaskStep_def]
  module

/-- At the final noise level `σ_{t - Δt} = 0` (with `σ_t ≠ 0`), `fixedMaskStep` outputs `x̂_0`. -/
@[simp]
theorem fixedMaskStep_zero_next {n : ℕ} {σ_curr : ℝ}
    (x_t x_hat : EuclideanSpace ℝ (Fin n)) :
    fixedMaskStep σ_curr 0 x_t x_hat = x_hat := by
  simp [fixedMaskStep]

/-- Reconstruction Guidance Sampler update rule (Section 3.2, Eq. 9):
`x_{t - Δt} = γ_t x_t + (1 - γ_t) x̂_0(Ã, x_t) -
w_t ∇_{x_t} 𝔼_{A'} [‖x̂_0(Ã, x_t) - x̂_0(Ã', x_t)‖ ^ 2]`. -/
def reconstructionGuidanceStep {k n : ℕ} (σ_curr σ_next w : ℝ)
    (A_tilde : Matrix (Fin k) (Fin n) ℝ)
    (x_t : EuclideanSpace ℝ (Fin n))
    (est : Matrix (Fin k) (Fin n) ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (pA : Measure (Matrix (Fin k) (Fin n) ℝ)) : EuclideanSpace ℝ (Fin n) :=
  fixedMaskStep σ_curr σ_next x_t (est A_tilde x_t) -
    w • gradient (fun x ↦ ∫ A', ‖est A_tilde x - est A' x‖ ^ 2 ∂pA) x_t

/-- Defining formula for `reconstructionGuidanceStep`. -/
theorem reconstructionGuidanceStep_def {k n : ℕ} (σ_curr σ_next w : ℝ)
    (A_tilde : Matrix (Fin k) (Fin n) ℝ)
    (x_t : EuclideanSpace ℝ (Fin n))
    (est : Matrix (Fin k) (Fin n) ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (pA : Measure (Matrix (Fin k) (Fin n) ℝ)) :
    reconstructionGuidanceStep σ_curr σ_next w A_tilde x_t est pA =
      fixedMaskStep σ_curr σ_next x_t (est A_tilde x_t) -
        w • gradient (fun x ↦ ∫ A', ‖est A_tilde x - est A' x‖ ^ 2 ∂pA) x_t := rfl

/-- When the guidance weight `w_t = 0`, `reconstructionGuidanceStep` reduces identically to
`fixedMaskStep`. -/
@[simp]
theorem reconstructionGuidanceStep_zero_weight {k n : ℕ} (σ_curr σ_next : ℝ)
    (A_tilde : Matrix (Fin k) (Fin n) ℝ)
    (x_t : EuclideanSpace ℝ (Fin n))
    (est : Matrix (Fin k) (Fin n) ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (pA : Measure (Matrix (Fin k) (Fin n) ℝ)) :
    reconstructionGuidanceStep σ_curr σ_next 0 A_tilde x_t est pA =
      fixedMaskStep σ_curr σ_next x_t (est A_tilde x_t) := by
  simp [reconstructionGuidanceStep]

/-- If the restoration estimator `est` is independent of the mask `A'`, the consistency discrepancy
vanishes identically and `reconstructionGuidanceStep` reduces to `fixedMaskStep`. -/
theorem reconstructionGuidanceStep_of_mask_invariant {k n : ℕ} (σ_curr σ_next w : ℝ)
    (A_tilde : Matrix (Fin k) (Fin n) ℝ)
    (x_t : EuclideanSpace ℝ (Fin n))
    (est : Matrix (Fin k) (Fin n) ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (pA : Measure (Matrix (Fin k) (Fin n) ℝ))
    (hinv : ∀ A' x, est A' x = est A_tilde x) :
    reconstructionGuidanceStep σ_curr σ_next w A_tilde x_t est pA =
      fixedMaskStep σ_curr σ_next x_t (est A_tilde x_t) := by
  have hzero : (fun x ↦ ∫ A', ‖est A_tilde x - est A' x‖ ^ 2 ∂pA) = fun _ ↦ (0 : ℝ) := by
    ext x
    simp [hinv]
  rw [reconstructionGuidanceStep_def, hzero]
  simp

end Sampling

end Papers.arxiv_2305_19256
