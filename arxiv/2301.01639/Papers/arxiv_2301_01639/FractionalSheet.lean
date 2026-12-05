module

/- Source paper attribution (adapted work):
   Adapted from: Marko Voutilainen, Lauri Viitasaari, and Pauliina Ilmonen,
   "On Lamperti transformation and characterisations of discrete random fields",
   arXiv:2301.01639 (v1), https://arxiv.org/abs/2301.01639v1.
   Copyright (c) 2023 Marko Voutilainen, Lauri Viitasaari, and Pauliina Ilmonen.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Probability.StochasticProcess.TwoSidedFbm

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Multi-Parameter Fractional Brownian Sheets

This module constructs the continuous-parameter two-sided $N$-dimensional fractional Brownian sheet
on $\mathbb{R}^N$ (`Fin N → ℝ`) and proves its Gaussianity, coordinate boundary vanishing, unit
normalization at $(1, \dots, 1)$, componentwise self-similarity, and stationary rectangular
increments:

1. **Schur Product Closure for Covariance Kernels**: pointwise multiplication
   (`Papers.arxiv_2301_01639.isCovarianceKernel_mul`) and finite products
   (`Papers.arxiv_2301_01639.isCovarianceKernel_prod`) of positive-semidefinite
   `ProbabilityTheory.IsCovarianceKernel` kernels.
2. **Two-Sided Fractional Brownian Covariance on $\mathbb{R}$**: building on
   `ProbabilityTheory.twoSidedFbmCov`, `ProbabilityTheory.isCovarianceKernel_twoSidedFbmCov` (for
   $0 < H \le 1$), and `ProbabilityTheory.fbmCov` on $\mathbb{R}_{\ge 0}$ (imported from
   `PaperLib.Probability.StochasticProcess.TwoSidedFbm`), positive homogeneity
   (`Papers.arxiv_2301_01639.twoSidedFbmCov_mul`) and shift-invariance of rectangular increment
   covariances across all of $\mathbb{R}$ (`Papers.arxiv_2301_01639.twoSidedFbmCov_rect_add`,
   `Papers.arxiv_2301_01639.twoSidedFbmCov_inc_shift`).
3. **$N$-Parameter Fractional Brownian Sheet**: tensor-product covariance kernel
   `Papers.arxiv_2301_01639.fbsCov`, canonical path-space probability law
   `Papers.arxiv_2301_01639.fbsLaw` (via `ProbabilityTheory.gaussianProcessLaw`) on
   `Papers.arxiv_2301_01639.FbsSpace`, coordinate field `Papers.arxiv_2301_01639.fbsField`
   (a `ProbabilityTheory.IsGaussianProcess`), rectangular increments
   `Papers.arxiv_2301_01639.fbsRectInc`, componentwise $H$-self-similarity
   (`Papers.arxiv_2301_01639.identDistrib_fbsField_scale`), stationary rectangular increments
   (`Papers.arxiv_2301_01639.identDistrib_fbsRectInc_shift`), unit-cube increment second moment,
   and the exact two-dimensional diagonal increment second moment
   (`Papers.arxiv_2301_01639.integral_sub_sq_fbsField_two`).

## Main declarations

* `Papers.arxiv_2301_01639.isCovarianceKernel_mul`,
  `Papers.arxiv_2301_01639.isCovarianceKernel_prod`
* `Papers.arxiv_2301_01639.twoSidedFbmCov_mul`,
  `Papers.arxiv_2301_01639.twoSidedFbmCov_rect_add`,
  `Papers.arxiv_2301_01639.twoSidedFbmCov_inc_shift`
* `Papers.arxiv_2301_01639.fbsCov`, `Papers.arxiv_2301_01639.fbsCov_def`,
  `Papers.arxiv_2301_01639.fbsCov_apply`, `Papers.arxiv_2301_01639.fbsCov_symm`,
  `Papers.arxiv_2301_01639.fbsCov_ones`,
  `Papers.arxiv_2301_01639.fbsCov_eq_zero_of_coord_zero`,
  `Papers.arxiv_2301_01639.fbsCov_scale`, `Papers.arxiv_2301_01639.isCovarianceKernel_fbsCov`
* `Papers.arxiv_2301_01639.FbsSpace`, `Papers.arxiv_2301_01639.fbsLaw`,
  `Papers.arxiv_2301_01639.fbsLaw_def`,
  `Papers.arxiv_2301_01639.instIsProbabilityMeasureFbsLaw`,
  `Papers.arxiv_2301_01639.fbsField`, `Papers.arxiv_2301_01639.fbsField_def`,
  `Papers.arxiv_2301_01639.fbsField_apply`, `Papers.arxiv_2301_01639.measurable_fbsField`,
  `Papers.arxiv_2301_01639.isGaussianProcess_fbsField`,
  `Papers.arxiv_2301_01639.hasLaw_fbsField`,
  `Papers.arxiv_2301_01639.memLp_two_fbsField`,
  `Papers.arxiv_2301_01639.integrable_fbsField`,
  `Papers.arxiv_2301_01639.integral_fbsField`,
  `Papers.arxiv_2301_01639.covariance_fbsField`,
  `Papers.arxiv_2301_01639.integral_mul_fbsField`,
  `Papers.arxiv_2301_01639.integral_sq_fbsField_ones`,
  `Papers.arxiv_2301_01639.fbsField_coord_zero_ae_eq_zero`,
  `Papers.arxiv_2301_01639.identDistrib_fbsField_scale`
* `Papers.arxiv_2301_01639.fbsRectInc`, `Papers.arxiv_2301_01639.fbsRectInc_def`,
  `Papers.arxiv_2301_01639.fbsRectInc_apply`,
  `Papers.arxiv_2301_01639.fbsRectInc_sub_one_eq`,
  `Papers.arxiv_2301_01639.measurable_fbsRectInc`,
  `Papers.arxiv_2301_01639.isGaussianProcess_fbsRectInc`,
  `Papers.arxiv_2301_01639.memLp_two_fbsRectInc`,
  `Papers.arxiv_2301_01639.integrable_fbsRectInc`,
  `Papers.arxiv_2301_01639.integral_fbsRectInc`,
  `Papers.arxiv_2301_01639.covariance_fbsRectInc`,
  `Papers.arxiv_2301_01639.covariance_fbsRectInc_shift`,
  `Papers.arxiv_2301_01639.identDistrib_fbsRectInc_shift`,
  `Papers.arxiv_2301_01639.integral_sq_fbsRectInc_unit`,
  `Papers.arxiv_2301_01639.integral_sq_fbsRectInc_unit_pos`
* `Papers.arxiv_2301_01639.integral_sub_sq_fbsField_two`,
  `Papers.arxiv_2301_01639.one_lt_integral_sub_sq_fbsField_two`

## Source correspondence

* `discretefields-arxiv.tex` (`arXiv:2301.01639v1`):
  * `\label{subsec:example}` (continuous-parameter self-similar Gaussian random field $\tilde{X}$
    with stationary rectangular increments and $\mathbb{E}[\tilde{X}(1, \dots, 1)^2] = 1$):
    `Papers.arxiv_2301_01639.fbsCov`, `Papers.arxiv_2301_01639.fbsLaw`,
    `Papers.arxiv_2301_01639.fbsField`, `Papers.arxiv_2301_01639.isGaussianProcess_fbsField`,
    `Papers.arxiv_2301_01639.integral_sq_fbsField_ones`,
    `Papers.arxiv_2301_01639.identDistrib_fbsField_scale`,
    `Papers.arxiv_2301_01639.fbsRectInc`,
    `Papers.arxiv_2301_01639.identDistrib_fbsRectInc_shift`,
    `Papers.arxiv_2301_01639.integral_sq_fbsRectInc_unit`,
    `Papers.arxiv_2301_01639.integral_sub_sq_fbsField_two`.
  * `\label{defi:self-similarity}`,
    `\label{rem:connection}` (continuous componentwise self-similarity and rectangular increments):
    `Papers.arxiv_2301_01639.fbsRectInc_sub_one_eq`,
    `Papers.arxiv_2301_01639.covariance_fbsRectInc`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_01639

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix NNReal

/-! ### Schur product closure for covariance kernels -/

section CovarianceKernelProd

variable {T : Type*}

/-- Pointwise (Schur/Hadamard) product of two positive-semidefinite covariance kernels is a
covariance kernel. -/
theorem isCovarianceKernel_mul {K₁ K₂ : T → T → ℝ}
    (h₁ : IsCovarianceKernel K₁) (h₂ : IsCovarianceKernel K₂) :
    IsCovarianceKernel (fun s t ↦ K₁ s t * K₂ s t) := by
  rw [isCovarianceKernel_iff] at h₁ h₂ ⊢
  intro I
  have heq : (Matrix.of fun i j : I ↦ K₁ i j * K₂ i j) =
      (Matrix.of fun i j : I ↦ K₁ i j) ⊙ (Matrix.of fun i j : I ↦ K₂ i j) := by
    ext; simp [Matrix.hadamard_apply]
  exact heq ▸ (h₁ I).hadamard (h₂ I)

/-- Pointwise finite product of positive-semidefinite covariance kernels is a covariance kernel. -/
theorem isCovarianceKernel_prod {ι : Type*} [Fintype ι] {K : ι → T → T → ℝ}
    (hK : ∀ l, IsCovarianceKernel (K l)) :
    IsCovarianceKernel (fun s t ↦ ∏ l, K l s t) := by
  classical
  have hmem : ∀ s : Finset ι, IsCovarianceKernel (fun u v ↦ ∏ l ∈ s, K l u v) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simpa using isCovarianceKernel_const (T := T) zero_le_one
    | insert a s ha ih =>
      have heq : (fun u v : T ↦ ∏ l ∈ insert a s, K l u v) =
          fun u v ↦ K a u v * ∏ l ∈ s, K l u v := by
        ext u v; exact Finset.prod_insert ha
      exact heq ▸ isCovarianceKernel_mul (hK a) ih
  exact hmem Finset.univ

end CovarianceKernelProd

/-! ### Two-sided one-dimensional fractional Brownian covariance kernel on `ℝ` -/

section TwoSidedFbmCovariance

/-- Positive homogeneity of `twoSidedFbmCov`: for `0 < c`, scaling both arguments by `c` scales the
covariance by `c ^ (2 * H)`. -/
theorem twoSidedFbmCov_mul (H : ℝ) {c : ℝ} (hc : 0 < c) (u v : ℝ) :
    twoSidedFbmCov H (c * u) (c * v) = c ^ (2 * H) * twoSidedFbmCov H u v := by
  rw [twoSidedFbmCov_scale, abs_of_pos hc]

/-- Translation invariance of one-dimensional interval increment covariances of `twoSidedFbmCov` on
all of `ℝ`. -/
theorem twoSidedFbmCov_rect_add (H a₁ b₁ a₂ b₂ h : ℝ) :
    twoSidedFbmCov H (b₁ + h) (b₂ + h) - twoSidedFbmCov H (a₁ + h) (b₂ + h) -
        twoSidedFbmCov H (b₁ + h) (a₂ + h) + twoSidedFbmCov H (a₁ + h) (a₂ + h) =
      twoSidedFbmCov H b₁ b₂ - twoSidedFbmCov H a₁ b₂ -
        twoSidedFbmCov H b₁ a₂ + twoSidedFbmCov H a₁ a₂ := by
  simp only [twoSidedFbmCov_apply, add_sub_add_right_eq_sub]
  ring

/-- Lag-form translation invariance of one-dimensional increment covariances of `twoSidedFbmCov` on
all of `ℝ`. -/
theorem twoSidedFbmCov_inc_shift (H s t a b h : ℝ) :
    twoSidedFbmCov H (s + h) (t + h) - twoSidedFbmCov H (s - a + h) (t + h) -
        twoSidedFbmCov H (s + h) (t - b + h) + twoSidedFbmCov H (s - a + h) (t - b + h) =
      twoSidedFbmCov H s t - twoSidedFbmCov H (s - a) t -
        twoSidedFbmCov H s (t - b) + twoSidedFbmCov H (s - a) (t - b) :=
  twoSidedFbmCov_rect_add H (s - a) s (t - b) t h

end TwoSidedFbmCovariance

/-! ### Multi-parameter fractional Brownian sheet covariance, law, and coordinate field -/

section FractionalBrownianSheet

/-- The **$N$-parameter fractional Brownian sheet covariance kernel** on `Fin N → ℝ` with Hurst
multi-index `H : Fin N → ℝ`, defined as the tensor product of `twoSidedFbmCov (H l)` across
coordinates `l : Fin N`. -/
noncomputable def fbsCov {N : ℕ} (H : Fin N → ℝ) (x y : Fin N → ℝ) : ℝ :=
  ∏ l, twoSidedFbmCov (H l) (x l) (y l)

/-- Definitional expansion of `fbsCov`. -/
theorem fbsCov_def {N : ℕ} (H : Fin N → ℝ) :
    fbsCov H = fun x y : Fin N → ℝ ↦ ∏ l, twoSidedFbmCov (H l) (x l) (y l) :=
  rfl

/-- Pointwise evaluation formula for `fbsCov`. -/
@[simp, grind =]
theorem fbsCov_apply {N : ℕ} (H : Fin N → ℝ) (x y : Fin N → ℝ) :
    fbsCov H x y = ∏ l, twoSidedFbmCov (H l) (x l) (y l) :=
  rfl

/-- Symmetry of `fbsCov`: `fbsCov H x y = fbsCov H y x`. -/
theorem fbsCov_symm {N : ℕ} (H : Fin N → ℝ) (x y : Fin N → ℝ) :
    fbsCov H x y = fbsCov H y x := by
  simp only [fbsCov_apply, twoSidedFbmCov_symm]

/-- Unit normalization at `(1, …, 1)`: if `H l ≠ 0` for all `l`, then
`fbsCov H (fun _ ↦ 1) (fun _ ↦ 1) = 1`. -/
theorem fbsCov_ones {N : ℕ} {H : Fin N → ℝ} (hH : ∀ l, H l ≠ 0) :
    fbsCov H (fun _ ↦ 1) (fun _ ↦ 1) = 1 := by
  rw [fbsCov_apply]
  refine Finset.prod_eq_one fun l _ ↦ ?_
  rw [twoSidedFbmCov_self (hH l), abs_one, Real.one_rpow]

/-- Coordinate-hyperplane vanishing of `fbsCov`: if `H l ≠ 0` and `x l = 0`, then
`fbsCov H x y = 0`. -/
theorem fbsCov_eq_zero_of_coord_zero {N : ℕ} {H : Fin N → ℝ} {x y : Fin N → ℝ} {l : Fin N}
    (hHl : H l ≠ 0) (hxl : x l = 0) :
    fbsCov H x y = 0 := by
  rw [fbsCov_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ l) (by rw [hxl, twoSidedFbmCov_zero_left hHl])

/-- Componentwise scaling law for `fbsCov`: for `c : Fin N → ℝ` with `∀ l, 0 < c l`, scaling each
coordinate `l` by `c l` multiplies `fbsCov H` by `(∏ l, (c l) ^ (H l)) ^ 2`. -/
theorem fbsCov_scale {N : ℕ} (H : Fin N → ℝ) {c : Fin N → ℝ} (hc : ∀ l, 0 < c l)
    (x y : Fin N → ℝ) :
    fbsCov H (fun l ↦ c l * x l) (fun l ↦ c l * y l) =
      (∏ l, (c l) ^ (H l)) ^ 2 * fbsCov H x y := by
  simp only [fbsCov_apply, twoSidedFbmCov_mul _ (hc _), Finset.prod_mul_distrib, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [mul_comm 2 (H l), Real.rpow_mul (hc l).le, Real.rpow_two]

/-- **Positive semidefiniteness of `fbsCov`**: when `0 < H l ≤ 1` for every `l : Fin N`,
`fbsCov H` is a positive-semidefinite covariance kernel on `Fin N → ℝ`. -/
theorem isCovarianceKernel_fbsCov {N : ℕ} {H : Fin N → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) :
    IsCovarianceKernel (fbsCov H) := by
  rw [fbsCov_def]
  exact isCovarianceKernel_prod fun l ↦
    (isCovarianceKernel_twoSidedFbmCov (hH0 l) (hH1 l)).comp (fun x : Fin N → ℝ ↦ x l)

/-- Canonical sample space `(Fin N → ℝ) → ℝ` of real-valued random fields on `ℝ ^ N`. -/
abbrev FbsSpace (N : ℕ) : Type := (Fin N → ℝ) → ℝ

/-- **Canonical fractional Brownian sheet probability law** on `FbsSpace N` with Hurst multi-index
`H : Fin N → ℝ` (`0 < H l ≤ 1`), constructed via `gaussianProcessLaw`. -/
noncomputable def fbsLaw {N : ℕ} (H : Fin N → ℝ)
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) : Measure (FbsSpace N) :=
  gaussianProcessLaw 0 (fbsCov H) (isCovarianceKernel_fbsCov hH0 hH1)

/-- Definitional expansion of `fbsLaw`. -/
theorem fbsLaw_def {N : ℕ} (H : Fin N → ℝ) (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) :
    fbsLaw H hH0 hH1 = gaussianProcessLaw 0 (fbsCov H) (isCovarianceKernel_fbsCov hH0 hH1) :=
  rfl

/-- `fbsLaw H hH0 hH1` is a probability measure on `FbsSpace N`. -/
instance instIsProbabilityMeasureFbsLaw {N : ℕ} (H : Fin N → ℝ)
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) :
    IsProbabilityMeasure (fbsLaw H hH0 hH1) :=
  instIsProbabilityMeasureGaussianProcessLaw 0 (fbsCov H) (isCovarianceKernel_fbsCov hH0 hH1)

/-- Coordinate evaluation field `fbsField N x ω = ω x` on `FbsSpace N`. -/
def fbsField (N : ℕ) (x : Fin N → ℝ) (ω : FbsSpace N) : ℝ :=
  ω x

/-- Definitional expansion of `fbsField`. -/
theorem fbsField_def (N : ℕ) :
    fbsField N = fun (x : Fin N → ℝ) (ω : FbsSpace N) ↦ ω x :=
  rfl

/-- Pointwise evaluation formula for `fbsField`. -/
@[simp, grind =]
theorem fbsField_apply (N : ℕ) (x : Fin N → ℝ) (ω : FbsSpace N) :
    fbsField N x ω = ω x :=
  rfl

/-- Each coordinate evaluation `fbsField N x` is measurable on `FbsSpace N`. -/
@[fun_prop]
theorem measurable_fbsField (N : ℕ) (x : Fin N → ℝ) :
    Measurable (fbsField N x) :=
  measurable_pi_apply x

/-- `fbsField N` is a Gaussian random field under `fbsLaw H hH0 hH1`. -/
theorem isGaussianProcess_fbsField {N : ℕ} {H : Fin N → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) :
    IsGaussianProcess (fbsField N) (fbsLaw H hH0 hH1) := by
  rw [fbsField_def, fbsLaw_def]
  exact isGaussianProcess_eval_gaussianProcessLaw 0 (fbsCov H) (isCovarianceKernel_fbsCov hH0 hH1)

/-- Marginal Gaussian law of `fbsField N x` under `fbsLaw H hH0 hH1`. -/
theorem hasLaw_fbsField {N : ℕ} {H : Fin N → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) (x : Fin N → ℝ) :
    HasLaw (fbsField N x) (gaussianReal 0 (fbsCov H x x).toNNReal) (fbsLaw H hH0 hH1) := by
  rw [funext (fbsField_apply N x), fbsLaw_def]
  simpa only [Pi.zero_apply] using
    hasLaw_eval_gaussianProcessLaw (0 : (Fin N → ℝ) → ℝ) (fbsCov H)
      (isCovarianceKernel_fbsCov hH0 hH1) x

/-- Every coordinate `fbsField N x` belongs to `L²` under `fbsLaw H hH0 hH1`. -/
theorem memLp_two_fbsField {N : ℕ} {H : Fin N → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) (x : Fin N → ℝ) :
    MemLp (fbsField N x) 2 (fbsLaw H hH0 hH1) :=
  (hasLaw_fbsField hH0 hH1 x).hasGaussianLaw.memLp_two

/-- Every coordinate `fbsField N x` is integrable under `fbsLaw H hH0 hH1`. -/
theorem integrable_fbsField {N : ℕ} {H : Fin N → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) (x : Fin N → ℝ) :
    Integrable (fbsField N x) (fbsLaw H hH0 hH1) :=
  (hasLaw_fbsField hH0 hH1 x).hasGaussianLaw.integrable

/-- `fbsField N` is centered under `fbsLaw H hH0 hH1`: `∫ ω, fbsField N x ω ∂fbsLaw = 0`. -/
theorem integral_fbsField {N : ℕ} {H : Fin N → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) (x : Fin N → ℝ) :
    ∫ ω, fbsField N x ω ∂(fbsLaw H hH0 hH1) = 0 := by
  simpa only [fbsField_apply, fbsLaw_def, Pi.zero_apply] using
    integral_eval_gaussianProcessLaw (0 : (Fin N → ℝ) → ℝ) (fbsCov H)
      (isCovarianceKernel_fbsCov hH0 hH1) x

/-- Covariance of `fbsField N` under `fbsLaw H hH0 hH1` equals `fbsCov H x y`. -/
theorem covariance_fbsField {N : ℕ} {H : Fin N → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) (x y : Fin N → ℝ) :
    cov[fbsField N x, fbsField N y; fbsLaw H hH0 hH1] = fbsCov H x y := by
  simpa only [fbsField_def, fbsLaw_def] using
    covariance_eval_gaussianProcessLaw (0 : (Fin N → ℝ) → ℝ) (fbsCov H)
      (isCovarianceKernel_fbsCov hH0 hH1) x y

/-- Second cross-moment of `fbsField N` under `fbsLaw H hH0 hH1` equals `fbsCov H x y`. -/
theorem integral_mul_fbsField {N : ℕ} {H : Fin N → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) (x y : Fin N → ℝ) :
    ∫ ω, fbsField N x ω * fbsField N y ω ∂(fbsLaw H hH0 hH1) = fbsCov H x y := by
  have hcov := covariance_eq_sub (memLp_two_fbsField hH0 hH1 x) (memLp_two_fbsField hH0 hH1 y)
  simp only [Pi.mul_apply] at hcov
  rw [covariance_fbsField hH0 hH1 x y, integral_fbsField hH0 hH1 x, zero_mul, sub_zero] at hcov
  exact hcov.symm

/-- Unit second moment at `(1, …, 1)`: `∫ ω, (fbsField N (fun _ ↦ 1) ω) ^ 2 ∂fbsLaw = 1`. -/
theorem integral_sq_fbsField_ones {N : ℕ} {H : Fin N → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) :
    ∫ ω, (fbsField N (fun _ ↦ 1) ω) ^ 2 ∂(fbsLaw H hH0 hH1) = 1 := by
  simp_rw [sq, integral_mul_fbsField hH0 hH1, fbsCov_ones fun l ↦ (hH0 l).ne']

/-- Almost-sure vanishing along coordinate hyperplanes: if `x l = 0` for some `l : Fin N`, then
`fbsField N x =ᵐ[fbsLaw H hH0 hH1] 0`. -/
theorem fbsField_coord_zero_ae_eq_zero {N : ℕ} {H : Fin N → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) {x : Fin N → ℝ} {l : Fin N} (hxl : x l = 0) :
    fbsField N x =ᵐ[fbsLaw H hH0 hH1] 0 := by
  have hlaw := hasLaw_fbsField hH0 hH1 x
  rw [fbsCov_eq_zero_of_coord_zero (hH0 l).ne' hxl, Real.toNNReal_zero,
    gaussianReal_zero_var] at hlaw
  exact hlaw.ae_eq_of_dirac

private lemma identDistrib_pi_of_isGaussianProcess {S Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X Y : S → Ω → ℝ}
    (hX_meas : ∀ s, Measurable (X s)) (hY_meas : ∀ s, Measurable (Y s))
    (hX_gp : IsGaussianProcess X P) (hY_gp : IsGaussianProcess Y P)
    {m : S → ℝ} {K : S → S → ℝ}
    (hmX : ∀ s, ∫ ω, X s ω ∂P = m s) (hmY : ∀ s, ∫ ω, Y s ω ∂P = m s)
    (hcovX : ∀ s₁ s₂, cov[X s₁, X s₂; P] = K s₁ s₂)
    (hcovY : ∀ s₁ s₂, cov[Y s₁, Y s₂; P] = K s₁ s₂) :
    IdentDistrib (fun ω s ↦ X s ω) (fun ω s ↦ Y s ω) P P := by
  obtain ⟨hKX, hmapX⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess hX_meas hX_gp hmX hcovX
  obtain ⟨_, hmapY⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess hY_meas hY_gp hmY hcovY
  exact ⟨(measurable_pi_iff.mpr hX_meas).aemeasurable,
    (measurable_pi_iff.mpr hY_meas).aemeasurable, hmapX.trans hmapY.symm⟩

/-- **Componentwise $H$-self-similarity of `fbsField`**: for any positive multi-scaling vector
`c : Fin N → ℝ` (`∀ l, 0 < c l`) and finite tuple of evaluation points `xs : Fin n → Fin N → ℝ`,
`(fbsField N (fun l ↦ c l * xs k l))_k` has the same joint distribution under `fbsLaw H hH0 hH1`
as `((∏ l, (c l) ^ (H l)) * fbsField N (xs k))_k`. -/
theorem identDistrib_fbsField_scale {N : ℕ} {H : Fin N → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) {c : Fin N → ℝ} (hc : ∀ l, 0 < c l)
    {n : ℕ} (xs : Fin n → Fin N → ℝ) :
    IdentDistrib (fun ω k ↦ fbsField N (fun l ↦ c l * xs k l) ω)
      (fun ω k ↦ (∏ l, (c l) ^ (H l)) * fbsField N (xs k) ω)
      (fbsLaw H hH0 hH1) (fbsLaw H hH0 hH1) := by
  set α : ℝ := ∏ l, (c l) ^ (H l)
  refine identDistrib_pi_of_isGaussianProcess
    (fun k ↦ measurable_fbsField N _)
    (fun k ↦ (measurable_fbsField N (xs k)).const_mul α)
    ((isGaussianProcess_fbsField hH0 hH1).comp_right fun k l ↦ c l * xs k l)
    (((isGaussianProcess_fbsField hH0 hH1).comp_right xs).smul fun _ ↦ α)
    (m := 0) (K := fun j k ↦ α ^ 2 * fbsCov H (xs j) (xs k))
    (fun k ↦ integral_fbsField hH0 hH1 _)
    (fun k ↦ by rw [integral_const_mul, integral_fbsField hH0 hH1, mul_zero]; rfl)
    (fun j k ↦ by rw [covariance_fbsField hH0 hH1, fbsCov_scale H hc])
    (fun j k ↦ by
      rw [covariance_const_mul_left, covariance_const_mul_right, covariance_fbsField hH0 hH1]
      ring)

/-! ### Continuous rectangular increments and stationarity on `ℝ ^ N` -/

/-- Continuous $N$-dimensional rectangular increment of `fbsField N` over the box determined by
`a b : Fin N → ℝ`:
`∑ i : Fin N → Fin 2, (-1) ^ (∑ l, i l) * fbsField N (fun l ↦ if i l = 0 then b l else a l)`. -/
noncomputable def fbsRectInc {N : ℕ} (a b : Fin N → ℝ) (ω : FbsSpace N) : ℝ :=
  ∑ i : Fin N → Fin 2, (-1 : ℝ) ^ (∑ l, (i l : ℕ)) *
    fbsField N (fun l ↦ if (i l : ℕ) = 0 then b l else a l) ω

/-- Definitional expansion of `fbsRectInc`. -/
theorem fbsRectInc_def {N : ℕ} (a b : Fin N → ℝ) :
    fbsRectInc a b = fun ω : FbsSpace N ↦
      ∑ i : Fin N → Fin 2, (-1 : ℝ) ^ (∑ l, (i l : ℕ)) *
        fbsField N (fun l ↦ if (i l : ℕ) = 0 then b l else a l) ω :=
  rfl

/-- Pointwise evaluation formula for `fbsRectInc`. -/
@[simp, grind =]
theorem fbsRectInc_apply {N : ℕ} (a b : Fin N → ℝ) (ω : FbsSpace N) :
    fbsRectInc a b ω =
      ∑ i : Fin N → Fin 2, (-1 : ℝ) ^ (∑ l, (i l : ℕ)) *
        fbsField N (fun l ↦ if (i l : ℕ) = 0 then b l else a l) ω :=
  rfl

/-- Unit-hypercube backward increment representation matching the discrete difference operator
`∑ i ∈ {0, 1} ^ N, (-1) ^ (∑ l, i l) * X (x - i)`. -/
theorem fbsRectInc_sub_one_eq {N : ℕ} (x : Fin N → ℝ) (ω : FbsSpace N) :
    fbsRectInc (fun l ↦ x l - 1) x ω =
      ∑ i : Fin N → Fin 2, (-1 : ℝ) ^ (∑ l, (i l : ℕ)) *
        fbsField N (fun l ↦ x l - ((i l : ℕ) : ℝ)) ω := by
  rw [fbsRectInc_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  ext l
  match i l with
  | ⟨0, _⟩ => simp
  | ⟨1, _⟩ => simp

/-- Every rectangular increment `fbsRectInc a b` is measurable on `FbsSpace N`. -/
@[fun_prop]
theorem measurable_fbsRectInc {N : ℕ} (a b : Fin N → ℝ) :
    Measurable (fbsRectInc a b) := by
  rw [fbsRectInc_def]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_fbsField N _).const_mul _

/-- The family of rectangular increments `(a, b) ↦ fbsRectInc a b` is a Gaussian process under
`fbsLaw H hH0 hH1`. -/
theorem isGaussianProcess_fbsRectInc {N : ℕ} {H : Fin N → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) :
    IsGaussianProcess (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ fbsRectInc p.1 p.2)
      (fbsLaw H hH0 hH1) := by
  classical
  refine (isGaussianProcess_fbsField hH0 hH1).of_isGaussianProcess fun p ↦ ?_
  let v (i : Fin N → Fin 2) : Fin N → ℝ := fun l ↦ if (i l : ℕ) = 0 then p.2 l else p.1 l
  let I : Finset (Fin N → ℝ) := Finset.univ.image v
  let L : (I → ℝ) →L[ℝ] ℝ :=
    ∑ i : Fin N → Fin 2, ((-1 : ℝ) ^ (∑ l, (i l : ℕ))) •
      ContinuousLinearMap.proj (R := ℝ) (⟨v i, Finset.mem_image_of_mem v (Finset.mem_univ i)⟩ : I)
  refine ⟨I, L, fun ω ↦ ?_⟩
  simp [L, v, fbsRectInc_apply, Finset.restrict_def]

/-- Every rectangular increment `fbsRectInc a b` belongs to `L²` under `fbsLaw H hH0 hH1`. -/
theorem memLp_two_fbsRectInc {N : ℕ} {H : Fin N → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) (a b : Fin N → ℝ) :
    MemLp (fbsRectInc a b) 2 (fbsLaw H hH0 hH1) :=
  ((isGaussianProcess_fbsRectInc hH0 hH1).hasGaussianLaw_eval (a, b)).memLp_two

/-- Every rectangular increment `fbsRectInc a b` is integrable under `fbsLaw H hH0 hH1`. -/
theorem integrable_fbsRectInc {N : ℕ} {H : Fin N → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) (a b : Fin N → ℝ) :
    Integrable (fbsRectInc a b) (fbsLaw H hH0 hH1) :=
  ((isGaussianProcess_fbsRectInc hH0 hH1).hasGaussianLaw_eval (a, b)).integrable

/-- Rectangular increments of `fbsField N` have zero expectation under `fbsLaw H hH0 hH1`. -/
theorem integral_fbsRectInc {N : ℕ} {H : Fin N → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) (a b : Fin N → ℝ) :
    ∫ ω, fbsRectInc a b ω ∂(fbsLaw H hH0 hH1) = 0 := by
  simp_rw [fbsRectInc_apply]
  rw [integral_finsetSum Finset.univ fun i _ ↦ (integrable_fbsField hH0 hH1 _).const_mul _]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [integral_const_mul, integral_fbsField hH0 hH1, mul_zero]

/-- **Tensor factorization of rectangular increment covariances**: the covariance of
`fbsRectInc a₁ b₁` and `fbsRectInc a₂ b₂` under `fbsLaw H hH0 hH1` factors across coordinates
`l : Fin N` into the product of one-dimensional interval increment covariances. -/
theorem covariance_fbsRectInc {N : ℕ} {H : Fin N → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) (a₁ b₁ a₂ b₂ : Fin N → ℝ) :
    cov[fbsRectInc a₁ b₁, fbsRectInc a₂ b₂; fbsLaw H hH0 hH1] =
      ∏ l, (twoSidedFbmCov (H l) (b₁ l) (b₂ l) - twoSidedFbmCov (H l) (a₁ l) (b₂ l) -
        twoSidedFbmCov (H l) (b₁ l) (a₂ l) + twoSidedFbmCov (H l) (a₁ l) (a₂ l)) := by
  rw [fbsRectInc_def, fbsRectInc_def,
    covariance_fun_sum_fun_sum
      (fun i ↦ (memLp_two_fbsField hH0 hH1 _).const_mul _)
      (fun j ↦ (memLp_two_fbsField hH0 hH1 _).const_mul _)]
  let F (l : Fin N) (c₁ c₂ : Fin 2) : ℝ :=
    (-1 : ℝ) ^ (c₁ : ℕ) * (-1 : ℝ) ^ (c₂ : ℕ) *
      twoSidedFbmCov (H l) (if (c₁ : ℕ) = 0 then b₁ l else a₁ l)
        (if (c₂ : ℕ) = 0 then b₂ l else a₂ l)
  have hterm (i j : Fin N → Fin 2) :
      cov[fun ω ↦ (-1 : ℝ) ^ (∑ l, (i l : ℕ)) *
            fbsField N (fun l ↦ if (i l : ℕ) = 0 then b₁ l else a₁ l) ω,
          fun ω ↦ (-1 : ℝ) ^ (∑ l, (j l : ℕ)) *
            fbsField N (fun l ↦ if (j l : ℕ) = 0 then b₂ l else a₂ l) ω;
          fbsLaw H hH0 hH1] =
        ∏ l : Fin N, F l (i l) (j l) := by
    rw [covariance_const_mul_left, covariance_const_mul_right, covariance_fbsField hH0 hH1,
      fbsCov_apply, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← mul_assoc,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  have h1d (l : Fin N) :
      twoSidedFbmCov (H l) (b₁ l) (b₂ l) - twoSidedFbmCov (H l) (a₁ l) (b₂ l) -
          twoSidedFbmCov (H l) (b₁ l) (a₂ l) + twoSidedFbmCov (H l) (a₁ l) (a₂ l) =
        ∑ c₁ : Fin 2, ∑ c₂ : Fin 2, F l c₁ c₂ := by
    simp only [Fin.sum_univ_two, F, Fin.val_zero, Fin.val_one, ite_true, one_ne_zero, ite_false]
    ring
  simp_rw [h1d, Fintype.prod_sum]

/-- Translation invariance of rectangular increment covariances of `fbsField N` on `ℝ ^ N`. -/
theorem covariance_fbsRectInc_shift {N : ℕ} {H : Fin N → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) (a₁ b₁ a₂ b₂ s : Fin N → ℝ) :
    cov[fbsRectInc (a₁ + s) (b₁ + s), fbsRectInc (a₂ + s) (b₂ + s); fbsLaw H hH0 hH1] =
      cov[fbsRectInc a₁ b₁, fbsRectInc a₂ b₂; fbsLaw H hH0 hH1] := by
  simp only [covariance_fbsRectInc hH0 hH1, Pi.add_apply, twoSidedFbmCov_rect_add]

/-- **Stationary rectangular increments of `fbsField` on `ℝ ^ N`**: shifting any finite family of
rectangles `(as k, bs k)` by a common vector `s : Fin N → ℝ` preserves the joint distribution of
`fbsRectInc` under `fbsLaw H hH0 hH1`. -/
theorem identDistrib_fbsRectInc_shift {N : ℕ} {H : Fin N → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) (s : Fin N → ℝ)
    {n : ℕ} (as bs : Fin n → Fin N → ℝ) :
    IdentDistrib (fun ω k ↦ fbsRectInc (as k + s) (bs k + s) ω)
      (fun ω k ↦ fbsRectInc (as k) (bs k) ω)
      (fbsLaw H hH0 hH1) (fbsLaw H hH0 hH1) := by
  refine identDistrib_pi_of_isGaussianProcess
    (fun k ↦ measurable_fbsRectInc _ _)
    (fun k ↦ measurable_fbsRectInc _ _)
    ((isGaussianProcess_fbsRectInc hH0 hH1).comp_right fun k ↦ (as k + s, bs k + s))
    ((isGaussianProcess_fbsRectInc hH0 hH1).comp_right fun k ↦ (as k, bs k))
    (m := 0) (K := fun j k ↦ cov[fbsRectInc (as j) (bs j), fbsRectInc (as k) (bs k);
      fbsLaw H hH0 hH1])
    (fun k ↦ integral_fbsRectInc hH0 hH1 _ _)
    (fun k ↦ integral_fbsRectInc hH0 hH1 _ _)
    (fun j k ↦ covariance_fbsRectInc_shift hH0 hH1 (as j) (bs j) (as k) (bs k) s)
    (fun _ _ ↦ rfl)

/-- Unit-cell second moment of `fbsRectInc` on `[0, 1] ^ N` equals `1`. -/
theorem integral_sq_fbsRectInc_unit {N : ℕ} {H : Fin N → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) :
    ∫ ω, (fbsRectInc (0 : Fin N → ℝ) (fun _ ↦ 1) ω) ^ 2 ∂(fbsLaw H hH0 hH1) = 1 := by
  have hcov := covariance_eq_sub (memLp_two_fbsRectInc hH0 hH1 0 (fun _ ↦ 1))
    (memLp_two_fbsRectInc hH0 hH1 0 (fun _ ↦ 1))
  rw [integral_fbsRectInc hH0 hH1, zero_mul, sub_zero, covariance_fbsRectInc hH0 hH1] at hcov
  simp only [Pi.mul_apply, ← sq] at hcov
  rw [← hcov]
  refine Finset.prod_eq_one fun l _ ↦ ?_
  have hHl : H l ≠ 0 := (hH0 l).ne'
  rw [Pi.zero_apply, twoSidedFbmCov_self hHl, twoSidedFbmCov_zero_left hHl,
    twoSidedFbmCov_zero_right hHl, twoSidedFbmCov_zero_left hHl, abs_one, Real.one_rpow]
  ring

/-- Strictly positive unit-cell variance of `fbsRectInc` on `[0, 1] ^ N`. -/
theorem integral_sq_fbsRectInc_unit_pos {N : ℕ} {H : Fin N → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) :
    0 < ∫ ω, (fbsRectInc (0 : Fin N → ℝ) (fun _ ↦ 1) ω) ^ 2 ∂(fbsLaw H hH0 hH1) := by
  rw [integral_sq_fbsRectInc_unit hH0 hH1]
  exact zero_lt_one

/-! ### Exact two-dimensional diagonal increment second moment -/

/-- Exact second moment of the two-dimensional diagonal increment
`fbsField 2 ![2, 2] - fbsField 2 ![1, 1]` under `fbsLaw H hH0 hH1`:
`∫ ω, (fbsField 2 ![2, 2] ω - fbsField 2 ![1, 1] ω) ^ 2 ∂fbsLaw = 2 ^ (2 * (H 0 + H 1) - 1) + 1`. -/
theorem integral_sub_sq_fbsField_two {H : Fin 2 → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) :
    ∫ ω, (fbsField 2 ![2, 2] ω - fbsField 2 ![1, 1] ω) ^ 2 ∂(fbsLaw H hH0 hH1) =
      (2 : ℝ) ^ (2 * (H 0 + H 1) - 1) + 1 := by
  set P := fbsLaw H hH0 hH1
  have hm2 := memLp_two_fbsField hH0 hH1 (![2, 2] : Fin 2 → ℝ)
  have hm1 := memLp_two_fbsField hH0 hH1 (![1, 1] : Fin 2 → ℝ)
  have hi22 : Integrable (fun ω ↦ fbsField 2 ![2, 2] ω * fbsField 2 ![2, 2] ω) P :=
    hm2.integrable_mul hm2
  have hi21 : Integrable (fun ω ↦ 2 * (fbsField 2 ![2, 2] ω * fbsField 2 ![1, 1] ω)) P :=
    (hm2.integrable_mul hm1).const_mul 2
  have hi_sub : Integrable (fun ω ↦ fbsField 2 ![2, 2] ω * fbsField 2 ![2, 2] ω -
      2 * (fbsField 2 ![2, 2] ω * fbsField 2 ![1, 1] ω)) P := hi22.sub hi21
  have hi11 : Integrable (fun ω ↦ fbsField 2 ![1, 1] ω * fbsField 2 ![1, 1] ω) P :=
    hm1.integrable_mul hm1
  have hexp : (fun ω ↦ (fbsField 2 ![2, 2] ω - fbsField 2 ![1, 1] ω) ^ 2) =
      fun ω ↦ (fbsField 2 ![2, 2] ω * fbsField 2 ![2, 2] ω -
          2 * (fbsField 2 ![2, 2] ω * fbsField 2 ![1, 1] ω)) +
        fbsField 2 ![1, 1] ω * fbsField 2 ![1, 1] ω := by
    ext ω; ring
  rw [hexp, integral_add hi_sub hi11, integral_sub hi22 hi21,
    integral_const_mul, integral_mul_fbsField hH0 hH1, integral_mul_fbsField hH0 hH1,
    integral_mul_fbsField hH0 hH1]
  have hcov11 : fbsCov H ![1, 1] ![1, 1] = 1 := by
    rw [show (![1, 1] : Fin 2 → ℝ) = fun _ ↦ 1 by
      ext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl]
    exact fbsCov_ones fun l ↦ (hH0 l).ne'
  have hcov22 : fbsCov H ![2, 2] ![2, 2] = (2 : ℝ) ^ (2 * (H 0 + H 1)) := by
    simp only [fbsCov_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [twoSidedFbmCov_self (hH0 0).ne', twoSidedFbmCov_self (hH0 1).ne',
      abs_of_pos two_pos, ← Real.rpow_add two_pos, ← mul_add]
  have hcov21 : fbsCov H ![2, 2] ![1, 1] = (1 / 4 : ℝ) * (2 : ℝ) ^ (2 * (H 0 + H 1)) := by
    have h1d (h : ℝ) : twoSidedFbmCov h 2 1 = (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * h) := by
      rw [twoSidedFbmCov_apply, show |(1 : ℝ) - 2| = 1 by norm_num, abs_of_pos two_pos, abs_one,
        Real.one_rpow]
      ring
    simp only [fbsCov_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [h1d (H 0), h1d (H 1)]
    calc ((1 / 2 : ℝ) * (2 : ℝ) ^ (2 * H 0)) * ((1 / 2 : ℝ) * (2 : ℝ) ^ (2 * H 1))
        = (1 / 4 : ℝ) * ((2 : ℝ) ^ (2 * H 0) * (2 : ℝ) ^ (2 * H 1)) := by ring
      _ = (1 / 4 : ℝ) * (2 : ℝ) ^ (2 * (H 0 + H 1)) := by
          rw [← Real.rpow_add two_pos, ← mul_add]
  have hhalf : (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * (H 0 + H 1)) = (2 : ℝ) ^ (2 * (H 0 + H 1) - 1) := by
    rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_neg_one]
    ring
  rw [hcov11, hcov22, hcov21]
  linarith

/-- For every Hurst multi-index `0 < H l ≤ 1` (`l : Fin 2`), the diagonal increment
`fbsField 2 ![2, 2] - fbsField 2 ![1, 1]` has second moment strictly greater than `1`. -/
theorem one_lt_integral_sub_sq_fbsField_two {H : Fin 2 → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) :
    1 < ∫ ω, (fbsField 2 ![2, 2] ω - fbsField 2 ![1, 1] ω) ^ 2 ∂(fbsLaw H hH0 hH1) := by
  rw [integral_sub_sq_fbsField_two hH0 hH1]
  linarith [Real.rpow_pos_of_pos two_pos (2 * (H 0 + H 1) - 1)]

end FractionalBrownianSheet

end Papers.arxiv_2301_01639
