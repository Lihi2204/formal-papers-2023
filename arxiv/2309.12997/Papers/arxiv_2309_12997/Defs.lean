module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wuchen Li, Jiaxi Zhao, "Scaling Limits of
   the Wasserstein information matrix on Gaussian Mixture Models", arXiv:2309.12997 (v1),
   https://arxiv.org/abs/2309.12997. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.LocationMixture
public import Papers.arxiv_2309_12997.Simplex
public import TauCeti.Probability.Distributions.Laplace.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# 1D Gaussian and Laplace Mixture Models and Pullback Information Matrices

This module defines 1D Gaussian and Laplace mixture densities, cumulative distribution functions,
`θ`-tangent score vectors, and pullback Fisher-Rao and Wasserstein information matrices for
`arXiv:2309.12997v1`, together with spatial and parameter differentiation identities, entry
integrability, symmetry, and positive semidefiniteness.

## Main declarations

- `Papers.arxiv_2309_12997.gaussianCompPDF`, `Papers.arxiv_2309_12997.gaussianCompCDF`,
  `Papers.arxiv_2309_12997.gmmPDF`, `Papers.arxiv_2309_12997.gmmCDF`,
  `Papers.arxiv_2309_12997.gmmThetaTangentPDF`, `Papers.arxiv_2309_12997.gmmThetaTangentCDF`:
  1D Gaussian mixture densities, CDFs, and `θ`-tangent vectors.
- `Papers.arxiv_2309_12997.gmmFisherMatrix`, `Papers.arxiv_2309_12997.gmmWassersteinMatrix`,
  `Papers.arxiv_2309_12997.integrable_gmmFisherMatrix_entry`,
  `Papers.arxiv_2309_12997.integrable_gmmWassersteinMatrix_entry`,
  `Papers.arxiv_2309_12997.isSymm_gmmFisherMatrix`,
  `Papers.arxiv_2309_12997.posSemidef_gmmFisherMatrix`,
  `Papers.arxiv_2309_12997.isSymm_gmmWassersteinMatrix`,
  `Papers.arxiv_2309_12997.posSemidef_gmmWassersteinMatrix`: pullback Fisher-Rao and 1D
  Wasserstein information matrices on GMMs and their structural properties.
- `Papers.arxiv_2309_12997.laplaceCompPDF`, `Papers.arxiv_2309_12997.laplaceCompCDF`,
  `Papers.arxiv_2309_12997.laplaceMixturePDF`,
  `Papers.arxiv_2309_12997.laplaceThetaTangentCDF`,
  `Papers.arxiv_2309_12997.laplaceWassersteinMatrix`: 1D Laplace mixture counterparts.
- `Papers.arxiv_2309_12997.gmmTwoCompIntegral`,
  `Papers.arxiv_2309_12997.laplaceTwoCompIntegral`: adjacent two-component reciprocal density
  integrals (`equ:Delta-2-integral`, `L-limit`).
- `Papers.arxiv_2309_12997.extThetaMuBlock`,
  `Papers.arxiv_2309_12997.extWassersteinApproxMatrix`,
  `Papers.arxiv_2309_12997.extWassersteinRescaledLimitMatrix`: extended `(θ, μ)` multiscale and
  rescaled limit block matrices (`equ:ex-W-metric`).

## Source correspondence

- `Scaling.tex` (`arXiv:2309.12997v1`):
  - Pullback metric and information matrix (Definition 1, Section 2.1, L114–127): realized via
    `InformationTheory.pullbackFisherMatrix` and `InformationTheory.pullbackWassersteinMatrix`.
  - `\label{equ:GMM}` and `\label{para}` (L131–137, L193–195): `gmmPDF`, `gmmPDF_weightsOfTheta_eq`.
  - `\label{equ:FIM-GMM}` (Example 1, L149–168): `gmmThetaTangentPDF`, `hasDerivAt_gmmPDF_theta`,
    `gmmFisherMatrix`, `isSymm_gmmFisherMatrix`, `posSemidef_gmmFisherMatrix`.
  - `\label{equ:WIM-GMM}` (Example 2, L169–188): `gmmThetaTangentCDF`, `hasDerivAt_gmmCDF_theta`,
    `gmmWassersteinMatrix`, `isSymm_gmmWassersteinMatrix`, `posSemidef_gmmWassersteinMatrix`.
  - `\label{L-limit}` (Remark 3, L356–376): `laplaceMixturePDF`, `laplaceThetaTangentCDF`,
    `laplaceWassersteinMatrix`, `laplaceTwoCompIntegral`.
  - `\label{equ:Delta-2-integral}` (L315): `gmmTwoCompIntegral`.
  - `\label{equ:ex-W-metric}` (Theorem 5, L730–761): `extThetaMuBlock`,
    `extWassersteinApproxMatrix`, `extWassersteinRescaledLimitMatrix`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_12997

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped Matrix NNReal Topology

/-! ### 1. 1D Gaussian Mixture Models and Pullback Information Matrices -/

/-- One-dimensional Gaussian density `𝒩(μ, σ²)` evaluated at `x`. -/
def gaussianCompPDF (μ σ x : ℝ) : ℝ :=
  gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x

lemma gaussianCompPDF_def (μ σ : ℝ) :
    gaussianCompPDF μ σ = fun x ↦ gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x := by rfl

@[simp, grind =]
theorem gaussianCompPDF_apply (μ σ x : ℝ) :
    gaussianCompPDF μ σ x = gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x := by rfl

/-- One-dimensional Gaussian cumulative distribution function `𝒩(μ, σ²)` evaluated at `x`. -/
def gaussianCompCDF (μ σ x : ℝ) : ℝ :=
  cdf (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) x

lemma gaussianCompCDF_def (μ σ : ℝ) :
    gaussianCompCDF μ σ = fun x ↦ cdf (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) x := by rfl

@[simp, grind =]
theorem gaussianCompCDF_apply (μ σ x : ℝ) :
    gaussianCompCDF μ σ x = cdf (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) x := by rfl

/-- Finite 1D Gaussian mixture probability density `∑_k p_k ρ(x | μ_k, σ_k²)`. -/
def gmmPDF {m : ℕ} (p μ σ : Fin m → ℝ) (x : ℝ) : ℝ :=
  mixturePDF p (fun k y ↦ gaussianCompPDF (μ k) (σ k) y) x

lemma gmmPDF_def {m : ℕ} (p μ σ : Fin m → ℝ) :
    gmmPDF p μ σ = mixturePDF p (fun k y ↦ gaussianCompPDF (μ k) (σ k) y) := by rfl

@[simp, grind =]
theorem gmmPDF_apply {m : ℕ} (p μ σ : Fin m → ℝ) (x : ℝ) :
    gmmPDF p μ σ x = ∑ k : Fin m, p k * gaussianCompPDF (μ k) (σ k) x := by
  rw [gmmPDF, mixturePDF_apply]

/-- Finite 1D Gaussian mixture cumulative distribution function `∑_k p_k F(x | μ_k, σ_k²)`. -/
def gmmCDF {m : ℕ} (p μ σ : Fin m → ℝ) (x : ℝ) : ℝ :=
  mixtureCDF p (fun k y ↦ gaussianCompCDF (μ k) (σ k) y) x

lemma gmmCDF_def {m : ℕ} (p μ σ : Fin m → ℝ) :
    gmmCDF p μ σ = mixtureCDF p (fun k y ↦ gaussianCompCDF (μ k) (σ k) y) := by rfl

@[simp, grind =]
theorem gmmCDF_apply {m : ℕ} (p μ σ : Fin m → ℝ) (x : ℝ) :
    gmmCDF p μ σ x = ∑ k : Fin m, p k * gaussianCompCDF (μ k) (σ k) x := by
  rw [gmmCDF, mixtureCDF_apply]

/-- Pointwise spatial derivative `∂_x F_θ(x) = ρ_θ(x)` when all component scales are nonzero. -/
theorem hasDerivAt_gmmCDF_x {m : ℕ} (p μ σ : Fin m → ℝ) (hσ : ∀ k, σ k ≠ 0) (x : ℝ) :
    HasDerivAt (gmmCDF p μ σ) (gmmPDF p μ σ x) x := by
  rw [gmmCDF_def, gmmPDF_def]
  refine hasDerivAt_mixtureCDF_eq_mixturePDF p fun k ↦ ?_
  have hv : (⟨(σ k) ^ 2, sq_nonneg (σ k)⟩ : ℝ≥0) ≠ 0 :=
    NNReal.coe_ne_zero.mp (pow_ne_zero 2 (hσ k))
  exact TauCeti.Probability.hasDerivAt_cdf_gaussianReal (μ k) hv x

/-- Tangent density vector `∂_{θ_i} ρ_θ(x) = ρ_{i+1}(x) - ρ_i(x)`. -/
def gmmThetaTangentPDF {n : ℕ} (μ σ : Fin (n + 1) → ℝ) (i : Fin n) (x : ℝ) : ℝ :=
  gaussianCompPDF (μ i.succ) (σ i.succ) x - gaussianCompPDF (μ i.castSucc) (σ i.castSucc) x

lemma gmmThetaTangentPDF_def {n : ℕ} (μ σ : Fin (n + 1) → ℝ) (i : Fin n) :
    gmmThetaTangentPDF μ σ i =
      fun x ↦ gaussianCompPDF (μ i.succ) (σ i.succ) x -
        gaussianCompPDF (μ i.castSucc) (σ i.castSucc) x := by rfl

@[simp, grind =]
theorem gmmThetaTangentPDF_apply {n : ℕ} (μ σ : Fin (n + 1) → ℝ) (i : Fin n) (x : ℝ) :
    gmmThetaTangentPDF μ σ i x =
      gaussianCompPDF (μ i.succ) (σ i.succ) x - gaussianCompPDF (μ i.castSucc) (σ i.castSucc) x :=
  by rfl

/-- Tangent CDF perturbation `∂_{θ_i} F_θ(x) = F_{i+1}(x) - F_i(x)`. -/
def gmmThetaTangentCDF {n : ℕ} (μ σ : Fin (n + 1) → ℝ) (i : Fin n) (x : ℝ) : ℝ :=
  gaussianCompCDF (μ i.succ) (σ i.succ) x - gaussianCompCDF (μ i.castSucc) (σ i.castSucc) x

lemma gmmThetaTangentCDF_def {n : ℕ} (μ σ : Fin (n + 1) → ℝ) (i : Fin n) :
    gmmThetaTangentCDF μ σ i =
      fun x ↦ gaussianCompCDF (μ i.succ) (σ i.succ) x -
        gaussianCompCDF (μ i.castSucc) (σ i.castSucc) x := by rfl

@[simp, grind =]
theorem gmmThetaTangentCDF_apply {n : ℕ} (μ σ : Fin (n + 1) → ℝ) (i : Fin n) (x : ℝ) :
    gmmThetaTangentCDF μ σ i x =
      gaussianCompCDF (μ i.succ) (σ i.succ) x - gaussianCompCDF (μ i.castSucc) (σ i.castSucc) x :=
  by rfl

/-- Representation of `gmmPDF (weightsOfTheta θ) μ σ x` in `θ`-coordinates (`equ:GMM`, `para`). -/
theorem gmmPDF_weightsOfTheta_eq {n : ℕ} (θ : Fin n → ℝ) (μ σ : Fin (n + 1) → ℝ) (x : ℝ) :
    gmmPDF (weightsOfTheta θ) μ σ x =
      (∑ i : Fin n, θ i * gmmThetaTangentPDF μ σ i x) + gaussianCompPDF (μ 0) (σ 0) x := by
  rw [gmmPDF_apply]
  exact (sum_theta_mul_sub_add_zero θ fun k ↦ gaussianCompPDF (μ k) (σ k) x).symm

/-- Parameter derivative `∂_{θ_i} ρ_θ(x) = ρ_{i+1}(x) - ρ_i(x)`. -/
theorem hasDerivAt_gmmPDF_theta {n : ℕ} (θ : Fin n → ℝ) (μ σ : Fin (n + 1) → ℝ) (i : Fin n)
    (x : ℝ) :
    HasDerivAt (fun t ↦ gmmPDF (weightsOfTheta (Function.update θ i t)) μ σ x)
      (gmmThetaTangentPDF μ σ i x) (θ i) := by
  simp_rw [gmmPDF_apply]
  exact hasDerivAt_sum_weightsOfTheta_mul θ (fun k ↦ gaussianCompPDF (μ k) (σ k) x) i

/-- Parameter derivative `∂_{θ_i} F_θ(x) = F_{i+1}(x) - F_i(x)`. -/
theorem hasDerivAt_gmmCDF_theta {n : ℕ} (θ : Fin n → ℝ) (μ σ : Fin (n + 1) → ℝ) (i : Fin n)
    (x : ℝ) :
    HasDerivAt (fun t ↦ gmmCDF (weightsOfTheta (Function.update θ i t)) μ σ x)
      (gmmThetaTangentCDF μ σ i x) (θ i) := by
  simp_rw [gmmCDF_apply]
  exact hasDerivAt_sum_weightsOfTheta_mul θ (fun k ↦ gaussianCompCDF (μ k) (σ k) x) i

/-- Pullback Fisher information matrix `G_F` on a 1D GMM in `θ`-coordinates (`equ:FIM-GMM`). -/
def gmmFisherMatrix {n : ℕ} (p μ σ : Fin (n + 1) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  pullbackFisherMatrix (gmmThetaTangentPDF μ σ) (gmmPDF p μ σ)

lemma gmmFisherMatrix_def {n : ℕ} (p μ σ : Fin (n + 1) → ℝ) :
    gmmFisherMatrix p μ σ = pullbackFisherMatrix (gmmThetaTangentPDF μ σ) (gmmPDF p μ σ) := by rfl

@[simp, grind =]
theorem gmmFisherMatrix_apply {n : ℕ} (p μ σ : Fin (n + 1) → ℝ) (i j : Fin n) :
    gmmFisherMatrix p μ σ i j =
      ∫ x : ℝ, gmmThetaTangentPDF μ σ i x * gmmThetaTangentPDF μ σ j x / gmmPDF p μ σ x := by
  rw [gmmFisherMatrix, pullbackFisherMatrix_apply]

/-- Pullback 1D Wasserstein information matrix `G_W` on a 1D GMM in `θ`-coordinates
(`equ:WIM-GMM`). -/
def gmmWassersteinMatrix {n : ℕ} (p μ σ : Fin (n + 1) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  pullbackWassersteinMatrix (gmmThetaTangentCDF μ σ) (gmmPDF p μ σ)

lemma gmmWassersteinMatrix_def {n : ℕ} (p μ σ : Fin (n + 1) → ℝ) :
    gmmWassersteinMatrix p μ σ =
      pullbackWassersteinMatrix (gmmThetaTangentCDF μ σ) (gmmPDF p μ σ) := by rfl

@[simp, grind =]
theorem gmmWassersteinMatrix_apply {n : ℕ} (p μ σ : Fin (n + 1) → ℝ) (i j : Fin n) :
    gmmWassersteinMatrix p μ σ i j =
      ∫ x : ℝ, gmmThetaTangentCDF μ σ i x * gmmThetaTangentCDF μ σ j x / gmmPDF p μ σ x := by
  rw [gmmWassersteinMatrix, pullbackWassersteinMatrix_apply]

/-- Nonnegativity of `gmmPDF p μ σ x` for nonnegative weights. -/
theorem gmmPDF_nonneg {m : ℕ} {p : Fin m → ℝ} (μ σ : Fin m → ℝ) (hp : ∀ k, 0 ≤ p k) (x : ℝ) :
    0 ≤ gmmPDF p μ σ x := by
  rw [gmmPDF_def]
  exact mixturePDF_nonneg hp fun k ↦ gaussianPDFReal_nonneg _ _ _

/-- Single-component lower bound `p k * gaussianCompPDF (μ k) (σ k) x ≤ gmmPDF p μ σ x`. -/
theorem mul_gaussianCompPDF_le_gmmPDF {m : ℕ} {p : Fin m → ℝ} (μ σ : Fin m → ℝ)
    (hp : ∀ j, 0 ≤ p j) (k : Fin m) (x : ℝ) :
    p k * gaussianCompPDF (μ k) (σ k) x ≤ gmmPDF p μ σ x := by
  rw [gmmPDF_apply]
  simp only [gaussianCompPDF_apply]
  exact Finset.single_le_sum
    (f := fun j : Fin m ↦ p j * gaussianPDFReal (μ j) ⟨(σ j) ^ 2, sq_nonneg (σ j)⟩ x)
    (fun j _ ↦ mul_nonneg (hp j) (gaussianPDFReal_nonneg _ _ _)) (Finset.mem_univ k)

/-- Strict positivity of `gmmPDF p μ σ x` for positive weights and nonzero scales. -/
theorem gmmPDF_pos {m : ℕ} [NeZero m] {p μ σ : Fin m → ℝ} (hp : ∀ k, 0 < p k)
    (hσ : ∀ k, σ k ≠ 0) (x : ℝ) :
    0 < gmmPDF p μ σ x := by
  rw [gmmPDF_def]
  have hv : (⟨(σ 0) ^ 2, sq_nonneg (σ 0)⟩ : ℝ≥0) ≠ 0 :=
    NNReal.coe_ne_zero.mp (pow_ne_zero 2 (hσ 0))
  exact mixturePDF_pos (fun k ↦ (hp k).le) (fun _ ↦ gaussianPDFReal_nonneg _ _ _)
    ⟨0, hp 0, gaussianPDFReal_pos _ _ _ hv⟩

private lemma continuous_gaussianCompPDF (μ₀ σ₀ : ℝ) : Continuous (gaussianCompPDF μ₀ σ₀) := by
  by_cases hσ : σ₀ = 0
  · have hzero : gaussianCompPDF μ₀ σ₀ = fun _ ↦ 0 := by
      ext y
      simp only [gaussianCompPDF_apply, hσ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      change gaussianPDFReal μ₀ (0 : ℝ≥0) y = 0
      simp
    rw [hzero]
    exact continuous_const
  · rw [gaussianCompPDF_def]
    fun_prop

/-- Continuity of `gmmPDF p μ σ` for all parameter vectors. -/
theorem continuous_gmmPDF {m : ℕ} (p μ σ : Fin m → ℝ) : Continuous (gmmPDF p μ σ) := by
  have heq : gmmPDF p μ σ = fun x ↦ ∑ k : Fin m, p k * gaussianCompPDF (μ k) (σ k) x := by
    ext x; exact gmmPDF_apply p μ σ x
  rw [heq]
  exact continuous_finsetSum Finset.univ fun k _ ↦
    continuous_const.mul (continuous_gaussianCompPDF (μ k) (σ k))

/-- Integrability of each pairwise Fisher integrand `ρ_a ρ_b / ρ_θ` for positive weights. -/
theorem integrable_gaussianCompPDF_mul_div_gmmPDF {m : ℕ} {p μ σ : Fin m → ℝ}
    (hp : ∀ k, 0 < p k) (a b : Fin m) :
    Integrable (fun x : ℝ ↦ gaussianCompPDF (μ a) (σ a) x * gaussianCompPDF (μ b) (σ b) x /
      gmmPDF p μ σ x) := by
  refine ((integrable_gaussianPDFReal (μ a) ⟨(σ a) ^ 2, sq_nonneg _⟩).const_mul
    (p b)⁻¹).mono' ?_ (ae_of_all _ fun x ↦ ?_)
  · by_cases hσb : σ b = 0
    · have hzero : ∀ x, gaussianCompPDF (μ b) (σ b) x = 0 := fun x ↦ by
        simp only [gaussianCompPDF_apply, hσb, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow]
        change gaussianPDFReal (μ b) (0 : ℝ≥0) x = 0
        simp
      simp_rw [hzero, mul_zero, zero_div]
      exact continuous_const.aestronglyMeasurable
    · refine (((continuous_gaussianCompPDF (μ a) (σ a)).mul
          (continuous_gaussianCompPDF (μ b) (σ b))).div (continuous_gmmPDF p μ σ) fun x ↦ ?_
        ).aestronglyMeasurable
      have hvb : (⟨(σ b) ^ 2, sq_nonneg (σ b)⟩ : ℝ≥0) ≠ 0 :=
        NNReal.coe_ne_zero.mp (pow_ne_zero 2 hσb)
      have hpos : 0 < p b * gaussianCompPDF (μ b) (σ b) x :=
        mul_pos (hp b) (gaussianPDFReal_pos _ _ _ hvb)
      exact (hpos.trans_le (mul_gaussianCompPDF_le_gmmPDF μ σ (fun k ↦ (hp k).le) b x)).ne'
  · have hnn_a : 0 ≤ gaussianCompPDF (μ a) (σ a) x := gaussianPDFReal_nonneg _ _ _
    have hnn_b : 0 ≤ gaussianCompPDF (μ b) (σ b) x := gaussianPDFReal_nonneg _ _ _
    have hnn_den : 0 ≤ gmmPDF p μ σ x := gmmPDF_nonneg μ σ (fun k ↦ (hp k).le) x
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg hnn_a hnn_b) hnn_den)]
    rcases eq_or_lt_of_le hnn_b with hb0 | hb_pos
    · rw [← hb0, mul_zero, zero_div]
      exact mul_nonneg (inv_nonneg.mpr (hp b).le) hnn_a
    · have hle_den := mul_gaussianCompPDF_le_gmmPDF μ σ (fun k ↦ (hp k).le) b x
      have hden_pos : 0 < gmmPDF p μ σ x := (mul_pos (hp b) hb_pos).trans_le hle_den
      rw [div_le_iff₀ hden_pos]
      have h1 : gaussianCompPDF (μ b) (σ b) x ≤ (p b)⁻¹ * gmmPDF p μ σ x := by
        rw [inv_mul_eq_div, le_div_iff₀ (hp b)]; linarith
      calc gaussianCompPDF (μ a) (σ a) x * gaussianCompPDF (μ b) (σ b) x
          ≤ gaussianCompPDF (μ a) (σ a) x * ((p b)⁻¹ * gmmPDF p μ σ x) :=
            mul_le_mul_of_nonneg_left h1 hnn_a
        _ = (p b)⁻¹ * gaussianCompPDF (μ a) (σ a) x * gmmPDF p μ σ x := by ring

/-- Integrability of every entry of `gmmFisherMatrix p μ σ` for positive weights. -/
theorem integrable_gmmFisherMatrix_entry {n : ℕ} {p μ σ : Fin (n + 1) → ℝ}
    (hp : ∀ k, 0 < p k) (i j : Fin n) :
    Integrable (fun x : ℝ ↦
      gmmThetaTangentPDF μ σ i x * gmmThetaTangentPDF μ σ j x / gmmPDF p μ σ x) := by
  have heq :
      (fun x : ℝ ↦ gmmThetaTangentPDF μ σ i x * gmmThetaTangentPDF μ σ j x / gmmPDF p μ σ x) =
        fun x ↦
          gaussianCompPDF (μ i.succ) (σ i.succ) x *
              gaussianCompPDF (μ j.succ) (σ j.succ) x / gmmPDF p μ σ x -
            gaussianCompPDF (μ i.succ) (σ i.succ) x *
              gaussianCompPDF (μ j.castSucc) (σ j.castSucc) x / gmmPDF p μ σ x -
            gaussianCompPDF (μ i.castSucc) (σ i.castSucc) x *
              gaussianCompPDF (μ j.succ) (σ j.succ) x / gmmPDF p μ σ x +
            gaussianCompPDF (μ i.castSucc) (σ i.castSucc) x *
              gaussianCompPDF (μ j.castSucc) (σ j.castSucc) x / gmmPDF p μ σ x := by
    ext x; simp only [gmmThetaTangentPDF_apply]; ring
  rw [heq]
  exact (((integrable_gaussianCompPDF_mul_div_gmmPDF hp i.succ j.succ).sub
    (integrable_gaussianCompPDF_mul_div_gmmPDF hp i.succ j.castSucc)).sub
    (integrable_gaussianCompPDF_mul_div_gmmPDF hp i.castSucc j.succ)).add
    (integrable_gaussianCompPDF_mul_div_gmmPDF hp i.castSucc j.castSucc)

/-- Symmetry of `gmmFisherMatrix`. -/
theorem isSymm_gmmFisherMatrix {n : ℕ} (p μ σ : Fin (n + 1) → ℝ) :
    (gmmFisherMatrix p μ σ).IsSymm :=
  isSymm_pullbackFisherMatrix _ _

/-- Positive semidefiniteness of `gmmFisherMatrix` for positive weights. -/
theorem posSemidef_gmmFisherMatrix {n : ℕ} {p μ σ : Fin (n + 1) → ℝ} (hp : ∀ k, 0 < p k) :
    (gmmFisherMatrix p μ σ).PosSemidef :=
  posSemidef_pullbackFisherMatrix
    (fun x ↦ gmmPDF_nonneg μ σ (fun k ↦ (hp k).le) x)
    (integrable_gmmFisherMatrix_entry hp)

private lemma continuous_gaussianCompCDF (μ₀ : ℝ) {σ₀ : ℝ} (hσ : 0 < σ₀) :
    Continuous (gaussianCompCDF μ₀ σ₀) :=
  continuous_iff_continuousAt.mpr fun x ↦ by
    have hv : (⟨σ₀ ^ 2, sq_nonneg σ₀⟩ : ℝ≥0) ≠ 0 :=
      NNReal.coe_ne_zero.mp (pow_ne_zero 2 hσ.ne')
    exact (TauCeti.Probability.hasDerivAt_cdf_gaussianReal μ₀ hv x).continuousAt

private lemma integrable_cdf_diff_sq_div_gmmPDF {m : ℕ} [NeZero m] (p μ σ : Fin m → ℝ)
    (hp : ∀ k, 0 < p k) (hσ : ∀ k, 0 < σ k) (a b : Fin m) :
    Integrable (fun x : ℝ ↦
      (gaussianCompCDF (μ a) (σ a) x - gaussianCompCDF (μ b) (σ b) x) ^ 2 / gmmPDF p μ σ x) := by
  let L : ℝ := min (μ a) (μ b)
  let R : ℝ := max (μ a) (μ b)
  have hLR : L ≤ R := (min_le_left _ _).trans (le_max_left _ _)
  let M : ℝ := gaussianTailDensityConst
  have hcont : Continuous (fun x : ℝ ↦
      (gaussianCompCDF (μ a) (σ a) x - gaussianCompCDF (μ b) (σ b) x) ^ 2 / gmmPDF p μ σ x) :=
    (((continuous_gaussianCompCDF (μ a) (hσ a)).sub
      (continuous_gaussianCompCDF (μ b) (hσ b))).pow 2).div (continuous_gmmPDF p μ σ) fun x ↦
      (gmmPDF_pos hp (fun k ↦ (hσ k).ne') x).ne'
  let dom : ℝ → ℝ := fun x ↦
    2 * (σ a * M) ^ 2 / p a * gaussianCompPDF (μ a) (σ a) x +
      2 * (σ b * M) ^ 2 / p b * gaussianCompPDF (μ b) (σ b) x
  have hdom_int : Integrable dom :=
    ((integrable_gaussianPDFReal (μ a) ⟨(σ a) ^ 2, sq_nonneg _⟩).const_mul _).add
      ((integrable_gaussianPDFReal (μ b) ⟨(σ b) ^ 2, sq_nonneg _⟩).const_mul _)
  have hbound_quad : ∀ x : ℝ,
      |gaussianCompCDF (μ a) (σ a) x - gaussianCompCDF (μ b) (σ b) x| ≤
        σ a * M * gaussianCompPDF (μ a) (σ a) x + σ b * M * gaussianCompPDF (μ b) (σ b) x →
      (gaussianCompCDF (μ a) (σ a) x - gaussianCompCDF (μ b) (σ b) x) ^ 2 / gmmPDF p μ σ x ≤
        dom x := by
    intro x hsum
    have hden_pos : 0 < gmmPDF p μ σ x := gmmPDF_pos hp (fun k ↦ (hσ k).ne') x
    have hden_a := mul_gaussianCompPDF_le_gmmPDF μ σ (fun k ↦ (hp k).le) a x
    have hden_b := mul_gaussianCompPDF_le_gmmPDF μ σ (fun k ↦ (hp k).le) b x
    set u : ℝ := σ a * M * gaussianCompPDF (μ a) (σ a) x
    set v : ℝ := σ b * M * gaussianCompPDF (μ b) (σ b) x
    have hsq :
        (gaussianCompCDF (μ a) (σ a) x - gaussianCompCDF (μ b) (σ b) x) ^ 2 ≤
          2 * u ^ 2 + 2 * v ^ 2 := by
      have h1 : |gaussianCompCDF (μ a) (σ a) x - gaussianCompCDF (μ b) (σ b) x| ^ 2 ≤
          (u + v) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hsum 2
      rw [sq_abs] at h1
      nlinarith [sq_nonneg (u - v)]
    have hterm_a : 2 * u ^ 2 / gmmPDF p μ σ x ≤
        2 * (σ a * M) ^ 2 / p a * gaussianCompPDF (μ a) (σ a) x := by
      rw [div_le_iff₀ hden_pos]
      have hpa : 0 < p a := hp a
      calc 2 * u ^ 2 = (2 * (σ a * M) ^ 2 * gaussianCompPDF (μ a) (σ a) x / p a) *
            (p a * gaussianCompPDF (μ a) (σ a) x) := by
            simp only [u]; field_simp
        _ ≤ (2 * (σ a * M) ^ 2 * gaussianCompPDF (μ a) (σ a) x / p a) * gmmPDF p μ σ x :=
            mul_le_mul_of_nonneg_left hden_a
              (div_nonneg (mul_nonneg (by positivity) (gaussianPDFReal_nonneg _ _ _)) hpa.le)
        _ = 2 * (σ a * M) ^ 2 / p a * gaussianCompPDF (μ a) (σ a) x * gmmPDF p μ σ x := by ring
    have hterm_b : 2 * v ^ 2 / gmmPDF p μ σ x ≤
        2 * (σ b * M) ^ 2 / p b * gaussianCompPDF (μ b) (σ b) x := by
      rw [div_le_iff₀ hden_pos]
      have hpb : 0 < p b := hp b
      calc 2 * v ^ 2 = (2 * (σ b * M) ^ 2 * gaussianCompPDF (μ b) (σ b) x / p b) *
            (p b * gaussianCompPDF (μ b) (σ b) x) := by
            simp only [v]; field_simp
        _ ≤ (2 * (σ b * M) ^ 2 * gaussianCompPDF (μ b) (σ b) x / p b) * gmmPDF p μ σ x :=
            mul_le_mul_of_nonneg_left hden_b
              (div_nonneg (mul_nonneg (by positivity) (gaussianPDFReal_nonneg _ _ _)) hpb.le)
        _ = 2 * (σ b * M) ^ 2 / p b * gaussianCompPDF (μ b) (σ b) x * gmmPDF p μ σ x := by ring
    calc (gaussianCompCDF (μ a) (σ a) x - gaussianCompCDF (μ b) (σ b) x) ^ 2 / gmmPDF p μ σ x
        ≤ (2 * u ^ 2 + 2 * v ^ 2) / gmmPDF p μ σ x :=
          div_le_div_of_nonneg_right hsq hden_pos.le
      _ = 2 * u ^ 2 / gmmPDF p μ σ x + 2 * v ^ 2 / gmmPDF p μ σ x := add_div _ _ _
      _ ≤ dom x := add_le_add hterm_a hterm_b
  have hIic : IntegrableOn (fun x : ℝ ↦
      (gaussianCompCDF (μ a) (σ a) x - gaussianCompCDF (μ b) (σ b) x) ^ 2 / gmmPDF p μ σ x)
      (Set.Iic L) := by
    refine hdom_int.integrableOn.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x (hx : x ≤ L)
    have hnn : 0 ≤ (gaussianCompCDF (μ a) (σ a) x - gaussianCompCDF (μ b) (σ b) x) ^ 2 /
        gmmPDF p μ σ x :=
      div_nonneg (sq_nonneg _) (gmmPDF_pos hp (fun k ↦ (hσ k).ne') x).le
    rw [Real.norm_of_nonneg hnn]
    refine hbound_quad x ?_
    have hca0 : 0 ≤ gaussianCompCDF (μ a) (σ a) x := cdf_nonneg _ _
    have hcb0 : 0 ≤ gaussianCompCDF (μ b) (σ b) x := cdf_nonneg _ _
    have hca : gaussianCompCDF (μ a) (σ a) x ≤ σ a * M * gaussianCompPDF (μ a) (σ a) x :=
      cdf_gaussianReal_le_mul_pdf (hσ a) (hx.trans (min_le_left _ _))
    have hcb : gaussianCompCDF (μ b) (σ b) x ≤ σ b * M * gaussianCompPDF (μ b) (σ b) x :=
      cdf_gaussianReal_le_mul_pdf (hσ b) (hx.trans (min_le_right _ _))
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg hca0, abs_of_nonneg hcb0]; linarith)
  have hIoi : IntegrableOn (fun x : ℝ ↦
      (gaussianCompCDF (μ a) (σ a) x - gaussianCompCDF (μ b) (σ b) x) ^ 2 / gmmPDF p μ σ x)
      (Set.Ioi R) := by
    refine hdom_int.integrableOn.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : R < x)
    have hnn : 0 ≤ (gaussianCompCDF (μ a) (σ a) x - gaussianCompCDF (μ b) (σ b) x) ^ 2 /
        gmmPDF p μ σ x :=
      div_nonneg (sq_nonneg _) (gmmPDF_pos hp (fun k ↦ (hσ k).ne') x).le
    rw [Real.norm_of_nonneg hnn]
    refine hbound_quad x ?_
    have hca1 : gaussianCompCDF (μ a) (σ a) x ≤ 1 := cdf_le_one _ _
    have hcb1 : gaussianCompCDF (μ b) (σ b) x ≤ 1 := cdf_le_one _ _
    have hca : 1 - gaussianCompCDF (μ a) (σ a) x ≤ σ a * M * gaussianCompPDF (μ a) (σ a) x :=
      one_sub_cdf_gaussianReal_le_mul_pdf (hσ a) ((le_max_left _ _).trans hx.le)
    have hcb : 1 - gaussianCompCDF (μ b) (σ b) x ≤ σ b * M * gaussianCompPDF (μ b) (σ b) x :=
      one_sub_cdf_gaussianReal_le_mul_pdf (hσ b) ((le_max_right _ _).trans hx.le)
    have hrew : gaussianCompCDF (μ a) (σ a) x - gaussianCompCDF (μ b) (σ b) x =
        (1 - gaussianCompCDF (μ b) (σ b) x) - (1 - gaussianCompCDF (μ a) (σ a) x) := by ring
    rw [hrew]
    exact (abs_sub _ _).trans
      (by rw [abs_of_nonneg (sub_nonneg.mpr hcb1), abs_of_nonneg (sub_nonneg.mpr hca1)]; linarith)
  have hIoc : IntegrableOn (fun x : ℝ ↦
      (gaussianCompCDF (μ a) (σ a) x - gaussianCompCDF (μ b) (σ b) x) ^ 2 / gmmPDF p μ σ x)
      (Set.Ioc L R) :=
    hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hunion : (Set.Iic L ∪ Set.Ioc L R) ∪ Set.Ioi R = Set.univ := by
    rw [Set.Iic_union_Ioc_eq_Iic hLR, Set.Iic_union_Ioi]
  rw [← integrableOn_univ, ← hunion, integrableOn_union, integrableOn_union]
  exact ⟨⟨hIic, hIoc⟩, hIoi⟩

/-- Integrability of every entry of `gmmWassersteinMatrix p μ σ` for positive weights and positive
scales. -/
theorem integrable_gmmWassersteinMatrix_entry {n : ℕ} {p μ σ : Fin (n + 1) → ℝ}
    (hp : ∀ k, 0 < p k) (hσ : ∀ k, 0 < σ k) (i j : Fin n) :
    Integrable (fun x : ℝ ↦
      gmmThetaTangentCDF μ σ i x * gmmThetaTangentCDF μ σ j x / gmmPDF p μ σ x) := by
  have hi := integrable_cdf_diff_sq_div_gmmPDF p μ σ hp hσ i.succ i.castSucc
  have hj := integrable_cdf_diff_sq_div_gmmPDF p μ σ hp hσ j.succ j.castSucc
  have hcont : Continuous (fun x : ℝ ↦
      gmmThetaTangentCDF μ σ i x * gmmThetaTangentCDF μ σ j x / gmmPDF p μ σ x) :=
    ((((continuous_gaussianCompCDF (μ i.succ) (hσ i.succ)).sub
        (continuous_gaussianCompCDF (μ i.castSucc) (hσ i.castSucc))).mul
      ((continuous_gaussianCompCDF (μ j.succ) (hσ j.succ)).sub
        (continuous_gaussianCompCDF (μ j.castSucc) (hσ j.castSucc)))).div
      (continuous_gmmPDF p μ σ) fun x ↦ (gmmPDF_pos hp (fun k ↦ (hσ k).ne') x).ne')
  refine (hi.add hj).mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hden_pos : 0 < gmmPDF p μ σ x := gmmPDF_pos hp (fun k ↦ (hσ k).ne') x
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hden_pos, Pi.add_apply, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hden_pos.le
  set u := |gmmThetaTangentCDF μ σ i x|
  set v := |gmmThetaTangentCDF μ σ j x|
  have huv : u * v ≤ u ^ 2 + v ^ 2 := by nlinarith [sq_nonneg (u - v), sq_nonneg u, sq_nonneg v]
  simpa only [u, v, sq_abs, gmmThetaTangentCDF_apply] using huv

/-- Symmetry of `gmmWassersteinMatrix`. -/
theorem isSymm_gmmWassersteinMatrix {n : ℕ} (p μ σ : Fin (n + 1) → ℝ) :
    (gmmWassersteinMatrix p μ σ).IsSymm :=
  isSymm_pullbackWassersteinMatrix _ _

/-- Positive semidefiniteness of `gmmWassersteinMatrix` for positive weights and positive scales. -/
theorem posSemidef_gmmWassersteinMatrix {n : ℕ} {p μ σ : Fin (n + 1) → ℝ}
    (hp : ∀ k, 0 < p k) (hσ : ∀ k, 0 < σ k) :
    (gmmWassersteinMatrix p μ σ).PosSemidef :=
  posSemidef_pullbackWassersteinMatrix
    (fun x ↦ gmmPDF_nonneg μ σ (fun k ↦ (hp k).le) x)
    (integrable_gmmWassersteinMatrix_entry hp hσ)

/-! ### 2. 1D Laplace Mixture Models -/

/-- One-dimensional Laplace density with location `μ` and scale `σ` evaluated at `x`. -/
def laplaceCompPDF (μ σ x : ℝ) : ℝ :=
  TauCeti.Probability.laplacePDFReal μ σ x

lemma laplaceCompPDF_def (μ σ : ℝ) :
    laplaceCompPDF μ σ = TauCeti.Probability.laplacePDFReal μ σ := by rfl

@[simp, grind =]
theorem laplaceCompPDF_apply (μ σ x : ℝ) :
    laplaceCompPDF μ σ x = TauCeti.Probability.laplacePDFReal μ σ x := by rfl

/-- One-dimensional Laplace cumulative distribution function with location `μ` and scale `σ`. -/
def laplaceCompCDF (μ σ x : ℝ) : ℝ :=
  cdf (TauCeti.Probability.laplaceMeasure μ σ) x

lemma laplaceCompCDF_def (μ σ : ℝ) :
    laplaceCompCDF μ σ = fun x ↦ cdf (TauCeti.Probability.laplaceMeasure μ σ) x := by rfl

@[simp, grind =]
theorem laplaceCompCDF_apply (μ σ x : ℝ) :
    laplaceCompCDF μ σ x = cdf (TauCeti.Probability.laplaceMeasure μ σ) x := by rfl

/-- Finite 1D Laplace mixture probability density `∑_k p_k ρ_Lap(x | μ_k, σ_k)`. -/
def laplaceMixturePDF {m : ℕ} (p μ σ : Fin m → ℝ) (x : ℝ) : ℝ :=
  mixturePDF p (fun k y ↦ laplaceCompPDF (μ k) (σ k) y) x

lemma laplaceMixturePDF_def {m : ℕ} (p μ σ : Fin m → ℝ) :
    laplaceMixturePDF p μ σ = mixturePDF p (fun k y ↦ laplaceCompPDF (μ k) (σ k) y) := by rfl

@[simp, grind =]
theorem laplaceMixturePDF_apply {m : ℕ} (p μ σ : Fin m → ℝ) (x : ℝ) :
    laplaceMixturePDF p μ σ x = ∑ k : Fin m, p k * laplaceCompPDF (μ k) (σ k) x := by
  rw [laplaceMixturePDF, mixturePDF_apply]

/-- Tangent CDF perturbation `F_{i+1}(x) - F_i(x)` for a 1D Laplace mixture model. -/
def laplaceThetaTangentCDF {n : ℕ} (μ σ : Fin (n + 1) → ℝ) (i : Fin n) (x : ℝ) : ℝ :=
  laplaceCompCDF (μ i.succ) (σ i.succ) x - laplaceCompCDF (μ i.castSucc) (σ i.castSucc) x

lemma laplaceThetaTangentCDF_def {n : ℕ} (μ σ : Fin (n + 1) → ℝ) (i : Fin n) :
    laplaceThetaTangentCDF μ σ i =
      fun x ↦ laplaceCompCDF (μ i.succ) (σ i.succ) x -
        laplaceCompCDF (μ i.castSucc) (σ i.castSucc) x := by rfl

@[simp, grind =]
theorem laplaceThetaTangentCDF_apply {n : ℕ} (μ σ : Fin (n + 1) → ℝ) (i : Fin n) (x : ℝ) :
    laplaceThetaTangentCDF μ σ i x =
      laplaceCompCDF (μ i.succ) (σ i.succ) x - laplaceCompCDF (μ i.castSucc) (σ i.castSucc) x :=
  by rfl

/-- Pullback 1D Wasserstein information matrix `G_W` for a 1D Laplace mixture model (`L-limit`). -/
def laplaceWassersteinMatrix {n : ℕ} (p μ σ : Fin (n + 1) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  pullbackWassersteinMatrix (laplaceThetaTangentCDF μ σ) (laplaceMixturePDF p μ σ)

lemma laplaceWassersteinMatrix_def {n : ℕ} (p μ σ : Fin (n + 1) → ℝ) :
    laplaceWassersteinMatrix p μ σ =
      pullbackWassersteinMatrix (laplaceThetaTangentCDF μ σ) (laplaceMixturePDF p μ σ) := by rfl

@[simp, grind =]
theorem laplaceWassersteinMatrix_apply {n : ℕ} (p μ σ : Fin (n + 1) → ℝ) (i j : Fin n) :
    laplaceWassersteinMatrix p μ σ i j =
      ∫ x : ℝ, laplaceThetaTangentCDF μ σ i x * laplaceThetaTangentCDF μ σ j x /
        laplaceMixturePDF p μ σ x := by
  rw [laplaceWassersteinMatrix, pullbackWassersteinMatrix_apply]

/-! ### 3. Two-Component Reduction Integrals and Extended Block Matrices -/

/-- Adjacent two-component Gaussian reciprocal density integral
`I_i = ∫_{μ_i}^{μ_{i+1}} (p_i ρ_i(x) + p_{i+1} ρ_{i+1}(x))⁻¹ dx` (`equ:Delta-2-integral`). -/
def gmmTwoCompIntegral {n : ℕ} (p μ σ : Fin (n + 1) → ℝ) (i : Fin n) : ℝ :=
  ∫ x in μ i.castSucc..μ i.succ,
    (p i.castSucc * gaussianCompPDF (μ i.castSucc) (σ i.castSucc) x +
      p i.succ * gaussianCompPDF (μ i.succ) (σ i.succ) x)⁻¹

lemma gmmTwoCompIntegral_def {n : ℕ} (p μ σ : Fin (n + 1) → ℝ) (i : Fin n) :
    gmmTwoCompIntegral p μ σ i =
      ∫ x in μ i.castSucc..μ i.succ,
        (p i.castSucc * gaussianCompPDF (μ i.castSucc) (σ i.castSucc) x +
          p i.succ * gaussianCompPDF (μ i.succ) (σ i.succ) x)⁻¹ := by rfl

@[simp, grind =]
theorem gmmTwoCompIntegral_apply {n : ℕ} (p μ σ : Fin (n + 1) → ℝ) (i : Fin n) :
    gmmTwoCompIntegral p μ σ i =
      ∫ x in μ i.castSucc..μ i.succ,
        (p i.castSucc * gaussianCompPDF (μ i.castSucc) (σ i.castSucc) x +
          p i.succ * gaussianCompPDF (μ i.succ) (σ i.succ) x)⁻¹ := by rfl

/-- Adjacent two-component Laplace reciprocal density integral
`I_i^Lap = ∫_{μ_i}^{μ_{i+1}} (p_i ρ_i^Lap(x) + p_{i+1} ρ_{i+1}^Lap(x))⁻¹ dx` (`L-limit`). -/
def laplaceTwoCompIntegral {n : ℕ} (p μ σ : Fin (n + 1) → ℝ) (i : Fin n) : ℝ :=
  ∫ x in μ i.castSucc..μ i.succ,
    (p i.castSucc * laplaceCompPDF (μ i.castSucc) (σ i.castSucc) x +
      p i.succ * laplaceCompPDF (μ i.succ) (σ i.succ) x)⁻¹

lemma laplaceTwoCompIntegral_def {n : ℕ} (p μ σ : Fin (n + 1) → ℝ) (i : Fin n) :
    laplaceTwoCompIntegral p μ σ i =
      ∫ x in μ i.castSucc..μ i.succ,
        (p i.castSucc * laplaceCompPDF (μ i.castSucc) (σ i.castSucc) x +
          p i.succ * laplaceCompPDF (μ i.succ) (σ i.succ) x)⁻¹ := by rfl

@[simp, grind =]
theorem laplaceTwoCompIntegral_apply {n : ℕ} (p μ σ : Fin (n + 1) → ℝ) (i : Fin n) :
    laplaceTwoCompIntegral p μ σ i =
      ∫ x in μ i.castSucc..μ i.succ,
        (p i.castSucc * laplaceCompPDF (μ i.castSucc) (σ i.castSucc) x +
          p i.succ * laplaceCompPDF (μ i.succ) (σ i.succ) x)⁻¹ := by rfl

/-- Off-diagonal `(θ, μ)` limit block of the 1D extended GMM Wasserstein matrix (`equ:ex-W-metric`),
supported on `k = i.castSucc` and `k = i.succ` with value `(μ_{i+1} - μ_i) / 2`. -/
def extThetaMuBlock {n : ℕ} (μ : Fin (n + 1) → ℝ) : Matrix (Fin n) (Fin (n + 1)) ℝ :=
  Matrix.of fun i k ↦
    if k = i.castSucc ∨ k = i.succ then (μ i.succ - μ i.castSucc) / 2 else 0

lemma extThetaMuBlock_def {n : ℕ} (μ : Fin (n + 1) → ℝ) :
    extThetaMuBlock μ = Matrix.of fun i k ↦
      if k = i.castSucc ∨ k = i.succ then (μ i.succ - μ i.castSucc) / 2 else 0 := by rfl

@[simp, grind =]
theorem extThetaMuBlock_apply {n : ℕ} (μ : Fin (n + 1) → ℝ) (i : Fin n) (k : Fin (n + 1)) :
    extThetaMuBlock μ i k =
      if k = i.castSucc ∨ k = i.succ then (μ i.succ - μ i.castSucc) / 2 else 0 := by rfl

/-- Multiscale block matrix `G_{W̃}^{(ext)}(θ, μ; K)` with `(θ, θ)` block `K • G_{W̃}(θ)`,
`(θ, μ)` block `extThetaMuBlock μ`, `(μ, θ)` block `(extThetaMuBlock μ)ᵀ`, and `(μ, μ)` block
`diag(p)` (`equ:ex-W-metric`). -/
def extWassersteinApproxMatrix {n : ℕ} (p μ : Fin (n + 1) → ℝ) (K : ℝ) :
    Matrix (Fin n ⊕ Fin (n + 1)) (Fin n ⊕ Fin (n + 1)) ℝ :=
  Matrix.fromBlocks (K • wassersteinLimitMatrix p) (extThetaMuBlock μ)
    (extThetaMuBlock μ)ᵀ (Matrix.diagonal p)

lemma extWassersteinApproxMatrix_def {n : ℕ} (p μ : Fin (n + 1) → ℝ) (K : ℝ) :
    extWassersteinApproxMatrix p μ K =
      Matrix.fromBlocks (K • wassersteinLimitMatrix p) (extThetaMuBlock μ)
        (extThetaMuBlock μ)ᵀ (Matrix.diagonal p) := by rfl

/-- Nondegenerate block-diagonal scaling limit of the rescaled extended GMM Wasserstein matrix
under the basis `(K(σ)^{-1/2} ∂_{θ_i}, ∂_{μ_k})` (Section 3.3, L745–761). -/
def extWassersteinRescaledLimitMatrix {n : ℕ} (p : Fin (n + 1) → ℝ) :
    Matrix (Fin n ⊕ Fin (n + 1)) (Fin n ⊕ Fin (n + 1)) ℝ :=
  Matrix.fromBlocks (wassersteinLimitMatrix p) 0 0 (Matrix.diagonal p)

lemma extWassersteinRescaledLimitMatrix_def {n : ℕ} (p : Fin (n + 1) → ℝ) :
    extWassersteinRescaledLimitMatrix p =
      Matrix.fromBlocks (wassersteinLimitMatrix p) 0 0 (Matrix.diagonal p) := by rfl

end Papers.arxiv_2309_12997

end
