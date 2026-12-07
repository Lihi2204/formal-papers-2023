module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Yashvanth, Chandra R. Murthy, "Does an
   IRS Degrade Out-of-Band Performance?", arXiv:2302.12616 (v2),
   https://arxiv.org/abs/2302.12616, DOI: https://doi.org/10.1109/SPAWC53906.2023.10304535.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Integration
public import Papers.arxiv_2302_12616.SystemModel
public import TauCeti.Probability.Distributions.Chi.Moments
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.MixedMoments
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

/-!
# Moments and Modulus Laws of Rayleigh Fading Channels

This module collects the pushforward modulus laws, $L^p$ integrability properties, and closed-form
moments of the scalar and $N$-dimensional proper complex Gaussian Rayleigh fading channel laws
`complexGaussianLaw` ($\mathcal{CN}(0, \beta)$) and `complexGaussianVecLaw`
($\mathcal{CN}(\mathbf{0}, \beta \mathbf{I}_N)$) used in Appendices A and B of L. Yashvanth and
C. R. Murthy, *"Does an IRS Degrade Out-of-Band Performance?"* (`arXiv:2302.12616v2`).

## Main declarations

- `Papers.«arxiv-2302.12616».map_norm_sq_complexGaussianLaw`,
  `Papers.«arxiv-2302.12616».map_norm_sq_complexGaussianLaw_of_pos`,
  `Papers.«arxiv-2302.12616».map_norm_complexGaussianLaw`,
  `Papers.«arxiv-2302.12616».complexGaussianLaw_map_neg`
- `Papers.«arxiv-2302.12616».integral_id_complexGaussianLaw`,
  `Papers.«arxiv-2302.12616».integral_norm_complexGaussianLaw`,
  `Papers.«arxiv-2302.12616».integral_norm_sq_complexGaussianLaw`,
  `Papers.«arxiv-2302.12616».integral_norm_pow_four_complexGaussianLaw`
- `Papers.«arxiv-2302.12616».iIndepFun_eval_complexGaussianVecLaw`,
  `Papers.«arxiv-2302.12616».integral_norm_mul_norm_eval_complexGaussianVecLaw`
- `Papers.«arxiv-2302.12616».hasLaw_norm_sq_complexGaussianLaw_of_pos`,
  `Papers.«arxiv-2302.12616».integral_norm_of_hasLaw_complexGaussianLaw`,
  `Papers.«arxiv-2302.12616».integral_norm_sq_of_hasLaw_complexGaussianLaw`,
  `Papers.«arxiv-2302.12616».integral_norm_pow_four_of_hasLaw_complexGaussianLaw`

## Source correspondence

- `IRS_arxiv_june.tex` (`arXiv:2302.12616v2`):
  - Appendix A (`\label{sec:app-1}`), line 273: `integral_norm_sq_complexGaussianLaw`,
    `integral_norm_complexGaussianLaw`, `integral_norm_mul_norm_eval_complexGaussianVecLaw`.
  - Appendix B (`\label{sec:ccdf_proof}`), lines 304–317: `map_norm_sq_complexGaussianLaw_of_pos`,
    `hasLaw_norm_sq_complexGaussianLaw_of_pos`, `integral_norm_pow_four_complexGaussianLaw`.
-/

public section

open Filter Finset MeasureTheory Matrix ProbabilityTheory Real TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal NNReal Topology

namespace Papers.arxiv_2302_12616

section RayleighMoments

/-- Negation invariance of `complexGaussianLaw`: $Z \sim \mathcal{CN}(0, \beta) \implies
-Z \sim \mathcal{CN}(0, \beta)$. -/
@[simp]
theorem complexGaussianLaw_map_neg (β : ℝ) :
    (complexGaussianLaw β).map (fun z : ℂ ↦ -z) = complexGaussianLaw β := by
  have hneg : (fun z : ℂ ↦ -z) = fun z : ℂ ↦ (-1 : ℂ) * z := by
    funext z; ring
  rw [hneg]
  exact complexGaussianLaw_map_unit β (by simp)

/-- The squared modulus $|z|^2$ of a $\mathcal{CN}(0, \beta)$ random variable with $0 \le \beta$
has the law of a rate-$1$ exponential random variable scaled by $\beta$. -/
theorem map_norm_sq_complexGaussianLaw {β : ℝ} (hβ : 0 ≤ β) :
    (complexGaussianLaw β).map (fun z ↦ ‖z‖ ^ 2) =
      (expMeasure 1).map (fun x ↦ β * x) := by
  rw [complexGaussianLaw_def, Measure.map_map (by fun_prop) (by fun_prop)]
  have hC := posSemidef_complex_smul_one (ι := Fin 1) hβ
  simpa [Function.comp_def] using
    map_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin 1 → ℂ) hC 0

/-- For $0 < \beta$, the squared modulus $|z|^2$ of $z \sim \mathcal{CN}(0, \beta)$ has exponential
law $\mathrm{Exp}(1 / \beta)$ (`expMeasure β⁻¹`). -/
theorem map_norm_sq_complexGaussianLaw_of_pos {β : ℝ} (hβ : 0 < β) :
    (complexGaussianLaw β).map (fun z ↦ ‖z‖ ^ 2) = expMeasure β⁻¹ := by
  rw [map_norm_sq_complexGaussianLaw hβ.le, expMeasure_map_const_mul hβ, one_div]

/-- For $0 < \beta$, the modulus $|z|$ of $z \sim \mathcal{CN}(0, \beta)$ has a Rayleigh
distribution (`chiMeasure 2 (Real.sqrt (β / 2))`). -/
theorem map_norm_complexGaussianLaw {β : ℝ} (hβ : 0 < β) :
    (complexGaussianLaw β).map (fun z ↦ ‖z‖) =
      chiMeasure 2 (Real.sqrt (β / 2)) := by
  rw [complexGaussianLaw_def, Measure.map_map (by fun_prop) (by fun_prop)]
  have hC := posSemidef_complex_smul_one (ι := Fin 1) hβ.le
  have hpos : 0 < (((β : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0).re := by
    simpa using hβ
  simpa [Function.comp_def] using
    map_norm_sub_eval_properComplexGaussianMeasure (0 : Fin 1 → ℂ) hC 0 hpos

/-- The identity map on $\mathbb{C}$ belongs to $L^p(\mathcal{CN}(0, \beta))$ for every finite
$p \neq \infty$. -/
theorem memLp_id_complexGaussianLaw (β : ℝ) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp id p (complexGaussianLaw β) := by
  rw [complexGaussianLaw_def]
  exact (memLp_map_measure_iff aestronglyMeasurable_id (measurable_pi_apply 0).aemeasurable).2
    (memLp_apply_properComplexGaussianMeasure (0 : Fin 1 → ℂ) ((β : ℂ) • 1) 0 p hp)

/-- A $\mathcal{CN}(0, \beta)$ random variable is Bochner integrable. -/
theorem integrable_id_complexGaussianLaw (β : ℝ) :
    Integrable id (complexGaussianLaw β) :=
  memLp_one_iff_integrable.1 (memLp_id_complexGaussianLaw β 1 (by simp))

/-- The complex modulus $z \mapsto \|z\|$ belongs to $L^p(\mathcal{CN}(0, \beta))$ for every finite
$p \neq \infty$. -/
theorem memLp_norm_complexGaussianLaw (β : ℝ) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun z : ℂ ↦ ‖z‖) p (complexGaussianLaw β) :=
  (memLp_id_complexGaussianLaw β p hp).norm

/-- The modulus $z \mapsto \|z\|$ is integrable under $\mathcal{CN}(0, \beta)$. -/
theorem integrable_norm_complexGaussianLaw (β : ℝ) :
    Integrable (fun z : ℂ ↦ ‖z‖) (complexGaussianLaw β) :=
  (integrable_id_complexGaussianLaw β).norm

/-- The squared modulus $z \mapsto \|z\|^2$ is integrable under $\mathcal{CN}(0, \beta)$. -/
theorem integrable_norm_sq_complexGaussianLaw (β : ℝ) :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (complexGaussianLaw β) :=
  (memLp_norm_complexGaussianLaw β 2 (by simp)).integrable_sq

/-- The fourth power of the modulus $z \mapsto \|z\|^4$ is integrable under
$\mathcal{CN}(0, \beta)$. -/
theorem integrable_norm_pow_four_complexGaussianLaw (β : ℝ) :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ 4) (complexGaussianLaw β) := by
  have h := (memLp_norm_complexGaussianLaw β 4 (by simp)).integrable_norm_rpow
    (by simp) (by simp)
  simpa [Real.rpow_natCast] using h

/-- The squared modulus $z \mapsto \|z\|^2$ belongs to $L^2(\mathcal{CN}(0, \beta))$. -/
theorem memLp_norm_sq_complexGaussianLaw (β : ℝ) :
    MemLp (fun z : ℂ ↦ ‖z‖ ^ 2) 2 (complexGaussianLaw β) := by
  refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
  simpa [← pow_mul] using integrable_norm_pow_four_complexGaussianLaw β

/-- The square of the squared modulus $z \mapsto (\|z\|^2)^2$ is integrable under
$\mathcal{CN}(0, \beta)$. -/
theorem integrable_sq_norm_sq_complexGaussianLaw (β : ℝ) :
    Integrable (fun z : ℂ ↦ (‖z‖ ^ 2) ^ 2) (complexGaussianLaw β) := by
  simpa [← pow_mul] using integrable_norm_pow_four_complexGaussianLaw β

/-- A centered circularly symmetric complex Gaussian distribution $\mathcal{CN}(0, \beta)$ has mean
zero: $\mathbb{E}[z] = 0$. -/
@[simp, grind =]
theorem integral_id_complexGaussianLaw (β : ℝ) :
    ∫ z, z ∂complexGaussianLaw β = 0 := by
  rw [complexGaussianLaw_def,
    integral_map (measurable_pi_apply 0).aemeasurable (by fun_prop)]
  let L : (Fin 1 → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (0 : Fin 1)
  have hL : (fun w : Fin 1 → ℂ ↦ w 0) = fun w ↦ L w := rfl
  have hid : Integrable id (properComplexGaussianMeasure (0 : Fin 1 → ℂ) ((β : ℂ) • 1)) :=
    integrable_pi_iff.2 fun i ↦ memLp_one_iff_integrable.1
      (memLp_apply_properComplexGaussianMeasure (0 : Fin 1 → ℂ) ((β : ℂ) • 1) i 1 (by simp))
  rw [hL, L.integral_comp_id_comm hid]
  simp [L]

@[simp, grind =]
theorem integral_re_complexGaussianLaw (β : ℝ) :
    ∫ z, z.re ∂complexGaussianLaw β = 0 := by
  have h := integral_re (integrable_id_complexGaussianLaw β)
  simp only [id_eq, RCLike.re_eq_complex_re, integral_id_complexGaussianLaw,
    Complex.zero_re] at h
  exact h

@[simp, grind =]
theorem integral_im_complexGaussianLaw (β : ℝ) :
    ∫ z, z.im ∂complexGaussianLaw β = 0 := by
  have h := integral_im (integrable_id_complexGaussianLaw β)
  simp only [id_eq, RCLike.im_eq_complex_im, integral_id_complexGaussianLaw,
    Complex.zero_im] at h
  exact h

/-- **Second Moment of Rayleigh Fading**: for $0 \le \beta$,
$\mathbb{E}[|z|^2] = \beta$ under $z \sim \mathcal{CN}(0, \beta)$. -/
@[simp, grind =]
theorem integral_norm_sq_complexGaussianLaw {β : ℝ} (hβ : 0 ≤ β) :
    ∫ z, ‖z‖ ^ 2 ∂complexGaussianLaw β = β := by
  rw [complexGaussianLaw_def,
    integral_map (measurable_pi_apply 0).aemeasurable (by fun_prop)]
  have hC := posSemidef_complex_smul_one (ι := Fin 1) hβ
  simpa using integral_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin 1 → ℂ) hC 0

/-- **First Absolute Moment of Rayleigh Fading**: for $0 \le \beta$,
$\mathbb{E}[|z|] = \sqrt{\frac{\pi}{4}\beta}$ under $z \sim \mathcal{CN}(0, \beta)$. -/
@[simp, grind =]
theorem integral_norm_complexGaussianLaw {β : ℝ} (hβ : 0 ≤ β) :
    ∫ z, ‖z‖ ∂complexGaussianLaw β = Real.sqrt (Real.pi / 4 * β) := by
  rcases hβ.eq_or_lt' with rfl | hβ_pos
  · simp
  · have hmap := congrArg (fun μ : Measure ℝ ↦ ∫ x, x ∂μ) (map_norm_complexGaussianLaw hβ_pos)
    rw [integral_map (by fun_prop) (by fun_prop)] at hmap
    rw [hmap, integral_id_chiMeasure (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
    have hgamma32 : Real.Gamma ((2 + 1 : ℝ) / 2) = Real.sqrt Real.pi / 2 := by
      rw [show ((2 + 1 : ℝ) / 2) = 1 / 2 + 1 by ring,
        Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      ring
    have hgamma1 : Real.Gamma ((2 : ℝ) / 2) = 1 := by
      rw [show ((2 : ℝ) / 2) = 1 by norm_num, Real.Gamma_one]
    have hsqrt2 : Real.sqrt (β / 2) * Real.sqrt 2 = Real.sqrt β := by
      rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ (by norm_num)]
    have hpi4 : Real.sqrt (Real.pi / 4 * β) = Real.sqrt β * (Real.sqrt Real.pi / 2) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_div Real.pi_pos.le,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), mul_comm]
    rw [hgamma32, hgamma1, hsqrt2, hpi4, div_one]

/-- **Fourth Moment of Rayleigh Fading**: for $0 \le \beta$,
$\mathbb{E}[|z|^4] = 2\beta^2$ under $z \sim \mathcal{CN}(0, \beta)$. -/
@[simp, grind =]
theorem integral_norm_pow_four_complexGaussianLaw {β : ℝ} (hβ : 0 ≤ β) :
    ∫ z, ‖z‖ ^ 4 ∂complexGaussianLaw β = 2 * β ^ 2 := by
  have hmap := congrArg (fun μ : Measure ℝ ↦ ∫ x, x ^ 2 ∂μ)
    (map_norm_sq_complexGaussianLaw hβ)
  rw [integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)] at hmap
  have hpow : (fun z : ℂ ↦ (‖z‖ ^ 2) ^ 2) = fun z : ℂ ↦ ‖z‖ ^ 4 := by
    funext z; ring
  have hmul : (fun x : ℝ ↦ (β * x) ^ 2) = fun x : ℝ ↦ β ^ 2 * x ^ 2 := by
    funext x; ring
  rw [hpow, hmul, integral_const_mul, integral_sq_expMeasure one_pos] at hmap
  linarith

/-- **Second Moment of Squared Complex Gaussian Modulus**:
for $0 \le \beta$, $\mathbb{E}_{Z \sim \mathcal{CN}(0, \beta)}[(\|Z\|^2)^2] = 2\beta^2$. -/
@[simp]
theorem integral_sq_norm_sq_complexGaussianLaw {β : ℝ} (hβ : 0 ≤ β) :
    ∫ z, (‖z‖ ^ 2) ^ 2 ∂complexGaussianLaw β = 2 * β ^ 2 := by
  simpa [← pow_mul] using integral_norm_pow_four_complexGaussianLaw hβ

/-- Each coordinate evaluation $z \mapsto z_n$ belongs to $L^p(\mathcal{CN}(\mathbf{0},
\beta\mathbf{I}_N))$ for every finite $p \neq \infty$. -/
theorem memLp_eval_complexGaussianVecLaw (N : ℕ) (β : ℝ) (n : Fin N)
    (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun z : Fin N → ℂ ↦ z n) p (complexGaussianVecLaw N β) := by
  rw [complexGaussianVecLaw_def]
  exact memLp_apply_properComplexGaussianMeasure (0 : Fin N → ℂ) ((β : ℂ) • 1) n p hp

theorem integrable_eval_complexGaussianVecLaw (N : ℕ) (β : ℝ) (n : Fin N) :
    Integrable (fun z : Fin N → ℂ ↦ z n) (complexGaussianVecLaw N β) :=
  memLp_one_iff_integrable.1 (memLp_eval_complexGaussianVecLaw N β n 1 (by simp))

theorem integrable_norm_eval_complexGaussianVecLaw (N : ℕ) (β : ℝ) (n : Fin N) :
    Integrable (fun z : Fin N → ℂ ↦ ‖z n‖) (complexGaussianVecLaw N β) :=
  (integrable_eval_complexGaussianVecLaw N β n).norm

theorem integrable_norm_sq_eval_complexGaussianVecLaw (N : ℕ) (β : ℝ) (n : Fin N) :
    Integrable (fun z : Fin N → ℂ ↦ ‖z n‖ ^ 2) (complexGaussianVecLaw N β) := by
  rw [complexGaussianVecLaw_def]
  simpa using integrable_norm_sq_sub_eval_properComplexGaussianMeasure
    (0 : Fin N → ℂ) ((β : ℂ) • 1) n

theorem integrable_norm_mul_norm_eval_complexGaussianVecLaw
    (N : ℕ) (β : ℝ) (n m : Fin N) :
    Integrable (fun z : Fin N → ℂ ↦ ‖z n‖ * ‖z m‖) (complexGaussianVecLaw N β) :=
  (memLp_eval_complexGaussianVecLaw N β n 2 (by simp)).norm.integrable_mul
    (memLp_eval_complexGaussianVecLaw N β m 2 (by simp)).norm

/-- Under `complexGaussianVecLaw N β` with $0 \le \beta$, the $N$ coordinate projections
$z \mapsto z_n$ are mutually independent. -/
theorem iIndepFun_eval_complexGaussianVecLaw (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    iIndepFun (fun (n : Fin N) (z : Fin N → ℂ) ↦ z n) (complexGaussianVecLaw N β) := by
  rw [complexGaussianVecLaw_eq_pi N hβ]
  exact iIndepFun_pi fun _ ↦ aemeasurable_id

/-- Distinct coordinates $z_n$ and $z_m$ ($n \neq m$) are independent under
`complexGaussianVecLaw N β` for $0 \le \beta$. -/
theorem indepFun_eval_complexGaussianVecLaw (N : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    {n m : Fin N} (hnm : n ≠ m) :
    IndepFun (fun z : Fin N → ℂ ↦ z n) (fun z : Fin N → ℂ ↦ z m)
      (complexGaussianVecLaw N β) :=
  (iIndepFun_eval_complexGaussianVecLaw N hβ).indepFun hnm

@[simp]
theorem integral_eval_complexGaussianVecLaw (N : ℕ) (β : ℝ) (n : Fin N) :
    ∫ z, z n ∂complexGaussianVecLaw N β = 0 := by
  rw [complexGaussianVecLaw_def]
  let L : (Fin N → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj n
  have hL : (fun w : Fin N → ℂ ↦ w n) = fun w ↦ L w := rfl
  have hid : Integrable id (properComplexGaussianMeasure (0 : Fin N → ℂ) ((β : ℂ) • 1)) :=
    integrable_pi_iff.2 fun i ↦ memLp_one_iff_integrable.1
      (memLp_apply_properComplexGaussianMeasure (0 : Fin N → ℂ) ((β : ℂ) • 1) i 1 (by simp))
  rw [hL, L.integral_comp_id_comm hid]
  simp [L]

@[simp]
theorem integral_norm_eval_complexGaussianVecLaw (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (n : Fin N) :
    ∫ z, ‖z n‖ ∂complexGaussianVecLaw N β = Real.sqrt (Real.pi / 4 * β) := by
  have h := integral_norm_complexGaussianLaw hβ
  rw [← map_eval_complexGaussianVecLaw N hβ n,
    integral_map (measurable_pi_apply n).aemeasurable (by fun_prop)] at h
  exact h

@[simp]
theorem integral_norm_sq_eval_complexGaussianVecLaw (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (n : Fin N) :
    ∫ z, ‖z n‖ ^ 2 ∂complexGaussianVecLaw N β = β := by
  have h := integral_norm_sq_complexGaussianLaw hβ
  rw [← map_eval_complexGaussianVecLaw N hβ n,
    integral_map (measurable_pi_apply n).aemeasurable (by fun_prop)] at h
  exact h

@[simp]
theorem integral_norm_pow_four_eval_complexGaussianVecLaw
    (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (n : Fin N) :
    ∫ z, ‖z n‖ ^ 4 ∂complexGaussianVecLaw N β = 2 * β ^ 2 := by
  have h := integral_norm_pow_four_complexGaussianLaw hβ
  rw [← map_eval_complexGaussianVecLaw N hβ n,
    integral_map (measurable_pi_apply n).aemeasurable (by fun_prop)] at h
  exact h

/-- For distinct indices $n \neq m$ and $0 \le \beta$,
$\mathbb{E}[|z_n||z_m|] = \frac{\pi}{4}\beta$ under $z \sim \mathcal{CN}(\mathbf{0},
\beta\mathbf{I}_N)$. -/
@[simp]
theorem integral_norm_mul_norm_eval_complexGaussianVecLaw
    (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) {n m : Fin N} (hnm : n ≠ m) :
    ∫ z, ‖z n‖ * ‖z m‖ ∂complexGaussianVecLaw N β = Real.pi / 4 * β := by
  have hind : IndepFun (fun z : Fin N → ℂ ↦ ‖z n‖) (fun z : Fin N → ℂ ↦ ‖z m‖)
      (complexGaussianVecLaw N β) :=
    (indepFun_eval_complexGaussianVecLaw N hβ hnm).comp measurable_norm measurable_norm
  rw [hind.integral_fun_mul_eq_mul_integral
      (measurable_pi_apply n).norm.aestronglyMeasurable
      (measurable_pi_apply m).norm.aestronglyMeasurable,
    integral_norm_eval_complexGaussianVecLaw N hβ n,
    integral_norm_eval_complexGaussianVecLaw N hβ m,
    Real.mul_self_sqrt (by positivity)]

section HasLawMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}

theorem hasLaw_norm_sq_complexGaussianLaw {h : Ω → ℂ} {β : ℝ}
    (hh : HasLaw h (complexGaussianLaw β) P) (hβ : 0 ≤ β) :
    HasLaw (fun ω ↦ ‖h ω‖ ^ 2) ((expMeasure 1).map (fun x ↦ β * x)) P :=
  (HasLaw.mk (by fun_prop : Measurable fun z : ℂ ↦ ‖z‖ ^ 2).aemeasurable
    (map_norm_sq_complexGaussianLaw hβ)).fun_comp hh

theorem hasLaw_norm_sq_complexGaussianLaw_of_pos {h : Ω → ℂ} {β : ℝ}
    (hh : HasLaw h (complexGaussianLaw β) P) (hβ : 0 < β) :
    HasLaw (fun ω ↦ ‖h ω‖ ^ 2) (expMeasure β⁻¹) P :=
  (HasLaw.mk (by fun_prop : Measurable fun z : ℂ ↦ ‖z‖ ^ 2).aemeasurable
    (map_norm_sq_complexGaussianLaw_of_pos hβ)).fun_comp hh

theorem hasLaw_norm_complexGaussianLaw {h : Ω → ℂ} {β : ℝ}
    (hh : HasLaw h (complexGaussianLaw β) P) (hβ : 0 < β) :
    HasLaw (fun ω ↦ ‖h ω‖) (chiMeasure 2 (Real.sqrt (β / 2))) P :=
  (HasLaw.mk measurable_norm.aemeasurable (map_norm_complexGaussianLaw hβ)).fun_comp hh

theorem integrable_of_hasLaw_complexGaussianLaw {h : Ω → ℂ} {β : ℝ}
    (hh : HasLaw h (complexGaussianLaw β) P) : Integrable h P :=
  hh.integrable_comp (integrable_id_complexGaussianLaw β)

theorem integrable_norm_of_hasLaw_complexGaussianLaw {h : Ω → ℂ} {β : ℝ}
    (hh : HasLaw h (complexGaussianLaw β) P) : Integrable (fun ω ↦ ‖h ω‖) P :=
  (integrable_of_hasLaw_complexGaussianLaw hh).norm

theorem integrable_norm_sq_of_hasLaw_complexGaussianLaw {h : Ω → ℂ} {β : ℝ}
    (hh : HasLaw h (complexGaussianLaw β) P) : Integrable (fun ω ↦ ‖h ω‖ ^ 2) P :=
  hh.integrable_comp (integrable_norm_sq_complexGaussianLaw β)

theorem integrable_norm_pow_four_of_hasLaw_complexGaussianLaw {h : Ω → ℂ} {β : ℝ}
    (hh : HasLaw h (complexGaussianLaw β) P) : Integrable (fun ω ↦ ‖h ω‖ ^ 4) P :=
  hh.integrable_comp (integrable_norm_pow_four_complexGaussianLaw β)

theorem integral_eq_zero_of_hasLaw_complexGaussianLaw {h : Ω → ℂ} {β : ℝ}
    (hh : HasLaw h (complexGaussianLaw β) P) : ∫ ω, h ω ∂P = 0 := by
  rw [hh.integral_eq, integral_id_complexGaussianLaw]

theorem integral_norm_of_hasLaw_complexGaussianLaw {h : Ω → ℂ} {β : ℝ}
    (hh : HasLaw h (complexGaussianLaw β) P) (hβ : 0 ≤ β) :
    ∫ ω, ‖h ω‖ ∂P = Real.sqrt (Real.pi / 4 * β) := by
  have hval := integral_norm_complexGaussianLaw hβ
  rw [← hh.map_eq, integral_map hh.aemeasurable (by fun_prop)] at hval
  exact hval

theorem integral_norm_sq_of_hasLaw_complexGaussianLaw {h : Ω → ℂ} {β : ℝ}
    (hh : HasLaw h (complexGaussianLaw β) P) (hβ : 0 ≤ β) :
    ∫ ω, ‖h ω‖ ^ 2 ∂P = β := by
  have hval := integral_norm_sq_complexGaussianLaw hβ
  rw [← hh.map_eq, integral_map hh.aemeasurable (by fun_prop)] at hval
  exact hval

theorem integral_norm_pow_four_of_hasLaw_complexGaussianLaw {h : Ω → ℂ} {β : ℝ}
    (hh : HasLaw h (complexGaussianLaw β) P) (hβ : 0 ≤ β) :
    ∫ ω, ‖h ω‖ ^ 4 ∂P = 2 * β ^ 2 := by
  have hval := integral_norm_pow_four_complexGaussianLaw hβ
  rw [← hh.map_eq, integral_map hh.aemeasurable (by fun_prop)] at hval
  exact hval

theorem hasLaw_eval_complexGaussianVecLaw {f : Ω → Fin N → ℂ} {β : ℝ}
    (hf : HasLaw f (complexGaussianVecLaw N β) P) (hβ : 0 ≤ β) (n : Fin N) :
    HasLaw (fun ω ↦ f ω n) (complexGaussianLaw β) P :=
  (HasLaw.mk (measurable_pi_apply n).aemeasurable
    (map_eval_complexGaussianVecLaw N hβ n)).fun_comp hf

theorem iIndepFun_eval_of_hasLaw_complexGaussianVecLaw {f : Ω → Fin N → ℂ} {β : ℝ}
    (hf : HasLaw f (complexGaussianVecLaw N β) P) (hβ : 0 ≤ β) :
    iIndepFun (fun n ω ↦ f ω n) P := by
  let _ : IsProbabilityMeasure P := hf.isProbabilityMeasure
  rw [iIndepFun_iff_hasLaw_pi_pi (fun n ↦ hasLaw_eval_complexGaussianVecLaw hf hβ n),
    ← complexGaussianVecLaw_eq_pi N hβ]
  exact hf

theorem indepFun_eval_of_hasLaw_complexGaussianVecLaw {f : Ω → Fin N → ℂ} {β : ℝ}
    (hf : HasLaw f (complexGaussianVecLaw N β) P) (hβ : 0 ≤ β) {n m : Fin N} (hnm : n ≠ m) :
    IndepFun (fun ω ↦ f ω n) (fun ω ↦ f ω m) P :=
  (iIndepFun_eval_of_hasLaw_complexGaussianVecLaw hf hβ).indepFun hnm

end HasLawMoments

end RayleighMoments

end Papers.arxiv_2302_12616
