module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Alegría, Fabián Ramírez, Emilio
   Porcu, "Hybrid Parametric Classes of Isotropic Covariance Functions for Spatial Random
   Fields", arXiv:2301.05602, https://arxiv.org/abs/2301.05602. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05602.Basic

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Bochner.BochnerTheorem
import TauCeti.Analysis.Bochner.Fourier.Convention
import TauCeti.Analysis.Bochner.Fourier.Nonneg

/-!
# Posa's Difference-of-Gaussians Criterion and Hole-Effect Block

This module formalizes the difference-of-Gaussians covariance block and its Euclidean
positive-definiteness criterion from Section 3.3 of Alegría, Ramírez, and Porcu
(`arXiv:2301.05602`), corresponding to Lemma `\label{lema_posa}`, Equation
`(\ref{condition_posa})`, Equation `(\ref{neg_gaussian})`, and the global minimum calculation in
Proposition `\label{botellazo3}`:

1. **Profiles and radial kernels**: `posaProfile`, `posaKernel`, and the hole-effect Gaussian
   block `holeGaussianProfile` and `holeGaussianKernel` from Equation `(\ref{neg_gaussian})`.
2. **Exact Euclidean Fourier transform**: `integrable_posaKernel`, `fourier_posaKernel`, and
   `integrable_fourier_posaKernel`, together with the Fourier inversion sufficiency criterion
   `isPositiveDefiniteSub_of_fourier_nonneg`.
3. **Repaired sharp criterion and boundary errata**: `posaSpectralDensity_nonneg_iff`,
   `isPositiveDefiniteSub_posaKernel_iff`, `isCovarianceKernel_posaKernel_iff`, and the
   specializations `isPositiveDefiniteSub_holeGaussianKernel_iff` and
   `isCovarianceKernel_holeGaussianKernel_iff` with closed bounds `1 ≤ a / b ≤ (A / B) ^ (2 / d)`,
   paired with the explicit boundary counterexamples `not_lema_posa_left_boundary`
   (`A = 2, B = 1, a = 1, b = 1, d = 1`) and `not_lema_posa_right_boundary`
   (`A = 2, B = 1, a = 4, b = 1, d = 1`) refuting the strict inequalities of Lemma
   `\label{lema_posa}` and Equation `(\ref{condition_posa})`.
4. **Hole-effect negativity and global minimum**: `exists_posaProfile_neg`,
   `exists_holeGaussianProfile_neg`, `posaProfile_ge_minimum`, `posaProfile_eq_minimum`,
   `holeGaussianProfile_ge_minimum`, and `holeGaussianProfile_eq_minimum`.

## Main declarations

* `Papers.arxiv_2301_05602.posaProfile`, `Papers.arxiv_2301_05602.posaKernel`,
  `Papers.arxiv_2301_05602.holeGaussianProfile`, `Papers.arxiv_2301_05602.holeGaussianKernel`.
* `Papers.arxiv_2301_05602.fourier_posaKernel`,
  `Papers.arxiv_2301_05602.isPositiveDefiniteSub_of_fourier_nonneg`.
* `Papers.arxiv_2301_05602.isPositiveDefiniteSub_posaKernel_iff`,
  `Papers.arxiv_2301_05602.isCovarianceKernel_posaKernel_iff`,
  `Papers.arxiv_2301_05602.isPositiveDefiniteSub_holeGaussianKernel_iff`,
  `Papers.arxiv_2301_05602.isCovarianceKernel_holeGaussianKernel_iff`.
* `Papers.arxiv_2301_05602.not_lema_posa_left_boundary`,
  `Papers.arxiv_2301_05602.not_lema_posa_right_boundary`,
  `Papers.arxiv_2301_05602.not_lema_posa_iff`.
* `Papers.arxiv_2301_05602.holeGaussianProfile_ge_minimum`,
  `Papers.arxiv_2301_05602.holeGaussianProfile_eq_minimum`.

## Source correspondence

* `ARP2022-updated.tex`, Section 3.3, lines 442–469
  (Lemma `\label{lema_posa}`, Eq. `(\ref{condition_posa})`, Eq. `(\ref{neg_gaussian})`) and
  lines 489–490 (minimum of `\phi_1`).

## Formalization Notes

Lemma `\label{lema_posa}` and Equation `(\ref{condition_posa})` claim that
`h ↦ A * exp (-a * h^2) - B * exp (-b * h^2)` is positive definite on `ℝ^d` if and only if
`1 < a / b < (A / B) ^ (2 / d)`. For positive parameters `A, B, a, b > 0` and `d ≥ 1`, positive
definiteness holds if and only if the closed inequalities `1 ≤ a / b ≤ (A / B) ^ (2 / d)` hold.
Both boundary cases fail necessity of strict inequality, witnessed in dimension `d = 1` with
`A = 2, B = 1, b = 1` at `a = 1` (`not_lema_posa_left_boundary`) and `a = 4`
(`not_lema_posa_right_boundary`).
-/

public section

noncomputable section

open ComplexConjugate Filter MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder FourierTransform InnerProductSpace NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2301_05602

/-! ### 1. Difference-of-Gaussians Profiles and Hole-Effect Block -/

section ProfilesAndKernels

/-- Radial difference-of-Gaussians profile `r ↦ A * exp (-a * r^2) - B * exp (-b * r^2)`. -/
def posaProfile (A B a b r : ℝ) : ℝ :=
  A * Real.exp (-a * r ^ 2) - B * Real.exp (-b * r ^ 2)

/-- Unfolding lemma for `posaProfile`. -/
theorem posaProfile_def (A B a b r : ℝ) :
    posaProfile A B a b r = A * Real.exp (-a * r ^ 2) - B * Real.exp (-b * r ^ 2) := by
  rfl

/-- Evenness of `posaProfile`. -/
@[simp, grind =]
theorem posaProfile_neg (A B a b r : ℝ) : posaProfile A B a b (-r) = posaProfile A B a b r := by
  simp [posaProfile_def]

/-- Value of `posaProfile` at the origin. -/
@[simp, grind =]
theorem posaProfile_zero (A B a b : ℝ) : posaProfile A B a b 0 = A - B := by
  simp [posaProfile_def]

/-- Continuity of `posaProfile A B a b` on `ℝ`. -/
theorem continuous_posaProfile (A B a b : ℝ) : Continuous (posaProfile A B a b) := by
  simp_rw [funext (posaProfile_def A B a b)]
  fun_prop

/-- Isotropic difference-of-Gaussians kernel `h ↦ A * exp (-a * ‖h‖^2) - B * exp (-b * ‖h‖^2)`
on a real normed commutative group. -/
def posaKernel {E : Type*} [NormedAddCommGroup E] (A B a b : ℝ) (h : E) : ℝ :=
  posaProfile A B a b ‖h‖

/-- Unfolding lemma for `posaKernel`. -/
theorem posaKernel_def {E : Type*} [NormedAddCommGroup E] (A B a b : ℝ) (h : E) :
    posaKernel A B a b h = A * Real.exp (-a * ‖h‖ ^ 2) - B * Real.exp (-b * ‖h‖ ^ 2) := by
  rfl

/-- Identification of `posaKernel A B a b h` with `posaProfile A B a b ‖h‖`. -/
@[simp, grind =]
theorem posaKernel_eq_profile {E : Type*} [NormedAddCommGroup E] (A B a b : ℝ) (h : E) :
    posaKernel A B a b h = posaProfile A B a b ‖h‖ := by
  rfl

/-- Symmetry of `posaKernel`. -/
theorem posaKernel_neg {E : Type*} [NormedAddCommGroup E] (A B a b : ℝ) (h : E) :
    posaKernel A B a b (-h) = posaKernel A B a b h := by
  simp

/-- Value of `posaKernel` at the origin. -/
theorem posaKernel_zero {E : Type*} [NormedAddCommGroup E] (A B a b : ℝ) :
    posaKernel A B a b (0 : E) = A - B := by
  rw [posaKernel_eq_profile, norm_zero, posaProfile_zero]

/-- Continuity of `posaKernel A B a b` on any real normed commutative group. -/
theorem continuous_posaKernel {E : Type*} [NormedAddCommGroup E] (A B a b : ℝ) :
    Continuous (posaKernel A B a b : E → ℝ) :=
  (continuous_posaProfile A B a b).comp continuous_norm

/-- Hole-effect Gaussian profile `r ↦ τ * exp (-u * η * r^2) - exp (-u * r^2)`. -/
def holeGaussianProfile (τ η u r : ℝ) : ℝ :=
  posaProfile τ 1 (u * η) u r

/-- Unfolding lemma for `holeGaussianProfile`. -/
theorem holeGaussianProfile_def (τ η u r : ℝ) :
    holeGaussianProfile τ η u r = posaProfile τ 1 (u * η) u r := by
  rfl

/-- Explicit exponential formula for `holeGaussianProfile`. -/
theorem holeGaussianProfile_eq (τ η u r : ℝ) :
    holeGaussianProfile τ η u r = τ * Real.exp (-u * η * r ^ 2) - Real.exp (-u * r ^ 2) := by
  rw [holeGaussianProfile_def, posaProfile_def, one_mul]
  ring_nf

/-- Evenness of `holeGaussianProfile`. -/
@[simp, grind =]
theorem holeGaussianProfile_neg (τ η u r : ℝ) :
    holeGaussianProfile τ η u (-r) = holeGaussianProfile τ η u r := by
  simp [holeGaussianProfile_def]

/-- Value of `holeGaussianProfile` at the origin. -/
@[simp, grind =]
theorem holeGaussianProfile_zero (τ η u : ℝ) : holeGaussianProfile τ η u 0 = τ - 1 := by
  simp [holeGaussianProfile_def]

/-- Continuity of `holeGaussianProfile τ η u` on `ℝ`. -/
theorem continuous_holeGaussianProfile (τ η u : ℝ) : Continuous (holeGaussianProfile τ η u) :=
  continuous_posaProfile τ 1 (u * η) u

/-- Isotropic hole-effect Gaussian kernel `h ↦ τ * exp (-u * η * ‖h‖^2) - exp (-u * ‖h‖^2)`
on a real normed commutative group. -/
def holeGaussianKernel {E : Type*} [NormedAddCommGroup E] (τ η u : ℝ) (h : E) : ℝ :=
  posaKernel τ 1 (u * η) u h

/-- Unfolding lemma for `holeGaussianKernel`. -/
theorem holeGaussianKernel_def {E : Type*} [NormedAddCommGroup E] (τ η u : ℝ) (h : E) :
    holeGaussianKernel τ η u h = posaKernel τ 1 (u * η) u h := by
  rfl

/-- Identification of `holeGaussianKernel τ η u h` with `holeGaussianProfile τ η u ‖h‖`. -/
@[simp, grind =]
theorem holeGaussianKernel_eq_profile {E : Type*} [NormedAddCommGroup E] (τ η u : ℝ) (h : E) :
    holeGaussianKernel τ η u h = holeGaussianProfile τ η u ‖h‖ := by
  rfl

/-- Symmetry of `holeGaussianKernel`. -/
theorem holeGaussianKernel_neg {E : Type*} [NormedAddCommGroup E] (τ η u : ℝ) (h : E) :
    holeGaussianKernel τ η u (-h) = holeGaussianKernel τ η u h := by
  simp

/-- Value of `holeGaussianKernel` at the origin. -/
theorem holeGaussianKernel_zero {E : Type*} [NormedAddCommGroup E] (τ η u : ℝ) :
    holeGaussianKernel τ η u (0 : E) = τ - 1 := by
  rw [holeGaussianKernel_eq_profile, norm_zero, holeGaussianProfile_zero]

/-- Continuity of `holeGaussianKernel τ η u` on any real normed commutative group. -/
theorem continuous_holeGaussianKernel {E : Type*} [NormedAddCommGroup E] (τ η u : ℝ) :
    Continuous (holeGaussianKernel τ η u : E → ℝ) :=
  continuous_posaKernel τ 1 (u * η) u

end ProfilesAndKernels

/-! ### 2. Euclidean Fourier Transform and Inversion Sufficiency -/

section FourierAndInversion

/-- Euclidean Fourier spectral profile in dimension `d` for `posaKernel A B a b`. -/
def posaSpectralDensity (d : ℕ) (A B a b r : ℝ) : ℝ :=
  A * (Real.pi / a) ^ ((d : ℝ) / 2) * Real.exp (-Real.pi ^ 2 * r ^ 2 / a) -
    B * (Real.pi / b) ^ ((d : ℝ) / 2) * Real.exp (-Real.pi ^ 2 * r ^ 2 / b)

/-- Unfolding lemma for `posaSpectralDensity`. -/
theorem posaSpectralDensity_def (d : ℕ) (A B a b r : ℝ) :
    posaSpectralDensity d A B a b r =
      A * (Real.pi / a) ^ ((d : ℝ) / 2) * Real.exp (-Real.pi ^ 2 * r ^ 2 / a) -
        B * (Real.pi / b) ^ ((d : ℝ) / 2) * Real.exp (-Real.pi ^ 2 * r ^ 2 / b) := by
  rfl

private lemma integrable_cexp_neg_real_mul_sq_norm {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : V ↦ Complex.exp (-(c : ℂ) * (‖x‖ : ℂ) ^ 2)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := V) (b := (c : ℂ)) (by simpa using hc) 0 0
  simpa only [zero_mul, add_zero] using h

/-- Integrability of `x ↦ (posaKernel A B a b x : ℂ)` on any finite-dimensional real
inner-product space when `0 < a` and `0 < b`. -/
theorem integrable_posaKernel {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (A B : ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun h : V ↦ (posaKernel A B a b h : ℂ)) := by
  have ha_int : Integrable (fun h : V ↦ (A : ℂ) * Complex.exp (-(a : ℂ) * (‖h‖ : ℂ) ^ 2)) :=
    (integrable_cexp_neg_real_mul_sq_norm ha).const_mul (A : ℂ)
  have hb_int : Integrable (fun h : V ↦ (B : ℂ) * Complex.exp (-(b : ℂ) * (‖h‖ : ℂ) ^ 2)) :=
    (integrable_cexp_neg_real_mul_sq_norm hb).const_mul (B : ℂ)
  refine (ha_int.sub hb_int).congr (Eventually.of_forall fun h ↦ ?_)
  dsimp only [Pi.sub_apply]
  simp only [posaKernel_def, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_exp,
    Complex.ofReal_neg, Complex.ofReal_pow, neg_mul]

private lemma fourier_linear_sub_const_mul {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {f g : V → ℂ} (hf : Integrable f) (hg : Integrable g) (A B : ℂ) (ξ : V) :
    𝓕 (fun x ↦ A * f x - B * g x) ξ = A * 𝓕 f ξ - B * 𝓕 g ξ := by
  simp only [Real.fourier_eq]
  have hf' : Integrable (fun v ↦ A • (Real.fourierChar (-⟪v, ξ⟫) • f v)) :=
    ((Real.fourierIntegral_convergent_iff (V := V) (E := ℂ) ξ).mpr hf).smul A
  have hg' : Integrable (fun v ↦ B • (Real.fourierChar (-⟪v, ξ⟫) • g v)) :=
    ((Real.fourierIntegral_convergent_iff (V := V) (E := ℂ) ξ).mpr hg).smul B
  have heq : (fun v ↦ Real.fourierChar (-⟪v, ξ⟫) • (A * f v - B * g v)) =
      fun v ↦ A • (Real.fourierChar (-⟪v, ξ⟫) • f v) -
        B • (Real.fourierChar (-⟪v, ξ⟫) • g v) := by
    ext v
    simp only [Circle.smul_def, smul_eq_mul]
    ring
  rw [heq, integral_sub hf' hg', integral_smul, integral_smul, smul_eq_mul, smul_eq_mul]

/-- Exact Euclidean Fourier transform of `posaKernel A B a b` on `EuclideanSpace ℝ (Fin d)` when
`0 < a` and `0 < b`. -/
theorem fourier_posaKernel {d : ℕ} (A B : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin d) ↦ (posaKernel A B a b x : ℂ)) ξ =
      ((A * (Real.pi / a) ^ ((d : ℝ) / 2) * Real.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2 / a) -
        B * (Real.pi / b) ^ ((d : ℝ) / 2) * Real.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2 / b) : ℝ) : ℂ) := by
  have hfn : (fun x : EuclideanSpace ℝ (Fin d) ↦ (posaKernel A B a b x : ℂ)) =
      fun x ↦ (A : ℂ) * Complex.exp (-(a : ℂ) * (‖x‖ : ℂ) ^ 2) -
        (B : ℂ) * Complex.exp (-(b : ℂ) * (‖x‖ : ℂ) ^ 2) := by
    ext x
    simp only [posaKernel_def, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_exp,
      Complex.ofReal_neg, Complex.ofReal_pow, neg_mul]
  rw [hfn, fourier_linear_sub_const_mul (integrable_cexp_neg_real_mul_sq_norm ha)
    (integrable_cexp_neg_real_mul_sq_norm hb)]
  have hga := fourier_gaussian_innerProductSpace (V := EuclideanSpace ℝ (Fin d))
    (b := (a : ℂ)) (by simpa using ha) ξ
  have hgb := fourier_gaussian_innerProductSpace (V := EuclideanSpace ℝ (Fin d))
    (b := (b : ℂ)) (by simpa using hb) ξ
  have heq_a : (fun v : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (-(a : ℂ) * (‖v‖ : ℂ) ^ 2)) =
      fun v ↦ Complex.exp (-(a : ℂ) * ‖v‖ ^ 2) := rfl
  have heq_b : (fun v : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (-(b : ℂ) * (‖v‖ : ℂ) ^ 2)) =
      fun v ↦ Complex.exp (-(b : ℂ) * ‖v‖ ^ 2) := rfl
  rw [heq_a, heq_b, hga, hgb, finrank_euclideanSpace_fin]
  have hd_cast : ((d : ℂ) / 2) = (((d : ℝ) / 2 : ℝ) : ℂ) := by push_cast; rfl
  have hpow_a : ((Real.pi : ℂ) / (a : ℂ)) ^ ((d : ℂ) / 2) =
      (((Real.pi / a) ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
    rw [hd_cast, ← Complex.ofReal_div, ← Complex.ofReal_cpow (by positivity)]
  have hpow_b : ((Real.pi : ℂ) / (b : ℂ)) ^ ((d : ℂ) / 2) =
      (((Real.pi / b) ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
    rw [hd_cast, ← Complex.ofReal_div, ← Complex.ofReal_cpow (by positivity)]
  rw [hpow_a, hpow_b]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_div,
    Complex.ofReal_neg, Complex.ofReal_pow, neg_mul]
  ring

/-- Exact Euclidean Fourier transform written via `posaSpectralDensity`. -/
theorem fourier_posaKernel_eq_spectralDensity {d : ℕ} (A B : ℝ) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin d) ↦ (posaKernel A B a b x : ℂ)) ξ =
      (posaSpectralDensity d A B a b ‖ξ‖ : ℂ) := by
  rw [fourier_posaKernel A B ha hb ξ, posaSpectralDensity_def]

/-- Integrability of the Euclidean Fourier transform of `posaKernel A B a b` when `0 < a` and
`0 < b`. -/
theorem integrable_fourier_posaKernel {d : ℕ} (A B : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (𝓕 (fun x : EuclideanSpace ℝ (Fin d) ↦ (posaKernel A B a b x : ℂ))) := by
  have ha' : 0 < Real.pi ^ 2 / a := by positivity
  have hb' : 0 < Real.pi ^ 2 / b := by positivity
  have hint_a :=
    (integrable_cexp_neg_real_mul_sq_norm (V := EuclideanSpace ℝ (Fin d)) ha').const_mul
      ((A * (Real.pi / a) ^ ((d : ℝ) / 2) : ℝ) : ℂ)
  have hint_b :=
    (integrable_cexp_neg_real_mul_sq_norm (V := EuclideanSpace ℝ (Fin d)) hb').const_mul
      ((B * (Real.pi / b) ^ ((d : ℝ) / 2) : ℝ) : ℂ)
  refine (hint_a.sub hint_b).congr (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only [Pi.sub_apply]
  rw [fourier_posaKernel A B ha hb ξ]
  push_cast
  ring_nf

/-- Fourier inversion sufficiency for positive definiteness: any continuous integrable complex
function on a finite-dimensional real inner-product space whose Fourier transform is integrable,
real-valued, and everywhere nonnegative is positive definite (`TauCeti.IsPositiveDefiniteSub`). -/
theorem isPositiveDefiniteSub_of_fourier_nonneg {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {F : V → ℂ} (hcont : Continuous F) (hint : Integrable F) (hft_int : Integrable (𝓕 F))
    (hft_real : ∀ ξ, 𝓕 F ξ = ((𝓕 F ξ).re : ℂ)) (hft_nn : ∀ ξ, 0 ≤ (𝓕 F ξ).re) :
    TauCeti.IsPositiveDefiniteSub F := by
  let μ : Measure V := volume.withDensity (fun ξ ↦ ENNReal.ofReal (𝓕 F (-ξ)).re)
  have hinv_eq : ∀ ξ, 𝓕⁻ F ξ = 𝓕 F (-ξ) := fun ξ ↦ Real.fourierInv_eq_fourier_neg F ξ
  have hμ_fin : IsFiniteMeasure μ := by
    dsimp only [μ]
    exact isFiniteMeasure_withDensity_ofReal (hft_int.comp_neg.re).hasFiniteIntegral
  have hmeas : Measurable (fun ξ : V ↦ ENNReal.ofReal (𝓕 F (-ξ)).re) := by
    simpa only [← hinv_eq] using TauCeti.measurable_ofReal_re_fourierInv hint
  have hrep : ∀ v : V, F v = ∫ q, TauCeti.fourierAtom v q ∂μ := by
    intro v
    dsimp only [μ]
    rw [integral_withDensity_eq_integral_toReal_smul hmeas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    symm
    calc ∫ q, (ENNReal.ofReal (𝓕 F (-q)).re).toReal • TauCeti.fourierAtom v q
        = ∫ q, TauCeti.fourierAtom v q * 𝓕⁻ F q := by
          refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
          simp only [ENNReal.toReal_ofReal (hft_nn (-q)), Complex.real_smul]
          rw [hinv_eq q, ← hft_real (-q), mul_comm]
      _ = 𝓕 (𝓕⁻ F) v := (TauCeti.fourier_eq_integral_fourierAtom_mul (𝓕⁻ F) v).symm
      _ = F v := congrFun (hcont.fourier_fourierInv_eq hint hft_int) v
  exact (TauCeti.continuous_and_isPositiveDefiniteSub_of_integral_fourierAtom_eq μ hrep).2

end FourierAndInversion

/-! ### 3. Repaired Sharp Criterion and Boundary Counterexamples -/

section SharpCriterionAndErrata

/-- Sharp nonnegativity characterization for the Euclidean spectral density of `posaKernel` in
dimension `d ≥ 1` with `A, B, a, b > 0`: nonnegativity holds everywhere iff
`1 ≤ a / b ∧ a / b ≤ (A / B) ^ ((2 : ℝ) / d)`. -/
theorem posaSpectralDensity_nonneg_iff {d : ℕ} (hd : 1 ≤ d) {A B a b : ℝ}
    (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hb : 0 < b) :
    (∀ ξ : EuclideanSpace ℝ (Fin d),
        0 ≤ A * (Real.pi / a) ^ ((d : ℝ) / 2) * Real.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2 / a) -
          B * (Real.pi / b) ^ ((d : ℝ) / 2) * Real.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2 / b)) ↔
      1 ≤ a / b ∧ a / b ≤ (A / B) ^ ((2 : ℝ) / d) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpow_mul : ((d : ℝ) / 2) * ((2 : ℝ) / d) = 1 := by field_simp [hd_pos.ne']
  have hpow_mul' : ((2 : ℝ) / d) * ((d : ℝ) / 2) = 1 := by field_simp [hd_pos.ne']
  constructor
  · intro hnn
    have h0 := hnn 0
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_div, Real.exp_zero, mul_one, sub_nonneg] at h0
    have hpa_pos : 0 < (Real.pi / a) ^ ((d : ℝ) / 2) := by positivity
    have hdiv_rpow : (a / b) ^ ((d : ℝ) / 2) ≤ A / B := by
      have hratio : (Real.pi / b) ^ ((d : ℝ) / 2) / (Real.pi / a) ^ ((d : ℝ) / 2) =
          (a / b) ^ ((d : ℝ) / 2) := by
        rw [← Real.div_rpow (by positivity) (by positivity)]
        congr 1
        field_simp [ha.ne', hb.ne', hpi_pos.ne']
      rw [← hratio, div_le_div_iff₀ hpa_pos hB]
      calc (Real.pi / b) ^ ((d : ℝ) / 2) * B
          = B * (Real.pi / b) ^ ((d : ℝ) / 2) := mul_comm _ _
        _ ≤ A * (Real.pi / a) ^ ((d : ℝ) / 2) := h0
    have hright : a / b ≤ (A / B) ^ ((2 : ℝ) / d) := by
      calc a / b = ((a / b) ^ ((d : ℝ) / 2)) ^ ((2 : ℝ) / d) := by
            rw [← Real.rpow_mul (by positivity), hpow_mul, Real.rpow_one]
        _ ≤ (A / B) ^ ((2 : ℝ) / d) :=
            Real.rpow_le_rpow (by positivity) hdiv_rpow (by positivity)
    refine ⟨?_, hright⟩
    by_contra hlt
    push Not at hlt
    have hab : a < b := (div_lt_one hb).mp hlt
    set c : ℝ := Real.pi ^ 2 * (1 / a - 1 / b)
    have hc : 0 < c := by
      have hdiff : 0 < 1 / a - 1 / b := sub_pos.mpr (one_div_lt_one_div_of_lt ha hab)
      exact mul_pos (sq_pos_of_pos hpi_pos) hdiff
    set M : ℝ := (A * (Real.pi / a) ^ ((d : ℝ) / 2)) / (B * (Real.pi / b) ^ ((d : ℝ) / 2))
    have hM : 0 < M := by positivity
    set t : ℝ := Real.sqrt ((max 0 (Real.log M) + 1) / c)
    have ht_nonneg : 0 ≤ (max 0 (Real.log M) + 1) / c := by positivity
    have ht_sq : t ^ 2 = (max 0 (Real.log M) + 1) / c := Real.sq_sqrt ht_nonneg
    have hct : Real.log M < c * t ^ 2 := by
      rw [ht_sq, mul_div_cancel₀ _ hc.ne']
      linarith [le_max_right 0 (Real.log M)]
    have hexp_lt : M < Real.exp (c * t ^ 2) := by
      rw [← Real.exp_log hM]
      exact Real.exp_strictMono hct
    let i₀ : Fin d := ⟨0, hd⟩
    let ξ : EuclideanSpace ℝ (Fin d) := t • PiLp.single 2 i₀ (1 : ℝ)
    have hξ_norm : ‖ξ‖ ^ 2 = t ^ 2 := by
      dsimp only [ξ]
      rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, sq_abs]
    have hneg := hnn ξ
    rw [hξ_norm] at hneg
    have hexp_eq : Real.exp (c * t ^ 2) * Real.exp (-Real.pi ^ 2 * t ^ 2 / a) =
        Real.exp (-Real.pi ^ 2 * t ^ 2 / b) := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [c]
      ring
    have hBexp_pos : 0 < B * (Real.pi / b) ^ ((d : ℝ) / 2) *
        Real.exp (-Real.pi ^ 2 * t ^ 2 / a) := by positivity
    have hcontra : A * (Real.pi / a) ^ ((d : ℝ) / 2) * Real.exp (-Real.pi ^ 2 * t ^ 2 / a) <
        B * (Real.pi / b) ^ ((d : ℝ) / 2) * Real.exp (-Real.pi ^ 2 * t ^ 2 / b) := by
      calc A * (Real.pi / a) ^ ((d : ℝ) / 2) * Real.exp (-Real.pi ^ 2 * t ^ 2 / a)
          = M * (B * (Real.pi / b) ^ ((d : ℝ) / 2) * Real.exp (-Real.pi ^ 2 * t ^ 2 / a)) := by
            dsimp only [M]
            field_simp [hB.ne', (show (Real.pi / b) ^ ((d : ℝ) / 2) ≠ 0 by positivity)]
        _ < Real.exp (c * t ^ 2) *
              (B * (Real.pi / b) ^ ((d : ℝ) / 2) * Real.exp (-Real.pi ^ 2 * t ^ 2 / a)) :=
            mul_lt_mul_of_pos_right hexp_lt hBexp_pos
        _ = B * (Real.pi / b) ^ ((d : ℝ) / 2) *
              (Real.exp (c * t ^ 2) * Real.exp (-Real.pi ^ 2 * t ^ 2 / a)) := by ring
        _ = B * (Real.pi / b) ^ ((d : ℝ) / 2) * Real.exp (-Real.pi ^ 2 * t ^ 2 / b) := by
            rw [hexp_eq]
    linarith
  · rintro ⟨h1, h2⟩ ξ
    have hba : b ≤ a := (one_le_div hb).mp h1
    have hpow_le : (a / b) ^ ((d : ℝ) / 2) ≤ A / B := by
      calc (a / b) ^ ((d : ℝ) / 2) ≤ ((A / B) ^ ((2 : ℝ) / d)) ^ ((d : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) h2 (by positivity)
        _ = A / B := by rw [← Real.rpow_mul (by positivity), hpow_mul', Real.rpow_one]
    have hcoeff : B * (Real.pi / b) ^ ((d : ℝ) / 2) ≤ A * (Real.pi / a) ^ ((d : ℝ) / 2) := by
      have hsplit : (Real.pi / b) ^ ((d : ℝ) / 2) =
          (Real.pi / a) ^ ((d : ℝ) / 2) * (a / b) ^ ((d : ℝ) / 2) := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        field_simp [ha.ne', hb.ne']
      rw [hsplit]
      calc B * ((Real.pi / a) ^ ((d : ℝ) / 2) * (a / b) ^ ((d : ℝ) / 2))
          ≤ B * ((Real.pi / a) ^ ((d : ℝ) / 2) * (A / B)) := by
            gcongr
        _ = A * (Real.pi / a) ^ ((d : ℝ) / 2) := by field_simp [hB.ne']
    have hexp_le : Real.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2 / b) ≤
        Real.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2 / a) := by
      apply Real.exp_le_exp.mpr
      have hdiv : Real.pi ^ 2 * ‖ξ‖ ^ 2 / a ≤ Real.pi ^ 2 * ‖ξ‖ ^ 2 / b :=
        div_le_div_of_nonneg_left (by positivity) hb hba
      simp only [neg_mul, neg_div]
      linarith
    have hmul : B * (Real.pi / b) ^ ((d : ℝ) / 2) * Real.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2 / b) ≤
        A * (Real.pi / a) ^ ((d : ℝ) / 2) * Real.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2 / a) :=
      mul_le_mul hcoeff hexp_le (Real.exp_pos _).le (by positivity)
    linarith

/-- Sharp repaired positive-definiteness criterion for `posaKernel A B a b` on
`EuclideanSpace ℝ (Fin d)` when `1 ≤ d` and `A, B, a, b > 0`. -/
theorem isPositiveDefiniteSub_posaKernel_iff {d : ℕ} (hd : 1 ≤ d) {A B a b : ℝ}
    (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hb : 0 < b) :
    TauCeti.IsPositiveDefiniteSub
        (fun h : EuclideanSpace ℝ (Fin d) ↦ (posaKernel A B a b h : ℂ)) ↔
      1 ≤ a / b ∧ a / b ≤ (A / B) ^ ((2 : ℝ) / d) := by
  let F : EuclideanSpace ℝ (Fin d) → ℂ := fun h ↦ (posaKernel A B a b h : ℂ)
  have hcont : Continuous F := Complex.continuous_ofReal.comp (continuous_posaKernel A B a b)
  have hint : Integrable F := integrable_posaKernel A B ha hb
  have hft_int : Integrable (𝓕 F) := integrable_fourier_posaKernel A B ha hb
  have hft_re : ∀ ξ, (𝓕 F ξ).re =
      A * (Real.pi / a) ^ ((d : ℝ) / 2) * Real.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2 / a) -
        B * (Real.pi / b) ^ ((d : ℝ) / 2) * Real.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2 / b) := fun ξ ↦ by
    dsimp only [F]
    rw [fourier_posaKernel A B ha hb ξ, Complex.ofReal_re]
  have hft_real : ∀ ξ, 𝓕 F ξ = ((𝓕 F ξ).re : ℂ) := fun ξ ↦ by
    dsimp only [F]
    rw [fourier_posaKernel A B ha hb ξ, Complex.ofReal_re]
  constructor
  · intro hpd
    refine (posaSpectralDensity_nonneg_iff hd hA hB ha hb).mp fun ξ ↦ ?_
    rw [← hft_re ξ]
    exact TauCeti.fourier_re_nonneg_of_posSemidef F hpd.posSemidef hcont ξ
  · intro hcond
    have hnn : ∀ ξ, 0 ≤ (𝓕 F ξ).re := fun ξ ↦ by
      rw [hft_re ξ]
      exact (posaSpectralDensity_nonneg_iff hd hA hB ha hb).mpr hcond ξ
    exact isPositiveDefiniteSub_of_fourier_nonneg hcont hint hft_int hft_real hnn

/-- Sharp covariance-kernel criterion for `posaKernel A B a b` on `EuclideanSpace ℝ (Fin d)`
when `1 ≤ d` and `A, B, a, b > 0`. -/
theorem isCovarianceKernel_posaKernel_iff {d : ℕ} (hd : 1 ≤ d) {A B a b : ℝ}
    (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hb : 0 < b) :
    IsCovarianceKernel
        (fun x y : EuclideanSpace ℝ (Fin d) ↦ posaKernel A B a b (x - y)) ↔
      1 ≤ a / b ∧ a / b ≤ (A / B) ^ ((2 : ℝ) / d) := by
  have hbridge :=
    isPositiveDefiniteSub_radial_iff_isCovarianceKernel (E := EuclideanSpace ℝ (Fin d))
      (posaProfile A B a b)
  simp_rw [← posaKernel_eq_profile] at hbridge
  exact hbridge.symm.trans (isPositiveDefiniteSub_posaKernel_iff hd hA hB ha hb)

/-- Sharp positive-definiteness criterion for `holeGaussianKernel τ η u` on
`EuclideanSpace ℝ (Fin d)` when `1 ≤ d` and `τ, η, u > 0`. -/
theorem isPositiveDefiniteSub_holeGaussianKernel_iff {d : ℕ} (hd : 1 ≤ d) {τ η u : ℝ}
    (hτ : 0 < τ) (hη : 0 < η) (hu : 0 < u) :
    TauCeti.IsPositiveDefiniteSub
        (fun h : EuclideanSpace ℝ (Fin d) ↦ (holeGaussianKernel τ η u h : ℂ)) ↔
      1 ≤ η ∧ η ≤ τ ^ ((2 : ℝ) / d) := by
  simp_rw [holeGaussianKernel_def]
  rw [isPositiveDefiniteSub_posaKernel_iff hd hτ zero_lt_one (mul_pos hu hη) hu]
  rw [mul_div_cancel_left₀ η hu.ne', div_one]

/-- Sharp covariance-kernel criterion for `holeGaussianKernel τ η u` on
`EuclideanSpace ℝ (Fin d)` when `1 ≤ d` and `τ, η, u > 0`. -/
theorem isCovarianceKernel_holeGaussianKernel_iff {d : ℕ} (hd : 1 ≤ d) {τ η u : ℝ}
    (hτ : 0 < τ) (hη : 0 < η) (hu : 0 < u) :
    IsCovarianceKernel
        (fun x y : EuclideanSpace ℝ (Fin d) ↦ holeGaussianKernel τ η u (x - y)) ↔
      1 ≤ η ∧ η ≤ τ ^ ((2 : ℝ) / d) := by
  have hbridge :=
    isPositiveDefiniteSub_radial_iff_isCovarianceKernel (E := EuclideanSpace ℝ (Fin d))
      (holeGaussianProfile τ η u)
  simp_rw [← holeGaussianKernel_eq_profile] at hbridge
  exact hbridge.symm.trans (isPositiveDefiniteSub_holeGaussianKernel_iff hd hτ hη hu)

/-- Left-boundary counterexample to the strict inequalities in the difference-of-Gaussians
criterion: at `A = 2, B = 1, a = 1, b = 1, d = 1`, all positivity hypotheses hold and
`posaKernel 2 1 1 1` is positive definite (equal to the Gaussian kernel `exp (-‖h‖^2)`), while
`1 < a / b ∧ a / b < (A / B) ^ (2 / d)` fails. -/
theorem not_lema_posa_left_boundary :
    (0 : ℝ) < 2 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (1 : ℕ) ≤ 1 ∧
      TauCeti.IsPositiveDefiniteSub
        (fun h : EuclideanSpace ℝ (Fin 1) ↦ (posaKernel 2 1 1 1 h : ℂ)) ∧
      ¬ (1 < (1 : ℝ) / 1 ∧ (1 : ℝ) / 1 < ((2 : ℝ) / 1) ^ ((2 : ℝ) / (1 : ℕ))) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, le_rfl, ?_, by norm_num⟩
  rw [isPositiveDefiniteSub_posaKernel_iff le_rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Right-boundary counterexample to the strict inequalities in the difference-of-Gaussians
criterion: at `A = 2, B = 1, a = 4, b = 1, d = 1`, all positivity hypotheses hold and
`posaKernel 2 1 4 1` is positive definite, while `1 < a / b ∧ a / b < (A / B) ^ (2 / d)` fails
because `a / b = 4 = (2 / 1) ^ (2 / 1)`. -/
theorem not_lema_posa_right_boundary :
    (0 : ℝ) < 2 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 4 ∧ (0 : ℝ) < 1 ∧ (1 : ℕ) ≤ 1 ∧
      TauCeti.IsPositiveDefiniteSub
        (fun h : EuclideanSpace ℝ (Fin 1) ↦ (posaKernel 2 1 4 1 h : ℂ)) ∧
      ¬ (1 < (4 : ℝ) / 1 ∧ (4 : ℝ) / 1 < ((2 : ℝ) / 1) ^ ((2 : ℝ) / (1 : ℕ))) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, le_rfl, ?_, ?_⟩
  · rw [isPositiveDefiniteSub_posaKernel_iff le_rfl
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · norm_num

/-- Negation of the universal strict-inequality characterization of positive definiteness for
`posaKernel A B a b` on `EuclideanSpace ℝ (Fin d)`. -/
theorem not_lema_posa_iff :
    ¬ ∀ (d : ℕ) (A B a b : ℝ), 1 ≤ d → 0 < A → 0 < B → 0 < a → 0 < b →
      (TauCeti.IsPositiveDefiniteSub
          (fun h : EuclideanSpace ℝ (Fin d) ↦ (posaKernel A B a b h : ℂ)) ↔
        1 < a / b ∧ a / b < (A / B) ^ ((2 : ℝ) / d)) := by
  intro hall
  obtain ⟨hA, hB, ha, hb, hd, hpd, hnot⟩ := not_lema_posa_right_boundary
  exact hnot ((hall 1 2 1 4 1 hd hA hB ha hb).mp hpd)

end SharpCriterionAndErrata

/-! ### 4. Hole-Effect Negativity and Global Minimum -/

section HoleEffectAndMinimum

/-- When `0 < A, 0 < B`, and `b < a`, `posaProfile A B a b` attains strictly negative values for
sufficiently large `r`. -/
theorem exists_posaProfile_neg {A B a b : ℝ} (hA : 0 < A) (hB : 0 < B) (hba : b < a) :
    ∃ r : ℝ, posaProfile A B a b r < 0 := by
  have hab : 0 < a - b := sub_pos.mpr hba
  have hmax : 1 ≤ max 1 (A / B) := le_max_left 1 (A / B)
  have hlog : 0 ≤ Real.log (max 1 (A / B)) := Real.log_nonneg hmax
  set r : ℝ := Real.sqrt ((Real.log (max 1 (A / B)) + 1) / (a - b))
  refine ⟨r, ?_⟩
  have hr_sq : r ^ 2 = (Real.log (max 1 (A / B)) + 1) / (a - b) :=
    Real.sq_sqrt (by positivity)
  have hlt_log : Real.log (max 1 (A / B)) < (a - b) * r ^ 2 := by
    rw [hr_sq, mul_div_cancel₀ _ hab.ne']
    linarith
  have hlt_exp : A / B < Real.exp ((a - b) * r ^ 2) := by
    have hpos : 0 < max 1 (A / B) := by positivity
    calc A / B ≤ max 1 (A / B) := le_max_right 1 (A / B)
      _ = Real.exp (Real.log (max 1 (A / B))) := (Real.exp_log hpos).symm
      _ < Real.exp ((a - b) * r ^ 2) := Real.exp_strictMono hlt_log
  have hexp_eq : Real.exp (-a * r ^ 2) * Real.exp ((a - b) * r ^ 2) = Real.exp (-b * r ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [posaProfile_def, sub_neg]
  calc A * Real.exp (-a * r ^ 2)
      = (A / B) * (B * Real.exp (-a * r ^ 2)) := by field_simp [hB.ne']
    _ < Real.exp ((a - b) * r ^ 2) * (B * Real.exp (-a * r ^ 2)) :=
        mul_lt_mul_of_pos_right hlt_exp (mul_pos hB (Real.exp_pos _))
    _ = B * (Real.exp (-a * r ^ 2) * Real.exp ((a - b) * r ^ 2)) := by ring
    _ = B * Real.exp (-b * r ^ 2) := by rw [hexp_eq]

/-- When `0 < τ, 1 < η, 0 < u`, `holeGaussianProfile τ η u` attains strictly negative values. -/
theorem exists_holeGaussianProfile_neg {τ η u : ℝ} (hτ : 0 < τ) (hη : 1 < η) (hu : 0 < u) :
    ∃ r : ℝ, holeGaussianProfile τ η u r < 0 :=
  exists_posaProfile_neg hτ zero_lt_one (lt_mul_of_one_lt_right hu hη)

/-- Closed-form global lower bound for `posaProfile A B a b` when `0 < A, 0 < B, 0 < b < a`. -/
theorem posaProfile_ge_minimum {A B a b : ℝ} (hA : 0 < A) (hB : 0 < B) (hb : 0 < b) (hba : b < a)
    (r : ℝ) :
    B * ((A * a) / (B * b)) ^ (-(b / (a - b))) * ((b - a) / a) ≤ posaProfile A B a b r := by
  have ha : 0 < a := hb.trans hba
  have hab : 0 < a - b := sub_pos.mpr hba
  set q : ℝ := (A * a) / (B * b)
  have hq : 0 < q := by positivity
  set x : ℝ := q * Real.exp (-(a - b) * r ^ 2)
  have hx : 0 < x := by positivity
  have hw1 : 0 ≤ b / a := by positivity
  have hw2 : 0 ≤ (a - b) / a := by positivity
  have hw_sum : b / a + (a - b) / a = 1 := by field_simp [ha.ne']; ring
  have ham := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
    (Real.rpow_nonneg hx.le (a / (a - b))) zero_le_one hw_sum
  have hgeom : (x ^ (a / (a - b))) ^ (b / a) * (1 : ℝ) ^ ((a - b) / a) = x ^ (b / (a - b)) := by
    rw [Real.one_rpow, mul_one, ← Real.rpow_mul hx.le]
    congr 1
    field_simp [ha.ne', hab.ne']
  rw [hgeom] at ham
  have hrearr : (b - a) / a ≤ (b / a) * x ^ (a / (a - b)) - x ^ (b / (a - b)) := by
    linarith [show (a - b) / a = -((b - a) / a) by ring]
  have hx_b : x ^ (b / (a - b)) = q ^ (b / (a - b)) * Real.exp (-b * r ^ 2) := by
    dsimp only [x]
    rw [Real.mul_rpow hq.le (Real.exp_pos _).le]
    congr 1
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    field_simp [hab.ne']
  have hx_a : x ^ (a / (a - b)) = q * q ^ (b / (a - b)) * Real.exp (-a * r ^ 2) := by
    have ha_split : a / (a - b) = 1 + b / (a - b) := by field_simp [hab.ne']; ring
    rw [ha_split, Real.rpow_add hx, Real.rpow_one, hx_b]
    have hmul_exp : Real.exp (-(a - b) * r ^ 2) * Real.exp (-b * r ^ 2) =
        Real.exp (-a * r ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc q * Real.exp (-(a - b) * r ^ 2) * (q ^ (b / (a - b)) * Real.exp (-b * r ^ 2))
        = q * q ^ (b / (a - b)) * (Real.exp (-(a - b) * r ^ 2) * Real.exp (-b * r ^ 2)) := by
          ring
      _ = q * q ^ (b / (a - b)) * Real.exp (-a * r ^ 2) := by rw [hmul_exp]
  have hscale : 0 ≤ B * q ^ (-(b / (a - b))) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hrearr hscale
  have hq_cancel : q ^ (-(b / (a - b))) * q ^ (b / (a - b)) = 1 := by
    rw [← Real.rpow_add hq, neg_add_cancel, Real.rpow_zero]
  have hrhs : B * q ^ (-(b / (a - b))) * ((b / a) * x ^ (a / (a - b)) - x ^ (b / (a - b))) =
      posaProfile A B a b r := by
    rw [hx_a, hx_b, posaProfile_def]
    calc B * q ^ (-(b / (a - b))) *
          ((b / a) * (q * q ^ (b / (a - b)) * Real.exp (-a * r ^ 2)) -
            q ^ (b / (a - b)) * Real.exp (-b * r ^ 2))
        = (B * (b / a) * q * (q ^ (-(b / (a - b))) * q ^ (b / (a - b)))) *
              Real.exp (-a * r ^ 2) -
            (B * (q ^ (-(b / (a - b))) * q ^ (b / (a - b)))) * Real.exp (-b * r ^ 2) := by
          ring
      _ = (B * (b / a) * q) * Real.exp (-a * r ^ 2) - B * Real.exp (-b * r ^ 2) := by
          rw [hq_cancel, mul_one, mul_one]
      _ = A * Real.exp (-a * r ^ 2) - B * Real.exp (-b * r ^ 2) := by
          congr 2
          dsimp only [q]
          field_simp [ha.ne', hB.ne', hb.ne']
  calc B * q ^ (-(b / (a - b))) * ((b - a) / a)
      ≤ B * q ^ (-(b / (a - b))) * ((b / a) * x ^ (a / (a - b)) - x ^ (b / (a - b))) := hmul
    _ = posaProfile A B a b r := hrhs

/-- Exact attainment of the global minimum of `posaProfile A B a b` at
`r = √(Real.log ((A * a) / (B * b)) / (a - b))` when `1 ≤ (A * a) / (B * b)`. -/
theorem posaProfile_eq_minimum {A B a b : ℝ} (hA : 0 < A) (hB : 0 < B) (hb : 0 < b) (hba : b < a)
    (hq1 : 1 ≤ (A * a) / (B * b)) :
    posaProfile A B a b (Real.sqrt (Real.log ((A * a) / (B * b)) / (a - b))) =
      B * ((A * a) / (B * b)) ^ (-(b / (a - b))) * ((b - a) / a) := by
  have ha : 0 < a := hb.trans hba
  have hab : 0 < a - b := sub_pos.mpr hba
  set q : ℝ := (A * a) / (B * b)
  have hq : 0 < q := by positivity
  have hlog_nn : 0 ≤ Real.log q := Real.log_nonneg hq1
  have hr_sq : (Real.sqrt (Real.log q / (a - b))) ^ 2 = Real.log q / (a - b) :=
    Real.sq_sqrt (by positivity)
  have hexp_a : Real.exp (-a * (Real.sqrt (Real.log q / (a - b))) ^ 2) =
      q⁻¹ * q ^ (-(b / (a - b))) := by
    rw [hr_sq]
    have hexp_arg : -a * (Real.log q / (a - b)) = Real.log q * (-(a / (a - b))) := by ring
    rw [hexp_arg, ← Real.rpow_def_of_pos hq]
    have ha_split : -(a / (a - b)) = (-1 : ℝ) + -(b / (a - b)) := by
      field_simp [hab.ne']
      ring
    rw [ha_split, Real.rpow_add hq, Real.rpow_neg_one]
  have hexp_b :
      Real.exp (-b * (Real.sqrt (Real.log q / (a - b))) ^ 2) = q ^ (-(b / (a - b))) := by
    rw [hr_sq]
    have hexp_arg : -b * (Real.log q / (a - b)) = Real.log q * (-(b / (a - b))) := by ring
    rw [hexp_arg, ← Real.rpow_def_of_pos hq]
  rw [posaProfile_def, hexp_a, hexp_b]
  have hAq : A * q⁻¹ = B * (b / a) := by
    dsimp only [q]
    field_simp [ha.ne', hA.ne', hB.ne', hb.ne']
  calc A * (q⁻¹ * q ^ (-(b / (a - b)))) - B * q ^ (-(b / (a - b)))
      = (A * q⁻¹ - B) * q ^ (-(b / (a - b))) := by ring
    _ = (B * (b / a) - B) * q ^ (-(b / (a - b))) := by rw [hAq]
    _ = B * q ^ (-(b / (a - b))) * ((b - a) / a) := by field_simp [ha.ne']

/-- Closed-form global lower bound for `holeGaussianProfile τ η u` when `0 < τ, 1 < η, 0 < u`. -/
theorem holeGaussianProfile_ge_minimum {τ η u : ℝ} (hτ : 0 < τ) (hη : 1 < η) (hu : 0 < u)
    (r : ℝ) :
    (τ * η) ^ (-(1 / (η - 1))) * ((1 - η) / η) ≤ holeGaussianProfile τ η u r := by
  have hmin := posaProfile_ge_minimum hτ zero_lt_one hu (lt_mul_of_one_lt_right hu hη) r
  have hq : τ * (u * η) / (1 * u) = τ * η := by field_simp [hu.ne']
  have hexp : u / (u * η - u) = 1 / (η - 1) := by
    have hη0 : η - 1 ≠ 0 := by linarith
    field_simp [hu.ne', hη0]
  have hfrac : (u - u * η) / (u * η) = (1 - η) / η := by
    have hη_pos : 0 < η := zero_lt_one.trans hη
    field_simp [hu.ne', hη_pos.ne']
  rw [hq, hexp, hfrac, one_mul] at hmin
  exact hmin

/-- Attainment of the global minimum of `holeGaussianProfile τ η u` at
`r = √(Real.log (τ * η) / (u * (η - 1)))` when `0 < τ, 1 < η, 0 < u` and `1 ≤ τ * η`. -/
theorem holeGaussianProfile_eq_minimum {τ η u : ℝ} (hτ : 0 < τ) (hη : 1 < η) (hu : 0 < u)
    (hτη : 1 ≤ τ * η) :
    holeGaussianProfile τ η u (Real.sqrt (Real.log (τ * η) / (u * (η - 1)))) =
      (τ * η) ^ (-(1 / (η - 1))) * ((1 - η) / η) := by
  have hq : τ * (u * η) / (1 * u) = τ * η := by field_simp [hu.ne']
  have hmin := posaProfile_eq_minimum hτ zero_lt_one hu (lt_mul_of_one_lt_right hu hη)
    (hq.symm ▸ hτη)
  have hexp : u / (u * η - u) = 1 / (η - 1) := by
    have hη0 : η - 1 ≠ 0 := by linarith
    field_simp [hu.ne', hη0]
  have hfrac : (u - u * η) / (u * η) = (1 - η) / η := by
    have hη_pos : 0 < η := zero_lt_one.trans hη
    field_simp [hu.ne', hη_pos.ne']
  have hden : u * η - u = u * (η - 1) := by ring
  rw [hq, hexp, hfrac, hden, one_mul] at hmin
  exact hmin

end HoleEffectAndMinimum

end Papers.arxiv_2301_05602

end
