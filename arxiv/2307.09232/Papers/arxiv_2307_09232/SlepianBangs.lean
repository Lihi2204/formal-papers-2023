module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng Hua, Qingqing Wu, Wen Chen, Zesong
   Fei, Hing Cheung So, Chau Yuen, "Intelligent Reflecting Surface Assisted Localization:
   Performance Analysis and Algorithm Design", arXiv:2307.09232 (v1),
   https://arxiv.org/abs/2307.09232. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2307_09232.PositionFisher

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Slepian–Bangs Gaussian Fisher Information Matrix Identity

This module formalizes the continuous-time circularly symmetric complex Gaussian log-likelihood
score, negative Hessian, expectation over zero-mean noise, positive semidefiniteness, and chain-rule
congruence (Eqs. (7)–(9)) of Meng Hua et al. (`arXiv:2307.09232v1`).

## Main declarations

- `Papers.arxiv_2307_09232.slepianBangs_logLik_hasDerivAt`,
  `Papers.arxiv_2307_09232.slepianBangs_neg_score_hasDerivAt`,
  `Papers.arxiv_2307_09232.slepianBangs_neg_hessian_eq`: parametric differentiation and
  expectation derivation of the Slepian–Bangs Fisher information matrix.
- `Papers.arxiv_2307_09232.slepianBangsFisherMatrix`,
  `Papers.arxiv_2307_09232.slepianBangsFisherMatrix_posSemidef`,
  `Papers.arxiv_2307_09232.slepianBangsFisherMatrix_chain_rule`: symmetry, positive
  semidefiniteness, and Jacobian chain-rule transformation.

## Source correspondence

- `OneIRSforlocalization.tex` (`arXiv:2307.09232v1`),
  Section II.C (`\label{fishermatrix_position}`, lines 199–220).

## Formalization notes

No source discrepancies in this module; see `## Formalization Notes` in
`Papers/arxiv_2307_09232/README.md`.
-/

@[expose] public section

namespace Papers.arxiv_2307_09232

open MeasureTheory
open scoped Matrix

private lemma star_mul_self_eq_normSq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_mul']; norm_cast

private lemma re_star_mul_comm (z w : ℂ) : (star z * w).re = (star w * z).re := by
  simp [Complex.mul_re]; ring

private lemma hasDerivAt_normSq_sub {y : ℂ} {μ : ℝ → ℂ} {μ' : ℂ} {a : ℝ}
    (hμ : HasDerivAt μ μ' a) :
    HasDerivAt (fun t : ℝ ↦ ‖y - μ t‖ ^ 2) (-2 * (star (y - μ a) * μ').re) a := by
  refine (((hasDerivAt_const a y).fun_sub hμ).norm_sq).congr_deriv ?_
  rw [Complex.inner]; simp [Complex.mul_re]; ring

private lemma hasDerivAt_pointwise_score {y : ℂ} {u v : ℝ → ℂ} {u' v' : ℂ} {b : ℝ}
    (hu : HasDerivAt u u' b) (hv : HasDerivAt v v' b) :
    HasDerivAt (fun t : ℝ ↦ (star (y - u t) * v t).re)
      (-(star u' * v b).re + (star (y - u b) * v').re) b := by
  have hfun : (fun t : ℝ ↦ (star (y - u t) * v t).re) = fun t ↦ inner ℝ (y - u t) (v t) := by
    ext t; rw [Complex.inner, Complex.star_def, mul_comm]
  rw [hfun]
  refine (((hasDerivAt_const b y).fun_sub hu).inner ℝ hv).congr_deriv ?_
  simp [Complex.inner, Complex.mul_re]; ring

/-- First-derivative score formula for the continuous-time circularly symmetric complex Gaussian
log-likelihood `-(1 / n₀) * ∫ t, ∑ m, ‖y t m - μ a t m‖^2` (Eq. (8)). -/
theorem slepianBangs_logLik_hasDerivAt {Ns : ℕ} {n₀ : ℝ}
    (y : ℝ → Fin Ns → ℂ) (μ μ' : ℝ → ℝ → Fin Ns → ℂ) {s : Set ℝ} (hs : s ∈ nhds (0 : ℝ))
    (hμ : ∀ t m, ∀ a ∈ s, HasDerivAt (fun x ↦ μ x t m) (μ' a t m) a)
    (hF_meas : ∀ᶠ a in nhds (0 : ℝ),
      AEStronglyMeasurable (fun t : ℝ ↦ ∑ m : Fin Ns, ‖y t m - μ a t m‖ ^ 2) volume)
    (hF_int : Integrable (fun t : ℝ ↦ ∑ m : Fin Ns, ‖y t m - μ 0 t m‖ ^ 2) volume)
    (hF'_meas : AEStronglyMeasurable
      (fun t : ℝ ↦ ∑ m : Fin Ns, -2 * (star (y t m - μ 0 t m) * μ' 0 t m).re) volume)
    {bound : ℝ → ℝ} (hbound_int : Integrable bound volume)
    (hbound : ∀ᵐ t ∂volume, ∀ a ∈ s,
      ‖∑ m : Fin Ns, -2 * (star (y t m - μ a t m) * μ' a t m).re‖ ≤ bound t) :
    HasDerivAt (fun a ↦ -(1 / n₀) * ∫ t : ℝ, ∑ m : Fin Ns, ‖y t m - μ a t m‖ ^ 2)
      ((2 / n₀) * ∫ t : ℝ, ∑ m : Fin Ns, (star (y t m - μ 0 t m) * μ' 0 t m).re) 0 := by
  have hdiff : ∀ᵐ t ∂volume, ∀ a ∈ s,
      HasDerivAt (fun x ↦ ∑ m : Fin Ns, ‖y t m - μ x t m‖ ^ 2)
        (∑ m : Fin Ns, -2 * (star (y t m - μ a t m) * μ' a t m).re) a :=
    Filter.Eventually.of_forall fun t a ha ↦
      HasDerivAt.fun_sum fun m _ ↦ hasDerivAt_normSq_sub (hμ t m a ha)
  obtain ⟨_, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int
    hF'_meas hbound hbound_int hdiff
  refine (hderiv.const_mul (-(1 / n₀))).congr_deriv ?_
  have hint_neg :
      (∫ t : ℝ, ∑ m : Fin Ns, -2 * (star (y t m - μ 0 t m) * μ' 0 t m).re) =
        (-2 : ℝ) * ∫ t : ℝ, ∑ m : Fin Ns, (star (y t m - μ 0 t m) * μ' 0 t m).re := by
    simp_rw [← Finset.mul_sum]; exact integral_const_mul (-2) _
  rw [hint_neg]; ring

/-- Second-derivative Hessian formula along parameter direction `b` for the negative Gaussian score
`-(2 / n₀) * ∫ t, ∑ m, Re(star(μ₀ + n - μ b) * μ_a b)` at `b = 0`. -/
theorem slepianBangs_neg_score_hasDerivAt {Ns : ℕ} {n₀ : ℝ}
    (μ₀ : ℝ → Fin Ns → ℂ) (n : ℝ → Fin Ns → ℂ)
    (μb μab db dab : ℝ → ℝ → Fin Ns → ℂ)
    {s : Set ℝ} (hs : s ∈ nhds (0 : ℝ)) (hμb0 : μb 0 = μ₀)
    (hμb : ∀ t m, ∀ b ∈ s, HasDerivAt (fun x ↦ μb x t m) (db b t m) b)
    (hμab : ∀ t m, ∀ b ∈ s, HasDerivAt (fun x ↦ μab x t m) (dab b t m) b)
    (hF_meas : ∀ᶠ b in nhds (0 : ℝ),
      AEStronglyMeasurable (fun t : ℝ ↦
        ∑ m : Fin Ns, (star (μ₀ t m + n t m - μb b t m) * μab b t m).re) volume)
    (hF_int : Integrable (fun t : ℝ ↦ ∑ m : Fin Ns, (star (n t m) * μab 0 t m).re) volume)
    (hF'_meas : AEStronglyMeasurable (fun t : ℝ ↦
      ∑ m : Fin Ns,
        (-(star (db 0 t m) * μab 0 t m).re + (star (n t m) * dab 0 t m).re)) volume)
    {bound : ℝ → ℝ} (hbound_int : Integrable bound volume)
    (hbound : ∀ᵐ t ∂volume, ∀ b ∈ s,
      ‖∑ m : Fin Ns, (-(star (db b t m) * μab b t m).re +
        (star (μ₀ t m + n t m - μb b t m) * dab b t m).re)‖ ≤ bound t) :
    HasDerivAt
      (fun b ↦ -((2 / n₀) * ∫ t : ℝ, ∑ m : Fin Ns,
        (star (μ₀ t m + n t m - μb b t m) * μab b t m).re))
      ((2 / n₀) * ∫ t : ℝ, ∑ m : Fin Ns,
        ((star (μab 0 t m) * db 0 t m).re - (star (n t m) * dab 0 t m).re)) 0 := by
  have hdiff : ∀ᵐ t ∂volume, ∀ b ∈ s,
      HasDerivAt (fun x ↦ ∑ m : Fin Ns, (star (μ₀ t m + n t m - μb x t m) * μab x t m).re)
        (∑ m : Fin Ns, (-(star (db b t m) * μab b t m).re +
          (star (μ₀ t m + n t m - μb b t m) * dab b t m).re)) b :=
    Filter.Eventually.of_forall fun t b hb ↦
      HasDerivAt.fun_sum fun m _ ↦ hasDerivAt_pointwise_score (hμb t m b hb) (hμab t m b hb)
  obtain ⟨_, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas
    (by simpa [hμb0] using hF_int) (by simpa [hμb0] using hF'_meas) hbound hbound_int hdiff
  refine ((hderiv.const_mul (2 / n₀)).neg).congr_deriv ?_
  have hrew : (fun t : ℝ ↦ ∑ m : Fin Ns,
        (-(star (db 0 t m) * μab 0 t m).re +
          (star (μ₀ t m + n t m - μb 0 t m) * dab 0 t m).re)) =
      fun t ↦ -∑ m : Fin Ns,
        ((star (μab 0 t m) * db 0 t m).re - (star (n t m) * dab 0 t m).re) := by
    ext t; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [hμb0, add_sub_cancel_left, re_star_mul_comm (db 0 t m) (μab 0 t m)]; ring
  rw [hrew, integral_neg]; ring

/-- Expectation over zero-mean noise `n` in the Slepian–Bangs Hessian identity (Eqs. (8)–(9)). -/
theorem slepianBangs_neg_hessian_eq {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] {Ns : ℕ} (n₀ : ℝ)
    (da db dab : ℝ → Fin Ns → ℂ) (n : Ω → ℝ → Fin Ns → ℂ)
    (h_sig : Integrable (fun t : ℝ ↦ ∑ m : Fin Ns, (star (da t m) * db t m).re) volume)
    (h_noise_prod : ∀ m : Fin Ns,
      Integrable (fun p : Ω × ℝ ↦ (star (n p.1 p.2 m) * dab p.2 m).re) (ℙ.prod volume))
    (h_noise_int : ∀ ω,
      Integrable (fun t : ℝ ↦ ∑ m : Fin Ns, (star (n ω t m) * dab t m).re) volume)
    (h_noise_outer : Integrable
      (fun ω ↦ ∫ t : ℝ, ∑ m : Fin Ns, (star (n ω t m) * dab t m).re) ℙ)
    (h_zero_mean : ∀ t m, ∫ ω, n ω t m ∂ℙ = 0)
    (h_n_int_omega : ∀ t m, Integrable (fun ω ↦ n ω t m) ℙ) :
    ∫ ω, ((2 / n₀) * ∫ t : ℝ, ∑ m : Fin Ns,
        ((star (da t m) * db t m).re - (star (n ω t m) * dab t m).re)) ∂ℙ =
      (2 / n₀) * ∫ t : ℝ, ∑ m : Fin Ns, (star (da t m) * db t m).re := by
  have h_noise_zero :
      ∫ ω, (∫ t : ℝ, ∑ m : Fin Ns, (star (n ω t m) * dab t m).re) ∂ℙ = 0 := by
    rw [integral_integral_swap (integrable_finsetSum Finset.univ fun m _ ↦ h_noise_prod m)]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun t ↦ ?_); dsimp only
    have h_m_int : ∀ m ∈ (Finset.univ : Finset (Fin Ns)),
        Integrable (fun ω ↦ (star (n ω t m) * dab t m).re) ℙ := fun m _ ↦
      Complex.reCLM.integrable_comp
        ((Complex.conjCLE.toContinuousLinearMap.integrable_comp (h_n_int_omega t m)).mul_const _)
    rw [integral_finsetSum _ h_m_int]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have h1 : Integrable (fun ω ↦ star (n ω t m) * dab t m) ℙ :=
      (Complex.conjCLE.toContinuousLinearMap.integrable_comp
        (h_n_int_omega t m)).mul_const (dab t m)
    simp_rw [← Complex.reCLM_apply]
    rw [Complex.reCLM.integral_comp_comm h1, integral_mul_const (dab t m) (fun ω ↦ star (n ω t m))]
    have hstar : ∫ ω, star (n ω t m) ∂ℙ = star (∫ ω, n ω t m ∂ℙ) := by
      simpa using Complex.conjCLE.toContinuousLinearMap.integral_comp_comm (h_n_int_omega t m)
    rw [hstar, h_zero_mean t m, star_zero, zero_mul, Complex.reCLM_apply, Complex.zero_re]
  have hsplit : ∀ ω, ((2 / n₀) * ∫ t : ℝ, ∑ m : Fin Ns,
        ((star (da t m) * db t m).re - (star (n ω t m) * dab t m).re)) =
      (2 / n₀) * (∫ t : ℝ, ∑ m : Fin Ns, (star (da t m) * db t m).re) -
        (2 / n₀) * (∫ t : ℝ, ∑ m : Fin Ns, (star (n ω t m) * dab t m).re) := fun ω ↦ by
    have hsub : (fun t : ℝ ↦ ∑ m : Fin Ns,
          ((star (da t m) * db t m).re - (star (n ω t m) * dab t m).re)) =
        fun t ↦ (∑ m : Fin Ns, (star (da t m) * db t m).re) -
          (∑ m : Fin Ns, (star (n ω t m) * dab t m).re) := by
      ext t; simp only [Finset.sum_sub_distrib]
    rw [hsub, integral_sub h_sig (h_noise_int ω)]; ring
  simp_rw [hsplit]
  rw [integral_sub (integrable_const _) (h_noise_outer.const_mul (2 / n₀)),
    integral_const, probReal_univ, one_smul, integral_const_mul, h_noise_zero, mul_zero, sub_zero]

/-- Slepian–Bangs Fisher information matrix (Eq. (9)) associated with four square-integrable
complex-valued mean derivative profiles `d : Fin 4 → ℝ → Fin Ns → ℂ` and white Gaussian noise
power spectral density `n₀`. -/
noncomputable def slepianBangsFisherMatrix {Ns : ℕ} (n₀ : ℝ)
    (d : Fin 4 → ℝ → Fin Ns → ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ (2 / n₀) * ∫ t : ℝ, ∑ m : Fin Ns, (star (d i t m) * d j t m).re

theorem slepianBangsFisherMatrix_def {Ns : ℕ} (n₀ : ℝ) (d : Fin 4 → ℝ → Fin Ns → ℂ) :
    slepianBangsFisherMatrix n₀ d =
      Matrix.of fun i j ↦ (2 / n₀) * ∫ t : ℝ, ∑ m : Fin Ns, (star (d i t m) * d j t m).re := rfl

@[simp] theorem slepianBangsFisherMatrix_apply {Ns : ℕ} (n₀ : ℝ) (d : Fin 4 → ℝ → Fin Ns → ℂ)
    (i j : Fin 4) : slepianBangsFisherMatrix n₀ d i j =
      (2 / n₀) * ∫ t : ℝ, ∑ m : Fin Ns, (star (d i t m) * d j t m).re := rfl

theorem slepianBangsFisherMatrix_isSymm {Ns : ℕ} (n₀ : ℝ) (d : Fin 4 → ℝ → Fin Ns → ℂ) :
    (slepianBangsFisherMatrix n₀ d).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, slepianBangsFisherMatrix_apply]
  congr 2; ext t; exact Finset.sum_congr rfl fun m _ ↦ re_star_mul_comm (d j t m) (d i t m)

theorem slepianBangsFisherMatrix_isHermitian {Ns : ℕ} (n₀ : ℝ) (d : Fin 4 → ℝ → Fin Ns → ℂ) :
    (slepianBangsFisherMatrix n₀ d).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (slepianBangsFisherMatrix_isSymm n₀ d)

private lemma integrable_re_star_mul_of_sq {Ns : ℕ} {f g : ℝ → Fin Ns → ℂ}
    (hf_m : ∀ m, AEStronglyMeasurable (fun t ↦ f t m) volume)
    (hg_m : ∀ m, AEStronglyMeasurable (fun t ↦ g t m) volume)
    (hf_int : Integrable (fun t ↦ ∑ m : Fin Ns, ‖f t m‖ ^ 2) volume)
    (hg_int : Integrable (fun t ↦ ∑ m : Fin Ns, ‖g t m‖ ^ 2) volume) :
    Integrable (fun t ↦ ∑ m : Fin Ns, (star (f t m) * g t m).re) volume := by
  refine integrable_finsetSum Finset.univ fun m _ ↦ ?_
  have hmeas : AEStronglyMeasurable (fun t ↦ (star (f t m) * g t m).re) volume :=
    Complex.continuous_re.comp_aestronglyMeasurable
      ((Complex.continuous_conj.comp_aestronglyMeasurable (hf_m m)).mul (hg_m m))
  refine ((hf_int.add hg_int).div_const 2).mono' hmeas (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only [Pi.add_apply]
  have h1 : ‖(star (f t m) * g t m).re‖ ≤ ‖f t m‖ * ‖g t m‖ :=
    (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
  have h2 : ‖f t m‖ * ‖g t m‖ ≤ (‖f t m‖ ^ 2 + ‖g t m‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖f t m‖ - ‖g t m‖)]
  have hf_le := Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖f t k‖) (Finset.mem_univ m)
  have hg_le := Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖g t k‖) (Finset.mem_univ m)
  linarith

private lemma sum_re_star_sum_mul {Ns : ℕ} (a b : Fin 4 → ℝ) (f g : Fin 4 → Fin Ns → ℂ) :
    (∑ m : Fin Ns, (star (∑ i : Fin 4, (a i : ℂ) * f i m) *
        (∑ j : Fin 4, (b j : ℂ) * g j m)).re) =
      ∑ i : Fin 4, ∑ j : Fin 4, a i * b j * ∑ m : Fin Ns, (star (f i m) * g j m).re := by
  have hpt : ∀ m : Fin Ns, (star (∑ i : Fin 4, (a i : ℂ) * f i m) *
        (∑ j : Fin 4, (b j : ℂ) * g j m)).re =
      ∑ i : Fin 4, ∑ j : Fin 4, a i * b j * (star (f i m) * g j m).re := fun m ↦ by
    rw [star_sum, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmul : star ((a i : ℂ) * f i m) * ((b j : ℂ) * g j m) =
        ((a i * b j : ℝ) : ℂ) * (star (f i m) * g j m) := by
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
    rw [hmul, Complex.re_ofReal_mul]
  simp_rw [hpt]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm

/-- Positive semidefiniteness of `slepianBangsFisherMatrix` over general square-integrable
complex mean derivatives `d : Fin 4 → ℝ → Fin Ns → ℂ` when `0 ≤ n₀`. -/
theorem slepianBangsFisherMatrix_posSemidef {Ns : ℕ} {n₀ : ℝ}
    {d : Fin 4 → ℝ → Fin Ns → ℂ} (hn₀ : 0 ≤ n₀)
    (hmeas : ∀ i m, AEStronglyMeasurable (fun t ↦ d i t m) volume)
    (hint : ∀ i, Integrable (fun t ↦ ∑ m : Fin Ns, ‖d i t m‖ ^ 2) volume) :
    (slepianBangsFisherMatrix n₀ d).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (slepianBangsFisherMatrix_isHermitian n₀ d)
    fun x ↦ ?_
  have hij_int : ∀ i j,
      Integrable (fun t ↦ ∑ m : Fin Ns, (star (d i t m) * d j t m).re) volume := fun i j ↦
    integrable_re_star_mul_of_sq (hmeas i) (hmeas j) (hint i) (hint j)
  have hquad_int : ∀ i j,
      Integrable (fun t ↦ x i * x j * ∑ m : Fin Ns, (star (d i t m) * d j t m).re) volume :=
    fun i j ↦ (hij_int i j).const_mul (x i * x j)
  have hint_swap : ∀ i : Fin 4,
      (∫ t : ℝ, ∑ j : Fin 4, x i * x j * ∑ m : Fin Ns, (star (d i t m) * d j t m).re) =
        ∑ j : Fin 4, x i * x j * ∫ t : ℝ, ∑ m : Fin Ns, (star (d i t m) * d j t m).re := fun i ↦
    (integral_finsetSum Finset.univ fun j _ ↦ hquad_int i j).trans
      (Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _)
  have hnorm : ∀ t, (∑ m : Fin Ns, ‖∑ i : Fin 4, (x i : ℂ) * d i t m‖ ^ 2) =
      ∑ i : Fin 4, ∑ j : Fin 4, x i * x j * ∑ m : Fin Ns, (star (d i t m) * d j t m).re :=
    fun t ↦ by
      have h1 : (∑ m : Fin Ns, ‖∑ i : Fin 4, (x i : ℂ) * d i t m‖ ^ 2) =
          ∑ m : Fin Ns, (star (∑ i : Fin 4, (x i : ℂ) * d i t m) *
            (∑ j : Fin 4, (x j : ℂ) * d j t m)).re :=
        Finset.sum_congr rfl fun m _ ↦ by rw [star_mul_self_eq_normSq, Complex.ofReal_re]
      rw [h1]
      exact sum_re_star_sum_mul x x (fun i m ↦ d i t m) (fun j m ↦ d j t m)
  have hq : star x ⬝ᵥ (slepianBangsFisherMatrix n₀ d *ᵥ x) =
      (2 / n₀) * ∫ t : ℝ, ∑ m : Fin Ns, ‖∑ i : Fin 4, (x i : ℂ) * d i t m‖ ^ 2 := by
    simp_rw [hnorm]
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hquad_int i j]
    simp_rw [hint_swap]
    simp only [star_trivial, dotProduct, Matrix.mulVec, slepianBangsFisherMatrix_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hq]
  exact mul_nonneg (div_nonneg (by norm_num) hn₀)
    (integral_nonneg fun t ↦ Finset.sum_nonneg fun m _ ↦ sq_nonneg _)

/-- Chain-rule transformation of `slepianBangsFisherMatrix` under linear Jacobian `J`. -/
theorem slepianBangsFisherMatrix_chain_rule {Ns : ℕ} (n₀ : ℝ)
    (J : Matrix (Fin 4) (Fin 4) ℝ) (d_ch d_pos : Fin 4 → ℝ → Fin Ns → ℂ)
    (hd : ∀ i t m, d_pos i t m = ∑ k : Fin 4, (J i k : ℂ) * d_ch k t m)
    (hmeas : ∀ k m, AEStronglyMeasurable (fun t ↦ d_ch k t m) volume)
    (hint : ∀ k, Integrable (fun t ↦ ∑ m : Fin Ns, ‖d_ch k t m‖ ^ 2) volume) :
    slepianBangsFisherMatrix n₀ d_pos =
      positionFisherMatrix J (slepianBangsFisherMatrix n₀ d_ch) := by
  have hkl_int : ∀ k l,
      Integrable (fun t ↦ ∑ m : Fin Ns, (star (d_ch k t m) * d_ch l t m).re) volume := fun k l ↦
    integrable_re_star_mul_of_sq (hmeas k) (hmeas l) (hint k) (hint l)
  ext i j
  have hint_swap : ∀ k : Fin 4,
      (∫ t : ℝ, ∑ l : Fin 4, J i k * J j l * ∑ m : Fin Ns, (star (d_ch k t m) * d_ch l t m).re) =
        ∑ l : Fin 4, J i k * J j l * ∫ t : ℝ, ∑ m : Fin Ns, (star (d_ch k t m) * d_ch l t m).re :=
    fun k ↦ (integral_finsetSum Finset.univ fun l _ ↦ (hkl_int k l).const_mul _).trans
      (Finset.sum_congr rfl fun l _ ↦ integral_const_mul _ _)
  have heq : (fun t : ℝ ↦ ∑ m : Fin Ns, (star (d_pos i t m) * d_pos j t m).re) =
      fun t : ℝ ↦ ∑ k : Fin 4, ∑ l : Fin 4,
        J i k * J j l * ∑ m : Fin Ns, (star (d_ch k t m) * d_ch l t m).re := by
    ext t; simp_rw [hd]; exact sum_re_star_sum_mul (J i) (J j) (fun k m ↦ d_ch k t m) _
  simp only [slepianBangsFisherMatrix_apply, positionFisherMatrix_def, Matrix.mul_apply,
    Matrix.transpose_apply]
  rw [heq, integral_finsetSum Finset.univ fun k _ ↦
    integrable_finsetSum Finset.univ fun l _ ↦ (hkl_int k l).const_mul _]
  simp_rw [hint_swap, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

end Papers.arxiv_2307_09232
