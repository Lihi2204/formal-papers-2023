module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi C. Huang, "On plurisubharmonic Gaussian
   correlation of Barthe and Cordero-Erausquin", arXiv:2304.12970,
   https://arxiv.org/abs/2304.12970v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12970.Semigroup
public import Papers.arxiv_2304_12970.PshRegularization

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

/-!
# Plurisubharmonic Complex Gaussian Correlation Inequality

This module proves the complex plurisubharmonic Gaussian correlation inequality of Barthe and
Cordero-Erausquin via Huang's complex Ornstein–Uhlenbeck semigroup interpolation
(`arXiv:2304.12970`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2304_12970.corrAlpha`: interpolation functional
  $\alpha(t) = \int (P_t^{\mathbb{L}} f)(z)\,g(z)\,d\gamma(z)$.
* `Papers.arxiv_2304_12970.hasDerivAt_deriv_corrAlpha_pos`: second derivative trace formula
  $\alpha''(t) = \int \mathrm{Re}\,\mathrm{Tr}(D^2_{\mathbb{C}}(P_t^{\mathbb{L}} f)
    D^2_{\mathbb{C}} g)\,d\gamma$.
* `Papers.arxiv_2304_12970.deriv2_corrAlpha_nonneg`,
  `Papers.arxiv_2304_12970.convexOn_corrAlpha`: convexity of $\alpha(t)$ on $[0, \infty)$.
* `Papers.arxiv_2304_12970.tendsto_corrAlpha_atTop`,
  `Papers.arxiv_2304_12970.antitoneOn_corrAlpha`: asymptotic decorrelation limit
  $\lim_{t \to \infty} \alpha(t) = (\int f\,d\gamma)(\int g\,d\gamma)$ and monotonicity
  $\alpha'(t) \le 0$.
* `Papers.arxiv_2304_12970.psh_gaussian_correlation_smooth`: smooth sub-Gaussian correlation
  inequality.
* `Papers.arxiv_2304_12970.psh_gaussian_correlation`: main complex plurisubharmonic Gaussian
  correlation inequality for general `EReal`-valued plurisubharmonic potentials with controlled
  growth.
* `Papers.arxiv_2304_12970.psh_gaussian_correlation_log_norm_witness`: concrete non-vacuity
  witness on singular logarithmic plurisubharmonic potentials $f(z) = \log |z_0|$ and
  $g(z) = \log |z_0 - 1|$.

## Source correspondence

In `Hua-ComplexGaussCorr.ltx` (`arXiv:2304.12970v1`):
* Section 1 (`\label{thm:BCE}`, `\eqref{e:cgc}`, lines 353–359):
  `psh_gaussian_correlation` and `psh_gaussian_correlation_smooth`.
* Section 3 (lines 402–423): `corrAlpha`, `hasDerivAt_corrAlpha_pos`,
  `hasDerivAt_deriv_corrAlpha_pos`, `deriv2_corrAlpha_nonneg`, `convexOn_corrAlpha`,
  `tendsto_corrAlpha_atTop`, `antitoneOn_corrAlpha`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex ComplexConjugate Filter MeasureTheory Metric ProbabilityTheory Set TauCeti
  TauCeti.Probability
open scoped ComplexOrder ContDiff ENNReal InnerProductSpace Laplacian Matrix NNReal Topology

namespace Papers.arxiv_2304_12970

/-! ### 1. Semigroup Correlation Interpolation `corrAlpha` and Differentiation -/

section CorrelationAlpha

variable {n : ℕ}

/-- The correlation interpolation functional
$\alpha(t) = \int_{\mathbb{C}^n} (P_t^{\mathbb{L}} f)(z)\,g(z)\,d\gamma(z)$. -/
def corrAlpha (f g : (Fin n → ℂ) → ℝ) (t : ℝ) : ℝ :=
  ∫ z : Fin n → ℂ, complexOUSemigroup t f z * g z ∂(stdComplexGaussian n)

theorem corrAlpha_def (f g : (Fin n → ℂ) → ℝ) (t : ℝ) :
    corrAlpha f g t = ∫ z : Fin n → ℂ, complexOUSemigroup t f z * g z ∂(stdComplexGaussian n) :=
  rfl

@[simp]
theorem corrAlpha_zero (f g : (Fin n → ℂ) → ℝ) :
    corrAlpha f g 0 = ∫ z : Fin n → ℂ, f z * g z ∂(stdComplexGaussian n) := by
  simp [corrAlpha_def]

/-- First time derivative of $\alpha(t)$ for $t > 0$:
$\alpha'(t) = \int \mathrm{Re}(\mathbb{L} P_t^{\mathbb{L}} f)(z)\,g(z)\,d\gamma(z)$. -/
theorem hasDerivAt_corrAlpha_pos {f g : (Fin n → ℂ) → ℝ}
    (hf_smooth : ContDiff ℝ ∞ f) (hg_cont : Continuous g)
    (hf_sub : ∀ k : ℕ, HasSubgaussianBound (iteratedFDeriv ℝ k f))
    (hg_sub : HasSubgaussianBound g) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (corrAlpha f g)
      (∫ z : Fin n → ℂ,
        (complexOU (fun w ↦ ((complexOUSemigroup t f w : ℝ) : ℂ)) z).re * g z
        ∂(stdComplexGaussian n)) t := by
  have ht0 : 0 ≤ t := ht.le
  let F : ℝ → (Fin n → ℂ) → ℝ := fun s z ↦ complexOUSemigroup s f z * g z
  let F' : ℝ → (Fin n → ℂ) → ℝ := fun s z ↦
    (complexOU (fun w ↦ ((complexOUSemigroup s f w : ℝ) : ℂ)) z).re * g z
  have hf_sub0 : HasSubgaussianBound f :=
    (hf_sub 0).mono fun y ↦ by rw [norm_iteratedFDeriv_zero]
  obtain ⟨r1, hr1, C₁, c₁, hC₁, hc₁0, hc₁, hbd_d1⟩ :=
    hasSubgaussianBound_iteratedFDeriv_uniform_complexOUSemigroup hf_smooth hf_sub ht0 1
  obtain ⟨r2, hr2, C₂, c₂, hC₂, hc₂0, hc₂, hbd_d2⟩ :=
    hasSubgaussianBound_iteratedFDeriv_uniform_complexOUSemigroup hf_smooth hf_sub ht0 2
  let δ : ℝ := min r1 (min r2 (t / 2))
  have hδ : 0 < δ := lt_min hr1 (lt_min hr2 (half_pos ht))
  have hsub_Icc (r : ℝ) (hr_le : δ ≤ r) {s : ℝ} (hs : s ∈ ball t δ) :
      s ∈ Icc (max 0 (t - r)) (t + r) := by
    rw [mem_ball_iff_norm, Real.norm_eq_abs, abs_lt] at hs
    have hdt : δ ≤ t / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨max_le (by linarith) (by linarith), by linarith⟩
  have hOU_eq {s : ℝ} (hs0 : 0 ≤ s) (z : Fin n → ℂ) :
      (complexOU (fun w ↦ ((complexOUSemigroup s f w : ℝ) : ℂ)) z).re =
        (4 : ℝ)⁻¹ * (∑ j : Fin n,
          (fderiv ℝ (fderiv ℝ (complexOUSemigroup s f)) z (coordBasis n j) (coordBasis n j) +
           fderiv ℝ (fderiv ℝ (complexOUSemigroup s f)) z
             (Complex.I • coordBasis n j) (Complex.I • coordBasis n j))) -
        (2 : ℝ)⁻¹ * fderiv ℝ (complexOUSemigroup s f) z z := by
    have hPt_smooth := contDiff_complexOUSemigroup hf_smooth hf_sub hs0
    rw [complexOU_ofReal_eq (hPt_smooth.of_le (by simp)) z, Complex.ofReal_re]
  have hOU_re_bound : ∃ C' c' : ℝ, 0 ≤ C' ∧ 0 ≤ c' ∧ c' < 1 / 2 ∧
      ∀ s ∈ ball t δ, ∀ z : Fin n → ℂ,
        |(complexOU (fun w ↦ ((complexOUSemigroup s f w : ℝ) : ℂ)) z).re| ≤
          C' * Real.exp (c' * ∑ j : Fin n, ‖z j‖ ^ 2) := by
    have hpoly_d1 : HasSubgaussianBound (fun z : Fin n → ℂ ↦
        (1 + ∑ j : Fin n, ‖z j‖) * (C₁ * Real.exp (c₁ * ∑ j : Fin n, ‖z j‖ ^ 2))) := by
      have h1 := hasSubgaussianBound_exp_rate (n := n) hC₁ hc₁0 hc₁
      refine (hasSubgaussianBound_norm_mul_poly h1 1).mono fun z ↦ ?_
      rw [pow_one, Real.norm_of_nonneg (mul_nonneg hC₁ (Real.exp_nonneg _)),
        Real.norm_of_nonneg (by positivity)]
    obtain ⟨C1', c1', hC1', hc1'0, hc1', hbd_poly⟩ := hpoly_d1
    let c' : ℝ := max c₂ c1'
    have hc'0 : 0 ≤ c' := le_max_of_le_left hc₂0
    have hc'_lt : c' < 1 / 2 := max_lt hc₂ hc1'
    let C' : ℝ := (4 : ℝ)⁻¹ * (n : ℝ) * 2 * C₂ + (2 : ℝ)⁻¹ * C1'
    refine ⟨C', c', by positivity, hc'0, hc'_lt, fun s hs z ↦ ?_⟩
    have hs0 : 0 ≤ s := by
      rw [mem_ball_iff_norm, Real.norm_eq_abs, abs_lt] at hs
      have hdt : δ ≤ t / 2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    rw [hOU_eq hs0 z]
    have hnorm_d2 (v : Fin n → ℂ) (hv : ‖v‖ ≤ 1) :
        |fderiv ℝ (fderiv ℝ (complexOUSemigroup s f)) z v v| ≤
          C₂ * Real.exp (c₂ * ∑ j : Fin n, ‖z j‖ ^ 2) := by
      have h1 : |fderiv ℝ (fderiv ℝ (complexOUSemigroup s f)) z v v| ≤
          ‖fderiv ℝ (fderiv ℝ (complexOUSemigroup s f)) z‖ * ‖v‖ * ‖v‖ := by
        calc |fderiv ℝ (fderiv ℝ (complexOUSemigroup s f)) z v v|
            = ‖fderiv ℝ (fderiv ℝ (complexOUSemigroup s f)) z v v‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ (fderiv ℝ (complexOUSemigroup s f)) z v‖ * ‖v‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖fderiv ℝ (fderiv ℝ (complexOUSemigroup s f)) z‖ * ‖v‖) * ‖v‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ = _ := by ring
      have h2 : ‖fderiv ℝ (fderiv ℝ (complexOUSemigroup s f)) z‖ ≤
          ‖iteratedFDeriv ℝ 2 (complexOUSemigroup s f) z‖ := by
        rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
      have h3 := hbd_d2 s (hsub_Icc r2 ((min_le_right _ _).trans (min_le_left _ _)) hs) z
      calc |fderiv ℝ (fderiv ℝ (complexOUSemigroup s f)) z v v|
          ≤ ‖iteratedFDeriv ℝ 2 (complexOUSemigroup s f) z‖ * 1 * 1 := by
            refine h1.trans (mul_le_mul (mul_le_mul h2 hv (norm_nonneg _) (norm_nonneg _))
              hv (norm_nonneg _) (by positivity))
        _ ≤ C₂ * Real.exp (c₂ * ∑ j : Fin n, ‖z j‖ ^ 2) := by simpa using h3
    have hnorm_e (j : Fin n) : ‖coordBasis n j‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro k; by_cases hkj : k = j <;> simp [coordBasis_apply, hkj]
    have hnorm_Ie (j : Fin n) : ‖Complex.I • coordBasis n j‖ ≤ 1 := by
      rw [norm_smul, Complex.norm_I, one_mul]; exact hnorm_e j
    have hlap_bd : |(4 : ℝ)⁻¹ * (∑ j : Fin n,
        (fderiv ℝ (fderiv ℝ (complexOUSemigroup s f)) z (coordBasis n j) (coordBasis n j) +
         fderiv ℝ (fderiv ℝ (complexOUSemigroup s f)) z
           (Complex.I • coordBasis n j) (Complex.I • coordBasis n j)))| ≤
        (4 : ℝ)⁻¹ * (n : ℝ) * 2 * C₂ * Real.exp (c' * ∑ j : Fin n, ‖z j‖ ^ 2) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4⁻¹)]
      have hsum_abs : |∑ j : Fin n,
          (fderiv ℝ (fderiv ℝ (complexOUSemigroup s f)) z (coordBasis n j) (coordBasis n j) +
           fderiv ℝ (fderiv ℝ (complexOUSemigroup s f)) z
             (Complex.I • coordBasis n j) (Complex.I • coordBasis n j))| ≤
          ∑ j : Fin n, (C₂ * Real.exp (c₂ * ∑ k, ‖z k‖ ^ 2) +
            C₂ * Real.exp (c₂ * ∑ k, ‖z k‖ ^ 2)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        exact (abs_add_le _ _).trans
          (add_le_add (hnorm_d2 _ (hnorm_e j)) (hnorm_d2 _ (hnorm_Ie j)))
      have hexp_le : Real.exp (c₂ * ∑ k, ‖z k‖ ^ 2) ≤ Real.exp (c' * ∑ k, ‖z k‖ ^ 2) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      calc 4⁻¹ * |∑ j, _|
          ≤ 4⁻¹ * ((n : ℝ) * (2 * C₂ * Real.exp (c₂ * ∑ k, ‖z k‖ ^ 2))) := by
            refine mul_le_mul_of_nonneg_left (hsum_abs.trans_eq ?_) (by positivity)
            simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 4⁻¹ * ((n : ℝ) * (2 * C₂ * Real.exp (c' * ∑ k, ‖z k‖ ^ 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexp_le (by positivity))
              (Nat.cast_nonneg _)) (by positivity)
        _ = _ := by ring
    have hdrift_bd : |(2 : ℝ)⁻¹ * fderiv ℝ (complexOUSemigroup s f) z z| ≤
        (2 : ℝ)⁻¹ * C1' * Real.exp (c' * ∑ j : Fin n, ‖z j‖ ^ 2) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
      have hfd1 := hbd_d1 s (hsub_Icc r1 (min_le_left _ _) hs) z
      have hfd1' : ‖fderiv ℝ (complexOUSemigroup s f) z‖ ≤
          C₁ * Real.exp (c₁ * ∑ j : Fin n, ‖z j‖ ^ 2) := by
        rwa [← norm_iteratedFDeriv_one]
      have hnz : ‖z‖ ≤ 1 + ∑ j : Fin n, ‖z j‖ := by
        have h1 : ‖z‖ ≤ ∑ j : Fin n, ‖z j‖ := by
          rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
          intro j; exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
        linarith
      have hp := hbd_poly z
      dsimp only at hp
      rw [Real.norm_of_nonneg (by positivity)] at hp
      have hexp_le : Real.exp (c1' * ∑ j, ‖z j‖ ^ 2) ≤ Real.exp (c' * ∑ j, ‖z j‖ ^ 2) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      calc 2⁻¹ * |fderiv ℝ (complexOUSemigroup s f) z z|
          = 2⁻¹ * ‖fderiv ℝ (complexOUSemigroup s f) z z‖ := by rw [Real.norm_eq_abs]
        _ ≤ 2⁻¹ * (‖fderiv ℝ (complexOUSemigroup s f) z‖ * ‖z‖) :=
            mul_le_mul_of_nonneg_left ((fderiv ℝ _ z).le_opNorm z) (by positivity)
        _ ≤ 2⁻¹ * ((1 + ∑ j, ‖z j‖) * (C₁ * Real.exp (c₁ * ∑ j, ‖z j‖ ^ 2))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [mul_comm]
            exact mul_le_mul hnz hfd1' (norm_nonneg _) (by positivity)
        _ ≤ 2⁻¹ * (C1' * Real.exp (c1' * ∑ j, ‖z j‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hp (by positivity)
        _ ≤ 2⁻¹ * (C1' * Real.exp (c' * ∑ j, ‖z j‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le hC1') (by positivity)
        _ = _ := by ring
    calc |4⁻¹ * ∑ j, _ - 2⁻¹ * _|
        ≤ |4⁻¹ * ∑ j, _| + |2⁻¹ * _| := abs_sub _ _
      _ ≤ (4⁻¹ * (n : ℝ) * 2 * C₂ * Real.exp (c' * ∑ j, ‖z j‖ ^ 2)) +
            (2⁻¹ * C1' * Real.exp (c' * ∑ j, ‖z j‖ ^ 2)) := add_le_add hlap_bd hdrift_bd
      _ = C' * Real.exp (c' * ∑ j, ‖z j‖ ^ 2) := by dsimp [C']; ring
  obtain ⟨C', c', hC', hc'0, hc', hOU_bd⟩ := hOU_re_bound
  let dom_ou : (Fin n → ℂ) → ℝ := fun z ↦ C' * Real.exp (c' * ∑ j : Fin n, ‖z j‖ ^ 2)
  let bound : (Fin n → ℂ) → ℝ := fun z ↦ dom_ou z * ‖g z‖
  have hbound_int : Integrable bound (stdComplexGaussian n) := by
    have hdom_sub := hasSubgaussianBound_exp_rate (n := n) hC' hc'0 hc'
    refine (hdom_sub.integrable_pow_mul_norm_mul 0
      (by fun_prop : Continuous dom_ou).aestronglyMeasurable
      hg_cont.aestronglyMeasurable hg_sub).congr (ae_of_all _ fun z ↦ ?_)
    dsimp [bound, dom_ou]
    simp only [pow_zero, one_mul, abs_of_nonneg (mul_nonneg hC' (Real.exp_nonneg _))]
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) (stdComplexGaussian n) := by
    filter_upwards [ball_mem_nhds t hδ] with s hs
    have hs0 : 0 ≤ s := by
      rw [mem_ball_iff_norm, Real.norm_eq_abs, abs_lt] at hs
      have hdt : δ ≤ t / 2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    exact ((contDiff_complexOUSemigroup hf_smooth hf_sub hs0).continuous.mul
      hg_cont).aestronglyMeasurable
  have hF_int : Integrable (F t) (stdComplexGaussian n) := by
    have hPt_sub := hasSubgaussianBound_complexOUSemigroup hf_sub0 ht0
    exact integrable_mul_subgaussian_pair
      (contDiff_complexOUSemigroup hf_smooth hf_sub ht0).continuous hg_cont hPt_sub hg_sub
  have hF'_meas : AEStronglyMeasurable (F' t) (stdComplexGaussian n) := by
    have hPt_smooth := contDiff_complexOUSemigroup hf_smooth hf_sub ht0
    have hd1 : Continuous (fderiv ℝ (complexOUSemigroup t f)) :=
      (hPt_smooth.of_le (by simp)).continuous_fderiv one_ne_zero
    have hd2 : Continuous (fderiv ℝ (fderiv ℝ (complexOUSemigroup t f))) :=
      ((hPt_smooth.of_le (by simp) : ContDiff ℝ 2 _).fderiv_right
        (by norm_num)).continuous_fderiv one_ne_zero
    have hsum_cont : Continuous (fun z : Fin n → ℂ ↦ ∑ j : Fin n,
        (fderiv ℝ (fderiv ℝ (complexOUSemigroup t f)) z (coordBasis n j) (coordBasis n j) +
         fderiv ℝ (fderiv ℝ (complexOUSemigroup t f)) z
           (Complex.I • coordBasis n j) (Complex.I • coordBasis n j))) := by
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s has ih =>
        simp_rw [Finset.sum_insert has]
        exact (((hd2.clm_apply continuous_const).clm_apply continuous_const).add
          ((hd2.clm_apply continuous_const).clm_apply continuous_const)).add ih
    have hcont : Continuous
        (fun z ↦ (complexOU (fun w ↦ ((complexOUSemigroup t f w : ℝ) : ℂ)) z).re) := by
      rw [show (fun z ↦ (complexOU (fun w ↦ ((complexOUSemigroup t f w : ℝ) : ℂ)) z).re) =
          fun z ↦ (4 : ℝ)⁻¹ * (∑ j : Fin n,
            (fderiv ℝ (fderiv ℝ (complexOUSemigroup t f)) z (coordBasis n j) (coordBasis n j) +
             fderiv ℝ (fderiv ℝ (complexOUSemigroup t f)) z
               (Complex.I • coordBasis n j) (Complex.I • coordBasis n j))) -
          (2 : ℝ)⁻¹ * fderiv ℝ (complexOUSemigroup t f) z z from funext (hOU_eq ht0)]
      exact (continuous_const.mul hsum_cont).sub
        (continuous_const.mul (hd1.clm_apply continuous_id))
    exact (hcont.mul hg_cont).aestronglyMeasurable
  have h_bound : ∀ᵐ z ∂(stdComplexGaussian n), ∀ s ∈ ball t δ, ‖F' s z‖ ≤ bound z := by
    refine ae_of_all _ fun z s hs ↦ ?_
    dsimp [F', bound, dom_ou]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hOU_bd s hs z) (abs_nonneg _)
  have h_diff : ∀ᵐ z ∂(stdComplexGaussian n), ∀ s ∈ ball t δ, HasDerivAt (F · z) (F' s z) s := by
    refine ae_of_all _ fun z s hs ↦ ?_
    have hs_pos : 0 < s := by
      rw [mem_ball_iff_norm, Real.norm_eq_abs, abs_lt] at hs
      have hdt : δ ≤ t / 2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    exact (hasDerivAt_complexOUSemigroup_pos hf_smooth hf_sub hs_pos z).mul_const (g z)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds t hδ)
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2

/-- Continuity of $\alpha(t)$ on $[0, \infty)$. -/
theorem continuousOn_corrAlpha {f g : (Fin n → ℂ) → ℝ}
    (hf_smooth : ContDiff ℝ ∞ f) (hg_cont : Continuous g)
    (hf_sub : ∀ k : ℕ, HasSubgaussianBound (iteratedFDeriv ℝ k f))
    (hg_sub : HasSubgaussianBound g) :
    ContinuousOn (corrAlpha f g) (Ici (0 : ℝ)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.2 fun ⟨t₀, ht₀⟩ ↦ ?_
  have hf_sub0 : HasSubgaussianBound f :=
    (hf_sub 0).mono fun y ↦ by rw [norm_iteratedFDeriv_zero]
  obtain ⟨r, hr, C₁, c₁, hC₁, hc₁0, hc₁, hbd⟩ :=
    hasSubgaussianBound_iteratedFDeriv_uniform_complexOUSemigroup hf_smooth hf_sub ht₀ 0
  let dom_f : (Fin n → ℂ) → ℝ := fun z ↦ C₁ * Real.exp (c₁ * ∑ j : Fin n, ‖z j‖ ^ 2)
  let dom : (Fin n → ℂ) → ℝ := fun z ↦ dom_f z * ‖g z‖
  have hdom_int : Integrable dom (stdComplexGaussian n) := by
    have h1 := hasSubgaussianBound_exp_rate (n := n) hC₁ hc₁0 hc₁
    refine (h1.integrable_pow_mul_norm_mul 0
      (by fun_prop : Continuous dom_f).aestronglyMeasurable
      hg_cont.aestronglyMeasurable hg_sub).congr (ae_of_all _ fun z ↦ ?_)
    dsimp [dom, dom_f]
    simp only [pow_zero, one_mul, abs_of_nonneg (mul_nonneg hC₁ (Real.exp_nonneg _))]
  have hF_meas : ∀ s : Ici (0 : ℝ),
      AEStronglyMeasurable (fun z ↦ complexOUSemigroup (s : ℝ) f z * g z)
        (stdComplexGaussian n) :=
    fun s ↦ ((contDiff_complexOUSemigroup hf_smooth hf_sub s.2).continuous.mul
      hg_cont).aestronglyMeasurable
  have h_bound : ∀ᶠ s : Ici (0 : ℝ) in 𝓝 ⟨t₀, ht₀⟩, ∀ᵐ z ∂(stdComplexGaussian n),
      ‖complexOUSemigroup (s : ℝ) f z * g z‖ ≤ dom z := by
    have hnh : Icc (max (0 : ℝ) (t₀ - r)) (t₀ + r) ∈ 𝓝[Ici (0 : ℝ)] t₀ := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      refine ⟨Ioo (t₀ - r) (t₀ + r), Ioo_mem_nhds (by linarith) (by linarith), fun s hs ↦ ?_⟩
      exact ⟨max_le hs.2 hs.1.1.le, hs.1.2.le⟩
    rw [nhds_subtype_eq_comap_nhdsWithin]
    filter_upwards [Filter.preimage_mem_comap hnh] with s hs
    refine ae_of_all _ fun z ↦ ?_
    rw [norm_mul]
    have h1 := hbd (s : ℝ) hs z
    rw [norm_iteratedFDeriv_zero] at h1
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have h_lim : ∀ᵐ z ∂(stdComplexGaussian n),
      Tendsto (fun s : Ici (0 : ℝ) ↦ complexOUSemigroup (s : ℝ) f z * g z)
        (𝓝 ⟨t₀, ht₀⟩) (𝓝 (complexOUSemigroup t₀ f z * g z)) := by
    refine ae_of_all _ fun z ↦ Tendsto.mul_const (g z) ?_
    obtain ⟨r', hr', cw, _, hcw_lt, C', c', _, _, _, hdom_w⟩ :=
      exp_subgaussian_uniform_bound_on_compact hf_sub0 ht₀
    let M_w : (Fin n → ℂ) → ℝ := fun w ↦
      C' * Real.exp (c' * ∑ j : Fin n, ‖z j‖ ^ 2) * Real.exp (cw * ∑ j : Fin n, ‖w j‖ ^ 2)
    have hM_int : Integrable M_w (stdComplexGaussian n) :=
      (integrable_exp_mul_sum_norm_sq_std hcw_lt).const_mul _
    refine tendsto_integral_filter_of_dominated_convergence M_w ?_ ?_ hM_int ?_
    · filter_upwards with s
      exact (hf_smooth.continuous.comp (by fun_prop)).aestronglyMeasurable
    · have hnh : Icc (max (0 : ℝ) (t₀ - r')) (t₀ + r') ∈ 𝓝[Ici (0 : ℝ)] t₀ := by
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
        refine ⟨Ioo (t₀ - r') (t₀ + r'), Ioo_mem_nhds (by linarith) (by linarith),
          fun s hs ↦ ⟨max_le hs.2 hs.1.1.le, hs.1.2.le⟩⟩
      rw [nhds_subtype_eq_comap_nhdsWithin]
      filter_upwards [Filter.preimage_mem_comap hnh] with s hs
      exact ae_of_all _ fun w ↦ hdom_w (s : ℝ) hs z w
    · refine ae_of_all _ fun w ↦ ?_
      have hc : Continuous (fun s : ℝ ↦ f (ouA s • z + ouB s • w)) :=
        hf_smooth.continuous.comp ((continuous_ouA.smul continuous_const).add
          (continuous_ouB.smul continuous_const))
      exact (hc.continuousAt.tendsto (x := t₀)).comp continuous_subtype_val.continuousAt
  exact tendsto_integral_filter_of_dominated_convergence dom
    (Eventually.of_forall hF_meas) h_bound hdom_int h_lim

private lemma complexOU_ofReal_re_comm_semigroup {f : (Fin n → ℂ) → ℝ}
    (hf_smooth : ContDiff ℝ ∞ f)
    (hf_sub : ∀ k : ℕ, HasSubgaussianBound (iteratedFDeriv ℝ k f))
    {t : ℝ} (ht : 0 ≤ t) (z : Fin n → ℂ) :
    (complexOU (fun w ↦ ((complexOUSemigroup t f w : ℝ) : ℂ)) z).re =
      complexOUSemigroup t (fun y ↦ (complexOU (fun w ↦ (f w : ℂ)) y).re) z := by
  let Pt : (Fin n → ℂ) → ℝ := complexOUSemigroup t f
  have hf_sub1 : HasSubgaussianBound (fderiv ℝ f) :=
    (hf_sub 1).mono fun y ↦ by rw [norm_iteratedFDeriv_one]
  have hf_sub2 : HasSubgaussianBound (fderiv ℝ (fderiv ℝ f)) :=
    (hf_sub 2).mono fun y ↦ by rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
  have hf'_cont : Continuous (fderiv ℝ f) :=
    (hf_smooth.of_le (by simp)).continuous_fderiv one_ne_zero
  have hf_d2_cd : ContDiff ℝ 1 (fderiv ℝ f) :=
    (hf_smooth.of_le (by simp) : ContDiff ℝ 2 f).fderiv_right (by norm_num)
  have hf''_cont : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    hf_d2_cd.continuous_fderiv one_ne_zero
  have hOU_re_gen (h : (Fin n → ℂ) → ℝ) (hh : ContDiff ℝ ∞ h) (x : Fin n → ℂ) :
      (complexOU (fun w ↦ (h w : ℂ)) x).re =
        (4 : ℝ)⁻¹ * (∑ j : Fin n,
          (fderiv ℝ (fderiv ℝ h) x (coordBasis n j) (coordBasis n j) +
           fderiv ℝ (fderiv ℝ h) x (Complex.I • coordBasis n j) (Complex.I • coordBasis n j))) -
          (2 : ℝ)⁻¹ * fderiv ℝ h x x := by
    rw [complexOU_ofReal_eq (hh.of_le (by simp)) x, Complex.ofReal_re]
  have hPt_smooth : ContDiff ℝ ∞ Pt := contDiff_complexOUSemigroup hf_smooth hf_sub ht
  have hPt_it := (contDiff_and_iteratedFDeriv_complexOUSemigroup hf_smooth hf_sub ht).2
  have hPt_d1 : fderiv ℝ Pt z z =
      ouA t * ∫ w : Fin n → ℂ, fderiv ℝ f (ouA t • z + ouB t • w) z ∂(stdComplexGaussian n) := by
    have h1 := hPt_it 1
    have hev := congrArg (fun M : (Fin n → ℂ) → ((Fin n → ℂ) [×1]→L[ℝ] ℝ) ↦ (M z) ![z]) h1
    change iteratedFDeriv ℝ 1 Pt z ![z] =
      ((ouA t ^ 1 : ℝ) • complexOUSemigroup t (iteratedFDeriv ℝ 1 f) z) ![z] at hev
    rw [iteratedFDeriv_one_apply, pow_one, smul_apply, smul_eq_mul] at hev
    dsimp only [Matrix.cons_val_zero] at hev
    rw [hev]
    congr 1
    let L : ((Fin n → ℂ) [×1]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ Fin n → ℂ) ℝ ![z]
    have hint : Integrable (fun w ↦ iteratedFDeriv ℝ 1 f (ouA t • z + ouB t • w))
        (stdComplexGaussian n) :=
      integrable_section_of_hasSubgaussianBound
        (hf_smooth.continuous_iteratedFDeriv (by simp)) (hf_sub 1) ht z
    have hcomm := (L.integral_comp_comm hint).symm
    refine hcomm.trans (integral_congr_ae (ae_of_all _ fun w ↦ ?_))
    exact iteratedFDeriv_one_apply ![z]
  have hPt_d2 (v : Fin n → ℂ) : fderiv ℝ (fderiv ℝ Pt) z v v =
      ouA t ^ 2 * ∫ w : Fin n → ℂ, fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w) v v
        ∂(stdComplexGaussian n) := by
    have h2 := hPt_it 2
    have hev := congrArg (fun M : (Fin n → ℂ) → ((Fin n → ℂ) [×2]→L[ℝ] ℝ) ↦
      (M z) ![v, v]) h2
    change iteratedFDeriv ℝ 2 Pt z ![v, v] =
      ((ouA t ^ 2 : ℝ) • complexOUSemigroup t (iteratedFDeriv ℝ 2 f) z) ![v, v] at hev
    rw [iteratedFDeriv_two_apply, smul_apply, smul_eq_mul] at hev
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hev
    rw [hev]
    congr 1
    let L : ((Fin n → ℂ) [×2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Fin n → ℂ) ℝ ![v, v]
    have hint : Integrable (fun w ↦ iteratedFDeriv ℝ 2 f (ouA t • z + ouB t • w))
        (stdComplexGaussian n) :=
      integrable_section_of_hasSubgaussianBound
        (hf_smooth.continuous_iteratedFDeriv (by simp)) (hf_sub 2) ht z
    have hcomm := (L.integral_comp_comm hint).symm
    refine hcomm.trans (integral_congr_ae (ae_of_all _ fun w ↦ ?_))
    exact iteratedFDeriv_two_apply f _ ![v, v]
  have hstein_dir (v : Fin n → ℂ) :
      let Φ : (Fin n → ℂ) → ℝ := fun w ↦ fderiv ℝ f (ouA t • z + ouB t • w) v
      ContDiff ℝ 1 Φ ∧ HasSubgaussianBound Φ ∧ HasSubgaussianBound (fderiv ℝ Φ) ∧
        ∀ w : Fin n → ℂ, fderiv ℝ Φ w v =
          ouB t * fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w) v v := by
    intro Φ
    have haff_cd : ContDiff ℝ 1 (fun x : Fin n → ℂ ↦ ouA t • z + ouB t • x) :=
      contDiff_const.add (contDiff_id.const_smul (ouB t))
    have hΦ_cd : ContDiff ℝ 1 Φ := (hf_d2_cd.comp haff_cd).clm_apply contDiff_const
    have hΦ_fderiv (w : Fin n → ℂ) : fderiv ℝ Φ w =
        (ouB t : ℝ) • ((fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w)).flip v) := by
      have haff_d : HasFDerivAt (fun x : Fin n → ℂ ↦ ouA t • z + ouB t • x)
          ((ouB t : ℝ) • ContinuousLinearMap.id ℝ (Fin n → ℂ)) w := by
        have h1 : HasFDerivAt (fun x : Fin n → ℂ ↦ ouB t • x)
            ((ouB t : ℝ) • ContinuousLinearMap.id ℝ (Fin n → ℂ)) w :=
          (hasFDerivAt_id w).const_smul (ouB t)
        exact h1.const_add (ouA t • z)
      have hf'_d : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w))
          (ouA t • z + ouB t • w) :=
        (hf_d2_cd.differentiable one_ne_zero _).hasFDerivAt
      have hcomp := (hf'_d.comp w haff_d).clm_apply (hasFDerivAt_const v w)
      refine hcomp.fderiv.trans ?_
      ext u; simp [ContinuousLinearMap.flip_apply]
    have hΦ_sub : HasSubgaussianBound Φ := by
      obtain ⟨C, c, hC, hc0, hc, hbd⟩ := hasSubgaussianBound_fixed_z_shift hf_sub1 t ht z
      refine ⟨C * ‖v‖, c, by positivity, hc0, hc, fun w ↦ ?_⟩
      rw [Real.norm_eq_abs]
      exact ((fderiv ℝ f _).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hbd w) (norm_nonneg _)) |>.trans_eq (by ring)
    have hΦ'_sub : HasSubgaussianBound (fderiv ℝ Φ) := by
      obtain ⟨C, c, hC, hc0, hc, hbd⟩ := hasSubgaussianBound_fixed_z_shift hf_sub2 t ht z
      refine ⟨|ouB t| * C * ‖v‖, c, by positivity, hc0, hc, fun w ↦ ?_⟩
      rw [hΦ_fderiv w, norm_smul, Real.norm_eq_abs]
      have hflip : ‖(fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w)).flip v‖ ≤
          ‖fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w)‖ * ‖v‖ := by
        rw [ContinuousLinearMap.opNorm_le_iff (by positivity)]
        intro u
        calc ‖(fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w)).flip v u‖
            = ‖fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w) u v‖ := rfl
          _ ≤ ‖fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w) u‖ * ‖v‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w)‖ * ‖u‖) * ‖v‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ = ‖fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w)‖ * ‖v‖ * ‖u‖ := by ring
      calc |ouB t| * ‖(fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w)).flip v‖
          ≤ |ouB t| * (‖fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w)‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left hflip (abs_nonneg _)
        _ ≤ |ouB t| * ((C * Real.exp (c * ∑ k, ‖w k‖ ^ 2)) * ‖v‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hbd w) (norm_nonneg _))
              (abs_nonneg _)
        _ = _ := by ring
    refine ⟨hΦ_cd, hΦ_sub, hΦ'_sub, fun w ↦ ?_⟩
    rw [hΦ_fderiv w, smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
  have hstein_re (j : Fin n) :
      ∫ w : Fin n → ℂ, (w j).re * fderiv ℝ f (ouA t • z + ouB t • w) (coordBasis n j)
        ∂(stdComplexGaussian n) =
      2⁻¹ * ouB t * ∫ w : Fin n → ℂ,
        fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w) (coordBasis n j) (coordBasis n j)
        ∂(stdComplexGaussian n) := by
    obtain ⟨hcd, hsub0, hsub1, hfd⟩ := hstein_dir (coordBasis n j)
    have hres := integral_re_coord_mul_eq_subgaussian hcd hsub0 hsub1 j
    rw [hres, integral_congr_ae (ae_of_all _ hfd), integral_const_mul]
    ring
  have hstein_im (j : Fin n) :
      ∫ w : Fin n → ℂ, (w j).im * fderiv ℝ f (ouA t • z + ouB t • w)
          (Complex.I • coordBasis n j) ∂(stdComplexGaussian n) =
      2⁻¹ * ouB t * ∫ w : Fin n → ℂ,
        fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w)
          (Complex.I • coordBasis n j) (Complex.I • coordBasis n j)
        ∂(stdComplexGaussian n) := by
    obtain ⟨hcd, hsub0, hsub1, hfd⟩ := hstein_dir (Complex.I • coordBasis n j)
    have hres := integral_im_coord_mul_eq_subgaussian hcd hsub0 hsub1 j
    rw [hres, integral_congr_ae (ae_of_all _ hfd), integral_const_mul]
    ring
  have hw_decomp (w : Fin n → ℂ) : w = ∑ j : Fin n,
      ((w j).re • coordBasis n j + (w j).im • (Complex.I • coordBasis n j)) := by
    ext k
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, coordBasis_apply, Complex.real_smul]
    rw [Finset.sum_eq_single k]
    · simp [Complex.re_add_im]
    · intro j _ hjk; simp [Ne.symm hjk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hint_d2 (v : Fin n → ℂ) :
      Integrable (fun w : Fin n → ℂ ↦ fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w) v v)
        (stdComplexGaussian n) := by
    have h1 := integrable_section_of_hasSubgaussianBound hf''_cont hf_sub2 ht z
    exact (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp
      ((ContinuousLinearMap.apply ℝ ((Fin n → ℂ) →L[ℝ] ℝ) v).integrable_comp h1)
  have hint_d1_z :
      Integrable (fun w : Fin n → ℂ ↦ fderiv ℝ f (ouA t • z + ouB t • w) z)
        (stdComplexGaussian n) :=
    (ContinuousLinearMap.apply ℝ ℝ z).integrable_comp
      (integrable_section_of_hasSubgaussianBound hf'_cont hf_sub1 ht z)
  have hint_re_w (j : Fin n) :
      Integrable (fun w : Fin n → ℂ ↦ (w j).re * fderiv ℝ f (ouA t • z + ouB t • w)
          (coordBasis n j)) (stdComplexGaussian n) := by
    obtain ⟨_, hΦ_sub, _, _⟩ := hstein_dir (coordBasis n j)
    have hc1 : Continuous (fun w : Fin n → ℂ ↦ (w j).re) :=
      Complex.continuous_re.comp (continuous_apply j)
    have hc2 : Continuous (fun w : Fin n → ℂ ↦ fderiv ℝ f (ouA t • z + ouB t • w)
        (coordBasis n j)) :=
      (hf'_cont.comp (by fun_prop)).clm_apply continuous_const
    have hcoord_sub : HasSubgaussianBound (fun w : Fin n → ℂ ↦ (w j).re) := by
      refine hasSubgaussianBound_of_polyGrowth ⟨1, 1, zero_le_one, fun w ↦ ?_⟩
      rw [one_mul, pow_one, Real.norm_eq_abs]
      calc |(w j).re| ≤ ‖w j‖ := Complex.abs_re_le_norm (w j)
        _ ≤ ∑ k, ‖w k‖ := Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
        _ ≤ 1 + ∑ k, ‖w k‖ := by linarith
    exact integrable_mul_subgaussian_pair hc1 hc2 hcoord_sub hΦ_sub
  have hint_im_w (j : Fin n) :
      Integrable (fun w : Fin n → ℂ ↦ (w j).im * fderiv ℝ f (ouA t • z + ouB t • w)
          (Complex.I • coordBasis n j)) (stdComplexGaussian n) := by
    obtain ⟨_, hΦ_sub, _, _⟩ := hstein_dir (Complex.I • coordBasis n j)
    have hc1 : Continuous (fun w : Fin n → ℂ ↦ (w j).im) :=
      Complex.continuous_im.comp (continuous_apply j)
    have hc2 : Continuous (fun w : Fin n → ℂ ↦ fderiv ℝ f (ouA t • z + ouB t • w)
        (Complex.I • coordBasis n j)) :=
      (hf'_cont.comp (by fun_prop)).clm_apply continuous_const
    have hcoord_sub : HasSubgaussianBound (fun w : Fin n → ℂ ↦ (w j).im) := by
      refine hasSubgaussianBound_of_polyGrowth ⟨1, 1, zero_le_one, fun w ↦ ?_⟩
      rw [one_mul, pow_one, Real.norm_eq_abs]
      calc |(w j).im| ≤ ‖w j‖ := Complex.abs_im_le_norm (w j)
        _ ≤ ∑ k, ‖w k‖ := Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
        _ ≤ 1 + ∑ k, ‖w k‖ := by linarith
    exact integrable_mul_subgaussian_pair hc1 hc2 hcoord_sub hΦ_sub
  have hrhs_eq (w : Fin n → ℂ) :
      (complexOU (fun y ↦ (f y : ℂ)) (ouA t • z + ouB t • w)).re =
        4⁻¹ * ∑ j : Fin n,
          (fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w) (coordBasis n j) (coordBasis n j) +
           fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w)
             (Complex.I • coordBasis n j) (Complex.I • coordBasis n j)) -
        2⁻¹ * (ouA t * fderiv ℝ f (ouA t • z + ouB t • w) z +
          ∑ j : Fin n, ouB t *
            ((w j).re * fderiv ℝ f (ouA t • z + ouB t • w) (coordBasis n j) +
             (w j).im * fderiv ℝ f (ouA t • z + ouB t • w) (Complex.I • coordBasis n j))) := by
    rw [hOU_re_gen f hf_smooth (ouA t • z + ouB t • w)]
    congr 2
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    congr 1
    have hw_app : fderiv ℝ f (ouA t • z + ouB t • w) w =
        ∑ j : Fin n, ((w j).re * fderiv ℝ f (ouA t • z + ouB t • w) (coordBasis n j) +
          (w j).im * fderiv ℝ f (ouA t • z + ouB t • w) (Complex.I • coordBasis n j)) := by
      conv_lhs => arg 2; rw [hw_decomp w]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [hw_app, Finset.mul_sum]
  change (complexOU (fun w ↦ (Pt w : ℂ)) z).re =
    ∫ w : Fin n → ℂ, (complexOU (fun y ↦ (f y : ℂ)) (ouA t • z + ouB t • w)).re
      ∂(stdComplexGaussian n)
  rw [hOU_re_gen Pt hPt_smooth z, hPt_d1]
  simp_rw [hPt_d2, hrhs_eq]
  have hint_lap_j (j : Fin n) : Integrable
      (fun w : Fin n → ℂ ↦
        fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w) (coordBasis n j) (coordBasis n j) +
        fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w)
          (Complex.I • coordBasis n j) (Complex.I • coordBasis n j))
      (stdComplexGaussian n) :=
    (hint_d2 (coordBasis n j)).add (hint_d2 (Complex.I • coordBasis n j))
  have hint_lap : Integrable
      (fun w : Fin n → ℂ ↦ 4⁻¹ * ∑ j : Fin n,
        (fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w) (coordBasis n j) (coordBasis n j) +
         fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w)
           (Complex.I • coordBasis n j) (Complex.I • coordBasis n j)))
      (stdComplexGaussian n) :=
    (integrable_finsetSum Finset.univ fun j _ ↦ hint_lap_j j).const_mul _
  have hint_w_term (j : Fin n) : Integrable
      (fun w : Fin n → ℂ ↦ ouB t *
        ((w j).re * fderiv ℝ f (ouA t • z + ouB t • w) (coordBasis n j) +
         (w j).im * fderiv ℝ f (ouA t • z + ouB t • w) (Complex.I • coordBasis n j)))
      (stdComplexGaussian n) :=
    ((hint_re_w j).add (hint_im_w j)).const_mul _
  have hint_drift : Integrable
      (fun w : Fin n → ℂ ↦ 2⁻¹ * (ouA t * fderiv ℝ f (ouA t • z + ouB t • w) z +
        ∑ j : Fin n, ouB t *
          ((w j).re * fderiv ℝ f (ouA t • z + ouB t • w) (coordBasis n j) +
           (w j).im * fderiv ℝ f (ouA t • z + ouB t • w) (Complex.I • coordBasis n j))))
      (stdComplexGaussian n) :=
    ((hint_d1_z.const_mul _).add
      (integrable_finsetSum Finset.univ fun j _ ↦ hint_w_term j)).const_mul _
  rw [integral_sub hint_lap hint_drift, integral_const_mul,
    integral_finsetSum Finset.univ fun j _ ↦ hint_lap_j j, integral_const_mul,
    integral_add (hint_d1_z.const_mul _)
      (integrable_finsetSum Finset.univ fun j _ ↦ hint_w_term j),
    integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hint_w_term j]
  simp_rw [integral_add (hint_d2 _) (hint_d2 _), integral_const_mul,
    integral_add (hint_re_w _) (hint_im_w _), hstein_re, hstein_im]
  have hAB : 1 - ouB t ^ 2 = ouA t ^ 2 := by
    have := ouA_sq_add_ouB_sq ht
    linarith
  let S := ∑ j : Fin n,
    (∫ w, fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w) (coordBasis n j) (coordBasis n j)
        ∂(stdComplexGaussian n) +
      ∫ w, fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w)
          (Complex.I • coordBasis n j) (Complex.I • coordBasis n j)
        ∂(stdComplexGaussian n))
  have h1 : ∑ j : Fin n, ouB t *
      (2⁻¹ * ouB t * ∫ w, fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w)
          (coordBasis n j) (coordBasis n j) ∂(stdComplexGaussian n) +
        2⁻¹ * ouB t * ∫ w, fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w)
          (Complex.I • coordBasis n j) (Complex.I • coordBasis n j)
          ∂(stdComplexGaussian n)) = (2⁻¹ * ouB t ^ 2) * S := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ j : Fin n,
      (ouA t ^ 2 * ∫ w, fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w)
          (coordBasis n j) (coordBasis n j) ∂(stdComplexGaussian n) +
        ouA t ^ 2 * ∫ w, fderiv ℝ (fderiv ℝ f) (ouA t • z + ouB t • w)
          (Complex.I • coordBasis n j) (Complex.I • coordBasis n j) ∂(stdComplexGaussian n)) =
      ouA t ^ 2 * S := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, h2]
  linear_combination -(4⁻¹ * S) * hAB

private lemma contDiff_complexOU_ofReal_re {f : (Fin n → ℂ) → ℝ}
    (hf_smooth : ContDiff ℝ ∞ f)
    (hf_sub : ∀ k : ℕ, HasSubgaussianBound (iteratedFDeriv ℝ k f)) :
    ContDiff ℝ ∞ (fun z ↦ (complexOU (fun w ↦ (f w : ℂ)) z).re) ∧
      ∀ k : ℕ, HasSubgaussianBound (iteratedFDeriv ℝ k
        (fun z ↦ (complexOU (fun w ↦ (f w : ℂ)) z).re)) := by
  let Lf : (Fin n → ℂ) → ℝ := fun z ↦ (complexOU (fun w ↦ (f w : ℂ)) z).re
  have hLf_eq : Lf = fun z ↦ (4 : ℝ)⁻¹ * (∑ j : Fin n,
      (fderiv ℝ (fderiv ℝ f) z (coordBasis n j) (coordBasis n j) +
       fderiv ℝ (fderiv ℝ f) z (Complex.I • coordBasis n j) (Complex.I • coordBasis n j))) -
      (2 : ℝ)⁻¹ * fderiv ℝ f z z := by
    ext z
    dsimp [Lf]
    rw [complexOU_ofReal_eq (hf_smooth.of_le (by simp)) z, Complex.ofReal_re]
  have hd1 : ContDiff ℝ ∞ (fderiv ℝ f) := hf_smooth.fderiv_right (by simp)
  have hd2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ f)) := hd1.fderiv_right (by simp)
  have hsmooth : ContDiff ℝ ∞ Lf := by
    rw [hLf_eq]
    refine (contDiff_const.mul (ContDiff.sum fun j _ ↦
      ((hd2.clm_apply contDiff_const).clm_apply contDiff_const).add
      ((hd2.clm_apply contDiff_const).clm_apply contDiff_const))).sub
      (contDiff_const.mul (hd1.clm_apply contDiff_id))
  refine ⟨hsmooth, ?_⟩
  intro k
  change HasSubgaussianBound (iteratedFDeriv ℝ k Lf)
  rw [hLf_eq]
  have hsub_d1 (m : ℕ) : HasSubgaussianBound (iteratedFDeriv ℝ m (fderiv ℝ f)) :=
    (hf_sub (m + 1)).mono fun _ ↦ norm_iteratedFDeriv_fderiv.le
  have hsub_d2 (m : ℕ) : HasSubgaussianBound (iteratedFDeriv ℝ m (fderiv ℝ (fderiv ℝ f))) :=
    (hsub_d1 (m + 1)).mono fun _ ↦ norm_iteratedFDeriv_fderiv.le
  have hsub_d2_dir (v : Fin n → ℂ) (m : ℕ) :
      HasSubgaussianBound (iteratedFDeriv ℝ m (fun z ↦ fderiv ℝ (fderiv ℝ f) z v v)) := by
    let L : ((Fin n → ℂ) →L[ℝ] ((Fin n → ℂ) →L[ℝ] ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ v).comp
        (ContinuousLinearMap.apply ℝ ((Fin n → ℂ) →L[ℝ] ℝ) v)
    have hit (z : Fin n → ℂ) : iteratedFDeriv ℝ m (L ∘ fderiv ℝ (fderiv ℝ f)) z =
        L.compContinuousMultilinearMap (iteratedFDeriv ℝ m (fderiv ℝ (fderiv ℝ f)) z) :=
      L.iteratedFDeriv_comp_left (hd2.contDiffAt (x := z)) (by simp)
    refine ((hsub_d2 m).const_smul ‖L‖).mono fun z ↦ ?_
    change ‖iteratedFDeriv ℝ m (L ∘ fderiv ℝ (fderiv ℝ f)) z‖ ≤ _
    rw [hit z, norm_smul, Real.norm_of_nonneg (norm_nonneg L)]
    exact L.norm_compContinuousMultilinearMap_le _
  have hsub_lap : HasSubgaussianBound (iteratedFDeriv ℝ k
      (fun z ↦ (4 : ℝ)⁻¹ * (∑ j : Fin n,
        (fderiv ℝ (fderiv ℝ f) z (coordBasis n j) (coordBasis n j) +
         fderiv ℝ (fderiv ℝ f) z
           (Complex.I • coordBasis n j) (Complex.I • coordBasis n j))))) := by
    let term (j : Fin n) : (Fin n → ℂ) → ℝ := fun y ↦
      fderiv ℝ (fderiv ℝ f) y (coordBasis n j) (coordBasis n j) +
        fderiv ℝ (fderiv ℝ f) y (Complex.I • coordBasis n j) (Complex.I • coordBasis n j)
    have hcd_j (z : Fin n → ℂ) (j : Fin n) : ContDiffAt ℝ k (term j) z :=
      ((((hd2.clm_apply contDiff_const).clm_apply contDiff_const).add
        ((hd2.clm_apply contDiff_const).clm_apply contDiff_const)).of_le (by simp)).contDiffAt
    have hsum_it (z : Fin n → ℂ) :
        iteratedFDeriv ℝ k (fun y ↦ (4 : ℝ)⁻¹ * ∑ j : Fin n, term j y) z =
        (4 : ℝ)⁻¹ • ∑ j : Fin n,
          (iteratedFDeriv ℝ k
              (fun y ↦ fderiv ℝ (fderiv ℝ f) y (coordBasis n j) (coordBasis n j)) z +
           iteratedFDeriv ℝ k (fun y ↦ fderiv ℝ (fderiv ℝ f) y
             (Complex.I • coordBasis n j) (Complex.I • coordBasis n j)) z) := by
      have hcd_sum : ContDiffAt ℝ k (fun y ↦ ∑ j : Fin n, term j y) z :=
        ContDiffAt.sum fun j _ ↦ hcd_j z j
      change iteratedFDeriv ℝ k ((4 : ℝ)⁻¹ • fun y ↦ ∑ j : Fin n, term j y) z = _
      rw [iteratedFDeriv_const_smul_apply hcd_sum]
      congr 1
      rw [iteratedFDeriv_fun_sum_apply (u := Finset.univ) (fun j _ ↦ hcd_j z j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change iteratedFDeriv ℝ k
        ((fun y ↦ fderiv ℝ (fderiv ℝ f) y (coordBasis n j) (coordBasis n j)) +
         (fun y ↦ fderiv ℝ (fderiv ℝ f) y
           (Complex.I • coordBasis n j) (Complex.I • coordBasis n j))) z = _
      exact iteratedFDeriv_add_apply
        ((((hd2.clm_apply contDiff_const).clm_apply contDiff_const).of_le (by simp)).contDiffAt)
        ((((hd2.clm_apply contDiff_const).clm_apply contDiff_const).of_le (by simp)).contDiffAt)
    have hsum_sub : HasSubgaussianBound (fun z ↦ ∑ j : Fin n,
        (iteratedFDeriv ℝ k
            (fun y ↦ fderiv ℝ (fderiv ℝ f) y (coordBasis n j) (coordBasis n j)) z +
         iteratedFDeriv ℝ k (fun y ↦ fderiv ℝ (fderiv ℝ f) y
           (Complex.I • coordBasis n j) (Complex.I • coordBasis n j)) z)) := by
      clear hsum_it
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simpa using hasSubgaussianBound_const (0 : (Fin n → ℂ) [×k]→L[ℝ] ℝ)
      | @insert a s has ih =>
        simp_rw [Finset.sum_insert has]
        exact ((hsub_d2_dir (coordBasis n a) k).add
          (hsub_d2_dir (Complex.I • coordBasis n a) k)).add ih
    exact (hsum_sub.const_smul (4 : ℝ)⁻¹).mono fun z ↦ by rw [hsum_it z]
  have hsub_drift : HasSubgaussianBound (iteratedFDeriv ℝ k
      (fun z ↦ (2 : ℝ)⁻¹ * fderiv ℝ f z z)) := by
    have hleib (z : Fin n → ℂ) : ‖iteratedFDeriv ℝ k (fun y ↦ fderiv ℝ f y y) z‖ ≤
        ∑ i ∈ Finset.range (k + 1), ↑(k.choose i) * ‖iteratedFDeriv ℝ i (fderiv ℝ f) z‖ *
          ‖iteratedFDeriv ℝ (k - i) id z‖ :=
      norm_iteratedFDeriv_clm_apply hd1 contDiff_id z (by simp)
    have hterm_sub (i : ℕ) : HasSubgaussianBound (fun z ↦
        (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fderiv ℝ f) z‖ *
          ‖iteratedFDeriv ℝ (k - i) id z‖) := by
      obtain ⟨C1, c1, hC1, hc10, hc1, hb1⟩ := hsub_d1 i
      rcases eq_or_ne (k - i) 0 with hk0 | hk0
      · obtain ⟨C', c', hC', hc'0, hc', hbd'⟩ :=
          hasSubgaussianBound_norm_mul_poly (hsub_d1 i) 1
        refine ⟨(k.choose i : ℝ) * C', c', by positivity, hc'0, hc', fun z ↦ ?_⟩
        dsimp only
        rw [Real.norm_of_nonneg (by positivity), hk0, norm_iteratedFDeriv_zero, id_eq]
        have hnz : ‖z‖ ≤ 1 + ∑ j : Fin n, ‖z j‖ := by
          have h1 : ‖z‖ ≤ ∑ j : Fin n, ‖z j‖ := by
            rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
            intro j; exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
          linarith
        have hbdz := hbd' z
        dsimp only at hbdz
        rw [Real.norm_of_nonneg (by positivity), pow_one] at hbdz
        calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fderiv ℝ f) z‖ * ‖z‖
            ≤ (k.choose i : ℝ) *
                ((1 + ∑ j, ‖z j‖) * ‖iteratedFDeriv ℝ i (fderiv ℝ f) z‖) := by
              rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              rw [mul_comm]; exact mul_le_mul_of_nonneg_right hnz (norm_nonneg _)
          _ ≤ (k.choose i : ℝ) * (C' * Real.exp (c' * ∑ j, ‖z j‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left hbdz (Nat.cast_nonneg _)
          _ = _ := by ring
      · have h0_le : ∀ z : Fin n → ℂ, ‖iteratedFDeriv ℝ (k - i) id z‖ ≤ 1 := fun z ↦ by
          let Lid := ContinuousLinearMap.id ℝ (Fin n → ℂ)
          change ‖iteratedFDeriv ℝ (k - i) (⇑Lid) z‖ ≤ 1
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
          rw [hm]
          rcases m with _ | m
          · rw [norm_iteratedFDeriv_one, Lid.fderiv]; exact ContinuousLinearMap.norm_id_le
          · rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
              show fderiv ℝ (⇑Lid) = fun _ ↦ Lid from funext fun _ ↦ Lid.fderiv,
              iteratedFDeriv_succ_const]
            simp
        refine ⟨(k.choose i : ℝ) * C1, c1, by positivity, hc10, hc1, fun z ↦ ?_⟩
        dsimp only
        rw [Real.norm_of_nonneg (by positivity)]
        calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fderiv ℝ f) z‖ *
              ‖iteratedFDeriv ℝ (k - i) id z‖
            ≤ (k.choose i : ℝ) * (C1 * Real.exp (c1 * ∑ j, ‖z j‖ ^ 2)) * 1 := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left (hb1 z) (Nat.cast_nonneg _))
                (h0_le z) (norm_nonneg _) (by positivity)
          _ = _ := by ring
    have hsum_term_sub : HasSubgaussianBound (fun z ↦ ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fderiv ℝ f) z‖ *
          ‖iteratedFDeriv ℝ (k - i) id z‖) := by
      clear hleib
      induction (Finset.range (k + 1)) using Finset.induction_on with
      | empty => simpa using hasSubgaussianBound_const (0 : ℝ)
      | @insert a s has ih =>
        simp_rw [Finset.sum_insert has]
        exact (hterm_sub a).add ih
    have heq_it (z : Fin n → ℂ) :
        iteratedFDeriv ℝ k (fun y ↦ (2 : ℝ)⁻¹ * fderiv ℝ f y y) z =
          (2 : ℝ)⁻¹ • iteratedFDeriv ℝ k (fun y ↦ fderiv ℝ f y y) z := by
      change iteratedFDeriv ℝ k ((2 : ℝ)⁻¹ • fun y ↦ fderiv ℝ f y y) z = _
      exact iteratedFDeriv_const_smul_apply
        (((hd1.clm_apply contDiff_id).of_le (by simp)).contDiffAt (x := z))
    refine (hsum_term_sub.const_smul (2 : ℝ)⁻¹).mono fun z ↦ ?_
    rw [heq_it z, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    exact mul_le_mul_of_nonneg_left (hleib z) (by positivity)
  have hsub_diff (z : Fin n → ℂ) :
      iteratedFDeriv ℝ k (fun z ↦
        (4 : ℝ)⁻¹ * (∑ j : Fin n,
          (fderiv ℝ (fderiv ℝ f) z (coordBasis n j) (coordBasis n j) +
           fderiv ℝ (fderiv ℝ f) z
             (Complex.I • coordBasis n j) (Complex.I • coordBasis n j))) -
        (2 : ℝ)⁻¹ * fderiv ℝ f z z) z =
      iteratedFDeriv ℝ k (fun z ↦
        (4 : ℝ)⁻¹ * (∑ j : Fin n,
          (fderiv ℝ (fderiv ℝ f) z (coordBasis n j) (coordBasis n j) +
           fderiv ℝ (fderiv ℝ f) z
             (Complex.I • coordBasis n j) (Complex.I • coordBasis n j)))) z -
      iteratedFDeriv ℝ k (fun z ↦ (2 : ℝ)⁻¹ * fderiv ℝ f z z) z := by
    have hc1 : ContDiffAt ℝ k (fun z ↦ (4 : ℝ)⁻¹ * (∑ j : Fin n,
        (fderiv ℝ (fderiv ℝ f) z (coordBasis n j) (coordBasis n j) +
         fderiv ℝ (fderiv ℝ f) z
           (Complex.I • coordBasis n j) (Complex.I • coordBasis n j)))) z :=
      ((contDiff_const.mul (ContDiff.sum fun j _ ↦
        ((hd2.clm_apply contDiff_const).clm_apply contDiff_const).add
        ((hd2.clm_apply contDiff_const).clm_apply contDiff_const))).of_le (by simp)).contDiffAt
    have hc2 : ContDiffAt ℝ k (fun z ↦ (2 : ℝ)⁻¹ * fderiv ℝ f z z) z :=
      ((contDiff_const.mul (hd1.clm_apply contDiff_id)).of_le (by simp)).contDiffAt
    exact iteratedFDeriv_sub_apply hc1 hc2
  exact (hsub_lap.add (hsub_drift.const_smul (-1))).mono fun z ↦ by
    rw [hsub_diff z, sub_eq_add_neg, ← neg_one_smul ℝ (iteratedFDeriv ℝ k _ z)]

/-- Second time derivative and complex-Hessian trace identity for $\alpha(t)$ ($t > 0$):
if $f$ is circular-symmetric,
$$\alpha''(t) = \int_{\mathbb{C}^n} \mathrm{Re}\,\mathrm{Tr}\!\left(
  D^2_{\mathbb{C}}(P_t^{\mathbb{L}} f)(z)\,D^2_{\mathbb{C}} g(z)\right) d\gamma(z).$$ -/
theorem hasDerivAt_deriv_corrAlpha_pos {f g : (Fin n → ℂ) → ℝ}
    (hf_smooth : ContDiff ℝ ∞ f) (hg_smooth : ContDiff ℝ ∞ g)
    (hf_circ : IsCircularSymmetric f)
    (hf_sub : ∀ k : ℕ, HasSubgaussianBound (iteratedFDeriv ℝ k f))
    (hg_sub : ∀ k : ℕ, HasSubgaussianBound (iteratedFDeriv ℝ k g))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv (corrAlpha f g))
      (∫ z : Fin n → ℂ,
        (complexHessian (complexOUSemigroup t f) z * complexHessian g z).trace.re
        ∂(stdComplexGaussian n)) t := by
  let Lf : (Fin n → ℂ) → ℝ := fun z ↦ (complexOU (fun w ↦ (f w : ℂ)) z).re
  obtain ⟨hLf_smooth, hLf_sub⟩ := contDiff_complexOU_ofReal_re hf_smooth hf_sub
  have hg_sub0 : HasSubgaussianBound g :=
    (hg_sub 0).mono fun y ↦ by rw [norm_iteratedFDeriv_zero]
  have hderiv_eq : ∀ s ∈ Ioi (0 : ℝ), deriv (corrAlpha f g) s = corrAlpha Lf g s := by
    intro s hs
    have h1 := (hasDerivAt_corrAlpha_pos hf_smooth hg_smooth.continuous hf_sub hg_sub0 hs).deriv
    rw [h1]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp [Lf]
    rw [complexOU_ofReal_re_comm_semigroup hf_smooth hf_sub hs.le z]
  have hcorr_Lf := hasDerivAt_corrAlpha_pos hLf_smooth hg_smooth.continuous hLf_sub hg_sub0 ht
  have hderiv_at := hcorr_Lf.congr_of_eventuallyEq
    (eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ hderiv_eq s hs)
  have htrace_eq : ∫ z : Fin n → ℂ,
      (complexOU (fun w ↦ ((complexOUSemigroup t Lf w : ℝ) : ℂ)) z).re * g z
      ∂(stdComplexGaussian n) =
      ∫ z : Fin n → ℂ,
        (complexHessian (complexOUSemigroup t f) z * complexHessian g z).trace.re
        ∂(stdComplexGaussian n) := by
    let Pt : (Fin n → ℂ) → ℝ := complexOUSemigroup t f
    have hPt_smooth : ContDiff ℝ ∞ Pt := contDiff_complexOUSemigroup hf_smooth hf_sub ht.le
    have hPt_circ : IsCircularSymmetric Pt := hf_circ.complexOUSemigroup t
    have hPt_sub : ∀ k : ℕ, HasSubgaussianBound (iteratedFDeriv ℝ k Pt) :=
      hasSubgaussianBound_iteratedFDeriv_complexOUSemigroup hf_smooth hf_sub ht.le
    have hL_comm (z : Fin n → ℂ) :
        (complexOU (fun w ↦ ((complexOUSemigroup t Lf w : ℝ) : ℂ)) z).re =
          (complexOU (fun w ↦ (complexOU (fun y ↦ (Pt y : ℂ)) w)) z).re := by
      have hcomm1 : complexOUSemigroup t Lf = fun w ↦ (complexOU (fun y ↦ (Pt y : ℂ)) w).re :=
        funext fun w ↦ (complexOU_ofReal_re_comm_semigroup hf_smooth hf_sub ht.le w).symm
      rw [hcomm1]
      have hPt_re : (fun w ↦ ((complexOU (fun y ↦ (Pt y : ℂ)) w).re : ℂ)) =
          complexOU (fun y ↦ (Pt y : ℂ)) := by
        ext w
        have him : (complexOU (fun y ↦ (Pt y : ℂ)) w).im = 0 := by
          rw [complexOU_ofReal_eq (hPt_smooth.of_le (by simp)) w, Complex.ofReal_im]
        exact Complex.ext rfl him.symm
      rw [hPt_re]
    have hL2_eq : (fun z ↦ (complexOU (fun w ↦ (complexOU (fun y ↦ (Pt y : ℂ)) w)) z).re * g z) =
        fun z ↦ (complexL (complexL (fun y ↦ (Pt y : ℂ))) z * (g z : ℂ)).re := by
      ext z
      have hPt_C : ContDiff ℝ 4 (fun y : Fin n → ℂ ↦ (Pt y : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (hPt_smooth.of_le (by simp))
      have hPt_C_circ : IsCircularSymmetric (fun y : Fin n → ℂ ↦ (Pt y : ℂ)) :=
        fun θ hθ w ↦ congrArg Complex.ofReal (hPt_circ θ hθ w)
      rw [← complexL_sq_eq_complexOU_sq_of_isCircularSymmetric hPt_C hPt_C_circ]
      simp
    simp_rw [hL_comm]
    rw [hL2_eq]
    have hcomp_ofReal (h : (Fin n → ℂ) → ℝ) (hh : ContDiff ℝ ∞ h)
        (hh_sub : ∀ m : ℕ, HasSubgaussianBound (iteratedFDeriv ℝ m h)) (m : ℕ) :
        HasSubgaussianBound (iteratedFDeriv ℝ m (fun w ↦ (h w : ℂ))) := by
      have hit (z : Fin n → ℂ) : iteratedFDeriv ℝ m (Complex.ofRealCLM ∘ h) z =
          Complex.ofRealCLM.compContinuousMultilinearMap (iteratedFDeriv ℝ m h z) :=
        Complex.ofRealCLM.iteratedFDeriv_comp_left (hh.contDiffAt (x := z)) (by simp)
      refine ((hh_sub m).const_smul ‖Complex.ofRealCLM‖).mono fun z ↦ ?_
      change ‖iteratedFDeriv ℝ m (Complex.ofRealCLM ∘ h) z‖ ≤ _
      rw [hit z, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
      exact Complex.ofRealCLM.norm_compContinuousMultilinearMap_le _
    have hPtC_cd : ContDiff ℝ 4 (fun w ↦ (Pt w : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (hPt_smooth.of_le (by simp))
    have hgC_cd : ContDiff ℝ 2 (fun w ↦ (g w : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (hg_smooth.of_le (by simp))
    have hre_int : ∫ z : Fin n → ℂ,
        (complexL (complexL (fun y ↦ (Pt y : ℂ))) z * (g z : ℂ)).re ∂(stdComplexGaussian n) =
        (∫ z : Fin n → ℂ, complexL (complexL (fun y ↦ (Pt y : ℂ))) z * (g z : ℂ)
          ∂(stdComplexGaussian n)).re := by
      have hint_c : Integrable (fun z ↦ complexL (complexL (fun y ↦ (Pt y : ℂ))) z * (g z : ℂ))
          (stdComplexGaussian n) := by
        obtain ⟨hL1_cd, hL1_sub⟩ := hasSubgaussianBound_complexL_of_ck (k := 2) hPtC_cd
          (fun m _ ↦ hcomp_ofReal Pt hPt_smooth hPt_sub m)
        obtain ⟨hL2_cd, hL2_sub⟩ := hasSubgaussianBound_complexL_of_ck (k := 0) hL1_cd hL1_sub
        have hL2_0 : HasSubgaussianBound (complexL (complexL (fun y ↦ (Pt y : ℂ)))) :=
          (hL2_sub 0 le_rfl).mono fun _ ↦ by rw [norm_iteratedFDeriv_zero]
        exact integrable_mul_subgaussian_pair hL2_cd.continuous hgC_cd.continuous hL2_0
          (hcomp_ofReal g hg_smooth hg_sub 0 |>.mono fun _ ↦ by rw [norm_iteratedFDeriv_zero])
      exact Complex.reCLM.integral_comp_comm hint_c
    have hre_tr : ∫ z : Fin n → ℂ, (complexHessian Pt z * complexHessian g z).trace.re
        ∂(stdComplexGaussian n) =
        (∫ z : Fin n → ℂ, (complexHessian Pt z * complexHessian g z).trace
          ∂(stdComplexGaussian n)).re := by
      have hint_tr : Integrable (fun z ↦ (complexHessian Pt z * complexHessian g z).trace)
          (stdComplexGaussian n) := by
        rw [show (fun z ↦ (complexHessian Pt z * complexHessian g z).trace) =
            fun z ↦ ∑ j : Fin n, ∑ k : Fin n,
              mixedWirtinger (fun w ↦ (Pt w : ℂ)) j k z *
                mixedWirtinger (fun w ↦ (g w : ℂ)) k j z from
          funext fun z ↦ (sum_mul_eq_trace_mul (complexHessian Pt z) (complexHessian g z)).symm]
        refine integrable_finsetSum Finset.univ fun j _ ↦
          integrable_finsetSum Finset.univ fun k _ ↦ ?_
        have hm1 := hasSubgaussianBound_mixedWirtinger_of_ck (k := 0)
          (hPtC_cd.of_le (by norm_num))
          (fun m _ ↦ hcomp_ofReal Pt hPt_smooth hPt_sub m) j k
        have hm2 := hasSubgaussianBound_mixedWirtinger_of_ck (k := 0) hgC_cd
          (fun m _ ↦ hcomp_ofReal g hg_smooth hg_sub m) k j
        exact integrable_mul_subgaussian_pair hm1.1.continuous hm2.1.continuous
          ((hm1.2 0 le_rfl).mono fun _ ↦ by rw [norm_iteratedFDeriv_zero])
          ((hm2.2 0 le_rfl).mono fun _ ↦ by rw [norm_iteratedFDeriv_zero])
      exact Complex.reCLM.integral_comp_comm hint_tr
    rw [hre_int, hre_tr, integral_complexL_sq_mul_eq_integral_trace_subgaussian
      hPt_smooth hg_smooth hPt_circ hPt_sub hg_sub]
  rwa [htrace_eq] at hderiv_at

/-- Nonnegativity of $\alpha''(t)$ for $t > 0$ when $f, g$ are smooth plurisubharmonic with
sub-Gaussian derivatives and $f$ is circular-symmetric. -/
theorem deriv2_corrAlpha_nonneg {f g : (Fin n → ℂ) → ℝ}
    (hf_smooth : ContDiff ℝ ∞ f) (hg_smooth : ContDiff ℝ ∞ g)
    (hf_psh : Complex.IsPlurisubharmonicOn (fun z ↦ (f z : EReal)) Set.univ)
    (hg_psh : Complex.IsPlurisubharmonicOn (fun z ↦ (g z : EReal)) Set.univ)
    (hf_sub : ∀ k : ℕ, HasSubgaussianBound (iteratedFDeriv ℝ k f))
    {t : ℝ} (ht : 0 < t) :
    0 ≤ ∫ z : Fin n → ℂ,
      (complexHessian (complexOUSemigroup t f) z * complexHessian g z).trace.re
      ∂(stdComplexGaussian n) := by
  have hPt_psh :
      Complex.IsPlurisubharmonicOn (fun z ↦ ((complexOUSemigroup t f z : ℝ) : EReal)) Set.univ :=
    isPlurisubharmonicOn_complexOUSemigroup hf_smooth hf_psh hf_sub ht.le
  have hPt_smooth : ContDiff ℝ ∞ (complexOUSemigroup t f) :=
    contDiff_complexOUSemigroup hf_smooth hf_sub ht.le
  refine integral_nonneg fun z ↦ ?_
  simp only [Pi.zero_apply]
  have hA : (complexHessian (complexOUSemigroup t f) z).PosSemidef :=
    (isPlurisubharmonicOn_iff_forall_posSemidef_complexHessian
      (hPt_smooth.of_le (by simp))).1 hPt_psh z
  have hB : (complexHessian g z).PosSemidef :=
    (isPlurisubharmonicOn_iff_forall_posSemidef_complexHessian
      (hg_smooth.of_le (by simp))).1 hg_psh z
  exact nonneg_re_trace_mul_of_posSemidef hA hB

/-- Convexity of $\alpha(t)$ on $[0, \infty)$. -/
theorem convexOn_corrAlpha {f g : (Fin n → ℂ) → ℝ}
    (hf_smooth : ContDiff ℝ ∞ f) (hg_smooth : ContDiff ℝ ∞ g)
    (hf_psh : Complex.IsPlurisubharmonicOn (fun z ↦ (f z : EReal)) Set.univ)
    (hg_psh : Complex.IsPlurisubharmonicOn (fun z ↦ (g z : EReal)) Set.univ)
    (hf_circ : IsCircularSymmetric f)
    (hf_sub : ∀ k : ℕ, HasSubgaussianBound (iteratedFDeriv ℝ k f))
    (hg_sub : ∀ k : ℕ, HasSubgaussianBound (iteratedFDeriv ℝ k g)) :
    ConvexOn ℝ (Ici (0 : ℝ)) (corrAlpha f g) := by
  have hg_sub0 : HasSubgaussianBound g :=
    (hg_sub 0).mono fun y ↦ by rw [norm_iteratedFDeriv_zero]
  refine convexOn_of_deriv2_nonneg (convex_Ici (0 : ℝ))
    (continuousOn_corrAlpha hf_smooth hg_smooth.continuous hf_sub hg_sub0) ?_ ?_ ?_
  · intro t ht
    rw [interior_Ici, mem_Ioi] at ht
    exact (hasDerivAt_corrAlpha_pos hf_smooth hg_smooth.continuous hf_sub hg_sub0
      ht).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ici, mem_Ioi] at ht
    exact (hasDerivAt_deriv_corrAlpha_pos hf_smooth hg_smooth hf_circ hf_sub hg_sub
      ht).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ici, mem_Ioi] at ht
    rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply,
      (hasDerivAt_deriv_corrAlpha_pos hf_smooth hg_smooth hf_circ hf_sub hg_sub ht).deriv]
    exact deriv2_corrAlpha_nonneg hf_smooth hg_smooth hf_psh hg_psh hf_sub ht

/-- Asymptotic decorrelation limit:
$$\lim_{t \to \infty} \alpha(t) = \left(\int f\,d\gamma\right)\left(\int g\,d\gamma\right).$$ -/
theorem tendsto_corrAlpha_atTop {f g : (Fin n → ℂ) → ℝ}
    (hf_smooth : ContDiff ℝ ∞ f) (hg_cont : Continuous g)
    (hf_sub : ∀ k : ℕ, HasSubgaussianBound (iteratedFDeriv ℝ k f))
    (hg_sub : HasSubgaussianBound g) :
    Tendsto (corrAlpha f g) atTop
      (𝓝 ((∫ z : Fin n → ℂ, f z ∂(stdComplexGaussian n)) *
        (∫ z : Fin n → ℂ, g z ∂(stdComplexGaussian n)))) := by
  have hf_sub0 : HasSubgaussianBound f :=
    (hf_sub 0).mono fun y ↦ by rw [norm_iteratedFDeriv_zero]
  obtain ⟨C, c, hC, hc0, hc, hfb⟩ := id hf_sub0
  let c₁ : ℝ := 2 * c * Real.exp (-1)
  let c₂ : ℝ := 2 * c
  have hc₂_lt : c₂ < 1 := by dsimp [c₂]; linarith
  have hexp_neg1_lt : Real.exp (-1) < 1 / 2 := by
    have h1 : (2 : ℝ) < Real.exp 1 := by
      have hd := Real.exp_one_gt_d9
      linarith
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by norm_num : (0 : ℝ) < 2) h1
  have hc₁_lt : c₁ < 1 / 2 := by
    dsimp [c₁]
    have h2c_le : 2 * c ≤ 1 := by linarith
    have hexp_nn : 0 ≤ Real.exp (-1) := (Real.exp_pos (-1)).le
    calc 2 * c * Real.exp (-1) ≤ 1 * Real.exp (-1) := mul_le_mul_of_nonneg_right h2c_le hexp_nn
      _ = Real.exp (-1) := one_mul _
      _ < 1 / 2 := hexp_neg1_lt
  have hc₁0 : 0 ≤ c₁ := mul_nonneg (mul_nonneg zero_le_two hc0) (Real.exp_pos (-1)).le
  let I_w : ℝ := ∫ w : Fin n → ℂ, Real.exp (c₂ * ∑ j : Fin n, ‖w j‖ ^ 2) ∂(stdComplexGaussian n)
  have hM_w_int : Integrable (fun w : Fin n → ℂ ↦ Real.exp (c₂ * ∑ j : Fin n, ‖w j‖ ^ 2))
      (stdComplexGaussian n) := integrable_exp_mul_sum_norm_sq_std hc₂_lt
  have hPt_bound {t : ℝ} (ht : 1 ≤ t) (z : Fin n → ℂ) :
      ‖complexOUSemigroup t f z‖ ≤ (C * I_w) * Real.exp (c₁ * ∑ j : Fin n, ‖z j‖ ^ 2) := by
    have ht0 : 0 ≤ t := by linarith
    have hA2 : ouA t ^ 2 ≤ Real.exp (-1) := by
      have : ouA t ^ 2 = Real.exp (-t) := by linarith [ouA_sq_add_ouB_sq ht0, ouB_sq ht0]
      rw [this]
      exact Real.exp_le_exp.2 (by linarith)
    have hsum_dom (w : Fin n → ℂ) :
        ‖f (ouA t • z + ouB t • w)‖ ≤
          C * Real.exp (c₁ * ∑ j : Fin n, ‖z j‖ ^ 2) *
            Real.exp (c₂ * ∑ j : Fin n, ‖w j‖ ^ 2) := by
      have hsum := sum_norm_sq_linear_comb_le (ouA_pos t).le (ouB_nonneg t) z w
      have hB2 : ouB t ^ 2 ≤ 1 := by rw [ouB_sq ht0]; linarith [Real.exp_pos (-t)]
      have hsum_z : 0 ≤ ∑ j : Fin n, ‖z j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hsum_w : 0 ≤ ∑ j : Fin n, ‖w j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hpow : c * ∑ j : Fin n, ‖ouA t • z j + ouB t • w j‖ ^ 2 ≤
          c₁ * ∑ j : Fin n, ‖z j‖ ^ 2 + c₂ * ∑ j : Fin n, ‖w j‖ ^ 2 := by
        have ha_part : 2 * c * ouA t ^ 2 ≤ c₁ :=
          mul_le_mul_of_nonneg_left hA2 (by positivity)
        have hb_part : 2 * c * ouB t ^ 2 ≤ c₂ :=
          mul_le_of_le_one_right (by positivity) hB2
        calc c * ∑ j : Fin n, ‖ouA t • z j + ouB t • w j‖ ^ 2
            ≤ c * (2 * (ouA t ^ 2 * ∑ j, ‖z j‖ ^ 2 + ouB t ^ 2 * ∑ j, ‖w j‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left hsum hc0
          _ = (2 * c * ouA t ^ 2) * ∑ j, ‖z j‖ ^ 2 +
              (2 * c * ouB t ^ 2) * ∑ j, ‖w j‖ ^ 2 := by ring
          _ ≤ c₁ * ∑ j, ‖z j‖ ^ 2 + c₂ * ∑ j, ‖w j‖ ^ 2 :=
              add_le_add (mul_le_mul_of_nonneg_right ha_part hsum_z)
                (mul_le_mul_of_nonneg_right hb_part hsum_w)
      calc ‖f (ouA t • z + ouB t • w)‖
          ≤ C * Real.exp (c * ∑ j : Fin n, ‖(ouA t • z + ouB t • w) j‖ ^ 2) :=
            hfb (ouA t • z + ouB t • w)
        _ = C * Real.exp (c * ∑ j : Fin n, ‖ouA t • z j + ouB t • w j‖ ^ 2) := rfl
        _ ≤ C * Real.exp (c₁ * ∑ j, ‖z j‖ ^ 2 + c₂ * ∑ j, ‖w j‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hpow) hC
        _ = C * Real.exp (c₁ * ∑ j, ‖z j‖ ^ 2) * Real.exp (c₂ * ∑ j, ‖w j‖ ^ 2) := by
            rw [Real.exp_add]; ring
    have hf_int : Integrable (fun w ↦ f (ouA t • z + ouB t • w)) (stdComplexGaussian n) :=
      integrable_section_of_hasSubgaussianBound hf_smooth.continuous hf_sub0 ht0 z
    calc ‖complexOUSemigroup t f z‖
        ≤ ∫ w : Fin n → ℂ, ‖f (ouA t • z + ouB t • w)‖ ∂(stdComplexGaussian n) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ w : Fin n → ℂ, C * Real.exp (c₁ * ∑ j : Fin n, ‖z j‖ ^ 2) *
            Real.exp (c₂ * ∑ j : Fin n, ‖w j‖ ^ 2) ∂(stdComplexGaussian n) :=
          integral_mono hf_int.norm (hM_w_int.const_mul _) hsum_dom
      _ = (C * I_w) * Real.exp (c₁ * ∑ j : Fin n, ‖z j‖ ^ 2) := by
          rw [integral_const_mul]; dsimp [I_w]; ring
  have hPt_tendsto (z : Fin n → ℂ) :
      Tendsto (fun t : ℝ ↦ complexOUSemigroup t f z) atTop
        (𝓝 (∫ w : Fin n → ℂ, f w ∂(stdComplexGaussian n))) := by
    let bound_w : (Fin n → ℂ) → ℝ := fun w ↦
      (C * Real.exp (c₂ * ∑ j : Fin n, ‖z j‖ ^ 2)) *
        Real.exp (c₂ * ∑ j : Fin n, ‖w j‖ ^ 2)
    have hbound_w_int : Integrable bound_w (stdComplexGaussian n) :=
      hM_w_int.const_mul _
    refine tendsto_integral_filter_of_dominated_convergence bound_w ?_ ?_ hbound_w_int ?_
    · filter_upwards with t
      exact (hf_smooth.continuous.comp (by fun_prop)).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      refine ae_of_all _ fun w ↦ ?_
      have hA2 : ouA t ^ 2 ≤ 1 := by have h1 := ouA_le_one ht; nlinarith [ouA_pos t]
      have hB2 : ouB t ^ 2 ≤ 1 := by rw [ouB_sq ht]; linarith [Real.exp_pos (-t)]
      have hsum := sum_norm_sq_linear_comb_le (ouA_pos t).le (ouB_nonneg t) z w
      have hpow : c * ∑ j : Fin n, ‖ouA t • z j + ouB t • w j‖ ^ 2 ≤
          c₂ * ∑ j : Fin n, ‖z j‖ ^ 2 + c₂ * ∑ j : Fin n, ‖w j‖ ^ 2 := by
        have hsum_z : 0 ≤ ∑ j : Fin n, ‖z j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hsum_w : 0 ≤ ∑ j : Fin n, ‖w j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have ha_part : 2 * c * ouA t ^ 2 ≤ c₂ := mul_le_of_le_one_right (by positivity) hA2
        have hb_part : 2 * c * ouB t ^ 2 ≤ c₂ := mul_le_of_le_one_right (by positivity) hB2
        calc c * ∑ j : Fin n, ‖ouA t • z j + ouB t • w j‖ ^ 2
            ≤ c * (2 * (ouA t ^ 2 * ∑ j, ‖z j‖ ^ 2 + ouB t ^ 2 * ∑ j, ‖w j‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left hsum hc0
          _ = (2 * c * ouA t ^ 2) * ∑ j, ‖z j‖ ^ 2 +
              (2 * c * ouB t ^ 2) * ∑ j, ‖w j‖ ^ 2 := by ring
          _ ≤ c₂ * ∑ j, ‖z j‖ ^ 2 + c₂ * ∑ j, ‖w j‖ ^ 2 :=
              add_le_add (mul_le_mul_of_nonneg_right ha_part hsum_z)
                (mul_le_mul_of_nonneg_right hb_part hsum_w)
      calc ‖f (ouA t • z + ouB t • w)‖
          ≤ C * Real.exp (c * ∑ j : Fin n, ‖(ouA t • z + ouB t • w) j‖ ^ 2) :=
            hfb (ouA t • z + ouB t • w)
        _ ≤ C * Real.exp (c₂ * ∑ j, ‖z j‖ ^ 2 + c₂ * ∑ j, ‖w j‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hpow) hC
        _ = bound_w w := by dsimp [bound_w]; rw [Real.exp_add]; ring
    · refine ae_of_all _ fun w ↦ ?_
      have harg : Tendsto (fun t : ℝ ↦ ouA t • z + ouB t • w) atTop (𝓝 w) := by
        have h1 : Tendsto (fun t : ℝ ↦ ouA t • z) atTop (𝓝 0) := by
          simpa using tendsto_ouA_atTop.smul_const z
        have h2 : Tendsto (fun t : ℝ ↦ ouB t • w) atTop (𝓝 w) := by
          simpa using tendsto_ouB_atTop.smul_const w
        simpa using h1.add h2
      exact hf_smooth.continuous.continuousAt.tendsto.comp harg
  let dom_u : (Fin n → ℂ) → ℝ := fun z ↦ (C * I_w) * Real.exp (c₁ * ∑ j : Fin n, ‖z j‖ ^ 2)
  have hI_w_nn : 0 ≤ I_w := integral_nonneg fun _ ↦ Real.exp_nonneg _
  have hdom_sub : HasSubgaussianBound dom_u :=
    hasSubgaussianBound_exp_rate (n := n) (mul_nonneg hC hI_w_nn) hc₁0 hc₁_lt
  let bound_z : (Fin n → ℂ) → ℝ := fun z ↦ dom_u z * ‖g z‖
  have hbound_z_int : Integrable bound_z (stdComplexGaussian n) := by
    have h1 := hdom_sub.integrable_pow_mul_norm_mul 0
      (by fun_prop : Continuous dom_u).aestronglyMeasurable
      hg_cont.aestronglyMeasurable hg_sub
    refine h1.congr (ae_of_all _ fun z ↦ ?_)
    dsimp [bound_z, dom_u]
    simp only [pow_zero, one_mul,
      abs_of_nonneg (mul_nonneg (mul_nonneg hC hI_w_nn) (Real.exp_nonneg _))]
  have hgoal : Tendsto (corrAlpha f g) atTop
      (𝓝 (∫ z : Fin n → ℂ, (∫ w : Fin n → ℂ, f w ∂(stdComplexGaussian n)) * g z
        ∂(stdComplexGaussian n))) := by
    refine tendsto_integral_filter_of_dominated_convergence bound_z ?_ ?_ hbound_z_int ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hcont_Pt := (contDiff_complexOUSemigroup hf_smooth hf_sub ht).continuous
      exact (hcont_Pt.mul hg_cont).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      refine ae_of_all _ fun z ↦ ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hPt_bound ht z) (norm_nonneg _)
    · refine ae_of_all _ fun z ↦ ?_
      exact (hPt_tendsto z).mul_const (g z)
  rwa [integral_const_mul] at hgoal

/-- Monotonicity of $\alpha(t)$ on $[0, \infty)$: since $\alpha$ is convex and has a finite limit
at $\infty$, $\alpha'(t) \le 0$ for all $t > 0$ and hence $\alpha$ is antitone on $[0, \infty)$. -/
theorem antitoneOn_corrAlpha {f g : (Fin n → ℂ) → ℝ}
    (hf_smooth : ContDiff ℝ ∞ f) (hg_smooth : ContDiff ℝ ∞ g)
    (hf_psh : Complex.IsPlurisubharmonicOn (fun z ↦ (f z : EReal)) Set.univ)
    (hg_psh : Complex.IsPlurisubharmonicOn (fun z ↦ (g z : EReal)) Set.univ)
    (hf_circ : IsCircularSymmetric f)
    (hf_sub : ∀ k : ℕ, HasSubgaussianBound (iteratedFDeriv ℝ k f))
    (hg_sub : ∀ k : ℕ, HasSubgaussianBound (iteratedFDeriv ℝ k g)) :
    AntitoneOn (corrAlpha f g) (Ici (0 : ℝ)) := by
  have hg_sub0 : HasSubgaussianBound g :=
    (hg_sub 0).mono fun y ↦ by rw [norm_iteratedFDeriv_zero]
  have hcont_on := continuousOn_corrAlpha hf_smooth hg_smooth.continuous hf_sub hg_sub0
  have hdiff_on : DifferentiableOn ℝ (corrAlpha f g) (Ioi (0 : ℝ)) := fun s hs ↦
    (hasDerivAt_corrAlpha_pos hf_smooth hg_smooth.continuous hf_sub hg_sub0
      hs).differentiableAt.differentiableWithinAt
  have hdiff2_on : DifferentiableOn ℝ (deriv (corrAlpha f g)) (Ioi (0 : ℝ)) := fun s hs ↦
    (hasDerivAt_deriv_corrAlpha_pos hf_smooth hg_smooth hf_circ hf_sub hg_sub
      hs).differentiableAt.differentiableWithinAt
  have hderiv_mono : MonotoneOn (deriv (corrAlpha f g)) (Ioi (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi (0 : ℝ)) hdiff2_on.continuousOn
      (by rwa [interior_Ioi]) ?_
    intro s hs
    rw [interior_Ioi] at hs
    rw [(hasDerivAt_deriv_corrAlpha_pos hf_smooth hg_smooth hf_circ hf_sub hg_sub hs).deriv]
    exact deriv2_corrAlpha_nonneg hf_smooth hg_smooth hf_psh hg_psh hf_sub hs
  have hlim := tendsto_corrAlpha_atTop hf_smooth hg_smooth.continuous hf_sub hg_sub0
  have hderiv_nonpos : ∀ t ∈ interior (Ici (0 : ℝ)), deriv (corrAlpha f g) t ≤ 0 := by
    intro t ht
    rw [interior_Ici, mem_Ioi] at ht
    by_contra hpos
    push Not at hpos
    let L := (∫ z : Fin n → ℂ, f z ∂(stdComplexGaussian n)) *
      (∫ z : Fin n → ℂ, g z ∂(stdComplexGaussian n))
    have hsubgrad : ∀ s : ℝ, t < s →
        corrAlpha f g t + deriv (corrAlpha f g) t * (s - t) ≤ corrAlpha f g s := by
      intro s hs
      obtain ⟨c, ⟨htc, hcs⟩, hc_eq⟩ := exists_deriv_eq_slope (corrAlpha f g) hs
        (hcont_on.mono fun u hu ↦ mem_Ici.2 (ht.le.trans hu.1))
        (hdiff_on.mono fun u hu ↦ mem_Ioi.2 (ht.trans hu.1))
      have hle_c : deriv (corrAlpha f g) t ≤ deriv (corrAlpha f g) c :=
        hderiv_mono ht (ht.trans htc) htc.le
      rw [hc_eq] at hle_c
      have hst : 0 < s - t := sub_pos.2 hs
      have hmul := (le_div_iff₀ hst).1 hle_c
      linarith
    have hev_ge : ∀ᶠ s in atTop, L + 1 ≤ corrAlpha f g s := by
      let S₀ := t + max 1 ((L + 1 - corrAlpha f g t) / deriv (corrAlpha f g) t)
      filter_upwards [eventually_ge_atTop S₀] with s hs
      have hts : t < s := by
        have : 1 ≤ max 1 ((L + 1 - corrAlpha f g t) / deriv (corrAlpha f g) t) := le_max_left _ _
        linarith
      have hle1 : L + 1 ≤ corrAlpha f g t + deriv (corrAlpha f g) t * (S₀ - t) := by
        have hmax : (L + 1 - corrAlpha f g t) / deriv (corrAlpha f g) t ≤
            max 1 ((L + 1 - corrAlpha f g t) / deriv (corrAlpha f g) t) := le_max_right _ _
        have hmul := (div_le_iff₀ hpos).1 hmax
        dsimp [S₀]
        linarith
      have hle2 : corrAlpha f g t + deriv (corrAlpha f g) t * (S₀ - t) ≤
          corrAlpha f g t + deriv (corrAlpha f g) t * (s - t) := by
        nlinarith [hpos]
      exact (hle1.trans hle2).trans (hsubgrad s hts)
    have hL_ge : L + 1 ≤ L := ge_of_tendsto hlim hev_ge
    linarith
  exact antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ)) hcont_on
    (by rwa [interior_Ici]) hderiv_nonpos

end CorrelationAlpha

/-! ### 2. Main Correlation Inequality (`psh_gaussian_correlation`) and Smooth Specialization -/

section MainTheorem

variable {n : ℕ}

/-- Smooth sub-Gaussian complex plurisubharmonic Gaussian correlation inequality: if
$f, g : \mathbb{C}^n \to \mathbb{R}$ are smooth plurisubharmonic functions whose iterated real
Fréchet derivatives of all orders satisfy `HasSubgaussianBound`, and $f$ is circular-symmetric
($f(e^{i\theta} z) = f(z)$), then
$$\left(\int f\,d\gamma\right)\left(\int g\,d\gamma\right) \le \int f g\,d\gamma.$$ -/
theorem psh_gaussian_correlation_smooth {f g : (Fin n → ℂ) → ℝ}
    (hf_smooth : ContDiff ℝ ∞ f) (hg_smooth : ContDiff ℝ ∞ g)
    (hf_psh : Complex.IsPlurisubharmonicOn (fun z ↦ (f z : EReal)) Set.univ)
    (hg_psh : Complex.IsPlurisubharmonicOn (fun z ↦ (g z : EReal)) Set.univ)
    (hf_circ : IsCircularSymmetric f)
    (hf_sub : ∀ k : ℕ, HasSubgaussianBound (iteratedFDeriv ℝ k f))
    (hg_sub : ∀ k : ℕ, HasSubgaussianBound (iteratedFDeriv ℝ k g)) :
    (∫ z : Fin n → ℂ, f z ∂(stdComplexGaussian n)) *
        (∫ z : Fin n → ℂ, g z ∂(stdComplexGaussian n)) ≤
      ∫ z : Fin n → ℂ, f z * g z ∂(stdComplexGaussian n) := by
  have hg_sub0 : HasSubgaussianBound g :=
    (hg_sub 0).mono fun y ↦ by rw [norm_iteratedFDeriv_zero]
  have hant := antitoneOn_corrAlpha hf_smooth hg_smooth hf_psh hg_psh hf_circ hf_sub hg_sub
  have hlim := tendsto_corrAlpha_atTop hf_smooth hg_smooth.continuous hf_sub hg_sub0
  have hle : ∀ t : ℝ, 0 ≤ t → corrAlpha f g t ≤ corrAlpha f g 0 :=
    fun t ht ↦ hant (le_refl (0 : ℝ)) ht ht
  have hlim_le : (∫ z : Fin n → ℂ, f z ∂(stdComplexGaussian n)) *
      (∫ z : Fin n → ℂ, g z ∂(stdComplexGaussian n)) ≤ corrAlpha f g 0 :=
    le_of_tendsto hlim (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ hle t ht)
  simpa [corrAlpha_zero] using hlim_le

/-- Complex plurisubharmonic Gaussian correlation inequality of Barthe and Cordero-Erausquin:
for any plurisubharmonic functions $f, g : \mathbb{C}^n \to [-\infty, \infty)$ with controlled
growth at infinity (`HasControlledGrowth`), if $f$ is circular-symmetric
($f(e^{i\theta} z) = f(z)$), then
$$\left(\int_{\mathbb{C}^n} f\,d\gamma\right)\left(\int_{\mathbb{C}^n} g\,d\gamma\right) \le
\int_{\mathbb{C}^n} f g\,d\gamma.$$ -/
theorem psh_gaussian_correlation {f g : (Fin n → ℂ) → EReal}
    (hf_psh : Complex.IsPlurisubharmonicOn f Set.univ)
    (hg_psh : Complex.IsPlurisubharmonicOn g Set.univ)
    (hf_circ : IsCircularSymmetric f)
    (hf_growth : HasControlledGrowth f)
    (hg_growth : HasControlledGrowth g) :
    (∫ z : Fin n → ℂ, (f z).toReal ∂(stdComplexGaussian n)) *
        (∫ z : Fin n → ℂ, (g z).toReal ∂(stdComplexGaussian n)) ≤
      ∫ z : Fin n → ℂ, (f z).toReal * (g z).toReal ∂(stdComplexGaussian n) :=
  correlation_of_smooth_psh
    (fun _ _ hu_cd hv_cd hu_psh hv_psh hu_circ hu_sub hv_sub ↦
      psh_gaussian_correlation_smooth hu_cd hv_cd hu_psh hv_psh hu_circ hu_sub hv_sub)
    hf_psh hg_psh hf_circ hf_growth hg_growth

end MainTheorem

/-! ### 3. Concrete Non-Vacuity Witness on Singular Plurisubharmonic Potentials -/

section Witness

/-- Concrete intended-domain non-vacuity witness for `psh_gaussian_correlation`:
the singular circular-symmetric plurisubharmonic function $f(z) = \log |z_0|$ and
non-circular-symmetric plurisubharmonic function $g(z) = \log |z_0 - 1|$ on $\mathbb{C}^1$
satisfy all hypotheses of `psh_gaussian_correlation`. -/
theorem psh_gaussian_correlation_log_norm_witness :
    let f : (Fin 1 → ℂ) → EReal := fun z ↦ ENNReal.log (ENNReal.ofReal ‖z 0‖)
    let g : (Fin 1 → ℂ) → EReal := fun z ↦ ENNReal.log (ENNReal.ofReal ‖z 0 - 1‖)
    Complex.IsPlurisubharmonicOn f Set.univ ∧
      Complex.IsPlurisubharmonicOn g Set.univ ∧
      IsCircularSymmetric f ∧
      HasControlledGrowth f ∧
      HasControlledGrowth g ∧
      (∫ z : Fin 1 → ℂ, (f z).toReal ∂(stdComplexGaussian 1)) *
          (∫ z : Fin 1 → ℂ, (g z).toReal ∂(stdComplexGaussian 1)) ≤
        ∫ z : Fin 1 → ℂ, (f z).toReal * (g z).toReal ∂(stdComplexGaussian 1) := by
  intro f g
  have hf_psh : Complex.IsPlurisubharmonicOn f Set.univ :=
    (isPlurisubharmonicOn_and_hasControlledGrowth_log_norm_coord (n := 1) 0).1
  have hg_psh : Complex.IsPlurisubharmonicOn g Set.univ := by
    have hdiff : DifferentiableOn ℂ (fun z : Fin 1 → ℂ ↦ z 0 - 1) Set.univ :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0).differentiable.sub
        (differentiable_const (1 : ℂ))).differentiableOn
    exact Complex.isPlurisubharmonicOn_log_ofReal_norm isOpen_univ hdiff
  have hf_circ : IsCircularSymmetric f := by
    intro θ _ z
    dsimp [f]
    have hnorm : ‖Complex.exp (θ * Complex.I)‖ = 1 := by simp [mul_comm]
    simp [hnorm]
  have hf_growth : HasControlledGrowth f :=
    (isPlurisubharmonicOn_and_hasControlledGrowth_log_norm_coord (n := 1) 0).2.2.2
  have hg_growth : HasControlledGrowth g := by
    let γ := TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)
    refine ⟨⟨1, 1 / 4, zero_le_one, by norm_num, by norm_num, fun z ↦ ?_⟩, ?_⟩
    · dsimp [g]
      rcases eq_or_ne (z 0 - 1) 0 with h0 | h0
      · simp [h0]
      · have hpos : 0 < ‖z 0 - 1‖ := norm_pos_iff.2 h0
        rw [ENNReal.log_ofReal_of_pos hpos, one_mul, EReal.coe_le_coe_iff]
        have hlog : Real.log ‖z 0 - 1‖ ≤ (1 / 4) * ‖z 0‖ ^ 2 + 1 := by
          have h1 := Real.log_le_sub_one_of_pos hpos
          have htri : ‖z 0 - 1‖ ≤ ‖z 0‖ + 1 := by
            calc ‖z 0 - 1‖ ≤ ‖z 0‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
              _ = ‖z 0‖ + 1 := by simp
          nlinarith [sq_nonneg (‖z 0‖ / 2 - 1)]
        have hsum : ∑ j : Fin 1, ‖z j‖ ^ 2 = ‖z 0‖ ^ 2 := by simp
        rw [hsum]
        have hexp := Real.add_one_le_exp ((1 / 4) * ‖z 0‖ ^ 2)
        linarith
    · let μ₁ := TauCeti.Probability.properComplexGaussianMeasure
        (fun _ : Fin 1 ↦ (1 : ℂ)) ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
      have hposdef1 : (1 : Matrix (Fin 1) (Fin 1) ℂ).PosDef := Matrix.PosDef.one
      have hposdef2 : ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).PosDef := by
        have h2_eq : ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
            (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
          ext i j; simp
        rw [h2_eq]
        exact hposdef1.smul (by norm_num : (0 : ℝ) < 2)
      have hmap : μ₁.map (fun z : Fin 1 → ℂ ↦ ‖z 0 - 1‖ ^ 2) = expMeasure (2⁻¹ : ℝ) := by
        have hm := TauCeti.Probability.map_norm_sq_sub_eval_properComplexGaussianMeasure
          (fun _ : Fin 1 ↦ (1 : ℂ)) hposdef2.posSemidef 0
        simpa [μ₁, Matrix.smul_apply] using hm
      have hlog_lp : MemLp Real.log 2 (expMeasure (2⁻¹ : ℝ)) :=
        TauCeti.Probability.memLp_log_expMeasure (by norm_num) 2
      have hmeas_sq : Measurable (fun z : Fin 1 → ℂ ↦ ‖z 0 - 1‖ ^ 2) := by fun_prop
      have hae_pos : ∀ᵐ z ∂μ₁, 0 < ‖z 0 - 1‖ ^ 2 := by
        have hae_exp : ∀ᵐ x ∂expMeasure (2⁻¹ : ℝ), 0 < x :=
          TauCeti.Probability.ae_pos_expMeasure (2⁻¹ : ℝ)
        rw [← hmap, ae_map_iff hmeas_sq.aemeasurable measurableSet_Ioi] at hae_exp
        exact hae_exp
      have hcomp_lp : MemLp (fun z : Fin 1 → ℂ ↦ (2⁻¹ : ℝ) * Real.log (‖z 0 - 1‖ ^ 2)) 2 μ₁ := by
        rw [← hmap] at hlog_lp
        exact ((memLp_map_measure_iff hlog_lp.aestronglyMeasurable
          hmeas_sq.aemeasurable).1 hlog_lp).const_mul (2⁻¹ : ℝ)
      have hlt := hcomp_lp.eLpNorm_lt_top
      rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
        hcomp_lp.aestronglyMeasurable] at hlt
      simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hlt
      have hae_eq : (fun z : Fin 1 → ℂ ↦ (g z).abs ^ 2) =ᵐ[μ₁]
          fun z : Fin 1 → ℂ ↦ ‖(2⁻¹ : ℝ) * Real.log (‖z 0 - 1‖ ^ 2)‖ₑ ^ 2 := by
        filter_upwards [hae_pos] with z hz
        have hz_pos : 0 < ‖z 0 - 1‖ := by
          by_contra! hle
          have h0 : ‖z 0 - 1‖ = 0 := le_antisymm hle (norm_nonneg _)
          simp [h0] at hz
        dsimp [g]
        rw [ENNReal.log_ofReal_of_pos hz_pos, Real.log_pow, Nat.cast_ofNat]
        have hhalf : (2⁻¹ : ℝ) * (2 * Real.log ‖z 0 - 1‖) = Real.log ‖z 0 - 1‖ := by ring
        rw [hhalf, Real.eNorm_eq_ofReal_abs, EReal.abs_def]
      have hlt_μ₁ : (∫⁻ z : Fin 1 → ℂ, (g z).abs ^ 2 ∂μ₁) < ⊤ :=
        (lintegral_congr_ae hae_eq).trans_lt hlt
      have hpdf_le : ∀ z : Fin 1 → ℂ,
          TauCeti.Probability.properComplexGaussianPDF 0 (1 : Matrix (Fin 1) (Fin 1) ℂ) z ≤
            ENNReal.ofReal (2 * Real.exp 1) *
              TauCeti.Probability.properComplexGaussianPDF (fun _ : Fin 1 ↦ (1 : ℂ))
                ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) z := by
        intro z
        have hpdf1 := congrFun (TauCeti.Probability.properComplexGaussianPDF_eq_ofReal
          (0 : Fin 1 → ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ)) z
        have hpdf2 := congrFun (TauCeti.Probability.properComplexGaussianPDF_eq_ofReal
          (fun _ : Fin 1 ↦ (1 : ℂ)) ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) z
        rw [hpdf1, hpdf2, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [TauCeti.Probability.properComplexGaussianPDFReal_of_posDef 0 z hposdef1,
          TauCeti.Probability.properComplexGaussianPDFReal_of_posDef _ z hposdef2]
        have hdet2 : ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).det = 2 := by simp
        have hinv2 : ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ =
            (2⁻¹ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
          ext i j
          fin_cases i; fin_cases j
          simp
        have hquad1 : (star (z - 0) ⬝ᵥ (1 : Matrix (Fin 1) (Fin 1) ℂ)⁻¹ *ᵥ (z - 0)).re =
            ‖z 0‖ ^ 2 := by
          simp only [sub_zero, inv_one, Matrix.one_mulVec, dotProduct, Fin.sum_univ_one,
            Pi.star_apply, Complex.star_def]
          have h := congrArg Complex.re (Complex.conj_mul' (z 0))
          rwa [← Complex.ofReal_pow, Complex.ofReal_re] at h
        have hquad2 : (star (z - fun _ ↦ 1) ⬝ᵥ
            ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ *ᵥ (z - fun _ ↦ 1)).re =
            2⁻¹ * ‖z 0 - 1‖ ^ 2 := by
          rw [hinv2]
          simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Fin.sum_univ_one,
            Pi.star_apply, Pi.smul_apply, Pi.sub_apply, Complex.star_def, smul_eq_mul]
          have h := congrArg Complex.re (Complex.conj_mul' (z 0 - 1))
          rw [← Complex.ofReal_pow, Complex.ofReal_re] at h
          have hmul : (starRingEnd ℂ (z 0 - 1) * (2⁻¹ * (z 0 - 1))).re =
              2⁻¹ * (starRingEnd ℂ (z 0 - 1) * (z 0 - 1)).re := by
            calc (starRingEnd ℂ (z 0 - 1) * (2⁻¹ * (z 0 - 1))).re
                = (((2⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ (z 0 - 1) * (z 0 - 1))).re := by
                    congr 1; push_cast; ring
              _ = 2⁻¹ * (starRingEnd ℂ (z 0 - 1) * (z 0 - 1)).re := Complex.re_ofReal_mul _ _
          rw [hmul, h]
        rw [hquad1, hquad2, hdet2]
        simp only [Fintype.card_fin, Matrix.det_one, Complex.one_re,
          Complex.re_ofNat, pow_one, mul_one]
        have hineq : -‖z 0‖ ^ 2 ≤ -(2⁻¹ * ‖z 0 - 1‖ ^ 2) + 1 := by
          have htri : ‖z 0 - 1‖ ^ 2 ≤ 2 * ‖z 0‖ ^ 2 + 2 := by
            have h1 : ‖z 0 - 1‖ ≤ ‖z 0‖ + 1 := by
              calc ‖z 0 - 1‖ ≤ ‖z 0‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
                _ = ‖z 0‖ + 1 := by simp
            have hsq : ‖z 0 - 1‖ ^ 2 ≤ (‖z 0‖ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
            nlinarith [sq_nonneg (‖z 0‖ - 1)]
          linarith
        have hexp_le : Real.exp (-‖z 0‖ ^ 2) ≤
            Real.exp 1 * Real.exp (-(2⁻¹ * ‖z 0 - 1‖ ^ 2)) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by linarith)
        calc Real.exp (-‖z 0‖ ^ 2) / Real.pi
            ≤ (Real.exp 1 * Real.exp (-(2⁻¹ * ‖z 0 - 1‖ ^ 2))) / Real.pi :=
              div_le_div_of_nonneg_right hexp_le Real.pi_pos.le
          _ = 2 * Real.exp 1 * (Real.exp (-(2⁻¹ * ‖z 0 - 1‖ ^ 2)) / (Real.pi * 2)) := by
              field_simp [Real.pi_ne_zero]
      have hmeas_g : Measurable (fun z : Fin 1 → ℂ ↦ (g z).abs ^ 2) :=
        (EReal.measurable_abs.comp (measurable_of_isPlurisubharmonicOn_univ hg_psh)).pow_const 2
      have hlt_γ : (∫⁻ z : Fin 1 → ℂ, (g z).abs ^ 2 ∂γ) ≤
          ENNReal.ofReal (2 * Real.exp 1) * ∫⁻ z : Fin 1 → ℂ, (g z).abs ^ 2 ∂μ₁ := by
        dsimp [γ, μ₁]
        rw [TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity 0 hposdef1,
          TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity _ hposdef2,
          lintegral_withDensity_eq_lintegral_mul _
            (TauCeti.Probability.measurable_properComplexGaussianPDF 0 1) hmeas_g,
          lintegral_withDensity_eq_lintegral_mul _
            (TauCeti.Probability.measurable_properComplexGaussianPDF _ _) hmeas_g,
          ← lintegral_const_mul _
            ((TauCeti.Probability.measurable_properComplexGaussianPDF _ _).mul hmeas_g)]
        refine lintegral_mono fun z ↦ ?_
        dsimp only [Pi.mul_apply]
        calc TauCeti.Probability.properComplexGaussianPDF 0 1 z * (g z).abs ^ 2
            ≤ (ENNReal.ofReal (2 * Real.exp 1) *
                TauCeti.Probability.properComplexGaussianPDF (fun _ : Fin 1 ↦ (1 : ℂ))
                  ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) z) * (g z).abs ^ 2 :=
              mul_le_mul_of_nonneg_right (hpdf_le z) bot_le
          _ = _ := by ring
      exact hlt_γ.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt_μ₁)
  exact ⟨hf_psh, hg_psh, hf_circ, hf_growth, hg_growth,
    psh_gaussian_correlation hf_psh hg_psh hf_circ hf_growth hg_growth⟩

end Witness

end Papers.arxiv_2304_12970

end
