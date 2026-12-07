module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gao Huang, Song Li, Hang Xu, "Robust
   Outlier Bound Condition to Phase Retrieval with Adversarial Sparse Outliers",
   arXiv:2311.13219 (v1), https://arxiv.org/abs/2311.13219v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import PaperLib.Probability.Distributions.HermiteCovariance
public import PaperLib.Probability.EmpiricalProcess.ExpPowerOrlicz
public import PaperLib.Probability.Moments.OrliczPsiNorm
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared
public import TauCeti.Probability.Distributions.Gaussian.PDF
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Correlated Gaussian Products: Exact Densities, Moments, and Orlicz Bounds

Analytic and probabilistic theory of products of correlated standard normal random variables
$Z_\rho = X Y$ and $|Z_\rho| = |X Y|$ for $(X, Y) \sim \mathcal{N}(0, \Sigma_\rho)$ with
$\rho \in [-1, 1]$, including the full three-branch Bessel-$K_0$ / $\chi^2(1)$ density pushforward
identities (Lemmas 1 and 2), normalization and first moment, no-atoms property, and uniform
sub-exponential $\psi_1$ Orlicz bounds under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_13219.corrProdRV`, `Papers.arxiv_2311_13219.absCorrProdRV`,
  `Papers.arxiv_2311_13219.corrGaussianProdPDF`,
  `Papers.arxiv_2311_13219.absCorrGaussianProdPDF`,
  `Papers.arxiv_2311_13219.besselK_zero_eq`:
  product random variables $Z_\rho = X Y$, $|Z_\rho| = |X Y|$, their full three-branch
  Bessel-$K_0$ / $\chi^2(1)$ densities, and the $K_0$ integral specialization.
* `Papers.arxiv_2311_13219.map_corrProdRV_bivariateStdGaussian`,
  `Papers.arxiv_2311_13219.map_absCorrProdRV_bivariateStdGaussian`,
  `Papers.arxiv_2311_13219.nullSingletonClass_map_absCorrProdRV`:
  exact pushforward density theorems (Lemma 1, `Adversarial_PhaseLift.tex:359` and Lemma 2,
  `Adversarial_PhaseLift.tex:398`) and atomless law of $|Z_\rho|$ for all $\rho \in [-1, 1]$.
* `Papers.arxiv_2311_13219.integral_absCorrGaussianProdPDF_Ioi`,
  `Papers.arxiv_2311_13219.integral_mul_absCorrGaussianProdPDF_Ioi`,
  `Papers.arxiv_2311_13219.integral_mul_absCorrGaussianProdPDF_Ioi_of_nonneg`,
  `Papers.arxiv_2311_13219.integral_corrProdRV_bivariateStdGaussian`,
  `Papers.arxiv_2311_13219.integral_absCorrProdRV_bivariateStdGaussian`:
  normalization, first moment $\frac{2}{\pi}(\sqrt{1-\rho^2} + |\rho|\arcsin|\rho|)$, and
  $\mathbb{E}[Z_\rho] = \rho$.
* `Papers.arxiv_2311_13219.memOrliczPsi_one_corrProdRV`,
  `Papers.arxiv_2311_13219.psiOrliczNorm_two_id_gaussianReal_le`,
  `Papers.arxiv_2311_13219.psiOrliczNorm_one_absCorrProdRV_le_sq_psiOrliczNorm_two`,
  `Papers.arxiv_2311_13219.psiOrliczNorm_one_scaled_indicator_absCorrProdRV_le`,
  `Papers.arxiv_2311_13219.eLuxemburgNorm_expPowerYoung_one_eq_eOrliczPsiNorm`:
  sub-exponential $\psi_1$ Orlicz bounds $\||Z_\rho|\|_{\psi_1} \le \|X\|_{\psi_2}^2 \le 8/3$ and
  Luxemburg-norm bridge for Bernstein concentration.

## Source correspondence

* Section 3.1 (Lemmas 1 and 2), Lemma 3 Step 2, and Appendix A.3 of
  `arXiv:2311.13219v1`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_13219
local notation "μBiv" => bivariateStdGaussian
local notation "ePsi" => eOrliczPsiNorm
local notation "nPsi" => psiOrliczNorm

/-! ### 1. Correlated Gaussian Product Random Variables and Densities -/

/-- The correlated Gaussian product random variable $Z_\rho(x, y) = x y$ on $\mathbb{R}^2$. -/
def corrProdRV (p : ℝ × ℝ) : ℝ := p.1 * p.2
theorem corrProdRV_def (p : ℝ × ℝ) : corrProdRV p = p.1 * p.2 := by rfl
@[simp, grind =] theorem corrProdRV_apply (p : ℝ × ℝ) : corrProdRV p = p.1 * p.2 := by rfl
/-- The folded correlated Gaussian product random variable $|Z_\rho|(x, y) = |x y|$. -/
def absCorrProdRV (p : ℝ × ℝ) : ℝ := |p.1 * p.2|
theorem absCorrProdRV_def (p : ℝ × ℝ) : absCorrProdRV p = |p.1 * p.2| := by rfl
@[simp, grind =] theorem absCorrProdRV_apply (p : ℝ × ℝ) : absCorrProdRV p = |p.1 * p.2| := by rfl
theorem absCorrProdRV_eq_abs_corrProdRV (p : ℝ × ℝ) : absCorrProdRV p = |corrProdRV p| := by rfl
@[fun_prop]
theorem measurable_corrProdRV : Measurable corrProdRV := measurable_fst.mul measurable_snd
@[fun_prop] theorem measurable_absCorrProdRV : Measurable absCorrProdRV :=
  continuous_abs.measurable.comp measurable_corrProdRV

/-- Full three-branch probability density function of $Z_\rho = X Y$ (Eq. (8)):
$\chi^2(1)$ on $(0, \infty)$ for $\rho = 1$, reflected $\chi^2(1)$ on $(-\infty, 0)$ for
$\rho = -1$, and Bessel-$K_0$ density for $|\rho| < 1$. -/
def corrGaussianProdPDF (ρ z : ℝ) : ℝ :=
  if |ρ| < 1 then
    if z = 0 then 0
    else (1 / (π * sqrt (1 - ρ ^ 2))) * exp (ρ * z / (1 - ρ ^ 2)) *
      besselK 0 (|z| / (1 - ρ ^ 2))
  else if 0 < ρ then
    if 0 < z then (1 / sqrt (2 * π * z)) * exp (-z / 2) else 0
  else
    if z < 0 then (1 / sqrt (-2 * π * z)) * exp (z / 2) else 0
local notation "cPDF" => corrGaussianProdPDF

theorem corrGaussianProdPDF_def (ρ z : ℝ) : corrGaussianProdPDF ρ z =
    if |ρ| < 1 then
      if z = 0 then 0
      else (1 / (π * sqrt (1 - ρ ^ 2))) * exp (ρ * z / (1 - ρ ^ 2)) *
        besselK 0 (|z| / (1 - ρ ^ 2))
    else if 0 < ρ then
      if 0 < z then (1 / sqrt (2 * π * z)) * exp (-z / 2) else 0
    else
      if z < 0 then (1 / sqrt (-2 * π * z)) * exp (z / 2) else 0 := by rfl

@[simp, grind =] theorem corrGaussianProdPDF_zero (ρ : ℝ) : cPDF ρ 0 = 0 := by
  simp [corrGaussianProdPDF_def]

theorem corrGaussianProdPDF_of_abs_lt_one_of_ne_zero {ρ z : ℝ} (hρ : |ρ| < 1) (hz : z ≠ 0) :
    corrGaussianProdPDF ρ z = (1 / (π * sqrt (1 - ρ ^ 2))) * exp (ρ * z / (1 - ρ ^ 2)) *
      besselK 0 (|z| / (1 - ρ ^ 2)) := by
  simp [corrGaussianProdPDF_def, hρ, hz]

theorem corrGaussianProdPDF_one (z : ℝ) :
    corrGaussianProdPDF 1 z = if 0 < z then (1 / sqrt (2 * π * z)) * exp (-z / 2) else 0 := by
  simp [corrGaussianProdPDF_def]

theorem corrGaussianProdPDF_neg_one (z : ℝ) :
    corrGaussianProdPDF (-1) z = if z < 0 then (1 / sqrt (-2 * π * z)) * exp (z / 2) else 0 := by
  simp [corrGaussianProdPDF_def]

/-- Probability density function of $|Z_\rho| = |X Y|$ on $(0, \infty)$
(Eq. (9)). -/
def absCorrGaussianProdPDF (ρ z : ℝ) : ℝ :=
  if z ≤ 0 then 0
  else if |ρ| < 1 then (2 / (π * sqrt (1 - ρ ^ 2))) * cosh (ρ * z / (1 - ρ ^ 2)) *
      besselK 0 (z / (1 - ρ ^ 2))
  else (1 / sqrt (2 * π * z)) * exp (-z / 2)
local notation "aPDF" => absCorrGaussianProdPDF

theorem absCorrGaussianProdPDF_def (ρ z : ℝ) : absCorrGaussianProdPDF ρ z =
    if z ≤ 0 then 0
    else if |ρ| < 1 then
      (2 / (π * sqrt (1 - ρ ^ 2))) * cosh (ρ * z / (1 - ρ ^ 2)) *
        besselK 0 (z / (1 - ρ ^ 2))
    else
      (1 / sqrt (2 * π * z)) * exp (-z / 2) := by rfl

@[simp, grind =] theorem absCorrGaussianProdPDF_of_nonpos (ρ : ℝ) {z : ℝ} (hz : z ≤ 0) :
    aPDF ρ z = 0 := by
  rw [absCorrGaussianProdPDF_def, ite_eq_left_iff.mpr fun h ↦ (h hz).elim]

theorem absCorrGaussianProdPDF_of_pos_of_abs_lt_one {ρ z : ℝ} (hρ : |ρ| < 1) (hz : 0 < z) :
    aPDF ρ z = (2 / (π * sqrt (1 - ρ ^ 2))) * cosh (ρ * z / (1 - ρ ^ 2)) *
      besselK 0 (z / (1 - ρ ^ 2)) := by
  rw [absCorrGaussianProdPDF_def, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hz h).elim,
    ite_eq_left_iff.mpr fun h ↦ (h hρ).elim]
local notation "aPDF_lt" => absCorrGaussianProdPDF_of_pos_of_abs_lt_one

theorem absCorrGaussianProdPDF_of_pos_of_one_le_abs {ρ z : ℝ} (hρ : 1 ≤ |ρ|) (hz : 0 < z) :
    aPDF ρ z = (1 / sqrt (2 * π * z)) * exp (-z / 2) := by
  rw [absCorrGaussianProdPDF_def, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hz h).elim,
    ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hρ h).elim]
local notation "aPDF_ge" => absCorrGaussianProdPDF_of_pos_of_one_le_abs

@[simp, grind =] theorem absCorrGaussianProdPDF_neg_left (ρ z : ℝ) : aPDF (-ρ) z = aPDF ρ z := by
  simp only [absCorrGaussianProdPDF_def, abs_neg, neg_sq, neg_mul, neg_div, cosh_neg]

private lemma p_one_sub_sq {ρ : ℝ} (hρ : |ρ| < 1) : 0 < 1 - ρ ^ 2 := by
  have : ρ ^ 2 < 1 := (by rw [← sq_abs]; exact pow_lt_one₀ (abs_nonneg ρ) hρ two_ne_zero); linarith

theorem absCorrGaussianProdPDF_eq_add_corrGaussianProdPDF {ρ z : ℝ} (hz : 0 < z) :
    aPDF ρ z = cPDF ρ z + cPDF ρ (-z) := by
  by_cases hρ : |ρ| < 1
  · rw [aPDF_lt hρ hz, corrGaussianProdPDF_of_abs_lt_one_of_ne_zero hρ hz.ne',
      corrGaussianProdPDF_of_abs_lt_one_of_ne_zero hρ (neg_ne_zero.mpr hz.ne'),
      abs_of_pos hz, abs_neg, abs_of_pos hz, cosh_eq]
    have hneg : ρ * -z / (1 - ρ ^ 2) = -(ρ * z / (1 - ρ ^ 2)) := by ring
    rw [hneg]; ring
  · push Not at hρ
    rw [aPDF_ge hρ hz, corrGaussianProdPDF_def, corrGaussianProdPDF_def]
    have hnot : ¬ |ρ| < 1 := not_lt.mpr hρ
    by_cases hp : 0 < ρ
    · simp [hnot, hp, hz, not_lt.mpr (neg_lt_zero.mpr hz).le]
    · simp [hnot, hp, not_lt.mpr hz.le, neg_lt_zero.mpr hz, neg_div]

theorem corrGaussianProdPDF_pos {ρ z : ℝ} (hρ : |ρ| < 1) (hz : z ≠ 0) : 0 < cPDF ρ z := by
  have h1 : 0 < 1 - ρ ^ 2 := p_one_sub_sq hρ
  rw [corrGaussianProdPDF_of_abs_lt_one_of_ne_zero hρ hz]
  refine mul_pos (mul_pos ?_ (exp_pos _)) (besselK_pos 0 (div_pos (abs_pos.mpr hz) h1))
  exact div_pos zero_lt_one (mul_pos pi_pos (sqrt_pos.mpr h1))

theorem corrGaussianProdPDF_nonneg (ρ z : ℝ) : 0 ≤ cPDF ρ z := by
  rw [corrGaussianProdPDF_def]
  split_ifs with h1 h2 h3 h4 h5
  · exact le_rfl
  · have hs : 0 < 1 - ρ ^ 2 := p_one_sub_sq h1
    exact mul_nonneg (mul_nonneg (div_nonneg zero_le_one (mul_nonneg pi_pos.le (sqrt_nonneg _)))
      (exp_nonneg _)) (besselK_pos 0 (div_pos (abs_pos.mpr h2) hs)).le
  · positivity
  · exact le_rfl
  · positivity
  · exact le_rfl

theorem absCorrGaussianProdPDF_pos (ρ : ℝ) {z : ℝ} (hz : 0 < z) : 0 < aPDF ρ z := by
  by_cases hρ : |ρ| < 1
  · have h1 : 0 < 1 - ρ ^ 2 := p_one_sub_sq hρ; rw [aPDF_lt hρ hz]
    refine mul_pos (mul_pos ?_ (cosh_pos _)) (besselK_pos 0 (div_pos hz h1))
    exact div_pos two_pos (mul_pos pi_pos (sqrt_pos.mpr h1))
  · push Not at hρ; rw [aPDF_ge hρ hz]
    exact mul_pos (div_pos zero_lt_one (sqrt_pos.mpr (by positivity))) (exp_pos _)

theorem absCorrGaussianProdPDF_nonneg (ρ z : ℝ) : 0 ≤ aPDF ρ z := by
  rcases le_or_gt z 0 with hz | hz
  · simp [hz]
  · exact (absCorrGaussianProdPDF_pos ρ hz).le
local notation "aPDF_nn" => absCorrGaussianProdPDF_nonneg

theorem besselK_zero_eq (x : ℝ) :
    besselK 0 x = ∫ t in Ioi (0 : ℝ), exp (-x * cosh t) := by simp [besselK_def]

theorem continuousOn_corrGaussianProdPDF {ρ : ℝ} (hρ : |ρ| < 1) : ContinuousOn (cPDF ρ) {0}ᶜ := by
  have h1 : 0 < 1 - ρ ^ 2 := p_one_sub_sq hρ
  have hK : ContinuousOn (besselK 0) (Ioi 0) := (contDiffOn_besselK_Ioi 0).continuousOn
  refine ContinuousOn.congr ?_ (fun z (hz : z ≠ 0) ↦
    corrGaussianProdPDF_of_abs_lt_one_of_ne_zero hρ hz)
  refine (continuousOn_const.mul ((continuous_exp.comp
    ((continuous_const.mul continuous_id).div_const _)).continuousOn)).mul ?_
  exact hK.comp (continuous_abs.div_const (1 - ρ ^ 2)).continuousOn fun z (hz : z ≠ 0) ↦
    div_pos (abs_pos.mpr hz) h1

theorem continuousOn_absCorrGaussianProdPDF (ρ : ℝ) : ContinuousOn (aPDF ρ) (Ioi 0) := by
  by_cases hρ : |ρ| < 1
  · have h1 : 0 < 1 - ρ ^ 2 := p_one_sub_sq hρ
    have hK : ContinuousOn (besselK 0) (Ioi 0) := (contDiffOn_besselK_Ioi 0).continuousOn
    refine ContinuousOn.congr ?_ (fun z (hz : 0 < z) ↦ aPDF_lt hρ hz)
    refine (continuousOn_const.mul ((continuous_cosh.comp ((continuous_const.mul
      continuous_id).div_const _)).continuousOn)).mul ?_
    exact hK.comp (continuous_id.div_const (1 - ρ ^ 2)).continuousOn fun z (hz : 0 < z) ↦
      div_pos hz h1
  · push Not at hρ
    refine ContinuousOn.congr ?_ (fun z (hz : 0 < z) ↦ aPDF_ge hρ hz)
    refine (continuousOn_const.div ((continuous_sqrt.comp (continuous_const.mul
      continuous_id)).continuousOn) fun z (hz : 0 < z) ↦ by
        have : 0 < 2 * π * z := by positivity
        exact (sqrt_pos.mpr this).ne').mul
      (continuous_exp.comp (continuous_id.neg.div_const 2)).continuousOn

@[fun_prop] theorem measurable_corrGaussianProdPDF (ρ : ℝ) : Measurable (cPDF ρ) := by
  by_cases hρ : |ρ| < 1
  · exact (continuousOn_corrGaussianProdPDF hρ).measurable_of_countable_compl (by simp)
  · classical
    have hnot : ¬ |ρ| < 1 := hρ
    by_cases hp : 0 < ρ
    · have hcongr : cPDF ρ = (Ioi (0 : ℝ)).piecewise
          (fun z ↦ (1 / sqrt (2 * π * z)) * exp (-z / 2)) (fun _ ↦ 0) := by
        ext z; simp [corrGaussianProdPDF_def, hnot, hp, piecewise]
      rw [hcongr]
      exact Measurable.piecewise measurableSet_Ioi (by fun_prop) measurable_const
    · have hcongr : cPDF ρ = (Iio (0 : ℝ)).piecewise
          (fun z ↦ (1 / sqrt (-2 * π * z)) * exp (z / 2)) (fun _ ↦ 0) := by
        ext z; simp [corrGaussianProdPDF_def, hnot, hp, piecewise]
      rw [hcongr]
      exact Measurable.piecewise measurableSet_Iio (by fun_prop) measurable_const

@[fun_prop] theorem measurable_absCorrGaussianProdPDF (ρ : ℝ) : Measurable (aPDF ρ) := by
  classical
  have hcongr : aPDF ρ = (Ioi (0 : ℝ)).piecewise (aPDF ρ) (fun _ ↦ 0) := by
    ext z; rcases le_or_gt z 0 with hz | hz <;> simp [piecewise, hz, not_lt.mpr]
  rw [hcongr]
  exact (continuousOn_absCorrGaussianProdPDF ρ).measurable_piecewise
    continuousOn_const measurableSet_Ioi

/-! ### 2. Exact Pushforward Density Theorems (Lemmas 1 and 2) -/

private lemma chiSquaredPDFReal_one_eq {z : ℝ} (hz : 0 < z) :
    TauCeti.Probability.chiSquaredPDFReal 1 z = (1 / sqrt (2 * π * z)) * exp (-z / 2) := by
  rw [TauCeti.Probability.chiSquaredPDFReal_of_nonneg hz.le,
    show (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) by ring, Real.Gamma_one_half_eq,
    Real.rpow_neg hz.le, ← sqrt_eq_rpow, ← sqrt_eq_rpow, sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π),
    sqrt_mul two_pos.le]
  have h2 : sqrt 2 ≠ 0 := (sqrt_pos.mpr two_pos).ne'
  have hpi : sqrt π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have hz' : sqrt z ≠ 0 := (sqrt_pos.mpr hz).ne'
  field_simp [h2, hpi, hz']

private lemma gaussianPDFReal_zero_one_eq (x : ℝ) :
    gaussianPDFReal 0 1 x = (sqrt (2 * π))⁻¹ * exp (-x ^ 2 / 2) := by
  rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero, neg_div]

private lemma lintegral_mul_exp_inv_sq_eq_besselK {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u⁻¹ * exp (-(a * u ^ 2 + b / u ^ 2))) =
      ENNReal.ofReal (besselK 0 (2 * sqrt (a * b))) := by
  have hab : 0 < a * b := mul_pos ha hb
  have hsab : 0 < sqrt (a * b) := sqrt_pos.mpr hab
  have hr : 0 < sqrt (sqrt (b / a)) := sqrt_pos.mpr (sqrt_pos.mpr (div_pos hb ha))
  set c : ℝ := sqrt (sqrt (b / a))
  have hc2 : c ^ 2 = sqrt (b / a) := sq_sqrt (sqrt_nonneg _)
  have hc4 : c ^ 4 = b / a := by
    rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, hc2, sq_sqrt (div_pos hb ha).le]
  have hac2 : a * c ^ 2 = sqrt (a * b) := by
    rw [hc2, sqrt_div hb.le, sqrt_mul ha.le]
    have ha' : sqrt a ≠ 0 := (sqrt_pos.mpr ha).ne'
    have hsq : sqrt a * sqrt a = a := mul_self_sqrt ha.le
    field_simp [ha']; linarith [hsq]
  have hbc2 : b / c ^ 2 = sqrt (a * b) := by
    have hc2_pos : 0 < c ^ 2 := by positivity
    rw [div_eq_iff hc2_pos.ne', ← hac2, mul_comm (a * c ^ 2), ← mul_assoc]
    have hmul : c ^ 2 * a * c ^ 2 = a * c ^ 4 := by ring
    rw [hmul, hc4, mul_div_cancel₀ _ ha.ne']
  let φ : ℝ → ℝ := fun t ↦ c * exp (t / 2)
  have himg : φ '' univ = Ioi (0 : ℝ) := by
    ext u; simp only [mem_image, mem_univ, true_and, mem_Ioi, φ]
    refine ⟨fun ⟨t, ht⟩ ↦ ht ▸ mul_pos hr (exp_pos _), fun hu ↦ ?_⟩
    refine ⟨2 * log (u / c), ?_⟩
    rw [mul_div_cancel_left₀ _ two_ne_zero, exp_log (div_pos hu hr), mul_div_cancel₀ _ hr.ne']
  have hderiv : ∀ t ∈ (univ : Set ℝ), HasDerivWithinAt φ (φ t / 2) univ t := fun t _ ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ c * exp (s / 2)) (c * (exp (t / 2) * (1 / 2))) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) t := by
        simpa using (hasDerivAt_id t).div_const 2
      exact (h1.exp.const_mul c).congr_deriv (by ring)
    exact (hd.congr_deriv (by dsimp [φ]; ring)).hasDerivWithinAt
  have hinj : InjOn φ univ := fun t₁ _ t₂ _ h ↦ by
    dsimp [φ] at h
    have he := mul_left_cancel₀ hr.ne' h
    have := exp_injective he; linarith
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ hderiv hinj]
  rw [Measure.restrict_univ]
  have hsimp : (fun t : ℝ ↦ ENNReal.ofReal |φ t / 2| *
      ENNReal.ofReal ((φ t)⁻¹ * exp (-(a * (φ t) ^ 2 + b / (φ t) ^ 2)))) =
      fun t : ℝ ↦ ENNReal.ofReal ((1 / 2 : ℝ) * exp (-(2 * sqrt (a * b)) * cosh t)) := by
    ext t
    have hφ : 0 < φ t := mul_pos hr (exp_pos _)
    rw [abs_of_pos (half_pos hφ), ← ENNReal.ofReal_mul (half_pos hφ).le]
    congr 1
    have hpre : φ t / 2 * (φ t)⁻¹ = 1 / 2 := by field_simp [hφ.ne']
    have hexp_sq : (exp (t / 2)) ^ 2 = exp t := by rw [sq, ← exp_add, add_halves]
    have hexp_inv : (exp (t / 2) ^ 2)⁻¹ = exp (-t) := by rw [hexp_sq, exp_neg]
    have harg : a * (φ t) ^ 2 + b / (φ t) ^ 2 = 2 * sqrt (a * b) * cosh t := by
      dsimp only [φ]
      rw [mul_pow, div_mul_eq_div_div, hexp_sq, div_eq_mul_inv (b / c ^ 2), ← exp_neg,
        ← mul_assoc, hac2, hbc2, cosh_eq]; ring
    rw [← mul_assoc, hpre, harg]; congr 2; ring
  rw [hsimp]
  have heven : ∫⁻ t : ℝ, ENNReal.ofReal ((1 / 2 : ℝ) * exp (-(2 * sqrt (a * b)) * cosh t)) =
      2 * ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal ((1 / 2 : ℝ) * exp (-(2 * sqrt (a * b)) * cosh t)) := by
    have hunion : (univ : Set ℝ) = Iic 0 ∪ Ioi 0 := (Iic_union_Ioi).symm
    rw [← setLIntegral_univ, hunion, lintegral_union measurableSet_Ioi (Iic_disjoint_Ioi le_rfl)]
    have hneg : ∫⁻ t in Iic (0 : ℝ),
        ENNReal.ofReal ((1 / 2 : ℝ) * exp (-(2 * sqrt (a * b)) * cosh t)) =
        ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal ((1 / 2 : ℝ) * exp (-(2 * sqrt (a * b)) * cosh t)) := by
      rw [show Iic (0 : ℝ) = Neg.neg '' Ici (0 : ℝ) by
        ext t; simp only [mem_Iic, mem_image, mem_Ici]
        exact ⟨fun h ↦ ⟨-t, by linarith, neg_neg t⟩, fun ⟨s, hs, hst⟩ ↦ by linarith⟩]
      rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ici
        (fun x _ ↦ (hasDerivAt_neg x).hasDerivWithinAt) neg_injective.injOn]
      simp only [abs_neg, abs_one, ENNReal.ofReal_one, one_mul, cosh_neg]
      exact setLIntegral_congr Ioi_ae_eq_Ici.symm
    rw [hneg, ← two_mul]
  rw [heven, ← lintegral_const_mul _ (by fun_prop)]
  have h2 : (fun t : ℝ ↦ (2 : ℝ≥0∞) *
      ENNReal.ofReal ((1 / 2 : ℝ) * exp (-(2 * sqrt (a * b)) * cosh t))) =
      fun t : ℝ ↦ ENNReal.ofReal (exp (-(2 * sqrt (a * b)) * cosh t)) := by
    ext t
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul zero_le_two]; congr 1; ring
  have hint : IntegrableOn (fun t : ℝ ↦ exp (-(2 * sqrt (a * b)) * cosh t)) (Ioi 0) := by
    have h0 := Real.integrableOn_exp_neg_mul_cosh_mul_cosh 0 (mul_pos two_pos hsab)
    refine h0.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp only [zero_mul, cosh_zero, mul_one, neg_mul]
  rw [h2, besselK_zero_eq, ← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ ↦ (exp_pos _).le)]

private lemma lintegral_corrProdRV_inner {ρ : ℝ} (hρ : |ρ| < 1) (f : ℝ → ℝ≥0∞)
    (u : ℝ) (hu : u ≠ 0) :
    ∫⁻ v : ℝ, gaussianPDF 0 1 v * f (u * (ρ * u + sqrt (1 - ρ ^ 2) * v)) =
      ∫⁻ z : ℝ, ENNReal.ofReal ((sqrt (2 * π * (1 - ρ ^ 2)) * |u|)⁻¹ *
        exp (-(z - ρ * u ^ 2) ^ 2 / (2 * (1 - ρ ^ 2) * u ^ 2))) * f z := by
  have hs : 0 < 1 - ρ ^ 2 := p_one_sub_sq hρ
  set σ : ℝ := sqrt (1 - ρ ^ 2)
  have hσ : 0 < σ := sqrt_pos.mpr hs
  have hσ2 : σ ^ 2 = 1 - ρ ^ 2 := sq_sqrt hs.le
  have hsu : 0 < σ * |u| := mul_pos hσ (abs_pos.mpr hu)
  let ψ : ℝ → ℝ := fun v ↦ u * (ρ * u + σ * v)
  have himg : ψ '' univ = univ := by
    ext z; simp only [mem_image, mem_univ, true_and, iff_true, ψ]
    refine ⟨(z / u - ρ * u) / σ, ?_⟩
    field_simp [hu, hσ.ne']; ring
  have hderiv : ∀ v ∈ (univ : Set ℝ), HasDerivWithinAt ψ (u * σ) univ v := fun v _ ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ u * (ρ * u + σ * t)) (u * σ) v := by
      have h1 : HasDerivAt (fun t : ℝ ↦ ρ * u + σ * t) σ v := by
        simpa using ((hasDerivAt_id v).const_mul σ).const_add (ρ * u)
      exact (h1.const_mul u).congr_deriv (by ring)
    exact hd.hasDerivWithinAt
  have hinj : InjOn ψ univ := fun v₁ _ v₂ _ h ↦ by
    dsimp [ψ] at h
    have h1 := mul_left_cancel₀ hu h
    have h2 : σ * v₁ = σ * v₂ := by linarith
    exact mul_left_cancel₀ hσ.ne' h2
  have hchg := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ hderiv hinj
    (fun z ↦ ENNReal.ofReal ((sqrt (2 * π * (1 - ρ ^ 2)) * |u|)⁻¹ *
      exp (-(z - ρ * u ^ 2) ^ 2 / (2 * (1 - ρ ^ 2) * u ^ 2))) * f z)
  rw [himg, Measure.restrict_univ] at hchg
  rw [hchg]; refine lintegral_congr fun v ↦ ?_
  rw [← mul_assoc]; congr 1
  rw [gaussianPDF, gaussianPDFReal_zero_one_eq, ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  have hdiff : ψ v - ρ * u ^ 2 = u * σ * v := by dsimp [ψ]; ring
  have hden : 2 * (1 - ρ ^ 2) * u ^ 2 = 2 * (u * σ) ^ 2 := by rw [mul_pow, hσ2]; ring
  have hus_ne : u * σ ≠ 0 := mul_ne_zero hu hσ.ne'
  have hexp_eq : -((ψ v - ρ * u ^ 2) ^ 2) / (2 * (1 - ρ ^ 2) * u ^ 2) = -v ^ 2 / 2 := by
    rw [hdiff, hden, mul_pow]; field_simp [hus_ne]
  rw [show -(ψ v - ρ * u ^ 2) ^ 2 / (2 * (1 - ρ ^ 2) * u ^ 2) =
      -((ψ v - ρ * u ^ 2) ^ 2) / (2 * (1 - ρ ^ 2) * u ^ 2) by ring, hexp_eq]
  rw [abs_mul, abs_of_pos hσ, sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π), ← mul_assoc]
  have h2pi : sqrt (2 * π) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
  have habs_u : |u| ≠ 0 := (abs_pos.mpr hu).ne'
  dsimp [σ] at hσ ⊢
  field_simp [h2pi, hσ.ne', habs_u]

private lemma lintegral_map_corrProdRV_of_abs_lt_one {ρ : ℝ} (hρ : |ρ| < 1) (f : ℝ → ℝ≥0∞)
    (hf : Measurable f) :
    ∫⁻ z, f z ∂((μBiv ρ).map corrProdRV) = ∫⁻ z, ENNReal.ofReal (cPDF ρ z) * f z := by
  have hs : 0 < 1 - ρ ^ 2 := p_one_sub_sq hρ
  set σ : ℝ := sqrt (1 - ρ ^ 2)
  have hσ : 0 < σ := sqrt_pos.mpr hs
  have hσ2 : σ ^ 2 = 1 - ρ ^ 2 := sq_sqrt hs.le
  rw [lintegral_map hf measurable_corrProdRV, bivariateStdGaussian_def]
  have hmap_eq : ∫⁻ a : ℝ × ℝ, f (corrProdRV a) ∂Measure.map
        (fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + σ * p.2))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      ∫⁻ p : ℝ × ℝ, f (p.1 * (ρ * p.1 + σ * p.2))
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    simpa [corrProdRV] using
      lintegral_map (hf.comp measurable_corrProdRV)
        (by fun_prop : Measurable fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + σ * p.2))
  rw [hmap_eq]
  have hmeas_F : Measurable (fun p : ℝ × ℝ ↦
      f (p.1 * (ρ * p.1 + σ * p.2))) := hf.comp (by fun_prop)
  rw [lintegral_prod _ hmeas_F.aemeasurable]
  have hgauss : gaussianReal (0 : ℝ) 1 = volume.withDensity (gaussianPDF 0 1) :=
    gaussianReal_of_var_ne_zero 0 one_ne_zero
  rw [hgauss, lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1)
    (Measurable.lintegral_prod_right' hmeas_F)]
  have hinner_ae : ∀ᵐ u : ℝ, (gaussianPDF 0 1 * fun x ↦
        ∫⁻ y : ℝ, f ((x, y).1 * (ρ * (x, y).1 + σ * (x, y).2))
          ∂volume.withDensity (gaussianPDF 0 1)) u =
      ∫⁻ z : ℝ, (gaussianPDF 0 1 u *
        ENNReal.ofReal ((sqrt (2 * π * (1 - ρ ^ 2)) * |u|)⁻¹ *
          exp (-(z - ρ * u ^ 2) ^ 2 / (2 * (1 - ρ ^ 2) * u ^ 2)))) * f z := by
    have hne0 : ∀ᵐ u : ℝ, u ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne0] with u hu
    dsimp only [Pi.mul_apply]
    have hinner_meas : Measurable (fun v : ℝ ↦ f (u * (ρ * u + σ * v))) :=
      hf.comp (by fun_prop)
    rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hinner_meas]
    change gaussianPDF 0 1 u * ∫⁻ v : ℝ, gaussianPDF 0 1 v * f (u * (ρ * u + σ * v)) = _
    rw [lintegral_corrProdRV_inner hρ f u hu, ← lintegral_const_mul _ (by fun_prop)]
    exact lintegral_congr fun z ↦ by rw [← mul_assoc]
  rw [lintegral_congr_ae hinner_ae]
  have hswap_meas : Measurable (fun p : ℝ × ℝ ↦ (gaussianPDF 0 1 p.1 *
      ENNReal.ofReal ((sqrt (2 * π * (1 - ρ ^ 2)) * |p.1|)⁻¹ *
        exp (-(p.2 - ρ * p.1 ^ 2) ^ 2 / (2 * (1 - ρ ^ 2) * p.1 ^ 2)))) * f p.2) := by
    fun_prop
  rw [lintegral_lintegral_swap hswap_meas.aemeasurable]
  refine lintegral_congr_ae ?_
  have hz_ne0 : ∀ᵐ z : ℝ, z ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hz_ne0] with z hz
  rw [lintegral_mul_const _ (by fun_prop)]
  congr 1
  have hsplit : ∫⁻ u : ℝ, gaussianPDF 0 1 u *
      ENNReal.ofReal ((sqrt (2 * π * (1 - ρ ^ 2)) * |u|)⁻¹ *
        exp (-(z - ρ * u ^ 2) ^ 2 / (2 * (1 - ρ ^ 2) * u ^ 2))) =
      2 * ∫⁻ u in Ioi (0 : ℝ), gaussianPDF 0 1 u *
        ENNReal.ofReal ((sqrt (2 * π * (1 - ρ ^ 2)) * |u|)⁻¹ *
          exp (-(z - ρ * u ^ 2) ^ 2 / (2 * (1 - ρ ^ 2) * u ^ 2))) := by
    have hunion : (univ : Set ℝ) = Iic 0 ∪ Ioi 0 := (Iic_union_Ioi).symm
    rw [← setLIntegral_univ, hunion, lintegral_union measurableSet_Ioi (Iic_disjoint_Ioi le_rfl)]
    have hneg : ∫⁻ u in Iic (0 : ℝ), gaussianPDF 0 1 u *
        ENNReal.ofReal ((sqrt (2 * π * (1 - ρ ^ 2)) * |u|)⁻¹ *
          exp (-(z - ρ * u ^ 2) ^ 2 / (2 * (1 - ρ ^ 2) * u ^ 2))) =
        ∫⁻ u in Ioi (0 : ℝ), gaussianPDF 0 1 u *
          ENNReal.ofReal ((sqrt (2 * π * (1 - ρ ^ 2)) * |u|)⁻¹ *
            exp (-(z - ρ * u ^ 2) ^ 2 / (2 * (1 - ρ ^ 2) * u ^ 2))) := by
      rw [show Iic (0 : ℝ) = Neg.neg '' Ici (0 : ℝ) by
        ext u; simp only [mem_Iic, mem_image, mem_Ici]
        exact ⟨fun h ↦ ⟨-u, by linarith, neg_neg u⟩, fun ⟨s, hs, hsu⟩ ↦ by linarith⟩]
      rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ici
        (fun x _ ↦ (hasDerivAt_neg x).hasDerivWithinAt) neg_injective.injOn]
      simp only [abs_neg, abs_one, ENNReal.ofReal_one, one_mul, neg_sq, gaussianPDF,
        gaussianPDFReal_zero_one_eq]
      exact setLIntegral_congr Ioi_ae_eq_Ici.symm
    rw [hneg, ← two_mul]
  rw [hsplit]
  set a : ℝ := (2 * (1 - ρ ^ 2))⁻¹
  set b : ℝ := z ^ 2 / (2 * (1 - ρ ^ 2))
  have ha : 0 < a := by positivity
  have hb : 0 < b := div_pos (sq_pos_of_ne_zero hz) (by positivity)
  have hcongr_pos : ∀ u ∈ Ioi (0 : ℝ),
      gaussianPDF 0 1 u * ENNReal.ofReal ((sqrt (2 * π * (1 - ρ ^ 2)) * |u|)⁻¹ *
        exp (-(z - ρ * u ^ 2) ^ 2 / (2 * (1 - ρ ^ 2) * u ^ 2))) =
      ENNReal.ofReal ((2 * π * sqrt (1 - ρ ^ 2))⁻¹ * exp (ρ * z / (1 - ρ ^ 2))) *
        ENNReal.ofReal (u⁻¹ * exp (-(a * u ^ 2 + b / u ^ 2))) := by
    intro u (hu : 0 < u)
    rw [gaussianPDF, gaussianPDFReal_zero_one_eq, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [abs_of_pos hu, mul_inv, sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π), mul_inv]
    have hcoeff : (sqrt (2 * π))⁻¹ * ((sqrt (2 * π))⁻¹ * (sqrt (1 - ρ ^ 2))⁻¹ * u⁻¹) =
        (2 * π * sqrt (1 - ρ ^ 2))⁻¹ * u⁻¹ := by
      have h2pi : (sqrt (2 * π)) ^ 2 = 2 * π := sq_sqrt (by positivity)
      have h2pi_ne : sqrt (2 * π) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
      have hσ_ne : sqrt (1 - ρ ^ 2) ≠ 0 := hσ.ne'
      field_simp [h2pi_ne, hσ_ne, hu.ne']; linarith [h2pi]
    have hexp_sum : -u ^ 2 / 2 + -(z - ρ * u ^ 2) ^ 2 / (2 * (1 - ρ ^ 2) * u ^ 2) =
        ρ * z / (1 - ρ ^ 2) + -(a * u ^ 2 + b / u ^ 2) := by
      dsimp [a, b]; field_simp [hs.ne', hu.ne']; ring
    calc (sqrt (2 * π))⁻¹ * exp (-u ^ 2 / 2) *
          (((sqrt (2 * π))⁻¹ * (sqrt (1 - ρ ^ 2))⁻¹ * u⁻¹) *
            exp (-(z - ρ * u ^ 2) ^ 2 / (2 * (1 - ρ ^ 2) * u ^ 2)))
        = ((sqrt (2 * π))⁻¹ * ((sqrt (2 * π))⁻¹ * (sqrt (1 - ρ ^ 2))⁻¹ * u⁻¹)) *
            (exp (-u ^ 2 / 2) * exp (-(z - ρ * u ^ 2) ^ 2 / (2 * (1 - ρ ^ 2) * u ^ 2))) := by ring
      _ = ((2 * π * sqrt (1 - ρ ^ 2))⁻¹ * u⁻¹) *
            exp (ρ * z / (1 - ρ ^ 2) + -(a * u ^ 2 + b / u ^ 2)) := by
            rw [hcoeff, ← exp_add, hexp_sum]
      _ = (2 * π * sqrt (1 - ρ ^ 2))⁻¹ * exp (ρ * z / (1 - ρ ^ 2)) *
            (u⁻¹ * exp (-(a * u ^ 2 + b / u ^ 2))) := by rw [exp_add]; ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr_pos,
    lintegral_const_mul _ (by fun_prop), lintegral_mul_exp_inv_sq_eq_besselK ha hb]
  have hab_eq : 2 * sqrt (a * b) = |z| / (1 - ρ ^ 2) := by
    dsimp [a, b]
    rw [show (2 * (1 - ρ ^ 2))⁻¹ * (z ^ 2 / (2 * (1 - ρ ^ 2))) =
        (z / (2 * (1 - ρ ^ 2))) ^ 2 by ring,
      sqrt_sq_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * (1 - ρ ^ 2))]
    field_simp [hs.ne']
  rw [hab_eq, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 * π * sqrt (1 - ρ ^ 2))⁻¹ *
      exp (ρ * z / (1 - ρ ^ 2))),
    ← ENNReal.ofReal_mul zero_le_two,
    corrGaussianProdPDF_of_abs_lt_one_of_ne_zero hρ hz]
  congr 1; ring

private lemma measure_eq_of_lintegral_eq {μ ν : Measure ℝ}
    (h : ∀ f : ℝ → ℝ≥0∞, Measurable f → ∫⁻ z, f z ∂μ = ∫⁻ z, f z ∂ν) : μ = ν := by
  ext s hs
  simpa [lintegral_indicator_one hs] using h (s.indicator 1) (measurable_const.indicator hs)

/-- **Lemma 1** (`Adversarial_PhaseLift.tex:359`, Eq. (8)): for every $\rho \in [-1, 1]$, the
pushforward law of $Z_\rho = X Y$ under `bivariateStdGaussian ρ` has Lebesgue density
`corrGaussianProdPDF ρ`. -/
theorem map_corrProdRV_bivariateStdGaussian {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    (μBiv ρ).map corrProdRV = volume.withDensity (fun z ↦ ENNReal.ofReal (cPDF ρ z)) := by
  by_cases hlt : |ρ| < 1
  · refine measure_eq_of_lintegral_eq fun f hf ↦ ?_
    rw [lintegral_map_corrProdRV_of_abs_lt_one hlt f hf]
    exact (lintegral_withDensity_eq_lintegral_mul volume
      (ENNReal.measurable_ofReal.comp (measurable_corrGaussianProdPDF ρ)) hf).symm
  · push Not at hlt
    have habs : |ρ| = 1 := le_antisymm (abs_le.mpr ⟨hρ.1, hρ.2⟩) hlt
    rcases eq_or_eq_neg_of_abs_eq habs with rfl | rfl
    · have hmap : (μBiv 1).map corrProdRV = TauCeti.Probability.chiSquaredMeasure 1 := by
        rw [bivariateStdGaussian_def, Measure.map_map measurable_corrProdRV (by fun_prop),
          ← TauCeti.Probability.gaussianReal_map_sq]
        have hcomp : corrProdRV ∘ (fun p : ℝ × ℝ ↦ (p.1, (1 : ℝ) * p.1 + sqrt (1 - 1 ^ 2) * p.2)) =
            (fun x : ℝ ↦ x ^ 2) ∘ Prod.fst := by
          ext p; simp [corrProdRV, sq]
        rw [hcomp, ← Measure.map_map (by fun_prop) measurable_fst, Measure.map_fst_prod,
          measure_univ, one_smul]
      rw [hmap, TauCeti.Probability.chiSquaredMeasure_eq_withDensity zero_lt_one]
      refine withDensity_congr_ae ?_
      have hne0 : ∀ᵐ z : ℝ, z ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hne0] with z hz
      rw [TauCeti.Probability.chiSquaredPDF_eq_ofReal, corrGaussianProdPDF_one]
      rcases lt_or_gt_of_ne hz with hneg | hpos
      · rw [TauCeti.Probability.chiSquaredPDFReal_of_neg hneg,
          ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hneg.le h).elim]
      · rw [chiSquaredPDFReal_one_eq hpos, ite_eq_left_iff.mpr fun h ↦ (h hpos).elim]
    · have hmap : (μBiv (-1)).map corrProdRV =
          (TauCeti.Probability.chiSquaredMeasure 1).map Neg.neg := by
        rw [bivariateStdGaussian_def, Measure.map_map measurable_corrProdRV (by fun_prop),
          ← TauCeti.Probability.gaussianReal_map_sq, Measure.map_map measurable_neg (by fun_prop)]
        have hcomp : corrProdRV ∘
              (fun p : ℝ × ℝ ↦ (p.1, (-1 : ℝ) * p.1 + sqrt (1 - (-1 : ℝ) ^ 2) * p.2)) =
            (fun x : ℝ ↦ -(x ^ 2)) ∘ Prod.fst := by
          ext p; simp [corrProdRV, sq]
        rw [hcomp, ← Measure.map_map (by fun_prop) measurable_fst, Measure.map_fst_prod,
          measure_univ, one_smul]
        rfl
      rw [hmap]
      refine measure_eq_of_lintegral_eq fun f hf ↦ ?_
      rw [lintegral_map hf measurable_neg,
        TauCeti.Probability.chiSquaredMeasure_eq_withDensity zero_lt_one]
      have hlhs : ∫⁻ a : ℝ, f (-a) ∂volume.withDensity (TauCeti.Probability.chiSquaredPDF 1) =
          ∫⁻ x : ℝ, TauCeti.Probability.chiSquaredPDF 1 x * f (-x) :=
        lintegral_withDensity_eq_lintegral_mul volume
          (TauCeti.Probability.measurable_chiSquaredPDF 1) (hf.comp measurable_neg)
      have hrhs : ∫⁻ z : ℝ, f z ∂volume.withDensity (fun z ↦ ENNReal.ofReal (cPDF (-1) z)) =
          ∫⁻ z : ℝ, ENNReal.ofReal (cPDF (-1) z) * f z :=
        lintegral_withDensity_eq_lintegral_mul volume
          (ENNReal.measurable_ofReal.comp (measurable_corrGaussianProdPDF (-1))) hf
      rw [hlhs, hrhs]
      have hchg : ∫⁻ z : ℝ, ENNReal.ofReal (cPDF (-1) z) * f z =
          ∫⁻ x : ℝ, ENNReal.ofReal (cPDF (-1) (-x)) * f (-x) := by
        have h := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
          (fun x _ ↦ (hasDerivAt_neg x).hasDerivWithinAt) neg_injective.injOn
          (fun z ↦ ENNReal.ofReal (cPDF (-1) z) * f z)
        have himg : Neg.neg '' (univ : Set ℝ) = univ :=
          eq_univ_of_forall fun z ↦ ⟨-z, mem_univ _, neg_neg z⟩
        rw [himg, Measure.restrict_univ] at h
        simpa only [abs_neg, abs_one, ENNReal.ofReal_one, one_mul] using h
      rw [hchg]
      refine lintegral_congr_ae ?_
      have hne0 : ∀ᵐ x : ℝ, x ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hne0] with x hx
      rw [TauCeti.Probability.chiSquaredPDF_eq_ofReal, corrGaussianProdPDF_neg_one]
      rcases lt_or_gt_of_ne hx with hneg | hpos
      · rw [TauCeti.Probability.chiSquaredPDFReal_of_neg hneg,
          ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr (neg_pos.mpr hneg).le h).elim]
      · rw [chiSquaredPDFReal_one_eq hpos,
          ite_eq_left_iff.mpr fun h ↦ (h (neg_lt_zero.mpr hpos)).elim,
          show -2 * π * -x = 2 * π * x by ring, show -x / 2 = -(x / 2) by ring]

/-- **Lemma 2** (`Adversarial_PhaseLift.tex:398`, Eq. (9)): for every $\rho \in [-1, 1]$, the
pushforward law of $|Z_\rho| = |X Y|$ under `bivariateStdGaussian ρ` has Lebesgue density
`absCorrGaussianProdPDF ρ`. -/
theorem map_absCorrProdRV_bivariateStdGaussian {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    (μBiv ρ).map absCorrProdRV = volume.withDensity (fun z ↦ ENNReal.ofReal (aPDF ρ z)) := by
  have hcomp : absCorrProdRV = abs ∘ corrProdRV := rfl
  rw [hcomp, ← Measure.map_map continuous_abs.measurable measurable_corrProdRV,
    map_corrProdRV_bivariateStdGaussian hρ]
  refine measure_eq_of_lintegral_eq fun f hf ↦ ?_
  rw [lintegral_map hf continuous_abs.measurable]
  have hlhs : ∫⁻ a : ℝ, f |a| ∂volume.withDensity (fun z ↦ ENNReal.ofReal (cPDF ρ z)) =
      ∫⁻ z : ℝ, ENNReal.ofReal (cPDF ρ z) * f |z| :=
    lintegral_withDensity_eq_lintegral_mul volume
      (ENNReal.measurable_ofReal.comp (measurable_corrGaussianProdPDF ρ))
      (hf.comp continuous_abs.measurable)
  have hrhs_wd : ∫⁻ z : ℝ, f z ∂volume.withDensity (fun z ↦ ENNReal.ofReal (aPDF ρ z)) =
      ∫⁻ z : ℝ, ENNReal.ofReal (aPDF ρ z) * f z :=
    lintegral_withDensity_eq_lintegral_mul volume
      (ENNReal.measurable_ofReal.comp (measurable_absCorrGaussianProdPDF ρ)) hf
  rw [hlhs, hrhs_wd]
  have hunion : (univ : Set ℝ) = Iic 0 ∪ Ioi 0 := (Iic_union_Ioi).symm
  rw [← setLIntegral_univ, hunion, lintegral_union measurableSet_Ioi (Iic_disjoint_Ioi le_rfl)]
  have hneg : ∫⁻ z in Iic (0 : ℝ), ENNReal.ofReal (cPDF ρ z) * f |z| =
      ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (cPDF ρ (-z)) * f z := by
    rw [show Iic (0 : ℝ) = Neg.neg '' Ici (0 : ℝ) by
      ext z; simp only [mem_Iic, mem_image, mem_Ici]
      exact ⟨fun h ↦ ⟨-z, by linarith, neg_neg z⟩, fun ⟨s, hs, hsz⟩ ↦ by linarith⟩]
    rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ici
      (fun x _ ↦ (hasDerivAt_neg x).hasDerivWithinAt) neg_injective.injOn]
    simp only [abs_neg, abs_one, ENNReal.ofReal_one, one_mul]
    rw [setLIntegral_congr Ioi_ae_eq_Ici.symm]
    exact setLIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ by
      rw [abs_of_pos hz]
  have hpos : ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (cPDF ρ z) * f |z| =
      ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (cPDF ρ z) * f z :=
    setLIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ by rw [abs_of_pos hz]
  rw [hneg, hpos, ← lintegral_add_left (by fun_prop)]
  have hrhs : ∫⁻ z : ℝ, ENNReal.ofReal (aPDF ρ z) * f z =
      ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (aPDF ρ z) * f z := by
    rw [← setLIntegral_univ, hunion, lintegral_union measurableSet_Ioi (Iic_disjoint_Ioi le_rfl)]
    have h0 : ∫⁻ z in Iic (0 : ℝ), ENNReal.ofReal (aPDF ρ z) * f z = 0 :=
      setLIntegral_eq_zero measurableSet_Iic fun z (hz : z ≤ 0) ↦ by simp [hz]
    rw [h0, zero_add]
  rw [hrhs]
  refine setLIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
  rw [← add_mul, ← ENNReal.ofReal_add (corrGaussianProdPDF_nonneg ρ (-z))
    (corrGaussianProdPDF_nonneg ρ z), add_comm (cPDF ρ (-z)),
    ← absCorrGaussianProdPDF_eq_add_corrGaussianProdPDF hz]

/-- For every $\rho \in [-1, 1]$, the law of $|Z_\rho|$ is atomless (`NullSingletonClass`). -/
theorem nullSingletonClass_map_absCorrProdRV {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    NullSingletonClass ((μBiv ρ).map absCorrProdRV) := by
  rw [map_absCorrProdRV_bivariateStdGaussian hρ]
  exact ⟨fun z ↦ by
    rw [withDensity_apply _ (measurableSet_singleton z)]
    exact setLIntegral_measure_zero {z} _ (measure_singleton z)⟩

/-! ### 3. Uniform Envelope Bounds on $K_0$ and $f_\rho$ -/

private lemma p_cosh_sub {t : ℝ} (ht : 0 ≤ t) : t ^ 2 / 8 ≤ cosh t - 1 := by
  have hid : cosh t - 1 = (exp (t / 2) - exp (-(t / 2))) ^ 2 / 2 := by
    have he1 : exp (t / 2) ^ 2 = exp t := by rw [sq, ← exp_add, add_halves]
    have he2 : exp (-(t / 2)) ^ 2 = exp (-t) := by rw [sq, ← exp_add]; congr 1; ring
    have he3 : exp (t / 2) * exp (-(t / 2)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    rw [cosh_eq, sub_sq, he1, he2, mul_assoc, he3, mul_one]; ring
  have h1 : 1 + t / 2 ≤ exp (t / 2) := by linarith [add_one_le_exp (t / 2)]
  have h2 : exp (-(t / 2)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  rw [hid]; nlinarith

private lemma one_le_cosh (t : ℝ) : 1 ≤ cosh t := by
  have h := p_cosh_sub (abs_nonneg t); rw [cosh_abs] at h
  linarith [show 0 ≤ |t| ^ 2 / 8 by positivity]

private lemma p_tendsto_exp {b : ℝ} (hb : 0 < b) :
    Tendsto (fun z : ℝ ↦ exp (-b * z)) atTop (𝓝 0) :=
  (tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop hb tendsto_id)).congr
    fun z ↦ by simp [neg_mul]

private lemma tendsto_sinh_atTop : Tendsto sinh atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ ((Tendsto.atTop_add tendsto_exp_atTop (tendsto_const_nhds
    (x := (-1 : ℝ)))).atTop_div_const two_pos)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [sinh_eq]; linarith [exp_le_one_iff.mpr (show -t ≤ 0 by linarith)]

private lemma tendsto_cosh_atTop : Tendsto cosh atTop atTop := by
  refine tendsto_atTop_mono (fun t ↦ ?_) tendsto_sinh_atTop
  rw [sinh_eq, cosh_eq]; linarith [exp_pos (-t)]

private lemma p_int_inv_sq {c : ℝ} (hc : 0 < c) :
    (∫ t in Ioi (0 : ℝ), (1 + c * t ^ 2)⁻¹) = π / (2 * sqrt c) ∧
      IntegrableOn (fun t : ℝ ↦ (1 + c * t ^ 2)⁻¹) (Ioi 0) := by
  have hsc : 0 < sqrt c := sqrt_pos.mpr hc
  let F : ℝ → ℝ := fun t ↦ arctan (sqrt c * t) / sqrt c
  let f : ℝ → ℝ := fun t ↦ (1 + c * t ^ 2)⁻¹
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (f t) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ ↦ sqrt c * u) (sqrt c) t := by
      simpa using (hasDerivAt_id t).const_mul (sqrt c)
    refine ((h1.arctan).div_const (sqrt c)).congr_deriv ?_
    dsimp [f]; rw [mul_pow, sq_sqrt hc.le, mul_div_cancel_right₀ _ hsc.ne', one_div]
  have htop : Tendsto F atTop (𝓝 (π / (2 * sqrt c))) := by
    have harc : Tendsto (fun t : ℝ ↦ arctan (sqrt c * t)) atTop (𝓝 (π / 2)) :=
      (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp
        (Tendsto.const_mul_atTop hsc tendsto_id)
    simpa [F, div_div] using harc.div_const (sqrt c)
  have hpos : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ f t := fun t _ ↦ by positivity
  have hint : IntegrableOn f (Ioi 0) := integrableOn_Ioi_deriv_of_nonneg' hderiv hpos htop
  have hftc := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos htop
  simp only [F, mul_zero, arctan_zero, zero_div, sub_zero] at hftc
  exact ⟨hftc, hint⟩

theorem besselK_zero_le_sqrt_two_mul_pi_div_sqrt_mul_exp_neg {x : ℝ} (hx : 0 < x) :
    besselK 0 x ≤ (sqrt 2 * π / sqrt x) * exp (-x) := by
  have hx8 : 0 < x / 8 := by positivity
  rw [besselK_zero_eq]
  have hpt : ∀ t ∈ Ioi (0 : ℝ), exp (-x * cosh t) ≤ exp (-x) * (1 + (x / 8) * t ^ 2)⁻¹ := by
    intro t (ht : 0 < t)
    rw [show -x * cosh t = -x + (-(x * (cosh t - 1))) by ring, exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (exp_nonneg _)
    have hle1 := mul_le_mul_of_nonneg_left (p_cosh_sub ht.le) hx.le
    have hle2 : 1 + (x / 8) * t ^ 2 ≤ exp (x * (cosh t - 1)) := by
      linarith [add_one_le_exp (x * (cosh t - 1))]
    rw [exp_neg]; exact inv_anti₀ (by positivity) hle2
  obtain ⟨heval, hint_inv⟩ := p_int_inv_sq hx8
  have hint_lhs : IntegrableOn (fun t : ℝ ↦ exp (-x * cosh t)) (Ioi 0) := by
    simpa using Real.integrableOn_exp_neg_mul_cosh_mul_cosh 0 hx
  refine (setIntegral_mono_on hint_lhs (hint_inv.const_mul _) measurableSet_Ioi hpt).trans_eq ?_
  rw [integral_const_mul, heval, sqrt_div hx.le, show (8 : ℝ) = 2 ^ 2 * 2 by norm_num,
    sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
  have h2 : sqrt 2 ≠ 0 := (sqrt_pos.mpr two_pos).ne'
  have hx' : sqrt x ≠ 0 := (sqrt_pos.mpr hx).ne'
  field_simp

theorem absCorrGaussianProdPDF_le_two_sqrt_two_div_sqrt_mul_exp {ρ z : ℝ}
    (_hρ : ρ ∈ Icc (-1 : ℝ) 1) (hz : 0 < z) :
    aPDF ρ z ≤ (2 * sqrt 2 / sqrt z) * exp (-z / 2) := by
  by_cases hlt : |ρ| < 1
  · have h1 : 0 < 1 - ρ ^ 2 := p_one_sub_sq hlt
    rw [aPDF_lt hlt hz]
    have hK := besselK_zero_le_sqrt_two_mul_pi_div_sqrt_mul_exp_neg (div_pos hz h1)
    have hcosh : cosh (ρ * z / (1 - ρ ^ 2)) ≤ exp (|ρ| * z / (1 - ρ ^ 2)) := by
      rw [cosh_eq]
      have hle1 : exp (ρ * z / (1 - ρ ^ 2)) ≤ exp (|ρ| * z / (1 - ρ ^ 2)) :=
        exp_le_exp.mpr (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self ρ) hz.le) h1.le)
      have hle2 : exp (-(ρ * z / (1 - ρ ^ 2))) ≤ exp (|ρ| * z / (1 - ρ ^ 2)) := by
        rw [show -(ρ * z / (1 - ρ ^ 2)) = (-ρ) * z / (1 - ρ ^ 2) by ring]
        exact exp_le_exp.mpr (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (neg_le_abs ρ) hz.le) h1.le)
      linarith
    have hexp : exp (|ρ| * z / (1 - ρ ^ 2)) * exp (-(z / (1 - ρ ^ 2))) ≤ exp (-z / 2) := by
      rw [← exp_add]; refine exp_le_exp.mpr ?_
      have hsub : |ρ| * z / (1 - ρ ^ 2) + -(z / (1 - ρ ^ 2)) = -(z / (1 + |ρ|)) := by
        have hsq : 1 - ρ ^ 2 = (1 - |ρ|) * (1 + |ρ|) := by rw [← sq_abs ρ]; ring
        have hne1 : 1 - |ρ| ≠ 0 := by linarith
        have hne2 : 1 + |ρ| ≠ 0 := by linarith [abs_nonneg ρ]
        rw [hsq]; field_simp; ring
      rw [hsub]
      linarith [div_le_div_of_nonneg_left hz.le (by linarith [abs_nonneg ρ])
        (show 1 + |ρ| ≤ 2 by linarith)]
    have hfac : (2 / (π * sqrt (1 - ρ ^ 2))) *
        (sqrt 2 * π / sqrt (z / (1 - ρ ^ 2))) = 2 * sqrt 2 / sqrt z := by
      rw [sqrt_div hz.le]
      have hpi : π ≠ 0 := pi_pos.ne'
      have hs1 : sqrt (1 - ρ ^ 2) ≠ 0 := (sqrt_pos.mpr h1).ne'
      have hsz : sqrt z ≠ 0 := (sqrt_pos.mpr hz).ne'
      field_simp
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hcosh (by positivity)) hK
      (besselK_pos 0 (div_pos hz h1)).le (by positivity)).trans ?_
    have hstep : (2 / (π * sqrt (1 - ρ ^ 2))) * exp (|ρ| * z / (1 - ρ ^ 2)) *
        ((sqrt 2 * π / sqrt (z / (1 - ρ ^ 2))) * exp (-(z / (1 - ρ ^ 2)))) =
        (2 * sqrt 2 / sqrt z) * (exp (|ρ| * z / (1 - ρ ^ 2)) * exp (-(z / (1 - ρ ^ 2)))) := by
      rw [← hfac]; ring
    rw [hstep]; exact mul_le_mul_of_nonneg_left hexp (by positivity)
  · push Not at hlt; rw [aPDF_ge hlt hz]
    refine mul_le_mul_of_nonneg_right ?_ (exp_nonneg _)
    rw [sqrt_mul (by positivity), one_div,
      show 2 * sqrt 2 / sqrt z = (2 * sqrt 2) * (sqrt z)⁻¹ by ring, mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h1 : (sqrt (2 * π))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_sqrt.mpr (by linarith [two_le_pi]))
    have h2 : (1 : ℝ) ≤ 2 * sqrt 2 := by
      nlinarith [sqrt_pos.mpr two_pos, sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    exact h1.trans h2

theorem absCorrGaussianProdPDF_le_two_sqrt_two_div_sqrt {ρ z : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    (hz : 0 < z) : aPDF ρ z ≤ 2 * sqrt 2 / sqrt z :=
  (absCorrGaussianProdPDF_le_two_sqrt_two_div_sqrt_mul_exp hρ hz).trans
    (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (by linarith)))

theorem mul_absCorrGaussianProdPDF_le_eight_sqrt_two_mul_exp {ρ z : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    (hz : 0 < z) : z * aPDF ρ z ≤ 8 * sqrt 2 * exp (-z / 4) := by
  have h1 := mul_le_mul_of_nonneg_left
    (absCorrGaussianProdPDF_le_two_sqrt_two_div_sqrt_mul_exp hρ hz) hz.le
  have hz_div : z * (2 * sqrt 2 / sqrt z) = 2 * sqrt 2 * sqrt z := by
    have hsz : sqrt z ≠ 0 := (sqrt_pos.mpr hz).ne'
    field_simp; rw [sq_sqrt hz.le]
  have hs1 : sqrt z ≤ 1 + z := by nlinarith [sq_nonneg (sqrt z - 1), sq_sqrt hz.le]
  have hsqrt_le : sqrt z ≤ 4 * exp (z / 4) := by linarith [add_one_le_exp (z / 4)]
  rw [← mul_assoc, hz_div] at h1
  refine h1.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)) (exp_nonneg _)).trans_eq ?_)
  rw [show 2 * sqrt 2 * (4 * exp (z / 4)) * exp (-z / 2) =
    8 * sqrt 2 * (exp (z / 4) * exp (-z / 2)) by ring, ← exp_add]; congr 2; ring

/-! ### 4. Exact Normalization and First-Moment Integrals of $f_\rho$ -/

private lemma p_int_exp {b : ℝ} (hb : 0 < b) :
    (∫ z in Ioi (0 : ℝ), exp (-b * z)) = b⁻¹ ∧ IntegrableOn (fun z : ℝ ↦ exp (-b * z)) (Ioi 0) := by
  have heval := integral_exp_mul_Ioi (neg_lt_zero.mpr hb) 0
  rw [mul_zero, exp_zero, neg_div_neg_eq, one_div] at heval
  refine ⟨heval, ?_⟩
  by_contra hnot
  have h0 : ∫ z in Ioi (0 : ℝ), exp (-b * z) = 0 := integral_undef hnot
  linarith [inv_pos.mpr hb]

private lemma p_int_mul_exp {b : ℝ} (hb : 0 < b) :
    (∫ z in Ioi (0 : ℝ), z * exp (-b * z)) = (b ^ 2)⁻¹ ∧
      IntegrableOn (fun z : ℝ ↦ z * exp (-b * z)) (Ioi 0) := by
  let F : ℝ → ℝ := fun z ↦ -((b * z + 1) / b ^ 2 * exp (-b * z))
  let f : ℝ → ℝ := fun z ↦ z * exp (-b * z)
  have hderiv : ∀ z ∈ Ici (0 : ℝ), HasDerivAt F (f z) z := by
    intro z _
    have h1 : HasDerivAt (fun u : ℝ ↦ (b * u + 1) / b ^ 2) (b / b ^ 2) z := by
      simpa using (((hasDerivAt_id z).const_mul b).add_const 1).div_const (b ^ 2)
    have h2 : HasDerivAt (fun u : ℝ ↦ exp (-b * u)) (-b * exp (-b * z)) z := by
      have hlin : HasDerivAt (fun u : ℝ ↦ -b * u) (-b) z := by
        simpa using (hasDerivAt_id z).const_mul (-b)
      exact hlin.exp.congr_deriv (by ring)
    refine ((h1.mul h2).neg).congr_deriv ?_; dsimp [f]; field_simp [hb.ne']; ring
  have htop : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun z : ℝ ↦ (2 / b ^ 2) * exp (-(b / 2) * z)) atTop (𝓝 0) := by
      simpa using (p_tendsto_exp (half_pos hb)).const_mul (2 / b ^ 2)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
    change |F z| ≤ (2 / b ^ 2) * exp (-(b / 2) * z); dsimp [F]
    rw [abs_neg, abs_mul, abs_of_pos (exp_pos _),
      abs_of_pos (by positivity : 0 < (b * z + 1) / b ^ 2)]
    have hlin : b * z + 1 ≤ 2 * exp ((b / 2) * z) := by
      linarith [add_one_le_exp ((b / 2) * z), exp_pos ((b / 2) * z)]
    refine (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hlin (by positivity)) (exp_nonneg _)).trans_eq ?_
    rw [show (2 * exp ((b / 2) * z)) / b ^ 2 * exp (-b * z) =
      (2 / b ^ 2) * (exp ((b / 2) * z) * exp (-b * z)) by ring, ← exp_add]; congr 2; ring
  have hpos : ∀ z ∈ Ioi (0 : ℝ), 0 ≤ f z := fun z (hz : 0 < z) ↦ by dsimp [f]; positivity
  have hint := integrableOn_Ioi_deriv_of_nonneg' hderiv hpos htop
  have hftc := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos htop
  have hF0 : F 0 = -(b ^ 2)⁻¹ := by simp [F, one_div]
  rw [hF0, sub_neg_eq_add, zero_add] at hftc
  exact ⟨hftc, hint⟩

private lemma p_int_cosh_exp {ρ s : ℝ} (hρ : |ρ| < 1) (hs : 0 < s) (t : ℝ) :
    (∫ z in Ioi (0 : ℝ), cosh (ρ * z / s) * exp (-(z / s) * cosh t)) =
      s * cosh t / (cosh t ^ 2 - ρ ^ 2) ∧
      IntegrableOn (fun z : ℝ ↦ cosh (ρ * z / s) * exp (-(z / s) * cosh t)) (Ioi 0) := by
  have habs := abs_lt.mp (hρ.trans_le (one_le_cosh t))
  set b₁ : ℝ := (cosh t - ρ) / s; set b₂ : ℝ := (cosh t + ρ) / s
  obtain ⟨he₁, hi₁⟩ := p_int_exp (div_pos (show 0 < cosh t - ρ by linarith) hs)
  obtain ⟨he₂, hi₂⟩ := p_int_exp (div_pos (show 0 < cosh t + ρ by linarith) hs)
  have hfn : (fun z : ℝ ↦ cosh (ρ * z / s) * exp (-(z / s) * cosh t)) =
      fun z ↦ (exp (-b₁ * z) + exp (-b₂ * z)) / 2 := by
    ext z; rw [cosh_eq]
    have h1 : exp (ρ * z / s) * exp (-(z / s) * cosh t) = exp (-b₁ * z) := by
      rw [← exp_add]; congr 1; dsimp [b₁]; ring
    have h2 : exp (-(ρ * z / s)) * exp (-(z / s) * cosh t) = exp (-b₂ * z) := by
      rw [← exp_add]; congr 1; dsimp [b₂]; ring
    linarith
  rw [hfn]; refine ⟨?_, (hi₁.add hi₂).div_const 2⟩
  rw [integral_div, integral_add hi₁ hi₂, he₁, he₂]
  have hne1 : cosh t - ρ ≠ 0 := by linarith
  have hne2 : cosh t + ρ ≠ 0 := by linarith
  have hne3 : cosh t ^ 2 - ρ ^ 2 ≠ 0 := by
    rw [show cosh t ^ 2 - ρ ^ 2 = (cosh t - ρ) * (cosh t + ρ) by ring]
    exact mul_ne_zero hne1 hne2
  field_simp [b₁, b₂]; ring

private lemma p_int_mul_cosh_exp {ρ s : ℝ} (hρ : |ρ| < 1) (hs : 0 < s) (t : ℝ) :
    (∫ z in Ioi (0 : ℝ), z * (cosh (ρ * z / s) * exp (-(z / s) * cosh t))) =
      s ^ 2 * (cosh t ^ 2 + ρ ^ 2) / (cosh t ^ 2 - ρ ^ 2) ^ 2 ∧
      IntegrableOn (fun z : ℝ ↦ z * (cosh (ρ * z / s) * exp (-(z / s) * cosh t))) (Ioi 0) := by
  have habs := abs_lt.mp (hρ.trans_le (one_le_cosh t))
  set b₁ : ℝ := (cosh t - ρ) / s; set b₂ : ℝ := (cosh t + ρ) / s
  obtain ⟨he₁, hi₁⟩ := p_int_mul_exp (div_pos (show 0 < cosh t - ρ by linarith) hs)
  obtain ⟨he₂, hi₂⟩ := p_int_mul_exp (div_pos (show 0 < cosh t + ρ by linarith) hs)
  have hfn : (fun z : ℝ ↦ z * (cosh (ρ * z / s) * exp (-(z / s) * cosh t))) =
      fun z ↦ (z * exp (-b₁ * z) + z * exp (-b₂ * z)) / 2 := by
    ext z; rw [cosh_eq]
    have h1 : exp (ρ * z / s) * exp (-(z / s) * cosh t) = exp (-b₁ * z) := by
      rw [← exp_add]; congr 1; dsimp [b₁]; ring
    have h2 : exp (-(ρ * z / s)) * exp (-(z / s) * cosh t) = exp (-b₂ * z) := by
      rw [← exp_add]; congr 1; dsimp [b₂]; ring
    linear_combination (z / 2) * h1 + (z / 2) * h2
  rw [hfn]; refine ⟨?_, (hi₁.add hi₂).div_const 2⟩
  rw [integral_div, integral_add hi₁ hi₂, he₁, he₂]
  have hne1 : cosh t - ρ ≠ 0 := by linarith
  have hne2 : cosh t + ρ ≠ 0 := by linarith
  have hne3 : cosh t ^ 2 - ρ ^ 2 ≠ 0 := by
    rw [show cosh t ^ 2 - ρ ^ 2 = (cosh t - ρ) * (cosh t + ρ) by ring]
    exact mul_ne_zero hne1 hne2
  field_simp [b₁, b₂]; ring

private lemma p_int_cosh_div {ρ : ℝ} (hρ : |ρ| < 1) :
    (∫ t in Ioi (0 : ℝ), cosh t / (cosh t ^ 2 - ρ ^ 2)) = π / (2 * sqrt (1 - ρ ^ 2)) ∧
      IntegrableOn (fun t : ℝ ↦ cosh t / (cosh t ^ 2 - ρ ^ 2)) (Ioi 0) := by
  have hs : 0 < 1 - ρ ^ 2 := p_one_sub_sq hρ
  set σ : ℝ := sqrt (1 - ρ ^ 2); have hσ : 0 < σ := sqrt_pos.mpr hs
  have hσ2 : σ ^ 2 = 1 - ρ ^ 2 := sq_sqrt hs.le
  let F : ℝ → ℝ := fun t ↦ arctan (sinh t / σ) / σ
  let f : ℝ → ℝ := fun t ↦ cosh t / (cosh t ^ 2 - ρ ^ 2)
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (f t) t := by
    intro t _
    refine ((((hasDerivAt_sinh t).div_const σ).arctan).div_const σ).congr_deriv ?_; dsimp [f]
    have hden : 1 + (sinh t / σ) ^ 2 = (cosh t ^ 2 - ρ ^ 2) / σ ^ 2 := by
      rw [div_pow, one_add_div (pow_ne_zero 2 hσ.ne'), hσ2]
      congr 1; linarith [cosh_sq_sub_sinh_sq t]
    have hne : cosh t ^ 2 - ρ ^ 2 ≠ 0 := by
      linarith [cosh_sq_sub_sinh_sq t, sq_nonneg (sinh t), sq_pos_of_pos hσ]
    rw [hden]; field_simp [hσ.ne', hne]
  have htop : Tendsto F atTop (𝓝 (π / (2 * σ))) := by
    have h2 : Tendsto (fun t : ℝ ↦ arctan (sinh t / σ)) atTop (𝓝 (π / 2)) :=
      (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp
        (Tendsto.atTop_div_const hσ tendsto_sinh_atTop)
    simpa [F, div_div] using h2.div_const σ
  have hpos : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ f t := fun t _ ↦ by
    dsimp [f]
    have : 0 < cosh t ^ 2 - ρ ^ 2 := by linarith [cosh_sq_sub_sinh_sq t, sq_nonneg (sinh t), hs]
    positivity
  have hint := integrableOn_Ioi_deriv_of_nonneg' hderiv hpos htop
  have hftc := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos htop
  simp only [F, sinh_zero, zero_div, arctan_zero, sub_zero] at hftc
  exact ⟨hftc, hint⟩

private lemma p_arctan_div {ρ : ℝ} (hρ : |ρ| < 1) : arctan (ρ / sqrt (1 - ρ ^ 2)) = arcsin ρ := by
  have hs : 0 < 1 - ρ ^ 2 := p_one_sub_sq hρ
  have hσ : 0 < sqrt (1 - ρ ^ 2) := sqrt_pos.mpr hs
  set θ : ℝ := arctan (ρ / sqrt (1 - ρ ^ 2))
  have hsin : Real.sin θ = ρ := by
    dsimp [θ]; rw [sin_arctan]
    have h1 : 1 + (ρ / sqrt (1 - ρ ^ 2)) ^ 2 = (1 - ρ ^ 2)⁻¹ := by
      rw [div_pow, sq_sqrt hs.le]; field_simp [hs.ne']; ring
    rw [h1, sqrt_inv, div_inv_eq_mul, div_mul_cancel₀ _ hσ.ne']
  rw [← hsin, arcsin_sin (neg_pi_div_two_lt_arctan _).le (arctan_lt_pi_div_two _).le]

private lemma p_mul_arcsin (ρ : ℝ) : ρ * arcsin ρ = |ρ| * arcsin |ρ| := by
  rcases le_or_gt 0 ρ with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, arcsin_neg]; ring

private lemma p_int_cosh_sq {ρ : ℝ} (hρ : |ρ| < 1) :
    (∫ t in Ioi (0 : ℝ), (cosh t ^ 2 + ρ ^ 2) / (cosh t ^ 2 - ρ ^ 2) ^ 2) =
      (sqrt (1 - ρ ^ 2) + |ρ| * arcsin |ρ|) / ((1 - ρ ^ 2) * sqrt (1 - ρ ^ 2)) ∧
      IntegrableOn (fun t : ℝ ↦ (cosh t ^ 2 + ρ ^ 2) / (cosh t ^ 2 - ρ ^ 2) ^ 2) (Ioi 0) := by
  have hs : 0 < 1 - ρ ^ 2 := p_one_sub_sq hρ
  set σ : ℝ := sqrt (1 - ρ ^ 2); have hσ : 0 < σ := sqrt_pos.mpr hs
  have hσ2 : σ ^ 2 = 1 - ρ ^ 2 := sq_sqrt hs.le
  let B : ℝ → ℝ := fun t ↦ sinh t * cosh t / (cosh t ^ 2 - ρ ^ 2)
  let C : ℝ → ℝ := fun t ↦ (ρ / σ) * arctan (ρ * sinh t / (σ * cosh t))
  let F : ℝ → ℝ := fun t ↦ (B t + C t) / (1 - ρ ^ 2)
  let f : ℝ → ℝ := fun t ↦ (cosh t ^ 2 + ρ ^ 2) / (cosh t ^ 2 - ρ ^ 2) ^ 2
  have hden_pos : ∀ t : ℝ, 0 < cosh t ^ 2 - ρ ^ 2 := fun t ↦ by
    linarith [cosh_sq_sub_sinh_sq t, sq_nonneg (sinh t), hs]
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (f t) t := by
    intro t _
    have hne : cosh t ^ 2 - ρ ^ 2 ≠ 0 := (hden_pos t).ne'
    have hs2 : sinh t ^ 2 = cosh t ^ 2 - 1 := by linarith [cosh_sq_sub_sinh_sq t]
    have hd_num := (hasDerivAt_sinh t).mul (hasDerivAt_cosh t)
    have hd_den : HasDerivAt (fun u : ℝ ↦ cosh u ^ 2 - ρ ^ 2) (2 * cosh t * sinh t) t :=
      (((hasDerivAt_cosh t).pow 2).sub_const (ρ ^ 2)).congr_deriv (by ring)
    have hdB : HasDerivAt B
        (((1 - 2 * ρ ^ 2) * cosh t ^ 2 + ρ ^ 2) / (cosh t ^ 2 - ρ ^ 2) ^ 2) t := by
      refine (hd_num.div hd_den hne).congr_deriv ?_; congr 1
      dsimp only [Pi.mul_apply]; linear_combination -(cosh t ^ 2 + ρ ^ 2) * hs2
    have hd_arg : HasDerivAt (fun u : ℝ ↦ ρ * sinh u / (σ * cosh u))
        (ρ / (σ * cosh t ^ 2)) t := by
      refine (((hasDerivAt_sinh t).const_mul ρ).div ((hasDerivAt_cosh t).const_mul σ)
        (mul_pos hσ (cosh_pos t)).ne').congr_deriv ?_
      have hc0 : cosh t ≠ 0 := (cosh_pos t).ne'
      have hnum : ρ * cosh t * (σ * cosh t) - ρ * sinh t * (σ * sinh t) =
          ρ * σ * (cosh t ^ 2 - sinh t ^ 2) := by ring
      rw [hnum, cosh_sq_sub_sinh_sq]; field_simp [hσ.ne', hc0]
    have hdC : HasDerivAt C (ρ ^ 2 / (cosh t ^ 2 - ρ ^ 2)) t := by
      refine ((hd_arg.arctan).const_mul (ρ / σ)).congr_deriv ?_
      have hc0 : cosh t ≠ 0 := (cosh_pos t).ne'
      have h1 : 1 + (ρ * sinh t / (σ * cosh t)) ^ 2 =
          (cosh t ^ 2 - ρ ^ 2) / (σ ^ 2 * cosh t ^ 2) := by
        rw [div_pow, one_add_div (pow_ne_zero 2 (mul_pos hσ (cosh_pos t)).ne')]
        congr 1
        · rw [mul_pow, mul_pow, hσ2, hs2]; ring
        · ring
      rw [h1]; field_simp [hσ.ne', hc0, hne]
    refine (((hdB.add hdC).div_const (1 - ρ ^ 2))).congr_deriv ?_
    dsimp [f]; field_simp [hs.ne', hne]; ring
  have htanh : Tendsto (fun t : ℝ ↦ sinh t / cosh t) atTop (𝓝 1) := by
    have hexp : Tendsto (fun t : ℝ ↦ exp (-2 * t)) atTop (𝓝 0) := p_tendsto_exp (by norm_num)
    have hrat := ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add hexp) (by norm_num)
    rw [sub_zero, add_zero, div_one] at hrat
    refine hrat.congr fun t ↦ ?_
    have h2t : exp (-2 * t) = exp (-t) * exp (-t) := by
      rw [show -2 * t = -t + -t by ring, exp_add]
    have h1 : exp t * exp (-t) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    dsimp only [Pi.div_apply]; rw [sinh_eq, cosh_eq, h2t]
    have hnum : 1 - exp (-t) * exp (-t) = exp (-t) * (exp t - exp (-t)) := by
      linear_combination -h1
    have hden : 1 + exp (-t) * exp (-t) = exp (-t) * (exp t + exp (-t)) := by
      linear_combination -h1
    rw [hnum, hden, mul_div_mul_left _ _ (exp_pos (-t)).ne', div_div_div_cancel_right₀ two_ne_zero]
  have hB_top : Tendsto B atTop (𝓝 1) := by
    have hinv_cosh : Tendsto (fun t : ℝ ↦ (cosh t)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_cosh_atTop
    have hden_lim := (tendsto_const_nhds (x := (1 : ℝ))).sub ((hinv_cosh.pow 2).const_mul (ρ ^ 2))
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, sub_zero] at hden_lim
    have hquot := htanh.div hden_lim one_ne_zero; rw [div_one] at hquot
    refine hquot.congr fun t ↦ ?_
    dsimp only [B, Pi.div_apply]
    have hc0 : cosh t ≠ 0 := (cosh_pos t).ne'; have hne : cosh t ^ 2 - ρ ^ 2 ≠ 0 := (hden_pos t).ne'
    field_simp [hc0, hne]
  have hC_top : Tendsto C atTop (𝓝 ((ρ / σ) * arctan (ρ / σ))) := by
    have harg := htanh.const_mul (ρ / σ); rw [mul_one] at harg
    exact (continuous_arctan.tendsto (ρ / σ)).comp (harg.congr fun t ↦ by ring) |>.const_mul (ρ / σ)
  have htop : Tendsto F atTop (𝓝 ((sqrt (1 - ρ ^ 2) + |ρ| * arcsin |ρ|) /
      ((1 - ρ ^ 2) * sqrt (1 - ρ ^ 2)))) := by
    refine ((hB_top.add hC_top).div_const (1 - ρ ^ 2)).trans ?_
    rw [nhds_eq_nhds_iff.mpr]; dsimp [σ]
    rw [p_arctan_div hρ, div_mul_eq_mul_div, p_mul_arcsin ρ]
    have hσ0 : sqrt (1 - ρ ^ 2) ≠ 0 := hσ.ne'
    field_simp [hs.ne', hσ0]
  have hpos : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ f t := fun t _ ↦ by
    dsimp [f]; exact div_nonneg (by positivity) (sq_nonneg _)
  have hint := integrableOn_Ioi_deriv_of_nonneg' hderiv hpos htop
  have hftc := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos htop
  have hF0 : F 0 = 0 := by simp [F, B, C]
  rw [hF0, sub_zero] at hftc
  exact ⟨hftc, hint⟩

/-- **Normalization of the folded density**: $\int_0^\infty f_\rho(z)\,dz = 1$. -/
theorem integral_absCorrGaussianProdPDF_Ioi {ρ : ℝ} (_hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    (∫ z in Ioi (0 : ℝ), aPDF ρ z) = 1 ∧ IntegrableOn (aPDF ρ) (Ioi 0) := by
  by_cases hlt : |ρ| < 1
  · have hs : 0 < 1 - ρ ^ 2 := p_one_sub_sq hlt
    have hσ : 0 < sqrt (1 - ρ ^ 2) := sqrt_pos.mpr hs
    let μ := volume.restrict (Ioi (0 : ℝ))
    let G : ℝ × ℝ → ℝ := fun p ↦
      cosh (ρ * p.1 / (1 - ρ ^ 2)) * exp (-(p.1 / (1 - ρ ^ 2)) * cosh p.2)
    have hG_meas : AEStronglyMeasurable G (μ.prod μ) :=
      (by fun_prop : Continuous G).aestronglyMeasurable
    obtain ⟨houter_eval, houter_int⟩ := p_int_cosh_div hlt
    have hG_prod : Integrable G (μ.prod μ) := by
      rw [integrable_prod_iff' hG_meas]
      refine ⟨Eventually.of_forall fun t ↦ (p_int_cosh_exp hlt hs t).2, ?_⟩
      have hcongr : (fun t : ℝ ↦ ∫ z, ‖G (z, t)‖ ∂μ) =
          fun t ↦ (1 - ρ ^ 2) * (cosh t / (cosh t ^ 2 - ρ ^ 2)) := by
        ext t
        have hnorm : (fun z : ℝ ↦ ‖G (z, t)‖) = fun z ↦ G (z, t) := by
          ext z; exact Real.norm_of_nonneg (mul_nonneg (cosh_pos _).le (exp_nonneg _))
        rw [hnorm, (p_int_cosh_exp hlt hs t).1, mul_div_assoc]
      rw [hcongr]; exact houter_int.const_mul (1 - ρ ^ 2)
    have hf_eq : ∀ z ∈ Ioi (0 : ℝ),
        aPDF ρ z = (2 / (π * sqrt (1 - ρ ^ 2))) * ∫ t, G (z, t) ∂μ := by
      intro z hz; rw [aPDF_lt hlt hz, besselK_zero_eq, mul_assoc, ← integral_const_mul]
    refine ⟨?_, ?_⟩
    · rw [setIntegral_congr_fun measurableSet_Ioi hf_eq, integral_const_mul,
        ← integral_prod _ hG_prod, integral_prod_symm _ hG_prod]
      have dinner : (fun t : ℝ ↦ ∫ z, G (z, t) ∂μ) =
          fun t ↦ (1 - ρ ^ 2) * (cosh t / (cosh t ^ 2 - ρ ^ 2)) := by
        ext t; rw [(p_int_cosh_exp hlt hs t).1, mul_div_assoc]
      rw [dinner, integral_const_mul, houter_eval]
      have hpi : π ≠ 0 := pi_pos.ne'; have hσ0 : sqrt (1 - ρ ^ 2) ≠ 0 := hσ.ne'
      field_simp [hpi, hσ0]; rw [sq_sqrt hs.le]
    · exact IntegrableOn.congr_fun
        ((hG_prod.integral_prod_left).const_mul (2 / (π * sqrt (1 - ρ ^ 2))))
        (fun z hz ↦ (hf_eq z hz).symm) measurableSet_Ioi
  · push Not at hlt
    have hcongr : ∀ z ∈ Ioi (0 : ℝ), aPDF ρ z =
        (sqrt (2 * π))⁻¹ * (z ^ (-(1 / 2) : ℝ) * exp (-(1 / 2 : ℝ) * z ^ (1 : ℝ))) := by
      intro z (hz : 0 < z)
      rw [aPDF_ge hlt hz, Real.rpow_one, Real.rpow_neg hz.le, ← sqrt_eq_rpow,
        sqrt_mul (by positivity)]
      have hsz : sqrt z ≠ 0 := (sqrt_pos.mpr hz).ne'
      have hsp : sqrt (2 * π) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
      field_simp [hsz, hsp]
    refine ⟨?_, ?_⟩
    · rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
        integral_rpow_mul_exp_neg_mul_rpow zero_lt_one (by norm_num : (-1 : ℝ) < -(1 / 2))
          (by norm_num : (0 : ℝ) < 1 / 2)]
      simp only [div_one, one_div, mul_one]
      rw [show -(-2⁻¹ + 1) = (-2⁻¹ : ℝ) by ring, Real.rpow_neg (by positivity),
        Real.inv_rpow (by positivity), inv_inv, show (-2⁻¹ + 1 : ℝ) = 2⁻¹ by ring,
        show (2⁻¹ : ℝ) = 1 / 2 by norm_num, Gamma_one_half_eq, ← sqrt_eq_rpow,
        sqrt_mul two_pos.le,
        inv_mul_cancel₀ (mul_pos (sqrt_pos.mpr two_pos) (sqrt_pos.mpr pi_pos)).ne']
    · exact IntegrableOn.congr_fun
        ((integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1 : ℝ) < -(1 / 2))
          zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (sqrt (2 * π))⁻¹)
        (fun z hz ↦ (hcongr z hz).symm) measurableSet_Ioi

/-- **First-moment formula for the folded density**:
$\int_0^\infty z f_\rho(z)\,dz = \frac{2}{\pi}(\sqrt{1 - \rho^2} + |\rho|\arcsin|\rho|)$. -/
theorem integral_mul_absCorrGaussianProdPDF_Ioi {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    (∫ z in Ioi (0 : ℝ), z * aPDF ρ z) = (2 / π) * (sqrt (1 - ρ ^ 2) + |ρ| * arcsin |ρ|) ∧
      IntegrableOn (fun z : ℝ ↦ z * aPDF ρ z) (Ioi 0) := by
  by_cases hlt : |ρ| < 1
  · have hs : 0 < 1 - ρ ^ 2 := p_one_sub_sq hlt
    have hσ : 0 < sqrt (1 - ρ ^ 2) := sqrt_pos.mpr hs
    let μ := volume.restrict (Ioi (0 : ℝ))
    let G : ℝ × ℝ → ℝ := fun p ↦
      p.1 * (cosh (ρ * p.1 / (1 - ρ ^ 2)) * exp (-(p.1 / (1 - ρ ^ 2)) * cosh p.2))
    have hG_meas : AEStronglyMeasurable G (μ.prod μ) :=
      (by fun_prop : Continuous G).aestronglyMeasurable
    obtain ⟨houter_eval, houter_int⟩ := p_int_cosh_sq hlt
    have hG_prod : Integrable G (μ.prod μ) := by
      rw [integrable_prod_iff' hG_meas]
      refine ⟨Eventually.of_forall fun t ↦ (p_int_mul_cosh_exp hlt hs t).2, ?_⟩
      have hcongr : (fun t : ℝ ↦ ∫ z, ‖G (z, t)‖ ∂μ) =
          fun t ↦ (1 - ρ ^ 2) ^ 2 * ((cosh t ^ 2 + ρ ^ 2) / (cosh t ^ 2 - ρ ^ 2) ^ 2) := by
        ext t
        have hnorm : ∫ z, ‖G (z, t)‖ ∂μ = ∫ z, G (z, t) ∂μ :=
          setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦
            Real.norm_of_nonneg (mul_nonneg hz.le (mul_nonneg (cosh_pos _).le (exp_nonneg _)))
        rw [hnorm, (p_int_mul_cosh_exp hlt hs t).1, mul_div_assoc]
      rw [hcongr]; exact houter_int.const_mul ((1 - ρ ^ 2) ^ 2)
    have hf_eq : ∀ z ∈ Ioi (0 : ℝ),
        z * aPDF ρ z = (2 / (π * sqrt (1 - ρ ^ 2))) * ∫ t, G (z, t) ∂μ := by
      intro z hz; dsimp [G]
      rw [aPDF_lt hlt hz, besselK_zero_eq, integral_const_mul, integral_const_mul]; ring
    refine ⟨?_, ?_⟩
    · rw [setIntegral_congr_fun measurableSet_Ioi hf_eq, integral_const_mul,
        ← integral_prod _ hG_prod, integral_prod_symm _ hG_prod]
      have dinner : (fun t : ℝ ↦ ∫ z, G (z, t) ∂μ) =
          fun t ↦ (1 - ρ ^ 2) ^ 2 * ((cosh t ^ 2 + ρ ^ 2) / (cosh t ^ 2 - ρ ^ 2) ^ 2) := by
        ext t; rw [(p_int_mul_cosh_exp hlt hs t).1, mul_div_assoc]
      rw [dinner, integral_const_mul, houter_eval]
      have hpi : π ≠ 0 := pi_pos.ne'; have hσ0 : sqrt (1 - ρ ^ 2) ≠ 0 := hσ.ne'
      have hs0 : 1 - ρ ^ 2 ≠ 0 := hs.ne'
      field_simp [hpi, hσ0, hs0]; rw [sq_sqrt hs.le]
    · exact IntegrableOn.congr_fun
        ((hG_prod.integral_prod_left).const_mul (2 / (π * sqrt (1 - ρ ^ 2))))
        (fun z hz ↦ (hf_eq z hz).symm) measurableSet_Ioi
  · push Not at hlt
    have habs1 : |ρ| = 1 := le_antisymm (abs_le.mpr ⟨hρ.1, hρ.2⟩) hlt
    have hsq1 : ρ ^ 2 = 1 := by rw [← sq_abs, habs1, one_pow]
    have hcongr : ∀ z ∈ Ioi (0 : ℝ), z * aPDF ρ z =
        (sqrt (2 * π))⁻¹ * (z ^ (1 / 2 : ℝ) * exp (-(1 / 2 : ℝ) * z ^ (1 : ℝ))) := by
      intro z (hz : 0 < z)
      rw [aPDF_ge hlt hz, Real.rpow_one, ← sqrt_eq_rpow, sqrt_mul (by positivity)]
      have hsz : z = sqrt z * sqrt z := (mul_self_sqrt hz.le).symm
      conv_lhs => enter [1]; rw [hsz]
      have hsz0 : sqrt z ≠ 0 := (sqrt_pos.mpr hz).ne'
      have hsp : sqrt (2 * π) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
      field_simp [hsz0, hsp]
    refine ⟨?_, ?_⟩
    · rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
        integral_rpow_mul_exp_neg_mul_rpow zero_lt_one (by norm_num : (-1 : ℝ) < 1 / 2)
          (by norm_num : (0 : ℝ) < 1 / 2)]
      simp only [div_one, one_div, mul_one]
      rw [show -(2⁻¹ + 1) = (-1 - 2⁻¹ : ℝ) by ring, show (2⁻¹ + 1 : ℝ) = 2⁻¹ + 1 by rfl,
        Gamma_add_one (by norm_num), Real.rpow_sub (by norm_num : (0 : ℝ) < 2⁻¹),
        Real.rpow_neg_one, inv_inv, show (2⁻¹ : ℝ) = 1 / 2 by norm_num, Gamma_one_half_eq,
        ← sqrt_eq_rpow, sqrt_div zero_le_one, sqrt_one, sqrt_mul two_pos.le,
        hsq1, sub_self, sqrt_zero, zero_add, habs1, one_mul, arcsin_one]
      have h1 : sqrt 2 ≠ 0 := (sqrt_pos.mpr two_pos).ne'
      have h2 : sqrt π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
      have h3 : π ≠ 0 := pi_pos.ne'
      field_simp [h1, h2, h3]
    · exact IntegrableOn.congr_fun
        ((integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1 : ℝ) < 1 / 2)
          zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (sqrt (2 * π))⁻¹)
        (fun z hz ↦ (hcongr z hz).symm) measurableSet_Ioi

theorem integral_mul_absCorrGaussianProdPDF_Ioi_of_nonneg {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    (∫ z in Ioi (0 : ℝ), z * aPDF ρ z) = (2 / π) * (sqrt (1 - ρ ^ 2) + ρ * arcsin ρ) := by
  rw [(integral_mul_absCorrGaussianProdPDF_Ioi ⟨by linarith [hρ.1], hρ.2⟩).1, abs_of_nonneg hρ.1]

/-- For every $\rho \in [-1, 1]$, $\mathbb{E}[|Z_\rho|] = \int_0^\infty z f_\rho(z)\,dz$. -/
theorem integral_absCorrProdRV_eq_setIntegral {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    ∫ p, absCorrProdRV p ∂(μBiv ρ) = ∫ z in Ioi (0 : ℝ), z * aPDF ρ z := by
  have hmap : ∫ p, absCorrProdRV p ∂(μBiv ρ) =
      ∫ z, z ∂((μBiv ρ).map absCorrProdRV) := by
    simpa using (integral_map (μ := μBiv ρ) measurable_absCorrProdRV.aemeasurable
      (f := id) aestronglyMeasurable_id).symm
  rw [hmap, map_absCorrProdRV_bivariateStdGaussian hρ,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hunion : (univ : Set ℝ) = Iic 0 ∪ Ioi 0 := (Iic_union_Ioi).symm
  have hfn : (fun z : ℝ ↦ (ENNReal.ofReal (aPDF ρ z)).toReal • z) =
      fun z ↦ z * aPDF ρ z := by
    ext z; rw [ENNReal.toReal_ofReal (aPDF_nn ρ z), smul_eq_mul, mul_comm]
  rw [hfn, ← setIntegral_univ, hunion]
  have h0 : IntegrableOn (fun z : ℝ ↦ z * aPDF ρ z) (Iic 0) :=
    (integrableOn_zero (μ := volume) (s := Iic (0 : ℝ))).congr_fun
      (f := fun _ : ℝ ↦ (0 : ℝ)) (g := fun z : ℝ ↦ z * aPDF ρ z)
      (fun z (hz : z ≤ 0) ↦ by simp [hz]) measurableSet_Iic
  have h1 : IntegrableOn (fun z : ℝ ↦ z * aPDF ρ z) (Ioi 0) :=
    (integral_mul_absCorrGaussianProdPDF_Ioi hρ).2
  rw [setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi h0 h1]
  have hz0 : ∫ z in Iic (0 : ℝ), z * aPDF ρ z = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun z (hz : z ≤ 0) ↦ by simp [hz]
  rw [hz0, zero_add]

/-- First moment of $|Z_\rho|$ under `bivariateStdGaussian ρ`:
$\mathbb{E}[|Z_\rho|] = \frac{2}{\pi}(\sqrt{1 - \rho^2} + |\rho| \arcsin|\rho|)$. -/
theorem integral_absCorrProdRV_bivariateStdGaussian {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    ∫ p, absCorrProdRV p ∂(μBiv ρ) = (2 / π) * (sqrt (1 - ρ ^ 2) + |ρ| * arcsin |ρ|) := by
  rw [integral_absCorrProdRV_eq_setIntegral hρ, (integral_mul_absCorrGaussianProdPDF_Ioi hρ).1]

/-! ### 5. Expectation $\mathbb{E}[Z_\rho] = \rho$ and Sub-Exponential $\psi_1$ Orlicz Norm Bound -/

/-- Under `bivariateStdGaussian ρ` for $\rho \in [-1, 1]$, the product $Z_\rho = X Y$ has
expectation $\mathbb{E}[Z_\rho] = \rho$. -/
theorem integral_corrProdRV_bivariateStdGaussian {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    ∫ p, corrProdRV p ∂(μBiv ρ) = ρ := by
  have hf : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal 0 1) :=
    memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)
  have hsum := hasSum_gaussianHermiteCoeff_mul_pow hf hf hρ
  have hterm : (fun k : ℕ ↦ gaussianHermiteCoeff (fun x : ℝ ↦ x) k *
      gaussianHermiteCoeff (fun x : ℝ ↦ x) k / (k.factorial : ℝ) * ρ ^ k) =
      fun k : ℕ ↦ if k = 1 then ρ else 0 := by
    ext k
    have hid : (fun x : ℝ ↦ x) = fun x : ℝ ↦ Polynomial.aeval x (Polynomial.hermite 1) := by
      ext x; simp
    rw [hid, gaussianHermiteCoeff_hermite 1 k]
    by_cases hk : k = 1
    · subst hk; simp
    · simp [hk, Ne.symm hk]
  rw [hterm] at hsum; simp only [corrProdRV_apply]; exact hsum.unique (hasSum_ite_eq 1 ρ)

private lemma p_eOrlicz_mp {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {f : Ω₁ → Ω₂} (hf : MeasurePreserving f μ₁ μ₂) (α : ℝ)
    {g : Ω₂ → ℝ} (hg : Measurable g) : ePsi α (g ∘ f) μ₁ = ePsi α g μ₂ := by
  simp only [eOrliczPsiNorm_def, Function.comp_apply]
  congr 1; ext c; congr 1; ext _
  have hmap : ∫⁻ ω₁, ENNReal.ofReal (psiOrlicz α (|g (f ω₁)| / (c : ℝ))) ∂μ₁ =
      ∫⁻ ω₂, ENNReal.ofReal (psiOrlicz α (|g ω₂| / (c : ℝ))) ∂μ₂ := by
    rw [← hf.map_eq, lintegral_map _ hf.measurable]; simp only [psiOrlicz_def]; fun_prop
  rw [hmap]

private lemma p_lint_sq_le :
    ∫⁻ x : ℝ, ENNReal.ofReal (psiOrlicz 1 (|x ^ 2| / (8 / 3 : ℝ))) ∂(gaussianReal 0 1) ≤ 1 := by
  have hint_exp : Integrable (fun x : ℝ ↦ exp ((3 / 8 : ℝ) * x ^ 2)) (gaussianReal 0 1) := by
    have hmem := (TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff (1 : ℝ)
      (3 / 8 : ℝ)).mpr (by norm_num)
    simpa [integrableExpSet] using hmem
  have hmgf := TauCeti.Probability.mgf_sq_gaussianReal_one 0 (t := (3 / 8 : ℝ)) (by norm_num)
  rw [mgf] at hmgf
  have heval_exp : ∫ x : ℝ, exp ((3 / 8 : ℝ) * x ^ 2) ∂(gaussianReal 0 1) = 2 := by
    rw [hmgf]; simp only [sq, mul_zero]
    rw [zero_mul, zero_div, exp_zero, mul_one,
      show (1 - 2 * (3 / 8 : ℝ)) = (2 ^ (2 : ℝ))⁻¹ by
        rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]; norm_num,
      Real.inv_rpow (by positivity), ← Real.rpow_mul (by positivity)]
    norm_num
  have hfn : (fun x : ℝ ↦ psiOrlicz 1 (|x ^ 2| / (8 / 3 : ℝ))) =
      fun x : ℝ ↦ exp ((3 / 8 : ℝ) * x ^ 2) - 1 := by
    ext x; rw [psiOrlicz_def, Real.rpow_one, abs_of_nonneg (sq_nonneg x)]; congr 2; ring
  have hint_psi : Integrable (fun x : ℝ ↦ psiOrlicz 1 (|x ^ 2| / (8 / 3 : ℝ)))
      (gaussianReal 0 1) := by
    rw [hfn]; exact hint_exp.sub (integrable_const 1)
  have hnn : ∀ᵐ x ∂(gaussianReal 0 1), 0 ≤ psiOrlicz 1 (|x ^ 2| / (8 / 3 : ℝ)) :=
    Eventually.of_forall fun x ↦ psiOrlicz_nonneg 1 (by positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_psi hnn, hfn,
    integral_sub hint_exp (integrable_const 1), heval_exp, integral_const, probReal_univ,
    one_smul, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.ofReal_one]

theorem eOrliczPsiNorm_one_sq_gaussianReal_le :
    ePsi 1 (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) ≤ ENNReal.ofReal (8 / 3) := by
  set c : ℝ≥0 := ⟨8 / 3, by norm_num⟩
  have hc : 0 < c := by change (0 : ℝ) < (8 / 3 : ℝ); norm_num
  rw [show ENNReal.ofReal (8 / 3) = (c : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal (p := c)]
  exact (eOrliczPsiNorm_le_coe_iff zero_lt_one (by fun_prop) hc).mpr p_lint_sq_le

theorem eOrliczPsiNorm_two_id_gaussianReal_le :
    ePsi 2 (fun x : ℝ ↦ x) (gaussianReal 0 1) ≤ ENNReal.ofReal (sqrt (8 / 3)) := by
  set c : ℝ≥0 := ⟨sqrt (8 / 3), sqrt_nonneg _⟩
  have hc : 0 < c := NNReal.coe_pos.mp (sqrt_pos.mpr (by norm_num))
  rw [show ENNReal.ofReal (sqrt (8 / 3)) = (c : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal (p := c)]
  refine (eOrliczPsiNorm_le_coe_iff two_pos (by fun_prop) hc).mpr ?_
  have hcongr : (fun x : ℝ ↦ ENNReal.ofReal (psiOrlicz 2 (|x| / (c : ℝ)))) =
      fun x : ℝ ↦ ENNReal.ofReal (psiOrlicz 1 (|x ^ 2| / (8 / 3 : ℝ))) := by
    ext x; congr 1
    rw [psiOrlicz_def, psiOrlicz_def, Real.rpow_two, Real.rpow_one, div_pow, sq_abs,
      abs_of_nonneg (sq_nonneg x)]
    change exp (x ^ 2 / (sqrt (8 / 3)) ^ 2) - 1 = _
    rw [sq_sqrt (by norm_num)]
  rw [hcongr]; exact p_lint_sq_le

theorem memOrliczPsi_two_id_gaussianReal :
    MemOrliczPsi 2 (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top eOrliczPsiNorm_two_id_gaussianReal_le

theorem psiOrliczNorm_two_id_gaussianReal_le :
    nPsi 2 (fun x : ℝ ↦ x) (gaussianReal 0 1) ≤ sqrt (8 / 3) :=
  ENNReal.toReal_le_of_le_ofReal (sqrt_nonneg _) eOrliczPsiNorm_two_id_gaussianReal_le

private lemma p_eOrlicz_sq_le :
    ePsi 1 (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) ≤
      ENNReal.ofReal (nPsi 2 (fun x : ℝ ↦ x) (gaussianReal 0 1) ^ 2) := by
  set s : ℝ := nPsi 2 (fun x : ℝ ↦ x) (gaussianReal 0 1)
  have hs_pos : 0 < s := by
    refine lt_of_le_of_ne (psiOrliczNorm_nonneg 2 (fun x : ℝ ↦ x) (gaussianReal 0 1)) ?_
    intro h0
    have he0 : ePsi 2 (fun x : ℝ ↦ x) (gaussianReal 0 1) = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp h0.symm |>.resolve_right memOrliczPsi_two_id_gaussianReal
    have hae := (eOrliczPsiNorm_eq_zero_iff two_pos (by fun_prop)).mp he0
    have hcoeff0 : gaussianHermiteCoeff (fun x : ℝ ↦ x) 1 = 0 := by
      rw [gaussianHermiteCoeff_congr_ae hae 1, gaussianHermiteCoeff_zero_fun]
    have hcoeff1 : gaussianHermiteCoeff (fun x : ℝ ↦ x) 1 = 1 := by
      have hid : (fun x : ℝ ↦ x) = fun x : ℝ ↦ Polynomial.aeval x (Polynomial.hermite 1) := by
        ext x; simp
      rw [hid, gaussianHermiteCoeff_hermite 1 1]; simp
    linarith
  set c : ℝ≥0 := ⟨s ^ 2, sq_nonneg s⟩
  have hc : 0 < c := NNReal.coe_pos.mp (sq_pos_of_pos hs_pos)
  rw [show ENNReal.ofReal (s ^ 2) = (c : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal (p := c)]
  refine (eOrliczPsiNorm_le_coe_iff zero_lt_one (by fun_prop) hc).mpr ?_
  have h1 := lintegral_psiOrlicz_div_psiOrliczNorm_le_one two_pos (X := fun x : ℝ ↦ x)
    (μ := gaussianReal 0 1) (by fun_prop) memOrliczPsi_two_id_gaussianReal hs_pos
  have hcongr : (fun x : ℝ ↦ ENNReal.ofReal (psiOrlicz 1 (|x ^ 2| / (c : ℝ)))) =
      fun x : ℝ ↦ ENNReal.ofReal (psiOrlicz 2 (|x| / s)) := by
    ext x; congr 1
    rw [psiOrlicz_def, psiOrlicz_def, Real.rpow_one, Real.rpow_two, div_pow,
      sq_abs, abs_of_nonneg (sq_nonneg x)]; rfl
  rwa [hcongr]

theorem eOrliczPsiNorm_one_corrProdRV_le {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    ePsi 1 corrProdRV (μBiv ρ) ≤ ePsi 1 (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
  let Xsq : ℝ × ℝ → ℝ := fun p ↦ (1 / 2 : ℝ) * p.1 ^ 2
  let Ysq : ℝ × ℝ → ℝ := fun p ↦ (1 / 2 : ℝ) * p.2 ^ 2
  have hpt : ∀ᵐ p ∂(μBiv ρ), |corrProdRV p| ≤ |(Xsq + Ysq) p| := by
    refine Eventually.of_forall fun p ↦ ?_
    dsimp [corrProdRV, Xsq, Ysq]
    have hnn : 0 ≤ (1 / 2 : ℝ) * p.1 ^ 2 + (1 / 2 : ℝ) * p.2 ^ 2 := by positivity
    rw [abs_of_nonneg hnn, abs_mul]
    have := two_mul_le_add_sq |p.1| |p.2|; rw [sq_abs, sq_abs] at this; linarith
  have hadd := eOrliczPsiNorm_add_le zero_lt_one le_rfl (X := Xsq) (Y := Ysq) (μ := μBiv ρ)
    (by fun_prop) (by fun_prop)
  rw [div_one, sub_self, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at hadd
  have hX : ePsi 1 Xsq (μBiv ρ) =
      ENNReal.ofReal (1 / 2) * ePsi 1 (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
    rw [eOrliczPsiNorm_const_mul zero_lt_one (1 / 2) (fun p : ℝ × ℝ ↦ p.1 ^ 2),
      abs_of_pos (by norm_num)]
    congr 1
    exact p_eOrlicz_mp (measurePreserving_fst_bivariateStdGaussian ρ) 1
      (g := fun x : ℝ ↦ x ^ 2) (by fun_prop)
  have hY : ePsi 1 Ysq (μBiv ρ) =
      ENNReal.ofReal (1 / 2) * ePsi 1 (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
    rw [eOrliczPsiNorm_const_mul zero_lt_one (1 / 2) (fun p : ℝ × ℝ ↦ p.2 ^ 2),
      abs_of_pos (by norm_num)]
    congr 1
    exact p_eOrlicz_mp (measurePreserving_snd_bivariateStdGaussian hρ) 1
      (g := fun x : ℝ ↦ x ^ 2) (by fun_prop)
  refine (eOrliczPsiNorm_mono_ae zero_lt_one hpt).trans (hadd.trans_eq ?_)
  rw [hX, hY, ← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

theorem memOrliczPsi_one_corrProdRV {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    MemOrliczPsi 1 corrProdRV (μBiv ρ) :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((eOrliczPsiNorm_one_corrProdRV_le hρ).trans eOrliczPsiNorm_one_sq_gaussianReal_le)

theorem memOrliczPsi_one_absCorrProdRV {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    MemOrliczPsi 1 absCorrProdRV (μBiv ρ) := by
  change ePsi 1 (fun p ↦ |corrProdRV p|) (μBiv ρ) ≠ ⊤
  rw [eOrliczPsiNorm_abs]; exact memOrliczPsi_one_corrProdRV hρ

/-- **Sub-exponential Orlicz norm inequality** ($\||Z_\rho|\|_{\psi_1} \le \|X\|_{\psi_2}^2$,
Eq. (16) at `Adversarial_PhaseLift.tex:513`, Appendix A.3 at `Adversarial_PhaseLift.tex:1386`). -/
theorem psiOrliczNorm_one_absCorrProdRV_le_sq_psiOrliczNorm_two {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    nPsi 1 absCorrProdRV (μBiv ρ) ≤ nPsi 2 (fun x : ℝ ↦ x) (gaussianReal 0 1) ^ 2 := by
  change nPsi 1 (fun p ↦ |corrProdRV p|) (μBiv ρ) ≤ _
  rw [psiOrliczNorm_abs, psiOrliczNorm_def]
  exact ENNReal.toReal_le_of_le_ofReal (sq_nonneg _)
    ((eOrliczPsiNorm_one_corrProdRV_le hρ).trans p_eOrlicz_sq_le)

theorem psiOrliczNorm_one_corrProdRV_le {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    nPsi 1 corrProdRV (μBiv ρ) ≤ 8 / 3 :=
  ENNReal.toReal_le_of_le_ofReal (by norm_num)
    ((eOrliczPsiNorm_one_corrProdRV_le hρ).trans eOrliczPsiNorm_one_sq_gaussianReal_le)

theorem psiOrliczNorm_one_absCorrProdRV_le {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    nPsi 1 absCorrProdRV (μBiv ρ) ≤ 8 / 3 := by
  change nPsi 1 (fun p ↦ |corrProdRV p|) (μBiv ρ) ≤ 8 / 3
  rw [psiOrliczNorm_abs]; exact psiOrliczNorm_one_corrProdRV_le hρ

/-- **Uniform sub-exponential $\psi_1$ norm bound for indicator truncations of $|Z_\rho|$**. -/
theorem psiOrliczNorm_one_scaled_indicator_absCorrProdRV_le {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    (A : Set ℝ) :
    let Ξ : ℝ × ℝ → ℝ := fun p ↦ sqrt (2 / (1 + ρ ^ 2)) *
      A.indicator (fun z : ℝ ↦ z) (absCorrProdRV p)
    MemOrliczPsi 1 Ξ (μBiv ρ) ∧ nPsi 1 Ξ (μBiv ρ) ≤ 8 * sqrt 2 / 3 := by
  intro Ξ
  have hpt : ∀ᵐ p ∂(μBiv ρ), |Ξ p| ≤ |sqrt 2 * absCorrProdRV p| := by
    refine Eventually.of_forall fun p ↦ ?_
    dsimp [Ξ]
    have hnn_abs : 0 ≤ absCorrProdRV p := abs_nonneg _
    rw [abs_mul, abs_mul, abs_of_nonneg (sqrt_nonneg _), abs_of_nonneg (sqrt_nonneg 2),
      abs_of_nonneg hnn_abs]
    have h1 : sqrt (2 / (1 + ρ ^ 2)) ≤ sqrt 2 :=
      sqrt_le_sqrt (div_le_self zero_le_two (by linarith [sq_nonneg ρ]))
    have h2 : |A.indicator (fun z : ℝ ↦ z) (absCorrProdRV p)| ≤ absCorrProdRV p := by
      by_cases hp : absCorrProdRV p ∈ A
      · rw [indicator_of_mem hp, abs_of_nonneg hnn_abs]
      · rw [indicator_of_notMem hp, abs_zero]; exact hnn_abs
    exact mul_le_mul h1 h2 (abs_nonneg _) (sqrt_nonneg 2)
  have hle_e : ePsi 1 Ξ (μBiv ρ) ≤ ENNReal.ofReal (8 * sqrt 2 / 3) := by
    have hbd : ePsi 1 absCorrProdRV (μBiv ρ) ≤ ENNReal.ofReal (8 / 3) := by
      change ePsi 1 (fun p ↦ |corrProdRV p|) (μBiv ρ) ≤ _
      rw [eOrliczPsiNorm_abs]
      exact (eOrliczPsiNorm_one_corrProdRV_le hρ).trans eOrliczPsiNorm_one_sq_gaussianReal_le
    refine (eOrliczPsiNorm_mono_ae zero_lt_one hpt).trans ?_
    rw [eOrliczPsiNorm_const_mul zero_lt_one, abs_of_nonneg (sqrt_nonneg 2)]
    refine (mul_le_mul_of_nonneg_left hbd zero_le).trans_eq ?_
    rw [← ENNReal.ofReal_mul (sqrt_nonneg 2)]; congr 1; ring
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_e,
    ENNReal.toReal_le_of_le_ofReal (by positivity) hle_e⟩

/-- Identification between `eLuxemburgNorm (expPowerYoung 1)` and `eOrliczPsiNorm 1`. -/
theorem eLuxemburgNorm_expPowerYoung_one_eq_eOrliczPsiNorm {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ) (μ : Measure Ω) :
    MeasureTheory.eLuxemburgNorm (expPowerYoung 1) X μ = eOrliczPsiNorm 1 X μ := by
  rw [expPowerYoung_one, ← eOrliczPsiNorm_one_eq_eLuxemburgNorm]

end Papers.arxiv_2311_13219
end
