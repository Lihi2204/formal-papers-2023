module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongjiang Lei, Jiacheng Jiang, Imran
   Shafique Ansari, Gaofeng Pan, Mohamed-Slim Alouini, "Trajectory and Power Design for Aerial
   Multi-User Covert Communications", arXiv:2310.13932 (v1), https://arxiv.org/abs/2310.13932v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LeftRight
import TauCeti.Analysis.Complex.Euclidean.Space
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Single-Antenna Warden Detection, DEP Closed Forms, and SINR Monotonicity

This file formalizes the single-antenna ($K = 1$) warden hypothesis-testing model, likelihood
ratio test (LRT) optimality, chi-squared energy statistic distribution, closed-form detection
error probability (DEP), SINR monotonicity analysis, and maximum admissible covert SINR
threshold $\gamma_{\max,1}$ for `arXiv:2310.13932v1`. All results are proved under standard Lean
axioms without additional axioms or placeholders.

## Main definitions

* `Papers.arxiv_2310_13932.singleAntennaNoiseVar0` and
  `Papers.arxiv_2310_13932.singleAntennaNoiseVar1`: per-observation received signal variances
  $\sigma_0^2$ and $\sigma_1^2$ under the null ($\mathcal{H}_0$) and alternative ($\mathcal{H}_1$)
  hypotheses.
* `Papers.arxiv_2310_13932.singleAntennaObsMeasure` and
  `Papers.arxiv_2310_13932.singleAntennaJointDensity`: circularly-symmetric complex Gaussian
  observation law $\mathcal{CN}(\mathbf{0}, v\mathbf{I}_I)$ on $\mathbb{C}^I$ and its joint
  Lebesgue density.
* `Papers.arxiv_2310_13932.singleAntennaEnergyStat`,
  `Papers.arxiv_2310_13932.singleAntennaLlr`, and
  `Papers.arxiv_2310_13932.singleAntennaThreshold`: total received energy statistic $E_m(n)$,
  log-likelihood ratio $\ell_m(n)$, and energy detection threshold $\zeta$.
* `Papers.arxiv_2310_13932.singleAntennaFap`, `Papers.arxiv_2310_13932.singleAntennaMdp`,
  and `Papers.arxiv_2310_13932.singleAntennaDep`: false alarm probability (FAP), miss
  detection probability (MDP), and detection error probability (DEP) of the LRT detector.
* `Papers.arxiv_2310_13932.singleAntennaDepOfSinr` and `Papers.arxiv_2310_13932.gammaMax1`:
  DEP parameterized by the warden detection SINR $\gamma_{m,1}(n)$ and the unique covertness
  threshold $\gamma_{\max,1}$ solving $\xi(\gamma_{\max,1}) = 1 - \varepsilon$.

## Main results

* `Papers.arxiv_2310_13932.singleAntennaJointDensity_eq_properComplexGaussianPDFReal` and
  `Papers.arxiv_2310_13932.singleAntennaObsMeasure_eq_withDensity`: identification of the
  product complex Gaussian density with `TauCeti.Probability.properComplexGaussianPDFReal` and
  Lebesgue `withDensity` representation.
* `Papers.arxiv_2310_13932.neyman_pearson_lrt_optimal`: Neyman–Pearson optimality of the
  likelihood ratio test among all measurable decision regions $D \subseteq \mathbb{C}^I$.
* `Papers.arxiv_2310_13932.map_singleAntennaEnergyStat`: exact scaled $\chi^2_{2I}$ law of the
  energy statistic $E_m(n)$.
* `Papers.arxiv_2310_13932.singleAntennaFap_eq`, `Papers.arxiv_2310_13932.singleAntennaMdp_eq`,
  and `Papers.arxiv_2310_13932.singleAntennaDep_eq`: closed-form incomplete-gamma formulas for
  FAP, MDP, and DEP.
* `Papers.arxiv_2310_13932.hasDerivAt_singleAntennaDepOfSinr` and
  `Papers.arxiv_2310_13932.strictAntiOn_singleAntennaDepOfSinr`: strict monotonicity of the
  single-antenna DEP with respect to the detection SINR $\gamma \ge 0$.
* `Papers.arxiv_2310_13932.exists_unique_gammaMax1` and
  `Papers.arxiv_2310_13932.singleAntennaDepOfSinr_ge_iff_le_gammaMax1`: existence, uniqueness,
  and equivalence of the SINR covertness constraint $\gamma \le \gamma_{\max,1}$.

## Source correspondence

* Section II-B (`single0716.tex`, lines 257–358): Eqs. (8)–(17) correspond to
  `singleAntennaNoiseVar0`, `singleAntennaNoiseVar1`, `singleAntennaObsMeasure`,
  `singleAntennaJointDensity`, `singleAntennaLlr`, `singleAntennaLlr_nonneg_iff_energy_ge`,
  `neyman_pearson_lrt_optimal`, `map_singleAntennaEnergyStat`, `singleAntennaFap_eq`,
  `singleAntennaMdp_eq`, and `singleAntennaDep_eq`.
* Section III-A (`single0716.tex`, lines 417–459): Eqs. (21)–(24) and Lemma 1 correspond to
  `singleAntennaDepOfSinr`, `singleAntennaDep_eq_ofSinr`, `hasDerivAt_singleAntennaDepOfSinr`,
  `strictAntiOn_singleAntennaDepOfSinr`, `exists_unique_gammaMax1`, `gammaMax1`, and
  `singleAntennaDepOfSinr_ge_iff_le_gammaMax1`.

## Formalization Notes

* **Erratum 2 (Section III-A, proof of Lemma 1, `single0716.tex` line 447, `arXiv:2310.13932v1`)**:
  In proving that $\xi_m(n)$ is monotonically decreasing in $\gamma_{m,1}(n) > 0$, the source
  writes $\frac{I\ln(1+\gamma_{m,1}(n))}{\gamma_{m,1}(n)} \le 0$ and
  $\frac{I(1+\gamma_{m,1}(n))\ln(1+\gamma_{m,1}(n))}{\gamma_{m,1}(n)} \ge 0$, omitting the
  differentiation operator $\frac{\partial(\cdot)}{\partial \gamma_{m,1}(n)}$ on both integration
  limits. In fact, the lower limit $\frac{I\ln(1+\gamma)}{\gamma}$ is strictly positive for all
  $I \ge 1$ and $\gamma > 0$ (`erratum2_lower_limit_pos`, e.g. $\ln 2 > 0$ at $I = 1, \gamma = 1$,
  refuting $\le 0$ in `erratum2_counterexample`), while its derivative with respect to $\gamma$ is
  strictly negative (`erratum2_deriv_lower_limit_neg`), which is the inequality required by
  Leibniz's integral rule to conclude $\frac{\partial \xi_m(n)}{\partial \gamma_{m,1}(n)} < 0$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2310_13932

/-! ### Complex Gaussian Signal Model and Joint Density -/

/-- Noise-plus-jamming variance $\sigma_0^2 = P_J |h_{JW_m}(n)|^2 + \sigma^2$ at a single-antenna
warden under the null hypothesis. -/
def singleAntennaNoiseVar0 (PJ hJWsq sigmaSq : ℝ) : ℝ :=
  PJ * hJWsq + sigmaSq

/-- Definitional unfolding of `singleAntennaNoiseVar0`. -/
theorem singleAntennaNoiseVar0_def (PJ hJWsq sigmaSq : ℝ) :
    singleAntennaNoiseVar0 PJ hJWsq sigmaSq = PJ * hJWsq + sigmaSq := rfl

/-- Signal-plus-jamming-plus-noise variance
$\sigma_1^2 = P_S(n)|h_{SW_m}(n)|^2 + P_J |h_{JW_m}(n)|^2 + \sigma^2$ at a single-antenna warden
under the alternative hypothesis. -/
def singleAntennaNoiseVar1 (PS hSWsq PJ hJWsq sigmaSq : ℝ) : ℝ :=
  PS * hSWsq + PJ * hJWsq + sigmaSq

/-- Definitional unfolding of `singleAntennaNoiseVar1`. -/
theorem singleAntennaNoiseVar1_def (PS hSWsq PJ hJWsq sigmaSq : ℝ) :
    singleAntennaNoiseVar1 PS hSWsq PJ hJWsq sigmaSq = PS * hSWsq + PJ * hJWsq + sigmaSq := rfl

/-- Circularly-symmetric complex Gaussian observation law $\mathcal{CN}(\mathbf{0}, v\mathbf{I}_I)$
on $\mathbb{C}^I$ for $I$ independent sensing observations with per-symbol variance $v$. -/
def singleAntennaObsMeasure (I : ℕ) (v : ℝ) : Measure (Fin I → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure 0
    ((v : ℂ) • (1 : Matrix (Fin I) (Fin I) ℂ))

/-- Definitional unfolding of `singleAntennaObsMeasure`. -/
theorem singleAntennaObsMeasure_def (I : ℕ) (v : ℝ) :
    singleAntennaObsMeasure I v =
      TauCeti.Probability.properComplexGaussianMeasure 0
        ((v : ℂ) • (1 : Matrix (Fin I) (Fin I) ℂ)) := rfl

instance isProbabilityMeasure_singleAntennaObsMeasure (I : ℕ) (v : ℝ) :
    IsProbabilityMeasure (singleAntennaObsMeasure I v) := by
  rw [singleAntennaObsMeasure_def]
  infer_instance

/-- Joint probability density function of $I$ i.i.d. circularly-symmetric complex Gaussian
observations with zero mean and per-symbol variance $v$. -/
def singleAntennaJointDensity (I : ℕ) (v : ℝ) (y : Fin I → ℂ) : ℝ :=
  (1 / (Real.pi * v) ^ I) * ∏ i : Fin I, Real.exp (-Complex.normSq (y i) / v)

/-- Definitional unfolding of `singleAntennaJointDensity`. -/
theorem singleAntennaJointDensity_def (I : ℕ) (v : ℝ) (y : Fin I → ℂ) :
    singleAntennaJointDensity I v y =
      (1 / (Real.pi * v) ^ I) * ∏ i : Fin I, Real.exp (-Complex.normSq (y i) / v) := rfl

/-- The joint complex Gaussian density is strictly positive when $v > 0$. -/
theorem singleAntennaJointDensity_pos {I : ℕ} {v : ℝ} (hv : 0 < v) (y : Fin I → ℂ) :
    0 < singleAntennaJointDensity I v y :=
  mul_pos (by have := Real.pi_pos; positivity) (Finset.prod_pos fun _ _ ↦ Real.exp_pos _)

/-- The joint complex Gaussian density is measurable in the observation vector. -/
@[fun_prop]
theorem measurable_singleAntennaJointDensity (I : ℕ) (v : ℝ) :
    Measurable (singleAntennaJointDensity I v) := by
  unfold singleAntennaJointDensity; fun_prop

private lemma scalarMatrix_isHermitian (I : ℕ) (v : ℝ) :
    ((v : ℂ) • (1 : Matrix (Fin I) (Fin I) ℂ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Complex.star_def, Complex.conj_ofReal]

private lemma scalarMatrix_posDef (I : ℕ) {v : ℝ} (hv : 0 < v) :
    ((v : ℂ) • (1 : Matrix (Fin I) (Fin I) ℂ)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (scalarMatrix_isHermitian I v) fun z hz ↦ ?_
  have hmul : star z ⬝ᵥ ((v : ℂ) • (1 : Matrix (Fin I) (Fin I) ℂ)) *ᵥ z =
      ((v * ∑ i : Fin I, Complex.normSq (z i) : ℝ) : ℂ) := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, dotProduct]
    push_cast
    exact congrArg ((v : ℂ) * ·) (Finset.sum_congr rfl fun i _ ↦ by
      simp only [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj])
  rw [hmul, Complex.pos_iff]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  exact ⟨mul_pos hv (Finset.sum_pos' (fun j _ ↦ Complex.normSq_nonneg (z j))
    ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩), rfl⟩

private lemma scalarMatrix_inv (I : ℕ) {v : ℝ} (hv : 0 < v) :
    ((v : ℂ) • (1 : Matrix (Fin I) (Fin I) ℂ))⁻¹ =
      ((v⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin I) (Fin I) ℂ) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
  norm_cast
  rw [mul_inv_cancel₀ hv.ne', one_smul]

/-- For positive per-symbol variance $v > 0$, the product complex Gaussian density agrees
pointwise with `TauCeti.Probability.properComplexGaussianPDFReal` at zero mean and covariance
$v\mathbf{I}_I$. -/
theorem singleAntennaJointDensity_eq_properComplexGaussianPDFReal {I : ℕ} {v : ℝ} (hv : 0 < v)
    (y : Fin I → ℂ) :
    singleAntennaJointDensity I v y =
      TauCeti.Probability.properComplexGaussianPDFReal 0
        ((v : ℂ) • (1 : Matrix (Fin I) (Fin I) ℂ)) y := by
  rw [TauCeti.Probability.properComplexGaussianPDFReal_of_posDef 0 y (scalarMatrix_posDef I hv),
    singleAntennaJointDensity_def, sub_zero, scalarMatrix_inv I hv]
  have hdet : (((v : ℂ) • (1 : Matrix (Fin I) (Fin I) ℂ)).det).re = v ^ I := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, ← Complex.ofReal_pow,
      Complex.ofReal_re]
  have hquad : -(star y ⬝ᵥ (((v⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin I) (Fin I) ℂ)) *ᵥ y).re =
      ∑ i : Fin I, (-Complex.normSq (y i) / v) := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, dotProduct]
    have hsum : ∑ i : Fin I, star y i * y i = ((∑ i : Fin I, Complex.normSq (y i) : ℝ) : ℂ) := by
      push_cast
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]
    rw [hsum, ← Complex.ofReal_mul, Complex.ofReal_re, ← Finset.sum_div]
    simp [div_eq_inv_mul]
  rw [hdet, Fintype.card_fin, hquad, Real.exp_sum, div_eq_mul_inv, mul_pow, mul_comm,
    one_mul, ← div_eq_mul_inv]

/-- For positive variance $v > 0$, `singleAntennaObsMeasure I v` is real product Lebesgue measure
on $\mathbb{C}^I$ weighted by `singleAntennaJointDensity I v`. -/
theorem singleAntennaObsMeasure_eq_withDensity {I : ℕ} {v : ℝ} (hv : 0 < v) :
    singleAntennaObsMeasure I v =
      volume.withDensity (fun y ↦ ENNReal.ofReal (singleAntennaJointDensity I v y)) := by
  rw [singleAntennaObsMeasure_def,
    TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity 0 (scalarMatrix_posDef I hv)]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [TauCeti.Probability.properComplexGaussianPDF_eq_ofReal]
  exact congrArg ENNReal.ofReal
    (singleAntennaJointDensity_eq_properComplexGaussianPDFReal hv y).symm

/-! ### Log-Likelihood Ratio, Neyman–Pearson Optimality, and Energy Law -/

/-- Received signal energy statistic $E_m(n) = \sum_{i=1}^I |y_{W_m}^i(n)|^2$. -/
def singleAntennaEnergyStat (I : ℕ) (y : Fin I → ℂ) : ℝ :=
  ∑ i : Fin I, Complex.normSq (y i)

/-- Definitional unfolding of `singleAntennaEnergyStat`. -/
theorem singleAntennaEnergyStat_def (I : ℕ) (y : Fin I → ℂ) :
    singleAntennaEnergyStat I y = ∑ i : Fin I, Complex.normSq (y i) := rfl

/-- The energy statistic is measurable. -/
@[fun_prop]
theorem measurable_singleAntennaEnergyStat (I : ℕ) :
    Measurable (singleAntennaEnergyStat I) := by
  unfold singleAntennaEnergyStat; fun_prop

/-- Log-likelihood ratio $\ell_m(n) = I\ln(\sigma_0^2/\sigma_1^2) +
(1/\sigma_0^2 - 1/\sigma_1^2) E_m(n)$ for single-antenna detection. -/
def singleAntennaLlr (I : ℕ) (v0 v1 : ℝ) (y : Fin I → ℂ) : ℝ :=
  (I : ℝ) * Real.log (v0 / v1) + (1 / v0 - 1 / v1) * singleAntennaEnergyStat I y

/-- Definitional unfolding of `singleAntennaLlr`. -/
theorem singleAntennaLlr_def (I : ℕ) (v0 v1 : ℝ) (y : Fin I → ℂ) :
    singleAntennaLlr I v0 v1 y =
      (I : ℝ) * Real.log (v0 / v1) + (1 / v0 - 1 / v1) * singleAntennaEnergyStat I y := rfl

/-- The log-likelihood ratio is measurable in the observation vector. -/
@[fun_prop]
theorem measurable_singleAntennaLlr (I : ℕ) (v0 v1 : ℝ) :
    Measurable (singleAntennaLlr I v0 v1) := by
  unfold singleAntennaLlr; fun_prop

/-- Energy detection threshold $\zeta = I\ln(\sigma_1^2/\sigma_0^2) /
(1/\sigma_0^2 - 1/\sigma_1^2)$. -/
def singleAntennaThreshold (I : ℕ) (v0 v1 : ℝ) : ℝ :=
  (I : ℝ) * Real.log (v1 / v0) / (1 / v0 - 1 / v1)

/-- Definitional unfolding of `singleAntennaThreshold`. -/
theorem singleAntennaThreshold_def (I : ℕ) (v0 v1 : ℝ) :
    singleAntennaThreshold I v0 v1 =
      (I : ℝ) * Real.log (v1 / v0) / (1 / v0 - 1 / v1) := rfl

/-- The log-likelihood ratio equals the logarithm of the density ratio $f_1(y)/f_0(y)$. -/
theorem log_singleAntennaJointDensity_div {I : ℕ} {v0 v1 : ℝ} (hv0 : 0 < v0) (hv1 : 0 < v1)
    (y : Fin I → ℂ) :
    Real.log (singleAntennaJointDensity I v1 y / singleAntennaJointDensity I v0 y) =
      singleAntennaLlr I v0 v1 y := by
  have hratio : singleAntennaJointDensity I v1 y / singleAntennaJointDensity I v0 y =
      (v0 / v1) ^ I * Real.exp ((1 / v0 - 1 / v1) * singleAntennaEnergyStat I y) := by
    rw [singleAntennaJointDensity_def, singleAntennaJointDensity_def, mul_div_mul_comm]
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [one_div, one_div, inv_div_inv, ← div_pow, mul_div_mul_left _ _ Real.pi_pos.ne']
    · rw [← Finset.prod_div_distrib]
      simp_rw [← Real.exp_sub]
      rw [← Real.exp_sum, singleAntennaEnergyStat_def, Finset.mul_sum]
      exact congrArg Real.exp (Finset.sum_congr rfl fun i _ ↦ by ring)
  rw [hratio, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp,
    singleAntennaLlr_def]

/-- Likelihood ratio factorization $f_1(y) = \exp(\ell(y)) f_0(y)$ for positive variances. -/
theorem singleAntennaJointDensity_eq_exp_llr_mul {I : ℕ} {v0 v1 : ℝ} (hv0 : 0 < v0) (hv1 : 0 < v1)
    (y : Fin I → ℂ) :
    singleAntennaJointDensity I v1 y =
      Real.exp (singleAntennaLlr I v0 v1 y) * singleAntennaJointDensity I v0 y := by
  have hf0 := singleAntennaJointDensity_pos hv0 y
  rw [← log_singleAntennaJointDensity_div hv0 hv1 y,
    Real.exp_log (div_pos (singleAntennaJointDensity_pos hv1 y) hf0),
    div_mul_cancel₀ _ hf0.ne']

/-- When $0 < \sigma_0^2 < \sigma_1^2$, the likelihood ratio decision rule $\ell_m(n) \ge 0$ is
equivalent to the energy threshold test $E_m(n) \ge \zeta$. -/
theorem singleAntennaLlr_nonneg_iff_energy_ge {I : ℕ} {v0 v1 : ℝ} (hv0 : 0 < v0) (hv01 : v0 < v1)
    (y : Fin I → ℂ) :
    0 ≤ singleAntennaLlr I v0 v1 y ↔
      singleAntennaThreshold I v0 v1 ≤ singleAntennaEnergyStat I y := by
  have hdiff : 0 < 1 / v0 - 1 / v1 := sub_pos.mpr (one_div_lt_one_div_of_lt hv0 hv01)
  rw [singleAntennaLlr_def, singleAntennaThreshold_def, ← inv_div v1 v0, Real.log_inv,
    div_le_iff₀ hdiff]
  constructor <;> intro h <;> linarith

private lemma singleAntennaObsMeasure_real_eq_integral {I : ℕ} {v : ℝ} (hv : 0 < v)
    {D : Set (Fin I → ℂ)} (hD : MeasurableSet D) :
    (singleAntennaObsMeasure I v).real D =
      ∫ y, D.indicator (singleAntennaJointDensity I v) y := by
  rw [singleAntennaObsMeasure_eq_withDensity hv,
    withDensity_real_apply_eq_integral (by fun_prop)
      (Filter.Eventually.of_forall fun _ _ ↦ ENNReal.ofReal_lt_top) hD.nullMeasurableSet,
    ← integral_indicator hD]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ D
  · simp [hy, ENNReal.toReal_ofReal (singleAntennaJointDensity_pos hv y).le]
  · simp [hy]

private lemma integrable_singleAntennaJointDensity (I : ℕ) {v : ℝ} (hv : 0 < v) :
    Integrable (singleAntennaJointDensity I v) volume :=
  (TauCeti.Probability.integrable_properComplexGaussianPDFReal (0 : Fin I → ℂ)
    ((v : ℂ) • (1 : Matrix (Fin I) (Fin I) ℂ))).congr
    (Filter.Eventually.of_forall fun y ↦
      (singleAntennaJointDensity_eq_properComplexGaussianPDFReal hv y).symm)

/-- **Neyman–Pearson LRT optimality**: for any positive variances $v_0, v_1 > 0$, the likelihood
ratio test $\{\ell \ge 0\}$ minimizes the sum of false-alarm and miss-detection probabilities
among all measurable decision regions $D \subseteq \mathbb{C}^I$. -/
theorem neyman_pearson_lrt_optimal {I : ℕ} {v0 v1 : ℝ} (hv0 : 0 < v0) (hv1 : 0 < v1)
    {D : Set (Fin I → ℂ)} (hD : MeasurableSet D) :
    (singleAntennaObsMeasure I v0).real {y | 0 ≤ singleAntennaLlr I v0 v1 y} +
      (singleAntennaObsMeasure I v1).real {y | singleAntennaLlr I v0 v1 y < 0} ≤
      (singleAntennaObsMeasure I v0).real D + (singleAntennaObsMeasure I v1).real Dᶜ := by
  let D_opt : Set (Fin I → ℂ) := {y | 0 ≤ singleAntennaLlr I v0 v1 y}
  have hD_opt : MeasurableSet D_opt :=
    measurableSet_le measurable_const (measurable_singleAntennaLlr I v0 v1)
  have hcompl : {y | singleAntennaLlr I v0 v1 y < 0} = D_optᶜ := by ext y; simp [D_opt]
  rw [hcompl, singleAntennaObsMeasure_real_eq_integral hv0 hD_opt,
    singleAntennaObsMeasure_real_eq_integral hv1 hD_opt.compl,
    singleAntennaObsMeasure_real_eq_integral hv0 hD,
    singleAntennaObsMeasure_real_eq_integral hv1 hD.compl]
  have hf0_int := integrable_singleAntennaJointDensity I hv0
  have hf1_int := integrable_singleAntennaJointDensity I hv1
  rw [← integral_add (hf0_int.indicator hD_opt) (hf1_int.indicator hD_opt.compl),
    ← integral_add (hf0_int.indicator hD) (hf1_int.indicator hD.compl)]
  refine integral_mono ((hf0_int.indicator hD_opt).add (hf1_int.indicator hD_opt.compl))
    ((hf0_int.indicator hD).add (hf1_int.indicator hD.compl)) fun y ↦ ?_
  have hfac := singleAntennaJointDensity_eq_exp_llr_mul hv0 hv1 y
  have hf0_pos := singleAntennaJointDensity_pos hv0 y
  by_cases hy_opt : y ∈ D_opt
  · have hle : singleAntennaJointDensity I v0 y ≤ singleAntennaJointDensity I v1 y := by
      rw [hfac]; exact le_mul_of_one_le_left hf0_pos.le (Real.one_le_exp hy_opt)
    rw [indicator_of_mem hy_opt, indicator_of_notMem (not_not.mpr hy_opt), add_zero]
    by_cases hy : y ∈ D
    · simp [hy]
    · simp [hy, hle]
  · have hlt : singleAntennaLlr I v0 v1 y < 0 := not_le.mp hy_opt
    have hle : singleAntennaJointDensity I v1 y ≤ singleAntennaJointDensity I v0 y := by
      rw [hfac]; exact mul_le_of_le_one_left hf0_pos.le (Real.exp_le_one_iff.mpr hlt.le)
    rw [indicator_of_notMem hy_opt, indicator_of_mem hy_opt, zero_add]
    by_cases hy : y ∈ D
    · simp [hy, hle]
    · simp [hy]

private lemma complexGaussianRealCovariance_scalar (I : ℕ) (v : ℝ) :
    TauCeti.Probability.complexGaussianRealCovariance
        ((v : ℂ) • (1 : Matrix (Fin I) (Fin I) ℂ)) =
      (v / 2) • (1 : Matrix (Fin I ⊕ Fin I) (Fin I ⊕ Fin I) ℝ) := by
  ext a b
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      simp only [TauCeti.Probability.complexGaussianRealCovariance_inl_inl, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Sum.inl.injEq]
      by_cases hij : i = j <;> simp [hij]
    | inr j =>
      by_cases hij : i = j <;> simp [hij]
  | inr i =>
    cases b with
    | inl j =>
      by_cases hij : i = j <;> simp [hij]
    | inr j =>
      simp only [TauCeti.Probability.complexGaussianRealCovariance_inr_inr, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Sum.inr.injEq]
      by_cases hij : i = j <;> simp [hij]

/-- **Chi-squared energy law**: under $\mathcal{CN}(\mathbf{0}, v\mathbf{I}_I)$ with $v > 0$,
the total received energy $E_m(n) = \sum_{i=1}^I |y_{W_m}^i(n)|^2$ has the scaled chi-squared
distribution $(v / 2) \chi^2_{2I}$. -/
theorem map_singleAntennaEnergyStat {I : ℕ} {v : ℝ} (hv : 0 < v) :
    (singleAntennaObsMeasure I v).map (singleAntennaEnergyStat I) =
      (TauCeti.Probability.chiSquaredMeasure (2 * I)).map ((v / 2) * ·) := by
  let vNN : ℝ≥0 := ⟨v / 2, by positivity⟩
  have hsqrt : (Real.sqrt (v / 2)) ^ 2 = v / 2 := Real.sq_sqrt (by positivity)
  have hgauss : multivariateGaussian (0 : EuclideanSpace ℝ (Fin I ⊕ Fin I))
      (TauCeti.Probability.complexGaussianRealCovariance
        ((v : ℂ) • (1 : Matrix (Fin I) (Fin I) ℂ))) =
      ((Measure.pi fun _ : Fin I ⊕ Fin I ↦ gaussianReal 0 1).map (WithLp.toLp 2)).map
        (fun z : EuclideanSpace ℝ (Fin I ⊕ Fin I) ↦ (0 : EuclideanSpace ℝ (Fin I ⊕ Fin I)) +
          Real.sqrt (v / 2) • z) := by
    have h1 : (Measure.pi fun _ : Fin I ⊕ Fin I ↦ gaussianReal 0 1).map (WithLp.toLp 2) =
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin I ⊕ Fin I)) 1 := by
      rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0]; simp
    rw [h1, TauCeti.Probability.map_add_smul_multivariateGaussian 0 Matrix.PosSemidef.one 0
      (Real.sqrt (v / 2)), smul_zero, add_zero, hsqrt, complexGaussianRealCovariance_scalar]
  have hpi : (singleAntennaObsMeasure I v).map (TauCeti.complexToRealPi (Fin I)) =
      Measure.pi fun _ : Fin I ⊕ Fin I ↦ gaussianReal 0 vNN := by
    rw [singleAntennaObsMeasure_def, TauCeti.Probability.properComplexGaussianMeasure_def,
      Measure.map_map (by fun_prop) (by fun_prop), map_zero, hgauss,
      Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    simp only [Function.comp_assoc]
    have hcomp : ((TauCeti.complexToRealPi (Fin I)) ∘
        (⇑(TauCeti.complexToRealEuclidean (Fin I)).symm ∘
        ((fun z : EuclideanSpace ℝ (Fin I ⊕ Fin I) ↦ (0 : EuclideanSpace ℝ (Fin I ⊕ Fin I)) +
          Real.sqrt (v / 2) • z) ∘ WithLp.toLp 2))) =
        fun (x : Fin I ⊕ Fin I → ℝ) k ↦ Real.sqrt (v / 2) * x k := by
      funext x k; cases k <;> simp
    have hv_eq : gaussianReal 0 vNN = (gaussianReal 0 1).map (Real.sqrt (v / 2) * ·) := by
      rw [gaussianReal_map_const_mul, mul_zero, mul_one]
      exact congrArg (gaussianReal 0) (NNReal.coe_injective hsqrt.symm)
    have hsf : ∀ _ : Fin I ⊕ Fin I, SigmaFinite ((gaussianReal 0 1).map (Real.sqrt (v / 2) * ·)) :=
      fun _ ↦ by rw [← hv_eq]; infer_instance
    rw [hcomp]
    simp only [hv_eq]
    exact Measure.pi_map_pi fun _ ↦ (measurable_const_mul _).aemeasurable
  have henergy : singleAntennaEnergyStat I =
      (fun x : Fin I ⊕ Fin I → ℝ ↦ ∑ k, x k ^ 2) ∘ TauCeti.complexToRealPi (Fin I) := by
    funext y
    simp only [Function.comp_apply, singleAntennaEnergyStat_def, Fintype.sum_sum_type,
      TauCeti.complexToRealPi_apply, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib,
      Complex.normSq_apply, sq]
  rw [henergy, ← Measure.map_map (by fun_prop) (by fun_prop), hpi,
    TauCeti.Probability.map_sum_sq_pi_gaussianReal vNN,
    show ((Fintype.card (Fin I ⊕ Fin I) : ℕ) : ℝ) = 2 * (I : ℝ) by simp [two_mul]]
  rfl

/-! ### False Alarm, Miss Detection, and Detection Error Probability -/

/-- False alarm probability $P_{\mathrm{FA}} = \Pr\{E_m(n) \ge \zeta \mid \mathcal{H}_0\}$. -/
def singleAntennaFap (I : ℕ) (v0 v1 : ℝ) : ℝ :=
  (singleAntennaObsMeasure I v0).real
    {y | singleAntennaThreshold I v0 v1 ≤ singleAntennaEnergyStat I y}

/-- Definitional unfolding of `singleAntennaFap`. -/
theorem singleAntennaFap_def (I : ℕ) (v0 v1 : ℝ) :
    singleAntennaFap I v0 v1 =
      (singleAntennaObsMeasure I v0).real
        {y | singleAntennaThreshold I v0 v1 ≤ singleAntennaEnergyStat I y} := rfl

/-- Miss detection probability $P_{\mathrm{MD}} = \Pr\{E_m(n) < \zeta \mid \mathcal{H}_1\}$. -/
def singleAntennaMdp (I : ℕ) (v0 v1 : ℝ) : ℝ :=
  (singleAntennaObsMeasure I v1).real
    {y | singleAntennaEnergyStat I y < singleAntennaThreshold I v0 v1}

/-- Definitional unfolding of `singleAntennaMdp`. -/
theorem singleAntennaMdp_def (I : ℕ) (v0 v1 : ℝ) :
    singleAntennaMdp I v0 v1 =
      (singleAntennaObsMeasure I v1).real
        {y | singleAntennaEnergyStat I y < singleAntennaThreshold I v0 v1} := rfl

/-- Total detection error probability $\xi = P_{\mathrm{FA}} + P_{\mathrm{MD}}$. -/
def singleAntennaDep (I : ℕ) (v0 v1 : ℝ) : ℝ :=
  singleAntennaFap I v0 v1 + singleAntennaMdp I v0 v1

/-- Definitional unfolding of `singleAntennaDep`. -/
theorem singleAntennaDep_def (I : ℕ) (v0 v1 : ℝ) :
    singleAntennaDep I v0 v1 = singleAntennaFap I v0 v1 + singleAntennaMdp I v0 v1 := rfl

/-- Under equal variances $v_1 = v_0$, the detection error probability equals $1$. -/
@[simp]
theorem singleAntennaDep_self (I : ℕ) (v0 : ℝ) :
    singleAntennaDep I v0 v0 = 1 := by
  rw [singleAntennaDep_def, singleAntennaFap_def, singleAntennaMdp_def]
  have hmeas : MeasurableSet {y : Fin I → ℂ |
      singleAntennaThreshold I v0 v0 ≤ singleAntennaEnergyStat I y} :=
    measurableSet_le measurable_const (measurable_singleAntennaEnergyStat I)
  have hcompl : {y : Fin I → ℂ |
      singleAntennaEnergyStat I y < singleAntennaThreshold I v0 v0} =
      {y : Fin I → ℂ | singleAntennaThreshold I v0 v0 ≤ singleAntennaEnergyStat I y}ᶜ := by
    ext y; simp
  rw [hcompl, measureReal_add_measureReal_compl hmeas, probReal_univ]

private lemma measureReal_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {f : α → β} (hf : Measurable f) {s : Set β} (hs : MeasurableSet s) :
    (μ.map f).real s = μ.real (f ⁻¹' s) := by
  simp only [Measure.real, Measure.map_apply hf hs]

private lemma singleAntennaObsMeasure_real_lt {I : ℕ} {v : ℝ} (hI : 1 ≤ I) (hv : 0 < v)
    (c : ℝ) :
    (singleAntennaObsMeasure I v).real {y | singleAntennaEnergyStat I y < c} =
      TauCeti.regularizedGamma I (c / v) := by
  have hI_pos : (0 : ℝ) < 2 * (I : ℝ) := by positivity
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure (2 * I)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hI_pos.le
  let _ : NullSingletonClass (TauCeti.Probability.chiSquaredMeasure (2 * I)) :=
    TauCeti.Probability.nullSingletonClass_chiSquaredMeasure hI_pos
  have hpre : ((v / 2) * ·) ⁻¹' Iio c = Iio (2 * c / v) := by
    ext x
    simp only [mem_preimage, mem_Iio, lt_div_iff₀ hv]
    constructor <;> intro h <;> linarith
  have hae : Iio (2 * c / v) =ᵐ[TauCeti.Probability.chiSquaredMeasure (2 * I)]
      Iic (2 * c / v) := Iio_ae_eq_Iic
  rw [show {y : Fin I → ℂ | singleAntennaEnergyStat I y < c} =
      (singleAntennaEnergyStat I) ⁻¹' Iio c from rfl,
    ← measureReal_map (singleAntennaObsMeasure I v) (measurable_singleAntennaEnergyStat I)
      measurableSet_Iio,
    map_singleAntennaEnergyStat hv,
    measureReal_map (TauCeti.Probability.chiSquaredMeasure (2 * I))
      (measurable_const_mul (v / 2)) measurableSet_Iio,
    hpre, measureReal_congr hae, ← cdf_eq_real,
    TauCeti.Probability.cdf_chiSquaredMeasure_eq hI_pos,
    show (2 * (I : ℝ)) / 2 = (I : ℝ) by ring, show (2 * c / v) / 2 = c / v by ring]

/-- Closed-form false alarm probability $P_{\mathrm{FA}} = 1 - P(I, \zeta / v_0)$ for $I \ge 1$
and $v_0 > 0$. -/
theorem singleAntennaFap_eq {I : ℕ} {v0 : ℝ} (hI : 1 ≤ I) (hv0 : 0 < v0) (v1 : ℝ) :
    singleAntennaFap I v0 v1 =
      1 - TauCeti.regularizedGamma I (singleAntennaThreshold I v0 v1 / v0) := by
  let ζ := singleAntennaThreshold I v0 v1
  have hmeas : MeasurableSet {y : Fin I → ℂ | singleAntennaEnergyStat I y < ζ} :=
    measurableSet_lt (measurable_singleAntennaEnergyStat I) measurable_const
  have hcompl : {y : Fin I → ℂ | ζ ≤ singleAntennaEnergyStat I y} =
      {y : Fin I → ℂ | singleAntennaEnergyStat I y < ζ}ᶜ := by ext y; simp
  rw [singleAntennaFap_def, hcompl, probReal_compl_eq_one_sub hmeas,
    singleAntennaObsMeasure_real_lt hI hv0 ζ]

/-- Closed-form miss detection probability $P_{\mathrm{MD}} = P(I, \zeta / v_1)$ for $I \ge 1$
and $v_1 > 0$. -/
theorem singleAntennaMdp_eq {I : ℕ} (v0 : ℝ) {v1 : ℝ} (hI : 1 ≤ I) (hv1 : 0 < v1) :
    singleAntennaMdp I v0 v1 =
      TauCeti.regularizedGamma I (singleAntennaThreshold I v0 v1 / v1) :=
  singleAntennaObsMeasure_real_lt hI hv1 (singleAntennaThreshold I v0 v1)

/-- Closed-form detection error probability $\xi = 1 + P(I, \zeta / v_1) - P(I, \zeta / v_0)$
for $I \ge 1$ and $v_0, v_1 > 0$. -/
theorem singleAntennaDep_eq {I : ℕ} {v0 v1 : ℝ} (hI : 1 ≤ I) (hv0 : 0 < v0) (hv1 : 0 < v1) :
    singleAntennaDep I v0 v1 =
      1 + TauCeti.regularizedGamma I (singleAntennaThreshold I v0 v1 / v1) -
        TauCeti.regularizedGamma I (singleAntennaThreshold I v0 v1 / v0) := by
  rw [singleAntennaDep_def, singleAntennaFap_eq hI hv0 v1, singleAntennaMdp_eq v0 hI hv1]; ring

/-! ### SINR Parameterization, Monotonicity, and Bisection Threshold -/

/-- Detection error probability as a function of the single-antenna detection SINR $\gamma \ge 0$,
extended by $1$ for $\gamma \le 0$. -/
def singleAntennaDepOfSinr (I : ℕ) (γ : ℝ) : ℝ :=
  if 0 < γ then
    1 - TauCeti.regularizedGamma I ((I : ℝ) * (1 + γ) * Real.log (1 + γ) / γ) +
      TauCeti.regularizedGamma I ((I : ℝ) * Real.log (1 + γ) / γ)
  else 1

/-- Definitional unfolding of `singleAntennaDepOfSinr`. -/
theorem singleAntennaDepOfSinr_def (I : ℕ) (γ : ℝ) :
    singleAntennaDepOfSinr I γ =
      if 0 < γ then
        1 - TauCeti.regularizedGamma I ((I : ℝ) * (1 + γ) * Real.log (1 + γ) / γ) +
          TauCeti.regularizedGamma I ((I : ℝ) * Real.log (1 + γ) / γ)
      else 1 := rfl

/-- At nonpositive SINR $\gamma \le 0$, the detection error probability equals $1$. -/
theorem singleAntennaDepOfSinr_of_nonpos (I : ℕ) {γ : ℝ} (hγ : γ ≤ 0) :
    singleAntennaDepOfSinr I γ = 1 :=
  ite_eq_right (not_lt.mpr hγ)

/-- At zero SINR, the detection error probability equals $1$. -/
@[simp]
theorem singleAntennaDepOfSinr_zero (I : ℕ) :
    singleAntennaDepOfSinr I 0 = 1 :=
  singleAntennaDepOfSinr_of_nonpos I le_rfl

/-- For $I \ge 1$ and $0 < v_0 < v_1$, the variance-based DEP equals `singleAntennaDepOfSinr`
evaluated at the SINR $\gamma = (v_1 - v_0) / v_0$. -/
theorem singleAntennaDep_eq_ofSinr {I : ℕ} {v0 v1 : ℝ} (hI : 1 ≤ I) (hv0 : 0 < v0)
    (hv01 : v0 < v1) :
    singleAntennaDep I v0 v1 = singleAntennaDepOfSinr I ((v1 - v0) / v0) := by
  have hv1 : 0 < v1 := hv0.trans hv01
  have hγ : 0 < (v1 - v0) / v0 := div_pos (sub_pos.mpr hv01) hv0
  have h1γ : 1 + (v1 - v0) / v0 = v1 / v0 := by field_simp; ring
  have hdiff : 1 / v0 - 1 / v1 = (v1 - v0) / (v0 * v1) := by field_simp
  have hζ0 : singleAntennaThreshold I v0 v1 / v0 =
      (I : ℝ) * (1 + (v1 - v0) / v0) * Real.log (1 + (v1 - v0) / v0) / ((v1 - v0) / v0) := by
    rw [singleAntennaThreshold_def, h1γ, hdiff]; field_simp
  have hζ1 : singleAntennaThreshold I v0 v1 / v1 =
      (I : ℝ) * Real.log (1 + (v1 - v0) / v0) / ((v1 - v0) / v0) := by
    rw [singleAntennaThreshold_def, h1γ, hdiff]; field_simp
  rw [singleAntennaDep_eq hI hv0 hv1, singleAntennaDepOfSinr_def, ite_eq_left hγ, hζ0, hζ1]; ring

/-- The lower incomplete-gamma integration limit $I\ln(1 + \gamma)/\gamma$ is strictly positive
for all $I \ge 1$ and $\gamma > 0$. -/
theorem erratum2_lower_limit_pos {I : ℕ} {γ : ℝ} (hI : 1 ≤ I) (hγ : 0 < γ) :
    0 < (I : ℝ) * Real.log (1 + γ) / γ := by
  have hlog : 0 < Real.log (1 + γ) := Real.log_pos (by linarith)
  positivity

/-- Counterexample falsifying the inequality $I\ln(1 + \gamma)/\gamma \le 0$ written in the
source proof before differentiation. -/
theorem erratum2_counterexample :
    ¬ (∀ (I : ℕ) (γ : ℝ), 1 ≤ I → 0 < γ → (I : ℝ) * Real.log (1 + γ) / γ ≤ 0) := by
  intro h
  linarith [erratum2_lower_limit_pos (I := 1) (γ := 1) le_rfl zero_lt_one,
    h 1 1 le_rfl zero_lt_one]

private lemma hasDerivAt_log_one_add {γ : ℝ} (hγ : 0 < γ) :
    HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) ((1 + γ)⁻¹ * 1) γ :=
  (Real.hasDerivAt_log (by linarith)).comp γ ((hasDerivAt_id γ).const_add (1 : ℝ))

/-- Derivative of the lower incomplete-gamma integration limit
$\gamma \mapsto I\ln(1+\gamma)/\gamma$ for $\gamma > 0$. -/
theorem hasDerivAt_singleAntennaLowerLimit (I : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    HasDerivAt (fun x : ℝ ↦ (I : ℝ) * Real.log (1 + x) / x)
      ((I : ℝ) * (γ / (1 + γ) - Real.log (1 + γ)) / γ ^ 2) γ := by
  refine (((hasDerivAt_log_one_add hγ).const_mul (I : ℝ)).div (hasDerivAt_id γ)
    hγ.ne').congr_deriv ?_
  simp only [id_eq]; field_simp

/-- The derivative of $I\ln(1 + \gamma)/\gamma$ with respect to $\gamma$ is strictly negative for
all $I \ge 1$ and $\gamma > 0$. -/
theorem erratum2_deriv_lower_limit_neg {I : ℕ} {γ : ℝ} (hI : 1 ≤ I) (hγ : 0 < γ) :
    (I : ℝ) * (γ / (1 + γ) - Real.log (1 + γ)) / γ ^ 2 < 0 := by
  have h1γ : 0 < 1 + γ := by linarith
  have hlt := Real.log_lt_sub_one_of_pos (inv_pos.mpr h1γ)
    (fun h ↦ by linarith [inv_eq_one.mp h])
  rw [Real.log_inv] at hlt
  have hsub : γ / (1 + γ) - Real.log (1 + γ) < 0 := by
    have : (1 + γ)⁻¹ - 1 = -(γ / (1 + γ)) := by field_simp; ring
    linarith
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hsub) (sq_pos_of_pos hγ)

private def sinrLowerLimit (I : ℕ) (γ : ℝ) : ℝ :=
  (I : ℝ) * Real.log (1 + γ) / γ

private def sinrUpperLimit (I : ℕ) (γ : ℝ) : ℝ :=
  (I : ℝ) * (1 + γ) * Real.log (1 + γ) / γ

private lemma hasDerivAt_singleAntennaUpperLimit (I : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    HasDerivAt (sinrUpperLimit I) ((I : ℝ) * (γ - Real.log (1 + γ)) / γ ^ 2) γ := by
  have heq : sinrUpperLimit I = fun x : ℝ ↦ sinrLowerLimit I x + (I : ℝ) * Real.log (1 + x) := by
    funext x
    by_cases hx : x = 0
    · simp [sinrUpperLimit, sinrLowerLimit, hx]
    · simp only [sinrUpperLimit, sinrLowerLimit]; field_simp
  rw [heq]
  refine ((hasDerivAt_singleAntennaLowerLimit I hγ).add
    ((hasDerivAt_log_one_add hγ).const_mul (I : ℝ))).congr_deriv ?_
  field_simp; ring

/-- Differentiability and closed-form derivative of `singleAntennaDepOfSinr I` for $I \ge 1$ and
$\gamma > 0$. -/
theorem hasDerivAt_singleAntennaDepOfSinr {I : ℕ} {γ : ℝ} (hI : 1 ≤ I) (hγ : 0 < γ) :
    HasDerivAt (singleAntennaDepOfSinr I)
      (-(((I : ℝ) * Real.log (1 + γ) / γ) ^ ((I : ℝ) - 1) *
        Real.exp (-((I : ℝ) * Real.log (1 + γ) / γ)) / Real.Gamma I) *
        ((I : ℝ) * Real.log (1 + γ) / ((1 + γ) * γ))) γ := by
  have hI_pos : (0 : ℝ) < (I : ℝ) := by positivity
  have h1γ : 0 < 1 + γ := by linarith
  set a : ℝ := sinrLowerLimit I γ
  set b : ℝ := sinrUpperLimit I γ
  have hb_eq : b = (1 + γ) * a := by simp only [a, b, sinrLowerLimit, sinrUpperLimit]; ring
  have ha_pos : 0 < a := erratum2_lower_limit_pos hI hγ
  have hb_pos : 0 < b := by rw [hb_eq]; positivity
  have hPa := (TauCeti.hasDerivAt_regularizedGamma hI_pos ha_pos).comp γ
    (hasDerivAt_singleAntennaLowerLimit I hγ)
  have hPb := (TauCeti.hasDerivAt_regularizedGamma hI_pos hb_pos).comp γ
    (hasDerivAt_singleAntennaUpperLimit I hγ)
  have hcomb := ((hasDerivAt_const γ (1 : ℝ)).sub hPb).add hPa
  have hrel : b ^ ((I : ℝ) - 1) * Real.exp (-b) =
      a ^ ((I : ℝ) - 1) * Real.exp (-a) * (1 + γ)⁻¹ := by
    have hexp_eq : Real.exp (-b) = Real.exp (-a) * ((1 + γ) ^ I)⁻¹ := by
      have harg : -b = -a + -(I : ℝ) * Real.log (1 + γ) := by
        simp only [a, b, sinrLowerLimit, sinrUpperLimit]; field_simp; ring
      rw [harg, Real.exp_add, mul_comm (-(I : ℝ)), ← Real.rpow_def_of_pos h1γ,
        Real.rpow_neg h1γ.le, Real.rpow_natCast]
    have hpow_eq : ((1 + γ) * a) ^ ((I : ℝ) - 1) = (1 + γ) ^ (I - 1) * a ^ ((I : ℝ) - 1) := by
      rw [Real.mul_rpow h1γ.le ha_pos.le,
        show (I : ℝ) - 1 = ((I - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hI, Nat.cast_one],
        Real.rpow_natCast]
    have hpow_succ : (1 + γ) ^ I = (1 + γ) ^ (I - 1) * (1 + γ) := by
      conv_lhs => rw [← Nat.sub_add_cancel hI, pow_succ]
    rw [hexp_eq, hb_eq, hpow_eq, hpow_succ, mul_inv]
    calc (1 + γ) ^ (I - 1) * a ^ ((I : ℝ) - 1) *
          (Real.exp (-a) * (((1 + γ) ^ (I - 1))⁻¹ * (1 + γ)⁻¹))
        = a ^ ((I : ℝ) - 1) * Real.exp (-a) * (1 + γ)⁻¹ *
            ((1 + γ)⁻¹ * (1 + γ)) ^ (I - 1) := by rw [mul_pow]; ring
      _ = a ^ ((I : ℝ) - 1) * Real.exp (-a) * (1 + γ)⁻¹ := by
          rw [inv_mul_cancel₀ h1γ.ne', one_pow, mul_one]
  have hderiv_eq :
      0 - (b ^ ((I : ℝ) - 1) * Real.exp (-b) / Real.Gamma I) *
          ((I : ℝ) * (γ - Real.log (1 + γ)) / γ ^ 2) +
        (a ^ ((I : ℝ) - 1) * Real.exp (-a) / Real.Gamma I) *
          ((I : ℝ) * (γ / (1 + γ) - Real.log (1 + γ)) / γ ^ 2) =
      -(a ^ ((I : ℝ) - 1) * Real.exp (-a) / Real.Gamma I) *
        ((I : ℝ) * Real.log (1 + γ) / ((1 + γ) * γ)) := by
    rw [hrel]
    have hGamma : Real.Gamma I ≠ 0 := (Real.Gamma_pos_of_pos hI_pos).ne'
    field_simp; ring
  rw [hderiv_eq] at hcomb
  refine hcomb.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hγ] with x hx
  rw [singleAntennaDepOfSinr_def, ite_eq_left hx]; rfl

/-- `singleAntennaDepOfSinr I` is continuous on $[0, \infty)$ for every $I \ge 0$, including
right-continuity at $\gamma = 0$. -/
theorem continuousOn_singleAntennaDepOfSinr (I : ℕ) :
    ContinuousOn (singleAntennaDepOfSinr I) (Ici 0) := by
  intro γ hγ
  rcases eq_or_lt_of_le (mem_Ici.mp hγ) with rfl | hγ_pos
  · have hslope : Tendsto (fun t : ℝ ↦ Real.log (1 + t) / t) (𝓝[>] 0) (𝓝 1) := by
      have hd : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) ((1 + 0)⁻¹ * 1) (0 : ℝ) :=
        (Real.hasDerivAt_log (by norm_num)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add 1)
      have hd1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) 1 (0 : ℝ) := by simpa using hd
      simpa [div_eq_inv_mul] using hd1.tendsto_slope_zero_right
    have ha : Tendsto (sinrLowerLimit I) (𝓝[>] 0) (𝓝 (I : ℝ)) := by
      unfold sinrLowerLimit
      simpa [mul_div_assoc] using (tendsto_const_nhds (x := (I : ℝ))).mul hslope
    have hb : Tendsto (sinrUpperLimit I) (𝓝[>] 0) (𝓝 (I : ℝ)) := by
      have h1 : Tendsto (fun t : ℝ ↦ 1 + t) (𝓝[>] 0) (𝓝 1) := by
        have hc : ContinuousWithinAt (fun t : ℝ ↦ 1 + t) (Ioi 0) 0 :=
          (continuousAt_const.add continuousAt_id).continuousWithinAt
        rwa [ContinuousWithinAt, add_zero] at hc
      have heq : sinrUpperLimit I = fun t : ℝ ↦ (1 + t) * sinrLowerLimit I t := by
        funext t; simp [sinrUpperLimit, sinrLowerLimit]; ring
      rw [heq]; simpa using h1.mul ha
    have hPa : Tendsto (fun t : ℝ ↦ TauCeti.regularizedGamma I (sinrLowerLimit I t))
        (𝓝[>] 0) (𝓝 (TauCeti.regularizedGamma I I)) :=
      (TauCeti.continuous_regularizedGamma (I : ℝ)).continuousAt.tendsto.comp ha
    have hPb : Tendsto (fun t : ℝ ↦ TauCeti.regularizedGamma I (sinrUpperLimit I t))
        (𝓝[>] 0) (𝓝 (TauCeti.regularizedGamma I I)) :=
      (TauCeti.continuous_regularizedGamma (I : ℝ)).continuousAt.tendsto.comp hb
    have hlim : Tendsto (singleAntennaDepOfSinr I) (𝓝[>] 0) (𝓝 1) := by
      have h1 : Tendsto (fun t : ℝ ↦ 1 - TauCeti.regularizedGamma I (sinrUpperLimit I t) +
          TauCeti.regularizedGamma I (sinrLowerLimit I t)) (𝓝[>] 0) (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hPb |>.add hPa
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (ite_eq_left (mem_Ioi.mp ht)).symm
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, singleAntennaDepOfSinr_zero]
    exact hlim
  · have h1x : ContinuousAt (fun x : ℝ ↦ 1 + x) γ := continuousAt_const.add continuousAt_id
    have hlogx : ContinuousAt (fun x : ℝ ↦ Real.log (1 + x)) γ :=
      (Real.continuousAt_log (by linarith)).comp h1x
    have hcont : ContinuousAt (fun x : ℝ ↦ 1 - TauCeti.regularizedGamma I (sinrUpperLimit I x) +
        TauCeti.regularizedGamma I (sinrLowerLimit I x)) γ :=
      (continuousAt_const.sub ((TauCeti.continuous_regularizedGamma I).continuousAt.comp
        (((continuousAt_const.mul h1x).mul hlogx).div continuousAt_id hγ_pos.ne'))).add
        ((TauCeti.continuous_regularizedGamma I).continuousAt.comp
          ((continuousAt_const.mul hlogx).div continuousAt_id hγ_pos.ne'))
    have heq : singleAntennaDepOfSinr I =ᶠ[𝓝 γ]
        fun x : ℝ ↦ 1 - TauCeti.regularizedGamma I (sinrUpperLimit I x) +
          TauCeti.regularizedGamma I (sinrLowerLimit I x) := by
      filter_upwards [eventually_gt_nhds hγ_pos] with x hx
      exact ite_eq_left hx
    exact (hcont.congr_of_eventuallyEq heq).continuousWithinAt

/-- **Strict monotonicity of single-antenna DEP**: for $I \ge 1$, `singleAntennaDepOfSinr I` is
strictly decreasing on $[0, \infty)$. -/
theorem strictAntiOn_singleAntennaDepOfSinr {I : ℕ} (hI : 1 ≤ I) :
    StrictAntiOn (singleAntennaDepOfSinr I) (Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) (continuousOn_singleAntennaDepOfSinr I) ?_
  intro γ hγ
  have hγ_pos : 0 < γ := by simpa [interior_Ici] using hγ
  rw [(hasDerivAt_singleAntennaDepOfSinr hI hγ_pos).deriv]
  have hI_pos : (0 : ℝ) < (I : ℝ) := by positivity
  have h1γ : 0 < 1 + γ := by linarith
  have ha_pos : 0 < (I : ℝ) * Real.log (1 + γ) / γ := erratum2_lower_limit_pos hI hγ_pos
  have hlog_pos : 0 < Real.log (1 + γ) := Real.log_pos (by linarith)
  have hGamma_pos : 0 < Real.Gamma I := Real.Gamma_pos_of_pos hI_pos
  linarith [show 0 < (((I : ℝ) * Real.log (1 + γ) / γ) ^ ((I : ℝ) - 1) *
    Real.exp (-((I : ℝ) * Real.log (1 + γ) / γ)) / Real.Gamma I) *
    ((I : ℝ) * Real.log (1 + γ) / ((1 + γ) * γ)) by positivity]

/-- For $I \ge 1$, `singleAntennaDepOfSinr I` is antitone on $[0, \infty)$. -/
theorem antitoneOn_singleAntennaDepOfSinr {I : ℕ} (hI : 1 ≤ I) :
    AntitoneOn (singleAntennaDepOfSinr I) (Ici 0) :=
  (strictAntiOn_singleAntennaDepOfSinr hI).antitoneOn

/-- As the detection SINR $\gamma \to \infty$ (with $I \ge 1$), the single-antenna detection error
probability tends to $0$. -/
theorem tendsto_singleAntennaDepOfSinr_atTop {I : ℕ} (hI : 1 ≤ I) :
    Tendsto (singleAntennaDepOfSinr I) atTop (𝓝 0) := by
  have hI_pos : (0 : ℝ) < (I : ℝ) := by positivity
  have hshift : Tendsto (fun γ : ℝ ↦ γ + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_id
  have hlog_div : Tendsto (fun γ : ℝ ↦ Real.log (1 + γ) / γ) atTop (𝓝 0) := by
    refine ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hshift).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ _
    simp only [Function.comp_apply, pow_one, one_mul]; ring_nf
  have ha : Tendsto (sinrLowerLimit I) atTop (𝓝 0) := by
    unfold sinrLowerLimit
    simpa [mul_div_assoc] using (tendsto_const_nhds (x := (I : ℝ))).mul hlog_div
  have hb : Tendsto (sinrUpperLimit I) atTop atTop := by
    have h1 : Tendsto (fun γ : ℝ ↦ Real.log (1 + γ)) atTop atTop := by
      have hcomp : Tendsto (fun γ : ℝ ↦ Real.log (γ + 1)) atTop atTop :=
        Real.tendsto_log_atTop.comp hshift
      simpa only [add_comm] using hcomp
    refine tendsto_atTop_mono' atTop ?_ (Tendsto.const_mul_atTop hI_pos h1)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
    have hge1 : 1 ≤ (1 + γ) / γ := (one_le_div hγ).mpr (by linarith)
    calc (I : ℝ) * Real.log (1 + γ)
        = (I : ℝ) * Real.log (1 + γ) * 1 := (mul_one _).symm
      _ ≤ (I : ℝ) * Real.log (1 + γ) * ((1 + γ) / γ) :=
          mul_le_mul_of_nonneg_left hge1 (mul_nonneg hI_pos.le (Real.log_nonneg (by linarith)))
      _ = sinrUpperLimit I γ := by simp [sinrUpperLimit]; ring
  have hPa : Tendsto (fun γ : ℝ ↦ TauCeti.regularizedGamma I (sinrLowerLimit I γ))
      atTop (𝓝 0) := by
    rw [← TauCeti.regularizedGamma_eq_zero_of_nonpos_right (I : ℝ) le_rfl]
    exact (TauCeti.continuous_regularizedGamma I).continuousAt.tendsto.comp ha
  have hPb : Tendsto (fun γ : ℝ ↦ TauCeti.regularizedGamma I (sinrUpperLimit I γ))
      atTop (𝓝 1) := (TauCeti.tendsto_regularizedGamma_atTop hI_pos).comp hb
  have hlim : Tendsto (fun γ : ℝ ↦ 1 - TauCeti.regularizedGamma I (sinrUpperLimit I γ) +
      TauCeti.regularizedGamma I (sinrLowerLimit I γ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hPb |>.add hPa
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
  exact (ite_eq_left hγ).symm

/-- **Existence and uniqueness of the bisection SINR threshold**: for $I \ge 1$ and
$\varepsilon \in (0, 1)$, there exists a unique $\gamma > 0$ solving
$\xi(\gamma) = 1 - \varepsilon$. -/
theorem exists_unique_gammaMax1 {I : ℕ} {eps : ℝ} (hI : 1 ≤ I) (heps0 : 0 < eps)
    (heps1 : eps < 1) :
    ∃! γ : ℝ, 0 < γ ∧ singleAntennaDepOfSinr I γ = 1 - eps := by
  obtain ⟨B, hB⟩ := ((tendsto_singleAntennaDepOfSinr_atTop hI).eventually
    (Iio_mem_nhds (sub_pos.mpr heps1))).and (eventually_gt_atTop (0 : ℝ)) |>.exists
  have hmem : 1 - eps ∈ Icc (singleAntennaDepOfSinr I B) (singleAntennaDepOfSinr I 0) := by
    rw [singleAntennaDepOfSinr_zero]; exact ⟨hB.1.le, by linarith⟩
  obtain ⟨γ, hγ_mem, hγ_eq⟩ := intermediate_value_Icc' hB.2.le
    ((continuousOn_singleAntennaDepOfSinr I).mono Icc_subset_Ici_self) hmem
  have hγ_pos : 0 < γ := by
    rcases eq_or_lt_of_le hγ_mem.1 with rfl | hpos
    · rw [singleAntennaDepOfSinr_zero] at hγ_eq; linarith
    · exact hpos
  exact ⟨γ, ⟨hγ_pos, hγ_eq⟩, fun γ' hγ' ↦ (strictAntiOn_singleAntennaDepOfSinr hI).injOn
    (mem_Ici.mpr hγ'.1.le) (mem_Ici.mpr hγ_pos.le) (hγ'.2.trans hγ_eq.symm)⟩

/-- Maximum admissible single-antenna detection SINR $\gamma_{\max,1}$ solving
$\xi(\gamma_{\max,1}) = 1 - \varepsilon$ for $I \ge 1$ and $\varepsilon \in (0, 1)$,
defaulting to $0$ outside that parameter regime. -/
def gammaMax1 (I : ℕ) (eps : ℝ) : ℝ :=
  if h : 1 ≤ I ∧ 0 < eps ∧ eps < 1 then
    Classical.choose (exists_unique_gammaMax1 h.1 h.2.1 h.2.2).exists
  else 0

/-- Definitional unfolding of `gammaMax1`. -/
theorem gammaMax1_def (I : ℕ) (eps : ℝ) :
    gammaMax1 I eps =
      if h : 1 ≤ I ∧ 0 < eps ∧ eps < 1 then
        Classical.choose (exists_unique_gammaMax1 h.1 h.2.1 h.2.2).exists
      else 0 := rfl

/-- The covert SINR threshold $\gamma_{\max,1}$ is strictly positive for $I \ge 1$ and
$\varepsilon \in (0, 1)$. -/
theorem gammaMax1_pos {I : ℕ} {eps : ℝ} (hI : 1 ≤ I) (heps0 : 0 < eps) (heps1 : eps < 1) :
    0 < gammaMax1 I eps := by
  have h : 1 ≤ I ∧ 0 < eps ∧ eps < 1 := ⟨hI, heps0, heps1⟩
  rw [gammaMax1_def, dite_eq_left h]
  exact (Classical.choose_spec (exists_unique_gammaMax1 h.1 h.2.1 h.2.2).exists).1

/-- The covert SINR threshold $\gamma_{\max,1}$ satisfies
$\xi(\gamma_{\max,1}) = 1 - \varepsilon$. -/
theorem singleAntennaDepOfSinr_gammaMax1 {I : ℕ} {eps : ℝ} (hI : 1 ≤ I) (heps0 : 0 < eps)
    (heps1 : eps < 1) :
    singleAntennaDepOfSinr I (gammaMax1 I eps) = 1 - eps := by
  have h : 1 ≤ I ∧ 0 < eps ∧ eps < 1 := ⟨hI, heps0, heps1⟩
  rw [gammaMax1_def, dite_eq_left h]
  exact (Classical.choose_spec (exists_unique_gammaMax1 h.1 h.2.1 h.2.2).exists).2

/-- Uniqueness characterization of $\gamma_{\max,1}$: any $\gamma > 0$ solving
$\xi(\gamma) = 1 - \varepsilon$ equals `gammaMax1 I eps`. -/
theorem gammaMax1_unique {I : ℕ} {eps : ℝ} (hI : 1 ≤ I) (heps0 : 0 < eps) (heps1 : eps < 1)
    {γ : ℝ} (hγ : 0 < γ) (heq : singleAntennaDepOfSinr I γ = 1 - eps) :
    γ = gammaMax1 I eps :=
  (strictAntiOn_singleAntennaDepOfSinr hI).injOn
    (mem_Ici.mpr hγ.le) (mem_Ici.mpr (gammaMax1_pos hI heps0 heps1).le)
    (heq.trans (singleAntennaDepOfSinr_gammaMax1 hI heps0 heps1).symm)

/-- **Equivalent SINR covertness constraint**: for $I \ge 1$, $\varepsilon \in (0, 1)$, and
$\gamma \ge 0$, the covertness constraint $\xi(\gamma) \ge 1 - \varepsilon$ is equivalent to
$\gamma \le \gamma_{\max,1}$. -/
theorem singleAntennaDepOfSinr_ge_iff_le_gammaMax1 {I : ℕ} {eps : ℝ} (hI : 1 ≤ I)
    (heps0 : 0 < eps) (heps1 : eps < 1) {γ : ℝ} (hγ : 0 ≤ γ) :
    1 - eps ≤ singleAntennaDepOfSinr I γ ↔ γ ≤ gammaMax1 I eps := by
  rw [← singleAntennaDepOfSinr_gammaMax1 hI heps0 heps1]
  exact (strictAntiOn_singleAntennaDepOfSinr hI).le_iff_ge
    (mem_Ici.mpr (gammaMax1_pos hI heps0 heps1).le) (mem_Ici.mpr hγ)

/-- Variance-level equivalence of the single-antenna covertness constraint for $0 < v_0 \le v_1$. -/
theorem singleAntennaDep_ge_iff_sinr_le_gammaMax1 {I : ℕ} {eps v0 v1 : ℝ} (hI : 1 ≤ I)
    (heps0 : 0 < eps) (heps1 : eps < 1) (hv0 : 0 < v0) (hv01 : v0 ≤ v1) :
    1 - eps ≤ singleAntennaDep I v0 v1 ↔ (v1 - v0) / v0 ≤ gammaMax1 I eps := by
  rcases eq_or_lt_of_le hv01 with rfl | hlt
  · rw [singleAntennaDep_self, sub_self, zero_div]
    exact iff_of_true (by linarith) (gammaMax1_pos hI heps0 heps1).le
  · rw [singleAntennaDep_eq_ofSinr hI hv0 hlt]
    exact singleAntennaDepOfSinr_ge_iff_le_gammaMax1 hI heps0 heps1
      (div_nonneg (sub_nonneg.mpr hv01) hv0.le)

/-- Variance-level covertness equivalence directly in terms of $\sigma_0^2$, $\sigma_1^2$, and
the single-antenna detection SINR $P_S(n)|h_{SW_m}(n)|^2 / (P_J |h_{JW_m}(n)|^2 + \sigma^2)$. -/
theorem singleAntennaDep_noiseVar_ge_iff {I : ℕ} {eps PS hSWsq PJ hJWsq sigmaSq : ℝ}
    (hI : 1 ≤ I) (heps0 : 0 < eps) (heps1 : eps < 1)
    (hnoise : 0 < PJ * hJWsq + sigmaSq) (hsig : 0 ≤ PS * hSWsq) :
    1 - eps ≤ singleAntennaDep I
      (singleAntennaNoiseVar0 PJ hJWsq sigmaSq)
      (singleAntennaNoiseVar1 PS hSWsq PJ hJWsq sigmaSq) ↔
      PS * hSWsq / (PJ * hJWsq + sigmaSq) ≤ gammaMax1 I eps := by
  have hv0 : 0 < singleAntennaNoiseVar0 PJ hJWsq sigmaSq := hnoise
  have hv01 : singleAntennaNoiseVar0 PJ hJWsq sigmaSq ≤
      singleAntennaNoiseVar1 PS hSWsq PJ hJWsq sigmaSq := by
    simp only [singleAntennaNoiseVar0, singleAntennaNoiseVar1]; linarith
  rw [singleAntennaDep_ge_iff_sinr_le_gammaMax1 hI heps0 heps1 hv0 hv01]
  simp only [singleAntennaNoiseVar0, singleAntennaNoiseVar1, add_sub_add_right_eq_sub,
    add_sub_cancel_right]

/-- `gammaMax1 I` is strictly increasing with respect to the covertness tolerance
$\varepsilon \in (0, 1)$. -/
theorem strictMonoOn_gammaMax1_eps {I : ℕ} (hI : 1 ≤ I) :
    StrictMonoOn (gammaMax1 I) (Ioo 0 1) := by
  intro eps₁ heps₁ eps₂ heps₂ hlt
  have h1 := gammaMax1_pos hI heps₁.1 heps₁.2
  have h2 := gammaMax1_pos hI heps₂.1 heps₂.2
  refine ((strictAntiOn_singleAntennaDepOfSinr hI).lt_iff_gt
    (mem_Ici.mpr h2.le) (mem_Ici.mpr h1.le)).mp ?_
  rw [singleAntennaDepOfSinr_gammaMax1 hI heps₂.1 heps₂.2,
    singleAntennaDepOfSinr_gammaMax1 hI heps₁.1 heps₁.2]
  linarith

end Papers.arxiv_2310_13932
