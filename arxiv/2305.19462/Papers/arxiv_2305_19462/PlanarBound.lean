module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Sardellitti, Glen Takahara, Fady
   Alajaji, "Optimized Constellation Design for Two User Binary Sensor Networks Using NOMA",
   arXiv:2305.19462 (v1), https://arxiv.org/abs/2305.19462. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19462.ErrorProbability
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Planar Decision Regions, Error Upper Bound, and Existence

This module formalizes Section III-B (planar decision regions and the error upper bound Eq. (6))
and Section III-C (`\label{planar-exist}`, Eqs. (7)–(10)) of Sardellitti, Takahara, and Alajaji,
*Optimized Constellation Design for Two User Binary Sensor Networks Using NOMA*
(`arXiv:2305.19462v1`).

## Main declarations

* `planarDecisionRegion0`, `planarDecisionRegion1`: left and right half-plane decision regions
  $\mathcal{D}_{0,\mathrm{planar}} = \{r \in \mathbb{C} \mid \mathrm{Re}(r) \le 0\}$ and
  $\mathcal{D}_{1,\mathrm{planar}} = \{r \in \mathbb{C} \mid \mathrm{Re}(r) > 0\}$.
* `noiseStdDev`, `planarErrorBound`: noise standard deviation $\sigma = \sqrt{N_0 / 2}$ and the
  planar error upper bound $P_e^{\mathrm{ub}}(\theta)$ in Eq. (6).
* `real_complexGaussianNoise_re_le`, `real_complexGaussianNoise_re_gt`: Gaussian tail formulas
  for shifted half-plane probabilities under $\mathcal{CN}(0, N_0)$.
* `decisionErrorProb_planarDecisionRegion1`, `mlErrorProb_le_planarErrorBound`: exact error
  probability $P_e(\mathcal{D}_{1,\mathrm{planar}}; \theta) = P_e^{\mathrm{ub}}(\theta)$ and the
  upper bound $P_e(\theta) \le P_e^{\mathrm{ub}}(\theta)$ in Eq. (6).
* `pcf`: power-correlation-factor
  $\mathrm{pcf} = \frac{N_0}{4\sqrt{P_1 P_2}}
  \ln\frac{1 - \epsilon_2 - \epsilon_1}{\epsilon_2 - \epsilon_1}$ in Eq. (8).
* `weightK0_eq_weightK1_iff`, `decisionRegion1_eq_planar_of_arccos_pcf`,
  `decisionRegion1_zero_eq_planar`, `planar_decisionRegion_at_arccos_min_pcf`,
  `exists_planar_decisionRegion`: exact characterization and existence of rotation angles
  $\theta \in [0, \pi/2]$ realizing planar ML decoding regions.

## Source correspondence

* `arXiv:2305.19462v1`, Section III-B, Eq. (6) (`planarErrorBound`,
  `mlErrorProb_le_planarErrorBound`).
* `arXiv:2305.19462v1`, Section III-C, Eqs. (7)–(10) (`pcf`,
  `weightK0_zero`, `weightK1_zero`, `exists_planar_decisionRegion`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_19462

open scoped NNReal ENNReal
open MeasureTheory ProbabilityTheory Set

/-! ### Planar Decision Regions and Noise Standard Deviation -/

/-- Planar decision region for bit `0`: left closed half-plane
$\mathcal{D}_{0,\mathrm{planar}} = \{r \in \mathbb{C} \mid \mathrm{Re}(r) \le 0\}$. -/
def planarDecisionRegion0 : Set ℂ :=
  {r : ℂ | r.re ≤ 0}

/-- Definitional unfolding of `planarDecisionRegion0`. -/
theorem planarDecisionRegion0_def : planarDecisionRegion0 = {r : ℂ | r.re ≤ 0} := by
  unfold planarDecisionRegion0; rfl

/-- Planar decision region for bit `1`: right open half-plane
$\mathcal{D}_{1,\mathrm{planar}} = \{r \in \mathbb{C} \mid \mathrm{Re}(r) > 0\}$. -/
def planarDecisionRegion1 : Set ℂ :=
  {r : ℂ | 0 < r.re}

/-- Definitional unfolding of `planarDecisionRegion1`. -/
theorem planarDecisionRegion1_def : planarDecisionRegion1 = {r : ℂ | 0 < r.re} := by
  unfold planarDecisionRegion1; rfl

@[simp]
theorem mem_planarDecisionRegion0 (r : ℂ) : r ∈ planarDecisionRegion0 ↔ r.re ≤ 0 := by
  rw [planarDecisionRegion0_def]; rfl

@[simp]
theorem mem_planarDecisionRegion1 (r : ℂ) : r ∈ planarDecisionRegion1 ↔ 0 < r.re := by
  rw [planarDecisionRegion1_def]; rfl

/-- The complement of `planarDecisionRegion1` is `planarDecisionRegion0`. -/
theorem compl_planarDecisionRegion1 : planarDecisionRegion1ᶜ = planarDecisionRegion0 := by
  ext r
  simp

/-- `planarDecisionRegion1` is Borel measurable. -/
theorem measurableSet_planarDecisionRegion1 : MeasurableSet planarDecisionRegion1 := by
  rw [planarDecisionRegion1_def]
  exact (isOpen_lt continuous_const Complex.continuous_re).measurableSet

/-- `planarDecisionRegion0` is Borel measurable. -/
theorem measurableSet_planarDecisionRegion0 : MeasurableSet planarDecisionRegion0 := by
  rw [← compl_planarDecisionRegion1]
  exact measurableSet_planarDecisionRegion1.compl

/-- Per-dimension noise standard deviation $\sigma = \sqrt{N_0 / 2}$. -/
noncomputable def noiseStdDev (N₀ : ℝ) : ℝ :=
  Real.sqrt (N₀ / 2)

/-- Definitional unfolding of `noiseStdDev`. -/
theorem noiseStdDev_def (N₀ : ℝ) : noiseStdDev N₀ = Real.sqrt (N₀ / 2) := by
  unfold noiseStdDev; rfl

/-- Positivity of $\sigma = \sqrt{N_0 / 2}$ for $N_0 > 0$. -/
theorem noiseStdDev_pos {N₀ : ℝ} (hN₀ : 0 < N₀) : 0 < noiseStdDev N₀ := by
  rw [noiseStdDev_def]
  exact Real.sqrt_pos.mpr (half_pos hN₀)

/-- Identity $\sigma^2 = N_0 / 2$ for $N_0 \ge 0$. -/
theorem sq_noiseStdDev {N₀ : ℝ} (hN₀ : 0 ≤ N₀) : noiseStdDev N₀ ^ 2 = N₀ / 2 := by
  rw [noiseStdDev_def]
  exact Real.sq_sqrt (div_nonneg hN₀ zero_le_two)

/-! ### Planar Error Upper Bound (Eq. 6) -/

/-- Planar decision error probability upper bound $P_e^{\mathrm{ub}}(\theta)$ in Eq. (6) of
`arXiv:2305.19462v1`. -/
noncomputable def planarErrorBound (ε₁ ε₂ P₁ P₂ N₀ θ : ℝ) : ℝ :=
  ε₁ + (1 - ε₁ - ε₂) * qFunction ((Real.sqrt P₁ + Real.sqrt P₂ * Real.cos θ) / noiseStdDev N₀) +
    (ε₂ - ε₁) * qFunction ((Real.sqrt P₁ - Real.sqrt P₂ * Real.cos θ) / noiseStdDev N₀)

/-- Definitional unfolding of `planarErrorBound`. -/
theorem planarErrorBound_def (ε₁ ε₂ P₁ P₂ N₀ θ : ℝ) :
    planarErrorBound ε₁ ε₂ P₁ P₂ N₀ θ =
      ε₁ +
        (1 - ε₁ - ε₂) *
          qFunction ((Real.sqrt P₁ + Real.sqrt P₂ * Real.cos θ) / noiseStdDev N₀) +
        (ε₂ - ε₁) *
          qFunction ((Real.sqrt P₁ - Real.sqrt P₂ * Real.cos θ) / noiseStdDev N₀) := by
  unfold planarErrorBound; rfl

private def toComplex (p : ℝ × ℝ) : ℂ := ⟨p.1, p.2⟩

private lemma measurable_toComplex : Measurable toComplex := by
  have hcont : Continuous toComplex := by
    have heq : toComplex = fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
      funext p
      apply Complex.ext <;> simp [toComplex]
    rw [heq]
    fun_prop
  exact hcont.measurable

private lemma isProbabilityMeasure_complexGaussianNoise (N₀ : ℝ) :
    IsProbabilityMeasure (complexGaussianNoise N₀) := by
  rw [complexGaussianNoise_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_toComplex.aemeasurable).mpr inferInstance

/-- Gaussian tail probability $\Pr(\mathrm{Re}(a + Z) \le 0) = Q(\mathrm{Re}(a) / \sigma)$
for $Z \sim \mathcal{CN}(0, N_0)$. -/
theorem real_complexGaussianNoise_re_le {N₀ : ℝ} (hN₀ : 0 < N₀) (a : ℂ) :
    (complexGaussianNoise N₀).real {z : ℂ | (a + z).re ≤ 0} =
      qFunction (a.re / noiseStdDev N₀) := by
  have hmeas : MeasurableSet {z : ℂ | (a + z).re ≤ 0} :=
    (isClosed_le (Complex.continuous_re.comp (continuous_const.add continuous_id))
      continuous_const).measurableSet
  have hdef : (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) = toComplex := rfl
  rw [complexGaussianNoise_def, hdef, map_measureReal_apply measurable_toComplex hmeas]
  set v := halfNoiseVar N₀
  have hpre : toComplex ⁻¹' {z : ℂ | (a + z).re ≤ 0} = Iic (-a.re) ×ˢ univ := by
    ext p
    change (a + toComplex p).re ≤ 0 ↔ p.1 ≤ -a.re ∧ p.2 ∈ univ
    simp only [toComplex, Complex.add_re, mem_univ, and_true]
    constructor <;> intro h <;> linarith
  rw [hpre, measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def,
    ← Set.compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi,
    TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 (halfNoiseVar_ne_zero hN₀) (-a.re),
    coe_halfNoiseVar hN₀.le, ← noiseStdDev_def, zero_sub, neg_neg, qFunction_eq_one_sub_cdf]

/-- Gaussian tail probability $\Pr(\mathrm{Re}(a + Z) > 0) = Q(-\mathrm{Re}(a) / \sigma)$
for $Z \sim \mathcal{CN}(0, N_0)$. -/
theorem real_complexGaussianNoise_re_gt {N₀ : ℝ} (hN₀ : 0 < N₀) (a : ℂ) :
    (complexGaussianNoise N₀).real {z : ℂ | 0 < (a + z).re} =
      qFunction (-a.re / noiseStdDev N₀) := by
  have := isProbabilityMeasure_complexGaussianNoise N₀
  have hmeas : MeasurableSet {z : ℂ | (a + z).re ≤ 0} :=
    (isClosed_le (Complex.continuous_re.comp (continuous_const.add continuous_id))
      continuous_const).measurableSet
  have hcompl : {z : ℂ | 0 < (a + z).re} = {z : ℂ | (a + z).re ≤ 0}ᶜ := by
    ext z
    simp
  rw [hcompl, probReal_compl_eq_one_sub hmeas, real_complexGaussianNoise_re_le hN₀ a,
    neg_div, qFunction_neg]

/-- Conditional error probability given $X = 1$ under the planar decision region
$\mathcal{D}_{1,\mathrm{planar}}$ equals $P_e^{\mathrm{ub}}(\theta)$. -/
theorem condDecisionErrorProb_planarDecisionRegion1_true (ε₁ ε₂ P₁ P₂ : ℝ)
    {N₀ : ℝ} (hN₀ : 0 < N₀) (θ : ℝ) :
    condDecisionErrorProb ε₁ ε₂ P₁ P₂ N₀ θ planarDecisionRegion1 true =
      planarErrorBound ε₁ ε₂ P₁ P₂ N₀ θ := by
  rw [condDecisionErrorProb_def, planarErrorBound_def]
  simp only [↓reduceIte, compl_planarDecisionRegion1, mem_planarDecisionRegion0, Fintype.sum_bool]
  simp_rw [real_complexGaussianNoise_re_le hN₀]
  simp only [combinedSymbol_true_true_re, combinedSymbol_true_false_re,
    combinedSymbol_false_true_re, combinedSymbol_false_false_re,
    condSymbolProb_true_true_true, condSymbolProb_true_false_true,
    condSymbolProb_false_true_true, condSymbolProb_false_false_true]
  have hft : (-Real.sqrt P₁ + Real.sqrt P₂ * Real.cos θ) / noiseStdDev N₀ =
      -((Real.sqrt P₁ - Real.sqrt P₂ * Real.cos θ) / noiseStdDev N₀) := by ring
  have hff : (-Real.sqrt P₁ - Real.sqrt P₂ * Real.cos θ) / noiseStdDev N₀ =
      -((Real.sqrt P₁ + Real.sqrt P₂ * Real.cos θ) / noiseStdDev N₀) := by ring
  rw [hft, hff, qFunction_neg, qFunction_neg]
  ring

/-- Conditional error probability given $X = 0$ under the planar decision region
$\mathcal{D}_{1,\mathrm{planar}}$ equals $P_e^{\mathrm{ub}}(\theta)$. -/
theorem condDecisionErrorProb_planarDecisionRegion1_false (ε₁ ε₂ P₁ P₂ : ℝ)
    {N₀ : ℝ} (hN₀ : 0 < N₀) (θ : ℝ) :
    condDecisionErrorProb ε₁ ε₂ P₁ P₂ N₀ θ planarDecisionRegion1 false =
      planarErrorBound ε₁ ε₂ P₁ P₂ N₀ θ := by
  rw [condDecisionErrorProb_def, planarErrorBound_def]
  simp only [Bool.false_eq_true, ↓reduceIte, mem_planarDecisionRegion1, Fintype.sum_bool]
  simp_rw [real_complexGaussianNoise_re_gt hN₀]
  simp only [combinedSymbol_true_true_re, combinedSymbol_true_false_re,
    combinedSymbol_false_true_re, combinedSymbol_false_false_re]
  have hp11 : condSymbolProb ε₁ ε₂ true true false = ε₁ * ε₂ := by
    simp [condSymbolProb_def]
  have hp10 : condSymbolProb ε₁ ε₂ true false false = ε₁ * (1 - ε₂) := by
    simp [condSymbolProb_def]
  have hp01 : condSymbolProb ε₁ ε₂ false true false = (1 - ε₁) * ε₂ := by
    simp [condSymbolProb_def]
  have hp00 : condSymbolProb ε₁ ε₂ false false false = (1 - ε₁) * (1 - ε₂) := by
    simp [condSymbolProb_def]
  have htt : -(Real.sqrt P₁ + Real.sqrt P₂ * Real.cos θ) / noiseStdDev N₀ =
      -((Real.sqrt P₁ + Real.sqrt P₂ * Real.cos θ) / noiseStdDev N₀) := by ring
  have htf : -(Real.sqrt P₁ - Real.sqrt P₂ * Real.cos θ) / noiseStdDev N₀ =
      -((Real.sqrt P₁ - Real.sqrt P₂ * Real.cos θ) / noiseStdDev N₀) := by ring
  have hft : -(-Real.sqrt P₁ + Real.sqrt P₂ * Real.cos θ) / noiseStdDev N₀ =
      (Real.sqrt P₁ - Real.sqrt P₂ * Real.cos θ) / noiseStdDev N₀ := by ring
  have hff : -(-Real.sqrt P₁ - Real.sqrt P₂ * Real.cos θ) / noiseStdDev N₀ =
      (Real.sqrt P₁ + Real.sqrt P₂ * Real.cos θ) / noiseStdDev N₀ := by ring
  rw [hp11, hp10, hp01, hp00, htt, htf, hft, hff, qFunction_neg, qFunction_neg]
  ring

/-- Average error probability of the planar decision region $\mathcal{D}_{1,\mathrm{planar}}$
equals $P_e^{\mathrm{ub}}(\theta)$. -/
theorem decisionErrorProb_planarDecisionRegion1 (ε₁ ε₂ P₁ P₂ : ℝ)
    {N₀ : ℝ} (hN₀ : 0 < N₀) (θ : ℝ) :
    decisionErrorProb ε₁ ε₂ P₁ P₂ N₀ θ planarDecisionRegion1 =
      planarErrorBound ε₁ ε₂ P₁ P₂ N₀ θ := by
  rw [decisionErrorProb_def,
    condDecisionErrorProb_planarDecisionRegion1_false ε₁ ε₂ P₁ P₂ hN₀ θ,
    condDecisionErrorProb_planarDecisionRegion1_true ε₁ ε₂ P₁ P₂ hN₀ θ]
  ring

/-- Equation (6) of `arXiv:2305.19462v1`: the ML error probability is bounded above by the
planar error bound $P_e(\theta) \le P_e^{\mathrm{ub}}(\theta)$. -/
theorem mlErrorProb_le_planarErrorBound (ε₁ ε₂ P₁ P₂ : ℝ)
    {N₀ : ℝ} (hN₀ : 0 < N₀) (θ : ℝ) :
    mlErrorProb ε₁ ε₂ P₁ P₂ N₀ θ ≤ planarErrorBound ε₁ ε₂ P₁ P₂ N₀ θ := by
  rw [← decisionErrorProb_planarDecisionRegion1 ε₁ ε₂ P₁ P₂ hN₀ θ]
  exact mlErrorProb_le_decisionErrorProb hN₀ θ measurableSet_planarDecisionRegion1

/-! ### Power-Correlation-Factor and Existence of Planar Decision Regions (Eqs. 7–10) -/

/-- Power-correlation-factor
$\mathrm{pcf} = \frac{N_0}{4\sqrt{P_1 P_2}}
\ln\left(\frac{1 - \epsilon_2 - \epsilon_1}{\epsilon_2 - \epsilon_1}\right)$
in Eq. (8) of `arXiv:2305.19462v1`. -/
noncomputable def pcf (ε₁ ε₂ P₁ P₂ N₀ : ℝ) : ℝ :=
  (N₀ / (4 * Real.sqrt (P₁ * P₂))) * Real.log ((1 - ε₂ - ε₁) / (ε₂ - ε₁))

/-- Definitional unfolding of `pcf`. -/
theorem pcf_def (ε₁ ε₂ P₁ P₂ N₀ : ℝ) :
    pcf ε₁ ε₂ P₁ P₂ N₀ =
      (N₀ / (4 * Real.sqrt (P₁ * P₂))) * Real.log ((1 - ε₂ - ε₁) / (ε₂ - ε₁)) := by
  unfold pcf; rfl

/-- Positivity of `pcf` for $\epsilon_1 < \epsilon_2 < 1/2$ and $P_1, P_2, N_0 > 0$. -/
theorem pcf_pos {ε₁ ε₂ P₁ P₂ N₀ : ℝ}
    (hε₁₂ : ε₁ < ε₂) (hε₂ : ε₂ < 1 / 2) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hN₀ : 0 < N₀) :
    0 < pcf ε₁ ε₂ P₁ P₂ N₀ := by
  rw [pcf_def]
  have hden : 0 < ε₂ - ε₁ := sub_pos.mpr hε₁₂
  have hratio : 1 < (1 - ε₂ - ε₁) / (ε₂ - ε₁) := (one_lt_div hden).mpr (by linarith)
  have hlog : 0 < Real.log ((1 - ε₂ - ε₁) / (ε₂ - ε₁)) := Real.log_pos hratio
  have hpref : 0 < N₀ / (4 * Real.sqrt (P₁ * P₂)) :=
    div_pos hN₀ (mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos hP₁ hP₂)))
  exact mul_pos hpref hlog

/-- Equation (9) of `arXiv:2305.19462v1`: closed form of $K_0(0)$. -/
theorem weightK0_zero {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (ε₁ ε₂ N₀ : ℝ) :
    weightK0 ε₁ ε₂ P₁ P₂ N₀ 0 =
      (ε₂ - ε₁) * Real.exp ((-P₁ - P₂ + 2 * Real.sqrt (P₁ * P₂)) / N₀) := by
  rw [weightK0_def, normSq_combinedSymbol_false_true hP₁ hP₂ 0, Real.cos_zero, mul_one]
  congr 2
  ring

/-- Equation (10) of `arXiv:2305.19462v1`: closed form of $K_1(0)$. -/
theorem weightK1_zero {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (ε₁ ε₂ N₀ : ℝ) :
    weightK1 ε₁ ε₂ P₁ P₂ N₀ 0 =
      (1 - ε₂ - ε₁) * Real.exp ((-P₁ - P₂ - 2 * Real.sqrt (P₁ * P₂)) / N₀) := by
  rw [weightK1_def, normSq_combinedSymbol_true_true hP₁ hP₂ 0, Real.cos_zero, mul_one]
  have hcoeff : 1 - ε₁ - ε₂ = 1 - ε₂ - ε₁ := by ring
  rw [hcoeff]
  congr 2
  ring

private lemma weightK0_div_weightK1_eq {ε₁ ε₂ P₁ P₂ : ℝ}
    (hε₁₂ : ε₁ < ε₂) (hε₂ : ε₂ < 1 / 2) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (N₀ θ : ℝ) :
    weightK0 ε₁ ε₂ P₁ P₂ N₀ θ / weightK1 ε₁ ε₂ P₁ P₂ N₀ θ =
      Real.exp (4 * Real.sqrt (P₁ * P₂) * Real.cos θ / N₀) /
        ((1 - ε₂ - ε₁) / (ε₂ - ε₁)) := by
  have hden : ε₂ - ε₁ ≠ 0 := (sub_pos.mpr hε₁₂).ne'
  have hnum : 1 - ε₂ - ε₁ ≠ 0 := by linarith
  have h1 : 1 - ε₁ - ε₂ = 1 - ε₂ - ε₁ := by ring
  rw [weightK0_def, weightK1_def, normSq_combinedSymbol_false_true hP₁.le hP₂.le θ,
    normSq_combinedSymbol_true_true hP₁.le hP₂.le θ, h1]
  have hexp_diff :
      Real.exp (-(P₁ + P₂ - 2 * Real.sqrt (P₁ * P₂) * Real.cos θ) / N₀) /
        Real.exp (-(P₁ + P₂ + 2 * Real.sqrt (P₁ * P₂) * Real.cos θ) / N₀) =
      Real.exp (4 * Real.sqrt (P₁ * P₂) * Real.cos θ / N₀) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  calc
    (ε₂ - ε₁) * Real.exp (-(P₁ + P₂ - 2 * Real.sqrt (P₁ * P₂) * Real.cos θ) / N₀) /
        ((1 - ε₂ - ε₁) * Real.exp (-(P₁ + P₂ + 2 * Real.sqrt (P₁ * P₂) * Real.cos θ) / N₀))
      = (Real.exp (-(P₁ + P₂ - 2 * Real.sqrt (P₁ * P₂) * Real.cos θ) / N₀) /
          Real.exp (-(P₁ + P₂ + 2 * Real.sqrt (P₁ * P₂) * Real.cos θ) / N₀)) /
          ((1 - ε₂ - ε₁) / (ε₂ - ε₁)) := by
            field_simp [hden, hnum, (Real.exp_pos _).ne']
    _ = Real.exp (4 * Real.sqrt (P₁ * P₂) * Real.cos θ / N₀) /
          ((1 - ε₂ - ε₁) / (ε₂ - ε₁)) := by
            rw [hexp_diff]

/-- Weight equality $K_0(\theta) = K_1(\theta)$ holds if and only if
$\cos\theta = \mathrm{pcf}$. -/
theorem weightK0_eq_weightK1_iff {ε₁ ε₂ P₁ P₂ N₀ : ℝ}
    (hε₁₂ : ε₁ < ε₂) (hε₂ : ε₂ < 1 / 2) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hN₀ : 0 < N₀)
    (θ : ℝ) :
    weightK0 ε₁ ε₂ P₁ P₂ N₀ θ = weightK1 ε₁ ε₂ P₁ P₂ N₀ θ ↔
      Real.cos θ = pcf ε₁ ε₂ P₁ P₂ N₀ := by
  have hK1 : 0 < weightK1 ε₁ ε₂ P₁ P₂ N₀ θ := weightK1_pos hε₁₂ hε₂ θ
  have hratio_pos : 0 < (1 - ε₂ - ε₁) / (ε₂ - ε₁) :=
    div_pos (by linarith) (sub_pos.mpr hε₁₂)
  have hc_pos : 0 < 4 * Real.sqrt (P₁ * P₂) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos hP₁ hP₂))
  rw [← div_eq_one_iff_eq hK1.ne', weightK0_div_weightK1_eq hε₁₂ hε₂ hP₁ hP₂ N₀ θ,
    div_eq_one_iff_eq hratio_pos.ne', ← Real.log_injOn_pos.eq_iff (Real.exp_pos _) hratio_pos,
    Real.log_exp, pcf_def]
  constructor
  · intro h
    calc
      Real.cos θ = (N₀ / (4 * Real.sqrt (P₁ * P₂))) *
          (4 * Real.sqrt (P₁ * P₂) * Real.cos θ / N₀) := by
            field_simp [hN₀.ne', hc_pos.ne']
      _ = (N₀ / (4 * Real.sqrt (P₁ * P₂))) * Real.log ((1 - ε₂ - ε₁) / (ε₂ - ε₁)) := by
            rw [h]
  · intro h
    calc
      4 * Real.sqrt (P₁ * P₂) * Real.cos θ / N₀
        = (4 * Real.sqrt (P₁ * P₂) / N₀) * Real.cos θ := by ring
      _ = (4 * Real.sqrt (P₁ * P₂) / N₀) *
            ((N₀ / (4 * Real.sqrt (P₁ * P₂))) * Real.log ((1 - ε₂ - ε₁) / (ε₂ - ε₁))) := by
            rw [h]
      _ = Real.log ((1 - ε₂ - ε₁) / (ε₂ - ε₁)) := by
            field_simp [hN₀.ne', hc_pos.ne']

/-- Weight ordering $K_0(\theta) < K_1(\theta)$ holds if and only if
$\cos\theta < \mathrm{pcf}$. -/
theorem weightK0_lt_weightK1_iff {ε₁ ε₂ P₁ P₂ N₀ : ℝ}
    (hε₁₂ : ε₁ < ε₂) (hε₂ : ε₂ < 1 / 2) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hN₀ : 0 < N₀)
    (θ : ℝ) :
    weightK0 ε₁ ε₂ P₁ P₂ N₀ θ < weightK1 ε₁ ε₂ P₁ P₂ N₀ θ ↔
      Real.cos θ < pcf ε₁ ε₂ P₁ P₂ N₀ := by
  have hK1 : 0 < weightK1 ε₁ ε₂ P₁ P₂ N₀ θ := weightK1_pos hε₁₂ hε₂ θ
  have hratio_pos : 0 < (1 - ε₂ - ε₁) / (ε₂ - ε₁) :=
    div_pos (by linarith) (sub_pos.mpr hε₁₂)
  have hc_pos : 0 < 4 * Real.sqrt (P₁ * P₂) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos hP₁ hP₂))
  rw [← div_lt_one hK1, weightK0_div_weightK1_eq hε₁₂ hε₂ hP₁ hP₂ N₀ θ,
    div_lt_one hratio_pos, ← Real.log_lt_log_iff (Real.exp_pos _) hratio_pos,
    Real.log_exp, pcf_def]
  constructor
  · intro h
    calc
      Real.cos θ = (N₀ / (4 * Real.sqrt (P₁ * P₂))) *
          (4 * Real.sqrt (P₁ * P₂) * Real.cos θ / N₀) := by
            field_simp [hN₀.ne', hc_pos.ne']
      _ < (N₀ / (4 * Real.sqrt (P₁ * P₂))) * Real.log ((1 - ε₂ - ε₁) / (ε₂ - ε₁)) :=
            mul_lt_mul_of_pos_left h (div_pos hN₀ hc_pos)
  · intro h
    calc
      4 * Real.sqrt (P₁ * P₂) * Real.cos θ / N₀
        = (4 * Real.sqrt (P₁ * P₂) / N₀) * Real.cos θ := by ring
      _ < (4 * Real.sqrt (P₁ * P₂) / N₀) *
            ((N₀ / (4 * Real.sqrt (P₁ * P₂))) * Real.log ((1 - ε₂ - ε₁) / (ε₂ - ε₁))) :=
            mul_lt_mul_of_pos_left h (div_pos hc_pos hN₀)
      _ = Real.log ((1 - ε₂ - ε₁) / (ε₂ - ε₁)) := by
            field_simp [hN₀.ne', hc_pos.ne']

private lemma projA_eq_re (P₁ N₀ : ℝ) (r : ℂ) :
    projA P₁ N₀ r = (2 * Real.sqrt P₁ / N₀) * r.re := by
  simp only [projA_def, sensor1Symbol_true, Complex.conj_ofReal, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  ring

private lemma projB_eq_re_im (P₂ N₀ θ : ℝ) (r : ℂ) :
    projB P₂ N₀ θ r =
      (2 * Real.sqrt P₂ / N₀) * (r.re * Real.cos θ + r.im * Real.sin θ) := by
  simp only [projB_def, sensor2Symbol_true, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, map_mul, Complex.conj_ofReal, map_add, Complex.conj_I,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
  ring

private lemma tanh_pos_iff (x : ℝ) : 0 < Real.tanh x ↔ 0 < x := by
  conv_lhs => rw [← Real.tanh_zero]
  exact Real.tanh_strictMono.lt_iff_lt

private lemma tanh_neg_iff (x : ℝ) : Real.tanh x < 0 ↔ x < 0 := by
  conv_lhs => rw [← Real.tanh_zero]
  exact Real.tanh_strictMono.lt_iff_lt

/-- When $\mathrm{pcf} \le 1$, choosing $\theta = \arccos(\mathrm{pcf})$ (Eq. 7) makes the ML
decoding regions equal to the left and right half-planes. -/
theorem decisionRegion1_eq_planar_of_arccos_pcf {ε₁ ε₂ P₁ P₂ N₀ : ℝ}
    (hε₁₂ : ε₁ < ε₂) (hε₂ : ε₂ < 1 / 2) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hN₀ : 0 < N₀)
    (hpc : pcf ε₁ ε₂ P₁ P₂ N₀ ≤ 1) :
    decisionRegion1 ε₁ ε₂ P₁ P₂ N₀ (Real.arccos (pcf ε₁ ε₂ P₁ P₂ N₀)) =
      planarDecisionRegion1 := by
  set θ := Real.arccos (pcf ε₁ ε₂ P₁ P₂ N₀)
  have hpc_pos : 0 < pcf ε₁ ε₂ P₁ P₂ N₀ := pcf_pos hε₁₂ hε₂ hP₁ hP₂ hN₀
  have hcos : Real.cos θ = pcf ε₁ ε₂ P₁ P₂ N₀ :=
    Real.cos_arccos (by linarith) hpc
  have hKeq : weightK0 ε₁ ε₂ P₁ P₂ N₀ θ = weightK1 ε₁ ε₂ P₁ P₂ N₀ θ :=
    (weightK0_eq_weightK1_iff hε₁₂ hε₂ hP₁ hP₂ hN₀ θ).mpr hcos
  have hcA : 0 < 2 * Real.sqrt P₁ / N₀ :=
    div_pos (mul_pos two_pos (Real.sqrt_pos.mpr hP₁)) hN₀
  ext r
  rw [mem_decisionRegion1_iff_tanh hε₁₂ hε₂ hN₀, mem_planarDecisionRegion1, hKeq, sub_self,
    zero_div, mul_zero, gt_iff_lt, tanh_pos_iff, projA_eq_re, mul_pos_iff_of_pos_left hcA]

/-- Complement form when $\mathrm{pcf} \le 1$: $\mathcal{D}_0(\arccos(\mathrm{pcf})) =
\mathcal{D}_{0,\mathrm{planar}}$. -/
theorem decisionRegion0_eq_planar_of_arccos_pcf {ε₁ ε₂ P₁ P₂ N₀ : ℝ}
    (hε₁₂ : ε₁ < ε₂) (hε₂ : ε₂ < 1 / 2) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hN₀ : 0 < N₀)
    (hpc : pcf ε₁ ε₂ P₁ P₂ N₀ ≤ 1) :
    decisionRegion0 ε₁ ε₂ P₁ P₂ N₀ (Real.arccos (pcf ε₁ ε₂ P₁ P₂ N₀)) =
      planarDecisionRegion0 := by
  rw [← compl_decisionRegion1, ← compl_planarDecisionRegion1,
    decisionRegion1_eq_planar_of_arccos_pcf hε₁₂ hε₂ hP₁ hP₂ hN₀ hpc]

/-- Converse direction of Eq. (7): if $\theta \in (0, \pi)$ realizes the planar decision region
$\mathcal{D}_1(\theta) = \mathcal{D}_{1,\mathrm{planar}}$, then $\theta = \arccos(\mathrm{pcf})$.
-/
theorem eq_arccos_pcf_of_decisionRegion1_eq_planar {ε₁ ε₂ P₁ P₂ N₀ θ : ℝ}
    (hε₁₂ : ε₁ < ε₂) (hε₂ : ε₂ < 1 / 2) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hN₀ : 0 < N₀)
    (hθ_pos : 0 < θ) (hθ_lt : θ < Real.pi)
    (hreg : decisionRegion1 ε₁ ε₂ P₁ P₂ N₀ θ = planarDecisionRegion1) :
    θ = Real.arccos (pcf ε₁ ε₂ P₁ P₂ N₀) := by
  set K₀ := weightK0 ε₁ ε₂ P₁ P₂ N₀ θ
  set K₁ := weightK1 ε₁ ε₂ P₁ P₂ N₀ θ
  set γ := (K₀ - K₁) / (K₀ + K₁)
  have hKsum : 0 < K₀ + K₁ :=
    add_pos (weightK0_pos hε₁₂ θ) (weightK1_pos hε₁₂ hε₂ θ)
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  set b := 2 * Real.sqrt P₂ * Real.sin θ / N₀
  have hb : 0 < b :=
    div_pos (mul_pos (mul_pos two_pos (Real.sqrt_pos.mpr hP₂)) hsin) hN₀
  have htb : 0 < Real.tanh b := (tanh_pos_iff b).mpr hb
  have hnotI : Complex.I ∉ decisionRegion1 ε₁ ε₂ P₁ P₂ N₀ θ := by
    rw [hreg, mem_planarDecisionRegion1]
    simp
  have hnotNegI : (-Complex.I) ∉ decisionRegion1 ε₁ ε₂ P₁ P₂ N₀ θ := by
    rw [hreg, mem_planarDecisionRegion1]
    simp
  rw [mem_decisionRegion1_iff_tanh hε₁₂ hε₂ hN₀, gt_iff_lt, not_lt] at hnotI hnotNegI
  have hAI : projA P₁ N₀ Complex.I = 0 := by simp [projA_eq_re]
  have hAnI : projA P₁ N₀ (-Complex.I) = 0 := by simp [projA_eq_re]
  have hBI : projB P₂ N₀ θ Complex.I = b := by
    simp only [projB_eq_re_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, b]
    ring
  have hBnI : projB P₂ N₀ θ (-Complex.I) = -b := by
    simp only [projB_eq_re_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      neg_zero, zero_mul, neg_one_mul, zero_add, b]
    ring
  rw [hAI, hBI, Real.tanh_zero] at hnotI
  rw [hAnI, hBnI, Real.tanh_zero, Real.tanh_neg, neg_mul] at hnotNegI
  have hγ_nonneg : 0 ≤ γ := nonneg_of_mul_nonneg_right hnotI htb
  have hγ_nonpos : γ ≤ 0 := by
    have hmul : Real.tanh b * γ ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right hmul htb
  have hγ_zero : γ = 0 := le_antisymm hγ_nonpos hγ_nonneg
  have hKeq : K₀ = K₁ := sub_eq_zero.mp ((div_eq_zero_iff.mp hγ_zero).resolve_right hKsum.ne')
  have hcos : Real.cos θ = pcf ε₁ ε₂ P₁ P₂ N₀ :=
    (weightK0_eq_weightK1_iff hε₁₂ hε₂ hP₁ hP₂ hN₀ θ).mp hKeq
  rw [← hcos, Real.arccos_cos hθ_pos.le hθ_lt.le]

/-- When $\mathrm{pcf} > 1$, the weight inequality $K_0(0) < K_1(0)$ holds. -/
theorem weightK0_lt_weightK1_zero_of_one_lt_pcf {ε₁ ε₂ P₁ P₂ N₀ : ℝ}
    (hε₁₂ : ε₁ < ε₂) (hε₂ : ε₂ < 1 / 2) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hN₀ : 0 < N₀)
    (hpc : 1 < pcf ε₁ ε₂ P₁ P₂ N₀) :
    weightK0 ε₁ ε₂ P₁ P₂ N₀ 0 < weightK1 ε₁ ε₂ P₁ P₂ N₀ 0 := by
  refine (weightK0_lt_weightK1_iff hε₁₂ hε₂ hP₁ hP₂ hN₀ 0).mpr ?_
  simpa [Real.cos_zero] using hpc

/-- When $\mathrm{pcf} > 1$, choosing $\theta = 0$ yields the planar decision region
$\mathcal{D}_1(0) = \mathcal{D}_{1,\mathrm{planar}}$. -/
theorem decisionRegion1_zero_eq_planar {ε₁ ε₂ P₁ P₂ N₀ : ℝ}
    (hε₁₂ : ε₁ < ε₂) (hε₂ : ε₂ < 1 / 2) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hN₀ : 0 < N₀)
    (hpc : 1 < pcf ε₁ ε₂ P₁ P₂ N₀) :
    decisionRegion1 ε₁ ε₂ P₁ P₂ N₀ 0 = planarDecisionRegion1 := by
  set K₀ := weightK0 ε₁ ε₂ P₁ P₂ N₀ 0
  set K₁ := weightK1 ε₁ ε₂ P₁ P₂ N₀ 0
  have hKlt : K₀ < K₁ := weightK0_lt_weightK1_zero_of_one_lt_pcf hε₁₂ hε₂ hP₁ hP₂ hN₀ hpc
  have hKsum : 0 < K₀ + K₁ :=
    add_pos (weightK0_pos hε₁₂ 0) (weightK1_pos hε₁₂ hε₂ 0)
  have hγ_neg : (K₀ - K₁) / (K₀ + K₁) < 0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr hKlt) hKsum
  have hcA : 0 < 2 * Real.sqrt P₁ / N₀ :=
    div_pos (mul_pos two_pos (Real.sqrt_pos.mpr hP₁)) hN₀
  have hcB : 0 < 2 * Real.sqrt P₂ / N₀ :=
    div_pos (mul_pos two_pos (Real.sqrt_pos.mpr hP₂)) hN₀
  ext r
  rw [mem_decisionRegion1_iff_tanh hε₁₂ hε₂ hN₀, mem_planarDecisionRegion1, gt_iff_lt]
  have hA : projA P₁ N₀ r = (2 * Real.sqrt P₁ / N₀) * r.re := projA_eq_re P₁ N₀ r
  have hB : projB P₂ N₀ 0 r = (2 * Real.sqrt P₂ / N₀) * r.re := by
    simp [projB_eq_re_im]
  rw [hA, hB]
  rcases lt_trichotomy r.re 0 with hneg | hzero | hpos
  · have htA : Real.tanh ((2 * Real.sqrt P₁ / N₀) * r.re) < 0 :=
      (tanh_neg_iff _).mpr (mul_neg_of_pos_of_neg hcA hneg)
    have htB : Real.tanh ((2 * Real.sqrt P₂ / N₀) * r.re) < 0 :=
      (tanh_neg_iff _).mpr (mul_neg_of_pos_of_neg hcB hneg)
    have hrhs : 0 < Real.tanh ((2 * Real.sqrt P₂ / N₀) * r.re) * ((K₀ - K₁) / (K₀ + K₁)) :=
      mul_pos_of_neg_of_neg htB hγ_neg
    constructor
    · intro hlt; linarith
    · intro hgt; linarith
  · simp [hzero]
  · have htA : 0 < Real.tanh ((2 * Real.sqrt P₁ / N₀) * r.re) :=
      (tanh_pos_iff _).mpr (mul_pos hcA hpos)
    have htB : 0 < Real.tanh ((2 * Real.sqrt P₂ / N₀) * r.re) :=
      (tanh_pos_iff _).mpr (mul_pos hcB hpos)
    have hrhs : Real.tanh ((2 * Real.sqrt P₂ / N₀) * r.re) * ((K₀ - K₁) / (K₀ + K₁)) < 0 :=
      mul_neg_of_pos_of_neg htB hγ_neg
    constructor
    · intro _; exact hpos
    · intro _; linarith

/-- Complement form when $\mathrm{pcf} > 1$:
$\mathcal{D}_0(0) = \mathcal{D}_{0,\mathrm{planar}}$. -/
theorem decisionRegion0_zero_eq_planar {ε₁ ε₂ P₁ P₂ N₀ : ℝ}
    (hε₁₂ : ε₁ < ε₂) (hε₂ : ε₂ < 1 / 2) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hN₀ : 0 < N₀)
    (hpc : 1 < pcf ε₁ ε₂ P₁ P₂ N₀) :
    decisionRegion0 ε₁ ε₂ P₁ P₂ N₀ 0 = planarDecisionRegion0 := by
  rw [← compl_decisionRegion1, ← compl_planarDecisionRegion1,
    decisionRegion1_zero_eq_planar hε₁₂ hε₂ hP₁ hP₂ hN₀ hpc]

/-- Explicit planar realization at $\theta = \arccos(\min(\mathrm{pcf}, 1)) \in [0, \pi/2]$
combining both regimes $\mathrm{pcf} \le 1$ and $\mathrm{pcf} > 1$ of Section III-C. -/
theorem planar_decisionRegion_at_arccos_min_pcf {ε₁ ε₂ P₁ P₂ N₀ : ℝ}
    (hε₁₂ : ε₁ < ε₂) (hε₂ : ε₂ < 1 / 2) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hN₀ : 0 < N₀) :
    let θ := Real.arccos (min (pcf ε₁ ε₂ P₁ P₂ N₀) 1)
    θ ∈ Icc 0 (Real.pi / 2) ∧
      decisionRegion1 ε₁ ε₂ P₁ P₂ N₀ θ = planarDecisionRegion1 ∧
      decisionRegion0 ε₁ ε₂ P₁ P₂ N₀ θ = planarDecisionRegion0 ∧
      mlErrorProb ε₁ ε₂ P₁ P₂ N₀ θ = planarErrorBound ε₁ ε₂ P₁ P₂ N₀ θ := by
  intro θ
  have hpc_pos : 0 < pcf ε₁ ε₂ P₁ P₂ N₀ := pcf_pos hε₁₂ hε₂ hP₁ hP₂ hN₀
  have hreg1 : decisionRegion1 ε₁ ε₂ P₁ P₂ N₀ θ = planarDecisionRegion1 := by
    by_cases hpc : pcf ε₁ ε₂ P₁ P₂ N₀ ≤ 1
    · have hmin : min (pcf ε₁ ε₂ P₁ P₂ N₀) 1 = pcf ε₁ ε₂ P₁ P₂ N₀ := min_eq_left hpc
      dsimp only [θ]
      rw [hmin]
      exact decisionRegion1_eq_planar_of_arccos_pcf hε₁₂ hε₂ hP₁ hP₂ hN₀ hpc
    · push Not at hpc
      have hmin : min (pcf ε₁ ε₂ P₁ P₂ N₀) 1 = 1 := min_eq_right hpc.le
      dsimp only [θ]
      rw [hmin, Real.arccos_one]
      exact decisionRegion1_zero_eq_planar hε₁₂ hε₂ hP₁ hP₂ hN₀ hpc
  have hreg0 : decisionRegion0 ε₁ ε₂ P₁ P₂ N₀ θ = planarDecisionRegion0 := by
    rw [← compl_decisionRegion1, ← compl_planarDecisionRegion1, hreg1]
  have hmem : θ ∈ Icc 0 (Real.pi / 2) := by
    refine ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr ?_⟩
    exact le_min hpc_pos.le zero_le_one
  have herr : mlErrorProb ε₁ ε₂ P₁ P₂ N₀ θ = planarErrorBound ε₁ ε₂ P₁ P₂ N₀ θ := by
    rw [mlErrorProb_def, hreg1]
    exact decisionErrorProb_planarDecisionRegion1 ε₁ ε₂ P₁ P₂ hN₀ θ
  exact ⟨hmem, hreg1, hreg0, herr⟩

/-- Section III-C of `arXiv:2305.19462v1`: there exists
$\theta \in [0, \pi/2]$ for which the ML decoding regions $\mathcal{D}_0(\theta),
\mathcal{D}_1(\theta)$ are the left and right half-planes and
$P_e(\theta) = P_e^{\mathrm{ub}}(\theta)$. -/
theorem exists_planar_decisionRegion {ε₁ ε₂ P₁ P₂ N₀ : ℝ}
    (hε₁₂ : ε₁ < ε₂) (hε₂ : ε₂ < 1 / 2) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hN₀ : 0 < N₀) :
    ∃ θ ∈ Icc 0 (Real.pi / 2),
      decisionRegion1 ε₁ ε₂ P₁ P₂ N₀ θ = planarDecisionRegion1 ∧
      decisionRegion0 ε₁ ε₂ P₁ P₂ N₀ θ = planarDecisionRegion0 ∧
      mlErrorProb ε₁ ε₂ P₁ P₂ N₀ θ = planarErrorBound ε₁ ε₂ P₁ P₂ N₀ θ :=
  ⟨Real.arccos (min (pcf ε₁ ε₂ P₁ P₂ N₀) 1),
    planar_decisionRegion_at_arccos_min_pcf hε₁₂ hε₂ hP₁ hP₂ hN₀⟩

end Papers.arxiv_2305_19462
