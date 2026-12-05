module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max-Olivier Hongler, Renaud Rivier, "An
   exact bandit model for the risk-volatility tradeoff", arXiv:2311.13461,
   https://arxiv.org/abs/2311.13461. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Wronskian
public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.Diffusion.AdditiveNoise
public import PaperLib.Probability.Diffusion.Generator
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Diffusive Multi-Armed Bandit Definitions and Gittins Index Operators

This module formalizes the foundational definitions of Max-Olivier Hongler and Renaud Rivier,
*An exact bandit model for the risk-volatility tradeoff* (`arXiv:2311.13461v1`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers.

## Main declarations

* `Papers.«arxiv-2311.13461».IsAdmissibleRewardStructure`,
  `Papers.«arxiv-2311.13461».tanhReward`: admissible bounded strictly increasing twice
  differentiable reward structures $(h, \alpha, k, K)$ and concrete hyperbolic-tangent instances.
* `Papers.«arxiv-2311.13461».IsDiffusiveArmCoeff`,
  `Papers.«arxiv-2311.13461».IsMultiArmedBanditArms`,
  `Papers.«arxiv-2311.13461».IsAdmissibleAllocationPolicy`,
  `Papers.«arxiv-2311.13461».armEngagedTime`,
  `Papers.«arxiv-2311.13461».intermittentBanditState`,
  `Papers.«arxiv-2311.13461».expectedCumulativeReward`,
  `Papers.«arxiv-2311.13461».optimalBanditValue`,
  `Papers.«arxiv-2311.13461».IsOptimalAllocationPolicy`,
  `Papers.«arxiv-2311.13461».IsGittinsGreedySelection`: continuous-time multi-armed diffusive
  bandit problem with frozen disengaged arms.
* `Papers.«arxiv-2311.13461».discountedStop`,
  `Papers.«arxiv-2311.13461».stoppedDiscountedReward`,
  `Papers.«arxiv-2311.13461».posStoppingTimes`,
  `Papers.«arxiv-2311.13461».gittinsStoppingRatio`,
  `Papers.«arxiv-2311.13461».gittinsIndex`,
  `Papers.«arxiv-2311.13461».diffusionArmProcess`,
  `Papers.«arxiv-2311.13461».diffusionGittinsIndex`: single-arm stochastic Gittins index over
  stopping times and canonical scalar diffusion arm processes.
* `Papers.«arxiv-2311.13461».wronskian`,
  `Papers.«arxiv-2311.13461».discountedGenerator`,
  `Papers.«arxiv-2311.13461».SatisfiesKaratzasDriftCondition`,
  `Papers.«arxiv-2311.13461».SatisfiesStrictKaratzasCondition`,
  `Papers.«arxiv-2311.13461».SatisfiesHomogeneousBoundaryODE`: Wronskian determinant,
  discounted infinitesimal generator $\mathcal{L}_\alpha$, Karatzas drift-derivative bounds, and
  homogeneous boundary ODE system.
* `Papers.«arxiv-2311.13461».resolventIntegralLower`,
  `Papers.«arxiv-2311.13461».resolventIntegralUpper`,
  `Papers.«arxiv-2311.13461».resolventSolution`,
  `Papers.«arxiv-2311.13461».paperSignedResolventCandidate`,
  `Papers.«arxiv-2311.13461».gittinsWronskianFormula`,
  `Papers.«arxiv-2311.13461».gittinsAnalyticFormula`,
  `Papers.«arxiv-2311.13461».doobModifiedDrift`,
  `Papers.«arxiv-2311.13461».doobGittinsFormula`,
  `Papers.«arxiv-2311.13461».bmGittinsFormula`,
  `Papers.«arxiv-2311.13461».driftedBmRateBeta`,
  `Papers.«arxiv-2311.13461».driftedBmGittinsFormula`,
  `Papers.«arxiv-2311.13461».dmpsRateA`,
  `Papers.«arxiv-2311.13461».dmpsRateB`,
  `Papers.«arxiv-2311.13461».dmpsDrift`,
  `Papers.«arxiv-2311.13461».dmpsRhoMinus`,
  `Papers.«arxiv-2311.13461».dmpsRhoPlus`,
  `Papers.«arxiv-2311.13461».dmpsQuadMinus`,
  `Papers.«arxiv-2311.13461».dmpsQuadPlus`,
  `Papers.«arxiv-2311.13461».dmpsGittinsFormula`: analytic Wronskian, Doob measure-change,
  drifted Brownian, and dynamic mean-preserving spread (DMPS) Gittins index representations.

## Source correspondence

* `BAND_MR.tex:315-380` (Definition of multi-armed diffusive bandit problem, `\label{GIDEF}`):
  `IsAdmissibleRewardStructure`, `IsDiffusiveArmCoeff`, `IsMultiArmedBanditArms`,
  `IsAdmissibleAllocationPolicy`, `armEngagedTime`, `intermittentBanditState`,
  `expectedCumulativeReward`, `optimalBanditValue`, `IsOptimalAllocationPolicy`,
  `gittinsIndex`, `diffusionGittinsIndex`.
* `BAND_MR.tex:393-485` (`\label{GENERIC-SDE}`, `\label{INF-GENERATOR}`,
  `\label{KARA-CONDITION}`, `\label{GITTINS-FORMULA-WRONSKIAN}`, `\label{ALTERF}`,
  `\label{HOMOG}`): `diffusionArmProcess`, `discountedGenerator`, `wronskian`,
  `SatisfiesKaratzasDriftCondition`, `SatisfiesHomogeneousBoundaryODE`,
  `gittinsWronskianFormula`, `gittinsAnalyticFormula`.
* `BAND_MR.tex:512-574` (`\label{EQ:PALPHA-INTEGRAL}`, `\label{PUREBrownian motion}`):
  `resolventIntegralLower`, `resolventIntegralUpper`, `resolventSolution`,
  `paperSignedResolventCandidate`, `bmGittinsFormula`.
* `BAND_MR.tex:587-845` (`\label{FDEF}`, `\label{MODIFFU}`, `\label{GITTINS-WRONSK-DOOBS}`,
  `\label{GITTINS-BM-2}`, `\label{ABDEF}`, `\label{GITTINS-DMPS}`): `doobModifiedDrift`,
  `doobGittinsFormula`, `driftedBmRateBeta`, `driftedBmGittinsFormula`, `dmpsRateA`,
  `dmpsRateB`, `dmpsDrift`, `dmpsRhoMinus`, `dmpsRhoPlus`, `dmpsQuadMinus`, `dmpsQuadPlus`,
  `dmpsGittinsFormula`.
-/

@[expose] public section

namespace Papers.arxiv_2311_13461

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### 1. Admissible reward structures -/

/-- An admissible reward structure $(h, \alpha, k, K)$ consists of a positive discount factor
$\alpha > 0$ and a strictly increasing twice-differentiable function
$h : \mathbb{R} \to [\alpha k, \alpha K]$ with bounded first and second derivatives satisfying
$\lim_{x \to -\infty} h(x) = \alpha k$, $\lim_{x \to +\infty} h(x) = \alpha K$, and
$\lim_{|x| \to \infty} |h'(x)| = 0$. -/
def IsAdmissibleRewardStructure (h : ℝ → ℝ) (α k K : ℝ) : Prop :=
  0 < α ∧
    (∀ x, h x ∈ Icc (α * k) (α * K)) ∧
    StrictMono h ∧
    Differentiable ℝ h ∧
    Differentiable ℝ (deriv h) ∧
    Bornology.IsBounded (range (deriv h)) ∧
    Bornology.IsBounded (range (deriv (deriv h))) ∧
    Tendsto h atBot (𝓝 (α * k)) ∧
    Tendsto h atTop (𝓝 (α * K)) ∧
    Tendsto (fun x ↦ |deriv h x|) (comap abs atTop) (𝓝 0)

theorem isAdmissibleRewardStructure_def (h : ℝ → ℝ) (α k K : ℝ) :
    IsAdmissibleRewardStructure h α k K =
      (0 < α ∧
        (∀ x, h x ∈ Icc (α * k) (α * K)) ∧
        StrictMono h ∧
        Differentiable ℝ h ∧
        Differentiable ℝ (deriv h) ∧
        Bornology.IsBounded (range (deriv h)) ∧
        Bornology.IsBounded (range (deriv (deriv h))) ∧
        Tendsto h atBot (𝓝 (α * k)) ∧
        Tendsto h atTop (𝓝 (α * K)) ∧
        Tendsto (fun x ↦ |deriv h x|) (comap abs atTop) (𝓝 0)) := rfl

@[simp, grind =]
theorem isAdmissibleRewardStructure_iff {h : ℝ → ℝ} {α k K : ℝ} :
    IsAdmissibleRewardStructure h α k K ↔
      0 < α ∧
        (∀ x, h x ∈ Icc (α * k) (α * K)) ∧
        StrictMono h ∧
        Differentiable ℝ h ∧
        Differentiable ℝ (deriv h) ∧
        Bornology.IsBounded (range (deriv h)) ∧
        Bornology.IsBounded (range (deriv (deriv h))) ∧
        Tendsto h atBot (𝓝 (α * k)) ∧
        Tendsto h atTop (𝓝 (α * K)) ∧
        Tendsto (fun x ↦ |deriv h x|) (comap abs atTop) (𝓝 0) := Iff.rfl

/-- Every admissible reward structure is strictly bounded between $\alpha k$ and $\alpha K$ at
every real state. -/
theorem IsAdmissibleRewardStructure.lt_of_mem {h : ℝ → ℝ} {α k K : ℝ}
    (hadm : IsAdmissibleRewardStructure h α k K) (x : ℝ) :
    α * k < h x ∧ h x < α * K := by
  rcases hadm with ⟨-, hmem, hmono, -, -, -, -, -, -, -⟩
  exact ⟨lt_of_le_of_lt (hmem (x - 1)).1 (hmono (by linarith)),
    lt_of_lt_of_le (hmono (by linarith)) (hmem (x + 1)).2⟩

/-- Every admissible reward structure satisfies $k < K$. -/
theorem IsAdmissibleRewardStructure.lt_bounds {h : ℝ → ℝ} {α k K : ℝ}
    (hadm : IsAdmissibleRewardStructure h α k K) : k < K := by
  have h0 := hadm.lt_of_mem 0
  have hα : 0 < α := hadm.1
  nlinarith [h0.1, h0.2]

/-- Every admissible reward function is $C^1$ on $\mathbb{R}$. -/
theorem IsAdmissibleRewardStructure.contDiff_one {h : ℝ → ℝ} {α k K : ℝ}
    (hadm : IsAdmissibleRewardStructure h α k K) : ContDiff ℝ 1 h :=
  contDiff_one_iff_deriv.mpr ⟨hadm.2.2.2.1, hadm.2.2.2.2.1.continuous⟩

/-- Every admissible reward function is continuous on $\mathbb{R}$. -/
theorem IsAdmissibleRewardStructure.continuous {h : ℝ → ℝ} {α k K : ℝ}
    (hadm : IsAdmissibleRewardStructure h α k K) : Continuous h :=
  hadm.2.2.2.1.continuous

/-- Every admissible reward function has nonnegative first derivative everywhere. -/
theorem IsAdmissibleRewardStructure.deriv_nonneg {h : ℝ → ℝ} {α k K : ℝ}
    (hadm : IsAdmissibleRewardStructure h α k K) (x : ℝ) : 0 ≤ deriv h x :=
  hadm.2.2.1.monotone.deriv_nonneg

/-- Every admissible reward function is uniformly bounded in absolute value. -/
theorem IsAdmissibleRewardStructure.abs_le {h : ℝ → ℝ} {α k K : ℝ}
    (hadm : IsAdmissibleRewardStructure h α k K) (x : ℝ) :
    |h x| ≤ max |α * k| |α * K| := by
  have hx := hadm.2.1 x
  rw [_root_.abs_le]
  exact ⟨by linarith [neg_abs_le (α * k), le_max_left |α * k| |α * K|, hx.1],
    by linarith [le_abs_self (α * K), le_max_right |α * k| |α * K|, hx.2]⟩

/-- Concrete hyperbolic-tangent reward function mapping $\mathbb{R}$ strictly monotonically onto
$(\alpha k, \alpha K)$:
$h(x) = \alpha \frac{k + K}{2} + \alpha \frac{K - k}{2} \tanh(x)$. -/
noncomputable def tanhReward (α k K x : ℝ) : ℝ :=
  α * ((k + K) / 2) + α * ((K - k) / 2) * Real.tanh x

theorem tanhReward_def (α k K : ℝ) :
    tanhReward α k K = fun x ↦ α * ((k + K) / 2) + α * ((K - k) / 2) * Real.tanh x := rfl

@[simp, grind =]
theorem tanhReward_apply (α k K x : ℝ) :
    tanhReward α k K x = α * ((k + K) / 2) + α * ((K - k) / 2) * Real.tanh x := rfl

private lemma hasDerivAt_tanh (x : ℝ) :
    HasDerivAt Real.tanh ((Real.cosh x) ^ 2)⁻¹ x := by
  have hcosh_pos : 0 < Real.cosh x := Real.cosh_pos x
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hcosh_pos.ne'
  convert h using 1
  · ext y; exact Real.tanh_eq_sinh_div_cosh y
  · have hsq : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
    field_simp [hcosh_pos.ne']
    linarith

private lemma abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos x),
    div_lt_one (Real.cosh_pos x)]
  have hsq : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
  have hpos : 0 < Real.cosh x + |Real.sinh x| := by positivity
  have hdiff : (Real.cosh x - |Real.sinh x|) * (Real.cosh x + |Real.sinh x|) = 1 := by
    nlinarith [sq_abs (Real.sinh x)]
  nlinarith

private lemma tendsto_exp_neg_two_mul :
    Tendsto (fun x : ℝ ↦ Real.exp (-2 * x)) atTop (𝓝 0) := by
  have hlin : Tendsto (fun x : ℝ ↦ -2 * x) atTop atBot := by
    have h2 : Tendsto (fun x : ℝ ↦ (2 : ℝ) * x) atTop atTop :=
      tendsto_id.const_mul_atTop' (by norm_num : (0 : ℝ) < 2)
    simpa [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp h2
  exact Real.tendsto_exp_atBot.comp hlin

private lemma tendsto_tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have heq : Real.tanh = fun x ↦ (1 - Real.exp (-2 * x)) / (1 + Real.exp (-2 * x)) := by
    ext x
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hexp : 0 < Real.exp x := Real.exp_pos x
    have hneg : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
    have hneg2 : Real.exp (-2 * x) = (Real.exp x)⁻¹ ^ 2 := by
      rw [show -2 * x = -x + -x by ring, Real.exp_add, hneg]
      ring
    rw [hneg, hneg2]
    field_simp [hexp.ne']
  rw [heq]
  have hnum : Tendsto (fun x : ℝ ↦ (1 : ℝ) - Real.exp (-2 * x)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub tendsto_exp_neg_two_mul
  have hden : Tendsto (fun x : ℝ ↦ (1 : ℝ) + Real.exp (-2 * x)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add tendsto_exp_neg_two_mul
  simpa [Pi.div_def] using hnum.div hden (by norm_num)

private lemma tendsto_tanh_atBot : Tendsto Real.tanh atBot (𝓝 (-1)) := by
  have h := (tendsto_tanh_atTop.comp tendsto_neg_atBot_atTop).neg
  simpa [Function.comp_def, Real.tanh_neg] using h

/-- For every $\alpha > 0$ and $k < K$, `tanhReward α k K` is an admissible reward structure. -/
theorem isAdmissibleRewardStructure_tanhReward {α k K : ℝ} (hα : 0 < α) (hkK : k < K) :
    IsAdmissibleRewardStructure (tanhReward α k K) α k K := by
  set c := α * ((K - k) / 2) with hc_def
  have hc_pos : 0 < c := by positivity
  have hderiv1 : ∀ x, HasDerivAt (tanhReward α k K) (c * ((Real.cosh x) ^ 2)⁻¹) x := by
    intro x
    simpa [tanhReward_def, hc_def] using ((hasDerivAt_tanh x).const_mul c).const_add
      (α * ((k + K) / 2))
  have hderiv1_eq : deriv (tanhReward α k K) = fun x ↦ c * ((Real.cosh x) ^ 2)⁻¹ :=
    funext fun x ↦ (hderiv1 x).deriv
  have hderiv2 : ∀ x, HasDerivAt (deriv (tanhReward α k K))
      (c * (-(2 * Real.cosh x * Real.sinh x) / ((Real.cosh x) ^ 2) ^ 2)) x := by
    intro x
    rw [hderiv1_eq]
    have hpow : HasDerivAt (fun y ↦ (Real.cosh y) ^ 2) (2 * Real.cosh x * Real.sinh x) x := by
      have hm := (Real.hasDerivAt_cosh x).mul (Real.hasDerivAt_cosh x)
      convert hm using 1
      · ext y; exact sq (Real.cosh y)
      · ring
    exact (hpow.inv (pow_ne_zero 2 (Real.cosh_pos x).ne')).const_mul c
  have hderiv2_eq : deriv (deriv (tanhReward α k K)) =
      fun x ↦ -2 * c * Real.tanh x * ((Real.cosh x) ^ 2)⁻¹ := by
    ext x
    rw [(hderiv2 x).deriv, Real.tanh_eq_sinh_div_cosh]
    have hne : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
    field_simp [hne]
  have hcosh_ge_one : ∀ x, 1 ≤ (Real.cosh x) ^ 2 := fun x ↦ by
    nlinarith [Real.one_le_cosh x]
  have hinv_le_one : ∀ x, ((Real.cosh x) ^ 2)⁻¹ ≤ 1 := fun x ↦
    inv_le_one_of_one_le₀ (hcosh_ge_one x)
  refine ⟨hα, ?_, ?_, fun x ↦ (hderiv1 x).differentiableAt,
    fun x ↦ (hderiv2 x).differentiableAt, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have ht := abs_lt.mp (abs_tanh_lt_one x)
    constructor <;> simp only [tanhReward_apply] <;> nlinarith [ht.1, ht.2]
  · refine strictMono_of_deriv_pos ?_
    intro x
    rw [hderiv1_eq]
    exact mul_pos hc_pos (inv_pos.mpr (sq_pos_of_pos (Real.cosh_pos x)))
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨c, ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, hderiv1_eq,
      abs_of_pos (mul_pos hc_pos (inv_pos.mpr (sq_pos_of_pos (Real.cosh_pos x))))]
    exact mul_le_of_le_one_right hc_pos.le (hinv_le_one x)
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨2 * c, ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, hderiv2_eq]
    have h1 : |-2 * c * Real.tanh x * ((Real.cosh x) ^ 2)⁻¹| =
        2 * c * |Real.tanh x| * ((Real.cosh x) ^ 2)⁻¹ := by
      rw [abs_mul, abs_mul, abs_of_neg (by linarith : -2 * c < 0),
        abs_of_pos (inv_pos.mpr (sq_pos_of_pos (Real.cosh_pos x)))]
      ring
    rw [h1]
    have ht : |Real.tanh x| ≤ 1 := (abs_tanh_lt_one x).le
    calc
      2 * c * |Real.tanh x| * ((Real.cosh x) ^ 2)⁻¹ ≤ 2 * c * 1 * 1 := by
        gcongr
        exact hinv_le_one x
      _ = 2 * c := by ring
  · have h := (tendsto_tanh_atBot.const_mul c).const_add (α * ((k + K) / 2))
    have hlim : α * ((k + K) / 2) + c * (-1) = α * k := by rw [hc_def]; ring
    rwa [hlim] at h
  · have h := (tendsto_tanh_atTop.const_mul c).const_add (α * ((k + K) / 2))
    have hlim : α * ((k + K) / 2) + c * 1 = α * K := by rw [hc_def]; ring
    rwa [hlim] at h
  · have hbound : ∀ x : ℝ, |deriv (tanhReward α k K) x| ≤ 4 * c * Real.exp (-2 * |x|) := by
      intro x
      rw [hderiv1_eq, abs_of_pos (mul_pos hc_pos (inv_pos.mpr (sq_pos_of_pos (Real.cosh_pos x))))]
      have hcosh_abs : Real.exp |x| / 2 ≤ Real.cosh x := by
        rw [← Real.cosh_abs x, Real.cosh_eq]
        linarith [Real.exp_pos (-|x|)]
      have hsq : Real.exp (2 * |x|) / 4 ≤ (Real.cosh x) ^ 2 := by
        have h1 : (Real.exp |x| / 2) ^ 2 ≤ (Real.cosh x) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hcosh_abs 2
        have h2 : (Real.exp |x| / 2) ^ 2 = Real.exp (2 * |x|) / 4 := by
          rw [div_pow, show 2 * |x| = |x| + |x| by ring, Real.exp_add]
          ring
        linarith
      have hinv : ((Real.cosh x) ^ 2)⁻¹ ≤ 4 * Real.exp (-2 * |x|) := by
        have hexp_pos : 0 < Real.exp (2 * |x|) / 4 := by positivity
        calc
          ((Real.cosh x) ^ 2)⁻¹ ≤ (Real.exp (2 * |x|) / 4)⁻¹ :=
            inv_anti₀ hexp_pos hsq
          _ = 4 * Real.exp (-2 * |x|) := by
            rw [inv_div, show -2 * |x| = -(2 * |x|) by ring, Real.exp_neg]
            ring
      calc
        c * ((Real.cosh x) ^ 2)⁻¹ ≤ c * (4 * Real.exp (-2 * |x|)) :=
          mul_le_mul_of_nonneg_left hinv hc_pos.le
        _ = 4 * c * Real.exp (-2 * |x|) := by ring
    have htend : Tendsto (fun u : ℝ ↦ 4 * c * Real.exp (-2 * u)) atTop (𝓝 0) := by
      simpa using tendsto_exp_neg_two_mul.const_mul (4 * c)
    exact squeeze_zero (fun _ ↦ abs_nonneg _) hbound (htend.comp tendsto_comap)

/-! ### 2. Multi-armed diffusive bandit model -/

/-- Regularity predicate for a scalar diffusive bandit arm's drift $\mu \in C^1(\mathbb{R})$ and
strictly positive volatility $\sigma \in C^1(\mathbb{R}, \mathbb{R}_{>0})$ with bounded first
derivative. -/
def IsDiffusiveArmCoeff (μ σ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 μ ∧ ContDiff ℝ 1 σ ∧ (∀ x, 0 < σ x) ∧ Bornology.IsBounded (range (deriv σ))

@[simp, grind =]
theorem isDiffusiveArmCoeff_iff {μ σ : ℝ → ℝ} :
    IsDiffusiveArmCoeff μ σ ↔
      ContDiff ℝ 1 μ ∧ ContDiff ℝ 1 σ ∧ (∀ x, 0 < σ x) ∧ Bornology.IsBounded (range (deriv σ)) :=
  Iff.rfl

/-- Collection of $N$ independent diffusive bandit arms starting at $X_0^{(j)} = 0$ driven by an
$N$-dimensional filtered Brownian motion $\mathbf{W}_t = (W_t^{(1)}, \dots, W_t^{(N)})$. -/
def IsMultiArmedBanditArms {Ω : Type*} {mΩ : MeasurableSpace Ω} {N : ℕ}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (W : Fin N → ℝ≥0 → Ω → ℝ)
    (μ σ : Fin N → ℝ → ℝ) (X : Fin N → ℝ≥0 → Ω → ℝ) : Prop :=
  IsFilteredIndepPreBrownian ℱ W P ∧
    (∀ j ω, Continuous (fun t ↦ W j t ω)) ∧
    (∀ j, IsDiffusiveArmCoeff (μ j) (σ j)) ∧
    (∀ j, IsItoProcess ℱ (W j) P (X j) (fun t ω ↦ μ j (X j t ω)) (fun t ω ↦ σ j (X j t ω))) ∧
    (∀ j ω, X j 0 ω = 0)

@[simp, grind =]
theorem isMultiArmedBanditArms_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {N : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin N → ℝ≥0 → Ω → ℝ}
    {μ σ : Fin N → ℝ → ℝ} {X : Fin N → ℝ≥0 → Ω → ℝ} :
    IsMultiArmedBanditArms ℱ P W μ σ X ↔
      IsFilteredIndepPreBrownian ℱ W P ∧
        (∀ j ω, Continuous (fun t ↦ W j t ω)) ∧
        (∀ j, IsDiffusiveArmCoeff (μ j) (σ j)) ∧
        (∀ j, IsItoProcess ℱ (W j) P (X j)
          (fun t ω ↦ μ j (X j t ω)) (fun t ω ↦ σ j (X j t ω))) ∧
        (∀ j ω, X j 0 ω = 0) := Iff.rfl

/-- An allocation policy $A : \mathbb{R}_{\ge 0} \to \Omega \to \mathrm{Fin}\,N$ is admissible if
it is strongly progressively measurable with respect to $(\mathcal{F}_t)_{t \ge 0}$. -/
def IsAdmissibleAllocationPolicy {Ω : Type*} {mΩ : MeasurableSpace Ω} {N : ℕ}
    (ℱ : Filtration ℝ≥0 mΩ) (A : ℝ≥0 → Ω → Fin N) : Prop :=
  IsStronglyProgressive ℱ A

@[simp, grind =]
theorem isAdmissibleAllocationPolicy_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {N : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {A : ℝ≥0 → Ω → Fin N} :
    IsAdmissibleAllocationPolicy ℱ A ↔ IsStronglyProgressive ℱ A := Iff.rfl

/-- Cumulative engaged time $\int_0^t \mathbf{1}_{\{A(s) = j\}}\,\mathrm{d}s$ accrued by arm $j$
up to time $t$ under allocation policy $A$, keeping disengaged arms frozen. -/
noncomputable def armEngagedTime {Ω : Type*} {N : ℕ}
    (A : ℝ≥0 → Ω → Fin N) (j : Fin N) (t : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  Real.toNNReal (∫ s in Ioc (0 : ℝ) (t : ℝ), if A s.toNNReal ω = j then (1 : ℝ) else 0)

theorem armEngagedTime_def {Ω : Type*} {N : ℕ} (A : ℝ≥0 → Ω → Fin N) (j : Fin N) :
    armEngagedTime A j = fun (t : ℝ≥0) ω ↦
      Real.toNNReal (∫ s in Ioc (0 : ℝ) (t : ℝ), if A s.toNNReal ω = j then (1 : ℝ) else 0) := rfl

@[simp, grind =]
theorem armEngagedTime_apply {Ω : Type*} {N : ℕ}
    (A : ℝ≥0 → Ω → Fin N) (j : Fin N) (t : ℝ≥0) (ω : Ω) :
    armEngagedTime A j t ω =
      Real.toNNReal (∫ s in Ioc (0 : ℝ) (t : ℝ), if A s.toNNReal ω = j then (1 : ℝ) else 0) := rfl

theorem armEngagedTime_zero {Ω : Type*} {N : ℕ}
    (A : ℝ≥0 → Ω → Fin N) (j : Fin N) (ω : Ω) : armEngagedTime A j 0 ω = 0 := by
  simp [armEngagedTime_apply]

/-- Intermittent state $X_{\mathrm{engaged}(j, t)}^{(j)}$ of arm $j$ at physical time $t$ under
allocation policy $A$. -/
noncomputable def intermittentBanditState {Ω : Type*} {N : ℕ}
    (X : Fin N → ℝ≥0 → Ω → ℝ) (A : ℝ≥0 → Ω → Fin N) (j : Fin N) (t : ℝ≥0) (ω : Ω) : ℝ :=
  X j (armEngagedTime A j t ω) ω

theorem intermittentBanditState_def {Ω : Type*} {N : ℕ}
    (X : Fin N → ℝ≥0 → Ω → ℝ) (A : ℝ≥0 → Ω → Fin N) (j : Fin N) :
    intermittentBanditState X A j = fun t ω ↦ X j (armEngagedTime A j t ω) ω := rfl

@[simp, grind =]
theorem intermittentBanditState_apply {Ω : Type*} {N : ℕ}
    (X : Fin N → ℝ≥0 → Ω → ℝ) (A : ℝ≥0 → Ω → Fin N) (j : Fin N) (t : ℝ≥0) (ω : Ω) :
    intermittentBanditState X A j t ω = X j (armEngagedTime A j t ω) ω := rfl

/-- Expected infinite-horizon discounted cumulative reward
$\mathcal{J}_{\mathrm{SDE}-A} = \mathbb{E}\left[\int_0^\infty e^{-\alpha s}
h\bigl(X_s^{(A(s))}\bigr)\,\mathrm{d}s\right]$ under allocation policy $A$. -/
noncomputable def expectedCumulativeReward {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) (α : ℝ) (h : ℝ → ℝ)
    (X : Fin N → ℝ≥0 → Ω → ℝ) (A : ℝ≥0 → Ω → Fin N) : ℝ :=
  ∫ ω, (∫ s in Ioi (0 : ℝ),
    Real.exp (-α * s) * h (intermittentBanditState X A (A s.toNNReal ω) s.toNNReal ω)) ∂P

theorem expectedCumulativeReward_def {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) (α : ℝ) (h : ℝ → ℝ) (X : Fin N → ℝ≥0 → Ω → ℝ) :
    expectedCumulativeReward P α h X = fun A ↦ ∫ ω, (∫ s in Ioi (0 : ℝ),
      Real.exp (-α * s) * h (intermittentBanditState X A (A s.toNNReal ω) s.toNNReal ω)) ∂P := rfl

@[simp, grind =]
theorem expectedCumulativeReward_apply {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) (α : ℝ) (h : ℝ → ℝ)
    (X : Fin N → ℝ≥0 → Ω → ℝ) (A : ℝ≥0 → Ω → Fin N) :
    expectedCumulativeReward P α h X A = ∫ ω, (∫ s in Ioi (0 : ℝ),
      Real.exp (-α * s) * h (intermittentBanditState X A (A s.toNNReal ω) s.toNNReal ω)) ∂P := rfl

/-- Optimal multi-armed bandit value $\mathcal{J}_{A^*} = \sup_{A \in \mathcal{A}}
\mathcal{J}_{\mathrm{SDE}-A}$ over all progressively measurable policies. -/
noncomputable def optimalBanditValue {Ω : Type*} {mΩ : MeasurableSpace Ω} {N : ℕ}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (α : ℝ) (h : ℝ → ℝ)
    (X : Fin N → ℝ≥0 → Ω → ℝ) : ℝ :=
  sSup (expectedCumulativeReward P α h X '' {A | IsAdmissibleAllocationPolicy ℱ A})

theorem optimalBanditValue_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {N : ℕ}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (α : ℝ) (h : ℝ → ℝ)
    (X : Fin N → ℝ≥0 → Ω → ℝ) :
    optimalBanditValue ℱ P α h X =
      sSup (expectedCumulativeReward P α h X '' {A | IsAdmissibleAllocationPolicy ℱ A}) := rfl

/-- An allocation policy $A^*$ is optimal if it is admissible and attains `optimalBanditValue`. -/
def IsOptimalAllocationPolicy {Ω : Type*} {mΩ : MeasurableSpace Ω} {N : ℕ}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (α : ℝ) (h : ℝ → ℝ)
    (X : Fin N → ℝ≥0 → Ω → ℝ) (A_star : ℝ≥0 → Ω → Fin N) : Prop :=
  IsAdmissibleAllocationPolicy ℱ A_star ∧
    expectedCumulativeReward P α h X A_star = optimalBanditValue ℱ P α h X

@[simp, grind =]
theorem isOptimalAllocationPolicy_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {N : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {α : ℝ} {h : ℝ → ℝ}
    {X : Fin N → ℝ≥0 → Ω → ℝ} {A_star : ℝ≥0 → Ω → Fin N} :
    IsOptimalAllocationPolicy ℱ P α h X A_star ↔
      IsAdmissibleAllocationPolicy ℱ A_star ∧
        expectedCumulativeReward P α h X A_star = optimalBanditValue ℱ P α h X := Iff.rfl

/-- Greedy index selection rule $j \in \arg\max_i M^{(i)}(x_i)$ engaging an arm of maximal
Gittins index at state $(x_1, \dots, x_N)$. -/
def IsGittinsGreedySelection {N : ℕ} (idx : Fin N → ℝ → ℝ) (state : Fin N → ℝ) (j : Fin N) :
    Prop :=
  ∀ i : Fin N, idx i (state i) ≤ idx j (state j)

@[simp, grind =]
theorem isGittinsGreedySelection_iff {N : ℕ} {idx : Fin N → ℝ → ℝ} {state : Fin N → ℝ}
    {j : Fin N} :
    IsGittinsGreedySelection idx state j ↔ ∀ i : Fin N, idx i (state i) ≤ idx j (state j) :=
  Iff.rfl

/-! ### 3. Single-arm stochastic Gittins index and scalar diffusion arm -/

/-- Discounted stopping factor $e^{-\alpha \tau(\omega)}$ for an extended stopping time
$\tau : \Omega \to \mathrm{WithTop}\,\mathbb{R}_{\ge 0}$, vanishing on $\{\tau = \infty\}$. -/
noncomputable def discountedStop {Ω : Type*} (α : ℝ) (τ : Ω → WithTop ℝ≥0) (ω : Ω) : ℝ :=
  match τ ω with
  | ⊤ => 0
  | (t : ℝ≥0) => Real.exp (-α * (t : ℝ))

theorem discountedStop_def {Ω : Type*} (α : ℝ) (τ : Ω → WithTop ℝ≥0) :
    discountedStop α τ = fun ω ↦ match τ ω with
      | ⊤ => 0
      | (t : ℝ≥0) => Real.exp (-α * (t : ℝ)) := rfl

@[simp]
theorem discountedStop_top {Ω : Type*} (α : ℝ) (τ : Ω → WithTop ℝ≥0) {ω : Ω} (h : τ ω = ⊤) :
    discountedStop α τ ω = 0 := by
  simp [discountedStop_def, h]

theorem discountedStop_coe {Ω : Type*} (α : ℝ) (τ : Ω → WithTop ℝ≥0) {t : ℝ≥0} {ω : Ω}
    (h : τ ω = (t : WithTop ℝ≥0)) :
    discountedStop α τ ω = Real.exp (-α * (t : ℝ)) := by
  simp [discountedStop_def, h]

theorem discountedStop_nonneg {Ω : Type*} (α : ℝ) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    0 ≤ discountedStop α τ ω := by
  simp only [discountedStop_def]
  split
  · exact le_rfl
  · exact (Real.exp_pos _).le

theorem discountedStop_le_one {Ω : Type*} {α : ℝ} (hα : 0 ≤ α) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    discountedStop α τ ω ≤ 1 := by
  cases hτ : τ ω with
  | top => simp [discountedStop_top α τ hτ]
  | coe t =>
    rw [discountedStop_coe α τ hτ]
    exact Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg])

/-- Pathwise discounted reward $\int_0^{\tau(\omega)} h(Y_s(\omega)) e^{-\alpha s}\,\mathrm{d}s$
accumulated up to an extended stopping time $\tau(\omega)$. -/
noncomputable def stoppedDiscountedReward {Ω : Type*} (α : ℝ) (h : ℝ → ℝ)
    (Y : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (ω : Ω) : ℝ :=
  ∫ s in Ioi (0 : ℝ),
    if (s.toNNReal : WithTop ℝ≥0) ≤ τ ω then h (Y s.toNNReal ω) * Real.exp (-α * s) else 0

theorem stoppedDiscountedReward_def {Ω : Type*} (α : ℝ) (h : ℝ → ℝ)
    (Y : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) :
    stoppedDiscountedReward α h Y τ = fun ω ↦ ∫ s in Ioi (0 : ℝ),
      if (s.toNNReal : WithTop ℝ≥0) ≤ τ ω then h (Y s.toNNReal ω) * Real.exp (-α * s) else 0 :=
  rfl

@[simp, grind =]
theorem stoppedDiscountedReward_apply {Ω : Type*} (α : ℝ) (h : ℝ → ℝ)
    (Y : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    stoppedDiscountedReward α h Y τ ω = ∫ s in Ioi (0 : ℝ),
      if (s.toNNReal : WithTop ℝ≥0) ≤ τ ω then h (Y s.toNNReal ω) * Real.exp (-α * s) else 0 :=
  rfl

/-- Set of $\mathcal{F}$-stopping times $\tau$ with strictly positive expected discounting
denominator $1 - \mathbb{E}[e^{-\alpha \tau}] > 0$. -/
def posStoppingTimes {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (α : ℝ) : Set (Ω → WithTop ℝ≥0) :=
  {τ | IsStoppingTime ℱ τ ∧ 0 < 1 - ∫ ω, discountedStop α τ ω ∂P}

@[simp, grind =]
theorem mem_posStoppingTimes_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {α : ℝ} {τ : Ω → WithTop ℝ≥0} :
    τ ∈ posStoppingTimes ℱ P α ↔
      IsStoppingTime ℱ τ ∧ 0 < 1 - ∫ ω, discountedStop α τ ω ∂P := Iff.rfl

/-- Never stopping ($\tau \equiv \infty$) always belongs to `posStoppingTimes`. -/
theorem top_mem_posStoppingTimes {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (α : ℝ) :
    (fun _ : Ω ↦ (⊤ : WithTop ℝ≥0)) ∈ posStoppingTimes ℱ P α := by
  refine ⟨fun t ↦ by simp only [MeasurableSet.const], ?_⟩
  simp

theorem posStoppingTimes_nonempty {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (α : ℝ) :
    (posStoppingTimes ℱ P α).Nonempty :=
  ⟨_, top_mem_posStoppingTimes ℱ P α⟩

/-- Discounted expected reward-to-discount ratio
$\frac{\mathbb{E}\left[\int_0^\tau h(Y_s) e^{-\alpha s}\,\mathrm{d}s\right]}
{1 - \mathbb{E}[e^{-\alpha \tau}]}$ of a single arm $Y$ at stopping time $\tau$. -/
noncomputable def gittinsStoppingRatio {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (α : ℝ) (h : ℝ → ℝ) (Y : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) : ℝ :=
  (∫ ω, stoppedDiscountedReward α h Y τ ω ∂P) / (1 - ∫ ω, discountedStop α τ ω ∂P)

theorem gittinsStoppingRatio_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (α : ℝ) (h : ℝ → ℝ) (Y : ℝ≥0 → Ω → ℝ) :
    gittinsStoppingRatio P α h Y = fun τ ↦
      (∫ ω, stoppedDiscountedReward α h Y τ ω ∂P) / (1 - ∫ ω, discountedStop α τ ω ∂P) := rfl

@[simp, grind =]
theorem gittinsStoppingRatio_apply {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (α : ℝ) (h : ℝ → ℝ) (Y : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) :
    gittinsStoppingRatio P α h Y τ =
      (∫ ω, stoppedDiscountedReward α h Y τ ω ∂P) / (1 - ∫ ω, discountedStop α τ ω ∂P) := rfl

/-- Single-arm stochastic Gittins index
$M_{\alpha, Y} = \sup_{\tau \in \mathcal{T}_+}
\frac{\mathbb{E}\left[\int_0^\tau h(Y_s) e^{-\alpha s}\,\mathrm{d}s\right]}
{1 - \mathbb{E}[e^{-\alpha \tau}]}$. -/
noncomputable def gittinsIndex {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (α : ℝ) (h : ℝ → ℝ) (Y : ℝ≥0 → Ω → ℝ) : ℝ :=
  sSup (gittinsStoppingRatio P α h Y '' posStoppingTimes ℱ P α)

theorem gittinsIndex_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (α : ℝ) (h : ℝ → ℝ) (Y : ℝ≥0 → Ω → ℝ) :
    gittinsIndex ℱ P α h Y =
      sSup (gittinsStoppingRatio P α h Y '' posStoppingTimes ℱ P α) := rfl

/-- Canonical pathwise solution $X_t^x(\omega)$ of the scalar additive-noise diffusion SDE
$\mathrm{d}X_t = \mu(X_t)\,\mathrm{d}t + \sigma\,\mathrm{d}W_t$ starting at $X_0^x = x$. -/
noncomputable def diffusionArmProcess {Ω : Type*}
    (μ : ℝ → ℝ) (σ : ℝ) (W : ℝ≥0 → Ω → ℝ) (x : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  pathwiseAdditiveSDESolution μ x (fun s ↦ σ * W s ω) t

theorem diffusionArmProcess_def {Ω : Type*} (μ : ℝ → ℝ) (σ : ℝ) (W : ℝ≥0 → Ω → ℝ) (x : ℝ) :
    diffusionArmProcess μ σ W x =
      fun t ω ↦ pathwiseAdditiveSDESolution μ x (fun s ↦ σ * W s ω) t := rfl

@[simp, grind =]
theorem diffusionArmProcess_apply {Ω : Type*}
    (μ : ℝ → ℝ) (σ : ℝ) (W : ℝ≥0 → Ω → ℝ) (x : ℝ) (t : ℝ≥0) (ω : Ω) :
    diffusionArmProcess μ σ W x t ω =
      pathwiseAdditiveSDESolution μ x (fun s ↦ σ * W s ω) t := rfl

theorem diffusionArmProcess_zero {Ω : Type*}
    (μ : ℝ → ℝ) (σ : ℝ) (W : ℝ≥0 → Ω → ℝ) (x : ℝ) (ω : Ω) :
    diffusionArmProcess μ σ W x 0 ω = x :=
  pathwiseAdditiveSDESolution_apply_zero μ x _

/-- Stochastic Gittins index $M_\alpha(x)$ of the scalar diffusion
$\mathrm{d}X_t = \mu(X_t)\,\mathrm{d}t + \sigma\,\mathrm{d}W_t$ as a function of initial state
$x \in \mathbb{R}$. -/
noncomputable def diffusionGittinsIndex {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (μ : ℝ → ℝ) (σ α : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  gittinsIndex ℱ P α h (diffusionArmProcess μ σ W x)

theorem diffusionGittinsIndex_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (μ : ℝ → ℝ) (σ α : ℝ) (h : ℝ → ℝ) :
    diffusionGittinsIndex ℱ W P μ σ α h =
      fun x ↦ gittinsIndex ℱ P α h (diffusionArmProcess μ σ W x) := rfl

@[simp, grind =]
theorem diffusionGittinsIndex_apply {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (μ : ℝ → ℝ) (σ α : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    diffusionGittinsIndex ℱ W P μ σ α h x =
      gittinsIndex ℱ P α h (diffusionArmProcess μ σ W x) := rfl

/-! ### 4. Infinitesimal generator, Wronskian, and ODE boundary conditions -/

/-- Wronskian determinant $W[f, g](x) = f(x) g'(x) - f'(x) g(x)$ of two scalar functions,
built on `TauCeti.scalarWronskian`. -/
noncomputable def wronskian (f g : ℝ → ℝ) (x : ℝ) : ℝ :=
  scalarWronskian f (deriv f) g (deriv g) x

theorem wronskian_def (f g : ℝ → ℝ) :
    wronskian f g = scalarWronskian f (deriv f) g (deriv g) := rfl

@[simp, grind =]
theorem wronskian_apply (f g : ℝ → ℝ) (x : ℝ) :
    wronskian f g x = f x * deriv g x - deriv f x * g x :=
  scalarWronskian_apply f (deriv f) g (deriv g) x

theorem wronskian_self (f : ℝ → ℝ) (x : ℝ) : wronskian f f x = 0 :=
  scalarWronskian_self f (deriv f) x

theorem wronskian_swap (f g : ℝ → ℝ) (x : ℝ) : wronskian g f x = -wronskian f g x :=
  scalarWronskian_swap f (deriv f) g (deriv g) x

theorem wronskian_one_left (g : ℝ → ℝ) (x : ℝ) : wronskian (fun _ ↦ 1) g x = deriv g x := by
  simp [wronskian_apply]

theorem wronskian_one_right (f : ℝ → ℝ) (x : ℝ) : wronskian f (fun _ ↦ 1) x = -deriv f x := by
  simp [wronskian_apply]

/-- Representation of `wronskian f g x` as the $2 \times 2$ determinant
$\det \begin{pmatrix} f(x) & g(x) \\ f'(x) & g'(x) \end{pmatrix}$. -/
theorem wronskian_eq_det (f g : ℝ → ℝ) (x : ℝ) :
    wronskian f g x =
      (Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then f x else g x)
        else (if j = 0 then deriv f x else deriv g x)).det := by
  rw [Matrix.det_fin_two]
  simp only [wronskian_apply, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  ring

/-- Discounted infinitesimal generator
$\mathcal{L}_\alpha[f](x) = \frac{\sigma^2}{2} f''(x) + \mu(x) f'(x) - \alpha f(x)$,
built on `ProbabilityTheory.itoGenerator`. -/
noncomputable def discountedGenerator (σ : ℝ) (μ : ℝ → ℝ) (α : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  itoGenerator μ (fun _ ↦ σ) f x - α * f x

theorem discountedGenerator_def (σ : ℝ) (μ : ℝ → ℝ) (α : ℝ) (f : ℝ → ℝ) :
    discountedGenerator σ μ α f = fun x ↦ itoGenerator μ (fun _ ↦ σ) f x - α * f x := rfl

@[simp, grind =]
theorem discountedGenerator_apply (σ : ℝ) (μ : ℝ → ℝ) (α : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    discountedGenerator σ μ α f x =
      (σ ^ 2 / 2) * deriv (deriv f) x + μ x * deriv f x - α * f x := by
  rw [discountedGenerator, itoGenerator_apply]
  ring

theorem discountedGenerator_zero (σ : ℝ) (μ : ℝ → ℝ) (α : ℝ) (x : ℝ) :
    discountedGenerator σ μ α 0 x = 0 := by
  simp [discountedGenerator_apply]

theorem discountedGenerator_const (σ : ℝ) (μ : ℝ → ℝ) (α c x : ℝ) :
    discountedGenerator σ μ α (fun _ ↦ c) x = -α * c := by
  simp [discountedGenerator_apply]

theorem discountedGenerator_const_mul (σ : ℝ) (μ : ℝ → ℝ) (α c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    discountedGenerator σ μ α (fun y ↦ c * f y) x = c * discountedGenerator σ μ α f x := by
  simp only [discountedGenerator, itoGenerator_const_mul]
  ring

theorem discountedGenerator_neg (σ : ℝ) (μ : ℝ → ℝ) (α : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    discountedGenerator σ μ α (-f) x = -discountedGenerator σ μ α f x := by
  have h := discountedGenerator_const_mul σ μ α (-1) f x
  simpa [Pi.neg_def] using h

theorem discountedGenerator_add {σ : ℝ} {μ : ℝ → ℝ} {α : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : ℝ) :
    discountedGenerator σ μ α (f + g) x =
      discountedGenerator σ μ α f x + discountedGenerator σ μ α g x := by
  simp only [discountedGenerator, Pi.add_apply, itoGenerator_add μ (fun _ ↦ σ) hf hg x]
  ring

theorem discountedGenerator_sub {σ : ℝ} {μ : ℝ → ℝ} {α : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : ℝ) :
    discountedGenerator σ μ α (f - g) x =
      discountedGenerator σ μ α f x - discountedGenerator σ μ α g x := by
  have hneg : ContDiff ℝ 2 (-g) := hg.neg
  have h := discountedGenerator_add (σ := σ) (μ := μ) (α := α) hf hneg x
  rw [sub_eq_add_neg, h, discountedGenerator_neg]
  ring

/-- Karatzas drift-derivative condition $0 < \alpha_0 \le \alpha - \mu'(x) \le \beta$ for all
$x \in \mathbb{R}$. -/
def SatisfiesKaratzasDriftCondition (μ : ℝ → ℝ) (α α₀ β : ℝ) : Prop :=
  0 < α₀ ∧ 0 < β ∧ ∀ x, α₀ ≤ α - deriv μ x ∧ α - deriv μ x ≤ β

@[simp, grind =]
theorem satisfiesKaratzasDriftCondition_iff {μ : ℝ → ℝ} {α α₀ β : ℝ} :
    SatisfiesKaratzasDriftCondition μ α α₀ β ↔
      0 < α₀ ∧ 0 < β ∧ ∀ x, α₀ ≤ α - deriv μ x ∧ α - deriv μ x ≤ β := Iff.rfl

/-- Strict Karatzas drift-derivative condition $0 < \alpha_0 < \alpha - m'(x) < b$ for all
$x \in \mathbb{R}$. -/
def SatisfiesStrictKaratzasCondition (m : ℝ → ℝ) (α α₀ b : ℝ) : Prop :=
  0 < α₀ ∧ 0 < b ∧ ∀ x, α₀ < α - deriv m x ∧ α - deriv m x < b

@[simp, grind =]
theorem satisfiesStrictKaratzasCondition_iff {m : ℝ → ℝ} {α α₀ b : ℝ} :
    SatisfiesStrictKaratzasCondition m α α₀ b ↔
      0 < α₀ ∧ 0 < b ∧ ∀ x, α₀ < α - deriv m x ∧ α - deriv m x < b := Iff.rfl

theorem SatisfiesStrictKaratzasCondition.toKaratzasDriftCondition {m : ℝ → ℝ} {α α₀ b : ℝ}
    (h : SatisfiesStrictKaratzasCondition m α α₀ b) :
    SatisfiesKaratzasDriftCondition m α α₀ b :=
  ⟨h.1, h.2.1, fun x ↦ ⟨(h.2.2 x).1.le, (h.2.2 x).2.le⟩⟩

/-- Homogeneous second-order ODE boundary system for $(\varphi_\alpha, \eta_\alpha)$:
$\mathcal{L}_\alpha[\varphi_\alpha] = \mathcal{L}_\alpha[\eta_\alpha] = 0$,
$W[\varphi_\alpha, \eta_\alpha](x) \neq 0$ for all $x \in \mathbb{R}$,
$\lim_{x \to +\infty} \varphi_\alpha(x) = 0$, and $\lim_{x \to -\infty} \eta_\alpha(x) = 0$. -/
def SatisfiesHomogeneousBoundaryODE (σ : ℝ) (μ : ℝ → ℝ) (α : ℝ) (φ η : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 φ ∧
    ContDiff ℝ 2 η ∧
    (∀ x, discountedGenerator σ μ α φ x = 0) ∧
    (∀ x, discountedGenerator σ μ α η x = 0) ∧
    (∀ x, wronskian φ η x ≠ 0) ∧
    Tendsto φ atTop (𝓝 0) ∧
    Tendsto η atBot (𝓝 0)

@[simp, grind =]
theorem satisfiesHomogeneousBoundaryODE_iff {σ : ℝ} {μ : ℝ → ℝ} {α : ℝ} {φ η : ℝ → ℝ} :
    SatisfiesHomogeneousBoundaryODE σ μ α φ η ↔
      ContDiff ℝ 2 φ ∧
        ContDiff ℝ 2 η ∧
        (∀ x, discountedGenerator σ μ α φ x = 0) ∧
        (∀ x, discountedGenerator σ μ α η x = 0) ∧
        (∀ x, wronskian φ η x ≠ 0) ∧
        Tendsto φ atTop (𝓝 0) ∧
        Tendsto η atBot (𝓝 0) := Iff.rfl

/-! ### 5. Analytic resolvent, Wronskian, Doob-transform, and DMPS Gittins formulas -/

/-- Lower variation-of-parameters integral
$\Pi_1(x) = \int_{-\infty}^x
\frac{2 h(s) \eta_\alpha(s)}{\sigma^2 W[\varphi_\alpha, \eta_\alpha](s)}\,\mathrm{d}s$. -/
noncomputable def resolventIntegralLower (σ : ℝ) (h φ η : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in Iic x, (2 * h s * η s) / (σ ^ 2 * wronskian φ η s)

theorem resolventIntegralLower_def (σ : ℝ) (h φ η : ℝ → ℝ) :
    resolventIntegralLower σ h φ η =
      fun x ↦ ∫ s in Iic x, (2 * h s * η s) / (σ ^ 2 * wronskian φ η s) := rfl

@[simp, grind =]
theorem resolventIntegralLower_apply (σ : ℝ) (h φ η : ℝ → ℝ) (x : ℝ) :
    resolventIntegralLower σ h φ η x =
      ∫ s in Iic x, (2 * h s * η s) / (σ ^ 2 * wronskian φ η s) := rfl

/-- Upper variation-of-parameters integral
$\Pi_2(x) = \int_x^\infty
\frac{2 h(s) \varphi_\alpha(s)}{\sigma^2 W[\varphi_\alpha, \eta_\alpha](s)}\,\mathrm{d}s$. -/
noncomputable def resolventIntegralUpper (σ : ℝ) (h φ η : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in Ioi x, (2 * h s * φ s) / (σ ^ 2 * wronskian φ η s)

theorem resolventIntegralUpper_def (σ : ℝ) (h φ η : ℝ → ℝ) :
    resolventIntegralUpper σ h φ η =
      fun x ↦ ∫ s in Ioi x, (2 * h s * φ s) / (σ ^ 2 * wronskian φ η s) := rfl

@[simp, grind =]
theorem resolventIntegralUpper_apply (σ : ℝ) (h φ η : ℝ → ℝ) (x : ℝ) :
    resolventIntegralUpper σ h φ η x =
      ∫ s in Ioi x, (2 * h s * φ s) / (σ ^ 2 * wronskian φ η s) := rfl

/-- Bounded variation-of-parameters resolvent solution
$p_\alpha(x) = \varphi_\alpha(x)\Pi_1(x) + \eta_\alpha(x)\Pi_2(x)$ solving
$\mathcal{L}_\alpha[p_\alpha] = -h$. -/
noncomputable def resolventSolution (σ : ℝ) (h φ η : ℝ → ℝ) (x : ℝ) : ℝ :=
  φ x * resolventIntegralLower σ h φ η x + η x * resolventIntegralUpper σ h φ η x

theorem resolventSolution_def (σ : ℝ) (h φ η : ℝ → ℝ) :
    resolventSolution σ h φ η =
      fun x ↦ φ x * resolventIntegralLower σ h φ η x + η x * resolventIntegralUpper σ h φ η x :=
  rfl

@[simp, grind =]
theorem resolventSolution_apply (σ : ℝ) (h φ η : ℝ → ℝ) (x : ℝ) :
    resolventSolution σ h φ η x =
      φ x * resolventIntegralLower σ h φ η x + η x * resolventIntegralUpper σ h φ η x := rfl

/-- Mixed-sign candidate $-\varphi_\alpha(x)\Pi_1(x) + \eta_\alpha(x)\Pi_2(x)$ printed in the
inhomogeneous ODE display of `arXiv:2311.13461v1`, retained for counterexample verification. -/
noncomputable def paperSignedResolventCandidate (σ : ℝ) (h φ η : ℝ → ℝ) (x : ℝ) : ℝ :=
  -φ x * resolventIntegralLower σ h φ η x + η x * resolventIntegralUpper σ h φ η x

@[simp, grind =]
theorem paperSignedResolventCandidate_apply (σ : ℝ) (h φ η : ℝ → ℝ) (x : ℝ) :
    paperSignedResolventCandidate σ h φ η x =
      -φ x * resolventIntegralLower σ h φ η x + η x * resolventIntegralUpper σ h φ η x := rfl

/-- Karatzas Wronskian representation
$\frac{W[p_\alpha, \varphi_\alpha](x)}{W[1, \varphi_\alpha](x)}$ of the Gittins index. -/
noncomputable def gittinsWronskianFormula (p φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  wronskian p φ x / wronskian (fun _ ↦ 1) φ x

theorem gittinsWronskianFormula_def (p φ : ℝ → ℝ) :
    gittinsWronskianFormula p φ = fun x ↦ wronskian p φ x / wronskian (fun _ ↦ 1) φ x := rfl

@[simp, grind =]
theorem gittinsWronskianFormula_apply (p φ : ℝ → ℝ) (x : ℝ) :
    gittinsWronskianFormula p φ x = wronskian p φ x / wronskian (fun _ ↦ 1) φ x := rfl

/-- Alternative homogeneous-ODE integral representation of the Gittins index:
$\frac{W[\varphi_\alpha, \eta_\alpha](x)}{W[\varphi_\alpha, 1](x)}
\int_x^\infty
\frac{2 h(s)\varphi_\alpha(s)}{\sigma^2 W[\varphi_\alpha, \eta_\alpha](s)}\,\mathrm{d}s$. -/
noncomputable def gittinsAnalyticFormula (σ : ℝ) (h φ η : ℝ → ℝ) (x : ℝ) : ℝ :=
  (wronskian φ η x / wronskian φ (fun _ ↦ 1) x) * resolventIntegralUpper σ h φ η x

theorem gittinsAnalyticFormula_def (σ : ℝ) (h φ η : ℝ → ℝ) :
    gittinsAnalyticFormula σ h φ η =
      fun x ↦ (wronskian φ η x / wronskian φ (fun _ ↦ 1) x) * resolventIntegralUpper σ h φ η x :=
  rfl

@[simp, grind =]
theorem gittinsAnalyticFormula_apply (σ : ℝ) (h φ η : ℝ → ℝ) (x : ℝ) :
    gittinsAnalyticFormula σ h φ η x =
      (wronskian φ η x / wronskian φ (fun _ ↦ 1) x) * resolventIntegralUpper σ h φ η x := rfl

/-- Doob $h$-transformed drift $m(x) = \mu(x) + \sigma^2 \partial_x \ln F_\Gamma(x)$. -/
noncomputable def doobModifiedDrift (σ : ℝ) (μ F : ℝ → ℝ) (x : ℝ) : ℝ :=
  μ x + σ ^ 2 * deriv (fun y ↦ Real.log (F y)) x

theorem doobModifiedDrift_def (σ : ℝ) (μ F : ℝ → ℝ) :
    doobModifiedDrift σ μ F = fun x ↦ μ x + σ ^ 2 * deriv (fun y ↦ Real.log (F y)) x := rfl

@[simp, grind =]
theorem doobModifiedDrift_apply (σ : ℝ) (μ F : ℝ → ℝ) (x : ℝ) :
    doobModifiedDrift σ μ F x = μ x + σ ^ 2 * deriv (fun y ↦ Real.log (F y)) x := rfl

/-- Measure-changed Wronskian integral formula for $M_{\alpha, \Gamma}(x)$:
$\frac{W[\varphi_{\alpha+\Gamma}, \eta_{\alpha+\Gamma}](x)}{W[\varphi_{\alpha+\Gamma}, F_\Gamma](x)}
\int_x^\infty \frac{2 h(s)\varphi_{\alpha+\Gamma}(s) F_\Gamma(s)}
{\sigma^2 W[\varphi_{\alpha+\Gamma}, \eta_{\alpha+\Gamma}](s)}\,\mathrm{d}s$. -/
noncomputable def doobGittinsFormula (σ : ℝ) (h φ η F : ℝ → ℝ) (x : ℝ) : ℝ :=
  (wronskian φ η x / wronskian φ F x) *
    ∫ s in Ioi x, (2 * h s * φ s * F s) / (σ ^ 2 * wronskian φ η s)

theorem doobGittinsFormula_def (σ : ℝ) (h φ η F : ℝ → ℝ) :
    doobGittinsFormula σ h φ η F = fun x ↦
      (wronskian φ η x / wronskian φ F x) *
        ∫ s in Ioi x, (2 * h s * φ s * F s) / (σ ^ 2 * wronskian φ η s) := rfl

@[simp, grind =]
theorem doobGittinsFormula_apply (σ : ℝ) (h φ η F : ℝ → ℝ) (x : ℝ) :
    doobGittinsFormula σ h φ η F x =
      (wronskian φ η x / wronskian φ F x) *
        ∫ s in Ioi x, (2 * h s * φ s * F s) / (σ ^ 2 * wronskian φ η s) := rfl

/-- Closed-form Gittins index of driftless Brownian motion
$\mathrm{d}X_t = \sigma_1\,\mathrm{d}W_t$:
$M_\alpha(x) = \frac{1}{\alpha}\int_0^\infty h\left(x + \frac{\sigma_1 z}{\sqrt{2\alpha}}\right)
e^{-z}\,\mathrm{d}z$. -/
noncomputable def bmGittinsFormula (σ₁ α : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / α) * ∫ z in Ioi (0 : ℝ), h (x + σ₁ * z / Real.sqrt (2 * α)) * Real.exp (-z)

theorem bmGittinsFormula_def (σ₁ α : ℝ) (h : ℝ → ℝ) :
    bmGittinsFormula σ₁ α h =
      fun x ↦ (1 / α) * ∫ z in Ioi (0 : ℝ), h (x + σ₁ * z / Real.sqrt (2 * α)) * Real.exp (-z) :=
  rfl

@[simp, grind =]
theorem bmGittinsFormula_apply (σ₁ α : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    bmGittinsFormula σ₁ α h x =
      (1 / α) * ∫ z in Ioi (0 : ℝ), h (x + σ₁ * z / Real.sqrt (2 * α)) * Real.exp (-z) := rfl

/-- Exponential spatial decay rate $\beta = \frac{\sqrt{\mu^2 + 2\alpha\sigma^2} - \mu}{\sigma^2}$
for drifted Brownian motion $\mathrm{d}X_t = \mu\,\mathrm{d}t + \sigma\,\mathrm{d}W_t$. -/
noncomputable def driftedBmRateBeta (μ σ α : ℝ) : ℝ :=
  (Real.sqrt (μ ^ 2 + 2 * α * σ ^ 2) - μ) / σ ^ 2

@[simp, grind =]
theorem driftedBmRateBeta_apply (μ σ α : ℝ) :
    driftedBmRateBeta μ σ α = (Real.sqrt (μ ^ 2 + 2 * α * σ ^ 2) - μ) / σ ^ 2 := rfl

/-- Closed-form Gittins index of drifted Brownian motion
$\mathrm{d}X_t = \mu\,\mathrm{d}t + \sigma\,\mathrm{d}W_t$:
$M_\alpha(x) = \frac{1}{\alpha}\int_0^\infty
h\left(x + \frac{z}{\beta}\right) e^{-z}\,\mathrm{d}z$. -/
noncomputable def driftedBmGittinsFormula (μ σ α : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / α) * ∫ z in Ioi (0 : ℝ), h (x + z / driftedBmRateBeta μ σ α) * Real.exp (-z)

theorem driftedBmGittinsFormula_def (μ σ α : ℝ) (h : ℝ → ℝ) :
    driftedBmGittinsFormula μ σ α h =
      fun x ↦ (1 / α) * ∫ z in Ioi (0 : ℝ), h (x + z / driftedBmRateBeta μ σ α) * Real.exp (-z) :=
  rfl

@[simp, grind =]
theorem driftedBmGittinsFormula_apply (μ σ α : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    driftedBmGittinsFormula μ σ α h x =
      (1 / α) * ∫ z in Ioi (0 : ℝ), h (x + z / driftedBmRateBeta μ σ α) * Real.exp (-z) := rfl

/-- Spread wave-number $A = \frac{\sqrt{2\Gamma}}{\sigma}$ of the dynamic mean-preserving spread
(DMPS) diffusion. -/
noncomputable def dmpsRateA (σ Γ : ℝ) : ℝ :=
  Real.sqrt (2 * Γ) / σ

@[simp, grind =]
theorem dmpsRateA_apply (σ Γ : ℝ) : dmpsRateA σ Γ = Real.sqrt (2 * Γ) / σ := rfl

/-- Combined discount-spread wave-number $B = \frac{\sqrt{2(\alpha + \Gamma)}}{\sigma}$ of the
DMPS diffusion. -/
noncomputable def dmpsRateB (σ α Γ : ℝ) : ℝ :=
  Real.sqrt (2 * (α + Γ)) / σ

@[simp, grind =]
theorem dmpsRateB_apply (σ α Γ : ℝ) : dmpsRateB σ α Γ = Real.sqrt (2 * (α + Γ)) / σ := rfl

/-- Drift $m(x) = \sigma^2 A \tanh(A x)$ of the non-Gaussian DMPS diffusion. -/
noncomputable def dmpsDrift (σ Γ x : ℝ) : ℝ :=
  σ ^ 2 * dmpsRateA σ Γ * Real.tanh (dmpsRateA σ Γ * x)

theorem dmpsDrift_def (σ Γ : ℝ) :
    dmpsDrift σ Γ = fun x ↦ σ ^ 2 * dmpsRateA σ Γ * Real.tanh (dmpsRateA σ Γ * x) := rfl

@[simp, grind =]
theorem dmpsDrift_apply (σ Γ x : ℝ) :
    dmpsDrift σ Γ x = σ ^ 2 * dmpsRateA σ Γ * Real.tanh (dmpsRateA σ Γ * x) := rfl

/-- Negative-branch weight
$\rho_-(x) = \frac{2}{2\alpha + \sigma^2 (B - A)^2 e^{-2 A x}}$ of the DMPS Gittins index. -/
noncomputable def dmpsRhoMinus (σ α Γ x : ℝ) : ℝ :=
  2 / (2 * α + σ ^ 2 * (dmpsRateB σ α Γ - dmpsRateA σ Γ) ^ 2 * Real.exp (-2 * dmpsRateA σ Γ * x))

theorem dmpsRhoMinus_def (σ α Γ : ℝ) :
    dmpsRhoMinus σ α Γ = fun x ↦
      2 / (2 * α +
        σ ^ 2 * (dmpsRateB σ α Γ - dmpsRateA σ Γ) ^ 2 * Real.exp (-2 * dmpsRateA σ Γ * x)) := rfl

@[simp, grind =]
theorem dmpsRhoMinus_apply (σ α Γ x : ℝ) :
    dmpsRhoMinus σ α Γ x =
      2 / (2 * α +
        σ ^ 2 * (dmpsRateB σ α Γ - dmpsRateA σ Γ) ^ 2 * Real.exp (-2 * dmpsRateA σ Γ * x)) := rfl

/-- Positive-branch weight
$\rho_+(x) = \frac{2}{2\alpha + \sigma^2 (B + A)^2 e^{2 A x}}$ of the DMPS Gittins index. -/
noncomputable def dmpsRhoPlus (σ α Γ x : ℝ) : ℝ :=
  2 / (2 * α + σ ^ 2 * (dmpsRateB σ α Γ + dmpsRateA σ Γ) ^ 2 * Real.exp (2 * dmpsRateA σ Γ * x))

theorem dmpsRhoPlus_def (σ α Γ : ℝ) :
    dmpsRhoPlus σ α Γ = fun x ↦
      2 / (2 * α +
        σ ^ 2 * (dmpsRateB σ α Γ + dmpsRateA σ Γ) ^ 2 * Real.exp (2 * dmpsRateA σ Γ * x)) := rfl

@[simp, grind =]
theorem dmpsRhoPlus_apply (σ α Γ x : ℝ) :
    dmpsRhoPlus σ α Γ x =
      2 / (2 * α +
        σ ^ 2 * (dmpsRateB σ α Γ + dmpsRateA σ Γ) ^ 2 * Real.exp (2 * dmpsRateA σ Γ * x)) := rfl

/-- Negative-branch Laplace quadrature
$S_-(x) = \int_0^\infty h\left(x + \frac{s}{B - A}\right) e^{-s}\,\mathrm{d}s$ of the DMPS
Gittins index. -/
noncomputable def dmpsQuadMinus (σ α Γ : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), h (x + s / (dmpsRateB σ α Γ - dmpsRateA σ Γ)) * Real.exp (-s)

theorem dmpsQuadMinus_def (σ α Γ : ℝ) (h : ℝ → ℝ) :
    dmpsQuadMinus σ α Γ h = fun x ↦
      ∫ s in Ioi (0 : ℝ), h (x + s / (dmpsRateB σ α Γ - dmpsRateA σ Γ)) * Real.exp (-s) := rfl

@[simp, grind =]
theorem dmpsQuadMinus_apply (σ α Γ : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    dmpsQuadMinus σ α Γ h x =
      ∫ s in Ioi (0 : ℝ), h (x + s / (dmpsRateB σ α Γ - dmpsRateA σ Γ)) * Real.exp (-s) := rfl

/-- Positive-branch Laplace quadrature
$S_+(x) = \int_0^\infty h\left(x + \frac{s}{B + A}\right) e^{-s}\,\mathrm{d}s$ of the DMPS
Gittins index. -/
noncomputable def dmpsQuadPlus (σ α Γ : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), h (x + s / (dmpsRateB σ α Γ + dmpsRateA σ Γ)) * Real.exp (-s)

theorem dmpsQuadPlus_def (σ α Γ : ℝ) (h : ℝ → ℝ) :
    dmpsQuadPlus σ α Γ h = fun x ↦
      ∫ s in Ioi (0 : ℝ), h (x + s / (dmpsRateB σ α Γ + dmpsRateA σ Γ)) * Real.exp (-s) := rfl

@[simp, grind =]
theorem dmpsQuadPlus_apply (σ α Γ : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    dmpsQuadPlus σ α Γ h x =
      ∫ s in Ioi (0 : ℝ), h (x + s / (dmpsRateB σ α Γ + dmpsRateA σ Γ)) * Real.exp (-s) := rfl

/-- Closed-form Gittins index $M_{\alpha, \Gamma}(x) = \rho_-(x) S_-(x) + \rho_+(x) S_+(x)$ of
the non-Gaussian DMPS diffusion. -/
noncomputable def dmpsGittinsFormula (σ α Γ : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  dmpsRhoMinus σ α Γ x * dmpsQuadMinus σ α Γ h x +
    dmpsRhoPlus σ α Γ x * dmpsQuadPlus σ α Γ h x

theorem dmpsGittinsFormula_def (σ α Γ : ℝ) (h : ℝ → ℝ) :
    dmpsGittinsFormula σ α Γ h = fun x ↦
      dmpsRhoMinus σ α Γ x * dmpsQuadMinus σ α Γ h x +
        dmpsRhoPlus σ α Γ x * dmpsQuadPlus σ α Γ h x := rfl

@[simp, grind =]
theorem dmpsGittinsFormula_apply (σ α Γ : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    dmpsGittinsFormula σ α Γ h x =
      dmpsRhoMinus σ α Γ x * dmpsQuadMinus σ α Γ h x +
        dmpsRhoPlus σ α Γ x * dmpsQuadPlus σ α Γ h x := rfl

end Papers.arxiv_2311_13461
