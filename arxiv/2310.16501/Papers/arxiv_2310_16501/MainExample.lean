module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cong Li, Tianjiao Feng, Xiudeng Zheng,
   Sabin Lessard, Yi Tao, "Noise-induced stochastic Nash equilibrium", arXiv:2310.16501 (v1),
   https://arxiv.org/abs/2310.16501v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16501.BifurcationExistence
public import Mathlib.Probability.Distributions.Bernoulli

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Stochastic Nash Equilibrium: Main-Text Stag-Hunt Example

Formalization of the main-text worked example in `arXiv:2310.16501v1` ("An example", Eq. 13–20,
lines 271–341) on a genuine two-point discrete probability measure
(`ProbabilityTheory.bernoulliMeasure`), including exact equilibrium thresholds, the small-$\mu$
quadratic approximation, nonexistence of interior strong SNE for small $p$, asymptotic existence
of two completely mixed strong SNE for large $p$, and a concrete witness establishing Conclusion
item (iv).

## Main declarations

- `stagHuntPayoff`, `stagHuntBoolPayoff`, `boolBernoulliMeasure`: random $2 \times 2$ matrix
  (Eq. 13) and Bernoulli shock distribution.
- `stagHunt_shock_moments`: mean $\bar{\xi} = pb$ and variance $\sigma_\xi^2 = p(1 - p)b^2$.
- `stagHuntBool_prob_lt_one`, `stagHunt_one_isStrongSNE`, `stagHunt_zero_isStrongSNE_iff`,
  `stagHunt_interior_isStrongSNE_iff`: exact equilibrium analysis (Eq. 14–17).
- `stagHunt_approx_roots`, `stagHunt_small_mu_two_mixed`, `stagHunt_small_mu_no_mixed`:
  small-$\mu$ quadratic approximation (Eq. 18–20), asymptotic existence of two completely mixed
  strong SNE for $p > p_0$, and nonexistence of interior strong SNE for $p < p_0$.
- `twoMixedStrongSNE_witness`: concrete non-degenerate game with two completely mixed strong SNE
  and pure strong SNE $(1, 0)$ (Conclusion item (iv), abstract lines 78–80).

## Source correspondence

- `Li_etal_Stochastic_Nash_arXiv.tex`, `arXiv:2310.16501v1`:
  - "An example" (Eq. 13–20, lines 271–341, and Fig. 1).
  - "Conclusion" item (iv) (lines 353–358).
-/

public section

namespace Papers.arxiv_2310_16501

open MeasureTheory ProbabilityTheory

section MainExample

/-- Main-text random payoff matrix (Eq. 13):
$\mathbf{A}(\xi) = \begin{pmatrix} \mu + a & \mu + a \\ \mu & \mu + \xi \end{pmatrix}$. -/
noncomputable def stagHuntPayoff (μ a ξ : ℝ) : PayoffMatrix2 :=
  Matrix.of ![![μ + a, μ + a], ![μ, μ + ξ]]

@[simp]
lemma stagHuntPayoff_apply (μ a ξ : ℝ) :
    stagHuntPayoff μ a ξ 0 0 = μ + a ∧ stagHuntPayoff μ a ξ 0 1 = μ + a ∧
      stagHuntPayoff μ a ξ 1 0 = μ ∧ stagHuntPayoff μ a ξ 1 1 = μ + ξ := by
  simp [stagHuntPayoff]

lemma stagHunt_strategyDiff (μ a ξ x : ℝ) :
    strategyDiff (stagHuntPayoff μ a ξ) x = a - (1 - x) * ξ := by
  simp only [strategyDiff_eq, stagHuntPayoff_apply]
  ring

lemma stagHunt_strategyPayoff_self (μ a ξ x : ℝ) :
    strategyPayoff (stagHuntPayoff μ a ξ) x x = μ + a * x + (1 - x) ^ 2 * ξ := by
  simp only [strategyPayoff_eq, stagHuntPayoff_apply]
  ring

lemma stagHunt_measurablePayoff (μ a : ℝ) :
    MeasurablePayoff (fun ξ : ℝ ↦ stagHuntPayoff μ a ξ) := by
  rw [measurablePayoff_iff]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [stagHuntPayoff, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one] <;>
    fun_prop

/-- To apply our general uniformly-bounded theorems cleanly on a 2-point sample space `Bool`,
we define the `Bool`-indexed matrix `stagHuntBoolPayoff μ a b`. -/
noncomputable def stagHuntBoolPayoff (μ a b : ℝ) (ω : Bool) : PayoffMatrix2 :=
  stagHuntPayoff μ a (cond ω b 0)

lemma stagHuntBool_measurable (μ a b : ℝ) : MeasurablePayoff (stagHuntBoolPayoff μ a b) := by
  rw [measurablePayoff_iff]
  intro i j
  exact measurable_of_countable _

lemma stagHuntBool_bounded {μ a b : ℝ} (hμ : 0 < μ) (ha : 0 < a) (hab : a < b) :
    IsUniformlyBoundedPos (stagHuntBoolPayoff μ a b) μ (μ + b) := by
  rw [isUniformlyBoundedPos_iff]
  refine ⟨hμ, fun ω i j ↦ ?_⟩
  cases ω <;> fin_cases i <;> fin_cases j <;>
    simp only [stagHuntBoolPayoff, stagHuntPayoff, Fin.zero_eta, Fin.isValue, Fin.mk_one,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Bool.cond_true,
      Bool.cond_false] <;>
    constructor <;>
    linarith

/-- Two-point probability measure on `Bool` assigning probability $p$ to `true`
and $1 - p$ to `false`. -/
noncomputable def boolBernoulliMeasure (p : Set.Icc (0 : ℝ) 1) : Measure Bool :=
  bernoulliMeasure true false p

lemma boolBernoulli_isProb (p : Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (boolBernoulliMeasure p) := by
  dsimp [boolBernoulliMeasure]
  infer_instance

lemma integral_boolBernoulli (p : Set.Icc (0 : ℝ) 1) (f : Bool → ℝ) :
    ∫ ω, f ω ∂(boolBernoulliMeasure p) = p.1 * f true + (1 - p.1) * f false := by
  rw [boolBernoulliMeasure, integral_bernoulliMeasure]
  simp only [smul_eq_mul]

/-- Mean and variance of the Bernoulli shock $\xi \in \{b, 0\}$ (lines 278–280):
$\bar{\xi} = pb$ and $\sigma_\xi^2 = p(1 - p)b^2$. -/
lemma stagHunt_shock_moments (b : ℝ) (p : Set.Icc (0 : ℝ) 1) :
    (∫ ω, cond ω b (0 : ℝ) ∂(boolBernoulliMeasure p)) = p.1 * b ∧
      (∫ ω, (cond ω b (0 : ℝ) - p.1 * b) ^ 2 ∂(boolBernoulliMeasure p)) =
        p.1 * (1 - p.1) * b ^ 2 := by
  rw [integral_boolBernoulli, integral_boolBernoulli]
  simp only [Bool.cond_true, Bool.cond_false]
  exact ⟨by ring, by ring⟩

/-- In the main-text example (Eq. 13–14), $\mathbb{P}((\mathbf{A}\mathbf{x})_1 =
(\mathbf{A}\mathbf{x})_2) < 1$ for every $x \in [0, 1]$ whenever $p < 1$ and $a > 0$. -/
lemma stagHuntBool_prob_lt_one {μ a b : ℝ} (ha : 0 < a) {p : Set.Icc (0 : ℝ) 1}
    (hp1 : p.1 < 1) (x : ℝ) :
    boolBernoulliMeasure p {ω : Bool | strategyDiff (stagHuntBoolPayoff μ a b ω) x = 0} < 1 := by
  have hm : MeasurableSet {ω : Bool | strategyDiff (stagHuntBoolPayoff μ a b ω) x = 0} :=
    MeasurableSet.of_discrete
  have hfalse : false ∉ {ω : Bool | strategyDiff (stagHuntBoolPayoff μ a b ω) x = 0} := by
    simp only [Set.mem_ofPred_eq, stagHuntBoolPayoff, Bool.cond_false, stagHunt_strategyDiff,
      mul_zero, sub_zero]
    exact ne_of_gt ha
  by_cases htrue : true ∈ {ω : Bool | strategyDiff (stagHuntBoolPayoff μ a b ω) x = 0}
  · have hmeas : (boolBernoulliMeasure p)
        {ω : Bool | strategyDiff (stagHuntBoolPayoff μ a b ω) x = 0} =
          ↑(unitInterval.toNNReal p) := by
      simpa [boolBernoulliMeasure] using
        bernoulliMeasure_apply_of_mem_of_notMem (x := true) (y := false) p hm htrue hfalse
    rw [hmeas]
    have hlt1 : unitInterval.toNNReal p < 1 := by
      rw [← NNReal.coe_lt_coe]
      simpa using hp1
    simpa using ENNReal.coe_lt_coe.mpr hlt1
  · have hmeas : (boolBernoulliMeasure p)
        {ω : Bool | strategyDiff (stagHuntBoolPayoff μ a b ω) x = 0} = 0 := by
      simpa [boolBernoulliMeasure] using
        bernoulliMeasure_apply_of_notMem_of_notMem (x := true) (y := false) p hm htrue hfalse
    rw [hmeas]
    exact zero_lt_one

/-- Formula (14) for $F(x, x)$ in the main-text example. -/
lemma stagHuntBool_dQdu_self {μ a b : ℝ} (p : Set.Icc (0 : ℝ) 1) (x : ℝ) :
    dQdu (boolBernoulliMeasure p) (stagHuntBoolPayoff μ a b) x x =
      p.1 * ((a - (1 - x) * b) / (μ + a * x + (1 - x) ^ 2 * b)) +
        (1 - p.1) * (a / (μ + a * x)) := by
  rw [dQdu_def, integral_boolBernoulli]
  simp only [stagHuntBoolPayoff, Bool.cond_true, Bool.cond_false, stagHunt_strategyDiff,
    stagHunt_strategyPayoff_self, mul_zero, sub_zero, add_zero]

/-- Strategy $\mathbf{x}^* = (1, 0)$ is always a strong SNE in the main-text example (Eq. 14). -/
theorem stagHunt_one_isStrongSNE {μ a b : ℝ} (hμ : 0 < μ) (ha : 0 < a) (hab : a < b)
    {p : Set.Icc (0 : ℝ) 1} (hp1 : p.1 < 1) :
    IsStrongSNE (boolBernoulliMeasure p) (stagHuntBoolPayoff μ a b) 1 := by
  let _ : IsProbabilityMeasure (boolBernoulliMeasure p) := boolBernoulli_isProb p
  rw [isStrongSNE_iff_dQdu_cond (boolBernoulliMeasure p) (stagHuntBool_measurable μ a b)
    (stagHuntBool_bounded hμ ha hab) ⟨zero_le_one, le_rfl⟩
    (stagHuntBool_prob_lt_one ha hp1 1)]
  refine Or.inr (Or.inl ⟨rfl, ?_⟩)
  rw [stagHuntBool_dQdu_self]
  have h1 : (1 - (1 : ℝ)) * b = 0 := by ring
  have h2 : (1 - (1 : ℝ)) ^ 2 * b = 0 := by ring
  rw [h1, h2, sub_zero, add_zero, mul_one]
  have hsimp : p.1 * (a / (μ + a)) + (1 - p.1) * (a / (μ + a)) = a / (μ + a) := by ring
  rw [hsimp]
  exact div_nonneg (le_of_lt ha) (by linarith)

/-- Boundary strategy $\mathbf{x}^* = (0, 1)$ is a strong SNE iff
$p \ge \frac{a(\mu + b)}{b(\mu + a)} \in (0, 1)$ (Eq. 15). -/
theorem stagHunt_zero_isStrongSNE_iff {μ a b : ℝ} (hμ : 0 < μ) (ha : 0 < a) (hab : a < b)
    {p : Set.Icc (0 : ℝ) 1} (hp1 : p.1 < 1) :
    (a * (μ + b) / (b * (μ + a)) ∈ Set.Ioo (0 : ℝ) 1) ∧
      (IsStrongSNE (boolBernoulliMeasure p) (stagHuntBoolPayoff μ a b) 0 ↔
        a * (μ + b) / (b * (μ + a)) ≤ p.1) := by
  have hb : 0 < b := lt_trans ha hab
  have hden : 0 < b * (μ + a) := by positivity
  have hthresh : a * (μ + b) / (b * (μ + a)) ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos (by positivity) hden, (div_lt_one hden).mpr ?_⟩
    nlinarith
  refine ⟨hthresh, ?_⟩
  let _ : IsProbabilityMeasure (boolBernoulliMeasure p) := boolBernoulli_isProb p
  rw [isStrongSNE_iff_dQdu_cond (boolBernoulliMeasure p) (stagHuntBool_measurable μ a b)
    (stagHuntBool_bounded hμ ha hab) ⟨le_rfl, zero_le_one⟩
    (stagHuntBool_prob_lt_one ha hp1 0)]
  have hor :
      ((0 : ℝ) = 0 ∧ dQdu (boolBernoulliMeasure p) (stagHuntBoolPayoff μ a b) 0 0 ≤ 0) ∨
        ((0 : ℝ) = 1 ∧ 0 ≤ dQdu (boolBernoulliMeasure p) (stagHuntBoolPayoff μ a b) 1 0) ∨
        ((0 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
          dQdu (boolBernoulliMeasure p) (stagHuntBoolPayoff μ a b) 0 0 = 0) ↔
      dQdu (boolBernoulliMeasure p) (stagHuntBoolPayoff μ a b) 0 0 ≤ 0 := by
    constructor
    · rintro (⟨_, h⟩ | ⟨h01, _⟩ | ⟨h0, _⟩)
      · exact h
      · norm_num at h01
      · linarith [h0.1]
    · intro h
      exact Or.inl ⟨rfl, h⟩
  rw [hor, stagHuntBool_dQdu_self]
  have hsimpl :
      p.1 * ((a - (1 - 0) * b) / (μ + a * 0 + (1 - 0) ^ 2 * b)) +
        (1 - p.1) * (a / (μ + a * 0)) =
      (a * (μ + b) - p.1 * (b * (μ + a))) / (μ * (μ + b)) := by
    have hμb : μ + b ≠ 0 := by linarith
    have hμne : μ ≠ 0 := ne_of_gt hμ
    field_simp
    ring
  rw [hsimpl]
  have hpos_den : 0 < μ * (μ + b) := by positivity
  rw [div_nonpos_iff, div_le_iff₀ hden]
  constructor
  · rintro (⟨hnum, _⟩ | ⟨hnum, hden_neg⟩)
    · linarith
    · linarith
  · intro h
    exact Or.inr ⟨sub_nonpos.mpr h, le_of_lt hpos_den⟩

/-- Exact quadratic characterization of interior strong SNE $x^* \in (0, 1)$ (Eq. 16–17). -/
theorem stagHunt_interior_isStrongSNE_iff {μ a b : ℝ} (hμ : 0 < μ) (ha : 0 < a) (hab : a < b)
    {p : Set.Icc (0 : ℝ) 1} (hp1 : p.1 < 1) {xStar : ℝ} (hx : xStar ∈ Set.Ioo (0 : ℝ) 1) :
    IsStrongSNE (boolBernoulliMeasure p) (stagHuntBoolPayoff μ a b) xStar ↔
      a * b * xStar ^ 2 + (a * (a - b) + p.1 * b * μ - (1 - p.1) * a * b) * xStar +
        (p.1 * (a - b) * μ + (1 - p.1) * a * (b + μ)) = 0 := by
  let _ : IsProbabilityMeasure (boolBernoulliMeasure p) := boolBernoulli_isProb p
  have hx_icc : xStar ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
  rw [isStrongSNE_iff_dQdu_cond (boolBernoulliMeasure p) (stagHuntBool_measurable μ a b)
    (stagHuntBool_bounded hμ ha hab) hx_icc (stagHuntBool_prob_lt_one ha hp1 xStar)]
  have hor :
      (xStar = 0 ∧ dQdu (boolBernoulliMeasure p) (stagHuntBoolPayoff μ a b) 0 xStar ≤ 0) ∨
        (xStar = 1 ∧ 0 ≤ dQdu (boolBernoulliMeasure p) (stagHuntBoolPayoff μ a b) 1 xStar) ∨
        (xStar ∈ Set.Ioo (0 : ℝ) 1 ∧
          dQdu (boolBernoulliMeasure p) (stagHuntBoolPayoff μ a b) xStar xStar = 0) ↔
      dQdu (boolBernoulliMeasure p) (stagHuntBoolPayoff μ a b) xStar xStar = 0 := by
    constructor
    · rintro (⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, hd⟩)
      · linarith [hx.1]
      · linarith [hx.2]
      · exact hd
    · intro hd
      exact Or.inr (Or.inr ⟨hx, hd⟩)
  rw [hor, stagHuntBool_dQdu_self]
  have hd1 : 0 < μ + a * xStar + (1 - xStar) ^ 2 * b := by
    have hx0 : 0 ≤ a * xStar := mul_nonneg (le_of_lt ha) (le_of_lt hx.1)
    have hsq : 0 ≤ (1 - xStar) ^ 2 * b := mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  have hd2 : 0 < μ + a * xStar := by
    have hx0 : 0 ≤ a * xStar := mul_nonneg (le_of_lt ha) (le_of_lt hx.1)
    linarith
  have hprod :
      p.1 * ((a - (1 - xStar) * b) / (μ + a * xStar + (1 - xStar) ^ 2 * b)) +
        (1 - p.1) * (a / (μ + a * xStar)) =
      (a * b * xStar ^ 2 + (a * (a - b) + p.1 * b * μ - (1 - p.1) * a * b) * xStar +
        (p.1 * (a - b) * μ + (1 - p.1) * a * (b + μ))) /
        ((μ + a * xStar + (1 - xStar) ^ 2 * b) * (μ + a * xStar)) := by
    have hne1 : μ + a * xStar + (1 - xStar) ^ 2 * b ≠ 0 := ne_of_gt hd1
    have hne2 : μ + a * xStar ≠ 0 := ne_of_gt hd2
    field_simp
    ring
  rw [hprod, div_eq_zero_iff]
  have hden_ne : (μ + a * xStar + (1 - xStar) ^ 2 * b) * (μ + a * xStar) ≠ 0 :=
    ne_of_gt (mul_pos hd1 hd2)
  exact or_iff_left hden_ne

/-- Lower and upper small-$\mu$ limiting quadratic roots $x^*_{1, 2}$ (Eq. 19). -/
noncomputable def stagHuntApproxRoot₁ (a b p : ℝ) : ℝ :=
  (b * (2 - p) - a - Real.sqrt ((b * p + a) ^ 2 - 4 * a * b)) / (2 * b)

/-- Upper small-$\mu$ limiting quadratic root $x^*_2$ (Eq. 19). -/
noncomputable def stagHuntApproxRoot₂ (a b p : ℝ) : ℝ :=
  (b * (2 - p) - a + Real.sqrt ((b * p + a) ^ 2 - 4 * a * b)) / (2 * b)

private lemma two_mul_sqrt_mul_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (2 * Real.sqrt (a * b)) ^ 2 = 4 * a * b := by
  calc (2 * Real.sqrt (a * b)) ^ 2
    _ = 4 * (Real.sqrt (a * b)) ^ 2 := by ring
    _ = 4 * (a * b) := by rw [Real.sq_sqrt (by positivity)]
    _ = 4 * a * b := by ring

/-- Small-$\mu$ quadratic approximation (Eq. 18–20): for $0 < a < b$, the threshold
$p_0 = \frac{2\sqrt{ab} - a}{b}$ lies in $(0, 1)$, and for any $p \in [p_0, 1)$, the limiting
quadratic $b x^2 - ((2 - p)b - a) x + (1 - p)b = 0$ has roots $x^*_{1, 2} \in (0, 1)$
satisfying the scaled quadratic identity equal to $O(\mu)$ of the exact Eq. (17). -/
theorem stagHunt_approx_roots {a b p : ℝ} (ha : 0 < a) (hab : a < b)
    (hp_le : (2 * Real.sqrt (a * b) - a) / b ≤ p) (hp1 : p < 1) :
    (2 * Real.sqrt (a * b) - a) / b ∈ Set.Ioo (0 : ℝ) 1 ∧
      0 ≤ (b * p + a) ^ 2 - 4 * a * b ∧
      stagHuntApproxRoot₁ a b p ∈ Set.Ioo (0 : ℝ) 1 ∧
      stagHuntApproxRoot₂ a b p ∈ Set.Ioo (0 : ℝ) 1 ∧
      b * (stagHuntApproxRoot₁ a b p) ^ 2 - ((2 - p) * b - a) * stagHuntApproxRoot₁ a b p +
        (1 - p) * b = 0 ∧
      b * (stagHuntApproxRoot₂ a b p) ^ 2 - ((2 - p) * b - a) * stagHuntApproxRoot₂ a b p +
        (1 - p) * b = 0 := by
  have hb : 0 < b := lt_trans ha hab
  have hsq_ab : a < Real.sqrt (a * b) := by
    have hlt : Real.sqrt (a ^ 2) < Real.sqrt (a * b) :=
      Real.sqrt_lt_sqrt (sq_nonneg a) (by nlinarith)
    rwa [Real.sqrt_sq (le_of_lt ha)] at hlt
  have hsq_b : Real.sqrt (a * b) < b := by
    have hlt : Real.sqrt (a * b) < Real.sqrt (b ^ 2) :=
      Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    rwa [Real.sqrt_sq (le_of_lt hb)] at hlt
  have hp0_mem : (2 * Real.sqrt (a * b) - a) / b ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos (by linarith) hb, (div_lt_one hb).mpr ?_⟩
    have hdiff : 0 < (Real.sqrt b - Real.sqrt a) ^ 2 := by
      have hlt : Real.sqrt a < Real.sqrt b := Real.sqrt_lt_sqrt (le_of_lt ha) hab
      exact sq_pos_of_pos (sub_pos.mpr hlt)
    have hmul : Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b := Real.sqrt_mul (le_of_lt ha) b
    have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt (le_of_lt ha)
    have hsqb : Real.sqrt b ^ 2 = b := Real.sq_sqrt (le_of_lt hb)
    nlinarith
  have hp_pos : 0 < p := lt_of_lt_of_le hp0_mem.1 hp_le
  have hge_sqrt : 2 * Real.sqrt (a * b) ≤ b * p + a := by
    rw [div_le_iff₀ hb] at hp_le
    linarith
  have hdisc : 0 ≤ (b * p + a) ^ 2 - 4 * a * b := by
    have hsq : (2 * Real.sqrt (a * b)) ^ 2 ≤ (b * p + a) ^ 2 := by
      nlinarith [Real.sqrt_nonneg (a * b)]
    linarith [two_mul_sqrt_mul_sq ha hb]
  have hbound : Real.sqrt ((b * p + a) ^ 2 - 4 * a * b) < b * (2 - p) - a := by
    have hsub_pos : 0 < b * (2 - p) - a := by nlinarith
    rw [Real.sqrt_lt' hsub_pos]
    have hdiff : (b * (2 - p) - a) ^ 2 - ((b * p + a) ^ 2 - 4 * a * b) =
        4 * b ^ 2 * (1 - p) := by ring
    have hpos : 0 < 4 * b ^ 2 * (1 - p) := by positivity
    linarith
  have hbound2 : Real.sqrt ((b * p + a) ^ 2 - 4 * a * b) < 2 * b - (b * (2 - p) - a) := by
    have hsub_pos : 0 < 2 * b - (b * (2 - p) - a) := by
      have hp_pos' : 0 < b * p := mul_pos hb hp_pos
      linarith
    rw [Real.sqrt_lt' hsub_pos]
    have hdiff : (2 * b - (b * (2 - p) - a)) ^ 2 - ((b * p + a) ^ 2 - 4 * a * b) =
        4 * a * b := by ring
    have hpos : 0 < 4 * a * b := by positivity
    linarith
  have hx1_mem : stagHuntApproxRoot₁ a b p ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos (by linarith) (by positivity), (div_lt_one (by positivity)).mpr ?_⟩
    linarith [Real.sqrt_nonneg ((b * p + a) ^ 2 - 4 * a * b)]
  have hx2_mem : stagHuntApproxRoot₂ a b p ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos (by linarith [Real.sqrt_nonneg ((b * p + a) ^ 2 - 4 * a * b)])
      (by positivity), (div_lt_one (by positivity)).mpr ?_⟩
    linarith
  have hsq_r : Real.sqrt ((b * p + a) ^ 2 - 4 * a * b) ^ 2 = (b * p + a) ^ 2 - 4 * a * b :=
    Real.sq_sqrt hdisc
  have hroot1 :
      b * (stagHuntApproxRoot₁ a b p) ^ 2 - ((2 - p) * b - a) * stagHuntApproxRoot₁ a b p +
        (1 - p) * b = 0 := by
    have hb_ne : b ≠ 0 := ne_of_gt hb
    unfold stagHuntApproxRoot₁
    have hdiv :
        b * ((b * (2 - p) - a - Real.sqrt ((b * p + a) ^ 2 - 4 * a * b)) / (2 * b)) ^ 2 -
          ((2 - p) * b - a) *
            ((b * (2 - p) - a - Real.sqrt ((b * p + a) ^ 2 - 4 * a * b)) / (2 * b)) +
          (1 - p) * b =
        (Real.sqrt ((b * p + a) ^ 2 - 4 * a * b) ^ 2 - ((b * p + a) ^ 2 - 4 * a * b)) /
          (4 * b) := by
      field_simp
      ring
    rw [hdiv, hsq_r, sub_self, zero_div]
  have hroot2 :
      b * (stagHuntApproxRoot₂ a b p) ^ 2 - ((2 - p) * b - a) * stagHuntApproxRoot₂ a b p +
        (1 - p) * b = 0 := by
    have hb_ne : b ≠ 0 := ne_of_gt hb
    unfold stagHuntApproxRoot₂
    have hdiv :
        b * ((b * (2 - p) - a + Real.sqrt ((b * p + a) ^ 2 - 4 * a * b)) / (2 * b)) ^ 2 -
          ((2 - p) * b - a) *
            ((b * (2 - p) - a + Real.sqrt ((b * p + a) ^ 2 - 4 * a * b)) / (2 * b)) +
          (1 - p) * b =
        (Real.sqrt ((b * p + a) ^ 2 - 4 * a * b) ^ 2 - ((b * p + a) ^ 2 - 4 * a * b)) /
          (4 * b) := by
      field_simp
      ring
    rw [hdiv, hsq_r, sub_self, zero_div]
  exact ⟨hp0_mem, hdisc, hx1_mem, hx2_mem, hroot1, hroot2⟩

/-- Small-$\mu$ existence theorem for the main-text example (Eq. 17–20): for any $0 < a < b$ and
any $p \in (p_0, 1)$ with $p_0 = \frac{2\sqrt{ab} - a}{b}$, for all sufficiently small $\mu > 0$
the exact quadratic Eq. (17) has two distinct roots $x^*_1(\mu) < x^*_2(\mu)$ in $(0, 1)$,
yielding two completely mixed strong SNE in addition to the pure strong SNE $(1, 0)$. -/
theorem stagHunt_small_mu_two_mixed {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {p : Set.Icc (0 : ℝ) 1} (hp_gt : (2 * Real.sqrt (a * b) - a) / b < p.1) (hp1 : p.1 < 1) :
    ∃ μ₀ > 0, ∀ μ, 0 < μ → μ < μ₀ →
      ∃ x₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ x₂ ∈ Set.Ioo (0 : ℝ) 1,
        x₁ < x₂ ∧
        IsStrongSNE (boolBernoulliMeasure p) (stagHuntBoolPayoff μ a b) x₁ ∧
        IsStrongSNE (boolBernoulliMeasure p) (stagHuntBoolPayoff μ a b) x₂ ∧
        IsStrongSNE (boolBernoulliMeasure p) (stagHuntBoolPayoff μ a b) 1 := by
  have hb : 0 < b := lt_trans ha hab
  obtain ⟨hp0_mem, _, hx1_approx, hx2_approx, _, _⟩ :=
    stagHunt_approx_roots ha hab (le_of_lt hp_gt) hp1
  have hp_pos : 0 < p.1 := lt_trans hp0_mem.1 hp_gt
  have hgt_sqrt : 2 * Real.sqrt (a * b) < b * p.1 + a := by
    rw [div_lt_iff₀ hb] at hp_gt
    linarith
  have hdisc0_pos : 0 < (b * p.1 + a) ^ 2 - 4 * a * b := by
    have hsq : (2 * Real.sqrt (a * b)) ^ 2 < (b * p.1 + a) ^ 2 := by
      nlinarith [Real.sqrt_nonneg (a * b)]
    linarith [two_mul_sqrt_mul_sq ha hb]
  set B₀ : ℝ := -(b * (2 - p.1) - a)
  set C₀ : ℝ := (1 - p.1) * b
  have hB0_neg : B₀ < 0 := by
    dsimp [B₀]
    nlinarith
  have hC0_pos : 0 < C₀ := by
    dsimp [C₀]
    positivity
  have hdiscB0 : B₀ ^ 2 - 4 * b * C₀ = (b * p.1 + a) ^ 2 - 4 * a * b := by
    dsimp [B₀, C₀]
    ring
  have h2b_add_B0 : 0 < 2 * b + B₀ := by
    dsimp [B₀]
    have hbp : 0 < b * p.1 := mul_pos hb hp_pos
    linarith
  let K : ℝ := 2 * a * (p.1 * b) * (|B₀| + b * p.1) + (b * p.1) ^ 2 +
    4 * (a * b) * |p.1 * (a - b) + (1 - p.1) * a| + 1
  have hK_pos : 0 < K := by
    dsimp [K]
    have h1 : 0 ≤ 2 * a * (p.1 * b) * (|B₀| + b * p.1) := by positivity
    have h2 : 0 ≤ (b * p.1) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ 4 * (a * b) * |p.1 * (a - b) + (1 - p.1) * a| := by positivity
    linarith
  have hB0C0 : 0 < B₀ ^ 2 - 4 * b * C₀ := hdiscB0.symm ▸ hdisc0_pos
  have hnegB0 : 0 < -B₀ := neg_pos.mpr hB0_neg
  let μ₁ := a ^ 2 * (B₀ ^ 2 - 4 * b * C₀) / (2 * K)
  let μ₂ := a * (-B₀) / (2 * (p.1 * b + 1))
  let μ₃ := a * C₀ / (2 * (|p.1 * (a - b) + (1 - p.1) * a| + 1))
  let μ₄ := a * (2 * b + B₀) / (2 * (p.1 * b + 1))
  refine ⟨min (min μ₁ μ₂) (min μ₃ (min μ₄ (1 / 2))), ?_, fun μ hμ0 hμ_lt ↦ ?_⟩
  · have hμ₁ : 0 < μ₁ := div_pos (mul_pos (sq_pos_of_pos ha) hB0C0) (by positivity)
    have hμ₂ : 0 < μ₂ := div_pos (mul_pos ha hnegB0) (by positivity)
    have hμ₃ : 0 < μ₃ := by dsimp [μ₃]; positivity
    have hμ₄ : 0 < μ₄ := by dsimp [μ₄]; positivity
    exact lt_min (lt_min hμ₁ hμ₂) (lt_min hμ₃ (lt_min hμ₄ (by norm_num)))
  · have hμ_lt₁ : μ < μ₁ := lt_of_lt_of_le hμ_lt ((min_le_left _ _).trans (min_le_left _ _))
    have hμ_lt₂ : μ < μ₂ := lt_of_lt_of_le hμ_lt ((min_le_left _ _).trans (min_le_right _ _))
    have hμ_lt₃ : μ < μ₃ := lt_of_lt_of_le hμ_lt ((min_le_right _ _).trans (min_le_left _ _))
    have hμ_lt₄ : μ < μ₄ :=
      lt_of_lt_of_le hμ_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hμ_le_half : μ ≤ 1 / 2 :=
      le_of_lt (lt_of_lt_of_le hμ_lt
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    set B : ℝ := a * B₀ + (p.1 * b) * μ
    set C : ℝ := a * C₀ + (p.1 * (a - b) + (1 - p.1) * a) * μ
    have hB_neg : B < 0 := by
      have hlt2 : μ * (p.1 * b + 1) < a * (-B₀) / 2 := by
        dsimp [μ₂] at hμ_lt₂
        have := (lt_div_iff₀ (by positivity)).mp hμ_lt₂
        linarith
      have hfac : p.1 * b ≤ p.1 * b + 1 := by linarith
      have hbd : p.1 * b * μ < a * (-B₀) / 2 := by
        linarith [mul_le_mul_of_nonneg_left hfac (le_of_lt hμ0)]
      have hneg : a * (-B₀) = -(a * B₀) := by ring
      have hbd' : p.1 * b * μ < -(a * B₀) / 2 := by
        rw [← hneg]
        exact hbd
      have haB0_neg : a * B₀ < 0 := mul_neg_of_pos_of_neg ha hB0_neg
      dsimp [B]
      linarith
    have hC_pos : 0 < C := by
      have hbd : |(p.1 * (a - b) + (1 - p.1) * a) * μ| ≤ a * C₀ / 2 := by
        rw [abs_mul, abs_of_pos hμ0]
        have hlt3 : μ * (|p.1 * (a - b) + (1 - p.1) * a| + 1) < a * C₀ / 2 := by
          dsimp [μ₃] at hμ_lt₃
          have := (lt_div_iff₀ (by positivity)).mp hμ_lt₃
          linarith
        have hfac : |p.1 * (a - b) + (1 - p.1) * a| ≤ |p.1 * (a - b) + (1 - p.1) * a| + 1 := by
          linarith
        linarith [mul_le_mul_of_nonneg_left hfac (le_of_lt hμ0)]
      have hposC : 0 < a * C₀ := mul_pos ha hC0_pos
      dsimp [C]
      linarith [(abs_le.mp hbd).1]
    have h2ab_add_B : 0 < 2 * (a * b) + B := by
      have hpos2 : 0 < a * (2 * b + B₀) := mul_pos ha h2b_add_B0
      have hposB : 0 ≤ (p.1 * b) * μ := by positivity
      have heq : 2 * (a * b) + B = a * (2 * b + B₀) + (p.1 * b) * μ := by
        dsimp [B]
        ring
      linarith
    have hdisc_pos : 0 < B ^ 2 - 4 * (a * b) * C := by
      have hdiff :
          |(B ^ 2 - 4 * (a * b) * C) - a ^ 2 * (B₀ ^ 2 - 4 * b * C₀)| ≤ K * μ := by
        have h_alg :
            (B ^ 2 - 4 * (a * b) * C) - a ^ 2 * (B₀ ^ 2 - 4 * b * C₀) =
              (2 * a * B₀ * (p.1 * b) + (p.1 * b) ^ 2 * μ -
                4 * (a * b) * (p.1 * (a - b) + (1 - p.1) * a)) * μ := by
          dsimp [B, C]
          ring
        rw [h_alg, abs_mul, abs_of_pos hμ0]
        refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hμ0)
        have htri1 :
            |2 * a * B₀ * (p.1 * b) + (p.1 * b) ^ 2 * μ -
              4 * (a * b) * (p.1 * (a - b) + (1 - p.1) * a)| ≤
            |2 * a * B₀ * (p.1 * b)| + |(p.1 * b) ^ 2 * μ| +
              |4 * (a * b) * (p.1 * (a - b) + (1 - p.1) * a)| := by
          calc |2 * a * B₀ * (p.1 * b) + (p.1 * b) ^ 2 * μ -
                4 * (a * b) * (p.1 * (a - b) + (1 - p.1) * a)|
            _ ≤ |2 * a * B₀ * (p.1 * b) + (p.1 * b) ^ 2 * μ| +
                |4 * (a * b) * (p.1 * (a - b) + (1 - p.1) * a)| := abs_sub _ _
            _ ≤ |2 * a * B₀ * (p.1 * b)| + |(p.1 * b) ^ 2 * μ| +
                |4 * (a * b) * (p.1 * (a - b) + (1 - p.1) * a)| := by
                  linarith [abs_add_le (2 * a * B₀ * (p.1 * b)) ((p.1 * b) ^ 2 * μ)]
        have hterm1 : |2 * a * B₀ * (p.1 * b)| = 2 * a * (p.1 * b) * |B₀| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos ha,
            abs_of_nonneg (mul_nonneg p.2.1 (le_of_lt hb))]
          ring
        have hterm2 : |(p.1 * b) ^ 2 * μ| ≤ (b * p.1) ^ 2 := by
          rw [abs_mul, abs_of_pos hμ0, abs_pow,
            abs_of_nonneg (mul_nonneg p.2.1 (le_of_lt hb))]
          have heq : (p.1 * b) ^ 2 = (b * p.1) ^ 2 := by ring
          rw [heq]
          exact mul_le_of_le_one_right (sq_nonneg _) (by linarith)
        have hterm3 : |4 * (a * b) * (p.1 * (a - b) + (1 - p.1) * a)| =
            4 * (a * b) * |p.1 * (a - b) + (1 - p.1) * a| := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * (a * b))]
        have hB_pos : 0 ≤ 2 * a * (p.1 * b) * (b * p.1) := by positivity
        dsimp [K]
        linarith [htri1, hterm1, hterm2, hterm3]
      have hKμ : K * μ < a ^ 2 * (B₀ ^ 2 - 4 * b * C₀) / 2 := by
        dsimp [μ₁] at hμ_lt₁
        have := (lt_div_iff₀ (by positivity)).mp hμ_lt₁
        linarith
      have hposD : 0 < a ^ 2 * (B₀ ^ 2 - 4 * b * C₀) := mul_pos (sq_pos_of_pos ha) hB0C0
      linarith [(abs_le.mp hdiff).1]
    set x₁ : ℝ := (-B - Real.sqrt (B ^ 2 - 4 * (a * b) * C)) / (2 * (a * b))
    set x₂ : ℝ := (-B + Real.sqrt (B ^ 2 - 4 * (a * b) * C)) / (2 * (a * b))
    have hsqrt_pos : 0 < Real.sqrt (B ^ 2 - 4 * (a * b) * C) := Real.sqrt_pos.mpr hdisc_pos
    have hsqrt_lt_negB : Real.sqrt (B ^ 2 - 4 * (a * b) * C) < -B := by
      rw [Real.sqrt_lt' (by linarith)]
      have hbc : 0 < 4 * (a * b) * C := by positivity
      linarith
    have hsqrt_lt_2abB : Real.sqrt (B ^ 2 - 4 * (a * b) * C) < 2 * (a * b) + B := by
      rw [Real.sqrt_lt' h2ab_add_B]
      have hsum_pos : 0 < a * b + B + C := by
        have h_exact : a * b + B + C = a * (a + μ) := by
          dsimp [B, C, B₀, C₀]
          ring
        rw [h_exact]
        positivity
      have hdiff :
          (2 * (a * b) + B) ^ 2 - (B ^ 2 - 4 * (a * b) * C) = 4 * (a * b) * (a * b + B + C) := by
        ring
      have hpos4 : 0 < 4 * (a * b) * (a * b + B + C) := by positivity
      linarith
    have hx1_mem : x₁ ∈ Set.Ioo (0 : ℝ) 1 := by
      dsimp [x₁]
      refine ⟨div_pos (by linarith) (by positivity), (div_lt_one (by positivity)).mpr ?_⟩
      linarith
    have hx2_mem : x₂ ∈ Set.Ioo (0 : ℝ) 1 := by
      dsimp [x₂]
      refine ⟨div_pos (by linarith) (by positivity), (div_lt_one (by positivity)).mpr ?_⟩
      linarith
    have hx_lt : x₁ < x₂ := by
      dsimp [x₁, x₂]
      exact div_lt_div_of_pos_right (by linarith) (by positivity)
    have hsq_r : Real.sqrt (B ^ 2 - 4 * (a * b) * C) ^ 2 = B ^ 2 - 4 * (a * b) * C :=
      Real.sq_sqrt (le_of_lt hdisc_pos)
    have hr1 : a * b * x₁ ^ 2 + (a * (a - b) + p.1 * b * μ - (1 - p.1) * a * b) * x₁ +
        (p.1 * (a - b) * μ + (1 - p.1) * a * (b + μ)) = 0 := by
      have ha_ne : a ≠ 0 := ne_of_gt ha
      have hb_ne : b ≠ 0 := ne_of_gt hb
      have hBC : a * b * x₁ ^ 2 + B * x₁ + C = 0 := by
        dsimp [x₁]
        have hdiv :
            a * b * ((-B - Real.sqrt (B ^ 2 - 4 * (a * b) * C)) / (2 * (a * b))) ^ 2 +
              B * ((-B - Real.sqrt (B ^ 2 - 4 * (a * b) * C)) / (2 * (a * b))) + C =
            (Real.sqrt (B ^ 2 - 4 * (a * b) * C) ^ 2 - (B ^ 2 - 4 * (a * b) * C)) /
              (4 * (a * b)) := by
          field_simp
          ring
        rw [hdiv, hsq_r, sub_self, zero_div]
      have hscale :
          a * b * x₁ ^ 2 + (a * (a - b) + p.1 * b * μ - (1 - p.1) * a * b) * x₁ +
            (p.1 * (a - b) * μ + (1 - p.1) * a * (b + μ)) =
          a * b * x₁ ^ 2 + B * x₁ + C := by
        dsimp [B, C, B₀, C₀]
        ring
      rw [hscale, hBC]
    have hr2 : a * b * x₂ ^ 2 + (a * (a - b) + p.1 * b * μ - (1 - p.1) * a * b) * x₂ +
        (p.1 * (a - b) * μ + (1 - p.1) * a * (b + μ)) = 0 := by
      have ha_ne : a ≠ 0 := ne_of_gt ha
      have hb_ne : b ≠ 0 := ne_of_gt hb
      have hBC : a * b * x₂ ^ 2 + B * x₂ + C = 0 := by
        dsimp [x₂]
        have hdiv :
            a * b * ((-B + Real.sqrt (B ^ 2 - 4 * (a * b) * C)) / (2 * (a * b))) ^ 2 +
              B * ((-B + Real.sqrt (B ^ 2 - 4 * (a * b) * C)) / (2 * (a * b))) + C =
            (Real.sqrt (B ^ 2 - 4 * (a * b) * C) ^ 2 - (B ^ 2 - 4 * (a * b) * C)) /
              (4 * (a * b)) := by
          field_simp
          ring
        rw [hdiv, hsq_r, sub_self, zero_div]
      have hscale :
          a * b * x₂ ^ 2 + (a * (a - b) + p.1 * b * μ - (1 - p.1) * a * b) * x₂ +
            (p.1 * (a - b) * μ + (1 - p.1) * a * (b + μ)) =
          a * b * x₂ ^ 2 + B * x₂ + C := by
        dsimp [B, C, B₀, C₀]
        ring
      rw [hscale, hBC]
    exact ⟨x₁, hx1_mem, x₂, hx2_mem, hx_lt,
      (stagHunt_interior_isStrongSNE_iff hμ0 ha hab hp1 hx1_mem).mpr hr1,
      (stagHunt_interior_isStrongSNE_iff hμ0 ha hab hp1 hx2_mem).mpr hr2,
      stagHunt_one_isStrongSNE hμ0 ha hab hp1⟩

/-- Small-$p$ nonexistence theorem for the main-text example (lines 318–319): for $0 < a < b$
and $0 \le p < \frac{2\sqrt{ab} - a}{b}$, for all sufficiently small $\mu > 0$ the exact
quadratic Eq. (17) has negative discriminant, so no interior strategy $x^* \in (0, 1)$ is a
strong SNE. -/
theorem stagHunt_small_mu_no_mixed {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {p : Set.Icc (0 : ℝ) 1} (hp_lt : p.1 < (2 * Real.sqrt (a * b) - a) / b) :
    ∃ μ₀ > 0, ∀ μ, 0 < μ → μ < μ₀ →
      ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        ¬ IsStrongSNE (boolBernoulliMeasure p) (stagHuntBoolPayoff μ a b) x := by
  have hb : 0 < b := lt_trans ha hab
  have hp0_lt1 : (2 * Real.sqrt (a * b) - a) / b < 1 := by
    rw [div_lt_one hb]
    have hdiff : 0 < (Real.sqrt b - Real.sqrt a) ^ 2 := by
      exact sq_pos_of_pos (sub_pos.mpr (Real.sqrt_lt_sqrt (le_of_lt ha) hab))
    have hmul : Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b := Real.sqrt_mul (le_of_lt ha) b
    have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt (le_of_lt ha)
    have hsqb : Real.sqrt b ^ 2 = b := Real.sq_sqrt (le_of_lt hb)
    nlinarith
  have hp1 : p.1 < 1 := lt_trans hp_lt hp0_lt1
  have hlt_sqrt : b * p.1 + a < 2 * Real.sqrt (a * b) := by
    rw [lt_div_iff₀ hb] at hp_lt
    linarith
  have hbp_pos : 0 < b * p.1 + a := by nlinarith [p.2.1]
  have hdisc0_neg : (b * p.1 + a) ^ 2 - 4 * a * b < 0 := by
    have hsq : (b * p.1 + a) ^ 2 < (2 * Real.sqrt (a * b)) ^ 2 := by nlinarith
    linarith [two_mul_sqrt_mul_sq ha hb]
  set B₀ : ℝ := -(b * (2 - p.1) - a)
  set C₀ : ℝ := (1 - p.1) * b
  have hdiscB0 : B₀ ^ 2 - 4 * b * C₀ = (b * p.1 + a) ^ 2 - 4 * a * b := by
    dsimp [B₀, C₀]; ring
  have hnegD : 0 < -(a ^ 2 * (B₀ ^ 2 - 4 * b * C₀)) := by
    have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
    rw [hdiscB0]
    nlinarith
  let K : ℝ := 2 * a * (p.1 * b) * (|B₀| + b * p.1) + (b * p.1) ^ 2 +
    4 * (a * b) * |p.1 * (a - b) + (1 - p.1) * a| + 1
  have hK_pos : 0 < K := by
    dsimp [K]
    have h1 : 0 ≤ 2 * a * (p.1 * b) * (|B₀| + b * p.1) := by
      have hp0 := p.2.1; positivity
    have h2 : 0 ≤ (b * p.1) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ 4 * (a * b) * |p.1 * (a - b) + (1 - p.1) * a| := by positivity
    linarith
  let μ₁ := -(a ^ 2 * (B₀ ^ 2 - 4 * b * C₀)) / (2 * K)
  refine ⟨min μ₁ (1 / 2), lt_min (div_pos hnegD (by positivity)) (by norm_num),
    fun μ hμ0 hμ_lt x hx hstrong ↦ ?_⟩
  have hμ_lt₁ : μ < μ₁ := lt_of_lt_of_le hμ_lt (min_le_left _ _)
  have hμ_le_half : μ ≤ 1 / 2 := le_of_lt (lt_of_lt_of_le hμ_lt (min_le_right _ _))
  set B : ℝ := a * B₀ + (p.1 * b) * μ
  set C : ℝ := a * C₀ + (p.1 * (a - b) + (1 - p.1) * a) * μ
  have hdiff : |(B ^ 2 - 4 * (a * b) * C) - a ^ 2 * (B₀ ^ 2 - 4 * b * C₀)| ≤ K * μ := by
    have h_alg :
        (B ^ 2 - 4 * (a * b) * C) - a ^ 2 * (B₀ ^ 2 - 4 * b * C₀) =
          (2 * a * B₀ * (p.1 * b) + (p.1 * b) ^ 2 * μ -
            4 * (a * b) * (p.1 * (a - b) + (1 - p.1) * a)) * μ := by
      dsimp [B, C]; ring
    rw [h_alg, abs_mul, abs_of_pos hμ0]
    refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hμ0)
    have htri1 :
        |2 * a * B₀ * (p.1 * b) + (p.1 * b) ^ 2 * μ -
          4 * (a * b) * (p.1 * (a - b) + (1 - p.1) * a)| ≤
        |2 * a * B₀ * (p.1 * b)| + |(p.1 * b) ^ 2 * μ| +
          |4 * (a * b) * (p.1 * (a - b) + (1 - p.1) * a)| := by
      calc |2 * a * B₀ * (p.1 * b) + (p.1 * b) ^ 2 * μ -
            4 * (a * b) * (p.1 * (a - b) + (1 - p.1) * a)|
        _ ≤ |2 * a * B₀ * (p.1 * b) + (p.1 * b) ^ 2 * μ| +
            |4 * (a * b) * (p.1 * (a - b) + (1 - p.1) * a)| := abs_sub _ _
        _ ≤ |2 * a * B₀ * (p.1 * b)| + |(p.1 * b) ^ 2 * μ| +
            |4 * (a * b) * (p.1 * (a - b) + (1 - p.1) * a)| := by
              linarith [abs_add_le (2 * a * B₀ * (p.1 * b)) ((p.1 * b) ^ 2 * μ)]
    have hterm1 : |2 * a * B₀ * (p.1 * b)| = 2 * a * (p.1 * b) * |B₀| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos ha,
        abs_of_nonneg (mul_nonneg p.2.1 (le_of_lt hb))]
      ring
    have hterm2 : |(p.1 * b) ^ 2 * μ| ≤ (b * p.1) ^ 2 := by
      rw [abs_mul, abs_of_pos hμ0, abs_pow, abs_of_nonneg (mul_nonneg p.2.1 (le_of_lt hb))]
      have heq : (p.1 * b) ^ 2 = (b * p.1) ^ 2 := by ring
      rw [heq]
      exact mul_le_of_le_one_right (sq_nonneg _) (by linarith)
    have hterm3 : |4 * (a * b) * (p.1 * (a - b) + (1 - p.1) * a)| =
        4 * (a * b) * |p.1 * (a - b) + (1 - p.1) * a| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * (a * b))]
    have hB_pos : 0 ≤ 2 * a * (p.1 * b) * (b * p.1) := by
      have hp0 := p.2.1; positivity
    dsimp [K]
    linarith [htri1, hterm1, hterm2, hterm3]
  have hKμ : K * μ < -(a ^ 2 * (B₀ ^ 2 - 4 * b * C₀)) / 2 := by
    dsimp [μ₁] at hμ_lt₁
    have := (lt_div_iff₀ (by positivity)).mp hμ_lt₁
    linarith
  have hdisc_neg : B ^ 2 - 4 * (a * b) * C < 0 := by
    linarith [(abs_le.mp hdiff).2]
  have hquad := (stagHunt_interior_isStrongSNE_iff hμ0 ha hab hp1 hx).mp hstrong
  have hBC : a * b * x ^ 2 + B * x + C = 0 := by
    have hscale :
        a * b * x ^ 2 + (a * (a - b) + p.1 * b * μ - (1 - p.1) * a * b) * x +
          (p.1 * (a - b) * μ + (1 - p.1) * a * (b + μ)) =
        a * b * x ^ 2 + B * x + C := by
      dsimp [B, C, B₀, C₀]; ring
    linarith
  have hsq : (2 * (a * b) * x + B) ^ 2 + (4 * (a * b) * C - B ^ 2) =
      4 * (a * b) * (a * b * x ^ 2 + B * x + C) := by ring
  nlinarith [sq_nonneg (2 * (a * b) * x + B)]

/-- Explicit witness for Conclusion item (iv): a non-degenerate random $2 \times 2$ payoff game
admitting two distinct completely mixed strong SNE (plus the pure strong SNE $x^* = 1$), using
$\mu = 1/100$, $a = 1$, $b = 4$, $p = 9/10$ from the main-text stag-hunt example. -/
theorem twoMixedStrongSNE_witness :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (A : Bool → PayoffMatrix2)
      (lo hi : ℝ), MeasurablePayoff A ∧ IsUniformlyBoundedPos A lo hi ∧
      ∃ x₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ x₂ ∈ Set.Ioo (0 : ℝ) 1,
        x₁ < x₂ ∧ IsStrongSNE P A x₁ ∧ IsStrongSNE P A x₂ ∧ IsStrongSNE P A 1 := by
  let p : Set.Icc (0 : ℝ) 1 := ⟨9 / 10, by norm_num⟩
  let P := boolBernoulliMeasure p
  let A := stagHuntBoolPayoff (1 / 100) 1 4
  let _ : IsProbabilityMeasure P := boolBernoulli_isProb p
  have hbm := stagHuntBool_measurable (1 / 100) 1 4
  have hbb := stagHuntBool_bounded (μ := (1 / 100 : ℝ)) (a := 1) (b := 4)
    (by norm_num) (by norm_num) (by norm_num)
  have hp1 : p.1 < 1 := by norm_num [p]
  have hmu : (0 : ℝ) < 1 / 100 := by norm_num
  have ha : (0 : ℝ) < 1 := by norm_num
  have hab : (1 : ℝ) < 4 := by norm_num
  have hs1 := stagHunt_one_isStrongSNE hmu ha hab hp1
  set B : ℝ := 1 * (1 - 4) + (9 / 10 : ℝ) * 4 * (1 / 100) - (1 - (9 / 10 : ℝ)) * 1 * 4
  set C : ℝ := (9 / 10 : ℝ) * (1 - 4) * (1 / 100) + (1 - (9 / 10 : ℝ)) * 1 * (4 + 1 / 100)
  have hB : B = -3364 / 1000 := by norm_num [B]
  have hC : C = 374 / 1000 := by norm_num [C]
  have hdisc_pos : 0 < B ^ 2 - 4 * 4 * C := by rw [hB, hC]; norm_num
  set R : ℝ := Real.sqrt (B ^ 2 - 4 * 4 * C)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hdisc_pos
  have hR_lt : R < 3364 / 1000 := by
    dsimp [R]
    rw [Real.sqrt_lt' (by norm_num), hB, hC]
    norm_num
  let x₁ : ℝ := (-B - R) / 8
  let x₂ : ℝ := (-B + R) / 8
  have hx1_mem : x₁ ∈ Set.Ioo (0 : ℝ) 1 := by
    dsimp [x₁]
    rw [hB]
    refine ⟨div_pos (by linarith) (by norm_num), (div_lt_one (by norm_num)).mpr (by linarith)⟩
  have hx2_mem : x₂ ∈ Set.Ioo (0 : ℝ) 1 := by
    dsimp [x₂]
    rw [hB]
    refine ⟨div_pos (by linarith) (by norm_num), (div_lt_one (by norm_num)).mpr (by linarith)⟩
  have hx_lt : x₁ < x₂ := by
    dsimp [x₁, x₂]
    linarith
  have hsq : R ^ 2 = B ^ 2 - 4 * 4 * C := Real.sq_sqrt (le_of_lt hdisc_pos)
  have hr1 : 1 * 4 * x₁ ^ 2 +
      (1 * (1 - 4) + p.1 * 4 * (1 / 100) - (1 - p.1) * 1 * 4) * x₁ +
      (p.1 * (1 - 4) * (1 / 100) + (1 - p.1) * 1 * (4 + 1 / 100)) = 0 := by
    have hBC : 1 * 4 * x₁ ^ 2 + B * x₁ + C = 0 := by
      have hx1' : x₁ = (-B - R) / 8 := rfl
      rw [hx1']
      have hdiv :
          1 * 4 * ((-B - R) / 8) ^ 2 + B * ((-B - R) / 8) + C =
            (R ^ 2 - (B ^ 2 - 4 * 4 * C)) / 16 := by ring
      rw [hdiv, hsq, sub_self, zero_div]
    simpa [B, C, p] using hBC
  have hr2 : 1 * 4 * x₂ ^ 2 +
      (1 * (1 - 4) + p.1 * 4 * (1 / 100) - (1 - p.1) * 1 * 4) * x₂ +
      (p.1 * (1 - 4) * (1 / 100) + (1 - p.1) * 1 * (4 + 1 / 100)) = 0 := by
    have hBC : 1 * 4 * x₂ ^ 2 + B * x₂ + C = 0 := by
      have hx2' : x₂ = (-B + R) / 8 := rfl
      rw [hx2']
      have hdiv :
          1 * 4 * ((-B + R) / 8) ^ 2 + B * ((-B + R) / 8) + C =
            (R ^ 2 - (B ^ 2 - 4 * 4 * C)) / 16 := by ring
      rw [hdiv, hsq, sub_self, zero_div]
    simpa [B, C, p] using hBC
  have hss1 := (stagHunt_interior_isStrongSNE_iff hmu ha hab hp1 hx1_mem).mpr hr1
  have hss2 := (stagHunt_interior_isStrongSNE_iff hmu ha hab hp1 hx2_mem).mpr hr2
  exact ⟨P, boolBernoulli_isProb p, A, 1 / 100, 1 / 100 + 4, hbm, hbb,
    x₁, hx1_mem, x₂, hx2_mem, hx_lt, hss1, hss2, hs1⟩

end MainExample


end Papers.arxiv_2310_16501

end
