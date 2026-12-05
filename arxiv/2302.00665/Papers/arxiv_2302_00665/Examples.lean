module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yalin Rao, Vivekananda Roy, "Necessary and
   sufficient conditions for posterior propriety for generalized linear mixed models",
   arXiv:2302.00665 (v1), https://arxiv.org/abs/2302.00665v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_00665.Defs
public import Papers.arxiv_2302_00665.JeffreysPrior
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

import Papers.arxiv_2302_00665.Sufficiency
import Papers.arxiv_2302_00665.PowerPrior
import Papers.arxiv_2302_00665.Necessity

/-!
# Worked GLMM Examples and Non-Vacuity Benchmarks (Section 5)

This module formalizes Section 5 of Yalin Rao and Vivekananda Roy,
*"Necessary and sufficient conditions for posterior propriety for generalized linear mixed models"*
(`arXiv:2302.00665v1`), together with link-cdf verifications (probit and logistic) and a
full-rank $(X, Z)$ benchmark exercising improper power priors and the approximate independence
Jeffreys' prior $\pi_J(\beta, \tau)$:

1. **Link cdfs (`probitCDF`, `logisticCDF`)**:
   - `probitCDF_mem_Ioo` & `integrable_rpow_abs_gaussianReal`: the standard normal cdf
     $\Phi(x) = \mathrm{cdf}(\mathcal{N}(0, 1))(x)$ takes values in $(0, 1)$ and has finite
     $s$-th absolute moment for every $s \ge 0$, discharging the link-tail condition of
     Theorems 1 and 2 and Section 4.
   - `logisticCDF_mem_Ioo`: the standard logistic cdf $F(x) = (1 + e^{-x})^{-1}$ (matching
     `ProbabilityTheory.cdf logisticMeasure`) takes values in $(0, 1)$ and has finite moments
     of all orders via `integrable_abs_rpow_logisticMeasure`.
2. **One-way random effects binomial & Poisson GLMMs (Section 5.1, )**:
   - `exOnewayBinomX`, `exOnewayZ`, `exOnewayBinomM`, `exOnewayBinomY` ($n = 6, p = 2, r = 1,
     q_1 = 2$): $X$ has full column rank (`exOnewayBinomX_injective`), $(X, Z)$ is rank-deficient
     (`exOnewayBinomXZ_not_injective`), $e^\top X^*_\triangle = 0$ holds with $e =
     (250, 197, 250, 75, 75, 78, 75) > 0$, and posterior propriety holds for both probit and
     logistic links whenever $a_1 > 1, b_1 > 0$ (`ex_oneway_binomial_proper_probit`,
     `ex_oneway_binomial_proper_logistic`).
   - `exOnewayPoisX`, `exOnewayZ`, `exOnewayPoisY` ($n = 6, p = 2, r = 1, q_1 = 2$,
     $y = (0, 0, 0, 2, 0, 0)$): $X$ has full column rank, $e^\top X^*_\triangle = 0$ holds with
     $e = (1, 4, 1, 8, 1, 1) > 0$, and posterior propriety holds for log-link Poisson GLMMs
     whenever $a_1 > 1, b_1 > 0$ (`ex_oneway_poisson_proper`).
3. **Two-way random effects binomial GLMM (Section 5.2)**:
   - `exTwowayBinomX`, `exTwowayBinomZ`, `exTwowayBinomM`, `exTwowayBinomY` ($n = 6, p = 2, r = 2,
     q = (3, 2)$): $X$ has full column rank while $Z$ is NOT of full column rank
     (`exTwowayBinomZ_not_injective`), $e^\top X^*_\triangle = 0$ holds with $e =
     (57, 31, 31, 98, 31, 31, 93) > 0$, and posterior propriety holds for both probit and logistic
     links whenever $a_1, a_2 > 1$ and $b_1, b_2 > 0$ (`ex_twoway_binomial_proper_probit`,
     `ex_twoway_binomial_proper_logistic`), confirming that full column rank of $Z$ is unnecessary.
4. **Full-rank $(X, Z)$ benchmark for power priors & Jeffreys' prior (Sections 2.3 & 4.1)**:
   - `exFullRankX`, `exFullRankZ`, `exFullRankM`, `exFullRankY` ($n = 3, p = 1, r = 1, q_1 = 1$):
     $(X, Z)$ has full column rank and $e^\top (X^*_\triangle, Z^*_\triangle) = 0$ holds with
     $e = (1, 2, 1) > 0$, establishing posterior propriety under proper gamma priors
     (`ex_fullRank_binary_gammaPrior_proper`, Corollary 1), improper power priors ($b_1 = 0$,
     $-1/2 < a_1 < 0$; `ex_fullRank_binomial_powerPrior_proper`,
     `ex_fullRank_binary_powerPrior_proper`, Corollary 2, `ex_fullRank_poisson_powerPrior_proper`),
     and the approximate independence Jeffreys' prior `approxJeffreysPrior` for probit binomial,
     canonical/binomial logistic GLM, and log-link Poisson GLMMs.
5. **Non-vacuity witnesses for necessary conditions (Section 3, Theorems 4 & 5, Corollary 4)**:
   - `ex_twoway_binomial_nece2_witness`: applies `nece2_binomial` (Theorem 4) to the two-way
     binomial model ($n = 6, p = 2, r = 2, q = (3, 2)$) with rank-deficient $Z$, recovering
     $\mathrm{rank}(X) = 2$, $\exists e > 0,\; e^\top X^*_\triangle = 0$, and $a_j + q_j / 2 > 0$.
   - `ex_fullRank_binary_nece2_witness`: applies `cor_nece2_binary` (Corollary 4) to the full-rank
     binary model ($n = 3, p = 1, r = 1, q_1 = 1$).
   - `exExpFamilyPrior`, `ex_expFamily_marginalConst_eq`, `ex_expFamily_proper`, and
     `ex_expFamily_nece_witness`: instantiates the general exponential-family framework
     (`marginalConstExpFamily`) on the one-way Poisson model ($n = 6, p = 2, r = 1, q_1 = 2$)
     under a proper positive-definite covariance prior induced by $\tau_1 \sim \mathrm{Gamma}(2,
     1)$,
     verifying Theorem 5 (`nece_expFamily_of_lt_top`) non-vacuously.

## Main declarations

- `Papers.arxiv_2302_00665.probitCDF`
- `Papers.arxiv_2302_00665.logisticCDF`
- `Papers.arxiv_2302_00665.ex_oneway_binomial_proper_probit`
- `Papers.arxiv_2302_00665.ex_oneway_binomial_proper_logistic`
- `Papers.arxiv_2302_00665.ex_oneway_poisson_proper`
- `Papers.arxiv_2302_00665.ex_twoway_binomial_proper_probit`
- `Papers.arxiv_2302_00665.ex_twoway_binomial_proper_logistic`
- `Papers.arxiv_2302_00665.ex_twoway_binomial_nece2_witness`
- `Papers.arxiv_2302_00665.ex_fullRank_binary_gammaPrior_proper`
- `Papers.arxiv_2302_00665.ex_fullRank_binary_powerPrior_proper`
- `Papers.arxiv_2302_00665.ex_fullRank_binary_nece2_witness`
- `Papers.arxiv_2302_00665.ex_fullRank_binomial_powerPrior_proper`
- `Papers.arxiv_2302_00665.ex_fullRank_poisson_powerPrior_proper`
- `Papers.arxiv_2302_00665.ex_fullRank_binomial_approxJeffreys_proper`
- `Papers.arxiv_2302_00665.ex_fullRank_logistic_approxJeffreys_glm_proper`
- `Papers.arxiv_2302_00665.ex_fullRank_binomial_logistic_approxJeffreys_glm_proper`
- `Papers.arxiv_2302_00665.ex_fullRank_poisson_approxJeffreys_proper`
- `Papers.arxiv_2302_00665.ex_fullRank_poisson_approxJeffreys_glm_proper`
- `Papers.arxiv_2302_00665.exExpFamilyGammaMeasure`
- `Papers.arxiv_2302_00665.exExpFamilyPrior`
- `Papers.arxiv_2302_00665.isProbabilityMeasure_exExpFamilyPrior`
- `Papers.arxiv_2302_00665.ae_posDef_exExpFamilyPrior`
- `Papers.arxiv_2302_00665.ex_expFamily_marginalConst_eq`
- `Papers.arxiv_2302_00665.ex_expFamily_proper`
- `Papers.arxiv_2302_00665.ex_expFamily_nece_witness`
- `Papers.arxiv_2302_00665.exOnewayBinom_cardI3_eq_one`
- `Papers.arxiv_2302_00665.exOnewayPois_cardPos_eq_one`
- `Papers.arxiv_2302_00665.exTwowayBinom_cardI3_eq_one`

## Source correspondence

Anchored to `glmmpropriety_final.tex` (`arXiv:2302.00665v1`):
- Section 2.1.1 (, Corollaries 1 & 2, lines 335–375): binary GLMM propriety
  witnesses (`ex_fullRank_binary_gammaPrior_proper`, `ex_fullRank_binary_powerPrior_proper`).
- Section 3.1 (, Theorem 4 & Corollary 4, lines 505–549): necessary
  condition witnesses (`ex_twoway_binomial_nece2_witness`, `ex_fullRank_binary_nece2_witness`).
- Section 3.2 (, Theorem 5, lines 550–603): exponential-family
  GLMM non-vacuity witness (`ex_expFamily_proper`, `ex_expFamily_nece_witness`).
- Section 5.1 (, lines 790–875): one-way random effects binomial and Poisson
  examples (`ex_oneway_binomial_proper_probit`, `ex_oneway_binomial_proper_logistic`,
  `ex_oneway_poisson_proper`).
- Section 5.2 (lines 878–931): two-way random effects binomial example with rank-deficient $Z$
  (`ex_twoway_binomial_proper_probit`, `ex_twoway_binomial_proper_logistic`).
- Sections 2.3 and 4.1 (lines 425–492, 686–740): full-rank $(X, Z)$ power-prior and approximate
  Jeffreys' prior propriety benchmarks.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_00665

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Matrix

/-! ### 1. Standard Probit and Logistic Link CDFs -/

section LinkCDFs

/-- The standard normal cumulative distribution function
$\Phi(x) = \mathrm{cdf}(\mathcal{N}(0, 1))(x)$ used in probit GLMMs. -/
def probitCDF (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (gaussianReal 0 1) x

lemma probitCDF_def : probitCDF = ProbabilityTheory.cdf (gaussianReal 0 1) := rfl

@[simp, grind =]
lemma probitCDF_apply (x : ℝ) : probitCDF x = ProbabilityTheory.cdf (gaussianReal 0 1) x := rfl

lemma measurable_probitCDF : Measurable probitCDF :=
  (ProbabilityTheory.monotone_cdf (gaussianReal 0 1)).measurable

lemma monotone_probitCDF : Monotone probitCDF :=
  ProbabilityTheory.monotone_cdf (gaussianReal 0 1)

lemma cdf_gaussianReal_mem_Ioo (x : ℝ) :
    ProbabilityTheory.cdf (gaussianReal 0 1) x ∈ Set.Ioo (0 : ℝ) 1 := by
  have hv : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  have hvol_pos : ∀ s : Set ℝ, 0 < volume s → 0 < gaussianReal 0 1 s := by
    intro s hs
    rw [gaussianReal_apply 0 hv s, lintegral_pos_iff_support (measurable_gaussianPDF 0 1),
      Measure.restrict_apply (measurableSet_support (measurable_gaussianPDF 0 1))]
    have hsupp : Function.support (gaussianPDF 0 1) ∩ s = s := by
      rw [Set.inter_eq_right]
      intro t _
      exact Function.mem_support.mpr (gaussianPDF_pos 0 hv t).ne'
    rw [hsupp]
    exact hs
  refine ⟨?_, ?_⟩
  · rw [ProbabilityTheory.cdf_eq_real, Measure.real_def]
    exact ENNReal.toReal_pos
      (hvol_pos (Set.Iic x) (by simp)).ne' (measure_ne_top _ _)
  · rw [ProbabilityTheory.cdf_eq_real, Measure.real_def]
    have hpos_ioi : 0 < gaussianReal 0 1 (Set.Ioi x) := hvol_pos (Set.Ioi x) (by simp)
    have hlt : gaussianReal 0 1 (Set.Iic x) < 1 := by
      rw [← measure_univ (μ := gaussianReal 0 1), ← Set.Iic_union_Ioi (a := x),
        measure_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi]
      exact ENNReal.lt_add_right (measure_ne_top _ _) hpos_ioi.ne'
    exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr hlt

lemma probitCDF_mem_Ioo (x : ℝ) : probitCDF x ∈ Set.Ioo (0 : ℝ) 1 :=
  cdf_gaussianReal_mem_Ioo x

lemma integrable_rpow_abs_gaussianReal {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun t : ℝ ↦ |t| ^ s) (gaussianReal 0 1) := by
  let p_max : ℝ := max s 1
  have hp_ge1 : 1 ≤ p_max := le_max_right s 1
  have hp_pos : (0 : ℝ) < p_max := zero_lt_one.trans_le hp_ge1
  have hmem : MemLp id (ENNReal.ofReal p_max) (gaussianReal 0 1) :=
    memLp_id_gaussianReal' (ENNReal.ofReal p_max) ENNReal.ofReal_ne_top
  have hint_raw := hmem.integrable_norm_rpow
    (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
  have hint_max : Integrable (fun t : ℝ ↦ |t| ^ p_max) (gaussianReal 0 1) := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp_pos.le] using hint_raw
  have hint_bound : Integrable (fun t : ℝ ↦ (1 : ℝ) + |t| ^ p_max) (gaussianReal 0 1) :=
    (integrable_const (1 : ℝ)).add hint_max
  refine hint_bound.mono' ((measurable_norm.pow_const s).aestronglyMeasurable) ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg t) s)]
  by_cases ht : |t| ≤ 1
  · calc
      |t| ^ s ≤ (1 : ℝ) ^ s := Real.rpow_le_rpow (abs_nonneg t) ht hs
      _ = 1 := Real.one_rpow s
      _ ≤ 1 + |t| ^ p_max := le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg t) p_max)
  · push Not at ht
    calc
      |t| ^ s ≤ |t| ^ p_max := Real.rpow_le_rpow_of_exponent_le ht.le (le_max_left s 1)
      _ ≤ 1 + |t| ^ p_max := le_add_of_nonneg_left (zero_le_one : (0 : ℝ) ≤ 1)

/-- The standard logistic cumulative distribution function $F(x) = (1 + e^{-x})^{-1}$ used in
logit GLMMs. -/
def logisticCDF (x : ℝ) : ℝ :=
  (1 + Real.exp (-x))⁻¹

lemma logisticCDF_def : logisticCDF = fun x : ℝ ↦ (1 + Real.exp (-x))⁻¹ := rfl

@[simp, grind =]
lemma logisticCDF_apply (x : ℝ) : logisticCDF x = (1 + Real.exp (-x))⁻¹ := rfl

lemma logisticCDF_eq_sigmoid (x : ℝ) : logisticCDF x = Real.sigmoid x := rfl

lemma logisticCDF_mem_Ioo (x : ℝ) : logisticCDF x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [logisticCDF_apply, Set.mem_Ioo]
  have hexp : 0 < Real.exp (-x) := Real.exp_pos (-x)
  refine ⟨inv_pos.mpr (by linarith), ?_⟩
  rw [inv_lt_one_iff₀]
  right
  linarith

private lemma cdf_logisticMeasure_mem_Ioo (x : ℝ) :
    ProbabilityTheory.cdf logisticMeasure x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [cdf_logisticMeasure, ← logisticCDF_eq_sigmoid]
  exact logisticCDF_mem_Ioo x

end LinkCDFs

/-! ### 2. Section 5.1: One-Way Random Effects Binomial and Poisson GLMMs -/

section OneWayExamples

private lemma injective_mulVec_of_sub_eq_zero {n : ℕ} {κ : Type*} [Fintype κ]
    (A : Matrix (Fin n) κ ℝ) (h : ∀ v : κ → ℝ, A *ᵥ v = 0 → v = 0) :
    Function.Injective A.mulVec :=
  fun v₁ v₂ hv ↦ sub_eq_zero.mp (h (v₁ - v₂) (by rw [Matrix.mulVec_sub, hv, sub_self]))

/-- Block-size vector $q = (2)$ for the one-way random effects GLMMs. -/
abbrev exOnewayQ : Fin 1 → ℕ := fun _ ↦ 2

/-- Design matrix $X \in \mathbb{R}^{6 \times 2}$ for the one-way binomial GLMM. -/
def exOnewayBinomX : Matrix (Fin 6) (Fin 2) ℝ :=
  ![![1, 29 / 10], ![1, 17 / 10], ![1, 26 / 10], ![1, 31 / 10], ![1, 38 / 10], ![1, 42 / 10]]

/-- Random-effects design matrix
$Z \in \mathbb{R}^{6 \times \mathrm{RandomIdx}\;\mathrm{exOnewayQ}}$ for the one-way GLMMs. -/
def exOnewayZ : Matrix (Fin 6) (RandomIdx exOnewayQ) ℝ :=
  fun i idx ↦
    if i.1 < 3 then (if idx.2 = 0 then 1 else 0)
    else (if idx.2 = 1 then 1 else 0)

/-- Trial counts $m = (3, 4, 5, 4, 3, 5)$ for the one-way binomial GLMM. -/
def exOnewayBinomM : Fin 6 → ℕ := ![3, 4, 5, 4, 3, 5]

/-- Observed counts $y = (0, 4, 2, 4, 3, 5)$ for the one-way binomial GLMM. -/
def exOnewayBinomY : Fin 6 → ℕ := ![0, 4, 2, 4, 3, 5]

lemma exOnewayBinomM_pos : ∀ i : Fin 6, 0 < exOnewayBinomM i := by
  intro i; fin_cases i <;> decide

lemma exOnewayBinomY_le : ∀ i : Fin 6, exOnewayBinomY i ≤ exOnewayBinomM i := by
  intro i; fin_cases i <;> decide

/-- Only a single observation ($i = 2$ in zero-based indexing) lies in
$I_3 = \{i : 0 < y_i < m_i\}$, so no $2$-row full-column-rank submatrix of $X$ satisfies
$0 < y_i < m_i$. -/
lemma exOnewayBinom_cardI3_eq_one : cardI3 exOnewayBinomM exOnewayBinomY = 1 := by
  have hset : idxSetI3 exOnewayBinomM exOnewayBinomY = {2} := by
    ext i; rw [mem_idxSetI3, Finset.mem_singleton]; fin_cases i <;> decide
  rw [cardI3_def, hset, Finset.card_singleton]

lemma exOnewayBinomX_injective : Function.Injective exOnewayBinomX.mulVec := by
  refine injective_mulVec_of_sub_eq_zero exOnewayBinomX fun β hβ ↦ ?_
  have h0 : β 0 + (29 / 10 : ℝ) * β 1 = 0 := by
    have := congrFun hβ 0
    simpa [exOnewayBinomX, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have h1 : β 0 + (17 / 10 : ℝ) * β 1 = 0 := by
    have := congrFun hβ 1
    simpa [exOnewayBinomX, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  ext c
  fin_cases c <;> simp <;> linarith

/-- The joint matrix $(X, Z)$ of the one-way binomial GLMM is rank-deficient because the intercept
column of $X$ equals the sum of the two group-indicator columns of $Z$. -/
theorem exOnewayBinomXZ_not_injective :
    ¬ Function.Injective (Matrix.fromCols exOnewayBinomX exOnewayZ).mulVec := by
  intro hinj
  let v : Fin 2 ⊕ RandomIdx exOnewayQ → ℝ :=
    Sum.elim ![1, 0] (fun _ ↦ -1)
  have hv0 : Matrix.fromCols exOnewayBinomX exOnewayZ *ᵥ v = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromCols_apply_inl,
      Matrix.fromCols_apply_inr, v, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_two,
      Pi.zero_apply]
    have hidx : (∑ idx : RandomIdx exOnewayQ, exOnewayZ i idx * (-1)) = -1 := by
      rw [Fintype.sum_sigma, Fin.sum_univ_one]
      change ∑ k : Fin 2, exOnewayZ i ⟨0, k⟩ * (-1) = -1
      rw [Fin.sum_univ_two]
      fin_cases i <;> norm_num [exOnewayZ]
    rw [hidx]
    fin_cases i <;> norm_num [exOnewayBinomX]
  have hzero :
      Matrix.fromCols exOnewayBinomX exOnewayZ *ᵥ
        (0 : Fin 2 ⊕ RandomIdx exOnewayQ → ℝ) = 0 :=
    Matrix.mulVec_zero _
  have heq := hinj (hv0.trans hzero.symm)
  have h0 := congrFun heq (Sum.inl 0)
  simp [v] at h0

lemma exOnewayBinom_exists_pos_vecMul :
    ∃ e : Fin (6 + cardI3 exOnewayBinomM exOnewayBinomY) → ℝ,
      (∀ ℓ, 0 < e ℓ) ∧ e ᵥ* matStarDelta exOnewayBinomM exOnewayBinomY exOnewayBinomX = 0 := by
  have hset : idxSetI3 exOnewayBinomM exOnewayBinomY = {2} := by
    ext i
    rw [mem_idxSetI3, Finset.mem_singleton]
    fin_cases i <;> decide
  have hc := exOnewayBinom_cardI3_eq_one
  have haug_eq : ∀ j : Fin (cardI3 exOnewayBinomM exOnewayBinomY),
      (augRowEquiv exOnewayBinomM exOnewayBinomY j).1 = 2 := by
    intro j
    have hmem : (augRowEquiv exOnewayBinomM exOnewayBinomY j).1 ∈ ({2} : Finset (Fin 6)) := by
      rw [← hset]; exact (augRowEquiv exOnewayBinomM exOnewayBinomY j).2
    exact Finset.mem_singleton.mp hmem
  let e_raw : Fin 7 → ℝ := ![250, 197, 250, 75, 75, 78, 75]
  refine ⟨fun ℓ ↦ e_raw (ℓ.cast (by omega)), fun ℓ ↦ ?_, ?_⟩
  · have hpos : ∀ k : Fin 7, 0 < e_raw k := fun k ↦ by fin_cases k <;> norm_num [e_raw]
    exact hpos _
  · ext col
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, Fin.sum_univ_add]
    have hsum_nat :
        (∑ j : Fin (cardI3 exOnewayBinomM exOnewayBinomY),
          e_raw ((Fin.natAdd 6 j).cast (by omega)) *
            matStarDelta exOnewayBinomM exOnewayBinomY exOnewayBinomX (Fin.natAdd 6 j) col) =
          e_raw 6 * (-1 * exOnewayBinomX 2 col) := by
      have heq := Equiv.sum_comp (finCongr hc.symm)
        (fun j : Fin (cardI3 exOnewayBinomM exOnewayBinomY) ↦
          e_raw ((Fin.natAdd 6 j).cast (by omega)) *
            matStarDelta exOnewayBinomM exOnewayBinomY exOnewayBinomX (Fin.natAdd 6 j) col)
      rw [← heq, Fin.sum_univ_one]
      rw [matStarDelta_natAdd, haug_eq]
      have hc6 : (Fin.natAdd 6 ((finCongr hc.symm) 0)).cast (by omega) = (6 : Fin 7) := rfl
      rw [hc6]
      ring
    have hc0 : ((0 : Fin 6).castAdd (cardI3 exOnewayBinomM exOnewayBinomY)).cast (by omega) =
        (0 : Fin 7) := rfl
    have hc1 : ((1 : Fin 6).castAdd (cardI3 exOnewayBinomM exOnewayBinomY)).cast (by omega) =
        (1 : Fin 7) := rfl
    have hc2 : ((2 : Fin 6).castAdd (cardI3 exOnewayBinomM exOnewayBinomY)).cast (by omega) =
        (2 : Fin 7) := rfl
    have hc3 : ((3 : Fin 6).castAdd (cardI3 exOnewayBinomM exOnewayBinomY)).cast (by omega) =
        (3 : Fin 7) := rfl
    have hc4 : ((4 : Fin 6).castAdd (cardI3 exOnewayBinomM exOnewayBinomY)).cast (by omega) =
        (4 : Fin 7) := rfl
    have hc5 : ((5 : Fin 6).castAdd (cardI3 exOnewayBinomM exOnewayBinomY)).cast (by omega) =
        (5 : Fin 7) := rfl
    rw [hsum_nat]
    simp only [matStarDelta_castAdd, augSign_castAdd, Fin.sum_univ_six,
      hc0, hc1, hc2, hc3, hc4, hc5]
    fin_cases col <;> norm_num [e_raw, exOnewayBinomX, exOnewayBinomM, exOnewayBinomY]

/-- Posterior propriety $0 < c(y) < \infty$ for the one-way binomial GLMM under the probit link
and proper gamma prior $\tau_1 \sim \mathrm{Gamma}(a_1, b_1)$ with $a_1 > 1, b_1 > 0$. -/
theorem ex_oneway_binomial_proper_probit {a b : Fin 1 → ℝ}
    (ha : 1 < a 0) (hb : 0 < b 0) :
    IsProperPosterior (marginalConstBinomial probitCDF exOnewayBinomX exOnewayZ
      exOnewayBinomM exOnewayBinomY a b) :=
  isProperPosterior_binomial_gammaPrior (fun j ↦ by fin_cases j; exact zero_lt_two)
    (gaussianReal 0 1) cdf_gaussianReal_mem_Ioo
    exOnewayBinomX exOnewayZ exOnewayBinomM_pos exOnewayBinomY_le
    exOnewayBinomX_injective exOnewayBinom_exists_pos_vecMul
    (fun j ↦ by fin_cases j; simpa using ha)
    (fun j ↦ by fin_cases j; exact hb)
    (by simpa [Real.rpow_natCast] using integrable_rpow_abs_gaussianReal (Nat.cast_nonneg 2))

/-- Posterior propriety $0 < c(y) < \infty$ for the one-way binomial GLMM under the logistic link
and proper gamma prior $\tau_1 \sim \mathrm{Gamma}(a_1, b_1)$ with $a_1 > 1, b_1 > 0$. -/
theorem ex_oneway_binomial_proper_logistic {a b : Fin 1 → ℝ}
    (ha : 1 < a 0) (hb : 0 < b 0) :
    IsProperPosterior (marginalConstBinomial logisticCDF exOnewayBinomX exOnewayZ
      exOnewayBinomM exOnewayBinomY a b) := by
  have heq : logisticCDF = fun x ↦ ProbabilityTheory.cdf logisticMeasure x := by
    ext x
    rw [cdf_logisticMeasure, logisticCDF_eq_sigmoid]
  rw [heq]
  exact isProperPosterior_binomial_gammaPrior (fun j ↦ by fin_cases j; exact zero_lt_two)
    logisticMeasure cdf_logisticMeasure_mem_Ioo
    exOnewayBinomX exOnewayZ exOnewayBinomM_pos exOnewayBinomY_le
    exOnewayBinomX_injective exOnewayBinom_exists_pos_vecMul
    (fun j ↦ by fin_cases j; simpa using ha)
    (fun j ↦ by fin_cases j; exact hb)
    (by simpa [Real.rpow_natCast] using integrable_abs_rpow_logisticMeasure (Nat.cast_nonneg 2))

/-- Design matrix $X \in \mathbb{R}^{6 \times 2}$ for the one-way Poisson GLMM. -/
def exOnewayPoisX : Matrix (Fin 6) (Fin 2) ℝ :=
  ![![1, 94 / 10], ![1, 87 / 10], ![1, 102 / 10], ![1, 91 / 10], ![1, 89 / 10], ![1, 95 / 10]]

/-- Observed counts $y = (0, 0, 0, 2, 0, 0)$ for the one-way Poisson GLMM. -/
def exOnewayPoisY : Fin 6 → ℕ := ![0, 0, 0, 2, 0, 0]

/-- Only a single observation ($i = 3$ in zero-based indexing) has $0 < y_i$ in `exOnewayPoisY`, so
no $2$-row full-column-rank submatrix of $X$ satisfies $0 < y_i$. -/
lemma exOnewayPois_cardPos_eq_one :
    (Finset.univ.filter fun i : Fin 6 ↦ 0 < exOnewayPoisY i).card = 1 := by
  have hset : (Finset.univ.filter fun i : Fin 6 ↦ 0 < exOnewayPoisY i) = {3} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    fin_cases i <;> decide
  rw [hset, Finset.card_singleton]

lemma exOnewayPoisX_injective : Function.Injective exOnewayPoisX.mulVec := by
  refine injective_mulVec_of_sub_eq_zero exOnewayPoisX fun β hβ ↦ ?_
  have h0 : β 0 + (94 / 10 : ℝ) * β 1 = 0 := by
    have := congrFun hβ 0
    simpa [exOnewayPoisX, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have h1 : β 0 + (87 / 10 : ℝ) * β 1 = 0 := by
    have := congrFun hβ 1
    simpa [exOnewayPoisX, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  ext c
  fin_cases c <;> simp <;> linarith

lemma exOnewayPois_exists_pos_vecMul :
    ∃ e : Fin (6 + cardI3 (poissonPseudoTrials exOnewayPoisY) exOnewayPoisY) → ℝ,
      (∀ ℓ, 0 < e ℓ) ∧
        e ᵥ* matStarDelta (poissonPseudoTrials exOnewayPoisY) exOnewayPoisY exOnewayPoisX = 0 := by
  have hm_eq : poissonPseudoTrials exOnewayPoisY = fun _ ↦ 2 := by
    ext i
    rw [poissonPseudoTrials_apply]
    have hsup : Finset.univ.sup exOnewayPoisY = 2 := by
      refine le_antisymm (Finset.sup_le fun j _ ↦ ?_) ?_
      · fin_cases j <;> decide
      · exact Finset.le_sup (f := exOnewayPoisY) (Finset.mem_univ (3 : Fin 6))
    rw [hsup]
    rfl
  have hc : cardI3 (poissonPseudoTrials exOnewayPoisY) exOnewayPoisY = 0 := by
    rw [cardI3_def, hm_eq]
    have hset : idxSetI3 (fun _ : Fin 6 ↦ 2) exOnewayPoisY = ∅ := by
      ext i
      rw [mem_idxSetI3]
      simp only [Finset.notMem_empty, iff_false]
      fin_cases i <;> decide
    rw [hset, Finset.card_empty]
  let e_raw : Fin 6 → ℝ := ![1, 4, 1, 8, 1, 1]
  refine ⟨fun ℓ ↦ e_raw (ℓ.cast (by omega)), fun ℓ ↦ ?_, ?_⟩
  · have hpos : ∀ k : Fin 6, 0 < e_raw k := fun k ↦ by fin_cases k <;> norm_num [e_raw]
    exact hpos _
  · ext col
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, Fin.sum_univ_add]
    rw [Finset.sum_eq_zero (fun j _ ↦ Fin.elim0 (hc ▸ j)), add_zero]
    have hc0 : ((0 : Fin 6).castAdd
        (cardI3 (poissonPseudoTrials exOnewayPoisY) exOnewayPoisY)).cast (by omega) =
        (0 : Fin 6) := rfl
    have hc1 : ((1 : Fin 6).castAdd
        (cardI3 (poissonPseudoTrials exOnewayPoisY) exOnewayPoisY)).cast (by omega) =
        (1 : Fin 6) := rfl
    have hc2 : ((2 : Fin 6).castAdd
        (cardI3 (poissonPseudoTrials exOnewayPoisY) exOnewayPoisY)).cast (by omega) =
        (2 : Fin 6) := rfl
    have hc3 : ((3 : Fin 6).castAdd
        (cardI3 (poissonPseudoTrials exOnewayPoisY) exOnewayPoisY)).cast (by omega) =
        (3 : Fin 6) := rfl
    have hc4 : ((4 : Fin 6).castAdd
        (cardI3 (poissonPseudoTrials exOnewayPoisY) exOnewayPoisY)).cast (by omega) =
        (4 : Fin 6) := rfl
    have hc5 : ((5 : Fin 6).castAdd
        (cardI3 (poissonPseudoTrials exOnewayPoisY) exOnewayPoisY)).cast (by omega) =
        (5 : Fin 6) := rfl
    simp only [matStarDelta_castAdd, augSign_castAdd, Fin.sum_univ_six, hm_eq,
      hc0, hc1, hc2, hc3, hc4, hc5]
    fin_cases col <;> norm_num [e_raw, exOnewayPoisX, exOnewayPoisY]

/-- Posterior propriety $0 < c(y) < \infty$ for the one-way Poisson GLMM under the log link and
proper gamma prior $\tau_1 \sim \mathrm{Gamma}(a_1, b_1)$ with $a_1 > 1, b_1 > 0$. -/
theorem ex_oneway_poisson_proper {a b : Fin 1 → ℝ}
    (ha : 1 < a 0) (hb : 0 < b 0) :
    IsProperPosterior (marginalConstPoisson exOnewayPoisX exOnewayZ exOnewayPoisY a b) :=
  isProperPosterior_poisson_gammaPrior (fun j ↦ by fin_cases j; exact zero_lt_two)
    exOnewayPoisX exOnewayZ exOnewayPoisY
    exOnewayPoisX_injective exOnewayPois_exists_pos_vecMul
    (fun j ↦ by fin_cases j; simpa using ha)
    (fun j ↦ by fin_cases j; exact hb)

end OneWayExamples

/-! ### 3. Section 5.2: Two-Way Random Effects Binomial GLMM (Rank-Deficient $Z$) -/

section TwoWayExamples

/-- Block-size vector $q = (3, 2)$ for the two-way random effects GLMM. -/
abbrev exTwowayQ : Fin 2 → ℕ := ![3, 2]

/-- Design matrix $X \in \mathbb{R}^{6 \times 2}$ for the two-way binomial GLMM. -/
def exTwowayBinomX : Matrix (Fin 6) (Fin 2) ℝ :=
  ![![1, 18 / 10], ![1, 21 / 10], ![1, 32 / 10], ![1, 49 / 10], ![1, 53 / 10], ![1, 61 / 10]]

/-- Random-effects design matrix
$Z \in \mathbb{R}^{6 \times \mathrm{RandomIdx}\;\mathrm{exTwowayQ}}$ for the two-way binomial
GLMM ($r = 2, q_1 = 3, q_2 = 2$). -/
def exTwowayBinomZ : Matrix (Fin 6) (RandomIdx exTwowayQ) ℝ :=
  fun i idx ↦
    if idx.1 = 0 then
      if i.1 / 2 = idx.2.1 then 1 else 0
    else
      if i.1 % 2 = idx.2.1 then 1 else 0

/-- Trial counts $m = (2, 2, 2, 2, 2, 2)$ for the two-way binomial GLMM. -/
def exTwowayBinomM : Fin 6 → ℕ := ![2, 2, 2, 2, 2, 2]

/-- Observed counts $y = (0, 1, 2, 0, 2, 2)$ for the two-way binomial GLMM. -/
def exTwowayBinomY : Fin 6 → ℕ := ![0, 1, 2, 0, 2, 2]

lemma exTwowayBinomM_pos : ∀ i : Fin 6, 0 < exTwowayBinomM i := by
  intro i; fin_cases i <;> decide

lemma exTwowayBinomY_le : ∀ i : Fin 6, exTwowayBinomY i ≤ exTwowayBinomM i := by
  intro i; fin_cases i <;> decide

/-- Only a single observation ($i = 1$ in zero-based indexing) lies in
$I_3 = \{i : 0 < y_i < m_i\}$, so no $2$-row full-column-rank submatrix of $X$ satisfies
$0 < y_i < m_i$. -/
lemma exTwowayBinom_cardI3_eq_one : cardI3 exTwowayBinomM exTwowayBinomY = 1 := by
  have hset : idxSetI3 exTwowayBinomM exTwowayBinomY = {1} := by
    ext i; rw [mem_idxSetI3, Finset.mem_singleton]; fin_cases i <;> decide
  rw [cardI3_def, hset, Finset.card_singleton]

lemma exTwowayBinomX_injective : Function.Injective exTwowayBinomX.mulVec := by
  refine injective_mulVec_of_sub_eq_zero exTwowayBinomX fun β hβ ↦ ?_
  have h0 : β 0 + (18 / 10 : ℝ) * β 1 = 0 := by
    have := congrFun hβ 0
    simpa [exTwowayBinomX, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have h1 : β 0 + (21 / 10 : ℝ) * β 1 = 0 := by
    have := congrFun hβ 1
    simpa [exTwowayBinomX, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  ext c
  fin_cases c <;> simp <;> linarith

/-- The random-effects design matrix $Z$ of the two-way binomial GLMM is NOT of full column rank
(the sum of the 3 brood columns equals the sum of the 2 location columns). -/
theorem exTwowayBinomZ_not_injective : ¬ Function.Injective exTwowayBinomZ.mulVec := by
  intro hinj
  let u : RandomIdx exTwowayQ → ℝ := fun idx ↦ if idx.1 = 0 then 1 else -1
  have hu0 : exTwowayBinomZ *ᵥ u = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    rw [Fintype.sum_sigma, Fin.sum_univ_two]
    change (∑ k : Fin 3, exTwowayBinomZ i ⟨0, k⟩ * u ⟨0, k⟩) +
      (∑ k : Fin 2, exTwowayBinomZ i ⟨1, k⟩ * u ⟨1, k⟩) = 0
    rw [Fin.sum_univ_three, Fin.sum_univ_two]
    fin_cases i <;> norm_num [exTwowayBinomZ, u]
  have heq := hinj (hu0.trans (Matrix.mulVec_zero exTwowayBinomZ).symm)
  have h0 := congrFun heq ⟨0, ⟨0, by decide⟩⟩
  simp [u] at h0

lemma exTwowayBinom_exists_pos_vecMul :
    ∃ e : Fin (6 + cardI3 exTwowayBinomM exTwowayBinomY) → ℝ,
      (∀ ℓ, 0 < e ℓ) ∧ e ᵥ* matStarDelta exTwowayBinomM exTwowayBinomY exTwowayBinomX = 0 := by
  have hset : idxSetI3 exTwowayBinomM exTwowayBinomY = {1} := by
    ext i
    rw [mem_idxSetI3, Finset.mem_singleton]
    fin_cases i <;> decide
  have hc := exTwowayBinom_cardI3_eq_one
  have haug_eq : ∀ j : Fin (cardI3 exTwowayBinomM exTwowayBinomY),
      (augRowEquiv exTwowayBinomM exTwowayBinomY j).1 = 1 := by
    intro j
    have hmem : (augRowEquiv exTwowayBinomM exTwowayBinomY j).1 ∈ ({1} : Finset (Fin 6)) := by
      rw [← hset]; exact (augRowEquiv exTwowayBinomM exTwowayBinomY j).2
    exact Finset.mem_singleton.mp hmem
  let e_raw : Fin 7 → ℝ := ![57, 31, 31, 98, 31, 31, 93]
  refine ⟨fun ℓ ↦ e_raw (ℓ.cast (by omega)), fun ℓ ↦ ?_, ?_⟩
  · have hpos : ∀ k : Fin 7, 0 < e_raw k := fun k ↦ by fin_cases k <;> norm_num [e_raw]
    exact hpos _
  · ext col
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, Fin.sum_univ_add]
    have hsum_nat :
        (∑ j : Fin (cardI3 exTwowayBinomM exTwowayBinomY),
          e_raw ((Fin.natAdd 6 j).cast (by omega)) *
            matStarDelta exTwowayBinomM exTwowayBinomY exTwowayBinomX (Fin.natAdd 6 j) col) =
          e_raw 6 * (-1 * exTwowayBinomX 1 col) := by
      have heq := Equiv.sum_comp (finCongr hc.symm)
        (fun j : Fin (cardI3 exTwowayBinomM exTwowayBinomY) ↦
          e_raw ((Fin.natAdd 6 j).cast (by omega)) *
            matStarDelta exTwowayBinomM exTwowayBinomY exTwowayBinomX (Fin.natAdd 6 j) col)
      rw [← heq, Fin.sum_univ_one]
      rw [matStarDelta_natAdd, haug_eq]
      have hc6 : (Fin.natAdd 6 ((finCongr hc.symm) 0)).cast (by omega) = (6 : Fin 7) := rfl
      rw [hc6]
      ring
    have hc0 : ((0 : Fin 6).castAdd (cardI3 exTwowayBinomM exTwowayBinomY)).cast (by omega) =
        (0 : Fin 7) := rfl
    have hc1 : ((1 : Fin 6).castAdd (cardI3 exTwowayBinomM exTwowayBinomY)).cast (by omega) =
        (1 : Fin 7) := rfl
    have hc2 : ((2 : Fin 6).castAdd (cardI3 exTwowayBinomM exTwowayBinomY)).cast (by omega) =
        (2 : Fin 7) := rfl
    have hc3 : ((3 : Fin 6).castAdd (cardI3 exTwowayBinomM exTwowayBinomY)).cast (by omega) =
        (3 : Fin 7) := rfl
    have hc4 : ((4 : Fin 6).castAdd (cardI3 exTwowayBinomM exTwowayBinomY)).cast (by omega) =
        (4 : Fin 7) := rfl
    have hc5 : ((5 : Fin 6).castAdd (cardI3 exTwowayBinomM exTwowayBinomY)).cast (by omega) =
        (5 : Fin 7) := rfl
    rw [hsum_nat]
    simp only [matStarDelta_castAdd, augSign_castAdd, Fin.sum_univ_six,
      hc0, hc1, hc2, hc3, hc4, hc5]
    fin_cases col <;> norm_num [e_raw, exTwowayBinomX, exTwowayBinomM, exTwowayBinomY]

/-- Posterior propriety $0 < c(y) < \infty$ for the two-way binomial model with rank-deficient $Z$
under the probit link and proper gamma priors $a_1, a_2 > 1, b_1, b_2 > 0$. -/
theorem ex_twoway_binomial_proper_probit {a b : Fin 2 → ℝ}
    (ha : ∀ j, 1 < a j) (hb : ∀ j, 0 < b j) :
    IsProperPosterior (marginalConstBinomial probitCDF exTwowayBinomX exTwowayBinomZ
      exTwowayBinomM exTwowayBinomY a b) :=
  isProperPosterior_binomial_gammaPrior (fun j ↦ by fin_cases j <;> decide)
    (gaussianReal 0 1) cdf_gaussianReal_mem_Ioo
    exTwowayBinomX exTwowayBinomZ exTwowayBinomM_pos exTwowayBinomY_le
    exTwowayBinomX_injective exTwowayBinom_exists_pos_vecMul
    (fun j ↦ by simpa using ha j) hb
    (by simpa [Real.rpow_natCast] using integrable_rpow_abs_gaussianReal (Nat.cast_nonneg 2))

/-- Posterior propriety $0 < c(y) < \infty$ for the two-way binomial model with rank-deficient $Z$
under the logistic link and proper gamma priors $a_1, a_2 > 1, b_1, b_2 > 0$. -/
theorem ex_twoway_binomial_proper_logistic {a b : Fin 2 → ℝ}
    (ha : ∀ j, 1 < a j) (hb : ∀ j, 0 < b j) :
    IsProperPosterior (marginalConstBinomial logisticCDF exTwowayBinomX exTwowayBinomZ
      exTwowayBinomM exTwowayBinomY a b) := by
  have heq : logisticCDF = fun x ↦ ProbabilityTheory.cdf logisticMeasure x := by
    ext x
    rw [cdf_logisticMeasure, logisticCDF_eq_sigmoid]
  rw [heq]
  exact isProperPosterior_binomial_gammaPrior (fun j ↦ by fin_cases j <;> decide)
    logisticMeasure cdf_logisticMeasure_mem_Ioo
    exTwowayBinomX exTwowayBinomZ exTwowayBinomM_pos exTwowayBinomY_le
    exTwowayBinomX_injective exTwowayBinom_exists_pos_vecMul
    (fun j ↦ by simpa using ha j) hb
    (by simpa [Real.rpow_natCast] using integrable_abs_rpow_logisticMeasure (Nat.cast_nonneg 2))

end TwoWayExamples

/-! ### 4. Full-Rank $(X, Z)$ Benchmark for Power Priors and Jeffreys' Prior -/

section PowerAndJeffreysBenchmark

/-- Block-size vector $q = (1)$ for the full-rank $(X, Z)$ benchmark. -/
abbrev exFullRankQ : Fin 1 → ℕ := fun _ ↦ 1

/-- Fixed-effects design matrix $X = (1, 1, 1)^\top \in \mathbb{R}^{3 \times 1}$ for the
full-rank $(X, Z)$ benchmark. -/
def exFullRankX : Matrix (Fin 3) (Fin 1) ℝ :=
  ![![1], ![1], ![1]]

/-- Random-effects design matrix
$Z = (1, 0, -1)^\top \in \mathbb{R}^{3 \times \mathrm{RandomIdx}\;\mathrm{exFullRankQ}}$ for the
full-rank $(X, Z)$ benchmark. -/
def exFullRankZ : Matrix (Fin 3) (RandomIdx exFullRankQ) ℝ :=
  fun i _ ↦ if i = 0 then 1 else if i = 1 then 0 else -1

/-- Binary trial counts $m = (1, 1, 1)$ for the full-rank $(X, Z)$ benchmark. -/
def exFullRankM : Fin 3 → ℕ := ![1, 1, 1]

/-- Observed counts $y = (0, 1, 0)$ for the full-rank $(X, Z)$ benchmark. -/
def exFullRankY : Fin 3 → ℕ := ![0, 1, 0]

lemma exFullRankM_pos : ∀ i : Fin 3, 0 < exFullRankM i := by
  intro i; fin_cases i <;> decide

lemma exFullRankY_le : ∀ i : Fin 3, exFullRankY i ≤ exFullRankM i := by
  intro i; fin_cases i <;> decide

lemma exFullRankXZ_injective :
    Function.Injective (Matrix.fromCols exFullRankX exFullRankZ).mulVec := by
  refine injective_mulVec_of_sub_eq_zero (Matrix.fromCols exFullRankX exFullRankZ) fun v hv ↦ ?_
  have hsum : ∀ i : Fin 3,
      (Matrix.fromCols exFullRankX exFullRankZ *ᵥ v) i =
        exFullRankX i 0 * v (Sum.inl 0) + exFullRankZ i ⟨0, 0⟩ * v (Sum.inr ⟨0, 0⟩) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromCols_apply_inl,
      Matrix.fromCols_apply_inr, Fin.sum_univ_one]
    rw [Fintype.sum_sigma, Fin.sum_univ_one]
    change exFullRankX i 0 * v (Sum.inl 0) +
      (∑ k : Fin 1, exFullRankZ i ⟨0, k⟩ * v (Sum.inr ⟨0, k⟩)) = _
    rw [Fin.sum_univ_one]
  have r0 : v (Sum.inl 0) + v (Sum.inr ⟨0, 0⟩) = 0 := by
    simpa [exFullRankX, exFullRankZ] using (hsum 0).symm.trans (congrFun hv 0)
  have r1 : v (Sum.inl 0) = 0 := by
    simpa [exFullRankX, exFullRankZ] using (hsum 1).symm.trans (congrFun hv 1)
  ext col
  rcases col with c | ⟨j, k⟩
  · fin_cases c
    exact r1
  · fin_cases j; fin_cases k
    change v (Sum.inr ⟨0, 0⟩) = 0
    linarith

lemma exFullRank_exists_pos_vecMul :
    ∃ e : Fin (3 + cardI3 exFullRankM exFullRankY) → ℝ,
      (∀ ℓ, 0 < e ℓ) ∧
        e ᵥ* Matrix.fromCols (matStarDelta exFullRankM exFullRankY exFullRankX)
          (matStarDelta exFullRankM exFullRankY exFullRankZ) = 0 := by
  have hc : cardI3 exFullRankM exFullRankY = 0 :=
    cardI3_eq_zero_of_binary (fun i ↦ by fin_cases i <;> rfl)
  let e_raw : Fin 3 → ℝ := ![1, 2, 1]
  refine ⟨fun ℓ ↦ e_raw (ℓ.cast (by omega)), fun ℓ ↦ ?_, ?_⟩
  · have hpos : ∀ k : Fin 3, 0 < e_raw k := fun k ↦ by fin_cases k <;> norm_num [e_raw]
    exact hpos _
  · ext col
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, Fin.sum_univ_add]
    rw [Finset.sum_eq_zero (fun j _ ↦ Fin.elim0 (hc ▸ j)), add_zero]
    have hc0 : ((0 : Fin 3).castAdd (cardI3 exFullRankM exFullRankY)).cast (by omega) =
        (0 : Fin 3) := rfl
    have hc1 : ((1 : Fin 3).castAdd (cardI3 exFullRankM exFullRankY)).cast (by omega) =
        (1 : Fin 3) := rfl
    have hc2 : ((2 : Fin 3).castAdd (cardI3 exFullRankM exFullRankY)).cast (by omega) =
        (2 : Fin 3) := rfl
    rcases col with c | ⟨j, k⟩
    · fin_cases c
      simp only [Matrix.fromCols_apply_inl, matStarDelta_castAdd, augSign_castAdd,
        Fin.sum_univ_three, hc0, hc1, hc2]
      norm_num [e_raw, exFullRankX, exFullRankM, exFullRankY]
    · fin_cases j; fin_cases k
      simp only [Matrix.fromCols_apply_inr, matStarDelta_castAdd, augSign_castAdd,
        Fin.sum_univ_three, hc0, hc1, hc2]
      norm_num [e_raw, exFullRankZ, exFullRankM, exFullRankY]

private lemma exFullRank_exists_pos_vecMul_poisson :
    ∃ e : Fin (3 + cardI3 (poissonPseudoTrials exFullRankY) exFullRankY) → ℝ,
      (∀ ℓ, 0 < e ℓ) ∧
        e ᵥ* Matrix.fromCols
          (matStarDelta (poissonPseudoTrials exFullRankY) exFullRankY exFullRankX)
          (matStarDelta (poissonPseudoTrials exFullRankY) exFullRankY exFullRankZ) = 0 := by
  have hm_eq : poissonPseudoTrials exFullRankY = fun _ ↦ 1 := by
    ext i
    rw [poissonPseudoTrials_apply]
    have hsup : Finset.univ.sup exFullRankY = 1 := by
      refine le_antisymm (Finset.sup_le fun j _ ↦ ?_) ?_
      · fin_cases j <;> decide
      · exact Finset.le_sup (f := exFullRankY) (Finset.mem_univ (1 : Fin 3))
    rw [hsup]
    rfl
  have hc : cardI3 (poissonPseudoTrials exFullRankY) exFullRankY = 0 :=
    cardI3_eq_zero_of_binary (fun i ↦ by rw [hm_eq])
  let e_raw : Fin 3 → ℝ := ![1, 2, 1]
  refine ⟨fun ℓ ↦ e_raw (ℓ.cast (by omega)), fun ℓ ↦ ?_, ?_⟩
  · have hpos : ∀ k : Fin 3, 0 < e_raw k := fun k ↦ by fin_cases k <;> norm_num [e_raw]
    exact hpos _
  · ext col
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, Fin.sum_univ_add]
    rw [Finset.sum_eq_zero (fun j _ ↦ Fin.elim0 (hc ▸ j)), add_zero]
    have hc0 : ((0 : Fin 3).castAdd
        (cardI3 (poissonPseudoTrials exFullRankY) exFullRankY)).cast (by omega) =
        (0 : Fin 3) := rfl
    have hc1 : ((1 : Fin 3).castAdd
        (cardI3 (poissonPseudoTrials exFullRankY) exFullRankY)).cast (by omega) =
        (1 : Fin 3) := rfl
    have hc2 : ((2 : Fin 3).castAdd
        (cardI3 (poissonPseudoTrials exFullRankY) exFullRankY)).cast (by omega) =
        (2 : Fin 3) := rfl
    rcases col with c | ⟨j, k⟩
    · fin_cases c
      simp only [Matrix.fromCols_apply_inl, matStarDelta_castAdd, augSign_castAdd,
        Fin.sum_univ_three, hm_eq, hc0, hc1, hc2]
      norm_num [e_raw, exFullRankX, exFullRankY]
    · fin_cases j; fin_cases k
      simp only [Matrix.fromCols_apply_inr, matStarDelta_castAdd, augSign_castAdd,
        Fin.sum_univ_three, hm_eq, hc0, hc1, hc2]
      norm_num [e_raw, exFullRankZ, exFullRankY]

/-- Benchmark for `theosuf_binomial_powerPrior`: posterior propriety $0 < c(y) < \infty$ for a
probit binomial GLMM under improper power priors ($b_1 = 0$, $-1/2 < a_1 < 0$). -/
theorem ex_fullRank_binomial_powerPrior_proper {a : Fin 1 → ℝ}
    (ha_low : -(1 : ℝ) / 2 < a 0) (ha_high : a 0 < 0) :
    IsProperPosterior (marginalConstBinomial probitCDF exFullRankX exFullRankZ
      exFullRankM exFullRankY a 0) :=
  isProperPosterior_binomial_powerPrior (fun j ↦ by fin_cases j; exact zero_lt_one)
    (gaussianReal 0 1) cdf_gaussianReal_mem_Ioo exFullRankX exFullRankZ
    exFullRankM_pos exFullRankY_le exFullRankXZ_injective exFullRank_exists_pos_vecMul
    (fun j ↦ by fin_cases j; simpa using ha_low)
    (fun j ↦ by fin_cases j; exact ha_high)
    (integrable_rpow_abs_gaussianReal (by
      have hsum : ∑ j : Fin 1, a j = a 0 := Fin.sum_univ_one _
      rw [hsum]; linarith))

/-- Benchmark for `suf_poisson_powerPrior`: posterior propriety $0 < c(y) < \infty$ for a log-link
Poisson GLMM under improper power priors ($b_1 = 0$, $-1/2 < a_1 < 0$). -/
theorem ex_fullRank_poisson_powerPrior_proper {a : Fin 1 → ℝ}
    (ha_low : -(1 : ℝ) / 2 < a 0) (ha_high : a 0 < 0) :
    IsProperPosterior (marginalConstPoisson exFullRankX exFullRankZ exFullRankY a 0) :=
  isProperPosterior_poisson_powerPrior (fun j ↦ by fin_cases j; exact zero_lt_one)
    exFullRankX exFullRankZ exFullRankY exFullRankXZ_injective
    exFullRank_exists_pos_vecMul_poisson
    (fun j ↦ by fin_cases j; simpa using ha_low)
    (fun j ↦ by fin_cases j; exact ha_high)

/-- Benchmark for `isProperPosterior_binomial_approxJeffreysPrior`: posterior propriety
$0 < c(y) < \infty$ for a probit binomial GLMM under the approximate independence Jeffreys' prior
$\pi_J(\beta, \tau)$ with $c_{11} > 0$. -/
theorem ex_fullRank_binomial_approxJeffreys_proper
    {c : (i : Fin 1) → Fin (exFullRankQ i) → ℝ} (hc_pos : 0 < c 0 0) :
    IsProperPosterior (marginalConstBinomialWithPrior probitCDF exFullRankX exFullRankZ
      exFullRankM exFullRankY (approxJeffreysPrior exFullRankQ c)) :=
  isProperPosterior_binomial_approxJeffreysPrior (fun j ↦ by fin_cases j; exact zero_lt_one)
    (gaussianReal 0 1) cdf_gaussianReal_mem_Ioo exFullRankX exFullRankZ
    exFullRankM_pos exFullRankY_le exFullRankXZ_injective exFullRank_exists_pos_vecMul
    (fun i m_idx ↦ by fin_cases i; fin_cases m_idx; exact hc_pos.le)
    (fun i ↦ by fin_cases i; exact ⟨0, hc_pos⟩)
    (integrable_rpow_abs_gaussianReal (by positivity))

/-- Benchmark for `isProperPosterior_logistic_approxJeffreysPrior_glm`: posterior propriety
$0 < c(y) < \infty$ for a canonical logistic binomial GLMM under the approximate independence
Jeffreys' prior built from `glmJeffreysCoeff` at linear predictor `η`. -/
theorem ex_fullRank_logistic_approxJeffreys_glm_proper (η : Fin 3 → ℝ) :
    IsProperPosterior (marginalConstBinomialWithPrior logisticCDF exFullRankX exFullRankZ
      exFullRankM exFullRankY (approxJeffreysPrior exFullRankQ (fun i ↦
        glmJeffreysCoeff (fun k m_idx ↦ exFullRankZ k ⟨i, m_idx⟩) (deriv Real.sigmoid) η))) := by
  have heq : logisticCDF = Real.sigmoid := funext logisticCDF_eq_sigmoid
  rw [heq]
  exact isProperPosterior_logistic_approxJeffreysPrior_glm
    (fun j ↦ by fin_cases j; exact zero_lt_one) exFullRankX exFullRankZ
    exFullRankM_pos exFullRankY_le exFullRankXZ_injective exFullRank_exists_pos_vecMul η

/-- Benchmark for `isProperPosterior_binomial_logistic_approxJeffreysPrior_glm`: posterior
propriety $0 < c(y) < \infty$ for a binomial logistic GLMM with trial counts `exFullRankM` under
the approximate independence Jeffreys' prior built from `binomialLogisticJeffreysCoeff` at linear
predictor `η`. -/
theorem ex_fullRank_binomial_logistic_approxJeffreys_glm_proper (η : Fin 3 → ℝ) :
    IsProperPosterior (marginalConstBinomialWithPrior logisticCDF exFullRankX exFullRankZ
      exFullRankM exFullRankY (approxJeffreysPrior exFullRankQ (fun i ↦
        binomialLogisticJeffreysCoeff
          (fun k m_idx ↦ exFullRankZ k ⟨i, m_idx⟩) exFullRankM η))) := by
  have heq : logisticCDF = Real.sigmoid := funext logisticCDF_eq_sigmoid
  rw [heq]
  exact isProperPosterior_binomial_logistic_approxJeffreysPrior_glm
    (fun j ↦ by fin_cases j; exact zero_lt_one) exFullRankX exFullRankZ
    exFullRankM_pos exFullRankY_le exFullRankXZ_injective exFullRank_exists_pos_vecMul η

/-- Benchmark for `isProperPosterior_poisson_approxJeffreysPrior`: posterior propriety
$0 < c(y) < \infty$ for a log-link Poisson GLMM under the approximate independence Jeffreys' prior
$\pi_J(\beta, \tau)$ with $c_{11} > 0$. -/
theorem ex_fullRank_poisson_approxJeffreys_proper
    {c : (i : Fin 1) → Fin (exFullRankQ i) → ℝ} (hc_pos : 0 < c 0 0) :
    IsProperPosterior (marginalConstPoissonWithPrior exFullRankX exFullRankZ exFullRankY
      (approxJeffreysPrior exFullRankQ c)) :=
  isProperPosterior_poisson_approxJeffreysPrior (fun j ↦ by fin_cases j; exact zero_lt_one)
    exFullRankX exFullRankZ exFullRankY exFullRankXZ_injective
    exFullRank_exists_pos_vecMul_poisson
    (fun i m_idx ↦ by fin_cases i; fin_cases m_idx; exact hc_pos.le)
    (fun i ↦ by fin_cases i; exact ⟨0, hc_pos⟩)

/-- Benchmark for `isProperPosterior_poisson_approxJeffreysPrior_glm`: posterior propriety
$0 < c(y) < \infty$ for a log-link Poisson GLMM under the approximate independence Jeffreys' prior
built from `glmJeffreysCoeff` at linear predictor `η`. -/
theorem ex_fullRank_poisson_approxJeffreys_glm_proper (η : Fin 3 → ℝ) :
    IsProperPosterior (marginalConstPoissonWithPrior exFullRankX exFullRankZ exFullRankY
      (approxJeffreysPrior exFullRankQ (fun i ↦
        glmJeffreysCoeff (fun k m_idx ↦ exFullRankZ k ⟨i, m_idx⟩) (deriv Real.exp) η))) :=
  isProperPosterior_poisson_approxJeffreysPrior_glm
    (fun j ↦ by fin_cases j; exact zero_lt_one) exFullRankX exFullRankZ exFullRankY
    exFullRankXZ_injective exFullRank_exists_pos_vecMul_poisson η

/-- Benchmark for `corsuf_binary_gammaPrior` (Corollary 1): posterior propriety $0 < c(y) < \infty$
for a probit binary GLMM under proper gamma priors $\tau_1 \sim \mathrm{Gamma}(a_1, b_1)$ with
$a_1 > 1/2, b_1 > 0$. -/
theorem ex_fullRank_binary_gammaPrior_proper {a b : Fin 1 → ℝ}
    (ha : (1 : ℝ) / 2 < a 0) (hb : 0 < b 0) :
    IsProperPosterior (marginalConstBinomial probitCDF exFullRankX exFullRankZ
      exFullRankM exFullRankY a b) := by
  have hX : Function.Injective exFullRankX.mulVec := by
    refine injective_mulVec_of_sub_eq_zero exFullRankX fun β hβ ↦ ?_
    have h0 : β 0 = 0 := by
      have := congrFun hβ 0
      simpa [exFullRankX, Matrix.mulVec, dotProduct] using this
    ext c; fin_cases c; exact h0
  have he : ∃ e : Fin 3 → ℝ, (∀ i, 0 < e i) ∧ e ᵥ* matStarBinary exFullRankY exFullRankX = 0 := by
    let e_raw : Fin 3 → ℝ := ![1, 2, 1]
    refine ⟨e_raw, fun i ↦ by fin_cases i <;> norm_num [e_raw], ?_⟩
    ext col; fin_cases col
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, Fin.sum_univ_three, matStarBinary_apply]
    norm_num [e_raw, exFullRankX, exFullRankY]
  have hpos := marginalConstBinomial_pos_of_cdf_mem_Ioo measurable_probitCDF probitCDF_mem_Ioo
    exFullRankX exFullRankZ exFullRankY_le a b
  have hlt := corsuf_binary_gammaPrior (fun j ↦ by fin_cases j; exact zero_lt_one)
    (gaussianReal 0 1) exFullRankX exFullRankZ (fun i ↦ by fin_cases i <;> rfl) exFullRankY_le
    hX he (fun j ↦ by fin_cases j; simpa using ha) (fun j ↦ by fin_cases j; exact hb)
    (by simpa using integrable_rpow_abs_gaussianReal (Nat.cast_nonneg 1))
  exact ⟨hpos, hlt⟩

/-- Benchmark for `isProperPosterior_binary_powerPrior` (Corollary 2): posterior propriety
$0 < c(y) < \infty$ for a probit binary GLMM under improper power priors ($b_1 = 0$,
$-1/2 < a_1 < 0$). -/
theorem ex_fullRank_binary_powerPrior_proper {a : Fin 1 → ℝ}
    (ha_low : -(1 : ℝ) / 2 < a 0) (ha_high : a 0 < 0) :
    IsProperPosterior (marginalConstBinomial probitCDF exFullRankX exFullRankZ
      exFullRankM exFullRankY a 0) := by
  have he : ∃ e : Fin 3 → ℝ, (∀ i, 0 < e i) ∧
      e ᵥ* (matStarBinary exFullRankY exFullRankX).fromCols
        (matStarBinary exFullRankY exFullRankZ) = 0 := by
    let e_raw : Fin 3 → ℝ := ![1, 2, 1]
    refine ⟨e_raw, fun i ↦ by fin_cases i <;> norm_num [e_raw], ?_⟩
    ext col
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, Fin.sum_univ_three]
    rcases col with c | ⟨j, k⟩
    · fin_cases c
      simp only [Matrix.fromCols_apply_inl, matStarBinary_apply]
      norm_num [e_raw, exFullRankX, exFullRankY]
    · fin_cases j; fin_cases k
      simp only [Matrix.fromCols_apply_inr, matStarBinary_apply]
      norm_num [e_raw, exFullRankZ, exFullRankY]
  exact isProperPosterior_binary_powerPrior (fun j ↦ by fin_cases j; exact zero_lt_one)
    (gaussianReal 0 1) cdf_gaussianReal_mem_Ioo exFullRankX exFullRankZ
    (fun i ↦ by fin_cases i <;> rfl) exFullRankY_le exFullRankXZ_injective he
    (fun j ↦ by fin_cases j; simpa using ha_low)
    (fun j ↦ by fin_cases j; exact ha_high)
    (integrable_rpow_abs_gaussianReal (by
      have hsum : ∑ j : Fin 1, a j = a 0 := Fin.sum_univ_one _
      rw [hsum]; linarith))

end PowerAndJeffreysBenchmark

/-! ### 5. Non-Vacuity Witnesses for Necessary Conditions (Section 3) -/

section NecessaryConditionWitnesses

/-- Joint-hypothesis non-vacuity witness for Theorem 4 (`nece2_binomial`): on the non-degenerate
$n = 6, p = 2, r = 2, q = (3, 2)$ two-way binomial model with rank-deficient $Z$ and proper gamma
priors $a_1 = a_2 = 2, b_1 = b_2 = 1$, Theorem 4 recovers $\mathrm{rank}(X) = 2$,
$\exists e > 0,\; e^\top X^*_\triangle = 0$, and $a_j + q_j / 2 > 0$. -/
theorem ex_twoway_binomial_nece2_witness :
    exTwowayBinomX.rank = 2 ∧
      (∃ e : Fin (6 + cardI3 exTwowayBinomM exTwowayBinomY) → ℝ,
        (∀ ℓ, 0 < e ℓ) ∧ e ᵥ* matStarDelta exTwowayBinomM exTwowayBinomY exTwowayBinomX = 0) ∧
      ∀ j : Fin 2, 0 < (fun _ : Fin 2 ↦ (2 : ℝ)) j + (exTwowayQ j : ℝ) / 2 :=
  nece2_binomial measurable_probitCDF monotone_probitCDF
    (fun x ↦ Set.Ioo_subset_Icc_self (probitCDF_mem_Ioo x))
    exTwowayBinomX exTwowayBinomZ exTwowayBinomM_pos exTwowayBinomY_le
    (fun _ ↦ zero_le_one)
    (ex_twoway_binomial_proper_probit (fun _ ↦ one_lt_two) (fun _ ↦ zero_lt_one))

/-- Joint-hypothesis non-vacuity witness for Corollary 4 (`cor_nece2_binary`): on the full-rank
binary model ($n = 3, p = 1, r = 1, q_1 = 1$) with $a_1 = 1, b_1 = 1$, Corollary 4 recovers
$\mathrm{rank}(X) = 1$, $\exists e > 0,\; e^\top X^* = 0$, and $a_1 + q_1 / 2 > 0$. -/
theorem ex_fullRank_binary_nece2_witness :
    exFullRankX.rank = 1 ∧
      (∃ e : Fin 3 → ℝ, (∀ i, 0 < e i) ∧ e ᵥ* matStarBinary exFullRankY exFullRankX = 0) ∧
      ∀ j : Fin 1, 0 < (fun _ : Fin 1 ↦ (1 : ℝ)) j + (exFullRankQ j : ℝ) / 2 :=
  cor_nece2_binary measurable_probitCDF monotone_probitCDF
    (fun x ↦ Set.Ioo_subset_Icc_self (probitCDF_mem_Ioo x))
    exFullRankX exFullRankZ (fun i ↦ by fin_cases i <;> rfl) exFullRankY_le
    (fun _ ↦ zero_le_one)
    (ex_fullRank_binary_gammaPrior_proper (by norm_num) zero_lt_one)

/-- Proper $\mathrm{Gamma}(2, 1)$ probability measure on $\tau \in (0, \infty)^1$ for the
one-way Poisson exponential-family witness. -/
def exExpFamilyGammaMeasure : Measure (Fin 1 → ℝ) :=
  (volume.restrict (posOrthant 1)).withDensity
    (fun τ ↦ ENNReal.ofReal (gammaPowerPrior (fun _ ↦ 2) (fun _ ↦ 1) τ))

lemma exExpFamilyGammaMeasure_def :
    exExpFamilyGammaMeasure =
      (volume.restrict (posOrthant 1)).withDensity
        (fun τ ↦ ENNReal.ofReal (gammaPowerPrior (fun _ ↦ 2) (fun _ ↦ 1) τ)) := rfl

/-- Proper gamma covariance prior $\pi(\Psi)$ induced by $\tau_1 \sim \mathrm{Gamma}(2, 1)$
under $\Psi(\tau) = \mathrm{diag}(\tau_1^{-1} I_2)$ for the one-way Poisson GLMM. -/
def exExpFamilyPrior : Measure (Matrix (RandomIdx exOnewayQ) (RandomIdx exOnewayQ) ℝ) :=
  Measure.map (blockDiagCov exOnewayQ) exExpFamilyGammaMeasure

lemma exExpFamilyPrior_def :
    exExpFamilyPrior = Measure.map (blockDiagCov exOnewayQ) exExpFamilyGammaMeasure := rfl

private lemma measurable_blockDiagCov_exOnewayQ : Measurable (blockDiagCov exOnewayQ) := by
  refine Measurable.of_eval fun idx₁ ↦ Measurable.of_eval fun idx₂ ↦ ?_
  simp only [blockDiagCov_apply]
  by_cases h : idx₁ = idx₂
  · simp only [h, ↓reduceIte]
    exact (measurable_pi_apply idx₂.1).inv
  · simp only [h, ↓reduceIte]
    exact measurable_const

private lemma exExpFamilyGammaMeasure_univ : exExpFamilyGammaMeasure Set.univ = 1 := by
  rw [exExpFamilyGammaMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hprod : ∀ τ : Fin 1 → ℝ,
      ENNReal.ofReal (gammaPowerPrior (fun _ ↦ 2) (fun _ ↦ 1) τ) =
        ∏ j : Fin 1, ENNReal.ofReal (τ j ^ ((2 : ℝ) - 1) * Real.exp (-1 * τ j)) := by
    intro τ
    rw [gammaPowerPrior_apply, Fin.prod_univ_one, Fin.prod_univ_one]
    ring_nf
  simp_rw [hprod]
  rw [setLIntegral_posOrthant_prod
        (fun (_ : Fin 1) (t : ℝ) ↦ ENNReal.ofReal (t ^ ((2 : ℝ) - 1) * Real.exp (-1 * t)))
        (fun _ ↦ ((measurable_id.pow_const _).mul
          (measurable_const.mul measurable_id).exp).ennreal_ofReal),
      Fin.prod_univ_one,
      lintegral_rpow_mul_exp_neg_mul_Ioi_eq zero_lt_two zero_lt_one]
  have hgam : Real.Gamma 2 = 1 := by
    convert Real.Gamma_nat_eq_factorial 1 using 1 <;> norm_num
  rw [hgam, Real.one_rpow, mul_one, ENNReal.ofReal_one]

/-- The pushforward covariance prior `exExpFamilyPrior` is a probability measure. -/
theorem isProbabilityMeasure_exExpFamilyPrior : IsProbabilityMeasure exExpFamilyPrior := by
  have hprob : IsProbabilityMeasure exExpFamilyGammaMeasure := ⟨exExpFamilyGammaMeasure_univ⟩
  exact ⟨by
    rw [exExpFamilyPrior_def,
      Measure.map_apply measurable_blockDiagCov_exOnewayQ MeasurableSet.univ,
      Set.preimage_univ]
    exact measure_univ⟩

/-- Almost every covariance matrix $\Psi$ drawn from `exExpFamilyPrior` is positive definite. -/
theorem ae_posDef_exExpFamilyPrior : ∀ᵐ Ψ ∂exExpFamilyPrior, Ψ.PosDef := by
  let S : Set (Matrix (RandomIdx exOnewayQ) (RandomIdx exOnewayQ) ℝ) :=
    {Ψ | 0 < Ψ ⟨0, 0⟩ ⟨0, 0⟩ ∧
      ∀ idx₁ idx₂,
        Ψ idx₁ idx₂ = blockDiagCov exOnewayQ (fun _ ↦ (Ψ ⟨0, 0⟩ ⟨0, 0⟩)⁻¹) idx₁ idx₂}
  have hcoord_meas :
      Measurable (fun Ψ : Matrix (RandomIdx exOnewayQ) (RandomIdx exOnewayQ) ℝ ↦
        Ψ ⟨0, 0⟩ ⟨0, 0⟩) :=
    (measurable_pi_apply _).comp (measurable_pi_apply _)
  have hentry_meas : ∀ idx₁ idx₂ : RandomIdx exOnewayQ,
      Measurable (fun Ψ : Matrix (RandomIdx exOnewayQ) (RandomIdx exOnewayQ) ℝ ↦ Ψ idx₁ idx₂) :=
    fun idx₁ idx₂ ↦ (measurable_pi_apply idx₂).comp (measurable_pi_apply idx₁)
  have hS_eq : S =
      ((fun Ψ : Matrix (RandomIdx exOnewayQ) (RandomIdx exOnewayQ) ℝ ↦
          Ψ ⟨0, 0⟩ ⟨0, 0⟩) ⁻¹' Set.Ioi 0) ∩
        ⋂ idx₁ : RandomIdx exOnewayQ, ⋂ idx₂ : RandomIdx exOnewayQ,
          {Ψ : Matrix (RandomIdx exOnewayQ) (RandomIdx exOnewayQ) ℝ |
            Ψ idx₁ idx₂ =
              blockDiagCov exOnewayQ (fun _ ↦ (Ψ ⟨0, 0⟩ ⟨0, 0⟩)⁻¹) idx₁ idx₂} := by
    ext Ψ
    simp [S]
  have hS_meas : MeasurableSet S := by
    rw [hS_eq]
    exact (measurableSet_Ioi.preimage hcoord_meas).inter
      (MeasurableSet.iInter fun idx₁ ↦ MeasurableSet.iInter fun idx₂ ↦
        measurableSet_eq_fun (hentry_meas idx₁ idx₂)
          ((hentry_meas idx₁ idx₂).comp
            (measurable_blockDiagCov_exOnewayQ.comp
              (Measurable.of_eval fun _ ↦ hcoord_meas.inv))))
  have hpos_gamma : ∀ᵐ τ ∂exExpFamilyGammaMeasure, τ ∈ posOrthant 1 :=
    withDensity_absolutelyContinuous _ _
      (ae_restrict_mem (measurableSet_posOrthant 1))
  have hae_S : ∀ᵐ Ψ ∂exExpFamilyPrior, Ψ ∈ S := by
    rw [exExpFamilyPrior_def]
    refine (ae_map_iff measurable_blockDiagCov_exOnewayQ.aemeasurable hS_meas).mpr ?_
    filter_upwards [hpos_gamma] with τ hτ
    have hτ0 : 0 < τ 0 := (mem_posOrthant τ).mp hτ 0
    have hdiag : blockDiagCov exOnewayQ τ ⟨0, 0⟩ ⟨0, 0⟩ = (τ 0)⁻¹ := by
      simp [blockDiagCov_apply]
    refine ⟨?_, fun idx₁ idx₂ ↦ ?_⟩
    · rw [hdiag]
      exact inv_pos.mpr hτ0
    · congr 2
      ext j
      fin_cases j
      simp
  filter_upwards [hae_S] with Ψ ⟨hΨ0, hΨeq⟩
  have hmat : Ψ = blockDiagCov exOnewayQ (fun _ ↦ (Ψ ⟨0, 0⟩ ⟨0, 0⟩)⁻¹) := Matrix.ext hΨeq
  rw [hmat]
  exact posDef_blockDiagCov exOnewayQ fun _ ↦ inv_pos.mpr hΨ0

private lemma measurable_det_oneway :
    Measurable (fun Ψ : Matrix (RandomIdx exOnewayQ) (RandomIdx exOnewayQ) ℝ ↦ Ψ.det) := by
  simp_rw [Matrix.det_apply]
  refine Finset.measurable_sum
      (Finset.univ : Finset (Equiv.Perm (RandomIdx exOnewayQ))) fun σ _ ↦ ?_
  have hprod :
      Measurable (fun Ψ : Matrix (RandomIdx exOnewayQ) (RandomIdx exOnewayQ) ℝ ↦
        ∏ i : RandomIdx exOnewayQ, Ψ (σ i) i) :=
    Finset.measurable_prod (Finset.univ : Finset (RandomIdx exOnewayQ)) fun i _ ↦
      (measurable_pi_apply i).comp (measurable_pi_apply (σ i))
  exact measurable_const.smul hprod

private lemma measurable_multivariateGaussianPDFReal_joint_oneway :
    Measurable (fun p :
        Matrix (RandomIdx exOnewayQ) (RandomIdx exOnewayQ) ℝ × (RandomIdx exOnewayQ → ℝ) ↦
      multivariateGaussianPDFReal 0 p.1 (WithLp.toLp 2 p.2)) := by
  have hdef : ∀ (Ψ : Matrix (RandomIdx exOnewayQ) (RandomIdx exOnewayQ) ℝ)
      (u : RandomIdx exOnewayQ → ℝ),
      multivariateGaussianPDFReal 0 Ψ (WithLp.toLp 2 u) =
        (2 * Real.pi) ^ (-(Fintype.card (RandomIdx exOnewayQ) : ℝ) / 2) *
          Ψ.det ^ (-(1 : ℝ) / 2) *
          Real.exp
            (-∑ i : RandomIdx exOnewayQ,
              (∑ j : RandomIdx exOnewayQ, Ψ⁻¹ i j * u j) * u i / 2) := by
    intro Ψ u
    rw [funext_iff.mp (multivariateGaussianPDFReal_def 0 Ψ) (WithLp.toLp 2 u), sub_zero]
    congr 2
    rw [neg_div]
    congr 1
    rw [PiLp.inner_apply, Finset.sum_div]
    rfl
  simp_rw [hdef]
  have hinv_entry : ∀ i j : RandomIdx exOnewayQ,
      Measurable (fun Ψ : Matrix (RandomIdx exOnewayQ) (RandomIdx exOnewayQ) ℝ ↦ Ψ⁻¹ i j) := by
    intro i j
    simp_rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul,
      Matrix.adjugate_apply]
    refine (measurable_det_oneway.inv).mul (measurable_det_oneway.comp ?_)
    refine Measurable.of_eval fun r ↦ Measurable.of_eval fun c ↦ ?_
    by_cases hr : r = j
    · subst hr
      simp_rw [Matrix.updateRow_self]
      exact measurable_const
    · simp_rw [Matrix.updateRow_ne hr]
      exact (measurable_pi_apply c).comp (measurable_pi_apply r)
  have hquad :
      Measurable (fun p :
          Matrix (RandomIdx exOnewayQ) (RandomIdx exOnewayQ) ℝ × (RandomIdx exOnewayQ → ℝ) ↦
        -∑ i : RandomIdx exOnewayQ,
          (∑ j : RandomIdx exOnewayQ, p.1⁻¹ i j * p.2 j) * p.2 i / 2) := by
    refine Measurable.neg (Finset.measurable_sum _ fun i _ ↦ ?_)
    refine ((Finset.measurable_sum _ fun j _ ↦ ?_).mul
      ((measurable_pi_apply i).comp measurable_snd)).div_const 2
    exact ((hinv_entry i j).comp measurable_fst).mul ((measurable_pi_apply j).comp measurable_snd)
  exact (measurable_const.mul (measurable_det_oneway.comp measurable_fst |>.pow_const _)).mul
    (Real.measurable_exp.comp hquad)

/-- For the one-way Poisson GLMM with log link ($b = \exp$, $d(t) = -\log \Gamma(t+1)$,
$\theta = \mathrm{id}$) and prior `exExpFamilyPrior` induced by $\tau_1 \sim \mathrm{Gamma}(2, 1)$,
the exponential-family marginal normalizing constant `marginalConstExpFamily` equals
`marginalConstPoisson`. -/
theorem ex_expFamily_marginalConst_eq :
    marginalConstExpFamily Real.exp (fun t ↦ -Real.log (Real.Gamma (t + 1))) id
        exOnewayPoisX exOnewayZ (fun i ↦ (exOnewayPoisY i : ℝ)) exExpFamilyPrior =
      marginalConstPoisson exOnewayPoisX exOnewayZ exOnewayPoisY (fun _ ↦ 2) (fun _ ↦ 1) := by
  have hlik_eq : ∀ (β : Fin 2 → ℝ) (u : RandomIdx exOnewayQ → ℝ),
      expFamilyCondLik Real.exp (fun t ↦ -Real.log (Real.Gamma (t + 1))) id
          exOnewayPoisX exOnewayZ (fun i ↦ (exOnewayPoisY i : ℝ)) β u =
        poissonCondLik exOnewayPoisX exOnewayZ exOnewayPoisY β u := by
    intro β u
    rw [expFamilyCondLik_apply, poissonCondLik_apply]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    set η : ℝ := (exOnewayPoisX *ᵥ β) i + (exOnewayZ *ᵥ u) i
    set k : ℕ := exOnewayPoisY i
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    rw [id_eq, Real.Gamma_nat_eq_factorial k, poissonPMF_apply,
      sub_eq_add_neg, Real.exp_add, Real.exp_add,
      Real.exp_neg (Real.log _), Real.exp_log hfac_pos, mul_comm (Real.exp ((k : ℝ) * η)),
      mul_assoc, div_eq_mul_inv, Real.exp_nat_mul, ← mul_assoc]
  let G : Matrix (RandomIdx exOnewayQ) (RandomIdx exOnewayQ) ℝ → ℝ≥0∞ := fun Ψ ↦
    ∫⁻ (β : Fin 2 → ℝ) (u : RandomIdx exOnewayQ → ℝ),
      ENNReal.ofReal
        (expFamilyCondLik Real.exp (fun t ↦ -Real.log (Real.Gamma (t + 1))) id
            exOnewayPoisX exOnewayZ (fun i ↦ (exOnewayPoisY i : ℝ)) β u *
          multivariateGaussianPDFReal 0 Ψ (WithLp.toLp 2 u))
  have hlik_meas :
      Measurable (fun p : (Fin 2 → ℝ) × (RandomIdx exOnewayQ → ℝ) ↦
        expFamilyCondLik Real.exp (fun t ↦ -Real.log (Real.Gamma (t + 1))) id
          exOnewayPoisX exOnewayZ (fun i ↦ (exOnewayPoisY i : ℝ)) p.1 p.2) := by
    simp_rw [expFamilyCondLik_apply]
    refine Finset.measurable_prod _ fun i _ ↦ ?_
    have hη_meas : Measurable (fun p : (Fin 2 → ℝ) × (RandomIdx exOnewayQ → ℝ) ↦
        (exOnewayPoisX *ᵥ p.1) i + (exOnewayZ *ᵥ p.2) i) := by
      simp only [Matrix.mulVec, dotProduct]
      exact (Finset.measurable_sum _ fun j _ ↦
          measurable_const.mul ((measurable_pi_apply j).comp measurable_fst)).add
        (Finset.measurable_sum _ fun idx _ ↦
          measurable_const.mul ((measurable_pi_apply idx).comp measurable_snd))
    exact Real.measurable_exp.comp
      (((measurable_const.mul hη_meas).sub
        (Real.measurable_exp.comp hη_meas)).add measurable_const)
  have hg_meas : Measurable (fun x :
      (Matrix (RandomIdx exOnewayQ) (RandomIdx exOnewayQ) ℝ × (Fin 2 → ℝ)) ×
        (RandomIdx exOnewayQ → ℝ) ↦
      ENNReal.ofReal
        (expFamilyCondLik Real.exp (fun t ↦ -Real.log (Real.Gamma (t + 1))) id
            exOnewayPoisX exOnewayZ (fun i ↦ (exOnewayPoisY i : ℝ)) x.1.2 x.2 *
          multivariateGaussianPDFReal 0 x.1.1 (WithLp.toLp 2 x.2))) :=
    Measurable.ennreal_ofReal
      ((hlik_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul
        (measurable_multivariateGaussianPDFReal_joint_oneway.comp
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  have hG_meas : Measurable G := hg_meas.lintegral_prod_right'.lintegral_prod_right'
  rw [marginalConstExpFamily_def, exExpFamilyPrior_def]
  dsimp only
  rw [lintegral_map hG_meas measurable_blockDiagCov_exOnewayQ, exExpFamilyGammaMeasure_def]
  change (∫⁻ a, (G ∘ blockDiagCov exOnewayQ) a ∂_) = _
  rw [lintegral_withDensity_eq_lintegral_mul _
      (measurable_gammaPowerPrior _ _).ennreal_ofReal
      (hG_meas.comp measurable_blockDiagCov_exOnewayQ),
    marginalConstPoisson_def, marginalConstPoissonWithPrior_def]
  refine setLIntegral_congr_fun (measurableSet_posOrthant 1) fun τ hτ ↦ ?_
  have hπ_nn : 0 ≤ gammaPowerPrior (fun _ ↦ 2) (fun _ ↦ 1) τ :=
    (gammaPowerPrior_pos _ _ hτ).le
  dsimp only [Pi.mul_apply, Function.comp_apply, G]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun β ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun u ↦ ?_
  rw [← ENNReal.ofReal_mul hπ_nn, hlik_eq β u, mul_comm (gammaPowerPrior _ _ τ)]

/-- Posterior propriety $0 < c(y) < \infty$ for the one-way Poisson GLMM formulated in the
general exponential-family framework of Section 3.2 (`marginalConstExpFamily`). -/
theorem ex_expFamily_proper :
    IsProperPosterior
      (marginalConstExpFamily Real.exp (fun t ↦ -Real.log (Real.Gamma (t + 1))) id
        exOnewayPoisX exOnewayZ (fun i ↦ (exOnewayPoisY i : ℝ)) exExpFamilyPrior) := by
  rw [ex_expFamily_marginalConst_eq]
  exact ex_oneway_poisson_proper one_lt_two zero_lt_one

/-- Joint-hypothesis non-vacuity witness for Theorem 5 (`nece_expFamily_of_lt_top`): on the
one-way Poisson GLMM ($n = 6, p = 2, r = 1, q_1 = 2$) with proper positive-definite covariance
prior `exExpFamilyPrior`, Theorem 5 recovers $\mathrm{rank}(X) = 2$. -/
theorem ex_expFamily_nece_witness : exOnewayPoisX.rank = 2 := by
  have : IsProbabilityMeasure exExpFamilyPrior := isProbabilityMeasure_exExpFamilyPrior
  exact nece_expFamily_of_lt_top Real.measurable_exp measurable_id
    exOnewayPoisX exOnewayZ (fun i ↦ (exOnewayPoisY i : ℝ)) exExpFamilyPrior
    ae_posDef_exExpFamilyPrior ex_expFamily_proper.2

end NecessaryConditionWitnesses

end Papers.arxiv_2302_00665
