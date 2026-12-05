module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Horațiu Cheval, "Rates of asymptotic
   regularity of the Tikhonov-Mann iteration for families of mappings", arXiv:2304.11366,
   https://arxiv.org/abs/2304.11366. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QuantitativeRates.FamilyAsymptoticRegularity
public import Papers.arxiv_2304_11366.Defs

/-!
# General Rates of Asymptotic and $(T_n)$-Asymptotic Regularity

This module formalizes Subsections 3.1–3.2 (Proposition 3.4, Theorem 3.5 and its embedded Claim,
Lemma 3.6, Theorem 3.7, and Example 3.8) of Horațiu Cheval, *Rates of asymptotic regularity of the
Tikhonov-Mann iteration for families of mappings* (`arXiv:2304.11366`).

## Main declarations

- `Papers.arxiv_2304_11366.cauchyTModulusOfJP2`,
  `Papers.arxiv_2304_11366.condC6q_of_condJP2`: derivation of the Cauchy modulus $\chi_T$
  for $\sum_{n=0}^\infty d(T_{n+1} u_n, T_n u_n)$ under the step-size variation condition
  `\eqref{eq:jP2-consequence}`.
- `Papers.arxiv_2304_11366.combinedCauchyModulus`,
  `Papers.arxiv_2304_11366.isCauchyModulus_combinedStep`,
  `Papers.arxiv_2304_11366.generalARRate`,
  `Papers.arxiv_2304_11366.isRateOfAsymptoticRegularity_tikhonovMannSeq`: general rate of
  asymptotic regularity for the Tikhonov–Mann iteration.
- `Papers.arxiv_2304_11366.arToFamilyARRate`,
  `Papers.arxiv_2304_11366.isRateOfFamilyAsymptoticRegularity_of_isRateOfAsymptoticRegularity`:
  explicit rate translation from asymptotic regularity to $(T_n)$-asymptotic regularity.
- `Papers.arxiv_2304_11366.generalFamilyARRate`,
  `Papers.arxiv_2304_11366.isRateOfFamilyAsymptoticRegularity_tikhonovMannSeq`: general rate of
  $(T_n)$-asymptotic regularity.
- `Papers.arxiv_2304_11366.exampleQuadARRate`,
  `Papers.arxiv_2304_11366.exampleQuadFamilyARRate`,
  `Papers.arxiv_2304_11366.example_isRateOfAsymptoticRegularity`,
  `Papers.arxiv_2304_11366.example_isRateOfFamilyAsymptoticRegularity`: explicit quadratic
  rates for $\lambda_n = \lambda \in (0, 1)$, $\beta_n = 1 - \frac{1}{n+1}$, and
  $\gamma_n = 1 + \frac{1}{n+1}$.

## Source correspondence

- `main.tex`:
  - `\label{prop:cauchy-T-of-jP2-consequence}`: `cauchyTModulusOfJP2`, `condC6q_of_condJP2`.
  - `\label{thm:general-ar-rates}`, and Claim at line 599:
    `combinedCauchyModulus`, `isCauchyModulus_combinedStep`, `generalARRate`,
    `isRateOfAsymptoticRegularity_tikhonovMannSeq`.
  - `\label{lem:ar-to-Tn-ar}`: `arToFamilyARRate`,
    `isRateOfFamilyAsymptoticRegularity_of_isRateOfAsymptoticRegularity`.
  - `\label{thm:general-Tn-ar-rates}`: `generalFamilyARRate`,
    `isRateOfFamilyAsymptoticRegularity_tikhonovMannSeq`.
  - `\label{cor:example}`, `\label{cor:example-T-ar}`:
    `exampleQuadARRate`, `exampleQuadFamilyARRate`, `example_isRateOfAsymptoticRegularity`,
    `example_isRateOfFamilyAsymptoticRegularity`.

## Formalization Notes

- In `\label{thm:general-ar-rates}` (`main.tex:579`), the conclusion states that $(x_n)$ is
  "$(T_n)$-asymptotically regular" rather than "asymptotically regular"; the rate $\Sigma$ is the
  rate of asymptotic regularity (`d(x_n, x_{n+1}) → 0`), while $(T_n)$-asymptotic regularity is
  established in `\label{thm:general-Tn-ar-rates}`.
- In `\label{cor:example}` (`main.tex:786`), the proof sets $\psi_0(k) = \chi(3k+2) =
  24M(k+1) - 1$ instead of $\chi(3k+2) + 2 = 24M(k+1) + 1$; the exact stated formulas in
  `\label{cor:example}` ($144M^2(k+1)^2 - 6M(k+1)$ and
  $576M^2\lceil 1/\lambda\rceil^2(k+1)^2 - 12M\lceil 1/\lambda\rceil(k+1)$) hold unconditionally
  and are proved below.
-/

@[expose] public section

open Filter Finset Set
open scoped BigOperators

namespace Papers.arxiv_2304_11366

/-! ### 1. Sufficient Condition for $(\mathrm{C}6_q)$ (Proposition 3.4) -/

section CauchyTCondition

/-- Cauchy modulus $\chi_T(k) = \max\{N_\Gamma, \chi_\gamma(2M\Gamma(k + 1) - 1)\}$ defined in
Proposition 3.4. -/
def cauchyTModulusOfJP2 (M Gamma NGamma : ℕ) (chiGamma : ℕ → ℕ) (k : ℕ) : ℕ :=
  max NGamma (chiGamma (2 * M * Gamma * (k + 1) - 1))

/-- Definitional unfolding of `cauchyTModulusOfJP2`. -/
theorem cauchyTModulusOfJP2_def (M Gamma NGamma : ℕ) (chiGamma : ℕ → ℕ) (k : ℕ) :
    cauchyTModulusOfJP2 M Gamma NGamma chiGamma k =
      max NGamma (chiGamma (2 * M * Gamma * (k + 1) - 1)) := rfl

/-- **Proposition 3.4**: if $(\gamma_n)$ satisfies
$(\mathrm{C}7_q)$ with Cauchy modulus $\chi_\gamma$ and $(\mathrm{C}8_q)$ with parameters
$(\Gamma, N_\Gamma)$, and $(T_n)$ satisfies `\eqref{eq:jP2-consequence}` with respect to
$(\gamma_n)$, then $(T_n)$ satisfies $(\mathrm{C}6_q)$ with Cauchy modulus
`cauchyTModulusOfJP2 (tmBound x₀ u p) Gamma NGamma chiGamma`. -/
theorem condC6q_of_condJP2 {X : Type*} [MetricSpace X] (W : Metric.WHyperbolicSpace X)
    {T : ℕ → X → X} {lam beta gamma : ℕ → ℝ} {u x₀ p : X}
    {Gamma NGamma : ℕ} {chiGamma : ℕ → ℕ}
    (hT : ∀ n, LipschitzWith 1 (T n)) (hp : ∀ n, T n p = p)
    (hlam : ∀ n, lam n ∈ Icc (0 : ℝ) 1) (hbeta : ∀ n, beta n ∈ Icc (0 : ℝ) 1)
    (hC7 : CondC7q gamma chiGamma) (hC8 : CondC8q gamma Gamma NGamma)
    (hJP2 : CondJP2 T gamma) :
    CondC6q W T lam beta u x₀ (cauchyTModulusOfJP2 (tmBound x₀ u p) Gamma NGamma chiGamma) := by
  rw [condC6q_iff, QuantitativeRates.isSeriesCauchyModulus_iff_sum_Ioc fun _ ↦ dist_nonneg]
  intro k n hn j
  set M : ℕ := tmBound x₀ u p
  have hNGamma : NGamma ≤ n := (le_max_left _ _).trans hn
  have hchiGamma : chiGamma (2 * M * Gamma * (k + 1) - 1) ≤ n := (le_max_right _ _).trans hn
  have hGamma_pos : (0 : ℝ) < Gamma := Nat.cast_pos.2 hC8.1
  have hterm (i : ℕ) (hi : i ∈ Finset.Ioc n (n + j)) :
      dist (T (i + 1) (tikhonovMannAnchorSeq W T lam beta u x₀ i))
        (T i (tikhonovMannAnchorSeq W T lam beta u x₀ i)) ≤
        2 * (M : ℝ) * (Gamma : ℝ) * |gamma (i + 1) - gamma i| := by
    rw [Finset.mem_Ioc] at hi
    have hgamma_ge : 1 / (Gamma : ℝ) ≤ gamma i := hC8.2 i (by omega)
    have hgamma_pos_i : 0 < gamma i := lt_of_lt_of_le (by positivity) hgamma_ge
    have hinv_le : 1 / gamma i ≤ (Gamma : ℝ) := by
      rw [div_le_iff₀ hgamma_pos_i]
      have hmul := mul_le_mul_of_nonneg_left hgamma_ge hGamma_pos.le
      rwa [mul_one_div_cancel hGamma_pos.ne'] at hmul
    have hjp := hJP2 (tikhonovMannAnchorSeq W T lam beta u x₀ i) (i + 1) i
    have hTu := dist_tikhonovMannAnchorSeq_apply_le W u x₀ p hT hp hlam hbeta i
    rw [dist_comm] at hTu
    have habs_nonneg : 0 ≤ |gamma (i + 1) - gamma i| := abs_nonneg _
    have hdiv_le : |gamma (i + 1) - gamma i| / gamma i ≤
        (Gamma : ℝ) * |gamma (i + 1) - gamma i| := by
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right (by simpa [one_div] using hinv_le) habs_nonneg
    calc dist (T (i + 1) (tikhonovMannAnchorSeq W T lam beta u x₀ i))
          (T i (tikhonovMannAnchorSeq W T lam beta u x₀ i))
        ≤ |gamma (i + 1) - gamma i| / gamma i *
            dist (T i (tikhonovMannAnchorSeq W T lam beta u x₀ i))
              (tikhonovMannAnchorSeq W T lam beta u x₀ i) := hjp
      _ ≤ ((Gamma : ℝ) * |gamma (i + 1) - gamma i|) * (2 * (M : ℝ)) :=
            mul_le_mul hdiv_le hTu dist_nonneg (by positivity)
      _ = 2 * (M : ℝ) * (Gamma : ℝ) * |gamma (i + 1) - gamma i| := by ring
  have hsum_le :
      ∑ i ∈ Finset.Ioc n (n + j),
        dist (T (i + 1) (tikhonovMannAnchorSeq W T lam beta u x₀ i))
          (T i (tikhonovMannAnchorSeq W T lam beta u x₀ i)) ≤
        2 * (M : ℝ) * (Gamma : ℝ) *
          ∑ i ∈ Finset.Ioc n (n + j), |gamma (i + 1) - gamma i| := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  by_cases hM : M = 0
  · rw [hM] at hsum_le
    simp only [Nat.cast_zero, mul_zero, zero_mul] at hsum_le
    exact hsum_le.trans (by positivity)
  · have hM_pos : 0 < M := Nat.pos_of_ne_zero hM
    have hK_ge : 1 ≤ 2 * M * Gamma * (k + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hM_pos) hC8.1) (Nat.succ_pos k)
    have hK_cast :
        ((2 * M * Gamma * (k + 1) - 1 : ℕ) : ℝ) + 1 =
          2 * (M : ℝ) * (Gamma : ℝ) * ((k : ℝ) + 1) := by
      have hnat : 2 * M * Gamma * (k + 1) - 1 + 1 = 2 * M * Gamma * (k + 1) :=
        Nat.sub_add_cancel hK_ge
      exact_mod_cast hnat
    have hC7_bd :=
      (QuantitativeRates.isSeriesCauchyModulus_iff_sum_Ioc (fun _ ↦ abs_nonneg _) chiGamma).1
        hC7 (2 * M * Gamma * (k + 1) - 1) n hchiGamma j
    rw [hK_cast] at hC7_bd
    have hM_real : (0 : ℝ) < M := Nat.cast_pos.2 hM_pos
    have h2MG : 0 < 2 * (M : ℝ) * (Gamma : ℝ) := by positivity
    calc ∑ i ∈ Finset.Ioc n (n + j),
          dist (T (i + 1) (tikhonovMannAnchorSeq W T lam beta u x₀ i))
            (T i (tikhonovMannAnchorSeq W T lam beta u x₀ i))
        ≤ 2 * (M : ℝ) * (Gamma : ℝ) *
            ∑ i ∈ Finset.Ioc n (n + j), |gamma (i + 1) - gamma i| := hsum_le
      _ ≤ 2 * (M : ℝ) * (Gamma : ℝ) *
            (1 / (2 * (M : ℝ) * (Gamma : ℝ) * ((k : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hC7_bd h2MG.le
      _ = 1 / ((k : ℝ) + 1) := by
            have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
            field_simp [h2MG.ne', hk_ne]

end CauchyTCondition

/-! ### 2. General Rates of Asymptotic and $(T_n)$-Asymptotic Regularity (Theorems 3.5 & 3.7) -/

section GeneralRates

/-- Combined Cauchy modulus
$\chi(k) = \max\{\chi_T(2(k + 1) - 1), \chi_\lambda(8M(k + 1) - 1), \chi_\beta(8M(k + 1) - 1)\}$
defined in `\eqref{eq:dfn-cauchy-T-Lambda-Beta}`. -/
def combinedCauchyModulus (M : ℕ) (chiT chiLam chiBeta : ℕ → ℕ) (k : ℕ) : ℕ :=
  max (chiT (2 * (k + 1) - 1))
    (max (chiLam (8 * M * (k + 1) - 1)) (chiBeta (8 * M * (k + 1) - 1)))

/-- Definitional unfolding of `combinedCauchyModulus`. -/
theorem combinedCauchyModulus_def (M : ℕ) (chiT chiLam chiBeta : ℕ → ℕ) (k : ℕ) :
    combinedCauchyModulus M chiT chiLam chiBeta k =
      max (chiT (2 * (k + 1) - 1))
        (max (chiLam (8 * M * (k + 1) - 1)) (chiBeta (8 * M * (k + 1) - 1))) := rfl

/-- General rate of asymptotic regularity
$\Sigma(k) = \max\{\sigma(6M(k + 1)\psi_0(k) - 1), \chi(3k + 2) + 1\} + 1$
from Theorem 3.5. -/
def generalARRate (M : ℕ) (sigma chiT chiLam chiBeta psi₀ : ℕ → ℕ) (k : ℕ) : ℕ :=
  max (sigma (6 * M * (k + 1) * psi₀ k - 1))
    (combinedCauchyModulus M chiT chiLam chiBeta (3 * k + 2) + 1) + 1

/-- Definitional unfolding of `generalARRate`. -/
theorem generalARRate_def (M : ℕ) (sigma chiT chiLam chiBeta psi₀ : ℕ → ℕ) (k : ℕ) :
    generalARRate M sigma chiT chiLam chiBeta psi₀ k =
      max (sigma (6 * M * (k + 1) * psi₀ k - 1))
        (combinedCauchyModulus M chiT chiLam chiBeta (3 * k + 2) + 1) + 1 := rfl

/-- **Claim in Theorem 3.5** (`main.tex:599`): `combinedCauchyModulus` is a Cauchy modulus for the
partial sums of $c_n = d(T_{n+1} u_n, T_n u_n) + 2M(|\lambda_{n+1} - \lambda_n| +
|\beta_{n+1} - \beta_n|)$. -/
theorem isCauchyModulus_combinedStep {X : Type*} [MetricSpace X] (W : Metric.WHyperbolicSpace X)
    {T : ℕ → X → X} {lam beta : ℕ → ℝ} {u x₀ p : X}
    {chiT chiLam chiBeta : ℕ → ℕ}
    (hC2 : CondC2q beta chiBeta) (hC3 : CondC3q lam chiLam)
    (hC6 : CondC6q W T lam beta u x₀ chiT) :
    IsCauchyModulus
      (fun n ↦ ∑ i ∈ Finset.range (n + 1),
        (dist (T (i + 1) (tikhonovMannAnchorSeq W T lam beta u x₀ i))
          (T i (tikhonovMannAnchorSeq W T lam beta u x₀ i)) +
          2 * (tmBound x₀ u p : ℝ) * (|lam (i + 1) - lam i| + |beta (i + 1) - beta i|)))
      (combinedCauchyModulus (tmBound x₀ u p) chiT chiLam chiBeta) := by
  set M : ℕ := tmBound x₀ u p
  have hc_nonneg (i : ℕ) :
      0 ≤ dist (T (i + 1) (tikhonovMannAnchorSeq W T lam beta u x₀ i))
            (T i (tikhonovMannAnchorSeq W T lam beta u x₀ i)) +
          2 * (M : ℝ) * (|lam (i + 1) - lam i| + |beta (i + 1) - beta i|) := by
    have hd : 0 ≤ dist (T (i + 1) (tikhonovMannAnchorSeq W T lam beta u x₀ i))
        (T i (tikhonovMannAnchorSeq W T lam beta u x₀ i)) := dist_nonneg
    have ha : 0 ≤ |lam (i + 1) - lam i| + |beta (i + 1) - beta i| :=
      add_nonneg (abs_nonneg _) (abs_nonneg _)
    positivity
  rw [← isSeriesCauchyModulus_def, QuantitativeRates.isSeriesCauchyModulus_iff_sum_Ioc hc_nonneg]
  intro k n hn j
  have hchiT : chiT (2 * (k + 1) - 1) ≤ n := (le_max_left _ _).trans hn
  have hchiLam : chiLam (8 * M * (k + 1) - 1) ≤ n :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hchiBeta : chiBeta (8 * M * (k + 1) - 1) ≤ n :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hT_bd :=
    (QuantitativeRates.isSeriesCauchyModulus_iff_sum_Ioc (fun _ ↦ dist_nonneg) chiT).1
      hC6 (2 * (k + 1) - 1) n hchiT j
  have hT_cast : ((2 * (k + 1) - 1 : ℕ) : ℝ) + 1 = 2 * ((k : ℝ) + 1) := by
    have hnat : 2 * (k + 1) - 1 + 1 = 2 * (k + 1) := Nat.sub_add_cancel (by omega)
    exact_mod_cast hnat
  rw [hT_cast] at hT_bd
  have hsplit :
      ∑ i ∈ Finset.Ioc n (n + j),
        (dist (T (i + 1) (tikhonovMannAnchorSeq W T lam beta u x₀ i))
          (T i (tikhonovMannAnchorSeq W T lam beta u x₀ i)) +
          2 * (M : ℝ) * (|lam (i + 1) - lam i| + |beta (i + 1) - beta i|)) =
        (∑ i ∈ Finset.Ioc n (n + j),
          dist (T (i + 1) (tikhonovMannAnchorSeq W T lam beta u x₀ i))
            (T i (tikhonovMannAnchorSeq W T lam beta u x₀ i))) +
          2 * (M : ℝ) *
            ((∑ i ∈ Finset.Ioc n (n + j), |lam (i + 1) - lam i|) +
              ∑ i ∈ Finset.Ioc n (n + j), |beta (i + 1) - beta i|) := by
    rw [Finset.sum_add_distrib]
    congr 1
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
  rw [hsplit]
  by_cases hM : M = 0
  · rw [hM]
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    exact hT_bd.trans (one_div_le_one_div_of_le hk_pos (by linarith))
  · have hM_pos : 0 < M := Nat.pos_of_ne_zero hM
    have h8_ge : 1 ≤ 8 * M * (k + 1) :=
      Nat.mul_pos (Nat.mul_pos (by omega) hM_pos) (Nat.succ_pos k)
    have h8_cast : ((8 * M * (k + 1) - 1 : ℕ) : ℝ) + 1 = 8 * (M : ℝ) * ((k : ℝ) + 1) := by
      have hnat : 8 * M * (k + 1) - 1 + 1 = 8 * M * (k + 1) := Nat.sub_add_cancel h8_ge
      exact_mod_cast hnat
    have hLam_bd :=
      (QuantitativeRates.isSeriesCauchyModulus_iff_sum_Ioc (fun _ ↦ abs_nonneg _) chiLam).1
        hC3 (8 * M * (k + 1) - 1) n hchiLam j
    have hBeta_bd :=
      (QuantitativeRates.isSeriesCauchyModulus_iff_sum_Ioc (fun _ ↦ abs_nonneg _) chiBeta).1
        hC2 (8 * M * (k + 1) - 1) n hchiBeta j
    rw [h8_cast] at hLam_bd hBeta_bd
    have hM_real : (0 : ℝ) < M := Nat.cast_pos.2 hM_pos
    have hk_real : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have halg :
        1 / (2 * ((k : ℝ) + 1)) +
          2 * (M : ℝ) * (1 / (8 * (M : ℝ) * ((k : ℝ) + 1)) + 1 / (8 * (M : ℝ) * ((k : ℝ) + 1))) =
            1 / ((k : ℝ) + 1) := by
      field_simp [hM_real.ne', hk_real.ne']
      ring
    nlinarith

/-- **Theorem 3.5**: under conditions $(\mathrm{C}1_q)$,
$(\mathrm{C}2_q)$, $(\mathrm{C}3_q)$, and $(\mathrm{C}6_q)$, together with a positive lower-bound
witness $\psi_0 : \mathbb{N} \to \mathbb{N}^*$ satisfying
$\frac{1}{\psi_0(k)} \le \prod_{n=0}^{\chi(3k+2)} \beta_{n+1}$, the Tikhonov–Mann sequence
$(x_n)$ is asymptotically regular with rate `generalARRate`. -/
theorem isRateOfAsymptoticRegularity_tikhonovMannSeq {X : Type*} [MetricSpace X]
    (W : Metric.WHyperbolicSpace X) {T : ℕ → X → X} {lam beta : ℕ → ℝ} {u x₀ p : X}
    {sigma chiT chiLam chiBeta psi₀ : ℕ → ℕ}
    (hT : ∀ n, LipschitzWith 1 (T n)) (hp : ∀ n, T n p = p)
    (hlam : ∀ n, lam n ∈ Icc (0 : ℝ) 1) (hbeta : ∀ n, beta n ∈ Icc (0 : ℝ) 1)
    (hC1 : CondC1q beta sigma) (hC2 : CondC2q beta chiBeta)
    (hC3 : CondC3q lam chiLam) (hC6 : CondC6q W T lam beta u x₀ chiT)
    (hpsi₀_pos : ∀ k, 0 < psi₀ k)
    (hpsi₀ : ∀ k,
      1 / (psi₀ k : ℝ) ≤
        ∏ n ∈ Finset.range (combinedCauchyModulus (tmBound x₀ u p) chiT chiLam chiBeta
          (3 * k + 2) + 1), beta (n + 1)) :
    IsRateOfAsymptoticRegularity (tikhonovMannSeq W T lam beta u x₀)
      (generalARRate (tmBound x₀ u p) sigma chiT chiLam chiBeta psi₀) := by
  set M : ℕ := tmBound x₀ u p
  have hxu := QuantitativeRates.isRateOfConvergence_zero_of_rec_prod
    (s := fun n ↦ dist (tikhonovMannSeq W T lam beta u x₀ n)
      (tikhonovMannSeq W T lam beta u x₀ (n + 1)))
    (c := fun n ↦ dist (T (n + 1) (tikhonovMannAnchorSeq W T lam beta u x₀ n))
      (T n (tikhonovMannAnchorSeq W T lam beta u x₀ n)) +
      2 * (M : ℝ) * (|lam (n + 1) - lam n| + |beta (n + 1) - beta n|))
    (b := fun n ↦ beta (n + 1))
    (L := 2 * M)
    (σ := sigma)
    (χ := combinedCauchyModulus M chiT chiLam chiBeta)
    (ψ₀ := psi₀)
    (fun _ ↦ dist_nonneg)
    (fun n ↦ by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        dist_tikhonovMannSeq_succ_le_two_mul_tmBound W u x₀ p hT hp hlam hbeta n)
    (fun n ↦ by
      have hd : 0 ≤ dist (T (n + 1) (tikhonovMannAnchorSeq W T lam beta u x₀ n))
          (T n (tikhonovMannAnchorSeq W T lam beta u x₀ n)) := dist_nonneg
      have ha : 0 ≤ |lam (n + 1) - lam n| + |beta (n + 1) - beta n| :=
        add_nonneg (abs_nonneg _) (abs_nonneg _)
      positivity)
    (fun n ↦ hbeta (n + 1))
    (fun n ↦ by
      have h := dist_tikhonovMannSeq_succ_succ_le W u x₀ p hT hp hlam hbeta n
      rw [dist_comm (tikhonovMannSeq W T lam beta u x₀ (n + 2))
          (tikhonovMannSeq W T lam beta u x₀ (n + 1)),
        dist_comm (tikhonovMannSeq W T lam beta u x₀ (n + 1))
          (tikhonovMannSeq W T lam beta u x₀ n), add_assoc] at h
      simpa only [M] using h)
    (isCauchyModulus_combinedStep W (p := p) hC2 hC3 hC6)
    hC1 hpsi₀_pos hpsi₀
  have hrate_eq :
      (fun k ↦ max (sigma (3 * (2 * M) * (k + 1) * psi₀ k - 1))
        (combinedCauchyModulus M chiT chiLam chiBeta (3 * k + 2) + 1) + 1) =
        generalARRate M sigma chiT chiLam chiBeta psi₀ := by
    ext k
    simp only [generalARRate]
    have h6M : 3 * (2 * M) = 6 * M := by omega
    rw [h6M]
  rw [isRateOfAsymptoticRegularity_def]
  rwa [hrate_eq] at hxu

/-! ### 3. Translation to $(T_n)$-Asymptotic Regularity (Lemma 3.6 & Theorem 3.7) -/

/-- Rate translation
$\widetilde{\varphi}(k) =
\max\{N_\Lambda, \varphi(2\Lambda(k + 1) - 1), \eta(4M\Lambda(k + 1) - 1)\}$
defined in Lemma 3.6. -/
def arToFamilyARRate (M Lambda NLambda : ℕ) (phi eta : ℕ → ℕ) (k : ℕ) : ℕ :=
  max NLambda (max (phi (2 * Lambda * (k + 1) - 1)) (eta (4 * M * Lambda * (k + 1) - 1)))

/-- Definitional unfolding of `arToFamilyARRate`. -/
theorem arToFamilyARRate_def (M Lambda NLambda : ℕ) (phi eta : ℕ → ℕ) (k : ℕ) :
    arToFamilyARRate M Lambda NLambda phi eta k =
      max NLambda
        (max (phi (2 * Lambda * (k + 1) - 1)) (eta (4 * M * Lambda * (k + 1) - 1))) := rfl

/-- **Lemma 3.6**: if $\varphi$ is a rate of asymptotic regularity for
$(x_n)$ and conditions $(\mathrm{C}4_q)$ and $(\mathrm{C}5_q)$ hold, then `arToFamilyARRate`
is a rate of $(T_n)$-asymptotic regularity for $(x_n)$. -/
theorem isRateOfFamilyAsymptoticRegularity_of_isRateOfAsymptoticRegularity {X : Type*}
    [MetricSpace X] (W : Metric.WHyperbolicSpace X) {T : ℕ → X → X} {lam beta : ℕ → ℝ}
    {u x₀ p : X} {Lambda NLambda : ℕ} {phi eta : ℕ → ℕ}
    (hT : ∀ n, LipschitzWith 1 (T n)) (hp : ∀ n, T n p = p)
    (hlam : ∀ n, lam n ∈ Icc (0 : ℝ) 1) (hbeta : ∀ n, beta n ∈ Icc (0 : ℝ) 1)
    (hphi : IsRateOfAsymptoticRegularity (tikhonovMannSeq W T lam beta u x₀) phi)
    (hC4 : CondC4q beta eta) (hC5 : CondC5q lam Lambda NLambda) :
    QuantitativeRates.IsRateOfFamilyAsymptoticRegularity T (tikhonovMannSeq W T lam beta u x₀)
      (arToFamilyARRate (tmBound x₀ u p) Lambda NLambda phi eta) := by
  set M : ℕ := tmBound x₀ u p
  rw [QuantitativeRates.isRateOfFamilyAsymptoticRegularity_iff_le]
  intro k n hn
  have hN : NLambda ≤ n := (le_max_left _ _).trans hn
  have hphi_n : phi (2 * Lambda * (k + 1) - 1) ≤ n :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have heta_n : eta (4 * M * Lambda * (k + 1) - 1) ≤ n :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hLambda_pos : (0 : ℝ) < Lambda := Nat.cast_pos.2 hC5.1
  have hlam_ge : 1 / (Lambda : ℝ) ≤ lam n := hC5.2 n hN
  have hlam_pos : 0 < lam n := lt_of_lt_of_le (by positivity) hlam_ge
  have hinv_lam : 1 / lam n ≤ (Lambda : ℝ) := by
    rw [div_le_iff₀ hlam_pos]
    have hmul := mul_le_mul_of_nonneg_left hlam_ge hLambda_pos.le
    rwa [mul_one_div_cancel hLambda_pos.ne'] at hmul
  have h2L_ge : 1 ≤ 2 * Lambda * (k + 1) :=
    Nat.mul_pos (Nat.mul_pos (by omega) hC5.1) (Nat.succ_pos k)
  have h2L_cast : ((2 * Lambda * (k + 1) - 1 : ℕ) : ℝ) + 1 = 2 * (Lambda : ℝ) * ((k : ℝ) + 1) := by
    have hnat : 2 * Lambda * (k + 1) - 1 + 1 = 2 * Lambda * (k + 1) := Nat.sub_add_cancel h2L_ge
    exact_mod_cast hnat
  have hstep_bd :=
    (isRateOfAsymptoticRegularity_iff.1 hphi) (2 * Lambda * (k + 1) - 1) n hphi_n
  rw [h2L_cast] at hstep_bd
  have hrec := mul_dist_tikhonovMannSeq_apply_self_le W u x₀ p hT hp hlam hbeta n
  have hdist_le :
      dist (tikhonovMannSeq W T lam beta u x₀ n) (T n (tikhonovMannSeq W T lam beta u x₀ n)) ≤
        (Lambda : ℝ) *
          (dist (tikhonovMannSeq W T lam beta u x₀ n)
              (tikhonovMannSeq W T lam beta u x₀ (n + 1)) +
            2 * (M : ℝ) * (1 - beta n)) := by
    have hdiv :
        dist (tikhonovMannSeq W T lam beta u x₀ n) (T n (tikhonovMannSeq W T lam beta u x₀ n)) ≤
          (1 / lam n) *
            (dist (tikhonovMannSeq W T lam beta u x₀ n)
                (tikhonovMannSeq W T lam beta u x₀ (n + 1)) +
              2 * (M : ℝ) * (1 - beta n)) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hlam_pos, mul_comm]
      exact hrec
    have hrhs_nonneg :
        0 ≤ dist (tikhonovMannSeq W T lam beta u x₀ n)
              (tikhonovMannSeq W T lam beta u x₀ (n + 1)) +
          2 * (M : ℝ) * (1 - beta n) := by
      have hd : 0 ≤ dist (tikhonovMannSeq W T lam beta u x₀ n)
          (tikhonovMannSeq W T lam beta u x₀ (n + 1)) := dist_nonneg
      have hb : 0 ≤ 1 - beta n := sub_nonneg.2 (hbeta n).2
      positivity
    exact hdiv.trans (mul_le_mul_of_nonneg_right hinv_lam hrhs_nonneg)
  have hk_real : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  by_cases hM : M = 0
  · rw [hM] at hdist_le
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at hdist_le
    calc dist (tikhonovMannSeq W T lam beta u x₀ n) (T n (tikhonovMannSeq W T lam beta u x₀ n))
        ≤ (Lambda : ℝ) *
            dist (tikhonovMannSeq W T lam beta u x₀ n)
              (tikhonovMannSeq W T lam beta u x₀ (n + 1)) :=
          hdist_le
      _ ≤ (Lambda : ℝ) * (1 / (2 * (Lambda : ℝ) * ((k : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hstep_bd hLambda_pos.le
      _ ≤ 1 / ((k : ℝ) + 1) := by
          have h2eq : (Lambda : ℝ) * (1 / (2 * (Lambda : ℝ) * ((k : ℝ) + 1))) =
              1 / (2 * ((k : ℝ) + 1)) := by
            field_simp [hLambda_pos.ne', hk_real.ne']
          rw [h2eq]
          exact one_div_le_one_div_of_le hk_real (by linarith)
  · have hM_pos : 0 < M := Nat.pos_of_ne_zero hM
    have h4_ge : 1 ≤ 4 * M * Lambda * (k + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hM_pos) hC5.1) (Nat.succ_pos k)
    have h4_cast :
        ((4 * M * Lambda * (k + 1) - 1 : ℕ) : ℝ) + 1 =
          4 * (M : ℝ) * (Lambda : ℝ) * ((k : ℝ) + 1) := by
      have hnat : 4 * M * Lambda * (k + 1) - 1 + 1 = 4 * M * Lambda * (k + 1) :=
        Nat.sub_add_cancel h4_ge
      exact_mod_cast hnat
    have hbeta_bd :=
      one_sub_le_of_condC4q hC4 (fun m ↦ (hbeta m).2) heta_n
    rw [h4_cast] at hbeta_bd
    have hM_real : (0 : ℝ) < M := Nat.cast_pos.2 hM_pos
    have halg :
        (Lambda : ℝ) *
            (1 / (2 * (Lambda : ℝ) * ((k : ℝ) + 1)) +
              2 * (M : ℝ) * (1 / (4 * (M : ℝ) * (Lambda : ℝ) * ((k : ℝ) + 1)))) =
          1 / ((k : ℝ) + 1) := by
      field_simp [hLambda_pos.ne', hM_real.ne', hk_real.ne']
      ring
    nlinarith

/-- General rate of $(T_n)$-asymptotic regularity
$\widetilde{\Sigma}(k) = \max\{N_\Lambda, \Sigma(2\Lambda(k + 1) - 1), \eta(4M\Lambda(k + 1) - 1)\}$
defined in Theorem 3.7. -/
def generalFamilyARRate (M Lambda NLambda : ℕ)
    (sigma chiT chiLam chiBeta eta psi₀ : ℕ → ℕ) (k : ℕ) : ℕ :=
  arToFamilyARRate M Lambda NLambda (generalARRate M sigma chiT chiLam chiBeta psi₀) eta k

/-- Definitional unfolding of `generalFamilyARRate`. -/
theorem generalFamilyARRate_def (M Lambda NLambda : ℕ)
    (sigma chiT chiLam chiBeta eta psi₀ : ℕ → ℕ) (k : ℕ) :
    generalFamilyARRate M Lambda NLambda sigma chiT chiLam chiBeta eta psi₀ k =
      arToFamilyARRate M Lambda NLambda
        (generalARRate M sigma chiT chiLam chiBeta psi₀) eta k := rfl

/-- **Theorem 3.7**: under $(\mathrm{C}1_q)$–$(\mathrm{C}6_q)$
and the lower-bound witness $\psi_0$, $(x_n)$ is $(T_n)$-asymptotically regular with rate
`generalFamilyARRate`. -/
theorem isRateOfFamilyAsymptoticRegularity_tikhonovMannSeq {X : Type*} [MetricSpace X]
    (W : Metric.WHyperbolicSpace X) {T : ℕ → X → X} {lam beta : ℕ → ℝ} {u x₀ p : X}
    {Lambda NLambda : ℕ} {sigma chiT chiLam chiBeta eta psi₀ : ℕ → ℕ}
    (hT : ∀ n, LipschitzWith 1 (T n)) (hp : ∀ n, T n p = p)
    (hlam : ∀ n, lam n ∈ Icc (0 : ℝ) 1) (hbeta : ∀ n, beta n ∈ Icc (0 : ℝ) 1)
    (hC1 : CondC1q beta sigma) (hC2 : CondC2q beta chiBeta)
    (hC3 : CondC3q lam chiLam) (hC4 : CondC4q beta eta)
    (hC5 : CondC5q lam Lambda NLambda) (hC6 : CondC6q W T lam beta u x₀ chiT)
    (hpsi₀_pos : ∀ k, 0 < psi₀ k)
    (hpsi₀ : ∀ k,
      1 / (psi₀ k : ℝ) ≤
        ∏ n ∈ Finset.range (combinedCauchyModulus (tmBound x₀ u p) chiT chiLam chiBeta
          (3 * k + 2) + 1), beta (n + 1)) :
    QuantitativeRates.IsRateOfFamilyAsymptoticRegularity T (tikhonovMannSeq W T lam beta u x₀)
      (generalFamilyARRate (tmBound x₀ u p) Lambda NLambda sigma chiT chiLam chiBeta eta psi₀) :=
  isRateOfFamilyAsymptoticRegularity_of_isRateOfAsymptoticRegularity W hT hp hlam hbeta
    (isRateOfAsymptoticRegularity_tikhonovMannSeq W hT hp hlam hbeta hC1 hC2 hC3 hC6
      hpsi₀_pos hpsi₀)
    hC4 hC5

/-! ### 4. Quadratic Rates for Concrete Parameter Choices (Example 3.8) -/

/-- The quadratic rate of asymptotic regularity $k \mapsto 144 M^2 (k + 1)^2 - 6 M (k + 1)$ from
Example 3.8.(i). -/
def exampleQuadARRate (M k : ℕ) : ℕ :=
  144 * M ^ 2 * (k + 1) ^ 2 - 6 * M * (k + 1)

/-- Definitional unfolding of `exampleQuadARRate`. -/
theorem exampleQuadARRate_def (M k : ℕ) :
    exampleQuadARRate M k = 144 * M ^ 2 * (k + 1) ^ 2 - 6 * M * (k + 1) := rfl

/-- The quadratic rate of $(T_n)$-asymptotic regularity
$k \mapsto 576 M^2 \Lambda^2 (k + 1)^2 - 12 M \Lambda (k + 1)$ from Example 3.8.(ii). -/
def exampleQuadFamilyARRate (M Lambda k : ℕ) : ℕ :=
  576 * M ^ 2 * Lambda ^ 2 * (k + 1) ^ 2 - 12 * M * Lambda * (k + 1)

/-- Definitional unfolding of `exampleQuadFamilyARRate`. -/
theorem exampleQuadFamilyARRate_def (M Lambda k : ℕ) :
    exampleQuadFamilyARRate M Lambda k =
      576 * M ^ 2 * Lambda ^ 2 * (k + 1) ^ 2 - 12 * M * Lambda * (k + 1) := rfl

private lemma example_beta_mem (n : ℕ) :
    (1 - 1 / ((n : ℝ) + 1)) ∈ Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [sub_nonneg]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  · rw [sub_le_self_iff]
    positivity

private lemma example_beta_prod (n : ℕ) :
    ∏ i ∈ Finset.range (n + 1), (1 - 1 / (((i + 1 : ℕ) : ℝ) + 1)) = 1 / ((n : ℝ) + 2) := by
  induction n with
  | zero => simp; norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have h1 : (n : ℝ) + 2 ≠ 0 := by positivity
    have h2 : ((n + 1 : ℕ) : ℝ) + 2 ≠ 0 := by positivity
    have hfac : 1 - 1 / (((n + 1 + 1 : ℕ) : ℝ) + 1) =
        ((n : ℝ) + 2) / (((n + 1 : ℕ) : ℝ) + 2) := by
      push_cast
      field_simp [h2]
      ring
    rw [hfac]
    field_simp [h1, h2]

private lemma example_beta_var_sum (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1),
      |(1 - 1 / (((i + 1 : ℕ) : ℝ) + 1)) - (1 - 1 / ((i : ℝ) + 1))| =
      1 - 1 / ((n : ℝ) + 2) := by
  induction n with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add]
    norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : (n : ℝ) + 2 ≠ 0 := by positivity
    have h2 : ((n + 1 : ℕ) : ℝ) + 2 ≠ 0 := by positivity
    have hdiff_nonneg :
        0 ≤ (1 - 1 / (((n + 1 + 1 : ℕ) : ℝ) + 1)) - (1 - 1 / (((n + 1 : ℕ) : ℝ) + 1)) := by
      have ha : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
      have hb : ((n + 1 : ℕ) : ℝ) + 1 ≤ ((n + 1 + 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega)
      have hdiv := one_div_le_one_div_of_le ha hb
      linarith
    rw [abs_of_nonneg hdiff_nonneg]
    push_cast
    field_simp [h1, h2]
    ring

private lemma example_gamma_var_sum (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1),
      |(1 + 1 / (((i + 1 : ℕ) : ℝ) + 1)) - (1 + 1 / ((i : ℝ) + 1))| =
      1 - 1 / ((n : ℝ) + 2) := by
  have hterm (i : ℕ) :
      |(1 + 1 / (((i + 1 : ℕ) : ℝ) + 1)) - (1 + 1 / ((i : ℝ) + 1))| =
        |(1 - 1 / (((i + 1 : ℕ) : ℝ) + 1)) - (1 - 1 / ((i : ℝ) + 1))| := by
    rw [← abs_neg]
    congr 1
    ring
  simp_rw [hterm]
  exact example_beta_var_sum n

private lemma example_condC1q :
    CondC1q (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1)) id := by
  rw [condC1q_iff, QuantitativeRates.isRateOfConvergence_nonneg_zero_iff
    fun n ↦ Finset.prod_nonneg fun i _ ↦ (example_beta_mem (i + 1)).1]
  intro k n hn
  change k ≤ n at hn
  rw [example_beta_prod]
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hle : (k : ℝ) + 1 ≤ (n : ℝ) + 2 := by exact_mod_cast (by omega : k + 1 ≤ n + 2)
  exact one_div_le_one_div_of_le hk_pos hle

private lemma example_condC2q :
    CondC2q (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1)) id := by
  rw [condC2q_iff, QuantitativeRates.isSeriesCauchyModulus_iff_sum_Ioc fun _ ↦ abs_nonneg _]
  intro k n hn j
  change k ≤ n at hn
  have hIco : Finset.Ioc n (n + j) = Finset.Ico (n + 1) (n + j + 1) := by
    ext i; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
  have hsplit :
      (∑ i ∈ Finset.range (n + 1),
        |(1 - 1 / (((i + 1 : ℕ) : ℝ) + 1)) - (1 - 1 / ((i : ℝ) + 1))|) +
        ∑ i ∈ Finset.Ioc n (n + j),
          |(1 - 1 / (((i + 1 : ℕ) : ℝ) + 1)) - (1 - 1 / ((i : ℝ) + 1))| =
        ∑ i ∈ Finset.range (n + j + 1),
          |(1 - 1 / (((i + 1 : ℕ) : ℝ) + 1)) - (1 - 1 / ((i : ℝ) + 1))| := by
    rw [hIco, Finset.range_eq_Ico, Finset.range_eq_Ico]
    exact Finset.sum_Ico_consecutive _ (Nat.zero_le _) (by omega)
  rw [example_beta_var_sum n, example_beta_var_sum (n + j)] at hsplit
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hle : (k : ℝ) + 1 ≤ (n : ℝ) + 2 := by exact_mod_cast (by omega : k + 1 ≤ n + 2)
  have h1 : 1 / ((n : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) := one_div_le_one_div_of_le hk_pos hle
  have h2 : (0 : ℝ) ≤ 1 / ((n + j : ℕ) + 2 : ℝ) := by positivity
  linarith

private lemma example_condC4q :
    CondC4q (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1)) id := by
  rw [condC4q_iff, isRateOfConvergence_iff]
  intro k n hn
  change k ≤ n at hn
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (example_beta_mem n).2),
    sub_sub_cancel]
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hle : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
  exact one_div_le_one_div_of_le hk_pos hle

private lemma example_condC7q :
    CondC7q (fun n : ℕ ↦ 1 + 1 / ((n : ℝ) + 1)) id := by
  rw [condC7q_iff, QuantitativeRates.isSeriesCauchyModulus_iff_sum_Ioc fun _ ↦ abs_nonneg _]
  intro k n hn j
  change k ≤ n at hn
  have hIco : Finset.Ioc n (n + j) = Finset.Ico (n + 1) (n + j + 1) := by
    ext i; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
  have hsplit :
      (∑ i ∈ Finset.range (n + 1),
        |(1 + 1 / (((i + 1 : ℕ) : ℝ) + 1)) - (1 + 1 / ((i : ℝ) + 1))|) +
        ∑ i ∈ Finset.Ioc n (n + j),
          |(1 + 1 / (((i + 1 : ℕ) : ℝ) + 1)) - (1 + 1 / ((i : ℝ) + 1))| =
        ∑ i ∈ Finset.range (n + j + 1),
          |(1 + 1 / (((i + 1 : ℕ) : ℝ) + 1)) - (1 + 1 / ((i : ℝ) + 1))| := by
    rw [hIco, Finset.range_eq_Ico, Finset.range_eq_Ico]
    exact Finset.sum_Ico_consecutive _ (Nat.zero_le _) (by omega)
  rw [example_gamma_var_sum n, example_gamma_var_sum (n + j)] at hsplit
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hle : (k : ℝ) + 1 ≤ (n : ℝ) + 2 := by exact_mod_cast (by omega : k + 1 ≤ n + 2)
  have h1 : 1 / ((n : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) := one_div_le_one_div_of_le hk_pos hle
  have h2 : (0 : ℝ) ≤ 1 / ((n + j : ℕ) + 2 : ℝ) := by positivity
  linarith

private lemma example_condC8q :
    CondC8q (fun n : ℕ ↦ 1 + 1 / ((n : ℝ) + 1)) 1 0 := by
  refine ⟨zero_lt_one, fun n _ ↦ ?_⟩
  simp only [Nat.cast_one, div_one, le_add_iff_nonneg_right]
  positivity

private lemma example_condC3q (lam : ℝ) :
    CondC3q (fun _ : ℕ ↦ lam) (fun _ ↦ 0) := by
  rw [condC3q_iff, QuantitativeRates.isSeriesCauchyModulus_iff_sum_Ioc fun _ ↦ abs_nonneg _]
  intro k n _ j
  simp only [sub_self, abs_zero, Finset.sum_const_zero]
  positivity

private lemma example_condC5q {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    CondC5q (fun _ : ℕ ↦ lam) ⌈1 / lam⌉₊ 0 := by
  have hpos : 0 < 1 / lam := div_pos zero_lt_one hlam.1
  have hceil_pos : 0 < ⌈1 / lam⌉₊ := Nat.ceil_pos.2 hpos
  refine ⟨hceil_pos, fun _ _ ↦ ?_⟩
  have hceil_real : (0 : ℝ) < ⌈1 / lam⌉₊ := Nat.cast_pos.2 hceil_pos
  rw [div_le_iff₀ hceil_real]
  have hle := Nat.le_ceil (1 / lam)
  have hmul := mul_le_mul_of_nonneg_left hle hlam.1.le
  rw [mul_one_div_cancel hlam.1.ne'] at hmul
  linarith

/-- **Example 3.8.(i)**: for $\lambda_n = \lambda \in (0, 1)$,
$\beta_n = 1 - \frac{1}{n+1}$, $\gamma_n = 1 + \frac{1}{n+1}$, and $(T_n)$ satisfying
`\eqref{eq:jP2-consequence}`, the Tikhonov–Mann sequence $(x_n)$ is asymptotically regular with
rate `exampleQuadARRate M` ($k \mapsto 144 M^2 (k + 1)^2 - 6 M (k + 1)$). -/
theorem example_isRateOfAsymptoticRegularity {X : Type*} [MetricSpace X]
    (W : Metric.WHyperbolicSpace X) {T : ℕ → X → X} {lam : ℝ} {u x₀ p : X}
    (hT : ∀ n, LipschitzWith 1 (T n)) (hp : ∀ n, T n p = p)
    (hlam : lam ∈ Ioo (0 : ℝ) 1)
    (hJP2 : CondJP2 T (fun n : ℕ ↦ 1 + 1 / ((n : ℝ) + 1))) :
    IsRateOfAsymptoticRegularity
      (tikhonovMannSeq W T (fun _ ↦ lam) (fun n ↦ 1 - 1 / ((n : ℝ) + 1)) u x₀)
      (exampleQuadARRate (tmBound x₀ u p)) := by
  set M : ℕ := tmBound x₀ u p
  have hlam_mem : ∀ _ : ℕ, lam ∈ Icc (0 : ℝ) 1 := fun _ ↦ Ioo_subset_Icc_self hlam
  have hC6 := condC6q_of_condJP2 W (u := u) (x₀ := x₀) (p := p) hT hp hlam_mem example_beta_mem
    example_condC7q example_condC8q hJP2
  by_cases hM : M = 0
  · rw [isRateOfAsymptoticRegularity_iff]
    intro k n _
    have hbd :=
      dist_tikhonovMannSeq_succ_le_two_mul_tmBound W u x₀ p hT hp hlam_mem example_beta_mem n
    change dist _ _ ≤ 2 * (M : ℝ) at hbd
    rw [hM] at hbd
    simp only [Nat.cast_zero, mul_zero] at hbd
    exact hbd.trans (by positivity)
  · have hM_pos : 0 < M := Nat.pos_of_ne_zero hM
    have hM_real : (0 : ℝ) < M := Nat.cast_pos.2 hM_pos
    let s : ℕ → ℝ := fun n ↦
      dist (tikhonovMannSeq W T (fun _ ↦ lam) (fun m ↦ 1 - 1 / ((m : ℝ) + 1)) u x₀ n)
        (tikhonovMannSeq W T (fun _ ↦ lam) (fun m ↦ 1 - 1 / ((m : ℝ) + 1)) u x₀ (n + 1))
    let c : ℕ → ℝ := fun n ↦
      dist (T (n + 1) (tikhonovMannAnchorSeq W T (fun _ ↦ lam)
        (fun m ↦ 1 - 1 / ((m : ℝ) + 1)) u x₀ n))
        (T n (tikhonovMannAnchorSeq W T (fun _ ↦ lam)
          (fun m ↦ 1 - 1 / ((m : ℝ) + 1)) u x₀ n)) +
        2 * (M : ℝ) *
          (|lam - lam| +
            |(1 - 1 / (((n + 1 : ℕ) : ℝ) + 1)) - (1 - 1 / ((n : ℝ) + 1))|)
    have hs_le_2M (n : ℕ) : s n ≤ 2 * (M : ℝ) := by
      simpa only [s, M, Nat.cast_mul, Nat.cast_ofNat] using
        dist_tikhonovMannSeq_succ_le_two_mul_tmBound W u x₀ p hT hp hlam_mem example_beta_mem n
    have hrec_step (i : ℕ) :
        s (i + 1) ≤ (((i : ℝ) + 1) / ((i : ℝ) + 2)) * s i + c i := by
      have h := dist_tikhonovMannSeq_succ_succ_le W u x₀ p hT hp hlam_mem example_beta_mem i
      rw [dist_comm (tikhonovMannSeq W T (fun _ ↦ lam) _ u x₀ (i + 2))
          (tikhonovMannSeq W T (fun _ ↦ lam) _ u x₀ (i + 1)),
        dist_comm (tikhonovMannSeq W T (fun _ ↦ lam) _ u x₀ (i + 1))
          (tikhonovMannSeq W T (fun _ ↦ lam) _ u x₀ i), add_assoc] at h
      have hcoeff : 1 - 1 / (((i + 1 : ℕ) : ℝ) + 1) = ((i : ℝ) + 1) / ((i : ℝ) + 2) := by
        have hi2 : (i : ℝ) + 2 ≠ 0 := by positivity
        push_cast
        field_simp [hi2]
        ring
      calc s (i + 1)
          ≤ (1 - 1 / (((i + 1 : ℕ) : ℝ) + 1)) * s i + c i := by
              simpa only [s, c, M] using h
        _ = (((i : ℝ) + 1) / ((i : ℝ) + 2)) * s i + c i := by rw [hcoeff]
    have hc_le (i : ℕ) :
        c i ≤ 4 * (M : ℝ) * (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2)) := by
      have hi1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have hi2 : (0 : ℝ) < (i : ℝ) + 2 := by positivity
      have hdiff_nonneg : 0 ≤ 1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2) := by
        have := one_div_le_one_div_of_le hi1 (by linarith : (i : ℝ) + 1 ≤ (i : ℝ) + 2)
        linarith
      have hdiff_eq :
          |(1 - 1 / (((i + 1 : ℕ) : ℝ) + 1)) - (1 - 1 / ((i : ℝ) + 1))| =
            1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2) := by
        have hsub : (1 - 1 / (((i + 1 : ℕ) : ℝ) + 1)) - (1 - 1 / ((i : ℝ) + 1)) =
            1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2) := by push_cast; ring
        rw [hsub, abs_of_nonneg hdiff_nonneg]
      have hgdiff_eq :
          |(1 + 1 / (((i + 1 : ℕ) : ℝ) + 1)) - (1 + 1 / ((i : ℝ) + 1))| =
            1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2) := by
        rw [← abs_neg]
        convert hdiff_eq using 2
        ring
      have hjp := hJP2 (tikhonovMannAnchorSeq W T (fun _ ↦ lam)
        (fun m ↦ 1 - 1 / ((m : ℝ) + 1)) u x₀ i) (i + 1) i
      have hTu := dist_tikhonovMannAnchorSeq_apply_le W u x₀ p hT hp hlam_mem example_beta_mem i
      rw [dist_comm] at hTu
      change dist _ _ ≤ 2 * (M : ℝ) at hTu
      have hgamma_ge : (1 : ℝ) ≤ 1 + 1 / ((i : ℝ) + 1) := by
        linarith [show (0 : ℝ) ≤ 1 / ((i : ℝ) + 1) by positivity]
      have hdiv_le :
          |(1 + 1 / (((i + 1 : ℕ) : ℝ) + 1)) - (1 + 1 / ((i : ℝ) + 1))| /
            (1 + 1 / ((i : ℝ) + 1)) ≤ 1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2) := by
        rw [hgdiff_eq]
        exact div_le_self hdiff_nonneg hgamma_ge
      have hdT :
          dist (T (i + 1) (tikhonovMannAnchorSeq W T (fun _ ↦ lam)
            (fun m ↦ 1 - 1 / ((m : ℝ) + 1)) u x₀ i))
            (T i (tikhonovMannAnchorSeq W T (fun _ ↦ lam)
              (fun m ↦ 1 - 1 / ((m : ℝ) + 1)) u x₀ i)) ≤
            2 * (M : ℝ) * (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2)) := by
        calc dist _ _
            ≤ |(1 + 1 / (((i + 1 : ℕ) : ℝ) + 1)) - (1 + 1 / ((i : ℝ) + 1))| /
                (1 + 1 / ((i : ℝ) + 1)) * dist _ _ := hjp
          _ ≤ (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2)) * (2 * (M : ℝ)) :=
              mul_le_mul hdiv_le hTu dist_nonneg hdiff_nonneg
          _ = 2 * (M : ℝ) * (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2)) := by ring
      dsimp only [c]
      rw [sub_self, abs_zero, zero_add, hdiff_eq]
      linarith
    have hind (m t : ℕ) :
        s (m + 1 + t) ≤
          (((m : ℝ) + 1) / (((m + t : ℕ) : ℝ) + 2)) * s m +
            4 * (M : ℝ) * (1 / ((m : ℝ) + 1) - 1 / (((m + t : ℕ) : ℝ) + 2)) := by
      induction t with
      | zero =>
        simp only [Nat.add_zero]
        linarith [hrec_step m, hc_le m]
      | succ t ih =>
        have hstep := hrec_step (m + 1 + t)
        have hc := hc_le (m + 1 + t)
        have hfac_nonneg : 0 ≤ (((m + 1 + t : ℕ) : ℝ) + 1) / (((m + 1 + t : ℕ) : ℝ) + 2) := by
          positivity
        have hfac_le_one : (((m + 1 + t : ℕ) : ℝ) + 1) / (((m + 1 + t : ℕ) : ℝ) + 2) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith
        have htel_nonneg :
            0 ≤ 4 * (M : ℝ) * (1 / ((m : ℝ) + 1) - 1 / (((m + t : ℕ) : ℝ) + 2)) := by
          have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          have hle : (m : ℝ) + 1 ≤ ((m + t : ℕ) : ℝ) + 2 := by
            exact_mod_cast (by omega : m + 1 ≤ m + t + 2)
          have hsub := one_div_le_one_div_of_le hm1 hle
          have : 0 ≤ 1 / ((m : ℝ) + 1) - 1 / (((m + t : ℕ) : ℝ) + 2) := by linarith
          positivity
        have hmul1 :
            (((m + 1 + t : ℕ) : ℝ) + 1) / (((m + 1 + t : ℕ) : ℝ) + 2) *
              ((((m : ℝ) + 1) / (((m + t : ℕ) : ℝ) + 2)) * s m) =
              (((m : ℝ) + 1) / (((m + (t + 1) : ℕ) : ℝ) + 2)) * s m := by
          have h1 : (((m + t : ℕ) : ℝ) + 2) ≠ 0 := by positivity
          have h2 : (((m + (t + 1) : ℕ) : ℝ) + 2) ≠ 0 := by positivity
          push_cast
          field_simp [h1, h2]
          ring
        have hmul2 :
            (((m + 1 + t : ℕ) : ℝ) + 1) / (((m + 1 + t : ℕ) : ℝ) + 2) *
              (4 * (M : ℝ) * (1 / ((m : ℝ) + 1) - 1 / (((m + t : ℕ) : ℝ) + 2))) ≤
              4 * (M : ℝ) * (1 / ((m : ℝ) + 1) - 1 / (((m + t : ℕ) : ℝ) + 2)) := by
          simpa using mul_le_mul_of_nonneg_right hfac_le_one htel_nonneg
        have htel_sum :
            4 * (M : ℝ) * (1 / ((m : ℝ) + 1) - 1 / (((m + t : ℕ) : ℝ) + 2)) +
              4 * (M : ℝ) *
                (1 / (((m + 1 + t : ℕ) : ℝ) + 1) - 1 / (((m + 1 + t : ℕ) : ℝ) + 2)) =
              4 * (M : ℝ) * (1 / ((m : ℝ) + 1) - 1 / (((m + (t + 1) : ℕ) : ℝ) + 2)) := by
          push_cast
          ring
        have hmul_ih := mul_le_mul_of_nonneg_left ih hfac_nonneg
        rw [mul_add, hmul1] at hmul_ih
        have hidx : m + 1 + (t + 1) = m + 1 + t + 1 := by omega
        rw [hidx]
        linarith
    rw [isRateOfAsymptoticRegularity_iff]
    intro k n hn
    change exampleQuadARRate M k ≤ n at hn
    simp only [exampleQuadARRate] at hn
    set m := 8 * M * (k + 1) - 1
    have hm_ge : 1 ≤ 8 * M * (k + 1) :=
      Nat.mul_pos (Nat.mul_pos (by omega) hM_pos) (Nat.succ_pos k)
    have hm_succ : m + 1 = 8 * M * (k + 1) := Nat.sub_add_cancel hm_ge
    set Q := M * (k + 1)
    set P := Q * Q
    have hQ_pos : 1 ≤ Q := Nat.mul_pos hM_pos (Nat.succ_pos k)
    have hlin_le : Q ≤ P := Nat.le_mul_self Q
    have h144 : 144 * M ^ 2 * (k + 1) ^ 2 = 144 * P := by
      exact_mod_cast (by simp only [P, Q]; ring)
    have h6 : 6 * M * (k + 1) = 6 * Q := by
      exact_mod_cast (by simp only [Q]; ring)
    have h8 : 8 * M * (k + 1) = 8 * Q := by
      exact_mod_cast (by simp only [Q]; ring)
    have h32 : 32 * M ^ 2 * (k + 1) ^ 2 = 32 * P := by
      exact_mod_cast (by simp only [P, Q]; ring)
    rw [h144, h6] at hn
    have hm_le_n : m + 1 ≤ n := by omega
    have hn_ge_32 : 32 * M ^ 2 * (k + 1) ^ 2 ≤ n + 1 := by omega
    set t := n - (m + 1)
    have hn_eq : m + 1 + t = n := Nat.add_sub_cancel' hm_le_n
    have hmt2 : m + t + 2 = n + 1 := by omega
    have hbound := hind m t
    rw [hn_eq] at hbound
    have hm1_real : ((m : ℝ) + 1) = 8 * (M : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast hm_succ
    have hmt2_real : (((m + t : ℕ) : ℝ) + 2) = (n : ℝ) + 1 := by exact_mod_cast hmt2
    rw [hm1_real, hmt2_real] at hbound
    have hk_real : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hn1_ge_real : 32 * (M : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2 ≤ (n : ℝ) + 1 := by
      exact_mod_cast hn_ge_32
    have hpart1 :
        (8 * (M : ℝ) * ((k : ℝ) + 1) / ((n : ℝ) + 1)) * s m ≤ 1 / (2 * ((k : ℝ) + 1)) := by
      have h1 :
          (8 * (M : ℝ) * ((k : ℝ) + 1) / ((n : ℝ) + 1)) * s m ≤
            (8 * (M : ℝ) * ((k : ℝ) + 1) / ((n : ℝ) + 1)) * (2 * (M : ℝ)) :=
        mul_le_mul_of_nonneg_left (hs_le_2M m) (by positivity)
      have h2 :
          (8 * (M : ℝ) * ((k : ℝ) + 1) / ((n : ℝ) + 1)) * (2 * (M : ℝ)) =
            16 * (M : ℝ) ^ 2 * ((k : ℝ) + 1) / ((n : ℝ) + 1) := by ring
      have h3 :
          16 * (M : ℝ) ^ 2 * ((k : ℝ) + 1) / ((n : ℝ) + 1) ≤ 1 / (2 * ((k : ℝ) + 1)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg (M : ℝ), sq_nonneg ((k : ℝ) + 1)]
      linarith
    have hpart2 :
        4 * (M : ℝ) * (1 / (8 * (M : ℝ) * ((k : ℝ) + 1)) - 1 / ((n : ℝ) + 1)) ≤
          1 / (2 * ((k : ℝ) + 1)) := by
      have h1 :
          4 * (M : ℝ) * (1 / (8 * (M : ℝ) * ((k : ℝ) + 1)) - 1 / ((n : ℝ) + 1)) ≤
            4 * (M : ℝ) * (1 / (8 * (M : ℝ) * ((k : ℝ) + 1))) := by
        have : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
        nlinarith
      have h2 :
          4 * (M : ℝ) * (1 / (8 * (M : ℝ) * ((k : ℝ) + 1))) = 1 / (2 * ((k : ℝ) + 1)) := by
        field_simp [hM_real.ne', hk_real.ne']
        ring
      linarith
    change s n ≤ 1 / ((k : ℝ) + 1)
    linarith [show 1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 1)) =
      1 / ((k : ℝ) + 1) by field_simp [hk_real.ne']; ring]

/-- **Example 3.8.(ii)**: under the hypotheses of Example 3.8,
$(x_n)$ is $(T_n)$-asymptotically regular with rate `exampleQuadFamilyARRate M ⌈1 / lam⌉₊`
($k \mapsto 576 M^2 \lceil 1 / \lambda \rceil^2 (k + 1)^2 -
12 M \lceil 1 / \lambda \rceil (k + 1)$). -/
theorem example_isRateOfFamilyAsymptoticRegularity {X : Type*} [MetricSpace X]
    (W : Metric.WHyperbolicSpace X) {T : ℕ → X → X} {lam : ℝ} {u x₀ p : X}
    (hT : ∀ n, LipschitzWith 1 (T n)) (hp : ∀ n, T n p = p)
    (hlam : lam ∈ Ioo (0 : ℝ) 1)
    (hJP2 : CondJP2 T (fun n : ℕ ↦ 1 + 1 / ((n : ℝ) + 1))) :
    QuantitativeRates.IsRateOfFamilyAsymptoticRegularity T
      (tikhonovMannSeq W T (fun _ ↦ lam) (fun n ↦ 1 - 1 / ((n : ℝ) + 1)) u x₀)
      (exampleQuadFamilyARRate (tmBound x₀ u p) ⌈1 / lam⌉₊) := by
  set M : ℕ := tmBound x₀ u p
  set Λ : ℕ := ⌈1 / lam⌉₊
  have hlam_mem : ∀ _ : ℕ, lam ∈ Icc (0 : ℝ) 1 := fun _ ↦ Ioo_subset_Icc_self hlam
  have hbase := isRateOfFamilyAsymptoticRegularity_of_isRateOfAsymptoticRegularity W
    (T := T) (lam := fun _ ↦ lam) (beta := fun n ↦ 1 - 1 / ((n : ℝ) + 1))
    (u := u) (x₀ := x₀) (p := p) (Lambda := Λ) (NLambda := 0) (eta := id)
    hT hp hlam_mem example_beta_mem
    (example_isRateOfAsymptoticRegularity W hT hp hlam hJP2)
    example_condC4q (example_condC5q hlam)
  refine hbase.mono fun k ↦ ?_
  by_cases hM : M = 0
  · change arToFamilyARRate M Λ 0 (exampleQuadARRate M) id k ≤ exampleQuadFamilyARRate M Λ k
    rw [hM]
    simp [arToFamilyARRate, exampleQuadARRate, exampleQuadFamilyARRate]
  · have hM_pos : 0 < M := Nat.pos_of_ne_zero hM
    have hΛ_pos : 0 < Λ := Nat.ceil_pos.2 (div_pos zero_lt_one hlam.1)
    change arToFamilyARRate M Λ 0 (exampleQuadARRate M) id k ≤ exampleQuadFamilyARRate M Λ k
    simp only [arToFamilyARRate, exampleQuadARRate, exampleQuadFamilyARRate, id_eq, zero_max]
    have h2L_ge : 1 ≤ 2 * Λ * (k + 1) :=
      Nat.mul_pos (Nat.mul_pos (by omega) hΛ_pos) (Nat.succ_pos k)
    have h2L_eq : 2 * Λ * (k + 1) - 1 + 1 = 2 * Λ * (k + 1) := Nat.sub_add_cancel h2L_ge
    rw [h2L_eq]
    have hprod_eq :
        144 * M ^ 2 * (2 * Λ * (k + 1)) ^ 2 - 6 * M * (2 * Λ * (k + 1)) =
          576 * M ^ 2 * Λ ^ 2 * (k + 1) ^ 2 - 12 * M * Λ * (k + 1) := by
      congr 1 <;> ring
    rw [hprod_eq]
    have hle :
        4 * M * Λ * (k + 1) - 1 ≤
          576 * M ^ 2 * Λ ^ 2 * (k + 1) ^ 2 - 12 * M * Λ * (k + 1) := by
      set Q := M * Λ * (k + 1)
      have hsq_eq : 576 * M ^ 2 * Λ ^ 2 * (k + 1) ^ 2 = 576 * (Q * Q) := by
        simp only [Q, Nat.pow_two, Nat.mul_assoc, Nat.mul_left_comm]
      have h4Q : 4 * M * Λ * (k + 1) = 4 * Q := by simp only [Q, Nat.mul_assoc]
      have h12Q : 12 * M * Λ * (k + 1) = 12 * Q := by simp only [Q, Nat.mul_assoc]
      have hlin_le : Q ≤ Q * Q := Nat.le_mul_self Q
      rw [hsq_eq, h4Q, h12Q]
      omega
    rw [max_eq_left hle]

end GeneralRates

end Papers.arxiv_2304_11366
