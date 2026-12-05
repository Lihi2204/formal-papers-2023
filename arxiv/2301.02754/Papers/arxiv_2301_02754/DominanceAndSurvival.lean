module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-Han Hsieh, Yi-Shan Wong, "On
   Frequency-Based Optimal Portfolio with Transaction Costs", arXiv:2301.02754 (v1),
   https://arxiv.org/abs/2301.02754, DOI: https://doi.org/10.1109/LCSYS.2023.3334951. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2301_02754.Market

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Probability.Independence.Integration

/-!
# Dominance Lemma with Costs and Portfolio Survival Conditions

This module formalizes the dominance theorem with proportional transaction costs, its
frictionless i.i.d. reduction, and the sufficient and necessary conditions for portfolio survival
over an $n$-step rebalancing horizon in Hsieh and Wong (`arXiv:2301.02754v1`):

1. **Dominance lemma with costs**:
   - `Papers.arxiv_2301_02754.dominance_with_costs_logAdmissible`: single-asset dominance over
     `Papers.arxiv_2301_02754.logAdmissibleSimplex` whenever the dominant asset's fee-adjusted
     gross return is almost surely strictly positive, log-integrable, and satisfies
     $\mathbb{E}[(1 + \widetilde{\mathcal{X}}_{n,i}) / (1 + \widetilde{\mathcal{X}}_{n,j})] \le 1$
     for all $i \ne j$.
   - `Papers.arxiv_2301_02754.dominance_with_costs`,
     `Papers.arxiv_2301_02754.dominance_with_costs_of_survival`, and
     `Papers.arxiv_2301_02754.dominance_freqELG_of_survival`: full-simplex dominance for
     `Papers.arxiv_2301_02754.reducedFreqELG` and `Papers.arxiv_2301_02754.freqELG` under
     per-period return bounds and worst-case survival positivity.
2. **Frictionless i.i.d. reduction of dominance ratio**:
   - `Papers.arxiv_2301_02754.integral_prod_ratio_eq_pow_integral_ratio` and
     `Papers.arxiv_2301_02754.dominance_frictionless_iid_iff`: under zero costs and i.i.d.
     return vectors, the $n$-period ratio expectation factors as the $n$th power of the
     single-period ratio expectation and reduces the dominance inequality to a single-period test.
3. **Sufficient survival condition under transaction costs**:
   - `Papers.arxiv_2301_02754.survival_trades_under_costs`,
     `Papers.arxiv_2301_02754.measure_accountValue_pos_eq_one`, and
     `Papers.arxiv_2301_02754.measureReal_accountValue_pos_eq_one`: almost-sure account survival
     $P(V_K(n) > 0) = 1$ when $X_{\min, i} > c_i^{1/n} - 1$ for every asset $i$.
   - `Papers.arxiv_2301_02754.survival_threshold_one` and
     `Papers.arxiv_2301_02754.nonneg_of_forall_survival_threshold`: single-period specialization
     $n = 1$ and asymptotic buy-and-hold threshold $X_{\min, i} \ge 0$ as $n \to \infty$.
4. **Necessary survival condition via Markov's inequality**:
   - `Papers.arxiv_2301_02754.integral_prod_one_add_eq_pow` and
     `Papers.arxiv_2301_02754.necessary_survival_condition`: if $c_i > 0$ for all $i$ and
     $P(V_K(n) > 0) = 1$ under i.i.d. returns, then $\sum_{i=1}^m K_i ((1 + \mu_i)^n - c_i) \ge 0$.

## Main declarations

* `Papers.arxiv_2301_02754.dominance_with_costs_logAdmissible`
* `Papers.arxiv_2301_02754.dominance_with_costs`
* `Papers.arxiv_2301_02754.dominance_with_costs_of_survival`
* `Papers.arxiv_2301_02754.dominance_freqELG_of_survival`
* `Papers.arxiv_2301_02754.integral_prod_ratio_eq_pow_integral_ratio`
* `Papers.arxiv_2301_02754.dominance_frictionless_iid_iff`
* `Papers.arxiv_2301_02754.survival_trades_under_costs`
* `Papers.arxiv_2301_02754.measure_accountValue_pos_eq_one`
* `Papers.arxiv_2301_02754.measureReal_accountValue_pos_eq_one`
* `Papers.arxiv_2301_02754.survival_threshold_one`
* `Papers.arxiv_2301_02754.nonneg_of_forall_survival_threshold`
* `Papers.arxiv_2301_02754.integral_prod_one_add_eq_pow`
* `Papers.arxiv_2301_02754.necessary_survival_condition`

## Source correspondence

Anchored to `main_arxiv.tex` (`arXiv:2301.02754v1`):
* `\label{section: Dominance lemma with Costs}` and `\label{lemma: dominance theorem with costs}`:
  `dominance_with_costs_logAdmissible`, `dominance_with_costs`,
  `dominance_with_costs_of_survival`, `dominance_freqELG_of_survival`,
  `integral_prod_ratio_eq_pow_integral_ratio`, `dominance_frictionless_iid_iff`.
* `\label{lemma: survival trades under costs}` and Remark 3.1(i):
  `survival_trades_under_costs`, `measure_accountValue_pos_eq_one`,
  `measureReal_accountValue_pos_eq_one`, `survival_threshold_one`,
  `nonneg_of_forall_survival_threshold`.
* `\label{lemma: second surivial lemma}`, Appendix A, and Remark 3.1(ii):
  `integral_prod_one_add_eq_pow`, `necessary_survival_condition`.

## Formalization Notes

In `main_arxiv.tex` (`arXiv:2301.02754v1`),
`\label{lemma: dominance theorem with costs}` states that if
$\mathbb{E}[(1 + \widetilde{\mathcal{X}}_{n,i}) / (1 + \widetilde{\mathcal{X}}_{n,j})] \le 1$
for all $i \ne j$, then $K^* = e_j$ maximizes $g_n(K)$ over $\mathcal{K}$, without explicitly
imposing almost-sure positivity and log-integrability on the dominant asset's fee-adjusted gross
return $1 + \widetilde{\mathcal{X}}_{n,j}$ (or a survival positivity bound
$(1 + X_{\min, i})^n > c_i$). Without survival positivity on asset $j$,
$1 + \widetilde{\mathcal{X}}_{n,j}$ can be nonpositive with positive probability (so
$\log(1 + \widetilde{\mathcal{X}}_{n,j})$ is undefined and negative denominators can satisfy the
ratio bound while asset $j$ fails to survive).
Additionally, in Remark 3.1(i), the asymptotic limit as $n \to \infty$ of
$X_{\min, i} > c_i^{1/n} - 1$ for all $n \ge 1$ gives $X_{\min, i} \ge 0$ (since $X_{\min, i} = 0$
also satisfies $c_i^{1/n} - 1 < 0$ when $c_i \in (0, 1)$).
-/

@[expose] public section

open Filter Finset MeasureTheory PaperLib ProbabilityTheory
open scoped BigOperators Topology

namespace Papers.arxiv_2301_02754

/-! ### Private helper lemmas -/

private lemma survivalPos_of_threshold {n : ℕ} {c_i x_min : ℝ} (hn : 1 ≤ n)
    (hc : 0 ≤ c_i) (hsurv : c_i ^ (1 / (n : ℝ)) - 1 < x_min) :
    0 < (1 + x_min) ^ n - c_i := by
  have hlt : c_i ^ (1 / (n : ℝ)) < 1 + x_min := by linarith
  have hnonneg : 0 ≤ c_i ^ (1 / (n : ℝ)) := Real.rpow_nonneg hc _
  have hn_ne : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  have hpow_lt : (c_i ^ (1 / (n : ℝ))) ^ n < (1 + x_min) ^ n :=
    pow_lt_pow_left₀ hlt hnonneg hn_ne
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpow_eq : (c_i ^ (1 / (n : ℝ))) ^ n = c_i := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc, one_div_mul_cancel hn_pos.ne', Real.rpow_one]
  linarith

private lemma measurable_prod_one_add {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {X : ℕ → Ω → Fin m → ℝ} (hX_meas : ∀ k, Measurable (X k)) (n : ℕ) (i : Fin m) :
    Measurable (fun ω ↦ ∏ k ∈ Finset.range n, (1 + X k ω i)) :=
  Finset.measurable_prod (Finset.range n) fun k _ ↦
    measurable_const.add ((measurable_pi_apply i).comp (hX_meas k))

private lemma measurable_feeAdjustedGrossReturn {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {X : ℕ → Ω → Fin m → ℝ} (hX_meas : ∀ k, Measurable (X k))
    (c : Fin m → ℝ) (n : ℕ) (i : Fin m) :
    Measurable (feeAdjustedGrossReturn X c n i) := by
  have hfun : feeAdjustedGrossReturn X c n i =
      fun ω ↦ (∏ k ∈ Finset.range n, (1 + X k ω i)) - c i := by
    ext ω
    exact feeAdjustedGrossReturn_eq_prod_sub X c n i ω
  rw [hfun]
  exact (measurable_prod_one_add hX_meas n i).sub_const (c i)

private lemma measurable_accountValueFromPrices {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (V₀ : ℝ) (S₀ : Fin m → ℝ) {X : ℕ → Ω → Fin m → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (K c : Fin m → ℝ) (n : ℕ) :
    Measurable (accountValueFromPrices V₀ (priceProcess S₀ X) K c n) := by
  have hfun : accountValueFromPrices V₀ (priceProcess S₀ X) K c n =
      fun ω ↦ V₀ + ∑ i, (linearPolicy K V₀ i / S₀ i) *
        (S₀ i * (∏ k ∈ Finset.range n, (1 + X k ω i)) - S₀ i) -
        ∑ i, linearPolicy K V₀ i * c i := by
    ext ω
    rw [accountValueFromPrices_apply]
    simp_rw [priceProcess_zero, priceProcess_eq_mul_prod]
  rw [hfun]
  refine (measurable_const.add (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)).sub_const _
  exact measurable_const.mul
    ((measurable_const.mul (measurable_prod_one_add hX_meas n i)).sub_const (S₀ i))

private lemma integral_prod_comp_eq_pow {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {P : Measure Ω} {X : ℕ → Ω → Fin m → ℝ}
    (hX_indep : ProbabilityTheory.iIndepFun X P)
    (hX_ident : ∀ k, ProbabilityTheory.IdentDistrib (X k) (X 0) P P)
    (hX_meas : ∀ k, Measurable (X k))
    {g : (Fin m → ℝ) → ℝ} (hg : Measurable g) (n : ℕ) :
    ∫ ω, ∏ k ∈ Finset.range n, g (X k ω) ∂P = (∫ ω, g (X 0 ω) ∂P) ^ n := by
  have hind : ProbabilityTheory.iIndepFun (fun k : Fin n ↦ fun ω ↦ g (X k ω)) P :=
    (hX_indep.comp (fun _ ↦ g) (fun _ ↦ hg)).precomp Fin.val_injective
  have hmeas : ∀ k : Fin n, AEStronglyMeasurable (fun ω ↦ g (X k ω)) P := fun k ↦
    (hg.comp (hX_meas k)).aestronglyMeasurable
  have hprod : (fun ω ↦ ∏ k ∈ Finset.range n, g (X k ω)) =
      fun ω ↦ ∏ k : Fin n, g (X k ω) := by
    ext ω
    exact (Fin.prod_univ_eq_prod_range (fun k ↦ g (X k ω)) n).symm
  rw [hprod, hind.integral_fun_prod_eq_prod_integral hmeas]
  have hid : ∀ k : Fin n, ∫ ω, g (X k ω) ∂P = ∫ ω, g (X 0 ω) ∂P := fun k ↦
    ((hX_ident k).comp hg).integral_eq
  simp_rw [hid, Finset.prod_const, Finset.card_fin]

/-! ### Dominance lemma with transaction costs -/

section DominanceLemma

/-- Dominance lemma with costs on `logAdmissibleSimplex`: if asset `j` has almost surely
strictly positive and log-integrable `n`-period fee-adjusted gross return, all return ratios
against asset `j` are integrable, and
$\mathbb{E}[(1 + \widetilde{\mathcal{X}}_{n,i}) / (1 + \widetilde{\mathcal{X}}_{n,j})] \le 1$
for all `i ≠ j`, then `Pi.single j 1` is log-admissible and maximizes `reducedFreqELG` over
`logAdmissibleSimplex P X c n`. -/
theorem dominance_with_costs_logAdmissible {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → Fin m → ℝ} {c : Fin m → ℝ} {n : ℕ} {j : Fin m}
    (hn : 1 ≤ n)
    (hj_pos : ∀ᵐ ω ∂P, 0 < feeAdjustedGrossReturn X c n j ω)
    (hj_int : ProbabilityTheory.IntegrableLogGrowth P (feeAdjustedGrossReturn X c n)
      (Pi.single j 1))
    (h_ratio_int : ∀ i, Integrable
      (fun ω ↦ feeAdjustedGrossReturn X c n i ω / feeAdjustedGrossReturn X c n j ω) P)
    (hdom : ∀ i, i ≠ j →
      ∫ ω, feeAdjustedGrossReturn X c n i ω / feeAdjustedGrossReturn X c n j ω ∂P ≤ 1) :
    Pi.single j (1 : ℝ) ∈ logAdmissibleSimplex P X c n ∧
      ∀ K ∈ logAdmissibleSimplex P X c n,
        reducedFreqELG P X K c n ≤ reducedFreqELG P X (Pi.single j 1) c n := by
  have hj_adm : ProbabilityTheory.IsAdmissibleKellyPortfolio P
      (feeAdjustedGrossReturn X c n) (Pi.single j 1) := by
    refine ProbabilityTheory.isAdmissibleKellyPortfolio_iff.mpr
      ⟨ProbabilityTheory.isProbDist_pi_single j, ?_, hj_int⟩
    filter_upwards [hj_pos] with ω hω
    rw [ProbabilityTheory.portfolioGrossReturn_single]
    exact hω
  have hj_mem : Pi.single j (1 : ℝ) ∈ logAdmissibleSimplex P X c n :=
    (mem_logAdmissibleSimplex_iff P X c n (Pi.single j 1)).mpr
      ⟨single_mem_unitSimplex j, hj_adm⟩
  refine ⟨hj_mem, fun K hK ↦ ?_⟩
  have hK_mem := (mem_logAdmissibleSimplex_iff P X c n K).mp hK
  have h_div : ∀ i, Integrable (fun ω ↦ feeAdjustedGrossReturn X c n i ω /
      ProbabilityTheory.portfolioGrossReturn (Pi.single j 1)
        (feeAdjustedGrossReturn X c n) ω) P := by
    intro i
    simp_rw [ProbabilityTheory.portfolioGrossReturn_single]
    exact h_ratio_int i
  have hsub := ProbabilityTheory.admissible_expectedLogGrowth_sub_le_integral_div_sub_one
    hK_mem.2 hj_adm h_div
  have h_ratio_le : ∀ i,
      ∫ ω, feeAdjustedGrossReturn X c n i ω / feeAdjustedGrossReturn X c n j ω ∂P ≤ 1 := by
    intro i
    rcases eq_or_ne i j with rfl | hij
    · have hae : (fun ω ↦ feeAdjustedGrossReturn X c n i ω /
          feeAdjustedGrossReturn X c n i ω) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
        filter_upwards [hj_pos] with ω hω
        exact div_self hω.ne'
      rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, mul_one]
    · exact hdom i hij
  have hsum_le : (∑ i, K i * ∫ ω, feeAdjustedGrossReturn X c n i ω /
      ProbabilityTheory.portfolioGrossReturn (Pi.single j 1)
        (feeAdjustedGrossReturn X c n) ω ∂P) ≤ 1 := by
    simp_rw [ProbabilityTheory.portfolioGrossReturn_single]
    calc ∑ i, K i * ∫ ω, feeAdjustedGrossReturn X c n i ω /
          feeAdjustedGrossReturn X c n j ω ∂P
        ≤ ∑ i, K i * 1 := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (h_ratio_le i) (nonneg_of_mem_unitSimplex hK_mem.1 i)
      _ = 1 := by simp [sum_eq_one_of_mem_unitSimplex hK_mem.1]
  have helg_le :
      ProbabilityTheory.expectedLogGrowth P (feeAdjustedGrossReturn X c n) K ≤
        ProbabilityTheory.expectedLogGrowth P (feeAdjustedGrossReturn X c n)
          (Pi.single j 1) := by
    linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [reducedFreqELG_def, reducedFreqELG_def]
  exact mul_le_mul_of_nonneg_left helg_le (by positivity)

/-- Dominance lemma with costs on `unitSimplex m` under per-period return bounds
`X_min i ≤ X k ω i ≤ X_max i` and worst-case survival positivity
`∀ i, 0 < (1 + X_min i) ^ n - c i`. -/
theorem dominance_with_costs {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → Fin m → ℝ} {X_min X_max c : Fin m → ℝ} {n : ℕ} {j : Fin m}
    (hn : 1 ≤ n)
    (hX_meas : ∀ k, Measurable (X k))
    (hX_min : ∀ i, -1 < X_min i)
    (hX_bnd : ∀ k, ∀ᵐ ω ∂P, ∀ i, X_min i ≤ X k ω i ∧ X k ω i ≤ X_max i)
    (hsurv : ∀ i, 0 < (1 + X_min i) ^ n - c i)
    (hdom : ∀ i, i ≠ j →
      ∫ ω, feeAdjustedGrossReturn X c n i ω / feeAdjustedGrossReturn X c n j ω ∂P ≤ 1) :
    IsMaxOn (fun K ↦ reducedFreqELG P X K c n) (unitSimplex m) (Pi.single j 1) := by
  have hlog_eq : logAdmissibleSimplex P X c n = unitSimplex m :=
    logAdmissibleSimplex_eq_unitSimplex hX_meas hX_min hX_bnd hsurv
  have hj_mem : Pi.single j (1 : ℝ) ∈ logAdmissibleSimplex P X c n :=
    hlog_eq ▸ single_mem_unitSimplex j
  have hj_adm := (mem_logAdmissibleSimplex_iff P X c n (Pi.single j 1)).mp hj_mem |>.2
  have hj_pos : ∀ᵐ ω ∂P, 0 < feeAdjustedGrossReturn X c n j ω := by
    filter_upwards [hj_adm.2.1] with ω hω
    rwa [ProbabilityTheory.portfolioGrossReturn_single] at hω
  have h_ratio_int : ∀ i, Integrable
      (fun ω ↦ feeAdjustedGrossReturn X c n i ω / feeAdjustedGrossReturn X c n j ω) P := by
    intro i
    let L_j : ℝ := (1 + X_min j) ^ n - c j
    let U_i : ℝ := (1 + X_max i) ^ n - c i
    have hLj_pos : 0 < L_j := hsurv j
    have hmeas : AEStronglyMeasurable
        (fun ω ↦ feeAdjustedGrossReturn X c n i ω / feeAdjustedGrossReturn X c n j ω) P :=
      ((measurable_feeAdjustedGrossReturn hX_meas c n i).div
        (measurable_feeAdjustedGrossReturn hX_meas c n j)).aestronglyMeasurable
    refine (integrable_const (U_i / L_j)).mono' hmeas ?_
    filter_upwards [ae_all_iff.mpr hX_bnd] with ω hω
    obtain ⟨hlow_j, _⟩ := compoundReturn_bounds (hX_min j) (fun k _ ↦ hω k j)
    obtain ⟨hlow_i, hupp_i⟩ := compoundReturn_bounds (hX_min i) (fun k _ ↦ hω k i)
    have hRj_ge : L_j ≤ feeAdjustedGrossReturn X c n j ω := by
      rw [feeAdjustedGrossReturn_apply, feeAdjustedReturn_apply]
      rw [compoundReturnMin_apply] at hlow_j
      linarith
    have hRj_pos : 0 < feeAdjustedGrossReturn X c n j ω := lt_of_lt_of_le hLj_pos hRj_ge
    have hRi_pos : 0 < feeAdjustedGrossReturn X c n i ω := by
      rw [feeAdjustedGrossReturn_apply, feeAdjustedReturn_apply]
      rw [compoundReturnMin_apply] at hlow_i
      linarith [hsurv i]
    have hRi_le : feeAdjustedGrossReturn X c n i ω ≤ U_i := by
      rw [feeAdjustedGrossReturn_apply, feeAdjustedReturn_apply]
      rw [compoundReturnMax_apply] at hupp_i
      linarith
    have hratio_nonneg :
        0 ≤ feeAdjustedGrossReturn X c n i ω / feeAdjustedGrossReturn X c n j ω :=
      div_nonneg hRi_pos.le hRj_pos.le
    rw [Real.norm_eq_abs, abs_of_nonneg hratio_nonneg]
    calc feeAdjustedGrossReturn X c n i ω / feeAdjustedGrossReturn X c n j ω
        ≤ U_i / feeAdjustedGrossReturn X c n j ω :=
          div_le_div_of_nonneg_right hRi_le hRj_pos.le
      _ ≤ U_i / L_j :=
          div_le_div_of_nonneg_left (hRi_pos.le.trans hRi_le) hLj_pos hRj_ge
  obtain ⟨_, hmax⟩ := dominance_with_costs_logAdmissible hn hj_pos hj_adm.2.2 h_ratio_int hdom
  intro K hK
  exact hmax K (hlog_eq.symm ▸ hK)

/-- Dominance lemma with costs on `unitSimplex m` assuming nonnegative transaction costs and the
survival threshold `∀ i, c i ^ (1 / (n : ℝ)) - 1 < X_min i`. -/
theorem dominance_with_costs_of_survival {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → Fin m → ℝ} {X_min X_max c : Fin m → ℝ} {n : ℕ} {j : Fin m}
    (hn : 1 ≤ n)
    (hc_nonneg : ∀ i, 0 ≤ c i)
    (hX_meas : ∀ k, Measurable (X k))
    (hX_min : ∀ i, -1 < X_min i)
    (hX_bnd : ∀ k, ∀ᵐ ω ∂P, ∀ i, X_min i ≤ X k ω i ∧ X k ω i ≤ X_max i)
    (hsurv : ∀ i, c i ^ (1 / (n : ℝ)) - 1 < X_min i)
    (hdom : ∀ i, i ≠ j →
      ∫ ω, feeAdjustedGrossReturn X c n i ω / feeAdjustedGrossReturn X c n j ω ∂P ≤ 1) :
    IsMaxOn (fun K ↦ reducedFreqELG P X K c n) (unitSimplex m) (Pi.single j 1) :=
  dominance_with_costs hn hX_meas hX_min hX_bnd
    (fun i ↦ survivalPos_of_threshold hn (hc_nonneg i) (hsurv i)) hdom

/-- Dominance lemma with costs for `freqELG P V₀ (priceProcess S₀ X)` over `unitSimplex m` when
`V₀ ≠ 0`, `∀ i, S₀ i ≠ 0`, `0 ≤ c i`, and `c i ^ (1 / (n : ℝ)) - 1 < X_min i`. -/
theorem dominance_freqELG_of_survival {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {V₀ : ℝ} {S₀ : Fin m → ℝ} {X : ℕ → Ω → Fin m → ℝ}
    {X_min X_max c : Fin m → ℝ} {n : ℕ} {j : Fin m}
    (hn : 1 ≤ n)
    (hV₀ : V₀ ≠ 0)
    (hS₀ : ∀ i, S₀ i ≠ 0)
    (hc_nonneg : ∀ i, 0 ≤ c i)
    (hX_meas : ∀ k, Measurable (X k))
    (hX_min : ∀ i, -1 < X_min i)
    (hX_bnd : ∀ k, ∀ᵐ ω ∂P, ∀ i, X_min i ≤ X k ω i ∧ X k ω i ≤ X_max i)
    (hsurv : ∀ i, c i ^ (1 / (n : ℝ)) - 1 < X_min i)
    (hdom : ∀ i, i ≠ j →
      ∫ ω, feeAdjustedGrossReturn X c n i ω / feeAdjustedGrossReturn X c n j ω ∂P ≤ 1) :
    IsMaxOn (fun K ↦ freqELG P V₀ (priceProcess S₀ X) K c n) (unitSimplex m)
      (Pi.single j 1) := by
  have hmax := dominance_with_costs_of_survival hn hc_nonneg hX_meas hX_min hX_bnd hsurv hdom
  intro K hK
  rw [Set.mem_ofPred_eq]
  dsimp only
  rw [freqELG_eq_reducedFreqELG P V₀ S₀ X K c n hV₀ hS₀ hK,
    freqELG_eq_reducedFreqELG P V₀ S₀ X (Pi.single j 1) c n hV₀ hS₀ (single_mem_unitSimplex j)]
  exact hmax hK

end DominanceLemma

/-! ### Frictionless i.i.d. reduction of the dominance ratio -/

section FrictionlessDominance

/-- Under zero transaction costs and i.i.d. return vectors, the expectation of the `n`-period
gross return ratio between assets `i` and `j` equals the `n`th power of the single-period gross
return ratio expectation. -/
theorem integral_prod_ratio_eq_pow_integral_ratio {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → Fin m → ℝ} {X_min X_max : Fin m → ℝ} {n : ℕ} {i j : Fin m}
    (hX_indep : ProbabilityTheory.iIndepFun X P)
    (hX_ident : ∀ k, ProbabilityTheory.IdentDistrib (X k) (X 0) P P)
    (hX_meas : ∀ k, Measurable (X k))
    (hX_min_i : -1 < X_min i)
    (hX_min_j : -1 < X_min j)
    (hX_bnd : ∀ k, ∀ᵐ ω ∂P,
      (X_min i ≤ X k ω i ∧ X k ω i ≤ X_max i) ∧
        (X_min j ≤ X k ω j ∧ X k ω j ≤ X_max j)) :
    ∫ ω, feeAdjustedGrossReturn X 0 n i ω / feeAdjustedGrossReturn X 0 n j ω ∂P =
      (∫ ω, (1 + X 0 ω i) / (1 + X 0 ω j) ∂P) ^ n := by
  let g : (Fin m → ℝ) → ℝ := fun v ↦ (1 + v i) / (1 + v j)
  have hg_meas : Measurable g :=
    (measurable_const.add (measurable_pi_apply i)).div
      (measurable_const.add (measurable_pi_apply j))
  let Y : ℕ → Ω → ℝ := fun k ω ↦ g (X k ω)
  have hY_meas : ∀ k, Measurable (Y k) := fun k ↦ hg_meas.comp (hX_meas k)
  have hY_int : ∀ k, Integrable (Y k) P := by
    intro k
    refine (integrable_const ((1 + X_max i) / (1 + X_min j))).mono'
      (hY_meas k).aestronglyMeasurable ?_
    filter_upwards [hX_bnd k] with ω ⟨⟨hi_low, hi_upp⟩, ⟨hj_low, _⟩⟩
    have hi_nonneg : 0 ≤ 1 + X k ω i := by linarith
    have hj_pos : 0 < 1 + X k ω j := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hi_nonneg hj_pos.le)]
    calc (1 + X k ω i) / (1 + X k ω j)
        ≤ (1 + X_max i) / (1 + X k ω j) :=
          div_le_div_of_nonneg_right (by linarith) hj_pos.le
      _ ≤ (1 + X_max i) / (1 + X_min j) :=
          div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  have hY_indep : ProbabilityTheory.iIndepFun Y P :=
    hX_indep.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
  let P_prod : ℕ → Ω → ℝ := fun m' ω ↦ ∏ k ∈ Finset.range m', Y k ω
  have hind_claim : ∀ m',
      Integrable (P_prod m') P ∧ ∫ ω, P_prod m' ω ∂P = (∫ ω, Y 0 ω ∂P) ^ m' := by
    intro m'
    induction m' with
    | zero =>
      have hP0 : P_prod 0 = fun _ ↦ (1 : ℝ) := by
        ext ω
        simp [P_prod]
      rw [hP0]
      exact ⟨integrable_const 1, by simp⟩
    | succ m' ih =>
      have hPm' : P_prod (m' + 1) = fun ω ↦ P_prod m' ω * Y m' ω := by
        ext ω
        simp [P_prod, Finset.prod_range_succ]
      have hind_step : P_prod m' ⟂ᵢ[P] Y m' := by
        convert hY_indep.indepFun_prod_range_succ hY_meas m'
        ext ω
        simp [P_prod]
      rw [hPm']
      refine ⟨hind_step.integrable_mul ih.1 (hY_int m'), ?_⟩
      have hbilin := hind_step.integral_bilin ih.1 (hY_int m') (ContinuousLinearMap.mul ℝ ℝ)
      simp only [ContinuousLinearMap.mul_apply'] at hbilin
      have hid : ∫ ω, Y m' ω ∂P = ∫ ω, Y 0 ω ∂P :=
        ((hX_ident m').comp hg_meas).integral_eq
      rw [hbilin, ih.2, hid, pow_succ]
  have hfun : (fun ω ↦ feeAdjustedGrossReturn X 0 n i ω / feeAdjustedGrossReturn X 0 n j ω) =
      P_prod n := by
    ext ω
    rw [feeAdjustedGrossReturn_eq_prod_sub X 0 n i ω,
      feeAdjustedGrossReturn_eq_prod_sub X 0 n j ω]
    simp only [P_prod, Y, g, Pi.zero_apply, sub_zero, ← Finset.prod_div_distrib]
  rw [hfun]
  exact (hind_claim n).2

/-- Under zero transaction costs, i.i.d. return vectors, and `1 ≤ n`, the `n`-period dominance
ratio condition $\mathbb{E}[(1 + \mathcal{X}_{n,i}) / (1 + \mathcal{X}_{n,j})] \le 1$ is
equivalent to the single-period condition
$\mathbb{E}[(1 + X_i(0)) / (1 + X_j(0))] \le 1$. -/
theorem dominance_frictionless_iid_iff {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → Fin m → ℝ} {X_min X_max : Fin m → ℝ} {n : ℕ} {i j : Fin m}
    (hn : 1 ≤ n)
    (hX_indep : ProbabilityTheory.iIndepFun X P)
    (hX_ident : ∀ k, ProbabilityTheory.IdentDistrib (X k) (X 0) P P)
    (hX_meas : ∀ k, Measurable (X k))
    (hX_min_i : -1 < X_min i)
    (hX_min_j : -1 < X_min j)
    (hX_bnd : ∀ k, ∀ᵐ ω ∂P,
      (X_min i ≤ X k ω i ∧ X k ω i ≤ X_max i) ∧
        (X_min j ≤ X k ω j ∧ X k ω j ≤ X_max j)) :
    (∫ ω, feeAdjustedGrossReturn X 0 n i ω / feeAdjustedGrossReturn X 0 n j ω ∂P ≤ 1) ↔
      (∫ ω, (1 + X 0 ω i) / (1 + X 0 ω j) ∂P ≤ 1) := by
  rw [integral_prod_ratio_eq_pow_integral_ratio hX_indep hX_ident hX_meas
    hX_min_i hX_min_j hX_bnd]
  have ha_nonneg : 0 ≤ ∫ ω, (1 + X 0 ω i) / (1 + X 0 ω j) ∂P := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hX_bnd 0] with ω ⟨⟨hi, _⟩, ⟨hj, _⟩⟩
    exact div_nonneg (by linarith) (by linarith)
  have hn_ne : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  refine ⟨fun hpow ↦ ?_, fun ha1 ↦ pow_le_one₀ ha_nonneg ha1⟩
  exact le_of_pow_le_pow_left₀ hn_ne zero_le_one (by simpa using hpow)

end FrictionlessDominance

/-! ### Sufficient condition for survival trades under transaction costs -/

section SurvivalSufficiency

/-- Sufficient survival condition under transaction costs: if `1 ≤ n`, `0 < V₀`, `0 < S₀ i`,
`0 ≤ c i`, and `c i ^ (1 / (n : ℝ)) - 1 < X_min i` for every asset `i`, then for any simplex
portfolio `K ∈ unitSimplex m`, the `n`-period account value is almost surely strictly positive. -/
theorem survival_trades_under_costs {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {P : Measure Ω}
    {V₀ : ℝ} {S₀ : Fin m → ℝ} {X : ℕ → Ω → Fin m → ℝ}
    {X_min c K : Fin m → ℝ} {n : ℕ}
    (hn : 1 ≤ n)
    (hV₀ : 0 < V₀)
    (hS₀ : ∀ i, 0 < S₀ i)
    (hc_nonneg : ∀ i, 0 ≤ c i)
    (hX_min : ∀ i, -1 < X_min i)
    (hX_bnd : ∀ k < n, ∀ᵐ ω ∂P, ∀ i, X_min i ≤ X k ω i)
    (hsurv : ∀ i, c i ^ (1 / (n : ℝ)) - 1 < X_min i)
    (hK : K ∈ unitSimplex m) :
    ∀ᵐ ω ∂P, 0 < accountValueFromPrices V₀ (priceProcess S₀ X) K c n ω := by
  have hae : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range n, ∀ i, X_min i ≤ X k ω i :=
    (ae_ball_iff (Finset.range n).countable_toSet).mpr fun k hk ↦
      hX_bnd k (Finset.mem_range.mp hk)
  filter_upwards [hae] with ω hω
  rw [accountValueFromPrices_eq_mul_feeAdjusted V₀ S₀ X K c n ω (fun i ↦ (hS₀ i).ne') hK,
    ← portfolioGrossReturn_feeAdjustedGrossReturn_eq X K c n ω hK]
  refine mul_pos ?_ hV₀
  refine ProbabilityTheory.portfolioGrossReturn_pos (Optimization.mem_piStdSimplex_iff.mp hK)
    fun i ↦ ?_
  rw [feeAdjustedGrossReturn_eq_prod_sub X c n i ω]
  have hmin_nonneg : 0 ≤ 1 + X_min i := by linarith [hX_min i]
  have hprod : (1 + X_min i) ^ n ≤ ∏ k ∈ Finset.range n, (1 + X k ω i) := by
    calc (1 + X_min i) ^ n
        = ∏ _k ∈ Finset.range n, (1 + X_min i) := by
          rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ k ∈ Finset.range n, (1 + X k ω i) := by
          gcongr with k hk
          linarith [hω k hk i]
  linarith [survivalPos_of_threshold hn (hc_nonneg i) (hsurv i)]

/-- Under the hypotheses of `survival_trades_under_costs`, the survival event
`{ω | 0 < accountValueFromPrices V₀ (priceProcess S₀ X) K c n ω}` has probability `1`. -/
theorem measure_accountValue_pos_eq_one {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {V₀ : ℝ} {S₀ : Fin m → ℝ} {X : ℕ → Ω → Fin m → ℝ}
    {X_min c K : Fin m → ℝ} {n : ℕ}
    (hn : 1 ≤ n)
    (hV₀ : 0 < V₀)
    (hS₀ : ∀ i, 0 < S₀ i)
    (hc_nonneg : ∀ i, 0 ≤ c i)
    (hX_min : ∀ i, -1 < X_min i)
    (hX_bnd : ∀ k < n, ∀ᵐ ω ∂P, ∀ i, X_min i ≤ X k ω i)
    (hsurv : ∀ i, c i ^ (1 / (n : ℝ)) - 1 < X_min i)
    (hK : K ∈ unitSimplex m) :
    P {ω | 0 < accountValueFromPrices V₀ (priceProcess S₀ X) K c n ω} = 1 := by
  have hae := survival_trades_under_costs hn hV₀ hS₀ hc_nonneg hX_min hX_bnd hsurv hK
  have hnull : NullMeasurableSet
      {ω | 0 < accountValueFromPrices V₀ (priceProcess S₀ X) K c n ω} P :=
    NullMeasurableSet.of_compl (NullMeasurableSet.of_null (ae_iff.mp hae))
  exact (mem_ae_iff_prob_eq_one₀ hnull).mp hae

/-- Real-valued probability version of `measure_accountValue_pos_eq_one`. -/
theorem measureReal_accountValue_pos_eq_one {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {V₀ : ℝ} {S₀ : Fin m → ℝ} {X : ℕ → Ω → Fin m → ℝ}
    {X_min c K : Fin m → ℝ} {n : ℕ}
    (hn : 1 ≤ n)
    (hV₀ : 0 < V₀)
    (hS₀ : ∀ i, 0 < S₀ i)
    (hc_nonneg : ∀ i, 0 ≤ c i)
    (hX_min : ∀ i, -1 < X_min i)
    (hX_bnd : ∀ k < n, ∀ᵐ ω ∂P, ∀ i, X_min i ≤ X k ω i)
    (hsurv : ∀ i, c i ^ (1 / (n : ℝ)) - 1 < X_min i)
    (hK : K ∈ unitSimplex m) :
    P.real {ω | 0 < accountValueFromPrices V₀ (priceProcess S₀ X) K c n ω} = 1 := by
  rw [measureReal_def,
    measure_accountValue_pos_eq_one hn hV₀ hS₀ hc_nonneg hX_min hX_bnd hsurv hK,
    ENNReal.toReal_one]

/-- Single-period (`n = 1`) specialization of the survival threshold:
`c_i ^ (1 / 1) - 1 = c_i - 1`. -/
theorem survival_threshold_one {c_i : ℝ} (hc : 0 ≤ c_i) :
    c_i ^ (1 / ((1 : ℕ) : ℝ)) - 1 = c_i - 1 := by
  rcases hc.eq_or_lt with rfl | _
  · simp
  · rw [Nat.cast_one, div_one, Real.rpow_one]

/-- Asymptotic buy-and-hold survival limit (`n → ∞`): if `0 < c_i` and
`c_i ^ (1 / (n : ℝ)) - 1 < X_min i` for all `n ≥ 1`, then `0 ≤ X_min i`. -/
theorem nonneg_of_forall_survival_threshold {m : ℕ} {c_i : ℝ}
    {X_min : Fin m → ℝ} {i : Fin m}
    (hc : 0 < c_i)
    (h : ∀ n : ℕ, 1 ≤ n → c_i ^ (1 / (n : ℝ)) - 1 < X_min i) :
    0 ≤ X_min i := by
  have hexp : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr fun n ↦
      (one_div (n : ℝ)).symm
  have htend : Tendsto (fun n : ℕ ↦ c_i ^ (1 / (n : ℝ)) - 1) atTop (𝓝 (c_i ^ (0 : ℝ) - 1)) :=
    ((tendsto_const_nhds (x := c_i)).rpow hexp (Or.inl hc.ne')).sub_const 1
  rw [Real.rpow_zero, sub_self] at htend
  exact le_of_tendsto htend (eventually_atTop.mpr ⟨1, fun n hn ↦ (h n hn).le⟩)

end SurvivalSufficiency

/-! ### Necessary survival condition via Markov's inequality -/

section SurvivalNecessity

/-- Under i.i.d. returns with integrable single-period gross return `1 + X 0 ω i`, the expected
`n`-period gross compound return equals `(1 + ∫ ω, X 0 ω i ∂P) ^ n`. -/
theorem integral_prod_one_add_eq_pow {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → Fin m → ℝ} {n : ℕ} {i : Fin m}
    (hX_indep : ProbabilityTheory.iIndepFun X P)
    (hX_ident : ∀ k, ProbabilityTheory.IdentDistrib (X k) (X 0) P P)
    (hX_meas : ∀ k, Measurable (X k))
    (hX_int : Integrable (fun ω ↦ 1 + X 0 ω i) P) :
    ∫ ω, ∏ k ∈ Finset.range n, (1 + X k ω i) ∂P = (1 + ∫ ω, X 0 ω i ∂P) ^ n := by
  have hg_meas : Measurable (fun v : Fin m → ℝ ↦ 1 + v i) :=
    measurable_const.add (measurable_pi_apply i)
  rw [integral_prod_comp_eq_pow hX_indep hX_ident hX_meas hg_meas n]
  have hX₀_eq : (fun ω ↦ X 0 ω i) = fun ω ↦ (1 + X 0 ω i) - 1 := by
    ext ω
    ring
  have hX₀_int : Integrable (fun ω ↦ X 0 ω i) P :=
    hX₀_eq ▸ hX_int.sub (integrable_const (1 : ℝ))
  rw [integral_add (integrable_const (1 : ℝ)) hX₀_int, integral_const, probReal_univ,
    smul_eq_mul, mul_one]

/-- Necessary condition for almost-sure survival under transaction costs: if `0 < V₀`, `0 < S₀ i`,
`0 < c i`, returns are i.i.d. and bounded with `-1 < X_min i`, `K ∈ unitSimplex m`, and
`P {ω | 0 < accountValueFromPrices V₀ (priceProcess S₀ X) K c n ω} = 1`, then
`0 ≤ ∑ i, K i * ((1 + ∫ ω, X 0 ω i ∂P) ^ n - c i)`. -/
theorem necessary_survival_condition {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {V₀ : ℝ} {S₀ : Fin m → ℝ} {X : ℕ → Ω → Fin m → ℝ}
    {X_min X_max c K : Fin m → ℝ} {n : ℕ}
    (hV₀ : 0 < V₀)
    (hS₀ : ∀ i, 0 < S₀ i)
    (hc_pos : ∀ i, 0 < c i)
    (hX_indep : ProbabilityTheory.iIndepFun X P)
    (hX_ident : ∀ k, ProbabilityTheory.IdentDistrib (X k) (X 0) P P)
    (hX_meas : ∀ k, Measurable (X k))
    (hX_min : ∀ i, -1 < X_min i)
    (hX_bnd : ∀ k, ∀ᵐ ω ∂P, ∀ i, X_min i ≤ X k ω i ∧ X k ω i ≤ X_max i)
    (hK : K ∈ unitSimplex m)
    (hsurvP : P {ω | 0 < accountValueFromPrices V₀ (priceProcess S₀ X) K c n ω} = 1) :
    0 ≤ ∑ i, K i * ((1 + ∫ ω, X 0 ω i ∂P) ^ n - c i) := by
  let Y : Ω → ℝ := fun ω ↦ ∑ i, K i * ∏ k ∈ Finset.range n, (1 + X k ω i)
  let a : ℝ := ∑ i, K i * c i
  have ha_pos : 0 < a := by
    simpa [a, ProbabilityTheory.portfolioGrossReturn_apply] using
      ProbabilityTheory.portfolioGrossReturn_pos (Optimization.mem_piStdSimplex_iff.mp hK)
        (R := fun i (_ : Unit) ↦ c i) (ω := ()) hc_pos
  have hY_meas : Measurable Y :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul (measurable_prod_one_add hX_meas n i)
  have hY_nonneg : 0 ≤ᵐ[P] Y := by
    filter_upwards [ae_all_iff.mpr hX_bnd] with ω hω
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (nonneg_of_mem_unitSimplex hK i) ?_
    exact Finset.prod_nonneg fun k _ ↦ by linarith [hX_min i, (hω k i).1]
  have hterm_int : ∀ i, Integrable (fun ω ↦ K i * ∏ k ∈ Finset.range n, (1 + X k ω i)) P := by
    intro i
    have hm_i : AEStronglyMeasurable
        (fun ω ↦ K i * ∏ k ∈ Finset.range n, (1 + X k ω i)) P :=
      (measurable_const.mul (measurable_prod_one_add hX_meas n i)).aestronglyMeasurable
    refine (integrable_const (K i * (1 + X_max i) ^ n)).mono' hm_i ?_
    filter_upwards [ae_all_iff.mpr hX_bnd] with ω hω
    have hmin_nonneg : 0 ≤ 1 + X_min i := by linarith [hX_min i]
    have hprod_nonneg : 0 ≤ ∏ k ∈ Finset.range n, (1 + X k ω i) :=
      Finset.prod_nonneg fun k _ ↦ hmin_nonneg.trans (by linarith [(hω k i).1])
    have hprod_le : ∏ k ∈ Finset.range n, (1 + X k ω i) ≤ (1 + X_max i) ^ n := by
      calc ∏ k ∈ Finset.range n, (1 + X k ω i)
          ≤ ∏ _k ∈ Finset.range n, (1 + X_max i) := by
            gcongr with k hk
            · intro k _
              exact hmin_nonneg.trans (by linarith [(hω k i).1])
            · exact (hω k i).2
        _ = (1 + X_max i) ^ n := by rw [Finset.prod_const, Finset.card_range]
    have hval_nonneg : 0 ≤ K i * ∏ k ∈ Finset.range n, (1 + X k ω i) :=
      mul_nonneg (nonneg_of_mem_unitSimplex hK i) hprod_nonneg
    rw [Real.norm_eq_abs, abs_of_nonneg hval_nonneg]
    exact mul_le_mul_of_nonneg_left hprod_le (nonneg_of_mem_unitSimplex hK i)
  have hY_int : Integrable Y P := integrable_finsetSum Finset.univ fun i _ ↦ hterm_int i
  have hV_eq : ∀ ω, accountValueFromPrices V₀ (priceProcess S₀ X) K c n ω = (Y ω - a) * V₀ := by
    intro ω
    rw [accountValueFromPrices_eq_mul_feeAdjusted V₀ S₀ X K c n ω (fun i ↦ (hS₀ i).ne') hK,
      ← portfolioGrossReturn_feeAdjustedGrossReturn_eq X K c n ω hK,
      ProbabilityTheory.portfolioGrossReturn_apply]
    have hsum : (∑ i, K i * feeAdjustedGrossReturn X c n i ω) = Y ω - a := by
      simp_rw [feeAdjustedGrossReturn_eq_prod_sub, mul_sub, Finset.sum_sub_distrib]
      rfl
    rw [hsum]
  have hV_meas : Measurable (accountValueFromPrices V₀ (priceProcess S₀ X) K c n) :=
    measurable_accountValueFromPrices V₀ S₀ hX_meas K c n
  have hae_pos : ∀ᵐ ω ∂P, 0 < accountValueFromPrices V₀ (priceProcess S₀ X) K c n ω :=
    (mem_ae_iff_prob_eq_one (measurableSet_lt measurable_const hV_meas)).mpr hsurvP
  have hae_ge : ∀ᵐ ω ∂P, a ≤ Y ω := by
    filter_upwards [hae_pos] with ω hω
    rw [hV_eq ω] at hω
    have hsub_pos : 0 < Y ω - a := (mul_pos_iff_of_pos_right hV₀).mp hω
    linarith
  have hmeas_ge : P.real {ω | a ≤ Y ω} = 1 := by
    rw [measureReal_def,
      (mem_ae_iff_prob_eq_one (measurableSet_le measurable_const hY_meas)).mp hae_ge,
      ENNReal.toReal_one]
  have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg hY_nonneg hY_int a
  rw [hmeas_ge, mul_one] at hmarkov
  have hX₀_int : ∀ i, Integrable (fun ω ↦ 1 + X 0 ω i) P := by
    intro i
    have hm0 : AEStronglyMeasurable (fun ω ↦ 1 + X 0 ω i) P :=
      (measurable_const.add ((measurable_pi_apply i).comp (hX_meas 0))).aestronglyMeasurable
    refine (integrable_const (1 + X_max i)).mono' hm0 ?_
    filter_upwards [hX_bnd 0] with ω hω
    have hnonneg : 0 ≤ 1 + X 0 ω i := by linarith [hX_min i, (hω i).1]
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    linarith [(hω i).2]
  have hY_int_eq : ∫ ω, Y ω ∂P = ∑ i, K i * (1 + ∫ ω, X 0 ω i ∂P) ^ n := by
    dsimp only [Y]
    rw [integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul,
      integral_prod_one_add_eq_pow hX_indep hX_ident hX_meas (hX₀_int i)]
  have ha_le : a ≤ ∑ i, K i * (1 + ∫ ω, X 0 ω i ∂P) ^ n := hY_int_eq ▸ hmarkov
  have hone_le : 1 ≤ (∑ i, K i * (1 + ∫ ω, X 0 ω i ∂P) ^ n) / a :=
    (le_div_iff₀ ha_pos).mpr (by simpa using ha_le)
  have ha_le' : a ≤ ∑ i, K i * (1 + ∫ ω, X 0 ω i ∂P) ^ n := by
    simpa using (le_div_iff₀ ha_pos).mp hone_le
  have hdiff : 0 ≤ (∑ i, K i * (1 + ∫ ω, X 0 ω i ∂P) ^ n) - a := sub_nonneg.mpr ha_le'
  simpa [a, Finset.sum_sub_distrib, mul_sub] using hdiff

end SurvivalNecessity

end Papers.arxiv_2301_02754
