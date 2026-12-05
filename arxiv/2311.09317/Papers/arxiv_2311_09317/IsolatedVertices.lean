module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mindaugas Bloznelis, Dominykas Marma, and Rimantas Vaicekauskas, "Connectivity threshold for
superpositions of Bernoulli random graphs. II", arXiv:2311.09317,
https://arxiv.org/abs/2311.09317. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2311_09317.IsolatedMoments

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Isolated-Vertex Poisson Convergence and Zero-One Laws

Formalization of the isolated-vertex factorial-moment, Poisson convergence, and zero-one law
results from Bloznelis, Marma, and Vaicekauskas (`arXiv:2311.09317`, Lemmas 2 and 2*), together
with the `λ^* → ±∞` isolated-vertex zero-one laws (all proved under standard Lean axioms):

1. **Factorial moments, `Lemma \ref{Lemma_2*}`, and `Lemma \ref{Lemma_2}`**:
   `log_prod_allIsolated_add_tendsto_zero`,
   `isolatedVertexCount_factorialMoment_ratio_tendsto_one`, `lemma2_star_factorialMoment`,
   `lemma2_star`, `lemma2_star_eq_zero`, `lemma2_factorialMoment`, `lemma2`, and `lemma2_eq_zero`.
2. **Isolated-vertex zero-one laws**: `isolatedVertexCount_pos_tendsto_zero_of_lambdaStar_atBot` and
   `connected_tendsto_zero_of_lambdaStar_atTop`.

## Source correspondence

Corresponds to `Lemma \ref{Lemma_2}` and `Lemma \ref{Lemma_2*}` in
`main.tex`, as well as the `λ^* → ±∞` isolated-vertex arguments
underlying Theorems 1 and 2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_09317

open Filter Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators BoundedContinuousFunction ENNReal Nat ProbabilityTheory Topology
open scoped unitInterval

/-! ### 1. Factorial moments, `Lemma \ref{Lemma_2*}`, and `Lemma \ref{Lemma_2}` -/

section PoissonConvergence

/-- Product asymptotic for `∏ i, P(allIsolated (initFinset n r))` (`1 ≤ r`):
the product is eventually strictly positive and its log plus `r * (m / n) * κ_n` tends to `0`. -/
theorem log_prod_allIsolated_add_tendsto_zero {r : ℕ} (hr : 1 ≤ r)
    {P : Measure (ℕ × unitInterval)} [IsProbabilityMeasure P]
    (hintP : Integrable sizeDegLogWeight P)
    {m : ℕ → ℕ} (μ : (n : ℕ) → Fin (m n) → Measure (ℕ × unitInterval))
    [∀ n i, IsProbabilityMeasure (μ n i)]
    (hsupp : ∀ n i, μ n i {p | n < p.1} = 0)
    (hweak : ∀ f : (ℕ × unitInterval) →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ p, f p ∂(communityAvgMeasure (μ n))) atTop (𝓝 (∫ p, f p ∂P)))
    (hmom : Tendsto (fun n ↦ ∫ p, sizeDegLogWeight p ∂(communityAvgMeasure (μ n)))
      atTop (𝓝 (∫ p, sizeDegLogWeight p ∂P)))
    (hm_top : Tendsto m atTop atTop)
    {C : ℝ} (hm_bd : ∀ᶠ n in atTop, (m n : ℝ) ≤ C * (n : ℝ) * Real.log (n : ℝ)) :
    (∀ᶠ n in atTop, 0 < ∏ i : Fin (m n),
      (randomCommunityLaw n (μ n i)).real {G | allIsolated (initFinset n r) G}) ∧
    Tendsto (fun n ↦
      Real.log (∏ i : Fin (m n),
        (randomCommunityLaw n (μ n i)).real {G | allIsolated (initFinset n r) G}) +
        (r : ℝ) * ((m n : ℝ) / (n : ℝ)) * communityKappa (communityAvgMeasure (μ n)))
      atTop (𝓝 0) := by
  let p_i : (n : ℕ) → Fin (m n) → ℝ := fun n i ↦
    (randomCommunityLaw n (μ n i)).real {G | allIsolated (initFinset n r) G}
  let a : (n : ℕ) → Fin (m n) → ℝ := fun n i ↦ (r : ℝ) / (n : ℝ) * communityKappa (μ n i)
  let Δ : (n : ℕ) → Fin (m n) → ℝ := fun n i ↦
    ∫ p, ((p.1.descFactorial 2 : ℝ) * communityDegreeProb p.1 (p.2 : ℝ)) ∂(μ n i)
  let err : ℕ → ℝ := fun n ↦
    2 * (r : ℝ) ^ 2 * ((∑ i : Fin (m n), Δ n i) / (n : ℝ) ^ 2) +
      2 * (r : ℝ) ^ 2 * ((∑ i : Fin (m n), (communityKappa (μ n i)) ^ 2) / (n : ℝ) ^ 2)
  have herr_tendsto : Tendsto err atTop (𝓝 0) := by
    have ht1 := (tendsto_sum_pair_moment_div_n_sq hintP μ hsupp hweak hmom hm_top
      hm_bd).const_mul (2 * (r : ℝ) ^ 2)
    have ht2 := (tendsto_sum_communityKappa_sq_div_n_sq hintP μ hsupp hweak hmom hm_top
      hm_bd).const_mul (2 * (r : ℝ) ^ 2)
    simpa only [mul_zero, add_zero] using ht1.add ht2
  have hε : (0 : ℝ) < 1 / (4 * (r : ℝ) ^ 2) := by positivity
  have hunif := uniform_kappa_and_pair_div_n_tendsto_zero hintP μ hsupp hweak hmom hm_top hm_bd
    (1 / (4 * (r : ℝ) ^ 2)) hε
  have hmain : ∀ᶠ n in atTop,
      0 < (∏ i : Fin (m n), p_i n i) ∧
      |Real.log (∏ i : Fin (m n), p_i n i) +
        (r : ℝ) * ((m n : ℝ) / (n : ℝ)) * communityKappa (communityAvgMeasure (μ n))| ≤
          err n := by
    filter_upwards [eventually_ge_atTop (max r 2), hm_top.eventually_ge_atTop 1, hunif] with
      n hn_max hm1 hbound
    have hrn : r ≤ n := (le_max_left r 2).trans hn_max
    have hn2 : 2 ≤ n := (le_max_right r 2).trans hn_max
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hr1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hr_ne : (r : ℝ) ≠ 0 := by positivity
    have hcoeff_le : (r.choose 2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ (r : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
      have hnum : 2 * (r.choose 2 : ℝ) ≤ (r : ℝ) ^ 2 := by
        have hnat : 2 * r.choose 2 ≤ r ^ 2 := by
          rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self r).two_dvd, sq]
          exact Nat.mul_le_mul_left r (Nat.sub_le r 1)
        exact_mod_cast hnat
      have hden : (n : ℝ) ^ 2 ≤ 2 * ((n : ℝ) * ((n : ℝ) - 1)) := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        nlinarith
      have hden1 : 0 < (n : ℝ) * ((n : ℝ) - 1) := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        nlinarith
      rw [div_le_div_iff₀ hden1 (sq_pos_of_pos hn_pos)]
      calc (r.choose 2 : ℝ) * (n : ℝ) ^ 2
          ≤ (r.choose 2 : ℝ) * (2 * ((n : ℝ) * ((n : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_left hden (Nat.cast_nonneg _)
        _ = (2 * (r.choose 2 : ℝ)) * ((n : ℝ) * ((n : ℝ) - 1)) := by ring
        _ ≤ (r : ℝ) ^ 2 * ((n : ℝ) * ((n : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_right hnum hden1.le
    have hp_pos : ∀ i : Fin (m n), 0 < p_i n i := fun i ↦ by
      have hlo := (randomCommunityLaw_real_allIsolated_bounds_of_supp hn2 hrn (μ n i)
        (hsupp n i)).1
      have ha_eq : (r : ℝ) * (communityKappa (μ n i) / (n : ℝ)) = a n i := by dsimp [a]; ring
      have ha_le : a n i ≤ 1 / 4 := by
        have hk := (hbound i).1
        have hmul := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg r)
        have hr_le : (r : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
        calc a n i = (r : ℝ) * (communityKappa (μ n i) / (n : ℝ)) := ha_eq.symm
          _ ≤ (r : ℝ) * (1 / (4 * (r : ℝ) ^ 2)) := hmul
          _ ≤ (r : ℝ) ^ 2 * (1 / (4 * (r : ℝ) ^ 2)) := by nlinarith
          _ = 1 / 4 := by field_simp [hr_ne]
      linarith [hlo, ha_eq]
    have hlog_eq : Real.log (∏ i : Fin (m n), p_i n i) = ∑ i : Fin (m n), Real.log (p_i n i) :=
      Real.log_prod fun i _ ↦ (hp_pos i).ne'
    have hsum_a : ∑ i : Fin (m n), a n i =
        (r : ℝ) * ((m n : ℝ) / (n : ℝ)) * communityKappa (communityAvgMeasure (μ n)) := by
      have havg : communityKappa (communityAvgMeasure (μ n)) =
          (m n : ℝ)⁻¹ * ∑ i : Fin (m n), communityKappa (μ n i) := by
        simp_rw [communityKappa_def]
        exact integral_communityAvgMeasure (μ n)
          fun i ↦ integrable_kappa_integrand_of_supp (hsupp n i)
      have hm_ne : (m n : ℝ) ≠ 0 := by exact_mod_cast (by omega : m n ≠ 0)
      calc ∑ i : Fin (m n), a n i
          = ((r : ℝ) / (n : ℝ)) * ∑ i : Fin (m n), communityKappa (μ n i) := by
              rw [← Finset.mul_sum]
        _ = (r : ℝ) * ((m n : ℝ) / (n : ℝ)) * communityKappa (communityAvgMeasure (μ n)) := by
              rw [havg]; field_simp [hm_ne]
    have hterm : ∀ i : Fin (m n), |Real.log (p_i n i) + a n i| ≤
        2 * (r : ℝ) ^ 2 * (Δ n i / (n : ℝ) ^ 2) +
          2 * (r : ℝ) ^ 2 * ((communityKappa (μ n i)) ^ 2 / (n : ℝ) ^ 2) := fun i ↦ by
      have hbd_i := randomCommunityLaw_real_allIsolated_bounds_of_supp hn2 hrn (μ n i) (hsupp n i)
      have hup_i := randomCommunityLaw_real_allIsolated_upper_descFactorial_of_supp hn2 hrn (μ n i)
        (hsupp n i)
      let b : ℝ := p_i n i - (1 - a n i)
      let t : ℝ := p_i n i - 1
      have ha_nn : 0 ≤ a n i := by
        have hk_nn : 0 ≤ communityKappa (μ n i) := by
          rw [communityKappa_def]
          exact integral_nonneg fun p ↦
            mul_nonneg (Nat.cast_nonneg _) (communityDegreeProb_nonneg _ p.2.2.1 p.2.2.2)
        dsimp [a]; positivity
      have ha_eq : (r : ℝ) * (communityKappa (μ n i) / (n : ℝ)) = a n i := by dsimp [a]; ring
      have ha_le : a n i ≤ 1 / 4 := by
        have hk := (hbound i).1
        have hmul := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg r)
        have hr_le : (r : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
        calc a n i = (r : ℝ) * (communityKappa (μ n i) / (n : ℝ)) := ha_eq.symm
          _ ≤ (r : ℝ) * (1 / (4 * (r : ℝ) ^ 2)) := hmul
          _ ≤ (r : ℝ) ^ 2 * (1 / (4 * (r : ℝ) ^ 2)) := by nlinarith
          _ = 1 / 4 := by field_simp [hr_ne]
      have hb_nn : 0 ≤ b := by
        dsimp [b, p_i]
        rw [← ha_eq]
        linarith [hbd_i.1]
      have hΔ_nn : 0 ≤ Δ n i := integral_nonneg fun p ↦
        mul_nonneg (Nat.cast_nonneg _) (communityDegreeProb_nonneg _ p.2.2.1 p.2.2.2)
      have hb_le_Δ : b ≤ (r : ℝ) ^ 2 * (Δ n i / (n : ℝ) ^ 2) := by
        have hup_i' : p_i n i ≤
            1 - a n i + ((r.choose 2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) * Δ n i := by
          dsimp only [p_i, Δ]
          rw [← ha_eq]
          exact hup_i
        have hb1 : b ≤ ((r.choose 2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) * Δ n i := by
          dsimp only [b]
          linarith [hup_i']
        exact hb1.trans ((mul_le_mul_of_nonneg_right hcoeff_le hΔ_nn).trans_eq (by ring))
      have hb_le_quarter : b ≤ 1 / 4 := by
        calc b ≤ (r : ℝ) ^ 2 * (Δ n i / (n : ℝ) ^ 2) := hb_le_Δ
          _ ≤ (r : ℝ) ^ 2 * (1 / (4 * (r : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left (hbound i).2 (sq_nonneg _)
          _ = 1 / 4 := by field_simp [hr_ne]
      have ht_eq : t = -a n i + b := by dsimp [t, b]; ring
      have ht_ge : -(1 / 2 : ℝ) ≤ t := by linarith
      have ht_gt : -1 < t := by linarith
      have hp_eq : p_i n i = 1 + t := by dsimp [t]; ring
      have hlog_lo := sub_sq_le_log_one_add ht_ge
      have hlog_hi := log_one_add_le ht_gt
      rw [← hp_eq] at hlog_lo hlog_hi
      have hsq_le : t ^ 2 ≤ 2 * (a n i) ^ 2 + 2 * b ^ 2 := by
        have : 0 ≤ (a n i + b) ^ 2 := sq_nonneg _
        nlinarith [ht_eq]
      have hb_sq : 2 * b ^ 2 ≤ b := by nlinarith
      have h_abs : |Real.log (p_i n i) + a n i| ≤ 2 * b + 2 * (a n i) ^ 2 := by
        rw [abs_le]
        constructor <;> linarith
      have ha_sq : (a n i) ^ 2 = (r : ℝ) ^ 2 * ((communityKappa (μ n i)) ^ 2 / (n : ℝ) ^ 2) := by
        dsimp [a]; ring
      calc |Real.log (p_i n i) + a n i|
          ≤ 2 * b + 2 * (a n i) ^ 2 := h_abs
        _ ≤ 2 * ((r : ℝ) ^ 2 * (Δ n i / (n : ℝ) ^ 2)) +
              2 * ((r : ℝ) ^ 2 * ((communityKappa (μ n i)) ^ 2 / (n : ℝ) ^ 2)) := by
            linarith [hb_le_Δ, ha_sq]
        _ = 2 * (r : ℝ) ^ 2 * (Δ n i / (n : ℝ) ^ 2) +
              2 * (r : ℝ) ^ 2 * ((communityKappa (μ n i)) ^ 2 / (n : ℝ) ^ 2) := by ring
    refine ⟨Finset.prod_pos fun i _ ↦ hp_pos i, ?_⟩
    rw [hlog_eq, ← hsum_a, ← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div,
      ← Finset.sum_div]
  refine ⟨hmain.mono fun _ h ↦ h.1, ?_⟩
  have hzero : Tendsto (fun n ↦ |Real.log (∏ i : Fin (m n), p_i n i) +
      (r : ℝ) * ((m n : ℝ) / (n : ℝ)) * communityKappa (communityAvgMeasure (μ n))|)
      atTop (𝓝 0) :=
    squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      (hmain.mono fun _ h ↦ h.2) herr_tendsto
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  simpa only [Real.norm_eq_abs] using hzero

/-- Asymptotic ratio of the `r`-th falling factorial moment of `isolatedVertexCount` to
`exp (r * λ^*_{n,m})`. -/
theorem isolatedVertexCount_factorialMoment_ratio_tendsto_one (r : ℕ)
    {P : Measure (ℕ × unitInterval)} [IsProbabilityMeasure P]
    (hintP : Integrable sizeDegLogWeight P)
    {m : ℕ → ℕ} (μ : (n : ℕ) → Fin (m n) → Measure (ℕ × unitInterval))
    [∀ n i, IsProbabilityMeasure (μ n i)]
    (hsupp : ∀ n i, μ n i {p | n < p.1} = 0)
    (hweak : ∀ f : (ℕ × unitInterval) →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ p, f p ∂(communityAvgMeasure (μ n))) atTop (𝓝 (∫ p, f p ∂P)))
    (hmom : Tendsto (fun n ↦ ∫ p, sizeDegLogWeight p ∂(communityAvgMeasure (μ n)))
      atTop (𝓝 (∫ p, sizeDegLogWeight p ∂P)))
    (hm_top : Tendsto m atTop atTop)
    {C : ℝ} (hm_bd : ∀ᶠ n in atTop, (m n : ℝ) ≤ C * (n : ℝ) * Real.log (n : ℝ)) :
    Tendsto (fun n ↦
      factorialMoment (fun G ↦ (isolatedVertexCount G : ℝ)) r
        (superpositionGraphLaw n (m n) (μ n)) *
        Real.exp (-((r : ℝ) * communityLambdaStar n (m n) (μ n)))) atTop (𝓝 1) := by
  cases r with
  | zero =>
    simp
  | succ r' =>
    have hr : 1 ≤ r' + 1 := Nat.succ_pos r'
    obtain ⟨hpos, hlog⟩ :=
      log_prod_allIsolated_add_tendsto_zero hr hintP μ hsupp hweak hmom hm_top hm_bd
    have hexp : Tendsto (fun n ↦ Real.exp (Real.log (∏ i : Fin (m n),
          (randomCommunityLaw n (μ n i)).real {G | allIsolated (initFinset n (r' + 1)) G}) +
        ((r' + 1 : ℕ) : ℝ) * ((m n : ℝ) / (n : ℝ)) *
          communityKappa (communityAvgMeasure (μ n)))) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.exp_zero] using
        Real.continuous_exp.continuousAt.tendsto.comp hlog
    have hfac := tendsto_descFactorial_div_pow (r' + 1)
    have hprod := hfac.mul hexp
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hpos] with n hn1 hprod_pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hnpow : (n : ℝ) ^ (r' + 1) =
        Real.exp (((r' + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) := by
      rw [Real.exp_nat_mul, Real.exp_log hn_pos]
    rw [factorialMoment_isolatedVertexCount, superpositionGraphLaw_real_allIsolated,
      communityLambdaStar_def]
    let Pprod : ℝ := ∏ i : Fin (m n),
      (randomCommunityLaw n (μ n i)).real {G | allIsolated (initFinset n (r' + 1)) G}
    have h1 : Real.exp (Real.log Pprod) = Pprod := Real.exp_log hprod_pos
    have hexp_alg : Real.exp (-(((r' + 1 : ℕ) : ℝ) * Real.log (n : ℝ))) *
        Real.exp (Real.log Pprod +
          ((r' + 1 : ℕ) : ℝ) * ((m n : ℝ) / (n : ℝ)) *
            communityKappa (communityAvgMeasure (μ n))) =
        Pprod *
          Real.exp (-(((r' + 1 : ℕ) : ℝ) * (Real.log (n : ℝ) -
            ((m n : ℝ) / (n : ℝ)) * communityKappa (communityAvgMeasure (μ n))))) := by
      calc Real.exp (-(((r' + 1 : ℕ) : ℝ) * Real.log (n : ℝ))) *
            Real.exp (Real.log Pprod +
              ((r' + 1 : ℕ) : ℝ) * ((m n : ℝ) / (n : ℝ)) *
                communityKappa (communityAvgMeasure (μ n)))
          = Real.exp (Real.log Pprod +
              -(((r' + 1 : ℕ) : ℝ) * (Real.log (n : ℝ) -
                ((m n : ℝ) / (n : ℝ)) * communityKappa (communityAvgMeasure (μ n))))) := by
            rw [← Real.exp_add]
            congr 1
            ring
        _ = Pprod *
            Real.exp (-(((r' + 1 : ℕ) : ℝ) * (Real.log (n : ℝ) -
              ((m n : ℝ) / (n : ℝ)) * communityKappa (communityAvgMeasure (μ n))))) := by
            rw [Real.exp_add, h1]
    change (n.descFactorial (r' + 1) : ℝ) / (n : ℝ) ^ (r' + 1) *
        Real.exp (Real.log Pprod +
          ((r' + 1 : ℕ) : ℝ) * ((m n : ℝ) / (n : ℝ)) *
            communityKappa (communityAvgMeasure (μ n))) =
      (n.descFactorial (r' + 1) : ℝ) * Pprod *
        Real.exp (-(((r' + 1 : ℕ) : ℝ) * (Real.log (n : ℝ) -
          ((m n : ℝ) / (n : ℝ)) * communityKappa (communityAvgMeasure (μ n)))))
    rw [hnpow, div_eq_mul_inv, ← Real.exp_neg, mul_assoc, hexp_alg, ← mul_assoc]

private lemma eventually_m_le_of_kappa_pos_of_lambdaStar_ge {P : Measure (ℕ × unitInterval)}
    [IsProbabilityMeasure P] (hintP : Integrable sizeDegLogWeight P) (hα : 0 < communityAlpha P)
    {m : ℕ → ℕ} (μ : (n : ℕ) → Fin (m n) → Measure (ℕ × unitInterval))
    [∀ n i, IsProbabilityMeasure (μ n i)]
    (hsupp : ∀ n i, μ n i {p | n < p.1} = 0)
    (hweak : ∀ f : (ℕ × unitInterval) →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ p, f p ∂(communityAvgMeasure (μ n))) atTop (𝓝 (∫ p, f p ∂P)))
    (hmom : Tendsto (fun n ↦ ∫ p, sizeDegLogWeight p ∂(communityAvgMeasure (μ n)))
      atTop (𝓝 (∫ p, sizeDegLogWeight p ∂P)))
    (hm_top : Tendsto m atTop atTop)
    {B : ℝ} (hlam_ge : ∀ᶠ n in atTop, B ≤ communityLambdaStar n (m n) (μ n)) :
    ∀ᶠ n in atTop,
      (m n : ℝ) ≤ (4 / communityKappa P) * (n : ℝ) * Real.log (n : ℝ) := by
  have hκ_pos : 0 < communityKappa P := by
    have hint_w : Integrable
        (fun p : ℕ × unitInterval ↦ (p.1 : ℝ) * communityDegreeProb p.1 (p.2 : ℝ)) P :=
      (integrable_sizeDegWeight_of_integrable_logWeight hintP).congr
        (Filter.Eventually.of_forall fun p ↦ by
          dsimp only
          rw [sizeDegWeight_def, communityDegreeProb_def])
    exact communityKappa_pos_of_communityAlpha_pos hint_w hα
  have hκ_tend := tendsto_communityKappa_avgMeasure hintP μ hsupp hweak hmom hm_top
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlam_ge, hκ_tend.eventually (eventually_ge_nhds (half_lt_self hκ_pos)),
    hlog_top.eventually_ge_atTop (max (-B) 1), eventually_ge_atTop 2] with n hlam hκ hlog hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hκ2_pos : 0 < communityKappa P / 2 := half_pos hκ_pos
  rw [communityLambdaStar_def] at hlam
  have h1 : (communityKappa P / 2) * ((m n : ℝ) / (n : ℝ)) ≤
      ((m n : ℝ) / (n : ℝ)) * communityKappa (communityAvgMeasure (μ n)) := by
    have := mul_le_mul_of_nonneg_left hκ (by positivity : 0 ≤ (m n : ℝ) / (n : ℝ))
    linarith
  have h2 : ((m n : ℝ) / (n : ℝ)) * communityKappa (communityAvgMeasure (μ n)) ≤
      Real.log (n : ℝ) - B := by linarith
  have h3 : -B ≤ Real.log (n : ℝ) := (le_max_left _ _).trans hlog
  have h4 : (m n : ℝ) / (n : ℝ) ≤ (4 / communityKappa P) * Real.log (n : ℝ) := by
    have hle : (communityKappa P / 2) * ((m n : ℝ) / (n : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
      linarith
    rw [← le_div_iff₀' hκ2_pos] at hle
    exact hle.trans_eq (by field_simp [hκ_pos.ne']; ring)
  rw [div_le_iff₀ hn_pos] at h4
  linarith

/-- Non-i.i.d. isolated-vertex factorial moment convergence (`Lemma \ref{Lemma_2*}`,
`(\ref{2023-10-21})`). -/
theorem lemma2_star_factorialMoment
    {P : Measure (ℕ × unitInterval)} [IsProbabilityMeasure P]
    (hintP : Integrable sizeDegLogWeight P) (hα : 0 < communityAlpha P)
    {m : ℕ → ℕ} (μ : (n : ℕ) → Fin (m n) → Measure (ℕ × unitInterval))
    [∀ n i, IsProbabilityMeasure (μ n i)]
    (hsupp : ∀ n i, μ n i {p | n < p.1} = 0)
    (hweak : ∀ f : (ℕ × unitInterval) →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ p, f p ∂(communityAvgMeasure (μ n))) atTop (𝓝 (∫ p, f p ∂P)))
    (hmom : Tendsto (fun n ↦ ∫ p, sizeDegLogWeight p ∂(communityAvgMeasure (μ n)))
      atTop (𝓝 (∫ p, sizeDegLogWeight p ∂P)))
    (hm_top : Tendsto m atTop atTop)
    {c : ℝ} (hlam : Tendsto (fun n ↦ communityLambdaStar n (m n) (μ n)) atTop (𝓝 c))
    (r : ℕ) :
    Tendsto (fun n ↦
      factorialMoment (fun G ↦ (isolatedVertexCount G : ℝ)) r (superpositionGraphLaw n (m n) (μ n)))
      atTop (𝓝 ((Real.exp c) ^ r)) := by
  have hm_bd := eventually_m_le_of_kappa_pos_of_lambdaStar_ge hintP hα μ hsupp hweak hmom hm_top
    (hlam.eventually (eventually_ge_nhds (by linarith : c - 1 < c)))
  have hratio := isolatedVertexCount_factorialMoment_ratio_tendsto_one r hintP μ hsupp hweak hmom
    hm_top hm_bd
  have hexp : Tendsto (fun n ↦ Real.exp ((r : ℝ) * communityLambdaStar n (m n) (μ n)))
      atTop (𝓝 (Real.exp ((r : ℝ) * c))) :=
    (Real.continuous_exp.continuousAt.tendsto).comp (hlam.const_mul (r : ℝ))
  have hmul := hratio.mul hexp
  rw [one_mul, Real.exp_nat_mul] at hmul
  refine hmul.congr fun n ↦ ?_
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- Non-i.i.d. Poisson convergence for the isolated-vertex count (`Lemma \ref{Lemma_2*}`,
`main.tex:1644-1647`). -/
theorem lemma2_star
    {P : Measure (ℕ × unitInterval)} [IsProbabilityMeasure P]
    (hintP : Integrable sizeDegLogWeight P) (hα : 0 < communityAlpha P)
    {m : ℕ → ℕ} (μ : (n : ℕ) → Fin (m n) → Measure (ℕ × unitInterval))
    [∀ n i, IsProbabilityMeasure (μ n i)]
    (hsupp : ∀ n i, μ n i {p | n < p.1} = 0)
    (hweak : ∀ f : (ℕ × unitInterval) →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ p, f p ∂(communityAvgMeasure (μ n))) atTop (𝓝 (∫ p, f p ∂P)))
    (hmom : Tendsto (fun n ↦ ∫ p, sizeDegLogWeight p ∂(communityAvgMeasure (μ n)))
      atTop (𝓝 (∫ p, sizeDegLogWeight p ∂P)))
    (hm_top : Tendsto m atTop atTop)
    {c : ℝ} (hlam : Tendsto (fun n ↦ communityLambdaStar n (m n) (μ n)) atTop (𝓝 c)) :
    TendstoInDistribution (fun _ G ↦ isolatedVertexCount G) atTop id
      (fun n ↦ superpositionGraphLaw n (m n) (μ n))
      (poissonMeasure (Real.toNNReal (Real.exp c))) := by
  refine tendstoInDistribution_poissonMeasure_of_tendsto_factorialMoment
    (fun n ↦ (measurable_isolatedVertexCount n).aemeasurable)
    (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ Integrable.of_finite)
    (fun r ↦ ?_)
  simpa only [Real.coe_toNNReal (Real.exp c) (Real.exp_pos c).le] using
    lemma2_star_factorialMoment hintP hα μ hsupp hweak hmom hm_top hlam r

/-- Non-i.i.d. zero-isolated probability limit `P(Y_0 = 0) → exp (-exp c)`
(`Lemma \ref{Lemma_2*}`). -/
theorem lemma2_star_eq_zero
    {P : Measure (ℕ × unitInterval)} [IsProbabilityMeasure P]
    (hintP : Integrable sizeDegLogWeight P) (hα : 0 < communityAlpha P)
    {m : ℕ → ℕ} (μ : (n : ℕ) → Fin (m n) → Measure (ℕ × unitInterval))
    [∀ n i, IsProbabilityMeasure (μ n i)]
    (hsupp : ∀ n i, μ n i {p | n < p.1} = 0)
    (hweak : ∀ f : (ℕ × unitInterval) →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ p, f p ∂(communityAvgMeasure (μ n))) atTop (𝓝 (∫ p, f p ∂P)))
    (hmom : Tendsto (fun n ↦ ∫ p, sizeDegLogWeight p ∂(communityAvgMeasure (μ n)))
      atTop (𝓝 (∫ p, sizeDegLogWeight p ∂P)))
    (hm_top : Tendsto m atTop atTop)
    {c : ℝ} (hlam : Tendsto (fun n ↦ communityLambdaStar n (m n) (μ n)) atTop (𝓝 c)) :
    Tendsto (fun n ↦
      (superpositionGraphLaw n (m n) (μ n)).real {G | isolatedVertexCount G = 0})
      atTop (𝓝 (Real.exp (-Real.exp c))) := by
  have ht := tendsto_probReal_eq_zero_exp_of_tendsto_factorialMoment
    (P := fun n ↦ superpositionGraphLaw n (m n) (μ n))
    (Z := fun n G ↦ isolatedVertexCount G)
    (y := Real.toNNReal (Real.exp c))
    (fun n ↦ (measurable_isolatedVertexCount n).aemeasurable)
    (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ Integrable.of_finite)
    (fun r ↦ by
      simpa only [Real.coe_toNNReal (Real.exp c) (Real.exp_pos c).le] using
        lemma2_star_factorialMoment hintP hα μ hsupp hweak hmom hm_top hlam r)
  simpa only [Real.coe_toNNReal (Real.exp c) (Real.exp_pos c).le] using ht

private lemma iid_truncMeasure_weak {P : Measure (ℕ × unitInterval)} [IsProbabilityMeasure P]
    {m : ℕ → ℕ} (hm_top : Tendsto m atTop atTop) (f : (ℕ × unitInterval) →ᵇ ℝ) :
    Tendsto (fun n ↦ ∫ p, f p ∂(communityAvgMeasure (fun _ : Fin (m n) ↦ truncMeasure n P)))
      atTop (𝓝 (∫ p, f p ∂P)) := by
  have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (tendsto_truncMeasure P)) f
  refine ht.congr' ?_
  filter_upwards [hm_top.eventually_ge_atTop 1] with n hn
  rw [communityAvgMeasure_const (by omega)]
  rfl

private lemma iid_truncMeasure_mom {P : Measure (ℕ × unitInterval)}
    (hintP : Integrable sizeDegLogWeight P) {m : ℕ → ℕ} (hm_top : Tendsto m atTop atTop) :
    Tendsto (fun n ↦
      ∫ p, sizeDegLogWeight p ∂(communityAvgMeasure (fun _ : Fin (m n) ↦ truncMeasure n P)))
      atTop (𝓝 (∫ p, sizeDegLogWeight p ∂P)) := by
  refine (tendsto_integral_sizeDegLogWeight_truncMeasure hintP).congr' ?_
  filter_upwards [hm_top.eventually_ge_atTop 1] with n hn
  rw [communityAvgMeasure_const (by omega)]

private lemma iid_truncMeasure_lambdaStar {P : Measure (ℕ × unitInterval)} [IsProbabilityMeasure P]
    (hintP : Integrable sizeDegLogWeight P) (hα : 0 < communityAlpha P)
    {m : ℕ → ℕ} (hm_top : Tendsto m atTop atTop) {c : ℝ}
    (hlam : Tendsto (fun n ↦ communityLambda n (m n) P) atTop (𝓝 c)) :
    Tendsto (fun n ↦ communityLambdaStar n (m n) (fun _ ↦ truncMeasure n P)) atTop (𝓝 c) := by
  have htrunc := (tendsto_communityTruncLambda_iff_tendsto_communityLambda P hintP hα m c).mpr hlam
  refine htrunc.congr' ?_
  filter_upwards [hm_top.eventually_ge_atTop 1] with n hn
  exact (communityLambdaStar_truncMeasure (by omega) P).symm

/-- I.i.d. isolated-vertex factorial moment convergence (`Lemma \ref{Lemma_2}`,
`(\ref{2023-10-21})`). -/
theorem lemma2_factorialMoment
    {P : Measure (ℕ × unitInterval)} [IsProbabilityMeasure P]
    (hintP : Integrable sizeDegLogWeight P) (hα : 0 < communityAlpha P)
    {m : ℕ → ℕ} (hm_top : Tendsto m atTop atTop)
    {c : ℝ} (hlam : Tendsto (fun n ↦ communityLambda n (m n) P) atTop (𝓝 c))
    (r : ℕ) :
    Tendsto (fun n ↦
      factorialMoment (fun G ↦ (isolatedVertexCount G : ℝ)) r (iidSuperpositionGraphLaw n (m n) P))
      atTop (𝓝 ((Real.exp c) ^ r)) := by
  simp_rw [iidSuperpositionGraphLaw_eq_superpositionGraphLaw_truncMeasure]
  exact lemma2_star_factorialMoment hintP hα (fun n _ ↦ truncMeasure n P)
    (fun n _ ↦ truncMeasure_ae_le n P) (iid_truncMeasure_weak hm_top)
    (iid_truncMeasure_mom hintP hm_top) hm_top
    (iid_truncMeasure_lambdaStar hintP hα hm_top hlam) r

/-- I.i.d. Poisson convergence for the isolated-vertex count (`Lemma \ref{Lemma_2}`,
`main.tex:896-900`). -/
theorem lemma2
    {P : Measure (ℕ × unitInterval)} [IsProbabilityMeasure P]
    (hintP : Integrable sizeDegLogWeight P) (hα : 0 < communityAlpha P)
    {m : ℕ → ℕ} (hm_top : Tendsto m atTop atTop)
    {c : ℝ} (hlam : Tendsto (fun n ↦ communityLambda n (m n) P) atTop (𝓝 c)) :
    TendstoInDistribution (fun _ G ↦ isolatedVertexCount G) atTop id
      (fun n ↦ iidSuperpositionGraphLaw n (m n) P)
      (poissonMeasure (Real.toNNReal (Real.exp c))) := by
  simp_rw [iidSuperpositionGraphLaw_eq_superpositionGraphLaw_truncMeasure]
  exact lemma2_star hintP hα (fun n _ ↦ truncMeasure n P)
    (fun n _ ↦ truncMeasure_ae_le n P) (iid_truncMeasure_weak hm_top)
    (iid_truncMeasure_mom hintP hm_top) hm_top
    (iid_truncMeasure_lambdaStar hintP hα hm_top hlam)

/-- I.i.d. zero-isolated probability limit `P(Y_0 = 0) → exp (-exp c)`
(`Lemma \ref{Lemma_2}`). -/
theorem lemma2_eq_zero
    {P : Measure (ℕ × unitInterval)} [IsProbabilityMeasure P]
    (hintP : Integrable sizeDegLogWeight P) (hα : 0 < communityAlpha P)
    {m : ℕ → ℕ} (hm_top : Tendsto m atTop atTop)
    {c : ℝ} (hlam : Tendsto (fun n ↦ communityLambda n (m n) P) atTop (𝓝 c)) :
    Tendsto (fun n ↦
      (iidSuperpositionGraphLaw n (m n) P).real {G | isolatedVertexCount G = 0})
      atTop (𝓝 (Real.exp (-Real.exp c))) := by
  simp_rw [iidSuperpositionGraphLaw_eq_superpositionGraphLaw_truncMeasure]
  exact lemma2_star_eq_zero hintP hα (fun n _ ↦ truncMeasure n P)
    (fun n _ ↦ truncMeasure_ae_le n P) (iid_truncMeasure_weak hm_top)
    (iid_truncMeasure_mom hintP hm_top) hm_top
    (iid_truncMeasure_lambdaStar hintP hα hm_top hlam)

end PoissonConvergence

/-! ### 2. `λ^*_{n,m} → ±∞` isolated-vertex zero-one laws -/

section ZeroOneLaws

/-- When `λ^*_{n,m} → -∞`, the probability that the superposition graph has at least one
isolated vertex tends to `0`. -/
theorem isolatedVertexCount_pos_tendsto_zero_of_lambdaStar_atBot
    {m : ℕ → ℕ} (μ : (n : ℕ) → Fin (m n) → Measure (ℕ × unitInterval))
    [∀ n i, IsProbabilityMeasure (μ n i)]
    (hsupp : ∀ n i, μ n i {p | n < p.1} = 0)
    (hm_top : Tendsto m atTop atTop)
    (hlam : Tendsto (fun n ↦ communityLambdaStar n (m n) (μ n)) atTop atBot) :
    Tendsto (fun n ↦ (superpositionGraphLaw n (m n) (μ n)).real {G | 1 ≤ isolatedVertexCount G})
      atTop (𝓝 0) := by
  have hexp_zero : Tendsto (fun n ↦ Real.exp (communityLambdaStar n (m n) (μ n))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlam
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hexp_zero
  filter_upwards [eventually_ge_atTop 2, hm_top.eventually_ge_atTop 1] with n hn2 hm1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1n : 1 ≤ n := by omega
  have hunion : {G : SimpleGraph (Fin n) | 1 ≤ isolatedVertexCount G} =
      ⋃ v ∈ (Finset.univ : Finset (Fin n)), {G | allIsolated ({v} : Finset (Fin n)) G} := by
    ext G
    classical
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_true_left,
      allIsolated_def, Finset.mem_singleton, forall_eq, isolatedVertexCount_def,
      Finset.one_le_card, Finset.filter_nonempty_iff]
    simp
  have hsub : (superpositionGraphLaw n (m n) (μ n)).real {G | 1 ≤ isolatedVertexCount G} ≤
      ∑ v : Fin n,
        (superpositionGraphLaw n (m n) (μ n)).real {G | allIsolated ({v} : Finset (Fin n)) G} := by
    rw [hunion]
    exact measureReal_biUnion_finset_le _ _
  have heach : ∀ v : Fin n,
      (superpositionGraphLaw n (m n) (μ n)).real {G | allIsolated ({v} : Finset (Fin n)) G} ≤
        Real.exp (-(((m n : ℝ) / (n : ℝ)) * communityKappa (communityAvgMeasure (μ n)))) := by
    intro v
    rw [superpositionGraphLaw_real_allIsolated_eq_initFinset, Finset.card_singleton,
      superpositionGraphLaw_real_allIsolated]
    have hfac : ∀ i : Fin (m n),
        (randomCommunityLaw n (μ n i)).real {G | allIsolated (initFinset n 1) G} ≤
          Real.exp (-(communityKappa (μ n i) / (n : ℝ))) := fun i ↦ by
      have hbd := randomCommunityLaw_real_allIsolated_bounds_of_supp hn2 h1n (μ n i) (hsupp n i)
      have hup : (randomCommunityLaw n (μ n i)).real {G | allIsolated (initFinset n 1) G} ≤
          1 - communityKappa (μ n i) / (n : ℝ) := by
        simpa using hbd.2
      exact hup.trans (by linarith [Real.add_one_le_exp (-(communityKappa (μ n i) / (n : ℝ)))])
    have hprod :
        ∏ i : Fin (m n),
          (randomCommunityLaw n (μ n i)).real {G | allIsolated (initFinset n 1) G} ≤
        ∏ i : Fin (m n), Real.exp (-(communityKappa (μ n i) / (n : ℝ))) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) (fun i _ ↦ hfac i)
    refine hprod.trans_eq ?_
    rw [← Real.exp_sum]
    congr 1
    have havg : communityKappa (communityAvgMeasure (μ n)) =
        (m n : ℝ)⁻¹ * ∑ i : Fin (m n), communityKappa (μ n i) := by
      simp_rw [communityKappa_def]
      exact integral_communityAvgMeasure (μ n)
        fun i ↦ integrable_kappa_integrand_of_supp (hsupp n i)
    have hm_ne : (m n : ℝ) ≠ 0 := by exact_mod_cast (by omega : m n ≠ 0)
    rw [Finset.sum_neg_distrib, ← Finset.sum_div, havg]
    field_simp [hm_ne]
  calc (superpositionGraphLaw n (m n) (μ n)).real {G | 1 ≤ isolatedVertexCount G}
      ≤ ∑ _ : Fin n,
          Real.exp (-(((m n : ℝ) / (n : ℝ)) * communityKappa (communityAvgMeasure (μ n)))) :=
        hsub.trans (Finset.sum_le_sum fun v _ ↦ heach v)
    _ = (n : ℝ) *
          Real.exp (-(((m n : ℝ) / (n : ℝ)) * communityKappa (communityAvgMeasure (μ n)))) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = Real.exp (communityLambdaStar n (m n) (μ n)) := by
        rw [communityLambdaStar_def, sub_eq_add_neg, Real.exp_add, Real.exp_log hn_pos]

private lemma connected_subset_isolatedVertexCount_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    {G : SimpleGraph (Fin n) | G.Connected} ⊆
      {G : SimpleGraph (Fin n) | isolatedVertexCount G = 0} := by
  intro G hconn
  rw [Set.mem_ofPred_eq, isolatedVertexCount_eq_zero_iff]
  intro v
  have ⟨w, hne⟩ : ∃ w : Fin n, v ≠ w := by
    refine ⟨⟨(v.val + 1) % n, Nat.mod_lt _ (by omega)⟩, fun h ↦ ?_⟩
    have hv : v.val = (v.val + 1) % n := congrArg Fin.val h
    by_cases h1 : v.val + 1 < n
    · rw [Nat.mod_eq_of_lt h1] at hv; omega
    · have hlt : v.val < n := v.isLt
      have hvn : v.val + 1 = n := by omega
      rw [hvn, Nat.mod_self] at hv; omega
  obtain ⟨p⟩ := hconn.preconnected v w
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ u _ huv _ => exact ⟨u, huv⟩

/-- When `λ^*_{n,m} → +∞` (under the non-i.i.d. conditions), both the probability of having no
isolated vertices and the probability that the superposition graph is connected tend to `0`. -/
theorem connected_tendsto_zero_of_lambdaStar_atTop
    {P : Measure (ℕ × unitInterval)} [IsProbabilityMeasure P]
    (hintP : Integrable sizeDegLogWeight P) (hα : 0 < communityAlpha P)
    {m : ℕ → ℕ} (μ : (n : ℕ) → Fin (m n) → Measure (ℕ × unitInterval))
    [∀ n i, IsProbabilityMeasure (μ n i)]
    (hsupp : ∀ n i, μ n i {p | n < p.1} = 0)
    (hweak : ∀ f : (ℕ × unitInterval) →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ p, f p ∂(communityAvgMeasure (μ n))) atTop (𝓝 (∫ p, f p ∂P)))
    (hmom : Tendsto (fun n ↦ ∫ p, sizeDegLogWeight p ∂(communityAvgMeasure (μ n)))
      atTop (𝓝 (∫ p, sizeDegLogWeight p ∂P)))
    (hm_top : Tendsto m atTop atTop)
    (hlam : Tendsto (fun n ↦ communityLambdaStar n (m n) (μ n)) atTop atTop) :
    Tendsto (fun n ↦ (superpositionGraphLaw n (m n) (μ n)).real {G | isolatedVertexCount G = 0})
        atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (superpositionGraphLaw n (m n) (μ n)).real {G | G.Connected})
        atTop (𝓝 0) := by
  have hm_bd := eventually_m_le_of_kappa_pos_of_lambdaStar_ge hintP hα μ hsupp hweak hmom hm_top
    (hlam.eventually_ge_atTop 0)
  let E₁ : ℕ → ℝ := fun n ↦
    factorialMoment (fun G ↦ (isolatedVertexCount G : ℝ)) 1 (superpositionGraphLaw n (m n) (μ n))
  let E₂ : ℕ → ℝ := fun n ↦
    factorialMoment (fun G ↦ (isolatedVertexCount G : ℝ)) 2 (superpositionGraphLaw n (m n) (μ n))
  have hr1 := isolatedVertexCount_factorialMoment_ratio_tendsto_one 1 hintP μ hsupp hweak hmom
    hm_top hm_bd
  have hr2 := isolatedVertexCount_factorialMoment_ratio_tendsto_one 2 hintP μ hsupp hweak hmom
    hm_top hm_bd
  have hexp_top : Tendsto (fun n ↦ Real.exp (communityLambdaStar n (m n) (μ n))) atTop atTop :=
    Real.tendsto_exp_atTop.comp hlam
  have hE1_top : Tendsto E₁ atTop atTop := by
    have hr1' : Tendsto (fun n ↦
        E₁ n * Real.exp (-((1 : ℕ) : ℝ) * communityLambdaStar n (m n) (μ n))) atTop (𝓝 1) := by
      simpa only [neg_mul] using hr1
    have hmul : Tendsto (fun n ↦
        (E₁ n * Real.exp (-((1 : ℕ) : ℝ) * communityLambdaStar n (m n) (μ n))) *
          Real.exp (communityLambdaStar n (m n) (μ n))) atTop atTop :=
      Filter.Tendsto.pos_mul_atTop zero_lt_one hr1' hexp_top
    refine hmul.congr fun n ↦ ?_
    simp only [Nat.cast_one, neg_mul, one_mul]
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hE2_ratio : Tendsto (fun n ↦ E₂ n / (E₁ n) ^ 2) atTop (𝓝 1) := by
    have hdiv := hr2.div (hr1.pow 2) (by norm_num)
    rw [one_pow, div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hE1_top.eventually_gt_atTop 0] with n hE1_pos
    have hE1_ne : E₁ n ≠ 0 := hE1_pos.ne'
    dsimp only [E₁] at hE1_ne
    have hexp_eq : Real.exp (-((2 : ℝ) * communityLambdaStar n (m n) (μ n))) =
        (Real.exp (-((1 : ℝ) * communityLambdaStar n (m n) (μ n)))) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have hexp_ne : Real.exp (-((1 : ℝ) * communityLambdaStar n (m n) (μ n))) ≠ 0 :=
      (Real.exp_pos _).ne'
    dsimp only [E₁, E₂]
    simp only [Pi.div_apply, Nat.cast_ofNat, Nat.cast_one]
    rw [mul_pow, ← hexp_eq]
    field_simp [hE1_ne, hexp_ne]
  have hcs_bound : ∀ n : ℕ, (E₁ n) ^ 2 ≤
      (superpositionGraphLaw n (m n) (μ n)).real {G | 1 ≤ isolatedVertexCount G} *
        (E₂ n + E₁ n) := by
    intro n
    set ν := superpositionGraphLaw n (m n) (μ n)
    let S : Finset (SimpleGraph (Fin n)) :=
      Finset.univ.filter (fun G : SimpleGraph (Fin n) ↦ 1 ≤ isolatedVertexCount G)
    have hE1_sum : E₁ n = ∑ G ∈ S, ν.real {G} * (isolatedVertexCount G : ℝ) := by
      have h1 : E₁ n = ∫ G, (isolatedVertexCount G : ℝ) ∂ν := by
        dsimp only [E₁, ν]
        rw [factorialMoment_natCast]
        simp_rw [Nat.descFactorial_one]
      rw [h1, integral_fintype Integrable.of_finite]
      simp_rw [smul_eq_mul]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun G _ hGS ↦ ?_
      have h0 : isolatedVertexCount G = 0 := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hGS
        omega
      simp [h0]
    have hE2_sum : E₂ n + E₁ n =
        ∑ G : SimpleGraph (Fin n), ν.real {G} * (isolatedVertexCount G : ℝ) ^ 2 := by
      have h1 : E₁ n = ∫ G, (isolatedVertexCount G : ℝ) ∂ν := by
        dsimp only [E₁, ν]
        rw [factorialMoment_natCast]
        simp_rw [Nat.descFactorial_one]
      have h2 : E₂ n = ∫ G, ((isolatedVertexCount G).descFactorial 2 : ℝ) ∂ν := by
        dsimp only [E₂, ν]
        rw [factorialMoment_natCast]
      rw [h2, h1, ← integral_add Integrable.of_finite Integrable.of_finite,
        integral_fintype Integrable.of_finite]
      refine Finset.sum_congr rfl fun G _ ↦ ?_
      rw [smul_eq_mul]
      congr 1
      have hnat : (isolatedVertexCount G).descFactorial 2 + isolatedVertexCount G =
          (isolatedVertexCount G) ^ 2 := by
        cases hc : isolatedVertexCount G with
        | zero => simp
        | succ k => simp [Nat.descFactorial_succ, sq]; ring
      exact_mod_cast hnat
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
      (fun G ↦ Real.sqrt (ν.real {G}))
      (fun G ↦ Real.sqrt (ν.real {G}) * (isolatedVertexCount G : ℝ))
    have hlhs : ∑ G ∈ S, Real.sqrt (ν.real {G}) *
          (Real.sqrt (ν.real {G}) * (isolatedVertexCount G : ℝ)) = E₁ n := by
      rw [hE1_sum]
      refine Finset.sum_congr rfl fun G _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt measureReal_nonneg]
    have hrhs1 : ∑ G ∈ S, (Real.sqrt (ν.real {G})) ^ 2 =
        ν.real {G | 1 ≤ isolatedVertexCount G} := by
      have hsq : ∑ G ∈ S, (Real.sqrt (ν.real {G})) ^ 2 = ∑ G ∈ S, ν.real {G} :=
        Finset.sum_congr rfl fun G _ ↦ Real.sq_sqrt measureReal_nonneg
      rw [hsq]
      have hset : ({G : SimpleGraph (Fin n) | 1 ≤ isolatedVertexCount G}) =
          (S : Set (SimpleGraph (Fin n))) := by
        ext G; simp [S]
      rw [hset]
      exact sum_measureReal_singleton S
    have hrhs2 : ∑ G ∈ S, (Real.sqrt (ν.real {G}) * (isolatedVertexCount G : ℝ)) ^ 2 ≤
        E₂ n + E₁ n := by
      have hsq : ∑ G ∈ S, (Real.sqrt (ν.real {G}) * (isolatedVertexCount G : ℝ)) ^ 2 =
          ∑ G ∈ S, ν.real {G} * (isolatedVertexCount G : ℝ) ^ 2 :=
        Finset.sum_congr rfl fun G _ ↦ by
          rw [mul_pow, Real.sq_sqrt measureReal_nonneg]
      rw [hsq, hE2_sum]
      exact Finset.sum_le_univ_sum_of_nonneg fun G ↦ by positivity
    rw [hlhs, hrhs1] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left hrhs2 measureReal_nonneg)
  have hzero_ub : Tendsto (fun n ↦ E₂ n / (E₁ n) ^ 2 - 1 + 1 / E₁ n) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n ↦ 1 / E₁ n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hE1_top
    simpa using (hE2_ratio.sub (tendsto_const_nhds (x := (1 : ℝ)))).add hinv
  have h_iso0 : Tendsto (fun n ↦
      (superpositionGraphLaw n (m n) (μ n)).real {G | isolatedVertexCount G = 0}) atTop (𝓝 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hzero_ub
    filter_upwards [hE1_top.eventually_gt_atTop 0] with n hE1_pos
    set ν := superpositionGraphLaw n (m n) (μ n)
    have hE1_ne : E₁ n ≠ 0 := hE1_pos.ne'
    have hcomp : ν.real {G | isolatedVertexCount G = 0} =
        1 - ν.real {G | 1 ≤ isolatedVertexCount G} := by
      have hcompl : ({G : SimpleGraph (Fin n) | isolatedVertexCount G = 0})ᶜ =
          {G | 1 ≤ isolatedVertexCount G} := by
        ext G; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]; omega
      rw [← hcompl, measureReal_compl (Set.toFinite _).measurableSet, probReal_univ]
      linarith
    have hdiv : 1 ≤ ν.real {G | 1 ≤ isolatedVertexCount G} * (E₂ n / (E₁ n) ^ 2 + 1 / E₁ n) := by
      have h1 := div_le_div_of_nonneg_right (hcs_bound n) (sq_nonneg (E₁ n))
      rw [div_self (pow_ne_zero 2 hE1_ne)] at h1
      dsimp only [ν] at h1 ⊢
      refine h1.trans_eq ?_
      field_simp [hE1_ne]
    have hprob_le : ν.real {G | 1 ≤ isolatedVertexCount G} ≤ 1 := by
      have h := measureReal_mono (μ := ν) (Set.subset_univ {G | 1 ≤ isolatedVertexCount G})
      simpa only [probReal_univ] using h
    have hE2_nn : 0 ≤ E₂ n := by
      dsimp only [E₂]
      rw [factorialMoment_natCast]
      exact integral_nonneg fun _ ↦ Nat.cast_nonneg _
    have hrhs_ge : 1 ≤ E₂ n / (E₁ n) ^ 2 + 1 / E₁ n := by
      by_contra! hlt
      have hX_nn : 0 ≤ E₂ n / (E₁ n) ^ 2 + 1 / E₁ n := by positivity
      have hmul := mul_le_mul_of_nonneg_right hprob_le hX_nn
      linarith
    have h2 : ν.real {G | 1 ≤ isolatedVertexCount G} * (E₂ n / (E₁ n) ^ 2 - 1 + 1 / E₁ n) ≤
        1 * (E₂ n / (E₁ n) ^ 2 - 1 + 1 / E₁ n) :=
      mul_le_mul_of_nonneg_right hprob_le (by linarith)
    linarith
  have h_conn : Tendsto (fun n ↦
      (superpositionGraphLaw n (m n) (μ n)).real {G | G.Connected}) atTop (𝓝 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ h_iso0
    filter_upwards [eventually_ge_atTop 2] with n hn2
    exact measureReal_mono (connected_subset_isolatedVertexCount_eq_zero hn2)
  exact ⟨h_iso0, h_conn⟩

end ZeroOneLaws

end Papers.arxiv_2311_09317

end
