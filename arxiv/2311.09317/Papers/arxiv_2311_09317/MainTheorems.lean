module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mindaugas Bloznelis, Dominykas Marma,
   Rimantas Vaicekauskas, "Connectivity threshold for superpositions of Bernoulli random graphs.
   II", arXiv:2311.09317, https://arxiv.org/abs/2311.09317. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09317.Components
public import Papers.arxiv_2311_09317.SubgraphSubsetSelection

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Connectivity Threshold Theorems (`Theorem 1` and `Theorem 2`)

Complete formalization of the two main connectivity-threshold theorems of Bloznelis, Marma, and
Vaicekauskas (`arXiv:2311.09317`), covering all three scaling regimes (`λ → -∞`, `λ → c`, and
`λ → +∞`) for both the non-i.i.d. triangular-array model (`Theorem \ref{Theorem_2}`) and the
i.i.d. community affiliation model (`Theorem \ref{Theorem_1}`), together with joint non-vacuity
witnesses, all proved under standard Lean axioms:

1. **Non-i.i.d. threshold (`Theorem \ref{Theorem_2}`)**: `theorem2_subcritical`,
   `theorem2_critical`, `theorem2_supercritical`, and `theorem2`.
2. **I.i.d. threshold (`Theorem \ref{Theorem_1}`)**: `theorem1_subcritical`, `theorem1_critical`,
   `theorem1_supercritical`, and `theorem1`.
3. **Joint non-vacuity witnesses**: `theorem1_nonvacuous_witness` and
   `theorem2_nonvacuous_witness`.

## Source correspondence

Corresponds to `Theorem \ref{Theorem_1}` (`(\ref{Theorem_1+})`) and `Theorem \ref{Theorem_2}`
(`(\ref{Theorem_2+})`) in `main.tex` (`arXiv:2311.09317`),
supplemented by direct standard-Lean-axiom proofs of the `λ → -∞` and `λ → +∞` zero-one laws.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_09317

open Filter Finset MeasureTheory ProbabilityTheory SimpleGraph Topology
open scoped BigOperators BoundedContinuousFunction ENNReal unitInterval

/-! ### Private helpers -/

section PrivateHelpers

private lemma probReal_connected_le_one {n m : ℕ}
    (μ : Fin m → Measure (ℕ × unitInterval)) [∀ i, IsProbabilityMeasure (μ i)] :
    (superpositionGraphLaw n m μ).real {G | G.Connected} ≤ 1 := by
  have h := measureReal_mono (μ := superpositionGraphLaw n m μ)
    (Set.subset_univ {G : SimpleGraph (Fin n) | G.Connected})
  simpa only [probReal_univ] using h

private lemma exists_neg_exp_exp_gt {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ 1 - ε / 2 < Real.exp (-Real.exp (-C)) := by
  have hexp0 : Tendsto (fun C : ℝ ↦ Real.exp (-C)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hexp0' : Tendsto (fun C : ℝ ↦ -Real.exp (-C)) atTop (𝓝 0) := by
    simpa only [neg_zero] using hexp0.neg
  have hlim : Tendsto (fun C : ℝ ↦ Real.exp (-Real.exp (-C))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using
      (Real.continuous_exp.continuousAt (x := (0 : ℝ))).tendsto.comp hexp0'
  exact ((eventually_gt_atTop (0 : ℝ)).and
    ((tendsto_order.1 hlim).1 (1 - ε / 2) (by linarith))).exists

private lemma tendsto_log_sub_atBot :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) - (n : ℝ)) atTop atBot := by
  have hbound : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) - (n : ℝ) ≤ -((1 / 2 : ℝ) * (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n : ℝ) / 2 by positivity)
    have h2 : Real.log ((n : ℝ) / 2) = Real.log (n : ℝ) - Real.log 2 :=
      Real.log_div (by exact_mod_cast (by omega : n ≠ 0)) (by norm_num)
    have hlog2 : Real.log 2 ≤ 1 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := le_of_lt (by linarith [Real.exp_one_gt_d9])
      exact (Real.log_le_log (by norm_num) h2e).trans_eq (Real.log_exp 1)
    linarith
  have hneg : Tendsto (fun n : ℕ ↦ -((1 / 2 : ℝ) * (n : ℝ))) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  exact tendsto_atBot_mono' atTop hbound hneg

private lemma integrable_kappa_integrand_here {P : Measure (ℕ × unitInterval)}
    (hint : Integrable sizeDegLogWeight P) :
    Integrable (fun p : ℕ × unitInterval ↦ (p.1 : ℝ) * communityDegreeProb p.1 (p.2 : ℝ)) P :=
  (integrable_sizeDegWeight_of_integrable_logWeight hint).congr
    (Filter.Eventually.of_forall fun p ↦ by
      dsimp only
      rw [sizeDegWeight_def, communityDegreeProb_def])

private lemma communityTruncKappa_le_communityKappa {P : Measure (ℕ × unitInterval)}
    (hint : Integrable sizeDegLogWeight P) (n : ℕ) :
    communityTruncKappa n P ≤ communityKappa P := by
  have h := integral_sizeDegWeight_sub_trunc_nonneg hint n
  have h1 : ∫ p, sizeDegWeight p ∂P = communityKappa P := by
    rw [communityKappa_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [sizeDegWeight_def, communityDegreeProb_def]
  have h2 : ∫ p, sizeDegWeight (min p.1 n, p.2) ∂P = communityTruncKappa n P := by
    rw [communityTruncKappa_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [sizeDegWeight_def, communityDegreeProb_def, Nat.cast_min]
  linarith

private lemma iid_truncMeasure_weak_main {P : Measure (ℕ × unitInterval)} [IsProbabilityMeasure P]
    {m : ℕ → ℕ} (hm_top : Tendsto m atTop atTop) (f : (ℕ × unitInterval) →ᵇ ℝ) :
    Tendsto (fun n ↦ ∫ p, f p ∂(communityAvgMeasure (fun _ : Fin (m n) ↦ truncMeasure n P)))
      atTop (𝓝 (∫ p, f p ∂P)) := by
  have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (tendsto_truncMeasure P)) f
  refine ht.congr' ?_
  filter_upwards [hm_top.eventually_ge_atTop 1] with n hn
  rw [communityAvgMeasure_const (by omega)]
  rfl

private lemma iid_truncMeasure_mom_main {P : Measure (ℕ × unitInterval)}
    (hintP : Integrable sizeDegLogWeight P) {m : ℕ → ℕ} (hm_top : Tendsto m atTop atTop) :
    Tendsto (fun n ↦
      ∫ p, sizeDegLogWeight p ∂(communityAvgMeasure (fun _ : Fin (m n) ↦ truncMeasure n P)))
      atTop (𝓝 (∫ p, sizeDegLogWeight p ∂P)) := by
  refine (tendsto_integral_sizeDegLogWeight_truncMeasure hintP).congr' ?_
  filter_upwards [hm_top.eventually_ge_atTop 1] with n hn
  rw [communityAvgMeasure_const (by omega)]

end PrivateHelpers

/-! ### 1. Non-i.i.d. connectivity threshold (`Theorem 2`) -/

section Theorem2

/-- Subcritical zero-one law for `Theorem \ref{Theorem_2}` (`(\ref{Theorem_2+})`):
when `λ^*_{n,m} → -∞` under the non-i.i.d. hypotheses,
`P(G_{[n,m]} is connected) → 1`. -/
theorem theorem2_subcritical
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
    (hlam : Tendsto (fun n ↦ communityLambdaStar n (m n) (μ n)) atTop atBot) :
    Tendsto (fun n ↦ (superpositionGraphLaw n (m n) (μ n)).real {G | G.Connected})
      atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨C, hC, hC_gt⟩ := exists_neg_exp_exp_gt hε
  obtain ⟨m', e, hm'_top, hweak', hmom', hlam'⟩ :=
    exists_subsample_lambdaStar_tendsto hintP hα μ hsupp hweak hmom hm_top hlam hC
  have hsupp' : ∀ n j, μ n (e n j) {p | n < p.1} = 0 := fun n j ↦ hsupp n (e n j)
  have hsub_lim := connected_tendsto_exp_neg_exp_of_lambdaStar hintP hα
    (fun n j ↦ μ n (e n j)) hsupp' hweak' hmom' hm'_top hlam'
  have hev : ∀ᶠ n in atTop,
      1 - ε / 2 < (superpositionGraphLaw n (m' n) (fun j ↦ μ n (e n j))).real
        {G | G.Connected} :=
    (tendsto_order.1 hsub_lim).1 (1 - ε / 2) hC_gt
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlo : 1 - ε / 2 <
      (superpositionGraphLaw n (m n) (μ n)).real {G | G.Connected} :=
    lt_of_lt_of_le (hN n hn) (superpositionGraphLaw_real_connected_mono n (m' n) (m n) (e n) (μ n))
  have hhi : (superpositionGraphLaw n (m n) (μ n)).real {G | G.Connected} ≤ 1 :=
    probReal_connected_le_one (μ n)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Critical connectivity limit for `Theorem \ref{Theorem_2}` (`(\ref{Theorem_2+})`):
when `λ^*_{n,m} → c` under the non-i.i.d. hypotheses,
`P(G_{[n,m]} is connected) → exp (-exp c)`. -/
theorem theorem2_critical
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
    Tendsto (fun n ↦ (superpositionGraphLaw n (m n) (μ n)).real {G | G.Connected})
      atTop (𝓝 (Real.exp (-Real.exp c))) :=
  connected_tendsto_exp_neg_exp_of_lambdaStar hintP hα μ hsupp hweak hmom hm_top hlam

/-- Supercritical zero-one law for `Theorem \ref{Theorem_2}` (`(\ref{Theorem_2+})`):
when `λ^*_{n,m} → +∞` under the non-i.i.d. hypotheses,
`P(G_{[n,m]} is connected) → 0`. -/
theorem theorem2_supercritical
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
    Tendsto (fun n ↦ (superpositionGraphLaw n (m n) (μ n)).real {G | G.Connected})
      atTop (𝓝 0) :=
  (connected_tendsto_zero_of_lambdaStar_atTop hintP hα μ hsupp hweak hmom hm_top hlam).2

/-- Connectivity threshold for non-i.i.d. superpositions of Bernoulli random graphs
(`Theorem \ref{Theorem_2}`, `(\ref{Theorem_2+})`). -/
theorem theorem2
    {P : Measure (ℕ × unitInterval)} [IsProbabilityMeasure P]
    (hintP : Integrable sizeDegLogWeight P) (hα : 0 < communityAlpha P)
    {m : ℕ → ℕ} (μ : (n : ℕ) → Fin (m n) → Measure (ℕ × unitInterval))
    [∀ n i, IsProbabilityMeasure (μ n i)]
    (hsupp : ∀ n i, μ n i {p | n < p.1} = 0)
    (hweak : ∀ f : (ℕ × unitInterval) →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ p, f p ∂(communityAvgMeasure (μ n))) atTop (𝓝 (∫ p, f p ∂P)))
    (hmom : Tendsto (fun n ↦ ∫ p, sizeDegLogWeight p ∂(communityAvgMeasure (μ n)))
      atTop (𝓝 (∫ p, sizeDegLogWeight p ∂P)))
    (hm_top : Tendsto m atTop atTop) :
    (Tendsto (fun n ↦ communityLambdaStar n (m n) (μ n)) atTop atBot →
      Tendsto (fun n ↦ (superpositionGraphLaw n (m n) (μ n)).real {G | G.Connected})
        atTop (𝓝 1)) ∧
    (∀ c : ℝ, Tendsto (fun n ↦ communityLambdaStar n (m n) (μ n)) atTop (𝓝 c) →
      Tendsto (fun n ↦ (superpositionGraphLaw n (m n) (μ n)).real {G | G.Connected})
        atTop (𝓝 (Real.exp (-Real.exp c)))) ∧
    (Tendsto (fun n ↦ communityLambdaStar n (m n) (μ n)) atTop atTop →
      Tendsto (fun n ↦ (superpositionGraphLaw n (m n) (μ n)).real {G | G.Connected})
        atTop (𝓝 0)) :=
  ⟨fun h ↦ theorem2_subcritical hintP hα μ hsupp hweak hmom hm_top h,
   fun _ h ↦ theorem2_critical hintP hα μ hsupp hweak hmom hm_top h,
   fun h ↦ theorem2_supercritical hintP hα μ hsupp hweak hmom hm_top h⟩

end Theorem2

/-! ### 2. I.i.d. connectivity threshold (`Theorem 1`) -/

section Theorem1

/-- Subcritical zero-one law for `Theorem \ref{Theorem_1}` (`(\ref{Theorem_1+})`):
when `λ_{m,n} → -∞` under the i.i.d. hypotheses,
`P(G_{[n,m]} is connected) → 1`. -/
theorem theorem1_subcritical
    {P : Measure (ℕ × unitInterval)} [IsProbabilityMeasure P]
    (hintP : Integrable sizeDegLogWeight P) (hα : 0 < communityAlpha P)
    {m : ℕ → ℕ} (hm_top : Tendsto m atTop atTop)
    (hlam : Tendsto (fun n ↦ communityLambda n (m n) P) atTop atBot) :
    Tendsto (fun n ↦ (iidSuperpositionGraphLaw n (m n) P).real {G | G.Connected})
      atTop (𝓝 1) := by
  have hκ_pos : 0 < communityKappa P :=
    communityKappa_pos_of_communityAlpha_pos (integrable_kappa_integrand_here hintP) hα
  let κ : ℝ := communityKappa P
  have hκ_ne : κ ≠ 0 := hκ_pos.ne'
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨C, hC, hC_gt⟩ := exists_neg_exp_exp_gt hε
  let rTarget : ℕ → ℝ := fun n ↦ (n : ℝ) / κ * (Real.log (n : ℝ) + C)
  let m' : ℕ → ℕ := fun n ↦ min (m n) (Nat.ceil (rTarget n))
  have hm'_le : ∀ n, m' n ≤ m n := fun n ↦ min_le_left _ _
  have hm'_top : Tendsto m' atTop atTop := by
    have hr_top : Tendsto (fun n ↦ Nat.ceil (rTarget n)) atTop atTop := by
      have hlin : Tendsto (fun n : ℕ ↦ (n : ℝ) * (C / κ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
      have hdom : ∀ᶠ n : ℕ in atTop, (n : ℝ) * (C / κ) ≤ rTarget n := by
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
        have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
        dsimp only [rTarget]
        calc (n : ℝ) * (C / κ)
            ≤ (n : ℝ) * ((Real.log (n : ℝ) + C) / κ) := by gcongr; linarith
          _ = (n : ℝ) / κ * (Real.log (n : ℝ) + C) := by ring
      have hrR : Tendsto rTarget atTop atTop := tendsto_atTop_mono' atTop hdom hlin
      rw [tendsto_atTop_atTop]
      intro b
      obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp hrR) (b : ℝ)
      exact ⟨N, fun n hn ↦ by exact_mod_cast (hN n hn).trans (Nat.le_ceil _)⟩
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨N₁, hN₁⟩ := (tendsto_atTop_atTop.mp hm_top) b
    obtain ⟨N₂, hN₂⟩ := (tendsto_atTop_atTop.mp hr_top) b
    exact ⟨max N₁ N₂, fun n hn ↦
      le_min (hN₁ n ((le_max_left _ _).trans hn)) (hN₂ n ((le_max_right _ _).trans hn))⟩
  have hm'_ev : ∀ᶠ n in atTop, m' n = Nat.ceil (rTarget n) ∧ 1 ≤ n ∧ 0 ≤ rTarget n := by
    have hlam_ev : ∀ᶠ n in atTop, communityLambda n (m n) P ≤ -C - 1 :=
      (tendsto_atBot.mp hlam) (-C - 1)
    have hn_big : ∀ᶠ n : ℕ in atTop, κ ≤ (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop κ
    filter_upwards [eventually_ge_atTop (1 : ℕ), hlam_ev, hn_big] with n hn1 hlam_bd hnκ
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have hr_nn : 0 ≤ rTarget n := by dsimp only [rTarget]; positivity
    have hceil_le : Nat.ceil (rTarget n) ≤ m n := by
      rw [communityLambda_def] at hlam_bd
      have h1 : Real.log (n : ℝ) + C + 1 ≤ κ * ((m n : ℝ) / (n : ℝ)) := by linarith
      have h2 : (n : ℝ) / κ * (Real.log (n : ℝ) + C) + (n : ℝ) / κ ≤ (m n : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left h1 (div_nonneg hnpos.le hκ_pos.le)
        calc (n : ℝ) / κ * (Real.log (n : ℝ) + C) + (n : ℝ) / κ
            = (n : ℝ) / κ * (Real.log (n : ℝ) + C + 1) := by ring
          _ ≤ (n : ℝ) / κ * (κ * ((m n : ℝ) / (n : ℝ))) := hmul
          _ = (m n : ℝ) := by field_simp [hnpos.ne', hκ_ne]
      have h3 : 1 ≤ (n : ℝ) / κ := (one_le_div hκ_pos).mpr hnκ
      have h4 : (Nat.ceil (rTarget n) : ℝ) < (m n : ℝ) := by
        calc (Nat.ceil (rTarget n) : ℝ)
            < rTarget n + 1 := Nat.ceil_lt_add_one hr_nn
          _ ≤ rTarget n + (n : ℝ) / κ := by linarith
          _ ≤ (m n : ℝ) := h2
      exact_mod_cast h4.le
    exact ⟨min_eq_right hceil_le, hn1, hr_nn⟩
  have hlam' : Tendsto (fun n ↦ communityLambda n (m' n) P) atTop (𝓝 (-C)) := by
    have hlo_lim : Tendsto (fun n : ℕ ↦ -C - κ / (n : ℝ)) atTop (𝓝 (-C)) := by
      simpa using (tendsto_const_nhds (x := -C)).sub (tendsto_const_div_atTop_nhds_zero_nat κ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds ?_ ?_
    · filter_upwards [hm'_ev] with n ⟨hm'_eq, hn1, hr_nn⟩
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hlt : (m' n : ℝ) < rTarget n + 1 := by
        rw [hm'_eq]; exact Nat.ceil_lt_add_one hr_nn
      have hdiv : (m' n : ℝ) / (n : ℝ) < (Real.log (n : ℝ) + C) / κ + 1 / (n : ℝ) := by
        rw [div_lt_iff₀ hnpos]
        calc (m' n : ℝ)
            < (n : ℝ) / κ * (Real.log (n : ℝ) + C) + 1 := hlt
          _ = ((Real.log (n : ℝ) + C) / κ + 1 / (n : ℝ)) * (n : ℝ) := by
              field_simp [hnpos.ne', hκ_ne]
      rw [communityLambda_def]
      have hmul := mul_lt_mul_of_pos_left hdiv hκ_pos
      have hrew : κ * ((Real.log (n : ℝ) + C) / κ + 1 / (n : ℝ)) =
          Real.log (n : ℝ) + C + κ / (n : ℝ) := by
        field_simp [hκ_ne]
      linarith
    · filter_upwards [hm'_ev] with n ⟨hm'_eq, hn1, _⟩
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hle : rTarget n ≤ (m' n : ℝ) := by rw [hm'_eq]; exact Nat.le_ceil _
      have hdiv : (Real.log (n : ℝ) + C) / κ ≤ (m' n : ℝ) / (n : ℝ) := by
        rw [le_div_iff₀ hnpos]
        calc (Real.log (n : ℝ) + C) / κ * (n : ℝ) = rTarget n := by
              dsimp only [rTarget]; ring
          _ ≤ (m' n : ℝ) := hle
      rw [communityLambda_def]
      have hmul := mul_le_mul_of_nonneg_left hdiv hκ_pos.le
      have hrew : κ * ((Real.log (n : ℝ) + C) / κ) = Real.log (n : ℝ) + C := by
        field_simp [hκ_ne]
      linarith
  have hsub_lim := connected_tendsto_exp_neg_exp_of_lambda hintP hα hm'_top hlam'
  have hev : ∀ᶠ n in atTop,
      1 - ε / 2 < (iidSuperpositionGraphLaw n (m' n) P).real {G | G.Connected} :=
    (tendsto_order.1 hsub_lim).1 (1 - ε / 2) hC_gt
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N, fun n hn ↦ ?_⟩
  have hmono : (iidSuperpositionGraphLaw n (m' n) P).real {G | G.Connected} ≤
      (iidSuperpositionGraphLaw n (m n) P).real {G | G.Connected} := by
    rw [iidSuperpositionGraphLaw_def, iidSuperpositionGraphLaw_def]
    exact superpositionGraphLaw_real_connected_mono n (m' n) (m n)
      (Fin.castLEEmb (hm'_le n)) (fun _ ↦ P)
  have hlo : 1 - ε / 2 < (iidSuperpositionGraphLaw n (m n) P).real {G | G.Connected} :=
    lt_of_lt_of_le (hN n hn) hmono
  have hhi : (iidSuperpositionGraphLaw n (m n) P).real {G | G.Connected} ≤ 1 := by
    rw [iidSuperpositionGraphLaw_def]
    exact probReal_connected_le_one (fun _ ↦ P)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Critical connectivity limit for `Theorem \ref{Theorem_1}` (`(\ref{Theorem_1+})`):
when `λ_{m,n} → c` under the i.i.d. hypotheses,
`P(G_{[n,m]} is connected) → exp (-exp c)`. -/
theorem theorem1_critical
    {P : Measure (ℕ × unitInterval)} [IsProbabilityMeasure P]
    (hintP : Integrable sizeDegLogWeight P) (hα : 0 < communityAlpha P)
    {m : ℕ → ℕ} (hm_top : Tendsto m atTop atTop)
    {c : ℝ} (hlam : Tendsto (fun n ↦ communityLambda n (m n) P) atTop (𝓝 c)) :
    Tendsto (fun n ↦ (iidSuperpositionGraphLaw n (m n) P).real {G | G.Connected})
      atTop (𝓝 (Real.exp (-Real.exp c))) :=
  connected_tendsto_exp_neg_exp_of_lambda hintP hα hm_top hlam

/-- Supercritical zero-one law for `Theorem \ref{Theorem_1}` (`(\ref{Theorem_1+})`):
when `λ_{m,n} → +∞` under the i.i.d. hypotheses,
`P(G_{[n,m]} is connected) → 0`. -/
theorem theorem1_supercritical
    {P : Measure (ℕ × unitInterval)} [IsProbabilityMeasure P]
    (hintP : Integrable sizeDegLogWeight P) (hα : 0 < communityAlpha P)
    {m : ℕ → ℕ} (hm_top : Tendsto m atTop atTop)
    (hlam : Tendsto (fun n ↦ communityLambda n (m n) P) atTop atTop) :
    Tendsto (fun n ↦ (iidSuperpositionGraphLaw n (m n) P).real {G | G.Connected})
      atTop (𝓝 0) := by
  have hlam_star :
      Tendsto (fun n ↦ communityLambdaStar n (m n) (fun _ ↦ truncMeasure n P)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hlam
    filter_upwards [hm_top.eventually_ge_atTop 1] with n hn
    rw [communityLambdaStar_truncMeasure (by omega) P, communityTruncLambda_def,
      communityLambda_def]
    have hκ := communityTruncKappa_le_communityKappa hintP n
    have hmul : communityTruncKappa n P * ((m n : ℝ) / (n : ℝ)) ≤
        communityKappa P * ((m n : ℝ) / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hκ (by positivity)
    linarith
  simp_rw [iidSuperpositionGraphLaw_eq_superpositionGraphLaw_truncMeasure]
  exact theorem2_supercritical hintP hα (fun n _ ↦ truncMeasure n P)
    (fun n _ ↦ truncMeasure_ae_le n P) (iid_truncMeasure_weak_main hm_top)
    (iid_truncMeasure_mom_main hintP hm_top) hm_top hlam_star

/-- Connectivity threshold for i.i.d. superpositions of Bernoulli random graphs
(`Theorem \ref{Theorem_1}`, `(\ref{Theorem_1+})`). -/
theorem theorem1
    {P : Measure (ℕ × unitInterval)} [IsProbabilityMeasure P]
    (hintP : Integrable sizeDegLogWeight P) (hα : 0 < communityAlpha P)
    {m : ℕ → ℕ} (hm_top : Tendsto m atTop atTop) :
    (Tendsto (fun n ↦ communityLambda n (m n) P) atTop atBot →
      Tendsto (fun n ↦ (iidSuperpositionGraphLaw n (m n) P).real {G | G.Connected})
        atTop (𝓝 1)) ∧
    (∀ c : ℝ, Tendsto (fun n ↦ communityLambda n (m n) P) atTop (𝓝 c) →
      Tendsto (fun n ↦ (iidSuperpositionGraphLaw n (m n) P).real {G | G.Connected})
        atTop (𝓝 (Real.exp (-Real.exp c)))) ∧
    (Tendsto (fun n ↦ communityLambda n (m n) P) atTop atTop →
      Tendsto (fun n ↦ (iidSuperpositionGraphLaw n (m n) P).real {G | G.Connected})
        atTop (𝓝 0)) :=
  ⟨fun h ↦ theorem1_subcritical hintP hα hm_top h,
   fun _ h ↦ theorem1_critical hintP hα hm_top h,
   fun h ↦ theorem1_supercritical hintP hα hm_top h⟩

end Theorem1

/-! ### 3. Joint non-vacuity witnesses -/

section NonVacuity

private lemma integrable_dirac_smul_half {p₁ p₂ : ℕ × unitInterval}
    {f : ℕ × unitInterval → ℝ} :
    Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac p₁ + (1 / 2 : ℝ≥0∞) • Measure.dirac p₂) :=
  ((integrable_dirac eNorm_lt_top).smul_measure (by norm_num)).add_measure
    ((integrable_dirac eNorm_lt_top).smul_measure (by norm_num))

private lemma isProbabilityMeasure_dirac_half_mix (p₁ p₂ : ℕ × unitInterval) :
    IsProbabilityMeasure
      ((1 / 2 : ℝ≥0∞) • Measure.dirac p₁ + (1 / 2 : ℝ≥0∞) • Measure.dirac p₂) := by
  refine ⟨?_⟩
  simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one, ENNReal.add_halves]

private lemma integral_dirac_half_mix (p₁ p₂ : ℕ × unitInterval)
    (f : ℕ × unitInterval → ℝ) :
    ∫ p, f p ∂((1 / 2 : ℝ≥0∞) • Measure.dirac p₁ + (1 / 2 : ℝ≥0∞) • Measure.dirac p₂) =
      (1 / 2 : ℝ) * f p₁ + (1 / 2 : ℝ) * f p₂ := by
  have hint₁ : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac p₁) :=
    (integrable_dirac eNorm_lt_top).smul_measure (by norm_num)
  have hint₂ : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac p₂) :=
    (integrable_dirac eNorm_lt_top).smul_measure (by norm_num)
  rw [integral_add_measure hint₁ hint₂, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, smul_eq_mul, smul_eq_mul]

private lemma tendsto_crit_seq (κ c : ℝ) (hκ : 0 < κ) :
    let m : ℕ → ℕ := fun n ↦ Nat.ceil ((n : ℝ) * (Real.log (n : ℝ) - c) / κ) + 1
    Tendsto m atTop atTop ∧
      Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) - κ * ((m n : ℝ) / (n : ℝ))) atTop (𝓝 c) := by
  intro m
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hm_top : Tendsto m atTop atTop := by
    have hdom : ∀ᶠ n : ℕ in atTop, (n : ℝ) / κ ≤ (m n : ℝ) := by
      filter_upwards [hlog_top.eventually_ge_atTop (c + 1), eventually_ge_atTop 1] with n hlog hn1
      have h1 : (n : ℝ) / κ ≤ (n : ℝ) * (Real.log (n : ℝ) - c) / κ := by
        have hpos : 0 ≤ (n : ℝ) / κ := div_nonneg (Nat.cast_nonneg n) hκ.le
        calc (n : ℝ) / κ = (n : ℝ) / κ * 1 := (mul_one _).symm
          _ ≤ (n : ℝ) / κ * (Real.log (n : ℝ) - c) :=
              mul_le_mul_of_nonneg_left (by linarith) hpos
          _ = (n : ℝ) * (Real.log (n : ℝ) - c) / κ := by ring
      have hceil := Nat.le_ceil ((n : ℝ) * (Real.log (n : ℝ) - c) / κ)
      push_cast [m]
      linarith
    have hlin : Tendsto (fun n : ℕ ↦ (n : ℝ) / κ) atTop atTop :=
      Tendsto.atTop_div_const hκ tendsto_natCast_atTop_atTop
    have hmR : Tendsto (fun n : ℕ ↦ (m n : ℝ)) atTop atTop := tendsto_atTop_mono' atTop hdom hlin
    rw [tendsto_atTop_atTop] at hmR ⊢
    intro b
    obtain ⟨N, hN⟩ := hmR (b : ℝ)
    exact ⟨N, fun n hn ↦ by exact_mod_cast hN n hn⟩
  have hlo : Tendsto (fun n : ℕ ↦ c - 2 * κ / (n : ℝ)) atTop (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := c)).sub (tendsto_const_div_atTop_nhds_zero_nat (2 * κ))
  have hhi : Tendsto (fun n : ℕ ↦ c - κ / (n : ℝ)) atTop (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := c)).sub (tendsto_const_div_atTop_nhds_zero_nat κ)
  have hev : ∀ᶠ n : ℕ in atTop,
      c - 2 * κ / (n : ℝ) ≤ Real.log (n : ℝ) - κ * ((m n : ℝ) / (n : ℝ)) ∧
        Real.log (n : ℝ) - κ * ((m n : ℝ) / (n : ℝ)) ≤ c - κ / (n : ℝ) := by
    filter_upwards [hlog_top.eventually_ge_atTop c, eventually_ge_atTop 1] with n hlog hn1
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have harg_nn : 0 ≤ (n : ℝ) * (Real.log (n : ℝ) - c) / κ :=
      div_nonneg (mul_nonneg hnpos.le (sub_nonneg.mpr hlog)) hκ.le
    have hceil_lo : (n : ℝ) * (Real.log (n : ℝ) - c) / κ ≤
        (Nat.ceil ((n : ℝ) * (Real.log (n : ℝ) - c) / κ) : ℝ) := Nat.le_ceil _
    have hceil_hi : (Nat.ceil ((n : ℝ) * (Real.log (n : ℝ) - c) / κ) : ℝ) <
        (n : ℝ) * (Real.log (n : ℝ) - c) / κ + 1 := Nat.ceil_lt_add_one harg_nn
    have hm_eq : (m n : ℝ) = (Nat.ceil ((n : ℝ) * (Real.log (n : ℝ) - c) / κ) : ℝ) + 1 := by
      push_cast [m]; rfl
    have h1 : (Real.log (n : ℝ) - c) / κ + 1 / (n : ℝ) ≤ (m n : ℝ) / (n : ℝ) := by
      rw [le_div_iff₀ hnpos, hm_eq]
      calc ((Real.log (n : ℝ) - c) / κ + 1 / (n : ℝ)) * (n : ℝ)
          = (n : ℝ) * (Real.log (n : ℝ) - c) / κ + 1 := by field_simp [hnpos.ne']
        _ ≤ _ := by linarith
    have h2 : (m n : ℝ) / (n : ℝ) < (Real.log (n : ℝ) - c) / κ + 2 / (n : ℝ) := by
      rw [div_lt_iff₀ hnpos, hm_eq]
      calc (Nat.ceil ((n : ℝ) * (Real.log (n : ℝ) - c) / κ) : ℝ) + 1
          < (n : ℝ) * (Real.log (n : ℝ) - c) / κ + 2 := by linarith
        _ = ((Real.log (n : ℝ) - c) / κ + 2 / (n : ℝ)) * (n : ℝ) := by field_simp [hnpos.ne']
    have hmul1 := mul_le_mul_of_nonneg_left h1 hκ.le
    have hmul2 := mul_lt_mul_of_pos_left h2 hκ
    have hrew1 : κ * ((Real.log (n : ℝ) - c) / κ + 1 / (n : ℝ)) =
        Real.log (n : ℝ) - c + κ / (n : ℝ) := by field_simp [hκ.ne']
    have hrew2 : κ * ((Real.log (n : ℝ) - c) / κ + 2 / (n : ℝ)) =
        Real.log (n : ℝ) - c + 2 * κ / (n : ℝ) := by field_simp [hκ.ne']
    exact ⟨by linarith, by linarith⟩
  exact ⟨hm_top, tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)⟩

private lemma tendsto_even_crit_seq (κ c : ℝ) (hκ : 0 < κ) :
    let m : ℕ → ℕ := fun n ↦ 2 * (Nat.ceil ((n : ℝ) * (Real.log (n : ℝ) - c) / (2 * κ)) + 1)
    Tendsto m atTop atTop ∧
      Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) - ((m n : ℝ) / (n : ℝ)) * κ) atTop (𝓝 c) := by
  intro m
  have h2κ : 0 < 2 * κ := by positivity
  obtain ⟨hm₀_top, hlam₀⟩ := tendsto_crit_seq (2 * κ) c h2κ
  have hm_top : Tendsto m atTop atTop := by
    rw [tendsto_atTop_atTop] at hm₀_top ⊢
    intro b
    obtain ⟨N, hN⟩ := hm₀_top b
    exact ⟨N, fun n hn ↦ (hN n hn).trans (by dsimp only [m]; omega)⟩
  have hlam : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) - ((m n : ℝ) / (n : ℝ)) * κ) atTop (𝓝 c) := by
    refine hlam₀.congr fun n ↦ ?_
    have hm_cast : (m n : ℝ) =
        2 * ((Nat.ceil ((n : ℝ) * (Real.log (n : ℝ) - c) / (2 * κ)) + 1 : ℕ) : ℝ) := by
      push_cast [m]; rfl
    rw [hm_cast]
    ring
  exact ⟨hm_top, hlam⟩

/-- Joint non-vacuity witness for `Theorem \ref{Theorem_1}`: there exists a non-degenerate
probability distribution `P` on `ℕ × unitInterval` supported on multiple sizes `{2, 3}` with
edge probability `1 / 2 ∈ (0, 1)` satisfying `Integrable sizeDegLogWeight P` and
`0 < communityAlpha P`, together with sequences `m_sub, m_crit, m_sup → ∞` witnessing all three
scaling regimes of `theorem1`. -/
theorem theorem1_nonvacuous_witness (c : ℝ) :
    ∃ (P : Measure (ℕ × unitInterval)) (_ : IsProbabilityMeasure P)
      (m_sub m_crit m_sup : ℕ → ℕ),
      Integrable sizeDegLogWeight P ∧
      0 < communityAlpha P ∧
      Tendsto m_sub atTop atTop ∧
      Tendsto m_crit atTop atTop ∧
      Tendsto m_sup atTop atTop ∧
      Tendsto (fun n ↦ (iidSuperpositionGraphLaw n (m_sub n) P).real {G | G.Connected})
        atTop (𝓝 1) ∧
      Tendsto (fun n ↦ (iidSuperpositionGraphLaw n (m_crit n) P).real {G | G.Connected})
        atTop (𝓝 (Real.exp (-Real.exp c))) ∧
      Tendsto (fun n ↦ (iidSuperpositionGraphLaw n (m_sup n) P).real {G | G.Connected})
        atTop (𝓝 0) := by
  let q₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let P : Measure (ℕ × unitInterval) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac (2, q₀) + (1 / 2 : ℝ≥0∞) • Measure.dirac (3, q₀)
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_dirac_half_mix (2, q₀) (3, q₀)
  have hintP : Integrable sizeDegLogWeight P := integrable_dirac_smul_half
  have hα : 0 < communityAlpha P := by
    rw [communityAlpha_def, integral_dirac_half_mix]
    norm_num [q₀]
  have hκ_eq : communityKappa P = 13 / 8 := by
    rw [communityKappa_def, integral_dirac_half_mix]
    norm_num [q₀, communityDegreeProb_def]
  let m_sub : ℕ → ℕ := fun n ↦ n ^ 2 + 1
  let m_crit : ℕ → ℕ := fun n ↦ Nat.ceil ((n : ℝ) * (Real.log (n : ℝ) - c) / (13 / 8)) + 1
  let m_sup : ℕ → ℕ := fun n ↦ n + 1
  have hm_sub_top : Tendsto m_sub atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by dsimp [m_sub]; nlinarith⟩
  have hm_sup_top : Tendsto m_sup atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by dsimp [m_sup]; omega⟩
  obtain ⟨hm_crit_top, hlam_crit_raw⟩ := tendsto_crit_seq (13 / 8) c (by norm_num)
  have hlam_sub : Tendsto (fun n ↦ communityLambda n (m_sub n) P) atTop atBot := by
    refine tendsto_atBot_mono' atTop ?_ tendsto_log_sub_atBot
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    rw [communityLambda_def, hκ_eq]
    have hsq : (n : ℝ) ^ 2 ≤ (m_sub n : ℝ) := by dsimp [m_sub]; push_cast; linarith
    have hdiv : (n : ℝ) ≤ (m_sub n : ℝ) / (n : ℝ) := (le_div_iff₀ hnpos).mpr (by nlinarith)
    nlinarith
  have hlam_crit : Tendsto (fun n ↦ communityLambda n (m_crit n) P) atTop (𝓝 c) := by
    refine hlam_crit_raw.congr fun n ↦ ?_
    rw [communityLambda_def, hκ_eq]
  have hlam_sup : Tendsto (fun n ↦ communityLambda n (m_sup n) P) atTop atTop := by
    have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hsub := hlog_top.atTop_add (tendsto_const_nhds (x := -(4 : ℝ)))
    refine tendsto_atTop_mono' atTop ?_ hsub
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
    have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
    have hfrac : (m_sup n : ℝ) / (n : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hnpos]
      push_cast [m_sup]
      linarith
    rw [communityLambda_def, hκ_eq]
    linarith
  exact ⟨P, hP, m_sub, m_crit, m_sup, hintP, hα, hm_sub_top, hm_crit_top, hm_sup_top,
    (theorem1 hintP hα hm_sub_top).1 hlam_sub,
    (theorem1 hintP hα hm_crit_top).2.1 c hlam_crit,
    (theorem1 hintP hα hm_sup_top).2.2 hlam_sup⟩

/-- Joint non-vacuity witness for `Theorem \ref{Theorem_2}`: there exists a non-degenerate
limiting distribution `P` and genuinely non-i.i.d. deterministic community triangular arrays
`μ n i` (with distinct communities `μ n 0 ≠ μ n 1` for `n ≥ 3` and distinct edge densities
`1 / 2, 1 / 3 ∈ (0, 1)`) satisfying all hypotheses of `theorem2` across all three scaling
regimes (`λ^* → -∞`, `λ^* → c`, `λ^* → +∞`). -/
theorem theorem2_nonvacuous_witness (c : ℝ) :
    ∃ (P : Measure (ℕ × unitInterval)) (_ : IsProbabilityMeasure P)
      (m_sub m_crit m_sup : ℕ → ℕ)
      (μ_sub : (n : ℕ) → Fin (m_sub n) → Measure (ℕ × unitInterval))
      (μ_crit : (n : ℕ) → Fin (m_crit n) → Measure (ℕ × unitInterval))
      (μ_sup : (n : ℕ) → Fin (m_sup n) → Measure (ℕ × unitInterval))
      (_ : ∀ n i, IsProbabilityMeasure (μ_sub n i))
      (_ : ∀ n i, IsProbabilityMeasure (μ_crit n i))
      (_ : ∀ n i, IsProbabilityMeasure (μ_sup n i)),
      Integrable sizeDegLogWeight P ∧
      0 < communityAlpha P ∧
      Tendsto m_sub atTop atTop ∧
      Tendsto m_crit atTop atTop ∧
      Tendsto m_sup atTop atTop ∧
      (∀ n ≥ 3, ∃ i j : Fin (m_crit n), μ_crit n i ≠ μ_crit n j) ∧
      (∀ n i, μ_sub n i {p | n < p.1} = 0) ∧
      (∀ n i, μ_crit n i {p | n < p.1} = 0) ∧
      (∀ n i, μ_sup n i {p | n < p.1} = 0) ∧
      (∀ f : (ℕ × unitInterval) →ᵇ ℝ,
        Tendsto (fun n ↦ ∫ p, f p ∂(communityAvgMeasure (μ_sub n))) atTop (𝓝 (∫ p, f p ∂P))) ∧
      (∀ f : (ℕ × unitInterval) →ᵇ ℝ,
        Tendsto (fun n ↦ ∫ p, f p ∂(communityAvgMeasure (μ_crit n))) atTop (𝓝 (∫ p, f p ∂P))) ∧
      (∀ f : (ℕ × unitInterval) →ᵇ ℝ,
        Tendsto (fun n ↦ ∫ p, f p ∂(communityAvgMeasure (μ_sup n))) atTop (𝓝 (∫ p, f p ∂P))) ∧
      Tendsto (fun n ↦ ∫ p, sizeDegLogWeight p ∂(communityAvgMeasure (μ_sub n)))
        atTop (𝓝 (∫ p, sizeDegLogWeight p ∂P)) ∧
      Tendsto (fun n ↦ ∫ p, sizeDegLogWeight p ∂(communityAvgMeasure (μ_crit n)))
        atTop (𝓝 (∫ p, sizeDegLogWeight p ∂P)) ∧
      Tendsto (fun n ↦ ∫ p, sizeDegLogWeight p ∂(communityAvgMeasure (μ_sup n)))
        atTop (𝓝 (∫ p, sizeDegLogWeight p ∂P)) ∧
      Tendsto (fun n ↦ (superpositionGraphLaw n (m_sub n) (μ_sub n)).real {G | G.Connected})
        atTop (𝓝 1) ∧
      Tendsto (fun n ↦ (superpositionGraphLaw n (m_crit n) (μ_crit n)).real {G | G.Connected})
        atTop (𝓝 (Real.exp (-Real.exp c))) ∧
      Tendsto (fun n ↦ (superpositionGraphLaw n (m_sup n) (μ_sup n)).real {G | G.Connected})
        atTop (𝓝 0) := by
  let q₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let q₁ : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
  let P : Measure (ℕ × unitInterval) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac (2, q₀) + (1 / 2 : ℝ≥0∞) • Measure.dirac (3, q₁)
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_dirac_half_mix (2, q₀) (3, q₁)
  have hintP : Integrable sizeDegLogWeight P := integrable_dirac_smul_half
  have hα : 0 < communityAlpha P := by
    rw [communityAlpha_def, integral_dirac_half_mix]
    norm_num [q₀, q₁]
  have hκ_eq : communityKappa P = 4 / 3 := by
    rw [communityKappa_def, integral_dirac_half_mix]
    norm_num [q₀, q₁, communityDegreeProb_def]
  let mkμ : (m : ℕ → ℕ) → (n : ℕ) → Fin (m n) → Measure (ℕ × unitInterval) :=
    fun _ n i ↦
      if n < 3 then Measure.dirac (0, q₀)
      else if i.val % 2 = 0 then Measure.dirac (2, q₀)
      else Measure.dirac (3, q₁)
  have hprob : ∀ (m : ℕ → ℕ) n i, IsProbabilityMeasure (mkμ m n i) := fun m n i ↦ by
    dsimp only [mkμ]
    split_ifs <;> exact Measure.dirac.isProbabilityMeasure
  have hsupp_mk : ∀ (m : ℕ → ℕ) n i, mkμ m n i {p | n < p.1} = 0 := fun m n i ↦ by
    dsimp only [mkμ]
    have hmeas : MeasurableSet {p : ℕ × unitInterval | n < p.1} :=
      (isOpen_discrete {x : ℕ | n < x}).measurableSet.preimage measurable_fst
    split_ifs with hn3 hi2 <;> rw [Measure.dirac_apply' _ hmeas]
    · simp [Set.indicator]
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, ite_eq_right_iff]
      intro hlt; omega
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, ite_eq_right_iff]
      intro hlt; omega
  have havg_eq : ∀ {k : ℕ → ℕ} (hk : ∀ n, 1 ≤ k n) (n : ℕ), 3 ≤ n →
      communityAvgMeasure (mkμ (fun r ↦ 2 * k r) n) = P := by
    intro k hk n hn3
    let m := fun r ↦ 2 * k r
    let μ := mkμ m n
    have hn_not : ¬ n < 3 := by omega
    let e : (Fin 2 × Fin (k n)) ≃ Fin (2 * k n) :=
      { toFun := fun ⟨b, j⟩ ↦ ⟨2 * j.val + b.val, by omega⟩
        invFun := fun i ↦ (⟨i.val % 2, Nat.mod_lt _ (by norm_num)⟩, ⟨i.val / 2, by omega⟩)
        left_inv := fun ⟨b, j⟩ ↦ by
          ext
          · change (2 * j.val + b.val) % 2 = b.val; omega
          · change (2 * j.val + b.val) / 2 = j.val; omega
        right_inv := fun i ↦ by
          ext
          change 2 * (i.val / 2) + i.val % 2 = i.val; omega }
    have hsum_eq : ∑ i : Fin (2 * k n), μ i = (k n : ℝ≥0∞) •
        (Measure.dirac (2, q₀) + Measure.dirac (3, q₁)) := by
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fin.sum_univ_two]
      have he0 : ∀ j : Fin (k n), μ (e (0, j)) = Measure.dirac (2, q₀) := fun j ↦ by
        simp [μ, mkμ, e, hn_not]
      have he1 : ∀ j : Fin (k n), μ (e (1, j)) = Measure.dirac (3, q₁) := fun j ↦ by
        simp [μ, mkμ, e, hn_not]
      simp_rw [he0, he1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ≥0∞ (k n), ← smul_add]
    have hkn_ne : (k n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hk n; omega)
    have hkn_top : (k n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (k n)
    rw [communityAvgMeasure_def]
    change (((2 * k n : ℕ) : ℝ≥0∞)⁻¹) • ∑ i : Fin (2 * k n), μ i = P
    rw [hsum_eq, smul_smul, Nat.cast_mul, Nat.cast_ofNat,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top), mul_assoc,
      ENNReal.inv_mul_cancel hkn_ne hkn_top, mul_one, smul_add]
    simp only [one_div, P]
  let k_sub : ℕ → ℕ := fun n ↦ n ^ 2 + 1
  let k_crit : ℕ → ℕ := fun n ↦ Nat.ceil ((n : ℝ) * (Real.log (n : ℝ) - c) / (2 * (4 / 3))) + 1
  let k_sup : ℕ → ℕ := fun n ↦ n + 1
  let m_sub : ℕ → ℕ := fun n ↦ 2 * k_sub n
  let m_crit : ℕ → ℕ := fun n ↦ 2 * k_crit n
  let m_sup : ℕ → ℕ := fun n ↦ 2 * k_sup n
  let μ_sub := mkμ m_sub
  let μ_crit := mkμ m_crit
  let μ_sup := mkμ m_sup
  have hprob_sub := hprob m_sub
  have hprob_crit := hprob m_crit
  have hprob_sup := hprob m_sup
  have hk_sub_ge : ∀ n, 1 ≤ k_sub n := fun n ↦ by dsimp [k_sub]; omega
  have hk_crit_ge : ∀ n, 1 ≤ k_crit n := fun n ↦ by dsimp [k_crit]; omega
  have hk_sup_ge : ∀ n, 1 ≤ k_sup n := fun n ↦ by dsimp [k_sup]; omega
  have hweak_ev : ∀ {k : ℕ → ℕ} (hk : ∀ n, 1 ≤ k n) (f : (ℕ × unitInterval) →ᵇ ℝ),
      Tendsto (fun n ↦ ∫ p, f p ∂(communityAvgMeasure (mkμ (fun r ↦ 2 * k r) n)))
        atTop (𝓝 (∫ p, f p ∂P)) := fun hk f ↦
    tendsto_const_nhds.congr'
      (Filter.eventually_atTop.mpr ⟨3, fun n hn ↦ by dsimp only; rw [havg_eq hk n hn]⟩)
  have hmom_ev : ∀ {k : ℕ → ℕ} (hk : ∀ n, 1 ≤ k n),
      Tendsto (fun n ↦ ∫ p, sizeDegLogWeight p ∂(communityAvgMeasure (mkμ (fun r ↦ 2 * k r) n)))
        atTop (𝓝 (∫ p, sizeDegLogWeight p ∂P)) := fun hk ↦
    tendsto_const_nhds.congr'
      (Filter.eventually_atTop.mpr ⟨3, fun n hn ↦ by dsimp only; rw [havg_eq hk n hn]⟩)
  have hm_sub_top : Tendsto m_sub atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by dsimp [m_sub, k_sub]; nlinarith⟩
  have hm_sup_top : Tendsto m_sup atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by dsimp [m_sup, k_sup]; omega⟩
  obtain ⟨hm_crit_top, hlam_crit_raw⟩ := tendsto_even_crit_seq (4 / 3) c (by norm_num)
  have hlam_sub : Tendsto (fun n ↦ communityLambdaStar n (m_sub n) (μ_sub n)) atTop atBot := by
    refine tendsto_atBot_mono' atTop ?_ tendsto_log_sub_atBot
    filter_upwards [eventually_ge_atTop 3] with n hn3
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [communityLambdaStar_def, havg_eq hk_sub_ge n hn3, hκ_eq]
    have hsq : (n : ℝ) ^ 2 ≤ (m_sub n : ℝ) := by dsimp [m_sub, k_sub]; push_cast; nlinarith
    have hdiv : (n : ℝ) ≤ (m_sub n : ℝ) / (n : ℝ) := (le_div_iff₀ hnpos).mpr (by nlinarith)
    nlinarith
  have hlam_crit : Tendsto (fun n ↦ communityLambdaStar n (m_crit n) (μ_crit n)) atTop (𝓝 c) := by
    refine hlam_crit_raw.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n hn3
    rw [communityLambdaStar_def, havg_eq hk_crit_ge n hn3, hκ_eq]
  have hlam_sup : Tendsto (fun n ↦ communityLambdaStar n (m_sup n) (μ_sup n)) atTop atTop := by
    have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hsub := hlog_top.atTop_add (tendsto_const_nhds (x := -(8 : ℝ)))
    refine tendsto_atTop_mono' atTop ?_ hsub
    filter_upwards [eventually_ge_atTop 3] with n hn3
    have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
    have hfrac : (m_sup n : ℝ) / (n : ℝ) ≤ 4 := by
      rw [div_le_iff₀ hnpos]
      push_cast [m_sup, k_sup]
      linarith
    rw [communityLambdaStar_def, havg_eq hk_sup_ge n hn3, hκ_eq]
    linarith
  have hnoniid : ∀ n ≥ 3, ∃ i j : Fin (m_crit n), μ_crit n i ≠ μ_crit n j := by
    intro n hn3
    have hm2 : 2 ≤ m_crit n := by dsimp [m_crit, k_crit]; omega
    refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun hEq ↦ ?_⟩
    have hn_not : ¬ n < 3 := by omega
    have h0 : μ_crit n ⟨0, by omega⟩ = Measure.dirac (2, q₀) := by simp [μ_crit, mkμ, hn_not]
    have h1 : μ_crit n ⟨1, by omega⟩ = Measure.dirac (3, q₁) := by
      simp [μ_crit, mkμ, hn_not, Nat.mod_eq_of_lt (by omega : 1 < m_crit n)]
    rw [h0, h1] at hEq
    have hmeas : MeasurableSet ({(2, q₀)} : Set (ℕ × unitInterval)) := measurableSet_singleton _
    have happ := congrArg (fun ν : Measure (ℕ × unitInterval) ↦ ν {(2, q₀)}) hEq
    rw [Measure.dirac_apply' _ hmeas, Measure.dirac_apply' _ hmeas,
      Set.indicator_of_mem (Set.mem_singleton (2, q₀)),
      Set.indicator_of_notMem (by simp)] at happ
    exact one_ne_zero happ
  exact ⟨P, hP, m_sub, m_crit, m_sup, μ_sub, μ_crit, μ_sup,
    hprob_sub, hprob_crit, hprob_sup, hintP, hα, hm_sub_top, hm_crit_top, hm_sup_top, hnoniid,
    hsupp_mk m_sub, hsupp_mk m_crit, hsupp_mk m_sup,
    hweak_ev hk_sub_ge, hweak_ev hk_crit_ge, hweak_ev hk_sup_ge,
    hmom_ev hk_sub_ge, hmom_ev hk_crit_ge, hmom_ev hk_sup_ge,
    theorem2_subcritical hintP hα μ_sub (hsupp_mk m_sub) (hweak_ev hk_sub_ge)
      (hmom_ev hk_sub_ge) hm_sub_top hlam_sub,
    theorem2_critical hintP hα μ_crit (hsupp_mk m_crit) (hweak_ev hk_crit_ge)
      (hmom_ev hk_crit_ge) hm_crit_top hlam_crit,
    theorem2_supercritical hintP hα μ_sup (hsupp_mk m_sup) (hweak_ev hk_sup_ge)
      (hmom_ev hk_sup_ge) hm_sup_top hlam_sup⟩

end NonVacuity

end Papers.arxiv_2311_09317

end
