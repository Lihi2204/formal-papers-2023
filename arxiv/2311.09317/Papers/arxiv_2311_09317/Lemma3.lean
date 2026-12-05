module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mindaugas Bloznelis, Dominykas Marma, and Rimantas Vaicekauskas, "Connectivity threshold for
superpositions of Bernoulli random graphs. II", arXiv:2311.09317,
https://arxiv.org/abs/2311.09317. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2311_09317.CutBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Exponential Cut-Absence Bounds (Lemma 3, Case-1 Erratum, and Non-i.i.d. Cut Bounds)

Exponential upper bounds on the probability of having no crossing edges over a subset of
communities, covering both the i.i.d. setting and the non-i.i.d. triangular-array setting
(proved under standard Lean axioms):

1. **Coordinate factorization for `hasNoCutEdgesOn`**: `hasNoCutEdgesOn`,
   `measure_pi_real_hasNoCutEdgesOn`, `iid_measure_pi_real_hasNoCutEdgesOn`, and support and
   averaging helpers `integrable_sizeDegLogWeight_of_supp`, `integrable_sizeDegWeight_of_supp`,
   `communityAvgMeasure_supp`, `communityKappa_communityAvgMeasure_eq`.
2. **Lemma 3 (`\ref{Lemma_3}`)**: `truncDelta`, `tendsto_communityTruncKappa`,
   `lemma3_hat_q_bound`, `lemma3_hat_q_bound_two`, `lemma3_cut_prob_pow`, and
   `lemma3_cut_prob_pow_sub_k`.
3. **Case-1 source erratum and repair**: `lemma3_delta_claim_false`,
   `lemma3_truncDelta_le_repair`, and `lemma3_cut_prob_pow_repair`.
4. **Non-i.i.d. cut bounds**: `cutKappaSum`, `cutRemSum`, `measure_pi_real_hasNoCutEdgesOn_le`,
   `max_communityKappa_div_n_tendsto_zero`, `measure_pi_real_hasNoCutEdgesOn_uniform_bound`, and
   `exists_tau_hasNoCutEdgesOn_bound`.

## Source correspondence

Corresponds to Lemma `\ref{Lemma_3}` (equations `(\ref{X16})` and `(\ref{X16+1})`) and the
non-i.i.d. cut-absence bounds (`(\ref{2023-10-30})`, `(\ref{2023-10-30+2})`, `(\ref{max})`, and
`(\ref{2023-10-30+3})`) in `main.tex` (`arXiv:2311.09317`).

## Formalization Notes

In `main.tex:427, 452-455` (`arXiv:2311.09317`), Lemma `\ref{Lemma_3}` defines
`\delta_n = \tilde\lambda_{m,n} + 2 / \tilde\varkappa` and claims that
`\tilde\lambda_{m,n} \to c` and `\tilde\varkappa \to \varkappa` imply `\delta_n \le \delta`
for `\delta = 2c + 3/\varkappa`. This fails when `c < -1/\varkappa`; `lemma3_delta_claim_false`
exhibits an explicit counterexample (`c = -4`, `P = \delta_{(2,1)}`), while
`lemma3_truncDelta_le_repair` and `lemma3_cut_prob_pow_repair` establish the repaired bound with
`\delta = c + 3/\varkappa`.
-/

public section

namespace Papers.arxiv_2311_09317

open Filter Finset MeasureTheory ProbabilityTheory SimpleGraph Topology
open scoped BigOperators ENNReal unitInterval BoundedContinuousFunction

/-! ### 1. `hasNoCutEdgesOn`, factorization, and support helpers -/

section FactorizationAndSupport

/-- Event that none of the community graphs `G i` for `i ∈ H` has an edge crossing the cut
between `U` and `Uᶜ`. -/
def hasNoCutEdgesOn {n m : ℕ} (U : Finset (Fin n)) (H : Finset (Fin m))
    (G : Fin m → SimpleGraph (Fin n)) : Prop :=
  ∀ i ∈ H, hasNoCutEdges U (G i)

/-- Definitional unfolding of `Papers.arxiv_2311_09317.hasNoCutEdgesOn`. -/
theorem hasNoCutEdgesOn_def {n m : ℕ} (U : Finset (Fin n)) (H : Finset (Fin m))
    (G : Fin m → SimpleGraph (Fin n)) :
    hasNoCutEdgesOn U H G ↔ ∀ i ∈ H, hasNoCutEdges U (G i) :=
  Iff.rfl

/-- Factorization of `(Measure.pi (fun i ↦ randomCommunityLaw n (μ i))).real` for the event
`hasNoCutEdgesOn U H`. -/
theorem measure_pi_real_hasNoCutEdgesOn {n m : ℕ} (U : Finset (Fin n)) (H : Finset (Fin m))
    (μ : Fin m → Measure (ℕ × unitInterval)) [∀ i, IsProbabilityMeasure (μ i)] :
    (Measure.pi (fun i ↦ randomCommunityLaw n (μ i))).real
        {G | hasNoCutEdgesOn U H G} =
      ∏ i ∈ H, (randomCommunityLaw n (μ i)).real {G | hasNoCutEdges U G} := by
  classical
  let S : Fin m → Set (SimpleGraph (Fin n)) :=
    fun i ↦ if i ∈ H then {G | hasNoCutEdges U G} else Set.univ
  have hset : {G : Fin m → SimpleGraph (Fin n) | hasNoCutEdgesOn U H G} = Set.univ.pi S := by
    ext G
    simp only [Set.mem_ofPred_eq, hasNoCutEdgesOn_def, Set.mem_univ_pi, S]
    constructor
    · intro h i
      by_cases hi : i ∈ H
      · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hi).elim]
        exact h i hi
      · rw [ite_eq_right_iff.mpr fun hn ↦ (hi hn).elim]
        trivial
    · intro h i hi
      have hiG := h i
      rwa [ite_eq_left_iff.mpr fun hn ↦ (hn hi).elim] at hiG
  rw [hset, measure_pi_real_univ_pi]
  have hterm : ∀ i : Fin m,
      (randomCommunityLaw n (μ i)).real (S i) =
        if i ∈ H then (randomCommunityLaw n (μ i)).real {G | hasNoCutEdges U G} else 1 := by
    intro i
    by_cases hi : i ∈ H
    · simp only [S, hi, ↓reduceIte]
    · simp only [S, hi, ↓reduceIte, probReal_univ]
  simp_rw [hterm, Finset.prod_ite_mem, Finset.univ_inter]

/-- Specialization of `measure_pi_real_hasNoCutEdgesOn` to identically distributed communities. -/
theorem iid_measure_pi_real_hasNoCutEdgesOn {n m : ℕ} (U : Finset (Fin n))
    (H : Finset (Fin m)) (μ : Measure (ℕ × unitInterval)) [IsProbabilityMeasure μ] :
    (Measure.pi (fun _ : Fin m ↦ randomCommunityLaw n μ)).real
        {G | hasNoCutEdgesOn U H G} =
      ((randomCommunityLaw n μ).real {G | hasNoCutEdges U G}) ^ H.card := by
  rw [measure_pi_real_hasNoCutEdgesOn, Finset.prod_const]

private lemma continuous_sizeDegWeight_here : Continuous sizeDegWeight := by
  have hrew : sizeDegWeight =
      fun p : ℕ × unitInterval ↦ (p.1 : ℝ) * communityDegreeProb p.1 (p.2 : ℝ) := by
    funext p
    rw [sizeDegWeight_def, communityDegreeProb_def]
  rw [hrew]
  exact (continuous_of_discreteTopology.comp continuous_fst).mul continuous_communityDegreeProb

private lemma continuous_sizeDegLogWeight_here : Continuous sizeDegLogWeight := by
  have hrew : sizeDegLogWeight =
      fun p : ℕ × unitInterval ↦ sizeDegWeight p * Real.log ((p.1 : ℝ) + 1) := by
    funext p
    exact sizeDegLogWeight_def p
  rw [hrew]
  exact continuous_sizeDegWeight_here.mul
    ((continuous_of_discreteTopology (f := fun x : ℕ ↦ Real.log ((x : ℝ) + 1))).comp
      continuous_fst)

private lemma ae_fst_le_of_supp {n : ℕ} {μ : Measure (ℕ × unitInterval)}
    (hsupp : μ {p | n < p.1} = 0) : ∀ᵐ p ∂μ, p.1 ≤ n := by
  rw [ae_iff]
  rwa [show {p : ℕ × unitInterval | ¬ p.1 ≤ n} = {p | n < p.1} by ext p; exact Nat.not_le]

/-- A probability measure supported on `{p | p.1 ≤ n}` has integrable `sizeDegLogWeight`. -/
theorem integrable_sizeDegLogWeight_of_supp {n : ℕ} (μ : Measure (ℕ × unitInterval))
    [IsProbabilityMeasure μ] (hsupp : μ {p | n < p.1} = 0) :
    Integrable sizeDegLogWeight μ := by
  refine Integrable.of_bound continuous_sizeDegLogWeight_here.aestronglyMeasurable
    ((n : ℝ) * Real.log ((n : ℝ) + 1)) ?_
  filter_upwards [ae_fst_le_of_supp hsupp] with p hp
  rw [Real.norm_of_nonneg (sizeDegLogWeight_nonneg p), sizeDegLogWeight_def, sizeDegWeight_def]
  have hdeg : 1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1) ≤ 1 := by
    simpa only [← communityDegreeProb_def] using communityDegreeProb_le_one p.1 p.2.2.2
  have hdeg_nn : 0 ≤ 1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1) := by
    simpa only [← communityDegreeProb_def] using
      communityDegreeProb_nonneg p.1 p.2.2.1 p.2.2.2
  have hw : (p.1 : ℝ) * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1)) ≤ (n : ℝ) :=
    (mul_le_mul (by exact_mod_cast hp) hdeg hdeg_nn (Nat.cast_nonneg n)).trans_eq (mul_one _)
  have hlog : Real.log ((p.1 : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hp 1)
  have hlog_nn : 0 ≤ Real.log ((p.1 : ℝ) + 1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) p.1])
  exact mul_le_mul hw hlog hlog_nn (Nat.cast_nonneg n)

/-- A probability measure supported on `{p | p.1 ≤ n}` has integrable `sizeDegWeight`. -/
theorem integrable_sizeDegWeight_of_supp {n : ℕ} (μ : Measure (ℕ × unitInterval))
    [IsProbabilityMeasure μ] (hsupp : μ {p | n < p.1} = 0) :
    Integrable sizeDegWeight μ :=
  integrable_sizeDegWeight_of_integrable_logWeight (integrable_sizeDegLogWeight_of_supp μ hsupp)

private lemma integrable_kappa_integrand {P : Measure (ℕ × unitInterval)}
    (hint : Integrable sizeDegLogWeight P) :
    Integrable (fun p : ℕ × unitInterval ↦ (p.1 : ℝ) * communityDegreeProb p.1 (p.2 : ℝ)) P :=
  (integrable_sizeDegWeight_of_integrable_logWeight hint).congr
    (Filter.Eventually.of_forall fun p ↦ by
      dsimp only
      rw [sizeDegWeight_def, communityDegreeProb_def])

/-- If every component `μ i` is supported on `{p | p.1 ≤ n}`, then so is `communityAvgMeasure μ`.
-/
theorem communityAvgMeasure_supp {n m : ℕ} (μ : Fin m → Measure (ℕ × unitInterval))
    (hsupp : ∀ i, μ i {p | n < p.1} = 0) :
    communityAvgMeasure μ {p | n < p.1} = 0 := by
  rw [communityAvgMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    show (∑ i : Fin m, μ i) {p | n < p.1} = ∑ i : Fin m, μ i {p | n < p.1} by simp]
  simp [hsupp]

/-- `communityKappa` of the average measure `communityAvgMeasure μ` equals the arithmetic average
of `communityKappa (μ i)`. -/
theorem communityKappa_communityAvgMeasure_eq {m : ℕ}
    (μ : Fin m → Measure (ℕ × unitInterval)) (hint : ∀ i, Integrable sizeDegWeight (μ i)) :
    communityKappa (communityAvgMeasure μ) = (m : ℝ)⁻¹ * ∑ i : Fin m, communityKappa (μ i) := by
  have hfun : (fun p : ℕ × unitInterval ↦ (p.1 : ℝ) * communityDegreeProb p.1 (p.2 : ℝ)) =
      sizeDegWeight := by
    funext p
    rw [sizeDegWeight_def, communityDegreeProb_def]
  have hint' : ∀ i : Fin m, Integrable
      (fun p : ℕ × unitInterval ↦ (p.1 : ℝ) * communityDegreeProb p.1 (p.2 : ℝ)) (μ i) :=
    fun i ↦ hfun ▸ hint i
  simp_rw [communityKappa_def]
  exact integral_communityAvgMeasure μ hint'

end FactorizationAndSupport

/-! ### 2. Lemma 3 (`\ref{Lemma_3}`, `(\ref{X16})`, `(\ref{X16+1})`) -/

section Lemma3

/-- Truncated slack exponent `δ_n = λ̃_{m,n} + 2 / κ̃_n`. -/
noncomputable def truncDelta (n m : ℕ) (P : Measure (ℕ × unitInterval)) : ℝ :=
  communityTruncLambda n m P + 2 / communityTruncKappa n P

/-- Definitional unfolding of `Papers.arxiv_2311_09317.truncDelta`. -/
theorem truncDelta_def (n m : ℕ) (P : Measure (ℕ × unitInterval)) :
    truncDelta n m P = communityTruncLambda n m P + 2 / communityTruncKappa n P := by
  rfl

private lemma communityKappa_eq_integral_sizeDegWeight (μ : Measure (ℕ × unitInterval)) :
    communityKappa μ = ∫ p, sizeDegWeight p ∂μ := by
  rw [communityKappa_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only
  rw [sizeDegWeight_def, communityDegreeProb_def]

/-- Convergence of the truncated degree parameter `communityTruncKappa n P` to `communityKappa P`
under `Integrable sizeDegLogWeight P`. -/
theorem tendsto_communityTruncKappa {P : Measure (ℕ × unitInterval)} [IsProbabilityMeasure P]
    (hint : Integrable sizeDegLogWeight P) :
    Tendsto (fun n ↦ communityTruncKappa n P) atTop (𝓝 (communityKappa P)) := by
  let Pn : ℕ → ProbabilityMeasure (ℕ × unitInterval) :=
    fun n ↦ (truncMeasure n P).toProbabilityMeasure
  have hPn_coe : ∀ n, (Pn n : Measure (ℕ × unitInterval)) = truncMeasure n P := fun _ ↦ rfl
  have hlim := tendsto_kappa_of_tendsto_probabilityMeasure_and_logMoment
    (tendsto_truncMeasure P) hint (fun n ↦ integrable_sizeDegLogWeight_truncMeasure n hint)
    (tendsto_integral_sizeDegLogWeight_truncMeasure hint)
  rw [Measure.coe_toProbabilityMeasure] at hlim
  rw [communityKappa_eq_integral_sizeDegWeight]
  refine hlim.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [hPn_coe n, ← communityKappa_eq_integral_sizeDegWeight, communityKappa_truncMeasure]

private lemma eventually_log_div_rpow_le {β δ : ℝ} (hβ1 : β < 1) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) / (n : ℝ) ^ (1 - β) ≤ δ := by
  have h0 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 - β)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (sub_pos.mpr hβ1)).tendsto_div_nhds_zero
  exact tendsto_natCast_atTop_atTop.eventually (((tendsto_order.1 h0).2 δ hδ).mono fun _ h ↦ h.le)

private lemma one_le_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : (1 : ℝ) ≤ Real.log (n : ℝ) := by
  have he : Real.exp 1 ≤ (3 : ℝ) := le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) (he.trans h3))

/-- Sharp `1 / log n` single-community cut-absence bound (`(\ref{X16})`). -/
theorem lemma3_hat_q_bound {P : Measure (ℕ × unitInterval)} [IsProbabilityMeasure P]
    (hint : Integrable sizeDegLogWeight P) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (n : ℝ) ^ β →
      (randomCommunityLaw n P).real {G | hasNoCutEdges (initFinset n k) G} ≤
        1 - ((k : ℝ) / n) * communityTruncKappa n P + ((k : ℝ) / n) * (1 / Real.log n) := by
  let Pn : ℕ → ProbabilityMeasure (ℕ × unitInterval) :=
    fun n ↦ (truncMeasure n P).toProbabilityMeasure
  obtain ⟨N₁, hN₁⟩ := exists_integral_cutRemainderR2_mul_weight_le
    (P_n := Pn) (P := P.toProbabilityMeasure) (tendsto_truncMeasure P) hint
    (fun n ↦ integrable_sizeDegLogWeight_truncMeasure n hint)
    (tendsto_integral_sizeDegLogWeight_truncMeasure hint) hβ0 hβ1 (ε := 1 / 2) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (eventually_log_div_rpow_le hβ1 (δ := 1 / 8)
    (by norm_num))
  refine ⟨max (max N₁ N₂) 3, fun n hn k hk1 hkβ ↦ ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left N₁ N₂).trans ((le_max_left _ 3).trans hn)
  have hn2 : N₂ ≤ n := (le_max_right N₁ N₂).trans ((le_max_left _ 3).trans hn)
  have hn3 : 3 ≤ n := (le_max_right _ 3).trans hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := one_le_log_of_three_le hn3
  have hlogpos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hlog1
  have hrpow : (n : ℝ) ^ β * (n : ℝ) ^ (1 - β) = (n : ℝ) := by
    rw [← Real.rpow_add hnpos, add_sub_cancel, Real.rpow_one]
  have h8 : 8 * (k : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) := by
    have hlog_le : Real.log (n : ℝ) ≤ (1 / 8 : ℝ) * (n : ℝ) ^ (1 - β) :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hnpos (1 - β))).mp (hN₂ n hn2)
    calc 8 * (k : ℝ) * Real.log (n : ℝ)
        ≤ 8 * (n : ℝ) ^ β * Real.log (n : ℝ) := by gcongr
      _ ≤ 8 * (n : ℝ) ^ β * ((1 / 8 : ℝ) * (n : ℝ) ^ (1 - β)) := by gcongr
      _ = (n : ℝ) ^ β * (n : ℝ) ^ (1 - β) := by ring
      _ = (n : ℝ) := hrpow
  have hk2R : 2 * (k : ℝ) ≤ (n : ℝ) := by nlinarith
  have hk2 : 2 * k ≤ n := by exact_mod_cast hk2R
  have hnk : (n : ℝ) / 2 ≤ (n : ℝ) - k := by linarith
  have hr1 : ((k : ℝ) / ((n : ℝ) - k)) ^ 2 ≤
      (1 / 2 : ℝ) * ((k : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) := by
    have h1 : ((k : ℝ) / ((n : ℝ) - k)) ^ 2 ≤ ((k : ℝ) / ((n : ℝ) / 2)) ^ 2 := by
      have hdiv : (k : ℝ) / ((n : ℝ) - k) ≤ (k : ℝ) / ((n : ℝ) / 2) :=
        div_le_div_of_nonneg_left hkpos.le (by positivity) hnk
      exact pow_le_pow_left₀ (div_nonneg hkpos.le (by linarith)) hdiv 2
    have h2 : ((k : ℝ) / ((n : ℝ) / 2)) ^ 2 ≤
        (1 / 2 : ℝ) * ((k : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) := by
      have hdiv_le : 4 * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤
          (k : ℝ) / (2 * (n : ℝ) * Real.log (n : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc 4 * (k : ℝ) ^ 2 * (2 * (n : ℝ) * Real.log (n : ℝ))
            = (k : ℝ) * (8 * (k : ℝ) * Real.log (n : ℝ)) * (n : ℝ) := by ring
          _ ≤ (k : ℝ) * (n : ℝ) * (n : ℝ) := by gcongr
          _ = (k : ℝ) * (n : ℝ) ^ 2 := by ring
      calc ((k : ℝ) / ((n : ℝ) / 2)) ^ 2
          = 4 * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 := by ring
        _ ≤ (k : ℝ) / (2 * (n : ℝ) * Real.log (n : ℝ)) := hdiv_le
        _ = (1 / 2 : ℝ) * ((k : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) := by ring
    exact h1.trans h2
  have hr2 : ∫ p, cutRemainderR2 n k p.1 * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1))
        ∂(truncMeasure n P) ≤
      (1 / 2 : ℝ) * ((k : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) :=
    hN₁ n hn1 k hk1 hkβ
  have hdeg := randomCommunityLaw_real_hasNoCutEdges_le_degreeProb hk1 hk2 (truncMeasure n P)
    (truncMeasure_ae_le n P)
    (integrable_sizeDegWeight_of_integrable_logWeight
      (integrable_sizeDegLogWeight_truncMeasure n hint))
  rw [randomCommunityLaw_truncMeasure, communityKappa_truncMeasure] at hdeg
  have hsum : (1 / 2 : ℝ) * ((k : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) +
      (1 / 2 : ℝ) * ((k : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) =
      ((k : ℝ) / n) * (1 / Real.log n) := by
    field_simp [hnpos.ne', hlogpos.ne']
    ring
  linarith

/-- Single-community cut-absence bound with `2 / log n` remainder (`(\ref{X16})`). -/
theorem lemma3_hat_q_bound_two {P : Measure (ℕ × unitInterval)} [IsProbabilityMeasure P]
    (hint : Integrable sizeDegLogWeight P) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (n : ℝ) ^ β →
      (randomCommunityLaw n P).real {G | hasNoCutEdges (initFinset n k) G} ≤
        1 - ((k : ℝ) / n) * communityTruncKappa n P + ((k : ℝ) / n) * (2 / Real.log n) := by
  obtain ⟨N, hN⟩ := lemma3_hat_q_bound hint hβ0 hβ1
  refine ⟨max N 2, fun n hn k hk1 hkβ ↦ ?_⟩
  have hbase := hN n ((le_max_left N 2).trans hn) k hk1 hkβ
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right N 2).trans hn
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hle : ((k : ℝ) / n) * (1 / Real.log n) ≤ ((k : ℝ) / n) * (2 / Real.log n) := by
    gcongr
    norm_num
  linarith

/-- Exponential power bounds for `hat q_k ^ m` and `hat q_k ^ (m - r)` (`(\ref{X16+1})`). -/
theorem lemma3_cut_prob_pow {c : ℝ} {P : Measure (ℕ × unitInterval)} [IsProbabilityMeasure P]
    (hint : Integrable sizeDegLogWeight P) (hα : 0 < communityAlpha P)
    {m : ℕ → ℕ} (hlam : Tendsto (fun n ↦ communityTruncLambda n (m n) P) atTop (𝓝 c))
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (n : ℝ) ^ β →
      ((randomCommunityLaw n P).real {G | hasNoCutEdges (initFinset n k) G}) ^ (m n) ≤
        Real.exp (-(k : ℝ) * Real.log n + (k : ℝ) * truncDelta n (m n) P) ∧
      ∀ r : ℕ, r ≤ k →
        ((randomCommunityLaw n P).real {G | hasNoCutEdges (initFinset n k) G}) ^ (m n - r) ≤
          Real.exp (-(k : ℝ) * Real.log n + (k : ℝ) * truncDelta n (m n) P +
            ((k : ℝ) ^ 2 / n) * Real.log n) := by
  obtain ⟨N₁, hN₁⟩ := lemma3_hat_q_bound hint hβ0 hβ1
  have hκpos : 0 < communityKappa P :=
    communityKappa_pos_of_communityAlpha_pos (integrable_kappa_integrand hint) hα
  have hκlim := tendsto_communityTruncKappa hint
  have hloglim : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hκ_ev : ∀ᶠ (n : ℕ) in atTop, communityKappa P / 2 ≤ communityTruncKappa n P ∧
      communityTruncKappa n P ≤ Real.log (n : ℝ) := by
    have h1 : ∀ᶠ (n : ℕ) in atTop, communityKappa P / 2 ≤ communityTruncKappa n P :=
      (tendsto_order.1 hκlim).1 (communityKappa P / 2) (half_lt_self hκpos) |>.mono fun _ h ↦ h.le
    have h2 : ∀ᶠ (n : ℕ) in atTop, communityTruncKappa n P ≤ communityKappa P + 1 :=
      (tendsto_order.1 hκlim).2 (communityKappa P + 1) (by linarith) |>.mono fun _ h ↦ h.le
    have h3 : ∀ᶠ (n : ℕ) in atTop, communityKappa P + 1 ≤ Real.log (n : ℝ) :=
      hloglim.eventually_ge_atTop (communityKappa P + 1)
    filter_upwards [h1, h2, h3] with n hn1 hn2 hn3
    exact ⟨hn1, hn2.trans hn3⟩
  have hlam_div : Tendsto (fun n : ℕ ↦ -communityTruncLambda n (m n) P / Real.log (n : ℝ))
      atTop (𝓝 0) := by
    have := hlam.neg.div_atTop hloglim
    simpa only [zero_div] using this
  have hlam_ev : ∀ᶠ (n : ℕ) in atTop, -communityTruncLambda n (m n) P / Real.log (n : ℝ) ≤ 1 :=
    ((tendsto_order.1 hlam_div).2 1 zero_lt_one).mono fun _ h ↦ h.le
  have hm_div : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop atTop := by
    have hsub' : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) - communityTruncLambda n (m n) P)
        atTop atTop := by
      have hbd : ∀ᶠ (n : ℕ) in atTop, Real.log (n : ℝ) + (-c - 1) ≤
          Real.log (n : ℝ) - communityTruncLambda n (m n) P := by
        have := (tendsto_order.1 hlam).2 (c + 1) (by linarith)
        exact this.mono fun _ h ↦ by linarith
      exact tendsto_atTop_mono' atTop hbd (hloglim.atTop_add tendsto_const_nhds)
    have hq : Tendsto (fun n : ℕ ↦
        (Real.log (n : ℝ) - communityTruncLambda n (m n) P) / communityTruncKappa n P)
        atTop atTop := by
      have hbd : ∀ᶠ (n : ℕ) in atTop,
          (Real.log (n : ℝ) - communityTruncLambda n (m n) P) / (communityKappa P + 1) ≤
            (Real.log (n : ℝ) - communityTruncLambda n (m n) P) / communityTruncKappa n P := by
        have hup : ∀ᶠ (n : ℕ) in atTop, communityTruncKappa n P ≤ communityKappa P + 1 :=
          (tendsto_order.1 hκlim).2 (communityKappa P + 1) (by linarith) |>.mono fun _ h ↦ h.le
        have hnum : ∀ᶠ (n : ℕ) in atTop, 0 ≤ Real.log (n : ℝ) - communityTruncLambda n (m n) P :=
          hsub'.eventually_ge_atTop 0
        filter_upwards [hκ_ev, hup, hnum] with n hκ hupn hnumn
        exact div_le_div_of_nonneg_left hnumn (by linarith [hκpos, hκ.1]) hupn
      exact tendsto_atTop_mono' atTop hbd
        (Tendsto.atTop_div_const (by linarith [hκpos]) hsub')
    refine hq.congr' ?_
    filter_upwards [hκ_ev, eventually_ge_atTop 1] with n hκ hn1
    have hκne : communityTruncKappa n P ≠ 0 := by linarith [hκpos, hκ.1]
    have hnne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [communityTruncLambda_def]
    field_simp [hκne, hnne]
    ring
  have hm_ev : ∀ᶠ (n : ℕ) in atTop, (n : ℝ) ≤ (m n : ℝ) := by
    filter_upwards [hm_div.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hm1 hn1
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    exact (one_le_div hnpos).mp hm1
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hκ_ev.and (hlam_ev.and hm_ev))
  refine ⟨max (max N₁ N₂) 2, fun n hn k hk1 hkβ ↦ ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left N₁ N₂).trans ((le_max_left _ 2).trans hn)
  have hn2 : N₂ ≤ n := (le_max_right N₁ N₂).trans ((le_max_left _ 2).trans hn)
  have hn_two : 2 ≤ n := (le_max_right _ 2).trans hn
  obtain ⟨⟨hκ_lo, hκ_log⟩, hlam_bd, hnm⟩ := hN₂ n hn2
  have hκ_pos : 0 < communityTruncKappa n P := by linarith [hκpos]
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn_two)
  have hq := hN₁ n hn1 k hk1 hkβ
  set qhat : ℝ := (randomCommunityLaw n P).real {G | hasNoCutEdges (initFinset n k) G}
  set x : ℝ := -((k : ℝ) / n) * communityTruncKappa n P + ((k : ℝ) / n) * (1 / Real.log n)
  have hq_le_exp : qhat ≤ Real.exp x := by
    have h1 : qhat ≤ 1 + x := by linarith
    exact h1.trans (by linarith [Real.add_one_le_exp x])
  have hm_exp : (m n : ℝ) * x ≤ -(k : ℝ) * Real.log n + (k : ℝ) * truncDelta n (m n) P := by
    have hm_eq : (m n : ℝ) / (n : ℝ) =
        (Real.log (n : ℝ) - communityTruncLambda n (m n) P) / communityTruncKappa n P := by
      rw [communityTruncLambda_def]
      field_simp [hκ_pos.ne']
      ring
    have hmx : (m n : ℝ) * x = -(k : ℝ) * Real.log (n : ℝ) +
        (k : ℝ) * (communityTruncLambda n (m n) P +
          (1 - communityTruncLambda n (m n) P / Real.log (n : ℝ)) / communityTruncKappa n P) := by
      have hx1 : (m n : ℝ) * x = (k : ℝ) * (-(communityTruncKappa n P * ((m n : ℝ) / n)) +
          ((m n : ℝ) / n) / Real.log (n : ℝ)) := by
        dsimp only [x]
        ring
      rw [hx1, hm_eq]
      field_simp [hκ_pos.ne', hlogpos.ne']
      ring
    have hfrac : (1 - communityTruncLambda n (m n) P / Real.log (n : ℝ)) / communityTruncKappa n P ≤
        2 / communityTruncKappa n P := by
      refine div_le_div_of_nonneg_right ?_ hκ_pos.le
      linarith [show -communityTruncLambda n (m n) P / Real.log (n : ℝ) =
        -(communityTruncLambda n (m n) P / Real.log (n : ℝ)) from neg_div _ _]
    rw [hmx, truncDelta_def]
    gcongr
  refine ⟨?_, fun r hrk ↦ ?_⟩
  · calc qhat ^ m n
        ≤ (Real.exp x) ^ m n := pow_le_pow_left₀ measureReal_nonneg hq_le_exp (m n)
      _ = Real.exp ((m n : ℝ) * x) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (-(k : ℝ) * Real.log n + (k : ℝ) * truncDelta n (m n) P) :=
          Real.exp_le_exp.mpr hm_exp
  · have hkn_R : (k : ℝ) ≤ (n : ℝ) :=
      hkβ.trans ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
        hβ1.le).trans_eq (Real.rpow_one _))
    have hr_le_m : r ≤ m n := by
      have hrR : (r : ℝ) ≤ (m n : ℝ) := ((Nat.cast_le.mpr hrk).trans hkn_R).trans hnm
      exact_mod_cast hrR
    have hsub_cast : ((m n - r : ℕ) : ℝ) = (m n : ℝ) - (r : ℝ) := Nat.cast_sub hr_le_m
    have hr_term : -(r : ℝ) * x ≤ ((k : ℝ) ^ 2 / n) * Real.log n := by
      have hr1 : -(r : ℝ) * x ≤ (r : ℝ) * (((k : ℝ) / n) * communityTruncKappa n P) := by
        have hpos_rem : 0 ≤ (r : ℝ) * (((k : ℝ) / n) * (1 / Real.log n)) := by positivity
        dsimp only [x]
        linarith
      have hr2 : (r : ℝ) * (((k : ℝ) / n) * communityTruncKappa n P) ≤
          (k : ℝ) * (((k : ℝ) / n) * communityTruncKappa n P) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hrk) (by positivity)
      have hr3 : (k : ℝ) * (((k : ℝ) / n) * communityTruncKappa n P) ≤
          ((k : ℝ) ^ 2 / n) * Real.log n := by
        rw [show (k : ℝ) * (((k : ℝ) / n) * communityTruncKappa n P) =
          ((k : ℝ) ^ 2 / n) * communityTruncKappa n P by ring]
        exact mul_le_mul_of_nonneg_left hκ_log (by positivity)
      exact hr1.trans (hr2.trans hr3)
    calc qhat ^ (m n - r)
        ≤ (Real.exp x) ^ (m n - r) := pow_le_pow_left₀ measureReal_nonneg hq_le_exp (m n - r)
      _ = Real.exp (((m n - r : ℕ) : ℝ) * x) := by rw [← Real.exp_nat_mul]
      _ = Real.exp ((m n : ℝ) * x + -(r : ℝ) * x) := by rw [hsub_cast]; ring_nf
      _ ≤ Real.exp (-(k : ℝ) * Real.log n + (k : ℝ) * truncDelta n (m n) P +
            ((k : ℝ) ^ 2 / n) * Real.log n) :=
          Real.exp_le_exp.mpr (add_le_add hm_exp hr_term)

/-- Specialization of `lemma3_cut_prob_pow` at `r = k` (`(\ref{X16+1})`). -/
theorem lemma3_cut_prob_pow_sub_k {c : ℝ} {P : Measure (ℕ × unitInterval)}
    [IsProbabilityMeasure P] (hint : Integrable sizeDegLogWeight P)
    (hα : 0 < communityAlpha P) {m : ℕ → ℕ}
    (hlam : Tendsto (fun n ↦ communityTruncLambda n (m n) P) atTop (𝓝 c))
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (n : ℝ) ^ β →
      ((randomCommunityLaw n P).real {G | hasNoCutEdges (initFinset n k) G}) ^ (m n - k) ≤
        Real.exp (-(k : ℝ) * Real.log n + (k : ℝ) * truncDelta n (m n) P +
          ((k : ℝ) ^ 2 / n) * Real.log n) := by
  obtain ⟨N, hN⟩ := lemma3_cut_prob_pow hint hα hlam hβ0 hβ1
  exact ⟨N, fun n hn k hk1 hkβ ↦ (hN n hn k hk1 hkβ).2 k le_rfl⟩

end Lemma3

/-! ### 3. Case-1 source erratum on `δ = 2c + 3/κ` (`main.tex:427, 452-455`) and repair -/

section Case1Erratum

/-- Case-1 source erratum: the claim in `main.tex:427, 452-455` that `\tilde\lambda_{m,n} \to c`
and `\tilde\varkappa \to \varkappa` imply `\delta_n \le 2c + 3/\varkappa` eventually fails when
`c < -1/\varkappa`, as witnessed by `P = \delta_{(2,1)}` and `c = -4`. -/
theorem lemma3_delta_claim_false :
    ∃ (P : Measure (ℕ × unitInterval)) (_ : IsProbabilityMeasure P) (c : ℝ) (m : ℕ → ℕ),
      Tendsto m atTop atTop ∧ Integrable sizeDegLogWeight P ∧ 0 < communityAlpha P ∧
      Tendsto (fun n ↦ communityTruncLambda n (m n) P) atTop (𝓝 c) ∧
      ¬ (∀ᶠ n in atTop, truncDelta n (m n) P ≤ 2 * c + 3 / communityKappa P) := by
  let P : Measure (ℕ × unitInterval) := Measure.dirac (2, (1 : unitInterval))
  let c : ℝ := -4
  let m : ℕ → ℕ := fun n ↦ Nat.ceil ((n : ℝ) * (Real.log (n : ℝ) - c) / 2)
  have hP : IsProbabilityMeasure P := Measure.dirac.isProbabilityMeasure
  have hint : Integrable sizeDegLogWeight P := integrable_dirac eNorm_lt_top
  have hα : 0 < communityAlpha P := by
    rw [communityAlpha_def, integral_dirac]
    simp
  have hκ : communityKappa P = 2 := by
    rw [communityKappa_def, integral_dirac]
    simp [communityDegreeProb_def]
  have hκ_trunc : ∀ n ≥ 2, communityTruncKappa n P = 2 := fun n hn ↦ by
    rw [communityTruncKappa_def, integral_dirac]
    dsimp only
    rw [← Nat.cast_min, min_eq_left hn, communityDegreeProb_def]
    norm_num
  have hm_ge : ∀ n ≥ 1, 2 * n ≤ m n := fun n hn ↦ by
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have hle : (2 * n : ℝ) ≤ (n : ℝ) * (Real.log (n : ℝ) - c) / 2 := by
      dsimp only [c]
      nlinarith
    exact_mod_cast hle.trans (Nat.le_ceil _)
  have hm_top : Tendsto m atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨max b 1, fun n hn ↦ by
      have := hm_ge n ((le_max_right b 1).trans hn)
      have := (le_max_left b 1).trans hn
      omega⟩
  have hlam_ev : ∀ n : ℕ, 2 ≤ n → c - 2 / (n : ℝ) < communityTruncLambda n (m n) P ∧
      communityTruncLambda n (m n) P ≤ c := fun n hn ↦ by
    have hn1 : 1 ≤ n := by omega
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have harg_nn : 0 ≤ (n : ℝ) * (Real.log (n : ℝ) - c) / 2 := by
      dsimp only [c]
      rw [sub_neg_eq_add]
      positivity
    have hlo : (n : ℝ) * (Real.log (n : ℝ) - c) / 2 ≤ (m n : ℝ) := Nat.le_ceil _
    have hhi : (m n : ℝ) < (n : ℝ) * (Real.log (n : ℝ) - c) / 2 + 1 := Nat.ceil_lt_add_one harg_nn
    rw [communityTruncLambda_def, hκ_trunc n hn]
    have hlo' : Real.log (n : ℝ) - c ≤ 2 * ((m n : ℝ) / (n : ℝ)) := by
      have hmul : (n : ℝ) * (Real.log (n : ℝ) - c) ≤ 2 * (m n : ℝ) := by linarith
      calc Real.log (n : ℝ) - c
          = ((n : ℝ) * (Real.log (n : ℝ) - c)) / (n : ℝ) := by field_simp [hnpos.ne']
        _ ≤ (2 * (m n : ℝ)) / (n : ℝ) := div_le_div_of_nonneg_right hmul hnpos.le
        _ = 2 * ((m n : ℝ) / (n : ℝ)) := by ring
    have hhi' : 2 * ((m n : ℝ) / (n : ℝ)) < Real.log (n : ℝ) - c + 2 / (n : ℝ) := by
      have : (m n : ℝ) / (n : ℝ) < (Real.log (n : ℝ) - c) / 2 + 1 / (n : ℝ) := by
        rw [div_lt_iff₀ hnpos]
        calc (m n : ℝ)
            < (n : ℝ) * (Real.log (n : ℝ) - c) / 2 + 1 := hhi
          _ = ((Real.log (n : ℝ) - c) / 2 + 1 / (n : ℝ)) * (n : ℝ) := by
              field_simp [hnpos.ne']
      linarith [show 2 / (n : ℝ) = 2 * (1 / (n : ℝ)) from by ring]
    exact ⟨by linarith, by linarith⟩
  have hlam : Tendsto (fun n ↦ communityTruncLambda n (m n) P) atTop (𝓝 c) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)))
      tendsto_const_nhds
      (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ (hlam_ev n hn).1.le⟩)
      (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ (hlam_ev n hn).2⟩)
  have hnot : ¬ (∀ᶠ n in atTop, truncDelta n (m n) P ≤ 2 * c + 3 / communityKappa P) := by
    intro hev
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    let n : ℕ := max N 2
    have hn2 : 2 ≤ n := le_max_right N 2
    have hbd := hN n (le_max_left N 2)
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have h2n : 2 / (n : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hnR
    have hδ : truncDelta n (m n) P > -4 := by
      rw [truncDelta_def, hκ_trunc n hn2]
      linarith [(hlam_ev n hn2).1]
    rw [hκ] at hbd
    dsimp only [c] at hbd
    linarith
  exact ⟨P, hP, c, m, hm_top, hint, hα, hlam, hnot⟩

/-- Repaired upper bound on `truncDelta n (m n) P`: for every `c : ℝ`, eventually
`truncDelta n (m n) P ≤ c + 3 / communityKappa P`. -/
theorem lemma3_truncDelta_le_repair {c : ℝ} {P : Measure (ℕ × unitInterval)}
    [IsProbabilityMeasure P] (hint : Integrable sizeDegLogWeight P)
    (hα : 0 < communityAlpha P) {m : ℕ → ℕ}
    (hlam : Tendsto (fun n ↦ communityTruncLambda n (m n) P) atTop (𝓝 c)) :
    ∀ᶠ n in atTop, truncDelta n (m n) P ≤ c + 3 / communityKappa P := by
  have hκpos : 0 < communityKappa P :=
    communityKappa_pos_of_communityAlpha_pos (integrable_kappa_integrand hint) hα
  have hδ : Tendsto (fun n ↦ truncDelta n (m n) P) atTop (𝓝 (c + 2 / communityKappa P)) := by
    simp_rw [truncDelta_def]
    exact hlam.add (tendsto_const_nhds.div (tendsto_communityTruncKappa hint) hκpos.ne')
  have hlt : c + 2 / communityKappa P < c + 3 / communityKappa P := by
    have : (2 : ℝ) / communityKappa P < 3 / communityKappa P :=
      div_lt_div_of_pos_right (by norm_num) hκpos
    linarith
  exact ((tendsto_order.1 hδ).2 (c + 3 / communityKappa P) hlt).mono fun _ h ↦ h.le

/-- Repaired Lemma `\ref{Lemma_3}` (`(\ref{X16+1})`) with `truncDelta n (m n) P` replaced by the
sharp limit bound `c + 3 / communityKappa P`. -/
theorem lemma3_cut_prob_pow_repair {c : ℝ} {P : Measure (ℕ × unitInterval)}
    [IsProbabilityMeasure P] (hint : Integrable sizeDegLogWeight P)
    (hα : 0 < communityAlpha P) {m : ℕ → ℕ}
    (hlam : Tendsto (fun n ↦ communityTruncLambda n (m n) P) atTop (𝓝 c))
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (n : ℝ) ^ β →
      ((randomCommunityLaw n P).real {G | hasNoCutEdges (initFinset n k) G}) ^ (m n) ≤
        Real.exp (-(k : ℝ) * Real.log n + (k : ℝ) * (c + 3 / communityKappa P)) ∧
      ∀ r : ℕ, r ≤ k →
        ((randomCommunityLaw n P).real {G | hasNoCutEdges (initFinset n k) G}) ^ (m n - r) ≤
          Real.exp (-(k : ℝ) * Real.log n + (k : ℝ) * (c + 3 / communityKappa P) +
            ((k : ℝ) ^ 2 / n) * Real.log n) := by
  obtain ⟨N₁, hN₁⟩ := lemma3_cut_prob_pow hint hα hlam hβ0 hβ1
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (lemma3_truncDelta_le_repair hint hα hlam)
  refine ⟨max N₁ N₂, fun n hn k hk1 hkβ ↦ ?_⟩
  have hbase := hN₁ n ((le_max_left N₁ N₂).trans hn) k hk1 hkβ
  have hrep := hN₂ n ((le_max_right N₁ N₂).trans hn)
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk_mul : (k : ℝ) * truncDelta n (m n) P ≤ (k : ℝ) * (c + 3 / communityKappa P) :=
    mul_le_mul_of_nonneg_left hrep hk_nn
  refine ⟨hbase.1.trans (Real.exp_le_exp.mpr (by linarith)), fun r hrk ↦ ?_⟩
  exact (hbase.2 r hrk).trans (Real.exp_le_exp.mpr (by linarith))

end Case1Erratum

/-! ### 4. Non-i.i.d. cut bounds (`(\ref{2023-10-30})`, `(\ref{max})`, `(\ref{2023-10-30+3})`) -/

section NonIidCutBounds

/-- Sum `S_1(H) = ∑_{i ∈ H} κ_{n,i}` of community degree parameters over `H ⊆ Fin m`. -/
noncomputable def cutKappaSum {m : ℕ} (μ : Fin m → Measure (ℕ × unitInterval))
    (H : Finset (Fin m)) : ℝ :=
  ∑ i ∈ H, communityKappa (μ i)

/-- Definitional unfolding of `Papers.arxiv_2311_09317.cutKappaSum`. -/
theorem cutKappaSum_def {m : ℕ} (μ : Fin m → Measure (ℕ × unitInterval))
    (H : Finset (Fin m)) :
    cutKappaSum μ H = ∑ i ∈ H, communityKappa (μ i) := by
  rfl

/-- Sum `S_2(H) = ∑_{i ∈ H} E[R_2(k, X_{n,i}) h(X_{n,i}, Q_{n,i})]` over `H ⊆ Fin m`. -/
noncomputable def cutRemSum {m : ℕ} (n k : ℕ) (μ : Fin m → Measure (ℕ × unitInterval))
    (H : Finset (Fin m)) : ℝ :=
  ∑ i ∈ H, ∫ p, cutRemainderR2 n k p.1 * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1)) ∂(μ i)

/-- Definitional unfolding of `Papers.arxiv_2311_09317.cutRemSum`. -/
theorem cutRemSum_def {m : ℕ} (n k : ℕ) (μ : Fin m → Measure (ℕ × unitInterval))
    (H : Finset (Fin m)) :
    cutRemSum n k μ H =
      ∑ i ∈ H, ∫ p, cutRemainderR2 n k p.1 * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1)) ∂(μ i) := by
  rfl

/-- Non-i.i.d. cut-absence upper bound `(\ref{2023-10-30})` for `H ⊆ Fin m`. -/
theorem measure_pi_real_hasNoCutEdgesOn_le {n m k : ℕ} (H : Finset (Fin m))
    (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ n) (μ : Fin m → Measure (ℕ × unitInterval))
    [∀ i, IsProbabilityMeasure (μ i)] (hsupp : ∀ i, μ i {p | n < p.1} = 0) :
    (Measure.pi (fun i ↦ randomCommunityLaw n (μ i))).real
        {G | hasNoCutEdgesOn (initFinset n k) H G} ≤
      Real.exp (-((k : ℝ) / n) * cutKappaSum μ H +
        (H.card : ℝ) * ((k : ℝ) / ((n : ℝ) - k)) ^ 2 + cutRemSum n k μ H) := by
  rw [measure_pi_real_hasNoCutEdgesOn]
  let f : Fin m → ℝ := fun i ↦
    -((k : ℝ) / n) * communityKappa (μ i) + ((k : ℝ) / ((n : ℝ) - k)) ^ 2 +
      ∫ p, cutRemainderR2 n k p.1 * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1)) ∂(μ i)
  have hprod : ∏ i ∈ H, (randomCommunityLaw n (μ i)).real {G | hasNoCutEdges (initFinset n k) G} ≤
      ∏ i ∈ H, Real.exp (f i) := by
    refine Finset.prod_le_prod₀ (fun i _ ↦ measureReal_nonneg) fun i _ ↦ ?_
    have hdeg := randomCommunityLaw_real_hasNoCutEdges_le_degreeProb hk1 hk2 (μ i) (hsupp i)
      (integrable_sizeDegWeight_of_supp (μ i) (hsupp i))
    have h1 : (randomCommunityLaw n (μ i)).real {G | hasNoCutEdges (initFinset n k) G} ≤
        1 + f i := by
      dsimp only [f]
      linarith
    exact h1.trans (by linarith [Real.add_one_le_exp (f i)])
  refine hprod.trans_eq ?_
  rw [← Real.exp_sum]
  congr 1
  simp only [f, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    cutKappaSum_def, cutRemSum_def]

private noncomputable def avgProbSeq {m : ℕ → ℕ}
    (μ : (n : ℕ) → Fin (m n) → Measure (ℕ × unitInterval))
    [∀ n i, IsProbabilityMeasure (μ n i)] (n : ℕ) : ProbabilityMeasure (ℕ × unitInterval) :=
  if h : m n ≠ 0 then
    @Measure.toProbabilityMeasure _ _ (communityAvgMeasure (μ n))
      (isProbabilityMeasure_communityAvgMeasure h (μ n))
  else
    (Measure.dirac (0, (0 : unitInterval))).toProbabilityMeasure

private lemma avgProbSeq_coe_of_ne {m : ℕ → ℕ}
    (μ : (n : ℕ) → Fin (m n) → Measure (ℕ × unitInterval))
    [∀ n i, IsProbabilityMeasure (μ n i)] {n : ℕ} (hm : m n ≠ 0) :
    (avgProbSeq μ n : Measure (ℕ × unitInterval)) = communityAvgMeasure (μ n) := by
  simp [avgProbSeq, hm]

private lemma avgProbSeq_supp {m : ℕ → ℕ}
    (μ : (n : ℕ) → Fin (m n) → Measure (ℕ × unitInterval))
    [∀ n i, IsProbabilityMeasure (μ n i)] (hsupp : ∀ n i, μ n i {p | n < p.1} = 0)
    (n : ℕ) :
    (avgProbSeq μ n : Measure (ℕ × unitInterval)) {p | n < p.1} = 0 := by
  by_cases hm : m n ≠ 0
  · rw [avgProbSeq_coe_of_ne μ hm]
    exact communityAvgMeasure_supp (μ n) (hsupp n)
  · simp [avgProbSeq, hm, Measure.dirac_apply]

private lemma avgProbSeq_tendsto {P : Measure (ℕ × unitInterval)} [IsProbabilityMeasure P]
    {m : ℕ → ℕ} (μ : (n : ℕ) → Fin (m n) → Measure (ℕ × unitInterval))
    [∀ n i, IsProbabilityMeasure (μ n i)]
    (hweak : ∀ f : (ℕ × unitInterval) →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ p, f p ∂(communityAvgMeasure (μ n))) atTop (𝓝 (∫ p, f p ∂P)))
    (hm_top : Tendsto m atTop atTop) :
    Tendsto (avgProbSeq μ) atTop (𝓝 P.toProbabilityMeasure) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  refine (hweak f).congr' ?_
  filter_upwards [hm_top.eventually_ne_atTop 0] with n hm
  rw [avgProbSeq_coe_of_ne μ hm]

private lemma avgProbSeq_tendsto_logMoment {P : Measure (ℕ × unitInterval)} [IsProbabilityMeasure P]
    {m : ℕ → ℕ} (μ : (n : ℕ) → Fin (m n) → Measure (ℕ × unitInterval))
    [∀ n i, IsProbabilityMeasure (μ n i)]
    (hmom : Tendsto (fun n ↦ ∫ p, sizeDegLogWeight p ∂(communityAvgMeasure (μ n)))
      atTop (𝓝 (∫ p, sizeDegLogWeight p ∂P)))
    (hm_top : Tendsto m atTop atTop) :
    Tendsto (fun n ↦ ∫ p, sizeDegLogWeight p ∂(avgProbSeq μ n : Measure (ℕ × unitInterval)))
      atTop
      (𝓝 (∫ p, sizeDegLogWeight p ∂(P.toProbabilityMeasure : Measure (ℕ × unitInterval)))) := by
  rw [Measure.coe_toProbabilityMeasure]
  refine hmom.congr' ?_
  filter_upwards [hm_top.eventually_ne_atTop 0] with n hm
  rw [avgProbSeq_coe_of_ne μ hm]

private lemma communityKappa_sq_le_integral_sq_deg {n : ℕ} (ν : Measure (ℕ × unitInterval))
    [IsProbabilityMeasure ν] (hsupp : ν {p | n < p.1} = 0) :
    communityKappa ν ^ 2 ≤
      ∫ p, (p.1 : ℝ) ^ 2 * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1)) ∂ν := by
  have hint1 : Integrable sizeDegWeight ν := integrable_sizeDegWeight_of_supp ν hsupp
  have hcont_h : Continuous (fun p : ℕ × unitInterval ↦ 1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1)) := by
    simpa only [← communityDegreeProb_def] using continuous_communityDegreeProb
  have hcont_sq : Continuous (fun p : ℕ × unitInterval ↦ sizeDegWeight p ^ 2) :=
    continuous_sizeDegWeight_here.pow 2
  have hcont_rhs : Continuous (fun p : ℕ × unitInterval ↦
      (p.1 : ℝ) ^ 2 * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1))) :=
    ((continuous_of_discreteTopology.comp continuous_fst).pow 2).mul hcont_h
  have hint_sq : Integrable (fun p : ℕ × unitInterval ↦ sizeDegWeight p ^ 2) ν := by
    refine Integrable.of_bound hcont_sq.aestronglyMeasurable ((n : ℝ) ^ 2) ?_
    filter_upwards [ae_fst_le_of_supp hsupp] with p hp
    have h0 : 0 ≤ sizeDegWeight p := sizeDegWeight_nonneg p
    have h1 : sizeDegWeight p ≤ (n : ℝ) := by
      rw [sizeDegWeight_def]
      have hd : 1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1) ≤ 1 := by
        simpa only [← communityDegreeProb_def] using communityDegreeProb_le_one p.1 p.2.2.2
      have hd0 : 0 ≤ 1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1) := by
        simpa only [← communityDegreeProb_def] using
          communityDegreeProb_nonneg p.1 p.2.2.1 p.2.2.2
      exact (mul_le_mul (by exact_mod_cast hp) hd hd0 (Nat.cast_nonneg n)).trans_eq (mul_one _)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ h0 h1 2
  have hint_rhs : Integrable (fun p : ℕ × unitInterval ↦
      (p.1 : ℝ) ^ 2 * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1))) ν := by
    refine Integrable.of_bound hcont_rhs.aestronglyMeasurable ((n : ℝ) ^ 2) ?_
    filter_upwards [ae_fst_le_of_supp hsupp] with p hp
    have hd : 1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1) ≤ 1 := by
      simpa only [← communityDegreeProb_def] using communityDegreeProb_le_one p.1 p.2.2.2
    have hd0 : 0 ≤ 1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1) := by
      simpa only [← communityDegreeProb_def] using
        communityDegreeProb_nonneg p.1 p.2.2.1 p.2.2.2
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hd0)]
    have hsq : (p.1 : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hp) 2
    exact (mul_le_mul hsq hd hd0 (sq_nonneg _)).trans_eq (mul_one _)
  let k : ℝ := communityKappa ν
  have hk_eq : k = ∫ p, sizeDegWeight p ∂ν := communityKappa_eq_integral_sizeDegWeight ν
  have hvar : 0 ≤ ∫ p, (sizeDegWeight p - k) ^ 2 ∂ν :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun p : ℕ × unitInterval ↦ (sizeDegWeight p - k) ^ 2) =
      fun p ↦ sizeDegWeight p ^ 2 - 2 * k * sizeDegWeight p + k ^ 2 := by
    funext p
    ring
  rw [hexp,
    integral_add (f := fun p ↦ sizeDegWeight p ^ 2 - 2 * k * sizeDegWeight p) (g := fun _ ↦ k ^ 2)
      (hint_sq.sub (hint1.const_mul (2 * k))) (integrable_const (k ^ 2)),
    integral_sub (f := fun p ↦ sizeDegWeight p ^ 2) (g := fun p ↦ 2 * k * sizeDegWeight p)
      hint_sq (hint1.const_mul (2 * k)),
    integral_const_mul, integral_const, probReal_univ, one_smul, ← hk_eq] at hvar
  have hle_sq : k ^ 2 ≤ ∫ p, sizeDegWeight p ^ 2 ∂ν := by linarith
  refine hle_sq.trans (integral_mono hint_sq hint_rhs fun p ↦ ?_)
  have hd0 : 0 ≤ 1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1) := by
    simpa only [← communityDegreeProb_def] using
      communityDegreeProb_nonneg p.1 p.2.2.1 p.2.2.2
  have hd1 : 1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1) ≤ 1 := by
    simpa only [← communityDegreeProb_def] using communityDegreeProb_le_one p.1 p.2.2.2
  rw [sizeDegWeight_def, mul_pow]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)

/-- Maximum-degree-parameter bound `(\ref{max})`: `max_{i ∈ [m]} κ_{n,i} = o(n)`. -/
theorem max_communityKappa_div_n_tendsto_zero
    {P : Measure (ℕ × unitInterval)} [IsProbabilityMeasure P]
    (hintP : Integrable sizeDegLogWeight P) {m : ℕ → ℕ}
    (μ : (n : ℕ) → Fin (m n) → Measure (ℕ × unitInterval))
    [∀ n i, IsProbabilityMeasure (μ n i)] (hsupp : ∀ n i, μ n i {p | n < p.1} = 0)
    (hweak : ∀ f : (ℕ × unitInterval) →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ p, f p ∂(communityAvgMeasure (μ n))) atTop (𝓝 (∫ p, f p ∂P)))
    (hmom : Tendsto (fun n ↦ ∫ p, sizeDegLogWeight p ∂(communityAvgMeasure (μ n)))
      atTop (𝓝 (∫ p, sizeDegLogWeight p ∂P)))
    (hm_top : Tendsto m atTop atTop) {C : ℝ}
    (hm_bd : ∀ᶠ n in atTop, (m n : ℝ) ≤ C * (n : ℝ) * Real.log n) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ i : Fin (m n), communityKappa (μ n i) ≤ ε * (n : ℝ) := by
  intro ε hε
  let Pn := avgProbSeq μ
  have hsq_lim := tendsto_log_div_mul_integral_sq_weight (P_n := Pn) (P := P.toProbabilityMeasure)
    (avgProbSeq_tendsto μ hweak hm_top) hintP
    (fun n ↦ integrable_sizeDegLogWeight_of_supp _ (avgProbSeq_supp μ hsupp n))
    (avgProbSeq_tendsto_logMoment μ hmom hm_top) (avgProbSeq_supp μ hsupp)
  let C' : ℝ := max C 1
  have hC'pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hlim_bd : ∀ᶠ (n : ℕ) in atTop,
      (Real.log (n : ℝ) / (n : ℝ)) *
        ∫ p, (p.1 : ℝ) ^ 2 * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1))
          ∂(Pn n : Measure (ℕ × unitInterval)) ≤ ε ^ 2 / C' :=
    ((tendsto_order.1 hsq_lim).2 (ε ^ 2 / C') (by positivity)).mono fun _ h ↦ h.le
  filter_upwards [hm_top.eventually_ne_atTop 0, hm_bd, eventually_ge_atTop 2, hlim_bd]
    with n hmn hmbd hn2 hsqbd i
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hmpos : (0 : ℝ) < (m n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hmn
  have hint_sq : ∀ j : Fin (m n), Integrable (fun p : ℕ × unitInterval ↦
      (p.1 : ℝ) ^ 2 * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1))) (μ n j) := by
    intro j
    have hcont_h : Continuous (fun p : ℕ × unitInterval ↦ 1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1)) := by
      simpa only [← communityDegreeProb_def] using continuous_communityDegreeProb
    have hcont : Continuous (fun p : ℕ × unitInterval ↦
        (p.1 : ℝ) ^ 2 * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1))) :=
      ((continuous_of_discreteTopology.comp continuous_fst).pow 2).mul hcont_h
    refine Integrable.of_bound hcont.aestronglyMeasurable ((n : ℝ) ^ 2) ?_
    filter_upwards [ae_fst_le_of_supp (hsupp n j)] with p hp
    have hd : 1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1) ≤ 1 := by
      simpa only [← communityDegreeProb_def] using communityDegreeProb_le_one p.1 p.2.2.2
    have hd0 : 0 ≤ 1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1) := by
      simpa only [← communityDegreeProb_def] using
        communityDegreeProb_nonneg p.1 p.2.2.1 p.2.2.2
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hd0)]
    exact (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hp) 2)
      hd hd0 (sq_nonneg _)).trans_eq (mul_one _)
  have hκ_sq : communityKappa (μ n i) ^ 2 ≤
      (m n : ℝ) * ∫ p, (p.1 : ℝ) ^ 2 * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1))
        ∂(Pn n : Measure (ℕ × unitInterval)) := by
    calc communityKappa (μ n i) ^ 2
        ≤ ∫ p, (p.1 : ℝ) ^ 2 * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1)) ∂(μ n i) :=
          communityKappa_sq_le_integral_sq_deg (μ n i) (hsupp n i)
      _ ≤ ∑ j : Fin (m n),
          ∫ p, (p.1 : ℝ) ^ 2 * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1)) ∂(μ n j) :=
          Finset.single_le_sum
            (f := fun j : Fin (m n) ↦
              ∫ p, (p.1 : ℝ) ^ 2 * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1)) ∂(μ n j))
            (fun _ _ ↦ integral_nonneg fun p : ℕ × unitInterval ↦ by
              have hd0 : 0 ≤ 1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1) := by
                simpa only [← communityDegreeProb_def] using
                  communityDegreeProb_nonneg p.1 p.2.2.1 p.2.2.2
              exact mul_nonneg (sq_nonneg _) hd0)
            (Finset.mem_univ i)
      _ = (m n : ℝ) * ∫ p, (p.1 : ℝ) ^ 2 * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1))
            ∂(Pn n : Measure (ℕ × unitInterval)) := by
          rw [avgProbSeq_coe_of_ne μ hmn, integral_communityAvgMeasure (μ n) hint_sq,
            ← mul_assoc, mul_inv_cancel₀ hmpos.ne', one_mul]
  have hm_le : (m n : ℝ) ≤ C' * ((n : ℝ) * Real.log (n : ℝ)) := by
    calc (m n : ℝ) ≤ C * (n : ℝ) * Real.log (n : ℝ) := hmbd
      _ ≤ C' * ((n : ℝ) * Real.log (n : ℝ)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_left C 1) (mul_nonneg hnpos.le hlogpos.le)
  have hsq_le : communityKappa (μ n i) ^ 2 ≤ (ε * (n : ℝ)) ^ 2 := by
    have hmul : (m n : ℝ) * ∫ p, (p.1 : ℝ) ^ 2 * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1))
          ∂(Pn n : Measure (ℕ × unitInterval)) ≤
        C' * (n : ℝ) ^ 2 * ((Real.log (n : ℝ) / (n : ℝ)) *
          ∫ p, (p.1 : ℝ) ^ 2 * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1))
            ∂(Pn n : Measure (ℕ × unitInterval))) := by
      have hint_nn : 0 ≤ ∫ p, (p.1 : ℝ) ^ 2 * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1))
          ∂(Pn n : Measure (ℕ × unitInterval)) := by
        refine integral_nonneg fun p ↦ ?_
        have hd0 : 0 ≤ 1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1) := by
          simpa only [← communityDegreeProb_def] using
            communityDegreeProb_nonneg p.1 p.2.2.1 p.2.2.2
        exact mul_nonneg (sq_nonneg _) hd0
      calc (m n : ℝ) * ∫ p, (p.1 : ℝ) ^ 2 * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1))
            ∂(Pn n : Measure (ℕ × unitInterval))
          ≤ C' * ((n : ℝ) * Real.log (n : ℝ)) *
              ∫ p, (p.1 : ℝ) ^ 2 * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1))
                ∂(Pn n : Measure (ℕ × unitInterval)) :=
            mul_le_mul_of_nonneg_right hm_le hint_nn
        _ = C' * (n : ℝ) ^ 2 * ((Real.log (n : ℝ) / (n : ℝ)) *
              ∫ p, (p.1 : ℝ) ^ 2 * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1))
                ∂(Pn n : Measure (ℕ × unitInterval))) := by
            field_simp [hnpos.ne']
    calc communityKappa (μ n i) ^ 2
        ≤ C' * (n : ℝ) ^ 2 * ((Real.log (n : ℝ) / (n : ℝ)) *
            ∫ p, (p.1 : ℝ) ^ 2 * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1))
              ∂(Pn n : Measure (ℕ × unitInterval))) := hκ_sq.trans hmul
      _ ≤ C' * (n : ℝ) ^ 2 * (ε ^ 2 / C') :=
          mul_le_mul_of_nonneg_left hsqbd (by positivity)
      _ = (ε * (n : ℝ)) ^ 2 := by
          field_simp [hC'pos.ne']
  nlinarith [show 0 ≤ communityKappa (μ n i) by
    rw [communityKappa_def]
    exact integral_nonneg fun p ↦ mul_nonneg (Nat.cast_nonneg _)
      (communityDegreeProb_nonneg p.1 p.2.2.1 p.2.2.2),
    mul_nonneg hε.le hnpos.le]

private lemma tendsto_m_div_n_log_of_communityLambdaStar
    {c : ℝ} {P : Measure (ℕ × unitInterval)} [IsProbabilityMeasure P]
    (hintP : Integrable sizeDegLogWeight P) (hα : 0 < communityAlpha P) {m : ℕ → ℕ}
    (μ : (n : ℕ) → Fin (m n) → Measure (ℕ × unitInterval))
    [∀ n i, IsProbabilityMeasure (μ n i)] (hsupp : ∀ n i, μ n i {p | n < p.1} = 0)
    (hweak : ∀ f : (ℕ × unitInterval) →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ p, f p ∂(communityAvgMeasure (μ n))) atTop (𝓝 (∫ p, f p ∂P)))
    (hmom : Tendsto (fun n ↦ ∫ p, sizeDegLogWeight p ∂(communityAvgMeasure (μ n)))
      atTop (𝓝 (∫ p, sizeDegLogWeight p ∂P)))
    (hm_top : Tendsto m atTop atTop)
    (hlam : Tendsto (fun n ↦ communityLambdaStar n (m n) (μ n)) atTop (𝓝 c)) :
    Tendsto (fun n ↦ (m n : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) atTop
      (𝓝 (1 / communityKappa P)) := by
  let Pn := avgProbSeq μ
  have hκpos : 0 < communityKappa P :=
    communityKappa_pos_of_communityAlpha_pos (integrable_kappa_integrand hintP) hα
  have hκlim' := tendsto_kappa_of_tendsto_probabilityMeasure_and_logMoment
    (avgProbSeq_tendsto μ hweak hm_top) hintP
    (fun n ↦ integrable_sizeDegLogWeight_of_supp _ (avgProbSeq_supp μ hsupp n))
    (avgProbSeq_tendsto_logMoment μ hmom hm_top)
  have hκlim : Tendsto (fun n ↦ communityKappa (communityAvgMeasure (μ n)))
      atTop (𝓝 (communityKappa P)) := by
    rw [communityKappa_eq_integral_sizeDegWeight]
    refine Tendsto.congr' ?_ (by simpa only [Measure.coe_toProbabilityMeasure] using hκlim')
    filter_upwards [hm_top.eventually_ne_atTop 0] with n hm
    rw [avgProbSeq_coe_of_ne μ hm, communityKappa_eq_integral_sizeDegWeight]
  have hloglim : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hnum : Tendsto (fun n : ℕ ↦ 1 - communityLambdaStar n (m n) (μ n) / Real.log (n : ℝ))
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hlam.div_atTop hloglim)
  refine (hnum.div hκlim hκpos.ne').congr' ?_
  filter_upwards [eventually_ge_atTop 2,
    ((tendsto_order.1 hκlim).1 (communityKappa P / 2) (half_lt_self hκpos))] with n hn2 hκlo
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hκne : communityKappa (communityAvgMeasure (μ n)) ≠ 0 := by linarith
  rw [Pi.div_apply, communityLambdaStar_def]
  field_simp [hnpos.ne', hlogpos.ne', hκne]
  ring

/-- Uniform non-i.i.d. cut-absence bound `(\ref{2023-10-30+2})` for `1 ≤ k ≤ n ^ β`. -/
theorem measure_pi_real_hasNoCutEdgesOn_uniform_bound
    {c β : ℝ} {P : Measure (ℕ × unitInterval)} [IsProbabilityMeasure P]
    (hintP : Integrable sizeDegLogWeight P) (hα : 0 < communityAlpha P) {m : ℕ → ℕ}
    (μ : (n : ℕ) → Fin (m n) → Measure (ℕ × unitInterval))
    [∀ n i, IsProbabilityMeasure (μ n i)] (hsupp : ∀ n i, μ n i {p | n < p.1} = 0)
    (hweak : ∀ f : (ℕ × unitInterval) →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ p, f p ∂(communityAvgMeasure (μ n))) atTop (𝓝 (∫ p, f p ∂P)))
    (hmom : Tendsto (fun n ↦ ∫ p, sizeDegLogWeight p ∂(communityAvgMeasure (μ n)))
      atTop (𝓝 (∫ p, sizeDegLogWeight p ∂P)))
    (hm_top : Tendsto m atTop atTop)
    (hlam : Tendsto (fun n ↦ communityLambdaStar n (m n) (μ n)) atTop (𝓝 c))
    (hβ0 : 0 < β) (hβ1 : β < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in atTop, ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (n : ℝ) ^ β →
      ∀ H : Finset (Fin (m n)),
        (Measure.pi (fun i ↦ randomCommunityLaw n (μ n i))).real
            {G | hasNoCutEdgesOn (initFinset n k) H G} ≤
          Real.exp (-((k : ℝ) / n) * cutKappaSum (μ n) H +
            (k : ℝ) * (2 / communityKappa P + ε)) := by
  let Pn := avgProbSeq μ
  have hκpos : 0 < communityKappa P :=
    communityKappa_pos_of_communityAlpha_pos (integrable_kappa_integrand hintP) hα
  have hm_lim := tendsto_m_div_n_log_of_communityLambdaStar hintP hα μ hsupp hweak hmom hm_top hlam
  obtain ⟨N₁, hN₁⟩ := exists_integral_cutRemainderR2_mul_weight_le
    (P_n := Pn) (P := P.toProbabilityMeasure) (avgProbSeq_tendsto μ hweak hm_top) hintP
    (fun n ↦ integrable_sizeDegLogWeight_of_supp _ (avgProbSeq_supp μ hsupp n))
    (avgProbSeq_tendsto_logMoment μ hmom hm_top) hβ0 hβ1 (ε := 2) (by norm_num)
  have hm_ev1 : ∀ᶠ (n : ℕ) in atTop, (m n : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) ≤
      1 / communityKappa P + ε / 4 :=
    ((tendsto_order.1 hm_lim).2 (1 / communityKappa P + ε / 4) (by linarith)).mono fun _ h ↦ h.le
  have hm_ev2 : ∀ᶠ (n : ℕ) in atTop, (m n : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) ≤
      2 / communityKappa P :=
    ((tendsto_order.1 hm_lim).2 (2 / communityKappa P)
      (by
        have : (1 : ℝ) / communityKappa P < 2 / communityKappa P :=
          div_lt_div_of_pos_right (by norm_num) hκpos
        exact this)).mono fun _ h ↦ h.le
  have hlog_bd1 : ∀ᶠ (n : ℕ) in atTop, Real.log (n : ℝ) / (n : ℝ) ^ (1 - β) ≤ 1 / 2 :=
    eventually_log_div_rpow_le hβ1 (δ := 1 / 2) (by norm_num)
  have hlog_bd2 : ∀ᶠ (n : ℕ) in atTop,
      Real.log (n : ℝ) / (n : ℝ) ^ (1 - β) ≤ ε * communityKappa P / 16 :=
    eventually_log_div_rpow_le hβ1 (δ := ε * communityKappa P / 16) (by positivity)
  filter_upwards [eventually_ge_atTop N₁, eventually_ge_atTop 3, hm_top.eventually_ne_atTop 0,
    hm_ev1, hm_ev2, hlog_bd1, hlog_bd2] with n hn1 hn3 hmn hm1 hm2 hlb1 hlb2
  intro k hk1 hkβ H
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hmpos : (0 : ℝ) < (m n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hmn
  have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := one_le_log_of_three_le hn3
  have hlogpos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hlog1
  have hrpow : (n : ℝ) ^ β * (n : ℝ) ^ (1 - β) = (n : ℝ) := by
    rw [← Real.rpow_add hnpos, add_sub_cancel, Real.rpow_one]
  have hk2R : 2 * (k : ℝ) ≤ (n : ℝ) := by
    have hlog_le : Real.log (n : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 - β) :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hnpos (1 - β))).mp hlb1
    calc 2 * (k : ℝ)
        ≤ 2 * (k : ℝ) * Real.log (n : ℝ) := by nlinarith
      _ ≤ 2 * (n : ℝ) ^ β * Real.log (n : ℝ) := by gcongr
      _ ≤ 2 * (n : ℝ) ^ β * ((1 / 2 : ℝ) * (n : ℝ) ^ (1 - β)) := by gcongr
      _ = (n : ℝ) ^ β * (n : ℝ) ^ (1 - β) := by ring
      _ = (n : ℝ) := hrpow
  have hk2 : 2 * k ≤ n := by exact_mod_cast hk2R
  have hbase := measure_pi_real_hasNoCutEdgesOn_le H hk1 hk2 (μ n) (hsupp n)
  have hR1 : (H.card : ℝ) * ((k : ℝ) / ((n : ℝ) - k)) ^ 2 ≤ (k : ℝ) * (ε / 2) := by
    have hH_le : (H.card : ℝ) ≤ (m n : ℝ) := by
      exact_mod_cast (Finset.card_le_univ H).trans_eq (Fintype.card_fin (m n))
    have hm_le : (m n : ℝ) ≤ (2 / communityKappa P) * ((n : ℝ) * Real.log (n : ℝ)) :=
      (div_le_iff₀ (mul_pos hnpos hlogpos)).mp hm2
    have hnk : (n : ℝ) / 2 ≤ (n : ℝ) - k := by linarith
    have hsq_le : ((k : ℝ) / ((n : ℝ) - k)) ^ 2 ≤ 4 * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
      have hdiv : (k : ℝ) / ((n : ℝ) - k) ≤ (k : ℝ) / ((n : ℝ) / 2) :=
        div_le_div_of_nonneg_left hkpos.le (by positivity) hnk
      calc ((k : ℝ) / ((n : ℝ) - k)) ^ 2
          ≤ ((k : ℝ) / ((n : ℝ) / 2)) ^ 2 :=
            pow_le_pow_left₀ (div_nonneg hkpos.le (by linarith)) hdiv 2
        _ = 4 * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 := by ring
    have hlog_le2 : Real.log (n : ℝ) ≤ (ε * communityKappa P / 16) * (n : ℝ) ^ (1 - β) :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hnpos (1 - β))).mp hlb2
    have hklog : (k : ℝ) * Real.log (n : ℝ) ≤ (ε * communityKappa P / 16) * (n : ℝ) := by
      calc (k : ℝ) * Real.log (n : ℝ)
          ≤ (n : ℝ) ^ β * ((ε * communityKappa P / 16) * (n : ℝ) ^ (1 - β)) :=
            mul_le_mul hkβ hlog_le2 hlogpos.le (Real.rpow_nonneg hnpos.le β)
        _ = (ε * communityKappa P / 16) * ((n : ℝ) ^ β * (n : ℝ) ^ (1 - β)) := by ring
        _ = (ε * communityKappa P / 16) * (n : ℝ) := by rw [hrpow]
    calc (H.card : ℝ) * ((k : ℝ) / ((n : ℝ) - k)) ^ 2
        ≤ (m n : ℝ) * (4 * (k : ℝ) ^ 2 / (n : ℝ) ^ 2) :=
          mul_le_mul hH_le hsq_le (sq_nonneg _) (by positivity)
      _ ≤ ((2 / communityKappa P) * ((n : ℝ) * Real.log (n : ℝ))) *
            (4 * (k : ℝ) ^ 2 / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hm_le (by positivity)
      _ = (k : ℝ) * ((8 / communityKappa P) * ((k : ℝ) * Real.log (n : ℝ)) / (n : ℝ)) := by
          field_simp [hnpos.ne', hκpos.ne']
          ring
      _ ≤ (k : ℝ) *
            ((8 / communityKappa P) * ((ε * communityKappa P / 16) * (n : ℝ)) / (n : ℝ)) := by
          gcongr
      _ = (k : ℝ) * (ε / 2) := by
          field_simp [hnpos.ne', hκpos.ne']
          ring
  have hR2 : cutRemSum n k (μ n) H ≤ (k : ℝ) * (2 / communityKappa P + ε / 2) := by
    have hint_rem : ∀ i : Fin (m n), Integrable (fun p : ℕ × unitInterval ↦
        cutRemainderR2 n k p.1 * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1))) (μ n i) := by
      intro i
      have hcont : Continuous (fun p : ℕ × unitInterval ↦
          cutRemainderR2 n k p.1 * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1))) := by
        have hcont' : Continuous (fun p : ℕ × unitInterval ↦
            cutRemainderR2 n k p.1 * communityDegreeProb p.1 (p.2 : ℝ)) :=
          (continuous_of_discreteTopology (f := cutRemainderR2 n k).comp continuous_fst).mul
            continuous_communityDegreeProb
        simpa only [communityDegreeProb_def] using hcont'
      refine ((integrable_sizeDegWeight_of_supp (μ n i) (hsupp n i)).const_mul
        ((k : ℝ) / n)).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
      have hd0 : 0 ≤ 1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1) := by
        simpa only [← communityDegreeProb_def] using
          communityDegreeProb_nonneg p.1 p.2.2.1 p.2.2.2
      rw [Real.norm_of_nonneg (mul_nonneg (cutRemainderR2_nonneg n k p.1) hd0), sizeDegWeight_def]
      have hbd := mul_le_mul_of_nonneg_right (cutRemainderR2_le_linear n k p.1) hd0
      linarith [show ((k : ℝ) / n) * ((p.1 : ℝ) * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1))) =
        ((k : ℝ) / n * (p.1 : ℝ)) * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1)) by ring]
    have hS2_le : cutRemSum n k (μ n) H ≤ cutRemSum n k (μ n) Finset.univ := by
      rw [cutRemSum_def, cutRemSum_def]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ H) fun i _ _ ↦ ?_
      refine integral_nonneg fun p ↦ ?_
      have hd0 : 0 ≤ 1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1) := by
        simpa only [← communityDegreeProb_def] using
          communityDegreeProb_nonneg p.1 p.2.2.1 p.2.2.2
      exact mul_nonneg (cutRemainderR2_nonneg n k p.1) hd0
    have hS2_univ : cutRemSum n k (μ n) Finset.univ =
        (m n : ℝ) * ∫ p, cutRemainderR2 n k p.1 * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1))
          ∂(Pn n : Measure (ℕ × unitInterval)) := by
      rw [cutRemSum_def, avgProbSeq_coe_of_ne μ hmn,
        integral_communityAvgMeasure (μ n) hint_rem, ← mul_assoc, mul_inv_cancel₀ hmpos.ne',
        one_mul]
    have hR2_int := hN₁ n hn1 k hk1 hkβ
    calc cutRemSum n k (μ n) H
        ≤ (m n : ℝ) * (2 * ((k : ℝ) / ((n : ℝ) * Real.log (n : ℝ)))) :=
          hS2_le.trans (hS2_univ ▸ mul_le_mul_of_nonneg_left hR2_int hmpos.le)
      _ = (k : ℝ) * (2 * ((m n : ℝ) / ((n : ℝ) * Real.log (n : ℝ)))) := by ring
      _ ≤ (k : ℝ) * (2 * (1 / communityKappa P + ε / 4)) := by gcongr
      _ = (k : ℝ) * (2 / communityKappa P + ε / 2) := by ring
  refine hbase.trans (Real.exp_le_exp.mpr ?_)
  linarith

private def prefixLeFinset (f : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
  Finset.filter (fun r : ℕ ↦ f r ≤ n) (Finset.range (n + 1))

private lemma mem_prefixLeFinset {f : ℕ → ℕ} {n r : ℕ} :
    r ∈ prefixLeFinset f n ↔ r < n + 1 ∧ f r ≤ n := by
  simp [prefixLeFinset]

/-- Existence of a diverging sequence `τ : ℕ → ℕ` satisfying the complement-cut bound `(\ref{max})`
and the uniform cut-absence bound `(\ref{2023-10-30+3})`. -/
theorem exists_tau_hasNoCutEdgesOn_bound
    {c β : ℝ} {P : Measure (ℕ × unitInterval)} [IsProbabilityMeasure P]
    (hintP : Integrable sizeDegLogWeight P) (hα : 0 < communityAlpha P) {m : ℕ → ℕ}
    (μ : (n : ℕ) → Fin (m n) → Measure (ℕ × unitInterval))
    [∀ n i, IsProbabilityMeasure (μ n i)] (hsupp : ∀ n i, μ n i {p | n < p.1} = 0)
    (hweak : ∀ f : (ℕ × unitInterval) →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ p, f p ∂(communityAvgMeasure (μ n))) atTop (𝓝 (∫ p, f p ∂P)))
    (hmom : Tendsto (fun n ↦ ∫ p, sizeDegLogWeight p ∂(communityAvgMeasure (μ n)))
      atTop (𝓝 (∫ p, sizeDegLogWeight p ∂P)))
    (hm_top : Tendsto m atTop atTop)
    (hlam : Tendsto (fun n ↦ communityLambdaStar n (m n) (μ n)) atTop (𝓝 c))
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ τ : ℕ → ℕ, Tendsto τ atTop atTop ∧
      (∀ᶠ (n : ℕ) in atTop, ∀ H : Finset (Fin (m n)), m n - τ n ≤ H.card →
        (m n : ℝ) * communityKappa (communityAvgMeasure (μ n)) - (n : ℝ) / (τ n : ℝ) ≤
          cutKappaSum (μ n) H) ∧
      (∀ᶠ (n : ℕ) in atTop, ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (n : ℝ) ^ β →
        ∀ H : Finset (Fin (m n)), m n - τ n ≤ H.card →
          (Measure.pi (fun i ↦ randomCommunityLaw n (μ n i))).real
              {G | hasNoCutEdgesOn (initFinset n k) H G} ≤
            Real.exp (-(k : ℝ) * Real.log n + (k : ℝ) * (c + 3 / communityKappa P))) := by
  classical
  have hκpos : 0 < communityKappa P :=
    communityKappa_pos_of_communityAlpha_pos (integrable_kappa_integrand hintP) hα
  have hm_lim := tendsto_m_div_n_log_of_communityLambdaStar hintP hα μ hsupp hweak hmom hm_top hlam
  have hm_bd : ∀ᶠ (n : ℕ) in atTop,
      (m n : ℝ) ≤ (2 / communityKappa P) * (n : ℝ) * Real.log (n : ℝ) := by
    have hlt : (1 : ℝ) / communityKappa P < 2 / communityKappa P :=
      div_lt_div_of_pos_right (by norm_num) hκpos
    have hev := (tendsto_order.1 hm_lim).2 (2 / communityKappa P) hlt
    filter_upwards [hev, eventually_ge_atTop 2] with n hn hn2
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    have hle := (div_le_iff₀ (mul_pos hnpos hlogpos)).mp hn.le
    linarith
  have hmax := max_communityKappa_div_n_tendsto_zero hintP μ hsupp hweak hmom hm_top hm_bd
  have hN_ex : ∀ r : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ i : Fin (m n),
      communityKappa (μ n i) ≤ (1 / ((r + 1 : ℝ) ^ 2)) * (n : ℝ) := fun r ↦
    Filter.eventually_atTop.mp (hmax (1 / ((r + 1 : ℝ) ^ 2)) (by positivity))
  choose N_seq hN_seq using hN_ex
  let M_seq : ℕ → ℕ := Nat.rec (N_seq 0) (fun r prev ↦ max (prev + 1) (N_seq (r + 1)))
  have hM_strict : StrictMono M_seq :=
    strictMono_nat_of_lt_succ fun r ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hN_le_M : ∀ r, N_seq r ≤ M_seq r := by
    intro r
    cases r with
    | zero => exact le_rfl
    | succ r => exact le_max_right _ _
  let S_seq : ℕ → Finset ℕ := prefixLeFinset M_seq
  let τ : ℕ → ℕ := fun n ↦ (S_seq n).card
  have hτ_top : Tendsto τ atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro R
    refine ⟨max (M_seq R) R, fun n hn ↦ ?_⟩
    have hsub : Finset.range R ⊆ S_seq n := by
      intro r hr
      rw [Finset.mem_range] at hr
      dsimp only [S_seq]
      rw [mem_prefixLeFinset]
      exact ⟨by omega, (hM_strict.monotone hr.le).trans ((le_max_left _ _).trans hn)⟩
    change R ≤ (S_seq n).card
    simpa [Finset.card_range] using Finset.card_le_card hsub
  have hτ_bd : ∀ᶠ (n : ℕ) in atTop,
      1 ≤ τ n ∧ ∀ i : Fin (m n), (τ n : ℝ) ^ 2 * communityKappa (μ n i) ≤ (n : ℝ) := by
    filter_upwards [hτ_top.eventually_ge_atTop 1] with n hτ1
    refine ⟨hτ1, fun i ↦ ?_⟩
    let S : Finset ℕ := S_seq n
    have hdown : ∀ r s, r ≤ s → s ∈ S → r ∈ S := by
      intro r s hrs hs
      dsimp only [S, S_seq] at hs ⊢
      rw [mem_prefixLeFinset] at hs ⊢
      exact ⟨by omega, (hM_strict.monotone hrs).trans hs.2⟩
    have hmem : τ n - 1 ∈ S := by
      by_contra hnot
      have hsub : S ⊆ Finset.range (τ n - 1) := by
        intro s hs
        rw [Finset.mem_range]
        by_contra hge
        exact hnot (hdown (τ n - 1) s (Nat.le_of_not_lt hge) hs)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_range] at hcard
      change τ n ≤ τ n - 1 at hcard
      omega
    have hMn : M_seq (τ n - 1) ≤ n := by
      dsimp only [S, S_seq] at hmem
      exact (mem_prefixLeFinset.mp hmem).2
    have hbd := hN_seq (τ n - 1) n ((hN_le_M (τ n - 1)).trans hMn) i
    have hτeq : ((τ n - 1 : ℕ) : ℝ) + 1 = (τ n : ℝ) := by
      exact_mod_cast (Nat.sub_add_cancel hτ1)
    rw [hτeq] at hbd
    have h1 : communityKappa (μ n i) ≤ (n : ℝ) / (τ n : ℝ) ^ 2 :=
      hbd.trans_eq (by ring)
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < (τ n : ℝ) ^ 2)).mp h1
    linarith
  have hS1_ev : ∀ᶠ (n : ℕ) in atTop, ∀ H : Finset (Fin (m n)), m n - τ n ≤ H.card →
      (m n : ℝ) * communityKappa (communityAvgMeasure (μ n)) - (n : ℝ) / (τ n : ℝ) ≤
        cutKappaSum (μ n) H := by
    filter_upwards [hτ_bd, hm_top.eventually_ne_atTop 0] with n ⟨hτ1, hτsq⟩ hmn H hH
    have hτpos : (0 : ℝ) < (τ n : ℝ) := by exact_mod_cast hτ1
    have hmpos : (0 : ℝ) < (m n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hmn
    let Hc : Finset (Fin (m n)) := Finset.univ \ H
    have hHc_card : Hc.card ≤ τ n := by
      have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ H)
      rw [Finset.card_univ, Fintype.card_fin] at hsum
      change Hc.card + H.card = m n at hsum
      omega
    have hS1_split : cutKappaSum (μ n) Finset.univ =
        cutKappaSum (μ n) H + cutKappaSum (μ n) Hc := by
      simp_rw [cutKappaSum_def]
      dsimp only [Hc]
      exact (Finset.sum_sdiff (Finset.subset_univ H)).symm.trans (add_comm _ _)
    have hS1_univ : cutKappaSum (μ n) Finset.univ =
        (m n : ℝ) * communityKappa (communityAvgMeasure (μ n)) := by
      rw [cutKappaSum_def, communityKappa_communityAvgMeasure_eq (μ n)
        (fun i ↦ integrable_sizeDegWeight_of_supp (μ n i) (hsupp n i)),
        ← mul_assoc, mul_inv_cancel₀ hmpos.ne', one_mul]
    have hHc_bd : cutKappaSum (μ n) Hc ≤ (n : ℝ) / (τ n : ℝ) := by
      rw [cutKappaSum_def]
      calc ∑ i ∈ Hc, communityKappa (μ n i)
          ≤ ∑ _i ∈ Hc, (n : ℝ) / (τ n : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact (le_div_iff₀ (sq_pos_of_pos hτpos)).mpr (by linarith [hτsq i])
        _ = (Hc.card : ℝ) * ((n : ℝ) / (τ n : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (τ n : ℝ) * ((n : ℝ) / (τ n : ℝ) ^ 2) := by gcongr
        _ = (n : ℝ) / (τ n : ℝ) := by field_simp [hτpos.ne']
    linarith
  have hunif := measure_pi_real_hasNoCutEdgesOn_uniform_bound hintP hα μ hsupp hweak hmom
    hm_top hlam hβ0 hβ1 (ε := 1 / (2 * communityKappa P)) (by positivity)
  have hlam_ev : ∀ᶠ n in atTop,
      communityLambdaStar n (m n) (μ n) + 1 / (τ n : ℝ) ≤
        c + 1 / (2 * communityKappa P) := by
    have hsum : Tendsto (fun n ↦ communityLambdaStar n (m n) (μ n) + 1 / (τ n : ℝ))
        atTop (𝓝 (c + 0)) :=
      hlam.add (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hτ_top))
    rw [add_zero] at hsum
    exact ((tendsto_order.1 hsum).2 (c + 1 / (2 * communityKappa P))
      (by linarith [show (0 : ℝ) < 1 / (2 * communityKappa P) by positivity])).mono fun _ h ↦ h.le
  refine ⟨τ, hτ_top, hS1_ev, ?_⟩
  filter_upwards [hunif, hS1_ev, hlam_ev, eventually_ge_atTop 1] with n hU hS1 hlambd hn1
  intro k hk1 hkβ H hH
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have h1 := hU k hk1 hkβ H
  have hS1' := hS1 H hH
  have hcut : -((k : ℝ) / n) * cutKappaSum (μ n) H ≤
      -(k : ℝ) * Real.log n + (k : ℝ) * (c + 1 / (2 * communityKappa P)) := by
    have hmul := mul_le_mul_of_nonneg_left hS1' (by positivity : (0 : ℝ) ≤ (k : ℝ) / n)
    have hrew : ((k : ℝ) / n) *
        ((m n : ℝ) * communityKappa (communityAvgMeasure (μ n)) - (n : ℝ) / (τ n : ℝ)) =
        (k : ℝ) * (Real.log n - (communityLambdaStar n (m n) (μ n) + 1 / (τ n : ℝ))) := by
      rw [communityLambdaStar_def]
      field_simp [hnpos.ne']
      ring
    rw [hrew] at hmul
    have h2 : (k : ℝ) * (Real.log n - (c + 1 / (2 * communityKappa P))) ≤
        (k : ℝ) * (Real.log n - (communityLambdaStar n (m n) (μ n) + 1 / (τ n : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) hk_nn
    linarith
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  linarith [show (k : ℝ) * (c + 1 / (2 * communityKappa P)) +
      (k : ℝ) * (2 / communityKappa P + 1 / (2 * communityKappa P)) =
      (k : ℝ) * (c + 3 / communityKappa P) by ring]

end NonIidCutBounds

end Papers.arxiv_2311_09317

end
