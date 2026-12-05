module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Robust Domination in
   Random Graphs", arXiv:2301.05386, https://arxiv.org/abs/2301.05386. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05386.SparseIsolatedEdges

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation

/-!
# Robust Domination in the Intermediate Sparse Regime

This module formalizes Section 3, Theorem 2(b) ( (b), Eqs. ,
, and ) of Ghurumuruhan Ganesan, *Robust Domination in Random Graphs*
(`arXiv:2301.05386`), covering the intermediate sparse regime `n * p(n) → λ` (`0 < λ < ∞`):

1. **Asymptotic coefficients**:
   - Lower coefficient `sparseLowerCoeff lam₀ lam`: `(λ / 2) * exp(-2 * λ)` for `λ ≤ λ₀` and
     `(log λ - 3 * log (log λ)) / λ` for `λ > λ₀`.
   - Paper upper coefficient `sparseUpperCoeffPaper lam`: `λ / 4` for `λ ≤ 1` and
     `(log λ + 1) / λ` for `λ > 1`.
   - Repaired upper coefficient `sparseUpperCoeffRepaired lam`: `1 - (λ / 2) * exp(-2 * λ)` for
     `λ ≤ 1` and `(log λ + 1) / λ` for `λ > 1`.
2. **Small-`λ` counterexample (`counterexample_theorem2b_small_lambda`)**:
   - At `λ = 1 / 2`, `p(n) = 1 / (2 * n)`, and `H(n) = ⊥`, we have
     `sparseUpperCoeffPaper (1 / 2) = 1 / 8`, whereas
     `ℙ(γ(G \ ⊥) / n ≤ (3 / 2) * sparseUpperCoeffPaper (1 / 2)) → 0` as `n → ∞`.
3. **Expectation and variance bounds (, `theorem2b_expectation_and_variance`)**:
   - For an absolute threshold `λ₀ > 0`, whenever `n * p(n) → λ > 0` and `H(n).maxDegree / n → 0`,
     the normalized expectation `𝔼[γ(G \ H(n))] / n` lies asymptotically between
     `sparseLowerCoeff lam₀ lam * (1 - ε)` and `sparseUpperCoeffRepaired lam * (1 + ε)`, and
     `Var[γ(G \ H(n))] ≤ 2 * ((λ + 1) + (λ + 1) ^ 2) * n` eventually.
4. **Sharp convergence in probability (, `theorem2b_repaired`)**:
   - Whenever `n * p(n) → λ > 0` and either `H(n).maxDegree / n → 0` or
     `H(n).edgeFinset.card / n ^ 2 → 0`, both `γ(G) / n` and `γ(G \ H(n)) / n` concentrate
     inside `[sparseLowerCoeff lam₀ lam * (1 - ε), sparseUpperCoeffRepaired lam * (1 + ε)]`
     with probability tending to `1`.

## Main declarations

- `Papers.arxiv_2301_05386.sparseLowerCoeff`,
  `Papers.arxiv_2301_05386.sparseLowerCoeff_def`
- `Papers.arxiv_2301_05386.sparseUpperCoeffPaper`,
  `Papers.arxiv_2301_05386.sparseUpperCoeffPaper_def`
- `Papers.arxiv_2301_05386.sparseUpperCoeffRepaired`,
  `Papers.arxiv_2301_05386.sparseUpperCoeffRepaired_def`
- `Papers.arxiv_2301_05386.counterexample_theorem2b_small_lambda`
- `Papers.arxiv_2301_05386.theorem2b_expectation_and_variance`
- `Papers.arxiv_2301_05386.theorem2b_repaired`

## Source correspondence

- `rob_dom_rev2.tex` (`arXiv:2301.05386`), Section 3
  (, lines 600–625 and 685–726):
  - Eq.: `sparseLowerCoeff`, `sparseUpperCoeffPaper`,
    `sparseUpperCoeffRepaired`.
  - Theorem 2(b) ( (b)), small-`λ` discrepancy:
    `counterexample_theorem2b_small_lambda`.
  - Eq.: `theorem2b_expectation_and_variance`.
  - Eq.: `theorem2b_repaired`.

## Formalization Notes

See `README.md#formalization-notes` for the small-`λ` upper coefficient discrepancy in Eq.
(`b(λ) = λ / 4` vs. `1 - (λ / 2) * exp(-2 * λ)` for `0 < λ ≤ 1`),
witnessed by `counterexample_theorem2b_small_lambda` and repaired in `sparseUpperCoeffRepaired`.
-/

@[expose] public section

namespace Papers.arxiv_2301_05386

open Filter MeasureTheory Measure ProbabilityTheory Real SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory SimpleGraph Topology

/-! ### 1. Asymptotic coefficients and elementary helpers -/

section Coefficients

/-- Lower asymptotic coefficient `a(λ)` for robust domination in the intermediate regime
`n * p(n) → λ > 0`: `(λ / 2) * exp(-2 * λ)` for `λ ≤ λ₀` and
`(log λ - 3 * log (log λ)) / λ` for `λ > λ₀`. -/
noncomputable def sparseLowerCoeff (lam₀ lam : ℝ) : ℝ :=
  if lam ≤ lam₀ then (lam / 2) * Real.exp (-2 * lam)
  else (Real.log lam - 3 * Real.log (Real.log lam)) / lam

/-- Definitional unfolding of `sparseLowerCoeff`. -/
theorem sparseLowerCoeff_def (lam₀ lam : ℝ) :
    sparseLowerCoeff lam₀ lam =
      if lam ≤ lam₀ then (lam / 2) * Real.exp (-2 * lam)
      else (Real.log lam - 3 * Real.log (Real.log lam)) / lam := rfl

/-- Original upper asymptotic coefficient `b_paper(λ)` stated in Eq. of
`arXiv:2301.05386`: `λ / 4` for `λ ≤ 1` and `(log λ + 1) / λ` for `λ > 1`. -/
noncomputable def sparseUpperCoeffPaper (lam : ℝ) : ℝ :=
  if lam ≤ 1 then lam / 4 else (Real.log lam + 1) / lam

/-- Definitional unfolding of `sparseUpperCoeffPaper`. -/
theorem sparseUpperCoeffPaper_def (lam : ℝ) :
    sparseUpperCoeffPaper lam = if lam ≤ 1 then lam / 4 else (Real.log lam + 1) / lam := rfl

/-- Repaired upper asymptotic coefficient `b(λ)` for robust domination in the intermediate regime
`n * p(n) → λ > 0`: `1 - (λ / 2) * exp(-2 * λ)` for `λ ≤ 1` and `(log λ + 1) / λ` for `λ > 1`. -/
noncomputable def sparseUpperCoeffRepaired (lam : ℝ) : ℝ :=
  if lam ≤ 1 then 1 - (lam / 2) * Real.exp (-2 * lam) else (Real.log lam + 1) / lam

/-- Definitional unfolding of `sparseUpperCoeffRepaired`. -/
theorem sparseUpperCoeffRepaired_def (lam : ℝ) :
    sparseUpperCoeffRepaired lam =
      if lam ≤ 1 then 1 - (lam / 2) * Real.exp (-2 * lam) else (Real.log lam + 1) / lam := rfl

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h
  exact h

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

private lemma sparseLowerCoeff_pos {lam₀ lam : ℝ} (hlam₀ : (2 : ℝ) ^ (25 : ℕ) ≤ lam₀)
    (hlam : 0 < lam) : 0 < sparseLowerCoeff lam₀ lam := by
  rw [sparseLowerCoeff_def]
  split_ifs with hle
  · positivity
  · push Not at hle
    have hlog25 : (25 : ℝ) * Real.log 2 ≤ Real.log lam := by
      have h1 := Real.log_le_log (by positivity) (hlam₀.trans hle.le)
      rw [Real.log_pow] at h1
      push_cast at h1
      exact h1
    set x : ℝ := Real.log lam
    have hx_gt12 : 12 < x := by linarith [half_le_log_two]
    have hx_pos : 0 < x := by linarith
    have hlog_x : Real.log x ≤ x / 4 + 1 := by
      have h1 : Real.log (x / 4) ≤ x / 4 - 1 := Real.log_le_sub_one_of_pos (by positivity)
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
        norm_num
      have hsplit : Real.log x = Real.log (x / 4) + Real.log 4 := by
        rw [← Real.log_mul (by positivity) (by norm_num), div_mul_cancel₀ _ (by norm_num)]
      linarith [log_two_le_one]
    exact div_pos (by linarith) hlam

private lemma sparseUpperCoeffRepaired_pos {lam : ℝ} (hlam : 0 < lam) :
    0 < sparseUpperCoeffRepaired lam := by
  rw [sparseUpperCoeffRepaired_def]
  split_ifs with hle
  · have hexp1 : Real.exp (-2 * lam) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hexp_pos : 0 < Real.exp (-2 * lam) := Real.exp_pos _
    nlinarith
  · push Not at hle
    have hlog_pos : 0 < Real.log lam := Real.log_pos hle
    positivity

private lemma integral_ge_mul_measureReal_of_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf_int : Integrable f P)
    (hf_nn : ∀ ω, 0 ≤ f ω) {E : Set Ω} (hE : MeasurableSet E) {T : ℝ}
    (hbound : ∀ ω ∈ E, T ≤ f ω) :
    T * P.real E ≤ ∫ ω, f ω ∂P := by
  have hind_le : ∀ ω, E.indicator (fun _ : Ω ↦ T) ω ≤ f ω := fun ω ↦ by
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]
      exact hbound ω hω
    · rw [Set.indicator_of_notMem hω]
      exact hf_nn ω
  have h1 : ∫ ω, E.indicator (fun _ : Ω ↦ T) ω ∂P ≤ ∫ ω, f ω ∂P :=
    integral_mono ((integrable_const T).indicator hE) hf_int hind_le
  rw [integral_indicator_const T hE, smul_eq_mul, mul_comm] at h1
  exact h1

end Coefficients

/-! ### 2. Small-`λ` counterexample (`counterexample_theorem2b_small_lambda`) -/

section Counterexample2b

/-- Counterexample to Theorem 2(b) ( (b), Eq. ) for `λ = 1 / 2`:
with `p(n) = 1 / (2 * n)` and `H(n) = ⊥`, the paper's upper coefficient gives
`sparseUpperCoeffPaper (1 / 2) = 1 / 8`, yet `γ(G \ ⊥) / n ≥ 1 - |E(G)| / n ≈ 3 / 4` with high
probability, so `ℙ(γ(G \ ⊥) / n ≤ (3 / 2) * sparseUpperCoeffPaper (1 / 2)) → 0`. -/
theorem counterexample_theorem2b_small_lambda :
    let p : ℕ → unitInterval := fun n ↦
      ⟨if 2 ≤ n then 1 / (2 * (n : ℝ)) else 0,
        by split_ifs <;> positivity,
        by
          split_ifs with hn
          · have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            rw [div_le_one (by positivity)]
            linarith
          · norm_num⟩
    sparseUpperCoeffPaper (1 / 2) = 1 / 8 ∧
    Filter.Tendsto (fun n : ℕ ↦
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
        ((G \ (⊥ : SimpleGraph (Fin n))).dominationNumber : ℝ) / (n : ℝ) ≤
          (3 / 2) * sparseUpperCoeffPaper (1 / 2)})
      Filter.atTop (nhds 0) := by
  intro p
  have hb : sparseUpperCoeffPaper (1 / 2) = 1 / 8 := by
    rw [sparseUpperCoeffPaper_def, ite_eq_left (by norm_num)]
    norm_num
  refine ⟨hb, ?_⟩
  rw [hb]
  have hn2p_atTop :
      Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (p n : ℝ)) Filter.atTop Filter.atTop := by
    have heq : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ 2 * (p n : ℝ) = (n : ℝ) / 2 := by
      filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hp_val : (p n : ℝ) = 1 / (2 * (n : ℝ)) := ite_eq_left hn
      rw [hp_val]
      field_simp [hn_pos.ne']
    exact (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2)).congr'
      (heq.mono fun _ h ↦ h.symm)
  have hmean_atTop := tendsto_mul_choose_two_atTop hn2p_atTop
  have hbound_ev : ∀ᶠ n : ℕ in Filter.atTop,
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
        ((G \ (⊥ : SimpleGraph (Fin n))).dominationNumber : ℝ) / (n : ℝ) ≤
          (3 / 2) * (1 / 8 : ℝ)} ≤
      2 * Real.exp (-1 / 4 * ((p n : ℝ) * (n.choose 2 : ℝ))) := by
    filter_upwards [Filter.eventually_ge_atTop 4] with n hn4
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hp_val : (p n : ℝ) = 1 / (2 * (n : ℝ)) := ite_eq_left (by omega)
    have hmean_le : (p n : ℝ) * (n.choose 2 : ℝ) ≤ (n : ℝ) / 4 := by
      have hchoose_le : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
        rw [Nat.choose_two_right,
          Nat.cast_div (Even.two_dvd (Nat.even_mul_pred_self n)) two_ne_zero,
          Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)]
        norm_num
        nlinarith
      rw [hp_val]
      calc (1 / (2 * (n : ℝ))) * (n.choose 2 : ℝ)
          ≤ (1 / (2 * (n : ℝ))) * ((n : ℝ) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hchoose_le (by positivity)
        _ = (n : ℝ) / 4 := by field_simp [hn_pos.ne']; ring
    have hsub :
        {G : SimpleGraph (Fin n) |
          ((G \ (⊥ : SimpleGraph (Fin n))).dominationNumber : ℝ) / (n : ℝ) ≤
            (3 / 2) * (1 / 8 : ℝ)} ⊆
        {G : SimpleGraph (Fin n) |
          1 * ((p n : ℝ) * (n.choose 2 : ℝ)) ≤
            |(G.edgeSet.ncard : ℝ) - (p n : ℝ) * (n.choose 2 : ℝ)|} := by
      classical
      intro G hG
      rw [Set.mem_ofPred_eq] at hG ⊢
      have hdom_eq : (G \ (⊥ : SimpleGraph (Fin n))).dominationNumber = G.dominationNumber := by
        simp
      have hdom_le : (G.dominationNumber : ℝ) ≤ (3 / 16 : ℝ) * (n : ℝ) := by
        rw [hdom_eq] at hG
        have h1 := (div_le_iff₀ hn_pos).mp hG
        linarith
      have hcard_ge : n - G.edgeFinset.card ≤ G.dominationNumber := by
        have h1 := card_sub_card_edgeFinset_le_dominationNumber G
        rwa [Fintype.card_fin] at h1
      have hedge_ge : (13 / 16 : ℝ) * (n : ℝ) ≤ (G.edgeSet.ncard : ℝ) := by
        have hcast : (n : ℝ) - (G.edgeFinset.card : ℝ) ≤ (G.dominationNumber : ℝ) := by
          by_cases hle : G.edgeFinset.card ≤ n
          · have h1 : ((n - G.edgeFinset.card : ℕ) : ℝ) ≤ (G.dominationNumber : ℝ) := by
              exact_mod_cast hcard_ge
            rwa [Nat.cast_sub hle] at h1
          · push Not at hle
            have h1 : (n : ℝ) ≤ (G.edgeFinset.card : ℝ) := by exact_mod_cast hle.le
            linarith [show (0 : ℝ) ≤ (G.dominationNumber : ℝ) from Nat.cast_nonneg _]
        have hncard : (G.edgeFinset.card : ℝ) = (G.edgeSet.ncard : ℝ) := by
          rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
        linarith
      exact le_trans (by linarith) (le_abs_self _)
    have hchernoff := measureReal_abs_sub_mul_ge_le_of_hasLaw_binomial
      (hasLaw_edgeSet_ncard_binomialRandom (Fin n) (p n)) zero_le_one le_rfl
    rw [Fintype.card_fin] at hchernoff
    convert (measureReal_mono hsub).trans hchernoff using 3
    ring
  have hexp_zero :
      Filter.Tendsto (fun n : ℕ ↦ 2 * Real.exp (-1 / 4 * ((p n : ℝ) * (n.choose 2 : ℝ))))
        Filter.atTop (nhds 0) := by
    have h1 := Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (by norm_num : (-1 / 4 : ℝ) < 0) hmean_atTop)
    simpa using h1.const_mul 2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound_ev

end Counterexample2b

/-! ### 3. Expectation and variance bounds (, `theorem2b_expectation_and_variance`) -/

section ExpectationAndVariance

private lemma tendsto_mul_abs_log_one_sub {V : ℕ → ℕ} {lam : ℝ}
    (hV : Filter.Tendsto V Filter.atTop Filter.atTop)
    {p : ℕ → unitInterval}
    (hVp : Filter.Tendsto (fun n : ℕ ↦ (V n : ℝ) * (p n : ℝ)) Filter.atTop (nhds lam)) :
    Filter.Tendsto (fun n : ℕ ↦ (V n : ℝ) * |Real.log (1 - (p n : ℝ))|)
      Filter.atTop (nhds lam) := by
  have hV_real : Filter.Tendsto (fun n : ℕ ↦ (V n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hV
  have hp_zero : Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ)) Filter.atTop (nhds 0) := by
    have hdiv := hVp.div_atTop hV_real
    refine hdiv.congr' ?_
    filter_upwards [hV.eventually_ge_atTop 1] with n hn
    have hV_pos : (0 : ℝ) < (V n : ℝ) := by positivity
    field_simp [hV_pos.ne']
  have hub_lim : Filter.Tendsto
      (fun n : ℕ ↦ ((V n : ℝ) * (p n : ℝ)) / (1 - (p n : ℝ))) Filter.atTop (nhds lam) := by
    have h1p : Filter.Tendsto (fun n : ℕ ↦ 1 - (p n : ℝ)) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hp_zero
    have hdiv := hVp.div h1p one_ne_zero
    rw [div_one] at hdiv
    exact hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hVp hub_lim ?_ ?_
  · filter_upwards [hp_zero.eventually (gt_mem_nhds zero_lt_one)] with n hp1
    have hp_nn : 0 ≤ (p n : ℝ) := unitInterval.nonneg (p n)
    have hlog_nonpos : Real.log (1 - (p n : ℝ)) ≤ 0 :=
      Real.log_nonpos (sub_nonneg.mpr hp1.le) (sub_le_self _ hp_nn)
    have habs : (p n : ℝ) ≤ |Real.log (1 - (p n : ℝ))| := by
      rw [abs_of_nonpos hlog_nonpos]
      exact le_neg_log_one_sub hp1
    exact mul_le_mul_of_nonneg_left habs (Nat.cast_nonneg _)
  · filter_upwards [hp_zero.eventually (gt_mem_nhds zero_lt_one)] with n hp1
    have hp_nn : 0 ≤ (p n : ℝ) := unitInterval.nonneg (p n)
    have hlog_nonpos : Real.log (1 - (p n : ℝ)) ≤ 0 :=
      Real.log_nonpos (sub_nonneg.mpr hp1.le) (sub_le_self _ hp_nn)
    have habs : |Real.log (1 - (p n : ℝ))| ≤ (p n : ℝ) / (1 - (p n : ℝ)) := by
      rw [abs_of_nonpos hlog_nonpos]
      exact neg_log_one_sub_le_div hp_nn hp1
    calc (V n : ℝ) * |Real.log (1 - (p n : ℝ))|
        ≤ (V n : ℝ) * ((p n : ℝ) / (1 - (p n : ℝ))) :=
          mul_le_mul_of_nonneg_left habs (Nat.cast_nonneg _)
      _ = ((V n : ℝ) * (p n : ℝ)) / (1 - (p n : ℝ)) := by ring

private lemma integral_isolatedEdgeCard_sdiff_lower_of_tendsto {V : ℕ → ℕ} {lam : ℝ}
    (hV : Filter.Tendsto V Filter.atTop Filter.atTop) (hlam : 0 < lam)
    {p : ℕ → unitInterval}
    {H' : ∀ n : ℕ, SimpleGraph (Fin (V n))} [∀ n, DecidableRel (H' n).Adj]
    (hVp : Filter.Tendsto (fun n : ℕ ↦ (V n : ℝ) * (p n : ℝ)) Filter.atTop (nhds lam))
    (hΔ : Filter.Tendsto (fun n : ℕ ↦ ((H' n).maxDegree : ℝ) / (V n : ℝ)) Filter.atTop (nhds 0))
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ((lam / 2) * Real.exp (-2 * lam)) * (1 - η) * (V n : ℝ) ≤
        ∫ G : SimpleGraph (Fin (V n)), (isolatedEdgeCard (G \ H' n) : ℝ) ∂G(Fin (V n), p n) := by
  let ε' : ℝ := min (η / 8) (1 / 16)
  have hε'0 : 0 < ε' := by positivity
  have hε'1 : ε' < 1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let r₀ : ℝ := min ε' (min (1 / (8 * lam)) ((ε' ^ 3) / (128 * lam)))
  have hr₀0 : 0 < r₀ := by positivity
  have hr₀_le_ε' : r₀ ≤ ε' := min_le_left _ _
  have hr₀_add : r₀ + 2 * ε' < 1 := by
    have : ε' ≤ 1 / 16 := min_le_right _ _
    linarith
  obtain ⟨C, δ, N₀, hC0, hδ0, hsec⟩ :=
    isolatedEdgeFinset_sdiff_second_moment_lower hr₀0 hr₀_add hlam.le hε'0 hε'1
  have hexp_r₀_le : (8 / ε' ^ 2) * (Real.exp (4 * lam * r₀) - 1) ≤ ε' / 2 := by
    have h4lr_nn : 0 ≤ 4 * lam * r₀ := by positivity
    have h4lr_half : 4 * lam * r₀ ≤ 1 / 2 := by
      have h1 : r₀ ≤ 1 / (8 * lam) := (min_le_right _ _).trans (min_le_left _ _)
      have h2 := (le_div_iff₀ (by positivity : 0 < 8 * lam)).mp h1
      linarith
    have h4lr_eps : 4 * lam * r₀ ≤ (ε' ^ 3) / 32 := by
      have h1 : r₀ ≤ (ε' ^ 3) / (128 * lam) := (min_le_right _ _).trans (min_le_right _ _)
      have h2 := (le_div_iff₀ (by positivity : 0 < 128 * lam)).mp h1
      linarith
    have hexp_lin : Real.exp (4 * lam * r₀) ≤ 1 + 2 * (4 * lam * r₀) := by
      have hneg : 1 - 4 * lam * r₀ ≤ (Real.exp (4 * lam * r₀))⁻¹ := by
        rw [← Real.exp_neg]
        linarith [Real.add_one_le_exp (-(4 * lam * r₀))]
      have hinv : Real.exp (4 * lam * r₀) ≤ (1 - 4 * lam * r₀)⁻¹ :=
        le_inv_of_le_inv₀ (by linarith) hneg
      have hlin : (1 - 4 * lam * r₀)⁻¹ ≤ 1 + 2 * (4 * lam * r₀) :=
        (inv_le_iff_one_le_mul₀ (by linarith)).mpr
          (by nlinarith [mul_nonneg h4lr_nn (by linarith : 0 ≤ 1 - 2 * (4 * lam * r₀))])
      exact hinv.trans hlin
    calc (8 / ε' ^ 2) * (Real.exp (4 * lam * r₀) - 1)
        ≤ (8 / ε' ^ 2) * (2 * (4 * lam * r₀)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (8 / ε' ^ 2) * (2 * ((ε' ^ 3) / 32)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ε' / 2 := by field_simp [hε'0.ne']; ring
  have hV_real : Filter.Tendsto (fun n : ℕ ↦ (V n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hV
  have hV2p_atTop : Filter.Tendsto (fun n : ℕ ↦ (V n : ℝ) ^ 2 * (p n : ℝ))
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono' _ ?_ (hV_real.const_mul_atTop (half_pos hlam))
    filter_upwards [hVp.eventually (lt_mem_nhds (half_lt_self hlam))] with n hlo
    have hV_nn : (0 : ℝ) ≤ (V n : ℝ) := Nat.cast_nonneg _
    calc (lam / 2) * (V n : ℝ)
        ≤ ((V n : ℝ) * (p n : ℝ)) * (V n : ℝ) := mul_le_mul_of_nonneg_right hlo.le hV_nn
      _ = (V n : ℝ) ^ 2 * (p n : ℝ) := by ring
  let b_rad : ℝ := min δ (lam * (ε' / 2))
  have hb_rad_pos : 0 < b_rad := by dsimp only [b_rad]; positivity
  filter_upwards [hV.eventually_ge_atTop (max N₀ 1),
    hVp.eventually (Metric.ball_mem_nhds lam hb_rad_pos),
    hΔ.eventually (gt_mem_nhds (by positivity : 0 < r₀ / 2)),
    hV_real.eventually_gt_atTop (2 / r₀),
    hV2p_atTop.eventually_gt_atTop (C / (ε' / 2))] with n hVn hVp_ball hΔ_lt hV_gt hV2p_gt
  have hVn_N₀ : N₀ ≤ V n := (le_max_left _ _).trans hVn
  have hVn_pos : (0 : ℝ) < (V n : ℝ) := by
    have : 1 ≤ V n := (le_max_right _ _).trans hVn
    positivity
  have hVp_dist : |(V n : ℝ) * (p n : ℝ) - lam| < b_rad := by
    simpa [Real.dist_eq] using hVp_ball
  have hVp_δ : |(V n : ℝ) * (p n : ℝ) - lam| ≤ δ :=
    (le_of_lt hVp_dist).trans (min_le_left _ _)
  have hVp_lo : lam * (1 - ε' / 2) ≤ (V n : ℝ) * (p n : ℝ) := by
    have h1 := (abs_lt.mp (hVp_dist.trans_le (min_le_right _ _))).1
    linarith
  have hV2p_pos : 0 < (V n : ℝ) ^ 2 * (p n : ℝ) := by
    have h1 : 0 < lam * (1 - ε' / 2) := by
      have : ε' ≤ 1 / 16 := min_le_right _ _
      nlinarith
    have h2 : (V n : ℝ) ^ 2 * (p n : ℝ) = (V n : ℝ) * ((V n : ℝ) * (p n : ℝ)) := by ring
    rw [h2]
    exact mul_pos hVn_pos (h1.trans_le hVp_lo)
  have hΔ_le : ((H' n).maxDegree : ℝ) ≤ r₀ * (V n : ℝ) - 1 := by
    have h1 : ((H' n).maxDegree : ℝ) < (r₀ / 2) * (V n : ℝ) := (div_lt_iff₀ hVn_pos).mp hΔ_lt
    have h2 : 1 ≤ (r₀ / 2) * (V n : ℝ) := by
      have hmul := (div_lt_iff₀ hr₀0).mp hV_gt
      linarith
    linarith
  have hC_le : C / ((V n : ℝ) ^ 2 * (p n : ℝ)) ≤ ε' / 2 := by
    rw [div_le_iff₀ hV2p_pos]
    have hmul := (div_lt_iff₀ (by positivity : 0 < ε' / 2)).mp hV2p_gt
    linarith
  have hprob := hsec (V n) (p n) (H' n) hVn_N₀ hΔ_le hVp_δ hV2p_pos
  set T : ℝ :=
    ((V n : ℝ) ^ 2 * (p n : ℝ) / 2) * Real.exp (-2 * lam) * (1 - r₀ - 2 * ε')
  have hT_nonneg : 0 ≤ T := by
    dsimp only [T]
    have : ε' ≤ 1 / 16 := min_le_right _ _
    have : 0 ≤ 1 - r₀ - 2 * ε' := by linarith
    positivity
  have hprob_ge : 1 - ε' ≤
      (G(Fin (V n), p n)).real {G : SimpleGraph (Fin (V n)) |
        T ≤ (isolatedEdgeCard (G \ H' n) : ℝ)} := by
    dsimp only [T]
    linarith
  have hint_ge := integral_ge_mul_measureReal_of_nonneg (P := G(Fin (V n), p n))
    (E := {G : SimpleGraph (Fin (V n)) | T ≤ (isolatedEdgeCard (G \ H' n) : ℝ)}) (T := T)
    Integrable.of_finite (fun _ ↦ Nat.cast_nonneg _) (Set.toFinite _).measurableSet
    fun G hG ↦ hG
  have hT_mul_ge : ((lam / 2) * Real.exp (-2 * lam)) * (1 - η) * (V n : ℝ) ≤ T * (1 - ε') := by
    have h1 : (1 - η) ≤ (1 - ε' / 2) * (1 - r₀ - 2 * ε') * (1 - ε') := by
      have hε'_le : ε' ≤ η / 8 := min_le_left _ _
      have hε'_16 : ε' ≤ 1 / 16 := min_le_right _ _
      nlinarith
    have hV2p_eq : (V n : ℝ) ^ 2 * (p n : ℝ) / 2 = ((V n : ℝ) * (p n : ℝ) / 2) * (V n : ℝ) := by
      ring
    calc ((lam / 2) * Real.exp (-2 * lam)) * (1 - η) * (V n : ℝ)
        ≤ ((lam / 2) * Real.exp (-2 * lam)) *
            ((1 - ε' / 2) * (1 - r₀ - 2 * ε') * (1 - ε')) * (V n : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1 (by positivity)) hVn_pos.le
      _ = ((lam * (1 - ε' / 2) / 2) * Real.exp (-2 * lam) * (1 - r₀ - 2 * ε')) *
            (V n : ℝ) * (1 - ε') := by ring
      _ ≤ ((((V n : ℝ) * (p n : ℝ)) / 2) * Real.exp (-2 * lam) * (1 - r₀ - 2 * ε')) *
            (V n : ℝ) * (1 - ε') := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ?_ hVn_pos.le) (by linarith [min_le_right (η / 8) (1 / 16)])
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le) (by linarith)
      _ = T * (1 - ε') := by dsimp only [T]; rw [hV2p_eq]; ring
  exact hT_mul_ge.trans ((mul_le_mul_of_nonneg_left hprob_ge hT_nonneg).trans hint_ge)

private lemma theorem2b_expectation_lower_large_lam {lam₀ lam : ℝ}
    (hlam₀_pow : (2 : ℝ) ^ (25 : ℕ) ≤ lam₀) (hlam₀_lt : lam₀ < lam)
    (h1a : ∀ (n : ℕ) (p : unitInterval) (H : SimpleGraph (Fin n)),
      1 ≤ n → lam₀ / (n : ℝ) ≤ (p : ℝ) → (p : ℝ) ≤ 1 - 1 / (n : ℝ) ^ 3 →
      let lamA : ℝ := (n : ℝ) * (p : ℝ)
      let lamB : ℝ := (n : ℝ) * |Real.log (1 - (p : ℝ))|
      1 - Real.exp (-(3 * (n : ℝ) / 8) * ((Real.log lamB) ^ (3 : ℝ) / lamA)) ≤
        (G(Fin n, p)).real {G : SimpleGraph (Fin n) |
          uFun n p p * (1 - (3 : ℝ) * Real.log (Real.log lamB) / Real.log lamA) ≤
            ((G \ H).dominationNumber : ℝ)})
    {p : ℕ → unitInterval} {H : ∀ n : ℕ, SimpleGraph (Fin n)}
    (hnp : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) Filter.atTop (nhds lam))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      sparseLowerCoeff lam₀ lam * (1 - ε) ≤
        (∫ G : SimpleGraph (Fin n), ((G \ H n).dominationNumber : ℝ) ∂G(Fin n, p n)) / (n : ℝ) := by
  have hlam : 0 < lam := lt_trans (by positivity) hlam₀_lt
  have hcoeff_pos : 0 < sparseLowerCoeff lam₀ lam := sparseLowerCoeff_pos hlam₀_pow hlam
  have hcoeff_eq : sparseLowerCoeff lam₀ lam =
      (Real.log lam - 3 * Real.log (Real.log lam)) / lam :=
    ite_eq_right (not_le.mpr hlam₀_lt)
  let ε₁ : ℝ := min ε (1 / 2)
  have hε₁0 : 0 < ε₁ := by positivity
  have hε₁_le : ε₁ ≤ ε := min_le_left _ _
  have hε₁_half : ε₁ ≤ 1 / 2 := min_le_right _ _
  have hlamB_lim : Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ) * |Real.log (1 - (p n : ℝ))|) Filter.atTop (nhds lam) :=
    tendsto_mul_abs_log_one_sub tendsto_id hnp
  have hp_zero : Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ)) Filter.atTop (nhds 0) := by
    have hdiv := hnp.div_atTop tendsto_natCast_atTop_atTop
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    field_simp [hn_pos.ne']
  have h16_lt_lam : 16 < lam := lt_of_lt_of_le (by norm_num) (hlam₀_pow.trans hlam₀_lt.le)
  have hlog_lam_gt1 : 1 < Real.log lam := by
    have h2 : (1 : ℝ) < 4 * Real.log 2 := by linarith [half_le_log_two]
    have h16 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
      norm_num
    linarith [Real.log_lt_log (by norm_num) h16_lt_lam]
  have hscale_lim : Filter.Tendsto
      (fun n : ℕ ↦
        (uFun n (p n) (p n) *
          (1 - (3 : ℝ) * Real.log (Real.log ((n : ℝ) * |Real.log (1 - (p n : ℝ))|)) /
            Real.log ((n : ℝ) * (p n : ℝ)))) / (n : ℝ))
      Filter.atTop (nhds (sparseLowerCoeff lam₀ lam)) := by
    have h_u_div : Filter.Tendsto (fun n : ℕ ↦ uFun n (p n) (p n) / (n : ℝ))
        Filter.atTop (nhds (Real.log lam / lam)) := by
      have hlog_np : Filter.Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) * (p n : ℝ)))
          Filter.atTop (nhds (Real.log lam)) :=
        (Real.continuousAt_log hlam.ne').tendsto.comp hnp
      have hdiv := hlog_np.div hlamB_lim hlam.ne'
      refine hdiv.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      simp only [Pi.div_apply, uFun_def]
      field_simp [hn_pos.ne']
    have h_fac : Filter.Tendsto
        (fun n : ℕ ↦
          1 - (3 : ℝ) * Real.log (Real.log ((n : ℝ) * |Real.log (1 - (p n : ℝ))|)) /
            Real.log ((n : ℝ) * (p n : ℝ)))
        Filter.atTop (nhds (1 - 3 * Real.log (Real.log lam) / Real.log lam)) := by
      have hll : Filter.Tendsto
          (fun n : ℕ ↦ Real.log (Real.log ((n : ℝ) * |Real.log (1 - (p n : ℝ))|)))
          Filter.atTop (nhds (Real.log (Real.log lam))) :=
        (Real.continuousAt_log (by linarith)).tendsto.comp
          ((Real.continuousAt_log hlam.ne').tendsto.comp hlamB_lim)
      have hl : Filter.Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) * (p n : ℝ)))
          Filter.atTop (nhds (Real.log lam)) :=
        (Real.continuousAt_log hlam.ne').tendsto.comp hnp
      exact tendsto_const_nhds.sub ((hll.const_mul 3).div hl (by linarith))
    have hmul := h_u_div.mul h_fac
    have heq_lim : (Real.log lam / lam) * (1 - 3 * Real.log (Real.log lam) / Real.log lam) =
        sparseLowerCoeff lam₀ lam := by
      rw [hcoeff_eq]
      field_simp [hlam.ne', (by linarith : Real.log lam ≠ 0)]
    rw [heq_lim] at hmul
    refine hmul.congr' (Eventually.of_forall fun n ↦ ?_)
    ring
  have herr_lim : Filter.Tendsto
      (fun n : ℕ ↦
        Real.exp (-(3 * (n : ℝ) / 8) *
          ((Real.log ((n : ℝ) * |Real.log (1 - (p n : ℝ))|)) ^ (3 : ℝ) /
            ((n : ℝ) * (p n : ℝ)))))
      Filter.atTop (nhds 0) := by
    have hratio : Filter.Tendsto
        (fun n : ℕ ↦
          (Real.log ((n : ℝ) * |Real.log (1 - (p n : ℝ))|)) ^ (3 : ℝ) /
            ((n : ℝ) * (p n : ℝ)))
        Filter.atTop (nhds ((Real.log lam) ^ (3 : ℝ) / lam)) := by
      have hlB : Filter.Tendsto
          (fun n : ℕ ↦ Real.log ((n : ℝ) * |Real.log (1 - (p n : ℝ))|))
          Filter.atTop (nhds (Real.log lam)) :=
        (Real.continuousAt_log hlam.ne').tendsto.comp hlamB_lim
      exact (hlB.rpow_const (Or.inl (by linarith))).div hnp hlam.ne'
    have hpos_lim : 0 < (Real.log lam) ^ (3 : ℝ) / lam :=
      div_pos (Real.rpow_pos_of_pos (by linarith) 3) hlam
    have hprod_atTop : Filter.Tendsto
        (fun n : ℕ ↦
          (3 * (n : ℝ) / 8) *
            ((Real.log ((n : ℝ) * |Real.log (1 - (p n : ℝ))|)) ^ (3 : ℝ) /
              ((n : ℝ) * (p n : ℝ))))
        Filter.atTop Filter.atTop := by
      have h38 : Filter.Tendsto (fun n : ℕ ↦ 3 * (n : ℝ) / 8) Filter.atTop Filter.atTop :=
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 3)).atTop_div_const
          (by norm_num : (0 : ℝ) < 8)
      refine Filter.tendsto_atTop_mono' _ ?_ (h38.const_mul_atTop (half_pos hpos_lim))
      filter_upwards [hratio.eventually (lt_mem_nhds (half_lt_self hpos_lim))] with n hlo
      have h38_nn : 0 ≤ 3 * (n : ℝ) / 8 := by positivity
      calc ((Real.log lam) ^ (3 : ℝ) / lam / 2) * (3 * (n : ℝ) / 8)
          ≤ ((Real.log ((n : ℝ) * |Real.log (1 - (p n : ℝ))|)) ^ (3 : ℝ) /
              ((n : ℝ) * (p n : ℝ))) * (3 * (n : ℝ) / 8) :=
            mul_le_mul_of_nonneg_right hlo.le h38_nn
        _ = (3 * (n : ℝ) / 8) *
              ((Real.log ((n : ℝ) * |Real.log (1 - (p n : ℝ))|)) ^ (3 : ℝ) /
                ((n : ℝ) * (p n : ℝ))) := mul_comm _ _
    have hneg_atBot : Filter.Tendsto
        (fun n : ℕ ↦
          -(3 * (n : ℝ) / 8) *
            ((Real.log ((n : ℝ) * |Real.log (1 - (p n : ℝ))|)) ^ (3 : ℝ) /
              ((n : ℝ) * (p n : ℝ))))
        Filter.atTop Filter.atBot := by
      have h1 := Filter.tendsto_neg_atTop_atBot.comp hprod_atTop
      refine h1.congr' (Eventually.of_forall fun n ↦ ?_)
      simp only [Function.comp_apply]
      ring
    exact Real.tendsto_exp_atBot.comp hneg_atBot
  have hp_cube_ev : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) ≤ 1 - 1 / (n : ℝ) ^ 3 := by
    have h_inv_cube : Filter.Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) ^ 3) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    filter_upwards [hp_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      h_inv_cube.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with n hp hcube
    linarith
  filter_upwards [Filter.eventually_ge_atTop 1,
    hnp.eventually (lt_mem_nhds hlam₀_lt),
    hp_cube_ev,
    hscale_lim.eventually (lt_mem_nhds (by nlinarith :
      sparseLowerCoeff lam₀ lam * (1 - ε₁ / 2) < sparseLowerCoeff lam₀ lam)),
    herr_lim.eventually (gt_mem_nhds (half_pos hε₁0))] with n hn hnp_gt hp_hi hsc_gt herr_lt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hp_lo : lam₀ / (n : ℝ) ≤ (p n : ℝ) := (div_le_iff₀' hn_pos).mpr hnp_gt.le
  have hprob := h1a n (p n) (H n) hn hp_lo hp_hi
  set t : ℝ := uFun n (p n) (p n) *
    (1 - (3 : ℝ) * Real.log (Real.log ((n : ℝ) * |Real.log (1 - (p n : ℝ))|)) /
      Real.log ((n : ℝ) * (p n : ℝ)))
  have ht_ge : sparseLowerCoeff lam₀ lam * (1 - ε₁ / 2) * (n : ℝ) ≤ t := by
    have h1 := (lt_div_iff₀ hn_pos).mp hsc_gt
    linarith
  have ht_nonneg : 0 ≤ t :=
    le_trans (mul_nonneg (mul_nonneg hcoeff_pos.le (by linarith)) hn_pos.le) ht_ge
  have hprob_ge : 1 - ε₁ / 2 ≤
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | t ≤ ((G \ H n).dominationNumber : ℝ)} := by
    dsimp only [t]
    linarith
  have hint_ge := integral_ge_mul_measureReal_of_nonneg (P := G(Fin n, p n))
    (E := {G : SimpleGraph (Fin n) | t ≤ ((G \ H n).dominationNumber : ℝ)}) (T := t)
    Integrable.of_finite (fun _ ↦ Nat.cast_nonneg _) (Set.toFinite _).measurableSet
    fun G hG ↦ hG
  have hmul_ge : sparseLowerCoeff lam₀ lam * (1 - ε) * (n : ℝ) ≤ t * (1 - ε₁ / 2) := by
    have hfac : 1 - ε ≤ (1 - ε₁ / 2) * (1 - ε₁ / 2) := by nlinarith
    calc sparseLowerCoeff lam₀ lam * (1 - ε) * (n : ℝ)
        ≤ sparseLowerCoeff lam₀ lam * ((1 - ε₁ / 2) * (1 - ε₁ / 2)) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hfac hcoeff_pos.le) hn_pos.le
      _ = (sparseLowerCoeff lam₀ lam * (1 - ε₁ / 2) * (n : ℝ)) * (1 - ε₁ / 2) := by ring
      _ ≤ t * (1 - ε₁ / 2) := mul_le_mul_of_nonneg_right ht_ge (by linarith)
  rw [le_div_iff₀ hn_pos]
  exact hmul_ge.trans ((mul_le_mul_of_nonneg_left hprob_ge ht_nonneg).trans hint_ge)

private lemma not_adj_sdiff_count_ge_of_maxDegree {n : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] (D : Finset (Fin n)) (v : Fin n) :
    D.card - H.maxDegree ≤ (D.filter fun u ↦ ¬ H.Adj u v).card := by
  have hpart := Finset.card_filter_add_card_filter_not (s := D) (p := fun u ↦ H.Adj u v)
  have hsub : D.filter (fun u ↦ H.Adj u v) ⊆ H.neighborFinset v := by
    intro u hu
    rw [Finset.mem_filter] at hu
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
    exact hu.2
  have hdeg : (D.filter fun u ↦ H.Adj u v).card ≤ H.maxDegree :=
    (Finset.card_le_card hsub).trans ((H.card_neighborFinset_eq_degree v).le.trans
      (H.degree_le_maxDegree v))
  omega

private lemma theorem2b_expectation_upper_general {V : ℕ → ℕ} {lam : ℝ}
    (hV : Filter.Tendsto V Filter.atTop Filter.atTop) (hlam : 0 < lam)
    {p : ℕ → unitInterval}
    {H' : ∀ n : ℕ, SimpleGraph (Fin (V n))} [∀ n, DecidableRel (H' n).Adj]
    (hVp : Filter.Tendsto (fun n : ℕ ↦ (V n : ℝ) * (p n : ℝ)) Filter.atTop (nhds lam))
    (hΔ : Filter.Tendsto (fun n : ℕ ↦ ((H' n).maxDegree : ℝ) / (V n : ℝ)) Filter.atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (∫ G : SimpleGraph (Fin (V n)), ((G \ H' n).dominationNumber : ℝ) ∂G(Fin (V n), p n)) /
          (V n : ℝ) ≤
        sparseUpperCoeffRepaired lam * (1 + ε) := by
  have hb_pos : 0 < sparseUpperCoeffRepaired lam := sparseUpperCoeffRepaired_pos hlam
  by_cases hlam1 : lam ≤ 1
  · have hb_eq : sparseUpperCoeffRepaired lam = 1 - (lam / 2) * Real.exp (-2 * lam) :=
      ite_eq_left hlam1
    have hb_ge_half : (1 / 2 : ℝ) ≤ sparseUpperCoeffRepaired lam := by
      rw [hb_eq]
      have hexp1 : Real.exp (-2 * lam) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hexp_pos : 0 < Real.exp (-2 * lam) := Real.exp_pos _
      nlinarith
    let η : ℝ := min (ε / 2) (1 / 2)
    have hη0 : 0 < η := by positivity
    have hη1 : η < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hiso_ev := integral_isolatedEdgeCard_sdiff_lower_of_tendsto hV hlam hVp hΔ hη0 hη1
    filter_upwards [hV.eventually_ge_atTop 1, hiso_ev] with n hVn hiso
    have hVn_pos : (0 : ℝ) < (V n : ℝ) := by positivity
    have hpt_le : ∀ G : SimpleGraph (Fin (V n)),
        ((G \ H' n).dominationNumber : ℝ) ≤ (V n : ℝ) - (isolatedEdgeCard (G \ H' n) : ℝ) := by
      intro G
      classical
      rw [isolatedEdgeCard_eq_card]
      have hnat : (G \ H' n).dominationNumber ≤ V n - (isolatedEdgeFinset (G \ H' n)).card := by
        simpa only [Fintype.card_fin] using
          dominationNumber_le_card_sub_isolatedEdgeFinset_card (G \ H' n)
      have hcard_le : (isolatedEdgeFinset (G \ H' n)).card ≤ V n :=
        (isolatedEdgeFinset_card_le_dominationNumber (G \ H' n)).trans
          ((G \ H' n).dominationNumber_le_card.trans_eq (Fintype.card_fin (V n)))
      have hcast : ((G \ H' n).dominationNumber : ℝ) ≤
          ((V n - (isolatedEdgeFinset (G \ H' n)).card : ℕ) : ℝ) := by exact_mod_cast hnat
      rwa [Nat.cast_sub hcard_le] at hcast
    have hint_le :
        ∫ G : SimpleGraph (Fin (V n)), ((G \ H' n).dominationNumber : ℝ) ∂G(Fin (V n), p n) ≤
          (V n : ℝ) -
            ∫ G : SimpleGraph (Fin (V n)), (isolatedEdgeCard (G \ H' n) : ℝ)
              ∂G(Fin (V n), p n) := by
      calc ∫ G : SimpleGraph (Fin (V n)), ((G \ H' n).dominationNumber : ℝ) ∂G(Fin (V n), p n)
          ≤ ∫ G : SimpleGraph (Fin (V n)),
              ((V n : ℝ) - (isolatedEdgeCard (G \ H' n) : ℝ)) ∂G(Fin (V n), p n) :=
            integral_mono Integrable.of_finite Integrable.of_finite hpt_le
        _ = (V n : ℝ) -
              ∫ G : SimpleGraph (Fin (V n)), (isolatedEdgeCard (G \ H' n) : ℝ)
                ∂G(Fin (V n), p n) := by
            rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const,
              probReal_univ, one_smul]
    have hcoeff_gap : 1 - ((lam / 2) * Real.exp (-2 * lam)) * (1 - η) ≤
        sparseUpperCoeffRepaired lam * (1 + ε) := by
      have hη_le : η ≤ ε / 2 := min_le_left _ _
      have ha_pos : 0 < (lam / 2) * Real.exp (-2 * lam) := by positivity
      have ha_le_b : (lam / 2) * Real.exp (-2 * lam) ≤ sparseUpperCoeffRepaired lam := by
        linarith
      rw [hb_eq]
      nlinarith
    rw [div_le_iff₀ hVn_pos]
    have hgap_V : (1 - ((lam / 2) * Real.exp (-2 * lam)) * (1 - η)) * (V n : ℝ) ≤
        sparseUpperCoeffRepaired lam * (1 + ε) * (V n : ℝ) :=
      mul_le_mul_of_nonneg_right hcoeff_gap hVn_pos.le
    linarith
  · push Not at hlam1
    have hb_eq : sparseUpperCoeffRepaired lam = (Real.log lam + 1) / lam :=
      ite_eq_right (not_le.mpr hlam1)
    have hV_real : Filter.Tendsto (fun n : ℕ ↦ (V n : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp hV
    have hp_zero : Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ)) Filter.atTop (nhds 0) := by
      have hdiv := hVp.div_atTop hV_real
      refine hdiv.congr' ?_
      filter_upwards [hV.eventually_ge_atTop 1] with n hn
      have hVn_pos : (0 : ℝ) < (V n : ℝ) := by positivity
      field_simp [hVn_pos.ne']
    have hlamB_lim := tendsto_mul_abs_log_one_sub hV hVp
    have hu_div_lim : Filter.Tendsto (fun n : ℕ ↦ uFun (V n) (p n) (p n) / (V n : ℝ))
        Filter.atTop (nhds (Real.log lam / lam)) := by
      have hlog_Vp : Filter.Tendsto (fun n : ℕ ↦ Real.log ((V n : ℝ) * (p n : ℝ)))
          Filter.atTop (nhds (Real.log lam)) :=
        (Real.continuousAt_log hlam.ne').tendsto.comp hVp
      have hdiv := hlog_Vp.div hlamB_lim hlam.ne'
      refine hdiv.congr' ?_
      filter_upwards [hV.eventually_ge_atTop 1] with n hn
      have hVn_pos : (0 : ℝ) < (V n : ℝ) := by positivity
      simp only [Pi.div_apply, uFun_def]
      field_simp [hVn_pos.ne']
    have hub_lim : Filter.Tendsto
        (fun n : ℕ ↦
          (uFun (V n) (p n) (p n) + 1 + ((H' n).maxDegree : ℝ)) / (V n : ℝ) +
            1 / ((V n : ℝ) * (p n : ℝ)))
        Filter.atTop (nhds (sparseUpperCoeffRepaired lam)) := by
      have h_one_div : Filter.Tendsto (fun n : ℕ ↦ 1 / (V n : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hV_real
      have h_inv_Vp : Filter.Tendsto (fun n : ℕ ↦ 1 / ((V n : ℝ) * (p n : ℝ)))
          Filter.atTop (nhds (1 / lam)) :=
        tendsto_const_nhds.div hVp hlam.ne'
      have hsum := ((hu_div_lim.add h_one_div).add hΔ).add h_inv_Vp
      have heq : Real.log lam / lam + 0 + 0 + 1 / lam = sparseUpperCoeffRepaired lam := by
        rw [hb_eq]
        ring
      rw [heq] at hsum
      refine hsum.congr' (Eventually.of_forall fun n ↦ ?_)
      ring
    have hlog_lt_lam : Real.log lam < lam := by
      linarith [Real.log_le_sub_one_of_pos hlam]
    have h_k_div_lim : Filter.Tendsto
        (fun n : ℕ ↦ (uFun (V n) (p n) (p n) + 1 + ((H' n).maxDegree : ℝ)) / (V n : ℝ))
        Filter.atTop (nhds (Real.log lam / lam)) := by
      have h_one_div : Filter.Tendsto (fun n : ℕ ↦ 1 / (V n : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hV_real
      have hsum := (hu_div_lim.add h_one_div).add hΔ
      simpa [add_div] using hsum
    filter_upwards [hV.eventually_ge_atTop 1,
      hVp.eventually (lt_mem_nhds hlam1),
      hp_zero.eventually (gt_mem_nhds zero_lt_one),
      h_k_div_lim.eventually (gt_mem_nhds ((div_lt_one hlam).mpr hlog_lt_lam)),
      hub_lim.eventually (gt_mem_nhds (by nlinarith :
        sparseUpperCoeffRepaired lam < sparseUpperCoeffRepaired lam * (1 + ε)))] with
      n hVn hVp_gt1 hp_lt1 hk_lt1 hub_lt
    have hVn_pos : (0 : ℝ) < (V n : ℝ) := by positivity
    have hVp_pos : 0 < (V n : ℝ) * (p n : ℝ) := by linarith
    have hp_pos : 0 < (p n : ℝ) := pos_of_mul_pos_right hVp_pos hVn_pos.le
    have hu_nn : 0 ≤ uFun (V n) (p n) (p n) := uFun_nonneg hVp_gt1.le
    let k : ℕ := ⌈uFun (V n) (p n) (p n)⌉₊ + (H' n).maxDegree
    have hk_le_V : k ≤ V n := by
      have hceil : (⌈uFun (V n) (p n) (p n)⌉₊ : ℝ) < uFun (V n) (p n) (p n) + 1 :=
        Nat.ceil_lt_add_one hu_nn
      have h1 : (k : ℝ) ≤ (V n : ℝ) := by
        dsimp only [k]
        push_cast
        linarith [(div_lt_one hVn_pos).mp hk_lt1]
      exact_mod_cast h1
    obtain ⟨D, _, hD_card⟩ :=
      Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin (V n))))
        (by simpa using hk_le_V)
    classical
    let badSet : SimpleGraph (Fin (V n)) → Finset (Fin (V n)) := fun G ↦
      (Finset.univ \ D).filter fun v ↦ ∀ u ∈ D, ¬ (G \ H' n).Adj u v
    have hdom_le_bad : ∀ G : SimpleGraph (Fin (V n)),
        ((G \ H' n).dominationNumber : ℝ) ≤ (k : ℝ) + ((badSet G).card : ℝ) := by
      intro G
      have hdom :
          (G \ H' n).IsDominatingSet ((D ∪ badSet G : Finset (Fin (V n))) : Set (Fin (V n))) := by
        intro v hv
        rw [Finset.mem_coe, Finset.mem_union, not_or] at hv
        have hv_mem : v ∈ Finset.univ \ D := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv.1⟩
        have hnot_bad : ¬ (∀ u ∈ D, ¬ (G \ H' n).Adj u v) := fun hall ↦
          hv.2 (Finset.mem_filter.mpr ⟨hv_mem, hall⟩)
        push Not at hnot_bad
        obtain ⟨u, huD, hadj⟩ := hnot_bad
        exact ⟨u, Finset.mem_coe.mpr (Finset.mem_union_left _ huD),
          ((G \ H' n).adj_comm u v).mp hadj⟩
      have hcard : (G \ H' n).dominationNumber ≤ k + (badSet G).card :=
        ((G \ H' n).dominationNumber_le_of_isDominatingSet hdom).trans
          ((Finset.card_union_le D (badSet G)).trans (by rw [hD_card]))
      exact_mod_cast hcard
    have hv_prob : ∀ v ∈ Finset.univ \ D,
        (G(Fin (V n), p n)).real {G : SimpleGraph (Fin (V n)) | v ∈ badSet G} ≤
          1 / ((V n : ℝ) * (p n : ℝ)) := by
      intro v hv
      have hv_notD : v ∉ D := (Finset.mem_sdiff.mp hv).2
      let Av : Finset (Fin (V n)) := D.filter fun u ↦ ¬ (H' n).Adj u v
      let Hv : SimpleGraph (Fin (V n)) :=
        SimpleGraph.fromEdgeSet (Av.image (fun u ↦ s(u, v)) : Set (Sym2 (Fin (V n))))
      have hsub : {G : SimpleGraph (Fin (V n)) | v ∈ badSet G} ⊆
          {G : SimpleGraph (Fin (V n)) | Disjoint Hv G} := by
        intro G hG
        rw [Set.mem_ofPred_eq, Finset.mem_filter] at hG
        rw [Set.mem_ofPred_eq, disjoint_iff, ← SimpleGraph.edgeSet_inj,
          SimpleGraph.edgeSet_inf, SimpleGraph.edgeSet_bot]
        ext e
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and,
          SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe, Finset.mem_image,
          Av, Finset.mem_filter, Hv]
        rintro ⟨⟨u, ⟨huD, hnotH⟩, rfl⟩, _⟩ hadjG
        rw [SimpleGraph.mem_edgeSet] at hadjG
        exact hG.2 u huD ((SimpleGraph.sdiff_adj G (H' n) u v).mpr ⟨hadjG, hnotH⟩)
      have hHv_card : Hv.edgeSet.ncard = Av.card := by
        have hdisjDiag :
            Disjoint (Av.image (fun u ↦ s(u, v)) : Set (Sym2 (Fin (V n)))) Sym2.diagSet := by
          rw [Set.disjoint_left]
          intro e he
          rw [Finset.mem_coe, Finset.mem_image] at he
          rcases he with ⟨u, hu, rfl⟩
          have huD : u ∈ D := (Finset.mem_filter.mp hu).1
          simp [ne_of_mem_of_not_mem huD hv_notD]
        have hinj : Set.InjOn (fun u : Fin (V n) ↦ s(u, v)) (Av : Set (Fin (V n))) := by
          intro u₁ hu₁ u₂ hu₂ heq
          have hu₁D : u₁ ∈ D := (Finset.mem_filter.mp (Finset.mem_coe.mp hu₁)).1
          rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · rfl
          · exact absurd hu₁D hv_notD
        rw [SimpleGraph.edgeSet_fromEdgeSet, hdisjDiag.sdiff_eq_left,
          Set.ncard_coe_finset, Finset.card_image_of_injOn hinj]
      have hAv_ge : uFun (V n) (p n) (p n) ≤ (Av.card : ℝ) := by
        have hnat : k - (H' n).maxDegree ≤ Av.card := by
          simpa [Av, hD_card] using not_adj_sdiff_count_ge_of_maxDegree (H' n) D v
        have hceil_le : ⌈uFun (V n) (p n) (p n)⌉₊ ≤ Av.card := by
          dsimp only [k] at hnat
          omega
        exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil_le)
      have h1p_pos : 0 < 1 - (p n : ℝ) := sub_pos.mpr hp_lt1
      calc (G(Fin (V n), p n)).real {G : SimpleGraph (Fin (V n)) | v ∈ badSet G}
          ≤ (G(Fin (V n), p n)).real {G : SimpleGraph (Fin (V n)) | Disjoint Hv G} :=
            measureReal_mono hsub
        _ = (1 - (p n : ℝ)) ^ Hv.edgeSet.ncard :=
            SimpleGraph.binomialRandom_real_disjoint (p n) (Set.toFinite _)
        _ = (1 - (p n : ℝ)) ^ (Av.card : ℝ) := by rw [hHv_card, Real.rpow_natCast]
        _ ≤ (1 - (p n : ℝ)) ^ (1 * uFun (V n) (p n) (p n)) := by
            rw [one_mul]
            exact Real.rpow_le_rpow_of_exponent_ge h1p_pos (sub_le_self _ (p n).2.1) hAv_ge
        _ = ((V n : ℝ) * (p n : ℝ)) ^ (-1 : ℝ) :=
            one_sub_rpow_mul_uFun zero_lt_one hVp_gt1.le hp_pos hp_lt1
        _ = 1 / ((V n : ℝ) * (p n : ℝ)) := by rw [Real.rpow_neg_one, one_div]
    have hexp_bad :
        ∫ G : SimpleGraph (Fin (V n)), ((badSet G).card : ℝ) ∂G(Fin (V n), p n) ≤
          (V n : ℝ) * (1 / ((V n : ℝ) * (p n : ℝ))) := by
      have hsum_fn : (fun G : SimpleGraph (Fin (V n)) ↦ ((badSet G).card : ℝ)) =
          fun G ↦ ∑ v ∈ Finset.univ \ D,
            Set.indicator {G' : SimpleGraph (Fin (V n)) | v ∈ badSet G'} 1 G := by
        ext G
        simp only [badSet, Finset.card_filter, Nat.cast_sum, Set.indicator_apply, Pi.one_apply,
          Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hvD : v ∉ D := (Finset.mem_sdiff.mp hv).2
        by_cases h : ∀ u ∈ D, ¬ (G \ H' n).Adj u v <;> simp [hvD]
      rw [hsum_fn, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
      have hterm : ∀ v ∈ Finset.univ \ D,
          (∫ G, Set.indicator {G' : SimpleGraph (Fin (V n)) | v ∈ badSet G'} 1 G
            ∂G(Fin (V n), p n)) ≤ 1 / ((V n : ℝ) * (p n : ℝ)) := fun v hv ↦ by
        rw [integral_indicator_one (Set.toFinite _).measurableSet]
        exact hv_prob v hv
      calc ∑ v ∈ Finset.univ \ D,
            ∫ G, Set.indicator {G' : SimpleGraph (Fin (V n)) | v ∈ badSet G'} 1 G
              ∂G(Fin (V n), p n)
          ≤ ∑ _v ∈ Finset.univ \ D, 1 / ((V n : ℝ) * (p n : ℝ)) := Finset.sum_le_sum hterm
        _ = ((Finset.univ \ D).card : ℝ) * (1 / ((V n : ℝ) * (p n : ℝ))) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (V n : ℝ) * (1 / ((V n : ℝ) * (p n : ℝ))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hcard_le : (Finset.univ \ D).card ≤ V n :=
              (Finset.card_le_card Finset.sdiff_subset).trans_eq (by simp)
            exact_mod_cast hcard_le
    have hint_le :
        ∫ G : SimpleGraph (Fin (V n)), ((G \ H' n).dominationNumber : ℝ) ∂G(Fin (V n), p n) ≤
          (k : ℝ) + (V n : ℝ) * (1 / ((V n : ℝ) * (p n : ℝ))) := by
      calc ∫ G : SimpleGraph (Fin (V n)), ((G \ H' n).dominationNumber : ℝ) ∂G(Fin (V n), p n)
          ≤ ∫ G : SimpleGraph (Fin (V n)), ((k : ℝ) + ((badSet G).card : ℝ)) ∂G(Fin (V n), p n) :=
            integral_mono Integrable.of_finite Integrable.of_finite hdom_le_bad
        _ = (k : ℝ) + ∫ G : SimpleGraph (Fin (V n)), ((badSet G).card : ℝ) ∂G(Fin (V n), p n) := by
            rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const,
              probReal_univ, one_smul]
        _ ≤ (k : ℝ) + (V n : ℝ) * (1 / ((V n : ℝ) * (p n : ℝ))) := by linarith
    have hk_le_real : (k : ℝ) ≤ uFun (V n) (p n) (p n) + 1 + ((H' n).maxDegree : ℝ) := by
      have hceil : (⌈uFun (V n) (p n) (p n)⌉₊ : ℝ) < uFun (V n) (p n) (p n) + 1 :=
        Nat.ceil_lt_add_one hu_nn
      dsimp only [k]
      push_cast
      linarith
    calc (∫ G : SimpleGraph (Fin (V n)), ((G \ H' n).dominationNumber : ℝ) ∂G(Fin (V n), p n)) /
            (V n : ℝ)
        ≤ ((k : ℝ) + (V n : ℝ) * (1 / ((V n : ℝ) * (p n : ℝ)))) / (V n : ℝ) :=
          div_le_div_of_nonneg_right hint_le hVn_pos.le
      _ ≤ (uFun (V n) (p n) (p n) + 1 + ((H' n).maxDegree : ℝ)) / (V n : ℝ) +
            1 / ((V n : ℝ) * (p n : ℝ)) := by
          rw [add_div, mul_div_cancel_left₀ _ hVn_pos.ne']
          gcongr
      _ ≤ sparseUpperCoeffRepaired lam * (1 + ε) := hub_lt.le

private lemma theorem2b_expectation_and_variance_with_bound :
    ∃ lam₀ : ℝ, (2 : ℝ) ^ (25 : ℕ) ≤ lam₀ ∧
      ∀ {lam : ℝ}, 0 < lam → ∀ {p : ℕ → unitInterval}
        {H : ∀ n : ℕ, SimpleGraph (Fin n)} [∀ n, DecidableRel (H n).Adj],
        Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) Filter.atTop (nhds lam) →
        Filter.Tendsto (fun n : ℕ ↦ ((H n).maxDegree : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) →
        ∀ {ε : ℝ}, 0 < ε →
          (∀ᶠ n : ℕ in Filter.atTop,
            sparseLowerCoeff lam₀ lam * (1 - ε) ≤
              (∫ G : SimpleGraph (Fin n), ((G \ H n).dominationNumber : ℝ) ∂G(Fin n, p n)) /
                (n : ℝ)) ∧
          (∀ᶠ n : ℕ in Filter.atTop,
            (∫ G : SimpleGraph (Fin n), ((G \ H n).dominationNumber : ℝ) ∂G(Fin n, p n)) /
                (n : ℝ) ≤
              sparseUpperCoeffRepaired lam * (1 + ε)) ∧
          (∀ᶠ n : ℕ in Filter.atTop,
            ProbabilityTheory.variance
                (fun G : SimpleGraph (Fin n) ↦ ((G \ H n).dominationNumber : ℝ)) G(Fin n, p n) ≤
              (2 * ((lam + 1) + (lam + 1) ^ 2)) * (n : ℝ)) := by
  obtain ⟨lam₀_1a, _, h1a⟩ := lemma1a_lower_deviation (θ := 3) (by norm_num)
  let lam₀ : ℝ := max lam₀_1a ((2 : ℝ) ^ (25 : ℕ))
  have hlam₀_pow : (2 : ℝ) ^ (25 : ℕ) ≤ lam₀ := le_max_right _ _
  refine ⟨lam₀, hlam₀_pow, fun {lam} hlam {p} {H} _ hnp hΔ {ε} hε ↦ ⟨?_, ?_, ?_⟩⟩
  · by_cases hlam_le : lam ≤ lam₀
    · have hcoeff_eq : sparseLowerCoeff lam₀ lam = (lam / 2) * Real.exp (-2 * lam) :=
        ite_eq_left hlam_le
      let ε₁ : ℝ := min ε (1 / 2)
      have hε₁0 : 0 < ε₁ := by positivity
      have hε₁1 : ε₁ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      have hiso := integral_isolatedEdgeCard_sdiff_lower_of_tendsto tendsto_id hlam hnp hΔ hε₁0 hε₁1
      filter_upwards [Filter.eventually_ge_atTop 1, hiso] with n hn hiso_n
      dsimp only [id_eq] at hiso_n
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hpt_le : ∀ G : SimpleGraph (Fin n),
          (isolatedEdgeCard (G \ H n) : ℝ) ≤ ((G \ H n).dominationNumber : ℝ) := fun G ↦ by
        classical
        rw [isolatedEdgeCard_eq_card]
        exact_mod_cast isolatedEdgeFinset_card_le_dominationNumber (G \ H n)
      have hint_le :
          ∫ G : SimpleGraph (Fin n), (isolatedEdgeCard (G \ H n) : ℝ) ∂G(Fin n, p n) ≤
            ∫ G : SimpleGraph (Fin n), ((G \ H n).dominationNumber : ℝ) ∂G(Fin n, p n) :=
        integral_mono Integrable.of_finite Integrable.of_finite hpt_le
      have hfac : 1 - ε ≤ 1 - ε₁ := by linarith [min_le_left ε (1 / 2)]
      have hmul_le :
          (lam / 2) * Real.exp (-2 * lam) * (1 - ε) * (n : ℝ) ≤
            (lam / 2) * Real.exp (-2 * lam) * (1 - ε₁) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac (by positivity)) hn_pos.le
      rw [le_div_iff₀ hn_pos, hcoeff_eq]
      linarith
    · push Not at hlam_le
      exact theorem2b_expectation_lower_large_lam hlam₀_pow hlam_le
        (fun n p H hn hp_lo hp_hi ↦ h1a n p H hn
          ((div_le_div_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg n)).trans hp_lo) hp_hi)
        hnp hε
  · exact theorem2b_expectation_upper_general tendsto_id hlam hnp hΔ hε
  · filter_upwards [hnp.eventually (Metric.ball_mem_nhds lam zero_lt_one)] with n hnp_ball
    have hnp_dist : |(n : ℝ) * (p n : ℝ) - lam| < 1 := by
      simpa [Real.dist_eq] using hnp_ball
    have hnp_nn : 0 ≤ (n : ℝ) * (p n : ℝ) := mul_nonneg (Nat.cast_nonneg n) (p n).2.1
    have hnp_ub : (n : ℝ) * (p n : ℝ) ≤ lam + 1 := by linarith [(abs_lt.mp hnp_dist).2]
    have hsq_le : ((n : ℝ) * (p n : ℝ)) ^ 2 ≤ (lam + 1) ^ 2 := by nlinarith
    have hvar := variance_dominationNumber_sdiff_le n (p n) (H n)
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    calc ProbabilityTheory.variance
            (fun G : SimpleGraph (Fin n) ↦ ((G \ H n).dominationNumber : ℝ)) G(Fin n, p n)
        ≤ 2 * (n : ℝ) * ((n : ℝ) * (p n : ℝ) + ((n : ℝ) * (p n : ℝ)) ^ 2) := hvar
      _ ≤ 2 * (n : ℝ) * ((lam + 1) + (lam + 1) ^ 2) := by
          gcongr
      _ = (2 * ((lam + 1) + (lam + 1) ^ 2)) * (n : ℝ) := by ring

/-- **Theorem 2(b) expectation and variance bounds ( (b), Eq. )**:
there exists an absolute constant `λ₀ > 0` such that whenever `n * p(n) → λ > 0` and
`H(n).maxDegree / n → 0`, for every `ε > 0`, the normalized expectation `𝔼[γ(G \ H(n))] / n`
lies eventually between `sparseLowerCoeff lam₀ lam * (1 - ε)` and
`sparseUpperCoeffRepaired lam * (1 + ε)`, and
`Var[γ(G \ H(n))] ≤ 2 * ((λ + 1) + (λ + 1) ^ 2) * n` eventually. -/
theorem theorem2b_expectation_and_variance :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧
      ∀ {lam : ℝ}, 0 < lam → ∀ {p : ℕ → unitInterval}
        {H : ∀ n : ℕ, SimpleGraph (Fin n)} [∀ n, DecidableRel (H n).Adj],
        Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) Filter.atTop (nhds lam) →
        Filter.Tendsto (fun n : ℕ ↦ ((H n).maxDegree : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) →
        ∀ {ε : ℝ}, 0 < ε →
          (∀ᶠ n : ℕ in Filter.atTop,
            sparseLowerCoeff lam₀ lam * (1 - ε) ≤
              (∫ G : SimpleGraph (Fin n), ((G \ H n).dominationNumber : ℝ) ∂G(Fin n, p n)) /
                (n : ℝ)) ∧
          (∀ᶠ n : ℕ in Filter.atTop,
            (∫ G : SimpleGraph (Fin n), ((G \ H n).dominationNumber : ℝ) ∂G(Fin n, p n)) /
                (n : ℝ) ≤
              sparseUpperCoeffRepaired lam * (1 + ε)) ∧
          (∀ᶠ n : ℕ in Filter.atTop,
            ProbabilityTheory.variance
                (fun G : SimpleGraph (Fin n) ↦ ((G \ H n).dominationNumber : ℝ)) G(Fin n, p n) ≤
              (2 * ((lam + 1) + (lam + 1) ^ 2)) * (n : ℝ)) := by
  obtain ⟨lam₀, hlam₀_pow, h2b⟩ := theorem2b_expectation_and_variance_with_bound
  exact ⟨lam₀, lt_of_lt_of_le (by positivity) hlam₀_pow, h2b⟩

end ExpectationAndVariance

/-! ### 4. Convergence in probability (, `theorem2b_repaired`) -/

section Concentration2b

private lemma theorem2b_upper_tail_general {V : ℕ → ℕ} {lam : ℝ}
    (hV : Filter.Tendsto V Filter.atTop Filter.atTop) (hlam : 0 < lam)
    {p : ℕ → unitInterval}
    {H' : ∀ n : ℕ, SimpleGraph (Fin (V n))} [∀ n, DecidableRel (H' n).Adj]
    (hVp : Filter.Tendsto (fun n : ℕ ↦ (V n : ℝ) * (p n : ℝ)) Filter.atTop (nhds lam))
    (hΔ : Filter.Tendsto (fun n : ℕ ↦ ((H' n).maxDegree : ℝ) / (V n : ℝ)) Filter.atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n : ℕ ↦
      (G(Fin (V n), p n)).real {G : SimpleGraph (Fin (V n)) |
        sparseUpperCoeffRepaired lam * (1 + ε) <
          ((G \ H' n).dominationNumber : ℝ) / (V n : ℝ)})
      Filter.atTop (nhds 0) := by
  have hb_pos : 0 < sparseUpperCoeffRepaired lam := sparseUpperCoeffRepaired_pos hlam
  have hV_real : Filter.Tendsto (fun n : ℕ ↦ (V n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hV
  let C_var : ℝ := 2 * ((lam + 1) + (lam + 1) ^ 2)
  have hC_var : 0 < C_var := by dsimp only [C_var]; positivity
  let t : ℝ := sparseUpperCoeffRepaired lam * (ε / 2)
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  have hexp_up := theorem2b_expectation_upper_general hV hlam hVp hΔ (half_pos hε)
  have hbound_ev : ∀ᶠ n : ℕ in Filter.atTop,
      (G(Fin (V n), p n)).real {G : SimpleGraph (Fin (V n)) |
        sparseUpperCoeffRepaired lam * (1 + ε) <
          ((G \ H' n).dominationNumber : ℝ) / (V n : ℝ)} ≤
      (C_var / t ^ 2) / (V n : ℝ) := by
    filter_upwards [hV.eventually_ge_atTop 1, hexp_up,
      hVp.eventually (Metric.ball_mem_nhds lam zero_lt_one)] with n hVn hμ_up hVp_ball
    have hVn_pos : (0 : ℝ) < (V n : ℝ) := by positivity
    have hVp_dist : |(V n : ℝ) * (p n : ℝ) - lam| < 1 := by
      simpa [Real.dist_eq] using hVp_ball
    have hVp_nn : 0 ≤ (V n : ℝ) * (p n : ℝ) := mul_nonneg hVn_pos.le (p n).2.1
    have hVp_ub : (V n : ℝ) * (p n : ℝ) ≤ lam + 1 := by linarith [(abs_lt.mp hVp_dist).2]
    let Z : SimpleGraph (Fin (V n)) → ℝ := fun G ↦ ((G \ H' n).dominationNumber : ℝ)
    set μZ : ℝ := ∫ G, Z G ∂G(Fin (V n), p n)
    have hvar_le : ProbabilityTheory.variance Z G(Fin (V n), p n) ≤ C_var * (V n : ℝ) := by
      have h1 := variance_dominationNumber_sdiff_le (V n) (p n) (H' n)
      have hsq : ((V n : ℝ) * (p n : ℝ)) ^ 2 ≤ (lam + 1) ^ 2 := by nlinarith
      dsimp only [Z, C_var]
      calc ProbabilityTheory.variance
              (fun G : SimpleGraph (Fin (V n)) ↦ ((G \ H' n).dominationNumber : ℝ))
              G(Fin (V n), p n)
          ≤ 2 * (V n : ℝ) * ((V n : ℝ) * (p n : ℝ) + ((V n : ℝ) * (p n : ℝ)) ^ 2) := h1
        _ ≤ 2 * (V n : ℝ) * ((lam + 1) + (lam + 1) ^ 2) := by gcongr
        _ = (2 * ((lam + 1) + (lam + 1) ^ 2)) * (V n : ℝ) := by ring
    have hsub :
        {G : SimpleGraph (Fin (V n)) |
          sparseUpperCoeffRepaired lam * (1 + ε) < ((G \ H' n).dominationNumber : ℝ) / (V n : ℝ)} ⊆
        {G : SimpleGraph (Fin (V n)) | t * (V n : ℝ) ≤ |Z G - μZ|} := by
      intro G hG
      rw [Set.mem_ofPred_eq] at hG ⊢
      have h1 : sparseUpperCoeffRepaired lam * (1 + ε) * (V n : ℝ) < Z G :=
        (lt_div_iff₀ hVn_pos).mp hG
      have h2 : μZ ≤ sparseUpperCoeffRepaired lam * (1 + ε / 2) * (V n : ℝ) :=
        (div_le_iff₀ hVn_pos).mp hμ_up
      have hdiff : t * (V n : ℝ) ≤ Z G - μZ := by
        dsimp only [t]
        nlinarith
      exact hdiff.trans (le_abs_self _)
    have hZ_memLp : MemLp Z 2 G(Fin (V n), p n) := by
      refine MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable (V n : ℝ)
        (.of_forall fun G ↦ ?_)
      have hle : (G \ H' n).dominationNumber ≤ V n :=
        (G \ H' n).dominationNumber_le_card.trans_eq (Fintype.card_fin (V n))
      dsimp only [Z]
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast hle
    have hcheb := measureReal_abs_sub_integral_ge_le_variance_div_sq
      (P := G(Fin (V n), p n)) (Z := Z) hZ_memLp (mul_pos ht_pos hVn_pos)
    calc (G(Fin (V n), p n)).real {G : SimpleGraph (Fin (V n)) |
          sparseUpperCoeffRepaired lam * (1 + ε) < ((G \ H' n).dominationNumber : ℝ) / (V n : ℝ)}
        ≤ (G(Fin (V n), p n)).real {G : SimpleGraph (Fin (V n)) | t * (V n : ℝ) ≤ |Z G - μZ|} :=
          measureReal_mono hsub
      _ ≤ ProbabilityTheory.variance Z G(Fin (V n), p n) / (t * (V n : ℝ)) ^ 2 := hcheb
      _ ≤ (C_var * (V n : ℝ)) / (t * (V n : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_right hvar_le (by positivity)
      _ = (C_var / t ^ 2) / (V n : ℝ) := by field_simp [ht_pos.ne', hVn_pos.ne']
  have hlim_zero : Filter.Tendsto (fun n : ℕ ↦ (C_var / t ^ 2) / (V n : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hV_real
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_zero
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound_ev

/-- **Sharp repaired Theorem 2(b) ( (b), Eq. )**: there exists
an absolute constant `λ₀ > 0` such that whenever `n * p(n) → λ > 0` and either
`H(n).maxDegree / n → 0` or `H(n).edgeFinset.card / n ^ 2 → 0`, for every `ε > 0`, the event
`sparseLowerCoeff lam₀ lam * (1 - ε) ≤ γ(G) / n ≤ γ(G \ H(n)) / n` and
`γ(G \ H(n)) / n ≤ sparseUpperCoeffRepaired lam * (1 + ε)` holds with probability tending to `1`
as `n → ∞`. -/
theorem theorem2b_repaired :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧
      ∀ {lam : ℝ}, 0 < lam → ∀ {p : ℕ → unitInterval}
        {H : ∀ n : ℕ, SimpleGraph (Fin n)} [∀ n, DecidableRel (H n).Adj],
        Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) Filter.atTop (nhds lam) →
        (Filter.Tendsto (fun n : ℕ ↦ ((H n).maxDegree : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) ∨
          Filter.Tendsto (fun n : ℕ ↦ ((H n).edgeFinset.card : ℝ) / (n : ℝ) ^ 2)
            Filter.atTop (nhds 0)) →
        ∀ {ε : ℝ}, 0 < ε →
          Filter.Tendsto (fun n : ℕ ↦
            (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
              ¬ (sparseLowerCoeff lam₀ lam * (1 - ε) ≤ (G.dominationNumber : ℝ) / (n : ℝ) ∧
                (G.dominationNumber : ℝ) / (n : ℝ) ≤ ((G \ H n).dominationNumber : ℝ) / (n : ℝ) ∧
                ((G \ H n).dominationNumber : ℝ) / (n : ℝ) ≤
                  sparseUpperCoeffRepaired lam * (1 + ε))})
            Filter.atTop (nhds 0) := by
  obtain ⟨lam₀, hlam₀_pow, h2b⟩ := theorem2b_expectation_and_variance_with_bound
  have hlam₀_pos : 0 < lam₀ := lt_of_lt_of_le (by positivity) hlam₀_pow
  refine ⟨lam₀, hlam₀_pos, fun {lam} hlam {p} {H} _ hnp hH {ε} hε ↦ ?_⟩
  let C_var : ℝ := 2 * ((lam + 1) + (lam + 1) ^ 2)
  have hC_var : 0 < C_var := by dsimp only [C_var]; positivity
  let Hbot : ∀ n : ℕ, SimpleGraph (Fin n) := fun _ ↦ ⊥
  have hΔ_bot : Filter.Tendsto (fun n : ℕ ↦ ((Hbot n).maxDegree : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0) := by
    have hzero : (fun n : ℕ ↦ ((Hbot n).maxDegree : ℝ) / (n : ℝ)) = fun _ ↦ 0 := funext fun n ↦ by
      simp [Hbot]
    rw [hzero]
    exact tendsto_const_nhds
  obtain ⟨hbot_lo, _, hbot_var⟩ := h2b hlam hnp hΔ_bot (half_pos hε)
  have ha_pos : 0 < sparseLowerCoeff lam₀ lam := sparseLowerCoeff_pos hlam₀_pow hlam
  let t₀ : ℝ := sparseLowerCoeff lam₀ lam * (ε / 2)
  have ht₀_pos : 0 < t₀ := by dsimp only [t₀]; positivity
  have hlower_tail : Filter.Tendsto (fun n : ℕ ↦
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
        (G.dominationNumber : ℝ) / (n : ℝ) < sparseLowerCoeff lam₀ lam * (1 - ε)})
      Filter.atTop (nhds 0) := by
    have hbound_ev : ∀ᶠ n : ℕ in Filter.atTop,
        (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
          (G.dominationNumber : ℝ) / (n : ℝ) < sparseLowerCoeff lam₀ lam * (1 - ε)} ≤
        (C_var / t₀ ^ 2) / (n : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 1, hbot_lo, hbot_var] with n hn hμ_lo hvar
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      let Z₀ : SimpleGraph (Fin n) → ℝ := fun G ↦ ((G \ Hbot n).dominationNumber : ℝ)
      set μ₀ : ℝ := ∫ G, Z₀ G ∂G(Fin n, p n)
      have hsub :
          {G : SimpleGraph (Fin n) |
            (G.dominationNumber : ℝ) / (n : ℝ) < sparseLowerCoeff lam₀ lam * (1 - ε)} ⊆
          {G : SimpleGraph (Fin n) | t₀ * (n : ℝ) ≤ |Z₀ G - μ₀|} := by
        intro G hG
        rw [Set.mem_ofPred_eq] at hG ⊢
        have hZ_eq : Z₀ G = (G.dominationNumber : ℝ) := by simp [Z₀, Hbot]
        have h1 : (G.dominationNumber : ℝ) < sparseLowerCoeff lam₀ lam * (1 - ε) * (n : ℝ) :=
          (div_lt_iff₀ hn_pos).mp hG
        have h2 : sparseLowerCoeff lam₀ lam * (1 - ε / 2) * (n : ℝ) ≤ μ₀ :=
          (le_div_iff₀ hn_pos).mp hμ_lo
        have hdiff : t₀ * (n : ℝ) ≤ μ₀ - Z₀ G := by
          dsimp only [t₀]
          nlinarith
        linarith [neg_le_abs (Z₀ G - μ₀)]
      have hZ₀_memLp : MemLp Z₀ 2 G(Fin n, p n) := by
        refine MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable (n : ℝ)
          (.of_forall fun G ↦ ?_)
        have hle : (G \ Hbot n).dominationNumber ≤ n :=
          (G \ Hbot n).dominationNumber_le_card.trans_eq (Fintype.card_fin n)
        dsimp only [Z₀]
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast hle
      have hcheb := measureReal_abs_sub_integral_ge_le_variance_div_sq
        (P := G(Fin n, p n)) (Z := Z₀) hZ₀_memLp (mul_pos ht₀_pos hn_pos)
      calc (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
            (G.dominationNumber : ℝ) / (n : ℝ) < sparseLowerCoeff lam₀ lam * (1 - ε)}
          ≤ (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | t₀ * (n : ℝ) ≤ |Z₀ G - μ₀|} :=
            measureReal_mono hsub
        _ ≤ ProbabilityTheory.variance Z₀ G(Fin n, p n) / (t₀ * (n : ℝ)) ^ 2 := hcheb
        _ ≤ (C_var * (n : ℝ)) / (t₀ * (n : ℝ)) ^ 2 :=
            div_le_div_of_nonneg_right hvar (by positivity)
        _ = (C_var / t₀ ^ 2) / (n : ℝ) := by field_simp [ht₀_pos.ne', hn_pos.ne']
    have hlim_zero : Filter.Tendsto (fun n : ℕ ↦ (C_var / t₀ ^ 2) / (n : ℝ))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_zero
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound_ev
  have hupper_tail : Filter.Tendsto (fun n : ℕ ↦
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
        sparseUpperCoeffRepaired lam * (1 + ε) <
          ((G \ H n).dominationNumber : ℝ) / (n : ℝ)})
      Filter.atTop (nhds 0) := by
    rcases hH with hΔ | hm
    · exact theorem2b_upper_tail_general tendsto_id hlam hnp hΔ hε
    · let r : ℕ → ℝ := fun n ↦ ((H n).edgeFinset.card : ℝ) / (n : ℝ) ^ 2
      let δ : ℕ → ℝ := fun n ↦ max (Real.sqrt (r n)) (1 / (n : ℝ))
      have hr_nn : ∀ n : ℕ, 0 ≤ r n := fun n ↦ by dsimp only [r]; positivity
      have hδ_pos : ∀ n : ℕ, 1 ≤ n → 0 < δ n := fun n hn ↦ by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        exact lt_of_lt_of_le (by positivity) (le_max_right _ _)
      have hsqrt_zero : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (r n)) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto ((fun x : ℝ ↦ Real.sqrt x) ∘ r) Filter.atTop (nhds 0) := by
          simpa using (Real.continuous_sqrt.tendsto 0).comp hm
        exact h1
      have hδ_zero : Filter.Tendsto δ Filter.atTop (nhds 0) := by
        have h2 : Filter.Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        simpa [δ] using hsqrt_zero.max h2
      let Q : ∀ n : ℕ, Finset (Fin n) := fun n ↦
        Finset.univ.filter fun v : Fin n ↦ ((H n).degree v : ℝ) ≤ δ n * (n : ℝ)
      have hcompl_div_zero : Filter.Tendsto
          (fun n : ℕ ↦ ((Finset.univ \ Q n).card : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
        have hub : Filter.Tendsto (fun n : ℕ ↦ 2 * Real.sqrt (r n)) Filter.atTop (nhds 0) := by
          simpa using hsqrt_zero.const_mul 2
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
          (Eventually.of_forall fun _ ↦ by positivity) ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hδn : 0 < δ n := hδ_pos n hn
        have hcompl_eq : Finset.univ \ Q n =
            Finset.univ.filter fun v : Fin n ↦ δ n * (n : ℝ) < ((H n).degree v : ℝ) := by
          ext v; simp [Q]
        have hmarkov := card_filter_degree_gt_mul_le_two_mul_edgeFinset (H n)
          (mul_pos hδn hn_pos)
        rw [← hcompl_eq] at hmarkov
        have hdiv_le : ((Finset.univ \ Q n).card : ℝ) / (n : ℝ) ≤ 2 * r n / δ n := by
          calc ((Finset.univ \ Q n).card : ℝ) / (n : ℝ)
              ≤ (2 * ((H n).edgeFinset.card : ℝ) / (δ n * (n : ℝ))) / (n : ℝ) :=
                div_le_div_of_nonneg_right hmarkov hn_pos.le
            _ = 2 * r n / δ n := by dsimp only [r]; field_simp [hn_pos.ne', hδn.ne']
        have hr_le : r n ≤ Real.sqrt (r n) * δ n := by
          calc r n = Real.sqrt (r n) * Real.sqrt (r n) := (Real.mul_self_sqrt (hr_nn n)).symm
            _ ≤ Real.sqrt (r n) * δ n :=
                mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.sqrt_nonneg _)
        have hquot_le : 2 * r n / δ n ≤ 2 * Real.sqrt (r n) := by
          rw [div_le_iff₀ hδn]
          linarith
        exact hdiv_le.trans hquot_le
      let V : ℕ → ℕ := fun n ↦ (Q n).card
      have hV_div_one : Filter.Tendsto (fun n : ℕ ↦ (V n : ℝ) / (n : ℝ)) Filter.atTop (nhds 1) := by
        have hsub_one := tendsto_const_nhds (x := (1 : ℝ)).sub hcompl_div_zero
        simp only [sub_zero] at hsub_one
        refine hsub_one.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hcard_sum : (Q n).card + (Finset.univ \ Q n).card = n := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin]
          exact Nat.add_sub_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
        have hcast : (V n : ℝ) + ((Finset.univ \ Q n).card : ℝ) = (n : ℝ) := by
          dsimp only [V]
          exact_mod_cast hcard_sum
        field_simp [hn_pos.ne']
        linarith
      have hV_atTop : Filter.Tendsto V Filter.atTop Filter.atTop := by
        rw [Filter.tendsto_atTop]
        intro B
        filter_upwards [Filter.eventually_ge_atTop (max (2 * B) 1),
          hV_div_one.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hnB hratio
        have hn_pos : (0 : ℝ) < (n : ℝ) := by
          have : 1 ≤ n := (le_max_right _ _).trans hnB
          positivity
        have h1 : (n : ℝ) / 2 ≤ (V n : ℝ) := by
          have := (lt_div_iff₀ hn_pos).mp hratio
          linarith
        have h2 : (B : ℝ) ≤ (V n : ℝ) := by
          have hn2B : 2 * B ≤ n := (le_max_left _ _).trans hnB
          have : (2 * B : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2B
          linarith
        exact_mod_cast h2
      have hVp_lim : Filter.Tendsto (fun n : ℕ ↦ (V n : ℝ) * (p n : ℝ))
          Filter.atTop (nhds lam) := by
        have hmul := hV_div_one.mul hnp
        rw [one_mul] at hmul
        refine hmul.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        field_simp [hn_pos.ne']
      let e : ∀ n : ℕ, Fin (V n) ≃ Q n := fun n ↦ (Finset.equivFin (Q n)).symm
      let H' : ∀ n : ℕ, SimpleGraph (Fin (V n)) := fun n ↦
        (H n).comap (Subtype.val ∘ e n)
      have hΔ' : Filter.Tendsto (fun n : ℕ ↦ ((H' n).maxDegree : ℝ) / (V n : ℝ))
          Filter.atTop (nhds 0) := by
        have hub : Filter.Tendsto (fun n : ℕ ↦ 2 * δ n) Filter.atTop (nhds 0) := by
          simpa using hδ_zero.const_mul 2
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
          (Eventually.of_forall fun _ ↦ by positivity) ?_
        filter_upwards [Filter.eventually_ge_atTop 1,
          hV_div_one.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn hratio
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hVn_pos : (0 : ℝ) < (V n : ℝ) := by
          have : (n : ℝ) / 2 < (V n : ℝ) := by linarith [(lt_div_iff₀ hn_pos).mp hratio]
          linarith
        have hdeg_le : ((H' n).maxDegree : ℝ) ≤ δ n * (n : ℝ) := by
          have hnat : (H' n).maxDegree ≤ ⌊δ n * (n : ℝ)⌋₊ := by
            refine (H' n).maxDegree_le_of_forall_degree_le _ fun i ↦ ?_
            have hinj : Function.Injective (Subtype.val ∘ e n : Fin (V n) → Fin n) :=
              Subtype.val_injective.comp (e n).injective
            have hcard_le : (H' n).degree i ≤ (H n).degree (e n i).1 := by
              rw [← (H' n).card_neighborFinset_eq_degree i,
                ← (H n).card_neighborFinset_eq_degree (e n i).1]
              refine Finset.card_le_card_of_injOn (Subtype.val ∘ e n) (fun j hj ↦ ?_) hinj.injOn
              rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hj ⊢
              exact hj
            have hmemQ : ((H n).degree (e n i).1 : ℝ) ≤ δ n * (n : ℝ) :=
              (Finset.mem_filter.mp (e n i).2).2
            exact Nat.le_floor ((Nat.cast_le.mpr hcard_le).trans hmemQ)
          exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le (by positivity))
        have hhalf : (n : ℝ) / 2 ≤ (V n : ℝ) := by linarith [(lt_div_iff₀ hn_pos).mp hratio]
        calc ((H' n).maxDegree : ℝ) / (V n : ℝ)
            ≤ (δ n * (n : ℝ)) / (V n : ℝ) := div_le_div_of_nonneg_right hdeg_le hVn_pos.le
          _ ≤ (δ n * (n : ℝ)) / ((n : ℝ) / 2) :=
              div_le_div_of_nonneg_left (mul_nonneg (hδ_pos n hn).le hn_pos.le)
                (by positivity) hhalf
          _ = 2 * δ n := by field_simp [hn_pos.ne']
      have hQ_tail := theorem2b_upper_tail_general hV_atTop hlam hVp_lim hΔ' (half_pos hε)
      have hb_pos : 0 < sparseUpperCoeffRepaired lam := sparseUpperCoeffRepaired_pos hlam
      have hle_ev : ∀ᶠ n : ℕ in Filter.atTop,
          (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
            sparseUpperCoeffRepaired lam * (1 + ε) <
              ((G \ H n).dominationNumber : ℝ) / (n : ℝ)} ≤
          (G(Fin (V n), p n)).real {G' : SimpleGraph (Fin (V n)) |
            sparseUpperCoeffRepaired lam * (1 + ε / 2) <
              ((G' \ H' n).dominationNumber : ℝ) / (V n : ℝ)} := by
        filter_upwards [Filter.eventually_ge_atTop 1,
          hcompl_div_zero.eventually (gt_mem_nhds (by positivity :
            (0 : ℝ) < sparseUpperCoeffRepaired lam * (ε / 2)))] with n hn hcompl_lt
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hVn_le_n : (V n : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (Finset.card_le_univ (Q n)).trans_eq (Fintype.card_fin n)
        have hsub :
            {G : SimpleGraph (Fin n) |
              sparseUpperCoeffRepaired lam * (1 + ε) <
                ((G \ H n).dominationNumber : ℝ) / (n : ℝ)} ⊆
            (SimpleGraph.comap (Subtype.val ∘ e n)) ⁻¹'
              {G' : SimpleGraph (Fin (V n)) |
                sparseUpperCoeffRepaired lam * (1 + ε / 2) <
                  ((G' \ H' n).dominationNumber : ℝ) / (V n : ℝ)} := by
          intro G hG
          change sparseUpperCoeffRepaired lam * (1 + ε) <
            ((G \ H n).dominationNumber : ℝ) / (n : ℝ) at hG
          change sparseUpperCoeffRepaired lam * (1 + ε / 2) <
            (((G.comap (Subtype.val ∘ e n)) \ H' n).dominationNumber : ℝ) / (V n : ℝ)
          have hdom_le := sdiff_dominationNumber_le_comap_add G (H n) (Q n) (e n)
          have hdom_cast : ((G \ H n).dominationNumber : ℝ) ≤
              (((G.comap (Subtype.val ∘ e n)) \ H' n).dominationNumber : ℝ) +
                ((Finset.univ \ Q n).card : ℝ) := by
            exact_mod_cast hdom_le
          have hdiv1 : sparseUpperCoeffRepaired lam * (1 + ε) <
              (((G.comap (Subtype.val ∘ e n)) \ H' n).dominationNumber : ℝ) / (n : ℝ) +
                ((Finset.univ \ Q n).card : ℝ) / (n : ℝ) := by
            calc sparseUpperCoeffRepaired lam * (1 + ε)
                < ((G \ H n).dominationNumber : ℝ) / (n : ℝ) := hG
              _ ≤ ((((G.comap (Subtype.val ∘ e n)) \ H' n).dominationNumber : ℝ) +
                    ((Finset.univ \ Q n).card : ℝ)) / (n : ℝ) :=
                  div_le_div_of_nonneg_right hdom_cast hn_pos.le
              _ = (((G.comap (Subtype.val ∘ e n)) \ H' n).dominationNumber : ℝ) / (n : ℝ) +
                    ((Finset.univ \ Q n).card : ℝ) / (n : ℝ) := add_div _ _ _
          by_cases hVn0 : V n = 0
          · have hdom0 : ((G.comap (Subtype.val ∘ e n)) \ H' n).dominationNumber = 0 := by
              have hle := ((G.comap (Subtype.val ∘ e n)) \ H' n).dominationNumber_le_card
              rw [Fintype.card_fin] at hle
              omega
            rw [hdom0, Nat.cast_zero, zero_div] at hdiv1
            nlinarith
          · have hVn_pos : (0 : ℝ) < (V n : ℝ) := by positivity
            have hdiv2 :
                (((G.comap (Subtype.val ∘ e n)) \ H' n).dominationNumber : ℝ) / (n : ℝ) ≤
                  (((G.comap (Subtype.val ∘ e n)) \ H' n).dominationNumber : ℝ) / (V n : ℝ) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg _) hVn_pos hVn_le_n
            linarith
        have hinj : Function.Injective (Subtype.val ∘ e n : Fin (V n) → Fin n) :=
          Subtype.val_injective.comp (e n).injective
        have hmap := SimpleGraph.map_comap_binomialRandom hinj (p n)
        calc (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
              sparseUpperCoeffRepaired lam * (1 + ε) <
                ((G \ H n).dominationNumber : ℝ) / (n : ℝ)}
            ≤ (G(Fin n, p n)).real ((SimpleGraph.comap (Subtype.val ∘ e n)) ⁻¹'
                {G' : SimpleGraph (Fin (V n)) |
                  sparseUpperCoeffRepaired lam * (1 + ε / 2) <
                    ((G' \ H' n).dominationNumber : ℝ) / (V n : ℝ)}) :=
              measureReal_mono hsub
          _ = ((G(Fin n, p n)).map (SimpleGraph.comap (Subtype.val ∘ e n))).real
                {G' : SimpleGraph (Fin (V n)) |
                  sparseUpperCoeffRepaired lam * (1 + ε / 2) <
                    ((G' \ H' n).dominationNumber : ℝ) / (V n : ℝ)} := by
              rw [map_measureReal_apply (SimpleGraph.measurable_comap _)
                (Set.toFinite _).measurableSet]
          _ = (G(Fin (V n), p n)).real {G' : SimpleGraph (Fin (V n)) |
                sparseUpperCoeffRepaired lam * (1 + ε / 2) <
                  ((G' \ H' n).dominationNumber : ℝ) / (V n : ℝ)} := by
              rw [hmap]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hQ_tail
        (Eventually.of_forall fun _ ↦ measureReal_nonneg) hle_ev
  have hunion_ev : ∀ᶠ n : ℕ in Filter.atTop,
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
        ¬ (sparseLowerCoeff lam₀ lam * (1 - ε) ≤ (G.dominationNumber : ℝ) / (n : ℝ) ∧
          (G.dominationNumber : ℝ) / (n : ℝ) ≤ ((G \ H n).dominationNumber : ℝ) / (n : ℝ) ∧
          ((G \ H n).dominationNumber : ℝ) / (n : ℝ) ≤ sparseUpperCoeffRepaired lam * (1 + ε))} ≤
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
        (G.dominationNumber : ℝ) / (n : ℝ) < sparseLowerCoeff lam₀ lam * (1 - ε)} +
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
        sparseUpperCoeffRepaired lam * (1 + ε) <
          ((G \ H n).dominationNumber : ℝ) / (n : ℝ)} := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hsub :
        {G : SimpleGraph (Fin n) |
          ¬ (sparseLowerCoeff lam₀ lam * (1 - ε) ≤ (G.dominationNumber : ℝ) / (n : ℝ) ∧
            (G.dominationNumber : ℝ) / (n : ℝ) ≤ ((G \ H n).dominationNumber : ℝ) / (n : ℝ) ∧
            ((G \ H n).dominationNumber : ℝ) / (n : ℝ) ≤
              sparseUpperCoeffRepaired lam * (1 + ε))} ⊆
        {G : SimpleGraph (Fin n) |
          (G.dominationNumber : ℝ) / (n : ℝ) < sparseLowerCoeff lam₀ lam * (1 - ε)} ∪
        {G : SimpleGraph (Fin n) |
          sparseUpperCoeffRepaired lam * (1 + ε) <
            ((G \ H n).dominationNumber : ℝ) / (n : ℝ)} := by
      intro G hG
      change ¬ (sparseLowerCoeff lam₀ lam * (1 - ε) ≤ (G.dominationNumber : ℝ) / (n : ℝ) ∧
        (G.dominationNumber : ℝ) / (n : ℝ) ≤ ((G \ H n).dominationNumber : ℝ) / (n : ℝ) ∧
        ((G \ H n).dominationNumber : ℝ) / (n : ℝ) ≤
          sparseUpperCoeffRepaired lam * (1 + ε)) at hG
      change (G.dominationNumber : ℝ) / (n : ℝ) < sparseLowerCoeff lam₀ lam * (1 - ε) ∨
        sparseUpperCoeffRepaired lam * (1 + ε) < ((G \ H n).dominationNumber : ℝ) / (n : ℝ)
      have hmid : (G.dominationNumber : ℝ) / (n : ℝ) ≤
          ((G \ H n).dominationNumber : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right
          (Nat.cast_le.mpr (dominationNumber_anti (sdiff_le : G \ H n ≤ G))) hn_pos.le
      by_contra hnot
      rw [not_or, not_lt, not_lt] at hnot
      exact hG ⟨hnot.1, hmid, hnot.2⟩
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have hsum_zero : Filter.Tendsto (fun n : ℕ ↦
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
        (G.dominationNumber : ℝ) / (n : ℝ) < sparseLowerCoeff lam₀ lam * (1 - ε)} +
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
        sparseUpperCoeffRepaired lam * (1 + ε) <
          ((G \ H n).dominationNumber : ℝ) / (n : ℝ)})
      Filter.atTop (nhds 0) := by
    simpa using hlower_tail.add hupper_tail
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_zero
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hunion_ev

end Concentration2b

end Papers.arxiv_2301_05386
