module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucy Martinez, Doron Zeilberger, "How many
   Dice Rolls Would It Take to Reach Your Favorite Kind of Number?", arXiv:2302.00143
   (arXiv:2302.00143v1), https://arxiv.org/abs/2302.00143v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_00143.AsymptoticsAndWald

import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete Game Scenarios and Non-Vacuity Witnesses (`arXiv:2302.00143v1`)

Concrete instantiations of the general hitting-game theory to every game scenario studied in
Lucy Martinez and Doron Zeilberger, *"How many Dice Rolls Would It Take to Reach Your Favorite Kind
of Number?"* (`arXiv:2302.00143v1`), proved under standard Lean axioms:

1. **Standard fair six-sided die hitting primes from `0` (`main.tex` L51–58, L357–446)**:
   - Almost-sure termination, super-polynomial survival tail decay, and finite `L^p` moments of all
     orders `p ≠ ∞` for both `exitRoundVal` and `exitLocation`.
   - Convergence `a_R → 1`, `E_K → M_∞`, `M_R → M_∞` (the Alon--Malinovsky constant), and
     `L_R → L_∞ = (7 / 2) * M_∞` (Wald's first identity), plus Wald's second identity with
     single-die variance `35 / 12`.
   - Strictly positive unconditional variances `0 < exitDurationVar standardDiePMF 0 Nat.Prime` and
     `0 < exitLocationVar standardDiePMF 0 Nat.Prime`, quantitative lower bound `16 / 9 < M_∞`,
     unconditional skewness--kurtosis inequality `γ₁² + 1 ≤ β₂`, Cauchy--Schwarz correlation bound
     `|ρ_∞| ≤ 1`, and convergence of conditional variances, skewness, kurtosis, covariance, and
     correlation (`truncCondCorr → exitCorr`) as `R → ∞`.
2. **Shifted starting point `init = 10 ^ 10` (`main.tex` L117–118)**:
   - `not_prime_ten_pow_ten` (`¬ Nat.Prime (10 ^ 10)`), almost-sure hitting, finite moments of all
     orders, and Wald's first identity `L_∞ = 10 ^ 10 + (7 / 2) * M_∞`.
3. **General `n`-sided fair die (`1 ≤ n`, in particular `2 ≤ n ≤ 40`, `main.tex` L119–120, L131,
   L272–283, L325)**:
   - Almost-sure hitting, finite moments of all orders, convergence of conditional moments, and
     Wald's first and second identities with drift `(n + 1) / 2` and single-roll variance
     `(n ^ 2 - 1) / 12` for primes, products of `k` distinct primes, and perfect squares.
4. **General aperiodic loaded die (`main.tex` L121, L330–333)**:
   - Complete suite of almost-sure hitting, super-polynomial tail decay, `MemLp` integrability,
     truncation convergence, and Wald's identities for primes, `k`-distinct-prime products, and
     perfect squares.
5. **Products of `k` distinct primes (`k = 2, 3, 4` and general `1 ≤ k`, `main.tex` L123–125,
   L135–141, L285–312)**:
   - Non-membership of initial state `0`, almost-sure hitting, super-polynomial decay, `MemLp`
     for all `p ≠ ∞`, and Wald's identities for `k = 2, 3, 4` and general `1 ≤ k`.
6. **Perfect squares starting at `init = 2` (`main.tex` L124–125, L314–320)**:
   - Initial state `2` is non-square (`not_isSquare_two`, whereas `0` and `1` are squares),
     almost-sure hitting, super-polynomial tail decay, `MemLp` for all `p ≠ ∞`, and
     `L_∞ = 2 + (7 / 2) * M_∞`.
7. **Summation bounds and relative vs. absolute exit location (`main.tex` L155, L163, L187, L349,
   L379)**:
   - `eval_truncBivariatePGF_standard_prime_eq_sum_Ico` and
     `hitProb_standard_isSquare_endpoint_pos`: exact agreement of `truncBivariatePGF` with the
     half-open prime sum `k ≤ m < 6k` when `init = 0` and `P = Nat.Prime` (since `6k` is
     composite), contrasted with positive hitting probability `(1 / 6) ^ 5 > 0` at the upper
     endpoint `init + 6 * k` (`36 = 6 + 6 * 5`) for general `GFpG` targets (`P = IsSquare`,
     `init = 6`).
   - `truncCondLocation_sub_init_eq_cond_displacement` and
     `truncCondLocation_standard_isSquare_two_one_ne_displacement`: exact relation
     `L_R - init = E[X_T - init | T ≤ R]` between the absolute exit location `L_R = ∂_x F̄_R(1,1)`
     and the displacement relative to `init`, plus concrete witness at `init = 2`, `P = IsSquare`.

## Source correspondence

- `main.tex` (`arXiv:2302.00143v1`), lines 51–58
  (`exitDurationVar_standard_prime_pos`, `sixteen_ninths_lt_exitMeanDuration_standard_prime`),
  117–118 (`not_prime_ten_pow_ten`, `standard_prime_from_ten_pow_ten`), 119–122 and 272–333
  (`fairDie_prime_suite`, `loadedDie_prime_suite`), 123–125, 135–141, and 285–312
  (`fairDie_distinctPrimeProduct_suite`, `standardDie_distinctPrimeProduct_two_three_four`),
  124–125 and 314–320 (`fairDie_isSquare_from_two_suite`, `standardDie_isSquare_from_two`), 155
  and 163 (`eval_truncBivariatePGF_standard_prime_eq_sum_Ico`,
  `hitProb_standard_isSquare_endpoint_pos`), and 187, 349–446 (`convergence_suite_standard_prime`,
  `wald_identities_standard_prime`, `truncCondLocation_sub_init_eq_cond_displacement`,
  `truncCondLocation_standard_isSquare_two_one_ne_displacement`).

## Formalization Notes

See `README.md#formalization-notes` for the compiled-source discrepancy between the prose
description of $L_R$ as expected location relative to `init` (`main.tex` L349) and the symbolic
definition $S_0(x) = x^{\mathrm{init}}$, $L_R = \partial_x \overline{F}_R(1, 1)$ (`main.tex` L187,
L379) when `init > 0`, witnessed by `truncCondLocation_standard_isSquare_two_one_ne_displacement`
and repaired by `truncCondLocation_sub_init_eq_cond_displacement`.
-/

@[expose] public section

namespace Papers.arxiv_2302_00143

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal Topology

section StandardDieHelpers

private lemma standardDie_zero' : standardDiePMF 0 = 0 := by simp

private lemma standardDie_le' (i : ℕ) (hi : standardDiePMF i ≠ 0) : i ≤ 6 := by
  by_contra hgt
  rw [standardDiePMF_apply, ite_eq_right (by omega)] at hi
  exact hi rfl

private lemma standardDie_gcd' : Nat.setGcd standardDiePMF.support = 1 := by
  rw [standardDiePMF_def]
  exact setGcd_support_fairDiePMF_eq_one 6 (by decide)

private lemma standardWeights_nonneg : ∀ i ∈ Finset.Icc 1 6, 0 ≤ (1 / 6 : ℝ) :=
  fun _ _ ↦ by norm_num

private lemma standardWeights_sum : ∑ _ ∈ Finset.Icc 1 6, (1 / 6 : ℝ) = 1 := by
  have hcard : (Finset.Icc 1 6).card = 6 := by decide
  simp [Finset.sum_const, hcard]

private lemma standardDiePMF_eq_loaded :
    standardDiePMF =
      loadedDiePMF 6 (fun _ ↦ (1 / 6 : ℝ)) standardWeights_nonneg standardWeights_sum := by
  ext i
  simp [standardDiePMF_apply, loadedDiePMF_apply]

private lemma fairDie_le {n : ℕ} (hn : 1 ≤ n) (i : ℕ) (hi : fairDiePMF n hn i ≠ 0) : i ≤ n := by
  by_contra hgt
  rw [fairDiePMF_apply, ite_eq_right (by omega)] at hi
  exact hi rfl

private lemma measureReal_mono_ae_prob {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {A B : Set Ω} (h : A ≤ᵐ[μ] B) :
    μ.real A ≤ μ.real B := by
  rw [measureReal_def, measureReal_def]
  exact (ENNReal.toReal_le_toReal (measure_ne_top μ A) (measure_ne_top μ B)).mpr
    (measure_mono_ae h)

end StandardDieHelpers

section AlonMalinovskyStandardPrime

/-- Almost-sure termination of the standard six-sided prime-hitting game started at `0`. -/
theorem ae_hittingRound_ne_top_standard_prime :
    ∀ᵐ ω ∂diceWalkLaw standardDiePMF 0, hittingRound Nat.Prime ω ≠ ⊤ :=
  ae_hittingRound_ne_top_of_infinite standardDie_zero' standardDie_le'
    standardDie_gcd' 0 infinite_prime

/-- Super-polynomial survival tail decay `(K + 1)^p * roundSurviveProb ... → 0` for the standard
prime-hitting game. -/
theorem tendsto_pow_mul_roundSurviveProb_standard_prime (p : ℕ) :
    Tendsto (fun K : ℕ ↦ ((K + 1 : ℕ) : ℝ) ^ p *
      roundSurviveProb standardDiePMF 0 Nat.Prime (K + 1)) atTop (𝓝 0) :=
  tendsto_pow_mul_roundSurviveProb_prime standardDie_zero' standardDie_le'
    standardDie_gcd' 0 p

/-- Finite-order `L^p` integrability (`p ≠ ∞`) of both exit duration and exit location for the
standard prime-hitting game. -/
theorem memLp_standard_prime {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω ↦ (exitRoundVal Nat.Prime ω : ℝ)) p (diceWalkLaw standardDiePMF 0) ∧
      MemLp (fun ω ↦ (exitLocation Nat.Prime ω : ℝ)) p (diceWalkLaw standardDiePMF 0) :=
  ⟨memLp_exitRoundVal_prime standardDie_zero' standardDie_le' standardDie_gcd' 0 hp,
    memLp_exitLocation_prime standardDie_zero' standardDie_le' standardDie_gcd' 0 hp⟩

/-- **Lower bound on the Alon--Malinovsky constant (`16 / 9 < M_∞`).**
From the initial survival probabilities `S(1) = 1`, `S(2) = 1 / 2`, `S(3) = 5 / 18`, and
`S(4) > 0`, the expected hitting duration strictly exceeds `1 + 1/2 + 5/18 = 16 / 9`. -/
theorem sixteen_ninths_lt_exitMeanDuration_standard_prime :
    (16 / 9 : ℝ) < exitMeanDuration standardDiePMF 0 Nat.Prime := by
  have hint : Integrable (fun ω ↦ (exitRoundVal Nat.Prime ω : ℝ))
      (diceWalkLaw standardDiePMF 0) :=
    (memLp_standard_prime ENNReal.one_ne_top).1.integrable le_rfl
  have hhas := hasSum_roundSurviveProb_exitMeanDuration ae_hittingRound_ne_top_standard_prime hint
  have hsum := hhas.summable
  have hsplit := hsum.sum_add_tsum_nat_add 3
  rw [← hhas.tsum_eq, ← hsplit]
  have hs0 : roundSurviveProb standardDiePMF 0 Nat.Prime 1 = 1 :=
    roundSurviveProb_one standardDiePMF 0 Nat.Prime
  have hs1 : roundSurviveProb standardDiePMF 0 Nat.Prime 2 = 1 / 2 := by
    rw [standardDiePMF_eq_loaded]
    have h := truncExitProb_add_roundSurviveProb 6 (fun _ ↦ (1 / 6 : ℝ))
      standardWeights_nonneg standardWeights_sum 0 Nat.Prime 1
    have ha1 : truncExitProb 6 (fun _ ↦ (1 / 6 : ℝ)) 0 Nat.Prime 1 = 1 / 2 := by
      have hr := truncExitProb_map (Rat.castHom ℝ) 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 1
      have hfn : (Rat.castHom ℝ ∘ fun _ : ℕ ↦ (1 / 6 : ℚ)) = fun _ ↦ (1 / 6 : ℝ) := by
        ext _; simp
      rw [hfn, truncExitProb_standard_prime_one] at hr
      norm_num at hr
      exact hr.symm
    linarith
  have hs2 : roundSurviveProb standardDiePMF 0 Nat.Prime 3 = 5 / 18 := by
    rw [roundSurviveProb_succ_eq_real_lt]
    exact prob_survive_two_standard_prime
  have h3 : ∑ i ∈ Finset.range 3, roundSurviveProb standardDiePMF 0 Nat.Prime (i + 1) =
      16 / 9 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hs0, hs1, hs2]
    norm_num
  have htail_pos : 0 < ∑' i : ℕ, roundSurviveProb standardDiePMF 0 Nat.Prime (i + 3 + 1) := by
    have h0_pos : 0 < roundSurviveProb standardDiePMF 0 Nat.Prime (0 + 3 + 1) := by
      rw [show 0 + 3 + 1 = 3 + 1 by rfl, roundSurviveProb_succ_eq_real_lt]
      exact pos_survive_standard_prime 3
    have hle := Summable.le_tsum (hsum.comp_injective (add_left_injective 3)) 0
      (fun k _ ↦ by rw [Function.comp_apply, roundSurviveProb_def]; exact measureReal_nonneg)
    exact lt_of_lt_of_le h0_pos hle
  linarith

/-- **Wald's First and Second Identities for the Alon--Malinovsky Prime Game (`init = 0`).**
`L_∞ = (7 / 2) * M_∞` and `E[(X_T - (7/2) T)^2] = (35 / 12) * M_∞`. -/
theorem wald_identities_standard_prime :
    exitMeanLocation standardDiePMF 0 Nat.Prime =
      (7 / 2 : ℝ) * exitMeanDuration standardDiePMF 0 Nat.Prime ∧
      ∫ ω, ((exitLocation Nat.Prime ω : ℝ) - (7 / 2 : ℝ) * (exitRoundVal Nat.Prime ω : ℝ)) ^ 2
          ∂diceWalkLaw standardDiePMF 0 =
        (35 / 12 : ℝ) * exitMeanDuration standardDiePMF 0 Nat.Prime := by
  have hint : Integrable (fun ω ↦ (exitRoundVal Nat.Prime ω : ℝ))
      (diceWalkLaw standardDiePMF 0) :=
    (memLp_standard_prime ENNReal.one_ne_top).1.integrable le_rfl
  have hw1 := exitMeanLocation_eq_add_dieMean_mul_exitMeanDuration standardDie_le' 0 Nat.Prime
    ae_hittingRound_ne_top_standard_prime hint
  have hw2 := wald_second_identity_diceWalkLaw standardDie_le' 0 Nat.Prime
    ae_hittingRound_ne_top_standard_prime hint
  rw [Nat.cast_zero, zero_add, dieMean_standardDiePMF] at hw1
  simp only [Nat.cast_zero, sub_zero, dieMean_standardDiePMF, dieVariance_standardDiePMF] at hw2
  exact ⟨hw1, hw2⟩

/-- **Strictly positive unconditional duration variance** for the standard prime-hitting game,
proved by contradiction from `ℙ(T = 1) = 1 / 2` and `ℙ(T = 2) = 2 / 9`. -/
theorem exitDurationVar_standard_prime_pos :
    0 < exitDurationVar standardDiePMF 0 Nat.Prime := by
  have hT2 := (memLp_standard_prime (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).1
  have hv_nn : 0 ≤ exitDurationVar standardDiePMF 0 Nat.Prime :=
    variance_nonneg _ _
  refine lt_of_le_of_ne hv_nn fun hzero ↦ ?_
  have hae_const := ae_eq_integral_of_variance_eq_zero hT2 hzero.symm
  set c := ∫ ω, (exitRoundVal Nat.Prime ω : ℝ) ∂diceWalkLaw standardDiePMF 0
  have h1_prob := prob_hit_one_standard_prime
  have h2_prob := prob_hit_two_standard_prime
  have hA1_sub : {ω : ℕ → ℕ | hittingRound Nat.Prime ω = 1} ≤ᵐ[diceWalkLaw standardDiePMF 0]
      {ω | (1 : ℝ) = c} := by
    filter_upwards [hae_const] with ω hω h1
    have hex : exitRoundVal Nat.Prime ω = 1 :=
      exitRoundVal_eq_of_hittingRound_eq (k := 1) h1
    simpa [hex] using hω
  have hA2_sub : {ω : ℕ → ℕ | hittingRound Nat.Prime ω = 2} ≤ᵐ[diceWalkLaw standardDiePMF 0]
      {ω | (2 : ℝ) = c} := by
    filter_upwards [hae_const] with ω hω h2
    have hex : exitRoundVal Nat.Prime ω = 2 :=
      exitRoundVal_eq_of_hittingRound_eq (k := 2) h2
    simpa [hex] using hω
  have hc1 : (1 : ℝ) = c := by
    by_contra hne
    have hempty : {ω : ℕ → ℕ | (1 : ℝ) = c} = ∅ := by ext ω; simp [hne]
    have hle := measureReal_mono_ae_prob hA1_sub
    rw [hempty, measureReal_empty, h1_prob] at hle
    norm_num at hle
  have hc2 : (2 : ℝ) = c := by
    by_contra hne
    have hempty : {ω : ℕ → ℕ | (2 : ℝ) = c} = ∅ := by ext ω; simp [hne]
    have hle := measureReal_mono_ae_prob hA2_sub
    rw [hempty, measureReal_empty, h2_prob] at hle
    norm_num at hle
  linarith

/-- **Strictly positive unconditional exit-location variance** for the standard prime-hitting game.
Proved from the positive probabilities of hitting prime `2` vs. prime `3` on the first roll. -/
theorem exitLocationVar_standard_prime_pos :
    0 < exitLocationVar standardDiePMF 0 Nat.Prime := by
  have hL2 := (memLp_standard_prime (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).2
  have hv_nn : 0 ≤ exitLocationVar standardDiePMF 0 Nat.Prime :=
    variance_nonneg _ _
  refine lt_of_le_of_ne hv_nn fun hzero ↦ ?_
  have hae_const := ae_eq_integral_of_variance_eq_zero hL2 hzero.symm
  set c := ∫ ω, (exitLocation Nat.Prime ω : ℝ) ∂diceWalkLaw standardDiePMF 0
  have hhit_p : ∀ p : ℕ, p ∈ ({2, 3} : Finset ℕ) →
      0 < (diceWalkLaw standardDiePMF 0).real
        {ω | hittingRound Nat.Prime ω = ((1 : ℕ) : WithTop ℕ) ∧ ω 1 = p} := by
    intro p hp
    rw [← hitProb_def, standardDiePMF_eq_loaded,
      ← coeff_inducteePoly_eq_hitProb 6 (fun _ ↦ (1 / 6 : ℝ))
        standardWeights_nonneg standardWeights_sum 0 Nat.Prime 1 p]
    have hrat : (inducteePoly 6 (fun _ ↦ (1 / 6 : ℝ)) 0 Nat.Prime 1).coeff p = 1 / 6 := by
      have hm := inducteePoly_map (Rat.castHom ℝ) 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 1
      have hfn : (Rat.castHom ℝ ∘ fun _ : ℕ ↦ (1 / 6 : ℚ)) = fun _ ↦ (1 / 6 : ℝ) := by
        ext _; simp
      rw [hfn] at hm
      rw [← hm, Polynomial.coeff_map, inducteePoly_standard_prime_one]
      fin_cases hp <;> simp
    rw [hrat]
    norm_num
  have h2_eq : (2 : ℝ) = c := by
    by_contra hne
    have hsub : {ω : ℕ → ℕ | hittingRound Nat.Prime ω = ((1 : ℕ) : WithTop ℕ) ∧ ω 1 = 2}
        ≤ᵐ[diceWalkLaw standardDiePMF 0] {ω | (2 : ℝ) = c} := by
      filter_upwards [hae_const] with ω hω ⟨hh1, hw1⟩
      have hex : exitLocation Nat.Prime ω = 2 := by
        rw [exitLocation_eq_of_hittingRound_eq hh1, hw1]
      simpa [hex] using hω
    have hempty : {ω : ℕ → ℕ | (2 : ℝ) = c} = ∅ := by ext ω; simp [hne]
    have hle := measureReal_mono_ae_prob hsub
    rw [hempty, measureReal_empty] at hle
    exact not_lt_of_ge hle (hhit_p 2 (by decide))
  have h3_eq : (3 : ℝ) = c := by
    by_contra hne
    have hsub : {ω : ℕ → ℕ | hittingRound Nat.Prime ω = ((1 : ℕ) : WithTop ℕ) ∧ ω 1 = 3}
        ≤ᵐ[diceWalkLaw standardDiePMF 0] {ω | (3 : ℝ) = c} := by
      filter_upwards [hae_const] with ω hω ⟨hh1, hw1⟩
      have hex : exitLocation Nat.Prime ω = 3 := by
        rw [exitLocation_eq_of_hittingRound_eq hh1, hw1]
      simpa [hex] using hω
    have hempty : {ω : ℕ → ℕ | (3 : ℝ) = c} = ∅ := by ext ω; simp [hne]
    have hle := measureReal_mono_ae_prob hsub
    rw [hempty, measureReal_empty] at hle
    exact not_lt_of_ge hle (hhit_p 3 (by decide))
  linarith

/-- **Full convergence suite for the Alon--Malinovsky standard prime game.**
Establishes `a_R → 1`, `M_R → M_∞`, `L_R → L_∞`, `Var_R(T) → Var(T)`, `Var_R(X_T) → Var(X_T)`,
`γ_{1,R}(T) → γ_1(T)`, `β_{2,R}(T) → β_2(T)`, and `ρ_R → ρ_∞`, along with `γ_1(T)^2 + 1 ≤ β_2(T)`
and `|ρ_∞| ≤ 1`. -/
theorem convergence_suite_standard_prime :
    Tendsto (truncExitProb 6 (fun _ ↦ (1 / 6 : ℝ)) 0 Nat.Prime) atTop (𝓝 1) ∧
    Tendsto (truncCondDuration 6 (fun _ ↦ (1 / 6 : ℝ)) 0 Nat.Prime) atTop
      (𝓝 (exitMeanDuration standardDiePMF 0 Nat.Prime)) ∧
    Tendsto (truncCondLocation 6 (fun _ ↦ (1 / 6 : ℝ)) 0 Nat.Prime) atTop
      (𝓝 (exitMeanLocation standardDiePMF 0 Nat.Prime)) ∧
    Tendsto (truncCondDurationVar 6 (fun _ ↦ (1 / 6 : ℝ)) 0 Nat.Prime) atTop
      (𝓝 (exitDurationVar standardDiePMF 0 Nat.Prime)) ∧
    Tendsto (truncCondLocationVar 6 (fun _ ↦ (1 / 6 : ℝ)) 0 Nat.Prime) atTop
      (𝓝 (exitLocationVar standardDiePMF 0 Nat.Prime)) ∧
    Tendsto (truncCondDurationSkewness 6 (fun _ ↦ (1 / 6 : ℝ)) 0 Nat.Prime) atTop
      (𝓝 (exitDurationSkewness standardDiePMF 0 Nat.Prime)) ∧
    Tendsto (truncCondDurationKurtosis 6 (fun _ ↦ (1 / 6 : ℝ)) 0 Nat.Prime) atTop
      (𝓝 (exitDurationKurtosis standardDiePMF 0 Nat.Prime)) ∧
    Tendsto (truncCondCorr 6 (fun _ ↦ (1 / 6 : ℝ)) 0 Nat.Prime) atTop
      (𝓝 (exitCorr standardDiePMF 0 Nat.Prime)) ∧
    exitDurationSkewness standardDiePMF 0 Nat.Prime ^ 2 + 1 ≤
      exitDurationKurtosis standardDiePMF 0 Nat.Prime ∧
    |exitCorr standardDiePMF 0 Nat.Prime| ≤ 1 := by
  have hae := ae_hittingRound_ne_top_standard_prime
  have h2 := memLp_standard_prime (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  have h3 := memLp_standard_prime (by norm_num : (3 : ℝ≥0∞) ≠ ∞)
  have h4 := memLp_standard_prime (by norm_num : (4 : ℝ≥0∞) ≠ ∞)
  have hvT := exitDurationVar_standard_prime_pos
  have hvL := exitLocationVar_standard_prime_pos
  have hskew_kurt := sq_exitDurationSkewness_add_one_le_kurtosis
    standardDiePMF 0 Nat.Prime h4.1 hvT
  have hcorr_le := abs_exitCorr_le_one standardDiePMF 0 Nat.Prime h2.1 h2.2
  rw [standardDiePMF_eq_loaded] at hae h2 h3 h4 hvT hvL ⊢
  refine ⟨tendsto_truncExitProb_one 6 _ standardWeights_nonneg standardWeights_sum 0 Nat.Prime hae,
    tendsto_truncCondDuration_exitMeanDuration 6 _ standardWeights_nonneg standardWeights_sum
      0 Nat.Prime hae (h2.1.integrable one_le_two),
    tendsto_truncCondLocation_exitMeanLocation 6 _ standardWeights_nonneg standardWeights_sum
      0 Nat.Prime hae (h2.2.integrable one_le_two),
    tendsto_truncCondDurationVar 6 _ standardWeights_nonneg standardWeights_sum
      0 Nat.Prime hae h2.1,
    tendsto_truncCondLocationVar 6 _ standardWeights_nonneg standardWeights_sum
      0 Nat.Prime hae h2.2,
    tendsto_truncCondDurationSkewness 6 _ standardWeights_nonneg standardWeights_sum
      0 Nat.Prime hae h3.1 hvT,
    tendsto_truncCondDurationKurtosis 6 _ standardWeights_nonneg standardWeights_sum
      0 Nat.Prime hae h4.1 hvT,
    tendsto_truncCondCorr 6 _ standardWeights_nonneg standardWeights_sum
      0 Nat.Prime hae h2.1 h2.2 hvT hvL,
    ?_, ?_⟩
  · rwa [← standardDiePMF_eq_loaded]
  · rwa [← standardDiePMF_eq_loaded]

end AlonMalinovskyStandardPrime

section ShiftedStartAndFairLoadedDice

/-- `10 ^ 10` is composite (`¬ Nat.Prime (10 ^ 10)`). -/
theorem not_prime_ten_pow_ten : ¬ Nat.Prime (10 ^ 10) := by
  intro hp
  have hdvd : 2 ∣ 10 ^ 10 := dvd_trans (by decide : 2 ∣ 10) (dvd_pow_self 10 (by decide))
  rcases hp.eq_one_or_self_of_dvd 2 hdvd with h1 | h2
  · norm_num at h1
  · norm_num at h2

/-- Standard six-sided prime-hitting game started at composite `init = 10 ^ 10`:
almost-sure hitting, finite moments of all orders `p ≠ ∞`, and Wald's first identity
`L_∞ = 10 ^ 10 + (7 / 2) * M_∞`. -/
theorem standard_prime_from_ten_pow_ten {p : ℝ≥0∞} (hp : p ≠ ∞) :
    ¬ Nat.Prime (10 ^ 10) ∧
      (∀ᵐ ω ∂diceWalkLaw standardDiePMF (10 ^ 10), hittingRound Nat.Prime ω ≠ ⊤) ∧
      MemLp (fun ω ↦ (exitRoundVal Nat.Prime ω : ℝ)) p (diceWalkLaw standardDiePMF (10 ^ 10)) ∧
      MemLp (fun ω ↦ (exitLocation Nat.Prime ω : ℝ)) p (diceWalkLaw standardDiePMF (10 ^ 10)) ∧
      exitMeanLocation standardDiePMF (10 ^ 10) Nat.Prime =
        (10 ^ 10 : ℝ) + (7 / 2 : ℝ) * exitMeanDuration standardDiePMF (10 ^ 10) Nat.Prime := by
  have hae := ae_hittingRound_ne_top_of_infinite standardDie_zero' standardDie_le'
    standardDie_gcd' (10 ^ 10) infinite_prime
  have hT := memLp_exitRoundVal_prime standardDie_zero' standardDie_le'
    standardDie_gcd' (10 ^ 10) hp
  have hL := memLp_exitLocation_prime standardDie_zero' standardDie_le'
    standardDie_gcd' (10 ^ 10) hp
  have hint : Integrable (fun ω ↦ (exitRoundVal Nat.Prime ω : ℝ))
      (diceWalkLaw standardDiePMF (10 ^ 10)) :=
    (memLp_exitRoundVal_prime standardDie_zero' standardDie_le' standardDie_gcd'
      (10 ^ 10) ENNReal.one_ne_top).integrable le_rfl
  have hw := exitMeanLocation_eq_add_dieMean_mul_exitMeanDuration standardDie_le' (10 ^ 10)
    Nat.Prime hae hint
  rw [dieMean_standardDiePMF, Nat.cast_pow, Nat.cast_ofNat] at hw
  exact ⟨not_prime_ten_pow_ten, hae, hT, hL, hw⟩

/-- **General Fair `n`-Sided Die Prime-Hitting Suite (`1 ≤ n`).**
For any `n ≥ 1` and any `init : ℕ`, the fair `n`-sided die hits primes almost surely, has finite
moments of all orders `p ≠ ∞`, and satisfies Wald's first and second identities with drift
`(n + 1) / 2` and single-roll variance `(n ^ 2 - 1) / 12`. -/
theorem fairDie_prime_suite {n : ℕ} (hn : 1 ≤ n) (init : ℕ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    (∀ᵐ ω ∂diceWalkLaw (fairDiePMF n hn) init, hittingRound Nat.Prime ω ≠ ⊤) ∧
      MemLp (fun ω ↦ (exitRoundVal Nat.Prime ω : ℝ)) p (diceWalkLaw (fairDiePMF n hn) init) ∧
      MemLp (fun ω ↦ (exitLocation Nat.Prime ω : ℝ)) p (diceWalkLaw (fairDiePMF n hn) init) ∧
      exitMeanLocation (fairDiePMF n hn) init Nat.Prime =
        (init : ℝ) + ((n + 1 : ℝ) / 2) * exitMeanDuration (fairDiePMF n hn) init Nat.Prime ∧
      ∫ ω, ((exitLocation Nat.Prime ω : ℝ) - (init : ℝ) -
            ((n + 1 : ℝ) / 2) * (exitRoundVal Nat.Prime ω : ℝ)) ^ 2
          ∂diceWalkLaw (fairDiePMF n hn) init =
        (((n : ℝ) ^ 2 - 1) / 12) * exitMeanDuration (fairDiePMF n hn) init Nat.Prime := by
  have hw0 := fairDiePMF_zero n hn
  have hle := fairDie_le hn
  have hgcd := setGcd_support_fairDiePMF_eq_one n hn
  have hae := ae_hittingRound_ne_top_of_infinite hw0 hle hgcd init infinite_prime
  have hT := memLp_exitRoundVal_prime hw0 hle hgcd init hp
  have hL := memLp_exitLocation_prime hw0 hle hgcd init hp
  have hint := (memLp_exitRoundVal_prime hw0 hle hgcd init ENNReal.one_ne_top).integrable le_rfl
  have hw1 := exitMeanLocation_eq_add_dieMean_mul_exitMeanDuration hle init Nat.Prime hae hint
  have hw2 := wald_second_identity_diceWalkLaw hle init Nat.Prime hae hint
  rw [dieMean_fairDiePMF n hn] at hw1 hw2
  rw [dieVariance_fairDiePMF n hn] at hw2
  exact ⟨hae, hT, hL, hw1, hw2⟩

/-- **General Aperiodic Loaded Die Prime-Hitting Suite.** -/
theorem loadedDie_prime_suite {n : ℕ} (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (hgcd : Nat.setGcd {i | i ∈ Finset.Icc 1 n ∧ 0 < w i} = 1)
    (init : ℕ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    (∀ᵐ ω ∂diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init, hittingRound Nat.Prime ω ≠ ⊤) ∧
      Tendsto (truncExitProb n w init Nat.Prime) atTop (𝓝 1) ∧
      MemLp (fun ω ↦ (exitRoundVal Nat.Prime ω : ℝ)) p
        (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init) ∧
      MemLp (fun ω ↦ (exitLocation Nat.Prime ω : ℝ)) p
        (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init) ∧
      Tendsto (truncCondDuration n w init Nat.Prime) atTop
        (𝓝 (exitMeanDuration (loadedDiePMF n w hw_nonneg hw_sum) init Nat.Prime)) ∧
      Tendsto (truncCondLocation n w init Nat.Prime) atTop
        (𝓝 (exitMeanLocation (loadedDiePMF n w hw_nonneg hw_sum) init Nat.Prime)) ∧
      exitMeanLocation (loadedDiePMF n w hw_nonneg hw_sum) init Nat.Prime =
        (init : ℝ) + (∑ i ∈ Finset.Icc 1 n, w i * (i : ℝ)) *
          exitMeanDuration (loadedDiePMF n w hw_nonneg hw_sum) init Nat.Prime := by
  have hw0 := loadedDiePMF_zero n w hw_nonneg hw_sum
  have hle : ∀ i, loadedDiePMF n w hw_nonneg hw_sum i ≠ 0 → i ≤ n := by
    intro i hi; by_contra hgt
    rw [loadedDiePMF_apply, ite_eq_right (by omega)] at hi; exact hi rfl
  have hgcd' := setGcd_support_loadedDiePMF_eq_one n w hw_nonneg hw_sum hgcd
  have hae := ae_hittingRound_ne_top_of_infinite hw0 hle hgcd' init infinite_prime
  have hT := memLp_exitRoundVal_prime hw0 hle hgcd' init hp
  have hL := memLp_exitLocation_prime hw0 hle hgcd' init hp
  have hintT := (memLp_exitRoundVal_prime hw0 hle hgcd' init ENNReal.one_ne_top).integrable
    le_rfl
  have hintL := (memLp_exitLocation_prime hw0 hle hgcd' init ENNReal.one_ne_top).integrable
    le_rfl
  exact ⟨hae, tendsto_truncExitProb_one n w hw_nonneg hw_sum init Nat.Prime hae, hT, hL,
    tendsto_truncCondDuration_exitMeanDuration n w hw_nonneg hw_sum init Nat.Prime hae hintT,
    tendsto_truncCondLocation_exitMeanLocation n w hw_nonneg hw_sum init Nat.Prime hae hintL,
    loadedDie_exitMeanLocation_eq n w hw_nonneg hw_sum init Nat.Prime hae hintT⟩

end ShiftedStartAndFairLoadedDice

section DistinctPrimeProductsAndSquares

/-- **Products of `k ≥ 1` Distinct Primes Suite.**
For any fair `n`-sided die (`1 ≤ n`), `1 ≤ k`, and starting state `init : ℕ`, `0` is not a
product of `k` distinct primes, hitting `{m | IsDistinctPrimeProduct k m}` occurs almost surely
with super-polynomial tail decay and finite `L^p` moments (`p ≠ ∞`), and Wald's first identity
holds. -/
theorem fairDie_distinctPrimeProduct_suite {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (init : ℕ)
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    ¬ IsDistinctPrimeProduct k 0 ∧
      (∀ᵐ ω ∂diceWalkLaw (fairDiePMF n hn) init,
        hittingRound (IsDistinctPrimeProduct k) ω ≠ ⊤) ∧
      Tendsto (fun K : ℕ ↦ ((K + 1 : ℕ) : ℝ) ^ 2 *
        roundSurviveProb (fairDiePMF n hn) init (IsDistinctPrimeProduct k) (K + 1))
        atTop (𝓝 0) ∧
      MemLp (fun ω ↦ (exitRoundVal (IsDistinctPrimeProduct k) ω : ℝ)) p
        (diceWalkLaw (fairDiePMF n hn) init) ∧
      MemLp (fun ω ↦ (exitLocation (IsDistinctPrimeProduct k) ω : ℝ)) p
        (diceWalkLaw (fairDiePMF n hn) init) ∧
      exitMeanLocation (fairDiePMF n hn) init (IsDistinctPrimeProduct k) =
        (init : ℝ) + ((n + 1 : ℝ) / 2) *
          exitMeanDuration (fairDiePMF n hn) init (IsDistinctPrimeProduct k) := by
  have hw0 := fairDiePMF_zero n hn
  have hle := fairDie_le hn
  have hgcd := setGcd_support_fairDiePMF_eq_one n hn
  have hae := ae_hittingRound_ne_top_of_infinite hw0 hle hgcd init
    (infinite_distinctPrimeProduct hk)
  have hdecay := tendsto_pow_mul_roundSurviveProb_distinctPrimeProduct hk hw0 hle hgcd init 2
  have hT := memLp_exitRoundVal_distinctPrimeProduct hk hw0 hle hgcd init hp
  have hL := memLp_exitLocation_distinctPrimeProduct hk hw0 hle hgcd init hp
  have hint := (memLp_exitRoundVal_distinctPrimeProduct hk hw0 hle hgcd init
    ENNReal.one_ne_top).integrable le_rfl
  have hw1 := exitMeanLocation_eq_add_dieMean_mul_exitMeanDuration hle init
    (IsDistinctPrimeProduct k) hae hint
  rw [dieMean_fairDiePMF n hn] at hw1
  exact ⟨not_isDistinctPrimeProduct_zero k, hae, hdecay, hT, hL, hw1⟩

/-- Concrete specialization for hitting products of `2`, `3`, and `4` distinct primes starting at
`0` with a standard fair six-sided die. -/
theorem standardDie_distinctPrimeProduct_two_three_four {p : ℝ≥0∞} (hp : p ≠ ∞) :
    (∀ k ∈ ({2, 3, 4} : Finset ℕ),
      (∀ᵐ ω ∂diceWalkLaw standardDiePMF 0, hittingRound (IsDistinctPrimeProduct k) ω ≠ ⊤) ∧
      MemLp (fun ω ↦ (exitRoundVal (IsDistinctPrimeProduct k) ω : ℝ)) p
        (diceWalkLaw standardDiePMF 0) ∧
      MemLp (fun ω ↦ (exitLocation (IsDistinctPrimeProduct k) ω : ℝ)) p
        (diceWalkLaw standardDiePMF 0) ∧
      exitMeanLocation standardDiePMF 0 (IsDistinctPrimeProduct k) =
        (7 / 2 : ℝ) * exitMeanDuration standardDiePMF 0 (IsDistinctPrimeProduct k)) := by
  intro k hk
  have hk1 : 1 ≤ k := by fin_cases hk <;> decide
  obtain ⟨_, hae, _, hT, hL, hw⟩ :=
    fairDie_distinctPrimeProduct_suite (n := 6) (by decide) hk1 0 hp
  rw [← standardDiePMF_def] at hae hT hL hw
  norm_num at hw
  exact ⟨hae, hT, hL, hw⟩

/-- **Perfect-Square Hitting Suite Started at `init = 2`.**
`0` and `1` are perfect squares whereas `2` is not, and for every fair `n`-sided die (`1 ≤ n`),
hitting a square from `2` occurs almost surely, has super-polynomial tail decay and finite moments
of all orders `p ≠ ∞`, and satisfies `L_∞ = 2 + ((n + 1) / 2) * M_∞` (in particular
`2 + (7 / 2) * M_∞` for `n = 6`). -/
theorem fairDie_isSquare_from_two_suite {n : ℕ} (hn : 1 ≤ n) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    IsSquare (0 : ℕ) ∧ IsSquare (1 : ℕ) ∧ ¬ IsSquare (2 : ℕ) ∧
      (∀ᵐ ω ∂diceWalkLaw (fairDiePMF n hn) 2, hittingRound IsSquare ω ≠ ⊤) ∧
      Tendsto (fun K : ℕ ↦ ((K + 1 : ℕ) : ℝ) ^ 2 *
        roundSurviveProb (fairDiePMF n hn) 2 IsSquare (K + 1)) atTop (𝓝 0) ∧
      MemLp (fun ω ↦ (exitRoundVal IsSquare ω : ℝ)) p (diceWalkLaw (fairDiePMF n hn) 2) ∧
      MemLp (fun ω ↦ (exitLocation IsSquare ω : ℝ)) p (diceWalkLaw (fairDiePMF n hn) 2) ∧
      exitMeanLocation (fairDiePMF n hn) 2 IsSquare =
        2 + ((n + 1 : ℝ) / 2) * exitMeanDuration (fairDiePMF n hn) 2 IsSquare := by
  have hw0 := fairDiePMF_zero n hn
  have hle := fairDie_le hn
  have hgcd := setGcd_support_fairDiePMF_eq_one n hn
  have hae := ae_hittingRound_ne_top_of_infinite hw0 hle hgcd 2 infinite_isSquare
  have hdecay := tendsto_pow_mul_roundSurviveProb_isSquare hw0 hle hgcd 2 2
  have hT := memLp_exitRoundVal_isSquare hw0 hle hgcd 2 hp
  have hL := memLp_exitLocation_isSquare hw0 hle hgcd 2 hp
  have hint := (memLp_exitRoundVal_isSquare hw0 hle hgcd 2 ENNReal.one_ne_top).integrable le_rfl
  have hw1 := exitMeanLocation_eq_add_dieMean_mul_exitMeanDuration hle 2 IsSquare hae hint
  rw [dieMean_fairDiePMF n hn] at hw1
  norm_num at hw1
  exact ⟨isSquare_zero, isSquare_one, not_isSquare_two, hae, hdecay, hT, hL, hw1⟩

/-- Standard six-sided perfect-square hitting game started at `init = 2`. -/
theorem standardDie_isSquare_from_two {p : ℝ≥0∞} (hp : p ≠ ∞) :
    ¬ IsSquare (2 : ℕ) ∧
      (∀ᵐ ω ∂diceWalkLaw standardDiePMF 2, hittingRound IsSquare ω ≠ ⊤) ∧
      MemLp (fun ω ↦ (exitRoundVal IsSquare ω : ℝ)) p (diceWalkLaw standardDiePMF 2) ∧
      MemLp (fun ω ↦ (exitLocation IsSquare ω : ℝ)) p (diceWalkLaw standardDiePMF 2) ∧
      exitMeanLocation standardDiePMF 2 IsSquare =
        2 + (7 / 2 : ℝ) * exitMeanDuration standardDiePMF 2 IsSquare := by
  obtain ⟨_, _, hnsq, hae, _, hT, hL, hw⟩ :=
    fairDie_isSquare_from_two_suite (n := 6) (by decide) hp
  rw [← standardDiePMF_def] at hae hT hL hw
  norm_num at hw
  exact ⟨hnsq, hae, hT, hL, hw⟩

end DistinctPrimeProductsAndSquares

section SummationBoundsAndDisplacement

private lemma eval_eq_sum_of_coeff_zero {R : Type*} [CommSemiring R] (p : Polynomial R)
    (S : Finset ℕ) (hp : ∀ m ∉ S, p.coeff m = 0) (x : R) :
    p.eval x = ∑ m ∈ S, p.coeff m * x ^ m := by
  rw [Polynomial.eval_eq_sum]
  refine Finset.sum_subset ?_ fun m _ hm ↦ ?_
  · intro m hm
    by_contra hnot
    exact (Polynomial.mem_support_iff.mp hm) (hp m hnot)
  · simp [Polynomial.notMem_support_iff.mp hm]

/-- **Exact Truncated Bivariate PGF Sum Over `[k, 6k)` for Standard Die Primes.**
For the standard fair six-sided die started at `0` seeking primes, `6 * k` is composite
(`not_prime_six_mul`), so the upper endpoint `m = 6 * k` contributes `0` and the symbolic
truncated bivariate PGF `truncBivariatePGF` agrees identically with the half-open double sum
`∑_{k=1}^r (∑_{k ≤ m < 6k, m prime} q(k, m) x^m) t^k`. -/
theorem eval_truncBivariatePGF_standard_prime_eq_sum_Ico (r : ℕ) (t x : ℝ) :
    MvPolynomial.eval ![t, x] (truncBivariatePGF 6 (fun _ ↦ (1 / 6 : ℝ)) 0 Nat.Prime r) =
      ∑ k ∈ Finset.Icc 1 r,
        (∑ m ∈ (Finset.Ico k (6 * k)).filter Nat.Prime,
          hitProb standardDiePMF 0 Nat.Prime k m * x ^ m) * t ^ k := by
  rw [eval_truncBivariatePGF]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1
  rw [eval_eq_sum_of_coeff_zero _ (Finset.Icc (0 + k) (0 + 6 * k))
      (fun m hm ↦ coeff_inducteePoly_eq_zero_of_not_mem_Icc 6 (fun _ ↦ (1 / 6 : ℝ)) 0
        Nat.Prime hm)]
  simp_rw [coeff_inducteePoly_eq_hitProb 6 (fun _ ↦ (1 / 6 : ℝ))
    standardWeights_nonneg standardWeights_sum 0 Nat.Prime, ← standardDiePMF_eq_loaded]
  rw [zero_add, zero_add, Finset.sum_filter]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [hitProb_zero]
  · have hsplit : Finset.Icc k (6 * k) = insert (6 * k) (Finset.Ico k (6 * k)) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
      omega
    have hnot : 6 * k ∉ Finset.Ico k (6 * k) := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have htop : hitProb standardDiePMF 0 Nat.Prime k (6 * k) = 0 :=
      hitProb_standard_prime_eq_zero_of_not_mem_Ico hnot
    rw [htop, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hp : Nat.Prime m
    · simp [hp]
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      rw [hitProb_succ, ite_eq_right hp, zero_mul, ite_eq_right hp]

/-- **Boundary Witness at `n = 6k` for General Target Predicates (`P = IsSquare`).**
Starting from `init = 6` (non-square) with a standard six-sided die and seeking `IsSquare`, rolling
five `6`s hits `36 = 6^2` at round `k = 5` (`m = init + 6 * k = 36`, the upper endpoint of
`[init + k, init + 6 * k]`) with probability `(1 / 6) ^ 5 > 0`, because the intermediate states
`12, 18, 24, 30` are all non-squares. -/
theorem hitProb_standard_isSquare_endpoint_pos :
    ¬ IsSquare (6 : ℕ) ∧
      0 < hitProb standardDiePMF 6 IsSquare 5 (6 + 6 * 5) := by
  have hnsq6 : ¬ IsSquare (6 : ℕ) := by
    rintro ⟨r, hr⟩
    have hr3 : r < 3 := by nlinarith
    interval_cases r <;> omega
  refine ⟨hnsq6, ?_⟩
  rw [standardDiePMF_eq_loaded, ← coeff_inducteePoly_eq_hitProb 6 (fun _ ↦ (1 / 6 : ℝ))
    standardWeights_nonneg standardWeights_sum 6 IsSquare 5 36]
  have hsq36 : IsSquare (36 : ℕ) := ⟨6, by norm_num⟩
  have hnsq : ∀ m ∈ ({12, 18, 24, 30} : Finset ℕ), ¬ IsSquare m := by
    intro m hm ⟨r, hr⟩
    fin_cases hm
    · have hr4 : r < 4 := by nlinarith
      interval_cases r <;> omega
    · have hr5 : r < 5 := by nlinarith
      interval_cases r <;> omega
    · have hr5 : r < 5 := by nlinarith
      interval_cases r <;> omega
    · have hr6 : r < 6 := by nlinarith
      interval_cases r <;> omega
  have hcoeff_top : ∀ r ≤ 4,
      (survivePoly 6 (fun _ ↦ (1 / 6 : ℝ)) 6 IsSquare r).coeff (6 + 6 * r) =
        (1 / 6 : ℝ) ^ r := by
    intro r hr
    induction r with
    | zero =>
      simp [survivePoly_zero]
    | succ r ih =>
      have hr' : r ≤ 3 := by omega
      have hmem : 6 + 6 * (r + 1) ∈ ({12, 18, 24, 30} : Finset ℕ) := by
        interval_cases r <;> decide
      have hnp : ¬ IsSquare (6 + 6 * (r + 1)) := hnsq _ hmem
      rw [coeff_survivePoly_succ, ite_eq_right (fun h ↦ hnp h.2)]
      have hmin : min 6 (6 + 6 * (r + 1)) = 6 := by omega
      rw [hmin, Finset.sum_eq_single 6]
      · have hsub : 6 + 6 * (r + 1) - 6 = 6 + 6 * r := by omega
        rw [hsub, ih (by omega)]
        ring
      · intro i hi hne
        have hi6 : i < 6 := by rw [Finset.mem_Icc] at hi; omega
        have hnot_mem : 6 + 6 * (r + 1) - i ∉ Finset.Icc (6 + r) (6 + 6 * r) := by
          rw [Finset.mem_Icc]; omega
        rw [coeff_survivePoly_eq_zero_of_not_mem_Icc _ _ _ _ hnot_mem, mul_zero]
      · intro h6not
        exact absurd (Finset.mem_Icc.mpr ⟨by decide, le_rfl⟩) h6not
  rw [coeff_inducteePoly_succ, ite_eq_left ⟨by decide, hsq36⟩]
  have hmin : min 6 36 = 6 := by decide
  rw [hmin, Finset.sum_eq_single 6]
  · have hc4 : (survivePoly 6 (fun _ ↦ (1 / 6 : ℝ)) 6 IsSquare 4).coeff 30 = (1 / 6 : ℝ) ^ 4 :=
      hcoeff_top 4 le_rfl
    rw [show 36 - 6 = 30 by rfl, hc4]
    norm_num
  · intro i hi hne
    have hi6 : i < 6 := by rw [Finset.mem_Icc] at hi; omega
    have hnot_mem : 36 - i ∉ Finset.Icc (6 + 4) (6 + 6 * 4) := by
      rw [Finset.mem_Icc]; omega
    rw [coeff_survivePoly_eq_zero_of_not_mem_Icc _ _ _ _ hnot_mem, mul_zero]
  · intro h6not
    exact absurd (Finset.mem_Icc.mpr ⟨by decide, le_rfl⟩) h6not

/-- **Relative vs. Absolute Expected Exit Location.**
Because `survivePoly` initializes `S_0(x) = x^{init}`, `L_R = ∂_x F̄_R(1, 1)` equals the
conditional expectation of the **absolute** exiting location `ω(T)`, which exceeds the conditional
expected displacement `ω(T) - init` relative to the starting location by the exact additive
constant `init`. Both quantities coincide when `init = 0` and differ by `init > 0` whenever
`init ≥ 1` and `a_R > 0`. -/
theorem truncCondLocation_sub_init_eq_cond_displacement (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ)
    (ha : 0 < truncExitProb n w init P r) :
    truncCondLocation n w init P r - (init : ℝ) =
      ∫ ω, ((exitLocation P ω : ℝ) - (init : ℝ))
        ∂condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r := by
  have ha' : 0 < (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init).real
      {ω | hittingRound P ω ≤ r} := by
    rwa [← truncExitProb_eq_prob_hittingRound_le n w hw_nonneg hw_sum init P r]
  have := isProbabilityMeasure_condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r ha'
  have hint : Integrable (fun ω ↦ (exitLocation P ω : ℝ))
      (condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r) :=
    (memLp_exitLocation_condDiceLaw n w hw_nonneg hw_sum init P r 1).integrable le_rfl
  rw [truncCondLocation_eq_cond_integral n w hw_nonneg hw_sum init P r,
    integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul]

/-- **Concrete Witness (`init = 2`, `P = IsSquare`, `R = 1`) for Absolute vs. Relative Location.**
For the standard fair six-sided die started at `init = 2` seeking perfect squares, rolling `2` on
the first throw reaches `4 = 2^2` with probability `1 / 6 > 0`, so `a_1 > 0` and
`L_1 = ∂_x F̄_1(1, 1)` differs strictly from the conditional expected displacement relative to `2`
(`L_1 - 2 = E[X_T - 2 | T ≤ 1]`). -/
theorem truncCondLocation_standard_isSquare_two_one_ne_displacement :
    0 < truncExitProb 6 (fun _ ↦ (1 / 6 : ℝ)) 2 IsSquare 1 ∧
      truncCondLocation 6 (fun _ ↦ (1 / 6 : ℝ)) 2 IsSquare 1 ≠
        ∫ ω, ((exitLocation IsSquare ω : ℝ) - 2)
          ∂condDiceLaw standardDiePMF 2 IsSquare 1 := by
  have hc4 : (inducteePoly 6 (fun _ ↦ (1 / 6 : ℝ)) 2 IsSquare 1).coeff 4 = 1 / 6 := by
    have hsq4 : IsSquare (4 : ℕ) := ⟨2, by norm_num⟩
    rw [coeff_inducteePoly_succ, ite_eq_left ⟨by decide, hsq4⟩, survivePoly_zero]
    have hmin : min 6 4 = 4 := by decide
    rw [hmin, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
    simp [Polynomial.coeff_X_pow]
  have hhit4 : hitProb (loadedDiePMF 6 (fun _ ↦ (1 / 6 : ℝ))
      standardWeights_nonneg standardWeights_sum) 2 IsSquare 1 4 = 1 / 6 := by
    rw [← coeff_inducteePoly_eq_hitProb, hc4]
  have ha_pos : 0 < truncExitProb 6 (fun _ ↦ (1 / 6 : ℝ)) 2 IsSquare 1 := by
    rw [truncExitProb_eq_prob_hittingRound_le 6 (fun _ ↦ (1 / 6 : ℝ))
      standardWeights_nonneg standardWeights_sum 2 IsSquare 1]
    have hsub : {ω : ℕ → ℕ | hittingRound IsSquare ω = ((1 : ℕ) : WithTop ℕ) ∧ ω 1 = 4} ⊆
        {ω | hittingRound IsSquare ω ≤ ((1 : ℕ) : WithTop ℕ)} :=
      fun _ h ↦ h.1.le
    have hle := measureReal_mono_ae_prob
      (μ := diceWalkLaw (loadedDiePMF 6 (fun _ ↦ (1 / 6 : ℝ))
        standardWeights_nonneg standardWeights_sum) 2)
      (Filter.Eventually.of_forall hsub)
    rw [← hitProb_def, hhit4] at hle
    linarith
  refine ⟨ha_pos, ?_⟩
  have hdisp := truncCondLocation_sub_init_eq_cond_displacement 6 (fun _ ↦ (1 / 6 : ℝ))
    standardWeights_nonneg standardWeights_sum 2 IsSquare 1 ha_pos
  rw [← standardDiePMF_eq_loaded] at hdisp
  norm_num at hdisp
  linarith

end SummationBoundsAndDisplacement

end

end Papers.arxiv_2302_00143
