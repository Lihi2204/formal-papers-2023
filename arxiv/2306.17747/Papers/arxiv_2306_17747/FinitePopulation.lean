module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Booker, Manuel Miranda, Jesús A. Moreno
   López, José María Ramos Fernández, Max Reddel, Valeria Widler, Filippo Zimmaro, Alberto
   Antonioni, The Anh Han, "Discriminatory or Samaritan -- which AI is needed for humanity? An
   Evolutionary Game Theory Analysis of Hybrid Human-AI populations", arXiv:2306.17747 (v2),
   https://arxiv.org/abs/2306.17747v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17747.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hybrid Human-AI Evolutionary Prisoner's Dilemma: Finite-Population Analysis

Formalization of the finite-population well-mixed analytical results of Booker et al.
(`arXiv:2306.17747v2`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- **Donation game specialization** (`isPrisonersDilemma_donation`, `donation_equal_gains`):
  reduction of the symmetric Prisoner's Dilemma `S < P < R < T` to `R = b - c`, `S = -c`,
  `T = b`, `P = 0` for `0 < c < b`.
- **Fermi rule identities** (`fermiProb_pos`, `fermiProb_lt_one`, `fermiProb_zero`,
  `fermiProb_add_symm`, `fermiProb_div_symm_eq_exp`, `fermiProb_sub_symm_eq_tanh`): positivity,
  neutral selection, symmetry, exponential ratio, and hyperbolic tangent difference identities.
- **Payoff expansions** (`humanVsAIPayoff_C_eq_delta`, `humanVsAIPayoff_D_eq_delta`,
  `coopPayoffFinite_eq_delta`, `defectPayoffFinite_eq_delta`, `payoffDiffFinite_C`,
  `payoffDiffFinite_D`, `payoffDiffFinite_IR`): Kronecker-delta and explicit three-case finite
  payoff formulas for Samaritan (`C`), Malicious (`D`), and Discriminatory (`IR`) AI.
- **Birth-death transition ratios & stationary distribution** (`transPlusHetero_eq_transPlus`,
  `transMinusHetero_eq_transMinus`, `transPlus_div_transMinus_C`, `transPlus_div_transMinus_D`,
  `transPlus_div_transMinus_IR`, `fixationRatio_eq_prod`, `stationary_dist_eigenvector`):
  homogeneous consistency, transition-rate ratios, product formula for `ρ_{D, C} / ρ_{C, D}`,
  and two-state small-mutation stationary distribution.
- **Fixation-ratio decomposition & risk dominance** (`prod_roleModel_C`, `prod_roleModel_D`,
  `sum_payoffDiff_eq_F`, `fixationRatio_ai_eq`, `riskDominanceH_pos_iff`,
  `stationaryCoopProb_gt_half_iff`): exact factorization
  `ρ_{D, C} / ρ_{C, D} = G_{AI} exp(β F_{AI})` and equivalence with `H_{AI}(N, M) > 0`.
- **Samaritan vs. Discriminatory AI comparison** (`roleModelFactorG_order`,
  `payoffSumFactorF_order`, `samaritan_vs_discriminatory_regime_switch`,
  `nonvacuity_witness_finite`): strict ordering of structural and payoff factors and the
  selection-intensity threshold `β*` where Samaritan AI outperforms Discriminatory AI for
  `β < β*` and Discriminatory AI outperforms Samaritan AI for `β > β*`.

## Source correspondence

- `sections/models_and_methods.tex:18`: `isPrisonersDilemma_donation`, `donation_equal_gains`.
- `sections/models_and_methods.tex:70-72`, `sections/results.tex:10, 143-144`: Fermi rule lemmas.
- `sections/models_and_methods.tex:103, 108`, `sections/results.tex:49-56, 76-83, 105-112`:
  payoff expansions and `payoffDiffFinite_{C,D,IR}`.
- `sections/models_and_methods.tex:118-119, 137-141`, `sections/results.tex:6-8, 36, 63, 92`,
  `sections/formulas.tex:5-9`: transition ratios, `fixationRatio_eq_prod`, and
  `stationary_dist_eigenvector`.
- `sections/results.tex:14-31, 44, 60, 71, 86, 100, 115, 128-131`, `sections/abstract.tex:5`:
  `fixationRatio_ai_eq`, `riskDominanceH_pos_iff`, `stationaryCoopProb_gt_half_iff`,
  factor orderings, and `samaritan_vs_discriminatory_regime_switch`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_17747

/-! ### 1. Donation game specialization -/

/-- Setting `R = b - c`, `S = -c`, `T = b`, `P = 0` with `0 < c < b` yields a valid Prisoner's
Dilemma (`S < P < R < T`). -/
theorem isPrisonersDilemma_donation {b c : ℝ} (hc : 0 < c) (hcb : c < b) :
    IsPrisonersDilemma (b - c) (-c) b 0 :=
  (isPrisonersDilemma_iff _ _ _ _).mpr ⟨by linarith, by linarith, by linarith⟩

/-- The donation game satisfies the equal-gains-from-switching condition `R + P = T + S`. -/
theorem donation_equal_gains (b c : ℝ) : (b - c) + 0 = b + (-c) := by
  ring

/-! ### 2. Fermi rule identities -/

/-- The Fermi imitation probability is strictly positive for all real parameters. -/
theorem fermiProb_pos (β fA fB : ℝ) : 0 < fermiProb β fA fB := by
  rw [fermiProb_def]
  positivity

/-- The Fermi imitation probability is strictly less than `1` for all real parameters. -/
theorem fermiProb_lt_one (β fA fB : ℝ) : fermiProb β fA fB < 1 := by
  rw [fermiProb_def]
  have hexp : 0 < Real.exp (-β * (fB - fA)) := Real.exp_pos _
  exact inv_lt_one_of_one_lt₀ (by linarith)

/-- Under neutral selection (`β = 0`), pairwise imitation occurs with probability `1 / 2`. -/
theorem fermiProb_zero (fA fB : ℝ) : fermiProb 0 fA fB = 1 / 2 := by
  rw [fermiProb_def]
  norm_num

/-- Complementary Fermi probabilities `p_{A, B} + p_{B, A}` sum to `1`. -/
theorem fermiProb_add_symm (β fA fB : ℝ) : fermiProb β fA fB + fermiProb β fB fA = 1 := by
  rw [fermiProb_def, fermiProb_def]
  have harg : -β * (fA - fB) = -(-β * (fB - fA)) := by ring
  rw [harg, Real.exp_neg]
  have hexp : Real.exp (-β * (fB - fA)) ≠ 0 := Real.exp_ne_zero _
  have h1 : 1 + Real.exp (-β * (fB - fA)) ≠ 0 := by positivity
  have h2 : 1 + (Real.exp (-β * (fB - fA)))⁻¹ ≠ 0 := by positivity
  field_simp
  ring

/-- The ratio of forward to backward Fermi imitation probabilities equals `exp(β (fB - fA))`. -/
theorem fermiProb_div_symm_eq_exp (β fA fB : ℝ) :
    fermiProb β fA fB / fermiProb β fB fA = Real.exp (β * (fB - fA)) := by
  rw [fermiProb_def, fermiProb_def]
  have harg1 : -β * (fB - fA) = -(β * (fB - fA)) := by ring
  have harg2 : -β * (fA - fB) = β * (fB - fA) := by ring
  rw [harg1, harg2, Real.exp_neg]
  have hexp : Real.exp (β * (fB - fA)) ≠ 0 := Real.exp_ne_zero _
  have h1 : 1 + (Real.exp (β * (fB - fA)))⁻¹ ≠ 0 := by positivity
  have h2 : 1 + Real.exp (β * (fB - fA)) ≠ 0 := by positivity
  field_simp
  ring

/-- The net Fermi imitation bias `p_{A, B} - p_{B, A}` equals `tanh(β (fB - fA) / 2)`. -/
theorem fermiProb_sub_symm_eq_tanh (β fA fB : ℝ) :
    fermiProb β fA fB - fermiProb β fB fA = Real.tanh (β * (fB - fA) / 2) := by
  rw [fermiProb_def, fermiProb_def, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  set y : ℝ := β * (fB - fA) / 2
  have h1 : -β * (fB - fA) = -y + -y := by simp [y]; ring
  have h2 : -β * (fA - fB) = y + y := by simp [y]; ring
  rw [h1, h2, Real.exp_add, Real.exp_add, Real.exp_neg]
  have he1 : Real.exp y ≠ 0 := Real.exp_ne_zero y
  have hd1 : 1 + (Real.exp y)⁻¹ * (Real.exp y)⁻¹ ≠ 0 := by positivity
  have hd2 : 1 + Real.exp y * Real.exp y ≠ 0 := by positivity
  have hd3 : (Real.exp y + (Real.exp y)⁻¹) / 2 ≠ 0 := by positivity
  field_simp
  ring

/-! ### 3. Kronecker-delta payoff expansions & explicit 3-case finite payoffs -/

/-- Kronecker-delta expansion of a human cooperator's payoff against an AI agent. -/
theorem humanVsAIPayoff_C_eq_delta (R S T P : ℝ) (ai : AIStrategy) :
    humanVsAIPayoff R S T P ai .C =
      kroneckerDelta ai .C * R + kroneckerDelta ai .D * S + kroneckerDelta ai .IR * R := by
  cases ai <;> simp

/-- Kronecker-delta expansion of a human defector's payoff against an AI agent. -/
theorem humanVsAIPayoff_D_eq_delta (R S T P : ℝ) (ai : AIStrategy) :
    humanVsAIPayoff R S T P ai .D =
      kroneckerDelta ai .C * T + kroneckerDelta ai .D * P + kroneckerDelta ai .IR * P := by
  cases ai <;> simp

/-- Kronecker-delta form of the well-mixed human cooperator payoff `Π_C(k)`. -/
theorem coopPayoffFinite_eq_delta (R S T P : ℝ) (ai : AIStrategy) (N M k : ℕ) :
    coopPayoffFinite R S T P ai N M k =
      (((k : ℝ) - 1) * R + ((N : ℝ) - (k : ℝ)) * S +
        (M : ℝ) * (kroneckerDelta ai .C * R + kroneckerDelta ai .D * S +
          kroneckerDelta ai .IR * R)) / ((N : ℝ) + (M : ℝ) - 1) := by
  rw [coopPayoffFinite_def, humanVsAIPayoff_C_eq_delta]

/-- Kronecker-delta form of the well-mixed human defector payoff `Π_D(k)`. -/
theorem defectPayoffFinite_eq_delta (R S T P : ℝ) (ai : AIStrategy) (N M k : ℕ) :
    defectPayoffFinite R S T P ai N M k =
      ((k : ℝ) * T + ((N : ℝ) - (k : ℝ) - 1) * P +
        (M : ℝ) * (kroneckerDelta ai .C * T + kroneckerDelta ai .D * P +
          kroneckerDelta ai .IR * P)) / ((N : ℝ) + (M : ℝ) - 1) := by
  rw [defectPayoffFinite_def, humanVsAIPayoff_D_eq_delta]

/-- Explicit finite-population payoff difference `Δf_C(k) = Π_C(k) - Π_D(k)` under Samaritan AI. -/
theorem payoffDiffFinite_C (R S T P : ℝ) (N M k : ℕ) :
    payoffDiffFinite R S T P .C N M k =
      (1 / ((N : ℝ) + (M : ℝ) - 1)) *
        ((k : ℝ) * (R - T) + ((N : ℝ) - (k : ℝ)) * (S - P) + (P - R) + (M : ℝ) * (R - T)) := by
  rw [payoffDiffFinite_def, coopPayoffFinite_def, defectPayoffFinite_def]
  simp only [humanVsAIPayoff_C, pdPayoff_C_C, pdPayoff_D_C]
  ring

/-- Explicit finite-population payoff difference `Δf_D(k) = Π_C(k) - Π_D(k)` under Malicious AI. -/
theorem payoffDiffFinite_D (R S T P : ℝ) (N M k : ℕ) :
    payoffDiffFinite R S T P .D N M k =
      (1 / ((N : ℝ) + (M : ℝ) - 1)) *
        ((k : ℝ) * (R - T) + ((N : ℝ) - (k : ℝ)) * (S - P) + (P - R) + (M : ℝ) * (S - P)) := by
  rw [payoffDiffFinite_def, coopPayoffFinite_def, defectPayoffFinite_def]
  simp only [humanVsAIPayoff_D, pdPayoff_C_D, pdPayoff_D_D]
  ring

/-- Explicit finite-population payoff difference `Δf_{IR}(k) = Π_C(k) - Π_D(k)` under
Discriminatory AI. -/
theorem payoffDiffFinite_IR (R S T P : ℝ) (N M k : ℕ) :
    payoffDiffFinite R S T P .IR N M k =
      (1 / ((N : ℝ) + (M : ℝ) - 1)) *
        ((k : ℝ) * (R - T) + ((N : ℝ) - (k : ℝ)) * (S - P) + (P - R) + (M : ℝ) * (R - P)) := by
  rw [payoffDiffFinite_def, coopPayoffFinite_def, defectPayoffFinite_def]
  simp only [humanVsAIPayoff_IR, pdPayoff_C_C, pdPayoff_D_D]
  ring

/-! ### 4. Transition rate ratios & heterogeneous-tolerance consistency -/

/-- When human and AI imitation intensities coincide (`βH = βAI = β`), the heterogeneous upward
transition rate reduces to `transPlus`. -/
theorem transPlusHetero_eq_transPlus (R S T P β : ℝ) (ai : AIStrategy) (N M k : ℕ) :
    transPlusHetero R S T P β β ai N M k = transPlus R S T P β ai N M k := by
  rw [transPlusHetero_def, transPlus_def]
  ring

/-- When human and AI imitation intensities coincide (`βH = βAI = β`), the heterogeneous downward
transition rate reduces to `transMinus`. -/
theorem transMinusHetero_eq_transMinus (R S T P β : ℝ) (ai : AIStrategy) (N M k : ℕ) :
    transMinusHetero R S T P β β ai N M k = transMinus R S T P β ai N M k := by
  rw [transMinusHetero_def, transMinus_def]
  ring

private lemma cast_nat_pos_of_one_le {n : ℕ} (hn : 1 ≤ n) : (0 : ℝ) < (n : ℝ) :=
  Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)

private lemma cast_sub_pos {k N : ℕ} (hkN : k < N) : (0 : ℝ) < (N : ℝ) - (k : ℝ) := by
  have : (k : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hkN
  linarith

private lemma trans_ratio_algebra {N M k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N)
    {a b fC fD β : ℝ} (hb : b ≠ 0) :
    (((N : ℝ) - (k : ℝ)) / (N : ℝ)) * (a / ((N : ℝ) + (M : ℝ))) * fermiProb β fD fC /
      (((k : ℝ) / (N : ℝ)) * (b / ((N : ℝ) + (M : ℝ))) * fermiProb β fC fD) =
    (((N : ℝ) - (k : ℝ)) / (k : ℝ)) * (a / b) * Real.exp (β * (fC - fD)) := by
  have hN : (N : ℝ) ≠ 0 := (cast_nat_pos_of_one_le (le_trans hk1 hkN.le)).ne'
  have hk : (k : ℝ) ≠ 0 := (cast_nat_pos_of_one_le hk1).ne'
  have hNk : (N : ℝ) - (k : ℝ) ≠ 0 := (cast_sub_pos hkN).ne'
  have hNM : (N : ℝ) + (M : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (N : ℝ) := cast_nat_pos_of_one_le (le_trans hk1 hkN.le)
    positivity
  have hf1 : fermiProb β fC fD ≠ 0 := (fermiProb_pos _ _ _).ne'
  rw [← fermiProb_div_symm_eq_exp]
  field_simp

/-- Birth-death transition ratio `T^+(k) / T^-(k)` under Samaritan AI (`AI = C`). -/
theorem transPlus_div_transMinus_C (R S T P β : ℝ) {N M k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N) :
    transPlus R S T P β .C N M k / transMinus R S T P β .C N M k =
      (((k : ℝ) + (M : ℝ)) / (k : ℝ)) * Real.exp (β * payoffDiffFinite R S T P .C N M k) := by
  rw [transPlus_def, transMinus_def, payoffDiffFinite_def]
  simp only [kroneckerDelta_of_ne (by decide : AIStrategy.C ≠ .IR), kroneckerDelta_self,
    sub_self, zero_mul, sub_zero, one_mul, add_zero]
  have hNk : (N : ℝ) - (k : ℝ) ≠ 0 := (cast_sub_pos hkN).ne'
  have hk : (k : ℝ) ≠ 0 := (cast_nat_pos_of_one_le hk1).ne'
  have h := trans_ratio_algebra (M := M) hk1 hkN hNk
    (a := (k : ℝ) + (M : ℝ)) (fC := coopPayoffFinite R S T P .C N M k)
    (fD := defectPayoffFinite R S T P .C N M k) (β := β)
  rw [h]
  field_simp

/-- Birth-death transition ratio `T^+(k) / T^-(k)` under Malicious AI (`AI = D`). -/
theorem transPlus_div_transMinus_D (R S T P β : ℝ) {N M k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N) :
    transPlus R S T P β .D N M k / transMinus R S T P β .D N M k =
      (((N : ℝ) - (k : ℝ)) / ((N : ℝ) - (k : ℝ) + (M : ℝ))) *
        Real.exp (β * payoffDiffFinite R S T P .D N M k) := by
  rw [transPlus_def, transMinus_def, payoffDiffFinite_def]
  simp only [kroneckerDelta_of_ne (by decide : AIStrategy.D ≠ .IR),
    kroneckerDelta_of_ne (by decide : AIStrategy.D ≠ .C), sub_zero, zero_mul, add_zero, one_mul]
  have hk : (k : ℝ) ≠ 0 := (cast_nat_pos_of_one_le hk1).ne'
  have hNkM : (N : ℝ) - (k : ℝ) + (M : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (N : ℝ) - (k : ℝ) := cast_sub_pos hkN
    positivity
  have h := trans_ratio_algebra (M := M) hk1 hkN hNkM
    (a := (k : ℝ)) (fC := coopPayoffFinite R S T P .D N M k)
    (fD := defectPayoffFinite R S T P .D N M k) (β := β)
  rw [h]
  field_simp

/-- Birth-death transition ratio `T^+(k) / T^-(k)` under Discriminatory AI (`AI = IR`). -/
theorem transPlus_div_transMinus_IR (R S T P β : ℝ) {N M k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N) :
    transPlus R S T P β .IR N M k / transMinus R S T P β .IR N M k =
      Real.exp (β * payoffDiffFinite R S T P .IR N M k) := by
  rw [transPlus_def, transMinus_def, payoffDiffFinite_def]
  simp only [kroneckerDelta_self, kroneckerDelta_of_ne (by decide : AIStrategy.IR ≠ .C),
    sub_self, zero_mul, add_zero]
  have hNk : (N : ℝ) - (k : ℝ) ≠ 0 := (cast_sub_pos hkN).ne'
  have hk : (k : ℝ) ≠ 0 := (cast_nat_pos_of_one_le hk1).ne'
  have h := trans_ratio_algebra (M := M) hk1 hkN hNk
    (a := (k : ℝ)) (fC := coopPayoffFinite R S T P .IR N M k)
    (fD := defectPayoffFinite R S T P .IR N M k) (β := β)
  rw [h]
  field_simp

private lemma transPlus_pos_of_mem {R S T P β : ℝ} {ai : AIStrategy} {N M k : ℕ}
    (hk1 : 1 ≤ k) (hkN : k < N) : 0 < transPlus R S T P β ai N M k := by
  rw [transPlus_def]
  have hN : (0 : ℝ) < (N : ℝ) := cast_nat_pos_of_one_le (le_trans hk1 hkN.le)
  have hk : (0 : ℝ) < (k : ℝ) := cast_nat_pos_of_one_le hk1
  have hNk : (0 : ℝ) < (N : ℝ) - (k : ℝ) := cast_sub_pos hkN
  have hNM : (0 : ℝ) < (N : ℝ) + (M : ℝ) := by positivity
  have hf : 0 < fermiProb β (defectPayoffFinite R S T P ai N M k)
      (coopPayoffFinite R S T P ai N M k) := fermiProb_pos _ _ _
  have hnonneg : 0 ≤ (1 - kroneckerDelta ai .IR) * kroneckerDelta ai .C * (M : ℝ) := by
    cases ai <;> simp
  have hnum : 0 < (k : ℝ) + (1 - kroneckerDelta ai .IR) * kroneckerDelta ai .C * (M : ℝ) := by
    linarith
  positivity

private lemma transMinus_pos_of_mem {R S T P β : ℝ} {ai : AIStrategy} {N M k : ℕ}
    (hk1 : 1 ≤ k) (hkN : k < N) : 0 < transMinus R S T P β ai N M k := by
  rw [transMinus_def]
  have hN : (0 : ℝ) < (N : ℝ) := cast_nat_pos_of_one_le (le_trans hk1 hkN.le)
  have hk : (0 : ℝ) < (k : ℝ) := cast_nat_pos_of_one_le hk1
  have hNk : (0 : ℝ) < (N : ℝ) - (k : ℝ) := cast_sub_pos hkN
  have hNM : (0 : ℝ) < (N : ℝ) + (M : ℝ) := by positivity
  have hf : 0 < fermiProb β (coopPayoffFinite R S T P ai N M k)
      (defectPayoffFinite R S T P ai N M k) := fermiProb_pos _ _ _
  have hnonneg : 0 ≤ (1 - kroneckerDelta ai .IR) * (1 - kroneckerDelta ai .C) * (M : ℝ) := by
    cases ai <;> simp
  have hnum : 0 < ((N : ℝ) - (k : ℝ)) +
      (1 - kroneckerDelta ai .IR) * (1 - kroneckerDelta ai .C) * (M : ℝ) := by
    linarith
  positivity

/-! ### 5. General birth-death fixation ratio & 2-state stationary distribution -/

private lemma prod_ico_reflect {n i : ℕ} (hi : i < n) (a : ℕ → ℝ) :
    (∏ k ∈ Finset.Ico (i + 1) n, a (k + 1)) = ∏ j ∈ Finset.range (n - 1 - i), a (n - j) := by
  refine Finset.prod_bij (fun k _ ↦ n - 1 - k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Ico] at hk
    rw [Finset.mem_range]
    omega
  · intro k1 hk1 k2 hk2 h
    rw [Finset.mem_Ico] at hk1 hk2
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    refine ⟨n - 1 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    rw [Finset.mem_Ico] at hk
    congr 1
    omega

private lemma prod_range_reflect_shift (n : ℕ) (a : ℕ → ℝ) :
    (∏ k ∈ Finset.range n, a (k + 1)) = ∏ j ∈ Finset.range n, a (n - j) := by
  rw [← Finset.prod_range_reflect (fun j ↦ a (j + 1)) n]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  congr 1
  omega

private lemma prod_mul_fixation_denom {n : ℕ} {a : ℕ → ℝ}
    (ha : ∀ k ∈ Finset.range n, a (k + 1) ≠ 0) :
    (∏ k ∈ Finset.range n, a (k + 1)) *
      (1 + ∑ i ∈ Finset.range n, ∏ j ∈ Finset.range (i + 1), (a (j + 1))⁻¹) =
    1 + ∑ i ∈ Finset.range n, ∏ j ∈ Finset.range (i + 1), a (n - j) := by
  cases n with
  | zero => simp
  | succ m =>
    set P : ℝ := ∏ k ∈ Finset.range (m + 1), a (k + 1)
    rw [mul_add, mul_one, Finset.mul_sum, Finset.sum_range_succ, Finset.sum_range_succ]
    have hlast : P * (∏ j ∈ Finset.range (m + 1), (a (j + 1))⁻¹) = 1 := by
      dsimp [P]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun k hk ↦ ?_
      exact mul_inv_cancel₀ (ha k hk)
    have hmid :
        (∑ i ∈ Finset.range m, P * ∏ j ∈ Finset.range (i + 1), (a (j + 1))⁻¹) =
          ∑ i ∈ Finset.range m, ∏ j ∈ Finset.range (i + 1), a (m + 1 - j) := by
      have hterm : ∀ i ∈ Finset.range m,
          P * (∏ j ∈ Finset.range (i + 1), (a (j + 1))⁻¹) =
            ∏ j ∈ Finset.range (m - i), a (m + 1 - j) := by
        intro i hi
        rw [Finset.mem_range] at hi
        dsimp [P]
        rw [← Finset.prod_range_mul_prod_Ico _ (by omega : i + 1 ≤ m + 1), mul_assoc,
          mul_comm (∏ k ∈ Finset.Ico (i + 1) (m + 1), a (k + 1)), ← mul_assoc]
        have hcancel :
            (∏ k ∈ Finset.range (i + 1), a (k + 1)) *
              (∏ j ∈ Finset.range (i + 1), (a (j + 1))⁻¹) = 1 := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_eq_one fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          exact mul_inv_cancel₀ (ha k (Finset.mem_range.mpr (by omega)))
        rw [hcancel, one_mul]
        have hsub : m + 1 - 1 - i = m - i := by omega
        simpa [hsub] using prod_ico_reflect (by omega : i < m + 1) a
      rw [Finset.sum_congr rfl hterm,
        ← Finset.sum_range_reflect (fun i ↦ ∏ j ∈ Finset.range (i + 1), a (m + 1 - j)) m]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      congr 2
      omega
    have hfirst : P = ∏ j ∈ Finset.range (m + 1), a (m + 1 - j) :=
      prod_range_reflect_shift (m + 1) a
    rw [hlast, hmid, ← hfirst]
    ring

/-- General birth-death fixation ratio identity
`ρ_{D, C} / ρ_{C, D} = ∏_{k=1}^{N-1} T^+(k) / T^-(k)`. -/
theorem fixationRatio_eq_prod (tPlus tMinus : ℕ → ℝ) (N : ℕ)
    (hpos : ∀ k, 1 ≤ k → k < N → 0 < tPlus k ∧ 0 < tMinus k) :
    fixationRatio tPlus tMinus N =
      ∏ k ∈ Finset.range (N - 1), (tPlus (k + 1) / tMinus (k + 1)) := by
  rw [fixationRatio_def, fixationProbDC_def, fixationProbCD_def]
  set n : ℕ := N - 1
  let a : ℕ → ℝ := fun k ↦ tPlus k / tMinus k
  have ha_pos : ∀ k ∈ Finset.range n, 0 < a (k + 1) := by
    intro k hk
    rw [Finset.mem_range] at hk
    obtain ⟨hp, hm⟩ := hpos (k + 1) (by omega) (by omega)
    exact div_pos hp hm
  have hrewrite_dc :
      (1 + ∑ i ∈ Finset.range n, ∏ j ∈ Finset.range (i + 1), (tMinus (j + 1) / tPlus (j + 1))) =
        1 + ∑ i ∈ Finset.range n, ∏ j ∈ Finset.range (i + 1), (a (j + 1))⁻¹ := by
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    simp [a, inv_div]
  have hrewrite_cd :
      (1 + ∑ i ∈ Finset.range n, ∏ j ∈ Finset.range (i + 1),
          (tPlus (N - 1 - j) / tMinus (N - 1 - j))) =
        1 + ∑ i ∈ Finset.range n, ∏ j ∈ Finset.range (i + 1), a (n - j) := rfl
  rw [hrewrite_dc, hrewrite_cd]
  set D_DC : ℝ := 1 + ∑ i ∈ Finset.range n, ∏ j ∈ Finset.range (i + 1), (a (j + 1))⁻¹
  set D_CD : ℝ := 1 + ∑ i ∈ Finset.range n, ∏ j ∈ Finset.range (i + 1), a (n - j)
  set P : ℝ := ∏ k ∈ Finset.range n, a (k + 1)
  have hD_DC_pos : 0 < D_DC := by
    dsimp [D_DC]
    have hsum : 0 ≤ ∑ i ∈ Finset.range n, ∏ j ∈ Finset.range (i + 1), (a (j + 1))⁻¹ := by
      refine Finset.sum_nonneg fun i hi ↦ Finset.prod_nonneg fun j hj ↦ ?_
      rw [Finset.mem_range] at hi hj
      exact inv_nonneg.mpr (ha_pos j (Finset.mem_range.mpr (by omega))).le
    linarith
  have hD_CD_pos : 0 < D_CD := by
    dsimp [D_CD]
    have hsum : 0 ≤ ∑ i ∈ Finset.range n, ∏ j ∈ Finset.range (i + 1), a (n - j) := by
      refine Finset.sum_nonneg fun i hi ↦ Finset.prod_nonneg fun j hj ↦ ?_
      rw [Finset.mem_range] at hi hj
      have hidx : n - 1 - j ∈ Finset.range n := Finset.mem_range.mpr (by omega)
      have heq : n - 1 - j + 1 = n - j := by omega
      simpa [heq] using (ha_pos (n - 1 - j) hidx).le
    linarith
  have hrel : P * D_DC = D_CD := prod_mul_fixation_denom fun k hk ↦ (ha_pos k hk).ne'
  have hD_DC_ne : D_DC ≠ 0 := hD_DC_pos.ne'
  have hD_CD_ne : D_CD ≠ 0 := hD_CD_pos.ne'
  rw [inv_div_inv]
  exact (div_eq_iff hD_DC_ne).mpr hrel.symm

/-- For `r = fixationRatio tPlus tMinus N > 0`, `(v_C, v_D) = (r / (1 + r), 1 / (1 + r))` is a
probability distribution forming a stationary left eigenvector of the two-state transition matrix
`[[1 - ρ_{C,D}, ρ_{C,D}], [ρ_{D,C}, 1 - ρ_{D,C}]]`. -/
theorem stationary_dist_eigenvector (tPlus tMinus : ℕ → ℝ) (N : ℕ)
    (hCD : 0 < fixationProbCD tPlus tMinus N) (hr : 0 < fixationRatio tPlus tMinus N) :
    let r := fixationRatio tPlus tMinus N
    let v_C := r / (1 + r)
    let v_D := 1 / (1 + r)
    let ρ_DC := fixationProbDC tPlus tMinus N
    let ρ_CD := fixationProbCD tPlus tMinus N
    v_C + v_D = 1 ∧
      (1 - ρ_CD) * v_C + ρ_DC * v_D = v_C ∧
      ρ_CD * v_C + (1 - ρ_DC) * v_D = v_D := by
  dsimp only
  set r := fixationRatio tPlus tMinus N
  set ρ_DC := fixationProbDC tPlus tMinus N
  set ρ_CD := fixationProbCD tPlus tMinus N
  have hr_def : r = ρ_DC / ρ_CD := fixationRatio_def tPlus tMinus N
  have hρ_DC : ρ_DC = r * ρ_CD := by
    rw [hr_def, div_mul_cancel₀ _ hCD.ne']
  have h1r : 1 + r ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    ring
  · rw [hρ_DC]
    field_simp
    ring
  · rw [hρ_DC]
    field_simp
    ring

/-! ### 6. Closed-form decomposition & risk dominance -/

private lemma prod_roleModel_C_aux (n M : ℕ) :
    (∏ k ∈ Finset.range n, (((k + 1 : ℝ) + (M : ℝ)) / (k + 1 : ℝ))) =
      ((n + M).factorial : ℝ) / ((n.factorial : ℝ) * (M.factorial : ℝ)) := by
  induction n with
  | zero =>
    have hM : (M.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
    simp [div_self hM]
  | succ m ih =>
    rw [Finset.prod_range_succ, ih]
    have hm1 : (m + 1 + M).factorial = (m + 1 + M) * (m + M).factorial := by
      have : m + 1 + M = (m + M) + 1 := by omega
      rw [this, Nat.factorial_succ]
    have hm2 : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
    rw [hm1, hm2]
    push_cast
    have hf1 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hf2 : (M.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
    have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp

/-- Closed-form structural role-model factor `G_C(N, M) = (N - 1 + M)! / ((N - 1)! M!)`. -/
theorem prod_roleModel_C {N : ℕ} (_hN : 2 ≤ N) (M : ℕ) :
    (∏ k ∈ Finset.range (N - 1), (((k + 1 : ℝ) + (M : ℝ)) / (k + 1 : ℝ))) =
      roleModelFactorG .C N M := by
  rw [roleModelFactorG_C]
  exact prod_roleModel_C_aux (N - 1) M

/-- Closed-form structural role-model factor `G_D(N, M) = (N - 1)! M! / (N - 1 + M)!`. -/
theorem prod_roleModel_D {N : ℕ} (hN : 2 ≤ N) (M : ℕ) :
    (∏ k ∈ Finset.range (N - 1),
      (((N : ℝ) - (k + 1 : ℝ)) / ((N : ℝ) - (k + 1 : ℝ) + (M : ℝ)))) =
        roleModelFactorG .D N M := by
  have hrefl :
      (∏ k ∈ Finset.range (N - 1),
        (((N : ℝ) - (k + 1 : ℝ)) / ((N : ℝ) - (k + 1 : ℝ) + (M : ℝ)))) =
      ∏ k ∈ Finset.range (N - 1), (((k + 1 : ℝ)) / ((k + 1 : ℝ) + (M : ℝ))) := by
    rw [← Finset.prod_range_reflect
      (fun k ↦ (((k + 1 : ℝ)) / ((k + 1 : ℝ) + (M : ℝ)))) (N - 1)]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hidx : (N - 1 - 1 - k : ℕ) + 1 = N - (k + 1) := by omega
    have hcast : ((N - 1 - 1 - k : ℕ) : ℝ) + 1 = (N : ℝ) - (k + 1 : ℝ) := by
      have h1 : (((N - 1 - 1 - k + 1 : ℕ)) : ℝ) = ((N - (k + 1) : ℕ) : ℝ) := by rw [hidx]
      rw [Nat.cast_add, Nat.cast_one] at h1
      rw [h1, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    simp [hcast]
  rw [hrefl]
  have hinv :
      (∏ k ∈ Finset.range (N - 1), (((k + 1 : ℝ)) / ((k + 1 : ℝ) + (M : ℝ)))) =
        (∏ k ∈ Finset.range (N - 1), (((k + 1 : ℝ) + (M : ℝ)) / (k + 1 : ℝ)))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [inv_div]
  rw [hinv, prod_roleModel_C hN M, roleModelFactorG_C, roleModelFactorG_D, inv_div]

private lemma sum_nat_succ_cast (n : ℕ) :
    (∑ k ∈ Finset.range n, ((k + 1 : ℝ))) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_linear_payoff_aux {N : ℕ} (hN : 2 ≤ N) (R S T P M extra : ℝ) :
    (∑ k ∈ Finset.range (N - 1),
      (1 / ((N : ℝ) + (M : ℝ) - 1)) *
        (((k + 1 : ℝ)) * (R - T) + ((N : ℝ) - (k + 1 : ℝ)) * (S - P) +
          (P - R) + (M : ℝ) * extra)) =
    (((N : ℝ) - 1) / ((N : ℝ) + (M : ℝ) - 1)) *
      (((P - R) + (N : ℝ) * (S - P) + (M : ℝ) * extra) + (R + P - T - S) * ((N : ℝ) / 2)) := by
  have hsplit : ∀ k ∈ Finset.range (N - 1),
      ((k + 1 : ℝ)) * (R - T) + ((N : ℝ) - (k + 1 : ℝ)) * (S - P) + (P - R) + (M : ℝ) * extra =
        (R - T - (S - P)) * (k + 1 : ℝ) + ((N : ℝ) * (S - P) + (P - R) + (M : ℝ) * extra) := by
    intro k _
    ring
  rw [← Finset.mul_sum, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_nat_succ_cast, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hNcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hNcast]
  ring

/-- Cumulative payoff-difference identity `∑_{k=1}^{N-1} Δf_{AI}(k) = F_{AI}(N, M)`. -/
theorem sum_payoffDiff_eq_F (R S T P : ℝ) (ai : AIStrategy) {N : ℕ} (hN : 2 ≤ N) (M : ℕ) :
    (∑ k ∈ Finset.range (N - 1), payoffDiffFinite R S T P ai N M (k + 1)) =
      payoffSumFactorF R S T P ai N M := by
  cases ai
  · simp only [payoffDiffFinite_C, payoffSumFactorF_C, Nat.cast_add, Nat.cast_one]
    exact sum_linear_payoff_aux hN R S T P M (R - T)
  · simp only [payoffDiffFinite_D, payoffSumFactorF_D, Nat.cast_add, Nat.cast_one]
    exact sum_linear_payoff_aux hN R S T P M (S - P)
  · simp only [payoffDiffFinite_IR, payoffSumFactorF_IR, Nat.cast_add, Nat.cast_one]
    exact sum_linear_payoff_aux hN R S T P M (R - P)

/-- Closed-form fixation ratio decomposition
`ρ_{D, C} / ρ_{C, D} = G_{AI}(N, M) exp(β F_{AI}(N, M))`. -/
theorem fixationRatio_ai_eq (R S T P β : ℝ) (ai : AIStrategy) {N : ℕ} (hN : 2 ≤ N) (M : ℕ) :
    fixationRatio (transPlus R S T P β ai N M) (transMinus R S T P β ai N M) N =
      roleModelFactorG ai N M * Real.exp (β * payoffSumFactorF R S T P ai N M) := by
  rw [fixationRatio_eq_prod _ _ N fun k hk1 hkN ↦ ⟨transPlus_pos_of_mem hk1 hkN,
    transMinus_pos_of_mem hk1 hkN⟩]
  cases ai
  · have hterm : ∀ k ∈ Finset.range (N - 1),
        transPlus R S T P β .C N M (k + 1) / transMinus R S T P β .C N M (k + 1) =
          (((k + 1 : ℝ) + (M : ℝ)) / (k + 1 : ℝ)) *
            Real.exp (β * payoffDiffFinite R S T P .C N M (k + 1)) := by
      intro k hk
      rw [Finset.mem_range] at hk
      simpa [Nat.cast_add, Nat.cast_one] using
        transPlus_div_transMinus_C R S T P β (by omega : 1 ≤ k + 1) (by omega : k + 1 < N)
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, prod_roleModel_C hN M,
      ← Real.exp_sum, ← Finset.mul_sum, sum_payoffDiff_eq_F R S T P .C hN M]
  · have hterm : ∀ k ∈ Finset.range (N - 1),
        transPlus R S T P β .D N M (k + 1) / transMinus R S T P β .D N M (k + 1) =
          (((N : ℝ) - (k + 1 : ℝ)) / ((N : ℝ) - (k + 1 : ℝ) + (M : ℝ))) *
            Real.exp (β * payoffDiffFinite R S T P .D N M (k + 1)) := by
      intro k hk
      rw [Finset.mem_range] at hk
      simpa [Nat.cast_add, Nat.cast_one] using
        transPlus_div_transMinus_D R S T P β (by omega : 1 ≤ k + 1) (by omega : k + 1 < N)
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, prod_roleModel_D hN M,
      ← Real.exp_sum, ← Finset.mul_sum, sum_payoffDiff_eq_F R S T P .D hN M]
  · have hterm : ∀ k ∈ Finset.range (N - 1),
        transPlus R S T P β .IR N M (k + 1) / transMinus R S T P β .IR N M (k + 1) =
          Real.exp (β * payoffDiffFinite R S T P .IR N M (k + 1)) := by
      intro k hk
      rw [Finset.mem_range] at hk
      exact transPlus_div_transMinus_IR R S T P β (by omega : 1 ≤ k + 1) (by omega : k + 1 < N)
    rw [Finset.prod_congr rfl hterm, roleModelFactorG_IR, one_mul, ← Real.exp_sum,
      ← Finset.mul_sum, sum_payoffDiff_eq_F R S T P .IR hN M]

private lemma roleModelFactorG_pos (ai : AIStrategy) (N M : ℕ) :
    0 < roleModelFactorG ai N M := by
  cases ai
  · rw [roleModelFactorG_C]
    have h1 : (0 : ℝ) < ((N - 1 + M).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have h2 : (0 : ℝ) < ((N - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have h3 : (0 : ℝ) < (M.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  · rw [roleModelFactorG_D]
    have h1 : (0 : ℝ) < ((N - 1 + M).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have h2 : (0 : ℝ) < ((N - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have h3 : (0 : ℝ) < (M.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  · rw [roleModelFactorG_IR]
    exact zero_lt_one

/-- Cooperation is risk dominant (`ρ_{D, C} / ρ_{C, D} > 1`) if and only if `H_{AI}(N, M) > 0`. -/
theorem riskDominanceH_pos_iff (R S T P β : ℝ) (ai : AIStrategy) {N : ℕ} (hN : 2 ≤ N) (M : ℕ) :
    0 < riskDominanceH R S T P β ai N M ↔
      1 < fixationRatio (transPlus R S T P β ai N M) (transMinus R S T P β ai N M) N := by
  rw [fixationRatio_ai_eq R S T P β ai hN M, ← Real.one_lt_exp_iff, riskDominanceH_def,
    Real.log_inv, sub_neg_eq_add, add_comm, Real.exp_add,
    Real.exp_log (roleModelFactorG_pos ai N M)]

/-- The stationary cooperation probability exceeds `1 / 2` if and only if `H_{AI}(N, M) > 0`. -/
theorem stationaryCoopProb_gt_half_iff (R S T P β : ℝ) (ai : AIStrategy) {N : ℕ} (hN : 2 ≤ N)
    (M : ℕ) :
    1 / 2 < stationaryCoopProb (transPlus R S T P β ai N M) (transMinus R S T P β ai N M) N ↔
      0 < riskDominanceH R S T P β ai N M := by
  rw [stationaryCoopProb_def, riskDominanceH_pos_iff R S T P β ai hN M]
  set r := fixationRatio (transPlus R S T P β ai N M) (transMinus R S T P β ai N M) N
  have hr : 0 < r := by
    dsimp [r]
    rw [fixationRatio_ai_eq R S T P β ai hN M]
    exact mul_pos (roleModelFactorG_pos ai N M) (Real.exp_pos _)
  have h1r : 0 < 1 + r := by linarith
  rw [div_lt_div_iff₀ zero_lt_two h1r]
  constructor <;> intro h <;> linarith

/-! ### 7. Comparative theorems: Samaritan vs. Discriminatory AI -/

private lemma one_lt_prod_roleModel_C {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M) :
    1 < ∏ k ∈ Finset.range n, (((k + 1 : ℝ) + (M : ℝ)) / (k + 1 : ℝ)) := by
  have hM' : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
  induction n with
  | zero => omega
  | succ m ih =>
    rw [Finset.prod_range_succ]
    have hlast : 1 < (((m : ℝ) + 1 + (M : ℝ)) / ((m : ℝ) + 1)) := by
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      rw [one_lt_div hm]
      linarith
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp only [Finset.range_zero, Finset.prod_empty, Nat.cast_zero, zero_add, one_mul]
      simpa using hlast
    · have hih := ih hm_pos
      nlinarith

/-- Structural role-model factor ordering `G_D(N, M) < G_{IR}(N, M) < G_C(N, M)` for `N ≥ 2`,
`M ≥ 1`. -/
theorem roleModelFactorG_order {N M : ℕ} (hN : 2 ≤ N) (hM : 1 ≤ M) :
    roleModelFactorG .D N M < roleModelFactorG .IR N M ∧
      roleModelFactorG .IR N M < roleModelFactorG .C N M := by
  have hGC : 1 < roleModelFactorG .C N M := by
    rw [← prod_roleModel_C hN M]
    exact one_lt_prod_roleModel_C (by omega) hM
  have hGD : roleModelFactorG .D N M = (roleModelFactorG .C N M)⁻¹ := by
    rw [roleModelFactorG_D, roleModelFactorG_C, inv_div]
  rw [roleModelFactorG_IR, hGD]
  exact ⟨inv_lt_one_of_one_lt₀ hGC, hGC⟩

/-- In any Prisoner's Dilemma (`S < P < R < T`) with `N ≥ 2` and `M ≥ 1`, both Malicious AI and
Samaritan AI yield strictly smaller cumulative payoff advantage than Discriminatory AI:
`F_D(N, M) < F_{IR}(N, M)` and `F_C(N, M) < F_{IR}(N, M)`. Moreover, `F_D(N, M) < F_C(N, M)` holds
precisely when `T + S < R + P` (with equality in the equal-gains / donation game case). -/
theorem payoffSumFactorF_order {R S T P : ℝ} (hpd : IsPrisonersDilemma R S T P) {N M : ℕ}
    (hN : 2 ≤ N) (hM : 1 ≤ M) :
    payoffSumFactorF R S T P .D N M < payoffSumFactorF R S T P .IR N M ∧
      payoffSumFactorF R S T P .C N M < payoffSumFactorF R S T P .IR N M := by
  obtain ⟨hSP, hPR, hRT⟩ := (isPrisonersDilemma_iff R S T P).mp hpd
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
    linarith
  have hM1 : (0 : ℝ) < (M : ℝ) := cast_nat_pos_of_one_le hM
  have hden : (0 : ℝ) < (N : ℝ) + (M : ℝ) - 1 := by linarith
  have hpref : (0 : ℝ) < ((N : ℝ) - 1) / ((N : ℝ) + (M : ℝ) - 1) := div_pos hN1 hden
  rw [payoffSumFactorF_D, payoffSumFactorF_C, payoffSumFactorF_IR]
  refine ⟨mul_lt_mul_of_pos_left ?_ hpref, mul_lt_mul_of_pos_left ?_ hpref⟩
  · have : S - P < R - P := by linarith
    nlinarith
  · have : R - T < R - P := by linarith
    nlinarith

/-- Sharp comparison between `F_D(N, M)` and `F_C(N, M)`:
`F_D(N, M) < F_C(N, M) ↔ T + S < R + P`. -/
theorem payoffSumFactorF_D_lt_C_iff (R S T P : ℝ) {N M : ℕ} (hN : 2 ≤ N) (hM : 1 ≤ M) :
    payoffSumFactorF R S T P .D N M < payoffSumFactorF R S T P .C N M ↔ T + S < R + P := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
    linarith
  have hM1 : (0 : ℝ) < (M : ℝ) := cast_nat_pos_of_one_le hM
  have hden : (0 : ℝ) < (N : ℝ) + (M : ℝ) - 1 := by linarith
  have hpref : (0 : ℝ) < ((N : ℝ) - 1) / ((N : ℝ) + (M : ℝ) - 1) := div_pos hN1 hden
  rw [payoffSumFactorF_D, payoffSumFactorF_C, mul_lt_mul_iff_of_pos_left hpref]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- Selection-intensity regime switch between Samaritan AI (`AI = C`) and Discriminatory AI
(`AI = IR`): at the critical selection intensity
`β* = log(G_C(N, M)) / (F_{IR}(N, M) - F_C(N, M)) > 0`, Samaritan AI yields strictly higher
risk-dominance log-odds than Discriminatory AI for weak selection (`β < β*`), equal log-odds at
`β = β*`, and strictly lower log-odds for strong selection (`β > β*`). -/
theorem samaritan_vs_discriminatory_regime_switch {R S T P : ℝ} (hpd : IsPrisonersDilemma R S T P)
    {N M : ℕ} (hN : 2 ≤ N) (hM : 1 ≤ M) :
    let βStar :=
      Real.log (roleModelFactorG .C N M) /
        (payoffSumFactorF R S T P .IR N M - payoffSumFactorF R S T P .C N M)
    0 < βStar ∧
      (∀ β, β < βStar → riskDominanceH R S T P β .IR N M < riskDominanceH R S T P β .C N M) ∧
      (∀ β, β = βStar → riskDominanceH R S T P β .C N M = riskDominanceH R S T P β .IR N M) ∧
      (∀ β, βStar < β → riskDominanceH R S T P β .C N M < riskDominanceH R S T P β .IR N M) := by
  dsimp only
  have hGC : 1 < roleModelFactorG .C N M := by
    simpa [roleModelFactorG_IR] using (roleModelFactorG_order hN hM).2
  have hF : payoffSumFactorF R S T P .C N M < payoffSumFactorF R S T P .IR N M :=
    (payoffSumFactorF_order hpd hN hM).2
  set L : ℝ := Real.log (roleModelFactorG .C N M)
  set ΔF : ℝ := payoffSumFactorF R S T P .IR N M - payoffSumFactorF R S T P .C N M
  have hL : 0 < L := Real.log_pos hGC
  have hΔF : 0 < ΔF := sub_pos.mpr hF
  have hdiff : ∀ β : ℝ,
      riskDominanceH R S T P β .C N M - riskDominanceH R S T P β .IR N M = L - β * ΔF := by
    intro β
    rw [riskDominanceH_def, riskDominanceH_def, roleModelFactorG_IR, inv_one, Real.log_one,
      sub_zero, Real.log_inv, sub_neg_eq_add]
    dsimp [L, ΔF]
    ring
  refine ⟨div_pos hL hΔF, ?_, ?_, ?_⟩
  · intro β hβ
    have hmul : β * ΔF < L := (lt_div_iff₀ hΔF).mp hβ
    linarith [hdiff β]
  · intro β hβ
    have hmul : β * ΔF = L := by rw [hβ, div_mul_cancel₀ _ hΔF.ne']
    linarith [hdiff β]
  · intro β hβ
    have hmul : L < β * ΔF := (div_lt_iff₀ hΔF).mp hβ
    linarith [hdiff β]

/-- Non-vacuity witness on a concrete donation game (`b = 2, c = 1`, `N = 10`, `M = 5`):
Samaritan AI dominates Discriminatory AI at weak selection `β = 0.05`, whereas Discriminatory AI
dominates Samaritan AI at strong selection `β = 5`. -/
theorem nonvacuity_witness_finite :
    IsPrisonersDilemma 1 (-1) 2 0 ∧
      riskDominanceH 1 (-1) 2 0 0.05 .IR 10 5 < riskDominanceH 1 (-1) 2 0 0.05 .C 10 5 ∧
      riskDominanceH 1 (-1) 2 0 5 .C 10 5 < riskDominanceH 1 (-1) 2 0 5 .IR 10 5 := by
  have hpd : IsPrisonersDilemma 1 (-1) 2 0 :=
    (isPrisonersDilemma_iff 1 (-1) 2 0).mpr (by norm_num)
  obtain ⟨_, hweak, _, hstrong⟩ :=
    samaritan_vs_discriminatory_regime_switch hpd (by decide : 2 ≤ 10) (by decide : 1 ≤ 5)
  have hGC : roleModelFactorG .C 10 5 = 2002 := by
    rw [roleModelFactorG_C]
    norm_num [Nat.factorial]
  have hFC : payoffSumFactorF 1 (-1) 2 0 .C 10 5 = -72 / 7 := by
    rw [payoffSumFactorF_C]
    norm_num
  have hFIR : payoffSumFactorF 1 (-1) 2 0 .IR 10 5 = -27 / 7 := by
    rw [payoffSumFactorF_IR]
    norm_num
  have hlog_gt : (1 / 2 : ℝ) < Real.log 2002 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hneg : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
      have := Real.add_one_le_exp (-1 / 2 : ℝ)
      linarith
    have hinv : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hpos : (0 : ℝ) < Real.exp (-1 / 2 : ℝ) := Real.exp_pos _
      have heq : Real.exp (1 / 2 : ℝ) = (Real.exp (-1 / 2 : ℝ))⁻¹ := by
        rw [← Real.exp_neg]
        norm_num
      rw [heq]
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    linarith
  have hlog_lt : Real.log 2002 < 11 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have hpow : (2 : ℝ) ^ (11 : ℕ) ≤ (Real.exp 1) ^ (11 : ℕ) := by gcongr
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    linarith
  have hden : (-27 / 7 - -72 / 7 : ℝ) = 45 / 7 := by norm_num
  refine ⟨hpd, hweak 0.05 ?_, hstrong 5 ?_⟩
  · rw [hGC, hFC, hFIR, hden, lt_div_iff₀ (by norm_num)]
    linarith
  · rw [hGC, hFC, hFIR, hden, div_lt_iff₀ (by norm_num)]
    linarith

end Papers.arxiv_2306_17747
