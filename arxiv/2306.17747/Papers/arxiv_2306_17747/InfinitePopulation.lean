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
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Hybrid Human-AI Evolutionary Prisoner's Dilemma: Infinite-Population Replicator Dynamics

Formalization of the well-mixed infinite-population replicator dynamics for hybrid human-AI
populations (`arXiv:2306.17747v2`, Sections 2.3 and 3.3).

## Main results

- `payoffDiffSamaritanInf_neg`: strict negativity `Δf_C(x) < 0` of the Samaritan AI payoff
  difference across the entire strategy simplex.
- `payoffDiffFinite_C_sub_inf`, `payoffDiffFinite_IR_sub_inf`, `abs_payoffDiffFinite_C_sub_inf_le`,
  `abs_payoffDiffFinite_IR_sub_inf_le`: exact finite-to-infinite scaling identities and
  `O(1 / (N + M - 1))` convergence rates.
- `samaritanReplicatorRHS_eq_one_sub_mul_h`, `samaritanReplicatorRHS_one`, `samaritanH_zero_pos`,
  `samaritanH_one_eq`, `samaritanAlphaCrit_mem_Ioo`, `samaritanH_one_neg_iff`: factorization of the
  Samaritan AI replicator field, boundary fixed point `x = 1`, boundary signs of `h`, and
  critical AI threshold `α_c ∈ (0, 1)`.
- `continuous_samaritanH`, `exists_samaritan_interior_equilibrium`: Bolzano intermediate-value
  existence of an interior equilibrium `x* ∈ (0, 1)` for `0 < α < α_c`.
- `samaritanAlphaCrit_eq_of_eq`, `samaritanAlphaCrit_eq_div_of_eq`: simplified critical threshold
  `α_c = 1 - exp(-β(T - R))` when `β_H = β_AI = β`.
- `discriminatoryReplicatorRHS_eq`, `discriminatoryReplicatorRHS_eq_zero_iff`,
  `discriminatory_interior_equilibrium`, `payoffDiffDiscriminatoryInf_donation`: Discriminatory AI
  replicator factorization, equilibrium classification, explicit interior fixed point, and
  donation-game payoff difference.

## Source correspondence

- `sections/models_and_methods.tex:208-221`: infinite-population limit `x = k / N`,
  `α = M / (N + M)` and general replicator equation.
- `sections/results.tex:137-160`: Samaritan AI replicator equation, `Δf_C(x) < 0`, boundary
  analysis of `h(0)` and `h(1)`, critical threshold `α_c`, Bolzano existence of `x* ∈ (0, 1)`, and
  equal-tolerance simplification (`β_H = β_AI = β`).
- `sections/results.tex:190-200`: Discriminatory AI replicator equation, fixed points
  `x* ∈ {0, 1}` and interior root of `Δf_{IR}(x*) = 0`, and donation-game specialization.
-/

public section

namespace Papers.arxiv_2306_17747

private lemma fermiProb_zero_sub_fermiProb_zero (β d : ℝ) :
    fermiProb β 0 d - fermiProb β d 0 = Real.tanh (β * d / 2) := by
  rw [fermiProb_def, fermiProb_def, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have h1 : -β * (d - 0) = -(β * d / 2) + -(β * d / 2) := by ring
  have h2 : -β * (0 - d) = β * d / 2 + β * d / 2 := by ring
  rw [h1, h2, Real.exp_add, Real.exp_add, Real.exp_neg]
  have he : Real.exp (β * d / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hd1 : 1 + (Real.exp (β * d / 2))⁻¹ * (Real.exp (β * d / 2))⁻¹ ≠ 0 := by positivity
  have hd2 : 1 + Real.exp (β * d / 2) * Real.exp (β * d / 2) ≠ 0 := by positivity
  have hd3 : (Real.exp (β * d / 2) + (Real.exp (β * d / 2))⁻¹) / 2 ≠ 0 := by positivity
  field_simp
  ring

private lemma tanh_pos_of_pos {z : ℝ} (hz : 0 < z) : 0 < Real.tanh z := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
  have hexp : Real.exp (-z) < Real.exp z := Real.exp_lt_exp.mpr (by linarith)
  exact div_pos (by linarith) (Real.cosh_pos z)

private lemma sinh_eq_zero_iff (z : ℝ) : Real.sinh z = 0 ↔ z = 0 := by
  constructor
  · intro h
    rcases lt_trichotomy z 0 with hz | rfl | hz
    · have : Real.exp z < Real.exp (-z) := Real.exp_lt_exp.mpr (by linarith)
      rw [Real.sinh_eq] at h
      linarith
    · rfl
    · have : Real.exp (-z) < Real.exp z := Real.exp_lt_exp.mpr (by linarith)
      rw [Real.sinh_eq] at h
      linarith
  · rintro rfl
    simp

/-- Infinite-population payoff difference `Δf_C(x) = Π_C(x) - Π_D(x)` under Samaritan AI is
strictly negative for every human cooperation share `x ∈ [0, 1]` and AI fraction `α ∈ [0, 1]` in a
Prisoner's Dilemma (`S < P < R < T`). -/
theorem payoffDiffSamaritanInf_neg {R S T P α x : ℝ}
    (hSP : S < P) (hRT : R < T)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    payoffDiffSamaritanInf R S T P α x < 0 := by
  rw [payoffDiffSamaritanInf_def]
  have hw1 : 0 ≤ (1 - α) * x + α := by nlinarith
  have hw2 : 0 ≤ (1 - α) * (1 - x) := by nlinarith
  have hsum : ((1 - α) * x + α) + (1 - α) * (1 - x) = 1 := by ring
  have hRT' : R - T < 0 := sub_neg.mpr hRT
  have hSP' : S - P < 0 := sub_neg.mpr hSP
  by_cases hpos : 0 < (1 - α) * x + α
  · have ht1 : (R - T) * ((1 - α) * x + α) < 0 := mul_neg_of_neg_of_pos hRT' hpos
    have ht2 : (S - P) * (1 - α) * (1 - x) ≤ 0 := by
      have hmul : (S - P) * ((1 - α) * (1 - x)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hSP'.le hw2
      linarith [show (S - P) * (1 - α) * (1 - x) = (S - P) * ((1 - α) * (1 - x)) by ring]
    linarith
  · have hw1_zero : (1 - α) * x + α = 0 := le_antisymm (not_lt.mp hpos) hw1
    have hw2_pos : 0 < (1 - α) * (1 - x) := by linarith
    have ht1 : (R - T) * ((1 - α) * x + α) = 0 := by rw [hw1_zero, mul_zero]
    have ht2 : (S - P) * (1 - α) * (1 - x) < 0 := by
      have hmul : (S - P) * ((1 - α) * (1 - x)) < 0 := mul_neg_of_neg_of_pos hSP' hw2_pos
      linarith [show (S - P) * (1 - α) * (1 - x) = (S - P) * ((1 - α) * (1 - x)) by ring]
    linarith

/-- Exact finite-size correction between the finite-population payoff difference `Δf_C(k)` and its
infinite-population limit `Δf_C(x)` under Samaritan AI (`AI = C`), with `x = k / N` and
`α = M / (N + M)`. -/
theorem payoffDiffFinite_C_sub_inf (R S T P : ℝ) {N M k : ℕ} (hN : 2 ≤ N) :
    payoffDiffFinite R S T P .C N M k -
        payoffDiffSamaritanInf R S T P ((M : ℝ) / ((N : ℝ) + (M : ℝ))) ((k : ℝ) / (N : ℝ)) =
      (payoffDiffSamaritanInf R S T P ((M : ℝ) / ((N : ℝ) + (M : ℝ))) ((k : ℝ) / (N : ℝ)) +
        (P - R)) / ((N : ℝ) + (M : ℝ) - 1) := by
  rw [payoffDiffFinite_def, coopPayoffFinite_def, defectPayoffFinite_def,
    payoffDiffSamaritanInf_def]
  simp only [humanVsAIPayoff_C, pdPayoff_C_C, pdPayoff_D_C]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNM_pos : (0 : ℝ) < (N : ℝ) + (M : ℝ) := by positivity
  have hNM1_pos : (0 : ℝ) < (N : ℝ) + (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hNM_ne : (N : ℝ) + (M : ℝ) ≠ 0 := hNM_pos.ne'
  have hNM1_ne : (N : ℝ) + (M : ℝ) - 1 ≠ 0 := hNM1_pos.ne'
  field_simp
  ring

/-- Uniform `O(1 / (N + M - 1))` error bound between the finite-population payoff difference
`Δf_C(k)` and its infinite-population limit `Δf_C(x)` under Samaritan AI (`AI = C`). -/
theorem abs_payoffDiffFinite_C_sub_inf_le (R S T P : ℝ) {N M k : ℕ} (hN : 2 ≤ N) (hk : k ≤ N) :
    |payoffDiffFinite R S T P .C N M k -
        payoffDiffSamaritanInf R S T P ((M : ℝ) / ((N : ℝ) + (M : ℝ))) ((k : ℝ) / (N : ℝ))| ≤
      (|R - T| + |S - P| + |P - R|) / ((N : ℝ) + (M : ℝ) - 1) := by
  rw [payoffDiffFinite_C_sub_inf R S T P hN]
  have hNM1_pos : (0 : ℝ) < (N : ℝ) + (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  rw [abs_div, abs_of_pos hNM1_pos]
  apply div_le_div_of_nonneg_right _ hNM1_pos.le
  set α : ℝ := (M : ℝ) / ((N : ℝ) + (M : ℝ))
  set x : ℝ := (k : ℝ) / (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNM_pos : (0 : ℝ) < (N : ℝ) + (M : ℝ) := by positivity
  have hα0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg M) hNM_pos.le
  have hα1 : α ≤ 1 := (div_le_one hNM_pos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hx0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg k) hN_pos.le
  have hx1 : x ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hk)
  have hw1_nonneg : 0 ≤ (1 - α) * x + α := by nlinarith
  have hw1_le : (1 - α) * x + α ≤ 1 := by nlinarith
  have hw2_nonneg : 0 ≤ (1 - α) * (1 - x) := by nlinarith
  have hw2_le : (1 - α) * (1 - x) ≤ 1 := by nlinarith
  have hinf : |payoffDiffSamaritanInf R S T P α x| ≤ |R - T| + |S - P| := by
    rw [payoffDiffSamaritanInf_def]
    calc |(R - T) * ((1 - α) * x + α) + (S - P) * (1 - α) * (1 - x)|
        ≤ |(R - T) * ((1 - α) * x + α)| + |(S - P) * (1 - α) * (1 - x)| := abs_add_le _ _
      _ = |R - T| * ((1 - α) * x + α) + |S - P| * ((1 - α) * (1 - x)) := by
        rw [abs_mul, abs_of_nonneg hw1_nonneg,
          show (S - P) * (1 - α) * (1 - x) = (S - P) * ((1 - α) * (1 - x)) by ring,
          abs_mul, abs_of_nonneg hw2_nonneg]
      _ ≤ |R - T| * 1 + |S - P| * 1 := by
        gcongr
      _ = |R - T| + |S - P| := by ring
  calc |payoffDiffSamaritanInf R S T P α x + (P - R)|
      ≤ |payoffDiffSamaritanInf R S T P α x| + |P - R| := abs_add_le _ _
    _ ≤ |R - T| + |S - P| + |P - R| := by linarith

/-- Exact finite-size correction between the finite-population payoff difference `Δf_{IR}(k)` and
its infinite-population limit `Δf_{IR}(x)` under Discriminatory AI (`AI = IR`), with `x = k / N`
and `α = M / (N + M)`. -/
theorem payoffDiffFinite_IR_sub_inf (R S T P : ℝ) {N M k : ℕ} (hN : 2 ≤ N) :
    payoffDiffFinite R S T P .IR N M k -
        payoffDiffDiscriminatoryInf R S T P ((M : ℝ) / ((N : ℝ) + (M : ℝ))) ((k : ℝ) / (N : ℝ)) =
      (payoffDiffDiscriminatoryInf R S T P ((M : ℝ) / ((N : ℝ) + (M : ℝ))) ((k : ℝ) / (N : ℝ)) +
        (P - R)) / ((N : ℝ) + (M : ℝ) - 1) := by
  rw [payoffDiffFinite_def, coopPayoffFinite_def, defectPayoffFinite_def,
    payoffDiffDiscriminatoryInf_def]
  simp only [humanVsAIPayoff_IR, pdPayoff_C_C, pdPayoff_D_D]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNM_pos : (0 : ℝ) < (N : ℝ) + (M : ℝ) := by positivity
  have hNM1_pos : (0 : ℝ) < (N : ℝ) + (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hNM_ne : (N : ℝ) + (M : ℝ) ≠ 0 := hNM_pos.ne'
  have hNM1_ne : (N : ℝ) + (M : ℝ) - 1 ≠ 0 := hNM1_pos.ne'
  field_simp
  ring

/-- Uniform `O(1 / (N + M - 1))` error bound between the finite-population payoff difference
`Δf_{IR}(k)` and its infinite-population limit `Δf_{IR}(x)` under Discriminatory AI
(`AI = IR`). -/
theorem abs_payoffDiffFinite_IR_sub_inf_le (R S T P : ℝ) {N M k : ℕ} (hN : 2 ≤ N) (hk : k ≤ N) :
    |payoffDiffFinite R S T P .IR N M k -
        payoffDiffDiscriminatoryInf R S T P ((M : ℝ) / ((N : ℝ) + (M : ℝ))) ((k : ℝ) / (N : ℝ))| ≤
      (|R - T| + |S - P| + |R - P| + |P - R|) / ((N : ℝ) + (M : ℝ) - 1) := by
  rw [payoffDiffFinite_IR_sub_inf R S T P hN]
  have hNM1_pos : (0 : ℝ) < (N : ℝ) + (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  rw [abs_div, abs_of_pos hNM1_pos]
  apply div_le_div_of_nonneg_right _ hNM1_pos.le
  set α : ℝ := (M : ℝ) / ((N : ℝ) + (M : ℝ))
  set x : ℝ := (k : ℝ) / (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNM_pos : (0 : ℝ) < (N : ℝ) + (M : ℝ) := by positivity
  have hα0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg M) hNM_pos.le
  have hα1 : α ≤ 1 := (div_le_one hNM_pos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hx0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg k) hN_pos.le
  have hx1 : x ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hk)
  have hw1_nonneg : 0 ≤ (1 - α) * x := by nlinarith
  have hw1_le : (1 - α) * x ≤ 1 := by nlinarith
  have hw2_nonneg : 0 ≤ (1 - α) * (1 - x) := by nlinarith
  have hw2_le : (1 - α) * (1 - x) ≤ 1 := by nlinarith
  have hinf : |payoffDiffDiscriminatoryInf R S T P α x| ≤ |R - T| + |S - P| + |R - P| := by
    rw [payoffDiffDiscriminatoryInf_def]
    calc |(R - T) * (1 - α) * x + (S - P) * (1 - α) * (1 - x) + α * (R - P)|
        ≤ |(R - T) * (1 - α) * x + (S - P) * (1 - α) * (1 - x)| + |α * (R - P)| :=
          abs_add_le _ _
      _ ≤ |(R - T) * (1 - α) * x| + |(S - P) * (1 - α) * (1 - x)| + |α * (R - P)| := by
          linarith [abs_add_le ((R - T) * (1 - α) * x) ((S - P) * (1 - α) * (1 - x))]
      _ = |R - T| * ((1 - α) * x) + |S - P| * ((1 - α) * (1 - x)) + α * |R - P| := by
          rw [show (R - T) * (1 - α) * x = (R - T) * ((1 - α) * x) by ring,
            show (S - P) * (1 - α) * (1 - x) = (S - P) * ((1 - α) * (1 - x)) by ring,
            abs_mul, abs_of_nonneg hw1_nonneg,
            abs_mul, abs_of_nonneg hw2_nonneg,
            abs_mul, abs_of_nonneg hα0]
      _ ≤ |R - T| * 1 + |S - P| * 1 + 1 * |R - P| := by
          gcongr
      _ = |R - T| + |S - P| + |R - P| := by ring
  calc |payoffDiffDiscriminatoryInf R S T P α x + (P - R)|
      ≤ |payoffDiffDiscriminatoryInf R S T P α x| + |P - R| := abs_add_le _ _
    _ ≤ |R - T| + |S - P| + |R - P| + |P - R| := by linarith

/-- Factorization of the Samaritan AI replicator vector field as `(1 - x) * h(x)`. -/
theorem samaritanReplicatorRHS_eq_one_sub_mul_h (R S T P α βH βAI x : ℝ) :
    samaritanReplicatorRHS R S T P α βH βAI x =
      (1 - x) * samaritanH R S T P α βH βAI x := by
  rw [samaritanReplicatorRHS_def, samaritanH_def, ← fermiProb_zero_sub_fermiProb_zero]
  ring

/-- Full human cooperation `x = 1` is always an equilibrium of the Samaritan AI replicator
dynamics. -/
theorem samaritanReplicatorRHS_one (R S T P α βH βAI : ℝ) :
    samaritanReplicatorRHS R S T P α βH βAI 1 = 0 := by
  rw [samaritanReplicatorRHS_eq_one_sub_mul_h]
  ring

/-- At `x = 0` (all human defectors), `h(0) > 0` whenever `α > 0`. -/
theorem samaritanH_zero_pos (R S T P βH βAI : ℝ) {α : ℝ} (hα : 0 < α) :
    0 < samaritanH R S T P α βH βAI 0 := by
  rw [samaritanH_def, fermiProb_def]
  simp only [zero_mul, sub_zero, zero_add]
  positivity

/-- Closed-form evaluation of `h(1)` at full human cooperation. -/
theorem samaritanH_one_eq (R S T P α βH βAI : ℝ) :
    samaritanH R S T P α βH βAI 1 =
      -(1 - α) * Real.tanh (βH / 2 * (T - R)) + α / (1 + Real.exp (βAI * (T - R))) := by
  rw [samaritanH_def, payoffDiffSamaritanInf_def, fermiProb_def]
  have hd : (R - T) * ((1 - α) * 1 + α) + (S - P) * (1 - α) * (1 - 1) = -(T - R) := by ring
  rw [hd]
  have ha1 : βH * -(T - R) / 2 = -(βH / 2 * (T - R)) := by ring
  have ha2 : -βAI * (-(T - R) - 0) = βAI * (T - R) := by ring
  rw [ha1, ha2, Real.tanh_neg, div_eq_mul_inv]
  ring

/-- The critical AI fraction `α_c` lies strictly inside `(0, 1)` whenever `β_H > 0` and `R < T`. -/
theorem samaritanAlphaCrit_mem_Ioo {βH : ℝ} (βAI : ℝ) {R T : ℝ}
    (hβ : 0 < βH) (hRT : R < T) :
    samaritanAlphaCrit βH βAI (T - R) ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [samaritanAlphaCrit_def, Set.mem_Ioo]
  have hz : 0 < βH / 2 * (T - R) := mul_pos (half_pos hβ) (sub_pos.mpr hRT)
  have hK : 0 < (1 + Real.exp (βAI * (T - R))) * Real.tanh (βH / 2 * (T - R)) :=
    mul_pos (by positivity) (tanh_pos_of_pos hz)
  have hden : 1 < 1 + ((1 + Real.exp (βAI * (T - R))) * Real.tanh (βH / 2 * (T - R)))⁻¹ := by
    linarith [inv_pos.mpr hK]
  exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ hden⟩

/-- Equivalence `h(1) < 0 ↔ α < α_c` characterizing when full human cooperation is locally
repelling along the Samaritan AI replicator flow (`β_H > 0`, `R < T`). -/
theorem samaritanH_one_neg_iff (R S T P α βAI : ℝ) {βH : ℝ}
    (hβ : 0 < βH) (hRT : R < T) :
    samaritanH R S T P α βH βAI 1 < 0 ↔ α < samaritanAlphaCrit βH βAI (T - R) := by
  rw [samaritanH_one_eq, samaritanAlphaCrit_def]
  have hz : 0 < βH / 2 * (T - R) := mul_pos (half_pos hβ) (sub_pos.mpr hRT)
  set A : ℝ := 1 + Real.exp (βAI * (T - R))
  set B : ℝ := Real.tanh (βH / 2 * (T - R))
  have hA : 0 < A := by dsimp only [A]; positivity
  have hB : 0 < B := tanh_pos_of_pos hz
  have hK : 0 < A * B := mul_pos hA hB
  have hA_ne : A ≠ 0 := hA.ne'
  have hK_ne : A * B ≠ 0 := hK.ne'
  have h1K_pos : 0 < 1 + A * B := by linarith
  have h1K_ne : 1 + A * B ≠ 0 := h1K_pos.ne'
  have hcrit : (1 + (A * B)⁻¹)⁻¹ = (A * B) / (1 + A * B) := by
    field_simp
    ring
  rw [hcrit, lt_div_iff₀ h1K_pos]
  constructor
  · intro h
    have hmul : (-(1 - α) * B + α / A) * A < 0 := mul_neg_of_neg_of_pos h hA
    field_simp at hmul
    linarith
  · intro h
    have hmul : (-(1 - α) * B + α / A) * A < 0 := by
      field_simp
      linarith
    exact neg_of_mul_neg_left hmul hA.le

/-- Continuity of the Samaritan AI auxiliary function `h : ℝ → ℝ`. -/
theorem continuous_samaritanH (R S T P α βH βAI : ℝ) :
    Continuous (samaritanH R S T P α βH βAI) := by
  have hd : Continuous (payoffDiffSamaritanInf R S T P α) := by
    have heq : payoffDiffSamaritanInf R S T P α = fun x ↦
        (R - T) * ((1 - α) * x + α) + (S - P) * (1 - α) * (1 - x) := by
      ext x
      exact payoffDiffSamaritanInf_def R S T P α x
    rw [heq]
    fun_prop
  have htanh : Continuous Real.tanh := by
    have heq : Real.tanh = fun y ↦ Real.sinh y / Real.cosh y := by
      ext y
      exact Real.tanh_eq_sinh_div_cosh y
    rw [heq]
    exact Real.continuous_sinh.div Real.continuous_cosh fun y ↦ (Real.cosh_pos y).ne'
  have hfermi : Continuous (fermiProb βAI 0) := by
    have heq : fermiProb βAI 0 = fun d ↦ (1 + Real.exp (-βAI * (d - 0)))⁻¹ := by
      ext d
      exact fermiProb_def βAI 0 d
    rw [heq]
    exact (continuous_const.add (Real.continuous_exp.comp (by fun_prop))).inv₀ fun d ↦ by
      dsimp
      have hexp := Real.exp_pos (-βAI * (d - 0))
      linarith
  have heq : samaritanH R S T P α βH βAI = fun x ↦
      x * (1 - α) * Real.tanh (βH * payoffDiffSamaritanInf R S T P α x / 2) +
        α * fermiProb βAI 0 (payoffDiffSamaritanInf R S T P α x) := by
    ext x
    exact samaritanH_def R S T P α βH βAI x
  rw [heq]
  exact ((continuous_id.mul continuous_const).mul
      (htanh.comp ((continuous_const.mul hd).div_const 2))).add
    (continuous_const.mul (hfermi.comp hd))

/-- Bolzano intermediate-value existence of an interior equilibrium `x* ∈ (0, 1)` for the
Samaritan AI replicator dynamics whenever `0 < α < α_c`, `β_H > 0`, and `R < T`. -/
theorem exists_samaritan_interior_equilibrium {R S T P α βH : ℝ} (βAI : ℝ)
    (hRT : R < T) (hβ : 0 < βH) (hα0 : 0 < α)
    (hαc : α < samaritanAlphaCrit βH βAI (T - R)) :
    ∃ xStar ∈ Set.Ioo (0 : ℝ) 1,
      samaritanH R S T P α βH βAI xStar = 0 ∧
      samaritanReplicatorRHS R S T P α βH βAI xStar = 0 := by
  have h0 : 0 < samaritanH R S T P α βH βAI 0 := samaritanH_zero_pos R S T P βH βAI hα0
  have h1 : samaritanH R S T P α βH βAI 1 < 0 :=
    (samaritanH_one_neg_iff R S T P α βAI hβ hRT).mpr hαc
  have hivt := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1)
    (continuous_samaritanH R S T P α βH βAI).continuousOn
  obtain ⟨xStar, hxIcc, hxRoot⟩ := hivt ⟨h1.le, h0.le⟩
  have hx_ne0 : xStar ≠ 0 := fun h ↦ by rw [h] at hxRoot; linarith
  have hx_ne1 : xStar ≠ 1 := fun h ↦ by rw [h] at hxRoot; linarith
  refine ⟨xStar, ⟨lt_of_le_of_ne hxIcc.1 hx_ne0.symm, lt_of_le_of_ne hxIcc.2 hx_ne1⟩, hxRoot, ?_⟩
  rw [samaritanReplicatorRHS_eq_one_sub_mul_h, hxRoot, mul_zero]

/-- Equal-tolerance simplification (`β_H = β_AI = β > 0`, `gapTR > 0`) of the critical Samaritan AI
fraction: `α_c = 1 - exp(-β * gapTR)`. -/
theorem samaritanAlphaCrit_eq_of_eq {β gapTR : ℝ} (hβ : 0 < β) (hgap : 0 < gapTR) :
    samaritanAlphaCrit β β gapTR = 1 - Real.exp (-β * gapTR) := by
  rw [samaritanAlphaCrit_def, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hy : β * gapTR = β / 2 * gapTR + β / 2 * gapTR := by ring
  have hneg : -β * gapTR = -(β * gapTR) := by ring
  rw [hy, Real.exp_add, Real.exp_neg, hneg, Real.exp_neg]
  set u : ℝ := Real.exp (β / 2 * gapTR)
  have hu_pos : 0 < u := Real.exp_pos _
  have hu_ne : u ≠ 0 := hu_pos.ne'
  have h1lt : 1 < u := Real.one_lt_exp_iff.mpr (mul_pos (half_pos hβ) hgap)
  have hsq_ne : u * u - 1 ≠ 0 := by nlinarith
  have hcosh_ne : (u + u⁻¹) / 2 ≠ 0 := by positivity
  have hprod_eq : (1 + u * u) * ((u - u⁻¹) / 2 / ((u + u⁻¹) / 2)) = u * u - 1 := by
    field_simp
    ring
  rw [hprod_eq]
  have hsq2_ne : u ^ 2 - 1 ≠ 0 := by nlinarith
  have hexp2 : Real.exp (β * gapTR) = u * u := by
    rw [hy, Real.exp_add]
  rw [hexp2, inv_eq_iff_eq_inv]
  field_simp
  ring

/-- Ratio form `α_c = (exp(β * gapTR) - 1) / exp(β * gapTR)` of the equal-tolerance critical
Samaritan AI threshold (`β_H = β_AI = β > 0`, `gapTR > 0`). -/
theorem samaritanAlphaCrit_eq_div_of_eq {β gapTR : ℝ} (hβ : 0 < β) (hgap : 0 < gapTR) :
    samaritanAlphaCrit β β gapTR =
      (Real.exp (β * gapTR) - 1) / Real.exp (β * gapTR) := by
  rw [samaritanAlphaCrit_eq_of_eq hβ hgap, show -β * gapTR = -(β * gapTR) by ring, Real.exp_neg]
  have he : Real.exp (β * gapTR) ≠ 0 := (Real.exp_pos _).ne'
  field_simp

/-- Hyperbolic-tangent form of the Discriminatory AI replicator vector field. -/
theorem discriminatoryReplicatorRHS_eq (R S T P α βH x : ℝ) :
    discriminatoryReplicatorRHS R S T P α βH x =
      (1 - x) * x * (1 - α) *
        Real.tanh (βH * payoffDiffDiscriminatoryInf R S T P α x / 2) := by
  rw [discriminatoryReplicatorRHS_def, ← fermiProb_zero_sub_fermiProb_zero]
  ring

/-- Complete classification of equilibria for the Discriminatory AI replicator equation when
`β_H > 0` and `α < 1`: `x = 0`, `x = 1`, or roots of `Δf_{IR}(x) = 0`. -/
theorem discriminatoryReplicatorRHS_eq_zero_iff (R S T P x : ℝ) {α βH : ℝ}
    (hβ : 0 < βH) (hα : α < 1) :
    discriminatoryReplicatorRHS R S T P α βH x = 0 ↔
      x = 0 ∨ x = 1 ∨ payoffDiffDiscriminatoryInf R S T P α x = 0 := by
  rw [discriminatoryReplicatorRHS_eq, mul_eq_zero, mul_eq_zero, mul_eq_zero,
    Real.tanh_eq_sinh_div_cosh, div_eq_zero_iff, sinh_eq_zero_iff]
  have hα_ne : 1 - α ≠ 0 := sub_ne_zero.mpr hα.ne'
  have hβ_ne : βH ≠ 0 := hβ.ne'
  have hcosh_ne : Real.cosh (βH * payoffDiffDiscriminatoryInf R S T P α x / 2) ≠ 0 :=
    (Real.cosh_pos _).ne'
  simp only [hα_ne, false_or, hcosh_ne, or_false, sub_eq_zero, div_eq_zero_iff,
    OfNat.ofNat_ne_zero, mul_eq_zero, hβ_ne]
  tauto

/-- Explicit interior equilibrium `x* ∈ (0, 1)` of the Discriminatory AI replicator dynamics in
the coexistence regime `(1 - α)(T - R) < α(R - P) < (1 - α)(P - S)`. -/
theorem discriminatory_interior_equilibrium {R S T P α : ℝ} (βH : ℝ)
    (hlow : (1 - α) * (T - R) < α * (R - P))
    (hhigh : α * (R - P) < (1 - α) * (P - S)) :
    let xStar := ((P - S) * (1 - α) - α * (R - P)) / ((1 - α) * ((P - S) - (T - R)))
    xStar ∈ Set.Ioo (0 : ℝ) 1 ∧
      payoffDiffDiscriminatoryInf R S T P α xStar = 0 ∧
      discriminatoryReplicatorRHS R S T P α βH xStar = 0 := by
  intro xStar
  set num : ℝ := (P - S) * (1 - α) - α * (R - P)
  set den : ℝ := (1 - α) * ((P - S) - (T - R))
  have hden : 0 < den := by dsimp only [den]; linarith
  have hnum : 0 < num := by dsimp only [num]; linarith
  have hx0 : 0 < xStar := div_pos hnum hden
  have hx1 : xStar < 1 := (div_lt_one hden).mpr (by dsimp only [num, den]; linarith)
  have hdiff : payoffDiffDiscriminatoryInf R S T P α xStar = 0 := by
    rw [payoffDiffDiscriminatoryInf_def]
    change (R - T) * (1 - α) * (num / den) +
      (S - P) * (1 - α) * (1 - num / den) + α * (R - P) = 0
    have hden_ne : den ≠ 0 := hden.ne'
    field_simp
    dsimp only [num, den]
    ring
  refine ⟨⟨hx0, hx1⟩, hdiff, ?_⟩
  rw [discriminatoryReplicatorRHS_eq, hdiff]
  simp

/-- In the donation game (`T = b`, `R = b - c`, `P = 0`, `S = -c`), the Discriminatory AI
infinite-population payoff difference is independent of `x` and equals `α(b - c) - (1 - α)c`. -/
theorem payoffDiffDiscriminatoryInf_donation (b c α x : ℝ) :
    payoffDiffDiscriminatoryInf (b - c) (-c) b 0 α x = α * (b - c) - (1 - α) * c := by
  rw [payoffDiffDiscriminatoryInf_def]
  ring

end Papers.arxiv_2306_17747
