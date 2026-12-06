/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Dolce, "A note on some Diophantine
   inequalities over adelic curves", arXiv:2308.02998, https://arxiv.org/abs/2308.02998.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_02998.Preliminaries
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.NumberTheory.Height.NumberField
import TauCeti.NumberTheory.Height.Rat

/-!
# Diophantine Inequalities over Adelic Curves: Statement Discrepancies and Counterexamples

This module constructs Lean counterexamples on the proper normalized adelic curves
`NumberField.adelicCurve ℚ` and `RatFunc.adelicCurve ℚ` for the three statement discrepancies in
Paolo Dolce, *A note on some Diophantine inequalities over adelic curves*
(`Dioph_Inequalities.tex`).

## Main declarations

* `Papers.arxiv_2308_02998.prop_gap1_literal_counterexample`: counterexample on
  `NumberField.adelicCurve ℚ` showing that the height lower bound in Proposition 3.1
  (`\label{prop:gap1}`, `\label{eq: cond_h_1}`) and Theorem 1.2 (`\label{thm:main_th}`), together
  with Remark 3.2, has inverted signs and allows distinct solutions with
  `X.logHeight β₂ / X.logHeight β₁ < 1 + ε / 2`.
* `Papers.arxiv_2308_02998.thm_main_th_ratFunc_infinite_counterexample`: counterexample on
  `RatFunc.adelicCurve ℚ` exhibiting infinitely many nonzero constant solutions in
  `bigApproxSolSet X α 1 S θ (mainThreshold X 1 1)`.
* `Papers.arxiv_2308_02998.paperN`, `Papers.arxiv_2308_02998.paperGamma`,
  `Papers.arxiv_2308_02998.prop_gap2_and_thm_main_literal_counterexample`: counterexample on
  `NumberField.adelicCurve ℚ` with `A = 1` and `4 * Real.log 2 ≤ X.logHeight β` showing that the
  reversed parameter inequality `A ≤ 4^(2N!) ∏ H(α_i)^(2N!/n)` invalidates both Proposition 3.9
  (`\label{prop:gap2}`) and the quantitative cardinality bound in Theorem 1.2
  (`\label{thm:main_th}`).
* `Papers.arxiv_2308_02998.interval_logLength_bound_counterexample`: counterexample to the
  interval-scale inequality `1 / Γ ≤ Real.log x₁ / Real.log x_r` in the proof of Theorem 1.2.

## Source correspondence

* `Dioph_Inequalities.tex`:
  * `\label{prop:gap1}`, `\label{eq: cond_h_1}` (line 250), Remark 3.2 (line 294), and
    `\label{thm:main_th}` (lines 158, 166–170):
    `Papers.arxiv_2308_02998.prop_gap1_literal_counterexample`,
    `Papers.arxiv_2308_02998.thm_main_th_ratFunc_infinite_counterexample`.
  * `\label{thm:main_th}` (line 156) and `\label{prop:gap2}` (line 389):
    `Papers.arxiv_2308_02998.paperN`, `Papers.arxiv_2308_02998.paperGamma`,
    `Papers.arxiv_2308_02998.prop_gap2_and_thm_main_literal_counterexample`.
  * Proof of `\label{thm:main_th}` (lines 422–425):
    `Papers.arxiv_2308_02998.interval_logLength_bound_counterexample`.

## Formalization notes

* **Erratum 1 (inverted signs in the height threshold)**: the proof of Proposition 3.1 derives
  `h(β₂) / h(β₁) ≥ 1 + ε + ((2 + ε) log A - h(2) - log 2) / h(β₁)`, which requires
  `h(β₁) ≥ sharpGap1Threshold X A ε = -2 log A + (2 h(2) + log 4 - 4 log A) / ε` when
  `0 < h(β₁)`. Both `\label{eq: cond_h_1}` and `\label{thm:main_th}` negate the threshold into
  `mainThreshold X A ε`, and Remark 3.2 reverses the inequality on `log A`.
* **Erratum 2 (reversed direction of the parameter bound)**: the proof of Proposition 3.9 (lines
  408 and 412) requires `log ρ_j ≤ h(β_j) + log A`, i.e. `4^(2N!) ∏ H(α_i)^(2N!/n) ≤ A`, whereas
  Theorem 1.2 and Proposition 3.9 state `A ≤ 4^(2N!) ∏ H(α_i)^(2N!/n)`. Setting `A = 1` admits
  arbitrarily many dyadically spaced solutions above `sharpGap1Threshold X A ε`.
* **Erratum 3 (interval logarithmic-length bound)**: for an interval `[a, b]` with `1 < a < b` and
  logarithmic length `log(b / a) = Γ`, the ratio `log a / log b = log a / (log a + Γ)` approaches
  `0` as `a → 1⁺` and can be strictly smaller than `1 / Γ`, invalidating `1 / Γ ≤ log x₁ / log x_r`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_2308_02998

section RatAdelicHelpers

private lemma rat_adelicCurve_logHeight_eq (q : ℚ) :
    (NumberField.adelicCurve ℚ).logHeight q = Height.logHeight₁ q := by
  rw [NumberField.logHeight_adelicCurve_eq]
  simpa only [Rat.cast_id] using NumberField.absLogHeight₁_ratCast (F := ℚ) q

private lemma rat_adelicCurve_mulHeight_eq (q : ℚ) :
    (NumberField.adelicCurve ℚ).mulHeight q = Height.mulHeight₁ q := by
  rw [AdelicCurve.mulHeight_def, rat_adelicCurve_logHeight_eq,
    Height.logHeight₁_eq_log_mulHeight₁, Real.exp_log (Height.mulHeight₁_pos q)]

private lemma rat_adelicCurve_absVal_infinitePlace (q : ℚ) :
    (NumberField.adelicCurve ℚ).absVal (Sum.inl Rat.infinitePlace) q = |(q : ℝ)| := by
  rw [NumberField.adelicCurve_absVal_inl, ← NumberField.InfinitePlace.coe_apply,
    Rat.infinitePlace_apply, Rat.cast_abs]

private lemma rat_adelicCurve_measure_singleton_infinitePlace :
    (NumberField.adelicCurve ℚ).measure {Sum.inl Rat.infinitePlace} = 1 := by
  rw [NumberField.adelicCurve_rat_measure_apply, Measure.count_singleton]

end RatAdelicHelpers

/-! ### Erratum 1: Inverted signs in the height lower bound -/

section Erratum1

private lemma inv_220_le_rpow {x : ℝ} (hx0 : 0 < x) (hx : x ^ 21 ≤ 220 ^ 10) :
    (1 / 220 : ℝ) ≤ x ^ (-(21 / 10 : ℝ)) := by
  rw [Real.rpow_neg hx0.le, one_div, inv_le_inv₀ (by norm_num) (Real.rpow_pos_of_pos hx0 _)]
  refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) ?_
  rw [← Real.rpow_natCast (x ^ (21 / 10 : ℝ)) 10, ← Real.rpow_mul hx0.le,
    show ((21 / 10 : ℝ) * (10 : ℕ) : ℝ) = ((21 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact hx

/-- Counterexample on `NumberField.adelicCurve ℚ` showing that the literal height threshold
`2 * Real.log A + (4 * Real.log A - 2 * X.logHeight 2 - Real.log 4) / ε ≤ X.logHeight β₁` (and
`mainThreshold X A ε ≤ X.logHeight β₁`) fails to imply
`1 + ε / 2 ≤ X.logHeight β₂ / X.logHeight β₁` for distinct solutions `β₁, β₂` with
`0 < X.logHeight β₁ ≤ X.logHeight β₂`. -/
theorem prop_gap1_literal_counterexample :
    let X := NumberField.adelicCurve ℚ
    let α : Fin 1 → ℚ := ![241 / 220]
    let A : ℝ := 1
    let ε : ℝ := 1 / 10
    let S : Set (NumberField.InfinitePlace ℚ ⊕ NumberField.FinitePlace ℚ) :=
      {Sum.inl Rat.infinitePlace}
    let θ : NumberField.InfinitePlace ℚ ⊕ NumberField.FinitePlace ℚ → ℝ := fun _ ↦ 21 / 10
    let β₁ : ℚ := 11 / 10
    let β₂ : ℚ := 12 / 11
    X.IsProper ∧ X.IsNormalized ∧ Function.Injective α ∧ (∀ i, α i ≠ 0) ∧
      MeasurableSet S ∧ X.measure S < ⊤ ∧
      Measurable θ ∧ (∀ ω ∈ S, 0 ≤ θ ω) ∧
      2 + ε ≤ ∫ ω in S, θ ω ∂X.measure ∧
      β₁ ≠ β₂ ∧ IsApproxSol X α A S θ β₁ ∧ IsApproxSol X α A S θ β₂ ∧
      0 < X.logHeight β₁ ∧ X.logHeight β₁ ≤ X.logHeight β₂ ∧
      2 * Real.log A + (4 * Real.log A - 2 * X.logHeight (2 : ℚ) - Real.log 4) / ε ≤
        X.logHeight β₁ ∧
      mainThreshold X A ε ≤ X.logHeight β₁ ∧
      Real.log A ≤ (2 * X.logHeight (2 : ℚ) + Real.log 4) / (2 * ε + 4) ∧
      X.logHeight β₂ / X.logHeight β₁ < 1 + ε / 2 := by
  dsimp only
  set X := NumberField.adelicCurve ℚ
  set α : Fin 1 → ℚ := ![241 / 220]
  set S : Set (NumberField.InfinitePlace ℚ ⊕ NumberField.FinitePlace ℚ) :=
    {Sum.inl Rat.infinitePlace}
  set θ : NumberField.InfinitePlace ℚ ⊕ NumberField.FinitePlace ℚ → ℝ := fun _ ↦ 21 / 10
  set β₁ : ℚ := 11 / 10
  set β₂ : ℚ := 12 / 11
  have hinj : Function.Injective α := fun i j _ ↦ Subsingleton.elim i j
  have hα0 : ∀ i, α i ≠ 0 := fun i ↦ by fin_cases i; norm_num [α]
  have hS_meas : MeasurableSet S := MeasurableSet.of_discrete
  have hS_fin : X.measure S < ⊤ := by
    rw [rat_adelicCurve_measure_singleton_infinitePlace]
    exact ENNReal.one_lt_top
  have hθ_int : ∫ ω in S, θ ω ∂X.measure = 21 / 10 := by
    rw [setIntegral_const, Measure.real, rat_adelicCurve_measure_singleton_infinitePlace,
      ENNReal.toReal_one, one_smul]
  have hH1 : X.mulHeight β₁ = 11 := by
    rw [rat_adelicCurve_mulHeight_eq, Rat.mulHeight₁_eq_max]
    norm_num [β₁]
  have hH2 : X.mulHeight β₂ = 12 := by
    rw [rat_adelicCurve_mulHeight_eq, Rat.mulHeight₁_eq_max]
    norm_num [β₂]
  have hh1 : X.logHeight β₁ = Real.log 11 := by
    rw [← X.log_mulHeight β₁, hH1]
  have hh2 : X.logHeight β₂ = Real.log 12 := by
    rw [← X.log_mulHeight β₂, hH2]
  have hsol1 : IsApproxSol X α 1 S θ β₁ := by
    refine ⟨by norm_num [β₁], fun i ω hω ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hω
    subst hω
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rw [rat_adelicCurve_absVal_infinitePlace, one_mul, hH1]
    have hdiff : |(β₁ - α 0 : ℝ)| = 1 / 220 := by norm_num [β₁, α]
    push_cast
    rw [hdiff]
    exact inv_220_le_rpow (by norm_num) (by norm_num)
  have hsol2 : IsApproxSol X α 1 S θ β₂ := by
    refine ⟨by norm_num [β₂], fun i ω hω ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hω
    subst hω
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rw [rat_adelicCurve_absVal_infinitePlace, one_mul, hH2]
    have hdiff : |(β₂ - α 0 : ℝ)| = 1 / 220 := by norm_num [β₂, α]
    push_cast
    rw [hdiff]
    exact inv_220_le_rpow (by norm_num) (by norm_num)
  have hh1_pos : 0 < X.logHeight β₁ := by
    rw [hh1]
    exact Real.log_pos (by norm_num)
  have hh_le : X.logHeight β₁ ≤ X.logHeight β₂ := by
    rw [hh1, hh2]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hcond_eq :
      2 * Real.log 1 + (4 * Real.log 1 - 2 * X.logHeight (2 : ℚ) - Real.log 4) / (1 / 10) ≤
        X.logHeight β₁ := by
    have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hh_two : 0 ≤ X.logHeight (2 : ℚ) := X.logHeight_nonneg (2 : ℚ)
    rw [Real.log_one]
    linarith [hh1_pos]
  have hmain : mainThreshold X 1 (1 / 10) ≤ X.logHeight β₁ :=
    (mainThreshold_nonpos_of_le_one X zero_lt_one le_rfl (by norm_num)).trans hh1_pos.le
  have hrem : Real.log 1 ≤ (2 * X.logHeight (2 : ℚ) + Real.log 4) / (2 * (1 / 10) + 4) := by
    rw [Real.log_one]
    have hnum : 0 ≤ 2 * X.logHeight (2 : ℚ) + Real.log 4 := by
      linarith [X.logHeight_nonneg (2 : ℚ), Real.log_pos (by norm_num : (1 : ℝ) < 4)]
    exact div_nonneg hnum (by norm_num)
  have hratio : X.logHeight β₂ / X.logHeight β₁ < 1 + (1 / 10 : ℝ) / 2 := by
    rw [hh1, hh2, div_lt_iff₀ (Real.log_pos (by norm_num))]
    have hlog_pow : Real.log ((12 : ℝ) ^ 20) < Real.log ((11 : ℝ) ^ 21) :=
      Real.log_lt_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hlog_pow
    norm_num at hlog_pow
    linarith
  exact ⟨NumberField.isProper_adelicCurve ℚ, NumberField.isNormalized_adelicCurve ℚ,
    hinj, hα0, hS_meas, hS_fin, measurable_const, fun _ _ ↦ by norm_num [θ],
    by linarith [hθ_int], by norm_num [β₁, β₂], hsol1, hsol2, hh1_pos, hh_le, hcond_eq,
    hmain, hrem, hratio⟩

private lemma ratFunc_place_absVal_C {k : Type*} [Field k] (P : TauCeti.Place k (RatFunc k))
    {c : k} (hc : c ≠ 0) : P.absVal (RatFunc.C c) = 1 := by
  rw [← RatFunc.algebraMap_eq_C]
  exact P.absVal_algebraMap hc

/-- Counterexample on the proper normalized non-Northcott adelic curve `RatFunc.adelicCurve ℚ`
showing that `bigApproxSolSet X α 1 S θ (mainThreshold X 1 1)` can be infinite because
`mainThreshold X 1 1 ≤ 0`, admitting every nonzero constant `RatFunc.C q` with `q : ℚ`. -/
theorem thm_main_th_ratFunc_infinite_counterexample :
    let X := RatFunc.adelicCurve ℚ
    let α : Fin 1 → RatFunc ℚ := ![1]
    let A : ℝ := 1
    let ε : ℝ := 1
    let P₀ := TauCeti.Place.infty ℚ
    let P₁ := TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X (R := ℚ))
    let P₂ := TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C (1 : ℚ))
    let S := insert P₀ (insert P₁ (Set.singleton P₂))
    let θ := fun _ ↦ (1 : ℝ)
    X.IsProper ∧ X.IsNormalized ∧ ¬ X.HasNorthcott ∧
      Function.Injective α ∧ (∀ i, α i ≠ 0) ∧
      MeasurableSet S ∧ X.measure S < ⊤ ∧
      2 + ε ≤ ∫ ω in S, θ ω ∂X.measure ∧
      Measurable θ ∧ (∀ ω ∈ S, 0 ≤ θ ω) ∧
      (∀ N : ℕ, A ≤ (4 : ℝ) ^ (2 * N.factorial) * X.mulHeight (α 0) ^ (2 * N.factorial)) ∧
      {β : RatFunc ℚ | β ∈ bigApproxSolSet X α A S θ (mainThreshold X A ε)}.Infinite := by
  dsimp only
  classical
  set X := RatFunc.adelicCurve ℚ
  set α : Fin 1 → RatFunc ℚ := ![1]
  set P₀ := TauCeti.Place.infty ℚ
  set P₁ := TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X (R := ℚ))
  set P₂ := TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C (1 : ℚ))
  set S := insert P₀ (insert P₁ (Set.singleton P₂))
  have hP₁₀ : P₁ ≠ P₀ := TauCeti.Place.adicOfIrreducible_ne_infty _
  have hP₂₀ : P₂ ≠ P₀ := TauCeti.Place.adicOfIrreducible_ne_infty _
  have hP₁₂ : P₁ ≠ P₂ := by
    intro h
    have hass := (TauCeti.Place.adicOfIrreducible_eq_adicOfIrreducible_iff _ _).mp h
    have heq := Polynomial.eq_of_monic_of_associated Polynomial.monic_X
      (Polynomial.monic_X_sub_C (1 : ℚ)) hass
    have hev := congrArg (Polynomial.eval (0 : ℚ)) heq
    norm_num at hev
  have hS_meas : MeasurableSet S := MeasurableSet.of_discrete
  have hS_measure : X.measure S = 3 := by
    let sFin : Finset _ := {P₀, P₁, P₂}
    have hS_eq : S = (↑sFin : Set _) := by
      ext P
      simp only [S, sFin, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff]
      exact or_congr_right (or_congr_right Iff.rfl)
    have hcard : sFin.card = 3 := by
      have h0 : P₀ ∉ ({P₁, P₂} : Finset _) := by simp [hP₁₀.symm, hP₂₀.symm]
      have h1 : P₁ ∉ ({P₂} : Finset _) := by simp [hP₁₂]
      rw [Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem h1, Finset.card_singleton]
    rw [RatFunc.adelicCurve_measure, hS_eq, Measure.count_apply_finset' MeasurableSet.of_discrete,
      hcard]
    norm_num
  have hS_fin : X.measure S < ⊤ := by
    rw [hS_measure]
    exact ENNReal.ofNat_lt_top
  have hθ_int : ∫ _ in S, (1 : ℝ) ∂X.measure = 3 := by
    rw [setIntegral_const, Measure.real, hS_measure, ENNReal.toReal_ofNat, smul_eq_mul, mul_one]
  have hA_bound : ∀ N : ℕ,
      (1 : ℝ) ≤ (4 : ℝ) ^ (2 * N.factorial) * X.mulHeight (α 0) ^ (2 * N.factorial) := by
    intro N
    have hH1 : X.mulHeight (α 0) = 1 := by simp [α]
    rw [hH1, one_pow, mul_one]
    exact one_le_pow₀ (by norm_num)
  have hinf : {β : RatFunc ℚ |
      β ∈ bigApproxSolSet X α 1 S (fun _ ↦ 1) (mainThreshold X 1 1)}.Infinite := by
    let g : ℕ → RatFunc ℚ := fun n ↦ RatFunc.C ((n : ℚ) + 1)
    have hg_inj : Function.Injective g := by
      intro m n hmn
      have hq : ((m : ℚ) + 1) = ((n : ℚ) + 1) := RatFunc.C_injective hmn
      exact_mod_cast add_right_cancel hq
    refine (Set.infinite_range_of_injective hg_inj).mono ?_
    rintro _ ⟨n, rfl⟩
    rw [Set.mem_ofPred_eq, bigApproxSolSet_mainThreshold_eq_approxSolSet_of_le_one X α S
      (fun _ ↦ 1) zero_lt_one le_rfl zero_lt_one, mem_approxSolSet_iff]
    refine ⟨?_, fun i ω _ ↦ ?_⟩
    · intro h0
      have hq0 : ((n : ℚ) + 1) = 0 := RatFunc.C_injective (h0.trans (map_zero RatFunc.C).symm)
      linarith [Nat.cast_nonneg (α := ℚ) n]
    · have hHc : X.mulHeight (g n) = 1 := by
        rw [AdelicCurve.mulHeight_def, RatFunc.logHeight_adelicCurve_eq, RatFunc.logHeight₁_C,
          Real.exp_zero]
      rw [one_mul, hHc, Real.one_rpow, RatFunc.adelicCurve_absVal]
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      have hsub_eq : g n - α 0 = RatFunc.C (((n : ℚ) + 1) - 1) := by
        simp [g, α]
      rw [hsub_eq]
      rcases eq_or_ne (((n : ℚ) + 1) - 1) 0 with h0 | hne
      · simp [h0]
      · rw [ratFunc_place_absVal_C ω hne]
  exact ⟨RatFunc.isProper_adelicCurve ℚ, RatFunc.isNormalized_adelicCurve ℚ,
    RatFunc.not_hasNorthcott_adelicCurve_rat, fun i j _ ↦ Subsingleton.elim i j,
    fun i ↦ by fin_cases i; exact one_ne_zero, hS_meas, hS_fin, by linarith [hθ_int],
    measurable_const, fun _ _ ↦ zero_le_one, hA_bound, hinf⟩

end Erratum1

/-! ### Erratum 2: Reversed parameter inequality `A ≤ 4^(2N!) ∏ H(α_i)^(2N!/n)` -/

section Erratum2

/-- The parameter `N(n, ε) = max ⌈21² log(2n)⌉ ⌈49 log(2n) / ε²⌉` used in the paper's second gap
principle and quantitative main theorem. -/
noncomputable def paperN (n : ℕ) (ε : ℝ) : ℕ :=
  max (Nat.ceil (21 ^ 2 * Real.log (2 * (n : ℝ))))
    (Nat.ceil (49 * Real.log (2 * (n : ℝ)) / ε ^ 2))

/-- Defining equation of `Papers.arxiv_2308_02998.paperN`. -/
theorem paperN_def (n : ℕ) (ε : ℝ) :
    paperN n ε =
      max (Nat.ceil (21 ^ 2 * Real.log (2 * (n : ℝ))))
        (Nat.ceil (49 * Real.log (2 * (n : ℝ)) / ε ^ 2)) :=
  rfl

/-- The logarithmic-length scale parameter `Γ(n, N) = 8 n N² N!` used in the paper's second gap
principle. -/
noncomputable def paperGamma (n N : ℕ) : ℝ :=
  8 * (n : ℝ) * (N : ℝ) ^ 2 * (N.factorial : ℝ)

/-- Defining equation of `Papers.arxiv_2308_02998.paperGamma`. -/
theorem paperGamma_def (n N : ℕ) :
    paperGamma n N = 8 * (n : ℝ) * (N : ℝ) ^ 2 * (N.factorial : ℝ) :=
  rfl

private lemma two_le_paperN_one_one : 2 ≤ paperN 1 1 := by
  rw [paperN_def]
  refine le_max_of_le_left ?_
  have hlog2 := Real.log_two_gt_d9
  have hlt : ((1 : ℕ) : ℝ) < 21 ^ 2 * Real.log (2 * ((1 : ℕ) : ℝ)) := by
    rw [Nat.cast_one, mul_one]
    linarith
  exact Nat.lt_ceil.mpr hlt

private lemma one_lt_paperGamma_of_two_le {N : ℕ} (hN : 2 ≤ N) : 1 < paperGamma 1 N := by
  rw [paperGamma_def, Nat.cast_one, mul_one]
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hfac : (1 : ℝ) ≤ (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  nlinarith

private def dyadicStepSeq (step m : ℕ) : ℕ := step ^ m * 10

private noncomputable def dyadicSum (step k : ℕ) : ℚ :=
  ∑ m ∈ Finset.Icc 1 k, (2 : ℚ) ^ (-(dyadicStepSeq step m : ℤ))

private def dyadicNum (step k : ℕ) : ℕ :=
  ∑ m ∈ Finset.Icc 1 k, 2 ^ (dyadicStepSeq step k - dyadicStepSeq step m)

private lemma ten_le_dyadicStepSeq (step : ℕ) (hstep : 1 ≤ step) (m : ℕ) :
    10 ≤ dyadicStepSeq step m := by
  simpa [dyadicStepSeq] using Nat.le_mul_of_pos_left 10 (pow_pos hstep m)

private lemma strictMono_dyadicStepSeq {step : ℕ} (hstep : 2 ≤ step) :
    StrictMono (dyadicStepSeq step) := by
  intro a b hab
  exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hstep hab) (by norm_num)

private lemma le_dyadicStepSeq {step : ℕ} (hstep : 2 ≤ step) (m : ℕ) :
    m ≤ dyadicStepSeq step m := by
  induction m with
  | zero => simp [dyadicStepSeq]
  | succ m ih =>
    have hlt : dyadicStepSeq step m < dyadicStepSeq step (m + 1) :=
      strictMono_dyadicStepSeq hstep (Nat.lt_succ_self m)
    omega

private lemma add_le_dyadicStepSeq_add {step : ℕ} (hstep : 2 ≤ step) (a t : ℕ) :
    dyadicStepSeq step a + t ≤ dyadicStepSeq step (a + t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hlt : dyadicStepSeq step (a + t) < dyadicStepSeq step (a + t + 1) :=
      strictMono_dyadicStepSeq hstep (Nat.lt_succ_self (a + t))
    rw [show a + (t + 1) = a + t + 1 from (Nat.add_assoc a t 1).symm]
    omega

private lemma three_mul_le_dyadicStepSeq_succ_sub_one {step : ℕ} (hstep : 6 ≤ step) (k : ℕ) :
    3 * dyadicStepSeq step k ≤ dyadicStepSeq step (k + 1) - 1 := by
  have h10 : 10 ≤ dyadicStepSeq step k := ten_le_dyadicStepSeq step (by omega) k
  have heq : dyadicStepSeq step (k + 1) = step * dyadicStepSeq step k := by
    simp [dyadicStepSeq, pow_succ', mul_assoc]
  have hmul : 6 * dyadicStepSeq step k ≤ step * dyadicStepSeq step k :=
    Nat.mul_le_mul_right _ hstep
  omega

private lemma dyadicSum_eq_div {step k : ℕ} (hstep : 2 ≤ step) :
    dyadicSum step k =
      (((dyadicNum step k : ℕ) : ℤ) : ℚ) / (((2 ^ dyadicStepSeq step k : ℕ) : ℤ) : ℚ) := by
  rw [dyadicSum, dyadicNum, Int.cast_natCast, Int.cast_natCast, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmk : m ≤ k := (Finset.mem_Icc.mp hm).2
  have hM : dyadicStepSeq step m ≤ dyadicStepSeq step k :=
    (strictMono_dyadicStepSeq hstep).monotone hmk
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, zpow_neg, zpow_natCast]
  have hsplit : (2 : ℚ) ^ dyadicStepSeq step k =
      (2 : ℚ) ^ (dyadicStepSeq step k - dyadicStepSeq step m) * (2 : ℚ) ^ dyadicStepSeq step m := by
    rw [← pow_add, Nat.sub_add_cancel hM]
  rw [hsplit]
  have hne : (2 : ℚ) ^ (dyadicStepSeq step k - dyadicStepSeq step m) ≠ 0 := by positivity
  rw [div_mul_cancel_left₀ hne]

private lemma not_two_dvd_dyadicNum {step k : ℕ} (hstep : 2 ≤ step) (hk : 1 ≤ k) :
    ¬ 2 ∣ dyadicNum step k := by
  rw [dyadicNum, ← Finset.insert_right_Ico hk]
  have hnotmem : k ∉ Finset.Ico 1 k := by simp
  rw [Finset.sum_insert hnotmem, Nat.sub_self, pow_zero]
  have hdvd : 2 ∣ ∑ m ∈ Finset.Ico 1 k, 2 ^ (dyadicStepSeq step k - dyadicStepSeq step m) := by
    refine Finset.dvd_sum fun m hm ↦ ?_
    have hmk : m < k := (Finset.mem_Ico.mp hm).2
    have hM : dyadicStepSeq step m < dyadicStepSeq step k := strictMono_dyadicStepSeq hstep hmk
    exact dvd_pow_self 2 (Nat.sub_ne_zero_of_lt hM)
  intro htot
  have h1 : 2 ∣ 1 := (Nat.dvd_add_left hdvd).mp htot
  norm_num at h1

private lemma dyadicSum_pos (step : ℕ) {k : ℕ} (hk : 1 ≤ k) : 0 < dyadicSum step k := by
  rw [dyadicSum]
  refine Finset.sum_pos' (fun m _ ↦ by positivity)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩, by positivity⟩

private lemma dyadicSum_strictMono (step : ℕ) : StrictMono (dyadicSum step) := by
  intro a b hab
  have hIcc : Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Icc (a + 1) b := by
    ext m
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 1) b) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_Icc] at hm1 hm2
    omega
  rw [dyadicSum, dyadicSum, hIcc, Finset.sum_union hdisj]
  have hpos : 0 < ∑ m ∈ Finset.Icc (a + 1) b, (2 : ℚ) ^ (-(dyadicStepSeq step m : ℤ)) :=
    Finset.sum_pos' (fun m _ ↦ by positivity)
      ⟨b, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by positivity⟩
  linarith

private lemma sum_Icc_half_pow (k : ℕ) :
    ∑ m ∈ Finset.Icc 1 k, (1 / 2 : ℚ) ^ m = 1 - (1 / 2 : ℚ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert (by simp), ih]
    ring

private lemma dyadicSum_lt_one {step : ℕ} (hstep : 2 ≤ step) (k : ℕ) : dyadicSum step k < 1 := by
  calc
    dyadicSum step k ≤ ∑ m ∈ Finset.Icc 1 k, (1 / 2 : ℚ) ^ m := by
      refine Finset.sum_le_sum fun m _ ↦ ?_
      rw [zpow_neg, zpow_natCast, ← inv_pow, one_div]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_dyadicStepSeq hstep m)
    _ = 1 - (1 / 2 : ℚ) ^ k := sum_Icc_half_pow k
    _ < 1 := by linarith [show (0 : ℚ) < (1 / 2 : ℚ) ^ k from by positivity]

private lemma mulHeight₁_dyadicSum {step k : ℕ} (hstep : 2 ≤ step) (hk : 1 ≤ k) :
    Height.mulHeight₁ (dyadicSum step k) = (2 : ℝ) ^ dyadicStepSeq step k := by
  have hcopNat : Nat.Coprime (dyadicNum step k) (2 ^ dyadicStepSeq step k) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr (not_two_dvd_dyadicNum hstep hk)).symm).pow_right _
  have hcopInt : IsCoprime ((dyadicNum step k : ℕ) : ℤ) ((2 ^ dyadicStepSeq step k : ℕ) : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcopNat)
  have hlt1 : dyadicSum step k < 1 := dyadicSum_lt_one hstep k
  rw [dyadicSum_eq_div hstep] at hlt1 ⊢
  have hnum_lt : ((dyadicNum step k : ℕ) : ℚ) < ((2 ^ dyadicStepSeq step k : ℕ) : ℚ) := by
    have hpos : (0 : ℚ) < ((2 ^ dyadicStepSeq step k : ℕ) : ℚ) := by positivity
    rw [Int.cast_natCast, Int.cast_natCast, div_lt_one hpos] at hlt1
    exact hlt1
  have hnum_lt_real : ((dyadicNum step k : ℕ) : ℝ) < ((2 ^ dyadicStepSeq step k : ℕ) : ℝ) := by
    exact_mod_cast (by exact_mod_cast hnum_lt : dyadicNum step k < 2 ^ dyadicStepSeq step k)
  rw [Rat.mulHeight₁_intCast_div_of_isCoprime hcopInt, Int.cast_natCast, Int.cast_natCast,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _),
    max_eq_right hnum_lt_real.le]
  norm_cast

private lemma sum_range_half_le (r : ℕ) : ∑ j ∈ Finset.range r, (1 / 2 : ℝ) ^ j ≤ 2 := by
  have heq : ∀ n : ℕ, ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j = 2 - 2 * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rw [heq r]
  linarith [show (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ r from by positivity]

private lemma dyadicSum_tail_le {step k K : ℕ} (hstep : 2 ≤ step) (hkK : k ≤ K) :
    ((dyadicSum step (K + 1) - dyadicSum step k : ℚ) : ℝ) ≤
      (1 / 2 : ℝ) ^ (dyadicStepSeq step (k + 1) - 1) := by
  have hIcc : Finset.Icc 1 (K + 1) = Finset.Icc 1 k ∪ Finset.Icc (k + 1) (K + 1) := by
    ext m
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) (K + 1)) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_Icc] at hm1 hm2
    omega
  have hsub_eq : dyadicSum step (K + 1) - dyadicSum step k =
      ∑ m ∈ Finset.Icc (k + 1) (K + 1), (2 : ℚ) ^ (-(dyadicStepSeq step m : ℤ)) := by
    rw [dyadicSum, dyadicSum, hIcc, Finset.sum_union hdisj]
    ring
  rw [hsub_eq, Rat.cast_sum]
  have hle_sum :
      ∑ m ∈ Finset.Icc (k + 1) (K + 1), (((2 : ℚ) ^ (-(dyadicStepSeq step m : ℤ)) : ℚ) : ℝ) ≤
        ∑ m ∈ Finset.Icc (k + 1) (K + 1),
          (1 / 2 : ℝ) ^ dyadicStepSeq step (k + 1) * (1 / 2 : ℝ) ^ (m - (k + 1)) := by
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hkm : k + 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hM_le : dyadicStepSeq step (k + 1) + (m - (k + 1)) ≤ dyadicStepSeq step m := by
      have h := add_le_dyadicStepSeq_add hstep (k + 1) (m - (k + 1))
      rwa [Nat.add_sub_cancel' hkm] at h
    have hcast : (((2 : ℚ) ^ (-(dyadicStepSeq step m : ℤ)) : ℚ) : ℝ) =
        (1 / 2 : ℝ) ^ dyadicStepSeq step m := by
      push_cast
      rw [zpow_neg, zpow_natCast, ← inv_pow, one_div]
    rw [hcast, ← pow_add]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hM_le
  have hshift :
      ∑ m ∈ Finset.Icc (k + 1) (K + 1), (1 / 2 : ℝ) ^ (m - (k + 1)) =
        ∑ j ∈ Finset.range (K + 1 - k), (1 / 2 : ℝ) ^ j := by
    refine Finset.sum_bij (fun m _ ↦ m - (k + 1))
      (fun m hm ↦ by simp only [Finset.mem_Icc] at hm; simp only [Finset.mem_range]; omega)
      (fun m₁ hm₁ m₂ hm₂ heq ↦ by
        simp only [Finset.mem_Icc] at hm₁ hm₂
        omega)
      (fun j hj ↦ ⟨j + (k + 1), by
        simp only [Finset.mem_range] at hj
        simp only [Finset.mem_Icc]
        omega, by omega⟩)
      (fun _ _ ↦ rfl)
  have h1_pos : 1 ≤ dyadicStepSeq step (k + 1) :=
    le_trans (by norm_num) (ten_le_dyadicStepSeq step (by omega) (k + 1))
  calc
    ∑ m ∈ Finset.Icc (k + 1) (K + 1), (((2 : ℚ) ^ (-(dyadicStepSeq step m : ℤ)) : ℚ) : ℝ)
      ≤ ∑ m ∈ Finset.Icc (k + 1) (K + 1),
          (1 / 2 : ℝ) ^ dyadicStepSeq step (k + 1) * (1 / 2 : ℝ) ^ (m - (k + 1)) := hle_sum
    _ = (1 / 2 : ℝ) ^ dyadicStepSeq step (k + 1) *
          ∑ m ∈ Finset.Icc (k + 1) (K + 1), (1 / 2 : ℝ) ^ (m - (k + 1)) :=
        (Finset.mul_sum _ _ _).symm
    _ = (1 / 2 : ℝ) ^ dyadicStepSeq step (k + 1) *
          ∑ j ∈ Finset.range (K + 1 - k), (1 / 2 : ℝ) ^ j := by rw [hshift]
    _ ≤ (1 / 2 : ℝ) ^ dyadicStepSeq step (k + 1) * 2 :=
        mul_le_mul_of_nonneg_left (sum_range_half_le _) (by positivity)
    _ = (1 / 2 : ℝ) ^ (dyadicStepSeq step (k + 1) - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel h1_pos, pow_succ]
        ring

private lemma isApproxSol_dyadicSum {step K : ℕ} (hstep : 6 ≤ step) {k : ℕ}
    (hk : k ∈ Finset.Icc 1 K) :
    IsApproxSol (NumberField.adelicCurve ℚ) ![dyadicSum step (K + 1)] 1
      {Sum.inl Rat.infinitePlace} (fun _ ↦ 3) (dyadicSum step k) := by
  simp only [Finset.mem_Icc] at hk
  refine ⟨(dyadicSum_pos step hk.1).ne', fun i ω hω ↦ ?_⟩
  rw [Set.mem_singleton_iff] at hω
  subst hω
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  rw [rat_adelicCurve_absVal_infinitePlace, one_mul, rat_adelicCurve_mulHeight_eq,
    mulHeight₁_dyadicSum (by omega) hk.1, Matrix.cons_val_zero]
  dsimp only
  have hlt : dyadicSum step k < dyadicSum step (K + 1) :=
    dyadicSum_strictMono step (by omega)
  have habs : |((dyadicSum step k - dyadicSum step (K + 1) : ℚ) : ℝ)| =
      ((dyadicSum step (K + 1) - dyadicSum step k : ℚ) : ℝ) := by
    push_cast
    rw [abs_sub_comm]
    exact abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hlt.le))
  rw [habs]
  calc
    ((dyadicSum step (K + 1) - dyadicSum step k : ℚ) : ℝ)
      ≤ (1 / 2 : ℝ) ^ (dyadicStepSeq step (k + 1) - 1) := dyadicSum_tail_le (by omega) hk.2
    _ ≤ (1 / 2 : ℝ) ^ (3 * dyadicStepSeq step k) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (three_mul_le_dyadicStepSeq_succ_sub_one hstep k)
    _ = ((2 : ℝ) ^ dyadicStepSeq step k) ^ (-(3 : ℝ)) := by
        rw [Real.rpow_neg (by positivity), one_div, inv_pow,
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_comm 3, pow_mul]

private lemma approxSolSet_finite_rat (α₀ : ℚ) :
    (approxSolSet (NumberField.adelicCurve ℚ) ![α₀] 1
      {Sum.inl Rat.infinitePlace} (fun _ ↦ 3)).Finite := by
  set X := NumberField.adelicCurve ℚ
  set S : Set (NumberField.InfinitePlace ℚ ⊕ NumberField.FinitePlace ℚ) :=
    {Sum.inl Rat.infinitePlace}
  let C : ℝ := (Real.log 2 + X.logHeight α₀) / 2
  have hfin : ({β : ℚ | X.logHeight β ≤ C}.insert α₀).Finite :=
    ((NumberField.hasNorthcott_adelicCurve ℚ).finite_logHeight_le C).insert α₀
  refine hfin.subset fun β hβ ↦ ?_
  rw [mem_approxSolSet_iff] at hβ
  by_cases hβα : β = α₀
  · subst hβα
    exact Set.mem_insert _ _
  · refine Set.mem_insert_of_mem α₀ ?_
    rw [Set.mem_ofPred_eq]
    have hliou := (integral_liouville_inequality X hβα (U := S) MeasurableSet.of_discrete).2
    have hpt := hβ.absVal_sub_le 0 (Set.mem_singleton _)
    have hpos : 0 < X.absVal (Sum.inl Rat.infinitePlace) (β - α₀) :=
      (X.absVal (Sum.inl Rat.infinitePlace)).pos (sub_ne_zero.mpr hβα)
    have hlog_pt : Real.log (X.absVal (Sum.inl Rat.infinitePlace) (β - α₀)) ≤
        -3 * X.logHeight β := by
      have hH_pos : 0 < X.mulHeight β := X.mulHeight_pos β
      calc
        Real.log (X.absVal (Sum.inl Rat.infinitePlace) (β - α₀))
          ≤ Real.log ((1 * X.mulHeight β) ^ (-(3 : ℝ))) := Real.log_le_log hpos hpt
        _ = -3 * X.logHeight β := by
          rw [one_mul, Real.log_rpow hH_pos, X.log_mulHeight]
    have hint_eq : ∫ ω in S, Real.log (X.absVal ω (β - α₀)) ∂X.measure =
        Real.log (X.absVal (Sum.inl Rat.infinitePlace) (β - α₀)) := by
      have hcongr : ∫ ω in S, Real.log (X.absVal ω (β - α₀)) ∂X.measure =
          ∫ _ in S, Real.log (X.absVal (Sum.inl Rat.infinitePlace) (β - α₀)) ∂X.measure := by
        refine setIntegral_congr_fun MeasurableSet.of_discrete fun ω hω ↦ ?_
        rw [Set.mem_singleton_iff] at hω
        subst hω
        rfl
      rw [hcongr, setIntegral_const, Measure.real, rat_adelicCurve_measure_singleton_infinitePlace,
        ENNReal.toReal_one, one_smul]
    rw [hint_eq] at hliou
    change X.logHeight β ≤ (Real.log 2 + X.logHeight α₀) / 2
    linarith

private lemma pigeonhole_interval_gap {N M_cov : ℕ} (hMN : M_cov < N) (a b : Fin M_cov → ℝ)
    (ha_pos : ∀ j, 0 < a j) (f : ℕ → ℝ) (hf_pos : ∀ k ∈ Finset.Icc 1 N, 0 < f k)
    (hcov : {f k | k ∈ Finset.Icc 1 N} ⊆ ⋃ j, Set.Icc (a j) (b j)) :
    ∃ (j : Fin M_cov) (k₁ k₂ : ℕ), 1 ≤ k₁ ∧ k₁ < k₂ ∧ k₂ ≤ N ∧ f k₂ / f k₁ ≤ b j / a j := by
  classical
  have hmem : ∀ k : ↥(Finset.Icc 1 N), ∃ j : Fin M_cov, f k.1 ∈ Set.Icc (a j) (b j) := by
    intro k
    have hfk : f k.1 ∈ ⋃ j, Set.Icc (a j) (b j) := hcov ⟨k.1, k.2, rfl⟩
    simpa only [Set.mem_iUnion] using hfk
  let φ : ↥(Finset.Icc 1 N) → Fin M_cov := fun k ↦ Classical.choose (hmem k)
  have hcard : Fintype.card (Fin M_cov) < Fintype.card ↥(Finset.Icc 1 N) := by
    rw [Fintype.card_fin, Fintype.card_coe, Nat.card_Icc]
    omega
  obtain ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩, hne, hφ⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard
  have hne_nat : k₁ ≠ k₂ := fun h ↦ hne (Subtype.ext h)
  have h₁ : f k₁ ∈ Set.Icc (a (φ ⟨k₁, hk₁⟩)) (b (φ ⟨k₁, hk₁⟩)) :=
    Classical.choose_spec (hmem ⟨k₁, hk₁⟩)
  have h₂ : f k₂ ∈ Set.Icc (a (φ ⟨k₂, hk₂⟩)) (b (φ ⟨k₂, hk₂⟩)) :=
    Classical.choose_spec (hmem ⟨k₂, hk₂⟩)
  rw [hφ] at h₁
  rcases lt_or_gt_of_ne hne_nat with hlt | hlt
  · refine ⟨φ ⟨k₂, hk₂⟩, k₁, k₂, (Finset.mem_Icc.mp hk₁).1, hlt,
      (Finset.mem_Icc.mp hk₂).2, ?_⟩
    rw [div_le_div_iff₀ (hf_pos k₁ hk₁) (ha_pos _)]
    exact mul_le_mul h₂.2 h₁.1 (ha_pos _).le ((hf_pos k₂ hk₂).le.trans h₂.2)
  · refine ⟨φ ⟨k₂, hk₂⟩, k₂, k₁, (Finset.mem_Icc.mp hk₂).1, hlt,
      (Finset.mem_Icc.mp hk₁).2, ?_⟩
    rw [div_le_div_iff₀ (hf_pos k₂ hk₂) (ha_pos _)]
    exact mul_le_mul h₁.2 h₂.1 (ha_pos _).le ((hf_pos k₁ hk₁).le.trans h₁.2)

private lemma dyadicSum_mulHeight_not_covered {N : ℕ} {Γ : ℝ} (hΓ : 1 < Γ) (hN : 2 ≤ N)
    {M_cov : ℕ} (hMN : M_cov ≤ N - 1) (a b : Fin M_cov → ℝ)
    (hab : ∀ j, 0 < a j ∧ a j < b j ∧ Real.log (b j / a j) ≤ Γ) :
    ¬ ({(NumberField.adelicCurve ℚ).mulHeight (dyadicSum (2 * (Nat.ceil Γ + 1)) k) |
        k ∈ Finset.Icc 1 N} ⊆ ⋃ j, Set.Icc (a j) (b j)) := by
  set step := 2 * (Nat.ceil Γ + 1)
  have hstep6 : 6 ≤ step := by
    have hceil2 : 2 ≤ Nat.ceil Γ := Nat.lt_ceil.mpr (by exact_mod_cast hΓ)
    omega
  intro hcov
  obtain ⟨j, k₁, k₂, hk₁, hk₁₂, _, hdiv⟩ := pigeonhole_interval_gap (by omega) a b
    (fun j ↦ (hab j).1) (fun k ↦ (NumberField.adelicCurve ℚ).mulHeight (dyadicSum step k))
    (fun k _ ↦ (NumberField.adelicCurve ℚ).mulHeight_pos _) hcov
  have hH1 : (NumberField.adelicCurve ℚ).mulHeight (dyadicSum step k₁) =
      (2 : ℝ) ^ dyadicStepSeq step k₁ := by
    rw [rat_adelicCurve_mulHeight_eq, mulHeight₁_dyadicSum (by omega) hk₁]
  have hH2 : (NumberField.adelicCurve ℚ).mulHeight (dyadicSum step k₂) =
      (2 : ℝ) ^ dyadicStepSeq step k₂ := by
    rw [rat_adelicCurve_mulHeight_eq, mulHeight₁_dyadicSum (by omega) (hk₁.trans hk₁₂.le)]
  have hM_le : dyadicStepSeq step k₁ ≤ dyadicStepSeq step k₂ :=
    (strictMono_dyadicStepSeq (by omega)).monotone hk₁₂.le
  have hpow_div : (2 : ℝ) ^ (dyadicStepSeq step k₂ - dyadicStepSeq step k₁) ≤ b j / a j := by
    rw [hH1, hH2, div_eq_mul_inv, ← pow_sub₀ (2 : ℝ) (by norm_num) hM_le] at hdiv
    exact hdiv
  have hlog_le : ((dyadicStepSeq step k₂ - dyadicStepSeq step k₁ : ℕ) : ℝ) * Real.log 2 ≤
      Real.log (b j / a j) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpow_div
  have hM_succ : dyadicStepSeq step (k₁ + 1) ≤ dyadicStepSeq step k₂ :=
    (strictMono_dyadicStepSeq (by omega)).monotone hk₁₂
  have hM_diff : (step - 1) * dyadicStepSeq step k₁ ≤
      dyadicStepSeq step k₂ - dyadicStepSeq step k₁ := by
    have heq : dyadicStepSeq step (k₁ + 1) = step * dyadicStepSeq step k₁ := by
      simp [dyadicStepSeq, pow_succ', mul_assoc]
    have hsub1 : step * dyadicStepSeq step k₁ - dyadicStepSeq step k₁ =
        (step - 1) * dyadicStepSeq step k₁ := by
      rw [Nat.sub_mul, one_mul]
    omega
  have hstep_gt : 2 * Γ < (dyadicStepSeq step k₂ - dyadicStepSeq step k₁ : ℕ) := by
    have hceil : Γ ≤ (Nat.ceil Γ : ℝ) := Nat.le_ceil Γ
    have h10 : (10 : ℝ) ≤ (dyadicStepSeq step k₁ : ℝ) := by
      exact_mod_cast ten_le_dyadicStepSeq step (by omega) k₁
    have hsub_cast : (2 * Γ + 1 : ℝ) ≤ ((step - 1 : ℕ) : ℝ) := by
      have hstep_cast : (step : ℝ) = 2 * ((Nat.ceil Γ : ℝ) + 1) := by
        exact_mod_cast show step = 2 * (Nat.ceil Γ + 1) from rfl
      have h1 : 1 ≤ step := by omega
      rw [Nat.cast_sub h1, Nat.cast_one, hstep_cast]
      linarith
    have hcast_diff : ((step - 1 : ℕ) : ℝ) * (dyadicStepSeq step k₁ : ℝ) ≤
        ((dyadicStepSeq step k₂ - dyadicStepSeq step k₁ : ℕ) : ℝ) := by
      exact_mod_cast hM_diff
    nlinarith
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hcontra : Γ < Real.log (b j / a j) := by
    have hmul : Γ < ((dyadicStepSeq step k₂ - dyadicStepSeq step k₁ : ℕ) : ℝ) * Real.log 2 := by
      nlinarith
    exact hmul.trans_le hlog_le
  linarith [(hab j).2.2]

private lemma dyadicSum_logHeight_not_covered {N : ℕ} {Γ : ℝ} (hΓ : 1 < Γ) (hN : 2 ≤ N)
    {M_cov : ℕ} (hMN : M_cov ≤ N - 1) (a b : Fin M_cov → ℝ)
    (hab : ∀ j, 0 < a j ∧ a j < b j ∧ b j / a j ≤ Γ) :
    ¬ ({(NumberField.adelicCurve ℚ).logHeight (dyadicSum (2 * (Nat.ceil Γ + 1)) k) |
        k ∈ Finset.Icc 1 N} ⊆ ⋃ j, Set.Icc (a j) (b j)) := by
  set step := 2 * (Nat.ceil Γ + 1)
  have hstep6 : 6 ≤ step := by
    have hceil2 : 2 ≤ Nat.ceil Γ := Nat.lt_ceil.mpr (by exact_mod_cast hΓ)
    omega
  have hlog_eq : ∀ k ≥ 1, (NumberField.adelicCurve ℚ).logHeight (dyadicSum step k) =
      (dyadicStepSeq step k : ℝ) * Real.log 2 := by
    intro k hk
    rw [← (NumberField.adelicCurve ℚ).log_mulHeight, rat_adelicCurve_mulHeight_eq,
      mulHeight₁_dyadicSum (by omega) hk, Real.log_pow]
  have hlog_pos : ∀ k ∈ Finset.Icc 1 N,
      0 < (NumberField.adelicCurve ℚ).logHeight (dyadicSum step k) := by
    intro k hk
    rw [hlog_eq k (Finset.mem_Icc.mp hk).1]
    have h10 : 0 < dyadicStepSeq step k := Nat.lt_of_lt_of_le (by norm_num)
      (ten_le_dyadicStepSeq step (by omega) k)
    exact mul_pos (Nat.cast_pos.mpr h10) (Real.log_pos one_lt_two)
  intro hcov
  obtain ⟨j, k₁, k₂, hk₁, hk₁₂, _, hdiv⟩ := pigeonhole_interval_gap (by omega) a b
    (fun j ↦ (hab j).1) (fun k ↦ (NumberField.adelicCurve ℚ).logHeight (dyadicSum step k))
    hlog_pos hcov
  rw [hlog_eq k₁ hk₁, hlog_eq k₂ (hk₁.trans hk₁₂.le)] at hdiv
  have hM1_pos : (0 : ℝ) < (dyadicStepSeq step k₁ : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) (ten_le_dyadicStepSeq step (by omega) k₁)
  have hdiv_M : (dyadicStepSeq step k₂ : ℝ) / (dyadicStepSeq step k₁ : ℝ) ≤ b j / a j := by
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    simpa only [mul_div_mul_right _ _ hlog2_ne] using hdiv
  have hM_succ : dyadicStepSeq step (k₁ + 1) ≤ dyadicStepSeq step k₂ :=
    (strictMono_dyadicStepSeq (by omega)).monotone hk₁₂
  have hstep_le : (step : ℝ) ≤ (dyadicStepSeq step k₂ : ℝ) / (dyadicStepSeq step k₁ : ℝ) := by
    rw [le_div_iff₀ hM1_pos]
    have heq : (step : ℝ) * (dyadicStepSeq step k₁ : ℝ) = (dyadicStepSeq step (k₁ + 1) : ℝ) := by
      exact_mod_cast show step * dyadicStepSeq step k₁ = dyadicStepSeq step (k₁ + 1) by
        simp [dyadicStepSeq, pow_succ', mul_assoc]
    rw [heq]
    exact_mod_cast hM_succ
  have hΓ_lt_step : Γ < (step : ℝ) := by
    have hceil : Γ ≤ (Nat.ceil Γ : ℝ) := Nat.le_ceil Γ
    have hstep_cast : (step : ℝ) = 2 * ((Nat.ceil Γ : ℝ) + 1) := by
      exact_mod_cast show step = 2 * (Nat.ceil Γ + 1) from rfl
    linarith
  linarith [(hab j).2.2]

/-- Counterexample on `NumberField.adelicCurve ℚ` showing that the reversed parameter inequality
`A ≤ 4 ^ (2 * N!) * ∏ H(α_i) ^ (2 * N! / n)` invalidates both the interval covering claim and
the quantitative cardinality bound when `n = 1`, `A = 1`, `ε = 1`,
`S = {Sum.inl Rat.infinitePlace}`, and `θ = fun _ ↦ 3`: all standing hypotheses hold, the partial
sums `β k` (`1 ≤ k ≤ K`) all belong to `bigApproxSolSet X α A S θ (mainThreshold X A ε)` (and
satisfy `4 * Real.log 2 ≤ X.logHeight (β k)` and `A ≤ X.mulHeight (β k)`), `bigApproxSolSet` is
finite with cardinality exceeding `(N - 1) * (1 + Real.log Γ / Real.log (1 + ε / 2))`, and
neither `{X.mulHeight (β k) | k ∈ Finset.Icc 1 N}` nor
`{X.logHeight (β k) | k ∈ Finset.Icc 1 N}` can be covered by at most `N - 1` intervals of
logarithmic length (or ratio) at most `Γ`. -/
theorem prop_gap2_and_thm_main_literal_counterexample :
    let X := NumberField.adelicCurve ℚ
    let A : ℝ := 1
    let ε : ℝ := 1
    let S : Set (NumberField.InfinitePlace ℚ ⊕ NumberField.FinitePlace ℚ) :=
      {Sum.inl Rat.infinitePlace}
    let θ : NumberField.InfinitePlace ℚ ⊕ NumberField.FinitePlace ℚ → ℝ := fun _ ↦ 3
    let N := paperN 1 ε
    let Γ := paperGamma 1 N
    let K := Nat.ceil ((N - 1 : ℝ) * (1 + Real.log Γ / Real.log (1 + ε / 2))) + N + 2
    let step := 2 * (Nat.ceil Γ + 1)
    let M : ℕ → ℕ := fun m ↦ step ^ m * 10
    let β : ℕ → ℚ := fun k ↦ ∑ m ∈ Finset.Icc 1 k, (2 : ℚ) ^ (-(M m : ℤ))
    let α₀ : ℚ := ∑ m ∈ Finset.Icc 1 (K + 1), (2 : ℚ) ^ (-(M m : ℤ))
    let α : Fin 1 → ℚ := ![α₀]
    X.IsProper ∧ X.IsNormalized ∧ X.HasNorthcott ∧
      Function.Injective α ∧ (∀ i, α i ≠ 0) ∧
      MeasurableSet S ∧ X.measure S < ⊤ ∧
      Measurable θ ∧ (∀ ω ∈ S, 0 ≤ θ ω) ∧
      2 + ε ≤ ∫ ω in S, θ ω ∂X.measure ∧
      A ≤ (4 : ℝ) ^ (2 * N.factorial) *
        (∏ i : Fin 1, X.mulHeight (α i) ^ ((2 * (N.factorial : ℝ)) / (1 : ℝ))) ∧
      (∀ k ∈ Finset.Icc 1 K,
        β k ∈ bigApproxSolSet X α A S θ (mainThreshold X A ε) ∧
          4 * Real.log 2 ≤ X.logHeight (β k) ∧ A ≤ X.mulHeight (β k)) ∧
      (bigApproxSolSet X α A S θ (mainThreshold X A ε)).Finite ∧
      ¬ ((bigApproxSolSet X α A S θ (mainThreshold X A ε)).ncard : ℝ) <
        (N - 1 : ℝ) * (1 + Real.log Γ / Real.log (1 + ε / 2)) ∧
      ¬ ((bigApproxSolSet X α A S θ (sharpGap1Threshold X A ε)).ncard : ℝ) <
        (N - 1 : ℝ) * (1 + Real.log Γ / Real.log (1 + ε / 2)) ∧
      (∀ (M_cov : ℕ), M_cov ≤ N - 1 → ∀ a b : Fin M_cov → ℝ,
        (∀ j, 0 < a j ∧ a j < b j ∧ Real.log (b j / a j) ≤ Γ) →
        ¬ ({X.mulHeight (β k) | k ∈ Finset.Icc 1 N} ⊆ ⋃ j, Set.Icc (a j) (b j))) ∧
      (∀ (M_cov : ℕ), M_cov ≤ N - 1 → ∀ a b : Fin M_cov → ℝ,
        (∀ j, 0 < a j ∧ a j < b j ∧ b j / a j ≤ Γ) →
        ¬ ({X.logHeight (β k) | k ∈ Finset.Icc 1 N} ⊆ ⋃ j, Set.Icc (a j) (b j))) := by
  dsimp only
  set X := NumberField.adelicCurve ℚ
  set N := paperN 1 1
  set Γ := paperGamma 1 N
  set K := Nat.ceil ((N - 1 : ℝ) * (1 + Real.log Γ / Real.log (1 + 1 / 2))) + N + 2
  set step := 2 * (Nat.ceil Γ + 1)
  let S : Set (NumberField.InfinitePlace ℚ ⊕ NumberField.FinitePlace ℚ) :=
    {Sum.inl Rat.infinitePlace}
  let θ : NumberField.InfinitePlace ℚ ⊕ NumberField.FinitePlace ℚ → ℝ := fun _ ↦ 3
  let α : Fin 1 → ℚ := ![dyadicSum step (K + 1)]
  have hN2 : 2 ≤ N := two_le_paperN_one_one
  have hΓ1 : 1 < Γ := one_lt_paperGamma_of_two_le hN2
  have hstep6 : 6 ≤ step := by
    have hceil2 : 2 ≤ Nat.ceil Γ := Nat.lt_ceil.mpr (by exact_mod_cast hΓ1)
    omega
  have hS_meas : MeasurableSet S := MeasurableSet.of_discrete
  have hS_fin : X.measure S < ⊤ := by
    rw [rat_adelicCurve_measure_singleton_infinitePlace]
    exact ENNReal.one_lt_top
  have hθ_int : ∫ ω in S, θ ω ∂X.measure = 3 := by
    rw [setIntegral_const, Measure.real, rat_adelicCurve_measure_singleton_infinitePlace,
      ENNReal.toReal_one, one_smul]
  have hA_bound : (1 : ℝ) ≤ (4 : ℝ) ^ (2 * N.factorial) *
      (∏ i : Fin 1, X.mulHeight (α i) ^ ((2 * (N.factorial : ℝ)) / (1 : ℝ))) := by
    rw [Fin.prod_univ_one]
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ (2 * N.factorial) := one_le_pow₀ (by norm_num)
    have hH : (1 : ℝ) ≤ X.mulHeight (α 0) ^ ((2 * (N.factorial : ℝ)) / (1 : ℝ)) :=
      Real.one_le_rpow (X.one_le_mulHeight (α 0)) (by positivity)
    exact one_le_mul_of_one_le_of_one_le h4 hH
  have hsol_all : ∀ k ∈ Finset.Icc 1 K,
      dyadicSum step k ∈ bigApproxSolSet X α 1 S θ (mainThreshold X 1 1) ∧
        4 * Real.log 2 ≤ X.logHeight (dyadicSum step k) ∧
        (1 : ℝ) ≤ X.mulHeight (dyadicSum step k) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hsol := isApproxSol_dyadicSum hstep6 hk
    have hbig : dyadicSum step k ∈ bigApproxSolSet X α 1 S θ (mainThreshold X 1 1) := by
      rw [bigApproxSolSet_mainThreshold_eq_approxSolSet_of_le_one X α S θ
        zero_lt_one le_rfl zero_lt_one, mem_approxSolSet_iff]
      exact hsol
    have hlog_eq : X.logHeight (dyadicSum step k) = (dyadicStepSeq step k : ℝ) * Real.log 2 := by
      rw [← X.log_mulHeight, rat_adelicCurve_mulHeight_eq, mulHeight₁_dyadicSum (by omega) hk1,
        Real.log_pow]
    have h4log : 4 * Real.log 2 ≤ X.logHeight (dyadicSum step k) := by
      rw [hlog_eq]
      have h4M : (4 : ℝ) ≤ (dyadicStepSeq step k : ℝ) := by
        exact_mod_cast le_trans (by norm_num) (ten_le_dyadicStepSeq step (by omega) k)
      exact mul_le_mul_of_nonneg_right h4M (Real.log_pos one_lt_two).le
    exact ⟨hbig, h4log, X.one_le_mulHeight _⟩
  have hfin_approx : (approxSolSet X α 1 S θ).Finite :=
    approxSolSet_finite_rat (dyadicSum step (K + 1))
  have hfin_main : (bigApproxSolSet X α 1 S θ (mainThreshold X 1 1)).Finite :=
    hfin_approx.subset (bigApproxSolSet_subset_approxSolSet _ _ _ _ _ _)
  have hfin_sharp : (bigApproxSolSet X α 1 S θ (sharpGap1Threshold X 1 1)).Finite :=
    hfin_approx.subset (bigApproxSolSet_subset_approxSolSet _ _ _ _ _ _)
  have hsharp_eq : sharpGap1Threshold X 1 1 = 4 * Real.log 2 := by
    have hh2 : X.logHeight (2 : ℚ) = Real.log 2 := by
      rw [← X.log_mulHeight, rat_adelicCurve_mulHeight_eq, ← Nat.cast_two,
        Rat.mulHeight₁_natCast]
      norm_num
    rw [sharpGap1Threshold_def, Real.log_one, hh2, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  have hcard_sharp : K ≤ (bigApproxSolSet X α 1 S θ (sharpGap1Threshold X 1 1)).ncard := by
    let s : Finset ℚ := (Finset.Icc 1 K).image (dyadicSum step)
    have hsub : (↑s : Set ℚ) ⊆ bigApproxSolSet X α 1 S θ (sharpGap1Threshold X 1 1) := by
      rintro q hq
      rw [Finset.mem_coe, Finset.mem_image] at hq
      rcases hq with ⟨k, hk, rfl⟩
      rw [mem_bigApproxSolSet_iff, hsharp_eq]
      exact ⟨(mem_bigApproxSolSet_iff _ _ _ _ _ _).mp (hsol_all k hk).1 |>.1, (hsol_all k hk).2.1⟩
    have hscard : s.card = K := by
      rw [Finset.card_image_of_injective _ (dyadicSum_strictMono step).injective, Nat.card_Icc]
      omega
    have hle := Set.ncard_le_ncard hsub hfin_sharp
    rwa [Set.ncard_coe_finset, hscard] at hle
  have hcard_main : K ≤ (bigApproxSolSet X α 1 S θ (mainThreshold X 1 1)).ncard := by
    have hsub : bigApproxSolSet X α 1 S θ (sharpGap1Threshold X 1 1) ⊆
        bigApproxSolSet X α 1 S θ (mainThreshold X 1 1) :=
      bigApproxSolSet_anti X α 1 S θ
        ((mainThreshold_nonpos_of_le_one X zero_lt_one le_rfl zero_lt_one).trans
          (by rw [hsharp_eq]; exact mul_nonneg (by norm_num) (Real.log_pos one_lt_two).le))
    exact hcard_sharp.trans (Set.ncard_le_ncard hsub hfin_main)
  have hK_ge : (N - 1 : ℝ) * (1 + Real.log Γ / Real.log (1 + (1 : ℝ) / 2)) ≤ (K : ℝ) := by
    have hceil : (N - 1 : ℝ) * (1 + Real.log Γ / Real.log (1 + (1 : ℝ) / 2)) ≤
        (Nat.ceil ((N - 1 : ℝ) * (1 + Real.log Γ / Real.log (1 + (1 : ℝ) / 2))) : ℝ) :=
      Nat.le_ceil _
    have hKN : Nat.ceil ((N - 1 : ℝ) * (1 + Real.log Γ / Real.log (1 + (1 : ℝ) / 2))) ≤ K := by
      omega
    exact hceil.trans (Nat.cast_le.mpr hKN)
  have hnot_lt_main :
      ¬ ((bigApproxSolSet X α 1 S θ (mainThreshold X 1 1)).ncard : ℝ) <
        (N - 1 : ℝ) * (1 + Real.log Γ / Real.log (1 + (1 : ℝ) / 2)) := by
    have h1 : (K : ℝ) ≤ ((bigApproxSolSet X α 1 S θ (mainThreshold X 1 1)).ncard : ℝ) := by
      exact_mod_cast hcard_main
    linarith
  have hnot_lt_sharp :
      ¬ ((bigApproxSolSet X α 1 S θ (sharpGap1Threshold X 1 1)).ncard : ℝ) <
        (N - 1 : ℝ) * (1 + Real.log Γ / Real.log (1 + (1 : ℝ) / 2)) := by
    have h1 : (K : ℝ) ≤ ((bigApproxSolSet X α 1 S θ (sharpGap1Threshold X 1 1)).ncard : ℝ) := by
      exact_mod_cast hcard_sharp
    linarith
  refine ⟨NumberField.isProper_adelicCurve ℚ, NumberField.isNormalized_adelicCurve ℚ,
    NumberField.hasNorthcott_adelicCurve ℚ, fun i j _ ↦ Subsingleton.elim i j,
    fun i ↦ by fin_cases i; exact (dyadicSum_pos step (by omega)).ne',
    hS_meas, hS_fin, measurable_const, fun _ _ ↦ by norm_num [θ], by linarith [hθ_int],
    hA_bound, hsol_all, hfin_main, hnot_lt_main, hnot_lt_sharp,
    fun _ hMN a b hab ↦ dyadicSum_mulHeight_not_covered hΓ1 hN2 hMN a b hab,
    fun _ hMN a b hab ↦ dyadicSum_logHeight_not_covered hΓ1 hN2 hMN a b hab⟩

end Erratum2

/-! ### Erratum 3: Interval-scale bound in the proof of Theorem 1.2 -/

section Erratum3

/-- Counterexample to the inequality `1 / Γ ≤ Real.log a / Real.log b` used in the proof of the
main theorem when `1 < a < b` and `Real.log (b / a) = Γ`. -/
theorem interval_logLength_bound_counterexample :
    let Γ : ℝ := 10
    let a : ℝ := 2
    let b : ℝ := 2 * Real.exp 10
    1 < a ∧ a < b ∧ Real.log (b / a) = Γ ∧ Real.log a / Real.log b < 1 / Γ := by
  dsimp only
  have hexp1 : 1 < Real.exp 10 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hlogb : Real.log (2 * Real.exp 10) = Real.log 2 + 10 := by
    rw [Real.log_mul (by norm_num) (Real.exp_pos 10).ne', Real.log_exp]
  have hdiv_eq : (2 * Real.exp 10) / 2 = Real.exp 10 := by ring
  refine ⟨by norm_num, by linarith, by rw [hdiv_eq, Real.log_exp], ?_⟩
  rw [hlogb, div_lt_div_iff₀ (by linarith [Real.log_pos one_lt_two]) (by norm_num)]
  linarith [Real.log_two_lt_d9]

end Erratum3

end Papers.arxiv_2308_02998
