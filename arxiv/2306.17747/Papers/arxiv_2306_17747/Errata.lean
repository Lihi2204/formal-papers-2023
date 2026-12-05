module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Booker, Manuel Miranda, Jesús A. Moreno
   López, José María Ramos Fernández, Max Reddel, Valeria Widler, Filippo Zimmaro, Alberto
   Antonioni, The Anh Han, "Discriminatory or Samaritan -- which AI is needed for humanity? An
   Evolutionary Game Theory Analysis of Hybrid Human-AI populations", arXiv:2306.17747 (v1),
   https://arxiv.org/abs/2306.17747v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17747.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hybrid Human-AI Evolutionary Prisoner's Dilemma: Source Discrepancies and Counterexamples

Formalization of the four mathematical discrepancies in the compiled preprint of
Booker et al. (`arXiv:2306.17747v1`), together with genuine Prisoner's Dilemma counterexamples
and algebraic identities relating the printed expressions to the intended model formulas
established in `Papers.arxiv_2306_17747.Defs`.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `printedTransPlusEq6`, `erratum_eq6_counterexample`:
  the printed leading prefactor `(N - k) / k` in the upward transition rate `T^+(k)` disagrees
  with the intended Moran/Fermi rate `transPlus` on genuine donation-game parameters and violates
  the transition-probability sub-normalization `T^+(k) + T^-(k) ≤ 1`.
- `printedRoleModelFactorGD`, `printedRoleModelFactorGD_eq_succ_mul`, `erratum_GD_counterexample`:
  the printed closed form `(N - 1)! (M + 1)! / (N - 1 + M)!` for `G_D(N, M)` exceeds the true
  product `∏_{k=1}^{N-1} (N - k) / (N - k + M) = roleModelFactorG .D N M` by the factor `M + 1`.
- `printedAlphaCritEqual`, `samaritanAlphaCrit_equal_tolerance`, `erratum_alphaCrit_counterexample`:
  for equal selection intensities `β_H = β_AI = β > 0` and `T > R`, the critical AI fraction
  `samaritanAlphaCrit β β (T - R)` simplifies to `1 - exp(-β * (T - R))` rather than the printed
  expression `exp(-(β / 2) * (T - R)) / (exp((β / 2) * (T - R)) + exp(-(β / 2) * (T - R)))`.
- `printedTransMinusHetero`, `erratum_appendix_transMinus_counterexample`:
  the printed heterogeneous-tolerance downward transition rate `T^-(k)` repeats the `T^+(k)`
  prefactors and fails to reduce to `transMinus` even when `β_H = β_AI = β`.

## Source correspondence

- `sections/models_and_methods.tex:118`: printed upward transition probability `T^+(k)` with
  leading factor `(N - k) / k` (`printedTransPlusEq6`).
- `sections/results.tex:29, 71`: printed closed-form expression for `G_D(N, M)` with `(M + 1)!`
  in the numerator (`printedRoleModelFactorGD`).
- `sections/results.tex:155, 159`: general critical AI fraction `α_c` (`samaritanAlphaCrit`) and
  its printed equal-tolerance reduction (`printedAlphaCritEqual`).
- `sections/formulas.tex:9`: printed heterogeneous-tolerance downward transition probability
  `T^-(k)` (`printedTransMinusHetero`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_17747

/-! ### 1. Upward transition prefactor in `sections/models_and_methods.tex:118` -/

/-- Literal transcription of the upward transition rate `T^+(k)` printed in
`sections/models_and_methods.tex:118`, which carries the leading factor `(N - k) / k` instead of
`(N - k) / N`. -/
def printedTransPlusEq6 (R S T P β : ℝ) (ai : AIStrategy) (N M k : ℕ) : ℝ :=
  (((N : ℝ) - (k : ℝ)) / (k : ℝ)) *
    (((k : ℝ) + (1 - kroneckerDelta ai .IR) * kroneckerDelta ai .C * (M : ℝ)) /
      ((N : ℝ) + (M : ℝ))) *
    fermiProb β (defectPayoffFinite R S T P ai N M k) (coopPayoffFinite R S T P ai N M k)

theorem printedTransPlusEq6_def (R S T P β : ℝ) (ai : AIStrategy) (N M k : ℕ) :
    printedTransPlusEq6 R S T P β ai N M k =
      (((N : ℝ) - (k : ℝ)) / (k : ℝ)) *
        (((k : ℝ) + (1 - kroneckerDelta ai .IR) * kroneckerDelta ai .C * (M : ℝ)) /
          ((N : ℝ) + (M : ℝ))) *
        fermiProb β (defectPayoffFinite R S T P ai N M k)
          (coopPayoffFinite R S T P ai N M k) := by rfl

private lemma fermiProb_pos_local (β fA fB : ℝ) : 0 < fermiProb β fA fB := by
  rw [fermiProb_def]
  positivity

/-- Counterexample to the printed `T^+(k)` prefactor in `sections/models_and_methods.tex:118`:
on donation-game Prisoner's Dilemma payoffs `(R, S, T, P) = (1, -1, 2, 0)` satisfying
`S < P < R < T` (`-1 < 0 < 1 < 2`) with `β = 1`, `ai = .C`, `N = 3`, `M = 1`, and `k = 2`, the
printed formula equals `(3 / 8) * fermiProb ...` whereas `transPlus` equals
`(1 / 4) * fermiProb ...`, so they are distinct; moreover, at neutral selection `β = 0` with
`N = 3`, `M = 0`, `k = 1`, `printedTransPlusEq6` equals `1 / 3` whereas `transPlus` equals `1 / 9`,
and with `N = 5`, `M = 3`, `k = 1`, `printedTransPlusEq6` equals `1` while `transMinus` is strictly
positive, violating the sub-normalization `T^+(k) + T^-(k) ≤ 1`. -/
theorem erratum_eq6_counterexample :
    ((-1 : ℝ) < 0 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) < 2) ∧
      printedTransPlusEq6 1 (-1) 2 0 1 .C 3 1 2 ≠ transPlus 1 (-1) 2 0 1 .C 3 1 2 ∧
      printedTransPlusEq6 1 (-1) 2 0 0 .C 3 0 1 = 1 / 3 ∧
      transPlus 1 (-1) 2 0 0 .C 3 0 1 = 1 / 9 ∧
      printedTransPlusEq6 1 (-1) 2 0 0 .C 5 3 1 = 1 ∧
      1 < printedTransPlusEq6 1 (-1) 2 0 0 .C 5 3 1 + transMinus 1 (-1) 2 0 0 .C 5 3 1 := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · rw [printedTransPlusEq6_def, transPlus_def]
    have hne : AIStrategy.C ≠ AIStrategy.IR := by decide
    rw [kroneckerDelta_of_ne hne, kroneckerDelta_self]
    have hf : 0 < fermiProb 1 (defectPayoffFinite 1 (-1) 2 0 .C 3 1 2)
        (coopPayoffFinite 1 (-1) 2 0 .C 3 1 2) := fermiProb_pos_local _ _ _
    intro h
    norm_num at h
    linarith
  · rw [printedTransPlusEq6_def, fermiProb_def]
    have hne : AIStrategy.C ≠ AIStrategy.IR := by decide
    rw [kroneckerDelta_of_ne hne, kroneckerDelta_self]
    norm_num
  · rw [transPlus_def, fermiProb_def]
    have hne : AIStrategy.C ≠ AIStrategy.IR := by decide
    rw [kroneckerDelta_of_ne hne, kroneckerDelta_self]
    norm_num
  · rw [printedTransPlusEq6_def, fermiProb_def]
    have hne : AIStrategy.C ≠ AIStrategy.IR := by decide
    rw [kroneckerDelta_of_ne hne, kroneckerDelta_self]
    norm_num
  · have hp : printedTransPlusEq6 1 (-1) 2 0 0 .C 5 3 1 = 1 := by
      rw [printedTransPlusEq6_def, fermiProb_def]
      have hne : AIStrategy.C ≠ AIStrategy.IR := by decide
      rw [kroneckerDelta_of_ne hne, kroneckerDelta_self]
      norm_num
    rw [hp, transMinus_def, fermiProb_def]
    have hne : AIStrategy.C ≠ AIStrategy.IR := by decide
    rw [kroneckerDelta_of_ne hne, kroneckerDelta_self]
    norm_num

/-! ### 2. Structural factor `G_D(N, M)` in `sections/results.tex:29, 71` -/

/-- Literal transcription of the closed-form structural factor `G_D(N, M)` printed in
`sections/results.tex:29, 71`, which writes `(M + 1)!` instead of `M!` in the numerator. -/
def printedRoleModelFactorGD (N M : ℕ) : ℝ :=
  (((N - 1).factorial : ℝ) * ((M + 1).factorial : ℝ)) / ((N - 1 + M).factorial : ℝ)

theorem printedRoleModelFactorGD_def (N M : ℕ) :
    printedRoleModelFactorGD N M =
      (((N - 1).factorial : ℝ) * ((M + 1).factorial : ℝ)) /
        ((N - 1 + M).factorial : ℝ) := by rfl

/-- The printed closed form `printedRoleModelFactorGD N M` equals `(M + 1)` times the true
structural role-model factor `roleModelFactorG .D N M`. -/
theorem printedRoleModelFactorGD_eq_succ_mul (N M : ℕ) :
    printedRoleModelFactorGD N M = ((M : ℝ) + 1) * roleModelFactorG .D N M := by
  rw [printedRoleModelFactorGD_def, roleModelFactorG_D, Nat.factorial_succ]
  push_cast
  ring

/-- Counterexample to the printed `G_D(N, M)` closed form in `sections/results.tex:29, 71`:
for `N = 2` humans and `M = 1` malicious AI agent, the defining product
`∏_{k=1}^{N-1} (N - k) / (N - k + M)` and `roleModelFactorG .D 2 1` both equal `1 / 2`, whereas
`printedRoleModelFactorGD 2 1 = 1`. -/
theorem erratum_GD_counterexample :
    printedRoleModelFactorGD 2 1 = 1 ∧
      roleModelFactorG .D 2 1 = 1 / 2 ∧
      (∏ k ∈ Finset.range (2 - 1),
        (((2 : ℝ) - ((k : ℝ) + 1)) / ((2 : ℝ) - ((k : ℝ) + 1) + (1 : ℝ)))) = 1 / 2 ∧
      (∏ k ∈ Finset.range (2 - 1),
        (((2 : ℝ) - ((k : ℝ) + 1)) / ((2 : ℝ) - ((k : ℝ) + 1) + (1 : ℝ)))) ≠
        printedRoleModelFactorGD 2 1 := by
  have hp : printedRoleModelFactorGD 2 1 = 1 := by
    rw [printedRoleModelFactorGD_def]
    norm_num
  have hr : roleModelFactorG .D 2 1 = 1 / 2 := by
    rw [roleModelFactorG_D]
    norm_num
  have hprod :
      (∏ k ∈ Finset.range (2 - 1),
        (((2 : ℝ) - ((k : ℝ) + 1)) / ((2 : ℝ) - ((k : ℝ) + 1) + (1 : ℝ)))) = 1 / 2 := by
    norm_num
  refine ⟨hp, hr, hprod, ?_⟩
  rw [hprod, hp]
  norm_num

/-! ### 3. Equal-tolerance critical AI fraction `α_c` in `sections/results.tex:159` -/

/-- Literal transcription of the equal-tolerance (`β_H = β_AI = β`) critical AI fraction `α_c`
printed in `sections/results.tex:159`. -/
def printedAlphaCritEqual (β gapTR : ℝ) : ℝ :=
  Real.exp (-(β / 2) * gapTR) / (Real.exp (β / 2 * gapTR) + Real.exp (-(β / 2) * gapTR))

theorem printedAlphaCritEqual_def (β gapTR : ℝ) :
    printedAlphaCritEqual β gapTR =
      Real.exp (-(β / 2) * gapTR) /
        (Real.exp (β / 2 * gapTR) + Real.exp (-(β / 2) * gapTR)) := by rfl

/-- Exact algebraic simplification of `samaritanAlphaCrit β β gapTR` when `β * gapTR ≠ 0`:
`α_c = 1 - exp(-β * gapTR)`. -/
theorem samaritanAlphaCrit_equal_tolerance {β gapTR : ℝ} (h : β * gapTR ≠ 0) :
    samaritanAlphaCrit β β gapTR = 1 - Real.exp (-(β * gapTR)) := by
  rw [samaritanAlphaCrit_def, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hy : β * gapTR = β / 2 * gapTR + β / 2 * gapTR := by ring
  rw [hy, Real.exp_add, Real.exp_neg, neg_add, Real.exp_add, Real.exp_neg]
  set u : ℝ := Real.exp (β / 2 * gapTR)
  have hu_pos : 0 < u := Real.exp_pos _
  have hu_ne : u ≠ 0 := hu_pos.ne'
  have hu_ne_one : u ≠ 1 := by
    intro h1
    have harg0 : β / 2 * gapTR = 0 := Real.exp_injective (by simpa [u] using h1)
    apply h
    linarith
  have hsq_ne : u * u - 1 ≠ 0 := by
    intro h0
    have hsq : u * u = 1 := sub_eq_zero.mp h0
    have h1 : u = 1 := by nlinarith
    exact hu_ne_one h1
  have hcosh_ne : (u + u⁻¹) / 2 ≠ 0 := by positivity
  have hprod_eq : (1 + u * u) * ((u - u⁻¹) / 2 / ((u + u⁻¹) / 2)) = u * u - 1 := by
    field_simp
    ring
  rw [hprod_eq]
  have hsq2_ne : u ^ 2 - 1 ≠ 0 := by
    intro h0
    apply hsq_ne
    linarith
  rw [inv_eq_iff_eq_inv]
  field_simp
  ring

/-- Counterexample to the printed equal-tolerance critical AI threshold in
`sections/results.tex:159`: on donation-game Prisoner's Dilemma payoffs
`(R, S, T, P) = (1, -1, 2, 0)` satisfying `S < P < R < T` with `β = 1` and `gapTR = 2 - 1 = 1`,
the true critical threshold `samaritanAlphaCrit 1 1 1 = 1 - exp(-1)` is strictly greater than
`1 / 2`, whereas the printed formula `printedAlphaCritEqual 1 1` is strictly less than `1 / 2`,
hence they disagree. -/
theorem erratum_alphaCrit_counterexample :
    ((-1 : ℝ) < 0 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) < 2) ∧
      samaritanAlphaCrit 1 1 1 = 1 - Real.exp (-1) ∧
      1 / 2 < samaritanAlphaCrit 1 1 1 ∧
      printedAlphaCritEqual 1 1 < 1 / 2 ∧
      printedAlphaCritEqual 1 1 ≠ samaritanAlphaCrit 1 1 1 := by
  have hcrit : samaritanAlphaCrit 1 1 1 = 1 - Real.exp (-1) := by
    have hne : (1 : ℝ) * 1 ≠ 0 := by norm_num
    have h := samaritanAlphaCrit_equal_tolerance hne
    simpa using h
  have hgt : 1 / 2 < samaritanAlphaCrit 1 1 1 := by
    rw [hcrit]
    have he1 : (2 : ℝ) < Real.exp 1 := by
      have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    have hinv : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg]
      rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 1 / 2)]
      norm_num
      exact he1
    linarith
  have hlt : printedAlphaCritEqual 1 1 < 1 / 2 := by
    rw [printedAlphaCritEqual_def]
    have hpos1 : 0 < Real.exp (1 / 2 * 1) := Real.exp_pos _
    have hpos2 : 0 < Real.exp (-(1 / 2) * 1) := Real.exp_pos _
    have hexp_lt : Real.exp (-(1 / 2) * 1) < Real.exp (1 / 2 * 1) := by
      apply Real.exp_lt_exp.mpr
      norm_num
    rw [div_lt_iff₀ (by linarith)]
    linarith
  refine ⟨by norm_num, hcrit, hgt, hlt, ?_⟩
  linarith

/-! ### 4. Heterogeneous-tolerance downward rate `T^-(k)` in `sections/formulas.tex:9` -/

/-- Literal transcription of the heterogeneous-tolerance downward transition rate `T^-(k)` printed
in `sections/formulas.tex:9`, which repeats the defector/cooperator prefactors `(N - k) / N`,
`k / (N + M)`, and `δ_C M / (N + M)` from `T^+(k)` instead of the downward prefactors `k / N`,
`(N - k) / (N + M)`, and `δ_D M / (N + M)`. -/
def printedTransMinusHetero (R S T P βH βAI : ℝ) (ai : AIStrategy) (N M k : ℕ) : ℝ :=
  (((N : ℝ) - (k : ℝ)) / (N : ℝ)) *
    (((k : ℝ) / ((N : ℝ) + (M : ℝ))) *
        fermiProb βH (coopPayoffFinite R S T P ai N M k) (defectPayoffFinite R S T P ai N M k) +
      (((1 - kroneckerDelta ai .IR) * kroneckerDelta ai .C * (M : ℝ)) / ((N : ℝ) + (M : ℝ))) *
        fermiProb βAI (coopPayoffFinite R S T P ai N M k)
          (defectPayoffFinite R S T P ai N M k))

theorem printedTransMinusHetero_def (R S T P βH βAI : ℝ) (ai : AIStrategy) (N M k : ℕ) :
    printedTransMinusHetero R S T P βH βAI ai N M k =
      (((N : ℝ) - (k : ℝ)) / (N : ℝ)) *
        (((k : ℝ) / ((N : ℝ) + (M : ℝ))) *
            fermiProb βH (coopPayoffFinite R S T P ai N M k)
              (defectPayoffFinite R S T P ai N M k) +
          (((1 - kroneckerDelta ai .IR) * kroneckerDelta ai .C * (M : ℝ)) /
              ((N : ℝ) + (M : ℝ))) *
            fermiProb βAI (coopPayoffFinite R S T P ai N M k)
              (defectPayoffFinite R S T P ai N M k)) := by rfl

/-- Counterexample to the printed heterogeneous downward transition rate in
`sections/formulas.tex:9`: on donation-game Prisoner's Dilemma payoffs
`(R, S, T, P) = (1, -1, 2, 0)` satisfying `S < P < R < T` with equal intensities `βH = βAI = 1`,
Samaritan AI `ai = .C`, `N = 3`, `M = 1`, and `k = 1`, `printedTransMinusHetero` equals
`(1 / 3) * fermiProb ...` whereas `transMinus` (and `transMinusHetero`) equals
`(1 / 6) * fermiProb ...`, so the printed formula fails to specialize to `transMinus` when
`βH = βAI`. -/
theorem erratum_appendix_transMinus_counterexample :
    ((-1 : ℝ) < 0 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) < 2) ∧
      printedTransMinusHetero 1 (-1) 2 0 1 1 .C 3 1 1 ≠ transMinus 1 (-1) 2 0 1 .C 3 1 1 ∧
      printedTransMinusHetero 1 (-1) 2 0 1 1 .C 3 1 1 ≠
        transMinusHetero 1 (-1) 2 0 1 1 .C 3 1 1 := by
  have heq : transMinusHetero 1 (-1) 2 0 1 1 .C 3 1 1 = transMinus 1 (-1) 2 0 1 .C 3 1 1 := by
    rw [transMinusHetero_def, transMinus_def]
    ring
  have hne_tm :
      printedTransMinusHetero 1 (-1) 2 0 1 1 .C 3 1 1 ≠ transMinus 1 (-1) 2 0 1 .C 3 1 1 := by
    rw [printedTransMinusHetero_def, transMinus_def]
    have hne : AIStrategy.C ≠ AIStrategy.IR := by decide
    rw [kroneckerDelta_of_ne hne, kroneckerDelta_self]
    have hf : 0 < fermiProb 1 (coopPayoffFinite 1 (-1) 2 0 .C 3 1 1)
        (defectPayoffFinite 1 (-1) 2 0 .C 3 1 1) := fermiProb_pos_local _ _ _
    intro h
    norm_num at h
    linarith
  refine ⟨by norm_num, hne_tm, ?_⟩
  rw [heq]
  exact hne_tm

end Papers.arxiv_2306_17747
