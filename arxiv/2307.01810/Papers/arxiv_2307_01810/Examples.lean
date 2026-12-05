module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac M. Sonin, "Symmetric Case of Locks,
   Bombs and Testing Model", arXiv:2307.01810 (v1), https://arxiv.org/abs/2307.01810. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01810.Stage3Nash

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric LBT Model: Worked Examples, Table Verifications, Errata Witnesses, and Non-Vacuity

This module formalizes all worked examples, tables, rational evaluations, additional
`README.md#formalization-notes`
counterexamples, and the joint intended-domain non-vacuity witness for Isaac M. Sonin's
*"Symmetric Case of Locks, Bombs and Testing Model"* (`arXiv:2307.01810v1`):

- **Section 1.3 introductory $d$-UAP example (`main.tex:469`)**: `example_intro_uap_n5_x3_m12`
  ($n = 5, x = 3, m = 12$ at $d = 3$ and $d = 2$).
- **Example $A(2, 1)$ (`\label{A21}`, `main.tex:760-827, 904-906, 1148-1176`, Tables 1–3)**:
  symbolic cell weights, column sums $m(x)$, posterior probabilities $\theta(t, x)$, exact rational
  values at $a = 7/12, b = 9/12, p = 3/5$, and compiling counterexamples for the transposed
  numbers at `main.tex:824-826` (`erratum_exA21_line824_probs_ne`), the posterior-sum typo in
  `(\ref{ttx})` (`erratum_lem1c_mVal_posterior_sum_ne`), and the suboptimal $m \in \{2, 4\}$
  entries in Table 3 (`erratum_table3_m2_m4_ne`).
- **Example $A(3, 2)$ (`main.tex:910-912`)**: `example_A32_ratios` ($r_{3,2}(1) = r_{3,2}(2) =
  21/5$).
- **Example $A(3, 1)$ (`main.tex:958-969, 1215-1277`, Tables 4–5)**: symbolic cell sizes and
  weights (`example_A31_cells_and_weights`) and exact rational values at $a = 7/12, b = 9/12$
  (`example_A31_rational`).
- **Example $A(7, 3)$ (`main.tex:1183-1194`)**: exact rational ratios $r_{7,3}(1 \dots 6)$,
  advantage levels $d_{7,3}(1 \dots 5) = 1$, $d_{7,3}(6) = 2$, optimal conditional values and
  $m = 15$ tuples $T(2, 15) = (2, 1, 2, 0)$ and $T(6, 15) = (2, 2, 1, 0)$
  (`example_A73_ratios_and_advLevels`, `example_A73_tuples_and_values`), plus counterexample for
  the typographical `m p^-(2)` at `main.tex:1187` (`erratum_exA73_line1187_x2_ne`).
- **Joint Non-Vacuity Witness (`joint_nonvacuity_slbt_A73`)**: verifies joint satisfiability of all
  standing and theorem hypotheses, strict non-tie conditions, strict $x$-monotonicity, Remark 3
  posterior monotonicity, and Stage 3 Nash equilibrium on $A(7, 3, 15)$.

## Main declarations

- `Papers.arxiv_2307_01810.example_intro_uap_n5_x3_m12`.
- `Papers.arxiv_2307_01810.example_A21_symbolic`,
  `Papers.arxiv_2307_01810.example_A21_rational`,
  `Papers.arxiv_2307_01810.example_A21_table3_values`.
- `Papers.arxiv_2307_01810.example_A32_ratios`,
  `Papers.arxiv_2307_01810.example_A31_cells_and_weights`,
  `Papers.arxiv_2307_01810.example_A31_rational`.
- `Papers.arxiv_2307_01810.example_A73_ratios_and_advLevels`,
  `Papers.arxiv_2307_01810.example_A73_tuples_and_values`.
- `Papers.arxiv_2307_01810.erratum_lem1c_mVal_posterior_sum_ne`,
  `Papers.arxiv_2307_01810.erratum_exA21_line824_probs_ne`,
  `Papers.arxiv_2307_01810.erratum_table3_m2_m4_ne`,
  `Papers.arxiv_2307_01810.erratum_exA73_line1187_x2_ne`.
- `Papers.arxiv_2307_01810.joint_nonvacuity_slbt_A73`.

## Source correspondence

Source file: `main.tex` (`arXiv:2307.01810v1`):

- Section 1.3 (`main.tex:469`): `example_intro_uap_n5_x3_m12`.
- Section 3.1 Example $A(2, 1)$ (`\label{A21}`, Tables 1–2): `example_A21_symbolic`,
  `example_A21_rational`.
- Section 3.2 Examples $A(2, 1)$, $A(3, 2)$, $A(3, 1)$ (`main.tex:904-912, 958-969`):
  `example_A21_rational`, `example_A32_ratios`, `example_A31_rational`.
- Section 4.1 Calculations for $A(2, 1)$ (Table 3) & Example $A(7, 3)$ (`main.tex:1148-1194`):
  `example_A21_table3_values`, `example_A73_ratios_and_advLevels`,
  `example_A73_tuples_and_values`.
- Section 6.1 Example $A(3, 1)$ (`\label{A31}`, Tables 4–5): `example_A31_cells_and_weights`,
  `example_A31_rational`.

## Formalization Notes

See `README.md#formalization-notes` for full documentation of the clerical and arithmetic
discrepancies witnessed by `erratum_*` in this module.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2307_01810

section IntroductoryAndA21Examples

/-- Introductory $d$-UAP example (`main.tex:469`): for $n = 5, x = 3, m = 12$, $d = 3$ yields
$T = (3, 1, 1, 0)$ ($3, 3, 4$ bombs in minus boxes and $1, 1$ in plus boxes), while $d = 2$ yields
$T = (3, 0, 1, 1)$ ($3, 3, 3$ in minus boxes and $1, 2$ in plus boxes). -/
theorem example_intro_uap_n5_x3_m12 :
    uapTuple 5 3 3 12 = ⟨3, 1, 1, 0⟩ ∧ uapTuple 5 3 2 12 = ⟨3, 0, 1, 1⟩ := by
  simp [uapTuple_def]

/-- **Example $A(2, 1)$, symbolic formulas** (`\label{A21}`, Tables 1–2, `main.tex:760-822`):
entries $e_1, e_2, e_3, e_4$, unit sum, column sums $m(0), m(1), m(2)$, cell cardinalities
$|G(t, x)| = 2$, and marginal law $g_{2,1}(x)$. -/
theorem example_A21_symbolic (a b : ℝ) :
    symSignalWeight 2 1 a b 0 0 = a * (1 - b) ∧
    symSignalWeight 2 1 a b 0 1 = a * b ∧
    symSignalWeight 2 1 a b 1 1 = (1 - a) * (1 - b) ∧
    symSignalWeight 2 1 a b 1 2 = (1 - a) * b ∧
    a * (1 - b) + a * b + (1 - a) * (1 - b) + (1 - a) * b = 1 ∧
    symMVal 2 1 a b 0 = 2 * (a * (1 - b)) ∧
    symMVal 2 1 a b 1 = a * b + (1 - a) * (1 - b) ∧
    symMVal 2 1 a b 2 = 2 * ((1 - a) * b) ∧
    (Finset.univ.filter fun ω : LockConfig 2 1 × Signal 2 ↦
      falseMinuses ω.1 ω.2 = 0 ∧ minusCount ω.2 = 0).card = 2 ∧
    (Finset.univ.filter fun ω : LockConfig 2 1 × Signal 2 ↦
      falseMinuses ω.1 ω.2 = 0 ∧ minusCount ω.2 = 1).card = 2 ∧
    (Finset.univ.filter fun ω : LockConfig 2 1 × Signal 2 ↦
      falseMinuses ω.1 ω.2 = 1 ∧ minusCount ω.2 = 1).card = 2 ∧
    (Finset.univ.filter fun ω : LockConfig 2 1 × Signal 2 ↦
      falseMinuses ω.1 ω.2 = 1 ∧ minusCount ω.2 = 2).card = 2 ∧
    poissonBinomProb 2 1 a b 0 = a * (1 - b) ∧
    poissonBinomProb 2 1 a b 1 = a * b + (1 - a) * (1 - b) ∧
    poissonBinomProb 2 1 a b 2 = (1 - a) * b := by
  refine ⟨?_, ?_, ?_, ?_, by ring, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [symSignalWeight_def]
  · simp [symSignalWeight_def]
  · simp [symSignalWeight_def]
  · simp [symSignalWeight_def]
  · simp [symMVal_def, symSignalWeight_def]; ring
  · simp [symMVal_def, Finset.sum_range_succ, symSignalWeight_def]
  · simp [symMVal_def, Finset.sum_range_succ, symSignalWeight_def]; ring
  · rw [lem1_card_cellG le_rfl]; norm_num
  · rw [lem1_card_cellG (by omega)]; norm_num
  · rw [lem1_card_cellG le_rfl]; norm_num
  · rw [lem1_card_cellG (by omega)]; norm_num
  · simp [poissonBinomProb_def, jointN1NProb_def, binomProb_def]
  · simp [poissonBinomProb_def, Finset.sum_range_succ, jointN1NProb_def, binomProb_def]
  · simp [poissonBinomProb_def, Finset.sum_range_succ, jointN1NProb_def, binomProb_def]

/-- **Example $A(2, 1)$, exact rational values at $a = 7/12, b = 9/12$**
(`main.tex:904-906, 960, 1150, 1154`):
$(e_1, e_2, e_3, e_4) = (7, 21, 5, 15)/48$, $g_{2,1} = (7/48, 13/24, 5/16) = (21, 78, 45)/144$,
and $r_{2,1}(1) = c = 21/5$. -/
theorem example_A21_rational :
    symSignalWeight 2 1 (7 / 12) (9 / 12) 0 0 = 7 / 48 ∧
    symSignalWeight 2 1 (7 / 12) (9 / 12) 0 1 = 21 / 48 ∧
    symSignalWeight 2 1 (7 / 12) (9 / 12) 1 1 = 5 / 48 ∧
    symSignalWeight 2 1 (7 / 12) (9 / 12) 1 2 = 15 / 48 ∧
    poissonBinomProb 2 1 (7 / 12) (9 / 12) 0 = 21 / 144 ∧
    poissonBinomProb 2 1 (7 / 12) (9 / 12) 1 = 78 / 144 ∧
    poissonBinomProb 2 1 (7 / 12) (9 / 12) 2 = 45 / 144 ∧
    testQuality (7 / 12) (9 / 12) = 21 / 5 ∧
    keyRatio 2 1 (7 / 12) (9 / 12) 1 = 21 / 5 := by
  have hsym := example_A21_symbolic (7 / 12) (9 / 12)
  have ha : (7 / 12 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hb : (9 / 12 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hr := lem2_keyRatio_eq_testQuality (n := 2) (x := 1) (by omega) zero_lt_one (by omega) ha hb
  rw [show (2 - 1 : ℕ) = 1 from rfl] at hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsym.1]; norm_num
  · rw [hsym.2.1]; norm_num
  · rw [hsym.2.2.1]; norm_num
  · rw [hsym.2.2.2.1]; norm_num
  · rw [hsym.2.2.2.2.2.2.2.2.2.2.2.2.1]; norm_num
  · rw [hsym.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; norm_num
  · rw [hsym.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; norm_num
  · rw [testQuality_def]; norm_num
  · rw [hr, testQuality_def]; norm_num

/-- **Erratum witness (`main.tex:824-826`)**: at $a = 7/12, b = 9/12$, the printed vector
$(e_1, e_2, e_3, e_4) = (21, 5, 15, 7)/48$ and $g_{2,1} = (21, 20, 7)/48$ do not match the model
formulas (whereas `main.tex:960, 1154` state the true $g_{2,1} = (7, 26, 15)/48$). -/
theorem erratum_exA21_line824_probs_ne :
    symSignalWeight 2 1 (7 / 12) (9 / 12) 0 0 ≠ 21 / 48 ∧
    poissonBinomProb 2 1 (7 / 12) (9 / 12) 1 ≠ 20 / 48 := by
  have h := example_A21_rational
  rw [h.1, h.2.2.2.2.2.1]
  norm_num

/-- **Erratum witness (`main.tex:708`)**: in `(\ref{ttx})`, writing $p(\sigma \mid s, \pi_*)$
inside the definition of $m(x)$ gives $\sum_\sigma \theta(\sigma \mid s, \pi_*) = 1$ (and
$\sum_{(\sigma, s): N(s)=x} \theta(\sigma \mid s, \pi_*) = \binom{n}{x}$), neither of which equals
$m(x) = \sum_\sigma p(s \mid \sigma) = 13/24$ in $A(2, 1)$ at $a = 7/12, b = 9/12, x = 1$. -/
theorem erratum_lem1c_mVal_posterior_sum_ne :
    let s : Signal 2 := ![false, true]
    (∑ σ : LockConfig 2 1,
        posteriorLock (uniformPrior (by omega : 1 ≤ 2))
          (fun _ ↦ (7 / 12 : ℝ)) (fun _ ↦ (9 / 12 : ℝ)) σ s) ≠
      symMVal 2 1 (7 / 12) (9 / 12) (minusCount s) ∧
    (∑ s' : Signal 2 with minusCount s' = 1, ∑ σ : LockConfig 2 1,
        posteriorLock (uniformPrior (by omega : 1 ≤ 2))
          (fun _ ↦ (7 / 12 : ℝ)) (fun _ ↦ (9 / 12 : ℝ)) σ s') ≠
      symMVal 2 1 (7 / 12) (9 / 12) 1 := by
  let s : Signal 2 := ![false, true]
  have ha : (7 / 12 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hb : (9 / 12 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hmc : minusCount s = 1 := by rw [minusCount_def]; decide
  have hm1 : symMVal 2 1 (7 / 12) (9 / 12) 1 = 13 / 24 := by
    rw [(example_A21_symbolic (7 / 12) (9 / 12)).2.2.2.2.2.2.1]
    norm_num
  have hsum1 : ∀ s' : Signal 2,
      ∑ σ : LockConfig 2 1,
        posteriorLock (uniformPrior (by omega : 1 ≤ 2))
          (fun _ ↦ (7 / 12 : ℝ)) (fun _ ↦ (9 / 12 : ℝ)) σ s' = 1 := fun s' ↦
    prop1_sum_posteriorLock _ _ _ _
      (priorSignalProb_uniform_pos (by omega : 1 ≤ 2) ha hb s').ne'
  have hcard1 : (Finset.univ.filter fun s' : Signal 2 ↦ minusCount s' = 1).card = 2 := by
    simp_rw [minusCount_def]
    decide
  refine ⟨?_, ?_⟩
  · rw [hsum1 s, hmc, hm1]
    norm_num
  · simp_rw [hsum1, Finset.sum_const, hcard1, hm1]
    norm_num

/-- **Section 4.1 & Table 3 (`main.tex:1148-1176`)**: exact rational values of $d(1)$, $v(0, m)$,
$v(1, m)$, $v(2, m)$, and $v(m)$ for $A(2, 1)$ with $a = 7/12, b = 9/12, p = 3/5$, and
$m = 1 \dots 5$. -/
theorem example_A21_table3_values :
    advLevel 2 1 (7 / 12) (9 / 12) (3 / 5) 1 = 2 ∧
    symCondValue 2 1 (7 / 12) (9 / 12) (3 / 5) 0 1 = 3 / 10 ∧
    symCondValue 2 1 (7 / 12) (9 / 12) (3 / 5) 0 2 = 3 / 5 ∧
    symCondValue 2 1 (7 / 12) (9 / 12) (3 / 5) 0 3 = 18 / 25 ∧
    symCondValue 2 1 (7 / 12) (9 / 12) (3 / 5) 0 4 = 21 / 25 ∧
    symCondValue 2 1 (7 / 12) (9 / 12) (3 / 5) 0 5 = 111 / 125 ∧
    symCondValue 2 1 (7 / 12) (9 / 12) (3 / 5) 1 1 = 63 / 130 ∧
    symCondValue 2 1 (7 / 12) (9 / 12) (3 / 5) 1 2 = 441 / 650 ∧
    symCondValue 2 1 (7 / 12) (9 / 12) (3 / 5) 1 3 = 258 / 325 ∧
    symCondValue 2 1 (7 / 12) (9 / 12) (3 / 5) 1 4 = 1416 / 1625 ∧
    symCondValue 2 1 (7 / 12) (9 / 12) (3 / 5) 1 5 = 1491 / 1625 ∧
    symValue 2 1 (7 / 12) (9 / 12) (3 / 5) 1 = 2 / 5 ∧
    symValue 2 1 (7 / 12) (9 / 12) (3 / 5) 2 = 257 / 400 ∧
    symValue 2 1 (7 / 12) (9 / 12) (3 / 5) 3 = 19 / 25 ∧
    symValue 2 1 (7 / 12) (9 / 12) (3 / 5) 4 = 857 / 1000 ∧
    symValue 2 1 (7 / 12) (9 / 12) (3 / 5) 5 = 113 / 125 := by
  have hr := example_A21_rational
  have hd : advLevel 2 1 (7 / 12) (9 / 12) (3 / 5) 1 = 2 := by
    refine advLevel_eq_of (by norm_num) (by norm_num) (by omega) ?_ ?_ <;>
      rw [hr.2.2.2.2.2.2.2.2] <;> norm_num
  have hpm : pMinus 2 1 (7 / 12) (9 / 12) 1 = 21 / 26 := by
    rw [pMinus_def, hr.2.2.2.2.2.1]
    simp [poissonBinomProb_def, jointN1NProb_def, binomProb_def]
    norm_num
  have hpp : pPlus 2 1 (7 / 12) (9 / 12) 1 = 5 / 26 := by
    rw [pPlus_def, hr.2.2.2.2.2.1]
    simp [poissonBinomProb_def, Finset.sum_range_succ, jointN1NProb_def, binomProb_def]
    norm_num
  have hv0_eq : ∀ m : ℕ,
      symCondValue 2 1 (7 / 12) (9 / 12) (3 / 5) 2 m =
        symCondValue 2 1 (7 / 12) (9 / 12) (3 / 5) 0 m := by
    intro m
    rw [symCondValue_def, symCondValue_def]
    simp
  have hv0_1 : symCondValue 2 1 (7 / 12) (9 / 12) (3 / 5) 0 1 = 3 / 10 := by
    simp [symCondValue_def, explosionProb_def]; norm_num
  have hv0_2 : symCondValue 2 1 (7 / 12) (9 / 12) (3 / 5) 0 2 = 3 / 5 := by
    simp [symCondValue_def, explosionProb_def]
  have hv0_3 : symCondValue 2 1 (7 / 12) (9 / 12) (3 / 5) 0 3 = 18 / 25 := by
    simp [symCondValue_def, explosionProb_def]; norm_num
  have hv0_4 : symCondValue 2 1 (7 / 12) (9 / 12) (3 / 5) 0 4 = 21 / 25 := by
    simp [symCondValue_def, explosionProb_def]; norm_num
  have hv0_5 : symCondValue 2 1 (7 / 12) (9 / 12) (3 / 5) 0 5 = 111 / 125 := by
    simp [symCondValue_def, explosionProb_def]; norm_num
  have hv1_1 : symCondValue 2 1 (7 / 12) (9 / 12) (3 / 5) 1 1 = 63 / 130 := by
    simp [symCondValue_def, hd, uapTuple_def, hpm, hpp, explosionProb_def]; norm_num
  have hv1_2 : symCondValue 2 1 (7 / 12) (9 / 12) (3 / 5) 1 2 = 441 / 650 := by
    simp [symCondValue_def, hd, uapTuple_def, hpm, hpp, explosionProb_def]; norm_num
  have hv1_3 : symCondValue 2 1 (7 / 12) (9 / 12) (3 / 5) 1 3 = 258 / 325 := by
    simp [symCondValue_def, hd, uapTuple_def, hpm, hpp, explosionProb_def]; norm_num
  have hv1_4 : symCondValue 2 1 (7 / 12) (9 / 12) (3 / 5) 1 4 = 1416 / 1625 := by
    simp [symCondValue_def, hd, uapTuple_def, hpm, hpp, explosionProb_def]; norm_num
  have hv1_5 : symCondValue 2 1 (7 / 12) (9 / 12) (3 / 5) 1 5 = 1491 / 1625 := by
    simp [symCondValue_def, hd, uapTuple_def, hpm, hpp, explosionProb_def]; norm_num
  refine ⟨hd, hv0_1, hv0_2, hv0_3, hv0_4, hv0_5, hv1_1, hv1_2, hv1_3, hv1_4, hv1_5,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [symValue_def]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1, hv0_eq, hv0_1, hv1_1]
    norm_num
  · rw [symValue_def]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1, hv0_eq, hv0_2, hv1_2]
    norm_num
  · rw [symValue_def]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1, hv0_eq, hv0_3, hv1_3]
    norm_num
  · rw [symValue_def]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1, hv0_eq, hv0_4, hv1_4]
    norm_num
  · rw [symValue_def]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1, hv0_eq, hv0_5, hv1_5]
    norm_num

/-- **Erratum witness (Table 3, `main.tex:1169-1171`)**: in Table 3 for $A(2, 1)$, the printed
entries $v(1, 2) = 0.6$ and $v(1, 4) = 0.84$ equal the suboptimal $0$-UAP values rather than the
optimal $2$-UAP values $441/650 \approx 0.6785$ and $1416/1625 \approx 0.8714$ corresponding to
the pairs $(2, 0)$ and $(3, 1)$ stated at `main.tex:1153`. -/
theorem erratum_table3_m2_m4_ne :
    3 / 5 < symCondValue 2 1 (7 / 12) (9 / 12) (3 / 5) 1 2 ∧
    21 / 25 < symCondValue 2 1 (7 / 12) (9 / 12) (3 / 5) 1 4 := by
  have ht := example_A21_table3_values
  rw [ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2.1]
  norm_num

end IntroductoryAndA21Examples

section ExamplesA32AndA31

/-- **Example $A(3, 2)$** (`main.tex:910-912`): for $a = 7/12, b = 9/12$,
$r_{3,2}(1) = r_{3,2}(2) = c = 21/5$. -/
theorem example_A32_ratios :
    keyRatio 3 2 (7 / 12) (9 / 12) 1 = 21 / 5 ∧
    keyRatio 3 2 (7 / 12) (9 / 12) 2 = 21 / 5 := by
  have ha : (7 / 12 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hb : (9 / 12 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have h1 := lem2_keyRatio_eq_testQuality (n := 3) (x := 1) (by omega) zero_lt_one (by omega) ha hb
  have h2 := lem2_keyRatio_eq_testQuality (n := 3) (x := 2) (by omega) (by omega) (by omega) ha hb
  rw [show (3 - 1 : ℕ) = 2 from rfl] at h1 h2
  rw [h1, h2, testQuality_def]
  norm_num

/-- **Example $A(3, 1)$, symbolic cell sizes and weights** (`\label{A31}`, Tables 4–5,
`main.tex:1215-1273`): cell sizes $(3, 6, 3, 3, 6, 3)$ and row-sum normalization
$e_1 + 2 e_2 + e_3 + e_4 + 2 e_5 + e_6 = 1$. -/
theorem example_A31_cells_and_weights (a b : ℝ) :
    (Finset.univ.filter fun ω : LockConfig 3 1 × Signal 3 ↦
      falseMinuses ω.1 ω.2 = 0 ∧ minusCount ω.2 = 0).card = 3 ∧
    (Finset.univ.filter fun ω : LockConfig 3 1 × Signal 3 ↦
      falseMinuses ω.1 ω.2 = 0 ∧ minusCount ω.2 = 1).card = 6 ∧
    (Finset.univ.filter fun ω : LockConfig 3 1 × Signal 3 ↦
      falseMinuses ω.1 ω.2 = 1 ∧ minusCount ω.2 = 1).card = 3 ∧
    (Finset.univ.filter fun ω : LockConfig 3 1 × Signal 3 ↦
      falseMinuses ω.1 ω.2 = 0 ∧ minusCount ω.2 = 2).card = 3 ∧
    (Finset.univ.filter fun ω : LockConfig 3 1 × Signal 3 ↦
      falseMinuses ω.1 ω.2 = 1 ∧ minusCount ω.2 = 2).card = 6 ∧
    (Finset.univ.filter fun ω : LockConfig 3 1 × Signal 3 ↦
      falseMinuses ω.1 ω.2 = 1 ∧ minusCount ω.2 = 3).card = 3 ∧
    symSignalWeight 3 1 a b 0 0 + 2 * symSignalWeight 3 1 a b 0 1 +
      symSignalWeight 3 1 a b 1 1 + symSignalWeight 3 1 a b 0 2 +
      2 * symSignalWeight 3 1 a b 1 2 + symSignalWeight 3 1 a b 1 3 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lem1_card_cellG le_rfl]; norm_num
  · rw [lem1_card_cellG (by omega)]; norm_num
  · rw [lem1_card_cellG le_rfl]; norm_num
  · rw [lem1_card_cellG (by omega)]; norm_num
  · rw [lem1_card_cellG (by omega)]; norm_num
  · rw [lem1_card_cellG (by omega)]; norm_num
  · simp only [symSignalWeight_def]
    ring

/-- **Example $A(3, 1)$, exact rational values at $a = 7/12, b = 9/12$**
(`main.tex:958-969, 1275-1277`):
$(e_1, \dots, e_6) = (7, 21, 5, 63, 15, 45)/192$, $g_{3,1} = (7, 47, 93, 45)/192$,
$E(N_1 \mid x = 1) = 5/47$, $E(N_1 \mid x = 2) = 10/31$, $p^-(1) = 42/47$, $p^+(1) = 26/47$,
$p^-(2) = 26/31$, $p^+(2) = 10/31$, $r_{3,1}(1) = 21/13$, and $r_{3,1}(2) = 13/5$. -/
theorem example_A31_rational :
    symSignalWeight 3 1 (7 / 12) (9 / 12) 0 0 = 7 / 192 ∧
    symSignalWeight 3 1 (7 / 12) (9 / 12) 0 1 = 21 / 192 ∧
    symSignalWeight 3 1 (7 / 12) (9 / 12) 1 1 = 5 / 192 ∧
    symSignalWeight 3 1 (7 / 12) (9 / 12) 0 2 = 63 / 192 ∧
    symSignalWeight 3 1 (7 / 12) (9 / 12) 1 2 = 15 / 192 ∧
    symSignalWeight 3 1 (7 / 12) (9 / 12) 1 3 = 45 / 192 ∧
    poissonBinomProb 3 1 (7 / 12) (9 / 12) 0 = 7 / 192 ∧
    poissonBinomProb 3 1 (7 / 12) (9 / 12) 1 = 47 / 192 ∧
    poissonBinomProb 3 1 (7 / 12) (9 / 12) 2 = 93 / 192 ∧
    poissonBinomProb 3 1 (7 / 12) (9 / 12) 3 = 45 / 192 ∧
    condFalseMinusesExp 3 1 (7 / 12) (9 / 12) 1 = 5 / 47 ∧
    condFalseMinusesExp 3 1 (7 / 12) (9 / 12) 2 = 10 / 31 ∧
    pMinus 3 1 (7 / 12) (9 / 12) 1 = 42 / 47 ∧
    pPlus 3 1 (7 / 12) (9 / 12) 1 = 26 / 47 ∧
    pMinus 3 1 (7 / 12) (9 / 12) 2 = 26 / 31 ∧
    pPlus 3 1 (7 / 12) (9 / 12) 2 = 10 / 31 ∧
    keyRatio 3 1 (7 / 12) (9 / 12) 1 = 21 / 13 ∧
    keyRatio 3 1 (7 / 12) (9 / 12) 2 = 13 / 5 := by
  have ha : (7 / 12 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hb : (9 / 12 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hg0 : poissonBinomProb 3 1 (7 / 12) (9 / 12) 0 = 7 / 192 := by
    simp [poissonBinomProb_def, jointN1NProb_def, binomProb_def]; norm_num
  have hg1 : poissonBinomProb 3 1 (7 / 12) (9 / 12) 1 = 47 / 192 := by
    simp [poissonBinomProb_def, Finset.sum_range_succ, jointN1NProb_def, binomProb_def]; norm_num
  have hg2 : poissonBinomProb 3 1 (7 / 12) (9 / 12) 2 = 93 / 192 := by
    simp [poissonBinomProb_def, Finset.sum_range_succ, jointN1NProb_def, binomProb_def]; norm_num
  have hg3 : poissonBinomProb 3 1 (7 / 12) (9 / 12) 3 = 45 / 192 := by
    simp [poissonBinomProb_def, Finset.sum_range_succ, jointN1NProb_def, binomProb_def,
      Nat.choose]
    norm_num
  have he1 : condFalseMinusesExp 3 1 (7 / 12) (9 / 12) 1 = 5 / 47 := by
    simp [condFalseMinusesExp_def, condFalseMinusesProb_def, hg1, Finset.sum_range_succ,
      jointN1NProb_def, binomProb_def]
    norm_num
  have he2 : condFalseMinusesExp 3 1 (7 / 12) (9 / 12) 2 = 10 / 31 := by
    simp [condFalseMinusesExp_def, condFalseMinusesProb_def, hg2, Finset.sum_range_succ,
      jointN1NProb_def, binomProb_def]
    norm_num
  have hpm1 : pMinus 3 1 (7 / 12) (9 / 12) 1 = 42 / 47 := by
    rw [(lem3_pMinus_eq (by omega) zero_lt_one (by omega) _ _ (by rw [hg1]; norm_num)).2, he1]
    norm_num
  have hpp1 : pPlus 3 1 (7 / 12) (9 / 12) 1 = 26 / 47 := by
    rw [(lem3_pPlus_eq (by omega) (by omega) _ _ (by rw [hg1]; norm_num)).2, he1]
    norm_num
  have hpm2 : pMinus 3 1 (7 / 12) (9 / 12) 2 = 26 / 31 := by
    rw [(lem3_pMinus_eq (by omega) (by omega) (by omega) _ _ (by rw [hg2]; norm_num)).2, he2]
    norm_num
  have hpp2 : pPlus 3 1 (7 / 12) (9 / 12) 2 = 10 / 31 := by
    rw [(lem3_pPlus_eq (by omega) (by omega) _ _ (by rw [hg2]; norm_num)).2, he2]
    norm_num
  have hr1 : keyRatio 3 1 (7 / 12) (9 / 12) 1 = 21 / 13 := by
    rw [← lem2_keyRatio_eq_div (by omega) zero_lt_one (by omega) ha hb, hpm1, hpp1]
    norm_num
  have hr2 : keyRatio 3 1 (7 / 12) (9 / 12) 2 = 13 / 5 := by
    rw [← lem2_keyRatio_eq_div (by omega) (by omega) (by omega) ha hb, hpm2, hpp2]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hg0, hg1, hg2, hg3, he1, he2, hpm1, hpp1, hpm2, hpp2, hr1, hr2⟩
  all_goals
    simp [symSignalWeight_def]
    norm_num

end ExamplesA32AndA31

section ExampleA73AndJointNonVacuity

private lemma keyPoly_3_3_coeffs :
    (keyPoly 3 3 (5 / 21 : ℝ)).coeff 0 = 1 ∧
    (keyPoly 3 3 (5 / 21 : ℝ)).coeff 1 = 26 / 7 ∧
    (keyPoly 3 3 (5 / 21 : ℝ)).coeff 2 = 781 / 147 ∧
    (keyPoly 3 3 (5 / 21 : ℝ)).coeff 3 = 33956 / 9261 ∧
    (keyPoly 3 3 (5 / 21 : ℝ)).coeff 4 = 3905 / 3087 ∧
    (keyPoly 3 3 (5 / 21 : ℝ)).coeff 5 = 650 / 3087 ∧
    (keyPoly 3 3 (5 / 21 : ℝ)).coeff 6 = 125 / 9261 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [keyPoly_coeff_eq_sum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]
    norm_num

/-- **Example $A(7, 3)$, exact ratios and advantage levels** (`main.tex:1183-1186`):
at $a = 7/12, b = 9/12, p = 3/5$,
$r_{7,3}(1 \dots 6) = (21/13, 1365/781, 16401/8489, 8489/3905, 781/325, 13/5)$
($\approx 1.615, 1.748, 1.932, 2.174, 2.403, 2.6$) and
$d_{7,3}(1) = \dots = d_{7,3}(5) = 1$, $d_{7,3}(6) = 2$. -/
theorem example_A73_ratios_and_advLevels :
    keyRatio 7 3 (7 / 12) (9 / 12) 1 = 21 / 13 ∧
    keyRatio 7 3 (7 / 12) (9 / 12) 2 = 1365 / 781 ∧
    keyRatio 7 3 (7 / 12) (9 / 12) 3 = 16401 / 8489 ∧
    keyRatio 7 3 (7 / 12) (9 / 12) 4 = 8489 / 3905 ∧
    keyRatio 7 3 (7 / 12) (9 / 12) 5 = 781 / 325 ∧
    keyRatio 7 3 (7 / 12) (9 / 12) 6 = 13 / 5 ∧
    advLevel 7 3 (7 / 12) (9 / 12) (3 / 5) 1 = 1 ∧
    advLevel 7 3 (7 / 12) (9 / 12) (3 / 5) 2 = 1 ∧
    advLevel 7 3 (7 / 12) (9 / 12) (3 / 5) 3 = 1 ∧
    advLevel 7 3 (7 / 12) (9 / 12) (3 / 5) 4 = 1 ∧
    advLevel 7 3 (7 / 12) (9 / 12) (3 / 5) 5 = 1 ∧
    advLevel 7 3 (7 / 12) (9 / 12) (3 / 5) 6 = 2 := by
  have ha : (7 / 12 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hb : (9 / 12 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hinv : (testQuality (7 / 12 : ℝ) (9 / 12))⁻¹ = 5 / 21 := by
    rw [testQuality_def]; norm_num
  have hc := keyPoly_3_3_coeffs
  have hr1 : keyRatio 7 3 (7 / 12) (9 / 12) 1 = 21 / 13 := by
    rw [lem2_keyRatio_eq_keyPoly_div (by omega) (by omega) (by omega) ha hb, hinv,
      show (7 - 1 - 3 : ℕ) = 3 from rfl, show (1 - 1 : ℕ) = 0 from rfl, hc.1, hc.2.1]
    norm_num
  have hr2 : keyRatio 7 3 (7 / 12) (9 / 12) 2 = 1365 / 781 := by
    rw [lem2_keyRatio_eq_keyPoly_div (by omega) (by omega) (by omega) ha hb, hinv,
      show (7 - 1 - 3 : ℕ) = 3 from rfl, show (2 - 1 : ℕ) = 1 from rfl, hc.2.1, hc.2.2.1]
    norm_num
  have hr3 : keyRatio 7 3 (7 / 12) (9 / 12) 3 = 16401 / 8489 := by
    rw [lem2_keyRatio_eq_keyPoly_div (by omega) (by omega) (by omega) ha hb, hinv,
      show (7 - 1 - 3 : ℕ) = 3 from rfl, show (3 - 1 : ℕ) = 2 from rfl, hc.2.2.1, hc.2.2.2.1]
    norm_num
  have hr4 : keyRatio 7 3 (7 / 12) (9 / 12) 4 = 8489 / 3905 := by
    rw [lem2_keyRatio_eq_keyPoly_div (by omega) (by omega) (by omega) ha hb, hinv,
      hc.2.2.2.1, hc.2.2.2.2.1]
    norm_num
  have hr5 : keyRatio 7 3 (7 / 12) (9 / 12) 5 = 781 / 325 := by
    rw [lem2_keyRatio_eq_keyPoly_div (by omega) (by omega) (by omega) ha hb, hinv,
      show (7 - 1 - 3 : ℕ) = 3 from rfl, show (5 - 1 : ℕ) = 4 from rfl,
      hc.2.2.2.2.1, hc.2.2.2.2.2.1]
    norm_num
  have hr6 : keyRatio 7 3 (7 / 12) (9 / 12) 6 = 13 / 5 := by
    rw [lem2_keyRatio_eq_keyPoly_div (by omega) (by omega) (by omega) ha hb, hinv,
      show (7 - 1 - 3 : ℕ) = 3 from rfl, show (6 - 1 : ℕ) = 5 from rfl,
      hc.2.2.2.2.2.1, hc.2.2.2.2.2.2]
    norm_num
  refine ⟨hr1, hr2, hr3, hr4, hr5, hr6, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine advLevel_eq_of (by norm_num) (by norm_num) le_rfl ?_ ?_ <;> rw [hr1] <;> norm_num
  · refine advLevel_eq_of (by norm_num) (by norm_num) le_rfl ?_ ?_ <;> rw [hr2] <;> norm_num
  · refine advLevel_eq_of (by norm_num) (by norm_num) le_rfl ?_ ?_ <;> rw [hr3] <;> norm_num
  · refine advLevel_eq_of (by norm_num) (by norm_num) le_rfl ?_ ?_ <;> rw [hr4] <;> norm_num
  · refine advLevel_eq_of (by norm_num) (by norm_num) le_rfl ?_ ?_ <;> rw [hr5] <;> norm_num
  · refine advLevel_eq_of (by norm_num) (by norm_num) (by omega) ?_ ?_ <;> rw [hr6] <;> norm_num

/-- **Example $A(7, 3)$, conditional value formulas and $m = 15$ tuples** (`main.tex:1186-1193`):
verifies $v(0, m) = v(7, m) = \frac{12}{35} m$ ($1 \le m \le 7$), $v(1, 1) = 28/55 \approx 0.509$,
$v(1, m) = p [p^-(1) + p^+(1)(m - 1)]$ ($2 \le m \le 7$), the repaired $x = 2$ formula
$v(2, m) = p [2 p^-(2) + (m - 2) p^+(2)]$ ($3 \le m \le 7$), and the $m = 15$ tuples
$T(2, 15) = (2, 1, 2, 0)$ and $T(6, 15) = (2, 2, 1, 0)$. -/
theorem example_A73_tuples_and_values :
    (∀ m : ℕ, 1 ≤ m → m ≤ 7 →
      symCondValue 7 3 (7 / 12) (9 / 12) (3 / 5) 0 m = 12 / 35 * (m : ℝ) ∧
      symCondValue 7 3 (7 / 12) (9 / 12) (3 / 5) 7 m = 12 / 35 * (m : ℝ)) ∧
    symCondValue 7 3 (7 / 12) (9 / 12) (3 / 5) 1 1 = 28 / 55 ∧
    (∀ m : ℕ, 2 ≤ m → m ≤ 7 →
      symCondValue 7 3 (7 / 12) (9 / 12) (3 / 5) 1 m =
        (3 / 5 : ℝ) * (pMinus 7 3 (7 / 12) (9 / 12) 1 +
          pPlus 7 3 (7 / 12) (9 / 12) 1 * ((m - 1 : ℕ) : ℝ))) ∧
    (∀ m : ℕ, 3 ≤ m → m ≤ 7 →
      symCondValue 7 3 (7 / 12) (9 / 12) (3 / 5) 2 m =
        (3 / 5 : ℝ) * (2 * pMinus 7 3 (7 / 12) (9 / 12) 2 +
          ((m - 2 : ℕ) : ℝ) * pPlus 7 3 (7 / 12) (9 / 12) 2)) ∧
    uapTuple 7 2 (advLevel 7 3 (7 / 12) (9 / 12) (3 / 5) 2) 15 = ⟨2, 1, 2, 0⟩ ∧
    uapTuple 7 6 (advLevel 7 3 (7 / 12) (9 / 12) (3 / 5) 6) 15 = ⟨2, 2, 1, 0⟩ := by
  have hadv := example_A73_ratios_and_advLevels
  have hd1 := hadv.2.2.2.2.2.2.1
  have hd2 := hadv.2.2.2.2.2.2.2.1
  have hd6 := hadv.2.2.2.2.2.2.2.2.2.2.2
  have ha : (7 / 12 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hb : (9 / 12 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hinv : (testQuality (7 / 12 : ℝ) (9 / 12))⁻¹ = 5 / 21 := by
    rw [testQuality_def]; norm_num
  have hc := keyPoly_3_3_coeffs
  have hpm1 : pMinus 7 3 (7 / 12) (9 / 12) 1 = 28 / 33 := by
    rw [pMinus_eq_keyPoly_div (by omega) zero_lt_one (by omega) ha hb, hinv,
      show (7 - 1 - 3 : ℕ) = 3 from rfl, show (7 - 3 : ℕ) = 4 from rfl,
      show (1 - 1 : ℕ) = 0 from rfl, hc.1, keyPoly_coeff_eq_sum]
    norm_num [Finset.sum_range_succ]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm1 hm7
    interval_cases m <;>
    · simp [symCondValue_def, explosionProb_def]
      norm_num
  · simp [symCondValue_def, hd1, uapTuple_def, hpm1, explosionProb_def]
    norm_num
  · intro m hm2 hm7
    interval_cases m <;>
    · simp [symCondValue_def, hd1, uapTuple_def, explosionProb_def]
      ring
  · intro m hm3 hm7
    interval_cases m <;>
    · simp [symCondValue_def, hd2, uapTuple_def, explosionProb_def]
      ring
  · rw [hd2]; simp [uapTuple_def]
  · rw [hd6]; simp [uapTuple_def]

/-- **Erratum witness (`main.tex:1187`)**: in Example $A(7, 3)$ at $x = 2, m = 3$, the printed
expression $p [m p^-(2) + (m - 2) p^+(2)]$ writes $m p^-(2)$ in place of $2 p^-(2)$, strictly
exceeding the true optimal value $v(2, 3) = p [2 p^-(2) + p^+(2)]$. -/
theorem erratum_exA73_line1187_x2_ne :
    symCondValue 7 3 (7 / 12) (9 / 12) (3 / 5) 2 3 ≠
      (3 / 5 : ℝ) * (3 * pMinus 7 3 (7 / 12) (9 / 12) 2 +
        (3 - 2 : ℝ) * pPlus 7 3 (7 / 12) (9 / 12) 2) := by
  have ha : (7 / 12 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hb : (9 / 12 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hpm_pos : 0 < pMinus 7 3 (7 / 12) (9 / 12) 2 :=
    pMinus_pos (by omega) (by omega) (by omega) ha hb
  have hv2_3 := example_A73_tuples_and_values.2.2.2.1 3 le_rfl (by omega)
  rw [hv2_3]
  norm_num
  intro heq
  linarith

/-- **Joint Non-Vacuity Theorem on $A(7, 3, 15)$**: simultaneously witnesses all standing and
theorem-specific assumptions (including $1 \le k < n - 1$, $a + b > 1$, $0 < p < 1$, and the strict
non-tie condition $1 < r(x)(1 - p)^{d(x) - 1}$ for every $0 < x < 7$), non-triviality of state,
signal, and allocation carriers, strict $x$-monotonicity of $r_{7,3}$, Remark 3 strict decrease of
$p^-$ and $p^+$, and Stage 3 zero-sum Nash equilibrium. -/
theorem joint_nonvacuity_slbt_A73 :
    let n := 7
    let k := 3
    let m := 15
    let a : ℝ := 7 / 12
    let b : ℝ := 9 / 12
    let p : ℝ := 3 / 5
    ∃ (hk : k < n),
      1 ≤ k ∧ k + 1 < n ∧
      a ∈ Set.Ioo 0 1 ∧ b ∈ Set.Ioo 0 1 ∧ 1 < a + b ∧ 0 < p ∧ p < 1 ∧
      Nontrivial (LockConfig n k) ∧ Nontrivial (Signal n) ∧ Nontrivial (Alloc n m) ∧
      (∀ x : ℕ, 0 < x → x < n →
        1 < keyRatio n k a b x * (1 - p) ^ (advLevel n k a b p x - 1)) ∧
      (∀ x : ℕ, 0 < x → x + 1 < n →
        keyRatio n k a b x < keyRatio n k a b (x + 1) ∧
        pMinus n k a b (x + 1) < pMinus n k a b x ∧
        pPlus n k a b (x + 1) < pPlus n k a b x) ∧
      GameTheory.IsNashEquilibrium (GameTheory.zeroSumPayoff (symGameKernel hk a b p m))
        (GameTheory.twoPlayerProfile (uniformPrior hk.le)
          (symMixedUAPStrategy n k hk.pos a b p m)) := by
  dsimp only
  have hk : (3 : ℕ) < 7 := by omega
  have ha : (7 / 12 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hb : (9 / 12 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hab : (1 : ℝ) < 7 / 12 + 9 / 12 := by norm_num
  have hp0 : (0 : ℝ) < 3 / 5 := by norm_num
  have hp1 : (3 / 5 : ℝ) < 1 := by norm_num
  have hnt_lock : Nontrivial (LockConfig 7 3) := by
    refine (Fintype.one_lt_card_iff_nontrivial).mp ?_
    rw [card_lockConfig]
    decide
  have hnt_sig : Nontrivial (Signal 7) := by
    refine (Fintype.one_lt_card_iff_nontrivial).mp ?_
    rw [card_signal]
    norm_num
  have hnt_alloc : Nontrivial (Alloc 7 15) := by
    let u₁ : Alloc 7 15 := ⟨![⟨15, by omega⟩, 0, 0, 0, 0, 0, 0], by decide⟩
    let u₂ : Alloc 7 15 := ⟨![0, ⟨15, by omega⟩, 0, 0, 0, 0, 0], by decide⟩
    refine ⟨⟨u₁, u₂, fun h ↦ ?_⟩⟩
    have h0 := congrArg (fun w : Alloc 7 15 ↦ (w.1 0 : ℕ)) h
    simp [u₁, u₂] at h0
  have hadv := example_A73_ratios_and_advLevels
  refine ⟨hk, by omega, by omega, ha, hb, hab, hp0, hp1, hnt_lock, hnt_sig, hnt_alloc,
    ?_, ?_, symGame_isNashEquilibrium hk ha hb hab hp0 hp1.le⟩
  · intro x hx0 hxn
    interval_cases x
    · rw [hadv.1, hadv.2.2.2.2.2.2.1]; norm_num
    · rw [hadv.2.1, hadv.2.2.2.2.2.2.2.1]; norm_num
    · rw [hadv.2.2.1, hadv.2.2.2.2.2.2.2.2.1]; norm_num
    · rw [hadv.2.2.2.1, hadv.2.2.2.2.2.2.2.2.2.1]; norm_num
    · rw [hadv.2.2.2.2.1, hadv.2.2.2.2.2.2.2.2.2.2.1]; norm_num
    · rw [hadv.2.2.2.2.2.1, hadv.2.2.2.2.2.2.2.2.2.2.2]; norm_num
  · intro x hx0 hx1
    exact ⟨lem2_e_strictMono_in_x (by omega) (by omega) hx0 hx1 ha hb (by norm_num),
      rem3_pMinus_strictAnti_in_x (by omega) hk hx0 (by omega) ha hb hab,
      rem3_pPlus_strictAnti_in_x (by omega) hk hx0 hx1 ha hb hab⟩

end ExampleA73AndJointNonVacuity

end Papers.arxiv_2307_01810
