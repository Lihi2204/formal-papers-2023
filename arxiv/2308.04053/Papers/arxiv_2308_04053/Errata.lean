module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joan del Castillo, "Enhancing Markov and
   Chebyshev's inequalities", arXiv:2308.04053 (v1), https://arxiv.org/abs/2308.04053. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04053.EnhancedMarkov

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Counterexamples for Equation `(2.2)` and Corollary 2 Boundary Conditions

This module provides concrete counterexamples on canonical probability measures demonstrating the
three boundary conditions required for equation `(2.2)` and Corollary 2 in
`MarkovCastillo.tex` (`arXiv:2308.04053v1`, lines 103–112 and 194–200):

1. `counterexample_non_strict_monotone`: a constant function $\varphi(x) = 1$ is nondecreasing
   (`Monotone φ`) and positive everywhere, yet
   $\Pr\{X > 1\} = 1 \ne 0 = \Pr\{\varphi(X) > \varphi(1)\}$ and
   $E_{\varphi(1)}(\varphi(X))/\varphi(1) = 0 < 1 = \Pr\{X > 1\}$ for $X \equiv 2$ under
   `Measure.dirac ()`.
2. `counterexample_wrong_threshold_subscript`: for strictly increasing positive
   $\varphi(x) = e^{x/10}$, $\nu = 2$, and $X \equiv 3$ under `Measure.dirac ()`, we have
   $\varphi(3) = e^{3/10} < 2 = \nu$, so evaluating the restricted expectation at literal threshold
   $\nu$ yields $E_\nu(\varphi(X))/\varphi(\nu) = 0 < 1 = \Pr\{X > \nu\}$, whereas evaluating at
   $\varphi(\nu)$ yields $E_{\varphi(\nu)}(\varphi(X))/\varphi(\nu) = e^{1/10} > 1$.
3. `counterexample_zero_denominator`: $\varphi(x) = \max(0, x - 1)$ is continuous, nondecreasing,
   and nonnegative everywhere, yet $\varphi(1) = 0$, causing division by $\varphi(\nu)$ in
   Corollary 2 to vanish in Lean's totalized real division while $\Pr\{X > 1\} = 1$.

## Main declarations

- `Papers.arxiv_2308_04053.counterexample_non_strict_monotone`
- `Papers.arxiv_2308_04053.counterexample_wrong_threshold_subscript`
- `Papers.arxiv_2308_04053.counterexample_zero_denominator`

## Source correspondence

- `MarkovCastillo.tex`, equation `(2.2)` (line 111) and Corollary 2 (lines 194–200).
-/

public section

open MeasureTheory Set

namespace Papers.arxiv_2308_04053

/-- Counterexample showing that mere monotonicity (`Monotone φ`, without `StrictMono φ`) does not
suffice for equation `(2.2)` ($\Pr\{X > \nu\} = \Pr\{\varphi(X) > \varphi(\nu)\}$) or
Corollary 2: for $X \equiv 2$ under `Measure.dirac ()`, $\nu = 1$, and constant
$\varphi(x) = 1$, $\Pr\{X > 1\} = 1$ while $\Pr\{\varphi(X) > \varphi(1)\} = 0$ and
$E_{\varphi(1)}(\varphi(X)) / \varphi(1) = 0$. -/
theorem counterexample_non_strict_monotone :
    let P : Measure Unit := Measure.dirac ()
    let X : Unit → ℝ := fun _ ↦ 2
    let φ : ℝ → ℝ := fun _ ↦ 1
    let ν : ℝ := 1
    Monotone φ ∧ (∀ x, 0 ≤ φ x) ∧ 0 < φ ν ∧
      P.real {ω | ν < X ω} = 1 ∧
      P.real {ω | φ ν < φ (X ω)} = 0 ∧
      restrictedExpectation (φ ∘ X) (φ ν) P / φ ν = 0 := by
  intro P X φ ν
  refine ⟨monotone_const, fun _ ↦ zero_le_one, zero_lt_one, ?_, ?_, ?_⟩
  · have hset : {ω : Unit | ν < X ω} = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun _ ↦ show (1 : ℝ) < 2 by norm_num
    simp [P, hset]
  · have hset : {ω : Unit | φ ν < φ (X ω)} = ∅ := by
      ext ω
      simp [φ]
    simp [P, hset]
  · have hset : {ω : Unit | φ ν < (φ ∘ X) ω} = ∅ := by
      ext ω
      simp [φ]
    rw [restrictedExpectation_def, hset]
    simp

/-- Counterexample showing that the restricted expectation of $\varphi(X)$ in
Corollary 2 must be taken at threshold $\varphi(\nu)$ rather than literal threshold
$\nu$: for $\varphi(x) = \exp(x / 10)$ (strictly increasing and positive), $\nu = 2$, and
$X \equiv 3$ under `Measure.dirac ()`, we have $\varphi(3) = \exp(3/10) < 2 = \nu$, so
$E_\nu(\varphi(X)) / \varphi(\nu) = 0 < 1 = \Pr\{X > \nu\}$. -/
theorem counterexample_wrong_threshold_subscript :
    let P : Measure Unit := Measure.dirac ()
    let X : Unit → ℝ := fun _ ↦ 3
    let φ : ℝ → ℝ := fun x ↦ Real.exp (x / 10)
    let ν : ℝ := 2
    StrictMono φ ∧ (∀ x, 0 ≤ φ x) ∧ 0 < φ ν ∧
      P.real {ω | ν < X ω} = 1 ∧
      restrictedExpectation (φ ∘ X) ν P / φ ν = 0 ∧
      1 ≤ restrictedExpectation (φ ∘ X) (φ ν) P / φ ν := by
  intro P X φ ν
  have hφ_mono : StrictMono φ := fun x y hxy ↦
    Real.exp_lt_exp.mpr (div_lt_div_of_pos_right hxy (by norm_num))
  refine ⟨hφ_mono, fun x ↦ Real.exp_nonneg _, Real.exp_pos _, ?_, ?_, ?_⟩
  · have hset : {ω : Unit | ν < X ω} = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun _ ↦ show (2 : ℝ) < 3 by norm_num
    simp [P, hset]
  · have h_lt : Real.exp ((3 : ℝ) / 10) < 2 := by
      have h1 : Real.exp ((3 : ℝ) / 10) ≤ Real.exp ((1 : ℝ) / 2) :=
        Real.exp_le_exp.mpr (by norm_num)
      have hsq : Real.exp ((1 : ℝ) / 2) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]
        norm_num
      nlinarith [Real.exp_pos ((1 : ℝ) / 2), Real.exp_one_lt_d9]
    have hset : {ω : Unit | ν < (φ ∘ X) ω} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ↦ not_lt.mpr (le_of_lt h_lt)
    rw [restrictedExpectation_def, hset]
    simp
  · have hset : {ω : Unit | φ ν < (φ ∘ X) ω} = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun _ ↦ hφ_mono (by norm_num : (2 : ℝ) < 3)
    have h_re : restrictedExpectation (φ ∘ X) (φ ν) P = φ 3 := by
      rw [restrictedExpectation_def, hset]
      simp [P, X]
    rw [h_re, one_le_div (Real.exp_pos _)]
    exact le_of_lt (hφ_mono (by norm_num : (2 : ℝ) < 3))

/-- Counterexample showing that nonnegativity $\varphi \ge 0$ alone (without $\varphi(\nu) > 0$)
does not prevent division by zero in Corollary 2: for $\varphi(x) = \max(0, x - 1)$,
$\nu = 1$, and $X \equiv 2$ under `Measure.dirac ()`, $\varphi(\nu) = 0$ so the formal quotient
$E_{\varphi(\nu)}(\varphi(X)) / \varphi(\nu)$ evaluates to $0 < 1 = \Pr\{X > \nu\}$. -/
theorem counterexample_zero_denominator :
    let P : Measure Unit := Measure.dirac ()
    let X : Unit → ℝ := fun _ ↦ 2
    let φ : ℝ → ℝ := fun x ↦ max 0 (x - 1)
    let ν : ℝ := 1
    Monotone φ ∧ (∀ x, 0 ≤ φ x) ∧ φ ν = 0 ∧
      P.real {ω | ν < X ω} = 1 ∧
      restrictedExpectation (φ ∘ X) (φ ν) P / φ ν = 0 := by
  intro P X φ ν
  have hφ_mono : Monotone φ := fun x y hxy ↦ max_le_max_left 0 (sub_le_sub_right hxy 1)
  refine ⟨hφ_mono, fun x ↦ le_max_left 0 (x - 1), by simp [φ, ν], ?_, ?_⟩
  · have hset : {ω : Unit | ν < X ω} = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun _ ↦ show (1 : ℝ) < 2 by norm_num
    simp [P, hset]
  · simp [φ, ν]

end Papers.arxiv_2308_04053

end
