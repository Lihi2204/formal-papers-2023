module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Batic, Marek Nowakowski, "The
   mathematical foundations of the asymptotic iteration method", arXiv:2303.03262 (v1),
   https://arxiv.org/abs/2303.03262, DOI: https://doi.org/10.1002/mma.9154. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Riccati
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Analytic.OfScalars

/-!
# The Asymptotic Iteration Method: Recurrence, Riccati Equivalence, and Matrix Formulation

Formalization of Sections 1 and 2 of Davide Batic and Marek Nowakowski, *The mathematical
foundations of the asymptotic iteration method* (`arXiv:2303.03262`), establishing the coupled
AIM recurrence, higher-order ODE derivative formulas, termination-Riccati and factorization
equivalences, Taylor-series ratio convergence, and the matrix operator and power-series
coefficient recurrence formulation.

## Main declarations

* `aimLambda`, `aimS`: coupled AIM coefficient sequences `λ_n` and `s_n` with `C^∞` smoothness
  preservation `aimLambda_contDiffOn` and `aimS_contDiffOn` (and aliases `*_infty`).
* `aim_iterated_deriv`, `aim_deriv_ratio`: `C^∞` higher-order derivative expansion
  `y^{(n+2)} = λ_n y' + s_n y` and derivative-ratio identity (and aliases `*_infty`).
* `aim_termination_riccati`, `aim_termination_deriv_eq`, `aim_termination_y1n`,
  `aim_operator_factorization`, `aim_general_solution_of_riccati`,
  `aim_general_solution_riccati_iff`: termination Riccati equation, logarithmic-derivative and
  integral representations, operator factorization, and exact integral general solution.
* `aim_taylor_ratio_summable`, `aim_asymptotic_diff_tendsto_zero`: absolute convergence of the
  solution Taylor series inside `|x - x₀| < a₁⁻¹` and difference-limit formulation.
* `aimMatrixA`, `aimVecPhi`, `aimDiffOp`, `aimVecPhi_succ`, `aimVecPhi_eq_iterate`,
  `aimVecPhi_unique`, `aim_powerSeries_coeff_recurrence`, `aim_powerSeries_coeff_unique`,
  `aim_powerSeries_sol_unique`: matrix linear operator formulation and power-series coefficient
  recurrence and uniqueness.
* `aim_authentic_termination_witness`, `aim_erratum_gs_counterexample`,
  `aim_erratum_factorization_counterexample`, `aim_erratum_y1n_counterexample`: non-degenerate
  witness and explicit counterexamples for the compiled source discrepancies in Section 1.

## Source correspondence

- `main.tex`, Section 1 (`\label{Intr}`, lines 89–156):
  - Eqs. `\ref{ode1}`, `\ref{ode2}`, `\ref{prasec}`, `\ref{rr1}`, `\ref{rr2}`:
    `aimLambda`, `aimS`, `aimLambda_contDiffOn`, `aimS_contDiffOn`, `aim_iterated_deriv`.
  - Eq. `\ref{2a}`: `aim_deriv_ratio`.
  - Eqs. `\ref{condo}`, `\ref{Riccati}`, `\ref{y1n}`: `aim_termination_riccati`,
    `aim_termination_deriv_eq`, `aim_termination_y1n` (requiring `n ≥ N + 1`; see errata note).
  - Eqs. (9) and repaired `\ref{gs}`: `aim_operator_factorization`,
    `aim_general_solution_riccati_iff` (inner integrand `λ₀ + 2 * α` and reversed operator
    factor order `(d/dx + β)(d/dx + α)`).
  - Eqs. `\ref{Taylor}`–`\ref{equiv}`: `aim_taylor_ratio_summable`,
    `aim_asymptotic_diff_tendsto_zero`.
- `main.tex`, Section 2 (`\label{Abt2}`, lines 162–204):
  - Eq. `\ref{msystem}`: `aimMatrixA`, `aimVecPhi`, `aimDiffOp`, `aimVecPhi_succ`,
    `aimVecPhi_eq_iterate`, `aimVecPhi_unique`.
  - Eq. `\ref{rcof}`: `aim_powerSeries_coeff_recurrence`, `aimVecPhi_powerSeries_coeff_recurrence`,
    `aim_powerSeries_coeff_unique`, `aim_powerSeries_sol_unique`.

## Formalization Notes

- In `\ref{gs}` (line 121), the inner exponent integrand is written `λ₀(t) + α(t)` rather than
  `λ₀(t) + 2 α(t)`; `aim_erratum_gs_counterexample` refutes the `λ₀ + α` variant and
  `aim_general_solution_riccati_iff` proves the exact equivalence for `λ₀ + 2 * α`.
- In the operator factorization (line 129), `(d/dx + α)(d/dx + β) y` with `β = -λ₀ - α` differs
  from `y'' - λ₀ y' - s₀ y` when `λ₀' ≠ 0` (`aim_erratum_factorization_counterexample`); the
  reversed order `(d/dx + β)(d/dx + α) y` gives `aim_operator_factorization`.
- In `\ref{y1n}` (line 118), the index range `n ≥ N` requires `n ≥ N + 1` so that both
  `s_{n-1}/λ_{n-1}` and `s_n/λ_n` equal `α`; `aim_erratum_y1n_counterexample` exhibits a smooth
  solution terminating at `N = 1` where `\ref{y1n}` fails at `n = N = 1`, while
  `aim_termination_y1n` and `aim_termination_deriv_eq_of_condo` prove the `n ≥ N + 1` case.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal

namespace Papers.arxiv_2303_03262

/-! ### 1. AIM Recurrence and Iterated ODE Derivatives -/

/-- Auxiliary simultaneous recursion computing the pair `(λ_n, s_n)`. -/
private noncomputable def aimPair (lam₀ s₀ : ℝ → ℝ) : ℕ → (ℝ → ℝ) × (ℝ → ℝ)
  | 0 => (lam₀, s₀)
  | n + 1 =>
    let prev := aimPair lam₀ s₀ n
    (fun x ↦ deriv prev.1 x + lam₀ x * prev.1 x + prev.2 x,
     fun x ↦ deriv prev.2 x + s₀ x * prev.1 x)

/-- The `n`-th AIM sequence function `λ_n` generated from coefficient functions `lam₀, s₀`. -/
noncomputable def aimLambda (lam₀ s₀ : ℝ → ℝ) (n : ℕ) : ℝ → ℝ :=
  (aimPair lam₀ s₀ n).1

/-- The `n`-th AIM sequence function `s_n` generated from coefficient functions `lam₀, s₀`. -/
noncomputable def aimS (lam₀ s₀ : ℝ → ℝ) (n : ℕ) : ℝ → ℝ :=
  (aimPair lam₀ s₀ n).2

/-- Recursive characterization of `aimLambda`. -/
theorem aimLambda_def (lam₀ s₀ : ℝ → ℝ) :
    aimLambda lam₀ s₀ 0 = lam₀ ∧
      ∀ n x, aimLambda lam₀ s₀ (n + 1) x =
        deriv (aimLambda lam₀ s₀ n) x + lam₀ x * aimLambda lam₀ s₀ n x + aimS lam₀ s₀ n x := by
  exact ⟨rfl, fun _ _ ↦ rfl⟩

/-- Recursive characterization of `aimS`. -/
theorem aimS_def (lam₀ s₀ : ℝ → ℝ) :
    aimS lam₀ s₀ 0 = s₀ ∧
      ∀ n x, aimS lam₀ s₀ (n + 1) x =
        deriv (aimS lam₀ s₀ n) x + s₀ x * aimLambda lam₀ s₀ n x := by
  exact ⟨rfl, fun _ _ ↦ rfl⟩

@[simp] theorem aimLambda_zero (lam₀ s₀ : ℝ → ℝ) : aimLambda lam₀ s₀ 0 = lam₀ := by rfl
@[simp] theorem aimS_zero (lam₀ s₀ : ℝ → ℝ) : aimS lam₀ s₀ 0 = s₀ := by rfl

theorem aimLambda_succ (lam₀ s₀ : ℝ → ℝ) (n : ℕ) :
    aimLambda lam₀ s₀ (n + 1) = fun x ↦
      deriv (aimLambda lam₀ s₀ n) x + lam₀ x * aimLambda lam₀ s₀ n x + aimS lam₀ s₀ n x := by rfl

theorem aimS_succ (lam₀ s₀ : ℝ → ℝ) (n : ℕ) :
    aimS lam₀ s₀ (n + 1) = fun x ↦ deriv (aimS lam₀ s₀ n) x + s₀ x * aimLambda lam₀ s₀ n x := by
  rfl

@[simp] theorem aimLambda_succ_apply (lam₀ s₀ : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    aimLambda lam₀ s₀ (n + 1) x =
      deriv (aimLambda lam₀ s₀ n) x + lam₀ x * aimLambda lam₀ s₀ n x + aimS lam₀ s₀ n x := by rfl

@[simp] theorem aimS_succ_apply (lam₀ s₀ : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    aimS lam₀ s₀ (n + 1) x = deriv (aimS lam₀ s₀ n) x + s₀ x * aimLambda lam₀ s₀ n x := by rfl

private lemma aimPair_contDiffOn_of_le {I : Set ℝ} (hI : IsOpen I) {m : ℕ∞ω} (hm : m + 1 ≤ m)
    {lam₀ s₀ : ℝ → ℝ} (hlam : ContDiffOn ℝ m lam₀ I) (hs : ContDiffOn ℝ m s₀ I) :
    ∀ n : ℕ, ContDiffOn ℝ m (aimLambda lam₀ s₀ n) I ∧ ContDiffOn ℝ m (aimS lam₀ s₀ n) I
  | 0 => ⟨hlam, hs⟩
  | n + 1 => by
    obtain ⟨ihlam, ihs⟩ := aimPair_contDiffOn_of_le hI hm hlam hs n
    exact ⟨by simpa only [aimLambda_succ] using
        ((ihlam.deriv_of_isOpen hI hm).add (hlam.mul ihlam)).add ihs,
      by simpa only [aimS_succ] using (ihs.deriv_of_isOpen hI hm).add (hs.mul ihlam)⟩

/-- Smoothness preservation: if `lam₀, s₀` are `C^∞` on an open set `I`, then `aimLambda lam₀ s₀ n`
is `C^∞` on `I` for every `n : ℕ`. -/
theorem aimLambda_contDiffOn_infty {I : Set ℝ} (hI : IsOpen I) {lam₀ s₀ : ℝ → ℝ}
    (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I) (n : ℕ) :
    ContDiffOn ℝ ∞ (aimLambda lam₀ s₀ n) I :=
  (aimPair_contDiffOn_of_le hI le_rfl hlam hs n).1

/-- Smoothness preservation: if `lam₀, s₀` are `C^∞` on an open set `I`, then `aimS lam₀ s₀ n` is
`C^∞` on `I` for every `n : ℕ`. -/
theorem aimS_contDiffOn_infty {I : Set ℝ} (hI : IsOpen I) {lam₀ s₀ : ℝ → ℝ}
    (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I) (n : ℕ) :
    ContDiffOn ℝ ∞ (aimS lam₀ s₀ n) I :=
  (aimPair_contDiffOn_of_le hI le_rfl hlam hs n).2

/-- Smoothness preservation: if `lam₀, s₀` are `C^∞` on an open set `I`, then `aimLambda lam₀ s₀ n`
is `C^∞` on `I` for every `n : ℕ`. -/
theorem aimLambda_contDiffOn {I : Set ℝ} (hI : IsOpen I) {lam₀ s₀ : ℝ → ℝ}
    (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I) (n : ℕ) :
    ContDiffOn ℝ ∞ (aimLambda lam₀ s₀ n) I :=
  aimLambda_contDiffOn_infty hI hlam hs n

/-- Smoothness preservation: if `lam₀, s₀` are `C^∞` on an open set `I`, then `aimS lam₀ s₀ n` is
`C^∞` on `I` for every `n : ℕ`. -/
theorem aimS_contDiffOn {I : Set ℝ} (hI : IsOpen I) {lam₀ s₀ : ℝ → ℝ}
    (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I) (n : ℕ) :
    ContDiffOn ℝ ∞ (aimS lam₀ s₀ n) I :=
  aimS_contDiffOn_infty hI hlam hs n

/-- Higher-order derivative formula for solutions of `y'' = lam₀ y' + s₀ y` under `C^∞` regularity
on an open set `I`. -/
theorem aim_iterated_deriv_infty {I : Set ℝ} (hI : IsOpen I) {lam₀ s₀ y : ℝ → ℝ}
    (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I) (hy : ContDiffOn ℝ ∞ y I)
    (hode : ∀ x ∈ I, iteratedDeriv 2 y x = lam₀ x * deriv y x + s₀ x * y x) :
    ∀ (n : ℕ) {x : ℝ}, x ∈ I →
      iteratedDeriv (n + 2) y x = aimLambda lam₀ s₀ n x * deriv y x + aimS lam₀ s₀ n x * y x
  | 0, x, hx => by simpa only [zero_add, aimLambda_zero, aimS_zero] using hode x hx
  | n + 1, x, hx => by
    have hev : iteratedDeriv (n + 2) y =ᶠ[𝓝 x]
        fun t ↦ aimLambda lam₀ s₀ n t * deriv y t + aimS lam₀ s₀ n t * y t := by
      filter_upwards [hI.mem_nhds hx] with t ht
      exact aim_iterated_deriv_infty hI hlam hs hy hode n ht
    have hlam_diff : DifferentiableAt ℝ (aimLambda lam₀ s₀ n) x :=
      ((aimLambda_contDiffOn_infty hI hlam hs n).differentiableOn (by simp) x hx).differentiableAt
        (hI.mem_nhds hx)
    have hs_diff : DifferentiableAt ℝ (aimS lam₀ s₀ n) x :=
      ((aimS_contDiffOn_infty hI hlam hs n).differentiableOn (by simp) x hx).differentiableAt
        (hI.mem_nhds hx)
    have hy_diff : DifferentiableAt ℝ y x :=
      (hy.differentiableOn (by simp) x hx).differentiableAt (hI.mem_nhds hx)
    have hdy_diff : DifferentiableAt ℝ (deriv y) x :=
      ((hy.deriv_of_isOpen hI (m := ∞) le_rfl).differentiableOn (by simp) x hx).differentiableAt
        (hI.mem_nhds hx)
    have hdd : deriv (deriv y) x = lam₀ x * deriv y x + s₀ x * y x := by
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hode x hx
    rw [show n + 1 + 2 = (n + 2) + 1 by ring, iteratedDeriv_succ, hev.deriv_eq,
      deriv_fun_add (hlam_diff.fun_mul hdy_diff) (hs_diff.fun_mul hy_diff),
      deriv_fun_mul hlam_diff hdy_diff, deriv_fun_mul hs_diff hy_diff, hdd]
    simp only [aimLambda_succ_apply, aimS_succ_apply]; ring

/-- Higher-order derivative formula for solutions of `y'' = lam₀ y' + s₀ y` on an open set `I`
under `C^∞` regularity. -/
theorem aim_iterated_deriv {I : Set ℝ} (hI : IsOpen I) {lam₀ s₀ y : ℝ → ℝ}
    (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I) (hy : ContDiffOn ℝ ∞ y I)
    (hode : ∀ x ∈ I, iteratedDeriv 2 y x = lam₀ x * deriv y x + s₀ x * y x)
    (n : ℕ) {x : ℝ} (hx : x ∈ I) :
    iteratedDeriv (n + 2) y x = aimLambda lam₀ s₀ n x * deriv y x + aimS lam₀ s₀ n x * y x :=
  aim_iterated_deriv_infty hI hlam hs hy hode n hx

/-- Ratio of consecutive higher derivatives `y^{(n+2)} / y^{(n+1)}` expressed in terms of
`λ_n / λ_{n-1}` and `s_n / λ_n` under `C^∞` regularity. -/
theorem aim_deriv_ratio_infty {I : Set ℝ} (hI : IsOpen I) {lam₀ s₀ y : ℝ → ℝ}
    (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I) (hy : ContDiffOn ℝ ∞ y I)
    (hode : ∀ x ∈ I, iteratedDeriv 2 y x = lam₀ x * deriv y x + s₀ x * y x)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ I)
    (hlam_prev : aimLambda lam₀ s₀ (n - 1) x ≠ 0) (hlam_n : aimLambda lam₀ s₀ n x ≠ 0)
    (hy_prev : iteratedDeriv (n + 1) y x ≠ 0)
    (hdenom : deriv y x + (aimS lam₀ s₀ (n - 1) x / aimLambda lam₀ s₀ (n - 1) x) * y x ≠ 0) :
    iteratedDeriv (n + 2) y x / iteratedDeriv (n + 1) y x =
      (aimLambda lam₀ s₀ n x / aimLambda lam₀ s₀ (n - 1) x) *
        ((deriv y x + (aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x) * y x) /
          (deriv y x + (aimS lam₀ s₀ (n - 1) x / aimLambda lam₀ s₀ (n - 1) x) * y x)) := by
  have hn1 : n - 1 + 2 = n + 1 := by omega
  have hy1 : iteratedDeriv (n + 1) y x =
      aimLambda lam₀ s₀ (n - 1) x * deriv y x + aimS lam₀ s₀ (n - 1) x * y x := by
    rw [← hn1]; exact aim_iterated_deriv_infty hI hlam hs hy hode (n - 1) hx
  have hy2 : iteratedDeriv (n + 2) y x =
      aimLambda lam₀ s₀ n x * deriv y x + aimS lam₀ s₀ n x * y x :=
    aim_iterated_deriv_infty hI hlam hs hy hode n hx
  have hr_eq :
      (aimLambda lam₀ s₀ n x / aimLambda lam₀ s₀ (n - 1) x) *
        ((deriv y x + (aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x) * y x) /
          (deriv y x + (aimS lam₀ s₀ (n - 1) x / aimLambda lam₀ s₀ (n - 1) x) * y x)) =
      (aimLambda lam₀ s₀ n x *
          (deriv y x + (aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x) * y x)) /
        (aimLambda lam₀ s₀ (n - 1) x *
          (deriv y x + (aimS lam₀ s₀ (n - 1) x / aimLambda lam₀ s₀ (n - 1) x) * y x)) :=
    div_mul_div_comm _ _ _ _
  rw [hr_eq, div_eq_div_iff hy_prev (mul_ne_zero hlam_prev hdenom), hy1, hy2]
  field_simp [hlam_prev, hlam_n]

/-- Ratio of consecutive higher derivatives `y^{(n+2)} / y^{(n+1)}` expressed in terms of
`λ_n / λ_{n-1}` and `s_n / λ_n` under `C^∞` regularity. -/
theorem aim_deriv_ratio {I : Set ℝ} (hI : IsOpen I) {lam₀ s₀ y : ℝ → ℝ}
    (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I) (hy : ContDiffOn ℝ ∞ y I)
    (hode : ∀ x ∈ I, iteratedDeriv 2 y x = lam₀ x * deriv y x + s₀ x * y x)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ I)
    (hlam_prev : aimLambda lam₀ s₀ (n - 1) x ≠ 0) (hlam_n : aimLambda lam₀ s₀ n x ≠ 0)
    (hy_prev : iteratedDeriv (n + 1) y x ≠ 0)
    (hdenom : deriv y x + (aimS lam₀ s₀ (n - 1) x / aimLambda lam₀ s₀ (n - 1) x) * y x ≠ 0) :
    iteratedDeriv (n + 2) y x / iteratedDeriv (n + 1) y x =
      (aimLambda lam₀ s₀ n x / aimLambda lam₀ s₀ (n - 1) x) *
        ((deriv y x + (aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x) * y x) /
          (deriv y x + (aimS lam₀ s₀ (n - 1) x / aimLambda lam₀ s₀ (n - 1) x) * y x)) :=
  aim_deriv_ratio_infty hI hlam hs hy hode hn hx hlam_prev hlam_n hy_prev hdenom

/-! ### 2. Termination, Riccati Equation, Operator Factorization, and General Solution -/

/-- General termination-to-Riccati implication assuming differentiability of `λ_N` and `α` on an
open set `I`: if `s_n / λ_n = α` on `I` for `n = N` and `n = N + 1` with `λ_N, λ_{N+1}`
nonvanishing on `I`, then `α` solves the scalar Riccati ODE `α' = α^2 + lam₀ α - s₀` on `I`. -/
theorem aim_termination_riccati_of_differentiableOn {I : Set ℝ} (hI : IsOpen I)
    {lam₀ s₀ α : ℝ → ℝ} {N : ℕ}
    (hlamN : DifferentiableOn ℝ (aimLambda lam₀ s₀ N) I) (hα : DifferentiableOn ℝ α I)
    (hN0 : ∀ x ∈ I, aimLambda lam₀ s₀ N x ≠ 0)
    (hN1 : ∀ x ∈ I, aimLambda lam₀ s₀ (N + 1) x ≠ 0)
    (h_eqN : ∀ x ∈ I, aimS lam₀ s₀ N x / aimLambda lam₀ s₀ N x = α x)
    (h_eqN1 : ∀ x ∈ I, aimS lam₀ s₀ (N + 1) x / aimLambda lam₀ s₀ (N + 1) x = α x) :
    ODE.IsRiccatiSolOn (fun x ↦ -s₀ x) lam₀ 1 α I := by
  rw [ODE.isRiccatiSolOn_iff]
  intro x hx
  have hsN_eq : aimS lam₀ s₀ N =ᶠ[𝓝 x] fun t ↦ α t * aimLambda lam₀ s₀ N t := by
    filter_upwards [hI.mem_nhds hx] with t ht
    exact (div_eq_iff (hN0 t ht)).mp (h_eqN t ht)
  have hα_at : DifferentiableAt ℝ α x := (hα x hx).differentiableAt (hI.mem_nhds hx)
  have hlamN_at : DifferentiableAt ℝ (aimLambda lam₀ s₀ N) x :=
    (hlamN x hx).differentiableAt (hI.mem_nhds hx)
  have hsN_deriv : deriv (aimS lam₀ s₀ N) x =
      deriv α x * aimLambda lam₀ s₀ N x + α x * deriv (aimLambda lam₀ s₀ N) x := by
    rw [hsN_eq.deriv_eq, deriv_fun_mul hα_at hlamN_at]
  have hsN1_eq : aimS lam₀ s₀ (N + 1) x = α x * aimLambda lam₀ s₀ (N + 1) x :=
    (div_eq_iff (hN1 x hx)).mp (h_eqN1 x hx)
  have hsN_pt : aimS lam₀ s₀ N x = α x * aimLambda lam₀ s₀ N x :=
    (div_eq_iff (hN0 x hx)).mp (h_eqN x hx)
  simp only [aimS_succ_apply, aimLambda_succ_apply] at hsN1_eq
  rw [hsN_deriv, hsN_pt] at hsN1_eq
  have hmul : deriv α x * aimLambda lam₀ s₀ N x =
      (-s₀ x + lam₀ x * α x + (1 : ℝ → ℝ) x * α x ^ 2) * aimLambda lam₀ s₀ N x := by
    rw [Pi.one_apply]
    linear_combination hsN1_eq
  have hderiv : deriv α x = -s₀ x + lam₀ x * α x + (1 : ℝ → ℝ) x * α x ^ 2 :=
    mul_right_cancel₀ (hN0 x hx) hmul
  rw [← hderiv]
  exact hα_at.hasDerivAt.hasDerivWithinAt

/-- Base case `N = 0` of termination-to-Riccati requiring only `DifferentiableOn ℝ lam₀ I` and
`DifferentiableOn ℝ α I`. -/
theorem aim_termination_riccati_zero {I : Set ℝ} (hI : IsOpen I) {lam₀ s₀ α : ℝ → ℝ}
    (hlam : DifferentiableOn ℝ lam₀ I) (hα : DifferentiableOn ℝ α I)
    (h0 : ∀ x ∈ I, aimLambda lam₀ s₀ 0 x ≠ 0)
    (h1 : ∀ x ∈ I, aimLambda lam₀ s₀ 1 x ≠ 0)
    (h_eq0 : ∀ x ∈ I, aimS lam₀ s₀ 0 x / aimLambda lam₀ s₀ 0 x = α x)
    (h_eq1 : ∀ x ∈ I, aimS lam₀ s₀ 1 x / aimLambda lam₀ s₀ 1 x = α x) :
    ODE.IsRiccatiSolOn (fun x ↦ -s₀ x) lam₀ 1 α I :=
  aim_termination_riccati_of_differentiableOn hI ((aimLambda_zero lam₀ s₀).symm ▸ hlam) hα h0 h1
    h_eq0 h_eq1

/-- Termination-to-Riccati implication under the standing `C^∞` hypothesis on `lam₀, s₀` on an
open set `I`: if `s_n / λ_n = α` on `I` for `n = N` and `n = N + 1`, then `α` solves
`α' = α^2 + lam₀ α - s₀` on `I`. -/
theorem aim_termination_riccati {I : Set ℝ} (hI : IsOpen I) {lam₀ s₀ α : ℝ → ℝ} {N : ℕ}
    (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I)
    (hN0 : ∀ x ∈ I, aimLambda lam₀ s₀ N x ≠ 0)
    (hN1 : ∀ x ∈ I, aimLambda lam₀ s₀ (N + 1) x ≠ 0)
    (h_eqN : ∀ x ∈ I, aimS lam₀ s₀ N x / aimLambda lam₀ s₀ N x = α x)
    (h_eqN1 : ∀ x ∈ I, aimS lam₀ s₀ (N + 1) x / aimLambda lam₀ s₀ (N + 1) x = α x) :
    ODE.IsRiccatiSolOn (fun x ↦ -s₀ x) lam₀ 1 α I := by
  have hα : DifferentiableOn ℝ α I :=
    (((aimS_contDiffOn_infty hI hlam hs N).div (aimLambda_contDiffOn_infty hI hlam hs N)
      hN0).differentiableOn (by simp)).congr fun x hx ↦ (h_eqN x hx).symm
  exact aim_termination_riccati_of_differentiableOn hI
    ((aimLambda_contDiffOn_infty hI hlam hs N).differentiableOn (by simp))
    hα hN0 hN1 h_eqN h_eqN1

/-- Differential logarithmic-derivative identity under AIM termination at consecutive indices
`n - 1` and `n`: `y^{(n+2)} / y^{(n+1)} = λ_{n-1}' / λ_{n-1} + lam₀ + α`. -/
theorem aim_termination_deriv_eq {I : Set ℝ} (hI : IsOpen I) {lam₀ s₀ y α : ℝ → ℝ}
    (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I) (hy : ContDiffOn ℝ ∞ y I)
    (hode : ∀ t ∈ I, iteratedDeriv 2 y t = lam₀ t * deriv y t + s₀ t * y t)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ I)
    (hlam_prev : aimLambda lam₀ s₀ (n - 1) x ≠ 0)
    (h_ratio_prev : aimS lam₀ s₀ (n - 1) x / aimLambda lam₀ s₀ (n - 1) x = α x)
    (h_ratio_curr : aimS lam₀ s₀ n x = α x * aimLambda lam₀ s₀ n x)
    (hy_ne : iteratedDeriv (n + 1) y x ≠ 0) :
    deriv (iteratedDeriv (n + 1) y) x / iteratedDeriv (n + 1) y x =
      deriv (aimLambda lam₀ s₀ (n - 1)) x / aimLambda lam₀ s₀ (n - 1) x + lam₀ x + α x := by
  have hn1 : n - 1 + 2 = n + 1 := by omega
  have hns : (n - 1) + 1 = n := by omega
  have hy1 : iteratedDeriv (n + 1) y x =
      aimLambda lam₀ s₀ (n - 1) x * deriv y x + aimS lam₀ s₀ (n - 1) x * y x := by
    rw [← hn1]
    exact aim_iterated_deriv_infty hI hlam hs hy hode (n - 1) hx
  have hy2 : deriv (iteratedDeriv (n + 1) y) x =
      aimLambda lam₀ s₀ n x * deriv y x + aimS lam₀ s₀ n x * y x := by
    rw [← iteratedDeriv_succ]
    exact aim_iterated_deriv_infty hI hlam hs hy hode n hx
  have hs_prev : aimS lam₀ s₀ (n - 1) x = α x * aimLambda lam₀ s₀ (n - 1) x :=
    (div_eq_iff hlam_prev).mp h_ratio_prev
  have hlam_succ : aimLambda lam₀ s₀ n x =
      deriv (aimLambda lam₀ s₀ (n - 1)) x + lam₀ x * aimLambda lam₀ s₀ (n - 1) x +
        aimS lam₀ s₀ (n - 1) x := by
    conv_lhs => rw [← hns, aimLambda_succ_apply]
  have hy_lin : deriv y x + α x * y x ≠ 0 := by
    intro hz
    apply hy_ne
    rw [hy1, hs_prev]
    linear_combination aimLambda lam₀ s₀ (n - 1) x * hz
  rw [hy2, hy1, h_ratio_curr, hs_prev]
  have hnum : aimLambda lam₀ s₀ n x * deriv y x + (α x * aimLambda lam₀ s₀ n x) * y x =
      aimLambda lam₀ s₀ n x * (deriv y x + α x * y x) := by ring
  have hden : aimLambda lam₀ s₀ (n - 1) x * deriv y x +
      (α x * aimLambda lam₀ s₀ (n - 1) x) * y x =
      aimLambda lam₀ s₀ (n - 1) x * (deriv y x + α x * y x) := by ring
  rw [hnum, hden, mul_div_mul_right _ _ hy_lin, hlam_succ, hs_prev]
  field_simp [hlam_prev]

/-- Differential logarithmic-derivative identity for all `n ≥ N + 1` from an eventual AIM
termination condition `∀ m ≥ N, λ_m x ≠ 0 ∧ s_m x / λ_m x = α x`. -/
theorem aim_termination_deriv_eq_of_condo {I : Set ℝ} (hI : IsOpen I) {lam₀ s₀ y α : ℝ → ℝ}
    (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I) (hy : ContDiffOn ℝ ∞ y I)
    (hode : ∀ t ∈ I, iteratedDeriv 2 y t = lam₀ t * deriv y t + s₀ t * y t)
    {N n : ℕ} (hn : N + 1 ≤ n) {x : ℝ} (hx : x ∈ I)
    (hcond : ∀ m ≥ N, aimLambda lam₀ s₀ m x ≠ 0 ∧ aimS lam₀ s₀ m x / aimLambda lam₀ s₀ m x = α x)
    (hy_ne : iteratedDeriv (n + 1) y x ≠ 0) :
    deriv (iteratedDeriv (n + 1) y) x / iteratedDeriv (n + 1) y x =
      deriv (aimLambda lam₀ s₀ (n - 1)) x / aimLambda lam₀ s₀ (n - 1) x + lam₀ x + α x := by
  obtain ⟨hlam_prev, hr_prev⟩ := hcond (n - 1) (by omega)
  obtain ⟨hlam_n, hr_n⟩ := hcond n (by omega)
  exact aim_termination_deriv_eq hI hlam hs hy hode (by omega) hx hlam_prev hr_prev
    ((div_eq_iff hlam_n).mp hr_n) hy_ne

/-- Algebraic operator factorization identity on an open set `I`:
`(d/dx + (-lam₀ - α))(d/dx + α) y = (y'' - lam₀ y' - s₀ y) + (α' - α^2 - lam₀ α + s₀) y`. -/
theorem aim_operator_factorization_eq {I : Set ℝ} (hI : IsOpen I) {lam₀ s₀ α y : ℝ → ℝ}
    (hy : ContDiffOn ℝ 2 y I) (hα : DifferentiableOn ℝ α I) {x : ℝ} (hx : x ∈ I) :
    deriv (fun t ↦ deriv y t + α t * y t) x + (-lam₀ x - α x) * (deriv y x + α x * y x) =
      iteratedDeriv 2 y x - lam₀ x * deriv y x - s₀ x * y x +
        (deriv α x - α x ^ 2 - lam₀ x * α x + s₀ x) * y x := by
  have hy_at : ContDiffAt ℝ 2 y x := hy.contDiffAt (hI.mem_nhds hx)
  have hy_diff : DifferentiableAt ℝ y x := hy_at.differentiableAt (by norm_num)
  have hdy_diff : DifferentiableAt ℝ (deriv y) x :=
    (hy_at.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)
  have hα_at : DifferentiableAt ℝ α x := (hα x hx).differentiableAt (hI.mem_nhds hx)
  have hdd : deriv (deriv y) x = iteratedDeriv 2 y x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [deriv_fun_add hdy_diff (hα_at.fun_mul hy_diff), deriv_fun_mul hα_at hy_diff, hdd]
  ring

/-- Operator factorization equivalence on an open set `I`: with `β = -lam₀ - α`,
`(d/dx + β)(d/dx + α) y = y'' - lam₀ y' - s₀ y` iff `(α' - α^2 - lam₀ α + s₀) * y = 0`. -/
theorem aim_operator_factorization {I : Set ℝ} (hI : IsOpen I) {lam₀ s₀ α y : ℝ → ℝ}
    (hy : ContDiffOn ℝ 2 y I) (hα : DifferentiableOn ℝ α I) {x : ℝ} (hx : x ∈ I) :
    (let β := fun t ↦ -lam₀ t - α t
     deriv (fun t ↦ deriv y t + α t * y t) x + β x * (deriv y x + α x * y x) =
       iteratedDeriv 2 y x - lam₀ x * deriv y x - s₀ x * y x) ↔
      (deriv α x - α x ^ 2 - lam₀ x * α x + s₀ x) * y x = 0 := by
  dsimp only
  rw [aim_operator_factorization_eq hI hy hα hx]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma hasDerivWithinAt_integral_of_ordConnected {J : Set ℝ} (hJc : J.OrdConnected)
    {g : ℝ → ℝ} (hg : ContinuousOn g J) {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    HasDerivWithinAt (fun u ↦ ∫ s in t₀..u, g s) (g t) J t := by
  have hunion : J = (J ∩ Set.Ici t) ∪ (J ∩ Set.Iic t) :=
    Set.ext fun x ↦ ⟨fun hx ↦ (le_total t x).imp (⟨hx, ·⟩) (⟨hx, ·⟩), (·.elim And.left And.left)⟩
  have h_int : IntervalIntegrable g volume t₀ t :=
    (hg.mono (hJc.uIcc_subset ht₀ ht)).intervalIntegrable
  have h_sing : HasDerivWithinAt (fun u ↦ ∫ s in t₀..u, g s) (g t) {t} t := by
    rw [hasDerivWithinAt_iff_isLittleO]; simp [nhdsWithin_singleton]
  have h_icc {a b : ℝ} (hsub : Set.Icc a b ⊆ J) (hmem : t ∈ Set.Icc a b) :
      HasDerivWithinAt (fun u ↦ ∫ s in t₀..u, g s) (g t) (Set.Icc a b) t :=
    have hftc : Fact (t ∈ Set.Icc a b) := ⟨hmem⟩
    intervalIntegral.integral_hasDerivWithinAt_right h_int
      ((hg.mono hsub).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      ((hg t ht).mono hsub)
  have h_right : HasDerivWithinAt (fun u ↦ ∫ s in t₀..u, g s) (g t) (J ∩ Set.Ici t) t := by
    by_cases hex : ∃ b ∈ J, t < b
    · obtain ⟨b, hb, htb⟩ := hex
      exact ((h_icc (hJc.out ht hb) ⟨le_rfl, htb.le⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE htb)).mono Set.inter_subset_right
    · push Not at hex
      exact h_sing.mono fun x ⟨hxJ, htx⟩ ↦ Set.mem_singleton_iff.mpr (le_antisymm (hex x hxJ) htx)
  have h_left : HasDerivWithinAt (fun u ↦ ∫ s in t₀..u, g s) (g t) (J ∩ Set.Iic t) t := by
    by_cases hex : ∃ a ∈ J, a < t
    · obtain ⟨a, ha, hat⟩ := hex
      exact ((h_icc (hJc.out ha ht) ⟨hat.le, le_rfl⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE hat)).mono Set.inter_subset_right
    · push Not at hex
      exact h_sing.mono fun x ⟨hxJ, hxt⟩ ↦ Set.mem_singleton_iff.mpr (le_antisymm hxt (hex x hxJ))
  exact hunion ▸ h_right.union h_left

private lemma aimGenSol_deriv_formula {I : Set ℝ} (hIc : I.OrdConnected) {x₀ : ℝ} (hx₀ : x₀ ∈ I)
    {lam₀ α : ℝ → ℝ} (hlam : ContinuousOn lam₀ I) (hα : ContinuousOn α I) (C₁ C₂ : ℝ) :
    let A : ℝ → ℝ := fun u ↦ ∫ t in x₀..u, α t
    let B : ℝ → ℝ := fun τ ↦ ∫ t in x₀..τ, (lam₀ t + 2 * α t)
    let y : ℝ → ℝ := fun x ↦ Real.exp (-A x) * (C₁ * (∫ τ in x₀..x, Real.exp (B τ)) + C₂)
    ∀ x ∈ interior I,
      HasDerivAt y (-α x * y x + C₁ * Real.exp (B x - A x)) x ∧
      (DifferentiableAt ℝ α x →
        HasDerivAt (deriv y)
          (lam₀ x * deriv y x + (α x ^ 2 + lam₀ x * α x - deriv α x) * y x) x) := by
  intro A B y
  have hA_within : ∀ u ∈ I, HasDerivWithinAt A (α u) I u :=
    fun u hu ↦ hasDerivWithinAt_integral_of_ordConnected hIc hα hx₀ hu
  have hB_within : ∀ τ ∈ I, HasDerivWithinAt B (lam₀ τ + 2 * α τ) I τ :=
    fun τ hτ ↦ hasDerivWithinAt_integral_of_ordConnected hIc (hlam.add (hα.const_mul 2)) hx₀ hτ
  have hB_cont : ContinuousOn B I :=
    fun τ hτ ↦ (hB_within τ hτ).continuousWithinAt
  have hB_exp_cont : ContinuousOn (fun τ ↦ Real.exp (B τ)) I :=
    Real.continuous_exp.comp_continuousOn hB_cont
  have hG_within : ∀ u ∈ I, HasDerivWithinAt (fun v ↦ ∫ τ in x₀..v, Real.exp (B τ))
      (Real.exp (B u)) I u :=
    fun u hu ↦ hasDerivWithinAt_integral_of_ordConnected hIc hB_exp_cont hx₀ hu
  have hy_deriv : ∀ u ∈ interior I,
      HasDerivAt y (-α u * y u + C₁ * Real.exp (B u - A u)) u := by
    intro u hu
    have hI_nhds : I ∈ 𝓝 u := mem_interior_iff_mem_nhds.mp hu
    have hA_at : HasDerivAt A (α u) u := (hA_within u (interior_subset hu)).hasDerivAt hI_nhds
    have hG_at : HasDerivAt (fun v ↦ ∫ τ in x₀..v, Real.exp (B τ)) (Real.exp (B u)) u :=
      (hG_within u (interior_subset hu)).hasDerivAt hI_nhds
    refine ((hA_at.neg.exp).mul ((hG_at.const_mul C₁).add_const C₂)).congr_deriv ?_
    have hexp : Real.exp (-A u) * Real.exp (B u) = Real.exp (B u - A u) := by
      rw [← Real.exp_add, sub_eq_add_neg, add_comm]
    calc Real.exp (-A u) * -α u * (C₁ * (∫ τ in x₀..u, Real.exp (B τ)) + C₂) +
          Real.exp (-A u) * (C₁ * Real.exp (B u))
        = -α u * y u + C₁ * (Real.exp (-A u) * Real.exp (B u)) := by dsimp only [y]; ring
      _ = -α u * y u + C₁ * Real.exp (B u - A u) := by rw [hexp]
  intro x hx
  refine ⟨hy_deriv x hx, fun hα_at ↦ ?_⟩
  have hI_nhds : I ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx
  have hA_at : HasDerivAt A (α x) x := (hA_within x (interior_subset hx)).hasDerivAt hI_nhds
  have hB_at : HasDerivAt B (lam₀ x + 2 * α x) x :=
    (hB_within x (interior_subset hx)).hasDerivAt hI_nhds
  have hev : deriv y =ᶠ[𝓝 x] fun u ↦ -α u * y u + C₁ * Real.exp (B u - A u) := by
    filter_upwards [isOpen_interior.mem_nhds hx] with u hu
    exact (hy_deriv u hu).deriv
  have hdy_at : HasDerivAt (fun u ↦ -α u * y u + C₁ * Real.exp (B u - A u))
      (-(deriv α x) * y x - α x * deriv y x +
        C₁ * (Real.exp (B x - A x) * (lam₀ x + α x))) x := by
    have h1 : HasDerivAt (fun u ↦ -α u * y u)
        (-(deriv α x) * y x + -α x * (-α x * y x + C₁ * Real.exp (B x - A x))) x :=
      (hα_at.hasDerivAt.neg).mul (hy_deriv x hx)
    have h2 : HasDerivAt (fun u ↦ C₁ * Real.exp (B u - A u))
        (C₁ * (Real.exp (B x - A x) * ((lam₀ x + 2 * α x) - α x))) x :=
      ((hB_at.sub hA_at).exp).const_mul C₁
    refine (h1.add h2).congr_deriv ?_
    rw [(hy_deriv x hx).deriv]
    ring
  refine (hdy_at.congr_of_eventuallyEq hev).congr_deriv ?_
  have hC₁ : C₁ * Real.exp (B x - A x) = deriv y x + α x * y x := by
    rw [(hy_deriv x hx).deriv]
    ring
  calc -(deriv α x) * y x - α x * deriv y x + C₁ * (Real.exp (B x - A x) * (lam₀ x + α x))
      = -(deriv α x) * y x - α x * deriv y x + (C₁ * Real.exp (B x - A x)) * (lam₀ x + α x) := by
          ring
    _ = -(deriv α x) * y x - α x * deriv y x + (deriv y x + α x * y x) * (lam₀ x + α x) := by
          rw [hC₁]
    _ = lam₀ x * deriv y x + (α x ^ 2 + lam₀ x * α x - deriv α x) * y x := by ring

/-- Forward direction for the integral general-solution formula: if `α` solves the Riccati ODE
`α' = α^2 + lam₀ α - s₀` on `interior I`, `y` solves `y'' = lam₀ y' + s₀ y` on `interior I`. -/
theorem aim_general_solution_of_riccati {I : Set ℝ} (hIc : I.OrdConnected) {x₀ : ℝ}
    (hx₀ : x₀ ∈ I) {lam₀ s₀ α : ℝ → ℝ} (hlam : ContinuousOn lam₀ I) (hα : DifferentiableOn ℝ α I)
    (hric : ODE.IsRiccatiSolOn (fun x ↦ -s₀ x) lam₀ 1 α (interior I)) (C₁ C₂ : ℝ) :
    let y : ℝ → ℝ := fun x ↦
      Real.exp (-∫ t in x₀..x, α t) *
        (C₁ * (∫ τ in x₀..x, Real.exp (∫ t in x₀..τ, (lam₀ t + 2 * α t))) + C₂)
    ∀ x ∈ interior I, iteratedDeriv 2 y x = lam₀ x * deriv y x + s₀ x * y x := by
  intro y x hx
  have hα_at : DifferentiableAt ℝ α x :=
    (hα x (interior_subset hx)).differentiableAt (mem_interior_iff_mem_nhds.mp hx)
  have hform := aimGenSol_deriv_formula hIc hx₀ hlam hα.continuousOn C₁ C₂ x hx
  have h2 : iteratedDeriv 2 y x = deriv (deriv y) x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hric_at : HasDerivAt α (-s₀ x + lam₀ x * α x + 1 * α x ^ 2) x := by
    simpa only [Pi.one_apply] using
      ((ODE.isRiccatiSolOn_iff.mp hric) x hx).hasDerivAt (isOpen_interior.mem_nhds hx)
  have hda : deriv α x = -s₀ x + lam₀ x * α x + 1 * α x ^ 2 := hric_at.deriv
  rw [h2, (hform.2 hα_at).deriv, hda]
  ring

/-- Exact Riccati equivalence for the integral general-solution family on an open interval `I`:
for `C₁ ≠ 0`, `y` solves `y'' = lam₀ y' + s₀ y` on `I` iff `α` solves `α' = α^2 + lam₀ α - s₀` on
`I`. -/
theorem aim_general_solution_riccati_iff {I : Set ℝ} (hI : IsOpen I) (hIc : I.OrdConnected)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I) {lam₀ s₀ α : ℝ → ℝ}
    (hlam : ContinuousOn lam₀ I) (hs : ContinuousOn s₀ I) (hα : DifferentiableOn ℝ α I)
    {C₁ : ℝ} (hC₁ : C₁ ≠ 0) (C₂ : ℝ) :
    let y : ℝ → ℝ := fun x ↦
      Real.exp (-∫ t in x₀..x, α t) *
        (C₁ * (∫ τ in x₀..x, Real.exp (∫ t in x₀..τ, (lam₀ t + 2 * α t))) + C₂)
    (∀ x ∈ I, iteratedDeriv 2 y x = lam₀ x * deriv y x + s₀ x * y x) ↔
      ODE.IsRiccatiSolOn (fun x ↦ -s₀ x) lam₀ 1 α I := by
  intro y
  constructor
  · intro hode
    let B : ℝ → ℝ := fun τ ↦ ∫ t in x₀..τ, (lam₀ t + 2 * α t)
    let G : ℝ → ℝ := fun u ↦ ∫ τ in x₀..u, Real.exp (B τ)
    have hB_within : ∀ τ ∈ I, HasDerivWithinAt B (lam₀ τ + 2 * α τ) I τ := fun τ hτ ↦
      hasDerivWithinAt_integral_of_ordConnected hIc (hlam.add (hα.continuousOn.const_mul 2))
        hx₀ hτ
    have hB_cont : ContinuousOn B I := fun τ hτ ↦ (hB_within τ hτ).continuousWithinAt
    have hB_exp_cont : ContinuousOn (fun τ ↦ Real.exp (B τ)) I :=
      Real.continuous_exp.comp_continuousOn hB_cont
    have hG_strictMono : StrictMonoOn G I := by
      intro a ha b hb hab
      have h_int_a : IntervalIntegrable (fun τ ↦ Real.exp (B τ)) volume x₀ a :=
        (hB_exp_cont.mono (hIc.uIcc_subset hx₀ ha)).intervalIntegrable
      have h_int_b : IntervalIntegrable (fun τ ↦ Real.exp (B τ)) volume a b :=
        (hB_exp_cont.mono (Set.uIcc_of_le hab.le ▸ hIc.out ha hb)).intervalIntegrable
      have h_sub : G b - G a = ∫ τ in a..b, Real.exp (B τ) := by
        dsimp only [G]
        linarith [intervalIntegral.integral_add_adjacent_intervals h_int_a h_int_b]
      have h_pos : 0 < ∫ τ in a..b, Real.exp (B τ) :=
        intervalIntegral.integral_pos hab (hB_exp_cont.mono (hIc.out ha hb))
          (fun τ _ ↦ (Real.exp_pos _).le) ⟨a, Set.left_mem_Icc.mpr hab.le, Real.exp_pos _⟩
      linarith
    have hy_inj : ∀ a ∈ I, ∀ b ∈ I, y a = 0 → y b = 0 → a = b := by
      intro a ha b hb hya hyb
      have hya' : C₁ * G a + C₂ = 0 := by
        dsimp only [y, G, B] at hya
        exact (mul_eq_zero.mp hya).resolve_left (Real.exp_ne_zero _)
      have hyb' : C₁ * G b + C₂ = 0 := by
        dsimp only [y, G, B] at hyb
        exact (mul_eq_zero.mp hyb).resolve_left (Real.exp_ne_zero _)
      have hGeq : G a = G b := mul_left_cancel₀ hC₁ (by linarith)
      exact hG_strictMono.injOn ha hb hGeq
    have hmul_zero : ∀ u ∈ I, (α u ^ 2 + lam₀ u * α u - s₀ u - deriv α u) * y u = 0 := by
      intro u hu
      have hu_int : u ∈ interior I := by rwa [hI.interior_eq]
      have hα_at : DifferentiableAt ℝ α u := (hα u hu).differentiableAt (hI.mem_nhds hu)
      have hform := aimGenSol_deriv_formula hIc hx₀ hlam hα.continuousOn C₁ C₂ u hu_int
      have h2 : iteratedDeriv 2 y u = deriv (deriv y) u := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      have h_eq := hode u hu
      rw [h2, (hform.2 hα_at).deriv] at h_eq
      linarith
    let f : ℝ → ℝ := fun u ↦ α u ^ 2 + lam₀ u * α u - s₀ u
    have hf_cont : ContinuousOn f I :=
      ((hα.continuousOn.pow 2).add (hlam.mul hα.continuousOn)).sub hs
    have hda_ne : ∀ u ∈ I, y u ≠ 0 → deriv α u = f u := by
      intro u hu hyu
      have hm := hmul_zero u hu
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hyu)).symm
    rw [ODE.isRiccatiSolOn_iff]
    intro x hx
    have hα_at : DifferentiableAt ℝ α x := (hα x hx).differentiableAt (hI.mem_nhds hx)
    by_cases hyx : y x = 0
    · obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hI x hx
      have hslope : Tendsto (slope α x) (𝓝[≠] x) (𝓝 (f x)) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hf_at : ContinuousAt f x := hf_cont.continuousAt (hI.mem_nhds hx)
        obtain ⟨η, hη_pos, hη_ball⟩ := Metric.continuousAt_iff.mp hf_at ε hε
        refine mem_nhdsWithin.mpr ⟨Metric.ball x (min δ η), Metric.isOpen_ball,
          Metric.mem_ball_self (lt_min hδ_pos hη_pos), fun t ht ↦ ?_⟩
        rcases ht with ⟨ht_ball, htx⟩
        have htx' : t ≠ x := htx
        have ht_min : dist t x < min δ η := Metric.mem_ball.mp ht_ball
        have ht_I : t ∈ I := hδ_ball (Metric.mem_ball.mpr (ht_min.trans_le (min_le_left _ _)))
        change dist (slope α x t) (f x) < ε
        rcases lt_or_gt_of_ne htx' with hlt | hgt
        · have h_sub_I : Set.Icc t x ⊆ I := hIc.out ht_I hx
          have h_mvt := exists_deriv_eq_slope α hlt (hα.continuousOn.mono h_sub_I)
            (fun ξ hξ ↦ ((hα ξ (h_sub_I (Set.Ioo_subset_Icc_self hξ))).differentiableAt
              (hI.mem_nhds (h_sub_I (Set.Ioo_subset_Icc_self hξ)))).differentiableWithinAt)
          obtain ⟨ξ, hξ_mem, hξ_eq⟩ := h_mvt
          have hξ_I : ξ ∈ I := h_sub_I (Set.Ioo_subset_Icc_self hξ_mem)
          have hξ_ne : ξ ≠ x := hξ_mem.2.ne
          have hyξ : y ξ ≠ 0 := fun h ↦ hξ_ne (hy_inj ξ hξ_I x hx h hyx)
          have hdist : dist ξ x < η := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hξ_mem.2), neg_sub]
            have htx_dist : x - t < η := by
              have h1 := ht_min.trans_le (min_le_right _ _)
              rwa [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt), neg_sub] at h1
            linarith [hξ_mem.1]
          rw [slope_def_field, ← neg_sub x t, ← neg_sub (α x) (α t), neg_div_neg_eq, ← hξ_eq,
            hda_ne ξ hξ_I hyξ]
          exact hη_ball hdist
        · have h_sub_I : Set.Icc x t ⊆ I := hIc.out hx ht_I
          have h_mvt := exists_deriv_eq_slope α hgt (hα.continuousOn.mono h_sub_I)
            (fun ξ hξ ↦ ((hα ξ (h_sub_I (Set.Ioo_subset_Icc_self hξ))).differentiableAt
              (hI.mem_nhds (h_sub_I (Set.Ioo_subset_Icc_self hξ)))).differentiableWithinAt)
          obtain ⟨ξ, hξ_mem, hξ_eq⟩ := h_mvt
          have hξ_I : ξ ∈ I := h_sub_I (Set.Ioo_subset_Icc_self hξ_mem)
          have hξ_ne : ξ ≠ x := hξ_mem.1.ne'
          have hyξ : y ξ ≠ 0 := fun h ↦ hξ_ne (hy_inj ξ hξ_I x hx h hyx)
          have hdist : dist ξ x < η := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hξ_mem.1)]
            have htx_dist : t - x < η := by
              have h1 := ht_min.trans_le (min_le_right _ _)
              rwa [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)] at h1
            linarith [hξ_mem.2]
          rw [slope_def_field, ← hξ_eq, hda_ne ξ hξ_I hyξ]
          exact hη_ball hdist
      have hhas := hasDerivAt_iff_tendsto_slope.mpr hslope
      refine hhas.hasDerivWithinAt.congr_deriv ?_
      dsimp only [f, Pi.one_apply]
      ring
    · have hhas : HasDerivAt α (f x) x := (hda_ne x hx hyx) ▸ hα_at.hasDerivAt
      refine hhas.hasDerivWithinAt.congr_deriv ?_
      dsimp only [f, Pi.one_apply]
      ring
  · intro hric x hx
    have hric_int : ODE.IsRiccatiSolOn (fun t ↦ -s₀ t) lam₀ 1 α (interior I) :=
      hric.mono interior_subset
    exact aim_general_solution_of_riccati hIc hx₀ hlam hα hric_int C₁ C₂ x
      (by rwa [hI.interior_eq])

/-- Integral representation for higher derivatives under AIM termination at `N`: on an open
order-connected set `I` with basepoint `x₀ ∈ I`, if `s_m / λ_m = α` on `I` for all `m ≥ N`, then
for every `n ≥ N + 1` and `x ∈ I`,
`y^{(n+1)}(x) = (y'(x₀) + α(x₀) y(x₀)) * λ_{n-1}(x) * exp (∫ t in x₀..x, (lam₀ t + α t))`. -/
theorem aim_termination_y1n {I : Set ℝ} (hI : IsOpen I) (hIc : I.OrdConnected) {x₀ : ℝ}
    (hx₀ : x₀ ∈ I) {lam₀ s₀ y α : ℝ → ℝ}
    (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I) (hy : ContDiffOn ℝ ∞ y I)
    (hode : ∀ t ∈ I, iteratedDeriv 2 y t = lam₀ t * deriv y t + s₀ t * y t)
    {N n : ℕ} (hn : N + 1 ≤ n)
    (hcond : ∀ m ≥ N, ∀ x ∈ I,
      aimLambda lam₀ s₀ m x ≠ 0 ∧ aimS lam₀ s₀ m x / aimLambda lam₀ s₀ m x = α x)
    {x : ℝ} (hx : x ∈ I) :
    iteratedDeriv (n + 1) y x =
      (deriv y x₀ + α x₀ * y x₀) * aimLambda lam₀ s₀ (n - 1) x *
        Real.exp (∫ t in x₀..x, (lam₀ t + α t)) := by
  have hα : DifferentiableOn ℝ α I :=
    (((aimS_contDiffOn_infty hI hlam hs N).div (aimLambda_contDiffOn_infty hI hlam hs N)
      fun t ht ↦ (hcond N le_rfl t ht).1).differentiableOn (by simp)).congr
      fun t ht ↦ ((hcond N le_rfl t ht).2).symm
  have hric := aim_termination_riccati hI hlam hs (fun t ht ↦ (hcond N le_rfl t ht).1)
    (fun t ht ↦ (hcond (N + 1) (Nat.le_succ N) t ht).1)
    (fun t ht ↦ (hcond N le_rfl t ht).2)
    (fun t ht ↦ (hcond (N + 1) (Nat.le_succ N) t ht).2)
  let L : ℝ → ℝ := fun u ↦ ∫ t in x₀..u, (lam₀ t + α t)
  let g : ℝ → ℝ := fun u ↦ (deriv y u + α u * y u) * Real.exp (-L u)
  have hg_at : ∀ u ∈ I, HasDerivAt g 0 u := by
    intro u hu
    have hI_nhds : I ∈ 𝓝 u := hI.mem_nhds hu
    have hL_at : HasDerivAt L (lam₀ u + α u) u :=
      (hasDerivWithinAt_integral_of_ordConnected hIc (hlam.continuousOn.add hα.continuousOn)
        hx₀ hu).hasDerivAt hI_nhds
    have hy2 : ContDiffOn ℝ 2 y I := hy.of_le (by simp)
    have hy_at := hy2.contDiffAt hI_nhds
    have hlin_diff : DifferentiableAt ℝ (fun t ↦ deriv y t + α t * y t) u :=
      ((hy_at.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).add
        (((hα u hu).differentiableAt hI_nhds).fun_mul (hy_at.differentiableAt (by norm_num)))
    refine (hlin_diff.hasDerivAt.mul hL_at.neg.exp).congr_deriv ?_
    have hfact := aim_operator_factorization_eq (lam₀ := lam₀) (s₀ := s₀) hI hy2 hα hu
    have hric_u : deriv α u = -s₀ u + lam₀ u * α u + α u ^ 2 := by
      simpa only [Pi.one_apply, one_mul] using
        ((ODE.isRiccatiSolOn_iff.mp hric) u hu).hasDerivAt hI_nhds |>.deriv
    have hzero :
        deriv (fun t ↦ deriv y t + α t * y t) u + (-lam₀ u - α u) * (deriv y u + α u * y u) =
          0 := by rw [hfact, hode u hu, hric_u]; ring
    calc deriv (fun t ↦ deriv y t + α t * y t) u * Real.exp (-L u) +
          (deriv y u + α u * y u) * (Real.exp (-L u) * -(lam₀ u + α u))
        = (deriv (fun t ↦ deriv y t + α t * y t) u +
            (-lam₀ u - α u) * (deriv y u + α u * y u)) * Real.exp (-L u) := by ring
      _ = 0 := by rw [hzero, zero_mul]
  have hg_const : g x = g x₀ := hI.is_const_of_deriv_eq_zero
    (convex_iff_ordConnected.mpr hIc).isPreconnected
    (fun u hu ↦ (hg_at u hu).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ (hg_at u hu).deriv) hx hx₀
  have hlin_x : deriv y x + α x * y x = (deriv y x₀ + α x₀ * y x₀) * Real.exp (L x) := by
    dsimp only [g] at hg_const
    rw [show L x₀ = 0 from intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one]
      at hg_const
    calc deriv y x + α x * y x
        = ((deriv y x + α x * y x) * Real.exp (-L x)) * Real.exp (L x) := by
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ = (deriv y x₀ + α x₀ * y x₀) * Real.exp (L x) := by rw [hg_const]
  have hy_prev : iteratedDeriv (n + 1) y x =
      aimLambda lam₀ s₀ (n - 1) x * deriv y x + aimS lam₀ s₀ (n - 1) x * y x := by
    rw [← show (n - 1) + 2 = n + 1 by omega]
    exact aim_iterated_deriv_infty hI hlam hs hy hode (n - 1) hx
  obtain ⟨hlam_prev, hratio_prev⟩ := hcond (n - 1) (by omega) x hx
  rw [hy_prev, (div_eq_iff hlam_prev).mp hratio_prev]
  calc aimLambda lam₀ s₀ (n - 1) x * deriv y x + (α x * aimLambda lam₀ s₀ (n - 1) x) * y x
      = aimLambda lam₀ s₀ (n - 1) x * (deriv y x + α x * y x) := by ring
    _ = aimLambda lam₀ s₀ (n - 1) x * ((deriv y x₀ + α x₀ * y x₀) * Real.exp (L x)) := by
          rw [hlin_x]
    _ = (deriv y x₀ + α x₀ * y x₀) * aimLambda lam₀ s₀ (n - 1) x *
          Real.exp (∫ t in x₀..x, (lam₀ t + α t)) := by ring

/-! ### 3. Taylor Series Ratio Convergence and Asymptotic AIM Condition -/

/-- Absolute convergence of the Taylor series of a smooth solution `y` to `y'' = lam₀ y' + s₀ y`
on `|x - x₀| < a₁⁻¹` when `s_n / λ_n → α(x₀)` and `|λ_{n+1}/λ_n| / (n + 2) → a₁ > 0`. -/
theorem aim_taylor_ratio_summable {I : Set ℝ} (hI : IsOpen I) {lam₀ s₀ y α : ℝ → ℝ}
    (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I) (hy : ContDiffOn ℝ ∞ y I)
    (hode : ∀ t ∈ I, iteratedDeriv 2 y t = lam₀ t * deriv y t + s₀ t * y t)
    {x₀ c₁ a₁ : ℝ} (hx₀ : x₀ ∈ I) (hc₁ : y x₀ = c₁)
    (h_conv : Tendsto (fun n ↦ aimS lam₀ s₀ n x₀ / aimLambda lam₀ s₀ n x₀) atTop (𝓝 (α x₀)))
    (h_init : deriv y x₀ + c₁ * α x₀ ≠ 0) (ha₁ : 0 < a₁)
    (h_asy : Tendsto
      (fun n : ℕ ↦ |aimLambda lam₀ s₀ (n + 1) x₀ / aimLambda lam₀ s₀ n x₀| / ((n + 2 : ℕ) : ℝ))
      atTop (𝓝 a₁))
    {x : ℝ} (hx_rad : |x - x₀| < a₁⁻¹) :
    Summable (fun n : ℕ ↦
      ‖(iteratedDeriv (n + 1) y x₀ / ((n + 1).factorial : ℝ)) * (x - x₀) ^ n‖) := by
  by_cases hxx₀ : x = x₀
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by simpa using hn
    simp [hxx₀, hn0]
  have hdx : x - x₀ ≠ 0 := sub_ne_zero.mpr hxx₀
  have hlam_ev : ∀ᶠ n in atTop,
      0 < |aimLambda lam₀ s₀ (n + 1) x₀ / aimLambda lam₀ s₀ n x₀| / ((n + 2 : ℕ) : ℝ) :=
    h_asy.eventually (lt_mem_nhds ha₁)
  have hlam_ne : ∀ᶠ n in atTop, aimLambda lam₀ s₀ n x₀ ≠ 0 := by
    filter_upwards [hlam_ev] with n hn h0
    rw [h0, div_zero, abs_zero, zero_div] at hn
    exact lt_irrefl 0 hn
  have hlam_succ_ne : ∀ᶠ n in atTop, aimLambda lam₀ s₀ (n + 1) x₀ ≠ 0 := by
    filter_upwards [hlam_ev] with n hn h0
    rw [h0, zero_div, abs_zero, zero_div] at hn
    exact lt_irrefl 0 hn
  have hlin_lim : Tendsto
      (fun n ↦ deriv y x₀ + (aimS lam₀ s₀ n x₀ / aimLambda lam₀ s₀ n x₀) * y x₀)
      atTop (𝓝 (deriv y x₀ + c₁ * α x₀)) := by
    rw [hc₁]
    simpa only [mul_comm (α x₀) c₁] using tendsto_const_nhds.add (h_conv.mul_const c₁)
  have hlin_ne : ∀ᶠ n in atTop,
      deriv y x₀ + (aimS lam₀ s₀ n x₀ / aimLambda lam₀ s₀ n x₀) * y x₀ ≠ 0 :=
    hlin_lim.eventually_ne h_init
  let f : ℕ → ℝ := fun n ↦
    ‖(iteratedDeriv (n + 1) y x₀ / ((n + 1).factorial : ℝ)) * (x - x₀) ^ n‖
  have hf_ne_succ : ∀ᶠ m in atTop, f (m + 1) ≠ 0 := by
    filter_upwards [hlam_ne, hlin_ne] with m hm_lam hm_lin
    have hfac : ((m + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hy2 : iteratedDeriv (m + 2) y x₀ =
        aimLambda lam₀ s₀ m x₀ *
          (deriv y x₀ + (aimS lam₀ s₀ m x₀ / aimLambda lam₀ s₀ m x₀) * y x₀) := by
      rw [aim_iterated_deriv_infty hI hlam hs hy hode m hx₀]
      field_simp [hm_lam]
    have hy2_ne : iteratedDeriv (m + 2) y x₀ ≠ 0 := by
      rw [hy2]
      exact mul_ne_zero hm_lam hm_lin
    dsimp only [f]
    rw [norm_ne_zero_iff]
    exact mul_ne_zero (div_ne_zero hy2_ne hfac) (pow_ne_zero _ hdx)
  have hf_ne : ∀ᶠ n in atTop, f n ≠ 0 := by
    rw [Filter.eventually_atTop] at hf_ne_succ ⊢
    obtain ⟨N, hN⟩ := hf_ne_succ
    exact ⟨N + 1, fun n hn ↦ by
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using hN (n - 1) (by omega)⟩
  have hratio_succ : Tendsto (fun m ↦ ‖f (m + 2)‖ / ‖f (m + 1)‖) atTop (𝓝 (|x - x₀| * a₁)) := by
    have h_ev : (fun m ↦ ‖f (m + 2)‖ / ‖f (m + 1)‖) =ᶠ[atTop] fun m ↦
        |x - x₀| * (((m + 2 : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ)) *
          (|aimLambda lam₀ s₀ (m + 1) x₀ / aimLambda lam₀ s₀ m x₀| / ((m + 2 : ℕ) : ℝ)) *
          |(deriv y x₀ + (aimS lam₀ s₀ (m + 1) x₀ / aimLambda lam₀ s₀ (m + 1) x₀) * y x₀) /
            (deriv y x₀ + (aimS lam₀ s₀ m x₀ / aimLambda lam₀ s₀ m x₀) * y x₀)| := by
      have hlin_succ_ne : ∀ᶠ m in atTop,
          deriv y x₀ + (aimS lam₀ s₀ (m + 1) x₀ / aimLambda lam₀ s₀ (m + 1) x₀) * y x₀ ≠ 0 :=
        (tendsto_add_atTop_nat 1).eventually hlin_ne
      filter_upwards [hlam_ne, hlam_succ_ne, hlin_ne, hlin_succ_ne, hf_ne_succ] with
          m hm_lam hm_lam1 hm_lin hm_lin1 hm_f1
      have hy2_ne : iteratedDeriv (m + 2) y x₀ ≠ 0 := by
        intro h0
        apply hm_f1
        simp [f, h0]
      have hrat := aim_deriv_ratio_infty hI hlam hs hy hode (n := m + 1) (by omega) hx₀
        (by simpa using hm_lam) hm_lam1 hy2_ne (by simpa using hm_lin)
      simp only [Nat.add_sub_cancel] at hrat
      have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hm3 : ((m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
      have hfac : ((m + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hpow : |x - x₀| ^ (m + 1) ≠ 0 := pow_ne_zero _ (abs_ne_zero.mpr hdx)
      have hf1 : ‖f (m + 1)‖ =
          (|iteratedDeriv (m + 2) y x₀| / ((m + 2).factorial : ℝ)) * |x - x₀| ^ (m + 1) := by
        dsimp only [f]
        rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
          Nat.abs_cast]
      have hf2 : ‖f (m + 2)‖ =
          (|iteratedDeriv (m + 3) y x₀| /
            (((m + 3 : ℕ) : ℝ) * ((m + 2).factorial : ℝ))) *
            (|x - x₀| * |x - x₀| ^ (m + 1)) := by
        dsimp only [f]
        rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
          Nat.abs_cast, show m + 2 + 1 = m + 3 by rfl, Nat.factorial_succ,
          Nat.cast_mul, pow_succ']
      rw [hf2, hf1]
      have hstep : ((|iteratedDeriv (m + 3) y x₀| /
            (((m + 3 : ℕ) : ℝ) * ((m + 2).factorial : ℝ))) * (|x - x₀| * |x - x₀| ^ (m + 1))) /
            ((|iteratedDeriv (m + 2) y x₀| / ((m + 2).factorial : ℝ)) * |x - x₀| ^ (m + 1)) =
          |x - x₀| / ((m + 3 : ℕ) : ℝ) *
            |iteratedDeriv (m + 3) y x₀ / iteratedDeriv (m + 2) y x₀| := by
        rw [abs_div]
        field_simp [hfac, hpow, hm3, hy2_ne]
      rw [show m + 1 + 2 = m + 3 by rfl, show m + 1 + 1 = m + 2 by rfl] at hrat
      rw [hstep, hrat, abs_mul, abs_div, abs_div]
      field_simp [hm2, hm3, abs_ne_zero.mpr hm_lam, abs_ne_zero.mpr hm_lam1,
        abs_ne_zero.mpr hm_lin, abs_ne_zero.mpr hm_lin1]
    have h_m_rat : Tendsto (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have hshift := tendsto_natCast_div_add_atTop (1 : ℝ)
      have h2 := hshift.comp (tendsto_add_atTop_nat 2)
      refine h2.congr fun m ↦ ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat]
      ring_nf
    have h_lin_rat : Tendsto
        (fun m : ℕ ↦
          |(deriv y x₀ + (aimS lam₀ s₀ (m + 1) x₀ / aimLambda lam₀ s₀ (m + 1) x₀) * y x₀) /
            (deriv y x₀ + (aimS lam₀ s₀ m x₀ / aimLambda lam₀ s₀ m x₀) * y x₀)|)
        atTop (𝓝 1) := by
      have h1 : Tendsto (fun m : ℕ ↦
          (deriv y x₀ + (aimS lam₀ s₀ (m + 1) x₀ / aimLambda lam₀ s₀ (m + 1) x₀) * y x₀) /
            (deriv y x₀ + (aimS lam₀ s₀ m x₀ / aimLambda lam₀ s₀ m x₀) * y x₀))
          atTop (𝓝 ((deriv y x₀ + c₁ * α x₀) / (deriv y x₀ + c₁ * α x₀))) :=
        (hlin_lim.comp (tendsto_add_atTop_nat 1)).div hlin_lim h_init
      rw [div_self h_init] at h1
      simpa using h1.abs
    have h_prod := (((tendsto_const_nhds (x := |x - x₀|)).mul h_m_rat).mul h_asy).mul h_lin_rat
    rw [mul_one, mul_one] at h_prod
    exact h_prod.congr' h_ev.symm
  have hratio : Tendsto (fun n ↦ ‖f (n + 1)‖ / ‖f n‖) atTop (𝓝 (|x - x₀| * a₁)) :=
    (tendsto_add_atTop_iff_nat 1).mp hratio_succ
  have hl1 : |x - x₀| * a₁ < 1 := by
    calc |x - x₀| * a₁ < a₁⁻¹ * a₁ := mul_lt_mul_of_pos_right hx_rad ha₁
      _ = 1 := inv_mul_cancel₀ ha₁.ne'
  exact summable_of_ratio_test_tendsto_lt_one hl1 hf_ne hratio

/-- Asymptotic difference condition: if `s_n / λ_n` converges pointwise at `x`, then
`s_{n+1}/λ_{n+1} - s_n/λ_n → 0`. -/
theorem aim_asymptotic_diff_tendsto_zero {lam₀ s₀ α : ℝ → ℝ} {x : ℝ}
    (h_conv : Tendsto (fun n ↦ aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x) atTop (𝓝 (α x))) :
    Tendsto
      (fun n ↦ aimS lam₀ s₀ (n + 1) x / aimLambda lam₀ s₀ (n + 1) x -
        aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x)
      atTop (𝓝 0) := by
  simpa only [Function.comp_apply, sub_self] using
    (h_conv.comp (tendsto_add_atTop_nat 1)).sub h_conv

/-! ### 4. Matrix Operator Formulation and Power-Series Coefficient Recurrence -/

/-- The `2 × 2` coefficient matrix `A(x) = [[lam₀(x), 1], [s₀(x), 0]]` of the AIM system. -/
def aimMatrixA (lam₀ s₀ : ℝ → ℝ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![lam₀ x, 1; s₀ x, 0]

/-- Definitional formula for `aimMatrixA`. -/
theorem aimMatrixA_def (lam₀ s₀ : ℝ → ℝ) (x : ℝ) :
    aimMatrixA lam₀ s₀ x = !![lam₀ x, 1; s₀ x, 0] := by rfl

@[simp] theorem aimMatrixA_apply_00 (lam₀ s₀ : ℝ → ℝ) (x : ℝ) :
    aimMatrixA lam₀ s₀ x 0 0 = lam₀ x := by rfl
@[simp] theorem aimMatrixA_apply_01 (lam₀ s₀ : ℝ → ℝ) (x : ℝ) :
    aimMatrixA lam₀ s₀ x 0 1 = 1 := by rfl
@[simp] theorem aimMatrixA_apply_10 (lam₀ s₀ : ℝ → ℝ) (x : ℝ) :
    aimMatrixA lam₀ s₀ x 1 0 = s₀ x := by rfl
@[simp] theorem aimMatrixA_apply_11 (lam₀ s₀ : ℝ → ℝ) (x : ℝ) :
    aimMatrixA lam₀ s₀ x 1 1 = 0 := by rfl

/-- The `n`-th AIM vector `Φ_n(x) = [λ_n(x), s_n(x)]ᵀ`. -/
noncomputable def aimVecPhi (lam₀ s₀ : ℝ → ℝ) (n : ℕ) (x : ℝ) : Fin 2 → ℝ :=
  ![aimLambda lam₀ s₀ n x, aimS lam₀ s₀ n x]

/-- Definitional formula for `aimVecPhi`. -/
theorem aimVecPhi_def (lam₀ s₀ : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    aimVecPhi lam₀ s₀ n x = ![aimLambda lam₀ s₀ n x, aimS lam₀ s₀ n x] := by rfl

@[simp] theorem aimVecPhi_apply_0 (lam₀ s₀ : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    aimVecPhi lam₀ s₀ n x 0 = aimLambda lam₀ s₀ n x := by rfl
@[simp] theorem aimVecPhi_apply_1 (lam₀ s₀ : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    aimVecPhi lam₀ s₀ n x 1 = aimS lam₀ s₀ n x := by rfl

/-- The matrix differential operator `T = I₂ (d/dx) + A(x)` acting on vector functions
`Φ : ℝ → Fin 2 → ℝ`. -/
noncomputable def aimDiffOp (lam₀ s₀ : ℝ → ℝ) (Φ : ℝ → Fin 2 → ℝ) (x : ℝ) : Fin 2 → ℝ :=
  (fun i ↦ deriv (fun t ↦ Φ t i) x) + (aimMatrixA lam₀ s₀ x).mulVec (Φ x)

/-- Definitional formula for `aimDiffOp`. -/
theorem aimDiffOp_def (lam₀ s₀ : ℝ → ℝ) (Φ : ℝ → Fin 2 → ℝ) (x : ℝ) :
    aimDiffOp lam₀ s₀ Φ x =
      (fun i ↦ deriv (fun t ↦ Φ t i) x) + (aimMatrixA lam₀ s₀ x).mulVec (Φ x) := by rfl

@[simp] theorem aimDiffOp_apply (lam₀ s₀ : ℝ → ℝ) (Φ : ℝ → Fin 2 → ℝ) (x : ℝ) (i : Fin 2) :
    aimDiffOp lam₀ s₀ Φ x i =
      deriv (fun t ↦ Φ t i) x + (aimMatrixA lam₀ s₀ x).mulVec (Φ x) i := by rfl

/-- Matrix operator recurrence: `Φ_{n+1} = T Φ_n`. -/
theorem aimVecPhi_succ (lam₀ s₀ : ℝ → ℝ) (n : ℕ) :
    aimVecPhi lam₀ s₀ (n + 1) = aimDiffOp lam₀ s₀ (aimVecPhi lam₀ s₀ n) := by
  ext x i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, aimVecPhi_apply_0, aimLambda_succ_apply, aimDiffOp_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, aimMatrixA_apply_00, aimMatrixA_apply_01,
      aimVecPhi_apply_1, one_mul]
    rw [show (fun t ↦ aimLambda lam₀ s₀ n t) = aimLambda lam₀ s₀ n from rfl]
    ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Explicit iterate solution: `Φ_n = T^[n] Φ_0`. -/
theorem aimVecPhi_eq_iterate (lam₀ s₀ : ℝ → ℝ) (n : ℕ) :
    aimVecPhi lam₀ s₀ n = (aimDiffOp lam₀ s₀)^[n] (aimVecPhi lam₀ s₀ 0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih, aimVecPhi_succ]

/-- Uniqueness of solutions to the operator recurrence `Ψ_{n+1} = T Ψ_n` with `Ψ_0 = Φ_0`. -/
theorem aimVecPhi_unique (lam₀ s₀ : ℝ → ℝ) (Ψ : ℕ → ℝ → Fin 2 → ℝ)
    (h0 : Ψ 0 = aimVecPhi lam₀ s₀ 0)
    (hsucc : ∀ n, Ψ (n + 1) = aimDiffOp lam₀ s₀ (Ψ n)) (n : ℕ) :
    Ψ n = aimVecPhi lam₀ s₀ n := by
  induction n with
  | zero => exact h0
  | succ n ih => rw [hsucc n, ih, ← aimVecPhi_succ]

private lemma hasFPowerSeriesOnBall_of_hasSum_ball {f : ℝ → ℝ} {c : ℕ → ℝ} {x₀ R : ℝ}
    (hR : 0 < R) (hf : ∀ x ∈ Metric.ball x₀ R, HasSum (fun m ↦ (x - x₀) ^ m * c m) (f x)) :
    HasFPowerSeriesOnBall (fun y ↦ f (x₀ + y)) (FormalMultilinearSeries.ofScalars ℝ c) 0
      (ENNReal.ofReal R) := by
  refine ⟨ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_, ENNReal.ofReal_pos.mpr hR, fun {y} hy ↦ ?_⟩
  · have hr' : (r : ℝ) < R := by
      rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hR] at hr
    have hmem : x₀ + (r : ℝ) ∈ Metric.ball x₀ R := by
      rw [Metric.mem_ball, dist_self_add_left, Real.norm_eq_abs, abs_of_nonneg r.coe_nonneg]
      exact hr'
    have hlim : Tendsto (fun m ↦ ‖(r : ℝ) ^ m * c m‖) atTop (𝓝 0) := by
      have hs := (hf (x₀ + (r : ℝ)) hmem).summable.tendsto_atTop_zero.norm
      simpa only [add_sub_cancel_left, norm_zero] using hs
    refine (FormalMultilinearSeries.ofScalars ℝ c).le_radius_of_tendsto (l := 0) ?_
    refine hlim.congr fun m ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_pow, abs_of_nonneg r.coe_nonneg, mul_comm]
  · rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.ofReal_eq_coe_nnreal hR.le,
      ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm] at hy
    have hmem : x₀ + y ∈ Metric.ball x₀ R := by
      rw [Metric.mem_ball, dist_self_add_left]
      exact hy
    simpa [FormalMultilinearSeries.ofScalars, List.prod_ofFn, mul_comm] using hf (x₀ + y) hmem

private lemma summable_norm_pow_mul_of_hasFPowerSeriesOnBall {c : ℕ → ℝ} {R : ℝ} (hR : 0 < R)
    (hRad : ENNReal.ofReal R ≤ (FormalMultilinearSeries.ofScalars ℝ c).radius)
    {x x₀ : ℝ} (hx : x ∈ Metric.ball x₀ R) :
    Summable fun m : ℕ ↦ ‖(x - x₀) ^ m * c m‖ := by
  have hmem : x - x₀ ∈ Metric.eball (0 : ℝ) (FormalMultilinearSeries.ofScalars ℝ c).radius := by
    rw [Metric.mem_eball, edist_zero_right]
    refine lt_of_lt_of_le ?_ hRad
    rw [eNorm_eq_nnNorm, ENNReal.ofReal_eq_coe_nnreal hR.le, ENNReal.coe_lt_coe,
      ← NNReal.coe_lt_coe, coe_nnNorm]
    exact Metric.mem_ball.mp hx
  have hs := (FormalMultilinearSeries.ofScalars ℝ c).summable_norm_apply hmem
  simpa [FormalMultilinearSeries.ofScalars, List.prod_ofFn, mul_comm] using hs

private lemma hasSum_deriv_of_hasSum_ball {f : ℝ → ℝ} {c : ℕ → ℝ} {x₀ R : ℝ} (hR : 0 < R)
    (hf : ∀ x ∈ Metric.ball x₀ R, HasSum (fun m ↦ (x - x₀) ^ m * c m) (f x))
    {x : ℝ} (hx : x ∈ Metric.ball x₀ R) :
    HasSum (fun m : ℕ ↦ (x - x₀) ^ m * (((m + 1 : ℕ) : ℝ) * c (m + 1))) (deriv f x) := by
  have hp := hasFPowerSeriesOnBall_of_hasSum_ball hR hf
  set g : ℝ → ℝ := fun y ↦ f (x₀ + y)
  have hdx : |x - x₀| < R := Metric.mem_ball.mp hx
  have hdy : ‖x - x₀‖ₑ < ENNReal.ofReal R := by
    rw [eNorm_eq_nnNorm, ENNReal.ofReal_eq_coe_nnreal hR.le, ENNReal.coe_lt_coe,
      ← NNReal.coe_lt_coe, coe_nnNorm]
    exact hdx
  have hderiv_g : deriv g (x - x₀) = deriv f x := by
    have h1 : deriv g (x - x₀) = deriv (fun t ↦ f (x₀ + t)) (x - x₀) := rfl
    rw [h1, deriv_comp_const_add, add_sub_cancel]
  have hid := hp.iteratedDeriv_eq_tsum_descFactorial_mul_pow hdy 1
  rw [iteratedDeriv_one, hderiv_g] at hid
  obtain ⟨r_real, hxr, hrR⟩ := exists_between hdx
  have hr_pos : 0 < r_real := (abs_nonneg _).trans_lt hxr
  let r : ℝ≥0 := ⟨r_real, hr_pos.le⟩
  have hr_lt : (r : ℝ≥0∞) < (FormalMultilinearSeries.ofScalars ℝ c).radius := by
    refine lt_of_lt_of_le ?_ hp.r_le
    rw [ENNReal.ofReal_eq_coe_nnreal hR.le, ENNReal.coe_lt_coe]
    exact hrR
  obtain ⟨M, -, hM⟩ := (FormalMultilinearSeries.ofScalars ℝ c).norm_mul_pow_le_of_lt_radius hr_lt
  have hsum_shifted : Summable (fun m : ℕ ↦ (x - x₀) ^ m * (((m + 1 : ℕ) : ℝ) * c (m + 1))) := by
    have hρ : ‖|x - x₀| / r_real‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (abs_nonneg _) hr_pos.le), div_lt_one hr_pos]
      exact hxr
    have hgeom : Summable fun m : ℕ ↦
        (M / r_real) * (((m + 1 : ℕ) : ℝ) * (|x - x₀| / r_real) ^ m) := by
      have h1 := (summable_pow_mul_geometric_of_norm_lt_one 1 hρ).add
        (summable_geometric_of_lt_one (div_nonneg (abs_nonneg _) hr_pos.le)
          ((div_lt_one hr_pos).mpr hxr))
      refine (h1.mul_left (M / r_real)).congr fun m ↦ ?_
      simp only [pow_one, Nat.cast_add, Nat.cast_one]
      ring
    refine Summable.of_norm_bounded hgeom fun m ↦ ?_
    have hm_bound : |c (m + 1)| * r_real ^ (m + 1) ≤ M := by
      have hm : ‖FormalMultilinearSeries.ofScalars ℝ c (m + 1)‖ * (r : ℝ) ^ (m + 1) ≤ M :=
        hM (m + 1)
      rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs] at hm
      exact hm
    have hcm : |c (m + 1)| ≤ M / r_real ^ (m + 1) :=
      (le_div_iff₀ (pow_pos hr_pos _)).mpr hm_bound
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast]
    calc |x - x₀| ^ m * (((m + 1 : ℕ) : ℝ) * |c (m + 1)|)
        ≤ |x - x₀| ^ m * (((m + 1 : ℕ) : ℝ) * (M / r_real ^ (m + 1))) := by gcongr
      _ = (M / r_real) * (((m + 1 : ℕ) : ℝ) * (|x - x₀| / r_real) ^ m) := by
          rw [div_pow, pow_succ']
          ring
  have hsum_k : Summable (fun k : ℕ ↦ (k.descFactorial 1 : ℝ) * c k * (x - x₀) ^ (k - 1)) := by
    rw [← summable_nat_add_iff 1]
    refine hsum_shifted.congr fun m ↦ ?_
    simp only [Nat.descFactorial_one, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  have htsum : (∑' b : ℕ, ((b + 1).descFactorial 1 : ℝ) * c (b + 1) * (x - x₀) ^ (b + 1 - 1)) =
      ∑' m : ℕ, (x - x₀) ^ m * (((m + 1 : ℕ) : ℝ) * c (m + 1)) := by
    refine tsum_congr fun m ↦ ?_
    simp only [Nat.descFactorial_one, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  rw [hid, hsum_k.tsum_eq_zero_add, show (0 : ℕ).descFactorial 1 = 0 by decide, htsum]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  exact hsum_shifted.hasSum

private lemma coeff_eq_of_hasSum_ball {c₁ c₂ : ℕ → ℝ} {x₀ R : ℝ} (hR : 0 < R)
    (hf : ∀ x ∈ Metric.ball x₀ R, ∃ s : ℝ,
      HasSum (fun m ↦ (x - x₀) ^ m * c₁ m) s ∧ HasSum (fun m ↦ (x - x₀) ^ m * c₂ m) s) :
    c₁ = c₂ := by
  let g : ℝ → ℝ := fun y ↦ ∑' m, y ^ m * c₁ m
  have hg₁ : HasFPowerSeriesOnBall (fun y ↦ g (0 + y))
      (FormalMultilinearSeries.ofScalars ℝ c₁) 0 (ENNReal.ofReal R) := by
    refine hasFPowerSeriesOnBall_of_hasSum_ball hR (x₀ := 0) fun y hy ↦ ?_
    have hmem : x₀ + y ∈ Metric.ball x₀ R := by
      simpa [Metric.mem_ball, dist_eq_norm] using hy
    obtain ⟨s, hs₁, _⟩ := hf (x₀ + y) hmem
    have hs' : HasSum (fun m ↦ y ^ m * c₁ m) s := by simpa using hs₁
    simpa [g, zero_add, hs'.tsum_eq] using hs'
  have hg₂ : HasFPowerSeriesOnBall (fun y ↦ g (0 + y))
      (FormalMultilinearSeries.ofScalars ℝ c₂) 0 (ENNReal.ofReal R) := by
    refine hasFPowerSeriesOnBall_of_hasSum_ball hR (x₀ := 0) fun y hy ↦ ?_
    have hmem : x₀ + y ∈ Metric.ball x₀ R := by
      simpa [Metric.mem_ball, dist_eq_norm] using hy
    obtain ⟨s, hs₁, hs₂⟩ := hf (x₀ + y) hmem
    have hs₁' : HasSum (fun m ↦ y ^ m * c₁ m) s := by simpa using hs₁
    have hs₂' : HasSum (fun m ↦ y ^ m * c₂ m) s := by simpa using hs₂
    simpa [g, zero_add, hs₁'.tsum_eq] using hs₂'
  exact FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ
    (HasFPowerSeriesAt.eq_formalMultilinearSeries hg₁.hasFPowerSeriesAt hg₂.hasFPowerSeriesAt)

/-- Power-series coefficient recurrence for solutions of `Φ_{n+1} = T Φ_n` on `Metric.ball x₀ R`:
`C (n + 1) m = (m + 1) • C n (m + 1) + ∑ l ≤ m, A (m - l) *ᵥ C n l`. -/
theorem aim_powerSeries_coeff_recurrence {lam₀ s₀ : ℝ → ℝ} {x₀ R : ℝ} (hR : 0 < R)
    {Φ : ℕ → ℝ → Fin 2 → ℝ}
    (hΦ_ode : ∀ n, ∀ x ∈ Metric.ball x₀ R, Φ (n + 1) x = aimDiffOp lam₀ s₀ (Φ n) x)
    {C : ℕ → ℕ → Fin 2 → ℝ} {A : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    (hΦ_sum : ∀ n, ∀ x ∈ Metric.ball x₀ R, Summable (fun m ↦ (x - x₀) ^ m • C n m))
    (hΦ_eq : ∀ n, ∀ x ∈ Metric.ball x₀ R, Φ n x = ∑' m, (x - x₀) ^ m • C n m)
    (hA_sum : ∀ x ∈ Metric.ball x₀ R, Summable (fun k ↦ (x - x₀) ^ k • A k))
    (hA_eq : ∀ x ∈ Metric.ball x₀ R, aimMatrixA lam₀ s₀ x = ∑' k, (x - x₀) ^ k • A k)
    (n m : ℕ) :
    C (n + 1) m =
      ((m + 1 : ℕ) : ℝ) • C n (m + 1) +
        ∑ l ∈ Finset.range (m + 1), (A (m - l)).mulVec (C n l) := by
  have hΦ_entry : ∀ (k : ℕ) (i : Fin 2) {x : ℝ}, x ∈ Metric.ball x₀ R →
      HasSum (fun m ↦ (x - x₀) ^ m * C k m i) (Φ k x i) := by
    intro k i x hx
    have hs := (hΦ_sum k x hx).hasSum
    rw [← hΦ_eq k x hx] at hs
    exact (Pi.hasSum.mp hs) i
  have hA_entry : ∀ (i j : Fin 2) {x : ℝ}, x ∈ Metric.ball x₀ R →
      HasSum (fun k ↦ (x - x₀) ^ k * A k i j) (aimMatrixA lam₀ s₀ x i j) := by
    intro i j x hx
    have hs := (hA_sum x hx).hasSum
    rw [← hA_eq x hx] at hs
    exact (Pi.hasSum.mp ((Pi.hasSum.mp hs) i)) j
  have hΦ_rad : ∀ (k : ℕ) (i : Fin 2),
      ENNReal.ofReal R ≤ (FormalMultilinearSeries.ofScalars ℝ (fun m ↦ C k m i)).radius := by
    intro k i
    exact (hasFPowerSeriesOnBall_of_hasSum_ball hR fun x hx ↦ hΦ_entry k i hx).r_le
  have hA_rad : ∀ (i j : Fin 2),
      ENNReal.ofReal R ≤ (FormalMultilinearSeries.ofScalars ℝ (fun k ↦ A k i j)).radius := by
    intro i j
    exact (hasFPowerSeriesOnBall_of_hasSum_ball hR fun x hx ↦ hA_entry i j hx).r_le
  ext i
  have hcoeff := congrFun (coeff_eq_of_hasSum_ball (x₀ := x₀) (c₁ := fun m ↦ C (n + 1) m i)
    (c₂ := fun m ↦ ((m + 1 : ℕ) : ℝ) * C n (m + 1) i +
      ∑ l ∈ Finset.range (m + 1), ((A (m - l)).mulVec (C n l)) i) hR fun x hx ↦ ?_) m
  · simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] using hcoeff
  · refine ⟨Φ (n + 1) x i, hΦ_entry (n + 1) i hx, ?_⟩
    have hderiv_sum : HasSum
        (fun m ↦ (x - x₀) ^ m * (((m + 1 : ℕ) : ℝ) * C n (m + 1) i))
        (deriv (fun t ↦ Φ n t i) x) :=
      hasSum_deriv_of_hasSum_ball hR (fun t ht ↦ hΦ_entry n i ht) hx
    have hmul_sum : ∀ j : Fin 2, HasSum
        (fun m ↦ (x - x₀) ^ m * ∑ l ∈ Finset.range (m + 1), A (m - l) i j * C n l j)
        (aimMatrixA lam₀ s₀ x i j * Φ n x j) := by
      intro j
      have hA_sn : Summable fun k ↦ ‖(x - x₀) ^ k * A k i j‖ :=
        summable_norm_pow_mul_of_hasFPowerSeriesOnBall hR (hA_rad i j) hx
      have hΦ_sn : Summable fun l ↦ ‖(x - x₀) ^ l * C n l j‖ :=
        summable_norm_pow_mul_of_hasFPowerSeriesOnBall hR (hΦ_rad n j) hx
      have hcp := hasSum_sum_range_mul_of_summable_norm hΦ_sn hA_sn
      rw [(hΦ_entry n j hx).tsum_eq, (hA_entry i j hx).tsum_eq, mul_comm] at hcp
      refine hcp.congr_fun fun m ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlm : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      have hpow : (x - x₀) ^ l * (x - x₀) ^ (m - l) = (x - x₀) ^ m := by
        rw [← pow_add, Nat.add_sub_cancel' hlm]
      calc (x - x₀) ^ m * (A (m - l) i j * C n l j)
          = ((x - x₀) ^ l * (x - x₀) ^ (m - l)) * (A (m - l) i j * C n l j) := by rw [hpow]
        _ = (x - x₀) ^ l * C n l j * ((x - x₀) ^ (m - l) * A (m - l) i j) := by ring
    have hmat_sum : HasSum
        (fun m ↦ (x - x₀) ^ m * ∑ l ∈ Finset.range (m + 1), ((A (m - l)).mulVec (C n l)) i)
        ((aimMatrixA lam₀ s₀ x).mulVec (Φ n x) i) := by
      have hsum2 := hasSum_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 2))) ↦ hmul_sum j
      simp only [Matrix.mulVec, dotProduct]
      refine hsum2.congr_fun fun m ↦ ?_
      simp only [← Finset.mul_sum, Fin.sum_univ_two]
      rw [Finset.sum_add_distrib]
    have hrhs := hderiv_sum.add hmat_sum
    have heq_rhs : deriv (fun t ↦ Φ n t i) x + (aimMatrixA lam₀ s₀ x).mulVec (Φ n x) i =
        Φ (n + 1) x i := by
      have h := congrFun (hΦ_ode n x hx) i
      simpa only [aimDiffOp_apply] using h.symm
    rw [heq_rhs] at hrhs
    refine hrhs.congr_fun fun m ↦ ?_
    simp only [mul_add]

/-- Specialization of `aim_powerSeries_coeff_recurrence` to the canonical AIM sequence
`aimVecPhi lam₀ s₀`. -/
theorem aimVecPhi_powerSeries_coeff_recurrence {lam₀ s₀ : ℝ → ℝ} {x₀ R : ℝ} (hR : 0 < R)
    {C : ℕ → ℕ → Fin 2 → ℝ} {A : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    (hΦ_sum : ∀ n, ∀ x ∈ Metric.ball x₀ R, Summable (fun m ↦ (x - x₀) ^ m • C n m))
    (hΦ_eq : ∀ n, ∀ x ∈ Metric.ball x₀ R,
      aimVecPhi lam₀ s₀ n x = ∑' m, (x - x₀) ^ m • C n m)
    (hA_sum : ∀ x ∈ Metric.ball x₀ R, Summable (fun k ↦ (x - x₀) ^ k • A k))
    (hA_eq : ∀ x ∈ Metric.ball x₀ R, aimMatrixA lam₀ s₀ x = ∑' k, (x - x₀) ^ k • A k)
    (n m : ℕ) :
    C (n + 1) m =
      ((m + 1 : ℕ) : ℝ) • C n (m + 1) +
        ∑ l ∈ Finset.range (m + 1), (A (m - l)).mulVec (C n l) :=
  aim_powerSeries_coeff_recurrence hR (fun n x _ ↦ congrFun (aimVecPhi_succ lam₀ s₀ n) x)
    hΦ_sum hΦ_eq hA_sum hA_eq n m

/-- Uniqueness of coefficient families satisfying the power-series AIM recurrence: `C 0`
uniquely determines `C n m` for all `n, m : ℕ`. -/
theorem aim_powerSeries_coeff_unique (A : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    {C₁ C₂ : ℕ → ℕ → Fin 2 → ℝ} (h0 : ∀ m, C₁ 0 m = C₂ 0 m)
    (hrec₁ : ∀ n m, C₁ (n + 1) m =
      ((m + 1 : ℕ) : ℝ) • C₁ n (m + 1) +
        ∑ l ∈ Finset.range (m + 1), (A (m - l)).mulVec (C₁ n l))
    (hrec₂ : ∀ n m, C₂ (n + 1) m =
      ((m + 1 : ℕ) : ℝ) • C₂ n (m + 1) +
        ∑ l ∈ Finset.range (m + 1), (A (m - l)).mulVec (C₂ n l)) :
    ∀ n m, C₁ n m = C₂ n m
  | 0, m => h0 m
  | n + 1, m => by
    rw [hrec₁ n m, hrec₂ n m]
    congr 1
    · congr 1
      exact aim_powerSeries_coeff_unique A h0 hrec₁ hrec₂ n (m + 1)
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [aim_powerSeries_coeff_unique A h0 hrec₁ hrec₂ n l]

/-- Uniqueness of analytic solutions `Φ` to `Φ_{n+1} = T Φ_n` on `Metric.ball x₀ R` from
the initialization `Φ 0 = aimVecPhi lam₀ s₀ 0` on `Metric.ball x₀ R`. -/
theorem aim_powerSeries_sol_unique {lam₀ s₀ : ℝ → ℝ} {x₀ R : ℝ} (hR : 0 < R)
    {Φ : ℕ → ℝ → Fin 2 → ℝ}
    (hΦ_ode : ∀ n, ∀ x ∈ Metric.ball x₀ R, Φ (n + 1) x = aimDiffOp lam₀ s₀ (Φ n) x)
    (hΦ_init : ∀ x ∈ Metric.ball x₀ R, Φ 0 x = aimVecPhi lam₀ s₀ 0 x)
    {C C₀ : ℕ → ℕ → Fin 2 → ℝ} {A : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    (hΦ_sum : ∀ n, ∀ x ∈ Metric.ball x₀ R, Summable (fun m ↦ (x - x₀) ^ m • C n m))
    (hΦ_eq : ∀ n, ∀ x ∈ Metric.ball x₀ R, Φ n x = ∑' m, (x - x₀) ^ m • C n m)
    (hΦ₀_sum : ∀ n, ∀ x ∈ Metric.ball x₀ R, Summable (fun m ↦ (x - x₀) ^ m • C₀ n m))
    (hΦ₀_eq : ∀ n, ∀ x ∈ Metric.ball x₀ R,
      aimVecPhi lam₀ s₀ n x = ∑' m, (x - x₀) ^ m • C₀ n m)
    (hA_sum : ∀ x ∈ Metric.ball x₀ R, Summable (fun k ↦ (x - x₀) ^ k • A k))
    (hA_eq : ∀ x ∈ Metric.ball x₀ R, aimMatrixA lam₀ s₀ x = ∑' k, (x - x₀) ^ k • A k) :
    (∀ n m, C n m = C₀ n m) ∧
      (∀ n, ∀ x ∈ Metric.ball x₀ R, Φ n x = aimVecPhi lam₀ s₀ n x) := by
  have hrec₁ := aim_powerSeries_coeff_recurrence hR hΦ_ode hΦ_sum hΦ_eq hA_sum hA_eq
  have hrec₂ := aimVecPhi_powerSeries_coeff_recurrence hR hΦ₀_sum hΦ₀_eq hA_sum hA_eq
  have h0 : ∀ m, C 0 m = C₀ 0 m := by
    intro m
    ext i
    have hcoeff := congrFun (coeff_eq_of_hasSum_ball (x₀ := x₀) (c₁ := fun k ↦ C 0 k i)
      (c₂ := fun k ↦ C₀ 0 k i) hR fun x hx ↦ ?_) m
    · exact hcoeff
    · refine ⟨Φ 0 x i, ?_, ?_⟩
      · have hs := (hΦ_sum 0 x hx).hasSum
        rw [← hΦ_eq 0 x hx] at hs
        exact (Pi.hasSum.mp hs) i
      · have hs := (hΦ₀_sum 0 x hx).hasSum
        rw [← hΦ₀_eq 0 x hx, ← hΦ_init x hx] at hs
        exact (Pi.hasSum.mp hs) i
  have hC : ∀ n m, C n m = C₀ n m := aim_powerSeries_coeff_unique A h0 hrec₁ hrec₂
  refine ⟨hC, fun n x hx ↦ ?_⟩
  rw [hΦ_eq n x hx, hΦ₀_eq n x hx]
  simp only [hC]

/-! ### 5. Domain-Authentic Witnesses and Source Discrepancy Counterexamples -/

private lemma hasDerivAt_const_div_pow (k : ℕ) (c x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ c / t ^ k) (-(k : ℝ) * c / x ^ (k + 1)) x := by
  cases k with
  | zero => simpa using hasDerivAt_const x c
  | succ k =>
    refine ((hasDerivAt_const x c).div (hasDerivAt_pow (k + 1) x)
      (pow_ne_zero (k + 1) hx)).congr_deriv ?_
    rw [zero_mul, zero_sub, ← pow_mul, show (k + 1) * 2 = k + (k + 2) by omega]
    field_simp [hx]; simp [pow_add]; ring

/-- Exact AIM witness on `Set.Ioi (0 : ℝ)`: for `lam₀(x) = 1`, `s₀(x) = -2/x + 2/x^2`, and
`α(x) = -2/x`, the quadratic solution `y(x) = x^2` satisfies `y'' = lam₀ y' + s₀ y`, termination
holds at `N = 1` (`s₁/λ₁ = α` and `s₂/λ₂ = α`), and `α` solves `α' = α^2 + lam₀ α - s₀`, while
`s₀/lam₀ ≠ α` at `x = 1` illustrates why termination at index `n = N = 1` differs from
`n ≥ N + 1`. -/
theorem aim_authentic_termination_witness :
    let I : Set ℝ := Set.Ioi 0
    let lam₀ : ℝ → ℝ := fun _ ↦ 1
    let s₀ : ℝ → ℝ := fun x ↦ -2 / x + 2 / x ^ 2
    let α : ℝ → ℝ := fun x ↦ -2 / x
    let y : ℝ → ℝ := fun x ↦ x ^ 2
    IsOpen I ∧
      (∀ x ∈ I, iteratedDeriv 2 y x = lam₀ x * deriv y x + s₀ x * y x) ∧
      ODE.IsRiccatiSolOn (fun x ↦ -s₀ x) lam₀ 1 α I ∧
      aimS lam₀ s₀ 0 1 / aimLambda lam₀ s₀ 0 1 ≠ α 1 ∧
      aimS lam₀ s₀ 1 1 / aimLambda lam₀ s₀ 1 1 = α 1 ∧
      aimS lam₀ s₀ 2 1 / aimLambda lam₀ s₀ 2 1 = α 1 := by
  intro I lam₀ s₀ α y
  have hI : IsOpen I := isOpen_Ioi
  have hs₀_deriv : ∀ x ∈ I, HasDerivAt s₀ (2 / x ^ 2 - 4 / x ^ 3) x := by
    intro x (hx : 0 < x)
    have h1 := hasDerivAt_const_div_pow 1 (-2) x hx.ne'
    simp only [pow_one] at h1
    exact (h1.fun_add (hasDerivAt_const_div_pow 2 2 x hx.ne')).congr_deriv (by ring)
  have hode : ∀ x ∈ I, iteratedDeriv 2 y x = lam₀ x * deriv y x + s₀ x * y x := by
    intro x (hx : 0 < x)
    have hy1 : deriv y = fun t : ℝ ↦ 2 * t := by
      ext t; dsimp only [y]; simp [(hasDerivAt_pow 2 t).deriv]
    have hy2 : iteratedDeriv 2 y x = 2 := by rw [iteratedDeriv_succ, iteratedDeriv_one, hy1]; simp
    rw [hy2, hy1]; dsimp only [lam₀, s₀, y]; field_simp [hx.ne']; ring
  have hric : ODE.IsRiccatiSolOn (fun x ↦ -s₀ x) lam₀ 1 α I := by
    rw [ODE.isRiccatiSolOn_iff]
    intro x (hx : 0 < x)
    have hα_at : HasDerivAt α (2 / x ^ 2) x := by
      have h1 := hasDerivAt_const_div_pow 1 (-2) x hx.ne'
      simp only [pow_one] at h1
      exact h1.congr_deriv (by ring)
    refine hα_at.hasDerivWithinAt.congr_deriv ?_
    dsimp only [lam₀, s₀, α, Pi.one_apply]; field_simp [hx.ne']; ring
  have hlam1_eq : ∀ x ∈ I, aimLambda lam₀ s₀ 1 x = 1 - 2 / x + 2 / x ^ 2 := by
    intro x (hx : 0 < x)
    rw [aimLambda_succ_apply, aimLambda_zero, aimS_zero, deriv_const x 1]
    dsimp only [lam₀, s₀]; field_simp [hx.ne']; ring
  have hs1_eq : ∀ x ∈ I, aimS lam₀ s₀ 1 x = (-2 / x) * (1 - 2 / x + 2 / x ^ 2) := by
    intro x (hx : 0 < x)
    rw [aimS_succ_apply, aimS_zero, aimLambda_zero, (hs₀_deriv x hx).deriv]
    dsimp only [lam₀, s₀]; field_simp [hx.ne']; ring
  have h1_mem : (1 : ℝ) ∈ I := Set.mem_Ioi.mpr zero_lt_one
  have hlam1_d_at : HasDerivAt (fun t : ℝ ↦ 1 - 2 / t + 2 / t ^ 2) (-2) 1 := by
    have ha := hasDerivAt_const_div_pow 1 2 1 one_ne_zero
    simp only [pow_one] at ha
    exact (((hasDerivAt_const (1 : ℝ) 1).fun_sub ha).fun_add
      (hasDerivAt_const_div_pow 2 2 1 one_ne_zero)).congr_deriv (by norm_num)
  have hlam1_d : deriv (aimLambda lam₀ s₀ 1) 1 = -2 := by
    rw [(Filter.eventuallyEq_of_mem (hI.mem_nhds h1_mem) hlam1_eq).deriv_eq]
    exact hlam1_d_at.deriv
  have hs1_d : deriv (aimS lam₀ s₀ 1) 1 = 6 := by
    rw [(Filter.eventuallyEq_of_mem (hI.mem_nhds h1_mem) hs1_eq).deriv_eq]
    have ha := hasDerivAt_const_div_pow 1 (-2) 1 one_ne_zero; simp only [pow_one] at ha
    exact ((ha.fun_mul hlam1_d_at).congr_deriv (by norm_num)).deriv
  refine ⟨hI, hode, hric, by simp [lam₀, s₀, α], ?_, ?_⟩
  · rw [hs1_eq 1 h1_mem, hlam1_eq 1 h1_mem]; norm_num [α]
  · rw [aimS_succ_apply lam₀ s₀ 1 1, aimLambda_succ_apply lam₀ s₀ 1 1, hlam1_d, hs1_d,
      hlam1_eq 1 h1_mem, hs1_eq 1 h1_mem]; norm_num [lam₀, s₀, α]

/-- Counterexample showing that using `lam₀ + α` in the inner integral of the general-solution
formula does not in general yield a solution of `y'' = lam₀ y' + s₀ y`: for `lam₀ = 1`, `s₀ = 2`,
`α = 1`, `x₀ = 0`, `C₁ = 1`, `C₂ = 0`, `lam₀` is nonvanishing and `α` solves
`α' = α^2 + lam₀ α - s₀`, yet `(exp x - exp (-x)) / 2` fails `y''(0) = lam₀(0) y'(0) + s₀(0) y(0)`.
-/
theorem aim_erratum_gs_counterexample :
    let lam₀ : ℝ → ℝ := fun _ ↦ 1
    let s₀ : ℝ → ℝ := fun _ ↦ 2
    let α : ℝ → ℝ := fun _ ↦ 1
    let y : ℝ → ℝ := fun x ↦
      Real.exp (-∫ ρ in (0 : ℝ)..x, α ρ) *
        (1 * (∫ τ in (0 : ℝ)..x, Real.exp (∫ t in (0 : ℝ)..τ, (lam₀ t + α t))) + 0)
    ContDiffOn ℝ ∞ lam₀ Set.univ ∧ ContDiffOn ℝ ∞ s₀ Set.univ ∧
      (∀ x : ℝ, lam₀ x ≠ 0) ∧
      ODE.IsRiccatiSol (fun x ↦ -s₀ x) lam₀ 1 α ∧
      iteratedDeriv 2 y 0 ≠ lam₀ 0 * deriv y 0 + s₀ 0 * y 0 := by
  intro lam₀ s₀ α y
  refine ⟨contDiffOn_const, contDiffOn_const, fun _ ↦ one_ne_zero,
    ODE.isRiccatiSol_iff.mpr fun t ↦ (hasDerivAt_const t (1 : ℝ)).congr_deriv
      (by norm_num [lam₀, s₀, α]), ?_⟩
  have hy_eq : y = fun x ↦ (Real.exp x - Real.exp (-x)) / 2 := by
    ext x; have h0 : (∫ ρ in (0 : ℝ)..x, α ρ) = x := by simp [α]
    have h1 : ∀ τ : ℝ, (∫ t in (0 : ℝ)..τ, (lam₀ t + α t)) = 2 * τ := fun τ ↦ by
      simp [lam₀, α]; ring
    have h2 : (∫ τ in (0 : ℝ)..x, Real.exp (2 * τ)) = (Real.exp (2 * x) - 1) / 2 := by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x,
          HasDerivAt (fun τ ↦ Real.exp (2 * τ) / 2) (Real.exp (2 * t)) t := fun t _ ↦
        (((Real.hasDerivAt_exp (2 * t)).comp t
          ((hasDerivAt_id t).const_mul (2 : ℝ))).div_const 2).congr_deriv (by ring)
      have hint : IntervalIntegrable (fun τ ↦ Real.exp (2 * τ)) volume 0 x :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 x
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, mul_zero, Real.exp_zero]; ring
    dsimp only [y]; simp only [h0, h1, h2, one_mul, add_zero]
    rw [show Real.exp (-x) * ((Real.exp (2 * x) - 1) / 2) =
        (Real.exp (-x) * Real.exp (2 * x) - Real.exp (-x)) / 2 by ring,
      ← Real.exp_add, show -x + 2 * x = x by ring]
  have hre : ∀ x : ℝ, HasDerivAt (fun t ↦ Real.exp (-t)) (-Real.exp (-x)) x := fun x ↦ by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
  have hy1 : deriv y = fun x ↦ (Real.exp x + Real.exp (-x)) / 2 := funext fun x ↦ by
    rw [hy_eq]
    exact (((Real.hasDerivAt_exp x).fun_sub (hre x)).div_const 2).congr_deriv (by ring) |>.deriv
  have hy2 : iteratedDeriv 2 y 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hy1]
    exact (((Real.hasDerivAt_exp 0).fun_add (hre 0)).div_const 2).deriv.trans (by norm_num)
  rw [hy2, hy1, hy_eq]; norm_num [lam₀, s₀]

/-- Counterexample showing that `(d/dx + α)(d/dx + β) y` with `β = -lam₀ - α` differs from
`y'' - lam₀ y' - s₀ y` when `lam₀' ≠ 0`: on `I = Set.Ioi 0` with `lam₀ = id`, `s₀ = 0`, `α = 0`,
`y = 1`, `lam₀` is nonvanishing on `I` and `α` solves the Riccati ODE on `I`, yet at `1 ∈ I`,
`(d/dx + α)(d/dx + β) y (1) = -1 ≠ 0 = y''(1) - lam₀(1) y'(1) - s₀(1) y(1)`. -/
theorem aim_erratum_factorization_counterexample :
    let I : Set ℝ := Set.Ioi 0
    let lam₀ : ℝ → ℝ := id
    let s₀ : ℝ → ℝ := fun _ ↦ 0
    let α : ℝ → ℝ := fun _ ↦ 0
    let β : ℝ → ℝ := fun t ↦ -lam₀ t - α t
    let y : ℝ → ℝ := fun _ ↦ 1
    IsOpen I ∧ ContDiffOn ℝ ∞ lam₀ I ∧ ContDiffOn ℝ ∞ s₀ I ∧ ContDiffOn ℝ ∞ y I ∧
      (∀ x ∈ I, lam₀ x ≠ 0) ∧ (1 : ℝ) ∈ I ∧
      ODE.IsRiccatiSolOn (fun x ↦ -s₀ x) lam₀ 1 α I ∧
      deriv (fun t ↦ deriv y t + β t * y t) 1 + α 1 * (deriv y 1 + β 1 * y 1) ≠
        iteratedDeriv 2 y 1 - lam₀ 1 * deriv y 1 - s₀ 1 * y 1 := by
  intro I lam₀ s₀ α β y
  refine ⟨isOpen_Ioi, contDiffOn_id, contDiffOn_const, contDiffOn_const,
    fun _ hx ↦ (Set.mem_Ioi.mp hx).ne', Set.mem_Ioi.mpr zero_lt_one,
    ODE.isRiccatiSolOn_iff.mpr fun t _ ↦ by
      simpa [lam₀, s₀, α] using (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt, ?_⟩
  have hd : deriv (fun t ↦ deriv y t + β t * y t) 1 = -1 := by
    rw [show (fun t ↦ deriv y t + β t * y t) = fun t ↦ -t from
      funext fun t ↦ by simp [y, β, lam₀, α]]
    simp
  rw [hd, show iteratedDeriv 2 y 1 = 0 by rw [iteratedDeriv_succ, iteratedDeriv_one]; simp [y]]
  simp [lam₀, s₀, α, β, y]

/-- Counterexample showing that under termination at `N = 1` (`s_m / λ_m = α` on `I = Set.Ioi 0`
for all `m ≥ 1`), the derivative-ratio formula at `n = N = 1` can fail when `s₀ / λ₀ ≠ α`: for
`lam₀(x) = -1/x`, `s₀(x) = 4/x^2`, `α(x) = -2/x`, and `y(x) = x^2 + 1/x^2`, `lam₀ ≠ 0` and
termination at `N = 1` hold on `I`, while `y'''(1)/y''(1) = -3 ≠ -4 = λ₀'(1)/λ₀(1)+λ₀(1)+α(1)`. -/
theorem aim_erratum_y1n_counterexample :
    let I : Set ℝ := Set.Ioi 0
    let lam₀ : ℝ → ℝ := fun x ↦ -1 / x
    let s₀ : ℝ → ℝ := fun x ↦ 4 / x ^ 2
    let α : ℝ → ℝ := fun x ↦ -2 / x
    let y : ℝ → ℝ := fun x ↦ x ^ 2 + 1 / x ^ 2
    IsOpen I ∧
      ContDiffOn ℝ ∞ lam₀ I ∧ ContDiffOn ℝ ∞ s₀ I ∧ ContDiffOn ℝ ∞ y I ∧
      (∀ x ∈ I, lam₀ x ≠ 0) ∧
      (∀ x ∈ I, iteratedDeriv 2 y x = lam₀ x * deriv y x + s₀ x * y x) ∧
      (∀ m ≥ 1, ∀ x ∈ I,
        aimLambda lam₀ s₀ m x ≠ 0 ∧ aimS lam₀ s₀ m x / aimLambda lam₀ s₀ m x = α x) ∧
      iteratedDeriv 2 y 1 ≠ 0 ∧
      deriv (iteratedDeriv 2 y) 1 / iteratedDeriv 2 y 1 ≠
        deriv (aimLambda lam₀ s₀ 0) 1 / aimLambda lam₀ s₀ 0 1 + lam₀ 1 + α 1 := by
  intro I lam₀ s₀ α y
  have hI : IsOpen I := isOpen_Ioi
  have hne : ∀ x ∈ I, x ≠ 0 := fun x hx ↦ (Set.mem_Ioi.mp hx).ne'
  have h1_mem : (1 : ℝ) ∈ I := Set.mem_Ioi.mpr zero_lt_one
  have hy1_eq : ∀ x ∈ I, deriv y x = 2 * x - 2 / x ^ 3 := fun x hx ↦ by
    have hx0 := hne x hx
    exact ((hasDerivAt_pow 2 x).fun_add (hasDerivAt_const_div_pow 2 1 x hx0)).congr_deriv
      (by field_simp [hx0]; ring) |>.deriv
  have hy2_eq : ∀ x ∈ I, iteratedDeriv 2 y x = 2 + 6 / x ^ 4 := fun x hx ↦ by
    have hx0 := hne x hx
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      (Filter.eventuallyEq_of_mem (hI.mem_nhds hx) hy1_eq).deriv_eq]
    exact (((hasDerivAt_id x).const_mul (2 : ℝ)).fun_sub
      (hasDerivAt_const_div_pow 3 2 x hx0)).congr_deriv (by field_simp [hx0]; ring) |>.deriv
  have hseq : ∀ k : ℕ, ∃ c : ℝ, c ≠ 0 ∧
      (∀ x ∈ I, aimLambda lam₀ s₀ (k + 1) x = c / x ^ (k + 2)) ∧
      (∀ x ∈ I, aimS lam₀ s₀ (k + 1) x = -2 * c / x ^ (k + 3)) := by
    intro k; induction k with
    | zero =>
      refine ⟨6, by norm_num, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · have hx0 := hne x hx
        have h1 := hasDerivAt_const_div_pow 1 (-1) x hx0; simp only [pow_one] at h1
        rw [aimLambda_succ_apply, aimLambda_zero, aimS_zero, show lam₀ = fun t ↦ -1 / t from rfl,
          h1.deriv]; dsimp only [s₀]; field_simp [hx0]; ring
      · have hx0 := hne x hx
        rw [aimS_succ_apply, aimS_zero, aimLambda_zero, (hasDerivAt_const_div_pow 2 4 x hx0).deriv]
        dsimp only [lam₀, s₀]; field_simp [hx0]; ring
    | succ k ih =>
      obtain ⟨c, hc, ihL, ihS⟩ := ih
      refine ⟨-((k + 5 : ℕ) : ℝ) * c, mul_ne_zero (neg_ne_zero.mpr (by positivity)) hc,
        fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · have hx0 := hne x hx
        have hd : deriv (aimLambda lam₀ s₀ (k + 1)) x = -((k + 2 : ℕ) : ℝ) * c / x ^ (k + 3) := by
          rw [(Filter.eventuallyEq_of_mem (hI.mem_nhds hx) ihL).deriv_eq]
          exact (hasDerivAt_const_div_pow (k + 2) c x hx0).deriv
        rw [aimLambda_succ_apply, hd, ihL x hx, ihS x hx]; dsimp only [lam₀]
        push_cast; field_simp [hx0]; ring
      · have hx0 := hne x hx
        have hd : deriv (aimS lam₀ s₀ (k + 1)) x = ((k + 3 : ℕ) : ℝ) * (2 * c) / x ^ (k + 4) := by
          rw [(Filter.eventuallyEq_of_mem (hI.mem_nhds hx) ihS).deriv_eq]
          exact ((hasDerivAt_const_div_pow (k + 3) (-2 * c) x hx0).congr_deriv (by ring)).deriv
        rw [aimS_succ_apply, hd, ihL x hx]; dsimp only [s₀]; push_cast; field_simp [hx0]; ring
  have hy3_1 : deriv (iteratedDeriv 2 y) 1 = -24 := by
    have h2 := (hasDerivAt_const (1 : ℝ) 2).fun_add (hasDerivAt_const_div_pow 4 6 1 one_ne_zero)
    rw [(Filter.eventuallyEq_of_mem (hI.mem_nhds h1_mem) hy2_eq).deriv_eq, h2.deriv]; norm_num
  have hlam0_d1 : deriv (aimLambda lam₀ s₀ 0) 1 = 1 := by
    have h1 := hasDerivAt_const_div_pow 1 (-1) 1 one_ne_zero; simp only [pow_one] at h1
    rw [aimLambda_zero, show lam₀ = fun t ↦ -1 / t from rfl, h1.deriv]; norm_num
  refine ⟨hI, (contDiffOn_const (c := (-1 : ℝ))).div contDiffOn_id hne,
    (contDiffOn_const (c := (4 : ℝ))).div (contDiffOn_id.pow 2) fun x hx ↦
      pow_ne_zero 2 (hne x hx),
    (contDiffOn_id.pow 2).add ((contDiffOn_const (c := (1 : ℝ))).div (contDiffOn_id.pow 2)
      fun x hx ↦ pow_ne_zero 2 (hne x hx)),
    fun x hx ↦ div_ne_zero (by norm_num) (hne x hx),
    fun x hx ↦ ?_, fun m hm x hx ↦ ?_, ?_, ?_⟩
  · have hx0 := hne x hx; rw [hy2_eq x hx, hy1_eq x hx]; dsimp only [lam₀, s₀, y]
    field_simp [hx0]; ring
  · obtain ⟨c, hc, hL, hS⟩ := hseq (m - 1)
    have hL' := hL x hx; have hS' := hS x hx
    rw [show m - 1 + 1 = m by omega] at hL' hS'
    refine ⟨hL'.symm ▸ div_ne_zero hc (pow_ne_zero _ (hne x hx)), ?_⟩
    rw [hS', hL']; dsimp only [α]; field_simp [hne x hx, hc]; ring
  · rw [hy2_eq 1 h1_mem]; norm_num
  · rw [hy3_1, hy2_eq 1 h1_mem, hlam0_d1, aimLambda_zero]; norm_num [lam₀, α]

end Papers.arxiv_2303_03262
