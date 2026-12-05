module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pulak Swain and Akshay Kumar Ojha, "Robust Portfolio Optimization under Ambiguous Chance
Constraints", arXiv:2311.04598 (arXiv:2311.04598v1), https://arxiv.org/abs/2311.04598.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2311_04598.MeanAndBernsteinApprox

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Piecewise-Quadratic and Higher-Order Safe Approximations (`arXiv:2311.04598v1`, Sec. 4.2–4.3)

Formalization of Sections 4.2 and 4.3 (`\label{sec4.2}`) of Pulak Swain and Akshay Kumar Ojha,
*Robust Portfolio Optimization under Ambiguous Chance Constraints* (`arXiv:2311.04598v1`,
`template.tex`):

1. **Section 4.2 — Piecewise Quadratic Generating Function (`\label{lemma1}`, `\label{theorem3}`,
   `eq12a`–`eq22a`)**:
   - Exact sign-aware Lemma 1 (`lemma1_mean_bounds`, `lemma1_secondMoment_bounds`) and literal
     specialization (`lemma1_of_nonneg_shifts`).
   - Unconditional repaired QCQP safe convex approximation (`theorem3_qcqp_safe_approx`) and
     convexity (`theorem3_isSafeConvexApproximation`), plus the sharp specialization
     (`theorem3_eq22a_of_sign_conds`) recovering printed `eq22a` under
     `0 ≤ 1 + τ - μ0 ⬝ᵥ x`, `0 ≤ shifts j ⬝ᵥ x`, and `|L| ≤ U`.
2. **Section 4.3 — Higher-Order Extension (`eq22aa`–`eq22aaa`)**:
   - Componentwise `k`-th power expansion (`section4_3_higherOrder_loss_pow_eq`, `eq22aaa`) and
     degree-`k` (`1 ≤ k`) piecewise-power generating function safe approximation
     (`section4_3_higherOrder_safe_approx`).
3. **Non-degenerate intended-domain witnesses (`Fin 2` product measure)**:
   - Joint satisfiability of Theorems 1, 2, 3, and Section 4.3 on a genuine `Fin 2 → ℝ` product
     probability law with asymmetric nonzero shifts, positive variances, and interior portfolio
     weights (`exists_section4_intended_domain_witnesses`).

## Main declarations

- `Papers.«arxiv-2311.04598».lemma1_mean_bounds`,
  `Papers.«arxiv-2311.04598».lemma1_secondMoment_bounds`,
  `Papers.«arxiv-2311.04598».lemma1_of_nonneg_shifts`,
  `Papers.«arxiv-2311.04598».theorem3_qcqp_safe_approx`,
  `Papers.«arxiv-2311.04598».theorem3_eq22a_of_sign_conds`,
  `Papers.«arxiv-2311.04598».theorem3_isSafeConvexApproximation`.
- `Papers.«arxiv-2311.04598».section4_3_higherOrder_loss_pow_eq`,
  `Papers.«arxiv-2311.04598».section4_3_higherOrder_safe_approx`,
  `Papers.«arxiv-2311.04598».exists_section4_intended_domain_witnesses`.

## Source correspondence

Anchored to `template.tex` (Sections 4.2–4.3, lines 554–746):
- `\label{sec4.2}`, `\label{eq12a}`–`\label{eq22a}`, `\label{lemma1}`, `\label{theorem3}`:
  `lemma1_mean_bounds`, `lemma1_secondMoment_bounds`, `lemma1_of_nonneg_shifts`,
  `theorem3_qcqp_safe_approx`, `theorem3_eq22a_of_sign_conds`,
  `theorem3_isSafeConvexApproximation`.
- `\label{eq22aa}`, `\label{eq22aaa}`: `section4_3_higherOrder_loss_pow_eq`,
  `section4_3_higherOrder_safe_approx`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2311_04598

/-! ### 1. Piecewise Quadratic Generating Function (`\label{lemma1}`, `\label{theorem3}`) -/

section Theorem3Quadratic

variable {n : ℕ}

private lemma measurable_portfolioLoss_quad (μ0 : Fin n → ℝ) (shifts : Fin n → Fin n → ℝ)
    (τ : ℝ) (x : Fin n → ℝ) :
    Measurable (fun ζ : Fin n → ℝ ↦ portfolioLoss μ0 shifts τ x ζ) := by
  have heq : (fun ζ : Fin n → ℝ ↦ portfolioLoss μ0 shifts τ x ζ) =
      fun ζ ↦ (τ - μ0 ⬝ᵥ x) - ∑ j : Fin n, ((shifts j) ⬝ᵥ x) * ζ j :=
    funext (portfolioLoss_eq μ0 shifts τ x)
  rw [heq]
  exact measurable_const.sub
    (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j))

/-- Repaired Lemma 1 (`\label{lemma1}`), Part (i): exact sign-aware lower and upper bounds on
`E[∑ j, (shifts j ⬝ᵥ x) * ζ_j]` via `min`/`max` when `(shifts j ⬝ᵥ x)` may take negative values. -/
theorem lemma1_mean_bounds {P : Measure (Fin n → ℝ)} {mL mU s : Fin n → ℝ}
    (hP : P ∈ meanVarianceAmbiguitySet mL mU s)
    (shifts : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    (∑ j : Fin n, min (((shifts j) ⬝ᵥ x) * mL j) (((shifts j) ⬝ᵥ x) * mU j) ≤
      ∫ ζ : Fin n → ℝ, (∑ j : Fin n, ((shifts j) ⬝ᵥ x) * ζ j) ∂P) ∧
    (∫ ζ : Fin n → ℝ, (∑ j : Fin n, ((shifts j) ⬝ᵥ x) * ζ j) ∂P ≤
      ∑ j : Fin n, max (((shifts j) ⬝ᵥ x) * mL j) (((shifts j) ⬝ᵥ x) * mU j)) := by
  rw [mem_meanVarianceAmbiguitySet_iff] at hP
  rcases hP with ⟨_, _, hζ⟩
  have hint_sum : ∫ ζ : Fin n → ℝ, (∑ j : Fin n, ((shifts j) ⬝ᵥ x) * ζ j) ∂P =
      ∑ j : Fin n, ((shifts j) ⬝ᵥ x) * ∫ ζ : Fin n → ℝ, ζ j ∂P := by
    rw [integral_finsetSum _ fun j _ ↦ ((hζ j).1.integrable one_le_two).const_mul _]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  rw [hint_sum]
  refine ⟨Finset.sum_le_sum fun j _ ↦ ?_, Finset.sum_le_sum fun j _ ↦ ?_⟩
  · rcases le_or_gt 0 ((shifts j) ⬝ᵥ x) with hc | hc
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (hζ j).2.1 hc)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left (hζ j).2.2.1 hc.le)
  · rcases le_or_gt 0 ((shifts j) ⬝ᵥ x) with hc | hc
    · exact (mul_le_mul_of_nonneg_left (hζ j).2.2.1 hc).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left (hζ j).2.1 hc.le).trans (le_max_left _ _)

/-- Repaired Lemma 1 (`\label{lemma1}`), Part (ii): exact second-moment upper bound on
`E[(∑ j, (shifts j ⬝ᵥ x) * ζ_j)^2]` under `P ∈ meanVarianceAmbiguitySet mL mU s`, using
`max (L^2) (U^2)` over `[L, U]`. -/
theorem lemma1_secondMoment_bounds {P : Measure (Fin n → ℝ)} {mL mU s : Fin n → ℝ}
    (hP : P ∈ meanVarianceAmbiguitySet mL mU s)
    (shifts : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    ∫ ζ : Fin n → ℝ, (∑ j : Fin n, ((shifts j) ⬝ᵥ x) * ζ j) ^ 2 ∂P ≤
      max ((∑ j : Fin n, min (((shifts j) ⬝ᵥ x) * mL j) (((shifts j) ⬝ᵥ x) * mU j)) ^ 2)
          ((∑ j : Fin n, max (((shifts j) ⬝ᵥ x) * mL j) (((shifts j) ⬝ᵥ x) * mU j)) ^ 2) +
        ∑ j : Fin n, ((shifts j) ⬝ᵥ x) ^ 2 * s j ^ 2 := by
  have hP' := hP
  rw [mem_meanVarianceAmbiguitySet_iff] at hP'
  rcases hP' with ⟨hprob, hindep, hζ⟩
  have hsub := ChanceConstrained.integral_sq_weighted_sub_le (fun j ↦ (hζ j).1) hindep
    (fun j ↦ ⟨(hζ j).2.1, (hζ j).2.2.1⟩) (fun j ↦ (hζ j).2.2.2) 0 fun j ↦ (shifts j) ⬝ᵥ x
  have heq_lhs : (fun ζ : Fin n → ℝ ↦ ((0 : ℝ) - ∑ j : Fin n, ((shifts j) ⬝ᵥ x) * ζ j) ^ 2) =
      fun ζ ↦ (∑ j : Fin n, ((shifts j) ⬝ᵥ x) * ζ j) ^ 2 := by
    ext ζ; ring
  have h0l : (0 - ∑ j : Fin n, min (((shifts j) ⬝ᵥ x) * mL j) (((shifts j) ⬝ᵥ x) * mU j)) ^ 2 =
      (∑ j : Fin n, min (((shifts j) ⬝ᵥ x) * mL j) (((shifts j) ⬝ᵥ x) * mU j)) ^ 2 := by ring
  have h0u : (0 - ∑ j : Fin n, max (((shifts j) ⬝ᵥ x) * mL j) (((shifts j) ⬝ᵥ x) * mU j)) ^ 2 =
      (∑ j : Fin n, max (((shifts j) ⬝ᵥ x) * mL j) (((shifts j) ⬝ᵥ x) * mU j)) ^ 2 := by ring
  rw [heq_lhs, h0l, h0u] at hsub
  exact hsub

/-- Exact specialization of Lemma 1 (`\label{lemma1}`) recovering the literal printed inequalities
when `0 ≤ (shifts j) ⬝ᵥ x` and `0 ≤ mL j ≤ mU j` for all `j` (so both `L, U ≥ 0` and squaring
preserves order). -/
theorem lemma1_of_nonneg_shifts {P : Measure (Fin n → ℝ)} {mL mU s : Fin n → ℝ}
    (hP : P ∈ meanVarianceAmbiguitySet mL mU s)
    (shifts : Fin n → Fin n → ℝ) (x : Fin n → ℝ)
    (hc : ∀ j : Fin n, 0 ≤ (shifts j) ⬝ᵥ x)
    (hmL : ∀ j : Fin n, 0 ≤ mL j) :
    (∑ j : Fin n, ((shifts j) ⬝ᵥ x) * mL j ≤
        ∫ ζ : Fin n → ℝ, (∑ j : Fin n, ((shifts j) ⬝ᵥ x) * ζ j) ∂P ∧
      ∫ ζ : Fin n → ℝ, (∑ j : Fin n, ((shifts j) ⬝ᵥ x) * ζ j) ∂P ≤
        ∑ j : Fin n, ((shifts j) ⬝ᵥ x) * mU j) ∧
    (∑ j : Fin n, ((shifts j) ⬝ᵥ x) ^ 2 * Var[fun ζ : Fin n → ℝ ↦ ζ j; P] +
        (∑ j : Fin n, ((shifts j) ⬝ᵥ x) * mL j) ^ 2 ≤
        ∫ ζ : Fin n → ℝ, (∑ j : Fin n, ((shifts j) ⬝ᵥ x) * ζ j) ^ 2 ∂P ∧
      ∫ ζ : Fin n → ℝ, (∑ j : Fin n, ((shifts j) ⬝ᵥ x) * ζ j) ^ 2 ∂P ≤
        ∑ j : Fin n, ((shifts j) ⬝ᵥ x) ^ 2 * s j ^ 2 +
          (∑ j : Fin n, ((shifts j) ⬝ᵥ x) * mU j) ^ 2) := by
  have hmean := lemma1_mean_bounds hP shifts x
  rw [mem_meanVarianceAmbiguitySet_iff] at hP
  rcases hP with ⟨hprob, hindep, hζ⟩
  have hmin : ∑ j : Fin n, min (((shifts j) ⬝ᵥ x) * mL j) (((shifts j) ⬝ᵥ x) * mU j) =
      ∑ j : Fin n, ((shifts j) ⬝ᵥ x) * mL j :=
    Finset.sum_congr rfl fun j _ ↦
      min_eq_left (mul_le_mul_of_nonneg_left ((hζ j).2.1.trans (hζ j).2.2.1) (hc j))
  have hmax : ∑ j : Fin n, max (((shifts j) ⬝ᵥ x) * mL j) (((shifts j) ⬝ᵥ x) * mU j) =
      ∑ j : Fin n, ((shifts j) ⬝ᵥ x) * mU j :=
    Finset.sum_congr rfl fun j _ ↦
      max_eq_right (mul_le_mul_of_nonneg_left ((hζ j).2.1.trans (hζ j).2.2.1) (hc j))
  rw [hmin, hmax] at hmean
  have hsq := ChanceConstrained.integral_sq_sub_weighted_eq (fun j ↦ (hζ j).1) hindep 0
    fun j ↦ (shifts j) ⬝ᵥ x
  have heq_lhs : (fun ζ : Fin n → ℝ ↦ ((0 : ℝ) - ∑ j : Fin n, ((shifts j) ⬝ᵥ x) * ζ j) ^ 2) =
      fun ζ ↦ (∑ j : Fin n, ((shifts j) ⬝ᵥ x) * ζ j) ^ 2 := by
    ext ζ; ring
  have heq_mean : (0 - ∑ j : Fin n, ((shifts j) ⬝ᵥ x) * ∫ ζ : Fin n → ℝ, ζ j ∂P) ^ 2 =
      (∑ j : Fin n, ((shifts j) ⬝ᵥ x) * ∫ ζ : Fin n → ℝ, ζ j ∂P) ^ 2 := by ring
  rw [heq_lhs, heq_mean] at hsq
  have hint_sum : ∫ ζ : Fin n → ℝ, (∑ j : Fin n, ((shifts j) ⬝ᵥ x) * ζ j) ∂P =
      ∑ j : Fin n, ((shifts j) ⬝ᵥ x) * ∫ ζ : Fin n → ℝ, ζ j ∂P := by
    rw [integral_finsetSum _ fun j _ ↦ ((hζ j).1.integrable one_le_two).const_mul _]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  have hL_nn : 0 ≤ ∑ j : Fin n, ((shifts j) ⬝ᵥ x) * mL j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hc j) (hmL j)
  have hEY_ge : ∑ j : Fin n, ((shifts j) ⬝ᵥ x) * mL j ≤
      ∑ j : Fin n, ((shifts j) ⬝ᵥ x) * ∫ ζ : Fin n → ℝ, ζ j ∂P := by
    simpa [hint_sum] using hmean.1
  have hEY_le : ∑ j : Fin n, ((shifts j) ⬝ᵥ x) * ∫ ζ : Fin n → ℝ, ζ j ∂P ≤
      ∑ j : Fin n, ((shifts j) ⬝ᵥ x) * mU j := by
    simpa [hint_sum] using hmean.2
  have hEY_sq_ge : (∑ j : Fin n, ((shifts j) ⬝ᵥ x) * mL j) ^ 2 ≤
      (∑ j : Fin n, ((shifts j) ⬝ᵥ x) * ∫ ζ : Fin n → ℝ, ζ j ∂P) ^ 2 :=
    pow_le_pow_left₀ hL_nn hEY_ge 2
  have hEY_sq_le : (∑ j : Fin n, ((shifts j) ⬝ᵥ x) * ∫ ζ : Fin n → ℝ, ζ j ∂P) ^ 2 ≤
      (∑ j : Fin n, ((shifts j) ⬝ᵥ x) * mU j) ^ 2 :=
    pow_le_pow_left₀ (hL_nn.trans hEY_ge) hEY_le 2
  have hvar_le : ∑ j : Fin n, ((shifts j) ⬝ᵥ x) ^ 2 * Var[fun ζ : Fin n → ℝ ↦ ζ j; P] ≤
      ∑ j : Fin n, ((shifts j) ⬝ᵥ x) ^ 2 * s j ^ 2 :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hζ j).2.2.2 (sq_nonneg _)
  exact ⟨hmean, ⟨by linarith [hsq, hEY_sq_ge], by linarith [hsq, hEY_sq_le, hvar_le]⟩⟩

/-- Repaired Theorem 3 (`\label{theorem3}`, unconditional QCQP form):
Without any sign restrictions on `1 + τ - μ0 ⬝ᵥ x`, `(shifts j) ⬝ᵥ x`, or `mL`/`mU`, the convex
QCQP inequality
`max ((1 + τ - μ0 ⬝ᵥ x - L)^2) ((1 + τ - μ0 ⬝ᵥ x - U)^2) + ∑ ((shifts j ⬝ᵥ x)^2 * s_j^2) ≤ 1 - β`
is a sound safe convex approximation to the ambiguous chance-constrained portfolio model
`(\ref{eq4})` over `Pset ⊆ meanVarianceAmbiguitySet mL mU s`. -/
theorem theorem3_qcqp_safe_approx {mL mU s : Fin n → ℝ}
    {Pset : Set (Measure (Fin n → ℝ))} (hPset : Pset ⊆ meanVarianceAmbiguitySet mL mU s)
    (μ0 : Fin n → ℝ) (shifts : Fin n → Fin n → ℝ) (τ β : ℝ)
    {x : Fin n → ℝ} (hx : x ∈ portfolioSimplex n)
    (hle :
      max ((1 + τ - μ0 ⬝ᵥ x -
            ∑ j : Fin n, min (((shifts j) ⬝ᵥ x) * mL j) (((shifts j) ⬝ᵥ x) * mU j)) ^ 2)
          ((1 + τ - μ0 ⬝ᵥ x -
            ∑ j : Fin n, max (((shifts j) ⬝ᵥ x) * mL j) (((shifts j) ⬝ᵥ x) * mU j)) ^ 2) +
        ∑ j : Fin n, ((shifts j) ⬝ᵥ x) ^ 2 * s j ^ 2 ≤ 1 - β) :
    IsAmbiguousPortfolioFeasible Pset μ0 shifts τ β x := by
  have hprob : ∀ P ∈ Pset, IsProbabilityMeasure P := fun P hP ↦ (hPset hP).1
  refine (isAmbiguousPortfolioFeasible_iff_isDRJCCFeasible Pset μ0 shifts τ β x).mpr ⟨hx, ?_⟩
  refine ChanceConstrained.isDRJCCFeasible_of_forall_measureReal_pos_le hprob
    (fun P _ y ↦ (measurableSet_le (measurable_portfolioLoss_quad μ0 shifts τ y)
      measurable_const).nullMeasurableSet)
    fun P hP ↦ ?_
  have hmem := hPset hP
  rw [mem_meanVarianceAmbiguitySet_iff] at hmem
  rcases hmem with ⟨_, hindep, hζ⟩
  have hbound := ChanceConstrained.measureReal_pos_le_of_mean_variance_bounds
    (fun j ↦ (hζ j).1) hindep (fun j ↦ ⟨(hζ j).2.1, (hζ j).2.2.1⟩) (fun j ↦ (hζ j).2.2.2)
    (τ - μ0 ⬝ᵥ x) (fun j ↦ (shifts j) ⬝ᵥ x)
    (by
      have h1 : 1 + (τ - μ0 ⬝ᵥ x) -
          ∑ j : Fin n, min (((shifts j) ⬝ᵥ x) * mL j) (((shifts j) ⬝ᵥ x) * mU j) =
          1 + τ - μ0 ⬝ᵥ x -
          ∑ j : Fin n, min (((shifts j) ⬝ᵥ x) * mL j) (((shifts j) ⬝ᵥ x) * mU j) := by ring
      have h2 : 1 + (τ - μ0 ⬝ᵥ x) -
          ∑ j : Fin n, max (((shifts j) ⬝ᵥ x) * mL j) (((shifts j) ⬝ᵥ x) * mU j) =
          1 + τ - μ0 ⬝ᵥ x -
          ∑ j : Fin n, max (((shifts j) ⬝ᵥ x) * mL j) (((shifts j) ⬝ᵥ x) * mU j) := by ring
      simpa [h1, h2] using hle)
  have heq : {ζ : Fin n → ℝ | 0 < portfolioLoss μ0 shifts τ x ζ} =
      {ζ : Fin n → ℝ | 0 < (τ - μ0 ⬝ᵥ x) - ∑ j : Fin n, ((shifts j) ⬝ᵥ x) * ζ j} := by
    ext ζ; simp only [Set.mem_ofPred_eq, portfolioLoss_eq]
  rw [heq]
  exact hbound

/-- Exact algebraic specialization of `theorem3_qcqp_safe_approx` to the printed `eq22a` / Theorem 3
inequality under its sharp missing side conditions:
(1) `0 ≤ 1 + τ - μ0 ⬝ᵥ x`,
(2) `0 ≤ (shifts j) ⬝ᵥ x` for all `j`, and
(3) `|∑ j, ((shifts j) ⬝ᵥ x) * mL j| ≤ ∑ j, ((shifts j) ⬝ᵥ x) * mU j` (note that whenever
`mL j = -mU j ≤ 0` and `0 ≤ (shifts j) ⬝ᵥ x`, condition (3) holds with equality!). -/
theorem theorem3_eq22a_of_sign_conds {mL mU s : Fin n → ℝ}
    {Pset : Set (Measure (Fin n → ℝ))} (hPset : Pset ⊆ meanVarianceAmbiguitySet mL mU s)
    (hPU_le : ∀ j : Fin n, mL j ≤ mU j)
    (μ0 : Fin n → ℝ) (shifts : Fin n → Fin n → ℝ) (τ β : ℝ)
    {x : Fin n → ℝ} (hx : x ∈ portfolioSimplex n)
    (ha : 0 ≤ 1 + τ - μ0 ⬝ᵥ x)
    (hc : ∀ j : Fin n, 0 ≤ (shifts j) ⬝ᵥ x)
    (hLU : |∑ j : Fin n, ((shifts j) ⬝ᵥ x) * mL j| ≤ ∑ j : Fin n, ((shifts j) ⬝ᵥ x) * mU j)
    (hle :
      (1 + τ - μ0 ⬝ᵥ x) ^ 2 +
        ∑ j : Fin n, ((shifts j) ⬝ᵥ x) ^ 2 * s j ^ 2 +
        (∑ j : Fin n, ((shifts j) ⬝ᵥ x) * mU j) ^ 2 -
        2 * (1 + τ - μ0 ⬝ᵥ x) * (∑ j : Fin n, ((shifts j) ⬝ᵥ x) * mL j) ≤ 1 - β) :
    IsAmbiguousPortfolioFeasible Pset μ0 shifts τ β x := by
  let a : ℝ := 1 + τ - μ0 ⬝ᵥ x
  let L : ℝ := ∑ j : Fin n, ((shifts j) ⬝ᵥ x) * mL j
  let U : ℝ := ∑ j : Fin n, ((shifts j) ⬝ᵥ x) * mU j
  have hmin : ∑ j : Fin n, min (((shifts j) ⬝ᵥ x) * mL j) (((shifts j) ⬝ᵥ x) * mU j) = L :=
    Finset.sum_congr rfl fun j _ ↦ min_eq_left (mul_le_mul_of_nonneg_left (hPU_le j) (hc j))
  have hmax : ∑ j : Fin n, max (((shifts j) ⬝ᵥ x) * mL j) (((shifts j) ⬝ᵥ x) * mU j) = U :=
    Finset.sum_congr rfl fun j _ ↦ max_eq_right (mul_le_mul_of_nonneg_left (hPU_le j) (hc j))
  have hLU_le : L ≤ U := (le_abs_self L).trans hLU
  have hLsq_le_Usq : L ^ 2 ≤ U ^ 2 := by
    have hU_nn : 0 ≤ U := (abs_nonneg L).trans hLU
    rw [← sq_abs L, ← sq_abs U]
    exact pow_le_pow_left₀ (abs_nonneg L) (by simpa [abs_of_nonneg hU_nn] using hLU) 2
  have hmax_le : max ((a - L) ^ 2) ((a - U) ^ 2) ≤ a ^ 2 + U ^ 2 - 2 * a * L := by
    refine max_le ?_ ?_
    · nlinarith [hLsq_le_Usq]
    · have h2aL : -2 * a * U ≤ -2 * a * L := by
        have h : 0 ≤ 2 * a * (U - L) := mul_nonneg (by linarith) (sub_nonneg.mpr hLU_le)
        linarith
      linarith [show (a - U) ^ 2 = a ^ 2 + U ^ 2 - 2 * a * U by ring]
  refine theorem3_qcqp_safe_approx hPset μ0 shifts τ β hx ?_
  rw [hmin, hmax]
  exact (add_le_add_left hmax_le _).trans_eq (by ring) |>.trans hle

private lemma real_sq_combo_le (t₁ t₂ a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * t₁ + b * t₂) ^ 2 ≤ a * t₁ ^ 2 + b * t₂ ^ 2 := by
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  have ha1 : 0 ≤ a * (1 - a) := mul_nonneg ha hb
  have hsq : 0 ≤ a * (1 - a) * (t₁ - t₂) ^ 2 := mul_nonneg ha1 (sq_nonneg _)
  linarith [show (a * t₁ + (1 - a) * t₂) ^ 2 =
      a * t₁ ^ 2 + (1 - a) * t₂ ^ 2 - a * (1 - a) * (t₁ - t₂) ^ 2 by ring]

/-- Convexity and soundness (`\label{def5}`) of the unconditional Theorem 3 QCQP safe
approximation `theorem3_qcqp_safe_approx` on `portfolioSimplex n`. -/
theorem theorem3_isSafeConvexApproximation {mL mU s : Fin n → ℝ}
    {Pset : Set (Measure (Fin n → ℝ))} (hPset : Pset ⊆ meanVarianceAmbiguitySet mL mU s)
    (μ0 : Fin n → ℝ) (shifts : Fin n → Fin n → ℝ) (τ β : ℝ) :
    IsSafeConvexApproximation Pset μ0 shifts τ β
      {p : (Fin n → ℝ) × (Fin 1 → ℝ) | p.1 ∈ portfolioSimplex n ∧
        max ((1 + τ - μ0 ⬝ᵥ p.1 -
              ∑ j : Fin n, min (((shifts j) ⬝ᵥ p.1) * mL j) (((shifts j) ⬝ᵥ p.1) * mU j)) ^ 2)
            ((1 + τ - μ0 ⬝ᵥ p.1 -
              ∑ j : Fin n, max (((shifts j) ⬝ᵥ p.1) * mL j) (((shifts j) ⬝ᵥ p.1) * mU j)) ^ 2) +
          ∑ j : Fin n, ((shifts j) ⬝ᵥ p.1) ^ 2 * s j ^ 2 ≤ 1 - β} := by
  refine ⟨?_, fun x _ ⟨hx, hle⟩ ↦ theorem3_qcqp_safe_approx hPset μ0 shifts τ β hx hle⟩
  rintro ⟨x₁, v₁⟩ ⟨hx₁, h₁⟩ ⟨x₂, v₂⟩ ⟨hx₂, h₂⟩ a b ha hb hab
  refine ⟨convex_portfolioSimplex n hx₁ hx₂ ha hb hab, ?_⟩
  let x := a • x₁ + b • x₂
  let fL : (Fin n → ℝ) → ℝ :=
    fun y ↦ 1 + τ - μ0 ⬝ᵥ y -
      ∑ j : Fin n, min (((shifts j) ⬝ᵥ y) * mL j) (((shifts j) ⬝ᵥ y) * mU j)
  let fU : (Fin n → ℝ) → ℝ :=
    fun y ↦ 1 + τ - μ0 ⬝ᵥ y -
      ∑ j : Fin n, max (((shifts j) ⬝ᵥ y) * mL j) (((shifts j) ⬝ᵥ y) * mU j)
  have hshift_combo : ∀ j : Fin n, (shifts j) ⬝ᵥ x =
      a * ((shifts j) ⬝ᵥ x₁) + b * ((shifts j) ⬝ᵥ x₂) := fun j ↦ by
    simp only [x, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hf_combo : fL x ≤ a * fL x₁ + b * fL x₂ ∧ a * fU x₁ + b * fU x₂ ≤ fU x := by
    have hmu : 1 + τ - μ0 ⬝ᵥ x = a * (1 + τ - μ0 ⬝ᵥ x₁) + b * (1 + τ - μ0 ⬝ᵥ x₂) := by
      simp only [x, dotProduct_add, dotProduct_smul, smul_eq_mul]
      calc
        1 + τ - (a * (μ0 ⬝ᵥ x₁) + b * (μ0 ⬝ᵥ x₂))
            = (a + b) * (1 + τ) - (a * (μ0 ⬝ᵥ x₁) + b * (μ0 ⬝ᵥ x₂)) := by rw [hab, one_mul]
        _ = a * (1 + τ - μ0 ⬝ᵥ x₁) + b * (1 + τ - μ0 ⬝ᵥ x₂) := by ring
    have hmin_ge : ∑ j : Fin n, (a * min (((shifts j) ⬝ᵥ x₁) * mL j) (((shifts j) ⬝ᵥ x₁) * mU j) +
          b * min (((shifts j) ⬝ᵥ x₂) * mL j) (((shifts j) ⬝ᵥ x₂) * mU j)) ≤
        ∑ j : Fin n, min (((shifts j) ⬝ᵥ x) * mL j) (((shifts j) ⬝ᵥ x) * mU j) := by
      refine Finset.sum_le_sum fun j _ ↦ le_min ?_ ?_
      · rw [hshift_combo j, add_mul]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (min_le_left _ _) ha |>.trans_eq (by ring))
          (mul_le_mul_of_nonneg_left (min_le_left _ _) hb |>.trans_eq (by ring))
      · rw [hshift_combo j, add_mul]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (min_le_right _ _) ha |>.trans_eq (by ring))
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hb |>.trans_eq (by ring))
    have hmax_le : ∑ j : Fin n, max (((shifts j) ⬝ᵥ x) * mL j) (((shifts j) ⬝ᵥ x) * mU j) ≤
        ∑ j : Fin n, (a * max (((shifts j) ⬝ᵥ x₁) * mL j) (((shifts j) ⬝ᵥ x₁) * mU j) +
          b * max (((shifts j) ⬝ᵥ x₂) * mL j) (((shifts j) ⬝ᵥ x₂) * mU j)) := by
      refine Finset.sum_le_sum fun j _ ↦ max_le ?_ ?_
      · rw [hshift_combo j, add_mul]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (le_max_left _ _) ha |>.trans_eq' (by ring))
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hb |>.trans_eq' (by ring))
      · rw [hshift_combo j, add_mul]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (le_max_right _ _) ha |>.trans_eq' (by ring))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hb |>.trans_eq' (by ring))
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hmin_ge hmax_le
    exact ⟨by dsimp [fL]; linarith, by dsimp [fU]; linarith⟩
  have hf_ord : ∀ y, fU y ≤ fL y := fun y ↦ by
    dsimp [fL, fU]
    have hsum : ∑ j : Fin n, min (((shifts j) ⬝ᵥ y) * mL j) (((shifts j) ⬝ᵥ y) * mU j) ≤
        ∑ j : Fin n, max (((shifts j) ⬝ᵥ y) * mL j) (((shifts j) ⬝ᵥ y) * mU j) :=
      Finset.sum_le_sum fun j _ ↦ (min_le_left _ _).trans (le_max_left _ _)
    linarith
  have hmax_sq : max (fL x ^ 2) (fU x ^ 2) ≤
      a * max (fL x₁ ^ 2) (fU x₁ ^ 2) + b * max (fL x₂ ^ 2) (fU x₂ ^ 2) := by
    have hsq : ∀ z : ℝ, (a * fU x₁ + b * fU x₂ ≤ z ∧ z ≤ a * fL x₁ + b * fL x₂) →
        z ^ 2 ≤ a * max (fL x₁ ^ 2) (fU x₁ ^ 2) + b * max (fL x₂ ^ 2) (fU x₂ ^ 2) := fun z hz ↦ by
      have hcomb_bound : (a * fL x₁ + b * fL x₂) ^ 2 ≤
          a * max (fL x₁ ^ 2) (fU x₁ ^ 2) + b * max (fL x₂ ^ 2) (fU x₂ ^ 2) ∧
          (a * fU x₁ + b * fU x₂) ^ 2 ≤
          a * max (fL x₁ ^ 2) (fU x₁ ^ 2) + b * max (fL x₂ ^ 2) (fU x₂ ^ 2) := by
        constructor
        · exact (real_sq_combo_le (fL x₁) (fL x₂) a b ha hb hab).trans (add_le_add
            (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
            (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
        · exact (real_sq_combo_le (fU x₁) (fU x₂) a b ha hb hab).trans (add_le_add
            (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hb))
      rcases le_or_gt 0 z with hz0 | hz0
      · exact (pow_le_pow_left₀ hz0 hz.2 2).trans hcomb_bound.1
      · have hle_neg : -z ≤ -(a * fU x₁ + b * fU x₂) := neg_le_neg hz.1
        have hsq' : z ^ 2 ≤ (a * fU x₁ + b * fU x₂) ^ 2 := by
          have : (-z) ^ 2 ≤ (-(a * fU x₁ + b * fU x₂)) ^ 2 :=
            pow_le_pow_left₀ (neg_pos.mpr hz0).le hle_neg 2
          nlinarith [this]
        exact hsq'.trans hcomb_bound.2
    have hlow_L : a * fU x₁ + b * fU x₂ ≤ fL x := hf_combo.2.trans (hf_ord x)
    exact max_le (hsq (fL x) ⟨hlow_L, hf_combo.1⟩)
      (hsq (fU x) ⟨hf_combo.2, (hf_ord x).trans hf_combo.1⟩)
  have hvar_sq : ∑ j : Fin n, ((shifts j) ⬝ᵥ x) ^ 2 * s j ^ 2 ≤
      a * ∑ j : Fin n, ((shifts j) ⬝ᵥ x₁) ^ 2 * s j ^ 2 +
      b * ∑ j : Fin n, ((shifts j) ⬝ᵥ x₂) ^ 2 * s j ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [hshift_combo j]
    have hq := real_sq_combo_le ((shifts j) ⬝ᵥ x₁) ((shifts j) ⬝ᵥ x₂) a b ha hb hab
    nlinarith [mul_le_mul_of_nonneg_right hq (sq_nonneg (s j))]
  change max (fL x ^ 2) (fU x ^ 2) + ∑ j : Fin n, ((shifts j) ⬝ᵥ x) ^ 2 * s j ^ 2 ≤ 1 - β
  change max (fL x₁ ^ 2) (fU x₁ ^ 2) + ∑ j : Fin n, ((shifts j) ⬝ᵥ x₁) ^ 2 * s j ^ 2 ≤ 1 - β at h₁
  change max (fL x₂ ^ 2) (fU x₂ ^ 2) + ∑ j : Fin n, ((shifts j) ⬝ᵥ x₂) ^ 2 * s j ^ 2 ≤ 1 - β at h₂
  have h12 : a * (max (fL x₁ ^ 2) (fU x₁ ^ 2) + ∑ j : Fin n, ((shifts j) ⬝ᵥ x₁) ^ 2 * s j ^ 2) +
      b * (max (fL x₂ ^ 2) (fU x₂ ^ 2) + ∑ j : Fin n, ((shifts j) ⬝ᵥ x₂) ^ 2 * s j ^ 2) ≤
      1 - β := by
    calc
      a * (max (fL x₁ ^ 2) (fU x₁ ^ 2) + ∑ j : Fin n, ((shifts j) ⬝ᵥ x₁) ^ 2 * s j ^ 2) +
          b * (max (fL x₂ ^ 2) (fU x₂ ^ 2) + ∑ j : Fin n, ((shifts j) ⬝ᵥ x₂) ^ 2 * s j ^ 2)
          ≤ a * (1 - β) + b * (1 - β) :=
            add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)
      _ = 1 - β := by rw [← add_mul, hab, one_mul]
  linarith [hmax_sq, hvar_sq, h12]

end Theorem3Quadratic

/-! ### 2. Higher-Order Extension (Section 4.3, `eq22aa`–`eq22aaa`) -/

section HigherOrder

variable {n : ℕ}

/-- Componentwise `k`-th power expansion (`\label{eq22aaa}`):
`(1 + τ - μ(ζ)^T x)^k = ((1 + τ - μ0^T x) - ∑ j, (shifts j ⬝ᵥ x) * ζ_j)^k`. -/
theorem section4_3_higherOrder_loss_pow_eq (k : ℕ) (μ0 : Fin n → ℝ)
    (shifts : Fin n → Fin n → ℝ) (τ : ℝ) (x ζ : Fin n → ℝ) :
    (1 + portfolioLoss μ0 shifts τ x ζ) ^ k =
      ((1 + τ - μ0 ⬝ᵥ x) - ∑ j : Fin n, ((shifts j) ⬝ᵥ x) * ζ j) ^ k := by
  congr 1
  rw [portfolioLoss_eq]
  ring

/-- Higher-order generating-function safe approximation (Section 4.3, `eq22aa`–`eq22aaa`):
for any integer order `k ≥ 1`, `ChanceConstrained.piecewisePowGenFun k` is a Nemirovski–Shapiro
generating function, so `∫ piecewisePowGenFun k (τ - μ(ζ)^T x) ∂P ≤ 1 - β` across `P ∈ Pset`
guarantees ambiguous chance-constraint feasibility `IsAmbiguousPortfolioFeasible`. -/
theorem section4_3_higherOrder_safe_approx {k : ℕ} (hk : 1 ≤ k)
    {Pset : Set (Measure (Fin n → ℝ))} (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P)
    (μ0 : Fin n → ℝ) (shifts : Fin n → Fin n → ℝ) (τ β : ℝ)
    {x : Fin n → ℝ} (hx : x ∈ portfolioSimplex n)
    (hint : ∀ P ∈ Pset,
      Integrable (fun ζ ↦ ChanceConstrained.piecewisePowGenFun k (portfolioLoss μ0 shifts τ x ζ)) P)
    (hle : ∀ P ∈ Pset,
      ∫ ζ, ChanceConstrained.piecewisePowGenFun k (portfolioLoss μ0 shifts τ x ζ) ∂P ≤ 1 - β) :
    IsAmbiguousPortfolioFeasible Pset μ0 shifts τ β x :=
  prop1_safe_approx (ChanceConstrained.isGeneratingFunction_piecewisePowGenFun hk) hprob
    μ0 shifts τ β hx hint (ψPlus := fun P x' ↦
      ∫ ζ, ChanceConstrained.piecewisePowGenFun k (portfolioLoss μ0 shifts τ x' ζ) ∂P)
    (fun _ _ ↦ le_rfl) hle

end HigherOrder

/-! ### 3. Intended-Domain Joint Non-Vacuity Witnesses (`Fin 2`) -/

section Witnesses

private lemma twoPoint_measure_isProbability (a b : ℝ) :
    IsProbabilityMeasure
      ((1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b) := by
  constructor
  simp [add_apply, smul_apply, smul_eq_mul, ENNReal.inv_two_add_inv_two]

private lemma half_ennreal_ne_zero : (1 / 2 : ℝ≥0∞) ≠ 0 := by norm_num

private lemma half_ennreal_ne_top : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by norm_num

private lemma memLp_twoPoint (a b : ℝ) :
    MemLp (id : ℝ → ℝ) 2
      ((1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b) := by
  let ν := (1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b
  have hfin_a : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac a) := ⟨by simp [smul_apply]⟩
  have hfin_b : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac b) := ⟨by simp [smul_apply]⟩
  have hint2 : Integrable (fun x : ℝ ↦ ‖x‖ ^ 2) ν := by
    refine Integrable.add_measure ?_ ?_
    · rw [integrable_smul_measure half_ennreal_ne_zero half_ennreal_ne_top]
      exact integrable_dirac (by simp)
    · rw [integrable_smul_measure half_ennreal_ne_zero half_ennreal_ne_top]
      exact integrable_dirac (by simp)
  exact (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr hint2

private lemma integrable_twoPoint (a b : ℝ) (f : ℝ → ℝ) :
    Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b) := by
  have hfin_a : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac a) := ⟨by simp [smul_apply]⟩
  have hfin_b : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac b) := ⟨by simp [smul_apply]⟩
  refine Integrable.add_measure ?_ ?_
  · rw [integrable_smul_measure half_ennreal_ne_zero half_ennreal_ne_top]
    exact integrable_dirac (by simp)
  · rw [integrable_smul_measure half_ennreal_ne_zero half_ennreal_ne_top]
    exact integrable_dirac (by simp)

private lemma integral_twoPoint (a b : ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂((1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b) =
      (f a + f b) / 2 := by
  have hfin_a : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac a) := ⟨by simp [smul_apply]⟩
  have hfin_b : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac b) := ⟨by simp [smul_apply]⟩
  have hint_a : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac a) := by
    rw [integrable_smul_measure half_ennreal_ne_zero half_ennreal_ne_top]
    exact integrable_dirac (by simp)
  have hint_b : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac b) := by
    rw [integrable_smul_measure half_ennreal_ne_zero half_ennreal_ne_top]
    exact integrable_dirac (by simp)
  rw [integral_add_measure hint_a hint_b, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp
  ring

private lemma variance_twoPoint (a b : ℝ) :
    Var[id; ((1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b)] =
      (a - b) ^ 2 / 4 := by
  let ν := (1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b
  have : IsProbabilityMeasure ν := twoPoint_measure_isProbability a b
  rw [variance_eq_sub (memLp_twoPoint a b)]
  have hsq : ∫ x : ℝ, (id x) ^ 2 ∂ν = (a ^ 2 + b ^ 2) / 2 := integral_twoPoint a b (fun x ↦ x ^ 2)
  have hm : ∫ x : ℝ, id x ∂ν = (a + b) / 2 := integral_twoPoint a b id
  simp only [Pi.pow_apply] at hsq ⊢
  rw [hsq, hm]
  ring

/-- Non-degenerate intended-domain witness establishing joint consistency of Theorems 1, 2, 3, and
Section 4.3 on a genuine `Fin 2 → ℝ` independent product probability law (`ν₀ ⊗ ν₁`) with
asymmetric mean bounds `mL = ![-0.1, -0.1]`, `mU = ![0.2, 0.2]`, nonzero variances, nonzero
shifts, nonzero target `τ = 1.5`, reliability `β = 0.5`, and interior portfolio `![0.5, 0.5]`. -/
theorem exists_section4_intended_domain_witnesses :
    ∃ (P : Measure (Fin 2 → ℝ)) (μ0 : Fin 2 → ℝ) (shifts : Fin 2 → Fin 2 → ℝ)
      (mL mU s : Fin 2 → ℝ) (M : Fin 2 → ℝ → ℝ) (x : Fin 2 → ℝ),
      P ∈ firstMomentAmbiguitySet mL mU ∧
      P ∈ mgfAmbiguitySet M ∧
      P ∈ meanVarianceAmbiguitySet mL mU s ∧
      x ∈ portfolioSimplex 2 ∧
      (∀ j t, 0 < M j t) ∧
      (Real.exp (1.5 - μ0 ⬝ᵥ x) * ∏ j : Fin 2, M j (-((shifts j) ⬝ᵥ x)) ≤ 1 - 0.5) ∧
      (1 + 1.5 - μ0 ⬝ᵥ x - ∑ j : Fin 2, ((shifts j) ⬝ᵥ x) * mL j ≤ 1 - 0.5) ∧
      ((1 + 1.5 - μ0 ⬝ᵥ x) ^ 2 +
          ∑ j : Fin 2, ((shifts j) ⬝ᵥ x) ^ 2 * s j ^ 2 +
          (∑ j : Fin 2, ((shifts j) ⬝ᵥ x) * mU j) ^ 2 -
          2 * (1 + 1.5 - μ0 ⬝ᵥ x) * (∑ j : Fin 2, ((shifts j) ⬝ᵥ x) * mL j) ≤ 1 - 0.5) ∧
      IsAmbiguousPortfolioFeasible {P} μ0 shifts 1.5 0.5 x := by
  let ν₀ : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac 0.2
  let ν₁ : Measure ℝ :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac (-0.1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac 0.1
  let ν : Fin 2 → Measure ℝ := ![ν₀, ν₁]
  have hν_prob : ∀ j : Fin 2, IsProbabilityMeasure (ν j) := fun j ↦ by
    fin_cases j
    · exact twoPoint_measure_isProbability 0 0.2
    · exact twoPoint_measure_isProbability (-0.1) 0.1
  let P : Measure (Fin 2 → ℝ) := Measure.pi ν
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let μ0 : Fin 2 → ℝ := ![2.7, 2.1]
  let shifts : Fin 2 → Fin 2 → ℝ := ![![0.4, 0.2], ![0.1, 0.3]]
  let mL : Fin 2 → ℝ := ![-0.1, -0.1]
  let mU : Fin 2 → ℝ := ![0.2, 0.2]
  let s : Fin 2 → ℝ := ![0.2, 0.2]
  let M : Fin 2 → ℝ → ℝ := fun j t ↦
    if j = 0 then (1 + Real.exp (0.2 * t)) / 2 else (Real.exp (-0.1 * t) + Real.exp (0.1 * t)) / 2
  let x : Fin 2 → ℝ := ![0.5, 0.5]
  have hindep : iIndepFun (fun j (ζ : Fin 2 → ℝ) ↦ ζ j) P :=
    ProbabilityTheory.iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hmp : ∀ j : Fin 2, MeasurePreserving (fun ζ : Fin 2 → ℝ ↦ ζ j) P (ν j) :=
    fun j ↦ MeasureTheory.measurePreserving_eval ν j
  have hmap : ∀ j : Fin 2, Measure.map (fun ζ : Fin 2 → ℝ ↦ ζ j) P = ν j :=
    fun j ↦ (hmp j).map_eq
  have hint_coord : ∀ j : Fin 2, Integrable (fun ζ : Fin 2 → ℝ ↦ ζ j) P := fun j ↦ by
    fin_cases j
    · exact (hmp 0).integrable_comp_of_integrable (integrable_twoPoint 0 0.2 id)
    · exact (hmp 1).integrable_comp_of_integrable (integrable_twoPoint (-0.1) 0.1 id)
  have hmean : ∀ j : Fin 2, (∫ ζ : Fin 2 → ℝ, ζ j ∂P) = if j = 0 then 0.1 else 0 := fun j ↦ by
    have hcomp : ∫ ζ : Fin 2 → ℝ, ζ j ∂P = ∫ y : ℝ, y ∂(ν j) := by
      have him := integral_map (μ := P) (φ := fun ζ : Fin 2 → ℝ ↦ ζ j) (f := (id : ℝ → ℝ))
        (measurable_pi_apply j).aemeasurable aestronglyMeasurable_id
      rw [hmap j] at him
      exact him.symm
    rw [hcomp]
    fin_cases j
    · change ∫ y : ℝ, y ∂ν₀ = 0.1
      rw [integral_twoPoint]; norm_num
    · change ∫ y : ℝ, y ∂ν₁ = 0
      rw [integral_twoPoint]; norm_num
  have hmemLp : ∀ j : Fin 2, MemLp (fun ζ : Fin 2 → ℝ ↦ ζ j) 2 P := fun j ↦ by
    have hm : AEStronglyMeasurable (id : ℝ → ℝ) (Measure.map (fun ζ : Fin 2 → ℝ ↦ ζ j) P) :=
      aestronglyMeasurable_id
    rw [show (fun ζ : Fin 2 → ℝ ↦ ζ j) = id ∘ (fun ζ : Fin 2 → ℝ ↦ ζ j) from rfl,
      ← memLp_map_measure_iff hm (measurable_pi_apply j).aemeasurable, hmap j]
    fin_cases j
    · exact memLp_twoPoint 0 0.2
    · exact memLp_twoPoint (-0.1) 0.1
  have hvar : ∀ j : Fin 2, Var[fun ζ : Fin 2 → ℝ ↦ ζ j; P] = 0.01 := fun j ↦ by
    have hv := ProbabilityTheory.variance_map (X := (id : ℝ → ℝ)) (μ := P)
      (Y := fun ζ : Fin 2 → ℝ ↦ ζ j) aemeasurable_id (measurable_pi_apply j).aemeasurable
    rw [hmap j] at hv
    change Var[id; ν j] = Var[fun ζ : Fin 2 → ℝ ↦ ζ j; P] at hv
    rw [← hv]
    fin_cases j
    · change Var[id; ν₀] = 0.01; rw [variance_twoPoint]; norm_num
    · change Var[id; ν₁] = 0.01; rw [variance_twoPoint]; norm_num
  have hmgf_int : ∀ (j : Fin 2) (t : ℝ),
      Integrable (fun ζ : Fin 2 → ℝ ↦ Real.exp (t * ζ j)) P := fun j t ↦ by
    fin_cases j
    · exact (hmp 0).integrable_comp_of_integrable
        (integrable_twoPoint 0 0.2 (fun y ↦ Real.exp (t * y)))
    · exact (hmp 1).integrable_comp_of_integrable
        (integrable_twoPoint (-0.1) 0.1 (fun y ↦ Real.exp (t * y)))
  have hmgf_val : ∀ (j : Fin 2) (t : ℝ), mgf (fun ζ : Fin 2 → ℝ ↦ ζ j) P t = M j t := fun j t ↦ by
    have hcomp : mgf (fun ζ : Fin 2 → ℝ ↦ ζ j) P t = mgf (id : ℝ → ℝ) (ν j) t := by
      have hmap_mgf := ProbabilityTheory.mgf_map (X := (id : ℝ → ℝ)) (μ := P)
        (Y := fun ζ : Fin 2 → ℝ ↦ ζ j) (measurable_pi_apply j).aemeasurable
        ((continuous_const.mul continuous_id).rexp.aestronglyMeasurable) (t := t)
      rw [hmap j] at hmap_mgf
      exact hmap_mgf.symm
    rw [hcomp]
    fin_cases j
    · change ∫ y : ℝ, Real.exp (t * y) ∂ν₀ = M 0 t
      rw [integral_twoPoint]
      simp only [M, ↓reduceIte, mul_zero, Real.exp_zero]
      ring_nf
    · change ∫ y : ℝ, Real.exp (t * y) ∂ν₁ = M 1 t
      rw [integral_twoPoint]
      simp only [M, one_ne_zero, ↓reduceIte]
      ring_nf
  have hP_fm : P ∈ firstMomentAmbiguitySet mL mU := by
    refine ⟨hP_prob, fun j ↦ ⟨hint_coord j, ?_, ?_⟩⟩
    · rw [hmean j]; fin_cases j <;> norm_num [mL]
    · rw [hmean j]; fin_cases j <;> norm_num [mU]
  have hP_mgf : P ∈ mgfAmbiguitySet M :=
    ⟨hP_prob, hindep, fun j t ↦ ⟨hmgf_int j t, (hmgf_val j t).le⟩⟩
  have hP_mv : P ∈ meanVarianceAmbiguitySet mL mU s := by
    refine ⟨hP_prob, fun _ _ hij ↦ hindep.indepFun hij, fun j ↦ ⟨hmemLp j, ?_, ?_, ?_⟩⟩
    · rw [hmean j]; fin_cases j <;> norm_num [mL]
    · rw [hmean j]; fin_cases j <;> norm_num [mU]
    · rw [hvar j]; fin_cases j <;> norm_num [s]
  have hx : x ∈ portfolioSimplex 2 := by
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [x], ?_⟩
    simp [Fin.sum_univ_two, x]; norm_num
  have hMpos : ∀ j t, 0 < M j t := fun j t ↦ by
    dsimp [M]
    split_ifs <;> positivity
  have hmu0x : μ0 ⬝ᵥ x = 2.4 := by
    simp [dotProduct, Fin.sum_univ_two, μ0, x]; norm_num
  have hs0 : (shifts 0) ⬝ᵥ x = 0.3 := by
    simp [dotProduct, Fin.sum_univ_two, shifts, x]; norm_num
  have hs1 : (shifts 1) ⬝ᵥ x = 0.2 := by
    simp [dotProduct, Fin.sum_univ_two, shifts, x]; norm_num
  have h_eq22a : (1 + 1.5 - μ0 ⬝ᵥ x) ^ 2 +
      ∑ j : Fin 2, ((shifts j) ⬝ᵥ x) ^ 2 * s j ^ 2 +
      (∑ j : Fin 2, ((shifts j) ⬝ᵥ x) * mU j) ^ 2 -
      2 * (1 + 1.5 - μ0 ⬝ᵥ x) * (∑ j : Fin 2, ((shifts j) ⬝ᵥ x) * mL j) ≤ 1 - 0.5 := by
    rw [hmu0x, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hs0, hs1]
    norm_num [mL, mU, s]
  have h_eq10g : 1 + 1.5 - μ0 ⬝ᵥ x - ∑ j : Fin 2, ((shifts j) ⬝ᵥ x) * mL j ≤ 1 - 0.5 := by
    rw [hmu0x, Fin.sum_univ_two, hs0, hs1]
    norm_num [mL]
  have hexp_bound : Real.exp (1.5 - μ0 ⬝ᵥ x) * ∏ j : Fin 2, M j (-((shifts j) ⬝ᵥ x)) ≤ 1 - 0.5 := by
    rw [hmu0x, Fin.prod_univ_two, hs0, hs1]
    have hM0_le : M 0 (-0.3) ≤ 1 := by
      simp only [M, ↓reduceIte]
      have hexp0 : Real.exp (0.2 * (-0.3)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      linarith
    have hM1_le : M 1 (-0.2) ≤ 1.001 := by
      simp only [M, one_ne_zero, ↓reduceIte]
      have hp1 : Real.exp (-0.1 * (-0.2)) ≤ 1.021 := by
        have h := Real.exp_bound (x := (-0.1 * (-0.2) : ℝ)) (n := 2) (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.factorial_zero, Nat.factorial_one, pow_zero, pow_one, Nat.cast_one, div_one] at h
        have habs := (abs_sub_le_iff.mp h).1
        have hfac : (Nat.factorial 2 : ℝ) = 2 := by norm_num
        rw [hfac] at habs
        linarith [show (-0.1 * (-0.2) : ℝ) = 0.02 by norm_num,
          show |(-0.1 * (-0.2) : ℝ)| = 0.02 by norm_num]
      have hp2 : Real.exp (0.1 * (-0.2)) ≤ 0.981 := by
        have h := Real.exp_bound (x := (0.1 * (-0.2) : ℝ)) (n := 2) (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.factorial_zero, Nat.factorial_one, pow_zero, pow_one, Nat.cast_one, div_one] at h
        have habs := (abs_sub_le_iff.mp h).1
        have hfac : (Nat.factorial 2 : ℝ) = 2 := by norm_num
        rw [hfac] at habs
        linarith [show (0.1 * (-0.2) : ℝ) = -0.02 by norm_num,
          show |(0.1 * (-0.2) : ℝ)| = 0.02 by norm_num]
      linarith
    have hexp_neg : Real.exp (1.5 - 2.4) ≤ 0.45 := by
      have hpow10 : (Real.exp (-0.9)) ^ 10 = (Real.exp (-1)) ^ 9 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
      have hlt : (Real.exp (-1)) ^ 9 < (0.37 : ℝ) ^ 9 :=
        pow_lt_pow_left₀ (Real.exp_neg_one_lt_d9.trans (by norm_num))
          (Real.exp_pos (-1)).le (by norm_num)
      have h9 : (0.37 : ℝ) ^ 9 ≤ (0.45 : ℝ) ^ 10 := by norm_num
      have hpow_le : (Real.exp (-0.9)) ^ 10 ≤ (0.45 : ℝ) ^ 10 := by linarith
      have hiff := (pow_le_pow_iff_left₀ (Real.exp_pos (-0.9)).le (by norm_num)
        (by norm_num : 10 ≠ 0)).mp hpow_le
      linarith [show (1.5 - 2.4 : ℝ) = -0.9 by norm_num]
    have hM0_nn : 0 ≤ M 0 (-0.3) := (hMpos 0 (-0.3)).le
    have hprod : M 0 (-0.3) * M 1 (-0.2) ≤ 1.001 := by nlinarith
    nlinarith [Real.exp_pos (1.5 - 2.4)]
  have hfeas : IsAmbiguousPortfolioFeasible {P} μ0 shifts 1.5 0.5 x :=
    theorem2_mgf_safe_approx (Set.singleton_subset_iff.mpr hP_mgf) μ0 shifts 1.5 0.5 hx hexp_bound
  exact ⟨P, μ0, shifts, mL, mU, s, M, x,
    hP_fm, hP_mgf, hP_mv, hx, hMpos, hexp_bound, h_eq10g, h_eq22a, hfeas⟩

end Witnesses

end Papers.arxiv_2311_04598
