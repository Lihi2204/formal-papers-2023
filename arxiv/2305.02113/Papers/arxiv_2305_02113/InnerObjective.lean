module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raziel Gartsman, Nati Linial, "On the
   Löwner-John Ellipsoids of the Metric Polytope", arXiv:2305.02113,
   https://arxiv.org/abs/2305.02113, DOI: https://doi.org/10.1007/s00454-024-00703-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Cast

/-!
# Spectral Eigenvalues, Facet Quadratic Forms, and Inner Log-Determinant Objective

This module defines the eigenvalue linear forms (`eigVal1`, `eigVal2`, `eigVal3`), the triangle
and diameter facet-norm quadratic forms (`triQuadForm`, `diamQuadForm`), the determinant product
and log-determinant objective (`innerDetProd`, `innerLogDetObj`), and the unrepaired and repaired
feasibility predicates (`IsUnrepairedInnerFeasible`, `IsInnerOptFeasible`) for the inner
Löwner–John ellipsoid of the metric polytope from Raziel Gartsman and Nati Linial, *On the
Löwner-John Ellipsoids of the Metric Polytope* (`arXiv:2305.02113`). Everything is proved under
standard Lean axioms.

## Main declarations

- **Spectral eigenvalues, quadratic forms & objective**: `eigVal1`, `eigVal2`, `eigVal3`,
  `triQuadForm`, `diamQuadForm`, `innerDetProd`, `innerLogDetObj`, `choose_two_cast`,
  `sub_two_choose_two_cast`, `choose_two_sub_self_cast`, `eigVal1_eq_ratPoly`,
  `triQuadForm_eq_ratPoly`, `diamQuadForm_eq_ratPoly`.
- **Feasibility predicates & unrepaired unboundedness**: `IsUnrepairedInnerFeasible`,
  `unbounded_innerLogDetObj_of_isUnrepairedInnerFeasible`, `IsInnerOptFeasible`,
  `innerDetProd_pos_of_isUnrepairedInnerFeasible`, `innerDetProd_pos_of_isInnerOptFeasible`.
- **Spectral sum-of-squares & linear eigenvalue inversion**: `ew1`, `ew2`, `ew3`, `tw1`, `tw2`,
  `tw3`, `diamQuadForm_eq_sum_sq`, `triQuadForm_eq_sum_sq`, `alpha_eq_linear_eigVal`,
  `beta_eq_linear_eigVal`, `gamma_eq_linear_eigVal`, `alpha_eq_eigVal_three`,
  `beta_eq_eigVal_three`.

## Source correspondence

Source paper: `arXiv:2305.02113` (`templateArxiv.tex`).
- Eigenvalue expressions (`\label{th:eigenvals}`, lines 301–308): `eigVal1`, `eigVal2`, `eigVal3`.
- Algebraic maximization problem (`\label{th:maximization_problem}`, lines 379–388):
  `triQuadForm`, `diamQuadForm`, `innerDetProd`, `innerLogDetObj`, `IsUnrepairedInnerFeasible`,
  `IsInnerOptFeasible`.

## Formalization Notes

- **Lemma 3.3 (`\label{th:maximization_problem}`, lines 379–388)**: Squaring the facet-norm
  inequalities without retaining `0 ≤ δ ≤ 1` makes `innerLogDetObj` unbounded above on
  `IsUnrepairedInnerFeasible` (`unbounded_innerLogDetObj_of_isUnrepairedInnerFeasible`). Retaining
  `0 ≤ δ ≤ 1` in `IsInnerOptFeasible` restores equivalence with ellipsoid inscription.
-/

public section

namespace Papers.arxiv_2305_02113

/-! ### Eigenvalue, Quadratic-Form, and Log-Determinant Expressions -/

/-- First distinct eigenvalue `\alpha + 2(n - 2)\beta + \binom{n - 2}{2}\gamma` (multiplicity `1`)
of the `S_n`-invariant matrix `A_n` on `\binom{[n]}{2}`. -/
def eigVal1 (n : ℕ) (α β γ : ℝ) : ℝ :=
  α + 2 * ((n : ℝ) - 2) * β + ((n - 2).choose 2 : ℝ) * γ

/-- Definitional expansion of `eigVal1`. -/
theorem eigVal1_def (n : ℕ) (α β γ : ℝ) :
    eigVal1 n α β γ = α + 2 * ((n : ℝ) - 2) * β + ((n - 2).choose 2 : ℝ) * γ := by rfl

/-- Second distinct eigenvalue `\alpha + (n - 4)\beta - (n - 3)\gamma` (multiplicity `n - 1`)
of the `S_n`-invariant matrix `A_n` on `\binom{[n]}{2}`. -/
def eigVal2 (n : ℕ) (α β γ : ℝ) : ℝ :=
  α + ((n : ℝ) - 4) * β - ((n : ℝ) - 3) * γ

/-- Definitional expansion of `eigVal2`. -/
theorem eigVal2_def (n : ℕ) (α β γ : ℝ) :
    eigVal2 n α β γ = α + ((n : ℝ) - 4) * β - ((n : ℝ) - 3) * γ := by rfl

/-- Third distinct eigenvalue `\alpha - 2\beta + \gamma` (multiplicity `\binom{n}{2} - n`)
of the `S_n`-invariant matrix `A_n` on `\binom{[n]}{2}`. -/
def eigVal3 (α β γ : ℝ) : ℝ := α - 2 * β + γ

/-- Definitional expansion of `eigVal3`. -/
theorem eigVal3_def (α β γ : ℝ) : eigVal3 α β γ = α - 2 * β + γ := by rfl

/-- Quadratic form `\|t^T A_n\|_2^2` for each triangle-inequality facet of the metric polytope. -/
def triQuadForm (n : ℕ) (α β γ : ℝ) : ℝ :=
  3 * α ^ 2 - 4 * α * β + 4 * ((n : ℝ) - 2) * β ^ 2 - 4 * ((n : ℝ) - 3) * β * γ +
    ((n.choose 2 : ℝ) - 3) * γ ^ 2

/-- Definitional expansion of `triQuadForm`. -/
theorem triQuadForm_def (n : ℕ) (α β γ : ℝ) :
    triQuadForm n α β γ =
      3 * α ^ 2 - 4 * α * β + 4 * ((n : ℝ) - 2) * β ^ 2 - 4 * ((n : ℝ) - 3) * β * γ +
        ((n.choose 2 : ℝ) - 3) * γ ^ 2 := by rfl

/-- Quadratic form `\|e_{12}^T A_n\|_2^2` for each diameter facet `x_{ij} \le 1`
of `\mathcal{M}_n`. -/
def diamQuadForm (n : ℕ) (α β γ : ℝ) : ℝ :=
  α ^ 2 + 2 * ((n : ℝ) - 2) * β ^ 2 + ((n - 2).choose 2 : ℝ) * γ ^ 2

/-- Definitional expansion of `diamQuadForm`. -/
theorem diamQuadForm_def (n : ℕ) (α β γ : ℝ) :
    diamQuadForm n α β γ = α ^ 2 + 2 * ((n : ℝ) - 2) * β ^ 2 + ((n - 2).choose 2 : ℝ) * γ ^ 2 :=
  by rfl

/-- Determinant product `\lambda_1 \lambda_2^{n - 1} \lambda_3^{\binom{n}{2} - n}` of `A_n`. -/
def innerDetProd (n : ℕ) (α β γ : ℝ) : ℝ :=
  eigVal1 n α β γ * eigVal2 n α β γ ^ (n - 1) * eigVal3 α β γ ^ (n.choose 2 - n)

/-- Definitional expansion of `innerDetProd`. -/
theorem innerDetProd_def (n : ℕ) (α β γ : ℝ) :
    innerDetProd n α β γ =
      eigVal1 n α β γ * eigVal2 n α β γ ^ (n - 1) * eigVal3 α β γ ^ (n.choose 2 - n) := by rfl

/-- Logarithmic determinant objective
`\log(\lambda_1 \lambda_2^{n - 1} \lambda_3^{\binom{n}{2} - n})`. -/
noncomputable def innerLogDetObj (n : ℕ) (α β γ : ℝ) : ℝ :=
  Real.log (innerDetProd n α β γ)

/-- Definitional expansion of `innerLogDetObj`. -/
theorem innerLogDetObj_def (n : ℕ) (α β γ : ℝ) :
    innerLogDetObj n α β γ = Real.log (innerDetProd n α β γ) := by rfl

private lemma le_choose_two_of_three_le {n : ℕ} (hn : 3 ≤ n) : n ≤ n.choose 2 := by
  have hmul : 2 * n ≤ n * (n - 1) :=
    (Nat.mul_comm 2 n).trans_le (Nat.mul_le_mul_left n (by omega))
  rw [Nat.choose_two_right]; omega

/-- Real polynomial expression for `\binom{n}{2}`. -/
theorem choose_two_cast (n : ℕ) : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 :=
  Nat.cast_choose_two (K := ℝ) n

/-- Real polynomial expression for `\binom{n - 2}{2}` when `2 \le n`. -/
theorem sub_two_choose_two_cast {n : ℕ} (hn : 2 ≤ n) :
    ((n - 2).choose 2 : ℝ) = ((n : ℝ) - 2) * ((n : ℝ) - 3) / 2 := by
  rw [Nat.cast_choose_two, Nat.cast_sub hn]; ring

/-- Real polynomial expression for `\binom{n}{2} - n` when `3 \le n`. -/
theorem choose_two_sub_self_cast {n : ℕ} (hn : 3 ≤ n) :
    ((n.choose 2 - n : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 3) / 2 := by
  rw [Nat.cast_sub (le_choose_two_of_three_le hn), Nat.cast_choose_two]; ring

/-- Rational-polynomial form of `eigVal1` for `2 \le n`. -/
theorem eigVal1_eq_ratPoly {n : ℕ} (hn : 2 ≤ n) (α β γ : ℝ) :
    eigVal1 n α β γ = α + 2 * ((n : ℝ) - 2) * β + ((n : ℝ) - 2) * ((n : ℝ) - 3) / 2 * γ := by
  rw [eigVal1_def, sub_two_choose_two_cast hn]

/-- Rational-polynomial form of `triQuadForm`. -/
theorem triQuadForm_eq_ratPoly (n : ℕ) (α β γ : ℝ) :
    triQuadForm n α β γ =
      3 * α ^ 2 - 4 * α * β + 4 * ((n : ℝ) - 2) * β ^ 2 - 4 * ((n : ℝ) - 3) * β * γ +
        ((n : ℝ) * ((n : ℝ) - 1) / 2 - 3) * γ ^ 2 := by
  rw [triQuadForm_def, choose_two_cast]

/-- Rational-polynomial form of `diamQuadForm` for `2 \le n`. -/
theorem diamQuadForm_eq_ratPoly {n : ℕ} (hn : 2 ≤ n) (α β γ : ℝ) :
    diamQuadForm n α β γ =
      α ^ 2 + 2 * ((n : ℝ) - 2) * β ^ 2 + ((n : ℝ) - 2) * ((n : ℝ) - 3) / 2 * γ ^ 2 := by
  rw [diamQuadForm_def, sub_two_choose_two_cast hn]

/-! ### Feasibility Predicates and Erratum 2 Disproof -/

/-- Unrepaired algebraic feasibility predicate omitting `0 \le \delta \le 1`. -/
def IsUnrepairedInnerFeasible (n : ℕ) (α β γ δ : ℝ) : Prop :=
  0 < eigVal1 n α β γ ∧ 0 < eigVal2 n α β γ ∧ 0 < eigVal3 α β γ ∧
    triQuadForm n α β γ ≤ δ ^ 2 ∧ diamQuadForm n α β γ ≤ (1 - δ) ^ 2

/-- Definitional expansion of `IsUnrepairedInnerFeasible`. -/
theorem isUnrepairedInnerFeasible_def (n : ℕ) (α β γ δ : ℝ) :
    IsUnrepairedInnerFeasible n α β γ δ =
      (0 < eigVal1 n α β γ ∧ 0 < eigVal2 n α β γ ∧ 0 < eigVal3 α β γ ∧
        triQuadForm n α β γ ≤ δ ^ 2 ∧ diamQuadForm n α β γ ≤ (1 - δ) ^ 2) := by rfl

@[simp, grind =]
theorem isUnrepairedInnerFeasible_iff {n : ℕ} {α β γ δ : ℝ} :
    IsUnrepairedInnerFeasible n α β γ δ ↔
      0 < eigVal1 n α β γ ∧ 0 < eigVal2 n α β γ ∧ 0 < eigVal3 α β γ ∧
        triQuadForm n α β γ ≤ δ ^ 2 ∧ diamQuadForm n α β γ ≤ (1 - δ) ^ 2 := by
  rw [isUnrepairedInnerFeasible_def]

/-- Without `0 \le \delta \le 1`, `innerLogDetObj` is unbounded above on
`IsUnrepairedInnerFeasible` for every `n \ge 3`. -/
theorem unbounded_innerLogDetObj_of_isUnrepairedInnerFeasible {n : ℕ} (hn : 3 ≤ n) (B : ℝ) :
    ∃ α β γ δ : ℝ, IsUnrepairedInnerFeasible n α β γ δ ∧ B < innerLogDetObj n α β γ := by
  let M : ℝ := max 1 (B + 1)
  let α : ℝ := Real.exp M
  refine ⟨α, 0, 0, 2 * α + 1, ?_, ?_⟩
  · have hα : 0 < α := Real.exp_pos M
    rw [isUnrepairedInnerFeasible_iff]
    refine ⟨by simp [eigVal1_def, hα], by simp [eigVal2_def, hα], by simp [eigVal3_def, hα],
      by rw [triQuadForm_def]; nlinarith, by rw [diamQuadForm_def]; nlinarith⟩
  · have hle : n ≤ n.choose 2 := le_choose_two_of_three_le hn
    have hprod : innerDetProd n α 0 0 = α ^ n.choose 2 := by
      rw [innerDetProd_def]
      simp only [eigVal1_def, eigVal2_def, eigVal3_def, mul_zero, add_zero, sub_zero]
      rw [← pow_succ', ← pow_add, show n - 1 + 1 + (n.choose 2 - n) = n.choose 2 by omega]
    rw [innerLogDetObj_def, hprod, Real.log_pow, Real.log_exp]
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 (B + 1))
    have hMB : B + 1 ≤ M := le_max_right 1 (B + 1)
    have hcast : (1 : ℝ) ≤ (n.choose 2 : ℝ) := by exact_mod_cast (by omega : 1 ≤ n.choose 2)
    nlinarith

/-- Repaired algebraic feasibility predicate restoring `0 \le \delta \le 1`. -/
def IsInnerOptFeasible (n : ℕ) (α β γ δ : ℝ) : Prop :=
  0 ≤ δ ∧ δ ≤ 1 ∧ IsUnrepairedInnerFeasible n α β γ δ

/-- Definitional expansion of `IsInnerOptFeasible`. -/
theorem isInnerOptFeasible_def (n : ℕ) (α β γ δ : ℝ) :
    IsInnerOptFeasible n α β γ δ = (0 ≤ δ ∧ δ ≤ 1 ∧ IsUnrepairedInnerFeasible n α β γ δ) := by rfl

@[simp, grind =]
theorem isInnerOptFeasible_iff {n : ℕ} {α β γ δ : ℝ} :
    IsInnerOptFeasible n α β γ δ ↔
      0 ≤ δ ∧ δ ≤ 1 ∧ IsUnrepairedInnerFeasible n α β γ δ := by
  rw [isInnerOptFeasible_def]

/-- Strict positivity of `innerDetProd` on `IsUnrepairedInnerFeasible`. -/
theorem innerDetProd_pos_of_isUnrepairedInnerFeasible {n : ℕ} {α β γ δ : ℝ}
    (h : IsUnrepairedInnerFeasible n α β γ δ) : 0 < innerDetProd n α β γ := by
  rcases h with ⟨h1, h2, h3, -, -⟩; rw [innerDetProd_def]; positivity

/-- Strict positivity of `innerDetProd` on `IsInnerOptFeasible`. -/
theorem innerDetProd_pos_of_isInnerOptFeasible {n : ℕ} {α β γ δ : ℝ}
    (h : IsInnerOptFeasible n α β γ δ) : 0 < innerDetProd n α β γ :=
  innerDetProd_pos_of_isUnrepairedInnerFeasible h.2.2

/-! ### Spectral Sum-of-Squares Decompositions and Linear Inverse Formulas -/

/-- Spectral projection weight `2 / (n(n - 1))` of `e_{ij}` onto the first eigenspace. -/
noncomputable def ew1 (n : ℕ) : ℝ := 2 / ((n : ℝ) * ((n : ℝ) - 1))

/-- Definitional expansion of `ew1`. -/
theorem ew1_def (n : ℕ) : ew1 n = 2 / ((n : ℝ) * ((n : ℝ) - 1)) := by rfl

/-- Spectral projection weight `2 / n` of `e_{ij}` onto the second eigenspace. -/
noncomputable def ew2 (n : ℕ) : ℝ := 2 / (n : ℝ)

/-- Definitional expansion of `ew2`. -/
theorem ew2_def (n : ℕ) : ew2 n = 2 / (n : ℝ) := by rfl

/-- Spectral projection weight `(n - 3) / (n - 1)` of `e_{ij}` onto the third eigenspace. -/
noncomputable def ew3 (n : ℕ) : ℝ := ((n : ℝ) - 3) / ((n : ℝ) - 1)

/-- Definitional expansion of `ew3`. -/
theorem ew3_def (n : ℕ) : ew3 n = ((n : ℝ) - 3) / ((n : ℝ) - 1) := by rfl

/-- Spectral projection weight `2 / (n(n - 1))` of a triangle normal onto the first eigenspace. -/
noncomputable def tw1 (n : ℕ) : ℝ := 2 / ((n : ℝ) * ((n : ℝ) - 1))

/-- Definitional expansion of `tw1`. -/
theorem tw1_def (n : ℕ) : tw1 n = 2 / ((n : ℝ) * ((n : ℝ) - 1)) := by rfl

/-- Spectral projection weight `4(n - 1) / (n(n - 2))` of a triangle normal onto the second
eigenspace. -/
noncomputable def tw2 (n : ℕ) : ℝ := 4 * ((n : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 2))

/-- Definitional expansion of `tw2`. -/
theorem tw2_def (n : ℕ) : tw2 n = 4 * ((n : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 2)) := by rfl

/-- Spectral projection weight `(n - 3)(3n - 4) / ((n - 1)(n - 2))` of a triangle normal onto
the third eigenspace. -/
noncomputable def tw3 (n : ℕ) : ℝ :=
  ((n : ℝ) - 3) * (3 * (n : ℝ) - 4) / (((n : ℝ) - 1) * ((n : ℝ) - 2))

/-- Definitional expansion of `tw3`. -/
theorem tw3_def (n : ℕ) :
    tw3 n = ((n : ℝ) - 3) * (3 * (n : ℝ) - 4) / (((n : ℝ) - 1) * ((n : ℝ) - 2)) := by rfl

/-- Sum-of-squares decomposition of `diamQuadForm` in the eigenvalue basis for `3 \le n`. -/
theorem diamQuadForm_eq_sum_sq {n : ℕ} (hn : 3 ≤ n) (α β γ : ℝ) :
    diamQuadForm n α β γ =
      ew1 n * (eigVal1 n α β γ) ^ 2 + ew2 n * (eigVal2 n α β γ) ^ 2 +
        ew3 n * (eigVal3 α β γ) ^ 2 := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h0 : (n : ℝ) ≠ 0 := by linarith
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  rw [diamQuadForm_eq_ratPoly (by omega), eigVal1_eq_ratPoly (by omega), eigVal2_def, eigVal3_def,
    ew1_def, ew2_def, ew3_def]
  field_simp; ring

/-- Sum-of-squares decomposition of `triQuadForm` in the eigenvalue basis for `3 \le n`. -/
theorem triQuadForm_eq_sum_sq {n : ℕ} (hn : 3 ≤ n) (α β γ : ℝ) :
    triQuadForm n α β γ =
      tw1 n * (eigVal1 n α β γ) ^ 2 + tw2 n * (eigVal2 n α β γ) ^ 2 +
        tw3 n * (eigVal3 α β γ) ^ 2 := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h0 : (n : ℝ) ≠ 0 := by linarith
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
  rw [triQuadForm_eq_ratPoly, eigVal1_eq_ratPoly (by omega), eigVal2_def, eigVal3_def,
    tw1_def, tw2_def, tw3_def]
  field_simp; ring

/-- Linear recovery of `\alpha` from the three eigenvalues for `3 \le n`. -/
theorem alpha_eq_linear_eigVal {n : ℕ} (hn : 3 ≤ n) (α β γ : ℝ) :
    α = ew1 n * eigVal1 n α β γ + ew2 n * eigVal2 n α β γ + ew3 n * eigVal3 α β γ := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h0 : (n : ℝ) ≠ 0 := by linarith
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  rw [eigVal1_eq_ratPoly (by omega), eigVal2_def, eigVal3_def, ew1_def, ew2_def, ew3_def]
  field_simp; ring

/-- Linear recovery of `\beta` from `\lambda_1 - \lambda_3` and `\lambda_2 - \lambda_3`
for `4 \le n`. -/
theorem beta_eq_linear_eigVal {n : ℕ} (hn : 4 ≤ n) (α β γ : ℝ) :
    β = (2 / ((n : ℝ) * ((n : ℝ) - 1))) * (eigVal1 n α β γ - eigVal3 α β γ) +
      (((n : ℝ) - 4) / ((n : ℝ) * ((n : ℝ) - 2))) * (eigVal2 n α β γ - eigVal3 α β γ) := by
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h0 : (n : ℝ) ≠ 0 := by linarith
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
  rw [eigVal1_eq_ratPoly (by omega), eigVal2_def, eigVal3_def]; field_simp; ring

/-- Linear recovery of `\gamma` from `\lambda_1 - \lambda_3` and `\lambda_2 - \lambda_3`
for `4 \le n`. -/
theorem gamma_eq_linear_eigVal {n : ℕ} (hn : 4 ≤ n) (α β γ : ℝ) :
    γ = (2 / ((n : ℝ) * ((n : ℝ) - 1))) * (eigVal1 n α β γ - eigVal3 α β γ) -
      (4 / ((n : ℝ) * ((n : ℝ) - 2))) * (eigVal2 n α β γ - eigVal3 α β γ) := by
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h0 : (n : ℝ) ≠ 0 := by linarith
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
  rw [eigVal1_eq_ratPoly (by omega), eigVal2_def, eigVal3_def]; field_simp; ring

/-- Linear recovery of `\alpha` from `\lambda_1` and `\lambda_2` when `n = 3`. -/
theorem alpha_eq_eigVal_three (α β γ : ℝ) :
    α = (eigVal1 3 α β γ + 2 * eigVal2 3 α β γ) / 3 := by
  rw [eigVal1_def, eigVal2_def]; norm_num; ring

/-- Linear recovery of `\beta` from `\lambda_1` and `\lambda_2` when `n = 3`. -/
theorem beta_eq_eigVal_three (α β γ : ℝ) :
    β = (eigVal1 3 α β γ - eigVal2 3 α β γ) / 3 := by
  rw [eigVal1_def, eigVal2_def]; norm_num; ring


end Papers.arxiv_2305_02113

end
