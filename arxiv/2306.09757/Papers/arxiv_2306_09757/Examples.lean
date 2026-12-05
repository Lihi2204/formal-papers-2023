module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacopo Piccini, Elias August, Sigurdur
   Hafstein, Stefania Andersen, "Sufficient Stability Conditions for a Class of Switched Systems
   with Multiple Steady States", arXiv:2306.09757 (v1), https://arxiv.org/abs/2306.09757, DOI:
   https://doi.org/10.1109/LCSYS.2023.3288735. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2306_09757.AbsorbingSet
public import Papers.arxiv_2306_09757.AppendixSOS
public import Papers.arxiv_2306_09757.ExamplesLinear
public import Papers.arxiv_2306_09757.LinearStability

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Section IV Examples (IV-B through IV-E): Affine and Nonlinear Switched Systems

Formalization of the affine and nonlinear switched dynamical system examples of Section IV
(Subsections IV-B through IV-E) of `arXiv:2306.09757v1` (*Sufficient Stability Conditions for a
Class of Switched Systems with Multiple Steady States*); Section IV-A is formalized in
`Papers.arxiv_2306_09757.ExamplesLinear`:

1. **Section IV-B (lines 297–322)**:
   - Planar affine switched system `ex2Field` (Eq. (10)) with distinct
     unique subsystem equilibria $(0, 0)$ and $(3/2, -1)$ (`ex2Field_zero_eq_zero_iff`,
     `ex2Field_one_eq_zero_iff`), the degree-4 homogeneous polynomial Lyapunov function
     `ex2LyapunovPoly` (Eq. (11)), exact SOS certificates for both modes
     of Eq. (2) at $\beta = 3.3, \delta = 1, \ell = 2$ (`ex2_eq2_sos_certificate`) and for
     Eq. (5) at $\gamma = 8725$ (`ex2_sublevel_sos_certificate`), and the end-to-end
     Theorem 3 certificate `isAbsorbingSet_ex2_sublevel` proving that
     $\{x \in \mathbb{R}^2 \mid V(x) \le 8725\}$ is a compact absorbing set under arbitrary
     switching.
2. **Section IV-C (lines 323–349)**:
   - Three-mode planar affine switched system `ex3Field` (Eq. (12)) with
     three pairwise distinct subsystem equilibria $(0, 1)$, $(-1, 0)$, and $(1, 0)$
     (`ex3Field_eq_zero_iff`), the degree-4 homogeneous polynomial Lyapunov function
     `ex3LyapunovPoly` (lines 337–338), complete exact SOS certificates for all three modes of (2)
     at $\beta = 2, \delta = 1, \ell = 2$ and for (5) at $\gamma = 38.43$, and the end-to-end
     Theorem 3 certificate `isAbsorbingSet_ex3_sublevel` proving that
     $\{x \in \mathbb{R}^2 \mid V(x) \le 38.43\}$ is a compact absorbing set under arbitrary
     switching (independent of dwell time).
3. **Section IV-D (lines 351–375)**:
   - Three-dimensional cubic switched system `ex4Field` (Eq. (13)),
     unique common equilibrium at the origin (`ex4Field_eq_zero_iff`, `ex4Field_equilibrium_zero`),
     and monomial basis size reduction from $\binom{3+3}{3} = 20$ (degree 6) to
     $\binom{3+2}{2} = 10$ (degree 4) (`ex4_monomialBasis_card_reduction`).
4. **Section IV-E (lines 377–404)**:
   - Planar Van der Pol + linear switched system `ex5Field` (Eqs. (14)–(15)),
     unique common equilibrium at the origin (`ex5Field_common_equilibrium`),
     proof that no nonzero trajectory of the Van der Pol subsystem $f_1$ can converge to the origin
     (`not_tendsto_zero_of_isODESolution_ex5_mode0`) and that its linearization admits no quadratic
     Lyapunov matrix (`not_exists_quadraticLMI_ex5_mode0_linearization`), and proof that the
     linear subsystem $f_2$ is globally asymptotically stable
     (`isSwitchedGloballyAsymptoticallyStable_ex5_mode1`).

All proofs rely solely on standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_09757.ex2Field`
- `Papers.arxiv_2306_09757.ex2LyapunovPoly`
- `Papers.arxiv_2306_09757.ex2Multipliers`
- `Papers.arxiv_2306_09757.isSumSq_ex2LyapunovPoly`
- `Papers.arxiv_2306_09757.ex2_eq2_sos_certificate`
- `Papers.arxiv_2306_09757.ex2_sublevel_sos_certificate`
- `Papers.arxiv_2306_09757.isAbsorbingSet_ex2_sublevel`
- `Papers.arxiv_2306_09757.ex3Field`
- `Papers.arxiv_2306_09757.ex3LyapunovPoly`
- `Papers.arxiv_2306_09757.isAbsorbingSet_ex3_sublevel`
- `Papers.arxiv_2306_09757.ex4Field`
- `Papers.arxiv_2306_09757.ex4Field_eq_zero_iff`
- `Papers.arxiv_2306_09757.ex4_monomialBasis_card_reduction`
- `Papers.arxiv_2306_09757.ex5Field`
- `Papers.arxiv_2306_09757.not_tendsto_zero_of_isODESolution_ex5_mode0`
- `Papers.arxiv_2306_09757.isSwitchedGloballyAsymptoticallyStable_ex5_mode1`

## Source correspondence

- Section IV-B
  (`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:297-322`, `arXiv:2306.09757v1`):
  `ex2Field`, `ex2Field_zero_eq_zero_iff`, `ex2Field_one_eq_zero_iff`, `ex2LyapunovPoly`,
  `isSumSq_ex2LyapunovPoly`, `ex2LyapunovPoly_ge_lpEven`, `ex2Multipliers`,
  `isSumSq_ex2Multipliers`, `ex2_mode0_sos_certificate`, `ex2_eq2_sos_certificate`,
  `ex2_sublevel_sos_certificate`, `isAbsorbingSet_ex2_sublevel`.
- Section IV-C
  (`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:323-349`, `arXiv:2306.09757v1`):
  `ex3Field`, `ex3Field_eq_zero_iff`, `ex3LyapunovPoly`, `isSumSq_ex3LyapunovPoly`,
  `ex3LyapunovPoly_ge_lpEven`, `ex3_eq2_sos_certificate`, `ex3_sublevel_sos_certificate`,
  `isAbsorbingSet_ex3_sublevel`.
- Section IV-D
  (`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:351-375`, `arXiv:2306.09757v1`):
  `ex4Field`, `ex4Field_eq_zero_iff`, `ex4Field_equilibrium_zero`,
  `ex4_monomialBasis_card_reduction`.
- Section IV-E
  (`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:377-404`, `arXiv:2306.09757v1`):
  `ex5Field`, `ex5Field_common_equilibrium`, `not_exists_quadraticLMI_ex5_mode0_linearization`,
  `not_tendsto_zero_of_isODESolution_ex5_mode0`,
  `isSwitchedGloballyAsymptoticallyStable_ex5_mode1`.
-/

public section

namespace Papers.arxiv_2306_09757

open Filter Topology Set Matrix MvPolynomial Optimization.SumOfSquares
open scoped InnerProductSpace Matrix

/-! ### Algebraic SOS Helpers for $2 \times 2$, $3 \times 3$, and $2+3$ Block Quadratic Forms -/

private lemma isSumSq_C_mul_sq {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (p : MvPolynomial (Fin n) ℝ) :
    IsSumSq (C c * p ^ 2) := by
  have h1 : IsSumSq (C c : MvPolynomial (Fin n) ℝ) := isSumSq_C_of_nonneg hc
  have h2 : IsSumSq (p ^ 2) := by rw [sq]; exact IsSumSq.mul_self p
  exact h1.mul h2

/-- Sylvester/LDLᵀ sum-of-squares certificate for a symmetric $2 \times 2$ quadratic form. -/
private lemma isSumSq_symm2 {n : ℕ} {a₀₀ a₀₁ a₁₁ : ℝ}
    (h1 : 0 < a₀₀) (h2 : 0 ≤ a₀₀ * a₁₁ - a₀₁ ^ 2)
    (q₀ q₁ : MvPolynomial (Fin n) ℝ) :
    IsSumSq (C a₀₀ * q₀ ^ 2 + C (2 * a₀₁) * (q₀ * q₁) + C a₁₁ * q₁ ^ 2) := by
  set d₁ : ℝ := a₀₀
  set d₂ : ℝ := (a₀₀ * a₁₁ - a₀₁ ^ 2) / a₀₀
  set l₁₀ : ℝ := a₀₁ / a₀₀
  have ha₀₀ : a₀₀ ≠ 0 := ne_of_gt h1
  have hc1 : a₀₁ = d₁ * l₁₀ := by dsimp [d₁, l₁₀]; field_simp
  have hc2 : a₁₁ = d₁ * l₁₀ ^ 2 + d₂ := by dsimp [d₁, d₂, l₁₀]; field_simp; ring
  have hid :
      C a₀₀ * q₀ ^ 2 + C (2 * a₀₁) * (q₀ * q₁) + C a₁₁ * q₁ ^ 2 =
        C d₁ * (q₀ + C l₁₀ * q₁) ^ 2 + C d₂ * q₁ ^ 2 := by
    rw [hc2, hc1]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  rw [hid]
  exact (isSumSq_C_mul_sq (le_of_lt h1) _).add
    (isSumSq_C_mul_sq (div_nonneg h2 (le_of_lt h1)) _)

/-- Sylvester/LDLᵀ sum-of-squares certificate for a symmetric $3 \times 3$ quadratic form in
three polynomials $q_0, q_1, q_2$. -/
private lemma isSumSq_symm3 {n : ℕ} {a₀₀ a₀₁ a₀₂ a₁₁ a₁₂ a₂₂ : ℝ}
    (h1 : 0 < a₀₀) (h2 : 0 < a₀₀ * a₁₁ - a₀₁ ^ 2)
    (h3 : 0 ≤ a₀₀ * (a₁₁ * a₂₂ - a₁₂ ^ 2) - a₀₁ * (a₀₁ * a₂₂ - a₁₂ * a₀₂) +
      a₀₂ * (a₀₁ * a₁₂ - a₁₁ * a₀₂))
    (q₀ q₁ q₂ : MvPolynomial (Fin n) ℝ) :
    IsSumSq (C a₀₀ * q₀ ^ 2 + C (2 * a₀₁) * (q₀ * q₁) + C (2 * a₀₂) * (q₀ * q₂) +
      C a₁₁ * q₁ ^ 2 + C (2 * a₁₂) * (q₁ * q₂) + C a₂₂ * q₂ ^ 2) := by
  set d₁ : ℝ := a₀₀
  set d₂ : ℝ := (a₀₀ * a₁₁ - a₀₁ ^ 2) / a₀₀
  set det3 : ℝ := a₀₀ * (a₁₁ * a₂₂ - a₁₂ ^ 2) - a₀₁ * (a₀₁ * a₂₂ - a₁₂ * a₀₂) +
    a₀₂ * (a₀₁ * a₁₂ - a₁₁ * a₀₂)
  set d₃ : ℝ := det3 / (a₀₀ * a₁₁ - a₀₁ ^ 2)
  set l₁₀ : ℝ := a₀₁ / a₀₀
  set l₂₀ : ℝ := a₀₂ / a₀₀
  set l₂₁ : ℝ := (a₀₀ * a₁₂ - a₀₁ * a₀₂) / (a₀₀ * a₁₁ - a₀₁ ^ 2)
  have hd₁ : 0 ≤ d₁ := le_of_lt h1
  have hd₂ : 0 ≤ d₂ := div_nonneg (le_of_lt h2) (le_of_lt h1)
  have hd₃ : 0 ≤ d₃ := div_nonneg h3 (le_of_lt h2)
  let L₀ : MvPolynomial (Fin n) ℝ := q₀ + C l₁₀ * q₁ + C l₂₀ * q₂
  let L₁ : MvPolynomial (Fin n) ℝ := q₁ + C l₂₁ * q₂
  have hid :
      C a₀₀ * q₀ ^ 2 + C (2 * a₀₁) * (q₀ * q₁) + C (2 * a₀₂) * (q₀ * q₂) +
        C a₁₁ * q₁ ^ 2 + C (2 * a₁₂) * (q₁ * q₂) + C a₂₂ * q₂ ^ 2 =
      C d₁ * L₀ ^ 2 + C d₂ * L₁ ^ 2 + C d₃ * q₂ ^ 2 := by
    have ha₀₀ : a₀₀ ≠ 0 := ne_of_gt h1
    have hm₂ : a₀₀ * a₁₁ - a₀₁ ^ 2 ≠ 0 := ne_of_gt h2
    have hc1 : a₀₁ = d₁ * l₁₀ := by dsimp [d₁, l₁₀]; field_simp
    have hc2 : a₀₂ = d₁ * l₂₀ := by dsimp [d₁, l₂₀]; field_simp
    have hc3 : a₁₁ = d₁ * l₁₀ ^ 2 + d₂ := by dsimp [d₁, d₂, l₁₀]; field_simp; ring
    have hc4 : a₁₂ = d₁ * l₁₀ * l₂₀ + d₂ * l₂₁ := by
      dsimp [d₁, d₂, l₁₀, l₂₀, l₂₁]; field_simp; ring
    have hc5 : a₂₂ = d₁ * l₂₀ ^ 2 + d₂ * l₂₁ ^ 2 + d₃ := by
      dsimp [d₁, d₂, d₃, det3, l₂₀, l₂₁]; field_simp; ring
    calc
      C a₀₀ * q₀ ^ 2 + C (2 * a₀₁) * (q₀ * q₁) + C (2 * a₀₂) * (q₀ * q₂) +
          C a₁₁ * q₁ ^ 2 + C (2 * a₁₂) * (q₁ * q₂) + C a₂₂ * q₂ ^ 2
        = C d₁ * q₀ ^ 2 + C (2 * (d₁ * l₁₀)) * (q₀ * q₁) +
            C (2 * (d₁ * l₂₀)) * (q₀ * q₂) + C (d₁ * l₁₀ ^ 2 + d₂) * q₁ ^ 2 +
            C (2 * (d₁ * l₁₀ * l₂₀ + d₂ * l₂₁)) * (q₁ * q₂) +
            C (d₁ * l₂₀ ^ 2 + d₂ * l₂₁ ^ 2 + d₃) * q₂ ^ 2 := by
          rw [hc5, hc4, hc3, hc2, hc1]
      _ = C d₁ * L₀ ^ 2 + C d₂ * L₁ ^ 2 + C d₃ * q₂ ^ 2 := by
          dsimp [L₀, L₁]
          simp only [map_add, map_mul, map_pow, map_ofNat]
          ring
  rw [hid]
  exact ((isSumSq_C_mul_sq hd₁ L₀).add (isSumSq_C_mul_sq hd₂ L₁)).add (isSumSq_C_mul_sq hd₃ q₂)

/-- General block Schur-complement sum-of-squares certificate for a $5 \times 5$ form whose
top-left $2 \times 2$ block $\begin{pmatrix} c_{00} & c_{01} \\ c_{01} & c_{11} \end{pmatrix}$ is
positive definite and whose bottom-right $3 \times 3$ Schur complement is positive semidefinite. -/
private lemma isSumSq_block_2_3_gen {n : ℕ}
    {c₀₀ c₀₁ c₁₁ b₀₀ b₀₁ b₀₂ b₁₀ b₁₁ b₁₂ e₀₀ e₀₁ e₀₂ e₁₁ e₁₂ e₂₂ : ℝ}
    (hc00 : 0 < c₀₀) (hΔ : 0 < c₀₀ * c₁₁ - c₀₁ ^ 2)
    (h1 : 0 < e₀₀ - (c₁₁ * b₀₀ ^ 2 - 2 * c₀₁ * b₀₀ * b₁₀ + c₀₀ * b₁₀ ^ 2) /
      (c₀₀ * c₁₁ - c₀₁ ^ 2))
    (h2 : 0 < (e₀₀ - (c₁₁ * b₀₀ ^ 2 - 2 * c₀₁ * b₀₀ * b₁₀ + c₀₀ * b₁₀ ^ 2) /
        (c₀₀ * c₁₁ - c₀₁ ^ 2)) *
      (e₁₁ - (c₁₁ * b₀₁ ^ 2 - 2 * c₀₁ * b₀₁ * b₁₁ + c₀₀ * b₁₁ ^ 2) /
        (c₀₀ * c₁₁ - c₀₁ ^ 2)) -
      (e₀₁ - (c₁₁ * b₀₀ * b₀₁ - c₀₁ * (b₀₀ * b₁₁ + b₁₀ * b₀₁) + c₀₀ * b₁₀ * b₁₁) /
        (c₀₀ * c₁₁ - c₀₁ ^ 2)) ^ 2)
    (h3 : 0 ≤ (e₀₀ - (c₁₁ * b₀₀ ^ 2 - 2 * c₀₁ * b₀₀ * b₁₀ + c₀₀ * b₁₀ ^ 2) /
        (c₀₀ * c₁₁ - c₀₁ ^ 2)) *
        ((e₁₁ - (c₁₁ * b₀₁ ^ 2 - 2 * c₀₁ * b₀₁ * b₁₁ + c₀₀ * b₁₁ ^ 2) /
            (c₀₀ * c₁₁ - c₀₁ ^ 2)) *
          (e₂₂ - (c₁₁ * b₀₂ ^ 2 - 2 * c₀₁ * b₀₂ * b₁₂ + c₀₀ * b₁₂ ^ 2) /
            (c₀₀ * c₁₁ - c₀₁ ^ 2)) -
          (e₁₂ - (c₁₁ * b₀₁ * b₀₂ - c₀₁ * (b₀₁ * b₁₂ + b₁₁ * b₀₂) + c₀₀ * b₁₁ * b₁₂) /
            (c₀₀ * c₁₁ - c₀₁ ^ 2)) ^ 2) -
      (e₀₁ - (c₁₁ * b₀₀ * b₀₁ - c₀₁ * (b₀₀ * b₁₁ + b₁₀ * b₀₁) + c₀₀ * b₁₀ * b₁₁) /
        (c₀₀ * c₁₁ - c₀₁ ^ 2)) *
        ((e₀₁ - (c₁₁ * b₀₀ * b₀₁ - c₀₁ * (b₀₀ * b₁₁ + b₁₀ * b₀₁) + c₀₀ * b₁₀ * b₁₁) /
            (c₀₀ * c₁₁ - c₀₁ ^ 2)) *
          (e₂₂ - (c₁₁ * b₀₂ ^ 2 - 2 * c₀₁ * b₀₂ * b₁₂ + c₀₀ * b₁₂ ^ 2) /
            (c₀₀ * c₁₁ - c₀₁ ^ 2)) -
          (e₁₂ - (c₁₁ * b₀₁ * b₀₂ - c₀₁ * (b₀₁ * b₁₂ + b₁₁ * b₀₂) + c₀₀ * b₁₁ * b₁₂) /
            (c₀₀ * c₁₁ - c₀₁ ^ 2)) *
          (e₀₂ - (c₁₁ * b₀₀ * b₀₂ - c₀₁ * (b₀₀ * b₁₂ + b₁₀ * b₀₂) + c₀₀ * b₁₀ * b₁₂) /
            (c₀₀ * c₁₁ - c₀₁ ^ 2))) +
      (e₀₂ - (c₁₁ * b₀₀ * b₀₂ - c₀₁ * (b₀₀ * b₁₂ + b₁₀ * b₀₂) + c₀₀ * b₁₀ * b₁₂) /
        (c₀₀ * c₁₁ - c₀₁ ^ 2)) *
        ((e₀₁ - (c₁₁ * b₀₀ * b₀₁ - c₀₁ * (b₀₀ * b₁₁ + b₁₀ * b₀₁) + c₀₀ * b₁₀ * b₁₁) /
            (c₀₀ * c₁₁ - c₀₁ ^ 2)) *
          (e₁₂ - (c₁₁ * b₀₁ * b₀₂ - c₀₁ * (b₀₁ * b₁₂ + b₁₁ * b₀₂) + c₀₀ * b₁₁ * b₁₂) /
            (c₀₀ * c₁₁ - c₀₁ ^ 2)) -
          (e₁₁ - (c₁₁ * b₀₁ ^ 2 - 2 * c₀₁ * b₀₁ * b₁₁ + c₀₀ * b₁₁ ^ 2) /
            (c₀₀ * c₁₁ - c₀₁ ^ 2)) *
          (e₀₂ - (c₁₁ * b₀₀ * b₀₂ - c₀₁ * (b₀₀ * b₁₂ + b₁₀ * b₀₂) + c₀₀ * b₁₀ * b₁₂) /
            (c₀₀ * c₁₁ - c₀₁ ^ 2))))
    (p₀ p₁ q₀ q₁ q₂ : MvPolynomial (Fin n) ℝ) :
    IsSumSq (C c₀₀ * p₀ ^ 2 + C (2 * c₀₁) * (p₀ * p₁) + C c₁₁ * p₁ ^ 2 +
      C (2 * b₀₀) * (p₀ * q₀) + C (2 * b₀₁) * (p₀ * q₁) + C (2 * b₀₂) * (p₀ * q₂) +
      C (2 * b₁₀) * (p₁ * q₀) + C (2 * b₁₁) * (p₁ * q₁) + C (2 * b₁₂) * (p₁ * q₂) +
      C e₀₀ * q₀ ^ 2 + C (2 * e₀₁) * (q₀ * q₁) + C (2 * e₀₂) * (q₀ * q₂) +
      C e₁₁ * q₁ ^ 2 + C (2 * e₁₂) * (q₁ * q₂) + C e₂₂ * q₂ ^ 2) := by
  set Δ : ℝ := c₀₀ * c₁₁ - c₀₁ ^ 2
  have hc00_ne : c₀₀ ≠ 0 := ne_of_gt hc00
  have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ
  set d₀ : ℝ := c₀₀
  set d₁ : ℝ := Δ / c₀₀
  set l₁₀ : ℝ := c₀₁ / c₀₀
  set r₀₀ : ℝ := b₀₀ / c₀₀
  set r₀₁ : ℝ := b₀₁ / c₀₀
  set r₀₂ : ℝ := b₀₂ / c₀₀
  set r₁₀ : ℝ := (c₀₀ * b₁₀ - c₀₁ * b₀₀) / Δ
  set r₁₁ : ℝ := (c₀₀ * b₁₁ - c₀₁ * b₀₁) / Δ
  set r₁₂ : ℝ := (c₀₀ * b₁₂ - c₀₁ * b₀₂) / Δ
  set a₀₀ : ℝ := e₀₀ - (c₁₁ * b₀₀ ^ 2 - 2 * c₀₁ * b₀₀ * b₁₀ + c₀₀ * b₁₀ ^ 2) / Δ
  set a₀₁ : ℝ := e₀₁ - (c₁₁ * b₀₀ * b₀₁ - c₀₁ * (b₀₀ * b₁₁ + b₁₀ * b₀₁) + c₀₀ * b₁₀ * b₁₁) / Δ
  set a₀₂ : ℝ := e₀₂ - (c₁₁ * b₀₀ * b₀₂ - c₀₁ * (b₀₀ * b₁₂ + b₁₀ * b₀₂) + c₀₀ * b₁₀ * b₁₂) / Δ
  set a₁₁ : ℝ := e₁₁ - (c₁₁ * b₀₁ ^ 2 - 2 * c₀₁ * b₀₁ * b₁₁ + c₀₀ * b₁₁ ^ 2) / Δ
  set a₁₂ : ℝ := e₁₂ - (c₁₁ * b₀₁ * b₀₂ - c₀₁ * (b₀₁ * b₁₂ + b₁₁ * b₀₂) + c₀₀ * b₁₁ * b₁₂) / Δ
  set a₂₂ : ℝ := e₂₂ - (c₁₁ * b₀₂ ^ 2 - 2 * c₀₁ * b₀₂ * b₁₂ + c₀₀ * b₁₂ ^ 2) / Δ
  let L₀ : MvPolynomial (Fin n) ℝ := p₀ + C l₁₀ * p₁ + C r₀₀ * q₀ + C r₀₁ * q₁ + C r₀₂ * q₂
  let L₁ : MvPolynomial (Fin n) ℝ := p₁ + C r₁₀ * q₀ + C r₁₁ * q₁ + C r₁₂ * q₂
  have hschur : IsSumSq (C a₀₀ * q₀ ^ 2 + C (2 * a₀₁) * (q₀ * q₁) + C (2 * a₀₂) * (q₀ * q₂) +
      C a₁₁ * q₁ ^ 2 + C (2 * a₁₂) * (q₁ * q₂) + C a₂₂ * q₂ ^ 2) :=
    isSumSq_symm3 h1 h2 h3 q₀ q₁ q₂
  have hc00_raw : c₀₀ ≠ 0 := hc00_ne
  have hc01 : c₀₁ = d₀ * l₁₀ := by dsimp [d₀, l₁₀]; field_simp [hc00_raw]
  have hc11 : c₁₁ = d₀ * l₁₀ ^ 2 + d₁ := by
    dsimp [d₀, d₁, l₁₀]; field_simp [hc00_raw]; dsimp [Δ]; ring
  have hb₀₀ : b₀₀ = d₀ * r₀₀ := by dsimp [d₀, r₀₀]; field_simp [hc00_raw]
  have hb₀₁ : b₀₁ = d₀ * r₀₁ := by dsimp [d₀, r₀₁]; field_simp [hc00_raw]
  have hb₀₂ : b₀₂ = d₀ * r₀₂ := by dsimp [d₀, r₀₂]; field_simp [hc00_raw]
  have hb₁₀ : b₁₀ = d₀ * l₁₀ * r₀₀ + d₁ * r₁₀ := by
    dsimp [d₀, d₁, l₁₀, r₀₀, r₁₀]; field_simp [hc00_raw, hΔ_ne]; ring
  have hb₁₁ : b₁₁ = d₀ * l₁₀ * r₀₁ + d₁ * r₁₁ := by
    dsimp [d₀, d₁, l₁₀, r₀₁, r₁₁]; field_simp [hc00_raw, hΔ_ne]; ring
  have hb₁₂ : b₁₂ = d₀ * l₁₀ * r₀₂ + d₁ * r₁₂ := by
    dsimp [d₀, d₁, l₁₀, r₀₂, r₁₂]; field_simp [hc00_raw, hΔ_ne]; ring
  have he₀₀ : e₀₀ = a₀₀ + d₀ * r₀₀ ^ 2 + d₁ * r₁₀ ^ 2 := by
    dsimp [a₀₀, d₀, d₁, r₀₀, r₁₀]; field_simp [hc00_raw, hΔ_ne]; dsimp [Δ]; ring
  have he₀₁ : e₀₁ = a₀₁ + d₀ * r₀₀ * r₀₁ + d₁ * r₁₀ * r₁₁ := by
    dsimp [a₀₁, d₀, d₁, r₀₀, r₀₁, r₁₀, r₁₁]; field_simp [hc00_raw, hΔ_ne]; dsimp [Δ]; ring
  have he₀₂ : e₀₂ = a₀₂ + d₀ * r₀₀ * r₀₂ + d₁ * r₁₀ * r₁₂ := by
    dsimp [a₀₂, d₀, d₁, r₀₀, r₀₂, r₁₀, r₁₂]; field_simp [hc00_raw, hΔ_ne]; dsimp [Δ]; ring
  have he₁₁ : e₁₁ = a₁₁ + d₀ * r₀₁ ^ 2 + d₁ * r₁₁ ^ 2 := by
    dsimp [a₁₁, d₀, d₁, r₀₁, r₁₁]; field_simp [hc00_raw, hΔ_ne]; dsimp [Δ]; ring
  have he₁₂ : e₁₂ = a₁₂ + d₀ * r₀₁ * r₀₂ + d₁ * r₁₁ * r₁₂ := by
    dsimp [a₁₂, d₀, d₁, r₀₁, r₀₂, r₁₁, r₁₂]; field_simp [hc00_raw, hΔ_ne]; dsimp [Δ]; ring
  have he₂₂ : e₂₂ = a₂₂ + d₀ * r₀₂ ^ 2 + d₁ * r₁₂ ^ 2 := by
    dsimp [a₂₂, d₀, d₁, r₀₂, r₁₂]; field_simp [hc00_raw, hΔ_ne]; dsimp [Δ]; ring
  have hid :
      C d₀ * p₀ ^ 2 + C (2 * c₀₁) * (p₀ * p₁) + C c₁₁ * p₁ ^ 2 +
        C (2 * b₀₀) * (p₀ * q₀) + C (2 * b₀₁) * (p₀ * q₁) + C (2 * b₀₂) * (p₀ * q₂) +
        C (2 * b₁₀) * (p₁ * q₀) + C (2 * b₁₁) * (p₁ * q₁) + C (2 * b₁₂) * (p₁ * q₂) +
        C e₀₀ * q₀ ^ 2 + C (2 * e₀₁) * (q₀ * q₁) + C (2 * e₀₂) * (q₀ * q₂) +
        C e₁₁ * q₁ ^ 2 + C (2 * e₁₂) * (q₁ * q₂) + C e₂₂ * q₂ ^ 2 =
      C d₀ * L₀ ^ 2 + C d₁ * L₁ ^ 2 +
        (C a₀₀ * q₀ ^ 2 + C (2 * a₀₁) * (q₀ * q₁) + C (2 * a₀₂) * (q₀ * q₂) +
          C a₁₁ * q₁ ^ 2 + C (2 * a₁₂) * (q₁ * q₂) + C a₂₂ * q₂ ^ 2) := by
    rw [he₀₀, he₀₁, he₀₂, he₁₁, he₁₂, he₂₂, hb₁₀, hb₁₁, hb₁₂, hb₀₀, hb₀₁, hb₀₂, hc11, hc01]
    dsimp [L₀, L₁]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  rw [show C c₀₀ = (C d₀ : MvPolynomial (Fin n) ℝ) from rfl, hid]
  exact ((isSumSq_C_mul_sq (le_of_lt hc00) L₀).add
    (isSumSq_C_mul_sq (div_nonneg (le_of_lt hΔ) (le_of_lt hc00)) L₁)).add hschur

/-- Block Schur-complement sum-of-squares certificate for a $5 \times 5$ form whose top-left
$2 \times 2$ block is $2 s I_2$ ($s > 0$) and whose bottom-right $3 \times 3$ Schur complement is
positive semidefinite. -/
private lemma isSumSq_block_2_3 {n : ℕ} {s : ℝ} (hs : 0 < s)
    {b₀₀ b₀₁ b₀₂ b₁₀ b₁₁ b₁₂ e₀₀ e₀₁ e₀₂ e₁₁ e₁₂ e₂₂ : ℝ}
    (h1 : 0 < e₀₀ - (b₀₀ ^ 2 + b₁₀ ^ 2) / (2 * s))
    (h2 : 0 < (e₀₀ - (b₀₀ ^ 2 + b₁₀ ^ 2) / (2 * s)) * (e₁₁ - (b₀₁ ^ 2 + b₁₁ ^ 2) / (2 * s)) -
      (e₀₁ - (b₀₀ * b₀₁ + b₁₀ * b₁₁) / (2 * s)) ^ 2)
    (h3 : 0 ≤ (e₀₀ - (b₀₀ ^ 2 + b₁₀ ^ 2) / (2 * s)) *
        ((e₁₁ - (b₀₁ ^ 2 + b₁₁ ^ 2) / (2 * s)) * (e₂₂ - (b₀₂ ^ 2 + b₁₂ ^ 2) / (2 * s)) -
          (e₁₂ - (b₀₁ * b₀₂ + b₁₁ * b₁₂) / (2 * s)) ^ 2) -
      (e₀₁ - (b₀₀ * b₀₁ + b₁₀ * b₁₁) / (2 * s)) *
        ((e₀₁ - (b₀₀ * b₀₁ + b₁₀ * b₁₁) / (2 * s)) * (e₂₂ - (b₀₂ ^ 2 + b₁₂ ^ 2) / (2 * s)) -
          (e₁₂ - (b₀₁ * b₀₂ + b₁₁ * b₁₂) / (2 * s)) *
            (e₀₂ - (b₀₀ * b₀₂ + b₁₀ * b₁₂) / (2 * s))) +
      (e₀₂ - (b₀₀ * b₀₂ + b₁₀ * b₁₂) / (2 * s)) *
        ((e₀₁ - (b₀₀ * b₀₁ + b₁₀ * b₁₁) / (2 * s)) * (e₁₂ - (b₀₁ * b₀₂ + b₁₁ * b₁₂) / (2 * s)) -
          (e₁₁ - (b₀₁ ^ 2 + b₁₁ ^ 2) / (2 * s)) * (e₀₂ - (b₀₀ * b₀₂ + b₁₀ * b₁₂) / (2 * s))))
    (p₀ p₁ q₀ q₁ q₂ : MvPolynomial (Fin n) ℝ) :
    IsSumSq (C (2 * s) * (p₀ ^ 2 + p₁ ^ 2) +
      C (2 * b₀₀) * (p₀ * q₀) + C (2 * b₀₁) * (p₀ * q₁) + C (2 * b₀₂) * (p₀ * q₂) +
      C (2 * b₁₀) * (p₁ * q₀) + C (2 * b₁₁) * (p₁ * q₁) + C (2 * b₁₂) * (p₁ * q₂) +
      C e₀₀ * q₀ ^ 2 + C (2 * e₀₁) * (q₀ * q₁) + C (2 * e₀₂) * (q₀ * q₂) +
      C e₁₁ * q₁ ^ 2 + C (2 * e₁₂) * (q₁ * q₂) + C e₂₂ * q₂ ^ 2) := by
  have h2s : (2 * s : ℝ) ≠ 0 := by linarith
  have h2s_nonneg : 0 ≤ (2 * s : ℝ) := by linarith
  set w : ℝ := 2 * s
  set r₀₀ := b₀₀ / w
  set r₀₁ := b₀₁ / w
  set r₀₂ := b₀₂ / w
  set r₁₀ := b₁₀ / w
  set r₁₁ := b₁₁ / w
  set r₁₂ := b₁₂ / w
  set a₀₀ := e₀₀ - (b₀₀ ^ 2 + b₁₀ ^ 2) / w
  set a₀₁ := e₀₁ - (b₀₀ * b₀₁ + b₁₀ * b₁₁) / w
  set a₀₂ := e₀₂ - (b₀₀ * b₀₂ + b₁₀ * b₁₂) / w
  set a₁₁ := e₁₁ - (b₀₁ ^ 2 + b₁₁ ^ 2) / w
  set a₁₂ := e₁₂ - (b₀₁ * b₀₂ + b₁₁ * b₁₂) / w
  set a₂₂ := e₂₂ - (b₀₂ ^ 2 + b₁₂ ^ 2) / w
  let u₀ : MvPolynomial (Fin n) ℝ := p₀ + C r₀₀ * q₀ + C r₀₁ * q₁ + C r₀₂ * q₂
  let u₁ : MvPolynomial (Fin n) ℝ := p₁ + C r₁₀ * q₀ + C r₁₁ * q₁ + C r₁₂ * q₂
  have hschur : IsSumSq (C a₀₀ * q₀ ^ 2 + C (2 * a₀₁) * (q₀ * q₁) + C (2 * a₀₂) * (q₀ * q₂) +
      C a₁₁ * q₁ ^ 2 + C (2 * a₁₂) * (q₁ * q₂) + C a₂₂ * q₂ ^ 2) :=
    isSumSq_symm3 h1 h2 h3 q₀ q₁ q₂
  have hb₀₀ : b₀₀ = w * r₀₀ := by dsimp [r₀₀]; field_simp
  have hb₀₁ : b₀₁ = w * r₀₁ := by dsimp [r₀₁]; field_simp
  have hb₀₂ : b₀₂ = w * r₀₂ := by dsimp [r₀₂]; field_simp
  have hb₁₀ : b₁₀ = w * r₁₀ := by dsimp [r₁₀]; field_simp
  have hb₁₁ : b₁₁ = w * r₁₁ := by dsimp [r₁₁]; field_simp
  have hb₁₂ : b₁₂ = w * r₁₂ := by dsimp [r₁₂]; field_simp
  have he₀₀ : e₀₀ = a₀₀ + w * (r₀₀ ^ 2 + r₁₀ ^ 2) := by
    dsimp [a₀₀, r₀₀, r₁₀]; field_simp; ring
  have he₀₁ : e₀₁ = a₀₁ + w * (r₀₀ * r₀₁ + r₁₀ * r₁₁) := by
    dsimp [a₀₁, r₀₀, r₀₁, r₁₀, r₁₁]; field_simp; ring
  have he₀₂ : e₀₂ = a₀₂ + w * (r₀₀ * r₀₂ + r₁₀ * r₁₂) := by
    dsimp [a₀₂, r₀₀, r₀₂, r₁₀, r₁₂]; field_simp; ring
  have he₁₁ : e₁₁ = a₁₁ + w * (r₀₁ ^ 2 + r₁₁ ^ 2) := by
    dsimp [a₁₁, r₀₁, r₁₁]; field_simp; ring
  have he₁₂ : e₁₂ = a₁₂ + w * (r₀₁ * r₀₂ + r₁₁ * r₁₂) := by
    dsimp [a₁₂, r₀₁, r₀₂, r₁₁, r₁₂]; field_simp; ring
  have he₂₂ : e₂₂ = a₂₂ + w * (r₀₂ ^ 2 + r₁₂ ^ 2) := by
    dsimp [a₂₂, r₀₂, r₁₂]; field_simp; ring
  have hid :
      C w * (p₀ ^ 2 + p₁ ^ 2) +
        C (2 * b₀₀) * (p₀ * q₀) + C (2 * b₀₁) * (p₀ * q₁) + C (2 * b₀₂) * (p₀ * q₂) +
        C (2 * b₁₀) * (p₁ * q₀) + C (2 * b₁₁) * (p₁ * q₁) + C (2 * b₁₂) * (p₁ * q₂) +
        C e₀₀ * q₀ ^ 2 + C (2 * e₀₁) * (q₀ * q₁) + C (2 * e₀₂) * (q₀ * q₂) +
        C e₁₁ * q₁ ^ 2 + C (2 * e₁₂) * (q₁ * q₂) + C e₂₂ * q₂ ^ 2 =
      C w * u₀ ^ 2 + C w * u₁ ^ 2 +
        (C a₀₀ * q₀ ^ 2 + C (2 * a₀₁) * (q₀ * q₁) + C (2 * a₀₂) * (q₀ * q₂) +
          C a₁₁ * q₁ ^ 2 + C (2 * a₁₂) * (q₁ * q₂) + C a₂₂ * q₂ ^ 2) := by
    rw [he₀₀, he₀₁, he₀₂, he₁₁, he₁₂, he₂₂, hb₀₀, hb₀₁, hb₀₂, hb₁₀, hb₁₁, hb₁₂]
    dsimp [u₀, u₁]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  rw [show C (2 * s) = (C w : MvPolynomial (Fin n) ℝ) from rfl, hid]
  exact ((isSumSq_C_mul_sq h2s_nonneg u₀).add (isSumSq_C_mul_sq h2s_nonneg u₁)).add hschur

/-- Helper matching a homogeneous bivariate quartic polynomial to its $3 \times 3$ Gram form. -/
private lemma homog4_eq_symm3 {c4 c3 c2 c1 c0 a₀₀ a₀₁ a₀₂ a₁₁ a₁₂ a₂₂ : ℝ}
    (h4 : c4 = a₀₀) (h3 : c3 = 2 * a₀₁) (h2 : c2 = 2 * a₀₂ + a₁₁)
    (h1 : c1 = 2 * a₁₂) (h0 : c0 = a₂₂) :
    C c4 * X (0 : Fin 2) ^ 4 + C c3 * (X 0 ^ 3 * X 1) + C c2 * (X 0 ^ 2 * X 1 ^ 2) +
      C c1 * (X 0 * X 1 ^ 3) + C c0 * X 1 ^ 4 =
    C a₀₀ * (X 0 ^ 2) ^ 2 + C (2 * a₀₁) * (X 0 ^ 2 * (X 0 * X 1)) +
      C (2 * a₀₂) * (X 0 ^ 2 * X 1 ^ 2) + C a₁₁ * (X 0 * X 1) ^ 2 +
      C (2 * a₁₂) * (X 0 * X 1 * X 1 ^ 2) + C a₂₂ * (X 1 ^ 2) ^ 2 := by
  rw [h4, h3, h2, h1, h0, map_add]
  ring

/-- Symbolic formula for the polynomial expression
$-f \cdot \nabla V - (s_0 x_1^2 + 2 s_1 x_1 x_2 + s_2 x_2^2)(\|x\|_2^2 - \beta) - \|x\|_4^4$
for a homogeneous bivariate quartic $V$ and an affine planar vector field $f(x) = A x + d$. -/
private lemma affine_homog4_quad_mult_eq2_expansion
    (c4 c3 c2 c1 c0 a₁₁ a₁₂ d₁ a₂₁ a₂₂ d₂ s₀ s₁ s₂ β : ℝ) :
    -polyDirectionalDeriv
        (fun j : Fin 2 ↦
          if j = 0 then C a₁₁ * X 0 + C a₁₂ * X 1 + C d₁
          else C a₂₁ * X 0 + C a₂₂ * X 1 + C d₂)
        (C c4 * X 0 ^ 4 + C c3 * (X 0 ^ 3 * X 1) + C c2 * (X 0 ^ 2 * X 1 ^ 2) +
          C c1 * (X 0 * X 1 ^ 3) + C c0 * X 1 ^ 4) -
        (C s₀ * X 0 ^ 2 + C (2 * s₁) * (X 0 * X 1) + C s₂ * X 1 ^ 2) *
          (normSqPoly 2 - C β) - C (1 : ℝ) * lpEvenPoly 2 2 =
      C (s₀ * β) * X 0 ^ 2 + C (2 * (s₁ * β)) * (X 0 * X 1) + C (s₂ * β) * X 1 ^ 2 +
        C (-(4 * c4 * d₁ + c3 * d₂)) * X 0 ^ 3 +
        C (-(3 * c3 * d₁ + 2 * c2 * d₂)) * (X 0 ^ 2 * X 1) +
        C (-(2 * c2 * d₁ + 3 * c1 * d₂)) * (X 0 * X 1 ^ 2) +
        C (-(c1 * d₁ + 4 * c0 * d₂)) * X 1 ^ 3 +
        C (-(4 * c4 * a₁₁ + c3 * a₂₁) - s₀ - 1) * X 0 ^ 4 +
        C (-(4 * c4 * a₁₂ + 3 * c3 * a₁₁ + c3 * a₂₂ + 2 * c2 * a₂₁) - 2 * s₁) *
          (X 0 ^ 3 * X 1) +
        C (-(3 * c3 * a₁₂ + 2 * c2 * a₁₁ + 2 * c2 * a₂₂ + 3 * c1 * a₂₁) - s₀ - s₂) *
          (X 0 ^ 2 * X 1 ^ 2) +
        C (-(2 * c2 * a₁₂ + c1 * a₁₁ + 3 * c1 * a₂₂ + 4 * c0 * a₂₁) - 2 * s₁) *
          (X 0 * X 1 ^ 3) +
        C (-(c1 * a₁₂ + 4 * c0 * a₂₂) - s₂ - 1) * X 1 ^ 4 := by
  rw [polyDirectionalDeriv_def, normSqPoly_def, lpEvenPoly_def, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [ite_true, ite_false, Fin.isValue, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
    map_add, map_sub, map_mul, map_neg, map_one, map_ofNat, one_mul, Derivation.leibniz,
    MvPolynomial.pderiv_C, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, smul_eq_mul,
    Pi.single_eq_same, Pi.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide),
    Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
  ring

/-- Symbolic formula for the polynomial expression
$-f \cdot \nabla V - s \|x\|_2^2 (\|x\|_2^2 - \beta) - \|x\|_4^4$
for a homogeneous bivariate quartic $V$ and an affine planar vector field $f(x) = A x + d$. -/
private lemma affine_homog4_eq2_expansion
    (c4 c3 c2 c1 c0 a₁₁ a₁₂ d₁ a₂₁ a₂₂ d₂ s β : ℝ) :
    -polyDirectionalDeriv
        (fun j : Fin 2 ↦
          if j = 0 then C a₁₁ * X 0 + C a₁₂ * X 1 + C d₁
          else C a₂₁ * X 0 + C a₂₂ * X 1 + C d₂)
        (C c4 * X 0 ^ 4 + C c3 * (X 0 ^ 3 * X 1) + C c2 * (X 0 ^ 2 * X 1 ^ 2) +
          C c1 * (X 0 * X 1 ^ 3) + C c0 * X 1 ^ 4) -
        (C s * normSqPoly 2) * (normSqPoly 2 - C β) - C (1 : ℝ) * lpEvenPoly 2 2 =
      C (s * β) * (X 0 ^ 2 + X 1 ^ 2) +
        C (-(4 * c4 * d₁ + c3 * d₂)) * (X 0 ^ 3) +
        C (-(3 * c3 * d₁ + 2 * c2 * d₂)) * (X 0 ^ 2 * X 1) +
        C (-(2 * c2 * d₁ + 3 * c1 * d₂)) * (X 0 * X 1 ^ 2) +
        C (-(c1 * d₁ + 4 * c0 * d₂)) * (X 1 ^ 3) +
        C (-(4 * c4 * a₁₁ + c3 * a₂₁) - s - 1) * X 0 ^ 4 +
        C (-(4 * c4 * a₁₂ + 3 * c3 * a₁₁ + c3 * a₂₂ + 2 * c2 * a₂₁)) * (X 0 ^ 3 * X 1) +
        C (-(3 * c3 * a₁₂ + 2 * c2 * a₁₁ + 2 * c2 * a₂₂ + 3 * c1 * a₂₁) - 2 * s) *
          (X 0 ^ 2 * X 1 ^ 2) +
        C (-(2 * c2 * a₁₂ + c1 * a₁₁ + 3 * c1 * a₂₂ + 4 * c0 * a₂₁)) * (X 0 * X 1 ^ 3) +
        C (-(c1 * a₁₂ + 4 * c0 * a₂₂) - s - 1) * X 1 ^ 4 := by
  rw [polyDirectionalDeriv_def, normSqPoly_def, lpEvenPoly_def, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [ite_true, ite_false, Fin.isValue, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
    map_add, map_sub, map_mul, map_neg, map_one, map_ofNat, one_mul, Derivation.leibniz,
    MvPolynomial.pderiv_C, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, smul_eq_mul,
    Pi.single_eq_same, Pi.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide),
    Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
  ring

/-- Helper matching a degree-2+3+4 bivariate polynomial to a general $2+3$ block quadratic form. -/
private lemma deg234_eq_block_2_3_gen
    {w00 w01 w11 k30 k21 k12 k03 k40 k31 k22 k13 k04
      c₀₀ c₀₁ c₁₁ b₀₀ b₀₁ b₀₂ b₁₀ b₁₁ b₁₂ e₀₀ e₀₁ e₀₂ e₁₁ e₁₂ e₂₂ : ℝ}
    (h00 : w00 = c₀₀) (h01 : w01 = 2 * c₀₁) (h11 : w11 = c₁₁)
    (h30 : k30 = 2 * b₀₀) (h21 : k21 = 2 * (b₀₁ + b₁₀))
    (h12 : k12 = 2 * (b₀₂ + b₁₁)) (h03 : k03 = 2 * b₁₂) (h40 : k40 = e₀₀)
    (h31 : k31 = 2 * e₀₁) (h22 : k22 = 2 * e₀₂ + e₁₁) (h13 : k13 = 2 * e₁₂)
    (h04 : k04 = e₂₂) :
    C w00 * X (0 : Fin 2) ^ 2 + C w01 * (X 0 * X 1) + C w11 * X 1 ^ 2 +
      C k30 * X 0 ^ 3 + C k21 * (X 0 ^ 2 * X 1) +
      C k12 * (X 0 * X 1 ^ 2) + C k03 * X 1 ^ 3 + C k40 * X 0 ^ 4 +
      C k31 * (X 0 ^ 3 * X 1) + C k22 * (X 0 ^ 2 * X 1 ^ 2) +
      C k13 * (X 0 * X 1 ^ 3) + C k04 * X 1 ^ 4 =
    C c₀₀ * X 0 ^ 2 + C (2 * c₀₁) * (X 0 * X 1) + C c₁₁ * X 1 ^ 2 +
      C (2 * b₀₀) * (X 0 * X 0 ^ 2) + C (2 * b₀₁) * (X 0 * (X 0 * X 1)) +
      C (2 * b₀₂) * (X 0 * X 1 ^ 2) + C (2 * b₁₀) * (X 1 * X 0 ^ 2) +
      C (2 * b₁₁) * (X 1 * (X 0 * X 1)) + C (2 * b₁₂) * (X 1 * X 1 ^ 2) +
      C e₀₀ * (X 0 ^ 2) ^ 2 + C (2 * e₀₁) * (X 0 ^ 2 * (X 0 * X 1)) +
      C (2 * e₀₂) * (X 0 ^ 2 * X 1 ^ 2) + C e₁₁ * (X 0 * X 1) ^ 2 +
      C (2 * e₁₂) * (X 0 * X 1 * X 1 ^ 2) + C e₂₂ * (X 1 ^ 2) ^ 2 := by
  rw [h00, h01, h11, h30, h21, h12, h03, h40, h31, h22, h13, h04]
  simp only [map_add, map_mul, map_ofNat]
  ring

/-- Helper matching a degree-2+3+4 bivariate polynomial to a $2+3$ block quadratic form with scalar
top-left block $2 s I_2$. -/
private lemma deg234_eq_block_2_3
    {w k30 k21 k12 k03 k40 k31 k22 k13 k04 s b₀₀ b₀₁ b₀₂ b₁₀ b₁₁ b₁₂ e₀₀ e₀₁ e₀₂ e₁₁ e₁₂ e₂₂ : ℝ}
    (hw : w = 2 * s) (h30 : k30 = 2 * b₀₀) (h21 : k21 = 2 * (b₀₁ + b₁₀))
    (h12 : k12 = 2 * (b₀₂ + b₁₁)) (h03 : k03 = 2 * b₁₂) (h40 : k40 = e₀₀)
    (h31 : k31 = 2 * e₀₁) (h22 : k22 = 2 * e₀₂ + e₁₁) (h13 : k13 = 2 * e₁₂)
    (h04 : k04 = e₂₂) :
    C w * (X (0 : Fin 2) ^ 2 + X 1 ^ 2) + C k30 * X 0 ^ 3 + C k21 * (X 0 ^ 2 * X 1) +
      C k12 * (X 0 * X 1 ^ 2) + C k03 * X 1 ^ 3 + C k40 * X 0 ^ 4 +
      C k31 * (X 0 ^ 3 * X 1) + C k22 * (X 0 ^ 2 * X 1 ^ 2) +
      C k13 * (X 0 * X 1 ^ 3) + C k04 * X 1 ^ 4 =
    C (2 * s) * (X 0 ^ 2 + X 1 ^ 2) +
      C (2 * b₀₀) * (X 0 * X 0 ^ 2) + C (2 * b₀₁) * (X 0 * (X 0 * X 1)) +
      C (2 * b₀₂) * (X 0 * X 1 ^ 2) + C (2 * b₁₀) * (X 1 * X 0 ^ 2) +
      C (2 * b₁₁) * (X 1 * (X 0 * X 1)) + C (2 * b₁₂) * (X 1 * X 1 ^ 2) +
      C e₀₀ * (X 0 ^ 2) ^ 2 + C (2 * e₀₁) * (X 0 ^ 2 * (X 0 * X 1)) +
      C (2 * e₀₂) * (X 0 ^ 2 * X 1 ^ 2) + C e₁₁ * (X 0 * X 1) ^ 2 +
      C (2 * e₁₂) * (X 0 * X 1 * X 1 ^ 2) + C e₂₂ * (X 1 ^ 2) ^ 2 := by
  rw [hw, h30, h21, h12, h03, h40, h31, h22, h13, h04]
  simp only [map_add, map_mul, map_ofNat]
  ring

/-- Criterion for positive definiteness of a symmetric $2 \times 2$ real matrix via its leading
entry and determinant. -/
private lemma posDef_of_symm_fin2 {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hsym : M 0 1 = M 1 0) (h00 : 0 < M 0 0) (hdet : 0 < M 0 0 * M 1 1 - M 0 1 ^ 2) :
    M.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [hsym]
  · simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, hsym]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext i
      fin_cases i
      · exact h.1
      · exact h.2
    have hquad : M 0 0 * (x 0 * (M 0 0 * x 0 + M 1 0 * x 1) +
        x 1 * (M 1 0 * x 0 + M 1 1 * x 1)) =
        (M 0 0 * x 0 + M 1 0 * x 1) ^ 2 + (M 0 0 * M 1 1 - M 1 0 ^ 2) * (x 1) ^ 2 := by
      ring
    have hdet' : 0 < M 0 0 * M 1 1 - M 1 0 ^ 2 := by rwa [← hsym]
    have hrhs_pos :
        0 < (M 0 0 * x 0 + M 1 0 * x 1) ^ 2 + (M 0 0 * M 1 1 - M 1 0 ^ 2) * (x 1) ^ 2 := by
      rcases hne with hx0 | hx1
      · by_cases h1 : x 1 = 0
        · rw [h1]
          have hnz : M 0 0 * x 0 ≠ 0 := mul_ne_zero (ne_of_gt h00) hx0
          nlinarith [sq_pos_of_ne_zero hnz]
        · nlinarith [sq_nonneg (M 0 0 * x 0 + M 1 0 * x 1), sq_pos_of_ne_zero h1]
      · nlinarith [sq_nonneg (M 0 0 * x 0 + M 1 0 * x 1), sq_pos_of_ne_zero hx1]
    nlinarith

/-! ### Section IV-B: Affine Switched System with 2 Equilibrium Points -/

/-- Polynomial vector fields of the two-mode planar affine switched system of Example IV-B
(Eq. (10), `Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:299-303`):
$f_1(x) = (x_2, -0.1 x_1 - 2 x_2)$ and $f_2(x) = (x_2 + 1, -2 x_1 - 2 x_2 + 1)$. -/
noncomputable def ex2Field : Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℝ
  | ⟨0, _⟩, ⟨0, _⟩ => X 1
  | ⟨0, _⟩, ⟨1, _⟩ => -C (1 / 10 : ℝ) * X 0 - C (2 : ℝ) * X 1
  | ⟨1, _⟩, ⟨0, _⟩ => X 1 + 1
  | ⟨1, _⟩, ⟨1, _⟩ => -C (2 : ℝ) * X 0 - C (2 : ℝ) * X 1 + 1

/-- Subsystem 1 of Example IV-B has unique equilibrium $(0, 0)$. -/
theorem ex2Field_zero_eq_zero_iff (x : EuclideanSpace ℝ (Fin 2)) :
    polyVecEval (ex2Field 0) x = 0 ↔ x 0 = 0 ∧ x 1 = 0 := by
  constructor
  · intro h
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    have h1 := congrFun (congrArg WithLp.ofLp h) 1
    simp [ex2Field] at h0 h1
    constructor <;> linarith
  · rintro ⟨hx0, hx1⟩
    ext j
    fin_cases j <;> simp [ex2Field, hx0, hx1]

/-- Subsystem 2 of Example IV-B has unique equilibrium $(3/2, -1)$, distinct from the origin
(`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:304`). -/
theorem ex2Field_one_eq_zero_iff (x : EuclideanSpace ℝ (Fin 2)) :
    polyVecEval (ex2Field 1) x = 0 ↔ x 0 = 3 / 2 ∧ x 1 = -1 := by
  constructor
  · intro h
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    have h1 := congrFun (congrArg WithLp.ofLp h) 1
    simp [ex2Field] at h0 h1
    constructor <;> linarith
  · rintro ⟨hx0, hx1⟩
    ext j
    fin_cases j
    · simp [ex2Field, hx1]
    · simp [ex2Field, hx0, hx1]; ring

/-- The degree-4 homogeneous polynomial Lyapunov function $V(x)$ of Example IV-B
(Eq. (11), `Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:308-311`). -/
noncomputable def ex2LyapunovPoly : MvPolynomial (Fin 2) ℝ :=
  C (4368 / 10 : ℝ) * X 0 ^ 4 + C (9292 / 10 : ℝ) * (X 0 ^ 3 * X 1) +
    C (9631 / 10 : ℝ) * (X 0 ^ 2 * X 1 ^ 2) +
    C (5192 / 10 : ℝ) * (X 0 * X 1 ^ 3) + C (1681 / 10 : ℝ) * X 1 ^ 4

/-- Exact SOS certificate showing $V(x) - \|x\|_4^4$ is SOS for Example IV-B. -/
theorem isSumSq_ex2LyapunovPoly_sub_lpEven :
    IsSumSq (ex2LyapunovPoly - lpEvenPoly 2 2) := by
  have h := isSumSq_symm3 (n := 2)
    (a₀₀ := 4358 / 10) (a₀₁ := 4646 / 10) (a₀₂ := 100)
    (a₁₁ := 7631 / 10) (a₁₂ := 2596 / 10) (a₂₂ := 1671 / 10)
    (by norm_num) (by norm_num) (by norm_num)
    (X 0 ^ 2) (X 0 * X 1) (X 1 ^ 2)
  have hsub : ex2LyapunovPoly - lpEvenPoly 2 2 =
      C (4368 / 10 - 1 : ℝ) * X 0 ^ 4 + C (9292 / 10 : ℝ) * (X 0 ^ 3 * X 1) +
        C (9631 / 10 : ℝ) * (X 0 ^ 2 * X 1 ^ 2) +
        C (5192 / 10 : ℝ) * (X 0 * X 1 ^ 3) + C (1681 / 10 - 1 : ℝ) * X 1 ^ 4 := by
    rw [ex2LyapunovPoly, lpEvenPoly_def, Fin.sum_univ_two]
    simp only [map_sub, map_one]
    ring
  rw [hsub, homog4_eq_symm3 (a₀₀ := 4358 / 10) (a₀₁ := 4646 / 10) (a₀₂ := 100)
    (a₁₁ := 7631 / 10) (a₁₂ := 2596 / 10) (a₂₂ := 1671 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact h

/-- `ex2LyapunovPoly` is SOS (`IsSumSq`). -/
theorem isSumSq_ex2LyapunovPoly : IsSumSq ex2LyapunovPoly := by
  have hlp : IsSumSq (lpEvenPoly 2 2) := by
    rw [lpEvenPoly_def, Fin.sum_univ_two]
    have h0 : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ (2 * 2) = X 0 ^ 2 * X 0 ^ 2 := by ring
    have h1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ (2 * 2) = X 1 ^ 2 * X 1 ^ 2 := by ring
    rw [h0, h1]
    exact (IsSumSq.mul_self _).add (IsSumSq.mul_self _)
  have heq : ex2LyapunovPoly = (ex2LyapunovPoly - lpEvenPoly 2 2) + lpEvenPoly 2 2 := by ring
  rw [heq]
  exact isSumSq_ex2LyapunovPoly_sub_lpEven.add hlp

/-- `ex2LyapunovPoly` dominates $\|x\|_4^4$ pointwise ($\delta = 1, \ell = 2$). -/
theorem ex2LyapunovPoly_ge_lpEven (x : EuclideanSpace ℝ (Fin 2)) :
    (1 : ℝ) * lpEvenNormPow 2 x ≤ polyEval ex2LyapunovPoly x := by
  have h := polyEval_nonneg_of_isSumSq isSumSq_ex2LyapunovPoly_sub_lpEven x
  simp only [polyEval_sub, polyEval_lpEvenPoly] at h
  linarith

/-- Explicit SOS multipliers $p_i(x)$ for both modes of Example IV-B:
$p_0(x) = 0$ and $p_1(x) = 483 x_1^2 + 674 x_1 x_2 + 320 x_2^2$. -/
noncomputable def ex2Multipliers : Fin 2 → MvPolynomial (Fin 2) ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => C (483 : ℝ) * X 0 ^ 2 + C (2 * 337 : ℝ) * (X 0 * X 1) + C (320 : ℝ) * X 1 ^ 2

/-- Both multipliers `ex2Multipliers i` are sums of squares (`IsSumSq`). -/
theorem isSumSq_ex2Multipliers (i : Fin 2) : IsSumSq (ex2Multipliers i) := by
  fin_cases i
  · exact IsSumSq.zero
  · exact isSumSq_symm2 (a₀₀ := 483) (a₀₁ := 337) (a₁₁ := 320)
      (by norm_num) (by norm_num) (X 0) (X 1)

/-- Exact SOS certificate for mode 1 of Example IV-B in equation (2) with $p_0 = 0$,
$\beta = 3.3$, $\delta = 1$, $\ell = 2$. -/
theorem ex2_mode0_sos_certificate :
    IsSumSq (-polyDirectionalDeriv (ex2Field 0) ex2LyapunovPoly -
      (0 : MvPolynomial (Fin 2) ℝ) * (normSqPoly 2 - C (33 / 10 : ℝ)) -
      C (1 : ℝ) * lpEvenPoly 2 2) := by
  have h := isSumSq_symm3 (n := 2)
    (a₀₀ := 2298 / 25) (a₀₁ := 15191 / 100) (a₀₂ := -100)
    (a₁₁ := 35514 / 25) (a₁₂ := 15703 / 25) (a₂₂ := 4123 / 5)
    (by norm_num) (by norm_num) (by norm_num)
    (X 0 ^ 2) (X 0 * X 1) (X 1 ^ 2)
  have hf0 : ex2Field 0 = fun j : Fin 2 ↦
      if j = 0 then C (0 : ℝ) * X 0 + C (1 : ℝ) * X 1 + C (0 : ℝ)
      else C (-(1 / 10 : ℝ)) * X 0 + C (-2 : ℝ) * X 1 + C (0 : ℝ) := by
    ext j; fin_cases j
    · simp [ex2Field]
    · simp [ex2Field]; ring
  have hexp := affine_homog4_eq2_expansion (4368 / 10) (9292 / 10) (9631 / 10) (5192 / 10)
    (1681 / 10) 0 1 0 (-(1 / 10)) (-2) 0 0 (33 / 10)
  have hlhs : -polyDirectionalDeriv (ex2Field 0) ex2LyapunovPoly -
      (0 : MvPolynomial (Fin 2) ℝ) * (normSqPoly 2 - C (33 / 10 : ℝ)) -
      C (1 : ℝ) * lpEvenPoly 2 2 =
      C (-(4 * (4368 / 10 : ℝ) * 0 + 9292 / 10 * -(1 / 10)) - 0 - 1) * X 0 ^ 4 +
        C (-(4 * (4368 / 10 : ℝ) * 1 + 3 * (9292 / 10) * 0 + 9292 / 10 * -2 +
          2 * (9631 / 10) * -(1 / 10))) * (X 0 ^ 3 * X 1) +
        C (-(3 * (9292 / 10 : ℝ) * 1 + 2 * (9631 / 10) * 0 + 2 * (9631 / 10) * -2 +
          3 * (5192 / 10) * -(1 / 10)) - 2 * 0) * (X 0 ^ 2 * X 1 ^ 2) +
        C (-(2 * (9631 / 10 : ℝ) * 1 + 5192 / 10 * 0 + 3 * (5192 / 10) * -2 +
          4 * (1681 / 10) * -(1 / 10))) * (X 0 * X 1 ^ 3) +
        C (-(5192 / 10 * 1 + 4 * (1681 / 10 : ℝ) * -2) - 0 - 1) * X 1 ^ 4 := by
    rw [hf0, ex2LyapunovPoly]
    have h0 : (C (0 : ℝ) * normSqPoly 2 : MvPolynomial (Fin 2) ℝ) = 0 := by simp
    rw [← h0, hexp]
    simp only [mul_zero, zero_mul, add_zero, neg_zero, map_zero, zero_add]
  rw [hlhs, homog4_eq_symm3 (a₀₀ := 2298 / 25) (a₀₁ := 15191 / 100) (a₀₂ := -100)
    (a₁₁ := 35514 / 25) (a₁₂ := 15703 / 25) (a₂₂ := 4123 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact h

/-- Complete exact SOS certificate for equation (2) across both modes of Example IV-B with
$\beta = 3.3$, $\delta = 1$, $\ell = 2$
(`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:307-312`). -/
theorem ex2_eq2_sos_certificate (i : Fin 2) :
    IsSumSq (-polyDirectionalDeriv (ex2Field i) ex2LyapunovPoly -
      ex2Multipliers i * (normSqPoly 2 - C (33 / 10 : ℝ)) - C (1 : ℝ) * lpEvenPoly 2 2) := by
  fin_cases i
  · exact ex2_mode0_sos_certificate
  · have hf : ex2Field 1 = fun j : Fin 2 ↦
        if j = 0 then C (0 : ℝ) * X 0 + C (1 : ℝ) * X 1 + C (1 : ℝ)
        else C (-2 : ℝ) * X 0 + C (-2 : ℝ) * X 1 + C (1 : ℝ) := by
      ext j; fin_cases j <;> simp [ex2Field]; ring
    have hexp := affine_homog4_quad_mult_eq2_expansion (4368 / 10) (9292 / 10) (9631 / 10)
      (5192 / 10) (1681 / 10) 0 1 1 (-2) (-2) 1 483 337 320 (33 / 10)
    change IsSumSq (-polyDirectionalDeriv (ex2Field 1) ex2LyapunovPoly -
      ex2Multipliers 1 * (normSqPoly 2 - C (33 / 10 : ℝ)) - C (1 : ℝ) * lpEvenPoly 2 2)
    rw [hf, ex2LyapunovPoly,
      show ex2Multipliers 1 =
        C (483 : ℝ) * X 0 ^ 2 + C (2 * 337 : ℝ) * (X 0 * X 1) + C (320 : ℝ) * X 1 ^ 2 from rfl,
      hexp]
    rw [deg234_eq_block_2_3_gen
      (c₀₀ := 15939 / 10) (c₀₁ := 11121 / 10) (c₁₁ := 1056)
      (b₀₀ := -(6691 / 5)) (b₀₁ := -(30529 / 20)) (b₀₂ := -(10219 / 20))
      (b₁₀ := -(16609 / 20)) (b₁₁ := -(24619 / 20)) (b₁₂ := -(2979 / 5))
      (e₀₀ := 6872 / 5) (e₀₁ := 8224 / 5) (e₀₂ := 476)
      (e₁₁ := 2425) (e₁₂ := 9299 / 10) (e₂₂ := 2523 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]
    exact isSumSq_block_2_3_gen (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (X 0) (X 1) (X 0 ^ 2) (X 0 * X 1) (X 1 ^ 2)

/-- Exact SOS certificate for equation (5) of Example IV-B at $\beta = 3.3$ and $\gamma = 8725$
(`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:312`): there exists an explicit SOS
multiplier $q(x)$ such that $-(V(x) - 8725) + q(x)(\|x\|_2^2 - 3.3)$ is SOS. -/
theorem ex2_sublevel_sos_certificate :
    ∃ q : MvPolynomial (Fin 2) ℝ, IsSumSq q ∧
      IsSumSq (-(ex2LyapunovPoly - C (8725 : ℝ)) + q * (normSqPoly 2 - C (33 / 10 : ℝ))) := by
  let K : ℝ := 8725 / ((33 / 10 : ℝ) ^ 2)
  let q : MvPolynomial (Fin 2) ℝ := C K * normSqPoly 2 + C (8725 / (33 / 10 : ℝ))
  have hq_sos : IsSumSq q := by
    have hns : IsSumSq (normSqPoly 2) := by
      rw [normSqPoly_def, Fin.sum_univ_two, sq, sq]
      exact (IsSumSq.mul_self _).add (IsSumSq.mul_self _)
    exact ((isSumSq_C_of_nonneg (by positivity : (0 : ℝ) ≤ K)).mul hns).add
      (isSumSq_C_of_nonneg (by norm_num))
  refine ⟨q, hq_sos, ?_⟩
  have h := isSumSq_symm3 (n := 2)
    (a₀₀ := K - 4368 / 10) (a₀₁ := -(9292 / 20)) (a₀₂ := -121)
    (a₁₁ := 2 * K - 9631 / 10 + 242) (a₁₂ := -(5192 / 20)) (a₂₂ := K - 1681 / 10)
    (by dsimp [K]; norm_num) (by dsimp [K]; norm_num) (by dsimp [K]; norm_num)
    (X 0 ^ 2) (X 0 * X 1) (X 1 ^ 2)
  have hcancel : C (8725 : ℝ) - C (8725 / (33 / 10 : ℝ)) * C (33 / 10 : ℝ) =
      (0 : MvPolynomial (Fin 2) ℝ) := by
    rw [← map_mul, ← map_sub]
    have : (8725 : ℝ) - 8725 / (33 / 10) * (33 / 10) = 0 := by norm_num
    rw [this, map_zero]
  have hlin : C (8725 / (33 / 10 : ℝ)) - C K * C (33 / 10 : ℝ) =
      (0 : MvPolynomial (Fin 2) ℝ) := by
    rw [← map_mul, ← map_sub]
    have : (8725 / (33 / 10 : ℝ)) - K * (33 / 10) = 0 := by dsimp [K]; norm_num
    rw [this, map_zero]
  have hpoly : -(ex2LyapunovPoly - C (8725 : ℝ)) + q * (normSqPoly 2 - C (33 / 10 : ℝ)) =
      C (K - 4368 / 10) * X 0 ^ 4 + C (-(9292 / 10 : ℝ)) * (X 0 ^ 3 * X 1) +
        C (2 * K - 9631 / 10) * (X 0 ^ 2 * X 1 ^ 2) +
        C (-(5192 / 10 : ℝ)) * (X 0 * X 1 ^ 3) + C (K - 1681 / 10) * X 1 ^ 4 := by
    have hsplit : -(ex2LyapunovPoly - C (8725 : ℝ)) + q * (normSqPoly 2 - C (33 / 10 : ℝ)) =
        (C K * normSqPoly 2 ^ 2 - ex2LyapunovPoly) +
          (C (8725 / (33 / 10 : ℝ)) - C K * C (33 / 10 : ℝ)) * normSqPoly 2 +
          (C (8725 : ℝ) - C (8725 / (33 / 10 : ℝ)) * C (33 / 10 : ℝ)) := by
      dsimp [q]; ring
    rw [hsplit, hlin, hcancel, zero_mul, add_zero, add_zero, ex2LyapunovPoly, normSqPoly_def,
      Fin.sum_univ_two]
    simp only [map_sub, map_mul, map_neg, map_ofNat]
    ring
  rw [hpoly, homog4_eq_symm3 (a₀₀ := K - 4368 / 10) (a₀₁ := -(9292 / 20)) (a₀₂ := -121)
    (a₁₁ := 2 * K - 9631 / 10 + 242) (a₁₂ := -(5192 / 20)) (a₂₂ := K - 1681 / 10)
    rfl (by norm_num) (by ring) (by norm_num) rfl]
  exact h

/-- End-to-end absorbing-set certificate for Example IV-B
(`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:307-313`): applying Theorem 3 to the
paper's explicit degree-4 Lyapunov polynomial `ex2LyapunovPoly` at $\beta = 3.3$ and
$\gamma = 8725$, the sublevel set $\{x \in \mathbb{R}^2 \mid V(x) \le 8725\}$ is a compact
absorbing set for equation (11) under arbitrary switching. -/
theorem isAbsorbingSet_ex2_sublevel :
    IsCompact {x : EuclideanSpace ℝ (Fin 2) | polyEval ex2LyapunovPoly x ≤ 8725} ∧
      IsAbsorbingSet (fun i ↦ polyVecEval (ex2Field i))
        {x : EuclideanSpace ℝ (Fin 2) | polyEval ex2LyapunovPoly x ≤ 8725} := by
  rcases ex2_sublevel_sos_certificate with ⟨q, hq, hsos5⟩
  exact isAbsorbingSet_sublevel_of_sos_of_beta_pos
    (β := 33 / 10) (δ := 1) (γ := 8725) (ℓ := 2)
    (by norm_num) zero_lt_one (by norm_num)
    ex2LyapunovPoly_ge_lpEven isSumSq_ex2Multipliers ex2_eq2_sos_certificate hq hsos5

/-! ### Section IV-C: Affine Switched System with 3 Equilibrium Points -/

/-- Polynomial vector fields of the three-mode planar affine switched system of Example IV-C
(Eq. (12), `Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:325-334`):
$\dot{x} = A x + b_i$ with $A = \begin{pmatrix} -1 & -1 \\ 1 & -1 \end{pmatrix}$ and
$b_1 = (1, 1)^\mathrm{T}$, $b_2 = (-1, 1)^\mathrm{T}$, $b_3 = (1, -1)^\mathrm{T}$. -/
noncomputable def ex3Field : Fin 3 → Fin 2 → MvPolynomial (Fin 2) ℝ
  | ⟨0, _⟩, ⟨0, _⟩ => -X 0 - X 1 + 1
  | ⟨0, _⟩, ⟨1, _⟩ => X 0 - X 1 + 1
  | ⟨1, _⟩, ⟨0, _⟩ => -X 0 - X 1 - 1
  | ⟨1, _⟩, ⟨1, _⟩ => X 0 - X 1 + 1
  | ⟨2, _⟩, ⟨0, _⟩ => -X 0 - X 1 + 1
  | ⟨2, _⟩, ⟨1, _⟩ => X 0 - X 1 - 1

/-- Exact equilibrium characterization for all three modes of Example IV-C:
$(0, 1)$ for mode 1, $(-1, 0)$ for mode 2, and $(1, 0)$ for mode 3. -/
theorem ex3Field_eq_zero_iff (x : EuclideanSpace ℝ (Fin 2)) :
    (polyVecEval (ex3Field 0) x = 0 ↔ x 0 = 0 ∧ x 1 = 1) ∧
    (polyVecEval (ex3Field 1) x = 0 ↔ x 0 = -1 ∧ x 1 = 0) ∧
    (polyVecEval (ex3Field 2) x = 0 ↔ x 0 = 1 ∧ x 1 = 0) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    have h1 := congrFun (congrArg WithLp.ofLp h) 1
    simp [ex3Field] at h0 h1
    constructor <;> linarith
  · rintro ⟨hx0, hx1⟩; ext j; fin_cases j <;> simp [ex3Field, hx0, hx1]
  · intro h
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    have h1 := congrFun (congrArg WithLp.ofLp h) 1
    simp [ex3Field] at h0 h1
    constructor <;> linarith
  · rintro ⟨hx0, hx1⟩; ext j; fin_cases j <;> simp [ex3Field, hx0, hx1]
  · intro h
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    have h1 := congrFun (congrArg WithLp.ofLp h) 1
    simp [ex3Field] at h0 h1
    constructor <;> linarith
  · rintro ⟨hx0, hx1⟩; ext j; fin_cases j <;> simp [ex3Field, hx0, hx1]

/-- The degree-4 homogeneous common Lyapunov function $V(x)$ of Example IV-C
(`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:336-339`). -/
noncomputable def ex3LyapunovPoly : MvPolynomial (Fin 2) ℝ :=
  C (87957 / 10000 : ℝ) * X 0 ^ 4 + C (18977 / 10000 : ℝ) * (X 0 ^ 3 * X 1) +
    C (174811 / 10000 : ℝ) * (X 0 ^ 2 * X 1 ^ 2) -
    C (15706 / 10000 : ℝ) * (X 0 * X 1 ^ 3) + C (93477 / 10000 : ℝ) * X 1 ^ 4

/-- Exact SOS certificate showing $V(x) - \|x\|_4^4$ is SOS for Example IV-C. -/
theorem isSumSq_ex3LyapunovPoly_sub_lpEven :
    IsSumSq (ex3LyapunovPoly - lpEvenPoly 2 2) := by
  have h := isSumSq_symm3 (n := 2)
    (a₀₀ := 77957 / 10000) (a₀₁ := 18977 / 20000) (a₀₂ := 0)
    (a₁₁ := 174811 / 10000) (a₁₂ := -(15706 / 20000)) (a₂₂ := 83477 / 10000)
    (by norm_num) (by norm_num) (by norm_num)
    (X 0 ^ 2) (X 0 * X 1) (X 1 ^ 2)
  have hsub : ex3LyapunovPoly - lpEvenPoly 2 2 =
      C (87957 / 10000 - 1 : ℝ) * X 0 ^ 4 + C (18977 / 10000 : ℝ) * (X 0 ^ 3 * X 1) +
        C (174811 / 10000 : ℝ) * (X 0 ^ 2 * X 1 ^ 2) +
        C (-(15706 / 10000 : ℝ)) * (X 0 * X 1 ^ 3) +
        C (93477 / 10000 - 1 : ℝ) * X 1 ^ 4 := by
    rw [ex3LyapunovPoly, lpEvenPoly_def, Fin.sum_univ_two]
    simp only [map_sub, map_neg, map_one]
    ring
  rw [hsub, homog4_eq_symm3 (a₀₀ := 77957 / 10000) (a₀₁ := 18977 / 20000) (a₀₂ := 0)
    (a₁₁ := 174811 / 10000) (a₁₂ := -(15706 / 20000)) (a₂₂ := 83477 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact h

/-- `ex3LyapunovPoly` is SOS (`IsSumSq`). -/
theorem isSumSq_ex3LyapunovPoly : IsSumSq ex3LyapunovPoly := by
  have hlp : IsSumSq (lpEvenPoly 2 2) := by
    rw [lpEvenPoly_def, Fin.sum_univ_two]
    have h0 : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ (2 * 2) = X 0 ^ 2 * X 0 ^ 2 := by ring
    have h1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ (2 * 2) = X 1 ^ 2 * X 1 ^ 2 := by ring
    rw [h0, h1]
    exact (IsSumSq.mul_self _).add (IsSumSq.mul_self _)
  have heq : ex3LyapunovPoly = (ex3LyapunovPoly - lpEvenPoly 2 2) + lpEvenPoly 2 2 := by ring
  rw [heq]
  exact isSumSq_ex3LyapunovPoly_sub_lpEven.add hlp

/-- `ex3LyapunovPoly` dominates $\|x\|_4^4$ pointwise ($\delta = 1, \ell = 2$). -/
theorem ex3LyapunovPoly_ge_lpEven (x : EuclideanSpace ℝ (Fin 2)) :
    (1 : ℝ) * lpEvenNormPow 2 x ≤ polyEval ex3LyapunovPoly x := by
  have h := polyEval_nonneg_of_isSumSq isSumSq_ex3LyapunovPoly_sub_lpEven x
  simp only [polyEval_sub, polyEval_lpEvenPoly] at h
  linarith

/-- Explicit quadratic SOS multipliers $p_i(x)$ for all three modes of Example IV-C
($p_0(x) = 16 \|x\|_2^2$, $p_1(x) = 14 \|x\|_2^2$, $p_2(x) = 14 \|x\|_2^2$). -/
noncomputable def ex3Multipliers : Fin 3 → MvPolynomial (Fin 2) ℝ
  | ⟨0, _⟩ => C (16 : ℝ) * normSqPoly 2
  | ⟨1, _⟩ => C (14 : ℝ) * normSqPoly 2
  | ⟨2, _⟩ => C (14 : ℝ) * normSqPoly 2

theorem isSumSq_ex3Multipliers (i : Fin 3) : IsSumSq (ex3Multipliers i) := by
  have hns : IsSumSq (normSqPoly 2) := by
    rw [normSqPoly_def, Fin.sum_univ_two, sq, sq]
    exact (IsSumSq.mul_self _).add (IsSumSq.mul_self _)
  fin_cases i
  · exact (isSumSq_C_of_nonneg (by norm_num)).mul hns
  · exact (isSumSq_C_of_nonneg (by norm_num)).mul hns
  · exact (isSumSq_C_of_nonneg (by norm_num)).mul hns

private lemma ex3LyapunovPoly_eq_homog4 :
    ex3LyapunovPoly =
      C (87957 / 10000 : ℝ) * X 0 ^ 4 + C (18977 / 10000 : ℝ) * (X 0 ^ 3 * X 1) +
        C (174811 / 10000 : ℝ) * (X 0 ^ 2 * X 1 ^ 2) +
        C (-(15706 / 10000 : ℝ)) * (X 0 * X 1 ^ 3) + C (93477 / 10000 : ℝ) * X 1 ^ 4 := by
  rw [ex3LyapunovPoly, map_neg]
  ring

/-- Complete exact SOS certificate for equation (2) across all three modes of Example IV-C
with $\beta = 2$, $\delta = 1$, $\ell = 2$
(`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:335-339`). -/
theorem ex3_eq2_sos_certificate (i : Fin 3) :
    IsSumSq (-polyDirectionalDeriv (ex3Field i) ex3LyapunovPoly -
      ex3Multipliers i * (normSqPoly 2 - C (2 : ℝ)) - C (1 : ℝ) * lpEvenPoly 2 2) := by
  fin_cases i
  · have hf : ex3Field 0 = fun j : Fin 2 ↦
        if j = 0 then C (-1 : ℝ) * X 0 + C (-1 : ℝ) * X 1 + C (1 : ℝ)
        else C (1 : ℝ) * X 0 + C (-1 : ℝ) * X 1 + C (1 : ℝ) := by
      ext j; fin_cases j <;> simp [ex3Field] <;> ring
    have hexp := affine_homog4_eq2_expansion (87957 / 10000) (18977 / 10000) (174811 / 10000)
      (-(15706 / 10000)) (93477 / 10000) (-1) (-1) 1 1 (-1) 1 16 2
    change IsSumSq (-polyDirectionalDeriv (ex3Field 0) ex3LyapunovPoly -
      ex3Multipliers 0 * (normSqPoly 2 - C (2 : ℝ)) - C (1 : ℝ) * lpEvenPoly 2 2)
    rw [hf, ex3LyapunovPoly_eq_homog4, show ex3Multipliers 0 = C (16 : ℝ) * normSqPoly 2 from rfl,
      hexp]
    rw [deg234_eq_block_2_3 (s := 16)
      (b₀₀ := -(370805 / 20000)) (b₀₁ := -(406553 / 40000)) (b₀₂ := -(302504 / 40000))
      (b₁₀ := -(406553 / 40000)) (b₁₁ := -(302504 / 40000)) (b₁₂ := -(358202 / 20000))
      (e₀₀ := 162851 / 10000) (e₀₁ := 78114 / 20000) (e₀₂ := 12)
      (e₁₁ := 243293 / 10000) (e₁₂ := -(87110 / 20000)) (e₂₂ := 188202 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    exact isSumSq_block_2_3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (X 0) (X 1) (X 0 ^ 2) (X 0 * X 1) (X 1 ^ 2)
  · have hf : ex3Field 1 = fun j : Fin 2 ↦
        if j = 0 then C (-1 : ℝ) * X 0 + C (-1 : ℝ) * X 1 + C (-1 : ℝ)
        else C (1 : ℝ) * X 0 + C (-1 : ℝ) * X 1 + C (1 : ℝ) := by
      ext j; fin_cases j <;> simp [ex3Field] <;> ring
    have hexp := affine_homog4_eq2_expansion (87957 / 10000) (18977 / 10000) (174811 / 10000)
      (-(15706 / 10000)) (93477 / 10000) (-1) (-1) (-1) 1 (-1) 1 14 2
    change IsSumSq (-polyDirectionalDeriv (ex3Field 1) ex3LyapunovPoly -
      ex3Multipliers 1 * (normSqPoly 2 - C (2 : ℝ)) - C (1 : ℝ) * lpEvenPoly 2 2)
    rw [hf, ex3LyapunovPoly_eq_homog4, show ex3Multipliers 1 = C (14 : ℝ) * normSqPoly 2 from rfl,
      hexp]
    rw [deg234_eq_block_2_3 (s := 14)
      (b₀₀ := 332851 / 20000) (b₀₁ := -(292691 / 40000)) (b₀₂ := 396740 / 40000)
      (b₁₀ := -(292691 / 40000)) (b₁₁ := 396740 / 40000) (b₁₂ := -(389614 / 20000))
      (e₀₀ := 182851 / 10000) (e₀₁ := 78114 / 20000) (e₀₂ := 12)
      (e₁₁ := 283293 / 10000) (e₁₂ := -(87110 / 20000)) (e₂₂ := 208202 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    exact isSumSq_block_2_3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (X 0) (X 1) (X 0 ^ 2) (X 0 * X 1) (X 1 ^ 2)
  · have hf : ex3Field 2 = fun j : Fin 2 ↦
        if j = 0 then C (-1 : ℝ) * X 0 + C (-1 : ℝ) * X 1 + C (1 : ℝ)
        else C (1 : ℝ) * X 0 + C (-1 : ℝ) * X 1 + C (-1 : ℝ) := by
      ext j; fin_cases j <;> simp [ex3Field] <;> ring
    have hexp := affine_homog4_eq2_expansion (87957 / 10000) (18977 / 10000) (174811 / 10000)
      (-(15706 / 10000)) (93477 / 10000) (-1) (-1) 1 1 (-1) (-1) 14 2
    change IsSumSq (-polyDirectionalDeriv (ex3Field 2) ex3LyapunovPoly -
      ex3Multipliers 2 * (normSqPoly 2 - C (2 : ℝ)) - C (1 : ℝ) * lpEvenPoly 2 2)
    rw [hf, ex3LyapunovPoly_eq_homog4, show ex3Multipliers 2 = C (14 : ℝ) * normSqPoly 2 from rfl,
      hexp]
    rw [deg234_eq_block_2_3 (s := 14)
      (b₀₀ := -(332851 / 20000)) (b₀₁ := 292691 / 40000) (b₀₂ := -(396740 / 40000))
      (b₁₀ := 292691 / 40000) (b₁₁ := -(396740 / 40000)) (b₁₂ := 389614 / 20000)
      (e₀₀ := 182851 / 10000) (e₀₁ := 78114 / 20000) (e₀₂ := 12)
      (e₁₁ := 283293 / 10000) (e₁₂ := -(87110 / 20000)) (e₂₂ := 208202 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    exact isSumSq_block_2_3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (X 0) (X 1) (X 0 ^ 2) (X 0 * X 1) (X 1 ^ 2)

/-- Exact SOS certificate for equation (5) of Example IV-C at $\beta = 2$ and $\gamma = 38.43$
(`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:340`). -/
theorem ex3_sublevel_sos_certificate :
    ∃ q : MvPolynomial (Fin 2) ℝ, IsSumSq q ∧
      IsSumSq (-(ex3LyapunovPoly - C (3843 / 100 : ℝ)) + q * (normSqPoly 2 - C (2 : ℝ))) := by
  let K : ℝ := (3843 / 100 : ℝ) / 4
  let q : MvPolynomial (Fin 2) ℝ := C K * normSqPoly 2 + C ((3843 / 100 : ℝ) / 2)
  have hq_sos : IsSumSq q := by
    have hns : IsSumSq (normSqPoly 2) := by
      rw [normSqPoly_def, Fin.sum_univ_two, sq, sq]
      exact (IsSumSq.mul_self _).add (IsSumSq.mul_self _)
    exact ((isSumSq_C_of_nonneg (by positivity : (0 : ℝ) ≤ K)).mul hns).add
      (isSumSq_C_of_nonneg (by norm_num))
  refine ⟨q, hq_sos, ?_⟩
  have h := isSumSq_symm3 (n := 2)
    (a₀₀ := K - 87957 / 10000) (a₀₁ := -(18977 / 20000)) (a₀₂ := -(7 / 20))
    (a₁₁ := 2 * K - 174811 / 10000 + 7 / 10) (a₁₂ := 15706 / 20000) (a₂₂ := K - 93477 / 10000)
    (by dsimp [K]; norm_num) (by dsimp [K]; norm_num) (by dsimp [K]; norm_num)
    (X 0 ^ 2) (X 0 * X 1) (X 1 ^ 2)
  have hcancel : C (3843 / 100 : ℝ) - C ((3843 / 100 : ℝ) / 2) * C (2 : ℝ) =
      (0 : MvPolynomial (Fin 2) ℝ) := by
    rw [← map_mul, ← map_sub]
    have : (3843 / 100 : ℝ) - (3843 / 100) / 2 * 2 = 0 := by norm_num
    rw [this, map_zero]
  have hlin : C ((3843 / 100 : ℝ) / 2) - C K * C (2 : ℝ) = (0 : MvPolynomial (Fin 2) ℝ) := by
    rw [← map_mul, ← map_sub]
    have : (3843 / 100 : ℝ) / 2 - K * 2 = 0 := by dsimp [K]; norm_num
    rw [this, map_zero]
  have hpoly : -(ex3LyapunovPoly - C (3843 / 100 : ℝ)) + q * (normSqPoly 2 - C (2 : ℝ)) =
      C (K - 87957 / 10000) * X 0 ^ 4 + C (-(18977 / 10000 : ℝ)) * (X 0 ^ 3 * X 1) +
        C (2 * K - 174811 / 10000) * (X 0 ^ 2 * X 1 ^ 2) +
        C (15706 / 10000 : ℝ) * (X 0 * X 1 ^ 3) + C (K - 93477 / 10000) * X 1 ^ 4 := by
    have hsplit : -(ex3LyapunovPoly - C (3843 / 100 : ℝ)) + q * (normSqPoly 2 - C (2 : ℝ)) =
        (C K * normSqPoly 2 ^ 2 - ex3LyapunovPoly) +
          (C ((3843 / 100 : ℝ) / 2) - C K * C (2 : ℝ)) * normSqPoly 2 +
          (C (3843 / 100 : ℝ) - C ((3843 / 100 : ℝ) / 2) * C (2 : ℝ)) := by
      dsimp [q]; ring
    rw [hsplit, hlin, hcancel, zero_mul, add_zero, add_zero, ex3LyapunovPoly, normSqPoly_def,
      Fin.sum_univ_two]
    simp only [map_sub, map_mul, map_neg, map_ofNat]
    ring
  rw [hpoly, homog4_eq_symm3 (a₀₀ := K - 87957 / 10000) (a₀₁ := -(18977 / 20000))
    (a₀₂ := -(7 / 20)) (a₁₁ := 2 * K - 174811 / 10000 + 7 / 10)
    (a₁₂ := 15706 / 20000) (a₂₂ := K - 93477 / 10000)
    rfl (by norm_num) (by ring) (by norm_num) rfl]
  exact h

/-- End-to-end absorbing-set certificate for Example IV-C
(`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:335-341`): applying Theorem 3 to the
paper's explicit degree-4 Lyapunov polynomial `ex3LyapunovPoly` at $\beta = 2$ and $\gamma = 38.43$,
the sublevel set $\{x \in \mathbb{R}^2 \mid V(x) \le 38.43\}$ is a compact absorbing set for
equation (13) under arbitrary switching (independent of dwell time). -/
theorem isAbsorbingSet_ex3_sublevel :
    IsCompact {x : EuclideanSpace ℝ (Fin 2) | polyEval ex3LyapunovPoly x ≤ 3843 / 100} ∧
      IsAbsorbingSet (fun i ↦ polyVecEval (ex3Field i))
        {x : EuclideanSpace ℝ (Fin 2) | polyEval ex3LyapunovPoly x ≤ 3843 / 100} := by
  rcases ex3_sublevel_sos_certificate with ⟨q, hq, hsos5⟩
  exact isAbsorbingSet_sublevel_of_sos_of_beta_pos
    (β := 2) (δ := 1) (γ := 3843 / 100) (ℓ := 2)
    (by norm_num) zero_lt_one (by norm_num)
    ex3LyapunovPoly_ge_lpEven isSumSq_ex3Multipliers ex3_eq2_sos_certificate hq hsos5

/-! ### Section IV-D: Nonlinear 3D Switched System with Unique Equilibrium -/

/-- Polynomial vector fields of the 3-dimensional nonlinear switched system of Example IV-D
(Eq. (13), `Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:352-364`). -/
noncomputable def ex4Field : Fin 2 → Fin 3 → MvPolynomial (Fin 3) ℝ
  | ⟨0, _⟩, ⟨0, _⟩ =>
      (C (2868 / 10000 : ℝ) - X 1 ^ 2) * X 0 + C (15387 / 10000 : ℝ) * X 1 +
        C (1731 / 10000 : ℝ) * X 2
  | ⟨0, _⟩, ⟨1, _⟩ =>
      -C (3628 / 10000 : ℝ) * X 0 + C (893 / 10000 : ℝ) * X 1 -
        C (6175 / 10000 : ℝ) * X 2
  | ⟨0, _⟩, ⟨2, _⟩ =>
      C (892 / 10000 : ℝ) * X 0 + C (12898 / 10000 : ℝ) * X 1 -
        C (14316 / 10000 : ℝ) * X 2
  | ⟨1, _⟩, ⟨0, _⟩ =>
      -C (15007 / 10000 : ℝ) * X 0 + C (13875 / 10000 : ℝ) * X 1 -
        C (4402 / 10000 : ℝ) * X 2
  | ⟨1, _⟩, ⟨1, _⟩ =>
      C (4919 / 10000 : ℝ) * X 0 - C (15442 / 10000 : ℝ) * X 1 +
        C (1360 / 10000 : ℝ) * X 2
  | ⟨1, _⟩, ⟨2, _⟩ =>
      C (2914 / 10000 : ℝ) * X 0 - C (4561 / 10000 : ℝ) * X 1 +
        C (231 / 10000 : ℝ) * X 2

/-- The origin $0 \in \mathbb{R}^3$ is the unique equilibrium of each subsystem in Example IV-D
(`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:352-364`). -/
theorem ex4Field_eq_zero_iff (i : Fin 2) (x : EuclideanSpace ℝ (Fin 3)) :
    polyVecEval (ex4Field i) x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    have h1 := congrFun (congrArg WithLp.ofLp h) 1
    have h2 := congrFun (congrArg WithLp.ofLp h) 2
    fin_cases i
    · have h0' : (2868 / 10000 - x 1 ^ 2) * x 0 + 15387 / 10000 * x 1 +
          1731 / 10000 * x 2 = 0 := by simpa [ex4Field] using h0
      have h1' : -(3628 / 10000 : ℝ) * x 0 + 893 / 10000 * x 1 -
          6175 / 10000 * x 2 = 0 := by simpa [ex4Field] using h1
      have h2' : (892 / 10000 : ℝ) * x 0 + 12898 / 10000 * x 1 -
          14316 / 10000 * x 2 = 0 := by simpa [ex4Field] using h2
      have hx0 : x 0 = -(33430481 / 28723274 : ℝ) * x 1 := by linarith
      have hx2 : x 2 = (11897625 / 14361637 : ℝ) * x 1 := by linarith
      rw [hx0, hx2] at h0'
      have hfac : x 1 * ((33430481 / 28723274 : ℝ) * x 1 ^ 2 +
          4840949691 / 3590409250) = 0 := by
        calc x 1 * ((33430481 / 28723274 : ℝ) * x 1 ^ 2 + 4840949691 / 3590409250)
            = (2868 / 10000 - x 1 ^ 2) * (-(33430481 / 28723274) * x 1) +
                15387 / 10000 * x 1 + 1731 / 10000 * (11897625 / 14361637 * x 1) := by ring
          _ = 0 := h0'
      have hpos : 0 < (33430481 / 28723274 : ℝ) * x 1 ^ 2 + 4840949691 / 3590409250 := by
        nlinarith [sq_nonneg (x 1)]
      have hx1 : x 1 = 0 := (mul_eq_zero.mp hfac).resolve_right (ne_of_gt hpos)
      rw [hx1] at hx0 hx2
      ext j
      fin_cases j
      · simpa using hx0
      · simpa using hx1
      · simpa using hx2
    · have h0' : -(15007 / 10000 : ℝ) * x 0 + 13875 / 10000 * x 1 -
          4402 / 10000 * x 2 = 0 := by simpa [ex4Field] using h0
      have h1' : (4919 / 10000 : ℝ) * x 0 - 15442 / 10000 * x 1 +
          1360 / 10000 * x 2 = 0 := by simpa [ex4Field] using h1
      have h2' : (2914 / 10000 : ℝ) * x 0 - 4561 / 10000 * x 1 +
          231 / 10000 * x 2 = 0 := by simpa [ex4Field] using h2
      ext j
      fin_cases j <;> simp <;> linarith
  · rintro rfl
    ext j
    fin_cases i <;> fin_cases j <;> simp [ex4Field]

/-- The origin $0 \in \mathbb{R}^3$ is a common equilibrium point of both subsystems of
Example IV-D. -/
theorem ex4Field_equilibrium_zero (i : Fin 2) :
    polyVecEval (ex4Field i) 0 = 0 :=
  (ex4Field_eq_zero_iff i 0).mpr rfl

/-- Monomial basis dimension reduction in Example IV-D
(`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:365-367`): in $n = 3$ variables,
lowering the Lyapunov degree from $2d = 6$ ($d = 3$) to $2d = 4$ ($d = 2$) reduces the monomial
basis length $\ell = \binom{n+d}{d}$ from $20$ to $10$. -/
theorem ex4_monomialBasis_card_reduction :
    Fintype.card (BoundedDegreeIndex (Fin 3) 3) = 20 ∧
      Fintype.card (BoundedDegreeIndex (Fin 3) 2) = 10 := by
  rw [card_monomialBasis_eq_choose, card_monomialBasis_eq_choose]
  decide

/-! ### Section IV-E: Nonlinear Switched System with Limit Cycle -/

/-- Polynomial vector fields of the planar Van der Pol + linear switched system of Example IV-E
(Eqs. (14)–(15), `Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:378-390`). -/
noncomputable def ex5Field : Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℝ
  | ⟨0, _⟩, ⟨0, _⟩ => X 1
  | ⟨0, _⟩, ⟨1, _⟩ => -X 0 - (X 0 ^ 2 - 1) * X 1
  | ⟨1, _⟩, ⟨0, _⟩ => X 1
  | ⟨1, _⟩, ⟨1, _⟩ => -C (6 : ℝ) * X 0 - C (2 : ℝ) * X 1

/-- The origin $(0, 0)$ is the unique equilibrium of each subsystem in Example IV-E. -/
theorem ex5Field_common_equilibrium (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    polyVecEval (ex5Field i) x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    have h1 := congrFun (congrArg WithLp.ofLp h) 1
    fin_cases i
    · have hx1 : x 1 = 0 := by simpa [ex5Field] using h0
      have hx0 : x 0 = 0 := by
        have h1' : -x 0 - (x 0 ^ 2 - 1) * x 1 = 0 := by simpa [ex5Field] using h1
        rw [hx1] at h1'
        linarith
      ext j
      fin_cases j <;> simp [hx0, hx1]
    · simp [ex5Field] at h0 h1
      ext j
      fin_cases j
      · simp; linarith
      · simp [h0]
  · rintro rfl
    ext j
    fin_cases i <;> fin_cases j <;> simp [ex5Field]

/-- Linearization of the Van der Pol subsystem $f_1$ at the origin:
$J = \begin{pmatrix} 0 & 1 \\ -1 & 1 \end{pmatrix}$. -/
def ex5Mode0Linearization : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(0 : ℝ), 1; -1, 1]

/-- Instability of the origin for the Van der Pol linearization:
$J = \begin{pmatrix} 0 & 1 \\ -1 & 1 \end{pmatrix}$ admits no positive-definite quadratic
Lyapunov matrix $P \succ 0$ satisfying $P J + J^\mathrm{T} P \prec 0$, because
$\mathrm{tr}(P J + J^\mathrm{T} P) = 2 P_{11} > 0$. -/
theorem not_exists_quadraticLMI_ex5_mode0_linearization :
    ¬ ∃ P : Matrix (Fin 2) (Fin 2) ℝ,
      P.PosDef ∧ (-(P * ex5Mode0Linearization + ex5Mode0Linearizationᵀ * P)).PosDef := by
  rintro ⟨P, hP, hQ⟩
  have hPsym : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  have hP01 : P 0 1 = P 1 0 := (congrFun (congrFun hPsym.eq 0) 1).symm
  have hP11_pos : 0 < P 1 1 := by
    have he1 : (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) ≠ 0 := by
      intro h; simpa using congrFun h 1
    have h := (Matrix.posDef_iff_dotProduct_mulVec.mp hP).2 he1
    simpa [dotProduct, mulVec, Fin.sum_univ_two] using h
  let Q : Matrix (Fin 2) (Fin 2) ℝ := -(P * ex5Mode0Linearization + ex5Mode0Linearizationᵀ * P)
  have hQ00_pos : 0 < Q 0 0 := by
    have he0 : (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) ≠ 0 := by
      intro h; simpa using congrFun h 0
    have h := (Matrix.posDef_iff_dotProduct_mulVec.mp hQ).2 he0
    simpa [Q, dotProduct, mulVec, Fin.sum_univ_two] using h
  have hQ11_pos : 0 < Q 1 1 := by
    have he1 : (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) ≠ 0 := by
      intro h; simpa using congrFun h 1
    have h := (Matrix.posDef_iff_dotProduct_mulVec.mp hQ).2 he1
    simpa [Q, dotProduct, mulVec, Fin.sum_univ_two] using h
  have htr : Q 0 0 + Q 1 1 = -(2 * P 1 1) := by
    simp [Q, ex5Mode0Linearization, Matrix.mul_apply, Fin.sum_univ_two, hP01]
    ring
  linarith

/-- Instability of the origin for the nonlinear Van der Pol subsystem $f_1$
(`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:392`):
no trajectory starting at a nonzero state $\varphi(0) \neq 0$ can converge to $0$ as
$t \to +\infty$. By a Grönwall energy estimate on $[0, T]$, $\varphi(T) \neq 0$ at any entry time
$T$ into the closed unit ball, after which $\frac{d}{dt}(\|\varphi(t)\|^2) =
2(1 - \varphi_1(t)^2) \varphi_2(t)^2 \ge 0$ prevents decay to $0$. -/
theorem not_tendsto_zero_of_isODESolution_ex5_mode0
    {φ : ℝ → EuclideanSpace ℝ (Fin 2)} (hφ : IsODESolution (polyVecEval (ex5Field 0)) φ)
    (hφ0 : φ 0 ≠ 0) :
    ¬ Tendsto φ atTop (𝓝 0) := by
  intro htend
  have hφ' := isODESolution_iff.mp hφ
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun s ↦ (hφ' s).continuousAt
  have hnorm_deriv : ∀ s : ℝ,
      HasDerivAt (fun u ↦ ‖φ u‖ ^ 2) (2 * (1 - (φ s 0) ^ 2) * (φ s 1) ^ 2) s := by
    intro s
    have hd : HasDerivAt φ (polyVecEval (ex5Field 0) (φ s)) s := hφ' s
    have hnorm : HasDerivAt (fun u ↦ ‖φ u‖ ^ 2)
        (2 * ⟪φ s, polyVecEval (ex5Field 0) (φ s)⟫_ℝ) s := by
      have hi := hd.inner ℝ hd
      have hfun : (fun u ↦ ⟪φ u, φ u⟫_ℝ) = (fun u ↦ ‖φ u‖ ^ 2) := by
        funext u; rw [real_inner_self_eq_norm_sq]
      rw [hfun] at hi
      convert hi using 1
      rw [real_inner_comm (polyVecEval (ex5Field 0) (φ s)) (φ s)]
      ring
    have hinner : 2 * ⟪φ s, polyVecEval (ex5Field 0) (φ s)⟫_ℝ =
        2 * (1 - (φ s 0) ^ 2) * (φ s 1) ^ 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [ex5Field]
      ring
    rwa [hinner] at hnorm
  have hev1 : ∀ᶠ t in atTop, ‖φ t‖ < 1 := by
    have h := htend.norm
    rw [norm_zero] at h
    exact h.eventually (Iio_mem_nhds zero_lt_one)
  rw [Filter.eventually_atTop] at hev1
  rcases hev1 with ⟨T0, hT0⟩
  let T : ℝ := max T0 0
  have hT_nonneg : 0 ≤ T := le_max_right _ _
  have hT_le : ∀ t ≥ T, ‖φ t‖ ≤ 1 := fun t ht ↦ le_of_lt (hT0 t (le_trans (le_max_left _ _) ht))
  have hT_pos : 0 < ‖φ T‖ ^ 2 := by
    have hIcc_ne : (Icc (0 : ℝ) T).Nonempty := ⟨0, left_mem_Icc.mpr hT_nonneg⟩
    rcases isCompact_Icc.exists_isMaxOn hIcc_ne hφ_cont.norm.continuousOn with ⟨s₀, _, hs₀⟩
    let R : ℝ := max ‖φ s₀‖ 1
    have hR_ge : ∀ s ∈ Icc (0 : ℝ) T, ‖φ s‖ ≤ R := fun s hs ↦ le_trans (hs₀ hs) (le_max_left _ _)
    let c : ℝ := 2 * R ^ 2
    let h : ℝ → ℝ := fun s ↦ -(‖φ s‖ ^ 2 * Real.exp (c * s))
    let h' : ℝ → ℝ := fun s ↦
      -((2 * (1 - (φ s 0) ^ 2) * (φ s 1) ^ 2 + c * ‖φ s‖ ^ 2) * Real.exp (c * s))
    have hh_deriv : ∀ s ∈ Ioo 0 T \ ((∅ : Finset ℝ) : Set ℝ), HasDerivAt h (h' s) s := by
      intro s _
      have hexp : HasDerivAt (fun u ↦ Real.exp (c * u)) (Real.exp (c * s) * c) s := by
        have hmul : HasDerivAt (fun u ↦ c * u) c s := by
          simpa using (hasDerivAt_id s).const_mul c
        simpa [mul_comm] using hmul.exp
      have hprod := (hnorm_deriv s).mul hexp
      convert hprod.neg using 1
      dsimp [h']
      ring
    have hh_cont : ContinuousOn h (Icc 0 T) :=
      ((hφ_cont.norm.pow 2).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).neg.continuousOn
    have hh_nonpos : ∀ s ∈ Ioo 0 T \ ((∅ : Finset ℝ) : Set ℝ), h' s ≤ 0 := by
      intro s hs
      have hsIcc : s ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self hs.1
      have hnsq : ‖φ s‖ ^ 2 = (φ s 0) ^ 2 + (φ s 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
      have hx0_sq : (φ s 0) ^ 2 ≤ R ^ 2 := by
        have h1 : (φ s 0) ^ 2 ≤ ‖φ s‖ ^ 2 := by nlinarith [sq_nonneg (φ s 1)]
        have h2 : ‖φ s‖ ^ 2 ≤ R ^ 2 := by nlinarith [hR_ge s hsIcc, norm_nonneg (φ s)]
        exact le_trans h1 h2
      have hx1_sq : (φ s 1) ^ 2 ≤ ‖φ s‖ ^ 2 := by nlinarith [sq_nonneg (φ s 0)]
      have hprod_le : (φ s 0) ^ 2 * (φ s 1) ^ 2 ≤ R ^ 2 * ‖φ s‖ ^ 2 :=
        mul_le_mul hx0_sq hx1_sq (sq_nonneg _) (sq_nonneg R)
      have hfac_nonneg : 0 ≤ 2 * (1 - (φ s 0) ^ 2) * (φ s 1) ^ 2 + c * ‖φ s‖ ^ 2 := by
        dsimp [c]
        nlinarith [sq_nonneg (φ s 1)]
      dsimp [h']
      nlinarith [Real.exp_pos (c * s)]
    have hanti := antitone_Icc_of_hasDerivAt_nonpos_except_finset (S := ∅) hT_nonneg hh_cont
      hh_deriv hh_nonpos
    dsimp [h] at hanti
    rw [mul_zero, Real.exp_zero, mul_one] at hanti
    have h0_pos : 0 < ‖φ 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hφ0)
    have hprod_pos : 0 < ‖φ T‖ ^ 2 * Real.exp (c * T) := by linarith
    exact pos_of_mul_pos_left hprod_pos (le_of_lt (Real.exp_pos (c * T)))
  have hmono : ∀ t ≥ T, ‖φ T‖ ^ 2 ≤ ‖φ t‖ ^ 2 := by
    intro t ht
    let g : ℝ → ℝ := fun s ↦ -(‖φ s‖ ^ 2)
    let g' : ℝ → ℝ := fun s ↦ -(2 * (1 - (φ s 0) ^ 2) * (φ s 1) ^ 2)
    have hg_deriv : ∀ s ∈ Ioo T t \ ((∅ : Finset ℝ) : Set ℝ), HasDerivAt g (g' s) s :=
      fun s _ ↦ (hnorm_deriv s).neg
    have hg_cont : ContinuousOn g (Icc T t) := (hφ_cont.norm.pow 2).neg.continuousOn
    have hg_nonpos : ∀ s ∈ Ioo T t \ ((∅ : Finset ℝ) : Set ℝ), g' s ≤ 0 := by
      intro s hs
      have hle1 : ‖φ s‖ ^ 2 ≤ 1 := by
        nlinarith [hT_le s (le_of_lt hs.1.1), norm_nonneg (φ s)]
      have hx0_sq : (φ s 0) ^ 2 ≤ 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hle1
        simp only [Real.norm_eq_abs, sq_abs] at hle1
        nlinarith [sq_nonneg (φ s 1)]
      dsimp [g']
      nlinarith [sq_nonneg (φ s 1)]
    have hanti := antitone_Icc_of_hasDerivAt_nonpos_except_finset (S := ∅) ht hg_cont hg_deriv
      hg_nonpos
    dsimp [g] at hanti
    linarith
  have hnorm_tend : Tendsto (fun t ↦ ‖φ t‖ ^ 2) atTop (𝓝 0) := by
    have h := htend.norm.pow 2
    simpa using h
  have hev : ∀ᶠ t in atTop, ‖φ t‖ ^ 2 < ‖φ T‖ ^ 2 :=
    hnorm_tend.eventually (Iio_mem_nhds hT_pos)
  rcases (hev.and (eventually_ge_atTop T)).exists with ⟨t, hlt, hge⟩
  linarith [hmono t hge]

/-- Subsystem 2 matrix $A_2 = \begin{pmatrix} 0 & 1 \\ -6 & -2 \end{pmatrix}$ of Example IV-E. -/
def ex5Mode1Matrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(0 : ℝ), 1; -6, -2]

/-- The linear subsystem $f_2(x) = A_2 x$ of Example IV-E is globally asymptotically stable,
certified by the quadratic Lyapunov matrix $P = \begin{pmatrix} 7 & 1 \\ 1 & 1 \end{pmatrix}$. -/
theorem isSwitchedGloballyAsymptoticallyStable_ex5_mode1 :
    IsSwitchedGloballyAsymptoticallyStable
      (linearSwitchedField (fun _ : Fin 1 ↦ ex5Mode1Matrix)) := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![(7 : ℝ), 1; 1, 1]
  refine isSwitchedGloballyAsymptoticallyStable_of_commonQuadraticLMI (P := P)
    (satisfiesCommonQuadraticLMI_iff.mpr ⟨?_, fun i ↦ ?_⟩)
  · apply posDef_of_symm_fin2
    · simp [P]
    · simp [P]
    · simp [P]
  · fin_cases i
    apply posDef_of_symm_fin2
    · simp [P, ex5Mode1Matrix, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp [P, ex5Mode1Matrix, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [P, ex5Mode1Matrix, Matrix.mul_apply, Fin.sum_univ_two]; norm_num

end Papers.arxiv_2306_09757
