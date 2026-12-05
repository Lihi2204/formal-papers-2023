module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anani Kwassi, "Analytical approximations in
   short times of exact operational solutions to reaction diffusion problems on bounded
   intervals", arXiv:2305.12911, https://arxiv.org/abs/2305.12911. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.DiffusionKernels
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Papers.arxiv_2305_12911.LaplaceDomain
public import Papers.arxiv_2305_12911.Problem
public import Papers.arxiv_2305_12911.ShortTimeLaplace

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Laplace-Domain Boundary System Determinant and Cramer Solution

Formalization under standard Lean axioms of the second half of Section 4 (`\label{sec:4}`,
eqs. 31--39) of Kwassi Anani's paper on operational solutions to bounded-interval
reaction--diffusion problems, continuing `Papers.arxiv_2305_12911.LaplaceDomain`.

## Main declarations

* `Papers.arxiv_2305_12911.det_systemMatrix_eq_det_reducedSystemMatrix_add`,
  `Papers.arxiv_2305_12911.det_systemMatrix`,
  `Papers.arxiv_2305_12911.det_systemMatrix_paperEq31_ne`,
  `Papers.arxiv_2305_12911.det_systemMatrix_eq_factored`: repaired determinant formula (eq. 31),
  explicit counterexample to the literal printed denominator in eq. (31), and factored rational
  form.
* `Papers.arxiv_2305_12911.det_systemMatrix_coeff_iff`,
  `Papers.arxiv_2305_12911.det_systemMatrix_ne_zero_of_dissipative`,
  `Papers.arxiv_2305_12911.det_systemMatrix_ne_zero_eventually`,
  `Papers.arxiv_2305_12911.exists_p_det_systemMatrix_ne_zero`,
  `Papers.arxiv_2305_12911.exists_nonDissipative_det_systemMatrix_eq_zero`: coefficient
  equivalence (eqs. 32--35), sharp nonvanishing under dissipative Robin weights or large $p$,
  and isolated zero witness for non-dissipative Robin weights.
* `Papers.arxiv_2305_12911.cramerUL1`, `Papers.arxiv_2305_12911.cramerUxL1`,
  `Papers.arxiv_2305_12911.cramerUL2`, `Papers.arxiv_2305_12911.cramerUxL2`,
  `Papers.arxiv_2305_12911.mulVec_cramerSystemSolution`,
  `Papers.arxiv_2305_12911.laplaceExactOperationalSol`,
  `Papers.arxiv_2305_12911.isLaplaceReactionDiffusionBVP_laplaceExactOperationalSol`,
  `Papers.arxiv_2305_12911.unique_isLaplaceReactionDiffusionBVP_of_dissipative`,
  `Papers.arxiv_2305_12911.unique_isLaplaceReactionDiffusionBVP_of_dissipative_of_contDiff`:
  Cramer determinant solutions (eqs. 36--39), unified operational BVP solution, and energy
  uniqueness of the Laplace-domain BVP.

## Source correspondence

* Compiled `template.tex`, Section 4 (`\label{sec:4}`,
  eqs. 31--39), `arXiv:2305.12911`.

## Formalization Notes

* In eq. (31), the cross-terms print $b + p$ in the denominator instead of $\sqrt{b + p}$
  (repaired in `det_systemMatrix`, and refuted for the literal printed denominator in
  `det_systemMatrix_paperEq31_ne`).
* In eq. (39), the left-hand side prints $U_x(l_x, p)$ instead of $U_x(l_2, p)$ (formalized as
  `cramerUxL2`).
* After eq. (35), the text deduces $\det(\mathcal{S}(p)) \ne 0$ for all parameter choices from the
  vanishing of the function-space coefficients in eq. (31); while the coefficient system
  eqs. (32)--(35) has no nontrivial solution (`det_systemMatrix_coeff_iff`), for non-dissipative
  Robin weights ($\alpha_1 \beta_1 > 0$ or $\alpha_2 \beta_2 < 0$) $\det(\mathcal{S}(p))$ can
  vanish at isolated positive frequencies (`exists_nonDissipative_det_systemMatrix_eq_zero`),
  whereas nonvanishing holds for all $p > 0$ under dissipative Robin signs
  (`det_systemMatrix_ne_zero_of_dissipative`) and for all sufficiently large $p$ in general
  (`det_systemMatrix_ne_zero_eventually`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_12911

open Filter MeasureTheory Set Topology
open scoped Interval

/-!
### Section 4: Repaired Determinant (Eq. 31), Equivalence (Eqs. 32--35), and Nonvanishing
-/

/-- Exact decomposition of $\det(\mathcal{S}(p))$ into the reduced system determinant
$\det(\mathcal{S}^a(p))$ plus the exponentially small boundary-coupling correction proportional to
$\chi(2(l_2 - l_1), p)$. -/
theorem det_systemMatrix_eq_det_reducedSystemMatrix_add
    (P : ReactionDiffusionParams) (p : ℝ) :
    Matrix.det (systemMatrix P p) =
      Matrix.det (reducedSystemMatrix P p) +
        ((P.a / (2 * Real.sqrt (P.b + p))) * P.α₁ + (1 / 2 : ℝ) * P.β₁) *
          ((-P.a / (2 * Real.sqrt (P.b + p))) * P.α₂ + (1 / 2 : ℝ) * P.β₂) *
          chi P.a P.b (2 * (P.l₂ - P.l₁)) p := by
  rw [det_reducedSystemMatrix, chi_two_mul]
  simp_rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Fin.sum_univ_three, Matrix.submatrix, Fin.succAbove,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, div_eq_mul_inv]
  ring

/-- Repaired determinant formula for the $4 \times 4$ boundary system matrix $\mathcal{S}(p)$
(eq. 31, with $\sqrt{b + p}$ in the cross-term denominators): for `0 < P.b + p`,
$$\det(\mathcal{S}(p)) = -\frac{1}{4}\left(\frac{a^2 \alpha_1 \alpha_2}{b + p} -
  \frac{a \alpha_1 \beta_2 - a \alpha_2 \beta_1}{\sqrt{b + p}}\right)\chi(2(l_2 - l_1), p) +
  \frac{1}{4}\beta_1\beta_2 \chi(2(l_2 - l_1), p) +
  \frac{1}{4}\left(\frac{a^2 \alpha_1 \alpha_2}{b + p} +
  \frac{a \alpha_1 \beta_2 - a \alpha_2 \beta_1}{\sqrt{b + p}}\right) -
  \frac{1}{4}\beta_1\beta_2.$$ -/
theorem det_systemMatrix (P : ReactionDiffusionParams) {p : ℝ} (hbp : 0 < P.b + p) :
    Matrix.det (systemMatrix P p) =
      -(1 / 4 : ℝ) *
          (P.a ^ 2 * P.α₁ * P.α₂ / (P.b + p) -
            (P.a * P.α₁ * P.β₂ - P.a * P.α₂ * P.β₁) / Real.sqrt (P.b + p)) *
          chi P.a P.b (2 * (P.l₂ - P.l₁)) p +
        (1 / 4 : ℝ) * P.β₁ * P.β₂ * chi P.a P.b (2 * (P.l₂ - P.l₁)) p +
        (1 / 4 : ℝ) *
          (P.a ^ 2 * P.α₁ * P.α₂ / (P.b + p) +
            (P.a * P.α₁ * P.β₂ - P.a * P.α₂ * P.β₁) / Real.sqrt (P.b + p)) -
        (1 / 4 : ℝ) * P.β₁ * P.β₂ := by
  rw [det_systemMatrix_eq_det_reducedSystemMatrix_add, det_reducedSystemMatrix]
  have hs_ne : Real.sqrt (P.b + p) ≠ 0 := (Real.sqrt_pos.mpr hbp).ne'
  have hsq : Real.sqrt (P.b + p) ^ 2 = P.b + p := Real.sq_sqrt hbp.le
  field_simp [hs_ne, hbp.ne']
  ring_nf; simp only [hsq]; ring

/-- Counterexample refuting the literal eq. (31) determinant formula in `template.tex` (which
divides the cross-term $a \alpha_1 \beta_2 - a \alpha_2 \beta_1$ by $b + p$ instead of
$\sqrt{b + p}$) on the admissible mixed Dirichlet--Neumann parameter choice
`P := ⟨1, 0, 0, 1, 1, 0, 0, 1⟩` at `p = 4`. -/
theorem det_systemMatrix_paperEq31_ne :
    let P : ReactionDiffusionParams := ⟨1, 0, 0, 1, 1, 0, 0, 1⟩
    IsAdmissibleParams P ∧
      Matrix.det (systemMatrix P 4) ≠
        -(1 / 4 : ℝ) *
            (P.a ^ 2 * P.α₁ * P.α₂ / (P.b + 4) -
              (P.a * P.α₁ * P.β₂ - P.a * P.α₂ * P.β₁) / (P.b + 4)) *
            chi P.a P.b (2 * (P.l₂ - P.l₁)) 4 +
          (1 / 4 : ℝ) * P.β₁ * P.β₂ * chi P.a P.b (2 * (P.l₂ - P.l₁)) 4 +
          (1 / 4 : ℝ) *
            (P.a ^ 2 * P.α₁ * P.α₂ / (P.b + 4) +
              (P.a * P.α₁ * P.β₂ - P.a * P.α₂ * P.β₁) / (P.b + 4)) -
          (1 / 4 : ℝ) * P.β₁ * P.β₂ := by
  intro P
  have hP : IsAdmissibleParams P :=
    ⟨zero_lt_one, le_rfl, zero_lt_one, by norm_num, by norm_num⟩
  refine ⟨hP, ?_⟩
  rw [det_systemMatrix P (by dsimp [P]; norm_num)]
  have hsqrt : Real.sqrt (P.b + 4) = 2 := by
    dsimp [P]
    rw [zero_add, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  dsimp [P]
  have hchi : 0 < chi 1 0 (2 * (1 - 0)) 4 := chi_pos _ _ _ _
  intro heq
  norm_num at heq hchi
  linarith

/-- Factored rational form of $\det(\mathcal{S}(p))$ for `0 < P.b + p`. -/
theorem det_systemMatrix_eq_factored (P : ReactionDiffusionParams) {p : ℝ} (hbp : 0 < P.b + p) :
    Matrix.det (systemMatrix P p) =
      (-(P.β₁ * Real.sqrt (P.b + p) - P.a * P.α₁) *
          (P.β₂ * Real.sqrt (P.b + p) + P.a * P.α₂) +
        (P.β₁ * Real.sqrt (P.b + p) + P.a * P.α₁) *
          (P.β₂ * Real.sqrt (P.b + p) - P.a * P.α₂) *
          chi P.a P.b (2 * (P.l₂ - P.l₁)) p) /
        (4 * (P.b + p)) := by
  rw [det_systemMatrix P hbp]
  have hs_ne : Real.sqrt (P.b + p) ≠ 0 := (Real.sqrt_pos.mpr hbp).ne'
  have hsq : Real.sqrt (P.b + p) ^ 2 = P.b + p := Real.sq_sqrt hbp.le
  have hsq3 : Real.sqrt (P.b + p) ^ 3 = (P.b + p) * Real.sqrt (P.b + p) := by
    rw [pow_succ, hsq]
  field_simp [hs_ne, hbp.ne']
  ring_nf; simp only [hsq, hsq3]; ring

private lemma coeff_branch_iff {a : ℝ} (ha : a ≠ 0) (u v : ℝ) :
    (a ^ 2 * u - a * v = 0 ∧ a ^ 2 * u + a * v = 0) ↔ (u = 0 ∧ v = 0) := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, ?_⟩
  · exact (mul_eq_zero.mp (show (2 * a ^ 2) * u = 0 by linear_combination h1 + h2)).resolve_left
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 ha))
  · exact (mul_eq_zero.mp (show (2 * a) * v = 0 by linear_combination h2 - h1)).resolve_left
      (mul_ne_zero two_ne_zero ha)
  · rintro ⟨rfl, rfl⟩; simp

/-- Algebraic equivalence of the determinant coefficient systems (eqs. 32--35): for `a ≠ 0` and
any real boundary weights `α₁, β₁, α₂, β₂`, the vanishing of all three coefficient groups in
eq. (32) is equivalent to eq. (33) $\lor$ eq. (34), equivalent to eq. (35) $\lor$ its symmetric
counterpart, and equivalent to `(α₁ = 0 ∧ β₁ = 0) ∨ (α₂ = 0 ∧ β₂ = 0)`. -/
theorem det_systemMatrix_coeff_iff {a : ℝ} (ha : a ≠ 0) (α₁ β₁ α₂ β₂ : ℝ) :
    ((a ^ 2 * α₁ * α₂ - a * α₁ * β₂ + a * α₂ * β₁ = 0 ∧
        a ^ 2 * α₁ * α₂ + a * α₁ * β₂ - a * α₂ * β₁ = 0 ∧
        β₁ * β₂ = 0) ↔
      ((a ^ 2 * α₁ * α₂ - a * α₁ * β₂ = 0 ∧
          a ^ 2 * α₁ * α₂ + a * α₁ * β₂ = 0 ∧ β₁ = 0) ∨
        (a ^ 2 * α₁ * α₂ + a * α₂ * β₁ = 0 ∧
          a ^ 2 * α₁ * α₂ - a * α₂ * β₁ = 0 ∧ β₂ = 0))) ∧
    (((a ^ 2 * α₁ * α₂ - a * α₁ * β₂ = 0 ∧
          a ^ 2 * α₁ * α₂ + a * α₁ * β₂ = 0 ∧ β₁ = 0) ∨
        (a ^ 2 * α₁ * α₂ + a * α₂ * β₁ = 0 ∧
          a ^ 2 * α₁ * α₂ - a * α₂ * β₁ = 0 ∧ β₂ = 0)) ↔
      ((α₁ * α₂ = 0 ∧ α₁ * β₂ = 0 ∧ β₁ = 0) ∨
        (α₁ * α₂ = 0 ∧ α₂ * β₁ = 0 ∧ β₂ = 0))) ∧
    (((α₁ * α₂ = 0 ∧ α₁ * β₂ = 0 ∧ β₁ = 0) ∨
        (α₁ * α₂ = 0 ∧ α₂ * β₁ = 0 ∧ β₂ = 0)) ↔
      ((α₁ = 0 ∧ β₁ = 0) ∨ (α₂ = 0 ∧ β₂ = 0))) := by
  have h32 : (a ^ 2 * α₁ * α₂ - a * α₁ * β₂ + a * α₂ * β₁ = 0 ∧
      a ^ 2 * α₁ * α₂ + a * α₁ * β₂ - a * α₂ * β₁ = 0 ∧ β₁ * β₂ = 0) ↔
      ((a ^ 2 * α₁ * α₂ - a * α₁ * β₂ = 0 ∧
          a ^ 2 * α₁ * α₂ + a * α₁ * β₂ = 0 ∧ β₁ = 0) ∨
        (a ^ 2 * α₁ * α₂ + a * α₂ * β₁ = 0 ∧
          a ^ 2 * α₁ * α₂ - a * α₂ * β₁ = 0 ∧ β₂ = 0)) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨h1, h2, h3⟩
      rcases mul_eq_zero.mp h3 with rfl | rfl
      · exact Or.inl ⟨by linear_combination h1, by linear_combination h2, rfl⟩
      · exact Or.inr ⟨by linear_combination h1, by linear_combination h2, rfl⟩
    · rintro (⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩)
      · exact ⟨by linear_combination h1, by linear_combination h2, zero_mul _⟩
      · exact ⟨by linear_combination h1, by linear_combination h2, mul_zero _⟩
  have h33 : (a ^ 2 * α₁ * α₂ - a * α₁ * β₂ = 0 ∧
      a ^ 2 * α₁ * α₂ + a * α₁ * β₂ = 0 ∧ β₁ = 0) ↔
      (α₁ * α₂ = 0 ∧ α₁ * β₂ = 0 ∧ β₁ = 0) := by
    have hb := coeff_branch_iff ha (α₁ * α₂) (α₁ * β₂)
    simpa [mul_assoc, and_assoc] using and_congr hb (Iff.rfl : (β₁ = 0) ↔ (β₁ = 0))
  have h34 : (a ^ 2 * α₁ * α₂ + a * α₂ * β₁ = 0 ∧
      a ^ 2 * α₁ * α₂ - a * α₂ * β₁ = 0 ∧ β₂ = 0) ↔
      (α₁ * α₂ = 0 ∧ α₂ * β₁ = 0 ∧ β₂ = 0) := by
    have hb : (a ^ 2 * (α₁ * α₂) + a * (α₂ * β₁) = 0 ∧
        a ^ 2 * (α₁ * α₂) - a * (α₂ * β₁) = 0) ↔ (α₁ * α₂ = 0 ∧ α₂ * β₁ = 0) := by
      rw [and_comm]; exact coeff_branch_iff ha (α₁ * α₂) (α₂ * β₁)
    simpa [mul_assoc, and_assoc] using and_congr hb (Iff.rfl : (β₂ = 0) ↔ (β₂ = 0))
  have h35 : ((α₁ * α₂ = 0 ∧ α₁ * β₂ = 0 ∧ β₁ = 0) ∨
      (α₁ * α₂ = 0 ∧ α₂ * β₁ = 0 ∧ β₂ = 0)) ↔
      ((α₁ = 0 ∧ β₁ = 0) ∨ (α₂ = 0 ∧ β₂ = 0)) := by
    refine ⟨?_, ?_⟩
    · rintro (⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩)
      · by_cases hα₁ : α₁ = 0
        · exact Or.inl ⟨hα₁, rfl⟩
        · exact Or.inr ⟨(mul_eq_zero.mp h1).resolve_left hα₁,
            (mul_eq_zero.mp h2).resolve_left hα₁⟩
      · by_cases hα₂ : α₂ = 0
        · exact Or.inr ⟨hα₂, rfl⟩
        · exact Or.inl ⟨(mul_eq_zero.mp h1).resolve_right hα₂,
            (mul_eq_zero.mp h2).resolve_left hα₂⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl ⟨zero_mul _, zero_mul _, rfl⟩
      · exact Or.inr ⟨mul_zero _, zero_mul _, rfl⟩
  exact ⟨h32, or_congr h33 h34, h35⟩

/-- Direct equivalence between the vanishing of the three determinant coefficient groups (eq. 32)
and boundary weight degeneracy `(α₁ = 0 ∧ β₁ = 0) ∨ (α₂ = 0 ∧ β₂ = 0)`. -/
theorem det_systemMatrix_coeff_eq_zero_iff {a : ℝ} (ha : a ≠ 0) (α₁ β₁ α₂ β₂ : ℝ) :
    (a ^ 2 * α₁ * α₂ - a * α₁ * β₂ + a * α₂ * β₁ = 0 ∧
        a ^ 2 * α₁ * α₂ + a * α₁ * β₂ - a * α₂ * β₁ = 0 ∧
        β₁ * β₂ = 0) ↔
      ((α₁ = 0 ∧ β₁ = 0) ∨ (α₂ = 0 ∧ β₂ = 0)) := by
  obtain ⟨h1, h2, h3⟩ := det_systemMatrix_coeff_iff ha α₁ β₁ α₂ β₂
  exact h1.trans (h2.trans h3)

/-- Under `IsAdmissibleParams P`, the three determinant coefficient groups in eq. (32) cannot
simultaneously vanish. -/
theorem det_systemMatrix_coeff_ne_zero (P : ReactionDiffusionParams) [hP : IsAdmissibleParams P] :
    ¬ (P.a ^ 2 * P.α₁ * P.α₂ - P.a * P.α₁ * P.β₂ + P.a * P.α₂ * P.β₁ = 0 ∧
        P.a ^ 2 * P.α₁ * P.α₂ + P.a * P.α₁ * P.β₂ - P.a * P.α₂ * P.β₁ = 0 ∧
        P.β₁ * P.β₂ = 0) := by
  rw [det_systemMatrix_coeff_eq_zero_iff hP.a_ne_zero]
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact hP.left_nondeg (by simp [h1, h2])
  · exact hP.right_nondeg (by simp [h1, h2])

private lemma abs_add_le_abs_sub_of_mul_nonpos {a s α β : ℝ} (ha : 0 < a) (hs : 0 < s)
    (hnondeg : α ^ 2 + β ^ 2 ≠ 0) (hmul : α * β ≤ 0) :
    |β * s + a * α| ≤ |β * s - a * α| ∧ 0 < |β * s - a * α| := by
  have hsq_le : (β * s + a * α) ^ 2 ≤ (β * s - a * α) ^ 2 := by
    have h4 : 4 * a * s * (α * β) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hmul
    linarith
  refine ⟨sq_le_sq.mp hsq_le, abs_pos.mpr fun h0 ↦ ?_⟩
  have hsq0 : (β * s - a * α) ^ 2 = 0 := by simp [h0]
  have h2 : 0 ≤ -2 * a * s * (α * β) := by nlinarith
  have hsum : β ^ 2 * s ^ 2 + a ^ 2 * α ^ 2 ≤ 0 := by
    have hid : (β * s - a * α) ^ 2 = β ^ 2 * s ^ 2 + a ^ 2 * α ^ 2 - 2 * a * s * (α * β) := by
      ring
    linarith
  have h1 : β ^ 2 * s ^ 2 = 0 := by nlinarith [sq_nonneg (β * s), sq_nonneg (a * α)]
  have h3 : a ^ 2 * α ^ 2 = 0 := by nlinarith [sq_nonneg (β * s), sq_nonneg (a * α)]
  exact hnondeg (by
    simp [sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_right (pow_ne_zero 2 hs.ne')),
      sq_eq_zero_iff.mp ((mul_eq_zero.mp h3).resolve_left (pow_ne_zero 2 ha.ne'))])

/-- For admissible parameters `P` with dissipative Robin weights `P.α₁ * P.β₁ ≤ 0` and
`0 ≤ P.α₂ * P.β₂`, $\det(\mathcal{S}(p))$ has the exact same strict sign as
$\det(\mathcal{S}^a(p))$ for every `p > 0`. -/
theorem det_systemMatrix_mul_det_reducedSystemMatrix_pos_of_dissipative
    (P : ReactionDiffusionParams) [hP : IsAdmissibleParams P]
    (h1 : P.α₁ * P.β₁ ≤ 0) (h2 : 0 ≤ P.α₂ * P.β₂) {p : ℝ} (hp : 0 < p) :
    0 < Matrix.det (systemMatrix P p) * Matrix.det (reducedSystemMatrix P p) := by
  have hbp : 0 < P.b + p := hP.b_add_pos hp
  have hs_pos : 0 < Real.sqrt (P.b + p) := Real.sqrt_pos.mpr hbp
  have hL := abs_add_le_abs_sub_of_mul_nonpos hP.a_pos hs_pos hP.left_nondeg h1
  have h2' : (-P.α₂) * P.β₂ ≤ 0 := by rw [neg_mul]; exact neg_nonpos.mpr h2
  have hR : |P.β₂ * Real.sqrt (P.b + p) - P.a * P.α₂| ≤
      |P.β₂ * Real.sqrt (P.b + p) + P.a * P.α₂| ∧
      0 < |P.β₂ * Real.sqrt (P.b + p) + P.a * P.α₂| := by
    simpa [sub_eq_add_neg, mul_neg] using
      abs_add_le_abs_sub_of_mul_nonpos (α := -P.α₂) (β := P.β₂) hP.a_pos hs_pos
        (by simpa using hP.right_nondeg) h2'
  let s : ℝ := Real.sqrt (P.b + p)
  let A : ℝ := (P.β₁ * s - P.a * P.α₁) * (P.β₂ * s + P.a * P.α₂)
  let B : ℝ := (P.β₁ * s + P.a * P.α₁) * (P.β₂ * s - P.a * P.α₂)
  let χ₂ : ℝ := chi P.a P.b (2 * (P.l₂ - P.l₁)) p
  have hA_pos : 0 < |A| := by dsimp [A]; rw [abs_mul]; exact mul_pos hL.2 hR.2
  have hB_le : |B| ≤ |A| := by
    dsimp [A, B]; rw [abs_mul, abs_mul]
    exact mul_le_mul hL.1 hR.1 (abs_nonneg _) (abs_nonneg _)
  have hχ_lt_one : χ₂ < 1 := by
    rw [show χ₂ = Real.exp (-(2 * (P.l₂ - P.l₁)) * s / P.a) from rfl, Real.exp_lt_one_iff]
    have hlen : 0 < P.l₂ - P.l₁ := hP.l₂_sub_l₁_pos
    exact div_neg_of_neg_of_pos (by nlinarith) hP.a_pos
  have hBχ_lt_A : |B * χ₂| < |A| := by
    rw [abs_mul, abs_of_pos (chi_pos _ _ _ _)]
    exact (mul_le_mul_of_nonneg_right hB_le (chi_pos _ _ _ _).le).trans_lt
      ((mul_lt_mul_of_pos_left hχ_lt_one hA_pos).trans_eq (mul_one _))
  have hprod_pos : 0 < (-A + B * χ₂) * (-A) := by
    have hsq_lt : (B * χ₂) ^ 2 < (-A) ^ 2 := sq_lt_sq.mpr (by simpa [abs_neg] using hBχ_lt_A)
    rw [show (-A + B * χ₂) * (-A) = ((-A) ^ 2 - (B * χ₂) ^ 2 + (-A + B * χ₂) ^ 2) / 2 by ring]
    have h1 : 0 < (-A) ^ 2 - (B * χ₂) ^ 2 := sub_pos.mpr hsq_lt
    have h2 : 0 ≤ (-A + B * χ₂) ^ 2 := sq_nonneg _
    positivity
  rw [det_systemMatrix_eq_factored P hbp, det_reducedSystemMatrix_eq_neg_div P hbp]
  have hden_pos : 0 < (4 * (P.b + p)) * (4 * (P.b + p)) := by positivity
  have hgoal : (-(P.β₁ * Real.sqrt (P.b + p) - P.a * P.α₁) *
        (P.β₂ * Real.sqrt (P.b + p) + P.a * P.α₂) +
      (P.β₁ * Real.sqrt (P.b + p) + P.a * P.α₁) *
        (P.β₂ * Real.sqrt (P.b + p) - P.a * P.α₂) *
        chi P.a P.b (2 * (P.l₂ - P.l₁)) p) / (4 * (P.b + p)) *
      (-((P.β₁ * Real.sqrt (P.b + p) - P.a * P.α₁) *
        (P.β₂ * Real.sqrt (P.b + p) + P.a * P.α₂)) / (4 * (P.b + p))) =
      ((-A + B * χ₂) * (-A)) / ((4 * (P.b + p)) * (4 * (P.b + p))) := by
    dsimp [A, B, χ₂, s]; rw [div_mul_div_comm]; congr 1; ring
  rw [hgoal]
  exact div_pos hprod_pos hden_pos

/-- Nonvanishing of $\det(\mathcal{S}(p))$ for all `p > 0` under dissipative Robin boundary
weights `P.α₁ * P.β₁ ≤ 0` and `0 ≤ P.α₂ * P.β₂` (covering Dirichlet, Neumann, and standard
Robin cooling conditions). -/
theorem det_systemMatrix_ne_zero_of_dissipative
    (P : ReactionDiffusionParams) [hP : IsAdmissibleParams P]
    (h1 : P.α₁ * P.β₁ ≤ 0) (h2 : 0 ≤ P.α₂ * P.β₂) {p : ℝ} (hp : 0 < p) :
    Matrix.det (systemMatrix P p) ≠ 0 :=
  left_ne_zero_of_mul
    (det_systemMatrix_mul_det_reducedSystemMatrix_pos_of_dissipative P h1 h2 hp).ne'

/-- Strict positivity of $\det(\mathcal{S}(p))$ for all `p > 0` in the Dirichlet case. -/
theorem det_systemMatrix_pos_dirichlet {a b l₁ l₂ p : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hl : l₁ < l₂) (hp : 0 < p) :
    0 < Matrix.det (systemMatrix (ReactionDiffusionParams.dirichlet a b l₁ l₂) p) := by
  have hbp : 0 < b + p := by linarith
  rw [det_systemMatrix_eq_factored _ hbp]
  simp only [ReactionDiffusionParams.dirichlet_a, ReactionDiffusionParams.dirichlet_b,
    ReactionDiffusionParams.dirichlet_l₁, ReactionDiffusionParams.dirichlet_l₂,
    ReactionDiffusionParams.dirichlet_α₁, ReactionDiffusionParams.dirichlet_β₁,
    ReactionDiffusionParams.dirichlet_α₂, ReactionDiffusionParams.dirichlet_β₂]
  have hχ_lt_one : chi a b (2 * (l₂ - l₁)) p < 1 := by
    rw [chi_def, Real.exp_lt_one_iff]
    have hs : 0 < Real.sqrt (b + p) := Real.sqrt_pos.mpr hbp
    exact div_neg_of_neg_of_pos (by nlinarith) ha
  have hpos : 0 < (a ^ 2 * (1 - chi a b (2 * (l₂ - l₁)) p)) / (4 * (b + p)) := by
    have h1 : 0 < 1 - chi a b (2 * (l₂ - l₁)) p := sub_pos.mpr hχ_lt_one
    positivity
  refine hpos.trans_eq ?_; ring

/-- Strict negativity of $\det(\mathcal{S}(p))$ for all `p > 0` in the Neumann case. -/
theorem det_systemMatrix_neg_neumann {a b l₁ l₂ p : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hl : l₁ < l₂) (hp : 0 < p) :
    Matrix.det (systemMatrix (ReactionDiffusionParams.neumann a b l₁ l₂) p) < 0 := by
  have hbp : 0 < b + p := by linarith
  rw [det_systemMatrix_eq_factored _ hbp]
  simp only [ReactionDiffusionParams.neumann_a, ReactionDiffusionParams.neumann_b,
    ReactionDiffusionParams.neumann_l₁, ReactionDiffusionParams.neumann_l₂,
    ReactionDiffusionParams.neumann_α₁, ReactionDiffusionParams.neumann_β₁,
    ReactionDiffusionParams.neumann_α₂, ReactionDiffusionParams.neumann_β₂]
  have hχ_lt_one : chi a b (2 * (l₂ - l₁)) p < 1 := by
    rw [chi_def, Real.exp_lt_one_iff]
    have hs : 0 < Real.sqrt (b + p) := Real.sqrt_pos.mpr hbp
    exact div_neg_of_neg_of_pos (by nlinarith) ha
  have hsq : Real.sqrt (b + p) ^ 2 = b + p := Real.sq_sqrt hbp.le
  have hpos : 0 < ((b + p) * (1 - chi a b (2 * (l₂ - l₁)) p)) / (4 * (b + p)) := by
    have h1 : 0 < 1 - chi a b (2 * (l₂ - l₁)) p := sub_pos.mpr hχ_lt_one
    positivity
  have heq : (-(1 * Real.sqrt (b + p) - a * 0) * (1 * Real.sqrt (b + p) + a * 0) +
      (1 * Real.sqrt (b + p) + a * 0) * (1 * Real.sqrt (b + p) - a * 0) *
        chi a b (2 * (l₂ - l₁)) p) / (4 * (b + p)) =
      -(((b + p) * (1 - chi a b (2 * (l₂ - l₁)) p)) / (4 * (b + p))) := by
    calc _ = (-(Real.sqrt (b + p) ^ 2) * (1 - chi a b (2 * (l₂ - l₁)) p)) / (4 * (b + p)) := by
            ring
      _ = -(((b + p) * (1 - chi a b (2 * (l₂ - l₁)) p)) / (4 * (b + p))) := by rw [hsq]; ring
  linarith

private lemma exists_pos_eventually_le_abs_linear_sqrt (b c d : ℝ) (hcd : c ^ 2 + d ^ 2 ≠ 0) :
    ∃ δ > (0 : ℝ), ∀ᶠ p : ℝ in atTop, δ ≤ |d * Real.sqrt (b + p) + c| := by
  by_cases hd : d = 0
  · exact ⟨|c|, abs_pos.mpr fun h0 ↦ hcd (by simp [h0, hd]),
      Eventually.of_forall fun p ↦ by simp [hd]⟩
  · have hd_pos : 0 < |d| := abs_pos.mpr hd
    refine ⟨|d| / 2, half_pos hd_pos,
      eventually_atTop.mpr ⟨(2 * |c| / |d| + 1) ^ 2 - b, fun p hp ↦ ?_⟩⟩
    have hs_ge : 2 * |c| / |d| + 1 ≤ Real.sqrt (b + p) := Real.le_sqrt_of_sq_le (by linarith)
    have hmul_ge : 2 * |c| + |d| ≤ |d| * Real.sqrt (b + p) := by
      have h1 := mul_le_mul_of_nonneg_left hs_ge hd_pos.le
      have h2 : |d| * (2 * |c| / |d| + 1) = 2 * |c| + |d| := by field_simp [hd_pos.ne']
      linarith
    have htri : |d| * Real.sqrt (b + p) - |c| ≤ |d * Real.sqrt (b + p) + c| := by
      have hsub := abs_sub_abs_le_abs_sub (d * Real.sqrt (b + p)) (-c)
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_neg, sub_neg_eq_add] at hsub
      exact hsub
    linarith [abs_nonneg c]

/-- Eventual nonvanishing of $\det(\mathcal{S}(p))$ for all sufficiently large `p > 0`,
holding for arbitrary admissible parameters `P` regardless of boundary weight signs. -/
theorem det_systemMatrix_ne_zero_eventually
    (P : ReactionDiffusionParams) [hP : IsAdmissibleParams P] :
    ∃ p₀ > (0 : ℝ), ∀ p ≥ p₀, Matrix.det (systemMatrix P p) ≠ 0 := by
  have ha_pos : 0 < P.a := hP.a_pos
  have hleft_nd : (-P.a * P.α₁) ^ 2 + P.β₁ ^ 2 ≠ 0 := fun h0 ↦ by
    have h1 : P.a * P.α₁ = 0 := by nlinarith [sq_nonneg (-P.a * P.α₁), sq_nonneg P.β₁]
    have h2 : P.β₁ = 0 := by nlinarith [sq_nonneg (-P.a * P.α₁), sq_nonneg P.β₁]
    exact hP.left_nondeg (by simp [(mul_eq_zero.mp h1).resolve_left ha_pos.ne', h2])
  have hright_nd : (P.a * P.α₂) ^ 2 + P.β₂ ^ 2 ≠ 0 := fun h0 ↦ by
    have h1 : P.a * P.α₂ = 0 := by nlinarith [sq_nonneg (P.a * P.α₂), sq_nonneg P.β₂]
    have h2 : P.β₂ = 0 := by nlinarith [sq_nonneg (P.a * P.α₂), sq_nonneg P.β₂]
    exact hP.right_nondeg (by simp [(mul_eq_zero.mp h1).resolve_left ha_pos.ne', h2])
  obtain ⟨δ₁, _, hδ₁_ev⟩ :=
    exists_pos_eventually_le_abs_linear_sqrt P.b (-P.a * P.α₁) P.β₁ hleft_nd
  obtain ⟨δ₂, hδ₂_pos, hδ₂_ev⟩ :=
    exists_pos_eventually_le_abs_linear_sqrt P.b (P.a * P.α₂) P.β₂ hright_nd
  let c₀ : ℝ := (δ₁ * δ₂) / 8
  have hc₀_pos : 0 < c₀ := by positivity
  let M : ℝ := ((P.a / 2) * |P.α₁| + |P.β₁| / 2) * ((P.a / 2) * |P.α₂| + |P.β₂| / 2) + 1
  have hM_pos : 0 < M := by positivity
  have hlen2 : 0 < 2 * (P.l₂ - P.l₁) := mul_pos two_pos hP.l₂_sub_l₁_pos
  have hchi_small : ∀ᶠ p : ℝ in atTop, p * chi P.a P.b (2 * (P.l₂ - P.l₁)) p < c₀ / M :=
    ((tendsto_pow_mul_chi_atTop (b := P.b) ha_pos hlen2 1).eventually
      (gt_mem_nhds (div_pos hc₀_pos hM_pos))).mono fun p hp ↦ by simpa using hp
  have hev : ∀ᶠ p : ℝ in atTop, Matrix.det (systemMatrix P p) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (1 : ℝ),
      eventually_ge_atTop P.b, eventually_ge_atTop (1 - P.b),
      hδ₁_ev, hδ₂_ev, hchi_small] with p hp_pos hp1 hpb hp1b hL hR hchi
    have hbp : 0 < P.b + p := hP.b_add_pos hp_pos
    have hL' : δ₁ ≤ |P.β₁ * Real.sqrt (P.b + p) - P.a * P.α₁| := by
      simpa [sub_eq_add_neg, neg_mul] using hL
    have hred_lb : c₀ ≤ p * |Matrix.det (reducedSystemMatrix P p)| := by
      rw [det_reducedSystemMatrix_eq_neg_div P hbp, abs_div, abs_neg, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 4 * (P.b + p))]
      have hnum := mul_le_mul hL' hR hδ₂_pos.le (abs_nonneg _)
      calc c₀ = p * ((δ₁ * δ₂) / (8 * p)) := by dsimp [c₀]; field_simp [hp_pos.ne']
        _ ≤ p * ((|P.β₁ * Real.sqrt (P.b + p) - P.a * P.α₁| *
              |P.β₂ * Real.sqrt (P.b + p) + P.a * P.α₂|) / (4 * (P.b + p))) :=
            mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hnum (by positivity)
              (by linarith)) hp_pos.le
    have hquot_pos : 0 < P.a / (2 * Real.sqrt (P.b + p)) := by positivity
    have ha_le : P.a / (2 * Real.sqrt (P.b + p)) ≤ P.a / 2 := by
      have hs1 : 1 ≤ Real.sqrt (P.b + p) := Real.one_le_sqrt.mpr (by linarith)
      calc P.a / (2 * Real.sqrt (P.b + p)) = (P.a / 2) / Real.sqrt (P.b + p) := by ring
        _ ≤ (P.a / 2) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hs1
        _ = P.a / 2 := div_one _
    have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
    have hf1 : |(P.a / (2 * Real.sqrt (P.b + p))) * P.α₁ + (1 / 2 : ℝ) * P.β₁| ≤
        (P.a / 2) * |P.α₁| + |P.β₁| / 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hquot_pos, hhalf]
      linarith [mul_le_mul_of_nonneg_right ha_le (abs_nonneg P.α₁)]
    have hf2 : |(-P.a / (2 * Real.sqrt (P.b + p))) * P.α₂ + (1 / 2 : ℝ) * P.β₂| ≤
        (P.a / 2) * |P.α₂| + |P.β₂| / 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_div, abs_neg, abs_of_pos ha_pos,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.sqrt (P.b + p)), hhalf]
      linarith [mul_le_mul_of_nonneg_right ha_le (abs_nonneg P.α₂)]
    have hrem_ub : p * |Matrix.det (systemMatrix P p) - Matrix.det (reducedSystemMatrix P p)| <
        c₀ := by
      rw [det_systemMatrix_eq_det_reducedSystemMatrix_add, add_sub_cancel_left,
        abs_mul, abs_mul, abs_of_pos (chi_pos _ _ _ _)]
      have hprod_le : |(P.a / (2 * Real.sqrt (P.b + p))) * P.α₁ + (1 / 2 : ℝ) * P.β₁| *
          |(-P.a / (2 * Real.sqrt (P.b + p))) * P.α₂ + (1 / 2 : ℝ) * P.β₂| ≤ M := by
        have hmul := mul_le_mul hf1 hf2 (abs_nonneg _) (by positivity)
        dsimp [M]; linarith
      calc _ = (|(P.a / (2 * Real.sqrt (P.b + p))) * P.α₁ + (1 / 2 : ℝ) * P.β₁| *
              |(-P.a / (2 * Real.sqrt (P.b + p))) * P.α₂ + (1 / 2 : ℝ) * P.β₂|) *
              (p * chi P.a P.b (2 * (P.l₂ - P.l₁)) p) := by ring
        _ ≤ M * (p * chi P.a P.b (2 * (P.l₂ - P.l₁)) p) :=
            mul_le_mul_of_nonneg_right hprod_le (mul_nonneg hp_pos.le (chi_pos _ _ _ _).le)
        _ < M * (c₀ / M) := mul_lt_mul_of_pos_left hchi hM_pos
        _ = c₀ := by field_simp [hM_pos.ne']
    have hlt := lt_of_mul_lt_mul_left (lt_of_lt_of_le hrem_ub hred_lb) hp_pos.le
    intro hdet0; rw [hdet0, zero_sub, abs_neg] at hlt; exact lt_irrefl _ hlt
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  exact ⟨max 1 N, by positivity, fun p hp ↦ hN p ((le_max_right 1 N).trans hp)⟩

/-- Existence of a positive Laplace frequency $p > 0$ at which $\det(\mathcal{S}(p)) \ne 0$ for
arbitrary admissible parameters `P`. -/
theorem exists_p_det_systemMatrix_ne_zero
    (P : ReactionDiffusionParams) [hP : IsAdmissibleParams P] :
    ∃ p > (0 : ℝ), Matrix.det (systemMatrix P p) ≠ 0 := by
  obtain ⟨p₀, hp₀, hp⟩ := det_systemMatrix_ne_zero_eventually P
  exact ⟨p₀, hp₀, hp p₀ le_rfl⟩

/-- Sharpness witness for non-dissipative boundary weights: there exist admissible parameters `P`
(with $\alpha_1 \beta_1 > 0$) and a positive Laplace frequency $p > 0$ such that
$\det(\mathcal{S}(p)) = 0$. -/
theorem exists_nonDissipative_det_systemMatrix_eq_zero :
    ∃ P : ReactionDiffusionParams, IsAdmissibleParams P ∧
      ∃ p > (0 : ℝ), Matrix.det (systemMatrix P p) = 0 := by
  let P : ReactionDiffusionParams := ⟨1, 0, 0, 1, 2, 1, 1, 0⟩
  refine ⟨P, ⟨zero_lt_one, le_rfl, zero_lt_one, by norm_num, by norm_num⟩, ?_⟩
  let f : ℝ → ℝ := fun p ↦ Matrix.det (systemMatrix P p)
  have hf_cont : ContinuousOn f (Set.Icc (1 / 4 : ℝ) 4) := fun p hp ↦ by
    have hp_pos : 0 < p := by linarith [hp.1]
    have heq : f =ᶠ[𝓝 p] fun q ↦
        (-(P.β₁ * Real.sqrt (P.b + q) - P.a * P.α₁) *
            (P.β₂ * Real.sqrt (P.b + q) + P.a * P.α₂) +
          (P.β₁ * Real.sqrt (P.b + q) + P.a * P.α₁) *
            (P.β₂ * Real.sqrt (P.b + q) - P.a * P.α₂) *
            chi P.a P.b (2 * (P.l₂ - P.l₁)) q) / (4 * (P.b + q)) :=
      eventuallyEq_of_mem (Ioi_mem_nhds hp_pos) fun q hq ↦ by
        have hq_pos : 0 < q := hq
        exact det_systemMatrix_eq_factored P (by dsimp [P]; linarith)
    have hsqrt : ContinuousAt (fun q : ℝ ↦ Real.sqrt (P.b + q)) p :=
      Real.continuous_sqrt.continuousAt.comp (continuousAt_const.add continuousAt_id)
    have hchi : ContinuousAt (fun q : ℝ ↦ chi P.a P.b (2 * (P.l₂ - P.l₁)) q) p := by
      simp only [chi_def]
      exact Real.continuous_exp.continuousAt.comp ((continuousAt_const.mul hsqrt).div_const P.a)
    have hg_cont : ContinuousAt (fun q ↦
        (-(P.β₁ * Real.sqrt (P.b + q) - P.a * P.α₁) *
            (P.β₂ * Real.sqrt (P.b + q) + P.a * P.α₂) +
          (P.β₁ * Real.sqrt (P.b + q) + P.a * P.α₁) *
            (P.β₂ * Real.sqrt (P.b + q) - P.a * P.α₂) *
            chi P.a P.b (2 * (P.l₂ - P.l₁)) q) / (4 * (P.b + q))) p :=
      ((((continuousAt_const.mul hsqrt).sub continuousAt_const).neg.mul
        ((continuousAt_const.mul hsqrt).add continuousAt_const)).add
        ((((continuousAt_const.mul hsqrt).add continuousAt_const).mul
          ((continuousAt_const.mul hsqrt).sub continuousAt_const)).mul hchi)).div
        (continuousAt_const.mul (continuousAt_const.add continuousAt_id))
        (by dsimp [P]; positivity)
    exact (hg_cont.congr_of_eventuallyEq heq).continuousWithinAt
  have hf_low : 0 ≤ f (1 / 4) := by
    dsimp [f]; rw [det_systemMatrix_eq_factored P (by dsimp [P]; norm_num)]
    have hsqrt : Real.sqrt (P.b + (1 / 4 : ℝ)) = 1 / 2 := by
      dsimp [P]
      rw [zero_add, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hchi : chi P.a P.b (2 * (P.l₂ - P.l₁)) (1 / 4) = Real.exp (-1) := by
      rw [chi_def, hsqrt]; dsimp [P]; congr 1; ring
    rw [hsqrt, hchi]; dsimp [P]; linarith [Real.exp_neg_one_lt_d9]
  have hf_high : f 4 ≤ 0 := by
    dsimp [f]; rw [det_systemMatrix_eq_factored P (by dsimp [P]; norm_num)]
    have hsqrt : Real.sqrt (P.b + (4 : ℝ)) = 2 := by
      dsimp [P]; rw [zero_add, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    have hchi_pos : 0 < chi 1 0 (2 * (1 - 0)) 4 := chi_pos _ _ _ _
    dsimp [P]
    rw [show (-(1 * 2 - 1 * 2) * (0 * 2 + 1 * 1) +
        (1 * 2 + 1 * 2) * (0 * 2 - 1 * 1) * chi 1 0 (2 * (1 - 0)) 4) / (4 * (0 + 4)) =
        -(chi 1 0 (2 * (1 - 0)) 4 / 4) by ring]
    exact neg_nonpos.mpr (div_nonneg hchi_pos.le (by norm_num))
  obtain ⟨p, hp_mem, hp_zero⟩ := intermediate_value_Icc' (by norm_num : (1 / 4 : ℝ) ≤ 4)
    hf_cont ⟨hf_high, hf_low⟩
  exact ⟨p, by linarith [hp_mem.1], hp_zero⟩

/-! ### Section 5: Cramer's Rule Solutions (Eqs. 36--39) and Energy Uniqueness -/

/-- Cramer determinant solution for the left boundary value $U(l_1, p)$ (eq. 36). -/
def cramerUL1 (P : ReactionDiffusionParams) (p G₁ G₂ R_l1 R_l2 : ℝ) : ℝ :=
  Matrix.det ((systemMatrix P p).updateCol 0 ![G₁, G₂, R_l1, R_l2]) /
    Matrix.det (systemMatrix P p)

/-- Cramer determinant solution for the left boundary spatial derivative $U_x(l_1, p)$
(eq. 37). -/
def cramerUxL1 (P : ReactionDiffusionParams) (p G₁ G₂ R_l1 R_l2 : ℝ) : ℝ :=
  Matrix.det ((systemMatrix P p).updateCol 1 ![G₁, G₂, R_l1, R_l2]) /
    Matrix.det (systemMatrix P p)

/-- Cramer determinant solution for the right boundary value $U(l_2, p)$ (eq. 38). -/
def cramerUL2 (P : ReactionDiffusionParams) (p G₁ G₂ R_l1 R_l2 : ℝ) : ℝ :=
  Matrix.det ((systemMatrix P p).updateCol 2 ![G₁, G₂, R_l1, R_l2]) /
    Matrix.det (systemMatrix P p)

/-- Cramer determinant solution for the right boundary spatial derivative $U_x(l_2, p)$
(eq. 39). -/
def cramerUxL2 (P : ReactionDiffusionParams) (p G₁ G₂ R_l1 R_l2 : ℝ) : ℝ :=
  Matrix.det ((systemMatrix P p).updateCol 3 ![G₁, G₂, R_l1, R_l2]) /
    Matrix.det (systemMatrix P p)

theorem cramerUL1_def (P : ReactionDiffusionParams) (p G₁ G₂ R_l1 R_l2 : ℝ) :
    cramerUL1 P p G₁ G₂ R_l1 R_l2 =
      Matrix.det ((systemMatrix P p).updateCol 0 ![G₁, G₂, R_l1, R_l2]) /
        Matrix.det (systemMatrix P p) := rfl

theorem cramerUxL1_def (P : ReactionDiffusionParams) (p G₁ G₂ R_l1 R_l2 : ℝ) :
    cramerUxL1 P p G₁ G₂ R_l1 R_l2 =
      Matrix.det ((systemMatrix P p).updateCol 1 ![G₁, G₂, R_l1, R_l2]) /
        Matrix.det (systemMatrix P p) := rfl

theorem cramerUL2_def (P : ReactionDiffusionParams) (p G₁ G₂ R_l1 R_l2 : ℝ) :
    cramerUL2 P p G₁ G₂ R_l1 R_l2 =
      Matrix.det ((systemMatrix P p).updateCol 2 ![G₁, G₂, R_l1, R_l2]) /
        Matrix.det (systemMatrix P p) := rfl

theorem cramerUxL2_def (P : ReactionDiffusionParams) (p G₁ G₂ R_l1 R_l2 : ℝ) :
    cramerUxL2 P p G₁ G₂ R_l1 R_l2 =
      Matrix.det ((systemMatrix P p).updateCol 3 ![G₁, G₂, R_l1, R_l2]) /
        Matrix.det (systemMatrix P p) := rfl

private lemma det_updateCol_zero (A : Matrix (Fin 4) (Fin 4) ℝ) (j : Fin 4) :
    Matrix.det (A.updateCol j 0) = 0 :=
  Matrix.det_eq_zero_of_column_eq_zero j fun i ↦ by simp

private lemma vec_zero_eq : (![0, 0, 0, 0] : Fin 4 → ℝ) = 0 := by
  ext i; fin_cases i <;> rfl

@[simp]
theorem cramerUL1_zero (P : ReactionDiffusionParams) (p : ℝ) : cramerUL1 P p 0 0 0 0 = 0 := by
  rw [cramerUL1_def, vec_zero_eq, det_updateCol_zero, zero_div]

@[simp]
theorem cramerUxL1_zero (P : ReactionDiffusionParams) (p : ℝ) : cramerUxL1 P p 0 0 0 0 = 0 := by
  rw [cramerUxL1_def, vec_zero_eq, det_updateCol_zero, zero_div]

@[simp]
theorem cramerUL2_zero (P : ReactionDiffusionParams) (p : ℝ) : cramerUL2 P p 0 0 0 0 = 0 := by
  rw [cramerUL2_def, vec_zero_eq, det_updateCol_zero, zero_div]

@[simp]
theorem cramerUxL2_zero (P : ReactionDiffusionParams) (p : ℝ) : cramerUxL2 P p 0 0 0 0 = 0 := by
  rw [cramerUxL2_def, vec_zero_eq, det_updateCol_zero, zero_div]

private def cramerVec (P : ReactionDiffusionParams) (p G₁ G₂ R_l1 R_l2 : ℝ) : Fin 4 → ℝ :=
  ![cramerUL1 P p G₁ G₂ R_l1 R_l2, cramerUxL1 P p G₁ G₂ R_l1 R_l2,
    cramerUL2 P p G₁ G₂ R_l1 R_l2, cramerUxL2 P p G₁ G₂ R_l1 R_l2]

private lemma cramerVec_eq_smul_cramer (P : ReactionDiffusionParams) (p G₁ G₂ R_l1 R_l2 : ℝ) :
    cramerVec P p G₁ G₂ R_l1 R_l2 =
      (Matrix.det (systemMatrix P p))⁻¹ •
        Matrix.cramer (systemMatrix P p) ![G₁, G₂, R_l1, R_l2] := by
  ext j; fin_cases j <;>
    simp [cramerVec, cramerUL1_def, cramerUxL1_def, cramerUL2_def, cramerUxL2_def,
      Matrix.cramer_apply, div_eq_inv_mul]

/-- Cramer's rule verification for the $4 \times 4$ boundary system (eqs. 36--39): whenever
$\det(\mathcal{S}(p)) \ne 0$, the vector of Cramer determinant solutions solves
$\mathcal{S}(p)\,x = [G_1, G_2, R_{l_1}, R_{l_2}]^{\top}$. -/
theorem mulVec_cramerSystemSolution (P : ReactionDiffusionParams) {p : ℝ}
    (hdet : Matrix.det (systemMatrix P p) ≠ 0) (G₁ G₂ R_l1 R_l2 : ℝ) :
    Matrix.mulVec (systemMatrix P p)
        ![cramerUL1 P p G₁ G₂ R_l1 R_l2, cramerUxL1 P p G₁ G₂ R_l1 R_l2,
          cramerUL2 P p G₁ G₂ R_l1 R_l2, cramerUxL2 P p G₁ G₂ R_l1 R_l2] =
      ![G₁, G₂, R_l1, R_l2] := by
  change Matrix.mulVec (systemMatrix P p) (cramerVec P p G₁ G₂ R_l1 R_l2) = _
  rw [cramerVec_eq_smul_cramer, Matrix.mulVec_smul, Matrix.mulVec_cramer,
    smul_smul, inv_mul_cancel₀ hdet, one_smul]

/-- Uniqueness of the solution to `Matrix.mulVec (systemMatrix P p) x = ![G₁, G₂, R_l1, R_l2]`
whenever $\det(\mathcal{S}(p)) \ne 0$. -/
theorem eq_cramerSystemSolution_of_mulVec (P : ReactionDiffusionParams) {p : ℝ}
    (hdet : Matrix.det (systemMatrix P p) ≠ 0) {x : Fin 4 → ℝ} {G₁ G₂ R_l1 R_l2 : ℝ}
    (hx : Matrix.mulVec (systemMatrix P p) x = ![G₁, G₂, R_l1, R_l2]) :
    x = ![cramerUL1 P p G₁ G₂ R_l1 R_l2, cramerUxL1 P p G₁ G₂ R_l1 R_l2,
      cramerUL2 P p G₁ G₂ R_l1 R_l2, cramerUxL2 P p G₁ G₂ R_l1 R_l2] := by
  apply Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det (systemMatrix P p)).mpr (isUnit_iff_ne_zero.mpr hdet))
  rw [hx, mulVec_cramerSystemSolution P hdet]

/-- Unified exact Laplace-domain operational solution $U(x, p)$ (eq. 27) obtained by substituting
the Cramer determinant boundary traces (eqs. 36--39) for `(G₁ p, G₂ p, R P.l₁ p, R P.l₂ p)`. -/
def laplaceExactOperationalSol (P : ReactionDiffusionParams) (R : ℝ → ℝ → ℝ)
    (G₁ G₂ : ℝ → ℝ) (x p : ℝ) : ℝ :=
  laplaceOperationalSol P R
    (fun q ↦ cramerUL1 P q (G₁ q) (G₂ q) (R P.l₁ q) (R P.l₂ q))
    (fun q ↦ cramerUL2 P q (G₁ q) (G₂ q) (R P.l₁ q) (R P.l₂ q))
    (fun q ↦ cramerUxL1 P q (G₁ q) (G₂ q) (R P.l₁ q) (R P.l₂ q))
    (fun q ↦ cramerUxL2 P q (G₁ q) (G₂ q) (R P.l₁ q) (R P.l₂ q)) x p

theorem laplaceExactOperationalSol_def (P : ReactionDiffusionParams) (R : ℝ → ℝ → ℝ)
    (G₁ G₂ : ℝ → ℝ) (x p : ℝ) :
    laplaceExactOperationalSol P R G₁ G₂ x p =
      laplaceOperationalSol P R
        (fun q ↦ cramerUL1 P q (G₁ q) (G₂ q) (R P.l₁ q) (R P.l₂ q))
        (fun q ↦ cramerUL2 P q (G₁ q) (G₂ q) (R P.l₁ q) (R P.l₂ q))
        (fun q ↦ cramerUxL1 P q (G₁ q) (G₂ q) (R P.l₁ q) (R P.l₂ q))
        (fun q ↦ cramerUxL2 P q (G₁ q) (G₂ q) (R P.l₁ q) (R P.l₂ q)) x p := rfl

/-- Exact BVP verification for `laplaceExactOperationalSol`: whenever $\det(\mathcal{S}(p)) \ne 0$
and `R · p` satisfies the Laplace-domain ODE and free-space boundary derivative relations at
`P.l₁` and `P.l₂`, `laplaceExactOperationalSol P R G₁ G₂ · p` solves
`IsLaplaceReactionDiffusionBVP P p`. -/
theorem isLaplaceReactionDiffusionBVP_laplaceExactOperationalSol
    (P : ReactionDiffusionParams) [hP : IsAdmissibleParams P]
    {p : ℝ} (hp : 0 < p) (hdet : Matrix.det (systemMatrix P p) ≠ 0)
    {F φ : ℝ → ℝ} {R : ℝ → ℝ → ℝ} (G₁ G₂ : ℝ → ℝ)
    (hR_diff1 : ∀ x ∈ Set.Ioo P.l₁ P.l₂, DifferentiableAt ℝ (fun ξ ↦ R ξ p) x)
    (hR_diff2 : ∀ x ∈ Set.Ioo P.l₁ P.l₂,
      DifferentiableAt ℝ (fun ξ ↦ deriv (fun ζ ↦ R ζ p) ξ) x)
    (hR_ode : IsLaplaceReactionDiffusionODE P.a P.b p F φ P.l₁ P.l₂ (fun x ↦ R x p))
    (hR1 : HasDerivWithinAt (fun x ↦ R x p)
      ((Real.sqrt (P.b + p) / P.a) * R P.l₁ p) (Set.Ici P.l₁) P.l₁)
    (hR2 : HasDerivWithinAt (fun x ↦ R x p)
      (-(Real.sqrt (P.b + p) / P.a) * R P.l₂ p) (Set.Iic P.l₂) P.l₂) :
    IsLaplaceReactionDiffusionBVP P p F φ (G₁ p) (G₂ p)
      (fun x ↦ laplaceExactOperationalSol P R G₁ G₂ x p) := by
  have hode := isLaplaceReactionDiffusionODE_laplaceOperationalSol P hp
    (fun q ↦ cramerUL1 P q (G₁ q) (G₂ q) (R P.l₁ q) (R P.l₂ q))
    (fun q ↦ cramerUL2 P q (G₁ q) (G₂ q) (R P.l₁ q) (R P.l₂ q))
    (fun q ↦ cramerUxL1 P q (G₁ q) (G₂ q) (R P.l₁ q) (R P.l₂ q))
    (fun q ↦ cramerUxL2 P q (G₁ q) (G₂ q) (R P.l₁ q) (R P.l₂ q))
    hR_diff1 hR_diff2 hR_ode
  obtain ⟨hbc1, hbc2, _, _⟩ := (mulVec_systemMatrix_bvp_iff P hp hR1 hR2
    (fun q ↦ cramerUL1 P q (G₁ q) (G₂ q) (R P.l₁ q) (R P.l₂ q))
    (fun q ↦ cramerUL2 P q (G₁ q) (G₂ q) (R P.l₁ q) (R P.l₂ q))
    (fun q ↦ cramerUxL1 P q (G₁ q) (G₂ q) (R P.l₁ q) (R P.l₂ q))
    (fun q ↦ cramerUxL2 P q (G₁ q) (G₂ q) (R P.l₁ q) (R P.l₂ q)) G₁ G₂).mp
    (mulVec_cramerSystemSolution P hdet (G₁ p) (G₂ p) (R P.l₁ p) (R P.l₂ p))
  exact ⟨hode, hbc1, hbc2⟩

private lemma bdry_energy_left_nonneg {α₁ β₁ w w' : ℝ}
    (hnd : α₁ ^ 2 + β₁ ^ 2 ≠ 0) (hdiss : α₁ * β₁ ≤ 0) (hbc : α₁ * w + β₁ * w' = 0) :
    0 ≤ w * w' := by
  by_cases hβ : β₁ = 0
  · have hα : α₁ ≠ 0 := fun h0 ↦ hnd (by simp [h0, hβ])
    simp [(mul_eq_zero.mp (by simpa [hβ] using hbc)).resolve_left hα]
  · have hw' : w' = -(α₁ / β₁) * w := by field_simp [hβ]; linarith
    have heq : w * (-(α₁ / β₁) * w) = -(α₁ * β₁) * (w / β₁) ^ 2 := by field_simp [hβ]
    rw [hw', heq]
    exact mul_nonneg (neg_nonneg.mpr hdiss) (sq_nonneg _)

private lemma bdry_energy_right_nonpos {α₂ β₂ w w' : ℝ}
    (hnd : α₂ ^ 2 + β₂ ^ 2 ≠ 0) (hdiss : 0 ≤ α₂ * β₂) (hbc : α₂ * w + β₂ * w' = 0) :
    w * w' ≤ 0 := by
  by_cases hβ : β₂ = 0
  · have hα : α₂ ≠ 0 := fun h0 ↦ hnd (by simp [h0, hβ])
    simp [(mul_eq_zero.mp (by simpa [hβ] using hbc)).resolve_left hα]
  · have hw' : w' = -(α₂ / β₂) * w := by field_simp [hβ]; linarith
    have heq : w * (-(α₂ / β₂) * w) = -(α₂ * β₂) * (w / β₂) ^ 2 := by field_simp [hβ]
    rw [hw', heq]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hdiss) (sq_nonneg _)

/-- Uniqueness of solutions to the Laplace-domain reaction--diffusion boundary value problem
`IsLaplaceReactionDiffusionBVP P p F φ G₁ G₂` for admissible parameters `P` with dissipative
Robin weights `P.α₁ * P.β₁ ≤ 0` and `0 ≤ P.α₂ * P.β₂` and `p > 0`, via integration by parts
$\int_{l_1}^{l_2} (a^2 (W')^2 + (b + p) W^2)\,dx \le 0$. -/
theorem unique_isLaplaceReactionDiffusionBVP_of_dissipative
    (P : ReactionDiffusionParams) [hP : IsAdmissibleParams P]
    (h1 : P.α₁ * P.β₁ ≤ 0) (h2 : 0 ≤ P.α₂ * P.β₂) {p : ℝ} (hp : 0 < p)
    {F φ : ℝ → ℝ} {G₁ G₂ : ℝ} {U₁ U₂ : ℝ → ℝ}
    (hU₁ : IsLaplaceReactionDiffusionBVP P p F φ G₁ G₂ U₁)
    (hU₂ : IsLaplaceReactionDiffusionBVP P p F φ G₁ G₂ U₂)
    (hU₁_c1 : ContDiffOn ℝ 1 U₁ (Set.Icc P.l₁ P.l₂))
    (hU₂_c1 : ContDiffOn ℝ 1 U₂ (Set.Icc P.l₁ P.l₂))
    (hU₁_d2 : ∀ x ∈ Set.Ioo P.l₁ P.l₂, DifferentiableAt ℝ (deriv U₁) x)
    (hU₂_d2 : ∀ x ∈ Set.Ioo P.l₁ P.l₂, DifferentiableAt ℝ (deriv U₂) x) :
    ∀ x ∈ Set.Icc P.l₁ P.l₂, U₁ x = U₂ x := by
  have hl : P.l₁ < P.l₂ := hP.l₁_lt_l₂
  have hbp : 0 < P.b + p := hP.b_add_pos hp
  let W : ℝ → ℝ := fun x ↦ U₁ x - U₂ x
  have hW_c1 : ContDiffOn ℝ 1 W (Set.Icc P.l₁ P.l₂) := hU₁_c1.sub hU₂_c1
  have hW_cont : ContinuousOn W (Set.Icc P.l₁ P.l₂) := hW_c1.continuousOn
  let W' : ℝ → ℝ := derivWithin W (Set.Icc P.l₁ P.l₂)
  have hW'_cont : ContinuousOn W' (Set.Icc P.l₁ P.l₂) :=
    hW_c1.continuousOn_derivWithin (uniqueDiffOn_Icc hl) le_rfl
  have hdiff_oo : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ 1 f (Set.Icc P.l₁ P.l₂) →
      ∀ x ∈ Set.Ioo P.l₁ P.l₂, DifferentiableAt ℝ f x := fun hf x hx ↦
    ((hf.mono Set.Ioo_subset_Icc_self).differentiableOn one_ne_zero x hx).differentiableAt
      (Ioo_mem_nhds hx.1 hx.2)
  have hW'_eq_oo : EqOn W' (deriv W) (Set.Ioo P.l₁ P.l₂) := fun x hx ↦
    derivWithin_of_mem_nhds (mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Set.Ioo_subset_Icc_self)
  have hW_ode : ∀ x ∈ Set.Ioo P.l₁ P.l₂,
      -P.a ^ 2 * deriv (deriv W) x + (P.b + p) * W x = 0 := fun x hx ↦ by
    have hd_eq : deriv W =ᶠ[𝓝 x] fun ξ ↦ deriv U₁ ξ - deriv U₂ ξ :=
      eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun ξ hξ ↦
        deriv_sub (hdiff_oo hU₁_c1 ξ hξ) (hdiff_oo hU₂_c1 ξ hξ)
    rw [hd_eq.deriv_eq]
    erw [deriv_sub (hU₁_d2 x hx) (hU₂_d2 x hx)]
    have h1x := hU₁.1 x hx; have h2x := hU₂.1 x hx; dsimp [W]; linarith
  let E : ℝ → ℝ := fun x ↦ P.a ^ 2 * W' x ^ 2 + (P.b + p) * W x ^ 2
  have hE_nonneg : ∀ x : ℝ, 0 ≤ E x := fun x ↦ by dsimp [E]; positivity
  have hE_cont : ContinuousOn E (Set.Icc P.l₁ P.l₂) :=
    (continuousOn_const.mul (hW'_cont.pow 2)).add (continuousOn_const.mul (hW_cont.pow 2))
  have hprod_deriv : ∀ x ∈ Set.Ioo P.l₁ P.l₂,
      HasDerivAt (fun z ↦ P.a ^ 2 * W z * W' z) (E x) x := fun x hx ↦ by
    have hev_W' : W' =ᶠ[𝓝 x] deriv W :=
      eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) hW'_eq_oo
    have hW'_diff : HasDerivAt W' (deriv (deriv W) x) x := by
      have h1 : HasDerivAt (deriv W) (deriv (deriv U₁) x - deriv (deriv U₂) x) x :=
        ((hU₁_d2 x hx).hasDerivAt.sub (hU₂_d2 x hx).hasDerivAt).congr_of_eventuallyEq
          (eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun ξ hξ ↦
            deriv_sub (hdiff_oo hU₁_c1 ξ hξ) (hdiff_oo hU₂_c1 ξ hξ))
      have h2 := h1.congr_of_eventuallyEq hev_W'
      have h2_eq : deriv (deriv U₁) x - deriv (deriv U₂) x = deriv (deriv W) x :=
        h2.deriv.symm.trans hev_W'.deriv_eq
      rwa [h2_eq] at h2
    refine (((hdiff_oo hW_c1 x hx).hasDerivAt.const_mul (P.a ^ 2)).mul hW'_diff).congr_deriv ?_
    dsimp [E]
    rw [hW'_eq_oo hx]
    have hdd : P.a ^ 2 * deriv (deriv W) x = (P.b + p) * W x := by linarith [hW_ode x hx]
    linear_combination W x * hdd
  have hd_l1 : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ 1 f (Set.Icc P.l₁ P.l₂) →
      DifferentiableWithinAt ℝ f (Set.Ici P.l₁) P.l₁ := fun hf ↦
    (hf.differentiableOn one_ne_zero P.l₁ (Set.left_mem_Icc.mpr hl.le)).mono_of_mem_nhdsWithin
      (mem_of_superset (Ico_mem_nhdsGE hl) Set.Ico_subset_Icc_self)
  have hd_l2 : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ 1 f (Set.Icc P.l₁ P.l₂) →
      DifferentiableWithinAt ℝ f (Set.Iic P.l₂) P.l₂ := fun hf ↦
    (hf.differentiableOn one_ne_zero P.l₂ (Set.right_mem_Icc.mpr hl.le)).mono_of_mem_nhdsWithin
      (mem_of_superset (Ioc_mem_nhdsLE hl) Set.Ioc_subset_Icc_self)
  have hW'_eq_l1 : W' P.l₁ = derivWithin W (Set.Ici P.l₁) P.l₁ :=
    ((hd_l1 hW_c1).hasDerivWithinAt.mono Set.Icc_subset_Ici_self).derivWithin
      (uniqueDiffOn_Icc hl P.l₁ (Set.left_mem_Icc.mpr hl.le))
  have hW'_eq_l2 : W' P.l₂ = derivWithin W (Set.Iic P.l₂) P.l₂ :=
    ((hd_l2 hW_c1).hasDerivWithinAt.mono Set.Icc_subset_Iic_self).derivWithin
      (uniqueDiffOn_Icc hl P.l₂ (Set.right_mem_Icc.mpr hl.le))
  have hint_eq : (∫ x in P.l₁..P.l₂, E x) =
      P.a ^ 2 * (W P.l₂ * derivWithin W (Set.Iic P.l₂) P.l₂) -
        P.a ^ 2 * (W P.l₁ * derivWithin W (Set.Ici P.l₁) P.l₁) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hl.le
      ((continuousOn_const.mul hW_cont).mul hW'_cont) hprod_deriv
      (hE_cont.intervalIntegrable_of_Icc hl.le)
    change (∫ x in P.l₁..P.l₂, E x) =
        P.a ^ 2 * W P.l₂ * W' P.l₂ - P.a ^ 2 * W P.l₁ * W' P.l₁ at hftc
    rw [hftc, hW'_eq_l1, hW'_eq_l2]; ring
  have hdw1 : derivWithin W (Set.Ici P.l₁) P.l₁ =
      derivWithin U₁ (Set.Ici P.l₁) P.l₁ - derivWithin U₂ (Set.Ici P.l₁) P.l₁ :=
    derivWithin_sub (hd_l1 hU₁_c1) (hd_l1 hU₂_c1)
  have hdw2 : derivWithin W (Set.Iic P.l₂) P.l₂ =
      derivWithin U₁ (Set.Iic P.l₂) P.l₂ - derivWithin U₂ (Set.Iic P.l₂) P.l₂ :=
    derivWithin_sub (hd_l2 hU₁_c1) (hd_l2 hU₂_c1)
  have hleft_nn : 0 ≤ W P.l₁ * derivWithin W (Set.Ici P.l₁) P.l₁ :=
    bdry_energy_left_nonneg hP.left_nondeg h1
      (by rw [hdw1]; dsimp [W]; linarith [hU₁.2.1, hU₂.2.1])
  have hright_np : W P.l₂ * derivWithin W (Set.Iic P.l₂) P.l₂ ≤ 0 :=
    bdry_energy_right_nonpos hP.right_nondeg h2
      (by rw [hdw2]; dsimp [W]; linarith [hU₁.2.2, hU₂.2.2])
  have hint_zero : (∫ x in P.l₁..P.l₂, E x) = 0 := by
    have ha2 : 0 ≤ P.a ^ 2 := sq_nonneg P.a
    exact le_antisymm (by rw [hint_eq]; nlinarith)
      (intervalIntegral.integral_nonneg hl.le fun x _ ↦ hE_nonneg x)
  have hE_ae : E =ᵐ[volume.restrict (Set.Ioc P.l₁ P.l₂)] 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hl.le
      (Eventually.of_forall fun x ↦ hE_nonneg x)
      (hE_cont.intervalIntegrable_of_Icc hl.le)).mp hint_zero
  have hE_ioc : EqOn E 0 (Set.Ioc P.l₁ P.l₂) :=
    Measure.eqOn_Ioc_of_ae_eq volume hE_ae
      (hE_cont.mono Set.Ioc_subset_Icc_self) continuousOn_const
  have hW_ioc : EqOn W 0 (Set.Ioc P.l₁ P.l₂) := fun x hx ↦ by
    have hEx : E x = 0 := hE_ioc hx
    have h1_nn : 0 ≤ P.a ^ 2 * W' x ^ 2 := by positivity
    have h2_nn : 0 ≤ (P.b + p) * W x ^ 2 := by positivity
    have hmul0 : (P.b + p) * W x ^ 2 = 0 := by dsimp [E] at hEx; linarith
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul0).resolve_left hbp.ne')
  have hW_icc : EqOn W 0 (Set.Icc P.l₁ P.l₂) :=
    hW_ioc.of_subset_closure hW_cont continuousOn_const Set.Ioc_subset_Icc_self
      (by rw [closure_Ioc hl.ne])
  intro x hx
  exact sub_eq_zero.mp (hW_icc hx)

/-- Uniqueness corollary for `ContDiff ℝ 2` solutions of the dissipative Laplace-domain BVP. -/
theorem unique_isLaplaceReactionDiffusionBVP_of_dissipative_of_contDiff
    (P : ReactionDiffusionParams) [hP : IsAdmissibleParams P]
    (h1 : P.α₁ * P.β₁ ≤ 0) (h2 : 0 ≤ P.α₂ * P.β₂) {p : ℝ} (hp : 0 < p)
    {F φ : ℝ → ℝ} {G₁ G₂ : ℝ} {U₁ U₂ : ℝ → ℝ}
    (hU₁ : IsLaplaceReactionDiffusionBVP P p F φ G₁ G₂ U₁)
    (hU₂ : IsLaplaceReactionDiffusionBVP P p F φ G₁ G₂ U₂)
    (hU₁_c2 : ContDiff ℝ 2 U₁) (hU₂_c2 : ContDiff ℝ 2 U₂) :
    ∀ x ∈ Set.Icc P.l₁ P.l₂, U₁ x = U₂ x :=
  unique_isLaplaceReactionDiffusionBVP_of_dissipative P h1 h2 hp hU₁ hU₂
    (hU₁_c2.of_le one_le_two).contDiffOn (hU₂_c2.of_le one_le_two).contDiffOn
    (fun x _ ↦ ((contDiff_succ_iff_deriv.mp hU₁_c2).2.2.differentiable one_ne_zero) x)
    (fun x _ ↦ ((contDiff_succ_iff_deriv.mp hU₂_c2).2.2.differentiable one_ne_zero) x)

end Papers.arxiv_2305_12911
