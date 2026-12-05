module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Liu, Ta Duy Nguyen, Thien Hang
   Nguyen, Alina Ene, Huy Lê Nguyen, "High Probability Convergence of Stochastic Gradient
   Methods", arXiv:2302.14843, https://arxiv.org/abs/2302.14843. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.NormSubgaussianVector.Basic
public import Mathlib.Analysis.Normed.Module.Dual

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Sub-Gaussian Random Variables and Exponential Taylor Helpers

This module formalizes Definition 2.1 of
`arXiv:2302.14843`, proves its equivalence on probability spaces to the canonical
`ProbabilityTheory.HasNormSubgaussian` predicate, establishes the finite union-bound tail for the
running maximum of norm-sub-Gaussian noise vectors, and proves the exponential Taylor MGF bounds
`lem:helper-taylor` and `lem:helper-taylor-vector` together with their sharp constant-`1`
`b = 0` refinements needed downstream.

## Main declarations

- `Papers.arxiv_2302_14843.IsSubgaussian`: Definition 2.1 (`def:subgaussian-random-variable`).
- `Papers.arxiv_2302_14843.isSubgaussian_iff_hasNormSubgaussian`,
  `Papers.arxiv_2302_14843.isSubgaussian_norm_iff_hasNormSubgaussian`: equivalence with
  `ProbabilityTheory.HasNormSubgaussian`.
- `Papers.arxiv_2302_14843.measureReal_max_norm_le_of_isSubgaussian`: finite union-bound
  high-probability envelope for the running maximum norm.
- `Papers.arxiv_2302_14843.helper_taylor`,
  `Papers.arxiv_2302_14843.helper_taylor_zero_sharp`,
  `Papers.arxiv_2302_14843.helper_taylor_zero`: scalar exponential Taylor MGF bounds
  (`lem:helper-taylor`).
- `Papers.arxiv_2302_14843.helper_taylor_vector_dual`,
  `Papers.arxiv_2302_14843.helper_taylor_vector_dual_zero_sharp`,
  `Papers.arxiv_2302_14843.helper_taylor_vector_dual_zero`,
  `Papers.arxiv_2302_14843.helper_taylor_vector_inner`,
  `Papers.arxiv_2302_14843.helper_taylor_vector_inner_zero_sharp`,
  `Papers.arxiv_2302_14843.helper_taylor_vector_inner_zero`: dual-pairing and inner-product
  vector exponential Taylor MGF bounds (`lem:helper-taylor-vector`).

## Source correspondence

- `preliminaries.tex:33-39`: `IsSubgaussian`.
- `preliminaries.tex:43-54`:
  `helper_taylor_vector_dual`, `helper_taylor_vector_dual_zero`,
  `helper_taylor_vector_inner`, `helper_taylor_vector_inner_zero`.
- `appendix.tex:6-16`:
  `helper_taylor`, `helper_taylor_zero`.
- `adagrad-norm-nonconvex-analysis.tex:45-46` and
  `adagrad-coord-nonconvex-analysis.tex:126-131`:
  `measureReal_max_norm_le_of_isSubgaussian`.

## Formalization Notes

None. The `b = 0` refinements `helper_taylor_zero_sharp`,
`helper_taylor_vector_dual_zero_sharp`, and `helper_taylor_vector_inner_zero_sharp` establish the
sharp constant `1` in the exponent (strengthening the paper's constant `2` for downstream
AdaGrad martingale bounds).
-/

public section

open MeasureTheory Real Finset
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2302_14843

/-! ### Elementary Exponential Inequalities -/

section ExpAlgebra

/-- Sharp global quadratic upper envelope for `exp u - u`: for every `u : ℝ`,
`Real.exp u - u ≤ Real.exp ((3 / 4 : ℝ) * u ^ 2)`. -/
theorem exp_sub_le_exp_three_fourth_sq (u : ℝ) :
    Real.exp u - u ≤ Real.exp ((3 / 4 : ℝ) * u ^ 2) := by
  by_cases hu_neg : u ≤ -4 / 3
  · have hexp_le : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hquad : -u ≤ (3 / 4 : ℝ) * u ^ 2 := by nlinarith
    have hadd := Real.add_one_le_exp ((3 / 4 : ℝ) * u ^ 2)
    linarith
  · push Not at hu_neg
    by_cases hu_m1 : u ≤ -1
    · have hexp_lt : Real.exp u ≤ 1 / 2 := by
        have h1 : Real.exp u ≤ Real.exp (-1) := Real.exp_le_exp.mpr hu_m1
        have h2 : Real.exp (-1 : ℝ) < 1 / 2 := by
          rw [Real.exp_neg, ← one_div]
          exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [Real.exp_one_gt_d9])
        exact h1.trans h2.le
      have hlhs : Real.exp u - u ≤ 11 / 6 := by linarith
      have hsq : 3 / 4 ≤ (3 / 4 : ℝ) * u ^ 2 := by nlinarith
      have hrhs : (11 / 6 : ℝ) ≤ Real.exp ((3 / 4 : ℝ) * u ^ 2) := by
        have hsum := Real.sum_le_exp_of_nonneg (x := (3 / 4 : ℝ) * u ^ 2) (by positivity) 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
          Nat.factorial_two, Nat.cast_ofNat] at hsum
        nlinarith
      exact hlhs.trans hrhs
    · push Not at hu_m1
      by_cases hu_0 : u ≤ 0
      · have habs : |u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hb := Real.exp_bound (x := u) habs (n := 3) (by decide)
        have hup : Real.exp u - (∑ m ∈ Finset.range 3, u ^ m / m.factorial) ≤
            |u| ^ 3 * ((3 : ℕ).succ / (Nat.factorial 3 * (3 : ℝ))) :=
          (abs_sub_le_iff.1 hb).1
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
          Nat.factorial_two, Nat.cast_ofNat] at hup
        have hcube : |u| ^ 3 ≤ u ^ 2 := by nlinarith [abs_nonneg u, sq_abs u]
        have hlin : Real.exp u - u ≤ 1 + (3 / 4 : ℝ) * u ^ 2 := by
          norm_num at hup
          nlinarith [sq_nonneg u]
        exact hlin.trans (by linarith [Real.add_one_le_exp ((3 / 4 : ℝ) * u ^ 2)])
      · push Not at hu_0
        by_cases hu_1 : u ≤ 1
        · have hb := Real.exp_bound' hu_0.le hu_1 (n := 4) (by decide)
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
            pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
            Nat.factorial_two, Nat.cast_ofNat] at hb
          have hcube : u ^ 3 / 6 ≤ u ^ 2 / 4 + u ^ 4 / 36 := by
            nlinarith [sq_nonneg (u / 2 - u ^ 2 / 6)]
          have hpoly : Real.exp u - u ≤
              1 + (3 / 4 : ℝ) * u ^ 2 + (9 / 32 : ℝ) * u ^ 4 := by
            norm_num at hb ⊢
            linarith [sq_nonneg u, sq_nonneg (u ^ 2)]
          have hexp_ge : 1 + (3 / 4 : ℝ) * u ^ 2 + (9 / 32 : ℝ) * u ^ 4 ≤
              Real.exp ((3 / 4 : ℝ) * u ^ 2) := by
            have hsum := Real.sum_le_exp_of_nonneg (x := (3 / 4 : ℝ) * u ^ 2) (by positivity) 3
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
              pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
              Nat.factorial_two, Nat.cast_ofNat] at hsum
            linarith
          exact hpoly.trans hexp_ge
        · push Not at hu_1
          by_cases hu_43 : u ≤ 4 / 3
          · let t : ℝ := u - 1
            have ht0 : 0 ≤ t := by dsimp [t]; linarith
            have ht1 : t ≤ 1 := by dsimp [t]; linarith
            have hbt := Real.exp_bound' ht0 ht1 (n := 2) (by decide)
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
              pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
              Nat.factorial_one] at hbt
            have hexp1 : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
            have hexpu : Real.exp u = Real.exp 1 * Real.exp t := by
              rw [← Real.exp_add]
              congr 1
              dsimp [t]
              ring
            have hmul : Real.exp u ≤ 2.72 * (1 + t + 3 / 4 * t ^ 2) := by
              rw [hexpu]
              norm_num at hbt
              exact mul_le_mul hexp1.le (by linarith) (Real.exp_pos t).le (by norm_num)
            have hpoly : Real.exp u - u ≤
                1 + (3 / 4 : ℝ) * (1 + t) ^ 2 + (9 / 32 : ℝ) * (1 + t) ^ 4 := by
              nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
            have hu_eq : u = 1 + t := by dsimp [t]; ring
            have hsum := Real.sum_le_exp_of_nonneg (x := (3 / 4 : ℝ) * u ^ 2) (by positivity) 3
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
              pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
              Nat.factorial_two, Nat.cast_ofNat] at hsum
            rw [← hu_eq] at hpoly
            linarith
          · push Not at hu_43
            have hle : u ≤ (3 / 4 : ℝ) * u ^ 2 := by nlinarith
            exact (sub_le_self (Real.exp u) hu_0.le).trans (Real.exp_le_exp.mpr hle)

/-- Quadratic exponential upper bound `Real.exp u - u ≤ Real.exp (u ^ 2)` for all `u : ℝ`. -/
theorem exp_sub_le_exp_sq (u : ℝ) : Real.exp u - u ≤ Real.exp (u ^ 2) :=
  (exp_sub_le_exp_three_fourth_sq u).trans (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg u]))

/-- Elementary exponential bound `x * (exp (x ^ 2) - 1) ≤ exp (2 * x ^ 2) - 1` for all
`x : ℝ`. -/
theorem mul_exp_sq_sub_one_le (x : ℝ) :
    x * (Real.exp (x ^ 2) - 1) ≤ Real.exp (2 * x ^ 2) - 1 := by
  have hexp_ge : 1 ≤ Real.exp (x ^ 2) := Real.one_le_exp (sq_nonneg x)
  have hexp2_ge : Real.exp (x ^ 2) ≤ Real.exp (2 * x ^ 2) :=
    Real.exp_le_exp.mpr (by linarith [sq_nonneg x])
  by_cases hx0 : x ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hx0 (sub_nonneg.mpr hexp_ge)).trans
      (sub_nonneg.mpr (Real.one_le_exp (by positivity)))
  · push Not at hx0
    by_cases hx1 : x ≤ 1
    · calc
        x * (Real.exp (x ^ 2) - 1) ≤ 1 * (Real.exp (x ^ 2) - 1) :=
          mul_le_mul_of_nonneg_right hx1 (sub_nonneg.mpr hexp_ge)
        _ = Real.exp (x ^ 2) - 1 := one_mul _
        _ ≤ Real.exp (2 * x ^ 2) - 1 := sub_le_sub_right hexp2_ge 1
    · push Not at hx1
      have hx_exp : x ≤ Real.exp (x ^ 2) :=
        (by linarith : x ≤ x + 1).trans
          ((Real.add_one_le_exp x).trans (Real.exp_le_exp.mpr (by nlinarith)))
      have hprod : x * Real.exp (x ^ 2) ≤ Real.exp (2 * x ^ 2) := by
        calc
          x * Real.exp (x ^ 2) ≤ Real.exp (x ^ 2) * Real.exp (x ^ 2) :=
            mul_le_mul_of_nonneg_right hx_exp (Real.exp_pos _).le
          _ = Real.exp (2 * x ^ 2) := by rw [← Real.exp_add]; congr 1; ring
      linarith

/-- Quadratic exponential series tail identity: `Real.exp u - 1 - u = ∑' i, u ^ (i + 2) / (i + 2)!`.
-/
theorem exp_sub_one_sub_eq_tsum (u : ℝ) :
    Real.exp u - 1 - u = ∑' i : ℕ, u ^ (i + 2) / ((i + 2).factorial : ℝ) := by
  have hexp : Real.exp u = ∑' n : ℕ, u ^ n / (n.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hsplit := (Real.summable_pow_div_factorial u).sum_add_tsum_nat_add 2
  rw [← hexp] at hsplit
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at hsplit
  linarith

/-- Taylor series identity matching `lem:helper-taylor`:
`1 + b ^ 2 * x ^ 2 + ∑' i, (a * x + b ^ 2 * x ^ 2) ^ (i + 2) / (i + 2)! =
  Real.exp (a * x + b ^ 2 * x ^ 2) - a * x`. -/
theorem one_add_sq_add_tsum_exp_eq (a b x : ℝ) :
    1 + b ^ 2 * x ^ 2 +
        ∑' i : ℕ, (a * x + b ^ 2 * x ^ 2) ^ (i + 2) / ((i + 2).factorial : ℝ) =
      Real.exp (a * x + b ^ 2 * x ^ 2) - a * x := by
  rw [← exp_sub_one_sub_eq_tsum (a * x + b ^ 2 * x ^ 2)]
  ring

/-- Monotonicity of the degree-`≥ 2` exponential tail under `|u| ≤ v`. -/
theorem exp_sub_one_sub_le_of_abs_le {u v : ℝ} (huv : |u| ≤ v) :
    Real.exp u - 1 - u ≤ Real.exp v - 1 - v := by
  rw [exp_sub_one_sub_eq_tsum u, exp_sub_one_sub_eq_tsum v]
  have hs_u : Summable (fun i : ℕ ↦ u ^ (i + 2) / ((i + 2).factorial : ℝ)) :=
    (summable_nat_add_iff 2).mpr (Real.summable_pow_div_factorial u)
  have hs_v : Summable (fun i : ℕ ↦ v ^ (i + 2) / ((i + 2).factorial : ℝ)) :=
    (summable_nat_add_iff 2).mpr (Real.summable_pow_div_factorial v)
  refine hs_u.tsum_le_tsum (fun i ↦ ?_) hs_v
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have h1 : u ^ (i + 2) ≤ |u| ^ (i + 2) := by
    calc
      u ^ (i + 2) ≤ |u ^ (i + 2)| := le_abs_self _
      _ = |u| ^ (i + 2) := abs_pow u (i + 2)
  exact h1.trans (pow_le_pow_left₀ (abs_nonneg u) huv (i + 2))

end ExpAlgebra

/-! ### Definition 2.1 (`def:subgaussian-random-variable`) and `HasNormSubgaussian` Bridge -/

section SubgaussianDef

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A real-valued random variable `X` is `σ`-sub-Gaussian under `P`
(`def:subgaussian-random-variable` in `preliminaries.tex:33-39`) if `0 < σ` and
`∫ ω, exp (lam ^ 2 * X ω ^ 2) ∂P ≤ exp (lam ^ 2 * σ ^ 2)` for all `|lam| ≤ 1 / σ`. -/
@[expose] def IsSubgaussian (X : Ω → ℝ) (σ : ℝ) (P : Measure Ω) : Prop :=
  0 < σ ∧ ∀ lam : ℝ, |lam| ≤ 1 / σ →
    Integrable (fun ω ↦ Real.exp (lam ^ 2 * X ω ^ 2)) P ∧
      ∫ ω, Real.exp (lam ^ 2 * X ω ^ 2) ∂P ≤ Real.exp (lam ^ 2 * σ ^ 2)

/-- Definitional unfolding of `IsSubgaussian`. -/
theorem isSubgaussian_def (X : Ω → ℝ) (σ : ℝ) (P : Measure Ω) :
    IsSubgaussian X σ P =
      (0 < σ ∧ ∀ lam : ℝ, |lam| ≤ 1 / σ →
        Integrable (fun ω ↦ Real.exp (lam ^ 2 * X ω ^ 2)) P ∧
          ∫ ω, Real.exp (lam ^ 2 * X ω ^ 2) ∂P ≤ Real.exp (lam ^ 2 * σ ^ 2)) :=
  rfl

/-- Logical equivalence characterizing `IsSubgaussian`. -/
@[simp]
theorem isSubgaussian_iff {X : Ω → ℝ} {σ : ℝ} {P : Measure Ω} :
    IsSubgaussian X σ P ↔
      0 < σ ∧ ∀ lam : ℝ, |lam| ≤ 1 / σ →
        Integrable (fun ω ↦ Real.exp (lam ^ 2 * X ω ^ 2)) P ∧
          ∫ ω, Real.exp (lam ^ 2 * X ω ^ 2) ∂P ≤ Real.exp (lam ^ 2 * σ ^ 2) :=
  Iff.rfl

namespace IsSubgaussian

variable {X : Ω → ℝ} {σ : ℝ} {P : Measure Ω}

/-- The sub-Gaussian parameter `σ` is strictly positive. -/
theorem pos (h : IsSubgaussian X σ P) : 0 < σ := h.1

/-- For any `|lam| ≤ 1 / σ`, `exp (lam ^ 2 * X ^ 2)` is `P`-integrable. -/
theorem integrable_exp (h : IsSubgaussian X σ P) {lam : ℝ} (hlam : |lam| ≤ 1 / σ) :
    Integrable (fun ω ↦ Real.exp (lam ^ 2 * X ω ^ 2)) P :=
  (h.2 lam hlam).1

/-- For any `|lam| ≤ 1 / σ`, `∫ exp (lam ^ 2 * X ^ 2) ∂P ≤ exp (lam ^ 2 * σ ^ 2)`. -/
theorem integral_exp_le (h : IsSubgaussian X σ P) {lam : ℝ} (hlam : |lam| ≤ 1 / σ) :
    ∫ ω, Real.exp (lam ^ 2 * X ω ^ 2) ∂P ≤ Real.exp (lam ^ 2 * σ ^ 2) :=
  (h.2 lam hlam).2

/-- A `σ`-sub-Gaussian real variable `X` satisfies `ProbabilityTheory.HasNormSubgaussian X σ P`. -/
theorem hasNormSubgaussian (h : IsSubgaussian X σ P) :
    ProbabilityTheory.HasNormSubgaussian X σ P := by
  have hlam : |(1 / σ : ℝ)| ≤ 1 / σ := by rw [abs_of_pos (one_div_pos.mpr h.pos)]
  have hint := h.integrable_exp hlam
  have hle := h.integral_exp_le hlam
  have hfun : (fun ω ↦ Real.exp (‖X ω‖ ^ 2 / σ ^ 2)) =
      fun ω ↦ Real.exp ((1 / σ) ^ 2 * X ω ^ 2) := by
    ext ω
    rw [Real.norm_eq_abs, sq_abs]
    ring_nf
  have hσ0 : σ ≠ 0 := h.pos.ne'
  refine ⟨h.pos, hfun ▸ hint, ?_⟩
  rw [hfun]
  refine hle.trans_eq ?_
  congr 1
  field_simp

/-- Negating a `σ`-sub-Gaussian variable preserves `σ`-sub-Gaussianity. -/
theorem neg (h : IsSubgaussian X σ P) : IsSubgaussian (-X) σ P := by
  refine ⟨h.pos, fun lam hlam ↦ ?_⟩
  simpa only [Pi.neg_apply, neg_sq] using h.2 lam hlam

/-- `X` is `P`-integrable when `X` is a.e. strongly measurable and `σ`-sub-Gaussian. -/
theorem integrable (h : IsSubgaussian X σ P) (hXm : AEStronglyMeasurable X P) :
    Integrable X P :=
  h.hasNormSubgaussian.integrable hXm

/-- `X ^ 2` is `P`-integrable when `X` is `σ`-sub-Gaussian. -/
theorem integrable_sq (h : IsSubgaussian X σ P) : Integrable (fun ω ↦ X ω ^ 2) P := by
  simpa only [Real.norm_eq_abs, sq_abs] using h.hasNormSubgaussian.integrable_norm_sq

end IsSubgaussian

/-- Under a probability measure, `ProbabilityTheory.HasNormSubgaussian` implies `IsSubgaussian` on
`fun ω ↦ ‖X ω‖`. -/
theorem isSubgaussian_norm_of_hasNormSubgaussian
    {E : Type*} [NormedAddCommGroup E] {X : Ω → E} {σ : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (h : ProbabilityTheory.HasNormSubgaussian X σ P) :
    IsSubgaussian (fun ω ↦ ‖X ω‖) σ P := by
  refine ⟨h.pos, fun lam hlam ↦ ?_⟩
  have hσpos : 0 < σ := h.pos
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσpos
  let p : ℝ := lam ^ 2 * σ ^ 2
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    have hsq : lam ^ 2 ≤ (1 / σ) ^ 2 := by
      rw [← sq_abs lam]
      exact pow_le_pow_left₀ (abs_nonneg _) hlam 2
    calc
      p = lam ^ 2 * σ ^ 2 := rfl
      _ ≤ (1 / σ) ^ 2 * σ ^ 2 := mul_le_mul_of_nonneg_right hsq hσ2.le
      _ = 1 := by field_simp [hσpos.ne']
  have hexp_eq : ∀ ω, Real.exp (lam ^ 2 * ‖X ω‖ ^ 2) =
      (Real.exp (‖X ω‖ ^ 2 / σ ^ 2)) ^ p := by
    intro ω
    rw [← Real.exp_mul]
    congr 1
    dsimp [p]
    field_simp [hσpos.ne']
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp (lam ^ 2 * ‖X ω‖ ^ 2)) P := by
    have hlog : AEMeasurable (fun ω ↦ ‖X ω‖ ^ 2 / σ ^ 2) P := by
      have heq : (fun ω ↦ ‖X ω‖ ^ 2 / σ ^ 2) =
          fun ω ↦ Real.log (Real.exp (‖X ω‖ ^ 2 / σ ^ 2)) := by
        ext ω; rw [Real.log_exp]
      rw [heq]
      exact h.integrable_exp.aemeasurable.log
    exact ((hlog.const_mul (lam ^ 2 * σ ^ 2)).congr (ae_of_all _ fun ω ↦ by
      field_simp [hσpos.ne'])).exp.aestronglyMeasurable
  have hdom : ∀ ω, Real.exp (lam ^ 2 * ‖X ω‖ ^ 2) ≤
      (1 - p) * Real.exp p + p * Real.exp (p - 1) * Real.exp (‖X ω‖ ^ 2 / σ ^ 2) := by
    intro ω
    by_cases hp_zero : p = 0
    · simp [hp_zero, hexp_eq]
    · by_cases hp_one : p = 1
      · simp [hp_one, hexp_eq]
      · have hp0' : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp_zero)
        have hp1' : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp1 hp_one)
        let t : ℝ := Real.exp (‖X ω‖ ^ 2 / σ ^ 2) / Real.exp 1
        have ht0 : 0 ≤ t := div_nonneg (Real.exp_pos _).le (Real.exp_pos 1).le
        have hyoung := Real.geom_mean_le_arith_mean2_weighted hp0'.le hp1'.le ht0 zero_le_one
          (by ring)
        rw [Real.one_rpow, mul_one] at hyoung
        have hmul := mul_le_mul_of_nonneg_left hyoung (Real.rpow_pos_of_pos (Real.exp_pos 1) p).le
        have hpow_lhs : (Real.exp 1) ^ p * t ^ p = Real.exp (lam ^ 2 * ‖X ω‖ ^ 2) := by
          rw [hexp_eq, ← Real.mul_rpow (Real.exp_pos 1).le ht0]
          congr 1
          dsimp [t]
          field_simp [(Real.exp_pos 1).ne']
        have hpow_rhs : (Real.exp 1) ^ p * (p * t + (1 - p)) =
            (1 - p) * Real.exp p + p * Real.exp (p - 1) * Real.exp (‖X ω‖ ^ 2 / σ ^ 2) := by
          have hep : (Real.exp 1) ^ p = Real.exp p := by rw [← Real.exp_mul, one_mul]
          have hepm1 : Real.exp p / Real.exp 1 = Real.exp (p - 1) := (Real.exp_sub p 1).symm
          rw [hep]
          dsimp [t]
          calc
            Real.exp p * (p * (Real.exp (‖X ω‖ ^ 2 / σ ^ 2) / Real.exp 1) + (1 - p))
                = (1 - p) * Real.exp p +
                    p * (Real.exp p / Real.exp 1) * Real.exp (‖X ω‖ ^ 2 / σ ^ 2) := by ring
            _ = (1 - p) * Real.exp p +
                    p * Real.exp (p - 1) * Real.exp (‖X ω‖ ^ 2 / σ ^ 2) := by rw [hepm1]
        linarith
  have hint_rhs : Integrable
      (fun ω ↦ (1 - p) * Real.exp p + p * Real.exp (p - 1) * Real.exp (‖X ω‖ ^ 2 / σ ^ 2)) P :=
    (integrable_const _).add (h.integrable_exp.const_mul _)
  have hint_lhs : Integrable (fun ω ↦ Real.exp (lam ^ 2 * ‖X ω‖ ^ 2)) P := by
    refine hint_rhs.mono' hmeas (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hdom ω
  refine ⟨hint_lhs, ?_⟩
  calc
    ∫ ω, Real.exp (lam ^ 2 * ‖X ω‖ ^ 2) ∂P
        ≤ ∫ ω, ((1 - p) * Real.exp p +
            p * Real.exp (p - 1) * Real.exp (‖X ω‖ ^ 2 / σ ^ 2)) ∂P :=
          integral_mono hint_lhs hint_rhs hdom
    _ = (1 - p) * Real.exp p +
          p * Real.exp (p - 1) * ∫ ω, Real.exp (‖X ω‖ ^ 2 / σ ^ 2) ∂P := by
          rw [integral_add (integrable_const _) (h.integrable_exp.const_mul _),
            integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
            one_mul, integral_const_mul]
    _ ≤ (1 - p) * Real.exp p + p * Real.exp (p - 1) * Real.exp 1 := by
          have hnn : 0 ≤ p * Real.exp (p - 1) := mul_nonneg hp0 (Real.exp_pos _).le
          linarith [mul_le_mul_of_nonneg_left h.integral_exp_le hnn]
    _ = Real.exp p := by
          have he : Real.exp (p - 1) * Real.exp 1 = Real.exp p := by
            rw [← Real.exp_add]; congr 1; ring
          calc
            (1 - p) * Real.exp p + p * Real.exp (p - 1) * Real.exp 1
                = (1 - p) * Real.exp p + p * (Real.exp (p - 1) * Real.exp 1) := by ring
            _ = (1 - p) * Real.exp p + p * Real.exp p := by rw [he]
            _ = Real.exp p := by ring

/-- Equivalence between `IsSubgaussian (fun ω ↦ ‖X ω‖) σ P` and
`ProbabilityTheory.HasNormSubgaussian X σ P` on probability spaces. -/
theorem isSubgaussian_norm_iff_hasNormSubgaussian {E : Type*} [NormedAddCommGroup E]
    {X : Ω → E} {σ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P] :
    IsSubgaussian (fun ω ↦ ‖X ω‖) σ P ↔ ProbabilityTheory.HasNormSubgaussian X σ P := by
  refine ⟨fun h ↦ ?_, fun h ↦ isSubgaussian_norm_of_hasNormSubgaussian h⟩
  have h1 := h.hasNormSubgaussian
  simpa only [ProbabilityTheory.hasNormSubgaussian_iff, norm_norm] using h1

/-- Equivalence between `IsSubgaussian X σ P` and `ProbabilityTheory.HasNormSubgaussian X σ P` for
scalar random variables on probability spaces. -/
theorem isSubgaussian_iff_hasNormSubgaussian {X : Ω → ℝ} {σ : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] :
    IsSubgaussian X σ P ↔ ProbabilityTheory.HasNormSubgaussian X σ P := by
  refine ⟨IsSubgaussian.hasNormSubgaussian, fun h ↦ ?_⟩
  have hn := isSubgaussian_norm_of_hasNormSubgaussian h
  simpa only [isSubgaussian_iff, Real.norm_eq_abs, sq_abs] using hn

/-- Finite union-bound maximal tail bound for sub-Gaussian random vectors: for `T ≥ 1`, `0 < δ`,
if each `‖ξ t‖` (`t ∈ Finset.Icc 1 T`) is `σ`-sub-Gaussian under probability measure `P`, then with
probability at least `1 - δ`, `∀ t ∈ Finset.Icc 1 T, ‖ξ t ω‖ ≤ σ * √(1 + log (T / δ))`. -/
theorem measureReal_max_norm_le_of_isSubgaussian {E : Type*} [NormedAddCommGroup E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → E} {σ δ : ℝ} {T : ℕ}
    (hT : 1 ≤ T) (hδ : 0 < δ)
    (hξ : ∀ t ∈ Finset.Icc 1 T, IsSubgaussian (fun ω ↦ ‖ξ t ω‖) σ P) :
    1 - δ ≤
      P.real {ω | ∀ t ∈ Finset.Icc 1 T, ‖ξ t ω‖ ≤ σ * Real.sqrt (1 + Real.log (T / δ))} := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hσ_pos : 0 < σ := (hξ 1 (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩)).pos
  let thresh : ℝ := σ * Real.sqrt (1 + Real.log (T / δ))
  let bad : ℕ → Set Ω := fun t ↦ {ω | thresh < ‖ξ t ω‖}
  have hbad_le : ∀ t ∈ Finset.Icc 1 T, P.real (bad t) ≤ δ / T := by
    intro t ht
    have hns := isSubgaussian_norm_iff_hasNormSubgaussian.mp (hξ t ht)
    have htail := hns.measureReal_norm_sq_gt_delta_le (δ := δ / T) (div_pos hδ hT_pos)
    refine (measureReal_mono ?_).trans htail
    intro ω hω
    have hthresh_gt : thresh < ‖ξ t ω‖ := hω
    have hlog_eq : Real.log (Real.exp 1 / (δ / T)) = 1 + Real.log (T / δ) := by
      rw [Real.log_div (Real.exp_pos 1).ne' (div_pos hδ hT_pos).ne', Real.log_exp,
        Real.log_div hδ.ne' hT_pos.ne', Real.log_div hT_pos.ne' hδ.ne']
      ring
    rw [hlog_eq]
    by_cases h1 : 0 ≤ 1 + Real.log (T / δ)
    · have hsq : thresh ^ 2 = σ ^ 2 * (1 + Real.log (T / δ)) := by
        dsimp [thresh]
        rw [mul_pow, Real.sq_sqrt h1]
      rw [← hsq]
      have hthresh_nn : 0 ≤ thresh := mul_nonneg hσ_pos.le (Real.sqrt_nonneg _)
      exact sq_lt_sq' (by linarith) hthresh_gt
    · push Not at h1
      have hneg : σ ^ 2 * (1 + Real.log (T / δ)) < 0 :=
        mul_neg_of_pos_of_neg (sq_pos_of_pos hσ_pos) h1
      exact hneg.trans_le (sq_nonneg _)
  have hbad_union : P.real (⋃ t ∈ Finset.Icc 1 T, bad t) ≤ ∑ t ∈ Finset.Icc 1 T, P.real (bad t) :=
    measureReal_biUnion_finset_le (Finset.Icc 1 T) bad
  have hsum_le : ∑ t ∈ Finset.Icc 1 T, P.real (bad t) ≤ δ := by
    calc
      ∑ t ∈ Finset.Icc 1 T, P.real (bad t) ≤ ∑ _t ∈ Finset.Icc 1 T, (δ / T) :=
        Finset.sum_le_sum hbad_le
      _ = (T : ℝ) * (δ / T) := by simp [Nat.card_Icc]
      _ = δ := mul_div_cancel₀ δ hT_pos.ne'
  have hcompl : (⋃ t ∈ Finset.Icc 1 T, bad t)ᶜ =
      {ω | ∀ t ∈ Finset.Icc 1 T, ‖ξ t ω‖ ≤ thresh} := by
    ext ω
    simp [bad]
  have hunion : (1 : ℝ) ≤ P.real (⋃ t ∈ Finset.Icc 1 T, bad t) +
      P.real (⋃ t ∈ Finset.Icc 1 T, bad t)ᶜ := by
    have huniv : P.real Set.univ = 1 := by simp [measureReal_def]
    rw [← huniv, ← Set.union_compl_self (⋃ t ∈ Finset.Icc 1 T, bad t)]
    exact measureReal_union_le _ _
  rw [hcompl] at hunion
  change 1 - δ ≤ P.real {ω | ∀ t ∈ Finset.Icc 1 T, ‖ξ t ω‖ ≤ thresh}
  linarith [hbad_union, hsum_le]

/-- Auxiliary bound: for `T ≥ 1` and `0 < δ ≤ 1 / 2`, `√(1 + log (T / δ)) ≤ 2 * √(log (T / δ))`.
-/
theorem sqrt_one_add_log_le_two_sqrt_log {T : ℕ} {δ : ℝ} (hT : 1 ≤ T) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) :
    Real.sqrt (1 + Real.log (T / δ)) ≤ 2 * Real.sqrt (Real.log (T / δ)) := by
  have hT1 : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT
  have hratio : (2 : ℝ) ≤ T / δ := by
    rw [le_div_iff₀ hδ0]
    nlinarith
  have hlog2 : (1 / 3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog : (1 / 3 : ℝ) ≤ Real.log (T / δ) :=
    hlog2.trans (Real.log_le_log (by norm_num) hratio)
  calc
    Real.sqrt (1 + Real.log (T / δ)) ≤ Real.sqrt (4 * Real.log (T / δ)) :=
      Real.sqrt_le_sqrt (by linarith)
    _ = 2 * Real.sqrt (Real.log (T / δ)) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

end SubgaussianDef

/-! ### Helper Taylor Lemmas (`lem:helper-taylor`, `lem:helper-taylor-vector`) -/

section HelperTaylor

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Lemma `lem:helper-taylor` (sharp `b = 0` case, constant `1`)**: for any `a : ℝ` and any
a.e. strongly measurable `σ`-sub-Gaussian variable `X`, `exp (a * X) - a * X` is `P`-integrable and
its integral is at most `exp (a ^ 2 * σ ^ 2)`. -/
theorem helper_taylor_zero_sharp {X : Ω → ℝ} {σ a : ℝ}
    (hXm : AEStronglyMeasurable X P) (hX : IsSubgaussian X σ P) :
    Integrable (fun ω ↦ Real.exp (a * X ω) - a * X ω) P ∧
      ∫ ω, (Real.exp (a * X ω) - a * X ω) ∂P ≤ Real.exp (a ^ 2 * σ ^ 2) := by
  wlog ha : 0 ≤ a generalizing a X
  · push Not at ha
    have hneg := this (a := -a) (X := -X) hXm.neg hX.neg (by linarith)
    simpa only [Pi.neg_apply, neg_mul_neg, neg_sq] using hneg
  have hσ : 0 < σ := hX.pos
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp (a * X ω) - a * X ω) P :=
    (Real.continuous_exp.comp_aestronglyMeasurable (hXm.const_mul a)).sub (hXm.const_mul a)
  have hnonneg : ∀ ω, 0 ≤ Real.exp (a * X ω) - a * X ω := fun ω ↦ by
    linarith [Real.add_one_le_exp (a * X ω)]
  by_cases ha_small : a * σ ≤ 2 / Real.sqrt 3
  · let lam : ℝ := (Real.sqrt 3 / 2) * a
    have hlam_nn : 0 ≤ lam := by positivity
    have hlam_le : |lam| ≤ 1 / σ := by
      rw [abs_of_nonneg hlam_nn, le_div_iff₀ hσ]
      calc
        ((Real.sqrt 3 / 2) * a) * σ = (Real.sqrt 3 / 2) * (a * σ) := by ring
        _ ≤ (Real.sqrt 3 / 2) * (2 / Real.sqrt 3) := by gcongr
        _ = 1 := by field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
    have hint_dom := hX.integrable_exp hlam_le
    have hlam_sq_val : lam ^ 2 = (3 / 4 : ℝ) * a ^ 2 := by
      dsimp [lam]
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hdom_le : ∀ ω, Real.exp (a * X ω) - a * X ω ≤ Real.exp (lam ^ 2 * X ω ^ 2) := by
      intro ω
      refine (exp_sub_le_exp_three_fourth_sq (a * X ω)).trans_eq ?_
      congr 1
      rw [hlam_sq_val]
      ring
    have hint_lhs : Integrable (fun ω ↦ Real.exp (a * X ω) - a * X ω) P := by
      refine hint_dom.mono' hmeas (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (hnonneg ω)]
      exact hdom_le ω
    refine ⟨hint_lhs, ?_⟩
    calc
      ∫ ω, (Real.exp (a * X ω) - a * X ω) ∂P
          ≤ ∫ ω, Real.exp (lam ^ 2 * X ω ^ 2) ∂P := integral_mono hint_lhs hint_dom hdom_le
      _ ≤ Real.exp (lam ^ 2 * σ ^ 2) := hX.integral_exp_le hlam_le
      _ ≤ Real.exp (a ^ 2 * σ ^ 2) := by
          rw [Real.exp_le_exp, hlam_sq_val]
          linarith [mul_nonneg (sq_nonneg a) (sq_nonneg σ)]
  · push Not at ha_small
    have hlam_le : |(1 / σ : ℝ)| ≤ 1 / σ := by rw [abs_of_pos (one_div_pos.mpr hσ)]
    have hint_base := hX.integrable_exp hlam_le
    have hint_dom :
        Integrable (fun ω ↦ Real.exp ((1 / σ) ^ 2 * X ω ^ 2 + a ^ 2 * σ ^ 2 / 4)) P := by
      have heq : (fun ω ↦ Real.exp ((1 / σ) ^ 2 * X ω ^ 2 + a ^ 2 * σ ^ 2 / 4)) =
          fun ω ↦ Real.exp (a ^ 2 * σ ^ 2 / 4) * Real.exp ((1 / σ) ^ 2 * X ω ^ 2) := by
        ext ω; rw [← Real.exp_add, add_comm]
      rw [heq]
      exact hint_base.const_mul _
    have hdom_le : ∀ ω, Real.exp (a * X ω) - a * X ω ≤
        Real.exp ((1 / σ) ^ 2 * X ω ^ 2 + a ^ 2 * σ ^ 2 / 4) := by
      intro ω
      let v : ℝ := (1 / σ) ^ 2 * X ω ^ 2 + a ^ 2 * σ ^ 2 / 4
      have huv : |a * X ω| ≤ v := by
        rw [abs_mul, abs_of_nonneg ha]
        dsimp [v]
        have hexp : a * |X ω| ≤ X ω ^ 2 / σ ^ 2 + a ^ 2 * σ ^ 2 / 4 := by
          have h1 : (|X ω| / σ) * (a * σ / 2) ≤ (|X ω| / σ) ^ 2 / 2 + (a * σ / 2) ^ 2 / 2 := by
            linarith [sq_nonneg (|X ω| / σ - a * σ / 2)]
          have h2 : (|X ω| / σ) * (a * σ / 2) = a * |X ω| / 2 := by field_simp [hσ.ne']
          have h3 : (|X ω| / σ) ^ 2 = X ω ^ 2 / σ ^ 2 := by rw [div_pow, sq_abs]
          linarith
        have h4 : (1 / σ) ^ 2 * X ω ^ 2 = X ω ^ 2 / σ ^ 2 := by ring
        linarith
      have htail := exp_sub_one_sub_le_of_abs_le huv
      have hv_nn : 0 ≤ v := by dsimp [v]; positivity
      linarith
    have hint_lhs : Integrable (fun ω ↦ Real.exp (a * X ω) - a * X ω) P := by
      refine hint_dom.mono' hmeas (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (hnonneg ω)]
      exact hdom_le ω
    refine ⟨hint_lhs, ?_⟩
    have hcalc : ∫ ω, Real.exp ((1 / σ) ^ 2 * X ω ^ 2 + a ^ 2 * σ ^ 2 / 4) ∂P =
        Real.exp (a ^ 2 * σ ^ 2 / 4) * ∫ ω, Real.exp ((1 / σ) ^ 2 * X ω ^ 2) ∂P := by
      have heq : (fun ω ↦ Real.exp ((1 / σ) ^ 2 * X ω ^ 2 + a ^ 2 * σ ^ 2 / 4)) =
          fun ω ↦ Real.exp (a ^ 2 * σ ^ 2 / 4) * Real.exp ((1 / σ) ^ 2 * X ω ^ 2) := by
        ext ω; rw [← Real.exp_add, add_comm]
      rw [heq, integral_const_mul]
    have hbound1 : ∫ ω, Real.exp ((1 / σ) ^ 2 * X ω ^ 2 + a ^ 2 * σ ^ 2 / 4) ∂P ≤
        Real.exp (1 + a ^ 2 * σ ^ 2 / 4) := by
      rw [hcalc]
      have hint_base_le := hX.integral_exp_le hlam_le
      have h1_eq : (1 / σ) ^ 2 * σ ^ 2 = 1 := by field_simp [hσ.ne']
      rw [h1_eq] at hint_base_le
      calc
        Real.exp (a ^ 2 * σ ^ 2 / 4) * ∫ ω, Real.exp ((1 / σ) ^ 2 * X ω ^ 2) ∂P
            ≤ Real.exp (a ^ 2 * σ ^ 2 / 4) * Real.exp 1 :=
          mul_le_mul_of_nonneg_left hint_base_le (Real.exp_pos _).le
        _ = Real.exp (1 + a ^ 2 * σ ^ 2 / 4) := by rw [← Real.exp_add]; ring_nf
    have h43 : (4 / 3 : ℝ) < a ^ 2 * σ ^ 2 := by
      have hsq : (2 / Real.sqrt 3) ^ 2 < (a * σ) ^ 2 :=
        pow_lt_pow_left₀ ha_small (by positivity) (by decide : 2 ≠ 0)
      have hsq_eq : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      linarith [show (a * σ) ^ 2 = a ^ 2 * σ ^ 2 by ring]
    exact (integral_mono hint_lhs hint_dom hdom_le).trans
      (hbound1.trans (Real.exp_le_exp.mpr (by linarith)))

/-- **Lemma `lem:helper-taylor`** (`appendix.tex:6-16`, `b = 0` case):
`∫ ω, (Real.exp (a * X ω) - a * X ω) ∂P ≤ Real.exp (2 * a ^ 2 * σ ^ 2)`. -/
theorem helper_taylor_zero {X : Ω → ℝ} {σ a : ℝ}
    (hXm : AEStronglyMeasurable X P) (hX : IsSubgaussian X σ P) :
    Integrable (fun ω ↦ Real.exp (a * X ω) - a * X ω) P ∧
      ∫ ω, (Real.exp (a * X ω) - a * X ω) ∂P ≤ Real.exp (2 * a ^ 2 * σ ^ 2) := by
  obtain ⟨hint, hle⟩ := helper_taylor_zero_sharp hXm hX
  refine ⟨hint, hle.trans (Real.exp_le_exp.mpr ?_)⟩
  nlinarith [sq_nonneg a, sq_nonneg σ]

/-- **Lemma `lem:helper-taylor`** (`appendix.tex:6-16`, general `0 ≤ b ≤ 1 / (2 * σ)`):
for any `a ≥ 0`, `0 ≤ b ≤ 1 / (2 * σ)`, and a.e. strongly measurable `σ`-sub-Gaussian variable `X`,
`Real.exp (a * X ω + b ^ 2 * X ω ^ 2) - a * X ω =
  1 + b ^ 2 * X ω ^ 2 + ∑' i : ℕ, (a * X ω + b ^ 2 * X ω ^ 2) ^ (i + 2) / (i + 2)!`
is `P`-integrable with integral at most `Real.exp (3 * (a ^ 2 + b ^ 2) * σ ^ 2)`. -/
theorem helper_taylor {X : Ω → ℝ} {σ a b : ℝ}
    (hXm : AEStronglyMeasurable X P) (hX : IsSubgaussian X σ P) (ha : 0 ≤ a)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / (2 * σ)) :
    Integrable (fun ω ↦ Real.exp (a * X ω + b ^ 2 * X ω ^ 2) - a * X ω) P ∧
      ∫ ω, (Real.exp (a * X ω + b ^ 2 * X ω ^ 2) - a * X ω) ∂P ≤
        Real.exp (3 * (a ^ 2 + b ^ 2) * σ ^ 2) := by
  have hσ : 0 < σ := hX.pos
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp (a * X ω + b ^ 2 * X ω ^ 2) - a * X ω) P :=
    (Real.continuous_exp.comp_aestronglyMeasurable
      ((hXm.const_mul a).add ((hXm.pow 2).const_mul (b ^ 2)))).sub (hXm.const_mul a)
  have hnonneg : ∀ ω, 0 ≤ Real.exp (a * X ω + b ^ 2 * X ω ^ 2) - a * X ω := fun ω ↦ by
    have h1 : Real.exp (a * X ω) ≤ Real.exp (a * X ω + b ^ 2 * X ω ^ 2) :=
      Real.exp_le_exp.mpr (by linarith [mul_nonneg (sq_nonneg b) (sq_nonneg (X ω))])
    linarith [Real.add_one_le_exp (a * X ω)]
  by_cases ha_big : 1 / (2 * σ) ≤ a
  · have hlam_le : |Real.sqrt (1 / (4 * σ ^ 2) + b ^ 2)| ≤ 1 / σ := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_sq (one_div_pos.mpr hσ).le]
      refine Real.sqrt_le_sqrt ?_
      have hb_sq : b ^ 2 ≤ (1 / (2 * σ)) ^ 2 := pow_le_pow_left₀ hb0 hb1 2
      have h14 : (1 / (2 * σ)) ^ 2 = 1 / (4 * σ ^ 2) := by ring
      have h12 : 1 / (4 * σ ^ 2) + 1 / (4 * σ ^ 2) ≤ 1 / σ ^ 2 := by
        have heq : 1 / (4 * σ ^ 2) + 1 / (4 * σ ^ 2) = 1 / (2 * σ ^ 2) := by ring
        rw [heq]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity)
          (by nlinarith [sq_pos_of_pos hσ])
      have hdiv : (1 / σ) ^ 2 = 1 / σ ^ 2 := by ring
      linarith
    have hint_base := hX.integrable_exp hlam_le
    have hlam_sq : (Real.sqrt (1 / (4 * σ ^ 2) + b ^ 2)) ^ 2 = 1 / (4 * σ ^ 2) + b ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hint_dom : Integrable
        (fun ω ↦ Real.exp ((1 / (4 * σ ^ 2) + b ^ 2) * X ω ^ 2 + a ^ 2 * σ ^ 2)) P := by
      have heq : (fun ω ↦ Real.exp ((1 / (4 * σ ^ 2) + b ^ 2) * X ω ^ 2 + a ^ 2 * σ ^ 2)) =
          fun ω ↦ Real.exp (a ^ 2 * σ ^ 2) *
            Real.exp ((Real.sqrt (1 / (4 * σ ^ 2) + b ^ 2)) ^ 2 * X ω ^ 2) := by
        ext ω; rw [hlam_sq, ← Real.exp_add, add_comm]
      rw [heq]
      exact hint_base.const_mul _
    have hdom_le : ∀ ω, Real.exp (a * X ω + b ^ 2 * X ω ^ 2) - a * X ω ≤
        Real.exp ((1 / (4 * σ ^ 2) + b ^ 2) * X ω ^ 2 + a ^ 2 * σ ^ 2) := by
      intro ω
      let v : ℝ := (1 / (4 * σ ^ 2) + b ^ 2) * X ω ^ 2 + a ^ 2 * σ ^ 2
      have huv : |a * X ω + b ^ 2 * X ω ^ 2| ≤ v := by
        have htri : |a * X ω + b ^ 2 * X ω ^ 2| ≤ a * |X ω| + b ^ 2 * X ω ^ 2 := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_of_nonneg ha, abs_of_nonneg (mul_nonneg (sq_nonneg b) (sq_nonneg (X ω)))]
        have hmul : a * |X ω| ≤ X ω ^ 2 / (4 * σ ^ 2) + a ^ 2 * σ ^ 2 := by
          have h1 : (|X ω| / (2 * σ)) * (a * σ) ≤
              (|X ω| / (2 * σ)) ^ 2 / 2 + (a * σ) ^ 2 / 2 := by
            linarith [sq_nonneg (|X ω| / (2 * σ) - a * σ)]
          have h2 : (|X ω| / (2 * σ)) * (a * σ) = a * |X ω| / 2 := by field_simp [hσ.ne']
          have h3 : (|X ω| / (2 * σ)) ^ 2 = X ω ^ 2 / (4 * σ ^ 2) := by
            rw [div_pow, sq_abs]; ring
          linarith
        dsimp [v]
        have heq1 :
            (1 / (4 * σ ^ 2) + b ^ 2) * X ω ^ 2 = X ω ^ 2 / (4 * σ ^ 2) + b ^ 2 * X ω ^ 2 := by
          ring
        linarith
      have htail := exp_sub_one_sub_le_of_abs_le huv
      have hv_nn : 0 ≤ v := by dsimp [v]; positivity
      have hsub1 : (1 / (4 * σ ^ 2)) * X ω ^ 2 + a ^ 2 * σ ^ 2 = v - b ^ 2 * X ω ^ 2 := by
        dsimp [v]; ring
      have hge0 : 0 ≤ (1 / (4 * σ ^ 2)) * X ω ^ 2 + a ^ 2 * σ ^ 2 := by positivity
      linarith
    have hint_lhs : Integrable (fun ω ↦ Real.exp (a * X ω + b ^ 2 * X ω ^ 2) - a * X ω) P := by
      refine hint_dom.mono' hmeas (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (hnonneg ω)]
      exact hdom_le ω
    refine ⟨hint_lhs, ?_⟩
    have hcalc : ∫ ω, Real.exp ((1 / (4 * σ ^ 2) + b ^ 2) * X ω ^ 2 + a ^ 2 * σ ^ 2) ∂P =
        Real.exp (a ^ 2 * σ ^ 2) *
          ∫ ω, Real.exp ((Real.sqrt (1 / (4 * σ ^ 2) + b ^ 2)) ^ 2 * X ω ^ 2) ∂P := by
      have heq : (fun ω ↦ Real.exp ((1 / (4 * σ ^ 2) + b ^ 2) * X ω ^ 2 + a ^ 2 * σ ^ 2)) =
          fun ω ↦ Real.exp (a ^ 2 * σ ^ 2) *
            Real.exp ((Real.sqrt (1 / (4 * σ ^ 2) + b ^ 2)) ^ 2 * X ω ^ 2) := by
        ext ω; rw [hlam_sq, ← Real.exp_add, add_comm]
      rw [heq, integral_const_mul]
    have hbound1 := hX.integral_exp_le hlam_le
    rw [hlam_sq] at hbound1
    have hcalc' : ∫ ω, Real.exp ((1 / (4 * σ ^ 2) + b ^ 2) * X ω ^ 2 + a ^ 2 * σ ^ 2) ∂P ≤
        Real.exp (a ^ 2 * σ ^ 2) * Real.exp ((1 / (4 * σ ^ 2) + b ^ 2) * σ ^ 2) := by
      rw [hcalc, hlam_sq]
      exact mul_le_mul_of_nonneg_left hbound1 (Real.exp_pos _).le
    have ha_sq : (1 / 4 : ℝ) ≤ a ^ 2 * σ ^ 2 := by
      have h1 : (1 / (2 * σ)) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by positivity) ha_big 2
      have h2 : (1 / (2 * σ)) ^ 2 * σ ^ 2 = 1 / 4 := by field_simp [hσ.ne']; ring
      nlinarith [sq_nonneg σ]
    have hexp_bound : Real.exp (a ^ 2 * σ ^ 2) * Real.exp ((1 / (4 * σ ^ 2) + b ^ 2) * σ ^ 2) ≤
        Real.exp (3 * (a ^ 2 + b ^ 2) * σ ^ 2) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have h1 : (1 / (4 * σ ^ 2) + b ^ 2) * σ ^ 2 = 1 / 4 + b ^ 2 * σ ^ 2 := by
        field_simp [hσ.ne']
      linarith [mul_nonneg (sq_nonneg a) (sq_nonneg σ), mul_nonneg (sq_nonneg b) (sq_nonneg σ)]
    exact (integral_mono hint_lhs hint_dom hdom_le).trans (hcalc'.trans hexp_bound)
  · push Not at ha_big
    let c : ℝ := max a b
    have hc0 : 0 ≤ c := le_max_of_le_left ha
    have hc_sq : c ^ 2 ≤ a ^ 2 + b ^ 2 := by
      rcases le_total a b with hab | hba
      · simp only [c, max_eq_right hab]; linarith [sq_nonneg a]
      · simp only [c, max_eq_left hba]; linarith [sq_nonneg b]
    have hlam_le : |Real.sqrt (a ^ 2 + b ^ 2 + 2 * c ^ 2)| ≤ 1 / σ := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_sq (one_div_pos.mpr hσ).le]
      refine Real.sqrt_le_sqrt ?_
      have hsum4 : a ^ 2 + b ^ 2 + 2 * c ^ 2 ≤ 4 * c ^ 2 := by
        have hac : a ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ ha (le_max_left a b) 2
        have hbc : b ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hb0 (le_max_right a b) 2
        linarith
      have hc4 : 4 * c ^ 2 ≤ 4 * (1 / (2 * σ)) ^ 2 := by
        have hc1 : c ≤ 1 / (2 * σ) := max_le ha_big.le hb1
        gcongr
      have h4eq : 4 * (1 / (2 * σ)) ^ 2 = (1 / σ) ^ 2 := by field_simp [hσ.ne']; ring
      linarith
    have hlam_sq : (Real.sqrt (a ^ 2 + b ^ 2 + 2 * c ^ 2)) ^ 2 = a ^ 2 + b ^ 2 + 2 * c ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hint_dom := hX.integrable_exp hlam_le
    simp_rw [hlam_sq] at hint_dom
    have hdom_le : ∀ ω, Real.exp (a * X ω + b ^ 2 * X ω ^ 2) - a * X ω ≤
        Real.exp ((a ^ 2 + b ^ 2 + 2 * c ^ 2) * X ω ^ 2) := by
      intro ω
      have hsplit : Real.exp (a * X ω + b ^ 2 * X ω ^ 2) - a * X ω =
          (Real.exp (a * X ω) - a * X ω) * Real.exp (b ^ 2 * X ω ^ 2) +
            a * X ω * (Real.exp (b ^ 2 * X ω ^ 2) - 1) := by
        rw [Real.exp_add]; ring
      have hterm1 : (Real.exp (a * X ω) - a * X ω) * Real.exp (b ^ 2 * X ω ^ 2) ≤
          Real.exp ((a ^ 2 + b ^ 2) * X ω ^ 2) := by
        calc
          (Real.exp (a * X ω) - a * X ω) * Real.exp (b ^ 2 * X ω ^ 2)
              ≤ Real.exp ((a * X ω) ^ 2) * Real.exp (b ^ 2 * X ω ^ 2) :=
                mul_le_mul_of_nonneg_right (exp_sub_le_exp_sq _) (Real.exp_pos _).le
          _ = Real.exp ((a ^ 2 + b ^ 2) * X ω ^ 2) := by rw [← Real.exp_add]; ring_nf
      have hterm2 : a * X ω * (Real.exp (b ^ 2 * X ω ^ 2) - 1) ≤
          Real.exp (2 * c ^ 2 * X ω ^ 2) - 1 := by
        have hexp_b_nn : 0 ≤ Real.exp (b ^ 2 * X ω ^ 2) - 1 :=
          sub_nonneg.mpr (Real.one_le_exp (by positivity))
        have hax : a * X ω ≤ c * |X ω| := by
          calc
            a * X ω ≤ a * |X ω| := mul_le_mul_of_nonneg_left (le_abs_self _) ha
            _ ≤ c * |X ω| := mul_le_mul_of_nonneg_right (le_max_left a b) (abs_nonneg _)
        have hbc_exp : Real.exp (b ^ 2 * X ω ^ 2) - 1 ≤ Real.exp ((c * |X ω|) ^ 2) - 1 := by
          refine sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1
          rw [mul_pow, sq_abs]
          gcongr
          exact le_max_right a b
        have hmul1 : a * X ω * (Real.exp (b ^ 2 * X ω ^ 2) - 1) ≤
            (c * |X ω|) * (Real.exp ((c * |X ω|) ^ 2) - 1) := by
          calc
            a * X ω * (Real.exp (b ^ 2 * X ω ^ 2) - 1)
                ≤ (c * |X ω|) * (Real.exp (b ^ 2 * X ω ^ 2) - 1) :=
                  mul_le_mul_of_nonneg_right hax hexp_b_nn
            _ ≤ (c * |X ω|) * (Real.exp ((c * |X ω|) ^ 2) - 1) :=
                  mul_le_mul_of_nonneg_left hbc_exp (mul_nonneg hc0 (abs_nonneg _))
        have hmul2 := mul_exp_sq_sub_one_le (c * |X ω|)
        have hpow2 : 2 * (c * |X ω|) ^ 2 = 2 * c ^ 2 * X ω ^ 2 := by
          rw [mul_pow, sq_abs]; ring
        exact hmul1.trans (hmul2.trans_eq (by rw [hpow2]))
      have hprod_sum : Real.exp ((a ^ 2 + b ^ 2) * X ω ^ 2) +
          (Real.exp (2 * c ^ 2 * X ω ^ 2) - 1) ≤
          Real.exp ((a ^ 2 + b ^ 2 + 2 * c ^ 2) * X ω ^ 2) := by
        have h1 : 0 ≤ Real.exp ((a ^ 2 + b ^ 2) * X ω ^ 2) - 1 :=
          sub_nonneg.mpr (Real.one_le_exp (by positivity))
        have h2 : 0 ≤ Real.exp (2 * c ^ 2 * X ω ^ 2) - 1 :=
          sub_nonneg.mpr (Real.one_le_exp (by positivity))
        have hmul_nn := mul_nonneg h1 h2
        have hexp_sum : Real.exp ((a ^ 2 + b ^ 2) * X ω ^ 2) * Real.exp (2 * c ^ 2 * X ω ^ 2) =
            Real.exp ((a ^ 2 + b ^ 2 + 2 * c ^ 2) * X ω ^ 2) := by
          rw [← Real.exp_add]; ring_nf
        linarith
      linarith
    have hint_lhs : Integrable (fun ω ↦ Real.exp (a * X ω + b ^ 2 * X ω ^ 2) - a * X ω) P := by
      refine hint_dom.mono' hmeas (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (hnonneg ω)]
      exact hdom_le ω
    refine ⟨hint_lhs, ?_⟩
    have hbound1 := hX.integral_exp_le hlam_le
    rw [hlam_sq] at hbound1
    have hexp_bound : Real.exp ((a ^ 2 + b ^ 2 + 2 * c ^ 2) * σ ^ 2) ≤
        Real.exp (3 * (a ^ 2 + b ^ 2) * σ ^ 2) := by
      rw [Real.exp_le_exp]
      nlinarith [sq_nonneg σ]
    exact (integral_mono hint_lhs hint_dom hdom_le).trans (hbound1.trans hexp_bound)

private lemma helper_taylor_envelope_zero_sharp
    {Z Y : Ω → ℝ} {σ A : ℝ} (hYm : AEStronglyMeasurable Y P) (hYint : Integrable Y P)
    (hYmean : ∫ ω, Y ω ∂P = 0) (hZm : AEStronglyMeasurable Z P) (hZ : IsSubgaussian Z σ P)
    (hYA : ∀ ω, |Y ω| ≤ A * Z ω) :
    Integrable (fun ω ↦ Real.exp (Y ω)) P ∧
      ∫ ω, Real.exp (Y ω) ∂P ≤ Real.exp (A ^ 2 * σ ^ 2) := by
  have hscalar := helper_taylor_zero_sharp hZm hZ (a := A)
  have hdom : ∀ ω, Real.exp (Y ω) - Y ω ≤ Real.exp (A * Z ω) - A * Z ω := by
    intro ω
    have htail := exp_sub_one_sub_le_of_abs_le (hYA ω)
    linarith
  have hsub_meas : AEStronglyMeasurable (fun ω ↦ Real.exp (Y ω) - Y ω) P :=
    (Real.continuous_exp.comp_aestronglyMeasurable hYm).sub hYm
  have hsub_int : Integrable (fun ω ↦ Real.exp (Y ω) - Y ω) P := by
    refine hscalar.1.mono' hsub_meas (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by linarith [Real.add_one_le_exp (Y ω)])]
    exact hdom ω
  have hexp_int : Integrable (fun ω ↦ Real.exp (Y ω)) P := by
    have heq : (fun ω ↦ Real.exp (Y ω)) = fun ω ↦ (Real.exp (Y ω) - Y ω) + Y ω := by
      ext ω; ring
    rw [heq]
    exact hsub_int.add hYint
  refine ⟨hexp_int, ?_⟩
  calc
    ∫ ω, Real.exp (Y ω) ∂P = ∫ ω, (Real.exp (Y ω) - Y ω) ∂P + ∫ ω, Y ω ∂P := by
        rw [← integral_add hsub_int hYint]
        congr 1; ext ω; ring
    _ = ∫ ω, (Real.exp (Y ω) - Y ω) ∂P := by rw [hYmean, add_zero]
    _ ≤ ∫ ω, (Real.exp (A * Z ω) - A * Z ω) ∂P := integral_mono hsub_int hscalar.1 hdom
    _ ≤ Real.exp (A ^ 2 * σ ^ 2) := hscalar.2

private lemma helper_taylor_envelope
    {Z Y : Ω → ℝ} {σ b A : ℝ} (hYm : AEStronglyMeasurable Y P) (hYint : Integrable Y P)
    (hYmean : ∫ ω, Y ω ∂P = 0) (hZm : AEStronglyMeasurable Z P) (hZ : IsSubgaussian Z σ P)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / (2 * σ)) (hA : 0 ≤ A) (hYA : ∀ ω, |Y ω| ≤ A * Z ω) :
    Integrable (fun ω ↦ Real.exp (Y ω + b ^ 2 * Z ω ^ 2)) P ∧
      ∫ ω, Real.exp (Y ω + b ^ 2 * Z ω ^ 2) ∂P ≤ Real.exp (3 * (A ^ 2 + b ^ 2) * σ ^ 2) := by
  have hscalar := helper_taylor hZm hZ hA hb0 hb1
  have hdom : ∀ ω, Real.exp (Y ω + b ^ 2 * Z ω ^ 2) - Y ω ≤
      Real.exp (A * Z ω + b ^ 2 * Z ω ^ 2) - A * Z ω := by
    intro ω
    have huv : |Y ω + b ^ 2 * Z ω ^ 2| ≤ A * Z ω + b ^ 2 * Z ω ^ 2 := by
      calc
        |Y ω + b ^ 2 * Z ω ^ 2| ≤ |Y ω| + |b ^ 2 * Z ω ^ 2| := abs_add_le _ _
        _ = |Y ω| + b ^ 2 * Z ω ^ 2 := by
            rw [abs_of_nonneg (mul_nonneg (sq_nonneg b) (sq_nonneg (Z ω)))]
        _ ≤ A * Z ω + b ^ 2 * Z ω ^ 2 := by linarith [hYA ω]
    have htail := exp_sub_one_sub_le_of_abs_le huv
    linarith
  have hsub_meas : AEStronglyMeasurable
      (fun ω ↦ Real.exp (Y ω + b ^ 2 * Z ω ^ 2) - Y ω) P :=
    (Real.continuous_exp.comp_aestronglyMeasurable
      (hYm.add ((hZm.pow 2).const_mul (b ^ 2)))).sub hYm
  have hsub_int : Integrable (fun ω ↦ Real.exp (Y ω + b ^ 2 * Z ω ^ 2) - Y ω) P := by
    refine hscalar.1.mono' hsub_meas (ae_of_all _ fun ω ↦ ?_)
    have h1 : Y ω + 1 ≤ Real.exp (Y ω) := Real.add_one_le_exp (Y ω)
    have h2 : Real.exp (Y ω) ≤ Real.exp (Y ω + b ^ 2 * Z ω ^ 2) :=
      Real.exp_le_exp.mpr (by linarith [mul_nonneg (sq_nonneg b) (sq_nonneg (Z ω))])
    rw [Real.norm_of_nonneg (by linarith)]
    exact hdom ω
  have hexp_int : Integrable (fun ω ↦ Real.exp (Y ω + b ^ 2 * Z ω ^ 2)) P := by
    have heq : (fun ω ↦ Real.exp (Y ω + b ^ 2 * Z ω ^ 2)) =
        fun ω ↦ (Real.exp (Y ω + b ^ 2 * Z ω ^ 2) - Y ω) + Y ω := by
      ext ω; ring
    rw [heq]
    exact hsub_int.add hYint
  refine ⟨hexp_int, ?_⟩
  calc
    ∫ ω, Real.exp (Y ω + b ^ 2 * Z ω ^ 2) ∂P
        = ∫ ω, (Real.exp (Y ω + b ^ 2 * Z ω ^ 2) - Y ω) ∂P + ∫ ω, Y ω ∂P := by
          rw [← integral_add hsub_int hYint]
          congr 1; ext ω; ring
    _ = ∫ ω, (Real.exp (Y ω + b ^ 2 * Z ω ^ 2) - Y ω) ∂P := by rw [hYmean, add_zero]
    _ ≤ ∫ ω, (Real.exp (A * Z ω + b ^ 2 * Z ω ^ 2) - A * Z ω) ∂P :=
          integral_mono hsub_int hscalar.1 hdom
    _ ≤ Real.exp (3 * (A ^ 2 + b ^ 2) * σ ^ 2) := hscalar.2

/-- **Lemma `lem:helper-taylor-vector` (`preliminaries.tex:43-54`, sharp `b = 0` dual form)**:
for `X : Ω → StrongDual ℝ E` with `∫ ω, X ω ∂P = 0` and `IsSubgaussian (‖X ·‖) σ P`,
for any `a : E`, `exp ((X ·) a)` is `P`-integrable and
`∫ ω, exp ((X ω) a) ∂P ≤ exp (‖a‖ ^ 2 * σ ^ 2)`. -/
theorem helper_taylor_vector_dual_zero_sharp [IsProbabilityMeasure P]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Ω → StrongDual ℝ E} {σ : ℝ} (hXm : AEStronglyMeasurable X P)
    (hXmean : ∫ ω, X ω ∂P = 0) (hX : IsSubgaussian (fun ω ↦ ‖X ω‖) σ P) (a : E) :
    Integrable (fun ω ↦ Real.exp ((X ω) a)) P ∧
      ∫ ω, Real.exp ((X ω) a) ∂P ≤ Real.exp (‖a‖ ^ 2 * σ ^ 2) := by
  have hX_int : Integrable X P :=
    (isSubgaussian_norm_iff_hasNormSubgaussian.mp hX).integrable hXm
  have hYm : AEStronglyMeasurable (fun ω ↦ (X ω) a) P :=
    (ContinuousLinearMap.apply ℝ ℝ a).continuous.comp_aestronglyMeasurable hXm
  have hY_int : Integrable (fun ω ↦ (X ω) a) P :=
    (ContinuousLinearMap.apply ℝ ℝ a).integrable_comp hX_int
  have hY_mean : ∫ ω, (X ω) a ∂P = 0 := by
    rw [← ContinuousLinearMap.integral_apply hX_int a, hXmean, zero_apply]
  exact helper_taylor_envelope_zero_sharp hYm hY_int hY_mean hXm.norm hX
    fun ω ↦ (Real.norm_eq_abs _ ▸ (X ω).le_opNorm a).trans_eq (mul_comm _ _)

/-- **Lemma `lem:helper-taylor-vector`** (`preliminaries.tex:43-54`, dual `b = 0` literal form):
`∫ ω, Real.exp ((X ω) a) ∂P ≤ Real.exp (2 * ‖a‖ ^ 2 * σ ^ 2)`. -/
theorem helper_taylor_vector_dual_zero [IsProbabilityMeasure P]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Ω → StrongDual ℝ E} {σ : ℝ} (hXm : AEStronglyMeasurable X P)
    (hXmean : ∫ ω, X ω ∂P = 0) (hX : IsSubgaussian (fun ω ↦ ‖X ω‖) σ P) (a : E) :
    Integrable (fun ω ↦ Real.exp ((X ω) a)) P ∧
      ∫ ω, Real.exp ((X ω) a) ∂P ≤ Real.exp (2 * ‖a‖ ^ 2 * σ ^ 2) := by
  obtain ⟨hint, hle⟩ := helper_taylor_vector_dual_zero_sharp hXm hXmean hX a
  refine ⟨hint, hle.trans (Real.exp_le_exp.mpr ?_)⟩
  nlinarith [sq_nonneg ‖a‖, sq_nonneg σ]

/-- **Lemma `lem:helper-taylor-vector`** (`preliminaries.tex:43-54`, general `0 ≤ b ≤ 1 / (2 * σ)`,
dual form): `∫ ω, exp ((X ω) a + b ^ 2 * ‖X ω‖ ^ 2) ∂P ≤ exp (3 * (‖a‖ ^ 2 + b ^ 2) * σ ^ 2)`. -/
theorem helper_taylor_vector_dual [IsProbabilityMeasure P]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Ω → StrongDual ℝ E} {σ b : ℝ} (hXm : AEStronglyMeasurable X P)
    (hXmean : ∫ ω, X ω ∂P = 0) (hX : IsSubgaussian (fun ω ↦ ‖X ω‖) σ P)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / (2 * σ)) (a : E) :
    Integrable (fun ω ↦ Real.exp ((X ω) a + b ^ 2 * ‖X ω‖ ^ 2)) P ∧
      ∫ ω, Real.exp ((X ω) a + b ^ 2 * ‖X ω‖ ^ 2) ∂P ≤
        Real.exp (3 * (‖a‖ ^ 2 + b ^ 2) * σ ^ 2) := by
  have hX_int : Integrable X P :=
    (isSubgaussian_norm_iff_hasNormSubgaussian.mp hX).integrable hXm
  have hYm : AEStronglyMeasurable (fun ω ↦ (X ω) a) P :=
    (ContinuousLinearMap.apply ℝ ℝ a).continuous.comp_aestronglyMeasurable hXm
  have hY_int : Integrable (fun ω ↦ (X ω) a) P :=
    (ContinuousLinearMap.apply ℝ ℝ a).integrable_comp hX_int
  have hY_mean : ∫ ω, (X ω) a ∂P = 0 := by
    rw [← ContinuousLinearMap.integral_apply hX_int a, hXmean, zero_apply]
  exact helper_taylor_envelope hYm hY_int hY_mean hXm.norm hX hb0 hb1 (norm_nonneg a)
    fun ω ↦ (Real.norm_eq_abs _ ▸ (X ω).le_opNorm a).trans_eq (mul_comm _ _)

/-- **Lemma `lem:helper-taylor-vector` (`preliminaries.tex:43-54`, sharp `b = 0` inner-product
form)**: for `X : Ω → H` in a real inner product space with `∫ ω, X ω ∂P = 0` and
`IsSubgaussian (‖X ·‖) σ P`, `∫ ω, exp ⟪a, X ω⟫_ℝ ∂P ≤ exp (‖a‖ ^ 2 * σ ^ 2)`. -/
theorem helper_taylor_vector_inner_zero_sharp [IsProbabilityMeasure P]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {X : Ω → H} {σ : ℝ} (hXm : AEStronglyMeasurable X P)
    (hXmean : ∫ ω, X ω ∂P = 0) (hX : IsSubgaussian (fun ω ↦ ‖X ω‖) σ P) (a : H) :
    Integrable (fun ω ↦ Real.exp ⟪a, X ω⟫_ℝ) P ∧
      ∫ ω, Real.exp ⟪a, X ω⟫_ℝ ∂P ≤ Real.exp (‖a‖ ^ 2 * σ ^ 2) := by
  have hX_int : Integrable X P :=
    (isSubgaussian_norm_iff_hasNormSubgaussian.mp hX).integrable hXm
  have hYm : AEStronglyMeasurable (fun ω ↦ ⟪a, X ω⟫_ℝ) P :=
    (innerSL ℝ a).continuous.comp_aestronglyMeasurable hXm
  have hY_int : Integrable (fun ω ↦ ⟪a, X ω⟫_ℝ) P := (innerSL ℝ a).integrable_comp hX_int
  have hY_mean : ∫ ω, ⟪a, X ω⟫_ℝ ∂P = 0 := by
    change ∫ ω, (innerSL ℝ a) (X ω) ∂P = 0
    rw [(innerSL ℝ a).integral_comp_comm hX_int, hXmean, map_zero]
  exact helper_taylor_envelope_zero_sharp hYm hY_int hY_mean hXm.norm hX
    fun ω ↦ abs_real_inner_le_norm a (X ω)

/-- **Lemma `lem:helper-taylor-vector` (`preliminaries.tex:43-54`, literal `b = 0` inner-product
form)**: `∫ ω, exp ⟪a, X ω⟫_ℝ ∂P ≤ exp (2 * ‖a‖ ^ 2 * σ ^ 2)`. -/
theorem helper_taylor_vector_inner_zero [IsProbabilityMeasure P]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {X : Ω → H} {σ : ℝ} (hXm : AEStronglyMeasurable X P)
    (hXmean : ∫ ω, X ω ∂P = 0) (hX : IsSubgaussian (fun ω ↦ ‖X ω‖) σ P) (a : H) :
    Integrable (fun ω ↦ Real.exp ⟪a, X ω⟫_ℝ) P ∧
      ∫ ω, Real.exp ⟪a, X ω⟫_ℝ ∂P ≤ Real.exp (2 * ‖a‖ ^ 2 * σ ^ 2) := by
  obtain ⟨hint, hle⟩ := helper_taylor_vector_inner_zero_sharp hXm hXmean hX a
  refine ⟨hint, hle.trans (Real.exp_le_exp.mpr ?_)⟩
  nlinarith [sq_nonneg ‖a‖, sq_nonneg σ]

/-- **Lemma `lem:helper-taylor-vector` (`preliminaries.tex:43-54`, general `0 ≤ b ≤ 1 / (2 * σ)`,
inner-product form)**: `∫ ω, exp (⟪a, X ω⟫_ℝ + b ^ 2 * ‖X ω‖ ^ 2) ∂P ≤
exp (3 * (‖a‖ ^ 2 + b ^ 2) * σ ^ 2)`. -/
theorem helper_taylor_vector_inner [IsProbabilityMeasure P]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {X : Ω → H} {σ b : ℝ} (hXm : AEStronglyMeasurable X P)
    (hXmean : ∫ ω, X ω ∂P = 0) (hX : IsSubgaussian (fun ω ↦ ‖X ω‖) σ P)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / (2 * σ)) (a : H) :
    Integrable (fun ω ↦ Real.exp (⟪a, X ω⟫_ℝ + b ^ 2 * ‖X ω‖ ^ 2)) P ∧
      ∫ ω, Real.exp (⟪a, X ω⟫_ℝ + b ^ 2 * ‖X ω‖ ^ 2) ∂P ≤
        Real.exp (3 * (‖a‖ ^ 2 + b ^ 2) * σ ^ 2) := by
  have hX_int : Integrable X P :=
    (isSubgaussian_norm_iff_hasNormSubgaussian.mp hX).integrable hXm
  have hYm : AEStronglyMeasurable (fun ω ↦ ⟪a, X ω⟫_ℝ) P :=
    (innerSL ℝ a).continuous.comp_aestronglyMeasurable hXm
  have hY_int : Integrable (fun ω ↦ ⟪a, X ω⟫_ℝ) P := (innerSL ℝ a).integrable_comp hX_int
  have hY_mean : ∫ ω, ⟪a, X ω⟫_ℝ ∂P = 0 := by
    change ∫ ω, (innerSL ℝ a) (X ω) ∂P = 0
    rw [(innerSL ℝ a).integral_comp_comm hX_int, hXmean, map_zero]
  exact helper_taylor_envelope hYm hY_int hY_mean hXm.norm hX hb0 hb1 (norm_nonneg a)
    fun ω ↦ abs_real_inner_le_norm a (X ω)

end HelperTaylor

end Papers.arxiv_2302_14843
