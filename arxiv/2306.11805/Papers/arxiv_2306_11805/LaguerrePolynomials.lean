module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Medvedev, "Closed-form
   expressions for the pure time delay in terms of the input and output Laguerre spectra",
   arXiv:2306.11805, https://arxiv.org/abs/2306.11805. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Laguerre Polynomials for Continuous and Discrete Pure Time Delays

This module formalizes the Laguerre polynomial families appearing in `arXiv:2306.11805` on top
of the canonical generalized Laguerre polynomials `Polynomial.genLaguerre` from
`PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre`:

1. **Continuous-time delay polynomials** `laguerreNegOne m ξ = L_m(-ξ; -1)`: explicit sum
   representations (`\eqref{eq:assoc_Laguerre}`), low-degree formulas, strict positivity on
   `(0, ∞)` for `1 ≤ m`, three-term recurrence (`\eqref{eq:three-term-cont}`), and the
   repaired `(0, ∞)` weighted orthogonality and `1 / n` squared-norm relation
   (Proposition `\label{pr:polynomials}`, `\eqref{eq:orth}`), together with explicit
   counterexamples documenting the sign, normalization, and `n = 0` boundary discrepancies in
   `\eqref{eq:orth}`.
2. **Discrete-time delay polynomials** `discDelayPoly τ m ξ = L_m^{(τ)}(ξ)`: explicit binomial
   definition and three-term recurrence (`\eqref{eq:three-term}`).

## Main declarations

* `Papers.«arxiv-2306.11805».assocLaguerreEval`,
  `Papers.«arxiv-2306.11805».assocLaguerreEval_eq_sum`: associated Laguerre polynomials
  `L_m(ξ; α)`.
* `Papers.«arxiv-2306.11805».laguerreNegOnePoly`,
  `Papers.«arxiv-2306.11805».laguerreNegOne`,
  `Papers.«arxiv-2306.11805».laguerreNegOne_pos`,
  `Papers.«arxiv-2306.11805».laguerreNegOne_ne_zero`,
  `Papers.«arxiv-2306.11805».laguerreNegOne_succ`: continuous-delay Laguerre polynomials
  `L_m(ξ) = L_m(-ξ; -1)` and their three-term recurrence.
* `Papers.«arxiv-2306.11805».integral_laguerreNegOne_neg_orthog`: repaired orthogonality and
  `1 / n` squared norm of `x ↦ L_n(-x)` on `(0, ∞)` with weight `e^{-x} / x` for `1 ≤ n, m`.
* `Papers.«arxiv-2306.11805».integral_laguerreNegOne_pos_one_two`,
  `Papers.«arxiv-2306.11805».integral_laguerreNegOne_neg_three`,
  `Papers.«arxiv-2306.11805».not_integrableOn_laguerreNegOne_zero`: counterexamples to the unedited
  `\eqref{eq:orth}` statement.
* `Papers.«arxiv-2306.11805».discDelayPoly`,
  `Papers.«arxiv-2306.11805».discDelayPoly_three_term`: discrete-time delay polynomials
  `L_m^{(τ)}(ξ)` and their three-term recurrence.

## Source correspondence

* Section 3, Equation `\eqref{eq:assoc_Laguerre}`
  (`closed_delay.tex`, lines 171--176): `assocLaguerreEval`,
  `assocLaguerreEval_eq_sum`, `laguerreNegOne`.
* Section 3, discrete delay polynomials (`closed_delay.tex`, lines 193--197): `discDelayPoly`.
* Section 4, Equations `\eqref{eq:three-term-cont}` and `\eqref{eq:three-term}`
  (`closed_delay.tex`, lines 355--371): `laguerreNegOne_succ`, `discDelayPoly_three_term`.
* Appendix B, Proposition `\label{pr:polynomials}`, Equation `\eqref{eq:orth}`
  (`closed_delay.tex`, lines 566--574): `integral_laguerreNegOne_neg_orthog` and
  counterexamples.
-/

@[expose] public section

namespace Papers.arxiv_2306_11805

open Finset MeasureTheory Polynomial Set
open scoped Nat

/-! ### 1. Associated Laguerre Polynomials and `L_m(ξ) = L_m(-ξ; -1)` -/

/-- Evaluation of the associated Laguerre polynomial `L_m(ξ; α)` (`\eqref{eq:assoc_Laguerre}`),
defined via `Polynomial.genLaguerre ℝ α m`. -/
noncomputable def assocLaguerreEval (α ξ : ℝ) (m : ℕ) : ℝ :=
  (Polynomial.genLaguerre ℝ α m).eval ξ

/-- Definitional expansion of `assocLaguerreEval`. -/
theorem assocLaguerreEval_def (α ξ : ℝ) (m : ℕ) :
    assocLaguerreEval α ξ m = (Polynomial.genLaguerre ℝ α m).eval ξ :=
  rfl

/-- Explicit binomial-factorial sum representation `\eqref{eq:assoc_Laguerre}` for
`assocLaguerreEval α ξ m`. -/
theorem assocLaguerreEval_eq_sum (α ξ : ℝ) (m : ℕ) :
    assocLaguerreEval α ξ m =
      ∑ n ∈ range (m + 1), (1 / (n ! : ℝ)) * Ring.choose (α + (m : ℝ)) (m - n) * (-ξ) ^ n := by
  rw [assocLaguerreEval_def, Polynomial.genLaguerre_def, eval_finsetSum]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, neg_pow]
  ring

/-- Polynomial `L_m(X) = L_m(-X; -1) ∈ ℝ[X]` used in the continuous-time Laguerre delay
representation. -/
noncomputable def laguerreNegOnePoly (m : ℕ) : ℝ[X] :=
  (Polynomial.genLaguerre ℝ (-1 : ℝ) m).comp (-X)

/-- Evaluation `L_m(ξ) = L_m(-ξ; -1)` (`closed_delay.tex:175`). -/
noncomputable def laguerreNegOne (m : ℕ) (ξ : ℝ) : ℝ :=
  (Polynomial.genLaguerre ℝ (-1 : ℝ) m).eval (-ξ)

/-- Definitional expansion of `laguerreNegOne`. -/
theorem laguerreNegOne_def (m : ℕ) (ξ : ℝ) :
    laguerreNegOne m ξ = (Polynomial.genLaguerre ℝ (-1 : ℝ) m).eval (-ξ) :=
  rfl

/-- Compatibility between `laguerreNegOne` and `laguerreNegOnePoly`. -/
theorem laguerreNegOne_eq_eval_poly (m : ℕ) (ξ : ℝ) :
    laguerreNegOne m ξ = (laguerreNegOnePoly m).eval ξ := by
  simp [laguerreNegOne_def, laguerreNegOnePoly, eval_comp]

/-- Explicit expansion of `laguerreNegOne m ξ` as a polynomial in `+ξ` with non-negative
coefficients. -/
theorem laguerreNegOne_eq_sum (m : ℕ) (ξ : ℝ) :
    laguerreNegOne m ξ =
      ∑ n ∈ range (m + 1), (1 / (n ! : ℝ)) * Ring.choose ((m : ℝ) - 1) (m - n) * ξ ^ n := by
  have h1 : laguerreNegOne m ξ = assocLaguerreEval (-1) (-ξ) m := rfl
  rw [h1, assocLaguerreEval_eq_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  have harg : (-1 : ℝ) + (m : ℝ) = (m : ℝ) - 1 := by ring
  rw [harg, neg_neg]

/-- For `1 ≤ m`, `laguerreNegOne m ξ` sums over `n ∈ Finset.Icc 1 m` with natural binomial
coefficients `((m - 1).choose (m - n) : ℝ) / n !`. -/
theorem laguerreNegOne_eq_sum_Icc {m : ℕ} (hm : 1 ≤ m) (ξ : ℝ) :
    laguerreNegOne m ξ =
      ∑ n ∈ Finset.Icc 1 m, (1 / (n ! : ℝ)) * (((m - 1).choose (m - n) : ℕ) : ℝ) * ξ ^ n := by
  rw [laguerreNegOne_eq_sum]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [sum_range_succ']
  have h0 : Ring.choose (((k + 1 : ℕ) : ℝ) - 1) (k + 1 - 0) = 0 := by
    have hcast : (((k + 1 : ℕ) : ℝ) - 1) = ((k : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, Ring.choose_natCast]
    simp
  rw [h0, mul_zero, zero_mul, add_zero]
  have hIcc : Finset.Icc 1 (k + 1) = (range (k + 1)).image (· + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hx1, hxk⟩
      exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨a, ha, rfl⟩
      omega
  rw [hIcc, sum_image (fun a _ b _ h ↦ Nat.succ.inj h)]
  refine sum_congr rfl fun n _ ↦ ?_
  have hcast : (((k + 1 : ℕ) : ℝ) - 1) = ((k : ℕ) : ℝ) := by push_cast; ring
  have hsub : k + 1 - 1 = k := rfl
  rw [hcast, hsub, Ring.choose_natCast]

/-- `L_0(ξ) = 1` (`closed_delay.tex:186`). -/
@[simp]
theorem laguerreNegOne_zero (ξ : ℝ) : laguerreNegOne 0 ξ = 1 := by
  simp [laguerreNegOne_def]

/-- `L_1(ξ) = ξ`. -/
@[simp]
theorem laguerreNegOne_one (ξ : ℝ) : laguerreNegOne 1 ξ = ξ := by
  rw [laguerreNegOne_def, Polynomial.genLaguerre_one]
  simp

/-- `L_2(ξ) = ξ + (1 / 2) * ξ ^ 2`. -/
theorem laguerreNegOne_two (ξ : ℝ) : laguerreNegOne 2 ξ = ξ + (1 / 2 : ℝ) * ξ ^ 2 := by
  rw [laguerreNegOne_eq_sum_Icc (by omega : 1 ≤ 2)]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, sum_pair (by decide : (1 : ℕ) ≠ 2)]
  norm_num

/-- `L_3(ξ) = ξ + ξ ^ 2 + (1 / 6) * ξ ^ 3`. -/
theorem laguerreNegOne_three (ξ : ℝ) :
    laguerreNegOne 3 ξ = ξ + ξ ^ 2 + (1 / 6 : ℝ) * ξ ^ 3 := by
  rw [laguerreNegOne_eq_sum_Icc (by omega : 1 ≤ 3)]
  have hIcc : Finset.Icc 1 3 = insert 1 {2, 3} := by decide
  rw [hIcc, sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    sum_pair (by decide : (2 : ℕ) ≠ 3)]
  norm_num
  ring

/-- Strict positivity `0 < L_m(ξ)` for all `1 ≤ m` and `0 < ξ`. -/
theorem laguerreNegOne_pos {m : ℕ} (hm : 1 ≤ m) {ξ : ℝ} (hξ : 0 < ξ) :
    0 < laguerreNegOne m ξ := by
  rw [laguerreNegOne_eq_sum_Icc hm ξ]
  have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨le_rfl, hm⟩
  refine sum_pos' (fun n _ ↦ ?_) ⟨1, h1_mem, ?_⟩
  · positivity
  · simp [hξ]

/-- Non-vanishing `L_m(ξ) ≠ 0` for all `1 ≤ m` and `0 < ξ`. -/
theorem laguerreNegOne_ne_zero {m : ℕ} (hm : 1 ≤ m) {ξ : ℝ} (hξ : 0 < ξ) :
    laguerreNegOne m ξ ≠ 0 :=
  (laguerreNegOne_pos hm hξ).ne'

/-- Three-term recurrence `\eqref{eq:three-term-cont}` for `L_m(κ)`:
`L_{m+1}(κ) = (1 / (m + 1)) * (κ + 2 * m) * L_m(κ) - ((m - 1) / (m + 1)) * L_{m-1}(κ)`
for all `1 ≤ m` and `κ : ℝ`. -/
theorem laguerreNegOne_succ {m : ℕ} (hm : 1 ≤ m) (κ : ℝ) :
    laguerreNegOne (m + 1) κ =
      (1 / ((m : ℝ) + 1)) * (κ + 2 * (m : ℝ)) * laguerreNegOne m κ -
        (((m : ℝ) - 1) / ((m : ℝ) + 1)) * laguerreNegOne (m - 1) κ := by
  have hrec := congrArg (eval (-κ)) (Polynomial.genLaguerre_mul_succ_of_one_le ℝ (-1 : ℝ) hm)
  simp only [eval_mul, eval_sub, eval_C, eval_X] at hrec
  change ((m : ℝ) + 1) * laguerreNegOne (m + 1) κ =
      (2 * (m : ℝ) + -1 + 1 - -κ) * laguerreNegOne m κ -
        ((m : ℝ) + -1) * laguerreNegOne (m - 1) κ at hrec
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  calc
    laguerreNegOne (m + 1) κ
      = (((m : ℝ) + 1) * laguerreNegOne (m + 1) κ) / ((m : ℝ) + 1) := by
          field_simp [hm1]
    _ = ((2 * (m : ℝ) + -1 + 1 - -κ) * laguerreNegOne m κ -
          ((m : ℝ) + -1) * laguerreNegOne (m - 1) κ) / ((m : ℝ) + 1) := by
          rw [hrec]
    _ = (1 / ((m : ℝ) + 1)) * (κ + 2 * (m : ℝ)) * laguerreNegOne m κ -
          (((m : ℝ) - 1) / ((m : ℝ) + 1)) * laguerreNegOne (m - 1) κ := by
          field_simp [hm1]
          ring

/-! ### 2. Repaired Weighted Orthogonality on `(0, ∞)` (`\label{pr:polynomials}`) -/

private lemma nat_choose_succ_eq_mul_div (n j : ℕ) (hj : j ≤ n) :
    (((n + 1).choose (n - j) : ℕ) : ℝ) * ((j : ℝ) + 1) =
      ((n : ℝ) + 1) * ((n.choose (n - j) : ℕ) : ℝ) := by
  have hsub : n + 1 - (n - j) = j + 1 := by omega
  have hnat : (n + 1).choose (n - j) * (j + 1) = (n + 1) * n.choose (n - j) := by
    have ha := Nat.choose_succ_right_eq (n + 1) (n - j)
    have hb := Nat.add_one_mul_choose_eq n (n - j)
    rw [hsub, mul_comm ((n + 1).choose (n - j))] at ha
    linarith
  exact_mod_cast hnat

/-- Bridge identity `L_{n+1}(X; -1) = (-1 / (n + 1)) * X * L_n^{(1)}(X)`. -/
theorem genLaguerre_neg_one_succ_eq (n : ℕ) :
    Polynomial.genLaguerre ℝ (-1 : ℝ) (n + 1) =
      C (-1 / ((n : ℝ) + 1)) * (X * Polynomial.genLaguerre ℝ (1 : ℝ) n) := by
  ext k
  rw [Polynomial.coeff_genLaguerre, coeff_C_mul]
  cases k with
  | zero =>
    simp [Ring.choose_natCast]
  | succ j =>
    rw [coeff_X_mul, Polynomial.coeff_genLaguerre]
    by_cases hjn : j ≤ n
    · have hj1n1 : j + 1 ≤ n + 1 := by omega
      rw [ite_eq_left hj1n1, ite_eq_left hjn]
      have hc1 : (-1 : ℝ) + ((n + 1 : ℕ) : ℝ) = ((n : ℕ) : ℝ) := by push_cast; ring
      have hc2 : (1 : ℝ) + (n : ℝ) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
      have hsub : n + 1 - (j + 1) = n - j := by omega
      rw [hc1, hc2, hsub, Ring.choose_natCast, Ring.choose_natCast, Nat.factorial_succ]
      push_cast
      have hch := nat_choose_succ_eq_mul_div n j hjn
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
      have hjf : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      rw [pow_succ]
      field_simp [hn1, hj1, hjf]
      linear_combination hch
    · have hj1n1 : ¬ (j + 1 ≤ n + 1) := by omega
      rw [ite_eq_right hj1n1, ite_eq_right hjn, mul_zero]

/-- **Repaired Proposition `\label{pr:polynomials}` (`\eqref{eq:orth}`)**: for all `1 ≤ n` and
`1 ≤ m`, the polynomials `x ↦ L_n(-x)` are orthogonal on `(0, ∞)` against `e^{-x} / x` with
squared norm `1 / n`. -/
theorem integral_laguerreNegOne_neg_orthog {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∫ x in Ioi (0 : ℝ),
      (Real.exp (-x) / x) * laguerreNegOne n (-x) * laguerreNegOne m (-x) =
      if n = m then 1 / (n : ℝ) else 0 := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hcongr :
      EqOn (fun x : ℝ ↦ (Real.exp (-x) / x) * laguerreNegOne (a + 1) (-x) *
          laguerreNegOne (b + 1) (-x))
        (fun x : ℝ ↦ (1 / (((a : ℝ) + 1) * ((b : ℝ) + 1))) *
          ((Polynomial.genLaguerre ℝ (1 : ℝ) a).eval x *
            (Polynomial.genLaguerre ℝ (1 : ℝ) b).eval x * (x ^ (1 : ℝ) * Real.exp (-x))))
        (Ioi 0) := by
    intro x hx
    dsimp only
    have hx0 : x ≠ 0 := ne_of_gt hx
    have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
    have hb1 : (b : ℝ) + 1 ≠ 0 := by positivity
    have hLa : laguerreNegOne (a + 1) (-x) =
        (-1 / ((a : ℝ) + 1)) * (x * (Polynomial.genLaguerre ℝ (1 : ℝ) a).eval x) := by
      simp [laguerreNegOne_def, genLaguerre_neg_one_succ_eq]
    have hLb : laguerreNegOne (b + 1) (-x) =
        (-1 / ((b : ℝ) + 1)) * (x * (Polynomial.genLaguerre ℝ (1 : ℝ) b).eval x) := by
      simp [laguerreNegOne_def, genLaguerre_neg_one_succ_eq]
    rw [hLa, hLb, Real.rpow_one]
    field_simp [hx0, ha1, hb1]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    Polynomial.integral_genLaguerre_mul (by norm_num : (-1 : ℝ) < 1) a b]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    have harg : (1 : ℝ) + (a : ℝ) + 1 = ((a + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [harg, Real.Gamma_nat_eq_factorial, Nat.factorial_succ]
    push_cast
    have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
    have haf : (a ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    field_simp [ha1, haf]
  · simp [hab]

/-- **Errata counterexample 1 (`\eqref{eq:orth}` sign)**: with un-negated `L_n(x)`, the `(0, ∞)`
integral at `n = 1, m = 2` equals `2 ≠ 0`. -/
theorem integral_laguerreNegOne_pos_one_two :
    ∫ x in Ioi (0 : ℝ),
      (Real.exp (-x) / x) * laguerreNegOne 1 x * laguerreNegOne 2 x = 2 := by
  let f00 : ℝ → ℝ := fun x ↦ (2 : ℝ) * ((Polynomial.genLaguerre ℝ (1 : ℝ) 0).eval x *
    (Polynomial.genLaguerre ℝ (1 : ℝ) 0).eval x * (x ^ (1 : ℝ) * Real.exp (-x)))
  let f01 : ℝ → ℝ := fun x ↦ (-(1 / 2 : ℝ)) * ((Polynomial.genLaguerre ℝ (1 : ℝ) 0).eval x *
    (Polynomial.genLaguerre ℝ (1 : ℝ) 1).eval x * (x ^ (1 : ℝ) * Real.exp (-x)))
  have hcongr :
      EqOn (fun x : ℝ ↦ (Real.exp (-x) / x) * laguerreNegOne 1 x * laguerreNegOne 2 x)
        (fun x : ℝ ↦ f00 x + f01 x) (Ioi 0) := by
    intro x hx
    simp only [f00, f01]
    have hx0 : x ≠ 0 := ne_of_gt hx
    rw [laguerreNegOne_one, laguerreNegOne_two, Polynomial.genLaguerre_zero,
      Polynomial.genLaguerre_one, eval_one, eval_sub, eval_C, eval_X, Real.rpow_one]
    field_simp [hx0]
    ring
  have hInt00 : IntegrableOn f00 (Ioi 0) :=
    ((Polynomial.integrableOn_poly_mul_laguerreWeight (by norm_num : (-1 : ℝ) < 1)
      (Polynomial.genLaguerre ℝ 1 0 * Polynomial.genLaguerre ℝ 1 0)).congr_fun
      (fun x _ ↦ by simp) measurableSet_Ioi).const_mul _
  have hInt01 : IntegrableOn f01 (Ioi 0) :=
    ((Polynomial.integrableOn_poly_mul_laguerreWeight (by norm_num : (-1 : ℝ) < 1)
      (Polynomial.genLaguerre ℝ 1 0 * Polynomial.genLaguerre ℝ 1 1)).congr_fun
      (fun x _ ↦ by simp) measurableSet_Ioi).const_mul _
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_add hInt00 hInt01]
  simp only [f00, f01, integral_const_mul,
    Polynomial.integral_genLaguerre_mul (by norm_num : (-1 : ℝ) < 1) 0 0,
    Polynomial.integral_genLaguerre_mul (by norm_num : (-1 : ℝ) < 1) 0 1]
  have hg2 : Real.Gamma ((1 : ℝ) + (0 : ℕ) + 1) = 1 := by
    have harg : (1 : ℝ) + (0 : ℕ) + 1 = ((1 : ℕ) : ℝ) + 1 := by norm_num
    rw [harg, Real.Gamma_nat_eq_factorial]
    norm_num
  simp only [↓reduceIte, zero_ne_one, Nat.factorial_zero, Nat.cast_one]
  rw [hg2]
  norm_num

/-- **Errata counterexample 2 (`\eqref{eq:orth}` diagonal norm)**: at `n = m = 3`, the squared
norm of `L_3(-x)` is `1 / 3` rather than `1 / 3! = 1 / 6`. -/
theorem integral_laguerreNegOne_neg_three :
    ∫ x in Ioi (0 : ℝ),
      (Real.exp (-x) / x) * laguerreNegOne 3 (-x) * laguerreNegOne 3 (-x) = 1 / 3 := by
  rw [integral_laguerreNegOne_neg_orthog (by omega : 1 ≤ 3) (by omega : 1 ≤ 3)]
  norm_num

/-- **Errata counterexample 3 (`\eqref{eq:orth}` `n = m = 0` divergence)**: for `n = m = 0`,
`L_0(-x) = 1` and `x ↦ e^{-x} / x` is not integrable on `(0, ∞)`. -/
theorem not_integrableOn_laguerreNegOne_zero :
    ¬ IntegrableOn
      (fun x : ℝ ↦ (Real.exp (-x) / x) * laguerreNegOne 0 (-x) * laguerreNegOne 0 (-x))
      (Ioi 0) := by
  intro hint
  have hsub : IntegrableOn
      (fun x : ℝ ↦ (Real.exp (-x) / x) * laguerreNegOne 0 (-x) * laguerreNegOne 0 (-x))
      (Ioc 0 1) :=
    hint.mono_set Ioc_subset_Ioi_self
  have hdom : IntegrableOn (fun x : ℝ ↦ Real.exp (-1) * x⁻¹) (Ioc 0 1) := by
    refine hsub.mono'
      (ContinuousOn.aestronglyMeasurable
        (continuousOn_const.mul (continuousOn_id.inv₀ fun x hx ↦ ne_of_gt hx.1))
        measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [laguerreNegOne_zero, mul_one, mul_one, div_eq_mul_inv,
      Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr hx.1.le))]
    have hexp : Real.exp (-1) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith [hx.2])
    exact mul_le_mul_of_nonneg_right hexp (inv_nonneg.mpr hx.1.le)
  have hinv : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioc 0 1) :=
    IntegrableOn.congr_fun (hdom.const_mul (Real.exp 1))
      (fun x _ ↦ by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul])
      measurableSet_Ioc
  have hbound : ∀ a : ℝ, 0 < a → a ≤ 1 → -Real.log a ≤ ∫ x in Ioc 0 1, x⁻¹ := by
    intro a ha0 ha1
    have hlog : ∫ x in a..1, x⁻¹ = -Real.log a := by
      rw [integral_inv_of_pos ha0 zero_lt_one, one_div, Real.log_inv]
    rw [intervalIntegral.integral_of_le ha1] at hlog
    rw [← hlog]
    exact setIntegral_mono_set hinv
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ inv_nonneg.mpr hx.1.le)
      (ae_of_all _ (Ioc_subset_Ioc_left ha0.le : Ioc a 1 ⊆ Ioc 0 1))
  set M : ℝ := ∫ x in Ioc 0 1, x⁻¹
  set a : ℝ := min 1 (Real.exp (-M) / 2)
  have ha0 : 0 < a := lt_min zero_lt_one (half_pos (Real.exp_pos _))
  have ha1 : a ≤ 1 := min_le_left _ _
  have hle : -Real.log a ≤ M := hbound a ha0 ha1
  have hexp_le : Real.exp (-M) ≤ a := by
    calc
      Real.exp (-M) ≤ Real.exp (Real.log a) := Real.exp_le_exp.mpr (by linarith)
      _ = a := Real.exp_log ha0
  have ha_le : a ≤ Real.exp (-M) / 2 := min_le_right _ _
  have hexp_pos : 0 < Real.exp (-M) := Real.exp_pos _
  linarith

/-! ### 3. Discrete-Time Delay Polynomials `L_m^{(τ)}(ξ)` (`\eqref{eq:three-term}`) -/

/-- Discrete-time delay polynomial `L_m^{(τ)}(ξ)` (`closed_delay.tex:195`):
`(-ξ)^{m - τ} ∑_{n=0}^{τ-1} \binom{m+n}{n} \binom{m-1}{τ-n-1} (-ξ^2)^n`. -/
noncomputable def discDelayPoly (τ m : ℕ) (ξ : ℝ) : ℝ :=
  (-ξ) ^ ((m : ℤ) - (τ : ℤ)) *
    ∑ n ∈ range τ, (((m + n).choose n : ℕ) : ℝ) * (((m - 1).choose (τ - n - 1) : ℕ) : ℝ) *
      (-ξ ^ 2) ^ n

/-- Definitional expansion of `discDelayPoly`. -/
theorem discDelayPoly_def (τ m : ℕ) (ξ : ℝ) :
    discDelayPoly τ m ξ =
      (-ξ) ^ ((m : ℤ) - (τ : ℤ)) *
        ∑ n ∈ range τ, (((m + n).choose n : ℕ) : ℝ) * (((m - 1).choose (τ - n - 1) : ℕ) : ℝ) *
          (-ξ ^ 2) ^ n :=
  rfl

/-- At `τ = 0`, `discDelayPoly 0 m ξ = 0`. -/
@[simp]
theorem discDelayPoly_zero_delay (m : ℕ) (ξ : ℝ) : discDelayPoly 0 m ξ = 0 := by
  simp [discDelayPoly_def]

/-- Explicit value `L_1^{(τ)}(ξ) = τ * ξ^{τ - 1}` for `1 ≤ τ` and `ξ ≠ 0`. -/
theorem discDelayPoly_one {τ : ℕ} (hτ : 1 ≤ τ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    discDelayPoly τ 1 ξ = (τ : ℝ) * ξ ^ (τ - 1) := by
  rw [discDelayPoly_def, sum_eq_single (τ - 1)]
  · have hsub : τ - (τ - 1) - 1 = 0 := by omega
    rw [hsub, Nat.sub_self, Nat.choose_zero_right]
    simp only [Nat.cast_one, mul_one]
    have h1τ : 1 + (τ - 1) = τ := by omega
    have hch : τ.choose (τ - 1) = τ := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : τ ≠ 0)
      simp
    rw [h1τ, hch]
    have hexp : (1 : ℤ) - (τ : ℤ) = -((τ - 1 : ℕ) : ℤ) := by omega
    rw [hexp, zpow_neg, zpow_natCast, neg_pow, neg_pow (ξ ^ 2)]
    simp only [← mul_assoc]
    have hpow2 : (ξ ^ 2) ^ (τ - 1) = ξ ^ (τ - 1) * ξ ^ (τ - 1) := by
      rw [← pow_mul, two_mul, pow_add]
    have hpow_ne : ξ ^ (τ - 1) ≠ 0 := pow_ne_zero _ hξ
    have hsign : (-1 : ℝ) ^ (τ - 1) * (-1 : ℝ) ^ (τ - 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    rw [hpow2]
    calc
      ((-1 : ℝ) ^ (τ - 1) * ξ ^ (τ - 1))⁻¹ * (τ : ℝ) * (-1 : ℝ) ^ (τ - 1) *
          (ξ ^ (τ - 1) * ξ ^ (τ - 1))
        = (τ : ℝ) * ((-1 : ℝ) ^ (τ - 1) * (-1 : ℝ) ^ (τ - 1)) *
            ((ξ ^ (τ - 1))⁻¹ * ξ ^ (τ - 1)) * ξ ^ (τ - 1) := by
          rw [mul_inv, ← inv_pow, inv_neg, inv_one]
          ring
      _ = (τ : ℝ) * ξ ^ (τ - 1) := by
          rw [hsign, inv_mul_cancel₀ hpow_ne]
          ring
  · intro n hn hne
    have hnτ : n < τ := mem_range.mp hn
    have hpos : 1 ≤ τ - n - 1 := by omega
    rw [Nat.sub_self, Nat.choose_eq_zero_of_lt hpos]
    simp
  · intro hnot
    exact absurd (mem_range.mpr (by omega : τ - 1 < τ)) hnot

private noncomputable def discDelayCoeff (τ k n : ℕ) : ℝ :=
  if n < τ then (((k + n).choose n : ℕ) : ℝ) * (((k - 1).choose (τ - n - 1) : ℕ) : ℝ) else 0

private lemma choose_left_succ_mul (m n : ℕ) :
    (((m + 1 + n).choose n : ℕ) : ℝ) * ((m : ℝ) + 1) =
      ((m : ℝ) + (n : ℝ) + 1) * (((m + n).choose n : ℕ) : ℝ) := by
  have hnat : (m + 1 + n).choose n * (m + 1) = (m + n + 1) * (m + n).choose n := by
    have ha := Nat.choose_succ_right_eq (m + 1 + n) n
    have hb := Nat.add_one_mul_choose_eq (m + n) n
    have h1 : m + 1 + n - n = m + 1 := by omega
    have h2 : m + n + 1 = m + 1 + n := by omega
    rw [h1, mul_comm ((m + 1 + n).choose n)] at ha
    rw [h2] at hb
    linarith
  exact_mod_cast hnat

private lemma choose_right_succ_mul (m n : ℕ) :
    (((m + n).choose (n + 1) : ℕ) : ℝ) * ((n : ℝ) + 1) =
      (m : ℝ) * (((m + n).choose n : ℕ) : ℝ) := by
  have hnat : (m + n).choose (n + 1) * (n + 1) = m * (m + n).choose n := by
    have h := Nat.choose_succ_right_eq (m + n) n
    have h1 : m + n - n = m := by omega
    rw [h1, mul_comm ((m + n).choose n)] at h
    exact h
  exact_mod_cast hnat

private lemma choose_both_succ_mul (m n : ℕ) :
    (((m + n + 1).choose (n + 1) : ℕ) : ℝ) * ((n : ℝ) + 1) =
      ((m : ℝ) + (n : ℝ) + 1) * (((m + n).choose n : ℕ) : ℝ) := by
  have hnat : (m + n + 1).choose (n + 1) * (n + 1) = (m + n + 1) * (m + n).choose n :=
    (Nat.add_one_mul_choose_eq (m + n) n).symm
  exact_mod_cast hnat

private lemma choose_sub_one_mul_r {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    (((m - 1).choose r : ℕ) : ℝ) * (r : ℝ) =
      ((m : ℝ) - (r : ℝ)) * (((m - 1).choose (r - 1) : ℕ) : ℝ) := by
  by_cases hrm : r ≤ m
  · have hnat : (m - 1).choose r * r = (m - r) * (m - 1).choose (r - 1) := by
      have h := Nat.choose_succ_right_eq (m - 1) (r - 1)
      have h1 : r - 1 + 1 = r := by omega
      have h2 : m - 1 - (r - 1) = m - r := by omega
      rw [h1, h2, mul_comm ((m - 1).choose (r - 1))] at h
      exact h
    have hcast : (((m - 1).choose r * r : ℕ) : ℝ) =
        (((m - r) * (m - 1).choose (r - 1) : ℕ) : ℝ) := congrArg Nat.cast hnat
    push_cast [hm, hrm] at hcast
    exact hcast
  · have hlt1 : m - 1 < r := by omega
    have hlt2 : m - 1 < r - 1 := by omega
    rw [Nat.choose_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt hlt2]
    simp

private lemma choose_succ_mul_r (m : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ((m.choose r : ℕ) : ℝ) * (r : ℝ) =
      (m : ℝ) * (((m - 1).choose (r - 1) : ℕ) : ℝ) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [Nat.choose_eq_zero_of_lt hr]
    simp
  · have hnat : m.choose r * r = m * (m - 1).choose (r - 1) := by
      have h := Nat.add_one_mul_choose_eq (m - 1) (r - 1)
      have h1 : m - 1 + 1 = m := by omega
      have h2 : r - 1 + 1 = r := by omega
      rw [h1, h2] at h
      exact h.symm
    exact_mod_cast hnat

private lemma choose_sub_two_mul_sub_one {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    ((m : ℝ) - 1) * (((m - 2).choose (r - 1) : ℕ) : ℝ) =
      ((m : ℝ) - (r : ℝ)) * (((m - 1).choose (r - 1) : ℕ) : ℝ) := by
  rcases eq_or_ne m 1 with rfl | hm1
  · rcases eq_or_ne r 1 with rfl | hr1
    · simp
    · rw [Nat.choose_eq_zero_of_lt (by omega : 0 < r - 1)]
      simp
  · have hm2 : 2 ≤ m := by omega
    by_cases hrm : r ≤ m
    · have hnat : (m - 1) * (m - 2).choose (r - 1) = (m - r) * (m - 1).choose (r - 1) := by
        have ha := Nat.choose_succ_right_eq (m - 1) (r - 1)
        have hb := Nat.add_one_mul_choose_eq (m - 2) (r - 1)
        have h1 : m - 2 + 1 = m - 1 := by omega
        have h2 : m - 1 - (r - 1) = m - r := by omega
        rw [h2, mul_comm ((m - 1).choose (r - 1))] at ha
        rw [h1] at hb
        linarith
      have hcast : (((m - 1) * (m - 2).choose (r - 1) : ℕ) : ℝ) =
          (((m - r) * (m - 1).choose (r - 1) : ℕ) : ℝ) := congrArg Nat.cast hnat
      push_cast [hm, hrm] at hcast
      exact hcast
    · have hlt1 : m - 2 < r - 1 := by omega
      have hlt2 : m - 1 < r - 1 := by omega
      rw [Nat.choose_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt hlt2]
      simp

private lemma discDelayCoeff_rec {m : ℕ} (hm : 1 ≤ m) (τ n : ℕ) :
    ((m : ℝ) + 1) * discDelayCoeff τ (m + 1) n -
      ((m : ℝ) - 1) * discDelayCoeff τ (m - 1) (n + 1) -
      ((m : ℝ) + (τ : ℝ)) * discDelayCoeff τ m n +
      ((m : ℝ) - (τ : ℝ)) * discDelayCoeff τ m (n + 1) = 0 := by
  by_cases hnτ : n < τ
  · by_cases hn1τ : n + 1 < τ
    · simp only [discDelayCoeff, hnτ, hn1τ, ↓reduceIte, Nat.add_sub_cancel]
      set r : ℕ := τ - n - 1
      have hr : 1 ≤ r := by omega
      have hr_sub : τ - (n + 1) - 1 = r - 1 := by omega
      have hm_sub : m - 1 - 1 = m - 2 := by omega
      have hidx2 : m - 1 + (n + 1) = m + n := by omega
      have hidx3 : m + (n + 1) = m + n + 1 := by omega
      rw [hr_sub, hm_sub, hidx2, hidx3]
      set A : ℝ := (((m + n).choose n : ℕ) : ℝ)
      set B : ℝ := (((m - 1).choose (r - 1) : ℕ) : ℝ)
      have h1 : (((m + 1 + n).choose n : ℕ) : ℝ) * ((m : ℝ) + 1) =
          ((m : ℝ) + (n : ℝ) + 1) * A := choose_left_succ_mul m n
      have h2 : (((m + n).choose (n + 1) : ℕ) : ℝ) * ((n : ℝ) + 1) =
          (m : ℝ) * A := choose_right_succ_mul m n
      have h3 : (((m + n + 1).choose (n + 1) : ℕ) : ℝ) * ((n : ℝ) + 1) =
          ((m : ℝ) + (n : ℝ) + 1) * A := choose_both_succ_mul m n
      have h4 : (((m - 1).choose r : ℕ) : ℝ) * (r : ℝ) = ((m : ℝ) - (r : ℝ)) * B :=
        choose_sub_one_mul_r hm hr
      have h5 : ((m.choose r : ℕ) : ℝ) * (r : ℝ) = (m : ℝ) * B :=
        choose_succ_mul_r m hr
      have h6 : ((m : ℝ) - 1) * (((m - 2).choose (r - 1) : ℕ) : ℝ) = ((m : ℝ) - (r : ℝ)) * B :=
        choose_sub_two_mul_sub_one hm hr
      have hr_ne : (r : ℝ) ≠ 0 := by positivity
      have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
      have hτ_eq : (τ : ℝ) = (r : ℝ) + (n : ℝ) + 1 := by
        have hnat : τ = r + n + 1 := by omega
        exact_mod_cast hnat
      rw [hτ_eq]
      have hmul : (r : ℝ) * ((n : ℝ) + 1) *
          (((m : ℝ) + 1) * ((((m + 1 + n).choose n : ℕ) : ℝ) * ((m.choose r : ℕ) : ℝ)) -
            ((m : ℝ) - 1) * ((((m + n).choose (n + 1) : ℕ) : ℝ) *
              (((m - 2).choose (r - 1) : ℕ) : ℝ)) -
            ((m : ℝ) + ((r : ℝ) + (n : ℝ) + 1)) * (A * (((m - 1).choose r : ℕ) : ℝ)) +
            ((m : ℝ) - ((r : ℝ) + (n : ℝ) + 1)) *
              ((((m + n + 1).choose (n + 1) : ℕ) : ℝ) * B)) = 0 := by
        linear_combination
          (n + 1) * (((m.choose r : ℕ) : ℝ) * (r : ℝ) * h1 +
            ((m : ℝ) + (n : ℝ) + 1) * A * h5) -
          (r : ℝ) * (((m : ℝ) - 1) * (((m - 2).choose (r - 1) : ℕ) : ℝ) * h2 +
            (m : ℝ) * A * h6) -
          ((m : ℝ) + (r : ℝ) + (n : ℝ) + 1) * ((n : ℝ) + 1) * A * h4 +
          ((m : ℝ) - ((r : ℝ) + (n : ℝ) + 1)) * (r : ℝ) * B * h3
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hr_ne hn1_ne)
    · have hτ_eq : τ = n + 1 := by omega
      simp only [discDelayCoeff, hnτ, hn1τ, ↓reduceIte, mul_zero, sub_zero, add_zero]
      have hsub : τ - n - 1 = 0 := by omega
      rw [hsub]
      simp only [Nat.choose_zero_right, Nat.cast_one, mul_one]
      have h1 := choose_left_succ_mul m n
      have hτ_cast : (τ : ℝ) = (n : ℝ) + 1 := by exact_mod_cast hτ_eq
      rw [hτ_cast]
      linear_combination h1
  · have hn1τ : ¬ (n + 1 < τ) := by omega
    simp [discDelayCoeff, hnτ, hn1τ]

private lemma neg_sq_pow_eq_zpow (ξ : ℝ) (n : ℕ) :
    (-ξ ^ 2) ^ n = (-1 : ℝ) ^ (n : ℤ) * ξ ^ (2 * (n : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    have h2 : 2 * ((n + 1 : ℕ) : ℤ) = (2 * (n : ℤ) + 1) + 1 := by push_cast; ring
    have h1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
    rw [h2, h1, zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    by_cases hξ : ξ = 0
    · subst hξ
      simp [zero_zpow _ (by omega : 2 * (n : ℤ) + 1 + 1 ≠ 0)]
    · rw [zpow_add_one₀ hξ, zpow_add_one₀ hξ]
      ring

/-- **Three-term recurrence `\eqref{eq:three-term}`** for discrete-time delay polynomials
`L_m^{(τ)}(ξ)` (`closed_delay.tex:363-371`): for all `1 ≤ m`, `τ : ℕ`, and `ξ ≠ 0`,
`(m + 1) L_{m+1}^{(τ)}(ξ) + (m - 1) L_{m-1}^{(τ)}(ξ) + (m (ξ + ξ⁻¹) + τ (ξ - ξ⁻¹)) L_m^{(τ)}(ξ)`
vanishes. -/
theorem discDelayPoly_three_term {m : ℕ} (hm : 1 ≤ m) (τ : ℕ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ((m : ℝ) + 1) * discDelayPoly τ (m + 1) ξ +
      ((m : ℝ) - 1) * discDelayPoly τ (m - 1) ξ +
      ((m : ℝ) * (ξ + ξ⁻¹) + (τ : ℝ) * (ξ - ξ⁻¹)) * discDelayPoly τ m ξ = 0 := by
  rcases eq_or_ne τ 0 with rfl | hτ0
  · simp
  · have hτ : 1 ≤ τ := by omega
    have hneg1 : (-1 : ℝ) ≠ 0 := by norm_num
    have hexpand : ∀ k : ℕ, discDelayPoly τ k ξ =
        ∑ n ∈ range (τ + 1), discDelayCoeff τ k n *
          (-1 : ℝ) ^ ((k : ℤ) - (τ : ℤ) + (n : ℤ)) *
          ξ ^ ((k : ℤ) - (τ : ℤ) + 2 * (n : ℤ)) := by
      intro k
      rw [discDelayPoly_def, sum_range_succ]
      have hlast : discDelayCoeff τ k τ = 0 := by simp [discDelayCoeff]
      rw [hlast, zero_mul, zero_mul, add_zero, mul_sum]
      refine sum_congr rfl fun n hn ↦ ?_
      have hnτ : n < τ := mem_range.mp hn
      simp only [discDelayCoeff, hnτ, ↓reduceIte]
      have hnegξ : (-ξ) ^ ((k : ℤ) - (τ : ℤ)) =
          (-1 : ℝ) ^ ((k : ℤ) - (τ : ℤ)) * ξ ^ ((k : ℤ) - (τ : ℤ)) := by
        rw [neg_eq_neg_one_mul, mul_zpow]
      rw [hnegξ, neg_sq_pow_eq_zpow ξ n, zpow_add₀ hneg1, zpow_add₀ hξ]
      ring
    rw [hexpand (m + 1), hexpand (m - 1), hexpand m, mul_sum, mul_sum]
    conv_lhs =>
      arg 2
      rw [mul_sum]
    have hsplit_curr :
        (∑ n ∈ range (τ + 1), ((m : ℝ) * (ξ + ξ⁻¹) + (τ : ℝ) * (ξ - ξ⁻¹)) *
          (discDelayCoeff τ m n * (-1 : ℝ) ^ ((m : ℤ) - (τ : ℤ) + (n : ℤ)) *
            ξ ^ ((m : ℤ) - (τ : ℤ) + 2 * (n : ℤ)))) =
        (∑ n ∈ range (τ + 1), ((m : ℝ) + (τ : ℝ)) * ξ *
          (discDelayCoeff τ m n * (-1 : ℝ) ^ ((m : ℤ) - (τ : ℤ) + (n : ℤ)) *
            ξ ^ ((m : ℤ) - (τ : ℤ) + 2 * (n : ℤ)))) +
        (∑ n ∈ range (τ + 1), ((m : ℝ) - (τ : ℝ)) * ξ⁻¹ *
          (discDelayCoeff τ m n * (-1 : ℝ) ^ ((m : ℤ) - (τ : ℤ) + (n : ℤ)) *
            ξ ^ ((m : ℤ) - (τ : ℤ) + 2 * (n : ℤ)))) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun n _ ↦ by ring
    have hcoeff0 : ∀ k : ℕ,
        discDelayCoeff τ k 0 = (((k - 1).choose (τ - 1) : ℕ) : ℝ) := by
      intro k
      have h0lt : 0 < τ := by omega
      simp [discDelayCoeff, h0lt]
    have hshift_prev :
        (∑ n ∈ range (τ + 1), ((m : ℝ) - 1) *
          (discDelayCoeff τ (m - 1) n * (-1 : ℝ) ^ (((m - 1 : ℕ) : ℤ) - (τ : ℤ) + (n : ℤ)) *
            ξ ^ (((m - 1 : ℕ) : ℤ) - (τ : ℤ) + 2 * (n : ℤ)))) =
        ((m : ℝ) - 1) * (((m - 1 - 1).choose (τ - 1) : ℕ) : ℝ) *
          (-1 : ℝ) ^ (((m - 1 : ℕ) : ℤ) - (τ : ℤ)) * ξ ^ (((m - 1 : ℕ) : ℤ) - (τ : ℤ)) +
        ∑ n ∈ range (τ + 1), (-((m : ℝ) - 1) * discDelayCoeff τ (m - 1) (n + 1)) *
          (-1 : ℝ) ^ (((m + 1 : ℕ) : ℤ) - (τ : ℤ) + (n : ℤ)) *
          ξ ^ (((m + 1 : ℕ) : ℤ) - (τ : ℤ) + 2 * (n : ℤ)) := by
      rw [sum_range_succ', sum_range_succ]
      have hlast : discDelayCoeff τ (m - 1) (τ + 1) = 0 := by simp [discDelayCoeff]
      rw [hlast, hcoeff0]
      simp only [CharP.cast_eq_zero, add_zero, mul_zero, zero_mul]
      rw [add_comm]
      congr 1
      · ring
      · refine sum_congr rfl fun n _ ↦ ?_
        have he1 : (((m - 1 : ℕ) : ℤ) - (τ : ℤ) + ((n + 1 : ℕ) : ℤ)) =
            (((m + 1 : ℕ) : ℤ) - (τ : ℤ) + (n : ℤ)) - 1 := by omega
        have he2 : (((m - 1 : ℕ) : ℤ) - (τ : ℤ) + 2 * ((n + 1 : ℕ) : ℤ)) =
            (((m + 1 : ℕ) : ℤ) - (τ : ℤ) + 2 * (n : ℤ)) := by omega
        rw [he1, he2, zpow_sub_one₀ hneg1]
        norm_num
        ring
    have hshift_curr :
        (∑ n ∈ range (τ + 1), ((m : ℝ) - (τ : ℝ)) * ξ⁻¹ *
          (discDelayCoeff τ m n * (-1 : ℝ) ^ ((m : ℤ) - (τ : ℤ) + (n : ℤ)) *
            ξ ^ ((m : ℤ) - (τ : ℤ) + 2 * (n : ℤ)))) =
        -((m : ℝ) - (τ : ℝ)) * (((m - 1).choose (τ - 1) : ℕ) : ℝ) *
          (-1 : ℝ) ^ (((m - 1 : ℕ) : ℤ) - (τ : ℤ)) * ξ ^ (((m - 1 : ℕ) : ℤ) - (τ : ℤ)) +
        ∑ n ∈ range (τ + 1), (((m : ℝ) - (τ : ℝ)) * discDelayCoeff τ m (n + 1)) *
          (-1 : ℝ) ^ (((m + 1 : ℕ) : ℤ) - (τ : ℤ) + (n : ℤ)) *
          ξ ^ (((m + 1 : ℕ) : ℤ) - (τ : ℤ) + 2 * (n : ℤ)) := by
      rw [sum_range_succ', sum_range_succ]
      have hlast : discDelayCoeff τ m (τ + 1) = 0 := by simp [discDelayCoeff]
      rw [hlast, hcoeff0]
      simp only [CharP.cast_eq_zero, add_zero, mul_zero, zero_mul]
      rw [add_comm]
      congr 1
      · have he1 : ((m : ℤ) - (τ : ℤ)) = (((m - 1 : ℕ) : ℤ) - (τ : ℤ)) + 1 := by omega
        rw [he1, zpow_add_one₀ hneg1, zpow_add_one₀ hξ]
        have hinv : ξ⁻¹ * ξ = 1 := inv_mul_cancel₀ hξ
        calc
          ((m : ℝ) - (τ : ℝ)) * ξ⁻¹ *
              ((((m - 1).choose (τ - 1) : ℕ) : ℝ) *
                ((-1 : ℝ) ^ (((m - 1 : ℕ) : ℤ) - (τ : ℤ)) * -1) *
                (ξ ^ (((m - 1 : ℕ) : ℤ) - (τ : ℤ)) * ξ))
            = -((m : ℝ) - (τ : ℝ)) * (((m - 1).choose (τ - 1) : ℕ) : ℝ) *
                (-1 : ℝ) ^ (((m - 1 : ℕ) : ℤ) - (τ : ℤ)) *
                ξ ^ (((m - 1 : ℕ) : ℤ) - (τ : ℤ)) * (ξ⁻¹ * ξ) := by ring
          _ = -((m : ℝ) - (τ : ℝ)) * (((m - 1).choose (τ - 1) : ℕ) : ℝ) *
                (-1 : ℝ) ^ (((m - 1 : ℕ) : ℤ) - (τ : ℤ)) *
                ξ ^ (((m - 1 : ℕ) : ℤ) - (τ : ℤ)) := by rw [hinv, mul_one]
      · refine sum_congr rfl fun n _ ↦ ?_
        have he1 : ((m : ℤ) - (τ : ℤ) + ((n + 1 : ℕ) : ℤ)) =
            (((m + 1 : ℕ) : ℤ) - (τ : ℤ) + (n : ℤ)) := by omega
        have he2 : ((m : ℤ) - (τ : ℤ) + 2 * ((n + 1 : ℕ) : ℤ)) =
            (((m + 1 : ℕ) : ℤ) - (τ : ℤ) + 2 * (n : ℤ)) + 1 := by omega
        rw [he1, he2, zpow_add_one₀ hξ]
        have hinv : ξ⁻¹ * ξ = 1 := inv_mul_cancel₀ hξ
        calc
          ((m : ℝ) - (τ : ℝ)) * ξ⁻¹ *
              (discDelayCoeff τ m (n + 1) * (-1 : ℝ) ^ (((m + 1 : ℕ) : ℤ) - (τ : ℤ) + (n : ℤ)) *
                (ξ ^ (((m + 1 : ℕ) : ℤ) - (τ : ℤ) + 2 * (n : ℤ)) * ξ))
            = (((m : ℝ) - (τ : ℝ)) * discDelayCoeff τ m (n + 1)) *
                (-1 : ℝ) ^ (((m + 1 : ℕ) : ℤ) - (τ : ℤ) + (n : ℤ)) *
                ξ ^ (((m + 1 : ℕ) : ℤ) - (τ : ℤ) + 2 * (n : ℤ)) * (ξ⁻¹ * ξ) := by ring
          _ = (((m : ℝ) - (τ : ℝ)) * discDelayCoeff τ m (n + 1)) *
                (-1 : ℝ) ^ (((m + 1 : ℕ) : ℤ) - (τ : ℤ) + (n : ℤ)) *
                ξ ^ (((m + 1 : ℕ) : ℤ) - (τ : ℤ) + 2 * (n : ℤ)) := by rw [hinv, mul_one]
    have h0_cancel :
        ((m : ℝ) - 1) * (((m - 1 - 1).choose (τ - 1) : ℕ) : ℝ) *
          (-1 : ℝ) ^ (((m - 1 : ℕ) : ℤ) - (τ : ℤ)) * ξ ^ (((m - 1 : ℕ) : ℤ) - (τ : ℤ)) +
        (-((m : ℝ) - (τ : ℝ)) * (((m - 1).choose (τ - 1) : ℕ) : ℝ) *
          (-1 : ℝ) ^ (((m - 1 : ℕ) : ℤ) - (τ : ℤ)) * ξ ^ (((m - 1 : ℕ) : ℤ) - (τ : ℤ))) = 0 := by
      have hm_sub : m - 1 - 1 = m - 2 := by omega
      rw [hm_sub]
      have hch := choose_sub_two_mul_sub_one hm hτ
      linear_combination
        (-1 : ℝ) ^ (((m - 1 : ℕ) : ℤ) - (τ : ℤ)) * ξ ^ (((m - 1 : ℕ) : ℤ) - (τ : ℤ)) * hch
    rw [hsplit_curr, hshift_prev, hshift_curr]
    have hmain :
        (∑ n ∈ range (τ + 1), ((m : ℝ) + 1) *
          (discDelayCoeff τ (m + 1) n * (-1 : ℝ) ^ (((m + 1 : ℕ) : ℤ) - (τ : ℤ) + (n : ℤ)) *
            ξ ^ (((m + 1 : ℕ) : ℤ) - (τ : ℤ) + 2 * (n : ℤ)))) +
        (∑ n ∈ range (τ + 1), (-((m : ℝ) - 1) * discDelayCoeff τ (m - 1) (n + 1)) *
          (-1 : ℝ) ^ (((m + 1 : ℕ) : ℤ) - (τ : ℤ) + (n : ℤ)) *
          ξ ^ (((m + 1 : ℕ) : ℤ) - (τ : ℤ) + 2 * (n : ℤ))) +
        ((∑ n ∈ range (τ + 1), ((m : ℝ) + (τ : ℝ)) * ξ *
          (discDelayCoeff τ m n * (-1 : ℝ) ^ ((m : ℤ) - (τ : ℤ) + (n : ℤ)) *
            ξ ^ ((m : ℤ) - (τ : ℤ) + 2 * (n : ℤ)))) +
        ∑ n ∈ range (τ + 1), (((m : ℝ) - (τ : ℝ)) * discDelayCoeff τ m (n + 1)) *
          (-1 : ℝ) ^ (((m + 1 : ℕ) : ℤ) - (τ : ℤ) + (n : ℤ)) *
          ξ ^ (((m + 1 : ℕ) : ℤ) - (τ : ℤ) + 2 * (n : ℤ))) = 0 := by
      rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_eq_zero fun n _ ↦ ?_
      have he1 : ((m : ℤ) - (τ : ℤ) + (n : ℤ)) =
          (((m + 1 : ℕ) : ℤ) - (τ : ℤ) + (n : ℤ)) - 1 := by omega
      have he2 : ((m : ℤ) - (τ : ℤ) + 2 * (n : ℤ)) =
          (((m + 1 : ℕ) : ℤ) - (τ : ℤ) + 2 * (n : ℤ)) - 1 := by omega
      rw [he1, he2, zpow_sub_one₀ hneg1, zpow_sub_one₀ hξ]
      have hmul : ξ * (ξ ^ (((m + 1 : ℕ) : ℤ) - (τ : ℤ) + 2 * (n : ℤ)) * ξ⁻¹) =
          ξ ^ (((m + 1 : ℕ) : ℤ) - (τ : ℤ) + 2 * (n : ℤ)) := by
        rw [mul_comm ξ, mul_assoc, inv_mul_cancel₀ hξ, mul_one]
      have hrec := discDelayCoeff_rec hm τ n
      calc
        ((m : ℝ) + 1) *
            (discDelayCoeff τ (m + 1) n * (-1 : ℝ) ^ (((m + 1 : ℕ) : ℤ) - (τ : ℤ) + (n : ℤ)) *
              ξ ^ (((m + 1 : ℕ) : ℤ) - (τ : ℤ) + 2 * (n : ℤ))) +
          (-((m : ℝ) - 1) * discDelayCoeff τ (m - 1) (n + 1)) *
            (-1 : ℝ) ^ (((m + 1 : ℕ) : ℤ) - (τ : ℤ) + (n : ℤ)) *
            ξ ^ (((m + 1 : ℕ) : ℤ) - (τ : ℤ) + 2 * (n : ℤ)) +
          (((m : ℝ) + (τ : ℝ)) * ξ *
              (discDelayCoeff τ m n *
                ((-1 : ℝ) ^ (((m + 1 : ℕ) : ℤ) - (τ : ℤ) + (n : ℤ)) * (-1 : ℝ)⁻¹) *
                (ξ ^ (((m + 1 : ℕ) : ℤ) - (τ : ℤ) + 2 * (n : ℤ)) * ξ⁻¹)) +
            (((m : ℝ) - (τ : ℝ)) * discDelayCoeff τ m (n + 1)) *
              (-1 : ℝ) ^ (((m + 1 : ℕ) : ℤ) - (τ : ℤ) + (n : ℤ)) *
              ξ ^ (((m + 1 : ℕ) : ℤ) - (τ : ℤ) + 2 * (n : ℤ)))
          = ((m : ℝ) + 1) * discDelayCoeff τ (m + 1) n *
              (-1 : ℝ) ^ (((m + 1 : ℕ) : ℤ) - (τ : ℤ) + (n : ℤ)) *
              ξ ^ (((m + 1 : ℕ) : ℤ) - (τ : ℤ) + 2 * (n : ℤ)) +
            (-((m : ℝ) - 1) * discDelayCoeff τ (m - 1) (n + 1)) *
              (-1 : ℝ) ^ (((m + 1 : ℕ) : ℤ) - (τ : ℤ) + (n : ℤ)) *
              ξ ^ (((m + 1 : ℕ) : ℤ) - (τ : ℤ) + 2 * (n : ℤ)) -
            ((m : ℝ) + (τ : ℝ)) * discDelayCoeff τ m n *
              (-1 : ℝ) ^ (((m + 1 : ℕ) : ℤ) - (τ : ℤ) + (n : ℤ)) *
              (ξ * (ξ ^ (((m + 1 : ℕ) : ℤ) - (τ : ℤ) + 2 * (n : ℤ)) * ξ⁻¹)) +
            ((m : ℝ) - (τ : ℝ)) * discDelayCoeff τ m (n + 1) *
              (-1 : ℝ) ^ (((m + 1 : ℕ) : ℤ) - (τ : ℤ) + (n : ℤ)) *
              ξ ^ (((m + 1 : ℕ) : ℤ) - (τ : ℤ) + 2 * (n : ℤ)) := by
            norm_num
            ring
        _ = (((m : ℝ) + 1) * discDelayCoeff τ (m + 1) n -
              ((m : ℝ) - 1) * discDelayCoeff τ (m - 1) (n + 1) -
              ((m : ℝ) + (τ : ℝ)) * discDelayCoeff τ m n +
              ((m : ℝ) - (τ : ℝ)) * discDelayCoeff τ m (n + 1)) *
              (-1 : ℝ) ^ (((m + 1 : ℕ) : ℤ) - (τ : ℤ) + (n : ℤ)) *
              ξ ^ (((m + 1 : ℕ) : ℤ) - (τ : ℤ) + 2 * (n : ℤ)) := by
            rw [hmul]
            ring
        _ = 0 := by rw [hrec, zero_mul, zero_mul]
    linear_combination h0_cancel + hmain

end Papers.arxiv_2306_11805
