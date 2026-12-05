module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucy Martinez, Doron Zeilberger, "How many
   Dice Rolls Would It Take to Reach Your Favorite Kind of Number?", arXiv:2302.00143
   (arXiv:2302.00143v1), https://arxiv.org/abs/2302.00143v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_00143.GeneratingBridge

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.NormNum.Prime

/-!
# Conditional Generating-Function Moments, Covariance, and Correlation (`arXiv:2302.00143v1`)

Higher-order formal partial derivatives and analytic derivative bridges for `truncBivariatePGF`
and `condTruncPGF`, connecting them to the conditional moments (`Var`, `centralMoment 3/4`,
`standardizedSkewness`, `pearsonKurtosis`, `cov`, and `ProbabilityTheory.pearsonCorr`) of
`exitRoundVal` and `exitLocation` under `condDiceLaw`, together with exact rational computations
for the standard fair six-sided prime-hitting game at horizons $R = 1, 2$ (`arXiv:2302.00143v1`).

## Main declarations

- **Second-order and mixed PGF derivative formulas**:
  - `eval_pderiv_zero_zero_truncBivariatePGF`, `eval_one_pderiv_zero_zero_truncBivariatePGF`,
    `eval_pderiv_one_one_truncBivariatePGF`, `eval_one_pderiv_one_one_truncBivariatePGF`,
    `eval_pderiv_zero_one_truncBivariatePGF`, `eval_one_pderiv_zero_one_truncBivariatePGF`.
  - `hasDerivAt_eval_pderiv_zero_truncBivariatePGF_t`,
    `hasDerivAt_eval_pderiv_one_truncBivariatePGF_x`,
    `hasDerivAt_eval_pderiv_one_truncBivariatePGF_t`,
    `iteratedDeriv_two_condTruncPGF_t`, `iteratedDeriv_two_condTruncPGF_x`.
- **Conditional moments, variance, skewness, kurtosis, covariance, and correlation**:
  - `truncCondMixedMoment`, `truncCondDurationFactorialTwo`, `truncCondLocationFactorialTwo`,
    `truncCondDurationVar`, `truncCondLocationVar`, `truncCondCov`,
    `truncCondDurationCentralThree`, `truncCondDurationCentralFour`,
    `truncCondLocationCentralThree`, `truncCondLocationCentralFour`,
    `truncCondDurationSkewness`, `truncCondDurationKurtosis`,
    `truncCondLocationSkewness`, `truncCondLocationKurtosis`, `truncCondCorr`.
  - Exact identities equating these algebraic generating-function formulas to
    `Var`, `centralMoment`, `standardizedSkewness`, `pearsonKurtosis`, `cov`, and
    `ProbabilityTheory.pearsonCorr` under `condDiceLaw`, plus `|truncCondCorr| ≤ 1` and
    `truncCondDurationSkewness ^ 2 + 1 ≤ truncCondDurationKurtosis`.
- **Exact rational values for the standard prime-hitting game at $R = 1, 2$**:
  - $R = 1$: $M_1 = 1$, $\mathrm{Var}_1(T) = 0$, $L_1 = 10/3$, $\mathrm{Var}_1(X_T) = 14/9$,
    $\mathrm{Cov}_1 = 0$, $\rho_1 = 0$, $c_3(X_T) = 20/27$, $c_4(X_T) = 98/27$.
  - $R = 2$: $M_2 = 17/13$, $L_2 = 107/26$, $\mathbb{E}_2[T^2] = 25/13$,
    $\mathrm{Var}_2(T) = 36/169$, $\mathbb{E}_2[X_T^2] = 43/2$, $\mathrm{Var}_2(X_T) = 3085/676$,
    $\mathbb{E}_2[T X_T] = 77/13$, $\mathrm{Cov}_2 = 183/338$,
    $c_3(T) = 180/2197$, $c_4(T) = 2196/28561$, $c_3(X_T) = 55413/4394$,
    $c_4(X_T) = 45876601/456976$.

## Source correspondence

- `main.tex` (`arXiv:2302.00143v1`), lines 158–160, 234–238,
  272–288, 323–325, 351, 368–381: conditional variance, higher moments, skewness, kurtosis, mixed
  moments, covariance, and correlation via partial derivatives of $F_R(t, x)$ and
  $\overline{F}_R(t, x)$ at $(1, 1)$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_00143

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

section HigherPGFDerivatives

private lemma eval_mvPolynomial_aeval_X {R : Type*} [CommRing R] (v : Fin 2 → R) (i : Fin 2)
    (p : Polynomial R) :
    MvPolynomial.eval v (Polynomial.aeval (MvPolynomial.X i) p) = p.eval (v i) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k a => simp

private lemma pderiv_zero_aeval_X_one' {R : Type*} [CommRing R] (p : Polynomial R) :
    MvPolynomial.pderiv (0 : Fin 2)
        (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R) p) =
      0 := by
  induction p using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | monomial k a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, MvPolynomial.pderiv_mul, ih,
      zero_mul, zero_add, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero]

private lemma pderiv_one_aeval_X_one' {R : Type*} [CommRing R] (p : Polynomial R) :
    MvPolynomial.pderiv (1 : Fin 2)
        (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R) p) =
      Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R) p.derivative := by
  induction p using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | monomial k a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, MvPolynomial.pderiv_mul, ih,
      MvPolynomial.pderiv_X_self, mul_one]
    conv_rhs => rw [Polynomial.derivative_mul, Polynomial.derivative_X, mul_one, map_add,
      map_mul, Polynomial.aeval_X]

private lemma pderiv_one_X_zero_pow {R : Type*} [CommRing R] (k : ℕ) :
    MvPolynomial.pderiv (1 : Fin 2) ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) R) ^ k) =
      0 := by
  rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne (by decide), mul_zero]

private lemma pderiv_zero_truncBivariatePGF_eq {R : Type*} [CommRing R] (n : ℕ) (w : ℕ → R)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ) :
    MvPolynomial.pderiv 0 (truncBivariatePGF n w init P r) =
      ∑ k ∈ Finset.Icc 1 r,
        MvPolynomial.C (k : R) *
          Polynomial.aeval (MvPolynomial.X 1) (inducteePoly n w init P k) *
          MvPolynomial.X 0 ^ (k - 1) := by
  rw [truncBivariatePGF_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MvPolynomial.pderiv_mul, pderiv_zero_aeval_X_one', zero_mul, zero_add,
    MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one,
    ← map_natCast (MvPolynomial.C (R := R)) k]
  ring

private lemma pderiv_one_truncBivariatePGF_eq {R : Type*} [CommRing R] (n : ℕ) (w : ℕ → R)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ) :
    MvPolynomial.pderiv 1 (truncBivariatePGF n w init P r) =
      ∑ k ∈ Finset.Icc 1 r,
        Polynomial.aeval (MvPolynomial.X 1) (inducteePoly n w init P k).derivative *
          MvPolynomial.X 0 ^ k := by
  rw [truncBivariatePGF_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MvPolynomial.pderiv_mul, pderiv_one_aeval_X_one', pderiv_one_X_zero_pow, mul_zero, add_zero]

/-- Second formal partial derivative $\partial_t^2 F_r(t, x)$ evaluated at `v : Fin 2 → R`. -/
theorem eval_pderiv_zero_zero_truncBivariatePGF {R : Type*} [CommRing R]
    (n : ℕ) (w : ℕ → R) (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ) (v : Fin 2 → R) :
    MvPolynomial.eval v
        (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 (truncBivariatePGF n w init P r))) =
      ∑ k ∈ Finset.Icc 1 r,
        (k : R) * ((k - 1 : ℕ) : R) * (inducteePoly n w init P k).eval (v 1) *
          v 0 ^ (k - 2) := by
  rw [pderiv_zero_truncBivariatePGF_eq, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MvPolynomial.pderiv_mul, mul_assoc, MvPolynomial.pderiv_C_mul, pderiv_zero_aeval_X_one',
    mul_zero, zero_mul, zero_add, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one]
  simp only [map_mul, map_natCast, map_pow, MvPolynomial.eval_X, eval_mvPolynomial_aeval_X]
  have hpow : k - 1 - 1 = k - 2 := by omega
  rw [hpow]
  ring

/-- Second formal partial derivative $\partial_t^2 F_r(1, 1)$. -/
theorem eval_one_pderiv_zero_zero_truncBivariatePGF {R : Type*} [CommRing R]
    (n : ℕ) (w : ℕ → R) (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ) :
    MvPolynomial.eval (fun _ ↦ 1)
        (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 (truncBivariatePGF n w init P r))) =
      ∑ k ∈ Finset.Icc 1 r, ((k : R) ^ 2 - (k : R)) * (inducteePoly n w init P k).eval 1 := by
  rw [eval_pderiv_zero_zero_truncBivariatePGF]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  simp only [one_pow, mul_one]
  have hcast : ((k - 1 : ℕ) : R) = (k : R) - 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
  rw [hcast]
  ring

/-- Second formal partial derivative $\partial_x^2 F_r(t, x)$ evaluated at `v : Fin 2 → R`. -/
theorem eval_pderiv_one_one_truncBivariatePGF {R : Type*} [CommRing R]
    (n : ℕ) (w : ℕ → R) (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ) (v : Fin 2 → R) :
    MvPolynomial.eval v
        (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 (truncBivariatePGF n w init P r))) =
      ∑ k ∈ Finset.Icc 1 r,
        (inducteePoly n w init P k).derivative.derivative.eval (v 1) * v 0 ^ k := by
  rw [pderiv_one_truncBivariatePGF_eq, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MvPolynomial.pderiv_mul, pderiv_one_aeval_X_one', pderiv_one_X_zero_pow, mul_zero, add_zero,
    map_mul, map_pow, MvPolynomial.eval_X, eval_mvPolynomial_aeval_X]

/-- Second formal partial derivative $\partial_x^2 F_r(1, 1)$. -/
theorem eval_one_pderiv_one_one_truncBivariatePGF {R : Type*} [CommRing R]
    (n : ℕ) (w : ℕ → R) (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ) :
    MvPolynomial.eval (fun _ ↦ 1)
        (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 (truncBivariatePGF n w init P r))) =
      ∑ k ∈ Finset.Icc 1 r, (inducteePoly n w init P k).derivative.derivative.eval 1 := by
  rw [eval_pderiv_one_one_truncBivariatePGF]
  simp

/-- Mixed formal partial derivative $\partial_t \partial_x F_r(t, x)$ evaluated at `v`. -/
theorem eval_pderiv_zero_one_truncBivariatePGF {R : Type*} [CommRing R]
    (n : ℕ) (w : ℕ → R) (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ) (v : Fin 2 → R) :
    MvPolynomial.eval v
        (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 (truncBivariatePGF n w init P r))) =
      ∑ k ∈ Finset.Icc 1 r,
        (k : R) * (inducteePoly n w init P k).derivative.eval (v 1) * v 0 ^ (k - 1) := by
  rw [pderiv_one_truncBivariatePGF_eq, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MvPolynomial.pderiv_mul, pderiv_zero_aeval_X_one', zero_mul, zero_add,
    MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one, map_mul, map_mul, map_natCast,
    map_pow, MvPolynomial.eval_X, eval_mvPolynomial_aeval_X]
  ring

/-- Mixed formal partial derivative $\partial_t \partial_x F_r(1, 1)$. -/
theorem eval_one_pderiv_zero_one_truncBivariatePGF {R : Type*} [CommRing R]
    (n : ℕ) (w : ℕ → R) (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ) :
    MvPolynomial.eval (fun _ ↦ 1)
        (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 (truncBivariatePGF n w init P r))) =
      ∑ k ∈ Finset.Icc 1 r, (k : R) * (inducteePoly n w init P k).derivative.eval 1 := by
  rw [eval_pderiv_zero_one_truncBivariatePGF]
  simp

/-- Analytic derivative bridge for $\partial_t F_r$ with respect to $t$. -/
theorem hasDerivAt_eval_pderiv_zero_truncBivariatePGF_t (n : ℕ) (w : ℕ → ℝ) (init : ℕ)
    (P : ℕ → Prop) [DecidablePred P] (r : ℕ) (t₀ x₀ : ℝ) :
    HasDerivAt
        (fun t : ℝ ↦
          MvPolynomial.eval ![t, x₀] (MvPolynomial.pderiv 0 (truncBivariatePGF n w init P r)))
        (MvPolynomial.eval ![t₀, x₀]
          (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 (truncBivariatePGF n w init P r))))
        t₀ :=
  hasDerivAt_eval_mvPolynomial_zero (MvPolynomial.pderiv 0 (truncBivariatePGF n w init P r)) t₀ x₀

/-- Analytic derivative bridge for $\partial_x F_r$ with respect to $x$. -/
theorem hasDerivAt_eval_pderiv_one_truncBivariatePGF_x (n : ℕ) (w : ℕ → ℝ) (init : ℕ)
    (P : ℕ → Prop) [DecidablePred P] (r : ℕ) (t₀ x₀ : ℝ) :
    HasDerivAt
        (fun x : ℝ ↦
          MvPolynomial.eval ![t₀, x] (MvPolynomial.pderiv 1 (truncBivariatePGF n w init P r)))
        (MvPolynomial.eval ![t₀, x₀]
          (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 (truncBivariatePGF n w init P r))))
        x₀ :=
  hasDerivAt_eval_mvPolynomial_one (MvPolynomial.pderiv 1 (truncBivariatePGF n w init P r)) t₀ x₀

/-- Analytic derivative bridge for $\partial_x F_r$ with respect to $t$. -/
theorem hasDerivAt_eval_pderiv_one_truncBivariatePGF_t (n : ℕ) (w : ℕ → ℝ) (init : ℕ)
    (P : ℕ → Prop) [DecidablePred P] (r : ℕ) (t₀ x₀ : ℝ) :
    HasDerivAt
        (fun t : ℝ ↦
          MvPolynomial.eval ![t, x₀] (MvPolynomial.pderiv 1 (truncBivariatePGF n w init P r)))
        (MvPolynomial.eval ![t₀, x₀]
          (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 (truncBivariatePGF n w init P r))))
        t₀ :=
  hasDerivAt_eval_mvPolynomial_zero (MvPolynomial.pderiv 1 (truncBivariatePGF n w init P r)) t₀ x₀

private lemma vec_one_one_eq_const' : (![(1 : ℝ), 1] : Fin 2 → ℝ) = fun _ ↦ 1 := by
  ext i
  fin_cases i <;> rfl

/-- Second analytic derivative of $\overline{F}_r(t, 1)$ at $t = 1$ equals the second formal
partial derivative $\partial_t^2 \overline{F}_r(1, 1)$. -/
theorem iteratedDeriv_two_condTruncPGF_t (n : ℕ) (w : ℕ → ℝ) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r : ℕ) :
    iteratedDeriv 2 (fun t : ℝ ↦ MvPolynomial.eval ![t, 1] (condTruncPGF n w init P r)) 1 =
      MvPolynomial.eval (fun _ ↦ 1)
        (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 (condTruncPGF n w init P r))) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have h1 : deriv (fun u : ℝ ↦ MvPolynomial.eval ![u, 1] (condTruncPGF n w init P r)) =
      fun t : ℝ ↦ MvPolynomial.eval ![t, 1] (MvPolynomial.pderiv 0 (condTruncPGF n w init P r)) :=
    funext fun t ↦ (hasDerivAt_eval_mvPolynomial_zero (condTruncPGF n w init P r) t 1).deriv
  rw [h1]
  simpa [vec_one_one_eq_const'] using
    (hasDerivAt_eval_mvPolynomial_zero
      (MvPolynomial.pderiv 0 (condTruncPGF n w init P r)) 1 1).deriv

/-- Second analytic derivative of $\overline{F}_r(1, x)$ at $x = 1$ equals the second formal
partial derivative $\partial_x^2 \overline{F}_r(1, 1)$. -/
theorem iteratedDeriv_two_condTruncPGF_x (n : ℕ) (w : ℕ → ℝ) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r : ℕ) :
    iteratedDeriv 2 (fun x : ℝ ↦ MvPolynomial.eval ![1, x] (condTruncPGF n w init P r)) 1 =
      MvPolynomial.eval (fun _ ↦ 1)
        (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 (condTruncPGF n w init P r))) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have h1 : deriv (fun u : ℝ ↦ MvPolynomial.eval ![1, u] (condTruncPGF n w init P r)) =
      fun x : ℝ ↦ MvPolynomial.eval ![1, x] (MvPolynomial.pderiv 1 (condTruncPGF n w init P r)) :=
    funext fun x ↦ (hasDerivAt_eval_mvPolynomial_one (condTruncPGF n w init P r) 1 x).deriv
  rw [h1]
  simpa [vec_one_one_eq_const'] using
    (hasDerivAt_eval_mvPolynomial_one
      (MvPolynomial.pderiv 1 (condTruncPGF n w init P r)) 1 1).deriv

end HigherPGFDerivatives

section ConditionalMomentsAlgebraic

section FieldDefs

variable {K : Type*} [Field K]

/-- Conditional mixed moment $\mathbb{E}[T X_T \mid T \le r] =
\partial_t \partial_x \overline{F}_r(1, 1)$. -/
def truncCondMixedMoment (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r : ℕ) : K :=
  MvPolynomial.eval (fun _ ↦ 1)
    (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 (condTruncPGF n w init P r)))

/-- Defining equation of `truncCondMixedMoment`. -/
theorem truncCondMixedMoment_def (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r : ℕ) :
    truncCondMixedMoment n w init P r =
      MvPolynomial.eval (fun _ ↦ 1)
        (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 (condTruncPGF n w init P r))) := rfl

/-- Sum formula $\mathbb{E}[T X_T \mid T \le r] = \bigl(\sum_{k=1}^r k N_k'(1)\bigr) / a_r$. -/
theorem truncCondMixedMoment_eq_sum_div (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r : ℕ) :
    truncCondMixedMoment n w init P r =
      (∑ k ∈ Finset.Icc 1 r, (k : K) * (inducteePoly n w init P k).derivative.eval 1) /
        truncExitProb n w init P r := by
  rw [truncCondMixedMoment_def, condTruncPGF_def, MvPolynomial.pderiv_C_mul,
    MvPolynomial.pderiv_C_mul, map_mul, MvPolynomial.eval_C, inv_mul_eq_div,
    eval_one_pderiv_zero_one_truncBivariatePGF]

/-- Conditional second falling-factorial moment of duration
$\mathbb{E}[T(T - 1) \mid T \le r] = \partial_t^2 \overline{F}_r(1, 1)$. -/
def truncCondDurationFactorialTwo (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r : ℕ) : K :=
  MvPolynomial.eval (fun _ ↦ 1)
    (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 (condTruncPGF n w init P r)))

/-- Defining equation of `truncCondDurationFactorialTwo`. -/
theorem truncCondDurationFactorialTwo_def (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r : ℕ) :
    truncCondDurationFactorialTwo n w init P r =
      MvPolynomial.eval (fun _ ↦ 1)
        (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 (condTruncPGF n w init P r))) := rfl

/-- Relation `E[T(T - 1) | T ≤ r] = E[T^2 | T ≤ r] - M_r`. -/
theorem truncCondDurationFactorialTwo_eq_moment_sub (n : ℕ) (w : ℕ → K) (init : ℕ)
    (P : ℕ → Prop) [DecidablePred P] (r : ℕ) :
    truncCondDurationFactorialTwo n w init P r =
      truncCondDurationMoment n w init P r 2 - truncCondDuration n w init P r := by
  rw [truncCondDurationFactorialTwo_def, condTruncPGF_def, MvPolynomial.pderiv_C_mul,
    MvPolynomial.pderiv_C_mul, map_mul, MvPolynomial.eval_C, inv_mul_eq_div,
    eval_one_pderiv_zero_zero_truncBivariatePGF, truncCondDurationMoment_def,
    truncCondDuration_eq_sum_div, ← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Conditional second falling-factorial moment of exit location
$\mathbb{E}[X_T(X_T - 1) \mid T \le r] = \partial_x^2 \overline{F}_r(1, 1)$. -/
def truncCondLocationFactorialTwo (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r : ℕ) : K :=
  MvPolynomial.eval (fun _ ↦ 1)
    (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 (condTruncPGF n w init P r)))

/-- Defining equation of `truncCondLocationFactorialTwo`. -/
theorem truncCondLocationFactorialTwo_def (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r : ℕ) :
    truncCondLocationFactorialTwo n w init P r =
      MvPolynomial.eval (fun _ ↦ 1)
        (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 (condTruncPGF n w init P r))) := rfl

/-- Relation `E[X_T(X_T - 1) | T ≤ r] = E[X_T^2 | T ≤ r] - L_r`. -/
theorem truncCondLocationFactorialTwo_eq_moment_sub (n : ℕ) (w : ℕ → K) (init : ℕ)
    (P : ℕ → Prop) [DecidablePred P] (r : ℕ) :
    truncCondLocationFactorialTwo n w init P r =
      truncCondLocationMoment n w init P r 2 - truncCondLocation n w init P r := by
  rw [truncCondLocationFactorialTwo_def, condTruncPGF_def, MvPolynomial.pderiv_C_mul,
    MvPolynomial.pderiv_C_mul, map_mul, MvPolynomial.eval_C, inv_mul_eq_div,
    eval_one_pderiv_one_one_truncBivariatePGF, truncCondLocationMoment_def,
    truncCondLocation_eq_sum_div, ← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eval_derivative_two_one_eq_sum_of_coeff_eq_zero _ _
      (fun m hm ↦ coeff_inducteePoly_eq_zero_of_not_mem_Icc n w init P hm),
    eval_derivative_one_eq_sum_of_coeff_eq_zero _ _
      (fun m hm ↦ coeff_inducteePoly_eq_zero_of_not_mem_Icc n w init P hm),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- Conditional variance of duration $\mathrm{Var}(T \mid T \le r) =
\partial_t^2 \overline{F}_r(1, 1) + M_r - M_r^2$. -/
def truncCondDurationVar (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (r : ℕ) : K :=
  truncCondDurationFactorialTwo n w init P r + truncCondDuration n w init P r -
    truncCondDuration n w init P r ^ 2

/-- Defining equation of `truncCondDurationVar`. -/
theorem truncCondDurationVar_def (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r : ℕ) :
    truncCondDurationVar n w init P r =
      truncCondDurationFactorialTwo n w init P r + truncCondDuration n w init P r -
        truncCondDuration n w init P r ^ 2 := rfl

/-- Raw-moment form `Var(T | T ≤ r) = E[T^2 | T ≤ r] - M_r^2`. -/
theorem truncCondDurationVar_eq_moment_sub_sq (n : ℕ) (w : ℕ → K) (init : ℕ)
    (P : ℕ → Prop) [DecidablePred P] (r : ℕ) :
    truncCondDurationVar n w init P r =
      truncCondDurationMoment n w init P r 2 - truncCondDuration n w init P r ^ 2 := by
  rw [truncCondDurationVar_def, truncCondDurationFactorialTwo_eq_moment_sub]
  ring

/-- Conditional variance of exit location $\mathrm{Var}(X_T \mid T \le r) =
\partial_x^2 \overline{F}_r(1, 1) + L_r - L_r^2$. -/
def truncCondLocationVar (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (r : ℕ) : K :=
  truncCondLocationFactorialTwo n w init P r + truncCondLocation n w init P r -
    truncCondLocation n w init P r ^ 2

/-- Defining equation of `truncCondLocationVar`. -/
theorem truncCondLocationVar_def (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r : ℕ) :
    truncCondLocationVar n w init P r =
      truncCondLocationFactorialTwo n w init P r + truncCondLocation n w init P r -
        truncCondLocation n w init P r ^ 2 := rfl

/-- Raw-moment form `Var(X_T | T ≤ r) = E[X_T^2 | T ≤ r] - L_r^2`. -/
theorem truncCondLocationVar_eq_moment_sub_sq (n : ℕ) (w : ℕ → K) (init : ℕ)
    (P : ℕ → Prop) [DecidablePred P] (r : ℕ) :
    truncCondLocationVar n w init P r =
      truncCondLocationMoment n w init P r 2 - truncCondLocation n w init P r ^ 2 := by
  rw [truncCondLocationVar_def, truncCondLocationFactorialTwo_eq_moment_sub]
  ring

/-- Conditional covariance $\mathrm{Cov}(T, X_T \mid T \le r) =
\partial_t \partial_x \overline{F}_r(1, 1) - M_r L_r$. -/
def truncCondCov (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (r : ℕ) : K :=
  truncCondMixedMoment n w init P r -
    truncCondDuration n w init P r * truncCondLocation n w init P r

/-- Defining equation of `truncCondCov`. -/
theorem truncCondCov_def (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r : ℕ) :
    truncCondCov n w init P r =
      truncCondMixedMoment n w init P r -
        truncCondDuration n w init P r * truncCondLocation n w init P r := rfl

/-- Algebraic third central moment of conditional exit duration $\mu_3(T \mid T \le r)$. -/
def truncCondDurationCentralThree (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r : ℕ) : K :=
  truncCondDurationMoment n w init P r 3 -
    3 * truncCondDuration n w init P r * truncCondDurationMoment n w init P r 2 +
    2 * truncCondDuration n w init P r ^ 3

/-- Defining equation of `truncCondDurationCentralThree`. -/
theorem truncCondDurationCentralThree_def (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r : ℕ) :
    truncCondDurationCentralThree n w init P r =
      truncCondDurationMoment n w init P r 3 -
        3 * truncCondDuration n w init P r * truncCondDurationMoment n w init P r 2 +
        2 * truncCondDuration n w init P r ^ 3 := rfl

/-- Algebraic fourth central moment of conditional exit duration $\mu_4(T \mid T \le r)$. -/
def truncCondDurationCentralFour (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r : ℕ) : K :=
  truncCondDurationMoment n w init P r 4 -
    4 * truncCondDuration n w init P r * truncCondDurationMoment n w init P r 3 +
    6 * truncCondDuration n w init P r ^ 2 * truncCondDurationMoment n w init P r 2 -
    3 * truncCondDuration n w init P r ^ 4

/-- Defining equation of `truncCondDurationCentralFour`. -/
theorem truncCondDurationCentralFour_def (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r : ℕ) :
    truncCondDurationCentralFour n w init P r =
      truncCondDurationMoment n w init P r 4 -
        4 * truncCondDuration n w init P r * truncCondDurationMoment n w init P r 3 +
        6 * truncCondDuration n w init P r ^ 2 * truncCondDurationMoment n w init P r 2 -
        3 * truncCondDuration n w init P r ^ 4 := rfl

/-- Algebraic third central moment of conditional exit location $\mu_3(X_T \mid T \le r)$. -/
def truncCondLocationCentralThree (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r : ℕ) : K :=
  truncCondLocationMoment n w init P r 3 -
    3 * truncCondLocation n w init P r * truncCondLocationMoment n w init P r 2 +
    2 * truncCondLocation n w init P r ^ 3

/-- Defining equation of `truncCondLocationCentralThree`. -/
theorem truncCondLocationCentralThree_def (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r : ℕ) :
    truncCondLocationCentralThree n w init P r =
      truncCondLocationMoment n w init P r 3 -
        3 * truncCondLocation n w init P r * truncCondLocationMoment n w init P r 2 +
        2 * truncCondLocation n w init P r ^ 3 := rfl

/-- Algebraic fourth central moment of conditional exit location $\mu_4(X_T \mid T \le r)$. -/
def truncCondLocationCentralFour (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r : ℕ) : K :=
  truncCondLocationMoment n w init P r 4 -
    4 * truncCondLocation n w init P r * truncCondLocationMoment n w init P r 3 +
    6 * truncCondLocation n w init P r ^ 2 * truncCondLocationMoment n w init P r 2 -
    3 * truncCondLocation n w init P r ^ 4

/-- Defining equation of `truncCondLocationCentralFour`. -/
theorem truncCondLocationCentralFour_def (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r : ℕ) :
    truncCondLocationCentralFour n w init P r =
      truncCondLocationMoment n w init P r 4 -
        4 * truncCondLocation n w init P r * truncCondLocationMoment n w init P r 3 +
        6 * truncCondLocation n w init P r ^ 2 * truncCondLocationMoment n w init P r 2 -
        3 * truncCondLocation n w init P r ^ 4 := rfl

/-- Algebraic Pearson kurtosis of conditional duration $\beta_2(T \mid T \le r)$. -/
def truncCondDurationKurtosis (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (r : ℕ) : K :=
  truncCondDurationCentralFour n w init P r / truncCondDurationVar n w init P r ^ 2

/-- Defining equation of `truncCondDurationKurtosis`. -/
theorem truncCondDurationKurtosis_def (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r : ℕ) :
    truncCondDurationKurtosis n w init P r =
      truncCondDurationCentralFour n w init P r / truncCondDurationVar n w init P r ^ 2 := rfl

/-- Algebraic Pearson kurtosis of conditional location $\beta_2(X_T \mid T \le r)$. -/
def truncCondLocationKurtosis (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (r : ℕ) : K :=
  truncCondLocationCentralFour n w init P r / truncCondLocationVar n w init P r ^ 2

/-- Defining equation of `truncCondLocationKurtosis`. -/
theorem truncCondLocationKurtosis_def (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r : ℕ) :
    truncCondLocationKurtosis n w init P r =
      truncCondLocationCentralFour n w init P r / truncCondLocationVar n w init P r ^ 2 := rfl

/-- Field-homomorphism transfer for `truncCondMixedMoment`. -/
theorem truncCondMixedMoment_map {L : Type*} [Field L] (φ : K →+* L)
    (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ) :
    φ (truncCondMixedMoment n w init P r) = truncCondMixedMoment n (φ ∘ w) init P r := by
  rw [truncCondMixedMoment_eq_sum_div, truncCondMixedMoment_eq_sum_div, map_div₀, map_sum,
    truncExitProb_map]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_natCast, ← inducteePoly_map, Polynomial.derivative_map,
    ← Polynomial.eval_map_apply, map_one]

/-- Field-homomorphism transfer for `truncCondDurationVar`. -/
theorem truncCondDurationVar_map {L : Type*} [Field L] (φ : K →+* L)
    (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ) :
    φ (truncCondDurationVar n w init P r) = truncCondDurationVar n (φ ∘ w) init P r := by
  rw [truncCondDurationVar_eq_moment_sub_sq, truncCondDurationVar_eq_moment_sub_sq, map_sub,
    map_pow, truncCondDurationMoment_map, truncCondDuration_map]

/-- Field-homomorphism transfer for `truncCondLocationVar`. -/
theorem truncCondLocationVar_map {L : Type*} [Field L] (φ : K →+* L)
    (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ) :
    φ (truncCondLocationVar n w init P r) = truncCondLocationVar n (φ ∘ w) init P r := by
  rw [truncCondLocationVar_eq_moment_sub_sq, truncCondLocationVar_eq_moment_sub_sq, map_sub,
    map_pow, truncCondLocationMoment_map, truncCondLocation_map]

/-- Field-homomorphism transfer for `truncCondCov`. -/
theorem truncCondCov_map {L : Type*} [Field L] (φ : K →+* L)
    (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ) :
    φ (truncCondCov n w init P r) = truncCondCov n (φ ∘ w) init P r := by
  rw [truncCondCov_def, truncCondCov_def, map_sub, map_mul, truncCondMixedMoment_map,
    truncCondDuration_map, truncCondLocation_map]

/-- Field-homomorphism transfer for `truncCondDurationCentralThree`. -/
theorem truncCondDurationCentralThree_map {L : Type*} [Field L] (φ : K →+* L)
    (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ) :
    φ (truncCondDurationCentralThree n w init P r) =
      truncCondDurationCentralThree n (φ ∘ w) init P r := by
  simp only [truncCondDurationCentralThree_def, map_add, map_sub, map_mul, map_pow,
    map_ofNat, truncCondDurationMoment_map, truncCondDuration_map]

/-- Field-homomorphism transfer for `truncCondDurationCentralFour`. -/
theorem truncCondDurationCentralFour_map {L : Type*} [Field L] (φ : K →+* L)
    (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ) :
    φ (truncCondDurationCentralFour n w init P r) =
      truncCondDurationCentralFour n (φ ∘ w) init P r := by
  simp only [truncCondDurationCentralFour_def, map_add, map_sub, map_mul, map_pow,
    map_ofNat, truncCondDurationMoment_map, truncCondDuration_map]

/-- Field-homomorphism transfer for `truncCondLocationCentralThree`. -/
theorem truncCondLocationCentralThree_map {L : Type*} [Field L] (φ : K →+* L)
    (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ) :
    φ (truncCondLocationCentralThree n w init P r) =
      truncCondLocationCentralThree n (φ ∘ w) init P r := by
  simp only [truncCondLocationCentralThree_def, map_add, map_sub, map_mul, map_pow,
    map_ofNat, truncCondLocationMoment_map, truncCondLocation_map]

/-- Field-homomorphism transfer for `truncCondLocationCentralFour`. -/
theorem truncCondLocationCentralFour_map {L : Type*} [Field L] (φ : K →+* L)
    (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ) :
    φ (truncCondLocationCentralFour n w init P r) =
      truncCondLocationCentralFour n (φ ∘ w) init P r := by
  simp only [truncCondLocationCentralFour_def, map_add, map_sub, map_mul, map_pow,
    map_ofNat, truncCondLocationMoment_map, truncCondLocation_map]

/-- Field-homomorphism transfer for `truncCondDurationKurtosis`. -/
theorem truncCondDurationKurtosis_map {L : Type*} [Field L] (φ : K →+* L)
    (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ) :
    φ (truncCondDurationKurtosis n w init P r) =
      truncCondDurationKurtosis n (φ ∘ w) init P r := by
  rw [truncCondDurationKurtosis_def, truncCondDurationKurtosis_def, map_div₀, map_pow,
    truncCondDurationCentralFour_map, truncCondDurationVar_map]

/-- Field-homomorphism transfer for `truncCondLocationKurtosis`. -/
theorem truncCondLocationKurtosis_map {L : Type*} [Field L] (φ : K →+* L)
    (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ) :
    φ (truncCondLocationKurtosis n w init P r) =
      truncCondLocationKurtosis n (φ ∘ w) init P r := by
  rw [truncCondLocationKurtosis_def, truncCondLocationKurtosis_def, map_div₀, map_pow,
    truncCondLocationCentralFour_map, truncCondLocationVar_map]

end FieldDefs

section RealDefs

/-- Standardized skewness of conditional duration $\gamma_1(T \mid T \le r)$ over $\mathbb{R}$. -/
def truncCondDurationSkewness (n : ℕ) (w : ℕ → ℝ) (init : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (r : ℕ) : ℝ :=
  truncCondDurationCentralThree n w init P r / (√(truncCondDurationVar n w init P r)) ^ 3

/-- Defining equation of `truncCondDurationSkewness`. -/
theorem truncCondDurationSkewness_def (n : ℕ) (w : ℕ → ℝ) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r : ℕ) :
    truncCondDurationSkewness n w init P r =
      truncCondDurationCentralThree n w init P r /
        (√(truncCondDurationVar n w init P r)) ^ 3 := rfl

/-- Standardized skewness of conditional location $\gamma_1(X_T \mid T \le r)$ over $\mathbb{R}$. -/
def truncCondLocationSkewness (n : ℕ) (w : ℕ → ℝ) (init : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (r : ℕ) : ℝ :=
  truncCondLocationCentralThree n w init P r / (√(truncCondLocationVar n w init P r)) ^ 3

/-- Defining equation of `truncCondLocationSkewness`. -/
theorem truncCondLocationSkewness_def (n : ℕ) (w : ℕ → ℝ) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r : ℕ) :
    truncCondLocationSkewness n w init P r =
      truncCondLocationCentralThree n w init P r /
        (√(truncCondLocationVar n w init P r)) ^ 3 := rfl

/-- Conditional Pearson correlation $\rho_r = \mathrm{Cov}(T, X_T \mid T \le r) /
(\sqrt{\mathrm{Var}(T \mid T \le r)} \sqrt{\mathrm{Var}(X_T \mid T \le r)})$. -/
def truncCondCorr (n : ℕ) (w : ℕ → ℝ) (init : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (r : ℕ) : ℝ :=
  truncCondCov n w init P r /
    (√(truncCondDurationVar n w init P r) * √(truncCondLocationVar n w init P r))

/-- Defining equation of `truncCondCorr`. -/
theorem truncCondCorr_def (n : ℕ) (w : ℕ → ℝ) (init : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (r : ℕ) :
    truncCondCorr n w init P r =
      truncCondCov n w init P r /
        (√(truncCondDurationVar n w init P r) * √(truncCondLocationVar n w init P r)) := rfl

end RealDefs

end ConditionalMomentsAlgebraic

section ConditionalMeasureBridge

private lemma truncExitProb_pos_iff (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ) :
    0 < truncExitProb n w init P r ↔
      0 < (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init).real
        {ω | hittingRound P ω ≤ r} := by
  rw [truncExitProb_eq_prob_hittingRound_le n w hw_nonneg hw_sum init P r]

private lemma prod_hitProb_eq_eval_derivative (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (k : ℕ) :
    ∑ m ∈ Finset.Icc (init + k) (init + n * k),
        (k : ℝ) * (m : ℝ) * hitProb (loadedDiePMF n w hw_nonneg hw_sum) init P k m =
      (k : ℝ) * (inducteePoly n w init P k).derivative.eval 1 := by
  rw [eval_derivative_one_eq_sum_of_coeff_eq_zero _ _
      (fun m hm ↦ coeff_inducteePoly_eq_zero_of_not_mem_Icc n w init P hm),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [coeff_inducteePoly_eq_hitProb n w hw_nonneg hw_sum, mul_assoc]

/-- Conditional mixed moment $\mathbb{E}[T X_T \mid T \le r]$ equals the expectation of
`exitRoundVal P ω * exitLocation P ω` under `condDiceLaw`. -/
theorem truncCondMixedMoment_eq_cond_integral (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ) :
    truncCondMixedMoment n w init P r =
      ∫ ω, (exitRoundVal P ω : ℝ) * (exitLocation P ω : ℝ)
        ∂condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r := by
  rw [truncCondMixedMoment_eq_sum_div,
    integral_condDiceLaw_eq_div n w hw_nonneg hw_sum init P r (fun j m ↦ (j : ℝ) * (m : ℝ))]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simpa [mul_assoc] using (prod_hitProb_eq_eval_derivative n w hw_nonneg hw_sum init P k).symm

/-- Conditional second falling-factorial moment of duration matches `factorialMoment` under
`condDiceLaw`. -/
theorem truncCondDurationFactorialTwo_eq_cond_factorialMoment (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ)
    (ha : 0 < truncExitProb n w init P r) :
    truncCondDurationFactorialTwo n w init P r =
      factorialMoment (fun ω ↦ (exitRoundVal P ω : ℝ)) 2
        (condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r) := by
  have := isProbabilityMeasure_condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r
    ((truncExitProb_pos_iff n w hw_nonneg hw_sum init P r).mp ha)
  have h2 := memLp_exitRoundVal_condDiceLaw n w hw_nonneg hw_sum init P r 2
  rw [truncCondDurationFactorialTwo_eq_moment_sub, factorialMoment_two_of_memLp h2,
    truncCondDurationMoment_eq_cond_moment, truncCondDuration_eq_cond_integral, ← moment_one]

/-- Conditional second falling-factorial moment of exit location matches `factorialMoment` under
`condDiceLaw`. -/
theorem truncCondLocationFactorialTwo_eq_cond_factorialMoment (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ)
    (ha : 0 < truncExitProb n w init P r) :
    truncCondLocationFactorialTwo n w init P r =
      factorialMoment (fun ω ↦ (exitLocation P ω : ℝ)) 2
        (condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r) := by
  have := isProbabilityMeasure_condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r
    ((truncExitProb_pos_iff n w hw_nonneg hw_sum init P r).mp ha)
  have h2 := memLp_exitLocation_condDiceLaw n w hw_nonneg hw_sum init P r 2
  rw [truncCondLocationFactorialTwo_eq_moment_sub, factorialMoment_two_of_memLp h2,
    truncCondLocationMoment_eq_cond_moment, truncCondLocation_eq_cond_integral, ← moment_one]

/-- Conditional variance of duration matches `Var[(exitRoundVal P · : ℝ); condDiceLaw ...]`
whenever `0 < truncExitProb`. -/
theorem truncCondDurationVar_eq_cond_variance (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ)
    (ha : 0 < truncExitProb n w init P r) :
    truncCondDurationVar n w init P r =
      Var[fun ω ↦ (exitRoundVal P ω : ℝ);
        condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r] := by
  have := isProbabilityMeasure_condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r
    ((truncExitProb_pos_iff n w hw_nonneg hw_sum init P r).mp ha)
  have h2 := memLp_exitRoundVal_condDiceLaw n w hw_nonneg hw_sum init P r 2
  rw [truncCondDurationVar_def, truncCondDurationFactorialTwo_eq_cond_factorialMoment n w
      hw_nonneg hw_sum init P r ha,
    truncCondDuration_eq_cond_integral n w hw_nonneg hw_sum, ← moment_one,
    ← variance_eq_factorialMoment_two_add_sub_sq h2]

/-- Conditional variance of exit location matches `Var[(exitLocation P · : ℝ); condDiceLaw ...]`
whenever `0 < truncExitProb`. -/
theorem truncCondLocationVar_eq_cond_variance (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ)
    (ha : 0 < truncExitProb n w init P r) :
    truncCondLocationVar n w init P r =
      Var[fun ω ↦ (exitLocation P ω : ℝ);
        condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r] := by
  have := isProbabilityMeasure_condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r
    ((truncExitProb_pos_iff n w hw_nonneg hw_sum init P r).mp ha)
  have h2 := memLp_exitLocation_condDiceLaw n w hw_nonneg hw_sum init P r 2
  rw [truncCondLocationVar_def, truncCondLocationFactorialTwo_eq_cond_factorialMoment n w
      hw_nonneg hw_sum init P r ha,
    truncCondLocation_eq_cond_integral n w hw_nonneg hw_sum, ← moment_one,
    ← variance_eq_factorialMoment_two_add_sub_sq h2]

/-- Conditional covariance matches `cov[exitRoundVal, exitLocation; condDiceLaw ...]`
whenever `0 < truncExitProb`. -/
theorem truncCondCov_eq_cond_covariance (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ)
    (ha : 0 < truncExitProb n w init P r) :
    truncCondCov n w init P r =
      cov[fun ω ↦ (exitRoundVal P ω : ℝ), fun ω ↦ (exitLocation P ω : ℝ);
        condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r] := by
  have := isProbabilityMeasure_condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r
    ((truncExitProb_pos_iff n w hw_nonneg hw_sum init P r).mp ha)
  have hT2 := memLp_exitRoundVal_condDiceLaw n w hw_nonneg hw_sum init P r 2
  have hL2 := memLp_exitLocation_condDiceLaw n w hw_nonneg hw_sum init P r 2
  rw [truncCondCov_def, truncCondMixedMoment_eq_cond_integral n w hw_nonneg hw_sum,
    truncCondDuration_eq_cond_integral n w hw_nonneg hw_sum,
    truncCondLocation_eq_cond_integral n w hw_nonneg hw_sum, covariance_eq_sub hT2 hL2]
  simp only [Pi.mul_apply]

/-- Conditional third central moment of duration matches `centralMoment ... 3` under
`condDiceLaw`. -/
theorem truncCondDurationCentralThree_eq_cond_centralMoment (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ)
    (ha : 0 < truncExitProb n w init P r) :
    truncCondDurationCentralThree n w init P r =
      centralMoment (fun ω ↦ (exitRoundVal P ω : ℝ)) 3
        (condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r) := by
  have := isProbabilityMeasure_condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r
    ((truncExitProb_pos_iff n w hw_nonneg hw_sum init P r).mp ha)
  have h3 := memLp_exitRoundVal_condDiceLaw n w hw_nonneg hw_sum init P r 3
  rw [truncCondDurationCentralThree_def, centralMoment_three_eq h3,
    truncCondDurationMoment_eq_cond_moment, truncCondDurationMoment_eq_cond_moment,
    truncCondDuration_eq_cond_integral, ← moment_one]

/-- Conditional fourth central moment of duration matches `centralMoment ... 4` under
`condDiceLaw`. -/
theorem truncCondDurationCentralFour_eq_cond_centralMoment (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ)
    (ha : 0 < truncExitProb n w init P r) :
    truncCondDurationCentralFour n w init P r =
      centralMoment (fun ω ↦ (exitRoundVal P ω : ℝ)) 4
        (condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r) := by
  have := isProbabilityMeasure_condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r
    ((truncExitProb_pos_iff n w hw_nonneg hw_sum init P r).mp ha)
  have h4 := memLp_exitRoundVal_condDiceLaw n w hw_nonneg hw_sum init P r 4
  rw [truncCondDurationCentralFour_def, centralMoment_four_eq h4,
    truncCondDurationMoment_eq_cond_moment, truncCondDurationMoment_eq_cond_moment,
    truncCondDurationMoment_eq_cond_moment, truncCondDuration_eq_cond_integral, ← moment_one]

/-- Conditional third central moment of location matches `centralMoment ... 3` under
`condDiceLaw`. -/
theorem truncCondLocationCentralThree_eq_cond_centralMoment (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ)
    (ha : 0 < truncExitProb n w init P r) :
    truncCondLocationCentralThree n w init P r =
      centralMoment (fun ω ↦ (exitLocation P ω : ℝ)) 3
        (condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r) := by
  have := isProbabilityMeasure_condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r
    ((truncExitProb_pos_iff n w hw_nonneg hw_sum init P r).mp ha)
  have h3 := memLp_exitLocation_condDiceLaw n w hw_nonneg hw_sum init P r 3
  rw [truncCondLocationCentralThree_def, centralMoment_three_eq h3,
    truncCondLocationMoment_eq_cond_moment, truncCondLocationMoment_eq_cond_moment,
    truncCondLocation_eq_cond_integral, ← moment_one]

/-- Conditional fourth central moment of location matches `centralMoment ... 4` under
`condDiceLaw`. -/
theorem truncCondLocationCentralFour_eq_cond_centralMoment (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ)
    (ha : 0 < truncExitProb n w init P r) :
    truncCondLocationCentralFour n w init P r =
      centralMoment (fun ω ↦ (exitLocation P ω : ℝ)) 4
        (condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r) := by
  have := isProbabilityMeasure_condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r
    ((truncExitProb_pos_iff n w hw_nonneg hw_sum init P r).mp ha)
  have h4 := memLp_exitLocation_condDiceLaw n w hw_nonneg hw_sum init P r 4
  rw [truncCondLocationCentralFour_def, centralMoment_four_eq h4,
    truncCondLocationMoment_eq_cond_moment, truncCondLocationMoment_eq_cond_moment,
    truncCondLocationMoment_eq_cond_moment, truncCondLocation_eq_cond_integral, ← moment_one]

/-- Conditional standardized skewness of duration matches `standardizedSkewness` under
`condDiceLaw`. -/
theorem truncCondDurationSkewness_eq_cond (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ)
    (ha : 0 < truncExitProb n w init P r) :
    truncCondDurationSkewness n w init P r =
      standardizedSkewness (fun ω ↦ (exitRoundVal P ω : ℝ))
        (condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r) := by
  rw [truncCondDurationSkewness_def, standardizedSkewness_def,
    truncCondDurationCentralThree_eq_cond_centralMoment n w hw_nonneg hw_sum init P r ha,
    truncCondDurationVar_eq_cond_variance n w hw_nonneg hw_sum init P r ha]

/-- Conditional Pearson kurtosis of duration matches `pearsonKurtosis` under `condDiceLaw`. -/
theorem truncCondDurationKurtosis_eq_cond (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ)
    (ha : 0 < truncExitProb n w init P r) :
    truncCondDurationKurtosis n w init P r =
      pearsonKurtosis (fun ω ↦ (exitRoundVal P ω : ℝ))
        (condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r) := by
  rw [truncCondDurationKurtosis_def, pearsonKurtosis_def,
    truncCondDurationCentralFour_eq_cond_centralMoment n w hw_nonneg hw_sum init P r ha,
    truncCondDurationVar_eq_cond_variance n w hw_nonneg hw_sum init P r ha]

/-- Conditional standardized skewness of location matches `standardizedSkewness` under
`condDiceLaw`. -/
theorem truncCondLocationSkewness_eq_cond (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ)
    (ha : 0 < truncExitProb n w init P r) :
    truncCondLocationSkewness n w init P r =
      standardizedSkewness (fun ω ↦ (exitLocation P ω : ℝ))
        (condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r) := by
  rw [truncCondLocationSkewness_def, standardizedSkewness_def,
    truncCondLocationCentralThree_eq_cond_centralMoment n w hw_nonneg hw_sum init P r ha,
    truncCondLocationVar_eq_cond_variance n w hw_nonneg hw_sum init P r ha]

/-- Conditional Pearson kurtosis of location matches `pearsonKurtosis` under `condDiceLaw`. -/
theorem truncCondLocationKurtosis_eq_cond (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ)
    (ha : 0 < truncExitProb n w init P r) :
    truncCondLocationKurtosis n w init P r =
      pearsonKurtosis (fun ω ↦ (exitLocation P ω : ℝ))
        (condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r) := by
  rw [truncCondLocationKurtosis_def, pearsonKurtosis_def,
    truncCondLocationCentralFour_eq_cond_centralMoment n w hw_nonneg hw_sum init P r ha,
    truncCondLocationVar_eq_cond_variance n w hw_nonneg hw_sum init P r ha]

/-- Conditional correlation `truncCondCorr` equals `ProbabilityTheory.pearsonCorr` between
`exitRoundVal P` and `exitLocation P` under `condDiceLaw`. -/
theorem truncCondCorr_eq_cond_pearsonCorr (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ)
    (ha : 0 < truncExitProb n w init P r) :
    truncCondCorr n w init P r =
      pearsonCorr (fun ω ↦ (exitRoundVal P ω : ℝ)) (fun ω ↦ (exitLocation P ω : ℝ))
        (condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r) := by
  rw [truncCondCorr_def, pearsonCorr_def,
    truncCondCov_eq_cond_covariance n w hw_nonneg hw_sum init P r ha,
    truncCondDurationVar_eq_cond_variance n w hw_nonneg hw_sum init P r ha,
    truncCondLocationVar_eq_cond_variance n w hw_nonneg hw_sum init P r ha]

/-- Cauchy--Schwarz bound `|truncCondCorr n w init P r| ≤ 1` for the conditional correlation. -/
theorem abs_truncCondCorr_le_one (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ)
    (ha : 0 < truncExitProb n w init P r) :
    |truncCondCorr n w init P r| ≤ 1 := by
  rw [truncCondCorr_eq_cond_pearsonCorr n w hw_nonneg hw_sum init P r ha]
  have := isFiniteMeasure_condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r
  exact abs_pearsonCorr_le_one
    (memLp_exitRoundVal_condDiceLaw n w hw_nonneg hw_sum init P r 2)
    (memLp_exitLocation_condDiceLaw n w hw_nonneg hw_sum init P r 2)

/-- Skewness--kurtosis inequality `γ₁² + 1 ≤ β₂` for conditional duration whenever
`0 < truncCondDurationVar`. -/
theorem sq_truncCondDurationSkewness_add_one_le_kurtosis (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ)
    (ha : 0 < truncExitProb n w init P r)
    (hv : 0 < truncCondDurationVar n w init P r) :
    truncCondDurationSkewness n w init P r ^ 2 + 1 ≤
      truncCondDurationKurtosis n w init P r := by
  have := isProbabilityMeasure_condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r
    ((truncExitProb_pos_iff n w hw_nonneg hw_sum init P r).mp ha)
  rw [truncCondDurationSkewness_eq_cond n w hw_nonneg hw_sum init P r ha,
    truncCondDurationKurtosis_eq_cond n w hw_nonneg hw_sum init P r ha]
  rw [truncCondDurationVar_eq_cond_variance n w hw_nonneg hw_sum init P r ha] at hv
  exact sq_standardizedSkewness_add_one_le_pearsonKurtosis
    (memLp_exitRoundVal_condDiceLaw n w hw_nonneg hw_sum init P r 4) hv

/-- Skewness--kurtosis inequality `γ₁² + 1 ≤ β₂` for conditional exit location whenever
`0 < truncCondLocationVar`. -/
theorem sq_truncCondLocationSkewness_add_one_le_kurtosis (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ)
    (ha : 0 < truncExitProb n w init P r)
    (hv : 0 < truncCondLocationVar n w init P r) :
    truncCondLocationSkewness n w init P r ^ 2 + 1 ≤
      truncCondLocationKurtosis n w init P r := by
  have := isProbabilityMeasure_condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r
    ((truncExitProb_pos_iff n w hw_nonneg hw_sum init P r).mp ha)
  rw [truncCondLocationSkewness_eq_cond n w hw_nonneg hw_sum init P r ha,
    truncCondLocationKurtosis_eq_cond n w hw_nonneg hw_sum init P r ha]
  rw [truncCondLocationVar_eq_cond_variance n w hw_nonneg hw_sum init P r ha] at hv
  exact sq_standardizedSkewness_add_one_le_pearsonKurtosis
    (memLp_exitLocation_condDiceLaw n w hw_nonneg hw_sum init P r 4) hv

end ConditionalMeasureBridge

section WorkedMoments

private lemma eval_deriv_one_two_standard_prime :
    (inducteePoly 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 1).derivative.eval 1 = 5 / 3 ∧
      (inducteePoly 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 2).derivative.eval 1 = 47 / 36 := by
  constructor
  · rw [inducteePoly_standard_prime_one]
    simp only [Polynomial.derivative_add, Polynomial.derivative_C_mul_X_pow, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
      mul_one]
    norm_num
  · rw [inducteePoly_standard_prime_two]
    simp only [Polynomial.derivative_add, Polynomial.derivative_C_mul_X_pow, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
      mul_one]
    norm_num

private lemma truncCondDurationMoment_standard_prime_one (k : ℕ) :
    truncCondDurationMoment 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 1 k = 1 := by
  rw [truncCondDurationMoment_def, truncExitProb_standard_prime_one,
    show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton, inducteePoly_standard_prime_one]
  simp only [Nat.cast_one, one_pow, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_one]
  norm_num

/-- At $R = 1$, conditional duration is deterministic at $1$, so $\mathrm{Var}_1(T) = 0$. -/
theorem truncCondDurationVar_standard_prime_one :
    truncCondDurationVar 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 1 = 0 := by
  rw [truncCondDurationVar_eq_moment_sub_sq, truncCondDurationMoment_standard_prime_one 2,
    truncCondDuration_standard_prime_one]
  norm_num

/-- Exact conditional second moment of location at $R = 1$: $\mathbb{E}_1[X_T^2] = 38 / 3$. -/
theorem truncCondLocationMoment_two_standard_prime_one :
    truncCondLocationMoment 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 1 2 = 38 / 3 := by
  rw [truncCondLocationMoment_def, truncExitProb_standard_prime_one,
    show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton,
    show Finset.Icc (0 + 1) (0 + 6 * 1) = {1, 2, 3, 4, 5, 6} by decide,
    inducteePoly_standard_prime_one]
  simp only [Nat.cast_ofNat, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton,
    Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
  norm_num

/-- Exact conditional variance of location at $R = 1$: $\mathrm{Var}_1(X_T) = 14 / 9$. -/
theorem truncCondLocationVar_standard_prime_one :
    truncCondLocationVar 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 1 = 14 / 9 := by
  rw [truncCondLocationVar_eq_moment_sub_sq, truncCondLocationMoment_two_standard_prime_one,
    truncCondLocation_standard_prime_one]
  norm_num

/-- Exact conditional covariance $\mathrm{Cov}_1(T, X_T) = 0$ at $R = 1$. -/
theorem truncCondCov_standard_prime_one :
    truncCondCov 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 1 = 0 := by
  rw [truncCondCov_def, truncCondMixedMoment_eq_sum_div, truncExitProb_standard_prime_one,
    truncCondDuration_standard_prime_one, truncCondLocation_standard_prime_one,
    show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton, Nat.cast_one, one_mul,
    eval_deriv_one_two_standard_prime.1]
  norm_num

/-- Exact conditional correlation $\rho_1 = 0$ at $R = 1$. -/
theorem truncCondCorr_standard_prime_one :
    truncCondCorr 6 (fun _ ↦ (1 / 6 : ℝ)) 0 Nat.Prime 1 = 0 := by
  have hcov : truncCondCov 6 (fun _ ↦ (1 / 6 : ℝ)) 0 Nat.Prime 1 = 0 := by
    have hr := truncCondCov_map (Rat.castHom ℝ) 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 1
    have hfn : (Rat.castHom ℝ ∘ fun _ : ℕ ↦ (1 / 6 : ℚ)) = fun _ ↦ (1 / 6 : ℝ) := by
      ext _; simp
    rw [hfn, truncCondCov_standard_prime_one, map_zero] at hr
    exact hr.symm
  rw [truncCondCorr_def, hcov, zero_div]

private lemma sum_Icc_coeff_inductee_one (k : ℕ) :
    ∑ m ∈ (Finset.Icc (0 + 1) (0 + 6 * 1) : Finset ℕ),
        (m : ℚ) ^ k * (inducteePoly 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 1).coeff m =
      (1 / 6 : ℚ) * ((2 : ℚ) ^ k + (3 : ℚ) ^ k + (5 : ℚ) ^ k) := by
  rw [show Finset.Icc (0 + 1) (0 + 6 * 1) = ({1, 2, 3, 4, 5, 6} : Finset ℕ) by decide,
    inducteePoly_standard_prime_one]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton,
    Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
  norm_num
  ring

private lemma sum_Icc_coeff_inductee_two (k : ℕ) :
    ∑ m ∈ (Finset.Icc (0 + 2) (0 + 6 * 2) : Finset ℕ),
        (m : ℚ) ^ k * (inducteePoly 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 2).coeff m =
      (1 / 36 : ℚ) * (2 : ℚ) ^ k + (1 / 36 : ℚ) * (3 : ℚ) ^ k + (1 / 18 : ℚ) * (5 : ℚ) ^ k +
        (1 / 12 : ℚ) * (7 : ℚ) ^ k + (1 / 36 : ℚ) * (11 : ℚ) ^ k := by
  rw [show Finset.Icc (0 + 2) (0 + 6 * 2) =
      ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} : Finset ℕ) by decide,
    inducteePoly_standard_prime_two]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton,
    Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
  norm_num
  ring

/-- Exact third and fourth conditional central moments of exit location at $R = 1$:
$c_3(X_T) = 20 / 27$ and $c_4(X_T) = 98 / 27$. -/
theorem truncCondLocation_central_standard_prime_one :
    truncCondLocationCentralThree 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 1 = 20 / 27 ∧
      truncCondLocationCentralFour 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 1 = 98 / 27 := by
  have hm3 : truncCondLocationMoment 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 1 3 = 160 / 3 := by
    rw [truncCondLocationMoment_def, truncExitProb_standard_prime_one,
      show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton, sum_Icc_coeff_inductee_one]
    norm_num
  have hm4 : truncCondLocationMoment 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 1 4 = 722 / 3 := by
    rw [truncCondLocationMoment_def, truncExitProb_standard_prime_one,
      show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton, sum_Icc_coeff_inductee_one]
    norm_num
  constructor
  · rw [truncCondLocationCentralThree_def, hm3, truncCondLocation_standard_prime_one,
      truncCondLocationMoment_two_standard_prime_one]
    norm_num
  · rw [truncCondLocationCentralFour_def, hm4, hm3, truncCondLocation_standard_prime_one,
      truncCondLocationMoment_two_standard_prime_one]
    norm_num

private lemma truncCondDurationMoment_standard_prime_two_vals :
    truncCondDurationMoment 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 2 2 = 25 / 13 ∧
      truncCondDurationMoment 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 2 3 = 41 / 13 ∧
      truncCondDurationMoment 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 2 4 = 73 / 13 := by
  have hev1 : (inducteePoly 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 1).eval 1 = 1 / 2 := by
    rw [inducteePoly_standard_prime_one]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, one_pow, mul_one]
    norm_num
  have hev2 : (inducteePoly 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 2).eval 1 = 2 / 9 := by
    rw [inducteePoly_standard_prime_two]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, one_pow, mul_one]
    norm_num
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [truncCondDurationMoment_def, truncExitProb_standard_prime_two,
        show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide), hev1, hev2]
      norm_num

/-- Exact conditional duration moments at $R = 2$:
$\mathbb{E}_2[T^2] = 25/13$, $\mathrm{Var}_2(T) = 36/169$,
$c_3(T) = 180/2197$, and $c_4(T) = 2196/28561$. -/
theorem truncCondDuration_moments_standard_prime_two :
    truncCondDurationMoment 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 2 2 = 25 / 13 ∧
      truncCondDurationVar 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 2 = 36 / 169 ∧
      truncCondDurationCentralThree 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 2 = 180 / 2197 ∧
      truncCondDurationCentralFour 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 2 = 2196 / 28561 := by
  obtain ⟨hm2, hm3, hm4⟩ := truncCondDurationMoment_standard_prime_two_vals
  refine ⟨hm2, ?_, ?_, ?_⟩
  · rw [truncCondDurationVar_eq_moment_sub_sq, hm2, truncCondDuration_standard_prime_two]
    norm_num
  · rw [truncCondDurationCentralThree_def, hm3, hm2, truncCondDuration_standard_prime_two]
    norm_num
  · rw [truncCondDurationCentralFour_def, hm4, hm3, hm2, truncCondDuration_standard_prime_two]
    norm_num

private lemma truncCondLocationMoment_standard_prime_two_vals :
    truncCondLocationMoment 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 2 2 = 43 / 2 ∧
      truncCondLocationMoment 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 2 3 = 3605 / 26 ∧
      truncCondLocationMoment 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 2 4 = 27523 / 26 := by
  have hev : ∀ k, truncCondLocationMoment 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 2 k =
      ((1 / 6 : ℚ) * ((2 : ℚ) ^ k + (3 : ℚ) ^ k + (5 : ℚ) ^ k) +
        ((1 / 36 : ℚ) * (2 : ℚ) ^ k + (1 / 36 : ℚ) * (3 : ℚ) ^ k +
          (1 / 18 : ℚ) * (5 : ℚ) ^ k + (1 / 12 : ℚ) * (7 : ℚ) ^ k +
          (1 / 36 : ℚ) * (11 : ℚ) ^ k)) / (13 / 18) := by
    intro k
    rw [truncCondLocationMoment_def, truncExitProb_standard_prime_two,
      show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide),
      sum_Icc_coeff_inductee_one, sum_Icc_coeff_inductee_two]
  refine ⟨?_, ?_, ?_⟩ <;> · rw [hev]; norm_num

/-- Exact conditional location variance, higher central moments, mixed moment, and covariance
at $R = 2$: $\mathbb{E}_2[X_T^2] = 43/2$, $\mathrm{Var}_2(X_T) = 3085/676$,
$\mathbb{E}_2[T X_T] = 77/13$, $\mathrm{Cov}_2 = 183/338$,
$c_3(X_T) = 55413/4394$, and $c_4(X_T) = 45876601/456976$. -/
theorem truncCondLocation_and_cov_standard_prime_two :
    truncCondLocationMoment 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 2 2 = 43 / 2 ∧
      truncCondLocationVar 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 2 = 3085 / 676 ∧
      truncCondMixedMoment 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 2 = 77 / 13 ∧
      truncCondCov 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 2 = 183 / 338 ∧
      truncCondLocationCentralThree 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 2 = 55413 / 4394 ∧
      truncCondLocationCentralFour 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 2 = 45876601 / 456976 := by
  obtain ⟨hm2, hm3, hm4⟩ := truncCondLocationMoment_standard_prime_two_vals
  have hmix : truncCondMixedMoment 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 2 = 77 / 13 := by
    rw [truncCondMixedMoment_eq_sum_div, truncExitProb_standard_prime_two,
      show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide),
      eval_deriv_one_two_standard_prime.1, eval_deriv_one_two_standard_prime.2]
    norm_num
  refine ⟨hm2, ?_, hmix, ?_, ?_, ?_⟩
  · rw [truncCondLocationVar_eq_moment_sub_sq, hm2, truncCondLocation_standard_prime_two]
    norm_num
  · rw [truncCondCov_def, hmix, truncCondDuration_standard_prime_two,
      truncCondLocation_standard_prime_two]
    norm_num
  · rw [truncCondLocationCentralThree_def, hm3, hm2, truncCondLocation_standard_prime_two]
    norm_num
  · rw [truncCondLocationCentralFour_def, hm4, hm3, hm2, truncCondLocation_standard_prime_two]
    norm_num

end WorkedMoments

end

end Papers.arxiv_2302_00143
