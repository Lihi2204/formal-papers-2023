module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Quesne,
   "Rational extensions of an oscillator-shaped quantum well potential in a position-dependent mass
   background", arXiv:2309.11364 (rat-ext-PDM-1-copie.tex; Phys. Scr. 98 (2023) 125264),
   https://arxiv.org/abs/2309.11364.
   Original paper copyright (c) 2023 C. Quesne, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   copyright holder is implied. See README.md. -/

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiHilbertBasis
public import PaperLib.Analysis.OrthogonalPolynomials.MultiIndexed.Jacobi

import PaperLib.Analysis.OrthogonalPolynomials.JacobiShift
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# $X_1$-Jacobi Exceptional Orthogonal Polynomials

Formalizes the Gómez-Ullate–Kamran–Milson (2009) $X_1$-Jacobi exceptional orthogonal polynomials
$\hat{P}_{n+1}^{(\alpha,\beta)}(z) \in \mathbb{R}[X]$, their Darboux bridge to the Odake–Sasaki
multi-indexed Jacobi family at $D = (\{1\}, \emptyset)$, exact degree $n + 1$, backward Darboux
shift, second-order Fuchsian differential equation, two-term classical Jacobi expansion, reflection
symmetry, orthogonality and exact $L^2$ squared norm against
$w_{\hat{P}}^{(\alpha,\beta)}(x) = (1 - x)^\alpha (1 + x)^\beta (x - c)^{-2}$ on $(-1, 1)$, and
completeness in $L^2((-1, 1), w_{\hat{P}}^{(\alpha,\beta)}(x)\,dx)$.

## Main declarations

* Pole & polynomial definitions: `x1JacobiPole`, `x1JacobiPole_def`, `x1JacobiPole_swap`,
  `one_lt_abs_x1JacobiPole`, `sub_x1JacobiPole_ne_zero`, `x1JacobiPoly`, `x1JacobiPoly_def`,
  `x1JacobiPoly_zero`, `x1JacobiPolyAlt`, `x1JacobiPolyAlt_def`.
* Multi-indexed Jacobi bridge: `multiIndexedJacobiDenomPoly_xOne_eq`,
  `multiIndexedJacobiPoly_xOne_eq_x1JacobiPoly`.
* Degree & leading coefficient: `degree_x1JacobiPoly_le`, `natDegree_x1JacobiPoly_le`,
  `coeff_x1JacobiPoly_succ`, `x1JacobiPoly_ne_zero`, `natDegree_x1JacobiPoly`,
  `degree_x1JacobiPoly`.
* Backward Darboux shift, ODE & two-term representation: `x1JacobiPoly_backward_shift`,
  `x1JacobiPoly_ode`, `eq_zero_of_x1Jacobi_ode_of_natDegree_le`, `x1JacobiPoly_eq_gkm`,
  `x1JacobiPoly_comp_neg_X`, `x1JacobiPoly_eval_neg`.
* Weight, orthogonality, $L^2$ norm & completeness: `x1JacobiWeight`, `x1JacobiWeight_def`,
  `x1JacobiWeight_neg`, `x1JacobiWeight_pos`, `intervalIntegrable_x1JacobiWeight_mul`,
  `integral_x1JacobiWeight_mul_x1JacobiPoly_eq`, `integral_x1JacobiPoly_mul_eq_zero`,
  `integral_x1JacobiPoly_sq`, `x1JacobiPoly_flag_functional`,
  `exists_linear_comb_x1JacobiPoly_of_flag`, `exists_linear_comb_x1JacobiPoly_sq_mul`,
  `ae_eq_zero_on_Ioo_of_forall_integral_x1JacobiPoly_mul_eq_zero`.
* Concrete witness ($\alpha = 3/2$, $\beta = 9/2$): `x1JacobiPole_three_halves_nine_halves`,
  `x1JacobiPoly_three_halves_nine_halves_zero`, `x1JacobiPoly_three_halves_nine_halves_one`,
  `integral_x1JacobiPoly_three_halves_nine_halves_zero_sq`.

## Source correspondence

* `rat-ext-PDM-1-copie.tex`, Section 3 (`arXiv:2309.11364`):
  - `\label{eq:cal-N}` (eq. (3.4)) and discussion of $\hat{P}_{n+1}^{(\alpha,\beta)}(z)$,
    positive-definite weight $(1 - x)^\alpha (1 + x)^\beta
    (x - (\beta + \alpha)/(\beta - \alpha))^{-2}\,dx$, orthogonality, completeness, and
    alternative normalization $\hat{P}_{1,n+1}^{(\alpha,\beta)}(z)$: `x1JacobiPole` through
    `ae_eq_zero_on_Ioo_of_forall_integral_x1JacobiPoly_mul_eq_zero`.
  - `\label{eq:pot-ext}` (eq. (3.7)) parameter specialization ($\omega = a = 1$, $b = 3$,
    $\{\alpha, \beta\} = \{3/2, 9/2\}$): `x1JacobiPole_three_halves_nine_halves` through
    `integral_x1JacobiPoly_three_halves_nine_halves_zero_sq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped Nat

namespace Papers.arxiv_2309_11364

open Polynomial

section Definitions

/-- Rational pole location $c(\alpha, \beta) = (\beta + \alpha) / (\beta - \alpha)$ of the
$X_1$-Jacobi weight and denominator polynomial. -/
noncomputable def x1JacobiPole (α β : ℝ) : ℝ :=
  (β + α) / (β - α)

/-- Definitional expansion of `x1JacobiPole`. -/
theorem x1JacobiPole_def (α β : ℝ) : x1JacobiPole α β = (β + α) / (β - α) :=
  (rfl)

/-- Antisymmetry of `x1JacobiPole` under swapping $\alpha$ and $\beta$. -/
theorem x1JacobiPole_swap (α β : ℝ) : x1JacobiPole β α = -x1JacobiPole α β := by
  rw [x1JacobiPole_def, x1JacobiPole_def, add_comm α β, show α - β = -(β - α) by ring, div_neg]

/-- For $0 < \alpha$, $0 < \beta$, and $\alpha \ne \beta$, the pole `x1JacobiPole α β` lies
strictly outside $[-1, 1]$. -/
theorem one_lt_abs_x1JacobiPole {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≠ β) :
    1 < |x1JacobiPole α β| := by
  rw [x1JacobiPole_def, abs_div, one_lt_div (abs_pos.mpr (sub_ne_zero.mpr hαβ.symm)),
    abs_of_pos (by linarith : 0 < β + α)]
  rcases lt_or_gt_of_ne hαβ with hlt | hgt
  · rw [abs_of_pos (by linarith : 0 < β - α)]; linarith
  · rw [abs_of_neg (by linarith : β - α < 0)]; linarith

/-- For $0 < \alpha$, $0 < \beta$, and $\alpha \ne \beta$,
$x - \mathrm{x1JacobiPole}\,\alpha\,\beta$ has no zeros on $[-1, 1]$. -/
theorem sub_x1JacobiPole_ne_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≠ β) {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) : x - x1JacobiPole α β ≠ 0 := by
  intro h0
  have heq : x1JacobiPole α β = x := by linarith
  have habs : |x1JacobiPole α β| ≤ 1 := heq ▸ abs_le.mpr hx
  linarith [one_lt_abs_x1JacobiPole hα hβ hαβ]

/-- The $(n + 1)$-st degree Gómez-Ullate–Kamran–Milson $X_1$-Jacobi exceptional orthogonal
polynomial $\hat{P}_{n+1}^{(\alpha,\beta)}(X) \in \mathbb{R}[X]$ (for $n \ge 0$). -/
noncomputable def x1JacobiPoly (α β : ℝ) (n : ℕ) : ℝ[X] :=
  C (-(1 / (2 * (β + n)))) *
    ((1 + X) * (X - C (x1JacobiPole α β)) * (jacobiPoly ℝ (α - 1) (β + 1) n).derivative +
      (C (β + 1) * (X - C (x1JacobiPole α β)) - (1 + X)) * jacobiPoly ℝ (α - 1) (β + 1) n)

/-- Definitional expansion of `x1JacobiPoly`. -/
theorem x1JacobiPoly_def (α β : ℝ) (n : ℕ) :
    x1JacobiPoly α β n =
      C (-(1 / (2 * (β + n)))) *
        ((1 + X) * (X - C (x1JacobiPole α β)) * (jacobiPoly ℝ (α - 1) (β + 1) n).derivative +
          (C (β + 1) * (X - C (x1JacobiPole α β)) - (1 + X)) *
            jacobiPoly ℝ (α - 1) (β + 1) n) :=
  (rfl)

private lemma poly_eq_of_eval_eq {P Q : ℝ[X]} (h : ∀ x : ℝ, P.eval x = Q.eval x) : P = Q :=
  sub_eq_zero.mp <| Polynomial.eq_zero_of_infinite_isRoot (P - Q) <|
    Set.infinite_univ.mono fun x _ ↦ by
      simp only [Set.mem_ofPred_eq, IsRoot, eval_sub, sub_eq_zero]; exact h x

/-- Ground-state ($n = 0$, degree $1$) $X_1$-Jacobi polynomial: for $\beta \ne \alpha$ and
$\beta \ne 0$, $\hat{P}_1^{(\alpha,\beta)}(X) = -\frac{1}{2}(X - c) + \frac{1}{\beta - \alpha}$. -/
theorem x1JacobiPoly_zero {α β : ℝ} (hβα : β ≠ α) (hβ : β ≠ 0) :
    x1JacobiPoly α β 0 =
      C (-(1 / 2)) * (X - C (x1JacobiPole α β)) + C (1 / (β - α)) := by
  have hsub : β - α ≠ 0 := sub_ne_zero.mpr hβα
  rw [x1JacobiPoly_def, jacobiPoly_zero, derivative_one, mul_zero, zero_add, mul_one,
    Nat.cast_zero, add_zero]
  refine poly_eq_of_eval_eq fun x ↦ ?_
  simp only [eval_add, eval_sub, eval_mul, eval_one, eval_X, eval_C, x1JacobiPole_def]
  field_simp [hsub, hβ]
  ring

/-- Alternative normalization $\hat{P}_{1,n+1}^{(\alpha,\beta)}(X) =
\frac{(\alpha + n)(\beta - \alpha)}{\alpha + n + 1} \hat{P}_{n+1}^{(\alpha,\beta)}(X)$ used in
Gómez-Ullate–Kasman–Kuijlaars–Milson (2013), Liaw–Littlejohn–Stewart–Wicks (2016), and
Bonneux (2019). -/
noncomputable def x1JacobiPolyAlt (α β : ℝ) (n : ℕ) : ℝ[X] :=
  C ((α + n) * (β - α) / (α + n + 1)) * x1JacobiPoly α β n

/-- Definitional expansion of `x1JacobiPolyAlt`. -/
theorem x1JacobiPolyAlt_def (α β : ℝ) (n : ℕ) :
    x1JacobiPolyAlt α β n = C ((α + n) * (β - α) / (α + n + 1)) * x1JacobiPoly α β n :=
  (rfl)

end Definitions

section MultiIndexedBridge

private lemma jacobiPoly_one_x1Seed {α β : ℝ} (hβα : β ≠ α) :
    jacobiPoly ℝ (α - 1) (-(β + 1)) 1 =
      C (-((β - α) / 2)) * (X - C (x1JacobiPole α β)) := by
  have hsub : β - α ≠ 0 := sub_ne_zero.mpr hβα
  rw [jacobiPoly_one]
  refine poly_eq_of_eval_eq fun x ↦ ?_
  simp only [eval_add, eval_sub, eval_mul, eval_X, eval_C, x1JacobiPole_def]
  field_simp [hsub]
  ring

/-- Specialization of the Odake–Sasaki denominator polynomial `multiIndexedJacobiDenomPoly` at
$g = \alpha - 1/2$, $h = \beta + 3/2$, and $D = (\{1\}, \emptyset)$ to `x1JacobiPole α β`. -/
theorem multiIndexedJacobiDenomPoly_xOne_eq {α β : ℝ} (hβα : β ≠ α) :
    multiIndexedJacobiDenomPoly (α - 1 / 2) (β + 3 / 2) ⟨{1}, ∅⟩ =
      C (-((β - α) / 2)) * (X - C (x1JacobiPole α β)) := by
  rw [multiIndexedJacobiDenomPoly_xOne, show α - 1 / 2 - 1 / 2 = α - 1 by ring,
    show 1 / 2 - (β + 3 / 2) = -(β + 1) by ring, jacobiPoly_one_x1Seed hβα]

/-- Exact scalar proportionality between Odake–Sasaki's `multiIndexedJacobiPoly` at
$D = (\{1\}, \emptyset)$ and `x1JacobiPoly` whenever $\beta \ne \alpha$ and
$\beta + n \ne 0$. -/
theorem multiIndexedJacobiPoly_xOne_eq_x1JacobiPoly {α β : ℝ} {n : ℕ} (hβα : β ≠ α)
    (hβn : β + (n : ℝ) ≠ 0) :
    multiIndexedJacobiPoly (α - 1 / 2) (β + 3 / 2) ⟨{1}, ∅⟩ n =
      C ((β - α) * (β + n) / 2) * x1JacobiPoly α β n := by
  rw [multiIndexedJacobiPoly_xOne, x1JacobiPoly_def,
    show α - 1 / 2 - 1 / 2 = α - 1 by ring,
    show β + 3 / 2 - 1 / 2 = β + 1 by ring,
    show 1 / 2 - (β + 3 / 2) = -(β + 1) by ring,
    jacobiPoly_one_x1Seed hβα,
    show (C (-((β - α) / 2)) * (X - C (x1JacobiPole α β)) : ℝ[X]).derivative =
      C (-((β - α) / 2)) by
      rw [derivative_C_mul, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one]]
  set P := jacobiPoly ℝ (α - 1) (β + 1) n
  refine poly_eq_of_eval_eq fun x ↦ ?_
  simp only [eval_add, eval_sub, eval_mul, eval_one, eval_X, eval_C]
  field_simp [hβn]
  ring

end MultiIndexedBridge

section DegreeAndLeadingCoeff

/-- Natural degree upper bound `natDegree (x1JacobiPoly α β n) ≤ n + 1`. -/
theorem natDegree_x1JacobiPoly_le (α β : ℝ) (n : ℕ) :
    (x1JacobiPoly α β n).natDegree ≤ n + 1 := by
  rw [x1JacobiPoly_def]
  set c := x1JacobiPole α β
  set P := jacobiPoly ℝ (α - 1) (β + 1) n
  have hP : P.natDegree ≤ n := natDegree_jacobiPoly_le ℝ (α - 1) (β + 1) n
  have hquad : ((1 + X) * (X - C c) : ℝ[X]).natDegree ≤ 2 := by
    refine natDegree_mul_le.trans ?_
    have h1 : (1 + X : ℝ[X]).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) (by simp))
    have h2 : (X - C c).natDegree ≤ 1 := by rw [natDegree_X_sub_C]
    omega
  have hlin : (C (β + 1) * (X - C c) - (1 + X)).natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_sub_C])
    · exact (natDegree_add_le _ _).trans (max_le (by simp) (by simp))
  have ht1 : ((1 + X) * (X - C c) * P.derivative).natDegree ≤ n + 1 := by
    rcases eq_or_ne P.natDegree 0 with hd | hd
    · rw [eq_C_of_natDegree_eq_zero hd, derivative_C, mul_zero]; simp
    · have hd' := natDegree_derivative_le P
      exact natDegree_mul_le.trans (by omega)
  have ht2 : ((C (β + 1) * (X - C c) - (1 + X)) * P).natDegree ≤ n + 1 :=
    natDegree_mul_le.trans (by omega)
  exact (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le ht1 ht2))

/-- Degree upper bound `degree (x1JacobiPoly α β n) ≤ n + 1` in `WithBot ℕ`. -/
theorem degree_x1JacobiPoly_le (α β : ℝ) (n : ℕ) :
    (x1JacobiPoly α β n).degree ≤ ((n + 1 : ℕ) : WithBot ℕ) :=
  degree_le_natDegree.trans (WithBot.coe_le_coe.mpr (natDegree_x1JacobiPoly_le α β n))

private lemma coeff_X_sq_mul_deriv (R : ℝ[X]) (d : ℕ) :
    (X ^ 2 * R.derivative).coeff (d + 1) = (d : ℝ) * R.coeff d := by
  cases d with
  | zero => simp [coeff_X_pow_mul']
  | succ k =>
    rw [show k + 1 + 1 = k + 2 by omega, coeff_X_pow_mul',
      ite_eq_left (by omega : 2 ≤ k + 2), show k + 2 - 2 = k by omega, coeff_derivative]
    push_cast; ring

/-- Exact coefficient of $X^{n+1}$ in `x1JacobiPoly α β n` for $\beta + n \ne 0$:
$\mathrm{coeff}(\hat{P}_{n+1}^{(\alpha,\beta)}, n + 1) =
-\frac{1}{2} \mathrm{coeff}(P_n^{(\alpha,\beta)}, n)$. -/
theorem coeff_x1JacobiPoly_succ {α β : ℝ} {n : ℕ} (hβn : β + (n : ℝ) ≠ 0) :
    (x1JacobiPoly α β n).coeff (n + 1) = -(1 / 2) * (jacobiPoly ℝ α β n).coeff n := by
  set c := x1JacobiPole α β
  set P := jacobiPoly ℝ (α - 1) (β + 1) n
  have hP : P.natDegree ≤ n := natDegree_jacobiPoly_le ℝ (α - 1) (β + 1) n
  have hP1 : P.coeff (n + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hP2 : P.coeff (n + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hexp : (1 + X) * (X - C c) * P.derivative + (C (β + 1) * (X - C c) - (1 + X)) * P =
      X ^ 2 * P.derivative + C (1 - c) * (X * P.derivative) - C c * P.derivative +
        C β * (X * P) - C ((β + 1) * c + 1) * P := by
    simp only [map_add, map_sub, map_mul, map_one]; ring
  rw [x1JacobiPoly_def, show (1 + X) * (X - C (x1JacobiPole α β)) * P.derivative +
    (C (β + 1) * (X - C (x1JacobiPole α β)) - (1 + X)) * P = _ from hexp]
  simp only [coeff_C_mul, coeff_sub, coeff_add, coeff_X_sq_mul_deriv, coeff_X_mul,
    coeff_derivative, hP1, show n + 1 + 1 = n + 2 by omega, hP2, zero_mul, mul_zero, add_zero,
    sub_zero]
  have hlc : P.coeff n = (jacobiPoly ℝ α β n).coeff n := by
    dsimp only [P]
    rw [coeff_jacobiPoly_self, coeff_jacobiPoly_self,
      show α - 1 + (β + 1) + 2 * (n : ℝ) = α + β + 2 * (n : ℝ) by ring]
  rw [hlc]
  field_simp [hβn]
  ring

/-- Non-vanishing of `x1JacobiPoly α β n` for $-1 < \alpha + \beta$ and $\beta + n \ne 0$. -/
theorem x1JacobiPoly_ne_zero {α β : ℝ} (hαβ : -1 < α + β) {n : ℕ} (hβn : β + (n : ℝ) ≠ 0) :
    x1JacobiPoly α β n ≠ 0 := by
  intro hz
  have hc := coeff_x1JacobiPoly_succ (α := α) hβn
  rw [hz, coeff_zero] at hc
  have hreg : ∀ k < n, (k : ℝ) + n + α + β + 1 ≠ 0 := fun k hk ↦ by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    linarith [Nat.cast_nonneg (α := ℝ) k]
  exact mul_ne_zero (by norm_num : -(1 / 2 : ℝ) ≠ 0)
    (coeff_jacobiPoly_self_ne_zero α β n hreg) hc.symm

/-- Exact natural degree `natDegree (x1JacobiPoly α β n) = n + 1` for $-1 < \alpha + \beta$ and
$\beta + n \ne 0$. -/
theorem natDegree_x1JacobiPoly {α β : ℝ} (hαβ : -1 < α + β) {n : ℕ} (hβn : β + (n : ℝ) ≠ 0) :
    (x1JacobiPoly α β n).natDegree = n + 1 := by
  refine le_antisymm (natDegree_x1JacobiPoly_le α β n) (le_natDegree_of_ne_zero ?_)
  rw [coeff_x1JacobiPoly_succ hβn]
  have hreg : ∀ k < n, (k : ℝ) + n + α + β + 1 ≠ 0 := fun k hk ↦ by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    linarith [Nat.cast_nonneg (α := ℝ) k]
  exact mul_ne_zero (by norm_num : -(1 / 2 : ℝ) ≠ 0)
    (coeff_jacobiPoly_self_ne_zero α β n hreg)

/-- Exact degree `degree (x1JacobiPoly α β n) = n + 1` in `WithBot ℕ` for $-1 < \alpha + \beta$
and $\beta + n \ne 0$. -/
theorem degree_x1JacobiPoly {α β : ℝ} (hαβ : -1 < α + β) {n : ℕ} (hβn : β + (n : ℝ) ≠ 0) :
    (x1JacobiPoly α β n).degree = ((n + 1 : ℕ) : WithBot ℕ) := by
  rw [degree_eq_natDegree (x1JacobiPoly_ne_zero hαβ hβn), natDegree_x1JacobiPoly hαβ hβn]

end DegreeAndLeadingCoeff

section DifferentialEquationAndSymmetry

/-- **Backward Darboux shift identity** for $X_1$-Jacobi polynomials ($\beta \ne \alpha$,
$\beta + n \ne 0$):
$(1 - X)(\hat{P}_{n+1}^{(\alpha,\beta)})' - \alpha \hat{P}_{n+1}^{(\alpha,\beta)} =
\frac{n + \alpha + 1}{2} (X - c) P_n^{(\alpha - 1, \beta + 1)}$. -/
theorem x1JacobiPoly_backward_shift {α β : ℝ} {n : ℕ} (hβα : β ≠ α) (hβn : β + (n : ℝ) ≠ 0) :
    (1 - X) * (x1JacobiPoly α β n).derivative - C α * x1JacobiPoly α β n =
      C (((n : ℝ) + α + 1) / 2) * (X - C (x1JacobiPole α β)) *
        jacobiPoly ℝ (α - 1) (β + 1) n := by
  set c := x1JacobiPole α β
  set P := jacobiPoly ℝ (α - 1) (β + 1) n
  set M : ℝ[X] := (1 + X) * (X - C c) * P.derivative + (C (β + 1) * (X - C c) - (1 + X)) * P
  have hc : (β - α) * c = β + α := by
    rw [show c = (β + α) / (β - α) from rfl, mul_div_cancel₀ _ (sub_ne_zero.mpr hβα)]
  have hMd : M.derivative =
      (X - C c) * ((1 + X) * P.derivative.derivative + C (β + 2) * P.derivative) + C β * P := by
    have hd1 : ((1 + X) * (X - C c) : ℝ[X]).derivative = (X - C c) + (1 + X) := by
      rw [derivative_mul, derivative_add, derivative_sub, derivative_one, derivative_X,
        derivative_C, zero_add, one_mul, sub_zero, mul_one]
    have hd2 : (C (β + 1) * (X - C c) - (1 + X)).derivative = C β := by
      rw [derivative_sub, derivative_C_mul, derivative_sub, derivative_add, derivative_X,
        derivative_C, derivative_one, sub_zero, mul_one, zero_add, map_add, map_one]
      ring
    dsimp only [M]
    rw [derivative_add, derivative_mul, hd1, derivative_mul, hd2]
    simp only [map_add, map_one, map_ofNat]
    ring
  have hode := jacobiPoly_ode ℝ (α - 1) (β + 1) n
  have hMshift : (1 - X) * M.derivative - C α * M =
      -C ((β + (n : ℝ)) * ((n : ℝ) + α + 1)) * (X - C c) * P := by
    have hcP : (C β * (1 - X) + C α * (1 + X)) * P = -C (β - α) * (X - C c) * P := by
      have hcc : C (β - α) * C c = C (β + α) := by rw [← map_mul, hc]
      simp only [map_add, map_sub] at hcc ⊢
      linear_combination -P * hcc
    rw [hMd]
    dsimp only [M]
    simp only [map_add, map_sub, map_mul, map_one, map_ofNat] at hode hcP ⊢
    linear_combination (X - C c) * hode + hcP
  rw [show x1JacobiPoly α β n = C (-(1 / (2 * (β + n)))) * M from rfl, derivative_C_mul,
    show (1 - X) * (C (-(1 / (2 * (β + ↑n)))) * M.derivative) -
      C α * (C (-(1 / (2 * (β + ↑n)))) * M) =
      C (-(1 / (2 * (β + ↑n)))) * ((1 - X) * M.derivative - C α * M) by ring,
    hMshift]
  have hsc : -(1 / (2 * (β + (n : ℝ)))) * -((β + (n : ℝ)) * ((n : ℝ) + α + 1)) =
      ((n : ℝ) + α + 1) / 2 := by
    field_simp [hβn]
  calc C (-(1 / (2 * (β + ↑n)))) * (-C ((β + ↑n) * (↑n + α + 1)) * (X - C c) * P)
      = (C (-(1 / (2 * (β + ↑n)))) * C (-((β + ↑n) * (↑n + α + 1)))) * (X - C c) * P := by
        rw [← map_neg]; ring
    _ = C (((n : ℝ) + α + 1) / 2) * (X - C c) * P := by rw [← map_mul, hsc]

/-- **Second-order differential equation** for $X_1$-Jacobi polynomials ($\beta \ne \alpha$,
$\beta + n \ne 0$). -/
theorem x1JacobiPoly_ode {α β : ℝ} {n : ℕ} (hβα : β ≠ α) (hβn : β + (n : ℝ) ≠ 0) :
    (X - C (x1JacobiPole α β)) *
        ((1 - X ^ 2) * (x1JacobiPoly α β n).derivative.derivative +
          (C (β - α) - C (α + β + 2) * X) * (x1JacobiPoly α β n).derivative) -
      2 * (1 - X ^ 2) * (x1JacobiPoly α β n).derivative +
      (C (α + β) * X - C (β - α) +
          C ((n : ℝ) * ((n : ℝ) + α + β + 1)) * (X - C (x1JacobiPole α β))) *
        x1JacobiPoly α β n = 0 := by
  set g := α - 1 / 2
  set h := β + 3 / 2
  set c := x1JacobiPole α β
  set Q := x1JacobiPoly α β n
  have hF := jacobiClearedFuchsianOp_multiIndexedJacobiPoly g h ⟨{1}, ∅⟩ n
  rw [jacobiClearedFuchsianOp_def, multiIndexedJacobiDenomPoly_xOne_eq hβα,
    multiIndexedJacobiPoly_xOne_eq_x1JacobiPoly hβα hβn] at hF
  simp only [Finset.card_singleton, Finset.card_empty, Nat.cast_one, Nat.cast_zero, mul_one,
    mul_zero, add_zero] at hF
  have hd1 : (C (-((β - α) / 2)) * (X - C c)).derivative = C (-((β - α) / 2)) := by
    rw [derivative_C_mul, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one]
  have hd2 : (C (-((β - α) / 2)) : ℝ[X]).derivative = 0 := derivative_C
  rw [hd1, hd2, mul_zero, zero_sub, derivative_C_mul, derivative_C_mul] at hF
  have hg1 : h - g - 2 = β - α := by dsimp only [g, h]; ring
  have hg2 : g + h + 1 = α + β + 2 := by dsimp only [g, h]; ring
  have hg3 : g + h - 1 = α + β := by dsimp only [g, h]; ring
  have hg4 : g + h = α + β + 1 := by dsimp only [g, h]; ring
  rw [hg1, hg2, hg3] at hF
  rw [show (n : ℝ) + g + h = (n : ℝ) + (g + h) by ring, hg4] at hF
  set s := (-((β - α) / 2)) * ((β - α) * (β + (n : ℝ)) / 2)
  have hs : s ≠ 0 := by
    dsimp only [s]
    have hsub : β - α ≠ 0 := sub_ne_zero.mpr hβα
    exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hsub two_ne_zero))
      (div_ne_zero (mul_ne_zero hsub hβn) two_ne_zero)
  apply mul_left_cancel₀ (C_eq_zero.not.mpr hs)
  rw [mul_zero]
  have hsub0 := sub_eq_zero.mpr hF
  dsimp only [s]
  simp only [map_add, map_sub, map_mul, map_neg, map_ofNat] at hsub0 ⊢
  linear_combination hsub0

private lemma coeff_X_cube_mul_deriv2 (R : ℝ[X]) (d : ℕ) :
    (X ^ 3 * R.derivative.derivative).coeff (d + 1) = (d : ℝ) * ((d : ℝ) - 1) * R.coeff d := by
  cases d with
  | zero => simp [coeff_X_pow_mul']
  | succ m =>
    cases m with
    | zero => simp [coeff_X_pow_mul']
    | succ k =>
      rw [show k + 1 + 1 + 1 = k + 3 by omega, coeff_X_pow_mul',
        ite_eq_left (by omega : 3 ≤ k + 3), show k + 3 - 3 = k by omega, coeff_derivative,
        coeff_derivative]
      push_cast; ring

/-- Any polynomial of degree $\le n$ satisfying the $n$-th cleared $X_1$-Jacobi differential
equation vanishes identically when $0 < \alpha + \beta$. -/
theorem eq_zero_of_x1Jacobi_ode_of_natDegree_le {α β : ℝ} (hαβ : 0 < α + β) (c : ℝ) (n : ℕ)
    {R : ℝ[X]} (hdeg : R.natDegree ≤ n)
    (hode : (X - C c) * ((1 - X ^ 2) * R.derivative.derivative +
        (C (β - α) - C (α + β + 2) * X) * R.derivative) -
      2 * (1 - X ^ 2) * R.derivative +
      (C (α + β) * X - C (β - α) + C ((n : ℝ) * ((n : ℝ) + α + β + 1)) * (X - C c)) * R = 0) :
    R = 0 := by
  by_contra hR
  set d := R.natDegree
  have hdn : d ≤ n := hdeg
  have hR1 : R.coeff (d + 1) = 0 := coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self d)
  have hR2 : R.coeff (d + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hR3 : R.coeff (d + 3) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hexp : (X - C c) * ((1 - X ^ 2) * R.derivative.derivative +
        (C (β - α) - C (α + β + 2) * X) * R.derivative) -
      2 * (1 - X ^ 2) * R.derivative +
      (C (α + β) * X - C (β - α) + C ((n : ℝ) * ((n : ℝ) + α + β + 1)) * (X - C c)) * R =
      -(X ^ 3 * R.derivative.derivative) + C c * (X ^ 2 * R.derivative.derivative) +
        X * R.derivative.derivative - C c * R.derivative.derivative -
        C (α + β + 2) * (X ^ 2 * R.derivative) +
        C ((β - α) + c * (α + β + 2)) * (X * R.derivative) -
        C (c * (β - α) + 2) * R.derivative + C 2 * (X ^ 2 * R.derivative) +
        C (α + β + (n : ℝ) * ((n : ℝ) + α + β + 1)) * (X * R) -
        C ((β - α) + (n : ℝ) * ((n : ℝ) + α + β + 1) * c) * R := by
    simp only [map_add, map_sub, map_mul, map_ofNat]; ring
  have hc := congrArg (fun p : ℝ[X] ↦ p.coeff (d + 1)) hode
  rw [hexp, coeff_zero] at hc
  simp only [coeff_sub, coeff_add, coeff_neg, coeff_C_mul, coeff_X_cube_mul_deriv2,
    coeff_X_sq_mul_deriv R.derivative, coeff_X_sq_mul_deriv R, coeff_X_mul, coeff_derivative,
    show d + 1 + 1 = d + 2 by omega, show d + 2 + 1 = d + 3 by omega,
    hR1, hR2, hR3, zero_mul, mul_zero, add_zero, sub_zero] at hc
  have hfac : -((d : ℝ) * ((d : ℝ) - 1) * R.coeff d) - (α + β + 2) * ((d : ℝ) * R.coeff d) +
      2 * ((d : ℝ) * R.coeff d) + (α + β + (n : ℝ) * ((n : ℝ) + α + β + 1)) * R.coeff d =
      ((n : ℝ) + 1 - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + α + β) * R.coeff d := by ring
  rw [hfac] at hc
  have hd_le : (d : ℝ) ≤ n := Nat.cast_le.mpr hdn
  have hpos1 : (0 : ℝ) < (n : ℝ) + 1 - (d : ℝ) := by linarith
  have hpos2 : (0 : ℝ) < (n : ℝ) + (d : ℝ) + α + β := by
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) d]
  exact leadingCoeff_ne_zero.mpr hR
    ((mul_eq_zero.mp hc).resolve_left (mul_pos hpos1 hpos2).ne')

private lemma jacobiPoly_succ_param_beta_sub (a b : ℝ) (n : ℕ) :
    jacobiPoly ℝ a (b + 1) (n + 1) - jacobiPoly ℝ a b (n + 1) =
      C (2 : ℝ)⁻¹ * (X - 1) * jacobiPoly ℝ (a + 1) (b + 1) n := by
  let A : ℝ[X] := C (2 : ℝ)⁻¹ * (X - 1)
  rw [jacobiPoly_eq_sum_sub_one, jacobiPoly_eq_sum_sub_one, jacobiPoly_eq_sum_sub_one]
  change (∑ j ∈ range (n + 2),
        C (Ring.choose (a + ((n + 1 : ℕ) : ℝ)) (n + 1 - j) *
          Ring.choose (((n + 1 : ℕ) : ℝ) + a + (b + 1) + (j : ℝ)) j) * A ^ j) -
      (∑ j ∈ range (n + 2),
        C (Ring.choose (a + ((n + 1 : ℕ) : ℝ)) (n + 1 - j) *
          Ring.choose (((n + 1 : ℕ) : ℝ) + a + b + (j : ℝ)) j) * A ^ j) =
    A * ∑ r ∈ range (n + 1),
      C (Ring.choose (a + 1 + (n : ℝ)) (n - r) *
        Ring.choose ((n : ℝ) + (a + 1) + (b + 1) + (r : ℝ)) r) * A ^ r
  rw [sum_range_succ' _ (n + 1), sum_range_succ' _ (n + 1)]
  simp only [Nat.sub_zero, Ring.choose_zero_right, mul_one, pow_zero, add_sub_add_right_eq_sub,
    ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  have hpas := Ring.choose_succ_succ ((n : ℝ) + (a + 1) + (b + 1) + (r : ℝ)) r
  have h1 : ((n + 1 : ℕ) : ℝ) + a + (b + 1) + ((r + 1 : ℕ) : ℝ) =
      ((n : ℝ) + (a + 1) + (b + 1) + (r : ℝ)) + 1 := by push_cast; ring
  have h2 : ((n + 1 : ℕ) : ℝ) + a + b + ((r + 1 : ℕ) : ℝ) =
      (n : ℝ) + (a + 1) + (b + 1) + (r : ℝ) := by push_cast; ring
  have h3 : a + ((n + 1 : ℕ) : ℝ) = a + 1 + (n : ℝ) := by push_cast; ring
  rw [Nat.succ_sub_succ_eq_sub, h1, h2, h3, hpas, pow_succ']
  simp only [map_add, map_mul]
  ring

/-- **Gómez-Ullate–Kamran–Milson (2009) two-term classical Jacobi expansion** for degree $n + 2$
($\beta \ne \alpha$, $\beta + (n + 1) \ne 0$, $\alpha + \beta + 2(n + 1) \ne 0$):
$\hat{P}_{n+2}^{(\alpha,\beta)} = -\frac{1}{2}(X - c) P_{n+1}^{(\alpha,\beta)} +
\frac{1}{\alpha + \beta + 2(n + 1)} (c P_{n+1}^{(\alpha,\beta)} - P_n^{(\alpha,\beta)})$. -/
theorem x1JacobiPoly_eq_gkm {α β : ℝ} {n : ℕ} (hβα : β ≠ α)
    (hβn : β + ((n + 1 : ℕ) : ℝ) ≠ 0) (hs : α + β + 2 * ((n + 1 : ℕ) : ℝ) ≠ 0) :
    x1JacobiPoly α β (n + 1) =
      C (-(1 / 2)) * (X - C (x1JacobiPole α β)) * jacobiPoly ℝ α β (n + 1) +
        C (1 / (α + β + 2 * ((n + 1 : ℕ) : ℝ))) *
          (C (x1JacobiPole α β) * jacobiPoly ℝ α β (n + 1) - jacobiPoly ℝ α β n) := by
  set c := x1JacobiPole α β
  have hsub : β - α ≠ 0 := sub_ne_zero.mpr hβα
  have hc : (β - α) * c = β + α := by
    rw [show c = (β + α) / (β - α) from rfl, mul_div_cancel₀ _ hsub]
  have hdiff := jacobiPoly_differential_shift ℝ (α - 1) (β + 1) (n + 1)
  rw [show α - 1 + 1 = α by ring, show β + 1 - 1 = β by ring] at hdiff
  have hstep := jacobiPoly_succ_param_beta_sub (α - 1) β n
  rw [show α - 1 + 1 = α by ring] at hstep
  have hB := one_add_X_mul_jacobiPoly_cleared ℝ α β n
  have hA := jacobiPoly_param_shift_alpha_cleared ℝ α β n
  set s := α + β + 2 * ((n : ℝ) + 1)
  have hs' : s ≠ 0 := by dsimp only [s]; push_cast at hs; exact hs
  have hβn' : β + ((n : ℝ) + 1) ≠ 0 := by push_cast at hβn; exact hβn
  have hs_eq : 2 * (n : ℝ) + α + β + 2 = s := by dsimp only [s]; ring
  have hs_eq' : 2 * ((n : ℝ) + 1) + α + β = s := by dsimp only [s]; ring
  rw [hs_eq] at hB
  rw [hs_eq'] at hA
  have h1X : C s * ((1 + X) * jacobiPoly ℝ (α - 1) (β + 1) (n + 1)) =
      (C s * X + C (α + β)) * jacobiPoly ℝ α β (n + 1) -
        C (2 * (β + (n : ℝ) + 1)) * jacobiPoly ℝ α β n := by
    have hstep' := congrArg (C s * (1 + X) * ·) hstep
    have hB' := congrArg (fun p : ℝ[X] ↦ (X - 1) * p) hB
    have hA' := congrArg (fun p : ℝ[X] ↦ (1 + X) * p) hA
    have hsC : C s = C (α + β) + C (2 : ℝ) * C ((n : ℝ) + 1) := by
      dsimp only [s]; simp only [map_add, map_mul, map_ofNat]
    simp only [map_add, map_mul, map_one, map_ofNat] at hstep' hB' hA' hsC ⊢
    linear_combination hstep' + hB' + hA' - X * jacobiPoly ℝ α β (n + 1) * hsC
  rw [x1JacobiPoly_def]
  have hbr : (1 + X) * (X - C c) * (jacobiPoly ℝ (α - 1) (β + 1) (n + 1)).derivative +
      (C (β + 1) * (X - C c) - (1 + X)) * jacobiPoly ℝ (α - 1) (β + 1) (n + 1) =
      C (((n + 1 : ℕ) : ℝ) + β + 1) * (X - C c) * jacobiPoly ℝ α β (n + 1) -
        (1 + X) * jacobiPoly ℝ (α - 1) (β + 1) (n + 1) := by
    simp only [map_add, map_one] at hdiff ⊢
    linear_combination (X - C c) * hdiff
  rw [hbr]
  refine poly_eq_of_eval_eq fun x ↦ ?_
  have hev := congrArg (eval x) h1X
  simp only [eval_add, eval_sub, eval_mul, eval_one, eval_X, eval_C] at hev ⊢
  have h1x_val : (1 + x) * (jacobiPoly ℝ (α - 1) (β + 1) (n + 1)).eval x =
      ((s * x + (α + β)) * (jacobiPoly ℝ α β (n + 1)).eval x -
        2 * (β + (n : ℝ) + 1) * (jacobiPoly ℝ α β n).eval x) / s := by
    field_simp [hs']
    linarith
  rw [h1x_val]
  push_cast
  dsimp only [s, c] at hs' hc ⊢
  field_simp [hβn', hs']
  linear_combination -((jacobiPoly ℝ α β (n + 1)).eval x) * hc

private lemma jacobiPoly_differential_shift_left (α β : ℝ) (n : ℕ) :
    (1 - X) * (jacobiPoly ℝ α β n).derivative - C α * jacobiPoly ℝ α β n =
      -C ((n : ℝ) + α) * jacobiPoly ℝ (α - 1) (β + 1) n := by
  have h := congrArg (fun p : ℝ[X] ↦ p.comp (-X)) (jacobiPoly_differential_shift ℝ β α n)
  simp only [add_comp, mul_comp, C_comp, X_comp, one_comp, jacobiPoly_comp_neg_X] at h
  have hd : (jacobiPoly ℝ β α n).derivative.comp (-X) =
      -C ((-1 : ℝ) ^ n) * (jacobiPoly ℝ α β n).derivative := by
    have hc := congrArg Polynomial.derivative (jacobiPoly_comp_neg_X ℝ β α n)
    rw [derivative_comp, derivative_neg, derivative_X, derivative_C_mul] at hc
    linear_combination -hc
  rw [hd] at h
  have hmul := congrArg (C ((-1 : ℝ) ^ n) * ·) h
  have hsign : C ((-1 : ℝ) ^ n) ^ 2 = (1 : ℝ[X]) := by
    rw [← map_pow, ← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow, map_one]
  linear_combination -hmul -
    ((1 - X) * (jacobiPoly ℝ α β n).derivative - C α * jacobiPoly ℝ α β n +
      C ((n : ℝ) + α) * jacobiPoly ℝ (α - 1) (β + 1) n) * hsign

/-- **Reflection symmetry** of $X_1$-Jacobi polynomials ($\beta \ne \alpha$, $\alpha + n \ne 0$,
$\beta + n \ne 0$):
$\hat{P}_{n+1}^{(\alpha,\beta)}(-X) = (-1)^{n+1} \hat{P}_{n+1}^{(\beta,\alpha)}(X)$. -/
theorem x1JacobiPoly_comp_neg_X {α β : ℝ} {n : ℕ} (hβα : β ≠ α) (hαn : α + (n : ℝ) ≠ 0)
    (hβn : β + (n : ℝ) ≠ 0) :
    (x1JacobiPoly α β n).comp (-X) = C ((-1 : ℝ) ^ (n + 1)) * x1JacobiPoly β α n := by
  have hsub : β - α ≠ 0 := sub_ne_zero.mpr hβα
  have hc : (β - α) * x1JacobiPole α β = β + α := by
    rw [x1JacobiPole_def, mul_div_cancel₀ _ hsub]
  have hd_ab := jacobiPoly_differential_shift ℝ (α - 1) (β + 1) n
  rw [show α - 1 + 1 = α by ring, show β + 1 - 1 = β by ring] at hd_ab
  have hd_ba := jacobiPoly_differential_shift ℝ (β - 1) (α + 1) n
  rw [show β - 1 + 1 = β by ring, show α + 1 - 1 = α by ring] at hd_ba
  have hR := jacobiPoly_differential_shift ℝ β α n
  have hL := jacobiPoly_differential_shift_left β α n
  have hx1_ab : x1JacobiPoly α β n = C (-(1 / (2 * (β + n)))) *
      (C ((n : ℝ) + β + 1) * (X - C (x1JacobiPole α β)) * jacobiPoly ℝ α β n -
        (1 + X) * jacobiPoly ℝ (α - 1) (β + 1) n) := by
    rw [x1JacobiPoly_def]
    congr 1
    simp only [map_add, map_one] at hd_ab ⊢
    linear_combination (X - C (x1JacobiPole α β)) * hd_ab
  have hx1_ba : x1JacobiPoly β α n = C (-(1 / (2 * (α + n)))) *
      (C ((n : ℝ) + α + 1) * (X - C (x1JacobiPole β α)) * jacobiPoly ℝ β α n -
        (1 + X) * jacobiPoly ℝ (β - 1) (α + 1) n) := by
    rw [x1JacobiPoly_def]
    congr 1
    simp only [map_add, map_one] at hd_ba ⊢
    linear_combination (X - C (x1JacobiPole β α)) * hd_ba
  rw [hx1_ab, hx1_ba]
  simp only [mul_comp, sub_comp, add_comp, C_comp, X_comp, one_comp, jacobiPoly_comp_neg_X]
  have hrel : C (α + (n : ℝ)) * (1 - X) * jacobiPoly ℝ (β + 1) (α - 1) n +
      C (β + (n : ℝ)) * (1 + X) * jacobiPoly ℝ (β - 1) (α + 1) n =
      (C (β - α) * X + C (α + β)) * jacobiPoly ℝ β α n := by
    simp only [map_add, map_sub] at hR hL ⊢
    linear_combination -(1 - X) * hR + (1 + X) * hL
  refine poly_eq_of_eval_eq fun x ↦ ?_
  have hev := congrArg (eval x) hrel
  simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_one, eval_X, eval_C] at hev ⊢
  rw [pow_succ (-1 : ℝ) n, x1JacobiPole_swap β α]
  have hc' : (β - α) * x1JacobiPole β α = -(β + α) := by
    rw [x1JacobiPole_swap α β]; linarith
  field_simp [hαn, hβn]
  linear_combination hev + (jacobiPoly ℝ β α n).eval x * hc'

/-- Pointwise reflection symmetry
$\hat{P}_{n+1}^{(\alpha,\beta)}(-x) = (-1)^{n+1} \hat{P}_{n+1}^{(\beta,\alpha)}(x)$. -/
theorem x1JacobiPoly_eval_neg {α β : ℝ} {n : ℕ} (hβα : β ≠ α) (hαn : α + (n : ℝ) ≠ 0)
    (hβn : β + (n : ℝ) ≠ 0) (x : ℝ) :
    (x1JacobiPoly α β n).eval (-x) = (-1 : ℝ) ^ (n + 1) * (x1JacobiPoly β α n).eval x := by
  simpa [eval_comp] using congrArg (eval x) (x1JacobiPoly_comp_neg_X hβα hαn hβn)

end DifferentialEquationAndSymmetry

section OrthogonalityAndNorm

/-- The $X_1$-Jacobi weight function
$w_{\hat{P}}^{(\alpha,\beta)}(x) = (1 - x)^\alpha (1 + x)^\beta / (x - c(\alpha,\beta))^2$ on
$(-1, 1)$. -/
noncomputable def x1JacobiWeight (α β x : ℝ) : ℝ :=
  (1 - x) ^ α * (1 + x) ^ β / (x - x1JacobiPole α β) ^ 2

/-- Definitional expansion of `x1JacobiWeight`. -/
theorem x1JacobiWeight_def (α β x : ℝ) :
    x1JacobiWeight α β x = (1 - x) ^ α * (1 + x) ^ β / (x - x1JacobiPole α β) ^ 2 :=
  (rfl)

/-- Reflection symmetry $w_{\hat{P}}^{(\alpha,\beta)}(-x) = w_{\hat{P}}^{(\beta,\alpha)}(x)$. -/
theorem x1JacobiWeight_neg (α β x : ℝ) :
    x1JacobiWeight α β (-x) = x1JacobiWeight β α x := by
  rw [x1JacobiWeight_def, x1JacobiWeight_def, x1JacobiPole_swap β α,
    show 1 - -x = 1 + x by ring, show 1 + -x = 1 - x by ring, mul_comm ((1 + x) ^ α),
    show (-x - -x1JacobiPole β α) ^ 2 = (x - x1JacobiPole β α) ^ 2 by ring]

/-- Strict positivity of `x1JacobiWeight α β` on $(-1, 1)$ when $0 < \alpha$, $0 < \beta$, and
$\alpha \ne \beta$. -/
theorem x1JacobiWeight_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≠ β) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) : 0 < x1JacobiWeight α β x := by
  rw [x1JacobiWeight_def]
  exact div_pos
    (mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) α)
      (Real.rpow_pos_of_pos (by linarith [hx.1]) β))
    (sq_pos_of_ne_zero (sub_x1JacobiPole_ne_zero hα hβ hαβ (Ioo_subset_Icc_self hx)))

/-- Interval integrability on $[-1, 1]$ of any function continuous on $[-1, 1]$ against
`x1JacobiWeight α β` for $0 < \alpha$, $0 < \beta$, and $\alpha \ne \beta$. -/
theorem intervalIntegrable_x1JacobiWeight_mul {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≠ β)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    IntervalIntegrable (fun x ↦ x1JacobiWeight α β x * f x) volume (-1) 1 := by
  have hfun : (fun x ↦ x1JacobiWeight α β x * f x) =
      fun x ↦ (1 - x) ^ α * (1 + x) ^ β * (f x / (x - x1JacobiPole α β) ^ 2) := by
    ext x; rw [x1JacobiWeight_def]; ring
  rw [hfun]
  refine intervalIntegrable_jacobiWeight_mul (by linarith) (by linarith) ?_
  exact hf.div (((continuous_id.sub continuous_const).pow 2).continuousOn) fun x hx ↦
    pow_ne_zero 2 (sub_x1JacobiPole_ne_zero hα hβ hαβ hx)

/-- **Darboux inner-product transfer**: for $0 < \alpha$, $0 < \beta$, and $\alpha \ne \beta$,
the weighted $X_1$-Jacobi inner product of $\hat{P}_{m+1}^{(\alpha,\beta)}$ and
$\hat{P}_{n+1}^{(\alpha,\beta)}$ equals $\frac{m + \alpha + 1}{4(\beta + n)}$ times the classical
Jacobi inner product of $P_m^{(\alpha-1,\beta+1)}$ and $P_n^{(\alpha-1,\beta+1)}$. -/
theorem integral_x1JacobiWeight_mul_x1JacobiPoly_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α ≠ β) (m n : ℕ) :
    ∫ x in (-1 : ℝ)..1,
        x1JacobiWeight α β x * (x1JacobiPoly α β m).eval x * (x1JacobiPoly α β n).eval x =
      ((m : ℝ) + α + 1) / (4 * (β + n)) *
        ∫ x in (-1 : ℝ)..1,
          (1 - x) ^ (α - 1) * (1 + x) ^ (β + 1) *
            (jacobiPoly ℝ (α - 1) (β + 1) m).eval x *
            (jacobiPoly ℝ (α - 1) (β + 1) n).eval x := by
  set c := x1JacobiPole α β
  set Qm := x1JacobiPoly α β m
  set Qn := x1JacobiPoly α β n
  set Pm := jacobiPoly ℝ (α - 1) (β + 1) m
  set Pn := jacobiPoly ℝ (α - 1) (β + 1) n
  have hβm : β + (m : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hβn : β + (n : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  let U : ℝ → ℝ := fun x ↦ (1 - x) ^ α * Qm.eval x
  let V : ℝ → ℝ := fun x ↦ (1 + x) ^ (β + 1) / (x - c) * Pn.eval x
  let F : ℝ → ℝ := fun x ↦ U x * V x
  have hcont : ContinuousOn F (Icc (-1 : ℝ) 1) := by
    have h1 : Continuous U :=
      (Continuous.rpow_const (continuous_const.sub continuous_id)
        (fun _ ↦ Or.inr hα.le)).mul Qm.continuous
    have h2 : ContinuousOn V (Icc (-1 : ℝ) 1) :=
      (((Continuous.rpow_const (continuous_const.add continuous_id)
        (fun _ ↦ Or.inr (by linarith))).continuousOn).div
        (continuous_id.sub continuous_const).continuousOn
        (fun x hx ↦ sub_x1JacobiPole_ne_zero hα hβ hαβ hx)).mul Pn.continuous.continuousOn
    exact h1.continuousOn.mul h2
  have hderiv : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt F
      (((m : ℝ) + α + 1) / 2 * ((1 - x) ^ (α - 1) * (1 + x) ^ (β + 1) * Pm.eval x * Pn.eval x) -
        2 * (β + n) * (x1JacobiWeight α β x * Qm.eval x * Qn.eval x)) x := by
    intro x hx
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hx1 : 0 < 1 + x := by linarith [hx.1]
    have hxc : x - c ≠ 0 := sub_x1JacobiPole_ne_zero hα hβ hαβ (Ioo_subset_Icc_self hx)
    have hdU : HasDerivAt U
        ((1 - x) ^ (α - 1) * ((1 - x) * Qm.derivative.eval x - α * Qm.eval x)) x := by
      have hr : (1 - x) ^ α = (1 - x) ^ (α - 1) * (1 - x) := by
        rw [← Real.rpow_add_one h1x.ne', sub_add_cancel]
      have hd1m : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ α) (α * (1 - x) ^ (α - 1) * (-1)) x :=
        ((Real.hasDerivAt_rpow_const (p := α) (Or.inl h1x.ne')).comp x
          ((hasDerivAt_id' x).const_sub 1)).congr_deriv (by ring)
      refine (hd1m.fun_mul (Qm.hasDerivAt x)).congr_deriv ?_
      rw [hr]; ring
    have hdV : HasDerivAt V
        ((1 + x) ^ β / (x - c) ^ 2 *
          ((1 + x) * (x - c) * Pn.derivative.eval x +
            ((β + 1) * (x - c) - (1 + x)) * Pn.eval x)) x := by
      have hr : (1 + x) ^ (β + 1) = (1 + x) ^ β * (1 + x) := Real.rpow_add_one hx1.ne' β
      have hd1p : HasDerivAt (fun t ↦ (1 + t) ^ (β + 1)) ((β + 1) * (1 + x) ^ β) x :=
        ((Real.hasDerivAt_rpow_const (p := β + 1) (Or.inl hx1.ne')).comp x
          ((hasDerivAt_id' x).const_add 1)).congr_deriv (by rw [add_sub_cancel_right]; ring)
      have hsub_c : HasDerivAt (fun t : ℝ ↦ t - c) 1 x := (hasDerivAt_id' x).sub_const c
      refine ((hd1p.fun_div hsub_c hxc).fun_mul (Pn.hasDerivAt x)).congr_deriv ?_
      rw [hr]
      field_simp [hxc]; ring
    have hbwd := congrArg (eval x) (x1JacobiPoly_backward_shift hαβ.symm hβm)
    simp only [eval_sub, eval_mul, eval_one, eval_X, eval_C] at hbwd
    have hfwd : (1 + x) * (x - c) * Pn.derivative.eval x +
        ((β + 1) * (x - c) - (1 + x)) * Pn.eval x = -2 * (β + n) * Qn.eval x := by
      have hQ := congrArg (eval x) (x1JacobiPoly_def α β n)
      simp only [eval_add, eval_sub, eval_mul, eval_one, eval_X, eval_C] at hQ
      dsimp only [Qn, Pn, c] at hQ ⊢
      field_simp [hβn] at hQ
      linarith
    refine (hdU.mul hdV).congr_deriv ?_
    have hxc2 : (x - c) ^ 2 ≠ 0 := pow_ne_zero 2 hxc
    dsimp only [U, V, Qm, Qn, Pm, Pn, c] at hbwd hfwd hxc hxc2 ⊢
    rw [hbwd, hfwd, x1JacobiWeight_def]
    field_simp [hxc, hxc2]; ring
  have hint1 := (intervalIntegrable_one_sub_rpow_mul_one_add_rpow_mul_jacobi
    (by linarith : -1 < α - 1) (by linarith : -1 < β + 1) m n).const_mul (((m : ℝ) + α + 1) / 2)
  have hint2 : IntervalIntegrable
      (fun x ↦ 2 * (β + n) * (x1JacobiWeight α β x * Qm.eval x * Qn.eval x)) volume (-1) 1 := by
    have h0 := (intervalIntegrable_x1JacobiWeight_mul hα hβ hαβ
      (f := fun x ↦ Qm.eval x * Qn.eval x)
      (Qm.continuous.mul Qn.continuous).continuousOn).const_mul (2 * (β + n))
    exact h0.congr fun x _ ↦ by ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hcont hderiv
    (hint1.sub hint2)
  have hF1 : F 1 = 0 := by simp [F, U, Real.zero_rpow hα.ne']
  have hFm1 : F (-1) = 0 := by simp [F, V, Real.zero_rpow (by linarith : β + 1 ≠ 0)]
  rw [hF1, hFm1, sub_self, intervalIntegral.integral_sub hint1 hint2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  have hmul : (fun x ↦ x1JacobiWeight α β x * Qm.eval x * Qn.eval x) =
      fun x ↦ x1JacobiWeight α β x * (x1JacobiPoly α β m).eval x *
        (x1JacobiPoly α β n).eval x := rfl
  rw [hmul] at hftc
  field_simp [hβn]
  linarith

/-- **Exact orthogonality** of distinct $X_1$-Jacobi polynomials on $[-1, 1]$ for $0 < \alpha$,
$0 < \beta$, and $\alpha \ne \beta$. -/
theorem integral_x1JacobiPoly_mul_eq_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≠ β)
    {m n : ℕ} (hmn : m ≠ n) :
    ∫ x in (-1 : ℝ)..1,
      x1JacobiWeight α β x * (x1JacobiPoly α β m).eval x * (x1JacobiPoly α β n).eval x = 0 := by
  rw [integral_x1JacobiWeight_mul_x1JacobiPoly_eq hα hβ hαβ m n,
    integral_jacobiPoly_mul_eq_zero (by linarith) (by linarith) hmn, mul_zero]

/-- **Exact $L^2$ squared norm** of `x1JacobiPoly α β n` on $[-1, 1]$ against `x1JacobiWeight α β`
for $0 < \alpha$, $0 < \beta$, and $\alpha \ne \beta$. -/
theorem integral_x1JacobiPoly_sq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≠ β) (n : ℕ) :
    ∫ x in (-1 : ℝ)..1, x1JacobiWeight α β x * ((x1JacobiPoly α β n).eval x) ^ 2 =
      (2 : ℝ) ^ (α + β - 1) * (n + α + 1) * (n + β + 1) * Real.Gamma (n + α) * Real.Gamma (n + β) /
        ((2 * n + α + β + 1) * (n ! : ℝ) * Real.Gamma (n + α + β + 1)) := by
  have hsq : (fun x ↦ x1JacobiWeight α β x * ((x1JacobiPoly α β n).eval x) ^ 2) =
      fun x ↦ x1JacobiWeight α β x * (x1JacobiPoly α β n).eval x *
        (x1JacobiPoly α β n).eval x := by ext x; ring
  have hsqJ : (fun x ↦ (1 - x) ^ (α - 1) * (1 + x) ^ (β + 1) *
        (jacobiPoly ℝ (α - 1) (β + 1) n).eval x * (jacobiPoly ℝ (α - 1) (β + 1) n).eval x) =
      fun x ↦ (1 - x) ^ (α - 1) * (1 + x) ^ (β + 1) *
        ((jacobiPoly ℝ (α - 1) (β + 1) n).eval x) ^ 2 := by ext x; ring
  rw [hsq, integral_x1JacobiWeight_mul_x1JacobiPoly_eq hα hβ hαβ n n, hsqJ,
    integral_jacobiPoly_sq (by linarith) (by linarith) n (Or.inr (by linarith))]
  have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hβn_pos : 0 < (n : ℝ) + β := by linarith
  have hβn1_pos : 0 < (n : ℝ) + β + 1 := by linarith
  have h2n_pos : 0 < 2 * (n : ℝ) + α + β + 1 := by linarith
  have hfac_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hΓ_ne : Real.Gamma ((n : ℝ) + α + β + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓβ : Real.Gamma ((n : ℝ) + (β + 1) + 1) =
      ((n : ℝ) + β + 1) * ((n : ℝ) + β) * Real.Gamma ((n : ℝ) + β) := by
    rw [show (n : ℝ) + (β + 1) + 1 = ((n : ℝ) + β + 1) + 1 by ring,
      Real.Gamma_add_one hβn1_pos.ne',
      show (n : ℝ) + β + 1 = ((n : ℝ) + β) + 1 by ring,
      Real.Gamma_add_one hβn_pos.ne']
    ring
  have hpow2 : (2 : ℝ) ^ ((α - 1) + (β + 1) + 1) = 4 * (2 : ℝ) ^ (α + β - 1) := by
    rw [show (α - 1) + (β + 1) + 1 = (α + β - 1) + 2 by ring,
      Real.rpow_add two_pos, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num, mul_comm]
  rw [show (n : ℝ) + (α - 1) + 1 = (n : ℝ) + α by ring,
    show 2 * (n : ℝ) + (α - 1) + (β + 1) + 1 = 2 * (n : ℝ) + α + β + 1 by ring,
    show (n : ℝ) + (α - 1) + (β + 1) + 1 = (n : ℝ) + α + β + 1 by ring,
    hΓβ, hpow2]
  have hβn' : β + (n : ℝ) ≠ 0 := by linarith
  field_simp [hβn', h2n_pos.ne', hfac_ne, hΓ_ne]
  ring

end OrthogonalityAndNorm

section Completeness

/-- **Codimension-$1$ exceptional flag condition**: for $\beta \ne \alpha$, every $X_1$-Jacobi
polynomial $\hat{P}_{n+1}^{(\alpha,\beta)}$ satisfies
$2 (\hat{P}_{n+1}^{(\alpha,\beta)})'(c) + (\beta - \alpha) \hat{P}_{n+1}^{(\alpha,\beta)}(c) = 0$
at $c = \mathrm{x1JacobiPole}\,\alpha\,\beta$. -/
theorem x1JacobiPoly_flag_functional {α β : ℝ} (hβα : β ≠ α) (n : ℕ) :
    2 * (x1JacobiPoly α β n).derivative.eval (x1JacobiPole α β) +
      (β - α) * (x1JacobiPoly α β n).eval (x1JacobiPole α β) = 0 := by
  set c := x1JacobiPole α β
  set P := jacobiPoly ℝ (α - 1) (β + 1) n
  have hc : (β - α) * c = β + α := by
    rw [show c = (β + α) / (β - α) from rfl, mul_div_cancel₀ _ (sub_ne_zero.mpr hβα)]
  rw [x1JacobiPoly_def, derivative_C_mul]
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_one,
    derivative_X, derivative_C, eval_add, eval_sub, eval_mul, eval_one, eval_X, eval_C,
    eval_zero, zero_mul, zero_add]
  linear_combination (1 / (2 * (β + (n : ℝ))) * P.eval c) * hc

/-- **Flag subspace spanning**: for $0 < \alpha$, $0 < \beta$, and $\alpha \ne \beta$, every
polynomial $p \in \mathbb{R}[X]$ satisfying $2 p'(c) + (\beta - \alpha) p(c) = 0$ at
$c = \mathrm{x1JacobiPole}\,\alpha\,\beta$ is a linear combination of
$\{\hat{P}_{k+1}^{(\alpha,\beta)} : k < \mathrm{natDegree}\,p\}$. -/
theorem exists_linear_comb_x1JacobiPoly_of_flag {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α ≠ β) {p : ℝ[X]}
    (hflag : 2 * p.derivative.eval (x1JacobiPole α β) +
      (β - α) * p.eval (x1JacobiPole α β) = 0) :
    ∃ a : ℕ → ℝ, p = ∑ k ∈ range p.natDegree, C (a k) * x1JacobiPoly α β k := by
  suffices hind : ∀ d : ℕ, ∀ q : ℝ[X], q.natDegree ≤ d →
      2 * q.derivative.eval (x1JacobiPole α β) + (β - α) * q.eval (x1JacobiPole α β) = 0 →
      ∃ a : ℕ → ℝ, q = ∑ k ∈ range d, C (a k) * x1JacobiPoly α β k from
    hind p.natDegree p le_rfl hflag
  intro d
  induction d with
  | zero =>
    intro q hqd hqflag
    have hqC : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hqd)
    rw [hqC, derivative_C, eval_zero, mul_zero, zero_add, eval_C] at hqflag
    have h0 : q.coeff 0 = 0 :=
      (mul_eq_zero.mp hqflag).resolve_left (sub_ne_zero.mpr hαβ.symm)
    rw [hqC, h0, map_zero]
    exact ⟨fun _ ↦ 0, by simp⟩
  | succ k ih =>
    intro q hqd hqflag
    have hβk : β + (k : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hnd : (x1JacobiPoly α β k).natDegree = k + 1 :=
      natDegree_x1JacobiPoly (by linarith) hβk
    have hlc_ne : (x1JacobiPoly α β k).coeff (k + 1) ≠ 0 := by
      have hne := leadingCoeff_ne_zero.mpr (x1JacobiPoly_ne_zero (α := α) (by linarith) hβk)
      rwa [leadingCoeff, hnd] at hne
    set ak := q.coeff (k + 1) / (x1JacobiPoly α β k).coeff (k + 1)
    set r := q - C ak * x1JacobiPoly α β k
    have hr_le1 : r.natDegree ≤ k + 1 :=
      natDegree_sub_le_iff_left
        ((natDegree_C_mul_le _ _).trans (natDegree_x1JacobiPoly_le α β k)) |>.mpr hqd
    have hr_top : r.coeff (k + 1) = 0 := by
      dsimp only [r, ak]
      rw [coeff_sub, coeff_C_mul, div_mul_cancel₀ _ hlc_ne, sub_self]
    have hr_le : r.natDegree ≤ k := by
      by_cases hr0 : r = 0
      · simp [hr0]
      · have hlt : r.natDegree < k + 1 := lt_of_le_of_ne hr_le1 fun heq ↦
          leadingCoeff_ne_zero.mpr hr0 (by rw [leadingCoeff, heq]; exact hr_top)
        omega
    have hr_flag : 2 * r.derivative.eval (x1JacobiPole α β) +
        (β - α) * r.eval (x1JacobiPole α β) = 0 := by
      have hkf := x1JacobiPoly_flag_functional hαβ.symm k
      dsimp only [r]
      rw [derivative_sub, derivative_C_mul, eval_sub, eval_sub, eval_mul, eval_mul, eval_C]
      linear_combination hqflag - ak * hkf
    obtain ⟨b, hb⟩ := ih r hr_le hr_flag
    refine ⟨fun j ↦ if j = k then ak else b j, ?_⟩
    rw [sum_range_succ]
    dsimp only
    simp only [↓reduceIte]
    have hsum : ∑ j ∈ range k, C (if j = k then ak else b j) * x1JacobiPoly α β j =
        ∑ j ∈ range k, C (b j) * x1JacobiPoly α β j :=
      sum_congr rfl fun j hj ↦ by
        rw [ite_eq_right_iff.mpr fun hjk ↦ absurd hjk (Nat.ne_of_lt (mem_range.mp hj))]
    rw [hsum, ← hb]
    dsimp only [r]; ring

/-- Every polynomial divisible by $(X - \mathrm{x1JacobiPole}\,\alpha\,\beta)^2$ belongs to the
algebraic span of $\{\hat{P}_{k+1}^{(\alpha,\beta)} : k \in \mathbb{N}\}$ when $0 < \alpha$,
$0 < \beta$, and $\alpha \ne \beta$. -/
theorem exists_linear_comb_x1JacobiPoly_sq_mul {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≠ β)
    (q : ℝ[X]) :
    ∃ (N : ℕ) (a : ℕ → ℝ),
      (X - C (x1JacobiPole α β)) ^ 2 * q = ∑ k ∈ range N, C (a k) * x1JacobiPoly α β k := by
  set c := x1JacobiPole α β
  set p := (X - C c) ^ 2 * q
  have hflag : 2 * p.derivative.eval c + (β - α) * p.eval c = 0 := by
    dsimp only [p]
    rw [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero,
      mul_one, show 2 - 1 = 1 by rfl, pow_one]
    simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self]
    ring
  obtain ⟨a, ha⟩ := exists_linear_comb_x1JacobiPoly_of_flag hα hβ hαβ hflag
  exact ⟨p.natDegree, a, ha⟩

/-- **$L^2$ completeness of $X_1$-Jacobi polynomials on $(-1, 1)$**: for $0 < \alpha$, $0 < \beta$,
and $\alpha \ne \beta$, if $f$ is measurable on $(-1, 1)$, square-integrable against
`x1JacobiWeight α β`, and orthogonal to every `x1JacobiPoly α β n`, then $f = 0$ Lebesgue-almost
everywhere on $(-1, 1)$. -/
theorem ae_eq_zero_on_Ioo_of_forall_integral_x1JacobiPoly_mul_eq_zero {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≠ β) {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo (-1 : ℝ) 1)))
    (hf_int : IntegrableOn (fun x ↦ x1JacobiWeight α β x * f x ^ 2) (Ioo (-1 : ℝ) 1) volume)
    (horth : ∀ n : ℕ,
      ∫ x in (-1 : ℝ)..1, f x * (x1JacobiPoly α β n).eval x * x1JacobiWeight α β x = 0) :
    f =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] 0 := by
  set c := x1JacobiPole α β
  have hc_gt : 1 < |c| := one_lt_abs_x1JacobiPole hα hβ hαβ
  have h_sq_meas : Measurable fun x : ℝ ↦ (x - c) ^ 2 :=
    (continuous_id.sub continuous_const).pow 2 |>.measurable
  have hf_lp : MemLp f 2 (jacobiMeasure α β) := by
    rw [memLp_two_jacobiMeasure_iff α β hf_meas]
    have hbdd : IntegrableOn
        (fun x : ℝ ↦ (x - c) ^ 2 * (x1JacobiWeight α β x * f x ^ 2)) (Ioo (-1 : ℝ) 1) volume := by
      refine hf_int.bdd_mul (c := (1 + |c|) ^ 2) h_sq_meas.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : |x - c| ≤ 1 + |c| := by
        have hx_abs : |x| ≤ 1 := abs_le.mpr (Ioo_subset_Icc_self hx)
        linarith [abs_sub c x, abs_sub_comm x c]
      nlinarith [sq_abs (x - c), abs_nonneg (x - c), abs_nonneg c]
    refine hbdd.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
    have hxc1 : x - c ≠ 0 := sub_x1JacobiPole_ne_zero hα hβ hαβ (Ioo_subset_Icc_self hx)
    dsimp only [c] at hxc1 ⊢
    rw [x1JacobiWeight_def, jacobiWeight_def]
    field_simp [hxc1]
  let g : ℝ → ℝ := fun x ↦ f x / (x - c) ^ 2
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo (-1 : ℝ) 1)) := by
    have hg_eq : g = fun x ↦ f x * ((x - c) ^ 2)⁻¹ := by
      ext x; dsimp only [g]; rw [div_eq_mul_inv]
    rw [hg_eq]
    exact hf_meas.mul h_sq_meas.inv.aestronglyMeasurable
  have hg_lp : MemLp g 2 (jacobiMeasure α β) := by
    rw [memLp_two_jacobiMeasure_iff α β hg_meas]
    have hbdd : IntegrableOn
        (fun x : ℝ ↦ ((x - c) ^ 2)⁻¹ * (x1JacobiWeight α β x * f x ^ 2))
        (Ioo (-1 : ℝ) 1) volume := by
      refine hf_int.bdd_mul (c := ((|c| - 1) ^ 2)⁻¹) h_sq_meas.inv.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
      refine inv_anti₀ (sq_pos_of_pos (by linarith)) ?_
      have hx_abs : |x| ≤ 1 := abs_le.mpr (Ioo_subset_Icc_self hx)
      have hlo : |c| - 1 ≤ |x - c| := by
        linarith [abs_sub_abs_le_abs_sub c x, abs_sub_comm c x]
      nlinarith [sq_abs (x - c)]
    refine hbdd.congr_fun (fun x _ ↦ ?_) measurableSet_Ioo
    dsimp only [g]
    rw [x1JacobiWeight_def, jacobiWeight_def]
    ring
  have hg_orth : ∀ k : ℕ,
      ∫ x, g x * (x1JacobiPoly α β k).eval x ∂(jacobiMeasure α β) = 0 := fun k ↦ by
    rw [integral_jacobiMeasure_eq_intervalIntegral]
    have hfun : (fun x : ℝ ↦ jacobiWeight α β x * (g x * (x1JacobiPoly α β k).eval x)) =
        fun x : ℝ ↦ f x * (x1JacobiPoly α β k).eval x * x1JacobiWeight α β x := by
      ext x; dsimp only [g]; rw [jacobiWeight_def, x1JacobiWeight_def]; ring
    rw [hfun, horth k]
  have hg_int : ∀ k : ℕ,
      Integrable (fun x ↦ g x * (x1JacobiPoly α β k).eval x) (jacobiMeasure α β) := fun k ↦
    hg_lp.integrable_mul (memLp_two_eval_jacobiMeasure (by linarith) (by linarith) _)
  refine (ae_jacobiMeasure_iff_ae_Ioo α β).mp
    (ae_eq_zero_of_forall_integral_jacobiPoly_mul_eq_zero (by linarith) (by linarith) hf_lp
      fun m ↦ ?_)
  obtain ⟨N, a, hcomb⟩ := exists_linear_comb_x1JacobiPoly_sq_mul hα hβ hαβ (jacobiPoly ℝ α β m)
  have hcongr : ∫ x, f x * (jacobiPoly ℝ α β m).eval x ∂(jacobiMeasure α β) =
      ∫ x, (∑ k ∈ range N, a k * (g x * (x1JacobiPoly α β k).eval x)) ∂(jacobiMeasure α β) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_Icc_jacobiMeasure α β] with x hx
    have hxc1 : x - c ≠ 0 := sub_x1JacobiPole_ne_zero hα hβ hαβ hx
    have hev := congrArg (eval x) hcomb
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, eval_finsetSum] at hev
    have hsum : g x * ∑ k ∈ range N, a k * (x1JacobiPoly α β k).eval x =
        ∑ k ∈ range N, a k * (g x * (x1JacobiPoly α β k).eval x) := by
      rw [mul_sum]; refine sum_congr rfl fun k _ ↦ by ring
    rw [← hsum, ← hev]
    dsimp only [g, c] at hxc1 ⊢
    field_simp [hxc1]
  rw [hcongr]
  have hsum_zero : ∀ M : ℕ,
      Integrable (fun x ↦ ∑ k ∈ range M, a k * (g x * (x1JacobiPoly α β k).eval x))
        (jacobiMeasure α β) ∧
      ∫ x, (∑ k ∈ range M, a k * (g x * (x1JacobiPoly α β k).eval x))
        ∂(jacobiMeasure α β) = 0 := by
    intro M
    induction M with
    | zero => simp
    | succ k ih =>
      have hfn : (fun x ↦ ∑ j ∈ range (k + 1), a j * (g x * (x1JacobiPoly α β j).eval x)) =
          fun x ↦ (∑ j ∈ range k, a j * (g x * (x1JacobiPoly α β j).eval x)) +
            a k * (g x * (x1JacobiPoly α β k).eval x) := by
        ext x; exact sum_range_succ _ k
      rw [hfn]
      refine ⟨ih.1.add ((hg_int k).const_mul (a k)), ?_⟩
      rw [integral_add ih.1 ((hg_int k).const_mul (a k)), ih.2, zero_add,
        integral_const_mul, hg_orth k, mul_zero]
  exact (hsum_zero N).2

end Completeness

section Witnesses

/-- Concrete pole location for the parameter pair $(\alpha, \beta) = (3/2, 9/2)$ corresponding to
$\omega = a = 1$, $b = 3$: `x1JacobiPole (3 / 2) (9 / 2) = 2`. -/
theorem x1JacobiPole_three_halves_nine_halves :
    x1JacobiPole (3 / 2) (9 / 2) = 2 := by
  rw [x1JacobiPole_def]; norm_num

/-- Concrete ground-state $X_1$-Jacobi polynomial at $(\alpha, \beta) = (3/2, 9/2)$:
$\hat{P}_1^{(3/2, 9/2)}(X) = -\frac{1}{2} X + \frac{4}{3}$. -/
theorem x1JacobiPoly_three_halves_nine_halves_zero :
    x1JacobiPoly (3 / 2) (9 / 2) 0 = C (-(1 / 2)) * X + C (4 / 3) := by
  rw [x1JacobiPoly_zero (by norm_num) (by norm_num), x1JacobiPole_three_halves_nine_halves]
  refine poly_eq_of_eval_eq fun x ↦ ?_
  simp only [eval_add, eval_sub, eval_mul, eval_X, eval_C]; ring

/-- Concrete first-excited $X_1$-Jacobi polynomial at $(\alpha, \beta) = (3/2, 9/2)$:
$\hat{P}_2^{(3/2, 9/2)}(X) = -2 X^2 + \frac{23}{4} X - 2$. -/
theorem x1JacobiPoly_three_halves_nine_halves_one :
    x1JacobiPoly (3 / 2) (9 / 2) 1 = -C 2 * X ^ 2 + C (23 / 4) * X - C 2 := by
  have h1 := x1JacobiPoly_eq_gkm (α := 3 / 2) (β := 9 / 2) (n := 0)
    (by norm_num) (by norm_num) (by norm_num)
  rw [h1, x1JacobiPole_three_halves_nine_halves, jacobiPoly_one, jacobiPoly_zero]
  refine poly_eq_of_eval_eq fun x ↦ ?_
  simp only [zero_add, eval_add, eval_sub, eval_mul, eval_neg, eval_pow, eval_one,
    eval_X, eval_C]
  norm_num; ring

/-- Concrete $L^2$ squared norm and orthogonality witness at $(\alpha, \beta) = (3/2, 9/2)$:
$\int_{-1}^1 w_{\hat{P}}^{(3/2, 9/2)}(x) \hat{P}_1^{(3/2, 9/2)}(x)^2\,dx = \frac{55}{192}\pi$. -/
theorem integral_x1JacobiPoly_three_halves_nine_halves_zero_sq :
    ∫ x in (-1 : ℝ)..1,
      x1JacobiWeight (3 / 2) (9 / 2) x * ((x1JacobiPoly (3 / 2) (9 / 2) 0).eval x) ^ 2 =
      55 / 192 * Real.pi := by
  rw [integral_x1JacobiPoly_sq (by norm_num) (by norm_num) (by norm_num) 0]
  have hΓ32 : Real.Gamma (3 / 2 : ℝ) = (1 / 2) * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have hΓ92 : Real.Gamma (9 / 2 : ℝ) = (105 / 16) * Real.sqrt Real.pi := by
    rw [show (9 / 2 : ℝ) = 7 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (7 / 2 : ℝ) = 5 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hΓ32]
    ring
  have hΓ7 : Real.Gamma (7 : ℝ) = 720 := by
    rw [show (7 : ℝ) = ((6 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  simp only [Nat.cast_zero, zero_add, mul_zero, Nat.factorial_zero, Nat.cast_one]
  rw [show (3 / 2 : ℝ) + 9 / 2 - 1 = 5 by norm_num,
    show (3 / 2 : ℝ) + 9 / 2 + 1 = 7 by norm_num,
    show (2 : ℝ) ^ (5 : ℝ) = 32 by norm_num, hΓ32, hΓ92, hΓ7]
  calc 32 * (3 / 2 + 1) * (9 / 2 + 1) * (1 / 2 * Real.sqrt Real.pi) *
        (105 / 16 * Real.sqrt Real.pi) / (7 * 1 * 720)
      = 55 / 192 * (Real.sqrt Real.pi * Real.sqrt Real.pi) := by ring
    _ = 55 / 192 * Real.pi := by rw [Real.mul_self_sqrt Real.pi_pos.le]

end Witnesses

end Papers.arxiv_2309_11364
