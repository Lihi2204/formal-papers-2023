module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayar Karmakar, Moumanti Podder, Souvik
   Roy, Soumyarup Sadhukhan, "Phase transition in percolation games on rooted Galton-Watson
   trees", arXiv:2303.11402, https://arxiv.org/abs/2303.11402. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11402.Recurrence
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Poisson.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Phase Transitions for Binomial, Regular, and Poisson Galton–Watson Trees

This module establishes the sharp zero-draw phase-transition criteria for two-player bond and
site percolation games played on rooted Galton–Watson trees whose offspring distribution is
$\mathrm{Binomial}(d, \pi)$, deterministic $d$-regular ($\mathrm{Dirac}(d)$), or
$\mathrm{Poisson}(\lambda)$, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_11402.binomialInflection`,
  `Papers.arxiv_2303_11402.deriv_gwGameMap_iter_two_binomial`,
  `Papers.arxiv_2303_11402.gwGameMap_iter_two_binomialInflection_le`,
  `Papers.arxiv_2303_11402.binomial_bondDrawProb_eq_zero_iff`,
  `Papers.arxiv_2303_11402.binomial_siteDrawProb_eq_zero_iff`: inflection point $x_{p,q}$,
  second-iterate derivative analysis, and sharp zero-draw phase transition for
  $\mathrm{Binomial}(d, \pi)$ Galton–Watson trees.
- `Papers.arxiv_2303_11402.binomial_one_eq_dirac`,
  `Papers.arxiv_2303_11402.regular_bondDrawProb_eq_zero_iff`,
  `Papers.arxiv_2303_11402.regular_siteDrawProb_eq_zero_iff`,
  `Papers.arxiv_2303_11402.regular_bondDrawProb_eq_zero_of_le_one`: specialization $\pi = 1$ to
  deterministic rooted $d$-regular trees $T_d$ for $d \ge 2$, together with the degenerate degrees
  $d \le 1$.
- `Papers.arxiv_2303_11402.poissonInflection`,
  `Papers.arxiv_2303_11402.deriv_gwGameMap_iter_two_poissonMeasure`,
  `Papers.arxiv_2303_11402.gwGameMap_iter_two_poissonInflection_le`,
  `Papers.arxiv_2303_11402.poisson_bondDrawProb_eq_zero_iff`,
  `Papers.arxiv_2303_11402.poisson_siteDrawProb_eq_zero_iff`: inflection point $x_{p,q}$,
  second-iterate derivative bound, and sharp zero-draw phase transition for
  $\mathrm{Poisson}(\lambda)$ Galton–Watson trees.
- `Papers.arxiv_2303_11402.binaryTree_bondDrawProb_zero_example`,
  `Papers.arxiv_2303_11402.binaryTree_bondDrawProb_pos_example`,
  `Papers.arxiv_2303_11402.poissonFour_bondDrawProb_zero_example`,
  `Papers.arxiv_2303_11402.poissonFour_bondDrawProb_pos_example`: concrete intended-domain
  witnesses of both zero-draw and positive-draw regimes.

## Source correspondence

- `Paper_draft_4.tex`:
  - §1.3:
    `binomial_bondDrawProb_eq_zero_iff`, `poisson_bondDrawProb_eq_zero_iff`.
  - §4.2 (`\label{sec:binomial_bond}`, `\label{g_{p,q,bin}}`, `\label{x_{p,q,bin}}`,
    `\label{g_{p,q}(x_{p,q})_binomial}`): `gwGameMap_binomial`,
    `deriv_gwGameMap_iter_two_binomial`,
    `binomialInflection`, `deriv_binomialInner_pos_iff`,
    `deriv_gwGameMap_iter_two_binomial_le_binomialInflection`,
    `deriv_gwGameMap_iter_two_binomialInflection_le_one_iff`, `gwGameMap_binomialInflection`,
    `gwGameMap_iter_two_binomialInflection_le`, `lt_gwGameMap_binomialInflection_iff`,
    `binomial_bondDrawProb_eq_zero_iff`, `binomial_siteDrawProb_eq_zero_iff`.
  - §4.2: `binomial_one_eq_dirac`, `regular_bondDrawProb_eq_zero_iff`,
    `regular_siteDrawProb_eq_zero_iff`, `regular_bondDrawProb_eq_zero_of_le_one`.
  - §4.3 (`\label{sec:Poisson_bond}`, `\label{g_{p,q,lambda}^{(2)}_derivative}`,
    `\label{x_{p,q,lambda}}`, `\label{max_g_{p,q,lambda}^{(2)}_derivative}`,
    `\label{max_g_{p,q,lambda}^{(2)}_derivative_bounded_by_1}`):
    `gwGameMap_poissonMeasure`, `deriv_gwGameMap_iter_two_poissonMeasure`, `poissonInflection`,
    `deriv_poissonExponent_pos_iff`, `deriv_gwGameMap_iter_two_poissonInflection`,
    `deriv_gwGameMap_iter_two_poissonMeasure_le`, `log_le_mul_exp_neg_one`,
    `gwGameMap_iter_two_poissonInflection_le`, `lt_gwGameMap_poissonInflection_iff`,
    `poisson_bondDrawProb_eq_zero_iff`, `poisson_siteDrawProb_eq_zero_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_11402

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal MeasureTheory Topology

/-! ### 1. Binomial Galton–Watson trees and zero-draw phase transition -/

section BinomialGW

private lemma mul_pow_succ_add_one_ge (d : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (d + 1 : ℝ) * s ^ d ≤ (d : ℝ) * s ^ (d + 1) + 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    push_cast
    have hsq : 0 ≤ ((d : ℝ) + 1) * s ^ d * (s - 1) ^ 2 := by positivity
    have hid : ((d : ℝ) + 1) * s ^ (d + 2) + 1 - ((d : ℝ) + 1 + 1) * s ^ (d + 1) =
        ((d : ℝ) * s ^ (d + 1) + 1 - ((d : ℝ) + 1) * s ^ d) +
          ((d : ℝ) + 1) * s ^ d * (s - 1) ^ 2 := by
      simp only [pow_succ]
      ring
    linarith

private lemma pow_succ_add_ge (d : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (d + 1 : ℝ) * s ≤ s ^ (d + 1) + (d : ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    push_cast
    have hmul : 0 ≤ s * (s ^ (d + 1) + (d : ℝ) - ((d : ℝ) + 1) * s) :=
      mul_nonneg hs (sub_nonneg.mpr ih)
    have hsq : 0 ≤ ((d : ℝ) + 1) * (s - 1) ^ 2 := by positivity
    have hid : s ^ (d + 2) + ((d : ℝ) + 1) - ((d : ℝ) + 1 + 1) * s =
        s * (s ^ (d + 1) + (d : ℝ) - ((d : ℝ) + 1) * s) + ((d : ℝ) + 1) * (s - 1) ^ 2 := by
      simp only [pow_succ]
      ring
    linarith

private lemma one_add_mul_one_sub_pow_le {d : ℕ} (hd : 1 ≤ d) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) :
    (d + 1 : ℝ) * y * (1 - y) ^ d ≤ ((d : ℝ) / (d + 1 : ℝ)) ^ d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < d + 1 := by positivity
  let s : ℝ := (d + 1 : ℝ) * (1 - y) / (d : ℝ)
  have hs : 0 ≤ s := div_nonneg (mul_nonneg hd1_pos.le (sub_nonneg.mpr hy.2)) hd_pos.le
  have hy_eq : (d + 1 : ℝ) * y = (d + 1 : ℝ) - (d : ℝ) * s := by
    dsimp only [s]
    field_simp [hd_pos.ne']
    ring
  have h1y_eq : 1 - y = (d : ℝ) / (d + 1 : ℝ) * s := by
    dsimp only [s]
    field_simp [hd_pos.ne', hd1_pos.ne']
  have hbound : (d + 1 : ℝ) * y * s ^ d ≤ 1 := by
    have hstep := mul_pow_succ_add_one_ge d hs
    have hid : (d + 1 : ℝ) * y * s ^ d = (d + 1 : ℝ) * s ^ d - (d : ℝ) * s ^ (d + 1) := by
      rw [hy_eq, pow_succ]
      ring
    linarith
  have hpow : (1 - y) ^ d = ((d : ℝ) / (d + 1 : ℝ)) ^ d * s ^ d := by rw [h1y_eq, mul_pow]
  calc
    (d + 1 : ℝ) * y * (1 - y) ^ d
      = ((d : ℝ) / (d + 1 : ℝ)) ^ d * ((d + 1 : ℝ) * y * s ^ d) := by rw [hpow]; ring
    _ ≤ ((d : ℝ) / (d + 1 : ℝ)) ^ d * 1 :=
      mul_le_mul_of_nonneg_left hbound (pow_nonneg (div_nonneg hd_pos.le hd1_pos.le) d)
    _ = ((d : ℝ) / (d + 1 : ℝ)) ^ d := mul_one _

private lemma one_sub_coe_mul_q_pos (π : unitInterval) {p q : ℝ} (hpq : MemGameParams p q) :
    0 < 1 - (π : ℝ) * q := by
  have hπ1 : (π : ℝ) ≤ 1 := unitInterval.le_one π
  have hmul : (π : ℝ) * q ≤ q := by nlinarith [hpq.q_nonneg]
  linarith [hpq.q_lt_one]

private lemma one_sub_coe_mul_q_le_one (π : unitInterval) {p q : ℝ} (hpq : MemGameParams p q) :
    1 - (π : ℝ) * q ≤ 1 := by
  nlinarith [unitInterval.nonneg π, hpq.q_nonneg]

/-- For $d \ge 1$ and $\pi \in (0, 1]$, the atom at $0$ of $\mathrm{Binomial}(d, \pi)$ satisfies
$\chi(\{0\}) = (1 - \pi)^d < 1$. -/
theorem binomial_real_zero_lt_one {d : ℕ} (hd : 1 ≤ d) {π : unitInterval} (hπ : 0 < (π : ℝ)) :
    (ProbabilityTheory.binomial d π).real {0} < 1 := by
  rw [ProbabilityTheory.binomial_real_zero]
  exact pow_lt_one₀ (sub_nonneg.mpr (unitInterval.le_one π)) (by linarith) (by omega)

/-- Closed-form expression for `gwGameMap` when $\chi$ is $\mathrm{Binomial}(d, \pi)$:
$g_{p,q}(x) = (1 - q) - (1 - p - q)(1 - \pi + \pi x)^d$. -/
theorem gwGameMap_binomial (d : ℕ) (π : unitInterval) (p q x : ℝ) :
    gwGameMap (ProbabilityTheory.binomial d π) p q x =
      (1 - q) - (1 - p - q) * (1 - (π : ℝ) + (π : ℝ) * x) ^ d := by
  rw [gwGameMap_apply, TauCeti.Probability.pgf_binomial]

private lemma hasDerivAt_gwGameMap_binomial (d : ℕ) (π : unitInterval) (p q x : ℝ) :
    HasDerivAt (gwGameMap (ProbabilityTheory.binomial d π) p q)
      (-(1 - p - q) * (π : ℝ) * (d : ℝ) * (1 - (π : ℝ) + (π : ℝ) * x) ^ (d - 1)) x := by
  rw [funext (gwGameMap_binomial d π p q)]
  have hu : HasDerivAt (fun y : ℝ ↦ 1 - (π : ℝ) + (π : ℝ) * y) (π : ℝ) x := by
    simpa using ((hasDerivAt_id x).const_mul (π : ℝ)).const_add (1 - (π : ℝ))
  have hpow : HasDerivAt (fun y : ℝ ↦ (1 - (π : ℝ) + (π : ℝ) * y) ^ d)
      ((d : ℝ) * (1 - (π : ℝ) + (π : ℝ) * x) ^ (d - 1) * (π : ℝ)) x := hu.pow d
  convert (hpow.const_mul (1 - p - q)).const_sub (1 - q) using 1
  ring

/-- Derivative of `gwGameMap` for $\mathrm{Binomial}(d, \pi)$:
$g'_{p,q}(x) = -(1 - p - q)\pi d (1 - \pi + \pi x)^{d - 1}$. -/
theorem deriv_gwGameMap_binomial (d : ℕ) (π : unitInterval) (p q x : ℝ) :
    deriv (gwGameMap (ProbabilityTheory.binomial d π) p q) x =
      -(1 - p - q) * (π : ℝ) * (d : ℝ) * (1 - (π : ℝ) + (π : ℝ) * x) ^ (d - 1) :=
  (hasDerivAt_gwGameMap_binomial d π p q x).deriv

/-- Derivative of the second iterate `(gwGameMap (binomial d π) p q)^[2]`:
$\frac{d}{dx} g_{p,q}^{(2)}(x) = (1 - p - q)^2 \pi^2 d^2
\bigl[(1 - \pi q)(1 - \pi + \pi x) - \pi(1 - p - q)(1 - \pi + \pi x)^{d + 1}\bigr]^{d - 1}$. -/
theorem deriv_gwGameMap_iter_two_binomial (d : ℕ) (π : unitInterval) (p q x : ℝ) :
    deriv ((gwGameMap (ProbabilityTheory.binomial d π) p q)^[2]) x =
      (1 - p - q) ^ 2 * (π : ℝ) ^ 2 * (d : ℝ) ^ 2 *
        ((1 - (π : ℝ) * q) * (1 - (π : ℝ) + (π : ℝ) * x) -
          (π : ℝ) * (1 - p - q) * (1 - (π : ℝ) + (π : ℝ) * x) ^ (d + 1)) ^ (d - 1) := by
  let g := gwGameMap (ProbabilityTheory.binomial d π) p q
  have hcomp : HasDerivAt (g^[2])
      ((-(1 - p - q) * (π : ℝ) * (d : ℝ) * (1 - (π : ℝ) + (π : ℝ) * g x) ^ (d - 1)) *
        (-(1 - p - q) * (π : ℝ) * (d : ℝ) * (1 - (π : ℝ) + (π : ℝ) * x) ^ (d - 1))) x := by
    rw [funext (gwGameMap_iter_two_apply (ProbabilityTheory.binomial d π) p q)]
    exact (hasDerivAt_gwGameMap_binomial d π p q (g x)).comp x
      (hasDerivAt_gwGameMap_binomial d π p q x)
  rw [hcomp.deriv]
  have hgx : (1 - (π : ℝ) + (π : ℝ) * g x) * (1 - (π : ℝ) + (π : ℝ) * x) =
      (1 - (π : ℝ) * q) * (1 - (π : ℝ) + (π : ℝ) * x) -
        (π : ℝ) * (1 - p - q) * (1 - (π : ℝ) + (π : ℝ) * x) ^ (d + 1) := by
    dsimp only [g]
    rw [gwGameMap_binomial, pow_succ]
    ring
  calc
    (-(1 - p - q) * (π : ℝ) * (d : ℝ) * (1 - (π : ℝ) + (π : ℝ) * g x) ^ (d - 1)) *
        (-(1 - p - q) * (π : ℝ) * (d : ℝ) * (1 - (π : ℝ) + (π : ℝ) * x) ^ (d - 1))
      = (1 - p - q) ^ 2 * (π : ℝ) ^ 2 * (d : ℝ) ^ 2 *
          ((1 - (π : ℝ) + (π : ℝ) * g x) ^ (d - 1) *
            (1 - (π : ℝ) + (π : ℝ) * x) ^ (d - 1)) := by ring
    _ = (1 - p - q) ^ 2 * (π : ℝ) ^ 2 * (d : ℝ) ^ 2 *
          ((1 - (π : ℝ) * q) * (1 - (π : ℝ) + (π : ℝ) * x) -
            (π : ℝ) * (1 - p - q) * (1 - (π : ℝ) + (π : ℝ) * x) ^ (d + 1)) ^ (d - 1) := by
      rw [← mul_pow (1 - (π : ℝ) + (π : ℝ) * g x) (1 - (π : ℝ) + (π : ℝ) * x) (d - 1), hgx]

private noncomputable def binomU0 (d : ℕ) (π p q : ℝ) : ℝ :=
  ((1 - π * q) / ((d + 1 : ℝ) * π * (1 - p - q))) ^ ((1 : ℝ) / (d : ℝ))

/-- Inflection point
$x_{p,q} = \pi^{-1}\left(\frac{1 - \pi q}{(d + 1)\pi(1 - p - q)}\right)^{1/d} + 1 - \pi^{-1}$
at which the derivative of $g_{p,q}^{(2)}$ attains its maximum for $\mathrm{Binomial}(d, \pi)$. -/
noncomputable def binomialInflection (d : ℕ) (π p q : ℝ) : ℝ :=
  π⁻¹ * ((1 - π * q) / ((d + 1 : ℝ) * π * (1 - p - q))) ^ ((1 : ℝ) / (d : ℝ)) + 1 - π⁻¹

/-- Definitional unfolding of `binomialInflection`. -/
theorem binomialInflection_def (d : ℕ) (π p q : ℝ) :
    binomialInflection d π p q =
      π⁻¹ * ((1 - π * q) / ((d + 1 : ℝ) * π * (1 - p - q))) ^ ((1 : ℝ) / (d : ℝ)) + 1 - π⁻¹ := by
  rfl

private lemma binomU0_pos (d : ℕ) (π : unitInterval) (hπ : 0 < (π : ℝ)) {p q : ℝ}
    (hpq : MemGameParams p q) : 0 < binomU0 d (π : ℝ) p q := by
  have hnum : 0 < 1 - (π : ℝ) * q := one_sub_coe_mul_q_pos π hpq
  have hden : 0 < (d + 1 : ℝ) * (π : ℝ) * (1 - p - q) :=
    mul_pos (mul_pos (by positivity) hπ) hpq.safe_pos
  exact Real.rpow_pos_of_pos (div_pos hnum hden) _

private lemma binomU0_pow {d : ℕ} (hd : 1 ≤ d) (π : unitInterval) (hπ : 0 < (π : ℝ)) {p q : ℝ}
    (hpq : MemGameParams p q) :
    binomU0 d (π : ℝ) p q ^ d =
      (1 - (π : ℝ) * q) / ((d + 1 : ℝ) * (π : ℝ) * (1 - p - q)) := by
  have hnum : 0 < 1 - (π : ℝ) * q := one_sub_coe_mul_q_pos π hpq
  have hden : 0 < (d + 1 : ℝ) * (π : ℝ) * (1 - p - q) :=
    mul_pos (mul_pos (by positivity) hπ) hpq.safe_pos
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [binomU0, ← Real.rpow_natCast, ← Real.rpow_mul (div_pos hnum hden).le,
    one_div_mul_cancel hd_ne, Real.rpow_one]

private lemma binomU0_pow_eq {d : ℕ} (hd : 1 ≤ d) (π : unitInterval) (hπ : 0 < (π : ℝ))
    {p q : ℝ} (hpq : MemGameParams p q) :
    (d + 1 : ℝ) * (π : ℝ) * (1 - p - q) * binomU0 d (π : ℝ) p q ^ d = 1 - (π : ℝ) * q := by
  have hden : (d + 1 : ℝ) * (π : ℝ) * (1 - p - q) ≠ 0 :=
    (mul_pos (mul_pos (by positivity) hπ) hpq.safe_pos).ne'
  rw [binomU0_pow hd π hπ hpq, mul_div_cancel₀ _ hden]

private lemma affine_binomialInflection (d : ℕ) {π : ℝ} (hπ : π ≠ 0) (p q : ℝ) :
    1 - π + π * binomialInflection d π p q = binomU0 d π p q := by
  rw [binomialInflection_def]
  change 1 - π + π * (π⁻¹ * binomU0 d π p q + 1 - π⁻¹) = binomU0 d π p q
  field_simp [hπ]
  ring

/-- Sign of the derivative of the inner polynomial
$f_1(x) = (1 - \pi q)(1 - \pi + \pi x) - \pi(1 - p - q)(1 - \pi + \pi x)^{d + 1}$:
whenever $1 - \pi + \pi x \ge 0$ (in particular on $[0, \infty)$),
$f'_1(x) > 0 \iff x < x_{p,q}$. -/
theorem deriv_binomialInner_pos_iff {d : ℕ} (hd : 1 ≤ d) (π : unitInterval) (hπ : 0 < (π : ℝ))
    {p q : ℝ} (hpq : MemGameParams p q) {x : ℝ} (hx : 0 ≤ 1 - (π : ℝ) + (π : ℝ) * x) :
    0 < deriv (fun y : ℝ ↦ (1 - (π : ℝ) * q) * (1 - (π : ℝ) + (π : ℝ) * y) -
          (π : ℝ) * (1 - p - q) * (1 - (π : ℝ) + (π : ℝ) * y) ^ (d + 1)) x ↔
      x < binomialInflection d (π : ℝ) p q := by
  have hu : HasDerivAt (fun y : ℝ ↦ 1 - (π : ℝ) + (π : ℝ) * y) (π : ℝ) x := by
    simpa using ((hasDerivAt_id x).const_mul (π : ℝ)).const_add (1 - (π : ℝ))
  have hf1 : HasDerivAt (fun y : ℝ ↦ (1 - (π : ℝ) * q) * (1 - (π : ℝ) + (π : ℝ) * y) -
        (π : ℝ) * (1 - p - q) * (1 - (π : ℝ) + (π : ℝ) * y) ^ (d + 1))
      ((π : ℝ) * (1 - (π : ℝ) * q) -
        (d + 1 : ℝ) * (π : ℝ) ^ 2 * (1 - p - q) * (1 - (π : ℝ) + (π : ℝ) * x) ^ d) x := by
    convert (hu.const_mul (1 - (π : ℝ) * q)).sub
      ((hu.pow (d + 1)).const_mul ((π : ℝ) * (1 - p - q))) using 1
    push_cast
    ring
  rw [hf1.deriv, sub_pos]
  let u₀ := binomU0 d (π : ℝ) p q
  have hu0_pos : 0 < u₀ := binomU0_pos d π hπ hpq
  have hu0_id := binomU0_pow_eq hd π hπ hpq
  have hfac_pos : 0 < (d + 1 : ℝ) * (π : ℝ) * (1 - p - q) :=
    mul_pos (mul_pos (by positivity) hπ) hpq.safe_pos
  have hstep1 : (d + 1 : ℝ) * (π : ℝ) ^ 2 * (1 - p - q) * (1 - (π : ℝ) + (π : ℝ) * x) ^ d <
      (π : ℝ) * (1 - (π : ℝ) * q) ↔
      (1 - (π : ℝ) + (π : ℝ) * x) ^ d < u₀ ^ d := by
    have hL : (d + 1 : ℝ) * (π : ℝ) ^ 2 * (1 - p - q) * (1 - (π : ℝ) + (π : ℝ) * x) ^ d =
        (π : ℝ) * ((d + 1 : ℝ) * (π : ℝ) * (1 - p - q)) *
          (1 - (π : ℝ) + (π : ℝ) * x) ^ d := by ring
    have hR : (π : ℝ) * (1 - (π : ℝ) * q) =
        (π : ℝ) * ((d + 1 : ℝ) * (π : ℝ) * (1 - p - q)) * u₀ ^ d := by
      dsimp only [u₀]
      rw [← hu0_id]
      ring
    rw [hL, hR]
    exact mul_lt_mul_iff_right₀ (mul_pos hπ hfac_pos)
  rw [hstep1, pow_lt_pow_iff_left₀ hx hu0_pos.le (by omega : d ≠ 0)]
  have hx0 : u₀ = 1 - (π : ℝ) + (π : ℝ) * binomialInflection d (π : ℝ) p q :=
    (affine_binomialInflection d hπ.ne' p q).symm
  rw [hx0]
  exact ⟨fun h ↦ lt_of_mul_lt_mul_left (by linarith) hπ.le,
    fun h ↦ by linarith [mul_lt_mul_of_pos_left h hπ]⟩

/-- Evaluation of `gwGameMap` at `binomialInflection`:
$g_{p,q}(x_{p,q}) = \frac{(d + 1)\pi - 1 - d\pi q}{(d + 1)\pi}$. -/
theorem gwGameMap_binomialInflection {d : ℕ} (hd : 1 ≤ d) (π : unitInterval) (hπ : 0 < (π : ℝ))
    {p q : ℝ} (hpq : MemGameParams p q) :
    gwGameMap (ProbabilityTheory.binomial d π) p q (binomialInflection d (π : ℝ) p q) =
      ((d + 1 : ℝ) * (π : ℝ) - 1 - (d : ℝ) * (π : ℝ) * q) / ((d + 1 : ℝ) * (π : ℝ)) := by
  have hs_ne : 1 - p - q ≠ 0 := hpq.safe_pos.ne'
  have hd1_ne : (d + 1 : ℝ) ≠ 0 := by positivity
  rw [gwGameMap_binomial, affine_binomialInflection d hπ.ne' p q, binomU0_pow hd π hπ hpq]
  field_simp [hπ.ne', hs_ne, hd1_ne]
  ring

/-- Evaluation of `(gwGameMap (binomial d π) p q)^[2]` at `binomialInflection`:
$g_{p,q}^{(2)}(x_{p,q}) = (1 - q) - (1 - p - q)\left(\frac{d(1 - \pi q)}{d + 1}\right)^d$. -/
theorem gwGameMap_iter_two_binomialInflection {d : ℕ} (hd : 1 ≤ d) (π : unitInterval)
    (hπ : 0 < (π : ℝ)) {p q : ℝ} (hpq : MemGameParams p q) :
    (gwGameMap (ProbabilityTheory.binomial d π) p q)^[2] (binomialInflection d (π : ℝ) p q) =
      (1 - q) - (1 - p - q) * ((d : ℝ) * (1 - (π : ℝ) * q) / (d + 1 : ℝ)) ^ d := by
  have hd1_ne : (d + 1 : ℝ) ≠ 0 := by positivity
  rw [gwGameMap_iter_two_apply, gwGameMap_binomialInflection hd π hπ hpq, gwGameMap_binomial]
  have harg : 1 - (π : ℝ) + (π : ℝ) *
      (((d + 1 : ℝ) * (π : ℝ) - 1 - (d : ℝ) * (π : ℝ) * q) / ((d + 1 : ℝ) * (π : ℝ))) =
      (d : ℝ) * (1 - (π : ℝ) * q) / (d + 1 : ℝ) := by
    field_simp [hπ.ne', hd1_ne]
    ring
  rw [harg]

/-- On $[0, 1]$, the derivative of `(gwGameMap (binomial d π) p q)^[2]` is bounded above by its
value at `binomialInflection`. -/
theorem deriv_gwGameMap_iter_two_binomial_le_binomialInflection {d : ℕ} (hd : 1 ≤ d)
    (π : unitInterval) (hπ : 0 < (π : ℝ)) {p q : ℝ} (hpq : MemGameParams p q) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    deriv ((gwGameMap (ProbabilityTheory.binomial d π) p q)^[2]) x ≤
      deriv ((gwGameMap (ProbabilityTheory.binomial d π) p q)^[2])
        (binomialInflection d (π : ℝ) p q) := by
  rw [deriv_gwGameMap_iter_two_binomial, deriv_gwGameMap_iter_two_binomial,
    affine_binomialInflection d hπ.ne' p q]
  let u : ℝ := 1 - (π : ℝ) + (π : ℝ) * x
  let u₀ : ℝ := binomU0 d (π : ℝ) p q
  have hπ0 : 0 ≤ (π : ℝ) := unitInterval.nonneg π
  have hπ1 : (π : ℝ) ≤ 1 := unitInterval.le_one π
  have hu_nn : 0 ≤ u := by dsimp only [u]; nlinarith [hx.1]
  have hu0_pos : 0 < u₀ := binomU0_pos d π hπ hpq
  have hg_mem : gwGameMap (ProbabilityTheory.binomial d π) p q x ∈ Icc (0 : ℝ) 1 :=
    mapsTo_gwGameMap_Icc (ProbabilityTheory.binomial d π) hpq hx
  have hf1_eq : (1 - (π : ℝ) * q) * u - (π : ℝ) * (1 - p - q) * u ^ (d + 1) =
      (1 - (π : ℝ) + (π : ℝ) * gwGameMap (ProbabilityTheory.binomial d π) p q x) * u := by
    rw [gwGameMap_binomial, pow_succ]
    dsimp only [u]
    ring
  have hf1_nn : 0 ≤ (1 - (π : ℝ) * q) * u - (π : ℝ) * (1 - p - q) * u ^ (d + 1) := by
    rw [hf1_eq]
    exact mul_nonneg (by nlinarith [hg_mem.1]) hu_nn
  have hs : 0 ≤ u / u₀ := div_nonneg hu_nn hu0_pos.le
  have hpoly : (d + 1 : ℝ) * u₀ ^ d * u - u ^ (d + 1) ≤ (d : ℝ) * u₀ ^ (d + 1) := by
    have hstep := pow_succ_add_ge d hs
    have hmul := mul_le_mul_of_nonneg_left hstep (pow_pos hu0_pos (d + 1)).le
    have h1 : u₀ ^ (d + 1) * ((d + 1 : ℝ) * (u / u₀)) = (d + 1 : ℝ) * u₀ ^ d * u := by
      rw [pow_succ]
      field_simp [hu0_pos.ne']
    have h2 : u₀ ^ (d + 1) * ((u / u₀) ^ (d + 1) + (d : ℝ)) =
        u ^ (d + 1) + (d : ℝ) * u₀ ^ (d + 1) := by
      rw [div_pow]
      field_simp [(pow_pos hu0_pos (d + 1)).ne']
    linarith
  have hf1_le : (1 - (π : ℝ) * q) * u - (π : ℝ) * (1 - p - q) * u ^ (d + 1) ≤
      (1 - (π : ℝ) * q) * u₀ - (π : ℝ) * (1 - p - q) * u₀ ^ (d + 1) := by
    have hu0_id := binomU0_pow_eq hd π hπ hpq
    have hA : 0 ≤ (π : ℝ) * (1 - p - q) := mul_nonneg hπ0 hpq.safe_nonneg
    have hmul := mul_le_mul_of_nonneg_left hpoly hA
    have hL : (π : ℝ) * (1 - p - q) * ((d + 1 : ℝ) * u₀ ^ d * u - u ^ (d + 1)) =
        (1 - (π : ℝ) * q) * u - (π : ℝ) * (1 - p - q) * u ^ (d + 1) := by
      calc
        (π : ℝ) * (1 - p - q) * ((d + 1 : ℝ) * u₀ ^ d * u - u ^ (d + 1))
          = ((d + 1 : ℝ) * (π : ℝ) * (1 - p - q) * u₀ ^ d) * u -
              (π : ℝ) * (1 - p - q) * u ^ (d + 1) := by ring
        _ = (1 - (π : ℝ) * q) * u - (π : ℝ) * (1 - p - q) * u ^ (d + 1) := by
          dsimp only [u₀]
          rw [hu0_id]
    have hR : (π : ℝ) * (1 - p - q) * ((d : ℝ) * u₀ ^ (d + 1)) =
        (1 - (π : ℝ) * q) * u₀ - (π : ℝ) * (1 - p - q) * u₀ ^ (d + 1) := by
      calc
        (π : ℝ) * (1 - p - q) * ((d : ℝ) * u₀ ^ (d + 1))
          = ((d + 1 : ℝ) * (π : ℝ) * (1 - p - q) * u₀ ^ d) * u₀ -
              (π : ℝ) * (1 - p - q) * u₀ ^ (d + 1) := by
            rw [pow_succ]
            ring
        _ = (1 - (π : ℝ) * q) * u₀ - (π : ℝ) * (1 - p - q) * u₀ ^ (d + 1) := by
          dsimp only [u₀]
          rw [hu0_id]
    linarith
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf1_nn hf1_le (d - 1)) (by positivity)

/-- Characterization of when the maximum derivative at `binomialInflection` is at most $1$:
$\frac{d}{dx} g_{p,q}^{(2)}(x_{p,q}) \le 1 \iff
(1 - p - q)\pi(1 - \pi q)^{d - 1} \le \frac{(d + 1)^{d - 1}}{d^d}$. -/
theorem deriv_gwGameMap_iter_two_binomialInflection_le_one_iff {d : ℕ} (hd : 1 ≤ d)
    (π : unitInterval) (hπ : 0 < (π : ℝ)) {p q : ℝ} (hpq : MemGameParams p q) :
    deriv ((gwGameMap (ProbabilityTheory.binomial d π) p q)^[2])
        (binomialInflection d (π : ℝ) p q) ≤ 1 ↔
      (1 - p - q) * (π : ℝ) * (1 - (π : ℝ) * q) ^ (d - 1) ≤
        (d + 1 : ℝ) ^ (d - 1) / (d : ℝ) ^ d := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  rw [deriv_gwGameMap_iter_two_binomial, affine_binomialInflection (k + 1) hπ.ne' p q]
  simp only [Nat.add_sub_cancel]
  let A : ℝ := (1 - p - q) * (π : ℝ)
  let B : ℝ := 1 - (π : ℝ) * q
  let D : ℝ := ((k + 1 : ℕ) : ℝ)
  let D₁ : ℝ := ((k + 1 : ℕ) : ℝ) + 1
  let u₀ : ℝ := binomU0 (k + 1) (π : ℝ) p q
  have hA_pos : 0 < A := mul_pos hpq.safe_pos hπ
  have hB_pos : 0 < B := one_sub_coe_mul_q_pos π hpq
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hD1_pos : 0 < D₁ := by dsimp only [D₁]; positivity
  have hu0_pos : 0 < u₀ := binomU0_pos (k + 1) π hπ hpq
  have hu0_id : D₁ * A * u₀ ^ (k + 1) = B := by
    simpa [A, B, D₁, u₀, mul_assoc, mul_comm, mul_left_comm] using
      binomU0_pow_eq (by omega : 1 ≤ k + 1) π hπ hpq
  have hf1_u0 : B * u₀ - (π : ℝ) * (1 - p - q) * u₀ ^ (k + 2) = D * A * u₀ ^ (k + 2) := by
    have h1 : B * u₀ = D₁ * A * u₀ ^ (k + 2) := by
      calc
        B * u₀ = (D₁ * A * u₀ ^ (k + 1)) * u₀ := by rw [hu0_id]
        _ = D₁ * A * u₀ ^ (k + 2) := by rw [pow_succ]; ring
    rw [h1]
    dsimp only [A, D, D₁]
    push_cast
    ring
  have hC_eq : (1 - p - q) ^ 2 * (π : ℝ) ^ 2 * D ^ 2 *
      (B * u₀ - (π : ℝ) * (1 - p - q) * u₀ ^ (k + 2)) ^ k = (A * D * u₀ ^ k) ^ (k + 2) := by
    rw [hf1_u0]
    calc
      (1 - p - q) ^ 2 * (π : ℝ) ^ 2 * D ^ 2 * (D * A * u₀ ^ (k + 2)) ^ k
        = (A ^ 2 * A ^ k) * (D ^ 2 * D ^ k) * (u₀ ^ (k + 2)) ^ k := by
          simp only [A, mul_pow]
          ring
      _ = A ^ (k + 2) * D ^ (k + 2) * (u₀ ^ k) ^ (k + 2) := by
          rw [← pow_add, ← pow_add, Nat.add_comm 2 k, ← pow_mul, ← pow_mul,
            Nat.mul_comm (k + 2) k]
      _ = (A * D * u₀ ^ k) ^ (k + 2) := by simp only [mul_pow]
  have hbase_nn : 0 ≤ A * D * u₀ ^ k := by positivity
  have hpow_k1 : (A * D * u₀ ^ k) ^ (k + 1) = A * D ^ (k + 1) * B ^ k / D₁ ^ k := by
    have hu0_pow : u₀ ^ (k + 1) = B / (D₁ * A) := by
      exact eq_div_of_mul_eq (mul_pos hD1_pos hA_pos).ne' (by linarith [hu0_id])
    calc
      (A * D * u₀ ^ k) ^ (k + 1)
        = A ^ (k + 1) * D ^ (k + 1) * (u₀ ^ (k + 1)) ^ k := by
          simp only [mul_pow, ← pow_mul, Nat.mul_comm k (k + 1)]
      _ = A * A ^ k * D ^ (k + 1) * (B ^ k / (D₁ ^ k * A ^ k)) := by
          rw [hu0_pow, div_pow, mul_pow D₁ A k, pow_succ' A k]
      _ = A * D ^ (k + 1) * B ^ k / D₁ ^ k := by
          have hAk : A ^ k ≠ 0 := (pow_pos hA_pos k).ne'
          have hD1k : D₁ ^ k ≠ 0 := (pow_pos hD1_pos k).ne'
          exact eq_div_of_mul_eq hD1k (by
            calc
              A * A ^ k * D ^ (k + 1) * (B ^ k / (D₁ ^ k * A ^ k)) * D₁ ^ k
                = A * D ^ (k + 1) * ((D₁ ^ k * A ^ k) * (B ^ k / (D₁ ^ k * A ^ k))) := by ring
              _ = A * D ^ (k + 1) * B ^ k := by rw [mul_div_cancel₀ _ (mul_ne_zero hD1k hAk)])
  change (1 - p - q) ^ 2 * (π : ℝ) ^ 2 * D ^ 2 *
      (B * u₀ - (π : ℝ) * (1 - p - q) * u₀ ^ (k + 2)) ^ k ≤ 1 ↔
      A * B ^ k ≤ D₁ ^ k / D ^ (k + 1)
  rw [hC_eq]
  have h1 : (A * D * u₀ ^ k) ^ (k + 2) ≤ 1 ↔ A * D * u₀ ^ k ≤ 1 := by
    simpa using pow_le_pow_iff_left₀ hbase_nn zero_le_one (n := k + 2) (by omega)
  have h2 : A * D * u₀ ^ k ≤ 1 ↔ (A * D * u₀ ^ k) ^ (k + 1) ≤ 1 := by
    simpa using (pow_le_pow_iff_left₀ hbase_nn zero_le_one (n := k + 1) (by omega)).symm
  rw [h1, h2, hpow_k1, div_le_one (pow_pos hD1_pos k), le_div_iff₀ (pow_pos hD_pos (k + 1))]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- When $(1 - p - q)\pi(1 - \pi q)^{d - 1} \le \frac{(d + 1)^{d - 1}}{d^d}$, the derivative of
`(gwGameMap (binomial d π) p q)^[2]` is bounded above by $1$ throughout $[0, 1]$. -/
theorem deriv_gwGameMap_iter_two_binomial_le_one {d : ℕ} (hd : 1 ≤ d) (π : unitInterval)
    (hπ : 0 < (π : ℝ)) {p q : ℝ} (hpq : MemGameParams p q)
    (hle : (1 - p - q) * (π : ℝ) * (1 - (π : ℝ) * q) ^ (d - 1) ≤
      (d + 1 : ℝ) ^ (d - 1) / (d : ℝ) ^ d)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    deriv ((gwGameMap (ProbabilityTheory.binomial d π) p q)^[2]) x ≤ 1 :=
  (deriv_gwGameMap_iter_two_binomial_le_binomialInflection hd π hπ hpq hx).trans
    ((deriv_gwGameMap_iter_two_binomialInflection_le_one_iff hd π hπ hpq).mpr hle)

/-- For every admissible parameter pair $(p, q)$, the inflection point `binomialInflection`
satisfies $g_{p,q}^{(2)}(x_{p,q}) \le x_{p,q}$. -/
theorem gwGameMap_iter_two_binomialInflection_le {d : ℕ} (hd : 1 ≤ d) (π : unitInterval)
    (hπ : 0 < (π : ℝ)) {p q : ℝ} (hpq : MemGameParams p q) :
    (gwGameMap (ProbabilityTheory.binomial d π) p q)^[2] (binomialInflection d (π : ℝ) p q) ≤
      binomialInflection d (π : ℝ) p q := by
  rw [gwGameMap_iter_two_binomialInflection hd π hπ hpq]
  let u₀ : ℝ := binomU0 d (π : ℝ) p q
  let B : ℝ := 1 - (π : ℝ) * q
  let v : ℝ := (d : ℝ) * B / (d + 1 : ℝ)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < d + 1 := by positivity
  have hu0_pos : 0 < u₀ := binomU0_pos d π hπ hpq
  have hB_pos : 0 < B := one_sub_coe_mul_q_pos π hpq
  have hv_pos : 0 < v := div_pos (mul_pos hd_pos hB_pos) hd1_pos
  have hu0_id : (d + 1 : ℝ) * (π : ℝ) * (1 - p - q) * u₀ ^ d = B :=
    binomU0_pow_eq hd π hπ hpq
  have hpoly : ∀ {w : ℝ}, 0 < w →
      (d + 1 : ℝ) * w * u₀ ^ d ≤ (d : ℝ) * u₀ ^ (d + 1) + w ^ (d + 1) := by
    intro w hw
    have hstep := mul_pow_succ_add_one_ge d (div_nonneg hu0_pos.le hw.le)
    have hmul := mul_le_mul_of_nonneg_left hstep (pow_pos hw (d + 1)).le
    have h1 : w ^ (d + 1) * ((d + 1 : ℝ) * (u₀ / w) ^ d) = (d + 1 : ℝ) * w * u₀ ^ d := by
      calc
        w ^ (d + 1) * ((d + 1 : ℝ) * (u₀ / w) ^ d)
          = (d + 1 : ℝ) * w * (w ^ d * (u₀ ^ d / w ^ d)) := by rw [div_pow, pow_succ]; ring
        _ = (d + 1 : ℝ) * w * u₀ ^ d := by rw [mul_div_cancel₀ _ (pow_pos hw d).ne']
    have h2 : w ^ (d + 1) * ((d : ℝ) * (u₀ / w) ^ (d + 1) + 1) =
        (d : ℝ) * u₀ ^ (d + 1) + w ^ (d + 1) := by
      calc
        w ^ (d + 1) * ((d : ℝ) * (u₀ / w) ^ (d + 1) + 1)
          = (d : ℝ) * (w ^ (d + 1) * (u₀ ^ (d + 1) / w ^ (d + 1))) + w ^ (d + 1) := by
            rw [div_pow]; ring
        _ = (d : ℝ) * u₀ ^ (d + 1) + w ^ (d + 1) := by
            rw [mul_div_cancel₀ _ (pow_pos hw (d + 1)).ne']
    linarith
  have hpoly_v := hpoly hv_pos
  have hdiff : 0 ≤ (d + 1 : ℝ) * u₀ ^ d * (π : ℝ) *
      (binomialInflection d (π : ℝ) p q - ((1 - q) - (1 - p - q) * v ^ d)) := by
    have hx0 : (π : ℝ) * binomialInflection d (π : ℝ) p q = u₀ + (π : ℝ) - 1 := by
      linarith [affine_binomialInflection d hπ.ne' p q]
    have hB_eq : B = (d + 1 : ℝ) / (d : ℝ) * v := by
      dsimp only [v]
      field_simp [hd_pos.ne', hd1_pos.ne']
    have hid : (d + 1 : ℝ) * u₀ ^ d * (π : ℝ) *
        (binomialInflection d (π : ℝ) p q - ((1 - q) - (1 - p - q) * v ^ d)) =
        (d + 1 : ℝ) / (d : ℝ) *
          ((d : ℝ) * u₀ ^ (d + 1) + v ^ (d + 1) - (d + 1 : ℝ) * v * u₀ ^ d) := by
      calc
        (d + 1 : ℝ) * u₀ ^ d * (π : ℝ) *
            (binomialInflection d (π : ℝ) p q - ((1 - q) - (1 - p - q) * v ^ d))
          = (d + 1 : ℝ) * u₀ ^ d * ((π : ℝ) * binomialInflection d (π : ℝ) p q) -
              (d + 1 : ℝ) * u₀ ^ d * (π : ℝ) * (1 - q) +
              ((d + 1 : ℝ) * (π : ℝ) * (1 - p - q) * u₀ ^ d) * v ^ d := by ring
        _ = (d + 1 : ℝ) * u₀ ^ d * (u₀ + (π : ℝ) - 1) -
              (d + 1 : ℝ) * u₀ ^ d * (π : ℝ) * (1 - q) + B * v ^ d := by
            rw [hx0, hu0_id]
        _ = (d + 1 : ℝ) * u₀ ^ (d + 1) - (d + 1 : ℝ) * B * u₀ ^ d + B * v ^ d := by
            dsimp only [B]
            rw [pow_succ]
            ring
        _ = (d + 1 : ℝ) / (d : ℝ) *
              ((d : ℝ) * u₀ ^ (d + 1) + v ^ (d + 1) - (d + 1 : ℝ) * v * u₀ ^ d) := by
            rw [hB_eq, pow_succ]
            field_simp [hd_pos.ne']
            ring
    rw [hid]
    exact mul_nonneg (div_nonneg hd1_pos.le hd_pos.le) (by linarith)
  have hpos_fac : 0 < (d + 1 : ℝ) * u₀ ^ d * (π : ℝ) :=
    mul_pos (mul_pos hd1_pos (pow_pos hu0_pos d)) hπ
  have hsub : 0 ≤ binomialInflection d (π : ℝ) p q - ((1 - q) - (1 - p - q) * v ^ d) :=
    nonneg_of_mul_nonneg_right hdiff hpos_fac
  linarith

/-- Strict positivity $0 < x_{p,q}$ of `binomialInflection` for every $d \ge 1$, $\pi \in (0, 1]$,
and admissible $(p, q)$. -/
theorem binomialInflection_pos {d : ℕ} (hd : 1 ≤ d) (π : unitInterval) (hπ : 0 < (π : ℝ))
    {p q : ℝ} (hpq : MemGameParams p q) : 0 < binomialInflection d (π : ℝ) p q := by
  let u₀ : ℝ := binomU0 d (π : ℝ) p q
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < d + 1 := by positivity
  have hπ_mem : (π : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨unitInterval.nonneg π, unitInterval.le_one π⟩
  have h1π_nn : 0 ≤ 1 - (π : ℝ) := sub_nonneg.mpr hπ_mem.2
  have hu0_pos : 0 < u₀ := binomU0_pos d π hπ hpq
  have hstep1 : (d + 1 : ℝ) * (π : ℝ) * (1 - (π : ℝ)) ^ d ≤ ((d : ℝ) / (d + 1 : ℝ)) ^ d :=
    one_add_mul_one_sub_pow_le hd hπ_mem
  have hstep2 : ((d : ℝ) / (d + 1 : ℝ)) ^ d < 1 :=
    pow_lt_one₀ (div_nonneg hd_pos.le hd1_pos.le) ((div_lt_one hd1_pos).mpr (by linarith))
      (by omega)
  have hstep3 : (d + 1 : ℝ) * (π : ℝ) * (1 - p - q) * (1 - (π : ℝ)) ^ d < 1 - p - q := by
    have hlt1 : (d + 1 : ℝ) * (π : ℝ) * (1 - (π : ℝ)) ^ d < 1 := hstep1.trans_lt hstep2
    have hmul := mul_lt_mul_of_pos_right hlt1 hpq.safe_pos
    linarith
  have hstep4 : 1 - p - q ≤ 1 - (π : ℝ) * q := by
    have hmul : (π : ℝ) * q ≤ q := by nlinarith [hπ_mem.2, hpq.q_nonneg]
    linarith [hpq.p_nonneg]
  have hpow_lt : (1 - (π : ℝ)) ^ d < u₀ ^ d := by
    have hu0_id := binomU0_pow_eq hd π hπ hpq
    have hfac : 0 < (d + 1 : ℝ) * (π : ℝ) * (1 - p - q) :=
      mul_pos (mul_pos hd1_pos hπ) hpq.safe_pos
    exact lt_of_mul_lt_mul_left (by linarith) hfac.le
  have hu0_gt : 1 - (π : ℝ) < u₀ :=
    (pow_lt_pow_iff_left₀ h1π_nn hu0_pos.le (by omega : d ≠ 0)).mp hpow_lt
  have hx0 : (π : ℝ) * binomialInflection d (π : ℝ) p q = u₀ - (1 - (π : ℝ)) := by
    linarith [affine_binomialInflection d hπ.ne' p q]
  exact pos_of_mul_pos_right (by linarith) hπ.le

/-- In the supercritical draw regime
$(1 - p - q)\pi(1 - \pi q)^{d - 1} > \frac{(d + 1)^{d - 1}}{d^d}$, the inflection point
`binomialInflection` lies strictly inside $(0, 1)$. -/
theorem binomialInflection_mem_Ioo {d : ℕ} (hd : 1 ≤ d) (π : unitInterval) (hπ : 0 < (π : ℝ))
    {p q : ℝ} (hpq : MemGameParams p q)
    (hgt : (d + 1 : ℝ) ^ (d - 1) / (d : ℝ) ^ d <
      (1 - p - q) * (π : ℝ) * (1 - (π : ℝ) * q) ^ (d - 1)) :
    binomialInflection d (π : ℝ) p q ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨binomialInflection_pos hd π hπ hpq, ?_⟩
  let u₀ : ℝ := binomU0 d (π : ℝ) p q
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < d + 1 := by positivity
  have hu0_pos : 0 < u₀ := binomU0_pos d π hπ hpq
  have hB_pos : 0 < 1 - (π : ℝ) * q := one_sub_coe_mul_q_pos π hpq
  have hB_le1 : 1 - (π : ℝ) * q ≤ 1 := one_sub_coe_mul_q_le_one π hpq
  have hBk_le1 : (1 - (π : ℝ) * q) ^ (d - 1) ≤ 1 := pow_le_one₀ hB_pos.le hB_le1
  have hd1_pow : (d + 1 : ℝ) * (d + 1 : ℝ) ^ (d - 1) = (d + 1 : ℝ) ^ d := by
    rw [← pow_succ', Nat.sub_add_cancel hd]
  have hmul_gt : (d + 1 : ℝ) ^ d / (d : ℝ) ^ d <
      (d + 1 : ℝ) * (π : ℝ) * (1 - p - q) * (1 - (π : ℝ) * q) ^ (d - 1) := by
    have hm := mul_lt_mul_of_pos_left hgt hd1_pos
    calc
      (d + 1 : ℝ) ^ d / (d : ℝ) ^ d
        = (d + 1 : ℝ) * ((d + 1 : ℝ) ^ (d - 1) / (d : ℝ) ^ d) := by
            rw [← hd1_pow, mul_div_assoc]
      _ < (d + 1 : ℝ) * ((1 - p - q) * (π : ℝ) * (1 - (π : ℝ) * q) ^ (d - 1)) := hm
      _ = (d + 1 : ℝ) * (π : ℝ) * (1 - p - q) * (1 - (π : ℝ) * q) ^ (d - 1) := by ring
  have h1_lt : 1 < (d + 1 : ℝ) ^ d / (d : ℝ) ^ d := by
    rw [one_lt_div (pow_pos hd_pos d)]
    exact pow_lt_pow_left₀ (by linarith) hd_pos.le (by omega)
  have hden_gt1 : 1 < (d + 1 : ℝ) * (π : ℝ) * (1 - p - q) := by
    have hfac_pos : 0 < (d + 1 : ℝ) * (π : ℝ) * (1 - p - q) :=
      mul_pos (mul_pos hd1_pos hπ) hpq.safe_pos
    have hle : (d + 1 : ℝ) * (π : ℝ) * (1 - p - q) * (1 - (π : ℝ) * q) ^ (d - 1) ≤
        (d + 1 : ℝ) * (π : ℝ) * (1 - p - q) := by
      nlinarith
    linarith
  have hu0_pow_lt1 : u₀ ^ d < 1 ^ d := by
    have hu0_id := binomU0_pow_eq hd π hπ hpq
    have hfac_pos : 0 < (d + 1 : ℝ) * (π : ℝ) * (1 - p - q) :=
      mul_pos (mul_pos hd1_pos hπ) hpq.safe_pos
    rw [one_pow]
    exact lt_of_mul_lt_mul_left (by linarith) hfac_pos.le
  have hu0_lt1 : u₀ < 1 :=
    (pow_lt_pow_iff_left₀ hu0_pos.le zero_le_one (by omega : d ≠ 0)).mp hu0_pow_lt1
  have hx0 : (π : ℝ) * (1 - binomialInflection d (π : ℝ) p q) = 1 - u₀ := by
    linarith [affine_binomialInflection d hπ.ne' p q]
  have h1x_pos : 0 < 1 - binomialInflection d (π : ℝ) p q :=
    pos_of_mul_pos_right (by linarith) hπ.le
  linarith

/-- Characterization of $x_{p,q} < g_{p,q}(x_{p,q})$ at `binomialInflection`:
$x_{p,q} < g_{p,q}(x_{p,q}) \iff
\frac{(d + 1)^{d - 1}}{d^d} < (1 - p - q)\pi(1 - \pi q)^{d - 1}$. -/
theorem lt_gwGameMap_binomialInflection_iff {d : ℕ} (hd : 1 ≤ d) (π : unitInterval)
    (hπ : 0 < (π : ℝ)) {p q : ℝ} (hpq : MemGameParams p q) :
    binomialInflection d (π : ℝ) p q <
        gwGameMap (ProbabilityTheory.binomial d π) p q (binomialInflection d (π : ℝ) p q) ↔
      (d + 1 : ℝ) ^ (d - 1) / (d : ℝ) ^ d <
        (1 - p - q) * (π : ℝ) * (1 - (π : ℝ) * q) ^ (d - 1) := by
  let u₀ : ℝ := binomU0 d (π : ℝ) p q
  let B : ℝ := 1 - (π : ℝ) * q
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < d + 1 := by positivity
  have hu0_pos : 0 < u₀ := binomU0_pos d π hπ hpq
  have hB_pos : 0 < B := one_sub_coe_mul_q_pos π hpq
  have hfac_pos : 0 < (d + 1 : ℝ) * (π : ℝ) := mul_pos hd1_pos hπ
  have hdiff : (d + 1 : ℝ) * (π : ℝ) *
      (gwGameMap (ProbabilityTheory.binomial d π) p q (binomialInflection d (π : ℝ) p q) -
        binomialInflection d (π : ℝ) p q) = (d : ℝ) * B - (d + 1 : ℝ) * u₀ := by
    have hx0 : (π : ℝ) * binomialInflection d (π : ℝ) p q = u₀ + (π : ℝ) - 1 := by
      linarith [affine_binomialInflection d hπ.ne' p q]
    rw [gwGameMap_binomialInflection hd π hπ hpq]
    calc
      (d + 1 : ℝ) * (π : ℝ) *
          ((((d + 1 : ℝ) * (π : ℝ) - 1 - (d : ℝ) * (π : ℝ) * q) / ((d + 1 : ℝ) * (π : ℝ))) -
            binomialInflection d (π : ℝ) p q)
        = ((d + 1 : ℝ) * (π : ℝ) - 1 - (d : ℝ) * (π : ℝ) * q) -
            (d + 1 : ℝ) * ((π : ℝ) * binomialInflection d (π : ℝ) p q) := by
          field_simp [hfac_pos.ne']
      _ = ((d + 1 : ℝ) * (π : ℝ) - 1 - (d : ℝ) * (π : ℝ) * q) -
            (d + 1 : ℝ) * (u₀ + (π : ℝ) - 1) := by rw [hx0]
      _ = (d : ℝ) * B - (d + 1 : ℝ) * u₀ := by
          dsimp only [B]
          ring
  have hstep1 : binomialInflection d (π : ℝ) p q <
      gwGameMap (ProbabilityTheory.binomial d π) p q (binomialInflection d (π : ℝ) p q) ↔
      (d + 1 : ℝ) * u₀ < (d : ℝ) * B := by
    constructor
    · intro hlt
      have hm : 0 < (d + 1 : ℝ) * (π : ℝ) *
          (gwGameMap (ProbabilityTheory.binomial d π) p q (binomialInflection d (π : ℝ) p q) -
            binomialInflection d (π : ℝ) p q) := mul_pos hfac_pos (sub_pos.mpr hlt)
      linarith
    · intro hlt
      have hm : 0 < (d + 1 : ℝ) * (π : ℝ) *
          (gwGameMap (ProbabilityTheory.binomial d π) p q (binomialInflection d (π : ℝ) p q) -
            binomialInflection d (π : ℝ) p q) := by linarith
      have hsub := pos_of_mul_pos_right hm hfac_pos.le
      linarith
  have hstep2 : (d + 1 : ℝ) * u₀ < (d : ℝ) * B ↔
      ((d + 1 : ℝ) * u₀) ^ d < ((d : ℝ) * B) ^ d :=
    (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by omega : d ≠ 0)).symm
  rw [hstep1, hstep2, mul_pow, mul_pow]
  have hu0_pow : (d + 1 : ℝ) ^ d * u₀ ^ d =
      (d + 1 : ℝ) ^ (d - 1) * B / ((π : ℝ) * (1 - p - q)) := by
    have hd1_pow : (d + 1 : ℝ) ^ d = (d + 1 : ℝ) ^ (d - 1) * (d + 1 : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel hd]
    rw [binomU0_pow hd π hπ hpq, hd1_pow]
    dsimp only [B]
    field_simp [hd1_pos.ne', hπ.ne', hpq.safe_pos.ne']
  have hB_pow : B ^ d = B ^ (d - 1) * B := by rw [← pow_succ, Nat.sub_add_cancel hd]
  rw [hu0_pow, hB_pow, div_lt_iff₀ (mul_pos hπ hpq.safe_pos), div_lt_iff₀ (pow_pos hd_pos d)]
  constructor
  · intro hlt
    have hlt' : B * (d + 1 : ℝ) ^ (d - 1) <
        B * ((1 - p - q) * (π : ℝ) * B ^ (d - 1) * (d : ℝ) ^ d) := by linarith
    exact lt_of_mul_lt_mul_left hlt' hB_pos.le
  · intro hlt
    have hm := mul_lt_mul_of_pos_right hlt hB_pos
    linarith

/-- Sharp zero-draw phase transition for the bond percolation game on a rooted
$\mathrm{Binomial}(d, \pi)$ Galton–Watson tree ($d \ge 2$, $0 < \pi \le 1$):
$\mathbb{P}(\phi \in D) = 0 \iff
(1 - p - q)\pi(1 - \pi q)^{d - 1} \le \frac{(d + 1)^{d - 1}}{d^d}$. -/
theorem binomial_bondDrawProb_eq_zero_iff (d : ℕ) (hd : 2 ≤ d) (π : unitInterval)
    (hπ : 0 < (π : ℝ)) {p q : ℝ} (hpq : MemGameParams p q) :
    bondDrawProb (ProbabilityTheory.binomial d π) p q = 0 ↔
      (1 - p - q) * (π : ℝ) * (1 - (π : ℝ) * q) ^ (d - 1) ≤
        (d + 1 : ℝ) ^ (d - 1) / (d : ℝ) ^ d := by
  have hd1 : 1 ≤ d := by omega
  have hχ0 := binomial_real_zero_lt_one hd1 hπ
  let x₀ := binomialInflection d (π : ℝ) p q
  let M := deriv ((gwGameMap (ProbabilityTheory.binomial d π) p q)^[2]) x₀
  have hM_iff := deriv_gwGameMap_iter_two_binomialInflection_le_one_iff hd1 π hπ hpq
  refine (bondDrawProb_eq_zero_iff_of_inflection (ProbabilityTheory.binomial d π) hχ0 hpq M x₀
    (fun hM x hx ↦ (deriv_gwGameMap_iter_two_binomial_le_binomialInflection hd1 π hπ hpq
      (Ioo_subset_Icc_self hx)).trans hM)
    (fun hM ↦ ?_)).trans hM_iff
  have hgt : (d + 1 : ℝ) ^ (d - 1) / (d : ℝ) ^ d <
      (1 - p - q) * (π : ℝ) * (1 - (π : ℝ) * q) ^ (d - 1) :=
    lt_of_not_ge (mt hM_iff.mpr hM.not_ge)
  exact ⟨binomialInflection_mem_Ioo hd1 π hπ hpq hgt,
    gwGameMap_iter_two_binomialInflection_le hd1 π hπ hpq,
    (lt_gwGameMap_binomialInflection_iff hd1 π hπ hpq).mpr hgt⟩

/-- Sharp zero-draw phase transition for the site percolation game on a rooted
$\mathrm{Binomial}(d, \pi)$ Galton–Watson tree ($d \ge 2$, $0 < \pi \le 1$). -/
theorem binomial_siteDrawProb_eq_zero_iff (d : ℕ) (hd : 2 ≤ d) (π : unitInterval)
    (hπ : 0 < (π : ℝ)) {p q : ℝ} (hpq : MemGameParams p q) :
    siteDrawProb (ProbabilityTheory.binomial d π) p q = 0 ↔
      (1 - p - q) * (π : ℝ) * (1 - (π : ℝ) * q) ^ (d - 1) ≤
        (d + 1 : ℝ) ^ (d - 1) / (d : ℝ) ^ d :=
  (siteDrawProb_eq_zero_iff_bondDrawProb_eq_zero (ProbabilityTheory.binomial d π) hpq).trans
    (binomial_bondDrawProb_eq_zero_iff d hd π hπ hpq)

end BinomialGW

/-! ### 2. Deterministic $d$-regular trees via $\mathrm{Dirac}(d)$ -/

section RegularTree

/-- Probability generating function of `Measure.dirac d`: $G_{\delta_d}(t) = t^d$. -/
theorem pgf_dirac (d : ℕ) (t : ℝ) : TauCeti.Probability.pgf id (Measure.dirac d) t = t ^ d := by
  rw [TauCeti.Probability.pgf_def, integral_dirac]
  rfl

/-- Closed-form expression for `gwGameMap` on the deterministic $d$-regular tree:
$g_{p,q}(x) = (1 - q) - (1 - p - q) x^d$. -/
theorem gwGameMap_dirac (d : ℕ) (p q x : ℝ) :
    gwGameMap (Measure.dirac d) p q x = (1 - q) - (1 - p - q) * x ^ d := by
  rw [gwGameMap_apply, pgf_dirac]

/-- At $\pi = 1$, $\mathrm{Binomial}(d, 1)$ coincides with the Dirac measure $\delta_d$. -/
theorem binomial_one_eq_dirac (d : ℕ) : ProbabilityTheory.binomial d 1 = Measure.dirac d := by
  refine TauCeti.Probability.measure_eq_of_pgf_eqOn fun t _ ↦ ?_
  rw [TauCeti.Probability.pgf_binomial, pgf_dirac]
  simp

/-- Sharp zero-draw phase transition for the bond percolation game on the rooted $d$-regular tree
$T_d$ ($d \ge 2$):
$\mathbb{P}(\phi \in D) = 0 \iff (1 - p - q)(1 - q)^{d - 1} \le \frac{(d + 1)^{d - 1}}{d^d}$. -/
theorem regular_bondDrawProb_eq_zero_iff (d : ℕ) (hd : 2 ≤ d) {p q : ℝ}
    (hpq : MemGameParams p q) :
    bondDrawProb (Measure.dirac d) p q = 0 ↔
      (1 - p - q) * (1 - q) ^ (d - 1) ≤ (d + 1 : ℝ) ^ (d - 1) / (d : ℝ) ^ d := by
  rw [← binomial_one_eq_dirac d]
  have h1 : (0 : ℝ) < ((1 : unitInterval) : ℝ) := by norm_num
  simpa using binomial_bondDrawProb_eq_zero_iff d hd 1 h1 hpq

/-- Sharp zero-draw phase transition for the site percolation game on the rooted $d$-regular tree
$T_d$ ($d \ge 2$). -/
theorem regular_siteDrawProb_eq_zero_iff (d : ℕ) (hd : 2 ≤ d) {p q : ℝ}
    (hpq : MemGameParams p q) :
    siteDrawProb (Measure.dirac d) p q = 0 ↔
      (1 - p - q) * (1 - q) ^ (d - 1) ≤ (d + 1 : ℝ) ^ (d - 1) / (d : ℝ) ^ d :=
  (siteDrawProb_eq_zero_iff_bondDrawProb_eq_zero (Measure.dirac d) hpq).trans
    (regular_bondDrawProb_eq_zero_iff d hd hpq)

/-- For degenerate branching degrees $d \le 1$, the bond percolation game on $T_d$ has draw
probability $0$ for every admissible parameter pair $(p, q)$. -/
theorem regular_bondDrawProb_eq_zero_of_le_one {d : ℕ} (hd : d ≤ 1) {p q : ℝ}
    (hpq : MemGameParams p q) : bondDrawProb (Measure.dirac d) p q = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl
  · exact (bondWinProb_eq_zero_of_zero_eq_one (Measure.dirac 0) (by simp) hpq).2.2
  · have hχ0 : (Measure.dirac 1).real {0} < 1 := by simp
    refine bondDrawProb_eq_zero_of_deriv_le_one (Measure.dirac 1) hχ0 hpq fun x _ ↦ ?_
    have hiter : (gwGameMap (Measure.dirac 1) p q)^[2] =
        fun y : ℝ ↦ (1 - q) * (p + q) + (1 - p - q) ^ 2 * y := by
      ext y
      rw [gwGameMap_iter_two_apply, gwGameMap_dirac, gwGameMap_dirac]
      ring
    rw [hiter]
    have hder : HasDerivAt (fun y : ℝ ↦ (1 - q) * (p + q) + (1 - p - q) ^ 2 * y)
        ((1 - p - q) ^ 2) x := by
      simpa using ((hasDerivAt_id x).const_mul ((1 - p - q) ^ 2)).const_add ((1 - q) * (p + q))
    rw [hder.deriv]
    exact pow_le_one₀ hpq.safe_nonneg hpq.safe_lt_one.le

/-- For degenerate branching degrees $d \le 1$, the site percolation game on $T_d$ has draw
probability $0$ for every admissible parameter pair $(p, q)$. -/
theorem regular_siteDrawProb_eq_zero_of_le_one {d : ℕ} (hd : d ≤ 1) {p q : ℝ}
    (hpq : MemGameParams p q) : siteDrawProb (Measure.dirac d) p q = 0 :=
  (siteDrawProb_eq_zero_iff_bondDrawProb_eq_zero (Measure.dirac d) hpq).mpr
    (regular_bondDrawProb_eq_zero_of_le_one hd hpq)

end RegularTree

/-! ### 3. Poisson Galton–Watson trees and zero-draw phase transition -/

section PoissonGW

/-- For $\lambda > 0$, the atom at $0$ of $\mathrm{Poisson}(\lambda)$ satisfies
$\chi(\{0\}) = e^{-\lambda} < 1$. -/
theorem poissonMeasure_real_zero_lt_one {r : ℝ≥0} (hr : 0 < r) :
    (ProbabilityTheory.poissonMeasure r).real {0} < 1 := by
  rw [TauCeti.Probability.poissonMeasure_real_singleton_zero, Real.exp_lt_one_iff]
  exact neg_lt_zero.mpr (NNReal.coe_pos.mpr hr)

/-- Closed-form expression for `gwGameMap` when $\chi$ is $\mathrm{Poisson}(\lambda)$:
$g_{p,q}(x) = (1 - q) - (1 - p - q) e^{\lambda(x - 1)}$. -/
theorem gwGameMap_poissonMeasure (r : ℝ≥0) (p q x : ℝ) :
    gwGameMap (ProbabilityTheory.poissonMeasure r) p q x =
      (1 - q) - (1 - p - q) * Real.exp ((r : ℝ) * (x - 1)) := by
  rw [gwGameMap_apply, TauCeti.Probability.pgf_poissonMeasure]

/-- Closed-form expression for `(gwGameMap (poissonMeasure r) p q)^[2]`:
$g_{p,q}^{(2)}(x) = (1 - q) - (1 - p - q)
\exp\bigl(-\lambda q - \lambda(1 - p - q)e^{\lambda(x - 1)}\bigr)$. -/
theorem gwGameMap_iter_two_poissonMeasure (r : ℝ≥0) (p q x : ℝ) :
    (gwGameMap (ProbabilityTheory.poissonMeasure r) p q)^[2] x =
      (1 - q) - (1 - p - q) *
        Real.exp (-(r : ℝ) * q - (r : ℝ) * (1 - p - q) * Real.exp ((r : ℝ) * (x - 1))) := by
  rw [gwGameMap_iter_two_apply, gwGameMap_poissonMeasure, gwGameMap_poissonMeasure]
  congr 2
  congr 1
  ring

private lemma hasDerivAt_gwGameMap_poissonMeasure (r : ℝ≥0) (p q x : ℝ) :
    HasDerivAt (gwGameMap (ProbabilityTheory.poissonMeasure r) p q)
      (-(1 - p - q) * (r : ℝ) * Real.exp ((r : ℝ) * (x - 1))) x := by
  rw [funext (gwGameMap_poissonMeasure r p q)]
  have hlin : HasDerivAt (fun y : ℝ ↦ (r : ℝ) * (y - 1)) (r : ℝ) x := by
    simpa using ((hasDerivAt_id x).sub_const 1).const_mul (r : ℝ)
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp ((r : ℝ) * (y - 1)))
      (Real.exp ((r : ℝ) * (x - 1)) * (r : ℝ)) x := (Real.hasDerivAt_exp _).comp x hlin
  convert (hexp.const_mul (1 - p - q)).const_sub (1 - q) using 1
  ring

/-- Derivative of `gwGameMap` for $\mathrm{Poisson}(\lambda)$:
$g'_{p,q}(x) = -(1 - p - q)\lambda e^{\lambda(x - 1)}$. -/
theorem deriv_gwGameMap_poissonMeasure (r : ℝ≥0) (p q x : ℝ) :
    deriv (gwGameMap (ProbabilityTheory.poissonMeasure r) p q) x =
      -(1 - p - q) * (r : ℝ) * Real.exp ((r : ℝ) * (x - 1)) :=
  (hasDerivAt_gwGameMap_poissonMeasure r p q x).deriv

/-- Derivative of `(gwGameMap (poissonMeasure r) p q)^[2]`:
$\frac{d}{dx} g_{p,q}^{(2)}(x) = (1 - p - q)^2 \lambda^2
\exp\bigl(\lambda(x - 1) - \lambda q - \lambda(1 - p - q)e^{\lambda(x - 1)}\bigr)$. -/
theorem deriv_gwGameMap_iter_two_poissonMeasure (r : ℝ≥0) (p q x : ℝ) :
    deriv ((gwGameMap (ProbabilityTheory.poissonMeasure r) p q)^[2]) x =
      (1 - p - q) ^ 2 * (r : ℝ) ^ 2 *
        Real.exp ((r : ℝ) * (x - 1) - (r : ℝ) * q -
          (r : ℝ) * (1 - p - q) * Real.exp ((r : ℝ) * (x - 1))) := by
  let g := gwGameMap (ProbabilityTheory.poissonMeasure r) p q
  have hcomp : HasDerivAt (g^[2])
      ((-(1 - p - q) * (r : ℝ) * Real.exp ((r : ℝ) * (g x - 1))) *
        (-(1 - p - q) * (r : ℝ) * Real.exp ((r : ℝ) * (x - 1)))) x := by
    rw [funext (gwGameMap_iter_two_apply (ProbabilityTheory.poissonMeasure r) p q)]
    exact (hasDerivAt_gwGameMap_poissonMeasure r p q (g x)).comp x
      (hasDerivAt_gwGameMap_poissonMeasure r p q x)
  rw [hcomp.deriv]
  have hgx : (r : ℝ) * (g x - 1) + (r : ℝ) * (x - 1) =
      (r : ℝ) * (x - 1) - (r : ℝ) * q -
        (r : ℝ) * (1 - p - q) * Real.exp ((r : ℝ) * (x - 1)) := by
    dsimp only [g]
    rw [gwGameMap_poissonMeasure]
    ring
  calc
    (-(1 - p - q) * (r : ℝ) * Real.exp ((r : ℝ) * (g x - 1))) *
        (-(1 - p - q) * (r : ℝ) * Real.exp ((r : ℝ) * (x - 1)))
      = (1 - p - q) ^ 2 * (r : ℝ) ^ 2 *
          (Real.exp ((r : ℝ) * (g x - 1)) * Real.exp ((r : ℝ) * (x - 1))) := by ring
    _ = (1 - p - q) ^ 2 * (r : ℝ) ^ 2 *
          Real.exp ((r : ℝ) * (x - 1) - (r : ℝ) * q -
            (r : ℝ) * (1 - p - q) * Real.exp ((r : ℝ) * (x - 1))) := by
      rw [← Real.exp_add, hgx]

/-- Inflection point
$x_{p,q} = 1 - \frac{\log \lambda}{\lambda} - \frac{\log(1 - p - q)}{\lambda}$ at which the
derivative of $g_{p,q}^{(2)}$ attains its maximum for $\mathrm{Poisson}(\lambda)$. -/
noncomputable def poissonInflection (lam p q : ℝ) : ℝ :=
  1 - Real.log lam / lam - Real.log (1 - p - q) / lam

/-- Definitional unfolding of `poissonInflection`. -/
theorem poissonInflection_def (lam p q : ℝ) :
    poissonInflection lam p q = 1 - Real.log lam / lam - Real.log (1 - p - q) / lam := by
  rfl

private lemma exp_mul_poissonInflection_sub_one {lam p q : ℝ} (hlam : 0 < lam)
    (hpq : MemGameParams p q) :
    Real.exp (lam * (poissonInflection lam p q - 1)) = (lam * (1 - p - q))⁻¹ := by
  have harg : lam * (poissonInflection lam p q - 1) = -Real.log (lam * (1 - p - q)) := by
    rw [poissonInflection_def, Real.log_mul hlam.ne' hpq.safe_pos.ne']
    field_simp [hlam.ne']
    ring
  rw [harg, Real.exp_neg, Real.exp_log (mul_pos hlam hpq.safe_pos)]

/-- Sign of the derivative of the Poisson exponent
$\lambda(x - 1) - \lambda q - \lambda(1 - p - q)e^{\lambda(x - 1)}$:
for $\lambda > 0$, this derivative is strictly positive if and only if $x < x_{p,q}$. -/
theorem deriv_poissonExponent_pos_iff {lam p q : ℝ} (hlam : 0 < lam) (hpq : MemGameParams p q)
    (x : ℝ) :
    0 < deriv (fun y : ℝ ↦ lam * (y - 1) - lam * q - lam * (1 - p - q) * Real.exp (lam * (y - 1)))
        x ↔ x < poissonInflection lam p q := by
  have hlin : HasDerivAt (fun y : ℝ ↦ lam * (y - 1)) lam x := by
    simpa using ((hasDerivAt_id x).sub_const 1).const_mul lam
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (lam * (y - 1)))
      (Real.exp (lam * (x - 1)) * lam) x := (Real.hasDerivAt_exp _).comp x hlin
  have hder : HasDerivAt
      (fun y : ℝ ↦ lam * (y - 1) - lam * q - lam * (1 - p - q) * Real.exp (lam * (y - 1)))
      (lam - lam ^ 2 * (1 - p - q) * Real.exp (lam * (x - 1))) x := by
    convert (hlin.sub_const (lam * q)).sub (hexp.const_mul (lam * (1 - p - q))) using 1
    ring
  rw [hder.deriv, sub_pos]
  have hstep1 : lam ^ 2 * (1 - p - q) * Real.exp (lam * (x - 1)) < lam ↔
      Real.exp (lam * (x - 1)) < (lam * (1 - p - q))⁻¹ := by
    have hfac_pos : 0 < lam * (1 - p - q) := mul_pos hlam hpq.safe_pos
    rw [inv_eq_one_div, lt_div_iff₀ hfac_pos]
    exact ⟨fun h ↦ lt_of_mul_lt_mul_left (by linarith :
      lam * (Real.exp (lam * (x - 1)) * (lam * (1 - p - q))) < lam * 1) hlam.le,
      fun h ↦ by linarith [mul_lt_mul_of_pos_left h hlam]⟩
  rw [hstep1, ← exp_mul_poissonInflection_sub_one hlam hpq, Real.exp_lt_exp]
  exact ⟨fun h ↦ by linarith [lt_of_mul_lt_mul_left h hlam.le],
    fun h ↦ mul_lt_mul_of_pos_left (by linarith) hlam⟩

/-- At `poissonInflection`, the derivative of `(gwGameMap (poissonMeasure r) p q)^[2]` equals
$(1 - p - q)\lambda e^{-\lambda q - 1}$. -/
theorem deriv_gwGameMap_iter_two_poissonInflection {r : ℝ≥0} (hr : 0 < r) {p q : ℝ}
    (hpq : MemGameParams p q) :
    deriv ((gwGameMap (ProbabilityTheory.poissonMeasure r) p q)^[2])
        (poissonInflection (r : ℝ) p q) =
      (1 - p - q) * (r : ℝ) * Real.exp (-(r : ℝ) * q - 1) := by
  have hr_pos : (0 : ℝ) < r := NNReal.coe_pos.mpr hr
  have hexp := exp_mul_poissonInflection_sub_one hr_pos hpq
  rw [deriv_gwGameMap_iter_two_poissonMeasure]
  have h1 : (r : ℝ) * (1 - p - q) * Real.exp ((r : ℝ) * (poissonInflection (r : ℝ) p q - 1)) =
      1 := by
    rw [hexp, mul_inv_cancel₀ (mul_pos hr_pos hpq.safe_pos).ne']
  calc
    (1 - p - q) ^ 2 * (r : ℝ) ^ 2 *
        Real.exp ((r : ℝ) * (poissonInflection (r : ℝ) p q - 1) - (r : ℝ) * q -
          (r : ℝ) * (1 - p - q) * Real.exp ((r : ℝ) * (poissonInflection (r : ℝ) p q - 1)))
      = (1 - p - q) ^ 2 * (r : ℝ) ^ 2 *
          (Real.exp ((r : ℝ) * (poissonInflection (r : ℝ) p q - 1)) *
            Real.exp (-(r : ℝ) * q -
              (r : ℝ) * (1 - p - q) *
                Real.exp ((r : ℝ) * (poissonInflection (r : ℝ) p q - 1)))) := by
        rw [← Real.exp_add]
        congr 2
        ring
    _ = (1 - p - q) ^ 2 * (r : ℝ) ^ 2 *
          (((r : ℝ) * (1 - p - q))⁻¹ * Real.exp (-(r : ℝ) * q - 1)) := by
        rw [h1, hexp]
    _ = (1 - p - q) * (r : ℝ) * Real.exp (-(r : ℝ) * q - 1) := by
        field_simp [hr_pos.ne', hpq.safe_pos.ne']

/-- Global upper bound on the derivative of `(gwGameMap (poissonMeasure r) p q)^[2]`:
for every $x \in \mathbb{R}$,
$\frac{d}{dx} g_{p,q}^{(2)}(x) \le (1 - p - q)\lambda e^{-\lambda q - 1}$. -/
theorem deriv_gwGameMap_iter_two_poissonMeasure_le (r : ℝ≥0) {p q : ℝ} (hpq : MemGameParams p q)
    (x : ℝ) :
    deriv ((gwGameMap (ProbabilityTheory.poissonMeasure r) p q)^[2]) x ≤
      (1 - p - q) * (r : ℝ) * Real.exp (-(r : ℝ) * q - 1) := by
  rw [deriv_gwGameMap_iter_two_poissonMeasure]
  let u : ℝ := (r : ℝ) * (1 - p - q) * Real.exp ((r : ℝ) * (x - 1))
  have hu_le : u * Real.exp (-u) ≤ Real.exp (-1) := by
    have h1 : u ≤ Real.exp (u - 1) := by linarith [Real.add_one_le_exp (u - 1)]
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-u)).le
    have h3 : Real.exp (u - 1) * Real.exp (-u) = Real.exp (-1) := by
      rw [← Real.exp_add]
      congr 1
      ring
    linarith
  have hfac_nn : 0 ≤ (1 - p - q) * (r : ℝ) * Real.exp (-(r : ℝ) * q) :=
    mul_nonneg (mul_nonneg hpq.safe_nonneg (NNReal.coe_nonneg r)) (Real.exp_pos _).le
  calc
    (1 - p - q) ^ 2 * (r : ℝ) ^ 2 *
        Real.exp ((r : ℝ) * (x - 1) - (r : ℝ) * q - u)
      = (1 - p - q) * (r : ℝ) * Real.exp (-(r : ℝ) * q) * (u * Real.exp (-u)) := by
        dsimp only [u]
        calc
          (1 - p - q) ^ 2 * (r : ℝ) ^ 2 *
              Real.exp ((r : ℝ) * (x - 1) - (r : ℝ) * q -
                (r : ℝ) * (1 - p - q) * Real.exp ((r : ℝ) * (x - 1)))
            = (1 - p - q) ^ 2 * (r : ℝ) ^ 2 *
                (Real.exp ((r : ℝ) * (x - 1)) * Real.exp (-(r : ℝ) * q) *
                  Real.exp (-((r : ℝ) * (1 - p - q) * Real.exp ((r : ℝ) * (x - 1))))) := by
              rw [← Real.exp_add, ← Real.exp_add]
              congr 2
              ring
          _ = (1 - p - q) * (r : ℝ) * Real.exp (-(r : ℝ) * q) *
                ((r : ℝ) * (1 - p - q) * Real.exp ((r : ℝ) * (x - 1)) *
                  Real.exp (-((r : ℝ) * (1 - p - q) * Real.exp ((r : ℝ) * (x - 1))))) := by
              ring
    _ ≤ (1 - p - q) * (r : ℝ) * Real.exp (-(r : ℝ) * q) * Real.exp (-1) :=
        mul_le_mul_of_nonneg_left hu_le hfac_nn
    _ = (1 - p - q) * (r : ℝ) * Real.exp (-(r : ℝ) * q - 1) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2

/-- Evaluation of `gwGameMap` at `poissonInflection`:
$g_{p,q}(x_{p,q}) = (1 - q) - \lambda^{-1}$. -/
theorem gwGameMap_poissonInflection {r : ℝ≥0} (hr : 0 < r) {p q : ℝ} (hpq : MemGameParams p q) :
    gwGameMap (ProbabilityTheory.poissonMeasure r) p q (poissonInflection (r : ℝ) p q) =
      (1 - q) - ((r : ℝ))⁻¹ := by
  have hr_pos : (0 : ℝ) < r := NNReal.coe_pos.mpr hr
  rw [gwGameMap_poissonMeasure, exp_mul_poissonInflection_sub_one hr_pos hpq]
  field_simp [hr_pos.ne', hpq.safe_pos.ne']

/-- Evaluation of `(gwGameMap (poissonMeasure r) p q)^[2]` at `poissonInflection`:
$g_{p,q}^{(2)}(x_{p,q}) = (1 - q) - (1 - p - q) e^{-\lambda q - 1}$. -/
theorem gwGameMap_iter_two_poissonInflection {r : ℝ≥0} (hr : 0 < r) {p q : ℝ}
    (hpq : MemGameParams p q) :
    (gwGameMap (ProbabilityTheory.poissonMeasure r) p q)^[2] (poissonInflection (r : ℝ) p q) =
      (1 - q) - (1 - p - q) * Real.exp (-(r : ℝ) * q - 1) := by
  have hr_pos : (0 : ℝ) < r := NNReal.coe_pos.mpr hr
  rw [gwGameMap_iter_two_apply, gwGameMap_poissonInflection hr hpq, gwGameMap_poissonMeasure]
  congr 2
  congr 1
  field_simp [hr_pos.ne']
  ring

/-- Global logarithmic upper bound $\log y \le y e^{-1}$ for $y > 0$ (attaining equality at
$y = e$). -/
theorem log_le_mul_exp_neg_one {y : ℝ} (hy : 0 < y) : Real.log y ≤ y * Real.exp (-1) := by
  have h1 := Real.log_le_sub_one_of_pos (mul_pos hy (Real.exp_pos (-1)))
  rw [Real.log_mul hy.ne' (Real.exp_pos (-1)).ne', Real.log_exp] at h1
  linarith

/-- For every $\lambda > 0$ and admissible $(p, q)$, the inflection point `poissonInflection`
satisfies $g_{p,q}^{(2)}(x_{p,q}) \le x_{p,q}$. -/
theorem gwGameMap_iter_two_poissonInflection_le {r : ℝ≥0} (hr : 0 < r) {p q : ℝ}
    (hpq : MemGameParams p q) :
    (gwGameMap (ProbabilityTheory.poissonMeasure r) p q)^[2] (poissonInflection (r : ℝ) p q) ≤
      poissonInflection (r : ℝ) p q := by
  have hr_pos : (0 : ℝ) < r := NNReal.coe_pos.mpr hr
  rw [gwGameMap_iter_two_poissonInflection hr hpq, poissonInflection_def]
  let y : ℝ := (1 - p - q) * (r : ℝ) * Real.exp (-(r : ℝ) * q)
  have hy_pos : 0 < y := mul_pos (mul_pos hpq.safe_pos hr_pos) (Real.exp_pos _)
  have hlog : Real.log y = Real.log (r : ℝ) + Real.log (1 - p - q) - (r : ℝ) * q := by
    dsimp only [y]
    rw [Real.log_mul (mul_pos hpq.safe_pos hr_pos).ne' (Real.exp_pos _).ne',
      Real.log_mul hpq.safe_pos.ne' hr_pos.ne', Real.log_exp]
    ring
  have hy_exp : y * Real.exp (-1) = (1 - p - q) * (r : ℝ) * Real.exp (-(r : ℝ) * q - 1) := by
    dsimp only [y]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
  have hbound : Real.log (r : ℝ) + Real.log (1 - p - q) - (r : ℝ) * q ≤
      (1 - p - q) * (r : ℝ) * Real.exp (-(r : ℝ) * q - 1) := by
    linarith [log_le_mul_exp_neg_one hy_pos, hlog, hy_exp]
  have hmul : 0 ≤ (r : ℝ) *
      ((1 - Real.log (r : ℝ) / (r : ℝ) - Real.log (1 - p - q) / (r : ℝ)) -
        ((1 - q) - (1 - p - q) * Real.exp (-(r : ℝ) * q - 1))) := by
    have hdiff : (r : ℝ) *
        ((1 - Real.log (r : ℝ) / (r : ℝ) - Real.log (1 - p - q) / (r : ℝ)) -
          ((1 - q) - (1 - p - q) * Real.exp (-(r : ℝ) * q - 1))) =
        (1 - p - q) * (r : ℝ) * Real.exp (-(r : ℝ) * q - 1) -
          (Real.log (r : ℝ) + Real.log (1 - p - q) - (r : ℝ) * q) := by
      field_simp [hr_pos.ne']
      ring
    linarith
  have hsub := nonneg_of_mul_nonneg_right hmul hr_pos
  linarith

/-- Strict positivity $0 < x_{p,q}$ of `poissonInflection` for every $\lambda > 0$ and admissible
$(p, q)$. -/
theorem poissonInflection_pos {r : ℝ≥0} (hr : 0 < r) {p q : ℝ} (hpq : MemGameParams p q) :
    0 < poissonInflection (r : ℝ) p q := by
  have hr_pos : (0 : ℝ) < r := NNReal.coe_pos.mpr hr
  have hprod_pos : 0 < (r : ℝ) * (1 - p - q) := mul_pos hr_pos hpq.safe_pos
  have hprod_lt : (r : ℝ) * (1 - p - q) < (r : ℝ) := by
    nlinarith [hpq.safe_lt_one]
  have hlog1 : Real.log ((r : ℝ) * (1 - p - q)) < Real.log (r : ℝ) :=
    Real.log_lt_log hprod_pos hprod_lt
  have hlog2 : Real.log (r : ℝ) < (r : ℝ) := by linarith [Real.log_le_sub_one_of_pos hr_pos]
  have hsum_eq : poissonInflection (r : ℝ) p q =
      1 - Real.log ((r : ℝ) * (1 - p - q)) / (r : ℝ) := by
    rw [poissonInflection_def, Real.log_mul hr_pos.ne' hpq.safe_pos.ne']
    ring
  rw [hsum_eq, sub_pos, div_lt_one hr_pos]
  exact hlog1.trans hlog2

/-- In the supercritical draw regime $(1 - p - q)\lambda e^{-\lambda q} > e$, the inflection point
`poissonInflection` lies strictly inside $(0, 1)$. -/
theorem poissonInflection_mem_Ioo {r : ℝ≥0} (hr : 0 < r) {p q : ℝ} (hpq : MemGameParams p q)
    (hgt : Real.exp 1 < (1 - p - q) * (r : ℝ) * Real.exp (-(r : ℝ) * q)) :
    poissonInflection (r : ℝ) p q ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨poissonInflection_pos hr hpq, ?_⟩
  have hr_pos : (0 : ℝ) < r := NNReal.coe_pos.mpr hr
  have hexp_le1 : Real.exp (-(r : ℝ) * q) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [hpq.q_nonneg])
  have hexp1_gt1 : 1 < Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hprod_gt1 : 1 < (r : ℝ) * (1 - p - q) := by
    have hle : (1 - p - q) * (r : ℝ) * Real.exp (-(r : ℝ) * q) ≤ (1 - p - q) * (r : ℝ) := by
      nlinarith [mul_pos hpq.safe_pos hr_pos]
    linarith
  have hlog_pos : 0 < Real.log ((r : ℝ) * (1 - p - q)) := Real.log_pos hprod_gt1
  have hsum_eq : poissonInflection (r : ℝ) p q =
      1 - Real.log ((r : ℝ) * (1 - p - q)) / (r : ℝ) := by
    rw [poissonInflection_def, Real.log_mul hr_pos.ne' hpq.safe_pos.ne']
    ring
  rw [hsum_eq]
  linarith [div_pos hlog_pos hr_pos]

/-- Characterization of $x_{p,q} < g_{p,q}(x_{p,q})$ at `poissonInflection`:
$x_{p,q} < g_{p,q}(x_{p,q}) \iff e < (1 - p - q)\lambda e^{-\lambda q}$. -/
theorem lt_gwGameMap_poissonInflection_iff {r : ℝ≥0} (hr : 0 < r) {p q : ℝ}
    (hpq : MemGameParams p q) :
    poissonInflection (r : ℝ) p q <
        gwGameMap (ProbabilityTheory.poissonMeasure r) p q (poissonInflection (r : ℝ) p q) ↔
      Real.exp 1 < (1 - p - q) * (r : ℝ) * Real.exp (-(r : ℝ) * q) := by
  have hr_pos : (0 : ℝ) < r := NNReal.coe_pos.mpr hr
  let y : ℝ := (1 - p - q) * (r : ℝ) * Real.exp (-(r : ℝ) * q)
  have hy_pos : 0 < y := mul_pos (mul_pos hpq.safe_pos hr_pos) (Real.exp_pos _)
  have hlog_y : Real.log y = Real.log (r : ℝ) + Real.log (1 - p - q) - (r : ℝ) * q := by
    dsimp only [y]
    rw [Real.log_mul (mul_pos hpq.safe_pos hr_pos).ne' (Real.exp_pos _).ne',
      Real.log_mul hpq.safe_pos.ne' hr_pos.ne', Real.log_exp]
    ring
  have hdiff : (r : ℝ) *
      (gwGameMap (ProbabilityTheory.poissonMeasure r) p q (poissonInflection (r : ℝ) p q) -
        poissonInflection (r : ℝ) p q) = Real.log y - 1 := by
    rw [gwGameMap_poissonInflection hr hpq, poissonInflection_def, hlog_y]
    field_simp [hr_pos.ne']
    ring
  have hstep : poissonInflection (r : ℝ) p q <
      gwGameMap (ProbabilityTheory.poissonMeasure r) p q (poissonInflection (r : ℝ) p q) ↔
      1 < Real.log y := by
    constructor
    · intro hlt
      have hm := mul_pos hr_pos (sub_pos.mpr hlt)
      linarith
    · intro hlt
      have hm : 0 < (r : ℝ) *
          (gwGameMap (ProbabilityTheory.poissonMeasure r) p q (poissonInflection (r : ℝ) p q) -
            poissonInflection (r : ℝ) p q) := by linarith
      have hsub := pos_of_mul_pos_right hm hr_pos.le
      linarith
  have hstep2 : 1 < Real.log y ↔ Real.exp 1 < y :=
    ⟨fun h ↦ by simpa [Real.exp_log hy_pos] using Real.exp_lt_exp.mpr h,
      fun h ↦ by simpa using Real.log_lt_log (Real.exp_pos 1) h⟩
  exact hstep.trans hstep2

/-- Sharp zero-draw phase transition for the bond percolation game on a rooted
$\mathrm{Poisson}(\lambda)$ Galton–Watson tree ($\lambda > 0$):
$\mathbb{P}(\phi \in D) = 0 \iff (1 - p - q)\lambda e^{-\lambda q} \le e$. -/
theorem poisson_bondDrawProb_eq_zero_iff (r : ℝ≥0) (hr : 0 < r) {p q : ℝ}
    (hpq : MemGameParams p q) :
    bondDrawProb (ProbabilityTheory.poissonMeasure r) p q = 0 ↔
      (1 - p - q) * (r : ℝ) * Real.exp (-(r : ℝ) * q) ≤ Real.exp 1 := by
  have hχ0 := poissonMeasure_real_zero_lt_one hr
  let x₀ := poissonInflection (r : ℝ) p q
  let M := (1 - p - q) * (r : ℝ) * Real.exp (-(r : ℝ) * q - 1)
  have hM_eq : M * Real.exp 1 = (1 - p - q) * (r : ℝ) * Real.exp (-(r : ℝ) * q) := by
    dsimp only [M]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hM_iff : M ≤ 1 ↔ (1 - p - q) * (r : ℝ) * Real.exp (-(r : ℝ) * q) ≤ Real.exp 1 := by
    rw [← hM_eq]
    exact ⟨fun h ↦ by simpa using mul_le_mul_of_nonneg_right h (Real.exp_pos 1).le,
      fun h ↦ le_of_mul_le_mul_right (by simpa using h) (Real.exp_pos 1)⟩
  refine (bondDrawProb_eq_zero_iff_of_inflection (ProbabilityTheory.poissonMeasure r) hχ0 hpq M x₀
    (fun hM x _ ↦ (deriv_gwGameMap_iter_two_poissonMeasure_le r hpq x).trans hM)
    (fun hM ↦ ?_)).trans hM_iff
  have hgt : Real.exp 1 < (1 - p - q) * (r : ℝ) * Real.exp (-(r : ℝ) * q) :=
    lt_of_not_ge (mt hM_iff.mpr hM.not_ge)
  exact ⟨poissonInflection_mem_Ioo hr hpq hgt,
    gwGameMap_iter_two_poissonInflection_le hr hpq,
    (lt_gwGameMap_poissonInflection_iff hr hpq).mpr hgt⟩

/-- Sharp zero-draw phase transition for the site percolation game on a rooted
$\mathrm{Poisson}(\lambda)$ Galton–Watson tree ($\lambda > 0$). -/
theorem poisson_siteDrawProb_eq_zero_iff (r : ℝ≥0) (hr : 0 < r) {p q : ℝ}
    (hpq : MemGameParams p q) :
    siteDrawProb (ProbabilityTheory.poissonMeasure r) p q = 0 ↔
      (1 - p - q) * (r : ℝ) * Real.exp (-(r : ℝ) * q) ≤ Real.exp 1 :=
  (siteDrawProb_eq_zero_iff_bondDrawProb_eq_zero (ProbabilityTheory.poissonMeasure r) hpq).trans
    (poisson_bondDrawProb_eq_zero_iff r hr hpq)

end PoissonGW

/-! ### 4. Concrete intended-domain phase-transition benchmarks -/

section NonVacuity

/-- Nonnegativity of `bondDrawProb χ p q`. -/
theorem bondDrawProb_nonneg (χ : Measure ℕ) (p q : ℝ) : 0 ≤ bondDrawProb χ p q := by
  rw [bondDrawProb_def]
  exact measureReal_nonneg

/-- On the binary tree $T_2$, parameters $(p, q) = (1/2, 1/4)$ lie in the zero-draw regime. -/
theorem binaryTree_bondDrawProb_zero_example :
    bondDrawProb (Measure.dirac 2) (1 / 2) (1 / 4) = 0 := by
  have hpq : MemGameParams (1 / 2) (1 / 4) := by norm_num [memGameParams_iff]
  rw [regular_bondDrawProb_eq_zero_iff 2 (by norm_num) hpq]
  norm_num

/-- On the binary tree $T_2$, parameters $(p, q) = (1/8, 0)$ lie in the positive-draw regime
($\mathbb{P}(\phi \in D) > 0$). -/
theorem binaryTree_bondDrawProb_pos_example :
    0 < bondDrawProb (Measure.dirac 2) (1 / 8) 0 := by
  have hpq : MemGameParams (1 / 8) 0 := by norm_num [memGameParams_iff]
  have hne : bondDrawProb (Measure.dirac 2) (1 / 8) 0 ≠ 0 := by
    rw [Ne, regular_bondDrawProb_eq_zero_iff 2 (by norm_num) hpq]
    norm_num
  exact lt_of_le_of_ne (bondDrawProb_nonneg _ _ _) hne.symm

/-- On the $\mathrm{Binomial}(2, 7/8)$ Galton–Watson tree, parameters $(p, q) = (1/2, 1/4)$ lie in
the zero-draw regime. -/
theorem binomial_bondDrawProb_zero_example :
    bondDrawProb (ProbabilityTheory.binomial 2 ⟨7 / 8, by norm_num⟩) (1 / 2) (1 / 4) = 0 := by
  have hpq : MemGameParams (1 / 2) (1 / 4) := by norm_num [memGameParams_iff]
  rw [binomial_bondDrawProb_eq_zero_iff 2 (by norm_num) ⟨7 / 8, by norm_num⟩ (by norm_num) hpq]
  norm_num

/-- On the $\mathrm{Binomial}(2, 7/8)$ Galton–Watson tree, parameters $(p, q) = (1/16, 0)$ lie in
the positive-draw regime ($\mathbb{P}(\phi \in D) > 0$). -/
theorem binomial_bondDrawProb_pos_example :
    0 < bondDrawProb (ProbabilityTheory.binomial 2 ⟨7 / 8, by norm_num⟩) (1 / 16) 0 := by
  have hpq : MemGameParams (1 / 16) 0 := by norm_num [memGameParams_iff]
  have hne : bondDrawProb (ProbabilityTheory.binomial 2 ⟨7 / 8, by norm_num⟩) (1 / 16) 0 ≠ 0 := by
    rw [Ne,
      binomial_bondDrawProb_eq_zero_iff 2 (by norm_num) ⟨7 / 8, by norm_num⟩ (by norm_num) hpq]
    norm_num
  exact lt_of_le_of_ne (bondDrawProb_nonneg _ _ _) hne.symm

/-- On the $\mathrm{Poisson}(4)$ Galton–Watson tree, parameters $(p, q) = (1/2, 1/4)$ lie in the
zero-draw regime. -/
theorem poissonFour_bondDrawProb_zero_example :
    bondDrawProb (ProbabilityTheory.poissonMeasure 4) (1 / 2) (1 / 4) = 0 := by
  have hpq : MemGameParams (1 / 2) (1 / 4) := by norm_num [memGameParams_iff]
  rw [poisson_bondDrawProb_eq_zero_iff 4 (by norm_num) hpq]
  have h1 : (1 - (1 / 2 : ℝ) - 1 / 4) * ((4 : ℝ≥0) : ℝ) *
      Real.exp (-((4 : ℝ≥0) : ℝ) * (1 / 4)) = Real.exp (-1) := by
    push_cast
    ring_nf
  rw [h1]
  exact Real.exp_le_exp.mpr (by norm_num)

/-- On the $\mathrm{Poisson}(4)$ Galton–Watson tree, parameters $(p, q) = (1/8, 0)$ lie in the
positive-draw regime ($\mathbb{P}(\phi \in D) > 0$). -/
theorem poissonFour_bondDrawProb_pos_example :
    0 < bondDrawProb (ProbabilityTheory.poissonMeasure 4) (1 / 8) 0 := by
  have hpq : MemGameParams (1 / 8) 0 := by norm_num [memGameParams_iff]
  have hexp_lt : Real.exp 1 < 7 / 2 := by
    have hthird : (2 / 3 : ℝ) ≤ Real.exp (-1 / 3) := by linarith [Real.add_one_le_exp (-1 / 3)]
    have hcube : (2 / 3 : ℝ) ^ 3 ≤ Real.exp (-1 / 3) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hthird 3
    have hexp_neg1 : Real.exp (-1 / 3) ^ 3 = Real.exp (-1) := by
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num
    rw [hexp_neg1] at hcube
    have hprod : Real.exp (-1) * Real.exp 1 = 1 := by
      rw [← Real.exp_add]
      norm_num
    have hmul := mul_le_mul_of_nonneg_right hcube (Real.exp_pos 1).le
    linarith
  have hne : bondDrawProb (ProbabilityTheory.poissonMeasure 4) (1 / 8) 0 ≠ 0 := by
    rw [Ne, poisson_bondDrawProb_eq_zero_iff 4 (by norm_num) hpq]
    have hval : (1 - (1 / 8 : ℝ) - 0) * ((4 : ℝ≥0) : ℝ) *
        Real.exp (-((4 : ℝ≥0) : ℝ) * 0) = 7 / 2 := by
      push_cast
      norm_num
    rw [hval]
    exact not_le.mpr hexp_lt
  exact lt_of_le_of_ne (bondDrawProb_nonneg _ _ _) hne.symm

end NonVacuity

end Papers.arxiv_2303_11402
