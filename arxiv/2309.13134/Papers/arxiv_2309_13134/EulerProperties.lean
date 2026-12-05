module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naomi Tanabe, Nawapan Wattanawanichkul, "An
   Alternative Approach to Computing $\beta(2k+1)$", arXiv:2309.13134,
   https://arxiv.org/abs/2309.13134. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Papers.arxiv_2309_13134.DirichletBeta

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.Data.ZMod.Count
import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli

/-!
# Euler Numbers and Euler Polynomials

This module formalizes Section 2 of Tanabe and Wattanawanichkul (`arXiv:2309.13134v1`),
developing the Euler numbers $E_k$, the Euler polynomials $E_k(x)$, their analytic generating
functions on the open convergence disks $|t| < \pi$ and $|t| < \pi / 2$, and all six identities
of Proposition 1.

## Main declarations

- `eulerPoly`, `eulerFun`, `eulerFunC`: the $k$-th Euler polynomial $E_k(x)$ over $\mathbb{Q}$,
  $\mathbb{R}$, and $\mathbb{C}$
- `eulerPoly_zero`, `eulerPoly_one`, `eulerPoly_two`, `eulerPoly_three`: explicit formulas for
  $E_0(x), E_1(x), E_2(x), E_3(x)$
- `eulerNumber`, `eulerNumber_zero`, `eulerNumber_one`, `eulerNumber_two`, `eulerNumber_three`,
  `eulerNumber_four`: the $k$-th Euler number $E_k \in \mathbb{Z}$ and its initial values
- `eulerPoly_comp_one_sub_X`, `eulerFun_one_sub`, `eulerFun_two_mul_add_one_half`: Proposition 1
  `(1.1)` ($E_k(1 - x) = (-1)^k E_k(x)$ and $E_{2k+1}(1/2) = 0$)
- `eulerNumber_eq`: Proposition 1 `(1.2)` ($E_k = 2^k E_k(1/2)$)
- `eulerPoly_comp_add_one`, `eulerFun_add_one`: Proposition 1 `(1.3)`
  ($E_k(x + 1) + E_k(x) = 2x^k$)
- `eulerFun_two_mul_one_and_zero`: repaired Proposition 1 `(1.4)`
  ($E_{2k}(1) = E_{2k}(0) = 0$ for $k \ge 1$)
- `derivative_eulerPoly_succ`, `hasDerivAt_eulerFun_zero`, `hasDerivAt_eulerFun`: Proposition 1
  `(1.5)` ($E'_0(x) = 0$ and $E'_k(x) = k E_{k-1}(x)$ for $k \ge 1$)
- `dirichletChi4_generalizedBernoulli_odd`, `eulerFun_two_mul_half`: Proposition 1 `(1.6)`
  ($E_{2k}(1/2) = -\frac{B_{2k+1, \chi_4}}{(2k+1) 2^{2k-1}}$)
- `hasSum_eulerFunC_generating`, `hasSum_eulerFun_generating`, `hasSum_eulerNumber_generating`:
  analytic generating-function expansions of $E_k(x)$ on $|t| < \pi$ and $E_k$ on $|t| < \pi / 2$

## Source correspondence

- `main.tex`, Section 2, Definition 1
  (`\label{def:Eulernumber}`, Eq. `\label{eq:EulernumGenerating}`): `eulerNumber`,
  `hasSum_eulerNumber_generating`
- `main.tex`, Section 2, Definition 2
  (`\label{def:Eulerpoly}`, Eq. `\label{eq:EuPolyGenerating}`): `eulerPoly`, `eulerFun`,
  `hasSum_eulerFunC_generating`, `hasSum_eulerFun_generating`
- `main.tex`, Section 2, Proposition 1
  (`\label{props:Euler}`, items `(1.1)`–`(1.6)`): `eulerFun_one_sub`, `eulerNumber_eq`,
  `eulerFun_add_one`, `eulerFun_two_mul_one_and_zero`, `hasDerivAt_eulerFun`,
  `eulerFun_two_mul_half`

## Formalization Notes

- Proposition 1 `(1.4)` in `arXiv:2309.13134v1` states $E_{2k}(1) = E_{2k}(0) = 0$ for all
  $k \in \mathbb{Z}_{\ge 0}$, which fails at $k = 0$ since $E_0(1) = E_0(0) = 1$;
  `eulerFun_two_mul_one_and_zero` includes the sharp hypothesis $1 \le k$.
- Definition 2 in `arXiv:2309.13134v1` states the generating series for $|t| \le \pi$ (and
  Definition 1 omits the radius bound), whereas the series diverge at the boundary $|t| = \pi$
  (respectively $|t| = \pi / 2$); `hasSum_eulerFun_generating` and
  `hasSum_eulerNumber_generating` state the sharp open-disk domains $|t| < \pi$ and
  $|t| < \pi / 2$ (see `Counterexamples` for the boundary divergence proofs).
-/

@[expose] public section

namespace Papers.arxiv_2309_13134

open Complex Finset Filter Polynomial PowerSeries Topology
open scoped Real

/-- The $k$-th Euler polynomial $E_k(X) \in \mathbb{Q}[X]$, given by Srivastava and Pintér's
identity $E_k(X) = \frac{2^{k+1}}{k+1}\left(B_{k+1}\!\left(\frac{X+1}{2}\right) -
B_{k+1}\!\left(\frac{X}{2}\right)\right)$. -/
noncomputable def eulerPoly (k : ℕ) : ℚ[X] :=
  Polynomial.C ((2 : ℚ) ^ (k + 1) / (k + 1)) *
    ((Polynomial.bernoulli (k + 1)).comp (Polynomial.C (1 / 2) * (Polynomial.X + 1)) -
      (Polynomial.bernoulli (k + 1)).comp (Polynomial.C (1 / 2) * Polynomial.X))

/-- Definitional characterization of `eulerPoly`. -/
theorem eulerPoly_def (k : ℕ) :
    eulerPoly k =
      Polynomial.C ((2 : ℚ) ^ (k + 1) / (k + 1)) *
        ((Polynomial.bernoulli (k + 1)).comp (Polynomial.C (1 / 2) * (Polynomial.X + 1)) -
          (Polynomial.bernoulli (k + 1)).comp (Polynomial.C (1 / 2) * Polynomial.X)) := rfl

/-- Real-valued $k$-th Euler polynomial function $E_k(x)$ for $x \in \mathbb{R}$. -/
noncomputable def eulerFun (k : ℕ) (x : ℝ) : ℝ :=
  Polynomial.aeval x (eulerPoly k)

/-- Definitional characterization of `eulerFun`. -/
theorem eulerFun_def (k : ℕ) (x : ℝ) :
    eulerFun k x = Polynomial.aeval x (eulerPoly k) := rfl

/-- Complex-valued $k$-th Euler polynomial function $E_k(z)$ for $z \in \mathbb{C}$. -/
noncomputable def eulerFunC (k : ℕ) (z : ℂ) : ℂ :=
  Polynomial.aeval z (eulerPoly k)

/-- Definitional characterization of `eulerFunC`. -/
theorem eulerFunC_def (k : ℕ) (z : ℂ) :
    eulerFunC k z = Polynomial.aeval z (eulerPoly k) := rfl

/-- Compatibility of `eulerFun` and `eulerFunC` under `Real.toComplex`. -/
@[simp]
theorem ofReal_eulerFun (k : ℕ) (x : ℝ) :
    (eulerFun k x : ℂ) = eulerFunC k (x : ℂ) := by
  change algebraMap ℝ ℂ ((eulerPoly k).eval₂ (algebraMap ℚ ℝ) x) =
    (eulerPoly k).eval₂ (algebraMap ℚ ℂ) (algebraMap ℝ ℂ x)
  rw [Polynomial.hom_eval₂, ← IsScalarTower.algebraMap_eq ℚ ℝ ℂ]

/-- Continuity of `eulerFun k` on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_eulerFun (k : ℕ) : Continuous (eulerFun k) := by
  have hfun : eulerFun k = fun x : ℝ ↦ Polynomial.aeval x (eulerPoly k) :=
    funext (eulerFun_def k)
  rw [hfun]
  exact (eulerPoly k).continuous_aeval

private lemma eulerPoly_powerSeries_mul_exp_add_one (A : Type*) [CommRing A] [IsDomain A]
    [Algebra ℚ A] (x : A) :
    (PowerSeries.mk fun k : ℕ ↦
        Polynomial.aeval x ((1 / (k.factorial : ℚ)) • eulerPoly k)) *
      (PowerSeries.exp A + 1) =
      2 * PowerSeries.rescale x (PowerSeries.exp A) := by
  let hA : A := algebraMap ℚ A (1 / 2)
  have hhA2 : hA * 2 = 1 := by
    dsimp [hA]
    rw [← map_ofNat (algebraMap ℚ A) 2, ← map_mul]
    norm_num
  have hb1 := Polynomial.bernoulli_generating_function (hA * (x + 1))
  have hb2 := Polynomial.bernoulli_generating_function (hA * x)
  have hsub :
      ((PowerSeries.mk fun n ↦
          Polynomial.aeval (hA * (x + 1)) ((1 / (n.factorial : ℚ)) • Polynomial.bernoulli n)) -
        (PowerSeries.mk fun n ↦
          Polynomial.aeval (hA * x) ((1 / (n.factorial : ℚ)) • Polynomial.bernoulli n))) *
        (PowerSeries.exp A - 1) =
      PowerSeries.X *
        (PowerSeries.rescale (hA * (x + 1)) (PowerSeries.exp A) -
          PowerSeries.rescale (hA * x) (PowerSeries.exp A)) := by
    rw [sub_mul, hb1, hb2, mul_sub]
  let E : PowerSeries A :=
    PowerSeries.mk fun k : ℕ ↦ Polynomial.aeval x ((1 / (k.factorial : ℚ)) • eulerPoly k)
  have hlhs_series :
      ((PowerSeries.mk fun n ↦
          Polynomial.aeval (hA * (x + 1)) ((1 / (n.factorial : ℚ)) • Polynomial.bernoulli n)) -
        (PowerSeries.mk fun n ↦
          Polynomial.aeval (hA * x) ((1 / (n.factorial : ℚ)) • Polynomial.bernoulli n))) =
      PowerSeries.C hA * PowerSeries.X * PowerSeries.rescale hA E := by
    ext n
    cases n with
    | zero =>
      simp [PowerSeries.coeff_zero_eq_constantCoeff]
    | succ k =>
      rw [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale]
      dsimp only [E]
      rw [PowerSeries.coeff_mk, Polynomial.smul_eq_C_mul, map_mul, Polynomial.aeval_C,
        eulerPoly_def]
      have ha1 : Polynomial.aeval x (Polynomial.C (1 / 2 : ℚ) * (Polynomial.X + 1)) =
          hA * (x + 1) := by
        simp only [map_mul, Polynomial.aeval_C, map_add, Polynomial.aeval_X, map_one, hA]
      have ha2 : Polynomial.aeval x (Polynomial.C (1 / 2 : ℚ) * Polynomial.X) = hA * x := by
        simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, hA]
      have hfac : ((k + 1).factorial : ℚ) = ((k + 1 : ℚ) * (k.factorial : ℚ)) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hrat :
          algebraMap ℚ A (1 / ((k + 1).factorial : ℚ)) =
            hA * hA ^ k * algebraMap ℚ A (1 / (k.factorial : ℚ)) *
              algebraMap ℚ A ((2 : ℚ) ^ (k + 1) / ((k : ℚ) + 1)) := by
        dsimp [hA]
        rw [← map_pow, ← map_mul, ← map_mul, ← map_mul]
        congr 1
        rw [hfac]
        have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
        have hkfac : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        field_simp [hk1, hkfac]
        rw [pow_succ, ← mul_assoc, ← mul_pow]
        norm_num
      have hrhs_p :
          Polynomial.aeval x
              ((Polynomial.bernoulli (k + 1)).comp (Polynomial.C (1 / 2) * (Polynomial.X + 1)) -
                (Polynomial.bernoulli (k + 1)).comp (Polynomial.C (1 / 2) * Polynomial.X)) =
            Polynomial.aeval (hA * (x + 1)) (Polynomial.bernoulli (k + 1)) -
              Polynomial.aeval (hA * x) (Polynomial.bernoulli (k + 1)) := by
        rw [map_sub, Polynomial.aeval_comp, Polynomial.aeval_comp, ha1, ha2]
      simp only [Polynomial.smul_eq_C_mul, map_mul, Polynomial.aeval_C]
      rw [hrhs_p, hrat]
      ring
  have hrhs_exp :
      PowerSeries.rescale (hA * (x + 1)) (PowerSeries.exp A) -
        PowerSeries.rescale (hA * x) (PowerSeries.exp A) =
      PowerSeries.rescale (hA * x) (PowerSeries.exp A) *
        (PowerSeries.rescale hA (PowerSeries.exp A) - 1) := by
    have hsplit : hA * (x + 1) = hA * x + hA := by ring
    rw [hsplit, ← PowerSeries.exp_mul_exp_eq_exp_add, mul_sub, mul_one]
  have hexp_sq :
      PowerSeries.exp A - 1 =
        (PowerSeries.rescale hA (PowerSeries.exp A) + 1) *
          (PowerSeries.rescale hA (PowerSeries.exp A) - 1) := by
    have h1 : (1 : A) = hA + hA := by
      calc (1 : A) = hA * 2 := hhA2.symm
        _ = hA + hA := by ring
    have hexp1 : PowerSeries.exp A =
        PowerSeries.rescale hA (PowerSeries.exp A) *
          PowerSeries.rescale hA (PowerSeries.exp A) := by
      have hres1 : PowerSeries.exp A = PowerSeries.rescale (1 : A) (PowerSeries.exp A) := by
        rw [PowerSeries.rescale_one, RingHom.id_apply]
      conv_lhs => rw [hres1, h1, ← PowerSeries.exp_mul_exp_eq_exp_add]
    conv_lhs => arg 1; rw [hexp1]
    ring
  rw [hlhs_series, hrhs_exp, hexp_sq] at hsub
  have hXne : (PowerSeries.X : PowerSeries A) ≠ 0 := PowerSeries.X_ne_zero
  have hfac_ne : PowerSeries.rescale hA (PowerSeries.exp A) - 1 ≠ 0 := by
    intro h0
    have hc := congrArg (PowerSeries.coeff 1) h0
    simp only [map_sub, PowerSeries.coeff_rescale, pow_one, PowerSeries.coeff_exp,
      Nat.factorial_one, Nat.cast_one, div_one, map_one, PowerSeries.coeff_one,
      one_ne_zero, ↓reduceIte, sub_zero, map_zero, mul_one] at hc
    rw [hc, zero_mul] at hhA2
    exact one_ne_zero hhA2.symm
  have hcancel1 :
      PowerSeries.C hA * PowerSeries.rescale hA E *
        ((PowerSeries.rescale hA (PowerSeries.exp A) + 1) *
          (PowerSeries.rescale hA (PowerSeries.exp A) - 1)) =
      PowerSeries.rescale (hA * x) (PowerSeries.exp A) *
        (PowerSeries.rescale hA (PowerSeries.exp A) - 1) := by
    apply mul_left_cancel₀ hXne
    linear_combination hsub
  have hcancel2 :
      PowerSeries.C hA * PowerSeries.rescale hA E *
        (PowerSeries.rescale hA (PowerSeries.exp A) + 1) =
      PowerSeries.rescale (hA * x) (PowerSeries.exp A) := by
    apply mul_right_cancel₀ hfac_ne
    linear_combination hcancel1
  have hres2 := congrArg (PowerSeries.rescale (2 : A)) hcancel2
  have hrescale_C : ∀ a c : A, PowerSeries.rescale a (PowerSeries.C c) = PowerSeries.C c := by
    intro a c
    ext n
    cases n <;> simp
  have hx2 : hA * x * 2 = x := by
    calc hA * x * 2 = (hA * 2) * x := by ring
      _ = x := by rw [hhA2, one_mul]
  simp only [map_mul, map_add, map_one, hrescale_C, PowerSeries.rescale_rescale, hhA2, hx2,
    PowerSeries.rescale_one, RingHom.id_apply] at hres2
  have hC2 : PowerSeries.C hA * 2 = 1 := by
    rw [show (2 : PowerSeries A) = PowerSeries.C 2 from rfl, ← map_mul, hhA2, map_one]
  calc E * (PowerSeries.exp A + 1)
      = (PowerSeries.C hA * 2) * (E * (PowerSeries.exp A + 1)) := by
          rw [hC2, one_mul]
    _ = 2 * (PowerSeries.C hA * E * (PowerSeries.exp A + 1)) := by ring
    _ = 2 * PowerSeries.rescale x (PowerSeries.exp A) := by rw [hres2]

/-- Recurrence identity for the Euler polynomials:
$2 E_k(X) = 2 X^k - \sum_{j=0}^{k-1} \binom{k}{j} E_j(X)$. -/
theorem eulerPoly_eq_neg_sum (k : ℕ) :
    2 * eulerPoly k =
      2 * Polynomial.X ^ k -
        ∑ j ∈ Finset.range k, Polynomial.C (k.choose j : ℚ) * eulerPoly j := by
  have hps := eulerPoly_powerSeries_mul_exp_add_one ℚ[X] Polynomial.X
  have hc := congrArg (PowerSeries.coeff k) hps
  have hrhs :
      PowerSeries.coeff k (2 * PowerSeries.rescale Polynomial.X (PowerSeries.exp ℚ[X])) =
        2 * Polynomial.X ^ k * Polynomial.C (1 / (k.factorial : ℚ)) := by
    rw [show (2 : PowerSeries ℚ[X]) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Polynomial.algebraMap_eq]
    ring
  rw [hrhs, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ] at hc
  simp only [PowerSeries.coeff_mk, Polynomial.aeval_X_left, AlgHom.id_apply, Algebra.smul_def,
    Polynomial.algebraMap_eq, map_add, PowerSeries.coeff_exp, tsub_self, Nat.factorial_zero,
    Nat.cast_one, div_one, map_one, PowerSeries.coeff_one, ↓reduceIte] at hc
  have hkfac : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hmul := congrArg (· * Polynomial.C (k.factorial : ℚ)) hc
  have hlhs1 :
      Polynomial.C (1 / (k.factorial : ℚ)) * eulerPoly k * (1 + 1) *
        Polynomial.C (k.factorial : ℚ) = 2 * eulerPoly k := by
    calc Polynomial.C (1 / (k.factorial : ℚ)) * eulerPoly k * (1 + 1) *
          Polynomial.C (k.factorial : ℚ)
        = (Polynomial.C (1 / (k.factorial : ℚ)) * Polynomial.C (k.factorial : ℚ)) *
            (1 + 1) * eulerPoly k := by ring
      _ = Polynomial.C ((1 / (k.factorial : ℚ)) * (k.factorial : ℚ)) *
            (1 + 1) * eulerPoly k := by rw [← map_mul]
      _ = 2 * eulerPoly k := by
          rw [one_div_mul_cancel hkfac, map_one, one_mul, one_add_one_eq_two]
  have hlhs2 :
      (∑ x ∈ Finset.range k,
        Polynomial.C (1 / (x.factorial : ℚ)) * eulerPoly x *
          (Polynomial.C (1 / ((k - x).factorial : ℚ)) +
            if k - x = 0 then 1 else 0)) *
        Polynomial.C (k.factorial : ℚ) =
      ∑ j ∈ Finset.range k, Polynomial.C (k.choose j : ℚ) * eulerPoly j := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < k := Finset.mem_range.mp hj
    have hkj_ne : k - j ≠ 0 := by omega
    simp only [hkj_ne, ↓reduceIte, add_zero]
    calc Polynomial.C (1 / (j.factorial : ℚ)) * eulerPoly j *
          Polynomial.C (1 / ((k - j).factorial : ℚ)) * Polynomial.C (k.factorial : ℚ)
        = Polynomial.C ((1 / (j.factorial : ℚ)) * (1 / ((k - j).factorial : ℚ)) *
            (k.factorial : ℚ)) * eulerPoly j := by
          simp only [map_mul]
          ring
      _ = Polynomial.C (k.choose j : ℚ) * eulerPoly j := by
          congr 1
          rw [Nat.cast_choose ℚ hj_lt.le]
          have hjfac : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
          have hkjfac : ((k - j).factorial : ℚ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - j))
          field_simp [hjfac, hkjfac]
  have hrhs' :
      2 * Polynomial.X ^ k * Polynomial.C (1 / (k.factorial : ℚ)) *
        Polynomial.C (k.factorial : ℚ) = 2 * Polynomial.X ^ k := by
    rw [mul_assoc, ← map_mul, one_div_mul_cancel hkfac, map_one, mul_one]
  rw [add_mul, hlhs1, hlhs2, hrhs'] at hmul
  exact eq_sub_of_add_eq' hmul

private lemma rat_poly_mul_two_eq {p q : ℚ[X]} (h : 2 * p = 2 * q) : p = q := by
  ext n
  have hn := congrArg (·.coeff n) h
  simp only [Polynomial.coeff_ofNat_mul] at hn
  linarith

/-- Explicit formula for $E_0(X) = 1$. -/
@[simp]
theorem eulerPoly_zero : eulerPoly 0 = 1 := by
  apply rat_poly_mul_two_eq
  rw [eulerPoly_eq_neg_sum 0]
  simp

/-- Explicit formula for $E_1(X) = X - \frac{1}{2}$. -/
theorem eulerPoly_one : eulerPoly 1 = Polynomial.X - Polynomial.C (1 / 2) := by
  apply rat_poly_mul_two_eq
  rw [eulerPoly_eq_neg_sum 1]
  simp only [pow_one, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_one,
    map_one, one_mul, eulerPoly_zero]
  ext n
  simp only [Polynomial.coeff_sub, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X,
    Polynomial.coeff_C, Polynomial.coeff_one]
  split_ifs <;> norm_num

/-- Explicit formula for $E_2(X) = X^2 - X$. -/
theorem eulerPoly_two : eulerPoly 2 = Polynomial.X ^ 2 - Polynomial.X := by
  apply rat_poly_mul_two_eq
  rw [eulerPoly_eq_neg_sum 2, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.cast_one, map_one, one_mul, eulerPoly_zero,
    show Nat.choose 2 1 = 2 by decide, Nat.cast_ofNat, eulerPoly_one]
  ext n
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_ofNat_mul,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
    Polynomial.coeff_one]
  split_ifs <;> norm_num

/-- Explicit formula for $E_3(X) = X^3 - \frac{3}{2} X^2 + \frac{1}{4}$. -/
theorem eulerPoly_three :
    eulerPoly 3 =
      Polynomial.X ^ 3 - Polynomial.C (3 / 2) * Polynomial.X ^ 2 + Polynomial.C (1 / 4) := by
  apply rat_poly_mul_two_eq
  rw [eulerPoly_eq_neg_sum 3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.cast_one, map_one, one_mul, eulerPoly_zero,
    show Nat.choose 3 1 = 3 by decide, show Nat.choose 3 2 = 3 by decide, Nat.cast_ofNat,
    eulerPoly_one, eulerPoly_two]
  ext n
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_ofNat_mul,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
    Polynomial.coeff_one]
  split_ifs <;> norm_num

/-- Explicit formula for $E_0(x) = 1$ on $\mathbb{R}$. -/
@[simp]
theorem eulerFun_zero (x : ℝ) : eulerFun 0 x = 1 := by
  simp [eulerFun_def]

/-- Explicit formula for $E_1(x) = x - \frac{1}{2}$ on $\mathbb{R}$. -/
theorem eulerFun_one (x : ℝ) : eulerFun 1 x = x - 1 / 2 := by
  simp [eulerFun_def, eulerPoly_one]

/-- Explicit formula for $E_2(x) = x^2 - x$ on $\mathbb{R}$. -/
theorem eulerFun_two (x : ℝ) : eulerFun 2 x = x ^ 2 - x := by
  simp [eulerFun_def, eulerPoly_two]

/-- Explicit formula for $E_3(x) = x^3 - \frac{3}{2} x^2 + \frac{1}{4}$ on $\mathbb{R}$. -/
theorem eulerFun_three (x : ℝ) : eulerFun 3 x = x ^ 3 - 3 / 2 * x ^ 2 + 1 / 4 := by
  simp only [eulerFun_def, eulerPoly_three, map_add, map_sub, map_mul, map_pow,
    Polynomial.aeval_X, Polynomial.aeval_C]
  norm_num

/-- Proposition 1 `(1.1)` (polynomial form): $E_k(1 - X) = (-1)^k E_k(X)$. -/
theorem eulerPoly_comp_one_sub_X (k : ℕ) :
    (eulerPoly k).comp (1 - Polynomial.X) = (-1) ^ k * eulerPoly k := by
  rw [eulerPoly_def]
  simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sub_comp, Polynomial.comp_assoc,
    Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp]
  have h1 : Polynomial.C (1 / 2 : ℚ) * (1 - Polynomial.X + 1) =
      1 - Polynomial.C (1 / 2 : ℚ) * Polynomial.X := by
    ext n
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_one]
    split_ifs <;> norm_num
  have h2 : Polynomial.C (1 / 2 : ℚ) * (1 - Polynomial.X) =
      1 - Polynomial.C (1 / 2 : ℚ) * (Polynomial.X + 1) := by
    ext n
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_one]
    split_ifs <;> norm_num
  have hb1 := congrArg (·.comp (Polynomial.C (1 / 2 : ℚ) * Polynomial.X))
    (Polynomial.bernoulli_comp_one_sub_X (k + 1))
  have hb2 := congrArg (·.comp (Polynomial.C (1 / 2 : ℚ) * (Polynomial.X + 1)))
    (Polynomial.bernoulli_comp_one_sub_X (k + 1))
  simp only [Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.neg_comp, Polynomial.one_comp,
    Polynomial.X_comp, Polynomial.mul_comp, Polynomial.pow_comp] at hb1 hb2
  rw [h1, h2, hb1, hb2, pow_succ']
  ring

/-- Proposition 1 `(1.1)` on $\mathbb{R}$: $E_k(1 - x) = (-1)^k E_k(x)$. -/
theorem eulerFun_one_sub (k : ℕ) (x : ℝ) :
    eulerFun k (1 - x) = (-1 : ℝ) ^ k * eulerFun k x := by
  have hc := congrArg (Polynomial.aeval x) (eulerPoly_comp_one_sub_X k)
  simpa [eulerFun_def, Polynomial.aeval_comp] using hc

/-- Proposition 1 `(1.1)` midpoint vanishing: $E_{2k+1}(1/2) = 0$ for all $k \in \mathbb{N}$. -/
theorem eulerFun_two_mul_add_one_half (k : ℕ) :
    eulerFun (2 * k + 1) (1 / 2) = 0 := by
  have h := eulerFun_one_sub (2 * k + 1) (1 / 2)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, pow_succ', pow_mul, neg_one_sq, one_pow,
    mul_one, neg_one_mul] at h
  linarith

/-- The $k$-th Euler number $E_k \in \mathbb{Z}$, defined via the integer binomial recurrence
$E_0 = 1$ and $E_k = -\sum_{j=1}^{\lfloor k/2 \rfloor} \binom{k}{2j} E_{k - 2j}$ for $k \ge 1$. -/
def eulerNumber (k : ℕ) : ℤ :=
  if k = 0 then 1
  else
    -∑ j ∈ Finset.range (k / 2), (k.choose (2 * (j + 1)) : ℤ) * eulerNumber (k - 2 * (j + 1))
termination_by k
decreasing_by omega

/-- Zeroth Euler number: $E_0 = 1$. -/
@[simp]
theorem eulerNumber_zero : eulerNumber 0 = 1 := by
  rw [eulerNumber.eq_def]
  simp

/-- Integer binomial recurrence for `eulerNumber` at positive indices $k \ge 1$. -/
theorem eulerNumber_eq_neg_sum {k : ℕ} (hk : 1 ≤ k) :
    eulerNumber k =
      -∑ j ∈ Finset.Icc 1 (k / 2), (k.choose (2 * j) : ℤ) * eulerNumber (k - 2 * j) := by
  rw [eulerNumber.eq_def]
  split_ifs with h0
  · exact absurd h0 (by omega)
  · congr 1
    refine Finset.sum_bij'
      (fun j _ ↦ j + 1)
      (fun r _ ↦ r - 1)
      ?_ ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Icc]
      omega
    · intro r hr
      rw [Finset.mem_Icc] at hr
      rw [Finset.mem_range]
      omega
    · intro _ _; omega
    · intro r hr
      rw [Finset.mem_Icc] at hr
      omega
    · intro _ _; rfl

/-- First Euler number: $E_1 = 0$. -/
@[simp]
theorem eulerNumber_one : eulerNumber 1 = 0 := by
  rw [eulerNumber_eq_neg_sum (le_refl 1)]
  decide

/-- Second Euler number: $E_2 = -1$. -/
@[simp]
theorem eulerNumber_two : eulerNumber 2 = -1 := by
  rw [eulerNumber_eq_neg_sum (by omega : 1 ≤ 2)]
  have hIcc : Finset.Icc 1 (2 / 2) = {1} := by decide
  rw [hIcc]
  simp

/-- Third Euler number: $E_3 = 0$. -/
@[simp]
theorem eulerNumber_three : eulerNumber 3 = 0 := by
  rw [eulerNumber_eq_neg_sum (by omega : 1 ≤ 3)]
  have hIcc : Finset.Icc 1 (3 / 2) = {1} := by decide
  rw [hIcc]
  simp

/-- Fourth Euler number: $E_4 = 5$. -/
@[simp]
theorem eulerNumber_four : eulerNumber 4 = 5 := by
  rw [eulerNumber_eq_neg_sum (by omega : 1 ≤ 4)]
  have hIcc : Finset.Icc 1 (4 / 2) = {1, 2} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [mul_one, Nat.reduceSub, eulerNumber_two, Int.reduceNeg, mul_neg, Nat.reduceMul,
    Nat.choose_self, Nat.cast_one, tsub_self, eulerNumber_zero, neg_add_rev, neg_neg]
  decide

/-- Rational identity relating `eulerNumber k` and `eulerPoly k` at $1/2$:
$E_k = 2^k E_k(1/2)$ in $\mathbb{Q}$. -/
theorem eulerNumber_coe_rat (k : ℕ) :
    (eulerNumber k : ℚ) = (2 : ℚ) ^ k * (eulerPoly k).eval (1 / 2) := by
  have hps := eulerPoly_powerSeries_mul_exp_add_one ℚ (1 / 2 : ℚ)
  have hres := congrArg (PowerSeries.rescale (2 : ℚ)) hps
  simp only [map_mul, map_add, map_one, map_ofNat, PowerSeries.rescale_rescale] at hres
  have h12 : (1 / 2 : ℚ) * 2 = 1 := by norm_num
  rw [h12, PowerSeries.rescale_one, RingHom.id_apply] at hres
  have hinv := congrArg (· * PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ)) hres
  have hexp_prod1 :
      (PowerSeries.rescale (2 : ℚ) (PowerSeries.exp ℚ) + 1) *
        PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ) =
      PowerSeries.exp ℚ + PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ) := by
    rw [add_mul, one_mul, PowerSeries.exp_mul_exp_eq_exp_add, show (2 : ℚ) + -1 = 1 by norm_num,
      PowerSeries.rescale_one, RingHom.id_apply]
  have hexp_prod2 :
      2 * PowerSeries.exp ℚ * PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ) = 2 := by
    have hexp_inv : PowerSeries.exp ℚ * PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ) = 1 := by
      have h := PowerSeries.exp_mul_exp_eq_exp_add (1 : ℚ) (-1 : ℚ)
      rw [add_neg_cancel, PowerSeries.rescale_zero_apply, PowerSeries.constantCoeff_exp, map_one,
        PowerSeries.rescale_one, RingHom.id_apply] at h
      exact h
    rw [mul_assoc, hexp_inv, mul_one]
  rw [mul_assoc, hexp_prod1, hexp_prod2] at hinv
  let w : ℕ → ℚ := fun m ↦ (2 : ℚ) ^ m * (eulerPoly m).eval (1 / 2)
  have hw_rec : ∀ m : ℕ,
      ∑ j ∈ Finset.range (m + 1),
        (w j / (j.factorial : ℚ)) * ((1 + (-1 : ℚ) ^ (m - j)) / ((m - j).factorial : ℚ)) =
        if m = 0 then 2 else 0 := by
    intro m
    have hc := congrArg (PowerSeries.coeff m) hinv
    rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
    have hrhs : PowerSeries.coeff m (2 : PowerSeries ℚ) = if m = 0 then 2 else 0 := by
      rw [show (2 : PowerSeries ℚ) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C]
    rw [hrhs] at hc
    rw [← hc]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_mk, Algebra.smul_def,
      Polynomial.algebraMap_eq, Polynomial.coe_aeval_eq_eval, Polynomial.eval_mul,
      Polynomial.eval_C, map_add, PowerSeries.coeff_exp, Algebra.algebraMap_self,
      RingHom.id_apply, w]
    ring
  change (eulerNumber k : ℚ) = w k
  induction k using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · have h0 := hw_rec 0
      rw [zero_add, Finset.range_one, Finset.sum_singleton, tsub_zero, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one] at h0
      norm_num at h0
      rw [eulerNumber_zero, Int.cast_one]
      exact h0.symm
    · have hm := hw_rec (m + 1)
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hm
      rw [Finset.sum_range_succ] at hm
      simp only [tsub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hm
      rw [show (1 + 1 : ℚ) = 2 by norm_num] at hm
      have hfac_ne : ((m + 1).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
      have hmul := congrArg (· * (((m + 1).factorial : ℚ) / 2)) hm
      rw [zero_mul, add_mul] at hmul
      have hhead :
          (w (m + 1) / ((m + 1).factorial : ℚ) * 2) * (((m + 1).factorial : ℚ) / 2) =
            w (m + 1) := by
        field_simp [hfac_ne]
      have htail :
          (∑ j ∈ Finset.range (m + 1),
            (w j / (j.factorial : ℚ)) *
              ((1 + (-1 : ℚ) ^ (m + 1 - j)) / ((m + 1 - j).factorial : ℚ))) *
            (((m + 1).factorial : ℚ) / 2) =
          ∑ r ∈ Finset.Icc 1 ((m + 1) / 2),
            (((m + 1).choose (2 * r) : ℕ) : ℚ) * w ((m + 1) - 2 * r) := by
        rw [Finset.sum_mul]
        have hsplit :
            (∑ j ∈ Finset.range (m + 1),
              (w j / (j.factorial : ℚ)) *
                ((1 + (-1 : ℚ) ^ (m + 1 - j)) / ((m + 1 - j).factorial : ℚ)) *
                (((m + 1).factorial : ℚ) / 2)) =
            ∑ j ∈ Finset.range (m + 1),
              if (m + 1 - j) % 2 = 0 then
                (((m + 1).choose j : ℕ) : ℚ) * w j
              else 0 := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_lt : j < m + 1 := Finset.mem_range.mp hj
          rcases Nat.even_or_odd (m + 1 - j) with ⟨r, hr⟩ | ⟨r, hr⟩
          · have hmod : (m + 1 - j) % 2 = 0 := by omega
            have hpow : (-1 : ℚ) ^ (m + 1 - j) = 1 := by
              rw [hr, ← two_mul, pow_mul, neg_one_sq, one_pow]
            simp only [hmod, ↓reduceIte, hpow]
            have hchoose :
                (((m + 1).choose j : ℕ) : ℚ) =
                  ((m + 1).factorial : ℚ) /
                    ((j.factorial : ℚ) * ((m + 1 - j).factorial : ℚ)) := by
              rw [Nat.cast_choose ℚ hj_lt.le]
            rw [hchoose]
            have hjfac : (j.factorial : ℚ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
            have hsubfac : ((m + 1 - j).factorial : ℚ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1 - j))
            field_simp [hjfac, hsubfac]
            ring
          · have hmod : ¬((m + 1 - j) % 2 = 0) := by omega
            have hpow : (-1 : ℚ) ^ (m + 1 - j) = -1 := by
              rw [hr, pow_succ', pow_mul, neg_one_sq, one_pow, mul_one]
            simp [hmod, hpow]
        rw [hsplit, ← Finset.sum_filter]
        refine (Finset.sum_bij'
          (fun r _ ↦ m + 1 - 2 * r)
          (fun j _ ↦ (m + 1 - j) / 2)
          ?_ ?_ ?_ ?_ ?_).symm
        · intro r hr
          rw [Finset.mem_Icc] at hr
          rw [Finset.mem_filter, Finset.mem_range]
          omega
        · intro j hj
          rw [Finset.mem_filter, Finset.mem_range] at hj
          rw [Finset.mem_Icc]
          omega
        · intro r hr
          rw [Finset.mem_Icc] at hr
          omega
        · intro j hj
          rw [Finset.mem_filter, Finset.mem_range] at hj
          omega
        · intro r hr
          rw [Finset.mem_Icc] at hr
          rw [Nat.choose_symm (by omega : 2 * r ≤ m + 1)]
      rw [hhead, htail] at hmul
      rw [eulerNumber_eq_neg_sum (by omega : 1 ≤ m + 1), Int.cast_neg, Int.cast_sum]
      have hsum_eq :
          (∑ r ∈ Finset.Icc 1 ((m + 1) / 2),
            (((m + 1).choose (2 * r) : ℕ) : ℚ) * (eulerNumber ((m + 1) - 2 * r) : ℚ)) =
          ∑ r ∈ Finset.Icc 1 ((m + 1) / 2),
            (((m + 1).choose (2 * r) : ℕ) : ℚ) * w ((m + 1) - 2 * r) := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_Icc] at hr
        rw [ih ((m + 1) - 2 * r) (by omega)]
      push_cast
      linarith

/-- Proposition 1 `(1.2)`: $E_k = 2^k E_k(1/2)$ for all $k \in \mathbb{N}$. -/
theorem eulerNumber_eq (k : ℕ) :
    (eulerNumber k : ℝ) = (2 : ℝ) ^ k * eulerFun k (1 / 2) := by
  have h := congrArg (algebraMap ℚ ℝ) (eulerNumber_coe_rat k)
  rw [map_intCast, map_mul, map_pow, map_ofNat, ← Polynomial.coe_aeval_eq_eval,
    ← Polynomial.aeval_algebraMap_apply (R := ℚ)] at h
  simpa [eulerFun_def] using h

/-- Proposition 1 `(1.3)` (polynomial form): $E_k(X + 1) + E_k(X) = 2 X^k$. -/
theorem eulerPoly_comp_add_one (k : ℕ) :
    (eulerPoly k).comp (Polynomial.X + 1) + eulerPoly k = 2 * Polynomial.X ^ k := by
  rw [eulerPoly_def]
  simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sub_comp, Polynomial.comp_assoc,
    Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp]
  have h1 : Polynomial.C (1 / 2 : ℚ) * (Polynomial.X + 1 + 1) =
      1 + Polynomial.C (1 / 2 : ℚ) * Polynomial.X := by
    ext n
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_one]
    split_ifs <;> norm_num
  have hbern :
      (Polynomial.bernoulli (k + 1)).comp (1 + Polynomial.C (1 / 2 : ℚ) * Polynomial.X) =
        (Polynomial.bernoulli (k + 1)).comp (Polynomial.C (1 / 2 : ℚ) * Polynomial.X) +
          (k + 1) • (Polynomial.C (1 / 2 : ℚ) * Polynomial.X) ^ k := by
    have hb := congrArg (·.comp (Polynomial.C (1 / 2 : ℚ) * Polynomial.X))
      (Polynomial.bernoulli_comp_one_add_X (k + 1))
    simpa [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp,
      Polynomial.smul_comp, Polynomial.pow_comp] using hb
  rw [h1, hbern]
  have hcancel :
      Polynomial.C ((2 : ℚ) ^ (k + 1) / (k + 1)) *
          ((Polynomial.bernoulli (k + 1)).comp (Polynomial.C (1 / 2) * Polynomial.X) +
            (k + 1) • (Polynomial.C (1 / 2) * Polynomial.X) ^ k -
            (Polynomial.bernoulli (k + 1)).comp (Polynomial.C (1 / 2) * (Polynomial.X + 1))) +
        Polynomial.C ((2 : ℚ) ^ (k + 1) / (k + 1)) *
          ((Polynomial.bernoulli (k + 1)).comp (Polynomial.C (1 / 2) * (Polynomial.X + 1)) -
            (Polynomial.bernoulli (k + 1)).comp (Polynomial.C (1 / 2) * Polynomial.X)) =
      Polynomial.C ((2 : ℚ) ^ (k + 1) / (k + 1)) *
        ((k + 1) • (Polynomial.C (1 / 2) * Polynomial.X) ^ k) := by
    ring
  rw [hcancel]
  ext n
  simp only [nsmul_eq_mul, mul_pow, ← Polynomial.C_pow, Polynomial.coeff_C_mul,
    Polynomial.coeff_natCast_mul, Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_mul]
  split_ifs
  · have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hk1]
    rw [pow_succ', mul_assoc, ← mul_pow]
    norm_num
  · simp

/-- Proposition 1 `(1.3)` on $\mathbb{R}$: $E_k(x + 1) + E_k(x) = 2 x^k$. -/
theorem eulerFun_add_one (k : ℕ) (x : ℝ) :
    eulerFun k (x + 1) + eulerFun k x = 2 * x ^ k := by
  have hc := congrArg (Polynomial.aeval x) (eulerPoly_comp_add_one k)
  simpa [eulerFun_def, Polynomial.aeval_comp, map_ofNat] using hc

/-- Repaired Proposition 1 `(1.4)`: for every positive integer $k \ge 1$,
$E_{2k}(1) = E_{2k}(0) = 0$. (At $k = 0$, $E_0(1) = E_0(0) = 1$.) -/
theorem eulerFun_two_mul_one_and_zero {k : ℕ} (hk : 1 ≤ k) :
    eulerFun (2 * k) 1 = 0 ∧ eulerFun (2 * k) 0 = 0 := by
  have hsym := eulerFun_one_sub (2 * k) 0
  have hadd := eulerFun_add_one (2 * k) 0
  rw [sub_zero, pow_mul, neg_one_sq, one_pow, one_mul] at hsym
  rw [zero_add, zero_pow (by omega : 2 * k ≠ 0), mul_zero] at hadd
  exact ⟨by linarith, by linarith⟩

/-- Endpoint vanishing $E_{2k}(1) = 0$ for all $k \ge 1$. -/
theorem eulerFun_two_mul_one {k : ℕ} (hk : 1 ≤ k) :
    eulerFun (2 * k) 1 = 0 :=
  (eulerFun_two_mul_one_and_zero hk).1

/-- Endpoint vanishing $E_{2k}(0) = 0$ for all $k \ge 1$. -/
theorem eulerFun_two_mul_zero {k : ℕ} (hk : 1 ≤ k) :
    eulerFun (2 * k) 0 = 0 :=
  (eulerFun_two_mul_one_and_zero hk).2

/-- Polynomial derivative of $E_{k+1}(X)$ (Proposition 1 `(1.5)`):
$E'_{k+1}(X) = (k + 1) E_k(X)$. -/
theorem derivative_eulerPoly_succ (k : ℕ) :
    Polynomial.derivative (eulerPoly (k + 1)) = Polynomial.C ((k + 1 : ℕ) : ℚ) * eulerPoly k := by
  rw [eulerPoly_def (k + 1), Polynomial.derivative_C_mul, Polynomial.derivative_sub,
    Polynomial.derivative_comp, Polynomial.derivative_comp,
    Polynomial.derivative_bernoulli_add_one (k + 1)]
  have hd1 : Polynomial.derivative (Polynomial.C (1 / 2 : ℚ) * (Polynomial.X + 1)) =
      Polynomial.C (1 / 2 : ℚ) := by
    simp
  have hd2 : Polynomial.derivative (Polynomial.C (1 / 2 : ℚ) * Polynomial.X) =
      Polynomial.C (1 / 2 : ℚ) := by
    simp
  have hcast : (((k + 1 : ℕ) : ℚ[X]) + 1) = Polynomial.C (((k + 1 : ℕ) : ℚ) + 1) := by simp
  rw [hd1, hd2, hcast, eulerPoly_def k]
  simp only [Polynomial.mul_comp, Polynomial.C_comp]
  set D : ℚ[X] :=
    (Polynomial.bernoulli (k + 1)).comp (Polynomial.C (1 / 2) * (Polynomial.X + 1)) -
      (Polynomial.bernoulli (k + 1)).comp (Polynomial.C (1 / 2) * Polynomial.X)
  have h1 :
      Polynomial.C (1 / 2 : ℚ) * (Polynomial.C (((k + 1 : ℕ) : ℚ) + 1) *
          (Polynomial.bernoulli (k + 1)).comp (Polynomial.C (1 / 2) * (Polynomial.X + 1))) -
        Polynomial.C (1 / 2 : ℚ) * (Polynomial.C (((k + 1 : ℕ) : ℚ) + 1) *
          (Polynomial.bernoulli (k + 1)).comp (Polynomial.C (1 / 2) * Polynomial.X)) =
      Polynomial.C (1 / 2 : ℚ) * Polynomial.C (((k + 1 : ℕ) : ℚ) + 1) * D := by
    dsimp [D]
    ring
  rw [h1]
  have hk2 : ((k + 1 : ℕ) : ℚ) + 1 ≠ 0 := by positivity
  have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
  have hcoeff :
      Polynomial.C ((2 : ℚ) ^ (k + 1 + 1) / (((k + 1 : ℕ) : ℚ) + 1)) *
        (Polynomial.C (1 / 2 : ℚ) * Polynomial.C (((k + 1 : ℕ) : ℚ) + 1)) =
      Polynomial.C ((k + 1 : ℕ) : ℚ) * Polynomial.C ((2 : ℚ) ^ (k + 1) / ((k : ℚ) + 1)) := by
    rw [← map_mul, ← map_mul, ← map_mul]
    congr 1
    field_simp [hk2, hk1]
    push_cast
    ring
  rw [← mul_assoc, hcoeff, mul_assoc]

/-- Proposition 1 `(1.5)` for $k = 0$: $E'_0(x) = 0$. -/
theorem hasDerivAt_eulerFun_zero (x : ℝ) : HasDerivAt (eulerFun 0) 0 x := by
  have hfun : eulerFun 0 = fun _ : ℝ ↦ (1 : ℝ) := funext eulerFun_zero
  rw [hfun]
  exact hasDerivAt_const x (1 : ℝ)

/-- Proposition 1 `(1.5)` for $k + 1$: $E'_{k+1}(x) = (k + 1) E_k(x)$. -/
theorem hasDerivAt_eulerFun_succ (k : ℕ) (x : ℝ) :
    HasDerivAt (eulerFun (k + 1)) ((k + 1 : ℝ) * eulerFun k x) x := by
  have hd := ((eulerPoly (k + 1)).map (algebraMap ℚ ℝ)).hasDerivAt x
  rw [Polynomial.derivative_map, derivative_eulerPoly_succ k, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C] at hd
  have hfun : (fun t : ℝ ↦ ((eulerPoly (k + 1)).map (algebraMap ℚ ℝ)).eval t) =
      eulerFun (k + 1) := by
    funext t
    rw [eulerFun_def, Polynomial.eval_map_algebraMap]
  rw [hfun, Polynomial.eval_map_algebraMap, ← eulerFun_def k x] at hd
  simpa using hd

/-- Proposition 1 `(1.5)` for all $k \ge 1$: $E'_k(x) = k E_{k-1}(x)$. -/
theorem hasDerivAt_eulerFun {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    HasDerivAt (eulerFun k) ((k : ℝ) * eulerFun (k - 1) x) x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simpa using hasDerivAt_eulerFun_succ m x

/-- Generalized Bernoulli number $B_{2k+1, \chi_4}$ expressed in terms of $E_{2k}(1/2)$
(Proposition 1 `(1.6)`):
$B_{2k+1, \chi_4} = -(2k+1) 2^{2k-1} E_{2k}(1/2)$. -/
theorem dirichletChi4_generalizedBernoulli_odd (k : ℕ) :
    DirichletCharacter.generalizedBernoulli dirichletChi4 (2 * k + 1) =
      -((2 * k + 1 : ℕ) : ℂ) * (2 : ℂ) ^ (2 * (k : ℤ) - 1) * (eulerFun (2 * k) (1 / 2) : ℂ) := by
  rw [DirichletCharacter.generalizedBernoulli_def]
  have hsum4 :
      (∑ a : ZMod 4, dirichletChi4 a *
        algebraMap ℚ ℂ ((Polynomial.bernoulli (2 * k + 1)).eval
          (((if a = 0 then 4 else a.val : ℕ) : ℚ) / (4 : ℕ)))) =
      algebraMap ℚ ℂ ((Polynomial.bernoulli (2 * k + 1)).eval (1 / 4)) -
        algebraMap ℚ ℂ ((Polynomial.bernoulli (2 * k + 1)).eval (3 / 4)) := by
    have hval :
        (∑ a : ZMod 4, dirichletChi4 a *
          algebraMap ℚ ℂ ((Polynomial.bernoulli (2 * k + 1)).eval
            (((if a = 0 then 4 else a.val : ℕ) : ℚ) / (4 : ℕ)))) =
        ∑ a : ZMod 4, dirichletChi4 (a.val : ZMod 4) *
          algebraMap ℚ ℂ ((Polynomial.bernoulli (2 * k + 1)).eval
            (((if a.val = 0 then 4 else a.val : ℕ) : ℚ) / (4 : ℕ))) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have ha0 : (a.val = 0) ↔ (a = 0) := ZMod.val_eq_zero a
      simp [ha0]
    rw [hval, ZMod.sum_val_eq_sum_range (fun n : ℕ ↦ dirichletChi4 (n : ZMod 4) *
      algebraMap ℚ ℂ ((Polynomial.bernoulli (2 * k + 1)).eval
        (((if n = 0 then 4 else n : ℕ) : ℚ) / (4 : ℕ))))]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : dirichletChi4 ((0 : ℕ) : ZMod 4) = 0 := by simpa using dirichletChi4_two_mul 0
    have h1 : dirichletChi4 ((1 : ℕ) : ZMod 4) = 1 := by simp
    have h2 : dirichletChi4 ((2 : ℕ) : ZMod 4) = 0 := by simpa using dirichletChi4_two_mul 1
    have h3 : dirichletChi4 ((3 : ℕ) : ZMod 4) = -1 := by
      simpa using dirichletChi4_two_mul_add_one 1
    rw [h0, zero_mul, h1, one_mul, h2, zero_mul, h3]
    norm_num
    ring
  rw [hsum4]
  have hpoly_rat :
      (eulerPoly (2 * k)).eval (1 / 2 : ℚ) =
        ((2 : ℚ) ^ (2 * k + 1) / (2 * k + 1)) *
          ((Polynomial.bernoulli (2 * k + 1)).eval (3 / 4) -
            (Polynomial.bernoulli (2 * k + 1)).eval (1 / 4)) := by
    rw [eulerPoly_def]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    have ha1 : (1 / 2 : ℚ) * (1 / 2 + 1) = 3 / 4 := by norm_num
    have ha2 : (1 / 2 : ℚ) * (1 / 2) = 1 / 4 := by norm_num
    rw [ha1, ha2]
    push_cast
    rfl
  have heuler :
      (eulerFun (2 * k) (1 / 2) : ℂ) =
        algebraMap ℚ ℂ ((2 : ℚ) ^ (2 * k + 1) / (2 * k + 1)) *
          (algebraMap ℚ ℂ ((Polynomial.bernoulli (2 * k + 1)).eval (3 / 4)) -
            algebraMap ℚ ℂ ((Polynomial.bernoulli (2 * k + 1)).eval (1 / 4))) := by
    have h := congrArg (algebraMap ℚ ℂ) hpoly_rat
    rw [← Polynomial.coe_aeval_eq_eval, ← Polynomial.aeval_algebraMap_apply (R := ℚ), map_mul,
      map_sub] at h
    have hEq : Polynomial.aeval (algebraMap ℚ ℂ (1 / 2 : ℚ)) (eulerPoly (2 * k)) =
        (eulerFun (2 * k) (1 / 2) : ℂ) := by
      rw [ofReal_eulerFun, eulerFunC_def]
      congr 1
      norm_num
    exact hEq.symm.trans h
  rw [heuler]
  have hexp1 : (((2 * k + 1 : ℕ) : ℤ) - 1 : ℤ) = (2 * k : ℤ) := by omega
  rw [hexp1, map_zpow₀, map_natCast, Nat.cast_ofNat]
  have hpow4 : (4 : ℂ) ^ (2 * (k : ℤ)) =
      (2 : ℂ) ^ (2 * (k : ℤ) - 1) * (2 : ℂ) ^ (2 * k + 1) := by
    have h4 : (4 : ℂ) = (2 : ℂ) ^ (2 : ℤ) := by norm_num
    rw [h4, ← zpow_mul, ← zpow_natCast (2 : ℂ) (2 * k + 1),
      ← zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0)]
    congr 1
    omega
  have hk_ne : 2 * (k : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
  have h2k : algebraMap ℚ ℂ (2 * (k : ℚ)) = 2 * (k : ℂ) := by norm_num
  have hnat : ((2 * k + 1 : ℕ) : ℂ) = 2 * (k : ℂ) + 1 := by push_cast; ring
  simp only [map_div₀, map_pow, map_ofNat, map_add, map_one]
  rw [h2k, hnat, hpow4]
  field_simp [hk_ne]
  ring

/-- Proposition 1 `(1.6)`:
$E_{2k}(1/2) = -\frac{B_{2k+1, \chi_4}}{(2k+1) 2^{2k-1}}$ for all $k \in \mathbb{N}$. -/
theorem eulerFun_two_mul_half (k : ℕ) :
    (eulerFun (2 * k) (1 / 2) : ℂ) =
      -DirichletCharacter.generalizedBernoulli dirichletChi4 (2 * k + 1) /
        (((2 * k + 1 : ℕ) : ℂ) * (2 : ℂ) ^ (2 * (k : ℤ) - 1)) := by
  rw [dirichletChi4_generalizedBernoulli_odd k]
  have hk_ne : ((2 * k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2_ne : (2 : ℂ) ^ (2 * (k : ℤ) - 1) ≠ 0 := zpow_ne_zero _ (by norm_num)
  field_simp [hk_ne, h2_ne]

private lemma complex_exp_add_one_ne_zero_of_norm_lt_pi {z : ℂ} (hz : ‖z‖ < Real.pi) :
    Complex.exp z + 1 ≠ 0 := by
  intro h0
  have hexp : Complex.exp z = Complex.exp (Real.pi * Complex.I) := by
    rw [Complex.exp_pi_mul_I]
    exact eq_neg_of_add_eq_zero_left h0
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hz_eq : z = (((2 * n + 1 : ℤ) : ℝ) : ℂ) * (Real.pi : ℂ) * Complex.I := by
    rw [hn]
    push_cast
    ring
  have hnorm : ‖z‖ = |(2 * (n : ℝ) + 1)| * Real.pi := by
    rw [hz_eq, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    push_cast
    rfl
  have hge1 : (1 : ℝ) ≤ |2 * (n : ℝ) + 1| := by
    have hZ : (1 : ℤ) ≤ |2 * n + 1| := Int.one_le_abs (by omega)
    exact_mod_cast hZ
  have hpi_le : Real.pi ≤ ‖z‖ := by
    rw [hnorm]
    nlinarith [Real.pi_pos]
  linarith

/-- Complex generating function for the Euler polynomials (Definition 2 on $|z| < \pi$):
for all $x \in \mathbb{C}$ and $z \in \mathbb{C}$ with $\|z\| < \pi$,
$\sum_{k=0}^\infty E_k(x) \frac{z^k}{k!} = \frac{2 e^{x z}}{e^z + 1}$. -/
theorem hasSum_eulerFunC_generating (x : ℂ) {z : ℂ} (hz : ‖z‖ < Real.pi) :
    HasSum (fun k : ℕ ↦ eulerFunC k x * z ^ k / (k.factorial : ℂ))
      (2 * Complex.exp (x * z) / (Complex.exp z + 1)) := by
  let f : ℂ → ℂ := fun w ↦ 2 * Complex.exp (x * w) / (Complex.exp w + 1)
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 Real.pi) := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact ((differentiableAt_const 2).mul
      ((differentiableAt_id.const_mul x).cexp)).div
      (differentiableAt_id.cexp.add (differentiableAt_const 1))
      (complex_exp_add_one_ne_zero_of_norm_lt_pi hw) |>.differentiableWithinAt
  have hball : z ∈ Metric.ball (0 : ℂ) Real.pi := by
    simpa [Metric.mem_ball, dist_zero_right] using hz
  have htaylor := Complex.hasSum_taylorSeries_on_ball hf_diff hball
  let T : PowerSeries ℂ :=
    PowerSeries.mk fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0
  let E : PowerSeries ℂ :=
    PowerSeries.mk fun k : ℕ ↦ Polynomial.aeval x ((1 / (k.factorial : ℚ)) • eulerPoly k)
  have hexp_deriv : ∀ n : ℕ, iteratedDeriv n Complex.exp = Complex.exp := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [iteratedDeriv_succ', Complex.deriv_exp, ih]
  have hprod_eq : (fun w ↦ Complex.exp w + 1) * f =ᶠ[𝓝 0] (fun w ↦ 2 * Complex.exp (x * w)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) Real.pi_pos] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    dsimp [f]
    exact mul_div_cancel₀ _ (complex_exp_add_one_ne_zero_of_norm_lt_pi hw)
  have hT_eq : (PowerSeries.exp ℂ + 1) * T = 2 * PowerSeries.rescale x (PowerSeries.exp ℂ) := by
    ext k
    have hrhs_coeff :
        PowerSeries.coeff k (2 * PowerSeries.rescale x (PowerSeries.exp ℂ)) =
          (k.factorial : ℂ)⁻¹ * (2 * x ^ k) := by
      rw [show (2 : PowerSeries ℂ) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_rescale, PowerSeries.coeff_exp, map_div₀, map_one, map_natCast]
      ring
    rw [hrhs_coeff]
    have hderiv_mul :
        iteratedDeriv k ((fun w ↦ Complex.exp w + 1) * f) 0 =
          iteratedDeriv k (fun w ↦ 2 * Complex.exp (x * w)) 0 :=
      hprod_eq.iteratedDeriv_eq k
    have hg1 : ContDiffAt ℂ k (fun w : ℂ ↦ Complex.exp w + 1) 0 := by fun_prop
    have hg2 : ContDiffAt ℂ k f 0 :=
      (hf_diff.analyticAt (Metric.ball_mem_nhds 0 Real.pi_pos)).contDiffAt
    rw [iteratedDeriv_mul hg1 hg2] at hderiv_mul
    have hrhs_deriv :
        iteratedDeriv k (fun w : ℂ ↦ 2 * Complex.exp (x * w)) 0 = 2 * x ^ k := by
      rw [iteratedDeriv_const_mul_field (2 : ℂ) (fun w ↦ Complex.exp (x * w)),
        iteratedDeriv_comp_const_mul Complex.contDiff_exp x]
      simp [hexp_deriv k]
    have hg1_deriv : ∀ j : ℕ,
        iteratedDeriv j (fun w : ℂ ↦ Complex.exp w + 1) 0 =
          if j = 0 then 2 else 1 := by
      intro j
      rcases j with _ | j
      · simp [one_add_one_eq_two]
      · rw [show (fun w : ℂ ↦ Complex.exp w + 1) = (fun w ↦ 1 + Complex.exp w) by
            funext w; ring,
          iteratedDeriv_const_add (by omega), hexp_deriv (j + 1), Complex.exp_zero]
        simp
    rw [← hrhs_deriv, ← hderiv_mul, PowerSeries.coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ k := Finset.mem_range_succ_iff.mp hj
    simp only [map_add, PowerSeries.coeff_exp, map_div₀, map_one, map_natCast,
      PowerSeries.coeff_one, PowerSeries.coeff_mk, T, hg1_deriv j]
    have hkfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hjfac : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hkjfac : ((k - j).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - j))
    have hchoose : (k.choose j : ℂ) =
        (k.factorial : ℂ) / ((j.factorial : ℂ) * ((k - j).factorial : ℂ)) := by
      rw [Nat.cast_choose ℂ hj_le]
    rw [hchoose]
    split_ifs with hj0
    · subst hj0
      simp only [Nat.factorial_zero, Nat.cast_one, div_one, tsub_zero]
      field_simp [hkfac]
      ring
    · simp only [add_zero]
      field_simp [hkfac, hjfac, hkjfac]
  have hE_eq := eulerPoly_powerSeries_mul_exp_add_one ℂ x
  have hunit : IsUnit (PowerSeries.exp ℂ + 1) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [one_add_one_eq_two]
  have hTE : T = E := by
    apply hunit.mul_left_cancel
    rw [hT_eq]
    dsimp only [E]
    rw [mul_comm (PowerSeries.exp ℂ + 1), hE_eq]
  refine htaylor.congr_fun fun k ↦ ?_
  have hc := congrArg (PowerSeries.coeff k) hTE
  dsimp only [T, E] at hc
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, Polynomial.smul_eq_C_mul, map_mul,
    Polynomial.aeval_C, map_div₀, map_one, map_natCast, one_div] at hc
  have hkfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hderiv_k : iteratedDeriv k f 0 = Polynomial.aeval x (eulerPoly k) :=
    mul_left_cancel₀ (inv_ne_zero hkfac) hc
  simp only [sub_zero, smul_eq_mul, eulerFunC_def, hderiv_k]
  ring

/-- Real generating function for the Euler polynomials (repaired Definition 2 on $|t| < \pi$):
for all $x \in \mathbb{R}$ and $t \in \mathbb{R}$ with $|t| < \pi$,
$\sum_{k=0}^\infty E_k(x) \frac{t^k}{k!} = \frac{2 e^{x t}}{e^t + 1}$. -/
theorem hasSum_eulerFun_generating (x : ℝ) {t : ℝ} (ht : |t| < Real.pi) :
    HasSum (fun k : ℕ ↦ eulerFun k x * t ^ k / (k.factorial : ℝ))
      (2 * Real.exp (x * t) / (Real.exp t + 1)) := by
  have hC := hasSum_eulerFunC_generating (x : ℂ) (z := (t : ℂ)) (by simpa using ht)
  have hres :
      2 * Complex.exp ((x : ℂ) * (t : ℂ)) / (Complex.exp (t : ℂ) + 1) =
        (((2 * Real.exp (x * t) / (Real.exp t + 1) : ℝ)) : ℂ) := by
    push_cast
    rfl
  rw [hres] at hC
  refine (Complex.reCLM.hasSum hC).congr_fun fun k ↦ ?_
  have hterm :
      eulerFunC k (x : ℂ) * (t : ℂ) ^ k / (k.factorial : ℂ) =
        (((eulerFun k x * t ^ k / (k.factorial : ℝ) : ℝ)) : ℂ) := by
    rw [← ofReal_eulerFun k x]
    push_cast
    rfl
  rw [hterm, Complex.reCLM_apply, Complex.ofReal_re]

/-- Generating function for the Euler numbers (Definition 1 on $|t| < \pi / 2$):
for all $t \in \mathbb{R}$ with $|t| < \pi / 2$,
$\sum_{k=0}^\infty E_k \frac{t^k}{k!} = \frac{2 e^t}{e^{2t} + 1}$. -/
theorem hasSum_eulerNumber_generating {t : ℝ} (ht : |t| < Real.pi / 2) :
    HasSum (fun k : ℕ ↦ (eulerNumber k : ℝ) * t ^ k / (k.factorial : ℝ))
      (2 * Real.exp t / (Real.exp (2 * t) + 1)) := by
  have h2t : |2 * t| < Real.pi := by
    rw [abs_mul, abs_of_pos two_pos]
    linarith
  have h := hasSum_eulerFun_generating (1 / 2 : ℝ) h2t
  have hrhs : 2 * Real.exp ((1 / 2 : ℝ) * (2 * t)) / (Real.exp (2 * t) + 1) =
      2 * Real.exp t / (Real.exp (2 * t) + 1) := by
    rw [show (1 / 2 : ℝ) * (2 * t) = t by ring]
  rw [hrhs] at h
  refine h.congr_fun fun k ↦ ?_
  rw [eulerNumber_eq k, mul_pow]
  ring

end Papers.arxiv_2309_13134
