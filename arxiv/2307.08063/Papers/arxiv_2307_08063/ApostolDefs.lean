module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Óscar Ciaurri, Luis M. Navas, Francisco J.
   Ruiz, Juan L. Varona, "The computation of $\zeta(2k)$, $\beta(2k+1)$ and beyond by using
   telescoping series", arXiv:2307.08063, https://arxiv.org/abs/2307.08063, DOI:
   https://doi.org/10.1007/978-3-031-69646-6_3. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.ApostolGenerating
public import PaperLib.NumberTheory.BernoulliPolynomial.ApostolPolynomial
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Apostol–Bernoulli and Apostol–Euler Polynomials, Fourier Integrals, and Oscillatory Decay

This module formalizes Section 5, Proposition 6.2, and the oscillatory integral decay tools for
`arXiv:2307.08063v1` ("The computation of $\zeta(2k)$, $\beta(2k+1)$ and beyond by using
telescoping series" by Ó. Ciaurri, L. M. Navas, F. J. Ruiz, and J. L. Varona) on the canonical
`PaperLib` Apostol polynomial carriers (`Polynomial.apostolBernoulli`,
`Polynomial.apostolEuler`, `apostolBernoulliGenKernel`, `apostolEulerGenKernel`) under standard
Lean axioms:

## Main declarations

* **Generating functions and $\lambda = -1$ pole**: `exists_pos_hasSum_apostolBernoulli_gen`,
  `hasSum_apostolBernoulli_gen`, `exists_pos_hasSum_apostolEuler_gen`, `hasSum_apostolEuler_gen`,
  `apostolEuler_denom_neg_one_zero`, `tendsto_mul_apostolEulerGenKernel_neg_one_zero`.
* **Specializations at $\lambda = 1$ and cross-family reduction**:
  `apostolBernoulli_one_eq_bernoulli`, `eval_apostolBernoulli_one_ofReal`,
  `apostolEuler_one_eq_euler`, `eval_apostolEuler_one_ofReal`,
  `apostolEuler_eq_neg_two_div_apostolBernoulli`,
  `eval_apostolEuler_eq_neg_two_div_apostolBernoulli`.
* **Degrees, Appell derivatives, endpoint identities, and low-degree formulas**:
  `degree_apostolEuler`, `natDegree_apostolEuler`, `degree_apostolBernoulli_of_ne`,
  `natDegree_apostolBernoulli_of_ne`, `eval_apostolEuler_zero_deg`, `eval_apostolEuler_one_deg`,
  `eval_apostolEuler_neg_one_deg`, `half_one_sub_sq_mul_eval_apostolEuler_neg_one`,
  `hasDerivAt_eval_apostolEuler`, `mul_apostolEulerGenKernel_one_add_zero`,
  `mul_eval_one_add_eval_zero_apostolEuler`.
* **Weighted Fourier-type integrals**: `integral_exp_apostolEuler_eq`,
  `apostolEulerFourierIntegral`, `prop_FC_AE`, `integral_exp_apostolBernoulli_eq`, `prop_FC_AB`.
* **Complex $C^1$ Riemann–Lebesgue lemma on $[0, 1]$**: `norm_integral_complex_mul_exp_le`,
  `tendsto_integral_complex_mul_exp_cocompact`, `tendsto_integral_complex_mul_exp_atTop`,
  `tendsto_integral_complex_mul_exp_atBot`.

## Source correspondence (`main.tex`, `arXiv:2307.08063v1`)

* Section 5 (`\label{sec:ABAEsin}`): `\label{eq:GF-AE}` (`hasSum_apostolEuler_gen`),
  `\label{eq:relAB-AE}` (`apostolEuler_eq_neg_two_div_apostolBernoulli`), degree and Appell
  derivative properties (`natDegree_apostolEuler`, `natDegree_apostolBernoulli_of_ne`,
  `hasDerivAt_eval_apostolEuler`).
* Section 6 (`\label{sec:mualt}`): `\label{prop:FC-AE}`, `\label{eq:FC-AE}` (`prop_FC_AE`,
  `integral_exp_apostolEuler_eq`), and `[NRV, Proposition 1]` (`prop_FC_AB`).
-/

@[expose] public section

namespace Papers.arxiv_2307_08063

open Complex Filter Finset MeasureTheory Polynomial Set
open scoped Topology Interval

/-! ### Exponential Generating Series and the Pole at $\lambda = -1$ -/

/-- Every complex parameter $\lambda \in \mathbb{C}$ admits a radius $R > 0$ such that on the
punctured disk $0 < \lVert z \rVert < R$, the Apostol–Bernoulli exponential generating series
converges to $\frac{z e^{x z}}{\lambda e^z - 1}$. -/
theorem exists_pos_hasSum_apostolBernoulli_gen (lam : ℂ) :
    ∃ R > (0 : ℝ), ∀ (x z : ℂ), ‖z‖ < R → z ≠ 0 →
      HasSum
        (fun k : ℕ ↦ (Polynomial.apostolBernoulli lam k).eval x * z ^ k / (k.factorial : ℂ))
        (z * Complex.exp (x * z) / (lam * Complex.exp z - 1)) := by
  rcases exists_pos_hasSum_apostolBernoulli lam with ⟨R, hR0, hR⟩
  refine ⟨R, hR0, fun x z hz hz0 ↦ ?_⟩
  have hsum := hR x z hz
  rwa [apostolBernoulliGenKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h.2 hz0] at hsum

/-- On any open disk $\lVert z \rVert < R$ around $0$ free of zeros of $\lambda e^w - 1$
($\lambda \ne 1$), the Apostol–Bernoulli exponential generating series converges to
$\frac{z e^{x z}}{\lambda e^z - 1}$. -/
theorem hasSum_apostolBernoulli_gen {lam : ℂ} (hlam : lam ≠ 1) (x : ℂ) {R : ℝ} (hR0 : 0 < R)
    (hR : ∀ w : ℂ, ‖w‖ < R → lam * Complex.exp w - 1 ≠ 0) {z : ℂ} (hz : ‖z‖ < R) :
    HasSum
      (fun k : ℕ ↦ (Polynomial.apostolBernoulli lam k).eval x * z ^ k / (k.factorial : ℂ))
      (z * Complex.exp (x * z) / (lam * Complex.exp z - 1)) := by
  have hsum := hasSum_apostolBernoulli_of_ne_one hlam x hR0 hR hz
  rwa [apostolBernoulliGenKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hlam] at hsum

/-- Every complex parameter $\lambda \ne -1$ admits a radius $R > 0$ such that on the open disk
$\lVert z \rVert < R$, the Apostol–Euler exponential generating series converges to
$\frac{2 e^{x z}}{\lambda e^z + 1}$. -/
theorem exists_pos_hasSum_apostolEuler_gen {lam : ℂ} (hlam : lam ≠ -1) :
    ∃ R > (0 : ℝ), ∀ (x z : ℂ), ‖z‖ < R →
      HasSum
        (fun k : ℕ ↦ (Polynomial.apostolEuler lam k).eval x * z ^ k / (k.factorial : ℂ))
        (2 * Complex.exp (x * z) / (lam * Complex.exp z + 1)) := by
  rcases exists_pos_hasSum_apostolEuler hlam with ⟨R, hR0, hR⟩
  refine ⟨R, hR0, fun x z hz ↦ ?_⟩
  simpa [apostolEulerGenKernel_def] using hR x z hz

/-- On any open disk $\lVert z \rVert < R$ around $0$ free of zeros of $\lambda e^w + 1$
($\lambda \ne -1$), the Apostol–Euler exponential generating series converges to
$\frac{2 e^{x z}}{\lambda e^z + 1}$. -/
theorem hasSum_apostolEuler_gen {lam : ℂ} (hlam : lam ≠ -1) (x : ℂ) {R : ℝ} (hR0 : 0 < R)
    (hR : ∀ w : ℂ, ‖w‖ < R → lam * Complex.exp w + 1 ≠ 0) {z : ℂ} (hz : ‖z‖ < R) :
    HasSum
      (fun k : ℕ ↦ (Polynomial.apostolEuler lam k).eval x * z ^ k / (k.factorial : ℂ))
      (2 * Complex.exp (x * z) / (lam * Complex.exp z + 1)) := by
  simpa [apostolEulerGenKernel_def] using
    hasSum_apostolEuler_of_forall_ne_zero hlam x hR0 hR hz

/-- At $\lambda = -1$ and $z = 0$, the denominator $\lambda e^z + 1$ of the Apostol–Euler
generating kernel vanishes. -/
theorem apostolEuler_denom_neg_one_zero : (-1 : ℂ) * Complex.exp 0 + 1 = 0 := by
  simp

/-- At $\lambda = -1$, the Apostol–Euler generating kernel $\frac{2 e^{x z}}{-e^z + 1}$ has a
simple pole at $z = 0$ with residue $-2$ for every $x \in \mathbb{C}$. -/
theorem tendsto_mul_apostolEulerGenKernel_neg_one_zero (x : ℂ) :
    Tendsto (fun z : ℂ ↦ z * apostolEulerGenKernel (-1) x z) (𝓝[≠] 0) (𝓝 (-2)) := by
  have hexp : HasDerivAt Complex.exp 1 0 := by simpa using Complex.hasDerivAt_exp 0
  have hslope : Tendsto (fun z : ℂ ↦ (Complex.exp z - 1) / z) (𝓝[≠] 0) (𝓝 1) := by
    simpa [div_eq_inv_mul, Complex.exp_zero] using hexp.tendsto_slope_zero
  have hinv : Tendsto (fun z : ℂ ↦ ((Complex.exp z - 1) / z)⁻¹) (𝓝[≠] 0) (𝓝 1⁻¹) :=
    hslope.inv₀ one_ne_zero
  have hnum : Tendsto (fun z : ℂ ↦ -(2 * Complex.exp (x * z))) (𝓝[≠] 0) (𝓝 (-2)) := by
    have hc : Continuous (fun z : ℂ ↦ -(2 * Complex.exp (x * z))) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hprod := hnum.mul hinv
  rw [inv_one, mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [Set.mem_compl_singleton_iff] at hz
  rw [apostolEulerGenKernel_def]
  have hsub : (-1 : ℂ) * Complex.exp z + 1 = -(Complex.exp z - 1) := by ring
  rw [hsub]
  field_simp [hz]

/-! ### Specializations at $\lambda = 1$ -/

/-- At $\lambda = 1$, the complex Apostol–Bernoulli polynomial coincides with the classical
Bernoulli polynomial mapped from $\mathbb{Q}[X]$ to $\mathbb{C}[X]$. -/
theorem apostolBernoulli_one_eq_bernoulli (k : ℕ) :
    Polynomial.apostolBernoulli (1 : ℂ) k = (Polynomial.bernoulli k).map (algebraMap ℚ ℂ) :=
  Polynomial.apostolBernoulli_one k

/-- Evaluating the complex Apostol–Bernoulli polynomial at $\lambda = 1$ and $x \in \mathbb{R}$
recovers `bernoulliFun k x`. -/
theorem eval_apostolBernoulli_one_ofReal (k : ℕ) (x : ℝ) :
    (Polynomial.apostolBernoulli (1 : ℂ) k).eval (x : ℂ) = (bernoulliFun k x : ℂ) := by
  rw [← Complex.ofReal_one, ← ofReal_apostolBernoulliFun k x 1, apostolBernoulliFun_one]

/-- At $\lambda = 1$, the complex Apostol–Euler polynomial coincides with the classical Euler
polynomial mapped from $\mathbb{Q}[X]$ to $\mathbb{C}[X]$. -/
theorem apostolEuler_one_eq_euler (k : ℕ) :
    Polynomial.apostolEuler (1 : ℂ) k = (Polynomial.euler k).map (algebraMap ℚ ℂ) :=
  Polynomial.apostolEuler_one k

/-- Evaluating the complex Apostol–Euler polynomial at $\lambda = 1$ and $x \in \mathbb{R}$
recovers `eulerFun k x`. -/
theorem eval_apostolEuler_one_ofReal (k : ℕ) (x : ℝ) :
    (Polynomial.apostolEuler (1 : ℂ) k).eval (x : ℂ) = (eulerFun k x : ℂ) := by
  have h1 : (1 : ℝ) ≠ -1 := by norm_num
  rw [← Complex.ofReal_one, ← ofReal_apostolEulerFun k x h1, apostolEulerFun_one]

/-! ### Reduction Between Apostol–Euler and Apostol–Bernoulli Polynomials -/

/-- Pointwise evaluation form of the identity
$\mathcal{E}_k(x; \lambda) = -\frac{2}{k + 1} \mathcal{B}_{k + 1}(x; -\lambda)$ over any
characteristic-zero field $K$ for $\lambda \ne -1$. -/
theorem eval_apostolEuler_eq_neg_two_div_apostolBernoulli {K : Type*} [Field K] [CharZero K]
    {lam : K} (hlam : lam ≠ -1) (k : ℕ) (x : K) :
    (Polynomial.apostolEuler lam k).eval x =
      -(2 / ((k : K) + 1)) * (Polynomial.apostolBernoulli (-lam) (k + 1)).eval x := by
  have hneg : -lam ≠ 1 := fun h ↦ hlam (neg_eq_iff_eq_neg.mp h)
  let G : PowerSeries K := PowerSeries.apostolBernoulliPoly (-lam) x
  let H : PowerSeries K := PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) G
  have hXH : PowerSeries.X * H = G := by
    ext n
    cases n with
    | zero =>
      simp [G, PowerSeries.coeff_apostolBernoulliPoly, Polynomial.apostolBernoulli_zero, hneg]
    | succ m =>
      simp [H, PowerSeries.coeff_succ_X_mul]
  have hmulB := PowerSeries.mul_apostolBernoulliPoly (-lam) x
  change (PowerSeries.C (-lam) * PowerSeries.exp K - 1) * G =
    PowerSeries.X * PowerSeries.rescale x (PowerSeries.exp K) at hmulB
  have hC : PowerSeries.C (-lam) * PowerSeries.exp K - 1 =
      -(PowerSeries.C lam * PowerSeries.exp K + 1) := by
    rw [map_neg]
    ring
  rw [hC, ← hXH] at hmulB
  have hXeq :
      PowerSeries.X *
          ((PowerSeries.C lam * PowerSeries.exp K + 1) * (-(PowerSeries.C (2 : K) * H))) =
        PowerSeries.X * ((2 : PowerSeries K) * PowerSeries.rescale x (PowerSeries.exp K)) := by
    calc
      PowerSeries.X *
          ((PowerSeries.C lam * PowerSeries.exp K + 1) * (-(PowerSeries.C (2 : K) * H))) =
          PowerSeries.C (2 : K) *
            (-(PowerSeries.C lam * PowerSeries.exp K + 1) * (PowerSeries.X * H)) := by ring
      _ = PowerSeries.C (2 : K) *
            (PowerSeries.X * PowerSeries.rescale x (PowerSeries.exp K)) := by rw [hmulB]
      _ = PowerSeries.X *
            ((2 : PowerSeries K) * PowerSeries.rescale x (PowerSeries.exp K)) := by
          rw [map_ofNat]
          ring
  have hcancel :
      (PowerSeries.C lam * PowerSeries.exp K + 1) * (-(PowerSeries.C (2 : K) * H)) =
        (2 : PowerSeries K) * PowerSeries.rescale x (PowerSeries.exp K) := by
    ext n
    have hn := congr_arg (PowerSeries.coeff (n + 1)) hXeq
    simpa [PowerSeries.coeff_succ_X_mul] using hn
  have hEuler := PowerSeries.eq_apostolEulerPoly_of_mul_eq hlam hcancel
  have hc := congr_arg (PowerSeries.coeff k) hEuler.symm
  rw [PowerSeries.coeff_apostolEulerPoly, map_neg, PowerSeries.coeff_C_mul] at hc
  dsimp only [H, G] at hc
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_apostolBernoulliPoly] at hc
  have hkfac : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : ((k : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hc
  field_simp [hkfac, hk1] at hc ⊢
  linear_combination hc

/-- Polynomial identity
$\mathcal{E}_k(X; \lambda) = -\frac{2}{k + 1} \mathcal{B}_{k + 1}(X; -\lambda)$ over any
characteristic-zero field $K$ for $\lambda \ne -1$. -/
theorem apostolEuler_eq_neg_two_div_apostolBernoulli {K : Type*} [Field K] [CharZero K]
    {lam : K} (hlam : lam ≠ -1) (k : ℕ) :
    Polynomial.apostolEuler lam k =
      Polynomial.C (-(2 : K) / ((k : K) + 1)) * Polynomial.apostolBernoulli (-lam) (k + 1) := by
  apply Polynomial.funext
  intro x
  rw [Polynomial.eval_mul, Polynomial.eval_C,
    eval_apostolEuler_eq_neg_two_div_apostolBernoulli hlam k x, neg_div]

/-! ### Degrees, Derivatives, Endpoint Identities, and Low-Index Formulas -/

/-- For $\lambda \ne -1$ over a characteristic-zero field $K$, the $k$-th Apostol–Euler
polynomial has exact polynomial `degree` equal to $k$. -/
theorem degree_apostolEuler {K : Type*} [Field K] [CharZero K] {lam : K} (hlam : lam ≠ -1)
    (k : ℕ) :
    (Polynomial.apostolEuler lam k).degree = (k : WithBot ℕ) := by
  have hle : (Polynomial.apostolEuler lam k).degree ≤ (k : WithBot ℕ) := by
    rw [Polynomial.apostolEuler_def]
    refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun j _ ↦ ?_)
    exact Polynomial.degree_monomial_le (k - j) _ |>.trans (WithBot.coe_le_coe.mpr (Nat.sub_le k j))
  have hcoeff : (Polynomial.apostolEuler lam k).coeff k ≠ 0 := by
    rw [Polynomial.apostolEuler_def, ← Polynomial.lcoeff_apply (R := K), map_sum]
    have hsum :
        (∑ j ∈ range (k + 1),
            Polynomial.lcoeff K k
              (Polynomial.monomial (k - j) ((k.choose j : K) * apostolEulerNumber lam j))) =
          (k.choose 0 : K) * apostolEulerNumber lam 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j hj hj0
        have hlt : k - j < k := Nat.sub_lt_self (Nat.pos_of_ne_zero hj0)
          (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
        simp [hlt.ne]
      · simp
    rw [hsum, Nat.choose_zero_right, Nat.cast_one, one_mul, apostolEulerNumber_zero hlam]
    have hadd : lam + 1 ≠ 0 := fun h ↦ hlam (eq_neg_of_add_eq_zero_left h)
    exact div_ne_zero two_ne_zero hadd
  exact le_antisymm hle (Polynomial.le_degree_of_ne_zero hcoeff)

/-- For $\lambda \ne -1$ over a characteristic-zero field $K$, the $k$-th Apostol–Euler
polynomial has `natDegree` equal to $k$. -/
theorem natDegree_apostolEuler {K : Type*} [Field K] [CharZero K] {lam : K} (hlam : lam ≠ -1)
    (k : ℕ) :
    (Polynomial.apostolEuler lam k).natDegree = k :=
  Polynomial.natDegree_eq_of_degree_eq_some (degree_apostolEuler hlam k)

/-- For $\lambda \ne 1$ and $1 \le k$ over a characteristic-zero field $K$, the $k$-th
Apostol–Bernoulli polynomial has exact polynomial `degree` equal to $k - 1$. -/
theorem degree_apostolBernoulli_of_ne {K : Type*} [Field K] [CharZero K] {lam : K}
    (hlam : lam ≠ 1) {k : ℕ} (hk : 1 ≤ k) :
    (Polynomial.apostolBernoulli lam k).degree = ((k - 1 : ℕ) : WithBot ℕ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hneg : -lam ≠ -1 := fun h ↦ hlam (neg_inj.mp h)
  have hrel := apostolEuler_eq_neg_two_div_apostolBernoulli hneg m
  rw [neg_neg] at hrel
  have hc0 : -(2 : K) / ((m : K) + 1) ≠ 0 := by
    have hm1 : ((m : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    exact div_ne_zero (neg_ne_zero.mpr two_ne_zero) hm1
  have hdeg := congr_arg Polynomial.degree hrel
  rw [degree_apostolEuler hneg m, Polynomial.degree_C_mul hc0] at hdeg
  simpa using hdeg.symm

/-- For $\lambda \ne 1$ and $1 \le k$ over a characteristic-zero field $K$, the $k$-th
Apostol–Bernoulli polynomial has `natDegree` equal to $k - 1$. -/
theorem natDegree_apostolBernoulli_of_ne {K : Type*} [Field K] [CharZero K] {lam : K}
    (hlam : lam ≠ 1) {k : ℕ} (hk : 1 ≤ k) :
    (Polynomial.apostolBernoulli lam k).natDegree = k - 1 :=
  Polynomial.natDegree_eq_of_degree_eq_some (degree_apostolBernoulli_of_ne hlam hk)

/-- Explicit formula $\mathcal{E}_0(x; \lambda) = \frac{2}{1 + \lambda}$ for the $0$-th
Apostol–Euler polynomial ($\lambda \ne -1$). -/
theorem eval_apostolEuler_zero_deg {lam : ℂ} (hlam : lam ≠ -1) (x : ℂ) :
    (Polynomial.apostolEuler lam 0).eval x = 2 / (1 + lam) := by
  rw [Polynomial.apostolEuler_zero hlam, Polynomial.eval_C, add_comm]

/-- Generating-kernel boundary relation $\lambda g(1, \lambda, z) + g(0, \lambda, z) = 2$ whenever
$\lambda e^z + 1 \ne 0$. -/
theorem mul_apostolEulerGenKernel_one_add_zero {lam z : ℂ} (hz : lam * Complex.exp z + 1 ≠ 0) :
    lam * apostolEulerGenKernel lam 1 z + apostolEulerGenKernel lam 0 z = 2 := by
  rw [apostolEulerGenKernel_def, apostolEulerGenKernel_def, one_mul, zero_mul, Complex.exp_zero,
    mul_one]
  field_simp [hz]

/-- Endpoint identity $\lambda \mathcal{E}_k(1; \lambda) + \mathcal{E}_k(0; \lambda) = 0$ for
$\lambda \ne -1$ and $1 \le k$. -/
theorem mul_eval_one_add_eval_zero_apostolEuler {lam : ℂ} (hlam : lam ≠ -1) {k : ℕ}
    (hk : 1 ≤ k) :
    lam * (Polynomial.apostolEuler lam k).eval 1 + (Polynomial.apostolEuler lam k).eval 0 = 0 := by
  have h := Polynomial.eval_apostolEuler_add_one_add hlam k 0
  rw [zero_add, zero_pow (Nat.one_le_iff_ne_zero.mp hk), mul_zero] at h
  exact h

/-- Explicit formula $\mathcal{E}_1(x; \lambda) = \frac{2 x}{1 + \lambda} -
\frac{2 \lambda}{(1 + \lambda)^2}$ for the first Apostol–Euler polynomial ($\lambda \ne -1$). -/
theorem eval_apostolEuler_one_deg {lam : ℂ} (hlam : lam ≠ -1) (x : ℂ) :
    (Polynomial.apostolEuler lam 1).eval x =
      2 * x / (1 + lam) - 2 * lam / (1 + lam) ^ 2 := by
  have h1add : 1 + lam ≠ 0 := fun h ↦ hlam (by linear_combination h)
  have hlin : (Polynomial.apostolEuler lam 1).eval x =
      2 / (1 + lam) * x + (Polynomial.apostolEuler lam 1).eval 0 := by
    have hadd := Polynomial.apostolEuler_add lam 1 0 x
    rw [zero_add, Finset.sum_range_succ, Finset.sum_range_one] at hadd
    simpa [eval_apostolEuler_zero_deg hlam 0] using hadd
  have hlin1 : (Polynomial.apostolEuler lam 1).eval 1 =
      2 / (1 + lam) + (Polynomial.apostolEuler lam 1).eval 0 := by
    have h1 := Polynomial.apostolEuler_add lam 1 0 1
    rw [zero_add, Finset.sum_range_succ, Finset.sum_range_one] at h1
    simpa [eval_apostolEuler_zero_deg hlam 0] using h1
  have hend := mul_eval_one_add_eval_zero_apostolEuler hlam (le_rfl : 1 ≤ 1)
  rw [hlin1] at hend
  rw [hlin]
  field_simp [h1add] at hend ⊢
  linear_combination hend

/-- Negated-parameter endpoint relation $\mathcal{E}_k(0; -\lambda) =
\lambda \mathcal{E}_k(1; -\lambda)$ for $\lambda \ne 1$ and $1 \le k$. -/
theorem eval_zero_apostolEuler_neg_eq_mul_eval_one {lam : ℂ} (hlam : lam ≠ 1) {k : ℕ}
    (hk : 1 ≤ k) :
    (Polynomial.apostolEuler (-lam) k).eval 0 =
      lam * (Polynomial.apostolEuler (-lam) k).eval 1 := by
  have hneg : -lam ≠ -1 := fun h ↦ hlam (neg_inj.mp h)
  have hend := mul_eval_one_add_eval_zero_apostolEuler hneg hk
  linear_combination hend

/-- Negated-parameter degree-one formula
$\mathcal{E}_1(x; -\lambda) = \frac{2\lambda}{(1 - \lambda)^2} + \frac{2 x}{1 - \lambda}$ for
$\lambda \ne 1$. -/
theorem eval_apostolEuler_neg_one_deg {lam : ℂ} (hlam : lam ≠ 1) (x : ℂ) :
    (Polynomial.apostolEuler (-lam) 1).eval x =
      2 * lam / (1 - lam) ^ 2 + 2 * x / (1 - lam) := by
  have hneg : -lam ≠ -1 := fun h ↦ hlam (neg_inj.mp h)
  have h := eval_apostolEuler_one_deg hneg x
  have hsub : 1 + -lam = 1 - lam := by ring
  rw [hsub] at h
  have h1sub : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam.symm
  rw [h]
  field_simp [h1sub]
  ring

/-- Normalized linear combination identity
$\frac{(1 - \lambda)^2}{2} \mathcal{E}_1(x; -\lambda) = \lambda + (1 - \lambda) x$ for
$\lambda \ne 1$. -/
theorem half_one_sub_sq_mul_eval_apostolEuler_neg_one {lam : ℂ} (hlam : lam ≠ 1) (x : ℂ) :
    ((1 - lam) ^ 2 / 2) * (Polynomial.apostolEuler (-lam) 1).eval x =
      lam + (1 - lam) * x := by
  have h1sub : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam.symm
  rw [eval_apostolEuler_neg_one_deg hlam x]
  field_simp [h1sub]

/-- Complex Appell derivative formula
$\frac{d}{dz} \mathcal{E}_k(z; \lambda) = k \mathcal{E}_{k - 1}(z; \lambda)$ for $1 \le k$. -/
theorem hasDerivAt_complex_eval_apostolEuler (lam : ℂ) {k : ℕ} (hk : 1 ≤ k) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ (Polynomial.apostolEuler lam k).eval w)
      ((k : ℂ) * (Polynomial.apostolEuler lam (k - 1)).eval z) z := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hd := (Polynomial.apostolEuler lam (m + 1)).hasDerivAt z
  rw [Polynomial.derivative_apostolEuler_add_one, Polynomial.eval_mul, Polynomial.eval_natCast]
    at hd
  simpa using hd

/-- Real-variable Appell derivative formula
$\frac{d}{dx} \mathcal{E}_k(x; \lambda) = k \mathcal{E}_{k - 1}(x; \lambda)$ for $1 \le k$ and
$x \in \mathbb{R}$. -/
theorem hasDerivAt_eval_apostolEuler (lam : ℂ) {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (Polynomial.apostolEuler lam k).eval (t : ℂ))
      ((k : ℂ) * (Polynomial.apostolEuler lam (k - 1)).eval (x : ℂ)) x :=
  (hasDerivAt_complex_eval_apostolEuler lam hk (x : ℂ)).comp_ofReal

/-! ### Weighted Fourier-Type Integrals of Apostol–Euler and Apostol–Bernoulli Polynomials -/

private lemma hasDerivAt_exp_const_mul_ofReal (c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)))
      (c * Complex.exp (c * (x : ℂ))) x := by
  have hc : HasDerivAt (fun w : ℂ ↦ Complex.exp (c * w))
      (Complex.exp (c * (x : ℂ)) * (c * 1)) (x : ℂ) :=
    (Complex.hasDerivAt_exp (c * (x : ℂ))).comp (x : ℂ) ((hasDerivAt_id' (x : ℂ)).const_mul c)
  simpa [mul_comm] using hc.comp_ofReal

/-- General exponential-branch evaluation of the weighted odd-harmonic integral of
$\mathcal{E}_k(x; \lambda)$ on $[0, 1]$: whenever $e^L = \lambda$ and $\lambda \ne -1$, the
denominator $(2m + 1)\pi i - L$ is nonzero and
$\int_0^1 e^{L x} \mathcal{E}_k(x; \lambda) e^{-(2m + 1)\pi i x}\,dx =
\frac{2 \cdot k!}{((2m + 1)\pi i - L)^{k + 1}}$. -/
theorem integral_exp_apostolEuler_eq {lam L : ℂ} (hL : Complex.exp L = lam) (hlam : lam ≠ -1)
    (k : ℕ) (m : ℤ) :
    ((2 * (m : ℂ) + 1) * Real.pi * Complex.I - L ≠ 0) ∧
      (∫ x in (0 : ℝ)..1,
          Complex.exp (L * (x : ℂ)) * (Polynomial.apostolEuler lam k).eval (x : ℂ) *
            Complex.exp (-(2 * (m : ℂ) + 1) * Real.pi * Complex.I * (x : ℂ))) =
        2 * (k.factorial : ℂ) / (((2 * (m : ℂ) + 1) * Real.pi * Complex.I - L) ^ (k + 1)) := by
  let α : ℂ := (2 * (m : ℂ) + 1) * Real.pi * Complex.I - L
  have hodd_exp : Complex.exp ((2 * (m : ℂ) + 1) * Real.pi * Complex.I) = -1 := by
    have h0 : Complex.exp ((2 * (m : ℂ) + 1) * Real.pi * Complex.I) + 1 = 0 :=
      (Complex.exp_add_one_eq_zero_iff _).mpr ⟨m, rfl⟩
    exact eq_neg_of_add_eq_zero_left h0
  have hα : α ≠ 0 := by
    intro h0
    have hLeq : L = (2 * (m : ℂ) + 1) * Real.pi * Complex.I := (sub_eq_zero.mp h0).symm
    rw [hLeq, hodd_exp] at hL
    exact hlam hL.symm
  refine ⟨hα, ?_⟩
  have hexp1 : Complex.exp (-α * (1 : ℂ)) = -lam := by
    have harg : -α * (1 : ℂ) = L - (2 * (m : ℂ) + 1) * Real.pi * Complex.I := by
      dsimp [α]; ring
    rw [harg, Complex.exp_sub, hL, hodd_exp, div_neg, div_one]
  have hrewrite : ∀ j : ℕ,
      (∫ x in (0 : ℝ)..1,
          Complex.exp (L * (x : ℂ)) * (Polynomial.apostolEuler lam j).eval (x : ℂ) *
            Complex.exp (-(2 * (m : ℂ) + 1) * Real.pi * Complex.I * (x : ℂ))) =
        ∫ x in (0 : ℝ)..1,
          (Polynomial.apostolEuler lam j).eval (x : ℂ) * Complex.exp (-α * (x : ℂ)) := by
    intro j
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have harg : L * (x : ℂ) + (-(2 * (m : ℂ) + 1) * Real.pi * Complex.I * (x : ℂ)) =
        -α * (x : ℂ) := by dsimp [α]; ring
    calc
      Complex.exp (L * (x : ℂ)) * (Polynomial.apostolEuler lam j).eval (x : ℂ) *
          Complex.exp (-(2 * (m : ℂ) + 1) * Real.pi * Complex.I * (x : ℂ)) =
          (Polynomial.apostolEuler lam j).eval (x : ℂ) *
            (Complex.exp (L * (x : ℂ)) *
              Complex.exp (-(2 * (m : ℂ) + 1) * Real.pi * Complex.I * (x : ℂ))) := by ring
      _ = (Polynomial.apostolEuler lam j).eval (x : ℂ) * Complex.exp (-α * (x : ℂ)) := by
          rw [← Complex.exp_add, harg]
  rw [hrewrite k]
  change (∫ x in (0 : ℝ)..1,
      (Polynomial.apostolEuler lam k).eval (x : ℂ) * Complex.exp (-α * (x : ℂ))) =
    2 * (k.factorial : ℂ) / (α ^ (k + 1))
  let v : ℝ → ℂ := fun x ↦ -Complex.exp (-α * (x : ℂ)) / α
  let v' : ℝ → ℂ := fun x ↦ Complex.exp (-α * (x : ℂ))
  have hv : ∀ x : ℝ, HasDerivAt v (v' x) x := by
    intro x
    have hd := (hasDerivAt_exp_const_mul_ofReal (-α) x).neg.div_const α
    refine hd.congr_deriv ?_
    dsimp [v']
    field_simp [hα]
  have hv_int : IntervalIntegrable v' volume (0 : ℝ) 1 :=
    (by fun_prop : Continuous v').intervalIntegrable 0 1
  induction k with
  | zero =>
    have h1add : 1 + lam ≠ 0 := fun h ↦ hlam (by linear_combination h)
    have hcongr :
        (∫ x in (0 : ℝ)..1,
            (Polynomial.apostolEuler lam 0).eval (x : ℂ) * v' x) =
          (2 / (1 + lam)) * ∫ x in (0 : ℝ)..1, v' x := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by
        rw [eval_apostolEuler_zero_deg hlam (x : ℂ)]
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hv x) hv_int]
    dsimp [v]
    rw [mul_zero, Complex.exp_zero, hexp1]
    simp only [Nat.cast_one, mul_one, pow_one]
    field_simp [hα, h1add]
    ring
  | succ j ih =>
    let u : ℝ → ℂ := fun x ↦ (Polynomial.apostolEuler lam (j + 1)).eval (x : ℂ)
    let u' : ℝ → ℂ := fun x ↦ ((j + 1 : ℕ) : ℂ) * (Polynomial.apostolEuler lam j).eval (x : ℂ)
    have hu : ∀ x ∈ [[(0 : ℝ), 1]], HasDerivAt u (u' x) x :=
      fun x _ ↦ hasDerivAt_eval_apostolEuler lam (Nat.succ_pos j) x
    have hu_int : IntervalIntegrable u' volume (0 : ℝ) 1 := by
      have hcont : Continuous u' :=
        continuous_const.mul ((Polynomial.apostolEuler lam j).continuous.comp continuous_ofReal)
      exact hcont.intervalIntegrable 0 1
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hu (fun x _ ↦ hv x) hu_int hv_int]
    have hbound : u 1 * v 1 - u 0 * v 0 =
        (lam * (Polynomial.apostolEuler lam (j + 1)).eval 1 +
          (Polynomial.apostolEuler lam (j + 1)).eval 0) / α := by
      dsimp [u, v]
      rw [mul_zero, Complex.exp_zero, hexp1]
      field_simp [hα]
      ring
    rw [hbound, mul_eval_one_add_eval_zero_apostolEuler hlam (Nat.succ_pos j), zero_div, zero_sub]
    have hint :
        (∫ x in (0 : ℝ)..1, u' x * v x) =
          -(((j + 1 : ℕ) : ℂ) / α) *
            ∫ x in (0 : ℝ)..1,
              (Polynomial.apostolEuler lam j).eval (x : ℂ) * v' x := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      dsimp [u', v, v']
      field_simp [hα]
    rw [hint, ih, Nat.factorial_succ, Nat.cast_mul]
    field_simp [hα]
    ring

/-- The weighted odd-harmonic Fourier-type integral
$\mathcal{I}_{k, m}(\lambda) = \int_0^1 \lambda^x \mathcal{E}_k(x; \lambda)
e^{-(2m + 1)\pi i x}\,dx$. -/
noncomputable def apostolEulerFourierIntegral (lam : ℂ) (k : ℕ) (m : ℤ) : ℂ :=
  ∫ x in (0 : ℝ)..1,
    lam ^ (x : ℂ) * (Polynomial.apostolEuler lam k).eval (x : ℂ) *
      Complex.exp (-(2 * (m : ℂ) + 1) * Real.pi * Complex.I * (x : ℂ))

/-- Unapplied definitional equation for `apostolEulerFourierIntegral`. -/
theorem apostolEulerFourierIntegral_def :
    apostolEulerFourierIntegral = fun (lam : ℂ) (k : ℕ) (m : ℤ) ↦
      ∫ x in (0 : ℝ)..1,
        lam ^ (x : ℂ) * (Polynomial.apostolEuler lam k).eval (x : ℂ) *
          Complex.exp (-(2 * (m : ℂ) + 1) * Real.pi * Complex.I * (x : ℂ)) :=
  rfl

/-- Evaluation formula for `apostolEulerFourierIntegral`. -/
@[simp]
theorem apostolEulerFourierIntegral_apply (lam : ℂ) (k : ℕ) (m : ℤ) :
    apostolEulerFourierIntegral lam k m =
      ∫ x in (0 : ℝ)..1,
        lam ^ (x : ℂ) * (Polynomial.apostolEuler lam k).eval (x : ℂ) *
          Complex.exp (-(2 * (m : ℂ) + 1) * Real.pi * Complex.I * (x : ℂ)) :=
  rfl

/-- For $\lambda \in \mathbb{C} \setminus \{0, -1\}$ and $m \in \mathbb{Z}$, the denominator
$(2m + 1)\pi i - \log \lambda$ is nonzero. -/
theorem odd_pi_I_sub_log_ne_zero {lam : ℂ} (hlam0 : lam ≠ 0) (hlam1 : lam ≠ -1) (m : ℤ) :
    (2 * (m : ℂ) + 1) * Real.pi * Complex.I - Complex.log lam ≠ 0 :=
  (integral_exp_apostolEuler_eq (Complex.exp_log hlam0) hlam1 0 m).1

/-- Closed-form evaluation of the weighted odd-harmonic integral of the Apostol–Euler
polynomials: for $\lambda \in \mathbb{C} \setminus \{0, -1\}$, $k \in \mathbb{N}$, and
$m \in \mathbb{Z}$,
$\int_0^1 \lambda^x \mathcal{E}_k(x; \lambda) e^{-(2m + 1)\pi i x}\,dx =
\frac{2 \cdot k!}{((2m + 1)\pi i - \log \lambda)^{k + 1}}$. -/
theorem prop_FC_AE {lam : ℂ} (hlam0 : lam ≠ 0) (hlam1 : lam ≠ -1) (k : ℕ) (m : ℤ) :
    apostolEulerFourierIntegral lam k m =
      2 * (k.factorial : ℂ) /
        (((2 * (m : ℂ) + 1) * Real.pi * Complex.I - Complex.log lam) ^ (k + 1)) := by
  rw [apostolEulerFourierIntegral_apply]
  have hcongr :
      (∫ x in (0 : ℝ)..1,
          lam ^ (x : ℂ) * (Polynomial.apostolEuler lam k).eval (x : ℂ) *
            Complex.exp (-(2 * (m : ℂ) + 1) * Real.pi * Complex.I * (x : ℂ))) =
        ∫ x in (0 : ℝ)..1,
          Complex.exp (Complex.log lam * (x : ℂ)) *
            (Polynomial.apostolEuler lam k).eval (x : ℂ) *
            Complex.exp (-(2 * (m : ℂ) + 1) * Real.pi * Complex.I * (x : ℂ)) :=
    intervalIntegral.integral_congr fun x _ ↦ by rw [Complex.cpow_def_of_ne_zero hlam0]
  rw [hcongr]
  exact (integral_exp_apostolEuler_eq (Complex.exp_log hlam0) hlam1 k m).2

/-- General exponential-branch evaluation of the weighted harmonic integral of
$\mathcal{B}_k(x; \lambda)$ on $[0, 1]$ for $1 \le k$: whenever $e^L = \lambda$ and
$\lambda \ne 1$, the denominator $2\pi i m - L$ is nonzero and
$\int_0^1 e^{L x} \mathcal{B}_k(x; \lambda) e^{-2\pi i m x}\,dx =
-\frac{k!}{(2\pi i m - L)^k}$. -/
theorem integral_exp_apostolBernoulli_eq {lam L : ℂ} (hL : Complex.exp L = lam) (hlam : lam ≠ 1)
    {k : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    (2 * Real.pi * Complex.I * (m : ℂ) - L ≠ 0) ∧
      (∫ x in (0 : ℝ)..1,
          Complex.exp (L * (x : ℂ)) * (Polynomial.apostolBernoulli lam k).eval (x : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))) =
        -(k.factorial : ℂ) / ((2 * Real.pi * Complex.I * (m : ℂ) - L) ^ k) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hneg : -lam ≠ -1 := fun h ↦ hlam (neg_inj.mp h)
  have hL' : Complex.exp (L + Real.pi * Complex.I) = -lam := by
    rw [Complex.exp_add, hL, Complex.exp_pi_mul_I, mul_neg_one]
  have hAE := integral_exp_apostolEuler_eq hL' hneg n m
  have hden : (2 * (m : ℂ) + 1) * Real.pi * Complex.I - (L + Real.pi * Complex.I) =
      2 * Real.pi * Complex.I * (m : ℂ) - L := by ring
  rw [hden] at hAE
  refine ⟨hAE.1, ?_⟩
  have hcongr :
      (∫ x in (0 : ℝ)..1,
          Complex.exp (L * (x : ℂ)) * (Polynomial.apostolBernoulli lam (n + 1)).eval (x : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))) =
        -(((n : ℂ) + 1) / 2) *
          ∫ x in (0 : ℝ)..1,
            Complex.exp ((L + Real.pi * Complex.I) * (x : ℂ)) *
              (Polynomial.apostolEuler (-lam) n).eval (x : ℂ) *
              Complex.exp (-(2 * (m : ℂ) + 1) * Real.pi * Complex.I * (x : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hrel := eval_apostolEuler_eq_neg_two_div_apostolBernoulli hneg n (x : ℂ)
    rw [neg_neg] at hrel
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hB : (Polynomial.apostolBernoulli lam (n + 1)).eval (x : ℂ) =
        -(((n : ℂ) + 1) / 2) * (Polynomial.apostolEuler (-lam) n).eval (x : ℂ) := by
      rw [hrel]
      field_simp [hn1]
    have hexp :
        Complex.exp (L * (x : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) =
          Complex.exp ((L + Real.pi * Complex.I) * (x : ℂ)) *
            Complex.exp (-(2 * (m : ℂ) + 1) * Real.pi * Complex.I * (x : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      ring
    calc
      Complex.exp (L * (x : ℂ)) * (Polynomial.apostolBernoulli lam (n + 1)).eval (x : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) =
          (Polynomial.apostolBernoulli lam (n + 1)).eval (x : ℂ) *
            (Complex.exp (L * (x : ℂ)) *
              Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))) := by ring
      _ = -(((n : ℂ) + 1) / 2) *
            (Complex.exp ((L + Real.pi * Complex.I) * (x : ℂ)) *
              (Polynomial.apostolEuler (-lam) n).eval (x : ℂ) *
              Complex.exp (-(2 * (m : ℂ) + 1) * Real.pi * Complex.I * (x : ℂ))) := by
          rw [hB, hexp]
          ring
  rw [hcongr, hAE.2, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [hAE.1]

/-- For $\lambda \in \mathbb{C} \setminus \{0, 1\}$ and $m \in \mathbb{Z}$, the denominator
$2\pi i m - \log \lambda$ is nonzero. -/
theorem even_pi_I_sub_log_ne_zero {lam : ℂ} (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1) (m : ℤ) :
    2 * Real.pi * Complex.I * (m : ℂ) - Complex.log lam ≠ 0 :=
  (integral_exp_apostolBernoulli_eq (Complex.exp_log hlam0) hlam1 (le_rfl : 1 ≤ 1) m).1

/-- Closed-form evaluation of the weighted harmonic integral of the Apostol–Bernoulli
polynomials: for $\lambda \in \mathbb{C} \setminus \{0, 1\}$, $1 \le k$, and $m \in \mathbb{Z}$,
$\int_0^1 \lambda^x \mathcal{B}_k(x; \lambda) e^{-2\pi i m x}\,dx =
-\frac{k!}{(2\pi i m - \log \lambda)^k}$. -/
theorem prop_FC_AB {lam : ℂ} (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1) {k : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    (∫ x in (0 : ℝ)..1,
        lam ^ (x : ℂ) * (Polynomial.apostolBernoulli lam k).eval (x : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))) =
      -(k.factorial : ℂ) / ((2 * Real.pi * Complex.I * (m : ℂ) - Complex.log lam) ^ k) := by
  have hcongr :
      (∫ x in (0 : ℝ)..1,
          lam ^ (x : ℂ) * (Polynomial.apostolBernoulli lam k).eval (x : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))) =
        ∫ x in (0 : ℝ)..1,
          Complex.exp (Complex.log lam * (x : ℂ)) *
            (Polynomial.apostolBernoulli lam k).eval (x : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) :=
    intervalIntegral.integral_congr fun x _ ↦ by rw [Complex.cpow_def_of_ne_zero hlam0]
  rw [hcongr]
  exact (integral_exp_apostolBernoulli_eq (Complex.exp_log hlam0) hlam1 hk m).2

/-! ### Complex $C^1$ Riemann–Lebesgue Lemma on $[0, 1]$ -/

/-- Quantitative integration-by-parts bound for a $C^1$ complex-valued function $f$ on $[0, 1]$
against the oscillatory kernel $e^{i R x}$ for $R \in \mathbb{R} \setminus \{0\}$. -/
theorem norm_integral_complex_mul_exp_le {f : ℝ → ℂ} (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1))
    {R : ℝ} (hR : R ≠ 0) :
    ‖∫ x in (0 : ℝ)..1, f x * Complex.exp (Complex.I * (R : ℂ) * (x : ℂ))‖ ≤
      (‖f 1‖ + ‖f 0‖ + ∫ x in (0 : ℝ)..1, ‖derivWithin f (Set.Icc 0 1) x‖) / |R| := by
  have huIcc : ([[(0 : ℝ), 1]] : Set ℝ) = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  let f' : ℝ → ℂ := derivWithin f (Set.Icc 0 1)
  have huniq : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hf_diff : DifferentiableOn ℝ f (Set.Icc 0 1) := hf.differentiableOn one_ne_zero
  have hf_cont' : ContinuousOn f' (Set.Icc 0 1) := hf.continuousOn_derivWithin huniq le_rfl
  have hu : ∀ x ∈ [[(0 : ℝ), 1]], HasDerivWithinAt f (f' x) [[(0 : ℝ), 1]] x := by
    intro x hx
    rw [huIcc] at hx ⊢
    exact (hf_diff x hx).hasDerivWithinAt
  have hu_int : IntervalIntegrable f' volume (0 : ℝ) 1 :=
    (huIcc.symm ▸ hf_cont').intervalIntegrable
  have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
  let v : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (R : ℂ) * (x : ℂ)) / (Complex.I * (R : ℂ))
  let v' : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (R : ℂ) * (x : ℂ))
  have hv : ∀ x ∈ [[(0 : ℝ), 1]], HasDerivWithinAt v (v' x) [[(0 : ℝ), 1]] x := by
    intro x _
    have hd := (hasDerivAt_exp_const_mul_ofReal (Complex.I * (R : ℂ)) x).div_const
      (Complex.I * (R : ℂ))
    refine (hd.congr_deriv ?_).hasDerivWithinAt
    dsimp [v']
    field_simp [Complex.I_ne_zero, hRC]
  have hv_int : IntervalIntegrable v' volume (0 : ℝ) 1 :=
    (by fun_prop : Continuous v').intervalIntegrable 0 1
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt hu hv hu_int hv_int]
  have hnorm_v : ∀ x : ℝ, ‖v x‖ = 1 / |R| := by
    intro x
    dsimp [v]
    have harg : Complex.I * (R : ℂ) * (x : ℂ) = (((R * x : ℝ) : ℂ)) * Complex.I := by
      push_cast; ring
    rw [norm_div, harg, Complex.norm_exp_ofReal_mul_I, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
  have hb1 : ‖f 1 * v 1‖ = ‖f 1‖ / |R| := by rw [norm_mul, hnorm_v 1, mul_one_div]
  have hb0 : ‖f 0 * v 0‖ = ‖f 0‖ / |R| := by rw [norm_mul, hnorm_v 0, mul_one_div]
  have hint_le : ‖∫ x in (0 : ℝ)..1, f' x * v x‖ ≤ (∫ x in (0 : ℝ)..1, ‖f' x‖) / |R| := by
    calc
      ‖∫ x in (0 : ℝ)..1, f' x * v x‖ ≤ ∫ x in (0 : ℝ)..1, ‖f' x * v x‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ = ∫ x in (0 : ℝ)..1, (1 / |R|) * ‖f' x‖ := by
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        rw [norm_mul, hnorm_v x, mul_comm]
      _ = (∫ x in (0 : ℝ)..1, ‖f' x‖) / |R| := by
        rw [intervalIntegral.integral_const_mul, one_div_mul_eq_div]
  calc
    ‖f 1 * v 1 - f 0 * v 0 - ∫ x in (0 : ℝ)..1, f' x * v x‖ ≤
        ‖f 1 * v 1 - f 0 * v 0‖ + ‖∫ x in (0 : ℝ)..1, f' x * v x‖ := norm_sub_le _ _
    _ ≤ ‖f 1 * v 1‖ + ‖f 0 * v 0‖ + (∫ x in (0 : ℝ)..1, ‖f' x‖) / |R| :=
        add_le_add (norm_sub_le _ _) hint_le
    _ = (‖f 1‖ + ‖f 0‖ + ∫ x in (0 : ℝ)..1, ‖f' x‖) / |R| := by
        rw [hb1, hb0, add_div, add_div]

/-- Complex $C^1$ Riemann–Lebesgue lemma on $[0, 1]$ along `Filter.cocompact ℝ` ($\lvert R \rvert
\to \infty$): for any $f \in C^1([0, 1]; \mathbb{C})$,
$\lim_{\lvert R \rvert \to \infty} \int_0^1 f(x) e^{i R x}\,dx = 0$. -/
theorem tendsto_integral_complex_mul_exp_cocompact {f : ℝ → ℂ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1)) :
    Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..1, f x * Complex.exp (Complex.I * (R : ℂ) * (x : ℂ)))
      (Filter.cocompact ℝ) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let C : ℝ := ‖f 1‖ + ‖f 0‖ + ∫ x in (0 : ℝ)..1, ‖derivWithin f (Set.Icc 0 1) x‖
  have hinv : Tendsto (fun R : ℝ ↦ C / |R|) (Filter.cocompact ℝ) (𝓝 0) := by
    have habs : Tendsto (fun R : ℝ ↦ |R|) (Filter.cocompact ℝ) Filter.atTop :=
      (tendsto_norm_cocompact_atTop (E := ℝ)).congr fun R ↦ Real.norm_eq_abs R
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp habs)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hinv
  have hne : ∀ᶠ R : ℝ in Filter.cocompact ℝ, R ≠ 0 :=
    (isCompact_singleton (x := (0 : ℝ))).compl_mem_cocompact
  filter_upwards [hne] with R hR
  exact norm_integral_complex_mul_exp_le hf hR

/-- Complex $C^1$ Riemann–Lebesgue lemma on $[0, 1]$ as $R \to +\infty$: for any
$f \in C^1([0, 1]; \mathbb{C})$, $\lim_{R \to +\infty} \int_0^1 f(x) e^{i R x}\,dx = 0$. -/
theorem tendsto_integral_complex_mul_exp_atTop {f : ℝ → ℂ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1)) :
    Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..1, f x * Complex.exp (Complex.I * (R : ℂ) * (x : ℂ)))
      Filter.atTop (𝓝 0) :=
  (tendsto_integral_complex_mul_exp_cocompact hf).mono_left atTop_le_cocompact

/-- Complex $C^1$ Riemann–Lebesgue lemma on $[0, 1]$ as $R \to -\infty$: for any
$f \in C^1([0, 1]; \mathbb{C})$, $\lim_{R \to -\infty} \int_0^1 f(x) e^{i R x}\,dx = 0$. -/
theorem tendsto_integral_complex_mul_exp_atBot {f : ℝ → ℂ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1)) :
    Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..1, f x * Complex.exp (Complex.I * (R : ℂ) * (x : ℂ)))
      Filter.atBot (𝓝 0) :=
  (tendsto_integral_complex_mul_exp_cocompact hf).mono_left atBot_le_cocompact

end Papers.arxiv_2307_08063

