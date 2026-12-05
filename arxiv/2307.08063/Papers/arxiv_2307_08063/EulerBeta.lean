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

public import PaperLib.NumberTheory.BernoulliPolynomial.EulerGenerating
public import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
public import Mathlib.Analysis.Real.Pi.Leibniz
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
public import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter

import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.NumberTheory.LSeries.BoundaryConvergence.DirichletEulerProduct

/-!
# Euler Polynomials and Dirichlet Beta Values via Telescoping Series

This module formalizes the Euler polynomial preliminaries of Sections 1–2 and all of Section 4 of
Óscar Ciaurri, Luis M. Navas, Francisco J. Ruiz, and Juan L. Varona, *"The computation of
$\zeta(2k)$, $\beta(2k+1)$ and beyond by using telescoping series"*, `arXiv:2307.08063v1`, under
standard Lean axioms:
* exponential generating series of `eulerFun`, monicity and degree $k$ of $E_k(x)$,
  differentiation $E_k'(x) = k E_{k-1}(x)$ for $k \ge 1$, endpoint vanishing
  $E_{2k}(0) = E_{2k}(1) = 0$ for $k \ge 1$, low-degree formulas, and the Dirichlet beta function
  `dirichletBeta` via `ZMod.χ₄` and `DirichletCharacter.LFunction`;
* auxiliary sine integrals `eulerSinIntegral` ($I_{k,m}$) evaluated by double integration by
  parts;
* trigonometric telescoping identity for $\sin((2m+1)t)$, corrected arctangent power series on
  $(-1, 1)$ and partial-sum convergence on $(-1, 1]$, a verified counterexample to the $t^m$
  exponent typo, Leibniz's series $\beta(1) = \pi/4$, and $C^1$ Riemann–Lebesgue limits for
  $\sin(Rx)$ and $\cos(Rx)$;
* closed-form evaluation of $\beta(2k+1)$ via `eulerNumber (2 * k)` and telescoping series, both
  for $k \ge 1$ (unconditional `HasSum`) and all $k \ge 0$ (partial-sum limits, conditional
  summation, and `dirichletBeta`);
* auxiliary cosine integrals `eulerCosIntegral` ($J_{k,m}$) and the integral representation of
  $\beta(2k+2)$ for all $k \ge 0$, with interval integrability of $E_{2k+1}(x)/\cos(\pi x)$.

## Main declarations

- `Papers.«arxiv-2307.08063».monic_and_natDegree_euler`,
  `Papers.«arxiv-2307.08063».hasDerivAt_eulerFun`,
  `Papers.«arxiv-2307.08063».eulerFun_two_mul_eval_zero_one`: Euler polynomial monicity, degree,
  derivative, and endpoint vanishing
- `Papers.«arxiv-2307.08063».χ₄Complex`, `Papers.«arxiv-2307.08063».dirichletBeta`,
  `Papers.«arxiv-2307.08063».hasSum_dirichletBeta`,
  `Papers.«arxiv-2307.08063».dirichletBeta_one`: Dirichlet beta function and series bridge
- `Papers.«arxiv-2307.08063».eulerSinIntegral`, `Papers.«arxiv-2307.08063».lem_IkmEuler`:
  auxiliary sine integrals $I_{k,m}$
- `Papers.«arxiv-2307.08063».sin_odd_mul_eq_add_div_two_cos`,
  `Papers.«arxiv-2307.08063».eq_arctan_series`, `Papers.«arxiv-2307.08063».eq_arctan_tendsto`,
  `Papers.«arxiv-2307.08063».arctan_paper_typo_counterexample`,
  `Papers.«arxiv-2307.08063».beta_one_eq_pi_div_four`: trigonometric identity, arctangent series,
  and $k = 0$ case
- `Papers.«arxiv-2307.08063».teo_beta2k_add_one`,
  `Papers.«arxiv-2307.08063».eq_sumeuler_tendsto`,
  `Papers.«arxiv-2307.08063».eq_sumeuler_dirichletBeta`: closed-form evaluation of $\beta(2k+1)$
- `Papers.«arxiv-2307.08063».eulerCosIntegral`, `Papers.«arxiv-2307.08063».lem_JkmEuler`,
  `Papers.«arxiv-2307.08063».beta_two_mul_add_two_eq_integral`: even-beta integral formula

## Source correspondence

- `main.tex`, Section 1 (`\label{sec:intro}`):
  * `\label{eq:polBerEu}` (RHS): `eq_polBerEu_euler_real`, `eq_polBerEu_euler_complex`
  * Monicity and degree $k$ of $E_k(x)$ (line 131): `monic_and_natDegree_euler`
  * `\label{eq:dosseries}` (RHS): `dirichletBeta`, `hasSum_dirichletBeta`
  * `\label{eq:sumeuler}`: `eq_sumeuler_tendsto`, `eq_sumeuler_conditional`,
    `eq_sumeuler_dirichletBeta`
- `main.tex`, Section 2 (`\label{sec:propBE}`):
  * low-degree formulas $E_0, E_1, E_2$: `eulerFun_low_degrees` (and `eulerFun_zero`,
    `eulerFun_one`, `eulerFun_two`)
  * `\label{eq:derivEuler}` ($k \ge 1$): `hasDerivAt_eulerFun`, `deriv_eulerFun`
  * $E_{2k}(0) = E_{2k}(1) = 0$ ($k \ge 1$): `eulerFun_two_mul_eval_zero_one`
- `main.tex`, Section 4 (`\label{sec:sumE}`):
  * `\label{lem:IkmEuler}`, `\label{eq:evalIntEuler}`: `eulerSinIntegral`, `lem_IkmEuler`
  * `\label{eq:idtrigEuler}`: `sin_odd_mul_eq_add_div_two_cos`
  * `\label{eq:arctan}` ($-1 < t \le 1$) and $k = 0$ case: `eq_arctan_series`,
    `eq_arctan_tendsto`, `arctan_paper_typo_counterexample`, `beta_one_eq_pi_div_four`
  * `\label{teo:beta2k+1}`, `\label{eq:beta2k+1}`: `teo_beta2k_add_one`
  * Even-beta remark (lines 711–739): `eulerCosIntegral`, `lem_JkmEuler`,
    `cos_odd_mul_eq_add_div_two_cos`, `beta_two_mul_add_two_eq_integral`
-/

@[expose] public section

namespace Papers.arxiv_2307_08063

open Complex Filter Finset MeasureTheory
open scoped Real Topology

section Section1And2

/-! ### Euler polynomial generating function, derivatives, and boundary values -/

/-- Exponential generating series for the real Euler polynomial evaluations on $\lvert t \rvert <
\pi$: $\sum_{k=0}^\infty E_k(x) \frac{t^k}{k!} = \frac{2 e^{x t}}{e^t + 1}$. -/
theorem eq_polBerEu_euler_real (x : ℝ) {t : ℝ} (ht : |t| < Real.pi) :
    HasSum (fun k : ℕ ↦ eulerFun k x * t ^ k / (k.factorial : ℝ))
      (2 * Real.exp (x * t) / (Real.exp t + 1)) := by
  simpa only [div_mul_eq_mul_div] using hasSum_eulerFun_mul_pow_div_factorial x ht

/-- Exponential generating series for the complex Euler polynomial evaluations on $\|z\| < \pi$:
$\sum_{k=0}^\infty E_k(x) \frac{z^k}{k!} = \frac{2 e^{x z}}{e^z + 1}$. -/
theorem eq_polBerEu_euler_complex (x : ℂ) {z : ℂ} (hz : ‖z‖ < Real.pi) :
    HasSum (fun k : ℕ ↦ Polynomial.aeval x (Polynomial.euler k) * z ^ k / (k.factorial : ℂ))
      (2 * Complex.exp (x * z) / (Complex.exp z + 1)) := by
  simpa only [eulerGenKernel_def] using hasSum_aeval_euler_mul_pow_div_factorial x hz

/-- Every Euler polynomial $E_k(x)$ is monic of degree $k$. -/
theorem monic_and_natDegree_euler (k : ℕ) :
    (Polynomial.euler k).Monic ∧ (Polynomial.euler k).natDegree = k := by
  induction k with
  | zero =>
    rw [Polynomial.euler_zero]
    exact ⟨Polynomial.monic_one, Polynomial.natDegree_one⟩
  | succ k ih =>
    obtain ⟨hmon, hdeg⟩ := ih
    have hcoeff (m : ℕ) :
        (Polynomial.euler (k + 1)).coeff (m + 1) * ((m : ℚ) + 1) =
          ((k : ℚ) + 1) * (Polynomial.euler k).coeff m := by
      have hc := congr_arg (fun p : Polynomial ℚ ↦ p.coeff m)
        (Polynomial.derivative_euler_add_one k)
      have hC : ((k : Polynomial ℚ) + 1) = Polynomial.C ((k : ℚ) + 1) := by simp [map_add]
      rw [hC, Polynomial.coeff_derivative, Polynomial.coeff_C_mul] at hc
      exact hc
    have hgt : ∀ j : ℕ, k + 1 < j → (Polynomial.euler (k + 1)).coeff j = 0 := by
      intro j hj
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have hm0 : (Polynomial.euler k).coeff m = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hm := hcoeff m
      rw [hm0, mul_zero] at hm
      exact (mul_eq_zero.mp hm).resolve_right (by positivity)
    have hk1 : (Polynomial.euler (k + 1)).coeff (k + 1) = 1 := by
      have hk := hcoeff k
      have hlead : (Polynomial.euler k).coeff k = 1 := by
        rw [← hmon.leadingCoeff, ← Polynomial.coeff_natDegree, hdeg]
      rw [hlead, mul_one] at hk
      exact mul_right_cancel₀ (by positivity : ((k : ℚ) + 1) ≠ 0) (hk.trans (one_mul _).symm)
    have hdeg' : (Polynomial.euler (k + 1)).natDegree = k + 1 :=
      le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hgt)
        (Polynomial.le_natDegree_of_ne_zero (by rw [hk1]; exact one_ne_zero))
    exact ⟨Polynomial.Monic.def.mpr (by rw [← Polynomial.coeff_natDegree, hdeg', hk1]), hdeg'⟩

/-- Low-degree explicit evaluations of the real Euler polynomials:
$E_0(x) = 1$, $E_1(x) = x - \frac{1}{2}$, and $E_2(x) = x^2 - x$. -/
theorem eulerFun_low_degrees :
    (∀ x : ℝ, eulerFun 0 x = 1) ∧
      (∀ x : ℝ, eulerFun 1 x = x - 1 / 2) ∧
      (∀ x : ℝ, eulerFun 2 x = x ^ 2 - x) :=
  ⟨eulerFun_zero, eulerFun_one, eulerFun_two⟩

/-- Every real Euler polynomial `eulerFun k` is analytic everywhere on $\mathbb{R}$. -/
theorem analyticAt_eulerFun (k : ℕ) (x : ℝ) : AnalyticAt ℝ (eulerFun k) x := by
  have heq : eulerFun k = fun y : ℝ ↦ Polynomial.aeval y (Polynomial.euler k) := by
    ext y; exact eulerFun_def k y
  rw [heq]
  exact analyticAt_id.aeval_polynomial (Polynomial.euler k)

/-- Every real Euler polynomial `eulerFun k` is differentiable on $\mathbb{R}$. -/
theorem differentiable_eulerFun (k : ℕ) : Differentiable ℝ (eulerFun k) :=
  fun x ↦ (analyticAt_eulerFun k x).differentiableAt

/-- Every real Euler polynomial `eulerFun k` is continuous on $\mathbb{R}$. -/
theorem continuous_eulerFun (k : ℕ) : Continuous (eulerFun k) :=
  (differentiable_eulerFun k).continuous

private lemma hasDerivAt_eulerFun_succ (m : ℕ) (x : ℝ) :
    HasDerivAt (eulerFun (m + 1)) (((m + 1 : ℕ) : ℝ) * eulerFun m x) x := by
  have hp :
      HasDerivAt (fun y : ℝ ↦ Polynomial.eval y ((Polynomial.euler (m + 1)).map
        (algebraMap ℚ ℝ)))
        (Polynomial.eval x (((Polynomial.euler (m + 1)).map
          (algebraMap ℚ ℝ)).derivative)) x :=
    ((Polynomial.euler (m + 1)).map (algebraMap ℚ ℝ)).hasDerivAt x
  have hfun : (fun y : ℝ ↦ Polynomial.eval y ((Polynomial.euler (m + 1)).map
      (algebraMap ℚ ℝ))) = eulerFun (m + 1) := by
    ext y; simp [eulerFun_def, Polynomial.aeval_def, Polynomial.eval_map]
  have hval : Polynomial.eval x (((Polynomial.euler (m + 1)).map
      (algebraMap ℚ ℝ)).derivative) = ((m + 1 : ℕ) : ℝ) * eulerFun m x := by
    rw [Polynomial.derivative_map, Polynomial.derivative_euler_add_one m, Polynomial.map_mul,
      Polynomial.map_add, Polynomial.map_natCast, Polynomial.map_one, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_natCast, Polynomial.eval_one]
    simp [eulerFun_def, Polynomial.aeval_def, Polynomial.eval_map]
  rwa [hfun, hval] at hp

/-- Derivative of the real Euler polynomial for $k \ge 1$:
$\frac{\mathrm{d}}{\mathrm{d}x} E_k(x) = k E_{k-1}(x)$ for all $x \in \mathbb{R}$. -/
theorem hasDerivAt_eulerFun {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    HasDerivAt (eulerFun k) ((k : ℝ) * eulerFun (k - 1) x) x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using hasDerivAt_eulerFun_succ m x

/-- Explicit `deriv` formula for `eulerFun` when $k \ge 1$:
$\frac{\mathrm{d}}{\mathrm{d}x} E_k(x) = k E_{k-1}(x)$. -/
theorem deriv_eulerFun {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    deriv (eulerFun k) x = (k : ℝ) * eulerFun (k - 1) x :=
  (hasDerivAt_eulerFun hk x).deriv

/-- For $k \ge 1$, the even-index Euler polynomial vanishes at $x = 0$: $E_{2k}(0) = 0$. -/
theorem eulerFun_two_mul_eval_zero {k : ℕ} (hk : 1 ≤ k) : eulerFun (2 * k) 0 = 0 := by
  rw [eulerFun_def, Polynomial.aeval_euler_zero,
    bernoulli_eq_zero_of_odd ⟨k, rfl⟩ (by omega), mul_zero, map_zero]

/-- For $k \ge 1$, the even-index Euler polynomial vanishes at $x = 1$: $E_{2k}(1) = 0$. -/
theorem eulerFun_two_mul_eval_one {k : ℕ} (hk : 1 ≤ k) : eulerFun (2 * k) 1 = 0 := by
  rw [eulerFun_def, Polynomial.aeval_euler_one (by omega),
    bernoulli_eq_zero_of_odd ⟨k, rfl⟩ (by omega), mul_zero, map_zero]

/-- For $k \ge 1$, $E_{2k}(0) = E_{2k}(1) = 0$. -/
theorem eulerFun_two_mul_eval_zero_one {k : ℕ} (hk : 1 ≤ k) :
    eulerFun (2 * k) 0 = 0 ∧ eulerFun (2 * k) 1 = 0 :=
  ⟨eulerFun_two_mul_eval_zero hk, eulerFun_two_mul_eval_one hk⟩

/-- Every odd-index Euler polynomial vanishes at $x = 1 / 2$: $E_{2k+1}(1/2) = 0$. -/
theorem eulerFun_two_mul_add_one_half (k : ℕ) : eulerFun (2 * k + 1) (1 / 2) = 0 := by
  have h := eulerFun_one_sub (2 * k + 1) (1 / 2)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, pow_add, pow_mul, neg_one_sq, one_pow,
    pow_one, one_mul, neg_one_mul] at h
  linarith

/-! ### Dirichlet character modulo 4 and Dirichlet beta function -/

/-- The primitive quadratic Dirichlet character modulo $4$ with values in $\mathbb{C}$, obtained
by composing `ZMod.χ₄` with `Int.castRingHom ℂ`. -/
noncomputable def χ₄Complex : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

private lemma χ₄Complex_def : χ₄Complex = ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) := rfl

/-- Evaluation of `χ₄Complex` at $2$ is $0$. -/
@[simp]
theorem χ₄Complex_two : χ₄Complex 2 = 0 := by
  simp only [χ₄Complex_def, MulChar.ringHomComp_apply, eq_intCast]
  have h : ZMod.χ₄ (2 : ZMod 4) = 0 := by decide
  rw [h, Int.cast_zero]

/-- Evaluation of `χ₄Complex` at any even natural number is $0$. -/
theorem χ₄Complex_two_mul (m : ℕ) : χ₄Complex (2 * m : ℕ) = 0 := by
  simp only [χ₄Complex_def, MulChar.ringHomComp_apply, eq_intCast]
  have h : ZMod.χ₄ ((2 * m : ℕ) : ZMod 4) = 0 := by
    rw [ZMod.χ₄_nat_eq_if_mod_four, Nat.mul_mod_right]; simp
  rw [h, Int.cast_zero]

/-- Evaluation of `χ₄Complex` at any odd natural number $2m + 1$ is $(-1)^m$. -/
theorem χ₄Complex_two_mul_add_one (m : ℕ) : χ₄Complex (2 * m + 1 : ℕ) = (-1 : ℂ) ^ m := by
  simp only [χ₄Complex_def, MulChar.ringHomComp_apply, eq_intCast]
  have h : ZMod.χ₄ ((2 * m + 1 : ℕ) : ZMod 4) = (-1 : ℤ) ^ m := by
    rw [ZMod.χ₄_eq_neg_one_pow (by omega), show (2 * m + 1) / 2 = m by omega]
  rw [h, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- `χ₄Complex` is an odd Dirichlet character: $\chi_4(-1) = -1$. -/
theorem χ₄Complex_odd : χ₄Complex.Odd := by
  have h : ZMod.χ₄ (-1 : ZMod 4) = -1 := by decide
  simp only [DirichletCharacter.Odd, χ₄Complex_def, MulChar.ringHomComp_apply, eq_intCast, h,
    Int.cast_neg, Int.cast_one]

/-- `χ₄Complex` is non-principal. -/
theorem χ₄Complex_ne_one : χ₄Complex ≠ 1 := by
  rintro h
  have hval := congr_arg (fun χ : DirichletCharacter ℂ 4 ↦ χ (-1)) h
  have hodd : χ₄Complex (-1) = -1 := χ₄Complex_odd
  rw [hodd, MulChar.one_apply (isUnit_neg_one)] at hval
  norm_num at hval

/-- The Dirichlet beta function $\beta(s) = L(s, \chi_4)$, defined on $\mathbb{C}$ via the
analytic continuation `DirichletCharacter.LFunction` of `χ₄Complex`. For $\mathrm{Re}(s) > 1$ it
equals $\sum_{m=0}^\infty \frac{(-1)^m}{(2m+1)^s}$, and at $s = 1$ it equals $\pi/4$. -/
noncomputable def dirichletBeta (s : ℂ) : ℂ :=
  DirichletCharacter.LFunction χ₄Complex s

/-- Definitional expansion of `dirichletBeta` as `DirichletCharacter.LFunction χ₄Complex`. -/
theorem dirichletBeta_def (s : ℂ) :
    dirichletBeta s = DirichletCharacter.LFunction χ₄Complex s := rfl

/-- On $\mathrm{Re}(s) > 1$, `dirichletBeta s` equals the Dirichlet L-series of `χ₄Complex`. -/
theorem dirichletBeta_eq_LSeries {s : ℂ} (hs : 1 < s.re) :
    dirichletBeta s = LSeries (χ₄Complex ·) s :=
  DirichletCharacter.LFunction_eq_LSeries χ₄Complex hs

private lemma hasSum_LSeries_odd_filter (s : ℂ) {L : ℂ}
    (hL : HasSum (LSeries.term (χ₄Complex ·) s) L) :
    HasSum (fun m : ℕ ↦ (-1 : ℂ) ^ m / (2 * (m : ℂ) + 1) ^ s) L := by
  let f : ℕ → ℕ := fun m ↦ 2 * m + 1
  have hf_inj : Function.Injective f := fun a b hab ↦ by dsimp only [f] at hab; omega
  have hsupp : Function.support (LSeries.term (χ₄Complex ·) s) ⊆ Set.range f := by
    intro n hn
    rw [Function.mem_support] at hn
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exfalso; apply hn
      rcases eq_or_ne (m + m) 0 with h0 | hne
      · simp [h0]
      · rw [LSeries.term_of_ne_zero hne, ← two_mul, χ₄Complex_two_mul, zero_div]
    · exact ⟨m, rfl⟩
  have hsub : HasSum (fun x : Set.range f ↦ LSeries.term (χ₄Complex ·) s x) L :=
    (hasSum_subtype_iff_of_support_subset hsupp).mpr hL
  have hcomp : HasSum ((fun x : Set.range f ↦ LSeries.term (χ₄Complex ·) s x) ∘
      Equiv.ofInjective f hf_inj) L :=
    (Equiv.ofInjective f hf_inj).hasSum_iff.mpr hsub
  refine hcomp.congr_fun fun m ↦ ?_
  have hne : 2 * m + 1 ≠ 0 := by omega
  have hval : ((Equiv.ofInjective f hf_inj m : Set.range f) : ℕ) = 2 * m + 1 := rfl
  dsimp only [Function.comp_apply]
  rw [hval, LSeries.term_of_ne_zero hne, χ₄Complex_two_mul_add_one]
  push_cast; rfl

/-- Series representation of `dirichletBeta s` for $\mathrm{Re}(s) > 1$:
$\sum_{m=0}^\infty \frac{(-1)^m}{(2m+1)^s} = \beta(s)$. -/
theorem hasSum_dirichletBeta {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun m : ℕ ↦ (-1 : ℂ) ^ m / (2 * (m : ℂ) + 1) ^ s) (dirichletBeta s) := by
  have hsum := (DirichletCharacter.LSeriesSummable_of_one_lt_re χ₄Complex hs).LSeriesHasSum
  rw [← DirichletCharacter.LFunction_eq_LSeries χ₄Complex hs] at hsum
  exact hasSum_LSeries_odd_filter s hsum

/-- `tsum` formula for `dirichletBeta s` on $\mathrm{Re}(s) > 1$. -/
theorem dirichletBeta_eq_tsum {s : ℂ} (hs : 1 < s.re) :
    dirichletBeta s = ∑' m : ℕ, (-1 : ℂ) ^ m / (2 * (m : ℂ) + 1) ^ s :=
  (hasSum_dirichletBeta hs).tsum_eq.symm

private lemma sum_Icc_two_mul_chi4 (K : ℕ) :
    ∑ n ∈ Finset.Icc 1 (2 * K), χ₄Complex n / (n : ℂ) =
      ∑ m ∈ Finset.range K, (-1 : ℂ) ^ m / (2 * (m : ℂ) + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hsplit : Finset.Icc 1 (2 * (K + 1)) =
        insert (2 * K + 2) (insert (2 * K + 1) (Finset.Icc 1 (2 * K))) := by
      ext n; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hmem1 : 2 * K + 1 ∉ Finset.Icc 1 (2 * K) := by
      simp only [Finset.mem_Icc]; omega
    have hmem2 : 2 * K + 2 ∉ insert (2 * K + 1) (Finset.Icc 1 (2 * K)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hmem2, Finset.sum_insert hmem1, ih, Finset.sum_range_succ]
    have h2 : χ₄Complex ((2 * K + 2 : ℕ) : ℕ) = 0 := by
      simpa only [show 2 * K + 2 = 2 * (K + 1) by omega] using χ₄Complex_two_mul (K + 1)
    rw [h2, zero_div, zero_add, χ₄Complex_two_mul_add_one]
    push_cast; ring

/-- At $s = 1$, the ordered partial sums $\sum_{m=0}^{N-1} \frac{(-1)^m}{2m+1}$ converge to
`dirichletBeta 1`. -/
theorem tendsto_sum_dirichletBeta_one :
    Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, (-1 : ℂ) ^ m / (2 * (m : ℂ) + 1))
      atTop (𝓝 (dirichletBeta 1)) := by
  have h1 := DirichletCharacter.tendsto_sum_Icc_div_LFunction_one χ₄Complex χ₄Complex_ne_one
  have hmul2 : Tendsto (fun K : ℕ ↦ 2 * K) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  have hcomp : Tendsto (fun K : ℕ ↦ ∑ n ∈ Finset.Icc 1 (2 * K), χ₄Complex n / (n : ℂ))
      atTop (𝓝 (dirichletBeta 1)) := by
    rw [dirichletBeta_def]
    exact h1.comp hmul2
  exact hcomp.congr sum_Icc_two_mul_chi4

/-- At $s = 1$, `dirichletBeta 1 = π / 4`. -/
theorem dirichletBeta_one : dirichletBeta 1 = (Real.pi / 4 : ℂ) := by
  have hleib := (Complex.continuous_ofReal.tendsto (Real.pi / 4)).comp
    Real.tendsto_sum_pi_div_four
  have hleib' :
      Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, (-1 : ℂ) ^ m / (2 * (m : ℂ) + 1))
        atTop (𝓝 (((Real.pi / 4 : ℝ) : ℂ))) := by
    refine hleib.congr fun N ↦ ?_
    simp only [Function.comp_apply, Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_natCast]
  have heq := tendsto_nhds_unique tendsto_sum_dirichletBeta_one hleib'
  simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using heq

/-- For every integer $n \ge 2$, the real series $\sum_{m=0}^\infty \frac{(-1)^m}{(2m+1)^n}$
has sum `(dirichletBeta n).re` and its complex cast equals `dirichletBeta n`. -/
theorem hasSum_dirichletBeta_natCast {n : ℕ} (hn : 2 ≤ n) :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) ^ n) (dirichletBeta n).re ∧
      (((dirichletBeta n).re : ℝ) : ℂ) = dirichletBeta n := by
  have hre : 1 < ((n : ℕ) : ℂ).re := by simp only [Complex.natCast_re]; exact_mod_cast hn
  have hC := hasSum_dirichletBeta hre
  have hterm : ∀ m : ℕ, (-1 : ℂ) ^ m / (2 * (m : ℂ) + 1) ^ (n : ℂ) =
      ((((-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) ^ n : ℝ)) : ℂ) := fun m ↦ by
    rw [Complex.cpow_natCast]; push_cast; rfl
  have hR : HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) ^ n) (dirichletBeta n).re := by
    refine (Complex.reCLM.hasSum hC).congr_fun fun m ↦ ?_
    rw [hterm m, Complex.reCLM_apply, Complex.ofReal_re]
  have him : (dirichletBeta n).im = 0 := by
    have him' : HasSum (fun _ : ℕ ↦ (0 : ℝ)) (dirichletBeta n).im := by
      refine (Complex.imCLM.hasSum hC).congr_fun fun m ↦ ?_
      rw [hterm m, Complex.imCLM_apply, Complex.ofReal_im]
    exact him'.unique hasSum_zero
  exact ⟨hR, Complex.ext rfl (by simp [him])⟩

end Section1And2

section Section4Auxiliary

/-! ### Auxiliary sine integrals $I_{k,m}$ -/

private lemma hasDerivAt_neg_cos_mul_div {c : ℝ} (hc : c ≠ 0) (x : ℝ) :
    HasDerivAt (fun t ↦ -Real.cos (c * t) / c) (Real.sin (c * x)) x := by
  have h := (((hasDerivAt_id x).const_mul c).cos.neg).div_const c
  dsimp only [id] at h
  have hd : -(-Real.sin (c * x) * (c * 1)) / c = Real.sin (c * x) := by
    rw [mul_one, neg_mul, neg_neg, mul_div_cancel_right₀ _ hc]
  rwa [hd] at h

private lemma hasDerivAt_sin_mul_div {c : ℝ} (hc : c ≠ 0) (x : ℝ) :
    HasDerivAt (fun t ↦ Real.sin (c * t) / c) (Real.cos (c * x)) x := by
  have h := (((hasDerivAt_id x).const_mul c).sin).div_const c
  dsimp only [id] at h
  have hd : Real.cos (c * x) * (c * 1) / c = Real.cos (c * x) := by
    rw [mul_one, mul_div_cancel_right₀ _ hc]
  rwa [hd] at h

/-- Auxiliary sine integral $I_{k,m} = \int_0^1 E_{2k}(x) \sin(m \pi x)\,\mathrm{d}x$. -/
noncomputable def eulerSinIntegral (k m : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, eulerFun (2 * k) x * Real.sin ((m : ℝ) * Real.pi * x)

/-- Definitional formula for `eulerSinIntegral`. -/
theorem eulerSinIntegral_def (k m : ℕ) :
    eulerSinIntegral k m =
      ∫ x in (0 : ℝ)..1, eulerFun (2 * k) x * Real.sin ((m : ℝ) * Real.pi * x) := rfl

/-- For $m = 0$, `eulerSinIntegral k 0 = 0`. -/
@[simp]
theorem eulerSinIntegral_zero_right (k : ℕ) : eulerSinIntegral k 0 = 0 := by
  simp [eulerSinIntegral_def]

/-- For $k = 0$ and $m \ge 1$, $I_{0,m} = \frac{1 - (-1)^m}{m \pi}$. -/
theorem eulerSinIntegral_zero_left {m : ℕ} (hm : 1 ≤ m) :
    eulerSinIntegral 0 m = (1 - (-1 : ℝ) ^ m) / ((m : ℝ) * Real.pi) := by
  have hmπ : (m : ℝ) * Real.pi ≠ 0 := by positivity
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ -Real.cos ((m : ℝ) * Real.pi * t) / ((m : ℝ) * Real.pi))
        (eulerFun 0 x * Real.sin ((m : ℝ) * Real.pi * x)) x := by
    intro x _
    rw [eulerFun_zero, one_mul]
    exact hasDerivAt_neg_cos_mul_div hmπ x
  have hint : IntervalIntegrable
      (fun x ↦ eulerFun 0 x * Real.sin ((m : ℝ) * Real.pi * x)) volume 0 1 :=
    ((continuous_eulerFun 0).mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  rw [eulerSinIntegral_def, mul_zero, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [Real.cos_nat_mul_pi]
  ring

/-- Double integration-by-parts recurrence for `eulerSinIntegral`: for $k \in \mathbb{N}$ and
$m \ge 1$, $I_{k+1,m} = -\frac{(2k+2)(2k+1)}{(m \pi)^2} I_{k,m}$. -/
theorem eulerSinIntegral_succ_left (k : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    eulerSinIntegral (k + 1) m =
      -(((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1)) / ((m : ℝ) * Real.pi) ^ 2) *
        eulerSinIntegral k m := by
  have hmπ : (m : ℝ) * Real.pi ≠ 0 := by positivity
  have h2k2 : 1 ≤ k + 1 := by omega
  have h0 := eulerFun_two_mul_eval_zero h2k2
  have h1 := eulerFun_two_mul_eval_one h2k2
  have hmul : 2 * (k + 1) = 2 * k + 2 := by omega
  rw [hmul] at h0 h1
  have hu1 : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (eulerFun (2 * k + 2)) ((2 * (k : ℝ) + 2) * eulerFun (2 * k + 1) x) x := by
    intro x _
    have h := hasDerivAt_eulerFun_succ (2 * k + 1) x
    have hc : ((2 * k + 1 + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 2 := by push_cast; ring
    rwa [show 2 * k + 1 + 1 = 2 * k + 2 by omega, hc] at h
  have hv1 : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ -Real.cos ((m : ℝ) * Real.pi * t) / ((m : ℝ) * Real.pi))
        (Real.sin ((m : ℝ) * Real.pi * x)) x :=
    fun x _ ↦ hasDerivAt_neg_cos_mul_div hmπ x
  have hu1_int : IntervalIntegrable
      (fun x ↦ (2 * (k : ℝ) + 2) * eulerFun (2 * k + 1) x) volume 0 1 :=
    (continuous_const.mul (continuous_eulerFun (2 * k + 1))).intervalIntegrable 0 1
  have hv1_int : IntervalIntegrable (fun x ↦ Real.sin ((m : ℝ) * Real.pi * x)) volume 0 1 :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu1 hv1 hu1_int hv1_int
  rw [h1, h0, zero_mul, zero_mul, sub_zero, zero_sub] at hibp1
  have hu2 : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (eulerFun (2 * k + 1)) ((2 * (k : ℝ) + 1) * eulerFun (2 * k) x) x := by
    intro x _
    have h := hasDerivAt_eulerFun_succ (2 * k) x
    have hc : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
    rwa [hc] at h
  have hv2 : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ Real.sin ((m : ℝ) * Real.pi * t) / ((m : ℝ) * Real.pi))
        (Real.cos ((m : ℝ) * Real.pi * x)) x :=
    fun x _ ↦ hasDerivAt_sin_mul_div hmπ x
  have hu2_int : IntervalIntegrable
      (fun x ↦ (2 * (k : ℝ) + 1) * eulerFun (2 * k) x) volume 0 1 :=
    (continuous_const.mul (continuous_eulerFun (2 * k))).intervalIntegrable 0 1
  have hv2_int : IntervalIntegrable (fun x ↦ Real.cos ((m : ℝ) * Real.pi * x)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu2 hv2 hu2_int hv2_int
  simp only [mul_one, mul_zero, Real.sin_nat_mul_pi, Real.sin_zero, zero_div, mul_zero,
    sub_zero, zero_sub] at hibp2
  have hmid1 : ∫ x in (0 : ℝ)..1, (2 * (k : ℝ) + 2) * eulerFun (2 * k + 1) x *
        (-Real.cos ((m : ℝ) * Real.pi * x) / ((m : ℝ) * Real.pi)) =
      -((2 * (k : ℝ) + 2) / ((m : ℝ) * Real.pi)) *
        ∫ x in (0 : ℝ)..1, eulerFun (2 * k + 1) x * Real.cos ((m : ℝ) * Real.pi * x) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ by ring
  have hmid2 : ∫ x in (0 : ℝ)..1, (2 * (k : ℝ) + 1) * eulerFun (2 * k) x *
        (Real.sin ((m : ℝ) * Real.pi * x) / ((m : ℝ) * Real.pi)) =
      ((2 * (k : ℝ) + 1) / ((m : ℝ) * Real.pi)) * eulerSinIntegral k m := by
    rw [eulerSinIntegral_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [eulerSinIntegral_def, hmul, hibp1, hmid1, hibp2, hmid2]
  ring

/-- Closed-form evaluation of `eulerSinIntegral`: for $k \in \mathbb{N}$ and $m \ge 1$,
$$I_{k,m} = \begin{cases}
\dfrac{2 (-1)^k (2k)!}{(m\pi)^{2k+1}}, & m \text{ odd}, \\
0, & m \text{ even}.
\end{cases}$$ -/
theorem lem_IkmEuler (k : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    eulerSinIntegral k m =
      if Odd m then 2 * (-1 : ℝ) ^ k * ((2 * k).factorial : ℝ) / ((m : ℝ) * Real.pi) ^ (2 * k + 1)
      else 0 := by
  have hmπ : (m : ℝ) * Real.pi ≠ 0 := by positivity
  induction k with
  | zero =>
    rw [eulerSinIntegral_zero_left hm]
    simp only [mul_zero, zero_add, pow_zero, pow_one, mul_one, Nat.factorial_zero, Nat.cast_one]
    split_ifs with hodd
    · rw [hodd.neg_one_pow]; norm_num
    · have hev : Even m := Nat.not_odd_iff_even.mp hodd
      rw [hev.neg_one_pow]; norm_num
  | succ k ih =>
    rw [eulerSinIntegral_succ_left k hm, ih]
    split_ifs with hodd
    · have hfac : ((2 * (k + 1)).factorial : ℝ) =
          (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        push_cast; ring
      have hpow : ((m : ℝ) * Real.pi) ^ (2 * (k + 1) + 1) =
          ((m : ℝ) * Real.pi) ^ 2 * ((m : ℝ) * Real.pi) ^ (2 * k + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hfac, hpow, pow_succ (-1 : ℝ) k]
      field_simp [hmπ]
    · rw [mul_zero]

/-- Explicit value of `eulerSinIntegral` at an odd index $2m + 1$. -/
theorem eulerSinIntegral_odd (k m : ℕ) :
    eulerSinIntegral k (2 * m + 1) =
      2 * (-1 : ℝ) ^ k * ((2 * k).factorial : ℝ) /
        ((2 * (m : ℝ) + 1) * Real.pi) ^ (2 * k + 1) := by
  have h := lem_IkmEuler k (m := 2 * m + 1) (by omega)
  rw [ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨m, rfl⟩ hnot] at h
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using h

/-- Vanishing of `eulerSinIntegral` at every even index $m$. -/
theorem eulerSinIntegral_even (k : ℕ) {m : ℕ} (hm : Even m) : eulerSinIntegral k m = 0 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · exact eulerSinIntegral_zero_right k
  · have h := lem_IkmEuler k (m := m) (Nat.pos_of_ne_zero hm0)
    rwa [ite_eq_right_iff.mpr fun hodd ↦ absurd hodd (Nat.not_odd_iff_even.mpr hm)] at h

end Section4Auxiliary

section Section4TrigArctanRL

/-! ### Trigonometric identity, arctangent series, and $C^1$ Riemann–Lebesgue limits -/

/-- Trigonometric telescoping identity for odd sine multiples:
$$\sin((2m + 1) t) = \frac{\sin((2m + 2) t) + \sin(2 m t)}{2 \cos t}$$
whenever $\cos t \ne 0$. -/
theorem sin_odd_mul_eq_add_div_two_cos (m : ℕ) (t : ℝ) (ht : Real.cos t ≠ 0) :
    Real.sin ((2 * (m : ℝ) + 1) * t) =
      (Real.sin ((2 * (m : ℝ) + 2) * t) + Real.sin ((2 * (m : ℝ)) * t)) / (2 * Real.cos t) := by
  have h1 : (2 * (m : ℝ) + 2) * t = (2 * (m : ℝ) + 1) * t + t := by ring
  have h2 : (2 * (m : ℝ)) * t = (2 * (m : ℝ) + 1) * t - t := by ring
  rw [h1, h2, Real.sin_add, Real.sin_sub]
  field_simp [ht]; ring

/-- Trigonometric telescoping identity for odd cosine multiples:
$$\cos((2m + 1) t) = \frac{\cos((2m + 2) t) + \cos(2 m t)}{2 \cos t}$$
whenever $\cos t \ne 0$. -/
theorem cos_odd_mul_eq_add_div_two_cos (m : ℕ) (t : ℝ) (ht : Real.cos t ≠ 0) :
    Real.cos ((2 * (m : ℝ) + 1) * t) =
      (Real.cos ((2 * (m : ℝ) + 2) * t) + Real.cos ((2 * (m : ℝ)) * t)) / (2 * Real.cos t) := by
  have h1 : (2 * (m : ℝ) + 2) * t = (2 * (m : ℝ) + 1) * t + t := by ring
  have h2 : (2 * (m : ℝ)) * t = (2 * (m : ℝ) + 1) * t - t := by ring
  rw [h1, h2, Real.cos_add, Real.cos_sub]
  field_simp [ht]; ring

/-- Corrected arctangent Taylor series on $\lvert t \rvert < 1$:
$$\arctan(t) = \sum_{m=0}^\infty \frac{(-1)^m}{2m + 1} t^{2m + 1}.$$ -/
theorem eq_arctan_series {t : ℝ} (ht : |t| < 1) :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) * t ^ (2 * m + 1)) (Real.arctan t) := by
  have h := Real.hasSum_arctan (x := t) (by simpa [Real.norm_eq_abs] using ht)
  refine h.congr_fun fun m ↦ ?_
  push_cast; ring

/-- Counterexample at $t = 1/2$ showing that $\arctan(t)$ does not equal the series
$\sum_{m=0}^\infty \frac{(-1)^m}{2m+1} t^m$ with exponent $m$ in place of $2m+1$:
$\arctan(1/2) \le 2/3 < 11/15 \le \sum_{m=0}^\infty \frac{(-1)^m}{2m+1} (1/2)^m$. -/
theorem arctan_paper_typo_counterexample :
    Real.arctan (1 / 2) ≠
        ∑' m : ℕ, (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) * (1 / 2 : ℝ) ^ m ∧
      ¬ HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) * (1 / 2 : ℝ) ^ m)
        (Real.arctan (1 / 2)) := by
  have hgeom4 : HasSum (fun m : ℕ ↦ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ m) (2 / 3 : ℝ) := by
    have h := (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (1 / 2 : ℝ)
    convert h using 1; norm_num
  have hle_atan : Real.arctan (1 / 2) ≤ 2 / 3 := by
    refine hasSum_le (fun m ↦ ?_) (eq_arctan_series (t := 1 / 2) (by norm_num)) hgeom4
    have hpow : (1 / 2 : ℝ) ^ (2 * m + 1) = (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ m := by
      rw [pow_succ', pow_mul]; norm_num
    have h1 : |(-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) * (1 / 2 : ℝ) ^ (2 * m + 1)| ≤
        (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ m := by
      rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity),
        abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hpow, one_div]
      refine mul_le_of_le_one_left (by positivity) ?_
      exact inv_le_one_of_one_le₀ (by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m])
    exact le_trans (le_abs_self _) h1
  let g : ℕ → ℝ := fun m ↦ (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) * (1 / 2 : ℝ) ^ m
  have hg_sum : Summable g := by
    refine Summable.of_norm_bounded
      (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).summable
      fun m ↦ ?_
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity), abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    refine mul_le_of_le_one_left (by positivity) ?_
    rw [one_div]
    exact inv_le_one_of_one_le₀ (by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m])
  have hshift := (hasSum_nat_add_iff' 2 (f := g)).mpr hg_sum.hasSum
  have htail_bound : HasSum (fun m : ℕ ↦ (1 / 5 : ℝ) * (1 / 2 : ℝ) ^ (m + 2)) (1 / 10 : ℝ) := by
    have h := (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (1 / 5 * (1 / 2 : ℝ) ^ 2)
    convert h using 1
    · ext m; rw [pow_add]; ring
    · norm_num
  have htail_le : ∑' m : ℕ, -g (m + 2) ≤ 1 / 10 := by
    refine hasSum_le (fun m ↦ ?_) hshift.neg.summable.hasSum htail_bound
    have h1 : |-g (m + 2)| ≤ (1 / 5 : ℝ) * (1 / 2 : ℝ) ^ (m + 2) := by
      dsimp only [g]
      rw [abs_neg, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (by positivity), abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [one_div, one_div]
      exact inv_anti₀ (by norm_num) (by push_cast; linarith)
    exact le_trans (le_abs_self _) h1
  have htsum_eq : ∑' m : ℕ, g m = (g 0 + g 1) - ∑' m : ℕ, -g (m + 2) := by
    rw [tsum_neg, sub_neg_eq_add, hshift.tsum_eq, Finset.sum_range_succ, Finset.sum_range_one]
    ring
  have hg01 : g 0 + g 1 = 5 / 6 := by
    dsimp only [g]; norm_num
  have hge_typo : 11 / 15 ≤ ∑' m : ℕ, g m := by
    rw [htsum_eq, hg01]; linarith
  have hne : Real.arctan (1 / 2) ≠ ∑' m : ℕ, g m := by linarith
  exact ⟨hne, fun h ↦ hne h.tsum_eq.symm⟩

/-- Leibniz alternating series for $\beta(1) = \pi/4$:
$\lim_{N \to \infty} \sum_{m=0}^{N-1} \frac{(-1)^m}{2m + 1} = \frac{\pi}{4}$. -/
theorem beta_one_eq_pi_div_four :
    Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1))
      atTop (𝓝 (Real.pi / 4)) :=
  Real.tendsto_sum_pi_div_four

/-- Partial-sum convergence of the arctangent power series on the half-open interval
$-1 < t \le 1$:
$$\lim_{N \to \infty} \sum_{m=0}^{N-1} \frac{(-1)^m}{2m + 1} t^{2m + 1} = \arctan(t).$$ -/
theorem eq_arctan_tendsto {t : ℝ} (ht1 : -1 < t) (ht2 : t ≤ 1) :
    Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) * t ^ (2 * m + 1))
      atTop (𝓝 (Real.arctan t)) := by
  rcases lt_or_eq_of_le ht2 with hlt | rfl
  · exact (eq_arctan_series (abs_lt.mpr ⟨ht1, hlt⟩)).tendsto_sum_nat
  · simpa only [one_pow, mul_one, Real.arctan_one] using beta_one_eq_pi_div_four

/-- Conditional summation form of $\beta(1) = \pi/4$. -/
theorem beta_one_hasSum_conditional :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1)) (Real.pi / 4)
      (SummationFilter.conditional ℕ) := by
  rw [HasSum, SummationFilter.conditional_filter_eq_map_range, Filter.tendsto_map'_iff]
  exact beta_one_eq_pi_div_four

/-- $C^1$ Riemann–Lebesgue lemma for sine: if $f$ has continuous derivative $f'$ on $[0, 1]$, then
$\lim_{R \to \infty} \int_0^1 f(x) \sin(R x)\,\mathrm{d}x = 0$. -/
theorem riemannLebesgue_sin_of_c1 {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hf' : ContinuousOn f' (Set.Icc (0 : ℝ) 1)) :
    Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..1, f x * Real.sin (R * x)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf'
  have hC0 : 0 ≤ C := le_trans (norm_nonneg (f' 0)) (hC 0 (by simp))
  have hf'_int : IntervalIntegrable f' volume 0 1 :=
    hf'.intervalIntegrable_of_Icc zero_le_one
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  let M : ℝ := ‖f 1‖ + ‖f 0‖ + C + 1
  have hM : 0 < M := by positivity
  refine ⟨M / ε + 1, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := by linarith [show 0 < M / ε from div_pos hM hε]
  have hR_ne : R ≠ 0 := hR_pos.ne'
  have hv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ -Real.cos (R * t) / R) (Real.sin (R * x)) x :=
    fun x _ ↦ hasDerivAt_neg_cos_mul_div hR_ne x
  have hv_int : IntervalIntegrable (fun x ↦ Real.sin (R * x)) volume 0 1 :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x hx ↦ hf x (by simpa [Set.uIcc_of_le zero_le_one] using hx)) hv hf'_int hv_int
  have hbound : ‖∫ x in (0 : ℝ)..1, f' x * (-Real.cos (R * x) / R)‖ ≤ C / R := by
    have hnorm : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
        ‖f' x * (-Real.cos (R * x) / R)‖ ≤ C / R := fun x hx ↦ by
      rw [norm_mul, norm_div, norm_neg,
        show ‖R‖ = R from (Real.norm_eq_abs R).trans (abs_of_pos hR_pos),
        Real.norm_eq_abs (Real.cos (R * x)), mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ hR_pos.le
      calc ‖f' x‖ * |Real.cos (R * x)|
          ≤ ‖f' x‖ * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (norm_nonneg _)
        _ = ‖f' x‖ := mul_one _
        _ ≤ C := hC x ⟨hx.1.le, hx.2⟩
    simpa only [sub_zero, abs_one, mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        fun x hx ↦ hnorm x (by simpa [Set.uIoc_of_le zero_le_one] using hx)
  rw [hibp, Real.dist_eq, sub_zero]
  have hnorm_tot :
      ‖f 1 * (-Real.cos (R * 1) / R) - f 0 * (-Real.cos (R * 0) / R) -
          ∫ x in (0 : ℝ)..1, f' x * (-Real.cos (R * x) / R)‖ ≤
        (|f 1| + |f 0| + C) / R := by
    have h1 : ‖f 1 * (-Real.cos (R * 1) / R)‖ ≤ |f 1| / R := by
      simp only [norm_mul, norm_div, norm_neg, Real.norm_eq_abs, abs_of_pos hR_pos,
        mul_div_assoc']
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) hR_pos.le
    have h0 : ‖f 0 * (-Real.cos (R * 0) / R)‖ ≤ |f 0| / R := by
      simp only [norm_mul, norm_div, norm_neg, Real.norm_eq_abs, abs_of_pos hR_pos,
        mul_div_assoc']
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) hR_pos.le
    have htri := norm_sub_le (f 1 * (-Real.cos (R * 1) / R) - f 0 * (-Real.cos (R * 0) / R))
      (∫ x in (0 : ℝ)..1, f' x * (-Real.cos (R * x) / R))
    have htri2 := norm_sub_le (f 1 * (-Real.cos (R * 1) / R)) (f 0 * (-Real.cos (R * 0) / R))
    linarith [show (|f 1| + |f 0| + C) / R = |f 1| / R + |f 0| / R + C / R by ring]
  have hlt : (|f 1| + |f 0| + C) / R < ε := by
    rw [div_lt_iff₀ hR_pos]
    have hMR : M < R * ε := by
      calc M = (M / ε) * ε := by field_simp [hε.ne']
        _ < R * ε := by gcongr; linarith
    have hle : |f 1| + |f 0| + C ≤ M := by
      dsimp only [M]; simp only [Real.norm_eq_abs]; linarith
    linarith
  exact lt_of_le_of_lt (by simpa only [Real.norm_eq_abs] using hnorm_tot) hlt

/-- $C^1$ Riemann–Lebesgue lemma for cosine: if $f$ has continuous derivative $f'$ on $[0, 1]$,
then $\lim_{R \to \infty} \int_0^1 f(x) \cos(R x)\,\mathrm{d}x = 0$. -/
theorem riemannLebesgue_cos_of_c1 {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hf' : ContinuousOn f' (Set.Icc (0 : ℝ) 1)) :
    Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..1, f x * Real.cos (R * x)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf'
  have hC0 : 0 ≤ C := le_trans (norm_nonneg (f' 0)) (hC 0 (by simp))
  have hf'_int : IntervalIntegrable f' volume 0 1 :=
    hf'.intervalIntegrable_of_Icc zero_le_one
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  let M : ℝ := ‖f 1‖ + ‖f 0‖ + C + 1
  have hM : 0 < M := by positivity
  refine ⟨M / ε + 1, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := by linarith [show 0 < M / ε from div_pos hM hε]
  have hR_ne : R ≠ 0 := hR_pos.ne'
  have hv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ Real.sin (R * t) / R) (Real.cos (R * x)) x :=
    fun x _ ↦ hasDerivAt_sin_mul_div hR_ne x
  have hv_int : IntervalIntegrable (fun x ↦ Real.cos (R * x)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x hx ↦ hf x (by simpa [Set.uIcc_of_le zero_le_one] using hx)) hv hf'_int hv_int
  have hbound : ‖∫ x in (0 : ℝ)..1, f' x * (Real.sin (R * x) / R)‖ ≤ C / R := by
    have hnorm : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
        ‖f' x * (Real.sin (R * x) / R)‖ ≤ C / R := fun x hx ↦ by
      rw [norm_mul, norm_div,
        show ‖R‖ = R from (Real.norm_eq_abs R).trans (abs_of_pos hR_pos),
        Real.norm_eq_abs (Real.sin (R * x)), mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ hR_pos.le
      calc ‖f' x‖ * |Real.sin (R * x)|
          ≤ ‖f' x‖ * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (norm_nonneg _)
        _ = ‖f' x‖ := mul_one _
        _ ≤ C := hC x ⟨hx.1.le, hx.2⟩
    simpa only [sub_zero, abs_one, mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        fun x hx ↦ hnorm x (by simpa [Set.uIoc_of_le zero_le_one] using hx)
  rw [hibp, Real.dist_eq, sub_zero]
  have hnorm_tot :
      ‖f 1 * (Real.sin (R * 1) / R) - f 0 * (Real.sin (R * 0) / R) -
          ∫ x in (0 : ℝ)..1, f' x * (Real.sin (R * x) / R)‖ ≤
        (|f 1| + |f 0| + C) / R := by
    have h1 : ‖f 1 * (Real.sin (R * 1) / R)‖ ≤ |f 1| / R := by
      simp only [norm_mul, norm_div, Real.norm_eq_abs, abs_of_pos hR_pos, mul_div_assoc']
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)) hR_pos.le
    have h0 : ‖f 0 * (Real.sin (R * 0) / R)‖ ≤ |f 0| / R := by
      simp only [norm_mul, norm_div, Real.norm_eq_abs, abs_of_pos hR_pos, mul_div_assoc']
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)) hR_pos.le
    have htri := norm_sub_le (f 1 * (Real.sin (R * 1) / R) - f 0 * (Real.sin (R * 0) / R))
      (∫ x in (0 : ℝ)..1, f' x * (Real.sin (R * x) / R))
    have htri2 := norm_sub_le (f 1 * (Real.sin (R * 1) / R)) (f 0 * (Real.sin (R * 0) / R))
    linarith [show (|f 1| + |f 0| + C) / R = |f 1| / R + |f 0| / R + C / R by ring]
  have hlt : (|f 1| + |f 0| + C) / R < ε := by
    rw [div_lt_iff₀ hR_pos]
    have hMR : M < R * ε := by
      calc M = (M / ε) * ε := by field_simp [hε.ne']
        _ < R * ε := by gcongr; linarith
    have hle : |f 1| + |f 0| + C ≤ M := by
      dsimp only [M]; simp only [Real.norm_eq_abs]; linarith
    linarith
  exact lt_of_le_of_lt (by simpa only [Real.norm_eq_abs] using hnorm_tot) hlt

end Section4TrigArctanRL

section Section4BetaOdd

/-! ### Closed-form evaluation of $\beta(2k+1)$ -/

private noncomputable def cosPi (x : ℝ) : ℝ := Real.cos (Real.pi * x)

private lemma cosPi_half : cosPi (1 / 2) = 0 := by
  rw [cosPi, mul_one_div, Real.cos_pi_div_two]

private lemma analyticAt_cosPi (x : ℝ) : AnalyticAt ℝ cosPi x :=
  Real.analyticAt_cos.comp (analyticAt_const.mul analyticAt_id)

private lemma cosPi_ne_zero_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hx' : x ≠ 1 / 2) :
    cosPi x ≠ 0 := by
  intro hzero
  rw [cosPi, Real.cos_eq_zero_iff] at hzero
  rcases hzero with ⟨m, hm⟩
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h2x : 2 * x = 2 * (m : ℝ) + 1 := by
    have hmul := congr_arg (fun y ↦ 2 * y / Real.pi) hm
    field_simp [hpi] at hmul
    exact hmul
  have hm0 : m = 0 := by
    have h0 : (0 : ℝ) ≤ 2 * (m : ℝ) + 1 := by linarith [hx.1]
    have h2 : 2 * (m : ℝ) + 1 ≤ 2 := by linarith [hx.2]
    have h0Z : (0 : ℤ) ≤ 2 * m + 1 := by exact_mod_cast h0
    have h2Z : 2 * m + 1 ≤ 2 := by exact_mod_cast h2
    omega
  subst hm0
  push_cast at h2x
  apply hx'
  linarith

private lemma dslope_cosPi_half : dslope cosPi (1 / 2) (1 / 2) = -Real.pi := by
  rw [dslope_same]
  have hd : HasDerivAt cosPi (-Real.pi) (1 / 2) := by
    have h := ((hasDerivAt_id (1 / 2 : ℝ)).const_mul Real.pi).cos
    dsimp only [id] at h
    have hv : -Real.sin (Real.pi * (1 / 2)) * (Real.pi * 1) = -Real.pi := by
      rw [mul_one_div, Real.sin_pi_div_two]; ring
    rwa [hv] at h
  exact hd.deriv

private lemma dslope_cosPi_ne_zero_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    dslope cosPi (1 / 2) x ≠ 0 := by
  rcases eq_or_ne x (1 / 2) with rfl | hx'
  · rw [dslope_cosPi_half]; exact neg_ne_zero.mpr Real.pi_ne_zero
  · rw [dslope_of_ne _ hx', slope_def_field, cosPi_half, sub_zero]
    exact div_ne_zero (cosPi_ne_zero_of_mem_Icc hx hx') (sub_ne_zero.mpr hx')

private noncomputable def eulerCentered (k : ℕ) (x : ℝ) : ℝ :=
  eulerFun (2 * k) x - eulerFun (2 * k) (1 / 2)

private lemma eulerCentered_half (k : ℕ) : eulerCentered k (1 / 2) = 0 := sub_self _

private noncomputable def eulerDivTwoCos (k : ℕ) (x : ℝ) : ℝ :=
  dslope (eulerCentered k) (1 / 2) x / (2 * dslope cosPi (1 / 2) x)

private lemma eulerDivTwoCos_eq_of_ne (k : ℕ) {x : ℝ} (hx : x ≠ 1 / 2) :
    eulerDivTwoCos k x = eulerCentered k x / (2 * cosPi x) := by
  rw [eulerDivTwoCos, dslope_of_ne _ hx, dslope_of_ne _ hx, slope_def_field, slope_def_field,
    eulerCentered_half, cosPi_half, sub_zero, sub_zero, mul_div_assoc',
    div_eq_mul_inv (eulerCentered k x), div_eq_mul_inv (2 * cosPi x),
    mul_div_mul_right _ _ (inv_ne_zero (sub_ne_zero.mpr hx))]

private lemma analyticAt_eulerDivTwoCos (k : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    AnalyticAt ℝ (eulerDivTwoCos k) x := by
  have hnum : AnalyticAt ℝ (dslope (eulerCentered k) (1 / 2)) x :=
    ((analyticAt_eulerFun (2 * k) x).sub analyticAt_const).dslope (1 / 2)
  have hden : AnalyticAt ℝ (fun y ↦ 2 * dslope cosPi (1 / 2) y) x :=
    analyticAt_const.mul ((analyticAt_cosPi x).dslope (1 / 2))
  have hne : 2 * dslope cosPi (1 / 2) x ≠ 0 :=
    mul_ne_zero two_ne_zero (dslope_cosPi_ne_zero_of_mem_Icc hx)
  exact hnum.div hden hne

private lemma tendsto_eulerDivTwoCos_sin (k : ℕ) :
    Tendsto (fun N : ℕ ↦
        ∫ x in (0 : ℝ)..1, eulerDivTwoCos k x * Real.sin ((2 * (N : ℝ)) * Real.pi * x))
      atTop (𝓝 0) := by
  have hf : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (eulerDivTwoCos k) (deriv (eulerDivTwoCos k) x) x :=
    fun x hx ↦ (analyticAt_eulerDivTwoCos k x hx).differentiableAt.hasDerivAt
  have hf' : ContinuousOn (deriv (eulerDivTwoCos k)) (Set.Icc (0 : ℝ) 1) :=
    fun x hx ↦ (analyticAt_eulerDivTwoCos k x hx).deriv.continuousAt.continuousWithinAt
  have hrl := riemannLebesgue_sin_of_c1 hf hf'
  have hR : Tendsto (fun N : ℕ ↦ 2 * (N : ℝ) * Real.pi) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_mul_const Real.pi_pos
  exact (hrl.comp hR).congr fun N ↦ by dsimp only [Function.comp_apply]

private lemma continuousOn_eulerDivTwoCos (k : ℕ) :
    ContinuousOn (eulerDivTwoCos k) (Set.Icc 0 1) :=
  fun x hx ↦ (analyticAt_eulerDivTwoCos k x hx).continuousAt.continuousWithinAt

/-- Partial-sum convergence of $\beta(2k+1)$ for all $k \in \mathbb{N}$ (including $k = 0$):
$$\lim_{N \to \infty} \sum_{m=0}^{N-1} \frac{(-1)^m}{(2m+1)^{2k+1}} =
\frac{(-1)^k \pi^{2k+1}}{2^{2k+2} (2k)!} E_{2k}.$$ -/
theorem eq_sumeuler_tendsto (k : ℕ) :
    Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) ^ (2 * k + 1))
      atTop
      (𝓝 ((-1 : ℝ) ^ k * Real.pi ^ (2 * k + 1) /
        (2 ^ (2 * k + 2) * ((2 * k).factorial : ℝ)) * (eulerNumber (2 * k) : ℝ))) := by
  let a : ℕ → ℝ := fun m ↦
    ∫ x in (0 : ℝ)..1, eulerDivTwoCos k x * Real.sin ((2 * (m : ℝ)) * Real.pi * x)
  let I' : ℕ → ℝ := fun m ↦
    ∫ x in (0 : ℝ)..1, eulerCentered k x * Real.sin ((2 * (m : ℝ) + 1) * Real.pi * x)
  have hI'_split (m : ℕ) :
      I' m = eulerSinIntegral k (2 * m + 1) -
        2 * eulerFun (2 * k) (1 / 2) / ((2 * (m : ℝ) + 1) * Real.pi) := by
    have hf_int : IntervalIntegrable
        (fun x ↦ eulerFun (2 * k) x * Real.sin ((2 * (m : ℝ) + 1) * Real.pi * x)) volume 0 1 :=
      ((continuous_eulerFun (2 * k)).mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 1
    have hg_int : IntervalIntegrable
        (fun x ↦ eulerFun (2 * k) (1 / 2) * Real.sin ((2 * (m : ℝ) + 1) * Real.pi * x))
        volume 0 1 :=
      (continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 1
    have hsin_int : ∫ x in (0 : ℝ)..1, Real.sin ((2 * (m : ℝ) + 1) * Real.pi * x) =
        2 / ((2 * (m : ℝ) + 1) * Real.pi) := by
      have h := eulerSinIntegral_zero_left (m := 2 * m + 1) (by omega)
      rw [eulerSinIntegral_def, mul_zero] at h
      simp only [eulerFun_zero, one_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_one] at h
      rw [h, Odd.neg_one_pow ⟨m, rfl⟩]
      ring
    calc I' m
        = ∫ x in (0 : ℝ)..1,
            (eulerFun (2 * k) x * Real.sin ((2 * (m : ℝ) + 1) * Real.pi * x) -
              eulerFun (2 * k) (1 / 2) * Real.sin ((2 * (m : ℝ) + 1) * Real.pi * x)) :=
          intervalIntegral.integral_congr fun x _ ↦ by dsimp only [eulerCentered]; ring
      _ = eulerSinIntegral k (2 * m + 1) -
            eulerFun (2 * k) (1 / 2) * ∫ x in (0 : ℝ)..1,
              Real.sin ((2 * (m : ℝ) + 1) * Real.pi * x) := by
          rw [intervalIntegral.integral_sub hf_int hg_int, eulerSinIntegral_def,
            intervalIntegral.integral_const_mul]
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      _ = eulerSinIntegral k (2 * m + 1) -
            2 * eulerFun (2 * k) (1 / 2) / ((2 * (m : ℝ) + 1) * Real.pi) := by
          rw [hsin_int]; ring
  have hI'_tel (m : ℕ) : I' m = a (m + 1) + a m := by
    have ha_int (j : ℕ) : IntervalIntegrable
        (fun x ↦ eulerDivTwoCos k x * Real.sin ((2 * (j : ℝ)) * Real.pi * x)) volume 0 1 :=
      ((continuousOn_eulerDivTwoCos k).mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id)).continuousOn).intervalIntegrable_of_Icc zero_le_one
    have hae : ∀ᵐ x ∂volume, x ∈ Set.uIoc (0 : ℝ) 1 →
        eulerCentered k x * Real.sin ((2 * (m : ℝ) + 1) * Real.pi * x) =
          eulerDivTwoCos k x * Real.sin ((2 * ((m + 1 : ℕ) : ℝ)) * Real.pi * x) +
            eulerDivTwoCos k x * Real.sin ((2 * (m : ℝ)) * Real.pi * x) := by
      have hcompl : (({(1 / 2 : ℝ)}ᶜ : Set ℝ)) ∈ ae volume := by
        rw [mem_ae_iff, compl_compl, Real.volume_singleton]
      filter_upwards [hcompl] with x hx hmem
      rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
      rw [Set.uIoc_of_le zero_le_one, Set.mem_Ioc] at hmem
      have hne : Real.cos (Real.pi * x) ≠ 0 :=
        cosPi_ne_zero_of_mem_Icc ⟨hmem.1.le, hmem.2⟩ hx
      have htrig := sin_odd_mul_eq_add_div_two_cos m (Real.pi * x) hne
      have h2m2 : 2 * ((m + 1 : ℕ) : ℝ) * Real.pi * x =
          (2 * (m : ℝ) + 2) * (Real.pi * x) := by push_cast; ring
      have h2m1 : (2 * (m : ℝ) + 1) * Real.pi * x = (2 * (m : ℝ) + 1) * (Real.pi * x) := by ring
      have h2m0 : 2 * (m : ℝ) * Real.pi * x = (2 * (m : ℝ)) * (Real.pi * x) := by ring
      rw [h2m2, h2m1, h2m0, htrig, eulerDivTwoCos_eq_of_ne k hx]
      dsimp only [cosPi]
      field_simp [hne]
    calc I' m
        = ∫ x in (0 : ℝ)..1,
            (eulerDivTwoCos k x * Real.sin ((2 * ((m + 1 : ℕ) : ℝ)) * Real.pi * x) +
              eulerDivTwoCos k x * Real.sin ((2 * (m : ℝ)) * Real.pi * x)) :=
          intervalIntegral.integral_congr_ae hae
      _ = a (m + 1) + a m := intervalIntegral.integral_add (ha_int (m + 1)) (ha_int m)
  have hsum_I' (N : ℕ) :
      ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m * I' m = -((-1 : ℝ) ^ N * a N) := by
    let b : ℕ → ℝ := fun m ↦ (-1 : ℝ) ^ m * a m
    have hb0 : b 0 = 0 := by simp [b, a]
    have hstep (m : ℕ) : (-1 : ℝ) ^ m * I' m = b m - b (m + 1) := by
      rw [hI'_tel m]; dsimp only [b]; rw [pow_succ (-1 : ℝ) m]; ring
    simp_rw [hstep]
    rw [Finset.sum_range_sub' b N, hb0, zero_sub]
  have hlim_I' :
      Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m * I' m) atTop (𝓝 0) := by
    simp_rw [hsum_I']
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have ha_norm : Tendsto (fun N : ℕ ↦ ‖a N‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_eulerDivTwoCos_sin k)
    refine ha_norm.congr fun N ↦ ?_
    simp [a, norm_mul, Real.norm_eq_abs]
  let S : ℕ → ℝ := fun N ↦ ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1)
  have hsum_rel (N : ℕ) :
      ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m * eulerSinIntegral k (2 * m + 1) =
        (∑ m ∈ Finset.range N, (-1 : ℝ) ^ m * I' m) +
          (2 * eulerFun (2 * k) (1 / 2) / Real.pi) * S N := by
    dsimp only [S]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hI'_split m, mul_comm (2 * (m : ℝ) + 1) Real.pi, ← div_div]
    ring
  have hlim_eulerSin :
      Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m * eulerSinIntegral k (2 * m + 1))
        atTop (𝓝 (eulerFun (2 * k) (1 / 2) / 2)) := by
    have hleib := (beta_one_eq_pi_div_four.const_mul (2 * eulerFun (2 * k) (1 / 2) / Real.pi))
    have hcomb := hlim_I'.add hleib
    have hval : 2 * eulerFun (2 * k) (1 / 2) / Real.pi * (Real.pi / 4) =
        eulerFun (2 * k) (1 / 2) / 2 := by
      field_simp [Real.pi_ne_zero]; ring
    rw [zero_add, hval] at hcomb
    exact hcomb.congr (fun N ↦ (hsum_rel N).symm)
  let c : ℝ := 2 * (-1 : ℝ) ^ k * ((2 * k).factorial : ℝ) / Real.pi ^ (2 * k + 1)
  have hc : c ≠ 0 := by
    dsimp only [c]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero k (by norm_num)))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k))))
      (pow_ne_zero (2 * k + 1) Real.pi_ne_zero)
  have hterm_eq (N : ℕ) :
      ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) ^ (2 * k + 1) =
        c⁻¹ * ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m * eulerSinIntegral k (2 * m + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [eulerSinIntegral_odd, mul_pow]
    dsimp only [c]
    field_simp [hc, Real.pi_ne_zero]
  have htarget :
      c⁻¹ * (eulerFun (2 * k) (1 / 2) / 2) =
        (-1 : ℝ) ^ k * Real.pi ^ (2 * k + 1) /
          (2 ^ (2 * k + 2) * ((2 * k).factorial : ℝ)) * (eulerNumber (2 * k) : ℝ) := by
    rw [eulerNumber_cast_real (2 * k)]
    dsimp only [c]
    have hpow2 : (2 : ℝ) ^ (2 * k + 2) = 4 * (2 : ℝ) ^ (2 * k) := by
      rw [pow_add]; norm_num; ring
    have hfac : ((2 * k).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k))
    have hpi : Real.pi ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
    have h2pow : (2 : ℝ) ^ (2 * k) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hneg_ne : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    have hneg : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    rw [hpow2]
    field_simp [hfac, hpi, h2pow, hneg_ne]
    rw [hneg]; ring
  simpa only [hterm_eq, htarget] using hlim_eulerSin.const_mul c⁻¹

/-- Conditional summation form of $\beta(2k+1)$ for all $k \in \mathbb{N}$. -/
theorem eq_sumeuler_conditional (k : ℕ) :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) ^ (2 * k + 1))
      ((-1 : ℝ) ^ k * Real.pi ^ (2 * k + 1) /
        (2 ^ (2 * k + 2) * ((2 * k).factorial : ℝ)) * (eulerNumber (2 * k) : ℝ))
      (SummationFilter.conditional ℕ) := by
  rw [HasSum, SummationFilter.conditional_filter_eq_map_range, Filter.tendsto_map'_iff]
  exact eq_sumeuler_tendsto k

/-- Closed-form evaluation of $\beta(2k+1)$ for all positive integers $k \ge 1$:
$$\sum_{m=0}^\infty \frac{(-1)^m}{(2m + 1)^{2k + 1}} =
\frac{(-1)^k \pi^{2k + 1}}{2^{2k + 2} (2k)!} E_{2k}.$$ -/
theorem teo_beta2k_add_one {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) ^ (2 * k + 1))
      ((-1 : ℝ) ^ k * Real.pi ^ (2 * k + 1) /
        (2 ^ (2 * k + 2) * ((2 * k).factorial : ℝ)) * (eulerNumber (2 * k) : ℝ)) := by
  have hs : Summable (fun m : ℕ ↦ ‖(-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) ^ (2 * k + 1)‖) := by
    have hp : (1 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < 2 * k + 1)
    have hnat : Summable (fun m : ℕ ↦ 1 / (m : ℝ) ^ ((2 * k + 1 : ℕ) : ℝ)) :=
      Real.summable_one_div_nat_rpow.mpr hp
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      ((summable_nat_add_iff 1).mpr hnat)
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity), Real.rpow_natCast, one_div, one_div]
    refine inv_anti₀ (by positivity) ?_
    have hge : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) + 1 := by push_cast; linarith
    exact pow_le_pow_left₀ (by positivity) hge _
  exact (hasSum_iff_tendsto_nat_of_summable_norm hs).mpr (eq_sumeuler_tendsto k)

/-- Unified `dirichletBeta` formula for all $k \in \mathbb{N}$ (including $k = 0$):
$$\beta(2k+1) = \frac{(-1)^k \pi^{2k+1}}{2^{2k+2} (2k)!} E_{2k}.$$ -/
theorem eq_sumeuler_dirichletBeta (k : ℕ) :
    dirichletBeta (2 * k + 1) =
      (((-1 : ℝ) ^ k * Real.pi ^ (2 * k + 1) /
        (2 ^ (2 * k + 2) * ((2 * k).factorial : ℝ)) * (eulerNumber (2 * k) : ℝ) : ℝ) : ℂ) := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with h0 | hk
  · obtain rfl : k = 0 := h0.symm
    simp only [mul_zero, zero_add, Nat.cast_zero, pow_zero, one_mul, pow_one,
      Nat.factorial_zero, Nat.cast_one, mul_one, eulerNumber_zero, Rat.cast_one]
    rw [show (2 : ℝ) ^ 2 = 4 by norm_num, dirichletBeta_one, Complex.ofReal_div,
      Complex.ofReal_ofNat]
  · have hk1 : 1 ≤ k := hk
    have hn : 2 ≤ 2 * k + 1 := by omega
    obtain ⟨hR, hC⟩ := hasSum_dirichletBeta_natCast hn
    have heq := (teo_beta2k_add_one hk1).unique hR
    have hcast : (2 * (k : ℂ) + 1) = ((2 * k + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hcast, ← hC, ← heq]

end Section4BetaOdd

section Section4BetaEvenRemark

/-! ### Auxiliary cosine integrals $J_{k,m}$ and the even-beta integral formula -/

/-- Auxiliary cosine integral $J_{k,m} = \int_0^1 E_{2k+1}(x) \cos(m \pi x)\,\mathrm{d}x$. -/
noncomputable def eulerCosIntegral (k m : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, eulerFun (2 * k + 1) x * Real.cos ((m : ℝ) * Real.pi * x)

/-- Definitional formula for `eulerCosIntegral`. -/
theorem eulerCosIntegral_def (k m : ℕ) :
    eulerCosIntegral k m =
      ∫ x in (0 : ℝ)..1, eulerFun (2 * k + 1) x * Real.cos ((m : ℝ) * Real.pi * x) := rfl

/-- For $m = 0$, $J_{k,0} = \int_0^1 E_{2k+1}(x)\,\mathrm{d}x = 0$ for all $k \in \mathbb{N}$. -/
@[simp]
theorem eulerCosIntegral_zero_right (k : ℕ) : eulerCosIntegral k 0 = 0 := by
  have hk1 : 1 ≤ k + 1 := by omega
  have h0 := eulerFun_two_mul_eval_zero hk1
  have h1 := eulerFun_two_mul_eval_one hk1
  have hmul : 2 * (k + 1) = 2 * k + 2 := by omega
  rw [hmul] at h0 h1
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ eulerFun (2 * k + 2) t / (2 * (k : ℝ) + 2))
        (eulerFun (2 * k + 1) x) x := by
    intro x _
    have h := (hasDerivAt_eulerFun_succ (2 * k + 1) x).div_const (2 * (k : ℝ) + 2)
    have hc : ((2 * k + 1 + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 2 := by push_cast; ring
    have hne : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
    rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega] at h
    have hd_eq : ((2 * k + 2 : ℕ) : ℝ) * eulerFun (2 * k + 1) x / (2 * (k : ℝ) + 2) =
        eulerFun (2 * k + 1) x := by
      have hc' : ((2 * k + 2 : ℕ) : ℝ) = 2 * (k : ℝ) + 2 := by push_cast; ring
      rw [hc', mul_div_cancel_left₀ _ hne]
    rwa [hd_eq] at h
  have hint : IntervalIntegrable (eulerFun (2 * k + 1)) volume 0 1 :=
    (continuous_eulerFun (2 * k + 1)).intervalIntegrable 0 1
  rw [eulerCosIntegral_def]
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, h1, h0, zero_div, sub_self]

/-- Single integration by parts relating `eulerCosIntegral` to `eulerSinIntegral` for $m \ge 1$:
$J_{k,m} = -\frac{2k + 1}{m \pi} I_{k,m}$. -/
theorem eulerCosIntegral_eq_mul_eulerSinIntegral (k : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    eulerCosIntegral k m =
      -((2 * (k : ℝ) + 1) / ((m : ℝ) * Real.pi)) * eulerSinIntegral k m := by
  have hmπ : (m : ℝ) * Real.pi ≠ 0 := by positivity
  have hu : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (eulerFun (2 * k + 1)) ((2 * (k : ℝ) + 1) * eulerFun (2 * k) x) x := by
    intro x _
    have h := hasDerivAt_eulerFun_succ (2 * k) x
    have hc : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
    rwa [hc] at h
  have hv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ Real.sin ((m : ℝ) * Real.pi * t) / ((m : ℝ) * Real.pi))
        (Real.cos ((m : ℝ) * Real.pi * x)) x :=
    fun x _ ↦ hasDerivAt_sin_mul_div hmπ x
  have hu_int : IntervalIntegrable (fun x ↦ (2 * (k : ℝ) + 1) * eulerFun (2 * k) x) volume 0 1 :=
    (continuous_const.mul (continuous_eulerFun (2 * k))).intervalIntegrable 0 1
  have hv_int : IntervalIntegrable (fun x ↦ Real.cos ((m : ℝ) * Real.pi * x)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu_int hv_int
  simp only [mul_one, mul_zero, Real.sin_nat_mul_pi, Real.sin_zero, zero_div, mul_zero,
    sub_zero, zero_sub] at hibp
  rw [eulerCosIntegral_def, hibp, eulerSinIntegral_def, neg_mul, neg_inj,
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun x _ ↦ by ring

/-- Closed-form evaluation of `eulerCosIntegral`: for $k, m \in \mathbb{N}$,
$$J_{k,m} = \begin{cases}
\dfrac{-((-1)^k) \cdot 2 (2k + 1)!}{(m \pi)^{2k + 2}}, & m \text{ odd}, \\
0, & m \text{ even}.
\end{cases}$$ -/
theorem lem_JkmEuler (k m : ℕ) :
    eulerCosIntegral k m =
      if Odd m then
        -((-1 : ℝ) ^ k) * 2 * ((2 * k + 1).factorial : ℝ) / ((m : ℝ) * Real.pi) ^ (2 * k + 2)
      else 0 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    rw [eulerCosIntegral_eq_mul_eulerSinIntegral k hm, lem_IkmEuler k hm]
    split_ifs with hodd
    · have hfac : ((2 * k + 1).factorial : ℝ) =
          (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hpow : ((m : ℝ) * Real.pi) ^ (2 * k + 2) =
          ((m : ℝ) * Real.pi) * ((m : ℝ) * Real.pi) ^ (2 * k + 1) := by
        rw [pow_succ']
      rw [hfac, hpow]
      have hmπ : (m : ℝ) * Real.pi ≠ 0 := by positivity
      field_simp [hmπ]
    · rw [mul_zero]

/-- Explicit value of `eulerCosIntegral` at an odd index $2m + 1$. -/
theorem eulerCosIntegral_odd (k m : ℕ) :
    eulerCosIntegral k (2 * m + 1) =
      -((-1 : ℝ) ^ k) * 2 * ((2 * k + 1).factorial : ℝ) /
        ((2 * (m : ℝ) + 1) * Real.pi) ^ (2 * k + 2) := by
  have h := lem_JkmEuler k (2 * m + 1)
  rw [ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨m, rfl⟩ hnot] at h
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using h

private noncomputable def eulerOddDivCos (k : ℕ) (x : ℝ) : ℝ :=
  dslope (eulerFun (2 * k + 1)) (1 / 2) x / dslope cosPi (1 / 2) x

private lemma eulerOddDivCos_eq_of_ne (k : ℕ) {x : ℝ} (hx : x ≠ 1 / 2) :
    eulerOddDivCos k x = eulerFun (2 * k + 1) x / cosPi x := by
  rw [eulerOddDivCos, dslope_of_ne _ hx, dslope_of_ne _ hx, slope_def_field, slope_def_field,
    eulerFun_two_mul_add_one_half, cosPi_half, sub_zero, sub_zero,
    div_eq_mul_inv (eulerFun (2 * k + 1) x), div_eq_mul_inv (cosPi x),
    mul_div_mul_right _ _ (inv_ne_zero (sub_ne_zero.mpr hx))]

private lemma analyticAt_eulerOddDivCos (k : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    AnalyticAt ℝ (eulerOddDivCos k) x :=
  ((analyticAt_eulerFun (2 * k + 1) x).dslope (1 / 2)).div
    ((analyticAt_cosPi x).dslope (1 / 2)) (dslope_cosPi_ne_zero_of_mem_Icc hx)

private lemma continuousOn_eulerOddDivCos (k : ℕ) :
    ContinuousOn (eulerOddDivCos k) (Set.Icc 0 1) :=
  fun x hx ↦ (analyticAt_eulerOddDivCos k x hx).continuousAt.continuousWithinAt

/-- The quotient $E_{2k+1}(x) / \cos(\pi x)$ is interval integrable on $[0, 1]$ for every
$k \in \mathbb{N}$ (its removable singularity at $x = 1/2$ matches a real-analytic function). -/
theorem intervalIntegrable_eulerFun_two_mul_add_one_div_cos (k : ℕ) :
    IntervalIntegrable (fun x ↦ eulerFun (2 * k + 1) x / Real.cos (Real.pi * x)) volume 0 1 := by
  have hint : IntervalIntegrable (eulerOddDivCos k) volume 0 1 :=
    (continuousOn_eulerOddDivCos k).intervalIntegrable_of_Icc zero_le_one
  refine hint.congr_ae ?_
  have hcompl : (({(1 / 2 : ℝ)}ᶜ : Set ℝ)) ∈ ae volume := by
    rw [mem_ae_iff, compl_compl, Real.volume_singleton]
  filter_upwards [ae_restrict_of_ae hcompl] with x hx
  rw [Set.mem_singleton_iff] at hx
  exact eulerOddDivCos_eq_of_ne k hx

private lemma tendsto_eulerOddDivCos_cos (k : ℕ) :
    Tendsto (fun N : ℕ ↦
        ∫ x in (0 : ℝ)..1, (eulerOddDivCos k x / 2) * Real.cos ((2 * (N : ℝ)) * Real.pi * x))
      atTop (𝓝 0) := by
  have hf : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ eulerOddDivCos k t / 2) (deriv (eulerOddDivCos k) x / 2) x :=
    fun x hx ↦ ((analyticAt_eulerOddDivCos k x hx).differentiableAt.hasDerivAt).div_const 2
  have hf' : ContinuousOn (fun x ↦ deriv (eulerOddDivCos k) x / 2) (Set.Icc (0 : ℝ) 1) :=
    fun x hx ↦
      ((analyticAt_eulerOddDivCos k x hx).deriv.continuousAt.div_const 2).continuousWithinAt
  have hrl := riemannLebesgue_cos_of_c1 hf hf'
  have hR : Tendsto (fun N : ℕ ↦ 2 * (N : ℝ) * Real.pi) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_mul_const Real.pi_pos
  exact (hrl.comp hR).congr fun N ↦ by dsimp only [Function.comp_apply]

/-- Integral representation for $\beta(2k+2)$ ($k \in \mathbb{N}$):
$$\sum_{m=0}^\infty \frac{(-1)^m}{(2m+1)^{2k+2}} =
\frac{-((-1)^k) \pi^{2k+2}}{4 (2k + 1)!}
\int_0^1 \frac{E_{2k+1}(x)}{\cos(\pi x)}\,\mathrm{d}x.$$ -/
theorem beta_two_mul_add_two_eq_integral (k : ℕ) :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) ^ (2 * k + 2))
      (-((-1 : ℝ) ^ k) * Real.pi ^ (2 * k + 2) / (4 * ((2 * k + 1).factorial : ℝ)) *
        ∫ x in (0 : ℝ)..1, eulerFun (2 * k + 1) x / Real.cos (Real.pi * x)) := by
  let a : ℕ → ℝ := fun m ↦
    ∫ x in (0 : ℝ)..1, (eulerOddDivCos k x / 2) * Real.cos ((2 * (m : ℝ)) * Real.pi * x)
  have ha0 : a 0 = (1 / 2 : ℝ) *
      ∫ x in (0 : ℝ)..1, eulerFun (2 * k + 1) x / Real.cos (Real.pi * x) := by
    have hae : ∀ᵐ x ∂volume, x ∈ Set.uIoc (0 : ℝ) 1 →
        eulerOddDivCos k x / 2 * Real.cos ((2 * ((0 : ℕ) : ℝ)) * Real.pi * x) =
          (1 / 2 : ℝ) * (eulerFun (2 * k + 1) x / Real.cos (Real.pi * x)) := by
      have hcompl : (({(1 / 2 : ℝ)}ᶜ : Set ℝ)) ∈ ae volume := by
        rw [mem_ae_iff, compl_compl, Real.volume_singleton]
      filter_upwards [hcompl] with x hx _
      rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
      simp only [Nat.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one]
      rw [eulerOddDivCos_eq_of_ne k hx]
      dsimp only [cosPi]; ring
    rw [show a 0 = ∫ x in (0 : ℝ)..1,
          eulerOddDivCos k x / 2 * Real.cos ((2 * ((0 : ℕ) : ℝ)) * Real.pi * x) from rfl,
      intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul]
  have hJ_tel (m : ℕ) : eulerCosIntegral k (2 * m + 1) = a (m + 1) + a m := by
    have ha_int (j : ℕ) : IntervalIntegrable
        (fun x ↦ (eulerOddDivCos k x / 2) * Real.cos ((2 * (j : ℝ)) * Real.pi * x)) volume 0 1 :=
      (((continuousOn_eulerOddDivCos k).div_const 2).mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id)).continuousOn).intervalIntegrable_of_Icc zero_le_one
    have hae : ∀ᵐ x ∂volume, x ∈ Set.uIoc (0 : ℝ) 1 →
        eulerFun (2 * k + 1) x * Real.cos ((2 * (m : ℝ) + 1) * Real.pi * x) =
          (eulerOddDivCos k x / 2) * Real.cos ((2 * ((m + 1 : ℕ) : ℝ)) * Real.pi * x) +
            (eulerOddDivCos k x / 2) * Real.cos ((2 * (m : ℝ)) * Real.pi * x) := by
      have hcompl : (({(1 / 2 : ℝ)}ᶜ : Set ℝ)) ∈ ae volume := by
        rw [mem_ae_iff, compl_compl, Real.volume_singleton]
      filter_upwards [hcompl] with x hx hmem
      rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
      rw [Set.uIoc_of_le zero_le_one, Set.mem_Ioc] at hmem
      have hne : Real.cos (Real.pi * x) ≠ 0 :=
        cosPi_ne_zero_of_mem_Icc ⟨hmem.1.le, hmem.2⟩ hx
      have htrig := cos_odd_mul_eq_add_div_two_cos m (Real.pi * x) hne
      have h2m2 : 2 * ((m + 1 : ℕ) : ℝ) * Real.pi * x =
          (2 * (m : ℝ) + 2) * (Real.pi * x) := by push_cast; ring
      have h2m1 : (2 * (m : ℝ) + 1) * Real.pi * x = (2 * (m : ℝ) + 1) * (Real.pi * x) := by ring
      have h2m0 : 2 * (m : ℝ) * Real.pi * x = (2 * (m : ℝ)) * (Real.pi * x) := by ring
      rw [h2m2, h2m1, h2m0, htrig, eulerOddDivCos_eq_of_ne k hx]
      dsimp only [cosPi]
      field_simp [hne]
    calc eulerCosIntegral k (2 * m + 1)
        = ∫ x in (0 : ℝ)..1,
            eulerFun (2 * k + 1) x * Real.cos ((2 * (m : ℝ) + 1) * Real.pi * x) := by
          rw [eulerCosIntegral_def]
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      _ = ∫ x in (0 : ℝ)..1,
            ((eulerOddDivCos k x / 2) * Real.cos ((2 * ((m + 1 : ℕ) : ℝ)) * Real.pi * x) +
              (eulerOddDivCos k x / 2) * Real.cos ((2 * (m : ℝ)) * Real.pi * x)) :=
          intervalIntegral.integral_congr_ae hae
      _ = a (m + 1) + a m := intervalIntegral.integral_add (ha_int (m + 1)) (ha_int m)
  have hsum_J (N : ℕ) :
      ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m * eulerCosIntegral k (2 * m + 1) =
        a 0 - (-1 : ℝ) ^ N * a N := by
    let d : ℕ → ℝ := fun m ↦ (-1 : ℝ) ^ m * a m
    have hd0 : d 0 = a 0 := by simp [d]
    have hstep (m : ℕ) : (-1 : ℝ) ^ m * eulerCosIntegral k (2 * m + 1) = d m - d (m + 1) := by
      rw [hJ_tel m]; dsimp only [d]; rw [pow_succ (-1 : ℝ) m]; ring
    simp_rw [hstep]
    rw [Finset.sum_range_sub' d N, hd0]
  have hlim_J :
      Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m * eulerCosIntegral k (2 * m + 1))
        atTop (𝓝 (a 0)) := by
    simp_rw [hsum_J]
    have ha_norm : Tendsto (fun N : ℕ ↦ ‖(-1 : ℝ) ^ N * a N‖) atTop (𝓝 0) := by
      have h0 := tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_eulerOddDivCos_cos k)
      refine h0.congr fun N ↦ ?_
      simp [a, norm_mul, Real.norm_eq_abs]
    have hneg_zero : Tendsto (fun N : ℕ ↦ (-1 : ℝ) ^ N * a N) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr ha_norm
    simpa only [sub_zero] using tendsto_const_nhds.sub hneg_zero
  let c : ℝ := -((-1 : ℝ) ^ k) * 2 * ((2 * k + 1).factorial : ℝ) / Real.pi ^ (2 * k + 2)
  have hc : c ≠ 0 := by
    dsimp only [c]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero k (by norm_num)))
      two_ne_zero) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k + 1))))
      (pow_ne_zero (2 * k + 2) Real.pi_ne_zero)
  have hterm_eq (N : ℕ) :
      ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) ^ (2 * k + 2) =
        c⁻¹ * ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m * eulerCosIntegral k (2 * m + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [eulerCosIntegral_odd, mul_pow]
    dsimp only [c]
    field_simp [hc, Real.pi_ne_zero]
  have htarget :
      c⁻¹ * a 0 =
        -((-1 : ℝ) ^ k) * Real.pi ^ (2 * k + 2) / (4 * ((2 * k + 1).factorial : ℝ)) *
          ∫ x in (0 : ℝ)..1, eulerFun (2 * k + 1) x / Real.cos (Real.pi * x) := by
    rw [ha0]
    dsimp only [c]
    have hfac : ((2 * k + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k + 1))
    have hpi : Real.pi ^ (2 * k + 2) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
    have hneg_ne : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    have hneg : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    field_simp [hfac, hpi, hneg_ne]
    rw [hneg]; ring
  have hlim :
      Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) ^ (2 * k + 2))
        atTop
        (𝓝 (-((-1 : ℝ) ^ k) * Real.pi ^ (2 * k + 2) / (4 * ((2 * k + 1).factorial : ℝ)) *
          ∫ x in (0 : ℝ)..1, eulerFun (2 * k + 1) x / Real.cos (Real.pi * x))) := by
    simpa only [hterm_eq, htarget] using hlim_J.const_mul c⁻¹
  have hs : Summable (fun m : ℕ ↦ ‖(-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) ^ (2 * k + 2)‖) := by
    have hp : (1 : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < 2 * k + 2)
    have hnat : Summable (fun m : ℕ ↦ 1 / (m : ℝ) ^ ((2 * k + 2 : ℕ) : ℝ)) :=
      Real.summable_one_div_nat_rpow.mpr hp
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      ((summable_nat_add_iff 1).mpr hnat)
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity), Real.rpow_natCast, one_div, one_div]
    refine inv_anti₀ (by positivity) ?_
    have hge : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) + 1 := by push_cast; linarith
    exact pow_le_pow_left₀ (by positivity) hge _
  exact (hasSum_iff_tendsto_nat_of_summable_norm hs).mpr hlim

/-- `dirichletBeta` formulation of the even-beta integral formula for all $k \in \mathbb{N}$. -/
theorem dirichletBeta_two_mul_add_two_eq_integral (k : ℕ) :
    dirichletBeta (2 * k + 2) =
      ((-((-1 : ℝ) ^ k) * Real.pi ^ (2 * k + 2) / (4 * ((2 * k + 1).factorial : ℝ)) *
        ∫ x in (0 : ℝ)..1, eulerFun (2 * k + 1) x / Real.cos (Real.pi * x) : ℝ) : ℂ) := by
  have hn : 2 ≤ 2 * k + 2 := by omega
  obtain ⟨hR, hC⟩ := hasSum_dirichletBeta_natCast hn
  have heq := (beta_two_mul_add_two_eq_integral k).unique hR
  have hcast : (2 * (k : ℂ) + 2) = ((2 * k + 2 : ℕ) : ℂ) := by push_cast; ring
  rw [hcast, ← hC, ← heq]

end Section4BetaEvenRemark

end Papers.arxiv_2307_08063
