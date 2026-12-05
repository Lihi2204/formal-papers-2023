module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Pedroso Kowacs, "Fourier Analysis on
   $\mathbb{T}^m\times\mathbb{R}^n$ and Applications to Global Hypoellipticity",
   arXiv:2306.15578, https://arxiv.org/abs/2306.15578. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Coprime.Basic

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact

/-!
# Complex Polynomial Lower Bounds, Reciprocal Derivatives, and First-Order Symbols

This module develops the algebraic and analytic machinery for single-variable complex polynomials
on $\mathbb{Z} \times \mathbb{R}$ underlying constant-coefficient and variable-coefficient
global hypoellipticity criteria on $\mathbb{T}^1 \times \mathbb{R}$:

1. **Real and imaginary coefficient decompositions and PDE symbol polynomials**:
   `polyRe`, `polyIm`, `HasRealCoeffs`, and `fourierSymbolPoly`, relating evaluation of a complex
   polynomial $P \in \mathbb{C}[X]$ on $\mathbb{R}$ and $\mathbb{Z}$ to real-coefficient
   polynomials in $\mathbb{R}[X]$ and relating differential polynomials $P(\partial)$ to their
   Fourier symbols $P(i \xi)$.
2. **Coercivity and single-variable lower bounds**:
   properness/coercivity of non-constant complex polynomials along `Filter.cocompact` on
   $\mathbb{C}$, $\mathbb{R}$, and $\mathbb{Z}$ (both along the real axis and along the imaginary
   axis), positive lower bounds for non-vanishing real polynomials on closed subsets of
   $\mathbb{R}$, and positive lower bounds for non-vanishing complex polynomials on arbitrary
   subsets of $\mathbb{Z}$.
3. **Uniform positive lower bounds for separable polynomial symbols**:
   `exists_pos_lower_bound_poly_add_of_collinear`, `exists_pos_lower_bound_poly_add`, and
   `exists_pos_lower_bound_fourierSymbol_add`, proving under standard Lean axioms that whenever
   $A(\xi) + B(k)$ never vanishes on $\mathbb{Z} \times \mathbb{R}$ and either $A(\mathbb{R})$ or
   $B(\mathbb{Z})$ lies on a real line through the origin in $\mathbb{C}$, there exists
   $\varepsilon > 0$ such that $\|A(\xi) + B(k)\| \ge \varepsilon$ for all
   $(k, \xi) \in \mathbb{Z} \times \mathbb{R}$.
4. **Iterated derivative bounds for reciprocals of shifted polynomials**:
   smoothness of $\xi \mapsto (P(\xi) + w)^{-1}$ and uniform polynomial-growth bounds
   $\|\partial_\xi^\beta ((P(\xi) + w)^{-1})\| \le C_\beta (1 + |\xi|)^{\beta (\deg P - 1)}$
   with $C_\beta > 0$ independent of the shift parameter $w \in \mathbb{C}$, together with the
   corresponding Leibniz product bounds for quotients $f(\xi) / (P(\xi) + w)$.
5. **First-order symbol lower bounds and explicit Diophantine/divisibility criteria**:
   `firstOrderReducedSymbol` and `firstOrderFullSymbol`, uniform positive lower bounds and
   constant-in-$\xi$ reciprocal derivative bounds for all non-vanishing first-order symbols on
   $\mathbb{Z} \times \mathbb{R}$, explicit real/imaginary non-vanishing characterizations for
   $\partial_t + (a + ib)\partial_x + q$ and $(a + ib)\partial_t + \partial_x + q$, and integer
   divisibility characterizations.

## Main declarations

* `Papers.«arxiv-2306.15578».polyRe`, `Papers.«arxiv-2306.15578».polyIm`,
  `Papers.«arxiv-2306.15578».HasRealCoeffs`, `Papers.«arxiv-2306.15578».fourierSymbolPoly`
* `Papers.«arxiv-2306.15578».tendsto_norm_eval_cocompact`,
  `Papers.«arxiv-2306.15578».tendsto_norm_eval_ofReal_cocompact`,
  `Papers.«arxiv-2306.15578».tendsto_norm_eval_intCast_cocompact`
* `Papers.«arxiv-2306.15578».exists_pos_lower_bound_poly_add_of_collinear`,
  `Papers.«arxiv-2306.15578».exists_pos_lower_bound_poly_add`,
  `Papers.«arxiv-2306.15578».exists_pos_lower_bound_fourierSymbol_add`
* `Papers.«arxiv-2306.15578».exists_norm_iteratedDeriv_inv_poly_add_le`,
  `Papers.«arxiv-2306.15578».exists_norm_iteratedDeriv_mul_inv_poly_add_le`
* `Papers.«arxiv-2306.15578».firstOrderReducedSymbol`,
  `Papers.«arxiv-2306.15578».firstOrderFullSymbol`,
  `Papers.«arxiv-2306.15578».exists_pos_lower_bound_firstOrderReducedSymbol`,
  `Papers.«arxiv-2306.15578».forall_firstOrderT_symbol_ne_zero_iff`,
  `Papers.«arxiv-2306.15578».forall_firstOrderX_symbol_ne_zero_iff`,
  `Papers.«arxiv-2306.15578».forall_firstOrderT_int_symbol_ne_zero_iff`,
  `Papers.«arxiv-2306.15578».forall_firstOrderX_int_symbol_ne_zero_iff`

## Source correspondence

* Section 3.1, Theorem 3.1 (lines 466–519): polynomial symbol uniform lower bound and reciprocal
  Leibniz estimates (`exists_pos_lower_bound_poly_add`,
  `exists_pos_lower_bound_fourierSymbol_add`,
  `exists_norm_iteratedDeriv_div_I_mul_poly_add_le`,
  `exists_norm_iteratedDeriv_div_fourierSymbol_add_le`).
* Section 3.1, Corollary 3.1 (`\label{coro_cte_cases}`, lines 527–536): first-order symbol uniform
  lower bound (`exists_pos_lower_bound_firstOrderReducedSymbol`,
  `exists_norm_iteratedDeriv_div_firstOrderFullSymbol_le`).
* Section 3.1, Corollary 3.2 (`\label{coro1}`, lines 586–603) and Section 3.2, Example 3.2
  (lines 741–747): explicit algebraic criteria for non-vanishing of first-order symbols
  (`forall_firstOrderT_symbol_ne_zero_iff`, `forall_firstOrderT_real_symbol_ne_zero_iff`,
  `forall_firstOrderX_symbol_ne_zero_iff`).
* Section 3.1, Example 3.1 (`\label{exe1}`, lines 618–628): integer-coefficient divisibility
  criteria (`forall_firstOrderX_int_symbol_ne_zero_iff`,
  `forall_firstOrderT_int_symbol_ne_zero_iff`,
  `forall_firstOrderT_int_symbol_ne_zero_iff_of_isCoprime`).

### Notes on source conventions

* **Section 3.1, Theorem 3.1 (`arXiv:2306.15578v1`, lines 468–474 and 515)**: For a differential
  operator $L = p(\partial_x) + q(\partial_t)$, action on $e^{i(kt + \xi x)}$ produces the Fourier
  multiplier $p(i\xi) + q(ik)$ rather than $p(\xi) + q(k)$ (or $i(p(\xi) + q(k))$). We formalize
  both the literal Fourier-multiplier bound for $p(\xi) + q(k)$ and the differential-operator
  symbol bound when $p(i\cdot)$ or $q(i\cdot)$ takes collinear values on $\mathbb{R}$, together
  with explicit real-coefficient polynomial witnesses
  (`exists_real_poly_add_pos_and_fourierSymbol_zero`,
  `exists_real_poly_add_zero_and_fourierSymbol_lower_bound`, and
  `exists_mixed_parity_real_poly_fourierSymbol_inf_zero`). Note also that in the proof on lines
  487–492, $\mathrm{Re}(p(\xi))$ may vanish identically when $p(\xi) \in i\mathbb{R}$ (handled in
  `exists_pos_lower_bound_poly_add_of_im_right`), and on line 518 iterating the quotient rule
  $\beta$ times yields polynomial growth of degree $\beta(\deg p - 1)$ rather than $\deg p - 1$
  when $q(k)$ cancels the leading part of $p(\xi)$.
* **Section 3.1, Example 3.1 (`arXiv:2306.15578v1`, lines 618–628)**: For
  $L_1 = \partial_t + (a + bi)\partial_x + q$ with $a, b, \mathrm{Re}(q), \mathrm{Im}(q) \in
  \mathbb{Z}$ and $b \neq 0$, the condition $a\frac{\mathrm{Re}(q)}{b} + \mathrm{Im}(q) \notin
  \mathbb{Z}$ from Corollary 3.2 is equivalent to $\neg (b \mid a\,\mathrm{Re}(q))$ rather than
  $\neg (b \mid \mathrm{Re}(q))$ (`forall_firstOrderT_int_symbol_ne_zero_iff`); for instance, at
  $a = 2, b = 2, q = 1$ one has $2 \nmid 1$, yet the symbol vanishes at $(k, \xi) = (-1, 1/2)$
  (`firstOrderT_int_symbol_counterexample`). The two conditions coincide whenever
  $\gcd(a, b) = 1$ (`forall_firstOrderT_int_symbol_ne_zero_iff_of_isCoprime`).
-/

@[expose] public section

open Filter Set
open scoped Polynomial Topology ContDiff

namespace Papers.arxiv_2306_15578

/-! ### 1. Real and Imaginary Parts of Complex Polynomials and PDE Symbol Transform -/

/-- The real polynomial obtained by taking the real part of every coefficient of `P : ℂ[X]`. -/
noncomputable def polyRe (P : ℂ[X]) : ℝ[X] :=
  P.sum fun n c ↦ Polynomial.monomial n c.re

/-- Unfolding lemma for `polyRe`. -/
theorem polyRe_def (P : ℂ[X]) :
    polyRe P = P.sum fun n c ↦ Polynomial.monomial n c.re :=
  rfl

/-- The real polynomial obtained by taking the imaginary part of every coefficient of
`P : ℂ[X]`. -/
noncomputable def polyIm (P : ℂ[X]) : ℝ[X] :=
  P.sum fun n c ↦ Polynomial.monomial n c.im

/-- Unfolding lemma for `polyIm`. -/
theorem polyIm_def (P : ℂ[X]) :
    polyIm P = P.sum fun n c ↦ Polynomial.monomial n c.im :=
  rfl

/-- The `n`-th coefficient of `polyRe P` is the real part of `P.coeff n`. -/
@[simp, grind =]
theorem coeff_polyRe (P : ℂ[X]) (n : ℕ) : (polyRe P).coeff n = (P.coeff n).re := by
  rw [polyRe_def, Polynomial.coeff_sum, Polynomial.sum_def]
  simp only [Polynomial.coeff_monomial]
  by_cases hn : n ∈ P.support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hbn; rw [Finsupp.single_apply, ite_eq_right hbn]
    · exact fun hn' ↦ absurd hn hn'
  · rw [Finset.sum_eq_zero, Polynomial.notMem_support_iff.mp hn, Complex.zero_re]
    intro b hb; rw [Finsupp.single_apply, ite_eq_right (ne_of_mem_of_not_mem hb hn)]

/-- The `n`-th coefficient of `polyIm P` is the imaginary part of `P.coeff n`. -/
@[simp, grind =]
theorem coeff_polyIm (P : ℂ[X]) (n : ℕ) : (polyIm P).coeff n = (P.coeff n).im := by
  rw [polyIm_def, Polynomial.coeff_sum, Polynomial.sum_def]
  simp only [Polynomial.coeff_monomial]
  by_cases hn : n ∈ P.support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hbn; rw [Finsupp.single_apply, ite_eq_right hbn]
    · exact fun hn' ↦ absurd hn hn'
  · rw [Finset.sum_eq_zero, Polynomial.notMem_support_iff.mp hn, Complex.zero_im]
    intro b hb; rw [Finsupp.single_apply, ite_eq_right (ne_of_mem_of_not_mem hb hn)]

/-- Decomposition of any complex polynomial into real-coefficient polynomials
`P = polyRe P + i · polyIm P`. -/
theorem eq_map_polyRe_add_I_mul_map_polyIm (P : ℂ[X]) :
    P = (polyRe P).map (algebraMap ℝ ℂ) +
      Polynomial.C Complex.I * (polyIm P).map (algebraMap ℝ ℂ) := by
  ext n
  simp [mul_comm Complex.I, Complex.re_add_im]

private theorem eval_map_real_ofReal (R : ℝ[X]) (x : ℝ) :
    (R.map (algebraMap ℝ ℂ)).eval (x : ℂ) = Complex.ofReal (R.eval x) := by
  induction R using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp

/-- Evaluating a complex polynomial `P` at a real argument `ξ` decomposes into `polyRe P` and
`polyIm P`. -/
theorem eval_ofReal_eq_polyRe_add_I_polyIm (P : ℂ[X]) (ξ : ℝ) :
    P.eval (ξ : ℂ) =
      Complex.ofReal ((polyRe P).eval ξ) + Complex.I * Complex.ofReal ((polyIm P).eval ξ) := by
  conv_lhs => rw [eq_map_polyRe_add_I_mul_map_polyIm P]
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, eval_map_real_ofReal,
    eval_map_real_ofReal]

/-- Evaluating `polyRe P` at `ξ : ℝ` gives the real part of `P.eval (ξ : ℂ)`. -/
@[simp, grind =]
theorem eval_polyRe (P : ℂ[X]) (ξ : ℝ) :
    (polyRe P).eval ξ = (P.eval (ξ : ℂ)).re := by
  rw [eval_ofReal_eq_polyRe_add_I_polyIm]
  simp

/-- Evaluating `polyIm P` at `ξ : ℝ` gives the imaginary part of `P.eval (ξ : ℂ)`. -/
@[simp, grind =]
theorem eval_polyIm (P : ℂ[X]) (ξ : ℝ) :
    (polyIm P).eval ξ = (P.eval (ξ : ℂ)).im := by
  rw [eval_ofReal_eq_polyRe_add_I_polyIm]
  simp

/-- The degree of `polyRe P` is at most the degree of `P`. -/
theorem natDegree_polyRe_le (P : ℂ[X]) : (polyRe P).natDegree ≤ P.natDegree :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
    rw [coeff_polyRe, Polynomial.coeff_eq_zero_of_natDegree_lt hn, Complex.zero_re]

/-- The degree of `polyIm P` is at most the degree of `P`. -/
theorem natDegree_polyIm_le (P : ℂ[X]) : (polyIm P).natDegree ≤ P.natDegree :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
    rw [coeff_polyIm, Polynomial.coeff_eq_zero_of_natDegree_lt hn, Complex.zero_im]

/-- Predicate expressing that a complex polynomial `P : ℂ[X]` has real coefficients. -/
def HasRealCoeffs (P : ℂ[X]) : Prop :=
  ∀ n : ℕ, (P.coeff n).im = 0

/-- Unfolding lemma for `HasRealCoeffs`. -/
theorem hasRealCoeffs_def (P : ℂ[X]) :
    HasRealCoeffs P ↔ ∀ n : ℕ, (P.coeff n).im = 0 :=
  Iff.rfl

/-- `P` has real coefficients if and only if `polyIm P = 0`. -/
@[simp, grind =]
theorem hasRealCoeffs_iff_polyIm_eq_zero (P : ℂ[X]) :
    HasRealCoeffs P ↔ polyIm P = 0 := by
  constructor
  · intro h
    ext n
    simp [h n]
  · intro h n
    have := congr_arg (fun q : ℝ[X] ↦ q.coeff n) h
    simpa using this

/-- `P` has real coefficients if and only if `P` lies in the image of `ℝ[X] → ℂ[X]`. -/
theorem hasRealCoeffs_iff_mem_range_map (P : ℂ[X]) :
    HasRealCoeffs P ↔ P ∈ Set.range (Polynomial.map (algebraMap ℝ ℂ)) := by
  refine ⟨fun h ↦ ⟨polyRe P, ?_⟩, ?_⟩
  · conv_rhs => rw [eq_map_polyRe_add_I_mul_map_polyIm P]
    rw [(hasRealCoeffs_iff_polyIm_eq_zero P).mp h]
    simp
  · rintro ⟨R, rfl⟩ n
    simp

/-- `P` has real coefficients if and only if `P` takes real values at all `ξ : ℝ`. -/
theorem hasRealCoeffs_iff_forall_real_im_eq_zero (P : ℂ[X]) :
    HasRealCoeffs P ↔ ∀ ξ : ℝ, (P.eval (ξ : ℂ)).im = 0 := by
  rw [hasRealCoeffs_iff_polyIm_eq_zero]
  refine ⟨fun h ξ ↦ by rw [← eval_polyIm, h, Polynomial.eval_zero], fun h ↦ ?_⟩
  by_contra hne
  have hfin := Polynomial.finite_setOfPred_isRoot hne
  have huniv : {ξ : ℝ | (polyIm P).IsRoot ξ} = Set.univ := by
    ext ξ; simp [Polynomial.IsRoot, eval_polyIm, h ξ]
  exact Set.infinite_univ (huniv ▸ hfin)

/-- `P` has real coefficients if and only if `P` takes real values at all `k : ℤ`. -/
theorem hasRealCoeffs_iff_forall_int_im_eq_zero (P : ℂ[X]) :
    HasRealCoeffs P ↔ ∀ k : ℤ, (P.eval (k : ℂ)).im = 0 := by
  rw [hasRealCoeffs_iff_polyIm_eq_zero]
  refine ⟨fun h k ↦ ?_, fun h ↦ ?_⟩
  · have hk : (P.eval (k : ℂ)).im = (polyIm P).eval (k : ℝ) := by simp
    rw [hk, h, Polynomial.eval_zero]
  · by_contra hne
    refine (Set.infinite_range_of_injective Int.cast_injective)
      ((Polynomial.finite_setOfPred_isRoot hne).subset ?_)
    rintro _ ⟨k, rfl⟩
    change (polyIm P).eval (k : ℝ) = 0
    simpa using h k

/-- The Fourier symbol polynomial `ξ ↦ P(i ξ)` associated to a constant-coefficient differential
polynomial `P(∂)`, defined by `P.comp (C I * X)`. -/
noncomputable def fourierSymbolPoly (P : ℂ[X]) : ℂ[X] :=
  P.comp (Polynomial.C Complex.I * Polynomial.X)

/-- Unfolding lemma for `fourierSymbolPoly`. -/
theorem fourierSymbolPoly_def (P : ℂ[X]) :
    fourierSymbolPoly P = P.comp (Polynomial.C Complex.I * Polynomial.X) :=
  rfl

/-- Evaluating `fourierSymbolPoly P` at `z` gives `P.eval (I * z)`. -/
@[simp, grind =]
theorem eval_fourierSymbolPoly (P : ℂ[X]) (z : ℂ) :
    (fourierSymbolPoly P).eval z = P.eval (Complex.I * z) := by
  simp [fourierSymbolPoly_def]

/-- `fourierSymbolPoly` preserves `natDegree`. -/
@[simp, grind =]
theorem natDegree_fourierSymbolPoly (P : ℂ[X]) :
    (fourierSymbolPoly P).natDegree = P.natDegree := by
  rw [fourierSymbolPoly_def, Polynomial.natDegree_comp,
    Polynomial.natDegree_C_mul_X _ Complex.I_ne_zero, mul_one]

/-- The `n`-th coefficient of `fourierSymbolPoly P` is `P.coeff n * I ^ n`. -/
@[simp, grind =]
theorem coeff_fourierSymbolPoly (P : ℂ[X]) (n : ℕ) :
    (fourierSymbolPoly P).coeff n = P.coeff n * Complex.I ^ n := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [fourierSymbolPoly_def, Polynomial.add_comp, Polynomial.coeff_add,
      ← fourierSymbolPoly_def, ← fourierSymbolPoly_def, hp, hq, Polynomial.coeff_add, add_mul]
  | monomial m a =>
    rw [fourierSymbolPoly_def, Polynomial.monomial_comp, mul_pow, ← Polynomial.C_pow,
      ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_monomial]
    by_cases hmn : n = m <;> simp [hmn]

/-! ### 2. Coercivity and Single-Variable Positive Lower Bounds -/

/-- A non-constant complex polynomial satisfies `‖P(z)‖ → ∞` along `cocompact ℂ`. -/
theorem tendsto_norm_eval_cocompact (P : ℂ[X]) (hP : 0 < P.natDegree) :
    Tendsto (fun z : ℂ ↦ ‖P.eval z‖) (cocompact ℂ) atTop :=
  P.tendsto_norm_atTop (Polynomial.natDegree_pos_iff_degree_pos.mp hP) tendsto_norm_cocompact_atTop

/-- A non-constant complex polynomial satisfies `‖P(ξ)‖ → ∞` as `|ξ| → ∞` on `ℝ`. -/
theorem tendsto_norm_eval_ofReal_cocompact (P : ℂ[X]) (hP : 0 < P.natDegree) :
    Tendsto (fun ξ : ℝ ↦ ‖P.eval (ξ : ℂ)‖) (cocompact ℝ) atTop := by
  refine P.tendsto_norm_atTop (Polynomial.natDegree_pos_iff_degree_pos.mp hP) ?_
  simpa only [Complex.norm_real] using (tendsto_norm_cocompact_atTop (E := ℝ))

/-- A non-constant complex polynomial satisfies `‖P(i ξ)‖ → ∞` as `|ξ| → ∞` on `ℝ`. -/
theorem tendsto_norm_eval_I_mul_ofReal_cocompact (P : ℂ[X]) (hP : 0 < P.natDegree) :
    Tendsto (fun ξ : ℝ ↦ ‖P.eval (Complex.I * (ξ : ℂ))‖) (cocompact ℝ) atTop := by
  have hdeg : 0 < (fourierSymbolPoly P).natDegree := by simpa using hP
  simpa using tendsto_norm_eval_ofReal_cocompact (fourierSymbolPoly P) hdeg

private theorem tendsto_norm_intCast_cocompact :
    Tendsto (fun k : ℤ ↦ ‖(k : ℂ)‖) (cocompact ℤ) atTop := by
  rw [cocompact_eq_cofinite, tendsto_atTop]
  intro b
  rw [eventually_cofinite]
  by_cases hb : b ≤ 0
  · have hemp : {x : ℤ | ¬b ≤ ‖(x : ℂ)‖} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun k hk ↦ hk (hb.trans (norm_nonneg _))
    exact hemp ▸ Set.finite_empty
  · push Not at hb
    let N : ℤ := ⌈b⌉₊
    refine (Set.finite_Icc (-N) N).subset fun k hk ↦ ?_
    simp only [Set.mem_ofPred_eq, not_le, Complex.norm_intCast] at hk
    have hle : |(k : ℝ)| ≤ (N : ℝ) := hk.le.trans (Nat.le_ceil b)
    exact abs_le.mp (by exact_mod_cast hle)

/-- A non-constant complex polynomial satisfies `‖P(k)‖ → ∞` along `cocompact ℤ`. -/
theorem tendsto_norm_eval_intCast_cocompact (P : ℂ[X]) (hP : 0 < P.natDegree) :
    Tendsto (fun k : ℤ ↦ ‖P.eval (k : ℂ)‖) (cocompact ℤ) atTop :=
  P.tendsto_norm_atTop (Polynomial.natDegree_pos_iff_degree_pos.mp hP)
    tendsto_norm_intCast_cocompact

/-- A non-constant complex polynomial satisfies `‖P(i k)‖ → ∞` along `cocompact ℤ`. -/
theorem tendsto_norm_eval_I_mul_intCast_cocompact (P : ℂ[X]) (hP : 0 < P.natDegree) :
    Tendsto (fun k : ℤ ↦ ‖P.eval (Complex.I * (k : ℂ))‖) (cocompact ℤ) atTop := by
  have hdeg : 0 < (fourierSymbolPoly P).natDegree := by simpa using hP
  simpa using tendsto_norm_eval_intCast_cocompact (fourierSymbolPoly P) hdeg

/-- Any real polynomial `R : ℝ[X]` that has no zeros on a closed subset `S ⊆ ℝ` admits a uniform
strictly positive lower bound on `S`. -/
theorem exists_pos_lower_bound_real_poly_on_closed (R : ℝ[X]) {S : Set ℝ} (hS : IsClosed S)
    (h_ne : ∀ ξ ∈ S, R.eval ξ ≠ 0) :
    ∃ ε > 0, ∀ ξ ∈ S, ε ≤ |R.eval ξ| := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨ξ₀, hξ₀⟩
  · exact ⟨1, zero_lt_one, by simp⟩
  have hM : 0 < |R.eval ξ₀| := abs_pos.mpr (h_ne ξ₀ hξ₀)
  by_cases hdeg : 0 < R.degree
  · have hcoerc : Tendsto (fun ξ : ℝ ↦ |R.eval ξ|) (cocompact ℝ) atTop := by
      simpa only [Real.norm_eq_abs] using R.tendsto_norm_atTop hdeg tendsto_norm_cocompact_atTop
    obtain ⟨K, hK, hKsub⟩ := mem_cocompact.mp (hcoerc.eventually_ge_atTop |R.eval ξ₀|)
    have hSK : IsCompact (S ∩ K) := hK.inter_left hS
    rcases (S ∩ K).eq_empty_or_nonempty with hSK_empty | hSK_ne
    · refine ⟨|R.eval ξ₀|, hM, fun ξ hξ ↦ hKsub fun h ↦ ?_⟩
      have : ξ ∈ S ∩ K := ⟨hξ, h⟩
      rw [hSK_empty] at this
      exact this
    · obtain ⟨ξ₁, hξ₁, hmin⟩ := hSK.exists_isMinOn hSK_ne R.continuous.abs.continuousOn
      refine ⟨min |R.eval ξ₀| |R.eval ξ₁|, lt_min hM (abs_pos.mpr (h_ne ξ₁ hξ₁.1)), fun ξ hξ ↦ ?_⟩
      by_cases hξK : ξ ∈ K
      · exact (min_le_right _ _).trans (hmin ⟨hξ, hξK⟩)
      · exact (min_le_left _ _).trans (hKsub hξK)
  · push Not at hdeg
    refine ⟨|R.eval ξ₀|, hM, fun ξ _ ↦ ?_⟩
    rw [Polynomial.eq_C_of_degree_le_zero hdeg]
    simp

/-- Any complex polynomial `Q : ℂ[X]` that has no zeros on a subset `T ⊆ ℤ` admits a uniform
strictly positive lower bound on `T`. -/
theorem exists_pos_lower_bound_eval_int_on (Q : ℂ[X]) (T : Set ℤ)
    (h_ne : ∀ k ∈ T, Q.eval (k : ℂ) ≠ 0) :
    ∃ ε > 0, ∀ k ∈ T, ε ≤ ‖Q.eval (k : ℂ)‖ := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨k₀, hk₀⟩
  · exact ⟨1, zero_lt_one, by simp⟩
  have hM : 0 < ‖Q.eval (k₀ : ℂ)‖ := norm_pos_iff.mpr (h_ne k₀ hk₀)
  by_cases hdeg : 0 < Q.natDegree
  · have hcoerc := tendsto_norm_eval_intCast_cocompact Q hdeg
    rw [cocompact_eq_cofinite] at hcoerc
    have hfin : {k : ℤ | ¬ ‖Q.eval (k₀ : ℂ)‖ ≤ ‖Q.eval (k : ℂ)‖}.Finite :=
      eventually_cofinite.mp (hcoerc.eventually_ge_atTop ‖Q.eval (k₀ : ℂ)‖)
    have hTfin : (T ∩ {k : ℤ | ¬ ‖Q.eval (k₀ : ℂ)‖ ≤ ‖Q.eval (k : ℂ)‖}).Finite :=
      hfin.subset Set.inter_subset_right
    rcases (T ∩ {k : ℤ | ¬ ‖Q.eval (k₀ : ℂ)‖ ≤ ‖Q.eval (k : ℂ)‖}).eq_empty_or_nonempty with
      hempty | hne
    · refine ⟨‖Q.eval (k₀ : ℂ)‖, hM, fun k hk ↦ ?_⟩
      by_contra hlt
      have : k ∈ T ∩ {k : ℤ | ¬ ‖Q.eval (k₀ : ℂ)‖ ≤ ‖Q.eval (k : ℂ)‖} := ⟨hk, hlt⟩
      rw [hempty] at this
      exact this
    · classical
      let F := hTfin.toFinset
      obtain ⟨k₁, hk₁, hmin⟩ :=
        F.exists_min_image (fun k : ℤ ↦ ‖Q.eval (k : ℂ)‖) (hTfin.toFinset_nonempty.mpr hne)
      have hk₁T : k₁ ∈ T := (hTfin.mem_toFinset.mp hk₁).1
      refine ⟨min ‖Q.eval (k₀ : ℂ)‖ ‖Q.eval (k₁ : ℂ)‖,
        lt_min hM (norm_pos_iff.mpr (h_ne k₁ hk₁T)), fun k hk ↦ ?_⟩
      by_cases hle : ‖Q.eval (k₀ : ℂ)‖ ≤ ‖Q.eval (k : ℂ)‖
      · exact (min_le_left _ _).trans hle
      · exact (min_le_right _ _).trans (hmin k (hTfin.mem_toFinset.mpr ⟨hk, hle⟩))
  · have hdeg0 : Q.degree ≤ 0 :=
      Polynomial.degree_le_zero_iff.mpr (Polynomial.eq_C_of_natDegree_eq_zero (by omega))
    refine ⟨‖Q.eval (k₀ : ℂ)‖, hM, fun k _ ↦ ?_⟩
    rw [Polynomial.eq_C_of_degree_le_zero hdeg0]
    simp

/-! ### 3. Uniform Positive Lower Bounds for Separable Polynomial Symbols -/

private theorem exists_pos_lower_bound_real_poly_add_int (R U : ℝ[X])
    (h_ne : ∀ (k : ℤ) (ξ : ℝ), R.eval ξ + U.eval (k : ℝ) ≠ 0) :
    ∃ ε > 0, ∀ (k : ℤ) (ξ : ℝ), ε ≤ |R.eval ξ + U.eval (k : ℝ)| := by
  by_cases hdeg : R.degree ≤ 0
  · have hR := Polynomial.eq_C_of_degree_le_zero hdeg
    let Q : ℂ[X] := Polynomial.C (Complex.ofReal (R.coeff 0)) + U.map (algebraMap ℝ ℂ)
    have hQ : ∀ k ∈ (Set.univ : Set ℤ), Q.eval (k : ℂ) ≠ 0 := by
      intro k _
      have hk := h_ne k 0
      rw [hR, Polynomial.eval_C] at hk
      have hval : Q.eval (k : ℂ) = Complex.ofReal (R.coeff 0 + U.eval (k : ℝ)) := by
        simpa [Q] using congr_arg (Complex.ofReal (R.coeff 0) + ·) (eval_map_real_ofReal U (k : ℝ))
      rw [hval]
      exact Complex.ofReal_ne_zero.mpr hk
    obtain ⟨ε, hε, hbound⟩ := exists_pos_lower_bound_eval_int_on Q Set.univ hQ
    refine ⟨ε, hε, fun k ξ ↦ ?_⟩
    have hb := hbound k (Set.mem_univ k)
    have hval : Q.eval (k : ℂ) = Complex.ofReal (R.eval ξ + U.eval (k : ℝ)) := by
      conv_rhs => rw [hR, Polynomial.eval_C]
      simpa [Q] using congr_arg (Complex.ofReal (R.coeff 0) + ·) (eval_map_real_ofReal U (k : ℝ))
    rwa [hval, Complex.norm_real, Real.norm_eq_abs] at hb
  · push Not at hdeg
    suffices haux : ∀ (R' U' : ℝ[X]), 0 < R'.degree → 0 ≤ R'.leadingCoeff →
        (∀ (k : ℤ) (ξ : ℝ), R'.eval ξ + U'.eval (k : ℝ) ≠ 0) →
        ∃ ε > 0, ∀ (k : ℤ) (ξ : ℝ), ε ≤ |R'.eval ξ + U'.eval (k : ℝ)| by
      rcases le_total 0 R.leadingCoeff with hlc | hlc
      · exact haux R U hdeg hlc h_ne
      · have hdeg' : 0 < (-R).degree := by simpa using hdeg
        have hlc' : 0 ≤ (-R).leadingCoeff := by simpa using hlc
        have h_ne' : ∀ (k : ℤ) (ξ : ℝ), (-R).eval ξ + (-U).eval (k : ℝ) ≠ 0 := fun k ξ ↦ by
          rw [Polynomial.eval_neg, Polynomial.eval_neg, ← neg_add, neg_ne_zero]
          exact h_ne k ξ
        obtain ⟨ε, hε, hb⟩ := haux (-R) (-U) hdeg' hlc' h_ne'
        refine ⟨ε, hε, fun k ξ ↦ ?_⟩
        have hb' := hb k ξ
        rwa [Polynomial.eval_neg, Polynomial.eval_neg, ← neg_add, abs_neg] at hb'
    intro R' U' hdeg' hlc' hne'
    have htop : Tendsto (fun ξ : ℝ ↦ R'.eval ξ) atTop atTop :=
      R'.tendsto_atTop_of_leadingCoeff_nonneg hdeg' hlc'
    have hbot : Tendsto (fun ξ : ℝ ↦ R'.eval ξ) atBot atTop := by
      let Rneg := R'.comp (-Polynomial.X)
      have hpos : 0 < R'.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr hdeg'
      have hnd : Rneg.natDegree = R'.natDegree := by simp [Rneg, Polynomial.natDegree_comp]
      have hdeg_neg : 0 < Rneg.degree :=
        Polynomial.natDegree_pos_iff_degree_pos.mp (hnd ▸ hpos)
      rcases le_or_gt Rneg.leadingCoeff 0 with hlc_neg | hlc_neg
      · exfalso
        have hbot_neg : Tendsto (fun ξ : ℝ ↦ Rneg.eval ξ) atTop atBot :=
          Rneg.tendsto_atBot_of_leadingCoeff_nonpos hdeg_neg hlc_neg
        obtain ⟨a, ha⟩ := (hbot_neg.eventually_lt_atBot (-U'.eval (0 : ℝ))).exists
        obtain ⟨b, hb⟩ := (htop.eventually_gt_atTop (-U'.eval (0 : ℝ))).exists
        have ha' : R'.eval (-a) < -U'.eval (0 : ℝ) := by simpa [Rneg] using ha
        have hmem : -U'.eval (0 : ℝ) ∈ R'.eval '' Set.uIcc (-a) b :=
          intermediate_value_uIcc R'.continuous.continuousOn
            ⟨min_le_of_left_le ha'.le, le_max_of_le_right hb.le⟩
        obtain ⟨ξ, -, hξ⟩ := hmem
        exact hne' 0 ξ (by simp [hξ])
      · have htop_neg : Tendsto (fun ξ : ℝ ↦ Rneg.eval ξ) atTop atTop :=
          Rneg.tendsto_atTop_of_leadingCoeff_nonneg hdeg_neg hlc_neg.le
        simpa [Rneg, Function.comp_def] using htop_neg.comp tendsto_neg_atBot_atTop
    have hcocomp : Tendsto (fun ξ : ℝ ↦ R'.eval ξ) (cocompact ℝ) atTop := by
      rw [cocompact_eq_atBot_atTop]
      exact hbot.sup htop
    obtain ⟨ξ₀, hξ₀⟩ := R'.continuous.exists_forall_le hcocomp
    have hpos_all : ∀ k : ℤ, 0 < R'.eval ξ₀ + U'.eval (k : ℝ) := by
      intro k
      by_contra! hle
      have hlt : R'.eval ξ₀ + U'.eval (k : ℝ) < 0 := lt_of_le_of_ne hle (hne' k ξ₀)
      obtain ⟨b, hb⟩ := (htop.eventually_gt_atTop (-U'.eval (k : ℝ))).exists
      have hb' : 0 < R'.eval b + U'.eval (k : ℝ) := by linarith
      have hcont : Continuous (fun ξ : ℝ ↦ R'.eval ξ + U'.eval (k : ℝ)) :=
        R'.continuous.add continuous_const
      obtain ⟨ξ, -, hξ⟩ := intermediate_value_uIcc hcont.continuousOn
        ⟨min_le_of_left_le hlt.le, le_max_of_le_right hb'.le⟩
      exact hne' k ξ hξ
    let Q : ℂ[X] := Polynomial.C (Complex.ofReal (R'.eval ξ₀)) + U'.map (algebraMap ℝ ℂ)
    have hQ_eval : ∀ k : ℤ, Q.eval (k : ℂ) = Complex.ofReal (R'.eval ξ₀ + U'.eval (k : ℝ)) := by
      intro k
      simpa [Q] using congr_arg (Complex.ofReal (R'.eval ξ₀) + ·) (eval_map_real_ofReal U' (k : ℝ))
    have hQ : ∀ k ∈ (Set.univ : Set ℤ), Q.eval (k : ℂ) ≠ 0 := fun k _ ↦ by
      rw [hQ_eval k]
      exact Complex.ofReal_ne_zero.mpr (hpos_all k).ne'
    obtain ⟨ε, hε, hbound⟩ := exists_pos_lower_bound_eval_int_on Q Set.univ hQ
    refine ⟨ε, hε, fun k ξ ↦ ?_⟩
    have hb := hbound k (Set.mem_univ k)
    rw [hQ_eval k, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hpos_all k)] at hb
    have hle : R'.eval ξ₀ + U'.eval (k : ℝ) ≤ R'.eval ξ + U'.eval (k : ℝ) := by linarith [hξ₀ ξ]
    exact hb.trans (hle.trans (le_abs_self _))

/-- Uniform positive lower bound for `A(ξ) + B(k)` on `ℤ × ℝ` when `B` takes real values on `ℤ`
and `A(ξ) + B(k)` never vanishes. -/
theorem exists_pos_lower_bound_poly_add_of_im_right (A B : ℂ[X])
    (hB : ∀ k : ℤ, (B.eval (k : ℂ)).im = 0)
    (h_ne : ∀ (k : ℤ) (ξ : ℝ), A.eval (ξ : ℂ) + B.eval (k : ℂ) ≠ 0) :
    ∃ ε > 0, ∀ (k : ℤ) (ξ : ℝ), ε ≤ ‖A.eval (ξ : ℂ) + B.eval (k : ℂ)‖ := by
  let R := polyRe A
  let S := polyIm A
  let U := polyRe B
  have hkU : ∀ k : ℤ, (B.eval (k : ℂ)).re = U.eval (k : ℝ) := fun k ↦ by simp [U]
  have hre : ∀ (k : ℤ) (ξ : ℝ),
      (A.eval (ξ : ℂ) + B.eval (k : ℂ)).re = R.eval ξ + U.eval (k : ℝ) := fun k ξ ↦ by
    simp [R, hkU k]
  have him : ∀ (k : ℤ) (ξ : ℝ), (A.eval (ξ : ℂ) + B.eval (k : ℂ)).im = S.eval ξ := fun k ξ ↦ by
    simp [S, hB k]
  by_cases hS0 : S = 0
  · have h_real_ne : ∀ (k : ℤ) (ξ : ℝ), R.eval ξ + U.eval (k : ℝ) ≠ 0 := fun k ξ h0 ↦
      h_ne k ξ (Complex.ext (by rw [hre, h0, Complex.zero_re])
        (by rw [him, hS0, Polynomial.eval_zero, Complex.zero_im]))
    obtain ⟨ε, hε, hb⟩ := exists_pos_lower_bound_real_poly_add_int R U h_real_ne
    exact ⟨ε, hε, fun k ξ ↦ (hb k ξ).trans (by rw [← hre]; exact Complex.abs_re_le_norm _)⟩
  · classical
    let Z : Finset ℝ := S.roots.toFinset
    have hZ_iff : ∀ ξ : ℝ, S.eval ξ = 0 ↔ ξ ∈ Z := fun ξ ↦ by simp [Z, Polynomial.mem_roots hS0]
    rcases Z.eq_empty_or_nonempty with hZ_empty | hZ_ne
    · have hS_ne : ∀ ξ ∈ (Set.univ : Set ℝ), S.eval ξ ≠ 0 := fun ξ _ h0 ↦ by
        have := (hZ_iff ξ).mp h0
        rw [hZ_empty] at this
        exact Finset.notMem_empty ξ this
      obtain ⟨ε, hε, hb⟩ := exists_pos_lower_bound_real_poly_on_closed S isClosed_univ hS_ne
      exact ⟨ε, hε, fun k ξ ↦ (hb ξ (Set.mem_univ ξ)).trans
        (by rw [← him k ξ]; exact Complex.abs_im_le_norm _)⟩
    · have h_at_root : ∀ r ∈ Z, ∃ ε_r > 0, ∀ k : ℤ, ε_r ≤ |R.eval r + U.eval (k : ℝ)| := by
        intro r hr
        have hr0 : S.eval r = 0 := (hZ_iff r).mpr hr
        let Qr : ℂ[X] := Polynomial.C (Complex.ofReal (R.eval r)) + B
        have hQr_eq : ∀ k : ℤ, Qr.eval (k : ℂ) = Complex.ofReal (R.eval r + U.eval (k : ℝ)) := by
          intro k
          apply Complex.ext <;> simp [Qr, hkU k, hB k]
        have hQr : ∀ k ∈ (Set.univ : Set ℤ), Qr.eval (k : ℂ) ≠ 0 := fun k _ h0 ↦ by
          apply h_ne k r
          apply Complex.ext
          · have hre_q := congr_arg Complex.re (hQr_eq k)
            rw [h0, Complex.zero_re, Complex.ofReal_re] at hre_q
            rw [hre k r, ← hre_q, Complex.zero_re]
          · rw [him k r, hr0, Complex.zero_im]
        obtain ⟨ε_r, hε_r, hbr⟩ := exists_pos_lower_bound_eval_int_on Qr Set.univ hQr
        refine ⟨ε_r, hε_r, fun k ↦ ?_⟩
        have hb_k := hbr k (Set.mem_univ k)
        rwa [hQr_eq k, Complex.norm_real, Real.norm_eq_abs] at hb_k
      choose εF hεF_pos hεF_bound using fun (r : Z) ↦ h_at_root r.1 r.2
      have hZ_attach : Z.attach.Nonempty := Finset.attach_nonempty_iff.mpr hZ_ne
      obtain ⟨r_min, _, hmin_ε⟩ := Z.attach.exists_min_image εF hZ_attach
      let ε₁ := εF r_min
      have hε₁ : 0 < ε₁ := hεF_pos r_min
      have hε₁_all : ∀ (r : ℝ) (hr : r ∈ Z) (k : ℤ), ε₁ ≤ |R.eval r + U.eval (k : ℝ)| :=
        fun r hr k ↦ (hmin_ε ⟨r, hr⟩ (Finset.mem_attach _ _)).trans (hεF_bound ⟨r, hr⟩ k)
      have h_cont_r : ∀ r : Z,
          ∃ δ_r > 0, ∀ ξ : ℝ, |ξ - r.1| < δ_r → |R.eval ξ - R.eval r.1| ≤ ε₁ / 2 := fun r ↦ by
        obtain ⟨δ_r, hδ_r, hball⟩ :=
          Metric.continuousAt_iff.mp (R.continuous.continuousAt (x := r.1)) (ε₁ / 2) (half_pos hε₁)
        exact ⟨δ_r, hδ_r, fun ξ hξ ↦ (hball (by simpa [Real.dist_eq] using hξ)).le⟩
      choose δF hδF_pos hδF_bound using h_cont_r
      obtain ⟨r_δ, _, hmin_δ⟩ := Z.attach.exists_min_image δF hZ_attach
      let δ := δF r_δ
      have hδ : 0 < δ := hδF_pos r_δ
      let W : Set ℝ := {ξ : ℝ | ∀ r ∈ Z, δ ≤ |ξ - r|}
      have hW_closed : IsClosed W := by
        have hW_eq : W = ⋂ r ∈ Z, {ξ : ℝ | δ ≤ |ξ - r|} := by ext ξ; simp [W]
        rw [hW_eq]
        exact isClosed_biInter fun r _ ↦
          isClosed_le continuous_const (continuous_id.sub continuous_const).abs
      have hW_ne_zero : ∀ ξ ∈ W, S.eval ξ ≠ 0 := fun ξ hξ h0 ↦ by
        have hle : δ ≤ |ξ - ξ| := hξ ξ ((hZ_iff ξ).mp h0)
        simp [hδ.not_ge] at hle
      obtain ⟨ε₂, hε₂, hW_bound⟩ :=
        exists_pos_lower_bound_real_poly_on_closed S hW_closed hW_ne_zero
      refine ⟨min (ε₁ / 2) ε₂, lt_min (half_pos hε₁) hε₂, fun k ξ ↦ ?_⟩
      by_cases hξW : ξ ∈ W
      · exact (min_le_right _ _).trans
          ((hW_bound ξ hξW).trans (by rw [← him k ξ]; exact Complex.abs_im_le_norm _))
      · simp only [W, Set.mem_ofPred_eq, not_forall, not_le] at hξW
        obtain ⟨r, hr, hlt⟩ := hξW
        have hdiff : |R.eval ξ - R.eval r| ≤ ε₁ / 2 :=
          hδF_bound ⟨r, hr⟩ ξ (hlt.trans_le (hmin_δ ⟨r, hr⟩ (Finset.mem_attach _ _)))
        have hbase : ε₁ ≤ |R.eval r + U.eval (k : ℝ)| := hε₁_all r hr k
        have htri : |R.eval r + U.eval (k : ℝ)| ≤
            |R.eval ξ + U.eval (k : ℝ)| + |R.eval ξ - R.eval r| := by
          have heq : R.eval r + U.eval (k : ℝ) =
              (R.eval ξ + U.eval (k : ℝ)) - (R.eval ξ - R.eval r) := by ring
          exact heq ▸ abs_sub _ _
        have hhalf : ε₁ / 2 ≤ |R.eval ξ + U.eval (k : ℝ)| := by linarith
        exact (min_le_left _ _).trans
          (hhalf.trans (by rw [← hre k ξ]; exact Complex.abs_re_le_norm _))

/-- Uniform positive lower bound for `A(ξ) + B(k)` on `ℤ × ℝ` when `A` takes real values on `ℝ`
and `A(ξ) + B(k)` never vanishes. -/
theorem exists_pos_lower_bound_poly_add_of_im_left (A B : ℂ[X])
    (hA : ∀ ξ : ℝ, (A.eval (ξ : ℂ)).im = 0)
    (h_ne : ∀ (k : ℤ) (ξ : ℝ), A.eval (ξ : ℂ) + B.eval (k : ℂ) ≠ 0) :
    ∃ ε > 0, ∀ (k : ℤ) (ξ : ℝ), ε ≤ ‖A.eval (ξ : ℂ) + B.eval (k : ℂ)‖ := by
  let R := polyRe A
  let U := polyRe B
  let V := polyIm B
  have hkU : ∀ k : ℤ, (B.eval (k : ℂ)).re = U.eval (k : ℝ) := fun k ↦ by simp [U]
  have hkV : ∀ k : ℤ, (B.eval (k : ℂ)).im = V.eval (k : ℝ) := fun k ↦ by simp [V]
  by_cases hV0 : V = 0
  · refine exists_pos_lower_bound_poly_add_of_im_right A B (fun k ↦ ?_) h_ne
    rw [hkV k, hV0, Polynomial.eval_zero]
  · let T : Set ℤ := {k : ℤ | V.eval (k : ℝ) ≠ 0}
    let Vc : ℂ[X] := V.map (algebraMap ℝ ℂ)
    have hVc_eq : ∀ k : ℤ, Vc.eval (k : ℂ) = Complex.ofReal (V.eval (k : ℝ)) := fun k ↦ by
      simpa [Vc] using eval_map_real_ofReal V (k : ℝ)
    have hVc_ne : ∀ k ∈ T, Vc.eval (k : ℂ) ≠ 0 := fun k hk ↦ by
      rw [hVc_eq k]
      exact Complex.ofReal_ne_zero.mpr hk
    obtain ⟨ε₁, hε₁, hT_bound⟩ := exists_pos_lower_bound_eval_int_on Vc T hVc_ne
    have hTc_fin : {k : ℤ | V.eval (k : ℝ) = 0}.Finite := by
      refine Set.Finite.of_finite_image (f := (Int.cast : ℤ → ℝ))
        ((Polynomial.finite_setOfPred_isRoot hV0).subset ?_) Int.cast_injective.injOn
      rintro _ ⟨k, hk, rfl⟩
      exact hk
    rcases {k : ℤ | V.eval (k : ℝ) = 0}.eq_empty_or_nonempty with hTc_empty | hTc_ne
    · refine ⟨ε₁, hε₁, fun k ξ ↦ ?_⟩
      have hk : k ∈ T := fun h0 ↦ by
        have : k ∈ {k : ℤ | V.eval (k : ℝ) = 0} := h0
        rw [hTc_empty] at this
        exact this
      have hb := hT_bound k hk
      rw [hVc_eq k, Complex.norm_real, Real.norm_eq_abs] at hb
      have him_eq : (A.eval (ξ : ℂ) + B.eval (k : ℂ)).im = V.eval (k : ℝ) := by
        rw [Complex.add_im, hA ξ, zero_add, hkV k]
      exact (him_eq ▸ hb).trans (Complex.abs_im_le_norm _)
    · classical
      let F := hTc_fin.toFinset
      have h_for_k : ∀ k : F, ∃ ε_k > 0, ∀ ξ : ℝ, ε_k ≤ |R.eval ξ + U.eval (k.1 : ℝ)| := by
        intro k
        have hk0 : V.eval (k.1 : ℝ) = 0 := hTc_fin.mem_toFinset.mp k.2
        let Rk : ℝ[X] := R + Polynomial.C (U.eval (k.1 : ℝ))
        have hRk_ne : ∀ ξ ∈ (Set.univ : Set ℝ), Rk.eval ξ ≠ 0 := fun ξ _ h0 ↦ by
          apply h_ne k.1 ξ
          apply Complex.ext
          · have hre_eq : (A.eval (ξ : ℂ) + B.eval (k.1 : ℂ)).re = Rk.eval ξ := by
              simp [Rk, R, hkU k.1]
            rw [hre_eq, h0, Complex.zero_re]
          · rw [Complex.add_im, hA ξ, hkV k.1, hk0, add_zero, Complex.zero_im]
        obtain ⟨ε_k, hε_k, hbk⟩ :=
          exists_pos_lower_bound_real_poly_on_closed Rk isClosed_univ hRk_ne
        exact ⟨ε_k, hε_k, fun ξ ↦ by simpa [Rk] using hbk ξ (Set.mem_univ ξ)⟩
      choose εF hεF_pos hεF_bound using h_for_k
      have hF_attach : F.attach.Nonempty :=
        Finset.attach_nonempty_iff.mpr (hTc_fin.toFinset_nonempty.mpr hTc_ne)
      obtain ⟨k_min, _, hmin_ε⟩ := F.attach.exists_min_image (fun x ↦ εF ⟨x.1, x.2⟩) hF_attach
      let ε₂ := εF ⟨k_min.1, k_min.2⟩
      refine ⟨min ε₁ ε₂, lt_min hε₁ (hεF_pos ⟨k_min.1, k_min.2⟩), fun k ξ ↦ ?_⟩
      by_cases hk0 : V.eval (k : ℝ) = 0
      · have hkF : k ∈ F := hTc_fin.mem_toFinset.mpr hk0
        have hb1 : ε₂ ≤ |R.eval ξ + U.eval (k : ℝ)| :=
          (hmin_ε ⟨k, hkF⟩ (Finset.mem_attach _ _)).trans (hεF_bound ⟨k, hkF⟩ ξ)
        have hre_eq : (A.eval (ξ : ℂ) + B.eval (k : ℂ)).re = R.eval ξ + U.eval (k : ℝ) := by
          simp [R, hkU k]
        exact (min_le_right _ _).trans ((hre_eq ▸ hb1).trans (Complex.abs_re_le_norm _))
      · have hb := hT_bound k hk0
        rw [hVc_eq k, Complex.norm_real, Real.norm_eq_abs] at hb
        have him_eq : (A.eval (ξ : ℂ) + B.eval (k : ℂ)).im = V.eval (k : ℝ) := by
          rw [Complex.add_im, hA ξ, zero_add, hkV k]
        exact (min_le_left _ _).trans ((him_eq ▸ hb).trans (Complex.abs_im_le_norm _))

/-- Uniform positive lower bound for `A(ξ) + B(k)` on `ℤ × ℝ` whenever `A(ξ) + B(k)` never
vanishes and there is a nonzero `u : ℂ` rotating either `A(ℝ)` or `B(ℤ)` onto the real axis. -/
theorem exists_pos_lower_bound_poly_add_of_collinear (A B : ℂ[X]) {u : ℂ} (hu : u ≠ 0)
    (hcol : (∀ ξ : ℝ, (u * A.eval (ξ : ℂ)).im = 0) ∨ (∀ k : ℤ, (u * B.eval (k : ℂ)).im = 0))
    (h_ne : ∀ (k : ℤ) (ξ : ℝ), A.eval (ξ : ℂ) + B.eval (k : ℂ) ≠ 0) :
    ∃ ε > 0, ∀ (k : ℤ) (ξ : ℝ), ε ≤ ‖A.eval (ξ : ℂ) + B.eval (k : ℂ)‖ := by
  let A' := Polynomial.C u * A
  let B' := Polynomial.C u * B
  have h_ne' : ∀ (k : ℤ) (ξ : ℝ), A'.eval (ξ : ℂ) + B'.eval (k : ℂ) ≠ 0 := fun k ξ ↦ by
    simp only [A', B', Polynomial.eval_mul, Polynomial.eval_C, ← mul_add]
    exact mul_ne_zero hu (h_ne k ξ)
  have hex : ∃ ε₀ > 0, ∀ (k : ℤ) (ξ : ℝ), ε₀ ≤ ‖A'.eval (ξ : ℂ) + B'.eval (k : ℂ)‖ := by
    rcases hcol with hA | hB
    · exact exists_pos_lower_bound_poly_add_of_im_left A' B' (fun ξ ↦ by simpa [A'] using hA ξ)
        h_ne'
    · exact exists_pos_lower_bound_poly_add_of_im_right A' B' (fun k ↦ by simpa [B'] using hB k)
        h_ne'
  obtain ⟨ε₀, hε₀, hbound⟩ := hex
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  refine ⟨ε₀ / ‖u‖, div_pos hε₀ hu_pos, fun k ξ ↦ ?_⟩
  rw [div_le_iff₀' hu_pos]
  simpa [A', B', ← mul_add, norm_mul] using hbound k ξ

/-- Uniform positive lower bound for `P(ξ) + Q(k)` on `ℤ × ℝ` when `P` or `Q` has real
coefficients and `P(ξ) + Q(k)` never vanishes. -/
theorem exists_pos_lower_bound_poly_add (P Q : ℂ[X])
    (h_real : HasRealCoeffs P ∨ HasRealCoeffs Q)
    (h_ne : ∀ (k : ℤ) (ξ : ℝ), P.eval (ξ : ℂ) + Q.eval (k : ℂ) ≠ 0) :
    ∃ ε > 0, ∀ (k : ℤ) (ξ : ℝ), ε ≤ ‖P.eval (ξ : ℂ) + Q.eval (k : ℂ)‖ := by
  refine exists_pos_lower_bound_poly_add_of_collinear P Q one_ne_zero ?_ h_ne
  rcases h_real with hP | hQ
  · exact Or.inl fun ξ ↦ by simpa using (hasRealCoeffs_iff_forall_real_im_eq_zero P).mp hP ξ
  · exact Or.inr fun k ↦ by simpa using (hasRealCoeffs_iff_forall_int_im_eq_zero Q).mp hQ k

/-- Uniform positive lower bound for the differential-operator Fourier symbol `P(i ξ) + Q(i k)` on
`ℤ × ℝ` whenever `P(i ·)` or `Q(i ·)` is either real-valued or purely imaginary on `ℝ` and
`P(i ξ) + Q(i k)` never vanishes. -/
theorem exists_pos_lower_bound_fourierSymbol_add (P Q : ℂ[X])
    (h_line :
      HasRealCoeffs (fourierSymbolPoly P) ∨
      HasRealCoeffs (fourierSymbolPoly Q) ∨
      HasRealCoeffs (Polynomial.C Complex.I * fourierSymbolPoly P) ∨
      HasRealCoeffs (Polynomial.C Complex.I * fourierSymbolPoly Q))
    (h_ne : ∀ (k : ℤ) (ξ : ℝ),
      P.eval (Complex.I * (ξ : ℂ)) + Q.eval (Complex.I * (k : ℂ)) ≠ 0) :
    ∃ ε > 0, ∀ (k : ℤ) (ξ : ℝ),
      ε ≤ ‖P.eval (Complex.I * (ξ : ℂ)) + Q.eval (Complex.I * (k : ℂ))‖ := by
  let A := fourierSymbolPoly P
  let B := fourierSymbolPoly Q
  have hAB_ne : ∀ (k : ℤ) (ξ : ℝ), A.eval (ξ : ℂ) + B.eval (k : ℂ) ≠ 0 := fun k ξ ↦ by
    simpa [A, B] using h_ne k ξ
  rcases h_line with hAP | hBQ | hIAP | hIBQ
  · obtain ⟨ε, hε, hb⟩ := exists_pos_lower_bound_poly_add A B (Or.inl hAP) hAB_ne
    exact ⟨ε, hε, fun k ξ ↦ by simpa [A, B] using hb k ξ⟩
  · obtain ⟨ε, hε, hb⟩ := exists_pos_lower_bound_poly_add A B (Or.inr hBQ) hAB_ne
    exact ⟨ε, hε, fun k ξ ↦ by simpa [A, B] using hb k ξ⟩
  · obtain ⟨ε, hε, hb⟩ := exists_pos_lower_bound_poly_add_of_collinear A B Complex.I_ne_zero
      (Or.inl fun ξ ↦ by
        simpa [A] using (hasRealCoeffs_iff_forall_real_im_eq_zero _).mp hIAP ξ) hAB_ne
    exact ⟨ε, hε, fun k ξ ↦ by simpa [A, B] using hb k ξ⟩
  · obtain ⟨ε, hε, hb⟩ := exists_pos_lower_bound_poly_add_of_collinear A B Complex.I_ne_zero
      (Or.inr fun k ↦ by
        simpa [B] using (hasRealCoeffs_iff_forall_int_im_eq_zero _).mp hIBQ k) hAB_ne
    exact ⟨ε, hε, fun k ξ ↦ by simpa [A, B] using hb k ξ⟩

/-- Witness showing that non-vanishing of `p(ξ) + q(k)` on `ℤ × ℝ` does not imply non-vanishing
of the differential-operator Fourier symbol `p(i ξ) + q(i k)`: for `p = X^2` and `q = X^2 + 1`,
both have real coefficients and `p(ξ) + q(k) = ξ^2 + k^2 + 1 ≠ 0`, yet `p(i · 1) + q(i · 0) = 0`. -/
theorem exists_real_poly_add_pos_and_fourierSymbol_zero :
    ∃ p q : ℂ[X],
      0 < p.natDegree ∧ 0 < q.natDegree ∧ HasRealCoeffs p ∧ HasRealCoeffs q ∧
      (∀ (k : ℤ) (ξ : ℝ), p.eval (ξ : ℂ) + q.eval (k : ℂ) ≠ 0) ∧
      p.eval (Complex.I * ((1 : ℝ) : ℂ)) + q.eval (Complex.I * ((0 : ℤ) : ℂ)) = 0 := by
  have hq_deg : (Polynomial.X ^ 2 + 1 : ℂ[X]).natDegree = 2 := by compute_degree!
  refine ⟨Polynomial.X ^ 2, Polynomial.X ^ 2 + 1, by simp, by omega, ?_, ?_, ?_, by simp⟩
  · intro n; by_cases hn : n = 2 <;> simp [hn]
  · intro n
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    split_ifs <;> simp
  · intro k ξ h0
    have hre := congr_arg Complex.re h0
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      ← Complex.ofReal_pow, ← Complex.ofReal_intCast, Complex.add_re, Complex.ofReal_re,
      Complex.one_re, Complex.zero_re] at hre
    nlinarith [sq_nonneg ξ, sq_nonneg (k : ℝ)]

/-- Witness showing that non-vanishing of `p(i ξ) + q(i k)` on `ℤ × ℝ` does not imply
non-vanishing of `p(ξ) + q(k)`: for `p = -X^2` and `q = -X^2 + 1`, `p(1) + q(0) = 0` while
`‖p(i ξ) + q(i k)‖ ≥ 1` for all `(k, ξ) ∈ ℤ × ℝ`. -/
theorem exists_real_poly_add_zero_and_fourierSymbol_lower_bound :
    ∃ p q : ℂ[X],
      0 < p.natDegree ∧ 0 < q.natDegree ∧ HasRealCoeffs p ∧ HasRealCoeffs q ∧
      p.eval ((1 : ℝ) : ℂ) + q.eval ((0 : ℤ) : ℂ) = 0 ∧
      ∀ (k : ℤ) (ξ : ℝ),
        1 ≤ ‖p.eval (Complex.I * (ξ : ℂ)) + q.eval (Complex.I * (k : ℂ))‖ := by
  have hq_deg : (-Polynomial.X ^ 2 + 1 : ℂ[X]).natDegree = 2 := by compute_degree!
  refine ⟨-Polynomial.X ^ 2, -Polynomial.X ^ 2 + 1, by simp, by omega, ?_, ?_, by simp, ?_⟩
  · intro n; by_cases hn : n = 2 <;> simp [hn]
  · intro n
    rw [Polynomial.coeff_add, Polynomial.coeff_neg, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    split_ifs <;> simp
  · intro k ξ
    have heval :
        (-Polynomial.X ^ 2 : ℂ[X]).eval (Complex.I * (ξ : ℂ)) +
          (-Polynomial.X ^ 2 + 1 : ℂ[X]).eval (Complex.I * (k : ℂ)) =
          Complex.ofReal (ξ ^ 2 + (k : ℝ) ^ 2 + 1) := by
      simp only [Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, mul_pow, Complex.I_sq]
      push_cast
      ring
    rw [heval, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg ξ, sq_nonneg (k : ℝ)]

/-- Witness showing that for mixed-parity real polynomials `p = -X^2 - X` and `q = X^2 + X + 1`,
the differential-operator symbol `p(i ξ) + q(i k) = (ξ^2 - k^2 + 1) + i (k - ξ)` never vanishes on
`ℤ × ℝ`, yet its infimum over `ℤ × ℝ` is `0`. -/
theorem exists_mixed_parity_real_poly_fourierSymbol_inf_zero :
    ∃ p q : ℂ[X],
      0 < p.natDegree ∧ 0 < q.natDegree ∧ HasRealCoeffs p ∧ HasRealCoeffs q ∧
      (∀ (k : ℤ) (ξ : ℝ),
        p.eval (Complex.I * (ξ : ℂ)) + q.eval (Complex.I * (k : ℂ)) ≠ 0) ∧
      ∀ ε > 0, ∃ (k : ℤ) (ξ : ℝ),
        ‖p.eval (Complex.I * (ξ : ℂ)) + q.eval (Complex.I * (k : ℂ))‖ < ε := by
  let p : ℂ[X] := -Polynomial.X ^ 2 - Polynomial.X
  let q : ℂ[X] := Polynomial.X ^ 2 + Polynomial.X + 1
  have hp_deg : p.natDegree = 2 := by dsimp [p]; compute_degree!
  have hq_deg : q.natDegree = 2 := by dsimp [q]; compute_degree!
  have hsym : ∀ (k : ℤ) (ξ : ℝ),
      p.eval (Complex.I * (ξ : ℂ)) + q.eval (Complex.I * (k : ℂ)) =
        Complex.ofReal (ξ ^ 2 - (k : ℝ) ^ 2 + 1) + Complex.I * Complex.ofReal ((k : ℝ) - ξ) := by
    intro k ξ
    simp only [p, q, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_neg,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, mul_pow, Complex.I_sq]
    push_cast
    ring
  refine ⟨p, q, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · intro n
    simp only [p, Polynomial.coeff_sub, Polynomial.coeff_neg, Polynomial.coeff_X_pow,
      Polynomial.coeff_X]
    split_ifs <;> simp
  · intro n
    simp only [q, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_one]
    split_ifs <;> simp
  · intro k ξ h0
    rw [hsym] at h0
    let u : ℝ := ξ ^ 2 - (k : ℝ) ^ 2 + 1
    let v : ℝ := (k : ℝ) - ξ
    have h0' : Complex.ofReal u + Complex.I * Complex.ofReal v = 0 := h0
    have hv : v = 0 := by simpa using congr_arg Complex.im h0'
    have hu : u = 0 := by simpa using congr_arg Complex.re h0'
    have hξk : ξ = (k : ℝ) := by dsimp [v] at hv; linarith
    dsimp [u] at hu
    rw [hξk] at hu
    linarith
  · intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    let M : ℕ := N + 1
    have hM_pos : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
    let ξ : ℝ := Real.sqrt ((M : ℝ) ^ 2 - 1)
    have hξ_sq : ξ ^ 2 = (M : ℝ) ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
    have hξ_nonneg : 0 ≤ ξ := Real.sqrt_nonneg _
    have hξ_le : ξ ≤ (M : ℝ) := by nlinarith
    refine ⟨(M : ℤ), ξ, ?_⟩
    rw [hsym, Int.cast_natCast, hξ_sq]
    have hsimp :
        Complex.ofReal ((M : ℝ) ^ 2 - 1 - (M : ℝ) ^ 2 + 1) +
          Complex.I * Complex.ofReal ((M : ℝ) - ξ) =
          Complex.I * Complex.ofReal ((M : ℝ) - ξ) := by
      ring_nf; simp
    rw [hsimp, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hξ_le)]
    have hprod : ((M : ℝ) - ξ) * ((M : ℝ) + ξ) = 1 := by nlinarith
    have hdenom_pos : 0 < (M : ℝ) + ξ := by linarith
    have heq_div : (M : ℝ) - ξ = 1 / ((M : ℝ) + ξ) := (eq_div_iff hdenom_pos.ne').mpr hprod
    have hle_div : 1 / ((M : ℝ) + ξ) ≤ 1 / (N + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by simp [M]; linarith)
    exact (heq_div.trans_le hle_div).trans_lt hN

/-! ### 4. Smoothness and Iterated Derivative Bounds for Reciprocals of Polynomials -/

/-- The real-variable derivative of `x ↦ P.eval (x : ℂ)` at `ξ : ℝ` is `P.derivative.eval (ξ : ℂ)`.
-/
theorem hasDerivAt_eval_ofReal (P : ℂ[X]) (ξ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ P.eval (x : ℂ)) (P.derivative.eval (ξ : ℂ)) ξ :=
  (P.hasDerivAt (ξ : ℂ)).comp_ofReal

/-- Evaluating any complex polynomial along the real axis `x ↦ P.eval (x : ℂ)` is `C^n` (and in
particular `C^∞`) over `ℝ`. -/
theorem contDiff_eval_ofReal (P : ℂ[X]) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x : ℝ ↦ P.eval (x : ℂ)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.eval_add] using hp.add hq
  | monomial m a =>
    simpa only [Polynomial.eval_monomial, Complex.ofRealCLM_apply] using
      contDiff_const.mul (Complex.ofRealCLM.contDiff.pow m)

/-- If `P.eval (ξ : ℂ) + w ≠ 0` for all `ξ : ℝ`, then `x ↦ (P.eval (x : ℂ) + w)⁻¹` is `C^n` over
`ℝ`. -/
theorem contDiff_inv_poly_add (P : ℂ[X]) {w : ℂ} (hw : ∀ ξ : ℝ, P.eval (ξ : ℂ) + w ≠ 0)
    {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x : ℝ ↦ (P.eval (x : ℂ) + w)⁻¹) :=
  ((contDiff_eval_ofReal P).add contDiff_const).inv hw

/-- If `P.eval (ξ : ℂ) + w ≠ 0` for all `ξ : ℝ` and `f : ℝ → ℂ` is `C^n`, then
`x ↦ f x * (P.eval (x : ℂ) + w)⁻¹` is `C^n` over `ℝ`. -/
theorem contDiff_mul_inv_poly_add (P : ℂ[X]) {w : ℂ} (hw : ∀ ξ : ℝ, P.eval (ξ : ℂ) + w ≠ 0)
    {f : ℝ → ℂ} {n : WithTop ℕ∞} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x : ℝ ↦ f x * (P.eval (x : ℂ) + w)⁻¹) :=
  hf.mul (contDiff_inv_poly_add P hw)

/-- Shift-independent numerator polynomials appearing in the `β`-th `ξ`-derivative of
`(P(ξ) + w)⁻¹`:
`∂_ξ^β ((P(ξ) + w)⁻¹) = ∑_{r=0}^β invDerivNumer P β r (ξ) * ((P(ξ) + w) ^ (r + 1))⁻¹`. -/
private noncomputable def invDerivNumer (P : ℂ[X]) : ℕ → ℕ → ℂ[X]
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | β + 1, 0 => (invDerivNumer P β 0).derivative
  | β + 1, r + 1 =>
    (invDerivNumer P β (r + 1)).derivative -
      Polynomial.C ((r + 1 : ℕ) : ℂ) * invDerivNumer P β r * P.derivative

private theorem invDerivNumer_eq_zero_of_lt (P : ℂ[X]) :
    ∀ {β r : ℕ}, β < r → invDerivNumer P β r = 0
  | 0, _ + 1, _ => rfl
  | β + 1, r + 1, h => by
    simp [invDerivNumer, invDerivNumer_eq_zero_of_lt P (Nat.lt_trans (Nat.lt_succ_self β) h),
      invDerivNumer_eq_zero_of_lt P (Nat.lt_of_succ_lt_succ h)]

private theorem natDegree_invDerivNumer_le (P : ℂ[X]) :
    ∀ (β r : ℕ), (invDerivNumer P β r).natDegree ≤ r * (P.natDegree - 1)
  | 0, 0 => by simp [invDerivNumer]
  | 0, r + 1 => by simp [invDerivNumer]
  | β + 1, 0 => by
    calc (invDerivNumer P (β + 1) 0).natDegree
        ≤ (invDerivNumer P β 0).natDegree - 1 := Polynomial.natDegree_derivative_le _
      _ ≤ 0 * (P.natDegree - 1) := by have := natDegree_invDerivNumer_le P β 0; omega
  | β + 1, r + 1 => by
    by_cases hP0 : P.natDegree = 0
    · have hderiv0 : P.derivative = 0 := Polynomial.derivative_of_natDegree_zero hP0
      have hterm : invDerivNumer P (β + 1) (r + 1) = (invDerivNumer P β (r + 1)).derivative := by
        simp [invDerivNumer, hderiv0]
      rw [hterm]
      calc (invDerivNumer P β (r + 1)).derivative.natDegree
          ≤ (invDerivNumer P β (r + 1)).natDegree - 1 := Polynomial.natDegree_derivative_le _
        _ ≤ (r + 1) * (P.natDegree - 1) := by
          have := natDegree_invDerivNumer_le P β (r + 1); omega
    · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · calc (invDerivNumer P β (r + 1)).derivative.natDegree
            ≤ (invDerivNumer P β (r + 1)).natDegree - 1 := Polynomial.natDegree_derivative_le _
          _ ≤ (r + 1) * (P.natDegree - 1) := by
            have := natDegree_invDerivNumer_le P β (r + 1); omega
      · refine Polynomial.natDegree_mul_le.trans ?_
        have hC : (Polynomial.C ((r + 1 : ℕ) : ℂ) * invDerivNumer P β r).natDegree ≤
            r * (P.natDegree - 1) :=
          Polynomial.natDegree_mul_le.trans (by simpa using natDegree_invDerivNumer_le P β r)
        calc (Polynomial.C ((r + 1 : ℕ) : ℂ) * invDerivNumer P β r).natDegree +
              P.derivative.natDegree
            ≤ r * (P.natDegree - 1) + (P.natDegree - 1) :=
              add_le_add hC (Polynomial.natDegree_derivative_le P)
          _ = (r + 1) * (P.natDegree - 1) := by ring

private theorem hasDerivAt_poly_div_pow_add (P Q : ℂ[X]) {w : ℂ}
    (hw : ∀ ξ : ℝ, P.eval (ξ : ℂ) + w ≠ 0) (r : ℕ) (ξ : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦ Q.eval (x : ℂ) * ((P.eval (x : ℂ) + w) ^ (r + 1))⁻¹)
      (Q.derivative.eval (ξ : ℂ) * ((P.eval (ξ : ℂ) + w) ^ (r + 1))⁻¹ -
        (((r + 1 : ℕ) : ℂ) * Q.eval (ξ : ℂ) * P.derivative.eval (ξ : ℂ)) *
          ((P.eval (ξ : ℂ) + w) ^ (r + 2))⁻¹)
      ξ := by
  let z : ℂ := (ξ : ℂ)
  have hpow : HasDerivAt (fun w0 : ℂ ↦ (P.eval w0 + w) ^ (r + 1))
      (((r + 1 : ℕ) : ℂ) * (P.eval z + w) ^ r * P.derivative.eval z) z := by
    simpa [Nat.add_sub_cancel] using ((P.hasDerivAt z).add_const w).fun_pow (r + 1)
  have hpow_ne : (P.eval z + w) ^ (r + 1) ≠ 0 := pow_ne_zero (r + 1) (hw ξ)
  have hmul_c := (Q.hasDerivAt z).fun_mul (hpow.fun_inv hpow_ne)
  have hc : HasDerivAt (fun w0 : ℂ ↦ Q.eval w0 * ((P.eval w0 + w) ^ (r + 1))⁻¹)
      (Q.derivative.eval z * ((P.eval z + w) ^ (r + 1))⁻¹ -
        (((r + 1 : ℕ) : ℂ) * Q.eval z * P.derivative.eval z) *
          ((P.eval z + w) ^ (r + 2))⁻¹) z := by
    refine hmul_c.congr_deriv ?_
    have hw_ne : P.eval z + w ≠ 0 := hw ξ
    field_simp [hw_ne]
    ring
  exact hc.comp_ofReal

private theorem iteratedDeriv_inv_poly_add_eq (P : ℂ[X]) {w : ℂ}
    (hw : ∀ ξ : ℝ, P.eval (ξ : ℂ) + w ≠ 0) :
    ∀ (β : ℕ) (ξ : ℝ),
      iteratedDeriv β (fun x : ℝ ↦ (P.eval (x : ℂ) + w)⁻¹) ξ =
        ∑ r ∈ Finset.range (β + 1),
          (invDerivNumer P β r).eval (ξ : ℂ) * ((P.eval (ξ : ℂ) + w) ^ (r + 1))⁻¹
  | 0, ξ => by simp [invDerivNumer]
  | β + 1, ξ => by
    rw [iteratedDeriv_succ]
    have hfun :
        iteratedDeriv β (fun x : ℝ ↦ (P.eval (x : ℂ) + w)⁻¹) =
          fun x : ℝ ↦ ∑ r ∈ Finset.range (β + 1),
            (invDerivNumer P β r).eval (x : ℂ) * ((P.eval (x : ℂ) + w) ^ (r + 1))⁻¹ :=
      funext (iteratedDeriv_inv_poly_add_eq P hw β)
    rw [hfun]
    have hsum_deriv := HasDerivAt.fun_sum (u := Finset.range (β + 1)) fun r _ ↦
      hasDerivAt_poly_div_pow_add P (invDerivNumer P β r) hw r ξ
    rw [hsum_deriv.deriv, Finset.sum_sub_distrib]
    have hleft :
        (∑ r ∈ Finset.range (β + 1),
          (invDerivNumer P β r).derivative.eval (ξ : ℂ) * ((P.eval (ξ : ℂ) + w) ^ (r + 1))⁻¹) =
        ∑ r ∈ Finset.range (β + 2),
          (invDerivNumer P β r).derivative.eval (ξ : ℂ) * ((P.eval (ξ : ℂ) + w) ^ (r + 1))⁻¹ := by
      symm
      rw [Finset.sum_range_succ, invDerivNumer_eq_zero_of_lt P (Nat.lt_succ_self β),
        Polynomial.derivative_zero, Polynomial.eval_zero, zero_mul, add_zero]
    rw [hleft, Finset.sum_range_succ' _ (β + 1), Finset.sum_range_succ' _ (β + 1)]
    simp only [zero_add, pow_one, invDerivNumer, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, sub_mul, Finset.sum_sub_distrib]
    ring

private noncomputable def coeffNormSum (Q : ℂ[X]) : ℝ :=
  ∑ j ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff j‖

private theorem coeffNormSum_nonneg (Q : ℂ[X]) : 0 ≤ coeffNormSum Q :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

private theorem norm_eval_ofReal_le_coeffNormSum_mul_pow (Q : ℂ[X]) {M : ℕ}
    (hM : Q.natDegree ≤ M) (ξ : ℝ) :
    ‖Q.eval (ξ : ℂ)‖ ≤ coeffNormSum Q * (1 + |ξ|) ^ M := by
  rw [Polynomial.eval_eq_sum_range, coeffNormSum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hjM : j ≤ M := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hM
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  gcongr
  exact (pow_le_pow_left₀ (abs_nonneg ξ) (by linarith) j).trans
    (pow_le_pow_right₀ (by linarith [abs_nonneg ξ]) hjM)

/-- Uniform polynomial-growth bound on the `β`-th derivative of `x ↦ (P.eval (x : ℂ) + w)⁻¹`:
for any `P : ℂ[X]`, `ε > 0`, and `β : ℕ`, there exists `C > 0` (independent of `w : ℂ`) such that
whenever `∀ ξ : ℝ, ε ≤ ‖P.eval (ξ : ℂ) + w‖`, one has
`‖iteratedDeriv β (fun x ↦ (P.eval (x : ℂ) + w)⁻¹) ξ‖ ≤ C * (1 + |ξ|) ^ (β * (P.natDegree - 1))`
for all `ξ : ℝ`. -/
theorem exists_norm_iteratedDeriv_inv_poly_add_le (P : ℂ[X]) {ε : ℝ} (hε : 0 < ε) (β : ℕ) :
    ∃ C > 0, ∀ (w : ℂ), (∀ ξ : ℝ, ε ≤ ‖P.eval (ξ : ℂ) + w‖) →
      ∀ ξ : ℝ,
        ‖iteratedDeriv β (fun x : ℝ ↦ (P.eval (x : ℂ) + w)⁻¹) ξ‖ ≤
          C * (1 + |ξ|) ^ (β * (P.natDegree - 1)) := by
  let C₀ : ℝ :=
    ∑ r ∈ Finset.range (β + 1), coeffNormSum (invDerivNumer P β r) * (ε ^ (r + 1))⁻¹
  refine ⟨max 1 C₀, lt_of_lt_of_le zero_lt_one (le_max_left 1 C₀), fun w hw ξ ↦ ?_⟩
  have hw_ne : ∀ x : ℝ, P.eval (x : ℂ) + w ≠ 0 := fun x h0 ↦ by
    have := hw x; rw [h0, norm_zero] at this; linarith
  rw [iteratedDeriv_inv_poly_add_eq P hw_ne β ξ]
  refine (norm_sum_le _ _).trans ?_
  calc
    (∑ r ∈ Finset.range (β + 1),
        ‖(invDerivNumer P β r).eval (ξ : ℂ) * ((P.eval (ξ : ℂ) + w) ^ (r + 1))⁻¹‖)
      ≤ ∑ r ∈ Finset.range (β + 1),
          (coeffNormSum (invDerivNumer P β r) * (1 + |ξ|) ^ (β * (P.natDegree - 1))) *
            (ε ^ (r + 1))⁻¹ := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        rw [norm_mul, norm_inv, norm_pow]
        have hrβ : r ≤ β := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hdeg : (invDerivNumer P β r).natDegree ≤ β * (P.natDegree - 1) :=
          (natDegree_invDerivNumer_le P β r).trans (Nat.mul_le_mul_right _ hrβ)
        have hnum := norm_eval_ofReal_le_coeffNormSum_mul_pow (invDerivNumer P β r) hdeg ξ
        have hden : (‖P.eval (ξ : ℂ) + w‖ ^ (r + 1))⁻¹ ≤ (ε ^ (r + 1))⁻¹ :=
          inv_anti₀ (pow_pos hε _) (pow_le_pow_left₀ hε.le (hw ξ) (r + 1))
        exact mul_le_mul hnum hden (by positivity)
          (mul_nonneg (coeffNormSum_nonneg _) (by positivity))
    _ = C₀ * (1 + |ξ|) ^ (β * (P.natDegree - 1)) := by
        simp only [C₀, Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
    _ ≤ max 1 C₀ * (1 + |ξ|) ^ (β * (P.natDegree - 1)) := by
        gcongr; exact le_max_right 1 C₀

/-- Leibniz rule bound for `x ↦ f x * (P.eval (x : ℂ) + w)⁻¹` with a constant `C > 0` independent
of both `w : ℂ` and `f : ℝ → ℂ`. -/
theorem exists_norm_iteratedDeriv_mul_inv_poly_add_le (P : ℂ[X]) {ε : ℝ} (hε : 0 < ε) (β : ℕ) :
    ∃ C > 0, ∀ (w : ℂ), (∀ ξ : ℝ, ε ≤ ‖P.eval (ξ : ℂ) + w‖) →
      ∀ (f : ℝ → ℂ), ContDiff ℝ β f → ∀ ξ : ℝ,
        ‖iteratedDeriv β (fun x : ℝ ↦ f x * (P.eval (x : ℂ) + w)⁻¹) ξ‖ ≤
          C * (1 + |ξ|) ^ (β * (P.natDegree - 1)) *
            ∑ j ∈ Finset.range (β + 1), ‖iteratedDeriv j f ξ‖ := by
  have h_each : ∀ i : Fin (β + 1), ∃ Ci > 0, ∀ (w : ℂ), (∀ ξ : ℝ, ε ≤ ‖P.eval (ξ : ℂ) + w‖) →
      ∀ ξ : ℝ,
        ‖iteratedDeriv (β - i.1) (fun x : ℝ ↦ (P.eval (x : ℂ) + w)⁻¹) ξ‖ ≤
          Ci * (1 + |ξ|) ^ ((β - i.1) * (P.natDegree - 1)) :=
    fun i ↦ exists_norm_iteratedDeriv_inv_poly_add_le P hε (β - i.1)
  choose CF hCF_pos hCF_bound using h_each
  let Cmax : ℝ := ∑ i : Fin (β + 1), (β.choose i.1 : ℝ) * CF i
  refine ⟨max 1 Cmax, lt_of_lt_of_le zero_lt_one (le_max_left 1 Cmax), fun w hw f hf ξ ↦ ?_⟩
  have hw_ne : ∀ x : ℝ, P.eval (x : ℂ) + w ≠ 0 := fun x h0 ↦ by
    have := hw x; rw [h0, norm_zero] at this; linarith
  have hg : ContDiff ℝ β (fun x : ℝ ↦ (P.eval (x : ℂ) + w)⁻¹) := contDiff_inv_poly_add P hw_ne
  rw [iteratedDeriv_fun_mul (x := ξ) hf.contDiffAt hg.contDiffAt]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  let jFin : Fin (β + 1) := ⟨j, Finset.mem_range.mp hj⟩
  rw [norm_mul, norm_mul, Complex.norm_natCast]
  have hinv_j :
      ‖iteratedDeriv (β - j) (fun x : ℝ ↦ (P.eval (x : ℂ) + w)⁻¹) ξ‖ ≤
        CF jFin * (1 + |ξ|) ^ (β * (P.natDegree - 1)) :=
    (hCF_bound jFin w hw ξ).trans <| mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith [abs_nonneg ξ]) (Nat.mul_le_mul_right _ (Nat.sub_le β j)))
      (hCF_pos jFin).le
  have hterm_le : (β.choose j : ℝ) * CF jFin ≤ max 1 Cmax :=
    (Finset.single_le_sum (f := fun i : Fin (β + 1) ↦ (β.choose i.1 : ℝ) * CF i)
      (fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hCF_pos i).le) (Finset.mem_univ jFin)).trans
      (le_max_right 1 Cmax)
  calc
    (β.choose j : ℝ) * ‖iteratedDeriv j f ξ‖ *
        ‖iteratedDeriv (β - j) (fun x : ℝ ↦ (P.eval (x : ℂ) + w)⁻¹) ξ‖
      ≤ (β.choose j : ℝ) * ‖iteratedDeriv j f ξ‖ *
          (CF jFin * (1 + |ξ|) ^ (β * (P.natDegree - 1))) := by gcongr
    _ = ((β.choose j : ℝ) * CF jFin) * (1 + |ξ|) ^ (β * (P.natDegree - 1)) *
          ‖iteratedDeriv j f ξ‖ := by ring
    _ ≤ max 1 Cmax * (1 + |ξ|) ^ (β * (P.natDegree - 1)) * ‖iteratedDeriv j f ξ‖ := by gcongr

/-- Leibniz rule bound for `x ↦ f x / (I * (P.eval (x : ℂ) + w))`, matching the division formula
`f_hat(k, ξ) / (i (p(ξ) + q(k)))`. -/
theorem exists_norm_iteratedDeriv_div_I_mul_poly_add_le (P : ℂ[X]) {ε : ℝ} (hε : 0 < ε) (β : ℕ) :
    ∃ C > 0, ∀ (w : ℂ), (∀ ξ : ℝ, ε ≤ ‖P.eval (ξ : ℂ) + w‖) →
      ∀ (f : ℝ → ℂ), ContDiff ℝ β f → ∀ ξ : ℝ,
        ‖iteratedDeriv β (fun x : ℝ ↦ f x / (Complex.I * (P.eval (x : ℂ) + w))) ξ‖ ≤
          C * (1 + |ξ|) ^ (β * (P.natDegree - 1)) *
            ∑ j ∈ Finset.range (β + 1), ‖iteratedDeriv j f ξ‖ := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_iteratedDeriv_mul_inv_poly_add_le P hε β
  refine ⟨C, hC, fun w hw f hf ξ ↦ ?_⟩
  have hfun : (fun x : ℝ ↦ f x / (Complex.I * (P.eval (x : ℂ) + w))) =
      fun x : ℝ ↦ Complex.I⁻¹ * (f x * (P.eval (x : ℂ) + w)⁻¹) := by
    ext x; rw [div_eq_mul_inv, mul_inv]; ring
  rw [hfun, iteratedDeriv_const_mul_field, norm_mul, norm_inv, Complex.norm_I, inv_one, one_mul]
  exact hbound w hw f hf ξ

/-- Leibniz rule bound for the differential-operator quotient
`x ↦ f x / (P.eval (I * x) + w)`. -/
theorem exists_norm_iteratedDeriv_div_fourierSymbol_add_le
    (P : ℂ[X]) {ε : ℝ} (hε : 0 < ε) (β : ℕ) :
    ∃ C > 0, ∀ (w : ℂ), (∀ ξ : ℝ, ε ≤ ‖P.eval (Complex.I * (ξ : ℂ)) + w‖) →
      ∀ (f : ℝ → ℂ), ContDiff ℝ β f → ∀ ξ : ℝ,
        ‖iteratedDeriv β (fun x : ℝ ↦ f x / (P.eval (Complex.I * (x : ℂ)) + w)) ξ‖ ≤
          C * (1 + |ξ|) ^ (β * (P.natDegree - 1)) *
            ∑ j ∈ Finset.range (β + 1), ‖iteratedDeriv j f ξ‖ := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_norm_iteratedDeriv_mul_inv_poly_add_le (fourierSymbolPoly P) hε β
  refine ⟨C, hC, fun w hw f hf ξ ↦ ?_⟩
  have hw' : ∀ x : ℝ, ε ≤ ‖(fourierSymbolPoly P).eval (x : ℂ) + w‖ := by simpa using hw
  simpa [div_eq_mul_inv] using hbound w hw' f hf ξ

/-! ### 5. First-Order Symbols and Explicit Non-Vanishing Criteria -/

/-- The reduced first-order symbol `c₁ k + c₂ ξ - i c₃` associated to the constant-coefficient
first-order operator `L = c₁ ∂_t + c₂ ∂_x + c₃` on `𝕋¹ × ℝ`. -/
def firstOrderReducedSymbol (c₁ c₂ c₃ : ℂ) (k : ℤ) (ξ : ℝ) : ℂ :=
  c₁ * (k : ℂ) + c₂ * (ξ : ℂ) - Complex.I * c₃

/-- Unfolding lemma for `firstOrderReducedSymbol`. -/
@[simp, grind =]
theorem firstOrderReducedSymbol_apply (c₁ c₂ c₃ : ℂ) (k : ℤ) (ξ : ℝ) :
    firstOrderReducedSymbol c₁ c₂ c₃ k ξ = c₁ * (k : ℂ) + c₂ * (ξ : ℂ) - Complex.I * c₃ :=
  rfl

/-- Definition lemma for `firstOrderReducedSymbol`. -/
theorem firstOrderReducedSymbol_def (c₁ c₂ c₃ : ℂ) :
    firstOrderReducedSymbol c₁ c₂ c₃ =
      fun (k : ℤ) (ξ : ℝ) ↦ c₁ * (k : ℂ) + c₂ * (ξ : ℂ) - Complex.I * c₃ :=
  rfl

/-- The full Fourier multiplier symbol `c₁ (i k) + c₂ (i ξ) + c₃` of `L = c₁ ∂_t + c₂ ∂_x + c₃`
acting on `e^{i (k t + ξ x)}`. -/
def firstOrderFullSymbol (c₁ c₂ c₃ : ℂ) (k : ℤ) (ξ : ℝ) : ℂ :=
  c₁ * (Complex.I * (k : ℂ)) + c₂ * (Complex.I * (ξ : ℂ)) + c₃

/-- Unfolding lemma for `firstOrderFullSymbol`. -/
@[simp, grind =]
theorem firstOrderFullSymbol_apply (c₁ c₂ c₃ : ℂ) (k : ℤ) (ξ : ℝ) :
    firstOrderFullSymbol c₁ c₂ c₃ k ξ =
      c₁ * (Complex.I * (k : ℂ)) + c₂ * (Complex.I * (ξ : ℂ)) + c₃ :=
  rfl

/-- Definition lemma for `firstOrderFullSymbol`. -/
theorem firstOrderFullSymbol_def (c₁ c₂ c₃ : ℂ) :
    firstOrderFullSymbol c₁ c₂ c₃ =
      fun (k : ℤ) (ξ : ℝ) ↦ c₁ * (Complex.I * (k : ℂ)) + c₂ * (Complex.I * (ξ : ℂ)) + c₃ :=
  rfl

/-- `firstOrderFullSymbol` differs from `firstOrderReducedSymbol` by multiplication by `I`. -/
theorem firstOrderFullSymbol_eq_I_mul_reduced (c₁ c₂ c₃ : ℂ) (k : ℤ) (ξ : ℝ) :
    firstOrderFullSymbol c₁ c₂ c₃ k ξ = Complex.I * firstOrderReducedSymbol c₁ c₂ c₃ k ξ := by
  simp only [firstOrderFullSymbol_apply, firstOrderReducedSymbol_apply]
  calc
    c₁ * (Complex.I * (k : ℂ)) + c₂ * (Complex.I * (ξ : ℂ)) + c₃
      = Complex.I * (c₁ * (k : ℂ) + c₂ * (ξ : ℂ)) - Complex.I ^ 2 * c₃ := by
          rw [Complex.I_sq]; ring
    _ = Complex.I * (c₁ * (k : ℂ) + c₂ * (ξ : ℂ) - Complex.I * c₃) := by ring

/-- `firstOrderFullSymbol` and `firstOrderReducedSymbol` have identical norm everywhere. -/
theorem norm_firstOrderFullSymbol (c₁ c₂ c₃ : ℂ) (k : ℤ) (ξ : ℝ) :
    ‖firstOrderFullSymbol c₁ c₂ c₃ k ξ‖ = ‖firstOrderReducedSymbol c₁ c₂ c₃ k ξ‖ := by
  rw [firstOrderFullSymbol_eq_I_mul_reduced, norm_mul, Complex.norm_I, one_mul]

/-- `firstOrderFullSymbol` vanishes at `(k, ξ)` if and only if `firstOrderReducedSymbol` does. -/
theorem firstOrderFullSymbol_eq_zero_iff (c₁ c₂ c₃ : ℂ) (k : ℤ) (ξ : ℝ) :
    firstOrderFullSymbol c₁ c₂ c₃ k ξ = 0 ↔ firstOrderReducedSymbol c₁ c₂ c₃ k ξ = 0 := by
  rw [firstOrderFullSymbol_eq_I_mul_reduced, mul_eq_zero]
  simp [Complex.I_ne_zero]

/-- Any non-vanishing first-order reduced symbol `c₁ k + c₂ ξ - i c₃` on `ℤ × ℝ` is bounded away
from zero by a uniform `ε > 0`. -/
theorem exists_pos_lower_bound_firstOrderReducedSymbol (c₁ c₂ c₃ : ℂ)
    (h_ne : ∀ (k : ℤ) (ξ : ℝ), firstOrderReducedSymbol c₁ c₂ c₃ k ξ ≠ 0) :
    ∃ ε > 0, ∀ (k : ℤ) (ξ : ℝ), ε ≤ ‖firstOrderReducedSymbol c₁ c₂ c₃ k ξ‖ := by
  by_cases hc₁ : c₁ = 0
  · let A : ℂ[X] := Polynomial.C c₂ * Polynomial.X - Polynomial.C (Complex.I * c₃)
    have hA_ne : ∀ (k : ℤ) (ξ : ℝ), A.eval (ξ : ℂ) + (0 : ℂ[X]).eval (k : ℂ) ≠ 0 := fun k ξ ↦ by
      simpa [A, hc₁, firstOrderReducedSymbol_apply] using h_ne k ξ
    obtain ⟨ε, hε, hb⟩ := exists_pos_lower_bound_poly_add_of_im_right A 0 (by simp) hA_ne
    exact ⟨ε, hε, fun k ξ ↦ by simpa [A, hc₁, firstOrderReducedSymbol_apply] using hb k ξ⟩
  · let A : ℂ[X] := Polynomial.C c₂ * Polynomial.X - Polynomial.C (Complex.I * c₃)
    let B : ℂ[X] := Polynomial.C c₁ * Polynomial.X
    have heq : ∀ (k : ℤ) (ξ : ℝ),
        A.eval (ξ : ℂ) + B.eval (k : ℂ) = firstOrderReducedSymbol c₁ c₂ c₃ k ξ := fun k ξ ↦ by
      simp [A, B, firstOrderReducedSymbol_apply]; ring
    obtain ⟨ε, hε, hb⟩ :=
      exists_pos_lower_bound_poly_add_of_collinear A B (inv_ne_zero hc₁)
        (Or.inr fun k ↦ by
          have : c₁⁻¹ * B.eval (k : ℂ) = (k : ℂ) := by simp [B, ← mul_assoc, inv_mul_cancel₀ hc₁]
          rw [this, Complex.intCast_im])
        (fun k ξ ↦ by rw [heq]; exact h_ne k ξ)
    refine ⟨ε, hε, fun k ξ ↦ ?_⟩
    rw [← heq k ξ]
    exact hb k ξ

/-- Any non-vanishing first-order full symbol `c₁ (i k) + c₂ (i ξ) + c₃` on `ℤ × ℝ` is bounded
away from zero by a uniform `ε > 0`. -/
theorem exists_pos_lower_bound_firstOrderFullSymbol (c₁ c₂ c₃ : ℂ)
    (h_ne : ∀ (k : ℤ) (ξ : ℝ), firstOrderFullSymbol c₁ c₂ c₃ k ξ ≠ 0) :
    ∃ ε > 0, ∀ (k : ℤ) (ξ : ℝ), ε ≤ ‖firstOrderFullSymbol c₁ c₂ c₃ k ξ‖ := by
  have hred : ∀ (k : ℤ) (ξ : ℝ), firstOrderReducedSymbol c₁ c₂ c₃ k ξ ≠ 0 := fun k ξ ↦
    (firstOrderFullSymbol_eq_zero_iff c₁ c₂ c₃ k ξ).not.mp (h_ne k ξ)
  obtain ⟨ε, hε, hb⟩ := exists_pos_lower_bound_firstOrderReducedSymbol c₁ c₂ c₃ hred
  refine ⟨ε, hε, fun k ξ ↦ ?_⟩
  rw [norm_firstOrderFullSymbol]
  exact hb k ξ

/-- Uniform constant-in-`ξ` and constant-in-`k` Leibniz derivative bound for division by any
non-vanishing first-order symbol `firstOrderFullSymbol c₁ c₂ c₃ k x`. -/
theorem exists_norm_iteratedDeriv_div_firstOrderFullSymbol_le (c₁ c₂ c₃ : ℂ)
    (h_ne : ∀ (k : ℤ) (ξ : ℝ), firstOrderFullSymbol c₁ c₂ c₃ k ξ ≠ 0) (β : ℕ) :
    ∃ C > 0, ∀ (k : ℤ) (f : ℝ → ℂ), ContDiff ℝ β f → ∀ ξ : ℝ,
      ‖iteratedDeriv β (fun x : ℝ ↦ f x / firstOrderFullSymbol c₁ c₂ c₃ k x) ξ‖ ≤
        C * ∑ j ∈ Finset.range (β + 1), ‖iteratedDeriv j f ξ‖ := by
  obtain ⟨ε, hε, hlb⟩ := exists_pos_lower_bound_firstOrderFullSymbol c₁ c₂ c₃ h_ne
  let P : ℂ[X] := Polynomial.C (c₂ * Complex.I) * Polynomial.X
  have hP_deg : P.natDegree - 1 = 0 := by
    have hle : P.natDegree ≤ 1 :=
      Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X])
    omega
  obtain ⟨C, hC, hbound⟩ := exists_norm_iteratedDeriv_mul_inv_poly_add_le P hε β
  refine ⟨C, hC, fun k f hf ξ ↦ ?_⟩
  let w : ℂ := c₁ * (Complex.I * (k : ℂ)) + c₃
  have hsym_eq : ∀ x : ℝ, P.eval (x : ℂ) + w = firstOrderFullSymbol c₁ c₂ c₃ k x := fun x ↦ by
    simp [P, w, firstOrderFullSymbol_apply]; ring
  have hb := hbound w (fun x ↦ by rw [hsym_eq x]; exact hlb k x) f hf ξ
  rw [hP_deg, Nat.mul_zero, pow_zero, mul_one] at hb
  have hfun : (fun x : ℝ ↦ f x / firstOrderFullSymbol c₁ c₂ c₃ k x) =
      fun x : ℝ ↦ f x * (P.eval (x : ℂ) + w)⁻¹ := by
    ext x; rw [div_eq_mul_inv, hsym_eq x]
  rwa [hfun]

/-- Real part of `firstOrderReducedSymbol 1 (a + i b) q k ξ`. -/
@[grind =]
theorem re_firstOrderT_symbol (a b : ℝ) (q : ℂ) (k : ℤ) (ξ : ℝ) :
    (firstOrderReducedSymbol 1 ((a : ℂ) + Complex.I * (b : ℂ)) q k ξ).re =
      (k : ℝ) + a * ξ + q.im := by
  simp [firstOrderReducedSymbol_apply]

/-- Imaginary part of `firstOrderReducedSymbol 1 (a + i b) q k ξ`. -/
@[grind =]
theorem im_firstOrderT_symbol (a b : ℝ) (q : ℂ) (k : ℤ) (ξ : ℝ) :
    (firstOrderReducedSymbol 1 ((a : ℂ) + Complex.I * (b : ℂ)) q k ξ).im =
      b * ξ - q.re := by
  simp [firstOrderReducedSymbol_apply]

/-- Explicit three-case algebraic characterization of when the symbol of
`L = ∂_t + (a + i b) ∂_x + q` (`a, b ∈ ℝ`, `q ∈ ℂ`) never vanishes on `ℤ × ℝ`. -/
theorem forall_firstOrderT_symbol_ne_zero_iff (a b : ℝ) (q : ℂ) :
    (∀ (k : ℤ) (ξ : ℝ),
      firstOrderReducedSymbol 1 ((a : ℂ) + Complex.I * (b : ℂ)) q k ξ ≠ 0) ↔
      (b ≠ 0 ∧ a * (q.re / b) + q.im ∉ Set.range (Int.cast : ℤ → ℝ)) ∨
      (b = 0 ∧ q.re ≠ 0) ∨
      (b = 0 ∧ q.re = 0 ∧ a = 0 ∧ q.im ∉ Set.range (Int.cast : ℤ → ℝ)) := by
  have hzero : ∀ (k : ℤ) (ξ : ℝ),
      firstOrderReducedSymbol 1 ((a : ℂ) + Complex.I * (b : ℂ)) q k ξ = 0 ↔
        (k : ℝ) + a * ξ + q.im = 0 ∧ b * ξ - q.re = 0 := fun k ξ ↦ by
    rw [Complex.ext_iff, re_firstOrderT_symbol, im_firstOrderT_symbol, Complex.zero_re,
      Complex.zero_im]
  simp_rw [ne_eq, hzero]
  constructor
  · intro h
    by_cases hb : b = 0
    · by_cases hqre : q.re = 0
      · by_cases ha : a = 0
        · right; right
          refine ⟨hb, hqre, ha, ?_⟩
          rintro ⟨k, hk⟩
          exact h (-k) 0 ⟨by push_cast; linarith, by simp [hb, hqre]⟩
        · exfalso
          exact h 0 (-q.im / a) ⟨by simp [mul_div_cancel₀ (-q.im) ha], by simp [hb, hqre]⟩
      · exact Or.inr (Or.inl ⟨hb, hqre⟩)
    · left
      refine ⟨hb, ?_⟩
      rintro ⟨k, hk⟩
      exact h (-k) (q.re / b) ⟨by push_cast; linarith, by rw [mul_div_cancel₀ _ hb, sub_self]⟩
  · rintro (⟨hb, hnotZ⟩ | ⟨hb, hqre⟩ | ⟨hb, hqre, ha, hnotZ⟩) k ξ ⟨hre, him⟩
    · have hξ : ξ = q.re / b := (eq_div_iff hb).mpr (by linarith)
      rw [hξ] at hre
      exact hnotZ ⟨-k, by push_cast; linarith⟩
    · rw [hb, zero_mul, zero_sub, neg_eq_zero] at him
      exact hqre him
    · rw [ha, zero_mul, add_zero] at hre
      exact hnotZ ⟨-k, by push_cast; linarith⟩

/-- Set-emptiness form of `forall_firstOrderT_symbol_ne_zero_iff` on `ℤ × ℝ`. -/
theorem firstOrderT_zeroSet_eq_empty_iff (a b : ℝ) (q : ℂ) :
    {p : ℤ × ℝ |
      firstOrderReducedSymbol 1 ((a : ℂ) + Complex.I * (b : ℂ)) q p.1 p.2 = 0} = ∅ ↔
      (b ≠ 0 ∧ a * (q.re / b) + q.im ∉ Set.range (Int.cast : ℤ → ℝ)) ∨
      (b = 0 ∧ q.re ≠ 0) ∨
      (b = 0 ∧ q.re = 0 ∧ a = 0 ∧ q.im ∉ Set.range (Int.cast : ℤ → ℝ)) := by
  rw [← forall_firstOrderT_symbol_ne_zero_iff a b q, Set.eq_empty_iff_forall_notMem]
  simp [Prod.forall]

/-- Real-coefficient specialization (`b = 0`) of `forall_firstOrderT_symbol_ne_zero_iff` for
`L = ∂_t + a ∂_x + q` (`a ∈ ℝ`, `q ∈ ℂ`). -/
theorem forall_firstOrderT_real_symbol_ne_zero_iff (a : ℝ) (q : ℂ) :
    (∀ (k : ℤ) (ξ : ℝ), firstOrderReducedSymbol 1 (a : ℂ) q k ξ ≠ 0) ↔
      q.re ≠ 0 ∨ (q.re = 0 ∧ a = 0 ∧ q.im ∉ Set.range (Int.cast : ℤ → ℝ)) := by
  simpa using forall_firstOrderT_symbol_ne_zero_iff a 0 q

/-- Real part of `firstOrderReducedSymbol (a + i b) 1 q k ξ`. -/
@[grind =]
theorem re_firstOrderX_symbol (a b : ℝ) (q : ℂ) (k : ℤ) (ξ : ℝ) :
    (firstOrderReducedSymbol ((a : ℂ) + Complex.I * (b : ℂ)) 1 q k ξ).re =
      a * (k : ℝ) + ξ + q.im := by
  simp [firstOrderReducedSymbol_apply]

/-- Imaginary part of `firstOrderReducedSymbol (a + i b) 1 q k ξ`. -/
@[grind =]
theorem im_firstOrderX_symbol (a b : ℝ) (q : ℂ) (k : ℤ) (ξ : ℝ) :
    (firstOrderReducedSymbol ((a : ℂ) + Complex.I * (b : ℂ)) 1 q k ξ).im =
      b * (k : ℝ) - q.re := by
  simp [firstOrderReducedSymbol_apply]

/-- Explicit two-case algebraic characterization of when the symbol of
`L̃ = (a + i b) ∂_t + ∂_x + q` (`a, b ∈ ℝ`, `q ∈ ℂ`) never vanishes on `ℤ × ℝ`. -/
theorem forall_firstOrderX_symbol_ne_zero_iff (a b : ℝ) (q : ℂ) :
    (∀ (k : ℤ) (ξ : ℝ),
      firstOrderReducedSymbol ((a : ℂ) + Complex.I * (b : ℂ)) 1 q k ξ ≠ 0) ↔
      (b ≠ 0 ∧ q.re / b ∉ Set.range (Int.cast : ℤ → ℝ)) ∨
      (b = 0 ∧ q.re ≠ 0) := by
  have hzero : ∀ (k : ℤ) (ξ : ℝ),
      firstOrderReducedSymbol ((a : ℂ) + Complex.I * (b : ℂ)) 1 q k ξ = 0 ↔
        a * (k : ℝ) + ξ + q.im = 0 ∧ b * (k : ℝ) - q.re = 0 := fun k ξ ↦ by
    rw [Complex.ext_iff, re_firstOrderX_symbol, im_firstOrderX_symbol, Complex.zero_re,
      Complex.zero_im]
  simp_rw [ne_eq, hzero]
  constructor
  · intro h
    by_cases hb : b = 0
    · by_cases hqre : q.re = 0
      · exfalso
        exact h 0 (-q.im) ⟨by simp, by simp [hb, hqre]⟩
      · exact Or.inr ⟨hb, hqre⟩
    · left
      refine ⟨hb, ?_⟩
      rintro ⟨k, hk⟩
      have hbk : b * (k : ℝ) - q.re = 0 := by rw [hk, mul_div_cancel₀ _ hb, sub_self]
      exact h k (-a * (k : ℝ) - q.im) ⟨by ring, hbk⟩
  · rintro (⟨hb, hnotZ⟩ | ⟨hb, hqre⟩) k ξ ⟨_, him⟩
    · exact hnotZ ⟨k, (eq_div_iff hb).mpr (by linarith)⟩
    · rw [hb, zero_mul, zero_sub, neg_eq_zero] at him
      exact hqre him

/-- Set-emptiness form of `forall_firstOrderX_symbol_ne_zero_iff` on `ℤ × ℝ`. -/
theorem firstOrderX_zeroSet_eq_empty_iff (a b : ℝ) (q : ℂ) :
    {p : ℤ × ℝ |
      firstOrderReducedSymbol ((a : ℂ) + Complex.I * (b : ℂ)) 1 q p.1 p.2 = 0} = ∅ ↔
      (b ≠ 0 ∧ q.re / b ∉ Set.range (Int.cast : ℤ → ℝ)) ∨
      (b = 0 ∧ q.re ≠ 0) := by
  rw [← forall_firstOrderX_symbol_ne_zero_iff a b q, Set.eq_empty_iff_forall_notMem]
  simp [Prod.forall]

/-- For integers `m, n : ℤ` with `n ≠ 0`, the real ratio `(m : ℝ) / (n : ℝ)` belongs to the image
of `ℤ` in `ℝ` if and only if `n ∣ m` in `ℤ`. -/
theorem intCast_div_mem_range_intCast_iff {m n : ℤ} (hn : n ≠ 0) :
    ((m : ℝ) / (n : ℝ) ∈ Set.range (Int.cast : ℤ → ℝ)) ↔ n ∣ m := by
  have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  constructor
  · rintro ⟨k, hk⟩
    have hkn : (k : ℝ) * (n : ℝ) = (m : ℝ) := (eq_div_iff hnR).mp hk
    refine ⟨k, Int.cast_injective (α := ℝ) ?_⟩
    push_cast
    linarith
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; exact (mul_div_cancel_left₀ (k : ℝ) hnR).symm⟩

/-- For integer parameters `a, b, qRe, qIm : ℤ` with `b ≠ 0`, the symbol of
`L₂ = (a + b i) ∂_t + ∂_x + (qRe + i qIm)` never vanishes on `ℤ × ℝ` if and only if `¬ (b ∣ qRe)`.
-/
theorem forall_firstOrderX_int_symbol_ne_zero_iff (a b qRe qIm : ℤ) (hb : b ≠ 0) :
    (∀ (k : ℤ) (ξ : ℝ),
      firstOrderReducedSymbol ((a : ℂ) + Complex.I * (b : ℂ)) 1
        ((qRe : ℂ) + Complex.I * (qIm : ℂ)) k ξ ≠ 0) ↔
      ¬ (b ∣ qRe) := by
  have hcast : ((a : ℂ) + Complex.I * (b : ℂ)) =
      (((a : ℝ) : ℂ) + Complex.I * ((b : ℝ) : ℂ)) := by simp
  rw [hcast, forall_firstOrderX_symbol_ne_zero_iff (a : ℝ) (b : ℝ)]
  have hbR : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hqre : ((qRe : ℂ) + Complex.I * (qIm : ℂ)).re = (qRe : ℝ) := by simp
  simp [hbR, hqre, intCast_div_mem_range_intCast_iff hb]

/-- For integer parameters `a, b, qRe, qIm : ℤ` with `b ≠ 0`, the symbol of
`L₁ = ∂_t + (a + b i) ∂_x + (qRe + i qIm)` never vanishes on `ℤ × ℝ` if and only if
`¬ (b ∣ a * qRe)`. -/
theorem forall_firstOrderT_int_symbol_ne_zero_iff (a b qRe qIm : ℤ) (hb : b ≠ 0) :
    (∀ (k : ℤ) (ξ : ℝ),
      firstOrderReducedSymbol 1 ((a : ℂ) + Complex.I * (b : ℂ))
        ((qRe : ℂ) + Complex.I * (qIm : ℂ)) k ξ ≠ 0) ↔
      ¬ (b ∣ a * qRe) := by
  have hcast : ((a : ℂ) + Complex.I * (b : ℂ)) =
      (((a : ℝ) : ℂ) + Complex.I * ((b : ℝ) : ℂ)) := by simp
  rw [hcast, forall_firstOrderT_symbol_ne_zero_iff (a : ℝ) (b : ℝ)]
  have hbR : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hqre : ((qRe : ℂ) + Complex.I * (qIm : ℂ)).re = (qRe : ℝ) := by simp
  have hqim : ((qRe : ℂ) + Complex.I * (qIm : ℂ)).im = (qIm : ℝ) := by simp
  simp only [ne_eq, hbR, not_false_eq_true, true_and, false_and, or_false, hqre, hqim]
  have hrat : (a : ℝ) * ((qRe : ℝ) / (b : ℝ)) + (qIm : ℝ) =
      ((a * qRe + b * qIm : ℤ) : ℝ) / (b : ℝ) := by
    push_cast; field_simp [hbR]
  rw [hrat, intCast_div_mem_range_intCast_iff hb, dvd_add_left (dvd_mul_right b qIm)]

/-- Under `IsCoprime a b`, the integer symbol non-vanishing condition for
`L₁ = ∂_t + (a + b i) ∂_x + (qRe + i qIm)` reduces to `¬ (b ∣ qRe)`. -/
theorem forall_firstOrderT_int_symbol_ne_zero_iff_of_isCoprime {a b : ℤ} (hcop : IsCoprime a b)
    (qRe qIm : ℤ) (hb : b ≠ 0) :
    (∀ (k : ℤ) (ξ : ℝ),
      firstOrderReducedSymbol 1 ((a : ℂ) + Complex.I * (b : ℂ))
        ((qRe : ℂ) + Complex.I * (qIm : ℂ)) k ξ ≠ 0) ↔
      ¬ (b ∣ qRe) := by
  rw [forall_firstOrderT_int_symbol_ne_zero_iff a b qRe qIm hb]
  exact not_congr ⟨hcop.symm.dvd_of_dvd_mul_left, fun h ↦ dvd_mul_of_dvd_right h a⟩

/-- Concrete integer-parameter counterexample at `a = 2, b = 2, q = 1`: `2 ≠ 0` and `¬ (2 ∣ 1)`,
yet the symbol of `L₁ = ∂_t + (2 + 2 i) ∂_x + 1` vanishes at `(k, ξ) = (-1, 1 / 2)`. -/
theorem firstOrderT_int_symbol_counterexample :
    (2 : ℤ) ≠ 0 ∧ ¬ ((2 : ℤ) ∣ (1 : ℤ)) ∧
      firstOrderReducedSymbol 1 ((2 : ℂ) + Complex.I * (2 : ℂ)) 1 (-1) (1 / 2 : ℝ) = 0 ∧
      firstOrderFullSymbol 1 ((2 : ℂ) + Complex.I * (2 : ℂ)) 1 (-1) (1 / 2 : ℝ) = 0 := by
  have hred : firstOrderReducedSymbol 1 ((2 : ℂ) + Complex.I * (2 : ℂ)) 1 (-1) (1 / 2 : ℝ) = 0 := by
    apply Complex.ext
    · rw [show ((2 : ℂ) + Complex.I * (2 : ℂ)) = (((2 : ℝ) : ℂ) + Complex.I * ((2 : ℝ) : ℂ)) by
        simp, re_firstOrderT_symbol]
      norm_num
    · rw [show ((2 : ℂ) + Complex.I * (2 : ℂ)) = (((2 : ℝ) : ℂ) + Complex.I * ((2 : ℝ) : ℂ)) by
        simp, im_firstOrderT_symbol]
      norm_num
  refine ⟨by decide, by omega, hred, ?_⟩
  rw [firstOrderFullSymbol_eq_I_mul_reduced, hred, mul_zero]

end Papers.arxiv_2306_15578
