module

/- Source paper attribution (adapted work):
Title: Real roots of real cubics and optimization
Authors: Heinz H. Bauschke, Manish Krishan Lal, Xianfu Wang
Source: arXiv:2302.10731 (v1, staged 230220.tex, Feb 20, 2023), https://arxiv.org/abs/2302.10731v1
Copyright: Copyright (c) 2023 Heinz H. Bauschke, Manish Krishan Lal, Xianfu Wang
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Algebra.Polynomial.QuadCubicClosed
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Polynomial root multiplicities, Vieta's formulas, and real cubics

This module formalizes Section 1.2 ("Some facts") of Bauschke, Krishan Lal, and Wang,
*Real roots of real cubics and optimization* (`arXiv:2302.10731v1`, staged `230220.tex`, Feb 20,
2023), providing the algebraic and analytic foundation for depressed and general real cubic
polynomials on top of `Polynomial.cubicPoly` (`PaperLib.Algebra.Polynomial.QuadCubicClosed`).

## Main declarations

* `Papers.arxiv_2302_10731.IsSimpleRoot`, `Papers.arxiv_2302_10731.IsDoubleRoot`,
  `Papers.arxiv_2302_10731.IsTripleRoot`: root multiplicity predicates (`1`, `2`, `3`), with
  `_def`/`_iff` APIs, derivative characterizations (`rootMultiplicity_eq_iff_iterate_derivative`,
  `existsUnique_rootMultiplicity_of_isRoot`, `complex_rootMultiplicity_unique_of_isRoot`), and
  analytic `iteratedDeriv`/`deriv` bridges (`iteratedDeriv_polynomial_eval`,
  `deriv_deriv_polynomial_eval`).
* Vieta's formulas for `Polynomial.cubicPoly` over `ℂ`:
  `Papers.arxiv_2302_10731.cubicPoly_vieta_of_eq_prod`,
  `Papers.arxiv_2302_10731.cubicPoly_vieta_of_roots_eq`,
  `Papers.arxiv_2302_10731.cubicPoly_eq_prod_of_vieta`,
  `Papers.arxiv_2302_10731.cubicPoly_roots_iff_vieta`,
  `Papers.arxiv_2302_10731.cubicPoly_eq_prod_iff_vieta`,
  `Papers.arxiv_2302_10731.cubicPoly_exists_roots`.
* Real cubic root-multiplicity criteria (`isSimpleRoot_cubicPoly_iff`,
  `isDoubleRoot_cubicPoly_iff`, `isTripleRoot_cubicPoly_iff`), complex root count `3`, and the
  mutually exclusive and exhaustive real-cubic root classification
  (`Papers.arxiv_2302_10731.RealCubicOneRoot`,
  `Papers.arxiv_2302_10731.RealCubicTwoRoots`,
  `Papers.arxiv_2302_10731.RealCubicThreeRoots`,
  `Papers.arxiv_2302_10731.realCubic_root_classification`,
  `Papers.arxiv_2302_10731.existsUnique_realCubic_root_case`), together with concrete non-vacuity
  witnesses for all four root regimes.

## Source correspondence

* `230220.tex` (`arXiv:2302.10731v1`), Subsection
  `\label{subsec:facts}` (lines 628–674):
  - Fact `\label{f:reproots}` (lines 635–642): `IsSimpleRoot`, `IsDoubleRoot`, `IsTripleRoot`,
    `rootMultiplicity_eq_iff_iterate_derivative`, `existsUnique_rootMultiplicity_of_isRoot`,
    `complex_rootMultiplicity_unique_of_isRoot`, `iteratedDeriv_polynomial_eval`,
    `isSimpleRoot_iff_eval_derivative`, `isDoubleRoot_iff_eval_derivative`,
    `isTripleRoot_iff_eval_derivative`.
  - Fact `\label{f:Vieta}` (lines 644–658): `cubicPoly_vieta_of_eq_prod`,
    `cubicPoly_vieta_of_roots_eq`, `cubicPoly_eq_prod_of_vieta`, `cubicPoly_roots_eq_of_vieta`,
    `cubicPoly_isRoot_of_vieta`, `cubicPoly_roots_iff_vieta`, `cubicPoly_eq_prod_iff_vieta`.
  - Fact `\label{f:cubicstart}` (lines 660–669): `realCubic_complex_roots_card`,
    `RealCubicOneRoot`, `RealCubicTwoRoots`, `RealCubicThreeRoots`,
    `realCubic_root_classification`, `existsUnique_realCubic_root_case`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_10731

open Polynomial

/-! ### Multiplicities and derivatives of polynomial roots (`f:reproots`) -/

section RootMultiplicity

section CommRing

variable {R : Type*} [CommRing R]

/-- A root `r` of a polynomial `f` is *simple* if its root multiplicity is `1`. -/
def IsSimpleRoot (f : R[X]) (r : R) : Prop :=
  f.rootMultiplicity r = 1

/-- Definitional expansion of `IsSimpleRoot`. -/
theorem isSimpleRoot_def (f : R[X]) (r : R) :
    IsSimpleRoot f r = (f.rootMultiplicity r = 1) := rfl

/-- Characterization of simple roots in terms of `Polynomial.rootMultiplicity`. -/
@[simp, grind =]
theorem isSimpleRoot_iff (f : R[X]) (r : R) :
    IsSimpleRoot f r ↔ f.rootMultiplicity r = 1 := Iff.rfl

/-- A root `r` of a polynomial `f` is *double* if its root multiplicity is `2`. -/
def IsDoubleRoot (f : R[X]) (r : R) : Prop :=
  f.rootMultiplicity r = 2

/-- Definitional expansion of `IsDoubleRoot`. -/
theorem isDoubleRoot_def (f : R[X]) (r : R) :
    IsDoubleRoot f r = (f.rootMultiplicity r = 2) := rfl

/-- Characterization of double roots in terms of `Polynomial.rootMultiplicity`. -/
@[simp, grind =]
theorem isDoubleRoot_iff (f : R[X]) (r : R) :
    IsDoubleRoot f r ↔ f.rootMultiplicity r = 2 := Iff.rfl

/-- A root `r` of a polynomial `f` is *triple* if its root multiplicity is `3`. -/
def IsTripleRoot (f : R[X]) (r : R) : Prop :=
  f.rootMultiplicity r = 3

/-- Definitional expansion of `IsTripleRoot`. -/
theorem isTripleRoot_def (f : R[X]) (r : R) :
    IsTripleRoot f r = (f.rootMultiplicity r = 3) := rfl

/-- Characterization of triple roots in terms of `Polynomial.rootMultiplicity`. -/
@[simp, grind =]
theorem isTripleRoot_iff (f : R[X]) (r : R) :
    IsTripleRoot f r ↔ f.rootMultiplicity r = 3 := Iff.rfl

/-- A polynomial having a simple root is nonzero. -/
theorem IsSimpleRoot.ne_zero {f : R[X]} {r : R} (h : IsSimpleRoot f r) : f ≠ 0 := by
  rintro rfl
  simp at h

/-- A polynomial having a double root is nonzero. -/
theorem IsDoubleRoot.ne_zero {f : R[X]} {r : R} (h : IsDoubleRoot f r) : f ≠ 0 := by
  rintro rfl
  simp at h

/-- A polynomial having a triple root is nonzero. -/
theorem IsTripleRoot.ne_zero {f : R[X]} {r : R} (h : IsTripleRoot f r) : f ≠ 0 := by
  rintro rfl
  simp at h

/-- A simple root of `f` is a root of `f`. -/
theorem IsSimpleRoot.isRoot {f : R[X]} {r : R} (h : IsSimpleRoot f r) : f.IsRoot r :=
  have hm : 0 < f.rootMultiplicity r := by rw [(isSimpleRoot_iff f r).mp h]; exact Nat.zero_lt_one
  (rootMultiplicity_pos h.ne_zero).mp hm

/-- A double root of `f` is a root of `f`. -/
theorem IsDoubleRoot.isRoot {f : R[X]} {r : R} (h : IsDoubleRoot f r) : f.IsRoot r :=
  have hm : 0 < f.rootMultiplicity r := by rw [(isDoubleRoot_iff f r).mp h]; exact Nat.zero_lt_two
  (rootMultiplicity_pos h.ne_zero).mp hm

/-- A triple root of `f` is a root of `f`. -/
theorem IsTripleRoot.isRoot {f : R[X]} {r : R} (h : IsTripleRoot f r) : f.IsRoot r :=
  have hm : 0 < f.rootMultiplicity r := by rw [(isTripleRoot_iff f r).mp h]; exact by decide
  (rootMultiplicity_pos h.ne_zero).mp hm

end CommRing

section MapTransfer

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Simple-root preservation along an injective ring homomorphism. -/
theorem isSimpleRoot_map_iff {φ : R →+* S} (hφ : Function.Injective φ) (f : R[X]) (r : R) :
    IsSimpleRoot (f.map φ) (φ r) ↔ IsSimpleRoot f r := by
  rw [isSimpleRoot_iff, isSimpleRoot_iff, ← eq_rootMultiplicity_map hφ r]

/-- Double-root preservation along an injective ring homomorphism. -/
theorem isDoubleRoot_map_iff {φ : R →+* S} (hφ : Function.Injective φ) (f : R[X]) (r : R) :
    IsDoubleRoot (f.map φ) (φ r) ↔ IsDoubleRoot f r := by
  rw [isDoubleRoot_iff, isDoubleRoot_iff, ← eq_rootMultiplicity_map hφ r]

/-- Triple-root preservation along an injective ring homomorphism. -/
theorem isTripleRoot_map_iff {φ : R →+* S} (hφ : Function.Injective φ) (f : R[X]) (r : R) :
    IsTripleRoot (f.map φ) (φ r) ↔ IsTripleRoot f r := by
  rw [isTripleRoot_iff, isTripleRoot_iff, ← eq_rootMultiplicity_map hφ r]

end MapTransfer

section AnalyticBridge

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The `k`-th analytic iterated derivative of `z ↦ f.eval z` at `r` equals the evaluation of the
`k`-th formal polynomial derivative `(derivative^[k] f).eval r`. -/
theorem iteratedDeriv_polynomial_eval (f : 𝕜[X]) (k : ℕ) (r : 𝕜) :
    iteratedDeriv k (fun z ↦ f.eval z) r = (derivative^[k] f).eval r := by
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have hfun : iteratedDeriv k (fun z ↦ f.eval z) = fun z ↦ (derivative^[k] f).eval z :=
      funext ih
    rw [hfun, Polynomial.deriv]

/-- The second analytic derivative `deriv (deriv _)` of `z ↦ f.eval z` at `r` equals
`(derivative^[2] f).eval r`. -/
theorem deriv_deriv_polynomial_eval (f : 𝕜[X]) (r : 𝕜) :
    deriv (fun z ↦ deriv (fun w ↦ f.eval w) z) r = (derivative^[2] f).eval r := by
  have h1 : (fun z ↦ deriv (fun w ↦ f.eval w) z) = fun z ↦ f.derivative.eval z :=
    funext fun _ ↦ f.deriv
  rw [h1, f.derivative.deriv, Function.iterate_succ_apply', Function.iterate_one]

end AnalyticBridge

section CharZeroDomain

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

/-- For a nonzero polynomial `f` over an integral domain of characteristic zero, the root
multiplicity `f.rootMultiplicity r` is characterized as the unique natural number `k` such that
all derivatives of order `< k` vanish at `r` while the `k`-th derivative is nonzero at `r`. -/
theorem rootMultiplicity_eq_iff_iterate_derivative {f : R[X]} (hf : f ≠ 0) (r : R) (k : ℕ) :
    f.rootMultiplicity r = k ↔
      (∀ j < k, (derivative^[j] f).eval r = 0) ∧ (derivative^[k] f).eval r ≠ 0 := by
  set m := f.rootMultiplicity r
  have hvanish : ∀ j < m, (derivative^[j] f).eval r = 0 := fun j hj ↦
    isRoot_iterate_derivative_of_lt_rootMultiplicity hj
  have hnonzero : (derivative^[m] f).eval r ≠ 0 := by
    rw [eval_iterate_derivative_rootMultiplicity, nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
      (eval_divByMonic_pow_rootMultiplicity_ne_zero r hf)
  constructor
  · rintro rfl
    exact ⟨hvanish, hnonzero⟩
  · rintro ⟨hk0, hkne⟩
    rcases lt_trichotomy k m with hlt | rfl | hgt
    · exact absurd (hvanish k hlt) hkne
    · rfl
    · exact absurd (hk0 m hgt) hnonzero

/-- For a nonconstant polynomial `f` over an integral domain of characteristic zero and a root `r`
of `f`, `k = f.rootMultiplicity r` is the unique natural number `k` with `1 ≤ k` such that all
derivatives of order `< k` vanish at `r` and the `k`-th derivative is nonzero at `r`. -/
theorem existsUnique_rootMultiplicity_of_isRoot {f : R[X]} (hf : 0 < f.natDegree) {r : R}
    (hr : f.IsRoot r) :
    1 ≤ f.rootMultiplicity r ∧
      ((∀ j < f.rootMultiplicity r, (derivative^[j] f).eval r = 0) ∧
        (derivative^[f.rootMultiplicity r] f).eval r ≠ 0) ∧
      ∃! k : ℕ, 1 ≤ k ∧ (∀ j < k, (derivative^[j] f).eval r = 0) ∧
        (derivative^[k] f).eval r ≠ 0 := by
  have hf0 : f ≠ 0 := fun h0 ↦ by simp [h0] at hf
  have hge : 1 ≤ f.rootMultiplicity r := (rootMultiplicity_pos hf0).mpr hr
  have hchar := (rootMultiplicity_eq_iff_iterate_derivative hf0 r (f.rootMultiplicity r)).mp rfl
  refine ⟨hge, hchar, f.rootMultiplicity r, ⟨hge, hchar⟩, ?_⟩
  rintro k ⟨_, hk⟩
  exact ((rootMultiplicity_eq_iff_iterate_derivative hf0 r k).mpr hk).symm

/-- Explicit derivative characterization of simple roots over an integral domain of characteristic
zero. -/
theorem isSimpleRoot_iff_eval_derivative (f : R[X]) (r : R) :
    IsSimpleRoot f r ↔ f.eval r = 0 ∧ f.derivative.eval r ≠ 0 := by
  by_cases hf : f = 0
  · subst hf
    simp
  rw [isSimpleRoot_iff, rootMultiplicity_eq_iff_iterate_derivative hf]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨?_, ?_⟩
    · simpa using h0 0 Nat.zero_lt_one
    · simpa using h1
  · rintro ⟨h0, h1⟩
    refine ⟨fun j hj ↦ ?_, by simpa using h1⟩
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    simpa using h0

/-- Explicit derivative characterization of double roots over an integral domain of characteristic
zero. -/
theorem isDoubleRoot_iff_eval_derivative (f : R[X]) (r : R) :
    IsDoubleRoot f r ↔ f.eval r = 0 ∧ f.derivative.eval r = 0 ∧ (derivative^[2] f).eval r ≠ 0 := by
  by_cases hf : f = 0
  · subst hf
    simp
  rw [isDoubleRoot_iff, rootMultiplicity_eq_iff_iterate_derivative hf]
  constructor
  · rintro ⟨h0, h2⟩
    refine ⟨?_, ?_, h2⟩
    · simpa using h0 0 (by decide)
    · simpa using h0 1 (by decide)
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun j hj ↦ ?_, h2⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj1 | rfl
    · obtain rfl : j = 0 := Nat.lt_one_iff.mp hj1
      simpa using h0
    · simpa using h1

/-- Explicit derivative characterization of triple roots over an integral domain of characteristic
zero. -/
theorem isTripleRoot_iff_eval_derivative (f : R[X]) (r : R) :
    IsTripleRoot f r ↔
      f.eval r = 0 ∧ f.derivative.eval r = 0 ∧ (derivative^[2] f).eval r = 0 ∧
        (derivative^[3] f).eval r ≠ 0 := by
  by_cases hf : f = 0
  · subst hf
    simp
  rw [isTripleRoot_iff, rootMultiplicity_eq_iff_iterate_derivative hf]
  constructor
  · rintro ⟨h0, h3⟩
    refine ⟨?_, ?_, ?_, h3⟩
    · simpa using h0 0 (by decide)
    · simpa using h0 1 (by decide)
    · simpa using h0 2 (by decide)
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨fun j hj ↦ ?_, h3⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj2 | rfl
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj2 with hj1 | rfl
      · obtain rfl : j = 0 := Nat.lt_one_iff.mp hj1
        simpa using h0
      · simpa using h1
    · exact h2

end CharZeroDomain

section AnalyticCharZero

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- Analytic `iteratedDeriv` characterization of `Polynomial.rootMultiplicity` over a nontrivially
normed field of characteristic zero. -/
theorem rootMultiplicity_eq_iff_iteratedDeriv {f : 𝕜[X]} (hf : f ≠ 0) (r : 𝕜) (k : ℕ) :
    f.rootMultiplicity r = k ↔
      (∀ j < k, iteratedDeriv j (fun z ↦ f.eval z) r = 0) ∧
        iteratedDeriv k (fun z ↦ f.eval z) r ≠ 0 := by
  simp_rw [iteratedDeriv_polynomial_eval]
  exact rootMultiplicity_eq_iff_iterate_derivative hf r k

/-- Explicit analytic `deriv` characterization of simple roots over a nontrivially normed field of
characteristic zero. -/
theorem isSimpleRoot_iff_deriv (f : 𝕜[X]) (r : 𝕜) :
    IsSimpleRoot f r ↔ f.eval r = 0 ∧ deriv (fun z ↦ f.eval z) r ≠ 0 := by
  rw [isSimpleRoot_iff_eval_derivative, Polynomial.deriv]

/-- Explicit analytic `iteratedDeriv` characterization of double roots over a nontrivially normed
field of characteristic zero. -/
theorem isDoubleRoot_iff_iteratedDeriv (f : 𝕜[X]) (r : 𝕜) :
    IsDoubleRoot f r ↔
      f.eval r = 0 ∧ deriv (fun z ↦ f.eval z) r = 0 ∧
        iteratedDeriv 2 (fun z ↦ f.eval z) r ≠ 0 := by
  rw [isDoubleRoot_iff_eval_derivative, Polynomial.deriv, iteratedDeriv_polynomial_eval]

/-- Explicit analytic `iteratedDeriv` characterization of triple roots over a nontrivially normed
field of characteristic zero. -/
theorem isTripleRoot_iff_iteratedDeriv (f : 𝕜[X]) (r : 𝕜) :
    IsTripleRoot f r ↔
      f.eval r = 0 ∧ deriv (fun z ↦ f.eval z) r = 0 ∧
        iteratedDeriv 2 (fun z ↦ f.eval z) r = 0 ∧
        iteratedDeriv 3 (fun z ↦ f.eval z) r ≠ 0 := by
  rw [isTripleRoot_iff_eval_derivative, Polynomial.deriv, iteratedDeriv_polynomial_eval,
    iteratedDeriv_polynomial_eval]

/-- For a nonconstant complex polynomial `f` and a root `r : ℂ`, `k = f.rootMultiplicity r` is
the unique natural number `k` with `1 ≤ k` whose `j`-th derivatives vanish at `r` for `j < k` and
whose `k`-th derivative is nonzero at `r` (stated in both algebraic and analytic forms). -/
theorem complex_rootMultiplicity_unique_of_isRoot {f : ℂ[X]} (hf : 0 < f.natDegree) {r : ℂ}
    (hr : f.IsRoot r) :
    1 ≤ f.rootMultiplicity r ∧
      ((∀ j < f.rootMultiplicity r, iteratedDeriv j (fun z ↦ f.eval z) r = 0) ∧
        iteratedDeriv (f.rootMultiplicity r) (fun z ↦ f.eval z) r ≠ 0) ∧
      ∃! k : ℕ, 1 ≤ k ∧ (∀ j < k, iteratedDeriv j (fun z ↦ f.eval z) r = 0) ∧
        iteratedDeriv k (fun z ↦ f.eval z) r ≠ 0 := by
  simpa only [iteratedDeriv_polynomial_eval] using existsUnique_rootMultiplicity_of_isRoot hf hr

end AnalyticCharZero

end RootMultiplicity

/-! ### Generic cubic polynomial helpers on `Polynomial.cubicPoly` -/

section CubicPolyHelpers

/-- When `a ≠ 0`, `Polynomial.cubicPoly a b c d` is nonzero. -/
theorem cubicPoly_ne_zero {R : Type*} [CommRing R] {a : R} (ha : a ≠ 0) (b c d : R) :
    cubicPoly a b c d ≠ 0 :=
  fun h ↦ ha ((cubicPoly_eq_zero_iff a b c d).mp h).1

/-- When `a ≠ 0`, the leading coefficient of `Polynomial.cubicPoly a b c d` is `a`. -/
theorem cubicPoly_leadingCoeff {R : Type*} [CommRing R] {a : R} (ha : a ≠ 0) (b c d : R) :
    (cubicPoly a b c d).leadingCoeff = a := by
  rw [cubicPoly_def]
  exact leadingCoeff_cubic ha

/-- Second formal derivative of `Polynomial.cubicPoly a b c d`. -/
theorem cubicPoly_derivative_two {R : Type*} [CommRing R] (a b c d : R) :
    derivative^[2] (cubicPoly a b c d) = C (6 * a) * X + C (2 * b) := by
  rw [Function.iterate_succ_apply', Function.iterate_one, derivative_cubicPoly,
    derivative_quadPoly, show (2 : R) * (3 * a) = 6 * a by ring]

/-- Third formal derivative of `Polynomial.cubicPoly a b c d`. -/
theorem cubicPoly_derivative_three {R : Type*} [CommRing R] (a b c d : R) :
    derivative^[3] (cubicPoly a b c d) = C (6 * a) := by
  rw [Function.iterate_succ_apply', cubicPoly_derivative_two]
  simp only [derivative_add, derivative_mul, derivative_C, derivative_X,
    zero_mul, zero_add, add_zero, mul_one]

/-- `Polynomial.cubicRootSet` coincides with `{x : R | (cubicPoly a b c d).IsRoot x}`. -/
theorem cubicRootSet_eq_setOf_isRoot {R : Type*} [CommRing R] (a b c d : R) :
    cubicRootSet a b c d = {x : R | (cubicPoly a b c d).IsRoot x} := by
  ext x
  simp [IsRoot, cubicRootSet_def]

end CubicPolyHelpers

/-! ### Complex cubics and Vieta's formulas (`f:Vieta`) -/

section ComplexVieta

private lemma cubicPoly_factor_expand {R : Type*} [CommRing R] (a r₁ r₂ r₃ : R) :
    C a * (X - C r₁) * (X - C r₂) * (X - C r₃) =
      cubicPoly a (-(a * (r₁ + r₂ + r₃)))
        (a * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃)) (-(a * (r₁ * r₂ * r₃))) := by
  simp only [cubicPoly_def, C_neg, C_add, C_mul]
  ring

/-- For `a ≠ 0`, linear factorization of `cubicPoly a b c d` over `ℂ` is equivalent to its root
multiset being `{r₁, r₂, r₃}`. -/
theorem cubicPoly_eq_prod_iff_roots_eq {a b c d r₁ r₂ r₃ : ℂ} (ha : a ≠ 0) :
    cubicPoly a b c d = C a * (X - C r₁) * (X - C r₂) * (X - C r₃) ↔
      (cubicPoly a b c d).roots = {r₁, r₂, r₃} := by
  constructor
  · intro h
    have hca : C a ≠ 0 := C_ne_zero.mpr ha
    have h1 : C a * (X - C r₁) ≠ 0 := mul_ne_zero hca (X_sub_C_ne_zero r₁)
    have h2 : C a * (X - C r₁) * (X - C r₂) ≠ 0 := mul_ne_zero h1 (X_sub_C_ne_zero r₂)
    have h3 : C a * (X - C r₁) * (X - C r₂) * (X - C r₃) ≠ 0 := mul_ne_zero h2 (X_sub_C_ne_zero r₃)
    rw [h, roots_mul h3, roots_mul h2, roots_mul h1, roots_C, zero_add,
      roots_X_sub_C, roots_X_sub_C, roots_X_sub_C]
    rfl
  · intro hroots
    have hcard : (cubicPoly a b c d).roots.card = (cubicPoly a b c d).natDegree := by
      rw [hroots, natDegree_cubicPoly_of_ne_zero ha]
      rfl
    have hprod := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
    rw [cubicPoly_leadingCoeff ha, hroots] at hprod
    rw [← hprod]
    change C a * ((X - C r₁) ::ₘ (X - C r₂) ::ₘ {X - C r₃}).prod = _
    rw [Multiset.prod_cons, Multiset.prod_cons, Multiset.prod_singleton, mul_assoc, mul_assoc]

/-- **Vieta's formulas (forward direction, factored form)**: if `cubicPoly a b c d` factors over
`ℂ` as `C a * (X - C r₁) * (X - C r₂) * (X - C r₃)` with `a ≠ 0`, then `r₁, r₂, r₃` satisfy Vieta's
three relations. -/
theorem cubicPoly_vieta_of_eq_prod {a b c d r₁ r₂ r₃ : ℂ} (ha : a ≠ 0)
    (h : cubicPoly a b c d = C a * (X - C r₁) * (X - C r₂) * (X - C r₃)) :
    r₁ + r₂ + r₃ = -b / a ∧ r₁ * r₂ + r₁ * r₃ + r₂ * r₃ = c / a ∧ r₁ * r₂ * r₃ = -d / a := by
  rw [cubicPoly_factor_expand] at h
  have hc2 := congrArg (fun p : ℂ[X] ↦ p.coeff 2) h
  have hc1 := congrArg (fun p : ℂ[X] ↦ p.coeff 1) h
  have hc0 := congrArg (fun p : ℂ[X] ↦ p.coeff 0) h
  simp only [cubicPoly_def, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    at hc2 hc1 hc0
  norm_num at hc2 hc1 hc0
  refine ⟨?_, ?_, ?_⟩
  · rw [hc2, eq_div_iff ha]
    ring
  · rw [hc1, eq_div_iff ha]
    ring
  · rw [hc0, eq_div_iff ha]
    ring

/-- **Vieta's formulas (forward direction, multiset-of-roots form)**: if
`(cubicPoly a b c d).roots = {r₁, r₂, r₃}` over `ℂ` with `a ≠ 0`, then `r₁, r₂, r₃` satisfy
Vieta's three relations. -/
theorem cubicPoly_vieta_of_roots_eq {a b c d r₁ r₂ r₃ : ℂ} (ha : a ≠ 0)
    (h : (cubicPoly a b c d).roots = {r₁, r₂, r₃}) :
    r₁ + r₂ + r₃ = -b / a ∧ r₁ * r₂ + r₁ * r₃ + r₂ * r₃ = c / a ∧ r₁ * r₂ * r₃ = -d / a :=
  cubicPoly_vieta_of_eq_prod ha ((cubicPoly_eq_prod_iff_roots_eq ha).mpr h)

/-- **Vieta's formulas (converse, factored form)**: if `r₁, r₂, r₃ : ℂ` satisfy Vieta's three
relations for `cubicPoly a b c d` with `a ≠ 0`, then `cubicPoly a b c d` factors as
`C a * (X - C r₁) * (X - C r₂) * (X - C r₃)`. -/
theorem cubicPoly_eq_prod_of_vieta {a b c d r₁ r₂ r₃ : ℂ} (ha : a ≠ 0)
    (h1 : r₁ + r₂ + r₃ = -b / a) (h2 : r₁ * r₂ + r₁ * r₃ + r₂ * r₃ = c / a)
    (h3 : r₁ * r₂ * r₃ = -d / a) :
    cubicPoly a b c d = C a * (X - C r₁) * (X - C r₂) * (X - C r₃) := by
  rw [cubicPoly_factor_expand]
  have hb : b = -(a * (r₁ + r₂ + r₃)) := by
    rw [h1]
    field_simp [ha]
  have hc : c = a * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) := by
    rw [h2]
    field_simp [ha]
  have hd : d = -(a * (r₁ * r₂ * r₃)) := by
    rw [h3]
    field_simp [ha]
  rw [← hb, ← hc, ← hd]

/-- **Vieta's formulas (converse, multiset-of-roots form)**: if `r₁, r₂, r₃ : ℂ` satisfy Vieta's
three relations for `cubicPoly a b c d` with `a ≠ 0`, then `(cubicPoly a b c d).roots = {r₁, r₂,
r₃}`. -/
theorem cubicPoly_roots_eq_of_vieta {a b c d r₁ r₂ r₃ : ℂ} (ha : a ≠ 0)
    (h1 : r₁ + r₂ + r₃ = -b / a) (h2 : r₁ * r₂ + r₁ * r₃ + r₂ * r₃ = c / a)
    (h3 : r₁ * r₂ * r₃ = -d / a) :
    (cubicPoly a b c d).roots = {r₁, r₂, r₃} :=
  (cubicPoly_eq_prod_iff_roots_eq ha).mp (cubicPoly_eq_prod_of_vieta ha h1 h2 h3)

/-- **Vieta's formulas (converse, individual roots)**: if `r₁, r₂, r₃ : ℂ` satisfy Vieta's three
relations for `cubicPoly a b c d` with `a ≠ 0`, then each `rᵢ` is a root of `cubicPoly a b c
d`. -/
theorem cubicPoly_isRoot_of_vieta {a b c d r₁ r₂ r₃ : ℂ} (ha : a ≠ 0)
    (h1 : r₁ + r₂ + r₃ = -b / a) (h2 : r₁ * r₂ + r₁ * r₃ + r₂ * r₃ = c / a)
    (h3 : r₁ * r₂ * r₃ = -d / a) :
    (cubicPoly a b c d).IsRoot r₁ ∧
      (cubicPoly a b c d).IsRoot r₂ ∧
      (cubicPoly a b c d).IsRoot r₃ := by
  have hprod := cubicPoly_eq_prod_of_vieta ha h1 h2 h3
  refine ⟨?_, ?_, ?_⟩ <;> simp [IsRoot, hprod]

/-- **Vieta's equivalence for complex cubics (`roots` form)**: for `a ≠ 0`, the root multiset of
`cubicPoly a b c d` over `ℂ` equals `{r₁, r₂, r₃}` if and only if `r₁, r₂, r₃` satisfy Vieta's
three equations. -/
theorem cubicPoly_roots_iff_vieta {a b c d r₁ r₂ r₃ : ℂ} (ha : a ≠ 0) :
    (cubicPoly a b c d).roots = {r₁, r₂, r₃} ↔
      r₁ + r₂ + r₃ = -b / a ∧ r₁ * r₂ + r₁ * r₃ + r₂ * r₃ = c / a ∧ r₁ * r₂ * r₃ = -d / a :=
  ⟨cubicPoly_vieta_of_roots_eq ha,
    fun ⟨h1, h2, h3⟩ ↦ cubicPoly_roots_eq_of_vieta ha h1 h2 h3⟩

/-- **Vieta's equivalence for complex cubics (factored form)**: for `a ≠ 0`,
`cubicPoly a b c d = C a * (X - C r₁) * (X - C r₂) * (X - C r₃)` over `ℂ` if and only if
`r₁, r₂, r₃` satisfy Vieta's three equations. -/
theorem cubicPoly_eq_prod_iff_vieta {a b c d r₁ r₂ r₃ : ℂ} (ha : a ≠ 0) :
    cubicPoly a b c d = C a * (X - C r₁) * (X - C r₂) * (X - C r₃) ↔
      r₁ + r₂ + r₃ = -b / a ∧ r₁ * r₂ + r₁ * r₃ + r₂ * r₃ = c / a ∧ r₁ * r₂ * r₃ = -d / a :=
  (cubicPoly_eq_prod_iff_roots_eq ha).trans (cubicPoly_roots_iff_vieta ha)

/-- Every complex cubic `cubicPoly a b c d` with `a ≠ 0` splits over `ℂ` into three roots
counted with multiplicity. -/
theorem cubicPoly_exists_roots {a b c d : ℂ} (ha : a ≠ 0) :
    ∃ r₁ r₂ r₃ : ℂ, (cubicPoly a b c d).roots = {r₁, r₂, r₃} := by
  have hsplits : (cubicPoly a b c d).Splits := IsAlgClosed.splits _
  have hcard : (cubicPoly a b c d).roots.card = 3 := by
    rw [hsplits.natDegree_eq_card_roots.symm, natDegree_cubicPoly_of_ne_zero ha]
  exact Multiset.card_eq_three.mp hcard

end ComplexVieta

/-! ### Real cubics and their root classification (`f:cubicstart`) -/

section RealCubic

/-- Analytic first derivative of `x ↦ (cubicPoly a b c d).eval x`. -/
theorem deriv_cubicPoly_eval (a b c d r : ℝ) :
    deriv (fun x ↦ (cubicPoly a b c d).eval x) r = 3 * a * r ^ 2 + 2 * b * r + c := by
  rw [Polynomial.deriv, derivative_cubicPoly]
  simp

/-- Analytic second derivative of `x ↦ (cubicPoly a b c d).eval x`. -/
theorem deriv_deriv_cubicPoly_eval (a b c d r : ℝ) :
    deriv (fun x ↦ deriv (fun y ↦ (cubicPoly a b c d).eval y) x) r = 6 * a * r + 2 * b := by
  rw [deriv_deriv_polynomial_eval, cubicPoly_derivative_two]
  simp

/-- Algebraic characterization of a simple root of `cubicPoly a b c d`. -/
theorem isSimpleRoot_cubicPoly_iff (a b c d r : ℝ) :
    IsSimpleRoot (cubicPoly a b c d) r ↔
      a * r ^ 3 + b * r ^ 2 + c * r + d = 0 ∧ 3 * a * r ^ 2 + 2 * b * r + c ≠ 0 := by
  rw [isSimpleRoot_iff_eval_derivative, eval_cubicPoly, evalCubic_apply, derivative_cubicPoly]
  simp

/-- Calculus `deriv` characterization of a simple root of `cubicPoly a b c d`. -/
theorem isSimpleRoot_cubicPoly_iff_deriv (a b c d r : ℝ) :
    IsSimpleRoot (cubicPoly a b c d) r ↔
      (cubicPoly a b c d).eval r = 0 ∧
        deriv (fun x ↦ (cubicPoly a b c d).eval x) r ≠ 0 :=
  isSimpleRoot_iff_deriv (cubicPoly a b c d) r

/-- Algebraic characterization of a double root of `cubicPoly a b c d`. -/
theorem isDoubleRoot_cubicPoly_iff (a b c d r : ℝ) :
    IsDoubleRoot (cubicPoly a b c d) r ↔
      a * r ^ 3 + b * r ^ 2 + c * r + d = 0 ∧
        3 * a * r ^ 2 + 2 * b * r + c = 0 ∧
        6 * a * r + 2 * b ≠ 0 := by
  rw [isDoubleRoot_iff_eval_derivative, eval_cubicPoly, evalCubic_apply, derivative_cubicPoly,
    cubicPoly_derivative_two]
  simp

/-- Calculus `deriv`/`iteratedDeriv` characterization of a double root of `cubicPoly a b c d`. -/
theorem isDoubleRoot_cubicPoly_iff_deriv (a b c d r : ℝ) :
    IsDoubleRoot (cubicPoly a b c d) r ↔
      (cubicPoly a b c d).eval r = 0 ∧
        deriv (fun x ↦ (cubicPoly a b c d).eval x) r = 0 ∧
        iteratedDeriv 2 (fun x ↦ (cubicPoly a b c d).eval x) r ≠ 0 :=
  isDoubleRoot_iff_iteratedDeriv (cubicPoly a b c d) r

/-- Algebraic characterization of a triple root of `cubicPoly a b c d` (for `a ≠ 0`). -/
theorem isTripleRoot_cubicPoly_iff {a b c d : ℝ} (ha : a ≠ 0) (r : ℝ) :
    IsTripleRoot (cubicPoly a b c d) r ↔
      a * r ^ 3 + b * r ^ 2 + c * r + d = 0 ∧
        3 * a * r ^ 2 + 2 * b * r + c = 0 ∧
        6 * a * r + 2 * b = 0 := by
  rw [isTripleRoot_iff_eval_derivative, eval_cubicPoly, evalCubic_apply, derivative_cubicPoly,
    cubicPoly_derivative_two, cubicPoly_derivative_three]
  simp [ha]

/-- Calculus `deriv`/`iteratedDeriv` characterization of a triple root of `cubicPoly a b c d`
(for `a ≠ 0`). -/
theorem isTripleRoot_cubicPoly_iff_deriv {a b c d : ℝ} (ha : a ≠ 0) (r : ℝ) :
    IsTripleRoot (cubicPoly a b c d) r ↔
      (cubicPoly a b c d).eval r = 0 ∧
        deriv (fun x ↦ (cubicPoly a b c d).eval x) r = 0 ∧
        iteratedDeriv 2 (fun x ↦ (cubicPoly a b c d).eval x) r = 0 := by
  rw [isTripleRoot_iff_iteratedDeriv,
    iteratedDeriv_polynomial_eval (cubicPoly a b c d) 3 r,
    cubicPoly_derivative_three]
  simp [ha]

/-- Every real cubic `cubicPoly a b c d` with `a ≠ 0` has three complex roots counting
multiplicity. -/
theorem realCubic_complex_roots_card {a b c d : ℝ} (ha : a ≠ 0) :
    ((cubicPoly a b c d).map Complex.ofRealHom).roots.card = 3 := by
  rw [map_cubicPoly]
  obtain ⟨r₁, r₂, r₃, hr⟩ := cubicPoly_exists_roots
    (a := Complex.ofRealHom a) (b := Complex.ofRealHom b)
    (c := Complex.ofRealHom c) (d := Complex.ofRealHom d) (Complex.ofReal_ne_zero.mpr ha)
  rw [hr]
  rfl

/-- Case (i) of the real-cubic root classification (`f:cubicstart`): `cubicPoly a b c d` has
exactly one real root `r`, which is either a triple root or a simple real root accompanied by a
conjugate pair of simple non-real complex roots. -/
def RealCubicOneRoot (a b c d : ℝ) : Prop :=
  {x : ℝ | (cubicPoly a b c d).IsRoot x}.ncard = 1 ∧
    ∃ r : ℝ, (cubicPoly a b c d).IsRoot r ∧
      ((IsTripleRoot (cubicPoly a b c d) r ∧
          (cubicPoly a b c d).roots = {r, r, r}) ∨
        (IsSimpleRoot (cubicPoly a b c d) r ∧
          ∃ z : ℂ, z.im ≠ 0 ∧ z ≠ star z ∧
            ((cubicPoly a b c d).map Complex.ofRealHom).roots = {↑r, z, star z} ∧
            IsSimpleRoot ((cubicPoly a b c d).map Complex.ofRealHom) ↑r ∧
            IsSimpleRoot ((cubicPoly a b c d).map Complex.ofRealHom) z ∧
            IsSimpleRoot ((cubicPoly a b c d).map Complex.ofRealHom) (star z)))

/-- Definitional expansion of `RealCubicOneRoot`. -/
theorem realCubicOneRoot_def (a b c d : ℝ) :
    RealCubicOneRoot a b c d =
      ({x : ℝ | (cubicPoly a b c d).IsRoot x}.ncard = 1 ∧
        ∃ r : ℝ, (cubicPoly a b c d).IsRoot r ∧
          ((IsTripleRoot (cubicPoly a b c d) r ∧
              (cubicPoly a b c d).roots = {r, r, r}) ∨
            (IsSimpleRoot (cubicPoly a b c d) r ∧
              ∃ z : ℂ, z.im ≠ 0 ∧ z ≠ star z ∧
                ((cubicPoly a b c d).map Complex.ofRealHom).roots = {↑r, z, star z} ∧
                IsSimpleRoot ((cubicPoly a b c d).map Complex.ofRealHom) ↑r ∧
                IsSimpleRoot ((cubicPoly a b c d).map Complex.ofRealHom) z ∧
                IsSimpleRoot ((cubicPoly a b c d).map Complex.ofRealHom) (star z)))) := rfl

/-- Characterization of `RealCubicOneRoot`. -/
theorem realCubicOneRoot_iff (a b c d : ℝ) :
    RealCubicOneRoot a b c d ↔
      {x : ℝ | (cubicPoly a b c d).IsRoot x}.ncard = 1 ∧
        ∃ r : ℝ, (cubicPoly a b c d).IsRoot r ∧
          ((IsTripleRoot (cubicPoly a b c d) r ∧
              (cubicPoly a b c d).roots = {r, r, r}) ∨
            (IsSimpleRoot (cubicPoly a b c d) r ∧
              ∃ z : ℂ, z.im ≠ 0 ∧ z ≠ star z ∧
                ((cubicPoly a b c d).map Complex.ofRealHom).roots = {↑r, z, star z} ∧
                IsSimpleRoot ((cubicPoly a b c d).map Complex.ofRealHom) ↑r ∧
                IsSimpleRoot ((cubicPoly a b c d).map Complex.ofRealHom) z ∧
                IsSimpleRoot ((cubicPoly a b c d).map Complex.ofRealHom) (star z))) := Iff.rfl

/-- Case (ii) of the real-cubic root classification (`f:cubicstart`): `cubicPoly a b c d` has
exactly two distinct real roots, one simple and one double. -/
def RealCubicTwoRoots (a b c d : ℝ) : Prop :=
  {x : ℝ | (cubicPoly a b c d).IsRoot x}.ncard = 2 ∧
    ∃ r₁ r₂ : ℝ, r₁ ≠ r₂ ∧
      IsSimpleRoot (cubicPoly a b c d) r₁ ∧
      IsDoubleRoot (cubicPoly a b c d) r₂ ∧
      (cubicPoly a b c d).roots = {r₁, r₂, r₂}

/-- Definitional expansion of `RealCubicTwoRoots`. -/
theorem realCubicTwoRoots_def (a b c d : ℝ) :
    RealCubicTwoRoots a b c d =
      ({x : ℝ | (cubicPoly a b c d).IsRoot x}.ncard = 2 ∧
        ∃ r₁ r₂ : ℝ, r₁ ≠ r₂ ∧
          IsSimpleRoot (cubicPoly a b c d) r₁ ∧
          IsDoubleRoot (cubicPoly a b c d) r₂ ∧
          (cubicPoly a b c d).roots = {r₁, r₂, r₂}) := rfl

/-- Characterization of `RealCubicTwoRoots`. -/
theorem realCubicTwoRoots_iff (a b c d : ℝ) :
    RealCubicTwoRoots a b c d ↔
      {x : ℝ | (cubicPoly a b c d).IsRoot x}.ncard = 2 ∧
        ∃ r₁ r₂ : ℝ, r₁ ≠ r₂ ∧
          IsSimpleRoot (cubicPoly a b c d) r₁ ∧
          IsDoubleRoot (cubicPoly a b c d) r₂ ∧
          (cubicPoly a b c d).roots = {r₁, r₂, r₂} := Iff.rfl

/-- Case (iii) of the real-cubic root classification (`f:cubicstart`): `cubicPoly a b c d` has
exactly three distinct simple real roots. -/
def RealCubicThreeRoots (a b c d : ℝ) : Prop :=
  {x : ℝ | (cubicPoly a b c d).IsRoot x}.ncard = 3 ∧
    ∃ r₁ r₂ r₃ : ℝ, r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ ∧
      IsSimpleRoot (cubicPoly a b c d) r₁ ∧
      IsSimpleRoot (cubicPoly a b c d) r₂ ∧
      IsSimpleRoot (cubicPoly a b c d) r₃ ∧
      (cubicPoly a b c d).roots = {r₁, r₂, r₃}

/-- Definitional expansion of `RealCubicThreeRoots`. -/
theorem realCubicThreeRoots_def (a b c d : ℝ) :
    RealCubicThreeRoots a b c d =
      ({x : ℝ | (cubicPoly a b c d).IsRoot x}.ncard = 3 ∧
        ∃ r₁ r₂ r₃ : ℝ, r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ ∧
          IsSimpleRoot (cubicPoly a b c d) r₁ ∧
          IsSimpleRoot (cubicPoly a b c d) r₂ ∧
          IsSimpleRoot (cubicPoly a b c d) r₃ ∧
          (cubicPoly a b c d).roots = {r₁, r₂, r₃}) := rfl

/-- Characterization of `RealCubicThreeRoots`. -/
theorem realCubicThreeRoots_iff (a b c d : ℝ) :
    RealCubicThreeRoots a b c d ↔
      {x : ℝ | (cubicPoly a b c d).IsRoot x}.ncard = 3 ∧
        ∃ r₁ r₂ r₃ : ℝ, r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ ∧
          IsSimpleRoot (cubicPoly a b c d) r₁ ∧
          IsSimpleRoot (cubicPoly a b c d) r₂ ∧
          IsSimpleRoot (cubicPoly a b c d) r₃ ∧
          (cubicPoly a b c d).roots = {r₁, r₂, r₃} := Iff.rfl

/-- Mutual exclusivity between `RealCubicOneRoot` and `RealCubicTwoRoots`. -/
theorem RealCubicOneRoot.not_twoRoots {a b c d : ℝ} (h : RealCubicOneRoot a b c d) :
    ¬ RealCubicTwoRoots a b c d := by
  intro h2
  have h1 := (realCubicOneRoot_iff a b c d).mp h |>.1
  have h2' := (realCubicTwoRoots_iff a b c d).mp h2 |>.1
  omega

/-- Mutual exclusivity between `RealCubicOneRoot` and `RealCubicThreeRoots`. -/
theorem RealCubicOneRoot.not_threeRoots {a b c d : ℝ} (h : RealCubicOneRoot a b c d) :
    ¬ RealCubicThreeRoots a b c d := by
  intro h3
  have h1 := (realCubicOneRoot_iff a b c d).mp h |>.1
  have h3' := (realCubicThreeRoots_iff a b c d).mp h3 |>.1
  omega

/-- Mutual exclusivity between `RealCubicTwoRoots` and `RealCubicThreeRoots`. -/
theorem RealCubicTwoRoots.not_threeRoots {a b c d : ℝ} (h : RealCubicTwoRoots a b c d) :
    ¬ RealCubicThreeRoots a b c d := by
  intro h3
  have h2 := (realCubicTwoRoots_iff a b c d).mp h |>.1
  have h3' := (realCubicThreeRoots_iff a b c d).mp h3 |>.1
  omega

private lemma setOf_isRoot_eq_roots_toFinset {p : ℝ[X]} (hp : p ≠ 0) :
    {x : ℝ | p.IsRoot x} = (p.roots.toFinset : Set ℝ) := by
  classical
  ext x
  simp [mem_roots hp]

private lemma map_starRingEnd_complex_eq_self (f : ℝ[X]) :
    (f.map Complex.ofRealHom).map (starRingEnd ℂ) = f.map Complex.ofRealHom := by
  rw [Polynomial.map_map]
  congr 1
  ext x
  simp [Complex.conj_ofReal]

private lemma rootMultiplicity_star_eq {f : ℝ[X]} (z : ℂ) :
    (f.map Complex.ofRealHom).rootMultiplicity (star z) =
      (f.map Complex.ofRealHom).rootMultiplicity z := by
  conv_lhs => rw [← map_starRingEnd_complex_eq_self f]
  exact (eq_rootMultiplicity_map (starRingEnd ℂ).injective z).symm

private lemma realCubic_oneRoot_of_nonreal {a b c d : ℝ} (ha : a ≠ 0) {z : ℂ}
    (hz_mem : z ∈ ((cubicPoly a b c d).map Complex.ofRealHom).roots) (hz_im : z.im ≠ 0) :
    RealCubicOneRoot a b c d := by
  classical
  set f := cubicPoly a b c d
  set fc := f.map Complex.ofRealHom
  have hf0 : f ≠ 0 := cubicPoly_ne_zero ha b c d
  have hfc0 : fc ≠ 0 := (Polynomial.map_ne_zero_iff Complex.ofRealHom.injective).mpr hf0
  have hcard : fc.roots.card = 3 := realCubic_complex_roots_card ha
  have hzne : z ≠ star z := by
    intro h
    exact hz_im (Complex.conj_eq_iff_im.mp h.symm)
  have hmult_star : fc.rootMultiplicity (star z) = fc.rootMultiplicity z :=
    rootMultiplicity_star_eq z
  have hstar_mem : star z ∈ fc.roots := by
    rw [mem_roots hfc0, ← rootMultiplicity_pos hfc0, hmult_star, rootMultiplicity_pos hfc0,
      ← mem_roots hfc0]
    exact hz_mem
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hz_mem
  have hstar_t : star z ∈ t := by
    have hmem : star z ∈ z ::ₘ t := ht ▸ hstar_mem
    rcases Multiset.mem_cons.mp hmem with heq | hmem_t
    · exact absurd heq.symm hzne
    · exact hmem_t
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hstar_t
  have hs_card : s.card = 1 := by
    have hc := congrArg Multiset.card ht
    rw [hs, hcard, Multiset.card_cons, Multiset.card_cons] at hc
    omega
  obtain ⟨w, rfl⟩ := Multiset.card_eq_one.mp hs_card
  have hfc_roots : fc.roots = {w, z, star z} := by
    rw [ht, hs]
    change z ::ₘ star z ::ₘ w ::ₘ 0 = w ::ₘ z ::ₘ star z ::ₘ 0
    rw [Multiset.cons_swap (star z) w 0, Multiset.cons_swap z w (star z ::ₘ 0)]
  have hcnt_eq : fc.roots.count (star z) = fc.roots.count z := by
    rw [count_roots, count_roots, hmult_star]
  have hw_ne_z : w ≠ z := by
    intro hwz
    have h1 : fc.roots.count z = 2 := by
      rw [hfc_roots, hwz, Multiset.insert_eq_cons, Multiset.insert_eq_cons,
        Multiset.count_cons_self, Multiset.count_cons_self, Multiset.count_singleton,
        ite_eq_right hzne]
    have h2 : fc.roots.count (star z) = 1 := by
      rw [hfc_roots, hwz, Multiset.insert_eq_cons, Multiset.insert_eq_cons,
        Multiset.count_cons_of_ne hzne.symm, Multiset.count_cons_of_ne hzne.symm,
        Multiset.count_singleton, ite_eq_left rfl]
    omega
  have hw_ne_star : w ≠ star z := by
    intro hws
    have h1 : fc.roots.count (star z) = 2 := by
      rw [hfc_roots, hws, Multiset.insert_eq_cons, Multiset.insert_eq_cons,
        Multiset.count_cons_self, Multiset.count_cons_of_ne hzne.symm,
        Multiset.count_singleton, ite_eq_left rfl]
    have h2 : fc.roots.count z = 1 := by
      rw [hfc_roots, hws, Multiset.insert_eq_cons, Multiset.insert_eq_cons,
        Multiset.count_cons_of_ne hzne, Multiset.count_cons_self,
        Multiset.count_singleton, ite_eq_right hzne]
    omega
  have hw_im : w.im = 0 := by
    by_contra hwim
    have hstar_w_mem : star w ∈ fc.roots := by
      rw [mem_roots hfc0, ← rootMultiplicity_pos hfc0, rootMultiplicity_star_eq,
        ← count_roots, hfc_roots]
      simp [Multiset.insert_eq_cons]
    rw [hfc_roots] at hstar_w_mem
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hstar_w_mem
    rcases hstar_w_mem with h1 | h2 | h3
    · exact hwim (Complex.conj_eq_iff_im.mp h1)
    · exact hw_ne_star (by simpa using congrArg star h2)
    · exact hw_ne_z (by simpa using congrArg star h3)
  set r : ℝ := w.re
  have hwr : (r : ℂ) = w := Complex.ext rfl hw_im.symm
  have hfc_roots_r : fc.roots = {↑r, z, star z} := by rwa [hwr]
  have hset : {x : ℝ | f.IsRoot x} = {r} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    have hx : f.IsRoot x ↔ (x : ℂ) ∈ fc.roots := by
      rw [mem_roots hfc0, ← isRoot_map_iff Complex.ofRealHom.injective]
      rfl
    rw [hx, hfc_roots_r]
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    constructor
    · rintro (h | h | h)
      · exact Complex.ofReal_inj.mp h
      · have hcim := congrArg Complex.im h
        simp only [Complex.ofReal_im] at hcim
        exact absurd hcim.symm hz_im
      · have hcim := congrArg Complex.im h
        simp only [Complex.ofReal_im, Complex.star_def, Complex.conj_im] at hcim
        exact absurd (neg_eq_zero.mp hcim.symm) hz_im
    · rintro rfl
      exact Or.inl rfl
  have hncard : {x : ℝ | f.IsRoot x}.ncard = 1 := by
    rw [hset, Set.ncard_singleton]
  have hr_root : f.IsRoot r := by
    have : r ∈ ({x : ℝ | f.IsRoot x} : Set ℝ) := by rw [hset]; exact rfl
    exact this
  have hr_ne_z : (r : ℂ) ≠ z := hwr.symm ▸ hw_ne_z
  have hr_ne_star : (r : ℂ) ≠ star z := hwr.symm ▸ hw_ne_star
  have hmult_r : fc.rootMultiplicity (r : ℂ) = 1 := by
    rw [← count_roots, hfc_roots_r, Multiset.insert_eq_cons, Multiset.insert_eq_cons,
      Multiset.count_cons_self, Multiset.count_cons_of_ne hr_ne_z,
      Multiset.count_singleton, ite_eq_right hr_ne_star]
  have hmult_z : fc.rootMultiplicity z = 1 := by
    rw [← count_roots, hfc_roots_r, Multiset.insert_eq_cons, Multiset.insert_eq_cons,
      Multiset.count_cons_of_ne hr_ne_z.symm, Multiset.count_cons_self,
      Multiset.count_singleton, ite_eq_right hzne]
  have hmult_star_one : fc.rootMultiplicity (star z) = 1 := by
    rw [hmult_star, hmult_z]
  have hf_simple : IsSimpleRoot f r := by
    rw [← isSimpleRoot_map_iff Complex.ofRealHom.injective]
    exact hmult_r
  exact ⟨hncard, r, hr_root, Or.inr ⟨hf_simple, z, hz_im, hzne, hfc_roots_r,
    hmult_r, hmult_z, hmult_star_one⟩⟩

private lemma realCubic_split_classification {a b c d : ℝ} (ha : a ≠ 0)
    (hsplit : (cubicPoly a b c d).Splits) :
    RealCubicOneRoot a b c d ∨ RealCubicTwoRoots a b c d ∨ RealCubicThreeRoots a b c d := by
  classical
  set f := cubicPoly a b c d
  have hf0 : f ≠ 0 := cubicPoly_ne_zero ha b c d
  have hcard : f.roots.card = 3 := by
    rw [hsplit.natDegree_eq_card_roots.symm, natDegree_cubicPoly_of_ne_zero ha]
  obtain ⟨r₁, r₂, r₃, hr⟩ := Multiset.card_eq_three.mp hcard
  have hset : {x : ℝ | f.IsRoot x} = ({r₁, r₂, r₃} : Finset ℝ) := by
    rw [setOf_isRoot_eq_roots_toFinset hf0, hr]
    ext x
    simp
  by_cases h12 : r₁ = r₂
  · by_cases h23 : r₂ = r₃
    · -- Triple root `r₁ = r₂ = r₃`
      subst h12
      subst h23
      left
      have hset1 : {x : ℝ | f.IsRoot x} = {r₁} := by
        rw [hset]
        ext x
        simp
      have hncard : {x : ℝ | f.IsRoot x}.ncard = 1 := by
        rw [hset1, Set.ncard_singleton]
      have hr1 : f.IsRoot r₁ := by
        rw [← mem_roots hf0, hr]
        simp
      have htriple : IsTripleRoot f r₁ := by
        rw [isTripleRoot_iff, ← count_roots, hr]
        simp
      exact ⟨hncard, r₁, hr1, Or.inl ⟨htriple, hr⟩⟩
    · -- Double root `r₁ = r₂`, simple root `r₃`
      subst h12
      right; left
      have hset2 : {x : ℝ | f.IsRoot x} = ({r₃, r₁} : Finset ℝ) := by
        rw [hset]
        ext x
        simp [or_comm]
      have hncard : {x : ℝ | f.IsRoot x}.ncard = 2 := by
        rw [hset2, Set.ncard_coe_finset, Finset.card_pair (Ne.symm h23)]
      have hr_perm : f.roots = {r₃, r₁, r₁} := by
        rw [hr]
        exact Multiset.ext.mpr fun x ↦ by
          by_cases hx1 : x = r₁ <;> by_cases hx3 : x = r₃ <;> simp_all
      have hs3 : IsSimpleRoot f r₃ := by
        rw [isSimpleRoot_iff, ← count_roots, hr_perm]
        simp [Ne.symm h23]
      have hd1 : IsDoubleRoot f r₁ := by
        rw [isDoubleRoot_iff, ← count_roots, hr_perm]
        simp [h23]
      exact ⟨hncard, r₃, r₁, Ne.symm h23, hs3, hd1, hr_perm⟩
  · by_cases h13 : r₁ = r₃
    · -- Double root `r₁ = r₃`, simple root `r₂`
      subst h13
      right; left
      have hset2 : {x : ℝ | f.IsRoot x} = ({r₂, r₁} : Finset ℝ) := by
        rw [hset]
        ext x
        simp [or_comm]
      have hncard : {x : ℝ | f.IsRoot x}.ncard = 2 := by
        rw [hset2, Set.ncard_coe_finset, Finset.card_pair (Ne.symm h12)]
      have hr_perm : f.roots = {r₂, r₁, r₁} := by
        rw [hr]
        exact Multiset.ext.mpr fun x ↦ by
          by_cases hx1 : x = r₁ <;> by_cases hx2 : x = r₂ <;> simp_all
      have hs2 : IsSimpleRoot f r₂ := by
        rw [isSimpleRoot_iff, ← count_roots, hr_perm]
        simp [Ne.symm h12]
      have hd1 : IsDoubleRoot f r₁ := by
        rw [isDoubleRoot_iff, ← count_roots, hr_perm]
        simp [h12]
      exact ⟨hncard, r₂, r₁, Ne.symm h12, hs2, hd1, hr_perm⟩
    · by_cases h23 : r₂ = r₃
      · -- Double root `r₂ = r₃`, simple root `r₁`
        subst h23
        right; left
        have hset2 : {x : ℝ | f.IsRoot x} = ({r₁, r₂} : Finset ℝ) := by
          rw [hset]
          ext x
          simp
        have hncard : {x : ℝ | f.IsRoot x}.ncard = 2 := by
          rw [hset2, Set.ncard_coe_finset, Finset.card_pair h12]
        have hs1 : IsSimpleRoot f r₁ := by
          rw [isSimpleRoot_iff, ← count_roots, hr]
          simp [h12]
        have hd2 : IsDoubleRoot f r₂ := by
          rw [isDoubleRoot_iff, ← count_roots, hr]
          simp [Ne.symm h12]
        exact ⟨hncard, r₁, r₂, h12, hs1, hd2, hr⟩
      · -- Three distinct simple roots `r₁, r₂, r₃`
        right; right
        have hncard : {x : ℝ | f.IsRoot x}.ncard = 3 := by
          rw [hset, Set.ncard_coe_finset, Finset.card_insert_of_notMem, Finset.card_pair h23]
          simp [h12, h13]
        have hs1 : IsSimpleRoot f r₁ := by
          rw [isSimpleRoot_iff, ← count_roots, hr]
          simp [h12, h13]
        have hs2 : IsSimpleRoot f r₂ := by
          rw [isSimpleRoot_iff, ← count_roots, hr]
          simp [Ne.symm h12, h23]
        have hs3 : IsSimpleRoot f r₃ := by
          rw [isSimpleRoot_iff, ← count_roots, hr]
          simp [Ne.symm h13, Ne.symm h23]
        exact ⟨hncard, r₁, r₂, r₃, h12, h13, h23, hs1, hs2, hs3, hr⟩

/-- **Exact classification of real cubics (`f:cubicstart`)**: for `a ≠ 0`, `cubicPoly a b c d`
satisfies one and only one of `RealCubicOneRoot`, `RealCubicTwoRoots`, or
`RealCubicThreeRoots`. -/
theorem realCubic_root_classification {a b c d : ℝ} (ha : a ≠ 0) :
    (RealCubicOneRoot a b c d ∧ ¬ RealCubicTwoRoots a b c d ∧
        ¬ RealCubicThreeRoots a b c d) ∨
      (¬ RealCubicOneRoot a b c d ∧ RealCubicTwoRoots a b c d ∧
        ¬ RealCubicThreeRoots a b c d) ∨
      (¬ RealCubicOneRoot a b c d ∧ ¬ RealCubicTwoRoots a b c d ∧
        RealCubicThreeRoots a b c d) := by
  have hexh : RealCubicOneRoot a b c d ∨ RealCubicTwoRoots a b c d ∨
      RealCubicThreeRoots a b c d := by
    by_cases hnonreal : ∃ z ∈ ((cubicPoly a b c d).map Complex.ofRealHom).roots, z.im ≠ 0
    · obtain ⟨z, hz_mem, hz_im⟩ := hnonreal
      exact Or.inl (realCubic_oneRoot_of_nonreal ha hz_mem hz_im)
    · push Not at hnonreal
      have hrange : ∀ z ∈ ((cubicPoly a b c d).map Complex.ofRealHom).roots,
          z ∈ Complex.ofRealHom.range := by
        intro z hz
        refine ⟨z.re, ?_⟩
        exact Complex.ext rfl (hnonreal z hz).symm
      have hfc_splits : ((cubicPoly a b c d).map Complex.ofRealHom).Splits :=
        IsAlgClosed.splits _
      have hf_splits : (cubicPoly a b c d).Splits :=
        Splits.of_splits_map_of_injective Complex.ofRealHom.injective hfc_splits hrange
      exact realCubic_split_classification ha hf_splits
  rcases hexh with h1 | h2 | h3
  · exact Or.inl ⟨h1, h1.not_twoRoots, h1.not_threeRoots⟩
  · exact Or.inr (Or.inl ⟨fun h1 ↦ h1.not_twoRoots h2, h2, h2.not_threeRoots⟩)
  · exact Or.inr (Or.inr ⟨fun h1 ↦ h1.not_threeRoots h3, fun h2 ↦ h2.not_threeRoots h3, h3⟩)

/-- Unique-index formulation of the real-cubic root trichotomy (`f:cubicstart`). -/
theorem existsUnique_realCubic_root_case {a b c d : ℝ} (ha : a ≠ 0) :
    ∃! i : Fin 3, match i with
      | 0 => RealCubicOneRoot a b c d
      | 1 => RealCubicTwoRoots a b c d
      | 2 => RealCubicThreeRoots a b c d := by
  rcases realCubic_root_classification ha with
      ⟨h1, hn2, hn3⟩ | ⟨hn1, h2, hn3⟩ | ⟨hn1, hn2, h3⟩
  · refine ⟨0, h1, fun j hj ↦ ?_⟩
    fin_cases j <;> simp_all
  · refine ⟨1, h2, fun j hj ↦ ?_⟩
    fin_cases j <;> simp_all
  · refine ⟨2, h3, fun j hj ↦ ?_⟩
    fin_cases j <;> simp_all

/-- For `a ≠ 0`, `cubicPoly a b c d` has `1` real root if and only if `RealCubicOneRoot`
holds. -/
theorem realCubic_ncard_isRoot_eq_one_iff {a b c d : ℝ} (ha : a ≠ 0) :
    {x : ℝ | (cubicPoly a b c d).IsRoot x}.ncard = 1 ↔ RealCubicOneRoot a b c d := by
  constructor
  · intro h
    rcases realCubic_root_classification ha with ⟨h1, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩
    · exact h1
    · have := (realCubicTwoRoots_iff a b c d).mp h2 |>.1; omega
    · have := (realCubicThreeRoots_iff a b c d).mp h3 |>.1; omega
  · exact fun h ↦ ((realCubicOneRoot_iff a b c d).mp h).1

/-- For `a ≠ 0`, `cubicPoly a b c d` has `2` distinct real roots if and only if
`RealCubicTwoRoots` holds. -/
theorem realCubic_ncard_isRoot_eq_two_iff {a b c d : ℝ} (ha : a ≠ 0) :
    {x : ℝ | (cubicPoly a b c d).IsRoot x}.ncard = 2 ↔ RealCubicTwoRoots a b c d := by
  constructor
  · intro h
    rcases realCubic_root_classification ha with ⟨h1, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩
    · have := (realCubicOneRoot_iff a b c d).mp h1 |>.1; omega
    · exact h2
    · have := (realCubicThreeRoots_iff a b c d).mp h3 |>.1; omega
  · exact fun h ↦ ((realCubicTwoRoots_iff a b c d).mp h).1

/-- For `a ≠ 0`, `cubicPoly a b c d` has `3` distinct real roots if and only if
`RealCubicThreeRoots` holds. -/
theorem realCubic_ncard_isRoot_eq_three_iff {a b c d : ℝ} (ha : a ≠ 0) :
    {x : ℝ | (cubicPoly a b c d).IsRoot x}.ncard = 3 ↔ RealCubicThreeRoots a b c d := by
  constructor
  · intro h
    rcases realCubic_root_classification ha with ⟨h1, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩
    · have := (realCubicOneRoot_iff a b c d).mp h1 |>.1; omega
    · have := (realCubicTwoRoots_iff a b c d).mp h2 |>.1; omega
    · exact h3
  · exact fun h ↦ ((realCubicThreeRoots_iff a b c d).mp h).1

end RealCubic

/-! ### Concrete non-vacuity witnesses for the real-cubic root regimes -/

section Witnesses

/-- Non-vacuity witness for case (i)-simple-plus-conjugate: `x ^ 3 + x` has unique real root
`0` (simple) and non-real conjugate simple roots `±i`. -/
theorem witness_oneRoot_simple_conj :
    RealCubicOneRoot 1 0 1 0 ∧
      ¬ RealCubicTwoRoots 1 0 1 0 ∧
      ¬ RealCubicThreeRoots 1 0 1 0 ∧
      IsSimpleRoot (cubicPoly (1 : ℝ) 0 1 0) 0 ∧
      ((cubicPoly (1 : ℝ) 0 1 0).map Complex.ofRealHom).roots =
        {0, Complex.I, star Complex.I} := by
  have hroot0 : (cubicPoly (1 : ℝ) 0 1 0).IsRoot 0 := by
    rw [IsRoot, eval_cubicPoly, evalCubic_apply]
    norm_num
  have hsimple0 : IsSimpleRoot (cubicPoly (1 : ℝ) 0 1 0) 0 := by
    rw [isSimpleRoot_cubicPoly_iff]
    norm_num
  have hset : {x : ℝ | (cubicPoly (1 : ℝ) 0 1 0).IsRoot x} = {0} := by
    ext x
    simp only [Set.mem_ofPred_eq, IsRoot, eval_cubicPoly, evalCubic_apply, Set.mem_singleton_iff]
    constructor
    · intro hx
      have hfac : 1 * x ^ 3 + 0 * x ^ 2 + 1 * x + 0 = x * (x ^ 2 + 1) := by ring
      rw [hfac, mul_eq_zero] at hx
      rcases hx with rfl | hx2
      · rfl
      · nlinarith [sq_nonneg x]
    · rintro rfl
      norm_num
  have hncard : {x : ℝ | (cubicPoly (1 : ℝ) 0 1 0).IsRoot x}.ncard = 1 := by
    rw [hset, Set.ncard_singleton]
  have hcroots :
      ((cubicPoly (1 : ℝ) 0 1 0).map Complex.ofRealHom).roots =
        {0, Complex.I, star Complex.I} := by
    rw [map_cubicPoly]
    simp only [map_one, map_zero]
    rw [cubicPoly_roots_iff_vieta (one_ne_zero : (1 : ℂ) ≠ 0)]
    simp only [Complex.star_def, Complex.conj_I]
    refine ⟨?_, ?_, ?_⟩ <;> norm_num
  have hI_im : Complex.I.im ≠ 0 := by simp
  have hI_ne_star : Complex.I ≠ star Complex.I := by
    intro h
    exact hI_im (Complex.conj_eq_iff_im.mp h.symm)
  have h1 : RealCubicOneRoot 1 0 1 0 := by
    refine ⟨hncard, 0, hroot0, Or.inr ⟨hsimple0, Complex.I, hI_im, hI_ne_star, hcroots, ?_, ?_, ?_⟩⟩
    · simpa using
        (isSimpleRoot_map_iff Complex.ofRealHom.injective (cubicPoly (1 : ℝ) 0 1 0) 0).mpr
          hsimple0
    · rw [isSimpleRoot_iff, ← count_roots, hcroots, Multiset.insert_eq_cons,
        Multiset.insert_eq_cons, Multiset.count_cons_of_ne Complex.I_ne_zero,
        Multiset.count_cons_self, Multiset.count_singleton, ite_eq_right hI_ne_star]
    · rw [isSimpleRoot_iff, ← count_roots, hcroots, Multiset.insert_eq_cons,
        Multiset.insert_eq_cons, Multiset.count_cons_of_ne,
        Multiset.count_cons_of_ne hI_ne_star.symm, Multiset.count_singleton, ite_eq_left rfl]
      intro h0
      have h_im := congrArg Complex.im h0
      simp at h_im
  exact ⟨h1, h1.not_twoRoots, h1.not_threeRoots, hsimple0, hcroots⟩

/-- Non-vacuity witness for case (i)-triple: `x ^ 3` has unique real root `0` of multiplicity
`3`. -/
theorem witness_oneRoot_triple :
    RealCubicOneRoot 1 0 0 0 ∧
      ¬ RealCubicTwoRoots 1 0 0 0 ∧
      ¬ RealCubicThreeRoots 1 0 0 0 ∧
      IsTripleRoot (cubicPoly (1 : ℝ) 0 0 0) 0 ∧
      (cubicPoly (1 : ℝ) 0 0 0).roots = {0, 0, 0} := by
  have hpoly : cubicPoly (1 : ℝ) 0 0 0 = X ^ 3 := by
    rw [cubicPoly_def]
    simp
  have hroots : (cubicPoly (1 : ℝ) 0 0 0).roots = {0, 0, 0} := by
    rw [hpoly, roots_X_pow]
    rfl
  have htriple : IsTripleRoot (cubicPoly (1 : ℝ) 0 0 0) 0 := by
    rw [isTripleRoot_cubicPoly_iff one_ne_zero]
    norm_num
  have hset : {x : ℝ | (cubicPoly (1 : ℝ) 0 0 0).IsRoot x} = {0} := by
    ext x
    simp only [Set.mem_ofPred_eq, IsRoot, eval_cubicPoly, evalCubic_apply, Set.mem_singleton_iff]
    constructor <;> intro hx
    · have hx3 : x ^ 3 = 0 := by linarith
      exact (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp hx3
    · subst hx; norm_num
  have h1 : RealCubicOneRoot 1 0 0 0 :=
    ⟨by rw [hset, Set.ncard_singleton], 0, by simp, Or.inl ⟨htriple, hroots⟩⟩
  exact ⟨h1, h1.not_twoRoots, h1.not_threeRoots, htriple, hroots⟩

/-- Non-vacuity witness for case (ii): `(x - 1) ^ 2 * (x + 2) = x ^ 3 - 3 * x + 2` has simple
root `-2` and double root `1`. -/
theorem witness_twoRoots :
    RealCubicTwoRoots 1 0 (-3) 2 ∧
      ¬ RealCubicOneRoot 1 0 (-3) 2 ∧
      ¬ RealCubicThreeRoots 1 0 (-3) 2 ∧
      IsSimpleRoot (cubicPoly (1 : ℝ) 0 (-3) 2) (-2) ∧
      IsDoubleRoot (cubicPoly (1 : ℝ) 0 (-3) 2) 1 ∧
      (cubicPoly (1 : ℝ) 0 (-3) 2).roots = {-2, 1, 1} := by
  have hpoly : cubicPoly (1 : ℝ) 0 (-3) 2 = (X - C 1) ^ 2 * (X - C (-2)) := by
    rw [cubicPoly_def]
    simp only [map_neg, map_ofNat, C_1, C_0, one_mul, zero_mul, add_zero]
    ring
  have hne : (X - C (1 : ℝ)) ^ 2 * (X - C (-2)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (X_sub_C_ne_zero 1)) (X_sub_C_ne_zero (-2))
  have hroots : (cubicPoly (1 : ℝ) 0 (-3) 2).roots = {-2, 1, 1} := by
    rw [hpoly, roots_mul hne, roots_pow, roots_X_sub_C, roots_X_sub_C]
    simp only [Multiset.insert_eq_cons]
    exact Multiset.ext.mpr fun x ↦ by
      by_cases hx1 : x = 1 <;> by_cases hx2 : x = -2 <;> simp_all
  have hsimple : IsSimpleRoot (cubicPoly (1 : ℝ) 0 (-3) 2) (-2) := by
    rw [isSimpleRoot_cubicPoly_iff]
    norm_num
  have hdouble : IsDoubleRoot (cubicPoly (1 : ℝ) 0 (-3) 2) 1 := by
    rw [isDoubleRoot_cubicPoly_iff]
    norm_num
  have hset : {x : ℝ | (cubicPoly (1 : ℝ) 0 (-3) 2).IsRoot x} = ({-2, 1} : Finset ℝ) := by
    rw [setOf_isRoot_eq_roots_toFinset (cubicPoly_ne_zero one_ne_zero 0 (-3) 2), hroots]
    ext x
    simp
  have hncard : {x : ℝ | (cubicPoly (1 : ℝ) 0 (-3) 2).IsRoot x}.ncard = 2 := by
    rw [hset, Set.ncard_coe_finset, Finset.card_pair (by norm_num)]
  have h2 : RealCubicTwoRoots 1 0 (-3) 2 :=
    ⟨hncard, -2, 1, by norm_num, hsimple, hdouble, hroots⟩
  exact ⟨h2, fun h1 ↦ h1.not_twoRoots h2, h2.not_threeRoots, hsimple, hdouble, hroots⟩

/-- Non-vacuity witness for case (iii): `x ^ 3 - x` has three distinct simple real roots
`-1`, `0`, and `1`. -/
theorem witness_threeRoots :
    RealCubicThreeRoots 1 0 (-1) 0 ∧
      ¬ RealCubicOneRoot 1 0 (-1) 0 ∧
      ¬ RealCubicTwoRoots 1 0 (-1) 0 ∧
      IsSimpleRoot (cubicPoly (1 : ℝ) 0 (-1) 0) (-1) ∧
      IsSimpleRoot (cubicPoly (1 : ℝ) 0 (-1) 0) 0 ∧
      IsSimpleRoot (cubicPoly (1 : ℝ) 0 (-1) 0) 1 ∧
      (cubicPoly (1 : ℝ) 0 (-1) 0).roots = {-1, 0, 1} := by
  have hpoly : cubicPoly (1 : ℝ) 0 (-1) 0 = (X - C (-1)) * (X - C 0) * (X - C 1) := by
    rw [cubicPoly_def]
    simp only [map_neg, C_0, C_1, one_mul, zero_mul, add_zero, sub_zero]
    ring
  have h12 : (X - C (-1 : ℝ)) * (X - C 0) ≠ 0 :=
    mul_ne_zero (X_sub_C_ne_zero (-1)) (X_sub_C_ne_zero 0)
  have h123 : (X - C (-1 : ℝ)) * (X - C 0) * (X - C 1) ≠ 0 :=
    mul_ne_zero h12 (X_sub_C_ne_zero 1)
  have hroots : (cubicPoly (1 : ℝ) 0 (-1) 0).roots = {-1, 0, 1} := by
    rw [hpoly, roots_mul h123, roots_mul h12, roots_X_sub_C, roots_X_sub_C, roots_X_sub_C]
    rfl
  have hs_neg1 : IsSimpleRoot (cubicPoly (1 : ℝ) 0 (-1) 0) (-1) := by
    rw [isSimpleRoot_cubicPoly_iff]; norm_num
  have hs_0 : IsSimpleRoot (cubicPoly (1 : ℝ) 0 (-1) 0) 0 := by
    rw [isSimpleRoot_cubicPoly_iff]; norm_num
  have hs_1 : IsSimpleRoot (cubicPoly (1 : ℝ) 0 (-1) 0) 1 := by
    rw [isSimpleRoot_cubicPoly_iff]; norm_num
  have hset : {x : ℝ | (cubicPoly (1 : ℝ) 0 (-1) 0).IsRoot x} = ({-1, 0, 1} : Finset ℝ) := by
    rw [setOf_isRoot_eq_roots_toFinset (cubicPoly_ne_zero one_ne_zero 0 (-1) 0), hroots]
    ext x
    simp
  have hncard : {x : ℝ | (cubicPoly (1 : ℝ) 0 (-1) 0).IsRoot x}.ncard = 3 := by
    rw [hset, Set.ncard_coe_finset, Finset.card_insert_of_notMem, Finset.card_pair]
    all_goals norm_num
  have h3 : RealCubicThreeRoots 1 0 (-1) 0 :=
    ⟨hncard, -1, 0, 1, by norm_num, by norm_num, by norm_num, hs_neg1, hs_0, hs_1, hroots⟩
  exact ⟨h3, fun h1 ↦ h1.not_threeRoots h3, fun h2 ↦ h2.not_threeRoots h3,
    hs_neg1, hs_0, hs_1, hroots⟩

end Witnesses

end Papers.arxiv_2302_10731

end
