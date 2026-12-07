module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armengol Gasull, Florian Luca, Juan L.
   Varona, "Three essays on Machin's type formulas", arXiv:2302.00154 (v2),
   https://arxiv.org/abs/2302.00154, DOI: https://doi.org/10.1016/j.indag.2023.07.002. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Papers.arxiv_2302_00154.ClassicalIdentities

import PaperLib.FieldTheory.RatFunc.FractionDegree
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.NumberTheory.Niven

/-!
# The Machin Formulas Machine ($R_j(n, x)$)

This module formalizes Sections 3.1–3.4 of Gasull, Luca, and Varona, *Three essays on Machin's
type formulas* (`arXiv:2302.00154v2`), under standard Lean axioms: Section 3 ODE and rational
tangent preliminaries, the integer polynomials $\mathrm{numer}_n, \mathrm{denom}_n$, the rational
functions $R_j(n, x)$ ($j \in \{0,1,2,3\}$) over $\mathbb{Q}(X)$, $\mathbb{Q}$, and $\mathbb{R}$,
complex-power and trigonometric formulas, coprimality in $\mathbb{Q}[X]$, low-degree closed forms
(with the repaired denominator and counterexample for $R_1(3, x)$), recurrence, symmetries,
composition and dyadic iteration, rational pole/zero classification, Theorem 2
(`machin_machine_rat_mul_pi`), unit-ball reflection, Figure 1 vanishing around $x = -1$, and
Section 3.4 examples.

## Formalization notes

In `arXiv:2302.00154v2`, Section 3.1, page 10 (line 790 of `Machin-three-issues-final.tex`), the
displayed list prints `R_1(3, x) = (-x^3 - 3x^2 + 3x + 1) / (x^3 - 3x^2 + 3x + 1)`. From
Equation (21) with `denom_3(x) = 1 - 3x^2` and `numer_3(x) = 3x - x^3`, the denominator linear
coefficient is `-3`: `R_1(3, x) = (-x^3 - 3x^2 + 3x + 1) / (x^3 - 3x^2 - 3x + 1)`
(`machinR_one_three`). At `x = 2`, the true and printed denominators are `-9` and `3`,
`R_1(3, 2) = 13 / 9`, and the printed ratio gives `-13 / 3`
(`machinRat_one_three_at_two_ne_printed`).
-/

public section

namespace Papers.arxiv_2302_00154

open Real Polynomial
open scoped Polynomial QuadraticAlgebra

/-! ### Section 3 preliminaries: reciprocal arctangent, ODE criterion, and rational tangents -/

theorem arctan_one_div_eq_sign_mul_pi_div_two_sub {x : ℝ} (hx : x ≠ 0) :
    arctan (1 / x) = Real.sign x * (π / 2) - arctan x := by
  rw [one_div]; rcases hx.lt_or_gt with hlt | hgt
  · rw [Real.sign_of_neg hlt, arctan_inv_of_neg hlt]; ring
  · rw [Real.sign_of_pos hgt, arctan_inv_of_pos hgt]; ring

theorem arctan_sub_half_arctan_double {x : ℝ} (hx : |x| ≠ 1) :
    arctan x - (1 / 2 : ℝ) * arctan (2 * x / (1 - x ^ 2)) =
      if 1 < x then π / 2 else if x < -1 then -(π / 2) else 0 := by
  have hx1 : x ≠ 1 := fun h ↦ hx (by simp [h]); have hxm1 : x ≠ -1 := fun h ↦ hx (by simp [h])
  split_ifs with hgt hlt
  · linarith [two_mul_arctan_add_pi hgt]
  · linarith [two_mul_arctan_sub_pi hlt]
  · linarith [two_mul_arctan (lt_of_le_of_ne (not_lt.mp hlt) hxm1.symm)
      (lt_of_le_of_ne (not_lt.mp hgt) hx1)]

theorem hasDerivAt_arctan_comp_iff {f : ℝ → ℝ} {f' r x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ arctan (f t)) (r / (1 + x ^ 2)) x ↔
      f' / (1 + f x ^ 2) = r / (1 + x ^ 2) := by
  have hd : HasDerivAt (fun t ↦ arctan (f t)) (f' / (1 + f x ^ 2)) x := by
    simpa only [one_div, inv_mul_eq_div] using hf.arctan
  exact ⟨fun h ↦ hd.unique h, fun h ↦ h ▸ hd⟩

theorem hasDerivAt_arctan_comp_comp {f g : ℝ → ℝ} {r s x : ℝ}
    (hf : HasDerivAt (fun t ↦ arctan (f t)) (r / (1 + x ^ 2)) x)
    (hg : HasDerivAt (fun u ↦ arctan (g u)) (s / (1 + f x ^ 2)) (f x)) :
    HasDerivAt (fun t ↦ arctan (g (f t))) ((r * s) / (1 + x ^ 2)) x := by
  have htan : HasDerivAt (fun t ↦ tan (arctan (f t)))
      ((1 / cos (arctan (f x)) ^ 2) * (r / (1 + x ^ 2))) x :=
    HasDerivAt.comp (h₂ := tan) x (hasDerivAt_tan (cos_arctan_pos (f x)).ne') hf
  rw [show (fun t ↦ tan (arctan (f t))) = f from funext fun t ↦ tan_arctan (f t),
    cos_sq_arctan] at htan
  have hf' : HasDerivAt f ((1 + f x ^ 2) * (r / (1 + x ^ 2))) x := by simpa [one_div] using htan
  simpa only [Function.comp_def, ← mul_assoc, div_mul_cancel₀ _ (by positivity : 1 + f x ^ 2 ≠ 0),
    mul_div_assoc', mul_comm s r] using HasDerivAt.comp (h₂ := fun u ↦ arctan (g u)) x hg hf'

private lemma hasDerivAt_tan_mul_arctan_add (k c : ℝ) {x : ℝ} (hcos : cos (k * arctan x + c) ≠ 0) :
    HasDerivAt (fun t ↦ arctan (tan (k * arctan t + c))) (k / (1 + x ^ 2)) x := by
  have htan : HasDerivAt (fun t ↦ tan (k * arctan t + c))
      ((1 / cos (k * arctan x + c) ^ 2) * (k * (1 / (1 + x ^ 2)))) x :=
    HasDerivAt.comp (h₂ := tan) x (hasDerivAt_tan hcos)
      (((hasDerivAt_arctan x).const_mul k).add_const c)
  have hsq : 1 + tan (k * arctan x + c) ^ 2 = 1 / cos (k * arctan x + c) ^ 2 := by
    rw [tan_eq_sin_div_cos]; field_simp [hcos]; exact cos_sq_add_sin_sq _
  convert htan.arctan using 1; rw [hsq]; field_simp [hcos]

/-- Rational values of `tan (r * π)` (`r : ℚ`) lie in `{0, 1, -1}` (by Niven's theorem). -/
theorem tan_rat_mul_pi_mem {r q : ℚ} (h : tan ((r : ℝ) * π) = (q : ℝ)) :
    q ∈ ({0, 1, -1} : Set ℚ) := by
  by_cases hcos : cos ((r : ℝ) * π) = 0
  · rw [tan_eq_sin_div_cos, hcos, div_zero] at h
    exact Set.mem_insert_iff.mpr (Or.inl (by exact_mod_cast h.symm))
  · have hcos2 : cos ((2 * r : ℚ) * π) = (((1 - q ^ 2) / (1 + q ^ 2) : ℚ) : ℝ) := by
      have hsq : 1 + (q : ℝ) ^ 2 = 1 / cos ((r : ℝ) * π) ^ 2 := by
        rw [← h, tan_eq_sin_div_cos]; field_simp [hcos]; exact cos_sq_add_sin_sq _
      have hpos : (1 : ℝ) + (q : ℝ) ^ 2 ≠ 0 := by positivity
      push_cast; rw [mul_assoc, cos_two_mul]; field_simp [hpos, hcos] at hsq ⊢; linarith
    have hniv := niven (θ := ((2 * r : ℚ) : ℝ) * π) ⟨2 * r, rfl⟩ ⟨_, hcos2⟩
    rw [hcos2] at hniv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hniv
    have hpos : (0 : ℚ) < 1 + q ^ 2 := by positivity
    have hq_of {c : ℚ} (hc : (((1 - q ^ 2) / (1 + q ^ 2) : ℚ) : ℝ) = (c : ℝ)) :
        1 - q ^ 2 = c * (1 + q ^ 2) := (div_eq_iff hpos.ne').mp (Rat.cast_injective hc)
    have hno3 (s : ℚ) (hs : s ^ 2 = 3) : False :=
      (Nat.Prime.irrational_sqrt (by decide : Nat.Prime 3)).ne_rat |s| (by
        rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, show (s : ℝ) ^ 2 = 3 by exact_mod_cast hs]
        norm_num)
    rcases hniv with h1 | h2 | h3 | h4 | h5
    · linarith [hq_of (c := -1) (by simpa using h1)]
    · exact (hno3 q (by linarith [hq_of (c := -1 / 2) (by simpa using h2)])).elim
    · rcases sq_eq_one_iff.mp (by linarith [hq_of (c := 0) (by simpa using h3)] : q ^ 2 = 1)
        with rfl | rfl <;> simp
    · exact (hno3 (3 * q) (by linarith [hq_of (c := 1 / 2) (by simpa using h4)])).elim
    · simp [sq_eq_zero_iff.mp (by linarith [hq_of (c := 1) (by simpa using h5)] : q ^ 2 = 0)]

/-- For rational `x : ℚ`, `arctan x` is a rational multiple of `π` iff `x ∈ {0, 1, -1}`. -/
theorem arctan_rat_eq_rat_mul_pi_iff {x : ℚ} :
    (∃ r : ℚ, arctan (x : ℝ) = (r : ℝ) * π) ↔ x ∈ ({0, 1, -1} : Set ℚ) := by
  refine ⟨fun ⟨r, hr⟩ ↦ tan_rat_mul_pi_mem (by rw [← hr, tan_arctan]), ?_⟩
  rintro (rfl | rfl | rfl)
  · exact ⟨0, by simp⟩
  · exact ⟨1 / 4, by push_cast; rw [arctan_one]; ring⟩
  · exact ⟨-1 / 4, by push_cast; rw [arctan_neg, arctan_one]; ring⟩

/-! ### Section 3.1: Polynomials $\mathrm{numer}_n, \mathrm{denom}_n$ and $R_j(n, x)$ -/

/-- Odd-degree integer binomial polynomial $\mathrm{numer}_n(X) \in \mathbb{Z}[X]$. -/
@[expose] noncomputable def machinNumerPoly (n : ℕ) : ℤ[X] :=
  ∑ r ∈ Finset.range ((n + 1) / 2), ((-1 : ℤ) ^ r * (n.choose (2 * r + 1) : ℤ)) • X ^ (2 * r + 1)
theorem machinNumerPoly_def (n : ℕ) : machinNumerPoly n = ∑ r ∈ Finset.range ((n + 1) / 2),
    ((-1 : ℤ) ^ r * (n.choose (2 * r + 1) : ℤ)) • X ^ (2 * r + 1) := rfl
/-- Even-degree integer binomial polynomial $\mathrm{denom}_n(X) \in \mathbb{Z}[X]$. -/
@[expose] noncomputable def machinDenomPoly (n : ℕ) : ℤ[X] :=
  ∑ r ∈ Finset.range (n / 2 + 1), ((-1 : ℤ) ^ r * (n.choose (2 * r) : ℤ)) • X ^ (2 * r)
theorem machinDenomPoly_def (n : ℕ) : machinDenomPoly n =
    ∑ r ∈ Finset.range (n / 2 + 1), ((-1 : ℤ) ^ r * (n.choose (2 * r) : ℤ)) • X ^ (2 * r) := rfl
@[simp, grind =] theorem machinNumerPoly_zero : machinNumerPoly 0 = 0 := by simp [machinNumerPoly]
@[simp, grind =] theorem machinDenomPoly_zero : machinDenomPoly 0 = 1 := by simp [machinDenomPoly]
@[simp, grind =] theorem machinNumerPoly_one : machinNumerPoly 1 = X := by simp [machinNumerPoly]
@[simp, grind =] theorem machinDenomPoly_one : machinDenomPoly 1 = 1 := by simp [machinDenomPoly]

/-- Numerator polynomial in `ℤ[X]` of $R_j(n, X)$ for `j : Fin 4`. -/
@[expose] noncomputable def machinRNumPoly (j : Fin 4) (n : ℕ) : ℤ[X] := match j with
  | ⟨0, _⟩ => machinNumerPoly n | ⟨1, _⟩ => machinDenomPoly n + machinNumerPoly n
  | ⟨2, _⟩ => -machinDenomPoly n | ⟨3, _⟩ => machinNumerPoly n - machinDenomPoly n
theorem machinRNumPoly_def (j : Fin 4) (n : ℕ) : machinRNumPoly j n = match j with
  | ⟨0, _⟩ => machinNumerPoly n | ⟨1, _⟩ => machinDenomPoly n + machinNumerPoly n
  | ⟨2, _⟩ => -machinDenomPoly n | ⟨3, _⟩ => machinNumerPoly n - machinDenomPoly n := rfl
/-- Denominator polynomial in `ℤ[X]` of $R_j(n, X)$ for `j : Fin 4`. -/
@[expose] noncomputable def machinRDenPoly (j : Fin 4) (n : ℕ) : ℤ[X] := match j with
  | ⟨0, _⟩ => machinDenomPoly n | ⟨1, _⟩ => machinDenomPoly n - machinNumerPoly n
  | ⟨2, _⟩ => machinNumerPoly n | ⟨3, _⟩ => machinNumerPoly n + machinDenomPoly n
theorem machinRDenPoly_def (j : Fin 4) (n : ℕ) : machinRDenPoly j n = match j with
  | ⟨0, _⟩ => machinDenomPoly n | ⟨1, _⟩ => machinDenomPoly n - machinNumerPoly n
  | ⟨2, _⟩ => machinNumerPoly n | ⟨3, _⟩ => machinNumerPoly n + machinDenomPoly n := rfl
@[simp, grind =] theorem machinRNumPoly_zero (n) : machinRNumPoly 0 n = machinNumerPoly n := rfl
@[simp, grind =] theorem machinRNumPoly_one (n) :
    machinRNumPoly 1 n = machinDenomPoly n + machinNumerPoly n := rfl
@[simp, grind =] theorem machinRNumPoly_two (n) : machinRNumPoly 2 n = -machinDenomPoly n := rfl
@[simp, grind =] theorem machinRNumPoly_three (n) :
    machinRNumPoly 3 n = machinNumerPoly n - machinDenomPoly n := rfl
@[simp, grind =] theorem machinRDenPoly_zero (n) : machinRDenPoly 0 n = machinDenomPoly n := rfl
@[simp, grind =] theorem machinRDenPoly_one (n) :
    machinRDenPoly 1 n = machinDenomPoly n - machinNumerPoly n := rfl
@[simp, grind =] theorem machinRDenPoly_two (n) : machinRDenPoly 2 n = machinNumerPoly n := rfl
@[simp, grind =] theorem machinRDenPoly_three (n) :
    machinRDenPoly 3 n = machinNumerPoly n + machinDenomPoly n := rfl

/-- Canonical rational function $R_j(n) \in \mathbb{Q}(X)$ associated to `(j, n)`. -/
@[expose] noncomputable def machinRatFunc (j : Fin 4) (n : ℕ) : RatFunc ℚ :=
  algebraMap ℚ[X] (RatFunc ℚ) ((machinRNumPoly j n).map (algebraMap ℤ ℚ)) /
    algebraMap ℚ[X] (RatFunc ℚ) ((machinRDenPoly j n).map (algebraMap ℤ ℚ))
theorem machinRatFunc_def (j : Fin 4) (n : ℕ) : machinRatFunc j n =
    algebraMap ℚ[X] (RatFunc ℚ) ((machinRNumPoly j n).map (algebraMap ℤ ℚ)) /
      algebraMap ℚ[X] (RatFunc ℚ) ((machinRDenPoly j n).map (algebraMap ℤ ℚ)) := rfl
/-- Rational evaluation $R_j(n, x) \in \mathbb{Q}$ for `x : ℚ`. -/
@[expose] noncomputable def machinRat (j : Fin 4) (n : ℕ) (x : ℚ) : ℚ :=
  aeval x (machinRNumPoly j n) / aeval x (machinRDenPoly j n)
theorem machinRat_def (j : Fin 4) (n : ℕ) (x : ℚ) :
    machinRat j n x = aeval x (machinRNumPoly j n) / aeval x (machinRDenPoly j n) := rfl
/-- Real evaluation $R_j(n, x) \in \mathbb{R}$ for `x : ℝ`. -/
@[expose] noncomputable def machinR (j : Fin 4) (n : ℕ) (x : ℝ) : ℝ :=
  aeval x (machinRNumPoly j n) / aeval x (machinRDenPoly j n)
theorem machinR_def (j : Fin 4) (n : ℕ) (x : ℝ) :
    machinR j n x = aeval x (machinRNumPoly j n) / aeval x (machinRDenPoly j n) := rfl

private abbrev evInt {R : Type*} [CommRing R] (x : R) (p : ℤ[X]) : R :=
  p.eval₂ (Int.castRingHom R) x
private lemma aeval_eq_evInt {R : Type*} [CommRing R] (x : R) (p : ℤ[X]) :
    aeval x p = evInt x p := by
  rw [aeval_def, show algebraMap ℤ R = Int.castRingHom R from RingHom.ext fun _ ↦ map_intCast _ _]
private lemma map_evInt {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (x : A) (p : ℤ[X]) :
    φ (evInt x p) = evInt (φ x) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [evInt, eval₂_add, hp, hq]
  | monomial k a => simp [evInt, eval₂_monomial]
private lemma aeval_rat_cast (x : ℚ) (p : ℤ[X]) : aeval (x : ℝ) p = (aeval x p : ℝ) := by
  rw [aeval_eq_evInt, aeval_eq_evInt]; exact (map_evInt (algebraMap ℚ ℝ) x p).symm
@[simp, grind =] theorem aeval_machinRDenPoly_rat (j : Fin 4) (n : ℕ) (x : ℚ) :
    aeval (x : ℝ) (machinRDenPoly j n) = (aeval x (machinRDenPoly j n) : ℝ) :=
  aeval_rat_cast x _
@[simp, grind =] theorem aeval_machinRNumPoly_rat (j : Fin 4) (n : ℕ) (x : ℚ) :
    aeval (x : ℝ) (machinRNumPoly j n) = (aeval x (machinRNumPoly j n) : ℝ) :=
  aeval_rat_cast x _
@[simp, grind =] theorem cast_machinRat (j : Fin 4) (n : ℕ) (x : ℚ) :
    (machinRat j n x : ℝ) = machinR j n (x : ℝ) := by
  simp only [machinRat, machinR, Rat.cast_div, aeval_rat_cast]

/-! ### Complex power, De Moivre trigonometric representation, and coprimality -/

private lemma sum_range_even_add_odd {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    (∑ k ∈ Finset.range (n + 1), f k) = (∑ r ∈ Finset.range (n / 2 + 1), f (2 * r)) +
      ∑ r ∈ Finset.range ((n + 1) / 2), f (2 * r + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]; rcases Nat.mod_two_eq_zero_or_one (n + 1) with hmod | hmod
    · have hs : ∑ r ∈ Finset.range ((n + 1) / 2 + 1), f (2 * r) =
          (∑ r ∈ Finset.range (n / 2 + 1), f (2 * r)) + f (n + 1) := by
        rw [show (n + 1) / 2 + 1 = (n / 2 + 1) + 1 by omega, Finset.sum_range_succ,
          show 2 * (n / 2 + 1) = n + 1 by omega]
      rw [hs, show (n + 1 + 1) / 2 = (n + 1) / 2 by omega]; ac_rfl
    · have hs : ∑ r ∈ Finset.range ((n + 1 + 1) / 2), f (2 * r + 1) =
          (∑ r ∈ Finset.range ((n + 1) / 2), f (2 * r + 1)) + f (n + 1) := by
        rw [show (n + 1 + 1) / 2 = (n + 1) / 2 + 1 by omega, Finset.sum_range_succ,
          show 2 * ((n + 1) / 2) + 1 = n + 1 by omega]
      rw [show (n + 1) / 2 + 1 = n / 2 + 1 by omega, hs, add_assoc]

private lemma pow_one_add_mul_of_sq_eq_neg_one {A : Type*} [CommRing A] {u : A} (hu : u ^ 2 = -1)
    (n : ℕ) (x : A) :
    (1 + u * x) ^ n = evInt x (machinDenomPoly n) + u * evInt x (machinNumerPoly n) := by
  have hev (r : ℕ) : u ^ (2 * r) = (-1 : A) ^ r := by rw [pow_mul, hu]
  have hod (r : ℕ) : u ^ (2 * r + 1) = u * (-1 : A) ^ r := by rw [pow_succ, hev, mul_comm]
  rw [add_comm, add_pow, sum_range_even_add_odd]
  change _ = eval₂RingHom (Int.castRingHom A) x (machinDenomPoly n) +
    u * eval₂RingHom (Int.castRingHom A) x (machinNumerPoly n)
  simp only [one_pow, mul_one, machinDenomPoly, machinNumerPoly, map_sum, zsmul_eq_mul, map_mul,
    map_pow, coe_eval₂RingHom, eval₂_X, eval₂_neg, eval₂_one, eval₂_natCast, Finset.mul_sum,
    Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun r _ ↦ by rw [mul_pow, hev]; ring)
    (Finset.sum_congr rfl fun r _ ↦ by rw [mul_pow, hod]; ring)

/-- Binomial complex-power expansion `(1 + I * z)^n = denom_n(z) + I * numer_n(z)` for `z : ℂ`. -/
theorem complex_pow_one_add_I_mul (n : ℕ) (z : ℂ) : (1 + Complex.I * z) ^ n =
    aeval z (machinDenomPoly n) + Complex.I * aeval z (machinNumerPoly n) := by
  rw [aeval_eq_evInt, aeval_eq_evInt]; exact pow_one_add_mul_of_sq_eq_neg_one Complex.I_sq n z

private def machinScale : Fin 4 → ℤ
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => -2 | ⟨3, _⟩ => -2
private lemma machinScale_ne_zero (j : Fin 4) : machinScale j ≠ 0 := by fin_cases j <;> decide

private lemma quad_pow_machin {K : Type*} [CommRing K] (j : Fin 4) (n : ℕ) (x : K) :
    (1 + (⟨0, 1⟩ : QuadraticAlgebra K (-1) 0)) ^ (j : ℕ) *
        (1 + (⟨0, 1⟩ : QuadraticAlgebra K (-1) 0) * .C x) ^ n = (machinScale j : K) •
      (⟨evInt x (machinRDenPoly j n), evInt x (machinRNumPoly j n)⟩ :
        QuadraticAlgebra K (-1) 0) := by
  have hpow := pow_one_add_mul_of_sq_eq_neg_one
    (u := (⟨0, 1⟩ : QuadraticAlgebra K (-1) 0)) (by ext <;> simp [sq]) n (.C x)
  rw [QuadraticAlgebra.C_eq_algebraMap, ← map_evInt (algebraMap K _),
    ← map_evInt (algebraMap K _), ← QuadraticAlgebra.C_eq_algebraMap] at hpow; rw [hpow]
  let d := evInt x (machinDenomPoly n); let m := evInt x (machinNumerPoly n)
  have hd : (machinDenomPoly n).eval₂ (Int.castRingHom K) x = d := rfl
  have hm : (machinNumerPoly n).eval₂ (Int.castRingHom K) x = m := rfl
  have hbase : .C d + (⟨0, 1⟩ : QuadraticAlgebra K (-1) 0) * .C m = ⟨d, m⟩ := by ext <;> simp
  rw [evInt, evInt, hd, hm, hbase]
  have hp2 : (1 + (⟨0, 1⟩ : QuadraticAlgebra K (-1) 0)) ^ 2 = ⟨0, 2⟩ :=
    QuadraticAlgebra.ext (by simp [sq])
      (by simp only [sq, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
            QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]; ring)
  have hp3 : (1 + (⟨0, 1⟩ : QuadraticAlgebra K (-1) 0)) ^ 3 = ⟨-2, 2⟩ := by
    rw [pow_succ, hp2]
    exact QuadraticAlgebra.ext
      (by simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
            QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]; ring)
      (by simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
            QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]; ring)
  rcases j with ⟨_ | _ | _ | _ | j, hj⟩
  · simp [machinScale, machinRDenPoly, machinRNumPoly, evInt, hd, hm]
  · simp only [pow_succ, pow_zero, one_mul, machinScale, machinRDenPoly, machinRNumPoly, evInt,
      eval₂_sub, eval₂_add, hd, hm]
    refine QuadraticAlgebra.ext ?_ ?_ <;>
      simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add,
        QuadraticAlgebra.im_add, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
        QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, smul_eq_mul, Int.cast_one] <;> ring
  · rw [show (⟨1 + 1, hj⟩ : Fin 4).val = 2 from rfl, hp2]
    simp only [machinScale, machinRDenPoly, machinRNumPoly, evInt, eval₂_neg, hd, hm]
    refine QuadraticAlgebra.ext ?_ ?_ <;>
      simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_smul,
        QuadraticAlgebra.im_smul, smul_eq_mul, Int.cast_neg, Int.cast_ofNat] <;> ring
  · rw [show (⟨2 + 1, hj⟩ : Fin 4).val = 3 from rfl, hp3]
    simp only [machinScale, machinRDenPoly, machinRNumPoly, evInt, eval₂_add, eval₂_sub, hd, hm]
    refine QuadraticAlgebra.ext ?_ ?_ <;>
      simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_smul,
        QuadraticAlgebra.im_smul, smul_eq_mul, Int.cast_neg, Int.cast_ofNat] <;> ring
  · omega

private lemma quad_pow_poly (n : ℕ) :
    (1 + (⟨0, 1⟩ : QuadraticAlgebra ℤ[X] (-1) 0) * .C X) ^ n =
      ⟨machinDenomPoly n, machinNumerPoly n⟩ := by
  have hid (p : ℤ[X]) : evInt X p = p := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [evInt, eval₂_add, hp, hq]
    | monomial k a => rw [evInt, eval₂_monomial]; exact C_mul_X_pow_eq_monomial
  simpa [machinScale, hid] using quad_pow_machin (K := ℤ[X]) (0 : Fin 4) n X

private lemma machinDenomPoly_succ (n : ℕ) :
    machinDenomPoly (n + 1) = machinDenomPoly n - X * machinNumerPoly n := by
  have h := quad_pow_poly (n + 1); rw [pow_succ, quad_pow_poly] at h
  simpa [sub_eq_add_neg, mul_comm] using (congrArg QuadraticAlgebra.re h).symm
private lemma machinNumerPoly_succ (n : ℕ) :
    machinNumerPoly (n + 1) = machinNumerPoly n + X * machinDenomPoly n := by
  have h := quad_pow_poly (n + 1); rw [pow_succ, quad_pow_poly] at h
  simpa [mul_comm, add_comm] using (congrArg QuadraticAlgebra.im h).symm

/-- Polynomial Pythagorean identity `denom_n(X)^2 + numer_n(X)^2 = (1 + X^2)^n` in `ℤ[X]`. -/
theorem machinDenomPoly_sq_add_machinNumerPoly_sq (n : ℕ) :
    machinDenomPoly n ^ 2 + machinNumerPoly n ^ 2 = (1 + X ^ 2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [machinDenomPoly_succ, machinNumerPoly_succ, pow_succ _ n, ← ih]; ring

/-- Projective complex-power formula: `Im / Re` of `(1 + I)^j * (1 + I * x)^n` is `R_j(n, x)`. -/
theorem complex_im_div_re_pow_eq_machinR (j : Fin 4) (n : ℕ) (x : ℝ) :
    ((1 + Complex.I) ^ (j : ℕ) * (1 + Complex.I * (x : ℂ)) ^ n).im /
        ((1 + Complex.I) ^ (j : ℕ) * (1 + Complex.I * (x : ℂ)) ^ n).re = machinR j n x := by
  have haev (p : ℤ[X]) : aeval (x : ℂ) p = (aeval x p : ℂ) := by
    rw [aeval_eq_evInt, aeval_eq_evInt]; exact (map_evInt Complex.ofRealHom x p).symm
  rw [complex_pow_one_add_I_mul, haev, haev, machinR]; have h2 : (-2 : ℝ) ≠ 0 := by norm_num
  rcases j with ⟨_ | _ | _ | _ | j, hj⟩
  · simp [machinRNumPoly, machinRDenPoly]
  · simp only [machinRNumPoly, machinRDenPoly, map_add, map_sub, pow_succ, pow_zero, one_mul,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
    congr 1 <;> ring
  · simp only [machinRNumPoly, machinRDenPoly, map_neg, pow_succ, pow_zero, one_mul,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
    symm; rw [← mul_div_mul_left _ _ h2]; congr 1 <;> ring
  · simp only [machinRNumPoly, machinRDenPoly, map_sub, map_add, pow_succ, pow_zero, one_mul,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
    symm; rw [← mul_div_mul_left _ _ h2]; congr 1 <;> ring
  · omega

private lemma cos_sin_machin (j : Fin 4) (n : ℕ) (x : ℝ) : ∃ s : ℝ, s ≠ 0 ∧
    cos ((n : ℝ) * arctan x + (j : ℕ) * π / 4) = s * aeval x (machinRDenPoly j n) ∧
    sin ((n : ℝ) * arctan x + (j : ℕ) * π / 4) = s * aeval x (machinRNumPoly j n) := by
  have hcpos : 0 < cos (arctan x) := cos_arctan_pos x
  have hsin : sin (arctan x) = cos (arctan x) * x := by
    have h := tan_arctan x; rw [tan_eq_sin_div_cos, div_eq_iff hcpos.ne'] at h; linarith
  have h0 : cos ((n : ℝ) * arctan x) = cos (arctan x) ^ n * aeval x (machinDenomPoly n) ∧
      sin ((n : ℝ) * arctan x) = cos (arctan x) ^ n * aeval x (machinNumerPoly n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show ((n + 1 : ℕ) : ℝ) * arctan x = (n : ℝ) * arctan x + arctan x by push_cast; ring,
        cos_add, sin_add, ih.1, ih.2, hsin, machinDenomPoly_succ, machinNumerPoly_succ]
      simp only [map_sub, map_add, map_mul, aeval_X, pow_succ]; exact ⟨by ring, by ring⟩
  have hcn : cos (arctan x) ^ n ≠ 0 := pow_ne_zero n hcpos.ne'
  rcases j with ⟨_ | _ | _ | _ | j, hj⟩
  · exact ⟨cos (arctan x) ^ n, hcn, by simpa using h0.1, by simpa using h0.2⟩
  · have h1 : ((0 + 1 : ℕ) : ℝ) * π / 4 = π / 4 := by push_cast; ring
    exact ⟨(√2 / 2) * cos (arctan x) ^ n, by positivity,
      by simp only [machinRDenPoly, map_sub]; rw [h1, cos_add, cos_pi_div_four, sin_pi_div_four,
           h0.1, h0.2]; ring,
      by simp only [machinRNumPoly, map_add]; rw [h1, sin_add, cos_pi_div_four, sin_pi_div_four,
           h0.1, h0.2]; ring⟩
  · have h2 : ((1 + 1 : ℕ) : ℝ) * π / 4 = π / 2 := by push_cast; ring
    exact ⟨-cos (arctan x) ^ n, neg_ne_zero.mpr hcn,
      by simp only [machinRDenPoly]; rw [h2, cos_add_pi_div_two, h0.2]; ring,
      by simp only [machinRNumPoly, map_neg]; rw [h2, sin_add_pi_div_two, h0.1]; ring⟩
  · have h3 : ((2 + 1 : ℕ) : ℝ) * π / 4 = π - π / 4 := by push_cast; ring
    have h3c : cos (((2 + 1 : ℕ) : ℝ) * π / 4) = -(√2 / 2) := by
      rw [h3, cos_pi_sub, cos_pi_div_four]
    have h3s : sin (((2 + 1 : ℕ) : ℝ) * π / 4) = √2 / 2 := by rw [h3, sin_pi_sub, sin_pi_div_four]
    exact ⟨-(√2 / 2) * cos (arctan x) ^ n, mul_ne_zero (by norm_num) hcn,
      by simp only [machinRDenPoly, map_add]; rw [cos_add, h3c, h3s, h0.1, h0.2]; ring,
      by simp only [machinRNumPoly, map_sub]; rw [sin_add, h3c, h3s, h0.1, h0.2]; ring⟩
  · omega

theorem aeval_machinRDenPoly_ne_zero_or_num_ne_zero (j : Fin 4) (n : ℕ) (x : ℝ) :
    aeval x (machinRDenPoly j n) ≠ 0 ∨ aeval x (machinRNumPoly j n) ≠ 0 := by
  by_contra! h; obtain ⟨s, _, hc, hs⟩ := cos_sin_machin j n x
  have h1 := cos_sq_add_sin_sq ((n : ℝ) * arctan x + (j : ℕ) * π / 4)
  rw [hc, hs, h.1, h.2] at h1; norm_num at h1
theorem aeval_machinRDenPoly_eq_zero_iff_cos_eq_zero (j : Fin 4) (n : ℕ) (x : ℝ) :
    aeval x (machinRDenPoly j n) = 0 ↔ cos ((n : ℝ) * arctan x + (j : ℕ) * π / 4) = 0 := by
  obtain ⟨s, hs, hc, _⟩ := cos_sin_machin j n x; rw [hc, mul_eq_zero, or_iff_right hs]
/-- Trigonometric identity for $R_j(n, x)$ away from denominator zeros. -/
theorem machinR_eq_tan {j : Fin 4} {n : ℕ} {x : ℝ} (hx : aeval x (machinRDenPoly j n) ≠ 0) :
    cos ((n : ℝ) * arctan x + (j : ℕ) * π / 4) ≠ 0 ∧
      machinR j n x = tan ((n : ℝ) * arctan x + (j : ℕ) * π / 4) := by
  obtain ⟨s, hs, hc, hsn⟩ := cos_sin_machin j n x
  exact ⟨by rw [hc]; exact mul_ne_zero hs hx,
    by rw [tan_eq_sin_div_cos, hsn, hc, mul_div_mul_left _ _ hs, machinR]⟩

/-- The numerator and denominator polynomials of $R_j(n, X)$ are coprime in `ℚ[X]`. -/
theorem isCoprime_machinRNumPoly_machinRDenPoly (j : Fin 4) (n : ℕ) :
    IsCoprime ((machinRNumPoly j n).map (algebraMap ℤ ℚ))
      ((machinRDenPoly j n).map (algebraMap ℤ ℚ)) := by
  set D : ℚ[X] := (machinDenomPoly n).map (algebraMap ℤ ℚ)
  set N : ℚ[X] := (machinNumerPoly n).map (algebraMap ℤ ℚ)
  have hDN : IsCoprime N D := by
    rcases n with _ | k
    · simpa [N, D] using isCoprime_zero_left.mpr isUnit_one
    · have hmod (m : ℕ) : ∃ U V : ℤ[X], machinDenomPoly (m + 1) = (1 + X ^ 2) * U + 2 ^ m ∧
          machinNumerPoly (m + 1) = (1 + X ^ 2) * V + 2 ^ m * X := by
        induction m with
        | zero => exact ⟨0, 0, by simp, by simp⟩
        | succ m ih =>
          obtain ⟨U, V, hU, hV⟩ := ih
          exact ⟨U - X * V - 2 ^ m, V + X * U,
            by rw [machinDenomPoly_succ, hU, hV]; ring, by rw [machinNumerPoly_succ, hU, hV]; ring⟩
      obtain ⟨U, _, hU, _⟩ := hmod k; have hUQ := congrArg (Polynomial.map (algebraMap ℤ ℚ)) hU
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one,
        Polynomial.map_X, Polynomial.map_ofNat] at hUQ
      change D = (1 + X ^ 2) * U.map (algebraMap ℤ ℚ) + 2 ^ k at hUQ
      have hc2k : C ((2⁻¹ : ℚ) ^ k) * (2 : ℚ[X]) ^ k = 1 := by
        rw [← C_ofNat, ← C_pow, ← C_mul, ← mul_pow]; norm_num
      have hcop1 : IsCoprime D (1 + X ^ 2) :=
        ⟨C ((2⁻¹ : ℚ) ^ k), -C ((2⁻¹ : ℚ) ^ k) * U.map (algebraMap ℤ ℚ),
          by rw [hUQ]; linear_combination hc2k⟩
      obtain ⟨a, b, hab⟩ := hcop1.pow_right (n := k + 1)
      have hsq := congrArg (Polynomial.map (algebraMap ℤ ℚ))
        (machinDenomPoly_sq_add_machinNumerPoly_sq (k + 1))
      simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_X]
        at hsq
      change D ^ 2 + N ^ 2 = (1 + X ^ 2) ^ (k + 1) at hsq
      exact ⟨b * N, a + b * D, by linear_combination hab + b * hsq⟩
  obtain ⟨a, b, hab⟩ := hDN
  have hc2 : C (2⁻¹ : ℚ) * 2 = 1 := by rw [← C_ofNat, ← C_mul]; norm_num
  fin_cases j
  · exact ⟨a, b, hab⟩
  · change IsCoprime ((machinDenomPoly n + machinNumerPoly n).map _)
      ((machinDenomPoly n - machinNumerPoly n).map _); rw [Polynomial.map_add, Polynomial.map_sub]
    exact ⟨C (2⁻¹ : ℚ) * (b + a), C (2⁻¹ : ℚ) * (b - a),
      by change _ * (D + N) + _ * (D - N) = 1; linear_combination (a * N + b * D) * hc2 + hab⟩
  · change IsCoprime ((-machinDenomPoly n).map _) N
    rw [Polynomial.map_neg]; exact ⟨-b, a, by linear_combination hab⟩
  · change IsCoprime ((machinNumerPoly n - machinDenomPoly n).map _)
      ((machinNumerPoly n + machinDenomPoly n).map _); rw [Polynomial.map_sub, Polynomial.map_add]
    exact ⟨C (2⁻¹ : ℚ) * (a - b), C (2⁻¹ : ℚ) * (a + b),
      by change _ * (N - D) + _ * (N + D) = 1; linear_combination (a * N + b * D) * hc2 + hab⟩

private lemma eval_div_of_isCoprime {L : Type} [Field L] (φ : ℚ →+* L) (a : L) {p q : ℚ[X]}
    (hcop : IsCoprime p q) : RatFunc.eval φ a (algebraMap ℚ[X] (RatFunc ℚ) p /
      algebraMap ℚ[X] (RatFunc ℚ) q) = p.eval₂ φ a / q.eval₂ φ a := by
  by_cases hq : q = 0
  · subst hq; simp
  · rw [RatFunc.eval, RatFunc.num_div_eq_of_isCoprime hcop hq,
      RatFunc.denom_div_eq_of_isCoprime hcop hq, eval₂_mul, eval₂_mul, eval₂_C]
    exact mul_div_mul_left _ _ (map_ne_zero_of_mem_nonZeroDivisors φ φ.injective
      (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero (leadingCoeff_ne_zero.mpr hq))))

@[simp, grind =] theorem eval_machinRatFunc_rat (j : Fin 4) (n : ℕ) (x : ℚ) :
    RatFunc.eval (RingHom.id ℚ) x (machinRatFunc j n) = machinRat j n x := by
  rw [machinRatFunc,
    eval_div_of_isCoprime (RingHom.id ℚ) x (isCoprime_machinRNumPoly_machinRDenPoly j n)]
  simp [machinRat, eval₂_map, aeval_def]
@[simp, grind =] theorem eval_machinRatFunc_real (j : Fin 4) (n : ℕ) (x : ℝ) :
    RatFunc.eval (algebraMap ℚ ℝ) x (machinRatFunc j n) = machinR j n x := by
  rw [machinRatFunc,
    eval_div_of_isCoprime (algebraMap ℚ ℝ) x (isCoprime_machinRNumPoly_machinRDenPoly j n),
    eval₂_map, eval₂_map,
    show (algebraMap ℚ ℝ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℝ from RingHom.ext fun _ ↦ rfl]; rfl

theorem aeval_machinRDenPoly_eq_zero_mem {j : Fin 4} {n : ℕ} (hn : 1 ≤ n) {x : ℚ}
    (hx : aeval x (machinRDenPoly j n) = 0) : x ∈ ({0, 1, -1} : Set ℚ) := by
  have hxR : aeval (x : ℝ) (machinRDenPoly j n) = 0 := by simp [hx]
  obtain ⟨k, hk⟩ := cos_eq_zero_iff.mp ((aeval_machinRDenPoly_eq_zero_iff_cos_eq_zero j n x).mp hxR)
  refine arctan_rat_eq_rat_mul_pi_iff.mp
    ⟨(2 * (2 * (k : ℚ) + 1) - ((j : ℕ) : ℚ)) / (4 * (n : ℚ)), ?_⟩
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); push_cast; field_simp [hne]; linarith

theorem machinRat_eq_zero_mem {j : Fin 4} {n : ℕ} (hn : 1 ≤ n) {x : ℚ}
    (hx : machinRat j n x = 0) : x ∈ ({0, 1, -1} : Set ℚ) := by
  by_cases hden : aeval x (machinRDenPoly j n) = 0
  · exact aeval_machinRDenPoly_eq_zero_mem hn hden
  · obtain ⟨hcos, htan⟩ := machinR_eq_tan (j := j) (n := n) (x := (x : ℝ)) (by simp [hden])
    have h0 : tan ((n : ℝ) * arctan (x : ℝ) + (j : ℕ) * π / 4) = 0 := by
      rw [← htan, ← cast_machinRat, hx, Rat.cast_zero]
    rw [tan_eq_sin_div_cos, div_eq_zero_iff] at h0
    obtain ⟨k, hk⟩ := sin_eq_zero_iff.mp (h0.resolve_right hcos)
    refine arctan_rat_eq_rat_mul_pi_iff.mp ⟨(4 * (k : ℚ) - ((j : ℕ) : ℚ)) / (4 * (n : ℚ)), ?_⟩
    have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); push_cast; field_simp [hne]; linarith

private lemma machinRDenPoly_ne_zero {j : Fin 4} {n : ℕ} (hj : j = 2 → 1 ≤ n) :
    machinRDenPoly j n ≠ 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · fin_cases j
    · exact fun h ↦ absurd (congrArg (aeval (0 : ℚ)) h) (by simp)
    · exact fun h ↦ absurd (congrArg (aeval (0 : ℚ)) h) (by simp)
    · exact absurd (hj rfl) (by omega)
    · exact fun h ↦ absurd (congrArg (aeval (0 : ℚ)) h) (by simp)
  · exact fun h0 ↦ by
      have hm := aeval_machinRDenPoly_eq_zero_mem (j := j) hn (x := (1 / 2 : ℚ)) (by rw [h0]; simp)
      norm_num at hm

/-! ### Low-degree closed forms and `R_1(3, x)` counterexample -/

private lemma machinRNumPoly_succ (j : Fin 4) (n : ℕ) :
    machinRNumPoly j (n + 1) = machinRNumPoly j n + X * machinRDenPoly j n := by
  fin_cases j <;> simp only [machinRNumPoly, machinRDenPoly, machinDenomPoly_succ,
    machinNumerPoly_succ] <;> ring
private lemma machinRDenPoly_succ (j : Fin 4) (n : ℕ) :
    machinRDenPoly j (n + 1) = machinRDenPoly j n - X * machinRNumPoly j n := by
  fin_cases j <;> simp only [machinRNumPoly, machinRDenPoly, machinDenomPoly_succ,
    machinNumerPoly_succ] <;> ring

private lemma aeval_denom_numer_small {R : Type*} [CommRing R] (x : R) :
    aeval x (machinDenomPoly 2) = 1 - x ^ 2 ∧ aeval x (machinNumerPoly 2) = 2 * x ∧
    aeval x (machinDenomPoly 3) = 1 - 3 * x ^ 2 ∧ aeval x (machinNumerPoly 3) = 3 * x - x ^ 3 ∧
    aeval x (machinDenomPoly 4) = 1 - 6 * x ^ 2 + x ^ 4 ∧
    aeval x (machinNumerPoly 4) = 4 * x - 4 * x ^ 3 ∧
    aeval x (machinDenomPoly 5) = 1 - 10 * x ^ 2 + 5 * x ^ 4 ∧
    aeval x (machinNumerPoly 5) = 5 * x - 10 * x ^ 3 + x ^ 5 := by
  simp only [machinDenomPoly_succ, machinNumerPoly_succ, machinDenomPoly_zero,
    machinNumerPoly_zero, map_sub, map_add, map_mul, map_one, map_zero, aeval_X]
  exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

private lemma machinR_zero_of {n : ℕ} {x d m p q s : ℝ} (hs : s ≠ 0)
    (hd : aeval x (machinDenomPoly n) = d) (hm : aeval x (machinNumerPoly n) = m)
    (hp : s * m = p) (hq : s * d = q) : machinR 0 n x = p / q := by
  rw [machinR, machinRNumPoly_zero, machinRDenPoly_zero, ← mul_div_mul_left _ _ hs, hm, hd, hp, hq]
private lemma machinR_one_of {n : ℕ} {x d m p q s : ℝ} (hs : s ≠ 0)
    (hd : aeval x (machinDenomPoly n) = d) (hm : aeval x (machinNumerPoly n) = m)
    (hp : s * (d + m) = p) (hq : s * (d - m) = q) : machinR 1 n x = p / q := by
  rw [machinR, machinRNumPoly_one, machinRDenPoly_one, map_add, map_sub,
    ← mul_div_mul_left _ _ hs, hm, hd, hp, hq]

theorem machinR_zero_zero (x : ℝ) : machinR 0 0 x = 0 := by simp [machinR]
theorem machinR_zero_one (x : ℝ) : machinR 0 1 x = x := by simp [machinR]
theorem machinR_zero_two (x : ℝ) : machinR 0 2 x = -2 * x / (x ^ 2 - 1) :=
  let ⟨hd, hm, _⟩ := aeval_denom_numer_small x
  machinR_zero_of (s := -1) (by norm_num) hd hm (by ring) (by ring)
theorem machinR_zero_three (x : ℝ) : machinR 0 3 x = (x ^ 3 - 3 * x) / (3 * x ^ 2 - 1) :=
  let ⟨_, _, hd, hm, _⟩ := aeval_denom_numer_small x
  machinR_zero_of (s := -1) (by norm_num) hd hm (by ring) (by ring)
theorem machinR_zero_four (x : ℝ) :
    machinR 0 4 x = (-4 * x ^ 3 + 4 * x) / (x ^ 4 - 6 * x ^ 2 + 1) :=
  let ⟨_, _, _, _, hd, hm, _⟩ := aeval_denom_numer_small x
  machinR_zero_of (s := 1) one_ne_zero hd hm (by ring) (by ring)
theorem machinR_zero_five (x : ℝ) :
    machinR 0 5 x = (x ^ 5 - 10 * x ^ 3 + 5 * x) / (5 * x ^ 4 - 10 * x ^ 2 + 1) :=
  let ⟨_, _, _, _, _, _, hd, hm⟩ := aeval_denom_numer_small x
  machinR_zero_of (s := 1) one_ne_zero hd hm (by ring) (by ring)
theorem machinR_one_zero (x : ℝ) : machinR 1 0 x = 1 := by simp [machinR]
theorem machinR_one_one (x : ℝ) : machinR 1 1 x = (-x - 1) / (x - 1) :=
  machinR_one_of (d := 1) (m := x) (s := -1) (by norm_num) (by simp) (by simp) (by ring) (by ring)
theorem machinR_one_two (x : ℝ) : machinR 1 2 x = (x ^ 2 - 2 * x - 1) / (x ^ 2 + 2 * x - 1) :=
  let ⟨hd, hm, _⟩ := aeval_denom_numer_small x
  machinR_one_of (s := -1) (by norm_num) hd hm (by ring) (by ring)
/-- Repaired closed form $R_1(3, x) = (-x^3 - 3x^2 + 3x + 1) / (x^3 - 3x^2 - 3x + 1)$. -/
theorem machinR_one_three (x : ℝ) :
    machinR 1 3 x = (-x ^ 3 - 3 * x ^ 2 + 3 * x + 1) / (x ^ 3 - 3 * x ^ 2 - 3 * x + 1) :=
  let ⟨_, _, hd, hm, _⟩ := aeval_denom_numer_small x
  machinR_one_of (s := 1) one_ne_zero hd hm (by ring) (by ring)
theorem machinR_one_four (x : ℝ) : machinR 1 4 x =
    (x ^ 4 - 4 * x ^ 3 - 6 * x ^ 2 + 4 * x + 1) / (x ^ 4 + 4 * x ^ 3 - 6 * x ^ 2 - 4 * x + 1) :=
  let ⟨_, _, _, _, hd, hm, _⟩ := aeval_denom_numer_small x
  machinR_one_of (s := 1) one_ne_zero hd hm (by ring) (by ring)
theorem machinR_one_five (x : ℝ) : machinR 1 5 x =
    (-x ^ 5 - 5 * x ^ 4 + 10 * x ^ 3 + 10 * x ^ 2 - 5 * x - 1) /
      (x ^ 5 - 5 * x ^ 4 - 10 * x ^ 3 + 10 * x ^ 2 + 5 * x - 1) :=
  let ⟨_, _, _, _, _, _, hd, hm⟩ := aeval_denom_numer_small x
  machinR_one_of (s := -1) (by norm_num) hd hm (by ring) (by ring)

/-- Counterexample at `x = 2` for the printed denominator of $R_1(3, x)$ in `arXiv:2302.00154v2`. -/
theorem machinRat_one_three_at_two_ne_printed :
    aeval (2 : ℚ) (machinRDenPoly 1 3) = -9 ∧
      ((2 : ℚ) ^ 3 - 3 * 2 ^ 2 + 3 * 2 + 1 : ℚ) = 3 ∧ machinRat 1 3 2 = 13 / 9 ∧
      (-(2 : ℚ) ^ 3 - 3 * 2 ^ 2 + 3 * 2 + 1) / ((2 : ℚ) ^ 3 - 3 * 2 ^ 2 + 3 * 2 + 1) = -13 / 3 ∧
      machinRat 1 3 2 ≠
        (-(2 : ℚ) ^ 3 - 3 * 2 ^ 2 + 3 * 2 + 1) / ((2 : ℚ) ^ 3 - 3 * 2 ^ 2 + 3 * 2 + 1) := by
  obtain ⟨-, -, hd, hn, -⟩ := aeval_denom_numer_small (2 : ℚ)
  simp only [machinRat, machinRNumPoly_one, machinRDenPoly_one, map_add, map_sub, hd, hn]; norm_num

/-! ### Section 3.2: Recurrence, symmetries, composition, dyadic iteration, and derivative -/

theorem machinR_succ {j : Fin 4} {n : ℕ} {x : ℝ} (hx : aeval x (machinRDenPoly j n) ≠ 0) :
    machinR j (n + 1) x = (machinR j n x + x) / (1 - x * machinR j n x) := by
  rw [machinR, machinR, machinRNumPoly_succ, machinRDenPoly_succ]
  simp only [map_add, map_sub, map_mul, aeval_X]
  set N := aeval x (machinRNumPoly j n); set D := aeval x (machinRDenPoly j n)
  rw [div_add' N x D hx, show 1 - x * (N / D) = (D - x * N) / D by field_simp [hx],
    div_div_div_cancel_right₀ hx]

theorem machinRatFunc_succ {j : Fin 4} {n : ℕ} (hj : j = 2 → 1 ≤ n) : machinRatFunc j (n + 1) =
    (machinRatFunc j n + RatFunc.X) / (1 - RatFunc.X * machinRatFunc j n) := by
  have hden_ne : algebraMap ℚ[X] (RatFunc ℚ) ((machinRDenPoly j n).map (algebraMap ℤ ℚ)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero
      (mt (Polynomial.map_eq_zero_iff Int.cast_injective).mp (machinRDenPoly_ne_zero hj))
  rw [machinRatFunc, machinRatFunc, machinRNumPoly_succ, machinRDenPoly_succ, Polynomial.map_add,
    Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_X, map_add,
    map_sub, map_mul, map_mul, RatFunc.algebraMap_X]
  set N := algebraMap ℚ[X] (RatFunc ℚ) ((machinRNumPoly j n).map (algebraMap ℤ ℚ))
  set D := algebraMap ℚ[X] (RatFunc ℚ) ((machinRDenPoly j n).map (algebraMap ℤ ℚ))
  rw [div_add' N RatFunc.X D hden_ne,
    show 1 - RatFunc.X * (N / D) = (D - RatFunc.X * N) / D by field_simp [hden_ne],
    div_div_div_cancel_right₀ hden_ne]

theorem machinR_two_eq_neg_one_div (n : ℕ) (x : ℝ) : machinR 2 n x = -1 / machinR 0 n x := by
  simp only [machinR, machinRNumPoly_two, machinRDenPoly_two, machinRNumPoly_zero,
    machinRDenPoly_zero, map_neg, neg_div, one_div_div]
theorem machinR_three_eq_neg_one_div (n : ℕ) (x : ℝ) : machinR 3 n x = -1 / machinR 1 n x := by
  simp only [machinR, machinRNumPoly_three, machinRDenPoly_three, machinRNumPoly_one,
    machinRDenPoly_one, map_sub, map_add]
  rw [neg_div, one_div_div, add_comm (aeval x (machinNumerPoly n)),
    ← neg_sub (aeval x (machinDenomPoly n)), neg_div]

private lemma aeval_machin_neg (n : ℕ) (x : ℝ) :
    aeval (-x) (machinDenomPoly n) = aeval x (machinDenomPoly n) ∧
      aeval (-x) (machinNumerPoly n) = -aeval x (machinNumerPoly n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [machinDenomPoly_succ, machinNumerPoly_succ, map_sub, map_add, map_mul, aeval_X,
      ih.1, ih.2]; exact ⟨by ring, by ring⟩
theorem machinR_zero_neg (n : ℕ) (x : ℝ) : machinR 0 n (-x) = -machinR 0 n x := by
  obtain ⟨hd, hn⟩ := aeval_machin_neg n x; simp [machinR, hd, hn, neg_div]
theorem machinR_one_neg (n : ℕ) (x : ℝ) : machinR 1 n (-x) = 1 / machinR 1 n x := by
  obtain ⟨hd, hn⟩ := aeval_machin_neg n x
  simp only [machinR, machinRNumPoly_one, machinRDenPoly_one, map_add, map_sub, hd, hn, one_div_div]
  ring_nf

private lemma aeval_machin_one_div_quad (m : ℕ) {x : ℝ} (hx : x ≠ 0) :
    (.C (x ^ m) : QuadraticAlgebra ℝ (-1) 0) *
        ⟨aeval (1 / x) (machinDenomPoly m), aeval (1 / x) (machinNumerPoly m)⟩ =
      (⟨0, 1⟩ : QuadraticAlgebra ℝ (-1) 0) ^ m *
        ⟨aeval x (machinDenomPoly m), -aeval x (machinNumerPoly m)⟩ := by
  set ω : QuadraticAlgebra ℝ (-1) 0 := ⟨0, 1⟩
  have h1 := quad_pow_machin (0 : Fin 4) m (1 / x); have h2 := quad_pow_machin (0 : Fin 4) m (-x)
  simp only [Fin.val_zero, pow_zero, one_mul, machinScale, Int.cast_one, one_smul,
    machinRDenPoly_zero, machinRNumPoly_zero, ← aeval_eq_evInt] at h1 h2
  rw [(aeval_machin_neg m x).1, (aeval_machin_neg m x).2] at h2
  rw [← h1, ← h2, QuadraticAlgebra.C_pow, ← mul_pow, ← mul_pow]
  congr 1; exact QuadraticAlgebra.ext (by simp [ω]) (by simp [ω, mul_inv_cancel₀ hx])

private lemma aeval_machin_one_div_even (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    x ^ (2 * n) * aeval (1 / x) (machinDenomPoly (2 * n)) =
        (-1 : ℝ) ^ n * aeval x (machinDenomPoly (2 * n)) ∧
      x ^ (2 * n) * aeval (1 / x) (machinNumerPoly (2 * n)) =
        -((-1 : ℝ) ^ n * aeval x (machinNumerPoly (2 * n))) := by
  have h := aeval_machin_one_div_quad (2 * n) hx
  have hω : (⟨0, 1⟩ : QuadraticAlgebra ℝ (-1) 0) ^ (2 * n) = .C ((-1 : ℝ) ^ n) := by
    rw [pow_mul, show (⟨0, 1⟩ : QuadraticAlgebra ℝ (-1) 0) ^ 2 = .C (-1) by ext <;> simp [sq],
      QuadraticAlgebra.C_pow]
  rw [hω, QuadraticAlgebra.C_mul_eq_smul, QuadraticAlgebra.C_mul_eq_smul] at h
  exact ⟨by simpa [mul_neg] using congrArg QuadraticAlgebra.re h,
    by simpa [mul_neg] using congrArg QuadraticAlgebra.im h⟩

private lemma aeval_machin_one_div_odd (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    x ^ (2 * n + 1) * aeval (1 / x) (machinDenomPoly (2 * n + 1)) =
        (-1 : ℝ) ^ n * aeval x (machinNumerPoly (2 * n + 1)) ∧
      x ^ (2 * n + 1) * aeval (1 / x) (machinNumerPoly (2 * n + 1)) =
        (-1 : ℝ) ^ n * aeval x (machinDenomPoly (2 * n + 1)) := by
  have h := aeval_machin_one_div_quad (2 * n + 1) hx
  have hω : (⟨0, 1⟩ : QuadraticAlgebra ℝ (-1) 0) ^ (2 * n + 1) = .C ((-1 : ℝ) ^ n) * ⟨0, 1⟩ := by
    rw [pow_succ, pow_mul, show (⟨0, 1⟩ : QuadraticAlgebra ℝ (-1) 0) ^ 2 = .C (-1) by
      ext <;> simp [sq], QuadraticAlgebra.C_pow]
  rw [hω, mul_assoc, QuadraticAlgebra.C_mul_eq_smul, QuadraticAlgebra.C_mul_eq_smul] at h
  exact ⟨by simpa using congrArg QuadraticAlgebra.re h,
    by simpa using congrArg QuadraticAlgebra.im h⟩

private lemma div_eq_of_scale {c a b p q : ℝ} (hc : c ≠ 0) (n : ℕ)
    (h1 : c * a = (-1 : ℝ) ^ n * p) (h2 : c * b = (-1 : ℝ) ^ n * q) : a / b = p / q := by
  rw [← mul_div_mul_left a b hc, h1, h2,
    mul_div_mul_left _ _ (pow_ne_zero n (by norm_num : (-1 : ℝ) ≠ 0))]

theorem machinR_zero_two_mul_one_div (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    machinR 0 (2 * n) (1 / x) = -machinR 0 (2 * n) x := by
  obtain ⟨hd, hn⟩ := aeval_machin_one_div_even n hx
  simp only [machinR, machinRNumPoly_zero, machinRDenPoly_zero, ← neg_div]
  exact div_eq_of_scale (pow_ne_zero (2 * n) hx) n (by linarith) hd
theorem machinR_zero_two_mul_add_one_one_div (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    machinR 0 (2 * n + 1) (1 / x) = 1 / machinR 0 (2 * n + 1) x := by
  obtain ⟨hd, hn⟩ := aeval_machin_one_div_odd n hx
  simp only [machinR, machinRNumPoly_zero, machinRDenPoly_zero, one_div_div]
  exact div_eq_of_scale (pow_ne_zero (2 * n + 1) hx) n hn hd
theorem machinR_one_two_mul_one_div (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    machinR 1 (2 * n) (1 / x) = 1 / machinR 1 (2 * n) x := by
  obtain ⟨hd, hn⟩ := aeval_machin_one_div_even n hx
  simp only [machinR, machinRNumPoly_one, machinRDenPoly_one, map_add, map_sub, one_div_div]
  exact div_eq_of_scale (pow_ne_zero (2 * n) hx) n (by linear_combination hd + hn)
    (by linear_combination hd - hn)
theorem machinR_one_two_mul_add_one_one_div (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    machinR 1 (2 * n + 1) (1 / x) = -machinR 1 (2 * n + 1) x := by
  obtain ⟨hd, hn⟩ := aeval_machin_one_div_odd n hx
  simp only [machinR, machinRNumPoly_one, machinRDenPoly_one, map_add, map_sub, ← div_neg]
  exact div_eq_of_scale (pow_ne_zero (2 * n + 1) hx) n (by linear_combination hd + hn)
    (by linear_combination hd - hn)

private lemma evInt_machin_comp_scale {K : Type*} [Field K] [CharZero K] (j : Fin 4) (n : ℕ)
    {i : Fin 4} {m : ℕ} {t : K} (ht : evInt t (machinRDenPoly i m) ≠ 0) :
    let y := evInt t (machinRNumPoly i m) / evInt t (machinRDenPoly i m)
    let r : Fin 4 := ⟨(i.val * n + j.val) % 4, by omega⟩
    ∃ c₁ c₂ : K, c₁ ≠ 0 ∧ c₂ ≠ 0 ∧
      c₁ * evInt y (machinRDenPoly j n) = c₂ * evInt t (machinRDenPoly r (n * m)) ∧
      c₁ * evInt y (machinRNumPoly j n) = c₂ * evInt t (machinRNumPoly r (n * m)) := by
  intro y r; set D₁ := evInt t (machinRDenPoly i m); set N₁ := evInt t (machinRNumPoly i m)
  set q := (i.val * n + j.val) / 4; set ω : QuadraticAlgebra K (-1) 0 := ⟨0, 1⟩
  have hpow4 : (1 + ω) ^ 4 = .C (-4 : K) := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, show (1 + ω) ^ 2 = ⟨0, 2⟩ from
      QuadraticAlgebra.ext (by simp [ω, sq])
        (by simp only [ω, sq, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add,
              QuadraticAlgebra.im_add, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]; ring)]
    exact QuadraticAlgebra.ext
      (by simp only [sq, QuadraticAlgebra.re_mul]; change _ = (-4 : K); norm_num) (by simp [sq])
  have hmod4 : (1 + ω) ^ (i.val * n + j.val) = .C ((-4 : K) ^ q) * (1 + ω) ^ (r : ℕ) := by
    conv_lhs => rw [← Nat.div_add_mod (i.val * n + j.val) 4]
    rw [pow_add, pow_mul, hpow4, QuadraticAlgebra.C_pow]
  have hsi : (machinScale i : K) ≠ 0 := Int.cast_ne_zero.mpr (machinScale_ne_zero i)
  have hsj : (machinScale j : K) ≠ 0 := Int.cast_ne_zero.mpr (machinScale_ne_zero j)
  have hsr : (machinScale r : K) ≠ 0 := Int.cast_ne_zero.mpr (machinScale_ne_zero r)
  have hyD : D₁ * y = N₁ := mul_div_cancel₀ N₁ ht
  have hstep : .C D₁ * (1 + ω * .C y) =
      .C ((machinScale i : K)⁻¹) * ((1 + ω) ^ (i : ℕ) * (1 + ω * .C t) ^ m) := by
    rw [show .C D₁ * (1 + ω * .C y) = (⟨D₁, N₁⟩ : QuadraticAlgebra K (-1) 0) from
        QuadraticAlgebra.ext (by simp [ω]) (by simp [ω, hyD]),
      quad_pow_machin i m t, QuadraticAlgebra.C_mul_eq_smul, smul_smul, inv_mul_cancel₀ hsi,
      one_smul]
  have htot := congrArg ((1 + ω) ^ (j : ℕ) * · ^ n) hstep
  simp only [mul_pow, ← QuadraticAlgebra.C_pow] at htot
  rw [show (1 + ω) ^ (j : ℕ) * (.C (D₁ ^ n) * (1 + ω * .C y) ^ n) =
        .C (D₁ ^ n) * ((1 + ω) ^ (j : ℕ) * (1 + ω * .C y) ^ n) by ring,
      show (1 + ω) ^ (j : ℕ) * (.C ((machinScale i : K)⁻¹ ^ n) *
          (((1 + ω) ^ (i : ℕ)) ^ n * ((1 + ω * .C t) ^ m) ^ n)) = .C ((machinScale i : K)⁻¹ ^ n) *
        ((1 + ω) ^ (i.val * n + j.val) * (1 + ω * .C t) ^ (n * m)) by
        rw [← pow_mul, ← pow_mul (1 + ω * .C t), mul_comm m n]; ring,
      hmod4, show .C ((machinScale i : K)⁻¹ ^ n) *
          ((.C ((-4 : K) ^ q) * (1 + ω) ^ (r : ℕ)) * (1 + ω * .C t) ^ (n * m)) =
        .C ((machinScale i : K)⁻¹ ^ n * (-4 : K) ^ q) *
          ((1 + ω) ^ (r : ℕ) * (1 + ω * .C t) ^ (n * m)) by rw [QuadraticAlgebra.C_mul]; ring,
      quad_pow_machin j n y, quad_pow_machin r (n * m) t, QuadraticAlgebra.C_mul_eq_smul,
      QuadraticAlgebra.C_mul_eq_smul, smul_smul, smul_smul] at htot
  exact ⟨D₁ ^ n * (machinScale j : K),
    (machinScale i : K)⁻¹ ^ n * (-4 : K) ^ q * (machinScale r : K),
    mul_ne_zero (pow_ne_zero n ht) hsj,
    mul_ne_zero (mul_ne_zero (pow_ne_zero n (inv_ne_zero hsi)) (pow_ne_zero _ (by norm_num))) hsr,
    congrArg QuadraticAlgebra.re htot, congrArg QuadraticAlgebra.im htot⟩

theorem machinR_comp {j i : Fin 4} {n m : ℕ} {x : ℝ} (him : aeval x (machinRDenPoly i m) ≠ 0)
    (hjn : aeval (machinR i m x) (machinRDenPoly j n) ≠ 0) :
    aeval x (machinRDenPoly ⟨(i.val * n + j.val) % 4, by omega⟩ (n * m)) ≠ 0 ∧
      machinR j n (machinR i m x) = machinR ⟨(i.val * n + j.val) % 4, by omega⟩ (n * m) x := by
  rw [aeval_eq_evInt] at him hjn ⊢
  obtain ⟨c₁, c₂, hc₁, hc₂, hden, hnum⟩ := evInt_machin_comp_scale j n him
  have hy : evInt x (machinRNumPoly i m) / evInt x (machinRDenPoly i m) = machinR i m x := by
    rw [← aeval_eq_evInt, ← aeval_eq_evInt, ← machinR]
  rw [hy] at hden hnum; refine ⟨fun h0 ↦ mul_ne_zero hc₁ hjn (by rw [hden, h0, mul_zero]), ?_⟩
  rw [machinR, aeval_eq_evInt, aeval_eq_evInt, ← mul_div_mul_left _ _ hc₁, hnum, hden,
    mul_div_mul_left _ _ hc₂, ← aeval_eq_evInt, ← aeval_eq_evInt, ← machinR]

/-- General composition law in `RatFunc ℚ`: substituting `machinRatFunc i m` into
`machinRatFunc j n` yields `machinRatFunc ⟨(i * n + j) % 4, _⟩ (n * m)`. -/
theorem machinRatFunc_comp {j i : Fin 4} {n m : ℕ} (hi : i = 2 → 1 ≤ m)
    (_hr : n * m = 0 → (i.val * n + j.val) % 4 ≠ 2) :
    RatFunc.eval RatFunc.C (machinRatFunc i m) (machinRatFunc j n) =
      machinRatFunc ⟨(i.val * n + j.val) % 4, by omega⟩ (n * m) := by
  have hevX (p : ℤ[X]) : evInt (RatFunc.X : RatFunc ℚ) p =
      algebraMap ℚ[X] (RatFunc ℚ) (p.map (algebraMap ℤ ℚ)) := by
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq => simp [evInt, eval₂_add, ihp, ihq]
    | monomial k a => simp [evInt, Polynomial.map_monomial, ← RatFunc.algebraMap_X]
  have hD : evInt (RatFunc.X : RatFunc ℚ) (machinRDenPoly i m) ≠ 0 := by
    rw [hevX]; exact RatFunc.algebraMap_ne_zero
      (mt (Polynomial.map_eq_zero_iff Int.cast_injective).mp (machinRDenPoly_ne_zero hi))
  obtain ⟨c₁, c₂, hc₁, hc₂, hden, hnum⟩ := evInt_machin_comp_scale j n hD
  have hy : evInt (RatFunc.X : RatFunc ℚ) (machinRNumPoly i m) /
      evInt (RatFunc.X : RatFunc ℚ) (machinRDenPoly i m) = machinRatFunc i m := by
    rw [hevX, hevX, ← machinRatFunc]
  rw [hy, hevX] at hden hnum
  have hc : RatFunc.C.comp (algebraMap ℤ ℚ) = Int.castRingHom (RatFunc ℚ) :=
    RingHom.ext fun _ ↦ map_intCast _ _
  rw [machinRatFunc_def j n, eval_div_of_isCoprime RatFunc.C (machinRatFunc i m)
      (isCoprime_machinRNumPoly_machinRDenPoly j n), eval₂_map, eval₂_map, hc, ← evInt, ← evInt,
    ← mul_div_mul_left _ _ hc₁, hnum, hden, mul_div_mul_left _ _ hc₂, ← machinRatFunc]

theorem machinR_two_pow {j : Fin 4} {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (h0 : ∀ k < m - 1, aeval ((machinR 0 2)^[k] x) (machinRDenPoly 0 2) ≠ 0)
    (hj : aeval ((machinR 0 2)^[m - 1] x) (machinRDenPoly j 2) ≠ 0) :
    aeval x (machinRDenPoly j (2 ^ m)) ≠ 0 ∧
      machinR j (2 ^ m) x = machinR j 2 ((machinR 0 2)^[m - 1] x) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm; clear hm
  simp only [Nat.add_sub_cancel] at h0 hj ⊢
  induction d generalizing x with
  | zero => exact ⟨hj, rfl⟩
  | succ d ih =>
    have hx0 : aeval x (machinRDenPoly 0 2) ≠ 0 := by simpa using h0 0 (Nat.succ_pos d)
    obtain ⟨hden_ih, heq_ih⟩ := ih (x := machinR 0 2 x)
      (fun k hk ↦ by rw [← Function.iterate_succ_apply]; exact h0 (k + 1) (Nat.succ_lt_succ hk))
      (by rwa [← Function.iterate_succ_apply])
    obtain ⟨hden_tot, hcomp⟩ := machinR_comp hx0 hden_ih
    rw [show 2 ^ (d + 1) * 2 = 2 ^ (d + 1 + 1) by ring,
      show (⟨((0 : Fin 4).val * 2 ^ (d + 1) + j.val) % 4, by omega⟩ : Fin 4) = j by
        ext; simp [Nat.mod_eq_of_lt j.isLt]] at hden_tot hcomp
    exact ⟨hden_tot, by rw [← hcomp, heq_ih, Function.iterate_succ_apply]⟩

private lemma continuous_aeval_int (p : ℤ[X]) : Continuous (fun t : ℝ ↦ aeval t p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [show (fun t : ℝ ↦ aeval t (p + q)) = fun t ↦ aeval t p + aeval t q from
      funext fun _ ↦ map_add _ _ _]
    exact hp.add hq
  | monomial k a =>
    rw [show (fun t : ℝ ↦ aeval t (monomial k a)) = fun t ↦ (a : ℝ) * t ^ k from
      funext fun t ↦ by simp]
    exact continuous_const.mul (continuous_pow k)

/-- Derivative law `(d / dx) arctan (R_j(n, x)) = n / (1 + x^2)` away from poles of $R_j(n, x)$. -/
theorem hasDerivAt_arctan_machinR {j : Fin 4} {n : ℕ} {x : ℝ}
    (hx : aeval x (machinRDenPoly j n) ≠ 0) :
    HasDerivAt (fun t ↦ arctan (machinR j n t)) ((n : ℝ) / (1 + x ^ 2)) x :=
  (hasDerivAt_tan_mul_arctan_add (n : ℝ) ((j : ℕ) * π / 4)
    (machinR_eq_tan hx).1).congr_of_eventuallyEq
      (((continuous_aeval_int _).continuousAt.eventually_ne hx).mono fun _ ht ↦
        congrArg arctan (machinR_eq_tan ht).2)

/-! ### Section 3.3: Main rational-multiple-of-`π` theorem, reflection, and Figure 1 -/

private lemma exists_int_arctan_tan {α : ℝ} (hcos : cos α ≠ 0) :
    ∃ m : ℤ, arctan (tan α) = α - (m : ℝ) * π := by
  let m : ℤ := ⌊(α + π / 2) / π⌋
  have hle : (m : ℝ) * π ≤ α + π / 2 := (le_div_iff₀ pi_pos).mp (Int.floor_le _)
  have hlt : α + π / 2 < ((m : ℝ) + 1) * π := (div_lt_iff₀ pi_pos).mp (Int.lt_floor_add_one _)
  have hne : α - (m : ℝ) * π ≠ -(π / 2) := fun heq ↦ hcos <| by
    have hc : cos (α - (m : ℝ) * π) = 0 := by rw [heq, cos_neg, cos_pi_div_two]
    rw [cos_sub_int_mul_pi] at hc
    exact (mul_eq_zero.mp hc).resolve_left (zpow_ne_zero m (by norm_num))
  exact ⟨m, by rw [← tan_sub_int_mul_pi α m,
    arctan_tan (lt_of_le_of_ne (by linarith) hne.symm) (by linarith)]⟩

/-- Weighted arctangent linear combination
$F(x) = \sum_k (r_k / n_k) \arctan(R_{j_k}(n_k, x))$. -/
@[expose] noncomputable def machinLinearComb {N : ℕ} (r : Fin N → ℤ) (n : Fin N → ℕ)
    (j : Fin N → Fin 4) (x : ℝ) : ℝ :=
  ∑ k : Fin N, ((r k : ℝ) / (n k : ℝ)) * arctan (machinR (j k) (n k) x)
theorem machinLinearComb_def {N : ℕ} (r : Fin N → ℤ) (n : Fin N → ℕ) (j : Fin N → Fin 4)
    (x : ℝ) : machinLinearComb r n j x =
      ∑ k : Fin N, ((r k : ℝ) / (n k : ℝ)) * arctan (machinR (j k) (n k) x) := rfl

theorem hasDerivAt_machinLinearComb {N : ℕ} {r : Fin N → ℤ} (hr : ∑ k, r k = 0)
    {n : Fin N → ℕ} (hn : ∀ k, 1 ≤ n k) {j : Fin N → Fin 4} {x : ℝ}
    (hx : ∀ k, aeval x (machinRDenPoly (j k) (n k)) ≠ 0) :
    HasDerivAt (machinLinearComb r n j) 0 x := by
  unfold machinLinearComb
  convert HasDerivAt.fun_sum (fun k (_ : k ∈ Finset.univ) ↦
    (hasDerivAt_arctan_machinR (hx k)).const_mul ((r k : ℝ) / (n k : ℝ))) using 1
  have hsum : (∑ k : Fin N, ((r k : ℝ) / (n k : ℝ)) * ((n k : ℝ) / (1 + x ^ 2))) =
      ((∑ k : Fin N, r k : ℤ) : ℝ) * (1 + x ^ 2)⁻¹ := by
    push_cast; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hnk : (n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hn k; omega); field_simp [hnk]
  rw [hsum, hr, Int.cast_zero, zero_mul]

theorem machinLinearComb_eq_on_Ioo {N : ℕ} {r : Fin N → ℤ} (hr : ∑ k, r k = 0)
    {n : Fin N → ℕ} (hn : ∀ k, 1 ≤ n k) {j : Fin N → Fin 4} {a b : ℝ}
    (hden : ∀ t ∈ Set.Ioo a b, ∀ k, aeval t (machinRDenPoly (j k) (n k)) ≠ 0)
    {x y : ℝ} (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b) :
    machinLinearComb r n j x = machinLinearComb r n j y :=
  isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht ↦ (hasDerivAt_machinLinearComb hr hn
      (hden t ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hasDerivAt_machinLinearComb hr hn (hden t ht)).deriv) hx hy

/-- Zero-sum Machin-formula machine (Theorem 2): for `∑ k, r k = 0`, `1 ≤ n k`, and
`x : ℚ` avoiding denominator zeros, `∑ k, (r k / n k) * arctan (R_{j k}(n k, x)) ∈ ℚ * π`. -/
theorem machin_machine_rat_mul_pi {N : ℕ} (r : Fin N → ℤ) (hr : ∑ k, r k = 0) (n : Fin N → ℕ)
    (hn : ∀ k, 1 ≤ n k) (j : Fin N → Fin 4) (x : ℚ)
    (hx : ∀ k, aeval x (machinRDenPoly (j k) (n k)) ≠ 0) :
    ∃ q : ℚ, ∑ k : Fin N, ((r k : ℝ) / (n k : ℝ)) * arctan (machinRat (j k) (n k) x : ℝ) =
      (q : ℝ) * π := by
  have hterm (k : Fin N) : ∃ m : ℤ, arctan (machinR (j k) (n k) (x : ℝ)) =
      (n k : ℝ) * arctan (x : ℝ) + ((j k : ℕ) : ℝ) * π / 4 - (m : ℝ) * π := by
    obtain ⟨hc, ht⟩ := machinR_eq_tan (j := j k) (n := n k) (x := (x : ℝ)) (by simp [hx k])
    obtain ⟨m, hm⟩ := exists_int_arctan_tan hc; exact ⟨m, ht ▸ hm⟩
  choose m hm using hterm
  refine ⟨∑ k : Fin N, (r k : ℚ) * (((j k : ℕ) : ℚ) - 4 * (m k : ℚ)) / (4 * (n k : ℚ)), ?_⟩
  simp only [cast_machinRat, hm]
  have hsplit : (∑ k : Fin N, ((r k : ℝ) / (n k : ℝ)) *
        ((n k : ℝ) * arctan (x : ℝ) + ((j k : ℕ) : ℝ) * π / 4 - (m k : ℝ) * π)) =
      (∑ k : Fin N, (r k : ℝ)) * arctan (x : ℝ) +
        (∑ k : Fin N, (r k : ℝ) * (((j k : ℕ) : ℝ) - 4 * (m k : ℝ)) / (4 * (n k : ℝ))) * π := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hnk : (n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hn k; omega)
    field_simp [hnk]; ring
  rw [hsplit, show (∑ k : Fin N, (r k : ℝ)) = ((∑ k : Fin N, r k : ℤ) : ℝ) by push_cast; rfl,
    hr, Int.cast_zero, zero_mul, zero_add]; push_cast; rfl

/-- Involution `j ↦ (j + 2) mod 4` (`0 ↔ 2`, `1 ↔ 3`) exchanging $R_j$ with $-1 / R_j$. -/
@[expose] def machinFlip (j : Fin 4) : Fin 4 := ⟨(j.val + 2) % 4, by omega⟩
theorem machinFlip_def (j : Fin 4) : machinFlip j = ⟨(j.val + 2) % 4, by omega⟩ := rfl
@[simp, grind =] theorem machinFlip_machinFlip (j : Fin 4) : machinFlip (machinFlip j) = j := by
  fin_cases j <;> rfl
theorem machinR_machinFlip (j : Fin 4) (n : ℕ) (x : ℝ) :
    machinR (machinFlip j) n x = -1 / machinR j n x := by
  fin_cases j
  · exact machinR_two_eq_neg_one_div n x
  · exact machinR_three_eq_neg_one_div n x
  · change machinR 0 n x = -1 / machinR 2 n x
    rw [machinR_two_eq_neg_one_div, neg_div, neg_div, div_neg, neg_neg, one_div_one_div]
  · change machinR 1 n x = -1 / machinR 3 n x
    rw [machinR_three_eq_neg_one_div, neg_div, neg_div, div_neg, neg_neg, one_div_one_div]
theorem abs_machinRat_machinFlip_lt_one {j : Fin 4} {n : ℕ} {x : ℚ}
    (h : 1 < |machinRat j n x|) : |machinRat (machinFlip j) n x| < 1 := by
  have hR : (1 : ℝ) < |(machinRat j n x : ℝ)| := by exact_mod_cast h
  rw [← Rat.cast_lt (K := ℝ), Rat.cast_abs, Rat.cast_one, cast_machinRat, machinR_machinFlip,
    neg_div, abs_neg, abs_div, abs_one, ← cast_machinRat]
  exact (div_lt_one (zero_lt_one.trans hR)).mpr hR
theorem arctan_machinR_machinFlip {j : Fin 4} {n : ℕ} {x : ℝ} (h : machinR j n x ≠ 0) :
    arctan (machinR (machinFlip j) n x) =
      arctan (machinR j n x) - Real.sign (machinR j n x) * (π / 2) := by
  rw [machinR_machinFlip, neg_div, arctan_neg, arctan_one_div_eq_sign_mul_pi_div_two_sub h]; ring

theorem abrate_barbero_cerruti_murru_rat_mul_pi {n : ℕ} (hn : 1 ≤ n) {x : ℚ} (hx0 : x ≠ 0)
    (hden : aeval x (machinRDenPoly 3 n) ≠ 0) :
    ∃ q : ℚ, (n : ℝ) * arctan (1 / (x : ℝ)) + arctan (machinRat 3 n x : ℝ) = (q : ℝ) * π := by
  obtain ⟨q, hq⟩ := machin_machine_rat_mul_pi ![-↑n, ↑n] (by simp [Fin.sum_univ_two]) ![1, n]
    (fun k ↦ by fin_cases k <;> simp [hn]) ![2, 3] x
    (fun k ↦ by fin_cases k; exacts [by simpa using hx0, hden])
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at hq
  rw [show (machinRat 2 1 x : ℝ) = -1 / (x : ℝ) by
      rw [cast_machinRat, machinR_two_eq_neg_one_div, machinR_zero_one],
    neg_div, arctan_neg] at hq
  have hnk : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact ⟨q, by push_cast at hq; field_simp [hnk] at hq; linarith⟩

theorem figure_one_eq_zero_on_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-2 : ℝ) (-1 / 2)) :
    4 * arctan (machinR 3 3 x) - 3 * arctan (machinR 0 4 x) = 0 := by
  have hden : ∀ t ∈ Set.Ioo (-2 : ℝ) (-1 / 2), ∀ k : Fin 2,
      aeval t (machinRDenPoly (![3, 0] k) (![3, 4] k)) ≠ 0 := by
    intro t ⟨ht1, ht2⟩ k; obtain ⟨-, -, h3d, h3n, h4d, -⟩ := aeval_denom_numer_small t; fin_cases k
    · change aeval t (machinRDenPoly 3 3) ≠ 0
      rw [machinRDenPoly_three, map_add, h3n, h3d,
        show 3 * t - t ^ 3 + (1 - 3 * t ^ 2) = -(t + 1) ^ 3 + 6 * (t + 1) - 4 by ring]
      rcases le_or_gt (t + 1) 0 with hle | hgt
      · linarith [show -((t + 1) ^ 3) < 1 by nlinarith [show (t + 1) ^ 2 < 1 by nlinarith]]
      · linarith [show 0 < (t + 1) ^ 3 by positivity]
    · change aeval t (machinRDenPoly 0 4) ≠ 0; rw [machinRDenPoly_zero, h4d]
      nlinarith [show (1 / 4 : ℝ) < t ^ 2 by nlinarith, show t ^ 2 < 4 by nlinarith]
  have hc := machinLinearComb_eq_on_Ioo (r := ![12, -12]) (by simp [Fin.sum_univ_two])
    (n := ![3, 4]) (fun k ↦ by fin_cases k <;> decide) (j := ![3, 0]) hden hx
    (y := -1) ⟨by norm_num, by norm_num⟩
  simp only [machinLinearComb, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hc
  rw [show machinR 3 3 (-1) = 0 by rw [machinR_three_eq_neg_one_div, machinR_one_three]; norm_num,
    show machinR 0 4 (-1) = 0 by rw [machinR_zero_four]; norm_num, arctan_zero] at hc
  push_cast at hc; linarith

/-! ### Section 3.4: Classical, two-power parametric, and `eq:GI` examples in $R_j$ notation -/

theorem machin_example_machin :
    4 * arctan (machinRat 0 1 (1 / 5) : ℝ) - arctan (machinRat 3 4 (1 / 5) : ℝ) = π / 4 := by
  rw [show machinRat 0 1 (1 / 5) = 1 / 5 by simp [machinRat], show (machinRat 3 4 (1 / 5) : ℝ) =
    1 / 239 by rw [cast_machinRat, machinR_three_eq_neg_one_div, machinR_one_four]; norm_num]
  push_cast; exact machin_two_term_formula
theorem machin_example_hermann :
    2 * arctan (machinRat 0 1 (1 / 2) : ℝ) - arctan (machinRat 3 2 (1 / 2) : ℝ) = π / 4 := by
  rw [show machinRat 0 1 (1 / 2) = 1 / 2 by simp [machinRat], show (machinRat 3 2 (1 / 2) : ℝ) =
    1 / 7 by rw [cast_machinRat, machinR_three_eq_neg_one_div, machinR_one_two]; norm_num]
  push_cast; exact hermann_two_term_formula
theorem machin_example_hutton :
    2 * arctan (machinRat 0 1 (1 / 3) : ℝ) - arctan (machinRat 3 2 (1 / 3) : ℝ) = π / 4 := by
  rw [show machinRat 0 1 (1 / 3) = 1 / 3 by simp [machinRat], show (machinRat 3 2 (1 / 3) : ℝ) =
    -(1 / 7) by rw [cast_machinRat, machinR_three_eq_neg_one_div, machinR_one_two]; norm_num,
    arctan_neg]; push_cast; linarith [hutton_two_term_formula]

private lemma arctan_sub_arctan_machinR_three_one {x : ℝ} (hx : -1 < x) :
    arctan x - arctan (machinR 3 1 x) = π / 4 := by
  have hpos : 0 < x + 1 := by linarith
  rw [show machinR 3 1 x = (x - 1) / (x + 1) by simp [machinR]]
  have hadd := arctan_add (x := (x - 1) / (x + 1)) (y := 1)
    (by rw [mul_one, div_lt_one hpos]; linarith)
  rw [arctan_one, show ((x - 1) / (x + 1) + 1) / (1 - (x - 1) / (x + 1) * 1) = x by
    field_simp [hpos.ne']; ring] at hadd; linarith
theorem machin_example_two_pow_add_one (a : ℕ) :
    arctan (machinRat 0 1 (1 / (2 ^ (a + 1) + 1)) : ℝ) -
      arctan (machinRat 3 1 (1 / (2 ^ (a + 1) + 1)) : ℝ) = π / 4 := by
  rw [cast_machinRat, cast_machinRat, machinR_zero_one]
  exact arctan_sub_arctan_machinR_three_one
    (by linarith [show (0 : ℝ) ≤ ((1 / (2 ^ (a + 1) + 1) : ℚ) : ℝ) by positivity])
theorem machin_example_two_pow_sub_one {a : ℕ} (ha : 1 ≤ a) :
    arctan (machinRat 0 1 (1 / (2 ^ (a + 1) - 1)) : ℝ) -
      arctan (machinRat 3 1 (1 / (2 ^ (a + 1) - 1)) : ℝ) = π / 4 := by
  rw [cast_machinRat, cast_machinRat, machinR_zero_one]
  have h2 : (2 : ℚ) ≤ (2 : ℚ) ^ (a + 1) := by exact_mod_cast Nat.le_self_pow (by omega) 2
  have hpos : (0 : ℝ) < ((1 / (2 ^ (a + 1) - 1) : ℚ) : ℝ) := by
    exact_mod_cast one_div_pos.mpr (by linarith : (0 : ℚ) < 2 ^ (a + 1) - 1)
  exact arctan_sub_arctan_machinR_three_one (by linarith)

/-- Section 3.4 two-term identity `5 * arctan (1 / 7) + 2 * arctan (3 / 79) = π / 4`, together
with its $R_j$ derivation `5 * arctan (R_1(2, 3)) - 2 * arctan (R_0(5, 3)) = π / 4`. -/
theorem machin_example_gi :
    machinRat 1 2 3 = 1 / 7 ∧ machinRat 0 5 3 = -3 / 79 ∧
      5 * arctan (machinRat 1 2 3 : ℝ) - 2 * arctan (machinRat 0 5 3 : ℝ) = π / 4 ∧
      5 * arctan (1 / 7 : ℝ) + 2 * arctan (3 / 79 : ℝ) = π / 4 := by
  have hr1 : machinRat 1 2 3 = 1 / 7 := by
    rw [← Rat.cast_inj (α := ℝ), cast_machinRat, machinR_one_two]; norm_num
  have hr0 : machinRat 0 5 3 = -3 / 79 := by
    rw [← Rat.cast_inj (α := ℝ), cast_machinRat, machinR_zero_five]; norm_num
  have h27 : 2 * arctan (1 / 7 : ℝ) = arctan (7 / 24 : ℝ) := by
    rw [two_mul_arctan (by norm_num) (by norm_num)]; congr 1; norm_num
  have h47 : 4 * arctan (1 / 7 : ℝ) = arctan (336 / 527 : ℝ) := by
    rw [show (4 : ℝ) * arctan (1 / 7) = 2 * (2 * arctan (1 / 7)) by ring, h27,
      two_mul_arctan (by norm_num) (by norm_num)]; congr 1; norm_num
  have h57 : 5 * arctan (1 / 7 : ℝ) = arctan (2879 / 3353 : ℝ) := by
    rw [show (5 : ℝ) * arctan (1 / 7) = 4 * arctan (1 / 7) + arctan (1 / 7) by ring, h47,
      arctan_add (by norm_num)]; congr 1; norm_num
  have h279 : 2 * arctan (3 / 79 : ℝ) = arctan (474 / 6232 : ℝ) := by
    rw [two_mul_arctan (by norm_num) (by norm_num)]; congr 1; norm_num
  have hgi : 5 * arctan (1 / 7 : ℝ) + 2 * arctan (3 / 79 : ℝ) = π / 4 := by
    rw [h57, h279, arctan_add (by norm_num),
      show ((2879 / 3353 : ℝ) + 474 / 6232) / (1 - (2879 / 3353) * (474 / 6232)) = 1 by norm_num,
      arctan_one]
  refine ⟨hr1, hr0, ?_, hgi⟩
  rw [hr1, hr0]; push_cast; rw [show (-3 : ℝ) / 79 = -(3 / 79) by ring, arctan_neg]; linarith
theorem isRationalMachinFormula_gi : IsRationalMachinFormula ![5, 2] ![1, 3] ![7, 79] := by
  refine ⟨fun k ↦ by fin_cases k <;> norm_num, ?_⟩
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast; exact machin_example_gi.2.2.2

end Papers.arxiv_2302_00154
