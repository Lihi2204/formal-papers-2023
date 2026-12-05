module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Laneve, "Quantum Signal Processing,
   Phase Extraction, and Proportional Sampling", arXiv:2303.11077,
   https://arxiv.org/abs/2303.11077. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Quantum Signal Processing, Phase Extraction, and Proportional Sampling

This module defines the shared mathematical objects for our Lean 4 formalization of
Lorenzo Laneve, *Quantum Signal Processing, Phase Extraction, and Proportional Sampling*
(`arXiv:2303.11077`), covering:

- Fourier partial sums and associated complex Laurent polynomials on the unit circle `Circle`
  (Section 2, `main.tex:200-312`), together with Laurent coefficient helper lemmas
  `coeff_C_mul_T_eq`, `laurentCoeff_add`, and `laurentCoeff_sub`;
- Block encodings, Hermitian phase exponentials, and the Phase Extraction problem
  (Problem 1, `main.tex:200-205`);
- Proportional sampling instances, target distributions, and classical adaptive query models
  (Problem 4, `main.tex:326-336`, and Section 3.4, `main.tex:423-441`);
- The Haah algebra `H` and Low algebra `L` of `2 × 2` matrix Laurent polynomials over the
  Pauli basis `{I, iX, iY, iZ}` (Appendix A, `main.tex:584-628`).
-/

public section

namespace Papers.arxiv_2303_11077

open scoped Real Matrix
open LaurentPolynomial

/-! ## Section 1: Fourier Series and Laurent Polynomials on the Unit Circle -/

/-- The `k`-th complex Fourier coefficient of a `2π`-periodic function `φ : ℝ → ℝ` on `(-π, π]`,
defined via Mathlib's `fourierCoeffOn` over `(-π, π]`. -/
noncomputable def realFourierCoeff (φ : ℝ → ℝ) (k : ℤ) : ℂ :=
  fourierCoeffOn (by linarith [Real.pi_pos] : -Real.pi < Real.pi) (fun x ↦ (φ x : ℂ)) k

/-- The symmetric `d`-th Fourier partial sum `S_d(φ)(x) = ∑_{k=-d}^d c_k e^{ikx}`. -/
noncomputable def fourierPartialSum (φ : ℝ → ℝ) (d : ℕ) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
    realFourierCoeff φ k * Complex.exp ((k : ℂ) * Complex.I * (x : ℂ))

/-- The complex Laurent polynomial `P_d(z) = ∑_{k=-d}^d c_k z^k` associated to the `d`-th
Fourier partial sum of `φ : ℝ → ℝ`. -/
noncomputable def fourierLaurentPoly (φ : ℝ → ℝ) (d : ℕ) : LaurentPolynomial ℂ :=
  ∑ k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), C (realFourierCoeff φ k) * T k

/-- Evaluation of a complex Laurent polynomial `P : ℂ[T;T⁻¹]` at a point `z : Circle` (`U(1)`),
using `TauCeti.laurentEval`. -/
noncomputable def laurentEvalCircle (P : LaurentPolynomial ℂ) (z : Circle) : ℂ :=
  TauCeti.laurentEval (R := ℂ) (Circle.toUnits z) P

/-- Evaluation of a real-coefficient Laurent polynomial `P : ℝ[T;T⁻¹]` at `z : Circle` as a
complex number. -/
noncomputable def realLaurentEvalCircle (P : LaurentPolynomial ℝ) (z : Circle) : ℂ :=
  LaurentPolynomial.eval₂ (Complex.ofRealHom) (Circle.toUnits z) P

/-- The symmetric Laurent degree `max { |k| : P.coeff k ≠ 0 }` (with degree `0` for `P = 0`). -/
noncomputable def laurentDegree {R : Type*} [Semiring R] (P : LaurentPolynomial R) : ℕ :=
  P.coeff.support.sup Int.natAbs

/-- A Laurent polynomial is even if all nonzero coefficients lie at even exponents. -/
@[expose] def IsEvenLaurent {R : Type*} [Semiring R] (P : LaurentPolynomial R) : Prop :=
  ∀ k : ℤ, P.coeff k ≠ 0 → Even k

/-- A Laurent polynomial is odd if all nonzero coefficients lie at odd exponents. -/
@[expose] def IsOddLaurent {R : Type*} [Semiring R] (P : LaurentPolynomial R) : Prop :=
  ∀ k : ℤ, P.coeff k ≠ 0 → Odd k

/-- A Laurent polynomial has definite parity if it is either even or odd. -/
@[expose] def HasDefiniteParity {R : Type*} [Semiring R] (P : LaurentPolynomial R) : Prop :=
  IsEvenLaurent P ∨ IsOddLaurent P

/-- A Laurent polynomial `P` is reciprocal if `P(w⁻¹) = P(w)`, i.e., `invert P = P`. -/
@[expose] def IsReciprocal {R : Type*} [CommSemiring R] (P : LaurentPolynomial R) : Prop :=
  LaurentPolynomial.invert P = P

/-- A complex Laurent polynomial `P` is real-valued on `U(1)` if `P(w).im = 0` for all
`w : Circle`. -/
@[expose] def IsRealValuedOnCircle (P : LaurentPolynomial ℂ) : Prop :=
  ∀ w : Circle, (laurentEvalCircle P w).im = 0

/-- A complex Laurent polynomial has real coefficients if every coefficient has zero imaginary
part. -/
@[expose] def HasRealCoeffs (P : LaurentPolynomial ℂ) : Prop :=
  ∀ k : ℤ, (P.coeff k).im = 0

/-- The even-exponent part of a complex Laurent polynomial: `(P(w) + P(-w)) / 2`. -/
noncomputable def evenLaurentPart (P : LaurentPolynomial ℂ) : LaurentPolynomial ℂ :=
  ∑ k ∈ P.coeff.support, if Even k then C (P.coeff k) * T k else 0

/-- The odd-exponent part of a complex Laurent polynomial: `(P(w) - P(-w)) / 2`. -/
noncomputable def oddLaurentPart (P : LaurentPolynomial ℂ) : LaurentPolynomial ℂ :=
  ∑ k ∈ P.coeff.support, if Odd k then C (P.coeff k) * T k else 0

/-- The `π`-periodic (even-Laurent) component `φ₀(x) = (φ(x) + φ(x + π)) / 2` of `φ : ℝ → ℝ`
(`main.tex:285-302`). -/
noncomputable def evenPhasePart (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (φ x + φ (x + Real.pi)) / 2

/-- The `π`-antiperiodic (odd-Laurent) component `φ₁(x) = (φ(x) - φ(x + π)) / 2` of `φ : ℝ → ℝ`
(`main.tex:285-302`). -/
noncomputable def oddPhasePart (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (φ x - φ (x + Real.pi)) / 2

/-- Embedding `ℝ[T;T⁻¹] →ₐ[ℝ] ℂ[T;T⁻¹]` by casting coefficients from `ℝ` to `ℂ`. -/
noncomputable def mapRealToComplexLaurent : LaurentPolynomial ℝ →+* LaurentPolynomial ℂ :=
  AddMonoidAlgebra.mapRingHom ℤ Complex.ofRealHom

@[simp]
theorem laurentEvalCircle_zero (z : Circle) : laurentEvalCircle 0 z = 0 := by
  simp [laurentEvalCircle]

@[simp]
theorem laurentEvalCircle_one (z : Circle) : laurentEvalCircle 1 z = 1 := by
  simp [laurentEvalCircle]

@[simp]
theorem laurentEvalCircle_add (P Q : LaurentPolynomial ℂ) (z : Circle) :
    laurentEvalCircle (P + Q) z = laurentEvalCircle P z + laurentEvalCircle Q z := by
  simp [laurentEvalCircle]

@[simp]
theorem laurentEvalCircle_sub (P Q : LaurentPolynomial ℂ) (z : Circle) :
    laurentEvalCircle (P - Q) z = laurentEvalCircle P z - laurentEvalCircle Q z := by
  simp [laurentEvalCircle]

@[simp]
theorem laurentEvalCircle_mul (P Q : LaurentPolynomial ℂ) (z : Circle) :
    laurentEvalCircle (P * Q) z = laurentEvalCircle P z * laurentEvalCircle Q z := by
  simp [laurentEvalCircle]

@[simp]
theorem laurentEvalCircle_C (c : ℂ) (z : Circle) : laurentEvalCircle (C c) z = c := by
  simp [laurentEvalCircle, AlgHom.apply_laurentPolynomial_C]

@[simp]
theorem laurentEvalCircle_T (k : ℤ) (z : Circle) :
    laurentEvalCircle (T k) z = (z : ℂ) ^ k := by
  simp [laurentEvalCircle, TauCeti.laurentEval_T]

@[simp]
theorem laurentEvalCircle_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentPolynomial ℂ)
    (z : Circle) :
    laurentEvalCircle (∑ i ∈ s, f i) z = ∑ i ∈ s, laurentEvalCircle (f i) z := by
  simp [laurentEvalCircle]

@[simp]
theorem laurentEvalCircle_smul (c : ℂ) (P : LaurentPolynomial ℂ) (z : Circle) :
    laurentEvalCircle (c • P) z = c * laurentEvalCircle P z := by
  simp [laurentEvalCircle]

theorem laurentEvalCircle_invert (P : LaurentPolynomial ℂ) (z : Circle) :
    laurentEvalCircle (LaurentPolynomial.invert P) z = laurentEvalCircle P z⁻¹ := by
  induction P using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | C_mul_T n a =>
    simp only [map_mul, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T,
      laurentEvalCircle_mul, laurentEvalCircle_C, laurentEvalCircle_T, Circle.coe_inv,
      zpow_neg, inv_zpow]

@[simp]
theorem mapRealToComplexLaurent_C (a : ℝ) :
    mapRealToComplexLaurent (C a) = C (a : ℂ) := by
  change AddMonoidAlgebra.mapRingHom ℤ Complex.ofRealHom (AddMonoidAlgebra.single 0 a) =
    AddMonoidAlgebra.single 0 (a : ℂ)
  rw [AddMonoidAlgebra.mapRingHom_single]
  rfl

@[simp]
theorem mapRealToComplexLaurent_T (n : ℤ) :
    mapRealToComplexLaurent (T n) = T n := by
  change AddMonoidAlgebra.mapRingHom ℤ Complex.ofRealHom (AddMonoidAlgebra.single n (1 : ℝ)) =
    AddMonoidAlgebra.single n (1 : ℂ)
  rw [AddMonoidAlgebra.mapRingHom_single]
  simp

theorem laurentEvalCircle_mapReal (P : LaurentPolynomial ℝ) (z : Circle) :
    laurentEvalCircle (mapRealToComplexLaurent P) z = realLaurentEvalCircle P z := by
  induction P using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, realLaurentEvalCircle, hp, hq]
  | C_mul_T n a =>
    simp [realLaurentEvalCircle, LaurentPolynomial.eval₂_C_mul_T]

theorem laurentEvalCircle_fourierLaurentPoly_exp (φ : ℝ → ℝ) (d : ℕ) (x : ℝ) :
    laurentEvalCircle (fourierLaurentPoly φ d) (Circle.exp x) = fourierPartialSum φ d x := by
  simp only [fourierLaurentPoly, fourierPartialSum, laurentEvalCircle_sum, laurentEvalCircle_mul,
    laurentEvalCircle_C, laurentEvalCircle_T]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Circle.coe_zpow, ← Circle.exp_intCast_mul, Circle.coe_exp]
  congr 2
  push_cast
  ring

theorem coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → LaurentPolynomial R) (k : ℤ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, ih]

theorem coeff_C_mul_T_eq {R : Type*} [Semiring R] (a : R) (j k : ℤ) :
    (C a * T j : LaurentPolynomial R).coeff k = if j = k then a else 0 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem laurentCoeff_add {R : Type*} [Semiring R] (p q : LaurentPolynomial R) (k : ℤ) :
    (p + q).coeff k = p.coeff k + q.coeff k := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

theorem laurentCoeff_neg {R : Type*} [Ring R] (p : LaurentPolynomial R) (k : ℤ) :
    (-p).coeff k = -p.coeff k := by
  have h := laurentCoeff_add p (-p) k
  rw [add_neg_cancel] at h
  have h0 : (0 : LaurentPolynomial R).coeff k = 0 := by simp
  rw [h0] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem laurentCoeff_sub {R : Type*} [Ring R] (p q : LaurentPolynomial R) (k : ℤ) :
    (p - q).coeff k = p.coeff k - q.coeff k := by
  rw [sub_eq_add_neg, laurentCoeff_add, laurentCoeff_neg, sub_eq_add_neg]

theorem laurentCoeff_C {R : Type*} [Semiring R] (a : R) (k : ℤ) :
    (C a : LaurentPolynomial R).coeff k = if k = 0 then a else 0 := by
  have h := coeff_C_mul_T_eq a 0 k
  rw [T_zero, mul_one] at h
  rw [h]; simp [eq_comm]

theorem laurentCoeff_C_mul {R : Type*} [CommSemiring R] (a : R) (p : LaurentPolynomial R) (k : ℤ) :
    (C a * p).coeff k = a * p.coeff k := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [mul_add, laurentCoeff_add, laurentCoeff_add, hp, hq, mul_add]
  | C_mul_T n b =>
    rw [← mul_assoc, ← map_mul, coeff_C_mul_T_eq, coeff_C_mul_T_eq]
    split_ifs <;> simp

theorem laurentCoeff_T_mul {R : Type*} [CommSemiring R] (m : ℤ) (p : LaurentPolynomial R) (k : ℤ) :
    (T m * p).coeff k = p.coeff (k - m) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [mul_add, laurentCoeff_add, laurentCoeff_add, hp, hq]
  | C_mul_T n b =>
    have h1 : T m * (C b * T n) = C b * T (m + n) := by
      rw [← mul_assoc, mul_comm (T m), mul_assoc, T_add]
    rw [h1, coeff_C_mul_T_eq, coeff_C_mul_T_eq]
    have hiff : m + n = k ↔ n = k - m := by omega
    simp [hiff]

theorem mapRealToComplexLaurent_coeff (p : LaurentPolynomial ℝ) (k : ℤ) :
    (mapRealToComplexLaurent p).coeff k = (p.coeff k : ℂ) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, laurentCoeff_add, laurentCoeff_add, hp, hq, Complex.ofReal_add]
  | C_mul_T n a =>
    rw [map_mul, mapRealToComplexLaurent_C, mapRealToComplexLaurent_T,
      coeff_C_mul_T_eq, coeff_C_mul_T_eq]
    split_ifs <;> simp

@[simp]
theorem laurentEvalCircle_neg (P : LaurentPolynomial ℂ) (z : Circle) :
    laurentEvalCircle (-P) z = -laurentEvalCircle P z := by
  simp [laurentEvalCircle]

@[simp]
theorem laurentEvalCircle_pow (P : LaurentPolynomial ℂ) (n : ℕ) (z : Circle) :
    laurentEvalCircle (P ^ n) z = laurentEvalCircle P z ^ n := by
  simp [laurentEvalCircle]

@[simp]
theorem realLaurentEvalCircle_neg (p : LaurentPolynomial ℝ) (z : Circle) :
    realLaurentEvalCircle (-p) z = -realLaurentEvalCircle p z := by
  simp [realLaurentEvalCircle]

@[simp]
theorem realLaurentEvalCircle_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentPolynomial ℝ)
    (z : Circle) :
    realLaurentEvalCircle (∑ i ∈ s, f i) z = ∑ i ∈ s, realLaurentEvalCircle (f i) z := by
  simp [realLaurentEvalCircle]

theorem laurentDegree_le_iff {R : Type*} [Semiring R] {P : LaurentPolynomial R} {d : ℕ} :
    laurentDegree P ≤ d ↔ ∀ k : ℤ, P.coeff k ≠ 0 → k.natAbs ≤ d := by
  simp [laurentDegree, Finset.sup_le_iff, Finsupp.mem_support_iff]

theorem laurentDegree_fourierLaurentPoly_le (φ : ℝ → ℝ) (d : ℕ) :
    laurentDegree (fourierLaurentPoly φ d) ≤ d := by
  rw [laurentDegree_le_iff]
  intro k hk
  simp only [fourierLaurentPoly, coeff_finset_sum, coeff_C_mul_T_eq] at hk
  by_contra hlt
  apply hk
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  have hne : j ≠ k := by
    intro hjk
    subst hjk
    have : j.natAbs ≤ d := by omega
    exact hlt this
  simp [hne]

theorem evenLaurentPart_add_oddLaurentPart (P : LaurentPolynomial ℂ) :
    evenLaurentPart P + oddLaurentPart P = P := by
  ext k
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, evenLaurentPart, oddLaurentPart,
    coeff_finset_sum, coeff_finset_sum, ← Finset.sum_add_distrib]
  have hterm : ∀ j ∈ P.coeff.support,
      ((if Even j then C (P.coeff j) * T j else 0).coeff k +
       (if Odd j then C (P.coeff j) * T j else 0).coeff k) =
      if j = k then P.coeff j else 0 := by
    intro j _
    by_cases he : Even j
    · have ho : ¬ Odd j := Int.not_odd_iff_even.mpr he
      simp [he, ho, coeff_C_mul_T_eq]
    · have ho : Odd j := Int.not_even_iff_odd.mp he
      simp [he, ho, coeff_C_mul_T_eq]
  rw [Finset.sum_congr rfl hterm]
  by_cases hk : k ∈ P.coeff.support
  · simp [hk]
  · simp only [Finset.sum_ite_eq', hk, ↓reduceIte]
    exact (Finsupp.notMem_support_iff.mp hk).symm

theorem isEvenLaurent_evenLaurentPart (P : LaurentPolynomial ℂ) :
    IsEvenLaurent (evenLaurentPart P) := by
  intro k hk
  simp only [evenLaurentPart, coeff_finset_sum] at hk
  by_contra hne
  apply hk
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hj : Even j
  · have hjk : j ≠ k := fun h ↦ hne (h ▸ hj)
    simp [hj, coeff_C_mul_T_eq, hjk]
  · simp [hj]

theorem isOddLaurent_oddLaurentPart (P : LaurentPolynomial ℂ) :
    IsOddLaurent (oddLaurentPart P) := by
  intro k hk
  simp only [oddLaurentPart, coeff_finset_sum] at hk
  by_contra hno
  apply hk
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hj : Odd j
  · have hjk : j ≠ k := fun h ↦ hno (h ▸ hj)
    simp [hj, coeff_C_mul_T_eq, hjk]
  · simp [hj]

theorem laurentDegree_evenLaurentPart_le (P : LaurentPolynomial ℂ) :
    laurentDegree (evenLaurentPart P) ≤ laurentDegree P := by
  rw [laurentDegree_le_iff]
  intro k hk
  simp only [evenLaurentPart, coeff_finset_sum] at hk
  have hmem : k ∈ P.coeff.support := by
    by_contra hnot
    apply hk
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j ≠ k := fun h ↦ hnot (h ▸ hj)
    split_ifs <;> simp [coeff_C_mul_T_eq, hjk]
  exact Finset.le_sup (f := Int.natAbs) hmem

theorem laurentDegree_oddLaurentPart_le (P : LaurentPolynomial ℂ) :
    laurentDegree (oddLaurentPart P) ≤ laurentDegree P := by
  rw [laurentDegree_le_iff]
  intro k hk
  simp only [oddLaurentPart, coeff_finset_sum] at hk
  have hmem : k ∈ P.coeff.support := by
    by_contra hnot
    apply hk
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j ≠ k := fun h ↦ hnot (h ▸ hj)
    split_ifs <;> simp [coeff_C_mul_T_eq, hjk]
  exact Finset.le_sup (f := Int.natAbs) hmem

theorem evenPhasePart_add_oddPhasePart (φ : ℝ → ℝ) (x : ℝ) :
    evenPhasePart φ x + oddPhasePart φ x = φ x := by
  simp only [evenPhasePart, oddPhasePart]
  ring

theorem evenPhasePart_add_pi {φ : ℝ → ℝ} (hper : Function.Periodic φ (2 * Real.pi)) (x : ℝ) :
    evenPhasePart φ (x + Real.pi) = evenPhasePart φ x := by
  simp only [evenPhasePart]
  have h2 : x + Real.pi + Real.pi = x + 2 * Real.pi := by ring
  rw [h2, hper x]
  ring

theorem oddPhasePart_add_pi {φ : ℝ → ℝ} (hper : Function.Periodic φ (2 * Real.pi)) (x : ℝ) :
    oddPhasePart φ (x + Real.pi) = -oddPhasePart φ x := by
  simp only [oddPhasePart]
  have h2 : x + Real.pi + Real.pi = x + 2 * Real.pi := by ring
  rw [h2, hper x]
  ring

/-- Integral formula for `realFourierCoeff` over `[-π, π]`. -/
theorem realFourierCoeff_eq_integral (φ : ℝ → ℝ) (k : ℤ) :
    realFourierCoeff φ k =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t in (-Real.pi)..Real.pi,
          Complex.exp (-(k : ℂ) * Complex.I * (t : ℂ)) * (φ t : ℂ) := by
  simp only [realFourierCoeff, fourierCoeffOn_eq_integral, sub_neg_eq_add]
  have h2pi : Real.pi + Real.pi = 2 * Real.pi := by ring
  rw [h2pi]
  simp only [one_div, Complex.real_smul, Complex.ofReal_inv, smul_eq_mul]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  congr 1
  rw [fourier_coe_apply]
  congr 1
  push_cast
  field_simp [hpi_ne]
  ring

/-- Explicit sum representation of `fourierPartialSum`. -/
theorem fourierPartialSum_eq_sum (φ : ℝ → ℝ) (d : ℕ) (x : ℝ) :
    fourierPartialSum φ d x =
      ∑ k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
        realFourierCoeff φ k * Complex.exp ((k : ℂ) * Complex.I * (x : ℂ)) := by
  rfl

/-- Coefficient characterization of `fourierLaurentPoly`. -/
theorem fourierLaurentPoly_coeff (φ : ℝ → ℝ) (d : ℕ) (k : ℤ) :
    (fourierLaurentPoly φ d).coeff k =
      if k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ) then realFourierCoeff φ k else 0 := by
  rw [fourierLaurentPoly, coeff_finset_sum]
  simp only [coeff_C_mul_T_eq]
  by_cases hk : k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ) <;> simp [hk]

/-- Coefficient characterization of `evenLaurentPart`. -/
theorem evenLaurentPart_coeff (P : LaurentPolynomial ℂ) (k : ℤ) :
    (evenLaurentPart P).coeff k = if Even k then P.coeff k else 0 := by
  rw [evenLaurentPart, coeff_finset_sum]
  have hterm : ∀ j ∈ P.coeff.support,
      (if Even j then C (P.coeff j) * T j else 0).coeff k =
      if j = k then (if Even j then P.coeff j else 0) else 0 := by
    intro j _
    by_cases hj : Even j <;> simp [hj, coeff_C_mul_T_eq]
  rw [Finset.sum_congr rfl hterm]
  by_cases hk : k ∈ P.coeff.support
  · simp [hk]
  · simp only [Finset.sum_ite_eq', hk, ↓reduceIte]
    have h0 : P.coeff k = 0 := Finsupp.notMem_support_iff.mp hk
    simp [h0]

/-- Coefficient characterization of `oddLaurentPart`. -/
theorem oddLaurentPart_coeff (P : LaurentPolynomial ℂ) (k : ℤ) :
    (oddLaurentPart P).coeff k = if Odd k then P.coeff k else 0 := by
  rw [oddLaurentPart, coeff_finset_sum]
  have hterm : ∀ j ∈ P.coeff.support,
      (if Odd j then C (P.coeff j) * T j else 0).coeff k =
      if j = k then (if Odd j then P.coeff j else 0) else 0 := by
    intro j _
    by_cases hj : Odd j <;> simp [hj, coeff_C_mul_T_eq]
  rw [Finset.sum_congr rfl hterm]
  by_cases hk : k ∈ P.coeff.support
  · simp [hk]
  · simp only [Finset.sum_ite_eq', hk, ↓reduceIte]
    have h0 : P.coeff k = 0 := Finsupp.notMem_support_iff.mp hk
    simp [h0]

/-- Formula for `evenPhasePart`. -/
theorem evenPhasePart_eq (φ : ℝ → ℝ) (x : ℝ) :
    evenPhasePart φ x = (φ x + φ (x + Real.pi)) / 2 := by
  rfl

/-- Formula for `oddPhasePart`. -/
theorem oddPhasePart_eq (φ : ℝ → ℝ) (x : ℝ) :
    oddPhasePart φ x = (φ x - φ (x + Real.pi)) / 2 := by
  rfl

@[fun_prop]
theorem continuous_evenPhasePart {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Continuous (evenPhasePart φ) := by
  unfold evenPhasePart; fun_prop

@[fun_prop]
theorem continuous_oddPhasePart {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Continuous (oddPhasePart φ) := by
  unfold oddPhasePart; fun_prop

@[simp]
theorem realLaurentEvalCircle_zero (z : Circle) : realLaurentEvalCircle 0 z = 0 := by
  simp [realLaurentEvalCircle]

@[simp]
theorem realLaurentEvalCircle_one (z : Circle) : realLaurentEvalCircle 1 z = 1 := by
  simp [realLaurentEvalCircle]

@[simp]
theorem realLaurentEvalCircle_add (p q : LaurentPolynomial ℝ) (z : Circle) :
    realLaurentEvalCircle (p + q) z =
      realLaurentEvalCircle p z + realLaurentEvalCircle q z := by
  simp [realLaurentEvalCircle]

@[simp]
theorem realLaurentEvalCircle_sub (p q : LaurentPolynomial ℝ) (z : Circle) :
    realLaurentEvalCircle (p - q) z =
      realLaurentEvalCircle p z - realLaurentEvalCircle q z := by
  simp [realLaurentEvalCircle]

@[simp]
theorem realLaurentEvalCircle_mul (p q : LaurentPolynomial ℝ) (z : Circle) :
    realLaurentEvalCircle (p * q) z =
      realLaurentEvalCircle p z * realLaurentEvalCircle q z := by
  simp [realLaurentEvalCircle]

@[simp]
theorem realLaurentEvalCircle_C (a : ℝ) (z : Circle) :
    realLaurentEvalCircle (C a) z = (a : ℂ) := by
  simp [realLaurentEvalCircle, LaurentPolynomial.eval₂_C]

@[simp]
theorem realLaurentEvalCircle_T (n : ℤ) (z : Circle) :
    realLaurentEvalCircle (T n) z = (z : ℂ) ^ n := by
  simp [realLaurentEvalCircle, LaurentPolynomial.eval₂_T]

/-- Complex conjugation of a real-coefficient Laurent polynomial evaluated on `U(1)` equals
evaluation at `z⁻¹`. -/
theorem conj_realLaurentEvalCircle (p : LaurentPolynomial ℝ) (z : Circle) :
    starRingEnd ℂ (realLaurentEvalCircle p z) = realLaurentEvalCircle p z⁻¹ := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | C_mul_T n a =>
    simp only [realLaurentEvalCircle_mul, realLaurentEvalCircle_C, realLaurentEvalCircle_T,
      map_mul, Complex.conj_ofReal, map_zpow₀, ← Circle.coe_inv_eq_conj]

/-! ## Section 2: Block Encodings, Matrix Phase Exponential, and Phase Extraction (Problem 1) -/

/-- A unitary matrix `U` on ancilla-system register `α × ι` is a block encoding of `A` in the
ancilla basis state `a₀` if `⟨a₀|_A U |a₀⟩_A = A` (`main.tex:203-214`). -/
@[expose] def IsBlockEncoding {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    (U : Matrix (α × ι) (α × ι) ℂ) (a₀ : α) (A : Matrix ι ι ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup (α × ι) ℂ ∧ ∀ i j : ι, U (a₀, i) (a₀, j) = A i j

/-- The top-left ancilla block `⟨a₀|_A U |a₀⟩_A` of an operator `U` on `α × ι`. -/
@[expose] def ancillaBlock {α ι : Type*} (U : Matrix (α × ι) (α × ι) ℂ) (a₀ : α) :
    Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ U (a₀, i) (a₀, j)

theorem isBlockEncoding_iff {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    (U : Matrix (α × ι) (α × ι) ℂ) (a₀ : α) (A : Matrix ι ι ℂ) :
    IsBlockEncoding U a₀ A ↔ U ∈ Matrix.unitaryGroup (α × ι) ℂ ∧ ancillaBlock U a₀ = A := by
  constructor
  · rintro ⟨hU, hblock⟩
    exact ⟨hU, Matrix.ext fun i j ↦ hblock i j⟩
  · rintro ⟨hU, rfl⟩
    exact ⟨hU, fun _ _ ↦ rfl⟩

/-- The unitary phase exponential `U = e^{iπH}` of a Hermitian matrix `H`, defined spectrally in
the orthonormal eigenbasis of `H` so that `U |φ_k⟩ = e^{iπ λ_k} |φ_k⟩` (`main.tex:202-210`). -/
noncomputable def hermitianPhaseUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) : Matrix ι ι ℂ :=
  (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
    Matrix.diagonal (fun j ↦ (Circle.exp (Real.pi * hH.eigenvalues j) : ℂ)) *
    star (hH.eigenvectorUnitary : Matrix ι ι ℂ)

/-- Functional calculus `f(H)` of a Hermitian matrix `H` via spectral diagonalization. -/
noncomputable def hermitianApply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (f : ℝ → ℂ) : Matrix ι ι ℂ :=
  (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
    Matrix.diagonal (fun j ↦ f (hH.eigenvalues j)) *
    star (hH.eigenvectorUnitary : Matrix ι ι ℂ)

/-- Evaluation of a Laurent polynomial `P : ℂ[T;T⁻¹]` at a unitary matrix `U` via `P(U)`. -/
noncomputable def laurentEvalUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : LaurentPolynomial ℂ) (U : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ :=
  TauCeti.laurentEval (R := ℂ) (Unitary.toUnits U) P

theorem hermitianPhaseUnitary_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    hermitianPhaseUnitary hH ∈ Matrix.unitaryGroup ι ℂ := by
  have hD : Matrix.diagonal (fun j ↦ (Circle.exp (Real.pi * hH.eigenvalues j) : ℂ)) ∈
      Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with j
    have hnorm : ‖(Circle.exp (Real.pi * hH.eigenvalues j) : ℂ)‖ = 1 :=
      Circle.norm_coe _
    rw [Pi.star_apply, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  have hU := hH.eigenvectorUnitary.2
  have hUs : star (hH.eigenvectorUnitary : Matrix ι ι ℂ) ∈ Matrix.unitaryGroup ι ℂ :=
    Unitary.star_mem hU
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hU hD) hUs

/-- Problem 1 (Phase Extraction, `main.tex:200-205`):
a unitary circuit `C_U` on ancilla-system space `α × ι` solves Phase Extraction for Hermitian
`H` (`‖H‖ < 1`) to accuracy `ε > 0` if `‖⟨a₀|_A C_U |a₀⟩_A - H‖ ≤ ε` in operator norm. -/
@[expose] def SolvesPhaseExtraction {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α]
    [DecidableEq ι] (H : Matrix ι ι ℂ) (ε : ℝ) (a₀ : α)
    (C_U : Matrix (α × ι) (α × ι) ℂ) : Prop :=
  C_U ∈ Matrix.unitaryGroup (α × ι) ℂ ∧
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (ancillaBlock C_U a₀ - H)‖ ≤ ε

/-! ## Section 3: Proportional Sampling (Problem 4) and Classical Query Models -/

/-- A valid instance of Proportional Sampling (Problem 4,
`main.tex:326-337`) on `X = Fin N`: an oracle `c : Fin N → ℝ` taking values in `[0, 1)` with
strictly positive total weight `∑ x, c x > 0`. -/
@[ext]
structure ProportionalSamplingInstance (N : ℕ) where
  /-- Oracle weight function `c : Fin N → ℝ`. -/
  oracle : Fin N → ℝ
  /-- Nonnegativity `0 ≤ c(x)`. -/
  nonneg : ∀ x, 0 ≤ oracle x
  /-- Strict upper bound `c(x) < 1`. -/
  lt_one : ∀ x, oracle x < 1
  /-- Strictly positive total mass `∑ x, c(x) > 0` so the target distribution is well-defined. -/
  sum_pos : 0 < ∑ x, oracle x

/-- The total weight `c* = ∑_{x ∈ X} c(x)`. -/
@[expose] def ProportionalSamplingInstance.totalWeight {N : ℕ}
    (inst : ProportionalSamplingInstance N) : ℝ :=
  ∑ x, inst.oracle x

/-- The average oracle value `c̄ = (1 / N) ∑_{x ∈ X} c(x)` (`main.tex:337`). -/
@[expose] noncomputable def ProportionalSamplingInstance.avgOracle {N : ℕ}
    (inst : ProportionalSamplingInstance N) : ℝ :=
  inst.totalWeight / (N : ℝ)

/-- The exact target sampling probability `P_c(x) = c(x) / ∑_y c(y)` (`main.tex:334`). -/
@[expose] noncomputable def ProportionalSamplingInstance.targetProb {N : ℕ}
    (inst : ProportionalSamplingInstance N) (x : Fin N) : ℝ :=
  inst.oracle x / inst.totalWeight

/-- The exact target probability mass function `PMF (Fin N)` for a proportional sampling
instance. -/
noncomputable def ProportionalSamplingInstance.targetPMF {N : ℕ}
    (inst : ProportionalSamplingInstance N) : PMF (Fin N) :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (inst.targetProb x)) <| by
    have hsum : ∑ x : Fin N, inst.targetProb x = 1 := by
      simp only [ProportionalSamplingInstance.targetProb, ← Finset.sum_div]
      exact div_self (ne_of_gt inst.sum_pos)
    have hnn : ∀ x ∈ (Finset.univ : Finset (Fin N)), 0 ≤ inst.targetProb x :=
      fun x _ ↦ div_nonneg (inst.nonneg x) inst.sum_pos.le
    rw [← ENNReal.ofReal_sum_of_nonneg hnn, hsum, ENNReal.ofReal_one]

/-- A real-valued probability distribution `P : Fin N → ℝ` (with `P x ≥ 0`, `∑ x, P x = 1`)
solves Problem 4 (`\label{def:prop-sampling}`, `main.tex:334`) for `inst` within error `ε` if
`|P(x) - c(x) / ∑_y c(y)| ≤ ε` for every `x : Fin N`. -/
@[expose] def SolvesProportionalSampling {N : ℕ} (inst : ProportionalSamplingInstance N) (ε : ℝ)
    (P : Fin N → ℝ) : Prop :=
  (∀ x, 0 ≤ P x) ∧ (∑ x, P x = 1) ∧ ∀ x, |P x - inst.targetProb x| ≤ ε

/-- An adaptive classical query tree on a real-valued oracle `c : Fin N → ℝ` outputting a value
in `α`. At each internal node `query i next`, the algorithm queries `c(i)` and branches on the
returned real number `c(i)`. -/
inductive RealQueryTree (N : ℕ) (α : Type*) where
  /-- Return a final output `a : α` without further queries. -/
  | leaf (a : α) : RealQueryTree N α
  /-- Query the oracle at index `i : Fin N` and branch on the returned value `ℝ`. -/
  | query (i : Fin N) (next : ℝ → RealQueryTree N α) : RealQueryTree N α

/-- Evaluate a `RealQueryTree` on an oracle `c : Fin N → ℝ`. -/
@[expose] def RealQueryTree.eval {N : ℕ} {α : Type*} : RealQueryTree N α → (Fin N → ℝ) → α
  | .leaf a, _ => a
  | .query i next, c => (next (c i)).eval c

/-- The set of indices queried by a `RealQueryTree` when run on oracle `c : Fin N → ℝ`. -/
@[expose] def RealQueryTree.queriedSet {N : ℕ} {α : Type*} :
    RealQueryTree N α → (Fin N → ℝ) → Finset (Fin N)
  | .leaf _, _ => ∅
  | .query i next, c => insert i ((next (c i)).queriedSet c)

/-- Predicate stating that a `RealQueryTree` makes at most `q` queries on every oracle. -/
@[expose] def RealQueryTree.DepthLe {N : ℕ} {α : Type*} : ℕ → RealQueryTree N α → Prop
  | _, .leaf _ => True
  | 0, .query _ _ => False
  | q + 1, .query _ next => ∀ v : ℝ, (next v).DepthLe q

/-- A randomized adaptive classical query algorithm with worst-case query budget `q` for
Proportional Sampling on `Fin N` (given the average `c̄` as an explicit input): a finitely
supported probability distribution over depth-`≤ q` adaptive query trees outputting `Fin N`. -/
structure RandomizedQueryAlg (N q : ℕ) where
  /-- Index type for random coins (finite support of the distribution over deterministic trees). -/
  coins : Finset ℕ
  /-- Probability weight of each coin outcome. -/
  weight : ℕ → ℝ
  /-- Nonnegativity of weights. -/
  weight_nonneg : ∀ r ∈ coins, 0 ≤ weight r
  /-- Total probability equals `1`. -/
  sum_weight : ∑ r ∈ coins, weight r = 1
  /-- Deterministic adaptive query tree chosen for coin `r` and known average `c̄`. -/
  tree : ℝ → ℕ → RealQueryTree N (Fin N)
  /-- Every tree makes at most `q` queries. -/
  depth_le : ∀ avg : ℝ, ∀ r ∈ coins, (tree avg r).DepthLe q

/-- Output distribution `P_A(x)` of a randomized query algorithm on an oracle `c` with average
`avg`. -/
@[expose] def RandomizedQueryAlg.outputProb {N q : ℕ} (A : RandomizedQueryAlg N q)
    (avg : ℝ) (c : Fin N → ℝ) (x : Fin N) : ℝ :=
  ∑ r ∈ A.coins, if (A.tree avg r).eval c = x then A.weight r else 0

/-- A deterministic-query classical sampling algorithm with query budget `q` (as used in
Section 3.4, `main.tex:437-441`): makes at most `q` deterministic adaptive queries (depending
on `c̄`) and then outputs a probability distribution `Fin N → ℝ`. -/
structure DeterministicQuerySampler (N q : ℕ) where
  /-- Adaptive query tree returning a distribution `Fin N → ℝ` after at most `q` queries. -/
  tree : ℝ → RealQueryTree N (Fin N → ℝ)
  /-- Worst-case query count at most `q`. -/
  depth_le : ∀ avg : ℝ, (tree avg).DepthLe q

/-! ## Section 4: Haah Algebra and Low Algebra (Appendix A, `main.tex:584-628`) -/

/-- The `2 × 2` Pauli-basis matrix `i X = !![0, I; I, 0]`, defined via `TauCeti.pauli`. -/
noncomputable def pauliIX : Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.I • TauCeti.pauli ![1, 0, 0]

/-- The `2 × 2` Pauli-basis matrix `i Y = !![0, 1; -1, 0]`, defined via `TauCeti.pauli`. -/
noncomputable def pauliIY : Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.I • TauCeti.pauli ![0, 1, 0]

/-- The `2 × 2` Pauli-basis matrix `i Z = !![I, 0; 0, -I]`, defined via `TauCeti.pauli`. -/
noncomputable def pauliIZ : Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.I • TauCeti.pauli ![0, 0, 1]

/-- The qubitized controlled-eigenvalue matrix `w̃ = diag(w, w⁻¹)` (`main.tex:596-598`). -/
noncomputable def tildeW (w : Circle) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(w : ℂ), ((w⁻¹ : Circle) : ℂ)]

/-- Evaluate a real-coefficient Laurent polynomial `p : ℝ[T;T⁻¹]` at the diagonal matrix
`w̃ = diag(w, w⁻¹)`, yielding `diag(p(w), p(w⁻¹))` (`main.tex:606-612`). -/
noncomputable def evalAtTildeW (p : LaurentPolynomial ℝ) (w : Circle) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![realLaurentEvalCircle p w, realLaurentEvalCircle p w⁻¹]

/-- Evaluate a complex Laurent polynomial `p : ℂ[T;T⁻¹]` at `w̃ = diag(w, w⁻¹)`, yielding
`diag(p(w), p(w⁻¹))`. -/
noncomputable def evalComplexAtTildeW (p : LaurentPolynomial ℂ) (w : Circle) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![laurentEvalCircle p w, laurentEvalCircle p w⁻¹]

/-- An element of the Haah algebra `H` (`main.tex:606-612`), represented by four real-coefficient
Laurent polynomials `(a, b, c, d)` evaluating at `w̃` to
`a(w̃) + b(w̃) · iX + c(w̃) · iY + d(w̃) · iZ`. -/
@[ext]
structure HaahElem where
  /-- Coefficient of `I` in `H`. -/
  a : LaurentPolynomial ℝ
  /-- Coefficient of `iX` in `H`. -/
  b : LaurentPolynomial ℝ
  /-- Coefficient of `iY` in `H`. -/
  c : LaurentPolynomial ℝ
  /-- Coefficient of `iZ` in `H`. -/
  d : LaurentPolynomial ℝ

/-- Evaluation of a `HaahElem` at `w : Circle`:
`a(w̃) + b(w̃) · iX + c(w̃) · iY + d(w̃) · iZ` (`main.tex:609`). -/
noncomputable def HaahElem.eval (u : HaahElem) (w : Circle) : Matrix (Fin 2) (Fin 2) ℂ :=
  evalAtTildeW u.a w + evalAtTildeW u.b w * pauliIX +
    evalAtTildeW u.c w * pauliIY + evalAtTildeW u.d w * pauliIZ

/-- Degree of a `HaahElem`: maximum Laurent degree of its four components `a, b, c, d`. -/
noncomputable def HaahElem.degree (u : HaahElem) : ℕ :=
  max (max (laurentDegree u.a) (laurentDegree u.b)) (max (laurentDegree u.c) (laurentDegree u.d))

/-- Membership in the Low sub-algebra `L ⊆ H` (`main.tex:614-621`): `c = 0` and `d = 0`. -/
@[expose] def HaahElem.InLowAlgebra (u : HaahElem) : Prop :=
  u.c = 0 ∧ u.d = 0

/-- Definite parity for an element of the Haah algebra `H` (`main.tex:625`):
all four components `a, b, c, d` are even, or all four are odd. -/
@[expose] def HaahElem.HasDefiniteParity (u : HaahElem) : Prop :=
  (IsEvenLaurent u.a ∧ IsEvenLaurent u.b ∧ IsEvenLaurent u.c ∧ IsEvenLaurent u.d) ∨
  (IsOddLaurent u.a ∧ IsOddLaurent u.b ∧ IsOddLaurent u.c ∧ IsOddLaurent u.d)

/-- Unitarity on the unit circle for an element of the Haah algebra `H`: `u.eval w ∈ U(2)`
(which in fact implies `u.eval w ∈ SU(2)`) for every `w : Circle`. -/
@[expose] def HaahElem.IsUnitaryOnCircle (u : HaahElem) : Prop :=
  ∀ w : Circle, u.eval w ∈ Matrix.unitaryGroup (Fin 2) ℂ

/-- A single primitive Haah factor `Q · w̃ · Q†` (`main.tex:603`). -/
@[expose] noncomputable def haahPrimitiveFactor (Q : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (w : Circle) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Q : Matrix (Fin 2) (Fin 2) ℂ) * tildeW w * star (Q : Matrix (Fin 2) (Fin 2) ℂ)

/-- The Haah product decomposition `Q_n w̃ Q_n† ⋯ Q_1 w̃ Q_1† Q_0` (`main.tex:603`), where
`Qs = [Q_n, …, Q_1]` is the list of `SU(2)` conjugation matrices and `Q₀ ∈ SU(2)`. -/
@[expose] noncomputable def haahProduct (Qs : List (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (Q₀ : Matrix.specialUnitaryGroup (Fin 2) ℂ) (w : Circle) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Qs.map fun Q ↦ haahPrimitiveFactor Q w).prod * (Q₀ : Matrix (Fin 2) (Fin 2) ℂ)

/-- An `X`-rotation matrix `e^{iθX} = cos θ · I + sin θ · iX` (`main.tex:627`). -/
@[expose] noncomputable def xRotationMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos θ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Real.sin θ : ℂ) • pauliIX

/-- Predicate stating that `Q ∈ SU(2)` is an `X`-rotation `e^{iθX}` (and thus lies in the
Low algebra `L`). -/
@[expose] def IsXRotation (Q : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Prop :=
  ∃ θ : ℝ, (Q : Matrix (Fin 2) (Fin 2) ℂ) = xRotationMatrix θ

theorem pauliIX_apply :
    pauliIX = Matrix.of ![![(0 : ℂ), Complex.I], ![Complex.I, 0]] := by
  ext i j
  simp only [pauliIX, TauCeti.pauli_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp

theorem pauliIY_apply :
    pauliIY = Matrix.of ![![(0 : ℂ), 1], ![-1, 0]] := by
  ext i j
  simp only [pauliIY, TauCeti.pauli_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp

theorem pauliIZ_apply :
    pauliIZ = Matrix.of ![![Complex.I, 0], ![0, -Complex.I]] := by
  ext i j
  simp only [pauliIZ, TauCeti.pauli_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp

theorem haahElem_eval_entries (u : HaahElem) (w : Circle) :
    u.eval w = Matrix.of
      ![![realLaurentEvalCircle u.a w + Complex.I * realLaurentEvalCircle u.d w,
          realLaurentEvalCircle u.c w + Complex.I * realLaurentEvalCircle u.b w],
        ![-realLaurentEvalCircle u.c w⁻¹ + Complex.I * realLaurentEvalCircle u.b w⁻¹,
          realLaurentEvalCircle u.a w⁻¹ - Complex.I * realLaurentEvalCircle u.d w⁻¹]] := by
  ext i j
  simp only [HaahElem.eval, evalAtTildeW, pauliIX_apply, pauliIY_apply, pauliIZ_apply,
    Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply,
    Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem haahElem_degree_eq (u : HaahElem) :
    u.degree = max (max (laurentDegree u.a) (laurentDegree u.b))
      (max (laurentDegree u.c) (laurentDegree u.d)) := by
  rfl

theorem tildeW_eq (w : Circle) :
    tildeW w = Matrix.diagonal ![(w : ℂ), ((w⁻¹ : Circle) : ℂ)] := by
  rfl

theorem evalComplexAtTildeW_eq (p : LaurentPolynomial ℂ) (w : Circle) :
    evalComplexAtTildeW p w =
      Matrix.diagonal ![laurentEvalCircle p w, laurentEvalCircle p w⁻¹] := by
  rfl

theorem hermitianPhaseUnitary_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    hermitianPhaseUnitary hH =
      (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (fun j ↦ (Circle.exp (Real.pi * hH.eigenvalues j) : ℂ)) *
        star (hH.eigenvectorUnitary : Matrix ι ι ℂ) := by
  rfl

theorem hermitianApply_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (f : ℝ → ℂ) :
    hermitianApply hH f =
      (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (fun j ↦ f (hH.eigenvalues j)) *
        star (hH.eigenvectorUnitary : Matrix ι ι ℂ) := by
  rfl

theorem targetPMF_apply {N : ℕ} (inst : ProportionalSamplingInstance N) (x : Fin N) :
    inst.targetPMF x = ENNReal.ofReal (inst.targetProb x) := by
  simp [ProportionalSamplingInstance.targetPMF]

/-- Characterization of `IsReciprocal P` as `LaurentPolynomial.invert P = P`. -/
theorem isReciprocal_iff {R : Type*} [CommSemiring R] (P : LaurentPolynomial R) :
    IsReciprocal P ↔ LaurentPolynomial.invert P = P :=
  Iff.rfl

/-- Matrix entry evaluation of `ancillaBlock U a`. -/
theorem ancillaBlock_apply {α ι : Type*} (U : Matrix (α × ι) (α × ι) ℂ) (a : α) (i j : ι) :
    ancillaBlock U a i j = U (a, i) (a, j) :=
  rfl

/-- Expansion of `ProportionalSamplingInstance.totalWeight` as a finite sum. -/
theorem ProportionalSamplingInstance.totalWeight_eq_sum {N : ℕ}
    (inst : ProportionalSamplingInstance N) :
    inst.totalWeight = ∑ x, inst.oracle x :=
  rfl

/-- Expansion of `ProportionalSamplingInstance.avgOracle` as `totalWeight / N`. -/
theorem ProportionalSamplingInstance.avgOracle_eq_div {N : ℕ}
    (inst : ProportionalSamplingInstance N) :
    inst.avgOracle = inst.totalWeight / (N : ℝ) :=
  rfl

/-- Expansion of `ProportionalSamplingInstance.targetProb` as `oracle x / totalWeight`. -/
theorem ProportionalSamplingInstance.targetProb_eq_div {N : ℕ}
    (inst : ProportionalSamplingInstance N) (x : Fin N) :
    inst.targetProb x = inst.oracle x / inst.totalWeight :=
  rfl

/-- Evaluation of a `RealQueryTree.leaf` node. -/
theorem RealQueryTree.eval_leaf {N : ℕ} {α : Type*} (a : α) (c : Fin N → ℝ) :
    (RealQueryTree.leaf a).eval c = a :=
  rfl

/-- Evaluation of a `RealQueryTree.query` node. -/
theorem RealQueryTree.eval_query {N : ℕ} {α : Type*} (i : Fin N) (next : ℝ → RealQueryTree N α)
    (c : Fin N → ℝ) :
    (RealQueryTree.query i next).eval c = (next (c i)).eval c :=
  rfl

/-- Queried-index set of a `RealQueryTree.leaf` node. -/
theorem RealQueryTree.queriedSet_leaf {N : ℕ} {α : Type*} (a : α) (c : Fin N → ℝ) :
    (RealQueryTree.leaf a).queriedSet c = ∅ :=
  rfl

/-- Queried-index set of a `RealQueryTree.query` node. -/
theorem RealQueryTree.queriedSet_query {N : ℕ} {α : Type*} (i : Fin N)
    (next : ℝ → RealQueryTree N α) (c : Fin N → ℝ) :
    (RealQueryTree.query i next).queriedSet c = insert i ((next (c i)).queriedSet c) :=
  rfl

/-- Expansion of `RandomizedQueryAlg.outputProb` as a weighted sum over coins. -/
theorem RandomizedQueryAlg.outputProb_eq_sum {N q : ℕ} (A : RandomizedQueryAlg N q)
    (avg : ℝ) (c : Fin N → ℝ) (x : Fin N) :
    A.outputProb avg c x =
      ∑ r ∈ A.coins, if (A.tree avg r).eval c = x then A.weight r else 0 :=
  rfl

/-- Characterization of Low sub-algebra membership `u.InLowAlgebra`. -/
theorem HaahElem.inLowAlgebra_iff (u : HaahElem) :
    u.InLowAlgebra ↔ u.c = 0 ∧ u.d = 0 :=
  Iff.rfl

/-- Expansion of `xRotationMatrix θ` in the Pauli basis `{I, iX}`. -/
theorem xRotationMatrix_eq_add (θ : ℝ) :
    xRotationMatrix θ =
      (Real.cos θ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Real.sin θ : ℂ) • pauliIX :=
  rfl

/-- Evaluation of a primitive Haah factor `haahPrimitiveFactor Q w = Q w̃ Q†`. -/
theorem haahPrimitiveFactor_apply (Q : Matrix.specialUnitaryGroup (Fin 2) ℂ) (w : Circle) :
    haahPrimitiveFactor Q w =
      (Q : Matrix (Fin 2) (Fin 2) ℂ) * tildeW w * star (Q : Matrix (Fin 2) (Fin 2) ℂ) :=
  rfl

/-- Expansion of `haahProduct Qs Q₀ w` as a list product of primitive factors times `Q₀`. -/
theorem haahProduct_apply (Qs : List (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (Q₀ : Matrix.specialUnitaryGroup (Fin 2) ℂ) (w : Circle) :
    haahProduct Qs Q₀ w =
      (Qs.map fun Q ↦ haahPrimitiveFactor Q w).prod * (Q₀ : Matrix (Fin 2) (Fin 2) ℂ) :=
  rfl

end Papers.arxiv_2303_11077
