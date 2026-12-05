module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Jakhar, Sumandeep Kaur, Surender
   Kumar, "On power basis of a class of number fields", arXiv:2303.03138,
   https://arxiv.org/abs/2303.03138. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.ResultantDivision
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.NumberTheory.NumberField.Index.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Quadrinomials, Resultant Identities, and Discriminant Formulas

This file formalizes the quadrinomial carrier `f(x) = x^n + a x^2 + b x + c ∈ ℤ[x]`, its
associated `IntegralPrimitiveElement` construction over `ℚ[x]/(f(x))`, the resultant identities
of Lemma 2.1, the discriminant-resultant identity, and the quadrinomial discriminant and quadratic
congruence formulas of Lemma 2.2 in Jakhar, Kaur, and Kumar (`arXiv:2303.03138`).

## Main definitions

* `Papers.«arxiv-2303.03138».quadrinomial`: the monic integer polynomial
  `X ^ n + C a * X ^ 2 + C b * X + C c`.
* `Papers.«arxiv-2303.03138».quadrinomialEvalNum`: the cleared-denominator numerator
  `(-n * b) ^ n + a * (-n * b) ^ 2 * (2 * a * (n - 2)) ^ (n - 2) + ...` of
  `(2 * a * (n - 2)) ^ n * f(-n * b / (2 * a * (n - 2)))`.
* `Papers.«arxiv-2303.03138».quadrinomialRootField`: the number field `ℚ[X]/(f(X))` attached to
  an irreducible quadrinomial `f`.
* `Papers.«arxiv-2303.03138».quadrinomialPrimitiveElement`: the canonical root of `f` as an
  `IntegralPrimitiveElement` of `quadrinomialRootField`.

## Main results

* `Papers.«arxiv-2303.03138».resultant_swap`: `R(f, g) = (-1) ^ (m * n) * R(g, f)`.
* `Papers.«arxiv-2303.03138».resultant_eq_pow_mul_resultant_rem`: repaired division identity
  `R(f, g) = (-1) ^ (n * (m - k)) * b_n ^ (m - k) * R(r, g)` when `f = g * q + r`.
* `Papers.«arxiv-2303.03138».resultant_eq_pow_mul_prod_eval`: repaired root-product formula
  `R(f, g) = (-1) ^ (m * n) * b_n ^ m * ∏ᵢ f(γᵢ)`.
* `Papers.«arxiv-2303.03138».discr_eq_neg_one_pow_mul_resultant_deriv`:
  `D_f = (-1) ^ (n * (n - 1) / 2) * R(f', f)`.
* `Papers.«arxiv-2303.03138».discr_quadrinomial`: repaired quadrinomial discriminant formula
  `D_f = (-1) ^ (n * (n - 1) / 2) * (n ^ n * c ^ (n - 1) + (-1) ^ n * 4 * (n - 2) ^ (n - 2) *
  (b / 2) ^ n)` when `n ≥ 3` and `b ^ 2 = 4 * a * c`.
* `Papers.«arxiv-2303.03138».dvd_sq_discr_quadrinomial_iff` and
  `Papers.«arxiv-2303.03138».dvd_sq_discr_quadrinomial_iff_eval_zmod`: `p ^ 2 ∣ D_f` if and only if
  `p ^ 2 ∣ quadrinomialEvalNum a b c n` (equivalently `f(-n b / (2 a (n - 2))) ≡ 0 (mod p^2)`).

## Source correspondence

* Lemma 2.1 (`\label{lemma a}`): `resultant_swap`, `resultant_eq_pow_mul_resultant_rem`,
  `resultant_eq_pow_mul_prod_eval`.
* Equation (`\eqref{beta}`): `discr_eq_neg_one_pow_mul_resultant_deriv`.
* Lemma 2.2 (`\label{lemma 1}`, `\eqref{df}`): `discr_quadrinomial`,
  `dvd_sq_discr_quadrinomial_iff`, `dvd_sq_discr_quadrinomial_iff_eval_zmod`,
  `cast_quadrinomialEvalNum_eq`.

## Source formalization notes

* Lemma 2.1(2) omits the sign `(-1) ^ (n * (m - k))`, and Lemma 2.1(3) omits `(-1) ^ (m * n)` under
  the standard Sylvester resultant convention.
* Lemma 2.2(1) (`\eqref{df}`) has a sign discrepancy for even `n`: it writes `n^n (-c)^{n-1} - 4...`
  instead of `n^n c^{n-1} + (-1)^n 4 (n-2)^{n-2} (b/2)^n`.
-/

public section

open Polynomial TauCeti.NumberField

namespace Papers.arxiv_2303_03138

/-! ### Quadrinomial polynomials and basic properties -/

/-- The integer quadrinomial `f(x) = x^n + a x^2 + b x + c`. -/
@[expose] noncomputable def quadrinomial (a b c : ℤ) (n : ℕ) : ℤ[X] :=
  X ^ n + C a * X ^ 2 + C b * X + C c

/-- Unfolding lemma for `quadrinomial`. -/
theorem quadrinomial_def (a b c : ℤ) (n : ℕ) :
    quadrinomial a b c n = X ^ n + C a * X ^ 2 + C b * X + C c :=
  rfl

/-- Evaluation of `quadrinomial a b c n` over any commutative ring. -/
@[simp]
theorem eval_quadrinomial {R : Type*} [CommRing R] (a b c : ℤ) (n : ℕ) (x : R) :
    (quadrinomial a b c n).eval₂ (Int.castRingHom R) x =
      x ^ n + (a : R) * x ^ 2 + (b : R) * x + (c : R) := by
  simp only [quadrinomial, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, Polynomial.eval₂_C,
    Int.coe_castRingHom]

/-- Evaluation of `quadrinomial a b c n` in `ℤ`. -/
@[simp]
theorem eval_quadrinomial_int (a b c : ℤ) (n : ℕ) (x : ℤ) :
    (quadrinomial a b c n).eval x = x ^ n + a * x ^ 2 + b * x + c := by
  simp [quadrinomial]

private theorem natDegree_quadrinomial_tail_le (a b c : ℤ) :
    (C a * X ^ 2 + C b * X + C c : ℤ[X]).natDegree ≤ 2 := by
  refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_C c).le.trans (by decide)))
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (natDegree_C_mul_X_pow_le a 2).trans le_rfl
  · have h1 : (C b * X : ℤ[X]).natDegree ≤ 1 := by simpa using natDegree_C_mul_X_pow_le b 1
    exact h1.trans (by decide)

/-- For `n ≥ 3`, `quadrinomial a b c n` is monic. -/
theorem monic_quadrinomial (a b c : ℤ) {n : ℕ} (hn : 3 ≤ n) :
    (quadrinomial a b c n).Monic := by
  have hlt : (C a * X ^ 2 + C b * X + C c : ℤ[X]).degree < (X ^ n : ℤ[X]).degree := by
    rw [degree_X_pow]
    by_cases h0 : (C a * X ^ 2 + C b * X + C c : ℤ[X]) = 0
    · rw [h0, degree_zero]
      exact WithBot.bot_lt_coe n
    · rw [degree_eq_natDegree h0]
      have h2 : (C a * X ^ 2 + C b * X + C c : ℤ[X]).natDegree < n :=
        lt_of_le_of_lt (natDegree_quadrinomial_tail_le a b c) (by omega)
      exact WithBot.coe_lt_coe.mpr h2
  simpa [quadrinomial, add_assoc] using (monic_X_pow n).add_of_left hlt

/-- For `n ≥ 3`, `quadrinomial a b c n` has degree `n`. -/
@[simp]
theorem natDegree_quadrinomial (a b c : ℤ) {n : ℕ} (hn : 3 ≤ n) :
    (quadrinomial a b c n).natDegree = n := by
  have hlt : (C a * X ^ 2 + C b * X + C c : ℤ[X]).natDegree < (X ^ n : ℤ[X]).natDegree := by
    rw [natDegree_X_pow]
    have h2 := natDegree_quadrinomial_tail_le a b c
    exact h2.trans_lt (by omega)
  simpa [quadrinomial, add_assoc] using natDegree_add_eq_left_of_natDegree_lt hlt

/-- Reduction of `quadrinomial a b c n` along a ring homomorphism. -/
@[simp]
theorem map_quadrinomial {R : Type*} [CommRing R] (φ : ℤ →+* R) (a b c : ℤ) (n : ℕ) :
    (quadrinomial a b c n).map φ =
      X ^ n + C (φ a) * X ^ 2 + C (φ b) * X + C (φ c) := by
  simp [quadrinomial]

/-- The derivative of `quadrinomial a b c n`. -/
@[simp]
theorem derivative_quadrinomial (a b c : ℤ) (n : ℕ) :
    (quadrinomial a b c n).derivative =
      C (n : ℤ) * X ^ (n - 1) + C (2 * a) * X + C b := by
  simp only [quadrinomial, derivative_add, derivative_X_pow, derivative_C, derivative_mul,
    derivative_X, mul_one, zero_mul, zero_add, add_zero, Nat.cast_ofNat, C_mul]
  ring

/-! ### Constructing an `IntegralPrimitiveElement` from an irreducible quadrinomial -/

/-- The quotient field `ℚ[X]/(f(X))` attached to a quadrinomial `f`. -/
abbrev quadrinomialRootField (a b c : ℤ) (n : ℕ) : Type :=
  AdjoinRoot ((quadrinomial a b c n).map (algebraMap ℤ ℚ))

/-- When `f = quadrinomial a b c n` (`n ≥ 3`) is irreducible over `ℚ`, its root field is a
`NumberField`. -/
theorem numberFieldOfQuadrinomial (a b c : ℤ) (n : ℕ)
    [Fact (Irreducible ((quadrinomial a b c n).map (algebraMap ℤ ℚ)))] :
    NumberField (quadrinomialRootField a b c n) := by
  have hirr : Irreducible ((quadrinomial a b c n).map (algebraMap ℤ ℚ)) := Fact.out
  let pb := AdjoinRoot.powerBasis hirr.ne_zero
  have : Module.Finite ℚ (quadrinomialRootField a b c n) := Module.Finite.of_basis pb.basis
  exact {
    to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ _).injective
    to_finiteDimensional := inferInstance
  }

/-- The canonical root `θ` of an irreducible quadrinomial `f` (`n ≥ 3`), packaged as an
`IntegralPrimitiveElement` of `quadrinomialRootField a b c n`. -/
noncomputable def quadrinomialPrimitiveElement {a b c : ℤ} {n : ℕ} (hn : 3 ≤ n)
    [Fact (Irreducible ((quadrinomial a b c n).map (algebraMap ℤ ℚ)))] :
    let _ := numberFieldOfQuadrinomial (a := a) (b := b) (c := c) (n := n)
    IntegralPrimitiveElement (quadrinomialRootField a b c n) := by
  let _ := numberFieldOfQuadrinomial (a := a) (b := b) (c := c) (n := n)
  let f := quadrinomial a b c n
  have hf_mon : f.Monic := monic_quadrinomial a b c hn
  have hroot_eval : aeval (AdjoinRoot.root (f.map (algebraMap ℤ ℚ))) f = 0 := by
    rw [← aeval_map_algebraMap ℚ]
    exact (AdjoinRoot.aeval_eq (f.map (algebraMap ℤ ℚ))).trans AdjoinRoot.mk_self
  have hint : IsIntegral ℤ (AdjoinRoot.root (f.map (algebraMap ℤ ℚ))) := ⟨f, hf_mon, hroot_eval⟩
  let θ₀ : NumberField.RingOfIntegers (quadrinomialRootField a b c n) := ⟨_, hint⟩
  have hgen : Algebra.adjoin ℚ {(θ₀ : quadrinomialRootField a b c n)} = ⊤ := by
    have hirr : Irreducible ((quadrinomial a b c n).map (algebraMap ℤ ℚ)) := Fact.out
    let pb := AdjoinRoot.powerBasis hirr.ne_zero
    have hpb_gen : pb.gen = (θ₀ : quadrinomialRootField a b c n) :=
      AdjoinRoot.powerBasis_gen hirr.ne_zero
    rw [← hpb_gen]
    exact pb.adjoin_gen_eq_top
  exact ⟨θ₀, hgen⟩

/-- The minimal polynomial over `ℤ` of `quadrinomialPrimitiveElement` is `quadrinomial a b c n`. -/
theorem minpoly_quadrinomialPrimitiveElement {a b c : ℤ} {n : ℕ} (hn : 3 ≤ n)
    [Fact (Irreducible ((quadrinomial a b c n).map (algebraMap ℤ ℚ)))] :
    let _ := numberFieldOfQuadrinomial (a := a) (b := b) (c := c) (n := n)
    minpoly ℤ (quadrinomialPrimitiveElement (a := a) (b := b) (c := c) hn).1 =
      quadrinomial a b c n := by
  let _ := numberFieldOfQuadrinomial (a := a) (b := b) (c := c) (n := n)
  let f := quadrinomial a b c n
  have hf_mon : f.Monic := monic_quadrinomial a b c hn
  have hminQ : minpoly ℚ ((quadrinomialPrimitiveElement (a := a) (b := b) (c := c) hn).1 :
      quadrinomialRootField a b c n) = f.map (algebraMap ℤ ℚ) := by
    have h1 := AdjoinRoot.minpoly_root (f := f.map (algebraMap ℤ ℚ))
      (hf_mon.map (algebraMap ℤ ℚ)).ne_zero
    rw [(hf_mon.map (algebraMap ℤ ℚ)).leadingCoeff, inv_one, map_one, mul_one] at h1
    exact h1
  have hgauss := minpoly.isIntegrallyClosed_eq_field_fractions
    ℚ (quadrinomialRootField a b c n)
    (quadrinomialPrimitiveElement (a := a) (b := b) (c := c) hn).1.isIntegral
  exact map_injective (algebraMap ℤ ℚ) Int.cast_injective (hgauss.symm.trans hminQ)

/-! ### Lemma 2.1: Resultant properties -/

/-- **Lemma 2.1(1)**: `R(f, g) = (-1)^{m n} R(g, f)` for polynomials of degrees `m` and `n`. -/
theorem resultant_swap {R : Type*} [CommRing R] (f g : R[X]) :
    f.resultant g = (-1) ^ (f.natDegree * g.natDegree) * g.resultant f :=
  Polynomial.resultant_comm f g f.natDegree g.natDegree

/-- **Lemma 2.1(2) (repaired)**: if `f = g * q + r` over a domain with `g ≠ 0` and
`deg r < deg g`, then `R(f, g) = (-1)^{n (m - k)} b_n^{m - k} R(r, g)` where `m = deg f`,
`n = deg g`, and `k = deg r`. -/
theorem resultant_eq_pow_mul_resultant_rem {R : Type*} [CommRing R] [IsDomain R] {f g q r : R[X]}
    (hdiv : f = g * q + r) (hg0 : g ≠ 0) (hrlt : r.natDegree < g.natDegree) :
    f.resultant g =
      (-1) ^ (g.natDegree * (f.natDegree - r.natDegree)) *
        g.leadingCoeff ^ (f.natDegree - r.natDegree) * r.resultant g :=
  Polynomial.resultant_eq_pow_mul_resultant_rem hdiv hg0 hrlt

/-- **Lemma 2.1(3) (repaired)**: if `g` splits over an integral domain, then
`R(f, g) = (-1)^{m n} b_n^m ∏ᵢ f(γᵢ)` where `m = deg f`, `n = deg g`, and `γᵢ` are the roots of
`g` counted with multiplicity. -/
theorem resultant_eq_pow_mul_prod_eval {R : Type*} [CommRing R] [IsDomain R] (f g : R[X])
    (hg : g.Splits) :
    f.resultant g =
      (-1) ^ (f.natDegree * g.natDegree) *
        g.leadingCoeff ^ f.natDegree * (g.roots.map f.eval).prod :=
  Polynomial.resultant_eq_pow_mul_prod_eval f g hg

/-! ### Equation (`\eqref{beta}`) and Lemma 2.2: Quadrinomial discriminant -/

/-- **Equation (`\eqref{beta}`)**: for a monic polynomial `f` of degree `n` over a ring without
`ℕ`-torsion (such as `ℤ` or `ℚ`), `D_f = (-1)^{n (n - 1) / 2} R(f', f)`. -/
theorem discr_eq_neg_one_pow_mul_resultant_deriv {R : Type*} [CommRing R]
    [NoZeroSMulDivisors ℕ R] {f : R[X]} (hf : f.Monic) :
    f.discr = (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.derivative.resultant f :=
  Polynomial.discr_eq_neg_one_pow_mul_resultant_deriv hf

/-- Auxiliary rational evaluation of the derivative of `X^n + a X^2 + b X + c` at `-b/(2a)` and
`-nb/(2a(n-2))`, yielding the discriminant over `ℚ` when `a ≠ 0` and `n ≥ 3`. -/
private theorem discr_quadrinomial_rat_of_ne_zero {a b c : ℤ} {n : ℕ} (hn : 3 ≤ n)
    (ha : a ≠ 0) (hb : b ^ 2 = 4 * a * c) :
    ((quadrinomial a b c n).discr : ℚ) =
      (((-1) ^ (n * (n - 1) / 2) *
        ((n : ℤ) ^ n * c ^ (n - 1) +
          (-1) ^ n * 4 * ((n - 2 : ℤ) ^ (n - 2)) * (b / 2) ^ n) : ℤ) : ℚ) := by
  have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn2Q : (n : ℚ) - 2 ≠ 0 := by
    have : (3 : ℚ) ≤ (n : ℚ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hbQ : (b : ℚ) ^ 2 = 4 * (a : ℚ) * (c : ℚ) := by exact_mod_cast hb
  have hb_even : Even b := by
    have : Even (b ^ 2) := ⟨2 * a * c, by linarith⟩
    exact (Int.even_pow.mp this).1
  obtain ⟨bk, hbk⟩ := hb_even
  have hb2 : (b / 2 : ℤ) * 2 = b := by omega
  have hb2Q : ((b / 2 : ℤ) : ℚ) = (b : ℚ) / 2 := by
    have : ((b / 2 : ℤ) : ℚ) * 2 = (b : ℚ) := by exact_mod_cast hb2
    linarith
  set fQ : ℚ[X] := (quadrinomial a b c n).map (algebraMap ℤ ℚ)
  have hfmon : fQ.Monic := (monic_quadrinomial a b c hn).map (algebraMap ℤ ℚ)
  have hfdeg : fQ.natDegree = n := by
    rw [Monic.natDegree_map (monic_quadrinomial a b c hn) (algebraMap ℤ ℚ),
      natDegree_quadrinomial a b c hn]
  have hfderiv : fQ.derivative =
      C (n : ℚ) * X ^ (n - 1) + C (2 * (a : ℚ)) * X + C (b : ℚ) := by
    simp [fQ, map_quadrinomial, derivative_X_pow, map_ofNat]
    ring
  set qQ : ℚ[X] := C ((n : ℚ)⁻¹) * X
  set rQ : ℚ[X] :=
    C ((a : ℚ) * ((n : ℚ) - 2) / (n : ℚ)) * X ^ 2 +
      C ((b : ℚ) * ((n : ℚ) - 1) / (n : ℚ)) * X + C (c : ℚ)
  have hXn : X ^ (n - 1) * (X : ℚ[X]) = X ^ n := by
    have hn1 : n - 1 + 1 = n := by omega
    conv_rhs => rw [← hn1, pow_succ]
  have hdiv : fQ = fQ.derivative * qQ + rQ := by
    have hmul : fQ.derivative * qQ =
        C ((n : ℚ) * (n : ℚ)⁻¹) * (X ^ (n - 1) * X) +
          C (2 * (a : ℚ) * (n : ℚ)⁻¹) * X ^ 2 + C ((b : ℚ) * (n : ℚ)⁻¹) * X := by
      simp only [hfderiv, qQ, C_mul]
      ring
    rw [hmul, hXn, mul_inv_cancel₀ hnQ, C_1, one_mul]
    have hc2 : C ((2 * (a : ℚ) * (n : ℚ)⁻¹) + (a : ℚ) * ((n : ℚ) - 2) / (n : ℚ)) =
        C (a : ℚ) := by
      congr 1; field_simp; ring
    have hc1 : C (((b : ℚ) * (n : ℚ)⁻¹) + (b : ℚ) * ((n : ℚ) - 1) / (n : ℚ)) =
        C (b : ℚ) := by
      congr 1; field_simp; ring
    simp only [fQ, map_quadrinomial, eq_intCast, rQ]
    rw [← hc2, ← hc1]
    simp only [C_add]
    ring
  set leadR : ℚ := (a : ℚ) * ((n : ℚ) - 2) / (n : ℚ)
  have hleadR : leadR ≠ 0 := div_ne_zero (mul_ne_zero haQ hn2Q) hnQ
  set γ₁ : ℚ := -(b : ℚ) / (2 * (a : ℚ))
  set γ₂ : ℚ := -(n : ℚ) * (b : ℚ) / (2 * (a : ℚ) * ((n : ℚ) - 2))
  have hrQ_fac : rQ = C leadR * ((X - C γ₁) * (X - C γ₂)) := by
    have hlin : C leadR * ((X - C γ₁) * (X - C γ₂)) =
        C leadR * X ^ 2 + C (-leadR * (γ₁ + γ₂)) * X + C (leadR * γ₁ * γ₂) := by
      simp only [C_mul, C_neg, C_add]
      ring
    have hc1 : -leadR * (γ₁ + γ₂) = (b : ℚ) * ((n : ℚ) - 1) / (n : ℚ) := by
      simp only [leadR, γ₁, γ₂]
      field_simp
      ring
    have hc0 : leadR * γ₁ * γ₂ = (c : ℚ) := by
      simp only [leadR, γ₁, γ₂]
      field_simp
      ring_nf at hbQ ⊢
      exact hbQ
    rw [hlin, hc1, hc0]
  have hrQ_deg : rQ.natDegree = 2 := by
    rw [hrQ_fac, natDegree_C_mul hleadR,
      (monic_X_sub_C γ₁).natDegree_mul (monic_X_sub_C γ₂),
      natDegree_X_sub_C, natDegree_X_sub_C]
  have hrQ_lead : rQ.leadingCoeff = leadR := by
    have hmon2 : ((X - C γ₁) * (X - C γ₂)).Monic :=
      (monic_X_sub_C γ₁).mul (monic_X_sub_C γ₂)
    rw [hrQ_fac, leadingCoeff_mul, leadingCoeff_C, hmon2.leadingCoeff, mul_one]
  have hrQ_splits : rQ.Splits := by
    rw [hrQ_fac]
    exact Splits.mul (Splits.C _) (Splits.mul (Splits.X_sub_C _) (Splits.X_sub_C _))
  have hrQ_roots : rQ.roots = {γ₁, γ₂} := by
    rw [hrQ_fac, roots_C_mul _ hleadR,
      roots_mul ((monic_X_sub_C γ₁).mul (monic_X_sub_C γ₂)).ne_zero,
      roots_X_sub_C, roots_X_sub_C]
    rfl
  have hf'_deg : fQ.derivative.natDegree = n - 1 := by
    have hlt : (C (2 * (a : ℚ)) * X + C (b : ℚ) : ℚ[X]).degree <
        (C (n : ℚ) * X ^ (n - 1) : ℚ[X]).degree := by
      rw [degree_C_mul_X_pow (n - 1) hnQ]
      by_cases h0 : (C (2 * (a : ℚ)) * X + C (b : ℚ) : ℚ[X]) = 0
      · rw [h0, degree_zero]
        exact WithBot.bot_lt_coe (n - 1)
      · rw [degree_eq_natDegree h0]
        have hd1 : (C (2 * (a : ℚ)) * X + C (b : ℚ) : ℚ[X]).natDegree ≤ 1 :=
          (natDegree_add_le _ _).trans
            (max_le (by simpa using natDegree_C_mul_X_pow_le (2 * (a : ℚ)) 1)
              ((natDegree_C _).le.trans (by decide)))
        exact WithBot.coe_lt_coe.mpr (lt_of_le_of_lt hd1 (Nat.lt_sub_of_add_lt (by omega)))
    rw [hfderiv, add_assoc, natDegree_add_eq_left_of_degree_lt hlt,
      natDegree_C_mul_X_pow (n - 1) (n : ℚ) hnQ]
  have hf'_lead : fQ.derivative.leadingCoeff = (n : ℚ) := by
    rw [← coeff_natDegree, hf'_deg, hfderiv]
    have hn10 : n - 1 ≠ 0 := by omega
    have hn11' : 1 ≠ n - 1 := by omega
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
      hn10, hn11', ↓reduceIte, mul_one, mul_zero, add_zero]
  have hf'_ne : fQ.derivative ≠ 0 := by
    intro h0
    rw [h0, leadingCoeff_zero] at hf'_lead
    exact hnQ hf'_lead.symm
  have hres1 : fQ.derivative.resultant fQ =
      (n : ℚ) ^ (n - 2) * fQ.derivative.resultant rQ := by
    have hqdeg : qQ.natDegree + fQ.derivative.natDegree ≤ fQ.natDegree := by
      have hq1 : qQ.natDegree ≤ 1 := by simpa using natDegree_C_mul_X_pow_le ((n : ℚ)⁻¹) 1
      rw [hf'_deg, hfdeg]; omega
    have hrem_step : fQ.resultant fQ.derivative =
        rQ.resultant fQ.derivative fQ.natDegree fQ.derivative.natDegree := by
      have hsub : fQ = rQ + fQ.derivative * qQ := hdiv.trans (add_comm _ _)
      have hstep1 := congrArg (fun (p : ℚ[X]) => p.resultant fQ.derivative p.natDegree
        fQ.derivative.natDegree) hsub
      have hdeg_eq : (rQ + fQ.derivative * qQ).natDegree = fQ.natDegree :=
        congrArg natDegree hsub.symm
      rw [hdeg_eq] at hstep1
      exact hstep1.trans (resultant_add_mul_left rQ fQ.derivative qQ fQ.natDegree
        fQ.derivative.natDegree hqdeg le_rfl)
    have hsub_deg : rQ.natDegree + (n - 2) = n := by omega
    have hrem' : fQ.resultant fQ.derivative n (n - 1) =
        (-1) ^ ((n - 1) * (n - 2)) * (n : ℚ) ^ (n - 2) *
          rQ.resultant fQ.derivative rQ.natDegree fQ.derivative.natDegree := by
      have hrem_n : fQ.resultant fQ.derivative n (n - 1) =
          rQ.resultant fQ.derivative n fQ.derivative.natDegree := by
        simpa [hfdeg] using hrem_step
      rw [hrem_n]
      conv_lhs => rw [← hsub_deg]
      rw [resultant_add_left_deg rQ fQ.derivative rQ.natDegree fQ.derivative.natDegree
        (n - 2) le_rfl,
        coeff_natDegree, hf'_lead, hf'_deg]
    have hres_lhs : fQ.derivative.resultant fQ =
        (-1) ^ ((n - 1) * (n - 2)) * (n : ℚ) ^ (n - 2) *
          ((-1) ^ (2 * (n - 1)) * fQ.derivative.resultant rQ (n - 1) 2) := by
      rw [resultant_comm fQ.derivative fQ, hf'_deg, hfdeg, mul_comm (n - 1) n,
        (Nat.even_mul_pred_self n).neg_one_pow, one_mul, hrem',
        resultant_comm rQ fQ.derivative rQ.natDegree fQ.derivative.natDegree,
        hrQ_deg, hf'_deg]
    rw [hres_lhs]
    have hpar : (n - 1) * (n - 2) + 2 * (n - 1) = n * (n - 1) := by
      have h2n : n - 2 + 2 = n := by omega
      calc (n - 1) * (n - 2) + 2 * (n - 1) = (n - 1) * (n - 2 + 2) := by ring
        _ = n * (n - 1) := by rw [h2n, mul_comm]
    calc (-1 : ℚ) ^ ((n - 1) * (n - 2)) * (n : ℚ) ^ (n - 2) *
          ((-1 : ℚ) ^ (2 * (n - 1)) * fQ.derivative.resultant rQ (n - 1) 2)
        = (-1 : ℚ) ^ ((n - 1) * (n - 2) + 2 * (n - 1)) *
            ((n : ℚ) ^ (n - 2) * fQ.derivative.resultant rQ (n - 1) 2) := by rw [pow_add]; ring
      _ = (n : ℚ) ^ (n - 2) * fQ.derivative.resultant rQ := by
          rw [hpar, (Nat.even_mul_pred_self n).neg_one_pow, one_mul, hf'_deg, hrQ_deg]
  have hres2 : fQ.derivative.resultant rQ =
      leadR ^ (n - 1) * (fQ.derivative.eval γ₁ * fQ.derivative.eval γ₂) := by
    rw [resultant_eq_pow_mul_prod_eval fQ.derivative rQ hrQ_splits, hf'_deg, hrQ_deg, hrQ_lead,
      hrQ_roots, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton,
      (Even.mul_left even_two (n - 1)).neg_one_pow, one_mul]
  have heval1 : fQ.derivative.eval γ₁ = (n : ℚ) * γ₁ ^ (n - 1) := by
    simp only [hfderiv, γ₁, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    field_simp
    ring
  have heval2 : fQ.derivative.eval γ₂ =
      (n : ℚ) * γ₂ ^ (n - 1) - 2 * (b : ℚ) / ((n : ℚ) - 2) := by
    simp only [hfderiv, γ₂, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    field_simp
    ring
  have hdiscrQ : fQ.discr =
      (-1 : ℚ) ^ (n * (n - 1) / 2) *
        ((n : ℚ) ^ n * (c : ℚ) ^ (n - 1) +
          (-1 : ℚ) ^ n * 4 * ((n : ℚ) - 2) ^ (n - 2) * ((b : ℚ) / 2) ^ n) := by
    rw [discr_eq_neg_one_pow_mul_resultant_deriv hfmon, hres1, hres2, hfdeg,
      heval1, heval2]
    congr 1
    have hn1 : n - 1 + 1 = n := by omega
    have hn2 : n - 2 + 1 = n - 1 := by omega
    have hγ₂ : γ₂ = γ₁ * ((n : ℚ) / ((n : ℚ) - 2)) := by
      simp only [γ₁, γ₂]
      field_simp
    have hγ₁_sq : γ₁ ^ 2 = (c : ℚ) / (a : ℚ) := by
      simp only [γ₁]
      field_simp
      linear_combination hbQ
    have hγ₁_pow : (a : ℚ) ^ (n - 1) * (γ₁ ^ (n - 1)) ^ 2 = (c : ℚ) ^ (n - 1) := by
      rw [← pow_mul, mul_comm (n - 1) 2, pow_mul, hγ₁_sq, div_pow,
        mul_div_cancel₀ _ (pow_ne_zero _ haQ)]
    have hγ₁_n : (a : ℚ) ^ (n - 1) * γ₁ ^ (n - 1) * (-(b : ℚ)) =
        (-1 : ℚ) ^ n * 2 * ((b : ℚ) / 2) ^ n := by
      have hγ₁_b : (a : ℚ) * γ₁ = -((b : ℚ) / 2) := by simp only [γ₁]; field_simp
      calc (a : ℚ) ^ (n - 1) * γ₁ ^ (n - 1) * (-(b : ℚ))
          = ((a : ℚ) * γ₁) ^ (n - 1) * (2 * -((b : ℚ) / 2)) := by rw [mul_pow]; ring
        _ = 2 * (-((b : ℚ) / 2)) ^ (n - 1 + 1) := by rw [hγ₁_b, pow_succ]; ring
        _ = (-1 : ℚ) ^ n * 2 * ((b : ℚ) / 2) ^ n := by
            rw [hn1, neg_eq_neg_one_mul, mul_pow]; ring
    have hlead_pow : (n : ℚ) ^ (n - 2) * leadR ^ (n - 1) =
        (a : ℚ) ^ (n - 1) * ((n : ℚ) - 2) ^ (n - 1) / (n : ℚ) := by
      simp only [leadR, div_pow, mul_pow]
      have hsub_n : (n : ℚ) ^ (n - 1) = (n : ℚ) ^ (n - 2) * (n : ℚ) := by
        conv_lhs => rw [← hn2, pow_succ]
      rw [hsub_n]
      field_simp
    rw [← mul_assoc, hlead_pow, hγ₂, mul_pow]
    have hsub_n2 : ((n : ℚ) - 2) ^ (n - 1) = ((n : ℚ) - 2) ^ (n - 2) * ((n : ℚ) - 2) := by
      conv_lhs => rw [← hn2, pow_succ]
    have hcancel_n2 : ((n : ℚ) - 2) ^ (n - 1) * ((n : ℚ) / ((n : ℚ) - 2)) ^ (n - 1) =
        (n : ℚ) ^ (n - 1) := by
      rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hn2Q)]
    have hcancel_n2' : ((n : ℚ) - 2) ^ (n - 1) * (2 * (b : ℚ) / ((n : ℚ) - 2)) =
        ((n : ℚ) - 2) ^ (n - 2) * (2 * (b : ℚ)) := by
      rw [hsub_n2, mul_assoc, mul_div_cancel₀ _ hn2Q]
    calc (a : ℚ) ^ (n - 1) * ((n : ℚ) - 2) ^ (n - 1) / (n : ℚ) *
          ((n : ℚ) * γ₁ ^ (n - 1) *
            ((n : ℚ) * (γ₁ ^ (n - 1) * ((n : ℚ) / ((n : ℚ) - 2)) ^ (n - 1)) -
              2 * (b : ℚ) / ((n : ℚ) - 2)))
        = (a : ℚ) ^ (n - 1) * (γ₁ ^ (n - 1)) ^ 2 * (n : ℚ) *
              (((n : ℚ) - 2) ^ (n - 1) * ((n : ℚ) / ((n : ℚ) - 2)) ^ (n - 1)) -
            (a : ℚ) ^ (n - 1) * γ₁ ^ (n - 1) *
              (((n : ℚ) - 2) ^ (n - 1) * (2 * (b : ℚ) / ((n : ℚ) - 2))) := by
          field_simp
      _ = (n : ℚ) ^ (n - 1 + 1) * ((a : ℚ) ^ (n - 1) * (γ₁ ^ (n - 1)) ^ 2) +
            2 * ((n : ℚ) - 2) ^ (n - 2) *
              ((a : ℚ) ^ (n - 1) * γ₁ ^ (n - 1) * (-(b : ℚ))) := by
          rw [hcancel_n2, hcancel_n2', pow_succ]; ring
      _ = (n : ℚ) ^ n * (c : ℚ) ^ (n - 1) +
            (-1 : ℚ) ^ n * 4 * ((n : ℚ) - 2) ^ (n - 2) * ((b : ℚ) / 2) ^ n := by
          rw [hn1, hγ₁_pow, hγ₁_n]; ring
  have hmap_discr : ((quadrinomial a b c n).discr : ℚ) = fQ.discr := by
    simpa [fQ] using ((monic_quadrinomial a b c hn).discr_map (algebraMap ℤ ℚ)).symm
  rw [hmap_discr, hdiscrQ]
  push_cast
  rw [hb2Q]

/-- **Lemma 2.2(1) (repaired)**: for `f(x) = x^n + a x^2 + b x + c ∈ ℤ[x]` with `n ≥ 3` and
`b^2 = 4 a c`, the discriminant of `f` is
`D_f = (-1)^{n (n - 1) / 2} (n^n c^{n - 1} + (-1)^n 4 (n - 2)^{n - 2} (b / 2)^n)`. -/
theorem discr_quadrinomial (a b c : ℤ) {n : ℕ} (hn : 3 ≤ n) (hb : b ^ 2 = 4 * a * c) :
    (quadrinomial a b c n).discr =
      (-1) ^ (n * (n - 1) / 2) *
        ((n : ℤ) ^ n * c ^ (n - 1) +
          (-1) ^ n * 4 * ((n - 2 : ℤ) ^ (n - 2)) * (b / 2) ^ n) := by
  by_cases ha : a = 0
  · subst ha
    have hb0 : b = 0 := by nlinarith
    subst hb0
    have hfq : quadrinomial 0 0 c n = X ^ n - C (-c) := by
      simp [quadrinomial, sub_eq_add_neg]
    rw [hfq, discr_X_pow_sub_C]
    simp [zero_pow (by omega : n ≠ 0), mul_assoc]
  · exact Int.cast_injective (α := ℚ) (discr_quadrinomial_rat_of_ne_zero hn ha hb)

/-- The cleared-denominator integer numerator of
`(2 * a * (n - 2)) ^ n * f(-n * b / (2 * a * (n - 2)))` for `f = quadrinomial a b c n`. -/
@[expose] def quadrinomialEvalNum (a b c : ℤ) (n : ℕ) : ℤ :=
  (-n * b) ^ n + a * (-n * b) ^ 2 * (2 * a * (n - 2)) ^ (n - 2) +
    b * (-n * b) * (2 * a * (n - 2)) ^ (n - 1) + c * (2 * a * (n - 2)) ^ n

/-- Unfolding lemma for `quadrinomialEvalNum`. -/
theorem quadrinomialEvalNum_def (a b c : ℤ) (n : ℕ) :
    quadrinomialEvalNum a b c n =
      (-n * b) ^ n + a * (-n * b) ^ 2 * (2 * a * (n - 2)) ^ (n - 2) +
        b * (-n * b) * (2 * a * (n - 2)) ^ (n - 1) + c * (2 * a * (n - 2)) ^ n :=
  rfl

/-- Relation between `quadrinomialEvalNum` and the rational evaluation
`f(-n * b / (2 * a * (n - 2)))`. -/
theorem cast_quadrinomialEvalNum_eq (a b c : ℤ) {n : ℕ} (hn : 3 ≤ n)
    (ha : a ≠ 0) (hn2 : (n : ℚ) - 2 ≠ 0) :
    (quadrinomialEvalNum a b c n : ℚ) =
      (2 * (a : ℚ) * ((n : ℚ) - 2)) ^ n *
        ((quadrinomial a b c n).map (algebraMap ℤ ℚ)).eval
          (-(n : ℚ) * b / (2 * a * (n - 2))) := by
  have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hden : 2 * (a : ℚ) * ((n : ℚ) - 2) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero haQ) hn2
  have hn1 : n - 1 + 1 = n := by omega
  have hn2' : n - 2 + 2 = n := by omega
  have hpow2 : (2 * (a : ℚ) * ((n : ℚ) - 2)) ^ n =
      (2 * (a : ℚ) * ((n : ℚ) - 2)) ^ (n - 2) * (2 * (a : ℚ) * ((n : ℚ) - 2)) ^ 2 := by
    rw [← pow_add, hn2']
  have hpow1 : (2 * (a : ℚ) * ((n : ℚ) - 2)) ^ n =
      (2 * (a : ℚ) * ((n : ℚ) - 2)) ^ (n - 1) * (2 * (a : ℚ) * ((n : ℚ) - 2)) := by
    rw [← pow_succ, hn1]
  simp only [quadrinomialEvalNum, map_quadrinomial, eq_intCast, eval_add, eval_mul, eval_C,
    eval_pow, eval_X, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_natCast,
    Int.cast_ofNat]
  rw [div_pow, div_pow, mul_add, mul_add, mul_add]
  have ht2 : (2 * (a : ℚ) * ((n : ℚ) - 2)) ^ n *
      ((a : ℚ) * ((-(n : ℚ) * b) ^ 2 / (2 * a * (n - 2)) ^ 2)) =
      (a : ℚ) * (-(n : ℚ) * b) ^ 2 * (2 * a * (n - 2)) ^ (n - 2) := by
    rw [hpow2]; field_simp
  have ht1 : (2 * (a : ℚ) * ((n : ℚ) - 2)) ^ n *
      ((b : ℚ) * (-(n : ℚ) * b / (2 * a * (n - 2)))) =
      (b : ℚ) * (-(n : ℚ) * b) * (2 * a * (n - 2)) ^ (n - 1) := by
    rw [hpow1]; field_simp
  rw [ht2, ht1, mul_div_cancel₀ _ (pow_ne_zero n hden)]
  push_cast; ring

/-- Exact integer identity linking `quadrinomialEvalNum` and `(quadrinomial a b c n).discr` when
`n ≥ 3` and `b^2 = 4 a c`. -/
theorem c_pow_mul_quadrinomialEvalNum_eq (a b c : ℤ) {n : ℕ} (hn : 3 ≤ n)
    (hb : b ^ 2 = 4 * a * c) :
    c ^ (n - 1) * quadrinomialEvalNum a b c n =
      (-1) ^ (n * (n - 1) / 2) * (-b) ^ n * (quadrinomial a b c n).discr := by
  have hb_even : Even b :=
    (Int.even_pow.mp ⟨2 * a * c, by rw [hb]; ring⟩).1
  obtain ⟨bk, hbk⟩ := hb_even
  have hb2 : (b / 2) * 2 = b := by omega
  have hu : (b / 2) ^ 2 = a * c := by
    have h4 : 4 * (b / 2) ^ 2 = 4 * a * c := by rw [← hb]; (conv_rhs => rw [← hb2]); ring
    linarith
  have hn1 : n - 1 + 1 = n := by omega
  have hn2 : n - 2 + 1 = n - 1 := by omega
  have hn2' : n - 2 + 2 = n := by omega
  have htail :
      a * (-n * b) ^ 2 * (2 * a * (n - 2)) ^ (n - 2) +
        b * (-n * b) * (2 * a * (n - 2)) ^ (n - 1) + c * (2 * a * (n - 2)) ^ n =
      4 * c * (2 * a) ^ n * ((n - 2 : ℤ) ^ (n - 2)) := by
    have hp1 : (2 * a * ((n : ℤ) - 2)) ^ (n - 1) =
        (2 * a) ^ (n - 1) * ((n - 2 : ℤ) ^ (n - 2)) * ((n : ℤ) - 2) := by
      rw [mul_pow, ← hn2, pow_succ]; ring
    have hp2 : (2 * a * ((n : ℤ) - 2)) ^ (n - 2) =
        (2 * a) ^ (n - 2) * ((n - 2 : ℤ) ^ (n - 2)) := by
      rw [mul_pow]
    have hp_n2 : ((n - 2 : ℤ) ^ n) = ((n - 2 : ℤ) ^ (n - 2)) * ((n : ℤ) - 2) ^ 2 := by
      rw [← pow_add, hn2']
    have hpow_a : (2 * a) ^ n = (2 * a) ^ (n - 2) * (2 * a) ^ 2 := by
      rw [← pow_add, hn2']
    have hp0 : (2 * a * ((n : ℤ) - 2)) ^ n =
        (2 * a) ^ (n - 2) * (2 * a) ^ 2 * ((n - 2 : ℤ) ^ (n - 2)) * ((n : ℤ) - 2) ^ 2 := by
      rw [mul_pow, hp_n2, hpow_a]; ring
    calc a * (-n * b) ^ 2 * (2 * a * (n - 2)) ^ (n - 2) +
          b * (-n * b) * (2 * a * (n - 2)) ^ (n - 1) + c * (2 * a * (n - 2)) ^ n
        = a * (-n * b) ^ 2 * ((2 * a) ^ (n - 2) * ((n - 2 : ℤ) ^ (n - 2))) +
            b * (-n * b) * ((2 * a) ^ (n - 1) * ((n - 2 : ℤ) ^ (n - 2)) * ((n : ℤ) - 2)) +
            c * ((2 * a) ^ (n - 2) * (2 * a) ^ 2 * ((n - 2 : ℤ) ^ (n - 2)) *
              ((n : ℤ) - 2) ^ 2) := by
          rw [hp1, hp2, hp0]
      _ = (2 * a) ^ (n - 2) * ((n - 2 : ℤ) ^ (n - 2)) *
            (a * (n : ℤ) ^ 2 * b ^ 2 - (n : ℤ) * b ^ 2 * (2 * a) * ((n : ℤ) - 2) +
              c * (2 * a) ^ 2 * ((n : ℤ) - 2) ^ 2) := by
          rw [← hn2, pow_succ]; ring
      _ = (2 * a) ^ (n - 2) * ((n - 2 : ℤ) ^ (n - 2)) *
            (c * (2 * a) ^ 2 *
              ((n : ℤ) ^ 2 - 2 * (n : ℤ) * ((n : ℤ) - 2) + ((n : ℤ) - 2) ^ 2)) := by
          linear_combination ((2 * a) ^ (n - 2) * ((n - 2 : ℤ) ^ (n - 2)) *
            (a * (n : ℤ) ^ 2 - (n : ℤ) * (2 * a) * ((n : ℤ) - 2))) * hb
      _ = 4 * c * ((2 * a) ^ (n - 2) * (2 * a) ^ 2) * ((n - 2 : ℤ) ^ (n - 2)) := by ring
      _ = 4 * c * (2 * a) ^ n * ((n - 2 : ℤ) ^ (n - 2)) := by rw [← hpow_a]
  have hsign_sq : ((-1 : ℤ) ^ (n * (n - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have heval_eq : quadrinomialEvalNum a b c n =
      (-n * b) ^ n + 4 * c * (2 * a) ^ n * ((n - 2 : ℤ) ^ (n - 2)) := by
    rw [quadrinomialEvalNum, ← htail]; ring
  rw [heval_eq, discr_quadrinomial a b c hn hb]
  have h1 : c ^ (n - 1) * (-n * b) ^ n = (-b) ^ n * ((n : ℤ) ^ n * c ^ (n - 1)) := by
    rw [show (-n * b : ℤ) = (n : ℤ) * (-b) by ring, mul_pow]; ring
  have h2 : c ^ (n - 1) * (4 * c * (2 * a) ^ n * ((n - 2 : ℤ) ^ (n - 2))) =
      (-b) ^ n * ((-1) ^ n * 4 * ((n - 2 : ℤ) ^ (n - 2)) * (b / 2) ^ n) := by
    have hac : c ^ n * (2 * a) ^ n = 2 ^ n * (b / 2) ^ (2 * n) := by
      calc c ^ n * (2 * a) ^ n = (2 * (a * c)) ^ n := by rw [← mul_pow]; congr 1; ring
        _ = (2 * (b / 2) ^ 2) ^ n := by rw [hu]
        _ = 2 ^ n * (b / 2) ^ (2 * n) := by rw [mul_pow, ← pow_mul, mul_comm 2 n]
    have hb_eq : (-b) ^ n * ((-1) ^ n * (b / 2) ^ n) = 2 ^ n * (b / 2) ^ (2 * n) := by
      rw [show -b = (-1) * 2 * (b / 2) by omega, mul_pow, mul_pow]
      calc ((-1 : ℤ) ^ n * 2 ^ n * (b / 2) ^ n) * ((-1) ^ n * (b / 2) ^ n)
          = ((-1 : ℤ) ^ n) ^ 2 * 2 ^ n * ((b / 2) ^ n) ^ 2 := by ring
        _ = 2 ^ n * (b / 2) ^ (2 * n) := by
            rw [← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow, one_mul, ← pow_mul,
              mul_comm n 2]
    calc c ^ (n - 1) * (4 * c * (2 * a) ^ n * ((n - 2 : ℤ) ^ (n - 2)))
        = 4 * ((n - 2 : ℤ) ^ (n - 2)) * (c ^ (n - 1 + 1) * (2 * a) ^ n) := by
          rw [pow_succ]; ring
      _ = 4 * ((n - 2 : ℤ) ^ (n - 2)) * (2 ^ n * (b / 2) ^ (2 * n)) := by rw [hn1, hac]
      _ = (-b) ^ n * ((-1) ^ n * 4 * ((n - 2 : ℤ) ^ (n - 2)) * (b / 2) ^ n) := by
          rw [← hb_eq]; ring
  calc c ^ (n - 1) * ((-n * b) ^ n + 4 * c * (2 * a) ^ n * ((n - 2 : ℤ) ^ (n - 2)))
      = ((-1 : ℤ) ^ (n * (n - 1) / 2)) ^ 2 * ((-b) ^ n * ((n : ℤ) ^ n * c ^ (n - 1) +
          (-1) ^ n * 4 * ((n - 2 : ℤ) ^ (n - 2)) * (b / 2) ^ n)) := by
        rw [hsign_sq, one_mul, mul_add, h1, h2, ← mul_add]
    _ = _ := by ring

/-- **Lemma 2.2(2)**: for a prime `p ∤ b * (n - 2)` with `n ≥ 3` and `b^2 = 4 a c`,
`p^2 ∣ D_f` if and only if `p^2 ∣ quadrinomialEvalNum a b c n` (equivalently
`f(-n * b / (2 * a * (n - 2))) ≡ 0 (mod p^2)`). -/
theorem dvd_sq_discr_quadrinomial_iff {p : ℕ} [Fact p.Prime] {a b c : ℤ} {n : ℕ}
    (hn : 3 ≤ n) (hb : b ^ 2 = 4 * a * c) (hp : ¬ (p : ℤ) ∣ b * (n - 2)) :
    (p : ℤ) ^ 2 ∣ (quadrinomial a b c n).discr ↔
      (p : ℤ) ^ 2 ∣ quadrinomialEvalNum a b c n := by
  have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have hpb : ¬ (p : ℤ) ∣ b := fun h => hp (dvd_mul_of_dvd_left h _)
  have hpc : ¬ (p : ℤ) ∣ c := fun h =>
    hpb (hp_prime.dvd_of_dvd_pow (n := 2) (by rw [hb]; exact dvd_mul_of_dvd_right h _))
  have hpc_pow : IsCoprime ((p : ℤ) ^ 2) (c ^ (n - 1)) :=
    (hp_prime.coprime_iff_not_dvd.mpr hpc).pow
  have hpb_pow : IsCoprime ((p : ℤ) ^ 2) ((-b) ^ n) :=
    (hp_prime.coprime_iff_not_dvd.mpr (fun h => hpb (dvd_neg.mp h))).pow
  have hsign : IsUnit ((-1 : ℤ) ^ (n * (n - 1) / 2)) := isUnit_one.neg.pow _
  have hid := c_pow_mul_quadrinomialEvalNum_eq a b c hn hb
  constructor
  · intro hd
    exact hpc_pow.dvd_of_dvd_mul_left (hid ▸ dvd_mul_of_dvd_right hd _)
  · intro he
    have hmul : (p : ℤ) ^ 2 ∣ (-1) ^ (n * (n - 1) / 2) * (-b) ^ n *
        (quadrinomial a b c n).discr := hid ▸ dvd_mul_of_dvd_right he _
    rw [mul_assoc] at hmul
    exact hpb_pow.dvd_of_dvd_mul_left (hsign.dvd_mul_left.mp hmul)

/-- **Lemma 2.2(2) (congruence form)**: for a prime `p ∤ b * (n - 2)` with `n ≥ 3` and
`b^2 = 4 a c`, `p^2 ∣ D_f` if and only if `f(-n * b / (2 * a * (n - 2))) ≡ 0 (mod p^2)` in
`ZMod (p ^ 2)`. -/
theorem dvd_sq_discr_quadrinomial_iff_eval_zmod {p : ℕ} [Fact p.Prime] {a b c : ℤ} {n : ℕ}
    (hn : 3 ≤ n) (hb : b ^ 2 = 4 * a * c) (hp : ¬ (p : ℤ) ∣ b * (n - 2)) :
    (p : ℤ) ^ 2 ∣ (quadrinomial a b c n).discr ↔
      ((quadrinomial a b c n).map (Int.castRingHom (ZMod (p ^ 2)))).eval
        (-(n : ZMod (p ^ 2)) * (b : ZMod (p ^ 2)) *
          (2 * (a : ZMod (p ^ 2)) * ((n : ZMod (p ^ 2)) - 2))⁻¹) = 0 := by
  have hp_nat : p.Prime := Fact.out
  have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_nat
  have hpb : ¬ (p : ℤ) ∣ b := fun h => hp (dvd_mul_of_dvd_left h _)
  have hpn2 : ¬ (p : ℤ) ∣ (n : ℤ) - 2 := fun h => hp (dvd_mul_of_dvd_right h _)
  have h2b : (2 : ℤ) ∣ b :=
    (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow (n := 2) ⟨2 * a * c, by rw [hb]; ring⟩
  have hp2 : ¬ (p : ℤ) ∣ 2 := fun h => hpb (dvd_trans h h2b)
  have hpa : ¬ (p : ℤ) ∣ a := fun h => hpb (hp_prime.dvd_of_dvd_pow (n := 2)
    (by rw [hb]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h 4) c))
  set d : ℤ := 2 * a * ((n : ℤ) - 2)
  have hpd : ¬ (p : ℤ) ∣ d := fun h => by
    rcases hp_prime.dvd_or_dvd h with h2a | hn2
    · rcases hp_prime.dvd_or_dvd h2a with h2 | ha
      · exact hp2 h2
      · exact hpa ha
    · exact hpn2 hn2
  set m : ℕ := p ^ 2
  have hm_pos : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr (pow_pos hp_nat.pos 2)
  set k : ℕ := (d % (m : ℤ)).toNat
  have hk_cast : (k : ℤ) = d % (m : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg d hm_pos.ne')
  have hpk : ¬ p ∣ k := by
    rintro ⟨q, hq⟩
    apply hpd
    have hk_dvd : (p : ℤ) ∣ d % (m : ℤ) := ⟨q, by rw [← hk_cast, hq]; push_cast; ring⟩
    have hm_dvd : (p : ℤ) ∣ (m : ℤ) := ⟨p, by push_cast [m]; ring⟩
    rw [← Int.mul_ediv_add_emod d (m : ℤ)]
    exact dvd_add (dvd_mul_of_dvd_left hm_dvd _) hk_dvd
  have hk_cop : Nat.Coprime k m := (hp_nat.coprime_iff_not_dvd.mpr hpk).symm.pow_right 2
  have hk_zmod : (k : ZMod m) = (d : ZMod m) := by
    rw [← ZMod.intCast_mod d m, ← hk_cast, Int.cast_natCast]
  set u : ZMod m := 2 * (a : ZMod m) * ((n : ZMod m) - 2)
  have hu_eq : (d : ZMod m) = u := by simp only [d, u]; push_cast; rfl
  have hu_unit : IsUnit u := by
    rw [← hu_eq, ← hk_zmod]
    exact (ZMod.isUnit_iff_coprime k m).mpr hk_cop
  have hu_inv : u * u⁻¹ = 1 := by
    rw [← hu_eq, ← hk_zmod]
    exact ZMod.coe_mul_inv_eq_one k hk_cop
  set x : ZMod m := -(n : ZMod m) * (b : ZMod m) * u⁻¹
  have hux : u * x = -(n : ZMod m) * (b : ZMod m) := by
    calc u * x = -(n : ZMod m) * (b : ZMod m) * (u * u⁻¹) := by ring
      _ = -(n : ZMod m) * (b : ZMod m) := by rw [hu_inv, mul_one]
  have hn1 : n - 1 + 1 = n := by omega
  have hn2' : n - 2 + 2 = n := by omega
  have hpow2 : u ^ n = u ^ (n - 2) * u ^ 2 := by rw [← pow_add, hn2']
  have hpow1 : u ^ n = u ^ (n - 1) * u := by rw [← pow_succ, hn1]
  have heval_mul :
      u ^ n * ((quadrinomial a b c n).map (Int.castRingHom (ZMod m))).eval x =
        (quadrinomialEvalNum a b c n : ZMod m) := by
    rw [eval_map, eval_quadrinomial, mul_add, mul_add, mul_add]
    have ht0 : u ^ n * x ^ n = (-(n : ZMod m) * (b : ZMod m)) ^ n := by rw [← mul_pow, hux]
    have ht2 : u ^ n * ((a : ZMod m) * x ^ 2) =
        (a : ZMod m) * (-(n : ZMod m) * (b : ZMod m)) ^ 2 * u ^ (n - 2) := by
      calc u ^ n * ((a : ZMod m) * x ^ 2)
          = (a : ZMod m) * (u * x) ^ 2 * u ^ (n - 2) := by rw [hpow2]; ring
        _ = _ := by rw [hux]
    have ht1 : u ^ n * ((b : ZMod m) * x) =
        (b : ZMod m) * (-(n : ZMod m) * (b : ZMod m)) * u ^ (n - 1) := by
      calc u ^ n * ((b : ZMod m) * x)
          = (b : ZMod m) * (u * x) * u ^ (n - 1) := by rw [hpow1]; ring
        _ = _ := by rw [hux]
    rw [ht0, ht2, ht1]
    simp only [quadrinomialEvalNum, ← hu_eq]
    push_cast [d]
    ring
  rw [dvd_sq_discr_quadrinomial_iff hn hb hp, show (p : ℤ) ^ 2 =
    ((m : ℕ) : ℤ) by push_cast [m]; rfl,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← heval_mul]
  exact (hu_unit.pow n).mul_right_eq_zero

end Papers.arxiv_2303_03138
