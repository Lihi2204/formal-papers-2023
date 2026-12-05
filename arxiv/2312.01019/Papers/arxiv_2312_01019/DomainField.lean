module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suk-Geun Hwang, Woo Jeon, Ki-Bong Nam, Tung
   T. Nguyen, "A Note on Finite Number Rings", arXiv:2312.01019,
   https://arxiv.org/abs/2312.01019v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Suk-Geun Hwang, Woo Jeon, Ki-Bong Nam,
and Tung T. Nguyen, "A Note on Finite Number Rings", arXiv:2312.01019 (v1),
https://arxiv.org/abs/2312.01019v1. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2312_01019/README.md.
-/

public import Mathlib.Data.ZMod.QuotientRing
public import Papers.arxiv_2312_01019.Defs

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.NumberTheory.SumTwoSquares

/-!
# Integral Domains, Fields, and Gaussian Integers over `ℤ_n`

Integral domain and field characterizations for finite commutative rings and the finite number
rings `ℤ_n[r^{1/m}]`, Chinese Remainder Theorem prime-power decomposition of `ℤ_n[r^{1/m}]`, and
the Pythagorean prime classification of when the modular Gaussian integers `ℤ_p[i]` form a field,
following Hwang, Jeon, Nam, and Nguyen, *A Note on Finite Number Rings* (`arXiv:2312.01019v1`).

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_2312_01019`:

- **Finite commutative domains and fields**:
  `isDomain_iff_isField_of_finite`, `RadicalExtension.isDomain_iff_isField`.
- **Chinese Remainder Theorem prime-power decomposition**:
  `FiniteNumberRing.ringEquivPiPrimeFactors`,
  `FiniteNumberRing.ringEquivPiPrimeFactors_apply_coeff`,
  `FiniteNumberRing.ringEquivPiPrimeFactors_rad`,
  `FiniteNumberRing.cast_ringEquivPiPrimeFactors_symm_coeff`.
- **Modulus primality, polynomial reducibility, and field criteria**:
  `FiniteNumberRing.not_isDomain_of_not_prime`,
  `FiniteNumberRing.not_isDomain_of_not_irreducible`,
  `FiniteNumberRing.not_isDomain_of_exists_mul_eq`,
  `FiniteNumberRing.isField_iff_prime_and_irreducible`,
  `FiniteNumberRing.isDomain_iff_prime_and_irreducible`.
- **Pythagorean primes and modular Gaussian integers**:
  `IsPythagoreanPrime`, `isPythagoreanPrime_def`,
  `isPythagoreanPrime_iff_eq_two_or_mod_four`,
  `GaussianZMod.isField_iff_not_isPythagoreanPrime`,
  `GaussianZMod.not_isField_five`, `GaussianZMod.three_add_four_i_mul_conj_eq_zero`,
  `GaussianZMod.X_sq_add_one_factor_five`, `GaussianZMod.isField_three`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.01019v1`):

- Section 2, `\label{lem:finite_ring}` (lines 191–198):
  `isDomain_iff_isField_of_finite`, `RadicalExtension.isDomain_iff_isField`.
- Section 2, Chinese Remainder Theorem decomposition (lines 200–203):
  `FiniteNumberRing.ringEquivPiPrimeFactors`,
  `FiniteNumberRing.ringEquivPiPrimeFactors_apply_coeff`,
  `FiniteNumberRing.ringEquivPiPrimeFactors_rad`,
  `FiniteNumberRing.cast_ringEquivPiPrimeFactors_symm_coeff`.
- Section 2, `\label{prop:n_is_prime}` (lines 205–210):
  `FiniteNumberRing.not_isDomain_of_not_prime`.
- Section 2, `\label{prop:factorization}` (lines 211–220):
  `FiniteNumberRing.not_isDomain_of_not_irreducible`,
  `FiniteNumberRing.not_isDomain_of_exists_mul_eq`.
- Section 2, `\label{thm:fields_condition}` (lines 222–238):
  `FiniteNumberRing.isField_iff_prime_and_irreducible`,
  `FiniteNumberRing.isDomain_iff_prime_and_irreducible`.
- Subsection 2.3, Pythagorean primes, Proposition 7, and Example 2.1 (lines 444–463):
  `IsPythagoreanPrime`, `isPythagoreanPrime_def`,
  `isPythagoreanPrime_iff_eq_two_or_mod_four`,
  `GaussianZMod.isField_iff_not_isPythagoreanPrime`,
  `GaussianZMod.not_isField_five`, `GaussianZMod.three_add_four_i_mul_conj_eq_zero`,
  `GaussianZMod.X_sq_add_one_factor_five`, `GaussianZMod.isField_three`.

## Formalization notes

- In `\label{prop:factorization}` (`main.tex` line 212), the inline parenthetical writes
  `deg(f) > 1` and `deg(g) > 1` when unpacking reducibility of `x^m - r`, whereas a non-constant
  factorization of a monic polynomial has factors of degree `≥ 1` (for instance `m = 2`, where
  reducible quadratic polynomials factor into two linear polynomials of degree `1`). We prove both
  the general reducibility statement `FiniteNumberRing.not_isDomain_of_not_irreducible` and the
  generalized explicit factorization statement `FiniteNumberRing.not_isDomain_of_exists_mul_eq`
  under `1 ≤ f.natDegree` and `1 ≤ g.natDegree`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_01019

open Polynomial

/-! ### Finite commutative integral domains and fields -/

/-- A finite commutative ring is an integral domain if and only if it is a field: left
multiplication by any nonzero element is injective by cancellation, hence surjective by
finiteness, yielding a multiplicative inverse. -/
theorem isDomain_iff_isField_of_finite {R : Type*} [CommRing R] [Finite R] :
    IsDomain R ↔ IsField R := by
  constructor
  · intro hdom
    refine
      { exists_pair_ne := hdom.exists_pair_ne
        mul_comm := mul_comm
        mul_inv_cancel := fun {a} ha ↦ ?_ }
    have hinj : Function.Injective (fun x : R ↦ a * x) := mul_right_injective₀ ha
    have hsurj : Function.Surjective (fun x : R ↦ a * x) :=
      Finite.injective_iff_surjective.mp hinj
    exact hsurj 1
  · exact IsField.isDomain

namespace RadicalExtension

/-- Over a finite commutative base ring `R`, the radical extension `RadicalExtension R m r` is an
integral domain if and only if it is a field. -/
@[simp]
theorem isDomain_iff_isField {R : Type*} [CommRing R] [Finite R] {m : ℕ} {r : R} :
    IsDomain (RadicalExtension R m r) ↔ IsField (RadicalExtension R m r) :=
  isDomain_iff_isField_of_finite

end RadicalExtension

/-! ### Chinese Remainder Decomposition and Domain/Field Criteria for `ℤ_n[r^{1/m}]` -/

namespace FiniteNumberRing

section ChineseRemainder

variable {n m : ℕ} [NeZero n]

private lemma zmodEquivPi_eq_cast (x : ZMod n) (p : n.primeFactors) :
    ZMod.equivPi n (NeZero.ne n) x p = ZMod.cast x := by
  have hdvd : (p : ℕ) ^ n.factorization (p : ℕ) ∣ n := by
    have hprod := Nat.prod_primeFactors_coe_pow_factorization (NeZero.ne n)
    have hdvd_prod :
        (p : ℕ) ^ n.factorization (p : ℕ) ∣
          ∏ q : n.primeFactors, (q : ℕ) ^ n.factorization (q : ℕ) :=
      Finset.dvd_prod_of_mem (fun q : n.primeFactors ↦ (q : ℕ) ^ n.factorization (q : ℕ))
        (Finset.mem_univ p)
    rwa [← hprod] at hdvd_prod
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast]
  simp only [Pi.intCast_apply, ZMod.cast_intCast hdvd]

/-- Chinese Remainder Theorem decomposition of the finite number ring `ℤ_n[r^{1/m}]` into the
product of prime-power finite number rings `∏_{p ∈ n.primeFactors} ℤ_{p^{v_p(n)}}[r^{1/m}]`. -/
noncomputable def ringEquivPiPrimeFactors (r : ZMod n) :
    FiniteNumberRing n m r ≃+*
      ∀ p : n.primeFactors,
        FiniteNumberRing ((p : ℕ) ^ n.factorization (p : ℕ)) m (ZMod.cast r) :=
  (RadicalExtension.mapRingEquiv (ZMod.equivPi n (NeZero.ne n))
      (funext (zmodEquivPi_eq_cast r))).trans
    RadicalExtension.piRingEquiv

/-- Coefficient evaluation of `ringEquivPiPrimeFactors` at a prime factor `p` of `n` and degree
index `i` reduces modulo `p ^ v_p(n)`. -/
@[simp]
theorem ringEquivPiPrimeFactors_apply_coeff (r : ZMod n) (a : FiniteNumberRing n m r)
    (p : n.primeFactors) (i : Fin m) :
    (ringEquivPiPrimeFactors (m := m) r a p).coeff i = ZMod.cast (a.coeff i) := by
  simp only [ringEquivPiPrimeFactors, RingEquiv.trans_apply,
    RadicalExtension.piRingEquiv_apply_coeff, RadicalExtension.coeff_mapRingEquiv,
    zmodEquivPi_eq_cast]

/-- Each prime-power component of `ringEquivPiPrimeFactors` sends the radical generator `rad` to
`rad`. -/
@[simp]
theorem ringEquivPiPrimeFactors_rad (r : ZMod n) (p : n.primeFactors) :
    ringEquivPiPrimeFactors (m := m) r (RadicalExtension.rad : FiniteNumberRing n m r) p =
      RadicalExtension.rad := by
  simp only [ringEquivPiPrimeFactors, RingEquiv.trans_apply, RadicalExtension.mapRingEquiv_rad,
    RadicalExtension.piRingEquiv_rad]

/-- Reducing the `i`-th coefficient of `(ringEquivPiPrimeFactors r).symm f` modulo `p ^ v_p(n)`
recovers `(f p).coeff i`. -/
@[simp]
theorem cast_ringEquivPiPrimeFactors_symm_coeff (r : ZMod n)
    (f : ∀ p : n.primeFactors,
      FiniteNumberRing ((p : ℕ) ^ n.factorization (p : ℕ)) m (ZMod.cast r))
    (p : n.primeFactors) (i : Fin m) :
    (ZMod.cast (((ringEquivPiPrimeFactors (m := m) r).symm f).coeff i) :
        ZMod ((p : ℕ) ^ n.factorization (p : ℕ))) =
      (f p).coeff i := by
  have h := ringEquivPiPrimeFactors_apply_coeff (m := m) r
    ((ringEquivPiPrimeFactors (m := m) r).symm f) p i
  rw [RingEquiv.apply_symm_apply] at h
  exact h.symm

end ChineseRemainder

section DomainAndField

variable {n m : ℕ} [NeZero n] [NeZero m] {r : ZMod n}

private lemma zmod_not_isDomain_of_not_prime (hnp : ¬ n.Prime) : ¬ IsDomain (ZMod n) := by
  intro hdom
  exact hnp (CharP.char_is_prime (ZMod n) n)

/-- If the modulus `n` is not prime, then `ℤ_n[r^{1/m}]` is not an integral domain. -/
theorem not_isDomain_of_not_prime (hnp : ¬ n.Prime) :
    ¬ IsDomain (FiniteNumberRing n m r) := by
  intro hdom
  let φ := algebraMap (ZMod n) (FiniteNumberRing n m r)
  have hinj : Function.Injective φ := RadicalExtension.algebraMap_injective
  have hdom_zmod : IsDomain (ZMod n) :=
    (isDomain_iff_noZeroDivisors_and_nontrivial (ZMod n)).mpr
      ⟨{ eq_zero_or_eq_zero_of_mul_eq_zero := fun {a b} hab ↦ by
          have h0 : φ a * φ b = 0 := by rw [← map_mul, hab, map_zero]
          rcases mul_eq_zero.mp h0 with ha | hb
          · left; exact hinj (ha.trans (map_zero φ).symm)
          · right; exact hinj (hb.trans (map_zero φ).symm) },
       ⟨0, 1, fun h01 ↦ zero_ne_one (by simpa only [map_zero, map_one] using congrArg φ h01)⟩⟩
  exact zmod_not_isDomain_of_not_prime hnp hdom_zmod

/-- If `X ^ m - C r` is not irreducible over `ℤ_n`, then `ℤ_n[r^{1/m}]` is not an integral
domain. -/
theorem not_isDomain_of_not_irreducible (hred : ¬ Irreducible (X ^ m - C r)) :
    ¬ IsDomain (FiniteNumberRing n m r) := by
  by_cases hp : n.Prime
  · have hfact : Fact n.Prime := ⟨hp⟩
    intro hdom
    have hfield_ext : IsField (FiniteNumberRing n m r) :=
      RadicalExtension.isDomain_iff_isField.mp hdom
    let e := RadicalExtension.algEquivAdjoinRoot (R := ZMod n) (m := m) (r := r)
    have hfield_adj : IsField (AdjoinRoot (X ^ m - C r)) :=
      e.toMulEquiv.isField_congr.mp hfield_ext
    exact hred (AdjoinRoot.isField_iff_irreducible.mp hfield_adj)
  · exact not_isDomain_of_not_prime hp

/-- If `X ^ m - C r` factors over `ℤ_n` as a product `f * g` of two polynomials of positive
degree, then `ℤ_n[r^{1/m}]` is not an integral domain. -/
theorem not_isDomain_of_exists_mul_eq {f g : Polynomial (ZMod n)}
    (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) (hfg : X ^ m - C r = f * g) :
    ¬ IsDomain (FiniteNumberRing n m r) := by
  by_cases hp : n.Prime
  · have hfact : Fact n.Prime := ⟨hp⟩
    apply not_isDomain_of_not_irreducible
    intro hirr
    rcases hirr.isUnit_or_isUnit hfg with huf | hug
    · have hdf : f.natDegree = 0 := natDegree_eq_zero_of_isUnit huf
      omega
    · have hdg : g.natDegree = 0 := natDegree_eq_zero_of_isUnit hug
      omega
  · exact not_isDomain_of_not_prime hp

/-- The finite number ring `ℤ_n[r^{1/m}]` is a field if and only if `n` is prime and the defining
polynomial `X ^ m - C r` is irreducible in `(ℤ_n)[X]`. -/
theorem isField_iff_prime_and_irreducible :
    IsField (FiniteNumberRing n m r) ↔ n.Prime ∧ Irreducible (X ^ m - C r) := by
  constructor
  · intro hfield
    have hdom : IsDomain (FiniteNumberRing n m r) := hfield.isDomain
    have hp : n.Prime := by
      by_contra hnp
      exact not_isDomain_of_not_prime hnp hdom
    have hirr : Irreducible (X ^ m - C r) := by
      by_contra hred
      exact not_isDomain_of_not_irreducible hred hdom
    exact ⟨hp, hirr⟩
  · rintro ⟨hp, hirr⟩
    have hfact : Fact n.Prime := ⟨hp⟩
    have hfield_adj : IsField (AdjoinRoot (X ^ m - C r)) :=
      AdjoinRoot.isField_iff_irreducible.mpr hirr
    let e := RadicalExtension.algEquivAdjoinRoot (R := ZMod n) (m := m) (r := r)
    exact e.toMulEquiv.isField_congr.mpr hfield_adj

/-- The finite number ring `ℤ_n[r^{1/m}]` is an integral domain if and only if `n` is prime and
`X ^ m - C r` is irreducible in `(ℤ_n)[X]`. -/
theorem isDomain_iff_prime_and_irreducible :
    IsDomain (FiniteNumberRing n m r) ↔ n.Prime ∧ Irreducible (X ^ m - C r) :=
  RadicalExtension.isDomain_iff_isField.trans isField_iff_prime_and_irreducible

end DomainAndField

end FiniteNumberRing

/-! ### Pythagorean Primes and Modular Gaussian Integers `ℤ_p[i]` -/

/-- A natural number `p` is a Pythagorean prime if `p` is prime and can be represented as the sum
of two integer squares `a ^ 2 + b ^ 2 = p`. -/
def IsPythagoreanPrime (p : ℕ) : Prop :=
  p.Prime ∧ ∃ a b : ℤ, a ^ 2 + b ^ 2 = (p : ℤ)

/-- Definitional expansion of `IsPythagoreanPrime`. -/
theorem isPythagoreanPrime_def (p : ℕ) :
    IsPythagoreanPrime p ↔ p.Prime ∧ ∃ a b : ℤ, a ^ 2 + b ^ 2 = (p : ℤ) :=
  Iff.rfl

/-- Fermat's two-square characterization of Pythagorean primes: `p` is a Pythagorean prime if and
only if `p` is prime and either `p = 2` or `p ≡ 1 (mod 4)`. -/
@[simp, grind =]
theorem isPythagoreanPrime_iff_eq_two_or_mod_four {p : ℕ} :
    IsPythagoreanPrime p ↔ p.Prime ∧ (p = 2 ∨ p % 4 = 1) := by
  rw [isPythagoreanPrime_def]
  refine and_congr_right fun hp ↦ ?_
  have hfact : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro ⟨a, b, hab⟩
    rcases hp.eq_two_or_odd with rfl | hodd
    · left; rfl
    · right
      have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hmod4 with h1 | h3
      · exact h1
      · exfalso
        have hno : ∀ x y : ZMod 4, x ^ 2 + y ^ 2 ≠ (3 : ZMod 4) := by decide
        have hcast : (a : ZMod 4) ^ 2 + (b : ZMod 4) ^ 2 = (p : ZMod 4) := by
          have h := congrArg (Int.cast : ℤ → ZMod 4) hab
          simpa only [Int.cast_add, Int.cast_pow, Int.cast_natCast] using h
        rw [← ZMod.natCast_mod p 4, h3] at hcast
        exact hno (a : ZMod 4) (b : ZMod 4) hcast
  · intro hmod
    have hne3 : p % 4 ≠ 3 := by
      rcases hmod with rfl | h1 <;> omega
    obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) hne3
    refine ⟨a, b, ?_⟩
    exact_mod_cast hab

namespace GaussianZMod

private lemma irreducible_X_sq_sub_C_neg_one_iff {p : ℕ} [Fact p.Prime] :
    Irreducible (X ^ 2 - C (-1 : ZMod p)) ↔ p % 4 = 3 := by
  have hmonic : (X ^ 2 - C (-1 : ZMod p)).Monic := monic_X_pow_sub_C (-1 : ZMod p) (by omega)
  have hdeg : (X ^ 2 - C (-1 : ZMod p)).natDegree = 2 := natDegree_X_pow_sub_C (-1 : ZMod p)
  rw [hmonic.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    roots_eq_zero_iff_not_isRoot hmonic.ne_zero]
  have hroot : (∀ x : ZMod p, ¬ IsRoot (X ^ 2 - C (-1 : ZMod p)) x) ↔ ¬ IsSquare (-1 : ZMod p) := by
    constructor
    · intro hno ⟨x, hx⟩
      apply hno x
      simp [IsRoot.def, sq, ← hx]
    · intro hnsq x hrx
      apply hnsq
      refine ⟨x, ?_⟩
      have heval : x ^ 2 - (-1 : ZMod p) = 0 := by simpa [IsRoot.def] using hrx
      rw [← sq, sub_eq_zero.mp heval]
  rw [hroot, ZMod.exists_sq_eq_neg_one_iff, not_not]

/-- For a prime `p`, the ring of modular Gaussian integers `ℤ_p[i]` is a field if and only if `p`
is not a Pythagorean prime. -/
theorem isField_iff_not_isPythagoreanPrime {p : ℕ} (hp : p.Prime) :
    IsField (GaussianZMod p) ↔ ¬ IsPythagoreanPrime p := by
  have hfact : Fact p.Prime := ⟨hp⟩
  have hne : NeZero p := ⟨hp.ne_zero⟩
  rw [FiniteNumberRing.isField_iff_prime_and_irreducible, irreducible_X_sq_sub_C_neg_one_iff,
    isPythagoreanPrime_iff_eq_two_or_mod_four]
  refine ⟨fun ⟨_, h3⟩ ⟨_, h21⟩ ↦ ?_, fun hnot ↦ ⟨hp, ?_⟩⟩
  · rcases h21 with rfl | h1 <;> omega
  · rcases hp.eq_two_or_odd with rfl | hodd
    · exact absurd ⟨hp, Or.inl rfl⟩ hnot
    · have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hmod4 with h1 | h3
      · exact absurd ⟨hp, Or.inr h1⟩ hnot
      · exact h3

/-- The modular Gaussian integer ring `ℤ_5[i]` is not a field because `5 = 1^2 + 2^2` is a
Pythagorean prime. -/
theorem not_isField_five : ¬ IsField (GaussianZMod 5) := by
  have hp5 : Nat.Prime 5 := by decide
  rw [isField_iff_not_isPythagoreanPrime hp5, not_not,
    isPythagoreanPrime_iff_eq_two_or_mod_four]
  exact ⟨hp5, Or.inr (by decide)⟩

/-- Explicit zero-divisor identity `(3 + 4i)(3 - 4i) = 0` in `ℤ_5[i]`. -/
theorem three_add_four_i_mul_conj_eq_zero :
    RadicalExtension.mk2 (r := (-1 : ZMod 5)) 3 4 *
      RadicalExtension.mk2 (r := (-1 : ZMod 5)) 3 (-4) = 0 := by
  decide

/-- Explicit factorization `X ^ 2 + 1 = (X + 2)(X + 3)` and reducibility of `X ^ 2 + 1` in
`(ℤ_5)[X]`. -/
theorem X_sq_add_one_factor_five :
    (X ^ 2 + 1 : Polynomial (ZMod 5)) = (X + 2) * (X + 3) ∧
      ¬ Irreducible (X ^ 2 + 1 : Polynomial (ZMod 5)) := by
  have h5 : (5 : ZMod 5) = 0 := by decide
  have h6 : (6 : ZMod 5) = 1 := by decide
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hfac : (X ^ 2 + 1 : Polynomial (ZMod 5)) = (X + 2) * (X + 3) := by
    calc
      (X ^ 2 + 1 : Polynomial (ZMod 5))
        = X ^ 2 + C (5 : ZMod 5) * X + C (6 : ZMod 5) := by simp [h5, h6]
      _ = (X + C 2) * (X + C 3) := by
        simp only [map_ofNat]
        ring
      _ = (X + 2) * (X + 3) := by simp only [map_ofNat]
  refine ⟨hfac, fun hirr ↦ ?_⟩
  have hdeg1 : (X + 2 : Polynomial (ZMod 5)).natDegree = 1 := by
    simpa only [map_ofNat] using natDegree_X_add_C (2 : ZMod 5)
  have hdeg2 : (X + 3 : Polynomial (ZMod 5)).natDegree = 1 := by
    simpa only [map_ofNat] using natDegree_X_add_C (3 : ZMod 5)
  rcases hirr.isUnit_or_isUnit hfac with hu1 | hu2
  · exact absurd (natDegree_eq_zero_of_isUnit hu1) (by omega)
  · exact absurd (natDegree_eq_zero_of_isUnit hu2) (by omega)

/-- Since `3 ≡ 3 (mod 4)` is not a Pythagorean prime, `ℤ_3[i]` is a finite field of order `9`. -/
theorem isField_three : IsField (GaussianZMod 3) := by
  have hp3 : Nat.Prime 3 := by decide
  rw [isField_iff_not_isPythagoreanPrime hp3, isPythagoreanPrime_iff_eq_two_or_mod_four]
  rintro ⟨_, h2 | h1⟩ <;> omega

end GaussianZMod

end Papers.arxiv_2312_01019
