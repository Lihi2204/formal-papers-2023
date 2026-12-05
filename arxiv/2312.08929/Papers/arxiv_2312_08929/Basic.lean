module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. En-naoui, "Additive transform of an
   arithmetic function : Part I", arXiv:2312.08929 (v1), https://arxiv.org/abs/2312.08929.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.CompletelyMultiplicative
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import Mathlib.Analysis.MeanInequalities

/-!
# Additive Transform of an Arithmetic Function: Definitions and Fundamental Properties

This module formalizes the foundational definitions, prime-power expansion, inequalities, additive
partner, and uniqueness/equivalence properties of the additive transform of an arithmetic function,
all proved under standard Lean axioms.

## Main declarations

* `IsLAdditive`, `IsLAdditive.iff_forall`: Leibniz-additive arithmetic functions.
* `IsAdditiveTransform`, `additiveTransform`, `isAdditiveTransform_additiveTransform`,
  `eq_additiveTransform_of_isAdditiveTransform`, `existsUnique_additiveTransform`: characterization,
  explicit prime-power construction, and uniqueness of the additive transform.
* `IsCompletelyAdditiveTransform`, `IsCompletelyAdditiveTransform.iff_forall`,
  `IsCompletelyAdditiveTransform.leibniz_id`, `IsCompletelyAdditiveTransform.isLAdditive`,
  `isCompletelyAdditiveTransform_id_pmul_cardFactors`: completely additive transforms, explicit
  Leibniz-additivity via `ArithmeticFunction.id`, and a non-zero complex witness.
* `additiveTransform_eq_mul_sum`, `IsAdditiveTransform.eq_mul_sum`: prime-factor sum formula.
* `arithmeticPartialDeriv`, `additiveTransform_eq_sum_arithmeticPartialDeriv`: arithmetic partial
  derivatives and additive-transform decomposition.
* `additiveTransform_ge_of_isMultiplicative`, `exists_additiveTransform_lt_of_isMultiplicative`:
  repaired AM-GM lower bound for prime-power-nonnegative multiplicative functions and `μ`
  counterexample at `n = 6` when nonnegativity is omitted.
* `additiveTransform_le_of_isAdditive`, `exists_additiveTransform_gt_of_isAdditive`:
  repaired upper bound for prime-power-nonnegative additive functions and `-Ω` counterexample at
  `n = 3`.
* `additivePartner`, `isAdditive_additivePartner`, `additiveTransform_additivePartner`,
  `exists_isAdditive_additiveTransform_eq`: canonical additive partner sharing the same additive
  transform.
* `eq_iff_additiveTransform_eq_of_isMultiplicative`,
  `eqOn_divisors_iff_additiveTransform_eqOn_divisors`,
  `exists_isMultiplicative_eq_at_additiveTransform_ne`,
  `exists_isMultiplicative_additiveTransform_eq_ne`: repaired global and divisor-local
  equivalences for multiplicative functions and both-direction pointwise counterexamples at `n = 6`.

## Source correspondence

Corresponds to Section 1 and Section 2 (through Proposition 2.4) of
`Additive_transform.tex` (`arXiv:2312.08929v1`):

* Definition 1.1–1.3 (`\label{eq:1}`): `ArithmeticFunction`, `ArithmeticFunction.IsMultiplicative`,
  `ArithmeticFunction.IsCompletelyMultiplicative`, `ArithmeticFunction.IsAdditive`, and
  `ArithmeticFunction.IsCompletelyAdditive`.
* Definition 1.4 (`\label{gca}`): `IsLAdditive`.
* Definition 2.1 (`\label{def-2-1}`): `IsAdditiveTransform`, `additiveTransform`,
  `eq_additiveTransform_of_isAdditiveTransform`, `existsUnique_additiveTransform`.
* Definition 2.2 and Remark: `IsCompletelyAdditiveTransform`,
  `IsCompletelyAdditiveTransform.leibniz_id`, `IsCompletelyAdditiveTransform.isLAdditive`.
* Theorem 2.1 (`\label{the-2-1}`), Definition 2.3, and partial-derivative decomposition:
  `additiveTransform_eq_mul_sum`, `IsAdditiveTransform.eq_mul_sum`, `arithmeticPartialDeriv`,
  `additiveTransform_eq_sum_arithmeticPartialDeriv`.
* Proposition 2.1–2.4: `additiveTransform_ge_of_isMultiplicative`,
  `additiveTransform_le_of_isAdditive`, `additivePartner`, `isAdditive_additivePartner`,
  `additiveTransform_additivePartner`, `exists_isAdditive_additiveTransform_eq`,
  `eq_iff_additiveTransform_eq_of_isMultiplicative`,
  `eqOn_divisors_iff_additiveTransform_eqOn_divisors`.
-/

public section

namespace Papers.arxiv_2312_08929

open ArithmeticFunction Finset Nat
open scoped ArithmeticFunction.Moebius ArithmeticFunction.omega ArithmeticFunction.Omega
  ArithmeticFunction.zeta

/-! ### Leibniz-additive arithmetic functions -/

section LAdditive

/-- An arithmetic function `f` valued in a commutative semiring `R` is Leibniz-additive
(`L`-additive) if there exists a completely multiplicative function `h : ArithmeticFunction R`
satisfying `f (m * n) = f m * h n + f n * h m` for all nonzero `m, n : ℕ`. -/
def IsLAdditive {R : Type*} [CommSemiring R] (f : ArithmeticFunction R) : Prop :=
  ∃ h : ArithmeticFunction R, h.IsCompletelyMultiplicative ∧
    ∀ m n : ℕ, m ≠ 0 → n ≠ 0 → f (m * n) = f m * h n + f n * h m

/-- Definitional unfolding of `IsLAdditive`. -/
theorem isLAdditive_def {R : Type*} [CommSemiring R] (f : ArithmeticFunction R) :
    IsLAdditive f =
      (∃ h : ArithmeticFunction R, h.IsCompletelyMultiplicative ∧
        ∀ m n : ℕ, m ≠ 0 → n ≠ 0 → f (m * n) = f m * h n + f n * h m) := by
  rfl

/-- Characterization of `IsLAdditive`. -/
@[simp, grind =]
theorem isLAdditive_iff {R : Type*} [CommSemiring R] {f : ArithmeticFunction R} :
    IsLAdditive f ↔
      ∃ h : ArithmeticFunction R, h.IsCompletelyMultiplicative ∧
        ∀ m n : ℕ, m ≠ 0 → n ≠ 0 → f (m * n) = f m * h n + f n * h m := by
  rfl

/-- Because arithmetic functions vanish at `0`, the Leibniz identity in `IsLAdditive` holds
equivalently for all `m, n : ℕ` without nonzero guards. -/
theorem IsLAdditive.iff_forall {R : Type*} [CommSemiring R] {f : ArithmeticFunction R} :
    IsLAdditive f ↔
      ∃ h : ArithmeticFunction R, h.IsCompletelyMultiplicative ∧
        ∀ m n : ℕ, f (m * n) = f m * h n + f n * h m := by
  refine ⟨fun ⟨h, hh, hmul⟩ ↦ ⟨h, hh, fun m n ↦ ?_⟩,
    fun ⟨h, hh, hmul⟩ ↦ ⟨h, hh, fun m n _ _ ↦ hmul m n⟩⟩
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  exact hmul m n hm hn

end LAdditive

/-! ### Additive transform predicate, canonical operator, and uniqueness -/

section AdditiveTransform

/-- Predicate expressing that `Φ` is an additive transform of `f`: `Φ` agrees with `f` on all
proper prime powers `p ^ α` (`p` prime, `α ≠ 0`) and satisfies `Φ (m * n) = m * Φ n + n * Φ m`
for all nonzero coprime `m, n : ℕ`. -/
def IsAdditiveTransform {R : Type*} [Semiring R] (f Φ : ArithmeticFunction R) : Prop :=
  (∀ p α : ℕ, p.Prime → α ≠ 0 → Φ (p ^ α) = f (p ^ α)) ∧
    ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → Φ (m * n) = (m : R) * Φ n + (n : R) * Φ m

/-- Definitional unfolding of `IsAdditiveTransform`. -/
theorem isAdditiveTransform_def {R : Type*} [Semiring R] (f Φ : ArithmeticFunction R) :
    IsAdditiveTransform f Φ =
      ((∀ p α : ℕ, p.Prime → α ≠ 0 → Φ (p ^ α) = f (p ^ α)) ∧
        ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n →
          Φ (m * n) = (m : R) * Φ n + (n : R) * Φ m) := by
  rfl

/-- Characterization of `IsAdditiveTransform`. -/
@[simp, grind =]
theorem isAdditiveTransform_iff {R : Type*} [Semiring R] {f Φ : ArithmeticFunction R} :
    IsAdditiveTransform f Φ ↔
      (∀ p α : ℕ, p.Prime → α ≠ 0 → Φ (p ^ α) = f (p ^ α)) ∧
        ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n →
          Φ (m * n) = (m : R) * Φ n + (n : R) * Φ m := by
  rfl

/-- The canonical additive transform `Φ_f` of an arithmetic function `f` valued in an additive
commutative monoid `M`, given at `n` by
`∑ p ∈ n.primeFactors, (n / p ^ n.factorization p) • f (p ^ n.factorization p)`. -/
def additiveTransform {M : Type*} [AddCommMonoid M] (f : ArithmeticFunction M) :
    ArithmeticFunction M where
  toFun n := ∑ p ∈ n.primeFactors, (n / p ^ n.factorization p) • f (p ^ n.factorization p)
  map_zero' := by simp

/-- Definitional unfolding of `additiveTransform`. -/
theorem additiveTransform_def {M : Type*} [AddCommMonoid M] (f : ArithmeticFunction M) :
    additiveTransform f =
      ⟨fun n ↦ ∑ p ∈ n.primeFactors,
          (n / p ^ n.factorization p) • f (p ^ n.factorization p),
        by simp⟩ := by
  rfl

/-- Pointwise evaluation of `additiveTransform f` at `n : ℕ`. -/
@[simp, grind =]
theorem additiveTransform_apply {M : Type*} [AddCommMonoid M] (f : ArithmeticFunction M)
    (n : ℕ) :
    additiveTransform f n =
      ∑ p ∈ n.primeFactors, (n / p ^ n.factorization p) • f (p ^ n.factorization p) := by
  rfl

/-- At `1`, every additive transform vanishes. -/
theorem additiveTransform_one {M : Type*} [AddCommMonoid M] (f : ArithmeticFunction M) :
    additiveTransform f 1 = 0 := by
  simp

/-- On every proper prime power `p ^ α` (`p` prime, `α ≠ 0`), `additiveTransform f` agrees with
`f`. -/
theorem additiveTransform_prime_pow {M : Type*} [AddCommMonoid M] (f : ArithmeticFunction M)
    {p α : ℕ} (hp : p.Prime) (hα : α ≠ 0) :
    additiveTransform f (p ^ α) = f (p ^ α) := by
  have hpow0 : p ^ α ≠ 0 := pow_ne_zero α hp.ne_zero
  rw [additiveTransform_apply, Nat.primeFactors_pow p hα, hp.primeFactors,
    Finset.sum_singleton, Nat.factorization_pow_self hp, Nat.div_self (Nat.pos_of_ne_zero hpow0),
    one_smul]

/-- On every prime `p`, `additiveTransform f` agrees with `f`. -/
theorem additiveTransform_prime {M : Type*} [AddCommMonoid M] (f : ArithmeticFunction M)
    {p : ℕ} (hp : p.Prime) : additiveTransform f p = f p := by
  simpa only [_root_.pow_one] using additiveTransform_prime_pow f hp one_ne_zero

/-- The additive transform satisfies the coprime Leibniz rule over any additive commutative
monoid `M`. -/
theorem additiveTransform_mul_of_coprime {M : Type*} [AddCommMonoid M]
    (f : ArithmeticFunction M) {m n : ℕ} (hcop : m.Coprime n) :
    additiveTransform f (m * n) =
      m • additiveTransform f n + n • additiveTransform f m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hfac : (m * n).factorization = m.factorization + n.factorization :=
    Nat.factorization_mul hm hn
  rw [additiveTransform_apply, hcop.primeFactors_mul, Finset.sum_union hcop.disjoint_primeFactors,
    add_comm]
  congr 1
  · rw [additiveTransform_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hpm : ¬ p ∣ m := fun hdiv ↦
      hp_prime.not_dvd_one (hcop ▸ Nat.dvd_gcd hdiv hpn)
    have hfm : m.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpm
    have hfmn : (m * n).factorization p = n.factorization p := by
      rw [hfac, Finsupp.add_apply, hfm, zero_add]
    have hdvd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
    rw [hfmn, mul_comm m n, ← Nat.div_mul_right_comm hdvd, mul_comm, mul_smul]
  · rw [additiveTransform_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have hpn : ¬ p ∣ n := fun hdiv ↦
      hp_prime.not_dvd_one (hcop ▸ Nat.dvd_gcd hpm hdiv)
    have hfn : n.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpn
    have hfmn : (m * n).factorization p = m.factorization p := by
      rw [hfac, Finsupp.add_apply, hfn, add_zero]
    have hdvd : p ^ m.factorization p ∣ m := Nat.ordProj_dvd m p
    rw [hfmn, ← Nat.div_mul_right_comm hdvd, mul_comm, mul_smul]

/-- Semiring version of `additiveTransform_mul_of_coprime`. -/
theorem additiveTransform_mul_of_coprime_ring {R : Type*} [Semiring R]
    (f : ArithmeticFunction R) {m n : ℕ} (hcop : m.Coprime n) :
    additiveTransform f (m * n) =
      (m : R) * additiveTransform f n + (n : R) * additiveTransform f m := by
  rw [additiveTransform_mul_of_coprime f hcop, nsmul_eq_mul, nsmul_eq_mul]

/-- The canonical operator `additiveTransform f` satisfies `IsAdditiveTransform f`. -/
theorem isAdditiveTransform_additiveTransform {R : Type*} [Semiring R]
    (f : ArithmeticFunction R) : IsAdditiveTransform f (additiveTransform f) :=
  ⟨fun _ _ hp hα ↦ additiveTransform_prime_pow f hp hα,
   fun _ _ hcop ↦ additiveTransform_mul_of_coprime_ring f hcop⟩

/-- Over a left-add-cancellative semiring, any additive transform vanishes at `1`. -/
theorem IsAdditiveTransform.map_one {R : Type*} [Semiring R] [IsLeftCancelAdd R]
    {f Φ : ArithmeticFunction R} (hΦ : IsAdditiveTransform f Φ) : Φ 1 = 0 := by
  have h := hΦ.2 one_ne_zero one_ne_zero (Nat.coprime_one_left 1)
  simp only [mul_one, Nat.cast_one, one_mul] at h
  exact (add_left_cancel (by simpa only [add_zero] using h)).symm

/-- Uniqueness of the additive transform over any left-add-cancellative semiring: every `Φ`
satisfying `IsAdditiveTransform f Φ` equals `additiveTransform f`. -/
theorem eq_additiveTransform_of_isAdditiveTransform {R : Type*} [Semiring R] [IsLeftCancelAdd R]
    {f Φ : ArithmeticFunction R} (hΦ : IsAdditiveTransform f Φ) :
    Φ = additiveTransform f := by
  ext n
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p α hp =>
    rcases eq_or_ne α 0 with rfl | hα
    · simp [hΦ.map_one]
    · rw [hΦ.1 p α hp hα, additiveTransform_prime_pow f hp hα]
  | coprime a b ha1 hb1 hcop iha ihb =>
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    rw [hΦ.2 ha0 hb0 hcop, iha, ihb, additiveTransform_mul_of_coprime_ring f hcop]

/-- Existence and uniqueness of the additive transform over any left-add-cancellative semiring. -/
theorem existsUnique_additiveTransform {R : Type*} [Semiring R] [IsLeftCancelAdd R]
    (f : ArithmeticFunction R) : ∃! Φ : ArithmeticFunction R, IsAdditiveTransform f Φ :=
  ⟨additiveTransform f, isAdditiveTransform_additiveTransform f,
   fun _ hΦ ↦ eq_additiveTransform_of_isAdditiveTransform hΦ⟩

end AdditiveTransform

/-! ### Completely additive transforms -/

section CompletelyAdditiveTransform

/-- An arithmetic function `Φ` is a completely additive transform of `f` if it is an additive
transform of `f` satisfying the Leibniz identity `Φ (m * n) = m * Φ n + n * Φ m` for all nonzero
`m, n : ℕ`, without assuming coprimality. -/
def IsCompletelyAdditiveTransform {R : Type*} [Semiring R]
    (f Φ : ArithmeticFunction R) : Prop :=
  IsAdditiveTransform f Φ ∧
    ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → Φ (m * n) = (m : R) * Φ n + (n : R) * Φ m

/-- Definitional unfolding of `IsCompletelyAdditiveTransform`. -/
theorem isCompletelyAdditiveTransform_def {R : Type*} [Semiring R]
    (f Φ : ArithmeticFunction R) :
    IsCompletelyAdditiveTransform f Φ =
      (IsAdditiveTransform f Φ ∧
        ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → Φ (m * n) = (m : R) * Φ n + (n : R) * Φ m) := by
  rfl

/-- Characterization of `IsCompletelyAdditiveTransform`. -/
@[simp, grind =]
theorem isCompletelyAdditiveTransform_iff {R : Type*} [Semiring R]
    {f Φ : ArithmeticFunction R} :
    IsCompletelyAdditiveTransform f Φ ↔
      IsAdditiveTransform f Φ ∧
        ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → Φ (m * n) = (m : R) * Φ n + (n : R) * Φ m := by
  rfl

/-- Because arithmetic functions vanish at `0`, the global Leibniz identity in
`IsCompletelyAdditiveTransform` holds equivalently for all `m, n : ℕ` without nonzero guards. -/
theorem IsCompletelyAdditiveTransform.iff_forall {R : Type*} [Semiring R]
    {f Φ : ArithmeticFunction R} :
    IsCompletelyAdditiveTransform f Φ ↔
      IsAdditiveTransform f Φ ∧
        ∀ m n : ℕ, Φ (m * n) = (m : R) * Φ n + (n : R) * Φ m := by
  refine and_congr_right' ⟨fun h m n ↦ ?_, fun h m n _ _ ↦ h m n⟩
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  exact h hm hn

/-- Any completely additive transform satisfies the `L`-additive Leibniz law explicitly with
completely multiplicative factor `ArithmeticFunction.id`. -/
theorem IsCompletelyAdditiveTransform.leibniz_id {R : Type*} [CommSemiring R]
    {f Φ : ArithmeticFunction R} (hΦ : IsCompletelyAdditiveTransform f Φ) (m n : ℕ) :
    Φ (m * n) =
      Φ m * (ArithmeticFunction.id : ArithmeticFunction R) n +
        Φ n * (ArithmeticFunction.id : ArithmeticFunction R) m := by
  have h := (IsCompletelyAdditiveTransform.iff_forall.mp hΦ).2 m n
  rw [h]
  simp only [natCoe_apply, ArithmeticFunction.id_apply]
  ring

/-- Every completely additive transform over a commutative semiring is `L`-additive with
completely multiplicative witness `ArithmeticFunction.id`. -/
theorem IsCompletelyAdditiveTransform.isLAdditive {R : Type*} [CommSemiring R]
    {f Φ : ArithmeticFunction R} (hΦ : IsCompletelyAdditiveTransform f Φ) :
    IsLAdditive Φ :=
  ⟨(ArithmeticFunction.id : ArithmeticFunction R), isCompletelyMultiplicative_id.natCast,
    fun m n _ _ ↦ hΦ.leibniz_id m n⟩

end CompletelyAdditiveTransform

/-! ### Prime-factor sum formula and arithmetic partial derivatives -/

section PrimeFactorSum

/-- Prime-power sum formula for the additive transform over a characteristic-zero division
semiring. -/
theorem additiveTransform_eq_mul_sum {K : Type*} [DivisionSemiring K] [CharZero K]
    (f : ArithmeticFunction K) (n : ℕ) :
    additiveTransform f n =
      (n : K) * ∑ p ∈ n.primeFactors, f (p ^ n.factorization p) / (p ^ n.factorization p : K) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [additiveTransform_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hq0 : p ^ n.factorization p ≠ 0 := pow_ne_zero _ hp_prime.ne_zero
  have hdvd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
  have hn_eq : (n : K) =
      ((n / p ^ n.factorization p : ℕ) : K) * ((p ^ n.factorization p : ℕ) : K) := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel hdvd]
  rw [nsmul_eq_mul, ← Nat.cast_pow, hn_eq, mul_assoc, div_eq_mul_inv,
    ← mul_assoc ((p ^ n.factorization p : ℕ) : K),
    (Nat.cast_commute (p ^ n.factorization p) (f (p ^ n.factorization p))).eq,
    mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hq0), mul_one]

/-- Prime-power sum formula for any `Φ` satisfying `IsAdditiveTransform f Φ` over a
characteristic-zero field. -/
theorem IsAdditiveTransform.eq_mul_sum {K : Type*} [Field K] [CharZero K]
    {f Φ : ArithmeticFunction K} (hΦ : IsAdditiveTransform f Φ) (n : ℕ) :
    Φ n =
      (n : K) * ∑ p ∈ n.primeFactors, f (p ^ n.factorization p) / (p ^ n.factorization p : K) := by
  rw [eq_additiveTransform_of_isAdditiveTransform hΦ, additiveTransform_eq_mul_sum]

/-- The arithmetic partial derivative `(∂f / ∂p)(n)`, equal to `(f(p^α) / p^α) * n` when `n ≠ 0`,
`p` is prime, and `p ∣ n` with `α = v_p(n)`, and `0` otherwise. -/
def arithmeticPartialDeriv {K : Type*} [DivisionSemiring K] (f : ArithmeticFunction K)
    (p n : ℕ) : K :=
  if n ≠ 0 ∧ p.Prime ∧ p ∣ n then
    (f (p ^ n.factorization p) / (p ^ n.factorization p : K)) * (n : K)
  else 0

/-- Definitional unfolding of `arithmeticPartialDeriv`. -/
theorem arithmeticPartialDeriv_def {K : Type*} [DivisionSemiring K] (f : ArithmeticFunction K)
    (p n : ℕ) :
    arithmeticPartialDeriv f p n =
      if n ≠ 0 ∧ p.Prime ∧ p ∣ n then
        (f (p ^ n.factorization p) / (p ^ n.factorization p : K)) * (n : K)
      else 0 := by
  rfl

/-- Pointwise evaluation of `arithmeticPartialDeriv`. -/
@[simp, grind =]
theorem arithmeticPartialDeriv_apply {K : Type*} [DivisionSemiring K] (f : ArithmeticFunction K)
    (p n : ℕ) :
    arithmeticPartialDeriv f p n =
      if n ≠ 0 ∧ p.Prime ∧ p ∣ n then
        (f (p ^ n.factorization p) / (p ^ n.factorization p : K)) * (n : K)
      else 0 := by
  rfl

/-- Decomposition of `additiveTransform f n` as the sum of arithmetic partial derivatives over the
prime factors of `n`. -/
theorem additiveTransform_eq_sum_arithmeticPartialDeriv {K : Type*} [DivisionSemiring K]
    [CharZero K] (f : ArithmeticFunction K) (n : ℕ) :
    additiveTransform f n = ∑ p ∈ n.primeFactors, arithmeticPartialDeriv f p n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [additiveTransform_eq_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_mem : p.Prime ∧ p ∣ n ∧ n ≠ 0 := Nat.mem_primeFactors.mp hp
  rw [arithmeticPartialDeriv_apply, ite_eq_left ⟨hn, hp_mem.1, hp_mem.2.1⟩]
  exact (Nat.cast_commute n _).eq

end PrimeFactorSum

/-! ### Inequalities and counterexamples -/

section Inequalities

/-- Repaired AM-GM lower bound: for any multiplicative `f : ArithmeticFunction ℝ` nonnegative on
all proper prime powers and any `n ≥ 2`,
`n * ω n * (f n / n) ^ (1 / ω n) ≤ additiveTransform f n`. -/
theorem additiveTransform_ge_of_isMultiplicative {f : ArithmeticFunction ℝ}
    (hf : f.IsMultiplicative) (hf_nonneg : ∀ p α : ℕ, p.Prime → α ≠ 0 → 0 ≤ f (p ^ α))
    {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) * (ω n : ℝ) * (f n / (n : ℝ)) ^ ((1 : ℝ) / (ω n : ℝ)) ≤
      additiveTransform f n := by
  have hn0 : n ≠ 0 := by omega
  have h1n : 1 < n := by omega
  have hω_pos : 0 < ω n := cardDistinctFactors_pos.mpr h1n
  have hcard_eq : (n.primeFactors.card : ℝ) = (ω n : ℝ) := by
    rw [cardDistinctFactors_eq_card_primeFactors]
  have hs_pos : (0 : ℝ) < (n.primeFactors.card : ℝ) := by
    rw [hcard_eq]
    exact Nat.cast_pos.mpr hω_pos
  have hs_ne : (n.primeFactors.card : ℝ) ≠ 0 := hs_pos.ne'
  let w : ℕ → ℝ := fun _ ↦ 1 / (n.primeFactors.card : ℝ)
  let z : ℕ → ℝ := fun p ↦ f (p ^ n.factorization p) / (p ^ n.factorization p : ℝ)
  have hw : ∀ p ∈ n.primeFactors, 0 ≤ w p := fun _ _ ↦ by positivity
  have hw' : ∑ p ∈ n.primeFactors, w p = 1 := by
    simp only [w, Finset.sum_const, nsmul_eq_mul, mul_one_div, div_self hs_ne]
  have hz : ∀ p ∈ n.primeFactors, 0 ≤ z p := fun p hp ↦ by
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hα : n.factorization p ≠ 0 :=
      Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp)
    exact div_nonneg (hf_nonneg p (n.factorization p) hp_prime hα) (by positivity)
  have hamgm := Real.geom_mean_le_arith_mean_weighted n.primeFactors w z hw hw' hz
  have hprod_z : ∏ p ∈ n.primeFactors, z p = f n / (n : ℝ) := by
    simp only [z, Finset.prod_div_distrib]
    congr 1
    · rw [hf.multiplicative_factorization f hn0, Finsupp.prod, Nat.support_factorization]
    · norm_cast
      exact (Nat.prod_primeFactors_pow_factorization hn0).symm
  have hgeom : ∏ p ∈ n.primeFactors, z p ^ w p =
      (f n / (n : ℝ)) ^ ((1 : ℝ) / (ω n : ℝ)) := by
    simp only [w]
    rw [Real.finsetProd_rpow n.primeFactors z hz, hprod_z, hcard_eq]
  have harith : ∑ p ∈ n.primeFactors, w p * z p =
      (1 / (n.primeFactors.card : ℝ)) * ∑ p ∈ n.primeFactors, z p := by
    simp only [w, Finset.mul_sum]
  rw [hgeom, harith] at hamgm
  have hmul_nonneg : 0 ≤ (n : ℝ) * (n.primeFactors.card : ℝ) := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hamgm hmul_nonneg
  rw [← hcard_eq]
  calc
    (n : ℝ) * (n.primeFactors.card : ℝ) * (f n / (n : ℝ)) ^ ((1 : ℝ) / (n.primeFactors.card : ℝ))
      ≤ (n : ℝ) * (n.primeFactors.card : ℝ) *
          ((1 / (n.primeFactors.card : ℝ)) * ∑ p ∈ n.primeFactors, z p) := hscaled
    _ = (n : ℝ) * ∑ p ∈ n.primeFactors, z p := by
          rw [← mul_assoc, mul_assoc (n : ℝ), mul_one_div, div_self hs_ne, mul_one]
    _ = additiveTransform f n := (additiveTransform_eq_mul_sum f n).symm

/-- Counterexample showing that the AM-GM lower bound fails when the prime-power nonnegativity
hypothesis is omitted, even when `2 ≤ n` and `0 < f n`: for `f = (μ : ArithmeticFunction ℝ)` at
`n = 6`, `μ 6 = 1 > 0` while `additiveTransform μ 6 = -5 < 12 * (1 / 6) ^ (1 / 2)`. -/
theorem exists_additiveTransform_lt_of_isMultiplicative :
    ∃ f : ArithmeticFunction ℝ, ∃ n : ℕ, 2 ≤ n ∧ f.IsMultiplicative ∧ 0 < f n ∧
      additiveTransform f n < (n : ℝ) * (ω n : ℝ) * (f n / (n : ℝ)) ^ ((1 : ℝ) / (ω n : ℝ)) := by
  let f : ArithmeticFunction ℝ := (μ : ArithmeticFunction ℤ)
  refine ⟨f, 6, by norm_num, isMultiplicative_moebius.intCast, ?_, ?_⟩
  · have h6 : (6 : ℕ) = 2 * 3 := by norm_num
    have hcop : Nat.Coprime 2 3 := by decide
    rw [h6, isMultiplicative_moebius.intCast.map_mul_of_coprime hcop]
    simp [moebius_apply_prime Nat.prime_two, moebius_apply_prime Nat.prime_three]
  · have h6 : (6 : ℕ) = 2 * 3 := by norm_num
    have hcop : Nat.Coprime 2 3 := by decide
    have hf6 : f 6 = 1 := by
      rw [h6, isMultiplicative_moebius.intCast.map_mul_of_coprime hcop]
      simp [moebius_apply_prime Nat.prime_two, moebius_apply_prime Nat.prime_three]
    have hΦ6 : additiveTransform f 6 = -5 := by
      rw [h6, additiveTransform_mul_of_coprime_ring f hcop,
        additiveTransform_prime f Nat.prime_two, additiveTransform_prime f Nat.prime_three]
      simp only [f, intCoe_apply, moebius_apply_prime Nat.prime_two,
        moebius_apply_prime Nat.prime_three]
      norm_num
    have hω6 : ω 6 = 2 := by
      rw [h6, cardDistinctFactors_mul hcop, cardDistinctFactors_apply_prime Nat.prime_two,
        cardDistinctFactors_apply_prime Nat.prime_three]
    rw [hΦ6, hf6, hω6]
    have hpos : 0 < (6 : ℝ) * (2 : ℝ) * ((1 : ℝ) / 6) ^ ((1 : ℝ) / 2) := by positivity
    linarith

/-- Repaired upper bound for additive functions: if `f : ArithmeticFunction ℝ` is additive and
nonnegative on all proper prime powers, then `additiveTransform f n ≤ (1 / 2) * n * f n` for every
`n : ℕ`. -/
theorem additiveTransform_le_of_isAdditive {f : ArithmeticFunction ℝ} (hf : f.IsAdditive)
    (hf_nonneg : ∀ p α : ℕ, p.Prime → α ≠ 0 → 0 ≤ f (p ^ α)) (n : ℕ) :
    additiveTransform f n ≤ (1 / 2 : ℝ) * (n : ℝ) * f n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [show (1 / 2 : ℝ) * (n : ℝ) * f n = (n : ℝ) * ((1 / 2 : ℝ) * f n) by ring,
    additiveTransform_eq_mul_sum, hf.sum_primeFactors hn]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hα : n.factorization p ≠ 0 :=
    Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp)
  have hpow2 : (2 : ℝ) ≤ (p ^ n.factorization p : ℝ) := by
    exact_mod_cast calc
      2 ≤ p := hp_prime.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hp_prime.pos (Nat.pos_of_ne_zero hα)
  have hf_nn : 0 ≤ f (p ^ n.factorization p) := hf_nonneg p _ hp_prime hα
  calc
    f (p ^ n.factorization p) / (p ^ n.factorization p : ℝ)
      ≤ f (p ^ n.factorization p) / 2 := div_le_div_of_nonneg_left hf_nn (by norm_num) hpow2
    _ = (1 / 2 : ℝ) * f (p ^ n.factorization p) := by ring

/-- Counterexample showing that the additive upper bound fails without prime-power nonnegativity:
for `f = -((Ω : ArithmeticFunction ℕ) : ArithmeticFunction ℝ)` and `n = 3`, `f` is additive and
`(1 / 2) * 3 * f 3 = -3 / 2 < -1 = additiveTransform f 3`. -/
theorem exists_additiveTransform_gt_of_isAdditive :
    ∃ f : ArithmeticFunction ℝ, ∃ n : ℕ, 1 ≤ n ∧ f.IsAdditive ∧
      (1 / 2 : ℝ) * (n : ℝ) * f n < additiveTransform f n := by
  let f : ArithmeticFunction ℝ := -((Ω : ArithmeticFunction ℕ) : ArithmeticFunction ℝ)
  have hf_add : f.IsAdditive := by
    have hΩ : ((Ω : ArithmeticFunction ℕ) : ArithmeticFunction ℝ).IsAdditive :=
      isCompletelyAdditive_cardFactors.natCast.isAdditive
    refine ArithmeticFunction.isAdditive_iff.mpr
      ⟨by simp [f, hΩ.map_one], fun {m n} hm hn hcop ↦ ?_⟩
    simp only [f, neg_apply]
    rw [hΩ.map_mul_of_coprime hm hn hcop]
    ring
  refine ⟨f, 3, by norm_num, hf_add, ?_⟩
  have hf3 : f 3 = -1 := by
    simp [f, cardFactors_apply_prime Nat.prime_three]
  rw [additiveTransform_prime f Nat.prime_three, hf3]
  norm_num

end Inequalities

/-! ### Additive partner and multiplicative equivalence -/

section AdditivePartnerAndEquivalence

/-- The additive partner of an arithmetic function `f`, sending `n` to
`∑ p ∈ n.primeFactors, f (p ^ n.factorization p)`. -/
def additivePartner {M : Type*} [AddCommMonoid M] (f : ArithmeticFunction M) :
    ArithmeticFunction M where
  toFun n := ∑ p ∈ n.primeFactors, f (p ^ n.factorization p)
  map_zero' := by simp

/-- Definitional unfolding of `additivePartner`. -/
theorem additivePartner_def {M : Type*} [AddCommMonoid M] (f : ArithmeticFunction M) :
    additivePartner f =
      ⟨fun n ↦ ∑ p ∈ n.primeFactors, f (p ^ n.factorization p), by simp⟩ := by
  rfl

/-- Pointwise evaluation of `additivePartner f` at `n : ℕ`. -/
@[simp, grind =]
theorem additivePartner_apply {M : Type*} [AddCommMonoid M] (f : ArithmeticFunction M) (n : ℕ) :
    additivePartner f n = ∑ p ∈ n.primeFactors, f (p ^ n.factorization p) := by
  rfl

/-- At `1`, `additivePartner f 1 = 0`. -/
theorem additivePartner_one {M : Type*} [AddCommMonoid M] (f : ArithmeticFunction M) :
    additivePartner f 1 = 0 := by
  simp

/-- On every proper prime power `p ^ α` (`p` prime, `α ≠ 0`), `additivePartner f` agrees with
`f`. -/
theorem additivePartner_prime_pow {M : Type*} [AddCommMonoid M] (f : ArithmeticFunction M)
    {p α : ℕ} (hp : p.Prime) (hα : α ≠ 0) :
    additivePartner f (p ^ α) = f (p ^ α) := by
  rw [additivePartner_apply, Nat.primeFactors_pow p hα, hp.primeFactors,
    Finset.sum_singleton, Nat.factorization_pow_self hp]

/-- For every arithmetic function `f`, its additive partner `additivePartner f` is additive. -/
theorem isAdditive_additivePartner {M : Type*} [AddCommMonoid M] (f : ArithmeticFunction M) :
    (additivePartner f).IsAdditive := by
  refine ArithmeticFunction.isAdditive_iff.mpr
    ⟨additivePartner_one f, fun {m n} hm hn hcop ↦ ?_⟩
  have hfac : (m * n).factorization = m.factorization + n.factorization :=
    Nat.factorization_mul hm hn
  rw [additivePartner_apply, hcop.primeFactors_mul, Finset.sum_union hcop.disjoint_primeFactors,
    additivePartner_apply, additivePartner_apply]
  congr 1
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have hpn : ¬ p ∣ n := fun hdiv ↦
      hp_prime.not_dvd_one (Nat.dvd_gcd hpm hdiv |>.trans (by rw [hcop]))
    rw [hfac, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hpn, add_zero]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hpm : ¬ p ∣ m := fun hdiv ↦
      hp_prime.not_dvd_one (Nat.dvd_gcd hdiv hpn |>.trans (by rw [hcop]))
    rw [hfac, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hpm, zero_add]

/-- The additive transform of `additivePartner f` equals `additiveTransform f`. -/
theorem additiveTransform_additivePartner {M : Type*} [AddCommMonoid M]
    (f : ArithmeticFunction M) :
    additiveTransform (additivePartner f) = additiveTransform f := by
  ext n
  simp only [additiveTransform_apply]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hα : n.factorization p ≠ 0 :=
    Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp)
  rw [additivePartner_prime_pow f hp_prime hα]

/-- Every arithmetic function `f` (in particular, every multiplicative function) shares its
additive transform with an additive arithmetic function `g`, namely `additivePartner f`. -/
theorem exists_isAdditive_additiveTransform_eq {M : Type*} [AddCommMonoid M]
    (f : ArithmeticFunction M) :
    ∃ g : ArithmeticFunction M, g.IsAdditive ∧ additiveTransform g = additiveTransform f :=
  ⟨additivePartner f, isAdditive_additivePartner f, additiveTransform_additivePartner f⟩

/-- Repaired global equivalence for multiplicative functions: two multiplicative functions are
equal if and only if their additive transforms are equal. -/
theorem eq_iff_additiveTransform_eq_of_isMultiplicative {R : Type*} [CommSemiring R]
    {f g : ArithmeticFunction R} (hf : f.IsMultiplicative) (hg : g.IsMultiplicative) :
    f = g ↔ additiveTransform f = additiveTransform g := by
  refine ⟨fun h ↦ h ▸ rfl, fun h ↦ ?_⟩
  rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers f hf g hg]
  intro p i hp
  rcases eq_or_ne i 0 with rfl | hi
  · simp [hf.map_one, hg.map_one]
  · have hpi := DFunLike.congr_fun h (p ^ i)
    rwa [additiveTransform_prime_pow f hp hi, additiveTransform_prime_pow g hp hi] at hpi

/-- Repaired divisor-local equivalence for multiplicative functions: two multiplicative functions
agree on all divisors of `n` if and only if their additive transforms agree on all divisors of
`n`. -/
theorem eqOn_divisors_iff_additiveTransform_eqOn_divisors {R : Type*} [CommSemiring R]
    {f g : ArithmeticFunction R} (hf : f.IsMultiplicative) (hg : g.IsMultiplicative) (n : ℕ) :
    (∀ d ∈ n.divisors, f d = g d) ↔
      (∀ d ∈ n.divisors, additiveTransform f d = additiveTransform g d) := by
  constructor
  · intro h d hd
    have hd_mem := Nat.mem_divisors.mp hd
    simp only [additiveTransform_apply]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hq_mem : p ^ d.factorization p ∈ n.divisors :=
      Nat.mem_divisors.mpr ⟨dvd_trans (Nat.ordProj_dvd d p) hd_mem.1, hd_mem.2⟩
    rw [h _ hq_mem]
  · intro h d hd
    have hd_mem := Nat.mem_divisors.mp hd
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    rw [hf.multiplicative_factorization f hd0, hg.multiplicative_factorization g hd0,
      Finsupp.prod, Finsupp.prod, Nat.support_factorization]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hα : d.factorization p ≠ 0 :=
      Finsupp.mem_support_iff.mp (Nat.support_factorization d ▸ hp)
    have hq_mem : p ^ d.factorization p ∈ n.divisors :=
      Nat.mem_divisors.mpr ⟨dvd_trans (Nat.ordProj_dvd d p) hd_mem.1, hd_mem.2⟩
    have hq_eq := h _ hq_mem
    rwa [additiveTransform_prime_pow f hp_prime hα,
      additiveTransform_prime_pow g hp_prime hα] at hq_eq

/-- Counterexample showing that pointwise agreement `f n = g n` does not imply
`additiveTransform f n = additiveTransform g n` for multiplicative `f, g`: at `n = 6`, with
`f = id` and `g = prodPrimeFactors (fun p ↦ if p = 2 then 3 else if p = 3 then 2 else 1)`,
`f 6 = g 6 = 6` while `additiveTransform f 6 = 12 ≠ 13 = additiveTransform g 6`. -/
theorem exists_isMultiplicative_eq_at_additiveTransform_ne :
    ∃ f g : ArithmeticFunction ℝ, ∃ n : ℕ, 1 ≤ n ∧ f.IsMultiplicative ∧ g.IsMultiplicative ∧
      f n = g n ∧ additiveTransform f n ≠ additiveTransform g n := by
  let f : ArithmeticFunction ℝ := (ArithmeticFunction.id : ArithmeticFunction ℕ)
  let h : ℕ → ℝ := fun p ↦ if p = 2 then 3 else if p = 3 then 2 else 1
  let g : ArithmeticFunction ℝ := prodPrimeFactors h
  have h6 : (6 : ℕ) = 2 * 3 := by norm_num
  have hcop : Nat.Coprime 2 3 := by decide
  have hf_mult : f.IsMultiplicative := isMultiplicative_id.natCast
  have hg_mult : g.IsMultiplicative := IsMultiplicative.prodPrimeFactors h
  have hg2 : g 2 = 3 := by
    simp [g, prodPrimeFactors_apply, Nat.prime_two.primeFactors, h]
  have hg3 : g 3 = 2 := by
    simp [g, prodPrimeFactors_apply, Nat.prime_three.primeFactors, h]
  refine ⟨f, g, 6, by norm_num, hf_mult, hg_mult, ?_, ?_⟩
  · rw [h6, hf_mult.map_mul_of_coprime hcop, hg_mult.map_mul_of_coprime hcop, hg2, hg3]
    simp only [f, natCoe_apply, ArithmeticFunction.id_apply]
    norm_num
  · rw [h6, additiveTransform_mul_of_coprime_ring f hcop,
      additiveTransform_mul_of_coprime_ring g hcop,
      additiveTransform_prime f Nat.prime_two, additiveTransform_prime f Nat.prime_three,
      additiveTransform_prime g Nat.prime_two, additiveTransform_prime g Nat.prime_three,
      hg2, hg3]
    simp [f]
    norm_num

/-- Counterexample showing that pointwise agreement `additiveTransform f n = additiveTransform g n`
does not imply `f n = g n` for multiplicative `f, g` (even strictly positive completely
multiplicative functions): at `n = 6`, with `f = ζ` and `g` completely multiplicative satisfying
`g 2 = 5 / 6` and `g 3 = 5 / 4`, `additiveTransform f 6 = additiveTransform g 6 = 5` while
`f 6 = 1 ≠ 25 / 24 = g 6`. -/
theorem exists_isMultiplicative_additiveTransform_eq_ne :
    ∃ f g : ArithmeticFunction ℝ, ∃ n : ℕ, 1 ≤ n ∧ f.IsMultiplicative ∧ g.IsMultiplicative ∧
      additiveTransform f n = additiveTransform g n ∧ f n ≠ g n := by
  let f : ArithmeticFunction ℝ := (ζ : ArithmeticFunction ℕ)
  let g : ArithmeticFunction ℝ :=
    ⟨fun k ↦ if k = 0 then 0 else ((5 / 6 : ℝ) ^ k.factorization 2) *
        ((5 / 4 : ℝ) ^ k.factorization 3),
      ite_eq_left rfl⟩
  have hg_mult : g.IsMultiplicative := by
    refine IsMultiplicative.iff_ne_zero.mpr ⟨by simp [g], fun {a b} ha hb _ ↦ ?_⟩
    have hab : a * b ≠ 0 := mul_ne_zero ha hb
    simp only [g, coe_mk, hab, ↓reduceIte, ha, hb, Nat.factorization_mul ha hb,
      Finsupp.add_apply, pow_add]
    ring
  have h6 : (6 : ℕ) = 2 * 3 := by norm_num
  have hcop : Nat.Coprime 2 3 := by decide
  have hg2 : g 2 = 5 / 6 := by
    have h23 : (2 : ℕ).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by decide)
    simp [g, Nat.prime_two.factorization_self, h23]
  have hg3 : g 3 = 5 / 4 := by
    have h32 : (3 : ℕ).factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by decide)
    simp [g, Nat.prime_three.factorization_self, h32]
  refine ⟨f, g, 6, by norm_num, isMultiplicative_zeta.natCast, hg_mult, ?_, ?_⟩
  · rw [h6, additiveTransform_mul_of_coprime_ring f hcop,
      additiveTransform_mul_of_coprime_ring g hcop,
      additiveTransform_prime f Nat.prime_two, additiveTransform_prime f Nat.prime_three,
      additiveTransform_prime g Nat.prime_two, additiveTransform_prime g Nat.prime_three,
      hg2, hg3]
    simp only [f, natCoe_apply, zeta_apply, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.cast_one]
    norm_num
  · rw [h6, hg_mult.map_mul_of_coprime hcop, hg2, hg3]
    simp only [f, natCoe_apply, zeta_apply, mul_eq_zero, OfNat.ofNat_ne_zero, or_self,
      ↓reduceIte, Nat.cast_one]
    norm_num

/-- Complex-valued instantiation sanity check for `additiveTransform` and `IsAdditiveTransform`. -/
theorem isAdditiveTransform_complex_zeta :
    IsAdditiveTransform ((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)
      (additiveTransform ((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)) :=
  isAdditiveTransform_additiveTransform _

/-- Non-vacuity check for `IsCompletelyAdditiveTransform` and `IsLAdditive`:
`f = (ArithmeticFunction.id : ArithmeticFunction ℂ).pmul (Ω : ArithmeticFunction ℕ)` is nonzero
(`f 2 = 2 ≠ 0`), satisfies `IsCompletelyAdditiveTransform f f`, and is `L`-additive. -/
theorem isCompletelyAdditiveTransform_id_pmul_cardFactors :
    let f : ArithmeticFunction ℂ :=
      (ArithmeticFunction.id : ArithmeticFunction ℂ).pmul (Ω : ArithmeticFunction ℕ)
    f ≠ 0 ∧ IsCompletelyAdditiveTransform f f ∧ IsLAdditive f := by
  let f : ArithmeticFunction ℂ :=
    (ArithmeticFunction.id : ArithmeticFunction ℂ).pmul (Ω : ArithmeticFunction ℕ)
  have hleib : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 →
      f (m * n) = (m : ℂ) * f n + (n : ℂ) * f m := fun {m n} hm hn ↦ by
    simp only [f, pmul_apply, natCoe_apply, ArithmeticFunction.id_apply, Nat.cast_mul,
      cardFactors_mul hm hn, Nat.cast_add]
    ring
  have hcat : IsCompletelyAdditiveTransform f f :=
    ⟨⟨fun _ _ _ _ ↦ rfl, fun hm hn _ ↦ hleib hm hn⟩, hleib⟩
  have hne : f ≠ 0 := by
    intro h0
    have h2 := DFunLike.congr_fun h0 2
    simp only [f, pmul_apply, natCoe_apply, ArithmeticFunction.id_apply,
      cardFactors_apply_prime Nat.prime_two, Nat.cast_ofNat, Nat.cast_one, mul_one,
      zero_apply] at h2
    norm_num at h2
  exact ⟨hne, hcat, hcat.isLAdditive⟩

end AdditivePartnerAndEquivalence

end Papers.arxiv_2312_08929

end
