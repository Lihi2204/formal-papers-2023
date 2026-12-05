module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard F. Bartels, "Generalized Loewy
   length of Cohen-Macaulay local and graded rings", arXiv:2308.14932v3,
   https://arxiv.org/abs/2308.14932, DOI: https://doi.org/10.1016/j.jalgebra.2024.05.003.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Regular.Basic
public import Mathlib.Algebra.Regular.SMul
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Order.Lattice.Nat
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Cyclotomic Factorization, Primitive Roots, and Bivariate Homogenizations

This module develops, under standard Lean axioms, the arithmetic and polynomial-ring results
used to compute the generalized Loewy length of one-dimensional hypersurface rings over finite
fields in Section 3 of Bartels (`arXiv:2308.14932v3`).

## Main declarations

* `IsPrimitiveRootMod`, `irreducible_cyclotomic_zmod_of_isPrimitiveRootMod`, `leastModOrder`,
  `cyclotomic_factorization_zmod`, `cyclotomic_prime_pow_eq_sum`: primitive roots mod $n \ge 1$
  and factorization/expansion of cyclotomic polynomials over prime fields.
* `not_isPrimitiveRootMod_and_pow_pred_ne_one`,
  `isPrimitiveRootMod_sq_mod_prime_counterexample`,
  `isPrimitiveRootMod_prime_two_counterexample`, `primitiveRootMod_prime_pow_tfae`: discrepancy
  witnesses and repaired prime-power primitive-root equivalence for odd primes $p > 2$.
* `homogenizeFin2`, `irreducible_homogenizeFin2`, `exists_monic_irreducible_degree_two`,
  `isRegular_quotient_linearProduct_of_irreducible_quad`: bivariate homogenization and quadratic
  homogeneous nonzerodivisors over finite fields.
* `X_pow_prime_pow_add_eq_mul_prod_homogenizeFin2_cyclotomic_zmod2`,
  `factorization_X_pow_prime_pow_add_zmod2`, `isRegular_quad_quotient_fermatHypersurface_zmod2`:
  factorization of $X_0^{p^m} + X_1^{p^m}$ over $\mathbb{F}_2$ and regularity of
  $X_0^2 + X_0 X_1 + X_1^2$ modulo $X_0 X_1 (X_0^{2^n p^m} + X_1^{2^n p^m})$.

## Source correspondence

* Lemmas 3.9–3.10 (`main.tex` lines 215–217): `leastModOrder`, `leastModOrder_eq_orderOf`,
  `cyclotomic_factorization_zmod`, `cyclotomic_prime_pow_eq_sum`.
* Lemma 3.11 (`main.tex` lines 218–221): `primitiveRootMod_prime_pow_tfae`,
  `not_isPrimitiveRootMod_and_pow_pred_ne_one`,
  `isPrimitiveRootMod_sq_mod_prime_counterexample`,
  `isPrimitiveRootMod_prime_two_counterexample`.
* Propositions 3.5 & 3.12 algebraic core (`main.tex` lines 189–196, 222–243):
  `exists_monic_irreducible_degree_two`, `isRegular_quotient_linearProduct_of_irreducible_quad`,
  `exists_homogeneous_quad_regular_quotient_linearProduct`,
  `factorization_X_pow_prime_pow_add_zmod2`, `isRegular_quad_quotient_fermatHypersurface_zmod2`,
  `isRegular_quad_quotient_of_isPrimitiveRootMod_sq`,
  `isRegular_quad_quotient_pow_one_of_isPrimitiveRootMod`.

## Formalization notes

* Lemma 3.11 (`main.tex` lines 218–221, citing `[2, Proposition 3.4.1]`) has two minor
  transcription slips: (a) assertion (1) prints $g^{p-1} \neq 1 \bmod p$ instead of $\bmod p^2$,
  which is unsatisfiable by Fermat's little theorem
  (`not_isPrimitiveRootMod_and_pow_pred_ne_one`, `isPrimitiveRootMod_sq_mod_prime_counterexample`);
  and (b) oddness $p > 2$ is omitted, whereas for $p = 2, g = 3$, $3$ is a primitive root mod $4$
  with $3^{2-1} \not\equiv 1 \pmod{4}$ but not mod $8$
  (`isPrimitiveRootMod_prime_two_counterexample`). Restoring $\bmod p^2$ and $p > 2$ yields
  `primitiveRootMod_prime_pow_tfae`; Proposition 3.12 ($p > 3$ prime) is unaffected.
-/

public section
namespace Papers.arxiv_2308_14932

/-! ### 1. Primitive roots modulo `n` -/

/-- `g` is a primitive root modulo `n` when `n ≥ 1`, `g` maps to a unit in `ZMod n`, and its
multiplicative order in `ZMod n` equals `Nat.totient n`. -/
def IsPrimitiveRootMod (g n : ℕ) : Prop :=
  1 ≤ n ∧ IsUnit (g : ZMod n) ∧ orderOf (g : ZMod n) = Nat.totient n
theorem isPrimitiveRootMod_def (g n : ℕ) : IsPrimitiveRootMod g n ↔
    1 ≤ n ∧ IsUnit (g : ZMod n) ∧ orderOf (g : ZMod n) = Nat.totient n := by rfl
private lemma orderOf_unitOfCoprime_eq {g n : ℕ} (h : g.Coprime n) :
    orderOf (ZMod.unitOfCoprime g h) = orderOf (g : ZMod n) := by
  simpa [ZMod.coe_unitOfCoprime] using
    (orderOf_injective (Units.coeHom (ZMod n)) Units.val_injective (ZMod.unitOfCoprime g h)).symm
@[simp, grind =]
theorem isPrimitiveRootMod_iff (g n : ℕ) : IsPrimitiveRootMod g n ↔
    1 ≤ n ∧ ∃ h : g.Coprime n, orderOf (ZMod.unitOfCoprime g h) = Nat.totient n := by
  rw [isPrimitiveRootMod_def, ZMod.isUnit_iff_coprime]
  exact ⟨fun ⟨hn, hc, ho⟩ ↦ ⟨hn, hc, (orderOf_unitOfCoprime_eq hc).trans ho⟩,
    fun ⟨hn, hc, ho⟩ ↦ ⟨hn, hc, (orderOf_unitOfCoprime_eq hc).symm.trans ho⟩⟩
theorem isPrimitiveRootMod_iff_of_coprime {g n : ℕ} (hn : 1 ≤ n) (h : g.Coprime n) :
    IsPrimitiveRootMod g n ↔ orderOf (ZMod.unitOfCoprime g h) = Nat.totient n := by
  rw [isPrimitiveRootMod_iff]; exact ⟨fun ⟨_, _, hord⟩ ↦ hord, fun hord ↦ ⟨hn, h, hord⟩⟩
theorem isPrimitiveRootMod_iff_zpowers_eq_top {g n : ℕ} (hn : 1 ≤ n) : IsPrimitiveRootMod g n ↔
    ∃ h : g.Coprime n, Subgroup.zpowers (ZMod.unitOfCoprime g h) = ⊤ := by
  have : NeZero n := ⟨by omega⟩; rw [isPrimitiveRootMod_iff]
  refine ⟨fun ⟨_, hcop, hord⟩ ↦ ⟨hcop, ?_⟩, fun ⟨hcop, htop⟩ ↦ ⟨hn, hcop, ?_⟩⟩
  · apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hord, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  · have hcard : Nat.card ↥(Subgroup.zpowers (ZMod.unitOfCoprime g hcop)) =
        Nat.card ↥(⊤ : Subgroup (ZMod n)ˣ) := by rw [htop]
    rw [Nat.card_zpowers] at hcard
    simpa [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] using hcard

/-- If a prime `q` does not divide `n` and is a primitive root modulo `n`, then `cyclotomic n` is
irreducible over `ZMod q`. -/
theorem irreducible_cyclotomic_zmod_of_isPrimitiveRootMod {q n : ℕ}
    (hq : q.Prime) (hqn : ¬ q ∣ n) (hprim : IsPrimitiveRootMod q n) :
    Irreducible (Polynomial.cyclotomic n (ZMod q)) := by
  have : Fact q.Prime := ⟨hq⟩; have hcop : q.Coprime n := hq.coprime_iff_not_dvd.mpr hqn
  refine ZMod.irreducible_of_dvd_cyclotomic_of_natDegree hqn dvd_rfl ?_
  rw [Polynomial.natDegree_cyclotomic]
  exact ((isPrimitiveRootMod_iff_of_coprime hprim.1 hcop).mp hprim).symm

/-! ### 2. Factorization of cyclotomic polynomials over prime fields -/

/-- The least positive integer `d` such that `q ^ d ≡ 1 [MOD n]`. -/
noncomputable def leastModOrder (q n : ℕ) : ℕ := sInf {d : ℕ | 1 ≤ d ∧ q ^ d ≡ 1 [MOD n]}
theorem leastModOrder_def (q n : ℕ) :
    leastModOrder q n = sInf {d : ℕ | 1 ≤ d ∧ q ^ d ≡ 1 [MOD n]} := by rfl

/-- For `n ≥ 1` and `q.Coprime n`, `leastModOrder q n` equals the order of `q` in `(ZMod n)ˣ`. -/
theorem leastModOrder_eq_orderOf_of_coprime {q n : ℕ} (hn_pos : 1 ≤ n) (hq : q.Coprime n) :
    leastModOrder q n = orderOf (ZMod.unitOfCoprime q hq) := by
  have : NeZero n := ⟨by omega⟩
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime q hq
  have hiff : ∀ d : ℕ, q ^ d ≡ 1 [MOD n] ↔ orderOf u ∣ d := fun d ↦ by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one, orderOf_dvd_iff_pow_eq_one,
      ← Units.val_inj, Units.val_pow_eq_pow_val, Units.val_one, ZMod.coe_unitOfCoprime]
  have hmem : orderOf u ∈ {d : ℕ | 1 ≤ d ∧ q ^ d ≡ 1 [MOD n]} :=
    ⟨orderOf_pos u, (hiff (orderOf u)).mpr dvd_rfl⟩
  exact le_antisymm (Nat.sInf_le hmem)
    (le_csInf ⟨orderOf u, hmem⟩ fun d ⟨hd1, hdmod⟩ ↦ Nat.le_of_dvd hd1 ((hiff d).mp hdmod))

/-- For a prime `q` not dividing `n ≥ 1`, `leastModOrder q n` equals the order of `q` mod `n`. -/
theorem leastModOrder_eq_orderOf {q n : ℕ} (hq : q.Prime) (hn_pos : 1 ≤ n) (hqn : ¬ q ∣ n) :
    leastModOrder q n = orderOf (ZMod.unitOfCoprime q (hq.coprime_iff_not_dvd.mpr hqn)) :=
  leastModOrder_eq_orderOf_of_coprime hn_pos (hq.coprime_iff_not_dvd.mpr hqn)

/-- For a prime `q` not dividing `n ≥ 1`, `leastModOrder q n` is positive. -/
theorem one_le_leastModOrder {q n : ℕ} (hq : q.Prime) (hn_pos : 1 ≤ n) (hqn : ¬ q ∣ n) :
    1 ≤ leastModOrder q n := by
  have : NeZero n := ⟨by omega⟩; exact (leastModOrder_eq_orderOf hq hn_pos hqn).symm ▸ orderOf_pos _

/-- For a prime `q` not dividing `n ≥ 1`, `leastModOrder q n` divides `Nat.totient n`. -/
theorem leastModOrder_dvd_totient {q n : ℕ} (hq : q.Prime) (hn_pos : 1 ≤ n) (hqn : ¬ q ∣ n) :
    leastModOrder q n ∣ Nat.totient n := by
  have : NeZero n := ⟨by omega⟩
  rw [leastModOrder_eq_orderOf hq hn_pos hqn, ← ZMod.card_units_eq_totient]; exact orderOf_dvd_card

/-- Over `ZMod q` (`q` prime, `n ≥ 1`, `q ∤ n`), `cyclotomic n (ZMod q)` factors into
`Nat.totient n / leastModOrder q n` distinct monic irreducible polynomials of degree
`leastModOrder q n`. -/
theorem cyclotomic_factorization_zmod {q n : ℕ} (hq : q.Prime) (hn_pos : 1 ≤ n) (hqn : ¬ q ∣ n) :
    ∃ S : Finset (Polynomial (ZMod q)), S.card = Nat.totient n / leastModOrder q n ∧
      (∀ P ∈ S, P.Monic ∧ Irreducible P ∧ P.natDegree = leastModOrder q n) ∧
      Polynomial.cyclotomic n (ZMod q) = ∏ P ∈ S, P := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have hcop : q.Coprime n := hq.coprime_iff_not_dvd.mpr hqn
  have hcard : Fintype.card (ZMod q) = q ^ 1 := by simp [ZMod.card]
  have : NeZero (n : ZMod q) := ⟨fun h0 ↦ hqn ((ZMod.natCast_eq_zero_iff n q).mp h0)⟩
  let Φ : Polynomial (ZMod q) := Polynomial.cyclotomic n (ZMod q)
  have hΦ0 : Φ ≠ 0 := Polynomial.cyclotomic_ne_zero n (ZMod q)
  let M : Multiset (Polynomial (ZMod q)) := UniqueFactorizationMonoid.normalizedFactors Φ
  have hunit_eq : orderOf (ZMod.unitOfCoprime (q ^ 1) (hcop.pow_left 1)) = leastModOrder q n := by
    rw [leastModOrder_eq_orderOf hq hn_pos hqn]; congr 1; ext; simp
  have hmonic : ∀ P ∈ M, P.Monic := fun P hP ↦ by
    rw [← UniqueFactorizationMonoid.normalize_normalized_factor P hP]
    exact Polynomial.monic_normalize (UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hP)
  have hnodup : M.Nodup := (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors
    hΦ0).mp (Polynomial.squarefree_cyclotomic n (ZMod q))
  refine ⟨M.toFinset, ?_, fun P hPS ↦ ?_, ?_⟩
  · change (UniqueFactorizationMonoid.normalizedFactors Φ).toFinset.card = _
    rw [Polynomial.normalizedFactors_cyclotomic_card hcard hcop, hunit_eq]
  · have hPM : P ∈ M := Multiset.mem_toFinset.mp hPS
    exact ⟨hmonic P hPM, UniqueFactorizationMonoid.irreducible_of_normalized_factor P hPM,
      (Polynomial.natDegree_of_mem_normalizedFactors_cyclotomic hcard hcop hPM).trans hunit_eq⟩
  · rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr hnodup, Multiset.map_id']
    exact Polynomial.eq_of_monic_of_associated (Polynomial.cyclotomic.monic n (ZMod q))
      (by simpa using Polynomial.monic_multiset_prod_of_monic M id hmonic)
      (UniqueFactorizationMonoid.prod_normalizedFactors hΦ0).symm

/-! ### 3. Prime-power cyclotomic polynomials -/

/-- For any commutative ring `R`, prime `p`, and `m ≥ 1`,
`cyclotomic (p ^ m) R = ∑ j ∈ Finset.range p, X ^ (j * p ^ (m - 1))`. -/
theorem cyclotomic_prime_pow_eq_sum {R : Type*} [CommRing R] {p m : ℕ}
    (hp : p.Prime) (hm : 1 ≤ m) : Polynomial.cyclotomic (p ^ m) R =
      ∑ j ∈ Finset.range p, (Polynomial.X : Polynomial R) ^ (j * p ^ (m - 1)) := by
  conv_lhs => rw [← Nat.sub_add_cancel hm]
  rw [Polynomial.cyclotomic_prime_pow_eq_geom_sum hp]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← pow_mul, mul_comm]

/-! ### 4. Primitive roots modulo prime powers and statement discrepancy counterexamples -/

/-- For every prime `p` and `g : ℕ`, `IsPrimitiveRootMod g p ∧ (g : ZMod p) ^ (p - 1) ≠ 1` is
false because any primitive root modulo `p` has order `p - 1` in `ZMod p`. -/
theorem not_isPrimitiveRootMod_and_pow_pred_ne_one {p : ℕ} (hp : p.Prime) (g : ℕ) :
    ¬ (IsPrimitiveRootMod g p ∧ (g : ZMod p) ^ (p - 1) ≠ 1) := by
  rintro ⟨hprim, hne⟩
  have hord : orderOf (g : ZMod p) = p - 1 := by simpa [Nat.totient_prime hp] using hprim.2.2
  exact hne (hord ▸ pow_orderOf_eq_one (g : ZMod p))

/-- Concrete witness `p = 5, g = 2`: `2` is a primitive root modulo `25`, while the modulo-`5`
conjunction `IsPrimitiveRootMod 2 5 ∧ (2 : ZMod 5) ^ (5 - 1) ≠ 1` fails. -/
theorem isPrimitiveRootMod_sq_mod_prime_counterexample :
    Nat.Prime 5 ∧ 0 < 2 ∧ IsPrimitiveRootMod 2 (5 ^ 2) ∧
      ¬ (IsPrimitiveRootMod 2 5 ∧ (2 : ZMod 5) ^ (5 - 1) ≠ 1) := by
  refine ⟨by decide, by decide, ?_, not_isPrimitiveRootMod_and_pow_pred_ne_one (by decide) 2⟩
  rw [isPrimitiveRootMod_def]
  refine ⟨by decide, (ZMod.isUnit_iff_coprime 2 25).mpr (by decide), ?_⟩
  rw [show Nat.totient (5 ^ 2) = 20 by decide, orderOf_eq_iff (by decide)]
  refine ⟨by decide, fun m hm20 hm0 ↦ ?_⟩; lift m to Fin 20 using hm20; revert hm0 m; decide

/-- Concrete witness `p = 2, g = 3`: `3` is a primitive root modulo `4` with
`(3 : ZMod 4) ^ (2 - 1) ≠ 1`, yet `3` is not a primitive root modulo `8`. -/
theorem isPrimitiveRootMod_prime_two_counterexample :
    Nat.Prime 2 ∧ 0 < 3 ∧ IsPrimitiveRootMod 3 (2 ^ 2) ∧
      (3 : ZMod (2 ^ 2)) ^ (2 - 1) ≠ 1 ∧ ¬ (∀ i ≥ 2, IsPrimitiveRootMod 3 (2 ^ i)) := by
  refine ⟨Nat.prime_two, by decide, ?_, by decide, fun hall ↦ ?_⟩
  · rw [isPrimitiveRootMod_def]
    refine ⟨by decide, (ZMod.isUnit_iff_coprime 3 4).mpr (by decide), ?_⟩
    rw [show Nat.totient (2 ^ 2) = 2 by decide, orderOf_eq_iff (by decide)]
    refine ⟨by decide, fun m hm2 hm0 ↦ ?_⟩; interval_cases m; decide
  · have hdvd : orderOf (3 : ZMod 8) ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr (by decide)
    have hord : orderOf (3 : ZMod 8) = 4 := (hall 3 (by decide)).2.2.trans (by decide)
    rw [hord] at hdvd; omega

/-- For an odd prime `p > 2` and any `g : ℕ`, `IsPrimitiveRootMod g p ∧
(g : ZMod (p ^ 2)) ^ (p - 1) ≠ 1`, `IsPrimitiveRootMod g (p ^ 2)`, and
`∀ i ≥ 2, IsPrimitiveRootMod g (p ^ i)` are equivalent. -/
theorem primitiveRootMod_prime_pow_tfae {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (g : ℕ) :
    List.TFAE [IsPrimitiveRootMod g p ∧ (g : ZMod (p ^ 2)) ^ (p - 1) ≠ 1,
      IsPrimitiveRootMod g (p ^ 2), ∀ i ≥ 2, IsPrimitiveRootMod g (p ^ i)] := by
  tfae_have 1 → 3 := by
    rintro ⟨hprim_p, hne⟩ i hi
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    obtain ⟨_, hcop1, hord1⟩ := (isPrimitiveRootMod_iff g p).mp hprim_p
    have htot_p : Nat.totient p = p - 1 := Nat.totient_prime hp
    have hcop_i : g.Coprime (p ^ (m + 1)) := hcop1.pow_right (m + 1)
    rw [isPrimitiveRootMod_iff_of_coprime (Nat.one_le_pow _ _ hp.pos) hcop_i,
      Nat.totient_prime_pow_succ hp m]
    let u : (ZMod (p ^ (m + 1)))ˣ := ZMod.unitOfCoprime g hcop_i
    have hg_mod_p : (((g : ℤ) ^ (p - 1) - 1 : ℤ) : ZMod p) = 0 := by
      have hg1 : (g : ZMod p) ^ (p - 1) = 1 := by
        rw [← hprim_p.2.2.trans htot_p, pow_orderOf_eq_one]
      simp [hg1]
    obtain ⟨a, ha_eq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hg_mod_p
    have hgp : (g : ℤ) ^ (p - 1) = 1 + (p : ℤ) * a := by linarith
    have ha_ndvd : ¬ (p : ℤ) ∣ a := by
      rintro ⟨b, rfl⟩; apply hne
      have hp2_zero : ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) = 0 := by
        rw [← pow_two, ← Nat.cast_pow, ZMod.natCast_self]
      simpa [← mul_assoc, hp2_zero] using congrArg (Int.cast : ℤ → ZMod (p ^ 2)) hgp
    have hord_pow : orderOf (u ^ (p - 1)) = p ^ m := by
      have hcoe : ((u ^ (p - 1) : (ZMod (p ^ (m + 1)))ˣ) : ZMod (p ^ (m + 1))) = 1 + p * a := by
        simpa [u, ZMod.coe_unitOfCoprime] using congrArg (Int.cast : ℤ → ZMod (p ^ (m + 1))) hgp
      have hinj := orderOf_injective (Units.coeHom (ZMod (p ^ (m + 1)))) Units.val_injective
        (u ^ (p - 1))
      rw [Units.coeHom_apply, hcoe] at hinj
      exact hinj.symm.trans (ZMod.orderOf_one_add_mul_prime hp (by omega) a ha_ndvd m)
    have hdvd_pm : p ^ m ∣ orderOf u := by
      rw [← hord_pow, orderOf_dvd_iff_pow_eq_one, ← pow_mul, mul_comm, pow_mul,
        pow_orderOf_eq_one, one_pow]
    have hdvd_pm1 : p - 1 ∣ orderOf u := by
      let ψ := ZMod.unitsMap (dvd_pow_self p (by omega : m + 1 ≠ 0))
      have hψu : ψ u = ZMod.unitOfCoprime g hcop1 := by ext; simp [ψ, u, ZMod.unitsMap_def]
      have hd := orderOf_map_dvd ψ u; rwa [hψu, hord1, htot_p] at hd
    have hcop_ord : (p ^ m).Coprime (p - 1) :=
      ((Nat.coprime_self_sub_right hp.pos).mpr (Nat.coprime_one_right p)).pow_left m
    have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have hord_dvd : orderOf u ∣ p ^ m * (p - 1) := by
      rw [← Nat.totient_prime_pow_succ hp m, ← ZMod.card_units_eq_totient]; exact orderOf_dvd_card
    exact Nat.dvd_antisymm hord_dvd (hcop_ord.mul_dvd_of_dvd_of_dvd hdvd_pm hdvd_pm1)
  tfae_have 3 → 2 := fun h ↦ h 2 le_rfl
  tfae_have 2 → 1 := by
    intro h2
    obtain ⟨hcop2, htop2⟩ :=
      (isPrimitiveRootMod_iff_zpowers_eq_top (Nat.one_le_pow 2 p hp.pos)).mp h2
    have hcop1 : g.Coprime p := (Nat.coprime_pow_right_iff (by decide : 0 < 2) g p).mp hcop2
    refine ⟨(isPrimitiveRootMod_iff_zpowers_eq_top hp.pos).mpr ⟨hcop1, ?_⟩, fun hpow ↦ ?_⟩
    · have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
      let φ := ZMod.unitsMap (dvd_pow_self p (by decide : 2 ≠ 0))
      have hφ : φ (ZMod.unitOfCoprime g hcop2) = ZMod.unitOfCoprime g hcop1 := by
        ext; simp [φ, ZMod.unitsMap_def]
      rw [← hφ, ← MonoidHom.map_zpowers, htop2]
      exact Subgroup.map_top_of_surjective φ (ZMod.unitsMap_surjective _)
    · have hdvd : orderOf (g : ZMod (p ^ 2)) ∣ p - 1 := orderOf_dvd_iff_pow_eq_one.mpr hpow
      have htot2 : Nat.totient (p ^ 2) = p * (p - 1) := by
        simpa using Nat.totient_prime_pow hp (by decide : 0 < 2)
      rw [h2.2.2, htot2] at hdvd
      have := Nat.le_of_dvd (by omega) hdvd
      have := lt_mul_of_one_lt_left (by omega : 0 < p - 1) (by omega : 1 < p)
      omega
  tfae_finish

/-! ### 5. Bivariate polynomial homogenization and regularity criteria -/

section Homogenize
open MvPolynomial

/-- Bivariate homogenization of `f : Polynomial k` of degree `f.natDegree`. -/
noncomputable def homogenizeFin2 {k : Type*} [CommSemiring k] (f : Polynomial k) :
    MvPolynomial (Fin 2) k :=
  ∑ j ∈ Finset.range (f.natDegree + 1), C (f.coeff j) * X 0 ^ j * X 1 ^ (f.natDegree - j)
theorem homogenizeFin2_def {k : Type*} [CommSemiring k] (f : Polynomial k) :
    homogenizeFin2 f = ∑ j ∈ Finset.range (f.natDegree + 1),
      C (f.coeff j) * X 0 ^ j * X 1 ^ (f.natDegree - j) := by rfl

/-- Evaluating `X 0 ↦ Polynomial.X` and `X 1 ↦ 1` on `homogenizeFin2 f` recovers `f`. -/
@[simp, grind =]
theorem eval_one_homogenizeFin2 {k : Type*} [CommSemiring k] (f : Polynomial k) :
    aeval (Fin.cons (Polynomial.X : Polynomial k) 1) (homogenizeFin2 f) = f := by
  rw [homogenizeFin2_def, map_sum]; simp only [map_mul, map_pow, aeval_C, Polynomial.algebraMap_eq,
    aeval_X, Fin.cons_zero, Fin.cons_one, Pi.one_apply, one_pow, mul_one]
  exact (Polynomial.as_sum_range_C_mul_X_pow f).symm

/-- For every `f : Polynomial k`, `homogenizeFin2 f` is homogeneous of degree `f.natDegree`. -/
theorem isHomogeneous_homogenizeFin2 {k : Type*} [CommSemiring k] (f : Polynomial k) :
    (homogenizeFin2 f).IsHomogeneous f.natDegree := by
  rw [homogenizeFin2_def]; refine IsHomogeneous.sum _ _ _ fun j hj ↦ ?_
  have hj_le : j ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simpa [Nat.add_sub_of_le hj_le] using (isHomogeneous_C_mul_X_pow (f.coeff j) (0 : Fin 2) j).mul
    (isHomogeneous_X_pow (1 : Fin 2) (f.natDegree - j))

/-- `homogenizeFin2 f` is nonzero whenever `f ≠ 0`. -/
theorem homogenizeFin2_ne_zero {k : Type*} [CommSemiring k] {f : Polynomial k} (hf : f ≠ 0) :
    homogenizeFin2 f ≠ 0 := fun h0 ↦ hf (by rw [← eval_one_homogenizeFin2 f, h0, map_zero])
@[simp, grind =]
theorem homogenizeFin2_eq_zero_iff {k : Type*} [CommSemiring k] (f : Polynomial k) :
    homogenizeFin2 f = 0 ↔ f = 0 :=
  ⟨fun h ↦ by rw [← eval_one_homogenizeFin2 f, h, map_zero],
   fun h ↦ by simp [h, homogenizeFin2_def]⟩

/-- For `f ≠ 0`, the total degree of `homogenizeFin2 f` equals `f.natDegree`. -/
theorem totalDegree_homogenizeFin2 {k : Type*} [CommSemiring k] {f : Polynomial k} (hf : f ≠ 0) :
    (homogenizeFin2 f).totalDegree = f.natDegree :=
  (isHomogeneous_homogenizeFin2 f).totalDegree (homogenizeFin2_ne_zero hf)
private lemma fin2_degree_eq {m : Fin 2 →₀ ℕ} : m.degree = m 0 + m 1 := by
  rw [Finsupp.degree_apply,
    Finset.sum_subset (Finset.subset_univ _) (fun _ _ h ↦ Finsupp.notMem_support_iff.mp h),
    Fin.sum_univ_two]
private lemma aeval_cons_X_one_monomial {k : Type*} [CommSemiring k] (m : Fin 2 →₀ ℕ) (c : k) :
    aeval (Fin.cons (Polynomial.X : Polynomial k) 1) (monomial m c) =
      Polynomial.C c * Polynomial.X ^ (m 0) := by
  have hm : m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by ext i; fin_cases i <;> simp
  have hmon : monomial m c = C c * X 0 ^ m 0 * X 1 ^ m 1 := by
    conv_lhs => rw [hm, ← mul_one c, ← monomial_mul_monomial]
    rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial]; simp [mul_assoc]
  rw [hmon]; simp [Fin.cons_zero, Fin.cons_one]

/-- De-homogenization `X 0 ↦ X, X 1 ↦ 1` is injective on homogeneous bivariate polynomials. -/
theorem eq_of_isHomogeneous_of_aeval_cons_X_one_eq {k : Type*} [CommSemiring k] {d : ℕ}
    {P Q : MvPolynomial (Fin 2) k} (hP : P.IsHomogeneous d) (hQ : Q.IsHomogeneous d)
    (heval : aeval (Fin.cons (Polynomial.X : Polynomial k) 1) P =
      aeval (Fin.cons (Polynomial.X : Polynomial k) 1) Q) : P = Q := by
  have hcoeff : ∀ R : MvPolynomial (Fin 2) k, R.IsHomogeneous d →
      ∀ m : Fin 2 →₀ ℕ, m.degree = d →
        (aeval (Fin.cons (Polynomial.X : Polynomial k) 1) R).coeff (m 0) = R.coeff m := by
    intro R hR m hm
    conv_lhs => rw [R.as_sum]
    rw [map_sum, Polynomial.finsetSum_coeff]
    simp_rw [aeval_cons_X_one_monomial, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single m]
    · simp
    · intro n hn hnm
      have hn_deg : n.degree = d := by
        rw [Finsupp.degree_eq_weight_one]; exact hR (mem_support_iff.mp hn)
      split_ifs with h0
      · exfalso; apply hnm; ext i; fin_cases i
        · exact h0.symm
        · rw [fin2_degree_eq] at hm hn_deg; change n 1 = m 1; omega
      · rfl
    · intro hmem; simp [notMem_support_iff.mp hmem]
  ext m; by_cases hm : m.degree = d
  · rw [← hcoeff P hP m hm, ← hcoeff Q hQ m hm, heval]
  · rw [hP.coeff_eq_zero hm, hQ.coeff_eq_zero hm]
private lemma natDegree_aeval_cons_X_one_le {k : Type*} [CommSemiring k] {d : ℕ}
    {P : MvPolynomial (Fin 2) k} (hP : P.IsHomogeneous d) :
    (aeval (Fin.cons (Polynomial.X : Polynomial k) 1) P).natDegree ≤ d := by
  induction hP using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ ihp ihq =>
    rw [map_add]; exact (Polynomial.natDegree_add_le _ _).trans (max_le ihp ihq)
  | monomial m r hr =>
    rw [aeval_cons_X_one_monomial]
    have hm_deg : m.degree = d := by rw [Finsupp.degree_eq_weight_one]; exact hr
    have hm0 : m 0 ≤ d := by rw [← hm_deg, fin2_degree_eq]; omega
    exact (Polynomial.natDegree_C_mul_X_pow_le r (m 0)).trans hm0
private lemma isHomogeneous_left_of_mul {σ R : Type*} [CommRing R] [IsDomain R]
    {p q : MvPolynomial σ R} {d : ℕ} (hpq0 : p * q ≠ 0) (hpq : (p * q).IsHomogeneous d) :
    p.IsHomogeneous p.totalDegree := by
  classical
  have hp0 := left_ne_zero_of_mul hpq0; have hq0 := right_ne_zero_of_mul hpq0
  let supp (r : MvPolynomial σ R) :=
    (Finset.range (r.totalDegree + 1)).filter (fun i ↦ homogeneousComponent i r ≠ 0)
  have hsum : ∀ r : MvPolynomial σ R, ∑ i ∈ supp r, homogeneousComponent i r = r := fun r ↦ by
    rw [Finset.sum_filter_ne_zero]; exact sum_homogeneousComponent r
  have hne_s : ∀ {r : MvPolynomial σ R}, r ≠ 0 → (supp r).Nonempty := fun {r} hr ↦ by
    by_contra h; have hs := hsum r
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hs; exact hr hs.symm
  have hSp := hne_s hp0; have hSq := hne_s hq0
  let m := (supp p).min' hSp + (supp q).min' hSq
  have hne : homogeneousComponent m (p * q) ≠ 0 := by
    conv_lhs => rw [← hsum p, ← hsum q, Finset.sum_mul_sum, ← Finset.sum_product']
    rw [map_sum, Finset.sum_eq_single ((supp p).min' hSp, (supp q).min' hSq)]
    · rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous _ p).mul
          (homogeneousComponent_isHomogeneous _ q))]; simp only [m, ↓reduceIte]
      exact mul_ne_zero (Finset.mem_filter.mp (Finset.min'_mem _ hSp)).2
        (Finset.mem_filter.mp (Finset.min'_mem _ hSq)).2
    · intro x hx hne_x
      rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous x.1 p).mul
          (homogeneousComponent_isHomogeneous x.2 q))]
      have := Finset.min'_le _ x.1 (Finset.mem_product.mp hx).1
      have := Finset.min'_le _ x.2 (Finset.mem_product.mp hx).2
      split_ifs with heq
      · exfalso; apply hne_x; ext <;> dsimp at heq ⊢ <;> omega
      · rfl
    · exact fun h ↦ False.elim (h (Finset.mem_product.mpr
        ⟨Finset.min'_mem _ hSp, Finset.min'_mem _ hSq⟩))
  have hmin_eq : m = d := by
    rw [homogeneousComponent_of_mem hpq] at hne
    split_ifs at hne with hmd
    · exact hmd
    · exact False.elim (hne rfl)
  have htot_eq : p.totalDegree + q.totalDegree = d := by
    rw [← totalDegree_mul_of_isDomain hp0 hq0, hpq.totalDegree hpq0]
  have hp_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp
    (Finset.min'_mem _ hSp)).1)
  have hq_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp
    (Finset.min'_mem _ hSq)).1)
  have hp_min : (supp p).min' hSp = p.totalDegree := by omega
  have hSp_eq : supp p = {p.totalDegree} := by
    ext i; simp only [Finset.mem_singleton]
    refine ⟨fun hi ↦ ?_, fun hi ↦ hi ▸ hp_min ▸ Finset.min'_mem _ hSp⟩
    have := Finset.min'_le _ i hi
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi).1); omega
  conv_lhs => rw [← hsum p, hSp_eq, Finset.sum_singleton]
  exact homogeneousComponent_isHomogeneous p.totalDegree p
private lemma totalDegree_eq_zero_of_isUnit {σ R : Type*} [CommRing R] [IsDomain R]
    {u : MvPolynomial σ R} (hu : IsUnit u) : u.totalDegree = 0 := by
  obtain ⟨v, huv⟩ := hu.exists_right_inv
  have hdeg := totalDegree_mul_of_isDomain (left_ne_zero_of_mul (huv.symm ▸ one_ne_zero))
    (right_ne_zero_of_mul (huv.symm ▸ one_ne_zero))
  rw [huv, totalDegree_one] at hdeg; omega

/-- If `f` is irreducible over a field `k`, then `homogenizeFin2 f` is irreducible. -/
theorem irreducible_homogenizeFin2 {k : Type*} [Field k] {f : Polynomial k}
    (hf : Irreducible f) : Irreducible (homogenizeFin2 f) := by
  let π : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k :=
    aeval (Fin.cons (Polynomial.X : Polynomial k) 1)
  refine ⟨fun hu ↦ hf.not_isUnit (eval_one_homogenizeFin2 f ▸ hu.map π), fun P Q hPQ ↦ ?_⟩
  have hPQ0 : P * Q ≠ 0 := hPQ ▸ homogenizeFin2_ne_zero hf.ne_zero
  have hPa := isHomogeneous_left_of_mul hPQ0 (hPQ ▸ isHomogeneous_homogenizeFin2 f)
  have hQb := isHomogeneous_left_of_mul (mul_comm P Q ▸ hPQ0)
    (mul_comm P Q ▸ hPQ ▸ isHomogeneous_homogenizeFin2 f)
  have hab : P.totalDegree + Q.totalDegree = f.natDegree := by
    rw [← totalDegree_mul_of_isDomain (left_ne_zero_of_mul hPQ0) (right_ne_zero_of_mul hPQ0),
      ← hPQ, totalDegree_homogenizeFin2 hf.ne_zero]
  have hf_mul : f = π P * π Q := by rw [← map_mul, ← hPQ]; exact (eval_one_homogenizeFin2 f).symm
  have hdeg_sum : (π P).natDegree + (π Q).natDegree = P.totalDegree + Q.totalDegree := by
    rw [← Polynomial.natDegree_mul (left_ne_zero_of_mul (hf_mul ▸ hf.ne_zero))
      (right_ne_zero_of_mul (hf_mul ▸ hf.ne_zero)), ← hf_mul, hab]
  have hleP := natDegree_aeval_cons_X_one_le hPa; change (π P).natDegree ≤ P.totalDegree at hleP
  have hleQ := natDegree_aeval_cons_X_one_le hQb; change (π Q).natDegree ≤ Q.totalDegree at hleQ
  have hunit_of_deg0 : ∀ {R : MvPolynomial (Fin 2) k}, R ≠ 0 → R.totalDegree = 0 → IsUnit R := by
    intro R hR0 hRdeg; have hRC := totalDegree_eq_zero_iff_eq_C.mp hRdeg
    exact hRC ▸ (Ne.isUnit fun hc ↦ hR0 (by rw [hRC, hc, map_zero])).map C
  rcases hf.isUnit_or_isUnit hf_mul with huP | huQ
  · have := Polynomial.natDegree_eq_zero_of_isUnit huP
    exact Or.inl (hunit_of_deg0 (left_ne_zero_of_mul hPQ0) (by omega))
  · have := Polynomial.natDegree_eq_zero_of_isUnit huQ
    exact Or.inr (hunit_of_deg0 (right_ne_zero_of_mul hPQ0) (by omega))
private lemma not_dvd_of_totalDegree_gt {σ k : Type*} [CommRing k] [IsDomain k]
    {a b : MvPolynomial σ k} (hb0 : b ≠ 0) (hgt : b.totalDegree < a.totalDegree) : ¬ a ∣ b := by
  rintro ⟨c, rfl⟩
  have := totalDegree_mul_of_isDomain (left_ne_zero_of_mul hb0) (right_ne_zero_of_mul hb0); omega
private lemma linear_form_ne_zero_and_totalDegree {k : Type*} [Field k] (α : k) :
    (X 0 + C α * X 1 : MvPolynomial (Fin 2) k) ≠ 0 ∧
      (X 0 + C α * X 1 : MvPolynomial (Fin 2) k).totalDegree = 1 := by
  let L : MvPolynomial (Fin 2) k := X 0 + C α * X 1
  have hL_hom := (isHomogeneous_X k (0 : Fin 2)).add (isHomogeneous_C_mul_X α (1 : Fin 2))
  have hL0 : L ≠ 0 := fun h0 ↦ by
    have hev := congrArg (eval (Fin.cons (1 : k) 0)) h0
    simp [L, Fin.cons_zero, Fin.cons_one] at hev
  exact ⟨hL0, hL_hom.totalDegree hL0⟩
private lemma X_ne_zero_and_totalDegree {k : Type*} [Field k] (i : Fin 2) :
    (X i : MvPolynomial (Fin 2) k) ≠ 0 ∧ (X i : MvPolynomial (Fin 2) k).totalDegree = 1 :=
  ⟨X_ne_zero i, (isHomogeneous_X k i).totalDegree (X_ne_zero i)⟩
private lemma not_dvd_of_irreducible_of_pos_totalDegree_lt {σ k : Type*} [Field k]
    {H G : MvPolynomial σ k} (hG : Irreducible G) (hH1 : 1 ≤ H.totalDegree)
    (hlt : H.totalDegree < G.totalDegree) : ¬ (H ∣ G) := by
  rintro ⟨Q, hQ⟩
  rcases hG.isUnit_or_isUnit hQ with huH | huQ
  · have := totalDegree_eq_zero_of_isUnit huH; omega
  · have hdeg := totalDegree_mul_of_isDomain (left_ne_zero_of_mul (hQ ▸ hG.ne_zero))
      (right_ne_zero_of_mul (hQ ▸ hG.ne_zero))
    rw [← hQ, totalDegree_eq_zero_of_isUnit huQ] at hdeg; omega

/-- If `f` is irreducible over `k` (`2 ≤ f.natDegree`), `X 1` does not divide `homogenizeFin2 f`. -/
theorem not_X_one_dvd_homogenizeFin2 {k : Type*} [Field k] {f : Polynomial k}
    (hf : Irreducible f) (hdeg : 2 ≤ f.natDegree) :
    ¬ ((X 1 : MvPolynomial (Fin 2) k) ∣ homogenizeFin2 f) := by
  obtain ⟨_, hXdeg⟩ := X_ne_zero_and_totalDegree (k := k) 1
  refine not_dvd_of_irreducible_of_pos_totalDegree_lt (irreducible_homogenizeFin2 hf)
    (by omega) ?_
  rw [hXdeg, totalDegree_homogenizeFin2 hf.ne_zero]; omega

/-- If `f` is irreducible over `k` (`2 ≤ f.natDegree`), `X 0 + C α * X 1 ∤ homogenizeFin2 f`. -/
theorem not_X_zero_add_C_mul_X_one_dvd_homogenizeFin2 {k : Type*} [Field k] {f : Polynomial k}
    (hf : Irreducible f) (hdeg : 2 ≤ f.natDegree) (α : k) :
    ¬ ((X 0 + C α * X 1 : MvPolynomial (Fin 2) k) ∣ homogenizeFin2 f) := by
  obtain ⟨_, hLdeg⟩ := linear_form_ne_zero_and_totalDegree α
  refine not_dvd_of_irreducible_of_pos_totalDegree_lt (irreducible_homogenizeFin2 hf)
    (by omega) ?_
  rw [hLdeg, totalDegree_homogenizeFin2 hf.ne_zero]; omega

/-- Over every finite field `k`, there exists a monic irreducible polynomial of degree `2`. -/
theorem exists_monic_irreducible_degree_two (k : Type*) [Field k] [Finite k] :
    ∃ f : Polynomial k, f.Monic ∧ Irreducible f ∧ f.natDegree = 2 := by
  obtain ⟨p, _⟩ := CharP.exists k
  have : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  let L := FiniteField.Extension k p 2
  have hcardL : Nat.card L = Nat.card k ^ 2 := FiniteField.natCard_extension k p 2
  obtain ⟨x, hx⟩ : ∃ x : L, x ∉ Set.range (algebraMap k L) := by
    by_contra! hall
    have hce := Nat.card_congr (Equiv.ofBijective _ ⟨(algebraMap k L).injective, hall⟩)
    have hgt : 1 < Nat.card k := Finite.one_lt_card
    have hsq : Nat.card k < Nat.card k ^ 2 := by
      rw [pow_two]; exact lt_mul_of_one_lt_right (by omega) hgt
    omega
  have hx_int : IsIntegral k x := Algebra.IsIntegral.isIntegral x
  refine ⟨minpoly k x, minpoly.monic hx_int, minpoly.irreducible hx_int, ?_⟩
  have hdvd_poly : minpoly k x ∣ Polynomial.X ^ Nat.card k ^ 2 - Polynomial.X := by
    let _ : Fintype L := Fintype.ofFinite L
    refine minpoly.dvd k x ?_; simp only [map_sub, map_pow, Polynomial.aeval_X]
    rw [← hcardL, ← Fintype.card_eq_nat_card, FiniteField.pow_card, sub_self]
  have hdvd2 := (minpoly.irreducible hx_int).natDegree_dvd_of_dvd_X_pow_card_pow_sub_X hdvd_poly
  have hpos := minpoly.natDegree_pos hx_int
  have hne1 : (minpoly k x).natDegree ≠ 1 := fun h1 ↦ by
    have haev := minpoly.aeval k x
    rw [(minpoly.monic hx_int).eq_X_add_C h1, map_add, Polynomial.aeval_X,
      Polynomial.aeval_C] at haev
    exact hx ⟨-(minpoly k x).coeff 0, by rw [map_neg, ← eq_neg_of_add_eq_zero_left haev]⟩
  exact le_antisymm (Nat.le_of_dvd (by decide) hdvd2) (by omega)
private lemma isRegular_quotient_span_singleton_of_prime_of_not_dvd {R : Type*}
    [CommRing R] [IsDomain R] {g F : R} (hg : Prime g) (hndvd : ¬ g ∣ F) :
    IsRegular (Ideal.Quotient.mk (Ideal.span ({F} : Set R)) g) := by
  rw [Commute.isRegular_iff (Commute.all _)]
  intro x y hxy
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  dsimp only at hxy
  rw [← sub_eq_zero, ← mul_sub, ← map_sub, ← map_mul,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hxy
  rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  obtain ⟨c, hc⟩ := hxy
  rcases hg.dvd_or_dvd ⟨a - b, hc.symm⟩ with hgF | ⟨d, rfl⟩
  · exact False.elim (hndvd hgF)
  · exact ⟨d, mul_left_cancel₀ hg.ne_zero (by linear_combination hc)⟩

/-- For any finite field `k` and irreducible quadratic `f : Polynomial k`, `homogenizeFin2 f` is
homogeneous of degree `2` and regular modulo `X 1 * ∏ α : k, (X 0 + C α * X 1)`. -/
theorem isRegular_quotient_linearProduct_of_irreducible_quad {k : Type*} [Field k] [Fintype k]
    {f : Polynomial k} (hf : Irreducible f) (hdeg : f.natDegree = 2) :
    (homogenizeFin2 f).IsHomogeneous 2 ∧ IsRegular (Ideal.Quotient.mk
      (Ideal.span {(X 1 : MvPolynomial (Fin 2) k) * ∏ α : k, (X 0 + C α * X 1)})
      (homogenizeFin2 f)) := by
  refine ⟨by simpa [hdeg] using isHomogeneous_homogenizeFin2 f, ?_⟩
  have hprime := UniqueFactorizationMonoid.irreducible_iff_prime.mp (irreducible_homogenizeFin2 hf)
  have hdeg_g := (totalDegree_homogenizeFin2 hf.ne_zero).trans hdeg
  refine isRegular_quotient_span_singleton_of_prime_of_not_dvd hprime fun hdvd ↦ ?_
  rcases hprime.dvd_or_dvd hdvd with hdvdX1 | hdvdProd
  · obtain ⟨hX1_0, hX1_deg⟩ := X_ne_zero_and_totalDegree (k := k) 1
    exact not_dvd_of_totalDegree_gt hX1_0 (by omega) hdvdX1
  · obtain ⟨α, _, hdvdα⟩ := (hprime.dvd_finsetProd_iff _).mp hdvdProd
    obtain ⟨hL_0, hL_deg⟩ := linear_form_ne_zero_and_totalDegree α
    exact not_dvd_of_totalDegree_gt hL_0 (by omega) hdvdα

/-- Over every finite field `k`, there exists a nonzero homogeneous quadratic polynomial in
`MvPolynomial (Fin 2) k` whose image modulo `X 1 * ∏ α : k, (X 0 + C α * X 1)` is regular. -/
theorem exists_homogeneous_quad_regular_quotient_linearProduct (k : Type*) [Field k] [Fintype k] :
    ∃ g : MvPolynomial (Fin 2) k, g.IsHomogeneous 2 ∧ g ≠ 0 ∧ IsRegular (Ideal.Quotient.mk
      (Ideal.span {(X 1 : MvPolynomial (Fin 2) k) * ∏ α : k, (X 0 + C α * X 1)}) g) := by
  obtain ⟨f, _, hf_irr, hf_deg⟩ := exists_monic_irreducible_degree_two k
  obtain ⟨hhom, hreg⟩ := isRegular_quotient_linearProduct_of_irreducible_quad hf_irr hf_deg
  exact ⟨homogenizeFin2 f, hhom, homogenizeFin2_ne_zero hf_irr.ne_zero, hreg⟩

/-! ### 6. Factorization of `X 0 ^ (p ^ m) + X 1 ^ (p ^ m)` and quadratic regularity over `𝔽₂` -/

private lemma X_sub_one_mul_prod_cyclotomic_prime_pow (R : Type*) [CommRing R] {p : ℕ}
    (hp : p.Prime) (m : ℕ) : (Polynomial.X - 1 : Polynomial R) *
      ∏ i ∈ Finset.Icc 1 m, Polynomial.cyclotomic (p ^ i) R = Polynomial.X ^ (p ^ m) - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (Nat.le_add_left 1 m), ← mul_assoc, ih, mul_comm]
    exact Polynomial.cyclotomic_prime_pow_mul_X_pow_sub_one R p m
private lemma sum_totient_prime_pow_Icc {p : ℕ} (hp : p.Prime) (m : ℕ) :
    1 + ∑ i ∈ Finset.Icc 1 m, (p ^ i - p ^ (i - 1)) = p ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ← add_assoc, ih, Nat.add_sub_cancel]
    have hle : p ^ m ≤ p ^ (m + 1) := Nat.pow_le_pow_right hp.pos (by omega)
    omega
private lemma totient_prime_pow_eq_sub {p i : ℕ} (hp : p.Prime) (hi : 1 ≤ i) :
    Nat.totient (p ^ i) = p ^ i - p ^ (i - 1) := by
  rw [Nat.totient_prime_pow hp (by omega), Nat.mul_sub_left_distrib, mul_one, ← pow_succ,
    Nat.sub_add_cancel hi]

/-- Over `ZMod 2`, for any prime `p` and `m : ℕ`, `X 0 ^ (p ^ m) + X 1 ^ (p ^ m)` equals
`(X 0 + X 1) * ∏ i ∈ Finset.Icc 1 m, homogenizeFin2 (Polynomial.cyclotomic (p ^ i) (ZMod 2))`. -/
theorem X_pow_prime_pow_add_eq_mul_prod_homogenizeFin2_cyclotomic_zmod2
    {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (X 0 : MvPolynomial (Fin 2) (ZMod 2)) ^ (p ^ m) + X 1 ^ (p ^ m) = (X 0 + X 1) *
      ∏ i ∈ Finset.Icc 1 m, homogenizeFin2 (Polynomial.cyclotomic (p ^ i) (ZMod 2)) := by
  have hLHS_hom : ((X 0 : MvPolynomial (Fin 2) (ZMod 2)) ^ (p ^ m) + X 1 ^ (p ^ m)).IsHomogeneous
      (p ^ m) := (isHomogeneous_X_pow 0 (p ^ m)).add (isHomogeneous_X_pow 1 (p ^ m))
  have hRHS_hom : ((X 0 + X 1 : MvPolynomial (Fin 2) (ZMod 2)) *
      ∏ i ∈ Finset.Icc 1 m, homogenizeFin2 (Polynomial.cyclotomic (p ^ i) (ZMod 2))).IsHomogeneous
      (p ^ m) := by
    rw [← sum_totient_prime_pow_Icc hp m]
    refine ((isHomogeneous_X (ZMod 2) 0).add (isHomogeneous_X (ZMod 2) 1)).mul ?_
    refine IsHomogeneous.prod _ _ (fun i ↦ p ^ i - p ^ (i - 1)) fun i hi ↦ ?_
    have hdeg : (Polynomial.cyclotomic (p ^ i) (ZMod 2)).natDegree = p ^ i - p ^ (i - 1) := by
      rw [Polynomial.natDegree_cyclotomic, totient_prime_pow_eq_sub hp (Finset.mem_Icc.mp hi).1]
    simpa [hdeg] using isHomogeneous_homogenizeFin2 (Polynomial.cyclotomic (p ^ i) (ZMod 2))
  refine eq_of_isHomogeneous_of_aeval_cons_X_one_eq hLHS_hom hRHS_hom ?_
  have hneg1 : (-1 : Polynomial (ZMod 2)) = 1 := by rw [← Polynomial.C_1, ← map_neg]; congr 1
  have huni := X_sub_one_mul_prod_cyclotomic_prime_pow (ZMod 2) hp m
  simp only [sub_eq_add_neg, hneg1] at huni
  simp only [map_add, map_mul, map_pow, map_prod, aeval_X, Fin.cons_zero,
    Fin.cons_one, Pi.one_apply, one_pow, eval_one_homogenizeFin2]; exact huni.symm

/-- Complete homogeneous irreducible factorization of `X 0 ^ (p ^ m) + X 1 ^ (p ^ m)` over
`ZMod 2` for odd primes `p > 2` when `2` satisfies the primitive-root assumption for `m`. -/
theorem factorization_X_pow_prime_pow_add_zmod2 {p m : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hm1 : m = 1 → IsPrimitiveRootMod 2 p) (hm2 : 2 ≤ m → IsPrimitiveRootMod 2 (p ^ 2)) :
    (X 0 : MvPolynomial (Fin 2) (ZMod 2)) ^ (p ^ m) + X 1 ^ (p ^ m) = (X 0 + X 1) *
        ∏ i ∈ Finset.Icc 1 m, homogenizeFin2 (Polynomial.cyclotomic (p ^ i) (ZMod 2)) ∧
      ∀ i ∈ Finset.Icc 1 m,
        (homogenizeFin2 (Polynomial.cyclotomic (p ^ i) (ZMod 2))).IsHomogeneous
          (p ^ i - p ^ (i - 1)) ∧
          Irreducible (homogenizeFin2 (Polynomial.cyclotomic (p ^ i) (ZMod 2))) := by
  refine ⟨X_pow_prime_pow_add_eq_mul_prod_homogenizeFin2_cyclotomic_zmod2 hp m, fun i hi ↦ ?_⟩
  obtain ⟨hi1, him⟩ := Finset.mem_Icc.mp hi
  have hdeg : (Polynomial.cyclotomic (p ^ i) (ZMod 2)).natDegree = p ^ i - p ^ (i - 1) := by
    rw [Polynomial.natDegree_cyclotomic, totient_prime_pow_eq_sub hp hi1]
  refine ⟨by simpa [hdeg] using
    isHomogeneous_homogenizeFin2 (Polynomial.cyclotomic (p ^ i) (ZMod 2)), ?_⟩
  have hprim_i : IsPrimitiveRootMod 2 (p ^ i) := by
    have htfae := primitiveRootMod_prime_pow_tfae hp hp2 2
    by_cases hi2 : 2 ≤ i
    · have h23 : IsPrimitiveRootMod 2 (p ^ 2) ↔ ∀ j ≥ 2, IsPrimitiveRootMod 2 (p ^ j) :=
        htfae.out 2 3
      exact h23.mp (hm2 (hi2.trans him)) i hi2
    · have hi_eq : i = 1 := by omega
      subst hi_eq; rw [pow_one]
      by_cases hm_eq : m = 1
      · exact hm1 hm_eq
      · have h21 : IsPrimitiveRootMod 2 (p ^ 2) ↔
            IsPrimitiveRootMod 2 p ∧ (2 : ZMod (p ^ 2)) ^ (p - 1) ≠ 1 := htfae.out 2 1
        exact (h21.mp (hm2 (by omega))).1
  have h2ndvd : ¬ 2 ∣ p ^ i := by
    have hcop2p : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦ by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h; omega
    exact Nat.prime_two.coprime_iff_not_dvd.mp (hcop2p.pow_right i)
  exact irreducible_homogenizeFin2
    (irreducible_cyclotomic_zmod_of_isPrimitiveRootMod Nat.prime_two h2ndvd hprim_i)
private lemma irreducible_quad_zmod2 :
    Irreducible ((X 0 : MvPolynomial (Fin 2) (ZMod 2)) ^ 2 + X 0 * X 1 + X 1 ^ 2) ∧
    ((X 0 : MvPolynomial (Fin 2) (ZMod 2)) ^ 2 + X 0 * X 1 + X 1 ^ 2).totalDegree = 2 := by
  let f : Polynomial (ZMod 2) := Polynomial.X ^ 2 + Polynomial.X + 1
  have hf_deg : f.natDegree = 2 := by dsimp [f]; compute_degree!
  have hf_irr : Irreducible f := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hf_deg]; decide) ?_
    intro x; rw [Polynomial.IsRoot.def]; dsimp only [f]
    rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one]
    fin_cases x <;> decide
  have hhom_eq : homogenizeFin2 f =
      (X 0 : MvPolynomial (Fin 2) (ZMod 2)) ^ 2 + X 0 * X 1 + X 1 ^ 2 := by
    refine eq_of_isHomogeneous_of_aeval_cons_X_one_eq
      (by simpa [hf_deg] using isHomogeneous_homogenizeFin2 f) ?_ (by simp [f])
    refine ((isHomogeneous_X_pow (R := ZMod 2) 0 2).add ?_).add (isHomogeneous_X_pow 1 2)
    simpa using (isHomogeneous_X (ZMod 2) (0 : Fin 2)).mul (isHomogeneous_X (ZMod 2) (1 : Fin 2))
  rw [← hhom_eq]
  exact ⟨irreducible_homogenizeFin2 hf_irr,
    (totalDegree_homogenizeFin2 hf_irr.ne_zero).trans hf_deg⟩
private lemma add_pow_two_pow_zmod2 (a b : MvPolynomial (Fin 2) (ZMod 2)) (n : ℕ) :
    (a + b) ^ (2 ^ n) = a ^ (2 ^ n) + b ^ (2 ^ n) := by
  have h2 : (2 : MvPolynomial (Fin 2) (ZMod 2)) = 0 := by
    rw [← map_ofNat C 2, show (2 : ZMod 2) = 0 from rfl, map_zero]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_mul, ih]
    calc (a ^ 2 ^ n + b ^ 2 ^ n) ^ 2
        = (a ^ 2 ^ n) ^ 2 + 2 * (a ^ 2 ^ n * b ^ 2 ^ n) + (b ^ 2 ^ n) ^ 2 := by ring
      _ = a ^ (2 ^ n * 2) + b ^ (2 ^ n * 2) := by rw [h2, zero_mul, add_zero, ← pow_mul, ← pow_mul]

/-- Over `ZMod 2` (`p > 3` prime), if `2` is a primitive root mod `p` when `m = 1` and mod `p ^ 2`
when `2 ≤ m`, then `X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2` is regular modulo
`X 0 * X 1 * (X 0 ^ (2 ^ n * p ^ m) + X 1 ^ (2 ^ n * p ^ m))`. -/
theorem isRegular_quad_quotient_fermatHypersurface_zmod2 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (m n : ℕ) (hm1 : m = 1 → IsPrimitiveRootMod 2 p) (hm2 : 2 ≤ m → IsPrimitiveRootMod 2 (p ^ 2)) :
    IsRegular (Ideal.Quotient.mk (Ideal.span {(X 0 : MvPolynomial (Fin 2) (ZMod 2)) * X 1 *
      (X 0 ^ (2 ^ n * p ^ m) + X 1 ^ (2 ^ n * p ^ m))}) (X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2)) := by
  obtain ⟨hq_irr, hq_deg⟩ := irreducible_quad_zmod2
  have hq_prime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
  obtain ⟨hfact, hfactors⟩ := factorization_X_pow_prime_pow_add_zmod2 hp (by omega) hm1 hm2
  refine isRegular_quotient_span_singleton_of_prime_of_not_dvd hq_prime fun hdvd ↦ ?_
  have hfrob : (X 0 : MvPolynomial (Fin 2) (ZMod 2)) ^ (2 ^ n * p ^ m) + X 1 ^ (2 ^ n * p ^ m) =
      (X 0 ^ (p ^ m) + X 1 ^ (p ^ m)) ^ (2 ^ n) := by
    rw [add_pow_two_pow_zmod2, ← pow_mul, ← pow_mul, mul_comm (p ^ m) (2 ^ n)]
  rw [hfrob, hfact] at hdvd
  rcases hq_prime.dvd_or_dvd hdvd with hdvdX01 | hdvdPow
  · rcases hq_prime.dvd_or_dvd hdvdX01 with hdvdX0 | hdvdX1
    · obtain ⟨h0, hdeg⟩ := X_ne_zero_and_totalDegree (k := ZMod 2) 0
      exact not_dvd_of_totalDegree_gt h0 (by omega) hdvdX0
    · obtain ⟨h0, hdeg⟩ := X_ne_zero_and_totalDegree (k := ZMod 2) 1
      exact not_dvd_of_totalDegree_gt h0 (by omega) hdvdX1
  · rcases hq_prime.dvd_or_dvd (hq_prime.dvd_of_dvd_pow hdvdPow) with hdvdLin | hdvdProd
    · obtain ⟨h0, hdeg⟩ := linear_form_ne_zero_and_totalDegree (1 : ZMod 2)
      simp only [map_one, one_mul] at h0 hdeg
      exact not_dvd_of_totalDegree_gt h0 (by omega) hdvdLin
    · obtain ⟨i, hi, c, hc⟩ := (hq_prime.dvd_finsetProd_iff _).mp hdvdProd
      obtain ⟨hi_hom, hi_irr⟩ := hfactors i hi
      rcases hi_irr.isUnit_or_isUnit hc with huq | huc
      · exact hq_irr.not_isUnit huq
      · have hc0 : c ≠ 0 := right_ne_zero_of_mul (hc ▸ hi_irr.ne_zero)
        have hi_deg : (homogenizeFin2 (Polynomial.cyclotomic (p ^ i) (ZMod 2))).totalDegree =
            2 := by
          rw [hc, totalDegree_mul_of_isDomain hq_irr.ne_zero hc0, hq_deg,
            totalDegree_eq_zero_of_isUnit huc]
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        have hi_deg' := hi_hom.totalDegree hi_irr.ne_zero
        have hsub : p ^ i - p ^ (i - 1) = p ^ (i - 1) * (p - 1) := by
          rw [← totient_prime_pow_eq_sub hp hi1, Nat.totient_prime_pow hp (by omega)]
        have hp_pow := Nat.one_le_pow (i - 1) p hp.pos
        have hp_sub : 3 ≤ p - 1 := by omega
        nlinarith

/-- `IsSMulRegular` companion to `isRegular_quad_quotient_fermatHypersurface_zmod2`. -/
theorem isSMulRegular_quad_quotient_fermatHypersurface_zmod2 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (m n : ℕ) (hm1 : m = 1 → IsPrimitiveRootMod 2 p) (hm2 : 2 ≤ m → IsPrimitiveRootMod 2 (p ^ 2)) :
    IsSMulRegular (MvPolynomial (Fin 2) (ZMod 2) ⧸
      Ideal.span {(X 0 : MvPolynomial (Fin 2) (ZMod 2)) * X 1 *
        (X 0 ^ (2 ^ n * p ^ m) + X 1 ^ (2 ^ n * p ^ m))})
      ((X 0 : MvPolynomial (Fin 2) (ZMod 2)) ^ 2 + X 0 * X 1 + X 1 ^ 2) :=
  fun _ _ hxy ↦ (isRegular_quad_quotient_fermatHypersurface_zmod2 hp hp3 m n hm1 hm2).left hxy

/-- Specialization of `isRegular_quad_quotient_fermatHypersurface_zmod2` when `2` is a primitive
root modulo `p ^ 2` (`p > 3` prime), valid for all `m, n : ℕ`. -/
theorem isRegular_quad_quotient_of_isPrimitiveRootMod_sq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hprim : IsPrimitiveRootMod 2 (p ^ 2)) (m n : ℕ) :
    IsRegular (Ideal.Quotient.mk (Ideal.span {(X 0 : MvPolynomial (Fin 2) (ZMod 2)) * X 1 *
      (X 0 ^ (2 ^ n * p ^ m) + X 1 ^ (2 ^ n * p ^ m))}) (X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2)) := by
  have h21 : IsPrimitiveRootMod 2 (p ^ 2) ↔
      IsPrimitiveRootMod 2 p ∧ (2 : ZMod (p ^ 2)) ^ (p - 1) ≠ 1 :=
    (primitiveRootMod_prime_pow_tfae hp (by omega) 2).out 2 1
  exact isRegular_quad_quotient_fermatHypersurface_zmod2 hp hp3 m n
    (fun _ ↦ (h21.mp hprim).1) (fun _ ↦ hprim)

/-- Specialization of `isRegular_quad_quotient_fermatHypersurface_zmod2` for `m = 1` assuming only
that `2` is a primitive root modulo `p` (`p > 3` prime). -/
theorem isRegular_quad_quotient_pow_one_of_isPrimitiveRootMod {p : ℕ} (hp : p.Prime)
    (hp3 : 3 < p) (hprim : IsPrimitiveRootMod 2 p) (n : ℕ) :
    IsRegular (Ideal.Quotient.mk (Ideal.span {(X 0 : MvPolynomial (Fin 2) (ZMod 2)) * X 1 *
      (X 0 ^ (2 ^ n * p) + X 1 ^ (2 ^ n * p))}) (X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2)) := by
  have h := isRegular_quad_quotient_fermatHypersurface_zmod2 hp hp3 1 n (fun _ ↦ hprim) (by omega)
  rwa [pow_one] at h

end Homogenize
end Papers.arxiv_2308_14932
