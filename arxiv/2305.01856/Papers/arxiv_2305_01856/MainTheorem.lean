module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhawesh Mishra, "Prime Power Residue and
   Linear Coverings of Vector Space over $\mathbb{F}_{q}$", arXiv:2305.01856,
   https://arxiv.org/abs/2305.01856, DOI: https://doi.org/10.1016/j.ffa.2023.102199. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2305_01856.Defs
public import Papers.arxiv_2305_01856.LinearCovering

import Papers.arxiv_2305_01856.LinearBridge
import Papers.arxiv_2305_01856.Skalba

/-!
# Hyperplane Covering Characterization of Prime Power-Residue Sets and Corollaries

This module establishes the main characterization of finite sets of nonzero integers containing a
`q`-th power residue modulo almost every prime in terms of linear hyperplane coverings over
`ZMod q`, together with its cardinality and exponent-invariance corollaries.

## Main declarations (in `Papers.arxiv_2305_01856`)

* `powResidue_hyperplaneCovering_seq_tfae`,
  `containsPowModAlmostAllPrimes_image_iff_exists_subset_isLinearCovering`,
  `forall_unramified_image_iff_exists_subset_isLinearCovering`,
  `containsPowModAlmostAllPrimes_image_iff_isLinearCovering`,
  `forall_unramified_image_iff_isLinearCovering`,
  `almostEveryPrime_image_iff_isLinearCovering`: indexed three-way equivalence and pairwise
  characterizations between containing a `q`-th power modulo almost every prime (both cofinite-prime
  and relative-density-`1`), containing a `q`-th power modulo every prime `r ≠ q` not dividing
  `∏ j, b j`, and existence of a linear covering of `Fin k → ZMod q` inside
  `associatedHyperplaneSet q ν` (or `associatedHyperplaneSet q ν` itself being a linear covering).
* `canonicalPrimeTuple`, `canonicalElemTuple`, `canonicalExponentMatrix`,
  `canonicalHyperplaneSet`, `powResidue_hyperplaneCovering_tfae`,
  `containsPowModAlmostAllPrimes_iff_exists_subset_canonicalHyperplaneSet`,
  `forall_unramified_iff_exists_subset_canonicalHyperplaneSet`,
  `containsPowModAlmostAllPrimes_iff_isLinearCovering_canonicalHyperplaneSet`,
  `forall_unramified_iff_isLinearCovering_canonicalHyperplaneSet`,
  `almostEveryPrime_iff_isLinearCovering_canonicalHyperplaneSet`:
  canonical intrinsic parametrization and hyperplane-covering equivalences for `B : Finset ℤ`.
* `Papers.arxiv_2305_01856.card_ge_add_one_of_containsPowModAlmostAllPrimes`,
  `Papers.arxiv_2305_01856.exists_isPower_of_card_lt_add_one`,
  `Papers.arxiv_2305_01856.containsPowModAlmostAllPrimes_iff_exists_isPower_of_card_lt`,
  `Papers.arxiv_2305_01856.almostEveryPrime_iff_exists_isPower_of_card_lt`:
  lower bounds `2 ≤ (powFreePrimeFactors q B).card` and `q + 1 ≤ B.card` for `q`-th-power-free
  residue sets, and characterization of sets of cardinality `< q + 1` via perfect `q`-th powers.
* `Papers.arxiv_2305_01856.isPower_pow_val_iff`,
  `Papers.arxiv_2305_01856.powFreePrimeFactors_image_pow_val`,
  `Papers.arxiv_2305_01856.coordHyperplane_pow_val_eq`,
  `Papers.arxiv_2305_01856.associatedHyperplaneSet_pow_val_eq`,
  `Papers.arxiv_2305_01856.containsPowModAlmostAllPrimes_image_pow_val_iff`,
  `Papers.arxiv_2305_01856.almostEveryPrime_image_pow_val_iff`,
  `Papers.arxiv_2305_01856.forall_unramified_image_pow_val_iff`,
  `Papers.arxiv_2305_01856.forall_unramified_prod_image_pow_val_iff`: invariance of perfect
  `q`-th powers, `q`-free prime factors, associated hyperplanes, and the power-residue property
  under elementwise exponentiation by nonzero elements of `ZMod q`.

## Source correspondence

* `elsarticle-template-num.tex`:
  - Section 1.4 (`\label{Mainresult2}`, lines 214–223): `powResidue_hyperplaneCovering_seq_tfae`,
    `containsPowModAlmostAllPrimes_image_iff_exists_subset_isLinearCovering`,
    `forall_unramified_image_iff_exists_subset_isLinearCovering`,
    `containsPowModAlmostAllPrimes_image_iff_isLinearCovering`,
    `forall_unramified_image_iff_isLinearCovering`, `almostEveryPrime_image_iff_isLinearCovering`,
    `canonicalPrimeTuple`, `canonicalElemTuple`, `canonicalExponentMatrix`,
    `canonicalHyperplaneSet`, `powResidue_hyperplaneCovering_tfae`,
    `containsPowModAlmostAllPrimes_iff_exists_subset_canonicalHyperplaneSet`,
    `forall_unramified_iff_exists_subset_canonicalHyperplaneSet`,
    `containsPowModAlmostAllPrimes_iff_isLinearCovering_canonicalHyperplaneSet`,
    `forall_unramified_iff_isLinearCovering_canonicalHyperplaneSet`,
    `almostEveryPrime_iff_isLinearCovering_canonicalHyperplaneSet`.
  - Section 3.1 (`\label{cor1}`, lines 284–290):
    `card_ge_add_one_of_containsPowModAlmostAllPrimes`, `exists_isPower_of_card_lt_add_one`,
    `containsPowModAlmostAllPrimes_iff_exists_isPower_of_card_lt`,
    `almostEveryPrime_iff_exists_isPower_of_card_lt`.
  - Section 3.1 (`\label{cor2}`, lines 293–303): `isPower_pow_val_iff`,
    `powFreePrimeFactors_image_pow_val`, `coordHyperplane_pow_val_eq`,
    `associatedHyperplaneSet_pow_val_eq`, `containsPowModAlmostAllPrimes_image_pow_val_iff`,
    `almostEveryPrime_image_pow_val_iff`, `forall_unramified_image_pow_val_iff`,
    `forall_unramified_prod_image_pow_val_iff`.

## Formalization Notes

* Formalization notes:
  - In Section 1.4, the statement includes the side condition $k \geq 2$
    after noting that when $k = 1$ the power-residue property fails for infinitely many primes. In
    fact, the three conditions in `\label{Mainresult2}` are equivalent for every $k \geq 0$ (when
    $k < 2$, $\mathbb{F}_q^k$ admits no linear covering and the arithmetic conditions likewise
    fail). Proving `\label{Mainresult2}` for all $k : \mathbb{N}$ allows `\label{cor1}` to deduce
    both $2 \leq k$ and $q + 1 \leq |B|$ unconditionally without assuming $k \geq 2$ in advance.
  - In Section 3.1 (`\label{cor2}`, lines 294 and 300–301), exponents $a_j \in \mathbb{F}_q
    \setminus \{0\}$ act on integers via their canonical representatives in $\{1, \dots, q - 1\}$
    (`ZMod.val`), and exact prime-power exponents are taken in $\mathrm{rad}_q(|b_j|)$ and
    $\mathrm{rad}_q(|b_j^{a_j}|)$ so that $\nu'_{ij} \equiv a_j \nu_{ij} \pmod{q}$ defines the
    same hyperplane in $\mathbb{F}_q^k$.
-/

public section

open PaperLib

namespace Papers.arxiv_2305_01856

/-! ### Indexed hyperplane-covering characterization -/

/-- Three-way characterization of power-residue sets for an indexed tuple `b : Fin l → ℤ` of
nonzero non-perfect-`q`-th-power integers under an odd prime `q`: `Finset.univ.image b` contains a
`q`-th power modulo almost every prime, `Finset.univ.image b` contains a `q`-th power modulo every
prime `r ≠ q` not dividing `∏ j, b j`, and `associatedHyperplaneSet q ν` contains a linear
covering of `Fin k → ZMod q` are equivalent. -/
theorem powResidue_hyperplaneCovering_seq_tfae {q k l : ℕ}
    {b : Fin l → ℤ} {p : Fin k → ℕ} {ν : Fin k → Fin l → ℕ}
    (hq : q.Prime) (hq_odd : Odd q)
    (hb : ∀ j, b j ≠ 0) (hnpow : ∀ j, ¬ Monoid.IsPower q (b j))
    (hp_inj : Function.Injective p)
    (hp_set : Finset.univ.image p = powFreePrimeFactors q (Finset.univ.image b))
    (hν : ∀ i j, Int.ExactPrimePowDvd (p i) (ν i j) (Nat.powerFreePart q (b j).natAbs : ℤ)) :
    [ContainsPowModAlmostAllPrimes q (Finset.univ.image b),
      ∀ r : ℕ, r.Prime → r ≠ q → ¬ (r : ℤ) ∣ ∏ j : Fin l, b j →
        ContainsPowModPrime q (Finset.univ.image b) r,
      ∃ S ⊆ associatedHyperplaneSet q ν, Submodule.IsLinearCovering S].TFAE := by
  refine List.tfae_of_forall (b := skalbaSeqCondition q b) ?_
  intro P hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl
  · exact containsPowModAlmostAllPrimes_image_iff_skalbaSeqCondition hq hb
  · exact forall_unramified_image_iff_skalbaSeqCondition hq hb
  · exact (skalbaSeqCondition_iff_exists_subset_isLinearCovering hq hq_odd hb hnpow hp_inj
      hp_set hν).symm

/-- For an odd prime `q` and a tuple `b : Fin l → ℤ` of nonzero non-perfect-`q`-th-power integers,
`Finset.univ.image b` contains a `q`-th power modulo almost every prime if and only if
`associatedHyperplaneSet q ν` contains a linear covering of `Fin k → ZMod q`. -/
theorem containsPowModAlmostAllPrimes_image_iff_exists_subset_isLinearCovering {q k l : ℕ}
    {b : Fin l → ℤ} {p : Fin k → ℕ} {ν : Fin k → Fin l → ℕ}
    (hq : q.Prime) (hq_odd : Odd q)
    (hb : ∀ j, b j ≠ 0) (hnpow : ∀ j, ¬ Monoid.IsPower q (b j))
    (hp_inj : Function.Injective p)
    (hp_set : Finset.univ.image p = powFreePrimeFactors q (Finset.univ.image b))
    (hν : ∀ i j, Int.ExactPrimePowDvd (p i) (ν i j) (Nat.powerFreePart q (b j).natAbs : ℤ)) :
    ContainsPowModAlmostAllPrimes q (Finset.univ.image b) ↔
      ∃ S ⊆ associatedHyperplaneSet q ν, Submodule.IsLinearCovering S :=
  (powResidue_hyperplaneCovering_seq_tfae hq hq_odd hb hnpow hp_inj hp_set hν).out 1 3

/-- For an odd prime `q` and a tuple `b : Fin l → ℤ` of nonzero non-perfect-`q`-th-power integers,
`Finset.univ.image b` contains a `q`-th power modulo every prime `r ≠ q` not dividing `∏ j, b j`
if and only if `associatedHyperplaneSet q ν` contains a linear covering of `Fin k → ZMod q`. -/
theorem forall_unramified_image_iff_exists_subset_isLinearCovering {q k l : ℕ}
    {b : Fin l → ℤ} {p : Fin k → ℕ} {ν : Fin k → Fin l → ℕ}
    (hq : q.Prime) (hq_odd : Odd q)
    (hb : ∀ j, b j ≠ 0) (hnpow : ∀ j, ¬ Monoid.IsPower q (b j))
    (hp_inj : Function.Injective p)
    (hp_set : Finset.univ.image p = powFreePrimeFactors q (Finset.univ.image b))
    (hν : ∀ i j, Int.ExactPrimePowDvd (p i) (ν i j) (Nat.powerFreePart q (b j).natAbs : ℤ)) :
    (∀ r : ℕ, r.Prime → r ≠ q → ¬ (r : ℤ) ∣ ∏ j : Fin l, b j →
      ContainsPowModPrime q (Finset.univ.image b) r) ↔
      ∃ S ⊆ associatedHyperplaneSet q ν, Submodule.IsLinearCovering S :=
  (powResidue_hyperplaneCovering_seq_tfae hq hq_odd hb hnpow hp_inj hp_set hν).out 2 3

/-- For an odd prime `q` and a tuple `b : Fin l → ℤ` of nonzero non-perfect-`q`-th-power integers,
`Finset.univ.image b` contains a `q`-th power modulo almost every prime if and only if
`associatedHyperplaneSet q ν` is a linear covering of `Fin k → ZMod q`. -/
theorem containsPowModAlmostAllPrimes_image_iff_isLinearCovering {q k l : ℕ}
    {b : Fin l → ℤ} {p : Fin k → ℕ} {ν : Fin k → Fin l → ℕ}
    (hq : q.Prime) (hq_odd : Odd q)
    (hb : ∀ j, b j ≠ 0) (hnpow : ∀ j, ¬ Monoid.IsPower q (b j))
    (hp_inj : Function.Injective p)
    (hp_set : Finset.univ.image p = powFreePrimeFactors q (Finset.univ.image b))
    (hν : ∀ i j, Int.ExactPrimePowDvd (p i) (ν i j) (Nat.powerFreePart q (b j).natAbs : ℤ)) :
    ContainsPowModAlmostAllPrimes q (Finset.univ.image b) ↔
      Submodule.IsLinearCovering (associatedHyperplaneSet q ν) :=
  (containsPowModAlmostAllPrimes_image_iff_skalbaSeqCondition hq hb).trans
    (skalbaSeqCondition_iff_isLinearCovering_associatedHyperplaneSet hq hq_odd hb hnpow hp_inj
      hp_set hν)

/-- For an odd prime `q` and a tuple `b : Fin l → ℤ` of nonzero non-perfect-`q`-th-power integers,
`Finset.univ.image b` contains a `q`-th power modulo every prime `r ≠ q` not dividing `∏ j, b j`
if and only if `associatedHyperplaneSet q ν` is a linear covering of `Fin k → ZMod q`. -/
theorem forall_unramified_image_iff_isLinearCovering {q k l : ℕ}
    {b : Fin l → ℤ} {p : Fin k → ℕ} {ν : Fin k → Fin l → ℕ}
    (hq : q.Prime) (hq_odd : Odd q)
    (hb : ∀ j, b j ≠ 0) (hnpow : ∀ j, ¬ Monoid.IsPower q (b j))
    (hp_inj : Function.Injective p)
    (hp_set : Finset.univ.image p = powFreePrimeFactors q (Finset.univ.image b))
    (hν : ∀ i j, Int.ExactPrimePowDvd (p i) (ν i j) (Nat.powerFreePart q (b j).natAbs : ℤ)) :
    (∀ r : ℕ, r.Prime → r ≠ q → ¬ (r : ℤ) ∣ ∏ j : Fin l, b j →
      ContainsPowModPrime q (Finset.univ.image b) r) ↔
      Submodule.IsLinearCovering (associatedHyperplaneSet q ν) :=
  (forall_unramified_image_iff_skalbaSeqCondition hq hb).trans
    (skalbaSeqCondition_iff_isLinearCovering_associatedHyperplaneSet hq hq_odd hb hnpow hp_inj
      hp_set hν)

/-- For an odd prime `q` and a tuple `b : Fin l → ℤ` of nonzero non-perfect-`q`-th-power integers,
`Nat.ContainsPowerResidueAlmostEveryPrime q (Set.range b)` holds if and only if
`associatedHyperplaneSet q ν` is a linear covering of `Fin k → ZMod q`. -/
theorem almostEveryPrime_image_iff_isLinearCovering {q k l : ℕ}
    {b : Fin l → ℤ} {p : Fin k → ℕ} {ν : Fin k → Fin l → ℕ}
    (hq : q.Prime) (hq_odd : Odd q)
    (hb : ∀ j, b j ≠ 0) (hnpow : ∀ j, ¬ Monoid.IsPower q (b j))
    (hp_inj : Function.Injective p)
    (hp_set : Finset.univ.image p = powFreePrimeFactors q (Finset.univ.image b))
    (hν : ∀ i j, Int.ExactPrimePowDvd (p i) (ν i j) (Nat.powerFreePart q (b j).natAbs : ℤ)) :
    Nat.ContainsPowerResidueAlmostEveryPrime q (Set.range b) ↔
      Submodule.IsLinearCovering (associatedHyperplaneSet q ν) :=
  (containsPowModAlmostAllPrimes_image_iff_almostEveryPrime hq hb).symm.trans
    (containsPowModAlmostAllPrimes_image_iff_isLinearCovering hq hq_odd hb hnpow hp_inj hp_set hν)

/-! ### Canonical hyperplane family and intrinsic finite-set characterization -/

/-- Canonical strictly increasing enumeration `Fin (powFreePrimeFactors q B).card → ℕ` of the
primes in `powFreePrimeFactors q B`. -/
noncomputable def canonicalPrimeTuple (q : ℕ) (B : Finset ℤ) :
    Fin (powFreePrimeFactors q B).card → ℕ :=
  fun i ↦ (powFreePrimeFactors q B).orderEmbOfFin rfl i

/-- Explicit `Finset.orderEmbOfFin` formula for `canonicalPrimeTuple`. -/
theorem canonicalPrimeTuple_def (q : ℕ) (B : Finset ℤ) :
    canonicalPrimeTuple q B = fun i ↦ (powFreePrimeFactors q B).orderEmbOfFin rfl i := by
  rfl

@[simp, grind =]
theorem canonicalPrimeTuple_apply (q : ℕ) (B : Finset ℤ)
    (i : Fin (powFreePrimeFactors q B).card) :
    canonicalPrimeTuple q B i = (powFreePrimeFactors q B).orderEmbOfFin rfl i := by
  rfl

/-- `canonicalPrimeTuple q B` is injective. -/
theorem canonicalPrimeTuple_injective (q : ℕ) (B : Finset ℤ) :
    Function.Injective (canonicalPrimeTuple q B) :=
  ((powFreePrimeFactors q B).orderEmbOfFin rfl).injective

/-- Every entry of `canonicalPrimeTuple q B` belongs to `powFreePrimeFactors q B`. -/
theorem canonicalPrimeTuple_mem (q : ℕ) (B : Finset ℤ)
    (i : Fin (powFreePrimeFactors q B).card) :
    canonicalPrimeTuple q B i ∈ powFreePrimeFactors q B :=
  (powFreePrimeFactors q B).orderEmbOfFin_mem rfl i

/-- Every entry of `canonicalPrimeTuple q B` is a prime number. -/
theorem prime_canonicalPrimeTuple {q : ℕ} {B : Finset ℤ}
    (i : Fin (powFreePrimeFactors q B).card) :
    (canonicalPrimeTuple q B i).Prime :=
  prime_of_mem_powFreePrimeFactors (canonicalPrimeTuple_mem q B i)

@[simp]
theorem image_univ_canonicalPrimeTuple (q : ℕ) (B : Finset ℤ) :
    Finset.univ.image (canonicalPrimeTuple q B) = powFreePrimeFactors q B := by
  rw [canonicalPrimeTuple_def]
  exact Finset.image_orderEmbOfFin_univ (powFreePrimeFactors q B) rfl

/-- Canonical strictly increasing enumeration `Fin B.card → ℤ` of the elements of `B : Finset ℤ`. -/
def canonicalElemTuple (B : Finset ℤ) : Fin B.card → ℤ :=
  fun j ↦ B.orderEmbOfFin rfl j

/-- Explicit `Finset.orderEmbOfFin` formula for `canonicalElemTuple`. -/
theorem canonicalElemTuple_def (B : Finset ℤ) :
    canonicalElemTuple B = fun j ↦ B.orderEmbOfFin rfl j := by
  rfl

@[simp, grind =]
theorem canonicalElemTuple_apply (B : Finset ℤ) (j : Fin B.card) :
    canonicalElemTuple B j = B.orderEmbOfFin rfl j := by
  rfl

/-- `canonicalElemTuple B` is injective. -/
theorem canonicalElemTuple_injective (B : Finset ℤ) :
    Function.Injective (canonicalElemTuple B) :=
  (B.orderEmbOfFin rfl).injective

/-- Every entry of `canonicalElemTuple B` belongs to `B`. -/
theorem canonicalElemTuple_mem (B : Finset ℤ) (j : Fin B.card) :
    canonicalElemTuple B j ∈ B :=
  B.orderEmbOfFin_mem rfl j

@[simp]
theorem image_univ_canonicalElemTuple (B : Finset ℤ) :
    Finset.univ.image (canonicalElemTuple B) = B := by
  rw [canonicalElemTuple_def]
  exact Finset.image_orderEmbOfFin_univ B rfl

/-- The product over `Fin B.card` of `canonicalElemTuple B` equals `∏ b ∈ B, b`. -/
theorem prod_canonicalElemTuple (B : Finset ℤ) :
    (∏ j : Fin B.card, canonicalElemTuple B j) = ∏ b ∈ B, b := by
  conv_rhs => rw [← image_univ_canonicalElemTuple B]
  rw [Finset.prod_image fun _ _ _ _ h ↦ canonicalElemTuple_injective B h]

/-- Canonical exact prime-power exponent matrix of `B : Finset ℤ` at `q`, sending `(i, j)` to the
multiplicity of `canonicalPrimeTuple q B i` in
`Nat.powerFreePart q (canonicalElemTuple B j).natAbs`. -/
noncomputable def canonicalExponentMatrix (q : ℕ) (B : Finset ℤ) :
    Fin (powFreePrimeFactors q B).card → Fin B.card → ℕ :=
  fun i j ↦
    (Nat.powerFreePart q (canonicalElemTuple B j).natAbs).factorization
      (canonicalPrimeTuple q B i)

/-- Explicit `Nat.factorization` formula for `canonicalExponentMatrix`. -/
theorem canonicalExponentMatrix_def (q : ℕ) (B : Finset ℤ) :
    canonicalExponentMatrix q B = fun i j ↦
      (Nat.powerFreePart q (canonicalElemTuple B j).natAbs).factorization
        (canonicalPrimeTuple q B i) := by
  rfl

@[simp, grind =]
theorem canonicalExponentMatrix_apply (q : ℕ) (B : Finset ℤ)
    (i : Fin (powFreePrimeFactors q B).card) (j : Fin B.card) :
    canonicalExponentMatrix q B i j =
      (Nat.powerFreePart q (B.orderEmbOfFin rfl j).natAbs).factorization
        ((powFreePrimeFactors q B).orderEmbOfFin rfl i) := by
  rfl

/-- For a finite set `B : Finset ℤ` of nonzero integers, `canonicalExponentMatrix q B i j` is the
exact exponent of `canonicalPrimeTuple q B i` dividing
`Nat.powerFreePart q (canonicalElemTuple B j).natAbs`. -/
theorem exactPrimePowDvd_canonicalExponentMatrix {q : ℕ} {B : Finset ℤ} (hB : ∀ b ∈ B, b ≠ 0)
    (i : Fin (powFreePrimeFactors q B).card) (j : Fin B.card) :
    Int.ExactPrimePowDvd (canonicalPrimeTuple q B i) (canonicalExponentMatrix q B i j)
      (Nat.powerFreePart q (canonicalElemTuple B j).natAbs : ℤ) := by
  have hm_ne : Nat.powerFreePart q (canonicalElemTuple B j).natAbs ≠ 0 :=
    Nat.powerFreePart_ne_zero (Int.natAbs_ne_zero.mpr (hB _ (canonicalElemTuple_mem B j)))
  rw [Int.exactPrimePowDvd_iff_factorization_eq (prime_canonicalPrimeTuple i)
    (Int.natCast_ne_zero.mpr hm_ne), Int.natAbs_natCast]
  simp

/-- Canonical set of associated hyperplanes in `Fin (powFreePrimeFactors q B).card → ZMod q`
attached to `B : Finset ℤ`. -/
noncomputable def canonicalHyperplaneSet (q : ℕ) (B : Finset ℤ) :
    Set (Submodule (ZMod q) (Fin (powFreePrimeFactors q B).card → ZMod q)) :=
  associatedHyperplaneSet q (canonicalExponentMatrix q B)

/-- Explicit `associatedHyperplaneSet` formula for `canonicalHyperplaneSet`. -/
theorem canonicalHyperplaneSet_def (q : ℕ) (B : Finset ℤ) :
    canonicalHyperplaneSet q B = associatedHyperplaneSet q (canonicalExponentMatrix q B) := by
  rfl

@[simp, grind =]
theorem mem_canonicalHyperplaneSet_iff {q : ℕ} {B : Finset ℤ}
    {H : Submodule (ZMod q) (Fin (powFreePrimeFactors q B).card → ZMod q)} :
    H ∈ canonicalHyperplaneSet q B ↔
      ∃ j : Fin B.card,
        ZMod.coordHyperplane (fun i ↦ (canonicalExponentMatrix q B i j : ZMod q)) = H := by
  rw [canonicalHyperplaneSet_def, mem_associatedHyperplaneSet_iff]

/-- Intrinsic three-way characterization for a finite set `B : Finset ℤ` of nonzero integers
containing no perfect `q`-th power under an odd prime `q`: `B` contains a `q`-th power modulo
almost every prime, `B` contains a `q`-th power modulo every prime `p ≠ q` not dividing
`∏ b ∈ B, b`, and `canonicalHyperplaneSet q B` contains a linear covering of
`Fin (powFreePrimeFactors q B).card → ZMod q` are equivalent. -/
theorem powResidue_hyperplaneCovering_tfae {q : ℕ} (hq : q.Prime) (hq_odd : Odd q)
    {B : Finset ℤ} (hB : ∀ b ∈ B, b ≠ 0) (hnpow : ∀ b ∈ B, ¬ Monoid.IsPower q b) :
    [ContainsPowModAlmostAllPrimes q B,
      ∀ p : ℕ, p.Prime → p ≠ q → ¬ (p : ℤ) ∣ ∏ b ∈ B, b → ContainsPowModPrime q B p,
      ∃ S ⊆ canonicalHyperplaneSet q B, Submodule.IsLinearCovering S].TFAE := by
  have hp_set :
      Finset.univ.image (canonicalPrimeTuple q B) =
        powFreePrimeFactors q (Finset.univ.image (canonicalElemTuple B)) := by
    rw [image_univ_canonicalPrimeTuple, image_univ_canonicalElemTuple]
  have htfae := powResidue_hyperplaneCovering_seq_tfae hq hq_odd
    (fun j ↦ hB _ (canonicalElemTuple_mem B j))
    (fun j ↦ hnpow _ (canonicalElemTuple_mem B j))
    (canonicalPrimeTuple_injective q B) hp_set
    (exactPrimePowDvd_canonicalExponentMatrix hB)
  simpa only [image_univ_canonicalElemTuple, prod_canonicalElemTuple,
    ← canonicalHyperplaneSet_def] using htfae

/-- For an odd prime `q` and a finite set `B : Finset ℤ` of nonzero integers containing no perfect
`q`-th power, `B` contains a `q`-th power modulo almost every prime if and only if
`canonicalHyperplaneSet q B` contains a linear covering. -/
theorem containsPowModAlmostAllPrimes_iff_exists_subset_canonicalHyperplaneSet {q : ℕ}
    (hq : q.Prime) (hq_odd : Odd q) {B : Finset ℤ} (hB : ∀ b ∈ B, b ≠ 0)
    (hnpow : ∀ b ∈ B, ¬ Monoid.IsPower q b) :
    ContainsPowModAlmostAllPrimes q B ↔
      ∃ S ⊆ canonicalHyperplaneSet q B, Submodule.IsLinearCovering S :=
  (powResidue_hyperplaneCovering_tfae hq hq_odd hB hnpow).out 1 3

/-- For an odd prime `q` and a finite set `B : Finset ℤ` of nonzero integers containing no perfect
`q`-th power, `B` contains a `q`-th power modulo every prime `p ≠ q` not dividing `∏ b ∈ B, b` if
and only if `canonicalHyperplaneSet q B` contains a linear covering. -/
theorem forall_unramified_iff_exists_subset_canonicalHyperplaneSet {q : ℕ}
    (hq : q.Prime) (hq_odd : Odd q) {B : Finset ℤ} (hB : ∀ b ∈ B, b ≠ 0)
    (hnpow : ∀ b ∈ B, ¬ Monoid.IsPower q b) :
    (∀ p : ℕ, p.Prime → p ≠ q → ¬ (p : ℤ) ∣ ∏ b ∈ B, b → ContainsPowModPrime q B p) ↔
      ∃ S ⊆ canonicalHyperplaneSet q B, Submodule.IsLinearCovering S :=
  (powResidue_hyperplaneCovering_tfae hq hq_odd hB hnpow).out 2 3

/-- For an odd prime `q` and a finite set `B : Finset ℤ` of nonzero integers containing no perfect
`q`-th power, `B` contains a `q`-th power modulo almost every prime if and only if
`canonicalHyperplaneSet q B` is a linear covering. -/
theorem containsPowModAlmostAllPrimes_iff_isLinearCovering_canonicalHyperplaneSet {q : ℕ}
    (hq : q.Prime) (hq_odd : Odd q) {B : Finset ℤ} (hB : ∀ b ∈ B, b ≠ 0)
    (hnpow : ∀ b ∈ B, ¬ Monoid.IsPower q b) :
    ContainsPowModAlmostAllPrimes q B ↔
      Submodule.IsLinearCovering (canonicalHyperplaneSet q B) := by
  have hp_set :
      Finset.univ.image (canonicalPrimeTuple q B) =
        powFreePrimeFactors q (Finset.univ.image (canonicalElemTuple B)) := by
    rw [image_univ_canonicalPrimeTuple, image_univ_canonicalElemTuple]
  have hiff := containsPowModAlmostAllPrimes_image_iff_isLinearCovering hq hq_odd
    (fun j ↦ hB _ (canonicalElemTuple_mem B j))
    (fun j ↦ hnpow _ (canonicalElemTuple_mem B j))
    (canonicalPrimeTuple_injective q B) hp_set
    (exactPrimePowDvd_canonicalExponentMatrix hB)
  rwa [image_univ_canonicalElemTuple, ← canonicalHyperplaneSet_def] at hiff

/-- For an odd prime `q` and a finite set `B : Finset ℤ` of nonzero integers containing no perfect
`q`-th power, `B` contains a `q`-th power modulo every prime `p ≠ q` not dividing `∏ b ∈ B, b` if
and only if `canonicalHyperplaneSet q B` is a linear covering. -/
theorem forall_unramified_iff_isLinearCovering_canonicalHyperplaneSet {q : ℕ}
    (hq : q.Prime) (hq_odd : Odd q) {B : Finset ℤ} (hB : ∀ b ∈ B, b ≠ 0)
    (hnpow : ∀ b ∈ B, ¬ Monoid.IsPower q b) :
    (∀ p : ℕ, p.Prime → p ≠ q → ¬ (p : ℤ) ∣ ∏ b ∈ B, b → ContainsPowModPrime q B p) ↔
      Submodule.IsLinearCovering (canonicalHyperplaneSet q B) :=
  (containsPowModAlmostAllPrimes_iff_forall_unramified hq hB).symm.trans
    (containsPowModAlmostAllPrimes_iff_isLinearCovering_canonicalHyperplaneSet hq hq_odd hB hnpow)

/-- For an odd prime `q` and a finite set `B : Finset ℤ` of nonzero integers containing no perfect
`q`-th power, `Nat.ContainsPowerResidueAlmostEveryPrime q (B : Set ℤ)` holds if and only if
`canonicalHyperplaneSet q B` is a linear covering. -/
theorem almostEveryPrime_iff_isLinearCovering_canonicalHyperplaneSet {q : ℕ}
    (hq : q.Prime) (hq_odd : Odd q) {B : Finset ℤ} (hB : ∀ b ∈ B, b ≠ 0)
    (hnpow : ∀ b ∈ B, ¬ Monoid.IsPower q b) :
    Nat.ContainsPowerResidueAlmostEveryPrime q (B : Set ℤ) ↔
      Submodule.IsLinearCovering (canonicalHyperplaneSet q B) :=
  (containsPowModAlmostAllPrimes_iff_almostEveryPrime hq hB).symm.trans
    (containsPowModAlmostAllPrimes_iff_isLinearCovering_canonicalHyperplaneSet hq hq_odd hB hnpow)

/-! ### Cardinality lower bound and small-set criterion -/

/-- If `q` is an odd prime and `B : Finset ℤ` is a finite set of nonzero integers containing no
perfect `q`-th power that contains a `q`-th power modulo almost every prime, then at least two
distinct primes divide the `q`-free parts of elements of `B` and `q + 1 ≤ B.card`. -/
theorem card_ge_add_one_of_containsPowModAlmostAllPrimes {q : ℕ} (hq : q.Prime) (hq_odd : Odd q)
    {B : Finset ℤ} (hB : ∀ b ∈ B, b ≠ 0) (hnpow : ∀ b ∈ B, ¬ Monoid.IsPower q b)
    (hcov : ContainsPowModAlmostAllPrimes q B) :
    2 ≤ (powFreePrimeFactors q B).card ∧ q + 1 ≤ B.card := by
  classical
  let _ : Fact q.Prime := ⟨hq⟩
  have hlin : Submodule.IsLinearCovering (canonicalHyperplaneSet q B) :=
    (containsPowModAlmostAllPrimes_iff_isLinearCovering_canonicalHyperplaneSet
      hq hq_odd hB hnpow).mp hcov
  constructor
  · by_contra! hk
    have hrank :
        Module.rank (ZMod q) (Fin (powFreePrimeFactors q B).card → ZMod q) ≤ 1 := by
      rw [← Module.finrank_eq_rank, Module.finrank_fin_fun]
      exact_mod_cast (Nat.lt_succ_iff.mp hk)
    exact Submodule.not_isLinearCovering_of_rank_le_one hrank _ hlin
  · let 𝒮 : Finset (Submodule (ZMod q) (Fin (powFreePrimeFactors q B).card → ZMod q)) :=
      (Finset.univ : Finset (Fin B.card)).image
        fun j ↦ ZMod.coordHyperplane (fun i ↦ (canonicalExponentMatrix q B i j : ZMod q))
    have h𝒮_coe :
        (𝒮 : Set (Submodule (ZMod q) (Fin (powFreePrimeFactors q B).card → ZMod q))) =
          canonicalHyperplaneSet q B := by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, ← associatedHyperplaneSet_def,
        ← canonicalHyperplaneSet_def]
    have h𝒮_cov :
        Submodule.IsLinearCovering
          (𝒮 : Set (Submodule (ZMod q) (Fin (powFreePrimeFactors q B).card → ZMod q))) := by
      rwa [h𝒮_coe]
    have hge : q + 1 ≤ 𝒮.card := card_ge_add_one_of_isLinearCovering_zmod h𝒮_cov
    have hle : 𝒮.card ≤ B.card :=
      (Finset.card_image_le
        (s := (Finset.univ : Finset (Fin B.card)))
        (f := fun j ↦
          ZMod.coordHyperplane (fun i ↦ (canonicalExponentMatrix q B i j : ZMod q)))).trans
        (by simp)
    exact hge.trans hle

/-- If `q` is an odd prime and `B : Finset ℤ` is a finite set of integers with `B.card < q + 1`
that contains a `q`-th power modulo almost every prime, then `B` contains a perfect `q`-th power
in `ℤ`. -/
theorem exists_isPower_of_card_lt_add_one {q : ℕ} (hq : q.Prime) (hq_odd : Odd q)
    {B : Finset ℤ} (hcard : B.card < q + 1)
    (hcov : ContainsPowModAlmostAllPrimes q B) :
    ∃ b ∈ B, Monoid.IsPower q b := by
  by_cases h0 : (0 : ℤ) ∈ B
  · exact ⟨0, h0, Monoid.isPower_iff.mpr ⟨0, (zero_pow hq.ne_zero).symm⟩⟩
  · by_contra! hnpow
    have hB : ∀ b ∈ B, b ≠ 0 := fun b hb hb0 ↦ h0 (hb0 ▸ hb)
    exact not_lt_of_ge
      (card_ge_add_one_of_containsPowModAlmostAllPrimes hq hq_odd hB hnpow hcov).2 hcard

/-- For an odd prime `q`, any finite set `B : Finset ℤ` of integers with `B.card < q + 1` contains
a `q`-th power modulo almost every prime if and only if `B` contains a perfect `q`-th power in
`ℤ`. -/
theorem containsPowModAlmostAllPrimes_iff_exists_isPower_of_card_lt {q : ℕ}
    (hq : q.Prime) (hq_odd : Odd q) {B : Finset ℤ} (hcard : B.card < q + 1) :
    ContainsPowModAlmostAllPrimes q B ↔ ∃ b ∈ B, Monoid.IsPower q b :=
  ⟨exists_isPower_of_card_lt_add_one hq hq_odd hcard,
    containsPowModAlmostAllPrimes_of_exists_isPower⟩

/-- For an odd prime `q`, any finite set `B : Finset ℤ` of integers with `B.card < q + 1`
satisfies `Nat.ContainsPowerResidueAlmostEveryPrime q (B : Set ℤ)` if and only if `B` contains
a perfect `q`-th power in `ℤ`. -/
theorem almostEveryPrime_iff_exists_isPower_of_card_lt {q : ℕ}
    (hq : q.Prime) (hq_odd : Odd q) {B : Finset ℤ} (hcard : B.card < q + 1) :
    Nat.ContainsPowerResidueAlmostEveryPrime q (B : Set ℤ) ↔ ∃ b ∈ B, Monoid.IsPower q b := by
  by_cases h0 : (0 : ℤ) ∈ B
  · have hpow : ∃ b ∈ B, Monoid.IsPower q b :=
      ⟨0, h0, Monoid.isPower_iff.mpr ⟨0, (zero_pow hq.ne_zero).symm⟩⟩
    exact iff_of_true (containsPowModAlmostAllPrimes_of_exists_isPower
      hpow).containsPowerResidueAlmostEveryPrime hpow
  · have hB : ∀ b ∈ B, b ≠ 0 := fun b hb hb0 ↦ h0 (hb0 ▸ hb)
    rw [← containsPowModAlmostAllPrimes_iff_almostEveryPrime hq hB]
    exact containsPowModAlmostAllPrimes_iff_exists_isPower_of_card_lt hq hq_odd hcard

/-! ### Invariance under exponentiation by nonzero elements of `ZMod q` -/

private lemma val_ne_zero_of_ne_zero {q : ℕ} [NeZero q] {u : ZMod q} (hu : u ≠ 0) :
    u.val ≠ 0 := by
  intro hv
  apply hu
  rw [← ZMod.natCast_zmod_val u, hv, Nat.cast_zero]

private lemma cast_factorization_powerFreePart_pow_val {q n : ℕ} [NeZero q] (hn : n ≠ 0)
    (u : ZMod q) (r : ℕ) :
    ((Nat.powerFreePart q (n ^ u.val)).factorization r : ZMod q) =
      u * ((Nat.powerFreePart q n).factorization r : ZMod q) := by
  have hn_pow : n ^ u.val ≠ 0 := pow_ne_zero u.val hn
  rw [Nat.factorization_powerFreePart hn_pow, Nat.factorization_powerFreePart hn,
    ZMod.natCast_mod, ZMod.natCast_mod, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.cast_mul, ZMod.natCast_zmod_val]

private lemma factorization_powerFreePart_pow_val_eq_zero_iff {q n : ℕ} (hq : q.Prime)
    (hn : n ≠ 0) {u : ZMod q} (hu : u ≠ 0) (r : ℕ) :
    (Nat.powerFreePart q (n ^ u.val)).factorization r = 0 ↔
      (Nat.powerFreePart q n).factorization r = 0 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hlt₁ : (Nat.powerFreePart q (n ^ u.val)).factorization r < q :=
    factorization_powerFreePart_lt hq.pos r
  have hlt₂ : (Nat.powerFreePart q n).factorization r < q :=
    factorization_powerFreePart_lt hq.pos r
  have hcast_zero_iff : ∀ {m : ℕ}, m < q → ((m : ZMod q) = 0 ↔ m = 0) := by
    intro m hm
    rw [ZMod.natCast_eq_zero_iff]
    refine ⟨fun hdvd ↦ ?_, fun h0 ↦ h0 ▸ dvd_zero q⟩
    by_contra hm_ne
    exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hm_ne) hm hdvd
  rw [← hcast_zero_iff hlt₁, ← hcast_zero_iff hlt₂,
    cast_factorization_powerFreePart_pow_val hn u r, mul_eq_zero_iff_left hu]

/-- For an odd prime `q`, an integer `x`, and `u : ZMod q` with `u ≠ 0`, `x ^ u.val` is a perfect
`q`-th power in `ℤ` if and only if `x` is a perfect `q`-th power in `ℤ`. -/
theorem isPower_pow_val_iff {q : ℕ} (hq : q.Prime) (hq_odd : Odd q) {x : ℤ} {u : ZMod q}
    (hu : u ≠ 0) :
    Monoid.IsPower q (x ^ u.val) ↔ Monoid.IsPower q x := by
  let _ : Fact q.Prime := ⟨hq⟩
  rcases eq_or_ne x 0 with rfl | hx
  · rw [zero_pow (val_ne_zero_of_ne_zero hu)]
  · have hx_pow : x ^ u.val ≠ 0 := pow_ne_zero u.val hx
    rw [isPower_iff_powerFreePart_natAbs_eq_one hq_odd hx_pow,
      isPower_iff_powerFreePart_natAbs_eq_one hq_odd hx, Int.natAbs_pow]
    have hn : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx
    have hm₁ : Nat.powerFreePart q (x.natAbs ^ u.val) ≠ 0 :=
      Nat.powerFreePart_ne_zero (pow_ne_zero u.val hn)
    have hm₂ : Nat.powerFreePart q x.natAbs ≠ 0 := Nat.powerFreePart_ne_zero hn
    constructor
    · intro h1
      refine Nat.eq_of_factorization_eq hm₂ one_ne_zero fun r ↦ ?_
      rw [Nat.factorization_one, Finsupp.zero_apply,
        ← factorization_powerFreePart_pow_val_eq_zero_iff hq hn hu r, h1, Nat.factorization_one,
        Finsupp.zero_apply]
    · intro h1
      refine Nat.eq_of_factorization_eq hm₁ one_ne_zero fun r ↦ ?_
      rw [Nat.factorization_one, Finsupp.zero_apply,
        factorization_powerFreePart_pow_val_eq_zero_iff hq hn hu r, h1, Nat.factorization_one,
        Finsupp.zero_apply]

private lemma primeFactors_powerFreePart_natAbs_pow_val {q : ℕ} (hq : q.Prime) (x : ℤ)
    {u : ZMod q} (hu : u ≠ 0) :
    (Nat.powerFreePart q (x ^ u.val).natAbs).primeFactors =
      (Nat.powerFreePart q x.natAbs).primeFactors := by
  let _ : Fact q.Prime := ⟨hq⟩
  rcases eq_or_ne x 0 with rfl | hx
  · rw [zero_pow (val_ne_zero_of_ne_zero hu)]
  · have hn : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx
    ext r
    rw [Int.natAbs_pow, ← Nat.support_factorization, ← Nat.support_factorization,
      Finsupp.mem_support_iff, Finsupp.mem_support_iff, not_iff_not]
    exact factorization_powerFreePart_pow_val_eq_zero_iff hq hn hu r

/-- For a prime `q`, an integer tuple `b : Fin l → ℤ`, and `a : Fin l → ZMod q` with
`∀ j, a j ≠ 0`, raising each `b j` to `(a j).val` preserves `powFreePrimeFactors q`. -/
theorem powFreePrimeFactors_image_pow_val {q : ℕ} (hq : q.Prime) {l : ℕ} (b : Fin l → ℤ)
    {a : Fin l → ZMod q} (ha : ∀ j, a j ≠ 0) :
    powFreePrimeFactors q (Finset.univ.image fun j ↦ b j ^ (a j).val) =
      powFreePrimeFactors q (Finset.univ.image b) := by
  ext r
  simp only [mem_powFreePrimeFactors_iff, Finset.mem_image, Finset.mem_univ, true_and,
    exists_exists_eq_and]
  refine exists_congr fun j ↦ ?_
  rw [primeFactors_powerFreePart_natAbs_pow_val hq (b j) (ha j)]

/-- For a prime `q`, nonzero integers `b : Fin l → ℤ`, nonzero exponents `a : Fin l → ZMod q`, and
prime factors `p : Fin k → ℕ`, raising each `b j` to `(a j).val` leaves every individual associated
hyperplane `ZMod.coordHyperplane` unchanged. -/
theorem coordHyperplane_pow_val_eq {q : ℕ} (hq : q.Prime) {k l : ℕ}
    {b : Fin l → ℤ} (hb : ∀ j, b j ≠ 0) {a : Fin l → ZMod q} (ha : ∀ j, a j ≠ 0)
    {p : Fin k → ℕ} (hp_prime : ∀ i, (p i).Prime) {ν ν' : Fin k → Fin l → ℕ}
    (hν : ∀ i j, Int.ExactPrimePowDvd (p i) (ν i j) (Nat.powerFreePart q (b j).natAbs : ℤ))
    (hν' : ∀ i j,
      Int.ExactPrimePowDvd (p i) (ν' i j) (Nat.powerFreePart q (b j ^ (a j).val).natAbs : ℤ))
    (j : Fin l) :
    ZMod.coordHyperplane (fun i ↦ (ν' i j : ZMod q)) =
      ZMod.coordHyperplane (fun i ↦ (ν i j : ZMod q)) := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hn : (b j).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (hb j)
  have hm : Nat.powerFreePart q (b j).natAbs ≠ 0 := Nat.powerFreePart_ne_zero hn
  have hm' : Nat.powerFreePart q (b j ^ (a j).val).natAbs ≠ 0 :=
    Nat.powerFreePart_ne_zero (Int.natAbs_ne_zero.mpr (pow_ne_zero (a j).val (hb j)))
  let u : (ZMod q)ˣ := Units.mk0 (a j) (ha j)
  have hvec : (fun i : Fin k ↦ (ν' i j : ZMod q)) = u • fun i : Fin k ↦ (ν i j : ZMod q) := by
    ext i
    have hν_eq : ν i j = (Nat.powerFreePart q (b j).natAbs).factorization (p i) := by
      have h := (Int.exactPrimePowDvd_iff_factorization_eq (hp_prime i)
        (Int.natCast_ne_zero.mpr hm)).mp (hν i j)
      rw [Int.natAbs_natCast] at h
      exact h.symm
    have hν'_eq :
        ν' i j = (Nat.powerFreePart q (b j ^ (a j).val).natAbs).factorization (p i) := by
      have h := (Int.exactPrimePowDvd_iff_factorization_eq (hp_prime i)
        (Int.natCast_ne_zero.mpr hm')).mp (hν' i j)
      rw [Int.natAbs_natCast] at h
      exact h.symm
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, u, Units.val_mk0]
    rw [hν'_eq, hν_eq, Int.natAbs_pow, cast_factorization_powerFreePart_pow_val hn (a j) (p i)]
  rw [hvec]
  exact ZMod.coordHyperplane_units_smul u _

/-- For a prime `q`, nonzero integers `b : Fin l → ℤ`, nonzero exponents `a : Fin l → ZMod q`, and
prime factors `p : Fin k → ℕ`, raising each `b j` to `(a j).val` leaves the associated hyperplane
set `associatedHyperplaneSet` unchanged. -/
theorem associatedHyperplaneSet_pow_val_eq {q : ℕ} (hq : q.Prime) {k l : ℕ}
    {b : Fin l → ℤ} (hb : ∀ j, b j ≠ 0) {a : Fin l → ZMod q} (ha : ∀ j, a j ≠ 0)
    {p : Fin k → ℕ} (hp_prime : ∀ i, (p i).Prime) {ν ν' : Fin k → Fin l → ℕ}
    (hν : ∀ i j, Int.ExactPrimePowDvd (p i) (ν i j) (Nat.powerFreePart q (b j).natAbs : ℤ))
    (hν' : ∀ i j,
      Int.ExactPrimePowDvd (p i) (ν' i j) (Nat.powerFreePart q (b j ^ (a j).val).natAbs : ℤ)) :
    associatedHyperplaneSet q ν' = associatedHyperplaneSet q ν := by
  ext H
  simp only [mem_associatedHyperplaneSet_iff]
  refine exists_congr fun j ↦ ?_
  rw [coordHyperplane_pow_val_eq hq hb ha hp_prime hν hν' j]

/-- For an odd prime `q`, any integer tuple `b : Fin l → ℤ`, and any tuple `a : Fin l → ZMod q` of
nonzero exponents, `{b j ^ (a j).val | j}` contains a `q`-th power modulo almost every prime if and
only if `{b j | j}` contains a `q`-th power modulo almost every prime. -/
theorem containsPowModAlmostAllPrimes_image_pow_val_iff {q : ℕ} (hq : q.Prime) (hq_odd : Odd q)
    {l : ℕ} (b : Fin l → ℤ) {a : Fin l → ZMod q} (ha : ∀ j, a j ≠ 0) :
    ContainsPowModAlmostAllPrimes q (Finset.univ.image fun j ↦ b j ^ (a j).val) ↔
      ContainsPowModAlmostAllPrimes q (Finset.univ.image b) := by
  let b' : Fin l → ℤ := fun j ↦ b j ^ (a j).val
  by_cases hpow : ∃ j : Fin l, Monoid.IsPower q (b j)
  · rcases hpow with ⟨j₀, hj₀⟩
    have hj₀' : Monoid.IsPower q (b' j₀) := (isPower_pow_val_iff hq hq_odd (ha j₀)).mpr hj₀
    have hB : ContainsPowModAlmostAllPrimes q (Finset.univ.image b) :=
      containsPowModAlmostAllPrimes_of_exists_isPower
        ⟨b j₀, Finset.mem_image_of_mem b (Finset.mem_univ j₀), hj₀⟩
    have hB' : ContainsPowModAlmostAllPrimes q (Finset.univ.image b') :=
      containsPowModAlmostAllPrimes_of_exists_isPower
        ⟨b' j₀, Finset.mem_image_of_mem b' (Finset.mem_univ j₀), hj₀'⟩
    exact iff_of_true hB' hB
  · push Not at hpow
    have hb : ∀ j : Fin l, b j ≠ 0 := by
      intro j hj0
      exact hpow j (Monoid.isPower_iff.mpr ⟨0, by rw [zero_pow hq.ne_zero, hj0]⟩)
    have hb' : ∀ j : Fin l, b' j ≠ 0 := fun j ↦ pow_ne_zero (a j).val (hb j)
    have hpow' : ∀ j : Fin l, ¬ Monoid.IsPower q (b' j) := fun j hp ↦
      hpow j ((isPower_pow_val_iff hq hq_odd (ha j)).mp hp)
    let B := Finset.univ.image b
    let p := canonicalPrimeTuple q B
    have hp_inj : Function.Injective p := canonicalPrimeTuple_injective q B
    have hp_prime : ∀ i, (p i).Prime := prime_canonicalPrimeTuple
    have hp_set : Finset.univ.image p = powFreePrimeFactors q B :=
      image_univ_canonicalPrimeTuple q B
    have hp_set' : Finset.univ.image p = powFreePrimeFactors q (Finset.univ.image b') := by
      rw [powFreePrimeFactors_image_pow_val hq b ha]
      exact hp_set
    let ν : Fin (powFreePrimeFactors q B).card → Fin l → ℕ :=
      fun i j ↦ (Nat.powerFreePart q (b j).natAbs).factorization (p i)
    let ν' : Fin (powFreePrimeFactors q B).card → Fin l → ℕ :=
      fun i j ↦ (Nat.powerFreePart q (b' j).natAbs).factorization (p i)
    have hν : ∀ i j,
        Int.ExactPrimePowDvd (p i) (ν i j) (Nat.powerFreePart q (b j).natAbs : ℤ) := by
      intro i j
      rw [Int.exactPrimePowDvd_iff_factorization_eq (hp_prime i)
        (Int.natCast_ne_zero.mpr (Nat.powerFreePart_ne_zero (Int.natAbs_ne_zero.mpr (hb j)))),
        Int.natAbs_natCast]
    have hν' : ∀ i j,
        Int.ExactPrimePowDvd (p i) (ν' i j) (Nat.powerFreePart q (b' j).natAbs : ℤ) := by
      intro i j
      rw [Int.exactPrimePowDvd_iff_factorization_eq (hp_prime i)
        (Int.natCast_ne_zero.mpr (Nat.powerFreePart_ne_zero (Int.natAbs_ne_zero.mpr (hb' j)))),
        Int.natAbs_natCast]
    rw [containsPowModAlmostAllPrimes_image_iff_isLinearCovering hq hq_odd hb' hpow' hp_inj
      hp_set' hν', containsPowModAlmostAllPrimes_image_iff_isLinearCovering hq hq_odd hb hpow
      hp_inj hp_set hν, associatedHyperplaneSet_pow_val_eq hq hb ha hp_prime hν hν']

/-- For an odd prime `q`, any integer tuple `b : Fin l → ℤ`, and any tuple `a : Fin l → ZMod q` of
nonzero exponents, `Set.range (fun j ↦ b j ^ (a j).val)` satisfies
`Nat.ContainsPowerResidueAlmostEveryPrime q` if and only if `Set.range b` does. -/
theorem almostEveryPrime_image_pow_val_iff {q : ℕ} (hq : q.Prime) (hq_odd : Odd q)
    {l : ℕ} (b : Fin l → ℤ) {a : Fin l → ZMod q} (ha : ∀ j, a j ≠ 0) :
    Nat.ContainsPowerResidueAlmostEveryPrime q (Set.range fun j ↦ b j ^ (a j).val) ↔
      Nat.ContainsPowerResidueAlmostEveryPrime q (Set.range b) := by
  let _ : Fact q.Prime := ⟨hq⟩
  by_cases h0 : ∃ j : Fin l, b j = 0
  · rcases h0 with ⟨j₀, hj₀⟩
    have hB : ContainsPowModAlmostAllPrimes q (Finset.univ.image b) :=
      containsPowModAlmostAllPrimes_of_exists_isPower
        ⟨0, hj₀ ▸ Finset.mem_image_of_mem b (Finset.mem_univ j₀),
          Monoid.isPower_iff.mpr ⟨0, (zero_pow hq.ne_zero).symm⟩⟩
    have hB' : ContainsPowModAlmostAllPrimes q (Finset.univ.image fun j ↦ b j ^ (a j).val) :=
      containsPowModAlmostAllPrimes_of_exists_isPower
        ⟨0, by
          have hj₀' : b j₀ ^ (a j₀).val = 0 := by
            rw [hj₀, zero_pow (val_ne_zero_of_ne_zero (ha j₀))]
          exact hj₀' ▸ Finset.mem_image_of_mem (fun j ↦ b j ^ (a j).val) (Finset.mem_univ j₀),
          Monoid.isPower_iff.mpr ⟨0, (zero_pow hq.ne_zero).symm⟩⟩
    have hcoe : ((Finset.univ.image b : Finset ℤ) : Set ℤ) = Set.range b := by simp
    have hcoe' :
        ((Finset.univ.image (fun j ↦ b j ^ (a j).val) : Finset ℤ) : Set ℤ) =
          Set.range (fun j ↦ b j ^ (a j).val) := by simp
    exact iff_of_true (hcoe' ▸ hB'.containsPowerResidueAlmostEveryPrime)
      (hcoe ▸ hB.containsPowerResidueAlmostEveryPrime)
  · push Not at h0
    have hb' : ∀ j : Fin l, b j ^ (a j).val ≠ 0 := fun j ↦ pow_ne_zero (a j).val (h0 j)
    rw [← containsPowModAlmostAllPrimes_image_iff_almostEveryPrime hq hb',
      ← containsPowModAlmostAllPrimes_image_iff_almostEveryPrime hq h0]
    exact containsPowModAlmostAllPrimes_image_pow_val_iff hq hq_odd b ha

/-- For an odd prime `q`, any integer tuple `b : Fin l → ℤ`, and any tuple `a : Fin l → ZMod q` of
nonzero exponents, `{b j ^ (a j).val | j}` contains a `q`-th power modulo every prime `r ≠ q` not
dividing `∏ j, b j ^ (a j).val` if and only if `{b j | j}` contains a `q`-th power modulo every
prime `r ≠ q` not dividing `∏ j, b j`. -/
theorem forall_unramified_image_pow_val_iff {q : ℕ} (hq : q.Prime) (hq_odd : Odd q) {l : ℕ}
    (b : Fin l → ℤ) {a : Fin l → ZMod q} (ha : ∀ j, a j ≠ 0) :
    (∀ r : ℕ, r.Prime → r ≠ q → ¬ (r : ℤ) ∣ ∏ j, b j ^ (a j).val →
        ContainsPowModPrime q (Finset.univ.image fun j ↦ b j ^ (a j).val) r) ↔
      (∀ r : ℕ, r.Prime → r ≠ q → ¬ (r : ℤ) ∣ ∏ j, b j →
        ContainsPowModPrime q (Finset.univ.image b) r) := by
  let _ : Fact q.Prime := ⟨hq⟩
  by_cases h0 : ∃ j : Fin l, b j = 0
  · rcases h0 with ⟨j₀, hj₀⟩
    have hprod : ∏ j : Fin l, b j = 0 := Finset.prod_eq_zero (Finset.mem_univ j₀) hj₀
    have hprod' : ∏ j : Fin l, b j ^ (a j).val = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀)
        (by rw [hj₀, zero_pow (val_ne_zero_of_ne_zero (ha j₀))])
    exact iff_of_true (fun r _ _ hndvd ↦ absurd (hprod' ▸ dvd_zero (r : ℤ)) hndvd)
      (fun r _ _ hndvd ↦ absurd (hprod ▸ dvd_zero (r : ℤ)) hndvd)
  · push Not at h0
    have hb' : ∀ j : Fin l, b j ^ (a j).val ≠ 0 := fun j ↦ pow_ne_zero (a j).val (h0 j)
    exact (containsPowModAlmostAllPrimes_image_iff_forall_unramified hq hb').symm.trans
      ((containsPowModAlmostAllPrimes_image_pow_val_iff hq hq_odd b ha).trans
        (containsPowModAlmostAllPrimes_image_iff_forall_unramified hq h0))

/-- For an odd prime `q`, any integer tuple `b : Fin l → ℤ`, and any tuple `a : Fin l → ZMod q` of
nonzero exponents, `{b j ^ (a j).val | j}` contains a `q`-th power modulo every prime `r ≠ q` not
dividing `∏ x ∈ Finset.univ.image (fun j ↦ b j ^ (a j).val), x` if and only if `{b j | j}`
contains a `q`-th power modulo every prime `r ≠ q` not dividing `∏ x ∈ Finset.univ.image b, x`. -/
theorem forall_unramified_prod_image_pow_val_iff {q : ℕ} (hq : q.Prime) (hq_odd : Odd q) {l : ℕ}
    (b : Fin l → ℤ) {a : Fin l → ZMod q} (ha : ∀ j, a j ≠ 0) :
    (∀ r : ℕ, r.Prime → r ≠ q →
        ¬ (r : ℤ) ∣ ∏ x ∈ Finset.univ.image (fun j ↦ b j ^ (a j).val), x →
        ContainsPowModPrime q (Finset.univ.image fun j ↦ b j ^ (a j).val) r) ↔
      (∀ r : ℕ, r.Prime → r ≠ q → ¬ (r : ℤ) ∣ ∏ x ∈ Finset.univ.image b, x →
        ContainsPowModPrime q (Finset.univ.image b) r) := by
  let _ : Fact q.Prime := ⟨hq⟩
  let B : Finset ℤ := Finset.univ.image b
  let B' : Finset ℤ := Finset.univ.image fun j ↦ b j ^ (a j).val
  by_cases h0 : ∃ j : Fin l, b j = 0
  · rcases h0 with ⟨j₀, hj₀⟩
    have h0B : (0 : ℤ) ∈ B := hj₀ ▸ Finset.mem_image_of_mem b (Finset.mem_univ j₀)
    have h0B' : (0 : ℤ) ∈ B' := by
      have hj₀' : b j₀ ^ (a j₀).val = 0 := by
        rw [hj₀, zero_pow (val_ne_zero_of_ne_zero (ha j₀))]
      exact hj₀' ▸ Finset.mem_image_of_mem (fun j ↦ b j ^ (a j).val) (Finset.mem_univ j₀)
    exact iff_of_true
      (fun r _ _ _ ↦ containsPowModPrime_iff.mpr ⟨0, h0B', isPowResidueMod_zero hq.pos⟩)
      (fun r _ _ _ ↦ containsPowModPrime_iff.mpr ⟨0, h0B, isPowResidueMod_zero hq.pos⟩)
  · push Not at h0
    have hB : ∀ x ∈ B, x ≠ 0 := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      exact h0 j
    have hB' : ∀ x ∈ B', x ≠ 0 := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      exact pow_ne_zero (a j).val (h0 j)
    exact (containsPowModAlmostAllPrimes_iff_forall_unramified hq hB').symm.trans
      ((containsPowModAlmostAllPrimes_image_pow_val_iff hq hq_odd b ha).trans
        (containsPowModAlmostAllPrimes_iff_forall_unramified hq hB))

end Papers.arxiv_2305_01856
