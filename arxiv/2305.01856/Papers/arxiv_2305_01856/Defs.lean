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

public import PaperLib.NumberTheory.Prime.PowerResidueDensity.KummerAvoidance
public import PaperLib.NumberTheory.Prime.PowerResidueDensity.PowerFree
public import PaperLib.NumberTheory.Prime.PowerResidueDensity.RelativePrimeDensity
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Foundational Definitions and q-Free Reductions for Prime Power Residues

This module formalizes the foundational arithmetic and linear-algebraic definitions and reduction
lemmas for `q`-th power residues modulo primes and associated hyperplane families over `ZMod q`,
building on `Nat.powerFreePart`, `Int.powerFreePart`, `Int.ExactPrimePowDvd`, `Monoid.IsPower`,
`Nat.powerResiduePrimeSet`, `Nat.ContainsPowerResidueAlmostEveryPrime`, and `ZMod.coordHyperplane`.

## Main declarations

* `Papers.arxiv_2305_01856.IsPowResidueMod`,
  `Papers.arxiv_2305_01856.ContainsPowModPrime`,
  `Papers.arxiv_2305_01856.ContainsPowModAlmostAllPrimes`: `q`-th power residue predicates modulo
  `p`, finite sets of integers containing a `q`-th power modulo `p`, and finite sets containing a
  `q`-th power modulo cofinitely many primes (bridged to `Nat.powerResiduePrimeSet`,
  `Nat.ContainsPowerResidueAlmostEveryPrime`, `Filter.cofinite`, and
  `IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)`).
* `Papers.arxiv_2305_01856.skalbaSeqCondition`, `Papers.arxiv_2305_01856.skalbaCondition`:
  Skalba's algebraic condition for indexed tuples and finite sets of integers, together with
  equivalence between integer-base and rational-base `q`-th power witnesses.
* `Papers.arxiv_2305_01856.isPowResidueMod_neg_iff_of_odd`,
  `Papers.arxiv_2305_01856.isPowResidueMod_natAbs_iff_of_odd`,
  `Papers.arxiv_2305_01856.isPower_iff_powerFreePart_natAbs_eq_one`,
  `Papers.arxiv_2305_01856.isPowResidueMod_powerFreePart_iff`,
  `Papers.arxiv_2305_01856.containsPowModPrime_image_powerFreePart_iff`,
  `Papers.arxiv_2305_01856.containsPowModAlmostAllPrimes_image_powerFreePart_iff`,
  `Papers.arxiv_2305_01856.powerFreePart_three_example`: sign and `q`-free invariance of `q`-th
  power residues for odd exponents via `Nat.powerFreePart` and `Int.powerFreePart`.
* `Papers.arxiv_2305_01856.powFreePrimeFactors`,
  `Papers.arxiv_2305_01856.associatedHyperplaneSet`,
  `Papers.arxiv_2305_01856.scaledExponentMatrix`: prime divisors of `q`-free parts, associated
  hyperplane families `ZMod.coordHyperplane` in `Fin k → ZMod q`, and the scaled exponent matrix
  over `ZMod q`.

## Source correspondence

* `elsarticle-template-num.tex` (`arXiv:2305.01856v1`):
  - Section 1.1:
    `IsPowResidueMod`, `ContainsPowModPrime`, `ContainsPowModAlmostAllPrimes`,
    `skalbaSeqCondition`, `skalbaCondition`.
  - Section 1.2: `isPowResidueMod_neg_iff_of_odd`,
    `isPowResidueMod_natAbs_iff_of_odd`, `isPower_iff_powerFreePart_natAbs_eq_one`,
    `isPowResidueMod_powerFreePart_iff`, `containsPowModPrime_image_powerFreePart_iff`,
    `containsPowModAlmostAllPrimes_image_powerFreePart_iff`, `powerFreePart_three_example`.
  - Section 1.4: `powFreePrimeFactors`, `associatedHyperplaneSet`.
  - Section 2: `scaledExponentMatrix`,
    `mulVec_scaledExponentMatrix`.

## Formalization Notes

None.
-/

public section

open PaperLib

namespace Papers.arxiv_2305_01856

namespace Monoid

/-- An element `x` of a monoid `M` is an `n`-th power if `x = y ^ n` for some `y : M`. -/
def IsPower {M : Type*} [Monoid M] (n : ℕ) (x : M) : Prop :=
  ∃ y : M, x = y ^ n

/-- Characterization of `Monoid.IsPower`. -/
theorem isPower_iff {M : Type*} [Monoid M] {n : ℕ} {x : M} :
    IsPower n x ↔ ∃ y : M, x = y ^ n :=
  Iff.rfl

end Monoid

/-! ### Power residue and perfect power predicates -/

/-- An integer `b` is a `q`-th power residue modulo `p` if `(b : ZMod p)` is a `q`-th power in
`ZMod p`. -/
def IsPowResidueMod (q : ℕ) (b : ℤ) (p : ℕ) : Prop :=
  ∃ x : ZMod p, x ^ q = (b : ZMod p)

/-- Explicit existential formula for `IsPowResidueMod`. -/
theorem isPowResidueMod_def (q : ℕ) (b : ℤ) (p : ℕ) :
    IsPowResidueMod q b p = (∃ x : ZMod p, x ^ q = (b : ZMod p)) := by
  rfl

@[simp, grind =]
theorem isPowResidueMod_iff {q : ℕ} {b : ℤ} {p : ℕ} :
    IsPowResidueMod q b p ↔ ∃ x : ZMod p, x ^ q = (b : ZMod p) := by
  rfl

/-- An integer `b` is a `q`-th power residue modulo `p` if and only if `(p : ℤ) ∣ x ^ q - b` for
some integer `x`. -/
theorem isPowResidueMod_iff_exists_dvd {q : ℕ} {b : ℤ} {p : ℕ} :
    IsPowResidueMod q b p ↔ ∃ x : ℤ, (p : ℤ) ∣ x ^ q - b := by
  rw [isPowResidueMod_iff]
  rcases eq_or_ne p 0 with rfl | hp
  · constructor <;> rintro ⟨x, hx⟩
    · let y : ℤ := x
      have hy : y ^ q = b := hx
      exact ⟨y, by rw [hy, sub_self]; exact dvd_zero _⟩
    · let y : ZMod 0 := x
      have hy : y ^ q = (b : ZMod 0) := sub_eq_zero.mp (zero_dvd_iff.mp hx)
      exact ⟨y, hy⟩
  · have : NeZero p := ⟨hp⟩
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨(x.val : ℤ), ?_⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, hx, sub_self]
    · rintro ⟨x, hx⟩
      refine ⟨(x : ZMod p), ?_⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
      push_cast at hx
      exact sub_eq_zero.mp hx

/-- An integer `b` is a quadratic residue (`q = 2`) modulo `p` if and only if `(b : ZMod p)` is a
square in `ZMod p`. -/
theorem isPowResidueMod_two_iff_isSquare {b : ℤ} {p : ℕ} :
    IsPowResidueMod 2 b p ↔ IsSquare (b : ZMod p) := by
  simp [IsSquare, sq, eq_comm]

/-- Every `q`-th power `Monoid.IsPower q b` in `ℤ` is a `q`-th power residue modulo every `p : ℕ`.
-/
theorem isPowResidueMod_of_isPower {q : ℕ} {b : ℤ} (hb : Monoid.IsPower q b) (p : ℕ) :
    IsPowResidueMod q b p := by
  rcases Monoid.isPower_iff.mp hb with ⟨d, rfl⟩
  exact ⟨(d : ZMod p), by push_cast; rfl⟩

/-- For `0 < q`, `0` is a `q`-th power residue modulo every `p : ℕ`. -/
theorem isPowResidueMod_zero {q p : ℕ} (hq : 0 < q) :
    IsPowResidueMod q 0 p :=
  ⟨0, by simp [hq.ne']⟩

/-- The integer `1` is a `q`-th power residue modulo every `p : ℕ`. -/
theorem isPowResidueMod_one {q p : ℕ} :
    IsPowResidueMod q 1 p :=
  ⟨1, by simp⟩

/-- A finite set `B : Finset ℤ` contains a `q`-th power modulo `p` if some element `b ∈ B` is a
`q`-th power residue modulo `p`. -/
def ContainsPowModPrime (q : ℕ) (B : Finset ℤ) (p : ℕ) : Prop :=
  ∃ b ∈ B, IsPowResidueMod q b p

/-- Explicit existential formula for `ContainsPowModPrime`. -/
theorem containsPowModPrime_def (q : ℕ) (B : Finset ℤ) (p : ℕ) :
    ContainsPowModPrime q B p = (∃ b ∈ B, IsPowResidueMod q b p) := by
  rfl

@[simp, grind =]
theorem containsPowModPrime_iff {q : ℕ} {B : Finset ℤ} {p : ℕ} :
    ContainsPowModPrime q B p ↔ ∃ b ∈ B, IsPowResidueMod q b p := by
  rfl

/-- Membership in `Nat.powerResiduePrimeSet q (B : Set ℤ)` is equivalent to `p.Prime` together
with `ContainsPowModPrime q B p`. -/
theorem mem_powerResiduePrimeSet_iff_containsPowModPrime {q : ℕ} {B : Finset ℤ} {p : ℕ} :
    p ∈ Nat.powerResiduePrimeSet q (B : Set ℤ) ↔ p.Prime ∧ ContainsPowModPrime q B p := by
  rw [Nat.mem_powerResiduePrimeSet_iff, containsPowModPrime_iff]
  refine and_congr_right fun _ ↦ exists_congr fun b ↦ ?_
  rw [Finset.mem_coe]
  exact and_congr_right fun _ ↦ isPowResidueMod_iff_exists_dvd.symm

/-- The empty set never contains a `q`-th power modulo `p`. -/
theorem not_containsPowModPrime_empty (q p : ℕ) :
    ¬ ContainsPowModPrime q ∅ p := by
  simp

/-- A finite set `B : Finset ℤ` contains a `q`-th power modulo cofinitely many primes if the prime
complement `{p : ℕ | p.Prime} \ Nat.powerResiduePrimeSet q (B : Set ℤ)` is finite. -/
def ContainsPowModAlmostAllPrimes (q : ℕ) (B : Finset ℤ) : Prop :=
  ({p : ℕ | p.Prime} \ Nat.powerResiduePrimeSet q (B : Set ℤ)).Finite

/-- Explicit set-finiteness formula for `ContainsPowModAlmostAllPrimes`. -/
theorem containsPowModAlmostAllPrimes_def (q : ℕ) (B : Finset ℤ) :
    ContainsPowModAlmostAllPrimes q B =
      ({p : ℕ | p.Prime} \ Nat.powerResiduePrimeSet q (B : Set ℤ)).Finite := by
  rfl

/-- Characterization of `ContainsPowModAlmostAllPrimes` via finiteness of the exceptional set
of primes where `ContainsPowModPrime q B p` fails. -/
theorem containsPowModAlmostAllPrimes_iff {q : ℕ} {B : Finset ℤ} :
    ContainsPowModAlmostAllPrimes q B ↔ {p : ℕ | p.Prime ∧ ¬ ContainsPowModPrime q B p}.Finite := by
  have heq :
      {p : ℕ | p.Prime} \ Nat.powerResiduePrimeSet q (B : Set ℤ) =
        {p : ℕ | p.Prime ∧ ¬ ContainsPowModPrime q B p} := by
    ext p
    rw [Set.mem_sdiff, Set.mem_ofPred_eq, mem_powerResiduePrimeSet_iff_containsPowModPrime,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨hp, h⟩ ↦ ⟨hp, fun hc ↦ h ⟨hp, hc⟩⟩, fun ⟨hp, hc⟩ ↦ ⟨hp, fun ⟨_, h⟩ ↦ hc h⟩⟩
  rw [containsPowModAlmostAllPrimes_def, heq]

/-- Characterization of `ContainsPowModAlmostAllPrimes` via `Filter.cofinite`. -/
theorem containsPowModAlmostAllPrimes_iff_eventually_cofinite {q : ℕ} {B : Finset ℤ} :
    ContainsPowModAlmostAllPrimes q B ↔
      ∀ᶠ p in Filter.cofinite, p.Prime → ContainsPowModPrime q B p := by
  simp [containsPowModAlmostAllPrimes_iff, Filter.eventually_cofinite, not_imp]

/-- Cofinite prime power-residue coverage implies relative prime density `1`
(`Nat.ContainsPowerResidueAlmostEveryPrime`). -/
theorem ContainsPowModAlmostAllPrimes.containsPowerResidueAlmostEveryPrime {q : ℕ} {B : Finset ℤ}
    (h : ContainsPowModAlmostAllPrimes q B) :
    Nat.ContainsPowerResidueAlmostEveryPrime q (B : Set ℤ) :=
  (Nat.containsPowerResidueAlmostEveryPrime_def q (B : Set ℤ)).mpr
    (Nat.hasRelativePrimeDensity_one_of_finite_compl_prime h)

/-- The empty set does not contain a `q`-th power modulo almost every prime. -/
theorem not_containsPowModAlmostAllPrimes_empty {q : ℕ} :
    ¬ ContainsPowModAlmostAllPrimes q ∅ := by
  rw [containsPowModAlmostAllPrimes_iff]
  simpa using Nat.infinite_setOfPred_prime

/-- Any finite set of integers containing a perfect `q`-th power contains a `q`-th power modulo
almost every prime. -/
theorem containsPowModAlmostAllPrimes_of_exists_isPower {q : ℕ} {B : Finset ℤ}
    (hB : ∃ b ∈ B, Monoid.IsPower q b) :
    ContainsPowModAlmostAllPrimes q B := by
  rcases hB with ⟨b, hbB, hb⟩
  rw [containsPowModAlmostAllPrimes_iff]
  refine Set.Finite.subset Set.finite_empty ?_
  rintro p ⟨_, hp⟩
  exact hp ⟨b, hbB, isPowResidueMod_of_isPower hb p⟩

/-- If `B` consists of nonzero integers and contains a `q`-th power modulo every prime `p ≠ q` not
dividing `∏ b ∈ B, b`, then `B` contains a `q`-th power modulo almost every prime. -/
theorem containsPowModAlmostAllPrimes_of_forall_unramified {q : ℕ} {B : Finset ℤ}
    (hB : ∀ b ∈ B, b ≠ 0)
    (hunram : ∀ p : ℕ, p.Prime → p ≠ q → ¬ (p : ℤ) ∣ ∏ b ∈ B, b → ContainsPowModPrime q B p) :
    ContainsPowModAlmostAllPrimes q B := by
  classical
  rw [containsPowModAlmostAllPrimes_iff]
  have hprod_ne : (∏ b ∈ B, b).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr hB)
  refine (Finset.finite_toSet (insert q (∏ b ∈ B, b).natAbs.primeFactors)).subset ?_
  rintro p ⟨hp, hnot⟩
  simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Nat.mem_primeFactors]
  by_cases hpq : p = q
  · exact Or.inl hpq
  · refine Or.inr ⟨hp, ?_, hprod_ne⟩
    rw [← Int.natCast_dvd]
    by_contra hpB
    exact hnot (hunram p hp hpq hpB)

/-- Finiteness of exceptional rational primes in `ContainsPowModAlmostAllPrimes` is equivalent to
finiteness of exceptional height-one prime ideals of `NumberField.RingOfIntegers ℚ`. -/
theorem containsPowModAlmostAllPrimes_iff_finite_heightOneSpectrum {q : ℕ} {B : Finset ℤ} :
    ContainsPowModAlmostAllPrimes q B ↔
      {𝔭 : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) |
        ¬ ContainsPowModPrime q B (Ideal.absNorm 𝔭.asIdeal)}.Finite := by
  rw [containsPowModAlmostAllPrimes_iff]
  let f : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) → ℕ :=
    fun 𝔭 ↦ Ideal.absNorm 𝔭.asIdeal
  have hf_inj : Function.Injective f := by
    intro v w hvw
    apply IsDedekindDomain.HeightOneSpectrum.ext
    rw [← Rat.RingOfIntegers.ideal_span_absNorm_eq_self v.asIdeal,
      ← Rat.RingOfIntegers.ideal_span_absNorm_eq_self w.asIdeal]
    dsimp [f] at hvw
    rw [hvw]
  have himg :
      f '' {𝔭 : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) |
        ¬ ContainsPowModPrime q B (Ideal.absNorm 𝔭.asIdeal)} =
        {p : ℕ | p.Prime ∧ ¬ ContainsPowModPrime q B p} := by
    ext p
    constructor
    · rintro ⟨𝔭, h𝔭, rfl⟩
      refine ⟨?_, h𝔭⟩
      simpa [f, Rat.HeightOneSpectrum.absNorm_asIdeal] using
        Rat.HeightOneSpectrum.prime_natGenerator 𝔭
    · rintro ⟨hp, hnot⟩
      rcases Rat.HeightOneSpectrum.exists_absNorm_eq hp with ⟨𝔭, h𝔭⟩
      refine ⟨𝔭, ?_, h𝔭⟩
      change ¬ ContainsPowModPrime q B (Ideal.absNorm 𝔭.asIdeal)
      rwa [h𝔭]
  rw [← himg, Set.finite_image_iff hf_inj.injOn]

/-! ### Skalba's algebraic condition -/

/-- Indexed form of Skalba's algebraic condition for a finite family `b : ι → ℤ`: for every integer
tuple `c : ι → ℤ`, there exists `f : ι → ℤ` with `∑ j, f j ≢ 0 (mod q)` such that
`∏ j, (b j : ℚ) ^ (c j * f j)` is the `q`-th power of an integer. -/
def skalbaSeqCondition (q : ℕ) {ι : Type*} [Fintype ι] (b : ι → ℤ) : Prop :=
  ∀ c : ι → ℤ, ∃ f : ι → ℤ,
    (∑ j : ι, f j : ZMod q) ≠ 0 ∧ ∃ d : ℤ, ∏ j : ι, (b j : ℚ) ^ (c j * f j) = (d : ℚ) ^ q

/-- Explicit formula for `skalbaSeqCondition`. -/
theorem skalbaSeqCondition_def (q : ℕ) {ι : Type*} [Fintype ι] (b : ι → ℤ) :
    skalbaSeqCondition q b =
      (∀ c : ι → ℤ, ∃ f : ι → ℤ,
        (∑ j : ι, f j : ZMod q) ≠ 0 ∧
          ∃ d : ℤ, ∏ j : ι, (b j : ℚ) ^ (c j * f j) = (d : ℚ) ^ q) := by
  rfl

@[simp, grind =]
theorem skalbaSeqCondition_iff {q : ℕ} {ι : Type*} [Fintype ι] {b : ι → ℤ} :
    skalbaSeqCondition q b ↔
      ∀ c : ι → ℤ, ∃ f : ι → ℤ,
        (∑ j : ι, f j : ZMod q) ≠ 0 ∧
          ∃ d : ℤ, ∏ j : ι, (b j : ℚ) ^ (c j * f j) = (d : ℚ) ^ q := by
  rfl

/-- Finite-set form of Skalba's algebraic condition for `B : Finset ℤ`: for every integer weighting
`c : B → ℤ`, there exists `f : B → ℤ` with `∑ b, f b ≢ 0 (mod q)` such that
`∏ b, (b : ℚ) ^ (c b * f b)` is the `q`-th power of an integer. -/
def skalbaCondition (q : ℕ) (B : Finset ℤ) : Prop :=
  ∀ c : B → ℤ, ∃ f : B → ℤ,
    (∑ b : B, f b : ZMod q) ≠ 0 ∧ ∃ d : ℤ, ∏ b : B, ((b : ℤ) : ℚ) ^ (c b * f b) = (d : ℚ) ^ q

/-- Explicit formula for `skalbaCondition`. -/
theorem skalbaCondition_def (q : ℕ) (B : Finset ℤ) :
    skalbaCondition q B =
      (∀ c : B → ℤ, ∃ f : B → ℤ,
        (∑ b : B, f b : ZMod q) ≠ 0 ∧
          ∃ d : ℤ, ∏ b : B, ((b : ℤ) : ℚ) ^ (c b * f b) = (d : ℚ) ^ q) := by
  rfl

@[simp, grind =]
theorem skalbaCondition_iff {q : ℕ} {B : Finset ℤ} :
    skalbaCondition q B ↔
      ∀ c : B → ℤ, ∃ f : B → ℤ,
        (∑ b : B, f b : ZMod q) ≠ 0 ∧
          ∃ d : ℤ, ∏ b : B, ((b : ℤ) : ℚ) ^ (c b * f b) = (d : ℚ) ^ q := by
  rfl

/-- For an injective family `b : ι → ℤ`, the indexed Skalba condition on `b` is equivalent to the
finite-set Skalba condition on `Finset.univ.image b`. -/
theorem skalbaSeqCondition_iff_skalbaCondition_image {q : ℕ} {ι : Type*} [Fintype ι] {b : ι → ℤ}
    (hb : Function.Injective b) :
    skalbaSeqCondition q b ↔ skalbaCondition q (Finset.univ.image b) := by
  let B := Finset.univ.image b
  let e : ι ≃ B := Equiv.ofBijective
    (fun j ↦ ⟨b j, Finset.mem_image_of_mem b (Finset.mem_univ j)⟩)
    ⟨fun i j hij ↦ hb (Subtype.ext_iff.mp hij), fun ⟨y, hy⟩ ↦ by
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      exact ⟨j, rfl⟩⟩
  have he_val : ∀ j : ι, ((e j : B) : ℤ) = b j := fun _ ↦ rfl
  constructor
  · intro h c
    rcases h (fun j ↦ c (e j)) with ⟨f, hf_sum, d, hd⟩
    refine ⟨fun x ↦ f (e.symm x), ?_, d, ?_⟩
    · have hsum : (∑ x : B, (f (e.symm x) : ZMod q)) = ∑ j : ι, (f j : ZMod q) :=
        Fintype.sum_equiv e.symm (fun x ↦ (f (e.symm x) : ZMod q)) (fun j ↦ (f j : ZMod q))
          fun _ ↦ rfl
      rwa [hsum]
    · rw [← hd]
      exact Fintype.prod_equiv e.symm
        (fun x : B ↦ ((x : ℤ) : ℚ) ^ (c x * f (e.symm x)))
        (fun j : ι ↦ (b j : ℚ) ^ (c (e j) * f j))
        fun x ↦ by
          have hx : e (e.symm x) = x := e.apply_symm_apply x
          rw [← he_val (e.symm x), hx]
  · intro h c
    rcases h (fun x ↦ c (e.symm x)) with ⟨f, hf_sum, d, hd⟩
    refine ⟨fun j ↦ f (e j), ?_, d, ?_⟩
    · have hsum : (∑ j : ι, (f (e j) : ZMod q)) = ∑ x : B, (f x : ZMod q) :=
        Fintype.sum_equiv e (fun j ↦ (f (e j) : ZMod q)) (fun x ↦ (f x : ZMod q))
          fun _ ↦ rfl
      rwa [hsum]
    · rw [← hd]
      exact Fintype.prod_equiv e
        (fun j : ι ↦ (b j : ℚ) ^ (c j * f (e j)))
        (fun x : B ↦ ((x : ℤ) : ℚ) ^ (c (e.symm x) * f x))
        fun j ↦ by simp [he_val j, e.symm_apply_apply]

/-- For `0 < q` and a family of nonzero integers `b : ι → ℤ`, requiring an integer base `d : ℤ` in
`skalbaSeqCondition` is equivalent to requiring a rational base `r : ℚ`. -/
theorem skalbaSeqCondition_iff_exists_rat_pow {q : ℕ} {ι : Type*} [Fintype ι] {b : ι → ℤ}
    (hq : 0 < q) (hb : ∀ j : ι, b j ≠ 0) :
    skalbaSeqCondition q b ↔
      ∀ c : ι → ℤ, ∃ f : ι → ℤ,
        (∑ j : ι, f j : ZMod q) ≠ 0 ∧
          ∃ r : ℚ, ∏ j : ι, (b j : ℚ) ^ (c j * f j) = r ^ q := by
  constructor
  · intro h c
    rcases h c with ⟨f, hf, d, hd⟩
    exact ⟨f, hf, (d : ℚ), hd⟩
  · intro h c
    rcases h c with ⟨f, hf, r, hr⟩
    let m : ι → ℤ := fun j ↦ if 0 ≤ c j then |f j| else -|f j|
    let f' : ι → ℤ := fun j ↦ f j + (q : ℤ) * m j
    have hnonneg : ∀ j : ι, 0 ≤ c j * f' j := by
      intro j
      have hq1 : (1 : ℤ) ≤ q := by exact_mod_cast hq
      have hmul : |f j| ≤ (q : ℤ) * |f j| := le_mul_of_one_le_left (abs_nonneg _) hq1
      by_cases hcj : 0 ≤ c j
      · have hfj : 0 ≤ f' j := by
          have habs : -f j ≤ |f j| := neg_le_abs (f j)
          have hm_eq : m j = |f j| := by simp [m, hcj]
          have hf'_eq : f' j = f j + (q : ℤ) * |f j| := by rw [← hm_eq]
          omega
        exact mul_nonneg hcj hfj
      · have hcj' : c j ≤ 0 := le_of_not_ge hcj
        have hfj : f' j ≤ 0 := by
          have habs : f j ≤ |f j| := le_abs_self (f j)
          have hm_eq : m j = -|f j| := by simp [m, hcj]
          have hf'_eq : f' j = f j - (q : ℤ) * |f j| := by
            dsimp [f']
            rw [hm_eq, mul_neg, sub_eq_add_neg]
          omega
        exact mul_nonneg_of_nonpos_of_nonpos hcj' hfj
    have hf'_sum : (∑ j : ι, f' j : ZMod q) ≠ 0 := by
      have hcast : ∀ j : ι, (f' j : ZMod q) = (f j : ZMod q) := by
        intro j
        simp [f']
      simpa [hcast] using hf
    let s : ℚ := r * ∏ j : ι, (b j : ℚ) ^ (c j * m j)
    have hprod_s : ∏ j : ι, (b j : ℚ) ^ (c j * f' j) = s ^ q := by
      have hterm : ∀ j : ι,
          (b j : ℚ) ^ (c j * f' j) =
            (b j : ℚ) ^ (c j * f j) * ((b j : ℚ) ^ (c j * m j)) ^ q := by
        intro j
        have hbj : (b j : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hb j)
        have hexp : c j * f' j = c j * f j + (c j * m j) * (q : ℤ) := by
          dsimp [f']
          ring
        have hmul_pow : (b j : ℚ) ^ ((c j * m j) * (q : ℤ)) =
            ((b j : ℚ) ^ (c j * m j)) ^ q := by
          rw [zpow_mul, zpow_natCast]
        rw [hexp, zpow_add₀ hbj, hmul_pow]
      calc
        ∏ j : ι, (b j : ℚ) ^ (c j * f' j) =
            ∏ j : ι, ((b j : ℚ) ^ (c j * f j) * ((b j : ℚ) ^ (c j * m j)) ^ q) :=
          Finset.prod_congr rfl fun j _ ↦ hterm j
        _ = (∏ j : ι, (b j : ℚ) ^ (c j * f j)) *
              ∏ j : ι, ((b j : ℚ) ^ (c j * m j)) ^ q := Finset.prod_mul_distrib
        _ = s ^ q := by rw [hr, Finset.prod_pow, ← mul_pow]
    let N : ℤ := ∏ j : ι, b j ^ (c j * f' j).toNat
    have hprod_N : ∏ j : ι, (b j : ℚ) ^ (c j * f' j) = (N : ℚ) := by
      dsimp [N]
      push_cast
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← zpow_natCast, Int.toNat_of_nonneg (hnonneg j)]
    have hs_eq : s ^ q = (N : ℚ) := hprod_s.symm.trans hprod_N
    have hs_den : s.den ^ q = 1 := by
      rw [← Rat.den_pow, hs_eq, Rat.den_intCast]
    have hs_one : s.den = 1 := (pow_eq_one_iff.mp hs_den).resolve_right hq.ne'
    refine ⟨f', hf'_sum, s.num, ?_⟩
    rw [Rat.intCast_num_of_den_eq_one hs_one]
    exact hprod_s

/-- For `0 < q` and a finite set `B : Finset ℤ` of nonzero integers, requiring an integer base
`d : ℤ` in `skalbaCondition` is equivalent to requiring a rational base `r : ℚ`. -/
theorem skalbaCondition_iff_exists_rat_pow {q : ℕ} {B : Finset ℤ}
    (hq : 0 < q) (hB : ∀ b ∈ B, b ≠ 0) :
    skalbaCondition q B ↔
      ∀ c : B → ℤ, ∃ f : B → ℤ,
        (∑ b : B, f b : ZMod q) ≠ 0 ∧
          ∃ r : ℚ, ∏ b : B, ((b : ℤ) : ℚ) ^ (c b * f b) = r ^ q :=
  skalbaSeqCondition_iff_exists_rat_pow hq fun ⟨b, hb⟩ ↦ hB b hb

/-! ### Sign and `q`-free reductions for integer power residues -/

/-- For odd `q`, `-b` is a `q`-th power residue modulo `p` if and only if `b` is. -/
theorem isPowResidueMod_neg_iff_of_odd {q : ℕ} {b : ℤ} {p : ℕ} (hq : Odd q) :
    IsPowResidueMod q (-b) p ↔ IsPowResidueMod q b p := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨-x, ?_⟩
    rw [hq.neg_pow, hx, Int.cast_neg, neg_neg]
  · rintro ⟨x, hx⟩
    refine ⟨-x, ?_⟩
    rw [hq.neg_pow, hx, Int.cast_neg]

/-- For odd `q`, `(b.natAbs : ℤ)` is a `q`-th power residue modulo `p` if and only if `b` is. -/
theorem isPowResidueMod_natAbs_iff_of_odd {q : ℕ} {b : ℤ} {p : ℕ} (hq : Odd q) :
    IsPowResidueMod q (b.natAbs : ℤ) p ↔ IsPowResidueMod q b p := by
  rw [isPowResidueMod_iff_exists_dvd, isPowResidueMod_iff_exists_dvd, Int.natCast_natAbs]
  exact (Int.exists_pow_sub_dvd_iff_abs hq).symm

/-- For odd `q` and `b : ℤ`, `Monoid.IsPower q b` holds if and only if
`Nat.powerFreePart q b.natAbs = 1`. -/
theorem isPower_iff_powerFreePart_natAbs_eq_one {q : ℕ} {b : ℤ}
    (hq_odd : Odd q) (hb : b ≠ 0) :
    Monoid.IsPower q b ↔ Nat.powerFreePart q b.natAbs = 1 := by
  have hpos : 1 ≤ Nat.powerFreePart q b.natAbs := Nat.powerFreePart_pos (Int.natAbs_ne_zero.mpr hb)
  have h1 : (1 : ℤ) < Int.powerFreePart q |b| ↔ 1 < Nat.powerFreePart q b.natAbs := by
    rw [← Int.natCast_natAbs, Int.powerFreePart_natCast]
    exact Int.ofNat_lt
  have hnot : (¬ ∃ y : ℤ, y ^ q = b) ↔ 1 < Nat.powerFreePart q b.natAbs :=
    (Int.one_lt_powerFreePart_abs_iff_not_exists_pow hq_odd (b := b)).symm.trans h1
  have hpow : Monoid.IsPower q b ↔ ∃ y : ℤ, y ^ q = b := by
    rw [Monoid.isPower_iff]
    exact exists_congr fun y ↦ eq_comm
  rw [← not_iff_not, hpow]
  refine hnot.trans ?_
  constructor <;> intro h <;> omega

/-- For odd `q`, `b ≠ 0`, and a prime `p` not dividing `b`, `(Nat.powerFreePart q b.natAbs : ℤ)`
is a `q`-th power residue modulo `p` if and only if `b` is. -/
theorem isPowResidueMod_powerFreePart_iff {q : ℕ} {b : ℤ} {p : ℕ}
    (hq_odd : Odd q) (hp : p.Prime) (hpb : ¬ (p : ℤ) ∣ b) :
    IsPowResidueMod q (Nat.powerFreePart q b.natAbs : ℤ) p ↔ IsPowResidueMod q b p := by
  rw [isPowResidueMod_iff_exists_dvd, isPowResidueMod_iff_exists_dvd]
  have heq : (Nat.powerFreePart q b.natAbs : ℤ) = Int.powerFreePart q |b| := by
    rw [← Int.natCast_natAbs b, Int.powerFreePart_natCast]
  rw [heq]
  exact (Int.exists_pow_sub_dvd_iff_powerFreePart_abs hq_odd hp hpb).symm

/-- Replacing each element `b ∈ B` of a finite set of nonzero integers by
`(Nat.powerFreePart q b.natAbs : ℤ)` preserves `ContainsPowModPrime` at every prime `p` not
dividing `∏ b ∈ B, b`, when `Odd q`. -/
theorem containsPowModPrime_image_powerFreePart_iff {q : ℕ} {B : Finset ℤ} {p : ℕ}
    (hq_odd : Odd q) (hp : p.Prime) (hpB : ¬ (p : ℤ) ∣ ∏ b ∈ B, b) :
    ContainsPowModPrime q (B.image fun b ↦ (Nat.powerFreePart q b.natAbs : ℤ)) p ↔
      ContainsPowModPrime q B p := by
  simp only [containsPowModPrime_iff, Finset.mem_image, exists_exists_and_eq_and]
  refine exists_congr fun b ↦ and_congr_right fun hb ↦ ?_
  exact isPowResidueMod_powerFreePart_iff hq_odd hp
    fun hpb ↦ hpB (dvd_trans hpb (Finset.dvd_prod_of_mem _ hb))

/-- Replacing each element `b ∈ B` of a finite set of nonzero integers by
`(Nat.powerFreePart q b.natAbs : ℤ)` preserves `ContainsPowModAlmostAllPrimes`, when `Odd q`. -/
theorem containsPowModAlmostAllPrimes_image_powerFreePart_iff {q : ℕ} {B : Finset ℤ}
    (hq_odd : Odd q) (hB : ∀ b ∈ B, b ≠ 0) :
    ContainsPowModAlmostAllPrimes q (B.image fun b ↦ (Nat.powerFreePart q b.natAbs : ℤ)) ↔
      ContainsPowModAlmostAllPrimes q B := by
  classical
  simp only [containsPowModAlmostAllPrimes_iff]
  let P := (∏ b ∈ B, b).natAbs
  have hP_ne : P ≠ 0 := Int.natAbs_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr hB)
  have hiff_outside : ∀ p : ℕ, p.Prime → p ∉ P.primeFactors →
      (ContainsPowModPrime q (B.image fun b ↦ (Nat.powerFreePart q b.natAbs : ℤ)) p ↔
        ContainsPowModPrime q B p) := by
    intro p hp hpP
    refine containsPowModPrime_image_powerFreePart_iff hq_odd hp ?_
    rw [Int.natCast_dvd]
    exact fun hdvd ↦ hpP (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hP_ne⟩)
  constructor
  · intro hfin
    refine (hfin.union (Finset.finite_toSet P.primeFactors)).subset ?_
    rintro p ⟨hp, hnot⟩
    by_cases hpP : p ∈ P.primeFactors
    · exact Or.inr hpP
    · exact Or.inl ⟨hp, fun h' ↦ hnot ((hiff_outside p hp hpP).mp h')⟩
  · intro hfin
    refine (hfin.union (Finset.finite_toSet P.primeFactors)).subset ?_
    rintro p ⟨hp, hnot⟩
    by_cases hpP : p ∈ P.primeFactors
    · exact Or.inr hpP
    · exact Or.inl ⟨hp, fun h' ↦ hnot ((hiff_outside p hp hpP).mpr h')⟩

/-- Concrete cube-free reduction `{24, -104, 54} ↦ {3, 13, 2}` for `q = 3`. -/
theorem powerFreePart_three_example :
    ({24, -104, 54} : Finset ℤ).image
      (fun b ↦ (Nat.powerFreePart 3 b.natAbs : ℤ)) = {3, 13, 2} := by
  have ⟨h24, h104, h54⟩ := Int.powerFreePart_three_benchmarks
  have h24' : (Nat.powerFreePart 3 24 : ℤ) = 3 := by
    rw [← Int.powerFreePart_natCast]; exact h24
  have h104' : (Nat.powerFreePart 3 104 : ℤ) = 13 := by
    rw [← Int.powerFreePart_natCast]; exact h104
  have h54' : (Nat.powerFreePart 3 54 : ℤ) = 2 := by
    rw [← Int.powerFreePart_natCast]; exact h54
  simp [h24', h104', h54']

/-- For `0 < q`, every prime exponent in `Nat.powerFreePart q b` is strictly less than `q`. -/
theorem factorization_powerFreePart_lt {q b : ℕ} (hq : 0 < q) (p : ℕ) :
    (Nat.powerFreePart q b).factorization p < q := by
  rcases eq_or_ne b 0 with rfl | hb
  · simpa using hq
  · rw [Nat.factorization_powerFreePart hb]
    exact Nat.mod_lt _ hq

/-- For a prime `p` and `1 < q`, `Nat.powerFreePart q p = p`. -/
theorem powerFreePart_eq_self_of_prime {q p : ℕ} (hp : p.Prime) (hq : 1 < q) :
    Nat.powerFreePart q p = p := by
  refine Nat.eq_of_factorization_eq (Nat.powerFreePart_ne_zero hp.ne_zero) hp.ne_zero fun r ↦ ?_
  rw [Nat.factorization_powerFreePart hp.ne_zero, hp.factorization, Finsupp.single_apply]
  split_ifs with hpr
  · exact Nat.mod_eq_of_lt hq
  · exact Nat.zero_mod q

/-- Every prime factor of `Nat.powerFreePart q b` is a prime factor of `b`. -/
theorem primeFactors_powerFreePart_subset {q b : ℕ} :
    (Nat.powerFreePart q b).primeFactors ⊆ b.primeFactors := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · intro p hp
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp ⊢
    rw [Nat.factorization_powerFreePart hb] at hp
    exact fun h0 ↦ hp (by simp [h0])

/-! ### Associated hyperplanes and scaled exponent matrix -/

/-- The finite set of prime numbers dividing `Nat.powerFreePart q b.natAbs` for some `b ∈ B`. -/
noncomputable def powFreePrimeFactors (q : ℕ) (B : Finset ℤ) : Finset ℕ :=
  B.biUnion fun b ↦ (Nat.powerFreePart q b.natAbs).primeFactors

/-- Explicit `Finset.biUnion` formula for `powFreePrimeFactors`. -/
theorem powFreePrimeFactors_def (q : ℕ) (B : Finset ℤ) :
    powFreePrimeFactors q B = B.biUnion fun b ↦ (Nat.powerFreePart q b.natAbs).primeFactors := by
  rfl

@[simp, grind =]
theorem mem_powFreePrimeFactors_iff {q : ℕ} {B : Finset ℤ} {p : ℕ} :
    p ∈ powFreePrimeFactors q B ↔ ∃ b ∈ B, p ∈ (Nat.powerFreePart q b.natAbs).primeFactors :=
  Finset.mem_biUnion

/-- Every member of `powFreePrimeFactors q B` is a prime number. -/
theorem prime_of_mem_powFreePrimeFactors {q : ℕ} {B : Finset ℤ} {p : ℕ}
    (hp : p ∈ powFreePrimeFactors q B) :
    p.Prime := by
  rcases mem_powFreePrimeFactors_iff.mp hp with ⟨_, _, hpb⟩
  exact Nat.prime_of_mem_primeFactors hpb

/-- The set of hyperplanes `{ZMod.coordHyperplane (fun i ↦ (ν i j : ZMod q)) | j : ι}` in
`Fin k → ZMod q` associated with `ν : Fin k → ι → ℕ`. -/
def associatedHyperplaneSet (q : ℕ) {k : ℕ} {ι : Type*} (ν : Fin k → ι → ℕ) :
    Set (Submodule (ZMod q) (Fin k → ZMod q)) :=
  Set.range fun j ↦ ZMod.coordHyperplane (fun i ↦ (ν i j : ZMod q))

/-- Explicit `Set.range` formula for `associatedHyperplaneSet`. -/
theorem associatedHyperplaneSet_def (q : ℕ) {k : ℕ} {ι : Type*} (ν : Fin k → ι → ℕ) :
    associatedHyperplaneSet q ν =
      Set.range fun j ↦ ZMod.coordHyperplane (fun i ↦ (ν i j : ZMod q)) := by
  rfl

@[simp, grind =]
theorem mem_associatedHyperplaneSet_iff {q : ℕ} {k : ℕ} {ι : Type*} {ν : Fin k → ι → ℕ}
    {H : Submodule (ZMod q) (Fin k → ZMod q)} :
    H ∈ associatedHyperplaneSet q ν ↔
      ∃ j : ι, ZMod.coordHyperplane (fun i ↦ (ν i j : ZMod q)) = H := by
  rfl

/-- The `(k × l)` scaled exponent matrix $M((c_j)_{j=1}^l)$ over `ZMod q` with `(i, j)`-entry
`(ν i j : ZMod q) * c j`. -/
def scaledExponentMatrix (q : ℕ) {k l : ℕ} (ν : Fin k → Fin l → ℕ) (c : Fin l → ZMod q) :
    Matrix (Fin k) (Fin l) (ZMod q) :=
  Matrix.of fun i j ↦ (ν i j : ZMod q) * c j

/-- Explicit `Matrix.of` formula for `scaledExponentMatrix`. -/
theorem scaledExponentMatrix_def (q : ℕ) {k l : ℕ} (ν : Fin k → Fin l → ℕ)
    (c : Fin l → ZMod q) :
    scaledExponentMatrix q ν c = Matrix.of fun i j ↦ (ν i j : ZMod q) * c j := by
  rfl

@[simp, grind =]
theorem scaledExponentMatrix_apply (q : ℕ) {k l : ℕ} (ν : Fin k → Fin l → ℕ)
    (c : Fin l → ZMod q) (i : Fin k) (j : Fin l) :
    scaledExponentMatrix q ν c i j = (ν i j : ZMod q) * c j := by
  rfl

/-- Matrix-vector product `(scaledExponentMatrix q ν c).mulVec f` evaluated at row `i`. -/
@[simp, grind =]
theorem mulVec_scaledExponentMatrix (q : ℕ) {k l : ℕ} (ν : Fin k → Fin l → ℕ)
    (c f : Fin l → ZMod q) (i : Fin k) :
    (scaledExponentMatrix q ν c).mulVec f i = ∑ j : Fin l, (ν i j : ZMod q) * c j * f j := by
  simp [Matrix.mulVec, dotProduct]

end Papers.arxiv_2305_01856
