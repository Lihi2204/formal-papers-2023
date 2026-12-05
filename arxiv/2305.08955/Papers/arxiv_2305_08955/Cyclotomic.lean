module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex J. Best, Christopher Birkbeck,
   Riccardo Brasca, Eric Rodriguez Boidi, "Fermat's Last Theorem for regular primes",
   arXiv:2305.08955 (v1), https://arxiv.org/abs/2305.08955v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Cyclotomic.Discriminant
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

/-!
# Cyclotomic Fields, Ring of Integers, Discriminants, and Fermat Factorization

This module formalizes the cyclotomic-field foundations and algebraic identities from Section 2
and the unit-coercion preamble of Section 3 of Best, Birkbeck, Brasca, and Rodriguez Boidi,
*Fermat's Last Theorem for regular primes* (`arXiv:2305.08955v1`):

1. **Cyclotomic factorization of Fermat's sum of powers**:
   - `pow_sub_pow_eq_prod_sub_zeta_pow_mul`: for any positive $n$ and primitive $n$-th root of
     unity $\zeta$ in an integral domain $R$, $x^n - y^n = \prod_{i=0}^{n-1} (x - \zeta^i y)$.
   - `pow_add_pow_eq_prod_add_zeta_pow_mul` and `pow_add_pow_eq_prod_add_mul_zeta_pow`: for any
     odd positive $n$ (in particular, any odd prime $p$) and primitive $n$-th root of unity
     $\zeta$ in an integral domain $R$,
     $x^n + y^n = \prod_{i=0}^{n-1} (x + \zeta^i y) = \prod_{i=0}^{n-1} (x + y \zeta^i)$.
2. **Characterization of $S$-cyclotomic extensions and `CyclotomicField`**:
   - `isCyclotomicExtension_pnat_iff`: characterization of `IsCyclotomicExtension` indexed by
     sets of positive natural numbers $\mathbb{N}_+$.
   - `cyclotomicField_isCyclotomicExtension`: `CyclotomicField n K` is an $\{n\}$-cyclotomic
     extension of $K$ when $n \neq 0$ in $K$.
   - `cyclotomicExtension_algEquiv`: any two $S$-cyclotomic extensions of a field $K$ are
     $K$-algebra isomorphic.
   - `numberField_of_isCyclotomicExtension`: any finite-$S$ cyclotomic extension of a number
     field $K$ is again a number field.
3. **Ring of integers and discriminant of prime-power cyclotomic extensions**:
   - `isIntegralClosure_adjoin_singleton_prime_pow` and
     `cyclotomicRing_isIntegralClosure_prime_pow`: $\mathcal{O}_{\mathbb{Q}(\zeta_{p^k})} =
     \mathbb{Z}[\zeta_{p^k}]$.
   - `discr_prime_pow` and `discr_prime_pow_nat`: the prime-power cyclotomic discriminant
     formula $\mathrm{discr}_K(1, \zeta, \ldots, \zeta^{\varphi(p^k)-1}) =
     (-1)^{\varphi(p^k)/2} p^{p^{k-1}((p-1)k - 1)}$.
   - `discr_odd_prime`: the specialized discriminant formula $(-1)^{(p-1)/2} p^{p-2}$ for an
     odd prime $p$.
4. **Characteristic-zero $\mathbb{Q}$-algebra coherence and fraction-field unit inversion**:
   - `ratAlgebra_cyclotomicField_eq`: definitional agreement between the lifted $\mathbb{Q}$-algebra
     instance on `CyclotomicField n ℚ` and the characteristic-zero $\mathbb{Q}$-algebra instance.
   - `coe_coe_inv`: for a unit $u \in R^\times$ in an integral domain $R$ with fraction field $K$,
     $((u : R) : K)^{-1} = ((u^{-1} : R^\times) : R)$.

## Main declarations

- `Papers.arxiv_2305_08955.pow_sub_pow_eq_prod_sub_zeta_pow_mul`
- `Papers.arxiv_2305_08955.pow_add_pow_eq_prod_add_zeta_pow_mul`
- `Papers.arxiv_2305_08955.pow_add_pow_eq_prod_add_mul_zeta_pow`
- `Papers.arxiv_2305_08955.isCyclotomicExtension_pnat_iff`
- `Papers.arxiv_2305_08955.cyclotomicField_isCyclotomicExtension`
- `Papers.arxiv_2305_08955.cyclotomicExtension_algEquiv`
- `Papers.arxiv_2305_08955.numberField_of_isCyclotomicExtension`
- `Papers.arxiv_2305_08955.isIntegralClosure_adjoin_singleton_prime_pow`
- `Papers.arxiv_2305_08955.cyclotomicRing_isIntegralClosure_prime_pow`
- `Papers.arxiv_2305_08955.discr_prime_pow`
- `Papers.arxiv_2305_08955.discr_prime_pow_nat`
- `Papers.arxiv_2305_08955.discr_odd_prime`
- `Papers.arxiv_2305_08955.ratAlgebra_cyclotomicField_eq`
- `Papers.arxiv_2305_08955.coe_coe_inv`

## Source correspondence

Citing `main.tex` (`arXiv:2305.08955v1`):

- Section 2, display equation (lines 131–133):
  `pow_sub_pow_eq_prod_sub_zeta_pow_mul`, `pow_add_pow_eq_prod_add_zeta_pow_mul`,
  `pow_add_pow_eq_prod_add_mul_zeta_pow`.
- Section 2, `is_cyclotomic_extension` listing (lines 137–144):
  `isCyclotomicExtension_pnat_iff`.
- Section 2, `cyclotomic_field` listing and properties (lines 148–157):
  `cyclotomicField_isCyclotomicExtension`, `cyclotomicExtension_algEquiv`,
  `numberField_of_isCyclotomicExtension`.
- Section 2, ring of integers of $\mathbb{Q}(\zeta_{p^k})$ (line 158):
  `isIntegralClosure_adjoin_singleton_prime_pow`,
  `cyclotomicRing_isIntegralClosure_prime_pow`.
- Section 2, `discr_prime_pow` listing and prime-power discriminant formulas (lines 159–170):
  `discr_prime_pow`, `discr_prime_pow_nat`, `discr_odd_prime`.
- Section 3, characteristic-zero $\mathbb{Q}$-algebra diamond discussion (lines 173–179):
  `ratAlgebra_cyclotomicField_eq`.
- Section 3, Listing 4 (`coe_coe_inv`, lines 182–186):
  `coe_coe_inv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_08955

open Algebra Polynomial Finset

/-! ### 1. Cyclotomic Factorization of Fermat's Sum of Powers -/

/-- In any integral domain $R$ containing a primitive $n$-th root of unity $\zeta$ ($n > 0$),
the difference of $n$-th powers factors linearly as
$x^n - y^n = \prod_{i=0}^{n-1} (x - \zeta^i y)$. -/
theorem pow_sub_pow_eq_prod_sub_zeta_pow_mul {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} (hn : 0 < n) {ζ : R} (hζ : IsPrimitiveRoot ζ n) (x y : R) :
    x ^ n - y ^ n = ∏ i ∈ Finset.range n, (x - ζ ^ i * y) := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  rw [hζ.pow_sub_pow_eq_prod_sub_mul x y hn]
  symm
  refine Finset.prod_bij (fun i _ ↦ ζ ^ i) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro i _
    rw [Polynomial.mem_nthRootsFinset hn 1, ← pow_mul, mul_comm i n, pow_mul, hζ.pow_eq_one,
      one_pow]
  · intro i hi j hj hij
    exact hζ.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
  · intro z hz
    rw [Polynomial.mem_nthRootsFinset hn 1] at hz
    obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
    exact ⟨i, Finset.mem_range.mpr hi, rfl⟩

/-- In any integral domain $R$ containing a primitive $n$-th root of unity $\zeta$ for an odd
positive integer $n$, Fermat's sum of $n$-th powers factors linearly as
$x^n + y^n = \prod_{i=0}^{n-1} (x + \zeta^i y)$. -/
theorem pow_add_pow_eq_prod_add_zeta_pow_mul {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} (hn : Odd n) {ζ : R} (hζ : IsPrimitiveRoot ζ n) (x y : R) :
    x ^ n + y ^ n = ∏ i ∈ Finset.range n, (x + ζ ^ i * y) := by
  have hpos : 0 < n := Odd.pos hn
  have hsub := pow_sub_pow_eq_prod_sub_zeta_pow_mul hpos hζ x (-y)
  rw [hn.neg_pow, sub_neg_eq_add] at hsub
  rw [hsub]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  ring

/-- Right-multiplied variant of the cyclotomic Fermat factorization: for an odd positive integer
$n$ and a primitive $n$-th root of unity $\zeta$ in an integral domain $R$,
$x^n + y^n = (x + y)(x + y\zeta)\cdots(x + y\zeta^{n-1}) = \prod_{i=0}^{n-1} (x + y \zeta^i)$. -/
theorem pow_add_pow_eq_prod_add_mul_zeta_pow {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} (hn : Odd n) {ζ : R} (hζ : IsPrimitiveRoot ζ n) (x y : R) :
    x ^ n + y ^ n = ∏ i ∈ Finset.range n, (x + y * ζ ^ i) := by
  rw [pow_add_pow_eq_prod_add_zeta_pow_mul hn hζ x y]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  ring

/-! ### 2. Characterization of $S$-Cyclotomic Extensions and `CyclotomicField` -/

/-- Characterization of `IsCyclotomicExtension` for a set $S \subseteq \mathbb{N}_+$ of positive
natural numbers: an $A$-algebra $B$ is an $S$-cyclotomic extension if and only if for every
$n \in S$ there exists a primitive $n$-th root of unity in $B$, and $B$ is generated over $A$ by
the $n$-th roots of unity for $n \in S$. -/
theorem isCyclotomicExtension_pnat_iff (S : Set ℕ+) (A B : Type*)
    [CommRing A] [CommRing B] [Algebra A B] :
    IsCyclotomicExtension ((fun n : ℕ+ ↦ (n : ℕ)) '' S) A B ↔
      (∀ {n : ℕ+}, n ∈ S → ∃ r : B, IsPrimitiveRoot r (n : ℕ)) ∧
        ∀ x : B, x ∈ adjoin A {b : B | ∃ n : ℕ+, n ∈ S ∧ b ^ (n : ℕ) = 1} := by
  have hset : {b : B | ∃ a : ℕ, a ∈ (fun n : ℕ+ ↦ (n : ℕ)) '' S ∧ a ≠ 0 ∧ b ^ a = 1} =
      {b : B | ∃ n : ℕ+, n ∈ S ∧ b ^ (n : ℕ) = 1} := by
    ext b
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨n, hn, rfl⟩, _, hpow⟩
      exact ⟨n, hn, hpow⟩
    · rintro ⟨n, hn, hpow⟩
      exact ⟨(n : ℕ), ⟨n, hn, rfl⟩, n.ne_zero, hpow⟩
  rw [isCyclotomicExtension_iff, hset]
  constructor
  · rintro ⟨hprim, hadj⟩
    exact ⟨fun {n} hn ↦ hprim ⟨n, hn, rfl⟩ n.ne_zero, hadj⟩
  · rintro ⟨hprim, hadj⟩
    refine ⟨?_, hadj⟩
    rintro a ⟨n, hn, rfl⟩ _
    exact hprim hn

/-- For a positive integer $n$ that is nonzero in a field $K$, `CyclotomicField n K` (defined as
the splitting field over $K$ of the $n$-th cyclotomic polynomial) is an $\{n\}$-cyclotomic
extension of $K$. -/
theorem cyclotomicField_isCyclotomicExtension (n : ℕ) [NeZero n] (K : Type*) [Field K]
    [NeZero (n : K)] :
    IsCyclotomicExtension {n} K (CyclotomicField n K) :=
  CyclotomicField.isCyclotomicExtension n K

/-- Any two $S$-cyclotomic extensions $L$ and $L'$ of a field $K$ are $K$-algebra isomorphic. -/
noncomputable abbrev cyclotomicExtension_algEquiv (S : Set ℕ) (K L L' : Type*)
    [Field K] [Field L] [Algebra K L] [IsCyclotomicExtension S K L]
    [Field L'] [Algebra K L'] [IsCyclotomicExtension S K L'] :
    L ≃ₐ[K] L' :=
  IsCyclotomicExtension.algEquiv S K L L'

/-- If $S \subseteq \mathbb{N}$ is finite and $K$ is a number field, then any $S$-cyclotomic
extension $L$ of $K$ is again a number field. -/
theorem numberField_of_isCyclotomicExtension (S : Set ℕ) [Finite S] (K L : Type*)
    [Field K] [NumberField K] [Field L] [Algebra K L]
    [IsCyclotomicExtension S K L] :
    NumberField L :=
  IsCyclotomicExtension.numberField S K L

/-! ### 3. Ring of Integers and Discriminant of Prime-Power Cyclotomic Fields -/

/-- If $K$ is a $p^k$-th cyclotomic extension of $\mathbb{Q}$ and $\zeta \in K$ is a primitive
$p^k$-th root of unity, then $\mathbb{Z}[\zeta] = \mathrm{adjoin}\ \mathbb{Z}\ \{\zeta\}$ is the
integral closure of $\mathbb{Z}$ in $K$. -/
theorem isIntegralClosure_adjoin_singleton_prime_pow {p k : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] [CharZero K] [IsCyclotomicExtension {p ^ k} ℚ K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ k)) :
    IsIntegralClosure (adjoin ℤ ({ζ} : Set K)) ℤ K :=
  IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton_of_prime_pow hζ

/-- The integral closure of $\mathbb{Z}$ inside $\mathrm{CyclotomicField}\ (p^k)\ \mathbb{Q}$ is
$\mathrm{CyclotomicRing}\ (p^k)\ \mathbb{Z}\ \mathbb{Q} = \mathbb{Z}[\zeta_{p^k}]$. -/
theorem cyclotomicRing_isIntegralClosure_prime_pow {p k : ℕ} [Fact p.Prime] :
    IsIntegralClosure (CyclotomicRing (p ^ k) ℤ ℚ) ℤ (CyclotomicField (p ^ k) ℚ) :=
  IsCyclotomicExtension.Rat.cyclotomicRing_isIntegralClosure_of_prime_pow

/-- Discriminant of the power basis of a prime-power cyclotomic extension $L / K$ generated by a
primitive $p^k$-th root of unity $\zeta$ (for $p \in \mathbb{N}_+$ prime and $k \in \mathbb{N}$),
using the natural-number division and truncated-subtraction conventions $1 / 2 = 0$ and
$0 - 1 = 0$ so that the formula applies uniformly to all $p$ and $k$. -/
theorem discr_prime_pow {p : ℕ+} {k : ℕ} {K L : Type*} {ζ : L} [Field K] [Field L]
    [Algebra K L] [IsCyclotomicExtension {((p ^ k : ℕ+) : ℕ)} K L] [Fact (p : ℕ).Prime]
    (hζ : IsPrimitiveRoot ζ ↑(p ^ k))
    (hirr : Irreducible (cyclotomic (↑(p ^ k) : ℕ) K)) :
    discr K (hζ.powerBasis K).basis =
      (-1) ^ (((p ^ k : ℕ+) : ℕ).totient / 2) *
        (p : K) ^ ((p : ℕ) ^ (k - 1) * (((p : ℕ) - 1) * k - 1)) := by
  have hcycl : IsCyclotomicExtension {(p : ℕ) ^ k} K L := by
    simpa only [PNat.pow_coe] using (inferInstance : IsCyclotomicExtension {((p ^ k : ℕ+) : ℕ)} K L)
  have hζ' : IsPrimitiveRoot ζ ((p : ℕ) ^ k) := by
    simpa only [PNat.pow_coe] using hζ
  have hirr' : Irreducible (cyclotomic ((p : ℕ) ^ k) K) := by
    simpa only [PNat.pow_coe] using hirr
  convert IsCyclotomicExtension.discr_prime_pow hζ' hirr' <;> exact PNat.pow_coe p k

/-- Natural-number binder version of the prime-power cyclotomic discriminant formula: for a prime
$p \in \mathbb{N}$ and $k \in \mathbb{N}$, the discriminant of the power basis generated by a
primitive $p^k$-th root of unity $\zeta$ over $K$ is
$(-1)^{\varphi(p^k)/2} p^{p^{k-1}((p-1)k - 1)}$. -/
theorem discr_prime_pow_nat {p k : ℕ} {K L : Type*} {ζ : L} [Field K] [Field L]
    [Algebra K L] [IsCyclotomicExtension {p ^ k} K L] [Fact p.Prime]
    (hζ : IsPrimitiveRoot ζ (p ^ k))
    (hirr : Irreducible (cyclotomic (p ^ k) K)) :
    discr K (hζ.powerBasis K).basis =
      (-1) ^ ((p ^ k).totient / 2) * (p : K) ^ (p ^ (k - 1) * ((p - 1) * k - 1)) :=
  IsCyclotomicExtension.discr_prime_pow hζ hirr

/-- For an odd prime $p$ and an irreducible $p$-th cyclotomic polynomial over $K$, the discriminant
of the power basis of a $\{p\}$-cyclotomic extension $L / K$ generated by a primitive $p$-th root
of unity $\zeta$ is $(-1)^{(p-1)/2} p^{p-2}$. -/
theorem discr_odd_prime {p : ℕ} {K L : Type*} {ζ : L} [Field K] [Field L]
    [Algebra K L] [IsCyclotomicExtension {p} K L] [Fact p.Prime]
    (hζ : IsPrimitiveRoot ζ p) (hirr : Irreducible (cyclotomic p K)) (hodd : p ≠ 2) :
    discr K (hζ.powerBasis K).basis = (-1) ^ ((p - 1) / 2) * (p : K) ^ (p - 2) :=
  IsCyclotomicExtension.discr_odd_prime hζ hirr hodd

/-! ### 4. Characteristic-Zero $\mathbb{Q}$-Algebra Coherence and Fraction-Field Unit Inversion -/

/-- The `Algebra ℚ (CyclotomicField n ℚ)` instance lifted from the base field $K = \mathbb{Q}$ of
the splitting field coincides definitionally with `DivisionRing.toRatAlgebra` coming from the
characteristic-zero field structure on `CyclotomicField n ℚ`, resolving the characteristic-zero
$\mathbb{Q}$-algebra diamond. -/
theorem ratAlgebra_cyclotomicField_eq (n : ℕ) :
    (CyclotomicField.algebra n ℚ : Algebra ℚ (CyclotomicField n ℚ)) =
      DivisionRing.toRatAlgebra :=
  rfl

/-- For an integral domain $R$, an $R$-algebra $K$ that is a field (in particular, the field of
fractions of $R$), and a unit $u \in R^\times$, the inverse in $K$ of the coerced element
$((u : R) : K)$ equals the coercion to $K$ of $((u^{-1} : R^\times) : R)$. -/
theorem coe_coe_inv {R K : Type*} [CommRing R] [Field K] [Algebra R K] (u : Rˣ) :
    (algebraMap R K (u : R))⁻¹ = algebraMap R K ((u⁻¹ : Rˣ) : R) :=
  (map_units_inv (algebraMap R K) u).symm

end Papers.arxiv_2305_08955
