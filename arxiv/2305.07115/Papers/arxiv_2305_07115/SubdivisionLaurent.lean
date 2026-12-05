module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rabia Hameed, Sidra Nosheen, "Relationship
   between the 2n-points binary and (3n-1)-points quaternary approximating subdivision schemes",
   arXiv:2305.07115 (v1), https://arxiv.org/abs/2305.07115. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.Polynomial.Laurent
public import Papers.arxiv_2305_07115.SubdivisionEven
public import Papers.arxiv_2305_07115.SubdivisionOdd

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Laurent Polynomial Calculus for Binary and Quaternary Subdivision Symbols

This module formalizes the Laurent polynomial symbol `binaryLaurent` of the dual `2n`-point
binary approximating subdivision scheme, the squaring endomorphism `laurentCompSq`, the induced
quaternary Laurent symbol `quaternaryLaurent`, exact residue-class coefficient identities matching
`evenQuaternaryCoeffA`/`evenQuaternaryCoeffB` and `oddQuaternaryCoeffA`/`oddQuaternaryCoeffB`,
finite-sum symbol expansions, and the smoothing-factor transfer identity.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) over arbitrary semirings/commutative semirings `R` (and arbitrary fields `𝕜` for the
normalized smoothing-factor transfer identity).

## Main declarations

- `binaryLaurent`, `coeff_binaryLaurent_two_mul_sub_one`, `coeff_binaryLaurent_two_mul`,
  `coeff_binaryLaurent_symm`: binary Laurent symbol and its universal palindrome symmetry.
- `laurentCompSq`, `coeff_laurentCompSq`: the `c ↦ c²` ring endomorphism on Laurent polynomials.
- `quaternaryLaurent`, `coeff_quaternaryLaurent_symm`, `quaternaryEvenLaurent_coeff`,
  `quaternaryOddLaurent_coeff`, `quaternaryEvenLaurent_eq_sum`, `quaternaryOddLaurent_eq_sum`:
  quaternary Laurent symbol, coefficient matching, and finite-sum expansions.
- `one_add_T_mul_compSq`, `laurentCompSq_one_add_T_div_two`, `one_add_T_div_two_mul_compSq`,
  `quaternaryLaurent_factor_transfer`: smoothing-factor multiplication and factorization transfer.

## Source correspondence

Formalizes the Laurent symbol composition calculus of Section 4 (`\mu_{2n}`, `U_{3n-1}`) of
Rabia Hameed and Sidra Nosheen, arXiv:2305.07115 (v1):

- Section 4, Laurent symbols (`\mu_{2n}`, `U_{3n-1}`): `binaryLaurent`, `laurentCompSq`,
  `quaternaryLaurent`, `quaternaryEvenLaurent_coeff`, `quaternaryOddLaurent_coeff`,
  `quaternaryEvenLaurent_eq_sum`, `quaternaryOddLaurent_eq_sum`,
  `quaternaryLaurent_factor_transfer`.

## Formalization Notes

None in the statements formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2305_07115

/-! ### Private Combinatorial Helpers -/

section PrivateHelpers

private lemma sum_Icc_invol_laurent {M : Type*} [AddCommMonoid M] (a b c : ℤ) (h : a + b = c)
    (f : ℤ → M) :
    ∑ x ∈ Finset.Icc a b, f x = ∑ x ∈ Finset.Icc a b, f (c - x) :=
  Finset.sum_nbij' (fun x ↦ c - x) (fun x ↦ c - x)
    (fun x hx ↦ by simp only [Finset.mem_Icc] at hx ⊢; omega)
    (fun x hx ↦ by simp only [Finset.mem_Icc] at hx ⊢; omega)
    (fun x _ ↦ by omega) (fun x _ ↦ by omega)
    (fun x _ ↦ by congr 1; omega)

private lemma sum_Icc_even_odd_even_laurent {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℤ → M) :
    ∑ μ ∈ Finset.Icc (-(2 * (m : ℤ)) + 1) (2 * m), f μ =
      (∑ lam ∈ Finset.Icc (-(m : ℤ) + 1) m, f (2 * lam - 1)) +
      (∑ lam ∈ Finset.Icc (-(m : ℤ) + 1) m, f (2 * lam)) := by
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.Icc (-(2 * (m : ℤ)) + 1) (2 * m))
    (p := fun μ : ℤ ↦ μ % 2 ≠ 0)]
  congr 1
  · symm
    exact Finset.sum_nbij' (fun lam ↦ 2 * lam - 1) (fun μ ↦ (μ + 1) / 2)
      (fun lam hlam ↦ by simp only [Finset.mem_filter, Finset.mem_Icc] at hlam ⊢; omega)
      (fun μ hμ ↦ by simp only [Finset.mem_filter, Finset.mem_Icc] at hμ ⊢; omega)
      (fun lam _ ↦ by omega)
      (fun μ hμ ↦ by simp only [Finset.mem_filter] at hμ; omega)
      (fun _ _ ↦ rfl)
  · symm
    exact Finset.sum_nbij' (fun lam ↦ 2 * lam) (fun μ ↦ μ / 2)
      (fun lam hlam ↦ by simp only [Finset.mem_filter, Finset.mem_Icc, not_not] at hlam ⊢; omega)
      (fun μ hμ ↦ by simp only [Finset.mem_filter, Finset.mem_Icc, not_not] at hμ ⊢; omega)
      (fun lam _ ↦ by omega)
      (fun μ hμ ↦ by simp only [Finset.mem_filter, not_not] at hμ; omega)
      (fun _ _ ↦ rfl)

private lemma sum_Icc_even_odd_odd_laurent {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℤ → M) :
    ∑ μ ∈ Finset.Icc (-(2 * (m : ℤ))) (2 * m + 1), f μ =
      (∑ lam ∈ Finset.Icc (-(m : ℤ)) m, f (2 * lam)) +
      (∑ lam ∈ Finset.Icc (-(m : ℤ)) m, f (2 * lam + 1)) := by
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.Icc (-(2 * (m : ℤ))) (2 * m + 1))
    (p := fun μ : ℤ ↦ μ % 2 = 0)]
  congr 1
  · symm
    exact Finset.sum_nbij' (fun lam ↦ 2 * lam) (fun μ ↦ μ / 2)
      (fun lam hlam ↦ by simp only [Finset.mem_filter, Finset.mem_Icc] at hlam ⊢; omega)
      (fun μ hμ ↦ by simp only [Finset.mem_filter, Finset.mem_Icc] at hμ ⊢; omega)
      (fun lam _ ↦ by omega)
      (fun μ hμ ↦ by simp only [Finset.mem_filter] at hμ; omega)
      (fun _ _ ↦ rfl)
  · symm
    exact Finset.sum_nbij' (fun lam ↦ 2 * lam + 1) (fun μ ↦ (μ - 1) / 2)
      (fun lam hlam ↦ by simp only [Finset.mem_filter, Finset.mem_Icc] at hlam ⊢; omega)
      (fun μ hμ ↦ by simp only [Finset.mem_filter, Finset.mem_Icc] at hμ ⊢; omega)
      (fun lam _ ↦ by omega)
      (fun μ hμ ↦ by simp only [Finset.mem_filter] at hμ; omega)
      (fun _ _ ↦ rfl)

private lemma finsupp_sum_apply_int {R : Type*} [AddCommMonoid R] (S : Finset ℤ)
    (F : ℤ → ℤ →₀ R) (d : ℤ) : (∑ i ∈ S, F i) d = ∑ i ∈ S, F i d := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finsupp.add_apply, Finset.sum_cons, ih]

end PrivateHelpers

/-! ### Laurent Polynomials & Symbolic Composition -/

noncomputable section LaurentCalculus

/-- The Laurent polynomial symbol of the dual `2n`-point binary approximating subdivision scheme
with mask `β`. -/
def binaryLaurent {R : Type*} [Semiring R] (n : ℕ) (β : ℤ → R) : LaurentPolynomial R :=
  ∑ lam ∈ Finset.Icc (-(n : ℤ) + 1) n,
    (LaurentPolynomial.C (β (2 * lam)) * LaurentPolynomial.T (2 * lam - 1) +
     LaurentPolynomial.C (β (2 - 2 * lam)) * LaurentPolynomial.T (2 * lam))

/-- Applied defining equation for `binaryLaurent`. -/
theorem binaryLaurent_def {R : Type*} [Semiring R] (n : ℕ) (β : ℤ → R) :
    binaryLaurent n β =
      ∑ lam ∈ Finset.Icc (-(n : ℤ) + 1) n,
        (LaurentPolynomial.C (β (2 * lam)) * LaurentPolynomial.T (2 * lam - 1) +
         LaurentPolynomial.C (β (2 - 2 * lam)) * LaurentPolynomial.T (2 * lam)) := rfl

/-- Odd-degree coefficient of `binaryLaurent n β`. -/
theorem coeff_binaryLaurent_two_mul_sub_one {R : Type*} [Semiring R]
    (n : ℕ) (β : ℤ → R) (k : ℤ) :
    (binaryLaurent n β).coeff (2 * k - 1) =
      if -(n : ℤ) + 1 ≤ k ∧ k ≤ n then β (2 * k) else 0 := by
  unfold binaryLaurent
  rw [AddMonoidAlgebra.coeff_sum, finsupp_sum_apply_int]
  have hterm : ∀ lam : ℤ,
      (LaurentPolynomial.C (β (2 * lam)) * LaurentPolynomial.T (2 * lam - 1) +
        LaurentPolynomial.C (β (2 - 2 * lam)) * LaurentPolynomial.T (2 * lam)).coeff
        (2 * k - 1) = if lam = k then β (2 * lam) else 0 := fun lam ↦ by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, LaurentPolynomial.coeff_C_mul,
      LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply, LaurentPolynomial.T_apply]
    have hne : ¬(2 * lam = 2 * k - 1) := by omega
    have heq : (2 * lam - 1 = 2 * k - 1) ↔ (lam = k) := by omega
    simp [hne, heq]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_Icc]

/-- Even-degree coefficient of `binaryLaurent n β`. -/
theorem coeff_binaryLaurent_two_mul {R : Type*} [Semiring R]
    (n : ℕ) (β : ℤ → R) (k : ℤ) :
    (binaryLaurent n β).coeff (2 * k) =
      if -(n : ℤ) + 1 ≤ k ∧ k ≤ n then β (2 - 2 * k) else 0 := by
  unfold binaryLaurent
  rw [AddMonoidAlgebra.coeff_sum, finsupp_sum_apply_int]
  have hterm : ∀ lam : ℤ,
      (LaurentPolynomial.C (β (2 * lam)) * LaurentPolynomial.T (2 * lam - 1) +
        LaurentPolynomial.C (β (2 - 2 * lam)) * LaurentPolynomial.T (2 * lam)).coeff
        (2 * k) = if lam = k then β (2 - 2 * lam) else 0 := fun lam ↦ by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, LaurentPolynomial.coeff_C_mul,
      LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply, LaurentPolynomial.T_apply]
    have hne : ¬(2 * lam - 1 = 2 * k) := by omega
    have heq : (2 * lam = 2 * k) ↔ (lam = k) := by omega
    simp [hne, heq]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_Icc]

/-- Universal palindrome symmetry of `binaryLaurent n β` around exponent `1/2`:
its coefficient at `1 - d` equals its coefficient at `d`. -/
theorem coeff_binaryLaurent_symm {R : Type*} [Semiring R] (n : ℕ) (β : ℤ → R) (d : ℤ) :
    (binaryLaurent n β).coeff (1 - d) = (binaryLaurent n β).coeff d := by
  rcases Int.even_or_odd' d with ⟨k, rfl | rfl⟩
  · rw [show 1 - 2 * k = 2 * (1 - k) - 1 by ring, coeff_binaryLaurent_two_mul_sub_one,
      coeff_binaryLaurent_two_mul]
    have hcond : (-(n : ℤ) + 1 ≤ 1 - k ∧ 1 - k ≤ n) ↔ (-(n : ℤ) + 1 ≤ k ∧ k ≤ n) := by omega
    by_cases hk : -(n : ℤ) + 1 ≤ k ∧ k ≤ n
    · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn (hcond.mpr hk)).elim),
        ite_eq_left_iff.mpr (fun hn ↦ (hn hk).elim)]; congr 1; ring
    · rw [ite_eq_right_iff.mpr (fun hp ↦ (hk (hcond.mp hp)).elim),
        ite_eq_right_iff.mpr (fun hp ↦ (hk hp).elim)]
  · rw [show 1 - (2 * k + 1) = 2 * (-k) by ring, show 2 * k + 1 = 2 * (k + 1) - 1 by ring,
      coeff_binaryLaurent_two_mul, coeff_binaryLaurent_two_mul_sub_one]
    have hcond : (-(n : ℤ) + 1 ≤ -k ∧ -k ≤ n) ↔ (-(n : ℤ) + 1 ≤ k + 1 ∧ k + 1 ≤ n) := by omega
    by_cases hk : -(n : ℤ) + 1 ≤ k + 1 ∧ k + 1 ≤ n
    · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn (hcond.mpr hk)).elim),
        ite_eq_left_iff.mpr (fun hn ↦ (hn hk).elim)]; congr 1; ring
    · rw [ite_eq_right_iff.mpr (fun hp ↦ (hk (hcond.mp hp)).elim),
        ite_eq_right_iff.mpr (fun hp ↦ (hk hp).elim)]

/-- The ring endomorphism of `LaurentPolynomial R` induced by `c ↦ c²`, fixing scalars `C r`
and sending `T k ↦ T (2 * k)`. -/
def laurentCompSq {R : Type*} [Semiring R] :
    LaurentPolynomial R →+* LaurentPolynomial R :=
  AddMonoidAlgebra.mapDomainRingHom R
    { toFun := fun k : ℤ ↦ 2 * k
      map_zero' := mul_zero 2
      map_add' := fun a b ↦ mul_add 2 a b }

/-- `laurentCompSq` fixes constant Laurent polynomials `C r`. -/
@[simp]
theorem laurentCompSq_C {R : Type*} [Semiring R] (r : R) :
    laurentCompSq (LaurentPolynomial.C r) = LaurentPolynomial.C r := by
  rw [← LaurentPolynomial.single_eq_C]
  change AddMonoidAlgebra.mapDomain (fun k : ℤ ↦ 2 * k) (AddMonoidAlgebra.single 0 r) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  simp

/-- `laurentCompSq` doubles the exponent of each Laurent monomial `T k`. -/
@[simp]
theorem laurentCompSq_T {R : Type*} [Semiring R] (k : ℤ) :
    laurentCompSq (LaurentPolynomial.T k : LaurentPolynomial R) = LaurentPolynomial.T (2 * k) := by
  have h1 : (LaurentPolynomial.T k : LaurentPolynomial R) = AddMonoidAlgebra.single k 1 := by
    rw [LaurentPolynomial.single_eq_C_mul_T, map_one, one_mul]
  have h2 : (LaurentPolynomial.T (2 * k) : LaurentPolynomial R) =
      AddMonoidAlgebra.single (2 * k) 1 := by
    rw [LaurentPolynomial.single_eq_C_mul_T, map_one, one_mul]
  rw [h1, h2]
  change AddMonoidAlgebra.mapDomain (fun m : ℤ ↦ 2 * m) (AddMonoidAlgebra.single k 1) = _
  rw [AddMonoidAlgebra.mapDomain_single]

/-- General coefficient formula for `laurentCompSq f`: even exponents `2k` receive `f.coeff k`
and odd exponents vanish. -/
theorem coeff_laurentCompSq {R : Type*} [Semiring R] (f : LaurentPolynomial R) (d : ℤ) :
    (laurentCompSq f).coeff d = if d % 2 = 0 then f.coeff (d / 2) else 0 := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, Finsupp.add_apply, hp, hq]
    split_ifs <;> simp
  | C_mul_T k a =>
    rw [map_mul, laurentCompSq_C, laurentCompSq_T,
      LaurentPolynomial.coeff_C_mul, LaurentPolynomial.coeff_C_mul,
      LaurentPolynomial.T_apply, LaurentPolynomial.T_apply]
    have hcond : (2 * k = d) ↔ (d % 2 = 0 ∧ k = d / 2) := by omega
    by_cases h : 2 * k = d
    · have ⟨h1, h2⟩ := hcond.mp h
      rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim),
        ite_eq_left_iff.mpr (fun hn ↦ (hn h1).elim),
        ite_eq_left_iff.mpr (fun hn ↦ (hn h2).elim)]
    · rw [ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim)]
      by_cases h1 : d % 2 = 0
      · have h2 : k ≠ d / 2 := fun heq ↦ h (hcond.mpr ⟨h1, heq⟩)
        rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h1).elim),
          ite_eq_right_iff.mpr (fun hp ↦ (h2 hp).elim)]
      · rw [ite_eq_right_iff.mpr (fun hp ↦ (h1 hp).elim), mul_zero]

/-- Even-degree coefficient of `laurentCompSq f`. -/
@[simp]
theorem coeff_laurentCompSq_two_mul {R : Type*} [Semiring R]
    (f : LaurentPolynomial R) (k : ℤ) :
    (laurentCompSq f).coeff (2 * k) = f.coeff k := by
  rw [coeff_laurentCompSq, ite_eq_left_iff.mpr (fun hn ↦ by omega),
    show (2 * k) / 2 = k by omega]

/-- Odd-degree (`2k + 1`) coefficient of `laurentCompSq f` is zero. -/
@[simp]
theorem coeff_laurentCompSq_two_mul_add_one {R : Type*} [Semiring R]
    (f : LaurentPolynomial R) (k : ℤ) :
    (laurentCompSq f).coeff (2 * k + 1) = 0 := by
  rw [coeff_laurentCompSq, ite_eq_right_iff.mpr (fun hp ↦ by omega)]

/-- Odd-degree (`2k - 1`) coefficient of `laurentCompSq f` is zero. -/
@[simp]
theorem coeff_laurentCompSq_two_mul_sub_one {R : Type*} [Semiring R]
    (f : LaurentPolynomial R) (k : ℤ) :
    (laurentCompSq f).coeff (2 * k - 1) = 0 := by
  rw [coeff_laurentCompSq, ite_eq_right_iff.mpr (fun hp ↦ by omega)]

/-- The Laurent polynomial symbol of the `(3n - 1)`-point relaxed quaternary approximating
subdivision scheme associated with a `2n`-point binary mask `β`. -/
def quaternaryLaurent {R : Type*} [Semiring R] (n : ℕ) (β : ℤ → R) : LaurentPolynomial R :=
  LaurentPolynomial.T (-1) * binaryLaurent n β * laurentCompSq (binaryLaurent n β)

/-- Applied defining equation for `quaternaryLaurent`. -/
theorem quaternaryLaurent_def {R : Type*} [Semiring R] (n : ℕ) (β : ℤ → R) :
    quaternaryLaurent n β =
      LaurentPolynomial.T (-1) * binaryLaurent n β * laurentCompSq (binaryLaurent n β) := rfl

private lemma coeff_binaryLaurent_mul {R : Type*} [Semiring R]
    (n : ℕ) (β : ℤ → R) (g : LaurentPolynomial R) (k : ℤ) :
    (binaryLaurent n β * g).coeff k =
      ∑ μ ∈ Finset.Icc (-(n : ℤ) + 1) n,
        (β (2 * μ) * g.coeff (k - (2 * μ - 1)) + β (2 - 2 * μ) * g.coeff (k - 2 * μ)) := by
  rw [binaryLaurent_def, Finset.sum_mul, AddMonoidAlgebra.coeff_sum, finsupp_sum_apply_int]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_assoc, mul_assoc,
    LaurentPolynomial.coeff_C_mul, LaurentPolynomial.coeff_C_mul,
    LaurentPolynomial.coeff_T_mul, LaurentPolynomial.coeff_T_mul]

private lemma coeff_binary_mul_compSq_even {R : Type*} [Semiring R]
    (n : ℕ) (β : ℤ → R) (t : ℤ) :
    (binaryLaurent n β * laurentCompSq (binaryLaurent n β)).coeff (2 * t) =
      ∑ μ ∈ Finset.Icc (-(n : ℤ) + 1) n,
        β (2 - 2 * μ) * (binaryLaurent n β).coeff (t - μ) := by
  rw [coeff_binaryLaurent_mul]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [show 2 * t - (2 * μ - 1) = 2 * (t - μ) + 1 by ring,
    show 2 * t - 2 * μ = 2 * (t - μ) by ring,
    coeff_laurentCompSq_two_mul_add_one, coeff_laurentCompSq_two_mul, mul_zero, zero_add]

private lemma coeff_binary_mul_compSq_odd {R : Type*} [Semiring R]
    (n : ℕ) (β : ℤ → R) (t : ℤ) :
    (binaryLaurent n β * laurentCompSq (binaryLaurent n β)).coeff (2 * t - 1) =
      ∑ μ ∈ Finset.Icc (-(n : ℤ) + 1) n,
        β (2 * μ) * (binaryLaurent n β).coeff (t - μ) := by
  rw [coeff_binaryLaurent_mul]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [show 2 * t - 1 - (2 * μ - 1) = 2 * (t - μ) by ring,
    show 2 * t - 1 - 2 * μ = 2 * (t - μ) - 1 by ring,
    coeff_laurentCompSq_two_mul, coeff_laurentCompSq_two_mul_sub_one, mul_zero, add_zero]

/-- Universal palindrome symmetry of `quaternaryLaurent n β` around exponent `1/2`:
its coefficient at `1 - d` equals its coefficient at `d`. -/
theorem coeff_quaternaryLaurent_symm {R : Type*} [Semiring R] (n : ℕ) (β : ℤ → R) (d : ℤ) :
    (quaternaryLaurent n β).coeff (1 - d) = (quaternaryLaurent n β).coeff d := by
  rw [quaternaryLaurent_def, mul_assoc, LaurentPolynomial.coeff_T_mul,
    LaurentPolynomial.coeff_T_mul, show 1 - d - -1 = 2 - d by ring, show d - -1 = d + 1 by ring]
  rcases Int.even_or_odd' d with ⟨t, rfl | rfl⟩
  · rw [show 2 - 2 * t = 2 * (1 - t) by ring, show 2 * t + 1 = 2 * (t + 1) - 1 by ring,
      coeff_binary_mul_compSq_even, coeff_binary_mul_compSq_odd,
      sum_Icc_invol_laurent (-(n : ℤ) + 1) n 1 (by ring)]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [show 2 - 2 * (1 - μ) = 2 * μ by ring,
      show 1 - t - (1 - μ) = 1 - (t + 1 - μ) by ring, coeff_binaryLaurent_symm]
  · rw [show 2 - (2 * t + 1) = 2 * (1 - t) - 1 by ring,
      show 2 * t + 1 + 1 = 2 * (t + 1) by ring,
      coeff_binary_mul_compSq_odd, coeff_binary_mul_compSq_even,
      sum_Icc_invol_laurent (-(n : ℤ) + 1) n 1 (by ring)]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [show 2 * (1 - μ) = 2 - 2 * μ by ring,
      show 1 - t - (1 - μ) = 1 - (t + 1 - μ) by ring, coeff_binaryLaurent_symm]

/-- Coefficient of `quaternaryLaurent (2 * m) β` at `4 * s + 1` is `evenQuaternaryCoeffA m β s`. -/
theorem coeff_quaternaryEvenLaurent_four_mul_add_one {R : Type*} [CommSemiring R]
    (m : ℕ) (β : ℤ → R) (s : ℤ) :
    (quaternaryLaurent (2 * m) β).coeff (4 * s + 1) = evenQuaternaryCoeffA m β s := by
  rw [quaternaryLaurent_def, mul_assoc, LaurentPolynomial.coeff_T_mul,
    show 4 * s + 1 - -1 = 2 * (2 * s + 1) by ring, coeff_binary_mul_compSq_even]
  have hcast : (-((2 * m : ℕ) : ℤ) + 1) = -(2 * (m : ℤ)) + 1 := by push_cast; ring
  have hcast2 : ((2 * m : ℕ) : ℤ) = 2 * (m : ℤ) := by push_cast; ring
  rw [hcast, hcast2, sum_Icc_even_odd_even_laurent, evenQuaternaryCoeffA_eq_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [show 2 * s + 1 - (2 * lam - 1) = 2 * (s - lam + 1) by ring,
    show 2 * s + 1 - 2 * lam = 2 * (s - lam + 1) - 1 by ring,
    coeff_binaryLaurent_two_mul, coeff_binaryLaurent_two_mul_sub_one]
  have hcond : (-((2 * m : ℕ) : ℤ) + 1 ≤ s - lam + 1 ∧ s - lam + 1 ≤ ((2 * m : ℕ) : ℤ)) ↔
      (-(2 * (m : ℤ)) ≤ s - lam ∧ s - lam ≤ 2 * m - 1) := by push_cast; omega
  by_cases h : -(2 * (m : ℤ)) ≤ s - lam ∧ s - lam ≤ 2 * m - 1
  · have h' : -((2 * m : ℕ) : ℤ) + 1 ≤ s - lam + 1 ∧ s - lam + 1 ≤ ((2 * m : ℕ) : ℤ) :=
      hcond.mpr h
    rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h').elim),
      ite_eq_left_iff.mpr (fun hn ↦ (hn h').elim),
      ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim),
      show 2 - 2 * (2 * lam - 1) = 4 - 4 * lam by ring,
      show 2 - 2 * (s - lam + 1) = -2 * (s - lam) by ring,
      show 2 - 2 * (2 * lam) = 2 - 4 * lam by ring,
      show 2 * (s - lam + 1) = 2 + 2 * (s - lam) by ring]
  · have h' : ¬(-((2 * m : ℕ) : ℤ) + 1 ≤ s - lam + 1 ∧ s - lam + 1 ≤ ((2 * m : ℕ) : ℤ)) :=
      mt hcond.mp h
    rw [ite_eq_right_iff.mpr (fun hp ↦ (h' hp).elim),
      ite_eq_right_iff.mpr (fun hp ↦ (h' hp).elim),
      ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim), mul_zero, mul_zero, add_zero]

/-- Coefficient of `quaternaryLaurent (2 * m) β` at `4 * s` is `evenQuaternaryCoeffA m β (-s)`. -/
theorem coeff_quaternaryEvenLaurent_four_mul {R : Type*} [CommSemiring R]
    (m : ℕ) (β : ℤ → R) (s : ℤ) :
    (quaternaryLaurent (2 * m) β).coeff (4 * s) = evenQuaternaryCoeffA m β (-s) := by
  rw [← coeff_quaternaryLaurent_symm, show 1 - 4 * s = 4 * (-s) + 1 by ring,
    coeff_quaternaryEvenLaurent_four_mul_add_one]

/-- Coefficient of `quaternaryLaurent (2 * m) β` at `4 * s - 1` is `evenQuaternaryCoeffB m β s`. -/
theorem coeff_quaternaryEvenLaurent_four_mul_sub_one {R : Type*} [CommSemiring R]
    (m : ℕ) (β : ℤ → R) (s : ℤ) :
    (quaternaryLaurent (2 * m) β).coeff (4 * s - 1) = evenQuaternaryCoeffB m β s := by
  rw [quaternaryLaurent_def, mul_assoc, LaurentPolynomial.coeff_T_mul,
    show 4 * s - 1 - -1 = 2 * (2 * s) by ring, coeff_binary_mul_compSq_even]
  have hcast : (-((2 * m : ℕ) : ℤ) + 1) = -(2 * (m : ℤ)) + 1 := by push_cast; ring
  have hcast2 : ((2 * m : ℕ) : ℤ) = 2 * (m : ℤ) := by push_cast; ring
  rw [hcast, hcast2, sum_Icc_even_odd_even_laurent, evenQuaternaryCoeffB_eq_sum]
  congr 1
  · refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [show 2 * s - (2 * lam - 1) = 2 * (s - lam + 1) - 1 by ring,
      coeff_binaryLaurent_two_mul_sub_one]
    have hcond : (-((2 * m : ℕ) : ℤ) + 1 ≤ s - lam + 1 ∧ s - lam + 1 ≤ ((2 * m : ℕ) : ℤ)) ↔
        (-(2 * (m : ℤ)) ≤ s - lam ∧ s - lam ≤ 2 * m - 1) := by push_cast; omega
    by_cases h : -(2 * (m : ℤ)) ≤ s - lam ∧ s - lam ≤ 2 * m - 1
    · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn (hcond.mpr h)).elim),
        ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim),
        show 2 - 2 * (2 * lam - 1) = 4 - 4 * lam by ring,
        show 2 * (s - lam + 1) = 2 + 2 * (s - lam) by ring]
    · rw [ite_eq_right_iff.mpr (fun hp ↦ (h (hcond.mp hp)).elim),
        ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim), mul_zero]
  · refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [show 2 * s - 2 * lam = 2 * (s - lam) by ring, coeff_binaryLaurent_two_mul]
    have hcond : (-((2 * m : ℕ) : ℤ) + 1 ≤ s - lam ∧ s - lam ≤ ((2 * m : ℕ) : ℤ)) ↔
        (-(2 * (m : ℤ)) ≤ s - lam - 1 ∧ s - lam - 1 ≤ 2 * m - 1) := by push_cast; omega
    by_cases h : -(2 * (m : ℤ)) ≤ s - lam - 1 ∧ s - lam - 1 ≤ 2 * m - 1
    · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn (hcond.mpr h)).elim),
        ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim),
        show 2 - 2 * (2 * lam) = 2 - 4 * lam by ring,
        show 2 - 2 * (s - lam) = -2 * (s - lam - 1) by ring]
    · rw [ite_eq_right_iff.mpr (fun hp ↦ (h (hcond.mp hp)).elim),
        ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim), mul_zero]

/-- Coefficient of `quaternaryLaurent (2 * m) β` at `4 * s - 2` is
`evenQuaternaryCoeffB m β (1 - s)`. -/
theorem coeff_quaternaryEvenLaurent_four_mul_sub_two {R : Type*} [CommSemiring R]
    (m : ℕ) (β : ℤ → R) (s : ℤ) :
    (quaternaryLaurent (2 * m) β).coeff (4 * s - 2) = evenQuaternaryCoeffB m β (1 - s) := by
  rw [← coeff_quaternaryLaurent_symm, show 1 - (4 * s - 2) = 4 * (1 - s) - 1 by ring,
    coeff_quaternaryEvenLaurent_four_mul_sub_one]

/-- All four residue-class coefficient identities for `quaternaryLaurent (2 * m) β`. -/
theorem quaternaryEvenLaurent_coeff {R : Type*} [CommSemiring R]
    (m : ℕ) (β : ℤ → R) (s : ℤ) :
    (quaternaryLaurent (2 * m) β).coeff (4 * s + 1) = evenQuaternaryCoeffA m β s ∧
    (quaternaryLaurent (2 * m) β).coeff (4 * s) = evenQuaternaryCoeffA m β (-s) ∧
    (quaternaryLaurent (2 * m) β).coeff (4 * s - 1) = evenQuaternaryCoeffB m β s ∧
    (quaternaryLaurent (2 * m) β).coeff (4 * s - 2) = evenQuaternaryCoeffB m β (1 - s) :=
  ⟨coeff_quaternaryEvenLaurent_four_mul_add_one m β s,
   coeff_quaternaryEvenLaurent_four_mul m β s,
   coeff_quaternaryEvenLaurent_four_mul_sub_one m β s,
   coeff_quaternaryEvenLaurent_four_mul_sub_two m β s⟩

/-- Coefficient of `quaternaryLaurent (2 * m + 1) β` at `4 * s + 1` is
`oddQuaternaryCoeffA m β s`. -/
theorem coeff_quaternaryOddLaurent_four_mul_add_one {R : Type*} [CommSemiring R]
    (m : ℕ) (β : ℤ → R) (s : ℤ) :
    (quaternaryLaurent (2 * m + 1) β).coeff (4 * s + 1) = oddQuaternaryCoeffA m β s := by
  rw [quaternaryLaurent_def, mul_assoc, LaurentPolynomial.coeff_T_mul,
    show 4 * s + 1 - -1 = 2 * (2 * s + 1) by ring, coeff_binary_mul_compSq_even]
  have hcast : (-((2 * m + 1 : ℕ) : ℤ) + 1) = -(2 * (m : ℤ)) := by push_cast; ring
  have hcast2 : ((2 * m + 1 : ℕ) : ℤ) = 2 * (m : ℤ) + 1 := by push_cast; ring
  rw [hcast, hcast2, sum_Icc_even_odd_odd_laurent, oddQuaternaryCoeffA_eq_sum]
  congr 1
  · refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [show 2 * s + 1 - 2 * lam = 2 * (s - lam + 1) - 1 by ring,
      coeff_binaryLaurent_two_mul_sub_one]
    have hcond :
        (-((2 * m + 1 : ℕ) : ℤ) + 1 ≤ s - lam + 1 ∧ s - lam + 1 ≤ ((2 * m + 1 : ℕ) : ℤ)) ↔
        (-(2 * (m : ℤ)) ≤ s - lam + 1 ∧ s - lam + 1 ≤ 2 * m + 1) := by push_cast; omega
    by_cases h : -(2 * (m : ℤ)) ≤ s - lam + 1 ∧ s - lam + 1 ≤ 2 * m + 1
    · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn (hcond.mpr h)).elim),
        ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim),
        show 2 - 2 * (2 * lam) = 2 - 4 * lam by ring]
    · rw [ite_eq_right_iff.mpr (fun hp ↦ (h (hcond.mp hp)).elim),
        ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim), mul_zero]
  · refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [show 2 * s + 1 - (2 * lam + 1) = 2 * (s - lam) by ring, coeff_binaryLaurent_two_mul]
    have hcond :
        (-((2 * m + 1 : ℕ) : ℤ) + 1 ≤ s - lam ∧ s - lam ≤ ((2 * m + 1 : ℕ) : ℤ)) ↔
        (-(2 * (m : ℤ)) ≤ s - lam ∧ s - lam ≤ 2 * m + 1) := by push_cast; omega
    by_cases h : -(2 * (m : ℤ)) ≤ s - lam ∧ s - lam ≤ 2 * m + 1
    · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn (hcond.mpr h)).elim),
        ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim),
        show 2 - 2 * (2 * lam + 1) = -4 * lam by ring]
    · rw [ite_eq_right_iff.mpr (fun hp ↦ (h (hcond.mp hp)).elim),
        ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim), mul_zero]

/-- Coefficient of `quaternaryLaurent (2 * m + 1) β` at `4 * s` is
`oddQuaternaryCoeffA m β (-s)`. -/
theorem coeff_quaternaryOddLaurent_four_mul {R : Type*} [CommSemiring R]
    (m : ℕ) (β : ℤ → R) (s : ℤ) :
    (quaternaryLaurent (2 * m + 1) β).coeff (4 * s) = oddQuaternaryCoeffA m β (-s) := by
  rw [← coeff_quaternaryLaurent_symm, show 1 - 4 * s = 4 * (-s) + 1 by ring,
    coeff_quaternaryOddLaurent_four_mul_add_one]

/-- Coefficient of `quaternaryLaurent (2 * m + 1) β` at `4 * s - 1` is
`oddQuaternaryCoeffB m β s`. -/
theorem coeff_quaternaryOddLaurent_four_mul_sub_one {R : Type*} [CommSemiring R]
    (m : ℕ) (β : ℤ → R) (s : ℤ) :
    (quaternaryLaurent (2 * m + 1) β).coeff (4 * s - 1) = oddQuaternaryCoeffB m β s := by
  rw [quaternaryLaurent_def, mul_assoc, LaurentPolynomial.coeff_T_mul,
    show 4 * s - 1 - -1 = 2 * (2 * s) by ring, coeff_binary_mul_compSq_even]
  have hcast : (-((2 * m + 1 : ℕ) : ℤ) + 1) = -(2 * (m : ℤ)) := by push_cast; ring
  have hcast2 : ((2 * m + 1 : ℕ) : ℤ) = 2 * (m : ℤ) + 1 := by push_cast; ring
  rw [hcast, hcast2, sum_Icc_even_odd_odd_laurent, oddQuaternaryCoeffB_eq_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [show 2 * s - 2 * lam = 2 * (s - lam) by ring,
    show 2 * s - (2 * lam + 1) = 2 * (s - lam) - 1 by ring,
    coeff_binaryLaurent_two_mul, coeff_binaryLaurent_two_mul_sub_one]
  have hcond :
      (-((2 * m + 1 : ℕ) : ℤ) + 1 ≤ s - lam ∧ s - lam ≤ ((2 * m + 1 : ℕ) : ℤ)) ↔
      (-(2 * (m : ℤ)) ≤ s - lam ∧ s - lam ≤ 2 * m + 1) := by push_cast; omega
  by_cases h : -(2 * (m : ℤ)) ≤ s - lam ∧ s - lam ≤ 2 * m + 1
  · have h' : -((2 * m + 1 : ℕ) : ℤ) + 1 ≤ s - lam ∧ s - lam ≤ ((2 * m + 1 : ℕ) : ℤ) :=
      hcond.mpr h
    rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h').elim),
      ite_eq_left_iff.mpr (fun hn ↦ (hn h').elim),
      ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim),
      show 2 - 2 * (2 * lam) = 2 - 4 * lam by ring,
      show 2 - 2 * (2 * lam + 1) = -4 * lam by ring]
  · have h' : ¬(-((2 * m + 1 : ℕ) : ℤ) + 1 ≤ s - lam ∧ s - lam ≤ ((2 * m + 1 : ℕ) : ℤ)) :=
      mt hcond.mp h
    rw [ite_eq_right_iff.mpr (fun hp ↦ (h' hp).elim),
      ite_eq_right_iff.mpr (fun hp ↦ (h' hp).elim),
      ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim), mul_zero, mul_zero, add_zero]

/-- Coefficient of `quaternaryLaurent (2 * m + 1) β` at `4 * s - 2` is
`oddQuaternaryCoeffB m β (1 - s)`. -/
theorem coeff_quaternaryOddLaurent_four_mul_sub_two {R : Type*} [CommSemiring R]
    (m : ℕ) (β : ℤ → R) (s : ℤ) :
    (quaternaryLaurent (2 * m + 1) β).coeff (4 * s - 2) = oddQuaternaryCoeffB m β (1 - s) := by
  rw [← coeff_quaternaryLaurent_symm, show 1 - (4 * s - 2) = 4 * (1 - s) - 1 by ring,
    coeff_quaternaryOddLaurent_four_mul_sub_one]

/-- All four residue-class coefficient identities for `quaternaryLaurent (2 * m + 1) β`. -/
theorem quaternaryOddLaurent_coeff {R : Type*} [CommSemiring R]
    (m : ℕ) (β : ℤ → R) (s : ℤ) :
    (quaternaryLaurent (2 * m + 1) β).coeff (4 * s + 1) = oddQuaternaryCoeffA m β s ∧
    (quaternaryLaurent (2 * m + 1) β).coeff (4 * s) = oddQuaternaryCoeffA m β (-s) ∧
    (quaternaryLaurent (2 * m + 1) β).coeff (4 * s - 1) = oddQuaternaryCoeffB m β s ∧
    (quaternaryLaurent (2 * m + 1) β).coeff (4 * s - 2) = oddQuaternaryCoeffB m β (1 - s) :=
  ⟨coeff_quaternaryOddLaurent_four_mul_add_one m β s,
   coeff_quaternaryOddLaurent_four_mul m β s,
   coeff_quaternaryOddLaurent_four_mul_sub_one m β s,
   coeff_quaternaryOddLaurent_four_mul_sub_two m β s⟩

private lemma laurent_eq_four_residue_sum {R : Type*} [Semiring R]
    (f : LaurentPolynomial R) (SA SB : Finset ℤ) (cA cB : ℤ → R)
    (hcoeff : ∀ s : ℤ, f.coeff (4 * s + 1) = cA s ∧ f.coeff (4 * s) = cA (-s) ∧
      f.coeff (4 * s - 1) = cB s ∧ f.coeff (4 * s - 2) = cB (1 - s))
    (hA0 : ∀ s, s ∉ SA → cA s = 0) (hAsym : ∀ s, (-s ∈ SA) ↔ (s ∈ SA))
    (hB0 : ∀ s, s ∉ SB → cB s = 0) (hBsym : ∀ s, (1 - s ∈ SB) ↔ (s ∈ SB)) :
    f = (∑ s ∈ SA,
          (LaurentPolynomial.C (cA s) * LaurentPolynomial.T (4 * s + 1) +
           LaurentPolynomial.C (cA (-s)) * LaurentPolynomial.T (4 * s))) +
        (∑ s ∈ SB,
          (LaurentPolynomial.C (cB s) * LaurentPolynomial.T (4 * s - 1) +
           LaurentPolynomial.C (cB (1 - s)) * LaurentPolynomial.T (4 * s - 2))) := by
  apply LaurentPolynomial.ext
  intro d
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_sum,
    AddMonoidAlgebra.coeff_sum, finsupp_sum_apply_int, finsupp_sum_apply_int]
  have hT : ∀ (r : R) (k : ℤ),
      (LaurentPolynomial.C r * LaurentPolynomial.T k).coeff d = if k = d then r else 0 :=
    fun r k ↦ by rw [LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply, mul_ite, mul_one,
      mul_zero]
  have hpair : ∀ (r₁ r₂ : R) (k₁ k₂ : ℤ),
      (LaurentPolynomial.C r₁ * LaurentPolynomial.T k₁ +
        LaurentPolynomial.C r₂ * LaurentPolynomial.T k₂).coeff d =
        (if k₁ = d then r₁ else 0) + (if k₂ = d then r₂ else 0) := fun r₁ r₂ k₁ k₂ ↦ by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hT, hT]
  simp_rw [hpair]
  have hmod : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · set q := d / 4
    have hd : d = 4 * q := by omega
    rw [hd, (hcoeff q).2.1]
    have hA : ∀ s : ℤ, (if 4 * s + 1 = 4 * q then cA s else 0) +
        (if 4 * s = 4 * q then cA (-s) else 0) = if s = q then cA (-s) else 0 := fun s ↦ by
      split_ifs <;> first | omega | simp
    have hB : ∀ s : ℤ, (if 4 * s - 1 = 4 * q then cB s else 0) +
        (if 4 * s - 2 = 4 * q then cB (1 - s) else 0) = 0 := fun s ↦ by
      split_ifs <;> first | omega | simp
    simp_rw [hA, hB, Finset.sum_const_zero, add_zero, Finset.sum_ite_eq']
    split_ifs with hq
    · rfl
    · exact hA0 (-q) (mt (hAsym q).mp hq)
  · set q := d / 4
    have hd : d = 4 * q + 1 := by omega
    rw [hd, (hcoeff q).1]
    have hA : ∀ s : ℤ, (if 4 * s + 1 = 4 * q + 1 then cA s else 0) +
        (if 4 * s = 4 * q + 1 then cA (-s) else 0) = if s = q then cA s else 0 := fun s ↦ by
      split_ifs <;> first | omega | simp
    have hB : ∀ s : ℤ, (if 4 * s - 1 = 4 * q + 1 then cB s else 0) +
        (if 4 * s - 2 = 4 * q + 1 then cB (1 - s) else 0) = 0 := fun s ↦ by
      split_ifs <;> first | omega | simp
    simp_rw [hA, hB, Finset.sum_const_zero, add_zero, Finset.sum_ite_eq']
    split_ifs with hq
    · rfl
    · exact hA0 q hq
  · set q := d / 4 + 1
    have hd : d = 4 * q - 2 := by omega
    rw [hd, (hcoeff q).2.2.2]
    have hA : ∀ s : ℤ, (if 4 * s + 1 = 4 * q - 2 then cA s else 0) +
        (if 4 * s = 4 * q - 2 then cA (-s) else 0) = 0 := fun s ↦ by
      split_ifs <;> first | omega | simp
    have hB : ∀ s : ℤ, (if 4 * s - 1 = 4 * q - 2 then cB s else 0) +
        (if 4 * s - 2 = 4 * q - 2 then cB (1 - s) else 0) =
        if s = q then cB (1 - s) else 0 := fun s ↦ by
      split_ifs <;> first | omega | simp
    simp_rw [hA, hB, Finset.sum_const_zero, zero_add, Finset.sum_ite_eq']
    split_ifs with hq
    · rfl
    · exact hB0 (1 - q) (mt (hBsym q).mp hq)
  · set q := d / 4 + 1
    have hd : d = 4 * q - 1 := by omega
    rw [hd, (hcoeff q).2.2.1]
    have hA : ∀ s : ℤ, (if 4 * s + 1 = 4 * q - 1 then cA s else 0) +
        (if 4 * s = 4 * q - 1 then cA (-s) else 0) = 0 := fun s ↦ by
      split_ifs <;> first | omega | simp
    have hB : ∀ s : ℤ, (if 4 * s - 1 = 4 * q - 1 then cB s else 0) +
        (if 4 * s - 2 = 4 * q - 1 then cB (1 - s) else 0) =
        if s = q then cB s else 0 := fun s ↦ by
      split_ifs <;> first | omega | simp
    simp_rw [hA, hB, Finset.sum_const_zero, zero_add, Finset.sum_ite_eq']
    split_ifs with hq
    · rfl
    · exact hB0 q hq

/-- Explicit finite-sum expansion of `quaternaryLaurent (2 * m) β` in terms of
`evenQuaternaryCoeffA` and `evenQuaternaryCoeffB`. -/
theorem quaternaryEvenLaurent_eq_sum {R : Type*} [CommSemiring R] (m : ℕ) (β : ℤ → R) :
    quaternaryLaurent (2 * m) β =
      (∑ s ∈ Finset.Icc (-(3 * (m : ℤ)) + 1) (3 * m - 1),
        (LaurentPolynomial.C (evenQuaternaryCoeffA m β s) * LaurentPolynomial.T (4 * s + 1) +
         LaurentPolynomial.C (evenQuaternaryCoeffA m β (-s)) * LaurentPolynomial.T (4 * s))) +
      (∑ s ∈ Finset.Icc (-(3 * (m : ℤ)) + 1) (3 * m),
        (LaurentPolynomial.C (evenQuaternaryCoeffB m β s) * LaurentPolynomial.T (4 * s - 1) +
         LaurentPolynomial.C (evenQuaternaryCoeffB m β (1 - s)) *
           LaurentPolynomial.T (4 * s - 2))) :=
  laurent_eq_four_residue_sum _ _ _ _ _ (quaternaryEvenLaurent_coeff m β)
    (fun _ hs ↦ evenQuaternaryCoeffA_eq_zero_of_not_mem m β hs)
    (fun _ ↦ by simp only [Finset.mem_Icc]; omega)
    (fun _ hs ↦ evenQuaternaryCoeffB_eq_zero_of_not_mem m β hs)
    (fun _ ↦ by simp only [Finset.mem_Icc]; omega)

/-- Explicit finite-sum expansion of `quaternaryLaurent (2 * m + 1) β` in terms of
`oddQuaternaryCoeffA` and `oddQuaternaryCoeffB`. -/
theorem quaternaryOddLaurent_eq_sum {R : Type*} [CommSemiring R] (m : ℕ) (β : ℤ → R) :
    quaternaryLaurent (2 * m + 1) β =
      (∑ s ∈ Finset.Icc (-(3 * (m : ℤ)) - 1) (3 * m + 1),
        (LaurentPolynomial.C (oddQuaternaryCoeffA m β s) * LaurentPolynomial.T (4 * s + 1) +
         LaurentPolynomial.C (oddQuaternaryCoeffA m β (-s)) * LaurentPolynomial.T (4 * s))) +
      (∑ s ∈ Finset.Icc (-(3 * (m : ℤ))) (3 * m + 1),
        (LaurentPolynomial.C (oddQuaternaryCoeffB m β s) * LaurentPolynomial.T (4 * s - 1) +
         LaurentPolynomial.C (oddQuaternaryCoeffB m β (1 - s)) *
           LaurentPolynomial.T (4 * s - 2))) :=
  laurent_eq_four_residue_sum _ _ _ _ _ (quaternaryOddLaurent_coeff m β)
    (fun _ hs ↦ oddQuaternaryCoeffA_eq_zero_of_not_mem m β hs)
    (fun _ ↦ by simp only [Finset.mem_Icc]; omega)
    (fun _ hs ↦ oddQuaternaryCoeffB_eq_zero_of_not_mem m β hs)
    (fun _ ↦ by simp only [Finset.mem_Icc]; omega)

/-- Ring-level smoothing-factor multiplication identity
`(1 + T 1) * (1 + T 2) = 1 + T 1 + T 2 + T 3`. -/
theorem one_add_T_mul_compSq {R : Type*} [Semiring R] :
    (1 + LaurentPolynomial.T 1 : LaurentPolynomial R) *
      laurentCompSq (1 + LaurentPolynomial.T 1) =
      1 + LaurentPolynomial.T 1 + LaurentPolynomial.T 2 + LaurentPolynomial.T 3 := by
  rw [map_add, map_one, laurentCompSq_T]
  have h12 : (LaurentPolynomial.T 1 : LaurentPolynomial R) * LaurentPolynomial.T 2 =
      LaurentPolynomial.T 3 := by rw [← LaurentPolynomial.T_add]; norm_num
  rw [show (2 : ℤ) * 1 = 2 by ring, add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, h12]
  ac_rfl

/-- Action of `laurentCompSq` on the normalized binary smoothing factor `(1 + T 1) / 2`. -/
theorem laurentCompSq_one_add_T_div_two {𝕜 : Type*} [Field 𝕜] :
    laurentCompSq (LaurentPolynomial.C (1 / 2 : 𝕜) * (1 + LaurentPolynomial.T 1)) =
      LaurentPolynomial.C (1 / 2 : 𝕜) * (1 + LaurentPolynomial.T 2) := by
  rw [map_mul, laurentCompSq_C, map_add, map_one, laurentCompSq_T]
  norm_num

/-- Product of the binary smoothing factor `(1 + T 1) / 2` with its squared composition equals
the quaternary smoothing factor `(1 + T 1 + T 2 + T 3) / 4`. -/
theorem one_add_T_div_two_mul_compSq {𝕜 : Type*} [Field 𝕜] :
    (LaurentPolynomial.C (1 / 2 : 𝕜) * (1 + LaurentPolynomial.T 1)) *
      laurentCompSq (LaurentPolynomial.C (1 / 2 : 𝕜) * (1 + LaurentPolynomial.T 1)) =
      LaurentPolynomial.C (1 / 4 : 𝕜) *
        (1 + LaurentPolynomial.T 1 + LaurentPolynomial.T 2 + LaurentPolynomial.T 3) := by
  rw [laurentCompSq_one_add_T_div_two]
  have h2 : (1 / 2 : 𝕜) * (1 / 2 : 𝕜) = 1 / 4 := by
    rw [div_mul_div_comm, one_mul]; norm_num
  calc
    (LaurentPolynomial.C (1 / 2 : 𝕜) * (1 + LaurentPolynomial.T 1)) *
        (LaurentPolynomial.C (1 / 2 : 𝕜) * (1 + LaurentPolynomial.T 2))
        = (LaurentPolynomial.C (1 / 2 : 𝕜) * LaurentPolynomial.C (1 / 2 : 𝕜)) *
            ((1 + LaurentPolynomial.T 1) * (1 + LaurentPolynomial.T 2)) := by ring
    _ = LaurentPolynomial.C ((1 / 2 : 𝕜) * (1 / 2 : 𝕜)) *
          ((1 + LaurentPolynomial.T 1) * laurentCompSq (1 + LaurentPolynomial.T 1)) := by
        rw [← map_mul, map_add, map_one, laurentCompSq_T]; norm_num
    _ = LaurentPolynomial.C (1 / 4 : 𝕜) *
          (1 + LaurentPolynomial.T 1 + LaurentPolynomial.T 2 + LaurentPolynomial.T 3) := by
        rw [h2, one_add_T_mul_compSq]

/-- Smoothing-factor transfer theorem: if the binary Laurent symbol factors as
`((1 + T 1) / 2) ^ p * ν`, then the associated quaternary Laurent symbol factors as
`((1 + T 1 + T 2 + T 3) / 4) ^ p * (T (-1) * ν * laurentCompSq ν)`. -/
theorem quaternaryLaurent_factor_transfer {𝕜 : Type*} [Field 𝕜]
    (n p : ℕ) (β : ℤ → 𝕜) (ν : LaurentPolynomial 𝕜)
    (h : binaryLaurent n β =
      (LaurentPolynomial.C (1 / 2 : 𝕜) * (1 + LaurentPolynomial.T 1)) ^ p * ν) :
    quaternaryLaurent n β =
      (LaurentPolynomial.C (1 / 4 : 𝕜) *
        (1 + LaurentPolynomial.T 1 + LaurentPolynomial.T 2 + LaurentPolynomial.T 3)) ^ p *
        (LaurentPolynomial.T (-1) * ν * laurentCompSq ν) := by
  rw [quaternaryLaurent_def, h, map_mul, map_pow]
  have hrearr : ∀ a b c d : LaurentPolynomial 𝕜,
      a * (b ^ p * c) * (d ^ p * laurentCompSq ν) =
        (b * d) ^ p * (a * c * laurentCompSq ν) := fun a b c d ↦ by
    rw [mul_pow]; ring
  rw [hrearr, one_add_T_div_two_mul_compSq]

end LaurentCalculus

end Papers.arxiv_2305_07115
