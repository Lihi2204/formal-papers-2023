module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Gaitanas, "On subset sums of
   $\mathbb{Z}_n^{\times}$ which are equally distributed modulo $n$", arXiv:2304.14141 (v1),
   https://arxiv.org/abs/2304.14141, DOI: https://doi.org/10.1007/s00013-023-01853-2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.SemiPrimitiveRoot.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Definitions for Subset Sums of $\mathbb{Z}_n^{\times}$ Equally Distributed Modulo $n$

This module formalizes the foundational objects and predicates from `arXiv:2304.14141v1`:

1. **Subset sums of multisets and finite sets** (`multisetSubsetSums`,
   `multisetSubsetSumsOfSize`, `nonemptyMultisetSubsetSums`, `finsetNonemptySubsetSums`):
   the multiset $\sum(A) = \{\sum_{x \in B} x : B \subseteq A\}$, fixed-size subset sums
   $\sum(A)^{(s)}$, and the $2^{|A|} - 1$ non-empty subset sums of $A$.
2. **Residue class counts and equidistribution modulo $n$** (`subsetSumModCount`,
   `zmodSubsetSumCount`, `IsEquidistributedMod`, `IsZModEquidistributed`,
   `IsFinsetEquidistributedMod`): counts $A_m$ of non-empty subset sums congruent to $m \pmod n$
   and the equidistribution predicate $A_{m_1} = A_{m_2}$ for all
   $m_1, m_2 \in \mathbb{Z}/n\mathbb{Z}$.
3. **Invertible residues, order of $2 \pmod n$, and primitive roots**
   (`zmodUnitsFinset`, `orderOfTwoMod`, `IsPrimitiveRootMod`; semi-primitive roots use the
   canonical carrier `ZMod.IsSemiPrimitiveRootMod` from
   `PaperLib.NumberTheory.SemiPrimitiveRoot.Basic`).
4. **Geometric progressions modulo $n$ and signed $\pm 2^{j-1}$ blocks** (`IsGeomProgMod`,
   `IsSignedVec`, `signedPowTwoBlock`, `IsSignedPowTwoMultiset`, `IsSignedPowTwoFinset`).
5. **Folded residues $\langle x \rangle = \min(x \bmod q, q - x \bmod q)$** (`foldedResidue`):
   symmetry, coprimality, bound $\langle x \rangle \le (q - 1)/2$, equality characterization
   $x \equiv \pm y \pmod q$, and boundary characterizations $\langle a \rangle = 1$ and
   $\langle 2a \rangle = 1$.

## Main declarations

- `Papers.arxiv_2304_14141.multisetSubsetSums`,
  `Papers.arxiv_2304_14141.multisetSubsetSumsOfSize`,
  `Papers.arxiv_2304_14141.nonemptyMultisetSubsetSums`.
- `Papers.arxiv_2304_14141.subsetSumModCount`,
  `Papers.arxiv_2304_14141.zmodSubsetSumCount`,
  `Papers.arxiv_2304_14141.IsEquidistributedMod`,
  `Papers.arxiv_2304_14141.IsZModEquidistributed`,
  `Papers.arxiv_2304_14141.IsFinsetEquidistributedMod`.
- `Papers.arxiv_2304_14141.zmodUnitsFinset`,
  `Papers.arxiv_2304_14141.orderOfTwoMod`,
  `Papers.arxiv_2304_14141.IsPrimitiveRootMod`.
- `Papers.arxiv_2304_14141.IsGeomProgMod`,
  `Papers.arxiv_2304_14141.signedPowTwoBlock`,
  `Papers.arxiv_2304_14141.IsSignedPowTwoMultiset`,
  `Papers.arxiv_2304_14141.IsSignedPowTwoFinset`.
- `Papers.arxiv_2304_14141.foldedResidue`,
  `Papers.arxiv_2304_14141.foldedResidue_eq_iff_modEq_or_neg`,
  `Papers.arxiv_2304_14141.foldedResidue_eq_one_iff`,
  `Papers.arxiv_2304_14141.foldedResidue_two_mul_eq_one_iff`.

## Source correspondence

- `main.tex` (`arXiv:2304.14141v1`):
  - Lines 67–68: $\sum(A)$ (`multisetSubsetSums`), $\sum(A)^{(s)}$ (`multisetSubsetSumsOfSize`),
    and non-empty subset sums (`nonemptyMultisetSubsetSums`).
  - Line 73: Euler's totient $\varphi(n)$ (`zmodUnitsFinset`) and the multiplicative order $r$ of
    $2 \pmod n$ (`orderOfTwoMod`).
  - Line 97: primitive roots modulo $q$ (`IsPrimitiveRootMod`); semi-primitive roots modulo $q$
    reuse `ZMod.IsSemiPrimitiveRootMod`.
  - Lines 113–114 (Definition 2.1): geometric progressions with ratio $l$ and leader $b$ in
    $\mathbb{Z}_n^{\times}$ (`IsGeomProgMod`, `signedPowTwoBlock`, `IsSignedPowTwoMultiset`,
    `IsSignedPowTwoFinset`).
  - Lines 125–127: $\langle x \rangle = \min\{x \bmod q, q - x \bmod q\}$ (`foldedResidue`) and its
    congruence and boundary properties.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2304_14141

/-! ### 1. Subset Sums of Multisets and Finite Sets -/

section SubsetSums

private lemma powerset_map_eq {M N : Type*} (f : M → N) (A : Multiset M) :
    (A.map f).powerset = A.powerset.map (Multiset.map f) := by
  induction A using Multiset.induction_on with
  | empty => rfl
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.powerset_cons, Multiset.powerset_cons, ih, Multiset.map_add,
      Multiset.map_map, Multiset.map_map]
    congr 2
    ext B
    simp

variable {M : Type*} [AddCommMonoid M]

/-- The multiset $\sum(A) = \{\sum_{x \in B} x : B \subseteq A\}$ of all subset sums of a
multiset `A`. -/
def multisetSubsetSums (A : Multiset M) : Multiset M :=
  A.powerset.map Multiset.sum

lemma multisetSubsetSums_def (A : Multiset M) :
    multisetSubsetSums A = A.powerset.map Multiset.sum := by rfl

@[simp, grind =]
theorem card_multisetSubsetSums (A : Multiset M) :
    (multisetSubsetSums A).card = 2 ^ A.card := by
  rw [multisetSubsetSums_def, Multiset.card_map, Multiset.card_powerset]

/-- The multiset $\sum(A)^{(s)}$ of all $s$-element subset sums of a multiset `A`. -/
def multisetSubsetSumsOfSize (A : Multiset M) (s : ℕ) : Multiset M :=
  (A.powersetCard s).map Multiset.sum

lemma multisetSubsetSumsOfSize_def (A : Multiset M) (s : ℕ) :
    multisetSubsetSumsOfSize A s = (A.powersetCard s).map Multiset.sum := by rfl

/-- The multiset $\sum(A)^{(s)}$ contains $\binom{|A|}{s}$ subset sums of size `s`. -/
@[simp, grind =]
theorem card_multisetSubsetSumsOfSize (A : Multiset M) (s : ℕ) :
    (multisetSubsetSumsOfSize A s).card = A.card.choose s := by
  rw [multisetSubsetSumsOfSize_def, Multiset.card_map, Multiset.card_powersetCard]

/-- The multiset of all $2^{|A|} - 1$ non-empty subset sums of a multiset `A`. -/
def nonemptyMultisetSubsetSums [DecidableEq M] (A : Multiset M) : Multiset M :=
  (A.powerset.erase 0).map Multiset.sum

lemma nonemptyMultisetSubsetSums_def [DecidableEq M] (A : Multiset M) :
    nonemptyMultisetSubsetSums A = (A.powerset.erase 0).map Multiset.sum := by rfl

@[simp, grind =]
theorem nonemptyMultisetSubsetSums_zero [DecidableEq M] :
    nonemptyMultisetSubsetSums (0 : Multiset M) = 0 := by
  simp [nonemptyMultisetSubsetSums_def]

theorem zero_add_nonemptyMultisetSubsetSums [DecidableEq M] (A : Multiset M) :
    0 ::ₘ nonemptyMultisetSubsetSums A = multisetSubsetSums A := by
  rw [nonemptyMultisetSubsetSums_def, multisetSubsetSums_def]
  have hmem : (0 : Multiset M) ∈ A.powerset := Multiset.mem_powerset.mpr (Multiset.zero_le A)
  have hcons := Multiset.cons_erase hmem
  have hmap := congrArg (Multiset.map Multiset.sum) hcons
  rw [Multiset.map_cons, Multiset.sum_zero] at hmap
  exact hmap

@[simp, grind =]
theorem card_nonemptyMultisetSubsetSums [DecidableEq M] (A : Multiset M) :
    (nonemptyMultisetSubsetSums A).card = 2 ^ A.card - 1 := by
  have h := congrArg Multiset.card (zero_add_nonemptyMultisetSubsetSums A)
  rw [Multiset.card_cons, card_multisetSubsetSums] at h
  omega

theorem map_nonemptyMultisetSubsetSums {N : Type*} [AddCommMonoid N]
    [DecidableEq M] [DecidableEq N] {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N]
    (f : F) (A : Multiset M) :
    (nonemptyMultisetSubsetSums A).map f = nonemptyMultisetSubsetSums (A.map f) := by
  rw [← Multiset.cons_inj_right (0 : N)]
  calc (0 : N) ::ₘ (nonemptyMultisetSubsetSums A).map f
      = ((0 : M) ::ₘ nonemptyMultisetSubsetSums A).map f := by simp
    _ = (multisetSubsetSums A).map f := by rw [zero_add_nonemptyMultisetSubsetSums]
    _ = multisetSubsetSums (A.map f) := by
        rw [multisetSubsetSums_def, multisetSubsetSums_def, powerset_map_eq,
          Multiset.map_map, Multiset.map_map]
        congr 1
        ext B
        simp [map_multiset_sum]
    _ = (0 : N) ::ₘ nonemptyMultisetSubsetSums (A.map f) :=
        (zero_add_nonemptyMultisetSubsetSums (A.map f)).symm

/-- The multiset of non-empty subset sums of a `Finset S` in an additive commutative monoid `M`. -/
def finsetNonemptySubsetSums [DecidableEq M] (S : Finset M) : Multiset M :=
  (S.powerset.erase ∅).val.map (fun B ↦ ∑ x ∈ B, x)

lemma finsetNonemptySubsetSums_def [DecidableEq M] (S : Finset M) :
    finsetNonemptySubsetSums S = (S.powerset.erase ∅).val.map (fun B ↦ ∑ x ∈ B, x) := by rfl

@[simp, grind =]
theorem finsetNonemptySubsetSums_eq_nonemptyMultisetSubsetSums [DecidableEq M] (S : Finset M) :
    finsetNonemptySubsetSums S = nonemptyMultisetSubsetSums S.val := by
  rw [← Multiset.cons_inj_right (0 : M)]
  have h1 : (0 : M) ::ₘ finsetNonemptySubsetSums S =
      S.powerset.val.map (fun B : Finset M ↦ ∑ x ∈ B, x) := by
    rw [finsetNonemptySubsetSums_def]
    have hmem : (∅ : Finset M) ∈ S.powerset := Finset.mem_powerset.mpr (Finset.empty_subset S)
    have hcons : (∅ : Finset M) ::ₘ (S.powerset.erase ∅).val = S.powerset.val := by
      rw [Finset.erase_val]
      exact Multiset.cons_erase hmem
    have hmap := congrArg (Multiset.map (fun B : Finset M ↦ ∑ x ∈ B, x)) hcons
    rw [Multiset.map_cons, Finset.sum_empty] at hmap
    exact hmap
  rw [h1, zero_add_nonemptyMultisetSubsetSums, multisetSubsetSums_def]
  have hsum : (fun B : Finset M ↦ ∑ x ∈ B, x) = (fun B : Finset M ↦ B.val.sum) := by
    ext B
    rw [Finset.sum_eq_multiset_sum, Multiset.map_id']
  rw [hsum, Finset.powerset, Multiset.map_pmap]
  exact Multiset.pmap_eq_map _ _ _ _

end SubsetSums

/-! ### 2. Residue Class Counts and Equidistribution Modulo `n` -/

section Equidistribution

/-- The count $A_m$ of non-empty subset sums of a multiset `A : Multiset (ZMod n)` equal to
`m : ZMod n`. -/
def zmodSubsetSumCount (n : ℕ) (A : Multiset (ZMod n)) (m : ZMod n) : ℕ :=
  (nonemptyMultisetSubsetSums A).count m

lemma zmodSubsetSumCount_def (n : ℕ) (A : Multiset (ZMod n)) (m : ZMod n) :
    zmodSubsetSumCount n A m = (nonemptyMultisetSubsetSums A).count m := by rfl

@[simp, grind =]
theorem zmodSubsetSumCount_zero (n : ℕ) (m : ZMod n) :
    zmodSubsetSumCount n 0 m = 0 := by
  simp [zmodSubsetSumCount_def]

/-- The count $A_m$ of non-empty subset sums of a natural-number multiset `A : Multiset ℕ` whose
reduction modulo `n` equals `m : ZMod n`. -/
def subsetSumModCount (n : ℕ) (A : Multiset ℕ) (m : ZMod n) : ℕ :=
  ((nonemptyMultisetSubsetSums A).map (Nat.cast : ℕ → ZMod n)).count m

lemma subsetSumModCount_def (n : ℕ) (A : Multiset ℕ) (m : ZMod n) :
    subsetSumModCount n A m =
      ((nonemptyMultisetSubsetSums A).map (Nat.cast : ℕ → ZMod n)).count m := by rfl

@[simp, grind =]
theorem zmodSubsetSumCount_map_natCast (n : ℕ) (A : Multiset ℕ) (m : ZMod n) :
    zmodSubsetSumCount n (A.map (Nat.cast : ℕ → ZMod n)) m = subsetSumModCount n A m := by
  rw [zmodSubsetSumCount_def, subsetSumModCount_def]
  have hmap := map_nonemptyMultisetSubsetSums (Nat.castAddMonoidHom (ZMod n)) A
  have hcoe : ⇑(Nat.castAddMonoidHom (ZMod n)) = (Nat.cast : ℕ → ZMod n) := rfl
  rw [hcoe] at hmap
  rw [hmap]

/-- A multiset `A : Multiset (ZMod n)` has non-empty subset sums equally distributed modulo `n` if
every residue class `m ∈ ZMod n` occurs the same number of times in
`nonemptyMultisetSubsetSums A`. -/
def IsZModEquidistributed (n : ℕ) (A : Multiset (ZMod n)) : Prop :=
  ∀ m₁ m₂ : ZMod n, zmodSubsetSumCount n A m₁ = zmodSubsetSumCount n A m₂

lemma isZModEquidistributed_def (n : ℕ) (A : Multiset (ZMod n)) :
    IsZModEquidistributed n A =
      ∀ m₁ m₂ : ZMod n, zmodSubsetSumCount n A m₁ = zmodSubsetSumCount n A m₂ := by rfl

@[simp, grind =]
theorem isZModEquidistributed_iff (n : ℕ) (A : Multiset (ZMod n)) :
    IsZModEquidistributed n A ↔
      ∀ m₁ m₂ : ZMod n, zmodSubsetSumCount n A m₁ = zmodSubsetSumCount n A m₂ := by rfl

/-- A multiset `A : Multiset ℕ` has non-empty subset sums equally distributed modulo `n` if every
residue class `m ∈ ZMod n` occurs the same number of times among the non-empty subset sums of `A`
modulo `n`. -/
def IsEquidistributedMod (n : ℕ) (A : Multiset ℕ) : Prop :=
  ∀ m₁ m₂ : ZMod n, subsetSumModCount n A m₁ = subsetSumModCount n A m₂

lemma isEquidistributedMod_def (n : ℕ) (A : Multiset ℕ) :
    IsEquidistributedMod n A =
      ∀ m₁ m₂ : ZMod n, subsetSumModCount n A m₁ = subsetSumModCount n A m₂ := by rfl

@[simp, grind =]
theorem isEquidistributedMod_iff (n : ℕ) (A : Multiset ℕ) :
    IsEquidistributedMod n A ↔
      ∀ m₁ m₂ : ZMod n, subsetSumModCount n A m₁ = subsetSumModCount n A m₂ := by rfl

theorem isZModEquidistributed_map_natCast_iff (n : ℕ) (A : Multiset ℕ) :
    IsZModEquidistributed n (A.map (Nat.cast : ℕ → ZMod n)) ↔ IsEquidistributedMod n A := by
  simp [IsZModEquidistributed, IsEquidistributedMod]

/-- A finite set `S : Finset (ZMod n)` has non-empty subset sums equally distributed modulo `n` if
its underlying multiset `S.val` satisfies `IsZModEquidistributed n S.val`. -/
def IsFinsetEquidistributedMod (n : ℕ) (S : Finset (ZMod n)) : Prop :=
  IsZModEquidistributed n S.val

lemma isFinsetEquidistributedMod_def (n : ℕ) (S : Finset (ZMod n)) :
    IsFinsetEquidistributedMod n S = IsZModEquidistributed n S.val := by rfl

@[simp, grind =]
theorem isFinsetEquidistributedMod_iff (n : ℕ) (S : Finset (ZMod n)) :
    IsFinsetEquidistributedMod n S ↔ IsZModEquidistributed n S.val := by rfl

theorem sum_zmodSubsetSumCount (n : ℕ) [NeZero n] (A : Multiset (ZMod n)) :
    ∑ m : ZMod n, zmodSubsetSumCount n A m = 2 ^ A.card - 1 := by
  rw [← card_nonemptyMultisetSubsetSums A]
  convert (Finset.sum_subset (Finset.subset_univ (nonemptyMultisetSubsetSums A).toFinset) ?_).symm
  · exact (Multiset.toFinset_sum_count_eq (nonemptyMultisetSubsetSums A)).symm
  · intro m _ hm
    rw [zmodSubsetSumCount_def, Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hm)]

theorem mul_zmodSubsetSumCount_eq_of_isZModEquidistributed {n : ℕ} [NeZero n]
    {A : Multiset (ZMod n)} (h : IsZModEquidistributed n A) (m : ZMod n) :
    n * zmodSubsetSumCount n A m = 2 ^ A.card - 1 := by
  have hsum := sum_zmodSubsetSumCount n A
  have hconst : ∑ x : ZMod n, zmodSubsetSumCount n A x =
      ∑ _x : ZMod n, zmodSubsetSumCount n A m :=
    Finset.sum_congr rfl fun x _ ↦ h x m
  rw [hconst, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at hsum
  exact hsum

theorem zmodSubsetSumCount_eq_of_isZModEquidistributed {n : ℕ} [NeZero n]
    {A : Multiset (ZMod n)} (h : IsZModEquidistributed n A) (m : ZMod n) :
    zmodSubsetSumCount n A m = (2 ^ A.card - 1) / n := by
  have hmul := mul_zmodSubsetSumCount_eq_of_isZModEquidistributed h m
  rw [← hmul, Nat.mul_div_right _ (NeZero.pos n)]

theorem mul_subsetSumModCount_eq_of_isEquidistributedMod {n : ℕ} [NeZero n]
    {A : Multiset ℕ} (h : IsEquidistributedMod n A) (m : ZMod n) :
    n * subsetSumModCount n A m = 2 ^ A.card - 1 := by
  have h' : IsZModEquidistributed n (A.map (Nat.cast : ℕ → ZMod n)) :=
    (isZModEquidistributed_map_natCast_iff n A).mpr h
  have hmul := mul_zmodSubsetSumCount_eq_of_isZModEquidistributed h' m
  simpa using hmul

end Equidistribution

/-! ### 3. Units of $\mathbb{Z}_n$, Order of $2 \pmod n$, and Primitive / Semi-Primitive Roots -/

section UnitsAndOrder

/-- The finite set $\mathbb{Z}_n^{\times} \subseteq \mathbb{Z}_n$ of all invertible elements of
`ZMod n`. -/
def zmodUnitsFinset (n : ℕ) [NeZero n] : Finset (ZMod n) :=
  (Finset.univ : Finset (ZMod n)ˣ).image Units.val

lemma zmodUnitsFinset_def (n : ℕ) [NeZero n] :
    zmodUnitsFinset n = (Finset.univ : Finset (ZMod n)ˣ).image Units.val := by rfl

@[simp, grind =]
theorem mem_zmodUnitsFinset_iff {n : ℕ} [NeZero n] {x : ZMod n} :
    x ∈ zmodUnitsFinset n ↔ IsUnit x := by
  rw [zmodUnitsFinset_def, Finset.mem_image]
  constructor
  · rintro ⟨u, _, rfl⟩
    exact u.isUnit
  · rintro ⟨u, rfl⟩
    exact ⟨u, Finset.mem_univ u, rfl⟩

@[simp, grind =]
theorem card_zmodUnitsFinset (n : ℕ) [NeZero n] :
    (zmodUnitsFinset n).card = n.totient := by
  rw [zmodUnitsFinset_def, Finset.card_image_of_injective _ Units.val_injective, Finset.card_univ,
    ZMod.card_units_eq_totient]

/-- The multiplicative order $r$ of $2$ modulo `n`, defined as `orderOf (2 : ZMod n)`. -/
noncomputable def orderOfTwoMod (n : ℕ) : ℕ :=
  orderOf (2 : ZMod n)

lemma orderOfTwoMod_def (n : ℕ) : orderOfTwoMod n = orderOf (2 : ZMod n) := by rfl

/-- The unit `2 ∈ (ZMod n)ˣ` for an odd natural number `n`. -/
def unitTwoMod (n : ℕ) (hn : Odd n) : (ZMod n)ˣ :=
  ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr hn)

lemma unitTwoMod_def (n : ℕ) (hn : Odd n) :
    unitTwoMod n hn = ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr hn) := by rfl

@[simp, grind =]
theorem coe_unitTwoMod (n : ℕ) (hn : Odd n) :
    ((unitTwoMod n hn : (ZMod n)ˣ) : ZMod n) = 2 := by
  rw [unitTwoMod_def, ZMod.coe_unitOfCoprime, Nat.cast_two]

@[simp, grind =]
theorem orderOf_unitTwoMod (n : ℕ) (hn : Odd n) :
    orderOf (unitTwoMod n hn) = orderOfTwoMod n := by
  rw [orderOfTwoMod_def, ← coe_unitTwoMod n hn, orderOf_units]

theorem orderOfTwoMod_pos {n : ℕ} (hn : Odd n) : 0 < orderOfTwoMod n := by
  have : NeZero n := ⟨by rintro rfl; exact Nat.not_odd_zero hn⟩
  rw [← orderOf_unitTwoMod n hn]
  exact orderOf_pos (unitTwoMod n hn)

theorem orderOfTwoMod_dvd_totient {n : ℕ} (hn : Odd n) :
    orderOfTwoMod n ∣ n.totient := by
  have : NeZero n := ⟨by rintro rfl; exact Nat.not_odd_zero hn⟩
  rw [← orderOf_unitTwoMod n hn, ← ZMod.card_units_eq_totient n]
  exact orderOf_dvd_card

theorem two_pow_orderOfTwoMod_eq_one {n : ℕ} :
    (2 : ZMod n) ^ orderOfTwoMod n = 1 :=
  pow_orderOf_eq_one (2 : ZMod n)

theorem two_pow_orderOfTwoMod_modEq_one (n : ℕ) :
    2 ^ orderOfTwoMod n ≡ 1 [MOD n] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  exact two_pow_orderOfTwoMod_eq_one

theorem orderOfTwoMod_dvd_iff {n k : ℕ} :
    orderOfTwoMod n ∣ k ↔ (2 : ZMod n) ^ k = 1 :=
  orderOf_dvd_iff_pow_eq_one

/-- A natural number `m` is a **primitive root modulo `q`** if `m` is coprime to `q` and the
multiplicative order of `m` modulo `q` equals $\varphi(q)$. -/
def IsPrimitiveRootMod (m q : ℕ) : Prop :=
  m.Coprime q ∧ orderOf (m : ZMod q) = q.totient

lemma isPrimitiveRootMod_def (m q : ℕ) :
    IsPrimitiveRootMod m q = (m.Coprime q ∧ orderOf (m : ZMod q) = q.totient) := by rfl

@[simp, grind =]
theorem isPrimitiveRootMod_iff (m q : ℕ) :
    IsPrimitiveRootMod m q ↔ m.Coprime q ∧ orderOf (m : ZMod q) = q.totient := by rfl

end UnitsAndOrder

/-! ### 4. Geometric Progressions Modulo `n` and Signed $\pm 2^{j-1}$ Blocks -/

section GeometricProgressions

/-- Definition 2.1 (`main.tex:113-114`): a set $B \subseteq \mathbb{Z}_n^{\times}$ is a
**geometric progression with ratio `l` and leader `b`** if $B \subseteq \mathbb{Z}_n^{\times}$,
$b \in \mathbb{Z}_n^{\times}$, and every element of $B$ has the form $b \cdot l^{j-1} \pmod n$. -/
def IsGeomProgMod (n : ℕ) (B : Finset (ZMod n)) (b l : ZMod n) : Prop :=
  IsUnit b ∧ (∀ x ∈ B, IsUnit x) ∧ ∀ x ∈ B, ∃ j : ℕ, x = b * l ^ j

lemma isGeomProgMod_def (n : ℕ) (B : Finset (ZMod n)) (b l : ZMod n) :
    IsGeomProgMod n B b l =
      (IsUnit b ∧ (∀ x ∈ B, IsUnit x) ∧ ∀ x ∈ B, ∃ j : ℕ, x = b * l ^ j) := by rfl

@[simp, grind =]
theorem isGeomProgMod_iff (n : ℕ) (B : Finset (ZMod n)) (b l : ZMod n) :
    IsGeomProgMod n B b l ↔
      IsUnit b ∧ (∀ x ∈ B, IsUnit x) ∧ ∀ x ∈ B, ∃ j : ℕ, x = b * l ^ j := by rfl

/-- A sign vector $\varepsilon : \mathrm{Fin}\,r \to \mathbb{Z}$ takes values in $\{1, -1\}$. -/
def IsSignedVec {r : ℕ} (ε : Fin r → ℤ) : Prop :=
  ∀ j : Fin r, ε j = 1 ∨ ε j = -1

lemma isSignedVec_def {r : ℕ} (ε : Fin r → ℤ) :
    IsSignedVec ε = ∀ j : Fin r, ε j = 1 ∨ ε j = -1 := by rfl

@[simp, grind =]
theorem isSignedVec_iff {r : ℕ} (ε : Fin r → ℤ) :
    IsSignedVec ε ↔ ∀ j : Fin r, ε j = 1 ∨ ε j = -1 := by rfl

/-- The $r$-element multiset block $B = \{b \cdot (\varepsilon_j 2^{j-1}) : 1 \le j \le r\}$ in
`ZMod n` associated to a leader `b : ZMod n` and a sign vector `ε : Fin r → ℤ`. -/
def signedPowTwoBlock (n r : ℕ) (b : ZMod n) (ε : Fin r → ℤ) : Multiset (ZMod n) :=
  (Finset.univ : Finset (Fin r)).val.map
    (fun j : Fin r ↦ b * (ε j : ZMod n) * (2 : ZMod n) ^ (j : ℕ))

lemma signedPowTwoBlock_def (n r : ℕ) (b : ZMod n) (ε : Fin r → ℤ) :
    signedPowTwoBlock n r b ε =
      (Finset.univ : Finset (Fin r)).val.map
        (fun j : Fin r ↦ b * (ε j : ZMod n) * (2 : ZMod n) ^ (j : ℕ)) := by rfl

@[simp, grind =]
theorem card_signedPowTwoBlock (n r : ℕ) (b : ZMod n) (ε : Fin r → ℤ) :
    (signedPowTwoBlock n r b ε).card = r := by
  simp [signedPowTwoBlock_def]

/-- A multiset `B : Multiset (ZMod n)` is a signed geometric progression block of length `r` with
ratio $\pm 2$ and leader `b ∈ (ZMod n)ˣ` (`main.tex:122, 126, 134`). -/
def IsSignedPowTwoMultiset (n r : ℕ) (B : Multiset (ZMod n)) (b : ZMod n) : Prop :=
  IsUnit b ∧ ∃ ε : Fin r → ℤ, IsSignedVec ε ∧ B = signedPowTwoBlock n r b ε

lemma isSignedPowTwoMultiset_def (n r : ℕ) (B : Multiset (ZMod n)) (b : ZMod n) :
    IsSignedPowTwoMultiset n r B b =
      (IsUnit b ∧ ∃ ε : Fin r → ℤ, IsSignedVec ε ∧ B = signedPowTwoBlock n r b ε) := by rfl

@[simp, grind =]
theorem isSignedPowTwoMultiset_iff (n r : ℕ) (B : Multiset (ZMod n)) (b : ZMod n) :
    IsSignedPowTwoMultiset n r B b ↔
      IsUnit b ∧ ∃ ε : Fin r → ℤ, IsSignedVec ε ∧ B = signedPowTwoBlock n r b ε := by rfl

theorem IsSignedPowTwoMultiset.card_eq {n r : ℕ} {B : Multiset (ZMod n)} {b : ZMod n}
    (h : IsSignedPowTwoMultiset n r B b) : B.card = r := by
  rcases h with ⟨_, ε, _, rfl⟩
  exact card_signedPowTwoBlock n r b ε

/-- A finite set `B : Finset (ZMod n)` is an $r$-element signed geometric progression block with
ratio $\pm 2$ and leader `b ∈ (ZMod n)ˣ` (`main.tex:122, 168`). -/
def IsSignedPowTwoFinset (n r : ℕ) (B : Finset (ZMod n)) (b : ZMod n) : Prop :=
  IsSignedPowTwoMultiset n r B.val b

lemma isSignedPowTwoFinset_def (n r : ℕ) (B : Finset (ZMod n)) (b : ZMod n) :
    IsSignedPowTwoFinset n r B b = IsSignedPowTwoMultiset n r B.val b := by rfl

@[simp, grind =]
theorem isSignedPowTwoFinset_iff (n r : ℕ) (B : Finset (ZMod n)) (b : ZMod n) :
    IsSignedPowTwoFinset n r B b ↔ IsSignedPowTwoMultiset n r B.val b := by rfl

theorem IsSignedPowTwoFinset.card_eq {n r : ℕ} {B : Finset (ZMod n)} {b : ZMod n}
    (h : IsSignedPowTwoFinset n r B b) : B.card = r :=
  IsSignedPowTwoMultiset.card_eq h

end GeometricProgressions

/-! ### 5. Folded Residue $\langle x \rangle = \min(x \bmod q, q - x \bmod q)$ -/

section FoldedResidue

/-- The folded residue $\langle x \rangle = \min\{x \bmod q, q - (x \bmod q)\}$ (`main.tex:125`). -/
def foldedResidue (q x : ℕ) : ℕ :=
  min (x % q) (q - x % q)

lemma foldedResidue_def (q x : ℕ) :
    foldedResidue q x = min (x % q) (q - x % q) := by rfl

@[simp, grind =]
theorem foldedResidue_mod (q x : ℕ) :
    foldedResidue q (x % q) = foldedResidue q x := by
  rw [foldedResidue_def, foldedResidue_def, Nat.mod_mod]

theorem foldedResidue_of_lt {q x : ℕ} (hx : x < q) :
    foldedResidue q x = min x (q - x) := by
  rw [foldedResidue_def, Nat.mod_eq_of_lt hx]

@[simp, grind =]
theorem foldedResidue_sub_self {q x : ℕ} (hx_pos : 0 < x) (hx_lt : x < q) :
    foldedResidue q (q - x) = foldedResidue q x := by
  have hlt : q - x < q := Nat.sub_lt (by omega) hx_pos
  rw [foldedResidue_of_lt hlt, foldedResidue_of_lt hx_lt, Nat.sub_sub_self (le_of_lt hx_lt),
    min_comm]

theorem foldedResidue_le_half {q : ℕ} (hq : Odd q) (x : ℕ) :
    foldedResidue q x ≤ (q - 1) / 2 := by
  rcases hq with ⟨m, rfl⟩
  rw [foldedResidue_def]
  have h1 : x % (2 * m + 1) ≤ m ∨ (2 * m + 1) - x % (2 * m + 1) ≤ m := by omega
  rcases h1 with h | h
  · exact le_trans (min_le_left _ _) (by omega)
  · exact le_trans (min_le_right _ _) (by omega)

theorem foldedResidue_pos_of_not_dvd {q x : ℕ} (hq : 0 < q) (h : ¬ q ∣ x) :
    1 ≤ foldedResidue q x := by
  rw [foldedResidue_def, le_min_iff]
  have hmod_pos : 0 < x % q := Nat.pos_of_ne_zero (fun h0 ↦ h (Nat.dvd_of_mod_eq_zero h0))
  have hmod_lt : x % q < q := Nat.mod_lt x hq
  omega

theorem coprime_foldedResidue_of_coprime {q x : ℕ} (hq : 0 < q) (h : x.Coprime q) :
    (foldedResidue q x).Coprime q := by
  have hmod : (x % q).Coprime q := by
    rw [Nat.Coprime, ← Nat.gcd_rec q x, Nat.gcd_comm]
    exact h
  rw [foldedResidue_def]
  rcases min_cases (x % q) (q - x % q) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin]
    exact hmod
  · rw [hmin]
    have hle : x % q ≤ q := le_of_lt (Nat.mod_lt x hq)
    exact (Nat.coprime_self_sub_left hle).mpr hmod

/-- As noted in `main.tex:125`, $\langle x \rangle = \langle y \rangle$ if and only if
$x \equiv \pm y \pmod q$. -/
theorem foldedResidue_eq_iff_modEq_or_neg {q x y : ℕ} (hq : 0 < q) :
    foldedResidue q x = foldedResidue q y ↔
      (x : ZMod q) = (y : ZMod q) ∨ (x : ZMod q) = -(y : ZMod q) := by
  have : NeZero q := ⟨hq.ne'⟩
  have hxl : x % q < q := Nat.mod_lt x hq
  have hyl : y % q < q := Nat.mod_lt y hq
  have hcast_eq : ((x : ZMod q) = (y : ZMod q)) ↔ x % q = y % q := by
    rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq]
  have hcast_neg : ((x : ZMod q) = -(y : ZMod q)) ↔ (x % q + y % q) % q = 0 := by
    rw [← add_eq_zero_iff_eq_neg, ← Nat.cast_add, ZMod.natCast_eq_zero_iff,
      Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  rw [hcast_eq, hcast_neg, foldedResidue_def, foldedResidue_def]
  constructor
  · intro hmin
    have hcases : x % q = y % q ∨ x % q + y % q = q := by omega
    rcases hcases with h1 | h2
    · exact Or.inl h1
    · right
      rw [h2, Nat.mod_self]
  · rintro (h1 | h2)
    · rw [h1]
    · have hsum : x % q + y % q = 0 ∨ x % q + y % q = q := by
        have hlt2 : x % q + y % q < q * 2 := by omega
        have hdvd : q ∣ x % q + y % q := Nat.dvd_of_mod_eq_zero h2
        rcases hdvd with ⟨k, hk⟩
        have hk2 : k = 0 ∨ k = 1 := by
          have hklt : k < 2 := Nat.lt_of_mul_lt_mul_left (hk ▸ hlt2)
          omega
        rcases hk2 with rfl | rfl <;> omega
      omega

/-- As observed in `main.tex:127`, for $0 \le a < q$ ($q \ge 3$), $\langle a \rangle = 1$ if and
only if $a = 1$ or $a = q - 1$. -/
theorem foldedResidue_eq_one_iff {q a : ℕ} (hq : 3 ≤ q) (ha : a < q) :
    foldedResidue q a = 1 ↔ a = 1 ∨ a = q - 1 := by
  rw [foldedResidue_of_lt ha]
  omega

/-- As observed in `main.tex:127`, for odd $q \ge 3$ and $0 \le a < q$, $\langle 2a \rangle = 1$
if and only if $a = (q - 1) / 2$ or $a = (q + 1) / 2$. -/
theorem foldedResidue_two_mul_eq_one_iff {q a : ℕ} (hq : 3 ≤ q) (hodd : Odd q) (ha : a < q) :
    foldedResidue q (2 * a) = 1 ↔ a = (q - 1) / 2 ∨ a = (q + 1) / 2 := by
  rcases hodd with ⟨m, rfl⟩
  have hm1 : 1 ≤ m := by omega
  rw [foldedResidue_def]
  by_cases hlt : 2 * a < 2 * m + 1
  · have hmod : (2 * a) % (2 * m + 1) = 2 * a := Nat.mod_eq_of_lt hlt
    rw [hmod]
    omega
  · have hlt2 : 2 * a - (2 * m + 1) < 2 * m + 1 := by omega
    have hmod : (2 * a) % (2 * m + 1) = 2 * a - (2 * m + 1) := by
      have hsplit : 2 * a = (2 * a - (2 * m + 1)) + (2 * m + 1) := by omega
      conv_lhs => rw [hsplit]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
    rw [hmod]
    omega

end FoldedResidue

end Papers.arxiv_2304_14141
