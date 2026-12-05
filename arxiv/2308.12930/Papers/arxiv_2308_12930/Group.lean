module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Wajid Mannan, "Explicit generators for the relation module in the example of Gruenberg-Linnell",
arXiv:2308.12930 (v1), https://arxiv.org/abs/2308.12930. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.GroupTheory.PresentedGroup

import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# The Gruenberg--Linnell Free Product Presentation and Group-Ring Identities

This module formalizes the group presentation and integral group-ring elements from Section 2 of
W. H. Mannan, *Explicit generators for the relation module in the example of Gruenberg--Linnell*
(`arXiv:2308.12930v1`, `\label{pres}` and `\label{gprngid}`).

For integers $r_1, \dots, r_n$, we define the presentation on $2n$ generators $a_i, b_i$ and $2n$
relators $R_i = [a_i, b_i] = a_i b_i a_i^{-1} b_i^{-1}$ and $S_i = a_i^{r_i}$, prove that the
presented group $G$ is canonically isomorphic to the free product
$\Asterisk_{i=1}^n (C_{r_i} \times \mathbb{Z})$, show that the $2n$ relators are pairwise distinct
whenever $r_i \ge 1$ for all $i$, and establish the group-ring identities in $\mathbb{Z}[G]$ for
$\Sigma_i = \sum_{j=0}^{r_i - 1} a_i^j$ and $\Gamma_i = \sum_{j=0}^{r_i - 1} j a_i^j$:
$$(1 - a_i)\Sigma_i = 0, \qquad \Sigma_i^2 = \Sigma_i r_i, \qquad
  (1 - a_i)\Gamma_i = \Sigma_i - r_i.$$

## Main declarations

* `Papers.arxiv_2308_12930.Gen`, `Papers.arxiv_2308_12930.FreeGen`,
  `Papers.arxiv_2308_12930.wordA`, `Papers.arxiv_2308_12930.wordB`:
  the $2n$-element generating alphabet $\{a_i, b_i \mid i \in \mathrm{Fin}\,n\}$ and free group $F$.
* `Papers.arxiv_2308_12930.relR`, `Papers.arxiv_2308_12930.relS`,
  `Papers.arxiv_2308_12930.RelIdx`, `Papers.arxiv_2308_12930.relWord`,
  `Papers.arxiv_2308_12930.relSet`, `Papers.arxiv_2308_12930.relWord_injective`,
  `Papers.arxiv_2308_12930.finite_relSet`, `Papers.arxiv_2308_12930.ncard_relSet`:
  the $2n$ defining relators $R_i = [a_i, b_i]$ and $S_i = a_i^{r_i}$, their distinctness for
  $r_i \ge 1$, finiteness, and exact cardinality $2n$.
* `Papers.arxiv_2308_12930.GLGroup`, `Papers.arxiv_2308_12930.elemA`,
  `Papers.arxiv_2308_12930.elemB`, `Papers.arxiv_2308_12930.elemA_pow`,
  `Papers.arxiv_2308_12930.commute_elemA_elemB`,
  `Papers.arxiv_2308_12930.FreeProdCyclicInt`,
  `Papers.arxiv_2308_12930.glGroupEquivFreeProd`:
  the presented group $G$, its generator relations, and the canonical isomorphism
  $G \simeq^* \Asterisk_{i=1}^n (C_{r_i} \times \mathbb{Z})$.
* `Papers.arxiv_2308_12930.ZG`, `Papers.arxiv_2308_12930.algA`,
  `Papers.arxiv_2308_12930.algB`, `Papers.arxiv_2308_12930.algBInv`,
  `Papers.arxiv_2308_12930.sigma`, `Papers.arxiv_2308_12930.gamma`,
  `Papers.arxiv_2308_12930.one_sub_algA_mul_sigma`, `Papers.arxiv_2308_12930.sigma_sq`,
  `Papers.arxiv_2308_12930.one_sub_algA_mul_gamma`:
  the group-ring elements $\Sigma_i, \Gamma_i \in \mathbb{Z}[G]$ and their algebraic identities.

## Source correspondence

Corresponds to `relmodule.tex` (`arXiv:2308.12930v1`):
* `\label{pres}` (lines 56–58): `Gen`, `FreeGen`, `relR`, `relS`, `relSet`, `GLGroup`,
  `FreeProdCyclicInt`, `glGroupEquivFreeProd`.
* `\label{gprngid}` (lines 59–64): `ZG`, `algA`, `algB`, `algBInv`, `sigma`, `gamma`,
  `one_sub_algA_mul_sigma`, `sigma_sq`, `one_sub_algA_mul_gamma`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators commutatorElement

namespace Papers.arxiv_2308_12930

/-! ### 1. Generating Alphabet, Relators, and Presentation -/

section Presentation

/-- The $2n$-element generating alphabet $\{a_i, b_i \mid i \in \mathrm{Fin}\,n\}$ for the free
group $F$ presenting $\Asterisk_{i=1}^n (C_{r_i} \times \mathbb{Z})$. -/
inductive Gen (n : ℕ) : Type
  /-- The $i$-th torsion-factor generator $a_i$. -/
  | a (i : Fin n)
  /-- The $i$-th infinite-cyclic generator $b_i$. -/
  | b (i : Fin n)
  deriving DecidableEq

/-- Equivalence between `Gen n` and `Fin n ⊕ Fin n`. -/
def Gen.equivSum (n : ℕ) : Gen n ≃ Fin n ⊕ Fin n where
  toFun
    | .a i => .inl i
    | .b i => .inr i
  invFun
    | .inl i => .a i
    | .inr i => .b i
  left_inv g := by cases g <;> rfl
  right_inv s := by cases s <;> rfl

/-- `Fintype` instance on `Gen n`. -/
instance instFintypeGen (n : ℕ) : Fintype (Gen n) :=
  Fintype.ofEquiv (Fin n ⊕ Fin n) (Gen.equivSum n).symm

/-- The generating alphabet `Gen n` has cardinality $2n$. -/
@[simp]
theorem Gen.fintype_card (n : ℕ) : Fintype.card (Gen n) = 2 * n := by
  rw [Fintype.card_congr (Gen.equivSum n), Fintype.card_sum, Fintype.card_fin, two_mul]

/-- The free group $F$ on the $2n$ generators `Gen n`. -/
abbrev FreeGen (n : ℕ) : Type := FreeGroup (Gen n)

/-- The free-group generator $a_i \in F$. -/
def wordA {n : ℕ} (i : Fin n) : FreeGen n := FreeGroup.of (Gen.a i)

/-- The free-group generator $b_i \in F$. -/
def wordB {n : ℕ} (i : Fin n) : FreeGen n := FreeGroup.of (Gen.b i)

/-- Definitional unfolding of `wordA`. -/
theorem wordA_def {n : ℕ} (i : Fin n) : wordA i = FreeGroup.of (Gen.a i) := (rfl)

/-- Definitional unfolding of `wordB`. -/
theorem wordB_def {n : ℕ} (i : Fin n) : wordB i = FreeGroup.of (Gen.b i) := (rfl)

/-- The commutator relator $R_i = [a_i, b_i] = a_i b_i a_i^{-1} b_i^{-1} \in F$. -/
def relR {n : ℕ} (i : Fin n) : FreeGen n := ⁅wordA i, wordB i⁆

/-- The power relator $S_i = a_i^{r_i} \in F$. -/
def relS {n : ℕ} (r : Fin n → ℕ) (i : Fin n) : FreeGen n := wordA i ^ r i

/-- Definitional unfolding of `relR`. -/
theorem relR_def {n : ℕ} (i : Fin n) : relR i = ⁅wordA i, wordB i⁆ := (rfl)

/-- Definitional unfolding of `relS`. -/
theorem relS_def {n : ℕ} (r : Fin n → ℕ) (i : Fin n) : relS r i = wordA i ^ r i := (rfl)

/-- The $2n$-element relator index type indexing $R_i$ and $S_i$ for $i \in \mathrm{Fin}\,n$. -/
inductive RelIdx (n : ℕ) : Type
  /-- Index of the $i$-th commutator relator $R_i = [a_i, b_i]$. -/
  | R (i : Fin n)
  /-- Index of the $i$-th power relator $S_i = a_i^{r_i}$. -/
  | S (i : Fin n)
  deriving DecidableEq

/-- Equivalence between `RelIdx n` and `Fin n ⊕ Fin n`. -/
def RelIdx.equivSum (n : ℕ) : RelIdx n ≃ Fin n ⊕ Fin n where
  toFun
    | .R i => .inl i
    | .S i => .inr i
  invFun
    | .inl i => .R i
    | .inr i => .S i
  left_inv x := by cases x <;> rfl
  right_inv s := by cases s <;> rfl

/-- `Fintype` instance on `RelIdx n`. -/
instance instFintypeRelIdx (n : ℕ) : Fintype (RelIdx n) :=
  Fintype.ofEquiv (Fin n ⊕ Fin n) (RelIdx.equivSum n).symm

/-- `RelIdx n` has cardinality $2n$. -/
@[simp]
theorem RelIdx.fintype_card (n : ℕ) : Fintype.card (RelIdx n) = 2 * n := by
  rw [Fintype.card_congr (RelIdx.equivSum n), Fintype.card_sum, Fintype.card_fin, two_mul]

/-- The relator word map sending `RelIdx.R i ↦ R_i` and `RelIdx.S i ↦ S_i`. -/
def relWord {n : ℕ} (r : Fin n → ℕ) : RelIdx n → FreeGen n
  | .R i => relR i
  | .S i => relS r i

@[simp]
theorem relWord_R {n : ℕ} (r : Fin n → ℕ) (i : Fin n) : relWord r (.R i) = relR i := (rfl)

@[simp]
theorem relWord_S {n : ℕ} (r : Fin n → ℕ) (i : Fin n) : relWord r (.S i) = relS r i := (rfl)

/-- The set of defining relators $\{R_i, S_i \mid i \in \mathrm{Fin}\,n\} \subseteq F$. -/
def relSet {n : ℕ} (r : Fin n → ℕ) : Set (FreeGen n) := Set.range (relWord r)

/-- Definitional unfolding of `relSet`. -/
theorem relSet_def {n : ℕ} (r : Fin n → ℕ) : relSet r = Set.range (relWord r) := (rfl)

/-- `relR i` belongs to `relSet r`. -/
theorem relR_mem_relSet {n : ℕ} (r : Fin n → ℕ) (i : Fin n) : relR i ∈ relSet r :=
  ⟨.R i, rfl⟩

/-- `relS r i` belongs to `relSet r`. -/
theorem relS_mem_relSet {n : ℕ} (r : Fin n → ℕ) (i : Fin n) : relS r i ∈ relSet r :=
  ⟨.S i, rfl⟩

/-- The defining relator set `relSet r` is finite for every `r : Fin n → ℕ`. -/
theorem finite_relSet {n : ℕ} (r : Fin n → ℕ) : (relSet r).Finite :=
  Set.finite_range (relWord r)

/-- Projection homomorphism $F \to \mathbb{Z}$ counting the exponent sum of $a_i$. -/
private def projA {n : ℕ} (i : Fin n) : FreeGen n →* Multiplicative ℤ :=
  FreeGroup.lift fun g ↦ match g with
    | .a j => if j = i then Multiplicative.ofAdd (1 : ℤ) else 1
    | .b _ => 1

private lemma projA_relR {n : ℕ} (i j : Fin n) : projA i (relR j) = 1 := by
  simp [projA, relR_def, commutatorElement_def]

private lemma projA_relS {n : ℕ} (r : Fin n → ℕ) (i j : Fin n) :
    projA i (relS r j) = if j = i then Multiplicative.ofAdd (r j : ℤ) else 1 := by
  rw [relS_def, wordA_def, map_pow, projA, FreeGroup.lift_apply_of]
  dsimp only
  split_ifs
  · rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one]
  · rw [one_pow]

/-- Projection homomorphism $F \to F_2$ retaining only the pair $(a_i, b_i)$. -/
private def projPair {n : ℕ} (i : Fin n) : FreeGen n →* FreeGroup Bool :=
  FreeGroup.lift fun g ↦ match g with
    | .a j => if j = i then FreeGroup.of false else 1
    | .b j => if j = i then FreeGroup.of true else 1

private lemma commutator_freeGroup_bool_ne_one :
    ⁅FreeGroup.of false, FreeGroup.of true⁆ ≠ (1 : FreeGroup Bool) := by
  intro h
  let f : FreeGroup Bool →* Equiv.Perm (Fin 3) :=
    FreeGroup.lift fun b ↦ if b then Equiv.swap 1 2 else Equiv.swap 0 1
  have hf := congrArg f h
  rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv, map_one] at hf
  simp only [f, FreeGroup.lift_apply_of, Bool.false_eq_true, ↓reduceIte] at hf
  revert hf
  decide

/-- When $r_i \ge 1$ for every $i$, all $2n$ relators $R_i, S_i$ are pairwise distinct in $F$. -/
theorem relWord_injective {n : ℕ} {r : Fin n → ℕ} (hr : ∀ i, 1 ≤ r i) :
    Function.Injective (relWord r) := by
  intro x y hxy
  cases x with
  | R i =>
    cases y with
    | R j =>
      congr 1
      by_contra hij
      simp only [relWord_R] at hxy
      have h := congrArg (projPair i) hxy
      have hi : projPair i (relR i) = ⁅FreeGroup.of false, FreeGroup.of true⁆ := by
        simp [projPair, relR_def, wordA_def, wordB_def, commutatorElement_def]
      have hj : projPair i (relR j) = 1 := by
        have hji : j ≠ i := Ne.symm hij
        simp [projPair, relR_def, wordA_def, wordB_def, commutatorElement_def, hji]
      rw [hi, hj] at h
      exact commutator_freeGroup_bool_ne_one h
    | S j =>
      exfalso
      simp only [relWord_R, relWord_S] at hxy
      have h := congrArg (projA j) hxy
      rw [projA_relR, projA_relS, ite_eq_left rfl] at h
      have h0 : (r j : ℤ) = 0 := Multiplicative.ofAdd.injective h.symm
      have := hr j
      omega
  | S i =>
    cases y with
    | R j =>
      exfalso
      simp only [relWord_R, relWord_S] at hxy
      have h := congrArg (projA i) hxy
      rw [projA_relS, ite_eq_left rfl, projA_relR] at h
      have h0 : (r i : ℤ) = 0 := Multiplicative.ofAdd.injective h
      have := hr i
      omega
    | S j =>
      congr 1
      by_contra hij
      simp only [relWord_S] at hxy
      have h := congrArg (projA i) hxy
      rw [projA_relS, ite_eq_left rfl, projA_relS, ite_eq_right (Ne.symm hij)] at h
      have h0 : (r i : ℤ) = 0 := Multiplicative.ofAdd.injective h
      have := hr i
      omega

/-- When $r_i \ge 1$ for all $i$, the relator set `relSet r` has exact cardinality $2n$. -/
theorem ncard_relSet {n : ℕ} {r : Fin n → ℕ} (hr : ∀ i, 1 ≤ r i) :
    (relSet r).ncard = 2 * n := by
  rw [relSet_def, Set.ncard_range_of_injective (relWord_injective hr), Nat.card_eq_fintype_card,
    RelIdx.fintype_card]

/-- Equivalence between `RelIdx n` and the subtype `relSet r` when $r_i \ge 1$ for all $i$. -/
noncomputable def relIdxEquivRelSet {n : ℕ} {r : Fin n → ℕ} (hr : ∀ i, 1 ≤ r i) :
    RelIdx n ≃ relSet r :=
  Equiv.ofBijective (fun idx ↦ ⟨relWord r idx, ⟨idx, rfl⟩⟩)
    ⟨fun _ _ h ↦ relWord_injective hr (congrArg Subtype.val h),
     fun ⟨_, idx, h⟩ ↦ ⟨idx, Subtype.ext h⟩⟩

@[simp]
theorem relIdxEquivRelSet_apply {n : ℕ} {r : Fin n → ℕ} (hr : ∀ i, 1 ≤ r i) (idx : RelIdx n) :
    (relIdxEquivRelSet hr idx : FreeGen n) = relWord r idx := (rfl)

/-- The presented group $G = \langle a_i, b_i \mid R_i, S_i \rangle$. -/
abbrev GLGroup {n : ℕ} (r : Fin n → ℕ) : Type := PresentedGroup (relSet r)

/-- The generator $a_i \in G$. -/
def elemA {n : ℕ} (r : Fin n → ℕ) (i : Fin n) : GLGroup r := PresentedGroup.of (Gen.a i)

/-- The generator $b_i \in G$. -/
def elemB {n : ℕ} (r : Fin n → ℕ) (i : Fin n) : GLGroup r := PresentedGroup.of (Gen.b i)

/-- Definitional unfolding of `elemA`. -/
theorem elemA_def {n : ℕ} (r : Fin n → ℕ) (i : Fin n) :
    elemA r i = PresentedGroup.of (Gen.a i) := (rfl)

/-- Definitional unfolding of `elemB`. -/
theorem elemB_def {n : ℕ} (r : Fin n → ℕ) (i : Fin n) :
    elemB r i = PresentedGroup.of (Gen.b i) := (rfl)

/-- The relation $a_i^{r_i} = 1$ in $G$. -/
@[simp]
theorem elemA_pow {n : ℕ} (r : Fin n → ℕ) (i : Fin n) : elemA r i ^ r i = 1 := by
  have h := PresentedGroup.one_of_mem (relS_mem_relSet r i)
  rw [relS_def, map_pow] at h
  exact h

/-- The commutation relation $a_i b_i = b_i a_i$ in $G$. -/
theorem commute_elemA_elemB {n : ℕ} (r : Fin n → ℕ) (i : Fin n) :
    Commute (elemA r i) (elemB r i) := by
  have h := PresentedGroup.one_of_mem (relR_mem_relSet r i)
  rw [relR_def, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv] at h
  change elemA r i * elemB r i * (elemA r i)⁻¹ * (elemB r i)⁻¹ = 1 at h
  change elemA r i * elemB r i = elemB r i * elemA r i
  calc
    elemA r i * elemB r i
      = (elemA r i * elemB r i * (elemA r i)⁻¹ * (elemB r i)⁻¹) * (elemB r i * elemA r i) := by
          group
    _ = 1 * (elemB r i * elemA r i) := by rw [h]
    _ = elemB r i * elemA r i := one_mul _

end Presentation

/-! ### 2. Canonical Isomorphism with $\Asterisk_{i=1}^n (C_{r_i} \times \mathbb{Z})$ -/

section FreeProductIso

/-- The free product $\Asterisk_{i=1}^n (C_{r_i} \times \mathbb{Z})$. -/
abbrev FreeProdCyclicInt {n : ℕ} (r : Fin n → ℕ) : Type :=
  Monoid.CoprodI (fun i : Fin n ↦ Multiplicative (ZMod (r i)) × Multiplicative ℤ)

/-- Forward homomorphism $G \to \Asterisk_{i=1}^n (C_{r_i} \times \mathbb{Z})$. -/
private def glToFreeProd {n : ℕ} (r : Fin n → ℕ) : GLGroup r →* FreeProdCyclicInt r :=
  PresentedGroup.toGroup
    (f := fun g ↦ match g with
      | .a i => Monoid.CoprodI.of (Multiplicative.ofAdd (1 : ZMod (r i)), (1 : Multiplicative ℤ))
      | .b i => Monoid.CoprodI.of ((1 : Multiplicative (ZMod (r i))), Multiplicative.ofAdd (1 : ℤ)))
    (by
      rintro _ ⟨idx, rfl⟩
      cases idx with
      | R i =>
        simp only [relWord_R, relR_def, wordA_def, wordB_def, commutatorElement_def, map_mul,
          map_inv, FreeGroup.lift_apply_of]
        rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
        have hcomm :
            ((Multiplicative.ofAdd (1 : ZMod (r i)), (1 : Multiplicative ℤ)) *
                ((1 : Multiplicative (ZMod (r i))), Multiplicative.ofAdd (1 : ℤ)) *
                (Multiplicative.ofAdd (1 : ZMod (r i)), (1 : Multiplicative ℤ))⁻¹ *
                ((1 : Multiplicative (ZMod (r i))), Multiplicative.ofAdd (1 : ℤ))⁻¹) = 1 := by
          ext <;> simp
        rw [hcomm, map_one]
      | S i =>
        simp only [relWord_S, relS_def, wordA_def, map_pow, FreeGroup.lift_apply_of]
        rw [← map_pow]
        have hpow :
            (Multiplicative.ofAdd (1 : ZMod (r i)), (1 : Multiplicative ℤ)) ^ r i = 1 := by
          ext
          · simp [← ofAdd_nsmul]
          · simp
        rw [hpow, map_one])

/-- Component homomorphism $C_{r_i} \to G$ sending the generator $1 \in \mathbb{Z}/r_i\mathbb{Z}$
to $a_i$. -/
private def cyclicToGL {n : ℕ} (r : Fin n → ℕ) (i : Fin n) :
    Multiplicative (ZMod (r i)) →* GLGroup r :=
  let h : ZMod (r i) →+ Additive (GLGroup r) :=
    ZMod.lift (r i)
      ⟨{ toFun := fun k ↦ Additive.ofMul (elemA r i ^ k)
         map_zero' := by simp
         map_add' := fun j k ↦ by rw [zpow_add, ofMul_mul] },
       by
         change Additive.ofMul (elemA r i ^ (r i : ℤ)) = 0
         rw [zpow_natCast, elemA_pow, ofMul_one]⟩
  { toFun := fun c ↦ Additive.toMul (h (Multiplicative.toAdd c))
    map_one' := by simp
    map_mul' := fun c₁ c₂ ↦ by simp [toMul_add] }

private lemma cyclicToGL_ofAdd_intCast {n : ℕ} (r : Fin n → ℕ) (i : Fin n) (m : ℤ) :
    cyclicToGL r i (Multiplicative.ofAdd (m : ZMod (r i))) = elemA r i ^ m := by
  change Additive.toMul (ZMod.lift (r i) _ (m : ZMod (r i))) = elemA r i ^ m
  rw [ZMod.lift_coe]
  rfl

private lemma cyclicToGL_ofAdd_one {n : ℕ} (r : Fin n → ℕ) (i : Fin n) :
    cyclicToGL r i (Multiplicative.ofAdd (1 : ZMod (r i))) = elemA r i := by
  have h := cyclicToGL_ofAdd_intCast r i 1
  simpa using h

private lemma commute_cyclicToGL_zpow {n : ℕ} (r : Fin n → ℕ) (i : Fin n)
    (c : Multiplicative (ZMod (r i))) (k : ℤ) :
    Commute (cyclicToGL r i c) (elemB r i ^ k) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, Multiplicative.ofAdd (m : ZMod (r i)) = c := by
    obtain ⟨m, hm⟩ := ZMod.intCast_surjective (Multiplicative.toAdd c)
    exact ⟨m, by rw [hm, ofAdd_toAdd]⟩
  rw [cyclicToGL_ofAdd_intCast]
  exact (commute_elemA_elemB r i).zpow_zpow m k

/-- Component homomorphism $C_{r_i} \times \mathbb{Z} \to G$ sending the generators to
$(a_i, b_i)$. -/
private def factorToGL {n : ℕ} (r : Fin n → ℕ) (i : Fin n) :
    Multiplicative (ZMod (r i)) × Multiplicative ℤ →* GLGroup r where
  toFun p := cyclicToGL r i p.1 * elemB r i ^ (Multiplicative.toAdd p.2)
  map_one' := by simp
  map_mul' p q := by
    change cyclicToGL r i (p.1 * q.1) * elemB r i ^ (Multiplicative.toAdd (p.2 * q.2)) =
      (cyclicToGL r i p.1 * elemB r i ^ Multiplicative.toAdd p.2) *
        (cyclicToGL r i q.1 * elemB r i ^ Multiplicative.toAdd q.2)
    rw [map_mul, toAdd_mul, zpow_add, mul_assoc, mul_assoc]
    congr 1
    rw [← mul_assoc (cyclicToGL r i q.1), (commute_cyclicToGL_zpow r i q.1 _).eq, mul_assoc]

/-- Inverse homomorphism $\Asterisk_{i=1}^n (C_{r_i} \times \mathbb{Z}) \to G$. -/
private def freeProdToGL {n : ℕ} (r : Fin n → ℕ) : FreeProdCyclicInt r →* GLGroup r :=
  Monoid.CoprodI.lift (factorToGL r)

/-- Canonical free-product isomorphism
$G = \langle a_i, b_i \mid [a_i, b_i], a_i^{r_i} \rangle \simeq^*
\Asterisk_{i=1}^n (C_{r_i} \times \mathbb{Z})$. -/
def glGroupEquivFreeProd {n : ℕ} (r : Fin n → ℕ) : GLGroup r ≃* FreeProdCyclicInt r :=
  MonoidHom.toMulEquiv (glToFreeProd r) (freeProdToGL r)
    (by
      apply QuotientGroup.monoidHom_ext
      apply FreeGroup.ext_hom
      intro g
      change freeProdToGL r (glToFreeProd r (PresentedGroup.of g)) = PresentedGroup.of g
      cases g with
      | a i =>
        rw [glToFreeProd, PresentedGroup.toGroup.of]
        change factorToGL r i (Multiplicative.ofAdd (1 : ZMod (r i)), (1 : Multiplicative ℤ)) =
          elemA r i
        simp [factorToGL, cyclicToGL_ofAdd_one]
      | b i =>
        rw [glToFreeProd, PresentedGroup.toGroup.of]
        change factorToGL r i ((1 : Multiplicative (ZMod (r i))), Multiplicative.ofAdd (1 : ℤ)) =
          elemB r i
        simp [factorToGL])
    (by
      apply Monoid.CoprodI.ext_hom
      intro i
      ext p
      rcases p with ⟨c, z⟩
      obtain ⟨m, rfl⟩ : ∃ m : ℤ, Multiplicative.ofAdd (m : ZMod (r i)) = c := by
        obtain ⟨m, hm⟩ := ZMod.intCast_surjective (Multiplicative.toAdd c)
        exact ⟨m, by rw [hm, ofAdd_toAdd]⟩
      obtain ⟨k, rfl⟩ : ∃ k : ℤ, Multiplicative.ofAdd k = z := ⟨Multiplicative.toAdd z, rfl⟩
      have hprod :
          (Multiplicative.ofAdd (m : ZMod (r i)), Multiplicative.ofAdd k) =
            (Multiplicative.ofAdd (1 : ZMod (r i)), (1 : Multiplicative ℤ)) ^ m *
              ((1 : Multiplicative (ZMod (r i))), Multiplicative.ofAdd (1 : ℤ)) ^ k := by
        ext
        · simp [← ofAdd_zsmul]
        · simp [← ofAdd_zsmul]
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, freeProdToGL, Monoid.CoprodI.lift_of]
      change glToFreeProd r (cyclicToGL r i (Multiplicative.ofAdd (m : ZMod (r i))) *
        elemB r i ^ k) = _
      rw [cyclicToGL_ofAdd_intCast, map_mul, map_zpow, map_zpow, hprod, map_mul, map_zpow,
        map_zpow]
      rfl)

@[simp]
theorem glGroupEquivFreeProd_elemA {n : ℕ} (r : Fin n → ℕ) (i : Fin n) :
    glGroupEquivFreeProd r (elemA r i) =
      Monoid.CoprodI.of (M := fun j ↦ Multiplicative (ZMod (r j)) × Multiplicative ℤ)
        (Multiplicative.ofAdd (1 : ZMod (r i)), (1 : Multiplicative ℤ)) := by
  change glToFreeProd r (PresentedGroup.of (Gen.a i)) = _
  rw [glToFreeProd, PresentedGroup.toGroup.of]

@[simp]
theorem glGroupEquivFreeProd_elemB {n : ℕ} (r : Fin n → ℕ) (i : Fin n) :
    glGroupEquivFreeProd r (elemB r i) =
      Monoid.CoprodI.of (M := fun j ↦ Multiplicative (ZMod (r j)) × Multiplicative ℤ)
        ((1 : Multiplicative (ZMod (r i))), Multiplicative.ofAdd (1 : ℤ)) := by
  change glToFreeProd r (PresentedGroup.of (Gen.b i)) = _
  rw [glToFreeProd, PresentedGroup.toGroup.of]

end FreeProductIso

/-! ### 3. Integral Group Ring $\mathbb{Z}[G]$ and Identities -/

section GroupRing

/-- The integral group ring $\mathbb{Z}[G]$ of `GLGroup r`. -/
abbrev ZG {n : ℕ} (r : Fin n → ℕ) : Type := MonoidAlgebra ℤ (GLGroup r)

/-- The group-ring element $a_i \in \mathbb{Z}[G]$. -/
noncomputable def algA {n : ℕ} (r : Fin n → ℕ) (i : Fin n) : ZG r :=
  MonoidAlgebra.single (elemA r i) 1

/-- The group-ring element $b_i \in \mathbb{Z}[G]$. -/
noncomputable def algB {n : ℕ} (r : Fin n → ℕ) (i : Fin n) : ZG r :=
  MonoidAlgebra.single (elemB r i) 1

/-- The group-ring element $b_i^{-1} \in \mathbb{Z}[G]$. -/
noncomputable def algBInv {n : ℕ} (r : Fin n → ℕ) (i : Fin n) : ZG r :=
  MonoidAlgebra.single (elemB r i)⁻¹ 1

/-- Definitional unfolding of `algA`. -/
theorem algA_def {n : ℕ} (r : Fin n → ℕ) (i : Fin n) :
    algA r i = MonoidAlgebra.single (elemA r i) 1 := (rfl)

/-- Definitional unfolding of `algB`. -/
theorem algB_def {n : ℕ} (r : Fin n → ℕ) (i : Fin n) :
    algB r i = MonoidAlgebra.single (elemB r i) 1 := (rfl)

/-- Definitional unfolding of `algBInv`. -/
theorem algBInv_def {n : ℕ} (r : Fin n → ℕ) (i : Fin n) :
    algBInv r i = MonoidAlgebra.single (elemB r i)⁻¹ 1 := (rfl)

/-- Powers of `algA r i` correspond to powers of `elemA r i`. -/
@[simp]
theorem algA_pow {n : ℕ} (r : Fin n → ℕ) (i : Fin n) (k : ℕ) :
    algA r i ^ k = MonoidAlgebra.single (elemA r i ^ k) 1 := by
  induction k with
  | zero => simp [MonoidAlgebra.one_def]
  | succ k ih => rw [pow_succ, ih, algA_def, MonoidAlgebra.single_mul_single, one_mul, pow_succ]

/-- The power relation $a_i^{r_i} = 1$ in $\mathbb{Z}[G]$. -/
theorem algA_pow_r {n : ℕ} (r : Fin n → ℕ) (i : Fin n) : algA r i ^ r i = 1 := by
  rw [algA_pow, elemA_pow, MonoidAlgebra.one_def]

/-- `algA r i` commutes with `algBInv r i` in $\mathbb{Z}[G]$. -/
theorem commute_algA_algBInv {n : ℕ} (r : Fin n → ℕ) (i : Fin n) :
    Commute (algA r i) (algBInv r i) := by
  change algA r i * algBInv r i = algBInv r i * algA r i
  rw [algA_def, algBInv_def, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
    one_mul, (commute_elemA_elemB r i).inv_right.eq]

/-- The norm element $\Sigma_i = \sum_{j=0}^{r_i - 1} a_i^j \in \mathbb{Z}[G]$. -/
noncomputable def sigma {n : ℕ} (r : Fin n → ℕ) (i : Fin n) : ZG r :=
  ∑ j ∈ Finset.range (r i), algA r i ^ j

/-- The derivative-like sum $\Gamma_i = \sum_{j=0}^{r_i - 1} j a_i^j \in \mathbb{Z}[G]$. -/
noncomputable def gamma {n : ℕ} (r : Fin n → ℕ) (i : Fin n) : ZG r :=
  ∑ j ∈ Finset.range (r i), (j : ZG r) * algA r i ^ j

/-- Definitional unfolding of `sigma`. -/
theorem sigma_def {n : ℕ} (r : Fin n → ℕ) (i : Fin n) :
    sigma r i = ∑ j ∈ Finset.range (r i), algA r i ^ j := (rfl)

/-- Definitional unfolding of `gamma`. -/
theorem gamma_def {n : ℕ} (r : Fin n → ℕ) (i : Fin n) :
    gamma r i = ∑ j ∈ Finset.range (r i), (j : ZG r) * algA r i ^ j := (rfl)

/-- Group-ring identity $(1 - a_i)\Sigma_i = 0$ in $\mathbb{Z}[G]$. -/
@[simp]
theorem one_sub_algA_mul_sigma {n : ℕ} (r : Fin n → ℕ) (i : Fin n) :
    (1 - algA r i) * sigma r i = 0 := by
  rw [sigma_def, sub_mul, one_mul, Finset.mul_sum]
  have hshift :
      ∑ j ∈ Finset.range (r i), algA r i * algA r i ^ j =
        ∑ j ∈ Finset.range (r i), algA r i ^ (j + 1) :=
    Finset.sum_congr rfl fun j _ ↦ (pow_succ' (algA r i) j).symm
  rw [hshift]
  rcases Nat.eq_zero_or_pos (r i) with hr0 | hrpos
  · simp [hr0]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hrpos.ne'
    have hm' : r i = m + 1 := hm
    have h1 : ∑ j ∈ Finset.range (m + 1), algA r i ^ j =
        1 + ∑ j ∈ Finset.range m, algA r i ^ (j + 1) := by
      rw [Finset.sum_range_succ', pow_zero, add_comm]
    have h2 : ∑ j ∈ Finset.range (m + 1), algA r i ^ (j + 1) =
        (∑ j ∈ Finset.range m, algA r i ^ (j + 1)) + algA r i ^ (m + 1) :=
      Finset.sum_range_succ _ m
    rw [hm', h1, h2, ← hm', algA_pow_r]
    abel

/-- Right-multiplication form of $(1 - a_i)\Sigma_i = 0$: $\Sigma_i (1 - a_i) = 0$. -/
@[simp]
theorem sigma_mul_one_sub_algA {n : ℕ} (r : Fin n → ℕ) (i : Fin n) :
    sigma r i * (1 - algA r i) = 0 := by
  have hcomm : Commute (1 - algA r i) (sigma r i) := by
    rw [sigma_def]
    exact Commute.sum_right _ _ _ fun j _ ↦
      (Commute.one_left _).sub_left (Commute.pow_right (Commute.refl _) j)
  rw [← hcomm.eq, one_sub_algA_mul_sigma]

/-- Absorbing law $a_i^k \Sigma_i = \Sigma_i$ in $\mathbb{Z}[G]$. -/
theorem algA_pow_mul_sigma {n : ℕ} (r : Fin n → ℕ) (i : Fin n) (k : ℕ) :
    algA r i ^ k * sigma r i = sigma r i := by
  have ha : algA r i * sigma r i = sigma r i := by
    have h := one_sub_algA_mul_sigma r i
    rw [sub_mul, one_mul, sub_eq_zero] at h
    exact h.symm
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, ih, ha]

/-- Group-ring identity $\Sigma_i^2 = \Sigma_i r_i$ in $\mathbb{Z}[G]$. -/
theorem sigma_sq {n : ℕ} (r : Fin n → ℕ) (i : Fin n) :
    sigma r i * sigma r i = sigma r i * (r i : ZG r) := by
  have h1 : sigma r i * sigma r i = ∑ j ∈ Finset.range (r i), algA r i ^ j * sigma r i := by
    rw [sigma_def, Finset.sum_mul]
  rw [h1]
  have hterm : ∑ j ∈ Finset.range (r i), algA r i ^ j * sigma r i =
      ∑ _j ∈ Finset.range (r i), sigma r i :=
    Finset.sum_congr rfl fun j _ ↦ algA_pow_mul_sigma r i j
  rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    (Nat.commute_cast (sigma r i) (r i)).symm.eq]

/-- Group-ring identity $(1 - a_i)\Gamma_i = \Sigma_i - r_i$ in $\mathbb{Z}[G]$. -/
theorem one_sub_algA_mul_gamma {n : ℕ} (r : Fin n → ℕ) (i : Fin n) :
    (1 - algA r i) * gamma r i = sigma r i - (r i : ZG r) := by
  rcases Nat.eq_zero_or_pos (r i) with hr0 | hrpos
  · simp [sigma_def, gamma_def, hr0]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hrpos.ne'
    have hm' : r i = m + 1 := hm
    have hcomm_nat : ∀ k : ℕ, algA r i * (k : ZG r) = (k : ZG r) * algA r i :=
      fun k ↦ (Nat.commute_cast (algA r i) k).eq
    rw [gamma_def, sub_mul, one_mul, Finset.mul_sum]
    have hshift :
        ∑ j ∈ Finset.range (r i), algA r i * ((j : ZG r) * algA r i ^ j) =
          ∑ j ∈ Finset.range (r i), (j : ZG r) * algA r i ^ (j + 1) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc, hcomm_nat j, mul_assoc, ← pow_succ']
    rw [hshift, hm', Finset.sum_range_succ' (fun j ↦ (j : ZG r) * algA r i ^ j) m,
      Finset.sum_range_succ (fun j ↦ (j : ZG r) * algA r i ^ (j + 1)) m]
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one]
    have hsplit :
        ∑ j ∈ Finset.range m, ((j : ZG r) + 1) * algA r i ^ (j + 1) =
          (∑ j ∈ Finset.range m, (j : ZG r) * algA r i ^ (j + 1)) +
            ∑ j ∈ Finset.range m, algA r i ^ (j + 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [add_mul, one_mul]
    rw [hsplit]
    have hdiff :
        (∑ j ∈ Finset.range m, (j : ZG r) * algA r i ^ (j + 1)) +
            (∑ j ∈ Finset.range m, algA r i ^ (j + 1)) -
          ((∑ j ∈ Finset.range m, (j : ZG r) * algA r i ^ (j + 1)) +
            (m : ZG r) * algA r i ^ (m + 1)) =
        (∑ j ∈ Finset.range m, algA r i ^ (j + 1)) - (m : ZG r) * algA r i ^ (m + 1) := by
      abel
    rw [hdiff, ← hm', algA_pow_r, mul_one, sigma_def, hm', Finset.sum_range_succ', pow_zero]
    abel

/-- Commutativity of `1 - algA r i` with `gamma r i` in $\mathbb{Z}[G]$. -/
theorem commute_one_sub_algA_gamma {n : ℕ} (r : Fin n → ℕ) (i : Fin n) :
    Commute (1 - algA r i) (gamma r i) := by
  rw [gamma_def]
  exact Commute.sum_right _ _ _ fun j _ ↦
    (Nat.commute_cast (1 - algA r i) j).mul_right
      ((Commute.one_left _).sub_left (Commute.pow_right (Commute.refl _) j))

/-- Commutativity of `1 - algA r i` with `1 - algBInv r i` in $\mathbb{Z}[G]$. -/
theorem commute_one_sub_algA_one_sub_algBInv {n : ℕ} (r : Fin n → ℕ) (i : Fin n) :
    Commute (1 - algA r i) (1 - algBInv r i) :=
  (Commute.one_right _).sub_right
    ((Commute.one_left _).sub_left (commute_algA_algBInv r i))

/-- Commutativity of `1 - algA r i` with `sigma r i - r_i` in $\mathbb{Z}[G]$. -/
theorem commute_one_sub_algA_sigma_sub_r {n : ℕ} (r : Fin n → ℕ) (i : Fin n) :
    Commute (1 - algA r i) (sigma r i - (r i : ZG r)) := by
  have h1 : Commute (1 - algA r i) (sigma r i) := by
    rw [sigma_def]
    exact Commute.sum_right _ _ _ fun j _ ↦
      (Commute.one_left _).sub_left (Commute.pow_right (Commute.refl _) j)
  exact h1.sub_right (Nat.commute_cast (1 - algA r i) (r i))

end GroupRing

end Papers.arxiv_2308_12930

end
