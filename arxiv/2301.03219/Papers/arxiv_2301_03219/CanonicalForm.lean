module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Krylov, Askar Tuganbaev, "Formal
   Matrix Rings: Isomorphism Problem", arXiv:2301.03219v1, https://arxiv.org/abs/2301.03219v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_03219.FactorSystem

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Prod.Lex.Basic

/-!
# Canonical Block Form of Principal Factor Matrices and Binary Factor Systems

This module formalizes the block reduction of principal factor matrices $S = (s_{iji})$ and
binary $(s1)$-factor systems from Section 2 (, lines 86–129) of
P. A. Krylov and A. A. Tuganbaev, *Formal Matrix Rings: Isomorphism Problem*
(`arXiv:2301.03219v1`), under standard Lean axioms.

## Main declarations

- `FactorSystem.IsNonUnitOrOne`: predicate that every factor $s_{ijk}$ is either non-invertible
  or equal to `1`.
- `Xor3`: mutually exclusive disjunction of three propositions (exact trichotomy).
- `FactorSystem.eq_one_of_eq_one_of_eq_one`, `FactorSystem.principal_triple_trichotomy`:
  Lemma 2.1, showing that if two of $(s_{iji}, s_{iki}, s_{jkj})$ equal `1` then all three equal
  `1`, and for pairwise distinct $i, j, k$ the triple satisfies uniquely one of three conditions.
- `FactorSystem.principalRel`, `FactorSystem.principalRel_equivalence`,
  `FactorSystem.principalSetoid`: Lemma 2.2, showing $i \sim j \iff s_{iji} = 1$ is an
  equivalence relation.
- `FactorSystem.exists_perm_blockForm`: Lemma 2.3, constructing a permutation $\tau$ and a
  monotone surjective block assignment $b : \mathrm{Fin}\,n \to \mathrm{Fin}\,k$
  grouping $\sim$-classes into contiguous diagonal blocks of `1`s with non-invertible entries
  off the diagonal blocks.
- `FactorSystem.IsBinary`, `IsBlockCanonicalForm`, `FactorSystem.exists_perm_canonicalForm`:
  binary $(s1)$-factor systems and reduction of their principal factor matrices to canonical
  block form when $s$ is non-invertible.
- `SameCanonicalForm`, `SameCanonicalForm.refl`, `SameCanonicalForm.symm`,
  `SameCanonicalForm.trans`, `sameCanonicalForm_iff_exists_blockEquiv`: Remark 2.4, showing that
  two matrices in canonical block form have the same canonical form if and only if there is a
  bijection between their block index sets preserving block sizes.
- `FactorSystem.IsBinary.s_eq_one_of_same_block`,
  `FactorSystem.IsBinary.s_eq_s_of_outer_eq_inner_ne`,
  `FactorSystem.IsBinary.eq_of_same_block_map_of_card_le_two`: reconstruction lemmas for
  $(s1)$-factor systems from their canonical block partition.

## Source correspondence

- `main.tex`:
  - Lemma 2.1 (lines 88–99): `FactorSystem.IsNonUnitOrOne`,
    `FactorSystem.eq_one_of_eq_one_of_eq_one`, `FactorSystem.principal_triple_trichotomy`.
  - Lemma 2.2 (lines 101–103): `FactorSystem.principalRel`,
    `FactorSystem.principalRel_equivalence`, `FactorSystem.principalSetoid`.
  - Lemma 2.3 (lines 105–109): `FactorSystem.exists_perm_blockForm`.
  - Binary $(s1)$-systems and canonical form (lines 119–127): `FactorSystem.IsBinary`,
    `IsBlockCanonicalForm`, `FactorSystem.exists_perm_canonicalForm`,
    `FactorSystem.IsBinary.eq_of_same_block_map_of_card_le_two`.
  - Remark 2.4 (line 128): `SameCanonicalForm`, `sameCanonicalForm_iff_exists_blockEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_03219

open scoped Matrix

universe u v

/-! ### 1. Exact Three-Way Disjunction -/

/-- Mutually exclusive disjunction of three propositions: uniquely one of `P`, `Q`, `R` holds. -/
def Xor3 (P Q R : Prop) : Prop :=
  (P ∧ ¬ Q ∧ ¬ R) ∨ (¬ P ∧ Q ∧ ¬ R) ∨ (¬ P ∧ ¬ Q ∧ R)

/-- Unfolding definition of `Xor3`. -/
theorem xor3_def (P Q R : Prop) :
    Xor3 P Q R ↔ (P ∧ ¬ Q ∧ ¬ R) ∨ (¬ P ∧ Q ∧ ¬ R) ∨ (¬ P ∧ ¬ Q ∧ R) :=
  Iff.rfl

/-- Simplification characterization of `Xor3`. -/
@[simp]
theorem xor3_iff (P Q R : Prop) :
    Xor3 P Q R ↔ (P ∧ ¬ Q ∧ ¬ R) ∨ (¬ P ∧ Q ∧ ¬ R) ∨ (¬ P ∧ ¬ Q ∧ R) :=
  Iff.rfl

/-- Construct `Xor3 P Q R` from coverage `P ∨ Q ∨ R` and pairwise mutual exclusivity. -/
theorem Xor3.of_or_of_pairwise_not {P Q R : Prop}
    (hor : P ∨ Q ∨ R) (hpq : P → ¬ Q) (hpr : P → ¬ R) (hqr : Q → ¬ R) :
    Xor3 P Q R := by
  rcases hor with hp | hq | hr
  · exact Or.inl ⟨hp, hpq hp, hpr hp⟩
  · exact Or.inr (Or.inl ⟨fun hp ↦ hpq hp hq, hq, hqr hq⟩)
  · exact Or.inr (Or.inr ⟨fun hp ↦ hpr hp hr, fun hq ↦ hqr hq hr, hr⟩)

/-- Forget mutual exclusivity to obtain `P ∨ Q ∨ R` from `Xor3 P Q R`. -/
theorem Xor3.to_or {P Q R : Prop} (h : Xor3 P Q R) : P ∨ Q ∨ R := by
  rcases h with ⟨hp, _, _⟩ | ⟨_, hq, _⟩ | ⟨_, _, hr⟩
  · exact Or.inl hp
  · exact Or.inr (Or.inl hq)
  · exact Or.inr (Or.inr hr)

/-! ### 2. Factor Systems with Non-Invertible or Unit-One Factors (Lemmas 2.1–2.3) -/

namespace FactorSystem

section NonUnitOrOne

variable {ι : Type u} {R : Type v} [Ring R]

/-- A factor system satisfies `IsNonUnitOrOne` if every factor $s_{ijk}$ is either non-invertible
in $R$ or equal to `1`. -/
def IsNonUnitOrOne (fs : FactorSystem ι R) : Prop :=
  ∀ i j k, ¬ IsUnit (fs.s i j k) ∨ fs.s i j k = 1

/-- Definitional characterization of `FactorSystem.IsNonUnitOrOne`. -/
theorem isNonUnitOrOne_def (fs : FactorSystem ι R) :
    fs.IsNonUnitOrOne ↔ ∀ i j k, ¬ IsUnit (fs.s i j k) ∨ fs.s i j k = 1 :=
  Iff.rfl

/-- Simplification characterization of `FactorSystem.IsNonUnitOrOne`. -/
@[simp]
theorem isNonUnitOrOne_iff (fs : FactorSystem ι R) :
    fs.IsNonUnitOrOne ↔ ∀ i j k, ¬ IsUnit (fs.s i j k) ∨ fs.s i j k = 1 :=
  Iff.rfl

/-- In a factor system satisfying `IsNonUnitOrOne`, any invertible factor equals `1`. -/
theorem IsNonUnitOrOne.eq_one_of_isUnit {fs : FactorSystem ι R}
    (hfs : fs.IsNonUnitOrOne) {i j k : ι} (hu : IsUnit (fs.s i j k)) :
    fs.s i j k = 1 :=
  (hfs i j k).resolve_left (not_not.mpr hu)

/-- The trivial factor system satisfies `IsNonUnitOrOne`. -/
theorem isNonUnitOrOne_trivial : (trivial ι R).IsNonUnitOrOne :=
  fun _ _ _ ↦ Or.inr (by simp)

/-- Reindexing preserves `IsNonUnitOrOne`. -/
theorem isNonUnitOrOne_reindex (τ : Equiv.Perm ι) (fs : FactorSystem ι R) :
    (fs.reindex τ).IsNonUnitOrOne ↔ fs.IsNonUnitOrOne := by
  refine ⟨fun h i j k ↦ ?_, fun h i j k ↦ ?_⟩
  · simpa using h (τ.symm i) (τ.symm j) (τ.symm k)
  · simpa using h (τ i) (τ j) (τ k)

/-- A central factor `fs.s i j k` with a right inverse `b` is invertible, hence equals `1` under
`IsNonUnitOrOne`. -/
private theorem eq_one_of_mul_eq_one {fs : FactorSystem ι R}
    (hfs : fs.IsNonUnitOrOne) {i j k : ι} {b : R} (hab : fs.s i j k * b = 1) :
    fs.s i j k = 1 := by
  have hba : b * fs.s i j k = 1 := (fs.s_commute_right i j k b).trans hab
  exact hfs.eq_one_of_isUnit ⟨⟨fs.s i j k, b, hab, hba⟩, rfl⟩

/-- Auxiliary step for Lemma 2.1: under `IsNonUnitOrOne`, if any two of `fs.s i j i`,
`fs.s i k i`, `fs.s j k j` equal `1`, then all three equal `1`. -/
theorem eq_one_of_eq_one_of_eq_one {fs : FactorSystem ι R}
    (hfs : fs.IsNonUnitOrOne) (i j k : ι)
    (htwo : (fs.s i j i = 1 ∧ fs.s i k i = 1) ∨
      (fs.s i j i = 1 ∧ fs.s j k j = 1) ∨
      (fs.s i k i = 1 ∧ fs.s j k j = 1)) :
    fs.s i j i = 1 ∧ fs.s i k i = 1 ∧ fs.s j k j = 1 := by
  rcases htwo with ⟨hij, hik⟩ | ⟨hij, hjk⟩ | ⟨hik, hjk⟩
  · have h1 : fs.s i j k * fs.s j i k = 1 :=
      (fs.s_three_eq_one i j k).2.1.symm.trans hij
    have h2 : fs.s i k j * fs.s k i j = 1 :=
      (fs.s_three_eq_three i j k).2.1.symm.trans hik
    have hs1 : fs.s i j k = 1 := eq_one_of_mul_eq_one hfs h1
    have hs2 : fs.s i k j = 1 := eq_one_of_mul_eq_one hfs h2
    refine ⟨hij, hik, ?_⟩
    rw [(fs.s_three_eq_two i j k).2.2, hs1, hs2, mul_one]
  · have h1 : fs.s j i k * fs.s i j k = 1 :=
      (fs.s_commute_right j i k (fs.s i j k)).symm.trans
        ((fs.s_three_eq_one i j k).2.1.symm.trans hij)
    have h2 : fs.s j k i * fs.s k j i = 1 :=
      (fs.s_three_eq_two i j k).2.1.symm.trans hjk
    have hs1 : fs.s j i k = 1 := eq_one_of_mul_eq_one hfs h1
    have hs2 : fs.s j k i = 1 := eq_one_of_mul_eq_one hfs h2
    refine ⟨hij, ?_, hjk⟩
    rw [(fs.s_three_eq_three i j k).2.2, hs1, hs2, mul_one]
  · have h1 : fs.s k i j * fs.s i k j = 1 :=
      (fs.s_commute_right k i j (fs.s i k j)).symm.trans
        ((fs.s_three_eq_three i j k).2.1.symm.trans hik)
    have h2 : fs.s k j i * fs.s j k i = 1 :=
      (fs.s_commute_right k j i (fs.s j k i)).symm.trans
        ((fs.s_three_eq_two i j k).2.1.symm.trans hjk)
    have hs1 : fs.s k i j = 1 := eq_one_of_mul_eq_one hfs h1
    have hs2 : fs.s k j i = 1 := eq_one_of_mul_eq_one hfs h2
    refine ⟨?_, hik, hjk⟩
    rw [(fs.s_three_eq_one i j k).2.2, hs1, hs2, mul_one]

/-- **Lemma 2.1**: For a factor system whose factors are non-invertible or `1`, and for all
indices `i, j, k : ι` (in particular for pairwise distinct indices as stated in Lemma 2.1), the
triple `(s_{iji}, s_{iki}, s_{jkj})` satisfies uniquely one of:
1. all three equal `1`;
2. two of them are non-invertible and the third equals `1`;
3. all three are non-invertible. -/
theorem principal_triple_trichotomy {fs : FactorSystem ι R}
    (hfs : fs.IsNonUnitOrOne) (i j k : ι) :
    Xor3
      (fs.s i j i = 1 ∧ fs.s i k i = 1 ∧ fs.s j k j = 1)
      ((¬ IsUnit (fs.s i j i) ∧ ¬ IsUnit (fs.s i k i) ∧ fs.s j k j = 1) ∨
        (¬ IsUnit (fs.s i j i) ∧ fs.s i k i = 1 ∧ ¬ IsUnit (fs.s j k j)) ∨
        (fs.s i j i = 1 ∧ ¬ IsUnit (fs.s i k i) ∧ ¬ IsUnit (fs.s j k j)))
      (¬ IsUnit (fs.s i j i) ∧ ¬ IsUnit (fs.s i k i) ∧ ¬ IsUnit (fs.s j k j)) := by
  refine Xor3.of_or_of_pairwise_not ?_ ?_ ?_ ?_
  · rcases hfs i j i with hij | hij <;>
      rcases hfs i k i with hik | hik <;>
      rcases hfs j k j with hjk | hjk
    · exact Or.inr (Or.inr ⟨hij, hik, hjk⟩)
    · exact Or.inr (Or.inl (Or.inl ⟨hij, hik, hjk⟩))
    · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨hij, hik, hjk⟩)))
    · exact Or.inl (eq_one_of_eq_one_of_eq_one hfs i j k (Or.inr (Or.inr ⟨hik, hjk⟩)))
    · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨hij, hik, hjk⟩)))
    · exact Or.inl (eq_one_of_eq_one_of_eq_one hfs i j k (Or.inr (Or.inl ⟨hij, hjk⟩)))
    · exact Or.inl (eq_one_of_eq_one_of_eq_one hfs i j k (Or.inl ⟨hij, hik⟩))
    · exact Or.inl ⟨hij, hik, hjk⟩
  · rintro ⟨hij1, hik1, hjk1⟩
      (⟨hij0, _, _⟩ | ⟨hij0, _, _⟩ | ⟨_, hik0, _⟩)
    · exact hij0 (hij1 ▸ isUnit_one)
    · exact hij0 (hij1 ▸ isUnit_one)
    · exact hik0 (hik1 ▸ isUnit_one)
  · rintro ⟨hij1, _, _⟩ ⟨hij0, _, _⟩
    exact hij0 (hij1 ▸ isUnit_one)
  · rintro (⟨_, _, hjk1⟩ | ⟨_, hik1, _⟩ | ⟨hij1, _, _⟩) ⟨hij0, hik0, hjk0⟩
    · exact hjk0 (hjk1 ▸ isUnit_one)
    · exact hik0 (hik1 ▸ isUnit_one)
    · exact hij0 (hij1 ▸ isUnit_one)

/-- The binary relation $i \sim j \iff s_{iji} = 1$ on the index set of a factor system. -/
def principalRel (fs : FactorSystem ι R) (i j : ι) : Prop :=
  fs.s i j i = 1

/-- Definitional characterization of `FactorSystem.principalRel`. -/
theorem principalRel_def (fs : FactorSystem ι R) (i j : ι) :
    fs.principalRel i j ↔ fs.s i j i = 1 :=
  Iff.rfl

/-- Simplification characterization of `FactorSystem.principalRel`. -/
@[simp]
theorem principalRel_iff (fs : FactorSystem ι R) (i j : ι) :
    fs.principalRel i j ↔ fs.s i j i = 1 :=
  Iff.rfl

/-- Reflexivity of `principalRel`. -/
theorem principalRel_refl (fs : FactorSystem ι R) (i : ι) :
    fs.principalRel i i :=
  fs.s_self_diag i

/-- Symmetry of `principalRel`. -/
theorem principalRel_symm (fs : FactorSystem ι R) {i j : ι}
    (h : fs.principalRel i j) : fs.principalRel j i := by
  rw [principalRel_iff, fs.s_self_middle_symm]
  exact h

/-- Transitivity of `principalRel` under `IsNonUnitOrOne`. -/
theorem principalRel_trans {fs : FactorSystem ι R}
    (hfs : fs.IsNonUnitOrOne) {i j k : ι}
    (hij : fs.principalRel i j) (hjk : fs.principalRel j k) :
    fs.principalRel i k :=
  (eq_one_of_eq_one_of_eq_one hfs i j k (Or.inr (Or.inl ⟨hij, hjk⟩))).2.1

/-- **Lemma 2.2**: Under `IsNonUnitOrOne`, $i \sim j \iff s_{iji} = 1$ is an equivalence relation
on $\iota$. -/
theorem principalRel_equivalence {fs : FactorSystem ι R}
    (hfs : fs.IsNonUnitOrOne) : Equivalence fs.principalRel where
  refl := fs.principalRel_refl
  symm := fs.principalRel_symm
  trans := principalRel_trans hfs

/-- The `Setoid` induced by `FactorSystem.principalRel` under `IsNonUnitOrOne`. -/
def principalSetoid {fs : FactorSystem ι R}
    (hfs : fs.IsNonUnitOrOne) : Setoid ι where
  r := fs.principalRel
  iseqv := principalRel_equivalence hfs

/-- Relation characterization for `FactorSystem.principalSetoid`. -/
@[simp]
theorem principalSetoid_rel {fs : FactorSystem ι R}
    (hfs : fs.IsNonUnitOrOne) (i j : ι) :
    (fs.principalSetoid hfs).r i j ↔ fs.s i j i = 1 :=
  Iff.rfl

/-- **Lemma 2.3**: For a finite factor system on `Fin n` whose factors are non-invertible or
`1`, there exist a block count `k`, a monotone surjective block map `b : Fin n → Fin k`, and a
permutation `τ : Equiv.Perm (Fin n)` such that `(fs.reindex τ) S` has `1` on every diagonal
block (`b p = b q`) and non-invertible entries outside the diagonal blocks (`b p ≠ b q`). -/
theorem exists_perm_blockForm {n : ℕ} {fs : FactorSystem (Fin n) R}
    (hfs : fs.IsNonUnitOrOne) :
    ∃ (k : ℕ) (b : Fin n → Fin k) (τ : Equiv.Perm (Fin n)),
      Monotone b ∧ Function.Surjective b ∧
        ∀ p q : Fin n,
          (b p = b q → (fs.reindex τ).principalFactorMatrix p q = 1) ∧
          (b p ≠ b q → ¬ IsUnit ((fs.reindex τ).principalFactorMatrix p q)) := by
  classical
  let s : Setoid (Fin n) := fs.principalSetoid hfs
  let k : ℕ := Fintype.card (Quotient s)
  let eQ : Quotient s ≃ Fin k := Fintype.equivFin (Quotient s)
  let c : Fin n → Fin k := fun i ↦ eQ (Quotient.mk s i)
  have hc_eq : ∀ i j : Fin n, c i = c j ↔ fs.s i j i = 1 := by
    intro i j
    simp only [c, Equiv.apply_eq_iff_eq, Quotient.eq]
    exact fs.principalSetoid_rel hfs i j
  have hc_surj : Function.Surjective c := by
    intro r
    rcases Quotient.exists_rep (eQ.symm r) with ⟨i, hi⟩
    exact ⟨i, by simp [c, hi]⟩
  let key : Fin n → Fin k ×ₗ Fin n := fun i ↦ toLex (c i, i)
  have hkey_inj : Function.Injective key := by
    intro i j hij
    have hpair : (c i, i) = (c j, j) := congrArg ofLex hij
    exact congrArg Prod.snd hpair
  let linOrd : LinearOrder (Fin n) := LinearOrder.lift' key hkey_inj
  let univFin : @Finset (Fin n) := @Finset.univ (Fin n) _
  have huniv_card : univFin.card = n := Finset.card_fin n
  let iso : @OrderIso (Fin n) {x : Fin n // x ∈ univFin} instLEFin
      (@Subtype.instLE (Fin n) linOrd.toLE _) :=
    @Finset.orderIsoOfFin (Fin n) linOrd univFin n huniv_card
  let τ : Equiv.Perm (Fin n) := iso.toEquiv.trans (Equiv.subtypeUnivEquiv Finset.mem_univ)
  let b : Fin n → Fin k := fun p ↦ c (τ p)
  have hb_mono : Monotone b := by
    intro p q hpq
    have hkey : key (τ p) ≤ key (τ q) := iso.map_rel_iff.mpr hpq
    rcases Prod.Lex.le_iff.mp hkey with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq heq
  have hb_surj : Function.Surjective b := by
    intro r
    rcases hc_surj r with ⟨i, hi⟩
    exact ⟨τ.symm i, by simp [b, hi]⟩
  refine ⟨k, b, τ, hb_mono, hb_surj, fun p q ↦ ⟨fun hpq ↦ ?_, fun hpq ↦ ?_⟩⟩
  · simp only [principalFactorMatrix_apply, reindex_s]
    exact (hc_eq (τ p) (τ q)).mp hpq
  · simp only [principalFactorMatrix_apply, reindex_s]
    have hne : fs.s (τ p) (τ q) (τ p) ≠ 1 := fun h1 ↦ hpq ((hc_eq (τ p) (τ q)).mpr h1)
    exact (hfs (τ p) (τ q) (τ p)).resolve_right hne

end NonUnitOrOne

/-! ### 3. Binary $(s1)$-Factor Systems and Canonical Block Form -/

section BinarySystems

variable {ι : Type u} {R : Type v} [Ring R]

/-- A factor system is **binary** (an $(s1)$-factor system) with parameter `s : R` if every
factor $s_{ijk}$ equals either `1` or `s`. -/
def IsBinary (s : R) (fs : FactorSystem ι R) : Prop :=
  ∀ i j k, fs.s i j k = 1 ∨ fs.s i j k = s

/-- Definitional characterization of `FactorSystem.IsBinary`. -/
theorem isBinary_def (s : R) (fs : FactorSystem ι R) :
    fs.IsBinary s ↔ ∀ i j k, fs.s i j k = 1 ∨ fs.s i j k = s :=
  Iff.rfl

/-- Simplification characterization of `FactorSystem.IsBinary`. -/
@[simp]
theorem isBinary_iff (s : R) (fs : FactorSystem ι R) :
    fs.IsBinary s ↔ ∀ i j k, fs.s i j k = 1 ∨ fs.s i j k = s :=
  Iff.rfl

/-- If `fs.IsBinary s` and `fs.s i j k ≠ 1`, then `fs.s i j k = s`. -/
theorem IsBinary.eq_s_of_ne_one {s : R} {fs : FactorSystem ι R}
    (hbin : fs.IsBinary s) {i j k : ι} (hne : fs.s i j k ≠ 1) :
    fs.s i j k = s :=
  (hbin i j k).resolve_left hne

/-- If `fs.IsBinary s` and `fs.s i j k ≠ s`, then `fs.s i j k = 1`. -/
theorem IsBinary.eq_one_of_ne_s {s : R} {fs : FactorSystem ι R}
    (hbin : fs.IsBinary s) {i j k : ι} (hne : fs.s i j k ≠ s) :
    fs.s i j k = 1 :=
  (hbin i j k).resolve_right hne

/-- The trivial factor system is binary for any `s : R`. -/
theorem isBinary_trivial (s : R) : (trivial ι R).IsBinary s :=
  fun _ _ _ ↦ Or.inl (by simp)

/-- Reindexing preserves `IsBinary s`. -/
theorem isBinary_reindex (τ : Equiv.Perm ι) (s : R) (fs : FactorSystem ι R) :
    (fs.reindex τ).IsBinary s ↔ fs.IsBinary s := by
  refine ⟨fun h i j k ↦ ?_, fun h i j k ↦ ?_⟩
  · simpa using h (τ.symm i) (τ.symm j) (τ.symm k)
  · simpa using h (τ i) (τ j) (τ k)

/-- A binary $(s1)$-factor system with non-invertible `s` satisfies `IsNonUnitOrOne`. -/
theorem IsBinary.isNonUnitOrOne {s : R} {fs : FactorSystem ι R}
    (hbin : fs.IsBinary s) (hs : ¬ IsUnit s) :
    fs.IsNonUnitOrOne := by
  intro i j k
  rcases hbin i j k with h1 | hs_eq
  · exact Or.inr h1
  · exact Or.inl (hs_eq ▸ hs)

end BinarySystems

end FactorSystem

/-- A matrix `S : Matrix (Fin n) (Fin n) R` is in **canonical block form** with respect to a
block assignment `b : Fin n → Fin k` and parameter `s : R` if `b` is monotone and surjective,
entries within each diagonal block (`b p = b q`) equal `1`, and entries outside the diagonal
blocks (`b p ≠ b q`) equal `s`. -/
def IsBlockCanonicalForm {n : ℕ} {R : Type v} [Ring R] (s : R)
    (S : Matrix (Fin n) (Fin n) R) {k : ℕ} (b : Fin n → Fin k) : Prop :=
  Monotone b ∧ Function.Surjective b ∧
    ∀ p q : Fin n, (b p = b q → S p q = 1) ∧ (b p ≠ b q → S p q = s)

/-- Definitional characterization of `IsBlockCanonicalForm`. -/
theorem isBlockCanonicalForm_def {n k : ℕ} {R : Type v} [Ring R] (s : R)
    (S : Matrix (Fin n) (Fin n) R) (b : Fin n → Fin k) :
    IsBlockCanonicalForm s S b ↔
      Monotone b ∧ Function.Surjective b ∧
        ∀ p q : Fin n, (b p = b q → S p q = 1) ∧ (b p ≠ b q → S p q = s) :=
  Iff.rfl

/-- Simplification characterization of `IsBlockCanonicalForm`. -/
@[simp]
theorem isBlockCanonicalForm_iff {n k : ℕ} {R : Type v} [Ring R] (s : R)
    (S : Matrix (Fin n) (Fin n) R) (b : Fin n → Fin k) :
    IsBlockCanonicalForm s S b ↔
      Monotone b ∧ Function.Surjective b ∧
        ∀ p q : Fin n, (b p = b q → S p q = 1) ∧ (b p ≠ b q → S p q = s) :=
  Iff.rfl

/-- When `s ≠ 1` and `IsBlockCanonicalForm s S b`, equality of block labels `b p = b q` is
equivalent to `S p q = 1`. -/
theorem IsBlockCanonicalForm.block_eq_iff_entry_eq_one {n k : ℕ} {R : Type v} [Ring R]
    {s : R} {S : Matrix (Fin n) (Fin n) R} {b : Fin n → Fin k}
    (hb : IsBlockCanonicalForm s S b) (hs1 : s ≠ 1) (p q : Fin n) :
    b p = b q ↔ S p q = 1 :=
  ⟨(hb.2.2 p q).1, fun h1 ↦ by
    by_contra hne
    exact hs1 (((hb.2.2 p q).2 hne).symm.trans h1)⟩

namespace FactorSystem

/-- Every binary $(s1)$-factor system with non-invertible `s` has a permutation `τ` putting
`(fs.reindex τ).principalFactorMatrix` into canonical block form. -/
theorem exists_perm_canonicalForm {n : ℕ} {R : Type v} [Ring R] {s : R}
    {fs : FactorSystem (Fin n) R} (hbin : fs.IsBinary s) (hs : ¬ IsUnit s) :
    ∃ (k : ℕ) (b : Fin n → Fin k) (τ : Equiv.Perm (Fin n)),
      IsBlockCanonicalForm s ((fs.reindex τ).principalFactorMatrix) b := by
  rcases fs.exists_perm_blockForm (hbin.isNonUnitOrOne hs) with
    ⟨k, b, τ, hb_mono, hb_surj, hblock⟩
  refine ⟨k, b, τ, hb_mono, hb_surj, fun p q ↦ ⟨(hblock p q).1, fun hpq ↦ ?_⟩⟩
  have hnu : ¬ IsUnit ((fs.reindex τ).principalFactorMatrix p q) := (hblock p q).2 hpq
  simp only [principalFactorMatrix_apply, reindex_s] at hnu ⊢
  exact hbin.eq_s_of_ne_one fun h1 ↦ hnu (h1 ▸ isUnit_one)

end FactorSystem

/-! ### 4. Equivalence of Canonical Forms (Remark 2.4) -/

/-- Two matrices `S, T : Matrix (Fin n) (Fin n) R` have the **same canonical form** with
parameter `s` if there exist a block count `k`, a block assignment `b : Fin n → Fin k`, and
permutations `τ₁, τ₂ : Equiv.Perm (Fin n)` reducing both `S` and `T` to `IsBlockCanonicalForm`
with the same block map `b`. -/
def SameCanonicalForm {n : ℕ} {R : Type v} [Ring R] (s : R)
    (S T : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ (k : ℕ) (b : Fin n → Fin k) (τ₁ τ₂ : Equiv.Perm (Fin n)),
    IsBlockCanonicalForm s (S.submatrix τ₁ τ₁) b ∧
    IsBlockCanonicalForm s (T.submatrix τ₂ τ₂) b

/-- Definitional characterization of `SameCanonicalForm`. -/
theorem sameCanonicalForm_def {n : ℕ} {R : Type v} [Ring R] (s : R)
    (S T : Matrix (Fin n) (Fin n) R) :
    SameCanonicalForm s S T ↔
      ∃ (k : ℕ) (b : Fin n → Fin k) (τ₁ τ₂ : Equiv.Perm (Fin n)),
        IsBlockCanonicalForm s (S.submatrix τ₁ τ₁) b ∧
        IsBlockCanonicalForm s (T.submatrix τ₂ τ₂) b :=
  Iff.rfl

/-- Reflexivity of `SameCanonicalForm` on any matrix admitting a canonical block form. -/
theorem SameCanonicalForm.refl {n : ℕ} {R : Type v} [Ring R] {s : R}
    {S : Matrix (Fin n) (Fin n) R}
    (hS : ∃ (k : ℕ) (b : Fin n → Fin k) (τ : Equiv.Perm (Fin n)),
      IsBlockCanonicalForm s (S.submatrix τ τ) b) :
    SameCanonicalForm s S S := by
  rcases hS with ⟨k, b, τ, h⟩
  exact ⟨k, b, τ, τ, h, h⟩

/-- Symmetry of `SameCanonicalForm`. -/
theorem SameCanonicalForm.symm {n : ℕ} {R : Type v} [Ring R] {s : R}
    {S T : Matrix (Fin n) (Fin n) R} (h : SameCanonicalForm s S T) :
    SameCanonicalForm s T S := by
  rcases h with ⟨k, b, τ₁, τ₂, h₁, h₂⟩
  exact ⟨k, b, τ₂, τ₁, h₂, h₁⟩

/-- Transitivity of `SameCanonicalForm` when `s ≠ 1`. -/
theorem SameCanonicalForm.trans {n : ℕ} {R : Type v} [Ring R] {s : R}
    (hs1 : s ≠ 1) {S T U : Matrix (Fin n) (Fin n) R}
    (hST : SameCanonicalForm s S T) (hTU : SameCanonicalForm s T U) :
    SameCanonicalForm s S U := by
  rcases hST with ⟨k, b₁, τ₁, τ₂, hS, hT₁⟩
  rcases hTU with ⟨l, b₂, ρ₁, ρ₂, hT₂, hU⟩
  let α : Equiv.Perm (Fin n) := τ₂.trans ρ₁.symm
  have hb_rel : ∀ p q : Fin n, b₁ p = b₁ q ↔ b₂ (α p) = b₂ (α q) := by
    intro p q
    rw [hT₁.block_eq_iff_entry_eq_one hs1 p q,
      hT₂.block_eq_iff_entry_eq_one hs1 (α p) (α q)]
    simp [α]
  refine ⟨k, b₁, τ₁, α.trans ρ₂, hS, hS.1, hS.2.1, fun p q ↦ ⟨fun hpq ↦ ?_, fun hpq ↦ ?_⟩⟩
  · have hq' : b₂ (α p) = b₂ (α q) := (hb_rel p q).mp hpq
    simpa [α] using (hU.2.2 (α p) (α q)).1 hq'
  · have hq' : b₂ (α p) ≠ b₂ (α q) := fun h ↦ hpq ((hb_rel p q).mpr h)
    simpa [α] using (hU.2.2 (α p) (α q)).2 hq'

/-- **Remark 2.4**: Two matrices `S₁` and `T₁` already in canonical block form with block maps
`b₁ : Fin n → Fin k` and `b₂ : Fin n → Fin l` (with `s ≠ 1`) have the same canonical form if
and only if there is a bijection `σ : Fin k ≃ Fin l` preserving the sizes of the diagonal blocks.
-/
theorem sameCanonicalForm_iff_exists_blockEquiv {n k l : ℕ} {R : Type v} [Ring R]
    {s : R} {S₁ T₁ : Matrix (Fin n) (Fin n) R} {b₁ : Fin n → Fin k} {b₂ : Fin n → Fin l}
    (hb₁ : IsBlockCanonicalForm s S₁ b₁) (hb₂ : IsBlockCanonicalForm s T₁ b₂) (hs1 : s ≠ 1) :
    SameCanonicalForm s S₁ T₁ ↔
      ∃ σ : Fin k ≃ Fin l, ∀ r : Fin k,
        Fintype.card {p : Fin n // b₁ p = r} = Fintype.card {q : Fin n // b₂ q = σ r} := by
  constructor
  · rintro ⟨m, b, τ₁, τ₂, hS, hT⟩
    let π : Equiv.Perm (Fin n) := τ₁.symm.trans τ₂
    have hrel : ∀ x y : Fin n, b₁ x = b₁ y ↔ b₂ (π x) = b₂ (π y) := by
      intro x y
      have h1 : b₁ x = b₁ y ↔ b (τ₁.symm x) = b (τ₁.symm y) := by
        rw [hb₁.block_eq_iff_entry_eq_one hs1 x y,
          hS.block_eq_iff_entry_eq_one hs1 (τ₁.symm x) (τ₁.symm y)]
        simp
      have h2 : b (τ₁.symm x) = b (τ₁.symm y) ↔ b₂ (π x) = b₂ (π y) := by
        rw [hT.block_eq_iff_entry_eq_one hs1 (τ₁.symm x) (τ₁.symm y),
          hb₂.block_eq_iff_entry_eq_one hs1 (π x) (π y)]
        simp [π]
      exact h1.trans h2
    let f : Fin k → Fin l := fun r ↦ b₂ (π (Function.surjInv hb₁.2.1 r))
    let g : Fin l → Fin k := fun r' ↦ b₁ (π.symm (Function.surjInv hb₂.2.1 r'))
    have hf_apply : ∀ x : Fin n, f (b₁ x) = b₂ (π x) := by
      intro x
      have hx : b₁ (Function.surjInv hb₁.2.1 (b₁ x)) = b₁ x :=
        Function.surjInv_eq hb₁.2.1 (b₁ x)
      exact (hrel _ x).mp hx
    have hg_apply : ∀ y : Fin n, g (b₂ y) = b₁ (π.symm y) := by
      intro y
      have hy : b₂ (Function.surjInv hb₂.2.1 (b₂ y)) = b₂ y :=
        Function.surjInv_eq hb₂.2.1 (b₂ y)
      have hπ : b₂ (π (π.symm (Function.surjInv hb₂.2.1 (b₂ y)))) = b₂ (π (π.symm y)) := by
        simpa using hy
      exact (hrel _ _).mpr hπ
    let σ : Fin k ≃ Fin l :=
      { toFun := f
        invFun := g
        left_inv := fun r ↦ by
          rw [hg_apply]
          simp [Function.surjInv_eq hb₁.2.1 r]
        right_inv := fun r' ↦ by
          rw [hf_apply]
          simp [Function.surjInv_eq hb₂.2.1 r'] }
    refine ⟨σ, fun r ↦ Fintype.card_congr ?_⟩
    refine
      { toFun := fun p ↦ ⟨π p.1, (hf_apply p.1).symm.trans (congrArg f p.2)⟩
        invFun := fun q ↦ ⟨π.symm q.1, by
          have hq : f (b₁ (π.symm q.1)) = σ r :=
            (hf_apply (π.symm q.1)).trans (by simpa using q.2)
          exact σ.injective hq⟩
        left_inv := fun p ↦ by ext; simp
        right_inv := fun q ↦ by ext; simp }
  · rintro ⟨σ, hcard⟩
    classical
    let e : ∀ r : Fin k, {p : Fin n // b₁ p = r} ≃ {q : Fin n // b₂ q = σ r} :=
      fun r ↦ Fintype.equivOfCardEq (hcard r)
    have he_eq : ∀ {r₁ r₂ : Fin k} (hr : r₁ = r₂) (x : {p : Fin n // b₁ p = r₁}),
        (e r₁ x).1 = (e r₂ ⟨x.1, x.2.trans hr⟩).1 := by
      rintro r₁ _ rfl x
      rfl
    have he_symm_eq : ∀ {r₁ r₂ : Fin k} (hr : r₁ = r₂) (y : {q : Fin n // b₂ q = σ r₁}),
        ((e r₁).symm y).1 = ((e r₂).symm ⟨y.1, y.2.trans (congrArg σ hr)⟩).1 := by
      rintro r₁ _ rfl y
      rfl
    let π : Equiv.Perm (Fin n) :=
      { toFun := fun p ↦ (e (b₁ p) ⟨p, rfl⟩).1
        invFun := fun q ↦ ((e (σ.symm (b₂ q))).symm ⟨q, by simp⟩).1
        left_inv := fun p ↦ by
          let y := e (b₁ p) ⟨p, rfl⟩
          have hr : σ.symm (b₂ y.1) = b₁ p := by simp [y.2]
          calc
            ((e (σ.symm (b₂ y.1))).symm ⟨y.1, by simp⟩).1
              = ((e (b₁ p)).symm ⟨y.1, y.2⟩).1 := he_symm_eq hr ⟨y.1, by simp⟩
            _ = p := congrArg Subtype.val ((e (b₁ p)).left_inv ⟨p, rfl⟩)
        right_inv := fun q ↦ by
          let r := σ.symm (b₂ q)
          let x := (e r).symm ⟨q, by simp [r]⟩
          calc
            (e (b₁ x.1) ⟨x.1, rfl⟩).1
              = (e r x).1 := he_eq x.2 ⟨x.1, rfl⟩
            _ = q := congrArg Subtype.val ((e r).right_inv ⟨q, by simp [r]⟩) }
    have hπ_block : ∀ p : Fin n, b₂ (π p) = σ (b₁ p) :=
      fun p ↦ (e (b₁ p) ⟨p, rfl⟩).2
    refine ⟨k, b₁, Equiv.refl (Fin n), π, ?_, hb₁.1, hb₁.2.1,
      fun p q ↦ ⟨fun hpq ↦ ?_, fun hpq ↦ ?_⟩⟩
    · simpa using hb₁
    · simp only [Matrix.submatrix_apply]
      apply (hb₂.2.2 (π p) (π q)).1
      rw [hπ_block p, hπ_block q, hpq]
    · simp only [Matrix.submatrix_apply]
      apply (hb₂.2.2 (π p) (π q)).2
      rw [hπ_block p, hπ_block q]
      exact fun h ↦ hpq (σ.injective h)

/-! ### 5. Uniqueness of $(s1)$-Systems from Canonical Block Form for $k \le 2$ Blocks -/

namespace FactorSystem.IsBinary

variable {n k : ℕ} {R : Type v} [Ring R] {s : R} {fs : FactorSystem (Fin n) R}
  {b : Fin n → Fin k}

/-- In a binary $(s1)$-factor system in canonical block form with `s ≠ 1` and `s ^ 2 ≠ 1`,
any triple `(i, k, j)` lying in a single block (`b i = b k` and `b k = b j`) has factor
`fs.s i k j = 1`. -/
theorem s_eq_one_of_same_block (hbin : fs.IsBinary s)
    (hb : IsBlockCanonicalForm s fs.principalFactorMatrix b)
    (hs1 : s ≠ 1) (hs2 : s ^ 2 ≠ 1) {i k j : Fin n}
    (hik : b i = b k) (hkj : b k = b j) :
    fs.s i k j = 1 := by
  have hij : b i = b j := hik.trans hkj
  have hijo : fs.s i j i = 1 := by
    simpa using (hb.2.2 i j).1 hij
  have hmul : fs.s i j k * fs.s j i k = 1 :=
    (fs.s_three_eq_one i j k).2.1.symm.trans hijo
  have hkjk : fs.s k j k = 1 := by
    simpa using (hb.2.2 k j).1 hkj
  have hmul' : fs.s i k j * fs.s i j k = 1 :=
    (fs.s_three_eq_two i k j).2.2.symm.trans hkjk
  rcases hbin i k j with h1 | hs_eq
  · exact h1
  · exfalso
    rw [hs_eq] at hmul'
    rcases hbin i j k with h1' | hs_eq'
    · rw [h1', mul_one] at hmul'
      exact hs1 hmul'
    · rw [hs_eq', ← sq] at hmul'
      exact hs2 hmul'

/-- Corollary of `s_eq_one_of_same_block` when `s` is non-invertible. -/
theorem s_eq_one_of_same_block_of_not_isUnit (hbin : fs.IsBinary s)
    (hb : IsBlockCanonicalForm s fs.principalFactorMatrix b)
    (hs : ¬ IsUnit s) {i k j : Fin n}
    (hik : b i = b k) (hkj : b k = b j) :
    fs.s i k j = 1 :=
  s_eq_one_of_same_block hbin hb (fun h ↦ hs (h ▸ isUnit_one))
    (fun h ↦ hs ⟨⟨s, s, by simpa [sq] using h, by simpa [sq] using h⟩, rfl⟩) hik hkj

/-- In a binary $(s1)$-factor system in canonical block form with `s ≠ 1` and `s ^ 2 ≠ 1`,
if the outer indices `i, j` lie in the same block (`b i = b j`) while the middle index `k` lies
in a different block (`b k ≠ b i`), then `fs.s i k j = s`. -/
theorem s_eq_s_of_outer_eq_inner_ne (hbin : fs.IsBinary s)
    (hb : IsBlockCanonicalForm s fs.principalFactorMatrix b)
    (hs1 : s ≠ 1) (hs2 : s ^ 2 ≠ 1) {i k j : Fin n}
    (hij : b i = b j) (hki : b k ≠ b i) :
    fs.s i k j = s := by
  have hkj : b k ≠ b j := by rwa [← hij]
  have hkjk : fs.s k j k = s := by
    simpa using (hb.2.2 k j).2 hkj
  have hijo : fs.s i j i = 1 := by
    simpa using (hb.2.2 i j).1 hij
  have hmul_s : fs.s i k j * fs.s i j k = s :=
    (fs.s_three_eq_two i k j).2.2.symm.trans hkjk
  have hmul_1 : fs.s i j k * fs.s j i k = 1 :=
    (fs.s_three_eq_one i j k).2.1.symm.trans hijo
  rcases hbin i k j with h1 | hs_eq
  · exfalso
    rw [h1, one_mul] at hmul_s
    rw [hmul_s] at hmul_1
    rcases hbin j i k with h1' | hs_eq'
    · rw [h1', mul_one] at hmul_1
      exact hs1 hmul_1
    · rw [hs_eq', ← sq] at hmul_1
      exact hs2 hmul_1
  · exact hs_eq

/-- When a binary $(s1)$-factor system with `s ≠ 1` and `s ^ 2 ≠ 1` is in canonical block form
with `b i = b k`, the factor `fs.s i k j` equals `1`. -/
private theorem s_eq_one_of_left_eq (hbin : fs.IsBinary s)
    (hb : IsBlockCanonicalForm s fs.principalFactorMatrix b)
    (hs1 : s ≠ 1) (hs2 : s ^ 2 ≠ 1) {i k j : Fin n}
    (hik : b i = b k) :
    fs.s i k j = 1 := by
  have hiki : fs.s i k i = 1 := by
    simpa using (hb.2.2 i k).1 hik
  have hmul : fs.s i k j * fs.s k i j = 1 :=
    (fs.s_three_eq_one i k j).2.1.symm.trans hiki
  rcases hbin i k j with h1 | hs_eq
  · exact h1
  · exfalso
    rw [hs_eq] at hmul
    rcases hbin k i j with h1' | hs_eq'
    · rw [h1', mul_one] at hmul
      exact hs1 hmul
    · rw [hs_eq', ← sq] at hmul
      exact hs2 hmul

/-- When a binary $(s1)$-factor system with `s ≠ 1` and `s ^ 2 ≠ 1` is in canonical block form
with `b k = b j`, the factor `fs.s i k j` equals `1`. -/
private theorem s_eq_one_of_right_eq (hbin : fs.IsBinary s)
    (hb : IsBlockCanonicalForm s fs.principalFactorMatrix b)
    (hs1 : s ≠ 1) (hs2 : s ^ 2 ≠ 1) {i k j : Fin n}
    (hkj : b k = b j) :
    fs.s i k j = 1 := by
  have hjkj : fs.s j k j = 1 := by
    simpa using (hb.2.2 j k).1 hkj.symm
  have hmul : fs.s i j k * fs.s i k j = 1 :=
    (fs.s_three_eq_one j k i).2.2.symm.trans hjkj
  rcases hbin i k j with h1 | hs_eq
  · exact h1
  · exfalso
    rw [hs_eq] at hmul
    rcases hbin i j k with h1' | hs_eq'
    · rw [h1', one_mul] at hmul
      exact hs1 hmul
    · rw [hs_eq', ← sq] at hmul
      exact hs2 hmul

/-- When there are at most `2` blocks (`k ≤ 2`), `s ^ 2 ≠ 1`, and `s ^ 2 ≠ s`, a binary
$(s1)$-factor system is uniquely determined by its canonical block map `b : Fin n → Fin k`. -/
theorem eq_of_same_block_map_of_card_le_two {fs₁ fs₂ : FactorSystem (Fin n) R}
    (hk : k ≤ 2) (hs2_one : s ^ 2 ≠ 1) (hs2_self : s ^ 2 ≠ s)
    (hbin₁ : fs₁.IsBinary s) (hbin₂ : fs₂.IsBinary s)
    (hb₁ : IsBlockCanonicalForm s fs₁.principalFactorMatrix b)
    (hb₂ : IsBlockCanonicalForm s fs₂.principalFactorMatrix b) :
    fs₁ = fs₂ := by
  have hs1 : s ≠ 1 := fun h ↦ hs2_self (by rw [h, one_pow])
  have htwo : ∀ x y z : Fin k, x = y ∨ x = z ∨ y = z := by
    intro x y z
    rcases k with _ | _ | _ | k
    · exact Fin.elim0 x
    · exact Or.inl (Fin.ext (by omega))
    · fin_cases x <;> fin_cases y <;> fin_cases z <;> decide
    · omega
  ext i k' j
  rcases htwo (b i) (b k') (b j) with hik | hij | hkj
  · rw [s_eq_one_of_left_eq hbin₁ hb₁ hs1 hs2_one hik,
      s_eq_one_of_left_eq hbin₂ hb₂ hs1 hs2_one hik]
  · by_cases hki' : b k' = b i
    · rw [s_eq_one_of_left_eq hbin₁ hb₁ hs1 hs2_one hki'.symm,
        s_eq_one_of_left_eq hbin₂ hb₂ hs1 hs2_one hki'.symm]
    · rw [s_eq_s_of_outer_eq_inner_ne hbin₁ hb₁ hs1 hs2_one hij hki',
        s_eq_s_of_outer_eq_inner_ne hbin₂ hb₂ hs1 hs2_one hij hki']
  · rw [s_eq_one_of_right_eq hbin₁ hb₁ hs1 hs2_one hkj,
      s_eq_one_of_right_eq hbin₂ hb₂ hs1 hs2_one hkj]

end FactorSystem.IsBinary

end Papers.arxiv_2301_03219
