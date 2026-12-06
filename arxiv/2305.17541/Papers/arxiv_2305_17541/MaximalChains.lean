module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Todd Bichoupan,
"Minimal Posets with Prescribed Maximal Chain Cardinalities",
arXiv:2305.17541 (v1), https://arxiv.org/abs/2305.17541.
Original paper copyright (c) 2023 Todd Bichoupan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Multiset.FinsetOps
public import Mathlib.Data.Multiset.Lattice
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.Zorn

import Mathlib.Order.Preorder.Finite
import TauCeti.Order.Chain

/-!
# Maximal Chains, Cardinality Multisets, and Minimal-Cardinality Posets

This module formalizes the maximal-chain definitions and extremal problem statement from Sections 1
and 3 of Todd Bichoupan, *"Minimal Posets with Prescribed Maximal Chain Cardinalities"*
(`arXiv:2305.17541v1`):

1. **Maximal chains on finite posets**:
   for any finite carrier `P` equipped with `≤`, `Papers.«arxiv-2305.17541».maximalChains P`
   collects all maximal chains as finite subsets (`IsMaxChain`), with canonical equivalence
   `maximalChainsEquivFlag` to `Flag P`, extension of arbitrary finite chains to maximal chains
   (`exists_mem_maximalChains_subset`), nonemptiness (`maximalChains_nonempty`), existence of
   minimal/maximal endpoints (`exists_isLeast_and_isGreatest_of_mem_maximalChains`), and
   order-isomorphism transport (`orderIsoMaximalChainsEquiv`).
2. **Multiset of maximal-chain cardinalities**:
   `maxChainCardMultiset P : Multiset ℕ`, cardinality and multiplicity formulas
   (`card_maxChainCardMultiset`, `count_maxChainCardMultiset`), nonemptiness and positivity
   (`maxChainCardMultiset_ne_zero`, `pos_of_mem_maxChainCardMultiset`), order-isomorphism
   invariance (`orderIso_maxChainCardMultiset_eq`), and non-empty `Multiset.sup` totalization
   guards (`sup_mem_of_ne_zero`, `sup_eq_toFinset_max'`, `exists_mem_maximalChains_card_eq_sup`,
   `card_le_sup_maxChainCardMultiset`).
3. **Minimal-cardinality poset realization**:
   the extremal predicate `IsMinCardPosetFor P S`, universe-polymorphic optimality elimination
   (`IsMinCardPosetFor.card_le`), order-isomorphism invariance (`orderIso_isMinCardPosetFor_iff`),
   and concrete realization on finite linear orders `Fin n` (`isMinCardPosetFor_fin`).

## Main declarations

- `Papers.«arxiv-2305.17541».maximalChains`,
  `Papers.«arxiv-2305.17541».maximalChainsEquivFlag`,
  `Papers.«arxiv-2305.17541».exists_mem_maximalChains_subset`,
  `Papers.«arxiv-2305.17541».maximalChains_nonempty`,
  `Papers.«arxiv-2305.17541».nonempty_of_mem_maximalChains`,
  `Papers.«arxiv-2305.17541».exists_isLeast_and_isGreatest_of_mem_maximalChains`,
  `Papers.«arxiv-2305.17541».orderIsoMaximalChainsEquiv`
- `Papers.«arxiv-2305.17541».maxChainCardMultiset`,
  `Papers.«arxiv-2305.17541».card_maxChainCardMultiset`,
  `Papers.«arxiv-2305.17541».count_maxChainCardMultiset`,
  `Papers.«arxiv-2305.17541».maxChainCardMultiset_ne_zero`,
  `Papers.«arxiv-2305.17541».pos_of_mem_maxChainCardMultiset`,
  `Papers.«arxiv-2305.17541».orderIso_maxChainCardMultiset_eq`,
  `Papers.«arxiv-2305.17541».sup_mem_of_ne_zero`,
  `Papers.«arxiv-2305.17541».sup_eq_toFinset_max'`,
  `Papers.«arxiv-2305.17541».exists_mem_maximalChains_card_eq_sup`,
  `Papers.«arxiv-2305.17541».card_le_sup_maxChainCardMultiset`
- `Papers.«arxiv-2305.17541».IsMinCardPosetFor`,
  `Papers.«arxiv-2305.17541».IsMinCardPosetFor.card_le`,
  `Papers.«arxiv-2305.17541».IsMinCardPosetFor.card_eq`,
  `Papers.«arxiv-2305.17541».orderIso_isMinCardPosetFor_iff`,
  `Papers.«arxiv-2305.17541».isMinCardPosetFor_fin`

## Source correspondence

- `arXiv:2305.17541v1`, Section 1 (Background, chains and maximal chains):
  `maximalChains`, `maximalChainsEquivFlag`, `exists_mem_maximalChains_subset`.
- `arXiv:2305.17541v1`, Section 3 (Problem Statement):
  `maxChainCardMultiset`, `IsMinCardPosetFor`, `IsMinCardPosetFor.card_le`.
-/

public section

open Finset Function

namespace Papers.arxiv_2305_17541

/-! ### Maximal Chains on Finite Posets -/

section MaximalChains

/-- The finite set of all maximal chains (represented as finite subsets) of a finite carrier `P`
equipped with a relation `≤`. -/
@[nolint defsWithUnderscore]
noncomputable def maximalChains (P : Type*) [LE P] [Fintype P] : Finset (Finset P) :=
  @Finset.filter (Finset P) (fun C : Finset P ↦ IsMaxChain (· ≤ ·) (C : Set P))
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `maximalChains`. -/
lemma maximalChains_def (P : Type*) [LE P] [Fintype P] :
    maximalChains P =
      @Finset.filter (Finset P) (fun C : Finset P ↦ IsMaxChain (· ≤ ·) (C : Set P))
        (Classical.decPred _) Finset.univ := by
  rfl

/-- A finite subset `C : Finset P` belongs to `maximalChains P` if and only if `(C : Set P)` is a
maximal chain under `≤`. -/
@[simp, grind =]
theorem mem_maximalChains_iff {P : Type*} [LE P] [Fintype P] {C : Finset P} :
    C ∈ maximalChains P ↔ IsMaxChain (· ≤ ·) (C : Set P) := by
  classical
  simp [maximalChains_def]

/-- Every member of `maximalChains P` is a maximal chain as a subset of `P`. -/
theorem isMaxChain_of_mem_maximalChains {P : Type*} [LE P] [Fintype P] {C : Finset P}
    (hC : C ∈ maximalChains P) : IsMaxChain (· ≤ ·) (C : Set P) :=
  mem_maximalChains_iff.mp hC

/-- Every member of `maximalChains P` is a chain in `P`. -/
theorem isChain_of_mem_maximalChains {P : Type*} [LE P] [Fintype P] {C : Finset P}
    (hC : C ∈ maximalChains P) : IsChain (· ≤ ·) (C : Set P) :=
  (mem_maximalChains_iff.mp hC).isChain

/-- Canonical bijection between `maximalChains P` and Mathlib's `Flag P` on a finite type `P`. -/
@[nolint defsWithUnderscore]
noncomputable def maximalChainsEquivFlag (P : Type*) [LE P] [Fintype P] :
    maximalChains P ≃ Flag P where
  toFun C := Flag.ofIsMaxChain (C.1 : Set P) (mem_maximalChains_iff.mp C.2)
  invFun F := by
    classical
    exact ⟨(F : Set P).toFinset, mem_maximalChains_iff.mpr (by simpa using F.maxChain)⟩
  left_inv C := by
    classical
    apply Subtype.ext
    apply Finset.coe_injective
    rw [Set.coe_toFinset]
    rfl
  right_inv F := by
    classical
    ext x
    change x ∈ ((F : Set P).toFinset : Set P) ↔ x ∈ F
    rw [Set.coe_toFinset]
    rfl

@[simp]
theorem coe_maximalChainsEquivFlag_apply {P : Type*} [LE P] [Fintype P] (C : maximalChains P) :
    ((maximalChainsEquivFlag P C : Flag P) : Set P) = (C.1 : Set P) := by
  rfl

@[simp]
theorem coe_maximalChainsEquivFlag_symm_apply {P : Type*} [LE P] [Fintype P] (F : Flag P) :
    (((maximalChainsEquivFlag P).symm F : Finset P) : Set P) = (F : Set P) := by
  classical
  simp [maximalChainsEquivFlag]

/-- Every finite chain `C : Finset P` is contained in at least one maximal chain
`M ∈ maximalChains P`. -/
theorem exists_mem_maximalChains_subset {P : Type*} [LE P] [Fintype P] {C : Finset P}
    (hC : IsChain (· ≤ ·) (C : Set P)) : ∃ M ∈ maximalChains P, C ⊆ M := by
  classical
  obtain ⟨M, hM, hCM⟩ := hC.exists_maxChain
  refine ⟨M.toFinset, mem_maximalChains_iff.mpr (by simpa using hM), fun x hx ↦ ?_⟩
  exact Set.mem_toFinset.mpr (hCM hx)

/-- The set of maximal chains `maximalChains P` is nonempty for every finite type `P` equipped with
`≤`. -/
theorem maximalChains_nonempty {P : Type*} [LE P] [Fintype P] : (maximalChains P).Nonempty := by
  obtain ⟨M, hM, -⟩ := exists_mem_maximalChains_subset (P := P) (C := ∅) (by simp)
  exact ⟨M, hM⟩

/-- On a nonempty finite carrier `P`, every maximal chain `C ∈ maximalChains P` is nonempty. -/
theorem nonempty_of_mem_maximalChains {P : Type*} [LE P] [Fintype P] [Nonempty P] {C : Finset P}
    (hC : C ∈ maximalChains P) : C.Nonempty := by
  rw [← Finset.coe_nonempty]
  exact (mem_maximalChains_iff.mp hC).nonempty_iff.mp ‹Nonempty P›

/-- On a nonempty finite preorder `P`, every maximal chain `C ∈ maximalChains P` possesses a least
element (which is minimal in `P`) and a greatest element (which is maximal in `P`). -/
theorem exists_isLeast_and_isGreatest_of_mem_maximalChains {P : Type*} [Preorder P] [Fintype P]
    [Nonempty P] {C : Finset P} (hC : C ∈ maximalChains P) :
    (∃ x, IsLeast (C : Set P) x ∧ Minimal ⊤ x) ∧ ∃ y, IsGreatest (C : Set P) y ∧ Maximal ⊤ y := by
  have hmax : IsMaxChain (· ≤ ·) (C : Set P) := mem_maximalChains_iff.mp hC
  have hne : (C : Set P).Nonempty := Finset.coe_nonempty.mpr (nonempty_of_mem_maximalChains hC)
  obtain ⟨x, hx⟩ := hmax.isChain.exists_isLeast C.finite_toSet hne
  obtain ⟨y, hy⟩ := hmax.isChain.exists_isGreatest C.finite_toSet hne
  refine ⟨⟨x, hx, trivial, fun z _ hzx ↦ ?_⟩, ⟨y, hy, trivial, fun z _ hyz ↦ ?_⟩⟩
  · have hins : IsChain (· ≤ ·) (insert z (C : Set P)) :=
      hmax.isChain.insert fun w hw _ ↦ .inl (hzx.trans (hx.2 hw))
    exact hx.2 (hmax.2 hins (Set.subset_insert z _) ▸ Set.mem_insert z _)
  · have hins : IsChain (· ≤ ·) (insert z (C : Set P)) :=
      hmax.isChain.insert fun w hw _ ↦ .inr ((hy.2 hw).trans hyz)
    exact hy.2 (hmax.2 hins (Set.subset_insert z _) ▸ Set.mem_insert z _)

/-- On an empty finite carrier `P`, the unique maximal chain is the empty finset `∅`. -/
@[simp]
theorem maximalChains_empty {P : Type*} [LE P] [Fintype P] [IsEmpty P] :
    maximalChains P = {∅} := by
  ext C
  simp only [mem_maximalChains_iff, Finset.mem_singleton]
  refine ⟨fun _ ↦ Finset.eq_empty_of_isEmpty C, ?_⟩
  rintro rfl
  exact ⟨by simp, fun s _ _ ↦ by simpa using (Set.eq_empty_of_isEmpty s).symm⟩

/-- On a finite linear order `L`, `Finset.univ` is the unique maximal chain. -/
theorem maximalChains_eq_singleton_univ {L : Type*} [LinearOrder L] [Fintype L] :
    maximalChains L = {Finset.univ} := by
  have huniv : IsChain (· ≤ ·) (Set.univ : Set L) := fun x _ y _ _ ↦ le_total x y
  ext C
  simp only [mem_maximalChains_iff, Finset.mem_singleton]
  refine ⟨fun hC ↦ Finset.coe_injective ?_, ?_⟩
  · simpa using hC.2 huniv (Set.subset_univ _)
  · rintro rfl
    refine ⟨by simpa using huniv, fun s _ hs ↦ ?_⟩
    rw [Finset.coe_univ] at hs
    simpa using (Set.eq_univ_of_univ_subset hs).symm

/-- An order isomorphism `e : P ≃o Q` between finite carriers induces a canonical cardinality-
preserving bijection `maximalChains P ≃ maximalChains Q`. -/
@[nolint defsWithUnderscore]
def orderIsoMaximalChainsEquiv {P Q : Type*} [LE P] [Fintype P] [LE Q] [Fintype Q]
    (e : P ≃o Q) : maximalChains P ≃ maximalChains Q where
  toFun C :=
    ⟨C.1.map e.toEquiv.toEmbedding, by
      rw [mem_maximalChains_iff, Finset.coe_map]
      exact (mem_maximalChains_iff.mp C.2).image e⟩
  invFun D :=
    ⟨D.1.map e.symm.toEquiv.toEmbedding, by
      rw [mem_maximalChains_iff, Finset.coe_map]
      exact (mem_maximalChains_iff.mp D.2).image e.symm⟩
  left_inv C := by
    ext x
    simp
  right_inv D := by
    ext y
    simp

@[simp]
theorem coe_orderIsoMaximalChainsEquiv_apply {P Q : Type*} [LE P] [Fintype P] [LE Q] [Fintype Q]
    (e : P ≃o Q) (C : maximalChains P) :
    (orderIsoMaximalChainsEquiv e C : Finset Q) = C.1.map e.toEquiv.toEmbedding := by
  rfl

@[simp]
theorem orderIsoMaximalChainsEquiv_symm {P Q : Type*} [LE P] [Fintype P] [LE Q] [Fintype Q]
    (e : P ≃o Q) :
    (orderIsoMaximalChainsEquiv e).symm = orderIsoMaximalChainsEquiv e.symm := by
  rfl

/-- Applying `orderIsoMaximalChainsEquiv e` preserves chain cardinality. -/
theorem card_orderIsoMaximalChainsEquiv_apply {P Q : Type*} [LE P] [Fintype P] [LE Q] [Fintype Q]
    (e : P ≃o Q) (C : maximalChains P) :
    (orderIsoMaximalChainsEquiv e C : Finset Q).card = C.1.card :=
  Finset.card_map _

/-- Image characterization of `maximalChains` under an order isomorphism `e : P ≃o Q`. -/
theorem orderIso_maximalChains_map {P Q : Type*} [LE P] [Fintype P] [LE Q] [Fintype Q]
    (e : P ≃o Q) :
    (maximalChains P).map
        ⟨fun C : Finset P ↦ C.map e.toEquiv.toEmbedding,
          Finset.map_injective e.toEquiv.toEmbedding⟩ =
      maximalChains Q := by
  ext D
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_maximalChains_iff]
  refine ⟨?_, fun hD ↦ ?_⟩
  · rintro ⟨C, hC, rfl⟩
    rw [Finset.coe_map]
    exact hC.image e
  · refine ⟨D.map e.symm.toEquiv.toEmbedding, ?_, ?_⟩
    · rw [Finset.coe_map]
      exact hD.image e.symm
    · ext y
      simp

end MaximalChains

/-! ### Multiset of Maximal-Chain Cardinalities -/

section CardMultiset

/-- The multiset of cardinalities of all maximal chains of a finite carrier `P` equipped with `≤`.
-/
@[nolint defsWithUnderscore]
noncomputable def maxChainCardMultiset (P : Type*) [LE P] [Fintype P] : Multiset ℕ :=
  (maximalChains P).val.map Finset.card

/-- Definitional unfolding of `maxChainCardMultiset`. -/
lemma maxChainCardMultiset_def (P : Type*) [LE P] [Fintype P] :
    maxChainCardMultiset P = (maximalChains P).val.map Finset.card := by
  rfl

/-- The cardinality (counting multiplicities) of `maxChainCardMultiset P` equals the number of
maximal chains of `P`. -/
@[simp]
theorem card_maxChainCardMultiset (P : Type*) [LE P] [Fintype P] :
    (maxChainCardMultiset P).card = (maximalChains P).card := by
  rw [maxChainCardMultiset_def, Multiset.card_map, Finset.card_def]

/-- A natural number `k` belongs to `maxChainCardMultiset P` if and only if some maximal chain of
`P` has cardinality `k`. -/
@[simp, grind =]
theorem mem_maxChainCardMultiset_iff {P : Type*} [LE P] [Fintype P] {k : ℕ} :
    k ∈ maxChainCardMultiset P ↔ ∃ C ∈ maximalChains P, C.card = k := by
  rw [maxChainCardMultiset_def, Multiset.mem_map]
  rfl

/-- The multiplicity of `k` in `maxChainCardMultiset P` equals the number of maximal chains of `P`
having cardinality `k`. -/
theorem count_maxChainCardMultiset (P : Type*) [LE P] [Fintype P] (k : ℕ) :
    Multiset.count k (maxChainCardMultiset P) = #{C ∈ maximalChains P | C.card = k} := by
  rw [maxChainCardMultiset_def, Multiset.count_map, Finset.card_def, Finset.filter_val]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)

/-- For any finite type `P` equipped with `≤`, `maxChainCardMultiset P` is nonzero. -/
theorem maxChainCardMultiset_ne_zero {P : Type*} [LE P] [Fintype P] :
    maxChainCardMultiset P ≠ 0 := by
  obtain ⟨M, hM⟩ := maximalChains_nonempty (P := P)
  exact Multiset.ne_zero_iff_exists_mem.mpr ⟨M.card, mem_maxChainCardMultiset_iff.mpr ⟨M, hM, rfl⟩⟩

/-- On a nonempty finite carrier `P`, every cardinality in `maxChainCardMultiset P` is strictly
positive. -/
theorem pos_of_mem_maxChainCardMultiset {P : Type*} [LE P] [Fintype P] [Nonempty P] {k : ℕ}
    (hk : k ∈ maxChainCardMultiset P) : 0 < k := by
  obtain ⟨C, hC, rfl⟩ := mem_maxChainCardMultiset_iff.mp hk
  exact (nonempty_of_mem_maximalChains hC).card_pos

/-- Order-isomorphic finite carriers have identical maximal-chain cardinality multisets. -/
theorem orderIso_maxChainCardMultiset_eq {P Q : Type*} [LE P] [Fintype P] [LE Q] [Fintype Q]
    (e : P ≃o Q) : maxChainCardMultiset P = maxChainCardMultiset Q := by
  rw [maxChainCardMultiset_def, maxChainCardMultiset_def, ← orderIso_maximalChains_map e,
    Finset.map_val, Multiset.map_map]
  congr 1
  ext C
  exact (Finset.card_map _).symm

/-- On a finite linear order `L`, `maxChainCardMultiset L` is the singleton multiset
`{Fintype.card L}`. -/
theorem maxChainCardMultiset_of_linearOrder {L : Type*} [LinearOrder L] [Fintype L] :
    maxChainCardMultiset L = {Fintype.card L} := by
  rw [maxChainCardMultiset_def, maximalChains_eq_singleton_univ]
  simp

/-- For any nonempty multiset `S : Multiset ℕ`, its supremum `S.sup` is attained as an element of
`S` (guarding the `0` default on the empty multiset). -/
theorem sup_mem_of_ne_zero {S : Multiset ℕ} (hS : S ≠ 0) : S.sup ∈ S := by
  induction S using Multiset.induction_on with
  | empty => exact (hS rfl).elim
  | cons a s ih =>
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    · rw [Multiset.sup_cons]
      rcases le_total a s.sup with hle | hle
      · rw [sup_of_le_right hle]
        exact Multiset.mem_cons_of_mem (ih hs)
      · rw [sup_of_le_left hle]
        exact Multiset.mem_cons_self a s

/-- For any nonempty multiset `S : Multiset ℕ`, `S.sup` coincides with the genuine non-totalized
finite-set maximum `S.toFinset.max'`. -/
theorem sup_eq_toFinset_max' {S : Multiset ℕ} (hS : S ≠ 0) :
    S.sup = S.toFinset.max' (Multiset.toFinset_nonempty.mpr hS) := by
  refine le_antisymm ?_ ?_
  · exact Finset.le_max' _ _ (Multiset.mem_toFinset.mpr (sup_mem_of_ne_zero hS))
  · exact Finset.max'_le _ _ _ fun x hx ↦ Multiset.le_sup (Multiset.mem_toFinset.mp hx)

/-- Every finite carrier `P` equipped with `≤` possesses a maximal chain whose cardinality attains
`(maxChainCardMultiset P).sup`. -/
theorem exists_mem_maximalChains_card_eq_sup {P : Type*} [LE P] [Fintype P] :
    ∃ M ∈ maximalChains P, M.card = (maxChainCardMultiset P).sup :=
  mem_maxChainCardMultiset_iff.mp (sup_mem_of_ne_zero maxChainCardMultiset_ne_zero)

/-- Every finite chain `C : Finset P` has cardinality at most `(maxChainCardMultiset P).sup`. -/
theorem card_le_sup_maxChainCardMultiset {P : Type*} [LE P] [Fintype P] {C : Finset P}
    (hC : IsChain (· ≤ ·) (C : Set P)) : C.card ≤ (maxChainCardMultiset P).sup := by
  obtain ⟨M, hM, hCM⟩ := exists_mem_maximalChains_subset hC
  exact (Finset.card_le_card hCM).trans
    (Multiset.le_sup (mem_maxChainCardMultiset_iff.mpr ⟨M, hM, rfl⟩))

end CardMultiset

/-! ### Minimal-Cardinality Posets with Prescribed Maximal Chain Cardinalities -/

section MinCardPoset

/-- A finite partial order `P` is a minimal-cardinality poset realizing a multiset `S : Multiset ℕ`
if `maxChainCardMultiset P = S` and every finite partial order `Q` realizing `S` has cardinality
at least `Fintype.card P`. -/
@[nolint defsWithUnderscore, expose]
def IsMinCardPosetFor (P : Type*) [PartialOrder P] [Fintype P] (S : Multiset ℕ) : Prop :=
  maxChainCardMultiset P = S ∧
    ∀ (Q : Type) [PartialOrder Q] [Fintype Q], maxChainCardMultiset Q = S →
      Fintype.card P ≤ Fintype.card Q

/-- Definitional unfolding of `IsMinCardPosetFor`. -/
lemma isMinCardPosetFor_def (P : Type*) [PartialOrder P] [Fintype P] (S : Multiset ℕ) :
    IsMinCardPosetFor P S =
      (maxChainCardMultiset P = S ∧
        ∀ (Q : Type) [PartialOrder Q] [Fintype Q], maxChainCardMultiset Q = S →
          Fintype.card P ≤ Fintype.card Q) := by
  rfl

/-- Characterization of `IsMinCardPosetFor`. -/
@[simp, grind =]
theorem isMinCardPosetFor_iff {P : Type*} [PartialOrder P] [Fintype P] {S : Multiset ℕ} :
    IsMinCardPosetFor P S ↔
      maxChainCardMultiset P = S ∧
        ∀ (Q : Type) [PartialOrder Q] [Fintype Q], maxChainCardMultiset Q = S →
          Fintype.card P ≤ Fintype.card Q := by
  rfl

/-- A minimal-cardinality poset realizing `S` has `maxChainCardMultiset P = S`. -/
theorem IsMinCardPosetFor.maxChainCardMultiset_eq {P : Type*} [PartialOrder P] [Fintype P]
    {S : Multiset ℕ} (h : IsMinCardPosetFor P S) : maxChainCardMultiset P = S := by
  exact h.1

/-- **Universe-polymorphic optimality of `IsMinCardPosetFor`**: if `P` is a minimal-cardinality
poset realizing `S`, then for *any* finite partial order `Q : Type*` in any universe with
`maxChainCardMultiset Q = S`, `Fintype.card P ≤ Fintype.card Q`. -/
theorem IsMinCardPosetFor.card_le {P : Type*} [PartialOrder P] [Fintype P] {S : Multiset ℕ}
    (h : IsMinCardPosetFor P S) (Q : Type*) [PartialOrder Q] [Fintype Q]
    (hQ : maxChainCardMultiset Q = S) : Fintype.card P ≤ Fintype.card Q := by
  let n := Fintype.card Q
  let e : Q ≃ Fin n := Fintype.equivFin Q
  let instPO : PartialOrder (Fin n) := PartialOrder.lift e.symm e.symm.injective
  let instFin : Fintype (Fin n) := inferInstance
  let eIso : @OrderIso Q (Fin n) _ instPO.toLE :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        change e.symm (e a) ≤ e.symm (e b) ↔ a ≤ b
        simp }
  have hQ₀ : @maxChainCardMultiset (Fin n) instPO.toLE instFin = S :=
    (@orderIso_maxChainCardMultiset_eq Q (Fin n) _ _ instPO.toLE instFin eIso).symm.trans hQ
  simpa only [Fintype.card_fin] using @h.2 (Fin n) instPO instFin hQ₀

/-- Any two minimal-cardinality posets (in arbitrary universes) realizing the same multiset `S` have
equal cardinalities. -/
theorem IsMinCardPosetFor.card_eq {P Q : Type*} [PartialOrder P] [Fintype P] [PartialOrder Q]
    [Fintype Q] {S : Multiset ℕ} (hP : IsMinCardPosetFor P S) (hQ : IsMinCardPosetFor Q S) :
    Fintype.card P = Fintype.card Q :=
  le_antisymm (hP.card_le Q hQ.1) (hQ.card_le P hP.1)

/-- `IsMinCardPosetFor` is invariant under order isomorphisms (across arbitrary universes). -/
theorem orderIso_isMinCardPosetFor_iff {P Q : Type*} [PartialOrder P] [Fintype P] [PartialOrder Q]
    [Fintype Q] (e : P ≃o Q) {S : Multiset ℕ} :
    IsMinCardPosetFor P S ↔ IsMinCardPosetFor Q S := by
  have hcard : Fintype.card P = Fintype.card Q := Fintype.card_congr e.toEquiv
  have hmc : maxChainCardMultiset P = maxChainCardMultiset Q := orderIso_maxChainCardMultiset_eq e
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hmc.symm.trans h1, fun R _ _ hR ↦ hcard ▸ h2 R hR⟩,
    fun ⟨h1, h2⟩ ↦ ⟨hmc.trans h1, fun R _ _ hR ↦ hcard.symm ▸ h2 R hR⟩⟩

/-- For every `n : ℕ`, the finite linear order `Fin n` is a minimal-cardinality poset realizing the
singleton multiset `{n}`. -/
theorem isMinCardPosetFor_fin (n : ℕ) : IsMinCardPosetFor (Fin n) {n} := by
  have hmc : maxChainCardMultiset (Fin n) = {n} := by
    rw [maxChainCardMultiset_of_linearOrder, Fintype.card_fin]
  refine ⟨hmc, ?_⟩
  intro Q _ _ hQ
  have hn_mem : n ∈ maxChainCardMultiset Q := hQ ▸ Multiset.mem_singleton_self n
  obtain ⟨C, -, rfl⟩ := mem_maxChainCardMultiset_iff.mp hn_mem
  simpa only [Fintype.card_fin] using C.card_le_univ

end MinCardPoset

end Papers.arxiv_2305_17541
