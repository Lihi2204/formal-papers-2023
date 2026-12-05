module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: X. Wu, W. Lu, X. P. Qin, X. W. Cao,
   "Minimal Linear Codes Constructed from hierarchical posets with two levels", arXiv:2305.05317
   (v1), https://arxiv.org/abs/2305.05317v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Order.UpperLower.CompleteLattice

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card

/-!
# Order Ideals, Two-Level Hierarchical Posets, and Defining Sets

This module defines the core poset and binary-vector structures from Sections 2.1, 2.2, and 3 of
X. Wu, W. Lu, X. P. Qin, and X. W. Cao, *"Minimal Linear Codes Constructed from hierarchical posets
with two levels"* (`arXiv:2305.05317v1`), formalized under standard Lean axioms inside
`namespace Papers.arxiv_2305_05317`:

1. **Order ideals of posets**: `IsOrderIdeal`, the bundled `OrderIdeal` structure extending
   `LowerSet α` with `SetLike`, `PartialOrder`, and `@[ext]`, generated order ideals
   `orderIdealClosure` ($\langle E \rangle$), principal sub-ideal collections `subIdeals`
   ($I(\mathbb{P})$), and family sub-ideal unions `familySubIdeals`
   ($\mathcal{I}(\mathbb{P}) = \bigcup_{I \in \mathcal{I}} I(\mathbb{P})$).
2. **Binary support bijection and vector-space splitting**: `supportEquiv` ($\mathbf{v} \mapsto
   \mathrm{Suppt}(\mathbf{v})$), `finSplitEquiv m l` decomposing `Fin (m + l) → ZMod 2` into lower
   and upper components, and `dotProduct_finSplitEquiv`.
3. **Hierarchical posets with two levels $\mathbb{H}(m, n)$**: `HierPoset m n`, its lower level
   `HierPoset.lowerLevel` ($U = \{1, \dots, m\}$) and upper level `HierPoset.upperLevel`
   ($V = \{m + 1, \dots, n\}$), coordinate splitting `hierVecEquiv` and `splitEquiv`, upper-ideal
   constructor `upperIdeal`, and sub-ideal vector sets `lowerSubIdealVecs` and
   `orderSubIdealVecs`.
4. **Section 3 defining sets**: `definingSetD0` ($D_0$), `definingSetD1` ($D_1$),
   `definingSetD` ($D = D_0 \cup D_1$), and `complOrderIdealSet`
   ($2^{[n]} \setminus \mathcal{I}(\mathbb{P})$).

## Main declarations

* `Papers.arxiv_2305_05317.IsOrderIdeal`, `Papers.arxiv_2305_05317.OrderIdeal`,
  `Papers.arxiv_2305_05317.orderIdealClosure`, `Papers.arxiv_2305_05317.subIdeals`,
  `Papers.arxiv_2305_05317.familySubIdeals`,
  `Papers.arxiv_2305_05317.familySubIdeals_eq_biUnion`.
* `Papers.arxiv_2305_05317.supportEquiv`, `Papers.arxiv_2305_05317.finSplitEquiv`,
  `Papers.arxiv_2305_05317.dotProduct_finSplitEquiv`.
* `Papers.arxiv_2305_05317.HierPoset`, `Papers.arxiv_2305_05317.HierPoset.lowerLevel`,
  `Papers.arxiv_2305_05317.HierPoset.upperLevel`, `Papers.arxiv_2305_05317.hierVecEquiv`,
  `Papers.arxiv_2305_05317.splitEquiv`, `Papers.arxiv_2305_05317.dotProduct_splitEquiv`,
  `Papers.arxiv_2305_05317.upperIdeal`, `Papers.arxiv_2305_05317.lowerSubIdealVecs`,
  `Papers.arxiv_2305_05317.orderSubIdealVecs`.
* `Papers.arxiv_2305_05317.definingSetD0`, `Papers.arxiv_2305_05317.definingSetD1`,
  `Papers.arxiv_2305_05317.definingSetD`, `Papers.arxiv_2305_05317.complOrderIdealSet`.

## Source correspondence

* `main.tex` (`arXiv:2305.05317v1`):
  * Section 2.1: `IsOrderIdeal`, `OrderIdeal`, `orderIdealClosure`, `subIdeals`,
    `familySubIdeals`, `familySubIdeals_eq_biUnion`, `supportEquiv`.
  * Section 2.2: `HierPoset`, `HierPoset.lowerLevel`, `HierPoset.upperLevel`, `finSplitEquiv`,
    `hierVecEquiv`, `splitEquiv`, `upperIdeal`, `lowerSubIdealVecs`, `orderSubIdealVecs`.
  * Section 3 (equations (1)–(3)): `complOrderIdealSet`, `definingSetD0`, `definingSetD1`,
    `definingSetD`.

## Formalization Notes

None in definitions; see `README.md#formalization-notes` and `PosetIdeals.lean` for the
role of `0` in `orderSubIdealVecs` versus `lowerSubIdealVecs`.
-/

public section

namespace Papers.arxiv_2305_05317

open Finset Matrix Set

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_ne_zero_iff_eq_one {x : ZMod 2} : x ≠ 0 ↔ x = 1 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> decide

/-! ### 1. Order ideals of a poset -/

section OrderIdeals

variable {α : Type*}

/-- A subset `I : Set α` is an *order ideal* if it is downward closed (`IsLowerSet I`) and
nonempty. -/
def IsOrderIdeal [LE α] (I : Set α) : Prop :=
  IsLowerSet I ∧ I.Nonempty

/-- Definitional expansion of `IsOrderIdeal`. -/
theorem isOrderIdeal_def [LE α] (I : Set α) :
    IsOrderIdeal I = (IsLowerSet I ∧ I.Nonempty) := by
  rfl

/-- Unfolding characterization of `IsOrderIdeal`. -/
@[simp, grind =]
theorem isOrderIdeal_iff [LE α] {I : Set α} :
    IsOrderIdeal I ↔ IsLowerSet I ∧ I.Nonempty := by
  rfl

/-- An order ideal of a preorder `α` is a nonempty downward-closed subset of `α`. -/
@[ext]
structure OrderIdeal (α : Type*) [LE α] extends LowerSet α where
  /-- The underlying set of an order ideal is nonempty. -/
  nonempty' : carrier.Nonempty

namespace OrderIdeal

variable [LE α]

/-- Coercion of an `OrderIdeal α` to its underlying `Set α`. -/
instance instSetLike : SetLike (OrderIdeal α) α where
  coe I := I.carrier
  coe_injective I J h := by
    cases I
    cases J
    congr
    exact SetLike.coe_injective h

/-- Partial order on `OrderIdeal α` by subset inclusion. -/
instance instPartialOrder : PartialOrder (OrderIdeal α) :=
  .ofSetLike (OrderIdeal α)

@[simp]
theorem coe_mk (L : LowerSet α) (h : L.carrier.Nonempty) :
    ((⟨L, h⟩ : OrderIdeal α) : Set α) = L := by
  rfl

@[simp]
theorem mem_mk (L : LowerSet α) (h : L.carrier.Nonempty) (x : α) :
    x ∈ (⟨L, h⟩ : OrderIdeal α) ↔ x ∈ L := by
  rfl

@[simp]
theorem coe_toLowerSet (I : OrderIdeal α) : (I.toLowerSet : Set α) = I := by
  rfl

/-- Every `OrderIdeal α` is downward closed. -/
theorem isLowerSet (I : OrderIdeal α) : IsLowerSet (I : Set α) :=
  I.lower'

/-- Every `OrderIdeal α` is nonempty. -/
theorem nonempty (I : OrderIdeal α) : (I : Set α).Nonempty :=
  I.nonempty'

/-- Every `OrderIdeal α` satisfies `IsOrderIdeal`. -/
theorem isOrderIdeal (I : OrderIdeal α) : IsOrderIdeal (I : Set α) :=
  ⟨I.isLowerSet, I.nonempty⟩

/-- Downward closure property of `OrderIdeal α`. -/
theorem mem_of_le {I : OrderIdeal α} {x y : α} (hxy : x ≤ y) (hy : y ∈ I) : x ∈ I :=
  I.isLowerSet hxy hy

/-- Subset inclusion on `OrderIdeal α` coincides with `≤`. -/
theorem coe_subset_coe {I J : OrderIdeal α} : (I : Set α) ⊆ J ↔ I ≤ J := by
  rfl

end OrderIdeal

/-- Construct an `OrderIdeal α` from a set satisfying `IsOrderIdeal`. -/
def IsOrderIdeal.toOrderIdeal [LE α] {I : Set α} (h : IsOrderIdeal I) : OrderIdeal α :=
  ⟨⟨I, h.1⟩, h.2⟩

@[simp]
theorem IsOrderIdeal.mem_toOrderIdeal [LE α] {I : Set α} (h : IsOrderIdeal I) {x : α} :
    x ∈ h.toOrderIdeal ↔ x ∈ I := by
  rfl

@[simp]
theorem IsOrderIdeal.coe_toOrderIdeal [LE α] {I : Set α} (h : IsOrderIdeal I) :
    (h.toOrderIdeal : Set α) = I := by
  rfl

/-- Two distinct elements `x` and `y` in a preorder are *comparable* if `x ≤ y` or `y ≤ x`. -/
def AreComparable [LE α] (x y : α) : Prop :=
  x ≤ y ∨ y ≤ x

/-- Definitional expansion of `AreComparable`. -/
theorem areComparable_def [LE α] (x y : α) :
    AreComparable x y = (x ≤ y ∨ y ≤ x) := by
  rfl

@[simp, grind =]
theorem areComparable_iff [LE α] {x y : α} :
    AreComparable x y ↔ x ≤ y ∨ y ≤ x := by
  rfl

/-- The smallest order ideal $\langle E \rangle$ containing a nonempty subset `E : Set α` of a
preorder `α`. -/
def orderIdealClosure [Preorder α] (E : Set α) (hE : E.Nonempty) : OrderIdeal α where
  carrier := {x : α | ∃ y ∈ E, x ≤ y}
  lower' := by
    rintro a b hab ⟨y, hyE, hby⟩
    exact ⟨y, hyE, hab.trans hby⟩
  nonempty' := by
    obtain ⟨y, hyE⟩ := hE
    exact ⟨y, y, hyE, le_rfl⟩

@[simp]
theorem mem_orderIdealClosure [Preorder α] {E : Set α} (hE : E.Nonempty) {x : α} :
    x ∈ orderIdealClosure E hE ↔ ∃ y ∈ E, x ≤ y := by
  rfl

/-- Every element of `E` belongs to `orderIdealClosure E hE`. -/
theorem subset_orderIdealClosure [Preorder α] {E : Set α} (hE : E.Nonempty) :
    E ⊆ orderIdealClosure E hE :=
  fun x hx ↦ ⟨x, hx, le_rfl⟩

/-- `orderIdealClosure E hE` is the smallest order ideal containing `E`. -/
theorem orderIdealClosure_le [Preorder α] {E : Set α} (hE : E.Nonempty) {I : OrderIdeal α}
    (hEI : E ⊆ I) : orderIdealClosure E hE ≤ I := by
  rintro x ⟨y, hyE, hxy⟩
  exact I.mem_of_le hxy (hEI hyE)

/-- The set $I(\mathbb{P})$ of all order ideals of `α` contained in `I`. -/
def subIdeals [LE α] (I : OrderIdeal α) : Set (OrderIdeal α) :=
  {J : OrderIdeal α | J ≤ I}

/-- Definitional expansion of `subIdeals`. -/
theorem subIdeals_def [LE α] (I : OrderIdeal α) :
    subIdeals I = {J : OrderIdeal α | J ≤ I} := by
  rfl

@[simp, grind =]
theorem mem_subIdeals_iff [LE α] {I J : OrderIdeal α} :
    J ∈ subIdeals I ↔ J ≤ I := by
  rfl

/-- For a family $\mathcal{I}$ of order ideals of `α`, $\mathcal{I}(\mathbb{P})$ is the set of
order ideals contained in some member of $\mathcal{I}$. -/
def familySubIdeals [LE α] (ℐ : Set (OrderIdeal α)) : Set (OrderIdeal α) :=
  {J : OrderIdeal α | ∃ I ∈ ℐ, J ≤ I}

/-- Definitional expansion of `familySubIdeals`. -/
theorem familySubIdeals_def [LE α] (ℐ : Set (OrderIdeal α)) :
    familySubIdeals ℐ = {J : OrderIdeal α | ∃ I ∈ ℐ, J ≤ I} := by
  rfl

@[simp, grind =]
theorem mem_familySubIdeals_iff [LE α] {ℐ : Set (OrderIdeal α)} {J : OrderIdeal α} :
    J ∈ familySubIdeals ℐ ↔ ∃ I ∈ ℐ, J ≤ I := by
  rfl

/-- $\mathcal{I}(\mathbb{P})$ equals the union $\bigcup_{I \in \mathcal{I}} I(\mathbb{P})$. -/
theorem familySubIdeals_eq_biUnion [LE α] (ℐ : Set (OrderIdeal α)) :
    familySubIdeals ℐ = ⋃ I ∈ ℐ, subIdeals I := by
  ext J
  simp

end OrderIdeals

/-! ### 2. Binary support bijection and vector-space splitting -/

section SupportAndSplitting

/-- Canonical bijection between binary vectors `α → ZMod 2` and subsets `Set α`, sending each
vector to its support $\mathrm{Suppt}(\mathbf{v})$. -/
noncomputable def supportEquiv (α : Type*) : (α → ZMod 2) ≃ Set α where
  toFun := Function.support
  invFun S x := by
    classical
    exact if x ∈ S then 1 else 0
  left_inv v := by
    ext x
    by_cases hx : v x = 0 <;> simp [hx, zmod2_ne_zero_iff_eq_one.mp]
  right_inv S := by
    ext x
    by_cases hx : x ∈ S <;> simp [hx]

@[simp]
theorem supportEquiv_apply {α : Type*} (v : α → ZMod 2) :
    supportEquiv α v = Function.support v := by
  rfl

/-- Characterization of nonzero coordinates of `(supportEquiv α).symm S`. -/
theorem mem_supportEquiv_symm {α : Type*} (S : Set α) (x : α) :
    (supportEquiv α).symm S x ≠ 0 ↔ x ∈ S := by
  by_cases hx : x ∈ S <;> simp [supportEquiv, hx]

@[simp]
theorem supportEquiv_symm_apply_eq_zero {α : Type*} (S : Set α) (x : α) :
    (supportEquiv α).symm S x = 0 ↔ x ∉ S := by
  by_cases hx : x ∈ S <;> simp [supportEquiv, hx]

@[simp]
theorem supportEquiv_symm_apply_eq_one {α : Type*} (S : Set α) (x : α) :
    (supportEquiv α).symm S x = 1 ↔ x ∈ S := by
  by_cases hx : x ∈ S <;> simp [supportEquiv, hx]

/-- Canonical $\mathbb{F}_2$-linear isomorphism decomposing `Fin (m + l) → ZMod 2` into its
lower-level part `Fin m → ZMod 2` and upper-level part `Fin l → ZMod 2`. -/
def finSplitEquiv (m l : ℕ) :
    (Fin (m + l) → ZMod 2) ≃ₗ[ZMod 2] ((Fin m → ZMod 2) × (Fin l → ZMod 2)) where
  toFun v := (fun i ↦ v ⟨i.1, by omega⟩, fun j ↦ v ⟨m + j.1, by omega⟩)
  invFun p x := if h : x.1 < m then p.1 ⟨x.1, h⟩ else p.2 ⟨x.1 - m, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by
    ext x
    by_cases h : x.1 < m
    · simp [h]
    · have hsub : m + (x.1 - m) = x.1 := by omega
      simp [h, hsub]
  right_inv p := by
    ext i
    · simp [i.2]
    · have hnot : ¬ (m + i.1 < m) := by omega
      have hsub : m + i.1 - m = i.1 := by omega
      simp [hnot, hsub]

@[simp]
theorem finSplitEquiv_apply_fst (m l : ℕ) (v : Fin (m + l) → ZMod 2) (i : Fin m) :
    (finSplitEquiv m l v).1 i = v ⟨i.1, by omega⟩ := by
  rfl

@[simp]
theorem finSplitEquiv_apply_snd (m l : ℕ) (v : Fin (m + l) → ZMod 2) (j : Fin l) :
    (finSplitEquiv m l v).2 j = v ⟨m + j.1, by omega⟩ := by
  rfl

@[simp]
theorem finSplitEquiv_symm_apply_lt {m l : ℕ} (β : Fin m → ZMod 2) (γ : Fin l → ZMod 2)
    {x : Fin (m + l)} (hx : x.1 < m) :
    (finSplitEquiv m l).symm (β, γ) x = β ⟨x.1, hx⟩ := by
  simp [finSplitEquiv, hx]

@[simp]
theorem finSplitEquiv_symm_apply_ge {m l : ℕ} (β : Fin m → ZMod 2) (γ : Fin l → ZMod 2)
    {x : Fin (m + l)} (hx : m ≤ x.1) :
    (finSplitEquiv m l).symm (β, γ) x = γ ⟨x.1 - m, by omega⟩ := by
  have hnot : ¬ (x.1 < m) := by omega
  simp [finSplitEquiv, hnot]

@[simp]
theorem finSplitEquiv_symm_zero (m l : ℕ) :
    (finSplitEquiv m l).symm (0, 0) = 0 :=
  (finSplitEquiv m l).symm.map_zero

/-- Dot product on `Fin (m + l) → ZMod 2` splits as the sum of the dot products on the
lower and upper components. -/
theorem dotProduct_finSplitEquiv {m l : ℕ} (u₁ v₁ : Fin m → ZMod 2) (u₂ v₂ : Fin l → ZMod 2) :
    (finSplitEquiv m l).symm (u₁, u₂) ⬝ᵥ (finSplitEquiv m l).symm (v₁, v₂) =
      u₁ ⬝ᵥ v₁ + u₂ ⬝ᵥ v₂ := by
  simp only [dotProduct]
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (Fin.castAdd l i : Fin (m + l)).1 < m := i.2
    rw [finSplitEquiv_symm_apply_lt u₁ u₂ hi, finSplitEquiv_symm_apply_lt v₁ v₂ hi]
    rfl
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : m ≤ (Fin.natAdd m j : Fin (m + l)).1 := Nat.le_add_right m j.1
    rw [finSplitEquiv_symm_apply_ge u₁ u₂ hj, finSplitEquiv_symm_apply_ge v₁ v₂ hj]
    have hsub : m + j.1 - m = j.1 := by omega
    simp [hsub]

end SupportAndSplitting

/-! ### 3. Hierarchical posets with two levels -/

section HierPoset

/-- The hierarchical poset $\mathbb{H}(m, n) = ([n], \preceq)$ with two levels, where
`U = {x | x.toFin.1 < m}` is the lower level and `V = {x | m ≤ x.toFin.1}` is the upper
level. -/
@[ext]
structure HierPoset (_m n : ℕ) : Type where
  /-- Underlying coordinate in `Fin n`. -/
  toFin : Fin n
  deriving DecidableEq

namespace HierPoset

/-- Canonical equivalence between `HierPoset m n` and `Fin n`. -/
def equivFin (m n : ℕ) : HierPoset m n ≃ Fin n where
  toFun := HierPoset.toFin
  invFun := HierPoset.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem equivFin_apply (m n : ℕ) (x : HierPoset m n) :
    equivFin m n x = x.toFin := by
  rfl

@[simp]
theorem equivFin_symm_apply (m n : ℕ) (i : Fin n) :
    (equivFin m n).symm i = ⟨i⟩ := by
  rfl

/-- Finite type instance on `HierPoset m n`. -/
instance instFintype (m n : ℕ) : Fintype (HierPoset m n) :=
  Fintype.ofEquiv (Fin n) (equivFin m n).symm

@[simp]
theorem card_eq (m n : ℕ) : Fintype.card (HierPoset m n) = n :=
  (Fintype.card_congr (equivFin m n)).trans (Fintype.card_fin n)

/-- Partial order on `HierPoset m n`: `x ≤ y` iff `x = y` or `x` lies in the lower level and `y`
lies in the upper level. -/
instance instPartialOrder (m n : ℕ) : PartialOrder (HierPoset m n) where
  le x y := x = y ∨ (x.toFin.1 < m ∧ m ≤ y.toFin.1)
  le_refl _ := Or.inl rfl
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | ⟨_, hx2⟩
    · rfl
    · rcases hyx with rfl | ⟨hy1, _⟩
      · rfl
      · omega
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | ⟨hx, _⟩
    · exact hyz
    · rcases hyz with rfl | ⟨_, hz⟩
      · exact Or.inr ⟨hx, by assumption⟩
      · exact Or.inr ⟨hx, hz⟩

/-- Decidable partial order relation on `HierPoset m n`. -/
instance instDecidableLE (m n : ℕ) :
    DecidableRel ((· ≤ ·) : HierPoset m n → HierPoset m n → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x = y ∨ (x.toFin.1 < m ∧ m ≤ y.toFin.1)))

/-- Characterization of `≤` in `HierPoset m n`. -/
@[simp, grind =]
theorem le_iff {m n : ℕ} {x y : HierPoset m n} :
    x ≤ y ↔ x = y ∨ (x.toFin.1 < m ∧ m ≤ y.toFin.1) := by
  rfl

/-- Characterization of `<` in `HierPoset m n`: `x < y` iff `x` is in the lower level and `y` is in
the upper level. -/
@[simp, grind =]
theorem lt_iff {m n : ℕ} {x y : HierPoset m n} :
    x < y ↔ x.toFin.1 < m ∧ m ≤ y.toFin.1 := by
  rw [lt_iff_le_not_ge, le_iff, le_iff]
  constructor
  · rintro ⟨rfl | h, hge⟩
    · exact absurd (Or.inl rfl) hge
    · exact h
  · rintro ⟨hx, hy⟩
    refine ⟨Or.inr ⟨hx, hy⟩, ?_⟩
    rintro (rfl | ⟨hy', hx'⟩) <;> omega

/-- The lower level $U = \{1, \dots, m\}$ of `HierPoset m n`. -/
def lowerLevel (m n : ℕ) : Set (HierPoset m n) :=
  {x | x.toFin.1 < m}

/-- Definitional expansion of `HierPoset.lowerLevel`. -/
theorem lowerLevel_def (m n : ℕ) :
    lowerLevel m n = {x | x.toFin.1 < m} := by
  rfl

/-- The upper level $V = \{m + 1, \dots, n\}$ of `HierPoset m n`. -/
def upperLevel (m n : ℕ) : Set (HierPoset m n) :=
  {x | m ≤ x.toFin.1}

/-- Definitional expansion of `HierPoset.upperLevel`. -/
theorem upperLevel_def (m n : ℕ) :
    upperLevel m n = {x | m ≤ x.toFin.1} := by
  rfl

@[simp, grind =]
theorem mem_lowerLevel_iff {m n : ℕ} {x : HierPoset m n} :
    x ∈ lowerLevel m n ↔ x.toFin.1 < m := by
  rfl

@[simp, grind =]
theorem mem_upperLevel_iff {m n : ℕ} {x : HierPoset m n} :
    x ∈ upperLevel m n ↔ m ≤ x.toFin.1 := by
  rfl

/-- `lowerLevel m n` and `upperLevel m n` are disjoint. -/
theorem lowerLevel_disjoint_upperLevel (m n : ℕ) :
    Disjoint (lowerLevel m n) (upperLevel m n) := by
  rw [Set.disjoint_left]
  intro x hxU hxV
  rw [mem_lowerLevel_iff] at hxU
  rw [mem_upperLevel_iff] at hxV
  omega

/-- `lowerLevel m n` and `upperLevel m n` cover `HierPoset m n`. -/
@[simp]
theorem lowerLevel_union_upperLevel (m n : ℕ) :
    lowerLevel m n ∪ upperLevel m n = Set.univ := by
  ext x
  simp only [mem_union, mem_lowerLevel_iff, mem_upperLevel_iff, mem_univ, iff_true]
  omega

/-- Distinct elements in `lowerLevel m n` are incomparable. -/
theorem lowerLevel_incomparable {m n : ℕ} {x y : HierPoset m n}
    (hx : x ∈ lowerLevel m n) (hy : y ∈ lowerLevel m n) (hne : x ≠ y) :
    ¬ AreComparable x y := by
  rw [areComparable_iff]
  rw [mem_lowerLevel_iff] at hx hy
  rintro ((rfl | ⟨_, hy'⟩) | (rfl | ⟨_, hx'⟩))
  · exact hne rfl
  · omega
  · exact hne rfl
  · omega

/-- Distinct elements in `upperLevel m n` are incomparable. -/
theorem upperLevel_incomparable {m n : ℕ} {x y : HierPoset m n}
    (hx : x ∈ upperLevel m n) (hy : y ∈ upperLevel m n) (hne : x ≠ y) :
    ¬ AreComparable x y := by
  rw [areComparable_iff]
  rw [mem_upperLevel_iff] at hx hy
  rintro ((rfl | ⟨hx', _⟩) | (rfl | ⟨hy', _⟩))
  · exact hne rfl
  · omega
  · exact hne rfl
  · omega

/-- Every element of `lowerLevel m n` is strictly less than every element of `upperLevel m n`. -/
theorem lower_lt_upper {m n : ℕ} {x y : HierPoset m n}
    (hx : x ∈ lowerLevel m n) (hy : y ∈ upperLevel m n) :
    x < y :=
  lt_iff.mpr ⟨hx, hy⟩

end HierPoset

/-- Canonical $\mathbb{F}_2$-linear equivalence identifying `HierPoset m n → ZMod 2` with
`Fin n → ZMod 2`. -/
def hierVecEquiv (m n : ℕ) : (HierPoset m n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun v i := v ⟨i⟩
  invFun v x := v x.toFin
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem hierVecEquiv_apply (m n : ℕ) (v : HierPoset m n → ZMod 2) (i : Fin n) :
    hierVecEquiv m n v i = v ⟨i⟩ := by
  rfl

@[simp]
theorem hierVecEquiv_symm_apply (m n : ℕ) (v : Fin n → ZMod 2) (x : HierPoset m n) :
    (hierVecEquiv m n).symm v x = v x.toFin := by
  rfl

/-- Canonical $\mathbb{F}_2$-linear isomorphism between `HierPoset m (m + l) → ZMod 2` and
`(Fin m → ZMod 2) × (Fin l → ZMod 2)`, decomposing a vector into its lower-level and upper-level
components. -/
def splitEquiv (m l : ℕ) :
    (HierPoset m (m + l) → ZMod 2) ≃ₗ[ZMod 2] ((Fin m → ZMod 2) × (Fin l → ZMod 2)) :=
  (hierVecEquiv m (m + l)).trans (finSplitEquiv m l)

@[simp]
theorem splitEquiv_apply_fst (m l : ℕ) (v : HierPoset m (m + l) → ZMod 2) (i : Fin m) :
    (splitEquiv m l v).1 i = v ⟨⟨i.1, by omega⟩⟩ := by
  rfl

@[simp]
theorem splitEquiv_apply_snd (m l : ℕ) (v : HierPoset m (m + l) → ZMod 2) (j : Fin l) :
    (splitEquiv m l v).2 j = v ⟨⟨m + j.1, by omega⟩⟩ := by
  rfl

@[simp]
theorem splitEquiv_symm_apply_lt {m l : ℕ} (β : Fin m → ZMod 2) (γ : Fin l → ZMod 2)
    {x : HierPoset m (m + l)} (hx : x.toFin.1 < m) :
    (splitEquiv m l).symm (β, γ) x = β ⟨x.toFin.1, hx⟩ :=
  finSplitEquiv_symm_apply_lt β γ hx

@[simp]
theorem splitEquiv_symm_apply_ge {m l : ℕ} (β : Fin m → ZMod 2) (γ : Fin l → ZMod 2)
    {x : HierPoset m (m + l)} (hx : m ≤ x.toFin.1) :
    (splitEquiv m l).symm (β, γ) x = γ ⟨x.toFin.1 - m, by omega⟩ :=
  finSplitEquiv_symm_apply_ge β γ hx

@[simp]
theorem splitEquiv_symm_zero (m l : ℕ) :
    (splitEquiv m l).symm (0, 0) = 0 :=
  (splitEquiv m l).symm.map_zero

@[simp]
theorem hierVecEquiv_symm_finSplitEquiv_symm (m l : ℕ)
    (β : Fin m → ZMod 2) (γ : Fin l → ZMod 2) :
    (hierVecEquiv m (m + l)).symm ((finSplitEquiv m l).symm (β, γ)) =
      (splitEquiv m l).symm (β, γ) := by
  rfl

/-- Dot product on `HierPoset m (m + l) → ZMod 2` splits as the sum of the dot products on the
lower and upper components. -/
theorem dotProduct_splitEquiv {m l : ℕ} (u₁ v₁ : Fin m → ZMod 2) (u₂ v₂ : Fin l → ZMod 2) :
    (splitEquiv m l).symm (u₁, u₂) ⬝ᵥ (splitEquiv m l).symm (v₁, v₂) =
      u₁ ⬝ᵥ v₁ + u₂ ⬝ᵥ v₂ := by
  have h : ∀ a b : Fin (m + l) → ZMod 2,
      (hierVecEquiv m (m + l)).symm a ⬝ᵥ (hierVecEquiv m (m + l)).symm b = a ⬝ᵥ b := by
    intro a b
    simp only [dotProduct]
    exact Fintype.sum_equiv (HierPoset.equivFin m (m + l)) _ _ fun _ ↦ rfl
  change (hierVecEquiv m (m + l)).symm ((finSplitEquiv m l).symm (u₁, u₂)) ⬝ᵥ
      (hierVecEquiv m (m + l)).symm ((finSplitEquiv m l).symm (v₁, v₂)) =
    u₁ ⬝ᵥ v₁ + u₂ ⬝ᵥ v₂
  rw [h, dotProduct_finSplitEquiv]

/-- Given `B : Finset (Fin l)` with `B.Nonempty`, the order ideal `[m] ∪ B` of
`HierPoset m (m + l)`. -/
def upperIdeal (m l : ℕ) (B : Finset (Fin l)) (hB : B.Nonempty) :
    OrderIdeal (HierPoset m (m + l)) where
  carrier := {x | x.toFin.1 < m ∨ ∃ j ∈ B, x.toFin.1 = m + j.1}
  lower' := by
    rintro y x hxy (hyU | ⟨j, hjB, hyV⟩)
    · rcases hxy with rfl | ⟨hxU, _⟩
      · exact Or.inl hyU
      · exact Or.inl hxU
    · rcases hxy with rfl | ⟨hxU, _⟩
      · exact Or.inr ⟨j, hjB, hyV⟩
      · exact Or.inl hxU
  nonempty' := by
    obtain ⟨j, hjB⟩ := hB
    exact ⟨⟨⟨m + j.1, by omega⟩⟩, Or.inr ⟨j, hjB, rfl⟩⟩

@[simp]
theorem mem_upperIdeal_iff {m l : ℕ} {B : Finset (Fin l)} (hB : B.Nonempty)
    {x : HierPoset m (m + l)} :
    x ∈ upperIdeal m l B hB ↔ x.toFin.1 < m ∨ ∃ j ∈ B, x.toFin.1 = m + j.1 := by
  rfl

/-- Given `B : Finset (Fin l)`, the set of vectors in `HierPoset m (m + l) → ZMod 2` whose support
is a downward-closed subset contained in `[m] ∪ B`. -/
def lowerSubIdealVecs (m l : ℕ) (B : Finset (Fin l)) : Set (HierPoset m (m + l) → ZMod 2) :=
  {v | IsLowerSet (Function.support v) ∧
    ∀ j : Fin l, v ⟨⟨m + j.1, by omega⟩⟩ ≠ 0 → j ∈ B}

/-- Definitional expansion of `lowerSubIdealVecs`. -/
theorem lowerSubIdealVecs_def (m l : ℕ) (B : Finset (Fin l)) :
    lowerSubIdealVecs m l B =
      {v | IsLowerSet (Function.support v) ∧
        ∀ j : Fin l, v ⟨⟨m + j.1, by omega⟩⟩ ≠ 0 → j ∈ B} := by
  rfl

@[simp, grind =]
theorem mem_lowerSubIdealVecs_iff {m l : ℕ} {B : Finset (Fin l)}
    {v : HierPoset m (m + l) → ZMod 2} :
    v ∈ lowerSubIdealVecs m l B ↔
      IsLowerSet (Function.support v) ∧ ∀ j : Fin l, v ⟨⟨m + j.1, by omega⟩⟩ ≠ 0 → j ∈ B := by
  rfl

/-- Given `B : Finset (Fin l)`, the set of vectors in `HierPoset m (m + l) → ZMod 2` whose support
is a nonempty order ideal contained in `[m] ∪ B`. -/
def orderSubIdealVecs (m l : ℕ) (B : Finset (Fin l)) : Set (HierPoset m (m + l) → ZMod 2) :=
  {v | IsOrderIdeal (Function.support v) ∧
    ∀ j : Fin l, v ⟨⟨m + j.1, by omega⟩⟩ ≠ 0 → j ∈ B}

/-- Definitional expansion of `orderSubIdealVecs`. -/
theorem orderSubIdealVecs_def (m l : ℕ) (B : Finset (Fin l)) :
    orderSubIdealVecs m l B =
      {v | IsOrderIdeal (Function.support v) ∧
        ∀ j : Fin l, v ⟨⟨m + j.1, by omega⟩⟩ ≠ 0 → j ∈ B} := by
  rfl

@[simp, grind =]
theorem mem_orderSubIdealVecs_iff {m l : ℕ} {B : Finset (Fin l)}
    {v : HierPoset m (m + l) → ZMod 2} :
    v ∈ orderSubIdealVecs m l B ↔
      IsOrderIdeal (Function.support v) ∧ ∀ j : Fin l, v ⟨⟨m + j.1, by omega⟩⟩ ≠ 0 → j ∈ B := by
  rfl

end HierPoset

/-! ### 4. Defining sets $D_0$, $D_1$, $D$ and order-ideal complements -/

section DefiningSets

/-- The base defining set $D_0 = \{(\beta, \gamma) \in \mathbb{F}_2^m \oplus \mathbb{F}_2^l \mid
\beta \neq \mathbf{1} \wedge \gamma \neq \mathbf{0}\}$ viewed in `Fin (m + l) → ZMod 2`. -/
def definingSetD0 (m l : ℕ) : Set (Fin (m + l) → ZMod 2) :=
  {v | (finSplitEquiv m l v).1 ≠ 1 ∧ (finSplitEquiv m l v).2 ≠ 0}

/-- Definitional expansion of `definingSetD0`. -/
theorem definingSetD0_def (m l : ℕ) :
    definingSetD0 m l = {v | (finSplitEquiv m l v).1 ≠ 1 ∧ (finSplitEquiv m l v).2 ≠ 0} := by
  rfl

@[simp, grind =]
theorem mem_definingSetD0_iff {m l : ℕ} {v : Fin (m + l) → ZMod 2} :
    v ∈ definingSetD0 m l ↔ (finSplitEquiv m l v).1 ≠ 1 ∧ (finSplitEquiv m l v).2 ≠ 0 := by
  rfl

/-- Characterization of membership of `(finSplitEquiv m l).symm (β, γ)` in `definingSetD0 m l`. -/
theorem finSplitEquiv_symm_mem_definingSetD0_iff {m l : ℕ}
    {β : Fin m → ZMod 2} {γ : Fin l → ZMod 2} :
    (finSplitEquiv m l).symm (β, γ) ∈ definingSetD0 m l ↔ β ≠ 1 ∧ γ ≠ 0 := by
  simp [mem_definingSetD0_iff]

/-- The upper-level defining set
$D_1 = \{(\mathbf{1}, \gamma) \mid \forall i,\ \mathrm{Suppt}(\gamma) \nsubseteq B_i\}$
viewed in `Fin (m + l) → ZMod 2`. -/
def definingSetD1 (m l : ℕ) {t : ℕ} (B : Fin t → Finset (Fin l)) :
    Set (Fin (m + l) → ZMod 2) :=
  {v | (finSplitEquiv m l v).1 = 1 ∧
    ∀ i : Fin t, ¬ (Function.support (finSplitEquiv m l v).2 ⊆ (B i : Set (Fin l)))}

/-- Definitional expansion of `definingSetD1`. -/
theorem definingSetD1_def (m l : ℕ) {t : ℕ} (B : Fin t → Finset (Fin l)) :
    definingSetD1 m l B =
      {v | (finSplitEquiv m l v).1 = 1 ∧
        ∀ i : Fin t, ¬ (Function.support (finSplitEquiv m l v).2 ⊆ (B i : Set (Fin l)))} := by
  rfl

@[simp, grind =]
theorem mem_definingSetD1_iff {m l t : ℕ} {B : Fin t → Finset (Fin l)}
    {v : Fin (m + l) → ZMod 2} :
    v ∈ definingSetD1 m l B ↔
      (finSplitEquiv m l v).1 = 1 ∧
        ∀ i : Fin t, ¬ (Function.support (finSplitEquiv m l v).2 ⊆ (B i : Set (Fin l))) := by
  rfl

/-- Characterization of membership of `(finSplitEquiv m l).symm (β, γ)` in `definingSetD1 m l B`. -/
theorem finSplitEquiv_symm_mem_definingSetD1_iff {m l t : ℕ} {B : Fin t → Finset (Fin l)}
    {β : Fin m → ZMod 2} {γ : Fin l → ZMod 2} :
    (finSplitEquiv m l).symm (β, γ) ∈ definingSetD1 m l B ↔
      β = 1 ∧ ∀ i : Fin t, ¬ (Function.support γ ⊆ (B i : Set (Fin l))) := by
  simp [mem_definingSetD1_iff]

/-- The combined defining set $D = D_0 \cup D_1$ in `Fin (m + l) → ZMod 2`. -/
def definingSetD (m l : ℕ) {t : ℕ} (B : Fin t → Finset (Fin l)) :
    Set (Fin (m + l) → ZMod 2) :=
  definingSetD0 m l ∪ definingSetD1 m l B

/-- Definitional expansion of `definingSetD`. -/
theorem definingSetD_def (m l : ℕ) {t : ℕ} (B : Fin t → Finset (Fin l)) :
    definingSetD m l B = definingSetD0 m l ∪ definingSetD1 m l B := by
  rfl

@[simp, grind =]
theorem mem_definingSetD_iff {m l t : ℕ} {B : Fin t → Finset (Fin l)}
    {v : Fin (m + l) → ZMod 2} :
    v ∈ definingSetD m l B ↔ v ∈ definingSetD0 m l ∨ v ∈ definingSetD1 m l B := by
  rfl

/-- $D_0$ is contained in $D = D_0 \cup D_1$. -/
theorem definingSetD0_subset_definingSetD (m l : ℕ) {t : ℕ} (B : Fin t → Finset (Fin l)) :
    definingSetD0 m l ⊆ definingSetD m l B :=
  Set.subset_union_left

/-- The literal complement in `Fin (m + l) → ZMod 2` of the set of characteristic vectors of
order ideals in $\mathcal{I}(\mathbb{P}) = \bigcup_{i=1}^t I_i(\mathbb{P})$. -/
def complOrderIdealSet (m l : ℕ) {t : ℕ} (B : Fin t → Finset (Fin l))
    (hB : ∀ i : Fin t, (B i).Nonempty) : Set (Fin (m + l) → ZMod 2) :=
  let ℐ : Set (OrderIdeal (HierPoset m (m + l))) :=
    Set.range fun i ↦ upperIdeal m l (B i) (hB i)
  {v | ∀ J ∈ familySubIdeals ℐ,
    hierVecEquiv m (m + l) ((supportEquiv (HierPoset m (m + l))).symm (J : Set _)) ≠ v}

/-- Definitional expansion of `complOrderIdealSet`. -/
theorem complOrderIdealSet_def (m l : ℕ) {t : ℕ} (B : Fin t → Finset (Fin l))
    (hB : ∀ i : Fin t, (B i).Nonempty) :
    complOrderIdealSet m l B hB =
      (let ℐ : Set (OrderIdeal (HierPoset m (m + l))) :=
         Set.range fun i ↦ upperIdeal m l (B i) (hB i)
       {v | ∀ J ∈ familySubIdeals ℐ,
         hierVecEquiv m (m + l) ((supportEquiv (HierPoset m (m + l))).symm (J : Set _)) ≠ v}) := by
  rfl

@[simp, grind =]
theorem mem_complOrderIdealSet_iff {m l t : ℕ} {B : Fin t → Finset (Fin l)}
    {hB : ∀ i : Fin t, (B i).Nonempty} {v : Fin (m + l) → ZMod 2} :
    v ∈ complOrderIdealSet m l B hB ↔
      ∀ J ∈ familySubIdeals (Set.range fun i ↦ upperIdeal m l (B i) (hB i)),
        hierVecEquiv m (m + l)
          ((supportEquiv (HierPoset m (m + l))).symm (J : Set _)) ≠ v := by
  rfl

end DefiningSets

end Papers.arxiv_2305_05317
