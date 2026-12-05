module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean McGuinness, "Serial Exchanges in
   Random Bases", arXiv:2305.01085 (v1), https://arxiv.org/abs/2305.01085v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.Rank

import PaperLib.Combinatorics.Matroid.BasisExchange
import PaperLib.Combinatorics.Matroid.Intersection
import Mathlib.Data.Fin.Tuple.Embedding

/-!
# Matroid Subset Exchanges, Serial Exchangeability, and Cyclic Base Orderings

This module formalizes the matroid basis-exchange definitions, conjectures, and deterministic
structural theorems from Sean McGuinness, *Serial Exchanges in Random Bases*
(`arXiv:2305.01085v1`), under standard Lean axioms.

## Main declarations

- `exchangeSet`, `IsSymmExchangeableElem`, `exists_symmExchangeableElem`: basis replacement
  `(B \ X) ∪ Y` ($B - X + Y$), element symmetric exchangeability, and symmetric exchange.
- `CanExchangeInto`, `CanExchangeFrom`, `IsSymmExchangeableSet`,
  `IsSymmExchangeableSet.encard_eq`, `IsSymmExchangeableSet.ncard_eq`: one-sided
  ($B_1, X_1 \to B_2, X_2$, $B_1, X_1 \leftarrow B_2, X_2$) and two-sided
  ($B_1, X_1 \leftrightarrow B_2, X_2$) subset exchanges and unconditional equicardinality.
- `greene_woodall_of_sdiff_finite`, `greene_woodall`, `greene_woodall_nonempty`: Greene–Woodall
  multiple symmetric basis exchange theorem via contraction, Whitney duality, and Edmonds'
  matroid intersection theorem.
- `IsSeriallyExchangeableWithOrderings`, `IsSeriallyExchangeable`, `HasSerialExchangeProp`,
  `hasSerialExchangeProp_zero`, `hasSerialExchangeProp_one`: serial orderings, serial
  exchangeability ($B_1, X_1 \leftrightarrows_M B_2, X_2$), and $k$-serial exchange for $k \le 1$.
- `KotlarZivConjecture`, `cyclicConcat`, `cyclicWindow`, `HasCyclicBaseOrdering`,
  `GabowCordovilMoreiraConjecture`, `hasCyclicBaseOrdering_iff_isSeriallyExchangeable`,
  `gabowCordovilMoreiraConjecture_iff_seriallyExchangeable`,
  `KotlarZivConjecture.gabowCordovilMoreiraConjecture`: open conjectures (`Prop`), cyclic-ordering
  equivalence, and implication from Kotlar–Ziv to Gabow–Cordovil–Moreira.
- `CanExchangeInto.exists_serial_ordering`, `exists_serial_ordering_of_canExchangeInto`,
  `IsSymmExchangeableSet.exists_serial_ordering_right`,
  `IsSymmExchangeableSet.exists_serial_ordering_left`: compatible one-sided serial orderings.
- `unif_two_four_greene_woodall`, `unif_two_four_isSeriallyExchangeable`,
  `unif_two_four_hasCyclicBaseOrdering`: non-vacuity witnesses on `Matroid.unif 2 4`.

## Source correspondence

In `main.tex`:

- Section 1, lines 282–291: `exchangeSet`, `IsSymmExchangeableElem`,
  `exists_symmExchangeableElem`, `CanExchangeInto`, `CanExchangeFrom`, `IsSymmExchangeableSet`,
  `IsSymmExchangeableSet.ncard_eq`.
- Section 1,  (lines 293–295): `greene_woodall_of_sdiff_finite`,
  `greene_woodall`, `greene_woodall_nonempty`.
- Section 1, lines 297–303 (line 300 writes $i = 1, \dots, n$ as a harmless index typo for
  $i = 1, \dots, k$, whereas lines 274 and 558 write $i = 1, \dots, k$):
  `IsSeriallyExchangeableWithOrderings`, `IsSeriallyExchangeable`, `HasSerialExchangeProp`,
  `hasSerialExchangeProp_zero`, `hasSerialExchangeProp_one`.
- Section 1,  (lines 305–307) and  (lines 316–323):
  `KotlarZivConjecture`, `HasCyclicBaseOrdering`, `GabowCordovilMoreiraConjecture`,
  `hasCyclicBaseOrdering_iff_isSeriallyExchangeable`,
  `gabowCordovilMoreiraConjecture_iff_seriallyExchangeable`,
  `KotlarZivConjecture.gabowCordovilMoreiraConjecture`.
- Section 3,  (lines 557–564, making explicit $|X_1| = |X_2| = k$ implicit in
  $X_2 = \{x_{21}, \dots, x_{2k}\}$ and $X_1 = \{x_{11}, \dots, x_{1k}\}$, automatic under
  $D_1, X_1 \leftrightarrow D_2, X_2$): `CanExchangeInto.exists_serial_ordering`,
  `exists_serial_ordering_of_canExchangeInto`, `IsSymmExchangeableSet.exists_serial_ordering_right`,
  `IsSymmExchangeableSet.exists_serial_ordering_left`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_01085

open Set Function Matroid

universe u

/-! ### 1. Basis Replacement and Subset Exchange Relations -/

section SubsetExchange

variable {α : Type*} {M : Matroid α} {B B₁ B₂ X X₁ X₂ Y : Set α} {x y : α}

/-- Set obtained from `B` by deleting `X` and inserting `Y` ($B - X + Y$). -/
def exchangeSet (B X Y : Set α) : Set α := (B \ X) ∪ Y

/-- Unfolded definition of `exchangeSet`. -/
lemma exchangeSet_def (B X Y : Set α) : exchangeSet B X Y = (B \ X) ∪ Y := rfl

/-- Membership characterization for `exchangeSet B X Y`. -/
@[simp, grind =]
lemma mem_exchangeSet {a : α} : a ∈ exchangeSet B X Y ↔ (a ∈ B ∧ a ∉ X) ∨ a ∈ Y := Iff.rfl

/-- Replacing `∅` with `∅` leaves `B` unchanged. -/
@[simp] lemma exchangeSet_empty (B : Set α) : exchangeSet B ∅ ∅ = B := by simp [exchangeSet]

/-- Replacing `B` with `Y` yields `Y`. -/
@[simp] lemma exchangeSet_self_left (B Y : Set α) : exchangeSet B B Y = Y := by simp [exchangeSet]

/-- Singleton replacement `exchangeSet B {x} {y}` equals `insert y (B \ {x})`. -/
@[simp] lemma exchangeSet_singleton (B : Set α) (x y : α) :
    exchangeSet B {x} {y} = insert y (B \ {x}) := by rw [exchangeSet_def, union_singleton]

/-- Elements `x ∈ B₁` and `y ∈ B₂` are symmetrically exchangeable with respect to bases `B₁` and
`B₂` of `M` if both `(B₁ \ {x}) ∪ {y}` and `(B₂ \ {y}) ∪ {x}` are bases of `M`. -/
def IsSymmExchangeableElem (M : Matroid α) (B₁ B₂ : Set α) (x y : α) : Prop :=
  M.IsBase B₁ ∧ M.IsBase B₂ ∧ x ∈ B₁ ∧ y ∈ B₂ ∧
    M.IsBase ((B₁ \ {x}) ∪ {y}) ∧ M.IsBase ((B₂ \ {y}) ∪ {x})

/-- Unfolded definition of `IsSymmExchangeableElem`. -/
lemma isSymmExchangeableElem_def (M : Matroid α) (B₁ B₂ : Set α) (x y : α) :
    IsSymmExchangeableElem M B₁ B₂ x y ↔ M.IsBase B₁ ∧ M.IsBase B₂ ∧ x ∈ B₁ ∧ y ∈ B₂ ∧
      M.IsBase ((B₁ \ {x}) ∪ {y}) ∧ M.IsBase ((B₂ \ {y}) ∪ {x}) := Iff.rfl

/-- Characterization of `IsSymmExchangeableElem` in terms of `insert`. -/
@[simp, grind =] lemma isSymmExchangeableElem_iff :
    IsSymmExchangeableElem M B₁ B₂ x y ↔ M.IsBase B₁ ∧ M.IsBase B₂ ∧ x ∈ B₁ ∧ y ∈ B₂ ∧
      M.IsBase (insert y (B₁ \ {x})) ∧ M.IsBase (insert x (B₂ \ {y})) := by
  simp [IsSymmExchangeableElem, union_singleton]

/-- Symmetry of single-element symmetric exchangeability. -/
@[symm] lemma IsSymmExchangeableElem.symm (h : IsSymmExchangeableElem M B₁ B₂ x y) :
    IsSymmExchangeableElem M B₂ B₁ y x :=
  ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.2, h.2.2.2.2.1⟩

/-- An element `x ∈ B₁ ∩ B₂` is symmetrically exchangeable with itself. -/
lemma isSymmExchangeableElem_self (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂)
    (hx₁ : x ∈ B₁) (hx₂ : x ∈ B₂) : IsSymmExchangeableElem M B₁ B₂ x x :=
  ⟨hB₁, hB₂, hx₁, hx₂, by rwa [sdiff_union_of_subset (singleton_subset_iff.mpr hx₁)],
    by rwa [sdiff_union_of_subset (singleton_subset_iff.mpr hx₂)]⟩

/-- Symmetric basis exchange property for arbitrary matroids: for any two bases `B₁` and `B₂` of
`M` and any `x ∈ B₁`, there exists `y ∈ B₂` symmetrically exchangeable with `x`. -/
theorem exists_symmExchangeableElem (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂) (hx : x ∈ B₁) :
    ∃ y ∈ B₂, IsSymmExchangeableElem M B₁ B₂ x y := by
  by_cases hxB₂ : x ∈ B₂
  · exact ⟨x, hxB₂, isSymmExchangeableElem_self hB₁ hB₂ hx hxB₂⟩
  · obtain ⟨y, hy, h₁, h₂⟩ := hB₁.symmetric_exchange hB₂ ⟨hx, hxB₂⟩
    exact ⟨y, hy.1, isSymmExchangeableElem_iff.mpr ⟨hB₁, hB₂, hx, hy.1, h₁, h₂⟩⟩

/-- Forward subset exchange relation $B_1, X_1 \to B_2, X_2$. -/
def CanExchangeInto (M : Matroid α) (B₁ X₁ B₂ X₂ : Set α) : Prop :=
  M.IsBase B₁ ∧ M.IsBase B₂ ∧ X₁ ⊆ B₁ ∧ X₂ ⊆ B₂ ∧ M.IsBase ((B₂ \ X₂) ∪ X₁)

/-- Simp characterization of `CanExchangeInto`. -/
@[simp, grind =] lemma canExchangeInto_iff :
    CanExchangeInto M B₁ X₁ B₂ X₂ ↔
      M.IsBase B₁ ∧ M.IsBase B₂ ∧ X₁ ⊆ B₁ ∧ X₂ ⊆ B₂ ∧ M.IsBase ((B₂ \ X₂) ∪ X₁) := Iff.rfl

/-- Explicit-argument unfolding lemma for `CanExchangeInto`. -/
lemma canExchangeInto_def (M : Matroid α) (B₁ X₁ B₂ X₂ : Set α) :
    CanExchangeInto M B₁ X₁ B₂ X₂ ↔
      M.IsBase B₁ ∧ M.IsBase B₂ ∧ X₁ ⊆ B₁ ∧ X₂ ⊆ B₂ ∧ M.IsBase ((B₂ \ X₂) ∪ X₁) := Iff.rfl

/-- Reverse subset exchange relation $B_1, X_1 \leftarrow B_2, X_2$. -/
def CanExchangeFrom (M : Matroid α) (B₁ X₁ B₂ X₂ : Set α) : Prop :=
  M.IsBase B₁ ∧ M.IsBase B₂ ∧ X₁ ⊆ B₁ ∧ X₂ ⊆ B₂ ∧ M.IsBase ((B₁ \ X₁) ∪ X₂)

/-- Unfolded definition of `CanExchangeFrom`. -/
lemma canExchangeFrom_def (M : Matroid α) (B₁ X₁ B₂ X₂ : Set α) :
    CanExchangeFrom M B₁ X₁ B₂ X₂ ↔
      M.IsBase B₁ ∧ M.IsBase B₂ ∧ X₁ ⊆ B₁ ∧ X₂ ⊆ B₂ ∧ M.IsBase ((B₁ \ X₁) ∪ X₂) := Iff.rfl

/-- `CanExchangeFrom M B₁ X₁ B₂ X₂` holds iff `CanExchangeInto M B₂ X₂ B₁ X₁` holds. -/
@[simp, grind =] lemma canExchangeFrom_iff_canExchangeInto :
    CanExchangeFrom M B₁ X₁ B₂ X₂ ↔ CanExchangeInto M B₂ X₂ B₁ X₁ := by
  rw [canExchangeFrom_def, canExchangeInto_def]; tauto

/-- Two-sided symmetric subset exchange relation $B_1, X_1 \leftrightarrow B_2, X_2$. -/
def IsSymmExchangeableSet (M : Matroid α) (B₁ X₁ B₂ X₂ : Set α) : Prop :=
  CanExchangeInto M B₁ X₁ B₂ X₂ ∧ CanExchangeInto M B₂ X₂ B₁ X₁

/-- Unfolded definition of `IsSymmExchangeableSet`. -/
lemma isSymmExchangeableSet_def (M : Matroid α) (B₁ X₁ B₂ X₂ : Set α) :
    IsSymmExchangeableSet M B₁ X₁ B₂ X₂ ↔
      CanExchangeInto M B₁ X₁ B₂ X₂ ∧ CanExchangeInto M B₂ X₂ B₁ X₁ := Iff.rfl

/-- Expanded characterization of `IsSymmExchangeableSet` in terms of bases and subsets. -/
@[simp, grind =] lemma isSymmExchangeableSet_iff :
    IsSymmExchangeableSet M B₁ X₁ B₂ X₂ ↔ M.IsBase B₁ ∧ M.IsBase B₂ ∧ X₁ ⊆ B₁ ∧ X₂ ⊆ B₂ ∧
      M.IsBase ((B₁ \ X₁) ∪ X₂) ∧ M.IsBase ((B₂ \ X₂) ∪ X₁) := by
  rw [isSymmExchangeableSet_def, canExchangeInto_def, canExchangeInto_def]; tauto

/-- Characterization of `IsSymmExchangeableSet` via `CanExchangeInto` and `CanExchangeFrom`. -/
lemma isSymmExchangeableSet_iff_into_and_from :
    IsSymmExchangeableSet M B₁ X₁ B₂ X₂ ↔
      CanExchangeInto M B₁ X₁ B₂ X₂ ∧ CanExchangeFrom M B₁ X₁ B₂ X₂ := by
  rw [isSymmExchangeableSet_def, canExchangeFrom_iff_canExchangeInto]

/-- Symmetry of two-sided subset exchangeability. -/
@[symm] lemma IsSymmExchangeableSet.symm (h : IsSymmExchangeableSet M B₁ X₁ B₂ X₂) :
    IsSymmExchangeableSet M B₂ X₂ B₁ X₁ := ⟨h.2, h.1⟩

/-- Symmetry equivalence for `IsSymmExchangeableSet`. -/
lemma isSymmExchangeableSet_comm :
    IsSymmExchangeableSet M B₁ X₁ B₂ X₂ ↔ IsSymmExchangeableSet M B₂ X₂ B₁ X₁ :=
  ⟨IsSymmExchangeableSet.symm, IsSymmExchangeableSet.symm⟩

/-- Empty subsets are symmetrically exchangeable between any two bases. -/
lemma isSymmExchangeableSet_empty (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂) :
    IsSymmExchangeableSet M B₁ ∅ B₂ ∅ := by simp [hB₁, hB₂]

/-- Any two bases are symmetrically exchangeable as full subsets of themselves. -/
lemma isSymmExchangeableSet_self (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂) :
    IsSymmExchangeableSet M B₁ B₁ B₂ B₂ := by simp [hB₁, hB₂]

/-- Singleton subset exchangeability coincides with element symmetric exchangeability. -/
lemma isSymmExchangeableSet_singleton_iff :
    IsSymmExchangeableSet M B₁ {x} B₂ {y} ↔ IsSymmExchangeableElem M B₁ B₂ x y := by
  simp [singleton_subset_iff]

/-- If `CanExchangeInto M B₁ X₁ B₂ X₂` holds in any matroid `M`, then
`(X₂ \ X₁).encard ≤ (X₁ \ X₂).encard`. -/
lemma CanExchangeInto.encard_sdiff_le (h : CanExchangeInto M B₁ X₁ B₂ X₂) :
    (X₂ \ X₁).encard ≤ (X₁ \ X₂).encard := by
  obtain ⟨_, hB₂, _, hX₂, hB₂'⟩ := h
  have hs₁ : B₂ \ ((B₂ \ X₂) ∪ X₁) = X₂ \ X₁ := by
    ext z; simp only [mem_sdiff, mem_union]
    exact ⟨fun ⟨hzB₂, hz⟩ ↦ ⟨by_contra fun hzX₂ ↦ hz (Or.inl ⟨hzB₂, hzX₂⟩),
        fun hzX₁ ↦ hz (Or.inr hzX₁)⟩,
      fun ⟨hzX₂, hzX₁⟩ ↦ ⟨hX₂ hzX₂, fun h' ↦ h'.elim (fun h'' ↦ h''.2 hzX₂) hzX₁⟩⟩
  have hs₂ : ((B₂ \ X₂) ∪ X₁) \ B₂ = X₁ \ B₂ := by
    ext z; simp only [mem_sdiff, mem_union]
    exact ⟨fun ⟨h', hzB₂⟩ ↦ ⟨h'.elim (fun h'' ↦ (hzB₂ h''.1).elim) id, hzB₂⟩,
      fun ⟨hzX₁, hzB₂⟩ ↦ ⟨Or.inr hzX₁, hzB₂⟩⟩
  calc (X₂ \ X₁).encard = (B₂ \ ((B₂ \ X₂) ∪ X₁)).encard := by rw [hs₁]
    _ = (((B₂ \ X₂) ∪ X₁) \ B₂).encard := hB₂.encard_sdiff_eq hB₂'
    _ = (X₁ \ B₂).encard := by rw [hs₂]
    _ ≤ (X₁ \ X₂).encard := encard_mono (sdiff_subset_sdiff_right hX₂)

/-- Symmetrically exchangeable subsets of any two bases have equal `ℕ∞`-cardinality. -/
theorem IsSymmExchangeableSet.encard_eq (h : IsSymmExchangeableSet M B₁ X₁ B₂ X₂) :
    X₁.encard = X₂.encard := by
  have hdiff := le_antisymm h.2.encard_sdiff_le h.1.encard_sdiff_le
  rw [← encard_sdiff_add_encard_inter X₁ X₂, hdiff, inter_comm, encard_sdiff_add_encard_inter]

/-- Symmetrically exchangeable subsets of any two bases have equal natural-number cardinality. -/
theorem IsSymmExchangeableSet.ncard_eq (h : IsSymmExchangeableSet M B₁ X₁ B₂ X₂) :
    X₁.ncard = X₂.ncard := by rw [ncard_def, h.encard_eq, ← ncard_def]

/-- Symmetrically exchangeable subsets are simultaneously finite. -/
lemma IsSymmExchangeableSet.finite_iff (h : IsSymmExchangeableSet M B₁ X₁ B₂ X₂) :
    X₁.Finite ↔ X₂.Finite := finite_iff_finite_of_encard_eq_encard h.encard_eq

/-- Symmetrically exchangeable subsets are simultaneously nonempty. -/
lemma IsSymmExchangeableSet.nonempty_iff (h : IsSymmExchangeableSet M B₁ X₁ B₂ X₂) :
    X₁.Nonempty ↔ X₂.Nonempty := by
  rw [← encard_ne_zero, h.encard_eq, encard_ne_zero]

end SubsetExchange

/-! ### 2. Greene–Woodall Multiple Symmetric Basis Exchange Theorem -/

section GreeneWoodall

variable {α : Type*}

private lemma isBase_of_indep_ncard_eq_rank {N : Matroid α} [N.Finite] {I : Set α}
    (hI : N.Indep I) (hcard : I.ncard = N.rank) : N.IsBase I := by
  obtain ⟨B, hB, hIB⟩ := hI.exists_isBase_superset
  rwa [eq_of_subset_of_ncard_le hIB (by rw [hB.ncard_eq_rank, hcard])
    (N.set_finite B hB.subset_ground)]

private lemma greene_woodall_disjoint_finite {N : Matroid α} [N.Finite] {B₁ B₂ X₁ : Set α}
    (hdisj : Disjoint B₁ B₂) (hB₁ : N.IsBase B₁) (hB₂ : N.IsBase B₂) (hX₁ : X₁ ⊆ B₁) :
    ∃ Y ⊆ B₂, Y.ncard = X₁.ncard ∧ N.IsBase ((B₁ \ X₁) ∪ Y) ∧ N.IsBase ((B₂ \ Y) ∪ X₁) := by
  let B₁' : Set α := B₁ \ X₁
  have hB₁_fin : B₁.Finite := N.set_finite B₁ hB₁.subset_ground
  have hB₂_fin : B₂.Finite := N.set_finite B₂ hB₂.subset_ground
  have hB₁'_indep : N.Indep B₁' := hB₁.indep.subset sdiff_subset
  have hX₁_indep : N.Indep X₁ := hB₁.indep.subset hX₁
  have hB₁_split : B₁'.ncard + X₁.ncard = B₁.ncard := ncard_sdiff_add_ncard_of_subset hX₁ hB₁_fin
  have hB₁_rank : B₁.ncard = N.rank := hB₁.ncard_eq_rank
  have hB₂_rank : B₂.ncard = N.rank := hB₂.ncard_eq_rank
  let M₁ : Matroid α := (N ／ B₁') ↾ B₂
  let P : Matroid α := (N ／ X₁) ↾ B₂
  let M₂ : Matroid α := P✶
  let _ : M₁.Finite := restrict_finite hB₂_fin
  let _ : P.Finite := restrict_finite hB₂_fin
  have hP_rank : P.rank + X₁.ncard = B₂.ncard := by
    have hPrk : P.rank = (N ／ X₁).rk B₂ := by
      rw [← P.rk_ground, restrict_ground_eq, restrict_rk_eq _ Subset.rfl]
    have hspan : N.rk (B₂ ∪ X₁) = N.rank := le_antisymm (N.rk_le_rank _)
      (by rw [← hB₂_rank, ← hB₂.indep.rk_eq_ncard]; exact N.rk_mono subset_union_left)
    rw [hPrk, ← hX₁_indep.rk_eq_ncard, N.contract_rk_add_rk_eq X₁ B₂, hspan, hB₂_rank]
  have hM₂_rank : M₂.rank = X₁.ncard := by
    have hd := P.rank_add_dual_rank; rw [restrict_ground_eq] at hd
    change P.rank + M₂.rank = B₂.ncard at hd; omega
  have hcut : ∀ S ⊆ M₁.E, X₁.ncard ≤ M₁.rk S + M₂.rk (M₁.E \ S) := by
    intro S hSB₂; rw [restrict_ground_eq] at hSB₂ ⊢
    have hS_split : (B₂ \ S).ncard + S.ncard = B₂.ncard :=
      ncard_sdiff_add_ncard_of_subset hSB₂ hB₂_fin
    have hrk₁ : M₁.rk S + B₁'.ncard = N.rk (S ∪ B₁') := by
      rw [restrict_rk_eq _ hSB₂, ← hB₁'_indep.rk_eq_ncard, N.contract_rk_add_rk_eq B₁' S]
    have hdual := P.dual_rk_add_rank (X := B₂ \ S) sdiff_subset
    have hsdiff_cancel : P.E \ (B₂ \ S) = S := by
      rw [restrict_ground_eq, sdiff_sdiff_right_self, inter_eq_self_of_subset_right hSB₂]
    rw [hsdiff_cancel, restrict_rk_eq _ hSB₂] at hdual
    change M₂.rk (B₂ \ S) + P.rank = (N ／ X₁).rk S + (B₂ \ S).ncard at hdual
    have hcon₂ := N.contract_rk_add_rk_eq X₁ S; rw [hX₁_indep.rk_eq_ncard] at hcon₂
    have hinter_eq : (S ∪ B₁') ∩ (S ∪ X₁) = S := by
      ext z; simp only [mem_inter_iff, mem_union, B₁', mem_sdiff]; tauto
    have hunion_eq : (S ∪ B₁') ∪ (S ∪ X₁) = S ∪ B₁ := by
      ext z; simp only [mem_union, B₁', mem_sdiff]; have := @hX₁ z; tauto
    have hsub := N.rk_submod (S ∪ B₁') (S ∪ X₁); rw [hinter_eq, hunion_eq] at hsub
    have hrkS : N.rk S = S.ncard := (hB₂.indep.subset hSB₂).rk_eq_ncard
    have hrkSB₁ : N.rk (S ∪ B₁) = B₁.ncard := by
      rw [hB₁_rank]
      exact le_antisymm (N.rk_le_rank _)
        (by rw [← hB₁_rank, ← hB₁.indep.rk_eq_ncard]; exact N.rk_mono subset_union_right)
    omega
  obtain ⟨Y, hY₁, hY₂, hYcard⟩ := (exists_common_indep_ncard_eq_iff M₁ M₂ X₁.ncard).mpr hcut
  obtain ⟨hY_con₁, hYB₂⟩ := restrict_indep_iff.mp hY₁
  have hB₁'Y_indep : N.Indep (B₁' ∪ Y) := by
    rw [union_comm]; exact (hB₁'_indep.contract_indep_iff.mp hY_con₁).2
  have hB₁'Y_base : N.IsBase (B₁' ∪ Y) := isBase_of_indep_ncard_eq_rank hB₁'Y_indep <| by
    rw [ncard_union_eq (hdisj.mono sdiff_subset hYB₂) hB₁_fin.sdiff (hB₂_fin.subset hYB₂),
      hYcard, hB₁_split, hB₁_rank]
  have hM₂_base : M₂.IsBase Y := isBase_of_indep_ncard_eq_rank hY₂ (hYcard.trans hM₂_rank.symm)
  have hP_base : P.IsBase (B₂ \ Y) := by
    have hd : M₂.IsBase Y ↔ P.IsBase (P.E \ Y) := dual_isBase_iff hYB₂
    rw [restrict_ground_eq] at hd; exact hd.mp hM₂_base
  have hBYX₁_indep : N.Indep ((B₂ \ Y) ∪ X₁) :=
    (hX₁_indep.contract_indep_iff.mp (restrict_indep_iff.mp hP_base.indep).1).2
  have hBY_split : (B₂ \ Y).ncard + Y.ncard = B₂.ncard :=
    ncard_sdiff_add_ncard_of_subset hYB₂ hB₂_fin
  have hBYX₁_base : N.IsBase ((B₂ \ Y) ∪ X₁) := isBase_of_indep_ncard_eq_rank hBYX₁_indep <| by
    rw [ncard_union_eq ((hdisj.mono_left hX₁).symm.mono_left sdiff_subset)
      hB₂_fin.sdiff (hB₁_fin.subset hX₁), ← hYcard, hBY_split, hB₂_rank]
  exact ⟨Y, hYB₂, hYcard, hB₁'Y_base, hBYX₁_base⟩

private lemma restrict_union_isBase_iff {M : Matroid α} {B₁ B₂ B : Set α}
    (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂) (hB : B ⊆ B₁ ∪ B₂) :
    (M ↾ (B₁ ∪ B₂)).IsBase B ↔ M.IsBase B := by
  have hsp := hB₁.spanning.superset subset_union_left
    (union_subset hB₁.subset_ground hB₂.subset_ground)
  rw [hsp.isBase_restrict_iff, and_iff_left hB]

/-- **Greene–Woodall Multiple Symmetric Basis Exchange Theorem** (general finite-difference form):
for any two bases `B₁` and `B₂` of an arbitrary matroid `M` with `B₁ \ B₂` finite and any subset
`X₁ ⊆ B₁`, there exists `X₂ ⊆ B₂` symmetrically exchangeable with `X₁` (`B₁, X₁ ↔ B₂, X₂`). -/
theorem greene_woodall_of_sdiff_finite {M : Matroid α} {B₁ B₂ X₁ : Set α}
    (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂) (hfin : (B₁ \ B₂).Finite) (hX₁ : X₁ ⊆ B₁) :
    ∃ X₂ ⊆ B₂, IsSymmExchangeableSet M B₁ X₁ B₂ X₂ := by
  have hfin₂ : (B₂ \ B₁).Finite := (hB₁.finite_sdiff_iff hB₂).mp hfin
  let M₀ : Matroid α := M ↾ (B₁ ∪ B₂)
  have hB₁₀ : M₀.IsBase B₁ := (restrict_union_isBase_iff hB₁ hB₂ subset_union_left).mpr hB₁
  have hB₂₀ : M₀.IsBase B₂ := (restrict_union_isBase_iff hB₁ hB₂ subset_union_right).mpr hB₂
  have hI₀ : M₀.Indep (B₁ ∩ B₂) := hB₁₀.indep.inter_right B₂
  let N : Matroid α := M₀ ／ (B₁ ∩ B₂)
  have hNE : N.E = (B₁ \ B₂) ∪ (B₂ \ B₁) := by
    change (B₁ ∪ B₂) \ (B₁ ∩ B₂) = (B₁ \ B₂) ∪ (B₂ \ B₁)
    ext z; simp only [mem_sdiff, mem_union, mem_inter_iff]; tauto
  let _ : N.Finite := ⟨hNE ▸ hfin.union hfin₂⟩
  have hN_B₁ : N.IsBase (B₁ \ B₂) := by
    rw [hI₀.contract_isBase_iff, sdiff_union_inter]
    exact ⟨hB₁₀, disjoint_sdiff_left.mono_right inter_subset_right⟩
  have hN_B₂ : N.IsBase (B₂ \ B₁) := by
    rw [hI₀.contract_isBase_iff, inter_comm, sdiff_union_inter]
    exact ⟨hB₂₀, disjoint_sdiff_left.mono_right inter_subset_right⟩
  obtain ⟨Y, hYB₂', _, hNY₁, hNY₂⟩ := greene_woodall_disjoint_finite disjoint_sdiff_sdiff
    hN_B₁ hN_B₂ (sdiff_subset_sdiff_left hX₁)
  let X₂ : Set α := (X₁ ∩ B₂) ∪ Y
  have hX₂B₂ : X₂ ⊆ B₂ := union_subset inter_subset_right (hYB₂'.trans sdiff_subset)
  have hM₀_1 : M₀.IsBase ((B₁ \ X₁) ∪ X₂) := by
    convert (hI₀.contract_isBase_iff.mp hNY₁).1 using 1
    ext z; simp only [X₂, mem_union, mem_sdiff, mem_inter_iff]
    have := @hX₁ z; have := @hYB₂' z; tauto
  have hM₀_2 : M₀.IsBase ((B₂ \ X₂) ∪ X₁) := by
    convert (hI₀.contract_isBase_iff.mp hNY₂).1 using 1
    ext z; simp only [X₂, mem_union, mem_sdiff, mem_inter_iff]
    have h₁ : z ∈ X₁ → z ∈ B₁ := @hX₁ z
    have h₂ : z ∈ Y → z ∈ B₂ ∧ z ∉ B₁ := @hYB₂' z; tauto
  have hM_1 : M.IsBase ((B₁ \ X₁) ∪ X₂) := (restrict_union_isBase_iff hB₁ hB₂
    (union_subset (sdiff_subset.trans subset_union_left) (hX₂B₂.trans subset_union_right))).mp hM₀_1
  have hM_2 : M.IsBase ((B₂ \ X₂) ∪ X₁) := (restrict_union_isBase_iff hB₁ hB₂
    (union_subset (sdiff_subset.trans subset_union_right) (hX₁.trans subset_union_left))).mp hM₀_2
  exact ⟨X₂, hX₂B₂, isSymmExchangeableSet_iff.mpr ⟨hB₁, hB₂, hX₁, hX₂B₂, hM_1, hM_2⟩⟩

/-- **Greene–Woodall Multiple Symmetric Basis Exchange Theorem**: for any two bases `B₁` and `B₂`
of a finite-rank matroid `M` and any subset `X₁ ⊆ B₁`, there exists `X₂ ⊆ B₂` with
`X₂.ncard = X₁.ncard` such that `IsSymmExchangeableSet M B₁ X₁ B₂ X₂`. -/
theorem greene_woodall {M : Matroid α} [M.RankFinite] {B₁ B₂ X₁ : Set α}
    (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂) (hX₁ : X₁ ⊆ B₁) :
    ∃ X₂ ⊆ B₂, X₂.ncard = X₁.ncard ∧ IsSymmExchangeableSet M B₁ X₁ B₂ X₂ := by
  obtain ⟨X₂, hX₂, hsymm⟩ := greene_woodall_of_sdiff_finite hB₁ hB₂ hB₁.finite.sdiff hX₁
  exact ⟨X₂, hX₂, hsymm.ncard_eq.symm, hsymm⟩

/-- **Greene–Woodall Multiple Symmetric Basis Exchange Theorem** (nonempty subset form): for any
two bases `B₁` and `B₂` of a finite-rank matroid `M` and any nonempty subset `X₁ ⊆ B₁`, there
exists a nonempty subset `X₂ ⊆ B₂` with `X₂.ncard = X₁.ncard` such that
`IsSymmExchangeableSet M B₁ X₁ B₂ X₂`. -/
theorem greene_woodall_nonempty {M : Matroid α} [M.RankFinite] {B₁ B₂ X₁ : Set α}
    (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂) (hX₁ : X₁ ⊆ B₁) (hX₁ne : X₁.Nonempty) :
    ∃ X₂ ⊆ B₂, X₂.Nonempty ∧ X₂.ncard = X₁.ncard ∧ IsSymmExchangeableSet M B₁ X₁ B₂ X₂ := by
  obtain ⟨X₂, hX₂, hcard, hsymm⟩ := greene_woodall hB₁ hB₂ hX₁
  exact ⟨X₂, hX₂, hsymm.nonempty_iff.mp hX₁ne, hcard, hsymm⟩

end GreeneWoodall

/-! ### 3. Serial Exchangeability, the `k`-Serial Exchange Property, and Conjectures -/

section SerialExchange

variable {α : Type*} {M : Matroid α} {B₁ B₂ X₁ X₂ : Set α} {x y : α}

/-- Serial orderings `x₁ x₂ : Fin k ↪ α` witness serial exchangeability with respect to bases
`B₁` and `B₂` of `M` when `range x₁ ⊆ B₁`, `range x₂ ⊆ B₂`, and for every `i : Fin k`, both
`(B₁ \ (x₁ '' {j | j ≤ i})) ∪ (x₂ '' {j | j ≤ i})` and
`(B₂ \ (x₂ '' {j | j ≤ i})) ∪ (x₁ '' {j | j ≤ i})` are bases of `M`. -/
def IsSeriallyExchangeableWithOrderings (M : Matroid α) (B₁ B₂ : Set α) (k : ℕ)
    (x₁ x₂ : Fin k ↪ α) : Prop :=
  M.IsBase B₁ ∧ M.IsBase B₂ ∧ Set.range x₁ ⊆ B₁ ∧ Set.range x₂ ⊆ B₂ ∧ ∀ i : Fin k,
    M.IsBase ((B₁ \ (x₁ '' {j | j ≤ i})) ∪ (x₂ '' {j | j ≤ i})) ∧
      M.IsBase ((B₂ \ (x₂ '' {j | j ≤ i})) ∪ (x₁ '' {j | j ≤ i}))

/-- Simp characterization of `IsSeriallyExchangeableWithOrderings`. -/
@[simp, grind =] lemma isSeriallyExchangeableWithOrderings_iff {k : ℕ} {x₁ x₂ : Fin k ↪ α} :
    IsSeriallyExchangeableWithOrderings M B₁ B₂ k x₁ x₂ ↔
      M.IsBase B₁ ∧ M.IsBase B₂ ∧ Set.range x₁ ⊆ B₁ ∧ Set.range x₂ ⊆ B₂ ∧ ∀ i : Fin k,
        M.IsBase ((B₁ \ (x₁ '' {j | j ≤ i})) ∪ (x₂ '' {j | j ≤ i})) ∧
          M.IsBase ((B₂ \ (x₂ '' {j | j ≤ i})) ∪ (x₁ '' {j | j ≤ i})) := Iff.rfl

/-- Explicit-argument unfolding lemma for `IsSeriallyExchangeableWithOrderings`. -/
lemma isSeriallyExchangeableWithOrderings_def (M : Matroid α) (B₁ B₂ : Set α) (k : ℕ)
    (x₁ x₂ : Fin k ↪ α) :
    IsSeriallyExchangeableWithOrderings M B₁ B₂ k x₁ x₂ ↔
      M.IsBase B₁ ∧ M.IsBase B₂ ∧ Set.range x₁ ⊆ B₁ ∧ Set.range x₂ ⊆ B₂ ∧ ∀ i : Fin k,
        M.IsBase ((B₁ \ (x₁ '' {j | j ≤ i})) ∪ (x₂ '' {j | j ≤ i})) ∧
          M.IsBase ((B₂ \ (x₂ '' {j | j ≤ i})) ∪ (x₁ '' {j | j ≤ i})) := Iff.rfl

/-- Symmetry of `IsSeriallyExchangeableWithOrderings`. -/
@[symm] lemma IsSeriallyExchangeableWithOrderings.symm {k : ℕ} {x₁ x₂ : Fin k ↪ α}
    (h : IsSeriallyExchangeableWithOrderings M B₁ B₂ k x₁ x₂) :
    IsSeriallyExchangeableWithOrderings M B₂ B₁ k x₂ x₁ :=
  ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, fun i ↦ ⟨(h.2.2.2.2 i).2, (h.2.2.2.2 i).1⟩⟩

/-- Two subsets `X₁ ⊆ B₁` and `X₂ ⊆ B₂` are serially exchangeable ($B_1, X_1 \leftrightarrows_M
B_2, X_2$) if some embeddings `x₁ x₂ : Fin k ↪ α` of `X₁` and `X₂` witness serial orderings. -/
def IsSeriallyExchangeable (M : Matroid α) (B₁ X₁ B₂ X₂ : Set α) : Prop :=
  ∃ (k : ℕ) (x₁ x₂ : Fin k ↪ α),
    Set.range x₁ = X₁ ∧ Set.range x₂ = X₂ ∧ IsSeriallyExchangeableWithOrderings M B₁ B₂ k x₁ x₂

/-- Simp characterization of `IsSeriallyExchangeable`. -/
@[simp, grind =] lemma isSeriallyExchangeable_iff :
    IsSeriallyExchangeable M B₁ X₁ B₂ X₂ ↔ ∃ (k : ℕ) (x₁ x₂ : Fin k ↪ α),
      Set.range x₁ = X₁ ∧ Set.range x₂ = X₂ ∧
        IsSeriallyExchangeableWithOrderings M B₁ B₂ k x₁ x₂ := Iff.rfl

/-- Explicit-argument unfolding lemma for `IsSeriallyExchangeable`. -/
lemma isSeriallyExchangeable_def (M : Matroid α) (B₁ X₁ B₂ X₂ : Set α) :
    IsSeriallyExchangeable M B₁ X₁ B₂ X₂ ↔ ∃ (k : ℕ) (x₁ x₂ : Fin k ↪ α),
      Set.range x₁ = X₁ ∧ Set.range x₂ = X₂ ∧
        IsSeriallyExchangeableWithOrderings M B₁ B₂ k x₁ x₂ := Iff.rfl

/-- Construct `IsSeriallyExchangeable` directly from serial orderings `x₁` and `x₂`. -/
lemma IsSeriallyExchangeableWithOrderings.isSeriallyExchangeable {k : ℕ} {x₁ x₂ : Fin k ↪ α}
    (h : IsSeriallyExchangeableWithOrderings M B₁ B₂ k x₁ x₂) :
    IsSeriallyExchangeable M B₁ (Set.range x₁) B₂ (Set.range x₂) := ⟨k, x₁, x₂, rfl, rfl, h⟩

/-- Symmetry of `IsSeriallyExchangeable`. -/
@[symm] lemma IsSeriallyExchangeable.symm (h : IsSeriallyExchangeable M B₁ X₁ B₂ X₂) :
    IsSeriallyExchangeable M B₂ X₂ B₁ X₁ := by
  obtain ⟨k, x₁, x₂, hx₁, hx₂, hord⟩ := h; exact ⟨k, x₂, x₁, hx₂, hx₁, hord.symm⟩

/-- Symmetry equivalence for `IsSeriallyExchangeable`. -/
lemma isSeriallyExchangeable_comm :
    IsSeriallyExchangeable M B₁ X₁ B₂ X₂ ↔ IsSeriallyExchangeable M B₂ X₂ B₁ X₁ :=
  ⟨IsSeriallyExchangeable.symm, IsSeriallyExchangeable.symm⟩

/-- Empty subsets are serially exchangeable between any two bases of `M`. -/
lemma isSeriallyExchangeable_empty (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂) :
    IsSeriallyExchangeable M B₁ ∅ B₂ ∅ := by
  let e : Fin 0 ↪ α := ⟨Fin.elim0, fun i ↦ i.elim0⟩
  have hr : Set.range e = ∅ := eq_empty_iff_forall_notMem.mpr fun _ ⟨i, _⟩ ↦ i.elim0
  exact ⟨0, e, e, hr, hr, hB₁, hB₂, hr.subset.trans (empty_subset B₁),
    hr.subset.trans (empty_subset B₂), fun i ↦ i.elim0⟩

/-- Serial exchangeability implies two-sided subset exchangeability ($B_1, X_1 \leftrightarrow
B_2, X_2$), handling both `k = 0` and `k > 0` via `Fin.last`. -/
theorem IsSeriallyExchangeable.isSymmExchangeableSet (h : IsSeriallyExchangeable M B₁ X₁ B₂ X₂) :
    IsSymmExchangeableSet M B₁ X₁ B₂ X₂ := by
  obtain ⟨k, x₁, x₂, rfl, rfl, hB₁, hB₂, hsub₁, hsub₂, hstep⟩ := h
  rcases k with _ | m
  · have hr₁ : Set.range x₁ = ∅ := eq_empty_iff_forall_notMem.mpr fun _ ⟨i, _⟩ ↦ i.elim0
    have hr₂ : Set.range x₂ = ∅ := eq_empty_iff_forall_notMem.mpr fun _ ⟨i, _⟩ ↦ i.elim0
    rw [hr₁, hr₂]; exact isSymmExchangeableSet_empty hB₁ hB₂
  · have huniv : {j : Fin (m + 1) | j ≤ Fin.last m} = Set.univ := eq_univ_of_forall Fin.le_last
    obtain ⟨hbase₁, hbase₂⟩ := hstep (Fin.last m)
    rw [huniv, image_univ, image_univ] at hbase₁ hbase₂
    exact isSymmExchangeableSet_iff.mpr ⟨hB₁, hB₂, hsub₁, hsub₂, hbase₁, hbase₂⟩

/-- Serially exchangeable subsets are finite (left subset). -/
lemma IsSeriallyExchangeable.finite_left (h : IsSeriallyExchangeable M B₁ X₁ B₂ X₂) :
    X₁.Finite := by obtain ⟨_, x₁, _, rfl, _, _⟩ := h; exact finite_range x₁

/-- Serially exchangeable subsets are finite (right subset). -/
lemma IsSeriallyExchangeable.finite_right (h : IsSeriallyExchangeable M B₁ X₁ B₂ X₂) :
    X₂.Finite := h.symm.finite_left

/-- Serially exchangeable subsets have equal natural-number cardinality. -/
theorem IsSeriallyExchangeable.ncard_eq (h : IsSeriallyExchangeable M B₁ X₁ B₂ X₂) :
    X₁.ncard = X₂.ncard := h.isSymmExchangeableSet.ncard_eq

/-- Singleton serial exchangeability coincides with single-element symmetric exchangeability. -/
theorem isSeriallyExchangeable_singleton_iff :
    IsSeriallyExchangeable M B₁ {x} B₂ {y} ↔ IsSymmExchangeableElem M B₁ B₂ x y := by
  refine ⟨fun h ↦ isSymmExchangeableSet_singleton_iff.mp h.isSymmExchangeableSet, fun h ↦ ?_⟩
  obtain ⟨hB₁, hB₂, hx, hy, h₁, h₂⟩ := (isSymmExchangeableElem_def M B₁ B₂ x y).mp h
  let f₁ : Fin 1 ↪ α := ⟨fun _ ↦ x, fun i j _ ↦ Subsingleton.elim i j⟩
  let f₂ : Fin 1 ↪ α := ⟨fun _ ↦ y, fun i j _ ↦ Subsingleton.elim i j⟩
  have hr₁ : Set.range f₁ = {x} := Set.ext fun _ ↦ ⟨fun ⟨_, hz⟩ ↦ hz.symm, fun hz ↦ ⟨0, hz.symm⟩⟩
  have hr₂ : Set.range f₂ = {y} := Set.ext fun _ ↦ ⟨fun ⟨_, hz⟩ ↦ hz.symm, fun hz ↦ ⟨0, hz.symm⟩⟩
  refine ⟨1, f₁, f₂, hr₁, hr₂, hB₁, hB₂, hr₁.symm ▸ singleton_subset_iff.mpr hx,
    hr₂.symm ▸ singleton_subset_iff.mpr hy, fun i ↦ ?_⟩
  have huniv : {j : Fin 1 | j ≤ i} = Set.univ :=
    eq_univ_of_forall fun j ↦ (Subsingleton.elim j i).le
  rw [huniv, image_univ, image_univ, hr₁, hr₂]; exact ⟨h₁, h₂⟩

/-- A matroid `M` has the `k`-serial exchange property if for any two bases `B₁, B₂` of `M` and
any finite `X₁ ⊆ B₁` with `X₁.ncard = k`, some `X₂ ⊆ B₂` is serially exchangeable with `X₁`. -/
def HasSerialExchangeProp (M : Matroid α) (k : ℕ) : Prop :=
  ∀ ⦃B₁ B₂ X₁ : Set α⦄, M.IsBase B₁ → M.IsBase B₂ → X₁ ⊆ B₁ →
    X₁.Finite → X₁.ncard = k → ∃ X₂ ⊆ B₂, IsSeriallyExchangeable M B₁ X₁ B₂ X₂

/-- Unfolded definition of `HasSerialExchangeProp`. -/
lemma hasSerialExchangeProp_def (M : Matroid α) (k : ℕ) :
    HasSerialExchangeProp M k ↔ ∀ ⦃B₁ B₂ X₁ : Set α⦄, M.IsBase B₁ → M.IsBase B₂ → X₁ ⊆ B₁ →
      X₁.Finite → X₁.ncard = k → ∃ X₂ ⊆ B₂, IsSeriallyExchangeable M B₁ X₁ B₂ X₂ := Iff.rfl

/-- For a finite-rank matroid, `X₁.Finite` in `HasSerialExchangeProp` is automatic. -/
@[simp, grind =] lemma hasSerialExchangeProp_iff_of_rankFinite [M.RankFinite] {k : ℕ} :
    HasSerialExchangeProp M k ↔ ∀ ⦃B₁ B₂ X₁ : Set α⦄, M.IsBase B₁ → M.IsBase B₂ → X₁ ⊆ B₁ →
      X₁.ncard = k → ∃ X₂ ⊆ B₂, IsSeriallyExchangeable M B₁ X₁ B₂ X₂ :=
  ⟨fun h _ _ _ hB₁ hB₂ hX₁ hk ↦ h hB₁ hB₂ hX₁ (hB₁.finite.subset hX₁) hk,
    fun h _ _ _ hB₁ hB₂ hX₁ _ hk ↦ h hB₁ hB₂ hX₁ hk⟩

/-- For positive `k`, `X₁.ncard = k` forces `X₁.Finite`, simplifying `HasSerialExchangeProp`. -/
lemma hasSerialExchangeProp_iff_of_pos {k : ℕ} (hk : 0 < k) :
    HasSerialExchangeProp M k ↔ ∀ ⦃B₁ B₂ X₁ : Set α⦄, M.IsBase B₁ → M.IsBase B₂ → X₁ ⊆ B₁ →
      X₁.ncard = k → ∃ X₂ ⊆ B₂, IsSeriallyExchangeable M B₁ X₁ B₂ X₂ :=
  ⟨fun h _ _ _ hB₁ hB₂ hX₁ hcard ↦ h hB₁ hB₂ hX₁ (finite_of_ncard_pos (hcard.symm ▸ hk)) hcard,
    fun h _ _ _ hB₁ hB₂ hX₁ _ hcard ↦ h hB₁ hB₂ hX₁ hcard⟩

/-- Every matroid has the `0`-serial exchange property. -/
@[simp] theorem hasSerialExchangeProp_zero (M : Matroid α) : HasSerialExchangeProp M 0 := by
  intro B₁ B₂ X₁ hB₁ hB₂ _ hfin hcard; rw [(ncard_eq_zero hfin).mp hcard]
  exact ⟨∅, empty_subset B₂, isSeriallyExchangeable_empty hB₁ hB₂⟩

/-- Every matroid has the `1`-serial exchange property, by symmetric basis exchange. -/
@[simp] theorem hasSerialExchangeProp_one (M : Matroid α) : HasSerialExchangeProp M 1 := by
  intro B₁ B₂ X₁ hB₁ hB₂ hX₁ _ hcard; obtain ⟨x, rfl⟩ := ncard_eq_one.mp hcard
  obtain ⟨y, hyB₂, hsymm⟩ := exists_symmExchangeableElem hB₁ hB₂ (singleton_subset_iff.mp hX₁)
  exact ⟨{y}, singleton_subset_iff.mpr hyB₂, isSeriallyExchangeable_singleton_iff.mpr hsymm⟩

/-- **Kotlar–Ziv Conjecture** (Kotlar and Ziv, *J. Graph Theory* **73** (2013), 296–304): every
finite-rank matroid `M` has the `k`-serial exchange property for every `k ≤ M.rank`. -/
def KotlarZivConjecture : Prop :=
  ∀ (α : Type u) (M : Matroid α) [M.RankFinite] (k : ℕ), k ≤ M.rank → HasSerialExchangeProp M k

/-- Unfolded definition of `KotlarZivConjecture`. -/
lemma kotlarZivConjecture_def : KotlarZivConjecture.{u} ↔
    ∀ (α : Type u) (M : Matroid α) [M.RankFinite] (k : ℕ),
      k ≤ M.rank → HasSerialExchangeProp M k := Iff.rfl

/-- Equivalent formulation of `KotlarZivConjecture` quantifying over `0 < k ≤ M.rank`. -/
lemma kotlarZivConjecture_iff_pos : KotlarZivConjecture.{u} ↔
    ∀ (α : Type u) (M : Matroid α) [M.RankFinite] (k : ℕ),
      0 < k → k ≤ M.rank → HasSerialExchangeProp M k := by
  refine ⟨fun h α M _ k _ hk ↦ h α M k hk, fun h α M _ k hk ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · exact hasSerialExchangeProp_zero M
  · exact h α M k hpos hk

/-! #### Cyclic Base Orderings and the Gabow–Cordovil–Moreira Conjecture -/

/-- Concatenation `(b₁ 0, …, b₁ (n - 1), b₂ 0, …, b₂ (n - 1))` into a `2 * n`-tuple. -/
def cyclicConcat {n : ℕ} (b₁ b₂ : Fin n → α) (i : Fin (2 * n)) : α :=
  if h : i.val < n then b₁ ⟨i.val, h⟩ else b₂ ⟨i.val - n, by omega⟩

/-- Unfolded definition of `cyclicConcat`. -/
lemma cyclicConcat_def {n : ℕ} (b₁ b₂ : Fin n → α) (i : Fin (2 * n)) :
    cyclicConcat b₁ b₂ i =
      if h : i.val < n then b₁ ⟨i.val, h⟩ else b₂ ⟨i.val - n, by omega⟩ := rfl

/-- On the first `n` indices, `cyclicConcat b₁ b₂` evaluates `b₁`. -/
@[simp] lemma cyclicConcat_lt {n : ℕ} (b₁ b₂ : Fin n → α) {i : Fin (2 * n)} (h : i.val < n) :
    cyclicConcat b₁ b₂ i = b₁ ⟨i.val, h⟩ := by simp [cyclicConcat, h]

/-- On the second `n` indices, `cyclicConcat b₁ b₂` evaluates `b₂`. -/
@[simp] lemma cyclicConcat_ge {n : ℕ} (b₁ b₂ : Fin n → α) {i : Fin (2 * n)} (h : n ≤ i.val) :
    cyclicConcat b₁ b₂ i = b₂ ⟨i.val - n, by omega⟩ := by simp [cyclicConcat, not_lt.mpr h]

/-- For embeddings `b₁ b₂ : Fin n ↪ α`, `cyclicConcat b₁ b₂` is injective iff `range b₁` and
`range b₂` are disjoint. -/
@[simp] lemma cyclicConcat_injective_iff {n : ℕ} {b₁ b₂ : Fin n ↪ α} :
    Injective (cyclicConcat b₁ b₂) ↔ Disjoint (Set.range b₁) (Set.range b₂) := by
  refine ⟨fun hinj ↦ Set.disjoint_left.mpr ?_, fun hdisj i j hij ↦ ?_⟩
  · rintro _ ⟨u, rfl⟩ ⟨v, hvu⟩
    have hu : u.val < 2 * n := by have := u.isLt; omega
    have hv : n + v.val < 2 * n := by have := v.isLt; omega
    have h₁ : cyclicConcat b₁ b₂ ⟨u.val, hu⟩ = b₁ u := cyclicConcat_lt b₁ b₂ u.isLt
    have h₂ : cyclicConcat b₁ b₂ ⟨n + v.val, hv⟩ = b₂ v := by
      rw [cyclicConcat_ge b₁ b₂ (show n ≤ n + v.val from Nat.le_add_right n v.val)]
      congr 1; ext; dsimp; omega
    have hval : u.val = n + v.val := congr_arg Fin.val (hinj (h₁.trans (hvu.symm.trans h₂.symm)))
    omega
  · by_cases hi : i.val < n <;> by_cases hj : j.val < n
    · rw [cyclicConcat_lt b₁ b₂ hi, cyclicConcat_lt b₁ b₂ hj] at hij
      exact Fin.ext (congr_arg (Fin.val : Fin n → ℕ) (b₁.injective hij))
    · rw [cyclicConcat_lt b₁ b₂ hi, cyclicConcat_ge b₁ b₂ (not_lt.mp hj)] at hij
      exact (Set.disjoint_left.mp hdisj ⟨_, rfl⟩ ⟨_, hij.symm⟩).elim
    · rw [cyclicConcat_ge b₁ b₂ (not_lt.mp hi), cyclicConcat_lt b₁ b₂ hj] at hij
      exact (Set.disjoint_left.mp hdisj ⟨_, rfl⟩ ⟨_, hij⟩).elim
    · rw [cyclicConcat_ge b₁ b₂ (not_lt.mp hi), cyclicConcat_ge b₁ b₂ (not_lt.mp hj)] at hij
      have hval : i.val - n = j.val - n := congr_arg (Fin.val : Fin n → ℕ) (b₂.injective hij)
      ext; omega

/-- Set of `n` consecutive elements starting at offset `s` in `(b₁ 0, …, b₂ (n - 1))`. -/
def cyclicWindow {n : ℕ} (b₁ b₂ : Fin n → α) (s : ℕ) : Set α :=
  {a : α | ∃ t : Fin n,
    cyclicConcat b₁ b₂ ⟨(s + t.val) % (2 * n), Nat.mod_lt _ (by have := t.isLt; omega)⟩ = a}

/-- Unfolded definition of `cyclicWindow`. -/
lemma cyclicWindow_def {n : ℕ} (b₁ b₂ : Fin n → α) (s : ℕ) :
    cyclicWindow b₁ b₂ s = {a : α | ∃ t : Fin n, cyclicConcat b₁ b₂
      ⟨(s + t.val) % (2 * n), Nat.mod_lt _ (by have := t.isLt; omega)⟩ = a} := rfl

private lemma cyclicConcat_shift_n {n : ℕ} (hn : 0 < n) (b₁ b₂ : Fin n → α) (z : ℕ) :
    cyclicConcat b₁ b₂ ⟨(n + z) % (2 * n), Nat.mod_lt _ (by omega)⟩ =
      cyclicConcat b₂ b₁ ⟨z % (2 * n), Nat.mod_lt _ (by omega)⟩ := by
  let x := z % (2 * n)
  have hx2 : x < 2 * n := Nat.mod_lt z (by omega)
  have hmod : (n + z) % (2 * n) = (n + x) % (2 * n) := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : n < 2 * n)]
  by_cases hxn : x < n
  · have hmod' : (n + z) % (2 * n) = n + x := hmod.trans (Nat.mod_eq_of_lt (by omega))
    rw [cyclicConcat_ge b₁ b₂ (show n ≤ (n + z) % (2 * n) by omega),
      cyclicConcat_lt b₂ b₁ (show z % (2 * n) < n from hxn)]
    congr 1; ext; dsimp; omega
  · have hmod' : (n + z) % (2 * n) = x - n := by
      rw [hmod, show n + x = (x - n) + 2 * n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [cyclicConcat_lt b₁ b₂ (show (n + z) % (2 * n) < n by omega),
      cyclicConcat_ge b₂ b₁ (show n ≤ z % (2 * n) by omega)]
    congr 1; ext; dsimp [x] at hmod' ⊢; omega

/-- Shifting the starting offset by `n` swaps `b₁` and `b₂`. -/
@[simp] lemma cyclicWindow_add_n {n : ℕ} (b₁ b₂ : Fin n → α) (s : ℕ) :
    cyclicWindow b₁ b₂ (n + s) = cyclicWindow b₂ b₁ s := by
  ext a; simp only [cyclicWindow_def, mem_ofPred_eq]
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨t, ?_⟩, fun ⟨t, ht⟩ ↦ ⟨t, ?_⟩⟩
  · rw [add_assoc] at ht; rwa [← cyclicConcat_shift_n (by have := t.isLt; omega) b₁ b₂ (s + t.val)]
  · rw [add_assoc, cyclicConcat_shift_n (by have := t.isLt; omega) b₁ b₂ (s + t.val)]; exact ht

/-- `cyclicWindow b₁ b₂` is periodic with period `2 * n`. -/
lemma cyclicWindow_mod {n : ℕ} (b₁ b₂ : Fin n → α) (s : ℕ) :
    cyclicWindow b₁ b₂ (s % (2 * n)) = cyclicWindow b₁ b₂ s := by
  ext a; simp only [cyclicWindow_def, mem_ofPred_eq]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, by simpa only [Nat.mod_add_mod] using ht⟩,
    fun ⟨t, ht⟩ ↦ ⟨t, by simpa only [Nat.mod_add_mod] using ht⟩⟩

/-- Explicit prefix-replacement formula for `cyclicWindow b₁ b₂ m` whenever `m ≤ n`. -/
lemma cyclicWindow_eq_of_le {n : ℕ} (b₁ b₂ : Fin n ↪ α) {m : ℕ} (hm : m ≤ n) :
    cyclicWindow b₁ b₂ m =
      (Set.range b₁ \ (b₁ '' {j : Fin n | j.val < m})) ∪ (b₂ '' {j : Fin n | j.val < m}) := by
  ext a; simp only [cyclicWindow_def, mem_ofPred_eq, mem_union, mem_sdiff, mem_range, mem_image]
  constructor
  · rintro ⟨t, rfl⟩
    have ht : t.val < n := t.isLt
    have hmod : (m + t.val) % (2 * n) = m + t.val := Nat.mod_eq_of_lt (by omega)
    by_cases hmt : m + t.val < n
    · left; rw [cyclicConcat_lt b₁ b₂ (show (m + t.val) % (2 * n) < n by omega)]
      refine ⟨⟨⟨m + t.val, hmt⟩, by congr 1; ext; exact hmod.symm⟩, fun ⟨j, hjm, hj⟩ ↦ ?_⟩
      have heq : j.val = (m + t.val) % (2 * n) := congr_arg Fin.val (b₁.injective hj)
      omega
    · right; rw [cyclicConcat_ge b₁ b₂ (show n ≤ (m + t.val) % (2 * n) by omega)]
      exact ⟨⟨m + t.val - n, by omega⟩, by dsimp; omega, by congr 1; ext; dsimp; omega⟩
  · rintro (⟨⟨u, rfl⟩, hnot⟩ | ⟨v, hvm, rfl⟩)
    · have hu : u.val < n := u.isLt
      have hmu : m ≤ u.val := le_of_not_gt fun hlt ↦ hnot ⟨u, hlt, rfl⟩
      refine ⟨⟨u.val - m, by omega⟩, ?_⟩
      have hmod : (m + (u.val - m)) % (2 * n) = u.val := by
        rw [Nat.add_sub_of_le hmu, Nat.mod_eq_of_lt (by omega)]
      rw [cyclicConcat_lt b₁ b₂ (show (m + (u.val - m)) % (2 * n) < n by omega)]
      congr 1; ext; exact hmod
    · refine ⟨⟨n + v.val - m, by omega⟩, ?_⟩
      have hmod : (m + (n + v.val - m)) % (2 * n) = n + v.val := by
        rw [Nat.add_sub_of_le (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [cyclicConcat_ge b₁ b₂ (show n ≤ (m + (n + v.val - m)) % (2 * n) by omega)]
      congr 1; ext; dsimp; omega

/-- At offset `0`, `cyclicWindow b₁ b₂ 0` equals `Set.range b₁`. -/
@[simp] lemma cyclicWindow_zero {n : ℕ} (b₁ b₂ : Fin n ↪ α) :
    cyclicWindow b₁ b₂ 0 = Set.range b₁ := by
  simpa using cyclicWindow_eq_of_le b₁ b₂ (Nat.zero_le n)

/-- Bases `B₁` and `B₂` of `M` admit a cyclic base ordering of length `2 * n` if there exist
orderings `b₁ b₂ : Fin n ↪ α` of `B₁` and `B₂` whose concatenation is injective and every
`n`-element cyclic window is a base of `M`. -/
def HasCyclicBaseOrdering (M : Matroid α) (n : ℕ) (B₁ B₂ : Set α) : Prop :=
  M.IsBase B₁ ∧ M.IsBase B₂ ∧ ∃ b₁ b₂ : Fin n ↪ α,
    Set.range b₁ = B₁ ∧ Set.range b₂ = B₂ ∧ Injective (cyclicConcat b₁ b₂) ∧
      ∀ s : ℕ, M.IsBase (cyclicWindow b₁ b₂ s)

/-- Simp characterization of `HasCyclicBaseOrdering`. -/
@[simp, grind =] lemma hasCyclicBaseOrdering_iff {n : ℕ} :
    HasCyclicBaseOrdering M n B₁ B₂ ↔ M.IsBase B₁ ∧ M.IsBase B₂ ∧ ∃ b₁ b₂ : Fin n ↪ α,
      Set.range b₁ = B₁ ∧ Set.range b₂ = B₂ ∧ Injective (cyclicConcat b₁ b₂) ∧
        ∀ s : ℕ, M.IsBase (cyclicWindow b₁ b₂ s) := Iff.rfl

/-- Explicit-argument unfolding lemma for `HasCyclicBaseOrdering`. -/
lemma hasCyclicBaseOrdering_def (M : Matroid α) (n : ℕ) (B₁ B₂ : Set α) :
    HasCyclicBaseOrdering M n B₁ B₂ ↔ M.IsBase B₁ ∧ M.IsBase B₂ ∧ ∃ b₁ b₂ : Fin n ↪ α,
      Set.range b₁ = B₁ ∧ Set.range b₂ = B₂ ∧ Injective (cyclicConcat b₁ b₂) ∧
        ∀ s : ℕ, M.IsBase (cyclicWindow b₁ b₂ s) := Iff.rfl

/-- For `0 < n`, checking all cyclic windows `s : ℕ` is equivalent to checking `s < 2 * n`. -/
lemma forall_isBase_cyclicWindow_iff_lt {n : ℕ} (hn : 0 < n) {b₁ b₂ : Fin n → α} :
    (∀ s : ℕ, M.IsBase (cyclicWindow b₁ b₂ s)) ↔ ∀ s < 2 * n, M.IsBase (cyclicWindow b₁ b₂ s) :=
  ⟨fun h s _ ↦ h s, fun h s ↦ by
    rw [← cyclicWindow_mod]; exact h (s % (2 * n)) (Nat.mod_lt s (by omega))⟩

private lemma isBase_cyclicWindow_of_lt {k : ℕ} {x₁ x₂ : Fin k ↪ α}
    (hB : M.IsBase (Set.range x₁))
    (hstep : ∀ i : Fin k, M.IsBase ((Set.range x₁ \ (x₁ '' {j | j ≤ i})) ∪ (x₂ '' {j | j ≤ i})))
    {r : ℕ} (hrk : r < k) : M.IsBase (cyclicWindow x₁ x₂ r) := by
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · rwa [cyclicWindow_zero]
  · let i : Fin k := ⟨r - 1, by omega⟩
    have hri : r = i.val + 1 := by dsimp [i]; omega
    have hle_eq : {j : Fin k | j.val < i.val + 1} = {j : Fin k | j ≤ i} := by ext j; simp
    rw [hri, cyclicWindow_eq_of_le x₁ x₂ (by have := i.isLt; omega), hle_eq]; exact hstep i

/-- Equivalence between a cyclic base ordering of disjoint bases `B₁` and `B₂` of a rank-`n`
matroid `M` and full-basis serial exchangeability `IsSeriallyExchangeable M B₁ B₁ B₂ B₂`. -/
theorem hasCyclicBaseOrdering_iff_isSeriallyExchangeable {n : ℕ}
    (hn : M.rank = n) (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂) (hdisj : Disjoint B₁ B₂) :
    HasCyclicBaseOrdering M n B₁ B₂ ↔ IsSeriallyExchangeable M B₁ B₁ B₂ B₂ := by
  constructor
  · rintro ⟨_, _, b₁, b₂, hb₁, hb₂, _, hwin⟩
    refine ⟨n, b₁, b₂, hb₁, hb₂, hB₁, hB₂, hb₁.subset, hb₂.subset, fun i ↦ ?_⟩
    have hi : i.val + 1 ≤ n := i.isLt
    have hle_eq : {j : Fin n | j ≤ i} = {j : Fin n | j.val < i.val + 1} := by ext j; simp
    have hw₁ := hwin (i.val + 1); rw [cyclicWindow_eq_of_le b₁ b₂ hi, hb₁, ← hle_eq] at hw₁
    have hw₂ := hwin (n + (i.val + 1))
    rw [cyclicWindow_add_n, cyclicWindow_eq_of_le b₂ b₁ hi, hb₂, ← hle_eq] at hw₂
    exact ⟨hw₁, hw₂⟩
  · rintro ⟨k, x₁, x₂, hx₁, hx₂, _, _, _, _, hstep⟩
    have hkn : k = n := by
      have hc : (Set.range x₁).ncard = k := by
        rw [ncard_range_of_injective x₁.injective, Nat.card_fin]
      rw [hx₁, hB₁.ncard_eq_rank, hn] at hc; exact hc.symm
    subst hkn
    refine ⟨hB₁, hB₂, x₁, x₂, hx₁, hx₂,
      cyclicConcat_injective_iff.mpr (hx₁.symm ▸ hx₂.symm ▸ hdisj), fun s ↦ ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hB₁e : B₁ = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hz ↦ by
        obtain ⟨t, _⟩ := hx₁.symm ▸ hz; exact t.elim0
      have hwe : cyclicWindow x₁ x₂ s = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun _ ⟨t, _⟩ ↦ t.elim0
      rwa [hwe, ← hB₁e]
    · rw [← cyclicWindow_mod]
      let r := s % (2 * k); have hr : r < 2 * k := Nat.mod_lt s (by omega)
      change M.IsBase (cyclicWindow x₁ x₂ r)
      by_cases hrk : r < k
      · exact isBase_cyclicWindow_of_lt (hx₁.symm ▸ hB₁) (fun i ↦ hx₁.symm ▸ (hstep i).1) hrk
      · rw [show r = k + (r - k) by omega, cyclicWindow_add_n]
        exact isBase_cyclicWindow_of_lt (hx₂.symm ▸ hB₂)
          (fun i ↦ hx₂.symm ▸ (hstep i).2) (by omega)

/-- **Conjecture of Gabow and of Cordovil and Moreira** (Gabow, *Math. Program.* **10** (1976),
271–276; Cordovil and Moreira, *Combinatorica* **13** (1993), 157–165): any two disjoint bases
`B₁` and `B₂` of a finite-rank matroid `M` of rank `n` admit a cyclic base ordering. -/
def GabowCordovilMoreiraConjecture : Prop :=
  ∀ (α : Type u) (M : Matroid α) [M.RankFinite] (n : ℕ) (B₁ B₂ : Set α),
    M.rank = n → M.IsBase B₁ → M.IsBase B₂ → Disjoint B₁ B₂ → HasCyclicBaseOrdering M n B₁ B₂

/-- Unfolded definition of `GabowCordovilMoreiraConjecture`. -/
lemma gabowCordovilMoreiraConjecture_def :
    GabowCordovilMoreiraConjecture.{u} ↔
      ∀ (α : Type u) (M : Matroid α) [M.RankFinite] (n : ℕ) (B₁ B₂ : Set α),
        M.rank = n → M.IsBase B₁ → M.IsBase B₂ → Disjoint B₁ B₂ →
          HasCyclicBaseOrdering M n B₁ B₂ := Iff.rfl

/-- Equivalent formulation of `GabowCordovilMoreiraConjecture`: for any two disjoint bases `B₁`
and `B₂` of a finite-rank matroid `M`, `B₁` is serially exchangeable with `B₂`. -/
theorem gabowCordovilMoreiraConjecture_iff_seriallyExchangeable :
    GabowCordovilMoreiraConjecture.{u} ↔
      ∀ (α : Type u) (M : Matroid α) [M.RankFinite] (B₁ B₂ : Set α),
        M.IsBase B₁ → M.IsBase B₂ → Disjoint B₁ B₂ →
          IsSeriallyExchangeable M B₁ B₁ B₂ B₂ :=
  ⟨fun h α M _ B₁ B₂ hB₁ hB₂ hdisj ↦
      (hasCyclicBaseOrdering_iff_isSeriallyExchangeable rfl hB₁ hB₂ hdisj).mp
        (h α M M.rank B₁ B₂ rfl hB₁ hB₂ hdisj),
    fun h α M _ _ B₁ B₂ hn hB₁ hB₂ hdisj ↦
      (hasCyclicBaseOrdering_iff_isSeriallyExchangeable hn hB₁ hB₂ hdisj).mpr
        (h α M B₁ B₂ hB₁ hB₂ hdisj)⟩

/-- The Kotlar–Ziv Conjecture implies the Gabow–Cordovil–Moreira Conjecture. -/
theorem KotlarZivConjecture.gabowCordovilMoreiraConjecture
    (hKZ : KotlarZivConjecture.{u}) : GabowCordovilMoreiraConjecture.{u} := by
  rw [gabowCordovilMoreiraConjecture_iff_seriallyExchangeable]
  intro α M _ B₁ B₂ hB₁ hB₂ _
  obtain ⟨X₂, hX₂B₂, hser⟩ :=
    hKZ α M M.rank le_rfl hB₁ hB₂ Subset.rfl hB₁.finite hB₁.ncard_eq_rank
  have hX₂eq : X₂ = B₂ := eq_of_subset_of_ncard_le hX₂B₂
    (by rw [← hser.ncard_eq, hB₁.ncard_eq_rank, hB₂.ncard_eq_rank]) hB₂.finite
  rwa [hX₂eq] at hser

end SerialExchange

/-! ### 4. Compatible One-Sided Serial Orderings from Subset Exchanges -/

section CompatibleSerialOrdering

variable {α : Type*} {M : Matroid α} {D₁ D₂ X₁ X₂ : Set α}

private lemma exists_prefix_serial_embedding {k : ℕ} (h : CanExchangeInto M D₁ X₁ D₂ X₂)
    (x₂ : Fin k ↪ α) (hx₂ : Set.range x₂ = X₂) :
    ∀ m ≤ k, ∃ f : Fin m ↪ α, Set.range f ⊆ X₁ ∧
      (∀ (t : Fin m) (s : Fin k), m ≤ s.val → f t ≠ x₂ s) ∧
      ∀ r ≤ m,
        M.IsBase ((D₂ \ (x₂ '' {s : Fin k | s.val < r})) ∪ (f '' {t : Fin m | t.val < r})) := by
  obtain ⟨_, hD₂, _, hX₂D₂, hD₂'⟩ := h
  intro m hm
  induction m with
  | zero =>
    let f₀ : Fin 0 ↪ α := ⟨Fin.elim0, fun i ↦ i.elim0⟩
    refine ⟨f₀, fun _ ⟨i, _⟩ ↦ i.elim0, fun t ↦ t.elim0, fun r hr ↦ ?_⟩
    obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hr; simpa [f₀] using hD₂
  | succ m ih =>
    obtain ⟨f, hfX₁, hf_ne, hf_base⟩ := ih (Nat.le_of_succ_le hm)
    have huniv_m : {t : Fin m | t.val < m} = Set.univ := eq_univ_of_forall fun t ↦ t.isLt
    have hBm : M.IsBase ((D₂ \ (x₂ '' {s : Fin k | s.val < m})) ∪ Set.range f) := by
      simpa [huniv_m] using hf_base m le_rfl
    let a : α := x₂ ⟨m, hm⟩
    have haD₂ : a ∈ D₂ := hX₂D₂ (hx₂ ▸ ⟨⟨m, hm⟩, rfl⟩)
    have ha_not_lt : a ∉ x₂ '' {s : Fin k | s.val < m} := fun ⟨s, hsm, hs⟩ ↦
      ne_of_lt hsm (congr_arg Fin.val (x₂.injective hs))
    have haBm : a ∈ (D₂ \ (x₂ '' {s : Fin k | s.val < m})) ∪ Set.range f := Or.inl ⟨haD₂, ha_not_lt⟩
    have ha_not_f : a ∉ Set.range f := fun ⟨t, hft⟩ ↦ hf_ne t ⟨m, hm⟩ le_rfl hft
    let I : Set α := ((D₂ \ (x₂ '' {s : Fin k | s.val < m})) ∪ Set.range f) \ {a}
    obtain ⟨y, hyD₂'I, hy_indep⟩ :=
      hBm.exists_insert_of_ssubset (sdiff_singleton_ssubset.mpr haBm) hD₂'
    have hy_base : M.IsBase (insert y I) :=
      insert_isBase_of_insert_indep (fun haI ↦ haI.2 rfl) hyD₂'I.2
        (by rwa [Set.insert_sdiff_self_of_mem haBm]) hy_indep
    have hI_eq : I = (D₂ \ (x₂ '' {s : Fin k | s.val < m + 1})) ∪ Set.range f := by
      have himg : x₂ '' {s : Fin k | s.val < m + 1} = insert a (x₂ '' {s : Fin k | s.val < m}) := by
        ext z; simp only [mem_image, mem_ofPred_eq, mem_insert_iff, a]
        exact ⟨fun ⟨s, hs, hsz⟩ ↦ (Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hs)).elim
            (fun hsm ↦ Or.inl (hsz.symm.trans (by congr 1; ext; exact hsm)))
            (fun hsm ↦ Or.inr ⟨s, hsm, hsz⟩),
          fun hz ↦ hz.elim (fun hza ↦ ⟨⟨m, hm⟩, Nat.lt_succ_self m, hza.symm⟩)
            fun ⟨s, hs, hsz⟩ ↦ ⟨s, Nat.lt_succ_of_lt hs, hsz⟩⟩
      rw [himg]; ext z; simp only [I, mem_sdiff, mem_union, mem_singleton_iff, mem_insert_iff]
      by_cases hza : z = a
      · subst hza; simp [ha_not_f]
      · tauto
    have hyI' : y ∉ (D₂ \ (x₂ '' {s : Fin k | s.val < m + 1})) ∪ Set.range f := hI_eq ▸ hyD₂'I.2
    have hy_not_f : y ∉ Set.range f := fun h ↦ hyI' (Or.inr h)
    have hyX₁ : y ∈ X₁ := hyD₂'I.1.elim
      (fun hyD₂X₂ ↦ (hyI' (Or.inl ⟨hyD₂X₂.1, fun ⟨s, _, hs⟩ ↦ hyD₂X₂.2 (hx₂ ▸ ⟨s, hs⟩)⟩)).elim) id
    let f' : Fin (m + 1) ↪ α := Fin.Embedding.snoc f hy_not_f
    have hf'_range : Set.range f' = insert y (Set.range f) := Fin.range_snoc f y
    refine ⟨f', hf'_range ▸ insert_subset hyX₁ hfX₁, fun t s hms ↦ ?_, fun r hr ↦ ?_⟩
    · induction t using Fin.lastCases with
      | last =>
        rw [Fin.Embedding.snoc_last]; intro hyx
        refine hyI' (Or.inl ⟨hyx ▸ hX₂D₂ (hx₂ ▸ ⟨s, rfl⟩), fun ⟨u, hum, hu⟩ ↦ ?_⟩)
        have heq : u.val = s.val := congr_arg Fin.val (x₂.injective (hu.trans hyx))
        dsimp at hum; omega
      | cast u => rw [Fin.Embedding.snoc_castSucc]; exact hf_ne u s (by omega)
    · rcases Nat.eq_or_lt_of_le hr with rfl | hrm
      · have huniv_succ : {t : Fin (m + 1) | t.val < m + 1} = Set.univ :=
          eq_univ_of_forall fun t ↦ t.isLt
        rw [huniv_succ, image_univ, hf'_range, union_insert, ← hI_eq]; exact hy_base
      · have himg_f : f' '' {t : Fin (m + 1) | t.val < r} = f '' {t : Fin m | t.val < r} := by
          ext z; simp only [mem_image, mem_ofPred_eq]
          refine ⟨?_, fun ⟨u, hur, hzu⟩ ↦ ⟨u.castSucc, by rwa [Fin.val_castSucc],
            (Fin.Embedding.snoc_castSucc (x := f) (ha := hy_not_f) (i := u)).trans hzu⟩⟩
          rintro ⟨t, htr, rfl⟩
          induction t using Fin.lastCases with
          | last => change m < r at htr; omega
          | cast u =>
            rw [Fin.val_castSucc] at htr
            exact ⟨u, htr, (Fin.Embedding.snoc_castSucc (x := f) (ha := hy_not_f) (i := u)).symm⟩
        rw [himg_f]; exact hf_base r (Nat.lt_succ_iff.mp hrm)

/-- General compatible one-sided serial ordering theorem: if `CanExchangeInto M D₁ X₁ D₂ X₂`
holds in an arbitrary matroid `M`, `X₁` is finite with `X₁.ncard = X₂.ncard`, and
`x₂ : Fin k ↪ α` enumerates `X₂`, then there exists `x₁ : Fin k ↪ α` enumerating `X₁` such that
`(D₂ \ (x₂ '' {j | j ≤ i})) ∪ (x₁ '' {j | j ≤ i})` is a base of `M` for every `i : Fin k`. -/
theorem CanExchangeInto.exists_serial_ordering {k : ℕ} (h : CanExchangeInto M D₁ X₁ D₂ X₂)
    (hfin : X₁.Finite) (hcard : X₁.ncard = X₂.ncard) (x₂ : Fin k ↪ α) (hx₂ : Set.range x₂ = X₂) :
    ∃ x₁ : Fin k ↪ α, Set.range x₁ = X₁ ∧
      ∀ i : Fin k, M.IsBase ((D₂ \ (x₂ '' {j | j ≤ i})) ∪ (x₁ '' {j | j ≤ i})) := by
  obtain ⟨x₁, hx₁_sub, _, hx₁_base⟩ := exists_prefix_serial_embedding h x₂ hx₂ k le_rfl
  have hx₂_card : X₂.ncard = k := by
    rw [← hx₂, ncard_range_of_injective x₂.injective, Nat.card_fin]
  have hx₁_card : (Set.range x₁).ncard = k := by
    rw [ncard_range_of_injective x₁.injective, Nat.card_fin]
  refine ⟨x₁, eq_of_subset_of_ncard_le hx₁_sub (by omega) hfin, fun i ↦ ?_⟩
  have hle_eq : {j : Fin k | j ≤ i} = {j : Fin k | j.val < i.val + 1} := by ext j; simp
  rw [hle_eq]; exact hx₁_base (i.val + 1) i.isLt

/-- Compatible one-sided serial ordering theorem for finite-rank matroids. -/
theorem exists_serial_ordering_of_canExchangeInto [M.RankFinite] {k : ℕ}
    (h : CanExchangeInto M D₁ X₁ D₂ X₂) (hcard : X₁.ncard = X₂.ncard)
    (x₂ : Fin k ↪ α) (hx₂ : Set.range x₂ = X₂) :
    ∃ x₁ : Fin k ↪ α, Set.range x₁ = X₁ ∧
      ∀ i : Fin k, M.IsBase ((D₂ \ (x₂ '' {j | j ≤ i})) ∪ (x₁ '' {j | j ≤ i})) :=
  h.exists_serial_ordering (h.1.finite.subset h.2.2.1) hcard x₂ hx₂

/-- Under `IsSymmExchangeableSet M D₁ X₁ D₂ X₂`, any ordering `x₂ : Fin k ↪ α` of `X₂` admits a
compatible ordering `x₁ : Fin k ↪ α` of `X₁` making every prefix replacement in `D₂` a base. -/
theorem IsSymmExchangeableSet.exists_serial_ordering_right {k : ℕ}
    (h : IsSymmExchangeableSet M D₁ X₁ D₂ X₂) (x₂ : Fin k ↪ α) (hx₂ : Set.range x₂ = X₂) :
    ∃ x₁ : Fin k ↪ α, Set.range x₁ = X₁ ∧
      ∀ i : Fin k, M.IsBase ((D₂ \ (x₂ '' {j | j ≤ i})) ∪ (x₁ '' {j | j ≤ i})) :=
  h.1.exists_serial_ordering (h.finite_iff.mpr (hx₂ ▸ finite_range x₂)) h.ncard_eq x₂ hx₂

/-- Symmetric form: under `IsSymmExchangeableSet M D₁ X₁ D₂ X₂`, any ordering `x₁ : Fin k ↪ α` of
`X₁` admits a compatible ordering `x₂ : Fin k ↪ α` of `X₂` for prefix replacements in `D₁`. -/
theorem IsSymmExchangeableSet.exists_serial_ordering_left {k : ℕ}
    (h : IsSymmExchangeableSet M D₁ X₁ D₂ X₂) (x₁ : Fin k ↪ α) (hx₁ : Set.range x₁ = X₁) :
    ∃ x₂ : Fin k ↪ α, Set.range x₂ = X₂ ∧
      ∀ i : Fin k, M.IsBase ((D₁ \ (x₁ '' {j | j ≤ i})) ∪ (x₂ '' {j | j ≤ i})) :=
  h.symm.exists_serial_ordering_right x₁ hx₁

end CompatibleSerialOrdering

/-! ### 5. Non-Vacuity Witnesses on `Matroid.unif 2 4` -/

section NonVacuity

private lemma unif_two_four_isBase_pair {a b : Fin 4} (hab : a ≠ b) :
    (Matroid.unif 2 4).IsBase ({a, b} : Set (Fin 4)) := by
  rw [Matroid.unif_isBase_iff (by omega : 2 ≤ 4)]; exact encard_pair hab

/-- Non-vacuity witness for `greene_woodall_nonempty` on `Matroid.unif 2 4`. -/
theorem unif_two_four_greene_woodall :
    ∃ X₂ ⊆ ({2, 3} : Set (Fin 4)), X₂.Nonempty ∧ X₂.ncard = 2 ∧
      IsSymmExchangeableSet (Matroid.unif 2 4) {0, 1} {0, 1} {2, 3} X₂ := by
  have hB₁ := unif_two_four_isBase_pair (a := 0) (b := 1) (by decide)
  have hB₂ := unif_two_four_isBase_pair (a := 2) (b := 3) (by decide)
  have hcard : ({0, 1} : Set (Fin 4)).ncard = 2 := ncard_pair (by decide)
  simpa [hcard] using greene_woodall_nonempty hB₁ hB₂ Subset.rfl ⟨0, mem_insert 0 {1}⟩

/-- Non-vacuity witness for `IsSeriallyExchangeable` on disjoint bases of `Matroid.unif 2 4`. -/
theorem unif_two_four_isSeriallyExchangeable :
    IsSeriallyExchangeable (Matroid.unif 2 4) ({0, 1} : Set (Fin 4)) ({0, 1} : Set (Fin 4))
      ({2, 3} : Set (Fin 4)) ({2, 3} : Set (Fin 4)) := by
  have hB₁ := unif_two_four_isBase_pair (a := 0) (b := 1) (by decide)
  have hB₂ := unif_two_four_isBase_pair (a := 2) (b := 3) (by decide)
  let x₁ : Fin 2 ↪ Fin 4 := ⟨![0, 1], by decide⟩
  let x₂ : Fin 2 ↪ Fin 4 := ⟨![2, 3], by decide⟩
  have hx₁ : Set.range x₁ = ({0, 1} : Set (Fin 4)) := by ext z; simp [x₁, or_comm]
  have hx₂ : Set.range x₂ = ({2, 3} : Set (Fin 4)) := by ext z; simp [x₂, or_comm]
  refine ⟨2, x₁, x₂, hx₁, hx₂, hB₁, hB₂, hx₁.subset, hx₂.subset, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · have hs₀ : {j : Fin 2 | j ≤ 0} = {0} := by ext j; simp
    have h₁ : (({0, 1} : Set (Fin 4)) \ (x₁ '' {0})) ∪ (x₂ '' {0}) = {1, 2} := by
      ext z; simp only [mem_union, mem_sdiff, image_singleton, mem_insert_iff, mem_singleton_iff,
        x₁, x₂, Function.Embedding.coeFn_mk, Matrix.cons_val_zero]; revert z; decide
    have h₂ : (({2, 3} : Set (Fin 4)) \ (x₂ '' {0})) ∪ (x₁ '' {0}) = {3, 0} := by
      ext z; simp only [mem_union, mem_sdiff, image_singleton, mem_insert_iff, mem_singleton_iff,
        x₁, x₂, Function.Embedding.coeFn_mk, Matrix.cons_val_zero]; revert z; decide
    rw [hs₀, h₁, h₂]
    exact ⟨unif_two_four_isBase_pair (by decide), unif_two_four_isBase_pair (by decide)⟩
  · have hs₁ : {j : Fin 2 | j ≤ 1} = Set.univ := eq_univ_of_forall Fin.le_last
    rw [hs₁, image_univ, image_univ, hx₁, hx₂, sdiff_self, empty_union, sdiff_self, empty_union]
    exact ⟨hB₂, hB₁⟩

/-- Non-vacuity witness for `HasCyclicBaseOrdering` on disjoint bases of `Matroid.unif 2 4`. -/
theorem unif_two_four_hasCyclicBaseOrdering :
    HasCyclicBaseOrdering (Matroid.unif 2 4) 2 ({0, 1} : Set (Fin 4)) ({2, 3} : Set (Fin 4)) := by
  have hrank : (Matroid.unif 2 4).rank = 2 := by rw [Matroid.unif_rank_eq]; decide
  have hB₁ := unif_two_four_isBase_pair (a := 0) (b := 1) (by decide)
  have hB₂ := unif_two_four_isBase_pair (a := 2) (b := 3) (by decide)
  have hdisj : Disjoint ({0, 1} : Set (Fin 4)) ({2, 3} : Set (Fin 4)) := by
    rw [Set.disjoint_left]; intro z hz₁ hz₂
    simp only [mem_insert_iff, mem_singleton_iff] at hz₁ hz₂; revert z; decide
  exact (hasCyclicBaseOrdering_iff_isSeriallyExchangeable hrank hB₁ hB₂ hdisj).mpr
    unif_two_four_isSeriallyExchangeable

end NonVacuity

end Papers.arxiv_2305_01085
