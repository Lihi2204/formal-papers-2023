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

public import Papers.arxiv_2305_05317.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto

/-!
# Order-Ideal Classification and Defining-Set Complements in Two-Level Hierarchical Posets

This module establishes the structural classification of order ideals in two-level hierarchical
posets $\mathbb{H}(m, n)$, their binary support representations under coordinate splitting, the
principal sub-ideal vector descriptions, and the complement identities for the defining sets
$D_0$, $D_1$, and $D = D_0 \cup D_1$ from X. Wu, W. Lu, X. P. Qin, and X. W. Cao, *"Minimal Linear
Codes Constructed from hierarchical posets with two levels"* (`arXiv:2305.05317v1`), proved under
standard Lean axioms inside `namespace Papers.arxiv_2305_05317`:

1. **Order-ideal closure and two-level ideal classification**: Galois property
   `orderIdealClosure_le_iff`, downward closure of `HierPoset.lowerLevel`, and the complete
   decomposition of order ideals of `HierPoset m n` into lower-level and upper-level slices
   (`orderIdeal_hierPoset_cases`, `isOrderIdeal_union_of_cases`, `isOrderIdeal_union_iff`).
2. **Binary vector characterization**: characterization of downward-closed and nonempty-ideal
   supports under `splitEquiv m l` (`isLowerSet_support_splitEquiv_symm_iff`,
   `isOrderIdeal_support_splitEquiv_symm_iff`, `orderIdeal_hierPoset_vec_cases`).
3. **Principal sub-ideal vector loci**: explicit union formulas for `lowerSubIdealVecs`
   (`lowerSubIdealVecs_eq`) and `orderSubIdealVecs`
   (`orderSubIdealVecs_eq_lowerSubIdealVecs_sdiff_zero`, `orderSubIdealVecs_eq`), the support
   bridge `mem_subIdeals_upperIdeal_iff`, and zero-vector membership witnesses
   (`zero_not_mem_orderSubIdealVecs`, `zero_mem_lowerSubIdealVecs`).
4. **Defining-set complement identities**: disjointness of $D_0$ and $D_1$, exclusion of `0` from
   $D$, the downward-closed complement identity `complLowerIdealSet_eq`, and the literal nonempty
   order-ideal complement identity `complOrderIdealSet_eq`.

## Main declarations

* `Papers.arxiv_2305_05317.orderIdeal_hierPoset_cases`,
  `Papers.arxiv_2305_05317.isOrderIdeal_union_of_cases`,
  `Papers.arxiv_2305_05317.isOrderIdeal_union_iff`.
* `Papers.arxiv_2305_05317.isLowerSet_support_splitEquiv_symm_iff`,
  `Papers.arxiv_2305_05317.isOrderIdeal_support_splitEquiv_symm_iff`,
  `Papers.arxiv_2305_05317.orderIdeal_hierPoset_vec_cases`.
* `Papers.arxiv_2305_05317.lowerSubIdealVecs_eq`,
  `Papers.arxiv_2305_05317.orderSubIdealVecs_eq_lowerSubIdealVecs_sdiff_zero`,
  `Papers.arxiv_2305_05317.orderSubIdealVecs_eq`,
  `Papers.arxiv_2305_05317.mem_subIdeals_upperIdeal_iff`,
  `Papers.arxiv_2305_05317.zero_not_mem_orderSubIdealVecs`,
  `Papers.arxiv_2305_05317.zero_mem_lowerSubIdealVecs`.
* `Papers.arxiv_2305_05317.complLowerIdealSet_eq`,
  `Papers.arxiv_2305_05317.complOrderIdealSet_eq`,
  `Papers.arxiv_2305_05317.complOrderIdealSet_ne_definingSetD`.

## Source correspondence

* `main.tex` (`arXiv:2305.05317v1`):
  * Section 2.1: `orderIdealClosure_le_iff`, `orderIdealClosure_coe`.
  * Section 2.2, Lemma `\label{hmn}`: `orderIdeal_hierPoset_cases`,
    `isOrderIdeal_union_of_cases`, `isOrderIdeal_union_iff`.
  * Section 2.2, Lemma `\label{hmn1}`: `isLowerSet_support_splitEquiv_symm_iff`,
    `isOrderIdeal_support_splitEquiv_symm_iff`, `orderIdeal_hierPoset_vec_cases`.
  * Section 2.2, sub-ideal formula after `\label{hmn1}`: `lowerSubIdealVecs_eq`,
    `orderSubIdealVecs_eq_lowerSubIdealVecs_sdiff_zero`, `orderSubIdealVecs_eq`,
    `mem_subIdeals_upperIdeal_iff`, `zero_not_mem_orderSubIdealVecs`,
    `zero_mem_lowerSubIdealVecs`.
  * Section 3, equations (1)–(3) and `D = D_0 ∪ D_1`: `disjoint_definingSetD0_definingSetD1`,
    `zero_not_mem_definingSetD`, `complLowerIdealSet_eq`, `complOrderIdealSet_eq`,
    `complOrderIdealSet_ne_definingSetD`.

## Formalization Notes

In `arXiv:2305.05317v1`, Section 2.1 defines order ideals to be nonempty, so the empty set
(corresponding to the zero vector `0`) does not belong to $I(\mathbb{P})$
(`zero_not_mem_orderSubIdealVecs`), whereas the unpunctured union
$\{(\mathbf{1}, \gamma) \mid \mathrm{Suppt}(\gamma) \subseteq B\} \cup \{(\beta, \mathbf{0})\}$
in Section 2.2 contains `0` at $\beta = \mathbf{0}$ (`zero_mem_lowerSubIdealVecs`). Consequently,
the downward-closed locus satisfies the unpunctured union (`lowerSubIdealVecs_eq`) with complement
`definingSetD m l B` (`complLowerIdealSet_eq`), while the nonempty order-ideal locus satisfies the
punctured union (`orderSubIdealVecs_eq`) with complement `insert 0 (definingSetD m l B)`
(`complOrderIdealSet_eq`, `complOrderIdealSet_ne_definingSetD`). See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2305_05317

open Finset Set

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_ne_zero_iff_eq_one {x : ZMod 2} : x ≠ 0 ↔ x = 1 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> decide

/-! ### 1. Order-ideal closure and two-level ideal classification -/

section HierPosetIdeals

/-- Universal property of `orderIdealClosure`: the generated order ideal is contained in `I` if
and only if the generating set `E` is contained in `I`. -/
theorem orderIdealClosure_le_iff {α : Type*} [Preorder α] {E : Set α} (hE : E.Nonempty)
    {I : OrderIdeal α} :
    orderIdealClosure E hE ≤ I ↔ E ⊆ I := by
  exact ⟨fun hle ↦ (subset_orderIdealClosure hE).trans (OrderIdeal.coe_subset_coe.mpr hle),
    orderIdealClosure_le hE⟩

/-- The order-ideal closure of an existing `OrderIdeal` equals itself. -/
@[simp]
theorem orderIdealClosure_coe {α : Type*} [Preorder α] (I : OrderIdeal α) :
    orderIdealClosure (I : Set α) I.nonempty = I := by
  exact le_antisymm (orderIdealClosure_le I.nonempty Subset.rfl)
    (OrderIdeal.coe_subset_coe.mp (subset_orderIdealClosure I.nonempty))

/-- The lower level `HierPoset.lowerLevel m n` is downward closed in `HierPoset m n`. -/
theorem HierPoset.isLowerSet_lowerLevel (m n : ℕ) :
    IsLowerSet (HierPoset.lowerLevel m n) := by
  intro y x hxy hyU
  rw [HierPoset.le_iff] at hxy
  rcases hxy with rfl | ⟨hxU, _⟩
  · exact hyU
  · exact HierPoset.mem_lowerLevel_iff.mpr hxU

/-- Every order ideal `I` of `HierPoset m n` can be decomposed as `A ∪ B` with
`A ⊆ HierPoset.lowerLevel m n`, `B ⊆ HierPoset.upperLevel m n`, and either `B = ∅` or
`B.Nonempty ∧ A = HierPoset.lowerLevel m n`. -/
theorem orderIdeal_hierPoset_cases {m n : ℕ} (I : OrderIdeal (HierPoset m n)) :
    ∃ A B : Set (HierPoset m n),
      A ⊆ HierPoset.lowerLevel m n ∧
      B ⊆ HierPoset.upperLevel m n ∧
      (I : Set (HierPoset m n)) = A ∪ B ∧
      (B = ∅ ∨ (B.Nonempty ∧ A = HierPoset.lowerLevel m n)) := by
  refine ⟨(I : Set (HierPoset m n)) ∩ HierPoset.lowerLevel m n,
    (I : Set (HierPoset m n)) ∩ HierPoset.upperLevel m n,
    inter_subset_right, inter_subset_right, ?_, ?_⟩
  · rw [← inter_union_distrib_left, HierPoset.lowerLevel_union_upperLevel, inter_univ]
  · by_cases hB : ((I : Set (HierPoset m n)) ∩ HierPoset.upperLevel m n).Nonempty
    · right
      refine ⟨hB, Subset.antisymm inter_subset_right ?_⟩
      obtain ⟨y, hyI, hyV⟩ := hB
      intro x hxU
      exact ⟨I.mem_of_le (HierPoset.lower_lt_upper hxU hyV).le hyI, hxU⟩
    · exact Or.inl (not_nonempty_iff_eq_empty.mp hB)

/-- Converse decomposition criterion: for `A ⊆ HierPoset.lowerLevel m n` and
`B ⊆ HierPoset.upperLevel m n` with `A ∪ B` nonempty, `A ∪ B` is an order ideal of `HierPoset m n`
whenever `B = ∅` or `A = HierPoset.lowerLevel m n`. -/
theorem isOrderIdeal_union_of_cases {m n : ℕ} {A B : Set (HierPoset m n)}
    (hA : A ⊆ HierPoset.lowerLevel m n) (hB : B ⊆ HierPoset.upperLevel m n)
    (hne : (A ∪ B).Nonempty) (hcase : B = ∅ ∨ A = HierPoset.lowerLevel m n) :
    IsOrderIdeal (A ∪ B) := by
  rw [isOrderIdeal_iff]
  refine ⟨fun y x hxy hy ↦ ?_, hne⟩
  rw [HierPoset.le_iff] at hxy
  rcases hxy with rfl | ⟨hxU, hyV⟩
  · exact hy
  · rcases hcase with rfl | rfl
    · rcases hy with hyA | hyB
      · exact absurd (HierPoset.mem_lowerLevel_iff.mp (hA hyA)) (by omega)
      · exact False.elim hyB
    · exact Or.inl (HierPoset.mem_lowerLevel_iff.mpr hxU)

/-- Necessary and sufficient condition for `A ∪ B` (`A ⊆ HierPoset.lowerLevel m n`,
`B ⊆ HierPoset.upperLevel m n`) to be an order ideal of `HierPoset m n`. -/
theorem isOrderIdeal_union_iff {m n : ℕ} {A B : Set (HierPoset m n)}
    (hA : A ⊆ HierPoset.lowerLevel m n) (hB : B ⊆ HierPoset.upperLevel m n) :
    IsOrderIdeal (A ∪ B) ↔
      (A ∪ B).Nonempty ∧ (B = ∅ ∨ (B.Nonempty ∧ A = HierPoset.lowerLevel m n)) := by
  constructor
  · intro hI
    refine ⟨(isOrderIdeal_iff.mp hI).2, ?_⟩
    obtain ⟨A', B', hA', hB', heq, hcases⟩ := orderIdeal_hierPoset_cases hI.toOrderIdeal
    rw [IsOrderIdeal.coe_toOrderIdeal] at heq
    have hdisj := HierPoset.lowerLevel_disjoint_upperLevel m n
    have hAA' : A = A' := by
      ext x
      constructor
      · intro hxA
        have hxA'B' : x ∈ A' ∪ B' := heq ▸ (Or.inl hxA : x ∈ A ∪ B)
        rcases hxA'B' with hxA' | hxB'
        · exact hxA'
        · exact False.elim (disjoint_left.mp hdisj (hA hxA) (hB' hxB'))
      · intro hxA'
        have hxAB : x ∈ A ∪ B := heq ▸ (Or.inl hxA' : x ∈ A' ∪ B')
        rcases hxAB with hxA | hxB
        · exact hxA
        · exact False.elim (disjoint_left.mp hdisj (hA' hxA') (hB hxB))
    have hBB' : B = B' := by
      ext x
      constructor
      · intro hxB
        have hxA'B' : x ∈ A' ∪ B' := heq ▸ (Or.inr hxB : x ∈ A ∪ B)
        rcases hxA'B' with hxA' | hxB'
        · exact False.elim (disjoint_left.mp hdisj (hA' hxA') (hB hxB))
        · exact hxB'
      · intro hxB'
        have hxAB : x ∈ A ∪ B := heq ▸ (Or.inr hxB' : x ∈ A' ∪ B')
        rcases hxAB with hxA | hxB
        · exact False.elim (disjoint_left.mp hdisj (hA hxA) (hB' hxB'))
        · exact hxB
    rwa [hAA', hBB']
  · rintro ⟨hne, rfl | ⟨_, hAU⟩⟩
    · exact isOrderIdeal_union_of_cases hA hB hne (Or.inl rfl)
    · exact isOrderIdeal_union_of_cases hA hB hne (Or.inr hAU)

end HierPosetIdeals

/-! ### 2. Binary vector characterization of order ideals -/

section VectorCharacterization

/-- The support of `(splitEquiv m l).symm (β, γ)` is downward closed in `HierPoset m (m + l)` if
and only if `γ = 0` or `β = 1`. -/
theorem isLowerSet_support_splitEquiv_symm_iff {m l : ℕ}
    (β : Fin m → ZMod 2) (γ : Fin l → ZMod 2) :
    IsLowerSet (Function.support ((splitEquiv m l).symm (β, γ))) ↔
      (γ = 0 ∨ β = 1) := by
  constructor
  · intro hlow
    by_cases hγ : γ = 0
    · exact Or.inl hγ
    · right
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hγ
      let y : HierPoset m (m + l) := ⟨⟨m + j.1, by omega⟩⟩
      have hyGe : m ≤ y.toFin.1 := Nat.le_add_right m j.1
      have hySupp : y ∈ Function.support ((splitEquiv m l).symm (β, γ)) := by
        rw [Function.mem_support, splitEquiv_symm_apply_ge β γ hyGe]
        have hsub : m + j.1 - m = j.1 := by omega
        simpa [y, hsub] using hj
      ext i
      let x : HierPoset m (m + l) := ⟨⟨i.1, by omega⟩⟩
      have hxLt : x.toFin.1 < m := i.2
      have hxy : x ≤ y := HierPoset.le_iff.mpr (Or.inr ⟨hxLt, hyGe⟩)
      have hxSupp := hlow hxy hySupp
      rw [Function.mem_support, splitEquiv_symm_apply_lt β γ hxLt] at hxSupp
      exact zmod2_ne_zero_iff_eq_one.mp hxSupp
  · rintro (rfl | rfl)
    · intro y x hxy hy
      rw [HierPoset.le_iff] at hxy
      rcases hxy with rfl | ⟨_, hyV⟩
      · exact hy
      · rw [Function.mem_support, splitEquiv_symm_apply_ge β 0 hyV] at hy
        simp at hy
    · intro y x hxy hy
      rw [HierPoset.le_iff] at hxy
      rcases hxy with rfl | ⟨hxU, _⟩
      · exact hy
      · rw [Function.mem_support, splitEquiv_symm_apply_lt 1 γ hxU]
        simp

/-- Necessary and sufficient condition for the support of `(splitEquiv m l).symm (β, γ)` to be a
nonempty order ideal of `HierPoset m (m + l)`. -/
theorem isOrderIdeal_support_splitEquiv_symm_iff {m l : ℕ}
    (β : Fin m → ZMod 2) (γ : Fin l → ZMod 2) :
    IsOrderIdeal (Function.support ((splitEquiv m l).symm (β, γ))) ↔
      (β ≠ 0 ∧ γ = 0) ∨ (γ ≠ 0 ∧ β = 1) := by
  rw [isOrderIdeal_iff, isLowerSet_support_splitEquiv_symm_iff, Function.support_nonempty_iff,
    ne_eq, LinearEquiv.map_eq_zero_iff, Prod.mk_eq_zero, not_and_or]
  tauto

/-- Vector form of the order-ideal classification in `HierPoset m (m + l)`: if the support of
`(splitEquiv m l).symm (β, γ)` is an order ideal, then either `γ = 0` or `γ ≠ 0 ∧ β = 1`. -/
theorem orderIdeal_hierPoset_vec_cases {m l : ℕ} {β : Fin m → ZMod 2} {γ : Fin l → ZMod 2}
    (hI : IsOrderIdeal (Function.support ((splitEquiv m l).symm (β, γ)))) :
    γ = 0 ∨ (γ ≠ 0 ∧ β = 1) := by
  rcases (isOrderIdeal_support_splitEquiv_symm_iff β γ).mp hI with ⟨_, hγ⟩ | h
  · exact Or.inl hγ
  · exact Or.inr h

end VectorCharacterization

/-! ### 3. Sub-ideal vector descriptions and zero-vector witnesses -/

section SubIdealVectors

private lemma forall_splitEquiv_symm_upper_ne_zero_iff {m l : ℕ}
    (β : Fin m → ZMod 2) (γ : Fin l → ZMod 2) (B : Finset (Fin l)) :
    (∀ j : Fin l, (splitEquiv m l).symm (β, γ) ⟨⟨m + j.1, by omega⟩⟩ ≠ 0 → j ∈ B) ↔
      Function.support γ ⊆ (B : Set (Fin l)) := by
  rw [Set.subset_def]
  refine forall_congr' fun j ↦ ?_
  have hyGe : m ≤ (⟨⟨m + j.1, by omega⟩⟩ : HierPoset m (m + l)).toFin.1 :=
    Nat.le_add_right m j.1
  rw [splitEquiv_symm_apply_ge β γ hyGe, Function.mem_support, Finset.mem_coe]
  have hsub : m + j.1 - m = j.1 := by omega
  simp [hsub]

/-- Explicit description of `lowerSubIdealVecs m l B`: it equals the unpunctured union
`{(1, γ) | Function.support γ ⊆ B} ∪ {(β, 0) | β : Fin m → ZMod 2}` under `splitEquiv m l`. -/
theorem lowerSubIdealVecs_eq (m l : ℕ) (B : Finset (Fin l)) :
    lowerSubIdealVecs m l B =
      {v | ∃ γ : Fin l → ZMod 2,
        v = (splitEquiv m l).symm (1, γ) ∧ Function.support γ ⊆ (B : Set (Fin l))} ∪
      {v | ∃ β : Fin m → ZMod 2, v = (splitEquiv m l).symm (β, 0)} := by
  ext v
  obtain ⟨⟨β, γ⟩, rfl⟩ := (splitEquiv m l).symm.surjective v
  simp only [mem_lowerSubIdealVecs_iff, isLowerSet_support_splitEquiv_symm_iff,
    forall_splitEquiv_symm_upper_ne_zero_iff, mem_union, mem_ofPred_eq,
    (splitEquiv m l).symm.injective.eq_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl | rfl, hsub⟩
    · exact Or.inr ⟨β, rfl, rfl⟩
    · exact Or.inl ⟨γ, ⟨rfl, rfl⟩, hsub⟩
  · rintro (⟨γ', ⟨rfl, rfl⟩, hsub⟩ | ⟨β', ⟨rfl, rfl⟩⟩)
    · exact ⟨Or.inr rfl, hsub⟩
    · exact ⟨Or.inl rfl, by simp⟩

/-- `orderSubIdealVecs m l B` is obtained from `lowerSubIdealVecs m l B` by removing `0`. -/
theorem orderSubIdealVecs_eq_lowerSubIdealVecs_sdiff_zero (m l : ℕ) (B : Finset (Fin l)) :
    orderSubIdealVecs m l B = lowerSubIdealVecs m l B \ {0} := by
  ext v
  simp only [mem_orderSubIdealVecs_iff, isOrderIdeal_iff, Function.support_nonempty_iff,
    mem_sdiff, mem_lowerSubIdealVecs_iff, mem_singleton_iff]
  tauto

/-- Under the nonemptiness condition `IsOrderIdeal`, `orderSubIdealVecs m l B` equals the
punctured union `({(1, γ) | Function.support γ ⊆ B} ∪ {(β, 0) | β : Fin m → ZMod 2}) \ {0}`. -/
theorem orderSubIdealVecs_eq (m l : ℕ) (B : Finset (Fin l)) :
    orderSubIdealVecs m l B =
      ({v | ∃ γ : Fin l → ZMod 2,
          v = (splitEquiv m l).symm (1, γ) ∧ Function.support γ ⊆ (B : Set (Fin l))} ∪
        {v | ∃ β : Fin m → ZMod 2, v = (splitEquiv m l).symm (β, 0)}) \ {0} := by
  rw [orderSubIdealVecs_eq_lowerSubIdealVecs_sdiff_zero, lowerSubIdealVecs_eq]

/-- An order ideal `J` of `HierPoset m (m + l)` belongs to `subIdeals (upperIdeal m l B hB)` if
and only if its characteristic vector belongs to `orderSubIdealVecs m l B`. -/
theorem mem_subIdeals_upperIdeal_iff {m l : ℕ} {B : Finset (Fin l)} (hB : B.Nonempty)
    {J : OrderIdeal (HierPoset m (m + l))} :
    J ∈ subIdeals (upperIdeal m l B hB) ↔
      (supportEquiv (HierPoset m (m + l))).symm (J : Set (HierPoset m (m + l))) ∈
        orderSubIdealVecs m l B := by
  have hsupp : Function.support
      ((supportEquiv (HierPoset m (m + l))).symm (J : Set (HierPoset m (m + l)))) = J := by
    rw [← supportEquiv_apply]
    exact (supportEquiv (HierPoset m (m + l))).right_inv (J : Set (HierPoset m (m + l)))
  rw [mem_subIdeals_iff, ← OrderIdeal.coe_subset_coe, mem_orderSubIdealVecs_iff, hsupp]
  refine ⟨fun hJI ↦ ⟨J.isOrderIdeal, fun j hj ↦ ?_⟩, fun ⟨_, hsub⟩ x hxJ ↦ ?_⟩
  · have hxJ : (⟨⟨m + j.1, by omega⟩⟩ : HierPoset m (m + l)) ∈ J :=
      (mem_supportEquiv_symm (J : Set (HierPoset m (m + l))) _).mp hj
    rcases (mem_upperIdeal_iff hB).mp (hJI hxJ) with hlt | ⟨j', hj'B, heq⟩
    · simp at hlt
    · simp only at heq
      have hjj' : j = j' := Fin.ext (by omega)
      rwa [hjj']
  · rw [SetLike.mem_coe, mem_upperIdeal_iff hB]
    by_cases hlt : x.toFin.1 < m
    · exact Or.inl hlt
    · right
      refine ⟨⟨x.toFin.1 - m, by omega⟩, hsub _ ?_, by simp; omega⟩
      have hxmk : (⟨⟨m + (x.toFin.1 - m), by omega⟩⟩ : HierPoset m (m + l)) = x := by
        ext
        simp only
        omega
      rw [hxmk]
      exact (mem_supportEquiv_symm (J : Set (HierPoset m (m + l))) x).mpr hxJ

/-- The zero vector `0` does not belong to `orderSubIdealVecs m l B` because its support is
empty. -/
theorem zero_not_mem_orderSubIdealVecs (m l : ℕ) (B : Finset (Fin l)) :
    (0 : HierPoset m (m + l) → ZMod 2) ∉ orderSubIdealVecs m l B := by
  simp

/-- The zero vector `0` belongs to `lowerSubIdealVecs m l B` (attained at `β = 0` in
`{(β, 0) | β : Fin m → ZMod 2}`). -/
theorem zero_mem_lowerSubIdealVecs (m l : ℕ) (B : Finset (Fin l)) :
    (0 : HierPoset m (m + l) → ZMod 2) ∈ lowerSubIdealVecs m l B := by
  simp [isLowerSet_empty]

end SubIdealVectors

/-! ### 4. Defining-set complement identities -/

section ComplementIdentities

/-- The defining sets `definingSetD0 m l` and `definingSetD1 m l B` are disjoint. -/
theorem disjoint_definingSetD0_definingSetD1 (m l : ℕ) {t : ℕ} (B : Fin t → Finset (Fin l)) :
    Disjoint (definingSetD0 m l) (definingSetD1 m l B) := by
  rw [Set.disjoint_left]
  intro v hv0 hv1
  exact (mem_definingSetD0_iff.mp hv0).1 (mem_definingSetD1_iff.mp hv1).1

/-- When `0 < t`, the zero vector `0` does not belong to `definingSetD m l B`. -/
theorem zero_not_mem_definingSetD {m l t : ℕ} (ht : 0 < t) (B : Fin t → Finset (Fin l)) :
    (0 : Fin (m + l) → ZMod 2) ∉ definingSetD m l B := by
  rw [mem_definingSetD_iff, mem_definingSetD0_iff, mem_definingSetD1_iff, map_zero]
  rintro (⟨_, h2⟩ | ⟨_, hall⟩)
  · exact h2 rfl
  · exact hall ⟨0, ht⟩ (by simp)

/-- When `0 < t`, the complement in `Fin (m + l) → ZMod 2` of the downward-closed sub-ideal
vectors `⋃ i, lowerSubIdealVecs m l (B i)` equals `definingSetD m l B`. -/
theorem complLowerIdealSet_eq {m l t : ℕ} (ht : 0 < t) (B : Fin t → Finset (Fin l)) :
    {v : Fin (m + l) → ZMod 2 |
        (hierVecEquiv m (m + l)).symm v ∉ ⋃ i : Fin t, lowerSubIdealVecs m l (B i)} =
      definingSetD m l B := by
  ext v
  obtain ⟨⟨β, γ⟩, rfl⟩ := (finSplitEquiv m l).symm.surjective v
  simp only [mem_ofPred_eq, mem_iUnion, mem_lowerSubIdealVecs_iff, not_exists,
    hierVecEquiv_symm_finSplitEquiv_symm, isLowerSet_support_splitEquiv_symm_iff,
    forall_splitEquiv_symm_upper_ne_zero_iff, mem_definingSetD_iff,
    finSplitEquiv_symm_mem_definingSetD0_iff, finSplitEquiv_symm_mem_definingSetD1_iff]
  by_cases hγ : γ = 0
  · subst hγ
    have hsupp0 : ∀ i : Fin t, Function.support (0 : Fin l → ZMod 2) ⊆ (B i : Set (Fin l)) := by
      intro i
      simp
    constructor
    · intro h
      exact False.elim (h ⟨0, ht⟩ ⟨Or.inl rfl, hsupp0 ⟨0, ht⟩⟩)
    · rintro (⟨_, hne⟩ | ⟨_, hforall⟩) (i : Fin t) ⟨_, _⟩
      · exact hne rfl
      · exact hforall i (hsupp0 i)
  · by_cases hβ : β = 1
    · subst hβ
      simp [hγ]
    · simp [hβ, hγ]

/-- When `0 < t` and `∀ i, (B i).Nonempty`, the literal order-ideal complement
`complOrderIdealSet m l B hB` equals `insert 0 (definingSetD m l B)`. -/
theorem complOrderIdealSet_eq {m l t : ℕ} (ht : 0 < t) (B : Fin t → Finset (Fin l))
    (hB : ∀ i : Fin t, (B i).Nonempty) :
    complOrderIdealSet m l B hB = insert 0 (definingSetD m l B) := by
  have hmem : ∀ v : Fin (m + l) → ZMod 2,
      v ∈ complOrderIdealSet m l B hB ↔
        (hierVecEquiv m (m + l)).symm v ∉ ⋃ i : Fin t, orderSubIdealVecs m l (B i) := by
    intro v
    simp only [mem_complOrderIdealSet_iff, mem_iUnion, not_exists]
    constructor
    · intro h i hmem_i
      have hord : IsOrderIdeal (Function.support ((hierVecEquiv m (m + l)).symm v)) :=
        (mem_orderSubIdealVecs_iff.mp hmem_i).1
      let J : OrderIdeal (HierPoset m (m + l)) := hord.toOrderIdeal
      have hvec : (supportEquiv (HierPoset m (m + l))).symm (J : Set (HierPoset m (m + l))) =
          (hierVecEquiv m (m + l)).symm v := by
        simp only [J, IsOrderIdeal.coe_toOrderIdeal, ← supportEquiv_apply, Equiv.symm_apply_apply]
      have hJsub : J ∈ subIdeals (upperIdeal m l (B i) (hB i)) := by
        rw [mem_subIdeals_upperIdeal_iff (hB i), hvec]
        exact hmem_i
      have hJfam : J ∈ familySubIdeals (Set.range fun k ↦ upperIdeal m l (B k) (hB k)) :=
        mem_familySubIdeals_iff.mpr
          ⟨upperIdeal m l (B i) (hB i), ⟨i, rfl⟩, mem_subIdeals_iff.mp hJsub⟩
      apply h J hJfam
      rw [hvec, LinearEquiv.apply_symm_apply]
    · intro h J hJfam hv
      obtain ⟨_, ⟨i, rfl⟩, hJle⟩ := mem_familySubIdeals_iff.mp hJfam
      subst hv
      apply h i
      rw [LinearEquiv.symm_apply_apply, ← mem_subIdeals_upperIdeal_iff (hB i), mem_subIdeals_iff]
      exact hJle
  ext v
  rw [hmem v, Set.mem_insert_iff]
  have hcompl := congrArg (v ∈ ·) (complLowerIdealSet_eq ht B)
  simp only [mem_ofPred_eq, mem_iUnion, mem_orderSubIdealVecs_iff,
    mem_lowerSubIdealVecs_iff, isOrderIdeal_iff, Function.support_nonempty_iff] at hcompl ⊢
  by_cases hv : v = 0
  · subst hv
    simp
  · have hne : ((hierVecEquiv m (m + l)).symm v ≠ 0) = True := eq_true (by simp [hv])
    rw [eq_false hv, false_or, hne, and_true]
    exact hcompl.to_iff

/-- When `0 < t` and `∀ i, (B i).Nonempty`, the literal order-ideal complement
`complOrderIdealSet m l B hB` strictly contains `definingSetD m l B` (since `0` lies in the
former and not in the latter). -/
theorem complOrderIdealSet_ne_definingSetD {m l t : ℕ} (ht : 0 < t)
    (B : Fin t → Finset (Fin l)) (hB : ∀ i : Fin t, (B i).Nonempty) :
    complOrderIdealSet m l B hB ≠ definingSetD m l B := by
  intro heq
  have h0 : (0 : Fin (m + l) → ZMod 2) ∈ complOrderIdealSet m l B hB := by
    rw [complOrderIdealSet_eq ht B hB]
    exact Set.mem_insert 0 (definingSetD m l B)
  rw [heq] at h0
  exact zero_not_mem_definingSetD ht B h0

end ComplementIdentities

end Papers.arxiv_2305_05317
