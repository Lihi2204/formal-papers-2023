module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hasan Arslan, Alnour Altoum, and Hilal Karakus
Arslan, "An Inversion Statistic on the Hyperoctahedral Group", arXiv:2307.05198 (v2),
https://arxiv.org/abs/2307.05198. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.SignedPermutation.RootSystem
public import Papers.arxiv_2307_05198.RadixSystem

/-!
# Inversion Table, Enumeration Rank, and Order-Removal Reconstruction on $B_n$

This module formalizes the positive-root slice decomposition $\Psi_i$, the $i$-inversion statistic
$\mathrm{inv}_i(w)$, the inversion table $I(w)$, the enumeration rank in the $B_n$-type radix
system, and the iterative order-removal reconstruction bijection from Section 3 of Hasan Arslan,
Alnour Altoum, and Hilal Karakus Arslan, *"An Inversion Statistic on the Hyperoctahedral Group"*
(`arXiv:2307.05198v2`).

## Main declarations

- `posRootsSlice`, `mem_posRootsSlice_iff`,
  `card_posRootsSlice`, `pairwiseDisjoint_posRootsSlice`,
  `biUnion_posRootsSlice`: positive-root slice
  $\Psi_i = \{e_{n+1-i}, e_{n+1-i} - e_j, e_{n+1-i} + e_j : j < n + 1 - i\}$ (indexed on
  `Fin n` via `i.rev`), cardinality $2(n - 1 - i) + 1$, and pairwise-disjoint decomposition of
  `SignedPerm.posRoots n`.
- `invAt`, `invAt_eq_card_filter`,
  `invAt_permEmbedHom_mul_signProd`, `invAt_eq_combinatorial`,
  `invAt_of_sign_true`, `invAt_of_sign_false`,
  `invAt_bound_var_counterexample`, `invAt_le`,
  `invSum`, `invSum_eq_rootLength`: $i$-inversion count
  $\mathrm{inv}_i(w) = |w(\Psi_i) \cap \Psi^-|$, combinatorial formulas in terms of semidirect
  normal form and underlying permutation/signs, bound-variable counterexample, sharp bound
  $\mathrm{inv}_i(w) \le 2(n - 1 - i) + 1$, and partition identity
  $\sum_{i=0}^{n-1} \mathrm{inv}_i(w) = L(w)$.
- `invTableBigEndian`, `invTable`, `rank`,
  `examplePerm507185`, `exampleWord507185`, `invAt_longestElem`,
  `invTable_longestElem`, `prod_invTable_longestElem_add_one`,
  `card_eq_prod_invTable_longestElem_add_one`: big-endian and little-endian inversion
  tables, enumeration rank in $\{1, \dots, 2^n n!\}$, worked benchmark in $B_8$ with reduced
  Coxeter word of length $19$, and longest-element inversion table $(2n - 1 : 2n - 3 : \dots : 1)$.
- `initialSignedPool`, `getElem_initialSignedPool`,
  `removeSignedPair`, `reconstructPoolAux`, `reconstructEntry`,
  `fromInvTable`, `signedVal_fromInvTable_last`,
  `signedVal_fromInvTable_last_of_le`, `signedVal_fromInvTable_last_of_gt`,
  `invAt_fromInvTable`, `invTable_fromInvTable`,
  `fromInvTable_invTable`, `fromRank`, `rank_fromRank`,
  `fromRank_rank`, `examplePerm1464993`: iterative order-removal
  reconstruction algorithm on the descending signed-value pool, closed-form top-entry formulas,
  two-sided inversion laws, rank-to-element reconstruction, and worked benchmark at rank $1464993$
  in $B_8$.
- `InversionTableSpace`, `invTableBigEndianOnto`,
  `invTableEquiv`, `invTableBigEndianEquiv`,
  `invTableBigEndianOnto_bijective`, `rankEquiv`: bounded big-endian
  inversion-table space $\mathcal{T}_{2,n}$ and two-sided equivalences with `SignedPerm n` and
  `Fin (2 ^ n * n.factorial)`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.05198v2`, Section 3,
lines 241–462):
- Positive-root slices $\Psi_i$, $i$-inversion count $\mathrm{inv}_i(w)$, inversion table $I(w)$,
  and rank (lines 245–248): `posRootsSlice`, `mem_posRootsSlice_iff`,
  `card_posRootsSlice`, `pairwiseDisjoint_posRootsSlice`,
  `biUnion_posRootsSlice`, `invAt`, `invTableBigEndian`,
  `invTable`, `radixToBigEndian_invTable`,
  `sum_invTable_eq_invSum`, `rank`, `one_le_rank`,
  `rank_le_card`.
- Combinatorial formula for $\mathrm{inv}_i(w)$ and root-length partition (`\label{3}`, lines
  250–266): `invAt_permEmbedHom_mul_signProd`,
  `invAt_eq_combinatorial`, `invAt_of_sign_true`,
  `invAt_of_sign_false`, `invAt_bound_var_counterexample`,
  `invAt_le`, `invSum`, `invSum_eq_rootLength`.
- Worked benchmark in $B_8$ (Example 3.2, lines 267–272): `examplePerm507185`,
  `signedVal_examplePerm507185`, `invTableBigEndian_examplePerm507185`,
  `invSum_examplePerm507185`, `rootLength_examplePerm507185`,
  `rank_examplePerm507185`, `exampleWord507185`,
  `length_exampleWord507185`, `prod_map_simpleGen_exampleWord507185`,
  `rootLength_prod_exampleWord507185`.
- Longest element $w_0$ (Corollary 3.3, lines 275–279):
  `invAt_longestElem`, `invTable_longestElem`,
  `prod_invTable_longestElem_add_one`,
  `card_eq_prod_invTable_longestElem_add_one`.
- Order-removal reconstruction and Example 3.4 (`\label{converse1}`,
  lines 333–451): `initialSignedPool`, `getElem_initialSignedPool`,
  `removeSignedPair`, `reconstructPoolAux`, `reconstructEntry`,
  `fromInvTable`, `signedVal_fromInvTable_last`,
  `signedVal_fromInvTable_last_of_le`, `signedVal_fromInvTable_last_of_gt`,
  `invAt_fromInvTable`, `invTable_fromInvTable`,
  `fromInvTable_invTable`, `fromRank`, `rank_fromRank`,
  `fromRank_rank`, `examplePerm1464993`,
  `radixToBigEndian_radixDigits_1464992`, `fromRank_1464993`,
  `invTableBigEndian_examplePerm1464993`, `rank_examplePerm1464993`.
- Inversion-table bijection onto $\mathcal{T}_{2,n}$ (Proposition 3.5, lines 455–462):
  `InversionTableSpace`, `invTableBigEndianOnto`,
  `invTableEquiv`, `invTableBigEndianEquiv`,
  `invTableBigEndianOnto_bijective`, `rankEquiv`.

## Formalization Notes

In the second sentence of Theorem 3.1 on lines 255–256 of
`main.tex` (`arXiv:2307.05198v2`), after Equation
writes $\{(j, n + 1 - i) : j < n + 1 - i, \beta_j < \beta_{n+1-i}, r_{n+1-i} \ne 0\}$, the prose
specialization for $r_{n+1-i} = 1$ writes $\{(i, j) : i < j, \beta_j < \beta_{n+1-i}\}$, reusing
the outer parameter $i$ in the bound condition $i < j$ in place of $j < n + 1 - i$. For
$w_0 \in B_3$ at $1$-indexed $i = 2$ ($0$-indexed `i = 1`, `i.rev = 1`),
$\mathrm{inv}_2(w_0) = 3$, whereas replacing $j < n + 1 - i$ by $i < j$ yields $1 \ne 3$; see
`invAt_bound_var_counterexample` and `invAt_of_sign_true`.
-/

@[expose] public section

namespace Papers.arxiv_2307_05198

open SignedPerm

/-! ### Positive-root slice decomposition $\Psi_i$, $i$-inversions, and root-length partition -/

noncomputable section RootSlicesAndInvAt

/-- The $i$-th positive-root slice
$\Psi_i = \{e_{n+1-i}, e_{n+1-i} - e_j, e_{n+1-i} + e_j : j < n + 1 - i\}$ in
`EuclideanSpace ℝ (Fin n)`, where `0`-indexed `i : Fin n` corresponds to coordinate `i.rev`
(`(i.rev).val = n - 1 - i.val`). -/
def posRootsSlice (n : ℕ) (i : Fin n) : Finset (EuclideanSpace ℝ (Fin n)) :=
  insert (stdBasis i.rev)
    (((Finset.univ.filter fun j : Fin n ↦ j < i.rev).image fun j ↦
        stdBasis i.rev - stdBasis j) ∪
      ((Finset.univ.filter fun j : Fin n ↦ j < i.rev).image fun j ↦
        stdBasis i.rev + stdBasis j))

lemma posRootsSlice_def (n : ℕ) (i : Fin n) :
    posRootsSlice n i =
      insert (stdBasis i.rev)
        (((Finset.univ.filter fun j : Fin n ↦ j < i.rev).image fun j ↦
            stdBasis i.rev - stdBasis j) ∪
          ((Finset.univ.filter fun j : Fin n ↦ j < i.rev).image fun j ↦
            stdBasis i.rev + stdBasis j)) := rfl

/-- Membership characterization of the $i$-th positive-root slice `posRootsSlice n i`. -/
theorem mem_posRootsSlice_iff {n : ℕ} {i : Fin n} {γ : EuclideanSpace ℝ (Fin n)} :
    γ ∈ posRootsSlice n i ↔
      γ = stdBasis i.rev ∨
      (∃ j : Fin n, j < i.rev ∧ γ = stdBasis i.rev - stdBasis j) ∨
      (∃ j : Fin n, j < i.rev ∧ γ = stdBasis i.rev + stdBasis j) := by
  simp only [posRootsSlice_def, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and, eq_comm]

/-- Every element of `posRootsSlice n i` is a positive root in `posRoots n`. -/
theorem posRootsSlice_subset_posRoots (n : ℕ) (i : Fin n) :
    posRootsSlice n i ⊆ posRoots n := by
  intro γ hγ
  rw [mem_posRoots_iff]
  rcases mem_posRootsSlice_iff.mp hγ with rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · exact Or.inl ⟨i.rev, rfl⟩
  · exact Or.inr (Or.inl ⟨j, i.rev, hj, rfl⟩)
  · exact Or.inr (Or.inr ⟨j, i.rev, hj, rfl⟩)

private lemma topCoord_of_mem_posRootsSlice {n : ℕ} {i : Fin n}
    {γ : EuclideanSpace ℝ (Fin n)} (hγ : γ ∈ posRootsSlice n i) :
    (∀ m : Fin n, i.rev < m → γ m = 0) ∧ γ i.rev = 1 := by
  rcases mem_posRootsSlice_iff.mp hγ with rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · refine ⟨fun m hm ↦ ?_, by simp⟩
    simp [hm.ne']
  · refine ⟨fun m hm ↦ ?_, ?_⟩
    · simp [PiLp.sub_apply, hm.ne', (hj.trans hm).ne']
    · simp [PiLp.sub_apply, hj.ne']
  · refine ⟨fun m hm ↦ ?_, ?_⟩
    · simp [PiLp.add_apply, hm.ne', (hj.trans hm).ne']
    · simp [PiLp.add_apply, hj.ne']

/-- The slices `posRootsSlice n i` are pairwise disjoint across `i : Fin n`. -/
theorem pairwiseDisjoint_posRootsSlice (n : ℕ) :
    ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (posRootsSlice n) := by
  intro i₁ _ i₂ _ hne
  refine Finset.disjoint_left.mpr fun γ h₁ h₂ ↦ hne ?_
  have hne_rev : i₁.rev ≠ i₂.rev := fun h ↦ hne (Fin.rev_injective h)
  rcases lt_or_gt_of_ne hne_rev with hlt | hgt
  · have hzero := (topCoord_of_mem_posRootsSlice h₁).1 i₂.rev hlt
    have hone := (topCoord_of_mem_posRootsSlice h₂).2
    linarith
  · have hzero := (topCoord_of_mem_posRootsSlice h₂).1 i₁.rev hgt
    have hone := (topCoord_of_mem_posRootsSlice h₁).2
    linarith

/-- The disjoint union of `posRootsSlice n i` over all `i : Fin n` equals `posRoots n`. -/
theorem biUnion_posRootsSlice (n : ℕ) :
    Finset.univ.biUnion (posRootsSlice n) = posRoots n := by
  ext γ
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨i, _, hγ⟩
    exact posRootsSlice_subset_posRoots n i hγ
  · intro hγ
    rcases mem_posRoots_iff.mp hγ with ⟨l, rfl⟩ | ⟨j, l, hjl, rfl⟩ | ⟨j, l, hjl, rfl⟩
    · exact ⟨l.rev, Finset.mem_univ _,
        mem_posRootsSlice_iff.mpr (Or.inl (by simp))⟩
    · exact ⟨l.rev, Finset.mem_univ _,
        mem_posRootsSlice_iff.mpr (Or.inr (Or.inl ⟨j, by simpa using hjl, by simp⟩))⟩
    · exact ⟨l.rev, Finset.mem_univ _,
        mem_posRootsSlice_iff.mpr (Or.inr (Or.inr ⟨j, by simpa using hjl, by simp⟩))⟩

private lemma sliceSub_injective {n : ℕ} (i : Fin n) :
    Function.Injective (fun j : Fin n ↦ stdBasis i.rev - stdBasis j) := by
  intro j₁ j₂ h
  by_contra hne
  have h₁ : j₁ ≠ i.rev ∨ j₂ ≠ i.rev := by
    by_cases h1 : j₁ = i.rev
    · exact Or.inr fun h2 ↦ hne (h1.trans h2.symm)
    · exact Or.inl h1
  rcases h₁ with hj1 | hj2
  · have hj := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x j₁) h
    simp [PiLp.sub_apply, hj1, hne] at hj
  · have hj := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x j₂) h
    simp [PiLp.sub_apply, hj2, Ne.symm hne] at hj

private lemma sliceAdd_injective {n : ℕ} (i : Fin n) :
    Function.Injective (fun j : Fin n ↦ stdBasis i.rev + stdBasis j) := by
  intro j₁ j₂ h
  by_contra hne
  have h₁ : j₁ ≠ i.rev ∨ j₂ ≠ i.rev := by
    by_cases h1 : j₁ = i.rev
    · exact Or.inr fun h2 ↦ hne (h1.trans h2.symm)
    · exact Or.inl h1
  rcases h₁ with hj1 | hj2
  · have hj := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x j₁) h
    simp [PiLp.add_apply, hj1, hne] at hj
  · have hj := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x j₂) h
    simp [PiLp.add_apply, hj2, Ne.symm hne] at hj

private lemma disjoint_sliceSub_sliceAdd {n : ℕ} (i : Fin n) :
    Disjoint
      ((Finset.univ.filter fun j : Fin n ↦ j < i.rev).image
        fun j ↦ stdBasis i.rev - stdBasis j)
      ((Finset.univ.filter fun j : Fin n ↦ j < i.rev).image
        fun j ↦ stdBasis i.rev + stdBasis j) := by
  refine Finset.disjoint_left.mpr fun γ h₁ h₂ ↦ ?_
  rcases Finset.mem_image.mp h₁ with ⟨j₁, hj₁, rfl⟩
  rcases Finset.mem_image.mp h₂ with ⟨j₂, _, h⟩
  have hj₁_lt : j₁ < i.rev := (Finset.mem_filter.mp hj₁).2
  have hj := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x j₁) h.symm
  simp only [PiLp.sub_apply, PiLp.add_apply, stdBasis_apply, hj₁_lt.ne, ↓reduceIte, zero_add,
    zero_sub] at hj
  split_ifs at hj <;> linarith

private lemma stdBasis_notMem_sliceSub_union_sliceAdd {n : ℕ} (i : Fin n) :
    stdBasis i.rev ∉
      ((Finset.univ.filter fun j : Fin n ↦ j < i.rev).image
          fun j ↦ stdBasis i.rev - stdBasis j) ∪
        ((Finset.univ.filter fun j : Fin n ↦ j < i.rev).image
          fun j ↦ stdBasis i.rev + stdBasis j) := by
  rw [Finset.mem_union, not_or]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases Finset.mem_image.mp h with ⟨j, hj, heq⟩
    have hj_lt : j < i.rev := (Finset.mem_filter.mp hj).2
    have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x j) heq
    simp [PiLp.sub_apply, hj_lt.ne] at hcoord
  · rcases Finset.mem_image.mp h with ⟨j, hj, heq⟩
    have hj_lt : j < i.rev := (Finset.mem_filter.mp hj).2
    have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x j) heq
    simp [PiLp.add_apply, hj_lt.ne] at hcoord

/-- The $i$-th positive-root slice `posRootsSlice n i` has cardinality `2 * (n - 1 - i.val) + 1`. -/
@[simp]
theorem card_posRootsSlice (n : ℕ) (i : Fin n) :
    (posRootsSlice n i).card = 2 * (n - 1 - i.val) + 1 := by
  have hS_card : (Finset.univ.filter fun j : Fin n ↦ j < i.rev).card = n - 1 - i.val := by
    have heq : (Finset.univ.filter fun j : Fin n ↦ j < i.rev) = Finset.Iio i.rev := by
      ext j; simp
    rw [heq, Fin.card_Iio, Fin.val_rev]
    omega
  rw [posRootsSlice_def,
    Finset.card_insert_of_notMem (stdBasis_notMem_sliceSub_union_sliceAdd i),
    Finset.card_union_of_disjoint (disjoint_sliceSub_sliceAdd i),
    Finset.card_image_of_injective _ (sliceSub_injective i),
    Finset.card_image_of_injective _ (sliceAdd_injective i), hS_card]
  omega

/-- The $i$-inversion count $\mathrm{inv}_i(w) = |w(\Psi_i) \cap \Psi^-|$ of `w : SignedPerm n` at
`i : Fin n`. -/
def invAt {n : ℕ} (w : SignedPerm n) (i : Fin n) : ℕ :=
  ((posRootsSlice n i).image (toEuclideanLin n w) ∩ negRoots n).card

lemma invAt_def {n : ℕ} (w : SignedPerm n) (i : Fin n) :
    invAt w i = ((posRootsSlice n i).image (toEuclideanLin n w) ∩ negRoots n).card := rfl

/-- Filter characterization $\mathrm{inv}_i(w) = |\{\gamma \in \Psi_i : w(\gamma) \in \Psi^-\}|$
of `invAt w i`. -/
theorem invAt_eq_card_filter {n : ℕ} (w : SignedPerm n) (i : Fin n) :
    invAt w i =
      ((posRootsSlice n i).filter fun γ ↦ toEuclideanLin n w γ ∈ negRoots n).card := by
  have heq : (posRootsSlice n i).image (toEuclideanLin n w) ∩ negRoots n =
      ((posRootsSlice n i).filter fun γ ↦ toEuclideanLin n w γ ∈ negRoots n).image
        (toEuclideanLin n w) := by
    ext β
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨γ, hγ, rfl⟩, hn⟩
      exact ⟨γ, ⟨hγ, hn⟩, rfl⟩
    · rintro ⟨γ, ⟨hγ, hn⟩, rfl⟩
      exact ⟨⟨γ, hγ, rfl⟩, hn⟩
  rw [invAt_def, heq, Finset.card_image_of_injective _ (toEuclideanLin n w).injective]

/-- Combinatorial formula for the $i$-inversion count `invAt w i` in terms of the underlying
permutation `w.perm` and sign assignment `w.sign`. -/
theorem invAt_eq_combinatorial {n : ℕ} (w : SignedPerm n) (i : Fin n) :
    invAt w i =
      (if w.sign i.rev then 1 else 0) +
      2 * (Finset.univ.filter fun j : Fin n ↦
        j < i.rev ∧ w.perm j < w.perm i.rev ∧ w.sign i.rev = true).card +
      (Finset.univ.filter fun j : Fin n ↦ j < i.rev ∧ w.perm i.rev < w.perm j).card := by
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j < i.rev
  let fSub : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦ stdBasis i.rev - stdBasis j
  let fAdd : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦ stdBasis i.rev + stdBasis j
  let P : EuclideanSpace ℝ (Fin n) → Prop := fun γ ↦ toEuclideanLin n w γ ∈ negRoots n
  rw [invAt_eq_card_filter, posRootsSlice_def]
  change ((insert (stdBasis i.rev) (S.image fSub ∪ S.image fAdd)).filter P).card = _
  rw [Finset.filter_insert]
  have hnotMem_filt : stdBasis i.rev ∉ (S.image fSub ∪ S.image fAdd).filter P := fun h ↦
    stdBasis_notMem_sliceSub_union_sliceAdd i (Finset.mem_filter.mp h).1
  have hp : P (stdBasis i.rev) ↔ w.sign i.rev = true := by
    rw [show P (stdBasis i.rev) ↔ _ from toEuclideanLin_stdBasis_mem_negRoots_iff w i.rev,
      ← isNegative_iff_signedVal_lt_zero, isNegative_iff]
  have hhead :
      (if P (stdBasis i.rev) then
          insert (stdBasis i.rev) ((S.image fSub ∪ S.image fAdd).filter P)
        else (S.image fSub ∪ S.image fAdd).filter P).card =
      (if w.sign i.rev then 1 else 0) + ((S.image fSub ∪ S.image fAdd).filter P).card := by
    simp only [hp]
    cases w.sign i.rev
    · simp
    · simp [Finset.card_insert_of_notMem hnotMem_filt, add_comm]
  rw [hhead, Finset.filter_union,
    Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (disjoint_sliceSub_sliceAdd i)),
    Finset.filter_image, Finset.filter_image,
    Finset.card_image_of_injective _ (sliceSub_injective i),
    Finset.card_image_of_injective _ (sliceAdd_injective i)]
  let A := Finset.univ.filter fun j : Fin n ↦
    j < i.rev ∧ w.perm j < w.perm i.rev ∧ w.sign i.rev = true
  let B₁ := Finset.univ.filter fun j : Fin n ↦
    j < i.rev ∧ w.perm i.rev < w.perm j ∧ w.sign j = false
  let B₂ := Finset.univ.filter fun j : Fin n ↦
    j < i.rev ∧ w.perm i.rev < w.perm j ∧ w.sign j = true
  have hSub_eq : (S.filter fun j ↦ P (fSub j)) = A ∪ B₁ := by
    ext j
    simp only [S, P, fSub, A, B₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hj : j < i.rev
    · rw [toEuclideanLin_sub_mem_negRoots_iff w hj, signedVal_def, signedVal_def]
      have hne : (w.perm j).val ≠ (w.perm i.rev).val := fun h ↦
        hj.ne (w.perm.injective (Fin.ext h))
      have hlt_iff : w.perm j < w.perm i.rev ↔ (w.perm j).val < (w.perm i.rev).val := Iff.rfl
      have hgt_iff : w.perm i.rev < w.perm j ↔ (w.perm i.rev).val < (w.perm j).val := Iff.rfl
      rw [hlt_iff, hgt_iff]
      cases hs1 : w.sign i.rev <;> cases hs2 : w.sign j <;> simp [hj] <;> omega
    · simp [hj]
  have hAdd_eq : (S.filter fun j ↦ P (fAdd j)) = A ∪ B₂ := by
    ext j
    simp only [S, P, fAdd, A, B₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hj : j < i.rev
    · rw [toEuclideanLin_add_mem_negRoots_iff w hj, signedVal_def, signedVal_def]
      have hne : (w.perm j).val ≠ (w.perm i.rev).val := fun h ↦
        hj.ne (w.perm.injective (Fin.ext h))
      have hlt_iff : w.perm j < w.perm i.rev ↔ (w.perm j).val < (w.perm i.rev).val := Iff.rfl
      have hgt_iff : w.perm i.rev < w.perm j ↔ (w.perm i.rev).val < (w.perm j).val := Iff.rfl
      rw [hlt_iff, hgt_iff]
      cases hs1 : w.sign i.rev <;> cases hs2 : w.sign j <;> simp [hj] <;> omega
    · simp [hj]
  have hdisj_AB₁ : Disjoint A B₁ :=
    Finset.disjoint_left.mpr fun j ha hb ↦
      lt_asymm (Finset.mem_filter.mp ha).2.2.1 (Finset.mem_filter.mp hb).2.2.1
  have hdisj_AB₂ : Disjoint A B₂ :=
    Finset.disjoint_left.mpr fun j ha hb ↦
      lt_asymm (Finset.mem_filter.mp ha).2.2.1 (Finset.mem_filter.mp hb).2.2.1
  have hdisj_B₁B₂ : Disjoint B₁ B₂ :=
    Finset.disjoint_left.mpr fun j hb1 hb2 ↦ by
      have h1 := (Finset.mem_filter.mp hb1).2.2.2
      have h2 := (Finset.mem_filter.mp hb2).2.2.2
      rw [h1] at h2
      exact Bool.false_ne_true h2
  have hB_union : B₁ ∪ B₂ =
      Finset.univ.filter fun j : Fin n ↦ j < i.rev ∧ w.perm i.rev < w.perm j := by
    ext j
    simp only [B₁, B₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases w.sign j <;> simp
  change (if w.sign i.rev then 1 else 0) +
      ((S.filter fun j ↦ P (fSub j)).card + (S.filter fun j ↦ P (fAdd j)).card) =
    (if w.sign i.rev then 1 else 0) + 2 * A.card +
      (Finset.univ.filter fun j : Fin n ↦ j < i.rev ∧ w.perm i.rev < w.perm j).card
  rw [hSub_eq, hAdd_eq, Finset.card_union_of_disjoint hdisj_AB₁,
    Finset.card_union_of_disjoint hdisj_AB₂, ← hB_union,
    Finset.card_union_of_disjoint hdisj_B₁B₂]
  omega

/-- Specialization of `invAt_eq_combinatorial` when coordinate `i.rev` carries a negative sign
(`w.sign i.rev = true`). -/
theorem invAt_of_sign_true {n : ℕ} {w : SignedPerm n} {i : Fin n} (hs : w.sign i.rev = true) :
    invAt w i =
      1 + 2 * (Finset.univ.filter fun j : Fin n ↦ j < i.rev ∧ w.perm j < w.perm i.rev).card +
      (Finset.univ.filter fun j : Fin n ↦ j < i.rev ∧ w.perm i.rev < w.perm j).card := by
  rw [invAt_eq_combinatorial, hs]
  simp only [↓reduceIte, and_true]

/-- Specialization of `invAt_eq_combinatorial` when coordinate `i.rev` carries a positive sign
(`w.sign i.rev = false`). -/
theorem invAt_of_sign_false {n : ℕ} {w : SignedPerm n} {i : Fin n} (hs : w.sign i.rev = false) :
    invAt w i =
      (Finset.univ.filter fun j : Fin n ↦ j < i.rev ∧ w.perm i.rev < w.perm j).card := by
  rw [invAt_eq_combinatorial, hs]
  simp

/-- Formula for the $i$-inversion count of a semidirect product `permEmbedHom n β * signProd r` with
binary exponents `r k ∈ {0, 1}`. -/
theorem invAt_permEmbedHom_mul_signProd {n : ℕ} (β : Equiv.Perm (Fin n)) {r : Fin n → ℕ}
    (hr : ∀ k, r k = 0 ∨ r k = 1) (i : Fin n) :
    invAt (permEmbedHom n β * signProd r) i =
      r i.rev +
      2 * (Finset.univ.filter fun j : Fin n ↦ j < i.rev ∧ β j < β i.rev ∧ r i.rev ≠ 0).card +
      (Finset.univ.filter fun j : Fin n ↦ j < i.rev ∧ β i.rev < β j).card := by
  rw [invAt_eq_combinatorial]
  have hperm : (permEmbedHom n β * signProd r).perm = β := by simp
  have hsign : (permEmbedHom n β * signProd r).sign i.rev = decide (r i.rev = 1) := by
    rw [mul_sign, permEmbedHom_sign, Bool.false_xor, signProd_sign_of_zero_or_one hr]
  rw [hperm, hsign]
  rcases hr i.rev with hr0 | hr1
  · simp [hr0]
  · simp [hr1]

/-- Counterexample on `longestElem 3` at `i = 1` (`i.rev = 1`) showing that replacing the bound
condition `j < i.rev` by `i < j` in the middle term of `invAt_of_sign_true` yields `1` rather
than `invAt (longestElem 3) 1 = 3`. -/
theorem invAt_bound_var_counterexample :
    let w := longestElem 3
    let i : Fin 3 := 1
    w.sign i.rev = true ∧
      invAt w i = 3 ∧
      1 + 2 * (Finset.univ.filter fun j : Fin 3 ↦ i < j ∧ w.perm j < w.perm i.rev).card +
        (Finset.univ.filter fun j : Fin 3 ↦ j < i.rev ∧ w.perm i.rev < w.perm j).card = 1 ∧
      invAt w i ≠
        1 + 2 * (Finset.univ.filter fun j : Fin 3 ↦ i < j ∧ w.perm j < w.perm i.rev).card +
          (Finset.univ.filter fun j : Fin 3 ↦ j < i.rev ∧ w.perm i.rev < w.perm j).card := by
  dsimp only
  have hinv : invAt (longestElem 3) 1 = 3 := by
    rw [invAt_eq_combinatorial]
    decide
  refine ⟨rfl, hinv, by decide, ?_⟩
  rw [hinv]
  decide

/-- Sharp upper bound $\mathrm{inv}_i(w) \le 2(n - 1 - i) + 1$ for every `w : SignedPerm n` and
`i : Fin n`. -/
theorem invAt_le {n : ℕ} (w : SignedPerm n) (i : Fin n) :
    invAt w i ≤ 2 * (n - 1 - i.val) + 1 := by
  rw [invAt_eq_card_filter, ← card_posRootsSlice n i]
  exact Finset.card_filter_le _ _

/-- Total slice-inversion statistic $\mathrm{inv}(w) = \sum_{i=0}^{n-1} \mathrm{inv}_i(w)$ on
`SignedPerm n`. -/
def invSum {n : ℕ} (w : SignedPerm n) : ℕ :=
  ∑ i : Fin n, invAt w i

lemma invSum_def {n : ℕ} (w : SignedPerm n) :
    invSum w = ∑ i : Fin n, invAt w i := rfl

/-- The sum of the $i$-inversion counts equals the Coxeter root-inversion length:
$\mathrm{inv}(w) = L(w)$. -/
theorem invSum_eq_rootLength {n : ℕ} (w : SignedPerm n) :
    invSum w = rootLength w := by
  rw [invSum_def, rootLength_eq_card_filter, ← biUnion_posRootsSlice n, Finset.filter_biUnion]
  have hdisj :
      ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
        (fun i ↦ (posRootsSlice n i).filter fun γ ↦ toEuclideanLin n w γ ∈ negRoots n) :=
    fun i₁ hi₁ i₂ hi₂ hne ↦
      Finset.disjoint_filter_filter (pairwiseDisjoint_posRootsSlice n hi₁ hi₂ hne)
  rw [Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun i _ ↦ invAt_eq_card_filter w i

end RootSlicesAndInvAt

/-! ### Inversion table $I(w)$, enumeration rank, worked benchmark, and longest element -/

section InversionTableAndRank

private def invAtCombinatorial {n : ℕ} (w : SignedPerm n) (i : Fin n) : ℕ :=
  (if w.sign i.rev then 1 else 0) +
    2 * (Finset.univ.filter fun j : Fin n ↦
      j < i.rev ∧ w.perm j < w.perm i.rev ∧ w.sign i.rev = true).card +
    (Finset.univ.filter fun j : Fin n ↦ j < i.rev ∧ w.perm i.rev < w.perm j).card

private lemma invAt_eq_invAtCombinatorial {n : ℕ} (w : SignedPerm n) (i : Fin n) :
    invAt w i = invAtCombinatorial w i :=
  invAt_eq_combinatorial w i

/-- Big-endian inversion table $I(w) = (\mathrm{inv}_1(w) : \dots : \mathrm{inv}_n(w))$ of
`w : SignedPerm n`, represented as a function `Fin n → ℕ` (`0`-indexed `i ↦ invAt w i`). -/
noncomputable def invTableBigEndian {n : ℕ} (w : SignedPerm n) : Fin n → ℕ :=
  fun i ↦ invAt w i

lemma invTableBigEndian_def {n : ℕ} (w : SignedPerm n) :
    invTableBigEndian w = fun i ↦ invAt w i := rfl

@[simp, grind =]
lemma invTableBigEndian_apply {n : ℕ} (w : SignedPerm n) (i : Fin n) :
    invTableBigEndian w i = invAt w i := rfl

/-- Little-endian $B_n$-type inversion table of `w : SignedPerm n`, assigning to each `k : Fin n`
its bounded radix digit $d_k = \mathrm{inv}_{n-k}(w) \in \{0, \dots, 2k + 1\}$ (`invAt w k.rev`). -/
noncomputable def invTable {n : ℕ} (w : SignedPerm n) : (k : Fin n) → Fin (2 * k.val + 2) :=
  fun k ↦ ⟨invAt w k.rev, by
    have hle := invAt_le w k.rev
    have hrev := Fin.val_rev k
    omega⟩

lemma invTable_def {n : ℕ} (w : SignedPerm n) :
    invTable w =
      fun k ↦ ⟨invAt w k.rev, by
        have hle := invAt_le w k.rev
        have hrev := Fin.val_rev k
        omega⟩ := rfl

@[simp, grind =]
lemma val_invTable {n : ℕ} (w : SignedPerm n) (k : Fin n) :
    (invTable w k).val = invAt w k.rev := rfl

/-- Reading `invTable w` in big-endian order recovers `invTableBigEndian w`. -/
@[simp]
theorem radixToBigEndian_invTable {n : ℕ} (w : SignedPerm n) :
    radixToBigEndian (invTable w) = invTableBigEndian w := by
  ext i
  simp [Fin.rev_rev]

/-- Summing the digits of `invTable w` recovers `invSum w`. -/
theorem sum_invTable_eq_invSum {n : ℕ} (w : SignedPerm n) :
    (∑ k : Fin n, (invTable w k).val) = invSum w := by
  rw [invSum_def]
  simp only [val_invTable]
  exact Equiv.sum_comp Fin.revPerm (fun i : Fin n ↦ invAt w i)

/-- Enumeration rank $\mathrm{rank}(w) = \sum_{k=0}^{n-1} d_k B_k + 1 \in \{1, \dots, 2^n n!\}$
of `w : SignedPerm n` in the $B_n$-type number system. -/
noncomputable def rank {n : ℕ} (w : SignedPerm n) : ℕ :=
  radixEval (invTable w) + 1

lemma rank_def {n : ℕ} (w : SignedPerm n) :
    rank w = radixEval (invTable w) + 1 := rfl

/-- Every signed permutation has rank at least `1`. -/
theorem one_le_rank {n : ℕ} (w : SignedPerm n) : 1 ≤ rank w :=
  Nat.le_add_left 1 (radixEval (invTable w))

/-- Every signed permutation in `SignedPerm n` has rank at most `2 ^ n * n!`. -/
theorem rank_le_card {n : ℕ} (w : SignedPerm n) : rank w ≤ 2 ^ n * n.factorial :=
  Nat.succ_le_of_lt (radixEval_lt (invTable w))

/-- The benchmark signed permutation $w = [2, 4, 1, -3, 6, 7, -5, 8] \in B_8$ of rank `507185`. -/
def examplePerm507185 : SignedPerm 8 where
  perm :=
    { toFun := ![1, 3, 0, 2, 5, 6, 4, 7]
      invFun := ![2, 0, 3, 1, 6, 4, 5, 7]
      left_inv := fun k ↦ by fin_cases k <;> decide
      right_inv := fun k ↦ by fin_cases k <;> decide }
  sign := ![false, false, false, true, false, false, true, false]

/-- Signed integer values of `examplePerm507185`: `![2, 4, 1, -3, 6, 7, -5, 8]`. -/
theorem signedVal_examplePerm507185 :
    examplePerm507185.signedVal = ![2, 4, 1, -3, 6, 7, -5, 8] := by
  ext k
  fin_cases k <;> decide

/-- The big-endian inversion table of `examplePerm507185` is `(0 : 11 : 0 : 0 : 6 : 2 : 0 : 0)`. -/
theorem invTableBigEndian_examplePerm507185 :
    invTableBigEndian examplePerm507185 = ![0, 11, 0, 0, 6, 2, 0, 0] := by
  ext i
  rw [invTableBigEndian_apply, invAt_eq_invAtCombinatorial]
  fin_cases i <;> decide

/-- The total slice-inversion count `invSum examplePerm507185` equals `19`. -/
theorem invSum_examplePerm507185 : invSum examplePerm507185 = 19 := by
  rw [invSum_def]
  have h : (fun i : Fin 8 ↦ invAt examplePerm507185 i) = ![0, 11, 0, 0, 6, 2, 0, 0] :=
    invTableBigEndian_examplePerm507185
  rw [h]
  decide

/-- The root-inversion length `rootLength examplePerm507185` equals `19`. -/
theorem rootLength_examplePerm507185 : rootLength examplePerm507185 = 19 := by
  rw [← invSum_eq_rootLength, invSum_examplePerm507185]

private theorem example_507185_bigEndian_bounds :
    ∀ j : Fin 8, (![0, 11, 0, 0, 6, 2, 0, 0] : Fin 8 → ℕ) j < 2 * (8 - 1 - j.val) + 2 := by
  intro j; fin_cases j <;> decide

/-- The $B_8$-type enumeration rank of `examplePerm507185` is `507185`. -/
theorem rank_examplePerm507185 : rank examplePerm507185 = 507185 := by
  have htable : invTable examplePerm507185 =
      radixFromBigEndian ![0, 11, 0, 0, 6, 2, 0, 0] example_507185_bigEndian_bounds := by
    have hbe := invTableBigEndian_examplePerm507185
    rw [← radixToBigEndian_invTable] at hbe
    calc
      invTable examplePerm507185 =
          radixFromBigEndian (radixToBigEndian (invTable examplePerm507185))
            (radixToBigEndian_lt _) := (radixFromBigEndian_radixToBigEndian _).symm
      _ = radixFromBigEndian ![0, 11, 0, 0, 6, 2, 0, 0] example_507185_bigEndian_bounds := by
          ext k
          rw [val_radixFromBigEndian, val_radixFromBigEndian, hbe]
  rw [rank_def, htable]
  decide

/-- Canonical simple-generator word
$s_1 s_2 s_3 s_1 t_1 s_1 s_2 s_3 s_4 s_3 s_2 s_1 t_1 s_1 s_2 s_3 s_4 s_5 s_6$ in
$S = \{t_1, s_1, \dots, s_7\}$ representing `examplePerm507185` as a reduced word of length
`19`. -/
def exampleWord507185 : List (Fin 8) :=
  [1, 2, 3, 1, 0, 1, 2, 3, 4, 3, 2, 1, 0, 1, 2, 3, 4, 5, 6]

/-- `exampleWord507185` has length `19`. -/
theorem length_exampleWord507185 : exampleWord507185.length = 19 := rfl

/-- Multiplying the simple generators indexed by `exampleWord507185` produces
`examplePerm507185`. -/
theorem prod_map_simpleGen_exampleWord507185 :
    (exampleWord507185.map simpleGen).prod = examplePerm507185 := by
  decide

/-- `exampleWord507185` is a reduced expression: the root-inversion length of its product equals
its word length `19`. -/
theorem rootLength_prod_exampleWord507185 :
    rootLength ((exampleWord507185.map simpleGen).prod) = exampleWord507185.length := by
  rw [prod_map_simpleGen_exampleWord507185, rootLength_examplePerm507185,
    length_exampleWord507185]

/-- For the central longest element $w_0 \in B_n$, every slice $\Psi_i$ is sent entirely into
$\Psi^-$, giving $\mathrm{inv}_i(w_0) = 2(n - 1 - i) + 1$. -/
@[simp]
theorem invAt_longestElem (n : ℕ) (i : Fin n) :
    invAt (longestElem n) i = 2 * (n - 1 - i.val) + 1 := by
  have hfilt :
      ((posRootsSlice n i).filter fun γ ↦
        toEuclideanLin n (longestElem n) γ ∈ negRoots n) = posRootsSlice n i :=
    Finset.filter_true_of_mem fun γ hγ ↦ by
      simpa using posRootsSlice_subset_posRoots n i hγ
  rw [invAt_eq_card_filter, hfilt, card_posRootsSlice]

/-- Little-endian radix digits of the longest element $w_0 \in B_n$:
$d_k = 2k + 1$ for every `k : Fin n`. -/
theorem invTable_longestElem (n : ℕ) (k : Fin n) :
    (invTable (longestElem n) k).val = 2 * k.val + 1 := by
  rw [val_invTable, invAt_longestElem, Fin.val_rev]
  omega

/-- Product of incremented inversion-table entries $\prod_{k=0}^{n-1} (d_k + 1)$ of
`longestElem n` equals $2^n n!$. -/
theorem prod_invTable_longestElem_add_one (n : ℕ) :
    (∏ k : Fin n, ((invTable (longestElem n) k).val + 1)) = 2 ^ n * n.factorial := by
  simp_rw [invTable_longestElem]
  have hprod :
      (∏ k : Fin n, (2 * k.val + 1 + 1)) = ∏ i ∈ Finset.range n, (2 * i + 2) :=
    Fin.prod_univ_eq_prod_range (fun i ↦ 2 * i + 2) n
  rw [hprod, prod_digitBound_eq_radixBase, radixBase_def]

/-- The order of the hyperoctahedral group `SignedPerm n` equals the product
$\prod_{k=0}^{n-1} (d_k + 1)$ over the inversion table of `longestElem n`. -/
theorem card_eq_prod_invTable_longestElem_add_one (n : ℕ) :
    Fintype.card (SignedPerm n) =
      ∏ k : Fin n, ((invTable (longestElem n) k).val + 1) := by
  rw [prod_invTable_longestElem_add_one, card_eq]

end InversionTableAndRank

/-! ### Iterative order-removal reconstruction, worked benchmark, and bijections -/

section ReconstructionAndBijections

/-- Initial descending pool $n > \dots > 1 > -1 > \dots > -n$ of length `2 * n` of all signed
integer values in `{±1, ..., ±n}` for the iterative reconstruction algorithm. -/
def initialSignedPool (n : ℕ) : List ℤ :=
  ((List.range n).reverse.map fun k : ℕ ↦ ((k : ℤ) + 1)) ++
    ((List.range n).map fun k : ℕ ↦ -((k : ℤ) + 1))

lemma initialSignedPool_def (n : ℕ) :
    initialSignedPool n =
      ((List.range n).reverse.map fun k : ℕ ↦ ((k : ℤ) + 1)) ++
        ((List.range n).map fun k : ℕ ↦ -((k : ℤ) + 1)) := rfl

/-- `initialSignedPool n` has length `2 * n`. -/
@[simp]
theorem length_initialSignedPool (n : ℕ) : (initialSignedPool n).length = 2 * n := by
  simp [initialSignedPool_def]
  omega

/-- Closed-form indexing of the initial descending pool `initialSignedPool n` ($n > \dots > 1 >
-1 > \dots > -n$): indices `k < n` select `(n : ℤ) - (k : ℤ)`, and indices `n ≤ k < 2 * n` select
`(n : ℤ) - 1 - (k : ℤ)`. -/
theorem getElem_initialSignedPool {n k : ℕ} (hk : k < (initialSignedPool n).length) :
    (initialSignedPool n)[k] = if k < n then (n : ℤ) - (k : ℤ) else (n : ℤ) - 1 - (k : ℤ) := by
  have hk2 : k < 2 * n := by simpa only [length_initialSignedPool] using hk
  simp only [initialSignedPool_def]
  by_cases hkn : k < n
  · have hleft : k < (((List.range n).reverse.map fun j : ℕ ↦ ((j : ℤ) + 1))).length := by
      simpa using hkn
    simp only [hkn, ↓reduceIte]
    rw [List.getElem_append_left hleft, List.getElem_map, List.getElem_reverse]
    simp only [List.length_range, List.getElem_range]
    omega
  · have hge : (((List.range n).reverse.map fun j : ℕ ↦ ((j : ℤ) + 1))).length ≤ k := by
      simp only [List.length_map, List.length_reverse, List.length_range]
      omega
    simp only [hkn, ↓reduceIte]
    rw [List.getElem_append_right hge, List.getElem_map]
    simp only [List.length_map, List.length_reverse, List.length_range, List.getElem_range]
    omega

/-- Removing both `+(a : ℤ)` and `-(a : ℤ)` (`a = v.natAbs`) from a signed-value pool while
preserving the relative order of all remaining entries. -/
def removeSignedPair (pool : List ℤ) (a : ℕ) : List ℤ :=
  pool.filter fun x ↦ x.natAbs != a

lemma removeSignedPair_def (pool : List ℤ) (a : ℕ) :
    removeSignedPair pool a = pool.filter fun x ↦ x.natAbs != a := rfl

/-- Ordered list of remaining signed integer values after `r` top-down order-removal steps
(`0 ≤ r ≤ n`), starting from `initialSignedPool n` at `r = 0` and removing the pair `±|w_{n-1-r}|`
at step `r + 1`. -/
def reconstructPoolAux {n : ℕ} (d : (k : Fin n) → Fin (2 * k.val + 2)) : ℕ → List ℤ
  | 0 => initialSignedPool n
  | r + 1 =>
    let prev := reconstructPoolAux d r
    if h : r < n then
      let m : Fin n := ⟨n - 1 - r, by omega⟩
      let v := prev.getD (d m).val 0
      removeSignedPair prev v.natAbs
    else
      prev

@[simp]
lemma reconstructPoolAux_zero {n : ℕ} (d : (k : Fin n) → Fin (2 * k.val + 2)) :
    reconstructPoolAux d 0 = initialSignedPool n := rfl

lemma reconstructPoolAux_succ_of_lt {n : ℕ} (d : (k : Fin n) → Fin (2 * k.val + 2))
    {r : ℕ} (hr : r < n) :
    reconstructPoolAux d (r + 1) =
      let prev := reconstructPoolAux d r
      removeSignedPair prev (prev.getD (d ⟨n - 1 - r, by omega⟩).val 0).natAbs := by
  simp [reconstructPoolAux, hr]

/-- Signed integer value $w_m$ selected at step `m : Fin n` as the `(d m).val`-th entry of the
current pool `reconstructPoolAux d (n - 1 - m.val)` of length `2 * (m.val + 1)`. -/
def reconstructEntry {n : ℕ} (d : (k : Fin n) → Fin (2 * k.val + 2)) (m : Fin n) : ℤ :=
  (reconstructPoolAux d (n - 1 - m.val)).getD (d m).val 0

lemma reconstructEntry_def {n : ℕ} (d : (k : Fin n) → Fin (2 * k.val + 2)) (m : Fin n) :
    reconstructEntry d m = (reconstructPoolAux d (n - 1 - m.val)).getD (d m).val 0 := rfl

private lemma getD_eq_getElem_of_lt {α : Type*} (L : List α) {i : ℕ} (d : α) (hi : i < L.length) :
    L.getD i d = L[i] := by
  induction L generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons a tl ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (Nat.lt_of_succ_lt_succ hi)

private def orderedSignedPool {n : ℕ} (S : Finset (Fin n)) : List ℤ :=
  (((List.finRange n).reverse.filter (· ∈ S)).map fun u ↦ ((u.val : ℤ) + 1)) ++
    (((List.finRange n).filter (· ∈ S)).map fun u ↦ -((u.val : ℤ) + 1))

private lemma orderedSignedPool_univ (n : ℕ) :
    orderedSignedPool (Finset.univ : Finset (Fin n)) = initialSignedPool n := by
  have hf_rev :
      (List.finRange n).reverse.filter (· ∈ (Finset.univ : Finset (Fin n))) =
        (List.finRange n).reverse := by
    simp
  have hf_id :
      (List.finRange n).filter (· ∈ (Finset.univ : Finset (Fin n))) = List.finRange n := by
    simp
  have hmap_pos :
      ((List.finRange n).map fun u : Fin n ↦ ((u.val : ℤ) + 1)) =
        (List.range n).map fun k : ℕ ↦ ((k : ℤ) + 1) :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  have hmap_neg :
      ((List.finRange n).map fun u : Fin n ↦ -((u.val : ℤ) + 1)) =
        (List.range n).map fun k : ℕ ↦ -((k : ℤ) + 1) :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  rw [orderedSignedPool, hf_rev, hf_id, List.map_reverse, hmap_pos, ← List.map_reverse,
    hmap_neg, initialSignedPool_def]

private lemma length_filter_mem_finRange {n : ℕ} (S : Finset (Fin n)) :
    ((List.finRange n).filter (· ∈ S)).length = S.card := by
  have htoFinset : ((List.finRange n).filter (· ∈ S)).toFinset = S := by
    ext u
    simp
  rw [← List.dedup_eq_self.mpr ((List.nodup_finRange n).filter (· ∈ S)),
    ← List.card_toFinset, htoFinset]

private lemma length_orderedSignedPool {n : ℕ} (S : Finset (Fin n)) :
    (orderedSignedPool S).length = 2 * S.card := by
  simp only [orderedSignedPool, List.length_append, List.length_map, List.filter_reverse,
    List.length_reverse, length_filter_mem_finRange]
  omega

private lemma mem_orderedSignedPool_iff {n : ℕ} {S : Finset (Fin n)} {v : ℤ} :
    v ∈ orderedSignedPool S ↔
      ∃ u ∈ S, v = ((u.val : ℤ) + 1) ∨ v = -((u.val : ℤ) + 1) := by
  simp only [orderedSignedPool, List.mem_append, List.mem_map, List.mem_filter,
    List.mem_reverse, List.mem_finRange, true_and, decide_eq_true_eq]
  exact ⟨fun h ↦ h.elim (fun ⟨u, hu, h⟩ ↦ ⟨u, hu, Or.inl h.symm⟩)
      (fun ⟨u, hu, h⟩ ↦ ⟨u, hu, Or.inr h.symm⟩),
    fun ⟨u, hu, h⟩ ↦ h.elim (fun h ↦ Or.inl ⟨u, hu, h.symm⟩) (fun h ↦ Or.inr ⟨u, hu, h.symm⟩)⟩

private lemma removeSignedPair_orderedSignedPool {n : ℕ} (S : Finset (Fin n)) (u : Fin n) :
    removeSignedPair (orderedSignedPool S) (u.val + 1) = orderedSignedPool (S.erase u) := by
  simp only [removeSignedPair_def, orderedSignedPool, List.filter_append, List.filter_map,
    List.filter_filter]
  congr 1
  · congr 1
    refine List.filter_congr fun x _ ↦ ?_
    have habs : ((x.val : ℤ) + 1).natAbs = x.val + 1 := by omega
    simp only [Function.comp_apply, habs, Finset.mem_erase]
    by_cases hxu : x = u
    · subst hxu; simp
    · have hval : x.val ≠ u.val := fun h ↦ hxu (Fin.ext h)
      by_cases hxS : x ∈ S <;> simp [hxu, hval, hxS]
  · congr 1
    refine List.filter_congr fun x _ ↦ ?_
    have habs : (-((x.val : ℤ) + 1)).natAbs = x.val + 1 := by
      rw [Int.natAbs_neg]; omega
    simp only [Function.comp_apply, habs, Finset.mem_erase]
    by_cases hxu : x = u
    · subst hxu; simp
    · have hval : x.val ≠ u.val := fun h ↦ hxu (Fin.ext h)
      by_cases hxS : x ∈ S <;> simp [hxu, hval, hxS]

private lemma pairwise_gt_orderedSignedPool {n : ℕ} (S : Finset (Fin n)) :
    (orderedSignedPool S).Pairwise (· > ·) := by
  have hlt_finRange : (List.finRange n).Pairwise (· < ·) :=
    List.pairwise_iff_getElem.mpr fun i j _ _ hij ↦ by simpa [Fin.lt_def] using hij
  have hp1 :
      ((((List.finRange n).reverse.filter (· ∈ S)).map fun u ↦ ((u.val : ℤ) + 1))).Pairwise
        (· > ·) :=
    List.Pairwise.map _ (fun a b (hab : b < a) ↦ by
      have : b.val < a.val := hab; omega) ((List.pairwise_reverse.mpr hlt_finRange).filter _)
  have hp2 :
      ((((List.finRange n).filter (· ∈ S)).map fun u ↦ -((u.val : ℤ) + 1))).Pairwise
        (· > ·) :=
    List.Pairwise.map _ (fun a b (hab : a < b) ↦ by
      have : a.val < b.val := hab; omega) (hlt_finRange.filter _)
  exact List.pairwise_append.mpr ⟨hp1, hp2, fun x hx y hy ↦ by
    rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
    rcases List.mem_map.mp hy with ⟨b, _, rfl⟩
    omega⟩

private lemma count_gt_orderedSignedPool {n : ℕ} {S : Finset (Fin n)} {u : Fin n} (hu : u ∈ S)
    (neg : Bool) :
    ((orderedSignedPool S).filter fun y ↦
        (if neg then -((u.val : ℤ) + 1) else ((u.val : ℤ) + 1)) < y).length =
      (if neg then 1 else 0) +
        2 * (S.filter fun x ↦ x < u ∧ neg = true).card +
        (S.filter fun x ↦ u < x).card := by
  let v : ℤ := if neg then -((u.val : ℤ) + 1) else ((u.val : ℤ) + 1)
  have hsplit :
      ((orderedSignedPool S).filter fun y ↦ v < y).length =
        (((List.finRange n).filter (· ∈ S)).filter fun x ↦ v < ((x.val : ℤ) + 1)).length +
          (((List.finRange n).filter (· ∈ S)).filter fun x ↦ v < -((x.val : ℤ) + 1)).length := by
    rw [orderedSignedPool, List.filter_append, List.length_append, List.filter_map,
      List.length_map, List.filter_reverse, List.filter_reverse, List.length_reverse,
      List.filter_map, List.length_map]
    rfl
  rw [hsplit, List.filter_filter, List.filter_filter]
  cases neg
  · dsimp [v]
    have hf1 :
        ((List.finRange n).filter fun x ↦
            decide ((u.val : ℤ) + 1 < (x.val : ℤ) + 1) && decide (x ∈ S)) =
          (List.finRange n).filter (· ∈ S.filter fun x ↦ u < x) := by
      refine List.filter_congr fun x _ ↦ ?_
      simp only [Finset.mem_filter, Fin.lt_def]
      by_cases hxS : x ∈ S <;> by_cases hux : u.val < x.val <;> simp [hxS, hux]
    have hf2 :
        ((List.finRange n).filter fun x ↦
            decide ((u.val : ℤ) + 1 < -((x.val : ℤ) + 1)) && decide (x ∈ S)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x _
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
      intro hlt
      omega
    have hf3 : (S.filter fun x ↦ x < u ∧ false = true) = ∅ := by simp
    rw [hf1, length_filter_mem_finRange, hf2, hf3]
    simp
  · dsimp [v]
    have hf1 :
        ((List.finRange n).filter fun x ↦
            decide (-((u.val : ℤ) + 1) < (x.val : ℤ) + 1) && decide (x ∈ S)) =
          (List.finRange n).filter (· ∈ S) := by
      refine List.filter_congr fun x _ ↦ ?_
      have hlt : decide (-((u.val : ℤ) + 1) < (x.val : ℤ) + 1) = true :=
        decide_eq_true (by omega)
      rw [hlt, Bool.true_and]
    have hf2 :
        ((List.finRange n).filter fun x ↦
            decide (-((u.val : ℤ) + 1) < -((x.val : ℤ) + 1)) && decide (x ∈ S)) =
          (List.finRange n).filter (· ∈ S.filter fun x ↦ x < u) := by
      refine List.filter_congr fun x _ ↦ ?_
      have heq : decide (-((u.val : ℤ) + 1) < -((x.val : ℤ) + 1)) = decide (x.val < u.val) := by
        by_cases hxu : x.val < u.val
        · rw [decide_eq_true (by omega), decide_eq_true hxu]
        · rw [decide_eq_false (by omega), decide_eq_false hxu]
      rw [heq]
      simp only [Finset.mem_filter, Fin.lt_def]
      by_cases hxS : x ∈ S <;> by_cases hxu : x.val < u.val <;> simp [hxS, hxu]
    rw [hf1, length_filter_mem_finRange, hf2, length_filter_mem_finRange]
    have hcardS :
        S.card = 1 + (S.filter fun x ↦ x < u).card + (S.filter fun x ↦ u < x).card := by
      have hpart : S.erase u = (S.filter fun x ↦ x < u) ∪ (S.filter fun x ↦ u < x) := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun ⟨hne, hx⟩ ↦ (lt_or_gt_of_ne hne).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩),
          fun h ↦ h.elim (fun ⟨hx, hlt⟩ ↦ ⟨hlt.ne, hx⟩) (fun ⟨hx, hgt⟩ ↦ ⟨hgt.ne', hx⟩)⟩
      have hdisj : Disjoint (S.filter fun x ↦ x < u) (S.filter fun x ↦ u < x) :=
        Finset.disjoint_left.mpr fun _ h1 h2 ↦
          lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have herase := Finset.card_erase_add_one hu
      rw [hpart, Finset.card_union_of_disjoint hdisj] at herase
      omega
    have htrue : (S.filter fun x ↦ x < u ∧ true = true) = S.filter fun x ↦ x < u := by simp
    rw [htrue]
    omega

private lemma getElem_eq_iff_count_gt_of_pairwise_gt :
    ∀ {L : List ℤ} (_ : L.Pairwise (· > ·)) {idx : ℕ} (hidx : idx < L.length) {v : ℤ},
      v ∈ L → (L[idx] = v ↔ (L.filter fun y ↦ v < y).length = idx)
  | [], _, idx, hidx, _, _ => absurd hidx (Nat.not_lt_zero _)
  | a :: tl, hp, 0, _, v, hv => by
    rcases List.pairwise_cons.mp hp with ⟨hall, _⟩
    constructor
    · rintro rfl
      have hnil : (tl.filter fun y ↦ a < y) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy ↦ by
          simp [not_lt_of_gt (hall y hy)]
      simp [hnil]
    · intro hlen
      rcases List.mem_cons.mp hv with rfl | hv_tl
      · rfl
      · exfalso
        have hva : v < a := hall v hv_tl
        simp [hva] at hlen
  | a :: tl, hp, idx + 1, hidx, v, hv => by
    rcases List.pairwise_cons.mp hp with ⟨hall, htl⟩
    have hidx' : idx < tl.length := Nat.lt_of_succ_lt_succ hidx
    rcases List.mem_cons.mp hv with rfl | hv_tl
    · have hne : tl[idx] ≠ v := (hall tl[idx] (List.getElem_mem hidx')).ne
      have hnil : (tl.filter fun y ↦ v < y) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy ↦ by
          simp [not_lt_of_gt (hall y hy)]
      simp [hne, hnil]
    · have hva : v < a := hall v hv_tl
      have hih := getElem_eq_iff_count_gt_of_pairwise_gt htl hidx' hv_tl
      simp [hva, hih]

private lemma reconstructPoolAux_spec {n : ℕ} (d : (k : Fin n) → Fin (2 * k.val + 2))
    (r : ℕ) (hr : r ≤ n) :
    ∃ S : Finset (Fin n),
      S.card = n - r ∧
      reconstructPoolAux d r = orderedSignedPool S ∧
      (∀ m : Fin n, n - r ≤ m.val →
        reconstructEntry d m ≠ 0 ∧
        ∃ hm : (reconstructEntry d m).natAbs - 1 < n,
          (⟨(reconstructEntry d m).natAbs - 1, hm⟩ : Fin n) ∉ S) ∧
      (∀ m₁ m₂ : Fin n, n - r ≤ m₁.val → n - r ≤ m₂.val → m₁ ≠ m₂ →
        (reconstructEntry d m₁).natAbs ≠ (reconstructEntry d m₂).natAbs) := by
  induction r with
  | zero =>
    exact ⟨Finset.univ, by simp, (orderedSignedPool_univ n).symm,
      fun m hm ↦ absurd m.isLt (by omega),
      fun m₁ _ hm₁ _ _ ↦ absurd m₁.isLt (by omega)⟩
  | succ r ih =>
    have hr_lt : r < n := hr
    rcases ih (Nat.le_of_succ_le hr) with
      ⟨S, hcard, hpool, hentries, hdistinct⟩
    let m₀ : Fin n := ⟨n - 1 - r, by omega⟩
    have hm₀_rev : n - 1 - m₀.val = r := by
      change n - 1 - (n - 1 - r) = r
      omega
    have hlen : (orderedSignedPool S).length = 2 * m₀.val + 2 := by
      rw [length_orderedSignedPool, hcard]
      change 2 * (n - r) = 2 * (n - 1 - r) + 2
      omega
    have hd_lt : (d m₀).val < (orderedSignedPool S).length := by
      rw [hlen]
      exact (d m₀).isLt
    let v := (orderedSignedPool S)[(d m₀).val]'hd_lt
    have hentry_m₀ : reconstructEntry d m₀ = v := by
      rw [reconstructEntry_def, hm₀_rev, hpool, getD_eq_getElem_of_lt _ _ hd_lt]
    have hv_mem : v ∈ orderedSignedPool S := List.getElem_mem hd_lt
    rcases mem_orderedSignedPool_iff.mp hv_mem with ⟨u, huS, hvu⟩
    have hv_ne_zero : v ≠ 0 := by
      rcases hvu with hpos | hneg <;> omega
    have hv_natAbs : v.natAbs = u.val + 1 := by
      rcases hvu with hpos | hneg
      · rw [hpos]; omega
      · rw [hneg, Int.natAbs_neg]; omega
    have hpool_next : reconstructPoolAux d (r + 1) = orderedSignedPool (S.erase u) := by
      rw [reconstructPoolAux_succ_of_lt d hr_lt, hpool]
      change removeSignedPair (orderedSignedPool S)
        ((orderedSignedPool S).getD (d m₀).val 0).natAbs = _
      rw [getD_eq_getElem_of_lt _ _ hd_lt, hv_natAbs, removeSignedPair_orderedSignedPool]
    refine ⟨S.erase u, ?_, hpool_next, ?_, ?_⟩
    · rw [Finset.card_erase_of_mem huS, hcard]
      omega
    · intro m hm
      by_cases hmm₀ : m = m₀
      · subst hmm₀
        rw [hentry_m₀, hv_natAbs]
        exact ⟨hv_ne_zero, u.isLt, by simp⟩
      · have hm_ge : n - r ≤ m.val := by
          have : m.val ≠ n - 1 - r := fun h ↦ hmm₀ (Fin.ext h)
          omega
        rcases hentries m hm_ge with ⟨hne, hlt_abs, hnotMem⟩
        exact ⟨hne, hlt_abs, fun hmem ↦ hnotMem (Finset.mem_of_mem_erase hmem)⟩
    · intro m₁ m₂ hm₁ hm₂ hne
      by_cases h1 : m₁ = m₀
      · subst h1
        have hm₂_ge : n - r ≤ m₂.val := by
          have : m₂.val ≠ n - 1 - r := fun h ↦ hne (Fin.ext h).symm
          omega
        rcases hentries m₂ hm₂_ge with ⟨_, hlt₂, hnotMem₂⟩
        intro habs_eq
        rw [hentry_m₀, hv_natAbs] at habs_eq
        have hu_eq : (⟨(reconstructEntry d m₂).natAbs - 1, hlt₂⟩ : Fin n) = u := by
          ext; dsimp; omega
        rw [hu_eq] at hnotMem₂
        exact hnotMem₂ huS
      · by_cases h2 : m₂ = m₀
        · subst h2
          have hm₁_ge : n - r ≤ m₁.val := by
            have : m₁.val ≠ n - 1 - r := fun h ↦ hne (Fin.ext h)
            omega
          rcases hentries m₁ hm₁_ge with ⟨_, hlt₁, hnotMem₁⟩
          intro habs_eq
          rw [hentry_m₀, hv_natAbs] at habs_eq
          have hu_eq : (⟨(reconstructEntry d m₁).natAbs - 1, hlt₁⟩ : Fin n) = u := by
            ext; dsimp; omega
          rw [hu_eq] at hnotMem₁
          exact hnotMem₁ huS
        · have hm₁_ge : n - r ≤ m₁.val := by
            have : m₁.val ≠ n - 1 - r := fun h ↦ h1 (Fin.ext h)
            omega
          have hm₂_ge : n - r ≤ m₂.val := by
            have : m₂.val ≠ n - 1 - r := fun h ↦ h2 (Fin.ext h)
            omega
          exact hdistinct m₁ m₂ hm₁_ge hm₂_ge hne

private lemma reconstructEntry_ne_zero {n : ℕ} (d : (k : Fin n) → Fin (2 * k.val + 2))
    (m : Fin n) : reconstructEntry d m ≠ 0 := by
  rcases reconstructPoolAux_spec d n le_rfl with ⟨_, _, _, hentries, _⟩
  exact (hentries m (by omega)).1

private lemma reconstructEntry_natAbs_pred_lt {n : ℕ} (d : (k : Fin n) → Fin (2 * k.val + 2))
    (m : Fin n) : (reconstructEntry d m).natAbs - 1 < n := by
  rcases reconstructPoolAux_spec d n le_rfl with ⟨_, _, _, hentries, _⟩
  exact (hentries m (by omega)).2.1

private lemma reconstructPermFun_injective {n : ℕ} (d : (k : Fin n) → Fin (2 * k.val + 2)) :
    Function.Injective (fun m : Fin n ↦
      (⟨(reconstructEntry d m).natAbs - 1, reconstructEntry_natAbs_pred_lt d m⟩ : Fin n)) := by
  rcases reconstructPoolAux_spec d n le_rfl with ⟨_, _, _, _, hdistinct⟩
  intro m₁ m₂ h
  by_contra hne
  have hval : (reconstructEntry d m₁).natAbs - 1 = (reconstructEntry d m₂).natAbs - 1 :=
    congrArg Fin.val h
  have hpos₁ : 0 < (reconstructEntry d m₁).natAbs :=
    Int.natAbs_pos.mpr (reconstructEntry_ne_zero d m₁)
  have hpos₂ : 0 < (reconstructEntry d m₂).natAbs :=
    Int.natAbs_pos.mpr (reconstructEntry_ne_zero d m₂)
  exact hdistinct m₁ m₂ (by omega) (by omega) hne (by omega)

/-- Reconstructs a signed permutation in `SignedPerm n` from a $B_n$-type radix digit tuple
`d : (k : Fin n) → Fin (2 * k.val + 2)` via the iterative order-removal algorithm. -/
noncomputable def fromInvTable {n : ℕ} (d : (k : Fin n) → Fin (2 * k.val + 2)) :
    SignedPerm n where
  perm := Equiv.ofBijective
    (fun m : Fin n ↦ ⟨(reconstructEntry d m).natAbs - 1, by
      rcases reconstructPoolAux_spec d n le_rfl with ⟨_, _, _, hentries, _⟩
      exact (hentries m (by omega)).2.1⟩)
    (Finite.injective_iff_bijective.mp fun m₁ m₂ h ↦ by
      rcases reconstructPoolAux_spec d n le_rfl with ⟨_, _, _, hentries, hdistinct⟩
      by_contra hne
      have hval : (reconstructEntry d m₁).natAbs - 1 = (reconstructEntry d m₂).natAbs - 1 :=
        congrArg Fin.val h
      have hpos₁ : 0 < (reconstructEntry d m₁).natAbs :=
        Int.natAbs_pos.mpr (hentries m₁ (by omega)).1
      have hpos₂ : 0 < (reconstructEntry d m₂).natAbs :=
        Int.natAbs_pos.mpr (hentries m₂ (by omega)).1
      exact hdistinct m₁ m₂ (by omega) (by omega) hne (by omega))
  sign := fun m ↦ decide (reconstructEntry d m < 0)

@[simp, grind =]
lemma val_fromInvTable_perm {n : ℕ} (d : (k : Fin n) → Fin (2 * k.val + 2)) (m : Fin n) :
    ((fromInvTable d).perm m).val = (reconstructEntry d m).natAbs - 1 := rfl

@[simp, grind =]
lemma fromInvTable_sign {n : ℕ} (d : (k : Fin n) → Fin (2 * k.val + 2)) (m : Fin n) :
    (fromInvTable d).sign m = decide (reconstructEntry d m < 0) := rfl

/-- The signed integer value at index `m` of `fromInvTable d` equals the `m`-th entry
`reconstructEntry d m` selected by the order-removal algorithm. -/
@[simp]
theorem signedVal_fromInvTable {n : ℕ} (d : (k : Fin n) → Fin (2 * k.val + 2)) (m : Fin n) :
    (fromInvTable d).signedVal m = reconstructEntry d m := by
  rw [signedVal_def, val_fromInvTable_perm, fromInvTable_sign]
  have hne := reconstructEntry_ne_zero d m
  have hpos : 1 ≤ (reconstructEntry d m).natAbs := Int.natAbs_pos.mpr hne
  by_cases hneg : reconstructEntry d m < 0
  · simp only [hneg, decide_true, ↓reduceIte]
    omega
  · simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte]
    omega

/-- Closed-form top-entry reconstruction formula for $w_{m+1}$ (`Fin.last m`) from the leading
little-endian digit `d (Fin.last m)` in `initialSignedPool (m + 1)`. -/
theorem signedVal_fromInvTable_last {m : ℕ}
    (d : (k : Fin (m + 1)) → Fin (2 * k.val + 2)) :
    (fromInvTable d).signedVal (Fin.last m) =
      if (d (Fin.last m)).val ≤ m then
        ((m : ℤ) + 1) - ((d (Fin.last m)).val : ℤ)
      else
        (m : ℤ) - ((d (Fin.last m)).val : ℤ) := by
  have hlt : (d (Fin.last m)).val < (initialSignedPool (m + 1)).length := by
    rw [length_initialSignedPool]
    have h := (d (Fin.last m)).isLt
    simp only [Fin.val_last] at h
    omega
  have hsub : m + 1 - 1 - (Fin.last m).val = 0 := by
    rw [Fin.val_last]
    omega
  rw [signedVal_fromInvTable, reconstructEntry_def, hsub, reconstructPoolAux_zero,
    getD_eq_getElem_of_lt _ _ hlt, getElem_initialSignedPool hlt]
  by_cases hle : (d (Fin.last m)).val ≤ m
  · have hlt' : (d (Fin.last m)).val < m + 1 := Nat.lt_succ_of_le hle
    simp only [hle, hlt', ↓reduceIte]
    omega
  · have hnot : ¬ (d (Fin.last m)).val < m + 1 := by omega
    simp only [hle, hnot, ↓reduceIte]
    omega

/-- When `(d (Fin.last m)).val ≤ m`, the top reconstructed entry $w_{m+1}$ equals
`((m : ℤ) + 1) - (d (Fin.last m)).val`. -/
theorem signedVal_fromInvTable_last_of_le {m : ℕ}
    (d : (k : Fin (m + 1)) → Fin (2 * k.val + 2))
    (hd : (d (Fin.last m)).val ≤ m) :
    (fromInvTable d).signedVal (Fin.last m) = ((m : ℤ) + 1) - ((d (Fin.last m)).val : ℤ) := by
  rw [signedVal_fromInvTable_last]
  simp only [hd, ↓reduceIte]

/-- When `m < (d (Fin.last m)).val`, the top reconstructed entry $w_{m+1}$ equals
`(m : ℤ) - (d (Fin.last m)).val`. -/
theorem signedVal_fromInvTable_last_of_gt {m : ℕ}
    (d : (k : Fin (m + 1)) → Fin (2 * k.val + 2))
    (hd : m < (d (Fin.last m)).val) :
    (fromInvTable d).signedVal (Fin.last m) = (m : ℤ) - ((d (Fin.last m)).val : ℤ) := by
  rw [signedVal_fromInvTable_last]
  simp only [not_le_of_gt hd, ↓reduceIte]

/-- At every `k : Fin n`, the `(k.rev)`-th slice inversion count of `fromInvTable d` equals
`(d k).val`. -/
theorem invAt_rev_fromInvTable {n : ℕ} (d : (k : Fin n) → Fin (2 * k.val + 2)) (k : Fin n) :
    invAt (fromInvTable d) k.rev = (d k).val := by
  let w := fromInvTable d
  let r : ℕ := n - 1 - k.val
  have hr : r ≤ n := by omega
  rcases reconstructPoolAux_spec d r hr with ⟨S, hcard, hpool, hentries, _⟩
  have hIic_card : (Finset.Iic k).card = k.val + 1 := Fin.card_Iic k
  have hS_eq : S = (Finset.Iic k).image w.perm := by
    have hcompl_sub : ((Finset.Iic k)ᶜ).image w.perm ⊆ Sᶜ := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
      have hm_gt : k < m := not_le.mp (Finset.mem_Iic.not.mp (Finset.mem_compl.mp hm))
      rcases hentries m (by omega) with ⟨_, hlt_abs, hnotMem⟩
      have hperm_eq : w.perm m = ⟨(reconstructEntry d m).natAbs - 1, hlt_abs⟩ := by
        ext; exact val_fromInvTable_perm d m
      rw [hperm_eq]
      exact Finset.mem_compl.mpr hnotMem
    have hcompl_eq : ((Finset.Iic k)ᶜ).image w.perm = Sᶜ := by
      refine Finset.eq_of_subset_of_card_le hcompl_sub ?_
      rw [Finset.card_image_of_injective _ w.perm.injective, Finset.card_compl,
        Finset.card_compl, Fintype.card_fin, hIic_card, hcard]
      omega
    have himg_compl : (((Finset.Iic k).image w.perm)ᶜ) = ((Finset.Iic k)ᶜ).image w.perm := by
      ext u
      simp only [Finset.mem_compl, Finset.mem_image]
      constructor
      · intro hnot
        refine ⟨w.perm⁻¹ u, fun hmem ↦ hnot ⟨w.perm⁻¹ u, hmem, w.perm.apply_symm_apply u⟩,
          w.perm.apply_symm_apply u⟩
      · rintro ⟨m, hm, rfl⟩ ⟨m', hm', heq⟩
        exact hm (w.perm.injective heq ▸ hm')
    exact compl_inj_iff.mp (himg_compl.trans hcompl_eq).symm
  have hlen : (orderedSignedPool S).length = 2 * k.val + 2 := by
    rw [length_orderedSignedPool, hcard]
    omega
  have hd_lt : (d k).val < (orderedSignedPool S).length := by
    rw [hlen]
    exact (d k).isLt
  have hget : (orderedSignedPool S)[(d k).val]'hd_lt = w.signedVal k := by
    have hpool' : reconstructPoolAux d (n - 1 - k.val) = orderedSignedPool S := hpool
    rw [signedVal_fromInvTable, reconstructEntry_def, hpool', getD_eq_getElem_of_lt _ _ hd_lt]
  have hkS : w.perm k ∈ S := by
    rw [hS_eq]
    exact Finset.mem_image_of_mem w.perm (Finset.mem_Iic.mpr le_rfl)
  have hv_mem : w.signedVal k ∈ orderedSignedPool S := hget ▸ List.getElem_mem hd_lt
  have hcount : ((orderedSignedPool S).filter fun y ↦ w.signedVal k < y).length = (d k).val :=
    (getElem_eq_iff_count_gt_of_pairwise_gt (pairwise_gt_orderedSignedPool S) hd_lt hv_mem).mp hget
  have hsval :
      w.signedVal k =
        if w.sign k then -(((w.perm k).val : ℤ) + 1) else (((w.perm k).val : ℤ) + 1) := by
    rw [signedVal_def]
    cases w.sign k <;> simp
  rw [hsval, count_gt_orderedSignedPool hkS (w.sign k)] at hcount
  have hlt_card :
      (S.filter fun x ↦ x < w.perm k ∧ w.sign k = true).card =
        (Finset.univ.filter fun j : Fin n ↦
          j < k ∧ w.perm j < w.perm k ∧ w.sign k = true).card := by
    have himg :
        S.filter (fun x ↦ x < w.perm k ∧ w.sign k = true) =
          (Finset.univ.filter fun j : Fin n ↦
            j < k ∧ w.perm j < w.perm k ∧ w.sign k = true).image w.perm := by
      ext x
      rw [hS_eq]
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Iic, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨j, hj_le, rfl⟩, hlt_perm, hs⟩
        have hj_ne : j ≠ k := fun h ↦ hlt_perm.ne (congrArg w.perm h)
        exact ⟨j, ⟨lt_of_le_of_ne hj_le hj_ne, hlt_perm, hs⟩, rfl⟩
      · rintro ⟨j, ⟨hj_lt, hlt_perm, hs⟩, rfl⟩
        exact ⟨⟨j, hj_lt.le, rfl⟩, hlt_perm, hs⟩
    rw [himg, Finset.card_image_of_injective _ w.perm.injective]
  have hgt_card :
      (S.filter fun x ↦ w.perm k < x).card =
        (Finset.univ.filter fun j : Fin n ↦ j < k ∧ w.perm k < w.perm j).card := by
    have himg :
        S.filter (fun x ↦ w.perm k < x) =
          (Finset.univ.filter fun j : Fin n ↦ j < k ∧ w.perm k < w.perm j).image w.perm := by
      ext x
      rw [hS_eq]
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Iic, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨j, hj_le, rfl⟩, hgt_perm⟩
        have hj_ne : j ≠ k := fun h ↦ hgt_perm.ne' (congrArg w.perm h)
        exact ⟨j, ⟨lt_of_le_of_ne hj_le hj_ne, hgt_perm⟩, rfl⟩
      · rintro ⟨j, ⟨hj_lt, hgt_perm⟩, rfl⟩
        exact ⟨⟨j, hj_lt.le, rfl⟩, hgt_perm⟩
    rw [himg, Finset.card_image_of_injective _ w.perm.injective]
  rw [hlt_card, hgt_card] at hcount
  rw [invAt_eq_combinatorial, Fin.rev_rev]
  exact hcount

/-- For every `d : (k : Fin n) → Fin (2 * k.val + 2)` and `i : Fin n`, the $i$-th inversion count
of `fromInvTable d` equals `(d i.rev).val` ($\mathrm{inv}_i(w) = d_{n-i}$). -/
@[simp]
theorem invAt_fromInvTable {n : ℕ} (d : (k : Fin n) → Fin (2 * k.val + 2)) (i : Fin n) :
    invAt (fromInvTable d) i = (d i.rev).val := by
  simpa [Fin.rev_rev] using invAt_rev_fromInvTable d i.rev

/-- Right-inverse law: the inversion table of `fromInvTable d` equals `d`. -/
@[simp]
theorem invTable_fromInvTable {n : ℕ} (d : (k : Fin n) → Fin (2 * k.val + 2)) :
    invTable (fromInvTable d) = d := by
  ext k
  rw [val_invTable, invAt_rev_fromInvTable]

/-- Left-inverse law: reconstructing from the inversion table `invTable w` recovers `w`. -/
@[simp]
theorem fromInvTable_invTable {n : ℕ} (w : SignedPerm n) :
    fromInvTable (invTable w) = w := by
  have hcard : Fintype.card ((k : Fin n) → Fin (2 * k.val + 2)) = Fintype.card (SignedPerm n) := by
    rw [Fintype.card_congr (radixEquiv n), Fintype.card_fin, card_eq]
  have hsurj_inv : Function.Surjective (invTable (n := n)) :=
    fun d ↦ ⟨fromInvTable d, invTable_fromInvTable d⟩
  have hbij_inv : Function.Bijective (invTable (n := n)) :=
    (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj_inv, hcard.symm⟩
  exact hbij_inv.1 (invTable_fromInvTable (invTable w))

/-- Reconstructs the signed permutation in `SignedPerm n` of 1-based enumeration rank `k` via
`fromInvTable (radixDigits n (k - 1))`. -/
noncomputable def fromRank (n : ℕ) (k : ℕ) : SignedPerm n :=
  fromInvTable (radixDigits n (k - 1))

lemma fromRank_def (n : ℕ) (k : ℕ) :
    fromRank n k = fromInvTable (radixDigits n (k - 1)) := rfl

/-- For every `1 ≤ k ≤ 2 ^ n * n!`, the rank of `fromRank n k` equals `k`. -/
theorem rank_fromRank {n : ℕ} {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2 ^ n * n.factorial) :
    rank (fromRank n k) = k := by
  rw [rank_def, fromRank_def, invTable_fromInvTable,
    radixEval_radixDigits (by omega)]
  omega

/-- Reconstructing from `rank w` recovers `w` for every `w : SignedPerm n`. -/
@[simp]
theorem fromRank_rank {n : ℕ} (w : SignedPerm n) :
    fromRank n (rank w) = w := by
  rw [fromRank_def, rank_def, Nat.add_sub_cancel, radixDigits_radixEval, fromInvTable_invTable]

/-- The benchmark signed permutation $w = [2, 7, -3, 8, -1, -5, 4, 6] \in B_8$ of rank `1464993`. -/
def examplePerm1464993 : SignedPerm 8 where
  perm :=
    { toFun := ![1, 6, 2, 7, 0, 4, 3, 5]
      invFun := ![4, 0, 2, 6, 5, 7, 1, 3]
      left_inv := fun k ↦ by fin_cases k <;> decide
      right_inv := fun k ↦ by fin_cases k <;> decide }
  sign := ![false, false, true, false, true, true, false, false]

/-- Signed integer values of `examplePerm1464993`: `![2, 7, -3, 8, -1, -5, 4, 6]`. -/
theorem signedVal_examplePerm1464993 :
    examplePerm1464993.signedVal = ![2, 7, -3, 8, -1, -5, 4, 6] := by
  ext k
  fin_cases k <;> decide

/-- Converting `1464992` into the $B_8$-type radix system produces big-endian digits
`(2 : 3 : 9 : 5 : 0 : 4 : 0 : 0)`. -/
theorem radixToBigEndian_radixDigits_1464992 :
    radixToBigEndian (radixDigits 8 1464992) = ![2, 3, 9, 5, 0, 4, 0, 0] := by
  ext j
  fin_cases j <;> decide

/-- Big-endian inversion table of `examplePerm1464993`: `(2 : 3 : 9 : 5 : 0 : 4 : 0 : 0)`. -/
theorem invTableBigEndian_examplePerm1464993 :
    invTableBigEndian examplePerm1464993 = ![2, 3, 9, 5, 0, 4, 0, 0] := by
  ext i
  rw [invTableBigEndian_apply, invAt_eq_invAtCombinatorial]
  fin_cases i <;> decide

/-- Reconstructing the `1464993`-th element of `SignedPerm 8` yields `examplePerm1464993`. -/
theorem fromRank_1464993 : fromRank 8 1464993 = examplePerm1464993 := by
  have htab : radixDigits 8 1464992 = invTable examplePerm1464993 := by
    ext k
    have hbe :=
      radixToBigEndian_radixDigits_1464992.trans invTableBigEndian_examplePerm1464993.symm
    have hk := congrFun hbe k.rev
    simpa [Fin.rev_rev] using hk
  rw [fromRank_def, show 1464993 - 1 = 1464992 from rfl, htab, fromInvTable_invTable]

/-- The enumeration rank of `examplePerm1464993` in `SignedPerm 8` is `1464993`. -/
theorem rank_examplePerm1464993 : rank examplePerm1464993 = 1464993 := by
  rw [← fromRank_1464993]
  refine rank_fromRank (by decide) ?_
  norm_num [Nat.factorial]

/-- Space $\mathcal{T}_{2,n} = [0, 2n - 1] \times [0, 2n - 3] \times \dots \times [0, 1]$ of
bounded big-endian inversion tables of `SignedPerm n`. -/
def InversionTableSpace (n : ℕ) : Type :=
  (i : Fin n) → Fin (2 * (n - 1 - i.val) + 2)

/-- Bounded big-endian inversion-table map $I : B_n \to \mathcal{T}_{2,n}$ sending `w` to
`i ↦ ⟨invAt w i, _⟩`. -/
noncomputable def invTableBigEndianOnto {n : ℕ} (w : SignedPerm n) : InversionTableSpace n :=
  fun i ↦ ⟨invAt w i, Nat.lt_succ_of_le (invAt_le w i)⟩

lemma invTableBigEndianOnto_def {n : ℕ} (w : SignedPerm n) :
    invTableBigEndianOnto w = fun i ↦ ⟨invAt w i, Nat.lt_succ_of_le (invAt_le w i)⟩ := rfl

@[simp, grind =]
lemma val_invTableBigEndianOnto {n : ℕ} (w : SignedPerm n) (i : Fin n) :
    (invTableBigEndianOnto w i).val = invAt w i := rfl

/-- Two-sided equivalence between `SignedPerm n` and little-endian $B_n$-type digit tuples
`(k : Fin n) → Fin (2 * k.val + 2)` via `invTable` and `fromInvTable`. -/
noncomputable def invTableEquiv (n : ℕ) :
    SignedPerm n ≃ ((k : Fin n) → Fin (2 * k.val + 2)) where
  toFun := invTable
  invFun := fromInvTable
  left_inv := fromInvTable_invTable
  right_inv := invTable_fromInvTable

@[simp, grind =]
lemma invTableEquiv_apply (n : ℕ) (w : SignedPerm n) :
    invTableEquiv n w = invTable w := rfl

@[simp, grind =]
lemma invTableEquiv_symm_apply (n : ℕ) (d : (k : Fin n) → Fin (2 * k.val + 2)) :
    (invTableEquiv n).symm d = fromInvTable d := rfl

/-- Two-sided equivalence between `SignedPerm n` and `InversionTableSpace n` ($\mathcal{T}_{2,n}$)
with forward map `invTableBigEndianOnto`. -/
noncomputable def invTableBigEndianEquiv (n : ℕ) :
    SignedPerm n ≃ InversionTableSpace n where
  toFun := invTableBigEndianOnto
  invFun t := fromInvTable fun k ↦
    ⟨(t k.rev).val, by
      have h := (t k.rev).isLt
      have hrev := Fin.val_rev k
      omega⟩
  left_inv w := by
    dsimp only
    have heq :
        (fun k : Fin n ↦
          (⟨(invTableBigEndianOnto w k.rev).val, by
            have h := (invTableBigEndianOnto w k.rev).isLt
            have hrev := Fin.val_rev k
            omega⟩ : Fin (2 * k.val + 2))) = invTable w := by
      funext k
      ext
      simp
    rw [heq, fromInvTable_invTable]
  right_inv t := funext fun i ↦ Fin.ext (by
    dsimp only
    rw [val_invTableBigEndianOnto, invAt_fromInvTable]
    exact congrArg (fun j : Fin n ↦ (t j).val) (Fin.rev_rev i))

@[simp, grind =]
lemma invTableBigEndianEquiv_apply (n : ℕ) (w : SignedPerm n) :
    invTableBigEndianEquiv n w = invTableBigEndianOnto w := rfl

/-- The big-endian inversion-table map
`invTableBigEndianOnto : SignedPerm n → InversionTableSpace n` is a bijection. -/
theorem invTableBigEndianOnto_bijective (n : ℕ) :
    Function.Bijective (invTableBigEndianOnto (n := n)) :=
  (invTableBigEndianEquiv n).bijective

/-- Two-sided enumeration equivalence `SignedPerm n ≃ Fin (2 ^ n * n.factorial)` induced by
composing `invTableEquiv n` with `radixEquiv n`. -/
noncomputable def rankEquiv (n : ℕ) :
    SignedPerm n ≃ Fin (2 ^ n * n.factorial) :=
  (invTableEquiv n).trans (radixEquiv n)

@[simp, grind =]
lemma val_rankEquiv_apply (n : ℕ) (w : SignedPerm n) :
    (rankEquiv n w).val = radixEval (invTable w) := rfl

@[simp, grind =]
lemma rankEquiv_symm_apply (n : ℕ) (x : Fin (2 ^ n * n.factorial)) :
    (rankEquiv n).symm x = fromInvTable (radixDigits n x.val) := rfl

end ReconstructionAndBijections

end Papers.arxiv_2307_05198
