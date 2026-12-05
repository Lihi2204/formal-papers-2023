module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalie Behague, Akina Kuperus, Natasha
   Morrison, Ashna Wright, "Improved Bounds for Cross-Sperner Systems", arXiv:2302.02516,
   https://arxiv.org/abs/2302.02516, DOI: https://doi.org/10.37236/11860. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic

/-!
# Core Definitions for Cross-Sperner Systems and Comparability Number

This module defines cross-Sperner $k$-tuples and pairs in the Boolean lattice
$\mathcal{P}(\alpha)$, the extremal product and sum functions $\pi(n, k)$ and $\sigma(n, k)$,
and the comparability number $c(\mathcal{F})$ and its minimum $c(n, m)$. It also proves the
union-splitting lemma (`IsCrossSperner.union_split`) and non-vacuity attainment results for
$\pi(n, k)$, $\sigma(n, k)$, and $c(n, m)$.

## Main declarations

- `Papers.arxiv_2302_02516.IsCrossSperner`: a $k$-tuple of nonempty set families whose
  members from distinct families are pairwise incomparable under inclusion.
- `Papers.arxiv_2302_02516.IsCrossSpernerPair`: specialization of cross-Sperner to a pair
  $(\mathcal{F}, \mathcal{G})$.
- `Papers.arxiv_2302_02516.maxCrossSpernerProd`: $\pi(n, k)$, the maximum product
  $\prod_{i=1}^k |\mathcal{F}_i|$ over cross-Sperner $k$-tuples in $\mathcal{P}(\mathrm{Fin}\ n)$.
- `Papers.arxiv_2302_02516.maxCrossSpernerSum`: $\sigma(n, k)$, the maximum sum
  $\sum_{i=1}^k |\mathcal{F}_i|$ over cross-Sperner $k$-tuples in $\mathcal{P}(\mathrm{Fin}\ n)$.
- `Papers.arxiv_2302_02516.upsetClosure`, `Papers.arxiv_2302_02516.downsetClosure`,
  `Papers.arxiv_2302_02516.posetConvexHull`, `Papers.arxiv_2302_02516.compSet`,
  `Papers.arxiv_2302_02516.compNum`, `Papers.arxiv_2302_02516.minCompNum`: upward closure,
  downward closure, poset convex hull, comparable set, comparability number $c(\mathcal{F})$, and
  minimum comparability number $c(n, m)$.
- `Papers.arxiv_2302_02516.IsCrossSperner.union_split`: combining a cross-Sperner $k$-tuple
  into two unions preserves the cross-Sperner property.
- `Papers.arxiv_2302_02516.exists_isCrossSperner_of_le`,
  `Papers.arxiv_2302_02516.exists_compNum_eq_minCompNum`,
  `Papers.arxiv_2302_02516.exists_isCrossSperner_prod_eq_maxCrossSpernerProd`,
  `Papers.arxiv_2302_02516.exists_isCrossSperner_sum_eq_maxCrossSpernerSum`: existence and
  extremal attainment witnesses on $\mathcal{P}(\mathrm{Fin}\ n)$.

## Source correspondence

From `sperner20230201.tex` (arXiv:2302.02516):

- Section 1 (lines 95–97): `IsCrossSperner`, `IsCrossSpernerPair`.
- Section 1 (lines 114–118): `maxCrossSpernerProd`.
- Section 1 (lines 158–160): `maxCrossSpernerSum`.
- Section 2 (lines 193–200, 225–231): `compSet`, `compNum`, `minCompNum`, `upsetClosure`,
  `downsetClosure`, `posetConvexHull`.
- Section 3.2: `IsCrossSperner.union_split`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_02516

open Finset

section CrossSpernerDefs

variable {α : Type*} {k : ℕ}

/-- A $k$-tuple of families $(\mathcal{F}_1, \dots, \mathcal{F}_k)$ in $\mathcal{P}(\alpha)$ is
cross-Sperner if every family is nonempty and for all distinct indices $i \ne j$, no set in
$\mathcal{F}_i$ is a subset of any set in $\mathcal{F}_j$. -/
def IsCrossSperner (F : Fin k → Finset (Finset α)) : Prop :=
  (∀ i, (F i).Nonempty) ∧ ∀ ⦃i j⦄, i ≠ j → ∀ A ∈ F i, ∀ B ∈ F j, ¬ A ⊆ B

/-- Definitional unfolding of `IsCrossSperner`. -/
lemma isCrossSperner_def {F : Fin k → Finset (Finset α)} :
    IsCrossSperner F ↔
      (∀ i, (F i).Nonempty) ∧ ∀ ⦃i j⦄, i ≠ j → ∀ A ∈ F i, ∀ B ∈ F j, ¬ A ⊆ B :=
  Iff.rfl

/-- Each family in a cross-Sperner tuple is nonempty. -/
lemma IsCrossSperner.nonempty {F : Fin k → Finset (Finset α)} (hF : IsCrossSperner F)
    (i : Fin k) : (F i).Nonempty :=
  hF.1 i

/-- Members from distinct families in a cross-Sperner tuple are not subsets of each other. -/
lemma IsCrossSperner.not_subset {F : Fin k → Finset (Finset α)} (hF : IsCrossSperner F)
    {i j : Fin k} (hij : i ≠ j) {A B : Finset α} (hA : A ∈ F i) (hB : B ∈ F j) : ¬ A ⊆ B :=
  hF.2 hij A hA B hB

/-- Characterization of `IsCrossSperner` in terms of incomparability (`¬ A ⊆ B ∧ ¬ B ⊆ A`). -/
lemma isCrossSperner_iff_incomparable {F : Fin k → Finset (Finset α)} :
    IsCrossSperner F ↔
      (∀ i, (F i).Nonempty) ∧ ∀ ⦃i j⦄, i ≠ j → ∀ A ∈ F i, ∀ B ∈ F j, ¬ A ⊆ B ∧ ¬ B ⊆ A := by
  refine ⟨fun ⟨hne, h⟩ ↦ ⟨hne, fun i j hij A hA B hB ↦ ⟨h hij A hA B hB, h hij.symm B hB A hA⟩⟩,
    fun ⟨hne, h⟩ ↦ ⟨hne, fun i j hij A hA B hB ↦ (h hij A hA B hB).1⟩⟩

/-- Distinct families in a cross-Sperner tuple are disjoint. -/
lemma IsCrossSperner.disjoint {F : Fin k → Finset (Finset α)} (hF : IsCrossSperner F)
    {i j : Fin k} (hij : i ≠ j) : Disjoint (F i) (F j) := by
  rw [disjoint_left]
  intro A hAi hAj
  exact hF.2 hij A hAi A hAj Subset.rfl

/-- A cross-Sperner tuple can be reindexed by a permutation of `Fin k`. -/
lemma IsCrossSperner.comp_equiv {F : Fin k → Finset (Finset α)} (hF : IsCrossSperner F)
    (e : Fin k ≃ Fin k) : IsCrossSperner (F ∘ e) :=
  ⟨fun i ↦ hF.1 (e i), fun _ _ hij A hA B hB ↦ hF.2 (e.injective.ne hij) A hA B hB⟩

/-- A pair of families $(\mathcal{F}, \mathcal{G})$ in $\mathcal{P}(\alpha)$ is cross-Sperner if
both families are nonempty and every $A \in \mathcal{F}$ is incomparable to every
$B \in \mathcal{G}$. -/
def IsCrossSpernerPair (ℱ 𝒢 : Finset (Finset α)) : Prop :=
  ℱ.Nonempty ∧ 𝒢.Nonempty ∧ ∀ A ∈ ℱ, ∀ B ∈ 𝒢, ¬ A ⊆ B ∧ ¬ B ⊆ A

/-- Definitional unfolding of `IsCrossSpernerPair`. -/
lemma isCrossSpernerPair_def {ℱ 𝒢 : Finset (Finset α)} :
    IsCrossSpernerPair ℱ 𝒢 ↔ ℱ.Nonempty ∧ 𝒢.Nonempty ∧ ∀ A ∈ ℱ, ∀ B ∈ 𝒢, ¬ A ⊆ B ∧ ¬ B ⊆ A :=
  Iff.rfl

/-- The left family of a cross-Sperner pair is nonempty. -/
lemma IsCrossSpernerPair.left_nonempty {ℱ 𝒢 : Finset (Finset α)}
    (h : IsCrossSpernerPair ℱ 𝒢) : ℱ.Nonempty :=
  h.1

/-- The right family of a cross-Sperner pair is nonempty. -/
lemma IsCrossSpernerPair.right_nonempty {ℱ 𝒢 : Finset (Finset α)}
    (h : IsCrossSpernerPair ℱ 𝒢) : 𝒢.Nonempty :=
  h.2.1

/-- No member of `ℱ` is a subset of any member of `𝒢` in a cross-Sperner pair. -/
lemma IsCrossSpernerPair.not_subset_left {ℱ 𝒢 : Finset (Finset α)}
    (h : IsCrossSpernerPair ℱ 𝒢) {A B : Finset α} (hA : A ∈ ℱ) (hB : B ∈ 𝒢) : ¬ A ⊆ B :=
  (h.2.2 A hA B hB).1

/-- No member of `𝒢` is a subset of any member of `ℱ` in a cross-Sperner pair. -/
lemma IsCrossSpernerPair.not_subset_right {ℱ 𝒢 : Finset (Finset α)}
    (h : IsCrossSpernerPair ℱ 𝒢) {A B : Finset α} (hA : A ∈ ℱ) (hB : B ∈ 𝒢) : ¬ B ⊆ A :=
  (h.2.2 A hA B hB).2

/-- Symmetry of `IsCrossSpernerPair`. -/
lemma IsCrossSpernerPair.symm {ℱ 𝒢 : Finset (Finset α)} (h : IsCrossSpernerPair ℱ 𝒢) :
    IsCrossSpernerPair 𝒢 ℱ :=
  ⟨h.2.1, h.1, fun B hB A hA ↦ ⟨(h.2.2 A hA B hB).2, (h.2.2 A hA B hB).1⟩⟩

/-- Disjointness of a cross-Sperner pair. -/
lemma IsCrossSpernerPair.disjoint {ℱ 𝒢 : Finset (Finset α)} (h : IsCrossSpernerPair ℱ 𝒢) :
    Disjoint ℱ 𝒢 := by
  rw [disjoint_left]
  intro A hA hB
  exact (h.2.2 A hA A hB).1 Subset.rfl

/-- Equivalence between `IsCrossSpernerPair ℱ 𝒢` and `IsCrossSperner ![ℱ, 𝒢]`. -/
lemma isCrossSpernerPair_iff_isCrossSperner {ℱ 𝒢 : Finset (Finset α)} :
    IsCrossSpernerPair ℱ 𝒢 ↔ IsCrossSperner ![ℱ, 𝒢] := by
  constructor
  · rintro ⟨hℱ, h𝒢, h⟩
    refine ⟨fun i ↦ by fin_cases i <;> assumption, fun i j hij A hA B hB ↦ ?_⟩
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact (h A hA B hB).1
    · exact (h B hB A hA).2
    · exact (hij rfl).elim
  · rintro ⟨hne, h⟩
    refine ⟨hne 0, hne 1, fun A hA B hB ↦ ?_⟩
    exact ⟨h (by decide : (0 : Fin 2) ≠ 1) A hA B hB,
      h (by decide : (1 : Fin 2) ≠ 0) B hB A hA⟩

/-- Splitting a cross-Sperner $k$-tuple $(\mathcal{F}_1, \dots, \mathcal{F}_k)$ at any
$1 \le j < k$ into $\mathcal{G} = \bigcup_{i < j} \mathcal{F}_i$ and
$\mathcal{H} = \bigcup_{i \ge j} \mathcal{F}_i$ produces a cross-Sperner pair. -/
theorem IsCrossSperner.union_split [DecidableEq α] {j : ℕ}
    {F : Fin k → Finset (Finset α)} (hF : IsCrossSperner F) (hj1 : 1 ≤ j) (hjk : j < k) :
    IsCrossSpernerPair
      ((univ.filter fun i : Fin k ↦ i.val < j).biUnion F)
      ((univ.filter fun i : Fin k ↦ j ≤ i.val).biUnion F) := by
  have hk0 : 0 < k := by omega
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨A, hA⟩ := hF.1 ⟨0, hk0⟩
    exact ⟨A, mem_biUnion.mpr ⟨⟨0, hk0⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, hA⟩⟩
  · obtain ⟨B, hB⟩ := hF.1 ⟨j, hjk⟩
    exact ⟨B, mem_biUnion.mpr ⟨⟨j, hjk⟩, mem_filter.mpr ⟨mem_univ _, by simp⟩, hB⟩⟩
  · intro A hA B hB
    obtain ⟨i₁, hi₁, hAi₁⟩ := mem_biUnion.mp hA
    obtain ⟨i₂, hi₂, hBi₂⟩ := mem_biUnion.mp hB
    simp only [mem_filter, mem_univ, true_and] at hi₁ hi₂
    have hne : i₁ ≠ i₂ := fun h ↦ by subst h; omega
    exact ⟨hF.2 hne A hAi₁ B hBi₂, hF.2 hne.symm B hBi₂ A hAi₁⟩

/-- Cardinality and partition properties for splitting `Fin k` at `m ≤ k` into `{i | i < m}`
and `{i | m ≤ i}`. -/
lemma fin_split_lt_ge {m : ℕ} (hm : m ≤ k) :
    Disjoint (univ.filter fun i : Fin k ↦ i.val < m)
      (univ.filter fun i : Fin k ↦ m ≤ i.val) ∧
    (univ.filter fun i : Fin k ↦ i.val < m) ∪
      (univ.filter fun i : Fin k ↦ m ≤ i.val) = univ ∧
    #(univ.filter fun i : Fin k ↦ i.val < m) = m ∧
    #(univ.filter fun i : Fin k ↦ m ≤ i.val) = k - m := by
  set S₁ : Finset (Fin k) := univ.filter fun i : Fin k ↦ i.val < m
  set S₂ : Finset (Fin k) := univ.filter fun i : Fin k ↦ m ≤ i.val
  have hdisj : Disjoint S₁ S₂ := by
    rw [disjoint_left]; intro i h1 h2
    simp only [S₁, S₂, mem_filter, mem_univ, true_and] at h1 h2; omega
  have hunion : S₁ ∪ S₂ = univ := by
    ext i; simp only [S₁, S₂, mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
  have hS₁ : #S₁ = m := by
    have hEq : S₁ = (univ : Finset (Fin m)).image (Fin.castLE hm) := by
      ext i
      simp only [S₁, mem_filter, mem_univ, true_and, mem_image]
      exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, by ext; rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [hEq, card_image_of_injective _ (Fin.castLE_injective hm), card_univ, Fintype.card_fin]
  have hS₂ : #S₂ = k - m := by
    have hsum := card_union_of_disjoint hdisj
    rw [hunion, card_univ, Fintype.card_fin, hS₁] at hsum
    omega
  exact ⟨hdisj, hunion, hS₁, hS₂⟩

/-- Existence of a cross-Sperner $k$-tuple in $\mathcal{P}(\mathrm{Fin}\ n)$ whenever $k \le n$
(taking singleton families $\{\{i\}\}$ for $i \in \mathrm{Fin}\ k$). -/
lemma exists_isCrossSperner_of_le {n k : ℕ} (hkn : k ≤ n) :
    ∃ F : Fin k → Finset (Finset (Fin n)), IsCrossSperner F := by
  refine ⟨fun i ↦ {({⟨i.val, by omega⟩} : Finset (Fin n))}, fun i ↦ singleton_nonempty _, ?_⟩
  intro i j hij A hA B hB hAB
  rw [mem_singleton] at hA hB
  subst hA; subst hB
  have hmem : (⟨i.val, by omega⟩ : Fin n) ∈ ({⟨j.val, by omega⟩} : Finset (Fin n)) :=
    hAB (mem_singleton_self _)
  rw [mem_singleton] at hmem
  have hval : i.val = j.val := congrArg (Fin.val : Fin n → ℕ) hmem
  exact hij (Fin.ext hval)

/-- The maximum product $\pi(n, k)$ of family sizes over all cross-Sperner $k$-tuples in
$\mathcal{P}(\mathrm{Fin}\ n)$ (equal to $0$ if no cross-Sperner $k$-tuple exists). -/
noncomputable def maxCrossSpernerProd (n k : ℕ) : ℕ :=
  have _hdec : DecidablePred (fun F : Fin k → Finset (Finset (Fin n)) ↦ IsCrossSperner F) :=
    Classical.decPred _
  (univ.filter (fun F : Fin k → Finset (Finset (Fin n)) ↦ IsCrossSperner F)).sup
    (fun F ↦ ∏ i, #(F i))

/-- Unfolding of `maxCrossSpernerProd` for any decidability predicate instance. -/
lemma maxCrossSpernerProd_def (n k : ℕ)
    [DecidablePred (fun F : Fin k → Finset (Finset (Fin n)) ↦ IsCrossSperner F)] :
    maxCrossSpernerProd n k =
      (univ.filter (fun F : Fin k → Finset (Finset (Fin n)) ↦ IsCrossSperner F)).sup
        (fun F ↦ ∏ i, #(F i)) := by
  unfold maxCrossSpernerProd
  refine congrArg
    (fun s : Finset (Fin k → Finset (Finset (Fin n))) ↦ s.sup (fun F ↦ ∏ i, #(F i)))
    (Finset.ext fun F ↦ by simp)

/-- Every cross-Sperner $k$-tuple in $\mathcal{P}(\mathrm{Fin}\ n)$ has product at most
`maxCrossSpernerProd n k`. -/
lemma prod_card_le_maxCrossSpernerProd {n k : ℕ} {F : Fin k → Finset (Finset (Fin n))}
    (hF : IsCrossSperner F) : ∏ i, #(F i) ≤ maxCrossSpernerProd n k := by
  classical
  rw [maxCrossSpernerProd_def]
  exact le_sup (f := fun G : Fin k → Finset (Finset (Fin n)) ↦ ∏ i, #(G i))
    (show F ∈ univ.filter (fun G : Fin k → Finset (Finset (Fin n)) ↦ IsCrossSperner G) by
      simp [hF])

/-- If every cross-Sperner $k$-tuple in $\mathcal{P}(\mathrm{Fin}\ n)$ has product at most $M$,
then `maxCrossSpernerProd n k ≤ M`. -/
lemma maxCrossSpernerProd_le {n k M : ℕ}
    (h : ∀ F : Fin k → Finset (Finset (Fin n)), IsCrossSperner F → ∏ i, #(F i) ≤ M) :
    maxCrossSpernerProd n k ≤ M := by
  classical
  rw [maxCrossSpernerProd_def]
  refine Finset.sup_le fun F hF ↦ ?_
  simp only [mem_filter, mem_univ, true_and] at hF
  exact h F hF

/-- Real-valued upper bound transfer for `maxCrossSpernerProd`. -/
lemma maxCrossSpernerProd_cast_le {n k : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ F : Fin k → Finset (Finset (Fin n)), IsCrossSperner F →
      ((∏ i, #(F i) : ℕ) : ℝ) ≤ B) :
    (maxCrossSpernerProd n k : ℝ) ≤ B := by
  classical
  rw [maxCrossSpernerProd_def]
  set S := univ.filter (fun F : Fin k → Finset (Finset (Fin n)) ↦ IsCrossSperner F)
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, sup_empty]
    simpa using hB
  · obtain ⟨F, hF, hmax⟩ := exists_mem_eq_sup S hS (fun G ↦ ∏ i, #(G i))
    have hmax' :
        (univ.filter (fun F : Fin k → Finset (Finset (Fin n)) ↦ IsCrossSperner F)).sup
          (fun F ↦ ∏ i, #(F i)) = ∏ i, #(F i) := hmax
    rw [hmax']
    simp only [S, mem_filter, mem_univ, true_and] at hF
    exact h F hF

/-- Attainment of `maxCrossSpernerProd n k` whenever $k \le n$. -/
lemma exists_isCrossSperner_prod_eq_maxCrossSpernerProd {n k : ℕ} (hkn : k ≤ n) :
    ∃ F : Fin k → Finset (Finset (Fin n)),
      IsCrossSperner F ∧ ∏ i, #(F i) = maxCrossSpernerProd n k := by
  classical
  rw [maxCrossSpernerProd_def]
  set S := univ.filter (fun F : Fin k → Finset (Finset (Fin n)) ↦ IsCrossSperner F)
  have hS : S.Nonempty := by
    obtain ⟨F, hF⟩ := exists_isCrossSperner_of_le hkn
    exact ⟨F, mem_filter.mpr ⟨mem_univ _, hF⟩⟩
  obtain ⟨F, hF, hmax⟩ := exists_mem_eq_sup S hS (fun G ↦ ∏ i, #(G i))
  exact ⟨F, (mem_filter.mp hF).2, hmax.symm⟩

/-- The maximum sum $\sigma(n, k)$ of family sizes over all cross-Sperner $k$-tuples in
$\mathcal{P}(\mathrm{Fin}\ n)$ (equal to $0$ if no cross-Sperner $k$-tuple exists). -/
noncomputable def maxCrossSpernerSum (n k : ℕ) : ℕ :=
  have _hdec : DecidablePred (fun F : Fin k → Finset (Finset (Fin n)) ↦ IsCrossSperner F) :=
    Classical.decPred _
  (univ.filter (fun F : Fin k → Finset (Finset (Fin n)) ↦ IsCrossSperner F)).sup
    (fun F ↦ ∑ i, #(F i))

/-- Unfolding of `maxCrossSpernerSum` for any decidability predicate instance. -/
lemma maxCrossSpernerSum_def (n k : ℕ)
    [DecidablePred (fun F : Fin k → Finset (Finset (Fin n)) ↦ IsCrossSperner F)] :
    maxCrossSpernerSum n k =
      (univ.filter (fun F : Fin k → Finset (Finset (Fin n)) ↦ IsCrossSperner F)).sup
        (fun F ↦ ∑ i, #(F i)) := by
  unfold maxCrossSpernerSum
  refine congrArg
    (fun s : Finset (Fin k → Finset (Finset (Fin n))) ↦ s.sup (fun F ↦ ∑ i, #(F i)))
    (Finset.ext fun F ↦ by simp)

/-- Every cross-Sperner $k$-tuple in $\mathcal{P}(\mathrm{Fin}\ n)$ has sum of sizes at most
`maxCrossSpernerSum n k`. -/
lemma sum_card_le_maxCrossSpernerSum {n k : ℕ} {F : Fin k → Finset (Finset (Fin n))}
    (hF : IsCrossSperner F) : ∑ i, #(F i) ≤ maxCrossSpernerSum n k := by
  classical
  rw [maxCrossSpernerSum_def]
  exact le_sup (f := fun G : Fin k → Finset (Finset (Fin n)) ↦ ∑ i, #(G i))
    (show F ∈ univ.filter (fun G : Fin k → Finset (Finset (Fin n)) ↦ IsCrossSperner G) by
      simp [hF])

/-- If every cross-Sperner $k$-tuple in $\mathcal{P}(\mathrm{Fin}\ n)$ has sum of sizes at most
$M$, then `maxCrossSpernerSum n k ≤ M`. -/
lemma maxCrossSpernerSum_le {n k M : ℕ}
    (h : ∀ F : Fin k → Finset (Finset (Fin n)), IsCrossSperner F → ∑ i, #(F i) ≤ M) :
    maxCrossSpernerSum n k ≤ M := by
  classical
  rw [maxCrossSpernerSum_def]
  refine Finset.sup_le fun F hF ↦ ?_
  simp only [mem_filter, mem_univ, true_and] at hF
  exact h F hF

/-- Real-valued upper bound transfer for `maxCrossSpernerSum`. -/
lemma maxCrossSpernerSum_cast_le {n k : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ F : Fin k → Finset (Finset (Fin n)), IsCrossSperner F →
      ((∑ i, #(F i) : ℕ) : ℝ) ≤ B) :
    (maxCrossSpernerSum n k : ℝ) ≤ B := by
  classical
  rw [maxCrossSpernerSum_def]
  set S := univ.filter (fun F : Fin k → Finset (Finset (Fin n)) ↦ IsCrossSperner F)
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, sup_empty]
    simpa using hB
  · obtain ⟨F, hF, hmax⟩ := exists_mem_eq_sup S hS (fun G ↦ ∑ i, #(G i))
    have hmax' :
        (univ.filter (fun F : Fin k → Finset (Finset (Fin n)) ↦ IsCrossSperner F)).sup
          (fun F ↦ ∑ i, #(F i)) = ∑ i, #(F i) := hmax
    rw [hmax']
    simp only [S, mem_filter, mem_univ, true_and] at hF
    exact h F hF

/-- Attainment of `maxCrossSpernerSum n k` whenever $k \le n$. -/
lemma exists_isCrossSperner_sum_eq_maxCrossSpernerSum {n k : ℕ} (hkn : k ≤ n) :
    ∃ F : Fin k → Finset (Finset (Fin n)),
      IsCrossSperner F ∧ ∑ i, #(F i) = maxCrossSpernerSum n k := by
  classical
  rw [maxCrossSpernerSum_def]
  set S := univ.filter (fun F : Fin k → Finset (Finset (Fin n)) ↦ IsCrossSperner F)
  have hS : S.Nonempty := by
    obtain ⟨F, hF⟩ := exists_isCrossSperner_of_le hkn
    exact ⟨F, mem_filter.mpr ⟨mem_univ _, hF⟩⟩
  obtain ⟨F, hF, hmax⟩ := exists_mem_eq_sup S hS (fun G ↦ ∑ i, #(G i))
  exact ⟨F, (mem_filter.mp hF).2, hmax.symm⟩

end CrossSpernerDefs

section ComparabilityDefs

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The upward closure $\mathcal{U}_{\mathcal{F}}$ of a family
$\mathcal{F} \subseteq \mathcal{P}(\alpha)$, consisting of all subsets of $\alpha$ containing some
$A \in \mathcal{F}$. -/
def upsetClosure (ℱ : Finset (Finset α)) : Finset (Finset α) :=
  univ.filter fun X ↦ ∃ A ∈ ℱ, A ⊆ X

/-- The downward closure $\mathcal{D}_{\mathcal{F}}$ of a family
$\mathcal{F} \subseteq \mathcal{P}(\alpha)$, consisting of all subsets of $\alpha$ contained in
some $A \in \mathcal{F}$. -/
def downsetClosure (ℱ : Finset (Finset α)) : Finset (Finset α) :=
  univ.filter fun X ↦ ∃ A ∈ ℱ, X ⊆ A

/-- The convex hull of $\mathcal{F}$ in the inclusion poset $\mathcal{P}(\alpha)$: all sets $Z$
with $X \subseteq Z \subseteq Y$ for some $X, Y \in \mathcal{F}$. -/
def posetConvexHull (ℱ : Finset (Finset α)) : Finset (Finset α) :=
  upsetClosure ℱ ∩ downsetClosure ℱ

/-- The family of all subsets of $\alpha$ comparable to at least one member of $\mathcal{F}$. -/
def compSet (ℱ : Finset (Finset α)) : Finset (Finset α) :=
  upsetClosure ℱ ∪ downsetClosure ℱ

/-- The comparability number $c(\mathcal{F})$: the number of subsets of $\alpha$ comparable to at
least one member of $\mathcal{F}$. -/
def compNum (ℱ : Finset (Finset α)) : ℕ := #(compSet ℱ)

@[simp]
lemma mem_upsetClosure {ℱ : Finset (Finset α)} {X : Finset α} :
    X ∈ upsetClosure ℱ ↔ ∃ A ∈ ℱ, A ⊆ X := by
  simp [upsetClosure]

@[simp]
lemma mem_downsetClosure {ℱ : Finset (Finset α)} {X : Finset α} :
    X ∈ downsetClosure ℱ ↔ ∃ A ∈ ℱ, X ⊆ A := by
  simp [downsetClosure]

@[simp]
lemma mem_posetConvexHull {ℱ : Finset (Finset α)} {Z : Finset α} :
    Z ∈ posetConvexHull ℱ ↔ (∃ X ∈ ℱ, X ⊆ Z) ∧ (∃ Y ∈ ℱ, Z ⊆ Y) := by
  simp [posetConvexHull]

@[simp]
lemma mem_compSet {ℱ : Finset (Finset α)} {X : Finset α} :
    X ∈ compSet ℱ ↔ ∃ A ∈ ℱ, A ⊆ X ∨ X ⊆ A := by
  simp only [compSet, mem_union, mem_upsetClosure, mem_downsetClosure]
  exact ⟨fun h ↦ h.elim (fun ⟨A, hA, hAX⟩ ↦ ⟨A, hA, Or.inl hAX⟩)
      (fun ⟨A, hA, hXA⟩ ↦ ⟨A, hA, Or.inr hXA⟩),
    fun ⟨A, hA, h⟩ ↦ h.elim (fun hAX ↦ Or.inl ⟨A, hA, hAX⟩) (fun hXA ↦ Or.inr ⟨A, hA, hXA⟩)⟩

/-- Definitional unfolding of `upsetClosure`. -/
lemma upsetClosure_def (ℱ : Finset (Finset α)) :
    upsetClosure ℱ = univ.filter fun X ↦ ∃ A ∈ ℱ, A ⊆ X :=
  rfl

/-- Definitional unfolding of `downsetClosure`. -/
lemma downsetClosure_def (ℱ : Finset (Finset α)) :
    downsetClosure ℱ = univ.filter fun X ↦ ∃ A ∈ ℱ, X ⊆ A :=
  rfl

/-- Definitional unfolding of `posetConvexHull`. -/
lemma posetConvexHull_def (ℱ : Finset (Finset α)) :
    posetConvexHull ℱ = upsetClosure ℱ ∩ downsetClosure ℱ :=
  rfl

/-- Definitional unfolding of `compSet`. -/
lemma compSet_def (ℱ : Finset (Finset α)) :
    compSet ℱ = upsetClosure ℱ ∪ downsetClosure ℱ :=
  rfl

/-- Definitional unfolding of `compNum`. -/
lemma compNum_def (ℱ : Finset (Finset α)) : compNum ℱ = #(compSet ℱ) := rfl

/-- Minimum comparability number $c(n, m)$ over all families $\mathcal{F} \subseteq
\mathcal{P}(\mathrm{Fin}\ n)$ of size $m$ (defined as $0$ if $m > 2^n$). -/
noncomputable def minCompNum (n m : ℕ) : ℕ :=
  if h : (univ.filter fun ℱ : Finset (Finset (Fin n)) ↦ #ℱ = m).Nonempty then
    (univ.filter fun ℱ : Finset (Finset (Fin n)) ↦ #ℱ = m).inf' h compNum
  else 0

/-- Definitional unfolding of `minCompNum`. -/
lemma minCompNum_def (n m : ℕ) :
    minCompNum n m =
      if h : (univ.filter fun ℱ : Finset (Finset (Fin n)) ↦ #ℱ = m).Nonempty then
        (univ.filter fun ℱ : Finset (Finset (Fin n)) ↦ #ℱ = m).inf' h compNum
      else 0 :=
  rfl

/-- For $m \le 2^n$, there exists a family $\mathcal{F} \subseteq \mathcal{P}(\mathrm{Fin}\ n)$
of cardinality $m$. -/
lemma exists_family_card_eq {n m : ℕ} (hm : m ≤ 2 ^ n) :
    ∃ ℱ : Finset (Finset (Fin n)), #ℱ = m := by
  have hcard : #(univ : Finset (Finset (Fin n))) = 2 ^ n := by
    simp [Fintype.card_finset]
  obtain ⟨ℱ, -, hℱ⟩ :=
    exists_subset_card_eq (s := (univ : Finset (Finset (Fin n)))) (hcard ▸ hm)
  exact ⟨ℱ, hℱ⟩

/-- Attainment of `minCompNum n m` whenever $m \le 2^n$. -/
lemma exists_compNum_eq_minCompNum {n m : ℕ} (hm : m ≤ 2 ^ n) :
    ∃ ℱ : Finset (Finset (Fin n)), #ℱ = m ∧ compNum ℱ = minCompNum n m := by
  have hne : (univ.filter fun ℱ : Finset (Finset (Fin n)) ↦ #ℱ = m).Nonempty := by
    obtain ⟨ℱ, hℱ⟩ := exists_family_card_eq hm
    exact ⟨ℱ, by simp [hℱ]⟩
  simp only [minCompNum_def, hne, ↓reduceDIte]
  obtain ⟨ℱ, hℱmem, hℱeq⟩ := exists_mem_eq_inf' hne compNum
  exact ⟨ℱ, (mem_filter.mp hℱmem).2, hℱeq.symm⟩

end ComparabilityDefs

end Papers.arxiv_2302_02516
