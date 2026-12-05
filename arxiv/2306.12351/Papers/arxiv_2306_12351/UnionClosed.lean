module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, "Progress on the union-closed
   conjecture and offsprings in winter 2022-2023", arXiv:2306.12351v1,
   https://arxiv.org/abs/2306.12351. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.UnionClosed
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.InformationTheory.Coding.SeparableCode.EntropyBound
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# The Union-Closed Sets Conjecture, Equivalent Formulations, and Gilmer's Entropy Criterion

This module formalizes Sections 1 and 2 (and the Section 5 observation on uniform union sampling)
of Stijn Cambie, *"Progress on the union-closed conjecture and offsprings in winter 2022-2023"*
(`arXiv:2306.12351v1`, `NAW.tex`, lines 57–175 and 250–254):

1. **Pairwise union family $\mathcal{F} \cup \mathcal{F}$ and contrapositive characterization**
   (`NAW.tex:66, 119–123`): `pairwiseUnion`, `subset_pairwiseUnion`, `card_le_card_pairwiseUnion`,
   `isUnionClosed_iff_pairwiseUnion_eq`, `isUnionClosed_iff_card_pairwiseUnion_eq`, and
   `not_isUnionClosed_iff_card_lt_card_pairwiseUnion`.
2. **Figure 1 union-closed family** (`\label{fig:UCfam}`, `NAW.tex:68–94`): `fig1Family`, its
   cardinality `7`, union-closure, element frequencies, and abundance.
3. **Parametric interval-extension family $\mathcal{F}_m$** (`NAW.tex:66, 103`): `initInterval`,
   `intervalExtensionFamily`, its union-closure, exact cardinality $2^m + m^2 - m$, element
   frequencies $2^{m-1} + m^2 - m$ for $i < m$ and $m^2 - i$ for $i \ge m$, and the characterization
   that for $m \ge 3$ exactly $m$ of the $m^2$ ground elements are abundant.
4. **Conjecture 1 (`\label{conj:UC}`, `NAW.tex:99–101`) and equivalent formulations**
   (`NAW.tex:104–109, 120–123`): `franklUnionClosedConjecture_iff_paper`,
   `franklUnionClosedConjecture_iff_contrapositive`,
   `franklUnionClosedConjecture_iff_contrapositive_pairwiseUnion`, the bitstring OR-closed
   equivalence `finsetEquivBitstring` with the $n = 4$ example $\{0011, 1100, 1111\}$, and the
   intersection-closed duality `franklUnionClosedConjecture_iff_intersectionClosed`.
5. **Base-2 Shannon entropy and Gilmer's entropy criterion** (`NAW.tex:125–131, 250–251`):
   using canonical `InformationTheory.pmfEntropyBase 2`, proves
   `pmfEntropyBase_two_eq_pmfShannonEntropyReal_div_log`, `pmfEntropyBase_two_eq_neg_sum_mul_logb`,
   `pmfEntropyBase_two_uniformOfFinset`, `pmfEntropyBase_two_le_logb_card_of_support_subset`,
   `pmfEntropyBase_two_eq_logb_card_iff_of_support_subset`,
   `card_lt_card_pairwiseUnion_of_logb_lt_entropy`, `not_isUnionClosed_of_logb_lt_entropy`, and
   `pmfUnion`.
6. **Example 3 (`NAW.tex:141–148`) and Section 5 non-uniformity observation (`NAW.tex:252–253`)**:
   `example3Family = {{0}, {1}}`, distribution of $A \cup B$ for independent uniform samples,
   $H(A) = 1 < 3/2 = H(A \cup B)$, and impossibility of obtaining the uniform distribution on
   $\mathcal{F} \cup \mathcal{F}$ as $A \cup B$ for independent $A, B$ supported on $\mathcal{F}$.
7. **Example 4 (`NAW.tex:151–166`) and Note (`NAW.tex:168–169`)**:
   `example4Family = \binom{[3]}{\le 2}` of size `7` with element frequency `3`, exact per-set and
   size-class probabilities and base-2 entropy of $A \cup B$, verification that
   $H(A \cup B) < H(A) = \log_2 7$, and `example5Family = \binom{[5]}{\le 3}` of size `26` with
   element frequency `11`, exact distribution of $A \cup B$, and proof that
   $H(A \cup B) < H(A) = \log_2 26$.
-/

public section

namespace Papers.arxiv_2306_12351

open Finset InformationTheory PaperLib.Finset PaperLib.InformationTheory
open scoped BigOperators ENNReal NNReal

/-! ### 1. Pairwise Union Family $\mathcal{F} \cup \mathcal{F}$ and Contrapositive Criterion -/

section PairwiseUnion

variable {α : Type*} [DecidableEq α]

/-- The pairwise union family
$\mathcal{F} \cup \mathcal{F} = \{A \cup B \mid A, B \in \mathcal{F}\}$ (`NAW.tex:66, 123`). -/
def pairwiseUnion (ℱ : Finset (Finset α)) : Finset (Finset α) :=
  ℱ.biUnion (fun A ↦ ℱ.image (A ∪ ·))

theorem pairwiseUnion_def (ℱ : Finset (Finset α)) :
    pairwiseUnion ℱ = ℱ.biUnion (fun A ↦ ℱ.image (A ∪ ·)) := by rfl

@[simp]
theorem mem_pairwiseUnion {ℱ : Finset (Finset α)} {C : Finset α} :
    C ∈ pairwiseUnion ℱ ↔ ∃ A ∈ ℱ, ∃ B ∈ ℱ, A ∪ B = C := by
  simp [pairwiseUnion_def]

@[simp]
theorem pairwiseUnion_empty : pairwiseUnion (∅ : Finset (Finset α)) = ∅ := by rfl

/-- Since $A \cup A = A$ for every set $A$, every family satisfies
$\mathcal{F} \subseteq \mathcal{F} \cup \mathcal{F}$ (`NAW.tex:123`). -/
theorem subset_pairwiseUnion (ℱ : Finset (Finset α)) : ℱ ⊆ pairwiseUnion ℱ := by
  intro A hA
  exact mem_pairwiseUnion.mpr ⟨A, hA, A, hA, union_idempotent A⟩

/-- The pairwise union family has cardinality at least that of $\mathcal{F}$ (`NAW.tex:123`). -/
theorem card_le_card_pairwiseUnion (ℱ : Finset (Finset α)) : #ℱ ≤ #(pairwiseUnion ℱ) :=
  card_le_card (subset_pairwiseUnion ℱ)

/-- A finite set family $\mathcal{F}$ is union-closed if and only if
$\mathcal{F} \cup \mathcal{F} = \mathcal{F}$ (`NAW.tex:66`). -/
theorem isUnionClosed_iff_pairwiseUnion_eq (ℱ : Finset (Finset α)) :
    IsUnionClosed ℱ ↔ pairwiseUnion ℱ = ℱ := by
  rw [isUnionClosed_iff, Subset.antisymm_iff, and_iff_left (subset_pairwiseUnion ℱ)]
  constructor
  · intro h C hC
    obtain ⟨A, hA, B, hB, rfl⟩ := mem_pairwiseUnion.mp hC
    exact h A hA B hB
  · intro h A hA B hB
    exact h (mem_pairwiseUnion.mpr ⟨A, hA, B, hB, rfl⟩)

/-- A finite set family $\mathcal{F}$ is union-closed if and only if
$|\mathcal{F} \cup \mathcal{F}| = |\mathcal{F}|$ (`NAW.tex:123`). -/
theorem isUnionClosed_iff_card_pairwiseUnion_eq (ℱ : Finset (Finset α)) :
    IsUnionClosed ℱ ↔ #(pairwiseUnion ℱ) = #ℱ := by
  rw [isUnionClosed_iff_pairwiseUnion_eq]
  exact ⟨fun h ↦ congrArg card h,
    fun h ↦ (eq_of_subset_of_card_le (subset_pairwiseUnion ℱ) h.le).symm⟩

/-- Contrapositive cardinality criterion: $\mathcal{F}$ is not union-closed if and only if
$|\mathcal{F}| < |\mathcal{F} \cup \mathcal{F}|$ (`NAW.tex:123`). -/
theorem not_isUnionClosed_iff_card_lt_card_pairwiseUnion (ℱ : Finset (Finset α)) :
    ¬ IsUnionClosed ℱ ↔ #ℱ < #(pairwiseUnion ℱ) := by
  rw [isUnionClosed_iff_card_pairwiseUnion_eq]
  have hle := card_le_card_pairwiseUnion ℱ
  omega

end PairwiseUnion

/-! ### 2. Figure 1 Union-Closed Family (`\label{fig:UCfam}`, `NAW.tex:68-94`) -/

section Fig1Family

/-- The 7-set union-closed family on $[4]$ depicted in Figure 1 (`\label{fig:UCfam}`,
`NAW.tex:68-94`), represented 0-indexed on `Fin 4` as
$\{\{0\}, \{1\}, \{0,1\}, \{0,2\}, \{1,2\}, \{0,1,2\}, \{0,1,2,3\}\}$. -/
def fig1Family : Finset (Finset (Fin 4)) :=
  {{0}, {1}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}, {0, 1, 2, 3}}

theorem fig1Family_def :
    fig1Family = ({{0}, {1}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}, {0, 1, 2, 3}} :
      Finset (Finset (Fin 4))) := by rfl

@[simp]
theorem card_fig1Family : #fig1Family = 7 := by decide

/-- The family in Figure 1 is union-closed (`NAW.tex:66, 68-94`). -/
theorem fig1Family_isUnionClosed : IsUnionClosed fig1Family := by
  rw [isUnionClosed_iff]; decide

@[simp]
theorem fig1Family_memberFreq_zero : memberFreq fig1Family 0 = 5 := by
  rw [memberFreq_def]; decide

@[simp]
theorem fig1Family_memberFreq_one : memberFreq fig1Family 1 = 5 := by
  rw [memberFreq_def]; decide

@[simp]
theorem fig1Family_memberFreq_two : memberFreq fig1Family 2 = 4 := by
  rw [memberFreq_def]; decide

@[simp]
theorem fig1Family_memberFreq_three : memberFreq fig1Family 3 = 1 := by
  rw [memberFreq_def]; decide

/-- The Figure 1 family has an abundant element (elements `0`, `1`, and `2` each appear in at least
$4 > 7/2$ of the $7$ sets). -/
theorem fig1Family_hasAbundantElement : HasAbundantElement fig1Family := by
  rw [hasAbundantElement_iff]
  refine ⟨0, by decide, ?_⟩
  rw [fig1Family_memberFreq_zero, card_fig1Family]
  decide

end Fig1Family

/-! ### 3. Parametric Family $\mathcal{F}_m$ (`NAW.tex:66, 103`) -/

section ParametricFamily

/-- The initial interval $[k] = \{i \in \mathrm{Fin}\ n \mid i < k\}$ inside $\mathrm{Fin}\ n$. -/
def initInterval (n k : ℕ) : Finset (Fin n) :=
  univ.filter (fun i : Fin n ↦ i.1 < k)

theorem initInterval_def (n k : ℕ) :
    initInterval n k = univ.filter (fun i : Fin n ↦ i.1 < k) := by rfl

@[simp]
theorem mem_initInterval {n k : ℕ} {i : Fin n} :
    i ∈ initInterval n k ↔ i.1 < k := by
  simp [initInterval_def]

theorem initInterval_mono {n : ℕ} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    initInterval n k₁ ⊆ initInterval n k₂ := by
  intro i hi
  rw [mem_initInterval] at hi ⊢
  exact lt_of_lt_of_le hi h

theorem initInterval_union_initInterval (n k₁ k₂ : ℕ) :
    initInterval n k₁ ∪ initInterval n k₂ = initInterval n (max k₁ k₂) := by
  ext i
  simp [lt_max_iff]

@[simp]
theorem card_initInterval {n k : ℕ} (hk : k ≤ n) : #(initInterval n k) = k := by
  let f : Fin k ↪ Fin n := Fin.castLEEmb hk
  have hEq : initInterval n k = univ.map f := by
    ext i
    simp only [mem_initInterval, mem_map, mem_univ, true_and]
    refine ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, ?_⟩
    rintro ⟨j, rfl⟩
    exact j.2
  rw [hEq, card_map, card_fin]

/-- The parametric family $\mathcal{F}_m = \{A \subseteq [m^2] \mid A \subseteq [m] \vee
(\exists k \in [m+1, m^2], A = [k])\}$ (`NAW.tex:66, 103`). -/
def intervalExtensionFamily (m : ℕ) : Finset (Finset (Fin (m ^ 2))) :=
  (initInterval (m ^ 2) m).powerset ∪ (Icc (m + 1) (m ^ 2)).image (initInterval (m ^ 2))

theorem intervalExtensionFamily_def (m : ℕ) :
    intervalExtensionFamily m =
      (initInterval (m ^ 2) m).powerset ∪ (Icc (m + 1) (m ^ 2)).image (initInterval (m ^ 2)) := by
  rfl

@[simp]
theorem mem_intervalExtensionFamily {m : ℕ} {A : Finset (Fin (m ^ 2))} :
    A ∈ intervalExtensionFamily m ↔
      A ⊆ initInterval (m ^ 2) m ∨
        ∃ k ∈ Icc (m + 1) (m ^ 2), initInterval (m ^ 2) k = A := by
  simp [intervalExtensionFamily_def]

/-- For every $m \in \mathbb{N}$, the parametric family $\mathcal{F}_m$ is union-closed
(`NAW.tex:66`). -/
theorem isUnionClosed_intervalExtensionFamily (m : ℕ) :
    IsUnionClosed (intervalExtensionFamily m) := by
  rw [isUnionClosed_iff]
  intro A hA B hB
  rw [mem_intervalExtensionFamily] at hA hB ⊢
  rcases hA with hA | ⟨k₁, hk₁, rfl⟩ <;> rcases hB with hB | ⟨k₂, hk₂, rfl⟩
  · exact Or.inl (union_subset hA hB)
  · rw [mem_Icc] at hk₂
    have hsub : A ⊆ initInterval (m ^ 2) k₂ :=
      hA.trans (initInterval_mono (by omega))
    exact Or.inr ⟨k₂, mem_Icc.mpr hk₂, (union_eq_right.mpr hsub).symm⟩
  · rw [mem_Icc] at hk₁
    have hsub : B ⊆ initInterval (m ^ 2) k₁ :=
      hB.trans (initInterval_mono (by omega))
    exact Or.inr ⟨k₁, mem_Icc.mpr hk₁, (union_eq_left.mpr hsub).symm⟩
  · rw [mem_Icc] at hk₁ hk₂
    rw [initInterval_union_initInterval]
    exact Or.inr ⟨max k₁ k₂, mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩

private lemma le_sq_self (m : ℕ) : m ≤ m ^ 2 := by
  rcases m with _ | m
  · simp
  · rw [sq]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos m)

private lemma disjoint_powerset_image_initInterval (m : ℕ) :
    Disjoint (initInterval (m ^ 2) m).powerset
      ((Icc (m + 1) (m ^ 2)).image (initInterval (m ^ 2))) := by
  rw [disjoint_left]
  intro A hA hB
  rw [mem_powerset] at hA
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hB
  rw [mem_Icc] at hk
  have hcard1 : #(initInterval (m ^ 2) k) ≤ #(initInterval (m ^ 2) m) := card_le_card hA
  rw [card_initInterval hk.2, card_initInterval (le_sq_self m)] at hcard1
  omega

private lemma injOn_initInterval_Icc (m : ℕ) :
    Set.InjOn (initInterval (m ^ 2)) (Icc (m + 1) (m ^ 2) : Set ℕ) := by
  intro k₁ hk₁ k₂ hk₂ hEq
  rw [mem_coe, mem_Icc] at hk₁ hk₂
  have hcard := congrArg card hEq
  rwa [card_initInterval hk₁.2, card_initInterval hk₂.2] at hcard

/-- For every $m \in \mathbb{N}$, the family $\mathcal{F}_m$ has cardinality $2^m + m^2 - m$,
consisting of $2^m$ subsets of $[m]$ and $m^2 - m$ initial intervals $[k]$ for $m + 1 \le k \le m^2$
(`NAW.tex:66`). -/
theorem card_intervalExtensionFamily (m : ℕ) :
    #(intervalExtensionFamily m) = 2 ^ m + m ^ 2 - m := by
  rw [intervalExtensionFamily_def, card_union_of_disjoint (disjoint_powerset_image_initInterval m),
    card_powerset, card_initInterval (le_sq_self m),
    card_image_of_injOn (injOn_initInterval_Icc m), Nat.card_Icc, Nat.add_sub_add_right,
    Nat.add_sub_assoc (le_sq_self m)]

private lemma card_powerset_filter_mem {α : Type*} [DecidableEq α] {S : Finset α} {x : α}
    (hx : x ∈ S) : #(S.powerset.filter (x ∈ ·)) = 2 ^ (#S - 1) := by
  have hEq : S.powerset.filter (x ∈ ·) = (S.erase x).powerset.image (insert x) := by
    ext A
    simp only [mem_filter, mem_powerset, mem_image]
    constructor
    · rintro ⟨hAS, hxA⟩
      exact ⟨A.erase x, erase_subset_erase x hAS, insert_erase hxA⟩
    · rintro ⟨B, hBS, rfl⟩
      exact ⟨insert_subset_iff.mpr ⟨hx, hBS.trans (erase_subset x S)⟩, mem_insert_self x B⟩
  have hinj : Set.InjOn (insert x) ((S.erase x).powerset : Set (Finset α)) := by
    intro B₁ hB₁ B₂ hB₂ hins
    rw [mem_coe, mem_powerset] at hB₁ hB₂
    have hxB₁ : x ∉ B₁ := fun h ↦ notMem_erase x S (hB₁ h)
    have hxB₂ : x ∉ B₂ := fun h ↦ notMem_erase x S (hB₂ h)
    simpa [erase_insert hxB₁, erase_insert hxB₂] using congrArg (·.erase x) hins
  rw [hEq, card_image_of_injOn hinj, card_powerset, card_erase_of_mem hx]

/-- Each element $i < m$ in $\mathcal{F}_m$ belongs to $2^{m-1} + m^2 - m$ sets
(`NAW.tex:66, 103`). -/
theorem memberFreq_intervalExtensionFamily_of_lt {m : ℕ} {i : Fin (m ^ 2)}
    (hi : i.1 < m) :
    memberFreq (intervalExtensionFamily m) i = 2 ^ (m - 1) + m ^ 2 - m := by
  rw [memberFreq_def, intervalExtensionFamily_def, filter_union,
    card_union_of_disjoint
      ((disjoint_powerset_image_initInterval m).mono (filter_subset _ _) (filter_subset _ _))]
  have hi_mem : i ∈ initInterval (m ^ 2) m := mem_initInterval.mpr hi
  rw [card_powerset_filter_mem hi_mem, card_initInterval (le_sq_self m)]
  have himg :
      (((Icc (m + 1) (m ^ 2)).image (initInterval (m ^ 2))).filter (i ∈ ·)) =
        (Icc (m + 1) (m ^ 2)).image (initInterval (m ^ 2)) := by
    rw [filter_eq_self]
    intro A hA
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hA
    rw [mem_Icc] at hk
    rw [mem_initInterval]
    omega
  rw [himg, card_image_of_injOn (injOn_initInterval_Icc m), Nat.card_Icc,
    Nat.add_sub_add_right, Nat.add_sub_assoc (le_sq_self m)]

/-- Every element $i < m$ is abundant in $\mathcal{F}_m$, since
$2(2^{m-1} + m^2 - m) = 2^m + 2(m^2 - m) \ge 2^m + m^2 - m$ (`NAW.tex:103`). -/
theorem card_le_two_mul_memberFreq_intervalExtensionFamily_of_lt {m : ℕ}
    {i : Fin (m ^ 2)} (hi : i.1 < m) :
    #(intervalExtensionFamily m) ≤ 2 * memberFreq (intervalExtensionFamily m) i := by
  rw [card_intervalExtensionFamily m, memberFreq_intervalExtensionFamily_of_lt hi]
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    rcases m with _ | m
    · omega
    · simp [pow_succ']
  have hle : m ≤ m ^ 2 := le_sq_self m
  omega

/-- Each element $i \ge m$ in $\mathcal{F}_m$ belongs to exactly $m^2 - i$ sets (namely the
intervals $[k]$ for $i + 1 \le k \le m^2$) (`NAW.tex:66, 103`). -/
theorem memberFreq_intervalExtensionFamily_of_ge {m : ℕ} {i : Fin (m ^ 2)} (hi : m ≤ i.1) :
    memberFreq (intervalExtensionFamily m) i = m ^ 2 - i.1 := by
  rw [memberFreq_def, intervalExtensionFamily_def, filter_union]
  have hpow_empty : ((initInterval (m ^ 2) m).powerset.filter (i ∈ ·)) = ∅ := by
    rw [filter_eq_empty_iff]
    intro A hA hiA
    have := mem_initInterval.mp (mem_powerset.mp hA hiA)
    omega
  have himg_eq :
      (((Icc (m + 1) (m ^ 2)).image (initInterval (m ^ 2))).filter (i ∈ ·)) =
        (Icc (i.1 + 1) (m ^ 2)).image (initInterval (m ^ 2)) := by
    ext A
    simp only [mem_filter, mem_image, mem_Icc]
    constructor
    · rintro ⟨⟨k, ⟨hk1, hk2⟩, rfl⟩, hiA⟩
      rw [mem_initInterval] at hiA
      exact ⟨k, ⟨by omega, hk2⟩, rfl⟩
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
      exact ⟨⟨k, ⟨by omega, hk2⟩, rfl⟩, mem_initInterval.mpr (by omega)⟩
  have hinj : Set.InjOn (initInterval (m ^ 2)) (Icc (i.1 + 1) (m ^ 2) : Set ℕ) := by
    refine (injOn_initInterval_Icc m).mono ?_
    intro k hk
    rw [mem_coe, mem_Icc] at hk ⊢
    exact ⟨by omega, hk.2⟩
  rw [hpow_empty, empty_union, himg_eq, card_image_of_injOn hinj, Nat.card_Icc]
  have hi2 := i.2
  omega

private lemma sq_sub_self_lt_two_pow {m : ℕ} (hm : 3 ≤ m) : m ^ 2 - m < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h3k : 3 * k ≤ k ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_right k hk
    have hstep : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

/-- For $m \ge 3$, no element $i \ge m$ is abundant in $\mathcal{F}_m$:
$2(m^2 - i) \le 2(m^2 - m) < 2^m + m^2 - m = |\mathcal{F}_m|$ (`NAW.tex:103`). -/
theorem two_mul_memberFreq_intervalExtensionFamily_lt_card_of_ge {m : ℕ} (hm : 3 ≤ m)
    {i : Fin (m ^ 2)} (hi : m ≤ i.1) :
    2 * memberFreq (intervalExtensionFamily m) i < #(intervalExtensionFamily m) := by
  rw [memberFreq_intervalExtensionFamily_of_ge hi, card_intervalExtensionFamily m]
  have hpow := sq_sub_self_lt_two_pow hm
  have hle : m ≤ m ^ 2 := le_sq_self m
  have hi2 := i.2
  omega

/-- For $m \ge 3$, the set of abundant elements of $\mathcal{F}_m$ in $\mathrm{Fin}(m^2)$ is
precisely the initial interval $[m]$ (`NAW.tex:103`). -/
theorem abundantElements_intervalExtensionFamily {m : ℕ} (hm : 3 ≤ m) :
    univ.filter (fun i : Fin (m ^ 2) ↦
      #(intervalExtensionFamily m) ≤ 2 * memberFreq (intervalExtensionFamily m) i) =
    initInterval (m ^ 2) m := by
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_initInterval]
  refine ⟨fun hle ↦ ?_, fun hlt ↦ card_le_two_mul_memberFreq_intervalExtensionFamily_of_lt hlt⟩
  by_contra hge
  exact (not_lt_of_ge hle)
    (two_mul_memberFreq_intervalExtensionFamily_lt_card_of_ge hm (not_lt.mp hge))

/-- For $m \ge 3$, exactly $m$ out of the $m^2$ ground-set elements of $\mathcal{F}_m$ are abundant,
a $1 / m$ fraction of the ground set (`NAW.tex:103`). -/
theorem card_abundantElements_intervalExtensionFamily {m : ℕ} (hm : 3 ≤ m) :
    #(univ.filter (fun i : Fin (m ^ 2) ↦
      #(intervalExtensionFamily m) ≤ 2 * memberFreq (intervalExtensionFamily m) i)) = m := by
  rw [abundantElements_intervalExtensionFamily hm, card_initInterval (le_sq_self m)]

end ParametricFamily

/-! ### 4. Conjecture 1 (`\label{conj:UC}`, `NAW.tex:99-101`) & Equivalent Formulations -/

section ConjectureFormulations

private lemma exists_nonempty_mem_iff_nonempty_and_ne_singleton_empty {α : Type*}
    (ℱ : Finset (Finset α)) :
    (∃ A ∈ ℱ, A.Nonempty) ↔ ℱ.Nonempty ∧ ℱ ≠ {∅} := by
  constructor
  · rintro ⟨A, hA, hAne⟩
    refine ⟨⟨A, hA⟩, fun hEq ↦ hAne.ne_empty ?_⟩
    exact mem_singleton.mp (hEq ▸ hA)
  · rintro ⟨⟨A₀, hA₀⟩, hne⟩
    by_contra! hall
    apply hne
    ext A
    simp only [mem_singleton]
    exact ⟨fun hA ↦ hall A hA, fun hEq ↦ hEq ▸ (hall A₀ hA₀ ▸ hA₀)⟩

/-- Equivalence between `Finset.FranklUnionClosedConjecture` and Conjecture 1 (`\label{conj:UC}`,
`NAW.tex:99-101`): every nonempty union-closed family $\mathcal{F} \neq \{\emptyset\}$ on $[n]$ has
an element $i \in [n]$ contained in at least half of the sets of $\mathcal{F}$. -/
theorem franklUnionClosedConjecture_iff_paper :
    FranklUnionClosedConjecture ↔
      ∀ (n : ℕ) (ℱ : Finset (Finset (Fin n))),
        ℱ.Nonempty → ℱ ≠ {∅} → IsUnionClosed ℱ → ∃ i : Fin n, #ℱ ≤ 2 * memberFreq ℱ i := by
  rw [franklUnionClosedConjecture_iff]
  refine forall_congr' fun n ↦ forall_congr' fun ℱ ↦ ?_
  rw [exists_nonempty_mem_iff_nonempty_and_ne_singleton_empty]
  constructor
  · intro h hne hne_emp huc
    exact (hasAbundantElement_iff_exists hne).mp (h huc ⟨hne, hne_emp⟩)
  · intro h huc ⟨hne, hne_emp⟩
    exact (hasAbundantElement_iff_exists hne).mpr (h hne hne_emp huc)

/-- Gilmer's contrapositive formulation of Conjecture 1 (`NAW.tex:120-122`): if a nonempty family
$\mathcal{F} \neq \{\emptyset\}$ on $[n]$ has no element appearing in at least half of the sets of
$\mathcal{F}$, then $\mathcal{F}$ is not union-closed. -/
theorem franklUnionClosedConjecture_iff_contrapositive :
    FranklUnionClosedConjecture ↔
      ∀ (n : ℕ) (ℱ : Finset (Finset (Fin n))),
        ℱ.Nonempty → ℱ ≠ {∅} →
          (∀ i : Fin n, 2 * memberFreq ℱ i < #ℱ) → ¬ IsUnionClosed ℱ := by
  rw [franklUnionClosedConjecture_iff_paper]
  refine forall_congr' fun n ↦ forall_congr' fun ℱ ↦ ?_
  constructor
  · intro h hne hne_emp hall huc
    obtain ⟨i, hi⟩ := h hne hne_emp huc
    exact not_lt_of_ge hi (hall i)
  · intro h hne hne_emp huc
    by_contra! hall
    exact h hne hne_emp hall huc

/-- Gilmer's contrapositive pairwise-union formulation of Conjecture 1 (`NAW.tex:120-123`): if a
nonempty family $\mathcal{F} \neq \{\emptyset\}$ on $[n]$ has no element appearing in at least half
of the sets of $\mathcal{F}$, then $|\mathcal{F}| < |\mathcal{F} \cup \mathcal{F}|$. -/
theorem franklUnionClosedConjecture_iff_contrapositive_pairwiseUnion :
    FranklUnionClosedConjecture ↔
      ∀ (n : ℕ) (ℱ : Finset (Finset (Fin n))),
        ℱ.Nonempty → ℱ ≠ {∅} →
          (∀ i : Fin n, 2 * memberFreq ℱ i < #ℱ) → #ℱ < #(pairwiseUnion ℱ) := by
  rw [franklUnionClosedConjecture_iff_contrapositive]
  refine forall_congr' fun n ↦ forall_congr' fun ℱ ↦ ?_
  simp_rw [not_isUnionClosed_iff_card_lt_card_pairwiseUnion]

/-- Canonical equivalence between subsets of $\mathrm{Fin}\ n$ and bitstrings in
$\{0, 1\}^n = (\mathrm{Fin}\ n \to \mathrm{Bool})$ (`NAW.tex:107`). -/
def finsetEquivBitstring (n : ℕ) : Finset (Fin n) ≃ (Fin n → Bool) where
  toFun A i := decide (i ∈ A)
  invFun v := univ.filter (fun i ↦ v i = true)
  left_inv A := by ext i; simp
  right_inv v := by funext i; simp

@[simp]
theorem finsetEquivBitstring_apply (n : ℕ) (A : Finset (Fin n)) (i : Fin n) :
    finsetEquivBitstring n A i = decide (i ∈ A) := by rfl

@[simp]
theorem finsetEquivBitstring_symm_apply (n : ℕ) (v : Fin n → Bool) :
    (finsetEquivBitstring n).symm v = univ.filter (fun i ↦ v i = true) := by rfl

/-- Under `finsetEquivBitstring`, set union $A \cup B$ corresponds to coordinatewise Boolean `OR`
(`NAW.tex:107`). -/
theorem finsetEquivBitstring_union (n : ℕ) (A B : Finset (Fin n)) :
    finsetEquivBitstring n (A ∪ B) =
      fun i ↦ (finsetEquivBitstring n A i || finsetEquivBitstring n B i) := by
  funext i
  simp [Bool.decide_or]

/-- A family of bitstrings in $\{0, 1\}^n$ is closed under coordinatewise `OR` (`NAW.tex:107`). -/
def IsOrClosed {n : ℕ} (𝒢 : Finset (Fin n → Bool)) : Prop :=
  ∀ u ∈ 𝒢, ∀ v ∈ 𝒢, (fun i ↦ (u i || v i)) ∈ 𝒢

theorem isOrClosed_def {n : ℕ} (𝒢 : Finset (Fin n → Bool)) :
    IsOrClosed 𝒢 = (∀ u ∈ 𝒢, ∀ v ∈ 𝒢, (fun i ↦ (u i || v i)) ∈ 𝒢) := by rfl

@[simp]
theorem isOrClosed_iff {n : ℕ} {𝒢 : Finset (Fin n → Bool)} :
    IsOrClosed 𝒢 ↔ ∀ u ∈ 𝒢, ∀ v ∈ 𝒢, (fun i ↦ (u i || v i)) ∈ 𝒢 := Iff.rfl

/-- A set family $\mathcal{F}$ on $\mathrm{Fin}\ n$ is union-closed if and only if its corresponding
bitstring family in $\{0, 1\}^n$ is closed under coordinatewise `OR` (`NAW.tex:107`). -/
theorem isUnionClosed_iff_isOrClosed_map {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    IsUnionClosed ℱ ↔ IsOrClosed (ℱ.map (finsetEquivBitstring n).toEmbedding) := by
  rw [isUnionClosed_iff, isOrClosed_iff]
  constructor
  · intro h u hu v hv
    obtain ⟨A, hA, rfl⟩ := mem_map.mp hu
    obtain ⟨B, hB, rfl⟩ := mem_map.mp hv
    change (fun i ↦ (finsetEquivBitstring n A i || finsetEquivBitstring n B i)) ∈ _
    rw [← finsetEquivBitstring_union]
    exact mem_map_of_mem _ (h A hA B hB)
  · intro h A hA B hB
    have hmem := h (finsetEquivBitstring n A) (mem_map_of_mem _ hA)
      (finsetEquivBitstring n B) (mem_map_of_mem _ hB)
    rw [← finsetEquivBitstring_union] at hmem
    exact (mem_map' _).mp hmem

/-- The concrete bitstring example $\{0011, 1100, 1111\}$ for $n = 4$ (`NAW.tex:107`), represented
via `finsetEquivBitstring 4` on `{{2, 3}, {0, 1}, {0, 1, 2, 3}}`. -/
def exampleBitstringFamily : Finset (Fin 4 → Bool) :=
  ({{2, 3}, {0, 1}, {0, 1, 2, 3}} : Finset (Finset (Fin 4))).map
    (finsetEquivBitstring 4).toEmbedding

theorem exampleBitstringFamily_def :
    exampleBitstringFamily =
      ({{2, 3}, {0, 1}, {0, 1, 2, 3}} : Finset (Finset (Fin 4))).map
        (finsetEquivBitstring 4).toEmbedding := by rfl

/-- In the $n = 4$ bitstring example $\{0011, 1100, 1111\}$, the elementwise `OR` of $0011$ and
$1100$ equals $1111$ (`NAW.tex:107`). -/
theorem exampleBitstring_or_eq :
    (fun i : Fin 4 ↦
      (finsetEquivBitstring 4 ({2, 3} : Finset (Fin 4)) i ||
        finsetEquivBitstring 4 ({0, 1} : Finset (Fin 4)) i)) =
      finsetEquivBitstring 4 ({0, 1, 2, 3} : Finset (Fin 4)) := by
  rw [← finsetEquivBitstring_union]
  decide

/-- The bitstring family $\{0011, 1100, 1111\}$ is closed under coordinatewise `OR`
(`NAW.tex:107`). -/
theorem isOrClosed_exampleBitstringFamily : IsOrClosed exampleBitstringFamily := by
  rw [exampleBitstringFamily_def, ← isUnionClosed_iff_isOrClosed_map, isUnionClosed_iff]
  decide

/-- The Intersection-Closed Sets Conjecture formulation obtained by taking set complements
(`NAW.tex:109`). -/
theorem franklUnionClosedConjecture_iff_intersectionClosed :
    FranklUnionClosedConjecture ↔
      ∀ (n : ℕ) (𝒢 : Finset (Finset (Fin n))),
        InfClosed (𝒢 : Set (Finset (Fin n))) →
          (∃ B ∈ 𝒢, B ≠ univ) → ∃ i : Fin n, 2 * memberFreq 𝒢 i ≤ #𝒢 :=
  PaperLib.Finset.franklUnionClosedConjecture_iff_infClosed

end ConjectureFormulations

/-! ### 5. Base-2 Shannon Entropy & Gilmer's Criterion (`NAW.tex:125-131, 250-251`) -/

section EntropyCriterion

/-- Base-2 Shannon entropy agrees with natural-log Shannon entropy divided by $\ln 2$
(`NAW.tex:128`). -/
theorem pmfEntropyBase_two_eq_pmfShannonEntropyReal_div_log {α : Type*} [Fintype α]
    (p : PMF α) :
    pmfEntropyBase 2 p = pmfShannonEntropyReal p / Real.log 2 := by
  rw [pmfEntropyBase_def, pmfShannonEntropyReal_def, Nat.cast_ofNat]

/-- Explicit base-2 formula $H(p) = -\sum_{x} p(x) \log_2 p(x)$ (`NAW.tex:128`). -/
theorem pmfEntropyBase_two_eq_neg_sum_mul_logb {α : Type*} [Fintype α] (p : PMF α) :
    pmfEntropyBase 2 p = -∑ x : α, (p x).toReal * Real.logb 2 (p x).toReal := by
  rw [pmfEntropyBase_def, Nat.cast_ofNat, sum_div, ← sum_neg_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [Real.negMulLog_def, Real.logb]
  ring

/-- When sampling uniformly at random from a nonempty finite set $S$, the base-2 Shannon entropy
equals $\log_2 |S|$ (`NAW.tex:129`). -/
theorem pmfEntropyBase_two_uniformOfFinset {α : Type*} [Fintype α] {S : Finset α}
    (hS : S.Nonempty) :
    pmfEntropyBase 2 (PaperLib.PMF.uniformOfFinset S hS) = Real.logb 2 #S := by
  rw [pmfEntropyBase_two_eq_pmfShannonEntropyReal_div_log,
    pmfShannonEntropyReal_uniformOfFinset hS, Real.logb]

private lemma pmfCrossEntropy_uniformOfFinset {α : Type*} [Finite α] {p : PMF α}
    {S : Finset α} (hS : S.Nonempty) (hsupp : p.support ⊆ (S : Set α)) :
    pmfCrossEntropy p (PaperLib.PMF.uniformOfFinset S hS) = ENNReal.ofReal (Real.log #S) := by
  let _ : Fintype α := Fintype.ofFinite α
  have hsub : p.support ⊆ (PaperLib.PMF.uniformOfFinset S hS).support := by
    rwa [PaperLib.PMF.uniformOfFinset_support hS]
  rw [pmfCrossEntropy_fintype hsub]
  congr 1
  have hterm : ∀ x : α,
      -(p x).toReal * Real.log (PaperLib.PMF.uniformOfFinset S hS x).toReal =
        (p x).toReal * Real.log #S := fun x ↦ by
    by_cases hpx : p x = 0
    · simp [hpx]
    · have hxS : x ∈ S := hsupp ((p.mem_support_iff x).2 hpx)
      simp [hxS, Real.log_inv]
  simp_rw [hterm, ← sum_mul, p.sum_toReal_eq_one, one_mul]

/-- Any random variable taking values in a nonempty finite set $S$ has base-2 Shannon entropy at
most $\log_2 |S|$ (`NAW.tex:129, 251`). -/
theorem pmfEntropyBase_two_le_logb_card_of_support_subset {α : Type*} [Fintype α] (p : PMF α)
    {S : Finset α} (hS : S.Nonempty) (hsupp : p.support ⊆ (S : Set α)) :
    pmfEntropyBase 2 p ≤ Real.logb 2 #S := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [pmfEntropyBase_two_eq_pmfShannonEntropyReal_div_log, Real.logb,
    div_le_div_iff_of_pos_right hlog2]
  have hle := pmfShannonEntropy_le_pmfCrossEntropy p (PaperLib.PMF.uniformOfFinset S hS)
  rw [pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal,
    pmfCrossEntropy_uniformOfFinset hS hsupp] at hle
  exact (ENNReal.ofReal_le_ofReal_iff
    (Real.log_nonneg (Nat.one_le_cast.mpr hS.card_pos))).mp hle

/-- For a probability distribution $p$ supported on a nonempty finite set $S$, the base-2 Shannon
entropy attains $\log_2 |S|$ if and only if $p$ is the uniform distribution on $S$
(`NAW.tex:129, 251`). -/
theorem pmfEntropyBase_two_eq_logb_card_iff_of_support_subset {α : Type*} [Fintype α]
    (p : PMF α) {S : Finset α} (hS : S.Nonempty) (hsupp : p.support ⊆ (S : Set α)) :
    pmfEntropyBase 2 p = Real.logb 2 #S ↔ p = PaperLib.PMF.uniformOfFinset S hS := by
  refine ⟨fun hEq ↦ ?_, fun h ↦ h ▸ pmfEntropyBase_two_uniformOfFinset hS⟩
  have hlog2 : (Real.log 2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [pmfEntropyBase_two_eq_pmfShannonEntropyReal_div_log, Real.logb,
    div_left_inj₀ hlog2] at hEq
  have hp_fin : pmfShannonEntropy p ≠ ∞ :=
    pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal p ▸ ENNReal.ofReal_ne_top
  refine (pmfCrossEntropy_eq_pmfShannonEntropy_iff hp_fin).mp ?_
  rw [pmfCrossEntropy_uniformOfFinset hS hsupp,
    pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal, hEq]

/-- **Gilmer's Entropy Criterion** (`NAW.tex:130`): if one can sample from
$\mathcal{F} \cup \mathcal{F}$ with base-2 Shannon entropy strictly greater than
$\log_2 |\mathcal{F}|$, then $|\mathcal{F}| < |\mathcal{F} \cup \mathcal{F}|$. -/
theorem card_lt_card_pairwiseUnion_of_logb_lt_entropy {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} (hℱ : ℱ.Nonempty) (p : PMF (Finset α))
    (hsupp : p.support ⊆ (pairwiseUnion ℱ : Set (Finset α)))
    (hent : Real.logb 2 #ℱ < pmfEntropyBase 2 p) :
    #ℱ < #(pairwiseUnion ℱ) := by
  have hpw_ne : (pairwiseUnion ℱ).Nonempty := hℱ.mono (subset_pairwiseUnion ℱ)
  have hle : pmfEntropyBase 2 p ≤ Real.logb 2 #(pairwiseUnion ℱ) :=
    pmfEntropyBase_two_le_logb_card_of_support_subset p hpw_ne hsupp
  have hlog_lt : Real.logb 2 (#ℱ : ℝ) < Real.logb 2 (#(pairwiseUnion ℱ) : ℝ) := hent.trans_le hle
  by_contra! hge
  have hlog_le : Real.logb 2 (#(pairwiseUnion ℱ) : ℝ) ≤ Real.logb 2 (#ℱ : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr hpw_ne.card_pos)
      (by exact_mod_cast hge)
  linarith

/-- **Gilmer's Entropy Criterion for Non-Union-Closure** (`NAW.tex:130-131`): if a probability
distribution $p$ supported on $\mathcal{F} \cup \mathcal{F}$ has base-2 entropy strictly exceeding
$\log_2 |\mathcal{F}|$, then $\mathcal{F}$ is not union-closed. -/
theorem not_isUnionClosed_of_logb_lt_entropy {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} (hℱ : ℱ.Nonempty) (p : PMF (Finset α))
    (hsupp : p.support ⊆ (pairwiseUnion ℱ : Set (Finset α)))
    (hent : Real.logb 2 #ℱ < pmfEntropyBase 2 p) :
    ¬ IsUnionClosed ℱ :=
  (not_isUnionClosed_iff_card_lt_card_pairwiseUnion ℱ).mpr
    (card_lt_card_pairwiseUnion_of_logb_lt_entropy hℱ p hsupp hent)

/-- The distribution of $A \cup B$ for independent random sets $A \sim p$ and $B \sim q$
(`NAW.tex:136, 144-145`). -/
noncomputable def pmfUnion {α : Type*} [DecidableEq α] (p q : PMF (Finset α)) : PMF (Finset α) :=
  p.bind (fun A ↦ q.map (A ∪ ·))

theorem pmfUnion_def {α : Type*} [DecidableEq α] (p q : PMF (Finset α)) :
    pmfUnion p q = p.bind (fun A ↦ q.map (A ∪ ·)) := by rfl

/-- Pointwise real probability mass of `pmfUnion p q` at $C \subseteq \alpha$:
$\Pr(A \cup B = C) = \sum_{A, B} \mathbf{1}_{A \cup B = C} p(A) q(B)$ (`NAW.tex:145, 155-160`). -/
theorem pmfUnion_apply {α : Type*} [Fintype α] [DecidableEq α] (p q : PMF (Finset α))
    (C : Finset α) :
    (pmfUnion p q C).toReal =
      ∑ A : Finset α, ∑ B : Finset α,
        if A ∪ B = C then (p A).toReal * (q B).toReal else 0 := by
  have hEq : pmfUnion p q C =
      ∑ A : Finset α, ∑ B : Finset α, if A ∪ B = C then p A * q B else 0 := by
    rw [pmfUnion_def, PMF.bind_apply, tsum_fintype]
    refine sum_congr rfl fun A _ ↦ ?_
    rw [PMF.map_apply, tsum_fintype, mul_sum]
    refine sum_congr rfl fun B _ ↦ ?_
    by_cases hAB : A ∪ B = C
    · simp [hAB]
    · simp [hAB, Ne.symm hAB]
  rw [hEq, ENNReal.toReal_sum (fun A _ ↦ ENNReal.sum_ne_top.mpr fun B _ ↦ by
    split_ifs <;> [exact ENNReal.mul_ne_top (p.apply_ne_top A) (q.apply_ne_top B);
      exact ENNReal.zero_ne_top])]
  refine sum_congr rfl fun A _ ↦ ?_
  rw [ENNReal.toReal_sum (fun B _ ↦ by
    split_ifs <;> [exact ENNReal.mul_ne_top (p.apply_ne_top A) (q.apply_ne_top B);
      exact ENNReal.zero_ne_top])]
  refine sum_congr rfl fun B _ ↦ ?_
  split_ifs <;> [exact ENNReal.toReal_mul; exact ENNReal.toReal_zero]

/-- If $p$ and $q$ are supported on $\mathcal{F}$, then `pmfUnion p q` is supported on
$\mathcal{F} \cup \mathcal{F}$ (`NAW.tex:130, 144-145`). -/
theorem support_pmfUnion_subset_pairwiseUnion {α : Type*} [DecidableEq α]
    {p q : PMF (Finset α)} {ℱ : Finset (Finset α)}
    (hp : p.support ⊆ (ℱ : Set (Finset α))) (hq : q.support ⊆ (ℱ : Set (Finset α))) :
    (pmfUnion p q).support ⊆ (pairwiseUnion ℱ : Set (Finset α)) := by
  intro C hC
  rw [pmfUnion_def, PMF.mem_support_bind_iff] at hC
  obtain ⟨A, hAp, hCA⟩ := hC
  rw [PMF.mem_support_map_iff] at hCA
  obtain ⟨B, hBq, rfl⟩ := hCA
  exact mem_coe.mpr (mem_pairwiseUnion.mpr ⟨A, hp hAp, B, hq hBq, rfl⟩)

/-- For i.i.d. uniform samples $A, B \sim \mathrm{Unif}(\mathcal{F})$, the probability
$\Pr(A \cup B = C)$ equals $|\{(A, B) \in \mathcal{F}^2 \mid A \cup B = C\}| / |\mathcal{F}|^2$
(`NAW.tex:144-145, 153-160`). -/
theorem pmfUnion_uniformOfFinset_apply {α : Type*} [Finite α] [DecidableEq α]
    {ℱ : Finset (Finset α)} (hℱ : ℱ.Nonempty) (C : Finset α) :
    (pmfUnion (PaperLib.PMF.uniformOfFinset ℱ hℱ) (PaperLib.PMF.uniformOfFinset ℱ hℱ) C).toReal =
      (#((ℱ ×ˢ ℱ).filter (fun p ↦ p.1 ∪ p.2 = C)) : ℝ) / (#ℱ : ℝ) ^ 2 := by
  let _ : Fintype α := Fintype.ofFinite α
  rw [pmfUnion_apply]
  have houter :
      (∑ A : Finset α, ∑ B : Finset α,
        if A ∪ B = C then
          (PaperLib.PMF.uniformOfFinset ℱ hℱ A).toReal *
            (PaperLib.PMF.uniformOfFinset ℱ hℱ B).toReal
        else 0) =
      ∑ A ∈ ℱ, ∑ B ∈ ℱ, if A ∪ B = C then ((#ℱ : ℝ)⁻¹ * (#ℱ : ℝ)⁻¹) else 0 := by
    rw [← sum_subset (subset_univ ℱ)]
    · refine sum_congr rfl fun A hA ↦ ?_
      rw [← sum_subset (subset_univ ℱ)]
      · refine sum_congr rfl fun B hB ↦ ?_
        simp [hA, hB]
      · intro B _ hB
        simp [hB]
    · intro A _ hA
      exact sum_eq_zero fun B _ ↦ by simp [hA]
  rw [houter, ← sum_product', ← sum_filter, sum_const, nsmul_eq_mul, sq, div_eq_mul_inv,
    mul_inv]

end EntropyCriterion

/-! ### 6. Example 3 (`NAW.tex:141-148`) & Section 5 Observation (`NAW.tex:252-253`) -/

section Example3

/-- The 2-singleton family $\mathcal{F} = \{\{1\}, \{2\}\}$ of Example 3 (`NAW.tex:142, 252`),
represented 0-indexed on `Fin 2` as `{{0}, {1}}`. -/
def example3Family : Finset (Finset (Fin 2)) := {{0}, {1}}

theorem example3Family_def : example3Family = ({{0}, {1}} : Finset (Finset (Fin 2))) := by rfl

theorem example3Family_nonempty : example3Family.Nonempty := ⟨{0}, by decide⟩

@[simp]
theorem card_example3Family : #example3Family = 2 := by decide

/-- For $\mathcal{F} = \{\{0\}, \{1\}\}$,
$\mathcal{F} \cup \mathcal{F} = \{\{0\}, \{1\}, \{0, 1\}\}$ (`NAW.tex:142-143`). -/
theorem pairwiseUnion_example3Family :
    pairwiseUnion example3Family = {{0}, {1}, {0, 1}} := by decide

@[simp]
theorem card_pairwiseUnion_example3Family : #(pairwiseUnion example3Family) = 3 := by decide

/-- Uniform distribution over `example3Family = {{0}, {1}}` (`NAW.tex:144`). -/
noncomputable def example3UniformPMF : PMF (Finset (Fin 2)) :=
  PaperLib.PMF.uniformOfFinset example3Family example3Family_nonempty

theorem example3UniformPMF_def :
    example3UniformPMF =
      PaperLib.PMF.uniformOfFinset example3Family example3Family_nonempty := by rfl

private lemma card_filter_union_example3_zero :
    #((example3Family ×ˢ example3Family).filter (fun p ↦ p.1 ∪ p.2 = {0})) = 1 := by decide

private lemma card_filter_union_example3_one :
    #((example3Family ×ˢ example3Family).filter (fun p ↦ p.1 ∪ p.2 = {1})) = 1 := by decide

private lemma card_filter_union_example3_pair :
    #((example3Family ×ˢ example3Family).filter (fun p ↦ p.1 ∪ p.2 = {0, 1})) = 2 := by decide

private lemma card_filter_union_example3_empty :
    #((example3Family ×ˢ example3Family).filter (fun p ↦ p.1 ∪ p.2 = ∅)) = 0 := by decide

/-- In Example 3, $\Pr(A \cup B = \{0\}) = 1 / 4$ (`NAW.tex:145`). -/
theorem pmfUnion_example3UniformPMF_singleton_zero :
    (pmfUnion example3UniformPMF example3UniformPMF {0}).toReal = 1 / 4 := by
  rw [example3UniformPMF_def, pmfUnion_uniformOfFinset_apply, card_filter_union_example3_zero,
    card_example3Family]
  norm_num

/-- In Example 3, $\Pr(A \cup B = \{1\}) = 1 / 4$ (`NAW.tex:145`). -/
theorem pmfUnion_example3UniformPMF_singleton_one :
    (pmfUnion example3UniformPMF example3UniformPMF {1}).toReal = 1 / 4 := by
  rw [example3UniformPMF_def, pmfUnion_uniformOfFinset_apply, card_filter_union_example3_one,
    card_example3Family]
  norm_num

/-- In Example 3, $\Pr(A \cup B = \{0, 1\}) = 1 / 2$ (`NAW.tex:145`). -/
theorem pmfUnion_example3UniformPMF_pair :
    (pmfUnion example3UniformPMF example3UniformPMF {0, 1}).toReal = 1 / 2 := by
  rw [example3UniformPMF_def, pmfUnion_uniformOfFinset_apply, card_filter_union_example3_pair,
    card_example3Family]
  norm_num

/-- In Example 3, $\Pr(A \cup B = \emptyset) = 0$ (`NAW.tex:145`). -/
theorem pmfUnion_example3UniformPMF_empty :
    (pmfUnion example3UniformPMF example3UniformPMF ∅).toReal = 0 := by
  rw [example3UniformPMF_def, pmfUnion_uniformOfFinset_apply, card_filter_union_example3_empty,
    card_example3Family]
  norm_num

/-- In Example 3, $H(A) = 1$ (`NAW.tex:146`). -/
theorem pmfEntropyBase_two_example3UniformPMF :
    pmfEntropyBase 2 example3UniformPMF = 1 := by
  rw [example3UniformPMF_def, pmfEntropyBase_two_uniformOfFinset, card_example3Family,
    Nat.cast_ofNat]
  exact Real.logb_self_eq_one (by norm_num)

private lemma univ_finset_fin_two :
    (univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide

private lemma sum_finset_fin_two (f : Finset (Fin 2) → ℝ) :
    ∑ A : Finset (Fin 2), f A = f ∅ + f {0} + f {1} + f {0, 1} := by
  rw [univ_finset_fin_two, sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton]
  ring

/-- In Example 3, $H(A \cup B) = 2 \cdot \frac{1}{4} \log_2 4 + \frac{1}{2} \log_2 2 = \frac{3}{2}$
(`NAW.tex:146`). -/
theorem pmfEntropyBase_two_pmfUnion_example3UniformPMF :
    pmfEntropyBase 2 (pmfUnion example3UniformPMF example3UniformPMF) = 3 / 2 := by
  rw [pmfEntropyBase_two_eq_neg_sum_mul_logb, sum_finset_fin_two,
    pmfUnion_example3UniformPMF_empty, pmfUnion_example3UniformPMF_singleton_zero,
    pmfUnion_example3UniformPMF_singleton_one, pmfUnion_example3UniformPMF_pair]
  have hlog4 : Real.logb 2 (1 / 4 : ℝ) = -2 := by
    rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ))⁻¹ by norm_num, Real.logb_inv, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hlog2 : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
  rw [hlog4, hlog2]
  norm_num

/-- In Example 3, $\log_2 |\mathcal{F}| = 1 < 3 / 2 = H(A \cup B)$ (`NAW.tex:147`). -/
theorem logb_card_example3Family_lt_pmfEntropyBase_two :
    Real.logb 2 #example3Family <
      pmfEntropyBase 2 (pmfUnion example3UniformPMF example3UniformPMF) := by
  rw [card_example3Family, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num),
    pmfEntropyBase_two_pmfUnion_example3UniformPMF]
  norm_num

/-- Gilmer's entropy method certifies that `example3Family = {{0}, {1}}` is not union-closed
(`NAW.tex:147`). -/
theorem not_isUnionClosed_example3Family : ¬ IsUnionClosed example3Family := by
  have hsupp : (pmfUnion example3UniformPMF example3UniformPMF).support ⊆
      (pairwiseUnion example3Family : Set (Finset (Fin 2))) := by
    refine support_pmfUnion_subset_pairwiseUnion ?_ ?_ <;>
      rw [example3UniformPMF_def, PaperLib.PMF.uniformOfFinset_support]
  exact not_isUnionClosed_of_logb_lt_entropy example3Family_nonempty
    (pmfUnion example3UniformPMF example3UniformPMF) hsupp
    logb_card_example3Family_lt_pmfEntropyBase_two

/-- **Section 5 Observation** (`NAW.tex:252-253`): for $\mathcal{F} = \{\{1\}, \{2\}\}$, there is no
strategy to choose two independent random variables $A, B$ sampling sets from $\mathcal{F}$ such
that $A \cup B$ is uniformly distributed on
$\mathcal{F} \cup \mathcal{F} = \{\{1\}, \{2\}, \{1, 2\}\}$. -/
theorem no_pmfUnion_eq_uniform_pairwiseUnion_example3Family :
    ¬ ∃ p q : PMF (Finset (Fin 2)),
      p.support ⊆ (example3Family : Set (Finset (Fin 2))) ∧
        q.support ⊆ (example3Family : Set (Finset (Fin 2))) ∧
        pmfUnion p q =
          PaperLib.PMF.uniformOfFinset (pairwiseUnion example3Family)
            (example3Family_nonempty.mono (subset_pairwiseUnion example3Family)) := by
  rintro ⟨p, q, hp, hq, hEq⟩
  have hp_out : ∀ A : Finset (Fin 2), A ∉ example3Family → (p A).toReal = 0 := fun A hA ↦ by
    have h0 : p A = 0 := by
      by_contra hne
      exact hA (hp ((p.mem_support_iff A).2 hne))
    simp [h0]
  have hq_out : ∀ A : Finset (Fin 2), A ∉ example3Family → (q A).toReal = 0 := fun A hA ↦ by
    have h0 : q A = 0 := by
      by_contra hne
      exact hA (hq ((q.mem_support_iff A).2 hne))
    simp [h0]
  have hp0 : (p ∅).toReal = 0 := hp_out ∅ (by decide)
  have hp12 : (p {0, 1}).toReal = 0 := hp_out {0, 1} (by decide)
  have hq0 : (q ∅).toReal = 0 := hq_out ∅ (by decide)
  have hq12 : (q {0, 1}).toReal = 0 := hq_out {0, 1} (by decide)
  have hpsum : (p {0}).toReal + (p {1}).toReal = 1 := by
    have hs := p.sum_toReal_eq_one
    rw [sum_finset_fin_two, hp0, hp12] at hs
    linarith
  have hqsum : (q {0}).toReal + (q {1}).toReal = 1 := by
    have hs := q.sum_toReal_eq_one
    rw [sum_finset_fin_two, hq0, hq12] at hs
    linarith
  have hu0 : (pmfUnion p q {0}).toReal = (p {0}).toReal * (q {0}).toReal := by
    rw [pmfUnion_apply, sum_finset_fin_two]
    simp only [sum_finset_fin_two, hp0, hp12, hq0, hq12, zero_mul, mul_zero, ite_self]
    rw [ite_eq_left (by decide : ({0} ∪ {0} : Finset (Fin 2)) = {0}),
      ite_eq_right (by decide : ¬ (({0} ∪ {1} : Finset (Fin 2)) = {0})),
      ite_eq_right (by decide : ¬ (({1} ∪ {0} : Finset (Fin 2)) = {0})),
      ite_eq_right (by decide : ¬ (({1} ∪ {1} : Finset (Fin 2)) = {0}))]
    ring
  have hu1 : (pmfUnion p q {1}).toReal = (p {1}).toReal * (q {1}).toReal := by
    rw [pmfUnion_apply, sum_finset_fin_two]
    simp only [sum_finset_fin_two, hp0, hp12, hq0, hq12, zero_mul, mul_zero, ite_self]
    rw [ite_eq_right (by decide : ¬ (({0} ∪ {0} : Finset (Fin 2)) = {1})),
      ite_eq_right (by decide : ¬ (({0} ∪ {1} : Finset (Fin 2)) = {1})),
      ite_eq_right (by decide : ¬ (({1} ∪ {0} : Finset (Fin 2)) = {1})),
      ite_eq_left (by decide : ({1} ∪ {1} : Finset (Fin 2)) = {1})]
    ring
  have hmem0 : ({0} : Finset (Fin 2)) ∈ pairwiseUnion example3Family := by decide
  have hmem1 : ({1} : Finset (Fin 2)) ∈ pairwiseUnion example3Family := by decide
  have hunif0 : (pmfUnion p q {0}).toReal = 1 / 3 := by
    rw [hEq, PaperLib.PMF.apply_uniformOfFinset, Set.indicator_of_mem (mem_coe.mpr hmem0),
      card_pairwiseUnion_example3Family]
    norm_num
  have hunif1 : (pmfUnion p q {1}).toReal = 1 / 3 := by
    rw [hEq, PaperLib.PMF.apply_uniformOfFinset, Set.indicator_of_mem (mem_coe.mpr hmem1),
      card_pairwiseUnion_example3Family]
    norm_num
  have hab0 : (p {0}).toReal * (q {0}).toReal = 1 / 3 := hu0.symm.trans hunif0
  have hab1 : (1 - (p {0}).toReal) * (1 - (q {0}).toReal) = 1 / 3 := by
    rw [show 1 - (p {0}).toReal = (p {1}).toReal by linarith,
      show 1 - (q {0}).toReal = (q {1}).toReal by linarith]
    exact hu1.symm.trans hunif1
  have hq0_eq : (q {0}).toReal = 1 - (p {0}).toReal := by linarith
  rw [hq0_eq] at hab0
  nlinarith [sq_nonneg ((p {0}).toReal - 1 / 2)]

end Example3

/-! ### 7. Example 4 (`NAW.tex:151-166`) & Note (`NAW.tex:168-169`) -/

section Example4And5

/-- The family $\mathcal{F} = \binom{[3]}{\le 2}$ of subsets of `Fin 3` of size at most `2`
(Example 4, `NAW.tex:152`). -/
def example4Family : Finset (Finset (Fin 3)) :=
  univ.filter (fun A : Finset (Fin 3) ↦ #A ≤ 2)

theorem example4Family_def :
    example4Family = univ.filter (fun A : Finset (Fin 3) ↦ #A ≤ 2) := by rfl

theorem example4Family_nonempty : example4Family.Nonempty := ⟨∅, by decide⟩

@[simp]
theorem card_example4Family : #example4Family = 7 := by decide

/-- In Example 4, $\mathcal{F} \cup \mathcal{F} = 2^{[3]}$ (`NAW.tex:152`). -/
theorem pairwiseUnion_example4Family : pairwiseUnion example4Family = univ := by decide

/-- In Example 4, every element $i \in [3]$ appears in exactly $3$ sets of $\mathcal{F}$ (a $3/7$
fraction) (`NAW.tex:152`). -/
theorem memberFreq_example4Family (i : Fin 3) : memberFreq example4Family i = 3 := by
  revert i; decide

/-- Uniform distribution over $\mathcal{F} = \binom{[3]}{\le 2}$ (`NAW.tex:153`). -/
noncomputable def example4UniformPMF : PMF (Finset (Fin 3)) :=
  PaperLib.PMF.uniformOfFinset example4Family example4Family_nonempty

theorem example4UniformPMF_def :
    example4UniformPMF =
      PaperLib.PMF.uniformOfFinset example4Family example4Family_nonempty := by rfl

private lemma card_filter_union_example4_empty :
    #((example4Family ×ˢ example4Family).filter (fun p ↦ p.1 ∪ p.2 = ∅)) = 1 := by decide

private lemma card_filter_union_example4_of_card_one :
    ∀ S : Finset (Fin 3), #S = 1 →
      #((example4Family ×ˢ example4Family).filter (fun p ↦ p.1 ∪ p.2 = S)) = 3 := by decide

private lemma card_filter_union_example4_of_card_two :
    ∀ S : Finset (Fin 3), #S = 2 →
      #((example4Family ×ˢ example4Family).filter (fun p ↦ p.1 ∪ p.2 = S)) = 9 := by decide

private lemma card_filter_union_example4_univ :
    #((example4Family ×ˢ example4Family).filter (fun p ↦ p.1 ∪ p.2 = univ)) = 12 := by decide

/-- In Example 4, $\Pr(A \cup B = \emptyset) = 1 / 49$ (`NAW.tex:156`). -/
theorem pmfUnion_example4UniformPMF_empty :
    (pmfUnion example4UniformPMF example4UniformPMF ∅).toReal = 1 / 49 := by
  rw [example4UniformPMF_def, pmfUnion_uniformOfFinset_apply, card_filter_union_example4_empty,
    card_example4Family]
  norm_num

/-- In Example 4, for every singleton $S \subseteq [3]$ ($|S| = 1$), $\Pr(A \cup B = S) = 3 / 49$
(`NAW.tex:157`). -/
theorem pmfUnion_example4UniformPMF_of_card_eq_one {S : Finset (Fin 3)} (hS : #S = 1) :
    (pmfUnion example4UniformPMF example4UniformPMF S).toReal = 3 / 49 := by
  rw [example4UniformPMF_def, pmfUnion_uniformOfFinset_apply,
    card_filter_union_example4_of_card_one S hS, card_example4Family]
  norm_num

/-- In Example 4, for every 2-element set $S \subseteq [3]$ ($|S| = 2$),
$\Pr(A \cup B = S) = 9 / 49$ (`NAW.tex:158`). -/
theorem pmfUnion_example4UniformPMF_of_card_eq_two {S : Finset (Fin 3)} (hS : #S = 2) :
    (pmfUnion example4UniformPMF example4UniformPMF S).toReal = 9 / 49 := by
  rw [example4UniformPMF_def, pmfUnion_uniformOfFinset_apply,
    card_filter_union_example4_of_card_two S hS, card_example4Family]
  norm_num

/-- In Example 4, $\Pr(A \cup B = [3]) = 12 / 49$ (`NAW.tex:159`). -/
theorem pmfUnion_example4UniformPMF_univ :
    (pmfUnion example4UniformPMF example4UniformPMF univ).toReal = 12 / 49 := by
  rw [example4UniformPMF_def, pmfUnion_uniformOfFinset_apply, card_filter_union_example4_univ,
    card_example4Family]
  norm_num

/-- In Example 4, the total probability of all singletons is
$\Pr(|A \cup B| = 1) = 3 \cdot \frac{3}{49} = \frac{9}{49}$ (`NAW.tex:157`). -/
theorem prob_card_pmfUnion_example4_one :
    ∑ S ∈ univ.filter (fun S : Finset (Fin 3) ↦ #S = 1),
      pmfUnion example4UniformPMF example4UniformPMF S = 9 / 49 := by
  have hcongr : ∀ S ∈ univ.filter (fun S : Finset (Fin 3) ↦ #S = 1),
      pmfUnion example4UniformPMF example4UniformPMF S = (3 / 49 : ℝ≥0∞) := fun S hS ↦ by
    have htoReal := pmfUnion_example4UniformPMF_of_card_eq_one (mem_filter.mp hS).2
    rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ S), htoReal,
      ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have hc1 : #(univ.filter (fun S : Finset (Fin 3) ↦ #S = 1)) = 3 := by decide
  rw [sum_congr rfl hcongr, sum_const, hc1, nsmul_eq_mul, Nat.cast_ofNat, ← mul_div_assoc]
  norm_num

/-- Real-valued form of `prob_card_pmfUnion_example4_one` (`NAW.tex:157`). -/
theorem prob_card_pmfUnion_example4_one_toReal :
    ∑ S ∈ univ.filter (fun S : Finset (Fin 3) ↦ #S = 1),
      (pmfUnion example4UniformPMF example4UniformPMF S).toReal = 9 / 49 := by
  have hcongr : ∀ S ∈ univ.filter (fun S : Finset (Fin 3) ↦ #S = 1),
      (pmfUnion example4UniformPMF example4UniformPMF S).toReal = 3 / 49 :=
    fun _ hS ↦ pmfUnion_example4UniformPMF_of_card_eq_one (mem_filter.mp hS).2
  have hc1 : #(univ.filter (fun S : Finset (Fin 3) ↦ #S = 1)) = 3 := by decide
  rw [sum_congr rfl hcongr, sum_const, hc1, nsmul_eq_mul]
  norm_num

/-- In Example 4, the total probability of all 2-element sets is
$\Pr(|A \cup B| = 2) = 3 \cdot \frac{9}{49} = \frac{27}{49}$ (`NAW.tex:158`). -/
theorem prob_card_pmfUnion_example4_two :
    ∑ S ∈ univ.filter (fun S : Finset (Fin 3) ↦ #S = 2),
      pmfUnion example4UniformPMF example4UniformPMF S = 27 / 49 := by
  have hcongr : ∀ S ∈ univ.filter (fun S : Finset (Fin 3) ↦ #S = 2),
      pmfUnion example4UniformPMF example4UniformPMF S = (9 / 49 : ℝ≥0∞) := fun S hS ↦ by
    have htoReal := pmfUnion_example4UniformPMF_of_card_eq_two (mem_filter.mp hS).2
    rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ S), htoReal,
      ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have hc2 : #(univ.filter (fun S : Finset (Fin 3) ↦ #S = 2)) = 3 := by decide
  rw [sum_congr rfl hcongr, sum_const, hc2, nsmul_eq_mul, Nat.cast_ofNat, ← mul_div_assoc]
  norm_num

/-- Real-valued form of `prob_card_pmfUnion_example4_two` (`NAW.tex:158`). -/
theorem prob_card_pmfUnion_example4_two_toReal :
    ∑ S ∈ univ.filter (fun S : Finset (Fin 3) ↦ #S = 2),
      (pmfUnion example4UniformPMF example4UniformPMF S).toReal = 27 / 49 := by
  have hcongr : ∀ S ∈ univ.filter (fun S : Finset (Fin 3) ↦ #S = 2),
      (pmfUnion example4UniformPMF example4UniformPMF S).toReal = 9 / 49 :=
    fun _ hS ↦ pmfUnion_example4UniformPMF_of_card_eq_two (mem_filter.mp hS).2
  have hc2 : #(univ.filter (fun S : Finset (Fin 3) ↦ #S = 2)) = 3 := by decide
  rw [sum_congr rfl hcongr, sum_const, hc2, nsmul_eq_mul]
  norm_num

/-- In Example 4, $H(A) = \log_2 7$ (`NAW.tex:162`). -/
theorem pmfEntropyBase_two_example4UniformPMF :
    pmfEntropyBase 2 example4UniformPMF = Real.logb 2 7 := by
  rw [example4UniformPMF_def, pmfEntropyBase_two_uniformOfFinset, card_example4Family]
  norm_num

private lemma sum_finset_fin_three_by_card (g : ℕ → ℝ) :
    ∑ S : Finset (Fin 3), g #S = g 0 + 3 * g 1 + 3 * g 2 + g 3 := by
  have hmaps : ∀ S ∈ (univ : Finset (Finset (Fin 3))), #S ∈ range 4 := fun S _ ↦ by
    rw [mem_range]
    have hle : #S ≤ 3 := by simpa using card_le_univ S
    omega
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hcongr : ∀ k ∈ range 4,
      (∑ S ∈ univ.filter (fun S : Finset (Fin 3) ↦ #S = k), g #S) =
        (#(univ.filter (fun S : Finset (Fin 3) ↦ #S = k)) : ℝ) * g k := fun k _ ↦ by
    rw [sum_congr rfl fun S hS ↦ by rw [(mem_filter.mp hS).2], sum_const, nsmul_eq_mul]
  rw [sum_congr rfl hcongr]
  have hc0 : #(univ.filter (fun S : Finset (Fin 3) ↦ #S = 0)) = 1 := by decide
  have hc1 : #(univ.filter (fun S : Finset (Fin 3) ↦ #S = 1)) = 3 := by decide
  have hc2 : #(univ.filter (fun S : Finset (Fin 3) ↦ #S = 2)) = 3 := by decide
  have hc3 : #(univ.filter (fun S : Finset (Fin 3) ↦ #S = 3)) = 1 := by decide
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one, hc0, hc1, hc2, hc3]
  push_cast
  ring

/-- In Example 4,
$H(A \cup B) = \frac{1}{49}\log_2 49 + 3 \cdot \frac{3}{49}\log_2 \frac{49}{3} +
3 \cdot \frac{9}{49}\log_2 \frac{49}{9} + \frac{12}{49}\log_2 \frac{49}{12}$ (`NAW.tex:163`). -/
theorem pmfEntropyBase_two_pmfUnion_example4UniformPMF :
    pmfEntropyBase 2 (pmfUnion example4UniformPMF example4UniformPMF) =
      (1 / 49) * Real.logb 2 49 + 3 * (3 / 49) * Real.logb 2 (49 / 3) +
        3 * (9 / 49) * Real.logb 2 (49 / 9) + (12 / 49) * Real.logb 2 (49 / 12) := by
  let w : ℕ → ℝ := fun k ↦
    if k = 0 then 1 / 49 else if k = 1 then 3 / 49 else if k = 2 then 9 / 49 else 12 / 49
  have hw : ∀ S : Finset (Fin 3),
      (pmfUnion example4UniformPMF example4UniformPMF S).toReal = w #S := fun S ↦ by
    have hle : #S ≤ 3 := by simpa using card_le_univ S
    rcases (by omega : #S = 0 ∨ #S = 1 ∨ #S = 2 ∨ #S = 3) with h0 | h1 | h2 | h3
    · rw [h0, card_eq_zero.mp h0, pmfUnion_example4UniformPMF_empty]; rfl
    · rw [pmfUnion_example4UniformPMF_of_card_eq_one h1, h1]; rfl
    · rw [pmfUnion_example4UniformPMF_of_card_eq_two h2, h2]; rfl
    · have hSuniv : S = univ := eq_univ_of_card S (by simpa using h3)
      rw [hSuniv, pmfUnion_example4UniformPMF_univ, card_univ, Fintype.card_fin]; rfl
  rw [pmfEntropyBase_two_eq_neg_sum_mul_logb]
  have hsum :
      (∑ S : Finset (Fin 3),
        (pmfUnion example4UniformPMF example4UniformPMF S).toReal *
          Real.logb 2 (pmfUnion example4UniformPMF example4UniformPMF S).toReal) =
      ∑ S : Finset (Fin 3), w #S * Real.logb 2 (w #S) :=
    sum_congr rfl fun S _ ↦ by rw [hw S]
  rw [hsum, sum_finset_fin_three_by_card (fun k ↦ w k * Real.logb 2 (w k))]
  have hw0 : w 0 = 49⁻¹ := by norm_num [w]
  have hw1 : w 1 = (49 / 3 : ℝ)⁻¹ := by norm_num [w]
  have hw2 : w 2 = (49 / 9 : ℝ)⁻¹ := by norm_num [w]
  have hw3 : w 3 = (49 / 12 : ℝ)⁻¹ := by norm_num [w]
  rw [hw0, hw1, hw2, hw3, Real.logb_inv 2 49, Real.logb_inv 2 (49 / 3),
    Real.logb_inv 2 (49 / 9), Real.logb_inv 2 (49 / 12)]
  ring

/-- In Example 4, $H(A \cup B) < H(A) = \log_2 7$, so uniform sampling does not increase entropy
even though the maximum element frequency is $3 / 7 < 1 / 2$ (`NAW.tex:165`). -/
theorem pmfEntropyBase_two_pmfUnion_example4UniformPMF_lt :
    pmfEntropyBase 2 (pmfUnion example4UniformPMF example4UniformPMF) <
      pmfEntropyBase 2 example4UniformPMF := by
  rw [pmfEntropyBase_two_pmfUnion_example4UniformPMF, pmfEntropyBase_two_example4UniformPMF]
  have hlog49 : Real.logb 2 (49 : ℝ) = 2 * Real.logb 2 7 := by
    rw [show (49 : ℝ) = (7 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow, Nat.cast_ofNat]
  have hlog49_3 : Real.logb 2 (49 / 3 : ℝ) = 2 * Real.logb 2 7 - Real.logb 2 3 := by
    rw [Real.logb_div (by norm_num) (by norm_num), hlog49]
  have hlog49_9 : Real.logb 2 (49 / 9 : ℝ) = 2 * Real.logb 2 7 - 2 * Real.logb 2 3 := by
    rw [Real.logb_div (by norm_num) (by norm_num), hlog49,
      show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow, Nat.cast_ofNat]
  have hlog49_12 : Real.logb 2 (49 / 12 : ℝ) = 2 * Real.logb 2 7 - 2 - Real.logb 2 3 := by
    have h12 : Real.logb 2 (12 : ℝ) = 2 + Real.logb 2 3 := by
      rw [show (12 : ℝ) = (2 : ℝ) ^ (2 : ℕ) * 3 by norm_num,
        Real.logb_mul (by norm_num) (by norm_num), Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      ring
    rw [Real.logb_div (by norm_num) (by norm_num), hlog49, h12]
    ring
  have h49_lt_54 : Real.logb 2 (49 : ℝ) < Real.logb 2 (54 : ℝ) :=
    Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  have hlog54 : Real.logb 2 (54 : ℝ) = 1 + 3 * Real.logb 2 3 := by
    rw [show (54 : ℝ) = 2 * (3 : ℝ) ^ (3 : ℕ) by norm_num,
      Real.logb_mul (by norm_num) (by norm_num), Real.logb_self_eq_one (by norm_num),
      Real.logb_pow, Nat.cast_ofNat]
  have h2_lt_7 : (1 : ℝ) < Real.logb 2 7 := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  rw [hlog49] at h49_lt_54
  rw [hlog54] at h49_lt_54
  rw [hlog49, hlog49_3, hlog49_9, hlog49_12]
  linarith

/-- The family $\mathcal{F} = \binom{[5]}{\le 3}$ of subsets of `Fin 5` of size at most `3`
(`NAW.tex:168-169`). -/
def example5Family : Finset (Finset (Fin 5)) :=
  univ.filter (fun A : Finset (Fin 5) ↦ #A ≤ 3)

theorem example5Family_def :
    example5Family = univ.filter (fun A : Finset (Fin 5) ↦ #A ≤ 3) := by rfl

theorem example5Family_nonempty : example5Family.Nonempty := ⟨∅, by decide⟩

/-- For $\mathcal{F} = \binom{[5]}{\le 3}$, $|\mathcal{F}| = 26$ (`NAW.tex:168`). -/
@[simp]
theorem card_example5Family : #example5Family = 26 := by decide

/-- In $\mathcal{F} = \binom{[5]}{\le 3}$, every element $i \in [5]$ appears in $11$ of the $26$
sets (`NAW.tex:169`). -/
theorem memberFreq_example5Family (i : Fin 5) : memberFreq example5Family i = 11 := by
  revert i; decide

/-- Uniform distribution over $\mathcal{F} = \binom{[5]}{\le 3}$ (`NAW.tex:168-169`). -/
noncomputable def example5UniformPMF : PMF (Finset (Fin 5)) :=
  PaperLib.PMF.uniformOfFinset example5Family example5Family_nonempty

theorem example5UniformPMF_def :
    example5UniformPMF =
      PaperLib.PMF.uniformOfFinset example5Family example5Family_nonempty := by rfl

/-- For $\mathcal{F} = \binom{[5]}{\le 3}$, $H(A) = \log_2 26$ (`NAW.tex:168-169`). -/
theorem pmfEntropyBase_two_example5UniformPMF :
    pmfEntropyBase 2 example5UniformPMF = Real.logb 2 26 := by
  rw [example5UniformPMF_def, pmfEntropyBase_two_uniformOfFinset, card_example5Family]
  norm_num

private lemma sum_two_pow_card_powerset {α : Type*} (S : Finset α) :
    ∑ A ∈ S.powerset, 2 ^ #A = 3 ^ #S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    have hdisj : Disjoint S.powerset (S.powerset.image (insert x)) := by
      rw [disjoint_left]
      intro A hA hA'
      obtain ⟨B, _, rfl⟩ := mem_image.mp hA'
      exact hx (mem_powerset.mp hA (mem_insert_self x B))
    have hinj : Set.InjOn (insert x) (S.powerset : Set (Finset α)) := fun A hA B hB hEq ↦ by
      have hxA : x ∉ A := fun h ↦ hx (mem_powerset.mp hA h)
      have hxB : x ∉ B := fun h ↦ hx (mem_powerset.mp hB h)
      simpa [erase_insert hxA, erase_insert hxB] using congrArg (·.erase x) hEq
    rw [powerset_insert, sum_union hdisj, sum_image hinj, card_insert_of_notMem hx]
    have himg : ∑ A ∈ S.powerset, 2 ^ #(insert x A) = 2 * ∑ A ∈ S.powerset, 2 ^ #A := by
      rw [mul_sum]
      refine sum_congr rfl fun A hA ↦ ?_
      rw [card_insert_of_notMem (fun h ↦ hx (mem_powerset.mp hA h)), pow_succ']
    rw [himg, ih]
    ring

private lemma card_filter_union_powerset {α : Type*} [DecidableEq α] (S : Finset α) :
    #((S.powerset ×ˢ S.powerset).filter (fun p ↦ p.1 ∪ p.2 = S)) = 3 ^ #S := by
  rw [card_filter, sum_product]
  have hinner : ∀ A ∈ S.powerset,
      (∑ B ∈ S.powerset, if A ∪ B = S then 1 else 0) = 2 ^ #A := fun A hA ↦ by
    have hAS : A ⊆ S := mem_powerset.mp hA
    rw [← card_filter]
    have hEq : S.powerset.filter (fun B ↦ A ∪ B = S) = A.powerset.image ((S \ A) ∪ ·) := by
      ext B
      simp only [mem_filter, mem_powerset, mem_image]
      constructor
      · rintro ⟨hBS, hAB⟩
        refine ⟨B ∩ A, inter_subset_right, ?_⟩
        ext y
        simp only [mem_union, mem_sdiff, mem_inter]
        constructor
        · rintro (⟨hyS, hyA⟩ | ⟨hyB, _⟩)
          · rcases mem_union.mp (hAB.symm ▸ hyS) with h | h
            · exact absurd h hyA
            · exact h
          · exact hyB
        · intro hyB
          by_cases hyA : y ∈ A
          · exact Or.inr ⟨hyB, hyA⟩
          · exact Or.inl ⟨hBS hyB, hyA⟩
      · rintro ⟨C, hCA, rfl⟩
        refine ⟨union_subset sdiff_subset (hCA.trans hAS), ?_⟩
        rw [← union_assoc, union_sdiff_of_subset hAS, union_eq_left.mpr (hCA.trans hAS)]
    have hinj : Set.InjOn ((S \ A) ∪ ·) (A.powerset : Set (Finset α)) := fun C₁ hC₁ C₂ hC₂ h ↦ by
      dsimp only at h
      have hdisj : (S \ A) ∩ A = ∅ := by ext y; simp
      have h1 : ((S \ A) ∪ C₁) ∩ A = C₁ := by
        rw [union_inter_distrib_right, hdisj, empty_union, inter_eq_left.mpr (mem_powerset.mp hC₁)]
      have h2 : ((S \ A) ∪ C₂) ∩ A = C₂ := by
        rw [union_inter_distrib_right, hdisj, empty_union, inter_eq_left.mpr (mem_powerset.mp hC₂)]
      rw [← h1, ← h2, h]
    rw [hEq, card_image_of_injOn hinj, card_powerset]
  rw [sum_congr rfl hinner, sum_two_pow_card_powerset]

private lemma card_filter_union_example5_of_card_le_three {S : Finset (Fin 5)} (hS : #S ≤ 3) :
    #((example5Family ×ˢ example5Family).filter (fun p ↦ p.1 ∪ p.2 = S)) = 3 ^ #S := by
  have hEq :
      (example5Family ×ˢ example5Family).filter (fun p ↦ p.1 ∪ p.2 = S) =
        (S.powerset ×ˢ S.powerset).filter (fun p ↦ p.1 ∪ p.2 = S) := by
    ext ⟨A, B⟩
    simp only [mem_filter, mem_product, example5Family_def, mem_univ, true_and, mem_powerset]
    constructor
    · rintro ⟨_, rfl⟩
      exact ⟨⟨subset_union_left, subset_union_right⟩, rfl⟩
    · rintro ⟨⟨hA, hB⟩, hAB⟩
      exact ⟨⟨(card_le_card hA).trans hS, (card_le_card hB).trans hS⟩, hAB⟩
  rw [hEq, card_filter_union_powerset]

private lemma card_filter_union_example5_of_card_eq_four {S : Finset (Fin 5)} (hS : #S = 4) :
    #((example5Family ×ˢ example5Family).filter (fun p ↦ p.1 ∪ p.2 = S)) = 50 := by
  let U := (S.powerset ×ˢ S.powerset).filter (fun p ↦ p.1 ∪ p.2 = S)
  let B₁ := ({S} : Finset (Finset (Fin 5))) ×ˢ S.powerset
  let B₂ := S.powerset ×ˢ ({S} : Finset (Finset (Fin 5)))
  let Bad := B₁ ∪ B₂
  have hBad_sub : Bad ⊆ U := by
    intro ⟨A, B⟩ hAB
    simp only [Bad, B₁, B₂, U, mem_union, mem_filter, mem_product, mem_singleton,
      mem_powerset] at hAB ⊢
    rcases hAB with ⟨rfl, hBS⟩ | ⟨hAS, rfl⟩
    · exact ⟨⟨Subset.rfl, hBS⟩, union_eq_left.mpr hBS⟩
    · exact ⟨⟨hAS, Subset.rfl⟩, union_eq_right.mpr hAS⟩
  have hEq :
      (example5Family ×ˢ example5Family).filter (fun p ↦ p.1 ∪ p.2 = S) = U \ Bad := by
    ext ⟨A, B⟩
    simp only [mem_filter, mem_product, example5Family_def, mem_univ, true_and, mem_sdiff,
      U, Bad, B₁, B₂, mem_union, mem_singleton, mem_powerset]
    constructor
    · rintro ⟨⟨hA, hB⟩, hAB⟩
      refine ⟨⟨⟨hAB ▸ subset_union_left, hAB ▸ subset_union_right⟩, hAB⟩, ?_⟩
      rintro (⟨rfl, _⟩ | ⟨_, rfl⟩) <;> omega
    · rintro ⟨⟨⟨hAS, hBS⟩, hAB⟩, hnot⟩
      have hAne : A ≠ S := fun h ↦ hnot (Or.inl ⟨h, hBS⟩)
      have hBne : B ≠ S := fun h ↦ hnot (Or.inr ⟨hAS, h⟩)
      have hAlt : #A < #S := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hAS, hAne⟩)
      have hBlt : #B < #S := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hBS, hBne⟩)
      exact ⟨⟨by omega, by omega⟩, hAB⟩
  have hinter : B₁ ∩ B₂ = {(S, S)} := by
    ext ⟨A, B⟩
    simp only [B₁, B₂, mem_inter, mem_product, mem_singleton, mem_powerset, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl, _⟩, ⟨_, rfl⟩⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨⟨rfl, Subset.rfl⟩, ⟨Subset.rfl, rfl⟩⟩
  have hBad_card : #Bad = 31 := by
    have hadd := card_union_add_card_inter B₁ B₂
    have hB1 : #B₁ = 16 := by simp [B₁, hS]
    have hB2 : #B₂ = 16 := by simp [B₂, hS]
    have hI : #(B₁ ∩ B₂) = 1 := by rw [hinter, card_singleton]
    change #Bad + #(B₁ ∩ B₂) = #B₁ + #B₂ at hadd
    omega
  have hU_card : #U = 81 := by
    rw [show #U = 3 ^ #S from card_filter_union_powerset S, hS]
    norm_num
  rw [hEq, card_sdiff_of_subset hBad_sub, hU_card, hBad_card]

private lemma sum_finset_fin_five_by_card (g : ℕ → ℝ) :
    ∑ S : Finset (Fin 5), g #S =
      g 0 + 5 * g 1 + 10 * g 2 + 10 * g 3 + 5 * g 4 + g 5 := by
  have hmaps : ∀ S ∈ (univ : Finset (Finset (Fin 5))), #S ∈ range 6 := fun S _ ↦ by
    rw [mem_range]
    have hle : #S ≤ 5 := by simpa using card_le_univ S
    omega
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hcongr : ∀ k ∈ range 6,
      (∑ S ∈ univ.filter (fun S : Finset (Fin 5) ↦ #S = k), g #S) =
        (#(univ.filter (fun S : Finset (Fin 5) ↦ #S = k)) : ℝ) * g k := fun k _ ↦ by
    rw [sum_congr rfl fun S hS ↦ by rw [(mem_filter.mp hS).2], sum_const, nsmul_eq_mul]
  rw [sum_congr rfl hcongr]
  have hc0 : #(univ.filter (fun S : Finset (Fin 5) ↦ #S = 0)) = 1 := by decide
  have hc1 : #(univ.filter (fun S : Finset (Fin 5) ↦ #S = 1)) = 5 := by decide
  have hc2 : #(univ.filter (fun S : Finset (Fin 5) ↦ #S = 2)) = 10 := by decide
  have hc3 : #(univ.filter (fun S : Finset (Fin 5) ↦ #S = 3)) = 10 := by decide
  have hc4 : #(univ.filter (fun S : Finset (Fin 5) ↦ #S = 4)) = 5 := by decide
  have hc5 : #(univ.filter (fun S : Finset (Fin 5) ↦ #S = 5)) = 1 := by decide
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ,
    sum_range_one, hc0, hc1, hc2, hc3, hc4, hc5]
  push_cast
  ring

/-- For $\mathcal{F} = \binom{[5]}{\le 3}$, every $S \subseteq [5]$ with $|S| \le 3$ satisfies
$\Pr(A \cup B = S) = 3^{|S|} / 676$ (`NAW.tex:168-169`). -/
theorem pmfUnion_example5UniformPMF_of_card_le_three {S : Finset (Fin 5)} (hS : #S ≤ 3) :
    (pmfUnion example5UniformPMF example5UniformPMF S).toReal = (3 : ℝ) ^ #S / 676 := by
  rw [example5UniformPMF_def, pmfUnion_uniformOfFinset_apply,
    card_filter_union_example5_of_card_le_three hS, card_example5Family]
  push_cast
  norm_num

/-- For $\mathcal{F} = \binom{[5]}{\le 3}$, every $4$-element subset $S \subseteq [5]$ satisfies
$\Pr(A \cup B = S) = 50 / 676$ (`NAW.tex:168-169`). -/
theorem pmfUnion_example5UniformPMF_of_card_eq_four {S : Finset (Fin 5)} (hS : #S = 4) :
    (pmfUnion example5UniformPMF example5UniformPMF S).toReal = 50 / 676 := by
  rw [example5UniformPMF_def, pmfUnion_uniformOfFinset_apply,
    card_filter_union_example5_of_card_eq_four hS, card_example5Family]
  norm_num

/-- For $\mathcal{F} = \binom{[5]}{\le 3}$, $\Pr(A \cup B = [5]) = 50 / 676$
(`NAW.tex:168-169`). -/
theorem pmfUnion_example5UniformPMF_univ :
    (pmfUnion example5UniformPMF example5UniformPMF univ).toReal = 50 / 676 := by
  let p := pmfUnion example5UniformPMF example5UniformPMF
  let w : ℕ → ℝ := fun k ↦
    if k ≤ 3 then (3 : ℝ) ^ k / 676 else if k = 4 then 50 / 676 else (p univ).toReal
  have hw : ∀ S : Finset (Fin 5), (p S).toReal = w #S := fun S ↦ by
    have hle : #S ≤ 5 := by simpa using card_le_univ S
    by_cases h3 : #S ≤ 3
    · simp only [w, ite_eq_left_iff.mpr (fun h ↦ absurd h3 h)]
      exact pmfUnion_example5UniformPMF_of_card_le_three h3
    · by_cases h4 : #S = 4
      · simp only [w, ↓reduceIte, h4]
        exact pmfUnion_example5UniformPMF_of_card_eq_four h4
      · have h5 : #S = 5 := by omega
        have hSuniv : S = univ := eq_univ_of_card S (by simpa using h5)
        subst hSuniv
        simp [w, p]
  have hsum := p.sum_toReal_eq_one
  have hcongr : ∑ S : Finset (Fin 5), (p S).toReal = ∑ S : Finset (Fin 5), w #S :=
    sum_congr rfl fun S _ ↦ hw S
  rw [hcongr, sum_finset_fin_five_by_card] at hsum
  simp only [w, show (0 : ℕ) ≤ 3 by decide, show (1 : ℕ) ≤ 3 by decide,
    show (2 : ℕ) ≤ 3 by decide, show (3 : ℕ) ≤ 3 by decide, show ¬ (4 : ℕ) ≤ 3 by decide,
    show ¬ (5 : ℕ) ≤ 3 by decide, show (5 : ℕ) ≠ 4 by decide, ↓reduceIte] at hsum
  linarith

/-- Exact base-2 Shannon entropy of $A \cup B$ for independent uniform samples
$A, B \sim \mathrm{Unif}\bigl(\binom{[5]}{\le 3}\bigr)$ (`NAW.tex:168-169`). -/
theorem pmfEntropyBase_two_pmfUnion_example5UniformPMF :
    pmfEntropyBase 2 (pmfUnion example5UniformPMF example5UniformPMF) =
      Real.logb 2 676 - (1005 * Real.logb 2 3 + 300 * Real.logb 2 50) / 676 := by
  let w : ℕ → ℝ := fun k ↦
    if k ≤ 3 then (3 : ℝ) ^ k / 676 else 50 / 676
  have hw : ∀ S : Finset (Fin 5),
      (pmfUnion example5UniformPMF example5UniformPMF S).toReal = w #S := fun S ↦ by
    have hle : #S ≤ 5 := by simpa using card_le_univ S
    by_cases h3 : #S ≤ 3
    · simp only [w, h3, ↓reduceIte]
      exact pmfUnion_example5UniformPMF_of_card_le_three h3
    · by_cases h4 : #S = 4
      · simp only [w, h3, ↓reduceIte]
        exact pmfUnion_example5UniformPMF_of_card_eq_four h4
      · have h5 : #S = 5 := by omega
        have hSuniv : S = univ := eq_univ_of_card S (by simpa using h5)
        subst hSuniv
        simp only [w, card_univ, Fintype.card_fin, show ¬ (5 : ℕ) ≤ 3 by decide, ↓reduceIte]
        exact pmfUnion_example5UniformPMF_univ
  rw [pmfEntropyBase_two_eq_neg_sum_mul_logb]
  have hsum :
      (∑ S : Finset (Fin 5),
        (pmfUnion example5UniformPMF example5UniformPMF S).toReal *
          Real.logb 2 (pmfUnion example5UniformPMF example5UniformPMF S).toReal) =
      ∑ S : Finset (Fin 5), w #S * Real.logb 2 (w #S) :=
    sum_congr rfl fun S _ ↦ by rw [hw S]
  rw [hsum, sum_finset_fin_five_by_card (fun k ↦ w k * Real.logb 2 (w k))]
  have hw0 : w 0 = 1 / 676 := by norm_num [w]
  have hw1 : w 1 = 3 / 676 := by norm_num [w]
  have hw2 : w 2 = 9 / 676 := by norm_num [w]
  have hw3 : w 3 = 27 / 676 := by norm_num [w]
  have hw4 : w 4 = 50 / 676 := by norm_num [w]
  have hw5 : w 5 = 50 / 676 := by norm_num [w]
  have hl0 : Real.logb 2 (1 / 676 : ℝ) = -Real.logb 2 676 := by
    rw [one_div, Real.logb_inv]
  have hl1 : Real.logb 2 (3 / 676 : ℝ) = Real.logb 2 3 - Real.logb 2 676 :=
    Real.logb_div (by norm_num) (by norm_num)
  have hl2 : Real.logb 2 (9 / 676 : ℝ) = 2 * Real.logb 2 3 - Real.logb 2 676 := by
    rw [Real.logb_div (by norm_num) (by norm_num),
      show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow, Nat.cast_ofNat]
  have hl3 : Real.logb 2 (27 / 676 : ℝ) = 3 * Real.logb 2 3 - Real.logb 2 676 := by
    rw [Real.logb_div (by norm_num) (by norm_num),
      show (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow, Nat.cast_ofNat]
  have hl4 : Real.logb 2 (50 / 676 : ℝ) = Real.logb 2 50 - Real.logb 2 676 :=
    Real.logb_div (by norm_num) (by norm_num)
  rw [hw0, hw1, hw2, hw3, hw4, hw5, hl0, hl1, hl2, hl3, hl4]
  ring

/-- **Section 2 Note** (`NAW.tex:168-169`): for $\mathcal{F} = \binom{[5]}{\le 3}$,
$H(A \cup B) < H(A) = \log_2 26$, even though every element appears in $11 / 26$ of the sets. -/
theorem pmfEntropyBase_two_pmfUnion_example5UniformPMF_lt :
    pmfEntropyBase 2 (pmfUnion example5UniformPMF example5UniformPMF) <
      pmfEntropyBase 2 example5UniformPMF := by
  rw [pmfEntropyBase_two_pmfUnion_example5UniformPMF, pmfEntropyBase_two_example5UniformPMF]
  have hlog676 : Real.logb 2 (676 : ℝ) = 2 * Real.logb 2 26 := by
    rw [show (676 : ℝ) = (26 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow, Nat.cast_ofNat]
  have h26_pos : 0 < Real.logb 2 (26 : ℝ) :=
    Real.logb_pos (by norm_num) (by norm_num)
  have h26_lt_27 : Real.logb 2 (26 : ℝ) < 3 * Real.logb 2 3 := by
    have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 26)
      (by norm_num : (26 : ℝ) < (3 : ℝ) ^ (3 : ℕ))
    rwa [Real.logb_pow, Nat.cast_ofNat] at h
  have hpow : 7 * Real.logb 2 (26 : ℝ) < 6 * Real.logb 2 50 := by
    have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) < (26 : ℝ) ^ (7 : ℕ))
      (by norm_num : (26 : ℝ) ^ (7 : ℕ) < (50 : ℝ) ^ (6 : ℕ))
    rwa [Real.logb_pow, Real.logb_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h
  rw [hlog676]
  linarith

end Example4And5

end Papers.arxiv_2306_12351
