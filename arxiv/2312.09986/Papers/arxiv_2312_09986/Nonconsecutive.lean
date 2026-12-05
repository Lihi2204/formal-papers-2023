module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimberly J. Harry, "Computing the
   $q$-Multiplicity of the Positive Roots of $\mathfrak{sl}_{r+1}(\mathbb{C})$ and Products of
   Fibonacci Numbers", arXiv:2312.09986 (v2), https://arxiv.org/abs/2312.09986v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.NonconsecutiveSubset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Nonconsecutive Subsets and Fibonacci Numbers

This module formalizes the enumerative results on subsets of consecutive integer intervals
containing no adjacent integers:

* `Papers.arxiv_2312_09986.IsNonconsecutive`: alias for `Finset.IsNonconsecutive`, asserting
  that a finite set of natural numbers contains no pair `a, a + 1`.
* `Papers.arxiv_2312_09986.nonconsecutiveSubsets`: all nonconsecutive subsets of `{1, ..., n}`
  via `(Finset.Icc 1 n).nonconsecutiveSubsets`.
* `Papers.arxiv_2312_09986.nonconsecutiveSubsetsOfCard`: nonconsecutive subsets of `{1, ..., n}`
  of cardinality `k`.
* `Papers.arxiv_2312_09986.card_nonconsecutiveSubsets`: the number of nonconsecutive subsets of
  `{1, ..., n}` is `Nat.fib (n + 2)`.
* `Papers.arxiv_2312_09986.card_nonconsecutiveSubsetsOfCard`: the number of `k`-element
  nonconsecutive subsets of `{1, ..., n}` is `(n + 1 - k).choose k`.
* `Papers.arxiv_2312_09986.sum_choose_sub_eq_fib`: the identity
  `\sum_{k=0}^n \binom{n+1-k}{k} = F_{n+2}`.
* Endpoint-conditioned enumeration lemmas on integer intervals `Finset.Icc a b` (repairing the
  off-by-one shift in `k` when an endpoint is included).

## Source correspondence

* `ArticleForTypeA_Edit_.tex` Definition 2.2 (`Nat.fib`), Proposition 2.3
  (`card_nonconsecutiveSubsets`), Lemma 2.4 (`card_nonconsecutiveSubsetsOfCard`), Display Equation
  at line 428 (`sum_choose_sub_eq_fib`), and corrected Lemma 3.1
  (`card_nonconsecutiveIccOfCard_...`), `arXiv:2312.09986v2`.
-/

public section

namespace Papers.arxiv_2312_09986

/-- A finite set `S : Finset ℕ` is *nonconsecutive* if it contains no two consecutive integers
`a` and `a + 1`. -/
abbrev IsNonconsecutive := Finset.IsNonconsecutive

theorem isNonconsecutive_iff_forall_ne (S : Finset ℕ) :
    IsNonconsecutive S ↔ ∀ a ∈ S, ∀ b ∈ S, a + 1 ≠ b :=
  Finset.isNonconsecutive_iff_forall_ne S

theorem isNonconsecutive_empty : IsNonconsecutive ∅ :=
  Finset.isNonconsecutive_empty

theorem IsNonconsecutive.subset {S T : Finset ℕ} (hT : IsNonconsecutive T) (hST : S ⊆ T) :
    IsNonconsecutive S :=
  Finset.IsNonconsecutive.subset hT hST

theorem IsNonconsecutive.erase {S : Finset ℕ} (hS : IsNonconsecutive S) (x : ℕ) :
    IsNonconsecutive (S.erase x) :=
  Finset.IsNonconsecutive.subset hS (Finset.erase_subset x S)

theorem isNonconsecutive_insert {S : Finset ℕ} {x : ℕ} :
    IsNonconsecutive (insert x S) ↔
      IsNonconsecutive S ∧ x + 1 ∉ S ∧ ∀ a ∈ S, a + 1 ≠ x :=
  Finset.isNonconsecutive_insert_iff

/-- The finite set of nonconsecutive subsets of `{1, ..., n}`. -/
abbrev nonconsecutiveSubsets (n : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 n).nonconsecutiveSubsets

theorem mem_nonconsecutiveSubsets_iff {n : ℕ} {S : Finset ℕ} :
    S ∈ nonconsecutiveSubsets n ↔ S ⊆ Finset.Icc 1 n ∧ IsNonconsecutive S :=
  Finset.mem_nonconsecutiveSubsets_iff

/-- The finite set of `k`-element nonconsecutive subsets of `{1, ..., n}`. -/
def nonconsecutiveSubsetsOfCard (n k : ℕ) : Finset (Finset ℕ) :=
  (nonconsecutiveSubsets n).filter fun S ↦ S.card = k

/-- Defining equation for `nonconsecutiveSubsetsOfCard`. -/
theorem nonconsecutiveSubsetsOfCard_def (n k : ℕ) :
    nonconsecutiveSubsetsOfCard n k =
      (nonconsecutiveSubsets n).filter fun S ↦ S.card = k := by
  rw [nonconsecutiveSubsetsOfCard]

@[simp]
theorem mem_nonconsecutiveSubsetsOfCard_iff {n k : ℕ} {S : Finset ℕ} :
    S ∈ nonconsecutiveSubsetsOfCard n k ↔
      S ⊆ Finset.Icc 1 n ∧ IsNonconsecutive S ∧ S.card = k := by
  simp [nonconsecutiveSubsetsOfCard, and_assoc]

/-- The number of subsets of `{1, ..., n}` consisting of nonconsecutive integers is `F_{n+2}`. -/
theorem card_nonconsecutiveSubsets (n : ℕ) :
    (nonconsecutiveSubsets n).card = Nat.fib (n + 2) :=
  Finset.card_nonconsecutiveSubsets_Icc_one n

private lemma nonconsecutiveSubsets_succ_succ_eq_union (n : ℕ) :
    nonconsecutiveSubsets (n + 2) =
      nonconsecutiveSubsets (n + 1) ∪
        (nonconsecutiveSubsets n).image (insert (n + 2)) := by
  ext S
  simp only [mem_nonconsecutiveSubsets_iff, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨hsub, hnc⟩
    by_cases hmem : n + 2 ∈ S
    · right
      refine ⟨S.erase (n + 2), ⟨?_, hnc.erase _⟩, Finset.insert_erase hmem⟩
      intro x hx
      rw [Finset.mem_erase] at hx
      have hx' := Finset.mem_Icc.mp (hsub hx.2)
      have hne : x ≠ n + 1 := fun h ↦
        (Finset.isNonconsecutive_def S).mp hnc x hx.2 (by simpa [h] using hmem)
      exact Finset.mem_Icc.mpr ⟨hx'.1, by omega⟩
    · left
      refine ⟨fun x hx ↦ ?_, hnc⟩
      have hx' := Finset.mem_Icc.mp (hsub hx)
      have hne : x ≠ n + 2 := fun h ↦ hmem (h ▸ hx)
      exact Finset.mem_Icc.mpr ⟨hx'.1, by omega⟩
  · rintro (⟨hsub, hnc⟩ | ⟨T, ⟨hsub, hnc⟩, rfl⟩)
    · refine ⟨fun x hx ↦ ?_, hnc⟩
      have hx' := Finset.mem_Icc.mp (hsub hx)
      exact Finset.mem_Icc.mpr ⟨hx'.1, by omega⟩
    · refine ⟨?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
        · have hx'' := Finset.mem_Icc.mp (hsub hx')
          exact Finset.mem_Icc.mpr ⟨hx''.1, by omega⟩
      · rw [isNonconsecutive_insert]
        refine ⟨hnc, fun h ↦ ?_, fun a ha ↦ ?_⟩
        · have := (Finset.mem_Icc.mp (hsub h)).2
          omega
        · have := (Finset.mem_Icc.mp (hsub ha)).2
          omega

private lemma disjoint_nonconsecutiveSubsets_image_insert (n : ℕ) :
    Disjoint (nonconsecutiveSubsets (n + 1))
      ((nonconsecutiveSubsets n).image (insert (n + 2))) := by
  rw [Finset.disjoint_left]
  intro S hS1 hS2
  rw [mem_nonconsecutiveSubsets_iff] at hS1
  rw [Finset.mem_image] at hS2
  rcases hS2 with ⟨T, _, rfl⟩
  have hmem := (Finset.mem_Icc.mp (hS1.1 (Finset.mem_insert_self (n + 2) T))).2
  omega

private lemma nonconsecutiveSubsetsOfCard_zero (n : ℕ) :
    nonconsecutiveSubsetsOfCard n 0 = {∅} := by
  ext S
  simp only [mem_nonconsecutiveSubsetsOfCard_iff, Finset.card_eq_zero, Finset.mem_singleton]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨h ▸ Finset.empty_subset _, h ▸ isNonconsecutive_empty, h⟩⟩

private lemma nonconsecutiveSubsetsOfCard_zero_succ (k : ℕ) :
    nonconsecutiveSubsetsOfCard 0 (k + 1) = ∅ := by
  ext S
  simp only [mem_nonconsecutiveSubsetsOfCard_iff, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1),
    Finset.subset_empty, Finset.notMem_empty, iff_false, not_and]
  rintro rfl _
  simp

private lemma nonconsecutiveSubsetsOfCard_one_one :
    nonconsecutiveSubsetsOfCard 1 1 = {{1}} := by
  ext S
  simp only [mem_nonconsecutiveSubsetsOfCard_iff, Finset.Icc_self, Finset.subset_singleton_iff,
    Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl, _, hcard⟩
    · simp at hcard
    · rfl
  · rintro rfl
    exact ⟨Or.inr rfl, Finset.isNonconsecutive_singleton 1, Finset.card_singleton 1⟩

private lemma nonconsecutiveSubsetsOfCard_one_succ_succ (k : ℕ) :
    nonconsecutiveSubsetsOfCard 1 (k + 2) = ∅ := by
  ext S
  simp only [mem_nonconsecutiveSubsetsOfCard_iff, Finset.Icc_self, Finset.subset_singleton_iff,
    Finset.notMem_empty, iff_false, not_and]
  rintro (rfl | rfl) _ <;> simp

private lemma nonconsecutiveSubsetsOfCard_succ_succ_eq_union (n k : ℕ) :
    nonconsecutiveSubsetsOfCard (n + 2) (k + 1) =
      nonconsecutiveSubsetsOfCard (n + 1) (k + 1) ∪
        (nonconsecutiveSubsetsOfCard n k).image (insert (n + 2)) := by
  ext S
  simp only [nonconsecutiveSubsetsOfCard, Finset.mem_filter, Finset.mem_image,
    nonconsecutiveSubsets_succ_succ_eq_union, Finset.mem_union]
  constructor
  · rintro ⟨hS | ⟨T, hT, rfl⟩, hcard⟩
    · exact Or.inl ⟨hS, hcard⟩
    · have hnot : n + 2 ∉ T := fun h ↦ by
        have := (Finset.mem_Icc.mp ((mem_nonconsecutiveSubsets_iff.mp hT).1 h)).2
        omega
      rw [Finset.card_insert_of_notMem hnot, Nat.add_right_cancel_iff] at hcard
      exact Or.inr ⟨T, ⟨hT, hcard⟩, rfl⟩
  · rintro (⟨hS, hcard⟩ | ⟨T, ⟨hT, hcard⟩, rfl⟩)
    · exact ⟨Or.inl hS, hcard⟩
    · have hnot : n + 2 ∉ T := fun h ↦ by
        have := (Finset.mem_Icc.mp ((mem_nonconsecutiveSubsets_iff.mp hT).1 h)).2
        omega
      exact ⟨Or.inr ⟨T, hT, rfl⟩, by rw [Finset.card_insert_of_notMem hnot, hcard]⟩

/-- The number of ways to select `k` nonconsecutive integers from `{1, ..., n}` is
`\binom{n + 1 - k}{k}`. -/
theorem card_nonconsecutiveSubsetsOfCard (n k : ℕ) :
    (nonconsecutiveSubsetsOfCard n k).card = Nat.choose (n + 1 - k) k := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    rcases k with _ | k
    · simp [nonconsecutiveSubsetsOfCard_zero]
    · rcases n with _ | _ | n
      · simp [nonconsecutiveSubsetsOfCard_zero_succ]
      · rcases k with _ | k
        · simp [nonconsecutiveSubsetsOfCard_one_one]
        · simp [nonconsecutiveSubsetsOfCard_one_succ_succ]
      · have hdisj : Disjoint (nonconsecutiveSubsetsOfCard (n + 1) (k + 1))
            ((nonconsecutiveSubsetsOfCard n k).image (insert (n + 2))) :=
          (disjoint_nonconsecutiveSubsets_image_insert n).mono
            (Finset.filter_subset _ _)
            (Finset.image_subset_image (Finset.filter_subset _ _))
        rw [nonconsecutiveSubsetsOfCard_succ_succ_eq_union,
          Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injOn, ih (n + 1) (by omega) (k + 1), ih n (by omega) k]
        · by_cases hnk : k ≤ n + 1
          · have h1 : n + 2 + 1 - (k + 1) = (n + 1 - k) + 1 := by omega
            have h2 : n + 1 + 1 - (k + 1) = n + 1 - k := by omega
            rw [h1, h2, Nat.choose_succ_succ, Nat.add_comm]
          · have h1 : n + 2 - k < k + 1 := by omega
            have h2 : n + 1 - k < k + 1 := by omega
            have h3 : n + 1 - k < k := by omega
            simp [Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt h2,
              Nat.choose_eq_zero_of_lt h3]
        · intro T₁ hT₁ T₂ hT₂ heq
          have h1 : n + 2 ∉ T₁ := fun h ↦ by
            have := (Finset.mem_Icc.mp ((mem_nonconsecutiveSubsetsOfCard_iff.mp hT₁).1 h)).2
            omega
          have h2 : n + 2 ∉ T₂ := fun h ↦ by
            have := (Finset.mem_Icc.mp ((mem_nonconsecutiveSubsetsOfCard_iff.mp hT₂).1 h)).2
            omega
          have := congrArg (fun S : Finset ℕ ↦ S.erase (n + 2)) heq
          simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this

/-- The combinatorial identity `\sum_{k=0}^n \binom{n + 1 - k}{k} = F_{n+2}`. -/
theorem sum_choose_sub_eq_fib (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), Nat.choose (n + 1 - k) k = Nat.fib (n + 2) := by
  have hpart : nonconsecutiveSubsets n =
      (Finset.range (n + 1)).biUnion (nonconsecutiveSubsetsOfCard n) := by
    ext S
    simp only [mem_nonconsecutiveSubsets_iff, Finset.mem_biUnion, Finset.mem_range,
      mem_nonconsecutiveSubsetsOfCard_iff]
    constructor
    · rintro ⟨hsub, hnc⟩
      refine ⟨S.card, ?_, hsub, hnc, rfl⟩
      have hcard := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hcard
      omega
    · rintro ⟨_, _, hsub, hnc, _⟩
      exact ⟨hsub, hnc⟩
  have hdisj : ((Finset.range (n + 1) : Set ℕ)).PairwiseDisjoint
      (nonconsecutiveSubsetsOfCard n) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro S hSi hSj
    exact hij ((mem_nonconsecutiveSubsetsOfCard_iff.mp hSi).2.2.symm.trans
      (mem_nonconsecutiveSubsetsOfCard_iff.mp hSj).2.2)
  rw [← card_nonconsecutiveSubsets, hpart, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun k _ ↦ (card_nonconsecutiveSubsetsOfCard n k).symm

/-- The finite set of nonconsecutive subsets of the integer interval `Finset.Icc a b`. -/
abbrev nonconsecutiveIcc (a b : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc a b).nonconsecutiveSubsets

theorem mem_nonconsecutiveIcc_iff {a b : ℕ} {S : Finset ℕ} :
    S ∈ nonconsecutiveIcc a b ↔ S ⊆ Finset.Icc a b ∧ IsNonconsecutive S :=
  Finset.mem_nonconsecutiveSubsets_iff

/-- The finite set of `k`-element nonconsecutive subsets of `Finset.Icc a b`. -/
def nonconsecutiveIccOfCard (a b k : ℕ) : Finset (Finset ℕ) :=
  (nonconsecutiveIcc a b).filter fun S ↦ S.card = k

/-- Defining equation for `nonconsecutiveIccOfCard`. -/
theorem nonconsecutiveIccOfCard_def (a b k : ℕ) :
    nonconsecutiveIccOfCard a b k =
      (nonconsecutiveIcc a b).filter fun S ↦ S.card = k := by
  rw [nonconsecutiveIccOfCard]

@[simp]
theorem mem_nonconsecutiveIccOfCard_iff {a b k : ℕ} {S : Finset ℕ} :
    S ∈ nonconsecutiveIccOfCard a b k ↔
      S ⊆ Finset.Icc a b ∧ IsNonconsecutive S ∧ S.card = k := by
  simp [nonconsecutiveIccOfCard, and_assoc]

private lemma map_addRightEmbedding_Icc {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b + 1) :
    (Finset.Icc 1 (b + 1 - a)).map (addRightEmbedding (a - 1)) = Finset.Icc a b := by
  ext x
  simp only [Finset.mem_map, Finset.mem_Icc, addRightEmbedding_apply]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨by omega, by omega⟩, fun hx ↦ ?_⟩
  exact ⟨x - (a - 1), ⟨by omega, by omega⟩, by omega⟩

/-- Shifting `Finset.Icc 1 (b + 1 - a)` by `a - 1` gives a bijection with `nonconsecutiveIcc a b`
when `1 ≤ a` and `a ≤ b + 1`. -/
def nonconsecutiveSubsetsEquivIcc {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b + 1) :
    nonconsecutiveSubsets (b + 1 - a) ≃ nonconsecutiveIcc a b :=
  (Finset.nonconsecutiveSubsetsShiftEquiv (Finset.Icc 1 (b + 1 - a)) (a - 1)).trans
    (Equiv.subtypeEquivRight fun _ ↦ by rw [map_addRightEmbedding_Icc ha hab])

@[simp]
theorem coe_nonconsecutiveSubsetsEquivIcc_apply {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b + 1)
    (S : nonconsecutiveSubsets (b + 1 - a)) :
    (nonconsecutiveSubsetsEquivIcc ha hab S : Finset ℕ) =
      S.1.map (addRightEmbedding (a - 1)) := by
  simp [nonconsecutiveSubsetsEquivIcc]

/-- The number of nonconsecutive subsets of `Finset.Icc a b` is `F_{b + 3 - a}` when
`a ≤ b + 1`. -/
theorem card_nonconsecutiveIcc {a b : ℕ} (hab : a ≤ b + 1) :
    (nonconsecutiveIcc a b).card = Nat.fib (b + 3 - a) :=
  Finset.card_nonconsecutiveSubsets_Icc a b (by omega)

/-- The number of `k`-element nonconsecutive subsets of `Finset.Icc a b` is
`\binom{b + 2 - a - k}{k}` when `1 ≤ a ≤ b + 1`. -/
theorem card_nonconsecutiveIccOfCard {a b k : ℕ} (ha : 1 ≤ a) (hab : a ≤ b + 1) :
    (nonconsecutiveIccOfCard a b k).card = Nat.choose (b + 2 - a - k) k := by
  have hcard : (nonconsecutiveIccOfCard a b k).card =
      (nonconsecutiveSubsetsOfCard (b + 1 - a) k).card := by
    refine (Finset.card_bij (fun T _ ↦ T.map (addRightEmbedding (a - 1))) ?_ ?_ ?_).symm
    · intro T hT
      rcases mem_nonconsecutiveSubsetsOfCard_iff.mp hT with ⟨hsub, hnc, hk⟩
      refine mem_nonconsecutiveIccOfCard_iff.mpr ⟨?_, ?_, ?_⟩
      · rw [← map_addRightEmbedding_Icc ha hab]
        exact Finset.map_subset_map.mpr hsub
      · exact (Finset.isNonconsecutive_map_addRightEmbedding (a - 1)).mpr hnc
      · rw [Finset.card_map, hk]
    · intro T₁ _ T₂ _ heq
      exact Finset.map_injective (addRightEmbedding (a - 1)) heq
    · intro S hS
      rcases mem_nonconsecutiveIccOfCard_iff.mp hS with ⟨hsub, hnc, hk⟩
      let S' : nonconsecutiveIcc a b := ⟨S, mem_nonconsecutiveIcc_iff.mpr ⟨hsub, hnc⟩⟩
      let T := ((nonconsecutiveSubsetsEquivIcc ha hab).symm S').1
      have hT_sub_nc := mem_nonconsecutiveSubsets_iff.mp
        ((nonconsecutiveSubsetsEquivIcc ha hab).symm S').2
      have hmap : T.map (addRightEmbedding (a - 1)) = S := by
        rw [← coe_nonconsecutiveSubsetsEquivIcc_apply ha hab, Equiv.apply_symm_apply]
      refine ⟨T, mem_nonconsecutiveSubsetsOfCard_iff.mpr ⟨hT_sub_nc.1, hT_sub_nc.2, ?_⟩, hmap⟩
      rw [← Finset.card_map (addRightEmbedding (a - 1)), hmap, hk]
  rw [hcard, card_nonconsecutiveSubsetsOfCard]
  congr 1
  omega

/-- Count of `k`-element nonconsecutive subsets of `Finset.Icc a b` NOT containing `a`
(for `1 ≤ a ≤ b`). -/
theorem card_nonconsecutiveIccOfCard_not_mem_left {a b k : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ((nonconsecutiveIccOfCard a b k).filter fun S ↦ a ∉ S).card =
      Nat.choose (b + 1 - a - k) k := by
  have heq : ((nonconsecutiveIccOfCard a b k).filter fun S ↦ a ∉ S) =
      nonconsecutiveIccOfCard (a + 1) b k := by
    ext S
    simp only [Finset.mem_filter, mem_nonconsecutiveIccOfCard_iff]
    constructor
    · rintro ⟨⟨hsub, hnc, hk⟩, haS⟩
      refine ⟨fun x hx ↦ ?_, hnc, hk⟩
      have hx' := Finset.mem_Icc.mp (hsub hx)
      have hne : x ≠ a := fun h ↦ haS (h ▸ hx)
      exact Finset.mem_Icc.mpr ⟨by omega, hx'.2⟩
    · rintro ⟨hsub, hnc, hk⟩
      refine ⟨⟨fun x hx ↦ ?_, hnc, hk⟩, fun haS ↦ ?_⟩
      · have hx' := Finset.mem_Icc.mp (hsub hx)
        exact Finset.mem_Icc.mpr ⟨by omega, hx'.2⟩
      · have := (Finset.mem_Icc.mp (hsub haS)).1
        omega
  have ha' : 1 ≤ a + 1 := by omega
  have hab' : a + 1 ≤ b + 1 := by omega
  rw [heq, card_nonconsecutiveIccOfCard ha' hab']
  congr 1
  omega

/-- Count of `(k + 1)`-element nonconsecutive subsets of `Finset.Icc a b` CONTAINING `a`
(for `1 ≤ a ≤ b`). -/
theorem card_nonconsecutiveIccOfCard_mem_left {a b k : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ((nonconsecutiveIccOfCard a b (k + 1)).filter fun S ↦ a ∈ S).card =
      Nat.choose (b - a - k) k := by
  by_cases hlen : a + 2 ≤ b + 1
  · have hbij : ((nonconsecutiveIccOfCard a b (k + 1)).filter fun S ↦ a ∈ S).card =
        (nonconsecutiveIccOfCard (a + 2) b k).card := by
      refine Finset.card_bij (fun S _ ↦ S.erase a) ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_filter, mem_nonconsecutiveIccOfCard_iff] at hS
        rcases hS with ⟨⟨hsub, hnc, hk⟩, haS⟩
        rw [mem_nonconsecutiveIccOfCard_iff]
        refine ⟨fun x hx ↦ ?_, hnc.erase a, by rw [Finset.card_erase_of_mem haS, hk]; simp⟩
        rw [Finset.mem_erase] at hx
        have hx' := Finset.mem_Icc.mp (hsub hx.2)
        have hne1 : x ≠ a + 1 := fun h ↦
          (Finset.isNonconsecutive_def S).mp hnc a haS (by simpa [h] using hx.2)
        exact Finset.mem_Icc.mpr ⟨by omega, hx'.2⟩
      · intro S₁ hS₁ S₂ hS₂ heq
        have ha1 := (Finset.mem_filter.mp hS₁).2
        have ha2 := (Finset.mem_filter.mp hS₂).2
        rw [← Finset.insert_erase ha1, ← Finset.insert_erase ha2, heq]
      · intro T hT
        rcases mem_nonconsecutiveIccOfCard_iff.mp hT with ⟨hsub, hnc, hk⟩
        have haT : a ∉ T := fun h ↦ by
          have := (Finset.mem_Icc.mp (hsub h)).1
          omega
        refine ⟨insert a T, ?_, Finset.erase_insert haT⟩
        rw [Finset.mem_filter, mem_nonconsecutiveIccOfCard_iff]
        refine ⟨⟨fun x hx ↦ ?_, ?_, by rw [Finset.card_insert_of_notMem haT, hk]⟩,
          Finset.mem_insert_self a T⟩
        · rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_Icc.mpr ⟨le_rfl, hab⟩
          · have hx'' := Finset.mem_Icc.mp (hsub hx')
            exact Finset.mem_Icc.mpr ⟨by omega, hx''.2⟩
        · rw [isNonconsecutive_insert]
          refine ⟨hnc, fun h ↦ ?_, fun x hx ↦ ?_⟩
          · have := (Finset.mem_Icc.mp (hsub h)).1
            omega
          · have := (Finset.mem_Icc.mp (hsub hx)).1
            omega
    have ha' : 1 ≤ a + 2 := by omega
    rw [hbij, card_nonconsecutiveIccOfCard ha' hlen]
    congr 1
    omega
  · rcases k with _ | k
    · have hsing : ((nonconsecutiveIccOfCard a b 1).filter fun S ↦ a ∈ S) = {{a}} := by
        ext S
        simp only [Finset.mem_filter, mem_nonconsecutiveIccOfCard_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨_, _, hcard⟩, haS⟩
          exact (Finset.card_eq_one.mp hcard).elim fun x hx ↦ by
            subst hx
            simp only [Finset.mem_singleton] at haS
            rw [haS]
        · rintro rfl
          exact ⟨⟨Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩),
            Finset.isNonconsecutive_singleton a, Finset.card_singleton a⟩,
            Finset.mem_singleton_self a⟩
      rw [hsing, Finset.card_singleton, Nat.choose_zero_right]
    · have hzero : ((nonconsecutiveIccOfCard a b (k + 2)).filter fun S ↦ a ∈ S) = ∅ := by
        ext S
        simp only [Finset.mem_filter, mem_nonconsecutiveIccOfCard_iff, Finset.notMem_empty,
          iff_false, not_and]
        rintro ⟨hsub, _, hk⟩ _
        have hsub1 : S ⊆ {a} := by
          intro x hx
          have hx' := Finset.mem_Icc.mp (hsub hx)
          rw [Finset.mem_singleton]
          omega
        have hle := Finset.card_le_card hsub1
        rw [Finset.card_singleton, hk] at hle
        omega
      rw [hzero, Finset.card_empty]
      have hlt : b - a - (k + 1) < k + 1 := by omega
      exact (Nat.choose_eq_zero_of_lt hlt).symm

/-- Count of `k`-element nonconsecutive subsets of `Finset.Icc a b` NOT containing `b`
(for `1 ≤ a ≤ b`). -/
theorem card_nonconsecutiveIccOfCard_not_mem_right {a b k : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ((nonconsecutiveIccOfCard a b k).filter fun S ↦ b ∉ S).card =
      Nat.choose (b + 1 - a - k) k := by
  have heq : ((nonconsecutiveIccOfCard a b k).filter fun S ↦ b ∉ S) =
      nonconsecutiveIccOfCard a (b - 1) k := by
    ext S
    simp only [Finset.mem_filter, mem_nonconsecutiveIccOfCard_iff]
    constructor
    · rintro ⟨⟨hsub, hnc, hk⟩, hbS⟩
      refine ⟨fun x hx ↦ ?_, hnc, hk⟩
      have hx' := Finset.mem_Icc.mp (hsub hx)
      have hne : x ≠ b := fun h ↦ hbS (h ▸ hx)
      exact Finset.mem_Icc.mpr ⟨hx'.1, by omega⟩
    · rintro ⟨hsub, hnc, hk⟩
      refine ⟨⟨fun x hx ↦ ?_, hnc, hk⟩, fun hbS ↦ ?_⟩
      · have hx' := Finset.mem_Icc.mp (hsub hx)
        exact Finset.mem_Icc.mpr ⟨hx'.1, by omega⟩
      · have := (Finset.mem_Icc.mp (hsub hbS)).2
        omega
  have hab' : a ≤ (b - 1) + 1 := by omega
  rw [heq, card_nonconsecutiveIccOfCard ha hab']
  congr 1
  omega

/-- Count of `(k + 1)`-element nonconsecutive subsets of `Finset.Icc a b` CONTAINING `b`
(for `1 ≤ a ≤ b`). -/
theorem card_nonconsecutiveIccOfCard_mem_right {a b k : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ((nonconsecutiveIccOfCard a b (k + 1)).filter fun S ↦ b ∈ S).card =
      Nat.choose (b - a - k) k := by
  by_cases hlen : a + 2 ≤ b
  · have hbij : ((nonconsecutiveIccOfCard a b (k + 1)).filter fun S ↦ b ∈ S).card =
        (nonconsecutiveIccOfCard a (b - 2) k).card := by
      refine Finset.card_bij (fun S _ ↦ S.erase b) ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_filter, mem_nonconsecutiveIccOfCard_iff] at hS
        rcases hS with ⟨⟨hsub, hnc, hk⟩, hbS⟩
        rw [mem_nonconsecutiveIccOfCard_iff]
        refine ⟨fun x hx ↦ ?_, hnc.erase b, by rw [Finset.card_erase_of_mem hbS, hk]; simp⟩
        rw [Finset.mem_erase] at hx
        have hx' := Finset.mem_Icc.mp (hsub hx.2)
        have hne1 : x + 1 ≠ b := fun h ↦
          (Finset.isNonconsecutive_def S).mp hnc x hx.2 (by simpa [h] using hbS)
        exact Finset.mem_Icc.mpr ⟨hx'.1, by omega⟩
      · intro S₁ hS₁ S₂ hS₂ heq
        have hb1 := (Finset.mem_filter.mp hS₁).2
        have hb2 := (Finset.mem_filter.mp hS₂).2
        rw [← Finset.insert_erase hb1, ← Finset.insert_erase hb2, heq]
      · intro T hT
        rcases mem_nonconsecutiveIccOfCard_iff.mp hT with ⟨hsub, hnc, hk⟩
        have hbT : b ∉ T := fun h ↦ by
          have := (Finset.mem_Icc.mp (hsub h)).2
          omega
        refine ⟨insert b T, ?_, Finset.erase_insert hbT⟩
        rw [Finset.mem_filter, mem_nonconsecutiveIccOfCard_iff]
        refine ⟨⟨fun x hx ↦ ?_, ?_, by rw [Finset.card_insert_of_notMem hbT, hk]⟩,
          Finset.mem_insert_self b T⟩
        · rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_Icc.mpr ⟨hab, le_rfl⟩
          · have hx'' := Finset.mem_Icc.mp (hsub hx')
            exact Finset.mem_Icc.mpr ⟨hx''.1, by omega⟩
        · rw [isNonconsecutive_insert]
          refine ⟨hnc, fun h ↦ ?_, fun x hx ↦ ?_⟩
          · have := (Finset.mem_Icc.mp (hsub h)).2
            omega
          · have := (Finset.mem_Icc.mp (hsub hx)).2
            omega
    have hab' : a ≤ (b - 2) + 1 := by omega
    rw [hbij, card_nonconsecutiveIccOfCard ha hab']
    congr 1
    omega
  · rcases k with _ | k
    · have hsing : ((nonconsecutiveIccOfCard a b 1).filter fun S ↦ b ∈ S) = {{b}} := by
        ext S
        simp only [Finset.mem_filter, mem_nonconsecutiveIccOfCard_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨_, _, hcard⟩, hbS⟩
          exact (Finset.card_eq_one.mp hcard).elim fun x hx ↦ by
            subst hx
            simp only [Finset.mem_singleton] at hbS
            rw [hbS]
        · rintro rfl
          exact ⟨⟨Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩),
            Finset.isNonconsecutive_singleton b, Finset.card_singleton b⟩,
            Finset.mem_singleton_self b⟩
      rw [hsing, Finset.card_singleton, Nat.choose_zero_right]
    · have hzero : ((nonconsecutiveIccOfCard a b (k + 2)).filter fun S ↦ b ∈ S) = ∅ := by
        ext S
        simp only [Finset.mem_filter, mem_nonconsecutiveIccOfCard_iff, Finset.notMem_empty,
          iff_false, not_and]
        rintro ⟨hsub, hnc, hk⟩ hbS
        have hsub1 : S ⊆ {b} := by
          intro x hx
          have hx' := Finset.mem_Icc.mp (hsub hx)
          rw [Finset.mem_singleton]
          by_contra hne
          have hx1 : x + 1 = b := by omega
          exact (Finset.isNonconsecutive_def S).mp hnc x hx (by simpa [hx1] using hbS)
        have hle := Finset.card_le_card hsub1
        rw [Finset.card_singleton, hk] at hle
        omega
      rw [hzero, Finset.card_empty]
      have hlt : b - a - (k + 1) < k + 1 := by omega
      exact (Nat.choose_eq_zero_of_lt hlt).symm

end Papers.arxiv_2312_09986
