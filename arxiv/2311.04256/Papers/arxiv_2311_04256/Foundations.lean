module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shizhan Lu, Zeshui Xu, Zhu Fu, Longsheng
   Cheng, Tongbin Yang, "Foundational theories of hesitant fuzzy sets and families of hesitant
   fuzzy sets", arXiv:2311.04256, https://arxiv.org/abs/2311.04256. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Title: Foundational theories of hesitant fuzzy sets and families of hesitant fuzzy sets
- Authors: Shizhan Lu, Zeshui Xu, Zhu Fu, Longsheng Cheng, Tongbin Yang
- Source: arXiv:2311.04256 (v4), https://arxiv.org/abs/2311.04256
- Copyright: Copyright © 2023–2025 Shizhan Lu, Zeshui Xu, Zhu Fu, Longsheng Cheng, Tongbin Yang
- License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided as-is without warranties; see Section 5 of CC BY 4.0.
- Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
- Non-endorsement notice: Adaptation is not endorsed by the original authors or licensors.
-/

public import Papers.arxiv_2311_04256.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Foundations of Hesitant Fuzzy Sets

This module formalizes the results of Sections 2.1 and 2.2 of `arXiv:2311.04256v4` on the core
carriers defined in `Papers.arxiv_2311_04256.Defs`, using only standard Lean axioms:

- Fuzzy-set inclusion characterization (`FuzzySet.subset_iff_union_eq_right`,
  `FuzzySet.subset_antisymm`).
- Involution, De Morgan, commutativity, and associativity laws for hesitant fuzzy elements and
  hesitant fuzzy sets (`thm8`, `thm8_1`–`thm8_5`).
- The Section 2.1 multiset consistency example (`multiset_consistency_example`,
  `hesitantFuzzySet_consistency_example`).
- The Section 2.2 critique of union-based inclusion (`HesitantFuzzyElement.union_eq_right_iff`,
  `HesitantFuzzyElement.not_union_eq_symm`, `HesitantFuzzySet.not_union_eq_symm`,
  `carlos_critique_example`).
- Descending-sort, arithmetic-mean, and best-subsequence properties
  (`multiset_le_sort_iff_le_card_filter`, `multiset_sort_le_sort_of_le`,
  `multiset_sort_ofList_of_pairwise`, `symbol2_example`).
- Subsequence and partition characterizations of `⊂_s`, `⊂_t`, and `⊂_{sot}`
  (`proadd_1`–`proadd_4`).
- The nine implication relations among `⊂_p`, `⊂_a`, `⊂_m`, `⊂_s`, `⊂_t`, and `⊂_n`
  (`pro9ch`, `pro9ch_1`–`pro9ch_9`).
- The six-scheme decision-making example (`ExamStartU`, `examstartH`, `examstart`,
  `examstart_1`–`examstart_6`).

## Source correspondence

- Section 2.1 (`A.tex:192-212`) → `thm8` (`thm8_1`–`thm8_5`), `multiset_consistency_example`,
  `hesitantFuzzySet_consistency_example`
- Section 2.2 (`A.tex:219-224`) → `FuzzySet.subset_iff_union_eq_right`,
  `HesitantFuzzyElement.union_eq_right_iff`, `HesitantFuzzyElement.not_union_eq_symm`,
  `carlos_critique_example`
- `\label{examstart}` (`A.tex:231-249`) → `ExamStartU`, `examstartH`, `examstart`
  (`examstart_1`–`examstart_6`)
- Symbols (1)–(2) (`A.tex:279-283`) → `HesitantFuzzyElement.bestSubmultiset_le`,
  `HesitantFuzzyElement.le_of_mem_sub_bestSubmultiset`, `symbol2_example`
- `\label{proadd}` (`A.tex:286-293`) → `proadd_1`, `proadd_2`, `proadd_3`, `proadd_4`
- `\label{pro9ch}` (`A.tex:299-331`) → `pro9ch` (`pro9ch_1`–`pro9ch_9`)
-/

public section

namespace Papers.arxiv_2311_04256

/-! ### Section 2.1: Fuzzy-Set Inclusion Properties -/

namespace FuzzySet

variable {U : Type*}

/-- For fuzzy sets `F₁` and `F₂`, `F₁ ⊂ F₂` holds if and only if `F₁ ∪ F₂ = F₂`. -/
theorem subset_iff_union_eq_right (F₁ F₂ : FuzzySet U) :
    F₁.Subset F₂ ↔ FuzzySet.union F₁ F₂ = F₂ :=
  sup_eq_right.symm

/-- Antisymmetry of fuzzy-set inclusion: `F₁ ⊂ F₂` and `F₂ ⊂ F₁` hold iff `F₁ = F₂`. -/
theorem subset_antisymm (F₁ F₂ : FuzzySet U) :
    (F₁.Subset F₂ ∧ F₂.Subset F₁) ↔ F₁ = F₂ :=
  le_antisymm_iff.symm

end FuzzySet

/-! ### Section 2.1: Algebraic Laws on `HesitantFuzzyElement` -/

namespace HesitantFuzzyElement

/-- Double complement of a hesitant fuzzy element: `(Sᶜ)ᶜ = S`. -/
@[simp] theorem compl_compl (S : HesitantFuzzyElement) : S.compl.compl = S := by
  ext1; simp

/-- De Morgan law for intersection of hesitant fuzzy elements: `(S₁ ∩ S₂)ᶜ = S₁ᶜ ∪ S₂ᶜ`. -/
theorem compl_inter (S₁ S₂ : HesitantFuzzyElement) :
    (S₁ ∩ S₂).compl = S₁.compl ∪ S₂.compl := by
  ext1
  rw [union_elems, compl_elems, inter_elems, compl_elems, compl_elems, ← Multiset.map_add,
    Multiset.filter_map]
  simp only [compl_lowerBound]
  congr 2; ext γ
  simp only [Function.comp_apply, le_min_iff, max_le_iff]
  constructor <;> intro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩

/-- De Morgan law for union of hesitant fuzzy elements: `(S₁ ∪ S₂)ᶜ = S₁ᶜ ∩ S₂ᶜ`. -/
theorem compl_union (S₁ S₂ : HesitantFuzzyElement) :
    (S₁ ∪ S₂).compl = S₁.compl ∩ S₂.compl := by
  calc
    (S₁ ∪ S₂).compl = (S₁.compl.compl ∪ S₂.compl.compl).compl := by simp
    _ = (S₁.compl ∩ S₂.compl).compl.compl := by rw [compl_inter]
    _ = S₁.compl ∩ S₂.compl := compl_compl _

/-- Commutativity of intersection for hesitant fuzzy elements. -/
theorem inter_comm (S₁ S₂ : HesitantFuzzyElement) : S₁ ∩ S₂ = S₂ ∩ S₁ := by
  ext1; simp [inter_elems, add_comm, min_comm]

/-- Commutativity of union for hesitant fuzzy elements. -/
theorem union_comm (S₁ S₂ : HesitantFuzzyElement) : S₁ ∪ S₂ = S₂ ∪ S₁ := by
  ext1; simp [union_elems, add_comm, max_comm]

/-- Associativity of union for hesitant fuzzy elements. -/
theorem union_assoc (S₁ S₂ S₃ : HesitantFuzzyElement) :
    (S₁ ∪ S₂) ∪ S₃ = S₁ ∪ (S₂ ∪ S₃) := by
  ext1
  simp only [union_elems, union_lowerBound, Multiset.filter_add, Multiset.filter_filter,
    max_assoc, add_assoc]
  have h12 : ∀ a,
      (max S₁.lowerBound (max S₂.lowerBound S₃.lowerBound) ≤ a ∧
          max S₁.lowerBound S₂.lowerBound ≤ a) ↔
        max S₁.lowerBound (max S₂.lowerBound S₃.lowerBound) ≤ a :=
    fun _ ↦ and_iff_left_of_imp (fun h ↦ le_trans (max_le_max_left _ (le_max_left _ _)) h)
  have h23 : ∀ a,
      (max S₁.lowerBound (max S₂.lowerBound S₃.lowerBound) ≤ a ∧
          max S₂.lowerBound S₃.lowerBound ≤ a) ↔
        max S₁.lowerBound (max S₂.lowerBound S₃.lowerBound) ≤ a :=
    fun _ ↦ and_iff_left_of_imp (fun h ↦ le_trans (le_max_right _ _) h)
  simp only [h12, h23]

/-- Associativity of intersection for hesitant fuzzy elements. -/
theorem inter_assoc (S₁ S₂ S₃ : HesitantFuzzyElement) :
    (S₁ ∩ S₂) ∩ S₃ = S₁ ∩ (S₂ ∩ S₃) := by
  calc
    (S₁ ∩ S₂) ∩ S₃ = ((S₁ ∩ S₂) ∩ S₃).compl.compl := (compl_compl _).symm
    _ = ((S₁.compl ∪ S₂.compl) ∪ S₃.compl).compl := by simp [compl_inter]
    _ = (S₁.compl ∪ (S₂.compl ∪ S₃.compl)).compl := by rw [union_assoc]
    _ = (S₁ ∩ (S₂ ∩ S₃)).compl.compl := by simp [compl_inter]
    _ = S₁ ∩ (S₂ ∩ S₃) := compl_compl _

/-- Critique of union-based inclusion: for hesitant fuzzy elements `S₁` and `S₂`, `S₁ ∪ S₂ = S₂`
holds if and only if every element of `S₁` is strictly less than `S₂⁻`, i.e., `S₁⁺ < S₂⁻`. -/
theorem union_eq_right_iff (S₁ S₂ : HesitantFuzzyElement) :
    S₁ ∪ S₂ = S₂ ↔ S₁.upperBound < S₂.lowerBound := by
  have hfilt₂ : S₂.elems.filter (fun x ↦ S₂.lowerBound ≤ x) = S₂.elems :=
    Multiset.filter_eq_self.mpr (fun _ hx ↦ S₂.lowerBound_le hx)
  constructor
  · intro h
    have hlb : max S₁.lowerBound S₂.lowerBound = S₂.lowerBound := by rw [← union_lowerBound, h]
    have helems : (S₁ ∪ S₂).elems = S₂.elems := congrArg HesitantFuzzyElement.elems h
    rw [union_elems, hlb, Multiset.filter_add, hfilt₂] at helems
    have hfilt₁ : S₁.elems.filter (fun x ↦ S₂.lowerBound ≤ x) = 0 := add_eq_right.mp helems
    by_contra hnot
    push Not at hnot
    have hmem : S₁.upperBound ∈ S₁.elems.filter (fun x ↦ S₂.lowerBound ≤ x) :=
      Multiset.mem_filter.mpr ⟨S₁.upperBound_mem, hnot⟩
    rw [hfilt₁] at hmem
    exact Multiset.notMem_zero _ hmem
  · intro hlt
    ext1
    have hlb : max S₁.lowerBound S₂.lowerBound = S₂.lowerBound :=
      max_eq_right (le_of_lt (lt_of_le_of_lt S₁.lowerBound_le_upperBound hlt))
    have hfilt₁ : S₁.elems.filter (fun x ↦ S₂.lowerBound ≤ x) = 0 :=
      Multiset.filter_eq_nil.mpr (fun _ hx ↦
        not_le_of_gt (lt_of_le_of_lt (S₁.le_upperBound hx) hlt))
    rw [union_elems, hlb, Multiset.filter_add, hfilt₁, hfilt₂, zero_add]

/-- Failure of antisymmetry for union-based inclusion: `S₁ ∪ S₂ = S₂` and `S₂ ∪ S₁ = S₁` cannot
hold simultaneously for any hesitant fuzzy elements `S₁` and `S₂`. -/
theorem not_union_eq_symm (S₁ S₂ : HesitantFuzzyElement) :
    ¬ (S₁ ∪ S₂ = S₂ ∧ S₂ ∪ S₁ = S₁) := by
  rintro ⟨h₁, h₂⟩
  have hlt₁ := (union_eq_right_iff S₁ S₂).mp h₁
  have hlt₂ := (union_eq_right_iff S₂ S₁).mp h₂
  linarith [S₁.lowerBound_le_upperBound, S₂.lowerBound_le_upperBound]

end HesitantFuzzyElement

/-! ### Section 2.1: Algebraic Laws and `\label{thm8}` on `HesitantFuzzySet` -/

namespace HesitantFuzzySet

variable {U : Type*}

/-- Double complement of a hesitant fuzzy set: `(Aᶜ)ᶜ = A`. -/
@[simp] theorem compl_compl (A : HesitantFuzzySet U) : A.compl.compl = A :=
  funext fun x ↦ HesitantFuzzyElement.compl_compl (A x)

/-- De Morgan law for intersection of hesitant fuzzy sets: `(A ∩ B)ᶜ = Aᶜ ∪ Bᶜ`. -/
theorem compl_inter (A B : HesitantFuzzySet U) : (A ∩ B).compl = A.compl ∪ B.compl :=
  funext fun x ↦ HesitantFuzzyElement.compl_inter (A x) (B x)

/-- De Morgan law for union of hesitant fuzzy sets: `(A ∪ B)ᶜ = Aᶜ ∩ Bᶜ`. -/
theorem compl_union (A B : HesitantFuzzySet U) : (A ∪ B).compl = A.compl ∩ B.compl :=
  funext fun x ↦ HesitantFuzzyElement.compl_union (A x) (B x)

/-- Commutativity of intersection for hesitant fuzzy sets: `A ∩ B = B ∩ A`. -/
theorem inter_comm (A B : HesitantFuzzySet U) : A ∩ B = B ∩ A :=
  funext fun x ↦ HesitantFuzzyElement.inter_comm (A x) (B x)

/-- Commutativity of union for hesitant fuzzy sets: `A ∪ B = B ∪ A`. -/
theorem union_comm (A B : HesitantFuzzySet U) : A ∪ B = B ∪ A :=
  funext fun x ↦ HesitantFuzzyElement.union_comm (A x) (B x)

/-- Associativity of intersection for hesitant fuzzy sets: `(A ∩ B) ∩ C = A ∩ (B ∩ C)`. -/
theorem inter_assoc (A B C : HesitantFuzzySet U) : (A ∩ B) ∩ C = A ∩ (B ∩ C) :=
  funext fun x ↦ HesitantFuzzyElement.inter_assoc (A x) (B x) (C x)

/-- Associativity of union for hesitant fuzzy sets: `(A ∪ B) ∪ C = A ∪ (B ∪ C)`. -/
theorem union_assoc (A B C : HesitantFuzzySet U) : (A ∪ B) ∪ C = A ∪ (B ∪ C) :=
  funext fun x ↦ HesitantFuzzyElement.union_assoc (A x) (B x) (C x)

/-- On any non-empty universe `U`, `H₁ ∪ H₂ = H₂` and `H₂ ∪ H₁ = H₁` cannot hold
simultaneously. -/
theorem not_union_eq_symm [Nonempty U] (H₁ H₂ : HesitantFuzzySet U) :
    ¬ (H₁ ∪ H₂ = H₂ ∧ H₂ ∪ H₁ = H₁) := by
  rintro ⟨h₁, h₂⟩
  obtain ⟨x⟩ := ‹Nonempty U›
  exact HesitantFuzzyElement.not_union_eq_symm (H₁ x) (H₂ x) ⟨congrFun h₁ x, congrFun h₂ x⟩

end HesitantFuzzySet

section Thm8

open scoped HesitantFuzzySet

variable {U : Type*}

/-- Part (1) of `\label{thm8}`: `(Aᶜ)ᶜ = A`. -/
theorem thm8_1 (A : HesitantFuzzySet U) : A.compl.compl = A := HesitantFuzzySet.compl_compl A

/-- Part (2) of `\label{thm8}`: `(A ∩ B)ᶜ = Aᶜ ∪ Bᶜ`. -/
theorem thm8_2 (A B : HesitantFuzzySet U) : (A ∩ B).compl = A.compl ∪ B.compl :=
  HesitantFuzzySet.compl_inter A B

/-- Part (3) of `\label{thm8}`: `(A ∪ B)ᶜ = Aᶜ ∩ Bᶜ`. -/
theorem thm8_3 (A B : HesitantFuzzySet U) : (A ∪ B).compl = A.compl ∩ B.compl :=
  HesitantFuzzySet.compl_union A B

/-- Part (4) of `\label{thm8}`: `A ∩ B = B ∩ A` and `A ∪ B = B ∪ A`. -/
theorem thm8_4 (A B : HesitantFuzzySet U) : A ∩ B = B ∩ A ∧ A ∪ B = B ∪ A :=
  ⟨HesitantFuzzySet.inter_comm A B, HesitantFuzzySet.union_comm A B⟩

/-- Part (5) of `\label{thm8}`: `(A ∩ B) ∩ C = A ∩ (B ∩ C)` and `(A ∪ B) ∪ C = A ∪ (B ∪ C)`. -/
theorem thm8_5 (A B C : HesitantFuzzySet U) :
    (A ∩ B) ∩ C = A ∩ (B ∩ C) ∧ (A ∪ B) ∪ C = A ∪ (B ∪ C) :=
  ⟨HesitantFuzzySet.inter_assoc A B C, HesitantFuzzySet.union_assoc A B C⟩

/-- Combined statement of `\label{thm8}`: involution, De Morgan, commutativity, and
associativity laws for hesitant fuzzy sets `A, B, C ∈ HF(U)`. -/
theorem thm8 (A B C : HesitantFuzzySet U) :
    A.compl.compl = A ∧
      (A ∩ B).compl = A.compl ∪ B.compl ∧
      (A ∪ B).compl = A.compl ∩ B.compl ∧
      (A ∩ B = B ∩ A ∧ A ∪ B = B ∪ A) ∧
      ((A ∩ B) ∩ C = A ∩ (B ∩ C) ∧ (A ∪ B) ∪ C = A ∪ (B ∪ C)) :=
  ⟨thm8_1 A, thm8_2 A B, thm8_3 A B, thm8_4 A B, thm8_5 A B C⟩

end Thm8

/-! ### Section 2.1 Consistency Example and Section 2.2 Critique Example -/

private def mkHFE₂ (a b : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    HesitantFuzzyElement :=
  HesitantFuzzyElement.ofList [a, b] (List.cons_ne_nil _ _) (by
    rintro h hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl <;> assumption)

private def mkHFE₃ (a b c : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) : HesitantFuzzyElement :=
  HesitantFuzzyElement.ofList [a, b, c] (List.cons_ne_nil _ _) (by
    rintro h hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl <;> assumption)

private def mkHFE₄ (a b c d : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hd : d ∈ Set.Icc (0 : ℝ) 1) : HesitantFuzzyElement :=
  HesitantFuzzyElement.ofList [a, b, c, d] (List.cons_ne_nil _ _) (by
    rintro h hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl <;> assumption)

/-- Two-point universe `U = {x, y}` for the hesitant fuzzy set consistency example. -/
inductive ConsistencyU : Type
  | x | y
  deriving DecidableEq

/-- Hesitant fuzzy set `A = {0.6, 0.5, 0.3}/x + {0.5, 0.3, 0.2}/y`. -/
def consistencyA : HesitantFuzzySet ConsistencyU
  | .x => mkHFE₃ 0.6 0.5 0.3 (by norm_num) (by norm_num) (by norm_num)
  | .y => mkHFE₃ 0.5 0.3 0.2 (by norm_num) (by norm_num) (by norm_num)

/-- Hesitant fuzzy set `B = {0.3, 0.6, 0.5}/x + {0.2, 0.5, 0.3}/y` (reordering of `A`). -/
def consistencyB : HesitantFuzzySet ConsistencyU
  | .x => mkHFE₃ 0.3 0.6 0.5 (by norm_num) (by norm_num) (by norm_num)
  | .y => mkHFE₃ 0.2 0.5 0.3 (by norm_num) (by norm_num) (by norm_num)

/-- Hesitant fuzzy set `C = {0.3, 0.3, 0.6, 0.5}/x + {0.2, 0.5, 0.3}/y` (extra multiplicity). -/
def consistencyC : HesitantFuzzySet ConsistencyU
  | .x => mkHFE₄ 0.3 0.3 0.6 0.5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  | .y => mkHFE₃ 0.2 0.5 0.3 (by norm_num) (by norm_num) (by norm_num)

/-- Multiset consistency example: `{0.6, 0.5, 0.3} = {0.3, 0.6, 0.5}` as multisets
(order-independent), whereas `{0.3, 0.3, 0.6, 0.5} ≠ {0.6, 0.5, 0.3}` (multiplicity-sensitive). -/
theorem multiset_consistency_example :
    ({(0.6 : ℝ), 0.5, 0.3} : Multiset ℝ) = {0.3, 0.6, 0.5} ∧
      ({(0.3 : ℝ), 0.3, 0.6, 0.5} : Multiset ℝ) ≠ {0.6, 0.5, 0.3} := by
  refine ⟨?_, ?_⟩
  · simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero]
    rw [Multiset.cons_swap 0.3 0.6, Multiset.cons_inj_right, Multiset.cons_swap 0.3 0.5]
  · intro h
    have hc := congrArg Multiset.card h
    norm_num at hc

/-- Hesitant fuzzy set consistency example over `U = {x, y}`: `B = A` while `C ≠ A`. -/
theorem hesitantFuzzySet_consistency_example :
    consistencyB = consistencyA ∧ consistencyC ≠ consistencyA := by
  refine ⟨?_, ?_⟩
  · funext u
    cases u <;> ext1 <;>
      simp only [consistencyA, consistencyB, mkHFE₃, HesitantFuzzyElement.elems_ofList,
        ← Multiset.cons_coe, Multiset.coe_nil]
    · rw [Multiset.cons_swap 0.3 0.6, Multiset.cons_inj_right, Multiset.cons_swap 0.3 0.5]
    · rw [Multiset.cons_swap 0.2 0.5, Multiset.cons_inj_right, Multiset.cons_swap 0.2 0.3]
  · intro h
    have hc := congrArg (fun H : HesitantFuzzySet ConsistencyU ↦ (H .x).card) h
    simp [consistencyC, consistencyA, mkHFE₃, mkHFE₄, HesitantFuzzyElement.card_def] at hc

/-- First hesitant fuzzy element `{0.1, 0.2, 0.5}` in the union-based inclusion critique. -/
def carlosH1 : HesitantFuzzyElement :=
  mkHFE₃ 0.1 0.2 0.5 (by norm_num) (by norm_num) (by norm_num)

/-- Second hesitant fuzzy element `{0.6, 0.7, 0.9}` in the union-based inclusion critique. -/
def carlosH2 : HesitantFuzzyElement :=
  mkHFE₃ 0.6 0.7 0.9 (by norm_num) (by norm_num) (by norm_num)

/-- Third hesitant fuzzy element `{0.1, 0.5, 0.8}` in the union-based inclusion critique. -/
def carlosH3 : HesitantFuzzyElement :=
  mkHFE₃ 0.1 0.5 0.8 (by norm_num) (by norm_num) (by norm_num)

/-- Concrete incomparability example for union-based inclusion: for `H₁ = {0.1, 0.2, 0.5}`,
`H₂ = {0.6, 0.7, 0.9}`, and `H₃ = {0.1, 0.5, 0.8}`, we have `H₁ ∪ H₂ = H₂`, whereas neither
`H₂ ∪ H₃ = H₃` nor `H₃ ∪ H₂ = H₂` holds. -/
theorem carlos_critique_example :
    carlosH1 ∪ carlosH2 = carlosH2 ∧
      carlosH2 ∪ carlosH3 ≠ carlosH3 ∧
      carlosH3 ∪ carlosH2 ≠ carlosH2 := by
  have h1u : carlosH1.upperBound ≤ 0.5 := by
    rw [HesitantFuzzyElement.upperBound_le_iff]
    intro h hh
    simp only [carlosH1, mkHFE₃, HesitantFuzzyElement.elems_ofList, Multiset.mem_coe,
      List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl <;> norm_num
  have h2l : (0.6 : ℝ) ≤ carlosH2.lowerBound := by
    rw [HesitantFuzzyElement.le_lowerBound_iff]
    intro h hh
    simp only [carlosH2, mkHFE₃, HesitantFuzzyElement.elems_ofList, Multiset.mem_coe,
      List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl <;> norm_num
  have h2u : (0.9 : ℝ) ≤ carlosH2.upperBound := carlosH2.le_upperBound (by simp [carlosH2, mkHFE₃])
  have h3l : carlosH3.lowerBound ≤ 0.1 := carlosH3.lowerBound_le (by simp [carlosH3, mkHFE₃])
  have h3u : (0.8 : ℝ) ≤ carlosH3.upperBound := carlosH3.le_upperBound (by simp [carlosH3, mkHFE₃])
  have h2l' : carlosH2.lowerBound ≤ 0.6 := carlosH2.lowerBound_le (by simp [carlosH2, mkHFE₃])
  refine ⟨(HesitantFuzzyElement.union_eq_right_iff carlosH1 carlosH2).mpr (by linarith), ?_, ?_⟩
  · intro h; linarith [(HesitantFuzzyElement.union_eq_right_iff carlosH2 carlosH3).mp h]
  · intro h; linarith [(HesitantFuzzyElement.union_eq_right_iff carlosH3 carlosH2).mp h]

/-! ### Multiset Sorting, Arithmetic Mean, and Truncated-Inclusion Asymmetry -/

private lemma list_sum_le_list_sum {L₁ L₂ : List ℝ} (hlen : L₁.length = L₂.length)
    (h : ∀ (i : ℕ) (hi : i < L₁.length), L₁[i]'hi ≤ L₂[i]'(by omega)) :
    L₁.sum ≤ L₂.sum := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons a₁ l₁ ih =>
    cases L₂ with
    | nil => simp at hlen
    | cons a₂ l₂ =>
      simp only [List.sum_cons]
      have ha : a₁ ≤ a₂ := h 0 (by simp)
      have hl : l₁.sum ≤ l₂.sum :=
        ih (by simpa using hlen) (fun i hi ↦ h (i + 1) (Nat.succ_lt_succ hi))
      linarith

private lemma list_le_getElem_iff_le_length_filter {L : List ℝ} (hL : L.Pairwise (· ≥ ·))
    (i : ℕ) (hi : i < L.length) (t : ℝ) :
    t ≤ L[i]'hi ↔ i + 1 ≤ (L.filter (t ≤ ·)).length := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    rw [List.pairwise_cons] at hL
    rcases hL with ⟨ha, hl⟩
    have hmem_le : ∀ x ∈ a :: l, x ≤ a := by
      rintro x hx
      rcases List.mem_cons.mp hx with rfl | hxl
      · exact le_rfl
      · exact ha x hxl
    by_cases hta : t ≤ a
    · rw [List.filter_cons_of_pos (by simpa using hta), List.length_cons]
      cases i with
      | zero => simp [hta]
      | succ j =>
        simp only [List.getElem_cons_succ, Nat.add_le_add_iff_right]
        exact ih hl j (Nat.lt_of_succ_lt_succ hi)
    · constructor
      · intro hti
        exact (hta (le_trans hti (hmem_le _ (List.getElem_mem hi)))).elim
      · intro hlen
        have hpos : 0 < ((a :: l).filter (t ≤ ·)).length := by omega
        obtain ⟨x, hx⟩ := List.length_pos_iff_exists_mem.mp hpos
        rw [List.mem_filter] at hx
        exact (hta (le_trans (by simpa using hx.2) (hmem_le x hx.1))).elim

/-- Counting characterization of the `i`-th element in the descending sort of a multiset `s`:
`t ≤ (s.sort (· ≥ ·))[i]` holds if and only if `i + 1 ≤ (s.filter (t ≤ ·)).card`. -/
theorem multiset_le_sort_iff_le_card_filter (s : Multiset ℝ) (i : ℕ) (hi : i < s.card) (t : ℝ) :
    t ≤ (s.sort (· ≥ ·))[i]'(by simp [hi]) ↔ i + 1 ≤ (s.filter (t ≤ ·)).card := by
  have hiff :=
    list_le_getElem_iff_le_length_filter (s.pairwise_sort (· ≥ ·)) i (by simpa using hi) t
  have hcard : ((s.sort (· ≥ ·)).filter (t ≤ ·)).length = (s.filter (t ≤ ·)).card := by
    conv_rhs => rw [← Multiset.sort_eq (r := (· ≥ ·)) s]
    simpa [Multiset.coe_card] using
      congrArg Multiset.card (Multiset.filter_coe (t ≤ ·) (s.sort (· ≥ ·))).symm
  rwa [hcard] at hiff

/-- Monotonicity of descending multiset sort under submultiset inclusion `s₁ ≤ s₂`. -/
theorem multiset_sort_le_sort_of_le {s₁ s₂ : Multiset ℝ} (h : s₁ ≤ s₂) (i : ℕ)
    (hi : i < s₁.card) :
    (s₁.sort (· ≥ ·))[i]'(by simp [hi]) ≤
      (s₂.sort (· ≥ ·))[i]'(by
        simp only [Multiset.length_sort]
        exact lt_of_lt_of_le hi (Multiset.card_le_card h)) := by
  have hi₂ : i < s₂.card := lt_of_lt_of_le hi (Multiset.card_le_card h)
  rw [multiset_le_sort_iff_le_card_filter s₂ i hi₂]
  have h₁ : i + 1 ≤ (s₁.filter ((s₁.sort (· ≥ ·))[i]'(by simp [hi]) ≤ ·)).card :=
    (multiset_le_sort_iff_le_card_filter s₁ i hi _).mp le_rfl
  exact le_trans h₁ (Multiset.card_le_card (Multiset.filter_le_filter _ h))

/-- A list already sorted in descending order is fixed by `Multiset.sort (· ≥ ·)`. -/
theorem multiset_sort_ofList_of_pairwise {L : List ℝ} (hL : L.Pairwise (· ≥ ·)) :
    (Multiset.ofList L).sort (· ≥ ·) = L := by
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₂ h₁)
    (Multiset.pairwise_sort _ (· ≥ ·)) hL
  exact Multiset.coe_eq_coe.mp (Multiset.sort_eq (r := (· ≥ ·)) (Multiset.ofList L))

private lemma multiset_sum_map_one_sub (m : Multiset ℝ) :
    (m.map (fun γ ↦ 1 - γ)).sum = (m.card : ℝ) - m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one, ih]
    ring

namespace HesitantFuzzyElement

/-- The lower bound of a hesitant fuzzy element is at most its arithmetic mean. -/
theorem lowerBound_le_mean (S : HesitantFuzzyElement) : S.lowerBound ≤ S.mean := by
  rw [mean_def, le_div_iff₀ (Nat.cast_pos.mpr S.card_pos), mul_comm, ← nsmul_eq_mul, card_def]
  exact Multiset.card_nsmul_le_sum (fun _ hx ↦ S.lowerBound_le hx)

/-- The arithmetic mean of a hesitant fuzzy element is at most its upper bound. -/
theorem mean_le_upperBound (S : HesitantFuzzyElement) : S.mean ≤ S.upperBound := by
  rw [mean_def, div_le_iff₀ (Nat.cast_pos.mpr S.card_pos), mul_comm, ← nsmul_eq_mul, card_def]
  exact Multiset.sum_le_card_nsmul _ _ (fun _ hx ↦ S.le_upperBound hx)

/-- The arithmetic mean of the complement satisfies `mean[Sᶜ] = 1 - mean[S]`. -/
@[simp] theorem compl_mean (S : HesitantFuzzyElement) : S.compl.mean = 1 - S.mean := by
  have hpos : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr S.card_ne_zero
  rw [mean_def, mean_def, compl_card, compl_elems, multiset_sum_map_one_sub, ← card_def, sub_div,
    div_self hpos]

/-- Counting characterization of `S.descSeq[i]`: `t ≤ S.descSeq[i]` iff at least `i + 1`
elements of `S` are greater than or equal to `t`. -/
theorem le_descSeq_iff_le_card_filter (S : HesitantFuzzyElement) (i : ℕ) (hi : i < S.card)
    (t : ℝ) :
    t ≤ S.descSeq[i]'(by simp [hi]) ↔ i + 1 ≤ (S.elems.filter (t ≤ ·)).card :=
  multiset_le_sort_iff_le_card_filter S.elems i hi t

/-- As noted in `\label{def2}`(5), `S₁ ⊂_t S₂` and `S₂ ⊂_t S₁` cannot hold simultaneously. -/
theorem not_subsetT_symm (S₁ S₂ : HesitantFuzzyElement) :
    ¬ (S₁.SubsetT S₂ ∧ S₂.SubsetT S₁) := by
  rintro ⟨⟨h₁, _⟩, ⟨h₂, _⟩⟩
  exact Nat.lt_asymm h₁ h₂

end HesitantFuzzyElement

namespace HesitantFuzzySet

variable {U : Type*}

/-- On any non-empty universe `U`, `H₁ ⊂_t H₂` and `H₂ ⊂_t H₁` cannot hold simultaneously
(`\label{def2}`(5)). -/
theorem not_subsetT_symm [Nonempty U] (H₁ H₂ : HesitantFuzzySet U) :
    ¬ (H₁.SubsetT H₂ ∧ H₂.SubsetT H₁) := by
  rintro ⟨h₁, h₂⟩
  obtain ⟨x⟩ := ‹Nonempty U›
  exact HesitantFuzzyElement.not_subsetT_symm (H₁ x) (H₂ x) ⟨h₁ x, h₂ x⟩

end HesitantFuzzySet

/-! ### Symbol (2) Properties and `\label{proadd}` -/

/-- Definitional characterization of `SeqLe`. -/
theorem seqLe_def (W W' : List ℝ) :
    SeqLe W W' ↔
      W.length = W'.length ∧
        ∀ (i : ℕ) (hi : i < min W.length W'.length), W[i]'(by omega) ≤ W'[i]'(by omega) :=
  Iff.rfl

/-- Definitional characterization of `MultisetSeqLe`. -/
theorem multisetSeqLe_def (s₁ s₂ : Multiset ℝ) :
    MultisetSeqLe s₁ s₂ ↔ SeqLe (s₁.sort (· ≥ ·)) (s₂.sort (· ≥ ·)) :=
  Iff.rfl

namespace HesitantFuzzyElement

/-- Definitional equation for `bestSubseq`. -/
theorem bestSubseq_def (S : HesitantFuzzyElement) (q : ℕ) : S.bestSubseq q = S.descSeq.take q :=
  rfl

/-- Definitional equation for `bestSubmultiset`. -/
theorem bestSubmultiset_def (S : HesitantFuzzyElement) (q : ℕ) :
    S.bestSubmultiset q = Multiset.ofList (S.bestSubseq q) :=
  rfl

/-- The best `q`-submultiset is a submultiset of `S.elems`. -/
theorem bestSubmultiset_le (S : HesitantFuzzyElement) (q : ℕ) :
    S.bestSubmultiset q ≤ S.elems := by
  rw [bestSubmultiset_def, bestSubseq_def, ← S.ofList_descSeq, Multiset.coe_le]
  exact (List.take_sublist q S.descSeq).subperm

/-- Every remaining element in `S.elems - S.bestSubmultiset q` is at most every element in
`S.bestSubmultiset q`. -/
theorem le_of_mem_sub_bestSubmultiset (S : HesitantFuzzyElement) (q : ℕ) {w b : ℝ}
    (hw : w ∈ S.elems - S.bestSubmultiset q) (hb : b ∈ S.bestSubmultiset q) :
    w ≤ b := by
  have hdrop : S.elems - S.bestSubmultiset q = Multiset.ofList (S.descSeq.drop q) := by
    have h1 : S.elems = S.bestSubmultiset q + Multiset.ofList (S.descSeq.drop q) := by
      have h2 :
          Multiset.ofList (S.descSeq.take q) + Multiset.ofList (S.descSeq.drop q) =
            Multiset.ofList (S.descSeq.take q ++ S.descSeq.drop q) :=
        (Multiset.coe_add (S.descSeq.take q) (S.descSeq.drop q)).symm
      rw [bestSubmultiset_def, bestSubseq_def, h2, List.take_append_drop, S.ofList_descSeq]
    rw [h1, add_tsub_cancel_left]
  rw [hdrop, Multiset.mem_coe, List.mem_iff_getElem] at hw
  rw [bestSubmultiset_def, bestSubseq_def, Multiset.mem_coe, List.mem_iff_getElem] at hb
  rcases hw with ⟨j, hj, rfl⟩
  rcases hb with ⟨i, hi, rfl⟩
  rw [List.getElem_drop, List.getElem_take]
  rw [List.length_drop, S.length_descSeq] at hj
  rw [List.length_take, S.length_descSeq] at hi
  exact S.descSeq_antitone (lt_of_lt_of_le hi (min_le_right _ _)) (by omega) (by omega)

end HesitantFuzzyElement

/-- The hesitant fuzzy element `W = {0.9, 0.8, 0.7, 0.65, 0.6, 0.5}` illustrating best
`q`-subsequences. -/
def symbol2W : HesitantFuzzyElement :=
  HesitantFuzzyElement.ofList [0.9, 0.8, 0.7, 0.65, 0.6, 0.5] (by decide) (by
    intro h hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> norm_num)

/-- Concrete best `q`-subsequence example: for `W = {0.9, 0.8, 0.7, 0.65, 0.6, 0.5}`,
`W(2) = [0.9, 0.8]` and `W(3) = [0.9, 0.8, 0.7]`. -/
theorem symbol2_example :
    symbol2W.bestSubseq 2 = [0.9, 0.8] ∧ symbol2W.bestSubseq 3 = [0.9, 0.8, 0.7] := by
  have hd : symbol2W.descSeq = [0.9, 0.8, 0.7, 0.65, 0.6, 0.5] := by
    apply multiset_sort_ofList_of_pairwise
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, ge_iff_le]
    norm_num
  simp [HesitantFuzzyElement.bestSubseq_def, hd]

private lemma descSeq_le_of_multisetSeqLe {S₁ S₂ : HesitantFuzzyElement} {W : Multiset ℝ}
    (hW : W ≤ S₂.elems) (hseq : MultisetSeqLe S₁.elems W) (i : ℕ) (hi : i < min S₁.card S₂.card) :
    S₁.descSeq[i]'(by simp; omega) ≤ S₂.descSeq[i]'(by simp; omega) := by
  rcases hseq with ⟨hlen, hle⟩
  have hi₁ : i < S₁.card := lt_of_lt_of_le hi (min_le_left _ _)
  have hlen' : S₁.card = W.card := by
    simpa [HesitantFuzzyElement.card_def, Multiset.length_sort] using hlen
  have hiW : i < W.card := hlen' ▸ hi₁
  have himin : i < min (S₁.elems.sort (· ≥ ·)).length (W.sort (· ≥ ·)).length := by
    simp only [Multiset.length_sort]; exact lt_min hi₁ hiW
  exact le_trans (hle i himin) (multiset_sort_le_sort_of_le hW i hiW)

/-- Part (1) of `\label{proadd}`: there exists a submultiset `W ≤ S₂.elems` with `S₁.elems ≼ W`
and `|S₁| < |S₂|` if and only if `S₁ ⊂_t S₂`. -/
theorem proadd_1 (S₁ S₂ : HesitantFuzzyElement) :
    (∃ W ≤ S₂.elems, MultisetSeqLe S₁.elems W ∧ S₁.card < S₂.card) ↔ S₁.SubsetT S₂ := by
  constructor
  · rintro ⟨W, hW, hseq, hlt⟩
    exact ⟨hlt, fun i hi ↦ descSeq_le_of_multisetSeqLe hW hseq i hi⟩
  · rintro ⟨hlt, hle⟩
    refine ⟨S₂.bestSubmultiset S₁.card, S₂.bestSubmultiset_le S₁.card, ?_, hlt⟩
    have hsort : (S₂.bestSubmultiset S₁.card).sort (· ≥ ·) = S₂.bestSubseq S₁.card :=
      multiset_sort_ofList_of_pairwise S₂.descSeq_pairwise.take
    rw [multisetSeqLe_def, hsort]
    have hlen_best : (S₂.bestSubseq S₁.card).length = S₁.card :=
      S₂.length_bestSubseq_of_le (le_of_lt hlt)
    refine ⟨S₁.length_descSeq.trans hlen_best.symm, fun i hi ↦ ?_⟩
    have hi₁ : i < S₁.card := by
      have h1 := lt_of_lt_of_le hi (min_le_right _ _)
      rwa [hlen_best] at h1
    simpa [HesitantFuzzyElement.bestSubseq_def, HesitantFuzzyElement.descSeq_def,
      List.getElem_take] using hle i (lt_min hi₁ (lt_trans hi₁ hlt))

/-- Part (2) of `\label{proadd}`: if `W ≤ S₂.elems` is a submultiset with `S₁.elems ≼ W` and
`|S₁| = |S₂|`, then `S₁ ⊂_s S₂`. -/
theorem proadd_2 (S₁ S₂ : HesitantFuzzyElement) :
    (∃ W ≤ S₂.elems, MultisetSeqLe S₁.elems W ∧ S₁.card = S₂.card) → S₁.SubsetS S₂ := by
  rintro ⟨W, hW, hseq, heq⟩
  exact ⟨le_of_eq heq.symm, fun i hi ↦ descSeq_le_of_multisetSeqLe hW hseq i hi⟩

/-- Part (3) of `\label{proadd}`: for `q = min(|S₁|, |S₂|)`, the best `q`-subsequences satisfy
`S₁(q) ≼ S₂(q)` if and only if `S₁ ⊂_s S₂` or `S₁ ⊂_t S₂`. -/
theorem proadd_3 (S₁ S₂ : HesitantFuzzyElement) :
    SeqLe (S₁.bestSubseq (min S₁.card S₂.card)) (S₂.bestSubseq (min S₁.card S₂.card)) ↔
      (S₁.SubsetS S₂ ∨ S₁.SubsetT S₂) := by
  rw [← HesitantFuzzyElement.subsetSOT_def, HesitantFuzzyElement.subsetSOT_iff, seqLe_def]
  have hlen₁ : (S₁.bestSubseq (min S₁.card S₂.card)).length = min S₁.card S₂.card :=
    S₁.length_bestSubseq_of_le (min_le_left _ _)
  have hlen₂ : (S₂.bestSubseq (min S₁.card S₂.card)).length = min S₁.card S₂.card :=
    S₂.length_bestSubseq_of_le (min_le_right _ _)
  constructor
  · rintro ⟨_, hle⟩ i hi
    have hi' :
        i < min (S₁.bestSubseq (min S₁.card S₂.card)).length
          (S₂.bestSubseq (min S₁.card S₂.card)).length := by omega
    simpa [HesitantFuzzyElement.bestSubseq_def, List.getElem_take] using hle i hi'
  · intro hle
    refine ⟨hlen₁.trans hlen₂.symm, fun i hi ↦ ?_⟩
    have hi' : i < min S₁.card S₂.card := by omega
    simpa [HesitantFuzzyElement.bestSubseq_def, List.getElem_take] using hle i hi'

private lemma proadd_4_of_submultiset (S₁ S₂ : HesitantFuzzyElement) (K : Multiset ℝ)
    (hK₁ : K ≤ S₁.elems) (hK₂ : K ≤ S₂.elems)
    (h₁ : ∀ a ∈ S₁.elems - K, ∀ k ∈ K, a ≤ k)
    (h₃ : ∀ a ∈ S₁.elems - K, ∀ b ∈ S₂.elems - K, a ≤ b) :
    S₁.SubsetS S₂ ∨ S₁.SubsetT S₂ := by
  rw [← HesitantFuzzyElement.subsetSOT_def, HesitantFuzzyElement.subsetSOT_iff]
  intro i hi
  have hi₁ : i < S₁.card := lt_of_lt_of_le hi (min_le_left _ _)
  have hi₂ : i < S₂.card := lt_of_lt_of_le hi (min_le_right _ _)
  set t := S₁.descSeq[i]'(by simp [hi₁])
  rw [S₂.le_descSeq_iff_le_card_filter i hi₂ t]
  have ht₁ : i + 1 ≤ (S₁.elems.filter (t ≤ ·)).card :=
    (S₁.le_descSeq_iff_le_card_filter i hi₁ t).mp le_rfl
  by_cases hex : ∃ a ∈ S₁.elems - K, t ≤ a
  · rcases hex with ⟨a₀, ha₀, hta₀⟩
    have hall : ∀ x ∈ S₂.elems, t ≤ x := by
      intro x hx
      rw [← Multiset.sub_add_cancel hK₂, Multiset.mem_add] at hx
      rcases hx with hx₂ | hxK
      · exact le_trans hta₀ (h₃ a₀ ha₀ x hx₂)
      · exact le_trans hta₀ (h₁ a₀ ha₀ x hxK)
    rw [Multiset.filter_eq_self.mpr hall]
    exact hi₂
  · push Not at hex
    have hfilter_zero : (S₁.elems - K).filter (t ≤ ·) = 0 :=
      Multiset.filter_eq_nil.mpr fun a ha ↦ not_le_of_gt (hex a ha)
    have hcard_eq : (S₁.elems.filter (t ≤ ·)).card = (K.filter (t ≤ ·)).card := by
      conv_lhs => rw [← Multiset.sub_add_cancel hK₁, Multiset.filter_add, hfilter_zero, zero_add]
    rw [hcard_eq] at ht₁
    exact le_trans ht₁ (Multiset.card_le_card (Multiset.filter_le_filter _ hK₂))

/-- Part (4) of `\label{proadd}`: for `K = S₁.elems ∩ S₂.elems` non-empty, if
`sup(S₁ - K) ≤ inf(K)` and `sup(K) ≤ inf(S₂ - K)`, then `S₁ ⊂_s S₂` or `S₁ ⊂_t S₂`. -/
theorem proadd_4 (S₁ S₂ : HesitantFuzzyElement)
    (hKne : S₁.elems ∩ S₂.elems ≠ 0)
    (h₁ : ∀ a ∈ S₁.elems - (S₁.elems ∩ S₂.elems), ∀ k ∈ S₁.elems ∩ S₂.elems, a ≤ k)
    (h₂ : ∀ k ∈ S₁.elems ∩ S₂.elems, ∀ b ∈ S₂.elems - (S₁.elems ∩ S₂.elems), k ≤ b) :
    S₁.SubsetS S₂ ∨ S₁.SubsetT S₂ := by
  obtain ⟨k₀, hk₀⟩ := Multiset.exists_mem_of_ne_zero hKne
  exact proadd_4_of_submultiset S₁ S₂ (S₁.elems ∩ S₂.elems)
    Multiset.inter_le_left Multiset.inter_le_right h₁
    (fun a ha b hb ↦ le_trans (h₁ a ha k₀ hk₀) (h₂ k₀ hk₀ b hb))

/-! ### Implication Hierarchy -/

namespace HesitantFuzzyElement

/-- Element-level implication (1) of `\label{pro9ch}`: `S₁ ⊂_a S₂ → S₁ ⊂_p S₂`. -/
theorem subsetP_of_subsetA {S₁ S₂ : HesitantFuzzyElement} (h : S₁.SubsetA S₂) :
    S₁.SubsetP S₂ := h.1

/-- Element-level implication (3) of `\label{pro9ch}`: `S₁ ⊂_s S₂ → S₁ ⊂_a S₂`. -/
theorem subsetA_of_subsetS {S₁ S₂ : HesitantFuzzyElement} (h : S₁.SubsetS S₂) :
    S₁.SubsetA S₂ := by
  rcases (subsetS_iff S₁ S₂).mp h with ⟨hcard, hle⟩
  refine ⟨by simpa using hle 0 S₂.card_pos, ?_⟩
  have hlast₂ : S₂.card - 1 < S₂.card := Nat.sub_lt S₂.card_pos Nat.one_pos
  have hlast₁ : S₁.card - 1 < S₁.card := Nat.sub_lt S₁.card_pos Nat.one_pos
  calc
    S₁.lowerBound = S₁.descSeq[S₁.card - 1]'(by simp [hlast₁]) := S₁.descSeq_last.symm
    _ ≤ S₁.descSeq[S₂.card - 1]'(by simp; omega) :=
      S₁.descSeq_antitone (by omega) hlast₁ (Nat.sub_le_sub_right hcard 1)
    _ ≤ S₂.descSeq[S₂.card - 1]'(by simp [hlast₂]) := hle (S₂.card - 1) hlast₂
    _ = S₂.lowerBound := S₂.descSeq_last

/-- Element-level implication (2) of `\label{pro9ch}`: `S₁ ⊂_s S₂ → S₁ ⊂_p S₂`. -/
theorem subsetP_of_subsetS {S₁ S₂ : HesitantFuzzyElement} (h : S₁.SubsetS S₂) :
    S₁.SubsetP S₂ := (subsetA_of_subsetS h).1

/-- Element-level implication (4) of `\label{pro9ch}`: `S₁ ⊂_s S₂ → S₁ ⊂_m S₂`. -/
theorem subsetM_of_subsetS {S₁ S₂ : HesitantFuzzyElement} (h : S₁.SubsetS S₂) :
    S₁.SubsetM S₂ := by
  rcases (subsetS_iff S₁ S₂).mp h with ⟨hcard, hle⟩
  rw [subsetM_def, mean_def, div_le_iff₀ (Nat.cast_pos.mpr S₁.card_pos)]
  have hpos₂ : (0 : ℝ) < (S₂.card : ℝ) := Nat.cast_pos.mpr S₂.card_pos
  have hlast₂_lt₁ : S₂.card - 1 < S₁.card :=
    lt_of_lt_of_le (Nat.sub_lt S₂.card_pos Nat.one_pos) hcard
  have htake_sum : (S₁.descSeq.take S₂.card).sum ≤ S₂.elems.sum := by
    rw [← S₂.sum_descSeq]
    refine list_sum_le_list_sum (by simp [hcard]) (fun i hi ↦ ?_)
    have hi' : i < S₂.card := by simpa [hcard] using hi
    simpa [List.getElem_take] using hle i hi'
  have hsum₂ : S₂.elems.sum = (S₂.card : ℝ) * S₂.mean := by
    rw [mean_def, mul_div_cancel₀ _ hpos₂.ne']
  have hlast_le : S₁.descSeq[S₂.card - 1]'(by simp [hlast₂_lt₁]) ≤ S₂.mean := by
    have hmul :
        (Multiset.ofList (S₁.descSeq.take S₂.card)).card •
            S₁.descSeq[S₂.card - 1]'(by simp [hlast₂_lt₁]) ≤
          (Multiset.ofList (S₁.descSeq.take S₂.card)).sum := by
      refine Multiset.card_nsmul_le_sum (fun x hx ↦ ?_)
      rw [Multiset.mem_coe, List.mem_iff_getElem] at hx
      rcases hx with ⟨i, hi, rfl⟩
      rw [List.getElem_take]
      have hi' : i < S₂.card := by simpa [hcard] using hi
      exact S₁.descSeq_antitone (lt_of_lt_of_le hi' hcard) hlast₂_lt₁ (Nat.le_sub_one_of_lt hi')
    simp only [Multiset.coe_card, List.length_take, length_descSeq, min_eq_left hcard,
      nsmul_eq_mul, Multiset.sum_coe] at hmul
    exact le_of_mul_le_mul_left (by linarith) hpos₂
  have hdrop_sum :
      (S₁.descSeq.drop S₂.card).sum ≤ ((S₁.card - S₂.card : ℕ) : ℝ) * S₂.mean := by
    have hmul :
        (Multiset.ofList (S₁.descSeq.drop S₂.card)).sum ≤
          (Multiset.ofList (S₁.descSeq.drop S₂.card)).card • S₂.mean := by
      refine Multiset.sum_le_card_nsmul _ _ (fun x hx ↦ ?_)
      rw [Multiset.mem_coe, List.mem_iff_getElem] at hx
      rcases hx with ⟨j, hj, rfl⟩
      rw [List.getElem_drop]
      rw [List.length_drop, length_descSeq] at hj
      exact le_trans
        (S₁.descSeq_antitone hlast₂_lt₁ (by omega) (by have := S₂.card_pos; omega)) hlast_le
    simpa [Multiset.coe_card, List.length_drop, length_descSeq, nsmul_eq_mul, Multiset.sum_coe]
      using hmul
  have hsplit :
      S₁.elems.sum = (S₁.descSeq.take S₂.card).sum + (S₁.descSeq.drop S₂.card).sum := by
    rw [← S₁.sum_descSeq, ← List.sum_append, List.take_append_drop]
  have hcast : (S₂.card : ℝ) + ((S₁.card - S₂.card : ℕ) : ℝ) = (S₁.card : ℝ) := by
    exact_mod_cast Nat.add_sub_of_le hcard
  calc
    S₁.elems.sum = (S₁.descSeq.take S₂.card).sum + (S₁.descSeq.drop S₂.card).sum := hsplit
    _ ≤ (S₂.card : ℝ) * S₂.mean + ((S₁.card - S₂.card : ℕ) : ℝ) * S₂.mean := by linarith
    _ = ((S₂.card : ℝ) + ((S₁.card - S₂.card : ℕ) : ℝ)) * S₂.mean := by ring
    _ = S₂.mean * (S₁.card : ℝ) := by rw [hcast, mul_comm]

/-- Element-level implication (5) of `\label{pro9ch}`: `S₁ ⊂_t S₂ → S₁ ⊂_p S₂`. -/
theorem subsetP_of_subsetT {S₁ S₂ : HesitantFuzzyElement} (h : S₁.SubsetT S₂) :
    S₁.SubsetP S₂ := by
  rcases (subsetT_iff S₁ S₂).mp h with ⟨_, hle⟩
  simpa [subsetP_def] using hle 0 S₁.card_pos

/-- Element-level implication (6) of `\label{pro9ch}`: `S₁ ⊂_n S₂ → S₁ ⊂_p S₂`. -/
theorem subsetP_of_subsetN {S₁ S₂ : HesitantFuzzyElement} (h : S₁.SubsetN S₂) :
    S₁.SubsetP S₂ := le_trans h S₂.lowerBound_le_upperBound

/-- Element-level implication (7) of `\label{pro9ch}`: `S₁ ⊂_n S₂ → S₁ ⊂_a S₂`. -/
theorem subsetA_of_subsetN {S₁ S₂ : HesitantFuzzyElement} (h : S₁.SubsetN S₂) :
    S₁.SubsetA S₂ :=
  ⟨le_trans h S₂.lowerBound_le_upperBound, le_trans S₁.lowerBound_le_upperBound h⟩

/-- Element-level implication (8) of `\label{pro9ch}`: `S₁ ⊂_n S₂ → S₁ ⊂_m S₂`. -/
theorem subsetM_of_subsetN {S₁ S₂ : HesitantFuzzyElement} (h : S₁.SubsetN S₂) :
    S₁.SubsetM S₂ :=
  le_trans S₁.mean_le_upperBound (le_trans h S₂.lowerBound_le_mean)

/-- Element-level implication (9) of `\label{pro9ch}`: `S₁ ⊂_n S₂ → S₁ ⊂_s S₂ ∨ S₁ ⊂_t S₂`. -/
theorem subsetSOT_of_subsetN {S₁ S₂ : HesitantFuzzyElement} (h : S₁.SubsetN S₂) :
    S₁.SubsetSOT S₂ := by
  rw [subsetSOT_iff]
  intro i hi
  have hi₁ : i < S₁.card := lt_of_lt_of_le hi (min_le_left _ _)
  have hi₂ : i < S₂.card := lt_of_lt_of_le hi (min_le_right _ _)
  have h1 : S₁.descSeq[i]'(by simp [hi₁]) ≤ S₁.upperBound :=
    S₁.le_upperBound ((S₁.mem_descSeq).mp (List.getElem_mem (by simp [hi₁])))
  have h2 : S₂.lowerBound ≤ S₂.descSeq[i]'(by simp [hi₂]) :=
    S₂.lowerBound_le ((S₂.mem_descSeq).mp (List.getElem_mem (by simp [hi₂])))
  exact le_trans h1 (le_trans h h2)

end HesitantFuzzyElement

section Pro9ch

variable {U : Type*}

/-- Part (1) of `\label{pro9ch}`: if `A ⊂_a B`, then `A ⊂_p B`. -/
theorem pro9ch_1 {A B : HesitantFuzzySet U} (h : A.SubsetA B) : A.SubsetP B :=
  fun x ↦ HesitantFuzzyElement.subsetP_of_subsetA (h x)

/-- Part (2) of `\label{pro9ch}`: if `A ⊂_s B`, then `A ⊂_p B`. -/
theorem pro9ch_2 {A B : HesitantFuzzySet U} (h : A.SubsetS B) : A.SubsetP B :=
  fun x ↦ HesitantFuzzyElement.subsetP_of_subsetS (h x)

/-- Part (3) of `\label{pro9ch}`: if `A ⊂_s B`, then `A ⊂_a B`. -/
theorem pro9ch_3 {A B : HesitantFuzzySet U} (h : A.SubsetS B) : A.SubsetA B :=
  fun x ↦ HesitantFuzzyElement.subsetA_of_subsetS (h x)

/-- Part (4) of `\label{pro9ch}`: if `A ⊂_s B`, then `A ⊂_m B`. -/
theorem pro9ch_4 {A B : HesitantFuzzySet U} (h : A.SubsetS B) : A.SubsetM B :=
  fun x ↦ HesitantFuzzyElement.subsetM_of_subsetS (h x)

/-- Part (5) of `\label{pro9ch}`: if `A ⊂_t B`, then `A ⊂_p B`. -/
theorem pro9ch_5 {A B : HesitantFuzzySet U} (h : A.SubsetT B) : A.SubsetP B :=
  fun x ↦ HesitantFuzzyElement.subsetP_of_subsetT (h x)

/-- Part (6) of `\label{pro9ch}`: if `A ⊂_n B`, then `A ⊂_p B`. -/
theorem pro9ch_6 {A B : HesitantFuzzySet U} (h : A.SubsetN B) : A.SubsetP B :=
  fun x ↦ HesitantFuzzyElement.subsetP_of_subsetN (h x)

/-- Part (7) of `\label{pro9ch}`: if `A ⊂_n B`, then `A ⊂_a B`. -/
theorem pro9ch_7 {A B : HesitantFuzzySet U} (h : A.SubsetN B) : A.SubsetA B :=
  fun x ↦ HesitantFuzzyElement.subsetA_of_subsetN (h x)

/-- Part (8) of `\label{pro9ch}`: if `A ⊂_n B`, then `A ⊂_m B`. -/
theorem pro9ch_8 {A B : HesitantFuzzySet U} (h : A.SubsetN B) : A.SubsetM B :=
  fun x ↦ HesitantFuzzyElement.subsetM_of_subsetN (h x)

/-- Part (9) of `\label{pro9ch}`: if `A ⊂_n B`, then for every `x ∈ U`, either
`A(x) ⊂_s B(x)` or `A(x) ⊂_t B(x)` holds. -/
theorem pro9ch_9 {A B : HesitantFuzzySet U} (h : A.SubsetN B) :
    ∀ x : U, (A x).SubsetS (B x) ∨ (A x).SubsetT (B x) :=
  fun x ↦ HesitantFuzzyElement.subsetSOT_of_subsetN (h x)

/-- Set-level `⊂_{sot}` formulation of Part (9) of `\label{pro9ch}`: if `A ⊂_n B`, then
`A ⊂_{sot} B`. -/
theorem HesitantFuzzySet.subsetSOT_of_subsetN {A B : HesitantFuzzySet U} (h : A.SubsetN B) :
    A.SubsetSOT B := pro9ch_9 h

/-- Combined statement of `\label{pro9ch}`: the nine implication relations among `⊂_p`, `⊂_a`,
`⊂_m`, `⊂_s`, `⊂_t`, and `⊂_n` for `A, B ∈ HF(U)`. -/
theorem pro9ch (A B : HesitantFuzzySet U) :
    (A.SubsetA B → A.SubsetP B) ∧
      (A.SubsetS B → A.SubsetP B) ∧
      (A.SubsetS B → A.SubsetA B) ∧
      (A.SubsetS B → A.SubsetM B) ∧
      (A.SubsetT B → A.SubsetP B) ∧
      (A.SubsetN B → A.SubsetP B) ∧
      (A.SubsetN B → A.SubsetA B) ∧
      (A.SubsetN B → A.SubsetM B) ∧
      (A.SubsetN B → ∀ x : U, (A x).SubsetS (B x) ∨ (A x).SubsetT (B x)) :=
  ⟨pro9ch_1, pro9ch_2, pro9ch_3, pro9ch_4, pro9ch_5, pro9ch_6, pro9ch_7, pro9ch_8, pro9ch_9⟩

end Pro9ch

/-! ### Decision-Making Schemes Example -/

/-- Six-element universe `U = {x₁, x₂, x₃, x₄, x₅, x₆}` of decision-making schemes in
`\label{examstart}`. -/
inductive ExamStartU : Type
  | x1 | x2 | x3 | x4 | x5 | x6
  deriving DecidableEq

/-- Scheme `x₁` in `\label{examstart}`: `H(x₁) = {0.9, 0.2}`. -/
def examstartX1 : HesitantFuzzyElement :=
  mkHFE₂ 0.9 0.2 (by norm_num) (by norm_num)

/-- Scheme `x₂` in `\label{examstart}`: `H(x₂) = {0.6, 0.6, 0.5}`. -/
def examstartX2 : HesitantFuzzyElement :=
  mkHFE₃ 0.6 0.6 0.5 (by norm_num) (by norm_num) (by norm_num)

/-- Scheme `x₃` in `\label{examstart}`: `H(x₃) = {0.7, 0.5, 0.5}`. -/
def examstartX3 : HesitantFuzzyElement :=
  mkHFE₃ 0.7 0.5 0.5 (by norm_num) (by norm_num) (by norm_num)

/-- Scheme `x₄` in `\label{examstart}`: `H(x₄) = {0.8, 0.6, 0.5}`. -/
def examstartX4 : HesitantFuzzyElement :=
  mkHFE₃ 0.8 0.6 0.5 (by norm_num) (by norm_num) (by norm_num)

/-- Scheme `x₅` in `\label{examstart}`: `H(x₅) = {0.9, 0.3, 0.1}`. -/
def examstartX5 : HesitantFuzzyElement :=
  mkHFE₃ 0.9 0.3 0.1 (by norm_num) (by norm_num) (by norm_num)

/-- Scheme `x₆` in `\label{examstart}`: `H(x₆) = {0.9, 0.8, 0.7}`. -/
def examstartX6 : HesitantFuzzyElement :=
  mkHFE₃ 0.9 0.8 0.7 (by norm_num) (by norm_num) (by norm_num)

/-- The hesitant fuzzy set `H` over `ExamStartU` in `\label{examstart}`. -/
@[expose] def examstartH : HesitantFuzzySet ExamStartU
  | .x1 => examstartX1
  | .x2 => examstartX2
  | .x3 => examstartX3
  | .x4 => examstartX4
  | .x5 => examstartX5
  | .x6 => examstartX6

@[simp] theorem examstartH_x1 : examstartH .x1 = examstartX1 := rfl
@[simp] theorem examstartH_x2 : examstartH .x2 = examstartX2 := rfl
@[simp] theorem examstartH_x3 : examstartH .x3 = examstartX3 := rfl
@[simp] theorem examstartH_x4 : examstartH .x4 = examstartX4 := rfl
@[simp] theorem examstartH_x5 : examstartH .x5 = examstartX5 := rfl
@[simp] theorem examstartH_x6 : examstartH .x6 = examstartX6 := rfl

private lemma descSeq_mkHFE₃ {a b c : ℝ} {ha hb hc} (hab : b ≤ a) (hbc : c ≤ b) :
    (mkHFE₃ a b c ha hb hc).descSeq = [a, b, c] := by
  apply multiset_sort_ofList_of_pairwise
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, ge_iff_le]
  exact ⟨⟨hab, le_trans hbc hab⟩, hbc, fun _ h ↦ False.elim h⟩

/-- Part (1) of `\label{examstart}`: `H(x₂) ⊂_p H(x₁)`. -/
theorem examstart_1 : (examstartH .x2).SubsetP (examstartH .x1) := by
  rw [examstartH_x2, examstartH_x1, HesitantFuzzyElement.subsetP_def]
  have h1 : (0.9 : ℝ) ≤ examstartX1.upperBound :=
    examstartX1.le_upperBound (by simp [examstartX1, mkHFE₂])
  have h2 : examstartX2.upperBound ≤ 0.6 := by
    rw [HesitantFuzzyElement.upperBound_le_iff]
    intro h hh
    simp only [examstartX2, mkHFE₃, HesitantFuzzyElement.elems_ofList, Multiset.mem_coe,
      List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl <;> norm_num
  linarith

/-- Part (2) of `\label{examstart}`: `mean[H(x₁)] = 0.55 < mean[H(x₂)]` and
`H(x₁) ⊂_m H(x₂)`. -/
theorem examstart_2 :
    (examstartH .x1).mean = 0.55 ∧ (examstartH .x1).mean < (examstartH .x2).mean ∧
      (examstartH .x1).SubsetM (examstartH .x2) := by
  rw [examstartH_x1, examstartH_x2]
  have hm1 : examstartX1.mean = 0.55 := by
    simp only [HesitantFuzzyElement.mean_def, HesitantFuzzyElement.card_def, examstartX1, mkHFE₂,
      HesitantFuzzyElement.elems_ofList, Multiset.sum_coe, Multiset.coe_card, List.sum_cons,
      List.sum_nil, List.length_cons, List.length_nil]
    norm_num
  have hm2 : examstartX2.mean = 1.7 / 3 := by
    simp only [HesitantFuzzyElement.mean_def, HesitantFuzzyElement.card_def, examstartX2, mkHFE₃,
      HesitantFuzzyElement.elems_ofList, Multiset.sum_coe, Multiset.coe_card, List.sum_cons,
      List.sum_nil, List.length_cons, List.length_nil]
    norm_num
  refine ⟨hm1, by rw [hm1, hm2]; norm_num,
    by rw [HesitantFuzzyElement.subsetM_def, hm1, hm2]; norm_num⟩

/-- Part (3) of `\label{examstart}`: `H(x₂) ⊂_a H(x₃)`. -/
theorem examstart_3 : (examstartH .x2).SubsetA (examstartH .x3) := by
  rw [examstartH_x2, examstartH_x3]
  have hd2 : examstartX2.descSeq = [0.6, 0.6, 0.5] := descSeq_mkHFE₃ (by norm_num) (by norm_num)
  have hd3 : examstartX3.descSeq = [0.7, 0.5, 0.5] := descSeq_mkHFE₃ (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [← examstartX2.descSeq_zero, ← examstartX3.descSeq_zero]
    simp only [hd2, hd3, List.getElem_cons_zero]; norm_num
  · rw [← examstartX2.descSeq_last, ← examstartX3.descSeq_last]
    have hc2 : examstartX2.card = 3 := by
      simp [HesitantFuzzyElement.card_def, examstartX2, mkHFE₃]
    have hc3 : examstartX3.card = 3 := by
      simp [HesitantFuzzyElement.card_def, examstartX3, mkHFE₃]
    simp [hc2, hc3, hd2, hd3]

/-- Part (4) of `\label{examstart}`: `H(x₃) ⊂_s H(x₄)`. -/
theorem examstart_4 : (examstartH .x3).SubsetS (examstartH .x4) := by
  rw [examstartH_x3, examstartH_x4]
  have hd3 : examstartX3.descSeq = [0.7, 0.5, 0.5] := descSeq_mkHFE₃ (by norm_num) (by norm_num)
  have hd4 : examstartX4.descSeq = [0.8, 0.6, 0.5] := descSeq_mkHFE₃ (by norm_num) (by norm_num)
  have hc3 : examstartX3.card = 3 := by simp [HesitantFuzzyElement.card_def, examstartX3, mkHFE₃]
  have hc4 : examstartX4.card = 3 := by simp [HesitantFuzzyElement.card_def, examstartX4, mkHFE₃]
  refine ⟨by omega, fun i hi ↦ ?_⟩
  rw [hc3, hc4] at hi
  simp only [hd3, hd4]
  rcases i with _ | _ | _ | i
  · norm_num
  · norm_num
  · norm_num
  · omega

/-- Part (5) of `\label{examstart}`: `H(x₁) ⊂_t H(x₅)`. -/
theorem examstart_5 : (examstartH .x1).SubsetT (examstartH .x5) := by
  rw [examstartH_x1, examstartH_x5]
  have hd1 : examstartX1.descSeq = [0.9, 0.2] := by
    apply multiset_sort_ofList_of_pairwise
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq, List.Pairwise.nil, and_true, ge_iff_le]
    exact ⟨by norm_num, fun _ h ↦ False.elim h⟩
  have hd5 : examstartX5.descSeq = [0.9, 0.3, 0.1] := descSeq_mkHFE₃ (by norm_num) (by norm_num)
  have hc1 : examstartX1.card = 2 := by simp [HesitantFuzzyElement.card_def, examstartX1, mkHFE₂]
  have hc5 : examstartX5.card = 3 := by simp [HesitantFuzzyElement.card_def, examstartX5, mkHFE₃]
  refine ⟨by omega, fun i hi ↦ ?_⟩
  rw [hc1, hc5] at hi
  simp only [hd1, hd5]
  rcases i with _ | _ | i
  · norm_num
  · norm_num
  · omega

/-- Part (6) of `\label{examstart}`: `H(x₃) ⊂_n H(x₆)`. -/
theorem examstart_6 : (examstartH .x3).SubsetN (examstartH .x6) := by
  rw [examstartH_x3, examstartH_x6]
  have hd3 : examstartX3.descSeq = [0.7, 0.5, 0.5] := descSeq_mkHFE₃ (by norm_num) (by norm_num)
  have hd6 : examstartX6.descSeq = [0.9, 0.8, 0.7] := descSeq_mkHFE₃ (by norm_num) (by norm_num)
  have hc6 : examstartX6.card = 3 := by simp [HesitantFuzzyElement.card_def, examstartX6, mkHFE₃]
  rw [HesitantFuzzyElement.subsetN_def, ← examstartX3.descSeq_zero, ← examstartX6.descSeq_last]
  simp [hc6, hd3, hd6]

/-- Combined statement of `\label{examstart}` (parts (1)–(6)). -/
theorem examstart :
    (examstartH .x2).SubsetP (examstartH .x1) ∧
      (examstartH .x1).SubsetM (examstartH .x2) ∧
      (examstartH .x2).SubsetA (examstartH .x3) ∧
      (examstartH .x3).SubsetS (examstartH .x4) ∧
      (examstartH .x1).SubsetT (examstartH .x5) ∧
      (examstartH .x3).SubsetN (examstartH .x6) :=
  ⟨examstart_1, examstart_2.2.2, examstart_3, examstart_4, examstart_5, examstart_6⟩

end Papers.arxiv_2311_04256
