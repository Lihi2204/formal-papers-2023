module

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

public import Papers.arxiv_2311_04256.Foundations

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Complement, Transitivity, and Equality of Hesitant Fuzzy Sets

This module formalizes Sections 2.5 and 2.6 (`A.tex:840-1009`) of `arXiv:2311.04256v4` inside
`namespace Papers.arxiv_2311_04256`, using only standard Lean axioms:

- Complement properties for `⊂_a`, `⊂_m`, `⊂_s`, and `⊂_n` (`pro2_21`, `pro2_21_1`–`pro2_21_4`).
- Counterexamples showing `⊂_p` and `⊂_t` do not reverse under complementation
  (`exam2_28`, `exam2_28_1`, `exam2_28_2`, `not_compl_subsetP_of_subsetP`).
- Transitivity of all six inclusion relations `⊂_p`, `⊂_a`, `⊂_m`, `⊂_s`, `⊂_t`, `⊂_n`
  (`pro2_7`, `pro2_7_1`–`pro2_7_6`).
- Relationships among `=`, `=_p`, `=_a`, `=_m`, `=_s`, and `=_n` (`thm1`, `thm1_1`–`thm1_5`).
- Idempotence, absorption, and distributivity laws under `=_p`, `=_a`, and `=_m`
  (`thm6`, `thm6_1`–`thm6_7`), reducing `thm6_4`–`thm6_7` to lattice laws on the canonical
  fuzzy-set projections `upperFuzzySet` and `lowerFuzzySet`.
- Counterexamples to absorption and distributivity under `=_m`, `=`, and `=_n`
  (`exam1`, `exam1_1`–`exam1_5`, `exam1_not_eq`), together with corrections for the three
  intermediate multiset listings in Example 2.32 (`exam1_errata_inter_union_AB_C`,
  `exam1_errata_union_inter_AC_BC`, `exam1_errata_inter_union_AC_BC`).

## Source correspondence

- Proposition 2.27 (Section 2.5, `A.tex:845-854`) → `pro2_21` (`pro2_21_1`–`pro2_21_4`)
- Example 2.28 (Section 2.5, `A.tex:868-876`) → `exam2_28` (`exam2_28_1`, `exam2_28_2`),
  `not_compl_subsetP_of_subsetP`
- Proposition 2.29 (`\label{pro2.7}`, `A.tex:878-892`) → `pro2_7` (`pro2_7_1`–`pro2_7_6`)
- Theorem 2.30 (`\label{thm1}`, `A.tex:914-925`) → `thm1` (`thm1_1`–`thm1_5`)
- Theorem 2.31 (`\label{thm6}`, `A.tex:943-958`) → `thm6` (`thm6_1`–`thm6_7`)
- Example 2.32 (`\label{exam1}`, `A.tex:970-996`) → `exam1` (`exam1_1`–`exam1_5`),
  `exam1_not_eq`, `exam1_errata_inter_union_AB_C`, `exam1_errata_union_inter_AC_BC`,
  `exam1_errata_inter_union_AC_BC`

## Formalization notes

In Example 2.32 (`A.tex:979,981`), three intermediate multiset listings each omit one copy of
`0.5` (and `A.tex:975` prints `0,1` for `0.1` in `((A ∩ B) ∪ A)(x)`), without affecting the
resulting `≠_m` conclusions:
- `A.tex:979`: lists `((A ∪ B) ∩ C)(x)` with 6 elements instead of 7
  (`exam1_errata_inter_union_AB_C`).
- `A.tex:979`: lists `((A ∩ C) ∪ (B ∩ C))(x)` with 7 elements instead of 8
  (`exam1_errata_union_inter_AC_BC`).
- `A.tex:981`: lists `((A ∪ C) ∩ (B ∪ C))(x)` with 9 elements instead of 10
  (`exam1_errata_inter_union_AC_BC`).
-/

public section

namespace Papers.arxiv_2311_04256

open scoped HesitantFuzzySet

/-! ### Helper Lemmas on Sorted Lists -/

private lemma pairwise_ge_reverse_map_one_sub {L : List ℝ} (hL : L.Pairwise (· ≥ ·)) :
    ((L.map (fun γ ↦ 1 - γ)).reverse).Pairwise (· ≥ ·) := by
  rw [List.pairwise_reverse, List.pairwise_map]
  exact hL.imp (fun h ↦ by linarith)

/-! ### Section 2.5: Complement Properties and Proposition 2.27 -/

namespace HesitantFuzzyElement

/-- The descending sequence of the complement `Sᶜ` is the reversal of `S.descSeq` mapped under
`γ ↦ 1 - γ`. -/
theorem compl_descSeq (S : HesitantFuzzyElement) :
    S.compl.descSeq = (S.descSeq.map (fun γ ↦ 1 - γ)).reverse := by
  rw [descSeq_def, compl_elems, ← S.ofList_descSeq, Multiset.map_coe, ← Multiset.coe_reverse]
  exact multiset_sort_ofList_of_pairwise (pairwise_ge_reverse_map_one_sub S.descSeq_pairwise)

/-- Element-level Proposition 2.27(1): if `S₁ ⊂_a S₂`, then `S₂ᶜ ⊂_a S₁ᶜ`. -/
theorem compl_subsetA {S₁ S₂ : HesitantFuzzyElement} (h : S₁.SubsetA S₂) :
    S₂.compl.SubsetA S₁.compl := by
  rcases h with ⟨hup, hlow⟩
  refine ⟨?_, ?_⟩
  · simp only [compl_upperBound]
    linarith
  · simp only [compl_lowerBound]
    linarith

/-- Element-level Proposition 2.27(2): if `S₁ ⊂_m S₂`, then `S₂ᶜ ⊂_m S₁ᶜ`. -/
theorem compl_subsetM {S₁ S₂ : HesitantFuzzyElement} (h : S₁.SubsetM S₂) :
    S₂.compl.SubsetM S₁.compl := by
  rw [subsetM_def, compl_mean, compl_mean]
  have hle : S₁.mean ≤ S₂.mean := h
  linarith

/-- Element-level Proposition 2.27(3): if `S₁ ⊂_s S₂`, then `S₂ᶜ ⊂_{sot} S₁ᶜ`. -/
theorem compl_subsetSOT_of_subsetS {S₁ S₂ : HesitantFuzzyElement} (h : S₁.SubsetS S₂) :
    S₂.compl.SubsetSOT S₁.compl := by
  rcases (subsetS_iff S₁ S₂).mp h with ⟨hcard, hle⟩
  set L := ((S₁.descSeq.take S₂.card).map (fun γ ↦ 1 - γ)).reverse
  set W : Multiset ℝ := Multiset.ofList L
  have hW_le : W ≤ S₁.compl.elems := by
    dsimp [W, L]
    rw [Multiset.coe_reverse, ← Multiset.map_coe, compl_elems]
    apply Multiset.map_le_map
    rw [← S₁.ofList_descSeq, Multiset.coe_le]
    exact (List.take_sublist S₂.card S₁.descSeq).subperm
  have hL_pair : L.Pairwise (· ≥ ·) :=
    pairwise_ge_reverse_map_one_sub S₁.descSeq_pairwise.take
  have hW_sort : W.sort (· ≥ ·) = L := multiset_sort_ofList_of_pairwise hL_pair
  have hL_len : L.length = S₂.card := by simp [L, hcard]
  have hW_card : W.card = S₂.card := by simpa [W] using hL_len
  rw [subsetSOT_iff]
  intro i hi
  simp only [compl_card] at hi
  have hi₂ : i < S₂.card := lt_of_lt_of_le hi (min_le_left _ _)
  have hi₁ : i < S₁.card := lt_of_lt_of_le hi₂ hcard
  have hrev_idx : S₂.card - 1 - i < S₂.card := by omega
  have hW_le_S₁ :
      (W.sort (· ≥ ·))[i]'(by simp [hW_card, hi₂]) ≤
        S₁.compl.descSeq[i]'(by simp [compl_card, hi₁]) :=
    multiset_sort_le_sort_of_le hW_le i (by simpa [hW_card] using hi₂)
  have hS₂_le_W :
      S₂.compl.descSeq[i]'(by simp [compl_card, hi₂]) ≤
        (W.sort (· ≥ ·))[i]'(by simp [hW_card, hi₂]) := by
    have h1 :
        S₂.compl.descSeq[i]'(by simp [compl_card, hi₂]) =
          1 - S₂.descSeq[S₂.card - 1 - i]'(by simp [hrev_idx]) := by
      simp [compl_descSeq, List.getElem_reverse]
    have h2 :
        (W.sort (· ≥ ·))[i]'(by simp [hW_card, hi₂]) =
          1 - S₁.descSeq[S₂.card - 1 - i]'(by simp; omega) := by
      simp [hW_sort, L, List.getElem_reverse, List.getElem_take, hcard]
    rw [h1, h2]
    linarith [hle (S₂.card - 1 - i) hrev_idx]
  exact le_trans hS₂_le_W hW_le_S₁

/-- Element-level Proposition 2.27(4): if `S₁ ⊂_n S₂`, then `S₂ᶜ ⊂_n S₁ᶜ`. -/
theorem compl_subsetN {S₁ S₂ : HesitantFuzzyElement} (h : S₁.SubsetN S₂) :
    S₂.compl.SubsetN S₁.compl := by
  rw [subsetN_def, compl_upperBound, compl_lowerBound]
  have hle : S₁.upperBound ≤ S₂.lowerBound := h
  linarith

end HesitantFuzzyElement

section Pro2_21

variable {U : Type*}

/-- Part (1) of Proposition 2.27: if `A ⊂_a B`, then `Bᶜ ⊂_a Aᶜ`. -/
theorem pro2_21_1 {A B : HesitantFuzzySet U} (h : A.SubsetA B) : B.compl.SubsetA A.compl :=
  fun x ↦ HesitantFuzzyElement.compl_subsetA (h x)

/-- Part (2) of Proposition 2.27: if `A ⊂_m B`, then `Bᶜ ⊂_m Aᶜ`. -/
theorem pro2_21_2 {A B : HesitantFuzzySet U} (h : A.SubsetM B) : B.compl.SubsetM A.compl :=
  fun x ↦ HesitantFuzzyElement.compl_subsetM (h x)

/-- Part (3) of Proposition 2.27: if `A ⊂_s B`, then `Bᶜ ⊂_{sot} Aᶜ`. -/
theorem pro2_21_3 {A B : HesitantFuzzySet U} (h : A.SubsetS B) : B.compl.SubsetSOT A.compl :=
  fun x ↦ HesitantFuzzyElement.compl_subsetSOT_of_subsetS (h x)

/-- Part (4) of Proposition 2.27: if `A ⊂_n B`, then `Bᶜ ⊂_n Aᶜ`. -/
theorem pro2_21_4 {A B : HesitantFuzzySet U} (h : A.SubsetN B) : B.compl.SubsetN A.compl :=
  fun x ↦ HesitantFuzzyElement.compl_subsetN (h x)

/-- Combined statement of Proposition 2.27 (Section 2.5): complement properties for `⊂_a`, `⊂_m`,
`⊂_s`, and `⊂_n` on hesitant fuzzy sets `A, B ∈ HF(U)`. -/
theorem pro2_21 (A B : HesitantFuzzySet U) :
    (A.SubsetA B → B.compl.SubsetA A.compl) ∧
      (A.SubsetM B → B.compl.SubsetM A.compl) ∧
      (A.SubsetS B → B.compl.SubsetSOT A.compl) ∧
      (A.SubsetN B → B.compl.SubsetN A.compl) :=
  ⟨pro2_21_1, pro2_21_2, pro2_21_3, pro2_21_4⟩

end Pro2_21

/-! ### Example 2.28 -/

private lemma mem_Icc_of_list₂ {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) : ∀ h ∈ [a, b], h ∈ Set.Icc (0 : ℝ) 1 := by
  intro h hh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl <;> assumption

private lemma mem_Icc_of_list₃ {a b c : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    ∀ h ∈ [a, b, c], h ∈ Set.Icc (0 : ℝ) 1 := by
  intro h hh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl <;> assumption

private lemma descSeq_ofList₂ {a b : ℝ} {hne hmem} (hab : b ≤ a) :
    (HesitantFuzzyElement.ofList [a, b] hne hmem).descSeq = [a, b] := by
  apply multiset_sort_ofList_of_pairwise
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq, List.Pairwise.nil, and_true, ge_iff_le]
  exact ⟨hab, fun _ h ↦ False.elim h⟩

private lemma descSeq_ofList₃ {a b c : ℝ} {hne hmem} (hab : b ≤ a) (hbc : c ≤ b) :
    (HesitantFuzzyElement.ofList [a, b, c] hne hmem).descSeq = [a, b, c] := by
  apply multiset_sort_ofList_of_pairwise
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, ge_iff_le]
  exact ⟨⟨hab, le_trans hbc hab⟩, hbc, fun _ h ↦ False.elim h⟩

/-- The two-point universe `U = {x, y}` for Example 2.28. -/
inductive Exam228U : Type
  | x : Exam228U
  | y : Exam228U
  deriving DecidableEq

/-- Hesitant fuzzy element `A(x) = {0.4, 0.4}` in Example 2.28. -/
def exam228Ax : HesitantFuzzyElement :=
  HesitantFuzzyElement.ofList [0.4, 0.4] (by decide)
    (mem_Icc_of_list₂ (by norm_num) (by norm_num))

/-- Hesitant fuzzy element `A(y) = {0.25, 0.2}` (`{0.2, 0.25}`) in Example 2.28. -/
def exam228Ay : HesitantFuzzyElement :=
  HesitantFuzzyElement.ofList [0.25, 0.2] (by decide)
    (mem_Icc_of_list₂ (by norm_num) (by norm_num))

/-- Hesitant fuzzy element `B(x) = {0.41, 0.1, 0.1}` (`{0.1, 0.1, 0.41}`) in Example 2.28. -/
def exam228Bx : HesitantFuzzyElement :=
  HesitantFuzzyElement.ofList [0.41, 0.1, 0.1] (by decide)
    (mem_Icc_of_list₃ (by norm_num) (by norm_num) (by norm_num))

/-- Hesitant fuzzy element `B(y) = {0.3, 0.2, 0.1}` (`{0.1, 0.2, 0.3}`) in Example 2.28. -/
def exam228By : HesitantFuzzyElement :=
  HesitantFuzzyElement.ofList [0.3, 0.2, 0.1] (by decide)
    (mem_Icc_of_list₃ (by norm_num) (by norm_num) (by norm_num))

/-- Hesitant fuzzy set `A` on `U = {x, y}` in Example 2.28. -/
def exam228A : HesitantFuzzySet Exam228U
  | .x => exam228Ax
  | .y => exam228Ay

/-- Hesitant fuzzy set `B` on `U = {x, y}` in Example 2.28. -/
def exam228B : HesitantFuzzySet Exam228U
  | .x => exam228Bx
  | .y => exam228By

@[simp] theorem exam228A_x : exam228A .x = exam228Ax := by rfl
@[simp] theorem exam228A_y : exam228A .y = exam228Ay := by rfl
@[simp] theorem exam228B_x : exam228B .x = exam228Bx := by rfl
@[simp] theorem exam228B_y : exam228B .y = exam228By := by rfl

/-- Part (1) of Example 2.28: `A(x) ⊂_p B(x)`, whereas `Bᶜ(x) ⊄_p Aᶜ(x)` and `Bᶜ(x) ⊄_m Aᶜ(x)`. -/
theorem exam2_28_1 :
    (exam228A .x).SubsetP (exam228B .x) ∧
      ¬ (exam228B .x).compl.SubsetP (exam228A .x).compl ∧
      ¬ (exam228B .x).compl.SubsetM (exam228A .x).compl := by
  have hdA : exam228Ax.descSeq = [0.4, 0.4] := descSeq_ofList₂ (by norm_num)
  have hdB : exam228Bx.descSeq = [0.41, 0.1, 0.1] := descSeq_ofList₃ (by norm_num) (by norm_num)
  have hcA : exam228Ax.card = 2 := by simp [HesitantFuzzyElement.card_def, exam228Ax]
  have hcB : exam228Bx.card = 3 := by simp [HesitantFuzzyElement.card_def, exam228Bx]
  have hupA : exam228Ax.upperBound = 0.4 := by rw [← exam228Ax.descSeq_zero]; simp [hdA]
  have hlowA : exam228Ax.lowerBound = 0.4 := by rw [← exam228Ax.descSeq_last]; simp [hcA, hdA]
  have hupB : exam228Bx.upperBound = 0.41 := by rw [← exam228Bx.descSeq_zero]; simp [hdB]
  have hlowB : exam228Bx.lowerBound = 0.1 := by rw [← exam228Bx.descSeq_last]; simp [hcB, hdB]
  have hmA : exam228Ax.mean = 0.4 := by
    simp [HesitantFuzzyElement.mean_def, HesitantFuzzyElement.card_def, exam228Ax]
  have hmB : exam228Bx.mean = 0.61 / 3 := by
    simp [HesitantFuzzyElement.mean_def, HesitantFuzzyElement.card_def, exam228Bx]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · change exam228Ax.upperBound ≤ exam228Bx.upperBound
    linarith
  · change ¬ exam228Bx.compl.upperBound ≤ exam228Ax.compl.upperBound
    rw [HesitantFuzzyElement.compl_upperBound, HesitantFuzzyElement.compl_upperBound,
      hlowA, hlowB]
    norm_num
  · change ¬ exam228Bx.compl.mean ≤ exam228Ax.compl.mean
    rw [HesitantFuzzyElement.compl_mean, HesitantFuzzyElement.compl_mean, hmA, hmB]
    norm_num

/-- Part (2) of Example 2.28: `A(y) ⊂_t B(y)`, whereas `Bᶜ(y)` is not included in `Aᶜ(y)` under
any of the six inclusion relations `⊂_p`, `⊂_a`, `⊂_m`, `⊂_s`, `⊂_t`, `⊂_n`. -/
theorem exam2_28_2 :
    (exam228A .y).SubsetT (exam228B .y) ∧
      ¬ (exam228B .y).compl.SubsetP (exam228A .y).compl ∧
      ¬ (exam228B .y).compl.SubsetA (exam228A .y).compl ∧
      ¬ (exam228B .y).compl.SubsetM (exam228A .y).compl ∧
      ¬ (exam228B .y).compl.SubsetS (exam228A .y).compl ∧
      ¬ (exam228B .y).compl.SubsetT (exam228A .y).compl ∧
      ¬ (exam228B .y).compl.SubsetN (exam228A .y).compl := by
  have hdA : exam228Ay.descSeq = [0.25, 0.2] := descSeq_ofList₂ (by norm_num)
  have hdB : exam228By.descSeq = [0.3, 0.2, 0.1] := descSeq_ofList₃ (by norm_num) (by norm_num)
  have hcA : exam228Ay.card = 2 := by simp [HesitantFuzzyElement.card_def, exam228Ay]
  have hcB : exam228By.card = 3 := by simp [HesitantFuzzyElement.card_def, exam228By]
  have hlowA : exam228Ay.lowerBound = 0.2 := by rw [← exam228Ay.descSeq_last]; simp [hcA, hdA]
  have hlowB : exam228By.lowerBound = 0.1 := by rw [← exam228By.descSeq_last]; simp [hcB, hdB]
  have hmA : exam228Ay.mean = 0.225 := by
    simp [HesitantFuzzyElement.mean_def, HesitantFuzzyElement.card_def, exam228Ay]
    norm_num
  have hmB : exam228By.mean = 0.2 := by
    simp [HesitantFuzzyElement.mean_def, HesitantFuzzyElement.card_def, exam228By]
    norm_num
  have hnotP : ¬ (exam228B .y).compl.SubsetP (exam228A .y).compl := by
    change ¬ exam228By.compl.upperBound ≤ exam228Ay.compl.upperBound
    rw [HesitantFuzzyElement.compl_upperBound, HesitantFuzzyElement.compl_upperBound,
      hlowA, hlowB]
    norm_num
  have hnotM : ¬ (exam228B .y).compl.SubsetM (exam228A .y).compl := by
    change ¬ exam228By.compl.mean ≤ exam228Ay.compl.mean
    rw [HesitantFuzzyElement.compl_mean, HesitantFuzzyElement.compl_mean, hmA, hmB]
    norm_num
  have hT : (exam228A .y).SubsetT (exam228B .y) := by
    change exam228Ay.SubsetT exam228By
    refine ⟨by omega, fun i hi ↦ ?_⟩
    rw [hcA, hcB] at hi
    simp only [hdA, hdB]
    rcases i with _ | _ | i <;> [norm_num; norm_num; omega]
  refine ⟨hT, hnotP,
    fun h ↦ hnotP (HesitantFuzzyElement.subsetP_of_subsetA h),
    hnotM,
    fun h ↦ hnotP (HesitantFuzzyElement.subsetP_of_subsetS h),
    fun h ↦ hnotP (HesitantFuzzyElement.subsetP_of_subsetT h),
    fun h ↦ hnotP (HesitantFuzzyElement.subsetP_of_subsetN h)⟩

/-- As noted after Example 2.28 (`A.tex:876`), `A ⊂_p B` does not imply `Bᶜ ⊂_p Aᶜ`. -/
theorem not_compl_subsetP_of_subsetP :
    ∃ A B : HesitantFuzzySet Exam228U, A.SubsetP B ∧ ¬ B.compl.SubsetP A.compl := by
  refine ⟨exam228A, exam228B, ?_, fun h ↦ exam2_28_1.2.1 (h .x)⟩
  intro u
  cases u with
  | x => exact exam2_28_1.1
  | y => exact HesitantFuzzyElement.subsetP_of_subsetT exam2_28_2.1

/-- Combined statement of Example 2.28 (`A.tex:868-874`). -/
theorem exam2_28 :
    ((exam228A .x).SubsetP (exam228B .x) ∧
        ¬ (exam228B .x).compl.SubsetP (exam228A .x).compl ∧
        ¬ (exam228B .x).compl.SubsetM (exam228A .x).compl) ∧
      ((exam228A .y).SubsetT (exam228B .y) ∧
        ¬ (exam228B .y).compl.SubsetP (exam228A .y).compl ∧
        ¬ (exam228B .y).compl.SubsetA (exam228A .y).compl ∧
        ¬ (exam228B .y).compl.SubsetM (exam228A .y).compl ∧
        ¬ (exam228B .y).compl.SubsetS (exam228A .y).compl ∧
        ¬ (exam228B .y).compl.SubsetT (exam228A .y).compl ∧
        ¬ (exam228B .y).compl.SubsetN (exam228A .y).compl) :=
  ⟨exam2_28_1, exam2_28_2⟩

/-! ### Proposition 2.29: Transitivity of Inclusion Relations -/

namespace HesitantFuzzyElement

/-- Element-level Proposition 2.29(1): transitivity of `⊂_p`. -/
theorem SubsetP.trans {S₁ S₂ S₃ : HesitantFuzzyElement} (h₁₂ : S₁.SubsetP S₂)
    (h₂₃ : S₂.SubsetP S₃) : S₁.SubsetP S₃ :=
  le_trans h₁₂ h₂₃

/-- Element-level Proposition 2.29(2): transitivity of `⊂_a`. -/
theorem SubsetA.trans {S₁ S₂ S₃ : HesitantFuzzyElement} (h₁₂ : S₁.SubsetA S₂)
    (h₂₃ : S₂.SubsetA S₃) : S₁.SubsetA S₃ :=
  ⟨le_trans h₁₂.1 h₂₃.1, le_trans h₁₂.2 h₂₃.2⟩

/-- Element-level Proposition 2.29(3): transitivity of `⊂_m`. -/
theorem SubsetM.trans {S₁ S₂ S₃ : HesitantFuzzyElement} (h₁₂ : S₁.SubsetM S₂)
    (h₂₃ : S₂.SubsetM S₃) : S₁.SubsetM S₃ :=
  le_trans h₁₂ h₂₃

/-- Element-level Proposition 2.29(4): transitivity of `⊂_s`. -/
theorem SubsetS.trans {S₁ S₂ S₃ : HesitantFuzzyElement} (h₁₂ : S₁.SubsetS S₂)
    (h₂₃ : S₂.SubsetS S₃) : S₁.SubsetS S₃ := by
  rcases (subsetS_iff S₁ S₂).mp h₁₂ with ⟨hcard₁₂, hle₁₂⟩
  rcases (subsetS_iff S₂ S₃).mp h₂₃ with ⟨hcard₂₃, hle₂₃⟩
  rw [subsetS_iff]
  refine ⟨le_trans hcard₂₃ hcard₁₂, fun i hi ↦ ?_⟩
  exact le_trans (hle₁₂ i (lt_of_lt_of_le hi hcard₂₃)) (hle₂₃ i hi)

/-- Element-level Proposition 2.29(5): transitivity of `⊂_t`. -/
theorem SubsetT.trans {S₁ S₂ S₃ : HesitantFuzzyElement} (h₁₂ : S₁.SubsetT S₂)
    (h₂₃ : S₂.SubsetT S₃) : S₁.SubsetT S₃ := by
  rcases (subsetT_iff S₁ S₂).mp h₁₂ with ⟨hcard₁₂, hle₁₂⟩
  rcases (subsetT_iff S₂ S₃).mp h₂₃ with ⟨hcard₂₃, hle₂₃⟩
  rw [subsetT_iff]
  refine ⟨lt_trans hcard₁₂ hcard₂₃, fun i hi ↦ ?_⟩
  exact le_trans (hle₁₂ i hi) (hle₂₃ i (lt_trans hi hcard₁₂))

/-- Element-level Proposition 2.29(6): transitivity of `⊂_n`. -/
theorem SubsetN.trans {S₁ S₂ S₃ : HesitantFuzzyElement} (h₁₂ : S₁.SubsetN S₂)
    (h₂₃ : S₂.SubsetN S₃) : S₁.SubsetN S₃ :=
  le_trans h₁₂ (le_trans S₂.lowerBound_le_upperBound h₂₃)

end HesitantFuzzyElement

section Pro2_7

variable {U : Type*}

/-- Part (1) of `\label{pro2.7}`: if `A ⊂_p B` and `B ⊂_p C`, then `A ⊂_p C`. -/
theorem pro2_7_1 {A B C : HesitantFuzzySet U} (h₁ : A.SubsetP B) (h₂ : B.SubsetP C) :
    A.SubsetP C :=
  fun x ↦ (h₁ x).trans (h₂ x)

/-- Part (2) of `\label{pro2.7}`: if `A ⊂_a B` and `B ⊂_a C`, then `A ⊂_a C`. -/
theorem pro2_7_2 {A B C : HesitantFuzzySet U} (h₁ : A.SubsetA B) (h₂ : B.SubsetA C) :
    A.SubsetA C :=
  fun x ↦ (h₁ x).trans (h₂ x)

/-- Part (3) of `\label{pro2.7}`: if `A ⊂_m B` and `B ⊂_m C`, then `A ⊂_m C`. -/
theorem pro2_7_3 {A B C : HesitantFuzzySet U} (h₁ : A.SubsetM B) (h₂ : B.SubsetM C) :
    A.SubsetM C :=
  fun x ↦ (h₁ x).trans (h₂ x)

/-- Part (4) of `\label{pro2.7}`: if `A ⊂_s B` and `B ⊂_s C`, then `A ⊂_s C`. -/
theorem pro2_7_4 {A B C : HesitantFuzzySet U} (h₁ : A.SubsetS B) (h₂ : B.SubsetS C) :
    A.SubsetS C :=
  fun x ↦ (h₁ x).trans (h₂ x)

/-- Part (5) of `\label{pro2.7}`: if `A ⊂_t B` and `B ⊂_t C`, then `A ⊂_t C`. -/
theorem pro2_7_5 {A B C : HesitantFuzzySet U} (h₁ : A.SubsetT B) (h₂ : B.SubsetT C) :
    A.SubsetT C :=
  fun x ↦ (h₁ x).trans (h₂ x)

/-- Part (6) of `\label{pro2.7}`: if `A ⊂_n B` and `B ⊂_n C`, then `A ⊂_n C`. -/
theorem pro2_7_6 {A B C : HesitantFuzzySet U} (h₁ : A.SubsetN B) (h₂ : B.SubsetN C) :
    A.SubsetN C :=
  fun x ↦ (h₁ x).trans (h₂ x)

/-- Combined statement of `\label{pro2.7}` (Proposition 2.29): transitivity of all six inclusion
relations `⊂_p`, `⊂_a`, `⊂_m`, `⊂_s`, `⊂_t`, `⊂_n` on `HF(U)`. -/
theorem pro2_7 (A B C : HesitantFuzzySet U) :
    (A.SubsetP B → B.SubsetP C → A.SubsetP C) ∧
      (A.SubsetA B → B.SubsetA C → A.SubsetA C) ∧
      (A.SubsetM B → B.SubsetM C → A.SubsetM C) ∧
      (A.SubsetS B → B.SubsetS C → A.SubsetS C) ∧
      (A.SubsetT B → B.SubsetT C → A.SubsetT C) ∧
      (A.SubsetN B → B.SubsetN C → A.SubsetN C) :=
  ⟨pro2_7_1, pro2_7_2, pro2_7_3, pro2_7_4, pro2_7_5, pro2_7_6⟩

end Pro2_7

/-! ### Section 2.6: Equality and Equivalence Relations -/

namespace HesitantFuzzyElement

/-- `S₁ =_p S₂` holds if and only if `S₁.upperBound = S₂.upperBound`. -/
theorem eqP_iff (S₁ S₂ : HesitantFuzzyElement) :
    S₁.EqP S₂ ↔ S₁.upperBound = S₂.upperBound :=
  ⟨fun ⟨h₁, h₂⟩ ↦ le_antisymm h₁ h₂, fun h ↦ ⟨h.le, h.ge⟩⟩

/-- `S₁ =_a S₂` holds if and only if `S₁.upperBound = S₂.upperBound` and
`S₁.lowerBound = S₂.lowerBound`. -/
theorem eqA_iff (S₁ S₂ : HesitantFuzzyElement) :
    S₁.EqA S₂ ↔ S₁.upperBound = S₂.upperBound ∧ S₁.lowerBound = S₂.lowerBound :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨le_antisymm h₁.1 h₂.1, le_antisymm h₁.2 h₂.2⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨⟨h₁.le, h₂.le⟩, ⟨h₁.ge, h₂.ge⟩⟩⟩

/-- `S₁ =_m S₂` holds if and only if `S₁.mean = S₂.mean`. -/
theorem eqM_iff (S₁ S₂ : HesitantFuzzyElement) :
    S₁.EqM S₂ ↔ S₁.mean = S₂.mean :=
  ⟨fun ⟨h₁, h₂⟩ ↦ le_antisymm h₁ h₂, fun h ↦ ⟨h.le, h.ge⟩⟩

/-- If `S₁ =_a S₂`, then `S₁ =_p S₂`. -/
theorem eqP_of_eqA {S₁ S₂ : HesitantFuzzyElement} (h : S₁.EqA S₂) : S₁.EqP S₂ :=
  ⟨h.1.1, h.2.1⟩

/-- Reflexivity of `⊂_p` on hesitant fuzzy elements. -/
@[simp] theorem subsetP_refl (S : HesitantFuzzyElement) : S.SubsetP S := le_rfl

/-- Reflexivity of `⊂_a` on hesitant fuzzy elements. -/
@[simp] theorem subsetA_refl (S : HesitantFuzzyElement) : S.SubsetA S := ⟨le_rfl, le_rfl⟩

/-- Reflexivity of `⊂_m` on hesitant fuzzy elements. -/
@[simp] theorem subsetM_refl (S : HesitantFuzzyElement) : S.SubsetM S := le_rfl

/-- Reflexivity of `⊂_s` on hesitant fuzzy elements. -/
@[simp] theorem subsetS_refl (S : HesitantFuzzyElement) : S.SubsetS S :=
  ⟨le_rfl, fun _ _ ↦ le_rfl⟩

/-- Reflexivity of `=_p` on hesitant fuzzy elements. -/
@[simp] theorem eqP_refl (S : HesitantFuzzyElement) : S.EqP S := ⟨le_rfl, le_rfl⟩

/-- Reflexivity of `=_a` on hesitant fuzzy elements. -/
@[simp] theorem eqA_refl (S : HesitantFuzzyElement) : S.EqA S :=
  ⟨S.subsetA_refl, S.subsetA_refl⟩

/-- Reflexivity of `=_m` on hesitant fuzzy elements. -/
@[simp] theorem eqM_refl (S : HesitantFuzzyElement) : S.EqM S := ⟨le_rfl, le_rfl⟩

/-- Reflexivity of `=_s` on hesitant fuzzy elements. -/
@[simp] theorem eqS_refl (S : HesitantFuzzyElement) : S.EqS S :=
  ⟨S.subsetS_refl, S.subsetS_refl⟩

/-- Element-level Theorem 2.30(2): `S₁ =_s S₂ ↔ S₁ = S₂`. -/
theorem eqS_iff_eq (S₁ S₂ : HesitantFuzzyElement) : S₁.EqS S₂ ↔ S₁ = S₂ := by
  constructor
  · rintro ⟨h₁, h₂⟩
    rcases (subsetS_iff S₁ S₂).mp h₁ with ⟨hc₁, hle₁⟩
    rcases (subsetS_iff S₂ S₁).mp h₂ with ⟨hc₂, hle₂⟩
    have hcard : S₁.card = S₂.card := le_antisymm hc₂ hc₁
    have hdesc : S₁.descSeq = S₂.descSeq := by
      apply List.ext_getElem (by simp [hcard])
      intro i hi₁ hi₂
      have hi₂' : i < S₂.card := by simpa using hi₂
      have hi₁' : i < S₁.card := by simpa using hi₁
      exact le_antisymm (hle₁ i hi₂') (hle₂ i hi₁')
    ext1
    rw [← S₁.ofList_descSeq, ← S₂.ofList_descSeq, hdesc]
  · rintro rfl
    exact S₁.eqS_refl

/-- Element-level Theorem 2.30(4): if `S₁ =_n S₂`, then `h' = h''` for all `h' ∈ S₁` and
`h'' ∈ S₂`. -/
theorem eq_of_eqN {S₁ S₂ : HesitantFuzzyElement} (h : S₁.EqN S₂) {h' h'' : ℝ}
    (hh' : h' ∈ S₁.elems) (hh'' : h'' ∈ S₂.elems) : h' = h'' := by
  rcases h with ⟨h₁, h₂⟩
  change S₁.upperBound ≤ S₂.lowerBound at h₁
  change S₂.upperBound ≤ S₁.lowerBound at h₂
  have hle₁ := S₁.lowerBound_le hh'
  have hle₂ := S₁.le_upperBound hh'
  have hle₃ := S₂.lowerBound_le hh''
  have hle₄ := S₂.le_upperBound hh''
  linarith

end HesitantFuzzyElement

section Thm1

variable {U : Type*}

/-- Part (1) of `\label{thm1}`: if `A = B`, then `A =_p B`, `A =_a B`, and `A =_m B`. -/
theorem thm1_1 {A B : HesitantFuzzySet U} (h : A = B) :
    A.EqP B ∧ A.EqA B ∧ A.EqM B := by
  subst h
  exact ⟨⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩,
    ⟨fun x ↦ (A x).subsetA_refl, fun x ↦ (A x).subsetA_refl⟩,
    ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩⟩

/-- Part (2) of `\label{thm1}`: `A =_s B ↔ A = B`. -/
theorem thm1_2 (A B : HesitantFuzzySet U) : A.EqS B ↔ A = B := by
  constructor
  · rintro ⟨h₁, h₂⟩
    ext x : 1
    exact (HesitantFuzzyElement.eqS_iff_eq (A x) (B x)).mp ⟨h₁ x, h₂ x⟩
  · rintro rfl
    exact ⟨fun x ↦ (A x).subsetS_refl, fun x ↦ (A x).subsetS_refl⟩

/-- Part (3) of `\label{thm1}`: if `A =_s B`, then `A =_p B`, `A =_a B`, and `A =_m B`. -/
theorem thm1_3 {A B : HesitantFuzzySet U} (h : A.EqS B) :
    A.EqP B ∧ A.EqA B ∧ A.EqM B :=
  thm1_1 ((thm1_2 A B).mp h)

/-- Part (4) of `\label{thm1}`: if `A =_n B`, then `h' = h''` for all `h' ∈ A(x)` and
`h'' ∈ B(x)`. -/
theorem thm1_4 {A B : HesitantFuzzySet U} (h : A.EqN B) (x : U) :
    ∀ h' ∈ (A x).elems, ∀ h'' ∈ (B x).elems, h' = h'' :=
  fun _ hh' _ hh'' ↦ HesitantFuzzyElement.eq_of_eqN ⟨h.1 x, h.2 x⟩ hh' hh''

/-- Part (5) of `\label{thm1}`: if `A =_n B`, then `A =_p B`, `A =_a B`, and `A =_m B`. -/
theorem thm1_5 {A B : HesitantFuzzySet U} (h : A.EqN B) :
    A.EqP B ∧ A.EqA B ∧ A.EqM B :=
  ⟨⟨pro9ch_6 h.1, pro9ch_6 h.2⟩, ⟨pro9ch_7 h.1, pro9ch_7 h.2⟩, ⟨pro9ch_8 h.1, pro9ch_8 h.2⟩⟩

/-- Combined statement of `\label{thm1}` (Theorem 2.30): relationships among `=`, `=_p`, `=_a`,
`=_m`, `=_s`, and `=_n` for `A, B ∈ HF(U)` and `x ∈ U`. -/
theorem thm1 (A B : HesitantFuzzySet U) (x : U) :
    (A = B → A.EqP B ∧ A.EqA B ∧ A.EqM B) ∧
      (A.EqS B ↔ A = B) ∧
      (A.EqS B → A.EqP B ∧ A.EqA B ∧ A.EqM B) ∧
      (A.EqN B → ∀ h' ∈ (A x).elems, ∀ h'' ∈ (B x).elems, h' = h'') ∧
      (A.EqN B → A.EqP B ∧ A.EqA B ∧ A.EqM B) :=
  ⟨thm1_1, thm1_2 A B, thm1_3, fun h ↦ thm1_4 h x, thm1_5⟩

end Thm1

/-! ### Section 2.6: Idempotence, Absorption, and Distributivity -/

namespace HesitantFuzzyElement

/-- The multiset of elements of `S ∩ S` is `S.elems + S.elems` (doubling the multiplicity of
every membership value). -/
@[simp] theorem inter_self_elems (S : HesitantFuzzyElement) :
    (S ∩ S).elems = S.elems + S.elems := by
  rw [inter_elems, min_self, Multiset.filter_eq_self]
  intro h hh
  rcases Multiset.mem_add.mp hh with h₁ | h₂
  · exact S.le_upperBound h₁
  · exact S.le_upperBound h₂

/-- The multiset of elements of `S ∪ S` is `S.elems + S.elems` (doubling the multiplicity of
every membership value). -/
@[simp] theorem union_self_elems (S : HesitantFuzzyElement) :
    (S ∪ S).elems = S.elems + S.elems := by
  rw [union_elems, max_self, Multiset.filter_eq_self]
  intro h hh
  rcases Multiset.mem_add.mp hh with h₁ | h₂
  · exact S.lowerBound_le h₁
  · exact S.lowerBound_le h₂

/-- The arithmetic mean of `S ∩ S` equals the arithmetic mean of `S`. -/
@[simp] theorem inter_self_mean (S : HesitantFuzzyElement) : (S ∩ S).mean = S.mean := by
  have hsum_add : (S.elems + S.elems).sum = 2 * S.elems.sum := by
    rw [← S.ofList_descSeq, Multiset.coe_add, Multiset.sum_coe, List.sum_append, Multiset.sum_coe]
    ring
  rw [mean_def, mean_def, card_def, card_def, inter_self_elems, hsum_add,
    Multiset.card_add, Nat.cast_add]
  have hcard : (S.elems.card : ℝ) + (S.elems.card : ℝ) = 2 * (S.elems.card : ℝ) := by ring
  rw [hcard, mul_div_mul_left _ _ two_ne_zero]

/-- The arithmetic mean of `S ∪ S` equals the arithmetic mean of `S`. -/
@[simp] theorem union_self_mean (S : HesitantFuzzyElement) : (S ∪ S).mean = S.mean := by
  have hsum_add : (S.elems + S.elems).sum = 2 * S.elems.sum := by
    rw [← S.ofList_descSeq, Multiset.coe_add, Multiset.sum_coe, List.sum_append, Multiset.sum_coe]
    ring
  rw [mean_def, mean_def, card_def, card_def, union_self_elems, hsum_add,
    Multiset.card_add, Nat.cast_add]
  have hcard : (S.elems.card : ℝ) + (S.elems.card : ℝ) = 2 * (S.elems.card : ℝ) := by ring
  rw [hcard, mul_div_mul_left _ _ two_ne_zero]

/-- Element-level Theorem 2.31(2): `(S ∩ S) =_a S`. -/
theorem inter_self_eqA (S : HesitantFuzzyElement) : (S ∩ S).EqA S := by
  rw [eqA_iff, inter_upperBound, inter_lowerBound, min_self, min_self]
  exact ⟨rfl, rfl⟩

/-- Element-level Theorem 2.31(2): `(S ∪ S) =_a S`. -/
theorem union_self_eqA (S : HesitantFuzzyElement) : (S ∪ S).EqA S := by
  rw [eqA_iff, union_upperBound, union_lowerBound, max_self, max_self]
  exact ⟨rfl, rfl⟩

/-- Element-level Theorem 2.31(3): `(S ∩ S) =_m S`. -/
theorem inter_self_eqM (S : HesitantFuzzyElement) : (S ∩ S).EqM S := by
  rw [eqM_iff, inter_self_mean]

/-- Element-level Theorem 2.31(3): `(S ∪ S) =_m S`. -/
theorem union_self_eqM (S : HesitantFuzzyElement) : (S ∪ S).EqM S := by
  rw [eqM_iff, union_self_mean]

/-- Element-level Theorem 2.31(5): `((S₁ ∪ S₂) ∩ S₁) =_a S₁`. -/
theorem union_inter_self_eqA (S₁ S₂ : HesitantFuzzyElement) : ((S₁ ∪ S₂) ∩ S₁).EqA S₁ := by
  rw [eqA_iff, inter_upperBound, union_upperBound, inter_lowerBound, union_lowerBound]
  exact ⟨min_eq_right (le_max_left _ _), min_eq_right (le_max_left _ _)⟩

/-- Element-level Theorem 2.31(5): `((S₁ ∩ S₂) ∪ S₁) =_a S₁`. -/
theorem inter_union_self_eqA (S₁ S₂ : HesitantFuzzyElement) : ((S₁ ∩ S₂) ∪ S₁).EqA S₁ := by
  rw [eqA_iff, union_upperBound, inter_upperBound, union_lowerBound, inter_lowerBound]
  exact ⟨max_eq_right (min_le_left _ _), max_eq_right (min_le_left _ _)⟩

/-- Element-level Theorem 2.31(7): `((S₁ ∪ S₂) ∩ S₃) =_a ((S₃ ∩ S₁) ∪ (S₃ ∩ S₂))`. -/
theorem union_inter_distrib_eqA (S₁ S₂ S₃ : HesitantFuzzyElement) :
    ((S₁ ∪ S₂) ∩ S₃).EqA ((S₃ ∩ S₁) ∪ (S₃ ∩ S₂)) := by
  rw [eqA_iff]
  simp only [inter_upperBound, union_upperBound, inter_lowerBound, union_lowerBound]
  exact ⟨by rw [min_comm, min_max_distrib_left], by rw [min_comm, min_max_distrib_left]⟩

/-- Element-level Theorem 2.31(7): `((S₁ ∩ S₂) ∪ S₃) =_a ((S₃ ∪ S₁) ∩ (S₃ ∪ S₂))`. -/
theorem inter_union_distrib_eqA (S₁ S₂ S₃ : HesitantFuzzyElement) :
    ((S₁ ∩ S₂) ∪ S₃).EqA ((S₃ ∪ S₁) ∩ (S₃ ∪ S₂)) := by
  rw [eqA_iff]
  simp only [union_upperBound, inter_upperBound, union_lowerBound, inter_lowerBound]
  exact ⟨by rw [max_comm, max_min_distrib_left], by rw [max_comm, max_min_distrib_left]⟩

end HesitantFuzzyElement

namespace HesitantFuzzySet

variable {U : Type*}

/-- Pointwise upper-bound fuzzy set commutes with union: `(A ∪ B)⁺ = A⁺ ⊔ B⁺`. -/
@[simp] theorem upperFuzzySet_union (A B : HesitantFuzzySet U) :
    (A ∪ B).upperFuzzySet = A.upperFuzzySet ⊔ B.upperFuzzySet := by
  ext x
  exact HesitantFuzzyElement.union_upperBound (A x) (B x)

/-- Pointwise upper-bound fuzzy set commutes with intersection: `(A ∩ B)⁺ = A⁺ ⊓ B⁺`. -/
@[simp] theorem upperFuzzySet_inter (A B : HesitantFuzzySet U) :
    (A ∩ B).upperFuzzySet = A.upperFuzzySet ⊓ B.upperFuzzySet := by
  ext x
  exact HesitantFuzzyElement.inter_upperBound (A x) (B x)

/-- Pointwise lower-bound fuzzy set commutes with union: `(A ∪ B)⁻ = A⁻ ⊔ B⁻`. -/
@[simp] theorem lowerFuzzySet_union (A B : HesitantFuzzySet U) :
    (A ∪ B).lowerFuzzySet = A.lowerFuzzySet ⊔ B.lowerFuzzySet := by
  ext x
  exact HesitantFuzzyElement.union_lowerBound (A x) (B x)

/-- Pointwise lower-bound fuzzy set commutes with intersection: `(A ∩ B)⁻ = A⁻ ⊓ B⁻`. -/
@[simp] theorem lowerFuzzySet_inter (A B : HesitantFuzzySet U) :
    (A ∩ B).lowerFuzzySet = A.lowerFuzzySet ⊓ B.lowerFuzzySet := by
  ext x
  exact HesitantFuzzyElement.inter_lowerBound (A x) (B x)

/-- Possible equivalence `A =_p B` holds iff the upper fuzzy sets `A⁺` and `B⁺` are equal. -/
theorem eqP_iff_upperFuzzySet_eq (A B : HesitantFuzzySet U) :
    A.EqP B ↔ A.upperFuzzySet = B.upperFuzzySet :=
  FuzzySet.subset_antisymm A.upperFuzzySet B.upperFuzzySet

/-- Acceptable equivalence `A =_a B` holds iff `A⁺ = B⁺` and `A⁻ = B⁻` as fuzzy sets. -/
theorem eqA_iff_fuzzySet_eq (A B : HesitantFuzzySet U) :
    A.EqA B ↔ A.upperFuzzySet = B.upperFuzzySet ∧ A.lowerFuzzySet = B.lowerFuzzySet := by
  rw [← FuzzySet.subset_antisymm A.upperFuzzySet B.upperFuzzySet,
    ← FuzzySet.subset_antisymm A.lowerFuzzySet B.lowerFuzzySet]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨⟨fun x ↦ (h₁ x).1, fun x ↦ (h₂ x).1⟩,
      ⟨fun x ↦ (h₁ x).2, fun x ↦ (h₂ x).2⟩⟩,
    fun ⟨⟨hu₁, hu₂⟩, ⟨hl₁, hl₂⟩⟩ ↦ ⟨fun x ↦ ⟨hu₁ x, hl₁ x⟩, fun x ↦ ⟨hu₂ x, hl₂ x⟩⟩⟩

/-- Set-level implication: `A =_a B` implies `A =_p B`. -/
theorem eqP_of_eqA {A B : HesitantFuzzySet U} (h : A.EqA B) : A.EqP B :=
  ⟨pro9ch_1 h.1, pro9ch_1 h.2⟩

end HesitantFuzzySet

section Thm6

variable {U : Type*}

/-- Pointwise distributive lattice structure on `FuzzySet U = LFuzzySet unitInterval U`. -/
noncomputable local instance instDistribLatticeFuzzySet : DistribLattice (FuzzySet U) where
  toLattice := inferInstance
  le_sup_inf F₁ F₂ F₃ x := by
    change (F₁ x ⊔ F₂ x) ⊓ (F₁ x ⊔ F₃ x) ≤ F₁ x ⊔ F₂ x ⊓ F₃ x
    exact le_sup_inf

/-- Part (1) of `\label{thm6}`: `A ∩ A =_p A` and `A ∪ A =_p A`. -/
theorem thm6_1 (A : HesitantFuzzySet U) : (A ∩ A).EqP A ∧ (A ∪ A).EqP A := by
  simp only [HesitantFuzzySet.eqP_iff_upperFuzzySet_eq,
    HesitantFuzzySet.upperFuzzySet_inter, HesitantFuzzySet.upperFuzzySet_union]
  exact ⟨inf_idem _, sup_idem _⟩

/-- Part (2) of `\label{thm6}`: `A ∩ A =_a A` and `A ∪ A =_a A`. -/
theorem thm6_2 (A : HesitantFuzzySet U) : (A ∩ A).EqA A ∧ (A ∪ A).EqA A := by
  simp only [HesitantFuzzySet.eqA_iff_fuzzySet_eq,
    HesitantFuzzySet.upperFuzzySet_inter, HesitantFuzzySet.upperFuzzySet_union,
    HesitantFuzzySet.lowerFuzzySet_inter, HesitantFuzzySet.lowerFuzzySet_union]
  exact ⟨⟨inf_idem _, inf_idem _⟩, ⟨sup_idem _, sup_idem _⟩⟩

/-- Part (3) of `\label{thm6}`: `A ∩ A =_m A` and `A ∪ A =_m A`. -/
theorem thm6_3 (A : HesitantFuzzySet U) : (A ∩ A).EqM A ∧ (A ∪ A).EqM A :=
  ⟨⟨fun x ↦ ((A x).inter_self_eqM).1, fun x ↦ ((A x).inter_self_eqM).2⟩,
    ⟨fun x ↦ ((A x).union_self_eqM).1, fun x ↦ ((A x).union_self_eqM).2⟩⟩

/-- Part (4) of `\label{thm6}`: `(A ∪ B) ∩ A =_p A` and `(A ∩ B) ∪ A =_p A`, proved via
`upperFuzzySet` and lattice absorption on `FuzzySet U`. -/
theorem thm6_4 (A B : HesitantFuzzySet U) : ((A ∪ B) ∩ A).EqP A ∧ ((A ∩ B) ∪ A).EqP A := by
  simp only [HesitantFuzzySet.eqP_iff_upperFuzzySet_eq,
    HesitantFuzzySet.upperFuzzySet_inter, HesitantFuzzySet.upperFuzzySet_union]
  exact ⟨by rw [inf_comm]; exact inf_sup_self, by rw [sup_comm]; exact sup_inf_self⟩

/-- Part (5) of `\label{thm6}`: `(A ∪ B) ∩ A =_a A` and `(A ∩ B) ∪ A =_a A`, proved via
`upperFuzzySet`/`lowerFuzzySet` and lattice absorption on `FuzzySet U`. -/
theorem thm6_5 (A B : HesitantFuzzySet U) : ((A ∪ B) ∩ A).EqA A ∧ ((A ∩ B) ∪ A).EqA A := by
  simp only [HesitantFuzzySet.eqA_iff_fuzzySet_eq,
    HesitantFuzzySet.upperFuzzySet_inter, HesitantFuzzySet.upperFuzzySet_union,
    HesitantFuzzySet.lowerFuzzySet_inter, HesitantFuzzySet.lowerFuzzySet_union]
  exact ⟨⟨by rw [inf_comm]; exact inf_sup_self, by rw [inf_comm]; exact inf_sup_self⟩,
    ⟨by rw [sup_comm]; exact sup_inf_self, by rw [sup_comm]; exact sup_inf_self⟩⟩

/-- Part (6) of `\label{thm6}`: `(A ∪ B) ∩ C =_p (C ∩ A) ∪ (C ∩ B)` and
`(A ∩ B) ∪ C =_p (C ∪ A) ∩ (C ∪ B)`, proved via `upperFuzzySet` and lattice distributivity on
`FuzzySet U`. -/
theorem thm6_6 (A B C : HesitantFuzzySet U) :
    ((A ∪ B) ∩ C).EqP ((C ∩ A) ∪ (C ∩ B)) ∧ ((A ∩ B) ∪ C).EqP ((C ∪ A) ∩ (C ∪ B)) := by
  simp only [HesitantFuzzySet.eqP_iff_upperFuzzySet_eq,
    HesitantFuzzySet.upperFuzzySet_inter, HesitantFuzzySet.upperFuzzySet_union]
  exact ⟨by rw [inf_comm]; exact inf_sup_left _ _ _,
    by rw [sup_comm]; exact sup_inf_left _ _ _⟩

/-- Part (7) of `\label{thm6}`: `(A ∪ B) ∩ C =_a (C ∩ A) ∪ (C ∩ B)` and
`(A ∩ B) ∪ C =_a (C ∪ A) ∩ (C ∪ B)`, proved via `upperFuzzySet`/`lowerFuzzySet` and lattice
distributivity on `FuzzySet U`. -/
theorem thm6_7 (A B C : HesitantFuzzySet U) :
    ((A ∪ B) ∩ C).EqA ((C ∩ A) ∪ (C ∩ B)) ∧ ((A ∩ B) ∪ C).EqA ((C ∪ A) ∩ (C ∪ B)) := by
  simp only [HesitantFuzzySet.eqA_iff_fuzzySet_eq,
    HesitantFuzzySet.upperFuzzySet_inter, HesitantFuzzySet.upperFuzzySet_union,
    HesitantFuzzySet.lowerFuzzySet_inter, HesitantFuzzySet.lowerFuzzySet_union]
  exact ⟨⟨by rw [inf_comm]; exact inf_sup_left _ _ _,
      by rw [inf_comm]; exact inf_sup_left _ _ _⟩,
    ⟨by rw [sup_comm]; exact sup_inf_left _ _ _,
      by rw [sup_comm]; exact sup_inf_left _ _ _⟩⟩

/-- Combined statement of `\label{thm6}` (Theorem 2.31): idempotence, absorption, and
distributivity laws under `=_p`, `=_a`, and `=_m` for hesitant fuzzy sets `A, B, C ∈ HF(U)`. -/
theorem thm6 (A B C : HesitantFuzzySet U) :
    ((A ∩ A).EqP A ∧ (A ∪ A).EqP A) ∧
      ((A ∩ A).EqA A ∧ (A ∪ A).EqA A) ∧
      ((A ∩ A).EqM A ∧ (A ∪ A).EqM A) ∧
      (((A ∪ B) ∩ A).EqP A ∧ ((A ∩ B) ∪ A).EqP A) ∧
      (((A ∪ B) ∩ A).EqA A ∧ ((A ∩ B) ∪ A).EqA A) ∧
      (((A ∪ B) ∩ C).EqP ((C ∩ A) ∪ (C ∩ B)) ∧ ((A ∩ B) ∪ C).EqP ((C ∪ A) ∩ (C ∪ B))) ∧
      (((A ∪ B) ∩ C).EqA ((C ∩ A) ∪ (C ∩ B)) ∧ ((A ∩ B) ∪ C).EqA ((C ∪ A) ∩ (C ∪ B))) :=
  ⟨thm6_1 A, thm6_2 A, thm6_3 A, thm6_4 A B, thm6_5 A B, thm6_6 A B C, thm6_7 A B C⟩

end Thm6

/-! ### Example 2.32 and Multiset-Listing Clarifications -/

/-- Hesitant fuzzy element `A(x) = {0.1, 0.2, 0.3}` in `\label{exam1}`. -/
def exam1Ax : HesitantFuzzyElement :=
  HesitantFuzzyElement.ofList [0.3, 0.2, 0.1] (by decide)
    (mem_Icc_of_list₃ (by norm_num) (by norm_num) (by norm_num))

/-- Hesitant fuzzy element `B(x) = {0.3, 0.4, 0.5}` in `\label{exam1}`. -/
def exam1Bx : HesitantFuzzyElement :=
  HesitantFuzzyElement.ofList [0.5, 0.4, 0.3] (by decide)
    (mem_Icc_of_list₃ (by norm_num) (by norm_num) (by norm_num))

/-- Hesitant fuzzy element `C(x) = {0.3, 0.45, 0.5}` in `\label{exam1}`. -/
def exam1Cx : HesitantFuzzyElement :=
  HesitantFuzzyElement.ofList [0.5, 0.45, 0.3] (by decide)
    (mem_Icc_of_list₃ (by norm_num) (by norm_num) (by norm_num))

/-- Hesitant fuzzy set `A` on the one-point universe `Unit` in `\label{exam1}`. -/
def exam1A : HesitantFuzzySet Unit := fun _ ↦ exam1Ax

/-- Hesitant fuzzy set `B` on the one-point universe `Unit` in `\label{exam1}`. -/
def exam1B : HesitantFuzzySet Unit := fun _ ↦ exam1Bx

/-- Hesitant fuzzy set `C` on the one-point universe `Unit` in `\label{exam1}`. -/
def exam1C : HesitantFuzzySet Unit := fun _ ↦ exam1Cx

@[simp] theorem exam1A_apply (x : Unit) : exam1A x = exam1Ax := by rfl
@[simp] theorem exam1B_apply (x : Unit) : exam1B x = exam1Bx := by rfl
@[simp] theorem exam1C_apply (x : Unit) : exam1C x = exam1Cx := by rfl

private lemma exam1Ax_bounds : exam1Ax.upperBound = 0.3 ∧ exam1Ax.lowerBound = 0.1 := by
  have hd : exam1Ax.descSeq = [0.3, 0.2, 0.1] := descSeq_ofList₃ (by norm_num) (by norm_num)
  have hc : exam1Ax.card = 3 := by simp [HesitantFuzzyElement.card_def, exam1Ax]
  exact ⟨by rw [← exam1Ax.descSeq_zero]; simp [hd],
    by rw [← exam1Ax.descSeq_last]; simp [hc, hd]⟩

private lemma exam1Bx_bounds : exam1Bx.upperBound = 0.5 ∧ exam1Bx.lowerBound = 0.3 := by
  have hd : exam1Bx.descSeq = [0.5, 0.4, 0.3] := descSeq_ofList₃ (by norm_num) (by norm_num)
  have hc : exam1Bx.card = 3 := by simp [HesitantFuzzyElement.card_def, exam1Bx]
  exact ⟨by rw [← exam1Bx.descSeq_zero]; simp [hd],
    by rw [← exam1Bx.descSeq_last]; simp [hc, hd]⟩

private lemma exam1Cx_bounds : exam1Cx.upperBound = 0.5 ∧ exam1Cx.lowerBound = 0.3 := by
  have hd : exam1Cx.descSeq = [0.5, 0.45, 0.3] := descSeq_ofList₃ (by norm_num) (by norm_num)
  have hc : exam1Cx.card = 3 := by simp [HesitantFuzzyElement.card_def, exam1Cx]
  exact ⟨by rw [← exam1Cx.descSeq_zero]; simp [hd],
    by rw [← exam1Cx.descSeq_last]; simp [hc, hd]⟩

private lemma exam1_inter_AB_elems :
    (exam1Ax ∩ exam1Bx).elems = Multiset.ofList [0.3, 0.2, 0.1, 0.3] := by
  rw [HesitantFuzzyElement.inter_elems, exam1Ax_bounds.1, exam1Bx_bounds.1]
  dsimp [exam1Ax, exam1Bx]
  rw [HesitantFuzzyElement.elems_ofList, HesitantFuzzyElement.elems_ofList, Multiset.coe_add]
  norm_num

private lemma exam1_union_inter_AB_A_elems :
    ((exam1Ax ∩ exam1Bx) ∪ exam1Ax).elems =
      Multiset.ofList [0.3, 0.2, 0.1, 0.3, 0.3, 0.2, 0.1] := by
  rw [HesitantFuzzyElement.union_elems, HesitantFuzzyElement.inter_lowerBound,
    exam1Ax_bounds.2, exam1Bx_bounds.2, exam1_inter_AB_elems]
  simp only [exam1Ax, HesitantFuzzyElement.elems_ofList]
  norm_num

private lemma exam1_union_AB_elems :
    (exam1Ax ∪ exam1Bx).elems = Multiset.ofList [0.3, 0.5, 0.4, 0.3] := by
  rw [HesitantFuzzyElement.union_elems, exam1Ax_bounds.2, exam1Bx_bounds.2]
  simp only [exam1Ax, exam1Bx, HesitantFuzzyElement.elems_ofList]
  norm_num

private lemma exam1_inter_union_AB_A_elems :
    ((exam1Ax ∪ exam1Bx) ∩ exam1Ax).elems = Multiset.ofList [0.3, 0.3, 0.3, 0.2, 0.1] := by
  rw [HesitantFuzzyElement.inter_elems, HesitantFuzzyElement.union_upperBound,
    exam1Ax_bounds.1, exam1Bx_bounds.1, exam1_union_AB_elems]
  simp only [exam1Ax, HesitantFuzzyElement.elems_ofList]
  norm_num

private lemma exam1_inter_union_AB_C_elems :
    ((exam1Ax ∪ exam1Bx) ∩ exam1Cx).elems =
      Multiset.ofList [0.3, 0.5, 0.4, 0.3, 0.5, 0.45, 0.3] := by
  rw [HesitantFuzzyElement.inter_elems, HesitantFuzzyElement.union_upperBound,
    exam1Ax_bounds.1, exam1Bx_bounds.1, exam1Cx_bounds.1, exam1_union_AB_elems]
  simp only [exam1Cx, HesitantFuzzyElement.elems_ofList]
  norm_num

private lemma exam1_inter_AC_elems :
    (exam1Ax ∩ exam1Cx).elems = Multiset.ofList [0.3, 0.2, 0.1, 0.3] := by
  rw [HesitantFuzzyElement.inter_elems, exam1Ax_bounds.1, exam1Cx_bounds.1]
  dsimp [exam1Ax, exam1Cx]
  rw [HesitantFuzzyElement.elems_ofList, HesitantFuzzyElement.elems_ofList, Multiset.coe_add]
  norm_num

private lemma exam1_inter_BC_elems :
    (exam1Bx ∩ exam1Cx).elems = Multiset.ofList [0.5, 0.4, 0.3, 0.5, 0.45, 0.3] := by
  rw [HesitantFuzzyElement.inter_elems, exam1Bx_bounds.1, exam1Cx_bounds.1]
  simp only [exam1Bx, exam1Cx, HesitantFuzzyElement.elems_ofList]
  norm_num

private lemma exam1_union_inter_AC_BC_elems :
    ((exam1Ax ∩ exam1Cx) ∪ (exam1Bx ∩ exam1Cx)).elems =
      Multiset.ofList [0.3, 0.3, 0.5, 0.4, 0.3, 0.5, 0.45, 0.3] := by
  rw [HesitantFuzzyElement.union_elems, HesitantFuzzyElement.inter_lowerBound,
    HesitantFuzzyElement.inter_lowerBound, exam1Ax_bounds.2, exam1Bx_bounds.2, exam1Cx_bounds.2,
    exam1_inter_AC_elems, exam1_inter_BC_elems]
  norm_num

private lemma exam1_union_inter_AB_C_elems :
    ((exam1Ax ∩ exam1Bx) ∪ exam1Cx).elems = Multiset.ofList [0.3, 0.3, 0.5, 0.45, 0.3] := by
  rw [HesitantFuzzyElement.union_elems, HesitantFuzzyElement.inter_lowerBound,
    exam1Ax_bounds.2, exam1Bx_bounds.2, exam1Cx_bounds.2, exam1_inter_AB_elems]
  simp only [exam1Cx, HesitantFuzzyElement.elems_ofList]
  norm_num

private lemma exam1_union_AC_elems :
    (exam1Ax ∪ exam1Cx).elems = Multiset.ofList [0.3, 0.5, 0.45, 0.3] := by
  rw [HesitantFuzzyElement.union_elems, exam1Ax_bounds.2, exam1Cx_bounds.2]
  simp only [exam1Ax, exam1Cx, HesitantFuzzyElement.elems_ofList]
  norm_num

private lemma exam1_union_BC_elems :
    (exam1Bx ∪ exam1Cx).elems = Multiset.ofList [0.5, 0.4, 0.3, 0.5, 0.45, 0.3] := by
  rw [HesitantFuzzyElement.union_elems, exam1Bx_bounds.2, exam1Cx_bounds.2]
  simp only [exam1Bx, exam1Cx, HesitantFuzzyElement.elems_ofList]
  norm_num

private lemma exam1_inter_union_AC_BC_elems :
    ((exam1Ax ∪ exam1Cx) ∩ (exam1Bx ∪ exam1Cx)).elems =
      Multiset.ofList [0.3, 0.5, 0.45, 0.3, 0.5, 0.4, 0.3, 0.5, 0.45, 0.3] := by
  rw [HesitantFuzzyElement.inter_elems, HesitantFuzzyElement.union_upperBound,
    HesitantFuzzyElement.union_upperBound, exam1Ax_bounds.1, exam1Bx_bounds.1, exam1Cx_bounds.1,
    exam1_union_AC_elems, exam1_union_BC_elems]
  norm_num

/-- First non-equality in `\label{exam1}` (`A.tex:975`): `((A ∩ B) ∪ A)(x) ≠_m A(x)`. -/
theorem exam1_1 : ¬ (((exam1A ∩ exam1B) ∪ exam1A) ()).EqM (exam1A ()) := by
  rw [HesitantFuzzyElement.eqM_iff]
  change ((exam1Ax ∩ exam1Bx) ∪ exam1Ax).mean ≠ exam1Ax.mean
  rw [HesitantFuzzyElement.mean_def, HesitantFuzzyElement.mean_def,
    HesitantFuzzyElement.card_def, HesitantFuzzyElement.card_def, exam1_union_inter_AB_A_elems]
  simp only [exam1Ax, HesitantFuzzyElement.elems_ofList]
  norm_num

/-- Second non-equality in `\label{exam1}` (`A.tex:977`): `((A ∪ B) ∩ A)(x) ≠_m A(x)`. -/
theorem exam1_2 : ¬ (((exam1A ∪ exam1B) ∩ exam1A) ()).EqM (exam1A ()) := by
  rw [HesitantFuzzyElement.eqM_iff]
  change ((exam1Ax ∪ exam1Bx) ∩ exam1Ax).mean ≠ exam1Ax.mean
  rw [HesitantFuzzyElement.mean_def, HesitantFuzzyElement.mean_def,
    HesitantFuzzyElement.card_def, HesitantFuzzyElement.card_def, exam1_inter_union_AB_A_elems]
  simp only [exam1Ax, HesitantFuzzyElement.elems_ofList]
  norm_num

/-- Third non-equality in `\label{exam1}` (`A.tex:979`):
`((A ∪ B) ∩ C)(x) ≠_m ((A ∩ C) ∪ (B ∩ C))(x)`. -/
theorem exam1_3 :
    ¬ (((exam1A ∪ exam1B) ∩ exam1C) ()).EqM (((exam1A ∩ exam1C) ∪ (exam1B ∩ exam1C)) ()) := by
  rw [HesitantFuzzyElement.eqM_iff]
  change ((exam1Ax ∪ exam1Bx) ∩ exam1Cx).mean ≠
    ((exam1Ax ∩ exam1Cx) ∪ (exam1Bx ∩ exam1Cx)).mean
  simp only [HesitantFuzzyElement.mean_def, HesitantFuzzyElement.card_def,
    exam1_inter_union_AB_C_elems, exam1_union_inter_AC_BC_elems]
  norm_num

/-- Fourth non-equality in `\label{exam1}` (`A.tex:981`):
`((A ∩ B) ∪ C)(x) ≠_m ((A ∪ C) ∩ (B ∪ C))(x)`. -/
theorem exam1_4 :
    ¬ (((exam1A ∩ exam1B) ∪ exam1C) ()).EqM (((exam1A ∪ exam1C) ∩ (exam1B ∪ exam1C)) ()) := by
  rw [HesitantFuzzyElement.eqM_iff]
  change ((exam1Ax ∩ exam1Bx) ∪ exam1Cx).mean ≠
    ((exam1Ax ∪ exam1Cx) ∩ (exam1Bx ∪ exam1Cx)).mean
  simp only [HesitantFuzzyElement.mean_def, HesitantFuzzyElement.card_def,
    exam1_union_inter_AB_C_elems, exam1_inter_union_AC_BC_elems]
  norm_num

/-- Membership distinction in `\label{exam1}` (`A.tex:983`):
`0.4 ∉ ((A ∩ B) ∪ C)(x)` whereas `0.4 ∈ ((A ∪ C) ∩ (B ∪ C))(x)`. -/
theorem exam1_5 :
    (0.4 : ℝ) ∉ (((exam1A ∩ exam1B) ∪ exam1C) ()).elems ∧
      (0.4 : ℝ) ∈ (((exam1A ∪ exam1C) ∩ (exam1B ∪ exam1C)) ()).elems := by
  change (0.4 : ℝ) ∉ ((exam1Ax ∩ exam1Bx) ∪ exam1Cx).elems ∧
    (0.4 : ℝ) ∈ ((exam1Ax ∪ exam1Cx) ∩ (exam1Bx ∪ exam1Cx)).elems
  rw [exam1_union_inter_AB_C_elems, exam1_inter_union_AC_BC_elems]
  simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false]
  constructor <;> norm_num

/-- Combined statement of `\label{exam1}` (Example 2.32, `A.tex:970-984`). -/
theorem exam1 :
    ¬ (((exam1A ∩ exam1B) ∪ exam1A) ()).EqM (exam1A ()) ∧
      ¬ (((exam1A ∪ exam1B) ∩ exam1A) ()).EqM (exam1A ()) ∧
      ¬ (((exam1A ∪ exam1B) ∩ exam1C) ()).EqM (((exam1A ∩ exam1C) ∪ (exam1B ∩ exam1C)) ()) ∧
      ¬ (((exam1A ∩ exam1B) ∪ exam1C) ()).EqM (((exam1A ∪ exam1C) ∩ (exam1B ∪ exam1C)) ()) ∧
      ((0.4 : ℝ) ∉ (((exam1A ∩ exam1B) ∪ exam1C) ()).elems ∧
        (0.4 : ℝ) ∈ (((exam1A ∪ exam1C) ∩ (exam1B ∪ exam1C)) ()).elems) :=
  ⟨exam1_1, exam1_2, exam1_3, exam1_4, exam1_5⟩

/-- The eight non-equalities in `≠` and `≠_n` deduced from `\label{thm1}` and `\label{exam1}`
(`A.tex:986-996`). -/
theorem exam1_not_eq :
    (exam1A ∩ exam1B) ∪ exam1A ≠ exam1A ∧
      (exam1A ∪ exam1B) ∩ exam1A ≠ exam1A ∧
      (exam1A ∪ exam1B) ∩ exam1C ≠ (exam1A ∩ exam1C) ∪ (exam1B ∩ exam1C) ∧
      (exam1A ∩ exam1B) ∪ exam1C ≠ (exam1A ∪ exam1C) ∩ (exam1B ∪ exam1C) ∧
      ¬ ((exam1A ∩ exam1B) ∪ exam1A).EqN exam1A ∧
      ¬ ((exam1A ∪ exam1B) ∩ exam1A).EqN exam1A ∧
      ¬ ((exam1A ∪ exam1B) ∩ exam1C).EqN ((exam1A ∩ exam1C) ∪ (exam1B ∩ exam1C)) ∧
      ¬ ((exam1A ∩ exam1B) ∪ exam1C).EqN ((exam1A ∪ exam1C) ∩ (exam1B ∪ exam1C)) := by
  have hnotM₁ : ¬ ((exam1A ∩ exam1B) ∪ exam1A).EqM exam1A := fun h ↦ exam1_1 ⟨h.1 (), h.2 ()⟩
  have hnotM₂ : ¬ ((exam1A ∪ exam1B) ∩ exam1A).EqM exam1A := fun h ↦ exam1_2 ⟨h.1 (), h.2 ()⟩
  have hnotM₃ : ¬ ((exam1A ∪ exam1B) ∩ exam1C).EqM ((exam1A ∩ exam1C) ∪ (exam1B ∩ exam1C)) :=
    fun h ↦ exam1_3 ⟨h.1 (), h.2 ()⟩
  have hnotM₄ : ¬ ((exam1A ∩ exam1B) ∪ exam1C).EqM ((exam1A ∪ exam1C) ∩ (exam1B ∪ exam1C)) :=
    fun h ↦ exam1_4 ⟨h.1 (), h.2 ()⟩
  exact ⟨fun h ↦ hnotM₁ (thm1_1 h).2.2,
    fun h ↦ hnotM₂ (thm1_1 h).2.2,
    fun h ↦ hnotM₃ (thm1_1 h).2.2,
    fun h ↦ hnotM₄ (thm1_1 h).2.2,
    fun h ↦ hnotM₁ (thm1_5 h).2.2,
    fun h ↦ hnotM₂ (thm1_5 h).2.2,
    fun h ↦ hnotM₃ (thm1_5 h).2.2,
    fun h ↦ hnotM₄ (thm1_5 h).2.2⟩

/-- Exact multiset verification for `A.tex:979` in Example 2.32: `((A ∪ B) ∩ C)(x)` has 7
elements (containing two copies of `0.5`), whereas the printed listing
`{0.3, 0.3, 0.3, 0.4, 0.45, 0.5}` has 6 elements. -/
theorem exam1_errata_inter_union_AB_C :
    (((exam1A ∪ exam1B) ∩ exam1C) ()).elems =
        Multiset.ofList [0.3, 0.3, 0.3, 0.4, 0.45, 0.5, 0.5] ∧
      (((exam1A ∪ exam1B) ∩ exam1C) ()).elems ≠
        Multiset.ofList [0.3, 0.3, 0.3, 0.4, 0.45, 0.5] := by
  have heq : (((exam1A ∪ exam1B) ∩ exam1C) ()).elems =
      Multiset.ofList [0.3, 0.3, 0.3, 0.4, 0.45, 0.5, 0.5] := by
    change ((exam1Ax ∪ exam1Bx) ∩ exam1Cx).elems =
      Multiset.ofList [0.3, 0.3, 0.3, 0.4, 0.45, 0.5, 0.5]
    rw [exam1_inter_union_AB_C_elems]
    simp only [← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero]
    ac_rfl
  refine ⟨heq, fun h ↦ ?_⟩
  have hcard := congrArg Multiset.card (heq.symm.trans h)
  simp at hcard

/-- Exact multiset verification for `A.tex:979` in Example 2.32: `((A ∩ C) ∪ (B ∩ C))(x)` has 8
elements (containing two copies of `0.5`), whereas the printed listing
`{0.3, 0.3, 0.3, 0.3, 0.4, 0.45, 0.5}` has 7 elements. -/
theorem exam1_errata_union_inter_AC_BC :
    (((exam1A ∩ exam1C) ∪ (exam1B ∩ exam1C)) ()).elems =
        Multiset.ofList [0.3, 0.3, 0.3, 0.3, 0.4, 0.45, 0.5, 0.5] ∧
      (((exam1A ∩ exam1C) ∪ (exam1B ∩ exam1C)) ()).elems ≠
        Multiset.ofList [0.3, 0.3, 0.3, 0.3, 0.4, 0.45, 0.5] := by
  have heq : (((exam1A ∩ exam1C) ∪ (exam1B ∩ exam1C)) ()).elems =
      Multiset.ofList [0.3, 0.3, 0.3, 0.3, 0.4, 0.45, 0.5, 0.5] := by
    change ((exam1Ax ∩ exam1Cx) ∪ (exam1Bx ∩ exam1Cx)).elems =
      Multiset.ofList [0.3, 0.3, 0.3, 0.3, 0.4, 0.45, 0.5, 0.5]
    rw [exam1_union_inter_AC_BC_elems]
    simp only [← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero]
    ac_rfl
  refine ⟨heq, fun h ↦ ?_⟩
  have hcard := congrArg Multiset.card (heq.symm.trans h)
  simp at hcard

/-- Exact multiset verification for `A.tex:981` in Example 2.32: `((A ∪ C) ∩ (B ∪ C))(x)` has 10
elements (containing three copies of `0.5`), whereas the printed listing
`{0.3, 0.3, 0.3, 0.3, 0.4, 0.45, 0.45, 0.5, 0.5}` has 9 elements. -/
theorem exam1_errata_inter_union_AC_BC :
    (((exam1A ∪ exam1C) ∩ (exam1B ∪ exam1C)) ()).elems =
        Multiset.ofList [0.3, 0.3, 0.3, 0.3, 0.4, 0.45, 0.45, 0.5, 0.5, 0.5] ∧
      (((exam1A ∪ exam1C) ∩ (exam1B ∪ exam1C)) ()).elems ≠
        Multiset.ofList [0.3, 0.3, 0.3, 0.3, 0.4, 0.45, 0.45, 0.5, 0.5] := by
  have heq : (((exam1A ∪ exam1C) ∩ (exam1B ∪ exam1C)) ()).elems =
      Multiset.ofList [0.3, 0.3, 0.3, 0.3, 0.4, 0.45, 0.45, 0.5, 0.5, 0.5] := by
    change ((exam1Ax ∪ exam1Cx) ∩ (exam1Bx ∪ exam1Cx)).elems =
      Multiset.ofList [0.3, 0.3, 0.3, 0.3, 0.4, 0.45, 0.45, 0.5, 0.5, 0.5]
    rw [exam1_inter_union_AC_BC_elems]
    simp only [← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero]
    ac_rfl
  refine ⟨heq, fun h ↦ ?_⟩
  have hcard := congrArg Multiset.card (heq.symm.trans h)
  simp at hcard

end Papers.arxiv_2311_04256
