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
- Source: arXiv:2311.04256 (v1), https://arxiv.org/abs/2311.04256
- Copyright: Copyright © 2023–2025 Shizhan Lu, Zeshui Xu, Zhu Fu, Longsheng Cheng, Tongbin Yang
- License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided as-is without warranties; see Section 5 of CC BY 4.0.
- Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
- Non-endorsement notice: Adaptation is not endorsed by the original authors or licensors.
-/

public import Papers.arxiv_2311_04256.BinaryOps

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Ternary Intersection and Union Laws for Hesitant Fuzzy Sets

This module formalizes Section 2.4 (`A.tex:577-839`) of `arXiv:2311.04256v1` strictly inside
`namespace Papers.arxiv_2311_04256`, establishing how inclusion relations behave when a third
hesitant fuzzy set `C` is combined by union or intersection with a pair `A ⊂_* B`, together with
the counterexample suite of Example 2.25 and the intersection-distributivity result of
Proposition 2.26.

## Main declarations

- `HesitantFuzzyElement.subsetSOT_union_of_subsetSOT`: element-level `⊂_{sot}` monotonicity under
  union on the right.
- `pro1nwa` (`pro1nwa_1`–`pro1nwa_5`) and `pro1nwa_prime` (`pro1nwa_prime_1`, `pro1nwa_prime_2`):
  Propositions 2.22 and 2.22', inclusion of `A` in `B ∪ C` when `A ⊂_* B`.
- `pro2adnew` (`pro2adnew_1`–`pro2adnew_5`): Proposition 2.23, inclusion of
  `A ∩ C` in `B ∩ C` when `A ⊂_* B`.
- `HesitantFuzzyElement.union_subsetSOT_union_of_subsetSOT`: element-level `⊂_{sot}` monotonicity
  for unions.
- `pro2` (`pro2_part1`–`pro2_part8`) and `pro2_prime` (`pro2_prime_1`, `pro2_prime_2`):
  Propositions 2.24 and 2.24', inclusion of `A ∪ C` in `B ∪ C` when `A ⊂_* B`.
- `Exam215U`, `exam215A`, `exam215B`, `exam215C`, `exam215_1`–`exam215_6`, `exam215`:
  Example 2.25, counterexamples to monotonicity of `∩ C` and `∪ C`.
- `pro2_17` (`pro2_17_1`–`pro2_17_4`) and `pro2_17_3_converse_counterexample`:
  Proposition 2.26 and the counterexample to the converse of Part (3).

## Source correspondence

- `\label{pro1nwa}` (`A.tex:583-673`) → `pro1nwa` (`pro1nwa_1`–`pro1nwa_5`), `pro1nwa_prime`
- `\label{pro2adnew}` (`A.tex:675-689`) → `pro2adnew` (`pro2adnew_1`–`pro2adnew_5`)
- `\label{pro2}` (`A.tex:693-745`) → `pro2` (`pro2_part1`–`pro2_part8`), `pro2_prime`
- `\label{exam215}` (`A.tex:749-796`) → `Exam215U`, `exam215A`, `exam215B`, `exam215C`,
  `exam215` (`exam215_1`–`exam215_6`)
- `\label{pro2.17}` (`A.tex:802-837`) → `pro2_17` (`pro2_17_1`–`pro2_17_4`),
  `pro2_17_3_converse_counterexample`
-/

public section

namespace Papers.arxiv_2311_04256

open scoped HesitantFuzzySet

variable {U : Type*}

/-! ### Private Helpers for Concrete Counterexample Computations -/

private lemma hfs_subsetP_iff (A B : HesitantFuzzySet U) :
    A.SubsetP B ↔ ∀ x, (A x).SubsetP (B x) := Iff.rfl

private lemma hfs_subsetA_iff (A B : HesitantFuzzySet U) :
    A.SubsetA B ↔ ∀ x, (A x).SubsetA (B x) := Iff.rfl

private lemma hfs_subsetN_iff (A B : HesitantFuzzySet U) :
    A.SubsetN B ↔ ∀ x, (A x).SubsetN (B x) := Iff.rfl

private lemma mk_hfe_mem_Icc {L : List ℝ}
    (h : List.all L (fun x ↦ decide (0 ≤ x ∧ x ≤ 1)) = true) :
    ∀ x ∈ L, x ∈ Set.Icc (0 : ℝ) 1 := fun x hx ↦
  of_decide_eq_true (List.all_eq_true.mp h x hx)

private lemma lowerBound_ofList_eq {L : List ℝ} {l : ℝ}
    (h : (decide (l ∈ L) && List.all L (fun x ↦ decide (l ≤ x))) = true)
    (hne : L ≠ [] := by decide)
    (hmem : ∀ x ∈ L, x ∈ Set.Icc (0 : ℝ) 1 := by exact mk_hfe_mem_Icc (by norm_num)) :
    (HesitantFuzzyElement.ofList L hne hmem).lowerBound = l := by
  rcases Bool.and_eq_true_iff.mp h with ⟨hmemL, hall⟩
  let S := HesitantFuzzyElement.ofList L hne hmem
  exact le_antisymm
    (S.lowerBound_le (Multiset.mem_coe.mpr (of_decide_eq_true hmemL)))
    (S.le_lowerBound_iff.mpr fun x hx ↦
      of_decide_eq_true (List.all_eq_true.mp hall x (Multiset.mem_coe.mp hx)))

private lemma upperBound_ofList_eq {L : List ℝ} {u : ℝ}
    (h : (decide (u ∈ L) && List.all L (fun x ↦ decide (x ≤ u))) = true)
    (hne : L ≠ [] := by decide)
    (hmem : ∀ x ∈ L, x ∈ Set.Icc (0 : ℝ) 1 := by exact mk_hfe_mem_Icc (by norm_num)) :
    (HesitantFuzzyElement.ofList L hne hmem).upperBound = u := by
  rcases Bool.and_eq_true_iff.mp h with ⟨hmemL, hall⟩
  let S := HesitantFuzzyElement.ofList L hne hmem
  exact le_antisymm
    (S.upperBound_le_iff.mpr fun x hx ↦
      of_decide_eq_true (List.all_eq_true.mp hall x (Multiset.mem_coe.mp hx)))
    (S.le_upperBound (Multiset.mem_coe.mpr (of_decide_eq_true hmemL)))

private lemma inter_elems_of_bounds {S₁ S₂ : HesitantFuzzyElement} {L₁ L₂ : List ℝ} {u₁ u₂ : ℝ}
    (h₁ : S₁.elems = Multiset.ofList L₁) (h₂ : S₂.elems = Multiset.ofList L₂)
    (hu₁ : S₁.upperBound = u₁) (hu₂ : S₂.upperBound = u₂) :
    (S₁ ∩ S₂).elems =
      Multiset.ofList ((L₁ ++ L₂).filter (fun h ↦ decide (h ≤ min u₁ u₂))) := by
  have hadd : Multiset.ofList L₁ + Multiset.ofList L₂ = Multiset.ofList (L₁ ++ L₂) :=
    (Multiset.coe_add L₁ L₂).symm
  rw [HesitantFuzzyElement.inter_elems, h₁, h₂, hu₁, hu₂, hadd]
  exact (Multiset.filter_coe (· ≤ min u₁ u₂) (L₁ ++ L₂)).symm

private lemma union_elems_of_bounds {S₁ S₂ : HesitantFuzzyElement} {L₁ L₂ : List ℝ} {l₁ l₂ : ℝ}
    (h₁ : S₁.elems = Multiset.ofList L₁) (h₂ : S₂.elems = Multiset.ofList L₂)
    (hl₁ : S₁.lowerBound = l₁) (hl₂ : S₂.lowerBound = l₂) :
    (S₁ ∪ S₂).elems =
      Multiset.ofList ((L₁ ++ L₂).filter (fun h ↦ decide (max l₁ l₂ ≤ h))) := by
  have hadd : Multiset.ofList L₁ + Multiset.ofList L₂ = Multiset.ofList (L₁ ++ L₂) :=
    (Multiset.coe_add L₁ L₂).symm
  rw [HesitantFuzzyElement.union_elems, h₁, h₂, hl₁, hl₂, hadd]
  exact (Multiset.filter_coe (max l₁ l₂ ≤ ·) (L₁ ++ L₂)).symm

private lemma subsetM_iff_of_elems_eq_ofList {S₁ S₂ : HesitantFuzzyElement} {L₁ L₂ : List ℝ}
    (h₁ : S₁.elems = Multiset.ofList L₁) (h₂ : S₂.elems = Multiset.ofList L₂) :
    S₁.SubsetM S₂ ↔ L₁.sum / (L₁.length : ℝ) ≤ L₂.sum / (L₂.length : ℝ) := by
  have hm : ∀ (S : HesitantFuzzyElement) (L : List ℝ), S.elems = Multiset.ofList L →
      S.mean = L.sum / (L.length : ℝ) := by
    intro S L hL
    rw [HesitantFuzzyElement.mean_def, HesitantFuzzyElement.card_def, hL]
    exact congrArg₂ (· / ·) (Multiset.sum_coe L) (congrArg Nat.cast (Multiset.coe_card L))
  rw [HesitantFuzzyElement.subsetM_def, hm S₁ L₁ h₁, hm S₂ L₂ h₂]

private lemma not_subsetT_of_elems_eq_ofList {S₁ S₂ : HesitantFuzzyElement} {L₁ L₂ : List ℝ}
    (h₁ : S₁.elems = Multiset.ofList L₁) (h₂ : S₂.elems = Multiset.ofList L₂)
    (hlen : ¬ (L₁.length < L₂.length)) : ¬ S₁.SubsetT S₂ := by
  rintro ⟨hcard, _⟩
  rw [HesitantFuzzyElement.card_def, HesitantFuzzyElement.card_def, h₁, h₂,
    Multiset.coe_card, Multiset.coe_card] at hcard
  exact hlen hcard

private lemma not_subsetSOT_of_elems_eq_ofList {S₁ S₂ : HesitantFuzzyElement} {L₁ L₂ : List ℝ}
    (h₁ : S₁.elems = Multiset.ofList L₁) (h₂ : S₂.elems = Multiset.ofList L₂)
    (i : ℕ) (t : ℝ) (hi₂ : i < L₂.length)
    (h₂f : (L₂.filter (fun h ↦ decide (t ≤ h))).length < i + 1)
    (h₁f : i + 1 ≤ (L₁.filter (fun h ↦ decide (t ≤ h))).length) :
    ¬ S₁.SubsetSOT S₂ := by
  have hc₂ : S₂.card = L₂.length := by
    rw [HesitantFuzzyElement.card_def, h₂, Multiset.coe_card]
  have hf : ∀ (S : HesitantFuzzyElement) (L : List ℝ), S.elems = Multiset.ofList L →
      (S.elems.filter (t ≤ ·)).card = (L.filter (fun h ↦ decide (t ≤ h))).length := by
    intro S L hL; rw [hL]; simp [Multiset.coe_card]
  have hi₂' : i < S₂.card := hc₂.symm ▸ hi₂
  have h₁' : i + 1 ≤ (S₁.elems.filter (t ≤ ·)).card := by rw [hf S₁ L₁ h₁]; exact h₁f
  have h₂' : (S₂.elems.filter (t ≤ ·)).card < i + 1 := by rw [hf S₂ L₂ h₂]; exact h₂f
  rw [HesitantFuzzyElement.subsetSOT_iff]
  intro h
  have hi₁ : i < S₁.card :=
    lt_of_lt_of_le h₁' (Multiset.card_le_card (Multiset.filter_le _ _))
  have ht₁ : t ≤ S₁.descSeq[i]'(by simp [hi₁]) :=
    (S₁.le_descSeq_iff_le_card_filter i hi₁ t).mpr h₁'
  have ht₂ : t ≤ S₂.descSeq[i]'(by simp [hi₂']) := le_trans ht₁ (h i (lt_min hi₁ hi₂'))
  have hge := (S₂.le_descSeq_iff_le_card_filter i hi₂' t).mp ht₂
  omega

private lemma subsetT_of_card_lt_of_upperBound_le_filter {S₁ S₂ : HesitantFuzzyElement}
    (hcard : S₁.card < S₂.card)
    (hfilter : S₁.card ≤ (S₂.elems.filter (S₁.upperBound ≤ ·)).card) :
    S₁.SubsetT S₂ := by
  refine ⟨hcard, fun i hi ↦ ?_⟩
  have hi₁ : i < S₁.card := lt_of_lt_of_le hi (min_le_left _ _)
  have hi₂ : i < S₂.card := lt_of_lt_of_le hi (min_le_right _ _)
  have h1 : S₁.descSeq[i]'(by simp [hi₁]) ≤ S₁.upperBound :=
    S₁.le_upperBound ((S₁.mem_descSeq).mp (List.getElem_mem (by simp [hi₁])))
  have h2 : S₁.upperBound ≤ S₂.descSeq[i]'(by simp [hi₂]) :=
    (S₂.le_descSeq_iff_le_card_filter i hi₂ S₁.upperBound).mpr (by omega)
  exact le_trans h1 h2

private lemma subsetT_of_elems_eq_ofList_of_upperBound_le_filter
    {S₁ S₂ : HesitantFuzzyElement} {L₁ L₂ : List ℝ} {u₁ : ℝ}
    (h₁ : S₁.elems = Multiset.ofList L₁) (h₂ : S₂.elems = Multiset.ofList L₂)
    (hu₁ : S₁.upperBound = u₁)
    (hcard : L₁.length < L₂.length)
    (hfilter : L₁.length ≤ (L₂.filter (fun h ↦ decide (u₁ ≤ h))).length) :
    S₁.SubsetT S₂ := by
  have hc₁ : S₁.card = L₁.length := by rw [HesitantFuzzyElement.card_def, h₁, Multiset.coe_card]
  have hc₂ : S₂.card = L₂.length := by rw [HesitantFuzzyElement.card_def, h₂, Multiset.coe_card]
  have hf₂ : (S₂.elems.filter (S₁.upperBound ≤ ·)).card =
      (L₂.filter (fun h ↦ decide (u₁ ≤ h))).length := by
    rw [h₂, hu₁]; simp [Multiset.coe_card]
  exact subsetT_of_card_lt_of_upperBound_le_filter (by omega) (by omega)

private lemma subsetT_of_card_eq_two {S₁ S₂ : HesitantFuzzyElement}
    (hc₁ : S₁.card = 2) (hcard : S₁.card < S₂.card)
    (hup : S₁.upperBound ≤ S₂.upperBound)
    (hlow : 2 ≤ (S₂.elems.filter (S₁.lowerBound ≤ ·)).card) :
    S₁.SubsetT S₂ := by
  refine ⟨hcard, fun i hi ↦ ?_⟩
  have hi₁ : i < S₁.card := lt_of_lt_of_le hi (min_le_left _ _)
  have hi₂ : i < S₂.card := lt_of_lt_of_le hi (min_le_right _ _)
  have hi2 : i = 0 ∨ i = 1 := by omega
  rcases hi2 with rfl | rfl
  · simpa using hup
  · have hlast : S₁.descSeq[1]'(by simp [hi₁]) = S₁.lowerBound := by
      simpa [hc₁] using S₁.descSeq_last
    rw [hlast]
    exact (S₂.le_descSeq_iff_le_card_filter 1 hi₂ S₁.lowerBound).mpr hlow

/-! ### Propositions 2.22 and 2.22' -/

namespace HesitantFuzzyElement

/-- Element-level Proposition 2.22'(1): if `S₁ ⊂_{sot} S₂`, then `S₁ ⊂_{sot} S₂ ∪ S₃`. -/
theorem subsetSOT_union_of_subsetSOT {S₁ S₂ : HesitantFuzzyElement} (S₃ : HesitantFuzzyElement)
    (h : S₁.SubsetSOT S₂) : S₁.SubsetSOT (S₂ ∪ S₃) := by
  rw [subsetSOT_iff] at h ⊢
  have h₂₃ := (subsetSOT_iff S₂ (S₂ ∪ S₃)).mp (subsetSOT_union_left S₂ S₃)
  intro i hi
  have hi₁ : i < S₁.card := lt_of_lt_of_le hi (min_le_left _ _)
  have hiu : i < (S₂ ∪ S₃).card := lt_of_lt_of_le hi (min_le_right _ _)
  rcases lt_or_ge i S₂.card with hi₂ | hge
  · exact le_trans (h i (lt_min hi₁ hi₂)) (h₂₃ i (lt_min hi₂ hiu))
  · have hlast₂ : S₂.card - 1 < S₂.card := Nat.sub_lt S₂.card_pos Nat.one_pos
    have hlast₁ : S₂.card - 1 < S₁.card := lt_of_lt_of_le hlast₂ (le_trans hge (le_of_lt hi₁))
    calc
      S₁.descSeq[i]'(by simp [hi₁]) ≤ S₁.descSeq[S₂.card - 1]'(by simp [hlast₁]) :=
        S₁.descSeq_antitone hlast₁ hi₁ (by omega)
      _ ≤ S₂.descSeq[S₂.card - 1]'(by simp [hlast₂]) := h (S₂.card - 1) (lt_min hlast₁ hlast₂)
      _ = S₂.lowerBound := S₂.descSeq_last
      _ ≤ (S₂ ∪ S₃).lowerBound := by simp
      _ ≤ (S₂ ∪ S₃).descSeq[i]'(by simp [hiu]) :=
        (S₂ ∪ S₃).lowerBound_le (((S₂ ∪ S₃).mem_descSeq).mp (List.getElem_mem (by simp [hiu])))

end HesitantFuzzyElement

/-- Part (1) of `\label{pro1nwa}`: if `A ⊂_p B`, then `A ⊂_p B ∪ C`. -/
theorem pro1nwa_1 {A B : HesitantFuzzySet U} (C : HesitantFuzzySet U) (h : A.SubsetP B) :
    A.SubsetP (B ∪ C) := by
  intro x
  simp only [HesitantFuzzyElement.subsetP_def, HesitantFuzzySet.union_apply,
    HesitantFuzzyElement.union_upperBound]
  exact le_max_of_le_left (h x)

/-- Part (2) of `\label{pro1nwa}`: if `A ⊂_a B`, then `A ⊂_a B ∪ C`. -/
theorem pro1nwa_2 {A B : HesitantFuzzySet U} (C : HesitantFuzzySet U) (h : A.SubsetA B) :
    A.SubsetA (B ∪ C) := by
  intro x
  simp only [HesitantFuzzyElement.subsetA_def, HesitantFuzzySet.union_apply,
    HesitantFuzzyElement.union_upperBound, HesitantFuzzyElement.union_lowerBound]
  exact ⟨le_max_of_le_left (h x).1, le_max_of_le_left (h x).2⟩

/-- Part (1) of Proposition 2.22' (`\label{pro1nwa}'`): if `A ⊂_{sot} B`, then
`A ⊂_{sot} B ∪ C`. -/
theorem pro1nwa_prime_1 {A B : HesitantFuzzySet U} (C : HesitantFuzzySet U) (h : A.SubsetSOT B) :
    A.SubsetSOT (B ∪ C) :=
  fun x ↦ HesitantFuzzyElement.subsetSOT_union_of_subsetSOT (C x) (h x)

/-- Part (2) of Proposition 2.22' (`\label{pro1nwa}'`): if `A ⊂_n B`, then `A ⊂_{sot} B ∪ C`. -/
theorem pro1nwa_prime_2 {A B : HesitantFuzzySet U} (C : HesitantFuzzySet U) (h : A.SubsetN B) :
    A.SubsetSOT (B ∪ C) :=
  pro1nwa_prime_1 C (pro9ch_9 h)

/-- Combined statement of Proposition 2.22' (`\label{pro1nwa}'` (1)–(2)). -/
theorem pro1nwa_prime (A B C : HesitantFuzzySet U) :
    (A.SubsetSOT B → A.SubsetSOT (B ∪ C)) ∧ (A.SubsetN B → A.SubsetSOT (B ∪ C)) :=
  ⟨pro1nwa_prime_1 C, pro1nwa_prime_2 C⟩

/-- Part (3) of `\label{pro1nwa}`: if `A ⊂_s B`, then at least one of `A(x) ⊂_s (B ∪ C)(x)` and
`A(x) ⊂_t (B ∪ C)(x)` holds. -/
theorem pro1nwa_3 {A B : HesitantFuzzySet U} (C : HesitantFuzzySet U) (h : A.SubsetS B) (x : U) :
    (A x).SubsetS ((B ∪ C) x) ∨ (A x).SubsetT ((B ∪ C) x) :=
  pro1nwa_prime_1 C (fun y ↦ (HesitantFuzzyElement.subsetSOT_def _ _).mpr (Or.inl (h y))) x

/-- Part (4) of `\label{pro1nwa}`: if `A ⊂_t B`, then at least one of `A(x) ⊂_s (B ∪ C)(x)` and
`A(x) ⊂_t (B ∪ C)(x)` holds. -/
theorem pro1nwa_4 {A B : HesitantFuzzySet U} (C : HesitantFuzzySet U) (h : A.SubsetT B) (x : U) :
    (A x).SubsetS ((B ∪ C) x) ∨ (A x).SubsetT ((B ∪ C) x) :=
  pro1nwa_prime_1 C (fun y ↦ (HesitantFuzzyElement.subsetSOT_def _ _).mpr (Or.inr (h y))) x

/-- Part (5) of `\label{pro1nwa}`: if `A ⊂_n B`, then at least one of `A(x) ⊂_s (B ∪ C)(x)` and
`A(x) ⊂_t (B ∪ C)(x)` holds. -/
theorem pro1nwa_5 {A B : HesitantFuzzySet U} (C : HesitantFuzzySet U) (h : A.SubsetN B) (x : U) :
    (A x).SubsetS ((B ∪ C) x) ∨ (A x).SubsetT ((B ∪ C) x) :=
  pro1nwa_prime_2 C h x

/-- Combined statement of `\label{pro1nwa}` (Proposition 2.22 (1)–(5)). -/
theorem pro1nwa (A B C : HesitantFuzzySet U) (x : U) :
    (A.SubsetP B → A.SubsetP (B ∪ C)) ∧ (A.SubsetA B → A.SubsetA (B ∪ C)) ∧
      (A.SubsetS B → (A x).SubsetS ((B ∪ C) x) ∨ (A x).SubsetT ((B ∪ C) x)) ∧
      (A.SubsetT B → (A x).SubsetS ((B ∪ C) x) ∨ (A x).SubsetT ((B ∪ C) x)) ∧
      (A.SubsetN B → (A x).SubsetS ((B ∪ C) x) ∨ (A x).SubsetT ((B ∪ C) x)) :=
  ⟨pro1nwa_1 C, pro1nwa_2 C, fun h ↦ pro1nwa_3 C h x,
    fun h ↦ pro1nwa_4 C h x, fun h ↦ pro1nwa_5 C h x⟩

/-! ### Proposition 2.23 -/

/-- Part (1) of `\label{pro2adnew}`: if `A ⊂_p B`, then `A ∩ C ⊂_p B ∩ C`. -/
theorem pro2adnew_1 {A B : HesitantFuzzySet U} (C : HesitantFuzzySet U) (h : A.SubsetP B) :
    (A ∩ C).SubsetP (B ∩ C) := by
  intro x
  simp only [HesitantFuzzyElement.subsetP_def, HesitantFuzzySet.inter_apply,
    HesitantFuzzyElement.inter_upperBound]
  exact min_le_min_right _ (h x)

/-- Part (2) of `\label{pro2adnew}`: if `A ⊂_a B`, then `A ∩ C ⊂_a B ∩ C`. -/
theorem pro2adnew_2 {A B : HesitantFuzzySet U} (C : HesitantFuzzySet U) (h : A.SubsetA B) :
    (A ∩ C).SubsetA (B ∩ C) := by
  intro x
  simp only [HesitantFuzzyElement.subsetA_def, HesitantFuzzySet.inter_apply,
    HesitantFuzzyElement.inter_upperBound, HesitantFuzzyElement.inter_lowerBound]
  exact ⟨min_le_min_right _ (h x).1, min_le_min_right _ (h x).2⟩

/-- Part (3) of `\label{pro2adnew}`: if `A ⊂_s B`, then `A ∩ C ⊂_a B ∩ C`. -/
theorem pro2adnew_3 {A B : HesitantFuzzySet U} (C : HesitantFuzzySet U) (h : A.SubsetS B) :
    (A ∩ C).SubsetA (B ∩ C) :=
  pro2adnew_2 C (pro9ch_3 h)

/-- Part (4) of `\label{pro2adnew}`: if `A ⊂_t B`, then `A ∩ C ⊂_p B ∩ C`. -/
theorem pro2adnew_4 {A B : HesitantFuzzySet U} (C : HesitantFuzzySet U) (h : A.SubsetT B) :
    (A ∩ C).SubsetP (B ∩ C) :=
  pro2adnew_1 C (pro9ch_5 h)

/-- Part (5) of `\label{pro2adnew}`: if `A ⊂_n B`, then `A ∩ C ⊂_a B ∩ C`. -/
theorem pro2adnew_5 {A B : HesitantFuzzySet U} (C : HesitantFuzzySet U) (h : A.SubsetN B) :
    (A ∩ C).SubsetA (B ∩ C) :=
  pro2adnew_2 C (pro9ch_7 h)

/-- Combined statement of `\label{pro2adnew}` (Proposition 2.23 (1)–(5)). -/
theorem pro2adnew (A B C : HesitantFuzzySet U) :
    (A.SubsetP B → (A ∩ C).SubsetP (B ∩ C)) ∧ (A.SubsetA B → (A ∩ C).SubsetA (B ∩ C)) ∧
      (A.SubsetS B → (A ∩ C).SubsetA (B ∩ C)) ∧ (A.SubsetT B → (A ∩ C).SubsetP (B ∩ C)) ∧
      (A.SubsetN B → (A ∩ C).SubsetA (B ∩ C)) :=
  ⟨pro2adnew_1 C, pro2adnew_2 C, pro2adnew_3 C, pro2adnew_4 C, pro2adnew_5 C⟩

/-! ### Propositions 2.24 and 2.24' -/

namespace HesitantFuzzyElement

private lemma card_filter_le_of_subsetSOT {S₁ S₂ : HesitantFuzzyElement}
    (h : S₁.SubsetSOT S₂) {t : ℝ} (ht : S₂.lowerBound < t) :
    (S₁.elems.filter (t ≤ ·)).card ≤ (S₂.elems.filter (t ≤ ·)).card := by
  rw [subsetSOT_iff] at h
  set k := (S₁.elems.filter (t ≤ ·)).card
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · omega
  · have hk₁ : k - 1 < S₁.card := by
      have hle : k ≤ S₁.card := Multiset.card_le_card (Multiset.filter_le _ _); omega
    have htk : t ≤ S₁.descSeq[k - 1]'(by simp [hk₁]) :=
      (S₁.le_descSeq_iff_le_card_filter (k - 1) hk₁ t).mpr (by omega)
    have hk₂ : k - 1 < S₂.card := by
      by_contra hge; push Not at hge
      have hlast₂ : S₂.card - 1 < S₂.card := Nat.sub_lt S₂.card_pos Nat.one_pos
      have hlast₁ : S₂.card - 1 < S₁.card := lt_of_lt_of_le hlast₂ (le_trans hge (le_of_lt hk₁))
      have h1 := S₁.descSeq_antitone hlast₁ hk₁ (by omega)
      have h2 := h (S₂.card - 1) (lt_min hlast₁ hlast₂)
      rw [S₂.descSeq_last] at h2; linarith
    have htk₂ : t ≤ S₂.descSeq[k - 1]'(by simp [hk₂]) := le_trans htk (h (k - 1) (lt_min hk₁ hk₂))
    have hcard := (S₂.le_descSeq_iff_le_card_filter (k - 1) hk₂ t).mp htk₂; omega

/-- Element-level Proposition 2.24'(1): if `S₁ ⊂_{sot} S₂`, then `S₁ ∪ S₃ ⊂_{sot} S₂ ∪ S₃`. -/
theorem union_subsetSOT_union_of_subsetSOT {S₁ S₂ : HesitantFuzzyElement}
    (S₃ : HesitantFuzzyElement) (h : S₁.SubsetSOT S₂) : (S₁ ∪ S₃).SubsetSOT (S₂ ∪ S₃) := by
  rw [subsetSOT_iff]
  intro i hi
  have hi₁ : i < (S₁ ∪ S₃).card := lt_of_lt_of_le hi (min_le_left _ _)
  have hi₂ : i < (S₂ ∪ S₃).card := lt_of_lt_of_le hi (min_le_right _ _)
  set t := (S₁ ∪ S₃).descSeq[i]'(by simp [hi₁])
  rcases le_or_gt t (S₂ ∪ S₃).lowerBound with hle | hgt
  · exact le_trans hle
      ((S₂ ∪ S₃).lowerBound_le (((S₂ ∪ S₃).mem_descSeq).mp (List.getElem_mem (by simp [hi₂]))))
  · rw [(S₂ ∪ S₃).le_descSeq_iff_le_card_filter i hi₂ t]
    have ht₁ := ((S₁ ∪ S₃).le_descSeq_iff_le_card_filter i hi₁ t).mp le_rfl
    have hle₁ : ((S₁ ∪ S₃).elems.filter (t ≤ ·)).card ≤
        (S₁.elems.filter (t ≤ ·)).card + (S₃.elems.filter (t ≤ ·)).card := by
      rw [← Multiset.card_add, ← Multiset.filter_add]
      refine Multiset.card_le_card ?_
      rw [union_elems, Multiset.filter_filter, ← Multiset.filter_filter]
      exact Multiset.filter_le_filter _ (Multiset.filter_le _ _)
    have heq₂ : ((S₂ ∪ S₃).elems.filter (t ≤ ·)).card =
        (S₂.elems.filter (t ≤ ·)).card + (S₃.elems.filter (t ≤ ·)).card := by
      rw [← Multiset.card_add, ← Multiset.filter_add, union_elems, Multiset.filter_filter]
      have hiff : ∀ a, (t ≤ a ∧ max S₂.lowerBound S₃.lowerBound ≤ a) ↔ t ≤ a :=
        fun a ↦ and_iff_left_of_imp (fun hta ↦ le_trans (by simpa using hgt.le) hta)
      simp only [hiff]
    have hfilter := card_filter_le_of_subsetSOT h
      (lt_of_le_of_lt (le_max_left _ _) (by simpa using hgt))
    omega

end HesitantFuzzyElement

/-- Part (1) of `\label{pro2}`: if `A ⊂_p B`, then `A ∪ C ⊂_p B ∪ C`. -/
theorem pro2_part1 {A B : HesitantFuzzySet U} (C : HesitantFuzzySet U) (h : A.SubsetP B) :
    (A ∪ C).SubsetP (B ∪ C) := by
  intro x
  simp only [HesitantFuzzyElement.subsetP_def, HesitantFuzzySet.union_apply,
    HesitantFuzzyElement.union_upperBound]
  exact max_le_max_right _ (h x)

/-- Part (2) of `\label{pro2}`: if `A ⊂_a B`, then `A ∪ C ⊂_a B ∪ C`. -/
theorem pro2_part2 {A B : HesitantFuzzySet U} (C : HesitantFuzzySet U) (h : A.SubsetA B) :
    (A ∪ C).SubsetA (B ∪ C) := by
  intro x
  simp only [HesitantFuzzyElement.subsetA_def, HesitantFuzzySet.union_apply,
    HesitantFuzzyElement.union_upperBound, HesitantFuzzyElement.union_lowerBound]
  exact ⟨max_le_max_right _ (h x).1, max_le_max_right _ (h x).2⟩

/-- Part (3) of `\label{pro2}`: if `A ⊂_s B`, then `A ∪ C ⊂_a B ∪ C`. -/
theorem pro2_part3 {A B : HesitantFuzzySet U} (C : HesitantFuzzySet U) (h : A.SubsetS B) :
    (A ∪ C).SubsetA (B ∪ C) :=
  pro2_part2 C (pro9ch_3 h)

/-- Part (4) of `\label{pro2}`: if `A ⊂_t B`, then `A ∪ C ⊂_p B ∪ C`. -/
theorem pro2_part4 {A B : HesitantFuzzySet U} (C : HesitantFuzzySet U) (h : A.SubsetT B) :
    (A ∪ C).SubsetP (B ∪ C) :=
  pro2_part1 C (pro9ch_5 h)

/-- Part (5) of `\label{pro2}`: if `A ⊂_n B`, then `A ∪ C ⊂_a B ∪ C`. -/
theorem pro2_part5 {A B : HesitantFuzzySet U} (C : HesitantFuzzySet U) (h : A.SubsetN B) :
    (A ∪ C).SubsetA (B ∪ C) :=
  pro2_part2 C (pro9ch_7 h)

/-- Part (1) of Proposition 2.24' (`\label{pro2}'`): if `A ⊂_{sot} B`, then
`A ∪ C ⊂_{sot} B ∪ C`. -/
theorem pro2_prime_1 {A B : HesitantFuzzySet U} (C : HesitantFuzzySet U) (h : A.SubsetSOT B) :
    (A ∪ C).SubsetSOT (B ∪ C) :=
  fun x ↦ HesitantFuzzyElement.union_subsetSOT_union_of_subsetSOT (C x) (h x)

/-- Part (2) of Proposition 2.24' (`\label{pro2}'`): if `A ⊂_n B`, then `A ∪ C ⊂_{sot} B ∪ C`. -/
theorem pro2_prime_2 {A B : HesitantFuzzySet U} (C : HesitantFuzzySet U) (h : A.SubsetN B) :
    (A ∪ C).SubsetSOT (B ∪ C) :=
  pro2_prime_1 C (pro9ch_9 h)

/-- Combined statement of Proposition 2.24' (`\label{pro2}'` (1)–(2)). -/
theorem pro2_prime (A B C : HesitantFuzzySet U) :
    (A.SubsetSOT B → (A ∪ C).SubsetSOT (B ∪ C)) ∧ (A.SubsetN B → (A ∪ C).SubsetSOT (B ∪ C)) :=
  ⟨pro2_prime_1 C, pro2_prime_2 C⟩

/-- Part (6) of `\label{pro2}`: if `A ⊂_s B`, then at least one of `(A ∪ C)(x) ⊂_s (B ∪ C)(x)`
and `(A ∪ C)(x) ⊂_t (B ∪ C)(x)` holds. -/
theorem pro2_part6 {A B : HesitantFuzzySet U} (C : HesitantFuzzySet U) (h : A.SubsetS B) (x : U) :
    ((A ∪ C) x).SubsetS ((B ∪ C) x) ∨ ((A ∪ C) x).SubsetT ((B ∪ C) x) :=
  pro2_prime_1 C (fun y ↦ (HesitantFuzzyElement.subsetSOT_def _ _).mpr (Or.inl (h y))) x

/-- Part (7) of `\label{pro2}`: if `A ⊂_t B`, then at least one of `(A ∪ C)(x) ⊂_s (B ∪ C)(x)`
and `(A ∪ C)(x) ⊂_t (B ∪ C)(x)` holds. -/
theorem pro2_part7 {A B : HesitantFuzzySet U} (C : HesitantFuzzySet U) (h : A.SubsetT B) (x : U) :
    ((A ∪ C) x).SubsetS ((B ∪ C) x) ∨ ((A ∪ C) x).SubsetT ((B ∪ C) x) :=
  pro2_prime_1 C (fun y ↦ (HesitantFuzzyElement.subsetSOT_def _ _).mpr (Or.inr (h y))) x

/-- Part (8) of `\label{pro2}`: if `A ⊂_n B`, then at least one of `(A ∪ C)(x) ⊂_s (B ∪ C)(x)`
and `(A ∪ C)(x) ⊂_t (B ∪ C)(x)` holds. -/
theorem pro2_part8 {A B : HesitantFuzzySet U} (C : HesitantFuzzySet U) (h : A.SubsetN B) (x : U) :
    ((A ∪ C) x).SubsetS ((B ∪ C) x) ∨ ((A ∪ C) x).SubsetT ((B ∪ C) x) :=
  pro2_prime_2 C h x

/-- Combined statement of `\label{pro2}` (Proposition 2.24 (1)–(8)). -/
theorem pro2 (A B C : HesitantFuzzySet U) (x : U) :
    (A.SubsetP B → (A ∪ C).SubsetP (B ∪ C)) ∧ (A.SubsetA B → (A ∪ C).SubsetA (B ∪ C)) ∧
      (A.SubsetS B → (A ∪ C).SubsetA (B ∪ C)) ∧ (A.SubsetT B → (A ∪ C).SubsetP (B ∪ C)) ∧
      (A.SubsetN B → (A ∪ C).SubsetA (B ∪ C)) ∧
      (A.SubsetS B → ((A ∪ C) x).SubsetS ((B ∪ C) x) ∨ ((A ∪ C) x).SubsetT ((B ∪ C) x)) ∧
      (A.SubsetT B → ((A ∪ C) x).SubsetS ((B ∪ C) x) ∨ ((A ∪ C) x).SubsetT ((B ∪ C) x)) ∧
      (A.SubsetN B → ((A ∪ C) x).SubsetS ((B ∪ C) x) ∨ ((A ∪ C) x).SubsetT ((B ∪ C) x)) :=
  ⟨pro2_part1 C, pro2_part2 C, pro2_part3 C, pro2_part4 C, pro2_part5 C,
    fun h ↦ pro2_part6 C h x, fun h ↦ pro2_part7 C h x, fun h ↦ pro2_part8 C h x⟩

/-! ### Example 2.25 -/

/-- The eight-element universe `U = {x₁, ..., x₈}` of Example 2.25. -/
inductive Exam215U : Type
  | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8
  deriving DecidableEq

/-- Hesitant fuzzy set `A` in Example 2.25. -/
def exam215A : HesitantFuzzySet Exam215U
  | .x1 => HesitantFuzzyElement.ofList [0.2, 0.4] (by decide) (mk_hfe_mem_Icc (by norm_num))
  | .x2 => HesitantFuzzyElement.ofList [0.2, 0.5] (by decide) (mk_hfe_mem_Icc (by norm_num))
  | .x3 => HesitantFuzzyElement.ofList [0.3, 0.5] (by decide) (mk_hfe_mem_Icc (by norm_num))
  | .x4 => HesitantFuzzyElement.ofList [0.5, 0.6] (by decide) (mk_hfe_mem_Icc (by norm_num))
  | .x5 => HesitantFuzzyElement.ofList [0.6, 0.7] (by decide) (mk_hfe_mem_Icc (by norm_num))
  | .x6 | .x7 | .x8 =>
    HesitantFuzzyElement.ofList [0.3, 0.4] (by decide) (mk_hfe_mem_Icc (by norm_num))

/-- Hesitant fuzzy set `B` in Example 2.25. -/
def exam215B : HesitantFuzzySet Exam215U
  | .x1 => HesitantFuzzyElement.ofList [0.1, 0.1, 0.5] (by decide) (mk_hfe_mem_Icc (by norm_num))
  | .x2 => HesitantFuzzyElement.ofList [0.1, 0.8] (by decide) (mk_hfe_mem_Icc (by norm_num))
  | .x3 => HesitantFuzzyElement.ofList [0.4, 0.41] (by decide) (mk_hfe_mem_Icc (by norm_num))
  | .x4 => HesitantFuzzyElement.ofList [0.6, 0.7] (by decide) (mk_hfe_mem_Icc (by norm_num))
  | .x5 => HesitantFuzzyElement.ofList [0.8, 0.9] (by decide) (mk_hfe_mem_Icc (by norm_num))
  | .x6 | .x7 => HesitantFuzzyElement.ofList [0.1, 0.1, 0.3, 0.5] (by decide)
      (mk_hfe_mem_Icc (by norm_num))
  | .x8 => HesitantFuzzyElement.ofList [0.5, 0.8] (by decide) (mk_hfe_mem_Icc (by norm_num))

/-- Hesitant fuzzy set `C` in Example 2.25. -/
def exam215C : HesitantFuzzySet Exam215U
  | .x1 => HesitantFuzzyElement.ofList [0.1, 0.2] (by decide) (mk_hfe_mem_Icc (by norm_num))
  | .x2 => HesitantFuzzyElement.ofList [0.5] (by decide) (mk_hfe_mem_Icc (by norm_num))
  | .x3 => HesitantFuzzyElement.ofList [0.45, 0.45] (by decide) (mk_hfe_mem_Icc (by norm_num))
  | .x4 => HesitantFuzzyElement.ofList [0.7, 0.8] (by decide) (mk_hfe_mem_Icc (by norm_num))
  | .x5 => HesitantFuzzyElement.ofList [0.1, 0.7] (by decide) (mk_hfe_mem_Icc (by norm_num))
  | .x6 => HesitantFuzzyElement.ofList [0.3, 0.4] (by decide) (mk_hfe_mem_Icc (by norm_num))
  | .x7 => HesitantFuzzyElement.ofList [0.1, 0.4] (by decide) (mk_hfe_mem_Icc (by norm_num))
  | .x8 => HesitantFuzzyElement.ofList [0.8, 0.9] (by decide) (mk_hfe_mem_Icc (by norm_num))

private lemma exam215_bounds_x1 :
    (exam215A .x1).lowerBound = 0.2 ∧ (exam215A .x1).upperBound = 0.4 ∧
      (exam215B .x1).lowerBound = 0.1 ∧ (exam215B .x1).upperBound = 0.5 ∧
      (exam215C .x1).lowerBound = 0.1 ∧ (exam215C .x1).upperBound = 0.2 :=
  ⟨lowerBound_ofList_eq (by norm_num), upperBound_ofList_eq (by norm_num),
    lowerBound_ofList_eq (by norm_num), upperBound_ofList_eq (by norm_num),
    lowerBound_ofList_eq (by norm_num), upperBound_ofList_eq (by norm_num)⟩
private lemma exam215_bounds_x2 :
    (exam215A .x2).lowerBound = 0.2 ∧ (exam215A .x2).upperBound = 0.5 ∧
      (exam215B .x2).lowerBound = 0.1 ∧ (exam215B .x2).upperBound = 0.8 ∧
      (exam215C .x2).lowerBound = 0.5 ∧ (exam215C .x2).upperBound = 0.5 :=
  ⟨lowerBound_ofList_eq (by norm_num), upperBound_ofList_eq (by norm_num),
    lowerBound_ofList_eq (by norm_num), upperBound_ofList_eq (by norm_num),
    lowerBound_ofList_eq (by norm_num), upperBound_ofList_eq (by norm_num)⟩
private lemma exam215_bounds_x3 :
    (exam215A .x3).lowerBound = 0.3 ∧ (exam215A .x3).upperBound = 0.5 ∧
      (exam215B .x3).lowerBound = 0.4 ∧ (exam215B .x3).upperBound = 0.41 ∧
      (exam215C .x3).lowerBound = 0.45 ∧ (exam215C .x3).upperBound = 0.45 :=
  ⟨lowerBound_ofList_eq (by norm_num), upperBound_ofList_eq (by norm_num),
    lowerBound_ofList_eq (by norm_num), upperBound_ofList_eq (by norm_num),
    lowerBound_ofList_eq (by norm_num), upperBound_ofList_eq (by norm_num)⟩
private lemma exam215_bounds_x4 :
    (exam215A .x4).lowerBound = 0.5 ∧ (exam215A .x4).upperBound = 0.6 ∧
      (exam215B .x4).lowerBound = 0.6 ∧ (exam215B .x4).upperBound = 0.7 ∧
      (exam215C .x4).lowerBound = 0.7 ∧ (exam215C .x4).upperBound = 0.8 :=
  ⟨lowerBound_ofList_eq (by norm_num), upperBound_ofList_eq (by norm_num),
    lowerBound_ofList_eq (by norm_num), upperBound_ofList_eq (by norm_num),
    lowerBound_ofList_eq (by norm_num), upperBound_ofList_eq (by norm_num)⟩
private lemma exam215_bounds_x5 :
    (exam215A .x5).lowerBound = 0.6 ∧ (exam215A .x5).upperBound = 0.7 ∧
      (exam215B .x5).lowerBound = 0.8 ∧ (exam215B .x5).upperBound = 0.9 ∧
      (exam215C .x5).lowerBound = 0.1 ∧ (exam215C .x5).upperBound = 0.7 :=
  ⟨lowerBound_ofList_eq (by norm_num), upperBound_ofList_eq (by norm_num),
    lowerBound_ofList_eq (by norm_num), upperBound_ofList_eq (by norm_num),
    lowerBound_ofList_eq (by norm_num), upperBound_ofList_eq (by norm_num)⟩
private lemma exam215_bounds_x6 :
    (exam215A .x6).lowerBound = 0.3 ∧ (exam215A .x6).upperBound = 0.4 ∧
      (exam215B .x6).lowerBound = 0.1 ∧ (exam215B .x6).upperBound = 0.5 ∧
      (exam215C .x6).lowerBound = 0.3 ∧ (exam215C .x6).upperBound = 0.4 :=
  ⟨lowerBound_ofList_eq (by norm_num), upperBound_ofList_eq (by norm_num),
    lowerBound_ofList_eq (by norm_num), upperBound_ofList_eq (by norm_num),
    lowerBound_ofList_eq (by norm_num), upperBound_ofList_eq (by norm_num)⟩
private lemma exam215_bounds_x7 :
    (exam215A .x7).lowerBound = 0.3 ∧ (exam215A .x7).upperBound = 0.4 ∧
      (exam215B .x7).lowerBound = 0.1 ∧ (exam215B .x7).upperBound = 0.5 ∧
      (exam215C .x7).lowerBound = 0.1 ∧ (exam215C .x7).upperBound = 0.4 :=
  ⟨lowerBound_ofList_eq (by norm_num), upperBound_ofList_eq (by norm_num),
    lowerBound_ofList_eq (by norm_num), upperBound_ofList_eq (by norm_num),
    lowerBound_ofList_eq (by norm_num), upperBound_ofList_eq (by norm_num)⟩
private lemma exam215_bounds_x8 :
    (exam215A .x8).lowerBound = 0.3 ∧ (exam215A .x8).upperBound = 0.4 ∧
      (exam215B .x8).lowerBound = 0.5 ∧ (exam215B .x8).upperBound = 0.8 ∧
      (exam215C .x8).lowerBound = 0.8 ∧ (exam215C .x8).upperBound = 0.9 :=
  ⟨lowerBound_ofList_eq (by norm_num), upperBound_ofList_eq (by norm_num),
    lowerBound_ofList_eq (by norm_num), upperBound_ofList_eq (by norm_num),
    lowerBound_ofList_eq (by norm_num), upperBound_ofList_eq (by norm_num)⟩

/-- Part (1) of `\label{exam215}` (Example 2.25(1)): `A ⊂_p B` does not imply `A ∩ C ⊂_m B ∩ C`,
`A ∩ C ⊂_t B ∩ C`, `A ∩ C ⊂_a B ∩ C`, `A ∪ C ⊂_m B ∪ C`, `A ∪ C ⊂_a B ∪ C`, or
`A ∪ C ⊂_t B ∪ C`. -/
theorem exam215_1 :
    (exam215A .x1).SubsetP (exam215B .x1) ∧
      ¬ ((exam215A ∩ exam215C) .x1).SubsetM ((exam215B ∩ exam215C) .x1) ∧
      ¬ ((exam215A ∩ exam215C) .x1).SubsetT ((exam215B ∩ exam215C) .x1) ∧
      (exam215A .x2).SubsetP (exam215B .x2) ∧
      ¬ ((exam215A ∩ exam215C) .x2).SubsetA ((exam215B ∩ exam215C) .x2) ∧
      ¬ ((exam215A ∪ exam215C) .x1).SubsetM ((exam215B ∪ exam215C) .x1) ∧
      ¬ ((exam215A ∪ exam215C) .x1).SubsetA ((exam215B ∪ exam215C) .x1) ∧
      ¬ ((exam215A ∪ exam215C) .x1).SubsetT ((exam215B ∪ exam215C) .x1) := by
  have hb1 := exam215_bounds_x1; have hb2 := exam215_bounds_x2
  have hAC1 := inter_elems_of_bounds (S₁ := exam215A .x1) (S₂ := exam215C .x1)
    rfl rfl hb1.2.1 hb1.2.2.2.2.2
  have hBC1 := inter_elems_of_bounds (S₁ := exam215B .x1) (S₂ := exam215C .x1)
    rfl rfl hb1.2.2.2.1 hb1.2.2.2.2.2
  have hAuC1 := union_elems_of_bounds (S₁ := exam215A .x1) (S₂ := exam215C .x1)
    rfl rfl hb1.1 hb1.2.2.2.2.1
  have hBuC1 := union_elems_of_bounds (S₁ := exam215B .x1) (S₂ := exam215C .x1)
    rfl rfl hb1.2.2.1 hb1.2.2.2.2.1
  refine ⟨by rw [HesitantFuzzyElement.subsetP_def, hb1.2.1, hb1.2.2.2.1]; norm_num, ?_, ?_,
    by rw [HesitantFuzzyElement.subsetP_def, hb2.2.1, hb2.2.2.2.1]; norm_num, ?_, ?_, ?_, ?_⟩
  · rw [HesitantFuzzySet.inter_apply, HesitantFuzzySet.inter_apply,
      subsetM_iff_of_elems_eq_ofList hAC1 hBC1]; norm_num
  · exact fun h ↦ not_subsetSOT_of_elems_eq_ofList hAC1 hBC1 1 0.2
      (by norm_num) (by norm_num) (by norm_num)
      ((HesitantFuzzyElement.subsetSOT_def _ _).mpr (Or.inr h))
  · simp only [HesitantFuzzyElement.subsetA_def, HesitantFuzzySet.inter_apply,
      HesitantFuzzyElement.inter_lowerBound, hb2.1, hb2.2.2.1, hb2.2.2.2.2.1]; norm_num
  · rw [HesitantFuzzySet.union_apply, HesitantFuzzySet.union_apply,
      subsetM_iff_of_elems_eq_ofList hAuC1 hBuC1]; norm_num
  · simp only [HesitantFuzzyElement.subsetA_def, HesitantFuzzySet.union_apply,
      HesitantFuzzyElement.union_lowerBound, hb1.1, hb1.2.2.1, hb1.2.2.2.2.1]; norm_num
  · exact fun h ↦ not_subsetSOT_of_elems_eq_ofList hAuC1 hBuC1 2 0.2
      (by norm_num) (by norm_num) (by norm_num)
      ((HesitantFuzzyElement.subsetSOT_def _ _).mpr (Or.inr h))

/-- Part (2) of `\label{exam215}` (Example 2.25(2)): `A ⊂_a B` does not imply `A ∩ C ⊂_m B ∩ C`,
`A ∩ C ⊂_t B ∩ C`, `A ∪ C ⊂_m B ∪ C`, or `A ∪ C ⊂_t B ∪ C`. -/
theorem exam215_2 :
    (exam215A .x5).SubsetA (exam215B .x5) ∧
      ¬ ((exam215A ∩ exam215C) .x5).SubsetM ((exam215B ∩ exam215C) .x5) ∧
      ¬ ((exam215A ∩ exam215C) .x5).SubsetT ((exam215B ∩ exam215C) .x5) ∧
      (exam215A .x8).SubsetA (exam215B .x8) ∧
      ¬ ((exam215A ∪ exam215C) .x8).SubsetM ((exam215B ∪ exam215C) .x8) ∧
      ¬ ((exam215A ∪ exam215C) .x5).SubsetT ((exam215B ∪ exam215C) .x5) := by
  have hb5 := exam215_bounds_x5; have hb8 := exam215_bounds_x8
  have hAC5 := inter_elems_of_bounds (S₁ := exam215A .x5) (S₂ := exam215C .x5)
    rfl rfl hb5.2.1 hb5.2.2.2.2.2
  have hBC5 := inter_elems_of_bounds (S₁ := exam215B .x5) (S₂ := exam215C .x5)
    rfl rfl hb5.2.2.2.1 hb5.2.2.2.2.2
  have hAuC5 := union_elems_of_bounds (S₁ := exam215A .x5) (S₂ := exam215C .x5)
    rfl rfl hb5.1 hb5.2.2.2.2.1
  have hBuC5 := union_elems_of_bounds (S₁ := exam215B .x5) (S₂ := exam215C .x5)
    rfl rfl hb5.2.2.1 hb5.2.2.2.2.1
  have hAuC8 := union_elems_of_bounds (S₁ := exam215A .x8) (S₂ := exam215C .x8)
    rfl rfl hb8.1 hb8.2.2.2.2.1
  have hBuC8 := union_elems_of_bounds (S₁ := exam215B .x8) (S₂ := exam215C .x8)
    rfl rfl hb8.2.2.1 hb8.2.2.2.2.1
  refine ⟨(by
      rw [HesitantFuzzyElement.subsetA_def, hb5.1, hb5.2.1, hb5.2.2.1, hb5.2.2.2.1]
      norm_num),
    ?_, not_subsetT_of_elems_eq_ofList hAC5 hBC5 (by norm_num),
    (by
      rw [HesitantFuzzyElement.subsetA_def, hb8.1, hb8.2.1, hb8.2.2.1, hb8.2.2.2.1]
      norm_num),
    ?_, not_subsetT_of_elems_eq_ofList hAuC5 hBuC5 (by norm_num)⟩
  · rw [HesitantFuzzySet.inter_apply, HesitantFuzzySet.inter_apply,
      subsetM_iff_of_elems_eq_ofList hAC5 hBC5]; norm_num
  · rw [HesitantFuzzySet.union_apply, HesitantFuzzySet.union_apply,
      subsetM_iff_of_elems_eq_ofList hAuC8 hBuC8]; norm_num

/-- Part (3) of `\label{exam215}` (Example 2.25(3)): `A ⊂_m B` does not imply `A ∩ C ⊂_p B ∩ C`,
`A ∩ C ⊂_m B ∩ C`, `A ∪ C ⊂_p B ∪ C`, or `A ∪ C ⊂_m B ∪ C`. -/
theorem exam215_3 :
    (exam215A .x3).SubsetM (exam215B .x3) ∧
      ¬ ((exam215A ∩ exam215C) .x3).SubsetP ((exam215B ∩ exam215C) .x3) ∧
      (exam215A .x2).SubsetM (exam215B .x2) ∧
      ¬ ((exam215A ∩ exam215C) .x2).SubsetM ((exam215B ∩ exam215C) .x2) ∧
      ¬ ((exam215A ∪ exam215C) .x3).SubsetP ((exam215B ∪ exam215C) .x3) ∧
      (exam215A .x4).SubsetM (exam215B .x4) ∧
      ¬ ((exam215A ∪ exam215C) .x4).SubsetM ((exam215B ∪ exam215C) .x4) := by
  have hb2 := exam215_bounds_x2; have hb3 := exam215_bounds_x3; have hb4 := exam215_bounds_x4
  have hAC2 := inter_elems_of_bounds (S₁ := exam215A .x2) (S₂ := exam215C .x2)
    rfl rfl hb2.2.1 hb2.2.2.2.2.2
  have hBC2 := inter_elems_of_bounds (S₁ := exam215B .x2) (S₂ := exam215C .x2)
    rfl rfl hb2.2.2.2.1 hb2.2.2.2.2.2
  have hAuC4 := union_elems_of_bounds (S₁ := exam215A .x4) (S₂ := exam215C .x4)
    rfl rfl hb4.1 hb4.2.2.2.2.1
  have hBuC4 := union_elems_of_bounds (S₁ := exam215B .x4) (S₂ := exam215C .x4)
    rfl rfl hb4.2.2.1 hb4.2.2.2.2.1
  refine ⟨by rw [subsetM_iff_of_elems_eq_ofList rfl rfl]; norm_num, ?_,
    by rw [subsetM_iff_of_elems_eq_ofList rfl rfl]; norm_num, ?_, ?_,
    by rw [subsetM_iff_of_elems_eq_ofList rfl rfl]; norm_num, ?_⟩
  · simp only [HesitantFuzzyElement.subsetP_def, HesitantFuzzySet.inter_apply,
      HesitantFuzzyElement.inter_upperBound, hb3.2.1, hb3.2.2.2.1, hb3.2.2.2.2.2]; norm_num
  · rw [HesitantFuzzySet.inter_apply, HesitantFuzzySet.inter_apply,
      subsetM_iff_of_elems_eq_ofList hAC2 hBC2]; norm_num
  · simp only [HesitantFuzzyElement.subsetP_def, HesitantFuzzySet.union_apply,
      HesitantFuzzyElement.union_upperBound, hb3.2.1, hb3.2.2.2.1, hb3.2.2.2.2.2]; norm_num
  · rw [HesitantFuzzySet.union_apply, HesitantFuzzySet.union_apply,
      subsetM_iff_of_elems_eq_ofList hAuC4 hBuC4]; norm_num

/-- Part (4) of `\label{exam215}` (Example 2.25(4)): `A ⊂_s B` does not imply `A ∩ C ⊂_m B ∩ C`,
`A ∩ C ⊂_t B ∩ C`, `A ∪ C ⊂_m B ∪ C`, or `A ∪ C ⊂_t B ∪ C`. -/
theorem exam215_4 :
    (exam215A .x5).SubsetS (exam215B .x5) ∧
      ¬ ((exam215A ∩ exam215C) .x5).SubsetM ((exam215B ∩ exam215C) .x5) ∧
      ¬ ((exam215A ∩ exam215C) .x5).SubsetT ((exam215B ∩ exam215C) .x5) ∧
      (exam215A .x4).SubsetS (exam215B .x4) ∧
      ¬ ((exam215A ∪ exam215C) .x4).SubsetM ((exam215B ∪ exam215C) .x4) ∧
      ¬ ((exam215A ∪ exam215C) .x5).SubsetT ((exam215B ∪ exam215C) .x5) := by
  have hb4 := exam215_bounds_x4; have hb5 := exam215_bounds_x5
  have hs5 : (exam215A .x5).SubsetS (exam215B .x5) :=
    (HesitantFuzzyElement.subsetSOT_of_subsetN
      (by rw [HesitantFuzzyElement.subsetN_def, hb5.2.1, hb5.2.2.1]; norm_num)).elim id
      (fun ht ↦ (not_subsetT_of_elems_eq_ofList rfl rfl (by norm_num) ht).elim)
  have hs4 : (exam215A .x4).SubsetS (exam215B .x4) :=
    (HesitantFuzzyElement.subsetSOT_of_subsetN
      (by rw [HesitantFuzzyElement.subsetN_def, hb4.2.1, hb4.2.2.1])).elim id
      (fun ht ↦ (not_subsetT_of_elems_eq_ofList rfl rfl (by norm_num) ht).elim)
  exact ⟨hs5, exam215_2.2.1, exam215_2.2.2.1, hs4, exam215_3.2.2.2.2.2.2, exam215_2.2.2.2.2.2⟩

/-- Part (5) of `\label{exam215}` (Example 2.25(5)): `A ⊂_t B` does not imply `A ∩ C ⊂_m B ∩ C`,
`A ∩ C ⊂_a B ∩ C`, `A ∩ C ⊂_t B ∩ C`, `A ∪ C ⊂_m B ∪ C`, `A ∪ C ⊂_a B ∪ C`, or
`A ∪ C ⊂_t B ∪ C`. -/
theorem exam215_5 :
    (exam215A .x6).SubsetT (exam215B .x6) ∧
      ¬ ((exam215A ∩ exam215C) .x6).SubsetM ((exam215B ∩ exam215C) .x6) ∧
      ¬ ((exam215A ∩ exam215C) .x6).SubsetA ((exam215B ∩ exam215C) .x6) ∧
      ¬ ((exam215A ∩ exam215C) .x6).SubsetT ((exam215B ∩ exam215C) .x6) ∧
      (exam215A .x7).SubsetT (exam215B .x7) ∧
      ¬ ((exam215A ∪ exam215C) .x7).SubsetM ((exam215B ∪ exam215C) .x7) ∧
      ¬ ((exam215A ∪ exam215C) .x7).SubsetA ((exam215B ∪ exam215C) .x7) ∧
      ¬ ((exam215A ∪ exam215C) .x6).SubsetT ((exam215B ∪ exam215C) .x6) := by
  have hb6 := exam215_bounds_x6; have hb7 := exam215_bounds_x7
  have ht6 : (exam215A .x6).SubsetT (exam215B .x6) := by
    refine subsetT_of_card_eq_two (by simp [HesitantFuzzyElement.card_def, exam215A])
      (by simp [HesitantFuzzyElement.card_def, exam215A, exam215B])
      (by rw [hb6.2.1, hb6.2.2.2.1]; norm_num) ?_
    rw [hb6.1]
    have hf : ((exam215B .x6).elems.filter ((0.3 : ℝ) ≤ ·)).card =
        ([0.1, 0.1, 0.3, 0.5].filter (fun h : ℝ ↦ decide (0.3 ≤ h))).length := by
      have hcoe :=
        congrArg Multiset.card (Multiset.filter_coe ((0.3 : ℝ) ≤ ·) [0.1, 0.1, 0.3, 0.5])
      rwa [Multiset.coe_card] at hcoe
    rw [hf]; norm_num
  have hAC6 := inter_elems_of_bounds (S₁ := exam215A .x6) (S₂ := exam215C .x6)
    rfl rfl hb6.2.1 hb6.2.2.2.2.2
  have hBC6 := inter_elems_of_bounds (S₁ := exam215B .x6) (S₂ := exam215C .x6)
    rfl rfl hb6.2.2.2.1 hb6.2.2.2.2.2
  have hAuC6 := union_elems_of_bounds (S₁ := exam215A .x6) (S₂ := exam215C .x6)
    rfl rfl hb6.1 hb6.2.2.2.2.1
  have hBuC6 := union_elems_of_bounds (S₁ := exam215B .x6) (S₂ := exam215C .x6)
    rfl rfl hb6.2.2.1 hb6.2.2.2.2.1
  have hAuC7 := union_elems_of_bounds (S₁ := exam215A .x7) (S₂ := exam215C .x7)
    rfl rfl hb7.1 hb7.2.2.2.2.1
  have hBuC7 := union_elems_of_bounds (S₁ := exam215B .x7) (S₂ := exam215C .x7)
    rfl rfl hb7.2.2.1 hb7.2.2.2.2.1
  refine ⟨ht6, ?_, ?_, ?_, ht6, ?_, ?_,
    not_subsetT_of_elems_eq_ofList hAuC6 hBuC6 (by norm_num)⟩
  · rw [HesitantFuzzySet.inter_apply, HesitantFuzzySet.inter_apply,
      subsetM_iff_of_elems_eq_ofList hAC6 hBC6]; norm_num
  · simp only [HesitantFuzzyElement.subsetA_def, HesitantFuzzySet.inter_apply,
      HesitantFuzzyElement.inter_lowerBound, hb6.1, hb6.2.2.1, hb6.2.2.2.2.1]; norm_num
  · exact fun h ↦ not_subsetSOT_of_elems_eq_ofList hAC6 hBC6 1 0.4
      (by norm_num) (by norm_num) (by norm_num)
      ((HesitantFuzzyElement.subsetSOT_def _ _).mpr (Or.inr h))
  · rw [HesitantFuzzySet.union_apply, HesitantFuzzySet.union_apply,
      subsetM_iff_of_elems_eq_ofList hAuC7 hBuC7]; norm_num
  · simp only [HesitantFuzzyElement.subsetA_def, HesitantFuzzySet.union_apply,
      HesitantFuzzyElement.union_lowerBound, hb7.1, hb7.2.2.1, hb7.2.2.2.2.1]; norm_num

/-- Part (6) of `\label{exam215}` (Example 2.25(6)): `A ⊂_n B` does not imply `A ∩ C ⊂_m B ∩ C`,
`A ∩ C ⊂_t B ∩ C`, `A ∪ C ⊂_m B ∪ C`, or `A ∪ C ⊂_t B ∪ C`. -/
theorem exam215_6 :
    (exam215A .x5).SubsetN (exam215B .x5) ∧
      ¬ ((exam215A ∩ exam215C) .x5).SubsetM ((exam215B ∩ exam215C) .x5) ∧
      ¬ ((exam215A ∩ exam215C) .x5).SubsetT ((exam215B ∩ exam215C) .x5) ∧
      (exam215A .x8).SubsetN (exam215B .x8) ∧
      ¬ ((exam215A ∪ exam215C) .x8).SubsetM ((exam215B ∪ exam215C) .x8) ∧
      ¬ ((exam215A ∪ exam215C) .x5).SubsetT ((exam215B ∪ exam215C) .x5) := by
  have hb5 := exam215_bounds_x5; have hb8 := exam215_bounds_x8
  refine ⟨by rw [HesitantFuzzyElement.subsetN_def, hb5.2.1, hb5.2.2.1]; norm_num,
    exam215_2.2.1, exam215_2.2.2.1,
    by rw [HesitantFuzzyElement.subsetN_def, hb8.2.1, hb8.2.2.1]; norm_num,
    exam215_2.2.2.2.2.1, exam215_2.2.2.2.2.2⟩

/-- Combined statement of `\label{exam215}` (Example 2.25 (1)–(6)), preserving all claims from
`exam215_1`–`exam215_6`. -/
theorem exam215 :
    ((exam215A .x1).SubsetP (exam215B .x1) ∧
        ¬ ((exam215A ∩ exam215C) .x1).SubsetM ((exam215B ∩ exam215C) .x1) ∧
        ¬ ((exam215A ∩ exam215C) .x1).SubsetT ((exam215B ∩ exam215C) .x1) ∧
        (exam215A .x2).SubsetP (exam215B .x2) ∧
        ¬ ((exam215A ∩ exam215C) .x2).SubsetA ((exam215B ∩ exam215C) .x2) ∧
        ¬ ((exam215A ∪ exam215C) .x1).SubsetM ((exam215B ∪ exam215C) .x1) ∧
        ¬ ((exam215A ∪ exam215C) .x1).SubsetA ((exam215B ∪ exam215C) .x1) ∧
        ¬ ((exam215A ∪ exam215C) .x1).SubsetT ((exam215B ∪ exam215C) .x1)) ∧
      ((exam215A .x5).SubsetA (exam215B .x5) ∧
        ¬ ((exam215A ∩ exam215C) .x5).SubsetM ((exam215B ∩ exam215C) .x5) ∧
        ¬ ((exam215A ∩ exam215C) .x5).SubsetT ((exam215B ∩ exam215C) .x5) ∧
        (exam215A .x8).SubsetA (exam215B .x8) ∧
        ¬ ((exam215A ∪ exam215C) .x8).SubsetM ((exam215B ∪ exam215C) .x8) ∧
        ¬ ((exam215A ∪ exam215C) .x5).SubsetT ((exam215B ∪ exam215C) .x5)) ∧
      ((exam215A .x3).SubsetM (exam215B .x3) ∧
        ¬ ((exam215A ∩ exam215C) .x3).SubsetP ((exam215B ∩ exam215C) .x3) ∧
        (exam215A .x2).SubsetM (exam215B .x2) ∧
        ¬ ((exam215A ∩ exam215C) .x2).SubsetM ((exam215B ∩ exam215C) .x2) ∧
        ¬ ((exam215A ∪ exam215C) .x3).SubsetP ((exam215B ∪ exam215C) .x3) ∧
        (exam215A .x4).SubsetM (exam215B .x4) ∧
        ¬ ((exam215A ∪ exam215C) .x4).SubsetM ((exam215B ∪ exam215C) .x4)) ∧
      ((exam215A .x5).SubsetS (exam215B .x5) ∧
        ¬ ((exam215A ∩ exam215C) .x5).SubsetM ((exam215B ∩ exam215C) .x5) ∧
        ¬ ((exam215A ∩ exam215C) .x5).SubsetT ((exam215B ∩ exam215C) .x5) ∧
        (exam215A .x4).SubsetS (exam215B .x4) ∧
        ¬ ((exam215A ∪ exam215C) .x4).SubsetM ((exam215B ∪ exam215C) .x4) ∧
        ¬ ((exam215A ∪ exam215C) .x5).SubsetT ((exam215B ∪ exam215C) .x5)) ∧
      ((exam215A .x6).SubsetT (exam215B .x6) ∧
        ¬ ((exam215A ∩ exam215C) .x6).SubsetM ((exam215B ∩ exam215C) .x6) ∧
        ¬ ((exam215A ∩ exam215C) .x6).SubsetA ((exam215B ∩ exam215C) .x6) ∧
        ¬ ((exam215A ∩ exam215C) .x6).SubsetT ((exam215B ∩ exam215C) .x6) ∧
        (exam215A .x7).SubsetT (exam215B .x7) ∧
        ¬ ((exam215A ∪ exam215C) .x7).SubsetM ((exam215B ∪ exam215C) .x7) ∧
        ¬ ((exam215A ∪ exam215C) .x7).SubsetA ((exam215B ∪ exam215C) .x7) ∧
        ¬ ((exam215A ∪ exam215C) .x6).SubsetT ((exam215B ∪ exam215C) .x6)) ∧
      ((exam215A .x5).SubsetN (exam215B .x5) ∧
        ¬ ((exam215A ∩ exam215C) .x5).SubsetM ((exam215B ∩ exam215C) .x5) ∧
        ¬ ((exam215A ∩ exam215C) .x5).SubsetT ((exam215B ∩ exam215C) .x5) ∧
        (exam215A .x8).SubsetN (exam215B .x8) ∧
        ¬ ((exam215A ∪ exam215C) .x8).SubsetM ((exam215B ∪ exam215C) .x8) ∧
        ¬ ((exam215A ∪ exam215C) .x5).SubsetT ((exam215B ∪ exam215C) .x5)) :=
  ⟨exam215_1, exam215_2, exam215_3, exam215_4, exam215_5, exam215_6⟩

/-! ### Proposition 2.26 and Converse Counterexample -/

/-- Part (1) of `\label{pro2.17}`: `A ⊂_p B` and `A ⊂_p C` if and only if `A ⊂_p B ∩ C`. -/
theorem pro2_17_1 (A B C : HesitantFuzzySet U) :
    (A.SubsetP B ∧ A.SubsetP C) ↔ A.SubsetP (B ∩ C) := by
  simp [hfs_subsetP_iff, HesitantFuzzyElement.subsetP_def, forall_and]

/-- Part (2) of `\label{pro2.17}`: `A ⊂_a B` and `A ⊂_a C` if and only if `A ⊂_a B ∩ C`. -/
theorem pro2_17_2 (A B C : HesitantFuzzySet U) :
    (A.SubsetA B ∧ A.SubsetA C) ↔ A.SubsetA (B ∩ C) := by
  simp only [hfs_subsetA_iff, HesitantFuzzyElement.subsetA_def, HesitantFuzzySet.inter_apply,
    HesitantFuzzyElement.inter_upperBound, HesitantFuzzyElement.inter_lowerBound, le_min_iff]
  exact ⟨fun ⟨hB, hC⟩ x ↦ ⟨⟨(hB x).1, (hC x).1⟩, ⟨(hB x).2, (hC x).2⟩⟩,
    fun h ↦ ⟨fun x ↦ ⟨(h x).1.1, (h x).2.1⟩, fun x ↦ ⟨(h x).1.2, (h x).2.2⟩⟩⟩

namespace HesitantFuzzyElement

private lemma subsetT_of_subsetT_of_elems_le {S₁ S₂ S₃ : HesitantFuzzyElement}
    (h₁₂ : S₁.SubsetT S₂) (h₂₃ : S₂.elems ≤ S₃.elems) : S₁.SubsetT S₃ := by
  rcases (subsetT_iff S₁ S₂).mp h₁₂ with ⟨hcard, hle⟩
  rw [subsetT_iff]
  refine ⟨lt_of_lt_of_le hcard (Multiset.card_le_card h₂₃), fun i hi ↦ ?_⟩
  exact le_trans (hle i hi) (multiset_sort_le_sort_of_le h₂₃ i (lt_trans hi hcard))

end HesitantFuzzyElement

/-- Part (3) of `\label{pro2.17}`: if `A ⊂_t B` and `A ⊂_t C`, then `A ⊂_t B ∩ C`. -/
theorem pro2_17_3 (A B C : HesitantFuzzySet U) :
    A.SubsetT B ∧ A.SubsetT C → A.SubsetT (B ∩ C) := by
  rintro ⟨hB, hC⟩ x
  rcases le_total (B x).upperBound (C x).upperBound with hBC | hCB
  · exact HesitantFuzzyElement.subsetT_of_subsetT_of_elems_le (hB x)
      (HesitantFuzzyElement.elems_le_inter_elems_of_subsetP hBC)
  · rw [HesitantFuzzySet.inter_comm]
    exact HesitantFuzzyElement.subsetT_of_subsetT_of_elems_le (hC x)
      (HesitantFuzzyElement.elems_le_inter_elems_of_subsetP hCB)

/-- Part (4) of `\label{pro2.17}`: `A ⊂_n B` and `A ⊂_n C` if and only if `A ⊂_n B ∩ C`. -/
theorem pro2_17_4 (A B C : HesitantFuzzySet U) :
    (A.SubsetN B ∧ A.SubsetN C) ↔ A.SubsetN (B ∩ C) := by
  simp [hfs_subsetN_iff, HesitantFuzzyElement.subsetN_def, forall_and]

/-- Combined statement of `\label{pro2.17}` (Proposition 2.26 (1)–(4)). -/
theorem pro2_17 (A B C : HesitantFuzzySet U) :
    ((A.SubsetP B ∧ A.SubsetP C) ↔ A.SubsetP (B ∩ C)) ∧
      ((A.SubsetA B ∧ A.SubsetA C) ↔ A.SubsetA (B ∩ C)) ∧
      (A.SubsetT B ∧ A.SubsetT C → A.SubsetT (B ∩ C)) ∧
      ((A.SubsetN B ∧ A.SubsetN C) ↔ A.SubsetN (B ∩ C)) :=
  ⟨pro2_17_1 A B C, pro2_17_2 A B C, pro2_17_3 A B C, pro2_17_4 A B C⟩

/-- Hesitant fuzzy set `A` on `Unit` in the counterexample following `\label{pro2.17}`:
`A(x) = {0.3, 0.5, 0.7}`. -/
def pro217CounterexampleA : HesitantFuzzySet Unit :=
  fun _ ↦ HesitantFuzzyElement.ofList [0.3, 0.5, 0.7] (by decide) (mk_hfe_mem_Icc (by norm_num))

/-- Hesitant fuzzy set `B` on `Unit` in the counterexample following `\label{pro2.17}`:
`B(x) = {0.8, 0.9}`. -/
def pro217CounterexampleB : HesitantFuzzySet Unit :=
  fun _ ↦ HesitantFuzzyElement.ofList [0.8, 0.9] (by decide) (mk_hfe_mem_Icc (by norm_num))

/-- Hesitant fuzzy set `C` on `Unit` in the counterexample following `\label{pro2.17}`:
`C(x) = {0.6, 0.8, 0.9}`. -/
def pro217CounterexampleC : HesitantFuzzySet Unit :=
  fun _ ↦ HesitantFuzzyElement.ofList [0.6, 0.8, 0.9] (by decide) (mk_hfe_mem_Icc (by norm_num))

/-- Counterexample following Proposition 2.26: for
`A(x) = {0.3, 0.5, 0.7}`, `B(x) = {0.8, 0.9}`, and `C(x) = {0.6, 0.8, 0.9}`,
`A(x) ⊂_t (B ∩ C)(x)` holds, whereas `A(x) ⊄_t B(x)`. -/
theorem pro2_17_3_converse_counterexample :
    (pro217CounterexampleA ()).SubsetT
        ((pro217CounterexampleB ∩ pro217CounterexampleC) ()) ∧
      ¬ (pro217CounterexampleA ()).SubsetT (pro217CounterexampleB ()) := by
  have huA : (pro217CounterexampleA ()).upperBound = 0.7 := upperBound_ofList_eq (by norm_num)
  have huB : (pro217CounterexampleB ()).upperBound = 0.9 := upperBound_ofList_eq (by norm_num)
  have huC : (pro217CounterexampleC ()).upperBound = 0.9 := upperBound_ofList_eq (by norm_num)
  have hBC := inter_elems_of_bounds (S₁ := pro217CounterexampleB ())
    (S₂ := pro217CounterexampleC ()) rfl rfl huB huC
  exact ⟨subsetT_of_elems_eq_ofList_of_upperBound_le_filter rfl hBC huA
      (by norm_num) (by norm_num),
    not_subsetT_of_elems_eq_ofList rfl rfl (by norm_num)⟩

end Papers.arxiv_2311_04256
