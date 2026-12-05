module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wolfdieter Lang, "Cantor's List of Real
   Algebraic Numbers of Heights 1 to 7", arXiv:2307.10645 (v1), https://arxiv.org/abs/2307.10645.
   Original paper copyright (c) 2023 Wolfdieter Lang, licensed under Creative Commons Attribution
   4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2307_10645.Compositions
public import Papers.arxiv_2307_10645.HeightSevenTable
public import Papers.arxiv_2307_10645.LowHeightTables

/-!
# Unified 291-Entry Cantor List for Heights `1` to `7` (`ω(1)` to `ω(291)`) and Table 9

Combines the low-height (`n = 1..6`, `ω(1)..ω(119)`) and height-`7` (`ω(120)..ω(291)`) certified
batches into the single 291-entry enumeration `cantorOmegaList` and 1-based address map
`cantorOmega` of Wolfdieter Lang, *Cantor's List of Real Algebraic Numbers of Heights 1 to 7*
(`arXiv:2307.10645v1`, `https://arxiv.org/abs/2307.10645`,
`CantorAlgNr.tex`).

## Main declarations

* `Papers.arxiv_2307_10645.cantorOmegaList`, `Papers.arxiv_2307_10645.length_cantorOmegaList`,
  `Papers.arxiv_2307_10645.cantorOmega`, `Papers.arxiv_2307_10645.cantorTable1` ..
  `cantorTable7`: unified 291-entry sequence, 1-based indexing `c ↦ ω(c)`, and exact alignment
  with Tables 1--7 (`[43, 40, 42, 42, 44, 46, 34]`).
* `Papers.arxiv_2307_10645.iUnion_cantorRealSet_one_to_seven`,
  `Papers.arxiv_2307_10645.nodup_cantorOmegaList`,
  `Papers.arxiv_2307_10645.cantorOmega_injOn`,
  `Papers.arxiv_2307_10645.existsUnique_address_of_cantorHeight_le_seven`: global partition,
  duplicate-freeness, injectivity on `Set.Icc 1 291`, and unique address theorem for all real
  algebraic numbers of height `1 ≤ n ≤ 7`.
* `Papers.arxiv_2307_10645.table9_phiTotal_list`,
  `Papers.arxiv_2307_10645.table9_phiCount_rows`:
  complete Table 9 counts `Φ(n, k)` and `Φ(n) = [1, 2, 4, 12, 28, 72, 172]` (OEIS A362366).
* `Papers.arxiv_2307_10645.activeBatches_remarkG`,
  `Papers.arxiv_2307_10645.activeBatches_remarkH`,
  `Papers.arxiv_2307_10645.activeBatches_remarkI`,
  `Papers.arxiv_2307_10645.remarkJ_reflection_pairs`,
  `Papers.arxiv_2307_10645.remarkJ_firstRoot_order`: batch-wide verification of Section 1,
  Remarks (g), (h), (i), and (j) across all `17` active degree batches (`291` roots).

## Source correspondence

From `CantorAlgNr.tex` (`arXiv:2307.10645v1`):

* Section 1, Remarks (g)--(j) (lines 177--192) across all active batches:
  `activeBatches_remarkG`, `activeBatches_remarkH`, `activeBatches_remarkI`,
  `remarkJ_reflection_pairs`, `remarkJ_firstRoot_order`.
* Section 2, unified enumeration `ω(1)..ω(291)` and Tables 1--7 ranges (lines 196--206, 260--689):
  `cantorOmegaList`, `cantorOmega`, `cantorTable1` .. `cantorTable7`,
  `existsUnique_address_of_cantorHeight_le_seven`. Note that Section 2 (line 206) prints
  `\omega(0) = 0` where `\omega(1) = 0` (Table 1, line 266) is meant; `cantorOmega` uses 1-based
  indices `1 ≤ c ≤ 291` and returns the totalized default `0` outside `Set.Icc 1 291`.
* Section 2, Table 9 and OEIS A362366 (lines 234, 700--716):
  `table9_phiTotal_list`, `table9_phiCount_rows`, `sum_table9_phiTotal`.
-/

public section

namespace Papers.arxiv_2307_10645

open Polynomial

section UnifiedList

/-- Ordered concatenation of all `17` active `(n, k, batch)` degree batches for Cantor heights
`1 ≤ n ≤ 7`. -/
@[expose] def cantorActiveBatches : List (ℕ × ℕ × List (List ℤ × List (ℤ × ℤ × ℕ))) :=
  [(1, 1, batch11), (2, 1, batch21), (3, 1, batch31), (4, 1, batch41), (4, 2, batch42),
   (5, 1, batch51), (5, 2, batch52), (5, 3, batch53), (6, 1, batch61), (6, 2, batch62),
   (6, 3, batch63), (6, 4, batch64), (7, 1, batch71), (7, 2, batch72), (7, 3, batch73),
   (7, 4, batch74), (7, 5, batch75)]

/-- Unfolding lemma for `cantorActiveBatches`. -/
theorem cantorActiveBatches_def :
    cantorActiveBatches =
      [(1, 1, batch11), (2, 1, batch21), (3, 1, batch31), (4, 1, batch41), (4, 2, batch42),
       (5, 1, batch51), (5, 2, batch52), (5, 3, batch53), (6, 1, batch61), (6, 2, batch62),
       (6, 3, batch63), (6, 4, batch64), (7, 1, batch71), (7, 2, batch72), (7, 3, batch73),
       (7, 4, batch74), (7, 5, batch75)] := rfl

/-- Ordered list of all `291` real algebraic numbers `ω(1)..ω(291)` of Cantor heights
`1 ≤ n ≤ 7`. -/
@[expose] noncomputable def cantorOmegaList : List ℝ :=
  cantorListHeight1To6 ++ batchRoots batch71 ++ batchRoots batch72 ++
    batchRoots batch73 ++ batchRoots batch74 ++ batchRoots batch75

/-- Unfolding lemma for `cantorOmegaList`. -/
theorem cantorOmegaList_def :
    cantorOmegaList =
      cantorListHeight1To6 ++ batchRoots batch71 ++ batchRoots batch72 ++
        batchRoots batch73 ++ batchRoots batch74 ++ batchRoots batch75 := rfl

/-- Expresses `cantorOmegaList` as the `flatMap` of `batchRoots` over `cantorActiveBatches`. -/
theorem cantorOmegaList_eq_flatMap_activeBatches :
    cantorOmegaList = cantorActiveBatches.flatMap fun b ↦ batchRoots b.2.2 := by
  simp only [cantorOmegaList_def, cantorListHeight1To6_def, cantorActiveBatches_def,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

/-- Unified entry list of all `291` polynomial/bracket records corresponding 1-to-1 with
`cantorOmegaList`. -/
@[expose] def cantorEntriesHeight1To7 : List (List ℤ × ℤ × ℤ × ℕ) :=
  cantorActiveBatches.flatMap fun b ↦ batchEntries b.2.2

/-- Unfolding lemma for `cantorEntriesHeight1To7`. -/
theorem cantorEntriesHeight1To7_def :
    cantorEntriesHeight1To7 = cantorActiveBatches.flatMap fun b ↦ batchEntries b.2.2 := rfl

/-- Total length of `cantorOmegaList` is `291`. -/
theorem length_cantorOmegaList : cantorOmegaList.length = 291 := by
  rw [cantorOmegaList_def]
  simp only [List.length_append, length_cantorListHeight1To6, ← length_batchEntries]
  decide

/-- Total length of `cantorEntriesHeight1To7` is `291`. -/
theorem length_cantorEntriesHeight1To7 : cantorEntriesHeight1To7.length = 291 := by
  rw [cantorEntriesHeight1To7_def, List.length_flatMap]
  simp only [batchEntries_def, List.length_flatMap]
  decide

private lemma forall₂_append_list {α β : Type*} {R : α → β → Prop} {l₁ l₂ : List α}
    {r₁ r₂ : List β} (h₁ : List.Forall₂ R l₁ r₁) (h₂ : List.Forall₂ R l₂ r₂) :
    List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons h _ ih => exact List.Forall₂.cons h ih

private lemma forall₂_entry_relax {n k : ℕ} (hn : n ≤ 7) (batch : List (List ℤ × List (ℤ × ℤ × ℕ)))
    (hk5 : k ≤ 5) (hbatch : checkDegreeBatchBool n k batch = true) :
    List.Forall₂
      (fun x (e : List ℤ × ℤ × ℤ × ℕ) ↦
        IsAlgebraic ℚ x ∧ cantorHeight x ≤ 7 ∧ TauCeti.primitiveMinpoly x = intListToPoly e.1 ∧
          aeval x (intListToPoly e.1) = 0 ∧
          x ∈ Set.Ioo ((e.2.1 : ℝ) / e.2.2.2) ((e.2.2.1 : ℝ) / e.2.2.2))
      (batchRoots batch) (batchEntries batch) := by
  refine (forall₂_batchRoots_batchEntries hk5 hbatch).imp fun {x e} ⟨hdeg, hmin, haev, hioo⟩ ↦ ?_
  obtain ⟨hx, hht, _⟩ := mem_cantorRealDegreeSet.mp hdeg
  exact ⟨hx, hht ▸ hn, hmin, haev, hioo⟩

/-- Simultaneous certification for all `291` entries of `cantorOmegaList` against
`cantorEntriesHeight1To7`. -/
theorem forall₂_cantorOmegaList_entries :
    List.Forall₂
      (fun x (e : List ℤ × ℤ × ℤ × ℕ) ↦
        IsAlgebraic ℚ x ∧ cantorHeight x ≤ 7 ∧ TauCeti.primitiveMinpoly x = intListToPoly e.1 ∧
          aeval x (intListToPoly e.1) = 0 ∧
          x ∈ Set.Ioo ((e.2.1 : ℝ) / e.2.2.2) ((e.2.2.1 : ℝ) / e.2.2.2))
      cantorOmegaList cantorEntriesHeight1To7 := by
  rw [cantorOmegaList_eq_flatMap_activeBatches, cantorEntriesHeight1To7_def]
  simp only [cantorActiveBatches_def, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine forall₂_append_list
    (forall₂_entry_relax (by decide) batch11 (by decide) checkDegreeBatchBool_batch11) <|
    forall₂_append_list
      (forall₂_entry_relax (by decide) batch21 (by decide) checkDegreeBatchBool_batch21) <|
    forall₂_append_list
      (forall₂_entry_relax (by decide) batch31 (by decide) checkDegreeBatchBool_batch31) <|
    forall₂_append_list
      (forall₂_entry_relax (by decide) batch41 (by decide) checkDegreeBatchBool_batch41) <|
    forall₂_append_list
      (forall₂_entry_relax (by decide) batch42 (by decide) checkDegreeBatchBool_batch42) <|
    forall₂_append_list
      (forall₂_entry_relax (by decide) batch51 (by decide) checkDegreeBatchBool_batch51) <|
    forall₂_append_list
      (forall₂_entry_relax (by decide) batch52 (by decide) checkDegreeBatchBool_batch52) <|
    forall₂_append_list
      (forall₂_entry_relax (by decide) batch53 (by decide) checkDegreeBatchBool_batch53) <|
    forall₂_append_list
      (forall₂_entry_relax (by decide) batch61 (by decide) checkDegreeBatchBool_batch61) <|
    forall₂_append_list
      (forall₂_entry_relax (by decide) batch62 (by decide) checkDegreeBatchBool_batch62) <|
    forall₂_append_list
      (forall₂_entry_relax (by decide) batch63 (by decide) checkDegreeBatchBool_batch63) <|
    forall₂_append_list
      (forall₂_entry_relax (by decide) batch64 (by decide) checkDegreeBatchBool_batch64) <|
    forall₂_append_list
      (forall₂_entry_relax (by decide) batch71 (by decide) checkDegreeBatchBool_batch71) <|
    forall₂_append_list
      (forall₂_entry_relax (by decide) batch72 (by decide) checkDegreeBatchBool_batch72) <|
    forall₂_append_list
      (forall₂_entry_relax (by decide) batch73 (by decide) checkDegreeBatchBool_batch73) <|
    forall₂_append_list
      (forall₂_entry_relax (by decide) batch74 (by decide) checkDegreeBatchBool_batch74)
      (forall₂_entry_relax (by decide) batch75 (by decide) checkDegreeBatchBool_batch75)

/-- 1-based address map `c ↦ ω(c)` on `1 ≤ c ≤ 291` (totalized to `0` outside `Set.Icc 1 291`). -/
@[expose] noncomputable def cantorOmega (c : ℕ) : ℝ :=
  if h : 1 ≤ c ∧ c ≤ cantorOmegaList.length then cantorOmegaList[c - 1] else 0

/-- Evaluates `cantorOmega c` as `cantorOmegaList[c - 1]` for `1 ≤ c ≤ 291`. -/
theorem cantorOmega_eq_getElem {c : ℕ} (hc1 : 1 ≤ c) (hc2 : c ≤ 291) :
    cantorOmega c = cantorOmegaList[c - 1]'(by rw [length_cantorOmegaList]; omega) := by
  rw [cantorOmega, dite_eq_left ⟨hc1, by rw [length_cantorOmegaList]; exact hc2⟩]

/-- Guard lemma: `cantorOmega c = 0` outside `1 ≤ c ≤ 291`. -/
theorem cantorOmega_of_not_mem {c : ℕ} (hc : ¬ (1 ≤ c ∧ c ≤ 291)) : cantorOmega c = 0 := by
  rw [cantorOmega, dite_eq_right (by rw [length_cantorOmegaList]; exact hc)]

/-- Table 1 slice `ω(1)..ω(43)` (`43` entries). -/
@[expose] noncomputable def cantorTable1 : List ℝ := cantorOmegaList.take 43
/-- Table 2 slice `ω(44)..ω(83)` (`40` entries). -/
@[expose] noncomputable def cantorTable2 : List ℝ := (cantorOmegaList.drop 43).take 40
/-- Table 3 slice `ω(84)..ω(125)` (`42` entries). -/
@[expose] noncomputable def cantorTable3 : List ℝ := (cantorOmegaList.drop 83).take 42
/-- Table 4 slice `ω(126)..ω(167)` (`42` entries). -/
@[expose] noncomputable def cantorTable4 : List ℝ := (cantorOmegaList.drop 125).take 42
/-- Table 5 slice `ω(168)..ω(211)` (`44` entries). -/
@[expose] noncomputable def cantorTable5 : List ℝ := (cantorOmegaList.drop 167).take 44
/-- Table 6 slice `ω(212)..ω(257)` (`46` entries). -/
@[expose] noncomputable def cantorTable6 : List ℝ := (cantorOmegaList.drop 211).take 46
/-- Table 7 slice `ω(258)..ω(291)` (`34` entries). -/
@[expose] noncomputable def cantorTable7 : List ℝ := (cantorOmegaList.drop 257).take 34

private lemma table_len_helper {s d t : ℕ} (hs : s + t ≤ 291) (hd : s = d) :
    ((cantorOmegaList.drop d).take t).length = t := by
  subst hd; simp [List.length_take, List.length_drop, length_cantorOmegaList]; omega

/-- The seven table slices have exact lengths `[43, 40, 42, 42, 44, 46, 34]` and concatenate to
`cantorOmegaList`. -/
theorem cantorTables_lengths_and_concat :
    [cantorTable1, cantorTable2, cantorTable3, cantorTable4, cantorTable5, cantorTable6,
        cantorTable7].map List.length = [43, 40, 42, 42, 44, 46, 34] ∧
      cantorTable1 ++ cantorTable2 ++ cantorTable3 ++ cantorTable4 ++ cantorTable5 ++
        cantorTable6 ++ cantorTable7 = cantorOmegaList := by
  refine ⟨by
    simp only [List.map_cons, List.map_nil, cantorTable1, cantorTable2, cantorTable3,
      cantorTable4, cantorTable5, cantorTable6, cantorTable7]
    refine congrArg₂ List.cons (by simp [length_cantorOmegaList]) <|
      congrArg₂ List.cons (table_len_helper (s := 43) (t := 40) (by omega) rfl) <|
      congrArg₂ List.cons (table_len_helper (s := 83) (t := 42) (by omega) rfl) <|
      congrArg₂ List.cons (table_len_helper (s := 125) (t := 42) (by omega) rfl) <|
      congrArg₂ List.cons (table_len_helper (s := 167) (t := 44) (by omega) rfl) <|
      congrArg₂ List.cons (table_len_helper (s := 211) (t := 46) (by omega) rfl) <|
      congrArg₂ List.cons (table_len_helper (s := 257) (t := 34) (by omega) rfl) rfl, ?_⟩
  simp only [cantorTable1, cantorTable2, cantorTable3, cantorTable4, cantorTable5, cantorTable6,
    cantorTable7]
  have hdrop257 : (cantorOmegaList.drop 257).take 34 = cantorOmegaList.drop 257 := by
    rw [List.take_of_length_le]; rw [List.length_drop, length_cantorOmegaList]
  rw [hdrop257]
  have step : ∀ {a b : ℕ} (hab : a + b ≤ 291),
      (cantorOmegaList.drop a).take b ++ cantorOmegaList.drop (a + b) = cantorOmegaList.drop a := by
    intro a b _
    have := List.take_append_drop b (cantorOmegaList.drop a)
    rwa [List.drop_drop] at this
  rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
    List.append_assoc]
  rw [step (a := 211) (b := 46) (by omega), step (a := 167) (b := 44) (by omega),
    step (a := 125) (b := 42) (by omega), step (a := 83) (b := 42) (by omega),
    step (a := 43) (b := 40) (by omega), List.take_append_drop]

private lemma cantorOmega_eq_of_getElem? {c : ℕ} (hc1 : 1 ≤ c) (hc2 : c ≤ 291) {x : ℝ}
    (hx : cantorOmegaList[c - 1]? = some x) : cantorOmega c = x := by
  rw [cantorOmega_eq_getElem hc1 hc2]
  exact Option.some_inj.mp ((List.getElem?_eq_getElem _).symm.trans hx)

/-- Representative closed-form values of `cantorOmega`: `ω(1) = 0`, `ω(2) = -1`, `ω(3) = 1`,
`ω(16) = -φ`, `ω(17) = φ - 1`, `ω(120) = -1/6`, and `ω(132) = -((-1 + 2φ)/5)`. -/
theorem cantorOmega_sample_values :
    cantorOmega 1 = 0 ∧ cantorOmega 2 = -1 ∧ cantorOmega 3 = 1 ∧
      cantorOmega 16 = -Real.goldenRatio ∧ cantorOmega 17 = Real.goldenRatio - 1 ∧
      cantorOmega 120 = -1 / 6 ∧ cantorOmega 132 = -((-1 + 2 * Real.goldenRatio) / 5) := by
  have hb11_len : (batchRoots batch11).length = 1 := by simp [batchRoots_batch11]
  have hb21_len : (batchRoots batch21).length = 2 := by simp [batchRoots_batch21]
  have hb31_len : (batchRoots batch31).length = 4 := by simp [batchRoots_batch31]
  have hb41_len : (batchRoots batch41).length = 4 := by simp [batchRoots_batch41]
  have hb42_len : (batchRoots batch42).length = 8 := by simp [batchRoots_batch42]
  have hb71_len : (batchRoots batch71).length = 12 := by simp [batchRoots_batch71]
  have hb72_len : (batchRoots batch72).length = 28 := by simp [batchRoots_batch72]
  have hc16 : cantorListHeight1To6 = batchRoots batch11 ++ (batchRoots batch21 ++
      (batchRoots batch31 ++ (batchRoots batch41 ++ (batchRoots batch42 ++
      (batchRoots batch51 ++ batchRoots batch52 ++ batchRoots batch53 ++ batchRoots batch61 ++
        batchRoots batch62 ++ batchRoots batch63 ++ batchRoots batch64))))) := by
    rw [cantorListHeight1To6_def]; simp only [List.append_assoc]
  have hc_full : cantorOmegaList = cantorListHeight1To6 ++ (batchRoots batch71 ++
      (batchRoots batch72 ++
        (batchRoots batch73 ++ batchRoots batch74 ++ batchRoots batch75))) := by
    rw [cantorOmegaList_def]; simp only [List.append_assoc]
  refine ⟨cantorOmega_eq_of_getElem? (by decide) (by decide) ?_,
    cantorOmega_eq_of_getElem? (by decide) (by decide) ?_,
    cantorOmega_eq_of_getElem? (by decide) (by decide) ?_,
    cantorOmega_eq_of_getElem? (by decide) (by decide) ?_,
    cantorOmega_eq_of_getElem? (by decide) (by decide) ?_,
    cantorOmega_eq_of_getElem? (by decide) (by decide) ?_,
    cantorOmega_eq_of_getElem? (by decide) (by decide) ?_⟩
  · rw [hc_full, List.getElem?_append_left (by rw [length_cantorListHeight1To6]; decide), hc16,
      List.getElem?_append_left (by rw [hb11_len]; decide)]
    simp [batchRoots_batch11]
  · rw [hc_full, List.getElem?_append_left (by rw [length_cantorListHeight1To6]; decide), hc16,
      List.getElem?_append_right (by rw [hb11_len]), hb11_len,
      List.getElem?_append_left (by rw [hb21_len]; decide)]
    simp [batchRoots_batch21]
  · rw [hc_full, List.getElem?_append_left (by rw [length_cantorListHeight1To6]; decide), hc16,
      List.getElem?_append_right (by rw [hb11_len]; decide), hb11_len,
      List.getElem?_append_left (by rw [hb21_len]; decide)]
    simp [batchRoots_batch21]
  · rw [hc_full, List.getElem?_append_left (by rw [length_cantorListHeight1To6]; decide), hc16,
      List.getElem?_append_right (by rw [hb11_len]; decide), hb11_len,
      List.getElem?_append_right (by rw [hb21_len]; decide), hb21_len,
      List.getElem?_append_right (by rw [hb31_len]; decide), hb31_len,
      List.getElem?_append_right (by rw [hb41_len]; decide), hb41_len,
      List.getElem?_append_left (by rw [hb42_len]; decide)]
    simp [batchRoots_batch42]
  · rw [hc_full, List.getElem?_append_left (by rw [length_cantorListHeight1To6]; decide), hc16,
      List.getElem?_append_right (by rw [hb11_len]; decide), hb11_len,
      List.getElem?_append_right (by rw [hb21_len]; decide), hb21_len,
      List.getElem?_append_right (by rw [hb31_len]; decide), hb31_len,
      List.getElem?_append_right (by rw [hb41_len]; decide), hb41_len,
      List.getElem?_append_left (by rw [hb42_len]; decide)]
    simp [batchRoots_batch42]
  · rw [hc_full, List.getElem?_append_right (by rw [length_cantorListHeight1To6]),
      length_cantorListHeight1To6, List.getElem?_append_left (by rw [hb71_len]; decide)]
    simp [batchRoots_batch71]
  · rw [hc_full, List.getElem?_append_right (by rw [length_cantorListHeight1To6]; decide),
      length_cantorListHeight1To6, List.getElem?_append_right (by rw [hb71_len]), hb71_len,
      List.getElem?_append_left (by rw [hb72_len]; decide)]
    simp [batchRoots_batch72]

end UnifiedList

section GlobalPartitionAndTable9

private lemma iUnion_mem_insert_set {α β : Type*} [DecidableEq α] (a : α) (s : Finset α)
    (f : α → Set β) : (⋃ x ∈ insert a s, f x) = f a ∪ ⋃ x ∈ s, f x := by ext y; simp

private lemma iUnion_mem_singleton_set {α β : Type*} (a : α) (f : α → Set β) :
    (⋃ x ∈ ({a} : Finset α), f x) = f a := by ext y; simp

/-- The union of `cantorRealSet n` over `1 ≤ n ≤ 7` equals the finset of `cantorOmegaList`. -/
theorem iUnion_cantorRealSet_one_to_seven :
    (⋃ n ∈ Finset.Icc 1 7, cantorRealSet n) = (cantorOmegaList.toFinset : Set ℝ) := by
  have h17 : Finset.Icc (1 : ℕ) 7 = insert 7 (Finset.Icc 1 6) := by decide
  rw [h17, iUnion_mem_insert_set, iUnion_cantorRealSet_one_to_six, cantorRealSet_seven,
    cantorOmegaList_def]
  simp only [List.toFinset_append, Finset.coe_union]
  ac_rfl

/-- Duplicate-freeness of the complete `291`-entry list `cantorOmegaList`. -/
theorem nodup_cantorOmegaList : cantorOmegaList.Nodup := by
  classical
  have hn {a : ℕ} {s : Finset ℕ} (has : a ∉ s) :
      (⋃ x ∈ insert a s, cantorRealSet x).ncard =
        (cantorRealSet a).ncard + (⋃ x ∈ s, cantorRealSet x).ncard := by
    rw [iUnion_mem_insert_set, Set.ncard_union_eq (Set.disjoint_iUnion₂_right.mpr fun x hx ↦
      cantorRealSet_disjoint_of_ne (ne_of_mem_of_not_mem hx has).symm)
      (finite_cantorRealSet a) (s.finite_toSet.biUnion fun x _ ↦ finite_cantorRealSet x)]
  have hcard : cantorOmegaList.toFinset.card = 291 := by
    rw [← Set.ncard_coe_finset, ← iUnion_cantorRealSet_one_to_seven,
      show Finset.Icc (1 : ℕ) 7 = {1, 2, 3, 4, 5, 6, 7} by decide,
      hn (by decide), hn (by decide), hn (by decide), hn (by decide), hn (by decide),
      hn (by decide), iUnion_mem_singleton_set]
    simp only [← phiTotal_def]
    rw [phiTotal_one, phiTotal_two, phiTotal_three, phiTotal_four, phiTotal_five, phiTotal_six,
      phiTotal_seven]
  exact Multiset.coe_nodup.mp (Multiset.toFinset_card_eq_card_iff_nodup.mp <| by
    rw [List.toFinset_coe, Multiset.coe_card, hcard, length_cantorOmegaList])

/-- Injectivity of `cantorOmega` on `Set.Icc 1 291`. -/
theorem cantorOmega_injOn : Set.InjOn cantorOmega (Set.Icc 1 291) := by
  rintro c₁ ⟨hc1a, hc1b⟩ c₂ ⟨hc2a, hc2b⟩ heq
  rw [cantorOmega_eq_getElem hc1a hc1b, cantorOmega_eq_getElem hc2a hc2b] at heq
  have hidx := (List.Nodup.getElem_inj_iff nodup_cantorOmegaList).mp heq
  omega

/-- Exact range characterization of `{cantorOmega c | 1 ≤ c ≤ 291}`. -/
theorem cantorOmega_mem_iff_cantorHeight_le_seven {x : ℝ} :
    (∃ c, 1 ≤ c ∧ c ≤ 291 ∧ cantorOmega c = x) ↔ IsAlgebraic ℚ x ∧ cantorHeight x ≤ 7 := by
  constructor
  · rintro ⟨c, hc1, hc2, rfl⟩
    rw [cantorOmega_eq_getElem hc1 hc2]
    have hx_mem : cantorOmegaList[c - 1]'(by rw [length_cantorOmegaList]; omega) ∈
        (cantorOmegaList.toFinset : Set ℝ) := by
      simp [List.getElem_mem]
    rw [← iUnion_cantorRealSet_one_to_seven, Set.mem_iUnion₂] at hx_mem
    rcases hx_mem with ⟨n, hn, hxn⟩
    rw [mem_cantorRealSet] at hxn
    rw [Finset.mem_Icc] at hn
    exact ⟨hxn.1, hxn.2 ▸ hn.2⟩
  · rintro ⟨hx, hht⟩
    have hn1 := one_le_cantorHeight_of_isAlgebraic hx
    have hx_mem : x ∈ (cantorOmegaList.toFinset : Set ℝ) := by
      rw [← iUnion_cantorRealSet_one_to_seven, Set.mem_iUnion₂]
      refine ⟨cantorHeight x, Finset.mem_Icc.mpr ⟨hn1, hht⟩, ?_⟩
      rw [mem_cantorRealSet]
      exact ⟨hx, rfl⟩
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_iff_getElem] at hx_mem
    rcases hx_mem with ⟨i, hi, rfl⟩
    rw [length_cantorOmegaList] at hi
    exact ⟨i + 1, by omega, by omega, by rw [cantorOmega_eq_getElem (by omega) (by omega)]; simp⟩

/-- Unique-address theorem (Section 1 & 2): every real algebraic number of Cantor height `≤ 7`
occurs at a unique index `c ∈ {1, ..., 291}` via `cantorOmega c = x`. -/
theorem existsUnique_address_of_cantorHeight_le_seven {x : ℝ} (hx : IsAlgebraic ℚ x)
    (hht : cantorHeight x ≤ 7) : ∃! c : ℕ, 1 ≤ c ∧ c ≤ 291 ∧ cantorOmega c = x := by
  obtain ⟨c, hc1, hc2, hcx⟩ := cantorOmega_mem_iff_cantorHeight_le_seven.mpr ⟨hx, hht⟩
  exact ⟨c, ⟨hc1, hc2, hcx⟩, fun c' ⟨hc'1, hc'2, hc'x⟩ ↦
    cantorOmega_injOn ⟨hc'1, hc'2⟩ ⟨hc1, hc2⟩ (hc'x.trans hcx.symm)⟩

/-- Table 9 totals `Φ(n)` for `n = 1..7` (OEIS A362366): `[1, 2, 4, 12, 28, 72, 172]`. -/
theorem table9_phiTotal_list :
    [1, 2, 3, 4, 5, 6, 7].map phiTotal = [1, 2, 4, 12, 28, 72, 172] := by
  simp [phiTotal_one, phiTotal_two, phiTotal_three, phiTotal_four, phiTotal_five, phiTotal_six,
    phiTotal_seven]

/-- Sum of `Φ(n)` over `1 ≤ n ≤ 7` equals `291`. -/
theorem sum_table9_phiTotal : (∑ n ∈ Finset.Icc 1 7, phiTotal n) = 291 := by
  rw [show Finset.Icc (1 : ℕ) 7 = {1, 2, 3, 4, 5, 6, 7} by decide]
  simp [phiTotal_one, phiTotal_two, phiTotal_three, phiTotal_four, phiTotal_five, phiTotal_six,
    phiTotal_seven]

/-- Complete degree-by-height entries `Φ(n, k)` of Table 9 for `1 ≤ n ≤ 7` and `1 ≤ k ≤ n`. -/
theorem table9_phiCount_rows :
    ([1].map (phiCount 1) = [1]) ∧
      ([1, 2].map (phiCount 2) = [2, 0]) ∧
      ([1, 2, 3].map (phiCount 3) = [4, 0, 0]) ∧
      ([1, 2, 3, 4].map (phiCount 4) = [4, 8, 0, 0]) ∧
      ([1, 2, 3, 4, 5].map (phiCount 5) = [8, 8, 12, 0, 0]) ∧
      ([1, 2, 3, 4, 5, 6].map (phiCount 6) = [4, 32, 20, 16, 0, 0]) ∧
      ([1, 2, 3, 4, 5, 6, 7].map (phiCount 7) = [12, 28, 100, 16, 16, 0, 0]) := by
  simp [phiCount_one_one, phiCount_two_one, phiCount_two_two, phiCount_three_one,
    phiCount_three_two, phiCount_three_three, phiCount_four_one, phiCount_four_two,
    phiCount_four_three, phiCount_four_four, phiCount_five_one, phiCount_five_two,
    phiCount_five_three, phiCount_five_four, phiCount_five_five, phiCount_six_one,
    phiCount_six_two, phiCount_six_three, phiCount_six_four, phiCount_six_five, phiCount_six_six,
    phiCount_seven_one, phiCount_seven_two, phiCount_seven_three, phiCount_seven_four,
    phiCount_seven_five, phiCount_seven_six, phiCount_seven_seven]

end GlobalPartitionAndTable9

section BatchOrderingVerification

/-- Filters a degree batch down to rows having at least one real root bracket. -/
@[expose] def activeRows (batch : List (List ℤ × List (ℤ × ℤ × ℕ))) :
    List (List ℤ × List (ℤ × ℤ × ℕ)) :=
  batch.filter fun e ↦ !e.2.isEmpty

private theorem activeBatches_cert :
    ∀ b ∈ cantorActiveBatches, b.2.1 ≤ 5 ∧ checkDegreeBatchBool b.1 b.2.1 b.2.2 = true := by
  intro b hb
  simp only [cantorActiveBatches_def, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, checkDegreeBatchBool_batch11⟩
  · exact ⟨by decide, checkDegreeBatchBool_batch21⟩
  · exact ⟨by decide, checkDegreeBatchBool_batch31⟩
  · exact ⟨by decide, checkDegreeBatchBool_batch41⟩
  · exact ⟨by decide, checkDegreeBatchBool_batch42⟩
  · exact ⟨by decide, checkDegreeBatchBool_batch51⟩
  · exact ⟨by decide, checkDegreeBatchBool_batch52⟩
  · exact ⟨by decide, checkDegreeBatchBool_batch53⟩
  · exact ⟨by decide, checkDegreeBatchBool_batch61⟩
  · exact ⟨by decide, checkDegreeBatchBool_batch62⟩
  · exact ⟨by decide, checkDegreeBatchBool_batch63⟩
  · exact ⟨by decide, checkDegreeBatchBool_batch64⟩
  · exact ⟨by decide, checkDegreeBatchBool_batch71⟩
  · exact ⟨by decide, checkDegreeBatchBool_batch72⟩
  · exact ⟨by decide, checkDegreeBatchBool_batch73⟩
  · exact ⟨by decide, checkDegreeBatchBool_batch74⟩
  · exact ⟨by decide, checkDegreeBatchBool_batch75⟩

private theorem activeBatches_row_spec :
    cantorActiveBatches.all (fun b ↦ b.2.2.all fun e ↦
      decide (0 < e.1.getLastD 0) && decide (e.1.length = b.2.1 + 1)) = true := by
  decide

/-- Remark (g) across all `17` active batches: `0` is omitted from `recordedComposition` whenever
`m ≤ 2`, and `recordedComposition` has length `k + 1` with `k + 1 - m` zeros whenever `m ≥ 3`. -/
theorem activeBatches_remarkG :
    ∀ b ∈ cantorActiveBatches, ∀ e ∈ b.2.2,
      let P := intListToPoly e.1
      let m := ((fallingAbsCoeffs P).filter (0 < ·)).length
      (m ≤ 2 → 0 ∉ recordedComposition P) ∧
        (3 ≤ m → (recordedComposition P).length = b.2.1 + 1 ∧
          (recordedComposition P).count 0 = b.2.1 + 1 - m) := by
  intro b hb e he
  have hrow := List.all_eq_true.mp (List.all_eq_true.mp activeBatches_row_spec b hb) e he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
  have hdeg : (intListToPoly e.1).natDegree = b.2.1 := by
    rw [natDegree_intListToPoly_of_getLastD_pos hrow.1, hrow.2, Nat.add_sub_cancel]
  refine ⟨fun hm ↦ zero_notMem_recordedComposition_of_pos_le_two hm, fun hm ↦ ?_⟩
  have hrc := recordedComposition_length_and_count_zero hm
  rwa [hdeg] at hrc

/-- Remark (h) across all `17` active batches: the bracketed roots on every row appear in strictly
increasing order. -/
theorem activeBatches_remarkH :
    ∀ b ∈ cantorActiveBatches, ∀ e ∈ b.2.2,
      (e.2.map fun br ↦ bracketRoot e.1 br.1 br.2.1 br.2.2).Pairwise (· < ·) := by
  intro b hb e he
  exact pairwise_lt_row_of_batch (activeBatches_cert b hb).2 he

private def listIsChainBool {α : Type*} (b : α → α → Bool) : List α → Bool
  | [] => true
  | [_] => true
  | x :: y :: xs => b x y && listIsChainBool b (y :: xs)

private lemma list_isChain_of_bool {α : Type*} {r : α → α → Prop} {b : α → α → Bool}
    (hr : ∀ x y, r x y ↔ b x y = true) : ∀ {l : List α}, listIsChainBool b l = true → l.IsChain r
  | [], _ => List.IsChain.nil
  | [x], _ => List.IsChain.singleton x
  | x :: y :: xs, h => by
    simp only [listIsChainBool, Bool.and_eq_true] at h
    exact List.IsChain.cons (list_isChain_of_bool hr h.2) fun _ hz ↦
      (Option.some.inj hz) ▸ (hr x y).mpr h.1

private theorem activeBatches_compChain_bool :
    cantorActiveBatches.all (fun b ↦
      listIsChainBool compOrderBool
        ((activeRows b.2.2).map fun e ↦ recordedListComposition e.1)) = true := by
  decide

/-- Remark (i) across all `17` active batches: the recorded compositions of root-bearing rows in
each batch form a chain under Cantor-Lang order `compOrderLe`. -/
theorem activeBatches_remarkI :
    ∀ b ∈ cantorActiveBatches,
      ((activeRows b.2.2).map fun e ↦ recordedComposition (intListToPoly e.1)).IsChain
        compOrderLe := by
  intro b hb
  have heq : (activeRows b.2.2).map (fun e ↦ recordedComposition (intListToPoly e.1)) =
      (activeRows b.2.2).map (fun e ↦ recordedListComposition e.1) := by
    refine List.map_congr_left fun e he ↦ ?_
    have he_mem : e ∈ b.2.2 := (List.mem_filter.mp he).1
    have hrow := List.all_eq_true.mp (List.all_eq_true.mp activeBatches_row_spec b hb) e he_mem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
    exact recordedComposition_intListToPoly hrow.1
  rw [heq]
  exact list_isChain_of_bool compOrderLe_iff_compOrderBool
    (List.all_eq_true.mp activeBatches_compChain_bool b hb)

/-- Groups consecutive active rows sharing the same `recordedListComposition`. -/
@[expose] def groupByRecComp :
    List (List ℤ × List (ℤ × ℤ × ℕ)) → List (List (List ℤ × List (ℤ × ℤ × ℕ)))
  | [] => []
  | x :: xs => match groupByRecComp xs with
    | [] => [[x]]
    | g :: gs => match g with
      | [] => [x] :: gs
      | y :: _ =>
        if recordedListComposition x.1 == recordedListComposition y.1 then
          (x :: g) :: gs
        else
          [x] :: g :: gs

/-- Collapses consecutive single-root sign-reflection pairs `(l₁, [b₁]), (l₂, [b₂])` into `(l₁,
[b₁])`. -/
@[expose] def collapseReflectPairs :
    List (List ℤ × List (ℤ × ℤ × ℕ)) → List (List ℤ × List (ℤ × ℤ × ℕ))
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
      if x.2.length == 1 && y.2.length == 1 && (signReflectList x.1 == y.1) then
        x :: collapseReflectPairs rest
      else
        x :: collapseReflectPairs (y :: rest)

private def isNegReflectPairBool (x y : List ℤ × List (ℤ × ℤ × ℕ)) : Bool :=
  match x.2, y.2 with
  | [b₁], [_] => !(signReflectList x.1 == y.1) || decide (b₁.2.1 ≤ 0)
  | _, _ => true

private def hasNegReflectionPairsBool : List (List ℤ × List (ℤ × ℤ × ℕ)) → Bool :=
  listIsChainBool isNegReflectPairBool

private def strictFirstRootSepBool (r₁ r₂ : List ℤ × List (ℤ × ℤ × ℕ)) : Bool :=
  match r₁.2.head?, r₂.2.head? with
  | some b₁, some b₂ => decide (b₁.2.1 * (b₂.2.2 : ℤ) ≤ b₂.1 * (b₁.2.2 : ℤ))
  | _, _ => false

private def chainFirstRootBool : List (List ℤ × List (ℤ × ℤ × ℕ)) → Bool :=
  listIsChainBool strictFirstRootSepBool

/-- Boolean predicate certifying that a row list is partitioned into consecutive single-root
sign-reflection pairs `(l₁, [b₁]), (l₂, [b₂])` with `signReflectList l₁ = l₂`. -/
@[expose] def isPureReflectPairsBool : List (List ℤ × List (ℤ × ℤ × ℕ)) → Bool
  | [] => true
  | [_] => false
  | x :: y :: rest =>
      (x.2.length == 1 && y.2.length == 1 && (signReflectList x.1 == y.1)) &&
        isPureReflectPairsBool rest

private theorem activeBatches_remarkJ_bool :
    cantorActiveBatches.all (fun b ↦
      (groupByRecComp (activeRows b.2.2)).all fun g ↦
        hasNegReflectionPairsBool g &&
          (chainFirstRootBool (collapseReflectPairs g) ||
            (decide (b.1 = 7 ∧ b.2.1 = 3) &&
              decide (g.head?.map (fun r ↦ recordedListComposition r.1) = some [3, 0, 1, 1]) &&
              isPureReflectPairsBool g))) = true := by
  decide

private lemma checkBracket_of_active_row {n k : ℕ} {batch : List (List ℤ × List (ℤ × ℤ × ℕ))}
    (hb : checkDegreeBatchBool n k batch = true) {l : List ℤ} {br : ℤ × ℤ × ℕ}
    {bs : List (ℤ × ℤ × ℕ)} (he : (l, bs) ∈ batch) (hbr : br ∈ bs) :
    checkBracket l br.1 br.2.1 br.2.2 = true :=
  (checkDegreeBatchBool_entry_spec hb he hbr).2.2

private lemma mem_collapse_subset : ∀ {g : List (List ℤ × List (ℤ × ℤ × ℕ))}
    {x : List ℤ × List (ℤ × ℤ × ℕ)}, x ∈ collapseReflectPairs g → x ∈ g
  | [], _, h => by simp [collapseReflectPairs] at h
  | [_], _, h => by simpa [collapseReflectPairs] using h
  | x :: y :: rest, z, h => by
    rw [collapseReflectPairs] at h
    split_ifs at h
    · rcases List.mem_cons.mp h with rfl | hrest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_collapse_subset hrest))
    · rcases List.mem_cons.mp h with rfl | hrest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_collapse_subset hrest)

private lemma mem_groupByRecComp_subset :
    ∀ {xs g : List (List ℤ × List (ℤ × ℤ × ℕ))}, g ∈ groupByRecComp xs → ∀ e ∈ g, e ∈ xs
  | [], g, hg => by simp [groupByRecComp] at hg
  | x :: xs, g, hg => by
    rw [groupByRecComp] at hg
    cases hsub : groupByRecComp xs with
    | nil =>
      rw [hsub] at hg; simp only [List.mem_singleton] at hg; subst hg
      intro e he; simp only [List.mem_singleton] at he; subst he; exact List.mem_cons_self
    | cons g₀ gs =>
      rw [hsub] at hg
      cases g₀ with
      | nil =>
        simp only [List.mem_cons] at hg
        rcases hg with rfl | hgs
        · intro e he; simp only [List.mem_singleton] at he; subst he; exact List.mem_cons_self
        · exact fun e he ↦ List.mem_cons_of_mem _
            (mem_groupByRecComp_subset (hsub ▸ List.mem_cons_of_mem _ hgs) e he)
      | cons y ys =>
        dsimp only at hg; split_ifs at hg <;> simp only [List.mem_cons] at hg
        · rcases hg with rfl | hgs
          · intro e he; rcases List.mem_cons.mp he with rfl | hey
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _
                (mem_groupByRecComp_subset (hsub ▸ List.mem_cons_self) e hey)
          · exact fun e he ↦ List.mem_cons_of_mem _
              (mem_groupByRecComp_subset (hsub ▸ List.mem_cons_of_mem _ hgs) e he)
        · rcases hg with rfl | rfl | hgs
          · intro e he; simp only [List.mem_singleton] at he; subst he; exact List.mem_cons_self
          · exact fun e he ↦ List.mem_cons_of_mem _
              (mem_groupByRecComp_subset (hsub ▸ List.mem_cons_self) e he)
          · exact fun e he ↦ List.mem_cons_of_mem _
              (mem_groupByRecComp_subset (hsub ▸ List.mem_cons_of_mem _ hgs) e he)

private lemma chainFirstRoot_of_bool {n k : ℕ} {batch : List (List ℤ × List (ℤ × ℤ × ℕ))}
    (hb : checkDegreeBatchBool n k batch = true) :
    ∀ {xs : List (List ℤ × List (ℤ × ℤ × ℕ))},
      (∀ e ∈ xs, e ∈ batch) → chainFirstRootBool xs = true →
      xs.IsChain fun r₁ r₂ ↦
        ∃ b₁ b₂, r₁.2.head? = some b₁ ∧ r₂.2.head? = some b₂ ∧
          bracketRoot r₁.1 b₁.1 b₁.2.1 b₁.2.2 < bracketRoot r₂.1 b₂.1 b₂.2.1 b₂.2.2
  | [], _, _ => List.IsChain.nil
  | [x], _, _ => List.IsChain.singleton x
  | x :: y :: rest, hsub, hc => by
    simp only [chainFirstRootBool, listIsChainBool, Bool.and_eq_true] at hc
    have hsep := hc.1
    rw [strictFirstRootSepBool] at hsep
    cases hx : x.2.head? with
    | none => simp [hx] at hsep
    | some b₁ =>
      cases hy : y.2.head? with
      | none => simp [hx, hy] at hsep
      | some b₂ =>
        simp only [hx, hy, decide_eq_true_eq] at hsep
        have hbr₁ := checkBracket_of_active_row hb (hsub x List.mem_cons_self)
          (List.mem_of_head? hx)
        have hbr₂ := checkBracket_of_active_row hb
          (hsub y (List.mem_cons_of_mem _ List.mem_cons_self)) (List.mem_of_head? hy)
        have hq₁ : (0 : ℝ) < b₁.2.2 := Nat.cast_pos.mpr (checkBracket_eq_true_iff.mp hbr₁).1.2
        have hq₂ : (0 : ℝ) < b₂.2.2 := Nat.cast_pos.mpr (checkBracket_eq_true_iff.mp hbr₂).1.2
        have hioo₁ := bracketRoot_mem_Ioo hbr₁
        have hioo₂ := bracketRoot_mem_Ioo hbr₂
        have hleR : (b₁.2.1 : ℝ) / b₁.2.2 ≤ (b₂.1 : ℝ) / b₂.2.2 := by
          rw [div_le_div_iff₀ hq₁ hq₂]; exact_mod_cast hsep
        exact List.IsChain.cons
          (chainFirstRoot_of_bool hb (fun z hz ↦ hsub z (List.mem_cons_of_mem _ hz)) hc.2)
          fun _ hz ↦ (Option.some.inj hz) ▸ ⟨b₁, b₂, hx, hy, by linarith [hioo₁.2, hioo₂.1]⟩

private lemma negReflect_sublist_spec {n k : ℕ} {batch : List (List ℤ × List (ℤ × ℤ × ℕ))}
    (hb : checkDegreeBatchBool n k batch = true)
    (hlpos : ∀ e ∈ batch, 0 < e.1.getLastD 0) :
    ∀ {g : List (List ℤ × List (ℤ × ℤ × ℕ))},
      (∀ e ∈ g, e ∈ batch) → hasNegReflectionPairsBool g = true →
      ∀ l₁ b₁ l₂ b₂ rest₀ rest₁, g = rest₀ ++ (l₁, [b₁]) :: (l₂, [b₂]) :: rest₁ →
        signReflectList l₁ = l₂ →
        bracketRoot l₁ b₁.1 b₁.2.1 b₁.2.2 < 0 ∧
          bracketRoot l₂ b₂.1 b₂.2.1 b₂.2.2 = -(bracketRoot l₁ b₁.1 b₁.2.1 b₁.2.2)
  | [], _, _, _, _, _, _, rest₀, _, happ, _ => by cases rest₀ <;> simp at happ
  | [_], _, _, _, _, _, _, rest₀, _, happ, _ => by
    cases rest₀ with
    | nil => simp at happ
    | cons _ t => cases t <;> simp at happ
  | x :: y :: rest, hsub, hok, l₁, b₁, l₂, b₂, rest₀, rest₁, happ, href => by
    simp only [hasNegReflectionPairsBool, listIsChainBool, Bool.and_eq_true] at hok
    cases rest₀ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at happ
      rcases happ with ⟨rfl, rfl, _⟩
      have hcond := hok.1
      simp only [isNegReflectPairBool, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_true_eq] at hcond
      have hle : b₁.2.1 ≤ 0 := hcond.resolve_left (by simp [href])
      have hmem₁ := hsub (l₁, [b₁]) List.mem_cons_self
      have hmem₂ := hsub (l₂, [b₂]) (List.mem_cons_of_mem _ List.mem_cons_self)
      have hbs₁ := (checkDegreeBatchBool_entry_spec hb hmem₁ List.mem_cons_self).2.1
      have hbs₂ := (checkDegreeBatchBool_entry_spec hb hmem₂ List.mem_cons_self).2.1
      have hbr₁ := checkBracket_of_active_row hb hmem₁ List.mem_cons_self
      have hioo₁ := bracketRoot_mem_Ioo hbr₁
      have hq₁ : (0 : ℝ) < b₁.2.2 := Nat.cast_pos.mpr (checkBracket_eq_true_iff.mp hbr₁).1.2
      have hb₂₁ : (b₁.2.1 : ℝ) / b₁.2.2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hle) hq₁.le
      have hneg_map :=
        map_bracketRoot_eq_neg_reverse_of_signReflectList (hlpos _ hmem₁) href hbs₁ hbs₂
      simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons.injEq, and_true] at hneg_map
      exact ⟨lt_of_lt_of_le hioo₁.2 hb₂₁, hneg_map⟩
    | cons _ t =>
      simp only [List.cons_append, List.cons.injEq] at happ
      exact negReflect_sublist_spec hb hlpos (fun z hz ↦ hsub z (List.mem_cons_of_mem _ hz))
        hok.2 l₁ b₁ l₂ b₂ t rest₁ happ.2 href

/-- Remark (j) sign-reflection pairing across all `17` active batches: every consecutive single-root
reflection pair `(l₁, [b₁]), (l₂, [b₂])` (`signReflectList l₁ = l₂`) within a composition group
consists of a negative root `-|ω|` immediately followed by its negation `|ω|`. -/
theorem remarkJ_reflection_pairs :
    ∀ b ∈ cantorActiveBatches, ∀ g ∈ groupByRecComp (activeRows b.2.2),
      ∀ l₁ b₁ l₂ b₂ rest₀ rest₁,
        g = rest₀ ++ (l₁, [b₁]) :: (l₂, [b₂]) :: rest₁ → signReflectList l₁ = l₂ →
        bracketRoot l₁ b₁.1 b₁.2.1 b₁.2.2 < 0 ∧
          bracketRoot l₂ b₂.1 b₂.2.1 b₂.2.2 = -(bracketRoot l₁ b₁.1 b₁.2.1 b₁.2.2) := by
  intro b hb g hg l₁ b₁ l₂ b₂ rest₀ rest₁ happ href
  have hspec := List.all_eq_true.mp (List.all_eq_true.mp activeBatches_remarkJ_bool b hb) g hg
  simp only [Bool.and_eq_true] at hspec
  have hlpos : ∀ e ∈ b.2.2, 0 < e.1.getLastD 0 := fun e he ↦ by
    have hr := List.all_eq_true.mp (List.all_eq_true.mp activeBatches_row_spec b hb) e he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    exact hr.1
  exact negReflect_sublist_spec (activeBatches_cert b hb).2 hlpos
    (fun e he ↦ (List.mem_filter.mp (mem_groupByRecComp_subset hg e he)).1)
    hspec.1 l₁ b₁ l₂ b₂ rest₀ rest₁ happ href

/-- Remark (j) first-root monotonicity across all `17` active batches: within every composition
group `g` of `b ∈ cantorActiveBatches`, the collapsed reflection-pair representatives have
strictly increasing first roots, except for the single height-`7`, degree-`3` group `[3, 0, 1, 1]`
(`ω(172)..ω(175)`), which orders its two single-root reflection pairs by signature `(+,+),(+,-)`
before `(-,+),(-,-)`. -/
theorem remarkJ_firstRoot_order :
    ∀ b ∈ cantorActiveBatches, ∀ g ∈ groupByRecComp (activeRows b.2.2),
      (collapseReflectPairs g).IsChain (fun r₁ r₂ ↦
        ∃ b₁ b₂, r₁.2.head? = some b₁ ∧ r₂.2.head? = some b₂ ∧
          bracketRoot r₁.1 b₁.1 b₁.2.1 b₁.2.2 < bracketRoot r₂.1 b₂.1 b₂.2.1 b₂.2.2) ∨
        (b.1 = 7 ∧ b.2.1 = 3 ∧
          g.head?.map (fun r ↦ recordedListComposition r.1) = some [3, 0, 1, 1] ∧
          isPureReflectPairsBool g = true) := by
  intro b hb g hg
  have hspec := List.all_eq_true.mp (List.all_eq_true.mp activeBatches_remarkJ_bool b hb) g hg
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hspec
  rcases hspec.2 with hchain | ⟨⟨hb1, hc⟩, hpure⟩
  · refine Or.inl (chainFirstRoot_of_bool (activeBatches_cert b hb).2 (fun e he ↦ ?_) hchain)
    exact (List.mem_filter.mp (mem_groupByRecComp_subset hg e (mem_collapse_subset he))).1
  · exact Or.inr ⟨hb1.1, hb1.2, hc, hpure⟩

end BatchOrderingVerification

end Papers.arxiv_2307_10645
