module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksander J. Cianciara, Zachary Coleman,
   S. James Gates, Youngik Tom Lee, Ziyang Zhang, "$\cal N$=2 SUSY and the
   Hexipentisteriruncicantitruncated 7-Simplex", arXiv:2304.09830 (v1),
   https://arxiv.org/abs/2304.09830v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_09830.AbnormalCosets
import all Papers.arxiv_2304_09830.AbnormalCosets
import all Papers.arxiv_2304_09830.Defs
import all Papers.arxiv_2304_09830.SupermultipletDefs

/-!
# Appendix Table 5: Complete Verification of the 168 Eight-Color Ab-Normal Cosets

This module explicitly encodes all `168` rows of Appendix Table 5 (`main.tex:2415-2593`) of
`arXiv:2304.09830v1`, proves under standard Lean axioms that they are ordered strictly by
`bkWeight`, generate all `168` distinct ab-normal right cosets of `ranaSubgroup 3` in $S_8$, and
verifies the `14` highlighted rows (`1, 5, 25, 29, 49, 53, 73, 77, 97, 101, 121, 125, 145, 149`)
together with the `6` diagonal 4D $\mathcal{N}=1$ decomposable pairs.
-/

public section

namespace Papers.arxiv_2304_09830

private def table5RawRows : List (List (Fin 8)) := [
  [0,1,2,3,4,5,6,7], [0,1,2,3,5,4,7,6], [0,1,2,3,6,7,4,5], [0,1,2,3,7,6,5,4],
  [0,1,3,2,4,5,7,6], [0,1,3,2,5,4,6,7], [0,1,3,2,6,7,5,4], [0,1,3,2,7,6,4,5],
  [0,1,4,5,2,3,6,7], [0,1,4,5,3,2,7,6], [0,1,4,5,6,7,2,3], [0,1,4,5,7,6,3,2],
  [0,1,5,4,2,3,7,6], [0,1,5,4,3,2,6,7], [0,1,5,4,6,7,3,2], [0,1,5,4,7,6,2,3],
  [0,1,6,7,2,3,4,5], [0,1,6,7,3,2,5,4], [0,1,6,7,4,5,2,3], [0,1,6,7,5,4,3,2],
  [0,1,7,6,2,3,5,4], [0,1,7,6,3,2,4,5], [0,1,7,6,4,5,3,2], [0,1,7,6,5,4,2,3],
  [0,2,1,3,4,6,5,7], [0,2,1,3,5,7,4,6], [0,2,1,3,6,4,7,5], [0,2,1,3,7,5,6,4],
  [0,2,3,1,4,6,7,5], [0,2,3,1,5,7,6,4], [0,2,3,1,6,4,5,7], [0,2,3,1,7,5,4,6],
  [0,2,4,6,1,3,5,7], [0,2,4,6,3,1,7,5], [0,2,4,6,5,7,1,3], [0,2,4,6,7,5,3,1],
  [0,2,5,7,1,3,4,6], [0,2,5,7,3,1,6,4], [0,2,5,7,4,6,1,3], [0,2,5,7,6,4,3,1],
  [0,2,6,4,1,3,7,5], [0,2,6,4,3,1,5,7], [0,2,6,4,5,7,3,1], [0,2,6,4,7,5,1,3],
  [0,2,7,5,1,3,6,4], [0,2,7,5,3,1,4,6], [0,2,7,5,4,6,3,1], [0,2,7,5,6,4,1,3],
  [0,3,1,2,4,7,5,6], [0,3,1,2,5,6,4,7], [0,3,1,2,6,5,7,4], [0,3,1,2,7,4,6,5],
  [0,3,2,1,4,7,6,5], [0,3,2,1,5,6,7,4], [0,3,2,1,6,5,4,7], [0,3,2,1,7,4,5,6],
  [0,3,4,7,1,2,5,6], [0,3,4,7,2,1,6,5], [0,3,4,7,5,6,1,2], [0,3,4,7,6,5,2,1],
  [0,3,5,6,1,2,4,7], [0,3,5,6,2,1,7,4], [0,3,5,6,4,7,1,2], [0,3,5,6,7,4,2,1],
  [0,3,6,5,1,2,7,4], [0,3,6,5,2,1,4,7], [0,3,6,5,4,7,2,1], [0,3,6,5,7,4,1,2],
  [0,3,7,4,1,2,6,5], [0,3,7,4,2,1,5,6], [0,3,7,4,5,6,2,1], [0,3,7,4,6,5,1,2],
  [0,4,1,5,2,6,3,7], [0,4,1,5,3,7,2,6], [0,4,1,5,6,2,7,3], [0,4,1,5,7,3,6,2],
  [0,4,2,6,1,5,3,7], [0,4,2,6,3,7,1,5], [0,4,2,6,5,1,7,3], [0,4,2,6,7,3,5,1],
  [0,4,3,7,1,5,2,6], [0,4,3,7,2,6,1,5], [0,4,3,7,5,1,6,2], [0,4,3,7,6,2,5,1],
  [0,4,5,1,2,6,7,3], [0,4,5,1,3,7,6,2], [0,4,5,1,6,2,3,7], [0,4,5,1,7,3,2,6],
  [0,4,6,2,1,5,7,3], [0,4,6,2,3,7,5,1], [0,4,6,2,5,1,3,7], [0,4,6,2,7,3,1,5],
  [0,4,7,3,1,5,6,2], [0,4,7,3,2,6,5,1], [0,4,7,3,5,1,2,6], [0,4,7,3,6,2,1,5],
  [0,5,1,4,2,7,3,6], [0,5,1,4,3,6,2,7], [0,5,1,4,6,3,7,2], [0,5,1,4,7,2,6,3],
  [0,5,2,7,1,4,3,6], [0,5,2,7,3,6,1,4], [0,5,2,7,4,1,6,3], [0,5,2,7,6,3,4,1],
  [0,5,3,6,1,4,2,7], [0,5,3,6,2,7,1,4], [0,5,3,6,4,1,7,2], [0,5,3,6,7,2,4,1],
  [0,5,4,1,2,7,6,3], [0,5,4,1,3,6,7,2], [0,5,4,1,6,3,2,7], [0,5,4,1,7,2,3,6],
  [0,5,6,3,1,4,7,2], [0,5,6,3,2,7,4,1], [0,5,6,3,4,1,2,7], [0,5,6,3,7,2,1,4],
  [0,5,7,2,1,4,6,3], [0,5,7,2,3,6,4,1], [0,5,7,2,4,1,3,6], [0,5,7,2,6,3,1,4],
  [0,6,1,7,2,4,3,5], [0,6,1,7,3,5,2,4], [0,6,1,7,4,2,5,3], [0,6,1,7,5,3,4,2],
  [0,6,2,4,1,7,3,5], [0,6,2,4,3,5,1,7], [0,6,2,4,5,3,7,1], [0,6,2,4,7,1,5,3],
  [0,6,3,5,1,7,2,4], [0,6,3,5,2,4,1,7], [0,6,3,5,4,2,7,1], [0,6,3,5,7,1,4,2],
  [0,6,4,2,1,7,5,3], [0,6,4,2,3,5,7,1], [0,6,4,2,5,3,1,7], [0,6,4,2,7,1,3,5],
  [0,6,5,3,1,7,4,2], [0,6,5,3,2,4,7,1], [0,6,5,3,4,2,1,7], [0,6,5,3,7,1,2,4],
  [0,6,7,1,2,4,5,3], [0,6,7,1,3,5,4,2], [0,6,7,1,4,2,3,5], [0,6,7,1,5,3,2,4],
  [0,7,1,6,2,5,3,4], [0,7,1,6,3,4,2,5], [0,7,1,6,4,3,5,2], [0,7,1,6,5,2,4,3],
  [0,7,2,5,1,6,3,4], [0,7,2,5,3,4,1,6], [0,7,2,5,4,3,6,1], [0,7,2,5,6,1,4,3],
  [0,7,3,4,1,6,2,5], [0,7,3,4,2,5,1,6], [0,7,3,4,5,2,6,1], [0,7,3,4,6,1,5,2],
  [0,7,4,3,1,6,5,2], [0,7,4,3,2,5,6,1], [0,7,4,3,5,2,1,6], [0,7,4,3,6,1,2,5],
  [0,7,5,2,1,6,4,3], [0,7,5,2,3,4,6,1], [0,7,5,2,4,3,1,6], [0,7,5,2,6,1,3,4],
  [0,7,6,1,2,5,4,3], [0,7,6,1,3,4,5,2], [0,7,6,1,4,3,2,5], [0,7,6,1,5,2,3,4]
]

private def table5Digit (r : Fin 168) (i : Fin 8) : Fin 8 :=
  (table5RawRows.getD r.val []).getD i.val 0

private def checkRow8 (row : List (Fin 8)) : Bool :=
  row.length == 8 && row.head? == some 0 &&
    (List.finRange 8).all (fun x ↦ (List.finRange 8).any fun i ↦ row.getD i.val 0 == x) &&
    (List.finRange 8).all fun v ↦ (List.finRange 8).all fun u ↦
      (row.getD (u.val ^^^ v.val) 0).val == (row.getD u.val 0).val ^^^ (row.getD v.val 0).val

private def rowBkWeight8 (row : List (Fin 8)) : ℕ :=
  ∑ i : Fin 8, ((row.getD i.val 0).val + 1) * 8 ^ (7 - i.val)

private def checkChainSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a < b) && checkChainSorted (b :: t)

private lemma table5_raw_checks :
    table5RawRows.length = 168 ∧
    table5RawRows.all checkRow8 = true ∧
    checkChainSorted (table5RawRows.map rowBkWeight8) = true :=
  ⟨rfl, by decide, by decide⟩

private lemma getD_mem_check {α : Type*} {p : α → Bool} {l : List α}
    (hp : l.all p = true) {n : ℕ} (hn : n < l.length) (d : α) : p (l.getD n d) = true := by
  have hmem : l.getD n d ∈ l := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]; simp [List.getElem_mem]
  exact List.all_eq_true.mp hp _ hmem

private lemma checkRow8_of_row (r : Fin 168) : checkRow8 (table5RawRows.getD r.val []) = true :=
  getD_mem_check table5_raw_checks.2.1 (table5_raw_checks.1.symm ▸ r.isLt) []

private lemma table5Digit_surjective (r : Fin 168) : Function.Surjective (table5Digit r) := by
  intro x
  have hchk := checkRow8_of_row r
  simp only [checkRow8, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    List.mem_finRange, beq_iff_eq] at hchk
  obtain ⟨i, _, hi⟩ := hchk.1.2 x trivial
  exact ⟨i, hi⟩

private lemma table5Digit_injective (r : Fin 168) : Function.Injective (table5Digit r) :=
  Finite.injective_iff_surjective.mpr (table5Digit_surjective r)

/-- Lightest-`bkWeight` Element-1 permutation of row `r` (1-based `r + 1`) in Appendix Table 5
(`main.tex:2418-2585`). -/
def table5Rep (r : Fin 168) : Equiv.Perm (Fin 8) :=
  mkPerm8 (table5Digit r) (table5Digit_injective r)

private lemma table5Rep_apply (r : Fin 168) (i : Fin 8) : table5Rep r i = table5Digit r i := (rfl)

/-- Exact Element `(j + 1)` permutation in row `(r + 1)` of Appendix Table 5 (`main.tex:2418-2585`),
generated from `table5Rep r` via `xorPerm j * table5Rep r`. -/
def table5Entry (r : Fin 168) (j : Fin 8) : Equiv.Perm (Fin 8) :=
  xorPerm (n := 3) j * table5Rep r

lemma table5Entry_def (r : Fin 168) (j : Fin 8) :
    table5Entry r j = xorPerm (n := 3) j * table5Rep r := (rfl)

private lemma list_lt_getD_of_checkChainSorted :
    ∀ {l : List ℕ}, checkChainSorted l = true → ∀ i : ℕ, i + 1 < l.length →
      l.getD i 0 < l.getD (i + 1) 0
  | [], _, i, hi => by simp at hi
  | [_], _, i, hi => by simp at hi
  | a :: b :: t, hc, 0, _ => by
    simp only [checkChainSorted, Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1
  | a :: b :: t, hc, i + 1, hi => by
    simp only [checkChainSorted, Bool.and_eq_true] at hc
    have hrec := list_lt_getD_of_checkChainSorted hc.2 i (by simpa using hi)
    simpa [List.getD_eq_getElem?_getD] using hrec

private lemma bkWeight_table5Rep (r : Fin 168) :
    bkWeight (table5Rep r) = (table5RawRows.map rowBkWeight8).getD r.val 0 := by
  have hlen : r.val < table5RawRows.length := table5_raw_checks.1.symm ▸ r.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlen]
  simp only [Option.map_some, Option.getD_some, rowBkWeight8, bkWeight_def, table5Rep_apply,
    table5Digit, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]

private lemma table5Rep_zero (r : Fin 168) : table5Rep r 0 = 0 := by
  have hchk := checkRow8_of_row r
  simp only [checkRow8, Bool.and_eq_true, beq_iff_eq] at hchk
  have h0 := hchk.1.1.2
  rw [List.head?_eq_getElem?] at h0
  change (table5RawRows.getD r.val []).getD 0 0 = 0
  rw [List.getD_eq_getElem?_getD, h0]; rfl

private lemma table5Rep_xor (r : Fin 168) (v u : Fin 8) :
    table5Rep r (xorPerm (n := 3) v u) = xorPerm (n := 3) (table5Rep r v) (table5Rep r u) := by
  have hchk := checkRow8_of_row r
  simp only [checkRow8, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    beq_iff_eq] at hchk
  have hu := hchk.2 v trivial u trivial
  apply Fin.ext
  change (table5Digit r (xorPerm (n := 3) v u)).val =
    (xorPerm (n := 3) (table5Rep r v) (table5Rep r u)).val
  rw [xorPerm_apply_val (n := 3) (table5Rep r v) (table5Rep r u)]
  have hx : (xorPerm (n := 3) v u).val = u.val ^^^ v.val := xorPerm_apply_val (n := 3) v u
  dsimp only [table5Digit]
  rw [hx]
  exact hu

private lemma table5Rep_isAbnormal (r : Fin 168) :
    IsAbnormalCoset (ranaSubgroup 3) (rightCosetSet (ranaSubgroup 3) (table5Rep r)) := by
  rw [(isAbnormalCoset_rightCosetSet_iff (ranaSubgroup 3) (table5Rep r)).1,
    (isAbnormalCoset_rightCosetSet_iff (ranaSubgroup 3) (table5Rep r)).2,
    Subgroup.mem_normalizer_iff]
  have hconj (v : Fin 8) :
      table5Rep r * xorPerm (n := 3) v * (table5Rep r)⁻¹ = xorPerm (n := 3) (table5Rep r v) := by
    refine Equiv.ext fun x ↦ ?_
    obtain ⟨u, rfl⟩ := (table5Rep r).surjective x
    change table5Rep r (xorPerm (n := 3) v (((table5Rep r)⁻¹ * table5Rep r) u)) = _
    rw [inv_mul_cancel, Equiv.Perm.one_apply]
    exact table5Rep_xor r v u
  intro h; constructor
  · intro hh; rcases (mem_ranaSubgroup_iff h).mp hh with ⟨v, rfl⟩
    rw [hconj v]; exact (mem_ranaSubgroup_iff _).mpr ⟨table5Rep r v, rfl⟩
  · intro hh; rcases (mem_ranaSubgroup_iff _).mp hh with ⟨w, hw⟩
    obtain ⟨v, rfl⟩ := (table5Rep r).surjective w
    rw [← hconj v] at hw
    have heq : h = xorPerm (n := 3) v := mul_left_cancel (mul_right_cancel hw.symm)
    rw [heq]; exact (mem_ranaSubgroup_iff _).mpr ⟨v, rfl⟩

/-- Complete verification of all `168` rows of Appendix Table 5 (`main.tex:2415-2593`):
every row fixes `0` in Element 1 (giving `(table5Entry r j 0).val = j.val`), generates an
ab-normal coset of `ranaSubgroup 3`, is strictly increasing in `bkWeight` from Row 1 to Row 168,
and together the `168` rows exhaust `(kevinsPizzaCosets 3).filter (IsAbnormalCoset _)`. -/
theorem table5_all_rows_abnormal_and_exhaustive :
    (∀ r : Fin 168, table5Rep r 0 = 0 ∧
      ∀ j : Fin 8, (table5Entry r j 0).val = j.val) ∧
    (∀ r : Fin 168,
      IsAbnormalCoset (ranaSubgroup 3) (rightCosetSet (ranaSubgroup 3) (table5Rep r))) ∧
    (∀ r : Fin 167, bkWeight (table5Rep r.castSucc) < bkWeight (table5Rep r.succ)) ∧
    Function.Injective table5Rep ∧
    Function.Injective (fun r : Fin 168 ↦ rightCosetSet (ranaSubgroup 3) (table5Rep r)) ∧
    Finset.univ.image (fun r : Fin 168 ↦ rightCosetSet (ranaSubgroup 3) (table5Rep r)) =
      (kevinsPizzaCosets 3).filter (IsAbnormalCoset (ranaSubgroup 3)) := by
  have hzero : ∀ r : Fin 168, table5Rep r 0 = 0 ∧
      ∀ j : Fin 8, (table5Entry r j 0).val = j.val := fun r ↦ by
    refine ⟨table5Rep_zero r, fun j ↦ ?_⟩
    rw [table5Entry_def, Equiv.Perm.mul_apply, table5Rep_zero r, xorPerm_apply_val]
    exact Nat.zero_xor _
  have hlt : ∀ r : Fin 167, bkWeight (table5Rep r.castSucc) < bkWeight (table5Rep r.succ) :=
    fun r ↦ by
      rw [bkWeight_table5Rep, bkWeight_table5Rep]
      exact list_lt_getD_of_checkChainSorted table5_raw_checks.2.2 r.val
        (by simp [table5_raw_checks.1]; omega)
  have hmono : StrictMono (fun r : Fin 168 ↦ bkWeight (table5Rep r)) :=
    Fin.strictMono_iff_lt_succ.mpr hlt
  have hinjRep : Function.Injective table5Rep := fun r₁ r₂ heq ↦
    hmono.injective (congrArg bkWeight heq)
  have hinjCoset :
      Function.Injective (fun r : Fin 168 ↦ rightCosetSet (ranaSubgroup 3) (table5Rep r)) := by
    intro r₁ r₂ hEq
    have hm : table5Rep r₁ ∈ rightCosetSet (ranaSubgroup 3) (table5Rep r₂) := by
      change rightCosetSet (ranaSubgroup 3) (table5Rep r₁) =
          rightCosetSet (ranaSubgroup 3) (table5Rep r₂) at hEq
      rw [← hEq]
      exact (mem_rightCosetSet_iff (ranaSubgroup 3) _ _).mpr
        ⟨1, (ranaSubgroup 3).one_mem, one_mul _⟩
    rcases (mem_rightCosetSet_iff (ranaSubgroup 3) _ _).mp hm with ⟨_, ⟨v, rfl⟩, hv⟩
    have hv0 : v = 0 := Fin.ext <| by
      have h0 := congrArg (fun π : Equiv.Perm (Fin 8) ↦ (π 0).val) hv
      change (xorPerm (n := 3) v (table5Rep r₂ 0)).val = (table5Rep r₁ 0).val at h0
      rw [table5Rep_zero r₁, table5Rep_zero r₂, xorPerm_apply_val] at h0
      change 0 ^^^ v.val = 0 at h0
      simpa using h0
    subst hv0; simp only [xorPerm_zero, one_mul] at hv
    exact hinjRep hv.symm
  have hexh : Finset.univ.image (fun r : Fin 168 ↦ rightCosetSet (ranaSubgroup 3) (table5Rep r)) =
      (kevinsPizzaCosets 3).filter (IsAbnormalCoset (ranaSubgroup 3)) := by
    refine Finset.eq_of_subset_of_card_le (fun KP hKP ↦ ?_) ?_
    · rcases Finset.mem_image.mp hKP with ⟨r, _, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨(mem_kevinsPizzaCosets_iff _).mpr ⟨table5Rep r, rfl⟩, table5Rep_isAbnormal r⟩
    · rw [Finset.card_image_of_injective _ hinjCoset, Finset.card_fin,
        s8_abnormalCoset_and_normalizer_counts.2.2.2.1]
  exact ⟨hzero, table5Rep_isAbnormal, hlt, hinjRep, hinjCoset, hexh⟩

private def hi14List : List (Fin 168) :=
  [0, 4, 24, 28, 48, 52, 72, 76, 96, 100, 120, 124, 144, 148]

private def hi6List : List (Fin 168) := [0, 4, 24, 28, 48, 52]

private def checkRowHighlights (idx : ℕ) (row : List (Fin 8)) : Bool :=
  ((idx % 24 == 0 || idx % 24 == 4) == hi14List.any (fun k ↦ k.val == idx)) &&
    (decide (idx < 72) || decide (4 ≤ (row.getD 1 0).val)) &&
    (hi6List.any (fun k ↦ k.val == idx) == (List.finRange 4).all fun i ↦
      (row.getD (i.val + 4) 0).val == (row.getD i.val 0).val + 4)

private def checkAllRowsHighlights : ℕ → List (List (Fin 8)) → Bool
  | _, [] => true
  | idx, row :: rest => checkRowHighlights idx row && checkAllRowsHighlights (idx + 1) rest

private lemma checkAllRowsHighlights_ok :
    checkAllRowsHighlights 0 table5RawRows = true := by decide

private lemma checkRowHighlights_of_mem :
    ∀ {idx0 : ℕ} {l : List (List (Fin 8))}, checkAllRowsHighlights idx0 l = true →
      ∀ k : ℕ, k < l.length → checkRowHighlights (idx0 + k) (l.getD k []) = true
  | _, [], _, k, hk => by simp at hk
  | idx0, row :: rest, hc, 0, _ => by
    simp only [checkAllRowsHighlights, Bool.and_eq_true] at hc
    simpa [List.getD_eq_getElem?_getD] using hc.1
  | idx0, row :: rest, hc, k + 1, hk => by
    simp only [checkAllRowsHighlights, Bool.and_eq_true] at hc
    have hrec := checkRowHighlights_of_mem hc.2 k (by simpa using hk)
    rw [Nat.add_assoc, Nat.add_comm 1 k] at hrec
    simpa [List.getD_eq_getElem?_getD] using hrec

private lemma table5Rep_eq_diag (r : Fin 168) (k : Fin 6)
    (h : (List.finRange 8).all
      (fun i ↦ table5Digit r i == concatPermDiag (s4PizzaRep k) (s4PizzaRep k) i) = true) :
    table5Rep r = concatPermDiag (s4PizzaRep k) (s4PizzaRep k) := by
  apply Equiv.ext; intro i
  have hi := List.all_eq_true.mp h i (List.mem_finRange i)
  exact beq_iff_eq.mp hi

/-- Highlighted rows and 4D $\mathcal{N}=1$ diagonal decomposability in Appendix Table 5:
rows `{1, 5, 25, 29, 49, 53}` (0-based `{0, 4, 24, 28, 48, 52}`) match the six diagonal pairs
`concatPermDiag (s4PizzaRep k) (s4PizzaRep k)` (`VM3VM3`, `VM2VM2`, `VMVM`, `TMTM`, `CMCM`,
`VM1VM1`) and exhaust all rows of the form `concatPermDiag p p`; all `14` highlighted rows are
`r.val % 24 ∈ {0, 4}`, while from row `73` (`72 ≤ r.val`) onward every row has
`4 ≤ (table5Rep r 1).val`. -/
theorem table5_highlighted_and_decomposable :
    table5Rep 0 = concatPermDiag (s4PizzaRep 0) (s4PizzaRep 0) ∧
    table5Rep 4 = concatPermDiag (s4PizzaRep 1) (s4PizzaRep 1) ∧
    table5Rep 24 = concatPermDiag (s4PizzaRep 2) (s4PizzaRep 2) ∧
    table5Rep 28 = concatPermDiag (s4PizzaRep 3) (s4PizzaRep 3) ∧
    table5Rep 48 = concatPermDiag (s4PizzaRep 4) (s4PizzaRep 4) ∧
    table5Rep 52 = concatPermDiag (s4PizzaRep 5) (s4PizzaRep 5) ∧
    (∀ r : Fin 168, (∃ p : Equiv.Perm (Fin 4), table5Rep r = concatPermDiag p p) ↔
      r ∈ ({0, 4, 24, 28, 48, 52} : Finset (Fin 168))) ∧
    (∀ r : Fin 168, (r.val % 24 = 0 ∨ r.val % 24 = 4) ↔
      r ∈ ({0, 4, 24, 28, 48, 52, 72, 76, 96, 100, 120, 124, 144, 148} : Finset (Fin 168))) ∧
    (({0, 4, 24, 28, 48, 52, 72, 76, 96, 100, 120, 124, 144, 148} : Finset (Fin 168)).card =
      14) ∧
    (∀ r : Fin 168, 72 ≤ r.val → 4 ≤ (table5Rep r 1).val) := by
  have hrow (r : Fin 168) :=
    checkRowHighlights_of_mem checkAllRowsHighlights_ok r.val (table5_raw_checks.1.symm ▸ r.isLt)
  simp only [Nat.zero_add] at hrow
  have hdiag (r : Fin 168) : (∃ p : Equiv.Perm (Fin 4), table5Rep r = concatPermDiag p p) ↔
      r ∈ ({0, 4, 24, 28, 48, 52} : Finset (Fin 168)) := by
    have hr := hrow r
    simp only [checkRowHighlights, Bool.and_eq_true, beq_iff_eq] at hr
    have heq := hr.2
    have hmem : r ∈ ({0, 4, 24, 28, 48, 52} : Finset (Fin 168)) ↔
        (∃ x ∈ hi6List, x.val = r.val) := by
      simp only [hi6List, Finset.mem_insert, Finset.mem_singleton, List.mem_cons,
        List.not_mem_nil, or_false]
      exact ⟨fun hr' ↦ ⟨r, hr', rfl⟩, fun ⟨x, hx, hxr⟩ ↦ by rwa [← Fin.ext hxr]⟩
    constructor
    · rintro ⟨p, hp⟩; rw [hmem]
      have ha : ((List.finRange 4).all fun i ↦
          ((table5RawRows.getD r.val []).getD (i.val + 4) 0).val ==
            ((table5RawRows.getD r.val []).getD i.val 0).val + 4) = true := by
        rw [List.all_eq_true]; intro i _; rw [beq_iff_eq]
        have h0 := congrArg (fun π : Equiv.Perm (Fin 8) ↦
          π (finProdFinEquiv ((0 : Fin 2), i))) hp
        have h1 := congrArg (fun π : Equiv.Perm (Fin 8) ↦
          π (finProdFinEquiv ((1 : Fin 2), i))) hp
        rw [concatPermDiag_apply] at h0 h1
        simp only [table5Rep_apply, ↓reduceIte, one_ne_zero] at h0 h1
        have hv0 := congrArg Fin.val h0
        have hv1 := congrArg Fin.val h1
        simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one] at hv0 hv1
        have he0 : (⟨i.val, by omega⟩ : Fin 8) = ⟨i.val + 4 * 0, by omega⟩ :=
          Fin.ext rfl
        have he1 : (⟨i.val + 4, by omega⟩ : Fin 8) = ⟨i.val + 4 * 1, by omega⟩ :=
          Fin.ext rfl
        change (table5Digit r ⟨i.val + 4, by omega⟩).val =
          (table5Digit r ⟨i.val, by omega⟩).val + 4
        rw [he0, hv0, he1, hv1]
      rcases List.any_eq_true.mp (heq.trans ha) with ⟨x, hx, hxr⟩
      exact ⟨x, hx, beq_iff_eq.mp hxr⟩
    · intro hrm
      rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hrm :
        r = 0 ∨ r = 4 ∨ r = 24 ∨ r = 28 ∨ r = 48 ∨ r = 52) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨s4PizzaRep 0, table5Rep_eq_diag 0 0 (by decide)⟩
      · exact ⟨s4PizzaRep 1, table5Rep_eq_diag 4 1 (by decide)⟩
      · exact ⟨s4PizzaRep 2, table5Rep_eq_diag 24 2 (by decide)⟩
      · exact ⟨s4PizzaRep 3, table5Rep_eq_diag 28 3 (by decide)⟩
      · exact ⟨s4PizzaRep 4, table5Rep_eq_diag 48 4 (by decide)⟩
      · exact ⟨s4PizzaRep 5, table5Rep_eq_diag 52 5 (by decide)⟩
  refine ⟨table5Rep_eq_diag 0 0 (by decide), table5Rep_eq_diag 4 1 (by decide),
    table5Rep_eq_diag 24 2 (by decide), table5Rep_eq_diag 28 3 (by decide),
    table5Rep_eq_diag 48 4 (by decide), table5Rep_eq_diag 52 5 (by decide),
    hdiag, fun r ↦ ?_, by decide, fun r hr ↦ ?_⟩
  · have hrc := hrow r
    simp only [checkRowHighlights, Bool.and_eq_true] at hrc
    have hhi : (r.val % 24 = 0 ∨ r.val % 24 = 4) ↔
        (∃ x ∈ hi14List, x.val = r.val) := by
      have heq := Bool.eq_iff_iff.mp (beq_iff_eq.mp hrc.1.1)
      simpa only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] using heq
    have hmem : r ∈ ({0, 4, 24, 28, 48, 52, 72, 76, 96, 100, 120, 124, 144, 148} :
        Finset (Fin 168)) ↔ (∃ x ∈ hi14List, x.val = r.val) := by
      simp only [hi14List, Finset.mem_insert, Finset.mem_singleton, List.mem_cons,
        List.not_mem_nil, or_false]
      exact ⟨fun hr' ↦ ⟨r, hr', rfl⟩, fun ⟨x, hx, hxr⟩ ↦ by rwa [← Fin.ext hxr]⟩
    exact hhi.trans hmem.symm
  · have hrc := hrow r
    simp only [checkRowHighlights, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hrc
    rcases hrc.1.2 with hlt | hge
    · exact absurd hlt (not_lt_of_ge hr)
    · exact hge

end Papers.arxiv_2304_09830
