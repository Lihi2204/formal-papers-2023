module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agastya Goel, Simon Rubinstein-Salzedo,
   "RSK-complete Cycle Decompositions", arXiv:2301.07216, https://arxiv.org/abs/2301.07216.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_07216.PathSplice

/-!
# RSK-Completeness of Cyclic Permutations (Section 3)

This module formalizes Section 3 (`sec:cyclic`) of Agastya Goel and Simon Rubinstein-Salzedo,
*RSK-complete Cycle Decompositions* (`arXiv:2301.07216`):

1. **Hook-shape cyclic base case `B(m, n)` (Definition 3.5, Lemma 3.6 & Lemma 3.7)**:
   `hookCyclicWord` and `hookCyclicPerm` (`1 < m < n`), proved cyclic with RSK shape `(m, 1^{n-m})`.
2. **Two-column cyclic base case `B'(m, n)` (Definition 3.8, Lemma 3.9 & Lemma 3.10)**:
   `twoColCyclicWord` and `twoColCyclicPerm` (`1 < m ≤ n / 2`), proved cyclic with RSK shape
   `(2^m, 1^{n-2m})`.
3. **RSK-completeness of cyclic permutations (Theorem 3.1 `Cyclic Theorem`)**:
   `exists_isCyclicPerm_rskShape_eq` and `isRSKCompleteCycleType_indiscrete`, proving that every
   partition of `n` other than `(n)` and `(1^n)` is the RSK shape of a cyclic permutation in
   `Equiv.Perm (Fin n)`.

## Main declarations

* `Papers.arxiv_2301_07216.hookCyclicWord`, `Papers.arxiv_2301_07216.hookCyclicPerm`,
  `Papers.arxiv_2301_07216.isCyclicPerm_hookCyclicPerm`,
  `Papers.arxiv_2301_07216.rskShape_hookCyclicPerm`.
* `Papers.arxiv_2301_07216.twoColCyclicWord`, `Papers.arxiv_2301_07216.twoColCyclicPerm`,
  `Papers.arxiv_2301_07216.isCyclicPerm_twoColCyclicPerm`,
  `Papers.arxiv_2301_07216.rskShape_twoColCyclicPerm`.
* `Papers.arxiv_2301_07216.exists_isCyclicPerm_addCols`,
  `Papers.arxiv_2301_07216.exists_isCyclicPerm_rskShape_eq`,
  `Papers.arxiv_2301_07216.isRSKCompleteCycleType_indiscrete`.

## Source correspondence

Source file: `main.tex` (`arXiv:2301.07216`, `sec:cyclic`)

* Definition 3.5 (`B(m, n)`), Lemma 3.6, and Lemma 3.7 (`Base Case Validity`):
  `hookCyclicWord`, `hookCyclicPerm`, `isCyclicPerm_hookCyclicPerm`, `rskShape_hookCyclicPerm`,
  `hookCyclic_five_seven_example`.
* Definition 3.8 (`B'(m, n)`), Lemma 3.9, and Lemma 3.10 (`Base Case 2 Validity`):
  `twoColCyclicWord`, `twoColCyclicPerm`, `isCyclicPerm_twoColCyclicPerm`,
  `rskShape_twoColCyclicPerm`, `twoColCyclic_three_seven_example`.
* Theorem 3.1 (`Cyclic Theorem`): `exists_isCyclicPerm_rskShape_eq`,
  `isRSKCompleteCycleType_indiscrete`.

## Formalization Notes

None in Section 3.
-/

public section

open scoped List Finset

namespace Papers.arxiv_2301_07216

open List Equiv.Perm YoungDiagram TauCeti

/-! ### Hook-shape cyclic base case `B(m, n)` -/

/-- The 1-indexed one-line word of `B(m, n)` for `1 < m < n`:
`(2, 3, …, m - 1) ⊕ (⌊(n + m) / 2⌋) ⊕ I^{m-1}(L(n - m + 1)) ⊕ (1)`. -/
def hookCyclicWord (m n : ℕ) : List ℕ :=
  List.range' 2 (m - 2) ++ [(n + m) / 2] ++ shiftSeq (m - 1) (descGapSeq (n - m + 1)) ++ [1]

/-- Explicit concatenation formula for `hookCyclicWord`. -/
theorem hookCyclicWord_def (m n : ℕ) : hookCyclicWord m n =
    List.range' 2 (m - 2) ++ [(n + m) / 2] ++
      shiftSeq (m - 1) (descGapSeq (n - m + 1)) ++ [1] := by rfl

@[simp, grind =] theorem length_hookCyclicWord {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    (hookCyclicWord m n).length = n := by
  simp [hookCyclicWord, length_descGapSeq (n - m + 1) (by omega)]; omega

/-- For `2 ≤ m < n`, `hookCyclicWord m n` is a permutation of `[1, …, n]`. -/
theorem hookCyclicWord_perm_range' {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    (hookCyclicWord m n).Perm (List.range' 1 n) := by
  have hmid : (m - 1) + (n - m + 1 + 1) / 2 = (n + m) / 2 := by omega
  have hhi : (((n + m) / 2) :: shiftSeq (m - 1) (descGapSeq (n - m + 1))).Perm
      (List.range' m (n - m + 1)) := by
    have hmap := (cons_descGapSeq_perm_range' (n := n - m + 1) (by omega)).map (· + (m - 1))
    have hr : (List.range' 1 (n - m + 1)).map (· + (m - 1)) = List.range' m (n - m + 1) :=
      List.ext_getElem (by simp) fun i _ _ ↦ by simp; omega
    have hcons : ((n - m + 1 + 1) / 2 + (m - 1)) = (n + m) / 2 := by omega
    simpa only [shiftSeq_def, List.map_cons, hr, hcons] using hmap
  have hlo : (1 :: List.range' 2 (m - 2)).Perm (List.range' 1 (m - 1)) := by
    rw [show m - 1 = (m - 2) + 1 by omega, List.range'_succ]
  have h1 : (hookCyclicWord m n).Perm
      ((1 :: List.range' 2 (m - 2)) ++
        (((n + m) / 2) :: shiftSeq (m - 1) (descGapSeq (n - m + 1)))) := by
    rw [hookCyclicWord_def]
    refine (List.perm_append_comm (l₁ := List.range' 2 (m - 2) ++ [(n + m) / 2] ++
      shiftSeq (m - 1) (descGapSeq (n - m + 1))) (l₂ := [1])).trans ?_
    simp only [List.cons_append, List.nil_append, List.append_assoc]
    exact List.Perm.refl _
  have hrange : List.range' 1 n = List.range' 1 (m - 1) ++ List.range' m (n - m + 1) := by
    have h1' : List.range' 1 n = List.range' 1 ((m - 1) + (n - m + 1)) := by congr 1; omega
    rw [h1', ← List.range'_append]
    congr 2; omega
  rw [hrange]
  exact h1.trans (hlo.append hhi)

/-- Bundled cyclic hook permutation `B(m, n) : Equiv.Perm (Fin n)` for `2 ≤ m < n`. -/
def hookCyclicPerm {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n) : Equiv.Perm (Fin n) :=
  ofOneLineWord (hookCyclicWord m n) (hookCyclicWord_perm_range' hm hmn)

@[simp] theorem oneLineWord_hookCyclicPerm {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    oneLineWord (hookCyclicPerm hm hmn) = hookCyclicWord m n :=
  oneLineWord_ofOneLineWord _ _

/-- **Base Case Validity (cyclicity)**: `hookCyclicPerm hm hmn` is cyclic. -/
theorem isCyclicPerm_hookCyclicPerm {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    IsCyclicPerm (hookCyclicPerm hm hmn) := by
  let f : Fin n → Fin n := fun i ↦
    if h1 : i.val ≤ m - 2 then i
    else if h2 : i.val ≤ n - 2 then
      ⟨(m - 1) + descGapPathIdx (n - m + 1) (i.val - (m - 1)), by
        have := descGapPathIdx_lt (n := n - m + 1) (by omega)
          (by omega : i.val - (m - 1) < n - m + 1 - 1)
        omega⟩
    else ⟨n - 1, by omega⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    split_ifs at hab with ha1 ha2 hb1 hb2 hb1 hb2
    · exact hab
    · have hval := congrArg Fin.val hab; dsimp only at hval
      have := descGapPathIdx_lt (n := n - m + 1) (by omega)
        (by omega : b.val - (m - 1) < n - m + 1 - 1)
      omega
    · have hval := congrArg Fin.val hab; dsimp only at hval; omega
    · have hval := congrArg Fin.val hab; dsimp only at hval
      have := descGapPathIdx_lt (n := n - m + 1) (by omega)
        (by omega : a.val - (m - 1) < n - m + 1 - 1)
      omega
    · have hval : descGapPathIdx (n - m + 1) (a.val - (m - 1)) =
          descGapPathIdx (n - m + 1) (b.val - (m - 1)) := by
        have := congrArg Fin.val hab; dsimp only at this; omega
      have hidx : (⟨a.val - (m - 1), by omega⟩ : Fin (n - m + 1 - 1)) =
          ⟨b.val - (m - 1), by omega⟩ :=
        descGapPathIdx_injective (n := n - m + 1) (by omega) (Fin.ext (by dsimp only; exact hval))
      have := congrArg Fin.val hidx; dsimp only at this; exact Fin.ext (by omega)
    · have hval := congrArg Fin.val hab; dsimp only at hval
      have := descGapPathIdx_lt (n := n - m + 1) (by omega)
        (by omega : a.val - (m - 1) < n - m + 1 - 1)
      omega
    · have hval := congrArg Fin.val hab; dsimp only at hval; omega
    · have hval := congrArg Fin.val hab; dsimp only at hval
      have := descGapPathIdx_lt (n := n - m + 1) (by omega)
        (by omega : b.val - (m - 1) < n - m + 1 - 1)
      omega
    · exact Fin.ext (by have := a.isLt; have := b.isLt; omega)
  let v : Equiv.Perm (Fin n) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩)
  refine isCyclicPerm_of_fin_cycle (by omega) (v := v) (fun i hi ↦ ?_) ?_
  · apply Fin.ext
    have hvi : v ⟨i, by omega⟩ = f ⟨i, by omega⟩ := rfl
    have hvi1 : v ⟨i + 1, hi⟩ = f ⟨i + 1, hi⟩ := rfl
    rw [hvi, hvi1]
    by_cases hi1 : i ≤ m - 2
    · simp only [f, hi1, ↓reduceDIte]
      have hval := val_ofOneLineWord (hookCyclicWord m n)
        (hookCyclicWord_perm_range' hm hmn) ⟨i, by omega⟩
      dsimp only [hookCyclicPerm]; rw [hval]
      by_cases hi1' : i + 1 ≤ m - 2
      · simp only [hi1', ↓reduceDIte]
        have hget : (hookCyclicWord m n)[i]'(by rw [length_hookCyclicWord hm hmn]; omega) =
            i + 2 := by
          calc (hookCyclicWord m n)[i]'(by rw [length_hookCyclicWord hm hmn]; omega)
              = (((List.range' 2 (m - 2) ++ [(n + m) / 2]) ++
                  shiftSeq (m - 1) (descGapSeq (n - m + 1))) ++ [1])[i]'(by
                    rw [← hookCyclicWord_def, length_hookCyclicWord hm hmn]; omega) := rfl
            _ = ((List.range' 2 (m - 2) ++ [(n + m) / 2]) ++
                  shiftSeq (m - 1) (descGapSeq (n - m + 1)))[i]'(by
                    simp [length_descGapSeq (n - m + 1) (by omega)]; omega) :=
                List.getElem_append_left _
            _ = (List.range' 2 (m - 2) ++ [(n + m) / 2])[i]'(by simp; omega) :=
                List.getElem_append_left _
            _ = (List.range' 2 (m - 2))[i]'(by simp; omega) :=
                List.getElem_append_left _
            _ = i + 2 := by rw [List.getElem_range']; omega
        rw [hget]; omega
      · have heq_m2 : i = m - 2 := by omega
        have hget : (hookCyclicWord m n)[i]'(by rw [length_hookCyclicWord hm hmn]; omega) =
            (n + m) / 2 := by
          have hcongr : (hookCyclicWord m n)[i]'(by rw [length_hookCyclicWord hm hmn]; omega) =
              (hookCyclicWord m n)[m - 2]'(by rw [length_hookCyclicWord hm hmn]; omega) := by
            congr 1
          rw [hcongr]
          calc (hookCyclicWord m n)[m - 2]'(by rw [length_hookCyclicWord hm hmn]; omega)
              = (((List.range' 2 (m - 2) ++ [(n + m) / 2]) ++
                  shiftSeq (m - 1) (descGapSeq (n - m + 1))) ++ [1])[m - 2]'(by
                    rw [← hookCyclicWord_def, length_hookCyclicWord hm hmn]; omega) := rfl
            _ = ((List.range' 2 (m - 2) ++ [(n + m) / 2]) ++
                  shiftSeq (m - 1) (descGapSeq (n - m + 1)))[m - 2]'(by
                    simp [length_descGapSeq (n - m + 1) (by omega)]) :=
                List.getElem_append_left _
            _ = (List.range' 2 (m - 2) ++ [(n + m) / 2])[m - 2]'(by simp) :=
                List.getElem_append_left _
            _ = [(n + m) / 2][m - 2 - (List.range' 2 (m - 2)).length]'(by simp) :=
                List.getElem_append_right (by simp)
            _ = (n + m) / 2 := by simp
        rw [dite_eq_right (fun h ↦ absurd h hi1'), dite_eq_left (by omega : i + 1 ≤ n - 2), hget]
        dsimp only
        rw [show i + 1 - (m - 1) = 0 by omega, descGapPathIdx_zero (n := n - m + 1) (by omega)]
        omega
    · simp only [f, hi1, show i ≤ n - 2 by omega, show ¬ i + 1 ≤ m - 2 by omega, ↓reduceDIte]
      have hlt_n : (m - 1) + descGapPathIdx (n - m + 1) (i - (m - 1)) < n := by
        have := descGapPathIdx_lt (n := n - m + 1) (by omega)
          (by omega : i - (m - 1) < n - m + 1 - 1)
        omega
      have hval := val_ofOneLineWord (hookCyclicWord m n)
        (hookCyclicWord_perm_range' hm hmn)
        ⟨(m - 1) + descGapPathIdx (n - m + 1) (i - (m - 1)), hlt_n⟩
      dsimp only [hookCyclicPerm]; rw [hval]
      set j := descGapPathIdx (n - m + 1) (i - (m - 1))
      have hj_lt : j < n - m := by
        have := descGapPathIdx_lt (n := n - m + 1) (by omega)
          (by omega : i - (m - 1) < n - m + 1 - 1)
        omega
      have hget : (hookCyclicWord m n)[(m - 1) + j]'(
          by rw [length_hookCyclicWord hm hmn]; exact hlt_n) =
          (descGapSeq (n - m + 1))[j]'(by
            rw [length_descGapSeq (n - m + 1) (by omega)]; omega) + (m - 1) := by
        calc (hookCyclicWord m n)[(m - 1) + j]'(by rw [length_hookCyclicWord hm hmn]; exact hlt_n)
            = (((List.range' 2 (m - 2) ++ [(n + m) / 2]) ++
                shiftSeq (m - 1) (descGapSeq (n - m + 1))) ++ [1])[(m - 1) + j]'(by
                  rw [← hookCyclicWord_def, length_hookCyclicWord hm hmn]; exact hlt_n) := rfl
          _ = ((List.range' 2 (m - 2) ++ [(n + m) / 2]) ++
                shiftSeq (m - 1) (descGapSeq (n - m + 1)))[(m - 1) + j]'(by
                  simp [length_descGapSeq (n - m + 1) (by omega)]; omega) :=
              List.getElem_append_left _
          _ = (shiftSeq (m - 1) (descGapSeq (n - m + 1)))[(m - 1) + j -
                (List.range' 2 (m - 2) ++ [(n + m) / 2]).length]'(by
                  simp [length_descGapSeq (n - m + 1) (by omega)]; omega) :=
              List.getElem_append_right (by simp; omega)
          _ = (descGapSeq (n - m + 1))[j]'(by
                rw [length_descGapSeq (n - m + 1) (by omega)]; omega) + (m - 1) := by
              rw [getElem_shiftSeq]
              congr 2; simp; omega
      rw [hget]
      by_cases hi2' : i + 1 ≤ n - 2
      · simp only [hi2', ↓reduceDIte]
        dsimp only [j]
        rw [descGapSeq_step (n := n - m + 1) (by omega)
          (by omega : i - (m - 1) + 1 < n - m + 1 - 1)]
        have hsub : i + 1 - (m - 1) = i - (m - 1) + 1 := by omega
        rw [hsub]; omega
      · have heq_n2 : i = n - 2 := by omega
        simp only [hi2', ↓reduceDIte]
        have hj0 : j = 0 := by
          dsimp only [j]
          rw [heq_n2, show n - 2 - (m - 1) = n - m + 1 - 2 by omega,
            descGapPathIdx_last (n := n - m + 1) (by omega)]
        have hget0 : (descGapSeq (n - m + 1))[j]'(by
            rw [length_descGapSeq (n - m + 1) (by omega)]; omega) =
            (descGapSeq (n - m + 1))[0]'(by
              rw [length_descGapSeq (n - m + 1) (by omega)]; omega) := by congr 1
        rw [hget0, getElem_descGapSeq (by omega)
          (by rw [length_descGapSeq (n - m + 1) (by omega)]; omega),
          ite_eq_left (by omega : 0 < (n - m + 1) / 2)]
        omega
  · apply Fin.ext
    have hv_last : (v ⟨n - 1, by omega⟩).val = n - 1 := by
      simp only [v, Equiv.ofBijective_apply, f, show ¬ n - 1 ≤ m - 2 by omega,
        show ¬ n - 1 ≤ n - 2 by omega, ↓reduceDIte]
    have hv_zero : (v ⟨0, by omega⟩).val = 0 := by
      simp only [v, Equiv.ofBijective_apply, f, show 0 ≤ m - 2 by omega, ↓reduceDIte]
    have harg : v ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ := Fin.ext hv_last
    rw [harg, hv_zero]
    have hval := val_ofOneLineWord (hookCyclicWord m n)
      (hookCyclicWord_perm_range' hm hmn) ⟨n - 1, by omega⟩
    have hget : (hookCyclicWord m n)[n - 1]'(by rw [length_hookCyclicWord hm hmn]; omega) = 1 := by
      calc (hookCyclicWord m n)[n - 1]'(by rw [length_hookCyclicWord hm hmn]; omega)
          = (((List.range' 2 (m - 2) ++ [(n + m) / 2]) ++
              shiftSeq (m - 1) (descGapSeq (n - m + 1))) ++ [1])[n - 1]'(by
                rw [← hookCyclicWord_def, length_hookCyclicWord hm hmn]; omega) := rfl
        _ = [1][n - 1 - ((List.range' 2 (m - 2) ++ [(n + m) / 2]) ++
              shiftSeq (m - 1) (descGapSeq (n - m + 1))).length]'(by
                simp [length_descGapSeq (n - m + 1) (by omega)]; omega) :=
            List.getElem_append_right (by simp [length_descGapSeq (n - m + 1) (by omega)]; omega)
        _ = 1 := by simp
    dsimp only [hookCyclicPerm]; rw [hval, hget]

/-- Helper bounding the length of a `SortedLT` sublist of a `SortedGT` list by `1`. -/
theorem length_le_one_of_sublist_of_sortedGT_of_sortedLT {l s : List ℕ}
    (hl : l.SortedGT) (hs : s <+ l) (hsort : s.SortedLT) : s.length ≤ 1 := by
  rcases s with _ | ⟨a, _ | ⟨b, s⟩⟩
  · simp
  · simp
  · exfalso
    have hab : a < b := (List.sortedLT_cons.mp hsort).1 b List.mem_cons_self
    have hba : b < a := (List.sortedGT_cons.mp (hl.pairwise.sublist hs).sortedGT).1 b
      List.mem_cons_self
    omega

/-- Helper bounding the length of a `SortedGT` sublist of a `SortedLT` list by `1`. -/
theorem length_le_one_of_sublist_of_sortedLT_of_sortedGT {l s : List ℕ}
    (hl : l.SortedLT) (hs : s <+ l) (hsort : s.SortedGT) : s.length ≤ 1 := by
  rcases s with _ | ⟨a, _ | ⟨b, s⟩⟩
  · simp
  · simp
  · exfalso
    have hab : a < b := (List.sortedLT_cons.mp (hl.pairwise.sublist hs).sortedLT).1 b
      List.mem_cons_self
    have hba : b < a := (List.sortedGT_cons.mp hsort).1 b List.mem_cons_self
    omega

/-- **Base Case Validity (RSK shape)**:
`rskShape (hookCyclicPerm hm hmn) = hookPartition m n (by omega) hmn.le`. -/
theorem rskShape_hookCyclicPerm {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    rskShape (hookCyclicPerm hm hmn) = hookPartition m n (by omega) hmn.le := by
  let pref := List.range' 2 (m - 2) ++ [(n + m) / 2, n]
  let suff := (shiftSeq (m - 1) (descGapSeq (n - m + 1))).drop 1 ++ [1]
  have hdesc_len : (descGapSeq (n - m + 1)).length = n - m := by
    rw [length_descGapSeq (n - m + 1) (by omega)]; omega
  have hdesc_cons : descGapSeq (n - m + 1) = (n - m + 1) :: (descGapSeq (n - m + 1)).drop 1 := by
    cases hd : descGapSeq (n - m + 1) with
    | nil => rw [hd] at hdesc_len; simp at hdesc_len; omega
    | cons a tl =>
      have ha : a = (descGapSeq (n - m + 1))[0]'(by omega) := by simp [hd]
      rw [getElem_descGapSeq (by omega) (by omega),
        ite_eq_left (by omega : 0 < (n - m + 1) / 2)] at ha
      simp [ha]
  have hsplit : hookCyclicWord m n = pref ++ suff := by
    dsimp only [hookCyclicWord, pref, suff]
    have hshift_cons : shiftSeq (m - 1) (descGapSeq (n - m + 1)) =
        n :: (shiftSeq (m - 1) (descGapSeq (n - m + 1))).drop 1 := by
      conv_lhs => rw [hdesc_cons, shiftSeq_cons, show n - m + 1 + (m - 1) = n by omega]
      conv_rhs => rw [hdesc_cons, shiftSeq_cons]
      rfl
    rw [hshift_cons]
    simp [List.append_assoc]
  have hpref_len : pref.length = m := by simp [pref]; omega
  have hsuff_len : suff.length = n - m := by
    simp [suff, hdesc_len]; omega
  have hpref_lt : pref.SortedLT := by
    dsimp only [pref]
    rw [List.sortedLT_append]
    refine ⟨(List.pairwise_iff_getElem.mpr fun i j _ _ hij ↦ by simp; omega).sortedLT,
      List.sortedLT_cons.mpr ⟨fun x hx ↦ by rw [List.mem_singleton.mp hx]; omega,
        List.sortedLT_cons.mpr ⟨by simp, List.sortedLT_nil⟩⟩, fun a ha b hb ↦ ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_range'.mp ha
    rcases List.mem_cons.mp hb with rfl | hb
    · omega
    · rw [List.mem_singleton.mp hb]; omega
  have hshift_gt : (shiftSeq (m - 1) (descGapSeq (n - m + 1))).SortedGT := by
    rw [shiftSeq_def, List.sortedGT_iff_pairwise, List.pairwise_map]
    exact (sortedGT_descGapSeq (n - m + 1)).pairwise.imp fun h ↦ Nat.add_lt_add_right h (m - 1)
  have hshift_cons : shiftSeq (m - 1) (descGapSeq (n - m + 1)) =
      n :: (shiftSeq (m - 1) (descGapSeq (n - m + 1))).drop 1 := by
    conv_lhs => rw [hdesc_cons, shiftSeq_cons, show n - m + 1 + (m - 1) = n by omega]
    conv_rhs => rw [hdesc_cons, shiftSeq_cons]
    rfl
  have hsuff_gt : suff.SortedGT := by
    dsimp only [suff]
    have hgt1 : ((shiftSeq (m - 1) (descGapSeq (n - m + 1))).drop 1).SortedGT :=
      (hshift_gt.pairwise.sublist (List.drop_sublist 1 _)).sortedGT
    rw [List.sortedGT_append]
    refine ⟨hgt1, List.sortedGT_cons.mpr ⟨by simp, List.sortedGT_nil⟩, fun a ha b hb ↦ ?_⟩
    rw [List.mem_singleton.mp hb]
    have ha' := List.mem_of_mem_drop ha
    obtain ⟨y, hy, rfl⟩ := mem_shiftSeq_iff.mp ha'
    have := (mem_descGapSeq_bounds (by omega) hy).1; omega
  have hrow : (ofPartition (rskShape (hookCyclicPerm hm hmn))).rowLen 0 = m := by
    apply le_antisymm
    · obtain ⟨s, hs, hsort, hlen_s⟩ :=
        (exists_sortedLT_sublist_oneLineWord_iff (hookCyclicPerm hm hmn)
          ((ofPartition (rskShape (hookCyclicPerm hm hmn))).rowLen 0)).mpr le_rfl
      rw [oneLineWord_hookCyclicPerm, hsplit] at hs
      obtain ⟨s₁, s₂, rfl, hs₁, hs₂⟩ := List.sublist_append_iff.mp hs
      obtain ⟨h1, h2, _⟩ := List.sortedLT_append.mp hsort
      have hl₁ : s₁.length ≤ m := hpref_len ▸ hs₁.length_le
      have hl₂ : s₂.length ≤ 1 := length_le_one_of_sublist_of_sortedGT_of_sortedLT hsuff_gt hs₂ h2
      have hlen_s' : s₁.length + s₂.length =
          (ofPartition (rskShape (hookCyclicPerm hm hmn))).rowLen 0 := by
        simpa [List.length_append] using hlen_s
      by_cases hs₂_nil : s₂ = []
      · rw [hs₂_nil] at hlen_s'; simp only [List.length_nil, add_zero] at hlen_s'; omega
      · obtain ⟨b, s₂', rfl⟩ := List.exists_cons_of_ne_nil hs₂_nil
        have hs₂'_nil : s₂' = [] := by
          simp only [List.length_cons] at hl₂; exact List.length_eq_zero_iff.mp (by omega)
        subst hs₂'_nil
        have hb_mem : b ∈ suff := hs₂.subset List.mem_cons_self
        have hb_lt_n : b < n := by
          simp only [suff, List.mem_append, List.mem_singleton] at hb_mem
          rcases hb_mem with hb_drop | rfl
          · have hlt_all : ∀ x ∈ (shiftSeq (m - 1) (descGapSeq (n - m + 1))).drop 1, x < n :=
              (List.sortedGT_cons.mp (hshift_cons ▸ hshift_gt)).1
            exact hlt_all b hb_drop
          · omega
        have hn_notMem_s₁ : n ∉ s₁ := fun hn_in ↦ by
          have hnb : n < b := (List.sortedLT_append.mp hsort).2.2 n hn_in b List.mem_cons_self
          omega
        have hs₁_sub : s₁ <+ List.range' 2 (m - 2) ++ [(n + m) / 2] := by
          have hs₁' : s₁ <+ (List.range' 2 (m - 2) ++ [(n + m) / 2]) ++ [n] := by
            simpa [pref, List.append_assoc] using hs₁
          obtain ⟨u₁, u₂, rfl, hu₁, hu₂⟩ := List.sublist_append_iff.mp hs₁'
          have hu₂_nil : u₂ = [] := by
            rcases u₂ with _ | ⟨x, xs⟩
            · rfl
            · have hx := List.mem_singleton.mp (hu₂.subset List.mem_cons_self)
              subst hx
              exact absurd (List.mem_append_right _ List.mem_cons_self) hn_notMem_s₁
          simpa [hu₂_nil] using hu₁
        have hs₁_le : s₁.length ≤ m - 1 := by
          have := hs₁_sub.length_le; simp at this; omega
        simp only [List.length_singleton] at hlen_s'; omega
    · rw [← exists_sortedLT_sublist_oneLineWord_iff, oneLineWord_hookCyclicPerm, hsplit]
      exact ⟨pref, List.sublist_append_left pref suff, hpref_lt, hpref_len⟩
  have hcol : (ofPartition (rskShape (hookCyclicPerm hm hmn))).colLen 0 = n - m + 1 := by
    apply le_antisymm
    · obtain ⟨s, hs, hsort, hlen_s⟩ :=
        (exists_sortedGT_sublist_oneLineWord_iff (hookCyclicPerm hm hmn)
          ((ofPartition (rskShape (hookCyclicPerm hm hmn))).colLen 0)).mpr le_rfl
      rw [oneLineWord_hookCyclicPerm, hsplit] at hs
      obtain ⟨s₁, s₂, rfl, hs₁, hs₂⟩ := List.sublist_append_iff.mp hs
      obtain ⟨h1, h2, _⟩ := List.sortedGT_append.mp hsort
      have hl₁ : s₁.length ≤ 1 := length_le_one_of_sublist_of_sortedLT_of_sortedGT hpref_lt hs₁ h1
      have hl₂ : s₂.length ≤ n - m := hsuff_len ▸ hs₂.length_le
      rw [List.length_append] at hlen_s; omega
    · rw [← exists_sortedGT_sublist_oneLineWord_iff, oneLineWord_hookCyclicPerm, hsplit]
      have hn_in_pref : [n] <+ pref :=
        List.singleton_sublist.mpr (by simp [pref])
      have hnsuff_gt : (n :: suff).SortedGT := by
        rw [List.sortedGT_cons]
        refine ⟨fun x hx ↦ ?_, hsuff_gt⟩
        simp only [suff, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx_drop | rfl
        · exact (List.sortedGT_cons.mp (hshift_cons ▸ hshift_gt)).1 x hx_drop
        · omega
      refine ⟨n :: suff, hn_in_pref.append (List.Sublist.refl suff), hnsuff_gt, by simp [hsuff_len]⟩
  exact eq_hookPartition_of_rowLen_zero_of_colLen_zero (by omega) hmn.le hrow hcol

/-- Concrete benchmark on `B(5, 7)`: cyclic with one-line word `[2, 3, 4, 6, 7, 5, 1]`. -/
theorem hookCyclic_five_seven_example :
    hookCyclicWord 5 7 = [2, 3, 4, 6, 7, 5, 1] ∧
      IsCyclicPerm (hookCyclicPerm (by decide : 2 ≤ 5) (by decide : 5 < 7)) :=
  ⟨by rw [hookCyclicWord_def, shiftSeq_def, descGapSeq_def]; decide,
    isCyclicPerm_hookCyclicPerm (by decide) (by decide)⟩

/-! ### Two-column cyclic base case `B'(m, n)` -/

/-- The 1-indexed one-line word of `B'(m, n)` for `1 < m ≤ n / 2`:
`(⌈(n + m) / 2⌉) ⊕ I(L(m - 1)) ⊕ (1) ⊕ I^m(L(n - m)) ⊕ (⌊m / 2⌋ + 1)`. -/
def twoColCyclicWord (m n : ℕ) : List ℕ :=
  [(n + m + 1) / 2] ++ shiftSeq 1 (descGapSeq (m - 1)) ++ [1] ++
    shiftSeq m (descGapSeq (n - m)) ++ [m / 2 + 1]

/-- Explicit concatenation formula for `twoColCyclicWord`. -/
theorem twoColCyclicWord_def (m n : ℕ) : twoColCyclicWord m n =
    [(n + m + 1) / 2] ++ shiftSeq 1 (descGapSeq (m - 1)) ++ [1] ++
      shiftSeq m (descGapSeq (n - m)) ++ [m / 2 + 1] := by rfl

@[simp, grind =] theorem length_twoColCyclicWord {m n : ℕ} (hm : 2 ≤ m) (h2m : 2 * m ≤ n) :
    (twoColCyclicWord m n).length = n := by
  simp [twoColCyclicWord, length_descGapSeq (m - 1) (by omega),
    length_descGapSeq (n - m) (by omega)]; omega

/-- For `2 ≤ m` and `2 * m ≤ n`, `twoColCyclicWord m n` is a permutation of `[1, …, n]`. -/
theorem twoColCyclicWord_perm_range' {m n : ℕ} (hm : 2 ≤ m) (h2m : 2 * m ≤ n) :
    (twoColCyclicWord m n).Perm (List.range' 1 n) := by
  have hlo : (1 :: shiftSeq 1 (descGapSeq (m - 1)) ++ [m / 2 + 1]).Perm (List.range' 1 m) := by
    have hmap := (cons_descGapSeq_perm_range' (n := m - 1) (by omega)).map (· + 1)
    have hr : (List.range' 1 (m - 1)).map (· + 1) = List.range' 2 (m - 1) :=
      List.ext_getElem (by simp) fun i _ _ ↦ by simp; omega
    have hmid : (m - 1 + 1) / 2 + 1 = m / 2 + 1 := by omega
    have hmap' : ((m / 2 + 1) :: shiftSeq 1 (descGapSeq (m - 1))).Perm (List.range' 2 (m - 1)) := by
      simpa only [shiftSeq_def, List.map_cons, hr, hmid] using hmap
    have hcons1 : List.range' 1 m = 1 :: List.range' 2 (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, List.range'_succ]
    rw [hcons1, List.cons_append]
    exact List.Perm.cons 1 (List.perm_append_comm.trans hmap')
  have hhi : (((n + m + 1) / 2) :: shiftSeq m (descGapSeq (n - m))).Perm
      (List.range' (m + 1) (n - m)) := by
    have hmap := (cons_descGapSeq_perm_range' (n := n - m) (by omega)).map (· + m)
    have hr : (List.range' 1 (n - m)).map (· + m) = List.range' (m + 1) (n - m) :=
      List.ext_getElem (by simp) fun i _ _ ↦ by simp; omega
    have hmid : (n - m + 1) / 2 + m = (n + m + 1) / 2 := by omega
    simpa only [shiftSeq_def, List.map_cons, hr, hmid] using hmap
  have hsplit_word : (twoColCyclicWord m n).Perm
      ((1 :: shiftSeq 1 (descGapSeq (m - 1)) ++ [m / 2 + 1]) ++
        (((n + m + 1) / 2) :: shiftSeq m (descGapSeq (n - m)))) := by
    dsimp only [twoColCyclicWord]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    have h1 := List.perm_append_comm (l₁ := [(n + m + 1) / 2])
      (l₂ := shiftSeq 1 (descGapSeq (m - 1)) ++
        (1 :: (shiftSeq m (descGapSeq (n - m)) ++ [m / 2 + 1])))
    refine h1.trans ?_
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    refine List.perm_middle.trans (List.Perm.cons 1 (List.Perm.append_left _ ?_))
    exact List.perm_append_comm.trans
      (List.Perm.cons (m / 2 + 1) (List.perm_middle.symm))
  have hrange : List.range' 1 n = List.range' 1 m ++ List.range' (m + 1) (n - m) := by
    have h1' : List.range' 1 n = List.range' 1 (m + (n - m)) := by congr 1; omega
    rw [h1', ← List.range'_append]
    congr 2; omega
  rw [hrange]
  exact hsplit_word.trans (hlo.append hhi)

/-- Bundled cyclic two-column permutation `B'(m, n) : Equiv.Perm (Fin n)` for `2 ≤ m` and
`2 * m ≤ n`. -/
def twoColCyclicPerm {m n : ℕ} (hm : 2 ≤ m) (h2m : 2 * m ≤ n) : Equiv.Perm (Fin n) :=
  ofOneLineWord (twoColCyclicWord m n) (twoColCyclicWord_perm_range' hm h2m)

@[simp] theorem oneLineWord_twoColCyclicPerm {m n : ℕ} (hm : 2 ≤ m) (h2m : 2 * m ≤ n) :
    oneLineWord (twoColCyclicPerm hm h2m) = twoColCyclicWord m n :=
  oneLineWord_ofOneLineWord _ _

/-- **Base Case 2 Validity (cyclicity)**: `twoColCyclicPerm hm h2m` is cyclic. -/
theorem isCyclicPerm_twoColCyclicPerm {m n : ℕ} (hm : 2 ≤ m) (h2m : 2 * m ≤ n) :
    IsCyclicPerm (twoColCyclicPerm hm h2m) := by
  let f : Fin n → Fin n := fun i ↦
    if h1 : i.val + 2 < m then
      ⟨1 + descGapPathIdx (m - 1) i.val, by
        have := descGapPathIdx_lt (n := m - 1) (by omega) (by omega : i.val < m - 1 - 1); omega⟩
    else if h2 : i.val = m - 2 then ⟨m - 1, by omega⟩
    else if h3 : i.val = m - 1 then ⟨0, by omega⟩
    else if h4 : i.val ≤ n - 2 then
      ⟨m + descGapPathIdx (n - m) (i.val - m), by
        have := descGapPathIdx_lt (n := n - m) (by omega)
          (by omega : i.val - m < n - m - 1); omega⟩
    else ⟨n - 1, by omega⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    have hlt_a := a.isLt; have hlt_b := b.isLt
    dsimp only [f] at hab
    split_ifs at hab with ha1 ha2 ha3 ha4 hb1 hb2 hb3 hb4 hb1 hb2 hb3 hb4 hb1 hb2 hb3 hb4
      hb1 hb2 hb3 hb4 hb1 hb2 hb3 hb4
    all_goals try (have := congrArg Fin.val hab; dsimp only at this; omega)
    · have hval : descGapPathIdx (m - 1) a.val = descGapPathIdx (m - 1) b.val := by
        have := congrArg Fin.val hab; dsimp only at this; omega
      have hidx : (⟨a.val, by omega⟩ : Fin (m - 1 - 1)) = ⟨b.val, by omega⟩ :=
        descGapPathIdx_injective (n := m - 1) (by omega) (Fin.ext (by dsimp only; exact hval))
      have := congrArg Fin.val hidx; dsimp only at this; exact Fin.ext this
    · have := congrArg Fin.val hab; dsimp only at this
      have := descGapPathIdx_lt (n := m - 1) (by omega) (by omega : a.val < m - 1 - 1); omega
    · have := congrArg Fin.val hab; dsimp only at this
      have := descGapPathIdx_lt (n := m - 1) (by omega) (by omega : a.val < m - 1 - 1); omega
    · have := congrArg Fin.val hab; dsimp only at this
      have := descGapPathIdx_lt (n := m - 1) (by omega) (by omega : a.val < m - 1 - 1); omega
    · have := congrArg Fin.val hab; dsimp only at this
      have := descGapPathIdx_lt (n := m - 1) (by omega) (by omega : b.val < m - 1 - 1); omega
    · have := congrArg Fin.val hab; dsimp only at this
      have := descGapPathIdx_lt (n := m - 1) (by omega) (by omega : b.val < m - 1 - 1); omega
    · have hval : descGapPathIdx (n - m) (a.val - m) = descGapPathIdx (n - m) (b.val - m) := by
        have := congrArg Fin.val hab; dsimp only at this; omega
      have hidx : (⟨a.val - m, by omega⟩ : Fin (n - m - 1)) = ⟨b.val - m, by omega⟩ :=
        descGapPathIdx_injective (n := n - m) (by omega) (Fin.ext (by dsimp only; exact hval))
      have := congrArg Fin.val hidx; dsimp only at this; exact Fin.ext (by omega)
    · have := congrArg Fin.val hab; dsimp only at this
      have := descGapPathIdx_lt (n := n - m) (by omega) (by omega : a.val - m < n - m - 1); omega
    · have := congrArg Fin.val hab; dsimp only at this
      have := descGapPathIdx_lt (n := m - 1) (by omega) (by omega : b.val < m - 1 - 1); omega
    · have := congrArg Fin.val hab; dsimp only at this
      have := descGapPathIdx_lt (n := n - m) (by omega) (by omega : b.val - m < n - m - 1); omega
  let v : Equiv.Perm (Fin n) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩)
  refine isCyclicPerm_of_fin_cycle (by omega) (v := v) (fun i hi ↦ ?_) ?_
  · apply Fin.ext
    have hvi : v ⟨i, by omega⟩ = f ⟨i, by omega⟩ := rfl
    have hvi1 : v ⟨i + 1, hi⟩ = f ⟨i + 1, hi⟩ := rfl
    rw [hvi, hvi1]
    by_cases hi1 : i + 2 < m
    · simp only [f, hi1, ↓reduceDIte]
      set j := descGapPathIdx (m - 1) i
      have hj_lt : j < m - 2 := by
        have := descGapPathIdx_lt (n := m - 1) (by omega) (by omega : i < m - 1 - 1); omega
      have hlt_n : 1 + j < n := by omega
      have hval := val_ofOneLineWord (twoColCyclicWord m n)
        (twoColCyclicWord_perm_range' hm h2m) ⟨1 + j, hlt_n⟩
      have hget : (twoColCyclicWord m n)[1 + j]'(
          by rw [length_twoColCyclicWord hm h2m]; exact hlt_n) =
          (descGapSeq (m - 1))[j]'(by
            rw [length_descGapSeq (m - 1) (by omega)]; omega) + 1 := by
        calc (twoColCyclicWord m n)[1 + j]'(by rw [length_twoColCyclicWord hm h2m]; exact hlt_n)
            = (((([(n + m + 1) / 2] ++ shiftSeq 1 (descGapSeq (m - 1))) ++ [1]) ++
                shiftSeq m (descGapSeq (n - m))) ++ [m / 2 + 1])[1 + j]'(by
                  rw [← twoColCyclicWord_def, length_twoColCyclicWord hm h2m]; exact hlt_n) := rfl
          _ = ((([(n + m + 1) / 2] ++ shiftSeq 1 (descGapSeq (m - 1))) ++ [1]) ++
                shiftSeq m (descGapSeq (n - m)))[1 + j]'(by
                  simp [length_descGapSeq (m - 1) (by omega),
                    length_descGapSeq (n - m) (by omega)]; omega) :=
              List.getElem_append_left _
          _ = (([(n + m + 1) / 2] ++ shiftSeq 1 (descGapSeq (m - 1))) ++ [1])[1 + j]'(by
                simp [length_descGapSeq (m - 1) (by omega)]; omega) :=
              List.getElem_append_left _
          _ = ([(n + m + 1) / 2] ++ shiftSeq 1 (descGapSeq (m - 1)))[1 + j]'(by
                simp [length_descGapSeq (m - 1) (by omega)]; omega) :=
              List.getElem_append_left _
          _ = (shiftSeq 1 (descGapSeq (m - 1)))[1 + j - [(n + m + 1) / 2].length]'(by
                simp [length_descGapSeq (m - 1) (by omega)]; omega) :=
              List.getElem_append_right (by simp)
          _ = (descGapSeq (m - 1))[j]'(by
                rw [length_descGapSeq (m - 1) (by omega)]; omega) + 1 := by
              simp [getElem_shiftSeq]
      dsimp only [twoColCyclicPerm]; rw [hval, hget]
      by_cases hi1' : i + 1 + 2 < m
      · simp only [hi1', ↓reduceDIte]
        dsimp only [j]
        rw [descGapSeq_step (n := m - 1) (by omega) (by omega : i + 1 < m - 1 - 1)]
        omega
      · have heq_m3 : i = m - 3 := by omega
        rw [dite_eq_right (fun h ↦ absurd h hi1'), dite_eq_left (by omega : i + 1 = m - 2)]
        have hj0 : j = 0 := by
          dsimp only [j]
          rw [heq_m3, show m - 3 = m - 1 - 2 by omega,
            descGapPathIdx_last (n := m - 1) (by omega)]
        have hget0 : (descGapSeq (m - 1))[j]'(by
            rw [length_descGapSeq (m - 1) (by omega)]; omega) =
            (descGapSeq (m - 1))[0]'(by
              rw [length_descGapSeq (m - 1) (by omega)]; omega) := by congr 1
        rw [hget0, getElem_descGapSeq (by omega)
          (by rw [length_descGapSeq (m - 1) (by omega)]; omega),
          ite_eq_left (by omega : 0 < (m - 1) / 2)]
        dsimp only; omega
    · by_cases hi2 : i = m - 2
      · rw [show f ⟨i, by omega⟩ = ⟨m - 1, by omega⟩ by
            dsimp only [f]; rw [dite_eq_right (fun h ↦ absurd h hi1), dite_eq_left hi2],
          show f ⟨i + 1, hi⟩ = ⟨0, by omega⟩ by
            dsimp only [f]
            rw [dite_eq_right (by omega : ¬ i + 1 + 2 < m),
              dite_eq_right (by omega : ¬ i + 1 = m - 2),
              dite_eq_left (by omega : i + 1 = m - 1)]]
        have hval := val_ofOneLineWord (twoColCyclicWord m n)
          (twoColCyclicWord_perm_range' hm h2m) ⟨m - 1, by omega⟩
        have hget : (twoColCyclicWord m n)[m - 1]'(by rw [length_twoColCyclicWord hm h2m]; omega) =
            1 := by
          calc (twoColCyclicWord m n)[m - 1]'(by rw [length_twoColCyclicWord hm h2m]; omega)
              = (((([(n + m + 1) / 2] ++ shiftSeq 1 (descGapSeq (m - 1))) ++ [1]) ++
                  shiftSeq m (descGapSeq (n - m))) ++ [m / 2 + 1])[m - 1]'(by
                    rw [← twoColCyclicWord_def, length_twoColCyclicWord hm h2m]; omega) := rfl
            _ = ((([(n + m + 1) / 2] ++ shiftSeq 1 (descGapSeq (m - 1))) ++ [1]) ++
                  shiftSeq m (descGapSeq (n - m)))[m - 1]'(by
                    simp [length_descGapSeq (m - 1) (by omega),
                      length_descGapSeq (n - m) (by omega)]; omega) :=
                List.getElem_append_left _
            _ = (([(n + m + 1) / 2] ++ shiftSeq 1 (descGapSeq (m - 1))) ++ [1])[m - 1]'(by
                  simp [length_descGapSeq (m - 1) (by omega)]; omega) :=
                List.getElem_append_left _
            _ = [1][m - 1 - ([(n + m + 1) / 2] ++ shiftSeq 1 (descGapSeq (m - 1))).length]'(by
                  simp [length_descGapSeq (m - 1) (by omega)]; omega) :=
                List.getElem_append_right (by simp [length_descGapSeq (m - 1) (by omega)]; omega)
            _ = 1 := by simp
        dsimp only [twoColCyclicPerm]; rw [hval, hget]
      · by_cases hi3 : i = m - 1
        · rw [show f ⟨i, by omega⟩ = ⟨0, by omega⟩ by
              dsimp only [f]
              rw [dite_eq_right (fun h ↦ absurd h hi1), dite_eq_right (fun h ↦ absurd h hi2),
                dite_eq_left hi3],
            show f ⟨i + 1, hi⟩ = ⟨m + descGapPathIdx (n - m) 0, by
              have := descGapPathIdx_lt (n := n - m) (by omega) (by omega : 0 < n - m - 1)
              omega⟩ by
              apply Fin.ext
              dsimp only [f]
              rw [dite_eq_right (by omega : ¬ i + 1 + 2 < m),
                dite_eq_right (by omega : ¬ i + 1 = m - 2),
                dite_eq_right (by omega : ¬ i + 1 = m - 1),
                dite_eq_left (by omega : i + 1 ≤ n - 2)]
              simp [show i + 1 - m = 0 by omega]]
          have hval := val_ofOneLineWord (twoColCyclicWord m n)
            (twoColCyclicWord_perm_range' hm h2m) ⟨0, by omega⟩
          have hget : (twoColCyclicWord m n)[0]'(by rw [length_twoColCyclicWord hm h2m]; omega) =
              (n + m + 1) / 2 := by
            calc (twoColCyclicWord m n)[0]'(by rw [length_twoColCyclicWord hm h2m]; omega)
                = (((([(n + m + 1) / 2] ++ shiftSeq 1 (descGapSeq (m - 1))) ++ [1]) ++
                    shiftSeq m (descGapSeq (n - m))) ++ [m / 2 + 1])[0]'(by
                      rw [← twoColCyclicWord_def, length_twoColCyclicWord hm h2m]; omega) := rfl
              _ = (n + m + 1) / 2 := by simp
          dsimp only [twoColCyclicPerm]
          rw [hval, hget, descGapPathIdx_zero (n := n - m) (by omega)]
          omega
        · simp only [f, hi1, hi2, hi3, show i ≤ n - 2 by omega,
            show ¬ i + 1 + 2 < m by omega, show ¬ i + 1 = m - 2 by omega,
            show ¬ i + 1 = m - 1 by omega, ↓reduceDIte]
          set j := descGapPathIdx (n - m) (i - m)
          have hj_lt : j < n - m - 1 := descGapPathIdx_lt (n := n - m) (by omega) (by omega)
          have hlt_n : m + j < n := by omega
          have hval := val_ofOneLineWord (twoColCyclicWord m n)
            (twoColCyclicWord_perm_range' hm h2m) ⟨m + j, hlt_n⟩
          have hget : (twoColCyclicWord m n)[m + j]'(
              by rw [length_twoColCyclicWord hm h2m]; exact hlt_n) =
              (descGapSeq (n - m))[j]'(by
                rw [length_descGapSeq (n - m) (by omega)]; omega) + m := by
            calc (twoColCyclicWord m n)[m + j]'(by rw [length_twoColCyclicWord hm h2m]; exact hlt_n)
                = (((([(n + m + 1) / 2] ++ shiftSeq 1 (descGapSeq (m - 1))) ++ [1]) ++
                    shiftSeq m (descGapSeq (n - m))) ++ [m / 2 + 1])[m + j]'(by
                      rw [← twoColCyclicWord_def, length_twoColCyclicWord hm h2m]
                      exact hlt_n) := rfl
              _ = ((([(n + m + 1) / 2] ++ shiftSeq 1 (descGapSeq (m - 1))) ++ [1]) ++
                    shiftSeq m (descGapSeq (n - m)))[m + j]'(by
                      simp [length_descGapSeq (m - 1) (by omega),
                        length_descGapSeq (n - m) (by omega)]; omega) :=
                  List.getElem_append_left _
              _ = (shiftSeq m (descGapSeq (n - m)))[m + j -
                    (([(n + m + 1) / 2] ++ shiftSeq 1 (descGapSeq (m - 1))) ++ [1]).length]'(by
                      simp [length_descGapSeq (m - 1) (by omega),
                        length_descGapSeq (n - m) (by omega)]; omega) :=
                  List.getElem_append_right (by simp [length_descGapSeq (m - 1) (by omega)]; omega)
              _ = (descGapSeq (n - m))[j]'(by
                    rw [length_descGapSeq (n - m) (by omega)]; omega) + m := by
                  rw [getElem_shiftSeq]
                  congr 2; simp [length_descGapSeq (m - 1) (by omega)]; omega
          dsimp only [twoColCyclicPerm]; rw [hval, hget]
          by_cases hi4' : i + 1 ≤ n - 2
          · simp only [hi4', ↓reduceDIte]
            dsimp only [j]
            rw [descGapSeq_step (n := n - m) (by omega) (by omega : i - m + 1 < n - m - 1)]
            have hsub : i + 1 - m = i - m + 1 := by omega
            rw [hsub]; omega
          · have heq_n2 : i = n - 2 := by omega
            simp only [hi4', ↓reduceDIte]
            have hj0 : j = 0 := by
              dsimp only [j]
              rw [heq_n2, show n - 2 - m = n - m - 2 by omega,
                descGapPathIdx_last (n := n - m) (by omega)]
            have hget0 : (descGapSeq (n - m))[j]'(by
                rw [length_descGapSeq (n - m) (by omega)]; omega) =
                (descGapSeq (n - m))[0]'(by
                  rw [length_descGapSeq (n - m) (by omega)]; omega) := by congr 1
            rw [hget0, getElem_descGapSeq (by omega)
              (by rw [length_descGapSeq (n - m) (by omega)]; omega),
              ite_eq_left (by omega : 0 < (n - m) / 2)]
            omega
  · apply Fin.ext
    have hv_last : (v ⟨n - 1, by omega⟩).val = n - 1 := by
      simp only [v, Equiv.ofBijective_apply, f, show ¬ n - 1 + 2 < m by omega,
        show ¬ n - 1 = m - 2 by omega, show ¬ n - 1 = m - 1 by omega,
        show ¬ n - 1 ≤ n - 2 by omega, ↓reduceDIte]
    have hv_zero : (v ⟨0, by omega⟩).val = m / 2 := by
      simp only [v, Equiv.ofBijective_apply, f]
      by_cases hm2 : 0 + 2 < m
      · simp only [hm2, ↓reduceDIte, descGapPathIdx_zero (n := m - 1) (by omega)]; omega
      · have heq2 : m = 2 := by omega
        subst heq2; simp
    have harg : v ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ := Fin.ext hv_last
    rw [harg, hv_zero]
    have hval := val_ofOneLineWord (twoColCyclicWord m n)
      (twoColCyclicWord_perm_range' hm h2m) ⟨n - 1, by omega⟩
    have hget : (twoColCyclicWord m n)[n - 1]'(by rw [length_twoColCyclicWord hm h2m]; omega) =
        m / 2 + 1 := by
      calc (twoColCyclicWord m n)[n - 1]'(by rw [length_twoColCyclicWord hm h2m]; omega)
          = (((([(n + m + 1) / 2] ++ shiftSeq 1 (descGapSeq (m - 1))) ++ [1]) ++
              shiftSeq m (descGapSeq (n - m))) ++ [m / 2 + 1])[n - 1]'(by
                rw [← twoColCyclicWord_def, length_twoColCyclicWord hm h2m]; omega) := rfl
        _ = [m / 2 + 1][n - 1 - ((([(n + m + 1) / 2] ++ shiftSeq 1 (descGapSeq (m - 1))) ++ [1]) ++
              shiftSeq m (descGapSeq (n - m))).length]'(by
                simp [length_descGapSeq (m - 1) (by omega),
                  length_descGapSeq (n - m) (by omega)]; omega) :=
            List.getElem_append_right (by
              simp [length_descGapSeq (m - 1) (by omega),
                length_descGapSeq (n - m) (by omega)]; omega)
        _ = m / 2 + 1 := by simp
    dsimp only [twoColCyclicPerm]; rw [hval, hget]; omega

/-- **Base Case 2 Validity (RSK shape)**:
`rskShape (twoColCyclicPerm hm h2m) = twoColPartition m n h2m`. -/
theorem rskShape_twoColCyclicPerm {m n : ℕ} (hm : 2 ≤ m) (h2m : 2 * m ≤ n) :
    rskShape (twoColCyclicPerm hm h2m) = twoColPartition m n h2m := by
  let b₁ := [(n + m + 1) / 2] ++ shiftSeq 1 (descGapSeq (m - 1)) ++ [1]
  let b₂ := shiftSeq m (descGapSeq (n - m)) ++ [m / 2 + 1]
  have hsplit : twoColCyclicWord m n = b₁ ++ b₂ := by
    dsimp only [twoColCyclicWord, b₁, b₂]; simp [List.append_assoc]
  have hb₁_len : b₁.length = m := by
    simp [b₁, length_descGapSeq (m - 1) (by omega)]; omega
  have hb₂_len : b₂.length = n - m := by
    simp [b₂, length_descGapSeq (n - m) (by omega)]; omega
  have hb₁_gt : b₁.SortedGT := by
    dsimp only [b₁]
    rw [List.append_assoc, List.singleton_append, List.sortedGT_cons]
    refine ⟨fun x hx ↦ ?_, List.sortedGT_append.mpr
      ⟨?_, List.sortedGT_cons.mpr ⟨by simp, List.sortedGT_nil⟩, fun a ha b hb ↦ ?_⟩⟩
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := mem_shiftSeq_iff.mp hx
        have := (mem_descGapSeq_bounds (by omega) hy).2; omega
      · rw [List.mem_singleton.mp hx]; omega
    · rw [shiftSeq_def, List.sortedGT_iff_pairwise, List.pairwise_map]
      exact (sortedGT_descGapSeq (m - 1)).pairwise.imp fun h ↦ Nat.add_lt_add_right h 1
    · rw [List.mem_singleton.mp hb]
      obtain ⟨y, hy, rfl⟩ := mem_shiftSeq_iff.mp ha
      have := (mem_descGapSeq_bounds (by omega) hy).1; omega
  have hb₂_gt : b₂.SortedGT := by
    dsimp only [b₂]
    rw [List.sortedGT_append]
    refine ⟨?_, List.sortedGT_cons.mpr ⟨by simp, List.sortedGT_nil⟩, fun a ha b hb ↦ ?_⟩
    · rw [shiftSeq_def, List.sortedGT_iff_pairwise, List.pairwise_map]
      exact (sortedGT_descGapSeq (n - m)).pairwise.imp fun h ↦ Nat.add_lt_add_right h m
    · rw [List.mem_singleton.mp hb]
      obtain ⟨y, hy, rfl⟩ := mem_shiftSeq_iff.mp ha
      have := (mem_descGapSeq_bounds (by omega) hy).1; omega
  have hrow : (ofPartition (rskShape (twoColCyclicPerm hm h2m))).rowLen 0 = 2 := by
    apply le_antisymm
    · obtain ⟨s, hs, hsort, hlen_s⟩ :=
        (exists_sortedLT_sublist_oneLineWord_iff (twoColCyclicPerm hm h2m)
          ((ofPartition (rskShape (twoColCyclicPerm hm h2m))).rowLen 0)).mpr le_rfl
      rw [oneLineWord_twoColCyclicPerm, hsplit] at hs
      obtain ⟨s₁, s₂, rfl, hs₁, hs₂⟩ := List.sublist_append_iff.mp hs
      obtain ⟨h1, h2, _⟩ := List.sortedLT_append.mp hsort
      have hl₁ := length_le_one_of_sublist_of_sortedGT_of_sortedLT hb₁_gt hs₁ h1
      have hl₂ := length_le_one_of_sublist_of_sortedGT_of_sortedLT hb₂_gt hs₂ h2
      rw [List.length_append] at hlen_s; omega
    · rw [← exists_sortedLT_sublist_oneLineWord_iff, oneLineWord_twoColCyclicPerm]
      have h1_in_b₁ : 1 ∈ b₁ := by simp [b₁]
      have hn_in_b₂ : n ∈ b₂ := by
        simp only [b₂, List.mem_append, mem_shiftSeq_iff]
        left; refine ⟨n - m, ?_, by omega⟩
        have h0lt : 0 < (descGapSeq (n - m)).length := by
          rw [length_descGapSeq (n - m) (by omega)]; omega
        have hget := getElem_descGapSeq (n := n - m) (j := 0) (by omega) h0lt
        rw [ite_eq_left (by omega : 0 < (n - m) / 2), Nat.sub_zero] at hget
        have hmem := List.getElem_mem h0lt
        rwa [hget] at hmem
      have hsub1 : [1] <+ b₁ := List.singleton_sublist.mpr h1_in_b₁
      have hsubn : [n] <+ b₂ := List.singleton_sublist.mpr hn_in_b₂
      refine ⟨[1, n], hsplit ▸ hsub1.append hsubn,
        List.sortedLT_cons.mpr ⟨fun x hx ↦ by rw [List.mem_singleton.mp hx]; omega,
          List.sortedLT_cons.mpr ⟨by simp, List.sortedLT_nil⟩⟩, rfl⟩
  have hcol : (ofPartition (rskShape (twoColCyclicPerm hm h2m))).colLen 0 = n - m := by
    apply le_antisymm
    · obtain ⟨s, hs, hsort, hlen_s⟩ :=
        (exists_sortedGT_sublist_oneLineWord_iff (twoColCyclicPerm hm h2m)
          ((ofPartition (rskShape (twoColCyclicPerm hm h2m))).colLen 0)).mpr le_rfl
      rw [oneLineWord_twoColCyclicPerm, hsplit] at hs
      obtain ⟨s₁, s₂, rfl, hs₁, hs₂⟩ := List.sublist_append_iff.mp hs
      obtain ⟨h1, h2, hcross⟩ := List.sortedGT_append.mp hsort
      rcases s₁ with _ | ⟨a, s₁'⟩
      · simp only [List.nil_append] at hlen_s
        have := hb₂_len ▸ hs₂.length_le; omega
      · rcases s₂ with _ | ⟨b, s₂'⟩
        · simp only [List.append_nil] at hlen_s
          have := hb₁_len ▸ hs₁.length_le; omega
        · have ha_mem : a ∈ b₁ := hs₁.subset List.mem_cons_self
          have hb_mem : b ∈ b₂ := hs₂.subset List.mem_cons_self
          have hab : b < a := hcross a List.mem_cons_self b List.mem_cons_self
          have hb_mem' : (∃ z ∈ descGapSeq (n - m), z + m = b) ∨ b = m / 2 + 1 := by
            simpa only [b₂, List.mem_append, mem_shiftSeq_iff, List.mem_singleton] using hb_mem
          have ha_mem' : a = (n + m + 1) / 2 ∨ (∃ y ∈ descGapSeq (m - 1), y + 1 = a) ∨ a = 1 := by
            simpa only [b₁, List.mem_append, mem_shiftSeq_iff, List.mem_singleton, or_assoc] using
              ha_mem
          have hs_sub_len : (a :: s₁' ++ b :: s₂').length ≤ n - m := by
            rcases hb_mem' with ⟨z, hz, rfl⟩ | rfl
            · -- `b = z + m ≥ m + 1`: `a` must be `(n + m + 1) / 2` and `s₁' = []`.
              have hzb := (mem_descGapSeq_bounds (by omega) hz).1
              have ha_top : a = (n + m + 1) / 2 := by
                rcases ha_mem' with rfl | ⟨y, hy, rfl⟩ | rfl
                · rfl
                · have := (mem_descGapSeq_bounds (by omega) hy).2; omega
                · omega
              have hs₁'_nil : s₁' = [] := by
                rcases s₁' with _ | ⟨a', s₁''⟩
                · rfl
                · have ha'_lt : a' < a := (List.sortedGT_cons.mp h1).1 a' List.mem_cons_self
                  have ha'_mem : a' ∈ b₁ := hs₁.subset (List.mem_cons_of_mem _ List.mem_cons_self)
                  have ha'_mem' : a' = (n + m + 1) / 2 ∨
                      (∃ y ∈ descGapSeq (m - 1), y + 1 = a') ∨ a' = 1 := by
                    simpa only [b₁, List.mem_append, mem_shiftSeq_iff, List.mem_singleton,
                      or_assoc] using ha'_mem
                  have ha'_le : a' ≤ m := by
                    rcases ha'_mem' with rfl | ⟨y, hy, rfl⟩ | rfl
                    · omega
                    · have := (mem_descGapSeq_bounds (by omega) hy).2; omega
                    · omega
                  have ha'_gt_b : z + m < a' :=
                    hcross a' (List.mem_cons_of_mem _ List.mem_cons_self) (z + m) List.mem_cons_self
                  omega
              subst hs₁'_nil
              -- Every entry of `b :: s₂'` is in `b₂` and `< (n + m + 1) / 2`.
              have hsub_s2 : ((z + m) :: s₂').length ≤ (n - m - 1) / 2 + 1 := by
                have hcard : ((z + m) :: s₂').toFinset.card ≤
                    (insert (m / 2 + 1) (Finset.Ico (m + 1) ((n + m + 1) / 2))).card := by
                  apply Finset.card_le_card
                  intro x hx
                  rw [List.mem_toFinset] at hx
                  have hx_lt : x < (n + m + 1) / 2 := ha_top ▸ hcross a List.mem_cons_self x hx
                  have hx_b2 : x ∈ b₂ := hs₂.subset hx
                  simp only [b₂, List.mem_append, mem_shiftSeq_iff, List.mem_singleton] at hx_b2
                  rw [Finset.mem_insert, Finset.mem_Ico]
                  rcases hx_b2 with ⟨w, hw, rfl⟩ | rfl
                  · right; have := (mem_descGapSeq_bounds (by omega) hw).1; omega
                  · left; rfl
                have hle_ins : (insert (m / 2 + 1) (Finset.Ico (m + 1) ((n + m + 1) / 2))).card ≤
                    (Finset.Ico (m + 1) ((n + m + 1) / 2)).card + 1 :=
                  Finset.card_insert_le _ _
                rw [List.toFinset_card_of_nodup h2.nodup] at hcard
                rw [Nat.card_Ico] at hle_ins
                omega
              simp only [List.cons_append, List.nil_append, List.length_cons] at hsub_s2 ⊢
              omega
            · -- `b = m / 2 + 1`: `s₂' = []` and every entry of `a :: s₁'` is `> m / 2 + 1`.
              have hs₂'_nil : s₂' = [] := by
                rcases s₂' with _ | ⟨b', s₂''⟩
                · rfl
                · have hb'_lt : b' < m / 2 + 1 := (List.sortedGT_cons.mp h2).1 b' List.mem_cons_self
                  have hb'_mem : b' ∈ b₂ := hs₂.subset (List.mem_cons_of_mem _ List.mem_cons_self)
                  simp only [b₂, List.mem_append, mem_shiftSeq_iff, List.mem_singleton] at hb'_mem
                  rcases hb'_mem with ⟨z, hz, rfl⟩ | rfl
                  · have := (mem_descGapSeq_bounds (by omega) hz).1; omega
                  · omega
              subst hs₂'_nil
              -- `a :: s₁'` is a sublist of `b₁` with all entries `> m / 2 + 1`, so `1 ∉ a :: s₁'`,
              -- while `1 ∈ b₁`; hence `(a :: s₁').length ≤ m - 1`.
              have h1_notMem : 1 ∉ a :: s₁' := fun h1m ↦ by
                have := hcross 1 h1m (m / 2 + 1) List.mem_cons_self; omega
              have hlen1 : (a :: s₁').length ≤ m - 1 := by
                have hcard : (a :: s₁').toFinset.card ≤ (b₁.toFinset.erase 1).card := by
                  apply Finset.card_le_card
                  intro x hx
                  rw [List.mem_toFinset] at hx
                  rw [Finset.mem_erase, List.mem_toFinset]
                  exact ⟨fun h1x ↦ h1_notMem (h1x ▸ hx), hs₁.subset hx⟩
                rw [List.toFinset_card_of_nodup h1.nodup,
                  Finset.card_erase_of_mem (List.mem_toFinset.mpr (by simp [b₁]))] at hcard
                have hb1_card : b₁.toFinset.card ≤ b₁.length := List.toFinset_card_le b₁
                omega
              simp only [List.length_append, List.length_singleton]; omega
          omega
    · rw [← exists_sortedGT_sublist_oneLineWord_iff, oneLineWord_twoColCyclicPerm, hsplit]
      exact ⟨b₂, List.sublist_append_right b₁ b₂, hb₂_gt, hb₂_len⟩
  exact eq_twoColPartition_of_rowLen_zero_of_colLen_zero h2m hrow hcol

/-- Concrete benchmark on `B'(3, 7)`: cyclic with one-line word `[5, 3, 1, 7, 6, 4, 2]`. -/
theorem twoColCyclic_three_seven_example :
    twoColCyclicWord 3 7 = [5, 3, 1, 7, 6, 4, 2] ∧
      IsCyclicPerm (twoColCyclicPerm (by decide : 2 ≤ 3) (by decide : 2 * 3 ≤ 7)) :=
  ⟨by rw [twoColCyclicWord_def, shiftSeq_def, shiftSeq_def, descGapSeq_def, descGapSeq_def]; decide,
    isCyclicPerm_twoColCyclicPerm (by decide) (by decide)⟩

private theorem rowInsert_cons_elim_nat_cyclic (x : ℕ) (row : List ℕ) (rows : List (List ℕ)) :
    rowInsert x (row :: rows) =
      (rowBump x row).1 :: (rowBump x row).2.elim rows (rowInsert · rows) := by
  cases hb : (rowBump x row).2 with
  | none => exact rowInsert_cons_of_eq_none rows hb
  | some y => exact rowInsert_cons_of_eq_some rows hb

/-- Concrete benchmark on `B'(2, 5) = [4, 1, 5, 3, 2]` and
`A(B'(2, 5), 3) = [4, 1, 7, 3, 2, 8, 6, 5]`, with insertion tableaux
`[[1, 2], [3, 5], [4]]` and `[[1, 2, 5], [3, 6, 8], [4, 7]]`. -/
theorem kAdd_twoColCyclic_two_five_three :
    let σ := twoColCyclicPerm (by decide : 2 ≤ 2) (by decide : 2 * 2 ≤ 5)
    oneLineWord σ = [4, 1, 5, 3, 2] ∧
      (robinsonSchensted (oneLineWord σ)).1 = [[1, 2], [3, 5], [4]] ∧
      kAddWord σ 3 = [4, 1, 7, 3, 2, 8, 6, 5] ∧
      (robinsonSchensted (kAddWord σ 3)).1 = [[1, 2, 5], [3, 6, 8], [4, 7]] := by
  intro σ
  have hw : oneLineWord σ = [4, 1, 5, 3, 2] := by
    rw [oneLineWord_twoColCyclicPerm, twoColCyclicWord_def, shiftSeq_def, shiftSeq_def,
      descGapSeq_def, descGapSeq_def]; decide
  have hk : kAddWord σ 3 = [4, 1, 7, 3, 2, 8, 6, 5] := by
    rw [kAddWord_def, hw, shiftSeq_def, descGapSeq_def]; decide
  refine ⟨hw, ?_, hk, ?_⟩
  · rw [hw, robinsonSchensted_fst_eq_foldl]; simp [rowInsert_cons_elim_nat_cyclic, rowBump_cons]
  · rw [hk, robinsonSchensted_fst_eq_foldl]; simp [rowInsert_cons_elim_nat_cyclic, rowBump_cons]

/-! ### Iterative column addition and `Cyclic Theorem` -/

private theorem countP_pos_le_length_of_sortedGE {l : List ℕ}
    (h2 : 2 ≤ l.length) (heq01 : l.getD 0 0 = l.getD 1 0) (hpos0 : 0 < l.getD 0 0) :
    2 ≤ l.countP (fun x ↦ decide (0 < x)) ∧ l.countP (fun x ↦ decide (0 < x)) ≤ l.length := by
  refine ⟨?_, List.countP_le_length⟩
  rcases l with _ | ⟨a, _ | ⟨b, tl⟩⟩
  · simp at h2
  · simp at h2
  · simp only [List.getD_cons_zero, List.getD_cons_succ] at heq01 hpos0
    simp only [List.countP_cons, decide_eq_true hpos0, decide_eq_true (heq01 ▸ hpos0),
      ↓reduceIte]; omega

/-- Iterative `kAddPerm` transport: any cyclic permutation whose shape row-lengths `cur` agree in
length with a target `SortedGE` list `target` and leave a `SortedGE` deficit `target - cur` with
equal top two entries can be extended via `kAddPerm` to a cyclic permutation of shape `target`. -/
theorem exists_isCyclicPerm_addCols (d : ℕ) :
    ∀ {n₀ : ℕ}, 1 ≤ n₀ → ∀ (σ₀ : Equiv.Perm (Fin n₀)), IsCyclicPerm σ₀ →
      ∀ (target : List ℕ), target.SortedGE → (∀ x ∈ target, 1 ≤ x) →
      (ofPartition (rskShape σ₀)).rowLens.length = target.length →
      (∀ i : ℕ, (ofPartition (rskShape σ₀)).rowLens.getD i 0 ≤ target.getD i 0) →
      (List.ofFn fun i : Fin target.length ↦
        target[i] - (ofPartition (rskShape σ₀)).rowLens.getD i 0).SortedGE →
      target.getD 0 0 - (ofPartition (rskShape σ₀)).rowLens.getD 0 0 =
        target.getD 1 0 - (ofPartition (rskShape σ₀)).rowLens.getD 1 0 →
      target.getD 0 0 - (ofPartition (rskShape σ₀)).rowLens.getD 0 0 = d →
      ∃ σ : Equiv.Perm (Fin target.sum),
        IsCyclicPerm σ ∧ (ofPartition (rskShape σ)).rowLens = target := by
  induction d with
  | zero =>
    intro n₀ hn₀ σ₀ hσ₀ target htarget_sort htarget_pos hlen hle hdef_sort hdef_eq hdef_top
    have hzero : ∀ i : ℕ, (ofPartition (rskShape σ₀)).rowLens.getD i 0 = target.getD i 0 := by
      intro i
      by_cases hi : i < target.length
      · have h0 : target[i] - (ofPartition (rskShape σ₀)).rowLens.getD i 0 ≤
            target[0]'(by omega) - (ofPartition (rskShape σ₀)).rowLens.getD 0 0 := by
          rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hipos
          · exact le_rfl
          · have hp := List.pairwise_iff_getElem.mp hdef_sort.pairwise 0 i
              (by simp; omega) (by simp; omega) hipos
            simpa using hp
        have htop0 : target[0]'(by omega) - (ofPartition (rskShape σ₀)).rowLens.getD 0 0 = 0 := by
          rw [← List.getD_eq_getElem target 0 (by omega : 0 < target.length)]
          exact hdef_top
        have hlei := hle i
        rw [List.getD_eq_getElem _ 0 hi] at hlei ⊢; omega
      · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
    have hrow_eq : (ofPartition (rskShape σ₀)).rowLens = target :=
      List.ext_getElem hlen fun i hi₁ hi₂ ↦ by
        rw [← List.getD_eq_getElem _ 0 hi₁, ← List.getD_eq_getElem _ 0 hi₂]; exact hzero i
    have hsum : n₀ = target.sum := by
      have hs := Nat.Partition.sum_sort_parts (rskShape σ₀)
      rw [← rowLens_ofPartition_eq_sort_parts, hrow_eq] at hs; exact hs.symm
    subst hsum
    exact ⟨σ₀, hσ₀, hrow_eq⟩
  | succ d ih =>
    intro n₀ hn₀ σ₀ hσ₀ target htarget_sort htarget_pos hlen hle hdef_sort hdef_eq hdef_top
    let diff := List.ofFn fun i : Fin target.length ↦
      target[i] - (ofPartition (rskShape σ₀)).rowLens.getD i 0
    have h2 : 2 ≤ target.length := by
      by_contra hlt2; push Not at hlt2
      have h1 : target.getD 1 0 = 0 := List.getD_eq_default _ _ (by omega)
      have h1' : (ofPartition (rskShape σ₀)).rowLens.getD 1 0 = 0 :=
        List.getD_eq_default _ _ (by omega)
      rw [h1, h1'] at hdef_eq; omega
    have hdiff_len : diff.length = target.length := List.length_ofFn
    have hdiff_get : ∀ (j : ℕ) (hj : j < target.length),
        diff[j]'(hdiff_len.symm ▸ hj) =
          target[j]'hj - (ofPartition (rskShape σ₀)).rowLens.getD j 0 := fun j hj ↦ by
      simp [diff]
    have hdiff_eq01 : diff.getD 0 0 = diff.getD 1 0 := by
      rw [List.getD_eq_getElem _ 0 (by omega), List.getD_eq_getElem _ 0 (by omega),
        hdiff_get 0 (by omega), hdiff_get 1 (by omega),
        ← List.getD_eq_getElem target 0 (by omega : 0 < target.length),
        ← List.getD_eq_getElem target 0 (by omega : 1 < target.length)]
      exact hdef_eq
    have hdiff_pos0 : 0 < diff.getD 0 0 := by
      rw [List.getD_eq_getElem _ 0 (by omega), hdiff_get 0 (by omega),
        ← List.getD_eq_getElem target 0 (by omega : 0 < target.length), hdef_top]
      exact Nat.succ_pos d
    obtain ⟨hk2, hk_le⟩ := countP_pos_le_length_of_sortedGE (by omega) hdiff_eq01 hdiff_pos0
    set k := diff.countP (fun x ↦ decide (0 < x))
    have hk_le_t : k ≤ target.length := hdiff_len ▸ hk_le
    let σ₁ := kAddPerm hn₀ σ₀ k (by omega)
    have hσ₁_cyc : IsCyclicPerm σ₁ := isCyclicPerm_kAddPerm hn₀ hσ₀ k (by omega)
    have hσ₁_rows : (ofPartition (rskShape σ₁)).rowLens =
        addRowLens (ofPartition (rskShape σ₀)).rowLens (List.replicate k 1) :=
      rowLens_ofPartition_rskShape_kAddPerm hn₀ σ₀ k (by omega)
    have hlen₁ : (ofPartition (rskShape σ₁)).rowLens.length = target.length := by
      rw [hσ₁_rows, length_addRowLens, List.length_replicate, hlen]; omega
    have hdef_ge : ∀ {a b : ℕ} (ha : a < target.length) (hb : b < target.length), a < b →
        target[b]'hb - (ofPartition (rskShape σ₀)).rowLens.getD b 0 ≤
          target[a]'ha - (ofPartition (rskShape σ₀)).rowLens.getD a 0 := by
      intro a b ha hb hab
      have hp := List.pairwise_iff_getElem.mp hdef_sort.pairwise a b
        (by rw [List.length_ofFn]; exact ha) (by rw [List.length_ofFn]; exact hb) hab
      simpa only [List.getElem_ofFn, Fin.getElem_fin] using hp
    have hpos_iff_lt_k : ∀ i : ℕ, (hi : i < target.length) →
        (0 < target[i] - (ofPartition (rskShape σ₀)).rowLens.getD i 0 ↔ i < k) := by
      intro i hi
      constructor
      · intro hpos
        have hle_i : i + 1 ≤ k := by
          have hsub : (diff.take (i + 1)).countP (fun x ↦ decide (0 < x)) ≤ k :=
            (List.take_sublist (i + 1) diff).countP_le
          have hall : (diff.take (i + 1)).countP (fun x ↦ decide (0 < x)) = i + 1 := by
            rw [List.countP_eq_length_filter, List.filter_eq_self.mpr]
            · simp [hdiff_len]; omega
            · intro x hx
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
              have hj' : j < i + 1 := by rw [List.length_take_of_le (by omega)] at hj; exact hj
              rw [List.getElem_take, hdiff_get j (by omega), decide_eq_true_eq]
              rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj') with rfl | hji
              · exact hpos
              · have hp := hdef_ge (by omega : j < target.length) hi hji; omega
          omega
        omega
      · intro hik
        by_contra hnot; push Not at hnot
        have hle_i : k ≤ i := by
          have hdrop0 : (diff.drop i).countP (fun x ↦ decide (0 < x)) = 0 := by
            rw [List.countP_eq_zero]; intro x hx
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
            have hij_lt : i + j < target.length := by simp [hdiff_len] at hj; omega
            rw [List.getElem_drop, hdiff_get (i + j) hij_lt, decide_eq_true_eq, not_lt]
            rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hjpos
            · simpa using hnot
            · have hp := hdef_ge hi hij_lt (by omega); omega
          have hcount : k = (diff.take i).countP (fun x ↦ decide (0 < x)) := by
            have htd := congrArg (List.countP (fun x ↦ decide (0 < x)))
              (List.take_append_drop i diff)
            rw [List.countP_append, hdrop0, Nat.add_zero] at htd
            exact htd.symm
          have := List.countP_le_length (p := fun x ↦ decide (0 < x)) (l := diff.take i)
          rw [List.length_take_of_le (by omega)] at this; omega
        omega
    have hget₁ : ∀ i : ℕ, (ofPartition (rskShape σ₁)).rowLens.getD i 0 =
        (ofPartition (rskShape σ₀)).rowLens.getD i 0 + if i < k then 1 else 0 := by
      intro i
      rw [hσ₁_rows, getD_addRowLens]
      congr 1
      split_ifs with hik
      · exact List.getD_replicate 1 hik
      · exact List.getD_eq_default _ _ (by simp; omega)
    have hle₁ : ∀ i : ℕ, (ofPartition (rskShape σ₁)).rowLens.getD i 0 ≤ target.getD i 0 := by
      intro i
      rw [hget₁]
      by_cases hi : i < target.length
      · rw [List.getD_eq_getElem _ 0 hi]
        split_ifs with hik
        · have := (hpos_iff_lt_k i hi).mpr hik; omega
        · have := hle i; rw [List.getD_eq_getElem _ 0 hi] at this; omega
      · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega),
          ite_eq_right (by omega)]
    have hdef_sort₁ : (List.ofFn fun i : Fin target.length ↦
        target[i] - (ofPartition (rskShape σ₁)).rowLens.getD i 0).SortedGE := by
      refine (List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_).sortedGE
      simp only [List.length_ofFn] at hi hj
      simp only [List.getElem_ofFn, Fin.getElem_fin, hget₁]
      have hp := hdef_ge hi hj hij
      split_ifs with hik hjk hjk
      · omega
      · have hi_pos := (hpos_iff_lt_k i hi).mpr hik
        have hj_zero : target[j] - (ofPartition (rskShape σ₀)).rowLens.getD j 0 = 0 := by
          by_contra hne; exact hjk ((hpos_iff_lt_k j hj).mp (Nat.pos_of_ne_zero hne))
        omega
      · omega
      · omega
    have hdef_eq₁ : target.getD 0 0 - (ofPartition (rskShape σ₁)).rowLens.getD 0 0 =
        target.getD 1 0 - (ofPartition (rskShape σ₁)).rowLens.getD 1 0 := by
      rw [hget₁ 0, hget₁ 1, ite_eq_left (by omega), ite_eq_left (by omega)]; omega
    have hdef_top₁ : target.getD 0 0 - (ofPartition (rskShape σ₁)).rowLens.getD 0 0 = d := by
      rw [hget₁ 0, ite_eq_left (by omega)]; omega
    exact ih (by omega) σ₁ hσ₁_cyc target htarget_sort htarget_pos hlen₁ hle₁ hdef_sort₁
      hdef_eq₁ hdef_top₁

/-- **Cyclic Theorem**: for every `n` and every partition `γ : n.Partition` other than `(n)` and
`(1^n)`, there exists a cyclic permutation `σ : Equiv.Perm (Fin n)` with `rskShape σ = γ`. -/
theorem exists_isCyclicPerm_rskShape_eq {n : ℕ} (γ : n.Partition)
    (hne_ind : γ ≠ Nat.Partition.indiscrete n) (hne_ones : γ ≠ TauCeti.Nat.Partition.ones n) :
    ∃ σ : Equiv.Perm (Fin n), IsCyclicPerm σ ∧ rskShape σ = γ := by
  set target := γ.parts.sort (· ≥ ·)
  have htarget_sort : target.SortedGE := (Multiset.pairwise_sort γ.parts (· ≥ ·)).sortedGE
  have htarget_pos : ∀ x ∈ target, 1 ≤ x := fun x hx ↦
    γ.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx)
  have htarget_sum : target.sum = n := Nat.Partition.sum_sort_parts γ
  have hlen2 : 2 ≤ target.length := by
    by_contra hlt2; push Not at hlt2
    rcases htarget_eq : target with _ | ⟨a, _ | ⟨b, tl⟩⟩
    · rw [htarget_eq, List.sum_nil] at htarget_sum; subst htarget_sum
      exact hne_ind (Subsingleton.elim _ _)
    · rw [htarget_eq] at htarget_sum htarget_pos
      simp only [List.sum_cons, List.sum_nil, add_zero] at htarget_sum
      apply hne_ind; apply Nat.Partition.sort_parts_injective; dsimp only
      rw [show γ.parts.sort (· ≥ ·) = [a] from htarget_eq,
        Nat.Partition.indiscrete_parts (by have := htarget_pos a List.mem_cons_self; omega),
        Multiset.sort_singleton, htarget_sum]
    · rw [htarget_eq] at hlt2; simp at hlt2
  have htop2 : 2 ≤ target[0]'(by omega) := by
    by_contra hlt2; push Not at hlt2
    have hle1 : ∀ x ∈ target, x ≤ 1 := fun x hx ↦ by
      rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
      rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hipos
      · omega
      · have hp := List.pairwise_iff_getElem.mp htarget_sort.pairwise 0 i (by omega) hi hipos
        omega
    have heq1 : ∀ x ∈ target, x = 1 := fun x hx ↦ le_antisymm (hle1 x hx) (htarget_pos x hx)
    have hrep : target = List.replicate target.length 1 :=
      List.ext_getElem (by simp) fun i hi _ ↦ by
        rw [List.getElem_replicate]; exact heq1 _ (List.getElem_mem hi)
    have hlen_n : target.length = n := by
      have hs := congrArg List.sum hrep
      rw [htarget_sum, List.sum_replicate, smul_eq_mul, mul_one] at hs
      exact hs.symm
    rw [hlen_n] at hrep
    apply hne_ones; apply Nat.Partition.ext
    rw [← Multiset.sort_eq γ.parts (· ≥ ·),
      show γ.parts.sort (· ≥ ·) = List.replicate n 1 from hrep,
      TauCeti.Nat.Partition.ones_parts, Multiset.coe_replicate]
  suffices h : ∃ σ : Equiv.Perm (Fin target.sum),
      IsCyclicPerm σ ∧ (ofPartition (rskShape σ)).rowLens = target by
    obtain ⟨σ, hcyc, hrows⟩ := h
    have htransport : ∀ {m : ℕ} (hmn : m = n) (τ : Equiv.Perm (Fin m)),
        IsCyclicPerm τ → (ofPartition (rskShape τ)).rowLens = target →
        ∃ σ : Equiv.Perm (Fin n), IsCyclicPerm σ ∧ rskShape σ = γ := by
      rintro m rfl τ hτ_cyc hτ_rows
      refine ⟨τ, hτ_cyc, Nat.Partition.sort_parts_injective ?_⟩
      dsimp only
      rw [← rowLens_ofPartition_eq_sort_parts, hτ_rows]
    exact htransport htarget_sum σ hcyc hrows
  by_cases hgt01 : target[1]'(by omega) < target[0]'(by omega)
  · set m' := target[0]'(by omega) - target[1]'(by omega) + 1
    set n' := target[0]'(by omega) - target[1]'(by omega) + target.length
    let σ₀ := hookCyclicPerm (m := m') (n := n') (by omega) (by omega)
    have hσ₀_cyc : IsCyclicPerm σ₀ := isCyclicPerm_hookCyclicPerm (by omega) (by omega)
    have hσ₀_rows : (ofPartition (rskShape σ₀)).rowLens =
        m' :: List.replicate (target.length - 1) 1 := by
      rw [rskShape_hookCyclicPerm, rowLens_ofPartition_hookPartition]
      congr 2; dsimp only [m', n']; omega
    have hlen₀ : (ofPartition (rskShape σ₀)).rowLens.length = target.length := by
      rw [hσ₀_rows]; simp; omega
    have hget₀ : ∀ i : ℕ, (ofPartition (rskShape σ₀)).rowLens.getD i 0 =
        if i = 0 then m' else if i < target.length then 1 else 0 := by
      intro i; rw [hσ₀_rows]
      cases i with
      | zero => simp
      | succ i =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, List.getD_cons_succ]
        split_ifs with hi
        · exact List.getD_replicate 1 (by omega)
        · exact List.getD_eq_default _ _ (by simp; omega)
    have hle₀ : ∀ i : ℕ, (ofPartition (rskShape σ₀)).rowLens.getD i 0 ≤ target.getD i 0 := by
      intro i; rw [hget₀]
      split_ifs with hi0 hi
      · subst hi0; rw [List.getD_eq_getElem _ 0 (by omega)]
        have ht1 : 1 ≤ target[1]'(by omega) := htarget_pos _ (List.getElem_mem (by omega))
        dsimp only [m']; omega
      · rw [List.getD_eq_getElem _ 0 hi]; exact htarget_pos _ (List.getElem_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]
    have hdef_sort₀ : (List.ofFn fun i : Fin target.length ↦
        target[i] - (ofPartition (rskShape σ₀)).rowLens.getD i 0).SortedGE := by
      refine (List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_).sortedGE
      simp only [List.length_ofFn] at hi hj
      simp only [List.getElem_ofFn, Fin.getElem_fin, hget₀]
      rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hipos
      · simp only [↓reduceIte, show ¬ j = 0 by omega, hj, m']
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hij) with rfl | hjgt1
        · change target[1] - 1 ≤ target[0] - (target[0] - target[1] + 1); omega
        · have hp := List.pairwise_iff_getElem.mp htarget_sort.pairwise 1 j (by omega) hj hjgt1
          omega
      · simp only [show ¬ i = 0 by omega, show ¬ j = 0 by omega, hi, hj, ↓reduceIte]
        have hp := List.pairwise_iff_getElem.mp htarget_sort.pairwise i j hi hj hij
        omega
    have hdef_eq₀ : target.getD 0 0 - (ofPartition (rskShape σ₀)).rowLens.getD 0 0 =
        target.getD 1 0 - (ofPartition (rskShape σ₀)).rowLens.getD 1 0 := by
      rw [hget₀ 0, hget₀ 1, ite_eq_left rfl, ite_eq_right one_ne_zero, ite_eq_left (by omega),
        List.getD_eq_getElem _ 0 (by omega : 0 < target.length),
        List.getD_eq_getElem _ 0 (by omega : 1 < target.length)]
      dsimp only [m']; omega
    exact exists_isCyclicPerm_addCols
      (target.getD 0 0 - (ofPartition (rskShape σ₀)).rowLens.getD 0 0)
      (by omega) σ₀ hσ₀_cyc target htarget_sort htarget_pos hlen₀ hle₀ hdef_sort₀ hdef_eq₀ rfl
  · have heq01 : target[0]'(by omega) = target[1]'(by omega) := by
      have hp := List.pairwise_iff_getElem.mp htarget_sort.pairwise 0 1
        (by omega) (by omega) zero_lt_one
      omega
    set q := target.count (target[0]'(by omega))
    have hq2 : 2 ≤ q := by
      rcases htarget_eq : target with _ | ⟨a, _ | ⟨b, tl⟩⟩
      · rw [htarget_eq] at hlen2; simp at hlen2
      · rw [htarget_eq] at hlen2; simp at hlen2
      · have hab : a = b := by
          have := heq01; simp only [htarget_eq, List.getElem_cons_zero,
            List.getElem_cons_succ] at this; exact this
        have hq_eq : q = (a :: b :: tl).count a := by
          dsimp only [q]; simp only [htarget_eq, List.getElem_cons_zero]
        rw [hq_eq, hab, List.count_cons_self, List.count_cons_self]; omega
    have hq_le : q ≤ target.length := List.count_le_length
    let σ₀ := twoColCyclicPerm (m := q) (n := target.length + q) hq2 (by omega)
    have hσ₀_cyc : IsCyclicPerm σ₀ := isCyclicPerm_twoColCyclicPerm hq2 (by omega)
    have hσ₀_rows : (ofPartition (rskShape σ₀)).rowLens =
        List.replicate q 2 ++ List.replicate (target.length - q) 1 := by
      rw [rskShape_twoColCyclicPerm, rowLens_ofPartition_twoColPartition]
      congr 2; omega
    have hlen₀ : (ofPartition (rskShape σ₀)).rowLens.length = target.length := by
      rw [hσ₀_rows]; simp; omega
    have hlt_q_iff : ∀ i : ℕ, (hi : i < target.length) →
        (target[i] = target[0]'(by omega) ↔ i < q) := by
      intro i hi
      constructor
      · intro heqi
        have hle_i : i + 1 ≤ q := by
          have hsub : (target.take (i + 1)).count (target[0]'(by omega)) ≤ q :=
            (List.take_sublist (i + 1) target).count_le _
          have hall : target.take (i + 1) = List.replicate (i + 1) (target[0]'(by omega)) := by
            refine List.ext_getElem (by simp; omega) fun j hj₁ hj₂ ↦ ?_
            have hj_le : j ≤ i := by rw [List.length_take_of_le (by omega)] at hj₁; omega
            rw [List.getElem_take, List.getElem_replicate]
            apply le_antisymm
            · rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hjpos
              · exact le_rfl
              · exact List.pairwise_iff_getElem.mp htarget_sort.pairwise 0 j
                  (by omega) (by omega) hjpos
            · rcases eq_or_lt_of_le hj_le with rfl | hji
              · exact heqi.ge
              · exact heqi ▸ List.pairwise_iff_getElem.mp htarget_sort.pairwise j i
                  (by omega) hi hji
          rw [hall, List.count_replicate_self] at hsub; exact hsub
        omega
      · intro hiq
        by_contra hne
        have hlt_i : target[i] < target[0]'(by omega) := by
          rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hipos
          · exact absurd rfl hne
          · have hp := List.pairwise_iff_getElem.mp htarget_sort.pairwise 0 i (by omega) hi hipos
            omega
        have hdrop0 : (target.drop i).count (target[0]'(by omega)) = 0 := by
          rw [List.count_eq_zero]; intro hx
          obtain ⟨j, hj, hget_j⟩ := List.getElem_of_mem hx
          rw [List.getElem_drop] at hget_j
          rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hjpos
          · simp only [Nat.add_zero] at hget_j; exact hne hget_j
          · have hp := List.pairwise_iff_getElem.mp htarget_sort.pairwise i (i + j)
              hi (by simp at hj; omega) (by omega)
            omega
        have hcount : q = (target.take i).count (target[0]'(by omega)) := by
          have htd := congrArg (List.count (target[0]'(by omega))) (List.take_append_drop i target)
          rw [List.count_append, hdrop0, Nat.add_zero] at htd
          exact htd.symm
        have := List.count_le_length (a := target[0]'(by omega)) (l := target.take i)
        rw [List.length_take_of_le (by omega)] at this; omega
    have hget₀ : ∀ i : ℕ, (ofPartition (rskShape σ₀)).rowLens.getD i 0 =
        if i < q then 2 else if i < target.length then 1 else 0 := by
      intro i; rw [hσ₀_rows]
      by_cases hiq : i < q
      · rw [ite_eq_left hiq, List.getD_eq_getElem _ 0 (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_replicate]
      · rw [ite_eq_right hiq]
        by_cases hi : i < target.length
        · rw [ite_eq_left hi, List.getD_eq_getElem _ 0 (by simp; omega),
            List.getElem_append_right (by simp; omega), List.getElem_replicate]
        · rw [ite_eq_right hi, List.getD_eq_default _ _ (by simp; omega)]
    have hle₀ : ∀ i : ℕ, (ofPartition (rskShape σ₀)).rowLens.getD i 0 ≤ target.getD i 0 := by
      intro i; rw [hget₀]
      split_ifs with hiq hi
      · rw [List.getD_eq_getElem _ 0 (by omega), (hlt_q_iff i (by omega)).mpr hiq]; exact htop2
      · rw [List.getD_eq_getElem _ 0 hi]; exact htarget_pos _ (List.getElem_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]
    have hdef_sort₀ : (List.ofFn fun i : Fin target.length ↦
        target[i] - (ofPartition (rskShape σ₀)).rowLens.getD i 0).SortedGE := by
      refine (List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_).sortedGE
      simp only [List.length_ofFn] at hi hj
      simp only [List.getElem_ofFn, Fin.getElem_fin, hget₀]
      have hp := List.pairwise_iff_getElem.mp htarget_sort.pairwise i j hi hj hij
      split_ifs with hiq hjq hjq
      · omega
      · have heqi := (hlt_q_iff i hi).mpr hiq
        have hnej : target[j] ≠ target[0]'(by omega) := fun h ↦ hjq ((hlt_q_iff j hj).mp h)
        have hltj : target[j] < target[0]'(by omega) := by omega
        omega
      · omega
      · omega
    have hdef_eq₀ : target.getD 0 0 - (ofPartition (rskShape σ₀)).rowLens.getD 0 0 =
        target.getD 1 0 - (ofPartition (rskShape σ₀)).rowLens.getD 1 0 := by
      rw [hget₀ 0, hget₀ 1, ite_eq_left (by omega), ite_eq_left (by omega),
        List.getD_eq_getElem _ 0 (by omega : 0 < target.length),
        List.getD_eq_getElem _ 0 (by omega : 1 < target.length), heq01]
    exact exists_isCyclicPerm_addCols
      (target.getD 0 0 - (ofPartition (rskShape σ₀)).rowLens.getD 0 0)
      (by omega) σ₀ hσ₀_cyc target htarget_sort htarget_pos hlen₀ hle₀ hdef_sort₀ hdef_eq₀ rfl

/-- **Cyclic Theorem (RSK-completeness formulation)**: for every `n`, the cycle decomposition `(n)`
is RSK-complete. -/
theorem isRSKCompleteCycleType_indiscrete (n : ℕ) :
    IsRSKCompleteCycleType (Nat.Partition.indiscrete n) := by
  rw [isRSKCompleteCycleType_iff]
  intro μ h1 h2
  obtain ⟨σ, hcyc, hshape⟩ := exists_isCyclicPerm_rskShape_eq μ h1 h2
  exact ⟨σ, isCyclicPerm_iff.mp hcyc, hshape⟩

end Papers.arxiv_2301_07216
