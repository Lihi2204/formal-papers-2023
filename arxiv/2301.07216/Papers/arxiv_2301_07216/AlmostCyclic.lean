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

public import Papers.arxiv_2301_07216.Cyclic

/-!
# RSK-Completeness of Almost Cyclic Permutations (Section 4)

This module formalizes Section 4 (`sec:almost`) of Agastya Goel and Simon Rubinstein-Salzedo,
*RSK-complete Cycle Decompositions* (`arXiv:2301.07216`):

1. **Two-column almost-cyclic base case `D(m, n)` (Definition 4.6, Lemma 4.7 & Lemma 4.8)**:
   `twoColAlmostCyclicWord` and `twoColAlmostCyclicPerm` (`1 < m ≤ n / 2`, `(m, n) ≠ (2, 4)`),
   proved almost cyclic with RSK shape `(2^m, 1^{n-2m})`.
2. **Hook almost-cyclic base case `D'(n)` (Definition 4.9, Lemma 4.10 & Lemma 4.11)**:
   `hookTwoAlmostCyclicWord` and `hookTwoAlmostCyclicPerm` (`n > 1`), proved almost cyclic for
   all `n ≥ 2` and having RSK shape `(2, 1^{n-2})` for all `n ≥ 2` with `n ≠ 3` (together with the
   concrete `n = 3` counterexample `D'(3) = (3, 2, 1)` of shape `(1, 1, 1)`).
3. **RSK-completeness of almost cyclic permutations (Theorem 4.2 `Almost Cyclic Theorem`)**:
   `exists_isAlmostCyclicPerm_rskShape_eq` and `isRSKCompleteCycleType_twoRow_one_of_odd`, proving
   that almost cyclic permutations `(n - 1, 1)` achieve every non-trivial shape when `n` is odd
   (so `(n - 1, 1)` is RSK-complete for odd `n`), and every non-trivial shape except
   `(n / 2, n / 2)` when `n` is even.

## Main declarations

* `Papers.arxiv_2301_07216.twoColAlmostCyclicWord`,
  `Papers.arxiv_2301_07216.twoColAlmostCyclicPerm`,
  `Papers.arxiv_2301_07216.isAlmostCyclicPerm_twoColAlmostCyclicPerm`,
  `Papers.arxiv_2301_07216.rskShape_twoColAlmostCyclicPerm`.
* `Papers.arxiv_2301_07216.hookTwoAlmostCyclicWord`,
  `Papers.arxiv_2301_07216.hookTwoAlmostCyclicPerm`,
  `Papers.arxiv_2301_07216.isAlmostCyclicPerm_hookTwoAlmostCyclicPerm`,
  `Papers.arxiv_2301_07216.rskShape_hookTwoAlmostCyclicPerm`,
  `Papers.arxiv_2301_07216.hookTwoAlmostCyclic_three_counterexample`.
* `Papers.arxiv_2301_07216.exists_isAlmostCyclicPerm_rskShape_eq`,
  `Papers.arxiv_2301_07216.isRSKCompleteCycleType_twoRow_one_of_odd`.

## Source correspondence

Source file: `main.tex` (`arXiv:2301.07216`, `sec:almost`)

* Definition 4.6 (`D(m, n)`), Lemma 4.7, and Lemma 4.8 (`Almost Cyclic Base Case Validity`):
  `twoColAlmostCyclicWord`, `twoColAlmostCyclicPerm`,
  `isAlmostCyclicPerm_twoColAlmostCyclicPerm`, `rskShape_twoColAlmostCyclicPerm`,
  `twoColAlmostCyclic_three_seven_example`.
* Definition 4.9 (`D'(n)`), Lemma 4.10, and Lemma 4.11 (`Almost Cyclic Base Case Variation`):
  `hookTwoAlmostCyclicWord`, `hookTwoAlmostCyclicPerm`,
  `isAlmostCyclicPerm_hookTwoAlmostCyclicPerm`, `rskShape_hookTwoAlmostCyclicPerm`,
  `hookTwoAlmostCyclic_three_counterexample`.
* Theorem 4.2 (`Almost Cyclic Theorem`): `exists_isAlmostCyclicPerm_rskShape_eq`,
  `isRSKCompleteCycleType_twoRow_one_of_odd`.

## Formalization Notes

In `arXiv:2301.07216`, Section 4 (`sec:almost`), Lemma 4.11 (`Almost Cyclic Base Case Variation`)
states for all `n > 1` that `Γ(P(D'(n))) = (2, 1, …, 1)`. At `n = 3`, `w = ⌊3 / 2⌋ + 2 = 3`, so
`D'(3) = (3, 2, 1)`, which is almost cyclic (`(2, 1)`) but strictly decreasing and hence has RSK
shape `(1, 1, 1) ≠ (2, 1)` (`hookTwoAlmostCyclic_three_counterexample`). For all `n ≥ 2` with
`n ≠ 3`, `w < n` and `Γ(P(D'(n))) = (2, 1^{n-2})` holds (`rskShape_hookTwoAlmostCyclicPerm`; at
`n = 2`, `D'(2) = (1, 2)` has shape `(2)`), while at `n = 3` the shape `(2, 1)` is realized by
the almost cyclic permutation `(2, 1, 3)`.
-/

public section

open scoped List Finset

namespace Papers.arxiv_2301_07216

open List Equiv.Perm YoungDiagram TauCeti

/-! ### Two-column almost-cyclic base case `D(m, n)` -/

/-- The 1-indexed one-line word of `D(m, n)` for `1 < m ≤ n / 2` and `(m, n) ≠ (2, 4)`:
`(⌈(n + m) / 2⌉) ⊕ L'(m) ⊕ I^m(L(n - m)) ⊕ (w)`. -/
def twoColAlmostCyclicWord (m n : ℕ) : List ℕ :=
  [(n + m + 1) / 2] ++ almostCyclicGapSeq m ++
    shiftSeq m (descGapSeq (n - m)) ++ [almostCyclicGapW m]

/-- Explicit concatenation formula for `twoColAlmostCyclicWord`. -/
theorem twoColAlmostCyclicWord_def (m n : ℕ) : twoColAlmostCyclicWord m n =
    [(n + m + 1) / 2] ++ almostCyclicGapSeq m ++
      shiftSeq m (descGapSeq (n - m)) ++ [almostCyclicGapW m] := by rfl

@[simp, grind =] theorem length_twoColAlmostCyclicWord {m n : ℕ} (hm : 2 ≤ m) (h2m : 2 * m ≤ n) :
    (twoColAlmostCyclicWord m n).length = n := by
  simp [twoColAlmostCyclicWord, length_almostCyclicGapSeq m hm,
    length_descGapSeq (n - m) (by omega)]; omega

/-- For `2 ≤ m` and `2 * m ≤ n`, `twoColAlmostCyclicWord m n` is a permutation of `[1, …, n]`. -/
theorem twoColAlmostCyclicWord_perm_range' {m n : ℕ} (hm : 2 ≤ m) (h2m : 2 * m ≤ n) :
    (twoColAlmostCyclicWord m n).Perm (List.range' 1 n) := by
  have hlo : (almostCyclicGapSeq m ++ [almostCyclicGapW m]).Perm (List.range' 1 m) :=
    List.perm_append_comm.trans (cons_almostCyclicGapSeq_perm_range' hm)
  have hhi : (((n + m + 1) / 2) :: shiftSeq m (descGapSeq (n - m))).Perm
      (List.range' (m + 1) (n - m)) := by
    have hmap := (cons_descGapSeq_perm_range' (n := n - m) (by omega)).map (· + m)
    have hr : (List.range' 1 (n - m)).map (· + m) = List.range' (m + 1) (n - m) :=
      List.ext_getElem (by simp) fun i _ _ ↦ by simp; omega
    have hmid : (n - m + 1) / 2 + m = (n + m + 1) / 2 := by omega
    simpa only [shiftSeq_def, List.map_cons, hr, hmid] using hmap
  have hsplit : (twoColAlmostCyclicWord m n).Perm
      ((almostCyclicGapSeq m ++ [almostCyclicGapW m]) ++
        (((n + m + 1) / 2) :: shiftSeq m (descGapSeq (n - m)))) := by
    rw [twoColAlmostCyclicWord_def]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    have h1 := List.perm_append_comm (l₁ := [(n + m + 1) / 2])
      (l₂ := almostCyclicGapSeq m ++
        (shiftSeq m (descGapSeq (n - m)) ++ [almostCyclicGapW m]))
    refine h1.trans ?_
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    refine List.Perm.append_left _ ?_
    exact List.perm_append_comm.trans
      (List.Perm.cons (almostCyclicGapW m) (List.perm_middle.symm))
  have hrange : List.range' 1 n = List.range' 1 m ++ List.range' (m + 1) (n - m) := by
    have h1' : List.range' 1 n = List.range' 1 (m + (n - m)) := by congr 1; omega
    rw [h1', ← List.range'_append]
    congr 2; omega
  rw [hrange]
  exact hsplit.trans (hlo.append hhi)

/-- Bundled almost-cyclic two-column permutation `D(m, n) : Equiv.Perm (Fin n)` for `2 ≤ m` and
`2 * m ≤ n`. -/
def twoColAlmostCyclicPerm {m n : ℕ} (hm : 2 ≤ m) (h2m : 2 * m ≤ n) : Equiv.Perm (Fin n) :=
  ofOneLineWord (twoColAlmostCyclicWord m n) (twoColAlmostCyclicWord_perm_range' hm h2m)

@[simp] theorem oneLineWord_twoColAlmostCyclicPerm {m n : ℕ} (hm : 2 ≤ m) (h2m : 2 * m ≤ n) :
    oneLineWord (twoColAlmostCyclicPerm hm h2m) = twoColAlmostCyclicWord m n :=
  oneLineWord_ofOneLineWord _ _

/-- **Almost Cyclic Base Case Validity (almost-cyclicity)**: `twoColAlmostCyclicPerm hm h2m` is
almost cyclic. -/
theorem isAlmostCyclicPerm_twoColAlmostCyclicPerm {m n : ℕ} (hm : 2 ≤ m) (h2m : 2 * m ≤ n) :
    IsAlmostCyclicPerm (twoColAlmostCyclicPerm hm h2m) := by
  let f : Fin n → Fin n := fun i ↦
    if h1 : i.val ≤ m - 2 then
      ⟨almostCyclicPathIdx m i.val, by
        have := almostCyclicPathIdx_lt hm (by omega : i.val < m - 1); omega⟩
    else if h2 : i.val ≤ n - 3 then
      ⟨m + descGapPathIdx (n - m) (i.val - (m - 1)), by
        have := descGapPathIdx_lt (n := n - m) (by omega)
          (by omega : i.val - (m - 1) < n - m - 1); omega⟩
    else if h3 : i.val = n - 2 then ⟨n - 1, by omega⟩
    else ⟨m / 2, by omega⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    have hlt_a := a.isLt; have hlt_b := b.isLt
    dsimp only [f] at hab
    split_ifs at hab with ha1 ha2 ha3 hb1 hb2 hb3 hb1 hb2 hb3 hb1 hb2 hb3 hb1 hb2 hb3
    all_goals try (have := congrArg Fin.val hab; dsimp only at this; omega)
    · have hval : almostCyclicPathIdx m a.val = almostCyclicPathIdx m b.val :=
        congrArg Fin.val hab
      exact Fin.ext (almostCyclicPathIdx_injective hm (by omega) (by omega) hval)
    · have := congrArg Fin.val hab; dsimp only at this
      have := almostCyclicPathIdx_lt hm (by omega : a.val < m - 1); omega
    · have := congrArg Fin.val hab; dsimp only at this
      have := almostCyclicPathIdx_lt hm (by omega : a.val < m - 1); omega
    · have := congrArg Fin.val hab; dsimp only at this
      exact absurd this (almostCyclicPathIdx_ne_half a.val hm)
    · have := congrArg Fin.val hab; dsimp only at this
      have := almostCyclicPathIdx_lt hm (by omega : b.val < m - 1); omega
    · have hval : descGapPathIdx (n - m) (a.val - (m - 1)) =
          descGapPathIdx (n - m) (b.val - (m - 1)) := by
        have := congrArg Fin.val hab; dsimp only at this; omega
      have hidx : (⟨a.val - (m - 1), by omega⟩ : Fin (n - m - 1)) =
          ⟨b.val - (m - 1), by omega⟩ :=
        descGapPathIdx_injective (n := n - m) (by omega) (Fin.ext (by dsimp only; exact hval))
      have := congrArg Fin.val hidx; dsimp only at this; exact Fin.ext (by omega)
    · have := congrArg Fin.val hab; dsimp only at this
      have := descGapPathIdx_lt (n := n - m) (by omega)
        (by omega : a.val - (m - 1) < n - m - 1); omega
    · have := congrArg Fin.val hab; dsimp only at this
      have := almostCyclicPathIdx_lt hm (by omega : b.val < m - 1); omega
    · have := congrArg Fin.val hab; dsimp only at this
      have := descGapPathIdx_lt (n := n - m) (by omega)
        (by omega : b.val - (m - 1) < n - m - 1); omega
    · have := congrArg Fin.val hab; dsimp only at this
      exact absurd this.symm (almostCyclicPathIdx_ne_half b.val hm)
  let v : Equiv.Perm (Fin n) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩)
  have hfp := almostCyclicGapSeq_fixed_and_path ((n + m + 1) / 2) hm
  refine isAlmostCyclicPerm_of_fixed_and_cycle (by omega) (v := v) ?_ (fun i hi ↦ ?_) (fun _ ↦ ?_)
  · apply Fin.ext
    have hv : (v ⟨n - 1, by omega⟩).val = m / 2 := by
      simp only [v, Equiv.ofBijective_apply, f, show ¬ n - 1 ≤ m - 2 by omega,
        show ¬ n - 1 ≤ n - 3 by omega, show ¬ n - 1 = n - 2 by omega, ↓reduceDIte]
    have harg : v ⟨n - 1, by omega⟩ = ⟨m / 2, by omega⟩ := Fin.ext hv
    rw [harg]
    have hval := val_ofOneLineWord (twoColAlmostCyclicWord m n)
      (twoColAlmostCyclicWord_perm_range' hm h2m) ⟨m / 2, by omega⟩
    have hget : (twoColAlmostCyclicWord m n)[m / 2]'(by
        rw [length_twoColAlmostCyclicWord hm h2m]; omega) =
        (((n + m + 1) / 2) :: almostCyclicGapSeq m)[m / 2]'(by
          simp [length_almostCyclicGapSeq m hm]; omega) := by
      calc (twoColAlmostCyclicWord m n)[m / 2]'(by
            rw [length_twoColAlmostCyclicWord hm h2m]; omega)
          = ((([(n + m + 1) / 2] ++ almostCyclicGapSeq m) ++
              shiftSeq m (descGapSeq (n - m))) ++ [almostCyclicGapW m])[m / 2]'(by
                rw [← twoColAlmostCyclicWord_def, length_twoColAlmostCyclicWord hm h2m]; omega) :=
              rfl
        _ = (([(n + m + 1) / 2] ++ almostCyclicGapSeq m) ++
              shiftSeq m (descGapSeq (n - m)))[m / 2]'(by
                simp [length_almostCyclicGapSeq m hm,
                  length_descGapSeq (n - m) (by omega)]; omega) :=
              List.getElem_append_left _
        _ = ([(n + m + 1) / 2] ++ almostCyclicGapSeq m)[m / 2]'(by
              simp [length_almostCyclicGapSeq m hm]; omega) :=
              List.getElem_append_left _
        _ = (((n + m + 1) / 2) :: almostCyclicGapSeq m)[m / 2]'(by
              simp [length_almostCyclicGapSeq m hm]; omega) := rfl
    dsimp only [twoColAlmostCyclicPerm]; rw [hval, hget, hfp.1.2]; omega
  · apply Fin.ext
    have hvi : v ⟨i, by omega⟩ = f ⟨i, by omega⟩ := rfl
    have hvi1 : v ⟨i + 1, by omega⟩ = f ⟨i + 1, by omega⟩ := rfl
    rw [hvi, hvi1]
    by_cases hi1 : i ≤ m - 2
    · simp only [f, hi1, ↓reduceDIte]
      have hlt_m : almostCyclicPathIdx m i < m := almostCyclicPathIdx_lt hm (by omega : i < m - 1)
      have hval := val_ofOneLineWord (twoColAlmostCyclicWord m n)
        (twoColAlmostCyclicWord_perm_range' hm h2m) ⟨almostCyclicPathIdx m i, by omega⟩
      have hget : (twoColAlmostCyclicWord m n)[almostCyclicPathIdx m i]'(by
          rw [length_twoColAlmostCyclicWord hm h2m]; omega) =
          (((n + m + 1) / 2) :: almostCyclicGapSeq m)[almostCyclicPathIdx m i]'(by
            simp [length_almostCyclicGapSeq m hm]; omega) := by
        calc (twoColAlmostCyclicWord m n)[almostCyclicPathIdx m i]'(by
              rw [length_twoColAlmostCyclicWord hm h2m]; omega)
            = ((([(n + m + 1) / 2] ++ almostCyclicGapSeq m) ++
                shiftSeq m (descGapSeq (n - m))) ++ [almostCyclicGapW m])[almostCyclicPathIdx m i]'(
                  by rw [← twoColAlmostCyclicWord_def, length_twoColAlmostCyclicWord hm h2m]
                     omega) := rfl
          _ = (([(n + m + 1) / 2] ++ almostCyclicGapSeq m) ++
                shiftSeq m (descGapSeq (n - m)))[almostCyclicPathIdx m i]'(by
                  simp [length_almostCyclicGapSeq m hm,
                    length_descGapSeq (n - m) (by omega)]; omega) :=
                List.getElem_append_left _
          _ = ([(n + m + 1) / 2] ++ almostCyclicGapSeq m)[almostCyclicPathIdx m i]'(by
                simp [length_almostCyclicGapSeq m hm]; omega) :=
                List.getElem_append_left _
          _ = (((n + m + 1) / 2) :: almostCyclicGapSeq m)[almostCyclicPathIdx m i]'(by
                simp [length_almostCyclicGapSeq m hm]; omega) := rfl
      dsimp only [twoColAlmostCyclicPerm]; rw [hval, hget]
      by_cases hi1' : i + 1 ≤ m - 2
      · simp only [hi1', ↓reduceDIte]
        rw [hfp.2 i (by omega : i + 1 < m - 1)]; omega
      · have heq_m2 : i = m - 2 := by omega
        rw [dite_eq_right (fun h ↦ absurd h hi1'), dite_eq_left (by omega : i + 1 ≤ n - 3)]
        simp only [heq_m2, almostCyclicPathIdx_last hm,
          show m - 2 + 1 - (m - 1) = 0 by omega,
          descGapPathIdx_zero (n := n - m) (by omega)]
        simp; omega
    · simp only [f, hi1, show i ≤ n - 3 by omega, show ¬ i + 1 ≤ m - 2 by omega, ↓reduceDIte]
      set j := descGapPathIdx (n - m) (i - (m - 1))
      have hj_lt : j < n - m - 1 := descGapPathIdx_lt (n := n - m) (by omega) (by omega)
      have hlt_n : m + j < n := by omega
      have hval := val_ofOneLineWord (twoColAlmostCyclicWord m n)
        (twoColAlmostCyclicWord_perm_range' hm h2m) ⟨m + j, hlt_n⟩
      have hget : (twoColAlmostCyclicWord m n)[m + j]'(
          by rw [length_twoColAlmostCyclicWord hm h2m]; exact hlt_n) =
          (descGapSeq (n - m))[j]'(by
            rw [length_descGapSeq (n - m) (by omega)]; omega) + m := by
        calc (twoColAlmostCyclicWord m n)[m + j]'(by
              rw [length_twoColAlmostCyclicWord hm h2m]; exact hlt_n)
            = ((([(n + m + 1) / 2] ++ almostCyclicGapSeq m) ++
                shiftSeq m (descGapSeq (n - m))) ++ [almostCyclicGapW m])[m + j]'(by
                  rw [← twoColAlmostCyclicWord_def, length_twoColAlmostCyclicWord hm h2m]
                  exact hlt_n) := rfl
          _ = (([(n + m + 1) / 2] ++ almostCyclicGapSeq m) ++
                shiftSeq m (descGapSeq (n - m)))[m + j]'(by
                  simp [length_almostCyclicGapSeq m hm,
                    length_descGapSeq (n - m) (by omega)]; omega) :=
                List.getElem_append_left _
          _ = (shiftSeq m (descGapSeq (n - m)))[m + j -
                ([(n + m + 1) / 2] ++ almostCyclicGapSeq m).length]'(by
                  simp [length_almostCyclicGapSeq m hm,
                    length_descGapSeq (n - m) (by omega)]; omega) :=
                List.getElem_append_right (by simp [length_almostCyclicGapSeq m hm]; omega)
          _ = (descGapSeq (n - m))[j]'(by
                rw [length_descGapSeq (n - m) (by omega)]; omega) + m := by
                have hsub_len : m + j - ([(n + m + 1) / 2] ++ almostCyclicGapSeq m).length = j := by
                  simp [length_almostCyclicGapSeq m hm]; omega
                rw [getElem_shiftSeq]; congr 2
      dsimp only [twoColAlmostCyclicPerm]; rw [hval, hget]
      by_cases hi2' : i + 1 ≤ n - 3
      · simp only [hi2', ↓reduceDIte]
        dsimp only [j]
        rw [descGapSeq_step (n := n - m) (by omega) (by omega : i - (m - 1) + 1 < n - m - 1)]
        have hsub : i + 1 - (m - 1) = i - (m - 1) + 1 := by omega
        rw [hsub]; omega
      · have heq_n3 : i = n - 3 := by omega
        rw [dite_eq_right (fun h ↦ absurd h hi2'), dite_eq_left (by omega : i + 1 = n - 2)]
        have hj0 : j = 0 := by
          dsimp only [j]
          rw [heq_n3, show n - 3 - (m - 1) = n - m - 2 by omega,
            descGapPathIdx_last (n := n - m) (by omega)]
        have hget0 : (descGapSeq (n - m))[j]'(by
            rw [length_descGapSeq (n - m) (by omega)]; omega) =
            (descGapSeq (n - m))[0]'(by
              rw [length_descGapSeq (n - m) (by omega)]; omega) := by congr 1
        rw [hget0, getElem_descGapSeq (by omega)
          (by rw [length_descGapSeq (n - m) (by omega)]; omega),
          ite_eq_left (by omega : 0 < (n - m) / 2)]
        dsimp only; omega
  · apply Fin.ext
    have hv_last : (v ⟨n - 2, by omega⟩).val = n - 1 := by
      simp only [v, Equiv.ofBijective_apply, f, show ¬ n - 2 ≤ m - 2 by omega,
        show ¬ n - 2 ≤ n - 3 by omega, ↓reduceDIte]
    have hv_zero : (v ⟨0, by omega⟩).val = almostCyclicGapW m - 1 := by
      simp only [v, Equiv.ofBijective_apply, f, show 0 ≤ m - 2 by omega, ↓reduceDIte,
        almostCyclicPathIdx_zero hm]
    have harg : v ⟨n - 2, by omega⟩ = ⟨n - 1, by omega⟩ := Fin.ext hv_last
    rw [harg, hv_zero]
    have hval := val_ofOneLineWord (twoColAlmostCyclicWord m n)
      (twoColAlmostCyclicWord_perm_range' hm h2m) ⟨n - 1, by omega⟩
    have hget : (twoColAlmostCyclicWord m n)[n - 1]'(by
        rw [length_twoColAlmostCyclicWord hm h2m]; omega) = almostCyclicGapW m := by
      calc (twoColAlmostCyclicWord m n)[n - 1]'(by
            rw [length_twoColAlmostCyclicWord hm h2m]; omega)
          = ((([(n + m + 1) / 2] ++ almostCyclicGapSeq m) ++
              shiftSeq m (descGapSeq (n - m))) ++ [almostCyclicGapW m])[n - 1]'(by
                rw [← twoColAlmostCyclicWord_def, length_twoColAlmostCyclicWord hm h2m]; omega) :=
              rfl
        _ = [almostCyclicGapW m][n - 1 - (([(n + m + 1) / 2] ++ almostCyclicGapSeq m) ++
              shiftSeq m (descGapSeq (n - m))).length]'(by
                simp [length_almostCyclicGapSeq m hm,
                  length_descGapSeq (n - m) (by omega)]; omega) :=
              List.getElem_append_right (by
                simp [length_almostCyclicGapSeq m hm,
                  length_descGapSeq (n - m) (by omega)]; omega)
        _ = almostCyclicGapW m := by simp
    dsimp only [twoColAlmostCyclicPerm]; rw [hval, hget]

/-- **Almost Cyclic Base Case Validity (RSK shape)**: for `2 ≤ m`, `2 * m ≤ n`, and `m = 2 → 4 < n`,
`rskShape (twoColAlmostCyclicPerm hm h2m) = twoColPartition m n h2m`. -/
theorem rskShape_twoColAlmostCyclicPerm {m n : ℕ} (hm : 2 ≤ m) (h2m : 2 * m ≤ n)
    (hne24 : m = 2 → 4 < n) :
    rskShape (twoColAlmostCyclicPerm hm h2m) = twoColPartition m n h2m := by
  have hnm2 : 2 ≤ n - m := by
    by_cases hm2 : m = 2
    · subst hm2; have := hne24 rfl; omega
    · omega
  let b₁ := [(n + m + 1) / 2] ++ almostCyclicGapSeq m
  let b₂ := shiftSeq m (descGapSeq (n - m)) ++ [almostCyclicGapW m]
  have hsplit : twoColAlmostCyclicWord m n = b₁ ++ b₂ := by
    dsimp only [twoColAlmostCyclicWord, b₁, b₂]; simp [List.append_assoc]
  have hb₁_len : b₁.length = m := by simp [b₁, length_almostCyclicGapSeq m hm]; omega
  have hb₂_len : b₂.length = n - m := by
    simp [b₂, length_descGapSeq (n - m) (by omega)]; omega
  have hb₁_gt : b₁.SortedGT := by
    dsimp only [b₁]
    rw [List.singleton_append, List.sortedGT_cons]
    refine ⟨fun x hx ↦ ?_, sortedGT_almostCyclicGapSeq hm⟩
    have hmem := (cons_almostCyclicGapSeq_perm_range' hm).mem_iff.mp (List.mem_cons_of_mem _ hx)
    obtain ⟨k, hk, rfl⟩ := List.mem_range'.mp hmem
    omega
  have hb₂_gt : b₂.SortedGT := by
    dsimp only [b₂]
    rw [List.sortedGT_append]
    refine ⟨?_, List.sortedGT_cons.mpr ⟨by simp, List.sortedGT_nil⟩, fun a ha b hb ↦ ?_⟩
    · rw [shiftSeq_def, List.sortedGT_iff_pairwise, List.pairwise_map]
      exact (sortedGT_descGapSeq (n - m)).pairwise.imp fun h ↦ Nat.add_lt_add_right h m
    · rw [List.mem_singleton.mp hb]
      obtain ⟨y, hy, rfl⟩ := mem_shiftSeq_iff.mp ha
      have := (mem_descGapSeq_bounds (by omega) hy).1
      have := (almostCyclicGapW_bounds hm).2
      omega
  have hrow : (ofPartition (rskShape (twoColAlmostCyclicPerm hm h2m))).rowLen 0 = 2 := by
    apply le_antisymm
    · obtain ⟨s, hs, hsort, hlen_s⟩ :=
        (exists_sortedLT_sublist_oneLineWord_iff (twoColAlmostCyclicPerm hm h2m)
          ((ofPartition (rskShape (twoColAlmostCyclicPerm hm h2m))).rowLen 0)).mpr le_rfl
      rw [oneLineWord_twoColAlmostCyclicPerm, hsplit] at hs
      obtain ⟨s₁, s₂, rfl, hs₁, hs₂⟩ := List.sublist_append_iff.mp hs
      obtain ⟨h1, h2, _⟩ := List.sortedLT_append.mp hsort
      have hl₁ := length_le_one_of_sublist_of_sortedGT_of_sortedLT hb₁_gt hs₁ h1
      have hl₂ := length_le_one_of_sublist_of_sortedGT_of_sortedLT hb₂_gt hs₂ h2
      rw [List.length_append] at hlen_s; omega
    · rw [← exists_sortedLT_sublist_oneLineWord_iff, oneLineWord_twoColAlmostCyclicPerm]
      have h1_in_b₁ : 1 ∈ b₁ ∨ 2 ∈ b₁ := by
        by_cases hm2 : m = 2
        · subst hm2; right
          simp only [b₁, List.singleton_append, List.mem_cons]
          right
          rw [almostCyclicGapSeq_def, almostCyclicGapW_def]; decide
        · left
          simp only [b₁, List.singleton_append, List.mem_cons]
          right
          have hw_gt1 : 1 < almostCyclicGapW m := by rw [almostCyclicGapW_def]; omega
          have hlt_m2 : m - 2 < (almostCyclicGapSeq m).length := by
            rw [length_almostCyclicGapSeq m hm]; omega
          have hget := getElem_almostCyclicGapSeq hm (j := m - 2) hlt_m2
          rw [ite_eq_right (by omega : ¬ m - 2 < m - almostCyclicGapW m),
            show m - 1 - (m - 2) = 1 by omega] at hget
          have hmem := List.getElem_mem hlt_m2
          rwa [hget] at hmem
      have hn_in_b₂ : n ∈ b₂ := by
        simp only [b₂, List.mem_append, mem_shiftSeq_iff]
        left; refine ⟨n - m, ?_, by omega⟩
        have h0lt : 0 < (descGapSeq (n - m)).length := by
          rw [length_descGapSeq (n - m) (by omega)]; omega
        have hget := getElem_descGapSeq (n := n - m) (j := 0) (by omega) h0lt
        rw [ite_eq_left (by omega : 0 < (n - m) / 2), Nat.sub_zero] at hget
        have hmem := List.getElem_mem h0lt
        rwa [hget] at hmem
      have hsubn : [n] <+ b₂ := List.singleton_sublist.mpr hn_in_b₂
      rcases h1_in_b₁ with h1 | h2
      · refine ⟨[1, n], hsplit ▸ (List.singleton_sublist.mpr h1).append hsubn,
          List.sortedLT_cons.mpr ⟨fun x hx ↦ by rw [List.mem_singleton.mp hx]; omega,
            List.sortedLT_cons.mpr ⟨by simp, List.sortedLT_nil⟩⟩, rfl⟩
      · refine ⟨[2, n], hsplit ▸ (List.singleton_sublist.mpr h2).append hsubn,
          List.sortedLT_cons.mpr ⟨fun x hx ↦ by rw [List.mem_singleton.mp hx]; omega,
            List.sortedLT_cons.mpr ⟨by simp, List.sortedLT_nil⟩⟩, rfl⟩
  have hcol : (ofPartition (rskShape (twoColAlmostCyclicPerm hm h2m))).colLen 0 = n - m := by
    apply le_antisymm
    · obtain ⟨s, hs, hsort, hlen_s⟩ :=
        (exists_sortedGT_sublist_oneLineWord_iff (twoColAlmostCyclicPerm hm h2m)
          ((ofPartition (rskShape (twoColAlmostCyclicPerm hm h2m))).colLen 0)).mpr le_rfl
      rw [oneLineWord_twoColAlmostCyclicPerm, hsplit] at hs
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
          have hb_mem' : (∃ z ∈ descGapSeq (n - m), z + m = b) ∨ b = almostCyclicGapW m := by
            simpa only [b₂, List.mem_append, mem_shiftSeq_iff, List.mem_singleton] using hb_mem
          have hs_sub_len : (a :: s₁' ++ b :: s₂').length ≤ n - m := by
            rcases hb_mem' with ⟨z, hz, rfl⟩ | rfl
            · -- `b = z + m ≥ m + 1`: `a = (n + m + 1) / 2` and `s₁' = []`.
              have hzb := (mem_descGapSeq_bounds (by omega) hz).1
              have ha_top : a = (n + m + 1) / 2 := by
                simp only [b₁, List.singleton_append, List.mem_cons] at ha_mem
                rcases ha_mem with rfl | ha_mem
                · rfl
                · have hm_mem := (cons_almostCyclicGapSeq_perm_range' hm).mem_iff.mp
                    (List.mem_cons_of_mem _ ha_mem)
                  obtain ⟨k, _, rfl⟩ := List.mem_range'.mp hm_mem
                  omega
              have hs₁'_nil : s₁' = [] := by
                rcases s₁' with _ | ⟨a', s₁''⟩
                · rfl
                · have ha'_lt : a' < a := (List.sortedGT_cons.mp h1).1 a' List.mem_cons_self
                  have ha'_mem : a' ∈ b₁ := hs₁.subset (List.mem_cons_of_mem _ List.mem_cons_self)
                  simp only [b₁, List.singleton_append, List.mem_cons] at ha'_mem
                  have ha'_le : a' ≤ m := by
                    rcases ha'_mem with rfl | ha'_mem
                    · omega
                    · have hm_mem := (cons_almostCyclicGapSeq_perm_range' hm).mem_iff.mp
                        (List.mem_cons_of_mem _ ha'_mem)
                      obtain ⟨k, _, rfl⟩ := List.mem_range'.mp hm_mem
                      omega
                  have ha'_gt_b : z + m < a' :=
                    hcross a' (List.mem_cons_of_mem _ List.mem_cons_self) (z + m) List.mem_cons_self
                  omega
              subst hs₁'_nil
              have hsub_s2 : ((z + m) :: s₂').length ≤ (n - m - 1) / 2 + 1 := by
                have hcard : ((z + m) :: s₂').toFinset.card ≤
                    (insert (almostCyclicGapW m) (Finset.Ico (m + 1) ((n + m + 1) / 2))).card := by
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
                have hle_ins :
                    (insert (almostCyclicGapW m) (Finset.Ico (m + 1) ((n + m + 1) / 2))).card ≤
                      (Finset.Ico (m + 1) ((n + m + 1) / 2)).card + 1 :=
                  Finset.card_insert_le _ _
                rw [List.toFinset_card_of_nodup h2.nodup] at hcard
                rw [Nat.card_Ico] at hle_ins
                omega
              simp only [List.cons_append, List.nil_append, List.length_cons] at hsub_s2 ⊢
              omega
            · -- `b = almostCyclicGapW m`: `s₂' = []`.
              have hs₂'_nil : s₂' = [] := by
                rcases s₂' with _ | ⟨b', s₂''⟩
                · rfl
                · have hb'_lt : b' < almostCyclicGapW m :=
                    (List.sortedGT_cons.mp h2).1 b' List.mem_cons_self
                  have hb'_mem : b' ∈ b₂ := hs₂.subset (List.mem_cons_of_mem _ List.mem_cons_self)
                  simp only [b₂, List.mem_append, mem_shiftSeq_iff, List.mem_singleton] at hb'_mem
                  rcases hb'_mem with ⟨z, hz, rfl⟩ | rfl
                  · have := (mem_descGapSeq_bounds (by omega) hz).1
                    have := (almostCyclicGapW_bounds hm).2; omega
                  · omega
              subst hs₂'_nil
              by_cases hm2 : m = 2
              · have h4n := hne24 hm2
                have hl1 : (a :: s₁').length ≤ b₁.length := hs₁.length_le
                simp only [List.length_append, List.length_singleton]; omega
              · have hm3 : 3 ≤ m := by omega
                have hw_gt1 : 1 < almostCyclicGapW m := by rw [almostCyclicGapW_def]; omega
                have h1_notMem : 1 ∉ a :: s₁' := fun h1m ↦ by
                  have := hcross 1 h1m (almostCyclicGapW m) List.mem_cons_self; omega
                have h1_in_b₁ : 1 ∈ b₁ := by
                  simp only [b₁, List.singleton_append, List.mem_cons]
                  right
                  have hlt_m2 : m - 2 < (almostCyclicGapSeq m).length := by
                    rw [length_almostCyclicGapSeq m hm]; omega
                  have hget := getElem_almostCyclicGapSeq hm (j := m - 2) hlt_m2
                  rw [ite_eq_right (by omega : ¬ m - 2 < m - almostCyclicGapW m),
                    show m - 1 - (m - 2) = 1 by omega] at hget
                  have hmem := List.getElem_mem hlt_m2
                  rwa [hget] at hmem
                have hlen1 : (a :: s₁').length ≤ m - 1 := by
                  have hcard : (a :: s₁').toFinset.card ≤ (b₁.toFinset.erase 1).card := by
                    apply Finset.card_le_card
                    intro x hx
                    rw [List.mem_toFinset] at hx
                    rw [Finset.mem_erase, List.mem_toFinset]
                    exact ⟨fun h1x ↦ h1_notMem (h1x ▸ hx), hs₁.subset hx⟩
                  rw [List.toFinset_card_of_nodup h1.nodup,
                    Finset.card_erase_of_mem (List.mem_toFinset.mpr h1_in_b₁)] at hcard
                  have hb1_card : b₁.toFinset.card ≤ b₁.length := List.toFinset_card_le b₁
                  omega
                simp only [List.length_append, List.length_singleton]; omega
          omega
    · rw [← exists_sortedGT_sublist_oneLineWord_iff, oneLineWord_twoColAlmostCyclicPerm, hsplit]
      exact ⟨b₂, List.sublist_append_right b₁ b₂, hb₂_gt, hb₂_len⟩
  exact eq_twoColPartition_of_rowLen_zero_of_colLen_zero h2m hrow hcol

/-- Concrete benchmark on `D(3, 7)`: almost cyclic with one-line word `[5, 2, 1, 7, 6, 4, 3]`. -/
theorem twoColAlmostCyclic_three_seven_example :
    twoColAlmostCyclicWord 3 7 = [5, 2, 1, 7, 6, 4, 3] ∧
      IsAlmostCyclicPerm (twoColAlmostCyclicPerm (by decide : 2 ≤ 3) (by decide : 2 * 3 ≤ 7)) :=
  ⟨by
    rw [twoColAlmostCyclicWord_def, almostCyclicGapSeq_def, almostCyclicGapW_def,
      shiftSeq_def, descGapSeq_def]
    decide,
    isAlmostCyclicPerm_twoColAlmostCyclicPerm (by decide) (by decide)⟩

/-! ### Hook almost-cyclic base case `D'(n)` and the `n = 3` counterexample -/

/-- The 1-indexed one-line word of `D'(n)` for `n > 1`: `(w) ⊕ L'(n)`. -/
def hookTwoAlmostCyclicWord (n : ℕ) : List ℕ :=
  almostCyclicGapW n :: almostCyclicGapSeq n

/-- Explicit cons formula for `hookTwoAlmostCyclicWord`. -/
theorem hookTwoAlmostCyclicWord_def (n : ℕ) : hookTwoAlmostCyclicWord n =
    almostCyclicGapW n :: almostCyclicGapSeq n := by rfl

@[simp, grind =] theorem length_hookTwoAlmostCyclicWord {n : ℕ} (hn : 2 ≤ n) :
    (hookTwoAlmostCyclicWord n).length = n := by
  simp [hookTwoAlmostCyclicWord, length_almostCyclicGapSeq n hn]; omega

/-- For `2 ≤ n`, `hookTwoAlmostCyclicWord n` is a permutation of `[1, …, n]`. -/
theorem hookTwoAlmostCyclicWord_perm_range' {n : ℕ} (hn : 2 ≤ n) :
    (hookTwoAlmostCyclicWord n).Perm (List.range' 1 n) :=
  cons_almostCyclicGapSeq_perm_range' hn

/-- Bundled almost-cyclic permutation `D'(n) : Equiv.Perm (Fin n)` for `2 ≤ n`. -/
def hookTwoAlmostCyclicPerm {n : ℕ} (hn : 2 ≤ n) : Equiv.Perm (Fin n) :=
  ofOneLineWord (hookTwoAlmostCyclicWord n) (hookTwoAlmostCyclicWord_perm_range' hn)

@[simp] theorem oneLineWord_hookTwoAlmostCyclicPerm {n : ℕ} (hn : 2 ≤ n) :
    oneLineWord (hookTwoAlmostCyclicPerm hn) = hookTwoAlmostCyclicWord n :=
  oneLineWord_ofOneLineWord _ _

/-- **Almost Cyclic Base Case Variation (almost-cyclicity)**: `hookTwoAlmostCyclicPerm hn` is
almost cyclic for all `2 ≤ n`. -/
theorem isAlmostCyclicPerm_hookTwoAlmostCyclicPerm {n : ℕ} (hn : 2 ≤ n) :
    IsAlmostCyclicPerm (hookTwoAlmostCyclicPerm hn) := by
  let f : Fin n → Fin n := fun i ↦
    if h1 : i.val ≤ n - 2 then
      ⟨almostCyclicPathIdx n i.val, almostCyclicPathIdx_lt hn (by omega)⟩
    else ⟨n / 2, by omega⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    have hlt_a := a.isLt; have hlt_b := b.isLt
    dsimp only [f] at hab
    split_ifs at hab with ha hb hb
    · exact Fin.ext (almostCyclicPathIdx_injective hn (by omega) (by omega) (congrArg Fin.val hab))
    · exact absurd (congrArg Fin.val hab) (almostCyclicPathIdx_ne_half a.val hn)
    · exact absurd (congrArg Fin.val hab).symm (almostCyclicPathIdx_ne_half b.val hn)
    · exact Fin.ext (by omega)
  let v : Equiv.Perm (Fin n) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩)
  have hfp := almostCyclicGapSeq_fixed_and_path (almostCyclicGapW n) hn
  refine isAlmostCyclicPerm_of_fixed_and_cycle hn (v := v) ?_ (fun i hi ↦ ?_) (fun _ ↦ ?_)
  · apply Fin.ext
    have hv : (v ⟨n - 1, by omega⟩).val = n / 2 := by
      simp only [v, Equiv.ofBijective_apply, f, show ¬ n - 1 ≤ n - 2 by omega, ↓reduceDIte]
    have harg : v ⟨n - 1, by omega⟩ = ⟨n / 2, by omega⟩ := Fin.ext hv
    rw [harg]
    have hval := val_ofOneLineWord (hookTwoAlmostCyclicWord n)
      (hookTwoAlmostCyclicWord_perm_range' hn) ⟨n / 2, by omega⟩
    have hget : (hookTwoAlmostCyclicWord n)[n / 2]'(by
        rw [length_hookTwoAlmostCyclicWord hn]; omega) =
        (almostCyclicGapW n :: almostCyclicGapSeq n)[n / 2]'(by
          simp [length_almostCyclicGapSeq n hn]; omega) := rfl
    dsimp only [hookTwoAlmostCyclicPerm]; rw [hval, hget, hfp.1.2]; omega
  · apply Fin.ext
    have hvi : v ⟨i, by omega⟩ = f ⟨i, by omega⟩ := rfl
    have hvi1 : v ⟨i + 1, by omega⟩ = f ⟨i + 1, by omega⟩ := rfl
    rw [hvi, hvi1]
    simp only [f, show i ≤ n - 2 by omega, show i + 1 ≤ n - 2 by omega, ↓reduceDIte]
    have hval := val_ofOneLineWord (hookTwoAlmostCyclicWord n)
      (hookTwoAlmostCyclicWord_perm_range' hn)
      ⟨almostCyclicPathIdx n i, almostCyclicPathIdx_lt hn (by omega)⟩
    have hget : (hookTwoAlmostCyclicWord n)[almostCyclicPathIdx n i]'(by
        rw [length_hookTwoAlmostCyclicWord hn]; exact almostCyclicPathIdx_lt hn (by omega)) =
        (almostCyclicGapW n :: almostCyclicGapSeq n)[almostCyclicPathIdx n i]'(by
          simp [length_almostCyclicGapSeq n hn]
          have := almostCyclicPathIdx_lt hn (by omega : i < n - 1); omega) := rfl
    dsimp only [hookTwoAlmostCyclicPerm]; rw [hval, hget, hfp.2 i (by omega)]; omega
  · apply Fin.ext
    have hv_last : (v ⟨n - 2, by omega⟩).val = 0 := by
      simp only [v, Equiv.ofBijective_apply, f, le_rfl, ↓reduceDIte, almostCyclicPathIdx_last hn]
    have hv_zero : (v ⟨0, by omega⟩).val = almostCyclicGapW n - 1 := by
      simp only [v, Equiv.ofBijective_apply, f, show 0 ≤ n - 2 by omega, ↓reduceDIte,
        almostCyclicPathIdx_zero hn]
    have harg : v ⟨n - 2, by omega⟩ = ⟨0, by omega⟩ := Fin.ext hv_last
    rw [harg, hv_zero]
    have hval := val_ofOneLineWord (hookTwoAlmostCyclicWord n)
      (hookTwoAlmostCyclicWord_perm_range' hn) ⟨0, by omega⟩
    have hget : (hookTwoAlmostCyclicWord n)[0]'(by
        rw [length_hookTwoAlmostCyclicWord hn]; omega) = almostCyclicGapW n := by
      calc (hookTwoAlmostCyclicWord n)[0]'(by rw [length_hookTwoAlmostCyclicWord hn]; omega)
          = (almostCyclicGapW n :: almostCyclicGapSeq n)[0]'(by simp) := rfl
        _ = almostCyclicGapW n := rfl
    dsimp only [hookTwoAlmostCyclicPerm]; rw [hval, hget]

/-- **Counterexample at `n = 3` to the unguarded `D'(n)` RSK-shape claim**: `D'(3) = [3, 2, 1]` is
almost cyclic, yet its RSK shape is `(1, 1, 1)` rather than `(2, 1)`. -/
theorem hookTwoAlmostCyclic_three_counterexample :
    hookTwoAlmostCyclicWord 3 = [3, 2, 1] ∧
      IsAlmostCyclicPerm (hookTwoAlmostCyclicPerm (by decide : 2 ≤ 3)) ∧
      rskShape (hookTwoAlmostCyclicPerm (by decide : 2 ≤ 3)) = TauCeti.Nat.Partition.ones 3 ∧
      rskShape (hookTwoAlmostCyclicPerm (by decide : 2 ≤ 3)) ≠
        hookPartition 2 3 (by decide) (by decide) := by
  have hw3 : hookTwoAlmostCyclicWord 3 = [3, 2, 1] := by
    rw [hookTwoAlmostCyclicWord_def, almostCyclicGapSeq_def, almostCyclicGapW_def]; decide
  have hrev :
      ∀ i : Fin 3, ((hookTwoAlmostCyclicPerm (by decide : 2 ≤ 3)) i).val + i.val + 1 = 3 := by
    intro i
    have hval := val_ofOneLineWord (hookTwoAlmostCyclicWord 3)
      (hookTwoAlmostCyclicWord_perm_range' (by decide : 2 ≤ 3)) i
    have hget : (hookTwoAlmostCyclicWord 3)[i.val]'(by
        rw [length_hookTwoAlmostCyclicWord (by decide)]; exact i.isLt) =
        [3, 2, 1][i.val]'(by exact i.isLt) := by simp [hw3]
    dsimp only [hookTwoAlmostCyclicPerm]
    rw [hval, hget]
    fin_cases i <;> decide
  refine ⟨hw3, isAlmostCyclicPerm_hookTwoAlmostCyclicPerm (by decide),
    (rskShape_eq_ones_iff _).mpr hrev, ?_⟩
  intro h
  have h1 : (rskShape (hookTwoAlmostCyclicPerm (by decide : 2 ≤ 3))).parts.card = 3 := by
    rw [(rskShape_eq_ones_iff _).mpr hrev, TauCeti.Nat.Partition.ones_parts,
      Multiset.card_replicate]
  rw [h, hookPartition_def] at h1; simp at h1

/-- **Repaired Almost Cyclic Base Case Variation (RSK shape)**: for every `2 ≤ n` with `n ≠ 3`,
`rskShape (hookTwoAlmostCyclicPerm hn) = hookPartition 2 n (by decide) hn`. -/
theorem rskShape_hookTwoAlmostCyclicPerm {n : ℕ} (hn : 2 ≤ n) (hne3 : n ≠ 3) :
    rskShape (hookTwoAlmostCyclicPerm hn) = hookPartition 2 n (by decide) hn := by
  have hw_lt : almostCyclicGapW n < n := by rw [almostCyclicGapW_def]; omega
  have hrow : (ofPartition (rskShape (hookTwoAlmostCyclicPerm hn))).rowLen 0 = 2 := by
    apply le_antisymm
    · obtain ⟨s, hs, hsort, hlen_s⟩ :=
        (exists_sortedLT_sublist_oneLineWord_iff (hookTwoAlmostCyclicPerm hn)
          ((ofPartition (rskShape (hookTwoAlmostCyclicPerm hn))).rowLen 0)).mpr le_rfl
      rw [oneLineWord_hookTwoAlmostCyclicPerm, hookTwoAlmostCyclicWord_def] at hs
      rcases List.sublist_cons_iff.mp hs with hs' | ⟨s', rfl, hs'⟩
      · have := length_le_one_of_sublist_of_sortedGT_of_sortedLT
          (sortedGT_almostCyclicGapSeq hn) hs' hsort
        omega
      · obtain ⟨_, h2⟩ := List.sortedLT_cons.mp hsort
        have hlen := length_le_one_of_sublist_of_sortedGT_of_sortedLT
          (sortedGT_almostCyclicGapSeq hn) hs' h2
        rw [List.length_cons] at hlen_s; omega
    · rw [← exists_sortedLT_sublist_oneLineWord_iff, oneLineWord_hookTwoAlmostCyclicPerm,
        hookTwoAlmostCyclicWord_def]
      have hn_mem : n ∈ almostCyclicGapSeq n := by
        have h0lt : 0 < (almostCyclicGapSeq n).length := by
          rw [length_almostCyclicGapSeq n hn]; omega
        have hget := getElem_almostCyclicGapSeq (n := n) (j := 0) hn h0lt
        rw [ite_eq_left (by omega : 0 < n - almostCyclicGapW n), Nat.sub_zero] at hget
        have hmem := List.getElem_mem h0lt
        rwa [hget] at hmem
      refine ⟨[almostCyclicGapW n, n],
        (List.singleton_sublist.mpr hn_mem).cons_cons _,
        List.sortedLT_cons.mpr ⟨fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact hw_lt,
          List.sortedLT_cons.mpr ⟨by simp, List.sortedLT_nil⟩⟩, rfl⟩
  have hcol : (ofPartition (rskShape (hookTwoAlmostCyclicPerm hn))).colLen 0 = n - 1 := by
    apply le_antisymm
    · obtain ⟨s, hs, hsort, hlen_s⟩ :=
        (exists_sortedGT_sublist_oneLineWord_iff (hookTwoAlmostCyclicPerm hn)
          ((ofPartition (rskShape (hookTwoAlmostCyclicPerm hn))).colLen 0)).mpr le_rfl
      rw [oneLineWord_hookTwoAlmostCyclicPerm, hookTwoAlmostCyclicWord_def] at hs
      rcases List.sublist_cons_iff.mp hs with hs' | ⟨s', rfl, hs'⟩
      · have := (length_almostCyclicGapSeq n hn) ▸ hs'.length_le; omega
      · have hlt_all : ∀ x ∈ s', x < almostCyclicGapW n := (List.sortedGT_cons.mp hsort).1
        have hnodup_s' : s'.Nodup := hsort.nodup.of_cons
        have hs'_sub : s'.length ≤ almostCyclicGapW n - 1 := by
          have hcard : s'.toFinset.card ≤ (Finset.Ico 1 (almostCyclicGapW n)).card := by
            apply Finset.card_le_card
            intro x hx
            rw [List.mem_toFinset] at hx
            rw [Finset.mem_Ico]
            have hx_mem := (cons_almostCyclicGapSeq_perm_range' hn).mem_iff.mp
              (List.mem_cons_of_mem _ (hs'.subset hx))
            obtain ⟨k, _, rfl⟩ := List.mem_range'.mp hx_mem
            exact ⟨by omega, hlt_all _ hx⟩
          rw [List.toFinset_card_of_nodup hnodup_s', Nat.card_Ico] at hcard
          exact hcard
        rw [List.length_cons] at hlen_s; omega
    · rw [← exists_sortedGT_sublist_oneLineWord_iff, oneLineWord_hookTwoAlmostCyclicPerm,
        hookTwoAlmostCyclicWord_def]
      exact ⟨almostCyclicGapSeq n, List.sublist_cons_self _ _,
        sortedGT_almostCyclicGapSeq hn, length_almostCyclicGapSeq n hn⟩
  exact eq_hookPartition_of_rowLen_zero_of_colLen_zero (by decide) hn hrow
    (by rw [hcol]; omega)

/-! ### Iterative column addition and `Almost Cyclic Theorem` -/

private theorem countP_pos_le_length_of_sortedGE_ac {l : List ℕ}
    (h2 : 2 ≤ l.length) (heq01 : l.getD 0 0 = l.getD 1 0) (hpos0 : 0 < l.getD 0 0) :
    2 ≤ l.countP (fun x ↦ decide (0 < x)) ∧ l.countP (fun x ↦ decide (0 < x)) ≤ l.length := by
  refine ⟨?_, List.countP_le_length⟩
  rcases l with _ | ⟨a, _ | ⟨b, tl⟩⟩
  · simp at h2
  · simp at h2
  · simp only [List.getD_cons_zero, List.getD_cons_succ] at heq01 hpos0
    simp only [List.countP_cons, decide_eq_true hpos0, decide_eq_true (heq01 ▸ hpos0),
      ↓reduceIte]; omega

private theorem exists_isAlmostCyclicPerm_addCols (d : ℕ) :
    ∀ {n₀ : ℕ}, 3 ≤ n₀ → ∀ (σ₀ : Equiv.Perm (Fin n₀)), IsAlmostCyclicPerm σ₀ →
      (∀ h : n₀ - 1 < n₀, σ₀ ⟨n₀ - 1, h⟩ ≠ ⟨n₀ - 1, h⟩) →
      ∀ (target : List ℕ), target.SortedGE → (∀ x ∈ target, 1 ≤ x) →
      (ofPartition (rskShape σ₀)).rowLens.length = target.length →
      (∀ i : ℕ, (ofPartition (rskShape σ₀)).rowLens.getD i 0 ≤ target.getD i 0) →
      (List.ofFn fun i : Fin target.length ↦
        target[i] - (ofPartition (rskShape σ₀)).rowLens.getD i 0).SortedGE →
      target.getD 0 0 - (ofPartition (rskShape σ₀)).rowLens.getD 0 0 =
        target.getD 1 0 - (ofPartition (rskShape σ₀)).rowLens.getD 1 0 →
      target.getD 0 0 - (ofPartition (rskShape σ₀)).rowLens.getD 0 0 = d →
      ∃ σ : Equiv.Perm (Fin target.sum),
        IsAlmostCyclicPerm σ ∧ (ofPartition (rskShape σ)).rowLens = target := by
  induction d with
  | zero =>
    intro n₀ hn₀ σ₀ hσ₀ _ target htarget_sort htarget_pos hlen hle hdef_sort hdef_eq hdef_top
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
    intro n₀ hn₀ σ₀ hσ₀ hne_fix target htarget_sort htarget_pos hlen hle hdef_sort hdef_eq hdef_top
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
    obtain ⟨hk2, hk_le⟩ := countP_pos_le_length_of_sortedGE_ac (by omega) hdiff_eq01 hdiff_pos0
    set k := diff.countP (fun x ↦ decide (0 < x))
    have hk_le_t : k ≤ target.length := hdiff_len ▸ hk_le
    let σ₁ := kAddPerm (by omega) σ₀ k (by omega)
    have hσ₁_ac : IsAlmostCyclicPerm σ₁ :=
      isAlmostCyclicPerm_kAddPerm hn₀ hσ₀ (hne_fix (by omega)) k (by omega)
    have hne_fix₁ : ∀ h : n₀ + k - 1 < n₀ + k, σ₁ ⟨n₀ + k - 1, h⟩ ≠ ⟨n₀ + k - 1, h⟩ := by
      intro _ heq
      have hval := congrArg Fin.val heq
      rw [kAddPerm_apply_last (by omega) σ₀ k (by omega)] at hval; dsimp only at hval; omega
    have hσ₁_rows : (ofPartition (rskShape σ₁)).rowLens =
        addRowLens (ofPartition (rskShape σ₀)).rowLens (List.replicate k 1) :=
      rowLens_ofPartition_rskShape_kAddPerm (by omega) σ₀ k (by omega)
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
    exact ih (by omega) σ₁ hσ₁_ac hne_fix₁ target htarget_sort htarget_pos hlen₁ hle₁ hdef_sort₁
      hdef_eq₁ hdef_top₁

private theorem exists_isAlmostCyclicPerm_append_max {n : ℕ} (hn : 2 ≤ n)
    (σ' : Equiv.Perm (Fin n)) (hσ' : IsCyclicPerm σ') :
    ∃ σ : Equiv.Perm (Fin (n + 1)),
      IsAlmostCyclicPerm σ ∧
        (ofPartition (rskShape σ)).rowLens =
          addRowLens (ofPartition (rskShape σ')).rowLens [1] := by
  have hw_perm : (oneLineWord σ' ++ [n + 1]).Perm (List.range' 1 (n + 1)) := by
    have hr : List.range' 1 (n + 1) = List.range' 1 n ++ [n + 1] := by
      have := List.range'_append (s := 1) (m := n) (n := 1) (step := 1)
      simpa [Nat.add_comm] using this.symm
    rw [hr]
    exact (oneLineWord_perm_range' σ').append (List.Perm.refl _)
  let σ : Equiv.Perm (Fin (n + 1)) := ofOneLineWord (oneLineWord σ' ++ [n + 1]) hw_perm
  have hw_eq : oneLineWord σ = oneLineWord σ' ++ [n + 1] := oneLineWord_ofOneLineWord _ _
  have hfix : σ ⟨n, by omega⟩ = ⟨n, by omega⟩ := by
    apply Fin.ext
    rw [val_ofOneLineWord (oneLineWord σ' ++ [n + 1]) hw_perm ⟨n, by omega⟩]
    simp
  have hlt_apply : ∀ i : Fin n, σ ⟨i.val, by omega⟩ = ⟨(σ' i).val, by omega⟩ := by
    intro i; apply Fin.ext
    rw [val_ofOneLineWord (oneLineWord σ' ++ [n + 1]) hw_perm ⟨i.val, by omega⟩,
      List.getElem_append_left (by simp), getElem_oneLineWord]
    change (σ' ⟨i.val, i.isLt⟩).val + 1 - 1 = (σ' i).val
    rw [Fin.eta]; omega
  have hfin : σ'.partition.parts = {n} := by
    rw [← parts_cyclePartition, isCyclicPerm_iff.mp hσ', Nat.Partition.indiscrete_parts (by omega)]
  have hct : σ'.cycleType = {n} := by
    rw [← filter_parts_partition_eq_cycleType, hfin, Multiset.filter_singleton, ite_eq_left hn]
  obtain ⟨hcyc, hsupp⟩ := cycleType_eq_singleton_iff.mp hct
  have hsupp_univ : σ'.support = Finset.univ :=
    Finset.eq_univ_of_card σ'.support (by simpa using hsupp)
  have hmem0 : (⟨0, by omega⟩ : Fin n) ∈ σ'.support := by
    rw [hsupp_univ]; exact Finset.mem_univ _
  have hord : orderOf σ' = n := hcyc.orderOf.trans hsupp
  have horb_inj : ∀ i j : Fin n,
      (σ' ^ i.val) ⟨0, by omega⟩ = (σ' ^ j.val) ⟨0, by omega⟩ → i = j := by
    intro i j hij
    wlog hle : i.val ≤ j.val generalizing i j
    · exact (this j i hij.symm (by omega)).symm
    have hpow : (σ' ^ (j.val - i.val)) ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
      apply (σ' ^ i.val).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, show i.val + (j.val - i.val) = j.val by omega, hij]
    have hpow_one : σ' ^ (j.val - i.val) = 1 := by
      apply Equiv.ext; intro y
      rw [Equiv.Perm.one_apply]
      have hy_mem : y ∈ σ'.support := by rw [hsupp_univ]; exact Finset.mem_univ _
      have hsame : σ'.SameCycle ⟨0, by omega⟩ y :=
        hcyc.sameCycle (Equiv.Perm.mem_support.mp hmem0) (Equiv.Perm.mem_support.mp hy_mem)
      obtain ⟨k, rfl⟩ := hsame
      rw [← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add, add_comm, zpow_add,
        Equiv.Perm.mul_apply, zpow_natCast, hpow]
    have hdvd : orderOf σ' ∣ j.val - i.val := orderOf_dvd_of_pow_eq_one hpow_one
    rw [hord] at hdvd
    have hdiff : j.val - i.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    exact Fin.ext (by omega)
  let f : Fin (n + 1) → Fin (n + 1) := fun i ↦
    if hi : i.val < n then ⟨((σ' ^ i.val) ⟨0, by omega⟩).val, by omega⟩ else ⟨n, by omega⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    split_ifs at hab with ha hb hb
    · have hval : ((σ' ^ a.val) ⟨0, by omega⟩).val = ((σ' ^ b.val) ⟨0, by omega⟩).val := by
        simpa using congrArg Fin.val hab
      have heq := horb_inj ⟨a.val, ha⟩ ⟨b.val, hb⟩ (Fin.ext hval)
      exact Fin.ext (by simpa using congrArg Fin.val heq)
    · have := congrArg Fin.val hab; dsimp only at this; omega
    · have := congrArg Fin.val hab; dsimp only at this; omega
    · exact Fin.ext (by omega)
  let v : Equiv.Perm (Fin (n + 1)) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩)
  have hσ_ac : IsAlmostCyclicPerm σ := by
    refine isAlmostCyclicPerm_of_fixed_and_cycle (by omega) (v := v) ?_ (fun i hi ↦ ?_) (fun _ ↦ ?_)
    · have hv : v ⟨n + 1 - 1, by omega⟩ = ⟨n, by omega⟩ := by
        apply Fin.ext
        simp only [v, Equiv.ofBijective_apply, f, show ¬ n + 1 - 1 < n by omega, ↓reduceDIte]
      rw [hv, hfix]
    · have hv : v ⟨i, by omega⟩ = ⟨((σ' ^ i) ⟨0, by omega⟩).val, by omega⟩ := by
        apply Fin.ext; simp only [v, Equiv.ofBijective_apply, f, show i < n by omega, ↓reduceDIte]
      have hv1 : v ⟨i + 1, by omega⟩ = ⟨((σ' ^ (i + 1)) ⟨0, by omega⟩).val, by omega⟩ := by
        apply Fin.ext
        simp only [v, Equiv.ofBijective_apply, f, show i + 1 < n by omega, ↓reduceDIte]
      rw [hv, hv1, hlt_apply ((σ' ^ i) ⟨0, by omega⟩)]
      apply Fin.ext; dsimp only
      rw [pow_succ', Equiv.Perm.mul_apply]
    · have hv : v ⟨n + 1 - 2, by omega⟩ = ⟨((σ' ^ (n - 1)) ⟨0, by omega⟩).val, by omega⟩ := by
        have hidx : (⟨n + 1 - 2, by omega⟩ : Fin (n + 1)) = ⟨n - 1, by omega⟩ := by
          apply Fin.ext; dsimp only; omega
        rw [hidx]
        apply Fin.ext
        simp only [v, Equiv.ofBijective_apply, f, show n - 1 < n by omega, ↓reduceDIte]
      have hv0 : v ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
        apply Fin.ext
        simp only [v, Equiv.ofBijective_apply, f, show 0 < n by omega, ↓reduceDIte,
          pow_zero, Equiv.Perm.one_apply]
      rw [hv, hv0, hlt_apply ((σ' ^ (n - 1)) ⟨0, by omega⟩)]
      apply Fin.ext; dsimp only
      have hpow : (σ' ^ n) ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
        have h1 : σ' ^ n = 1 := by
          have := pow_orderOf_eq_one σ'
          rwa [hord] at this
        rw [h1, Equiv.Perm.one_apply]
      have hstep' : σ' ((σ' ^ (n - 1)) ⟨0, by omega⟩) = (σ' ^ n) ⟨0, by omega⟩ := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ', show n - 1 + 1 = n by omega]
      rw [hstep', hpow]
  have htm : IsTailMonotone n 1 σ := by
    rw [isTailMonotone_iff]
    refine ⟨rfl, zero_lt_one, ?_, ⟨by omega, ?_⟩, ?_⟩
    · rw [hw_eq, List.drop_left' (by simp)]
      exact List.sortedGT_cons.mpr ⟨by simp, List.sortedGT_nil⟩
    · rw [← getElem_oneLineWord σ n (by rw [length_oneLineWord]; omega)]
      simp only [hw_eq]
      rw [List.getElem_append_right (by rw [length_oneLineWord])]
      simp [length_oneLineWord]
    · rw [card_filter_lt_gt_eq_countP_take σ n n (by omega), hw_eq, List.take_left' (by simp),
        (oneLineWord_perm_range' σ').countP_eq]
      have hzero : (List.range' 1 n).countP (fun y ↦ decide (n < y)) = 0 := by
        rw [List.countP_eq_zero]
        intro x hx; obtain ⟨k, hk, rfl⟩ := List.mem_range'.mp hx; simp; omega
      omega
  have hbound : ∀ hlt : n + 1 - 1 < n + 1, n ≤ (σ ⟨n + 1 - 1, hlt⟩).val + 1 := fun _ ↦ by
    have : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) = ⟨n, by omega⟩ := rfl
    rw [this, hfix]; simp
  refine ⟨σ, hσ_ac, ?_⟩
  rw [rowLens_ofPartition_rskShape_tailMonotone_replicate htm hbound,
    rowLens_ofPartition_rskShape_eq_oneLineWord, hw_eq, List.take_left' (by simp),
    List.replicate_one]

/-- **Almost Cyclic Theorem**: for every `n` and every partition `γ : n.Partition`
other than `(n)`, `(1^n)`, and (when `n` is even) `(n / 2, n / 2)`, there exists an almost cyclic
permutation `σ : Equiv.Perm (Fin n)` with `rskShape σ = γ`. -/
theorem exists_isAlmostCyclicPerm_rskShape_eq {n : ℕ} (γ : n.Partition)
    (hne_ind : γ ≠ Nat.Partition.indiscrete n) (hne_ones : γ ≠ TauCeti.Nat.Partition.ones n)
    (hne_half : Even n → γ ≠ Nat.Partition.twoRow n (n / 2) (Nat.mul_div_le n 2)) :
    ∃ σ : Equiv.Perm (Fin n), IsAlmostCyclicPerm σ ∧ rskShape σ = γ := by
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
  have hn3 : 3 ≤ n := by
    rcases htarget_eq : target with _ | ⟨a, _ | ⟨b, tl⟩⟩
    · rw [htarget_eq] at hlen2; simp at hlen2
    · rw [htarget_eq] at hlen2; simp at hlen2
    · have ha : 2 ≤ a := by
        have := htop2; simp only [htarget_eq, List.getElem_cons_zero] at this; exact this
      have hb : 1 ≤ b := htarget_pos b (htarget_eq ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      rw [htarget_eq] at htarget_sum
      simp only [List.sum_cons] at htarget_sum; omega
  rcases eq_or_lt_of_le hn3 with rfl | hn4
  · -- `n = 3`: the unique non-trivial partition is `(2, 1)`, achieved by `[2, 1, 3]`.
    have hperm3 : ([2, 1, 3] : List ℕ).Perm (List.range' 1 3) := by decide
    let σ₃ : Equiv.Perm (Fin 3) := ofOneLineWord [2, 1, 3] hperm3
    have hσ₃_ac : IsAlmostCyclicPerm σ₃ := by
      refine isAlmostCyclicPerm_of_fixed_and_cycle (by decide) (v := 1) ?_ ?_ (fun _ ↦ ?_)
      · apply Fin.ext; dsimp only [σ₃]; simp
      · intro i hi
        rcases i with _ | i
        · apply Fin.ext; dsimp only [σ₃]; simp
        · omega
      · apply Fin.ext; dsimp only [σ₃]; simp
    have hσ₃_shape : rskShape σ₃ = hookPartition 2 3 (by decide) (by decide) := by
      apply eq_hookPartition_of_rowLen_zero_of_colLen_zero (by decide) (by decide)
      · apply le_antisymm
        · obtain ⟨s, hs, hsort, hlen_s⟩ :=
            (exists_sortedLT_sublist_oneLineWord_iff σ₃
              ((ofPartition (rskShape σ₃)).rowLen 0)).mpr le_rfl
          have hw : oneLineWord σ₃ = [2, 1, 3] := oneLineWord_ofOneLineWord _ _
          rw [hw] at hs
          rw [← hlen_s]
          have hsub_len : ∀ s : List ℕ, s <+ [2, 1, 3] → s.SortedLT → s.length ≤ 2 := by
            intro t ht hts
            rcases List.sublist_cons_iff.mp ht with ht | ⟨t₁, rfl, ht₁⟩
            · exact ht.length_le
            · rcases List.sublist_cons_iff.mp ht₁ with ht₂ | ⟨t₂, rfl, _⟩
              · have := ht₂.length_le; simp at this ⊢; omega
              · exfalso
                have h21 : 2 < 1 := (List.sortedLT_cons.mp hts).1 1 List.mem_cons_self
                omega
          exact hsub_len s hs hsort
        · rw [← exists_sortedLT_sublist_oneLineWord_iff]
          have hw : oneLineWord σ₃ = [2, 1, 3] := oneLineWord_ofOneLineWord _ _
          refine ⟨[2, 3], hw ▸ ((List.sublist_cons_self _ _).cons_cons 2), by decide, rfl⟩
      · apply le_antisymm
        · obtain ⟨s, hs, hsort, hlen_s⟩ :=
            (exists_sortedGT_sublist_oneLineWord_iff σ₃
              ((ofPartition (rskShape σ₃)).colLen 0)).mpr le_rfl
          have hw : oneLineWord σ₃ = [2, 1, 3] := oneLineWord_ofOneLineWord _ _
          rw [hw] at hs
          rw [← hlen_s]
          have hsub_len : ∀ s : List ℕ, s <+ [2, 1, 3] → s.SortedGT → s.length ≤ 2 := by
            intro t ht hts
            rcases List.sublist_cons_iff.mp ht with ht | ⟨t₁, rfl, ht₁⟩
            · exact ht.length_le
            · rcases List.sublist_cons_iff.mp ht₁ with ht₂ | ⟨t₂, rfl, ht₂⟩
              · rcases List.sublist_cons_iff.mp ht₂ with ht₃ | ⟨t₃, rfl, _⟩
                · rw [List.sublist_nil.mp ht₃]; simp
                · exfalso
                  have h23 : 3 < 2 := (List.sortedGT_cons.mp hts).1 3 List.mem_cons_self
                  omega
              · rcases List.sublist_cons_iff.mp ht₂ with ht₃ | ⟨t₃, rfl, _⟩
                · rw [List.sublist_nil.mp ht₃]; simp
                · exfalso
                  have h23 : 3 < 2 :=
                    (List.sortedGT_cons.mp hts).1 3 (List.mem_cons_of_mem _ List.mem_cons_self)
                  omega
          exact hsub_len s hs hsort
        · rw [← exists_sortedGT_sublist_oneLineWord_iff]
          have hw : oneLineWord σ₃ = [2, 1, 3] := oneLineWord_ofOneLineWord _ _
          have hsub21 : [2, 1] <+ [2, 1, 3] :=
            ((List.nil_sublist [3]).cons_cons 1).cons_cons 2
          refine ⟨[2, 1], hw ▸ hsub21, by decide, rfl⟩
    have hγ_eq : γ = hookPartition 2 3 (by decide) (by decide) := by
      rcases htarget_eq : target with _ | ⟨a, _ | ⟨b, tl⟩⟩
      · rw [htarget_eq] at hlen2; simp at hlen2
      · rw [htarget_eq] at hlen2; simp at hlen2
      · have ha : 2 ≤ a := by
          have := htop2; simp only [htarget_eq, List.getElem_cons_zero] at this; exact this
        have hb : 1 ≤ b := htarget_pos b (htarget_eq ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        rw [htarget_eq] at htarget_sum
        simp only [List.sum_cons] at htarget_sum
        have htl_nil : tl = [] := List.length_eq_zero_iff.mp (by
          have := length_le_sum_of_one_le (l := tl) fun x hx ↦
            htarget_pos x (htarget_eq ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
          omega)
        subst htl_nil
        simp only [List.sum_nil, add_zero] at htarget_sum
        have ha2 : a = 2 := by omega
        have hb1 : b = 1 := by omega
        subst ha2; subst hb1
        apply eq_hookPartition_of_rowLen_zero_of_colLen_zero (by decide) (by decide)
        · rw [rowLen_ofPartition, show γ.parts.sort (· ≥ ·) = [2, 1] from htarget_eq]; rfl
        · rw [colLen_zero_ofPartition, ← Multiset.length_sort (r := (· ≥ ·)),
            show γ.parts.sort (· ≥ ·) = [2, 1] from htarget_eq]; rfl
    exact ⟨σ₃, hσ₃_ac, hγ_eq ▸ hσ₃_shape⟩
  · -- `4 ≤ n`: Case 1 `(2, 1^{n-2})`, Case 2 (`γ_1 > γ_2`, `γ_1 > 2`), Case 3 (`γ_1 = γ_2`).
    by_cases hgt01 : target[1]'(by omega) < target[0]'(by omega)
    · by_cases htop_eq2 : target[0]'(by omega) = 2
      · -- Case 1: `γ = hookPartition 2 n`.
        have h1 : target[1]'(by omega) = 1 := by
          have := htarget_pos _ (List.getElem_mem (by omega : 1 < target.length)); omega
        have hγ_eq : γ = hookPartition 2 n (by decide) (by omega) := by
          apply eq_hookPartition_of_rowLen_zero_of_colLen_zero (by decide) (by omega)
          · rw [rowLen_ofPartition, List.getD_eq_getElem _ 0 (by omega : 0 < target.length)]
            exact htop_eq2
          · rw [colLen_zero_ofPartition, ← Multiset.length_sort (r := (· ≥ ·))]
            rcases htarget_eq : target with _ | ⟨a, _ | ⟨b, tl⟩⟩
            · rw [htarget_eq] at hlen2; simp at hlen2
            · rw [htarget_eq] at hlen2; simp at hlen2
            · have ha2 : a = 2 := by
                have := htop_eq2; simp only [htarget_eq, List.getElem_cons_zero] at this; exact this
              have hb1 : b = 1 := by
                have := h1; simp only [htarget_eq, List.getElem_cons_succ] at this; exact this
              subst ha2; subst hb1
              have htl1 : ∀ x ∈ tl, x = 1 := fun x hx ↦ by
                rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
                have hp := List.pairwise_iff_getElem.mp (htarget_eq ▸ htarget_sort).pairwise
                  1 (i + 2) (by simp) (by simp; omega) (by omega)
                have hpos := htarget_pos _ (htarget_eq ▸ List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.getElem_mem hi)))
                simp at hp; omega
              have htl_rep : tl = List.replicate tl.length 1 :=
                List.ext_getElem (by simp) fun i hi _ ↦ by
                  rw [List.getElem_replicate]; exact htl1 _ (List.getElem_mem hi)
              have htl_sum : tl.sum = tl.length := by
                have hs := congrArg List.sum htl_rep
                simpa [List.sum_replicate] using hs
              rw [htarget_eq] at htarget_sum
              simp only [List.sum_cons] at htarget_sum
              rw [show γ.parts.sort (· ≥ ·) = 2 :: 1 :: tl from htarget_eq]
              simp; omega
        exact ⟨hookTwoAlmostCyclicPerm (by omega),
          isAlmostCyclicPerm_hookTwoAlmostCyclicPerm (by omega),
          hγ_eq ▸ rskShape_hookTwoAlmostCyclicPerm (by omega) (by omega)⟩
      · -- Case 2: `target[0] > target[1]` and `target[0] > 2`.
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
        rcases htarget_eq : target with _ | ⟨a, tl⟩
        · rw [htarget_eq] at hlen2; simp at hlen2
        · have ha_gt2 : 2 < a := by
            have h1 := htop2; have h2 := htop_eq2
            simp only [htarget_eq, List.getElem_cons_zero] at h1 h2; omega
          have htl_len : 1 ≤ tl.length := by
            rw [htarget_eq, List.length_cons] at hlen2; omega
          have hgt_tl0 : tl[0]'(by omega) < a := by
            have := hgt01; simp only [htarget_eq, List.getElem_cons_zero,
              List.getElem_cons_succ] at this; exact this
          rw [htarget_eq, List.sum_cons] at htarget_sum
          let target' := (a - 1) :: tl
          have htarget'_sort : target'.SortedGE := by
            rw [List.sortedGE_cons]
            refine ⟨fun x hx ↦ ?_, (List.sortedGE_cons.mp (htarget_eq ▸ htarget_sort)).2⟩
            rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
            rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hipos
            · omega
            · have hp := List.pairwise_iff_getElem.mp (htarget_eq ▸ htarget_sort).pairwise
                1 (i + 1) (by simp; omega) (by simp; omega) (by omega)
              simp only [List.getElem_cons_succ] at hp; omega
          have htarget'_pos : ∀ x ∈ target', 1 ≤ x := by
            intro x hx; rcases List.mem_cons.mp hx with rfl | hx
            · omega
            · exact htarget_pos x (htarget_eq ▸ List.mem_cons_of_mem _ hx)
          have htarget'_sum : target'.sum = m := by
            simp only [target', List.sum_cons]; omega
          let γ' : m.Partition := {
            parts := (target' : Multiset ℕ)
            parts_pos := fun hx ↦ htarget'_pos _ (Multiset.mem_coe.mp hx)
            parts_sum := by simpa using htarget'_sum
          }
          have hγ'_sort : γ'.parts.sort (· ≥ ·) = target' := by
            dsimp only [γ']; rw [Multiset.coe_sort]
            exact List.mergeSort_eq_self _ htarget'_sort.pairwise
          have hγ'_ne_ind : γ' ≠ Nat.Partition.indiscrete m := by
            intro h
            have hlen' : (γ'.parts.sort (· ≥ ·)).length = 1 := by
              rw [h, Nat.Partition.indiscrete_parts (by omega), Multiset.sort_singleton,
                List.length_singleton]
            rw [hγ'_sort] at hlen'; simp only [target', List.length_cons] at hlen'; omega
          have hγ'_ne_ones : γ' ≠ TauCeti.Nat.Partition.ones m := by
            intro h
            have hrow' : (ofPartition γ').rowLen 0 = 1 := by
              have hms : (List.replicate m 1).mergeSort (fun x y ↦ decide (x ≥ y)) =
                  List.replicate m 1 :=
                List.mergeSort_eq_self _
                  (by rw [List.pairwise_replicate]; exact Or.inr (by decide))
              rw [h, rowLen_ofPartition, TauCeti.Nat.Partition.ones_parts, ← Multiset.coe_replicate,
                Multiset.coe_sort, hms, List.getD_replicate 1 (by omega)]
            rw [rowLen_ofPartition, hγ'_sort] at hrow'
            simp [target'] at hrow'; omega
          obtain ⟨σ', hσ'_cyc, hσ'_shape⟩ :=
            exists_isCyclicPerm_rskShape_eq γ' hγ'_ne_ind hγ'_ne_ones
          obtain ⟨σ, hσ_ac, hσ_rows⟩ := exists_isAlmostCyclicPerm_append_max (by omega) σ' hσ'_cyc
          have hrows_eq : (ofPartition (rskShape σ)).rowLens = a :: tl := by
            rw [hσ_rows, hσ'_shape, rowLens_ofPartition_eq_sort_parts, hγ'_sort]
            dsimp only [target']
            rw [addRowLens_cons_cons, addRowLens_nil_right, show a - 1 + 1 = a by omega]
          have hshape_eq : rskShape σ = γ := by
            apply Nat.Partition.sort_parts_injective
            dsimp only
            rw [← rowLens_ofPartition_eq_sort_parts, hrows_eq,
              show γ.parts.sort (· ≥ ·) = a :: tl from htarget_eq]
          exact ⟨σ, hσ_ac, hshape_eq⟩
    · -- Case 3: `target[0] = target[1]`.
      have heq01 : target[0]'(by omega) = target[1]'(by omega) := by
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
      have hne24 : ¬ (q = 2 ∧ target.length + q = 4) := by
        rintro ⟨hq_eq2, hlen_eq4⟩
        have hlen_t2 : target.length = 2 := by omega
        rcases htarget_eq : target with _ | ⟨a, _ | ⟨b, tl⟩⟩
        · rw [htarget_eq] at hlen_t2; simp at hlen_t2
        · rw [htarget_eq] at hlen_t2; simp at hlen_t2
        · have htl_nil : tl = [] := by
            rw [htarget_eq] at hlen_t2; simpa using hlen_t2
          subst htl_nil
          have hab : a = b := by
            have := heq01; simp only [htarget_eq, List.getElem_cons_zero,
              List.getElem_cons_succ] at this; exact this
          rw [htarget_eq] at htarget_sum
          simp only [List.sum_cons, List.sum_nil, add_zero] at htarget_sum
          have heven : Even n := ⟨a, by omega⟩
          apply hne_half heven
          apply Nat.Partition.sort_parts_injective
          dsimp only
          have hpair : ({n - n / 2, n / 2} : Multiset ℕ) = ([n - n / 2, n / 2] : List ℕ) := rfl
          rw [show γ.parts.sort (· ≥ ·) = [a, b] from htarget_eq, Nat.Partition.twoRow_parts,
            ite_eq_left (by omega : 0 < n / 2), hpair, Multiset.coe_sort,
            List.mergeSort_eq_self _ (by simp; omega)]
          have ha_eq : n - n / 2 = a := by omega
          have hb_eq : n / 2 = b := by omega
          rw [ha_eq, hb_eq]
      let σ₀ := twoColAlmostCyclicPerm (m := q) (n := target.length + q) hq2 (by omega)
      have hσ₀_ac : IsAlmostCyclicPerm σ₀ :=
        isAlmostCyclicPerm_twoColAlmostCyclicPerm hq2 (by omega)
      have hne_fix₀ : ∀ h : target.length + q - 1 < target.length + q,
          σ₀ ⟨target.length + q - 1, h⟩ ≠ ⟨target.length + q - 1, h⟩ := by
        intro _ heq
        have hval := congrArg Fin.val heq
        have hval' := val_ofOneLineWord (twoColAlmostCyclicWord q (target.length + q))
          (twoColAlmostCyclicWord_perm_range' hq2 (by omega)) ⟨target.length + q - 1, by omega⟩
        have hdl : (descGapSeq target.length).length = target.length - 1 :=
          length_descGapSeq target.length (by omega)
        have hget : (twoColAlmostCyclicWord q (target.length + q))[target.length + q - 1]'(by
            rw [length_twoColAlmostCyclicWord hq2 (by omega)]; omega) = almostCyclicGapW q := by
          calc (twoColAlmostCyclicWord q (target.length + q))[target.length + q - 1]'(by
                rw [length_twoColAlmostCyclicWord hq2 (by omega)]; omega)
              = ((([(target.length + q + q + 1) / 2] ++ almostCyclicGapSeq q) ++
                  shiftSeq q (descGapSeq (target.length + q - q))) ++
                  [almostCyclicGapW q])[target.length + q - 1]'(by
                    rw [← twoColAlmostCyclicWord_def,
                      length_twoColAlmostCyclicWord hq2 (by omega)]; omega) := rfl
            _ = [almostCyclicGapW q][target.length + q - 1 -
                  (([(target.length + q + q + 1) / 2] ++ almostCyclicGapSeq q) ++
                    shiftSeq q (descGapSeq (target.length + q - q))).length]'(by
                    simp [length_almostCyclicGapSeq q hq2, hdl]; omega) :=
                List.getElem_append_right (by
                  simp [length_almostCyclicGapSeq q hq2, hdl]; omega)
            _ = almostCyclicGapW q := by simp
        dsimp only [σ₀, twoColAlmostCyclicPerm] at hval; rw [hval', hget] at hval
        rw [almostCyclicGapW_def] at hval; omega
      have hσ₀_rows : (ofPartition (rskShape σ₀)).rowLens =
          List.replicate q 2 ++ List.replicate (target.length - q) 1 := by
        rw [rskShape_twoColAlmostCyclicPerm hq2 (by omega)
              (fun hq2' ↦ by by_contra hle4; apply hne24; exact ⟨hq2', by omega⟩),
          rowLens_ofPartition_twoColPartition]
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
            have htd := congrArg (List.count (target[0]'(by omega)))
              (List.take_append_drop i target)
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
      obtain ⟨σ, hσ_ac, hσ_rows⟩ := exists_isAlmostCyclicPerm_addCols
        (target.getD 0 0 - (ofPartition (rskShape σ₀)).rowLens.getD 0 0)
        (by omega) σ₀ hσ₀_ac hne_fix₀ target htarget_sort htarget_pos hlen₀ hle₀
        hdef_sort₀ hdef_eq₀ rfl
      have htransport : ∀ {m : ℕ} (hmn : m = n) (τ : Equiv.Perm (Fin m)),
          IsAlmostCyclicPerm τ → (ofPartition (rskShape τ)).rowLens = target →
          ∃ σ : Equiv.Perm (Fin n), IsAlmostCyclicPerm σ ∧ rskShape σ = γ := by
        rintro m rfl τ hτ_ac hτ_rows
        refine ⟨τ, hτ_ac, Nat.Partition.sort_parts_injective ?_⟩
        dsimp only
        rw [← rowLens_ofPartition_eq_sort_parts, hτ_rows]
      exact htransport htarget_sum σ hσ_ac hσ_rows

/-- **Almost Cyclic Theorem (odd `n` RSK-completeness)**: for every odd `n` (`3 ≤ n`), the almost
cyclic decomposition `(n - 1, 1)` is RSK-complete. -/
theorem isRSKCompleteCycleType_twoRow_one_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    IsRSKCompleteCycleType (Nat.Partition.twoRow n 1 (by omega)) := by
  rw [isRSKCompleteCycleType_iff]
  intro μ h1 h2
  obtain ⟨σ, hσ_ac, hshape⟩ := exists_isAlmostCyclicPerm_rskShape_eq μ h1 h2
    (fun heven ↦ absurd heven (Nat.not_even_iff_odd.mpr hodd))
  obtain ⟨_, hpart⟩ := isAlmostCyclicPerm_iff.mp hσ_ac
  exact ⟨σ, hpart, hshape⟩

end Papers.arxiv_2301_07216
