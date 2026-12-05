module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Praise Adeyemo, "On The Toric Ideals of the
   Coloured Graphs of Reduced Words", arXiv:2310.17613 (v1), https://arxiv.org/abs/2310.17613.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Coxeter.ReducedWordGraph.Basic
public import Papers.arxiv_2310_17613.StaircaseParity
public import TauCeti.GroupTheory.Coxeter.BraidEquivalence
public import TauCeti.GroupTheory.Coxeter.Matrix
public import TauCeti.GroupTheory.Perm.Coxeter

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Permutation Family $\mathcal{Z}$, Figure 2 Witness, and Explicit Reduced-Word Families

This module defines under standard Lean axioms the Section 2 permutation family `zPerm` (`r ≥ 4`),
proves Lemma 2.2 (`length_zPerm`), characterizes the five reduced words and five-edge reduced-word
graph `(TauCeti.permCoxeterSystem 5).reducedWordGraph examplePerm35124` for `w = 35124`, and
constructs the explicit inductive reduced-word families `tCellWord` and `zCellWord`.

## Main declarations

- `Papers.«arxiv-2310.17613».zPerm`, `Papers.«arxiv-2310.17613».zPerm_val_apply`,
  `Papers.«arxiv-2310.17613».zPerm_four`, `Papers.«arxiv-2310.17613».zPerm_five`,
  `Papers.«arxiv-2310.17613».zPerm_six`, `Papers.«arxiv-2310.17613».length_zPerm`.
- `Papers.«arxiv-2310.17613».examplePerm35124`,
  `Papers.«arxiv-2310.17613».examplePerm35124_apply`,
  `Papers.«arxiv-2310.17613».length_examplePerm35124`,
  `Papers.«arxiv-2310.17613».mem_reducedWords_example35124_iff`,
  `Papers.«arxiv-2310.17613».card_reducedWords_example35124`,
  `Papers.«arxiv-2310.17613».example35124Edges`,
  `Papers.«arxiv-2310.17613».reducedWordGraph_example35124_adj_iff`,
  `Papers.«arxiv-2310.17613».ncard_edgeSet_reducedWordGraph_example35124`.
- `Papers.«arxiv-2310.17613».tPerm`, `Papers.«arxiv-2310.17613».tCellWord`,
  `Papers.«arxiv-2310.17613».zCellWord`, `Papers.«arxiv-2310.17613».isReduced_tCellWord`,
  `Papers.«arxiv-2310.17613».wordProd_tCellWord`.

## Source correspondence

Source file: `main.tex` (`arXiv:2310.17613v1`, lines 165–240):

- Concrete reduced-word graph witness `w = 35124` and Figure 2 (lines 172–192):
  `examplePerm35124`, `length_examplePerm35124`, `mem_reducedWords_example35124_iff`,
  `card_reducedWords_example35124`, `example35124Edges`, `reducedWordGraph_example35124_adj_iff`,
  `ncard_edgeSet_reducedWordGraph_example35124`.
- Eq. (2.2), Lemma 2.2, and inductive reduced-word families (lines 193–240):
  `zPerm`, `length_zPerm`, `tPerm`, `tCellWord`, `zCellWord`.
-/

@[expose] public section

open scoped BigOperators Finset Matrix

namespace Papers.arxiv_2310_17613

/-! ### 1. Permutation Family Z, Reduced Words, and Staircase Ferrers Isomorphism -/

/-- Underlying `ℕ → ℕ` map for `zPerm r hr` (`r ≥ 4`), 0-indexed:
`1, 2, ..., r - 4, r - 1, r - 3, r - 2, 0`. -/
def zPermNat (r i : ℕ) : ℕ :=
  if i + 4 < r then i + 1
  else if i + 4 = r then r - 1
  else if i + 3 = r then r - 3
  else if i + 2 = r then r - 2
  else 0

/-- Inverse `ℕ → ℕ` map for `zPerm r hr` (`r ≥ 4`). -/
def zPermInvNat (r j : ℕ) : ℕ :=
  if j = 0 then r - 1
  else if j + 3 < r then j - 1
  else if j + 3 = r then r - 3
  else if j + 2 = r then r - 2
  else r - 4

private theorem zPermNat_lt {r i : ℕ} (hr : 4 ≤ r) : zPermNat r i < r := by
  unfold zPermNat
  by_cases h1 : i + 4 < r
  · simp [h1]; omega
  · by_cases h2 : i + 4 = r
    · simp [h2]; omega
    · by_cases h3 : i + 3 = r
      · simp [h1, h2, h3]; omega
      · by_cases h4 : i + 2 = r
        · simp [h1, h2, h3, h4]; omega
        · simp [h1, h2, h3, h4]; omega

private theorem zPermInvNat_lt {r j : ℕ} (hr : 4 ≤ r) : zPermInvNat r j < r := by
  unfold zPermInvNat
  by_cases h0 : j = 0
  · simp [h0]; omega
  · by_cases h1 : j + 3 < r
    · simp [h0, h1]; omega
    · by_cases h2 : j + 3 = r
      · simp [h0, h2]; omega
      · by_cases h3 : j + 2 = r
        · simp [h0, h1, h2, h3]; omega
        · simp [h0, h1, h2, h3]; omega

private theorem zPermInvNat_zPermNat {r i : ℕ} (hr : 4 ≤ r) (hi : i < r) :
    zPermInvNat r (zPermNat r i) = i := by
  unfold zPermNat zPermInvNat
  by_cases h1 : i + 4 < r
  · simp [h1]
  · by_cases h2 : i + 4 = r
    · have hc1 : ¬ r - 1 = 0 := by omega
      have hc2 : ¬ r - 1 + 3 < r := by omega
      have hc3 : ¬ r - 1 + 3 = r := by omega
      have hc4 : ¬ r - 1 + 2 = r := by omega
      simp [h2, hc1, hc2, hc3, hc4]; omega
    · by_cases h3 : i + 3 = r
      · have hc1 : ¬ r - 3 = 0 := by omega
        have hc2 : ¬ r - 3 + 3 < r := by omega
        have hc3 : r - 3 + 3 = r := by omega
        simp [h1, h2, h3, hc1, hc3]; omega
      · by_cases h4 : i + 2 = r
        · have hc1 : ¬ r - 2 = 0 := by omega
          have hc2 : ¬ r - 2 + 3 < r := by omega
          have hc3 : ¬ r - 2 + 3 = r := by omega
          have hc4 : r - 2 + 2 = r := by omega
          simp [h1, h2, h3, h4, hc1, hc2, hc3, hc4]; omega
        · simp [h1, h2, h3, h4]; omega

private theorem zPermNat_zPermInvNat {r j : ℕ} (hr : 4 ≤ r) (hj : j < r) :
    zPermNat r (zPermInvNat r j) = j := by
  unfold zPermNat zPermInvNat
  by_cases h0 : j = 0
  · have hc1 : ¬ r - 1 + 4 < r := by omega
    have hc2 : ¬ r - 1 + 4 = r := by omega
    have hc3 : ¬ r - 1 + 3 = r := by omega
    have hc4 : ¬ r - 1 + 2 = r := by omega
    simp [h0, hc1, hc2, hc3, hc4]
  · by_cases h1 : j + 3 < r
    · have hc1 : j - 1 + 4 < r := by omega
      simp [h0, h1, hc1]; omega
    · by_cases h2 : j + 3 = r
      · have hc1 : ¬ r - 3 + 4 < r := by omega
        have hc2 : ¬ r - 3 + 4 = r := by omega
        have hc3 : r - 3 + 3 = r := by omega
        simp [h0, h2, hc1, hc2, hc3]; omega
      · by_cases h3 : j + 2 = r
        · have hc1 : ¬ r - 2 + 4 < r := by omega
          have hc2 : ¬ r - 2 + 4 = r := by omega
          have hc3 : ¬ r - 2 + 3 = r := by omega
          have hc4 : r - 2 + 2 = r := by omega
          simp [h0, h1, h2, h3, hc1, hc2, hc3, hc4]; omega
        · have hc1 : ¬ r - 4 + 4 < r := by omega
          have hc2 : r - 4 + 4 = r := by omega
          simp [h0, h1, h2, h3, hc2]; omega

/-- The permutation family `zPerm r : Equiv.Perm (Fin r)` (`r ≥ 4`) with 0-indexed one-line values
`1, 2, ..., r - 4, r - 1, r - 3, r - 2, 0`, i.e., 1-indexed
`2, 3, ..., r - 3, r, r - 2, r - 1, 1`. -/
def zPerm (r : ℕ) (hr : 4 ≤ r) : Equiv.Perm (Fin r) where
  toFun i := ⟨zPermNat r i.1, by exact zPermNat_lt hr⟩
  invFun j := ⟨zPermInvNat r j.1, by exact zPermInvNat_lt hr⟩
  left_inv i := by exact Fin.ext (zPermInvNat_zPermNat hr i.isLt)
  right_inv j := by exact Fin.ext (zPermNat_zPermInvNat hr j.isLt)

/-- Explicit 0-indexed evaluation of `zPerm r hr` on `i : Fin r`. -/
theorem zPerm_val_apply {r : ℕ} (hr : 4 ≤ r) (i : Fin r) :
    (zPerm r hr i : ℕ) =
      if i.1 + 4 < r then i.1 + 1
      else if i.1 + 4 = r then r - 1
      else if i.1 + 3 = r then r - 3
      else if i.1 + 2 = r then r - 2
      else 0 :=
  rfl

/-- At `r = 4`, `zPerm 4` is the permutation `4 2 3 1` (0-indexed `3, 1, 2, 0`). -/
theorem zPerm_four :
    zPerm 4 (by omega) = Equiv.swap (0 : Fin 4) 3 := by
  ext i
  rw [zPerm_val_apply]
  fin_cases i <;> decide

/-- At `r = 5`, `zPerm 5` is the permutation `2 5 3 4 1` (0-indexed `1, 4, 2, 3, 0`). -/
theorem zPerm_five :
    (fun i : Fin 5 ↦ (zPerm 5 (by omega) i : ℕ)) = ![1, 4, 2, 3, 0] := by
  ext i
  rw [zPerm_val_apply]
  fin_cases i <;> decide

/-- At `r = 6`, `zPerm 6` is the permutation `2 3 6 4 5 1` (0-indexed `1, 2, 5, 3, 4, 0`). -/
theorem zPerm_six :
    (fun i : Fin 6 ↦ (zPerm 6 (by omega) i : ℕ)) = ![1, 2, 5, 3, 4, 0] := by
  ext i
  rw [zPerm_val_apply]
  fin_cases i <;> decide

/-- For every `r ≥ 4`, the Coxeter length of `zPerm r hr` in `Equiv.Perm (Fin r)` equals `r + 1`. -/
@[simp, grind =]
theorem length_zPerm {r : ℕ} (hr : 4 ≤ r) :
    (TauCeti.permCoxeterSystem r).length (zPerm r hr) = r + 1 := by
  rw [TauCeti.permCoxeterSystem_length_eq_card_inversion]
  let invSet : Finset (Fin r × Fin r) :=
    Finset.univ.filter fun p ↦ p.1 < p.2 ∧ (zPerm r hr) p.2 < (zPerm r hr) p.1
  change invSet.card = r + 1
  have hinj_set : invSet =
      (Finset.univ.filter fun i : Fin r ↦ i.1 + 1 < r).image
        (fun i ↦ (i, ⟨r - 1, by omega⟩)) ∪
      {(⟨r - 4, by omega⟩, ⟨r - 3, by omega⟩),
        (⟨r - 4, by omega⟩, ⟨r - 2, by omega⟩)} := by
    ext ⟨i, j⟩
    have hi := i.isLt
    have hj := j.isLt
    simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      Fin.ext_iff, Fin.lt_def, zPerm_val_apply]
    constructor
    · rintro ⟨hij, hinv⟩
      by_cases hjlast : j.1 = r - 1
      · left
        exact ⟨i, by omega, rfl, hjlast.symm⟩
      · right
        split_ifs at hinv <;> omega
    · rintro (⟨k, hk, hki, hkj⟩ | ⟨⟨hi_eq, hj_eq⟩ | ⟨hi_eq, hj_eq⟩⟩)
      · rw [← hki, ← hkj]
        refine ⟨by omega, ?_⟩
        split_ifs <;> omega
      · rw [hi_eq, hj_eq]
        refine ⟨by omega, ?_⟩
        split_ifs <;> omega
      · rw [hi_eq, hj_eq]
        refine ⟨by omega, ?_⟩
        split_ifs <;> omega
  rw [hinj_set, Finset.card_union_of_disjoint, Finset.card_image_of_injective]
  · have hfilt : (Finset.univ.filter fun i : Fin r ↦ i.1 + 1 < r).card = r - 1 := by
      rw [← Finset.card_range (r - 1)]
      refine Finset.card_nbij (fun i : Fin r ↦ i.1)
        (fun i hi ↦ by
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi
          simp only [Finset.coe_range, Set.mem_Iio]
          omega)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun a ha ↦ ?_)
      simp only [Finset.coe_range, Set.mem_Iio] at ha
      refine ⟨⟨a, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hpair : ({(⟨r - 4, by omega⟩, ⟨r - 3, by omega⟩),
        (⟨r - 4, by omega⟩, ⟨r - 2, by omega⟩)} : Finset (Fin r × Fin r)).card = 2 := by
      rw [Finset.card_pair]
      intro h
      have := congrArg (fun p : Fin r × Fin r ↦ p.2.1) h
      dsimp at this
      omega
    rw [hfilt, hpair]
    omega
  · intro a b hab
    exact (Prod.mk.injEq _ _ _ _ |>.mp hab).1
  · rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ h1 h2
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff] at h1 h2
    rcases h1 with ⟨k, hk, -, hkj⟩
    rcases h2 with ⟨-, hj⟩ | ⟨-, hj⟩ <;> omega

/-- Concrete permutation witness `w = 3 5 1 2 4` (0-indexed `![2, 4, 0, 1, 3]`) in
`Equiv.Perm (Fin 5)`. -/
def examplePerm35124 : Equiv.Perm (Fin 5) where
  toFun i := ![2, 4, 0, 1, 3] i
  invFun j := ![2, 3, 0, 4, 1] j
  left_inv i := by fin_cases i <;> rfl
  right_inv j := by fin_cases j <;> rfl

/-- Evaluation of `examplePerm35124` on `i : Fin 5`. -/
@[simp]
theorem examplePerm35124_apply (i : Fin 5) :
    examplePerm35124 i = ![2, 4, 0, 1, 3] i :=
  rfl

/-- `examplePerm35124` has Coxeter length `5`. -/
theorem length_examplePerm35124 :
    (TauCeti.permCoxeterSystem 5).length examplePerm35124 = 5 := by
  rw [TauCeti.permCoxeterSystem_length_eq_card_inversion]
  decide

/-- Peeling the first generator off a reduced word yields a left descent and a reduced tail. -/
theorem isLeftDescent_of_isReduced_cons {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {a : B} {ω : List B} {w : W}
    (hred : cs.IsReduced (a :: ω)) (hprod : cs.wordProd (a :: ω) = w) :
    cs.IsLeftDescent w a ∧ cs.IsReduced ω ∧ cs.wordProd ω = cs.simple a * w := by
  have hprod' : cs.wordProd ω = cs.simple a * w := by
    rw [← hprod, cs.wordProd_cons, ← mul_assoc, cs.simple_mul_simple_self, one_mul]
  have hlen : cs.length (cs.simple a * w) ≤ ω.length := hprod' ▸ cs.length_wordProd_le ω
  have hw : cs.length w = ω.length + 1 := by
    rw [← hprod, hred.eq, List.length_cons]
  have hdesc : cs.IsLeftDescent w a := by
    rw [CoxeterSystem.IsLeftDescent]
    omega
  have hred' : cs.IsReduced ω := by
    rw [CoxeterSystem.IsReduced, hprod']
    have := cs.isLeftDescent_iff.mp hdesc
    omega
  exact ⟨hdesc, hred', hprod'⟩

/-- Prepending a left descent to a reduced word for `s_a * w` produces a reduced word for `w`. -/
theorem isReduced_cons_of_isLeftDescent {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {a : B} {ω : List B} {w : W}
    (hdesc : cs.IsLeftDescent w a) (hred : cs.IsReduced ω)
    (hprod : cs.wordProd ω = cs.simple a * w) :
    cs.IsReduced (a :: ω) ∧ cs.wordProd (a :: ω) = w := by
  have hprod' : cs.wordProd (a :: ω) = w := by
    rw [cs.wordProd_cons, hprod, ← mul_assoc, cs.simple_mul_simple_self, one_mul]
  have hlen := cs.isLeftDescent_iff.mp hdesc
  refine ⟨?_, hprod'⟩
  rw [CoxeterSystem.IsReduced, hprod', List.length_cons, ← hlen, ← hprod, hred.eq]

private theorem val_transposition_mk {n a : ℕ} (h : a < n - 1) (x : Fin n) :
    (TauCeti.BraidGroup.transposition (n := n) ⟨a, h⟩ x : ℕ) =
      if (x : ℕ) = a then a + 1 else if (x : ℕ) = a + 1 then a else (x : ℕ) :=
  TauCeti.BraidGroup.val_transposition_apply ⟨a, h⟩ x

private theorem val_transposition_mk_of_ne {n a : ℕ} (h : a < n - 1) {x : Fin n}
    (h1 : (x : ℕ) ≠ a) (h2 : (x : ℕ) ≠ a + 1) :
    (TauCeti.BraidGroup.transposition (n := n) ⟨a, h⟩ x : ℕ) = (x : ℕ) := by
  rw [val_transposition_mk]
  simp only [eq_false h1, eq_false h2, ↓reduceIte]

private theorem val_transposition_mk_eq_left {n a : ℕ} (h : a < n - 1) {x : Fin n}
    (h1 : (x : ℕ) = a) :
    (TauCeti.BraidGroup.transposition (n := n) ⟨a, h⟩ x : ℕ) = a + 1 := by
  rw [val_transposition_mk]
  simp only [eq_true h1, ↓reduceIte]

private theorem val_transposition_mk_eq_right {n a : ℕ} (h : a < n - 1) {x : Fin n}
    (h2 : (x : ℕ) = a + 1) :
    (TauCeti.BraidGroup.transposition (n := n) ⟨a, h⟩ x : ℕ) = a := by
  rw [val_transposition_mk]
  have h1 : (x : ℕ) ≠ a := by omega
  simp only [eq_false h1, eq_true h2, ↓reduceIte]

private theorem transposition_succ_eq_decomposeFin'Symm {n : ℕ} (i : Fin n) :
    TauCeti.BraidGroup.transposition (n := n + 2) i.succ =
      Equiv.Perm.decomposeFin'Symm 0 (TauCeti.BraidGroup.transposition (n := n + 1) i) := by
  ext x
  rw [TauCeti.BraidGroup.val_transposition_apply]
  have hi := i.isLt
  rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨j, rfl⟩
  · simp only [Equiv.Perm.decomposeFin'Symm_zero, Fin.val_zero, Fin.val_succ]
    split_ifs <;> omega
  · have hj := j.isLt
    simp only [Equiv.Perm.decomposeFin'Symm_succ, Fin.zero_succAbove, Fin.val_succ,
      TauCeti.BraidGroup.val_transposition_apply]
    split_ifs <;> omega

private theorem decomposeFin'Symm_zero_mul {n : ℕ} (σ τ : Equiv.Perm (Fin (n + 1))) :
    Equiv.Perm.decomposeFin'Symm 0 σ * Equiv.Perm.decomposeFin'Symm 0 τ =
      Equiv.Perm.decomposeFin'Symm 0 (σ * τ) := by
  ext x
  rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨j, rfl⟩ <;> simp

/-- Shifting generators by `Fin.succ` embeds `wordProd` via `Equiv.Perm.decomposeFin'Symm 0`. -/
theorem wordProd_map_succ {n : ℕ} (ω : List (Fin n)) :
    (TauCeti.permCoxeterSystem (n + 2)).wordProd (ω.map Fin.succ) =
      Equiv.Perm.decomposeFin'Symm 0 ((TauCeti.permCoxeterSystem (n + 1)).wordProd ω) := by
  induction ω with
  | nil =>
    rw [List.map_nil, CoxeterSystem.wordProd_nil, CoxeterSystem.wordProd_nil]
    ext x
    rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨j, rfl⟩ <;> simp
  | cons a ω ih =>
    rw [List.map_cons, CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_cons, ih,
      TauCeti.permCoxeterSystem_simple, TauCeti.permCoxeterSystem_simple,
      transposition_succ_eq_decomposeFin'Symm, decomposeFin'Symm_zero_mul]

/-- Shifting generators by `Fin.succ` preserves reducedness. -/
theorem isReduced_map_succ_iff {n : ℕ} (ω : List (Fin n)) :
    (TauCeti.permCoxeterSystem (n + 2)).IsReduced (ω.map Fin.succ) ↔
      (TauCeti.permCoxeterSystem (n + 1)).IsReduced ω := by
  rw [CoxeterSystem.IsReduced, CoxeterSystem.IsReduced, wordProd_map_succ,
    Equiv.Perm.permCoxeterSystem_length_decomposeFin'Symm, Fin.val_zero, zero_add,
    List.length_map]

private theorem not_isLeftDescent_zero_decomposeFin'Symm_zero {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 1))) :
    ¬ (TauCeti.permCoxeterSystem (n + 2)).IsLeftDescent
      (Equiv.Perm.decomposeFin'Symm 0 σ) ⟨0, by omega⟩ := by
  rw [TauCeti.isLeftDescent_permCoxeterSystem_iff]
  have hinv0 : (Equiv.Perm.decomposeFin'Symm (0 : Fin (n + 2)) σ)⁻¹ 0 = 0 :=
    Equiv.Perm.decomposeFin'Symm_symm_eq_zero 0 σ
  have h0 : TauCeti.BraidGroup.strand (n := n + 2) ⟨0, by omega⟩ = 0 :=
    Fin.ext (by simp)
  rw [h0, hinv0]
  exact Fin.not_lt_zero _

/-- Every reduced word for `Equiv.Perm.decomposeFin'Symm 0 σ` lifts from a reduced word for `σ`
by `List.map Fin.succ`. -/
theorem exists_map_succ_of_isReduced_decomposeFin'Symm_zero {n : ℕ} :
    ∀ (ω : List (Fin (n + 1))) (σ : Equiv.Perm (Fin (n + 1))),
      (TauCeti.permCoxeterSystem (n + 2)).IsReduced ω →
      (TauCeti.permCoxeterSystem (n + 2)).wordProd ω = Equiv.Perm.decomposeFin'Symm 0 σ →
      ∃ ω₀ : List (Fin n), ω = ω₀.map Fin.succ ∧
        (TauCeti.permCoxeterSystem (n + 1)).IsReduced ω₀ ∧
        (TauCeti.permCoxeterSystem (n + 1)).wordProd ω₀ = σ
  | [], σ, _, hprod => by
    refine ⟨[], rfl, ?_, ?_⟩
    · rw [CoxeterSystem.IsReduced, CoxeterSystem.wordProd_nil, CoxeterSystem.length_one,
        List.length_nil]
    · rw [CoxeterSystem.wordProd_nil] at hprod ⊢
      ext j
      have hj := congrArg (fun f : Equiv.Perm (Fin (n + 2)) ↦ f j.succ) hprod
      simp only [Equiv.Perm.coe_one, id_eq, Equiv.Perm.decomposeFin'Symm_succ,
        Fin.zero_succAbove] at hj ⊢
      exact congrArg Fin.val (Fin.succ_inj.mp hj)
  | a :: ω, σ, hred, hprod => by
    obtain ⟨hdesc, hred', hprod'⟩ := isLeftDescent_of_isReduced_cons _ hred hprod
    have ha_ne : a ≠ ⟨0, by omega⟩ := fun h ↦
      not_isLeftDescent_zero_decomposeFin'Symm_zero σ (h ▸ hdesc)
    obtain ⟨b, rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_of_val_ne (Fin.val_ne_of_ne ha_ne))
    rw [TauCeti.permCoxeterSystem_simple, transposition_succ_eq_decomposeFin'Symm,
      decomposeFin'Symm_zero_mul] at hprod'
    obtain ⟨ω₀, rfl, hred₀, hprod₀⟩ :=
      exists_map_succ_of_isReduced_decomposeFin'Symm_zero ω _ hred' hprod'
    refine ⟨b :: ω₀, rfl, ?_, ?_⟩
    · exact (isReduced_map_succ_iff (b :: ω₀)).mp (by simpa using hred)
    · rw [CoxeterSystem.wordProd_cons, hprod₀, TauCeti.permCoxeterSystem_simple,
        ← mul_assoc, TauCeti.BraidGroup.transposition_mul_self, one_mul]

private theorem decomposeFin'Symm_zero_finRotate (n : ℕ) :
    Equiv.Perm.decomposeFin'Symm 0 (finRotate (n + 1)) =
      TauCeti.BraidGroup.transposition (n := n + 2) ⟨0, by omega⟩ * finRotate (n + 2) := by
  ext x
  rw [Equiv.Perm.mul_apply]
  rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨j, rfl⟩
  · have h0 : ((finRotate (n + 2) 0 : Fin (n + 2)) : ℕ) = 1 := by
      rw [coe_finRotate]
      simp [Fin.ext_iff]
    rw [Equiv.Perm.decomposeFin'Symm_zero, Fin.val_zero,
      val_transposition_mk_eq_right (by omega) h0]
  · have hj := j.isLt
    rw [Equiv.Perm.decomposeFin'Symm_succ, Fin.zero_succAbove, Fin.val_succ]
    by_cases hlast : j = Fin.last n
    · have hj2 : j.succ = Fin.last (n + 1) := by
        rw [Fin.ext_iff, Fin.val_succ, Fin.val_last]
        rw [Fin.ext_iff, Fin.val_last] at hlast
        omega
      have hv1 : ((finRotate (n + 1) j : Fin (n + 1)) : ℕ) = 0 := by
        rw [coe_finRotate]; simp only [eq_true hlast, ↓reduceIte]
      have hv2 : ((finRotate (n + 2) j.succ : Fin (n + 2)) : ℕ) = 0 := by
        rw [coe_finRotate]; simp only [eq_true hj2, ↓reduceIte]
      rw [hv1, val_transposition_mk_eq_left (by omega) hv2]
    · have hj_lt : j.1 < n := by
        have hne : j.1 ≠ n := fun h ↦ hlast (Fin.ext (by simp [Fin.val_last, h]))
        omega
      have hj2 : j.succ ≠ Fin.last (n + 1) := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_succ, Fin.val_last] at hv
        omega
      have hv2 : ((finRotate (n + 2) j.succ : Fin (n + 2)) : ℕ) = j.1 + 2 := by
        rw [coe_finRotate_of_ne_last hj2, Fin.val_succ]
      rw [coe_finRotate_of_ne_last hlast,
        val_transposition_mk_of_ne (by omega) (by omega) (by omega), hv2]

/-- `List.finRange (n + 1)` is the unique reduced word for `finRotate (n + 2)`. -/
theorem finRange_unique_isReduced_finRotate :
    ∀ (n : ℕ) (ω : List (Fin (n + 1))),
      (TauCeti.permCoxeterSystem (n + 2)).IsReduced ω →
      (TauCeti.permCoxeterSystem (n + 2)).wordProd ω = finRotate (n + 2) →
      ω = List.finRange (n + 1)
  | 0, ω, hred, hprod => by
    have h1 : (TauCeti.permCoxeterSystem 2).length (finRotate 2) = 1 := by
      rw [TauCeti.permCoxeterSystem_length_eq_card_inversion]
      decide
    have hlen : ω.length = 1 := by rw [← hred.eq, hprod, h1]
    rcases ω with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> simp at hlen
    fin_cases a
    rfl
  | n + 1, ω, hred, hprod => by
    rcases ω with _ | ⟨a, ω'⟩
    · exfalso
      have h0 : (finRotate (n + 3)) 0 = (1 : Fin (n + 3)) := finRotate_apply_zero
      have h1 : ((TauCeti.permCoxeterSystem (n + 3)).wordProd []) 0 = 0 := by simp
      rw [hprod] at h1
      have : (1 : Fin (n + 3)) = 0 := h0.symm.trans h1
      simp at this
    · obtain ⟨hdesc, hred', hprod'⟩ := isLeftDescent_of_isReduced_cons _ hred hprod
      have ha : a = ⟨0, by omega⟩ := by
        rw [TauCeti.isLeftDescent_permCoxeterSystem_iff] at hdesc
        by_contra hne
        obtain ⟨b, rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_of_val_ne (Fin.val_ne_of_ne hne))
        have hlt : ((finRotate (n + 3))⁻¹ (TauCeti.BraidGroup.strandSucc b.succ) : ℕ) <
            ((finRotate (n + 3))⁻¹ (TauCeti.BraidGroup.strand b.succ) : ℕ) := hdesc
        have hb := b.isLt
        have hs1 : TauCeti.BraidGroup.strandSucc (n := n + 3) b.succ = ⟨b.1 + 2, by omega⟩ :=
          Fin.ext (by simp)
        have hs0 : TauCeti.BraidGroup.strand (n := n + 3) b.succ = ⟨b.1 + 1, by omega⟩ :=
          Fin.ext (by simp)
        have hv1 : ((finRotate (n + 3))⁻¹ ⟨b.1 + 2, by omega⟩ : ℕ) = b.1 + 1 := by
          have hne_last : (⟨b.1 + 1, by omega⟩ : Fin (n + 3)) ≠ Fin.last (n + 2) :=
            Fin.ne_of_val_ne (by simp; omega)
          have hfin : (finRotate (n + 3)) ⟨b.1 + 1, by omega⟩ = ⟨b.1 + 2, by omega⟩ :=
            Fin.ext (coe_finRotate_of_ne_last hne_last)
          have hsymm : (finRotate (n + 3))⁻¹ ⟨b.1 + 2, by omega⟩ = ⟨b.1 + 1, by omega⟩ :=
            (Equiv.symm_apply_eq (finRotate (n + 3))).mpr hfin.symm
          exact congrArg Fin.val hsymm
        have hv0 : ((finRotate (n + 3))⁻¹ ⟨b.1 + 1, by omega⟩ : ℕ) = b.1 := by
          have hne_last : (⟨b.1, by omega⟩ : Fin (n + 3)) ≠ Fin.last (n + 2) :=
            Fin.ne_of_val_ne (by simp; omega)
          have hfin : (finRotate (n + 3)) ⟨b.1, by omega⟩ = ⟨b.1 + 1, by omega⟩ :=
            Fin.ext (coe_finRotate_of_ne_last hne_last)
          have hsymm : (finRotate (n + 3))⁻¹ ⟨b.1 + 1, by omega⟩ = ⟨b.1, by omega⟩ :=
            (Equiv.symm_apply_eq (finRotate (n + 3))).mpr hfin.symm
          exact congrArg Fin.val hsymm
        rw [hs1, hs0, hv1, hv0] at hlt
        omega
      subst ha
      rw [TauCeti.permCoxeterSystem_simple, ← decomposeFin'Symm_zero_finRotate (n + 1)] at hprod'
      obtain ⟨ω₀, rfl, hred₀, hprod₀⟩ :=
        exists_map_succ_of_isReduced_decomposeFin'Symm_zero ω' _ hred' hprod'
      have h0 := finRange_unique_isReduced_finRotate n ω₀ hred₀ hprod₀
      rw [List.finRange_succ]
      exact congrArg (0 :: ·) (congrArg (List.map Fin.succ) h0)

/-- The intermediate permutation `tPerm r hr = s_{r - 2} * zPerm r hr` in `Equiv.Perm (Fin r)`
(`r ≥ 4`), with 0-indexed one-line notation `1, 2, ..., r - 4, r - 2, r - 3, r - 1, 0`. -/
def tPerm (r : ℕ) (hr : 4 ≤ r) : Equiv.Perm (Fin r) :=
  TauCeti.BraidGroup.transposition (⟨r - 2, by omega⟩ : Fin (r - 1)) * zPerm r hr

/-- Evaluation of `tPerm r hr` on `i : Fin r`. -/
theorem tPerm_val_apply {r : ℕ} (hr : 4 ≤ r) (i : Fin r) :
    (tPerm r hr i : ℕ) =
      if i.1 + 4 < r then i.1 + 1
      else if i.1 + 4 = r then r - 2
      else if i.1 + 3 = r then r - 3
      else if i.1 + 2 = r then r - 1
      else 0 := by
  rw [tPerm, Equiv.Perm.mul_apply]
  have hi := i.isLt
  have hz := zPerm_val_apply hr i
  by_cases h1 : i.1 + 4 < r
  · simp only [eq_true h1, ↓reduceIte] at hz ⊢
    exact (val_transposition_mk_of_ne (by omega) (by rw [hz]; omega) (by rw [hz]; omega)).trans hz
  · by_cases h2 : i.1 + 4 = r
    · simp only [eq_false h1, eq_true h2, ↓reduceIte] at hz ⊢
      have hve := val_transposition_mk_eq_right (n := r) (a := r - 2) (by omega)
        (by rw [hz]; omega)
      omega
    · by_cases h3 : i.1 + 3 = r
      · simp only [eq_false h1, eq_false h2, eq_true h3, ↓reduceIte] at hz ⊢
        exact (val_transposition_mk_of_ne (by omega) (by rw [hz]; omega) (by rw [hz]; omega)).trans
          hz
      · by_cases h4 : i.1 + 2 = r
        · simp only [eq_false h1, eq_false h2, eq_false h3, eq_true h4, ↓reduceIte] at hz ⊢
          have hve := val_transposition_mk_eq_left (n := r) (a := r - 2) (by omega) hz
          omega
        · simp only [eq_false h1, eq_false h2, eq_false h3, eq_false h4, ↓reduceIte] at hz ⊢
          exact (val_transposition_mk_of_ne (by omega)
            (by rw [hz]; omega) (by rw [hz]; omega)).trans hz

/-- Inductive relation `decomposeFin'Symm 0 (tPerm (n + 1)) = s_0 * tPerm (n + 2)`. -/
theorem decomposeFin'Symm_zero_tPerm {n : ℕ} (hn : 4 ≤ n + 1) :
    Equiv.Perm.decomposeFin'Symm 0 (tPerm (n + 1) hn) =
      TauCeti.BraidGroup.transposition (n := n + 2) ⟨0, by omega⟩ *
        tPerm (n + 2) (by omega) := by
  ext x
  rw [Equiv.Perm.mul_apply]
  rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨j, rfl⟩
  · have h0 : (tPerm (n + 2) (by omega) 0 : ℕ) = 1 := by
      rw [tPerm_val_apply, Fin.val_zero]
      simp [show 0 + 4 < n + 2 by omega]
    rw [Equiv.Perm.decomposeFin'Symm_zero, Fin.val_zero,
      val_transposition_mk_eq_right (by omega) h0]
  · have hj := j.isLt
    rw [Equiv.Perm.decomposeFin'Symm_succ, Fin.zero_succAbove, Fin.val_succ]
    have ht1 := tPerm_val_apply hn j
    have ht2 := tPerm_val_apply (by omega : 4 ≤ n + 2) j.succ
    have hjs : (j.succ : ℕ) = j.1 + 1 := Fin.val_succ j
    rw [hjs] at ht2
    by_cases h1 : j.1 + 4 < n + 1
    · have h1' : (j.1 + 1) + 4 < n + 2 := by omega
      simp only [eq_true h1, ↓reduceIte] at ht1
      simp only [eq_true h1', ↓reduceIte] at ht2
      rw [ht1,
        val_transposition_mk_of_ne (by omega) (by rw [ht2]; omega) (by rw [ht2]; omega), ht2]
    · by_cases h2 : j.1 + 4 = n + 1
      · have h1' : ¬ (j.1 + 1) + 4 < n + 2 := by omega
        have h2' : (j.1 + 1) + 4 = n + 2 := by omega
        simp only [eq_false h1, eq_true h2, ↓reduceIte] at ht1
        simp only [eq_false h1', eq_true h2', ↓reduceIte] at ht2
        rw [ht1, val_transposition_mk_of_ne (by omega) (by rw [ht2]; omega) (by rw [ht2]; omega),
          ht2]
        omega
      · by_cases h3 : j.1 + 3 = n + 1
        · have h1' : ¬ (j.1 + 1) + 4 < n + 2 := by omega
          have h2' : ¬ (j.1 + 1) + 4 = n + 2 := by omega
          have h3' : (j.1 + 1) + 3 = n + 2 := by omega
          simp only [eq_false h1, eq_false h2, eq_true h3, ↓reduceIte] at ht1
          simp only [eq_false h1', eq_false h2', eq_true h3', ↓reduceIte] at ht2
          rw [ht1, val_transposition_mk_of_ne (by omega) (by rw [ht2]; omega) (by rw [ht2]; omega),
            ht2]
          omega
        · by_cases h4 : j.1 + 2 = n + 1
          · have h1' : ¬ (j.1 + 1) + 4 < n + 2 := by omega
            have h2' : ¬ (j.1 + 1) + 4 = n + 2 := by omega
            have h3' : ¬ (j.1 + 1) + 3 = n + 2 := by omega
            have h4' : (j.1 + 1) + 2 = n + 2 := by omega
            simp only [eq_false h1, eq_false h2, eq_false h3, eq_true h4, ↓reduceIte] at ht1
            simp only [eq_false h1', eq_false h2', eq_false h3', eq_true h4', ↓reduceIte] at ht2
            rw [ht1,
              val_transposition_mk_of_ne (by omega) (by rw [ht2]; omega) (by rw [ht2]; omega), ht2]
            omega
          · have h1' : ¬ (j.1 + 1) + 4 < n + 2 := by omega
            have h2' : ¬ (j.1 + 1) + 4 = n + 2 := by omega
            have h3' : ¬ (j.1 + 1) + 3 = n + 2 := by omega
            have h4' : ¬ (j.1 + 1) + 2 = n + 2 := by omega
            simp only [eq_false h1, eq_false h2, eq_false h3, eq_false h4, ↓reduceIte] at ht1
            simp only [eq_false h1', eq_false h2', eq_false h3', eq_false h4', ↓reduceIte] at ht2
            rw [ht1, val_transposition_mk_eq_left (by omega) ht2]

/-- Left-multiplying `tPerm r hr` by the transposition `s_{r - 3}` yields `finRotate r`. -/
theorem transposition_mul_tPerm_eq_finRotate {r : ℕ} (hr : 4 ≤ r) :
    TauCeti.BraidGroup.transposition (n := r) ⟨r - 3, by omega⟩ * tPerm r hr = finRotate r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  ext x
  rw [Equiv.Perm.mul_apply, coe_finRotate]
  have hx := x.isLt
  have ht := tPerm_val_apply hr x
  simp only [Fin.ext_iff, Fin.val_last]
  by_cases h1 : x.1 + 4 < m + 1
  · simp only [eq_true h1, ↓reduceIte] at ht
    rw [val_transposition_mk_of_ne (by omega) (by rw [ht]; omega) (by rw [ht]; omega), ht]
    simp only [eq_false (show x.1 ≠ m by omega), ↓reduceIte]
  · by_cases h2 : x.1 + 4 = m + 1
    · simp only [eq_false h1, eq_true h2, ↓reduceIte] at ht
      rw [val_transposition_mk_eq_right (by omega) (by rw [ht]; omega)]
      simp only [eq_false (show x.1 ≠ m by omega), ↓reduceIte]
      omega
    · by_cases h3 : x.1 + 3 = m + 1
      · simp only [eq_false h1, eq_false h2, eq_true h3, ↓reduceIte] at ht
        rw [val_transposition_mk_eq_left (by omega) ht]
        simp only [eq_false (show x.1 ≠ m by omega), ↓reduceIte]
        omega
      · by_cases h4 : x.1 + 2 = m + 1
        · simp only [eq_false h1, eq_false h2, eq_false h3, eq_true h4, ↓reduceIte] at ht
          rw [val_transposition_mk_of_ne (by omega) (by rw [ht]; omega) (by rw [ht]; omega), ht]
          simp only [eq_false (show x.1 ≠ m by omega), ↓reduceIte]
          omega
        · simp only [eq_false h1, eq_false h2, eq_false h3, eq_false h4, ↓reduceIte] at ht
          rw [val_transposition_mk_of_ne (by omega) (by rw [ht]; omega) (by rw [ht]; omega), ht]
          simp only [eq_true (show x.1 = m by omega), ↓reduceIte]

/-- Inductive relation `decomposeFin'Symm 0 (zPerm (n + 1)) = s_0 * zPerm (n + 2)`. -/
theorem decomposeFin'Symm_zero_zPerm {n : ℕ} (hn : 4 ≤ n + 1) :
    Equiv.Perm.decomposeFin'Symm 0 (zPerm (n + 1) hn) =
      TauCeti.BraidGroup.transposition (n := n + 2) ⟨0, by omega⟩ *
        zPerm (n + 2) (by omega) := by
  ext x
  rw [Equiv.Perm.mul_apply]
  rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨j, rfl⟩
  · have h0 : (zPerm (n + 2) (by omega) 0 : ℕ) = 1 := by
      rw [zPerm_val_apply, Fin.val_zero]
      simp [show 0 + 4 < n + 2 by omega]
    rw [Equiv.Perm.decomposeFin'Symm_zero, Fin.val_zero,
      val_transposition_mk_eq_right (by omega) h0]
  · have hj := j.isLt
    rw [Equiv.Perm.decomposeFin'Symm_succ, Fin.zero_succAbove, Fin.val_succ]
    have hz1 := zPerm_val_apply hn j
    have hz2 := zPerm_val_apply (by omega : 4 ≤ n + 2) j.succ
    have hjs : (j.succ : ℕ) = j.1 + 1 := Fin.val_succ j
    rw [hjs] at hz2
    by_cases h1 : j.1 + 4 < n + 1
    · have h1' : (j.1 + 1) + 4 < n + 2 := by omega
      simp only [eq_true h1, ↓reduceIte] at hz1
      simp only [eq_true h1', ↓reduceIte] at hz2
      rw [hz1,
        val_transposition_mk_of_ne (by omega) (by rw [hz2]; omega) (by rw [hz2]; omega), hz2]
    · by_cases h2 : j.1 + 4 = n + 1
      · have h1' : ¬ (j.1 + 1) + 4 < n + 2 := by omega
        have h2' : (j.1 + 1) + 4 = n + 2 := by omega
        simp only [eq_false h1, eq_true h2, ↓reduceIte] at hz1
        simp only [eq_false h1', eq_true h2', ↓reduceIte] at hz2
        rw [hz1, val_transposition_mk_of_ne (by omega) (by rw [hz2]; omega) (by rw [hz2]; omega),
          hz2]
        omega
      · by_cases h3 : j.1 + 3 = n + 1
        · have h1' : ¬ (j.1 + 1) + 4 < n + 2 := by omega
          have h2' : ¬ (j.1 + 1) + 4 = n + 2 := by omega
          have h3' : (j.1 + 1) + 3 = n + 2 := by omega
          simp only [eq_false h1, eq_false h2, eq_true h3, ↓reduceIte] at hz1
          simp only [eq_false h1', eq_false h2', eq_true h3', ↓reduceIte] at hz2
          rw [hz1, val_transposition_mk_of_ne (by omega) (by rw [hz2]; omega) (by rw [hz2]; omega),
            hz2]
          omega
        · by_cases h4 : j.1 + 2 = n + 1
          · have h1' : ¬ (j.1 + 1) + 4 < n + 2 := by omega
            have h2' : ¬ (j.1 + 1) + 4 = n + 2 := by omega
            have h3' : ¬ (j.1 + 1) + 3 = n + 2 := by omega
            have h4' : (j.1 + 1) + 2 = n + 2 := by omega
            simp only [eq_false h1, eq_false h2, eq_false h3, eq_true h4, ↓reduceIte] at hz1
            simp only [eq_false h1', eq_false h2', eq_false h3', eq_true h4', ↓reduceIte] at hz2
            rw [hz1,
              val_transposition_mk_of_ne (by omega) (by rw [hz2]; omega) (by rw [hz2]; omega), hz2]
            omega
          · have h1' : ¬ (j.1 + 1) + 4 < n + 2 := by omega
            have h2' : ¬ (j.1 + 1) + 4 = n + 2 := by omega
            have h3' : ¬ (j.1 + 1) + 3 = n + 2 := by omega
            have h4' : ¬ (j.1 + 1) + 2 = n + 2 := by omega
            simp only [eq_false h1, eq_false h2, eq_false h3, eq_false h4, ↓reduceIte] at hz1
            simp only [eq_false h1', eq_false h2', eq_false h3', eq_false h4', ↓reduceIte] at hz2
            rw [hz1, val_transposition_mk_eq_left (by omega) hz2]

private theorem symm_tPerm_eq_mk {r : ℕ} (hr : 4 ≤ r) {m : ℕ} (hm : m < r) (y : Fin r)
    (hy : (tPerm r hr ⟨m, hm⟩ : ℕ) = y.1) : (tPerm r hr)⁻¹ y = ⟨m, hm⟩ :=
  (Equiv.symm_apply_eq (tPerm r hr)).mpr (Fin.ext hy).symm

/-- Left descents of `tPerm r hr` (`r ≥ 4`) are `0` and `r - 3`. -/
theorem isLeftDescent_tPerm_iff {r : ℕ} (hr : 4 ≤ r) {a : Fin (r - 1)} :
    (TauCeti.permCoxeterSystem r).IsLeftDescent (tPerm r hr) a ↔
      a.1 = 0 ∨ a.1 = r - 3 := by
  rw [TauCeti.isLeftDescent_permCoxeterSystem_iff, Fin.lt_def]
  have ha := a.isLt
  by_cases h0 : a.1 = 0
  · simp only [h0, true_or, iff_true]
    have hs0 : (tPerm r hr)⁻¹ (TauCeti.BraidGroup.strand a) = ⟨r - 1, by omega⟩ := by
      refine symm_tPerm_eq_mk hr (by omega) _ ?_
      rw [tPerm_val_apply]
      simp only [eq_false (show ¬ (r - 1) + 4 < r by omega),
        eq_false (show ¬ (r - 1) + 4 = r by omega),
        eq_false (show ¬ (r - 1) + 3 = r by omega),
        eq_false (show ¬ (r - 1) + 2 = r by omega), ↓reduceIte,
        TauCeti.BraidGroup.val_strand, h0]
    have hlt := ((tPerm r hr)⁻¹ (TauCeti.BraidGroup.strandSucc a)).isLt
    have hne : (tPerm r hr)⁻¹ (TauCeti.BraidGroup.strandSucc a) ≠ ⟨r - 1, by omega⟩ := by
      intro heq
      have h1 : TauCeti.BraidGroup.strandSucc a = tPerm r hr ⟨r - 1, by omega⟩ :=
        (Equiv.symm_apply_eq (tPerm r hr)).mp heq
      have hval := congrArg Fin.val h1
      rw [TauCeti.BraidGroup.val_strandSucc, tPerm_val_apply] at hval
      simp only [eq_false (show ¬ (r - 1) + 4 < r by omega),
        eq_false (show ¬ (r - 1) + 4 = r by omega),
        eq_false (show ¬ (r - 1) + 3 = r by omega),
        eq_false (show ¬ (r - 1) + 2 = r by omega), ↓reduceIte] at hval
      omega
    rw [hs0]
    have hv : ((tPerm r hr)⁻¹ (TauCeti.BraidGroup.strandSucc a) : ℕ) ≠ r - 1 :=
      fun h ↦ hne (Fin.ext h)
    change ((tPerm r hr)⁻¹ (TauCeti.BraidGroup.strandSucc a) : ℕ) < r - 1
    omega
  · by_cases h1 : a.1 + 4 < r
    · have hs0 : (tPerm r hr)⁻¹ (TauCeti.BraidGroup.strand a) = ⟨a.1 - 1, by omega⟩ := by
        refine symm_tPerm_eq_mk hr (by omega) _ ?_
        rw [tPerm_val_apply]
        simp only [eq_true (show (a.1 - 1) + 4 < r by omega), ↓reduceIte,
          TauCeti.BraidGroup.val_strand]
        omega
      have hs1 : (tPerm r hr)⁻¹ (TauCeti.BraidGroup.strandSucc a) = ⟨a.1, by omega⟩ := by
        refine symm_tPerm_eq_mk hr (by omega) _ ?_
        rw [tPerm_val_apply]
        simp only [eq_true h1, ↓reduceIte, TauCeti.BraidGroup.val_strandSucc]
      rw [hs0, hs1]
      change a.1 < a.1 - 1 ↔ a.1 = 0 ∨ a.1 = r - 3
      omega
    · by_cases h2 : a.1 + 4 = r
      · have hs0 : (tPerm r hr)⁻¹ (TauCeti.BraidGroup.strand a) = ⟨r - 5, by omega⟩ := by
          refine symm_tPerm_eq_mk hr (by omega) _ ?_
          rw [tPerm_val_apply]
          simp only [eq_true (show (r - 5) + 4 < r by omega), ↓reduceIte,
            TauCeti.BraidGroup.val_strand]
          omega
        have hs1 : (tPerm r hr)⁻¹ (TauCeti.BraidGroup.strandSucc a) = ⟨r - 3, by omega⟩ := by
          refine symm_tPerm_eq_mk hr (by omega) _ ?_
          rw [tPerm_val_apply]
          simp only [eq_false (show ¬ (r - 3) + 4 < r by omega),
            eq_false (show ¬ (r - 3) + 4 = r by omega),
            eq_true (show (r - 3) + 3 = r by omega), ↓reduceIte,
            TauCeti.BraidGroup.val_strandSucc]
          omega
        rw [hs0, hs1]
        change r - 3 < r - 5 ↔ a.1 = 0 ∨ a.1 = r - 3
        omega
      · by_cases h3 : a.1 + 3 = r
        · have hs0 : (tPerm r hr)⁻¹ (TauCeti.BraidGroup.strand a) = ⟨r - 3, by omega⟩ := by
            refine symm_tPerm_eq_mk hr (by omega) _ ?_
            rw [tPerm_val_apply]
            simp only [eq_false (show ¬ (r - 3) + 4 < r by omega),
              eq_false (show ¬ (r - 3) + 4 = r by omega),
              eq_true (show (r - 3) + 3 = r by omega), ↓reduceIte,
              TauCeti.BraidGroup.val_strand]
            omega
          have hs1 : (tPerm r hr)⁻¹ (TauCeti.BraidGroup.strandSucc a) = ⟨r - 4, by omega⟩ := by
            refine symm_tPerm_eq_mk hr (by omega) _ ?_
            rw [tPerm_val_apply]
            simp only [eq_false (show ¬ (r - 4) + 4 < r by omega),
              eq_true (show (r - 4) + 4 = r by omega), ↓reduceIte,
              TauCeti.BraidGroup.val_strandSucc]
            omega
          rw [hs0, hs1]
          change r - 4 < r - 3 ↔ a.1 = 0 ∨ a.1 = r - 3
          omega
        · have hs0 : (tPerm r hr)⁻¹ (TauCeti.BraidGroup.strand a) = ⟨r - 4, by omega⟩ := by
            refine symm_tPerm_eq_mk hr (by omega) _ ?_
            rw [tPerm_val_apply]
            simp only [eq_false (show ¬ (r - 4) + 4 < r by omega),
              eq_true (show (r - 4) + 4 = r by omega), ↓reduceIte,
              TauCeti.BraidGroup.val_strand]
            omega
          have hs1 : (tPerm r hr)⁻¹ (TauCeti.BraidGroup.strandSucc a) = ⟨r - 2, by omega⟩ := by
            refine symm_tPerm_eq_mk hr (by omega) _ ?_
            rw [tPerm_val_apply]
            simp only [eq_false (show ¬ (r - 2) + 4 < r by omega),
              eq_false (show ¬ (r - 2) + 4 = r by omega),
              eq_false (show ¬ (r - 2) + 3 = r by omega),
              eq_true (show (r - 2) + 2 = r by omega), ↓reduceIte,
              TauCeti.BraidGroup.val_strandSucc]
            omega
          rw [hs0, hs1]
          change r - 2 < r - 4 ↔ a.1 = 0 ∨ a.1 = r - 3
          omega

private theorem symm_zPerm_eq_mk {r : ℕ} (hr : 4 ≤ r) {m : ℕ} (hm : m < r) (y : Fin r)
    (hy : (zPerm r hr ⟨m, hm⟩ : ℕ) = y.1) : (zPerm r hr)⁻¹ y = ⟨m, hm⟩ :=
  (Equiv.symm_apply_eq (zPerm r hr)).mpr (Fin.ext hy).symm

/-- Left descents of `zPerm r hr` (`r ≥ 4`) are `0` and `r - 2`. -/
theorem isLeftDescent_zPerm_iff {r : ℕ} (hr : 4 ≤ r) {a : Fin (r - 1)} :
    (TauCeti.permCoxeterSystem r).IsLeftDescent (zPerm r hr) a ↔
      a.1 = 0 ∨ a.1 = r - 2 := by
  rw [TauCeti.isLeftDescent_permCoxeterSystem_iff, Fin.lt_def]
  have ha := a.isLt
  by_cases h0 : a.1 = 0
  · simp only [h0, true_or, iff_true]
    have hs0 : (zPerm r hr)⁻¹ (TauCeti.BraidGroup.strand a) = ⟨r - 1, by omega⟩ := by
      refine symm_zPerm_eq_mk hr (by omega) _ ?_
      rw [zPerm_val_apply]
      simp only [eq_false (show ¬ (r - 1) + 4 < r by omega),
        eq_false (show ¬ (r - 1) + 4 = r by omega),
        eq_false (show ¬ (r - 1) + 3 = r by omega),
        eq_false (show ¬ (r - 1) + 2 = r by omega), ↓reduceIte,
        TauCeti.BraidGroup.val_strand, h0]
    have hlt := ((zPerm r hr)⁻¹ (TauCeti.BraidGroup.strandSucc a)).isLt
    have hne : (zPerm r hr)⁻¹ (TauCeti.BraidGroup.strandSucc a) ≠ ⟨r - 1, by omega⟩ := by
      intro heq
      have h1 : TauCeti.BraidGroup.strandSucc a = zPerm r hr ⟨r - 1, by omega⟩ :=
        (Equiv.symm_apply_eq (zPerm r hr)).mp heq
      have hval := congrArg Fin.val h1
      rw [TauCeti.BraidGroup.val_strandSucc, zPerm_val_apply] at hval
      simp only [eq_false (show ¬ (r - 1) + 4 < r by omega),
        eq_false (show ¬ (r - 1) + 4 = r by omega),
        eq_false (show ¬ (r - 1) + 3 = r by omega),
        eq_false (show ¬ (r - 1) + 2 = r by omega), ↓reduceIte] at hval
      omega
    rw [hs0]
    have hv : ((zPerm r hr)⁻¹ (TauCeti.BraidGroup.strandSucc a) : ℕ) ≠ r - 1 :=
      fun h ↦ hne (Fin.ext h)
    change ((zPerm r hr)⁻¹ (TauCeti.BraidGroup.strandSucc a) : ℕ) < r - 1
    omega
  · by_cases h1 : a.1 + 4 < r
    · have hs0 : (zPerm r hr)⁻¹ (TauCeti.BraidGroup.strand a) = ⟨a.1 - 1, by omega⟩ := by
        refine symm_zPerm_eq_mk hr (by omega) _ ?_
        rw [zPerm_val_apply]
        simp only [eq_true (show (a.1 - 1) + 4 < r by omega), ↓reduceIte,
          TauCeti.BraidGroup.val_strand]
        omega
      have hs1 : (zPerm r hr)⁻¹ (TauCeti.BraidGroup.strandSucc a) = ⟨a.1, by omega⟩ := by
        refine symm_zPerm_eq_mk hr (by omega) _ ?_
        rw [zPerm_val_apply]
        simp only [eq_true h1, ↓reduceIte, TauCeti.BraidGroup.val_strandSucc]
      rw [hs0, hs1]
      change a.1 < a.1 - 1 ↔ a.1 = 0 ∨ a.1 = r - 2
      omega
    · by_cases h2 : a.1 + 4 = r
      · have hs0 : (zPerm r hr)⁻¹ (TauCeti.BraidGroup.strand a) = ⟨r - 5, by omega⟩ := by
          refine symm_zPerm_eq_mk hr (by omega) _ ?_
          rw [zPerm_val_apply]
          simp only [eq_true (show (r - 5) + 4 < r by omega), ↓reduceIte,
            TauCeti.BraidGroup.val_strand]
          omega
        have hs1 : (zPerm r hr)⁻¹ (TauCeti.BraidGroup.strandSucc a) = ⟨r - 3, by omega⟩ := by
          refine symm_zPerm_eq_mk hr (by omega) _ ?_
          rw [zPerm_val_apply]
          simp only [eq_false (show ¬ (r - 3) + 4 < r by omega),
            eq_false (show ¬ (r - 3) + 4 = r by omega),
            eq_true (show (r - 3) + 3 = r by omega), ↓reduceIte,
            TauCeti.BraidGroup.val_strandSucc]
          omega
        rw [hs0, hs1]
        change r - 3 < r - 5 ↔ a.1 = 0 ∨ a.1 = r - 2
        omega
      · by_cases h3 : a.1 + 3 = r
        · have hs0 : (zPerm r hr)⁻¹ (TauCeti.BraidGroup.strand a) = ⟨r - 3, by omega⟩ := by
            refine symm_zPerm_eq_mk hr (by omega) _ ?_
            rw [zPerm_val_apply]
            simp only [eq_false (show ¬ (r - 3) + 4 < r by omega),
              eq_false (show ¬ (r - 3) + 4 = r by omega),
              eq_true (show (r - 3) + 3 = r by omega), ↓reduceIte,
              TauCeti.BraidGroup.val_strand]
            omega
          have hs1 : (zPerm r hr)⁻¹ (TauCeti.BraidGroup.strandSucc a) = ⟨r - 2, by omega⟩ := by
            refine symm_zPerm_eq_mk hr (by omega) _ ?_
            rw [zPerm_val_apply]
            simp only [eq_false (show ¬ (r - 2) + 4 < r by omega),
              eq_false (show ¬ (r - 2) + 4 = r by omega),
              eq_false (show ¬ (r - 2) + 3 = r by omega),
              eq_true (show (r - 2) + 2 = r by omega), ↓reduceIte,
              TauCeti.BraidGroup.val_strandSucc]
            omega
          rw [hs0, hs1]
          change r - 2 < r - 3 ↔ a.1 = 0 ∨ a.1 = r - 2
          omega
        · have hs0 : (zPerm r hr)⁻¹ (TauCeti.BraidGroup.strand a) = ⟨r - 2, by omega⟩ := by
            refine symm_zPerm_eq_mk hr (by omega) _ ?_
            rw [zPerm_val_apply]
            simp only [eq_false (show ¬ (r - 2) + 4 < r by omega),
              eq_false (show ¬ (r - 2) + 4 = r by omega),
              eq_false (show ¬ (r - 2) + 3 = r by omega),
              eq_true (show (r - 2) + 2 = r by omega), ↓reduceIte,
              TauCeti.BraidGroup.val_strand]
            omega
          have hs1 : (zPerm r hr)⁻¹ (TauCeti.BraidGroup.strandSucc a) = ⟨r - 4, by omega⟩ := by
            refine symm_zPerm_eq_mk hr (by omega) _ ?_
            rw [zPerm_val_apply]
            simp only [eq_false (show ¬ (r - 4) + 4 < r by omega),
              eq_true (show (r - 4) + 4 = r by omega), ↓reduceIte,
              TauCeti.BraidGroup.val_strandSucc]
            omega
          rw [hs0, hs1]
          change r - 4 < r - 2 ↔ a.1 = 0 ∨ a.1 = r - 2
          omega

/-- Explicit reduced-word family `tCellWord r a` (`0 ≤ a ≤ r - 2`) for `tPerm r hr`. -/
def tCellWord : (r : ℕ) → (a : ℕ) → List (Fin (r - 1))
  | 0, _ => []
  | 1, _ => []
  | 2, _ => []
  | 3, _ => []
  | 4, 0 => [0, 1, 2, 0]
  | 4, 1 => [0, 1, 0, 2]
  | 4, _ => [1, 0, 1, 2]
  | r + 5, a =>
    if a = r + 3 then ⟨r + 2, by omega⟩ :: List.finRange (r + 4)
    else ⟨0, by omega⟩ :: (tCellWord (r + 4) a).map Fin.succ

/-- Base word `tCellWord 4 0 = [0, 1, 2, 0]`. -/
@[simp]
theorem tCellWord_four_zero : tCellWord 4 0 = [0, 1, 2, 0] := by rfl

/-- Base word `tCellWord 4 1 = [0, 1, 0, 2]`. -/
@[simp]
theorem tCellWord_four_one : tCellWord 4 1 = [0, 1, 0, 2] := by rfl

/-- Base word `tCellWord 4 2 = [1, 0, 1, 2]`. -/
@[simp]
theorem tCellWord_four_two : tCellWord 4 2 = [1, 0, 1, 2] := by rfl

/-- Inductive step formula for `tCellWord (r + 5) a`. -/
theorem tCellWord_add_five (r a : ℕ) :
    tCellWord (r + 5) a =
      if a = r + 3 then ⟨r + 2, by omega⟩ :: List.finRange (r + 4)
      else ⟨0, by omega⟩ :: (tCellWord (r + 4) a).map Fin.succ := by
  rfl

/-- Top-index inductive formula for `tCellWord (r + 5) (r + 3)`. -/
theorem tCellWord_add_five_top (r : ℕ) :
    tCellWord (r + 5) (r + 3) = ⟨r + 2, by omega⟩ :: List.finRange (r + 4) := by
  rw [tCellWord_add_five, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Non-top inductive formula for `tCellWord (r + 5) a` (`a ≠ r + 3`). -/
theorem tCellWord_add_five_of_ne (r : ℕ) {a : ℕ} (ha : a ≠ r + 3) :
    tCellWord (r + 5) a = ⟨0, by omega⟩ :: (tCellWord (r + 4) a).map Fin.succ := by
  rw [tCellWord_add_five, ite_eq_right_iff.mpr fun h ↦ absurd h ha]

/-- Explicit reduced-word family `zCellWord r a b` (`a + b < r - 1`) for `zPerm r hr` (`r ≥ 4`),
mapping each cell `(a, b) ∈ YoungDiagram.staircase (r - 1)` to its exact reduced word. -/
def zCellWord : (r : ℕ) → (a b : ℕ) → List (Fin (r - 1))
  | 0, _, _ => []
  | 1, _, _ => []
  | 2, _, _ => []
  | 3, _, _ => []
  | 4, 0, 0 => [2, 0, 1, 2, 0]
  | 4, 0, 1 => [0, 2, 1, 2, 0]
  | 4, 0, _ => [0, 1, 2, 1, 0]
  | 4, 1, 0 => [2, 0, 1, 0, 2]
  | 4, 1, _ => [0, 2, 1, 0, 2]
  | 4, _, _ => [2, 1, 0, 1, 2]
  | r + 5, a, 0 => ⟨r + 3, by omega⟩ :: tCellWord (r + 5) a
  | r + 5, a, b + 1 => ⟨0, by omega⟩ :: (zCellWord (r + 4) a b).map Fin.succ

/-- Base word `zCellWord 4 0 0 = [2, 0, 1, 2, 0]`. -/
@[simp]
theorem zCellWord_four_zero_zero : zCellWord 4 0 0 = [2, 0, 1, 2, 0] := by rfl

/-- Base word `zCellWord 4 0 1 = [0, 2, 1, 2, 0]`. -/
@[simp]
theorem zCellWord_four_zero_one : zCellWord 4 0 1 = [0, 2, 1, 2, 0] := by rfl

/-- Base word `zCellWord 4 0 2 = [0, 1, 2, 1, 0]`. -/
@[simp]
theorem zCellWord_four_zero_two : zCellWord 4 0 2 = [0, 1, 2, 1, 0] := by rfl

/-- Base word `zCellWord 4 1 0 = [2, 0, 1, 0, 2]`. -/
@[simp]
theorem zCellWord_four_one_zero : zCellWord 4 1 0 = [2, 0, 1, 0, 2] := by rfl

/-- Base word `zCellWord 4 1 1 = [0, 2, 1, 0, 2]`. -/
@[simp]
theorem zCellWord_four_one_one : zCellWord 4 1 1 = [0, 2, 1, 0, 2] := by rfl

/-- Base word `zCellWord 4 2 0 = [2, 1, 0, 1, 2]`. -/
@[simp]
theorem zCellWord_four_two_zero : zCellWord 4 2 0 = [2, 1, 0, 1, 2] := by rfl

/-- Zero-column inductive formula for `zCellWord (r + 5) a 0`. -/
@[simp]
theorem zCellWord_add_five_zero (r a : ℕ) :
    zCellWord (r + 5) a 0 = ⟨r + 3, by omega⟩ :: tCellWord (r + 5) a := by
  rfl

/-- Positive-column inductive formula for `zCellWord (r + 5) a (b + 1)`. -/
@[simp]
theorem zCellWord_add_five_succ (r a b : ℕ) :
    zCellWord (r + 5) a (b + 1) = ⟨0, by omega⟩ :: (zCellWord (r + 4) a b).map Fin.succ := by
  rfl

private theorem wordProd_tCellWord_four_zero :
    (TauCeti.permCoxeterSystem 4).wordProd (tCellWord 4 0) = tPerm 4 (by omega) := by
  ext x
  rw [TauCeti.permCoxeterSystem_wordProd, tPerm_val_apply]
  fin_cases x <;> simp [TauCeti.BraidGroup.val_transposition_apply]

private theorem wordProd_tCellWord_four_one :
    (TauCeti.permCoxeterSystem 4).wordProd (tCellWord 4 1) = tPerm 4 (by omega) := by
  ext x
  rw [TauCeti.permCoxeterSystem_wordProd, tPerm_val_apply]
  fin_cases x <;> simp [TauCeti.BraidGroup.val_transposition_apply]

private theorem wordProd_tCellWord_four_two :
    (TauCeti.permCoxeterSystem 4).wordProd (tCellWord 4 2) = tPerm 4 (by omega) := by
  ext x
  rw [TauCeti.permCoxeterSystem_wordProd, tPerm_val_apply]
  fin_cases x <;> simp [TauCeti.BraidGroup.val_transposition_apply]

/-- Coxeter length of `tPerm 4` is `4`. -/
theorem length_tPerm_four :
    (TauCeti.permCoxeterSystem 4).length (tPerm 4 (by omega)) = 4 := by
  rw [TauCeti.permCoxeterSystem_length_eq_card_inversion]
  have heq : (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦
      p.1 < p.2 ∧ tPerm 4 (by omega) p.2 < tPerm 4 (by omega) p.1) =
      {(0, 1), (0, 3), (1, 3), (2, 3)} := by
    ext ⟨i, j⟩
    simp_rw [Fin.lt_def]
    fin_cases i <;> fin_cases j <;> simp [tPerm_val_apply]
  rw [heq]
  decide

/-- Every `tCellWord r a` (`a < r - 1`, `r ≥ 4`) is reduced and evaluates to `tPerm r hr`. -/
theorem tCellWord_wordProd_and_isReduced :
    ∀ (r : ℕ) (hr : 4 ≤ r) {a : ℕ} (_ha : a < r - 1),
      (TauCeti.permCoxeterSystem r).IsReduced (tCellWord r a) ∧
      (TauCeti.permCoxeterSystem r).wordProd (tCellWord r a) = tPerm r hr
  | 0, hr, _, _ => by omega
  | 1, hr, _, _ => by omega
  | 2, hr, _, _ => by omega
  | 3, hr, _, _ => by omega
  | 4, _, 0, _ => by
    refine ⟨?_, wordProd_tCellWord_four_zero⟩
    rw [CoxeterSystem.IsReduced, wordProd_tCellWord_four_zero, length_tPerm_four]
    rfl
  | 4, _, 1, _ => by
    refine ⟨?_, wordProd_tCellWord_four_one⟩
    rw [CoxeterSystem.IsReduced, wordProd_tCellWord_four_one, length_tPerm_four]
    rfl
  | 4, _, a + 2, _ => by
    have ha0 : a = 0 := by omega
    subst ha0
    refine ⟨?_, wordProd_tCellWord_four_two⟩
    rw [CoxeterSystem.IsReduced, wordProd_tCellWord_four_two, length_tPerm_four]
    rfl
  | r + 5, hr, a, ha => by
    dsimp only [tCellWord]
    split_ifs with ha_top
    · have hdesc : (TauCeti.permCoxeterSystem (r + 5)).IsLeftDescent (tPerm (r + 5) hr)
          ⟨r + 2, by omega⟩ := (isLeftDescent_tPerm_iff hr).mpr (.inr rfl)
      have hfin_eq : List.finRange (r + 4) = List.finRange ((r + 5) - 1) := rfl
      have hfin_prod : (TauCeti.permCoxeterSystem (r + 5)).wordProd (List.finRange (r + 4)) =
          finRotate (r + 5) := by
        rw [hfin_eq, TauCeti.permCoxeterSystem_wordProd_finRange]
      have hfin_red : (TauCeti.permCoxeterSystem (r + 5)).IsReduced (List.finRange (r + 4)) := by
        rw [CoxeterSystem.IsReduced, hfin_prod, TauCeti.permCoxeterSystem_length_eq_card_inversion]
        have hlen : (Finset.univ.filter fun p : Fin (r + 5) × Fin (r + 5) ↦
            p.1 < p.2 ∧ finRotate (r + 5) p.2 < finRotate (r + 5) p.1).card = r + 4 := by
          rw [← Finset.card_range (r + 4)]
          refine Finset.card_nbij (fun p : Fin (r + 5) × Fin (r + 5) ↦ p.1.1)
            (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun k hk ↦ ?_)
          · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
              Fin.lt_def, coe_finRotate, Fin.ext_iff, Fin.val_last] at hp
            simp only [Finset.coe_range, Set.mem_Iio]
            have hp2 := p.2.isLt
            split_ifs at hp <;> omega
          · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
              Fin.lt_def, coe_finRotate, Fin.ext_iff, Fin.val_last] at hp₁ hp₂
            have hp1_2 := p₁.2.isLt
            have hp2_2 := p₂.2.isLt
            have he2 : p₁.2.1 = p₂.2.1 := by split_ifs at hp₁ hp₂ <;> omega
            exact Prod.ext (Fin.ext h) (Fin.ext he2)
          · simp only [Finset.coe_range, Set.mem_Iio] at hk
            refine ⟨(⟨k, by omega⟩, ⟨r + 4, by omega⟩), ?_, rfl⟩
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
              coe_finRotate, Fin.ext_iff, Fin.val_last]
            split_ifs <;> omega
        rw [hlen, List.length_finRange]
      refine isReduced_cons_of_isLeftDescent _ hdesc hfin_red ?_
      rw [hfin_prod, TauCeti.permCoxeterSystem_simple]
      exact (transposition_mul_tPerm_eq_finRotate hr).symm
    · have ha' : a < (r + 4) - 1 := by omega
      obtain ⟨ih_red, ih_prod⟩ := tCellWord_wordProd_and_isReduced (r + 4) (by omega) ha'
      have hdesc : (TauCeti.permCoxeterSystem (r + 5)).IsLeftDescent (tPerm (r + 5) hr)
          ⟨0, by omega⟩ := (isLeftDescent_tPerm_iff hr).mpr (.inl rfl)
      refine isReduced_cons_of_isLeftDescent _ hdesc ((isReduced_map_succ_iff _).mpr ih_red) ?_
      rw [wordProd_map_succ, ih_prod, TauCeti.permCoxeterSystem_simple]
      exact decomposeFin'Symm_zero_tPerm (n := r + 3) (by omega)

/-- Left-multiplying `zPerm r hr` by the transposition `s_{r - 2}` yields `tPerm r hr`. -/
theorem transposition_mul_zPerm_eq_tPerm {r : ℕ} (hr : 4 ≤ r) :
    TauCeti.BraidGroup.transposition (n := r) ⟨r - 2, by omega⟩ * zPerm r hr = tPerm r hr :=
  rfl

/-- Every `tCellWord r a` (`a < r - 1`) is reduced. -/
theorem isReduced_tCellWord {r : ℕ} (hr : 4 ≤ r) {a : ℕ} (ha : a < r - 1) :
    (TauCeti.permCoxeterSystem r).IsReduced (tCellWord r a) :=
  (tCellWord_wordProd_and_isReduced r hr ha).1

/-- Every `tCellWord r a` (`a < r - 1`) evaluates to `tPerm r hr`. -/
theorem wordProd_tCellWord {r : ℕ} (hr : 4 ≤ r) {a : ℕ} (ha : a < r - 1) :
    (TauCeti.permCoxeterSystem r).wordProd (tCellWord r a) = tPerm r hr :=
  (tCellWord_wordProd_and_isReduced r hr ha).2

/-! ### 2. Concrete Reduced-Word Graph Witness for `w = 35124` -/

private theorem symm_examplePerm35124 (i : Fin 5) :
    ((examplePerm35124.symm i : Fin 5) : ℕ) = ![2, 3, 0, 4, 1] i := by
  have h : examplePerm35124 ⟨![2, 3, 0, 4, 1] i, by fin_cases i <;> decide⟩ = i := by
    fin_cases i <;> rfl
  conv_lhs => rw [← h]
  rw [Equiv.symm_apply_apply]

private theorem strand5_eq (a : Fin 4) :
    TauCeti.BraidGroup.strand (n := 5) a = ⟨a, by omega⟩ :=
  Fin.ext (by simp)

private theorem strandSucc5_eq (a : Fin 4) :
    TauCeti.BraidGroup.strandSucc (n := 5) a = ⟨a + 1, by omega⟩ :=
  Fin.ext (by simp)

private theorem isLeftDescent_examplePerm35124_iff {a : Fin 4} :
    (TauCeti.permCoxeterSystem 5).IsLeftDescent examplePerm35124 a ↔ a = 1 ∨ a = 3 := by
  rw [TauCeti.isLeftDescent_permCoxeterSystem_iff, Fin.lt_def]
  change ((examplePerm35124.symm (TauCeti.BraidGroup.strandSucc (n := 5) a) : Fin 5) : ℕ) <
      (examplePerm35124.symm (TauCeti.BraidGroup.strand (n := 5) a) : Fin 5) ↔ a = 1 ∨ a = 3
  rw [symm_examplePerm35124, symm_examplePerm35124, strand5_eq, strandSucc5_eq]
  fin_cases a <;> decide

private theorem symm_simple_one_mul_example (i : Fin 5) :
    ((((TauCeti.permCoxeterSystem 5).simple 1 * examplePerm35124).symm i : Fin 5) : ℕ) =
      ![2, 0, 3, 4, 1] i := by
  have h : ((TauCeti.permCoxeterSystem 5).simple 1 * examplePerm35124)
      ⟨![2, 0, 3, 4, 1] i, by fin_cases i <;> decide⟩ = i := by
    rw [TauCeti.permCoxeterSystem_simple]
    fin_cases i <;> ext <;>
      simp [Equiv.Perm.mul_apply, TauCeti.BraidGroup.val_transposition_apply]
  conv_lhs => rw [← h]
  rw [Equiv.symm_apply_apply]

private theorem symm_simple_three_mul_example (i : Fin 5) :
    ((((TauCeti.permCoxeterSystem 5).simple 3 * examplePerm35124).symm i : Fin 5) : ℕ) =
      ![2, 3, 0, 1, 4] i := by
  have h : ((TauCeti.permCoxeterSystem 5).simple 3 * examplePerm35124)
      ⟨![2, 3, 0, 1, 4] i, by fin_cases i <;> decide⟩ = i := by
    rw [TauCeti.permCoxeterSystem_simple]
    fin_cases i <;> ext <;>
      simp [Equiv.Perm.mul_apply, TauCeti.BraidGroup.val_transposition_apply]
  conv_lhs => rw [← h]
  rw [Equiv.symm_apply_apply]

/-- Exact characterization of the five reduced words of `examplePerm35124` (`w = 35124`),
corresponding in 1-indexed generators to `{42312, 24312, 42132, 24132, 21432}`. -/
theorem mem_reducedWords_example35124_iff {ω : List (Fin 4)} :
    ((TauCeti.permCoxeterSystem 5).IsReduced ω ∧
      (TauCeti.permCoxeterSystem 5).wordProd ω = examplePerm35124) ↔
      ω = [3, 1, 2, 0, 1] ∨ ω = [1, 3, 2, 0, 1] ∨ ω = [3, 1, 0, 2, 1] ∨
        ω = [1, 3, 0, 2, 1] ∨ ω = [1, 0, 3, 2, 1] := by
  constructor
  · rintro ⟨hred, hprod⟩
    have hlen : ω.length = 5 := by rw [← hred.eq, hprod, length_examplePerm35124]
    rcases ω with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨_, _⟩⟩⟩⟩⟩⟩
    all_goals try (exfalso; simp only [List.length_nil, List.length_cons] at hlen; omega)
    obtain ⟨hdesc, hred1, hprod1⟩ := isLeftDescent_of_isReduced_cons _ hred hprod
    rw [isLeftDescent_examplePerm35124_iff] at hdesc
    have hval := congrArg (fun σ : Equiv.Perm (Fin 5) ↦
      ((σ 0 : ℕ), (σ 1 : ℕ), (σ 2 : ℕ), (σ 3 : ℕ), (σ 4 : ℕ))) hprod
    simp only [TauCeti.permCoxeterSystem_wordProd, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, Equiv.Perm.coe_mul, Function.comp_apply] at hval
    rcases hdesc with rfl | rfl
    · have h1 : (TauCeti.permCoxeterSystem 5).IsLeftDescent
          ((TauCeti.permCoxeterSystem 5).simple 1 * examplePerm35124) b :=
        (isLeftDescent_of_isReduced_cons _ hred1 hprod1).1
      rw [TauCeti.isLeftDescent_permCoxeterSystem_iff, Fin.lt_def] at h1
      change ((((TauCeti.permCoxeterSystem 5).simple 1 * examplePerm35124).symm
          (TauCeti.BraidGroup.strandSucc (n := 5) b) : Fin 5) : ℕ) <
        (((TauCeti.permCoxeterSystem 5).simple 1 * examplePerm35124).symm
          (TauCeti.BraidGroup.strand (n := 5) b) : Fin 5) at h1
      rw [symm_simple_one_mul_example, symm_simple_one_mul_example, strand5_eq, strandSucc5_eq]
        at h1
      have hb : b = 0 ∨ b = 3 := by fin_cases b <;> revert h1 <;> decide
      rcases hb with rfl | rfl
      · fin_cases c <;> fin_cases d <;> fin_cases e <;>
          simp only [TauCeti.BraidGroup.val_transposition_apply] at hval
        all_goals
          first
          | exact .inr (.inr (.inr (.inr rfl)))
          | (exfalso; simp only [examplePerm35124_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val] at hval;
              revert hval; decide)
      · fin_cases c <;> fin_cases d <;> fin_cases e <;>
          simp only [TauCeti.BraidGroup.val_transposition_apply] at hval
        all_goals
          first
          | exact .inr (.inl rfl)
          | exact .inr (.inr (.inr (.inl rfl)))
          | (exfalso; simp only [examplePerm35124_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val] at hval;
              revert hval; decide)
    · have h1 : (TauCeti.permCoxeterSystem 5).IsLeftDescent
          ((TauCeti.permCoxeterSystem 5).simple 3 * examplePerm35124) b :=
        (isLeftDescent_of_isReduced_cons _ hred1 hprod1).1
      rw [TauCeti.isLeftDescent_permCoxeterSystem_iff, Fin.lt_def] at h1
      change ((((TauCeti.permCoxeterSystem 5).simple 3 * examplePerm35124).symm
          (TauCeti.BraidGroup.strandSucc (n := 5) b) : Fin 5) : ℕ) <
        (((TauCeti.permCoxeterSystem 5).simple 3 * examplePerm35124).symm
          (TauCeti.BraidGroup.strand (n := 5) b) : Fin 5) at h1
      rw [symm_simple_three_mul_example, symm_simple_three_mul_example, strand5_eq, strandSucc5_eq]
        at h1
      have hb : b = 1 := by fin_cases b <;> revert h1 <;> decide
      subst hb
      fin_cases c <;> fin_cases d <;> fin_cases e <;>
        simp only [TauCeti.BraidGroup.val_transposition_apply] at hval
      all_goals
        first
        | exact .inl rfl
        | exact .inr (.inr (.inl rfl))
        | (exfalso; simp only [examplePerm35124_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val] at hval;
            revert hval; decide)
  · have hcheck : ∀ ω : List (Fin 4),
        (TauCeti.permCoxeterSystem 5).wordProd ω = examplePerm35124 → ω.length = 5 →
        (TauCeti.permCoxeterSystem 5).IsReduced ω ∧
          (TauCeti.permCoxeterSystem 5).wordProd ω = examplePerm35124 :=
      fun ω hp hl ↦ ⟨by rw [CoxeterSystem.IsReduced, hp, length_examplePerm35124, hl], hp⟩
    rintro (rfl | rfl | rfl | rfl | rfl) <;>
      refine hcheck _ (by ext x; rw [TauCeti.permCoxeterSystem_wordProd]; fin_cases x <;>
        simp [TauCeti.BraidGroup.val_transposition_apply]) rfl

/-- Concrete `w = 35124` witness (`examplePerm35124`): there are `5` reduced words in
`(TauCeti.permCoxeterSystem 5).ReducedWord examplePerm35124`. -/
theorem card_reducedWords_example35124 :
    Nat.card ((TauCeti.permCoxeterSystem 5).ReducedWord examplePerm35124) = 5 := by
  have hfin : (TauCeti.permCoxeterSystem 5).ReducedWord examplePerm35124 ≃
      ({[3, 1, 2, 0, 1], [1, 3, 2, 0, 1], [3, 1, 0, 2, 1], [1, 3, 0, 2, 1],
        [1, 0, 3, 2, 1]} : Finset (List (Fin 4))) :=
    { toFun := fun ⟨ω, h⟩ ↦ ⟨ω, by simpa using mem_reducedWords_example35124_iff.mp h⟩
      invFun := fun ⟨ω, h⟩ ↦ ⟨ω, mem_reducedWords_example35124_iff.mpr (by simpa using h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr hfin, Nat.card_eq_fintype_card, Fintype.card_coe]
  decide

/-- The five unordered edges of $\mathcal{G}_{35124}$ (a $4$-cycle plus one pendant edge). -/
def example35124Edges : Finset (Sym2 (List (Fin 4))) :=
  {s([1, 0, 3, 2, 1], [1, 3, 0, 2, 1]),
   s([1, 3, 0, 2, 1], [1, 3, 2, 0, 1]),
   s([1, 3, 2, 0, 1], [3, 1, 2, 0, 1]),
   s([3, 1, 2, 0, 1], [3, 1, 0, 2, 1]),
   s([3, 1, 0, 2, 1], [1, 3, 0, 2, 1])}

private theorem count_diff_zipWith_append_same {α : Type*} [BEq α] [LawfulBEq α] :
    ∀ (pre u v : List α), (List.zipWith (· != ·) u v).length = u.length → u.length = v.length →
      (List.zipWith (· != ·) (pre ++ u) (pre ++ v)).count true =
        (List.zipWith (· != ·) u v).count true
  | [], _, _, _, _ => rfl
  | a :: pre, u, v, h1, h2 => by
    simp [List.zipWith_cons_cons, count_diff_zipWith_append_same pre u v h1 h2]

private theorem count_diff_of_isBraidMoveOfLen_A4 {m : ℕ} {u v : List (Fin 4)}
    (hm : CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A 4) m u v)
    (hcnt : ∀ x : Fin 4, u.count x = v.count x) :
    (List.zipWith (· != ·) u v).count true = 2 := by
  have hge := hm.two_le
  obtain ⟨pre, suf, i, j, hij, hM, -, rfl, rfl⟩ := CoxeterSystem.isBraidMoveOfLen_iff.mp hm
  have hM23 : m = 2 ∨ m = 3 := by
    have ⟨_, hle⟩ := (CoxeterMatrix.isSimplyLaced_iff _).mp (CoxeterMatrix.isSimplyLaced_A 4) i j
    omega
  rcases hM23 with rfl | rfl
  · have hl1 : CoxeterSystem.leftBraidWord (CoxeterMatrix.A 4) i j = [i, j] := by
      simp [CoxeterSystem.leftBraidWord_def, hM, CoxeterSystem.leftAlternatingWord_succ,
        CoxeterSystem.leftAlternatingWord_zero]
    have hM' : CoxeterMatrix.A 4 j i = 2 := by rw [CoxeterMatrix.symmetric]; exact hM
    have hl2 : CoxeterSystem.leftBraidWord (CoxeterMatrix.A 4) j i = [j, i] := by
      simp [CoxeterSystem.leftBraidWord_def, hM', CoxeterSystem.leftAlternatingWord_succ,
        CoxeterSystem.leftAlternatingWord_zero]
    rw [hl1, hl2]
    have hsuf : ∀ s : List (Fin 4),
        (List.zipWith (· != ·) ([i, j] ++ s) ([j, i] ++ s)).count true = 2 := by
      intro s
      have hbne : (i != j) = true := bne_iff_ne.mpr hij
      have hbne' : (j != i) = true := bne_iff_ne.mpr hij.symm
      simp [hbne, hbne', List.count_replicate]
    rw [List.append_assoc, List.append_assoc,
      count_diff_zipWith_append_same pre ([i, j] ++ suf) ([j, i] ++ suf) (by simp) (by simp),
      hsuf]
  · exfalso
    have hl1 : CoxeterSystem.leftBraidWord (CoxeterMatrix.A 4) i j = [i, j, i] := by
      simp [CoxeterSystem.leftBraidWord_def, hM, CoxeterSystem.leftAlternatingWord_succ,
        CoxeterSystem.leftAlternatingWord_zero]
    have hM' : CoxeterMatrix.A 4 j i = 3 := by rw [CoxeterMatrix.symmetric]; exact hM
    have hl2 : CoxeterSystem.leftBraidWord (CoxeterMatrix.A 4) j i = [j, i, j] := by
      simp [CoxeterSystem.leftBraidWord_def, hM', CoxeterSystem.leftAlternatingWord_succ,
        CoxeterSystem.leftAlternatingWord_zero]
    have hci := hcnt i
    rw [hl1, hl2, List.count_append, List.count_append, List.count_append, List.count_append] at hci
    have h1 : ([i, j, i] : List (Fin 4)).count i = 2 := by simp [hij.symm]
    have h2 : ([j, i, j] : List (Fin 4)).count i = 1 := by simp [hij.symm]
    omega

private theorem mk_commMove_A4 (pre suf : List (Fin 4)) (i j : Fin 4)
    (hij : (i : ℕ) + 2 ≤ (j : ℕ) ∨ (j : ℕ) + 2 ≤ (i : ℕ)) :
    ∃ m, CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A 4) m
      (pre ++ [i, j] ++ suf) (pre ++ [j, i] ++ suf) := by
  have hM : CoxeterMatrix.A 4 i j = 2 := TauCeti.coxeterMatrixA_eq_two hij
  have hM' : CoxeterMatrix.A 4 j i = 2 := by rw [CoxeterMatrix.symmetric]; exact hM
  have hne : i ≠ j := fun h ↦ by subst h; omega
  refine ⟨2, CoxeterSystem.isBraidMoveOfLen_iff.mpr ⟨pre, suf, i, j, hne, hM, by decide, ?_, ?_⟩⟩
  · simp [CoxeterSystem.leftBraidWord_def, hM, CoxeterSystem.leftAlternatingWord_succ,
      CoxeterSystem.leftAlternatingWord_zero]
  · simp [CoxeterSystem.leftBraidWord_def, hM', CoxeterSystem.leftAlternatingWord_succ,
      CoxeterSystem.leftAlternatingWord_zero]

/-- Exact edge characterization of
`(TauCeti.permCoxeterSystem 5).reducedWordGraph examplePerm35124`: two reduced words of `w = 35124`
are adjacent iff their unordered pair belongs to `example35124Edges` (forming a $4$-cycle with one
pendant edge). -/
theorem reducedWordGraph_example35124_adj_iff
    (u v : (TauCeti.permCoxeterSystem 5).ReducedWord examplePerm35124) :
    ((TauCeti.permCoxeterSystem 5).reducedWordGraph examplePerm35124).Adj u v ↔
      s(u.1, v.1) ∈ example35124Edges := by
  rw [CoxeterSystem.reducedWordGraph_adj_iff]
  have hu := mem_reducedWords_example35124_iff.mp u.2
  have hv := mem_reducedWords_example35124_iff.mp v.2
  constructor
  · rintro ⟨m, hm⟩
    have hne := hm.ne
    have hcnt : ∀ x : Fin 4, u.1.count x = v.1.count x := by
      intro x
      rcases hu with h1 | h1 | h1 | h1 | h1 <;>
        rcases hv with h2 | h2 | h2 | h2 | h2 <;>
        rw [h1, h2] <;> fin_cases x <;> decide
    have hdiff := count_diff_of_isBraidMoveOfLen_A4 hm hcnt
    rcases hu with h1 | h1 | h1 | h1 | h1 <;>
      rcases hv with h2 | h2 | h2 | h2 | h2 <;>
      rw [h1, h2] at hne hdiff ⊢ <;>
      first
      | (exfalso; exact hne rfl)
      | (exfalso; revert hdiff; decide)
      | decide
  · intro hmem
    rcases hu with h1 | h1 | h1 | h1 | h1 <;>
      rcases hv with h2 | h2 | h2 | h2 | h2 <;>
      rw [h1, h2] at hmem ⊢
    all_goals try (exfalso; revert hmem; decide)
    · exact mk_commMove_A4 [] [2, 0, 1] 3 1 (by decide)
    · exact mk_commMove_A4 [3, 1] [1] 2 0 (by decide)
    · exact mk_commMove_A4 [] [2, 0, 1] 1 3 (by decide)
    · exact mk_commMove_A4 [1, 3] [1] 2 0 (by decide)
    · exact mk_commMove_A4 [3, 1] [1] 0 2 (by decide)
    · exact mk_commMove_A4 [] [0, 2, 1] 3 1 (by decide)
    · exact mk_commMove_A4 [1, 3] [1] 0 2 (by decide)
    · exact mk_commMove_A4 [] [0, 2, 1] 1 3 (by decide)
    · exact mk_commMove_A4 [1] [2, 1] 3 0 (by decide)
    · exact mk_commMove_A4 [1] [2, 1] 0 3 (by decide)

/-- The reduced-word graph `(TauCeti.permCoxeterSystem 5).reducedWordGraph examplePerm35124` has
`5` edges. -/
theorem ncard_edgeSet_reducedWordGraph_example35124 :
    ((TauCeti.permCoxeterSystem 5).reducedWordGraph examplePerm35124).edgeSet.ncard = 5 := by
  let f : Sym2 ((TauCeti.permCoxeterSystem 5).ReducedWord examplePerm35124) → Sym2 (List (Fin 4)) :=
    Sym2.map Subtype.val
  have hf_inj : Function.Injective f := Sym2.map.injective Subtype.val_injective
  have himg : f '' ((TauCeti.permCoxeterSystem 5).reducedWordGraph examplePerm35124).edgeSet =
      (example35124Edges : Set (Sym2 (List (Fin 4)))) := by
    ext x
    simp only [Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨y, hy, rfl⟩
      induction y using Sym2.ind with
      | _ u v => exact (reducedWordGraph_example35124_adj_iff u v).mp hy
    · intro hx
      have hwords : ∀ e ∈ example35124Edges, ∃ u v : List (Fin 4),
          e = s(u, v) ∧
            ((TauCeti.permCoxeterSystem 5).IsReduced u ∧
              (TauCeti.permCoxeterSystem 5).wordProd u = examplePerm35124) ∧
            ((TauCeti.permCoxeterSystem 5).IsReduced v ∧
              (TauCeti.permCoxeterSystem 5).wordProd v = examplePerm35124) := by
        intro e he
        simp only [example35124Edges, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl | rfl
        · exact ⟨[1, 0, 3, 2, 1], [1, 3, 0, 2, 1], rfl,
            mem_reducedWords_example35124_iff.mpr (by simp),
            mem_reducedWords_example35124_iff.mpr (by simp)⟩
        · exact ⟨[1, 3, 0, 2, 1], [1, 3, 2, 0, 1], rfl,
            mem_reducedWords_example35124_iff.mpr (by simp),
            mem_reducedWords_example35124_iff.mpr (by simp)⟩
        · exact ⟨[1, 3, 2, 0, 1], [3, 1, 2, 0, 1], rfl,
            mem_reducedWords_example35124_iff.mpr (by simp),
            mem_reducedWords_example35124_iff.mpr (by simp)⟩
        · exact ⟨[3, 1, 2, 0, 1], [3, 1, 0, 2, 1], rfl,
            mem_reducedWords_example35124_iff.mpr (by simp),
            mem_reducedWords_example35124_iff.mpr (by simp)⟩
        · exact ⟨[3, 1, 0, 2, 1], [1, 3, 0, 2, 1], rfl,
            mem_reducedWords_example35124_iff.mpr (by simp),
            mem_reducedWords_example35124_iff.mpr (by simp)⟩
      obtain ⟨u, v, rfl, hu, hv⟩ := hwords x hx
      refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩),
        (reducedWordGraph_example35124_adj_iff ⟨u, hu⟩ ⟨v, hv⟩).mpr hx, rfl⟩
  rw [← Set.ncard_image_of_injective _ hf_inj, himg, Set.ncard_coe_finset]
  decide

end Papers.arxiv_2310_17613
