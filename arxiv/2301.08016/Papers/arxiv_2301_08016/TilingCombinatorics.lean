module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaurav Bhatnagar, Archna Kumari, Michael J.
   Schlosser, "A weighted extension of Fibonacci numbers", arXiv:2301.08016 (v1),
   https://arxiv.org/abs/2301.08016. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BoardTiling.Basic
public import PaperLib.Combinatorics.BoardTiling.Counting
public import PaperLib.Combinatorics.BoardTiling.DominoStrip
public import Papers.arxiv_2301_08016.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Combinatorial Tiling Theory and Definition Equivalence

Formalization of weighted sequence helpers and Sections 3.1--3.2 of
Bhatnagar--Kumari--Schlosser, *A weighted extension of Fibonacci numbers* (`arXiv:2301.08016v1`),
proved under standard Lean axioms on `Finpartition.boardTilings`, `Finpartition.boardWords`, and
`Finpartition.dominoTilings`.

## Main declarations

- `Papers.arxiv_2301_08016.map_weightedFib`,
  `Papers.arxiv_2301_08016.weightedFib_const_one`,
  `Papers.arxiv_2301_08016.weightedFib_pos`,
  `Papers.arxiv_2301_08016.shiftedWeightedFib_shift`,
  `Papers.arxiv_2301_08016.map_shiftedWeightedFib`,
  `Papers.arxiv_2301_08016.tilingWeight_eq_prod_dominoes`,
  `Papers.arxiv_2301_08016.mem_shiftedBoardTilings_iff_no_domino`: weighted sequence
  homomorphism, positivity, shift, and tiling-weight lemmas.
- `Papers.arxiv_2301_08016.wordWeight`,
  `Papers.arxiv_2301_08016.tilingWeight_boardTilingOfWord`,
  `Papers.arxiv_2301_08016.tilingWeight_boardTilingOfWord_append`,
  `Papers.arxiv_2301_08016.combWeightedFib_succ_eq_sum_boardWords`: word-level weight bridge
  on `Finpartition.boardWords ({1, 2} : Set ℕ) n` and concatenation multiplicativity.
- `Papers.arxiv_2301_08016.combWeightedFib_add_two`,
  `Papers.arxiv_2301_08016.combWeightedFib_eq_weightedFib`,
  `Papers.arxiv_2301_08016.combShiftedWeightedFib_eq_sum_boardWords`,
  `Papers.arxiv_2301_08016.combShiftedWeightedFib_eq_shiftedWeightedFib`,
  `Papers.arxiv_2301_08016.combWeightedFib_const_one_nat`,
  `Papers.arxiv_2301_08016.combWeightedFib_const_one_eq_dominoTilings`: equivalence of the
  recurrence and combinatorial definitions and constant-weight specializations.
- `Papers.arxiv_2301_08016.example1_mem_boardTilings`,
  `Papers.arxiv_2301_08016.example1_tilingWeight`,
  `Papers.arxiv_2301_08016.example2_mem_shiftedBoardTilings`,
  `Papers.arxiv_2301_08016.example2_tilingWeight`,
  `Papers.arxiv_2301_08016.example2_combShiftedWeightedFib`: explicit Section 3 examples.

## Source correspondence

- Source file: `main.tex` (`arXiv:2301.08016v1`), Section 3
  (`\label{sec:def2}`, lines 319--419):
  - Concatenation remark: `tilingWeight_boardTilingOfWord_append`.
  - `\label{def2}` equivalence with `\label{def1}` and `\label{def-m-fib}`:
    `combWeightedFib_eq_weightedFib`, `combShiftedWeightedFib_eq_shiftedWeightedFib`,
    `mem_shiftedBoardTilings_iff_no_domino`.
  - Section 3 Examples 1--2: `example1_mem_boardTilings`, `example1_tilingWeight`,
    `example2_mem_shiftedBoardTilings`, `example2_tilingWeight`,
    `example2_combShiftedWeightedFib`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_08016

open Finset

/-! ### Weighted Sequence and Tiling Weight Helpers -/

section SequenceAndTilingHelpers

/-- Semiring homomorphisms commute with `weightedFib`. -/
theorem map_weightedFib {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (w : ℕ → R)
    (n : ℕ) : φ (weightedFib w n) = weightedFib (fun k ↦ φ (w k)) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 => simp [weightedFib_add_two, ih0, ih1]

/-- Specialization of `weightedFib` to constant weights $w_k = 1$ recovers `Nat.fib`. -/
theorem weightedFib_one_eq_fib (n : ℕ) : weightedFib (fun _ : ℕ ↦ (1 : ℕ)) n = Nat.fib n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [weightedFib_add_two, one_mul, ih0, ih1, Nat.fib_add_two, add_comm]

/-- Specialization of `weightedFib` to constant weights $w_k = 1$ in any semiring `R` recovers
`(Nat.fib n : R)`. -/
theorem weightedFib_const_one {R : Type*} [Semiring R] (n : ℕ) :
    weightedFib (fun _ : ℕ ↦ (1 : R)) n = (Nat.fib n : R) := by
  simpa using (map_weightedFib (Nat.castRingHom R) (fun _ : ℕ ↦ (1 : ℕ)) n).symm.trans
    (congrArg Nat.cast (weightedFib_one_eq_fib n))

/-- Positivity of `weightedFib w n` for $n \ge 1$ under non-negative weights in an ordered
semiring. -/
theorem weightedFib_pos {R : Type*} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
    {w : ℕ → R} (hw : ∀ k, 0 ≤ w k) {n : ℕ} (hn : 1 ≤ n) : 0 < weightedFib w n := by
  induction n using Nat.twoStepInduction with
  | zero => omega
  | one => simp
  | more k ih0 ih1 =>
    rw [weightedFib_add_two]
    have h1 : 0 < weightedFib w (k + 1) := ih1 (Nat.succ_pos k)
    have h2 : 0 ≤ w k * weightedFib w k := by
      cases k with
      | zero => simp
      | succ m => exact mul_nonneg (hw _) (ih0 (Nat.succ_pos m)).le
    exact add_pos_of_pos_of_nonneg h1 h2

/-- Composing shifts adds the shift offsets:
`shiftedWeightedFib (fun k ↦ w (k + m)) r n = shiftedWeightedFib w (m + r) n`. -/
theorem shiftedWeightedFib_shift {R : Type*} [Semiring R] (w : ℕ → R) (m r n : ℕ) :
    shiftedWeightedFib (fun k ↦ w (k + m)) r n = shiftedWeightedFib w (m + r) n := by
  simp only [shiftedWeightedFib_eq_weightedFib_shift]
  congr 1; funext k; exact congrArg w (by omega)

/-- Semiring homomorphisms commute with `shiftedWeightedFib`. -/
theorem map_shiftedWeightedFib {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (w : ℕ → R)
    (m n : ℕ) : φ (shiftedWeightedFib w m n) = shiftedWeightedFib (fun k ↦ φ (w k)) m n := by
  rw [shiftedWeightedFib_eq_weightedFib_shift, map_weightedFib]
  exact (shiftedWeightedFib_eq_weightedFib_shift (fun k ↦ φ (w k)) m n).symm

/-- Specialization of `shiftedWeightedFib` to constant weights $w_k = 1$ recovers `Nat.fib`. -/
theorem shiftedWeightedFib_const_one {R : Type*} [Semiring R] (m n : ℕ) :
    shiftedWeightedFib (fun _ : ℕ ↦ (1 : R)) m n = (Nat.fib n : R) := by
  rw [shiftedWeightedFib_eq_weightedFib_shift, weightedFib_const_one]

/-- Positivity of `shiftedWeightedFib w m n` for $n \ge 1$ under non-negative weights. -/
theorem shiftedWeightedFib_pos {R : Type*} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
    {w : ℕ → R} (hw : ∀ k, 0 ≤ w k) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    0 < shiftedWeightedFib w m n := by
  rw [shiftedWeightedFib_eq_weightedFib_shift]
  exact weightedFib_pos (fun k ↦ hw (k + m)) hn

/-- Ring homomorphisms commute with `tileWeight`. -/
theorem map_tileWeight {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (w : ℕ → R) (I : Finset ℕ) :
    φ (tileWeight w I) = tileWeight (fun k ↦ φ (w k)) I := by
  simp only [tileWeight_def]
  split_ifs <;> simp

/-- Expression of `tilingWeight w T` as a product strictly over domino tiles (`#I = 2`). -/
theorem tilingWeight_eq_prod_dominoes {R : Type*} [CommSemiring R] (w : ℕ → R) {n : ℕ}
    (T : Finpartition (Finset.Icc 1 n)) :
    tilingWeight w T = ∏ I ∈ T.parts with #I = 2, tileWeight w I := by
  rw [tilingWeight_def, ← Finset.prod_filter_mul_prod_filter_not T.parts (fun I ↦ #I = 2)]
  have hones : ∏ I ∈ T.parts with ¬ #I = 2, tileWeight w I = 1 :=
    Finset.prod_eq_one fun I hI ↦ by
      simp only [Finset.mem_filter] at hI
      simp [tileWeight_def, hI.2]
  rw [hones, mul_one]

/-- The discrete singleton partition `⊥` (all-squares tiling) has weight `1`. -/
@[simp]
theorem tilingWeight_bot {R : Type*} [CommSemiring R] (w : ℕ → R) (n : ℕ) :
    tilingWeight w (⊥ : Finpartition (Finset.Icc 1 n)) = 1 := by
  rw [tilingWeight_def]
  refine Finset.prod_eq_one fun I hI ↦ ?_
  rcases Finpartition.mem_bot_iff.mp hI with ⟨x, _, rfl⟩
  exact tileWeight_singleton w x

/-- Ring homomorphisms commute with `tilingWeight`. -/
theorem map_tilingWeight {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (w : ℕ → R) {n : ℕ} (T : Finpartition (Finset.Icc 1 n)) :
    φ (tilingWeight w T) = tilingWeight (fun k ↦ φ (w k)) T := by
  simp only [tilingWeight_def, map_prod, map_tileWeight]

/-- For constant weight `1`, every tiling has weight `1`. -/
@[simp]
theorem tilingWeight_const_one {R : Type*} [CommSemiring R] {n : ℕ}
    (T : Finpartition (Finset.Icc 1 n)) :
    tilingWeight (fun _ : ℕ ↦ (1 : R)) T = 1 := by
  rw [tilingWeight_def]
  refine Finset.prod_eq_one fun I _ ↦ ?_
  simp only [tileWeight_def]
  split_ifs <;> rfl

/-- Base value $f_1 = 1$ in `combWeightedFib`. -/
@[simp]
theorem combWeightedFib_one {R : Type*} [CommSemiring R] (w : ℕ → R) :
    combWeightedFib w 1 = 1 := by
  rw [combWeightedFib_succ]
  have huniv : Finpartition.boardTilings ({1, 2} : Set ℕ) 0 = {⊥} := by
    ext T
    simp only [Finpartition.mem_boardTilings, Finset.mem_singleton]
    refine ⟨fun _ ↦ Finpartition.ext (by
      rw [T.parts_eq_empty_iff.mpr (by simp),
        (⊥ : Finpartition (Finset.Icc 1 0)).parts_eq_empty_iff.mpr (by simp)]),
      fun h ↦ h ▸ Finpartition.isBoardTiling_zero _ _⟩
  rw [huniv, Finset.sum_singleton, tilingWeight_bot]

/-- A `{1, 2}`-board tiling `T` of `[m + n]` belongs to `shiftedBoardTilings m n` iff no
domino of `T` covers any position in `Finset.Icc 1 m`. -/
theorem mem_shiftedBoardTilings_iff_no_domino {m n : ℕ}
    {T : Finpartition (Finset.Icc 1 (m + n))}
    (hT : T ∈ Finpartition.boardTilings ({1, 2} : Set ℕ) (m + n)) :
    T ∈ shiftedBoardTilings m n ↔ ∀ I ∈ T.parts, #I = 2 → ∀ j ∈ Finset.Icc 1 m, j ∉ I := by
  have hbt : T.IsBoardTiling ({1, 2} : Set ℕ) := Finpartition.mem_boardTilings.mp hT
  rw [mem_shiftedBoardTilings, and_iff_right hbt]
  refine ⟨fun hsing I hI hcard j hj hjI ↦ ?_, fun hnodom j hj ↦ ?_⟩
  · have hEq : ({j} : Finset ℕ) = I :=
      T.eq_of_mem_parts (hsing j hj) hI (Finset.mem_singleton_self j) hjI
    have hc := congrArg Finset.card hEq
    rw [Finset.card_singleton, hcard] at hc
    omega
  · have hjmn : j ∈ Finset.Icc 1 (m + n) := by
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm⟩
      exact Finset.mem_Icc.mpr ⟨hj1, by omega⟩
    have hpart : T.part j ∈ T.parts := T.part_mem.mpr hjmn
    have hjpart : j ∈ T.part j := T.mem_part_self.mpr hjmn
    have hcard := (Finpartition.isBoardTiling_iff.mp hbt _ hpart).2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcard
    rcases hcard with h1 | h2
    · rcases Finset.card_eq_one.mp h1 with ⟨a, ha⟩
      have haj : a = j := (Finset.mem_singleton.mp (ha ▸ hjpart)).symm
      exact haj ▸ ha ▸ hpart
    · exact (hnodom _ hpart h2 j hj hjpart).elim

end SequenceAndTilingHelpers

/-! ### Word-Weight Bridge on `Finpartition.boardWords` -/

section WordWeightBridge

/-- Weight of a tile-length word `u : List ℕ` starting at board offset `offset`: each entry `l`
advances the offset by `l`, and each domino (`l = 2`) at `offset` contributes factor
`w (offset + 1)`. -/
def wordWeight {R : Type*} [CommSemiring R] (w : ℕ → R) (offset : ℕ) : List ℕ → R
  | [] => 1
  | l :: t => (if l = 2 then w (offset + 1) else 1) * wordWeight w (offset + l) t

/-- Definitional unfolding of `wordWeight`. -/
theorem wordWeight_def {R : Type*} [CommSemiring R] (w : ℕ → R) (offset : ℕ) (u : List ℕ) :
    wordWeight w offset u = match u with
      | [] => 1
      | l :: t => (if l = 2 then w (offset + 1) else 1) * wordWeight w (offset + l) t := by
  cases u <;> rfl

/-- Empty word has weight `1`. -/
@[simp, grind =]
theorem wordWeight_nil {R : Type*} [CommSemiring R] (w : ℕ → R) (offset : ℕ) :
    wordWeight w offset [] = 1 := rfl

/-- Cons step for `wordWeight`. -/
@[simp, grind =]
theorem wordWeight_cons {R : Type*} [CommSemiring R] (w : ℕ → R) (offset l : ℕ) (t : List ℕ) :
    wordWeight w offset (l :: t) =
      (if l = 2 then w (offset + 1) else 1) * wordWeight w (offset + l) t := rfl

/-- Prepending a square tile `1` advances the offset by `1` without changing the weight. -/
theorem wordWeight_cons_one {R : Type*} [CommSemiring R] (w : ℕ → R) (offset : ℕ) (t : List ℕ) :
    wordWeight w offset (1 :: t) = wordWeight w (offset + 1) t := by
  simp

/-- Prepending a domino tile `2` multiplies by `w (offset + 1)` and advances the offset by `2`. -/
theorem wordWeight_cons_two {R : Type*} [CommSemiring R] (w : ℕ → R) (offset : ℕ) (t : List ℕ) :
    wordWeight w offset (2 :: t) = w (offset + 1) * wordWeight w (offset + 2) t := by
  simp

/-- Under constant weight `1`, every word has weight `1`. -/
@[simp]
theorem wordWeight_const_one {R : Type*} [CommSemiring R] (offset : ℕ) (u : List ℕ) :
    wordWeight (fun _ : ℕ ↦ (1 : R)) offset u = 1 := by
  induction u generalizing offset with
  | nil => simp
  | cons l t ih => simp [ih]

/-- A word consisting solely of `1`s has weight `1`. -/
@[simp]
theorem wordWeight_replicate_one {R : Type*} [CommSemiring R] (w : ℕ → R) (offset m : ℕ) :
    wordWeight w offset (List.replicate m 1) = 1 := by
  induction m generalizing offset with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, ih]

/-- Multiplicativity of `wordWeight` under list concatenation. -/
theorem wordWeight_append {R : Type*} [CommSemiring R] (w : ℕ → R) (offset : ℕ) (u v : List ℕ) :
    wordWeight w offset (u ++ v) =
      wordWeight w offset u * wordWeight w (offset + u.sum) v := by
  induction u generalizing offset with
  | nil => simp
  | cons l t ih =>
    simp only [List.cons_append, wordWeight_cons, List.sum_cons, ih, mul_assoc]
    rw [show offset + (l + t.sum) = offset + l + t.sum by omega]

/-- Ring homomorphisms commute with `wordWeight`. -/
theorem map_wordWeight {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (w : ℕ → R) (offset : ℕ) (u : List ℕ) :
    φ (wordWeight w offset u) = wordWeight (fun k ↦ φ (w k)) offset u := by
  induction u generalizing offset with
  | nil => simp
  | cons l t ih =>
    simp only [wordWeight_cons, map_mul, ih]
    split_ifs <;> simp

/-- Adding `m` to the offset equals shifting the weight sequence by `m`. -/
theorem wordWeight_shift {R : Type*} [CommSemiring R] (w : ℕ → R) (offset m : ℕ) (u : List ℕ) :
    wordWeight w (offset + m) u = wordWeight (fun k ↦ w (k + m)) offset u := by
  induction u generalizing offset with
  | nil => simp
  | cons l t ih =>
    simp only [wordWeight_cons,
      show offset + m + 1 = offset + 1 + m by omega,
      show offset + m + l = offset + l + m by omega, ih]

/-- Specialization of `wordWeight_shift` at `offset = 0`. -/
theorem wordWeight_shift_zero {R : Type*} [CommSemiring R] (w : ℕ → R) (m : ℕ) (u : List ℕ) :
    wordWeight w m u = wordWeight (fun k ↦ w (k + m)) 0 u := by
  simpa using wordWeight_shift w 0 m u

private lemma wordWeight_eq_prod_fin {R : Type*} [CommSemiring R] (w : ℕ → R) (offset : ℕ)
    (u : List ℕ) :
    wordWeight w offset u =
      ∏ i : Fin u.length, if u[i] = 2 then w (offset + (u.take i).sum + 1) else 1 := by
  induction u generalizing offset with
  | nil => simp
  | cons l t ih =>
    have h0 : (l :: t)[(0 : Fin (t.length + 1))] = l := rfl
    have hs (i : Fin t.length) : (l :: t)[i.succ] = t[i] := rfl
    have ht0 : ((l :: t).take ((0 : Fin (t.length + 1)) : ℕ)).sum = 0 := rfl
    have hts (i : Fin t.length) : ((l :: t).take (i.succ : ℕ)).sum = l + (t.take i).sum := rfl
    change wordWeight w offset (l :: t) = ∏ i : Fin (t.length + 1),
      if (l :: t)[i] = 2 then w (offset + ((l :: t).take i).sum + 1) else 1
    rw [Fin.prod_univ_succ, wordWeight_cons]
    simp only [h0, hs, ht0, hts, add_zero]
    congr 1
    rw [ih (offset + l)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [show offset + (l + (t.take i).sum) + 1 = offset + l + (t.take i).sum + 1 by omega]

private def compositionOfUnivWord {n : ℕ} {u : List ℕ}
    (hu : u ∈ Finpartition.boardWords Set.univ n) : Composition n :=
  ⟨u, fun hl ↦ Nat.pos_of_ne_zero (by
    have h1 := ((Finpartition.mem_boardWords.mp hu).2 _ hl).1
    omega), (Finpartition.mem_boardWords.mp hu).1⟩

private lemma boardTilingOfWord_eq_compositionOfUnivWord {n : ℕ} {u : List ℕ}
    (hu : u ∈ Finpartition.boardWords Set.univ n) :
    Finpartition.boardTilingOfWord n u =
      Finpartition.boardTilingOfComposition (compositionOfUnivWord hu) :=
  Finpartition.boardTilingOfWord_blocks (compositionOfUnivWord hu)

private lemma boardWord_interval_inj {n : ℕ} {u : List ℕ}
    (hu : u ∈ Finpartition.boardWords Set.univ n) :
    Function.Injective fun i : Fin u.length ↦
      Finset.Icc ((u.take i).sum + 1) ((u.take i).sum + u[i]) := by
  let c := compositionOfUnivWord hu
  intro i j hEq
  dsimp only at hEq
  have h1 : ∀ k : Fin u.length, 1 ≤ u[k] := fun k ↦
    ((Finpartition.mem_boardWords.mp hu).2 u[k] (List.getElem_mem k.2)).1
  have hmem_i : (u.take i).sum + 1 ∈
      Finset.Icc ((u.take j).sum + 1) ((u.take j).sum + u[j]) :=
    hEq ▸ Finset.mem_Icc.mpr ⟨le_rfl, by have := h1 i; omega⟩
  have hmem_j : (u.take j).sum + 1 ∈
      Finset.Icc ((u.take i).sum + 1) ((u.take i).sum + u[i]) :=
    hEq.symm ▸ Finset.mem_Icc.mpr ⟨le_rfl, by have := h1 j; omega⟩
  have hsi : (u.take i).sum = (u.take j).sum := by
    have hA := Finset.mem_Icc.mp hmem_i
    have hB := Finset.mem_Icc.mp hmem_j
    omega
  by_contra hne
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · have hm1 : c.sizeUpTo i < c.sizeUpTo (i + 1) := c.sizeUpTo_strict_mono i.2
    have hm2 : c.sizeUpTo (i + 1) ≤ c.sizeUpTo j := c.monotone_sizeUpTo hlt
    change (u.take i).sum < _ at hm1; change _ ≤ (u.take j).sum at hm2; omega
  · have hm1 : c.sizeUpTo j < c.sizeUpTo (j + 1) := c.sizeUpTo_strict_mono j.2
    have hm2 : c.sizeUpTo (j + 1) ≤ c.sizeUpTo i := c.monotone_sizeUpTo hlt
    change (u.take j).sum < _ at hm1; change _ ≤ (u.take i).sum at hm2; omega

private lemma mem_parts_boardTilingOfComposition_iff_fin {n : ℕ} {u : List ℕ}
    (hu : u ∈ Finpartition.boardWords Set.univ n) {I : Finset ℕ} :
    I ∈ (Finpartition.boardTilingOfComposition (compositionOfUnivWord hu)).parts ↔
      ∃ i : Fin u.length, I = Finset.Icc ((u.take i).sum + 1) ((u.take i).sum + u[i]) := by
  let c := compositionOfUnivWord hu
  rw [Finpartition.mem_parts_boardTilingOfComposition]
  refine ⟨fun ⟨i, hI⟩ ↦ ⟨⟨i.1, i.2⟩, ?_⟩, fun ⟨i, hI⟩ ↦ ⟨⟨i.1, i.2⟩, ?_⟩⟩
  · have hs := c.sizeUpTo_succ' i
    rw [hI, hs]; rfl
  · have hs := c.sizeUpTo_succ' ⟨i.1, i.2⟩
    rw [hI, hs]; rfl

/-- The `tilingWeight` of `Finpartition.boardTilingOfWord n u` equals `wordWeight w 0 u` for
every word `u ∈ Finpartition.boardWords Set.univ n`. -/
theorem tilingWeight_boardTilingOfWord_of_mem_univ {R : Type*} [CommSemiring R] (w : ℕ → R)
    {n : ℕ} {u : List ℕ} (hu : u ∈ Finpartition.boardWords Set.univ n) :
    tilingWeight w (Finpartition.boardTilingOfWord n u) = wordWeight w 0 u := by
  rw [tilingWeight_def, boardTilingOfWord_eq_compositionOfUnivWord hu]
  have hprod :
      ∏ I ∈ (Finpartition.boardTilingOfComposition (compositionOfUnivWord hu)).parts,
          tileWeight w I =
        ∏ i : Fin u.length,
          tileWeight w (Finset.Icc ((u.take i).sum + 1) ((u.take i).sum + u[i])) := by
    refine (Finset.prod_bij
      (fun (i : Fin u.length) _ ↦ Finset.Icc ((u.take i).sum + 1) ((u.take i).sum + u[i]))
      (fun i _ ↦ (mem_parts_boardTilingOfComposition_iff_fin hu).mpr ⟨i, rfl⟩)
      (fun _ _ _ _ hEq ↦ boardWord_interval_inj hu hEq)
      (fun I hI ↦ by
        rcases (mem_parts_boardTilingOfComposition_iff_fin hu).mp hI with ⟨i, rfl⟩
        exact ⟨i, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)).symm
  rw [hprod, wordWeight_eq_prod_fin]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hl1 : 1 ≤ u[i] := ((Finpartition.mem_boardWords.mp hu).2 u[i] (List.getElem_mem i.2)).1
  have hcard : #(Finset.Icc ((u.take i).sum + 1) ((u.take i).sum + u[i])) = u[i] := by
    rw [Nat.card_Icc]; omega
  by_cases hl2 : u[i] = 2
  · simp only [hl2, ↓reduceIte, zero_add]
    rw [show (u.take i).sum + 2 = ((u.take i).sum + 1) + 1 by omega, tileWeight_Icc_two]
  · simp only [hl2, ↓reduceIte, tileWeight_def, hcard, ↓reduceDIte]

/-- For `u ∈ Finpartition.boardWords ({1, 2} : Set ℕ) n`, `tilingWeight` of
`Finpartition.boardTilingOfWord n u` equals `wordWeight w 0 u`. -/
theorem tilingWeight_boardTilingOfWord {R : Type*} [CommSemiring R] (w : ℕ → R)
    {n : ℕ} {u : List ℕ} (hu : u ∈ Finpartition.boardWords ({1, 2} : Set ℕ) n) :
    tilingWeight w (Finpartition.boardTilingOfWord n u) = wordWeight w 0 u :=
  tilingWeight_boardTilingOfWord_of_mem_univ w
    (Finpartition.boardWords_mono (Set.subset_univ _) _ hu)

private lemma append_mem_boardWords {Λ : Set ℕ} {m n : ℕ} {u v : List ℕ}
    (hu : u ∈ Finpartition.boardWords Λ m) (hv : v ∈ Finpartition.boardWords Λ n) :
    u ++ v ∈ Finpartition.boardWords Λ (m + n) := by
  have hm := Finpartition.mem_boardWords.mp hu
  have hn := Finpartition.mem_boardWords.mp hv
  refine Finpartition.mem_boardWords.mpr ⟨by simp [hm.1, hn.1], fun l hl ↦ ?_⟩
  rcases List.mem_append.mp hl with ha | hb
  · exact hm.2 l ha
  · exact hn.2 l hb

/-- Concatenation of `{1, 2}`-board tilings multiplies their weights, shifting the weight sequence
of the second tiling by the length `m` of the first board. -/
theorem tilingWeight_boardTilingOfWord_append {R : Type*} [CommSemiring R] (w : ℕ → R)
    {m n : ℕ} {u v : List ℕ}
    (hu : u ∈ Finpartition.boardWords ({1, 2} : Set ℕ) m)
    (hv : v ∈ Finpartition.boardWords ({1, 2} : Set ℕ) n) :
    tilingWeight w (Finpartition.boardTilingOfWord (m + n) (u ++ v)) =
      tilingWeight w (Finpartition.boardTilingOfWord m u) *
        tilingWeight (fun k ↦ w (k + m)) (Finpartition.boardTilingOfWord n v) := by
  rw [tilingWeight_boardTilingOfWord w (append_mem_boardWords hu hv),
    tilingWeight_boardTilingOfWord w hu, tilingWeight_boardTilingOfWord _ hv,
    wordWeight_append, zero_add, (Finpartition.mem_boardWords.mp hu).1,
    wordWeight_shift_zero w m v]

/-- Rewriting `combWeightedFib w (n + 1)` as a sum over `Finpartition.boardWords ({1, 2} : Set ℕ) n`
using `wordWeight w 0`. -/
theorem combWeightedFib_succ_eq_sum_boardWords {R : Type*} [CommSemiring R] (w : ℕ → R)
    (n : ℕ) :
    combWeightedFib w (n + 1) =
      ∑ u ∈ Finpartition.boardWords ({1, 2} : Set ℕ) n, wordWeight w 0 u := by
  rw [combWeightedFib_succ]
  refine Finset.sum_bij (fun T _ ↦ Finpartition.wordOfBoardTiling T) ?_ ?_ ?_ ?_
  · intro T hT
    exact Finpartition.wordOfBoardTiling_mem_boardWords (Finpartition.mem_boardTilings.mp hT)
  · intro T₁ hT₁ T₂ hT₂ hEq
    rw [← Finpartition.boardTilingOfWord_wordOfBoardTiling (Finpartition.mem_boardTilings.mp hT₁),
      ← Finpartition.boardTilingOfWord_wordOfBoardTiling (Finpartition.mem_boardTilings.mp hT₂),
      hEq]
  · intro u hu
    exact ⟨Finpartition.boardTilingOfWord n u, Finpartition.boardTilingOfWord_mem_boardTilings hu,
      Finpartition.wordOfBoardTiling_boardTilingOfWord hu⟩
  · intro T hT
    have hbt := Finpartition.mem_boardTilings.mp hT
    have hw := Finpartition.wordOfBoardTiling_mem_boardWords hbt
    conv_lhs => rw [← Finpartition.boardTilingOfWord_wordOfBoardTiling hbt]
    exact tilingWeight_boardTilingOfWord w hw

end WordWeightBridge

/-! ### Equivalence of Recurrence and Combinatorial Definitions -/

section DefinitionEquivalence

private lemma replicate_one_mem_boardWords (m : ℕ) :
    List.replicate m 1 ∈ Finpartition.boardWords ({1, 2} : Set ℕ) m := by
  refine Finpartition.mem_boardWords.mpr ⟨by simp, fun l hl ↦ ?_⟩
  rw [(List.mem_replicate.mp hl).2]
  simp

private lemma append_singleton_mem_boardWords_iff {Λ : Set ℕ} {n l : ℕ} {v : List ℕ} :
    v ++ [l] ∈ Finpartition.boardWords Λ n ↔
      1 ≤ l ∧ l ≤ n ∧ l ∈ Λ ∧ v ∈ Finpartition.boardWords Λ (n - l) := by
  have hr : v ++ [l] = (l :: v.reverse).reverse := by simp
  rw [hr, Finpartition.reverse_mem_boardWords_iff, Finpartition.cons_mem_boardWords_iff,
    Finpartition.reverse_mem_boardWords_iff]

private lemma boardWords_one_two_one :
    Finpartition.boardWords ({1, 2} : Set ℕ) 1 = {[1]} := by
  ext u
  simp only [Finpartition.mem_boardWords, Finset.mem_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨hsum, hmem⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
  rcases u with _ | ⟨l, t⟩
  · simp at hsum
  · rcases (hmem l (by simp)).2 with rfl | rfl
    · rcases t with _ | ⟨a, b⟩
      · rfl
      · have := (hmem a (by simp)).1; simp only [List.sum_cons] at hsum; omega
    · simp only [List.sum_cons] at hsum; omega

private lemma boardWords_one_two_add_two (n : ℕ) :
    Finpartition.boardWords ({1, 2} : Set ℕ) (n + 2) =
      (Finpartition.boardWords ({1, 2} : Set ℕ) (n + 1)).image (· ++ [1]) ∪
        (Finpartition.boardWords ({1, 2} : Set ℕ) n).image (· ++ [2]) := by
  ext u
  simp only [Finset.mem_union, Finset.mem_image]
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · have hsum := (Finpartition.mem_boardWords.mp hu).1
    have hne : u ≠ [] := fun h ↦ by simp [h] at hsum
    rcases List.eq_nil_or_concat u with hnil | ⟨v, l, rfl⟩
    · exact (hne hnil).elim
    · rw [List.concat_eq_append] at hu ⊢
      rcases append_singleton_mem_boardWords_iff.mp hu with ⟨_, _, hlΛ, hv⟩
      rcases hlΛ with rfl | rfl
      · exact Or.inl ⟨v, by simpa using hv, rfl⟩
      · exact Or.inr ⟨v, by simpa using hv, rfl⟩
  · rcases hu with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · exact append_singleton_mem_boardWords_iff.mpr
        ⟨le_rfl, by omega, Or.inl rfl, by simpa using hv⟩
    · exact append_singleton_mem_boardWords_iff.mpr
        ⟨by omega, by omega, Or.inr rfl, by simpa using hv⟩

private lemma disjoint_image_append_one_two (A B : Finset (List ℕ)) :
    Disjoint (A.image (· ++ [1])) (B.image (· ++ [2])) := by
  rw [Finset.disjoint_left]
  intro u h1 h2
  rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
  rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
  have hlast := congrArg List.getLast? hEq
  simp at hlast

/-- Combinatorial weighted Fibonacci numbers satisfy the recurrence
`f_{n + 2} = f_{n + 1} + w_n f_n`. -/
theorem combWeightedFib_add_two {R : Type*} [CommSemiring R] (w : ℕ → R) (n : ℕ) :
    combWeightedFib w (n + 2) = combWeightedFib w (n + 1) + w n * combWeightedFib w n := by
  cases n with
  | zero =>
    rw [combWeightedFib_succ_eq_sum_boardWords, boardWords_one_two_one, Finset.sum_singleton,
      combWeightedFib_one, combWeightedFib_zero, mul_zero, add_zero]
    simp [wordWeight_cons]
  | succ k =>
    rw [combWeightedFib_succ_eq_sum_boardWords, boardWords_one_two_add_two k,
      Finset.sum_union (disjoint_image_append_one_two _ _),
      Finset.sum_image (fun _ _ _ _ h ↦ List.append_cancel_right h),
      Finset.sum_image (fun _ _ _ _ h ↦ List.append_cancel_right h),
      combWeightedFib_succ_eq_sum_boardWords, combWeightedFib_succ_eq_sum_boardWords,
      Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp [wordWeight_append]
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hvsum := (Finpartition.mem_boardWords.mp hv).1
      rw [wordWeight_append, zero_add, hvsum, wordWeight_cons_two, wordWeight_nil, mul_one,
        mul_comm]

/-- Equivalence of Definition 1 (`weightedFib`) and Definition 2 (`combWeightedFib`) for all
`n : ℕ`. -/
theorem combWeightedFib_eq_weightedFib {R : Type*} [CommSemiring R] (w : ℕ → R) (n : ℕ) :
    combWeightedFib w n = weightedFib w n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => rw [combWeightedFib_one, weightedFib_one]
  | more k ih0 ih1 =>
    rw [combWeightedFib_add_two, weightedFib_add_two, ih0, ih1]

private lemma length_le_sum_of_one_le : ∀ {a : List ℕ}, (∀ x ∈ a, 1 ≤ x) → a.length ≤ a.sum
  | [], _ => le_rfl
  | x :: xs, hx => by
    have h1 := hx x (by simp)
    have h2 := length_le_sum_of_one_le fun y (hy : y ∈ xs) ↦ hx y (List.mem_cons_of_mem x hy)
    simp only [List.length_cons, List.sum_cons]
    omega

private lemma take_replicate_one_of_parts {N : ℕ} {u : List ℕ}
    (hu : u ∈ Finpartition.boardWords ({1, 2} : Set ℕ) N) (m : ℕ)
    (hm : ∀ j ∈ Finset.Icc 1 m, ({j} : Finset ℕ) ∈ (Finpartition.boardTilingOfWord N u).parts) :
    ∀ k ≤ m, u.take k = List.replicate k 1 := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have htake : u.take k = List.replicate k 1 := ih (Nat.le_of_succ_le hk)
    have hmem := hm (k + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hk⟩)
    rcases (Finpartition.singleton_mem_parts_boardTilingOfWord_iff
      (Finpartition.boardWords_mono (Set.subset_univ _) _ hu)).mp hmem with ⟨a, b, hsplit, hasum⟩
    have hu_decomp : List.replicate k 1 ++ u.drop k = a ++ 1 :: b := by
      rw [← htake, List.take_append_drop, hsplit]
    have hal : a.length ≤ k := by
      have := length_le_sum_of_one_le (a := a) fun x hx ↦
        ((Finpartition.mem_boardWords.mp hu).2 x (by simp [hsplit, hx])).1
      omega
    have ha_rep : a = List.replicate a.length 1 := by
      have htk := congrArg (List.take a.length) hu_decomp
      rw [List.take_append_of_le_length (by simp [hal]), List.take_left,
        List.take_replicate, min_eq_left hal] at htk
      exact htk.symm
    have hlen : a.length = k := by
      have hs := congrArg List.sum ha_rep
      simp only [List.sum_replicate, smul_eq_mul, mul_one] at hs
      omega
    have hdrop : u.drop k = 1 :: b := by
      rw [ha_rep, hlen] at hu_decomp
      exact List.append_cancel_left hu_decomp
    have hnext : u[k]? = some 1 := by
      have hdrop_eq := congrArg List.head? hdrop
      rw [List.head?_drop] at hdrop_eq
      simpa using hdrop_eq
    rw [List.take_add_one, htake, hnext]
    simp [List.replicate_succ']

private lemma mem_shiftedBoardTilings_iff_word {m n : ℕ}
    {T : Finpartition (Finset.Icc 1 (m + n))} :
    T ∈ shiftedBoardTilings m n ↔
      ∃ u ∈ Finpartition.boardWords ({1, 2} : Set ℕ) n,
        T = Finpartition.boardTilingOfWord (m + n) (List.replicate m 1 ++ u) := by
  refine ⟨fun hT ↦ ?_, ?_⟩
  · rcases mem_shiftedBoardTilings.mp hT with ⟨hbt, hsing⟩
    have hv := Finpartition.wordOfBoardTiling_mem_boardWords hbt
    have hTeq : Finpartition.boardTilingOfWord (m + n) (Finpartition.wordOfBoardTiling T) = T :=
      Finpartition.boardTilingOfWord_wordOfBoardTiling hbt
    have htake : (Finpartition.wordOfBoardTiling T).take m = List.replicate m 1 :=
      take_replicate_one_of_parts hv m (by simpa [hTeq] using hsing) m le_rfl
    have hw_eq :
        Finpartition.wordOfBoardTiling T =
          List.replicate m 1 ++ (Finpartition.wordOfBoardTiling T).drop m := by
      rw [← htake, List.take_append_drop]
    refine ⟨(Finpartition.wordOfBoardTiling T).drop m, ?_, ?_⟩
    · have hvm := Finpartition.mem_boardWords.mp hv
      refine Finpartition.mem_boardWords.mpr ⟨?_, fun l hl ↦ ?_⟩
      · have hs := List.sum_take_add_sum_drop (Finpartition.wordOfBoardTiling T) m
        rw [htake, List.sum_replicate, smul_eq_mul, mul_one, hvm.1] at hs
        omega
      · exact hvm.2 l (List.mem_of_mem_drop hl)
    · conv_lhs => rw [← hTeq, hw_eq]
  · rintro ⟨u, hu, rfl⟩
    have hv := append_mem_boardWords (replicate_one_mem_boardWords m) hu
    refine mem_shiftedBoardTilings.mpr
      ⟨Finpartition.isBoardTiling_boardTilingOfWord hv, fun j hj ↦ ?_⟩
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm⟩
    refine (Finpartition.singleton_mem_parts_boardTilingOfWord_iff
      (Finpartition.boardWords_mono (Set.subset_univ _) _ hv)).mpr ?_
    refine ⟨List.replicate (j - 1) 1, List.replicate (m - j) 1 ++ u, ?_, by simp; omega⟩
    have hm_split : m = (j - 1) + 1 + (m - j) := by omega
    conv_lhs =>
      rw [hm_split, List.replicate_add, List.replicate_add, List.replicate_one, List.append_assoc,
        List.append_assoc]
    rfl

/-- Combinatorial $m$-shifted weighted Fibonacci numbers as a sum over
`Finpartition.boardWords ({1, 2} : Set ℕ) n` with offset `m`. -/
theorem combShiftedWeightedFib_eq_sum_boardWords {R : Type*} [CommSemiring R] (w : ℕ → R)
    (m n : ℕ) :
    combShiftedWeightedFib w m (n + 1) =
      ∑ u ∈ Finpartition.boardWords ({1, 2} : Set ℕ) n, wordWeight w m u := by
  rw [combShiftedWeightedFib_succ]
  refine (Finset.sum_bij (fun (u : List ℕ) _ ↦
    Finpartition.boardTilingOfWord (m + n) (List.replicate m 1 ++ u))
    (fun u hu ↦ mem_shiftedBoardTilings_iff_word.mpr ⟨u, hu, rfl⟩)
    (fun u₁ hu₁ u₂ hu₂ hEq ↦ by
      have hw₁ := append_mem_boardWords (replicate_one_mem_boardWords m) hu₁
      have hw₂ := append_mem_boardWords (replicate_one_mem_boardWords m) hu₂
      have hword := congrArg Finpartition.wordOfBoardTiling hEq
      rw [Finpartition.wordOfBoardTiling_boardTilingOfWord hw₁,
        Finpartition.wordOfBoardTiling_boardTilingOfWord hw₂] at hword
      exact List.append_cancel_left hword)
    (fun T hT ↦ by
      rcases mem_shiftedBoardTilings_iff_word.mp hT with ⟨u, hu, rfl⟩
      exact ⟨u, hu, rfl⟩)
    (fun u hu ↦ by
      have hw := append_mem_boardWords (replicate_one_mem_boardWords m) hu
      rw [tilingWeight_boardTilingOfWord w hw, wordWeight_append]
      simp)).symm

/-- Equivalence of the recurrence and combinatorial definitions of $m$-shifted weighted Fibonacci
numbers for all `m, n : ℕ`. -/
theorem combShiftedWeightedFib_eq_shiftedWeightedFib {R : Type*} [CommSemiring R] (w : ℕ → R)
    (m n : ℕ) :
    combShiftedWeightedFib w m n = shiftedWeightedFib w m n := by
  cases n with
  | zero => simp
  | succ k =>
    rw [combShiftedWeightedFib_eq_sum_boardWords, shiftedWeightedFib_eq_weightedFib_shift,
      ← combWeightedFib_eq_weightedFib, combWeightedFib_succ_eq_sum_boardWords]
    refine Finset.sum_congr rfl fun u _ ↦ wordWeight_shift_zero w m u

/-- Constant-weight specialization of `combWeightedFib` in `ℕ` counts `{1, 2}`-board tilings. -/
theorem combWeightedFib_const_one_nat (n : ℕ) :
    combWeightedFib (fun _ : ℕ ↦ (1 : ℕ)) (n + 1) =
      #(Finpartition.boardTilings ({1, 2} : Set ℕ) n) := by
  rw [combWeightedFib_succ]
  simp

/-- Constant-weight specialization of `combWeightedFib` in `ℕ` counts domino tilings of the
`2 × n` strip board `Combinatorics.Grid.stripBoard n`. -/
theorem combWeightedFib_const_one_eq_dominoTilings (n : ℕ) :
    combWeightedFib (fun _ : ℕ ↦ (1 : ℕ)) (n + 1) =
      #(Finpartition.dominoTilings (Combinatorics.Grid.stripBoard n)) := by
  rw [combWeightedFib_const_one_nat,
    Finpartition.card_dominoTilings_stripBoard_eq_card_boardTilings]

end DefinitionEquivalence

/-! ### Section 3 Examples -/

section Section3Examples

/-- The word `[1, 2, 1, 2, 1]` yields a valid `{1, 2}`-board tiling of `[7]`. -/
theorem example1_mem_boardTilings :
    Finpartition.boardTilingOfWord 7 [1, 2, 1, 2, 1] ∈
      Finpartition.boardTilings ({1, 2} : Set ℕ) 7 :=
  Finpartition.boardTilingOfWord_mem_boardTilings
    (Finpartition.mem_boardWords.mpr ⟨rfl, by simp⟩)

/-- The tiling `[1, 2, 1, 2, 1]` of a `7`-board has weight `w 2 * w 5`. -/
theorem example1_tilingWeight {R : Type*} [CommSemiring R] (w : ℕ → R) :
    tilingWeight w (Finpartition.boardTilingOfWord 7 [1, 2, 1, 2, 1]) = w 2 * w 5 := by
  have hw : ([1, 2, 1, 2, 1] : List ℕ) ∈ Finpartition.boardWords ({1, 2} : Set ℕ) 7 :=
    Finpartition.mem_boardWords.mpr ⟨rfl, by simp⟩
  rw [tilingWeight_boardTilingOfWord w hw]
  simp [wordWeight_cons]

/-- The word `[1, 1, 1, 2, 2]` gives a valid member of `shiftedBoardTilings 3 4`. -/
theorem example2_mem_shiftedBoardTilings :
    Finpartition.boardTilingOfWord (3 + 4) [1, 1, 1, 2, 2] ∈ shiftedBoardTilings 3 4 :=
  mem_shiftedBoardTilings_iff_word.mpr
    ⟨[2, 2], Finpartition.mem_boardWords.mpr ⟨rfl, by simp⟩, rfl⟩

/-- The shifted tiling `[1, 1, 1, 2, 2]` has weight `w 4 * w 6`. -/
theorem example2_tilingWeight {R : Type*} [CommSemiring R] (w : ℕ → R) :
    tilingWeight w (Finpartition.boardTilingOfWord (3 + 4) [1, 1, 1, 2, 2]) = w 4 * w 6 := by
  have hw : ([1, 1, 1, 2, 2] : List ℕ) ∈ Finpartition.boardWords ({1, 2} : Set ℕ) (3 + 4) :=
    Finpartition.mem_boardWords.mpr ⟨rfl, by simp⟩
  rw [tilingWeight_boardTilingOfWord w hw]
  simp [wordWeight_cons]

/-- Explicit expansion `f_5^{(3)} = 1 + w_4 + w_5 + w_6 + w_4 w_6`. -/
theorem example2_combShiftedWeightedFib {R : Type*} [CommSemiring R] (w : ℕ → R) :
    combShiftedWeightedFib w 3 5 = 1 + w 4 + w 5 + w 6 + w 4 * w 6 := by
  rw [combShiftedWeightedFib_eq_shiftedWeightedFib,
    show (5 : ℕ) = 3 + 2 from rfl, shiftedWeightedFib_add_two,
    show (4 : ℕ) = 2 + 2 from rfl, shiftedWeightedFib_add_two,
    show (3 : ℕ) = 1 + 2 from rfl, shiftedWeightedFib_add_two,
    shiftedWeightedFib_two, shiftedWeightedFib_one]
  ring

end Section3Examples

end Papers.arxiv_2301_08016
