module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Dukes, Kate Nimegeers,
   "The linear system for Sudoku and a fractional completion threshold",
   arXiv:2310.15279 (arXiv:2310.15279v3), https://arxiv.org/abs/2310.15279,
   DOI: https://doi.org/10.5802/alco.375. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2310_15279.Defs

import Papers.arxiv_2310_15279.GraphDecomp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparse Obstructions, Thin-Box Completion Barriers, and Latin Rectangle Extension

Formalization of the Figure 2 sparse non-completable partial Sudokus,
the thin-box barrier at density `1 / (3 * w)`, and the partial Latin
rectangle column-extension lemma from `arXiv:2310.15279v3`, proved
under standard Lean axioms.

## Source correspondence

- `\label{fig:no-completion}` (`linear-sudoku-arxiv3.tex`,
  lines 300--350): `figNoCompletionBox`, `figNoCompletionBox3`, `figNoCompletionBundle`,
  `figNoCompletionBundle3`.
- `\label{prop:dh-thin}` (`linear-sudoku-arxiv3.tex`, lines 1635--1654):
  `exists_partialSudoku_thinBox_no_completion`.
- `\label{lem:extension}` (`linear-sudoku-arxiv3.tex`, lines 1657--1671):
  `IsEpsDenseLatinRect`, `exists_extension_partialLatinRect`.
-/

public section

namespace Papers.arxiv_2310_15279

private lemma eq_zero_of_sum_eq_one {α : Type*} {s : Finset α} {g : α → ℝ}
    (h0 : ∀ a ∈ s, 0 ≤ g a) (hsum : ∑ a ∈ s, g a = 1) {a₀ a₁ : α}
    (ha₀ : a₀ ∈ s) (hg₀ : g a₀ = 1) (ha₁ : a₁ ∈ s) (hne : a₁ ≠ a₀) : g a₁ = 0 := by
  classical
  have hsub : ({a₀, a₁} : Finset α) ⊆ s := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact ha₀
    · exact Finset.mem_singleton.mp hx' ▸ ha₁
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x hx _ ↦ h0 x hx
  rw [Finset.sum_pair hne.symm, hg₀, hsum] at hle; linarith [h0 a₁ ha₁]

private lemma pos_of_fin_mul {h w : ℕ} (x : Fin (h * w)) : 0 < h * w :=
  Nat.pos_of_ne_zero fun h0 ↦ (h0 ▸ x).elim0

private lemma div_mul_add {m a b : ℕ} (hb : b < m) : (m * a + b) / m = a := by
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ ((Nat.zero_le b).trans_lt hb),
    Nat.div_eq_of_lt hb, Nat.zero_add]

private lemma mod_mul_add {m a b : ℕ} (hb : b < m) : (m * a + b) % m = b := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

private lemma card_le_of_inj_nat {α : Type*} {s : Finset α} {n : ℕ} (f : α → ℕ)
    (hb : ∀ a ∈ s, f a < n) (hinj : ∀ a₁ ∈ s, ∀ a₂ ∈ s, f a₁ = f a₂ → a₁ = a₂) :
    s.card ≤ n := by
  classical
  simpa using Finset.card_le_card_of_injOn (s := s) (t := Finset.range n) f
    (fun a ha ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (hb a (Finset.mem_coe.mp ha))))
    (fun a₁ ha₁ a₂ ha₂ heq ↦ hinj a₁ (Finset.mem_coe.mp ha₁) a₂ (Finset.mem_coe.mp ha₂) heq)

private lemma mem_boxCells_zero_iff {h w : ℕ} (hh : 0 < h) (hw : 0 < w)
    {p : Fin (h * w) × Fin (h * w)} :
    p ∈ boxCells (⟨0, Nat.mul_pos hh hw⟩ : Fin (h * w)) ↔ p.1.1 < h ∧ p.2.1 < w := by
  rw [mem_boxCells_iff, sudokuBox_eq_iff, Fin.ext_iff, Fin.ext_iff]
  simp only [val_rowBundle, val_boxRowBundle, val_colBundle, val_boxColBundle,
    Nat.zero_div, Nat.zero_mod, Nat.div_eq_zero_iff_lt hh, Nat.div_eq_zero_iff_lt hw]

/-! ### Section 1: Figure 2 sparse obstructions (`fig:no-completion`) -/

section FigNoCompletion

/-- General `(h, w)` box-blocking partial Sudoku (`fig:no-completion`, left): fills every cell
of box `0` except `(h - 1, w - 1)` with `0, ..., h * w - 2`, and places `h * w - 1` at
`(h - 1, w)`. -/
def figNoCompletionBox (h w : ℕ) (i j : Fin (h * w)) : Option (Fin (h * w)) :=
  if h1 : i.1 < h ∧ j.1 < w ∧ i.1 * w + j.1 < h * w - 1 then
    some ⟨i.1 * w + j.1, by omega⟩
  else if i.1 = h - 1 ∧ j.1 = w then
    some ⟨h * w - 1, Nat.sub_lt (pos_of_fin_mul i) Nat.one_pos⟩
  else none

private lemma figNoCompletionBox_eq_some {h w : ℕ} {i j s : Fin (h * w)}
    (hS : figNoCompletionBox h w i j = some s) :
    (i.1 < h ∧ j.1 < w ∧ i.1 * w + j.1 < h * w - 1 ∧ s.1 = i.1 * w + j.1) ∨
    (i.1 = h - 1 ∧ j.1 = w ∧ s.1 = h * w - 1) := by
  unfold figNoCompletionBox at hS; split_ifs at hS with c1 c2
  · exact Or.inl ⟨c1.1, c1.2.1, c1.2.2, congrArg Fin.val (Option.some.inj hS.symm)⟩
  · exact Or.inr ⟨c2.1, c2.2, congrArg Fin.val (Option.some.inj hS.symm)⟩

private lemma figNoCompletionBox_inj {h w : ℕ} {i₁ j₁ i₂ j₂ s : Fin (h * w)}
    (h₁ : figNoCompletionBox h w i₁ j₁ = some s)
    (h₂ : figNoCompletionBox h w i₂ j₂ = some s) : i₁ = i₂ ∧ j₁ = j₂ := by
  rcases figNoCompletionBox_eq_some h₁ with ⟨_, hj₁, _, _⟩ | ⟨hi₁, hj₁, _⟩ <;>
    rcases figNoCompletionBox_eq_some h₂ with ⟨_, hj₂, _, _⟩ | ⟨hi₂, hj₂, _⟩
  · have hval : w * i₁.1 + j₁.1 = w * i₂.1 + j₂.1 := by rw [Nat.mul_comm w, Nat.mul_comm w]; omega
    have hi := congrArg (· / w) hval; rw [div_mul_add hj₁, div_mul_add hj₂] at hi
    have hj := congrArg (· % w) hval; rw [mod_mul_add hj₁, mod_mul_add hj₂] at hj
    exact ⟨Fin.ext hi, Fin.ext hj⟩
  · omega
  · omega
  · exact ⟨Fin.ext (hi₁.trans hi₂.symm), Fin.ext (hj₁.trans hj₂.symm)⟩

/-- `figNoCompletionBox h w` is a valid partial Sudoku for every `(h, w)`. -/
theorem isPartialSudoku_figNoCompletionBox (h w : ℕ) :
    IsPartialSudoku (figNoCompletionBox h w) :=
  isPartialSudoku_iff.mpr ⟨isPartialLatinSquare_iff.mpr
    ⟨fun _ _ _ _ h₁ h₂ ↦ (figNoCompletionBox_inj h₁ h₂).2,
     fun _ _ _ _ h₁ h₂ ↦ (figNoCompletionBox_inj h₁ h₂).1⟩,
    fun _ _ _ _ _ _ h₁ h₂ ↦ figNoCompletionBox_inj h₁ h₂⟩

/-- Every row of `figNoCompletionBox h w` has at most `max h w` filled cells. -/
theorem card_filledColsInRow_figNoCompletionBox_le {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w)
    (i : Fin (h * w)) : (filledColsInRow (figNoCompletionBox h w) i).card ≤ max h w := by
  refine le_trans (card_le_of_inj_nat (n := w) (fun j ↦ if j.1 < w then j.1 else w - 1)
    (fun j _ ↦ by split_ifs <;> omega) fun j₁ hj₁ j₂ hj₂ heq ↦ ?_) (le_max_right h w)
  obtain ⟨_, hs₁⟩ := mem_filledColsInRow_iff_exists.mp hj₁
  obtain ⟨_, hs₂⟩ := mem_filledColsInRow_iff_exists.mp hj₂
  have hlast : (h - 1) * w + (w - 1) = h * w - 1 := by
    zify [show 1 ≤ h by omega, show 1 ≤ w by omega, show 1 ≤ h * w by nlinarith]; ring
  rcases figNoCompletionBox_eq_some hs₁ with ⟨_, h1, hm1, _⟩ | ⟨hi1, hj1, _⟩ <;>
    rcases figNoCompletionBox_eq_some hs₂ with ⟨_, h2, hm2, _⟩ | ⟨hi2, hj2, _⟩
  · simp only [h1, h2, ↓reduceIte] at heq; exact Fin.ext heq
  · simp only [h1, show ¬ j₂.1 < w by omega, ↓reduceIte] at heq; rw [hi2, heq] at hm1; omega
  · simp only [h2, show ¬ j₁.1 < w by omega, ↓reduceIte] at heq; rw [hi1, ← heq] at hm2; omega
  · exact Fin.ext (hj1.trans hj2.symm)

/-- Every column of `figNoCompletionBox h w` has at most `max h w` filled cells. -/
theorem card_filledRowsInCol_figNoCompletionBox_le {h w : ℕ} (hh : 2 ≤ h)
    (j : Fin (h * w)) : (filledRowsInCol (figNoCompletionBox h w) j).card ≤ max h w := by
  refine le_trans (card_le_of_inj_nat (n := h) Fin.val (fun i hi ↦ ?_)
    (fun _ _ _ _ heq ↦ Fin.ext heq)) (le_max_left h w)
  obtain ⟨_, hs⟩ := mem_filledRowsInCol_iff_exists.mp hi
  rcases figNoCompletionBox_eq_some hs with ⟨_, _, _, _⟩ | ⟨_, _, _⟩ <;> omega

/-- Every symbol appears exactly once in `figNoCompletionBox h w`. -/
theorem symFilledCount_figNoCompletionBox {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w)
    (k : Fin (h * w)) : symFilledCount (figNoCompletionBox h w) k = 1 := by
  rw [symFilledCount_def, Finset.card_eq_one]
  suffices ∃ p : Fin (h * w) × Fin (h * w), figNoCompletionBox h w p.1 p.2 = some k by
    obtain ⟨p₀, h0⟩ := this
    refine ⟨p₀, Finset.ext fun ⟨i, j⟩ ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hS ↦ Prod.ext (figNoCompletionBox_inj hS h0).1 (figNoCompletionBox_inj hS h0).2,
      fun hEq ↦ by rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; exact h0⟩
  by_cases hk : k.1 < h * w - 1
  · have hi : k.1 / w < h := Nat.div_lt_of_lt_mul (by linarith [k.2])
    have hj : k.1 % w < w := Nat.mod_lt _ (by omega)
    refine ⟨(⟨k.1 / w, lt_of_lt_of_le hi (Nat.le_mul_of_pos_right h (by omega))⟩,
      ⟨k.1 % w, lt_of_lt_of_le hj (Nat.le_mul_of_pos_left w (by omega))⟩), ?_⟩
    have hdm : k.1 / w * w + k.1 % w = k.1 := by rw [Nat.mul_comm]; exact Nat.div_add_mod k.1 w
    unfold figNoCompletionBox
    rw [dite_eq_left ⟨hi, hj, by dsimp only; rw [hdm]; exact hk⟩]
    exact congrArg some (Fin.ext hdm)
  · have hlt_h : h - 1 < h * w := by
      have := Nat.le_mul_of_pos_right h (show 0 < w by omega); omega
    refine ⟨(⟨h - 1, hlt_h⟩, ⟨w, by nlinarith⟩), ?_⟩
    unfold figNoCompletionBox; split_ifs with c1 c2
    · exfalso; dsimp at c1; omega
    · exact congrArg some (Fin.ext (by dsimp; have := k.2; omega))
    · exfalso; exact c2 ⟨rfl, rfl⟩

/-- Box `0` of `figNoCompletionBox h w` has `h * w - 1` filled cells. -/
theorem card_filledCellsInBox_zero_figNoCompletionBox {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) :
    (filledCellsInBox (figNoCompletionBox h w) ⟨0, by nlinarith⟩).card = h * w - 1 := by
  have hh0 : 0 < h := by omega
  have hw0 : 0 < w := by omega
  let b₀ : Fin (h * w) := ⟨0, Nat.mul_pos hh0 hw0⟩
  have hlt_h : h - 1 < h * w := by have := Nat.le_mul_of_pos_right h hw0; omega
  have hlt_w : w - 1 < h * w := by have := Nat.le_mul_of_pos_left w hh0; omega
  let p₀ : Fin (h * w) × Fin (h * w) := (⟨h - 1, hlt_h⟩, ⟨w - 1, hlt_w⟩)
  have hlast : (h - 1) * w + (w - 1) = h * w - 1 := by
    zify [show 1 ≤ h by omega, show 1 ≤ w by omega, show 1 ≤ h * w by nlinarith]; ring
  have hp₀ : p₀ ∈ boxCells b₀ :=
    (mem_boxCells_zero_iff hh0 hw0).mpr ⟨by dsimp [p₀]; omega, by dsimp [p₀]; omega⟩
  have heq : filledCellsInBox (figNoCompletionBox h w) b₀ = (boxCells b₀).erase p₀ := by
    ext p; rw [mem_filledCellsInBox_iff, Finset.mem_erase, mem_boxCells_iff]
    constructor
    · rintro ⟨hb, hne⟩; refine ⟨fun hp ↦ ?_, hb⟩; subst hp
      obtain ⟨_, hs⟩ := Option.ne_none_iff_exists'.mp hne
      rcases figNoCompletionBox_eq_some hs with ⟨_, _, hm, _⟩ | ⟨_, hj, _⟩ <;>
        (dsimp [p₀] at *; omega)
    · rintro ⟨hne, hb⟩
      obtain ⟨hi, hj⟩ := (mem_boxCells_zero_iff hh0 hw0).mp (mem_boxCells_iff.mpr hb)
      have hi' : p.1.1 ≤ h - 1 := by omega
      have hj' : p.2.1 ≤ w - 1 := by omega
      have hlt : p.1.1 * w + p.2.1 < h * w - 1 := by
        by_contra hge
        have heq' : p.1.1 * w + p.2.1 = (h - 1) * w + (w - 1) := by nlinarith
        exact hne (Prod.ext (Fin.ext (by dsimp [p₀]; nlinarith))
          (Fin.ext (by dsimp [p₀]; nlinarith)))
      refine ⟨hb, ?_⟩; unfold figNoCompletionBox
      rw [dite_eq_left ⟨hi, hj, hlt⟩]; simp
  rw [heq, Finset.card_erase_of_mem hp₀, card_boxCells]

/-- Box `1` of `figNoCompletionBox h w` has exactly `1` filled cell. -/
theorem card_filledCellsInBox_one_figNoCompletionBox {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) :
    (filledCellsInBox (figNoCompletionBox h w) ⟨1, by nlinarith⟩).card = 1 := by
  have hlt_h : h - 1 < h * w := by have := Nat.le_mul_of_pos_right h (show 0 < w by omega); omega
  let p₁ : Fin (h * w) × Fin (h * w) := (⟨h - 1, hlt_h⟩, ⟨w, by nlinarith⟩)
  rw [Finset.card_eq_one]; refine ⟨p₁, Finset.ext fun p ↦ ?_⟩
  rw [mem_filledCellsInBox_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hb, hne⟩; obtain ⟨_, hs⟩ := Option.ne_none_iff_exists'.mp hne
    rcases figNoCompletionBox_eq_some hs with ⟨hi, hj, _, _⟩ | ⟨hi, hj, _⟩
    · have hval := congrArg Fin.val hb; rw [val_sudokuBox] at hval
      rw [Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj] at hval; dsimp at hval; omega
    · exact Prod.ext (Fin.ext hi) (Fin.ext hj)
  · rintro rfl; refine ⟨Fin.ext ?_, ?_⟩
    · rw [val_sudokuBox]; dsimp [p₁]
      rw [Nat.div_eq_of_lt (by omega), Nat.div_self (by omega)]; ring
    · unfold figNoCompletionBox; split_ifs with c1 c2
      · exfalso; dsimp [p₁] at c1; omega
      · simp
      · exfalso; exact c2 ⟨rfl, rfl⟩

/-- `figNoCompletionBox h w` admits no fractional Sudoku completion. -/
theorem not_hasFractionalSudokuCompletion_figNoCompletionBox {h w : ℕ} (hh : 2 ≤ h)
    (hw : 2 ≤ w) : ¬ HasFractionalSudokuCompletion (figNoCompletionBox h w) := by
  intro hF; obtain ⟨f, hf⟩ := hasFractionalSudokuCompletion_iff.mp hF
  rcases isFractionalSudokuCompletion_iff.mp hf with ⟨hbnd, hpre, _, hrow, hcell, hbox⟩
  have hh0 : 0 < h := by omega
  have hw0 : 0 < w := by omega
  let b₀ : Fin (h * w) := ⟨0, Nat.mul_pos hh0 hw0⟩
  let k₀ : Fin (h * w) := ⟨h * w - 1, Nat.sub_lt (Nat.mul_pos hh0 hw0) Nat.one_pos⟩
  have hlt_h : h - 1 < h * w := by have := Nat.le_mul_of_pos_right h hw0; omega
  let i₀ : Fin (h * w) := ⟨h - 1, hlt_h⟩
  let j₁ : Fin (h * w) := ⟨w, by nlinarith⟩
  have hS1 : figNoCompletionBox h w i₀ j₁ = some k₀ := by
    unfold figNoCompletionBox; split_ifs with c1 c2
    · exfalso; dsimp [i₀, j₁] at c1; omega
    · rfl
    · exfalso; exact c2 ⟨rfl, rfl⟩
  have hzero : ∀ p ∈ boxCells b₀, f p.1 p.2 k₀ = 0 := by
    intro ⟨i, j⟩ hp; obtain ⟨hi, hj⟩ := (mem_boxCells_zero_iff hh0 hw0).mp hp
    change i.1 < h at hi; change j.1 < w at hj
    by_cases hlt : i.1 * w + j.1 < h * w - 1
    · let k' : Fin (h * w) := ⟨i.1 * w + j.1, by omega⟩
      have hSk' : figNoCompletionBox h w i j = some k' := by
        unfold figNoCompletionBox; rw [dite_eq_left ⟨hi, hj, hlt⟩]
      exact eq_zero_of_sum_eq_one (fun k _ ↦ (hbnd i j k).1) (hcell i j)
        (Finset.mem_univ k') (hpre i j k' hSk') (Finset.mem_univ k₀)
        (fun hEq ↦ by have := congrArg Fin.val hEq; dsimp [k₀, k'] at this; omega)
    · have hlast : (h - 1) * w + (w - 1) = h * w - 1 := by
        zify [show 1 ≤ h by omega, show 1 ≤ w by omega, show 1 ≤ h * w by nlinarith]; ring
      have hi' : i.1 ≤ h - 1 := by omega
      have hj' : j.1 ≤ w - 1 := by omega
      have hieq : i = i₀ := Fin.ext (by dsimp [i₀]; nlinarith)
      subst hieq
      exact eq_zero_of_sum_eq_one (fun c _ ↦ (hbnd i₀ c k₀).1) (hrow i₀ k₀)
        (Finset.mem_univ j₁) (hpre i₀ j₁ k₀ hS1) (Finset.mem_univ j)
        (fun hEq ↦ by have := congrArg Fin.val hEq; dsimp [j₁] at this; omega)
  have h1 := hbox b₀ k₀; rw [Finset.sum_eq_zero hzero] at h1; norm_num at h1

/-- `figNoCompletionBox h w` admits no exact Sudoku completion. -/
theorem not_hasSudokuCompletion_figNoCompletionBox {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) :
    ¬ HasSudokuCompletion (figNoCompletionBox h w) := fun hS ↦
  not_hasFractionalSudokuCompletion_figNoCompletionBox hh hw hS.hasFractionalSudokuCompletion

/-- Concrete `3 × 3` box-blocking partial Sudoku matching the exact TikZ coordinates of
Figure 2 (left) in `arXiv:2310.15279v3` (`linear-sudoku-arxiv3.tex:319-327`):
`(0,0)↦0, (0,1)↦1, (0,2)↦2, (1,0)↦3, (1,1)↦4, (1,2)↦5, (2,0)↦6, (2,1)↦7, (2,3)↦8`. -/
def figNoCompletionBox3 : Fin (3 * 3) → Fin (3 * 3) → Option (Fin (3 * 3)) :=
  figNoCompletionBox 3 3

/-- Explicit `3 × 3` entries of `figNoCompletionBox3` matching Figure 2 (left). -/
theorem figNoCompletionBox3_entries :
    figNoCompletionBox3 0 0 = some 0 ∧ figNoCompletionBox3 0 1 = some 1 ∧
    figNoCompletionBox3 0 2 = some 2 ∧ figNoCompletionBox3 1 0 = some 3 ∧
    figNoCompletionBox3 1 1 = some 4 ∧ figNoCompletionBox3 1 2 = some 5 ∧
    figNoCompletionBox3 2 0 = some 6 ∧ figNoCompletionBox3 2 1 = some 7 ∧
    figNoCompletionBox3 2 3 = some 8 := by decide

/-- `figNoCompletionBox3` is a valid `3 × 3` partial Sudoku. -/
theorem isPartialSudoku_figNoCompletionBox3 : IsPartialSudoku figNoCompletionBox3 :=
  isPartialSudoku_figNoCompletionBox 3 3

/-- `figNoCompletionBox3` admits no fractional Sudoku completion. -/
theorem not_hasFractionalSudokuCompletion_figNoCompletionBox3 :
    ¬ HasFractionalSudokuCompletion figNoCompletionBox3 :=
  not_hasFractionalSudokuCompletion_figNoCompletionBox (by decide) (by decide)

/-- `figNoCompletionBox3` admits no exact Sudoku completion. -/
theorem not_hasSudokuCompletion_figNoCompletionBox3 :
    ¬ HasSudokuCompletion figNoCompletionBox3 :=
  not_hasSudokuCompletion_figNoCompletionBox (by decide) (by decide)

private lemma not_hasFractional_of_forced_pair {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w)
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))}
    (hrowBlock : ∀ (k : Fin (h * w)), k.1 < 2 → ∀ (i : Fin (h * w)), 1 ≤ i.1 → i.1 < h →
      ∃ j : Fin (h * w), w ≤ j.1 ∧ S i j = some k)
    (hcolBlock : ∀ (k : Fin (h * w)), k.1 < 2 → ∀ (j : Fin (h * w)), 1 ≤ j.1 → j.1 < w →
      ∃ i : Fin (h * w), h ≤ i.1 ∧ S i j = some k) :
    ¬ HasFractionalSudokuCompletion S := by
  intro hF; obtain ⟨f, hf⟩ := hasFractionalSudokuCompletion_iff.mp hF
  rcases isFractionalSudokuCompletion_iff.mp hf with ⟨hbnd, hpre, hcol, hrow, hcell, hbox⟩
  have hh0 : 0 < h := by omega
  have hw0 : 0 < w := by omega
  let b₀ : Fin (h * w) := ⟨0, Nat.mul_pos hh0 hw0⟩
  let z₀ : Fin (h * w) := ⟨0, Nat.mul_pos hh0 hw0⟩
  have hforce : ∀ (k : Fin (h * w)), k.1 < 2 → f z₀ z₀ k = 1 := by
    intro k hk
    have hzero : ∀ p ∈ boxCells b₀, p ≠ (z₀, z₀) → f p.1 p.2 k = 0 := by
      intro ⟨i, j⟩ hp hne; dsimp only; obtain ⟨hi, hj⟩ := (mem_boxCells_zero_iff hh0 hw0).mp hp
      change i.1 < h at hi; change j.1 < w at hj
      by_cases hi0 : i.1 = 0
      · have hj1 : 1 ≤ j.1 := by
          by_contra hlt; exact hne (Prod.ext (Fin.ext hi0) (Fin.ext (by dsimp [z₀]; omega)))
        obtain ⟨i', hi'h, hSi'⟩ := hcolBlock k hk j hj1 hj
        exact eq_zero_of_sum_eq_one (fun r _ ↦ (hbnd r j k).1) (hcol j k)
          (Finset.mem_univ i') (hpre i' j k hSi') (Finset.mem_univ i)
          (fun hEq ↦ by have := congrArg Fin.val hEq; omega)
      · obtain ⟨j', hj'w, hSj'⟩ := hrowBlock k hk i (by omega) hi
        exact eq_zero_of_sum_eq_one (fun c _ ↦ (hbnd i c k).1) (hrow i k)
          (Finset.mem_univ j') (hpre i j' k hSj') (Finset.mem_univ j)
          (fun hEq ↦ by have := congrArg Fin.val hEq; omega)
    have h1 := hbox b₀ k
    rwa [Finset.sum_eq_single (z₀, z₀) hzero
      (fun hnot ↦ absurd ((mem_boxCells_zero_iff hh0 hw0).mpr ⟨hh0, hw0⟩) hnot)] at h1
  let k₀ : Fin (h * w) := ⟨0, Nat.mul_pos hh0 hw0⟩
  let k₁ : Fin (h * w) := ⟨1, by nlinarith⟩
  have h10 := eq_zero_of_sum_eq_one (fun k _ ↦ (hbnd z₀ z₀ k).1) (hcell z₀ z₀)
    (Finset.mem_univ k₀) (hforce k₀ (by dsimp [k₀]; omega)) (Finset.mem_univ k₁)
    (fun hEq ↦ by have := congrArg Fin.val hEq; dsimp [k₀, k₁] at this; omega)
  linarith [hforce k₁ (by dsimp [k₁]; omega)]

/-- General `(h, w)` bundle-blocking partial Sudoku (`fig:no-completion`, right): places symbols
`0` and `1` at `(r, w * r), (r, w * r + 1)` for `1 ≤ r < h` and at `(h * c, c), (h * c + 1, c)`
for `1 ≤ c < w`. -/
def figNoCompletionBundle (h w : ℕ) (i j : Fin (h * w)) : Option (Fin (h * w)) :=
  if 1 ≤ i.1 ∧ i.1 < h ∧ j.1 = w * i.1 then some ⟨0, pos_of_fin_mul i⟩
  else if 1 ≤ i.1 ∧ i.1 < h ∧ j.1 = w * i.1 + 1 then
    if h1 : 1 < h * w then some ⟨1, h1⟩ else none
  else if 1 ≤ j.1 ∧ j.1 < w ∧ i.1 = h * j.1 then some ⟨0, pos_of_fin_mul i⟩
  else if 1 ≤ j.1 ∧ j.1 < w ∧ i.1 = h * j.1 + 1 then
    if h1 : 1 < h * w then some ⟨1, h1⟩ else none
  else none

private lemma figNoCompletionBundle_eq_some {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w)
    {i j s : Fin (h * w)} (hS : figNoCompletionBundle h w i j = some s) :
    (1 ≤ i.1 ∧ i.1 < h ∧ j.1 = w * i.1 + s.1 ∧ s.1 < 2) ∨
    (1 ≤ j.1 ∧ j.1 < w ∧ i.1 = h * j.1 + s.1 ∧ s.1 < 2) := by
  have hgt : 1 < h * w := by nlinarith
  unfold figNoCompletionBundle at hS; simp only [hgt, ↓reduceDIte] at hS
  split_ifs at hS with c1 c2 c3 c4
  · left; have := congrArg Fin.val (Option.some.inj hS.symm); dsimp at this
    exact ⟨c1.1, c1.2.1, by omega, by omega⟩
  · left; have := congrArg Fin.val (Option.some.inj hS.symm); dsimp at this
    exact ⟨c2.1, c2.2.1, by omega, by omega⟩
  · right; have := congrArg Fin.val (Option.some.inj hS.symm); dsimp at this
    exact ⟨c3.1, c3.2.1, by omega, by omega⟩
  · right; have := congrArg Fin.val (Option.some.inj hS.symm); dsimp at this
    exact ⟨c4.1, c4.2.1, by omega, by omega⟩

/-- `figNoCompletionBundle h w` is a partial Sudoku for all `2 ≤ h, 2 ≤ w`. -/
theorem isPartialSudoku_figNoCompletionBundle {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) :
    IsPartialSudoku (figNoCompletionBundle h w) := by
  refine isPartialSudoku_iff.mpr ⟨isPartialLatinSquare_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · intro i j₁ j₂ s h₁ h₂
    rcases figNoCompletionBundle_eq_some hh hw h₁ with a | a <;>
      rcases figNoCompletionBundle_eq_some hh hw h₂ with b | b
    · exact Fin.ext (by omega)
    · exfalso; nlinarith
    · exfalso; nlinarith
    · exact Fin.ext (Nat.eq_of_mul_eq_mul_left (show 0 < h by omega)
        (show h * j₁.1 = h * j₂.1 by omega))
  · intro j i₁ i₂ s h₁ h₂
    rcases figNoCompletionBundle_eq_some hh hw h₁ with a | a <;>
      rcases figNoCompletionBundle_eq_some hh hw h₂ with b | b
    · exact Fin.ext (Nat.eq_of_mul_eq_mul_left (show 0 < w by omega)
        (show w * i₁.1 = w * i₂.1 by omega))
    · exfalso; nlinarith
    · exfalso; nlinarith
    · exact Fin.ext (by omega)
  · intro i₁ j₁ i₂ j₂ s hbox h₁ h₂
    have hrc := sudokuBox_eq_iff.mp hbox
    have hr : i₁.1 / h = i₂.1 / h := by simpa using congrArg Fin.val hrc.1
    have hc : j₁.1 / w = j₂.1 / w := by simpa using congrArg Fin.val hrc.2
    rcases figNoCompletionBundle_eq_some hh hw h₁ with a | a <;>
      rcases figNoCompletionBundle_eq_some hh hw h₂ with b | b
    · rw [a.2.2.1, b.2.2.1, div_mul_add (by omega), div_mul_add (by omega)] at hc
      exact ⟨Fin.ext hc, Fin.ext (by rw [a.2.2.1, b.2.2.1, hc])⟩
    · rw [Nat.div_eq_of_lt a.2.1, b.2.2.1, div_mul_add (by omega)] at hr; omega
    · rw [a.2.2.1, div_mul_add (by omega), Nat.div_eq_of_lt b.2.1] at hr; omega
    · rw [a.2.2.1, b.2.2.1, div_mul_add (by omega), div_mul_add (by omega)] at hr
      exact ⟨Fin.ext (by rw [a.2.2.1, b.2.2.1, hr]), Fin.ext hr⟩

/-- Every row of `figNoCompletionBundle h w` has at most `2` filled cells. -/
theorem card_filledColsInRow_figNoCompletionBundle_le {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w)
    (i : Fin (h * w)) : (filledColsInRow (figNoCompletionBundle h w) i).card ≤ 2 := by
  have hPL := isPartialLatinSquare_iff.mp (isPartialSudoku_iff.mp
    (isPartialSudoku_figNoCompletionBundle hh hw)).1
  refine card_le_of_inj_nat (n := 2)
    (fun j ↦ match figNoCompletionBundle h w i j with | some s => s.1 | none => 0)
    (fun j hj ↦ by
      obtain ⟨s, hs⟩ := mem_filledColsInRow_iff_exists.mp hj; rw [hs]
      rcases figNoCompletionBundle_eq_some hh hw hs with a | a <;> exact a.2.2.2)
    fun j₁ hj₁ j₂ hj₂ heq ↦ by
      obtain ⟨s₁, hs₁⟩ := mem_filledColsInRow_iff_exists.mp hj₁
      obtain ⟨s₂, hs₂⟩ := mem_filledColsInRow_iff_exists.mp hj₂
      rw [hs₁, hs₂] at heq; exact hPL.1 i j₁ j₂ s₁ hs₁ ((Fin.ext heq) ▸ hs₂)

/-- Every column of `figNoCompletionBundle h w` has at most `2` filled cells. -/
theorem card_filledRowsInCol_figNoCompletionBundle_le {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w)
    (j : Fin (h * w)) : (filledRowsInCol (figNoCompletionBundle h w) j).card ≤ 2 := by
  have hPL := isPartialLatinSquare_iff.mp (isPartialSudoku_iff.mp
    (isPartialSudoku_figNoCompletionBundle hh hw)).1
  refine card_le_of_inj_nat (n := 2)
    (fun i ↦ match figNoCompletionBundle h w i j with | some s => s.1 | none => 0)
    (fun i hi ↦ by
      obtain ⟨s, hs⟩ := mem_filledRowsInCol_iff_exists.mp hi; rw [hs]
      rcases figNoCompletionBundle_eq_some hh hw hs with a | a <;> exact a.2.2.2)
    fun i₁ hi₁ i₂ hi₂ heq ↦ by
      obtain ⟨s₁, hs₁⟩ := mem_filledRowsInCol_iff_exists.mp hi₁
      obtain ⟨s₂, hs₂⟩ := mem_filledRowsInCol_iff_exists.mp hi₂
      rw [hs₁, hs₂] at heq; exact hPL.2 j i₁ i₂ s₁ hs₁ ((Fin.ext heq) ▸ hs₂)

/-- Every box of `figNoCompletionBundle h w` has at most `2` filled cells. -/
theorem card_filledCellsInBox_figNoCompletionBundle_le {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w)
    (ℓ : Fin (h * w)) : (filledCellsInBox (figNoCompletionBundle h w) ℓ).card ≤ 2 := by
  have hS := isPartialSudoku_figNoCompletionBundle hh hw
  refine card_le_of_inj_nat (n := 2)
    (fun p ↦ match figNoCompletionBundle h w p.1 p.2 with | some s => s.1 | none => 0)
    (fun p hp ↦ by
      obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp (mem_filledCellsInBox_iff.mp hp).2; rw [hs]
      rcases figNoCompletionBundle_eq_some hh hw hs with a | a <;> exact a.2.2.2)
    fun p₁ hp₁ p₂ hp₂ heq ↦ by
      have hm1 := mem_filledCellsInBox_iff.mp hp₁; have hm2 := mem_filledCellsInBox_iff.mp hp₂
      obtain ⟨s₁, hs₁⟩ := Option.ne_none_iff_exists'.mp hm1.2
      obtain ⟨s₂, hs₂⟩ := Option.ne_none_iff_exists'.mp hm2.2
      rw [hs₁, hs₂] at heq
      have hij := (isPartialSudoku_iff.mp hS).2 p₁.1 p₁.2 p₂.1 p₂.2 s₁
        (hm1.1.trans hm2.1.symm) hs₁ ((Fin.ext heq) ▸ hs₂)
      exact Prod.ext hij.1 hij.2

/-- Every symbol occurs at most `h + w - 2` times in `figNoCompletionBundle h w`. -/
theorem symFilledCount_figNoCompletionBundle_le {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w)
    (k : Fin (h * w)) : symFilledCount (figNoCompletionBundle h w) k ≤ h + w - 2 := by
  have hPL := isPartialLatinSquare_iff.mp (isPartialSudoku_iff.mp
    (isPartialSudoku_figNoCompletionBundle hh hw)).1
  rw [symFilledCount_def]
  refine card_le_of_inj_nat (n := h + w - 2)
    (fun p : Fin (h * w) × Fin (h * w) ↦
      if p.1.1 < h then p.1.1 - 1 else (h - 1) + (p.2.1 - 1))
    (fun p hp ↦ by
      rcases figNoCompletionBundle_eq_some hh hw (Finset.mem_filter.mp hp).2 with a | a <;>
        split_ifs <;> omega)
    fun p₁ hp₁ p₂ hp₂ heq ↦ by
      have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
      rcases figNoCompletionBundle_eq_some hh hw h1 with a | a <;>
        rcases figNoCompletionBundle_eq_some hh hw h2 with b | b
      · simp only [a.2.1, b.2.1, ↓reduceIte] at heq
        have hi : p₁.1 = p₂.1 := Fin.ext (by omega)
        exact Prod.ext hi (hPL.1 p₁.1 p₁.2 p₂.2 k h1 (hi ▸ h2))
      · simp only [a.2.1, show ¬ p₂.1.1 < h by nlinarith, ↓reduceIte] at heq; omega
      · simp only [b.2.1, show ¬ p₁.1.1 < h by nlinarith, ↓reduceIte] at heq; omega
      · simp only [show ¬ p₁.1.1 < h by nlinarith, show ¬ p₂.1.1 < h by nlinarith,
          ↓reduceIte] at heq
        have hj : p₁.2 = p₂.2 := Fin.ext (by omega)
        exact Prod.ext (hPL.2 p₁.2 p₁.1 p₂.1 k h1 (hj ▸ h2)) hj

/-- `figNoCompletionBundle h w` admits no fractional Sudoku completion. -/
theorem not_hasFractionalSudokuCompletion_figNoCompletionBundle {h w : ℕ} (hh : 2 ≤ h)
    (hw : 2 ≤ w) : ¬ HasFractionalSudokuCompletion (figNoCompletionBundle h w) := by
  have hgt : 1 < h * w := by nlinarith
  refine not_hasFractional_of_forced_pair hh hw (fun k hk i hi1 hih ↦ ?_)
    (fun k hk j hj1 hjw ↦ ?_)
  · refine ⟨⟨w * i.1 + k.1, by nlinarith⟩, by nlinarith, ?_⟩
    unfold figNoCompletionBundle; simp only [hgt, ↓reduceDIte]
    by_cases hk0 : k.1 = 0
    · rw [ite_eq_left ⟨hi1, hih, by omega⟩]
      exact congrArg some (Fin.ext (by dsimp; omega))
    · rw [ite_eq_right (by omega), ite_eq_left ⟨hi1, hih, by omega⟩]
      exact congrArg some (Fin.ext (by dsimp; omega))
  · refine ⟨⟨h * j.1 + k.1, by nlinarith⟩, by nlinarith, ?_⟩
    unfold figNoCompletionBundle; simp only [hgt, ↓reduceDIte]
    rw [ite_eq_right (fun ⟨_, hlt, _⟩ ↦ by nlinarith),
      ite_eq_right (fun ⟨_, hlt, _⟩ ↦ by nlinarith)]
    by_cases hk0 : k.1 = 0
    · rw [ite_eq_left ⟨hj1, hjw, by omega⟩]
      exact congrArg some (Fin.ext (by dsimp; omega))
    · rw [ite_eq_right (by omega), ite_eq_left ⟨hj1, hjw, by omega⟩]
      exact congrArg some (Fin.ext (by dsimp; omega))

/-- `figNoCompletionBundle h w` admits no exact Sudoku completion. -/
theorem not_hasSudokuCompletion_figNoCompletionBundle {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) :
    ¬ HasSudokuCompletion (figNoCompletionBundle h w) := fun hS ↦
  not_hasFractionalSudokuCompletion_figNoCompletionBundle hh hw hS.hasFractionalSudokuCompletion

/-- Concrete `3 × 3` bundle-blocking partial Sudoku matching the exact TikZ coordinates of
Figure 2 (right) in `arXiv:2310.15279v3` (`linear-sudoku-arxiv3.tex:339-346`):
`(1,4)↦0, (1,5)↦1, (2,7)↦0, (2,8)↦1, (4,1)↦0, (5,1)↦1, (7,2)↦0, (8,2)↦1`. -/
def figNoCompletionBundle3 (i j : Fin (3 * 3)) : Option (Fin (3 * 3)) :=
  match i.1, j.1 with
  | 1, 4 | 2, 7 | 4, 1 | 7, 2 => some 0
  | 1, 5 | 2, 8 | 5, 1 | 8, 2 => some 1
  | _, _ => none

private lemma figNoCompletionBundle3_eq_some {i j s : Fin (3 * 3)}
    (h : figNoCompletionBundle3 i j = some s) :
    ((i.1 = 1 ∧ j.1 = 4 ∨ i.1 = 2 ∧ j.1 = 7 ∨ i.1 = 4 ∧ j.1 = 1 ∨ i.1 = 7 ∧ j.1 = 2) ∧
      s.1 = 0) ∨
    ((i.1 = 1 ∧ j.1 = 5 ∨ i.1 = 2 ∧ j.1 = 8 ∨ i.1 = 5 ∧ j.1 = 1 ∨ i.1 = 8 ∧ j.1 = 2) ∧
      s.1 = 1) := by
  fin_cases i <;> fin_cases j <;> simp [figNoCompletionBundle3] at h
  all_goals (subst s; decide)

private lemma figNoCompletionBundle3_pair {i₁ j₁ i₂ j₂ s : Fin (3 * 3)}
    (h₁ : figNoCompletionBundle3 i₁ j₁ = some s)
    (h₂ : figNoCompletionBundle3 i₂ j₂ = some s) :
    (i₁.1 = i₂.1 ∧ j₁.1 = j₂.1) ∨
      (i₁.1 ≠ i₂.1 ∧ j₁.1 ≠ j₂.1 ∧ (i₁.1 / 3 ≠ i₂.1 / 3 ∨ j₁.1 / 3 ≠ j₂.1 / 3)) := by
  rcases figNoCompletionBundle3_eq_some h₁ with ⟨h1, hs1⟩ | ⟨h1, hs1⟩ <;>
    rcases figNoCompletionBundle3_eq_some h₂ with ⟨h2, hs2⟩ | ⟨h2, hs2⟩
  · rcases h1 with ⟨hi1, hj1⟩ | ⟨hi1, hj1⟩ | ⟨hi1, hj1⟩ | ⟨hi1, hj1⟩ <;>
      rcases h2 with ⟨hi2, hj2⟩ | ⟨hi2, hj2⟩ | ⟨hi2, hj2⟩ | ⟨hi2, hj2⟩ <;>
      first
      | exact Or.inl ⟨hi1.trans hi2.symm, hj1.trans hj2.symm⟩
      | exact Or.inr ⟨by omega, by omega, by omega⟩
  · omega
  · omega
  · rcases h1 with ⟨hi1, hj1⟩ | ⟨hi1, hj1⟩ | ⟨hi1, hj1⟩ | ⟨hi1, hj1⟩ <;>
      rcases h2 with ⟨hi2, hj2⟩ | ⟨hi2, hj2⟩ | ⟨hi2, hj2⟩ | ⟨hi2, hj2⟩ <;>
      first
      | exact Or.inl ⟨hi1.trans hi2.symm, hj1.trans hj2.symm⟩
      | exact Or.inr ⟨by omega, by omega, by omega⟩

/-- `figNoCompletionBundle3` is a valid `3 × 3` partial Sudoku. -/
theorem isPartialSudoku_figNoCompletionBundle3 : IsPartialSudoku figNoCompletionBundle3 := by
  refine isPartialSudoku_iff.mpr ⟨isPartialLatinSquare_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · intro i j₁ j₂ s h₁ h₂
    rcases figNoCompletionBundle3_pair h₁ h₂ with ⟨_, hj⟩ | ⟨hi, _, _⟩
    · exact Fin.ext hj
    · exact absurd rfl hi
  · intro j i₁ i₂ s h₁ h₂
    rcases figNoCompletionBundle3_pair h₁ h₂ with ⟨hi, _⟩ | ⟨_, hj, _⟩
    · exact Fin.ext hi
    · exact absurd rfl hj
  · intro i₁ j₁ i₂ j₂ s hbox h₁ h₂
    have hrc := sudokuBox_eq_iff.mp hbox
    have hr : i₁.1 / 3 = i₂.1 / 3 := by simpa using congrArg Fin.val hrc.1
    have hc : j₁.1 / 3 = j₂.1 / 3 := by simpa using congrArg Fin.val hrc.2
    rcases figNoCompletionBundle3_pair h₁ h₂ with ⟨hi, hj⟩ | ⟨_, _, hdiv⟩
    · exact ⟨Fin.ext hi, Fin.ext hj⟩
    · exact absurd ⟨hr, hc⟩ (not_and_or.mpr hdiv)

/-- `figNoCompletionBundle3` admits no fractional Sudoku completion. -/
theorem not_hasFractionalSudokuCompletion_figNoCompletionBundle3 :
    ¬ HasFractionalSudokuCompletion figNoCompletionBundle3 := by
  refine not_hasFractional_of_forced_pair (by decide) (by decide) (fun k hk i hi1 hih ↦ ?_)
    (fun k hk j hj1 hjw ↦ ?_)
  · fin_cases k <;> fin_cases i <;> simp at hk hi1 hih
    · exact ⟨4, by decide, rfl⟩
    · exact ⟨7, by decide, rfl⟩
    · exact ⟨5, by decide, rfl⟩
    · exact ⟨8, by decide, rfl⟩
  · fin_cases k <;> fin_cases j <;> simp at hk hj1 hjw
    · exact ⟨4, by decide, rfl⟩
    · exact ⟨7, by decide, rfl⟩
    · exact ⟨5, by decide, rfl⟩
    · exact ⟨8, by decide, rfl⟩

/-- `figNoCompletionBundle3` admits no exact Sudoku completion. -/
theorem not_hasSudokuCompletion_figNoCompletionBundle3 :
    ¬ HasSudokuCompletion figNoCompletionBundle3 := fun hS ↦
  not_hasFractionalSudokuCompletion_figNoCompletionBundle3 hS.hasFractionalSudokuCompletion

end FigNoCompletion

/-! ### Section 2: Thin-box barrier at `1 / (3 * w)` (`prop:dh-thin`) -/

section ThinBoxBarrier

/-- Partial Sudoku construction for Proposition 6.1 (`prop:dh-thin`) with parameters `(h, w, a)`. -/
private def thinBoxSudoku (h w a : ℕ) (i j : Fin (h * w)) : Option (Fin (h * w)) :=
  if i.1 < a ∧ j.1 = 0 then some ⟨i.1, i.2⟩
  else if h2 : 1 ≤ j.1 ∧ j.1 < w ∧ j.1 * h ≤ i.1 ∧ i.1 < j.1 * h + a ∧
      a + (i.1 - j.1 * h) < h * w then
    some ⟨a + (i.1 - j.1 * h), h2.2.2.2.2⟩
  else if h3 : a ≤ i.1 ∧ i.1 ≤ 2 * a - w ∧
      w + (a - w - (i.1 - a)) * w ≤ j.1 ∧ j.1 < w + (a - w - (i.1 - a)) * w + a ∧
      a + (j.1 - (w + (a - w - (i.1 - a)) * w)) < h * w then
    some ⟨a + (j.1 - (w + (a - w - (i.1 - a)) * w)), h3.2.2.2.2⟩
  else none

private lemma thinBoxSudoku_eq_some {h w a : ℕ} {i j s : Fin (h * w)}
    (hS : thinBoxSudoku h w a i j = some s) :
    (i.1 < a ∧ j.1 = 0 ∧ s.1 = i.1) ∨
    (1 ≤ j.1 ∧ j.1 < w ∧ j.1 * h ≤ i.1 ∧ i.1 < j.1 * h + a ∧ s.1 = a + (i.1 - j.1 * h)) ∨
    (a ≤ i.1 ∧ i.1 ≤ 2 * a - w ∧
      w + (a - w - (i.1 - a)) * w ≤ j.1 ∧ j.1 < w + (a - w - (i.1 - a)) * w + a ∧
      s.1 = a + (j.1 - (w + (a - w - (i.1 - a)) * w))) := by
  unfold thinBoxSudoku at hS; split_ifs at hS with c1 c2 c3
  · exact Or.inl ⟨c1.1, c1.2, congrArg Fin.val (Option.some.inj hS.symm)⟩
  · exact Or.inr (Or.inl ⟨c2.1, c2.2.1, c2.2.2.1, c2.2.2.2.1,
      congrArg Fin.val (Option.some.inj hS.symm)⟩)
  · exact Or.inr (Or.inr ⟨c3.1, c3.2.1, c3.2.2.1, c3.2.2.2.1,
      congrArg Fin.val (Option.some.inj hS.symm)⟩)

private lemma thinBox_div_h {h a i j : ℕ} (ha : a < h) (h1 : j * h ≤ i) (h2 : i < j * h + a) :
    i / h = j := by
  have heq : i = h * j + (i - j * h) := by rw [Nat.mul_comm]; omega
  rw [heq]; exact div_mul_add (by omega)

private lemma thinBoxSudoku_isPartialSudoku {h w a : ℕ} (hw : 2 ≤ w) (hwa : w ≤ a)
    (h2aw : 2 * a - w < h) : IsPartialSudoku (thinBoxSudoku h w a) := by
  have ha_h : a < h := by omega
  refine isPartialSudoku_iff.mpr ⟨isPartialLatinSquare_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · intro i j₁ j₂ s h₁ h₂
    rcases thinBoxSudoku_eq_some h₁ with c1 | c1 | c1 <;>
      rcases thinBoxSudoku_eq_some h₂ with c2 | c2 | c2
    · exact Fin.ext (c1.2.1.trans c2.2.1.symm)
    · omega
    · omega
    · omega
    · exact Fin.ext ((thinBox_div_h ha_h c1.2.2.1 c1.2.2.2.1).symm.trans
        (thinBox_div_h ha_h c2.2.2.1 c2.2.2.2.1))
    · exfalso; nlinarith
    · omega
    · exfalso; nlinarith
    · exact Fin.ext (by omega)
  · intro j i₁ i₂ s h₁ h₂
    rcases thinBoxSudoku_eq_some h₁ with c1 | c1 | c1 <;>
      rcases thinBoxSudoku_eq_some h₂ with c2 | c2 | c2
    · exact Fin.ext (by omega)
    · omega
    · exfalso; nlinarith
    · omega
    · exact Fin.ext (by omega)
    · exfalso; nlinarith
    · exfalso; nlinarith
    · exfalso; nlinarith
    · have heq := Nat.eq_of_mul_eq_mul_right (show 0 < w by omega)
        (show (a - w - (i₁.1 - a)) * w = (a - w - (i₂.1 - a)) * w by omega)
      exact Fin.ext (by omega)
  · intro i₁ j₁ i₂ j₂ s hbox h₁ h₂
    have hrc := sudokuBox_eq_iff.mp hbox
    have hr : i₁.1 / h = i₂.1 / h := by simpa using congrArg Fin.val hrc.1
    have hc : j₁.1 / w = j₂.1 / w := by simpa using congrArg Fin.val hrc.2
    rcases thinBoxSudoku_eq_some h₁ with c1 | c1 | c1 <;>
      rcases thinBoxSudoku_eq_some h₂ with c2 | c2 | c2
    · exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    · omega
    · omega
    · omega
    · rw [thinBox_div_h ha_h c1.2.2.1 c1.2.2.2.1, thinBox_div_h ha_h c2.2.2.1 c2.2.2.2.1] at hr
      have hmul : j₁.1 * h = j₂.1 * h := congrArg (· * h) hr
      exact ⟨Fin.ext (by omega), Fin.ext hr⟩
    · rw [thinBox_div_h ha_h c1.2.2.1 c1.2.2.2.1, Nat.div_eq_of_lt (by omega)] at hr; omega
    · omega
    · rw [Nat.div_eq_of_lt (by omega), thinBox_div_h ha_h c2.2.2.1 c2.2.2.2.1] at hr; omega
    · set s₀ := s.1 - a
      have hj1 : j₁.1 = w * (1 + (a - w - (i₁.1 - a))) + s₀ := by
        have := c1.2.2.2.2; rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm w]; omega
      have hj2 : j₂.1 = w * (1 + (a - w - (i₂.1 - a))) + s₀ := by
        have := c2.2.2.2.2; rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm w]; omega
      rw [hj1, hj2, Nat.add_comm (w * _), Nat.add_comm (w * _),
        Nat.add_mul_div_left _ _ (by omega), Nat.add_mul_div_left _ _ (by omega)] at hc
      have hi : i₁.1 = i₂.1 := by omega
      exact ⟨Fin.ext hi, Fin.ext (by rw [hj1, hj2, hi])⟩

private lemma thinBoxSudoku_row_le {h w a : ℕ} (hw : 2 ≤ w) (hwa : w ≤ a) (h2aw : 2 * a - w < h)
    (i : Fin (h * w)) : (filledColsInRow (thinBoxSudoku h w a) i).card ≤ a := by
  have ha_h : a < h := by omega
  refine card_le_of_inj_nat (n := a)
    (fun j ↦ if a ≤ i.1 ∧ i.1 ≤ 2 * a - w then j.1 - (w + (a - w - (i.1 - a)) * w) else 0)
    (fun j hj ↦ by
      obtain ⟨_, hs⟩ := mem_filledColsInRow_iff_exists.mp hj
      rcases thinBoxSudoku_eq_some hs with c | c | c <;> split_ifs <;> omega)
    fun j₁ hj₁ j₂ hj₂ heq ↦ by
      obtain ⟨_, hs₁⟩ := mem_filledColsInRow_iff_exists.mp hj₁
      obtain ⟨_, hs₂⟩ := mem_filledColsInRow_iff_exists.mp hj₂
      rcases thinBoxSudoku_eq_some hs₁ with c1 | c1 | c1 <;>
        rcases thinBoxSudoku_eq_some hs₂ with c2 | c2 | c2
      · exact Fin.ext (c1.2.1.trans c2.2.1.symm)
      · exfalso; nlinarith
      · exfalso; omega
      · exfalso; nlinarith
      · exact Fin.ext ((thinBox_div_h ha_h c1.2.2.1 c1.2.2.2.1).symm.trans
          (thinBox_div_h ha_h c2.2.2.1 c2.2.2.2.1))
      · exfalso; nlinarith
      · exfalso; omega
      · exfalso; nlinarith
      · simp only [c1.1, c1.2.1, and_self, ↓reduceIte] at heq; exact Fin.ext (by omega)

private lemma thinBoxSudoku_col_le {h w a : ℕ} (hw : 2 ≤ w) (hwa : w ≤ a)
    (j : Fin (h * w)) : (filledRowsInCol (thinBoxSudoku h w a) j).card ≤ a := by
  refine card_le_of_inj_nat (n := a)
    (fun i ↦ if j.1 = 0 then i.1 else if j.1 < w then i.1 - j.1 * h else i.1 - a)
    (fun i hi ↦ by
      obtain ⟨_, hs⟩ := mem_filledRowsInCol_iff_exists.mp hi
      rcases thinBoxSudoku_eq_some hs with c | c | c <;> split_ifs <;> omega)
    fun i₁ hi₁ i₂ hi₂ heq ↦ by
      obtain ⟨_, hs₁⟩ := mem_filledRowsInCol_iff_exists.mp hi₁
      obtain ⟨_, hs₂⟩ := mem_filledRowsInCol_iff_exists.mp hi₂
      rcases thinBoxSudoku_eq_some hs₁ with c1 | c1 | c1 <;>
        rcases thinBoxSudoku_eq_some hs₂ with c2 | c2 | c2 <;>
        split_ifs at heq <;> exact Fin.ext (by omega)

private lemma thinBoxSudoku_sym_le {h w a : ℕ} (hw : 2 ≤ w) (hwa : w ≤ a)
    (k : Fin (h * w)) : symFilledCount (thinBoxSudoku h w a) k ≤ a := by
  rw [symFilledCount_def]
  refine card_le_of_inj_nat (n := a)
    (fun p : Fin (h * w) × Fin (h * w) ↦
      if p.2.1 = 0 then 0 else if p.2.1 < w then p.2.1 - 1 else (w - 1) + (p.1.1 - a))
    (fun p hp ↦ by
      rcases thinBoxSudoku_eq_some (Finset.mem_filter.mp hp).2 with c | c | c <;>
        split_ifs <;> omega)
    fun p₁ hp₁ p₂ hp₂ heq ↦ by
      have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
      rcases thinBoxSudoku_eq_some h1 with c1 | c1 | c1 <;>
        rcases thinBoxSudoku_eq_some h2 with c2 | c2 | c2
      all_goals try omega
      · exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · simp only [show p₁.2.1 ≠ 0 by omega, show p₂.2.1 ≠ 0 by omega,
          c1.2.1, c2.2.1, ↓reduceIte] at heq
        have hj : p₁.2.1 = p₂.2.1 := by omega
        have hmul : p₁.2.1 * h = p₂.2.1 * h := congrArg (· * h) hj
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext hj)
      · simp only [show p₁.2.1 ≠ 0 by omega, show p₂.2.1 ≠ 0 by omega,
          c1.2.1, show ¬ p₂.2.1 < w by omega, ↓reduceIte] at heq; omega
      · simp only [show p₁.2.1 ≠ 0 by omega, show p₂.2.1 ≠ 0 by omega,
          c2.2.1, show ¬ p₁.2.1 < w by omega, ↓reduceIte] at heq; omega
      · simp only [show p₁.2.1 ≠ 0 by omega, show p₂.2.1 ≠ 0 by omega,
          show ¬ p₁.2.1 < w by omega, show ¬ p₂.2.1 < w by omega, ↓reduceIte] at heq
        have hi : p₁.1.1 = p₂.1.1 := by omega
        have hsh : (a - w - (p₁.1.1 - a)) * w = (a - w - (p₂.1.1 - a)) * w := by rw [hi]
        exact Prod.ext (Fin.ext hi) (Fin.ext (by omega))

private lemma thinBoxSudoku_box_le {h w a : ℕ} (hw : 2 ≤ w) (ha_h : a < h)
    (hPS : IsPartialSudoku (thinBoxSudoku h w a)) (ℓ : Fin (h * w)) :
    (filledCellsInBox (thinBoxSudoku h w a) ℓ).card ≤ a := by
  refine card_le_of_inj_nat (n := a)
    (fun p ↦ match thinBoxSudoku h w a p.1 p.2 with
      | some s => if s.1 < a then s.1 else s.1 - a
      | none => 0)
    (fun p hp ↦ by
      obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp (mem_filledCellsInBox_iff.mp hp).2
      rw [hs]; dsimp only; rcases thinBoxSudoku_eq_some hs with c | c | c <;> split_ifs <;> omega)
    fun p₁ hp₁ p₂ hp₂ heq ↦ by
      have hm1 := mem_filledCellsInBox_iff.mp hp₁; have hm2 := mem_filledCellsInBox_iff.mp hp₂
      obtain ⟨s₁, hs₁⟩ := Option.ne_none_iff_exists'.mp hm1.2
      obtain ⟨s₂, hs₂⟩ := Option.ne_none_iff_exists'.mp hm2.2
      rw [hs₁, hs₂] at heq; dsimp only at heq
      have hrc := sudokuBox_eq_iff.mp (hm1.1.trans hm2.1.symm)
      have hr : p₁.1.1 / h = p₂.1.1 / h := by simpa using congrArg Fin.val hrc.1
      have hc : p₁.2.1 / w = p₂.2.1 / w := by simpa using congrArg Fin.val hrc.2
      have hsame : s₁ = s₂ := by
        rcases thinBoxSudoku_eq_some hs₁ with c1 | c1 | c1 <;>
          rcases thinBoxSudoku_eq_some hs₂ with c2 | c2 | c2
        · simp only [show s₁.1 < a by omega, show s₂.1 < a by omega, ↓reduceIte] at heq
          exact Fin.ext heq
        · rw [Nat.div_eq_of_lt (by omega), thinBox_div_h ha_h c2.2.2.1 c2.2.2.2.1] at hr; omega
        · have h0 : p₁.2.1 / w = 0 := by rw [c1.2.1]; simp
          have h1 : 1 ≤ p₂.2.1 / w := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
          omega
        · rw [thinBox_div_h ha_h c1.2.2.1 c1.2.2.2.1, Nat.div_eq_of_lt (by omega)] at hr; omega
        · simp only [show ¬ s₁.1 < a by omega, show ¬ s₂.1 < a by omega, ↓reduceIte] at heq
          exact Fin.ext (by omega)
        · simp only [show ¬ s₁.1 < a by omega, show ¬ s₂.1 < a by omega, ↓reduceIte] at heq
          exact Fin.ext (by omega)
        · have h1 : 1 ≤ p₁.2.1 / w := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
          have h0 : p₂.2.1 / w = 0 := by rw [c2.2.1]; simp
          omega
        · simp only [show ¬ s₁.1 < a by omega, show ¬ s₂.1 < a by omega, ↓reduceIte] at heq
          exact Fin.ext (by omega)
        · simp only [show ¬ s₁.1 < a by omega, show ¬ s₂.1 < a by omega, ↓reduceIte] at heq
          exact Fin.ext (by omega)
      subst hsame
      have hij := (isPartialSudoku_iff.mp hPS).2 p₁.1 p₁.2 p₂.1 p₂.2 s₁
        (hm1.1.trans hm2.1.symm) hs₁ hs₂
      exact Prod.ext hij.1 hij.2

private lemma thinBoxSudoku_counts {h w a : ℕ} (hw : 2 ≤ w) (hwa : w ≤ a) (h2aw : 2 * a - w < h) :
    let S := thinBoxSudoku h w a
    (∀ i, (filledColsInRow S i).card ≤ a) ∧ (∀ j, (filledRowsInCol S j).card ≤ a) ∧
    (∀ k, symFilledCount S k ≤ a) ∧ (∀ ℓ, (filledCellsInBox S ℓ).card ≤ a) := by
  have ha_h : a < h := by omega
  have hPS := thinBoxSudoku_isPartialSudoku hw hwa h2aw
  exact ⟨thinBoxSudoku_row_le hw hwa h2aw, thinBoxSudoku_col_le hw hwa,
    thinBoxSudoku_sym_le hw hwa, thinBoxSudoku_box_le hw ha_h hPS⟩

private lemma thinBoxSudoku_no_frac {h w a : ℕ} (hw : 2 ≤ w) (hwa : w ≤ a)
    (h3a : h + w ≤ 3 * a) (h2aw : 2 * a - w < h) (h2a_hw : 2 * a ≤ h * w)
    (hcol_max : w + (a - w) * w + a ≤ h * w) :
    ¬ HasFractionalSudokuCompletion (thinBoxSudoku h w a) := by
  intro hF; obtain ⟨f, hf⟩ := hasFractionalSudokuCompletion_iff.mp hF
  rcases isFractionalSudokuCompletion_iff.mp hf with ⟨hbnd, hpre, hcol, hrow, hcell, hbox⟩
  have hh0 : 0 < h := by omega
  have hw0 : 0 < w := by omega
  let Aset : Finset (Fin (h * w)) := Finset.univ.filter (fun k ↦ a ≤ k.1 ∧ k.1 < 2 * a)
  let Rset : Finset (Fin (h * w)) := Finset.univ.filter (fun i ↦ 2 * a - w < i.1 ∧ i.1 < h)
  let b₀ : Fin (h * w) := ⟨0, Nat.mul_pos hh0 hw0⟩
  let j0 : Fin (h * w) := ⟨0, Nat.mul_pos hh0 hw0⟩
  have hAcard : Aset.card = a := by
    refine (Finset.card_bij (s := Aset) (t := (Finset.univ : Finset (Fin a)))
      (fun k hk ↦ (⟨k.1 - a, by have := (Finset.mem_filter.mp hk).2; omega⟩ : Fin a))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by
        have h1 := (Finset.mem_filter.mp hk₁).2; have h2 := (Finset.mem_filter.mp hk₂).2
        have := congrArg Fin.val heq; dsimp at this; exact Fin.ext (by omega))
      (fun u _ ↦ ⟨⟨a + u.1, by have := u.2; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := u.2; omega⟩,
        Fin.ext (by dsimp; omega)⟩)).trans (by simp)
  have hRcard : Rset.card < a := by
    have hle := card_le_of_inj_nat (s := Rset) (n := h - (2 * a - w + 1))
      (fun i ↦ i.1 - (2 * a - w + 1))
      (fun i hi ↦ by have := (Finset.mem_filter.mp hi).2; omega)
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by
        have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
        exact Fin.ext (by omega))
    omega
  have hsum1 : ∀ k ∈ Aset, ∑ i ∈ Rset, f i j0 k = 1 := by
    intro k hk; have hk' := (Finset.mem_filter.mp hk).2
    have hfilt : ∑ p ∈ boxCells b₀, f p.1 p.2 k =
        ∑ p ∈ (boxCells b₀).filter (fun p ↦ p.1 ∈ Rset ∧ p.2 = j0), f p.1 p.2 k := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun ⟨i, j⟩ hp hnot ↦ ?_
      obtain ⟨hi, hj⟩ := (mem_boxCells_zero_iff hh0 hw0).mp hp
      change i.1 < h at hi; change j.1 < w at hj
      by_cases hj0 : j = j0
      · subst hj0
        have hi_le : i.1 ≤ 2 * a - w := by
          by_contra hgt; exact hnot (Finset.mem_filter.mpr
            ⟨hp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, hi⟩, rfl⟩)
        by_cases hia : i.1 < a
        · have hSa : thinBoxSudoku h w a i j0 = some ⟨i.1, i.2⟩ := by
            unfold thinBoxSudoku; rw [ite_eq_left ⟨hia, rfl⟩]
          exact eq_zero_of_sum_eq_one (fun k' _ ↦ (hbnd i j0 k').1) (hcell i j0)
            (Finset.mem_univ ⟨i.1, i.2⟩) (hpre i j0 _ hSa) (Finset.mem_univ k)
            (fun hEq ↦ by have := congrArg Fin.val hEq; dsimp at this; omega)
        · let j' : Fin (h * w) := ⟨w + (a - w - (i.1 - a)) * w + (k.1 - a), by
            have := Nat.mul_le_mul_right w (Nat.sub_le (a - w) (i.1 - a)); omega⟩
          have hSc : thinBoxSudoku h w a i j' = some k := by
            unfold thinBoxSudoku; split_ifs with c1 c2 c3
            · exfalso; dsimp [j'] at c1; omega
            · exfalso; dsimp [j'] at c2; omega
            · exact congrArg some (Fin.ext (by dsimp [j']; omega))
            · exfalso; exact c3 ⟨by omega, hi_le, by dsimp [j']; omega,
                by dsimp [j']; omega, by dsimp [j']; omega⟩
          exact eq_zero_of_sum_eq_one (fun c _ ↦ (hbnd i c k).1) (hrow i k)
            (Finset.mem_univ j') (hpre i j' k hSc) (Finset.mem_univ j0)
            (fun hEq ↦ by have := congrArg Fin.val hEq; dsimp [j', j0] at this; omega)
      · have hj1 : 1 ≤ j.1 := by by_contra h0; exact hj0 (Fin.ext (by dsimp [j0]; omega))
        have hj' : j.1 ≤ w - 1 := by omega
        have hlt_i' : j.1 * h + (k.1 - a) < h * w := by
          have hka : k.1 - a < h := by omega
          have : (w - 1) * h + h = h * w := by zify [show 1 ≤ w by omega]; ring
          nlinarith
        let i' : Fin (h * w) := ⟨j.1 * h + (k.1 - a), hlt_i'⟩
        have hSb : thinBoxSudoku h w a i' j = some k := by
          unfold thinBoxSudoku
          rw [ite_eq_right (by omega),
            dite_eq_left ⟨hj1, hj, by dsimp [i']; omega, by dsimp [i']; omega,
              by dsimp [i']; omega⟩]
          exact congrArg some (Fin.ext (by dsimp [i']; omega))
        exact eq_zero_of_sum_eq_one (fun r _ ↦ (hbnd r j k).1) (hcol j k)
          (Finset.mem_univ i') (hpre i' j k hSb) (Finset.mem_univ i)
          (fun hEq ↦ by have := congrArg Fin.val hEq; dsimp [i'] at this; nlinarith)
    have hbij : ∑ p ∈ (boxCells b₀).filter (fun p ↦ p.1 ∈ Rset ∧ p.2 = j0), f p.1 p.2 k =
        ∑ i ∈ Rset, f i j0 k := Finset.sum_bij (fun p _ ↦ p.1)
      (fun p hp ↦ (Finset.mem_filter.mp hp).2.1)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ Prod.ext heq
        ((Finset.mem_filter.mp hp₁).2.2.trans (Finset.mem_filter.mp hp₂).2.2.symm))
      (fun i hi ↦ ⟨(i, j0), Finset.mem_filter.mpr
        ⟨(mem_boxCells_zero_iff hh0 hw0).mpr ⟨(Finset.mem_filter.mp hi).2.2, hw0⟩, hi, rfl⟩, rfl⟩)
      (fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2.2])
    linarith [hbox b₀ k]
  have hcalc : (a : ℝ) ≤ (Rset.card : ℝ) := calc
    (a : ℝ) = ∑ _k ∈ Aset, (1 : ℝ) := by simp [hAcard]
    _ = ∑ k ∈ Aset, ∑ i ∈ Rset, f i j0 k := Finset.sum_congr rfl fun k hk ↦ (hsum1 k hk).symm
    _ = ∑ i ∈ Rset, ∑ k ∈ Aset, f i j0 k := Finset.sum_comm
    _ ≤ ∑ i ∈ Rset, ∑ k : Fin (h * w), f i j0 k :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun k _ _ ↦ (hbnd i j0 k).1
    _ = (Rset.card : ℝ) := by simp [hcell]
  have : a ≤ Rset.card := by exact_mod_cast hcalc
  omega

/-- Proposition 6.1 (`prop:dh-thin`): for every integer `w ≥ 2` and every `ε > 1 / (3 * w)`,
there exists `h ≥ 2` and a partial Sudoku `S` of type `(h, w)` admitting no fractional (hence no
exact) completion in which every row, column, symbol, and box is used at most `ε * (h * w)`
times. -/
theorem exists_partialSudoku_thinBox_no_completion {w : ℕ} (hw : 2 ≤ w) {ε : ℝ}
    (hε : 1 / (3 * (w : ℝ)) < ε) :
    ∃ (h : ℕ) (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))),
      2 ≤ h ∧ IsPartialSudoku S ∧ ¬ HasFractionalSudokuCompletion S ∧
      ¬ HasSudokuCompletion S ∧
      (∀ i, ((filledColsInRow S i).card : ℝ) ≤ ε * (h * w : ℕ)) ∧
      (∀ j, ((filledRowsInCol S j).card : ℝ) ≤ ε * (h * w : ℕ)) ∧
      (∀ k, (symFilledCount S k : ℝ) ≤ ε * (h * w : ℕ)) ∧
      (∀ ℓ, ((filledCellsInBox S ℓ).card : ℝ) ≤ ε * (h * w : ℕ)) := by
  have hden : (0 : ℝ) < 3 * ε * (w : ℝ) - 1 := by
    have := (div_lt_iff₀ (show (0 : ℝ) < 3 * (w : ℝ) by positivity)).mp hε; linarith
  obtain ⟨N, hN⟩ := exists_nat_ge (((w : ℝ) + 2) / (3 * ε * (w : ℝ) - 1))
  let h : ℕ := max (3 * w) N; let a : ℕ := (h + w + 2) / 3
  have hh3 : 3 * w ≤ h := le_max_left _ _
  have hwa : w ≤ a := by omega
  have h3a : h + w ≤ 3 * a := by omega
  have h2aw : 2 * a - w < h := by omega
  have h2a_hw : 2 * a ≤ h * w := by
    have : 2 * a < h + w := by omega
    nlinarith
  have hcol_max : w + (a - w) * w + a ≤ h * w := by
    have h3a_ub : 3 * a ≤ h + w + 2 := by omega
    have hZ : ((3 * (w + (a - w) * w + a) : ℕ) : ℤ) ≤ ((3 * (h * w) : ℕ) : ℤ) := by
      zify [hwa]
      have hh3Z : (3 : ℤ) * w ≤ h := by exact_mod_cast hh3
      have hwZ : (2 : ℤ) ≤ w := by exact_mod_cast hw
      have h3aZ : (3 : ℤ) * a ≤ h + w + 2 := by exact_mod_cast h3a_ub
      nlinarith
    have hnat : 3 * (w + (a - w) * w + a) ≤ 3 * (h * w) := by exact_mod_cast hZ
    omega
  have ha_eps : (a : ℝ) ≤ ε * (h * w : ℕ) := by
    have hreal : (3 : ℝ) * a ≤ (h : ℝ) + w + 2 := by
      exact_mod_cast (show 3 * a ≤ h + w + 2 by omega)
    have hmul : (w : ℝ) + 2 ≤ (3 * ε * (w : ℝ) - 1) * (h : ℝ) := by
      have hle : ((w : ℝ) + 2) / (3 * ε * (w : ℝ) - 1) ≤ (h : ℝ) :=
        hN.trans (Nat.cast_le.mpr (le_max_right (3 * w) N))
      linarith [(div_le_iff₀ hden).mp hle]
    push_cast; nlinarith
  obtain ⟨hrowC, hcolC, hsymC, hboxC⟩ := thinBoxSudoku_counts hw hwa h2aw
  have hnoFrac := thinBoxSudoku_no_frac hw hwa h3a h2aw h2a_hw hcol_max
  refine ⟨h, thinBoxSudoku h w a, by omega, thinBoxSudoku_isPartialSudoku hw hwa h2aw, hnoFrac,
    fun hC ↦ hnoFrac hC.hasFractionalSudokuCompletion,
    fun i ↦ (Nat.cast_le.mpr (hrowC i)).trans ha_eps,
    fun j ↦ (Nat.cast_le.mpr (hcolC j)).trans ha_eps,
    fun k ↦ (Nat.cast_le.mpr (hsymC k)).trans ha_eps,
    fun ℓ ↦ (Nat.cast_le.mpr (hboxC ℓ)).trans ha_eps⟩

end ThinBoxBarrier

/-! ### Section 3: Partial Latin rectangle extension lemma (`lem:extension`) -/

section LatinRectExtension

/-- An `m × n` partial Latin rectangle `P` is `ε`-dense when every row has at most `ε * n` filled
cells, every column has at most `ε * m` filled cells, and every symbol occurs at most `ε * m`
times. -/
def IsEpsDenseLatinRect {m n : ℕ} (ε : ℝ) (P : Fin m → Fin n → Option (Fin n)) : Prop :=
  (∀ i, ((filledColsInRow P i).card : ℝ) ≤ ε * (n : ℕ)) ∧
  (∀ j, ((filledRowsInCol P j).card : ℝ) ≤ ε * (m : ℕ)) ∧
  (∀ k, ((Finset.univ.filter (fun rc : Fin m × Fin n ↦ P rc.1 rc.2 = some k)).card : ℝ) ≤
    ε * (m : ℕ))

@[grind =]
lemma isEpsDenseLatinRect_iff {m n : ℕ} {ε : ℝ} {P : Fin m → Fin n → Option (Fin n)} :
    IsEpsDenseLatinRect ε P ↔
      (∀ i, ((filledColsInRow P i).card : ℝ) ≤ ε * (n : ℕ)) ∧
      (∀ j, ((filledRowsInCol P j).card : ℝ) ≤ ε * (m : ℕ)) ∧
      (∀ k, ((Finset.univ.filter (fun rc : Fin m × Fin n ↦ P rc.1 rc.2 = some k)).card : ℝ) ≤
        ε * (m : ℕ)) := by rfl

private lemma exists_subset_card_min_weight {α : Type*} [DecidableEq α]
    (E : Finset α) (w : α → ℕ) :
    ∀ {K : ℕ}, K ≤ E.card → ∃ B ⊆ E, B.card = K ∧ ∀ x ∈ B, ∀ y ∈ E \ B, w x ≤ w y
  | 0, _ =>
      ⟨∅, Finset.empty_subset _, Finset.card_empty, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | K + 1, hK => by
    obtain ⟨B, hBE, hBcard, hBmin⟩ := exists_subset_card_min_weight E w (Nat.le_of_succ_le hK)
    have hne : (E \ B).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hBE]; omega
    obtain ⟨z, hz, hzmin⟩ := Finset.exists_min_image (E \ B) w hne
    refine ⟨insert z B, Finset.insert_subset (Finset.mem_sdiff.mp hz).1 hBE,
      by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hz).2, hBcard], fun x hx y hy ↦ ?_⟩
    have hy' : y ∈ E \ B := Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp hy).1, fun h ↦ (Finset.mem_sdiff.mp hy).2 (Finset.mem_insert_of_mem h)⟩
    rcases Finset.mem_insert.mp hx with rfl | hxB
    · exact hzmin y hy'
    · exact hBmin x hxB y hy'

private lemma row_degree_contradiction {m n r d : ℕ} (hr : 1 ≤ r) (hrm : 3 * r + 1 ≤ m)
    (hmn : m ≤ n) (hmd : 3 * r * n + 1 ≤ m * d) : r * n < d + (m - 2 * r + 1) * (d - 1) := by
  have hd1 : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    subst hd0
    nlinarith
  have h1 : m * (r * n) < m * (d + (m - 2 * r + 1) * (d - 1)) := by
    have hu : 2 * r ≤ m := by omega
    zify [hd1, hu]
    have hmdZ : (3 : ℤ) * r * n + 1 ≤ m * d := by exact_mod_cast hmd
    have hmnZ : (m : ℤ) ≤ n := by exact_mod_cast hmn
    have hrZ : (1 : ℤ) ≤ r := by exact_mod_cast hr
    have hrmZ : (3 : ℤ) * r + 1 ≤ m := by exact_mod_cast hrm
    have hstep1 := mul_le_mul_of_nonneg_left hmdZ (show (0 : ℤ) ≤ m - 2 * r + 2 by omega)
    have hstep2 := mul_le_mul_of_nonneg_left hmnZ (show (0 : ℤ) ≤ (2 * m - 6 * r + 6) * r by
      nlinarith)
    have hcore : (0 : ℤ) ≤ (m - 3 * r - 1) * (2 * r - 1) + 7 * (r - 1) + 5 := by nlinarith
    nlinarith
  exact Nat.lt_of_mul_lt_mul_left h1

private lemma col_card_le_add {m n : ℕ} {P Q : Fin m → Fin n → Option (Fin n)}
    {A : Fin n → Finset (Fin n)} (hQ : IsPartialLatinSquare Q)
    (hadd : ∀ i j k, P i j = none → Q i j = some k → k ∈ A j) (j : Fin n) :
    (filledRowsInCol Q j).card ≤ (filledRowsInCol P j).card + (A j).card := by
  classical
  let addedJ := (filledRowsInCol Q j).filter (fun i ↦ P i j = none)
  have hsub : filledRowsInCol Q j ⊆ filledRowsInCol P j ∪ addedJ := fun i hi ↦ by
    by_cases hPn : P i j = none
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, hPn⟩)
    · exact Finset.mem_union_left _ (mem_filledRowsInCol_iff.mpr hPn)
  have hadd_le : addedJ.card ≤ (A j).card := Finset.card_le_card_of_injOn
    (fun i ↦ match Q i j with | some k => k | none => j)
    (fun i hi ↦ by
      have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hi)
      obtain ⟨k, hk⟩ := mem_filledRowsInCol_iff_exists.mp h1.1
      dsimp only; rw [hk]; exact Finset.mem_coe.mpr (hadd i j k h1.2 hk))
    fun i₁ hi₁ i₂ hi₂ heq ↦ by
      obtain ⟨k₁, hk₁⟩ := mem_filledRowsInCol_iff_exists.mp
        (Finset.mem_filter.mp (Finset.mem_coe.mp hi₁)).1
      obtain ⟨k₂, hk₂⟩ := mem_filledRowsInCol_iff_exists.mp
        (Finset.mem_filter.mp (Finset.mem_coe.mp hi₂)).1
      dsimp only at heq; rw [hk₁, hk₂] at heq; dsimp only at heq
      exact (isPartialLatinSquare_iff.mp hQ).2 j i₁ i₂ k₁ hk₁ (heq ▸ hk₂)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left hadd_le _))

private lemma extension_col_hall {m n p q K t : ℕ}
    {P Q : Fin m → Fin n → Option (Fin n)} {A : Fin n → Finset (Fin n)}
    (hQ : IsPartialLatinSquare Q) (hPQ : PartialRefines P Q)
    (hadded : ∀ i (j : Fin n) k, P i j = none → Q i j = some k → j.1 < t ∧ k ∈ A j)
    (hPsym_p : ∀ k, (Finset.univ.filter (fun rc : Fin m × Fin n ↦ P rc.1 rc.2 = some k)).card ≤ p)
    (hAcol_q : ∀ j, (A j).card ≤ q)
    (hAsym_q : ∀ k, ((Finset.univ : Finset (Fin n)).filter (fun j ↦ k ∈ A j)).card ≤ q)
    (hq_pos : 1 ≤ q) {j₀ : Fin n} (hj₀ : j₀.1 = t) {B : Finset (Fin m)} (hBcard : B.card = K)
    (hK : p + 2 * q - 1 ≤ K) :
    ∃ f : {k // k ∈ (A j₀).filter (fun k ↦ ∀ i, P i j₀ ≠ some k)} → Fin m,
      Function.Injective f ∧ ∀ k, f k ∈ B ∧ ∀ j, Q (f k) j ≠ some k.1 := by
  classical
  let A' : Finset (Fin n) := (A j₀).filter (fun k ↦ ∀ i, P i j₀ ≠ some k)
  let tHall : {k // k ∈ A'} → Finset (Fin m) :=
    fun k ↦ B.filter (fun i ↦ ∀ j, Q i j ≠ some k.1)
  have hdeg : ∀ k : {k // k ∈ A'}, q ≤ (tHall k).card := by
    intro ⟨k, hk⟩; have hkA : k ∈ A j₀ := (Finset.mem_filter.mp hk).1
    let badP := B.filter (fun i ↦ ∃ j, P i j = some k)
    let badAdd := B.filter (fun i ↦ ∃ j, P i j = none ∧ Q i j = some k)
    have hbadP : badP.card ≤ p := le_trans (Finset.card_le_card_of_injOn
      (fun i ↦ if h : ∃ j, P i j = some k then (i, h.choose) else (i, j₀))
      (fun i hi ↦ by
        have hex := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
        simp only [hex, ↓reduceDIte, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
          true_and]; exact hex.choose_spec)
      fun i₁ hi₁ i₂ hi₂ heq ↦ by
        have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hi₁)).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hi₂)).2
        simp only [h1, h2, ↓reduceDIte] at heq; exact (Prod.mk.inj heq).1) (hPsym_p k)
    have hbadAdd : badAdd.card ≤ q - 1 := by
      let Ssym := ((Finset.univ : Finset (Fin n)).filter (fun j ↦ k ∈ A j)).erase j₀
      have hSsym : Ssym.card ≤ q - 1 := by
        dsimp only [Ssym]
        have hj₀_mem : j₀ ∈ (Finset.univ : Finset (Fin n)).filter (fun j ↦ k ∈ A j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hkA⟩
        rw [Finset.card_erase_of_mem hj₀_mem]
        exact Nat.sub_le_sub_right (hAsym_q k) 1
      refine le_trans (Finset.card_le_card_of_injOn
        (fun i ↦ if h : ∃ j, P i j = none ∧ Q i j = some k then h.choose else j₀)
        (fun i hi ↦ by
          have hex := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
          simp only [hex, ↓reduceDIte, Finset.mem_coe]
          have ha := hadded i hex.choose k hex.choose_spec.1 hex.choose_spec.2
          exact Finset.mem_erase.mpr ⟨fun hEq ↦ by
            have := congrArg Fin.val hEq; omega,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.2⟩⟩)
        fun i₁ hi₁ i₂ hi₂ heq ↦ by
          have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hi₁)).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hi₂)).2
          simp only [h1, h2, ↓reduceDIte] at heq
          exact (isPartialLatinSquare_iff.mp hQ).2 _ i₁ i₂ k h1.choose_spec.2
            (heq ▸ h2.choose_spec.2)) hSsym
    have hsub : B ⊆ tHall ⟨k, hk⟩ ∪ badP ∪ badAdd := fun i hiB ↦ by
      by_cases hok : ∀ j, Q i j ≠ some k
      · exact Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiB, hok⟩))
      · push Not at hok; obtain ⟨j, hj⟩ := hok
        cases hPij : P i j with
        | none => exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hiB, j, hPij, hj⟩)
        | some s =>
          have hs : s = k := Option.some.inj
            ((partialRefines_iff.mp hPQ i j s hPij).symm.trans hj)
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hiB, j, hs ▸ hPij⟩))
    have hle := (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    rw [hBcard] at hle; omega
  have hhall : ∀ s : Finset {k // k ∈ A'}, s.card ≤ (s.biUnion tHall).card := fun s ↦ by
    rcases s.eq_empty_or_nonempty with rfl | ⟨k, hk⟩
    · simp
    · calc s.card ≤ A'.card := by
            simpa [Fintype.card_coe] using Finset.card_le_card (Finset.subset_univ s)
        _ ≤ (A j₀).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ ≤ q := hAcol_q j₀
        _ ≤ (tHall k).card := hdeg k
        _ ≤ (s.biUnion tHall).card :=
            Finset.card_le_card (Finset.subset_biUnion_of_mem tHall hk)
  obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective tHall).mp hhall
  exact ⟨f, hfinj, fun k ↦ Finset.mem_filter.mp (hft k)⟩

private lemma extension_col_row_bound {m n p q K : ℕ} {ε δ : ℝ}
    {P Q Q' : Fin m → Fin n → Option (Fin n)} {A : Fin n → Finset (Fin n)}
    (hmn : m ≤ n) (h3pq : 3 * (p + q) + 1 ≤ m)
    (hp_le : (p : ℝ) ≤ ε * (m : ℕ)) (hq_pos : 1 ≤ q) (hq_lt : (q : ℝ) < δ * (m : ℕ))
    (hPcol_p : ∀ j, (filledRowsInCol P j).card ≤ p) (hAcol_q : ∀ j, (A j).card ≤ q)
    {j₀ : Fin n} {E B : Finset (Fin m)} (hBE : B ⊆ E) (hBcard : B.card = K)
    (hEcard : E.card = m - (filledRowsInCol P j₀).card) (hK : K = p + 2 * q - 1)
    (hBmin : ∀ x ∈ B, ∀ y ∈ E \ B, (filledColsInRow Q x).card ≤ (filledColsInRow Q y).card)
    (hQQ' : PartialRefines Q Q') (hQ'_pl : IsPartialLatinSquare Q')
    (hQ'_added : ∀ i (j : Fin n) k, P i j = none → Q' i j = some k → k ∈ A j)
    (hQrow : ∀ i, ((filledColsInRow Q i).card : ℝ) ≤ 3 * (δ + ε) * (n : ℕ))
    (hstep : ∀ r, (r ∈ B ∧ Q r j₀ = none ∧
        filledColsInRow Q' r = insert j₀ (filledColsInRow Q r)) ∨
      filledColsInRow Q' r = filledColsInRow Q r) :
    ∀ r, ((filledColsInRow Q' r).card : ℝ) ≤ 3 * (δ + ε) * (n : ℕ) := by
  intro r
  rcases hstep r with ⟨hrB, hQn, hrow_eq⟩ | hrow_eq
  · have hd_eq : (filledColsInRow Q' r).card = (filledColsInRow Q r).card + 1 := by
      rw [hrow_eq, Finset.card_insert_of_notMem (by rw [mem_filledColsInRow_iff]; simp [hQn])]
    by_contra hgt; push Not at hgt
    set d := (filledColsInRow Q' r).card
    have hmd : 3 * (p + q) * n + 1 ≤ m * d := by
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hpq_lt : (p + q : ℝ) < (δ + ε) * m := by linarith only [hp_le, hq_lt]
      have h1 : (3 : ℝ) * (p + q) * n < 3 * ((δ + ε) * m) * n := by
        nlinarith only [hpq_lt, hn_pos]
      have h2 : 3 * ((δ + ε) * m) * n < m * d := by nlinarith only [hgt, hm_pos]
      have hnat : 3 * (p + q) * n < m * d := by exact_mod_cast h1.trans h2
      omega
    have htot_ub : ∑ i : Fin m, (filledColsInRow Q' i).card ≤ (p + q) * n := by
      have hsum_eq : ∑ i : Fin m, (filledColsInRow Q' i).card =
          ∑ j : Fin n, (filledRowsInCol Q' j).card := by
        simp_rw [filledColsInRow_def, filledRowsInCol_def, Finset.card_filter]
        exact Finset.sum_comm
      rw [hsum_eq]
      calc ∑ j : Fin n, (filledRowsInCol Q' j).card
        _ ≤ ∑ _j : Fin n, (p + q) := Finset.sum_le_sum fun j _ ↦
            (col_card_le_add hQ'_pl hQ'_added j).trans (Nat.add_le_add (hPcol_p j) (hAcol_q j))
        _ = (p + q) * n := by simp [Nat.mul_comm]
    have htot_lb : d + (m - 2 * (p + q) + 1) * (d - 1) ≤
        ∑ i : Fin m, (filledColsInRow Q' i).card := by
      have h1 := Finset.sum_le_sum_of_subset (Finset.subset_univ (insert r (E \ B)))
        (f := fun i ↦ (filledColsInRow Q' i).card)
      rw [Finset.sum_insert (fun h ↦ (Finset.mem_sdiff.mp h).2 hrB)] at h1
      have h2 : ∑ y ∈ E \ B, (d - 1) ≤ ∑ y ∈ E \ B, (filledColsInRow Q' y).card :=
        Finset.sum_le_sum fun y hy ↦ by
          have hmin := hBmin r hrB y hy
          have hmono : (filledColsInRow Q y).card ≤ (filledColsInRow Q' y).card :=
            Finset.card_le_card fun j hj ↦ by
              obtain ⟨s, hs⟩ := mem_filledColsInRow_iff_exists.mp hj
              exact mem_filledColsInRow_iff_exists.mpr ⟨s, partialRefines_iff.mp hQQ' y j s hs⟩
          omega
      rw [Finset.sum_const, smul_eq_mul, Finset.card_sdiff_of_subset hBE, hBcard] at h2
      have h3 := Nat.mul_le_mul_right (d - 1)
        (show m - 2 * (p + q) + 1 ≤ E.card - K by have := hPcol_p j₀; omega)
      omega
    have hcon := row_degree_contradiction (show 1 ≤ p + q by omega) h3pq hmn hmd
    omega
  · rw [hrow_eq]; exact hQrow r

private lemma extension_col_step {m n p q K : ℕ} {ε δ : ℝ}
    {P : Fin m → Fin n → Option (Fin n)} {A : Fin n → Finset (Fin n)}
    (hmn : m ≤ n) (h3pq : 3 * (p + q) + 1 ≤ m)
    (hp_le : (p : ℝ) ≤ ε * (m : ℕ)) (hq_pos : 1 ≤ q) (hq_lt : (q : ℝ) < δ * (m : ℕ))
    (hPcol_p : ∀ j, (filledRowsInCol P j).card ≤ p)
    (hPsym_p : ∀ k, (Finset.univ.filter (fun rc : Fin m × Fin n ↦ P rc.1 rc.2 = some k)).card ≤ p)
    (hAcol_q : ∀ j, (A j).card ≤ q)
    (hAsym_q : ∀ k, ((Finset.univ : Finset (Fin n)).filter (fun j ↦ k ∈ A j)).card ≤ q)
    (hK : K = p + 2 * q - 1) {t : ℕ} (ht : t < n)
    {Q : Fin m → Fin n → Option (Fin n)} (hQ : IsPartialLatinSquare Q) (hPQ : PartialRefines P Q)
    (hunmod : ∀ i (j : Fin n), t ≤ j.1 → Q i j = P i j)
    (hcov : ∀ (j : Fin n), j.1 < t → ∀ k ∈ A j, ∃ i, Q i j = some k)
    (hadded : ∀ i (j : Fin n) k, P i j = none → Q i j = some k → j.1 < t ∧ k ∈ A j)
    (hQrow : ∀ i, ((filledColsInRow Q i).card : ℝ) ≤ 3 * (δ + ε) * (n : ℕ)) :
    ∃ Q' : Fin m → Fin n → Option (Fin n),
      IsPartialLatinSquare Q' ∧ PartialRefines P Q' ∧
      (∀ i (j : Fin n), t + 1 ≤ j.1 → Q' i j = P i j) ∧
      (∀ (j : Fin n), j.1 < t + 1 → ∀ k ∈ A j, ∃ i, Q' i j = some k) ∧
      (∀ i (j : Fin n) k, P i j = none → Q' i j = some k → j.1 < t + 1 ∧ k ∈ A j) ∧
      (∀ i, ((filledColsInRow Q' i).card : ℝ) ≤ 3 * (δ + ε) * (n : ℕ)) := by
  classical
  let j₀ : Fin n := ⟨t, ht⟩
  let A' : Finset (Fin n) := (A j₀).filter (fun k ↦ ∀ i, P i j₀ ≠ some k)
  let E : Finset (Fin m) := Finset.univ.filter (fun i ↦ P i j₀ = none)
  have hEcard : E.card = m - (filledRowsInCol P j₀).card := by
    have hdisj : Disjoint E (filledRowsInCol P j₀) := Finset.disjoint_left.mpr fun i h1 h2 ↦
      (mem_filledRowsInCol_iff.mp h2) (Finset.mem_filter.mp h1).2
    have hunion : E ∪ filledRowsInCol P j₀ = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_filledRowsInCol_iff, E]; exact iff_true_intro (em _)
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at hsum; omega
  obtain ⟨B, hBE, hBcard, hBmin⟩ := exists_subset_card_min_weight E
    (fun i ↦ (filledColsInRow Q i).card) (by have := hPcol_p j₀; omega : K ≤ E.card)
  obtain ⟨f, hfinj, hft⟩ := extension_col_hall hQ hPQ hadded hPsym_p hAcol_q hAsym_q hq_pos
    (j₀ := j₀) rfl hBcard (by omega)
  let Q' : Fin m → Fin n → Option (Fin n) := fun i j ↦
    if j = j₀ then if h : ∃ k : {k // k ∈ A'}, f k = i then some h.choose.1 else Q i j
    else Q i j
  have hQ'_ne : ∀ i j, j ≠ j₀ → Q' i j = Q i j := fun i j hne ↦ by simp [Q', hne]
  have hQ'_f : ∀ k : {k // k ∈ A'}, Q' (f k) j₀ = some k.1 := fun k ↦ by
    dsimp only [Q']; split_ifs with h1 h2
    · exact congrArg some (congrArg Subtype.val (hfinj h2.choose_spec))
    · exact absurd ⟨k, rfl⟩ h2
    · exact absurd rfl h1
  have hQ'_nf : ∀ i, (∀ k, f k ≠ i) → Q' i j₀ = Q i j₀ := fun i hno ↦ by
    dsimp only [Q']; split_ifs with h1 h2
    · obtain ⟨k, hk⟩ := h2; exact absurd hk (hno k)
    · rfl
    · exact absurd rfl h1
  have hQQ' : PartialRefines Q Q' := partialRefines_iff.mpr fun i j s hs ↦ by
    by_cases hj : j = j₀
    · subst hj
      rw [hQ'_nf i fun k hfk ↦ by
        have hPn := (Finset.mem_filter.mp (hBE (hft k).1)).2
        rw [hunmod i j₀ (le_refl t), ← hfk, hPn] at hs; contradiction]
      exact hs
    · rw [hQ'_ne i j hj]; exact hs
  have hQ'_pl : IsPartialLatinSquare Q' := by
    have hrow_j0 : ∀ i j s, j ≠ j₀ → Q' i j₀ = some s → Q' i j = some s → False := by
      intro i j s hne h1 h2; rw [hQ'_ne i j hne] at h2
      by_cases hex : ∃ k, f k = i
      · obtain ⟨k, rfl⟩ := hex; rw [hQ'_f k] at h1
        exact absurd ((Option.some.inj h1) ▸ h2) ((hft k).2 j)
      · push Not at hex; rw [hQ'_nf i hex] at h1
        exact hne ((isPartialLatinSquare_iff.mp hQ).1 i j₀ j s h1 h2).symm
    refine isPartialLatinSquare_iff.mpr ⟨fun i j₁ j₂ s h₁ h₂ ↦ ?_, fun j i₁ i₂ s h₁ h₂ ↦ ?_⟩
    · by_cases hj1 : j₁ = j₀ <;> by_cases hj2 : j₂ = j₀
      · exact hj1.trans hj2.symm
      · subst hj1; exact absurd h₂ (fun h ↦ hrow_j0 i j₂ s hj2 h₁ h)
      · subst hj2; exact absurd h₁ (fun h ↦ hrow_j0 i j₁ s hj1 h₂ h)
      · rw [hQ'_ne i j₁ hj1] at h₁; rw [hQ'_ne i j₂ hj2] at h₂
        exact (isPartialLatinSquare_iff.mp hQ).1 i j₁ j₂ s h₁ h₂
    · by_cases hj : j = j₀
      · subst hj
        by_cases ex1 : ∃ k, f k = i₁ <;> by_cases ex2 : ∃ k, f k = i₂
        · obtain ⟨k₁, rfl⟩ := ex1; obtain ⟨k₂, rfl⟩ := ex2
          rw [hQ'_f k₁] at h₁; rw [hQ'_f k₂] at h₂
          have hk : k₁ = k₂ := Subtype.ext (Option.some.inj (h₁.trans h₂.symm)); rw [hk]
        · obtain ⟨k₁, rfl⟩ := ex1; push Not at ex2
          rw [hQ'_f k₁] at h₁; rw [hQ'_nf i₂ ex2, hunmod i₂ j₀ (le_refl t)] at h₂
          exact absurd ((Option.some.inj h₁) ▸ h₂) ((Finset.mem_filter.mp k₁.2).2 i₂)
        · obtain ⟨k₂, rfl⟩ := ex2; push Not at ex1
          rw [hQ'_f k₂] at h₂; rw [hQ'_nf i₁ ex1, hunmod i₁ j₀ (le_refl t)] at h₁
          exact absurd ((Option.some.inj h₂) ▸ h₁) ((Finset.mem_filter.mp k₂.2).2 i₁)
        · push Not at ex1 ex2; rw [hQ'_nf i₁ ex1] at h₁; rw [hQ'_nf i₂ ex2] at h₂
          exact (isPartialLatinSquare_iff.mp hQ).2 j₀ i₁ i₂ s h₁ h₂
      · rw [hQ'_ne i₁ j hj] at h₁; rw [hQ'_ne i₂ j hj] at h₂
        exact (isPartialLatinSquare_iff.mp hQ).2 j i₁ i₂ s h₁ h₂
  have hQ'_added : ∀ i (j : Fin n) k, P i j = none → Q' i j = some k →
      j.1 < t + 1 ∧ k ∈ A j := by
    intro i j k hPn hQ's
    by_cases hj : j = j₀
    · subst hj
      by_cases hex : ∃ k', f k' = i
      · obtain ⟨k', rfl⟩ := hex; rw [hQ'_f k'] at hQ's
        exact ⟨Nat.lt_succ_self t, (Option.some.inj hQ's).symm ▸ (Finset.mem_filter.mp k'.2).1⟩
      · push Not at hex
        rw [hQ'_nf i hex, hunmod i j₀ (le_refl t), hPn] at hQ's; contradiction
    · rw [hQ'_ne i j hj] at hQ's; have ha := hadded i j k hPn hQ's
      exact ⟨Nat.lt_succ_of_lt ha.1, ha.2⟩
  have hQ'_row : ∀ i, ((filledColsInRow Q' i).card : ℝ) ≤ 3 * (δ + ε) * (n : ℕ) :=
    extension_col_row_bound hmn h3pq hp_le hq_pos hq_lt hPcol_p hAcol_q hBE hBcard hEcard hK
      hBmin hQQ' hQ'_pl (fun i j k h1 h2 ↦ (hQ'_added i j k h1 h2).2) hQrow fun r ↦ by
        by_cases hex : ∃ k, f k = r
        · obtain ⟨k₀, rfl⟩ := hex
          have hrB : f k₀ ∈ B := (hft k₀).1
          have hQn : Q (f k₀) j₀ = none := by
            rw [hunmod (f k₀) j₀ (le_refl t)]; exact (Finset.mem_filter.mp (hBE hrB)).2
          refine Or.inl ⟨hrB, hQn, ?_⟩
          ext j; simp only [mem_filledColsInRow_iff, Finset.mem_insert]
          by_cases hj : j = j₀
          · subst hj; rw [hQ'_f k₀]; simp
          · rw [hQ'_ne _ j hj]; simp [hj]
        · push Not at hex; right
          ext j; simp only [mem_filledColsInRow_iff]
          by_cases hj : j = j₀
          · subst hj; rw [hQ'_nf r hex]
          · rw [hQ'_ne r j hj]
  refine ⟨Q', hQ'_pl, hPQ.trans hQQ',
    fun i j hj ↦ by rw [hQ'_ne i j (fun hEq ↦ by subst hEq; dsimp [j₀] at hj; omega),
      hunmod i j (Nat.le_of_succ_le hj)],
    fun j hj k hk ↦ ?_, hQ'_added, hQ'_row⟩
  by_cases hje : j = j₀
  · subst hje
    by_cases hPex : ∃ i, P i j₀ = some k
    · obtain ⟨i, hi⟩ := hPex; exact ⟨i, partialRefines_iff.mp (hPQ.trans hQQ') i j₀ k hi⟩
    · push Not at hPex; exact ⟨f ⟨k, Finset.mem_filter.mpr ⟨hk, hPex⟩⟩, hQ'_f _⟩
  · have hjlt : j.1 < t := by have : j.1 ≠ t := fun hEq ↦ hje (Fin.ext hEq); omega
    obtain ⟨i, hi⟩ := hcov j hjlt k hk
    exact ⟨i, partialRefines_iff.mp hQQ' i j k hi⟩

private lemma extension_sym_bound {m n : ℕ} {ε δ : ℝ}
    {P P' : Fin m → Fin n → Option (Fin n)} {A : Fin n → Finset (Fin n)}
    (hP'_pl : IsPartialLatinSquare P') (hPP' : PartialRefines P P')
    (hadded : ∀ i j k, P i j = none → P' i j = some k → k ∈ A j)
    (hPsym : ∀ k, ((Finset.univ.filter (fun rc : Fin m × Fin n ↦ P rc.1 rc.2 = some k)).card : ℝ) ≤
      ε * (m : ℕ))
    (hAsym : ∀ k, (((Finset.univ : Finset (Fin n)).filter (fun j ↦ k ∈ A j)).card : ℝ) <
      δ * (m : ℕ))
    (k : Fin n) :
    ((Finset.univ.filter (fun rc : Fin m × Fin n ↦ P' rc.1 rc.2 = some k)).card : ℝ) ≤
      3 * (δ + ε) * (m : ℕ) := by
  classical
  let S' := Finset.univ.filter (fun rc : Fin m × Fin n ↦ P' rc.1 rc.2 = some k)
  let S0 := Finset.univ.filter (fun rc : Fin m × Fin n ↦ P rc.1 rc.2 = some k)
  let S1 := S'.filter (fun rc ↦ P rc.1 rc.2 = none)
  have hsub : S' ⊆ S0 ∪ S1 := fun rc hrc ↦ by
    have hP'k := (Finset.mem_filter.mp hrc).2
    cases hPrc : P rc.1 rc.2 with
    | none => exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hrc, hPrc⟩)
    | some s =>
      have hs : s = k := Option.some.inj
        ((partialRefines_iff.mp hPP' rc.1 rc.2 s hPrc).symm.trans hP'k)
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs ▸ hPrc⟩)
  have hS1_le : S1.card ≤ ((Finset.univ : Finset (Fin n)).filter (fun j ↦ k ∈ A j)).card :=
    Finset.card_le_card_of_injOn Prod.snd
      (fun rc hrc ↦ by
        have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hrc)
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hadded rc.1 rc.2 k h1.2 (Finset.mem_filter.mp h1.1).2⟩))
      fun rc₁ h₁ rc₂ h₂ heq ↦ by
        have hk₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).1).2
        have hk₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).1).2
        exact Prod.ext
          ((isPartialLatinSquare_iff.mp hP'_pl).2 rc₁.2 rc₁.1 rc₂.1 k hk₁ (heq ▸ hk₂)) heq
  have hreal : (S'.card : ℝ) ≤ S0.card +
      (((Finset.univ : Finset (Fin n)).filter (fun j ↦ k ∈ A j)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left hS1_le _))
  linarith [hPsym k, hAsym k]

/-- Extension of Lemma 6.2 (`lem:extension`) that also records that every newly added entry in
column `j` belongs to `A j`. -/
theorem exists_extension_partialLatinRect_support {m n : ℕ} {ε δ : ℝ}
    (hε0 : 0 < ε) (hε : ε < 1 / 6) (hδ0 : 0 < δ) (hδ : δ < 1 / 6)
    (hmn : m ≤ n) {P : Fin m → Fin n → Option (Fin n)}
    (hP : IsPartialLatinSquare P) (hdense : IsEpsDenseLatinRect ε P)
    (A : Fin n → Finset (Fin n))
    (hAcol : ∀ j, ((A j).card : ℝ) < δ * (m : ℕ))
    (hAsym : ∀ k, (((Finset.univ : Finset (Fin n)).filter (fun j ↦ k ∈ A j)).card : ℝ) <
      δ * (m : ℕ)) :
    ∃ P' : Fin m → Fin n → Option (Fin n),
      IsPartialLatinSquare P' ∧ PartialRefines P P' ∧
      IsEpsDenseLatinRect (3 * (δ + ε)) P' ∧
      (∀ j, ∀ k ∈ A j, ∃ i, P' i j = some k) ∧
      (∀ i j k, P i j = none → P' i j = some k → k ∈ A j) := by
  classical
  rcases isEpsDenseLatinRect_iff.mp hdense with ⟨hProw, hPcol, hPsym⟩
  by_cases hAempty : ∀ j, A j = ∅
  · refine ⟨P, hP, PartialRefines.refl P, isEpsDenseLatinRect_iff.mpr
      ⟨fun i ↦ (hProw i).trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)),
       fun j ↦ (hPcol j).trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)),
       fun k ↦ (hPsym k).trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))⟩,
      fun j k hk ↦ by rw [hAempty j] at hk; exact absurd hk (Finset.notMem_empty _),
      fun i j k hnone hsome ↦ by rw [hnone] at hsome; cases hsome⟩
  push Not at hAempty; obtain ⟨jne, hjne⟩ := hAempty
  have h1_lt_δm : (1 : ℝ) < δ * (m : ℕ) := lt_of_le_of_lt
    (by exact_mod_cast Finset.one_le_card.mpr hjne) (hAcol jne)
  have hm_posR : (0 : ℝ) < m := pos_of_mul_pos_right (by linarith only [h1_lt_δm]) hδ0.le
  let p : ℕ := Nat.floor (ε * (m : ℕ)); let q : ℕ := Nat.ceil (δ * (m : ℕ)) - 1
  have hp_le : (p : ℝ) ≤ ε * (m : ℕ) := Nat.floor_le (by positivity)
  have hq_pos : 1 ≤ q := by
    have : 1 < Nat.ceil (δ * (m : ℕ)) := Nat.lt_ceil.mpr (by simpa using h1_lt_δm); omega
  have hq_lt : (q : ℝ) < δ * (m : ℕ) := by
    have hcast : (q : ℝ) + 1 = (Nat.ceil (δ * (m : ℕ)) : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (show 1 ≤ Nat.ceil (δ * (m : ℕ)) by omega)
    linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ δ * (m : ℕ) by positivity)]
  have h6p : 6 * p + 1 ≤ m := by
    have : 6 * p < m := by
      exact_mod_cast (show (6 : ℝ) * p < m by nlinarith only [hp_le, hε, hm_posR])
    omega
  have h6q : 6 * q + 1 ≤ m := by
    have : 6 * q < m := by
      exact_mod_cast (show (6 : ℝ) * q < m by nlinarith only [hq_lt, hδ, hm_posR])
    omega
  have h3pq : 3 * (p + q) + 1 ≤ m := by omega
  have hPcol_p : ∀ j, (filledRowsInCol P j).card ≤ p := fun j ↦ Nat.le_floor (hPcol j)
  have hPsym_p : ∀ k,
      (Finset.univ.filter (fun rc : Fin m × Fin n ↦ P rc.1 rc.2 = some k)).card ≤ p :=
    fun k ↦ Nat.le_floor (hPsym k)
  have hAcol_q : ∀ j, (A j).card ≤ q := fun j ↦ by have := Nat.lt_ceil.mpr (hAcol j); omega
  have hAsym_q : ∀ k, ((Finset.univ : Finset (Fin n)).filter (fun j ↦ k ∈ A j)).card ≤ q :=
    fun k ↦ by have := Nat.lt_ceil.mpr (hAsym k); omega
  let K : ℕ := p + 2 * q - 1
  have hinv : ∀ t : ℕ, t ≤ n →
      ∃ Q : Fin m → Fin n → Option (Fin n),
        IsPartialLatinSquare Q ∧ PartialRefines P Q ∧
        (∀ i (j : Fin n), t ≤ j.1 → Q i j = P i j) ∧
        (∀ (j : Fin n), j.1 < t → ∀ k ∈ A j, ∃ i, Q i j = some k) ∧
        (∀ i (j : Fin n) k, P i j = none → Q i j = some k → j.1 < t ∧ k ∈ A j) ∧
        (∀ i, ((filledColsInRow Q i).card : ℝ) ≤ 3 * (δ + ε) * (n : ℕ)) := by
    intro t; induction t with
    | zero =>
      intro _
      exact ⟨P, hP, PartialRefines.refl P, fun _ _ _ ↦ rfl, fun _ hlt ↦ by omega,
        fun _ _ _ h1 h2 ↦ by rw [h1] at h2; contradiction,
        fun i ↦ (hProw i).trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))⟩
    | succ t ih =>
      intro ht
      obtain ⟨Q, hQ, hPQ, hunmod, hcov, hadded, hQrow⟩ := ih (Nat.le_of_succ_le ht)
      exact extension_col_step hmn h3pq hp_le hq_pos hq_lt hPcol_p hPsym_p hAcol_q hAsym_q rfl
        ht hQ hPQ hunmod hcov hadded hQrow
  obtain ⟨P', hP'_pl, hPP', _, hcov, hadded, hP'_row⟩ := hinv n (le_refl n)
  refine ⟨P', hP'_pl, hPP', isEpsDenseLatinRect_iff.mpr ⟨hP'_row, ?_, ?_⟩,
    fun j k hk ↦ hcov j j.2 k hk, fun i j k h1 h2 ↦ (hadded i j k h1 h2).2⟩
  · intro j
    have hreal : ((filledRowsInCol P' j).card : ℝ) ≤ (filledRowsInCol P j).card + (A j).card := by
      exact_mod_cast col_card_le_add hP'_pl (fun i j k h1 h2 ↦ (hadded i j k h1 h2).2) j
    linarith [hPcol j, hAcol j]
  · exact extension_sym_bound hP'_pl hPP' (fun i j k h1 h2 ↦ (hadded i j k h1 h2).2) hPsym hAsym

/-- Lemma 6.2 (`lem:extension`): every `ε`-dense `m × n` partial Latin rectangle (`m ≤ n`,
`0 < ε, δ < 1/6`) can be extended to a `3 * (δ + ε)`-dense partial Latin rectangle whose column
`j` contains every symbol in `A j`, provided each `|A j| < δ * m` and each symbol appears in
fewer than `δ * m` sets `A j`. -/
theorem exists_extension_partialLatinRect {m n : ℕ} {ε δ : ℝ}
    (hε0 : 0 < ε) (hε : ε < 1 / 6) (hδ0 : 0 < δ) (hδ : δ < 1 / 6)
    (hmn : m ≤ n) {P : Fin m → Fin n → Option (Fin n)}
    (hP : IsPartialLatinSquare P) (hdense : IsEpsDenseLatinRect ε P)
    (A : Fin n → Finset (Fin n))
    (hAcol : ∀ j, ((A j).card : ℝ) < δ * (m : ℕ))
    (hAsym : ∀ k, (((Finset.univ : Finset (Fin n)).filter (fun j ↦ k ∈ A j)).card : ℝ) <
      δ * (m : ℕ)) :
    ∃ P' : Fin m → Fin n → Option (Fin n),
      IsPartialLatinSquare P' ∧ PartialRefines P P' ∧
      IsEpsDenseLatinRect (3 * (δ + ε)) P' ∧
      ∀ j, ∀ k ∈ A j, ∃ i, P' i j = some k := by
  obtain ⟨P', h1, h2, h3, h4, _⟩ :=
    exists_extension_partialLatinRect_support hε0 hε hδ0 hδ hmn hP hdense A hAcol hAsym
  exact ⟨P', h1, h2, h3, h4⟩

end LatinRectExtension

end Papers.arxiv_2310_15279
