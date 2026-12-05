module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryohei Miyadera, Shoei Takahashi, Aoi
   Murakami, Akito Tsujii, Hikaru Manabe, "Impartial and Partizan Restricted Chocolate Bar
   Games", arXiv:2308.06694 (v1), https://arxiv.org/abs/2308.06694. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Game.PGame
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases

/-!
# Partizan Restricted Chocolate Bar Games: Carrier, Checkerboard Counts, and Outcome Classes

This module formalizes the foundational model of the Partizan Restricted Chocolate Bar Game on
checkerboard-colored rectangular bars and embeds it into Conway pre-games (`SetTheory.PGame.{0}`):

1. **Carrier, checkerboard matrices, and exact square counts**: `PartizanChocoBar` represents either
   `empty` (zero squares remaining) or a non-empty `x × y` checkerboard bar
   `PartizanChocoBar.bar x y hx hy s` with positive height `x`, positive width `y`, and top-left
   color `s : Bool` (`true` for black/`1`, `false` for white/`0`). We define the checkerboard
   matrix `PartizanChocoBar.toMatrix` and prove that `PartizanChocoBar.blackCount` and
   `PartizanChocoBar.whiteCount` agree with the exact `Finset.card` of `true` and `false` matrix
   entries.
2. **Groove cuts, legal player moves, and symmetries**: `HasCut` models horizontal and vertical
   cuts into two non-empty sub-bars, preserving black and white counts and strictly decreasing
   `PartizanChocoBar.size`. `LeftStep` and `RightStep` capture legal moves (eating `(1, 1, false)`
   for Left, `(1, 1, true)` for Right, or eating the piece with fewer or equal black/white squares),
   together with color-flip (`PartizanChocoBar.flipColor`) and diagonal transpose
   (`PartizanChocoBar.transpose`) symmetries.
3. **Conway pre-game realization and outcome classes**: well-founded recursion on `size` defines
   `PartizanChocoBar.toPGame`, identifying `empty`, `(1, 1, false)`, and `(1, 1, true)` with `0`,
   `1`, and `-1`, and establishing structural `SetTheory.PGame.Relabelling`s for `flipColor`
   (against pre-game negation) and `transpose`. We define `IsPPosition`, `IsNPosition`,
   `IsLPosition`, and `IsRPosition`, prove the four-way partition and pairwise mutual exclusions,
   derive the recursive outcome-class characterizations, and establish `flipColor` and `transpose`
   invariances.

## Main declarations

- `PartizanChocoBar`, `bar_ext`, `PartizanChocoBar.size`, `PartizanChocoBar.toMatrix`,
  `PartizanChocoBar.blackCount`, `PartizanChocoBar.whiteCount`, `blackCount_eq_card_toMatrix`,
  `whiteCount_eq_card_toMatrix`: checkerboard chocolate bar carrier, matrix realization, and exact
  square counts.
- `HasCut`, `LeftStep`, `RightStep`, `PartizanChocoBar.flipColor`, `PartizanChocoBar.transpose`:
  groove cuts, legal moves, and symmetries.
- `PartizanChocoBar.toPGame`, `toPGame_empty`, `toPGame_one_one_false`, `toPGame_one_one_true`,
  `relabelling_neg_toPGame`, `relabelling_transpose_toPGame`: Conway pre-game realization
  and structural relabellings.
- `IsPPosition`, `IsNPosition`, `IsLPosition`, `IsRPosition`, `outcome_partition`,
  `isPPosition_iff`, `isNPosition_iff`, `isLPosition_iff`, `isRPosition_iff`: Conway outcome
  classes, partition, mutual exclusions, recursive characterizations, and symmetry invariances.

## Source correspondence

- Section `partizan1` (`main.tex`): partizan checkerboard chocolate
  bar game rules, matrix representation, and terminal positions.
- Definition `LRpositions`, Lemma `howtodecide`, and Table `decideoutcome`
  (`main.tex`): four outcome classes (`P`, `N`, `L`, `R`), partition
  and mutual exclusion, and recursive characterization by available Left and Right options.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_06694

/-! ### 1. Carrier, checkerboard matrices, and exact square counts -/

/-- A partizan rectangular checkerboard chocolate bar: either `empty` (the terminal zero-square
position) or `bar height width hPos wPos topLeft` with positive dimensions `height, width ≥ 1`
and top-left square color `topLeft` (`true` for black/`1`, `false` for white/`0`). -/
inductive PartizanChocoBar : Type
  | empty : PartizanChocoBar
  | bar (height width : ℕ) (hPos : 1 ≤ height) (wPos : 1 ≤ width)
      (topLeft : Bool) : PartizanChocoBar
  deriving DecidableEq

/-- Extensionality for non-empty rectangular chocolate bars: two `PartizanChocoBar.bar` values
with equal height, width, and top-left color are equal. -/
theorem bar_ext {x₁ y₁ : ℕ} {hx₁ : 1 ≤ x₁} {hy₁ : 1 ≤ y₁} {s₁ : Bool}
    {x₂ y₂ : ℕ} {hx₂ : 1 ≤ x₂} {hy₂ : 1 ≤ y₂} {s₂ : Bool}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (hs : s₁ = s₂) :
    PartizanChocoBar.bar x₁ y₁ hx₁ hy₁ s₁ = PartizanChocoBar.bar x₂ y₂ hx₂ hy₂ s₂ := by
  subst hx hy hs
  rfl

/-- Total number of squares in a chocolate bar (`0` for `empty`, `height * width` for `bar`). -/
def PartizanChocoBar.size : PartizanChocoBar → ℕ
  | .empty => 0
  | .bar height width _ _ _ => height * width

/-- Definitional unfolding of `PartizanChocoBar.size`. -/
theorem size_def (p : PartizanChocoBar) :
    p.size = match p with
      | .empty => 0
      | .bar height width _ _ _ => height * width := by
  cases p <;> rfl

@[simp, grind =]
theorem size_empty : PartizanChocoBar.empty.size = 0 := rfl

@[simp, grind =]
theorem size_bar (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (s : Bool) :
    (PartizanChocoBar.bar x y hx hy s).size = x * y := rfl

/-- Every non-empty chocolate bar has strictly positive size. -/
theorem size_pos_of_ne_empty {p : PartizanChocoBar} (hp : p ≠ .empty) : 0 < p.size := by
  cases p with
  | empty => exact False.elim (hp rfl)
  | bar x y hx hy _ =>
    rw [size_bar]
    exact Nat.mul_pos hx hy

/-- The `x × y` Boolean checkerboard matrix with top-left entry `s`, where entry `(i, j)` is
`xor s (decide (Odd (i.1 + j.1)))` (`true` for black/`1`, `false` for white/`0`). -/
def PartizanChocoBar.toMatrix (x y : ℕ) (s : Bool) : Matrix (Fin x) (Fin y) Bool :=
  Matrix.of fun i j ↦ xor s (decide (Odd (i.1 + j.1)))

/-- Definitional unfolding of `PartizanChocoBar.toMatrix`. -/
theorem toMatrix_def (x y : ℕ) (s : Bool) :
    PartizanChocoBar.toMatrix x y s =
      Matrix.of fun i j ↦ xor s (decide (Odd (i.1 + j.1))) := rfl

@[simp, grind =]
theorem toMatrix_apply (x y : ℕ) (s : Bool) (i : Fin x) (j : Fin y) :
    PartizanChocoBar.toMatrix x y s i j = xor s (decide (Odd (i.1 + j.1))) := rfl

/-- Number of black (`true` / `1`) squares in a chocolate bar. -/
def PartizanChocoBar.blackCount : PartizanChocoBar → ℕ
  | .empty => 0
  | .bar x y _ _ s => if s then (x * y + 1) / 2 else (x * y) / 2

/-- Number of white (`false` / `0`) squares in a chocolate bar. -/
def PartizanChocoBar.whiteCount : PartizanChocoBar → ℕ
  | .empty => 0
  | .bar x y _ _ s => if s then (x * y) / 2 else (x * y + 1) / 2

/-- Definitional unfolding of `PartizanChocoBar.blackCount`. -/
theorem blackCount_def (p : PartizanChocoBar) :
    p.blackCount = match p with
      | .empty => 0
      | .bar x y _ _ s => if s then (x * y + 1) / 2 else (x * y) / 2 := by
  cases p <;> rfl

/-- Definitional unfolding of `PartizanChocoBar.whiteCount`. -/
theorem whiteCount_def (p : PartizanChocoBar) :
    p.whiteCount = match p with
      | .empty => 0
      | .bar x y _ _ s => if s then (x * y) / 2 else (x * y + 1) / 2 := by
  cases p <;> rfl

@[simp, grind =]
theorem blackCount_empty : PartizanChocoBar.empty.blackCount = 0 := rfl

@[simp, grind =]
theorem whiteCount_empty : PartizanChocoBar.empty.whiteCount = 0 := rfl

@[simp, grind =]
theorem blackCount_bar (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (s : Bool) :
    (PartizanChocoBar.bar x y hx hy s).blackCount =
      if s then (x * y + 1) / 2 else (x * y) / 2 := rfl

@[simp, grind =]
theorem whiteCount_bar (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (s : Bool) :
    (PartizanChocoBar.bar x y hx hy s).whiteCount =
      if s then (x * y) / 2 else (x * y + 1) / 2 := rfl

/-- Evaluation of `blackCount` when the top-left square is black (`true`). -/
theorem blackCount_bar_true (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (PartizanChocoBar.bar x y hx hy true).blackCount = (x * y + 1) / 2 := rfl

/-- Evaluation of `blackCount` when the top-left square is white (`false`). -/
theorem blackCount_bar_false (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (PartizanChocoBar.bar x y hx hy false).blackCount = (x * y) / 2 := rfl

/-- Evaluation of `whiteCount` when the top-left square is black (`true`). -/
theorem whiteCount_bar_true (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (PartizanChocoBar.bar x y hx hy true).whiteCount = (x * y) / 2 := rfl

/-- Evaluation of `whiteCount` when the top-left square is white (`false`). -/
theorem whiteCount_bar_false (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (PartizanChocoBar.bar x y hx hy false).whiteCount = (x * y + 1) / 2 := rfl

/-- The total number of black and white squares in any chocolate bar equals its `size`. -/
@[simp, grind =]
theorem blackCount_add_whiteCount (p : PartizanChocoBar) :
    p.blackCount + p.whiteCount = p.size := by
  cases p with
  | empty => rfl
  | bar x y _ _ s =>
    cases s <;> simp <;> omega

private theorem half_split_aux (a b y : ℕ) (s : Bool) :
    (if s then (a * y + 1) / 2 else (a * y) / 2) +
      (if xor s (decide (Odd a)) then (b * y + 1) / 2 else (b * y) / 2) =
      if s then ((a + b) * y + 1) / 2 else ((a + b) * y) / 2 := by
  have ha : a = 2 * (a / 2) + a % 2 := (Nat.div_add_mod a 2).symm
  have hb : b = 2 * (b / 2) + b % 2 := (Nat.div_add_mod b 2).symm
  have hy : y = 2 * (y / 2) + y % 2 := (Nat.div_add_mod y 2).symm
  have ha2 : a % 2 < 2 := Nat.mod_lt a (by decide)
  have hb2 : b % 2 < 2 := Nat.mod_lt b (by decide)
  have hy2 : y % 2 < 2 := Nat.mod_lt y (by decide)
  have hodd : decide (Odd a) = decide (a % 2 = 1) := by
    simp [Nat.odd_iff]
  rw [hodd]
  set qa := a / 2
  set ra := a % 2
  set qb := b / 2
  set rb := b % 2
  set qy := y / 2
  set ry := y % 2
  have hay : a * y = 2 * (2 * qa * qy + qa * ry + ra * qy) + ra * ry := by
    rw [ha, hy]
    simp only [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm]
    omega
  have hby : b * y = 2 * (2 * qb * qy + qb * ry + rb * qy) + rb * ry := by
    rw [hb, hy]
    simp only [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm]
    omega
  have haby : (a + b) * y =
      2 * ((2 * qa * qy + qa * ry + ra * qy) + (2 * qb * qy + qb * ry + rb * qy)) +
        (ra * ry + rb * ry) := by
    rw [Nat.add_mul, hay, hby]
    omega
  generalize 2 * qa * qy + qa * ry + ra * qy = m₁ at hay haby
  generalize 2 * qb * qy + qb * ry + rb * qy = m₂ at hby haby
  rw [hay, hby, haby]
  interval_cases ra <;> interval_cases rb <;> interval_cases ry <;> cases s <;> simp <;> omega

private theorem decide_odd_succ (n : ℕ) :
    decide (Odd (n + 1)) = !(decide (Odd n)) := by
  by_cases hn : Odd n
  · have hne : ¬ Odd (n + 1) := by simpa [Nat.odd_add_one] using hn
    simp [hn, hne]
  · have he : Odd (n + 1) := by simpa [Nat.odd_add_one] using hn
    simp [hn, he]

private theorem rowSum_toMatrix_eq (y : ℕ) (s : Bool) :
    (∑ j : Fin y, if xor s (decide (Odd j.1)) = true then 1 else 0) =
      if s then (y + 1) / 2 else y / 2 := by
  induction y generalizing s with
  | zero =>
    simp
  | succ y ih =>
    rw [Fin.sum_univ_succ]
    have h0 : (0 : Fin (y + 1)).1 = 0 := rfl
    have hodd0 : decide (Odd (0 : ℕ)) = false := by decide
    have hsucc : ∀ j : Fin y,
        xor s (decide (Odd j.succ.1)) = xor (!s) (decide (Odd j.1)) := by
      intro j
      simp only [Fin.val_succ, decide_odd_succ]
      cases s <;> cases decide (Odd j.1) <;> rfl
    rw [h0, hodd0, Bool.xor_false]
    simp only [hsucc, ih (!s)]
    have hsplit := half_split_aux 1 y 1 s
    simpa [Nat.add_comm 1 y] using hsplit

private theorem sum_toMatrix_true (x y : ℕ) (s : Bool) :
    (∑ i : Fin x, ∑ j : Fin y,
        if PartizanChocoBar.toMatrix x y s i j = true then 1 else 0) =
      if s then (x * y + 1) / 2 else (x * y) / 2 := by
  induction x generalizing s with
  | zero =>
    simp
  | succ x ih =>
    rw [Fin.sum_univ_succ]
    have hrow0 : (∑ j : Fin y,
        if PartizanChocoBar.toMatrix (x + 1) y s 0 j = true then 1 else 0) =
        if s then (y + 1) / 2 else y / 2 := by
      simpa [PartizanChocoBar.toMatrix] using rowSum_toMatrix_eq y s
    have htail : (∑ i : Fin x, ∑ j : Fin y,
        if PartizanChocoBar.toMatrix (x + 1) y s i.succ j = true then 1 else 0) =
        if !s then (x * y + 1) / 2 else (x * y) / 2 := by
      have heq : ∀ (i : Fin x) (j : Fin y),
          PartizanChocoBar.toMatrix (x + 1) y s i.succ j =
            PartizanChocoBar.toMatrix x y (!s) i j := by
        intro i j
        have hadd : (i.succ : Fin (x + 1)).1 + j.1 = (i.1 + j.1) + 1 := by
          simp only [Fin.val_succ]
          omega
        simp only [toMatrix_apply, hadd, decide_odd_succ]
        cases s <;> cases decide (Odd (i.1 + j.1)) <;> rfl
      simp_rw [heq]
      exact ih (!s)
    rw [hrow0, htail]
    have hsplit := half_split_aux 1 x y s
    simpa [Nat.one_mul, Nat.add_comm 1 x] using hsplit

/-- `PartizanChocoBar.blackCount` equals the exact cardinality of `true` (`1`) entries in the
corresponding checkerboard matrix `PartizanChocoBar.toMatrix x y s`. -/
theorem blackCount_eq_card_toMatrix (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (s : Bool) :
    (PartizanChocoBar.bar x y hx hy s).blackCount =
      (Finset.univ.filter fun ij : Fin x × Fin y ↦
        PartizanChocoBar.toMatrix x y s ij.1 ij.2 = true).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type, sum_toMatrix_true, blackCount_bar]

/-- `PartizanChocoBar.whiteCount` equals the exact cardinality of `false` (`0`) entries in the
corresponding checkerboard matrix `PartizanChocoBar.toMatrix x y s`. -/
theorem whiteCount_eq_card_toMatrix (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (s : Bool) :
    (PartizanChocoBar.bar x y hx hy s).whiteCount =
      (Finset.univ.filter fun ij : Fin x × Fin y ↦
        PartizanChocoBar.toMatrix x y s ij.1 ij.2 = false).card := by
  have hflip : ∀ ij : Fin x × Fin y,
      (PartizanChocoBar.toMatrix x y s ij.1 ij.2 = false) ↔
        (PartizanChocoBar.toMatrix x y (!s) ij.1 ij.2 = true) := by
    intro ⟨i, j⟩
    simp only [toMatrix_apply]
    cases s <;> cases decide (Odd (i.1 + j.1)) <;> decide
  simp_rw [Finset.card_filter, hflip, Fintype.sum_prod_type, sum_toMatrix_true, whiteCount_bar]
  cases s <;> rfl

/-! ### 2. Groove cuts, legal moves, and symmetries -/

/-- `HasCut p P₁ P₂` holds when `p` is a non-empty rectangular chocolate bar that can be cut along
a horizontal or vertical groove into two non-empty sub-bars `P₁` and `P₂`. -/
inductive HasCut : PartizanChocoBar → PartizanChocoBar → PartizanChocoBar → Prop
  | horiz (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (s : Bool) (a : ℕ) (ha : 1 ≤ a) (hax : a < x) :
      HasCut (.bar x y hx hy s) (.bar a y ha hy s)
        (.bar (x - a) y (Nat.sub_pos_of_lt hax) hy (xor s (decide (Odd a))))
  | vert (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (s : Bool) (c : ℕ) (hc : 1 ≤ c) (hcy : c < y) :
      HasCut (.bar x y hx hy s) (.bar x c hx hc s)
        (.bar x (y - c) hx (Nat.sub_pos_of_lt hcy) (xor s (decide (Odd c))))

/-- Cutting a chocolate bar preserves the total number of squares across the two pieces. -/
theorem size_add_of_hasCut {p P₁ P₂ : PartizanChocoBar} (h : HasCut p P₁ P₂) :
    P₁.size + P₂.size = p.size := by
  cases h with
  | horiz x y hx hy s a ha hax =>
    simp only [size_bar, ← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt hax)]
  | vert x y hx hy s c hc hcy =>
    simp only [size_bar, ← Nat.mul_add, Nat.add_sub_of_le (Nat.le_of_lt hcy)]

/-- Cutting a chocolate bar preserves the total number of black squares across the two pieces. -/
theorem blackCount_add_of_hasCut {p P₁ P₂ : PartizanChocoBar} (h : HasCut p P₁ P₂) :
    P₁.blackCount + P₂.blackCount = p.blackCount := by
  cases h with
  | horiz x y hx hy s a ha hax =>
    simp only [blackCount_bar]
    rw [half_split_aux a (x - a) y s, Nat.add_sub_of_le (Nat.le_of_lt hax)]
  | vert x y hx hy s c hc hcy =>
    simp only [blackCount_bar, Nat.mul_comm x c, Nat.mul_comm x (y - c), Nat.mul_comm x y]
    rw [half_split_aux c (y - c) x s, Nat.add_sub_of_le (Nat.le_of_lt hcy)]

/-- Cutting a chocolate bar preserves the total number of white squares across the two pieces. -/
theorem whiteCount_add_of_hasCut {p P₁ P₂ : PartizanChocoBar} (h : HasCut p P₁ P₂) :
    P₁.whiteCount + P₂.whiteCount = p.whiteCount := by
  have hb := blackCount_add_of_hasCut h
  have hs := size_add_of_hasCut h
  have h1 := blackCount_add_whiteCount P₁
  have h2 := blackCount_add_whiteCount P₂
  have hp := blackCount_add_whiteCount p
  omega

/-- Both pieces produced by a valid cut have strictly smaller `size` than the original bar. -/
theorem size_lt_of_hasCut {p P₁ P₂ : PartizanChocoBar} (h : HasCut p P₁ P₂) :
    P₁.size < p.size ∧ P₂.size < p.size := by
  cases h with
  | horiz x y hx hy s a ha hax =>
    simp only [size_bar]
    exact ⟨Nat.mul_lt_mul_of_pos_right hax hy,
      Nat.mul_lt_mul_of_pos_right (Nat.sub_lt hx ha) hy⟩
  | vert x y hx hy s c hc hcy =>
    simp only [size_bar]
    exact ⟨Nat.mul_lt_mul_of_pos_left hcy hx,
      Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hy hc) hx⟩

/-- `LeftStep p q` holds when Left has a legal move from `p` to `q`: either eating a single
`1 × 1` white square `(1, 1, false)` to reach `empty`, or cutting `p` into two pieces and eating a
piece with at most as many black squares as the remaining piece `q`. -/
inductive LeftStep : PartizanChocoBar → PartizanChocoBar → Prop
  | eatOne (hx hy : 1 ≤ 1) : LeftStep (.bar 1 1 hx hy false) .empty
  | eatFirst {p P₁ P₂ : PartizanChocoBar} (hcut : HasCut p P₁ P₂)
      (hle : P₁.blackCount ≤ P₂.blackCount) : LeftStep p P₂
  | eatSecond {p P₁ P₂ : PartizanChocoBar} (hcut : HasCut p P₁ P₂)
      (hle : P₂.blackCount ≤ P₁.blackCount) : LeftStep p P₁

/-- `RightStep p q` holds when Right has a legal move from `p` to `q`: either eating a single
`1 × 1` black square `(1, 1, true)` to reach `empty`, or cutting `p` into two pieces and eating a
piece with at most as many white squares as the remaining piece `q`. -/
inductive RightStep : PartizanChocoBar → PartizanChocoBar → Prop
  | eatOne (hx hy : 1 ≤ 1) : RightStep (.bar 1 1 hx hy true) .empty
  | eatFirst {p P₁ P₂ : PartizanChocoBar} (hcut : HasCut p P₁ P₂)
      (hle : P₁.whiteCount ≤ P₂.whiteCount) : RightStep p P₂
  | eatSecond {p P₁ P₂ : PartizanChocoBar} (hcut : HasCut p P₁ P₂)
      (hle : P₂.whiteCount ≤ P₁.whiteCount) : RightStep p P₁

private theorem not_hasCut_empty (P₁ P₂ : PartizanChocoBar) :
    ¬ HasCut .empty P₁ P₂ := by
  intro h
  cases h

private theorem not_hasCut_one_one (hx hy : 1 ≤ 1) (s : Bool) (P₁ P₂ : PartizanChocoBar) :
    ¬ HasCut (.bar 1 1 hx hy s) P₁ P₂ := by
  intro h
  cases h with
  | horiz _ _ _ _ _ a ha hax => omega
  | vert _ _ _ _ _ c hc hcy => omega

private theorem leftStep_iff_aux (r q : PartizanChocoBar) :
    LeftStep r q ↔
      (∃ hx hy, r = .bar 1 1 hx hy false ∧ q = .empty) ∨
      (∃ P₁ P₂, HasCut r P₁ P₂ ∧
        ((P₁.blackCount ≤ P₂.blackCount ∧ q = P₂) ∨
         (P₂.blackCount ≤ P₁.blackCount ∧ q = P₁))) := by
  constructor
  · intro h
    cases h with
    | eatOne hx hy => exact Or.inl ⟨hx, hy, rfl, rfl⟩
    | eatFirst hcut hle => exact Or.inr ⟨_, _, hcut, Or.inl ⟨hle, rfl⟩⟩
    | eatSecond hcut hle => exact Or.inr ⟨_, _, hcut, Or.inr ⟨hle, rfl⟩⟩
  · rintro (⟨hx, hy, rfl, rfl⟩ | ⟨P₁, P₂, hcut, ⟨hle, rfl⟩ | ⟨hle, rfl⟩⟩)
    · exact LeftStep.eatOne hx hy
    · exact LeftStep.eatFirst hcut hle
    · exact LeftStep.eatSecond hcut hle

private theorem rightStep_iff_aux (r q : PartizanChocoBar) :
    RightStep r q ↔
      (∃ hx hy, r = .bar 1 1 hx hy true ∧ q = .empty) ∨
      (∃ P₁ P₂, HasCut r P₁ P₂ ∧
        ((P₁.whiteCount ≤ P₂.whiteCount ∧ q = P₂) ∨
         (P₂.whiteCount ≤ P₁.whiteCount ∧ q = P₁))) := by
  constructor
  · intro h
    cases h with
    | eatOne hx hy => exact Or.inl ⟨hx, hy, rfl, rfl⟩
    | eatFirst hcut hle => exact Or.inr ⟨_, _, hcut, Or.inl ⟨hle, rfl⟩⟩
    | eatSecond hcut hle => exact Or.inr ⟨_, _, hcut, Or.inr ⟨hle, rfl⟩⟩
  · rintro (⟨hx, hy, rfl, rfl⟩ | ⟨P₁, P₂, hcut, ⟨hle, rfl⟩ | ⟨hle, rfl⟩⟩)
    · exact RightStep.eatOne hx hy
    · exact RightStep.eatFirst hcut hle
    · exact RightStep.eatSecond hcut hle

@[simp]
theorem leftStep_empty_iff {q : PartizanChocoBar} : LeftStep .empty q ↔ False := by
  rw [leftStep_iff_aux]
  simp [not_hasCut_empty]

@[simp]
theorem rightStep_empty_iff {q : PartizanChocoBar} : RightStep .empty q ↔ False := by
  rw [rightStep_iff_aux]
  simp [not_hasCut_empty]

@[simp]
theorem leftStep_one_one_false_iff {hx hy : 1 ≤ 1} {q : PartizanChocoBar} :
    LeftStep (.bar 1 1 hx hy false) q ↔ q = .empty := by
  rw [leftStep_iff_aux]
  simp [not_hasCut_one_one]

@[simp]
theorem rightStep_one_one_false_iff {hx hy : 1 ≤ 1} {q : PartizanChocoBar} :
    RightStep (.bar 1 1 hx hy false) q ↔ False := by
  rw [rightStep_iff_aux]
  simp [not_hasCut_one_one]

@[simp]
theorem leftStep_one_one_true_iff {hx hy : 1 ≤ 1} {q : PartizanChocoBar} :
    LeftStep (.bar 1 1 hx hy true) q ↔ False := by
  rw [leftStep_iff_aux]
  simp [not_hasCut_one_one]

@[simp]
theorem rightStep_one_one_true_iff {hx hy : 1 ≤ 1} {q : PartizanChocoBar} :
    RightStep (.bar 1 1 hx hy true) q ↔ q = .empty := by
  rw [rightStep_iff_aux]
  simp [not_hasCut_one_one]

/-- Characterization of legal Left moves from any bar other than `(1, 1, false)`. -/
theorem leftStep_bar_iff_of_ne {x y : ℕ} {hx : 1 ≤ x} {hy : 1 ≤ y} {s : Bool}
    {q : PartizanChocoBar}
    (hne : PartizanChocoBar.bar x y hx hy s ≠ PartizanChocoBar.bar 1 1 le_rfl le_rfl false) :
    LeftStep (.bar x y hx hy s) q ↔
      ∃ P₁ P₂, HasCut (.bar x y hx hy s) P₁ P₂ ∧
        ((P₁.blackCount ≤ P₂.blackCount ∧ q = P₂) ∨
         (P₂.blackCount ≤ P₁.blackCount ∧ q = P₁)) := by
  rw [leftStep_iff_aux]
  refine or_iff_right ?_
  rintro ⟨hx', hy', heq, _⟩
  exact hne heq

/-- Characterization of legal Right moves from any bar other than `(1, 1, true)`. -/
theorem rightStep_bar_iff_of_ne {x y : ℕ} {hx : 1 ≤ x} {hy : 1 ≤ y} {s : Bool}
    {q : PartizanChocoBar}
    (hne : PartizanChocoBar.bar x y hx hy s ≠ PartizanChocoBar.bar 1 1 le_rfl le_rfl true) :
    RightStep (.bar x y hx hy s) q ↔
      ∃ P₁ P₂, HasCut (.bar x y hx hy s) P₁ P₂ ∧
        ((P₁.whiteCount ≤ P₂.whiteCount ∧ q = P₂) ∨
         (P₂.whiteCount ≤ P₁.whiteCount ∧ q = P₁)) := by
  rw [rightStep_iff_aux]
  refine or_iff_right ?_
  rintro ⟨hx', hy', heq, _⟩
  exact hne heq

/-- Any rectangular chocolate bar whose height or width differs from `1` is distinct from
`PartizanChocoBar.bar 1 1 le_rfl le_rfl s'`. -/
theorem bar_ne_one_one_of_ne {x y : ℕ} {hx : 1 ≤ x} {hy : 1 ≤ y} {s s' : Bool}
    (hne : x ≠ 1 ∨ y ≠ 1) :
    PartizanChocoBar.bar x y hx hy s ≠ PartizanChocoBar.bar 1 1 le_rfl le_rfl s' := by
  intro h
  obtain ⟨hx1, hy1, _⟩ := PartizanChocoBar.bar.inj h
  exact hne.elim (fun h1 ↦ h1 hx1) (fun h2 ↦ h2 hy1)

/-- Every legal Left move strictly decreases the `size` of the chocolate bar. -/
theorem size_lt_of_leftStep {p q : PartizanChocoBar} (h : LeftStep p q) : q.size < p.size := by
  cases h with
  | eatOne hx hy =>
    simp only [size_empty, size_bar]
    decide
  | eatFirst hcut _ => exact (size_lt_of_hasCut hcut).2
  | eatSecond hcut _ => exact (size_lt_of_hasCut hcut).1

/-- Every legal Right move strictly decreases the `size` of the chocolate bar. -/
theorem size_lt_of_rightStep {p q : PartizanChocoBar} (h : RightStep p q) : q.size < p.size := by
  cases h with
  | eatOne hx hy =>
    simp only [size_empty, size_bar]
    decide
  | eatFirst hcut _ => exact (size_lt_of_hasCut hcut).2
  | eatSecond hcut _ => exact (size_lt_of_hasCut hcut).1

/-- Swap black and white squares on a chocolate bar by negating its top-left color. -/
def PartizanChocoBar.flipColor : PartizanChocoBar → PartizanChocoBar
  | .empty => .empty
  | .bar x y hx hy s => .bar x y hx hy (!s)

/-- Transpose a chocolate bar across its main diagonal, swapping height and width while
preserving the top-left square color. -/
def PartizanChocoBar.transpose : PartizanChocoBar → PartizanChocoBar
  | .empty => .empty
  | .bar x y hx hy s => .bar y x hy hx s

/-- Definitional unfolding of `PartizanChocoBar.flipColor`. -/
theorem flipColor_def (p : PartizanChocoBar) :
    p.flipColor = match p with
      | .empty => .empty
      | .bar x y hx hy s => .bar x y hx hy (!s) := by
  cases p <;> rfl

/-- Definitional unfolding of `PartizanChocoBar.transpose`. -/
theorem transpose_def (p : PartizanChocoBar) :
    p.transpose = match p with
      | .empty => .empty
      | .bar x y hx hy s => .bar y x hy hx s := by
  cases p <;> rfl

@[simp, grind =]
theorem flipColor_empty : PartizanChocoBar.empty.flipColor = .empty := rfl

@[simp, grind =]
theorem flipColor_bar (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (s : Bool) :
    (PartizanChocoBar.bar x y hx hy s).flipColor = .bar x y hx hy (!s) := rfl

@[simp, grind =]
theorem flipColor_flipColor (p : PartizanChocoBar) : p.flipColor.flipColor = p := by
  cases p <;> simp

@[simp, grind =]
theorem size_flipColor (p : PartizanChocoBar) : p.flipColor.size = p.size := by
  cases p <;> simp

@[simp, grind =]
theorem blackCount_flipColor (p : PartizanChocoBar) : p.flipColor.blackCount = p.whiteCount := by
  cases p with
  | empty => rfl
  | bar x y hx hy s => cases s <;> rfl

@[simp, grind =]
theorem whiteCount_flipColor (p : PartizanChocoBar) : p.flipColor.whiteCount = p.blackCount := by
  cases p with
  | empty => rfl
  | bar x y hx hy s => cases s <;> rfl

@[simp, grind =]
theorem transpose_empty : PartizanChocoBar.empty.transpose = .empty := rfl

@[simp, grind =]
theorem transpose_bar (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (s : Bool) :
    (PartizanChocoBar.bar x y hx hy s).transpose = .bar y x hy hx s := rfl

@[simp, grind =]
theorem transpose_transpose (p : PartizanChocoBar) : p.transpose.transpose = p := by
  cases p <;> rfl

@[simp, grind =]
theorem size_transpose (p : PartizanChocoBar) : p.transpose.size = p.size := by
  cases p with
  | empty => rfl
  | bar x y hx hy s => simp [Nat.mul_comm]

@[simp, grind =]
theorem blackCount_transpose (p : PartizanChocoBar) : p.transpose.blackCount = p.blackCount := by
  cases p with
  | empty => rfl
  | bar x y hx hy s => simp [Nat.mul_comm]

@[simp, grind =]
theorem whiteCount_transpose (p : PartizanChocoBar) : p.transpose.whiteCount = p.whiteCount := by
  cases p with
  | empty => rfl
  | bar x y hx hy s => simp [Nat.mul_comm]

/-- Color-flipping and diagonal transposition commute on every chocolate bar. -/
theorem flipColor_transpose (p : PartizanChocoBar) :
    p.flipColor.transpose = p.transpose.flipColor := by
  cases p <;> rfl

private theorem hasCut_flipColor_forward {p P₁ P₂ : PartizanChocoBar}
    (h : HasCut p.flipColor P₁ P₂) : HasCut p P₁.flipColor P₂.flipColor := by
  cases p with
  | empty => exact False.elim (not_hasCut_empty P₁ P₂ h)
  | bar x y hx hy s =>
    rw [flipColor_bar] at h
    cases h with
    | horiz _ _ _ _ _ a ha hax =>
      have hxor : (!(xor (!s) (decide (Odd a)))) = xor s (decide (Odd a)) := by
        cases s <;> cases decide (Odd a) <;> rfl
      rw [flipColor_bar, flipColor_bar, Bool.not_not, hxor]
      exact HasCut.horiz x y hx hy s a ha hax
    | vert _ _ _ _ _ c hc hcy =>
      have hxor : (!(xor (!s) (decide (Odd c)))) = xor s (decide (Odd c)) := by
        cases s <;> cases decide (Odd c) <;> rfl
      rw [flipColor_bar, flipColor_bar, Bool.not_not, hxor]
      exact HasCut.vert x y hx hy s c hc hcy

private theorem hasCut_flipColor_iff {p P₁ P₂ : PartizanChocoBar} :
    HasCut p.flipColor P₁ P₂ ↔ HasCut p P₁.flipColor P₂.flipColor := by
  refine ⟨hasCut_flipColor_forward, fun h ↦ ?_⟩
  have h' := hasCut_flipColor_forward (p := p.flipColor) (by simpa using h)
  simpa using h'

private theorem hasCut_transpose_forward {p P₁ P₂ : PartizanChocoBar}
    (h : HasCut p.transpose P₁ P₂) : HasCut p P₁.transpose P₂.transpose := by
  cases p with
  | empty => exact False.elim (not_hasCut_empty P₁ P₂ h)
  | bar x y hx hy s =>
    rw [transpose_bar] at h
    cases h with
    | horiz _ _ _ _ _ c hc hcy =>
      simp only [transpose_bar]
      exact HasCut.vert x y hx hy s c hc hcy
    | vert _ _ _ _ _ a ha hax =>
      simp only [transpose_bar]
      exact HasCut.horiz x y hx hy s a ha hax

private theorem hasCut_transpose_iff {p P₁ P₂ : PartizanChocoBar} :
    HasCut p.transpose P₁ P₂ ↔ HasCut p P₁.transpose P₂.transpose := by
  refine ⟨hasCut_transpose_forward, fun h ↦ ?_⟩
  have h' := hasCut_transpose_forward (p := p.transpose) (by simpa using h)
  simpa using h'

/-- Color-flipping exchanges Left and Right moves: Left can move from `p.flipColor` to `q` if
and only if Right can move from `p` to `q.flipColor`. -/
theorem leftStep_flipColor_iff {p q : PartizanChocoBar} :
    LeftStep p.flipColor q ↔ RightStep p q.flipColor := by
  rw [leftStep_iff_aux, rightStep_iff_aux]
  constructor
  · rintro (⟨hx, hy, hp, rfl⟩ | ⟨P₁, P₂, hcut, hmove⟩)
    · cases p with
      | empty => simp at hp
      | bar x y hx' hy' s =>
        rw [flipColor_bar] at hp
        obtain ⟨rfl, rfl, hs⟩ := PartizanChocoBar.bar.inj hp
        have hs' : s = true := by cases s <;> simp at hs ⊢
        subst hs'
        exact Or.inl ⟨hx', hy', rfl, rfl⟩
    · refine Or.inr ⟨P₁.flipColor, P₂.flipColor, hasCut_flipColor_iff.mp hcut, ?_⟩
      rcases hmove with ⟨hle, rfl⟩ | ⟨hle, rfl⟩
      · exact Or.inl ⟨by simpa using hle, rfl⟩
      · exact Or.inr ⟨by simpa using hle, rfl⟩
  · rintro (⟨hx, hy, rfl, hq⟩ | ⟨P₁, P₂, hcut, hmove⟩)
    · have hq' : q = .empty := by cases q <;> simp at hq ⊢
      subst hq'
      exact Or.inl ⟨hx, hy, rfl, rfl⟩
    · refine Or.inr ⟨P₁.flipColor, P₂.flipColor, hasCut_flipColor_iff.mpr (by simpa using hcut), ?_⟩
      rcases hmove with ⟨hle, hq⟩ | ⟨hle, hq⟩
      · have hq' : q = P₂.flipColor := by rw [← flipColor_flipColor q, hq]
        exact Or.inl ⟨by simpa using hle, hq'⟩
      · have hq' : q = P₁.flipColor := by rw [← flipColor_flipColor q, hq]
        exact Or.inr ⟨by simpa using hle, hq'⟩

/-- Color-flipping exchanges Right and Left moves: Right can move from `p.flipColor` to `q` if
and only if Left can move from `p` to `q.flipColor`. -/
theorem rightStep_flipColor_iff {p q : PartizanChocoBar} :
    RightStep p.flipColor q ↔ LeftStep p q.flipColor := by
  have h := leftStep_flipColor_iff (p := p.flipColor) (q := q.flipColor)
  simpa using h.symm

/-- Transposition commutes with Left moves: Left can move from `p.transpose` to `q` if and only if
Left can move from `p` to `q.transpose`. -/
theorem leftStep_transpose_iff {p q : PartizanChocoBar} :
    LeftStep p.transpose q ↔ LeftStep p q.transpose := by
  rw [leftStep_iff_aux, leftStep_iff_aux]
  constructor
  · rintro (⟨hx, hy, hp, rfl⟩ | ⟨P₁, P₂, hcut, hmove⟩)
    · cases p with
      | empty => simp at hp
      | bar x y hx' hy' s =>
        rw [transpose_bar] at hp
        obtain ⟨rfl, rfl, rfl⟩ := PartizanChocoBar.bar.inj hp
        exact Or.inl ⟨hy', hx', rfl, rfl⟩
    · refine Or.inr ⟨P₁.transpose, P₂.transpose, hasCut_transpose_iff.mp hcut, ?_⟩
      rcases hmove with ⟨hle, rfl⟩ | ⟨hle, rfl⟩
      · exact Or.inl ⟨by simpa using hle, rfl⟩
      · exact Or.inr ⟨by simpa using hle, rfl⟩
  · rintro (⟨hx, hy, rfl, hq⟩ | ⟨P₁, P₂, hcut, hmove⟩)
    · have hq' : q = .empty := by cases q <;> simp at hq ⊢
      subst hq'
      exact Or.inl ⟨hy, hx, rfl, rfl⟩
    · refine Or.inr ⟨P₁.transpose, P₂.transpose, hasCut_transpose_iff.mpr (by simpa using hcut), ?_⟩
      rcases hmove with ⟨hle, hq⟩ | ⟨hle, hq⟩
      · have hq' : q = P₂.transpose := by rw [← transpose_transpose q, hq]
        exact Or.inl ⟨by simpa using hle, hq'⟩
      · have hq' : q = P₁.transpose := by rw [← transpose_transpose q, hq]
        exact Or.inr ⟨by simpa using hle, hq'⟩

/-- Transposition commutes with Right moves: Right can move from `p.transpose` to `q` if and only
if Right can move from `p` to `q.transpose`. -/
theorem rightStep_transpose_iff {p q : PartizanChocoBar} :
    RightStep p.transpose q ↔ RightStep p q.transpose := by
  have h1 := rightStep_flipColor_iff (p := p.transpose.flipColor) (q := q)
  rw [flipColor_flipColor, ← flipColor_transpose p] at h1
  have h2 := leftStep_transpose_iff (p := p.flipColor) (q := q.flipColor)
  have h3 : LeftStep p.flipColor q.flipColor.transpose ↔ RightStep p q.transpose := by
    rw [flipColor_transpose q]
    simpa using leftStep_flipColor_iff (p := p) (q := q.transpose.flipColor)
  exact h1.trans (h2.trans h3)

/-! ### 3. Conway pre-game realization and outcome classes -/

/-- Realization of a partizan chocolate bar position `p` as a Conway pre-game in
`SetTheory.PGame.{0}`, where Left options correspond to `LeftStep p q` and Right options
correspond to `RightStep p q`. -/
noncomputable def PartizanChocoBar.toPGame (p : PartizanChocoBar) : SetTheory.PGame.{0} :=
  SetTheory.PGame.mk
    {q : PartizanChocoBar // LeftStep p q}
    {q : PartizanChocoBar // RightStep p q}
    (fun i ↦ i.1.toPGame)
    (fun j ↦ j.1.toPGame)
termination_by p.size
decreasing_by
  · exact size_lt_of_leftStep i.2
  · exact size_lt_of_rightStep j.2

/-- Definitional equation for `PartizanChocoBar.toPGame`. -/
theorem toPGame_def (p : PartizanChocoBar) :
    p.toPGame = SetTheory.PGame.mk
      {q : PartizanChocoBar // LeftStep p q}
      {q : PartizanChocoBar // RightStep p q}
      (fun i ↦ i.1.toPGame)
      (fun j ↦ j.1.toPGame) := by
  rw [PartizanChocoBar.toPGame]

@[simp, grind =]
theorem leftMoves_toPGame (p : PartizanChocoBar) :
    p.toPGame.LeftMoves = {q : PartizanChocoBar // LeftStep p q} := by
  rw [toPGame_def, SetTheory.PGame.leftMoves_mk]

@[simp, grind =]
theorem rightMoves_toPGame (p : PartizanChocoBar) :
    p.toPGame.RightMoves = {q : PartizanChocoBar // RightStep p q} := by
  rw [toPGame_def, SetTheory.PGame.rightMoves_mk]

/-- Canonical equivalence identifying Left moves of `p.toPGame` with legal Left steps from `p`. -/
noncomputable def toLeftMovesToPGame (p : PartizanChocoBar) :
    p.toPGame.LeftMoves ≃ {q : PartizanChocoBar // LeftStep p q} :=
  Equiv.cast (leftMoves_toPGame p)

/-- Canonical equivalence identifying Right moves of `p.toPGame` with legal Right steps from `p`.
-/
noncomputable def toRightMovesToPGame (p : PartizanChocoBar) :
    p.toPGame.RightMoves ≃ {q : PartizanChocoBar // RightStep p q} :=
  Equiv.cast (rightMoves_toPGame p)

@[grind =]
theorem toPGame_moveLeft' {p : PartizanChocoBar} (i : p.toPGame.LeftMoves) :
    p.toPGame.moveLeft i = (toLeftMovesToPGame p i).1.toPGame :=
  SetTheory.PGame.moveLeft_of_eq_mk (toPGame_def p) (leftMoves_toPGame p) i

@[simp, grind =]
theorem toPGame_moveLeft {p : PartizanChocoBar} (q : {q : PartizanChocoBar // LeftStep p q}) :
    p.toPGame.moveLeft ((toLeftMovesToPGame p).symm q) = q.1.toPGame := by
  rw [toPGame_moveLeft', Equiv.apply_symm_apply]

@[grind =]
theorem toPGame_moveRight' {p : PartizanChocoBar} (j : p.toPGame.RightMoves) :
    p.toPGame.moveRight j = (toRightMovesToPGame p j).1.toPGame :=
  SetTheory.PGame.moveRight_of_eq_mk (toPGame_def p) (rightMoves_toPGame p) j

@[simp, grind =]
theorem toPGame_moveRight {p : PartizanChocoBar} (q : {q : PartizanChocoBar // RightStep p q}) :
    p.toPGame.moveRight ((toRightMovesToPGame p).symm q) = q.1.toPGame := by
  rw [toPGame_moveRight', Equiv.apply_symm_apply]

private theorem forall_leftMoves_toPGame {p : PartizanChocoBar} {P : p.toPGame.LeftMoves → Prop} :
    (∀ i, P i) ↔
      ∀ q : {q : PartizanChocoBar // LeftStep p q}, P ((toLeftMovesToPGame p).symm q) :=
  (toLeftMovesToPGame p).symm.forall_congr_right.symm

private theorem exists_leftMoves_toPGame {p : PartizanChocoBar} {P : p.toPGame.LeftMoves → Prop} :
    (∃ i, P i) ↔
      ∃ q : {q : PartizanChocoBar // LeftStep p q}, P ((toLeftMovesToPGame p).symm q) :=
  (toLeftMovesToPGame p).symm.exists_congr_right.symm

private theorem forall_rightMoves_toPGame {p : PartizanChocoBar} {P : p.toPGame.RightMoves → Prop} :
    (∀ j, P j) ↔
      ∀ q : {q : PartizanChocoBar // RightStep p q}, P ((toRightMovesToPGame p).symm q) :=
  (toRightMovesToPGame p).symm.forall_congr_right.symm

private theorem exists_rightMoves_toPGame {p : PartizanChocoBar} {P : p.toPGame.RightMoves → Prop} :
    (∃ j, P j) ↔
      ∃ q : {q : PartizanChocoBar // RightStep p q}, P ((toRightMovesToPGame p).symm q) :=
  (toRightMovesToPGame p).symm.exists_congr_right.symm

/-- Structural relabelling identifying the empty chocolate bar `PartizanChocoBar.empty.toPGame`
with the zero pre-game `0`. -/
noncomputable def toPGame_empty :
    SetTheory.PGame.Relabelling PartizanChocoBar.empty.toPGame 0 :=
  SetTheory.PGame.Relabelling.mk
    { toFun := fun i ↦ False.elim (leftStep_empty_iff.mp (toLeftMovesToPGame .empty i).2)
      invFun := PEmpty.elim
      left_inv := fun i ↦ False.elim (leftStep_empty_iff.mp (toLeftMovesToPGame .empty i).2)
      right_inv := isEmptyElim }
    { toFun := fun j ↦ False.elim (rightStep_empty_iff.mp (toRightMovesToPGame .empty j).2)
      invFun := PEmpty.elim
      left_inv := fun j ↦ False.elim (rightStep_empty_iff.mp (toRightMovesToPGame .empty j).2)
      right_inv := isEmptyElim }
    (fun i ↦ False.elim (leftStep_empty_iff.mp (toLeftMovesToPGame .empty i).2))
    isEmptyElim

/-- Structural relabelling identifying the `1 × 1` white chocolate bar `(1, 1, false)` with the
unit pre-game `1`. -/
noncomputable def toPGame_one_one_false (hx hy : 1 ≤ 1) :
    SetTheory.PGame.Relabelling (PartizanChocoBar.bar 1 1 hx hy false).toPGame 1 :=
  SetTheory.PGame.Relabelling.mk
    { toFun := fun _ ↦ PUnit.unit
      invFun := fun _ ↦ (toLeftMovesToPGame (.bar 1 1 hx hy false)).symm
        ⟨.empty, LeftStep.eatOne hx hy⟩
      left_inv := fun i ↦ by
        obtain ⟨q, rfl⟩ := (toLeftMovesToPGame (.bar 1 1 hx hy false)).symm.surjective i
        obtain ⟨q', hq'⟩ := q
        have hqe : q' = .empty := leftStep_one_one_false_iff.mp hq'
        subst hqe
        rfl
      right_inv := fun ⟨⟩ ↦ rfl }
    { toFun := fun j ↦ False.elim
        (rightStep_one_one_false_iff.mp (toRightMovesToPGame (.bar 1 1 hx hy false) j).2)
      invFun := PEmpty.elim
      left_inv := fun j ↦ False.elim
        (rightStep_one_one_false_iff.mp (toRightMovesToPGame (.bar 1 1 hx hy false) j).2)
      right_inv := isEmptyElim }
    (fun i ↦ by
      rw [toPGame_moveLeft', SetTheory.PGame.one_moveLeft]
      have hqe : (toLeftMovesToPGame (.bar 1 1 hx hy false) i).1 = .empty :=
        leftStep_one_one_false_iff.mp (toLeftMovesToPGame (.bar 1 1 hx hy false) i).2
      rw [hqe]
      exact toPGame_empty)
    isEmptyElim

/-- Negating the Conway pre-game of a chocolate bar is structurally relabelled to the Conway
pre-game of its color-flipped bar. -/
noncomputable def relabelling_neg_toPGame (p : PartizanChocoBar) :
    SetTheory.PGame.Relabelling (-p.toPGame) p.flipColor.toPGame :=
  let stepLR : {q : PartizanChocoBar // RightStep p q} ≃
      {q : PartizanChocoBar // LeftStep p.flipColor q} :=
    { toFun := fun ⟨q, hq⟩ ↦ ⟨q.flipColor, leftStep_flipColor_iff.mpr (by simpa using hq)⟩
      invFun := fun ⟨q, hq⟩ ↦ ⟨q.flipColor, leftStep_flipColor_iff.mp hq⟩
      left_inv := fun ⟨q, _⟩ ↦ by ext; exact flipColor_flipColor q
      right_inv := fun ⟨q, _⟩ ↦ by ext; exact flipColor_flipColor q }
  let stepRL : {q : PartizanChocoBar // LeftStep p q} ≃
      {q : PartizanChocoBar // RightStep p.flipColor q} :=
    { toFun := fun ⟨q, hq⟩ ↦ ⟨q.flipColor, rightStep_flipColor_iff.mpr (by simpa using hq)⟩
      invFun := fun ⟨q, hq⟩ ↦ ⟨q.flipColor, rightStep_flipColor_iff.mp hq⟩
      left_inv := fun ⟨q, _⟩ ↦ by ext; exact flipColor_flipColor q
      right_inv := fun ⟨q, _⟩ ↦ by ext; exact flipColor_flipColor q }
  let L : (-p.toPGame).LeftMoves ≃ p.flipColor.toPGame.LeftMoves :=
    SetTheory.PGame.toLeftMovesNeg.trans
      ((toRightMovesToPGame p).trans (stepLR.trans (toLeftMovesToPGame p.flipColor).symm))
  let R : (-p.toPGame).RightMoves ≃ p.flipColor.toPGame.RightMoves :=
    SetTheory.PGame.toRightMovesNeg.trans
      ((toLeftMovesToPGame p).trans (stepRL.trans (toRightMovesToPGame p.flipColor).symm))
  SetTheory.PGame.Relabelling.mk L R
    (fun i ↦ by
      rw [SetTheory.PGame.moveLeft_neg', toPGame_moveRight']
      dsimp only [L, Equiv.trans_apply, stepLR]
      rw [toPGame_moveLeft]
      exact relabelling_neg_toPGame (toRightMovesToPGame p (SetTheory.PGame.toLeftMovesNeg i)).1)
    (fun j ↦ by
      rcases hq' : toRightMovesToPGame p.flipColor j with ⟨q, hq⟩
      have hj : (toRightMovesToPGame p.flipColor).symm ⟨q, hq⟩ = j := by
        rw [← hq', Equiv.symm_apply_apply]
      rw [← hj, toPGame_moveRight]
      dsimp only [R, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
      rw [SetTheory.PGame.moveRight_neg', Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, toPGame_moveLeft]
      have hsub : (stepRL.symm ⟨q, hq⟩).1 = q.flipColor := rfl
      rw [hsub]
      simpa only [flipColor_flipColor] using relabelling_neg_toPGame q.flipColor)
termination_by p.size
decreasing_by
  · exact size_lt_of_rightStep (toRightMovesToPGame p (SetTheory.PGame.toLeftMovesNeg i)).2
  · rw [size_flipColor, ← size_flipColor p]
    exact size_lt_of_rightStep hq

/-- Structural relabelling identifying the `1 × 1` black chocolate bar `(1, 1, true)` with `-1`. -/
noncomputable def toPGame_one_one_true (hx hy : 1 ≤ 1) :
    SetTheory.PGame.Relabelling (PartizanChocoBar.bar 1 1 hx hy true).toPGame (-1) :=
  (relabelling_neg_toPGame (.bar 1 1 hx hy false)).symm.trans
    (toPGame_one_one_false hx hy).negCongr

/-- Transposing a chocolate bar produces a structurally relabelled Conway pre-game. -/
noncomputable def relabelling_transpose_toPGame (p : PartizanChocoBar) :
    SetTheory.PGame.Relabelling p.transpose.toPGame p.toPGame :=
  let stepL : {q : PartizanChocoBar // LeftStep p.transpose q} ≃
      {q : PartizanChocoBar // LeftStep p q} :=
    { toFun := fun ⟨q, hq⟩ ↦ ⟨q.transpose, leftStep_transpose_iff.mp hq⟩
      invFun := fun ⟨q, hq⟩ ↦ ⟨q.transpose, leftStep_transpose_iff.mpr (by simpa using hq)⟩
      left_inv := fun ⟨q, _⟩ ↦ by ext; exact transpose_transpose q
      right_inv := fun ⟨q, _⟩ ↦ by ext; exact transpose_transpose q }
  let stepR : {q : PartizanChocoBar // RightStep p.transpose q} ≃
      {q : PartizanChocoBar // RightStep p q} :=
    { toFun := fun ⟨q, hq⟩ ↦ ⟨q.transpose, rightStep_transpose_iff.mp hq⟩
      invFun := fun ⟨q, hq⟩ ↦ ⟨q.transpose, rightStep_transpose_iff.mpr (by simpa using hq)⟩
      left_inv := fun ⟨q, _⟩ ↦ by ext; exact transpose_transpose q
      right_inv := fun ⟨q, _⟩ ↦ by ext; exact transpose_transpose q }
  let L : p.transpose.toPGame.LeftMoves ≃ p.toPGame.LeftMoves :=
    (toLeftMovesToPGame p.transpose).trans (stepL.trans (toLeftMovesToPGame p).symm)
  let R : p.transpose.toPGame.RightMoves ≃ p.toPGame.RightMoves :=
    (toRightMovesToPGame p.transpose).trans (stepR.trans (toRightMovesToPGame p).symm)
  SetTheory.PGame.Relabelling.mk L R
    (fun i ↦ by
      rw [toPGame_moveLeft']
      dsimp only [L, Equiv.trans_apply, stepL]
      rw [toPGame_moveLeft]
      exact (relabelling_transpose_toPGame (toLeftMovesToPGame p.transpose i).1).symm)
    (fun j ↦ by
      let q := toRightMovesToPGame p j
      have hj : (toRightMovesToPGame p).symm q = j := Equiv.symm_apply_apply _ _
      rw [← hj, toPGame_moveRight]
      dsimp only [R, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
      rw [Equiv.apply_symm_apply, toPGame_moveRight]
      dsimp only [stepR]
      exact relabelling_transpose_toPGame q.1)
termination_by p.size
decreasing_by
  · rw [← size_transpose p]
    exact size_lt_of_leftStep (toLeftMovesToPGame p.transpose i).2
  · exact size_lt_of_rightStep (toRightMovesToPGame p j).2

/-- A chocolate bar `p` is a `P`-position (previous-player win) when `p.toPGame.Equiv 0`. -/
def IsPPosition (p : PartizanChocoBar) : Prop := p.toPGame.Equiv 0

/-- A chocolate bar `p` is an `N`-position (next-player win) when `p.toPGame.Fuzzy 0`. -/
def IsNPosition (p : PartizanChocoBar) : Prop := p.toPGame.Fuzzy 0

/-- A chocolate bar `p` is an `L`-position (Left win) when `0 < p.toPGame`. -/
def IsLPosition (p : PartizanChocoBar) : Prop := 0 < p.toPGame

/-- A chocolate bar `p` is an `R`-position (Right win) when `p.toPGame < 0`. -/
def IsRPosition (p : PartizanChocoBar) : Prop := p.toPGame < 0

/-- Definitional unfolding of `IsPPosition`. -/
theorem isPPosition_def (p : PartizanChocoBar) : IsPPosition p = p.toPGame.Equiv 0 := rfl

/-- Definitional unfolding of `IsNPosition`. -/
theorem isNPosition_def (p : PartizanChocoBar) : IsNPosition p = p.toPGame.Fuzzy 0 := rfl

/-- Definitional unfolding of `IsLPosition`. -/
theorem isLPosition_def (p : PartizanChocoBar) : IsLPosition p = (0 < p.toPGame) := rfl

/-- Definitional unfolding of `IsRPosition`. -/
theorem isRPosition_def (p : PartizanChocoBar) : IsRPosition p = (p.toPGame < 0) := rfl

/-- Equivalence characterization of `IsPPosition`. -/
theorem isPPosition_iff_equiv_zero (p : PartizanChocoBar) :
    IsPPosition p ↔ p.toPGame.Equiv 0 := Iff.rfl

/-- Equivalence characterization of `IsNPosition`. -/
theorem isNPosition_iff_fuzzy_zero (p : PartizanChocoBar) :
    IsNPosition p ↔ p.toPGame.Fuzzy 0 := Iff.rfl

/-- Equivalence characterization of `IsLPosition`. -/
theorem isLPosition_iff_zero_lt (p : PartizanChocoBar) :
    IsLPosition p ↔ 0 < p.toPGame := Iff.rfl

/-- Equivalence characterization of `IsRPosition`. -/
theorem isRPosition_iff_lt_zero (p : PartizanChocoBar) :
    IsRPosition p ↔ p.toPGame < 0 := Iff.rfl

/-- Every chocolate bar position belongs to at least one of the four outcome classes `P`, `N`,
`L`, or `R`. -/
theorem outcome_partition (p : PartizanChocoBar) :
    IsPPosition p ∨ IsNPosition p ∨ IsLPosition p ∨ IsRPosition p := by
  rcases SetTheory.PGame.zero_lt_or_lt_zero_or_equiv_zero_or_fuzzy_zero p.toPGame with
    h | h | h | h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

/-- Mutual exclusion of the remaining three outcome classes when `IsPPosition p` holds. -/
theorem outcome_disjoint_of_isPPosition {p : PartizanChocoBar} (h : IsPPosition p) :
    ¬ IsNPosition p ∧ ¬ IsLPosition p ∧ ¬ IsRPosition p :=
  have hd := SetTheory.PGame.outcome_disjoint_of_equiv_zero h
  ⟨hd.2.2, hd.1, hd.2.1⟩

/-- Mutual exclusion of the remaining three outcome classes when `IsNPosition p` holds. -/
theorem outcome_disjoint_of_isNPosition {p : PartizanChocoBar} (h : IsNPosition p) :
    ¬ IsPPosition p ∧ ¬ IsLPosition p ∧ ¬ IsRPosition p :=
  have hd := SetTheory.PGame.outcome_disjoint_of_fuzzy_zero h
  ⟨hd.2.2, hd.1, hd.2.1⟩

/-- Mutual exclusion of the remaining three outcome classes when `IsLPosition p` holds. -/
theorem outcome_disjoint_of_isLPosition {p : PartizanChocoBar} (h : IsLPosition p) :
    ¬ IsPPosition p ∧ ¬ IsNPosition p ∧ ¬ IsRPosition p :=
  have hd := SetTheory.PGame.outcome_disjoint_of_zero_lt h
  ⟨hd.2.1, hd.2.2, hd.1⟩

/-- Mutual exclusion of the remaining three outcome classes when `IsRPosition p` holds. -/
theorem outcome_disjoint_of_isRPosition {p : PartizanChocoBar} (h : IsRPosition p) :
    ¬ IsPPosition p ∧ ¬ IsNPosition p ∧ ¬ IsLPosition p :=
  have hd := SetTheory.PGame.outcome_disjoint_of_lt_zero h
  ⟨hd.2.1, hd.2.2, hd.1⟩

/-- A `P`-position is not an `N`-position. -/
theorem not_isNPosition_of_isPPosition {p : PartizanChocoBar} (h : IsPPosition p) :
    ¬ IsNPosition p := (outcome_disjoint_of_isPPosition h).1

/-- A `P`-position is not an `L`-position. -/
theorem not_isLPosition_of_isPPosition {p : PartizanChocoBar} (h : IsPPosition p) :
    ¬ IsLPosition p := (outcome_disjoint_of_isPPosition h).2.1

/-- A `P`-position is not an `R`-position. -/
theorem not_isRPosition_of_isPPosition {p : PartizanChocoBar} (h : IsPPosition p) :
    ¬ IsRPosition p := (outcome_disjoint_of_isPPosition h).2.2

/-- An `N`-position is not a `P`-position. -/
theorem not_isPPosition_of_isNPosition {p : PartizanChocoBar} (h : IsNPosition p) :
    ¬ IsPPosition p := (outcome_disjoint_of_isNPosition h).1

/-- An `N`-position is not an `L`-position. -/
theorem not_isLPosition_of_isNPosition {p : PartizanChocoBar} (h : IsNPosition p) :
    ¬ IsLPosition p := (outcome_disjoint_of_isNPosition h).2.1

/-- An `N`-position is not an `R`-position. -/
theorem not_isRPosition_of_isNPosition {p : PartizanChocoBar} (h : IsNPosition p) :
    ¬ IsRPosition p := (outcome_disjoint_of_isNPosition h).2.2

/-- An `L`-position is not a `P`-position. -/
theorem not_isPPosition_of_isLPosition {p : PartizanChocoBar} (h : IsLPosition p) :
    ¬ IsPPosition p := (outcome_disjoint_of_isLPosition h).1

/-- An `L`-position is not an `N`-position. -/
theorem not_isNPosition_of_isLPosition {p : PartizanChocoBar} (h : IsLPosition p) :
    ¬ IsNPosition p := (outcome_disjoint_of_isLPosition h).2.1

/-- An `L`-position is not an `R`-position. -/
theorem not_isRPosition_of_isLPosition {p : PartizanChocoBar} (h : IsLPosition p) :
    ¬ IsRPosition p := (outcome_disjoint_of_isLPosition h).2.2

/-- An `R`-position is not a `P`-position. -/
theorem not_isPPosition_of_isRPosition {p : PartizanChocoBar} (h : IsRPosition p) :
    ¬ IsPPosition p := (outcome_disjoint_of_isRPosition h).1

/-- An `R`-position is not an `N`-position. -/
theorem not_isNPosition_of_isRPosition {p : PartizanChocoBar} (h : IsRPosition p) :
    ¬ IsNPosition p := (outcome_disjoint_of_isRPosition h).2.1

/-- An `R`-position is not an `L`-position. -/
theorem not_isLPosition_of_isRPosition {p : PartizanChocoBar} (h : IsRPosition p) :
    ¬ IsLPosition p := (outcome_disjoint_of_isRPosition h).2.2

private theorem lf_zero_iff_outcome (q : PartizanChocoBar) :
    SetTheory.PGame.LF q.toPGame 0 ↔ IsRPosition q ∨ IsNPosition q := by
  rw [SetTheory.PGame.lf_iff_not_ge, isRPosition_def, isNPosition_def,
    SetTheory.PGame.lt_iff_le_and_lf, SetTheory.PGame.fuzzy_iff_not_le_and_not_ge,
    SetTheory.PGame.lf_iff_not_ge]
  tauto

private theorem zero_lf_iff_outcome (q : PartizanChocoBar) :
    SetTheory.PGame.LF 0 q.toPGame ↔ IsLPosition q ∨ IsNPosition q := by
  rw [SetTheory.PGame.lf_iff_not_ge, isLPosition_def, isNPosition_def,
    SetTheory.PGame.lt_iff_le_and_lf, SetTheory.PGame.fuzzy_iff_not_le_and_not_ge,
    SetTheory.PGame.lf_iff_not_ge]
  tauto

private theorem zero_le_iff_outcome (q : PartizanChocoBar) :
    0 ≤ q.toPGame ↔ IsLPosition q ∨ IsPPosition q := by
  rw [isLPosition_def, isPPosition_def, SetTheory.PGame.lt_iff_le_and_lf,
    SetTheory.PGame.equiv_iff_le_and_ge, SetTheory.PGame.lf_iff_not_ge]
  tauto

private theorem le_zero_iff_outcome (q : PartizanChocoBar) :
    q.toPGame ≤ 0 ↔ IsRPosition q ∨ IsPPosition q := by
  rw [isRPosition_def, isPPosition_def, SetTheory.PGame.lt_iff_le_and_lf,
    SetTheory.PGame.equiv_iff_le_and_ge, SetTheory.PGame.lf_iff_not_ge]
  tauto

/-- Recursive characterization of `P`-positions: `p` is a `P`-position iff every Left move leads
to an `R`- or `N`-position and every Right move leads to an `L`- or `N`-position. -/
theorem isPPosition_iff (p : PartizanChocoBar) :
    IsPPosition p ↔
      (∀ q, LeftStep p q → IsRPosition q ∨ IsNPosition q) ∧
      (∀ q, RightStep p q → IsLPosition q ∨ IsNPosition q) := by
  rw [isPPosition_def, SetTheory.PGame.equiv_zero_iff,
    forall_leftMoves_toPGame, forall_rightMoves_toPGame]
  simp only [toPGame_moveLeft, toPGame_moveRight, lf_zero_iff_outcome, zero_lf_iff_outcome,
    Subtype.forall]

/-- Recursive characterization of `N`-positions: `p` is an `N`-position iff Left has a move to an
`L`- or `P`-position and Right has a move to an `R`- or `P`-position. -/
theorem isNPosition_iff (p : PartizanChocoBar) :
    IsNPosition p ↔
      (∃ q, LeftStep p q ∧ (IsLPosition q ∨ IsPPosition q)) ∧
      (∃ q, RightStep p q ∧ (IsRPosition q ∨ IsPPosition q)) := by
  rw [isNPosition_def, SetTheory.PGame.fuzzy_zero_iff,
    exists_leftMoves_toPGame, exists_rightMoves_toPGame]
  simp only [toPGame_moveLeft, toPGame_moveRight, zero_le_iff_outcome, le_zero_iff_outcome,
    Subtype.exists, exists_prop]

/-- Recursive characterization of `L`-positions: `p` is an `L`-position iff Left has a move to an
`L`- or `P`-position and every Right move leads to an `L`- or `N`-position. -/
theorem isLPosition_iff (p : PartizanChocoBar) :
    IsLPosition p ↔
      (∃ q, LeftStep p q ∧ (IsLPosition q ∨ IsPPosition q)) ∧
      (∀ q, RightStep p q → IsLPosition q ∨ IsNPosition q) := by
  rw [isLPosition_def, SetTheory.PGame.zero_lt_iff, and_comm,
    exists_leftMoves_toPGame, forall_rightMoves_toPGame]
  simp only [toPGame_moveLeft, toPGame_moveRight, zero_le_iff_outcome, zero_lf_iff_outcome,
    Subtype.exists, Subtype.forall, exists_prop]

/-- Recursive characterization of `R`-positions: `p` is an `R`-position iff every Left move leads
to an `R`- or `N`-position and Right has a move to an `R`- or `P`-position. -/
theorem isRPosition_iff (p : PartizanChocoBar) :
    IsRPosition p ↔
      (∀ q, LeftStep p q → IsRPosition q ∨ IsNPosition q) ∧
      (∃ q, RightStep p q ∧ (IsRPosition q ∨ IsPPosition q)) := by
  rw [isRPosition_def, SetTheory.PGame.lt_zero_iff,
    forall_leftMoves_toPGame, exists_rightMoves_toPGame]
  simp only [toPGame_moveLeft, toPGame_moveRight, lf_zero_iff_outcome, le_zero_iff_outcome,
    Subtype.forall, Subtype.exists, exists_prop]

/-- Conway equivalence identifying `PartizanChocoBar.empty.toPGame` with `0`. -/
theorem toPGame_empty_equiv : PartizanChocoBar.empty.toPGame.Equiv 0 :=
  toPGame_empty.equiv

/-- Conway equivalence identifying `(PartizanChocoBar.bar 1 1 hx hy false).toPGame` with `1`. -/
theorem toPGame_one_one_false_equiv (hx hy : 1 ≤ 1) :
    (PartizanChocoBar.bar 1 1 hx hy false).toPGame.Equiv 1 :=
  (toPGame_one_one_false hx hy).equiv

/-- Conway equivalence identifying `(PartizanChocoBar.bar 1 1 hx hy true).toPGame` with `-1`. -/
theorem toPGame_one_one_true_equiv (hx hy : 1 ≤ 1) :
    (PartizanChocoBar.bar 1 1 hx hy true).toPGame.Equiv (-1) :=
  (toPGame_one_one_true hx hy).equiv

/-- The empty chocolate bar is a `P`-position. -/
theorem isPPosition_empty : IsPPosition .empty :=
  toPGame_empty.equiv

/-- The `1 × 1` white chocolate bar `(1, 1, false)` is an `L`-position. -/
theorem isLPosition_one_one_false (hx hy : 1 ≤ 1) :
    IsLPosition (.bar 1 1 hx hy false) :=
  ((SetTheory.PGame.Equiv.refl 0).lt_congr (toPGame_one_one_false hx hy).symm.equiv).mp
    SetTheory.PGame.zero_lt_one

/-- The `1 × 1` black chocolate bar `(1, 1, true)` is an `R`-position. -/
theorem isRPosition_one_one_true (hx hy : 1 ≤ 1) :
    IsRPosition (.bar 1 1 hx hy true) :=
  ((toPGame_one_one_true hx hy).symm.equiv.lt_congr (SetTheory.PGame.Equiv.refl 0)).mp
    SetTheory.PGame.neg_one_lt_zero

@[simp]
theorem isLPosition_flipColor_iff (p : PartizanChocoBar) :
    IsLPosition p.flipColor ↔ IsRPosition p := by
  rw [isLPosition_def, isRPosition_def]
  have heq := (relabelling_neg_toPGame p).equiv
  rw [← (SetTheory.PGame.Equiv.refl 0).lt_congr heq]
  conv_lhs => rw [← SetTheory.PGame.neg_zero]
  exact SetTheory.PGame.neg_lt_neg_iff

@[simp]
theorem isRPosition_flipColor_iff (p : PartizanChocoBar) :
    IsRPosition p.flipColor ↔ IsLPosition p := by
  have h := isLPosition_flipColor_iff p.flipColor
  simpa using h.symm

@[simp]
theorem isPPosition_flipColor_iff (p : PartizanChocoBar) :
    IsPPosition p.flipColor ↔ IsPPosition p := by
  rw [isPPosition_def, isPPosition_def]
  have heq : (-p.toPGame).Equiv p.flipColor.toPGame := (relabelling_neg_toPGame p).equiv
  have hneg : (-p.toPGame).Equiv 0 ↔ p.toPGame.Equiv 0 := by
    conv_lhs => rw [← SetTheory.PGame.neg_zero]
    exact SetTheory.PGame.neg_equiv_neg_iff
  exact ⟨fun h ↦ hneg.mp (heq.trans h), fun h ↦ heq.symm.trans (hneg.mpr h)⟩

@[simp]
theorem isNPosition_flipColor_iff (p : PartizanChocoBar) :
    IsNPosition p.flipColor ↔ IsNPosition p := by
  rw [isNPosition_def, isNPosition_def]
  have heq := (relabelling_neg_toPGame p).equiv
  rw [heq.symm.fuzzy_congr (SetTheory.PGame.Equiv.refl 0)]
  conv_lhs => rw [← SetTheory.PGame.neg_zero]
  exact SetTheory.PGame.neg_fuzzy_neg_iff

@[simp]
theorem isPPosition_transpose_iff (p : PartizanChocoBar) :
    IsPPosition p.transpose ↔ IsPPosition p :=
  have heq : p.transpose.toPGame.Equiv p.toPGame := (relabelling_transpose_toPGame p).equiv
  ⟨fun h ↦ heq.symm.trans h, fun h ↦ heq.trans h⟩

@[simp]
theorem isNPosition_transpose_iff (p : PartizanChocoBar) :
    IsNPosition p.transpose ↔ IsNPosition p :=
  (relabelling_transpose_toPGame p).equiv.fuzzy_congr (SetTheory.PGame.Equiv.refl 0)

@[simp]
theorem isLPosition_transpose_iff (p : PartizanChocoBar) :
    IsLPosition p.transpose ↔ IsLPosition p :=
  (SetTheory.PGame.Equiv.refl 0).lt_congr (relabelling_transpose_toPGame p).equiv

@[simp]
theorem isRPosition_transpose_iff (p : PartizanChocoBar) :
    IsRPosition p.transpose ↔ IsRPosition p :=
  (relabelling_transpose_toPGame p).equiv.lt_congr (SetTheory.PGame.Equiv.refl 0)

end Papers.arxiv_2308_06694
