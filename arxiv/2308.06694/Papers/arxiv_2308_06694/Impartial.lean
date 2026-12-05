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

public import PaperLib.Combinatorics.ImpartialGame.MaxNim
public import PaperLib.Combinatorics.ImpartialGame.ChocolateBar

import Batteries.Data.Nat.Bitwise
import Mathlib.Data.Nat.Bitwise

/-!
# Impartial Restricted Chocolate Bar Games and Maximum Nim

This module formalizes Sections 1, 2, and 3 of Ryohei Miyadera, Shoei Takahashi, Aoi Murakami,
Akito Tsujii, and Hikaru Manabe, *"Impartial and Partizan Restricted Chocolate Bar Games"*
(`arXiv:2308.06694v1`):

1. **Nim-sum, Maximum Nim, and Levine's Lemma (Sections 1–2)**:
   - Binary exclusive-or `nimSum` on `ℕ` with `@[simp]` unfolding `nimSum_def`, cancellation
     `nimSum_self`, and vanishing characterization `nimSum_eq_zero_iff`.
   - `maxNimGrundy` for Maximum Nim (`Digraph.maxNim f`), Levine's plateau and jump recurrences
     `levine_maxNim_eq_of_eq` and `levine_maxNim_eq_of_lt` under sublinear rule functions
     (`f 0 = 0` and `f (m - 1) ≤ f m ≤ f (m - 1) + 1` for `m ≥ 1`), and the `2`-adic Grundy
     evaluation `maxNimHalfGrundy_two_mul`, `maxNimHalfGrundy_two_pow_mul_sub_one`, and fiber
     characterization `mem_grundyFiber_iff_maxNimHalfGrundy_eq` for Half-Pile Maximum Nim
     (`halfRule x = x / 2`).
2. **Impartial Restricted Chocolate Bar Game (Section 3)**:
   - Rectangular chocolate bars `ImpartialChocoBar` with positive dimensions `height, width ≥ 1` and
     area `ImpartialChocoBar.size`, equipped with the cut-and-eat game digraph
     `impartialChocoDigraph` in which a player cuts along any horizontal or vertical groove and eats
     the smaller piece (or either piece when equal).
   - Terminal position characterization `impartialChocoDigraph_isSink_iff` (`(1, 1)`), reverse-move
     well-foundedness `impartialChocoDigraph_wellFounded_flip`, out-local finiteness
     `impartialChocoDigraph_isOutLocallyFinite`, forward closure `posPair_forward_closed`, and an
     explicit digraph isomorphism `impartialChocoIsoCartSum` onto the positive-coordinate induced
     subdigraph of `Digraph.maxNimHalf.cartSum Digraph.maxNimHalf`.
   - Sprague–Grundy Nim-sum formula `impartialChocoGrundy_eq_nimSum`, P-position equivalence
     `impartialChocoGrundy_eq_zero_iff_isPPosition`, repaired Grundy fiber characterization
     `impartialChocoGrundy_eq_iff` / `impartialChocoGrundy_set_eq` / `nat_maxNimHalf_sum_set_eq`
     together with counterexamples `grundyforchoco_inter_empty` and `grundyforchoco_zero_mem` to
     the raw `.tex` formula, the closed-form P-position characterization
     `isPPosition_iff_mem_impartialPSet` for `impartialPSet`, and concrete benchmark witnesses
     `impartialChoco_benchmark_witness`.

## Main declarations

- `nimSum`, `nimSum_def`, `nimSum_self`, `nimSum_eq_zero_iff`
- `maxNimGrundy`, `maxNimGrundy_def`, `levine_maxNim_eq_of_eq`, `levine_maxNim_eq_of_lt`,
  `halfRule`, `halfRule_def`, `maxNimHalfGrundy`, `maxNimHalfGrundy_def`,
  `maxNimHalfGrundy_two_mul`, `maxNimHalfGrundy_two_pow_mul_sub_one`, `grundyFiber`,
  `grundyFiber_def`, `mem_grundyFiber_iff_maxNimHalfGrundy_eq`
- `ImpartialChocoBar`, `ImpartialChocoBar.size`, `ImpartialChocoBar.size_def`,
  `impartialChocoDigraph`, `impartialChocoDigraph_def`, `impartialChocoDigraph_adj_iff`,
  `impartialChocoDigraph_isSink_iff`, `impartialChocoDigraph_wellFounded_flip`,
  `impartialChocoDigraph_isOutLocallyFinite`, `posPair_forward_closed`,
  `impartialChocoIsoCartSum`, `impartialChocoGrundy`, `impartialChocoGrundy_def`,
  `impartialChocoGrundy_eq_nimSum`, `impartialChocoGrundy_eq_zero_iff_isPPosition`
- `posGrundyFiber`, `posGrundyFiber_def`, `impartialChocoGrundy_eq_iff`,
  `impartialChocoGrundy_set_eq`, `nat_maxNimHalf_sum_set_eq`, `grundyforchoco_inter_empty`,
  `grundyforchoco_zero_mem`, `impartialPSet`, `impartialPSet_def`,
  `isPPosition_iff_mem_impartialPSet`, `impartialChoco_benchmark_witness`

## Source correspondence

- Section 2 (Maximum Nim):
  - Lemma 1: `levine_maxNim_eq_of_eq`, `levine_maxNim_eq_of_lt`.
  - Lemma 2: `maxNimHalfGrundy_two_mul`, `maxNimHalfGrundy_two_pow_mul_sub_one`.
  - Lemma 3: `grundyFiber`, `mem_grundyFiber_iff_maxNimHalfGrundy_eq`.
- Section 3 (Impartial restricted chocolate bar games):
  - Definition 3.1: `ImpartialChocoBar`, `ImpartialChocoBar.size`,
    `impartialChocoDigraph`, `impartialChocoDigraph_isSink_iff`.
  - Theorem 3: `impartialChocoGrundy_eq_nimSum`, `posGrundyFiber`,
    `impartialChocoGrundy_eq_iff`, `impartialChocoGrundy_set_eq`, `nat_maxNimHalf_sum_set_eq`,
    `grundyforchoco_inter_empty`, `grundyforchoco_zero_mem`.
  - Definition 3.2 and Theorem 4: `impartialPSet`,
    `isPPosition_iff_mem_impartialPSet`, `impartialChoco_benchmark_witness`.
-/

@[expose] public section

open Function Relation

namespace Papers.arxiv_2308_06694

/-! ### 1. Nim-Sum, Maximum Nim, and Levine's Lemma -/

section MaximumNim

/-- The Nim-sum (bitwise exclusive-or) of two natural numbers `x` and `y`. -/
def nimSum (x y : ℕ) : ℕ := x ^^^ y

/-- Definitional unfolding of `nimSum`. -/
@[simp]
lemma nimSum_def (x y : ℕ) : nimSum x y = x ^^^ y := rfl

/-- Every natural number is its own Nim-sum inverse: `nimSum x x = 0`. -/
theorem nimSum_self (x : ℕ) : nimSum x x = 0 :=
  Nat.xor_self x

/-- The Nim-sum of `x` and `y` vanishes if and only if `x = y`. -/
theorem nimSum_eq_zero_iff (x y : ℕ) : nimSum x y = 0 ↔ x = y :=
  Nat.xor_eq_zero_iff

/-- The Grundy value of a heap of size `x` in Maximum Nim with move-bound rule `f : ℕ → ℕ`. -/
noncomputable def maxNimGrundy (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  (Digraph.maxNim f).grundy (Digraph.maxNim_wellFounded_flip f)
    (Digraph.maxNim_isOutLocallyFinite f) x

/-- Definitional unfolding of `maxNimGrundy`. -/
lemma maxNimGrundy_def (f : ℕ → ℕ) (x : ℕ) :
    maxNimGrundy f x =
      (Digraph.maxNim f).grundy (Digraph.maxNim_wellFounded_flip f)
        (Digraph.maxNim_isOutLocallyFinite f) x := rfl

/-- **Levine's Lemma (Plateau Case).** For a sublinear rule function `f : ℕ → ℕ` with `f 0 = 0`
and `f (m - 1) ≤ f m ≤ f (m - 1) + 1` for all `m ≥ 1`, whenever `1 ≤ x` and `f x = f (x - 1)`,
the Maximum Nim Grundy value satisfies `maxNimGrundy f x = maxNimGrundy f (x - f x - 1)`. -/
theorem levine_maxNim_eq_of_eq {f : ℕ → ℕ} (hf0 : f 0 = 0)
    (hf : ∀ m : ℕ, 1 ≤ m → f (m - 1) ≤ f m ∧ f m ≤ f (m - 1) + 1)
    {x : ℕ} (hx : 1 ≤ x) (hfeq : f x = f (x - 1)) :
    maxNimGrundy f x = maxNimGrundy f (x - f x - 1) :=
  Digraph.grundy_maxNim_eq_of_eq hf0 hf hx hfeq

/-- **Levine's Lemma (Jump Case).** For a sublinear rule function `f : ℕ → ℕ` with `f 0 = 0` and
`f (m - 1) ≤ f m ≤ f (m - 1) + 1` for all `m ≥ 1`, whenever `1 ≤ x` and `f (x - 1) < f x`, the
Maximum Nim Grundy value satisfies `maxNimGrundy f x = f x`. -/
theorem levine_maxNim_eq_of_lt {f : ℕ → ℕ} (hf0 : f 0 = 0)
    (hf : ∀ m : ℕ, 1 ≤ m → f (m - 1) ≤ f m ∧ f m ≤ f (m - 1) + 1)
    {x : ℕ} (hx : 1 ≤ x) (hflt : f (x - 1) < f x) :
    maxNimGrundy f x = f x :=
  Digraph.grundy_maxNim_eq_of_lt hf0 hf hx hflt

/-- The half-pile Maximum Nim rule function `halfRule x = ⌊x / 2⌋`. -/
def halfRule (x : ℕ) : ℕ := x / 2

/-- Definitional unfolding of `halfRule`. -/
lemma halfRule_def (x : ℕ) : halfRule x = x / 2 := rfl

/-- The Grundy value of a heap of size `x` in Half-Pile Maximum Nim (`halfRule`). -/
noncomputable def maxNimHalfGrundy (x : ℕ) : ℕ :=
  maxNimGrundy halfRule x

/-- Definitional unfolding of `maxNimHalfGrundy`. -/
lemma maxNimHalfGrundy_def (x : ℕ) : maxNimHalfGrundy x = maxNimGrundy halfRule x := rfl

/-- On every even heap size `2 * m`, Half-Pile Maximum Nim has Grundy value `m`. -/
theorem maxNimHalfGrundy_two_mul (m : ℕ) : maxNimHalfGrundy (2 * m) = m :=
  Digraph.grundy_maxNimHalf_two_mul m

/-- For every `k ≥ 1` and `m : ℕ`, Half-Pile Maximum Nim on heap size `2 ^ k * (2 * m + 1) - 1`
has Grundy value `m`. -/
theorem maxNimHalfGrundy_two_pow_mul_sub_one (k m : ℕ) (hk : 1 ≤ k) :
    maxNimHalfGrundy (2 ^ k * (2 * m + 1) - 1) = m :=
  Digraph.grundy_maxNimHalf_two_pow_mul_sub_one k m hk

/-- The `n`-th Grundy fiber `G_n = {2 ^ k * (2 * n + 1) - 1 | k ∈ ℕ}` of Half-Pile Maximum Nim.
-/
def grundyFiber (n : ℕ) : Set ℕ :=
  {x : ℕ | ∃ k : ℕ, x = 2 ^ k * (2 * n + 1) - 1}

/-- Definitional unfolding of `grundyFiber`. -/
lemma grundyFiber_def (n : ℕ) :
    grundyFiber n = {x : ℕ | ∃ k : ℕ, x = 2 ^ k * (2 * n + 1) - 1} := rfl

/-- A heap size `x` belongs to `grundyFiber n` if and only if `maxNimHalfGrundy x = n`. -/
theorem mem_grundyFiber_iff_maxNimHalfGrundy_eq (x n : ℕ) :
    x ∈ grundyFiber n ↔ maxNimHalfGrundy x = n :=
  (Digraph.grundy_maxNimHalf_eq_iff x n).symm

end MaximumNim

/-! ### 2. Impartial Restricted Chocolate Bar Game -/

section ImpartialChocolateBar

/-- A rectangular chocolate bar of positive dimensions `height × width`. -/
@[ext]
structure ImpartialChocoBar : Type where
  /-- Number of rows (vertical height, at least `1`). -/
  height : ℕ
  /-- Number of columns (horizontal width, at least `1`). -/
  width : ℕ
  /-- Positivity of height. -/
  hPos : 1 ≤ height
  /-- Positivity of width. -/
  wPos : 1 ≤ width
  deriving DecidableEq

/-- The total number of unit squares (`height * width`) in an `ImpartialChocoBar`. -/
def ImpartialChocoBar.size (p : ImpartialChocoBar) : ℕ :=
  p.height * p.width

/-- Definitional unfolding of `ImpartialChocoBar.size`. -/
lemma ImpartialChocoBar.size_def (p : ImpartialChocoBar) :
    p.size = p.height * p.width := rfl

/-- The impartial restricted chocolate-bar game digraph on `ImpartialChocoBar`. A player cuts
`(x, y)` horizontally into `(a, y)` and `(x - a, y)` (`1 ≤ a < x`) and eats the smaller piece
(`a ≤ x - a` leaves `(x - a, y)`; `x - a ≤ a` leaves `(a, y)`), or vertically into `(x, c)` and
`(x, y - c)` (`1 ≤ c < y`) and eats the smaller piece (`c ≤ y - c` leaves `(x, y - c)`;
`y - c ≤ c` leaves `(x, c)`). -/
def impartialChocoDigraph : Digraph ImpartialChocoBar where
  Adj p q :=
    (∃ a : ℕ, 1 ≤ a ∧ a < p.height ∧
      ((a ≤ p.height - a ∧ q.height = p.height - a ∧ q.width = p.width) ∨
       (p.height - a ≤ a ∧ q.height = a ∧ q.width = p.width))) ∨
    (∃ c : ℕ, 1 ≤ c ∧ c < p.width ∧
      ((c ≤ p.width - c ∧ q.height = p.height ∧ q.width = p.width - c) ∨
       (p.width - c ≤ c ∧ q.height = p.height ∧ q.width = c)))

/-- Definitional unfolding of `impartialChocoDigraph`. -/
lemma impartialChocoDigraph_def :
    impartialChocoDigraph =
      ⟨fun p q ↦
        (∃ a : ℕ, 1 ≤ a ∧ a < p.height ∧
          ((a ≤ p.height - a ∧ q.height = p.height - a ∧ q.width = p.width) ∨
           (p.height - a ≤ a ∧ q.height = a ∧ q.width = p.width))) ∨
        (∃ c : ℕ, 1 ≤ c ∧ c < p.width ∧
          ((c ≤ p.width - c ∧ q.height = p.height ∧ q.width = p.width - c) ∨
           (p.width - c ≤ c ∧ q.height = p.height ∧ q.width = c)))⟩ := rfl

/-- Adjacency characterization for `impartialChocoDigraph`. -/
@[simp, grind =]
theorem impartialChocoDigraph_adj_iff {p q : ImpartialChocoBar} :
    impartialChocoDigraph.Adj p q ↔
      (∃ a : ℕ, 1 ≤ a ∧ a < p.height ∧
        ((a ≤ p.height - a ∧ q.height = p.height - a ∧ q.width = p.width) ∨
         (p.height - a ≤ a ∧ q.height = a ∧ q.width = p.width))) ∨
      (∃ c : ℕ, 1 ≤ c ∧ c < p.width ∧
        ((c ≤ p.width - c ∧ q.height = p.height ∧ q.width = p.width - c) ∨
         (p.width - c ≤ c ∧ q.height = p.height ∧ q.width = c))) := .rfl

/-- Equivalence between the coordinate cut-and-eat condition in `impartialChocoDigraph` and
direct area (`size`) comparison of the two resulting sub-bars. -/
theorem impartialChocoDigraph_adj_iff_size {p q : ImpartialChocoBar} :
    impartialChocoDigraph.Adj p q ↔
      (∃ a : ℕ, 1 ≤ a ∧ a < p.height ∧
        ((a * p.width ≤ (p.height - a) * p.width ∧
            q.height = p.height - a ∧ q.width = p.width) ∨
         ((p.height - a) * p.width ≤ a * p.width ∧
            q.height = a ∧ q.width = p.width))) ∨
      (∃ c : ℕ, 1 ≤ c ∧ c < p.width ∧
        ((p.height * c ≤ p.height * (p.width - c) ∧
            q.height = p.height ∧ q.width = p.width - c) ∨
         (p.height * (p.width - c) ≤ p.height * c ∧
            q.height = p.height ∧ q.width = c))) := by
  simp only [impartialChocoDigraph_adj_iff, Nat.mul_le_mul_right_iff p.wPos,
    Nat.mul_le_mul_left_iff p.hPos]

private lemma cut_coord_iff_maxNimHalf {x y : ℕ} :
    (∃ a : ℕ, 1 ≤ a ∧ a < x ∧ ((a ≤ x - a ∧ y = x - a) ∨ (x - a ≤ a ∧ y = a))) ↔
      Digraph.maxNimHalf.Adj x y := by
  rw [Digraph.maxNimHalf_adj_iff]
  constructor
  · rintro ⟨a, ha1, hax, ⟨hle, hy⟩ | ⟨hle, hy⟩⟩
    · exact ⟨a, ha1, by omega, by omega, hy⟩
    · exact ⟨x - a, by omega, by omega, by omega, by omega⟩
  · rintro ⟨u, hu1, huh, hux, rfl⟩
    exact ⟨u, hu1, by omega, .inl ⟨by omega, rfl⟩⟩

private lemma impartialChocoDigraph_adj_iff_maxNimHalf {p q : ImpartialChocoBar} :
    impartialChocoDigraph.Adj p q ↔
      (Digraph.maxNimHalf.Adj p.height q.height ∧ p.width = q.width) ∨
      (p.height = q.height ∧ Digraph.maxNimHalf.Adj p.width q.width) := by
  rw [impartialChocoDigraph_adj_iff, ← cut_coord_iff_maxNimHalf, ← cut_coord_iff_maxNimHalf]
  constructor
  · rintro (⟨a, ha1, hah, ⟨hle, hqh, hqw⟩ | ⟨hle, hqh, hqw⟩⟩ |
      ⟨c, hc1, hcw, ⟨hle, hqh, hqw⟩ | ⟨hle, hqh, hqw⟩⟩)
    · exact .inl ⟨⟨a, ha1, hah, .inl ⟨hle, hqh⟩⟩, hqw.symm⟩
    · exact .inl ⟨⟨a, ha1, hah, .inr ⟨hle, hqh⟩⟩, hqw.symm⟩
    · exact .inr ⟨hqh.symm, ⟨c, hc1, hcw, .inl ⟨hle, hqw⟩⟩⟩
    · exact .inr ⟨hqh.symm, ⟨c, hc1, hcw, .inr ⟨hle, hqw⟩⟩⟩
  · rintro (⟨⟨a, ha1, hah, ⟨hle, hqh⟩ | ⟨hle, hqh⟩⟩, hpw⟩ |
      ⟨hph, ⟨c, hc1, hcw, ⟨hle, hqw⟩ | ⟨hle, hqw⟩⟩⟩)
    · exact .inl ⟨a, ha1, hah, .inl ⟨hle, hqh, hpw.symm⟩⟩
    · exact .inl ⟨a, ha1, hah, .inr ⟨hle, hqh, hpw.symm⟩⟩
    · exact .inr ⟨c, hc1, hcw, .inl ⟨hle, hph.symm, hqw⟩⟩
    · exact .inr ⟨c, hc1, hcw, .inr ⟨hle, hph.symm, hqw⟩⟩

/-- A chocolate bar `p` is a sink (terminal position) of `impartialChocoDigraph` if and only if
`p.height = 1 ∧ p.width = 1`. -/
@[simp, grind =]
theorem impartialChocoDigraph_isSink_iff {p : ImpartialChocoBar} :
    impartialChocoDigraph.IsSink p ↔ p.height = 1 ∧ p.width = 1 := by
  rw [Digraph.isSink_iff]
  simp only [impartialChocoDigraph_adj_iff]
  constructor
  · intro hs
    have hh := p.hPos
    have hw := p.wPos
    by_contra hne
    have hgt : 1 < p.height ∨ 1 < p.width := by omega
    rcases hgt with hh1 | hw1
    · by_cases hle : 1 ≤ p.height - 1
      · exact hs ⟨p.height - 1, p.width, hle, hw⟩ (.inl ⟨1, le_rfl, hh1, .inl ⟨hle, rfl, rfl⟩⟩)
      · exact hs ⟨1, p.width, le_rfl, hw⟩ (.inl ⟨1, le_rfl, hh1, .inr ⟨by omega, rfl, rfl⟩⟩)
    · by_cases hle : 1 ≤ p.width - 1
      · exact hs ⟨p.height, p.width - 1, hh, hle⟩ (.inr ⟨1, le_rfl, hw1, .inl ⟨hle, rfl, rfl⟩⟩)
      · exact hs ⟨p.height, 1, hh, le_rfl⟩ (.inr ⟨1, le_rfl, hw1, .inr ⟨by omega, rfl, rfl⟩⟩)
  · rintro ⟨hh, hw⟩ q hq
    rcases hq with ⟨a, ha1, hah, _⟩ | ⟨c, hc1, hcw, _⟩ <;> omega

/-- `impartialChocoDigraph` has well-founded reverse adjacency since each legal cut strictly
decreases `p.height + p.width`. -/
theorem impartialChocoDigraph_wellFounded_flip :
    WellFounded (flip impartialChocoDigraph.Adj) :=
  Digraph.wellFounded_flip_of_measure (f := fun p : ImpartialChocoBar ↦ p.height + p.width)
    fun {p q} hadj ↦ by
      rcases impartialChocoDigraph_adj_iff_maxNimHalf.mp hadj with ⟨hh, hpw⟩ | ⟨hph, hw⟩
      · obtain ⟨u, hu1, _, hup, hqh⟩ := Digraph.maxNimHalf_adj_iff.mp hh
        omega
      · obtain ⟨u, hu1, _, hup, hqw⟩ := Digraph.maxNimHalf_adj_iff.mp hw
        omega

/-- `impartialChocoDigraph` is out-locally finite. -/
theorem impartialChocoDigraph_isOutLocallyFinite :
    impartialChocoDigraph.IsOutLocallyFinite := by
  intro p
  let box : Finset ImpartialChocoBar :=
    ((Finset.Iic p.height).attach ×ˢ (Finset.Iic p.width).attach).image
      fun x ↦ ⟨max 1 x.1.1, max 1 x.2.1, le_max_left _ _, le_max_left _ _⟩
  refine box.finite_toSet.subset fun q hq ↦ ?_
  have hle : q.height ≤ p.height ∧ q.width ≤ p.width := by
    rcases impartialChocoDigraph_adj_iff_maxNimHalf.mp hq with ⟨hh, hpw⟩ | ⟨hph, hw⟩
    · obtain ⟨u, _, _, _, hqh⟩ := Digraph.maxNimHalf_adj_iff.mp hh
      omega
    · obtain ⟨u, _, _, _, hqw⟩ := Digraph.maxNimHalf_adj_iff.mp hw
      omega
  simp only [box, Finset.mem_coe, Finset.mem_image, Finset.mem_product, Finset.mem_attach,
    true_and, Subtype.exists, Finset.mem_Iic, Prod.exists]
  refine ⟨q.height, hle.1, q.width, hle.2, ?_⟩
  ext <;> simp [max_eq_right q.hPos, max_eq_right q.wPos]

/-- The positive-coordinate domain `{p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2}` is forward-closed in
`Digraph.maxNimHalf.cartSum Digraph.maxNimHalf`. -/
theorem posPair_forward_closed {p q : ℕ × ℕ}
    (hp : p ∈ {r : ℕ × ℕ | 1 ≤ r.1 ∧ 1 ≤ r.2})
    (hadj : (Digraph.maxNimHalf.cartSum Digraph.maxNimHalf).Adj p q) :
    q ∈ {r : ℕ × ℕ | 1 ≤ r.1 ∧ 1 ≤ r.2} := by
  rcases hp with ⟨hp1, hp2⟩
  rcases Digraph.cartSum_adj_iff.mp hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨u, hu1, huh, hup, hq1⟩ := Digraph.maxNimHalf_adj_iff.mp h1
    exact ⟨by omega, by omega⟩
  · obtain ⟨u, hu1, huh, hup, hq2⟩ := Digraph.maxNimHalf_adj_iff.mp h2
    exact ⟨by omega, by omega⟩

/-- Explicit digraph isomorphism between `impartialChocoDigraph` and the induced subdigraph of
`Digraph.maxNimHalf.cartSum Digraph.maxNimHalf` on `{p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2}`. -/
def impartialChocoIsoCartSum :
    impartialChocoDigraph.Iso
      ((Digraph.maxNimHalf.cartSum Digraph.maxNimHalf).induce
        {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2}) where
  toFun p := ⟨(p.height, p.width), ⟨p.hPos, p.wPos⟩⟩
  invFun q := ⟨q.1.1, q.1.2, q.2.1, q.2.2⟩
  left_inv p := by cases p; rfl
  right_inv q := by rcases q with ⟨⟨_, _⟩, _, _⟩; rfl
  map_rel_iff' {p q} := by
    simp only [Equiv.coe_fn_mk, Digraph.induce_adj, Digraph.cartSum_adj_iff,
      impartialChocoDigraph_adj_iff_maxNimHalf]

/-- Coercion of `impartialChocoIsoCartSum p` to `ℕ × ℕ` is `(p.height, p.width)`. -/
@[simp]
theorem impartialChocoIsoCartSum_apply (p : ImpartialChocoBar) :
    (impartialChocoIsoCartSum p : ℕ × ℕ) = (p.height, p.width) := rfl

/-- Inverse evaluation `(impartialChocoIsoCartSum).symm q` recovers the bar with dimensions
`q.1.1` and `q.1.2`. -/
@[simp]
theorem impartialChocoIsoCartSum_symm_apply (q : {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2}) :
    impartialChocoIsoCartSum.symm q = ⟨q.1.1, q.1.2, q.2.1, q.2.2⟩ := rfl

/-- The Sprague–Grundy value of a rectangular chocolate bar `p` in `impartialChocoDigraph`. -/
noncomputable def impartialChocoGrundy (p : ImpartialChocoBar) : ℕ :=
  impartialChocoDigraph.grundy impartialChocoDigraph_wellFounded_flip
    impartialChocoDigraph_isOutLocallyFinite p

/-- Definitional unfolding of `impartialChocoGrundy`. -/
lemma impartialChocoGrundy_def (p : ImpartialChocoBar) :
    impartialChocoGrundy p =
      impartialChocoDigraph.grundy impartialChocoDigraph_wellFounded_flip
        impartialChocoDigraph_isOutLocallyFinite p := rfl

private lemma induce_isOutLocallyFinite {V : Type*} {G : Digraph V}
    (hfin : G.IsOutLocallyFinite) (S : Set V) :
    (G.induce S).IsOutLocallyFinite := by
  intro x
  have heq : (G.induce S).outNeighborSet x = Subtype.val ⁻¹' G.outNeighborSet x.1 := by
    ext y
    rw [Set.mem_preimage, Digraph.mem_outNeighborSet_iff, Digraph.mem_outNeighborSet_iff,
      Digraph.induce_adj]
  rw [heq]
  exact (hfin x.1).preimage Subtype.val_injective.injOn

private lemma induce_grundy_eq {V : Type*} {G : Digraph V} (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) {S : Set V}
    (hS : ∀ ⦃s t : V⦄, s ∈ S → G.Adj s t → t ∈ S)
    (hwfS : WellFounded (flip (G.induce S).Adj))
    (hfinS : (G.induce S).IsOutLocallyFinite) (x : S) :
    (G.induce S).grundy hwfS hfinS x = G.grundy hwf hfin x.1 := by
  induction x using hwfS.induction with
  | h x ih =>
    refine Digraph.grundy_eq_iff.mpr ⟨fun y hxy ↦ ?_, fun b hb ↦ ?_⟩
    · rw [ih y hxy]
      exact Digraph.grundy_ne_of_adj (Digraph.induce_adj.mp hxy)
    · obtain ⟨t, hxt, ht⟩ := Digraph.exists_adj_grundy_eq hb
      have htS : t ∈ S := hS x.2 hxt
      exact ⟨⟨t, htS⟩, Digraph.induce_adj.mpr hxt,
        (ih ⟨t, htS⟩ (Digraph.induce_adj.mpr hxt)).trans ht⟩

/-- **Sprague–Grundy Theorem for the Impartial Restricted Chocolate Bar Game.** The Grundy value
of `p` equals the Nim-sum of the Half-Pile Maximum Nim Grundy values of `p.height` and
`p.width`. -/
theorem impartialChocoGrundy_eq_nimSum (p : ImpartialChocoBar) :
    impartialChocoGrundy p =
      nimSum (maxNimHalfGrundy p.height) (maxNimHalfGrundy p.width) := by
  let S : Set (ℕ × ℕ) := {r : ℕ × ℕ | 1 ≤ r.1 ∧ 1 ≤ r.2}
  let hwfH : WellFounded (flip Digraph.maxNimHalf.Adj) := Digraph.maxNim_wellFounded_flip _
  let hfinH : Digraph.maxNimHalf.IsOutLocallyFinite := Digraph.maxNim_isOutLocallyFinite _
  let hwfG := Digraph.cartSum_wellFounded_flip hwfH hwfH
  let hfinG := hfinH.cartSum hfinH
  let hwfS := Digraph.Induce.wellFounded_flip hwfG S
  let hfinS := induce_isOutLocallyFinite hfinG S
  have hiso := impartialChocoIsoCartSum.grundy_eq impartialChocoDigraph_wellFounded_flip
    impartialChocoDigraph_isOutLocallyFinite hwfS hfinS p
  have hind := induce_grundy_eq hwfG hfinG (fun _ _ ↦ posPair_forward_closed) hwfS hfinS
    (impartialChocoIsoCartSum p)
  have hsum := Digraph.grundy_cartSum (hwfG := hwfH) (hfinG := hfinH)
    (hwfH := hwfH) (hfinH := hfinH) (hwfGH := hwfG) (hfinGH := hfinG) p.height p.width
  exact hiso.symm.trans (hind.trans hsum)

/-- A chocolate bar `p` has Grundy value `0` if and only if it is a P-position of
`impartialChocoDigraph`. -/
theorem impartialChocoGrundy_eq_zero_iff_isPPosition {p : ImpartialChocoBar} :
    impartialChocoGrundy p = 0 ↔
      impartialChocoDigraph.IsPPosition impartialChocoDigraph_wellFounded_flip p :=
  Digraph.grundy_eq_zero_iff_isPPosition

/-- The positive-dimension Grundy fiber `grundyFiber n ∩ {x : ℕ | 1 ≤ x}` for Half-Pile Maximum
Nim. -/
def posGrundyFiber (n : ℕ) : Set ℕ :=
  grundyFiber n ∩ {x : ℕ | 1 ≤ x}

/-- Definitional unfolding of `posGrundyFiber`. -/
lemma posGrundyFiber_def (n : ℕ) :
    posGrundyFiber n = grundyFiber n ∩ {x : ℕ | 1 ≤ x} := rfl

/-- **Repaired Grundy Fiber Characterization for Impartial Chocolate Bars.** A chocolate bar `p`
has Grundy value `n` if and only if `p.height ∈ posGrundyFiber s` and `p.width ∈ posGrundyFiber t`
for some `s, t : ℕ` with `nimSum s t = n`. -/
theorem impartialChocoGrundy_eq_iff (p : ImpartialChocoBar) (n : ℕ) :
    impartialChocoGrundy p = n ↔
      ∃ s t : ℕ, nimSum s t = n ∧
        p.height ∈ posGrundyFiber s ∧ p.width ∈ posGrundyFiber t := by
  rw [impartialChocoGrundy_eq_nimSum]
  simp only [posGrundyFiber, Set.mem_inter_iff, Set.mem_ofPred_eq,
    mem_grundyFiber_iff_maxNimHalfGrundy_eq]
  constructor
  · intro h
    exact ⟨maxNimHalfGrundy p.height, maxNimHalfGrundy p.width, h,
      ⟨rfl, p.hPos⟩, ⟨rfl, p.wPos⟩⟩
  · rintro ⟨s, t, h, ⟨rfl, _⟩, ⟨rfl, _⟩⟩
    exact h

/-- **Repaired Grundy Level-Set Identity on `ImpartialChocoBar`.** The set of chocolate bars with
Grundy value `n` equals the union over `nimSum s t = n` of bars whose height and width lie in
`posGrundyFiber s` and `posGrundyFiber t`. -/
theorem impartialChocoGrundy_set_eq (n : ℕ) :
    {p : ImpartialChocoBar | impartialChocoGrundy p = n} =
      {p : ImpartialChocoBar | ∃ s t : ℕ, nimSum s t = n ∧
        p.height ∈ posGrundyFiber s ∧ p.width ∈ posGrundyFiber t} := by
  ext p
  exact impartialChocoGrundy_eq_iff p n

/-- **Repaired Cartesian-Product Grundy Level-Set Identity on `ℕ × ℕ`.** On all pairs `(x, y)` of
nonnegative integers, the level set where `nimSum (maxNimHalfGrundy x) (maxNimHalfGrundy y) = n`
equals the union of Cartesian products `grundyFiber s ×ˢ grundyFiber t` over `nimSum s t = n`. -/
theorem nat_maxNimHalf_sum_set_eq (n : ℕ) :
    {(x, y) : ℕ × ℕ | nimSum (maxNimHalfGrundy x) (maxNimHalfGrundy y) = n} =
      ⋃ s, ⋃ t, ⋃ (_ : nimSum s t = n), grundyFiber s ×ˢ grundyFiber t := by
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod,
    mem_grundyFiber_iff_maxNimHalfGrundy_eq]
  constructor
  · intro h
    exact ⟨maxNimHalfGrundy x, maxNimHalfGrundy y, h, rfl, rfl⟩
  · rintro ⟨s, t, h, rfl, rfl⟩
    exact h

/-- Counterexample showing why the raw `.tex` formula in `grundyforchoco` cannot use intersection
`G_s ∩ G_t` instead of Cartesian product `G_s × G_t`: `grundyFiber 0 ∩ grundyFiber 1 = ∅`,
even though `nimSum 0 1 = 1` and `⟨1, 2, le_rfl, by decide⟩` has Grundy value `1`. -/
theorem grundyforchoco_inter_empty : grundyFiber 0 ∩ grundyFiber 1 = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, mem_grundyFiber_iff_maxNimHalfGrundy_eq,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro h0 h1
  omega

/-- Counterexample showing why `0 ∈ G_0` must be excluded when restricting to valid chocolate bars
(`1 ≤ height`): `(0, 1) ∈ grundyFiber 0 ×ˢ grundyFiber 0` and `nimSum 0 0 = 0`, yet `¬ (1 ≤ 0)`.
-/
theorem grundyforchoco_zero_mem :
    (0, 1) ∈ grundyFiber 0 ×ˢ grundyFiber 0 ∧ nimSum 0 0 = 0 ∧ ¬ (1 ≤ 0) :=
  ⟨⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩, by decide, by decide⟩

/-- The closed-form set `𝒫` of P-positions of the impartial restricted chocolate-bar game:
bars `(x, y)` satisfying `y = 2 ^ k * x + 2 ^ k - 1` or `x = 2 ^ k * y + 2 ^ k - 1` for some
`k : ℕ`. -/
def impartialPSet : Set ImpartialChocoBar :=
  {p | (∃ k : ℕ, p.width = 2 ^ k * p.height + 2 ^ k - 1) ∨
       (∃ k : ℕ, p.height = 2 ^ k * p.width + 2 ^ k - 1)}

/-- Definitional unfolding of `impartialPSet`. -/
lemma impartialPSet_def :
    impartialPSet =
      {p | (∃ k : ℕ, p.width = 2 ^ k * p.height + 2 ^ k - 1) ∨
           (∃ k : ℕ, p.height = 2 ^ k * p.width + 2 ^ k - 1)} := rfl

private lemma eq_two_pow_mul_add_sub_one_iff {a b k : ℕ} (ha : 1 ≤ a) :
    b = 2 ^ k * a + 2 ^ k - 1 ↔ b + 1 = 2 ^ k * (a + 1) := by
  have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hmul : 1 ≤ 2 ^ k * a := Nat.mul_pos hk ha
  rw [mul_add, mul_one]
  omega

/-- **P-Position Characterization for the Impartial Restricted Chocolate Bar Game.** A chocolate
bar `p` is a P-position of `impartialChocoDigraph` if and only if `p ∈ impartialPSet`. -/
theorem isPPosition_iff_mem_impartialPSet {p : ImpartialChocoBar} :
    impartialChocoDigraph.IsPPosition impartialChocoDigraph_wellFounded_flip p ↔
      p ∈ impartialPSet := by
  rw [← impartialChocoGrundy_eq_zero_iff_isPPosition, impartialChocoGrundy_eq_nimSum,
    nimSum_eq_zero_iff]
  have hiff : maxNimHalfGrundy p.height = maxNimHalfGrundy p.width ↔
      ∃ n s t : ℕ, p.height + 1 = 2 ^ s * (2 * n + 1) ∧
        p.width + 1 = 2 ^ t * (2 * n + 1) := by
    constructor
    · intro h
      obtain ⟨s, hs⟩ := (mem_grundyFiber_iff_maxNimHalfGrundy_eq p.height
        (maxNimHalfGrundy p.height)).mpr rfl
      obtain ⟨t, ht⟩ := (mem_grundyFiber_iff_maxNimHalfGrundy_eq p.width
        (maxNimHalfGrundy p.height)).mpr h.symm
      have hs1 : 1 ≤ 2 ^ s * (2 * maxNimHalfGrundy p.height + 1) :=
        Nat.mul_pos Nat.one_le_two_pow (by omega)
      have ht1 : 1 ≤ 2 ^ t * (2 * maxNimHalfGrundy p.height + 1) :=
        Nat.mul_pos Nat.one_le_two_pow (by omega)
      exact ⟨maxNimHalfGrundy p.height, s, t, by omega, by omega⟩
    · rintro ⟨n, s, t, hs, ht⟩
      have h1 : maxNimHalfGrundy p.height = n :=
        (mem_grundyFiber_iff_maxNimHalfGrundy_eq p.height n).mp ⟨s, by omega⟩
      have h2 : maxNimHalfGrundy p.width = n :=
        (mem_grundyFiber_iff_maxNimHalfGrundy_eq p.width n).mp ⟨t, by omega⟩
      exact h1.trans h2.symm
  rw [hiff]
  simp only [impartialPSet, Set.mem_ofPred_eq,
    eq_two_pow_mul_add_sub_one_iff p.hPos, eq_two_pow_mul_add_sub_one_iff p.wPos]
  constructor
  · rintro ⟨n, s, t, hs, ht⟩
    rcases le_total s t with hst | hts
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
      refine .inl ⟨k, ?_⟩
      rw [ht, hs, pow_add, mul_comm (2 ^ s) (2 ^ k), mul_assoc]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hts
      refine .inr ⟨k, ?_⟩
      rw [hs, ht, pow_add, mul_comm (2 ^ t) (2 ^ k), mul_assoc]
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · obtain ⟨s, m, hm, hs⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : p.height + 1 ≠ 0)
      obtain ⟨n, rfl⟩ := hm
      refine ⟨n, s, k + s, hs, ?_⟩
      rw [hk, hs, pow_add, mul_assoc]
    · obtain ⟨t, m, hm, ht⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : p.width + 1 ≠ 0)
      obtain ⟨n, rfl⟩ := hm
      refine ⟨n, k + t, t, ?_, ht⟩
      rw [hk, ht, pow_add, mul_assoc]

/-- Concrete benchmark witness for `impartialChocoDigraph`:
- `(1, 1)` is a terminal sink and P-position;
- `(1, 3)` and `(2, 5)` are non-terminal P-positions;
- `(5, 4)` is an N-position of Grundy value `3` with winning move `(5, 4) → (5, 2)`. -/
theorem impartialChoco_benchmark_witness :
    let p11 : ImpartialChocoBar := ⟨1, 1, le_rfl, le_rfl⟩
    let p13 : ImpartialChocoBar := ⟨1, 3, le_rfl, by decide⟩
    let p25 : ImpartialChocoBar := ⟨2, 5, by decide, by decide⟩
    let p54 : ImpartialChocoBar := ⟨5, 4, by decide, by decide⟩
    let p52 : ImpartialChocoBar := ⟨5, 2, by decide, by decide⟩
    impartialChocoDigraph.IsSink p11 ∧
      impartialChocoDigraph.IsPPosition impartialChocoDigraph_wellFounded_flip p11 ∧
      impartialChocoDigraph.IsPPosition impartialChocoDigraph_wellFounded_flip p13 ∧
      impartialChocoDigraph.IsPPosition impartialChocoDigraph_wellFounded_flip p25 ∧
      impartialChocoGrundy p54 = 3 ∧
      impartialChocoDigraph.IsNPosition impartialChocoDigraph_wellFounded_flip p54 ∧
      impartialChocoDigraph.Adj p54 p52 ∧
      impartialChocoDigraph.IsPPosition impartialChocoDigraph_wellFounded_flip p52 := by
  dsimp only
  have hg54 : impartialChocoGrundy ⟨5, 4, by decide, by decide⟩ = 3 := by
    rw [impartialChocoGrundy_eq_nimSum]
    have h5 : maxNimHalfGrundy 5 = 1 := maxNimHalfGrundy_two_pow_mul_sub_one 1 1 le_rfl
    have h4 : maxNimHalfGrundy 4 = 2 := maxNimHalfGrundy_two_mul 2
    rw [h5, h4]
    decide
  have hN54 : impartialChocoDigraph.IsNPosition impartialChocoDigraph_wellFounded_flip
      ⟨5, 4, by decide, by decide⟩ :=
    (Digraph.grundy_ne_zero_iff_isNPosition
      (hfin := impartialChocoDigraph_isOutLocallyFinite)).mp
      (by rw [← impartialChocoGrundy_def, hg54]; decide)
  refine ⟨impartialChocoDigraph_isSink_iff.mpr ⟨rfl, rfl⟩,
    isPPosition_iff_mem_impartialPSet.mpr (.inl ⟨0, by decide⟩),
    isPPosition_iff_mem_impartialPSet.mpr (.inl ⟨1, by decide⟩),
    isPPosition_iff_mem_impartialPSet.mpr (.inl ⟨1, by decide⟩),
    hg54, hN54,
    impartialChocoDigraph_adj_iff.mpr (.inr ⟨2, by decide⟩),
    isPPosition_iff_mem_impartialPSet.mpr (.inr ⟨1, by decide⟩)⟩

end ImpartialChocolateBar

end Papers.arxiv_2308_06694
