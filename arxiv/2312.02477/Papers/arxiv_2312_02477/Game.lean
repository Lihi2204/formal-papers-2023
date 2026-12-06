module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shoei Takahashi, Hikaru Manabe, Aoi
   Murakami, Ryohei Miyadera, "Josephus Nim", arXiv:2312.02477,
   https://arxiv.org/abs/2312.02477. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ImpartialGame.Grundy
public import Mathlib.Data.Rat.Floor

import Mathlib.Tactic.Linarith

/-!
# Josephus Nim Game Digraph, Grundy Partition Sets, and Decomposition Lemmas

This module formalizes the impartial game rules, canonical game digraph, Grundy function,
P/N-position classification, candidate Grundy partition sets `\mathcal{G}_s`, and initial
covering/bound lemmas from Section 1 of *Josephus Nim* (`arXiv:2312.02477`).

## Main declarations

- `Papers.arxiv_2312_02477.moveSet`, `Papers.arxiv_2312_02477.josephusNimDigraph`,
  `Papers.arxiv_2312_02477.grundyValue`: legal moves, canonical `Digraph (ℕ × ℕ)` game model,
  and Sprague–Grundy function via `Digraph.grundy`.
- `Papers.arxiv_2312_02477.gBlock`, `Papers.arxiv_2312_02477.gEven`,
  `Papers.arxiv_2312_02477.gOdd`, `Papers.arxiv_2312_02477.gSet`: partition sets
  `\mathcal{G}_{s,n}`, `\mathcal{G}_{s,a}`, `\mathcal{G}_{s,b}`, and `\mathcal{G}_s` (with
  `n ≥ 0`), together with pairwise disjointness `Papers.arxiv_2312_02477.gSet_disjoint`.
- `Papers.arxiv_2312_02477.mem_biUnion_gEven_of_le`,
  `Papers.arxiv_2312_02477.mem_biUnion_gOdd_of_le`,
  `Papers.arxiv_2312_02477.even_pair_mem_biUnion_gBlock`,
  `Papers.arxiv_2312_02477.odd_pair_mem_biUnion_gBlock`,
  `Papers.arxiv_2312_02477.le_and_lt_two_mul_of_mem_gEven_union_gOdd`: the three parts of
  Lemma 1.1.

## Source correspondence

- `main.tex` (`arXiv:2312.02477`):
  - Definitions 1.1–1.4: `moveSet`, `josephusNimDigraph`, `grundyValue`, `Digraph.IsPPosition`,
    `Digraph.IsNPosition`.
  - Definition 1.5: `gBlock`, `gEven`, `gOdd`, `gSet` (with `n ≥ 0`; see
    `README.md#formalization-notes`).
  - Lemma 1.1: `subset_biUnion_gEven`, `subset_biUnion_gOdd`, `even_pairs_subset_biUnion_gBlock`,
    `odd_pairs_subset_biUnion_gBlock`, `le_and_lt_two_mul_of_mem_gEven_union_gOdd`.

## Formalization Notes

- In Definition 1.5 (`main.tex:97`), the union for `\mathcal{G}_s` is printed starting at
  `n = 1` (`\bigcup_{n=1}^\infty \mathcal{G}_{s,n}`), whereas `n \ge 0` is used consistently
  elsewhere in the paper (`main.tex:82, 112, 116, 160, 285, 437, 441`). `gSet` adopts `n : ℕ`
  (`n ≥ 0`), while `Papers/arxiv_2312_02477/Errata.lean` defines the literal `n ≥ 1` variant
  `gSetStartOne` and proves that it omits `(2 * s, 0)` and falsifies Theorem 1.1 and Lemma 1.4.
-/

public section

namespace Papers.arxiv_2312_02477

open Set

/-! ### 1. Game rules, canonical game digraph, and Grundy function -/

/-- Exact rational floor equality for integer Euclidean division by `2`: for every `a : ℤ`,
`a / 2 = ⌊(a : ℚ) / 2⌋`. -/
theorem int_div_two_eq_floor (a : ℤ) : a / 2 = ⌊(a : ℚ) / 2⌋ := by
  exact_mod_cast (Rat.floor_intCast_div_natCast a 2).symm

/-- The set of positions reachable in a single legal move from `(p.1, p.2)` in Josephus Nim:
either remove `t ≥ 1` stones of weight `1` from the first pile (`1 ≤ t ≤ p.1` and
`t ≤ ⌊(p.1 - 2 * p.2) / 2⌋`) or remove `u ≥ 1` stones of weight `-2` from the second pile
(`1 ≤ u ≤ p.2` and `-2 * u ≤ ⌊(p.1 - 2 * p.2) / 2⌋`). -/
@[nolint defsWithUnderscore]
def moveSet (p : ℕ × ℕ) : Set (ℕ × ℕ) :=
  { q : ℕ × ℕ |
    (∃ t : ℕ, 1 ≤ t ∧ t ≤ p.1 ∧ (t : ℤ) ≤ ((p.1 : ℤ) - 2 * p.2) / 2 ∧
      q = (p.1 - t, p.2)) ∨
    (∃ u : ℕ, 1 ≤ u ∧ u ≤ p.2 ∧ (-2 : ℤ) * u ≤ ((p.1 : ℤ) - 2 * p.2) / 2 ∧
      q = (p.1, p.2 - u)) }

/-- Definitional unfolding of `moveSet`. -/
theorem moveSet_def (p : ℕ × ℕ) :
    moveSet p =
      { q : ℕ × ℕ |
        (∃ t : ℕ, 1 ≤ t ∧ t ≤ p.1 ∧ (t : ℤ) ≤ ((p.1 : ℤ) - 2 * p.2) / 2 ∧
          q = (p.1 - t, p.2)) ∨
        (∃ u : ℕ, 1 ≤ u ∧ u ≤ p.2 ∧ (-2 : ℤ) * u ≤ ((p.1 : ℤ) - 2 * p.2) / 2 ∧
          q = (p.1, p.2 - u)) } := by
  rfl

/-- Membership characterization for `moveSet`. -/
@[simp, grind =]
theorem mem_moveSet_iff {p q : ℕ × ℕ} :
    q ∈ moveSet p ↔
      (∃ t : ℕ, 1 ≤ t ∧ t ≤ p.1 ∧ (t : ℤ) ≤ ((p.1 : ℤ) - 2 * p.2) / 2 ∧
        q = (p.1 - t, p.2)) ∨
      (∃ u : ℕ, 1 ≤ u ∧ u ≤ p.2 ∧ (-2 : ℤ) * u ≤ ((p.1 : ℤ) - 2 * p.2) / 2 ∧
        q = (p.1, p.2 - u)) :=
  .rfl

/-- The impartial game digraph on `ℕ × ℕ` for Josephus Nim, whose arcs are single moves
`q ∈ moveSet p`. -/
@[nolint defsWithUnderscore]
def josephusNimDigraph : Digraph (ℕ × ℕ) where
  Adj p q := q ∈ moveSet p

/-- Definitional unfolding of `josephusNimDigraph`. -/
theorem josephusNimDigraph_def : josephusNimDigraph = ⟨fun p q ↦ q ∈ moveSet p⟩ := by
  rfl

/-- Adjacency characterization for `josephusNimDigraph`. -/
@[simp, grind =]
theorem josephusNimDigraph_adj_iff {p q : ℕ × ℕ} :
    josephusNimDigraph.Adj p q ↔ q ∈ moveSet p :=
  .rfl

/-- Every legal move in `josephusNimDigraph` strictly decreases the total stone count `p.1 + p.2`.
-/
theorem add_lt_of_adj {p q : ℕ × ℕ} (hpq : josephusNimDigraph.Adj p q) :
    q.1 + q.2 < p.1 + p.2 := by
  rcases josephusNimDigraph_adj_iff.mp hpq with
    ⟨t, ht1, htx, _, rfl⟩ | ⟨u, hu1, huy, _, rfl⟩ <;> dsimp only <;> omega

/-- The reverse move relation of `josephusNimDigraph` is well-founded since total stones strictly
decrease. -/
theorem josephusNimDigraph_wellFounded_flip : WellFounded (flip josephusNimDigraph.Adj) :=
  Digraph.wellFounded_flip_of_measure (f := fun p : ℕ × ℕ ↦ p.1 + p.2) add_lt_of_adj

/-- `josephusNimDigraph` is out-locally finite since every option of `(x, y)` lies in the finite
rectangle `Finset.Iic x ×ˢ Finset.Iic y`. -/
theorem josephusNimDigraph_isOutLocallyFinite : josephusNimDigraph.IsOutLocallyFinite := by
  intro p
  refine (Finset.Iic p.1 ×ˢ Finset.Iic p.2).finite_toSet.subset ?_
  intro q hq
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Iic]
  rcases josephusNimDigraph_adj_iff.mp (Digraph.mem_outNeighborSet_iff.mp hq) with
    ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> dsimp only <;> omega

/-- The terminal (sink) positions of `josephusNimDigraph` are precisely `(0, 0)` and `(1, 0)`. -/
@[simp, grind =]
theorem josephusNimDigraph_isSink_iff {p : ℕ × ℕ} :
    josephusNimDigraph.IsSink p ↔ p = (0, 0) ∨ p = (1, 0) := by
  constructor
  · intro hs
    rcases p with ⟨x, y⟩
    by_contra hne
    simp only [not_or, Prod.mk.injEq, not_and] at hne
    rcases eq_or_ne y 0 with rfl | hy
    · have hx2 : 2 ≤ x := by omega
      have hadj : josephusNimDigraph.Adj (x, 0) (x - 1, 0) := by
        rw [josephusNimDigraph_adj_iff, mem_moveSet_iff]
        exact .inl ⟨1, le_rfl, by omega, by omega, rfl⟩
      exact hs (x - 1, 0) hadj
    · have hy1 : 1 ≤ y := Nat.pos_of_ne_zero hy
      have hadj : josephusNimDigraph.Adj (x, y) (x, 0) := by
        rw [josephusNimDigraph_adj_iff, mem_moveSet_iff]
        refine .inr ⟨y, hy1, le_rfl, ?_, by rw [Nat.sub_self]⟩
        omega
      exact hs (x, 0) hadj
  · rintro (rfl | rfl) q hq
    · rcases josephusNimDigraph_adj_iff.mp hq with
        ⟨t, ht1, htx, _, _⟩ | ⟨u, hu1, huy, _, _⟩ <;> omega
    · rcases josephusNimDigraph_adj_iff.mp hq with
        ⟨t, ht1, htx, hle, _⟩ | ⟨u, hu1, huy, _, _⟩ <;> omega

/-- Helper introducing a first-pile move `(x - t, y)` from `(x, y)` in `josephusNimDigraph`. -/
theorem adj_fst_sub {x y t : ℕ} (ht1 : 1 ≤ t) (htx : t ≤ x)
    (hle : (t : ℤ) ≤ ((x : ℤ) - 2 * y) / 2) :
    josephusNimDigraph.Adj (x, y) (x - t, y) :=
  josephusNimDigraph_adj_iff.mpr (.inl ⟨t, ht1, htx, hle, rfl⟩)

/-- Helper introducing a second-pile move `(x, y - u)` from `(x, y)` in `josephusNimDigraph`. -/
theorem adj_snd_sub {x y u : ℕ} (hu1 : 1 ≤ u) (huy : u ≤ y)
    (hle : (-2 : ℤ) * u ≤ ((x : ℤ) - 2 * y) / 2) :
    josephusNimDigraph.Adj (x, y) (x, y - u) :=
  josephusNimDigraph_adj_iff.mpr (.inr ⟨u, hu1, huy, hle, rfl⟩)

/-- The Sprague–Grundy value `G(p)` of a position `p : ℕ × ℕ` in Josephus Nim. -/
@[nolint defsWithUnderscore]
noncomputable def grundyValue (p : ℕ × ℕ) : ℕ :=
  josephusNimDigraph.grundy josephusNimDigraph_wellFounded_flip
    josephusNimDigraph_isOutLocallyFinite p

/-- Definitional unfolding of `grundyValue`. -/
theorem grundyValue_def (p : ℕ × ℕ) :
    grundyValue p = josephusNimDigraph.grundy josephusNimDigraph_wellFounded_flip
      josephusNimDigraph_isOutLocallyFinite p := by
  rfl

/-- Uniqueness characterization of `grundyValue p = m`. -/
theorem grundyValue_eq_iff {p : ℕ × ℕ} {m : ℕ} :
    grundyValue p = m ↔
      (∀ q : ℕ × ℕ, josephusNimDigraph.Adj p q → grundyValue q ≠ m) ∧
        ∀ b < m, ∃ q : ℕ × ℕ, josephusNimDigraph.Adj p q ∧ grundyValue q = b :=
  Digraph.grundy_eq_iff

/-- No legal move preserves `grundyValue`. -/
theorem grundyValue_ne_of_adj {p q : ℕ × ℕ} (hpq : josephusNimDigraph.Adj p q) :
    grundyValue q ≠ grundyValue p :=
  Digraph.grundy_ne_of_adj hpq

/-- Every natural number strictly below `grundyValue p` is realized by some option of `p`. -/
theorem exists_adj_grundyValue_eq {p : ℕ × ℕ} {b : ℕ} (hb : b < grundyValue p) :
    ∃ q : ℕ × ℕ, josephusNimDigraph.Adj p q ∧ grundyValue q = b :=
  Digraph.exists_adj_grundy_eq hb

/-- A position is a P-position in `josephusNimDigraph` if and only if its Grundy value is `0`. -/
theorem grundyValue_eq_zero_iff_isPPosition {p : ℕ × ℕ} :
    grundyValue p = 0 ↔ josephusNimDigraph.IsPPosition josephusNimDigraph_wellFounded_flip p :=
  Digraph.grundy_eq_zero_iff_isPPosition

/-- A position is an N-position in `josephusNimDigraph` if and only if its Grundy value is
positive. -/
theorem grundyValue_pos_iff_isNPosition {p : ℕ × ℕ} :
    0 < grundyValue p ↔ josephusNimDigraph.IsNPosition josephusNimDigraph_wellFounded_flip p :=
  Digraph.grundy_pos_iff_isNPosition

/-- Compatibility between `grundyValue` and the Conway pre-game Grundy ordinal of
`josephusNimDigraph.toPGame`. -/
theorem toPGame_grundy_eq (p : ℕ × ℕ) :
    (josephusNimDigraph.toPGame josephusNimDigraph_wellFounded_flip p).grundy =
      (grundyValue p : Ordinal.{0}) :=
  Digraph.grundy_toPGame josephusNimDigraph_wellFounded_flip
    josephusNimDigraph_isOutLocallyFinite p

/-! ### 2. Candidate Grundy partition sets `\mathcal{G}_s` -/

/-- The family `\mathcal{G}_{s,n}` of positions `((2s+1) * 2^n - 1 + m, m)` with
`0 ≤ m ≤ (2s+1) * 2^n - 1`. -/
@[nolint defsWithUnderscore]
def gBlock (s n : ℕ) : Set (ℕ × ℕ) :=
  { p : ℕ × ℕ | ∃ m : ℕ, m ≤ (2 * s + 1) * 2 ^ n - 1 ∧
    p = ((2 * s + 1) * 2 ^ n - 1 + m, m) }

/-- Definitional unfolding of `gBlock`. -/
theorem gBlock_def (s n : ℕ) :
    gBlock s n = { p : ℕ × ℕ | ∃ m : ℕ, m ≤ (2 * s + 1) * 2 ^ n - 1 ∧
      p = ((2 * s + 1) * 2 ^ n - 1 + m, m) } := by
  rfl

/-- Membership characterization for `gBlock`. -/
@[simp, grind =]
theorem mem_gBlock_iff {s n : ℕ} {p : ℕ × ℕ} :
    p ∈ gBlock s n ↔
      p.2 ≤ (2 * s + 1) * 2 ^ n - 1 ∧ p.1 = (2 * s + 1) * 2 ^ n - 1 + p.2 := by
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨hm, rfl⟩
  · rintro ⟨hm, hp1⟩
    exact ⟨p.2, hm, Prod.ext hp1 rfl⟩

/-- The even-first-coordinate sporadic family `\mathcal{G}_{s,a}` consisting of `(2k, j)` with
`k < s` and `2^(s-k-1) + k ≤ j ≤ 2^(s-k) + k - 1`. -/
@[nolint defsWithUnderscore]
def gEven (s : ℕ) : Set (ℕ × ℕ) :=
  { p : ℕ × ℕ | ∃ k j : ℕ, k < s ∧
    2 ^ (s - k - 1) + k ≤ j ∧ j ≤ 2 ^ (s - k) + k - 1 ∧ p = (2 * k, j) }

/-- Definitional unfolding of `gEven`. -/
theorem gEven_def (s : ℕ) :
    gEven s = { p : ℕ × ℕ | ∃ k j : ℕ, k < s ∧
      2 ^ (s - k - 1) + k ≤ j ∧ j ≤ 2 ^ (s - k) + k - 1 ∧ p = (2 * k, j) } := by
  rfl

/-- Membership characterization for `gEven`. -/
@[simp, grind =]
theorem mem_gEven_iff {s : ℕ} {p : ℕ × ℕ} :
    p ∈ gEven s ↔
      ∃ k : ℕ, k < s ∧ p.1 = 2 * k ∧
        2 ^ (s - k - 1) + k ≤ p.2 ∧ p.2 ≤ 2 ^ (s - k) + k - 1 := by
  constructor
  · rintro ⟨k, j, hk, hlo, hhi, rfl⟩
    exact ⟨k, hk, rfl, hlo, hhi⟩
  · rintro ⟨k, hk, hp1, hlo, hhi⟩
    exact ⟨k, p.2, hk, hlo, hhi, Prod.ext hp1 rfl⟩

/-- At `s = 0`, `gEven 0` is empty. -/
@[simp, grind =]
theorem gEven_zero : gEven 0 = ∅ := by
  ext p
  simp

/-- The odd-first-coordinate sporadic family `\mathcal{G}_{s,b}` consisting of `(2k + 1, j)` with
`k < s` and `2^(s-k-1) + k ≤ j ≤ 2^(s-k) + k - 1`. -/
@[nolint defsWithUnderscore]
def gOdd (s : ℕ) : Set (ℕ × ℕ) :=
  { p : ℕ × ℕ | ∃ k j : ℕ, k < s ∧
    2 ^ (s - k - 1) + k ≤ j ∧ j ≤ 2 ^ (s - k) + k - 1 ∧ p = (2 * k + 1, j) }

/-- Definitional unfolding of `gOdd`. -/
theorem gOdd_def (s : ℕ) :
    gOdd s = { p : ℕ × ℕ | ∃ k j : ℕ, k < s ∧
      2 ^ (s - k - 1) + k ≤ j ∧ j ≤ 2 ^ (s - k) + k - 1 ∧ p = (2 * k + 1, j) } := by
  rfl

/-- Membership characterization for `gOdd`. -/
@[simp, grind =]
theorem mem_gOdd_iff {s : ℕ} {p : ℕ × ℕ} :
    p ∈ gOdd s ↔
      ∃ k : ℕ, k < s ∧ p.1 = 2 * k + 1 ∧
        2 ^ (s - k - 1) + k ≤ p.2 ∧ p.2 ≤ 2 ^ (s - k) + k - 1 := by
  constructor
  · rintro ⟨k, j, hk, hlo, hhi, rfl⟩
    exact ⟨k, hk, rfl, hlo, hhi⟩
  · rintro ⟨k, hk, hp1, hlo, hhi⟩
    exact ⟨k, p.2, hk, hlo, hhi, Prod.ext hp1 rfl⟩

/-- At `s = 0`, `gOdd 0` is empty. -/
@[simp, grind =]
theorem gOdd_zero : gOdd 0 = ∅ := by
  ext p
  simp

/-- The candidate Grundy set `\mathcal{G}_s = (\bigcup_{n \ge 0} \mathcal{G}_{s,n}) \cup
\mathcal{G}_{s,a} \cup \mathcal{G}_{s,b}`. -/
@[nolint defsWithUnderscore]
def gSet (s : ℕ) : Set (ℕ × ℕ) :=
  (⋃ n : ℕ, gBlock s n) ∪ gEven s ∪ gOdd s

/-- Definitional unfolding of `gSet`. -/
theorem gSet_def (s : ℕ) : gSet s = (⋃ n : ℕ, gBlock s n) ∪ gEven s ∪ gOdd s := by
  rfl

/-- Membership characterization for `gSet`. -/
@[simp, grind =]
theorem mem_gSet_iff {s : ℕ} {p : ℕ × ℕ} :
    p ∈ gSet s ↔ (∃ n : ℕ, p ∈ gBlock s n) ∨ p ∈ gEven s ∨ p ∈ gOdd s := by
  simp only [gSet, mem_union, mem_iUnion, or_assoc]

/-- Every element of `gBlock s n` belongs to `gSet s`. -/
theorem mem_gSet_of_mem_gBlock {s n : ℕ} {p : ℕ × ℕ} (hp : p ∈ gBlock s n) : p ∈ gSet s :=
  mem_gSet_iff.mpr (.inl ⟨n, hp⟩)

/-- Every element of `gEven s` belongs to `gSet s`. -/
theorem mem_gSet_of_mem_gEven {s : ℕ} {p : ℕ × ℕ} (hp : p ∈ gEven s) : p ∈ gSet s :=
  mem_gSet_iff.mpr (.inr (.inl hp))

/-- Every element of `gOdd s` belongs to `gSet s`. -/
theorem mem_gSet_of_mem_gOdd {s : ℕ} {p : ℕ × ℕ} (hp : p ∈ gOdd s) : p ∈ gSet s :=
  mem_gSet_iff.mpr (.inr (.inr hp))

/-- Every position in `gBlock s n` satisfies `2 * s ≤ p.1` and `2 * p.2 ≤ p.1`. -/
theorem two_mul_le_of_mem_gBlock {s n : ℕ} {p : ℕ × ℕ} (hp : p ∈ gBlock s n) :
    2 * s ≤ p.1 ∧ 2 * p.2 ≤ p.1 := by
  rw [mem_gBlock_iff] at hp
  have hpow : 1 ≤ (2 * s + 1) * 2 ^ n :=
    Nat.mul_pos (by omega) (Nat.two_pow_pos n)
  have h2s : 2 * s + 1 ≤ (2 * s + 1) * 2 ^ n :=
    Nat.le_mul_of_pos_right _ (Nat.two_pow_pos n)
  omega

/-- Every position in `gBlock s n` with `1 ≤ n` satisfies `2 * s + 1 ≤ p.1`. -/
theorem two_mul_add_one_le_of_mem_gBlock_pos {s n : ℕ} (hn : 1 ≤ n) {p : ℕ × ℕ}
    (hp : p ∈ gBlock s n) : 2 * s + 1 ≤ p.1 := by
  rw [mem_gBlock_iff] at hp
  have hpow : 2 ≤ 2 ^ n := by
    calc
      2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  have hmul : (2 * s + 1) * 2 ≤ (2 * s + 1) * 2 ^ n := Nat.mul_le_mul_left _ hpow
  omega

/-! ### 3. Covering and bound lemmas (Lemma 1.1) and disjointness -/

private lemma exists_pow_two_interval {m : ℕ} (hm : 1 ≤ m) {B : ℕ} (hB : m < 2 ^ B) :
    ∃ d : ℕ, d < B ∧ 2 ^ d ≤ m ∧ m ≤ 2 ^ (d + 1) - 1 := by
  induction B with
  | zero => simp at hB; omega
  | succ B ih =>
    by_cases hmB : m < 2 ^ B
    · obtain ⟨d, hdB, hlo, hhi⟩ := ih hmB
      exact ⟨d, Nat.lt_succ_of_lt hdB, hlo, hhi⟩
    · refine ⟨B, Nat.lt_succ_self B, Nat.le_of_not_lt hmB, ?_⟩
      rw [Nat.pow_succ] at hB
      omega

/-- Part `(i)` (even coordinates) of Lemma 1.1: if `h + 2 ≤ s` and
`h + 1 ≤ j ≤ 2 ^ (s - h - 1) + h - 1`, then `(2 * h, j)` belongs to `gEven i` for some
`i ∈ Set.Icc (h + 1) (s - 1)`. -/
theorem mem_biUnion_gEven_of_le {s h j : ℕ} (hhs : h + 2 ≤ s) (hlo : h + 1 ≤ j)
    (hhi : j ≤ 2 ^ (s - h - 1) + h - 1) :
    (2 * h, j) ∈ ⋃ i ∈ Set.Icc (h + 1) (s - 1), gEven i := by
  have hm1 : 1 ≤ j - h := by omega
  have hmB : j - h < 2 ^ (s - h - 1) := by
    have hpow := Nat.two_pow_pos (s - h - 1)
    omega
  obtain ⟨d, hdB, hd_lo, hd_hi⟩ := exists_pow_two_interval hm1 hmB
  refine mem_iUnion₂.mpr ⟨d + h + 1, ⟨by omega, by omega⟩, ?_⟩
  rw [mem_gEven_iff]
  refine ⟨h, by omega, rfl, ?_, ?_⟩
  · have heq : d + h + 1 - h - 1 = d := by omega
    rw [heq]
    omega
  · have heq : d + h + 1 - h = d + 1 := by omega
    rw [heq]
    omega

/-- Set-inclusion form of `mem_biUnion_gEven_of_le`. -/
theorem subset_biUnion_gEven {s h : ℕ} (hhs : h + 2 ≤ s) :
    { p : ℕ × ℕ | ∃ j : ℕ, h + 1 ≤ j ∧ j ≤ 2 ^ (s - h - 1) + h - 1 ∧ p = (2 * h, j) } ⊆
      ⋃ i ∈ Set.Icc (h + 1) (s - 1), gEven i := by
  rintro p ⟨j, hlo, hhi, rfl⟩
  exact mem_biUnion_gEven_of_le hhs hlo hhi

/-- Part `(i)` (odd coordinates) of Lemma 1.1: if `h + 2 ≤ s` and
`h + 1 ≤ j ≤ 2 ^ (s - h - 1) + h - 1`, then `(2 * h + 1, j)` belongs to `gOdd i` for some
`i ∈ Set.Icc (h + 1) (s - 1)`. -/
theorem mem_biUnion_gOdd_of_le {s h j : ℕ} (hhs : h + 2 ≤ s) (hlo : h + 1 ≤ j)
    (hhi : j ≤ 2 ^ (s - h - 1) + h - 1) :
    (2 * h + 1, j) ∈ ⋃ i ∈ Set.Icc (h + 1) (s - 1), gOdd i := by
  have hm1 : 1 ≤ j - h := by omega
  have hmB : j - h < 2 ^ (s - h - 1) := by
    have hpow := Nat.two_pow_pos (s - h - 1)
    omega
  obtain ⟨d, hdB, hd_lo, hd_hi⟩ := exists_pow_two_interval hm1 hmB
  refine mem_iUnion₂.mpr ⟨d + h + 1, ⟨by omega, by omega⟩, ?_⟩
  rw [mem_gOdd_iff]
  refine ⟨h, by omega, rfl, ?_, ?_⟩
  · have heq : d + h + 1 - h - 1 = d := by omega
    rw [heq]
    omega
  · have heq : d + h + 1 - h = d + 1 := by omega
    rw [heq]
    omega

/-- Set-inclusion form of `mem_biUnion_gOdd_of_le`. -/
theorem subset_biUnion_gOdd {s h : ℕ} (hhs : h + 2 ≤ s) :
    { p : ℕ × ℕ | ∃ j : ℕ, h + 1 ≤ j ∧ j ≤ 2 ^ (s - h - 1) + h - 1 ∧ p = (2 * h + 1, j) } ⊆
      ⋃ i ∈ Set.Icc (h + 1) (s - 1), gOdd i := by
  rintro p ⟨j, hlo, hhi, rfl⟩
  exact mem_biUnion_gOdd_of_le hhs hlo hhi

private lemma exists_odd_mul_two_pow :
    ∀ m : ℕ, 1 ≤ m → ∃ t n : ℕ, m = (2 * t + 1) * 2 ^ n
  | 0, hm => by omega
  | m + 1, _ => by
    rcases Nat.mod_two_eq_zero_or_one (m + 1) with hmod | hmod
    · have hhalf : 1 ≤ (m + 1) / 2 := by omega
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      obtain ⟨t, n, ht⟩ := exists_odd_mul_two_pow ((m + 1) / 2) hhalf
      refine ⟨t, n + 1, ?_⟩
      have hdiv2 : m + 1 = 2 * ((m + 1) / 2) := by omega
      rw [hdiv2, ht, Nat.pow_succ]
      ring
    · refine ⟨(m + 1) / 2, 0, ?_⟩
      simp only [pow_zero, mul_one]
      omega
termination_by m => m

/-- Part `(ii)` (even first coordinate) of Lemma 1.1: if `0 ≤ x ≤ h`, then `(2 * h, x)` belongs
to `gBlock i n` for some `i ≤ h` and `n : ℕ`. -/
theorem even_pair_mem_biUnion_gBlock {h x : ℕ} (hx : x ≤ h) :
    (2 * h, x) ∈ ⋃ i ∈ Set.Iic h, ⋃ n : ℕ, gBlock i n := by
  obtain ⟨t, n, htn⟩ := exists_odd_mul_two_pow (2 * h + 1 - x) (by omega)
  have h2t : 2 * t + 1 ≤ (2 * t + 1) * 2 ^ n :=
    Nat.le_mul_of_pos_right _ (Nat.two_pow_pos n)
  have ht : t ≤ h := by omega
  refine mem_iUnion₂.mpr ⟨t, ht, mem_iUnion.mpr ⟨n, ?_⟩⟩
  rw [mem_gBlock_iff]
  dsimp only
  omega

/-- Set-inclusion form of `even_pair_mem_biUnion_gBlock`. -/
theorem even_pairs_subset_biUnion_gBlock (h : ℕ) :
    { p : ℕ × ℕ | ∃ x : ℕ, x ≤ h ∧ p = (2 * h, x) } ⊆
      ⋃ i ∈ Set.Iic h, ⋃ n : ℕ, gBlock i n := by
  rintro p ⟨x, hx, rfl⟩
  exact even_pair_mem_biUnion_gBlock hx

/-- Part `(ii)` (odd first coordinate) of Lemma 1.1: if `0 ≤ x ≤ h`, then `(2 * h + 1, x)`
belongs to `gBlock i n` for some `i ≤ h` and `n : ℕ`. -/
theorem odd_pair_mem_biUnion_gBlock {h x : ℕ} (hx : x ≤ h) :
    (2 * h + 1, x) ∈ ⋃ i ∈ Set.Iic h, ⋃ n : ℕ, gBlock i n := by
  obtain ⟨t, n, htn⟩ := exists_odd_mul_two_pow (2 * h + 2 - x) (by omega)
  have h2t : 2 * t + 1 ≤ (2 * t + 1) * 2 ^ n :=
    Nat.le_mul_of_pos_right _ (Nat.two_pow_pos n)
  have ht : t ≤ h := by omega
  refine mem_iUnion₂.mpr ⟨t, ht, mem_iUnion.mpr ⟨n, ?_⟩⟩
  rw [mem_gBlock_iff]
  dsimp only
  omega

/-- Set-inclusion form of `odd_pair_mem_biUnion_gBlock`. -/
theorem odd_pairs_subset_biUnion_gBlock (h : ℕ) :
    { p : ℕ × ℕ | ∃ x : ℕ, x ≤ h ∧ p = (2 * h + 1, x) } ⊆
      ⋃ i ∈ Set.Iic h, ⋃ n : ℕ, gBlock i n := by
  rintro p ⟨x, hx, rfl⟩
  exact odd_pair_mem_biUnion_gBlock hx

/-- Part `(iii)` of Lemma 1.1: any `(x, y) ∈ gEven s ∪ gOdd s` satisfies `x ≤ 2 * s - 1` and
`x < 2 * y` (i.e. `y > x / 2`). -/
theorem le_and_lt_two_mul_of_mem_gEven_union_gOdd {s : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ gEven s ∪ gOdd s) : p.1 ≤ 2 * s - 1 ∧ p.1 < 2 * p.2 := by
  rcases hp with hp | hp
  · rw [mem_gEven_iff] at hp
    rcases hp with ⟨k, hk, hp1, hlo, _⟩
    have hpow : 1 ≤ 2 ^ (s - k - 1) := Nat.two_pow_pos _
    omega
  · rw [mem_gOdd_iff] at hp
    rcases hp with ⟨k, hk, hp1, hlo, _⟩
    have hpow : 1 ≤ 2 ^ (s - k - 1) := Nat.two_pow_pos _
    omega

/-- Rational version of Part `(iii)` of Lemma 1.1: `p.1 ≤ 2 * s - 1` and `(p.2 : ℚ) > p.1 / 2`.
-/
theorem le_and_half_lt_of_mem_gEven_union_gOdd {s : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ gEven s ∪ gOdd s) : p.1 ≤ 2 * s - 1 ∧ (p.1 : ℚ) / 2 < (p.2 : ℚ) := by
  obtain ⟨h1, h2⟩ := le_and_lt_two_mul_of_mem_gEven_union_gOdd hp
  refine ⟨h1, ?_⟩
  have hq : (p.1 : ℚ) < 2 * (p.2 : ℚ) := by exact_mod_cast h2
  linarith

private lemma odd_mul_two_pow_inj {a b n m : ℕ}
    (h : (2 * a + 1) * 2 ^ n = (2 * b + 1) * 2 ^ m) : a = b ∧ n = m := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => exact ⟨by simpa using h, rfl⟩
    | succ m =>
      have heven : 2 ∣ (2 * a + 1) * 2 ^ 0 := by
        rw [h, Nat.pow_succ]
        exact ⟨(2 * b + 1) * 2 ^ m, by ring⟩
      simp at heven
  | succ n ih =>
    cases m with
    | zero =>
      have heven : 2 ∣ (2 * b + 1) * 2 ^ 0 := by
        rw [← h, Nat.pow_succ]
        exact ⟨(2 * a + 1) * 2 ^ n, by ring⟩
      simp at heven
    | succ m =>
      have hsub : (2 * a + 1) * 2 ^ n = (2 * b + 1) * 2 ^ m := by
        rw [Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc, ← Nat.mul_assoc] at h
        exact Nat.eq_of_mul_eq_mul_right (by decide) h
      obtain ⟨hab, hnm⟩ := ih hsub
      exact ⟨hab, congrArg Nat.succ hnm⟩

/-- The candidate Grundy sets `gSet s` are pairwise disjoint across `s : ℕ`. -/
theorem gSet_disjoint {s₁ s₂ : ℕ} (hne : s₁ ≠ s₂) : Disjoint (gSet s₁) (gSet s₂) := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  rcases mem_gSet_iff.mp hp₁ with ⟨n₁, h1⟩ | h1 | h1 <;>
    rcases mem_gSet_iff.mp hp₂ with ⟨n₂, h2⟩ | h2 | h2
  · rw [mem_gBlock_iff] at h1 h2
    have hpow1 : 1 ≤ (2 * s₁ + 1) * 2 ^ n₁ := Nat.mul_pos (by omega) (Nat.two_pow_pos n₁)
    have hpow2 : 1 ≤ (2 * s₂ + 1) * 2 ^ n₂ := Nat.mul_pos (by omega) (Nat.two_pow_pos n₂)
    have heq : (2 * s₁ + 1) * 2 ^ n₁ = (2 * s₂ + 1) * 2 ^ n₂ := by omega
    exact hne (odd_mul_two_pow_inj heq).1
  · have hb := (two_mul_le_of_mem_gBlock h1).2
    have hs := (le_and_lt_two_mul_of_mem_gEven_union_gOdd (.inl h2)).2
    omega
  · have hb := (two_mul_le_of_mem_gBlock h1).2
    have hs := (le_and_lt_two_mul_of_mem_gEven_union_gOdd (.inr h2)).2
    omega
  · have hb := (two_mul_le_of_mem_gBlock h2).2
    have hs := (le_and_lt_two_mul_of_mem_gEven_union_gOdd (.inl h1)).2
    omega
  · rw [mem_gEven_iff] at h1 h2
    rcases h1 with ⟨k₁, hk₁, hx₁, hlo₁, hhi₁⟩
    rcases h2 with ⟨k₂, hk₂, hx₂, hlo₂, hhi₂⟩
    have hk : k₁ = k₂ := by omega
    subst hk
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hp1 : 1 ≤ 2 ^ (s₁ - k₁) := Nat.two_pow_pos _
      have hpow : 2 ^ (s₁ - k₁) ≤ 2 ^ (s₂ - k₁ - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · have hp2 : 1 ≤ 2 ^ (s₂ - k₁) := Nat.two_pow_pos _
      have hpow : 2 ^ (s₂ - k₁) ≤ 2 ^ (s₁ - k₁ - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
  · rw [mem_gEven_iff] at h1
    rw [mem_gOdd_iff] at h2
    rcases h1 with ⟨k₁, _, hx₁, _⟩
    rcases h2 with ⟨k₂, _, hx₂, _⟩
    omega
  · have hb := (two_mul_le_of_mem_gBlock h2).2
    have hs := (le_and_lt_two_mul_of_mem_gEven_union_gOdd (.inr h1)).2
    omega
  · rw [mem_gOdd_iff] at h1
    rw [mem_gEven_iff] at h2
    rcases h1 with ⟨k₁, _, hx₁, _⟩
    rcases h2 with ⟨k₂, _, hx₂, _⟩
    omega
  · rw [mem_gOdd_iff] at h1 h2
    rcases h1 with ⟨k₁, hk₁, hx₁, hlo₁, hhi₁⟩
    rcases h2 with ⟨k₂, hk₂, hx₂, hlo₂, hhi₂⟩
    have hk : k₁ = k₂ := by omega
    subst hk
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hp1 : 1 ≤ 2 ^ (s₁ - k₁) := Nat.two_pow_pos _
      have hpow : 2 ^ (s₁ - k₁) ≤ 2 ^ (s₂ - k₁ - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · have hp2 : 1 ≤ 2 ^ (s₂ - k₁) := Nat.two_pow_pos _
      have hpow : 2 ^ (s₂ - k₁) ≤ 2 ^ (s₁ - k₁ - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega

end Papers.arxiv_2312_02477
