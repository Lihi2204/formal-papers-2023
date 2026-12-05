module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kean Fallon, Ethan Manhart, Joe Miller,
   Hunter Rehm, Nathan Warnberg, Laura Zinnel, "Rainbow numbers of $[m] \times [n]$ for $x_1 +
   x_2 = x_3$", arXiv:2301.10349, https://arxiv.org/abs/2301.10349. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.RainbowSchur.Basic
public import PaperLib.Combinatorics.Additive.RainbowSchur.Grid

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries for Rainbow Numbers of $[m] \times [n]$ for $x_1 + x_2 = x_3$

This module formalizes the foundational definitions, structural lemmas, and counterexamples
for rainbow-free colorings of two-dimensional integer grids $[m] \times [n]$ under componentwise
addition $x_1 + x_2 = x_3$:

1. **Diagonal color sets and contributing diagonals** (`diagColorSet`, `gridColorSet`,
   `IsContributesColor`, `IsContributingDiag`): tracks color palettes on individual diagonals
   $D_k$ and identifies the least off-diagonal $D_j$ introducing each non-main-diagonal color.
2. **Main-diagonal first-appearance indices** (`mainFirstIndex`): 1-indexed first-occurrence
   positions $s_1 < s_2 < \dots < s_\ell$ of colors along $D_m$, together with doubling and
   exponential growth bounds (`two_mul_mainFirstIndex_le_succ`,
   `two_pow_sub_one_le_mainFirstIndex`).
3. **Foundational bounds on main and off-diagonal colors** (`fgrww_rainbow_lem`,
   `fgrww_two_pow_cor`, `fgrww_rainbow_thm`, `lem_s2`, `lem_mn_lower`, `lem_one_distinct_color`,
   `cor_m_eq_two`, `cor_main_lt_three`, `lem_ell_minus_three`, `cor_contributing_off_diag`):
   establishes the lower bound $\mathrm{rb}([m] \times [n]) \ge m + n + 1$, exactness for
   $m = 2$, the main-diagonal lower bound $|c(D_m)| \ge 3$ for $3 \le m \le n$, and counting
   bounds for contributing and non-contributing off-diagonals.
4. **Jumps, surrounding diagonals, $W$/$Y$ blocks, and consecutive pairs** (`IsJump`,
   `jumpDistance`, `jumpS`, `inBlockW1`, `inBlockW2`, `inBlockW`, `inBlockY1`, `inBlockY2`,
   `inBlockY`, `IsConsecContribPair`, `IsHorizPair`, `IsVertPair`, `IsContribDisjointCorner`,
   `lem_inside_S`, `lem_outside_S`, `lem_diag_sum`, `lem_diag_sub`, `lem_hor_vert_pairs`):
   develops jump geometry, the Landing Lemma for sums and differences, block partitions relative
   to $(s_2, s_2)$, and the impossibility of color-disjoint contributing corners.

## Main declarations

- `diagColorSet`, `gridColorSet`, `IsContributesColor`, `IsContributingDiag`.
- `mainFirstIndex`, `mainFirstIndex_one_eq`, `mainFirstIndex_strictMono`,
  `two_mul_mainFirstIndex_le_succ`, `two_pow_sub_one_le_mainFirstIndex`.
- `fgrww_rainbow_lem`, `fgrww_two_pow_cor`, `fgrww_rainbow_thm`, `lem_s2`, `lem_mn_lower`,
  `lem_one_distinct_color`, `cor_m_eq_two`, `cor_main_lt_three`, `lem_ell_minus_three`,
  `cor_contributing_off_diag`.
- `IsJump`, `jumpDistance`, `jumpS`, `ex_jump_distance`, `lem_inside_S`, `lem_outside_S`,
  `lem_diag_sum`, `lem_diag_sub`.
- `inBlockW1`, `inBlockW2`, `inBlockW`, `inBlockY1`, `inBlockY2`, `inBlockY`,
  `inBlockW_or_inBlockY`, `IsConsecContribPair`, `IsHorizPair`, `IsVertPair`,
  `IsContribDisjointCorner`, `lem_hor_vert_pairs`, `unrepairedCornerCounterexample`,
  `counterexample_lem_hor_vert_pairs_unrepaired`.

## Source correspondence

Corresponds to Section  of
`FinalDraftJan2023_2.tex`.

## Formalization Notes

- In Lemma , the proof claims that the four points of a
  contributing disjoint corner $P = P_v \cup P_h$ have pairwise distinct colors. In an arbitrary
  rainbow-free coloring (not assumed to be an $(m+n+1)$-coloring), distinct contributing
  diagonals can share colors or repeat colors on non-contributing elements; `lem_hor_vert_pairs`
  is repaired with the explicit hypothesis `Disjoint ({v₁, v₂}.image c) ({h₁, h₂}.image c)`,
  and `counterexample_lem_hor_vert_pairs_unrepaired` exhibits a concrete rainbow-free coloring
  of `[4] × [4]` admitting a contributing disjoint corner without color disjointness.
- In the prose definition of $Y_1$ and $Y_2$ (preceding Figure ), the
  boundary inequalities are written with strict `< s_2` and `m < y + s_2`; `inBlockY1` and
  `inBlockY2` use `p.2 ≤ mainFirstIndex c m 2` and `n < p.2 + mainFirstIndex c m 2` so that
  $W$ and $Y$ partition $[m] \times [n]$ (`inBlockW_or_inBlockY`), matching Figure
  .
-/

namespace Papers.arxiv_2301_10349

@[expose] public section

section ContributingDiagonals

/-- The set of colors appearing on the `k`-th diagonal `Finset.gridDiag m n k`. -/
def diagColorSet (c : ℕ × ℕ → ℕ) (m n k : ℕ) : Finset ℕ :=
  (Finset.gridDiag m n k).image c

/-- Definitional equality for `diagColorSet`. -/
theorem diagColorSet_def (c : ℕ × ℕ → ℕ) (m n k : ℕ) :
    diagColorSet c m n k = (Finset.gridDiag m n k).image c :=
  rfl

/-- Membership characterization for `diagColorSet`. -/
@[simp, grind =]
theorem mem_diagColorSet_iff {c : ℕ × ℕ → ℕ} {m n k x : ℕ} :
    x ∈ diagColorSet c m n k ↔ ∃ p ∈ Finset.gridDiag m n k, c p = x :=
  Finset.mem_image

/-- The set of all colors appearing on the grid `Finset.gridBox m n`. -/
def gridColorSet (c : ℕ × ℕ → ℕ) (m n : ℕ) : Finset ℕ :=
  (Finset.gridBox m n).image c

/-- Definitional equality for `gridColorSet`. -/
theorem gridColorSet_def (c : ℕ × ℕ → ℕ) (m n : ℕ) :
    gridColorSet c m n = (Finset.gridBox m n).image c :=
  rfl

/-- Membership characterization for `gridColorSet`. -/
@[simp, grind =]
theorem mem_gridColorSet_iff {c : ℕ × ℕ → ℕ} {m n x : ℕ} :
    x ∈ gridColorSet c m n ↔ ∃ p ∈ Finset.gridBox m n, c p = x :=
  Finset.mem_image

/-- Every diagonal color set is a subset of `gridColorSet c m n`. -/
theorem diagColorSet_subset_gridColorSet (c : ℕ × ℕ → ℕ) (m n k : ℕ) :
    diagColorSet c m n k ⊆ gridColorSet c m n :=
  Finset.image_subset_image (Finset.filter_subset _ _)

/-- Off-diagonal `D_j` contributes color `x` under `c` if `x ∈ c(D_j) \ c(D_m)` and
`x ∉ c(D_i)` for all `1 ≤ i < j`. -/
def IsContributesColor (c : ℕ × ℕ → ℕ) (m n j x : ℕ) : Prop :=
  j ∈ Finset.Icc 1 (m + n - 1) ∧ j ≠ m ∧
    x ∈ diagColorSet c m n j \ diagColorSet c m n m ∧
    ∀ i ∈ Finset.Icc 1 (m + n - 1), i < j → x ∉ diagColorSet c m n i

/-- Definitional equality for `IsContributesColor`. -/
theorem isContributesColor_def (c : ℕ × ℕ → ℕ) (m n j x : ℕ) :
    IsContributesColor c m n j x =
      (j ∈ Finset.Icc 1 (m + n - 1) ∧ j ≠ m ∧
        x ∈ diagColorSet c m n j \ diagColorSet c m n m ∧
        ∀ i ∈ Finset.Icc 1 (m + n - 1), i < j → x ∉ diagColorSet c m n i) :=
  rfl

/-- Characterization of `IsContributesColor`. -/
theorem isContributesColor_iff {c : ℕ × ℕ → ℕ} {m n j x : ℕ} :
    IsContributesColor c m n j x ↔
      j ∈ Finset.Icc 1 (m + n - 1) ∧ j ≠ m ∧
        x ∈ diagColorSet c m n j \ diagColorSet c m n m ∧
        ∀ i ∈ Finset.Icc 1 (m + n - 1), i < j → x ∉ diagColorSet c m n i :=
  Iff.rfl

/-- Decidability instance for `IsContributesColor`. -/
scoped instance instDecidableIsContributesColor (c : ℕ × ℕ → ℕ) (m n j x : ℕ) :
    Decidable (IsContributesColor c m n j x) :=
  inferInstanceAs (Decidable (j ∈ Finset.Icc 1 (m + n - 1) ∧ j ≠ m ∧
    x ∈ diagColorSet c m n j \ diagColorSet c m n m ∧
    ∀ i ∈ Finset.Icc 1 (m + n - 1), i < j → x ∉ diagColorSet c m n i))

/-- Any color contributed by an off-diagonal does not appear on the main diagonal `D_m`. -/
theorem IsContributesColor.notMem_main {c : ℕ × ℕ → ℕ} {m n j x : ℕ}
    (h : IsContributesColor c m n j x) : x ∉ diagColorSet c m n m :=
  (Finset.mem_sdiff.mp h.2.2.1).2

/-- A color contributed by `D_j` does not appear on any earlier diagonal `D_i` (`i < j`). -/
theorem IsContributesColor.notMem_of_lt {c : ℕ × ℕ → ℕ} {m n i j x : ℕ}
    (h : IsContributesColor c m n j x) (hij : i < j) : x ∉ diagColorSet c m n i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [diagColorSet_def, Finset.gridDiag_eq_empty_of_zero, Finset.image_empty]
    exact Finset.notMem_empty x
  · have hj_le := (Finset.mem_Icc.mp h.1).2
    exact h.2.2.2 i (Finset.mem_Icc.mpr ⟨hi0, by omega⟩) hij

/-- In a rainbow-free coloring of `[m] × [n]` (`m ≤ n`), an off-diagonal `D_j` contributes at
most one color. -/
theorem IsContributesColor.eq_of_diag {c : ℕ × ℕ → ℕ} {m n j x y : ℕ}
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c) (hmn : m ≤ n)
    (hx : IsContributesColor c m n j x) (hy : IsContributesColor c m n j y) : x = y := by
  have hle := Finset.card_image_gridDiag_sdiff_main_le_one (x := j) hfree hmn
  exact Finset.card_le_one.mp hle x hx.2.2.1 y hy.2.2.1

/-- Each color `x` is contributed by at most one diagonal `D_j`. -/
theorem IsContributesColor.diag_eq_of_color {c : ℕ × ℕ → ℕ} {m n j₁ j₂ x : ℕ}
    (h₁ : IsContributesColor c m n j₁ x) (h₂ : IsContributesColor c m n j₂ x) : j₁ = j₂ := by
  have hx₁ : x ∈ diagColorSet c m n j₁ := (Finset.mem_sdiff.mp h₁.2.2.1).1
  have hx₂ : x ∈ diagColorSet c m n j₂ := (Finset.mem_sdiff.mp h₂.2.2.1).1
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · exact False.elim (h₂.notMem_of_lt hlt hx₁)
  · rfl
  · exact False.elim (h₁.notMem_of_lt hgt hx₂)

/-- In a rainbow-free coloring (`m ≤ n`), if `D_j` contributes `x` and `D_i` (`i ≠ j`) is a
contributing diagonal, then `x` does not appear on `D_i`. -/
theorem IsContributesColor.notMem_of_ne {c : ℕ × ℕ → ℕ} {m n i j x : ℕ}
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c) (hmn : m ≤ n)
    (hj : IsContributesColor c m n j x) (hi : ∃ y, IsContributesColor c m n i y)
    (hij : i ≠ j) : x ∉ diagColorSet c m n i := by
  obtain ⟨y, hy⟩ := hi
  intro hxi
  have hxs : x ∈ diagColorSet c m n i \ diagColorSet c m n m :=
    Finset.mem_sdiff.mpr ⟨hxi, hj.notMem_main⟩
  have hle := Finset.card_image_gridDiag_sdiff_main_le_one (x := i) hfree hmn
  have hxy : x = y := Finset.card_le_one.mp hle x hxs y hy.2.2.1
  exact hij (hy.diag_eq_of_color (hxy ▸ hj))

/-- Diagonal `D_j` is a contributing diagonal if it contributes some color. -/
def IsContributingDiag (c : ℕ × ℕ → ℕ) (m n j : ℕ) : Prop :=
  ∃ x, IsContributesColor c m n j x

/-- Definitional equality for `IsContributingDiag`. -/
theorem isContributingDiag_def (c : ℕ × ℕ → ℕ) (m n j : ℕ) :
    IsContributingDiag c m n j = ∃ x, IsContributesColor c m n j x :=
  rfl

/-- Characterization of `IsContributingDiag`. -/
theorem isContributingDiag_iff {c : ℕ × ℕ → ℕ} {m n j : ℕ} :
    IsContributingDiag c m n j ↔ ∃ x, IsContributesColor c m n j x :=
  Iff.rfl

/-- Bounded characterization of `IsContributingDiag` over `diagColorSet c m n j`. -/
theorem isContributingDiag_iff_exists_mem {c : ℕ × ℕ → ℕ} {m n j : ℕ} :
    IsContributingDiag c m n j ↔
      ∃ x ∈ diagColorSet c m n j, IsContributesColor c m n j x :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨x, (Finset.mem_sdiff.mp hx.2.2.1).1, hx⟩, fun ⟨x, _, hx⟩ ↦ ⟨x, hx⟩⟩

/-- Decidability instance for `IsContributingDiag`. -/
scoped instance instDecidableIsContributingDiag (c : ℕ × ℕ → ℕ) (m n j : ℕ) :
    Decidable (IsContributingDiag c m n j) :=
  decidable_of_iff
    (∃ x ∈ diagColorSet c m n j, IsContributesColor c m n j x)
    isContributingDiag_iff_exists_mem.symm

/-- Every contributing diagonal is an off-diagonal (`j ≠ m`). -/
theorem IsContributingDiag.ne_main {c : ℕ × ℕ → ℕ} {m n j : ℕ}
    (h : IsContributingDiag c m n j) : j ≠ m :=
  let ⟨_, hx⟩ := h
  hx.2.1

/-- Every contributing diagonal index lies in `Finset.Icc 1 (m + n - 1)`. -/
theorem IsContributingDiag.mem_Icc {c : ℕ × ℕ → ℕ} {m n j : ℕ}
    (h : IsContributingDiag c m n j) : j ∈ Finset.Icc 1 (m + n - 1) :=
  let ⟨_, hx⟩ := h
  hx.1

/-- Version of `IsContributesColor.notMem_of_ne` taking `IsContributingDiag c m n i`. -/
theorem IsContributesColor.notMem_of_isContributingDiag {c : ℕ × ℕ → ℕ} {m n i j x : ℕ}
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c) (hmn : m ≤ n)
    (hj : IsContributesColor c m n j x) (hi : IsContributingDiag c m n i)
    (hij : i ≠ j) : x ∉ diagColorSet c m n i :=
  hj.notMem_of_ne hfree hmn hi hij

end ContributingDiagonals

section MainFirstIndices

/-- The 1-indexed first-appearance position `s_k` of the `k`-th color along the main diagonal
`{(i, i) : 1 ≤ i ≤ m}` (defaulting to `0` if fewer than `k` colors appear). -/
noncomputable def mainFirstIndex (c : ℕ × ℕ → ℕ) (m k : ℕ) : ℕ :=
  Nat.firstColorIndex (fun i ↦ c (i, i)) m (k - 1)

/-- Definitional equality for `mainFirstIndex`. -/
theorem mainFirstIndex_def (c : ℕ × ℕ → ℕ) (m k : ℕ) :
    mainFirstIndex c m k = Nat.firstColorIndex (fun i ↦ c (i, i)) m (k - 1) :=
  rfl

private theorem card_firstColorPos_main_eq (c : ℕ × ℕ → ℕ) {m n : ℕ} (hmn : m ≤ n) :
    (Nat.firstColorPos (fun i ↦ c (i, i)) m).card = (diagColorSet c m n m).card := by
  rw [Nat.card_firstColorPos_eq, diagColorSet_def, Finset.image_gridDiag_main_eq c hmn]

/-- For `1 ≤ m`, the first main-diagonal index `mainFirstIndex c m 1` is `1`. -/
theorem mainFirstIndex_one_eq (c : ℕ × ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    mainFirstIndex c m 1 = 1 :=
  Nat.firstColorIndex_zero_eq_one (fun i ↦ c (i, i)) hm

/-- Strict monotonicity of `mainFirstIndex` on valid 1-based indices `1 ≤ i < j ≤ |c(D_m)|`. -/
theorem mainFirstIndex_strictMono (c : ℕ × ℕ → ℕ) {m n i j : ℕ} (hmn : m ≤ n)
    (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ (diagColorSet c m n m).card) :
    mainFirstIndex c m i < mainFirstIndex c m j := by
  rw [mainFirstIndex_def, mainFirstIndex_def]
  have hj' : j - 1 < (Nat.firstColorPos (fun x ↦ c (x, x)) m).card := by
    rw [card_firstColorPos_main_eq c hmn]
    omega
  exact Nat.firstColorIndex_strictMono (fun x ↦ c (x, x)) (by omega) hj'

/-- For `1 ≤ k ≤ |c(D_m)|` (`m ≤ n`), `mainFirstIndex c m k` lies in `Finset.Icc 1 m`. -/
theorem mainFirstIndex_mem_Icc (c : ℕ × ℕ → ℕ) {m n k : ℕ} (hmn : m ≤ n)
    (hk1 : 1 ≤ k) (hk : k ≤ (diagColorSet c m n m).card) :
    mainFirstIndex c m k ∈ Finset.Icc 1 m := by
  rw [mainFirstIndex_def]
  have hk' : k - 1 < ((Finset.Icc 1 m).image (fun x ↦ c (x, x))).card := by
    rw [← Finset.image_gridDiag_main_eq c hmn, ← diagColorSet_def]
    omega
  exact Nat.firstColorIndex_mem_Icc (fun x ↦ c (x, x)) hk'

/-- Distinct valid indices `1 ≤ i ≠ j ≤ |c(D_m)|` yield distinct main-diagonal colors at
`mainFirstIndex`. -/
theorem c_mainFirstIndex_ne (c : ℕ × ℕ → ℕ) {m n i j : ℕ} (hmn : m ≤ n)
    (hi1 : 1 ≤ i) (hi : i ≤ (diagColorSet c m n m).card)
    (hj1 : 1 ≤ j) (hj : j ≤ (diagColorSet c m n m).card) (hij : i ≠ j) :
    c (mainFirstIndex c m i, mainFirstIndex c m i) ≠
      c (mainFirstIndex c m j, mainFirstIndex c m j) := by
  rw [mainFirstIndex_def, mainFirstIndex_def]
  have hi' : i - 1 < (Nat.firstColorPos (fun x ↦ c (x, x)) m).card := by
    rw [card_firstColorPos_main_eq c hmn]
    omega
  have hj' : j - 1 < (Nat.firstColorPos (fun x ↦ c (x, x)) m).card := by
    rw [card_firstColorPos_main_eq c hmn]
    omega
  exact Nat.c_firstColorIndex_ne (fun x ↦ c (x, x)) hi' hj' (by omega)

/-- Doubling lower bound `2 * s_i ≤ s_{i+1}` along the main diagonal of a rainbow-free grid. -/
theorem two_mul_mainFirstIndex_le_succ {c : ℕ × ℕ → ℕ} {m n i : ℕ}
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c) (hmn : m ≤ n)
    (hi1 : 1 ≤ i) (hi : i + 1 ≤ (diagColorSet c m n m).card) :
    2 * mainFirstIndex c m i ≤ mainFirstIndex c m (i + 1) := by
  rw [mainFirstIndex_def, mainFirstIndex_def]
  have hfree_main := Finset.isRainbowAddFree_mainDiag hfree hmn
  have hi' : (i - 1) + 1 < ((Finset.Icc 1 m).image (fun x ↦ c (x, x))).card := by
    rw [← Finset.image_gridDiag_main_eq c hmn, ← diagColorSet_def]
    omega
  have hsub : i + 1 - 1 = (i - 1) + 1 := by omega
  rw [hsub]
  exact Nat.two_mul_firstColorIndex_le_succ hfree_main hi'

/-- Exponential lower bound `2 ^ (k - 1) ≤ s_k` along the main diagonal of a rainbow-free
grid. -/
theorem two_pow_sub_one_le_mainFirstIndex {c : ℕ × ℕ → ℕ} {m n k : ℕ}
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c) (hmn : m ≤ n)
    (hk1 : 1 ≤ k) (hk : k ≤ (diagColorSet c m n m).card) :
    2 ^ (k - 1) ≤ mainFirstIndex c m k := by
  rw [mainFirstIndex_def]
  have hfree_main := Finset.isRainbowAddFree_mainDiag hfree hmn
  have hk' : k - 1 < ((Finset.Icc 1 m).image (fun x ↦ c (x, x))).card := by
    rw [← Finset.image_gridDiag_main_eq c hmn, ← diagColorSet_def]
    omega
  exact Nat.two_pow_le_firstColorIndex hfree_main hk'

/-- Every main-diagonal position `i < mainFirstIndex c m k` has color `c (i, i)` among the
first `k - 1` main-diagonal colors `c (s_1, s_1), ..., c (s_{k-1}, s_{k-1})`. -/
theorem c_diag_mem_of_lt_mainFirstIndex {c : ℕ × ℕ → ℕ} {m i k : ℕ}
    (hi : i ∈ Finset.Icc 1 m) (hik : i < mainFirstIndex c m k) :
    c (i, i) ∈ (Finset.Icc 1 (k - 1)).image
      fun j ↦ c (mainFirstIndex c m j, mainFirstIndex c m j) := by
  have hk_lt : k - 1 < (Nat.firstColorPos (fun x ↦ c (x, x)) m).card := by
    by_contra hnot
    have h0 : mainFirstIndex c m k = 0 := by
      rw [mainFirstIndex_def, Nat.firstColorIndex_def, dite_eq_right_of_eq_false (eq_false hnot)]
    omega
  have hi_icc := Finset.mem_Icc.mp hi
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    have h1 : mainFirstIndex c m 0 = 1 :=
      Nat.firstColorIndex_zero_eq_one (fun x ↦ c (x, x)) (by omega)
    omega
  obtain ⟨j₀, hj₀_lt, _, hj₀_eq⟩ :=
    Nat.exists_lt_firstColorIndex_eq (fun x ↦ c (x, x)) hi
  have hj₀_k : j₀ < k - 1 := by
    by_contra hge
    have hle_idx : mainFirstIndex c m k ≤ Nat.firstColorIndex (fun x ↦ c (x, x)) m j₀ := by
      rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hlt
      · rfl
      · exact le_of_lt (Nat.firstColorIndex_strictMono (fun x ↦ c (x, x)) hlt hj₀_lt)
    omega
  refine Finset.mem_image.mpr ⟨j₀ + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  rw [mainFirstIndex_def]
  simpa using hj₀_eq

/-- Every `i ∈ Finset.Icc 1 m` has a 1-based main-diagonal color index
`k ∈ Finset.Icc 1 (diagColorSet c m n m).card` with `mainFirstIndex c m k ≤ i` and
`c (mainFirstIndex c m k, mainFirstIndex c m k) = c (i, i)`. -/
theorem exists_mainFirstIndex_eq (c : ℕ × ℕ → ℕ) {m n i : ℕ} (hmn : m ≤ n)
    (hi : i ∈ Finset.Icc 1 m) :
    ∃ k ∈ Finset.Icc 1 (diagColorSet c m n m).card,
      mainFirstIndex c m k ≤ i ∧
        c (mainFirstIndex c m k, mainFirstIndex c m k) = c (i, i) := by
  obtain ⟨j₀, hj₀_lt, hj₀_le, hj₀_eq⟩ :=
    Nat.exists_lt_firstColorIndex_eq (fun x ↦ c (x, x)) hi
  rw [card_firstColorPos_main_eq c hmn] at hj₀_lt
  refine ⟨j₀ + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
  · simpa [mainFirstIndex_def] using hj₀_le
  · simpa [mainFirstIndex_def] using hj₀_eq

end MainFirstIndices

section FoundationalBounds

/-- 1D doubling and exponential bounds for exact rainbow-free colorings of `[m]` onto
`{0, ..., r - 1}` (`Finset.range r`). -/
theorem fgrww_rainbow_lem {c : ℕ → ℕ} {m r : ℕ}
    (hexact : (Finset.Icc 1 m).IsExactColoring (Finset.range r) c)
    (hfree : (Finset.Icc 1 m).IsRainbowAddFree c) :
    (∀ i, i + 1 < r →
      2 * Nat.firstColorIndex c m i ≤ Nat.firstColorIndex c m (i + 1)) ∧
    (∀ i, i < r → 2 ^ i ≤ Nat.firstColorIndex c m i) := by
  have hcard : ((Finset.Icc 1 m).image c).card = r := by
    rw [Finset.isExactColoring_iff.mp hexact, Finset.card_range]
  refine ⟨fun i hi ↦ Nat.two_mul_firstColorIndex_le_succ hfree (hcard ▸ hi),
    fun i hi ↦ Nat.two_pow_le_firstColorIndex hfree (hcard ▸ hi)⟩

/-- Exponential growth `2 ^ (i - 2) * s_2 ≤ s_i` and `2 ^ (ℓ - 2) * s_2 ≤ m` for any
rainbow-free coloring of `[m]`. -/
theorem fgrww_two_pow_cor {c : ℕ → ℕ} {m : ℕ}
    (hfree : (Finset.Icc 1 m).IsRainbowAddFree c) :
    (∀ i, 2 ≤ i → i ≤ ((Finset.Icc 1 m).image c).card →
      2 ^ (i - 2) * Nat.firstColorIndex c m 1 ≤ Nat.firstColorIndex c m (i - 1)) ∧
    (2 ≤ ((Finset.Icc 1 m).image c).card →
      2 ^ (((Finset.Icc 1 m).image c).card - 2) * Nat.firstColorIndex c m 1 ≤ m) := by
  refine ⟨fun i hi2 hil ↦ ?_, Nat.two_pow_sub_two_mul_firstColorIndex_one_le hfree⟩
  have h1 : 1 ≤ i - 1 := by omega
  have hlt : i - 1 < ((Finset.Icc 1 m).image c).card := by omega
  have hpow := Nat.two_pow_mul_firstColorIndex_one_le hfree h1 hlt
  have hsub : i - 1 - 1 = i - 2 := by omega
  rwa [hsub] at hpow

/-- For `3 ≤ m`, the rainbow Schur number of `[m]` for `x_1 + x_2 = x_3` equals
`⌊Real.logb 2 m + 2⌋`. -/
theorem fgrww_rainbow_thm {m : ℕ} (hm : 3 ≤ m) :
    ((Finset.Icc 1 m).rainbowSchurNumber : ℝ) = ⌊Real.logb 2 m + 2⌋ :=
  Nat.rainbowSchurNumber_Icc_eq_floor_logb_add_two hm

/-- Main-diagonal logarithmic color bounds for a rainbow-free coloring of `[m] × [n]` (`m ≤ n`):
`|c(D_m)| ≤ ⌊Real.logb 2 m + 1⌋` and, when `2 ≤ |c(D_m)|`,
`|c(D_m)| ≤ Real.logb 2 (m / s_2) + 2`. -/
theorem lem_s2 {c : ℕ × ℕ → ℕ} {m n : ℕ} (hmn : m ≤ n)
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c) :
    ((diagColorSet c m n m).card : ℝ) ≤ ⌊Real.logb 2 m + 1⌋ ∧
    (2 ≤ (diagColorSet c m n m).card →
      ((diagColorSet c m n m).card : ℝ) ≤
        Real.logb 2 ((m : ℝ) / (mainFirstIndex c m 2 : ℝ)) + 2) := by
  rw [diagColorSet_def]
  refine ⟨Finset.card_image_gridDiag_main_le_logb_add_one hmn hfree, fun h2 ↦ ?_⟩
  rw [mainFirstIndex_def]
  exact Finset.card_image_gridDiag_main_le_logb_add_two hmn hfree h2

/-- Lower bound `m + n + 1 ≤ (Finset.gridBox m n).rainbowSchurNumber` for `2 ≤ m ≤ n`. -/
theorem lem_mn_lower {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    m + n + 1 ≤ (Finset.gridBox m n).rainbowSchurNumber :=
  Nat.le_rainbowSchurNumber_gridBox hm (hm.trans hmn)

/-- Each diagonal `D_x` contains at most one color not in `c(D_m)` (trivially `0` when `x = m`). -/
theorem lem_one_distinct_color {c : ℕ × ℕ → ℕ} {m n x : ℕ}
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c) (hmn : m ≤ n) :
    (diagColorSet c m n x \ diagColorSet c m n m).card ≤ 1 :=
  Finset.card_image_gridDiag_sdiff_main_le_one hfree hmn

/-- Exact rainbow Schur number `(Finset.gridBox 2 n).rainbowSchurNumber = n + 3` for `2 ≤ n`. -/
theorem cor_m_eq_two {m n : ℕ} (hm : m = 2) (hmn : m ≤ n) :
    (Finset.gridBox m n).rainbowSchurNumber = m + n + 1 := by
  subst hm
  rw [Nat.rainbowSchurNumber_gridBox_two hmn]
  omega

/-- Any exact rainbow-free `(m + n + 1)`-coloring of `[m] × [n]` with `3 ≤ m ≤ n` uses at
least `3` colors on the main diagonal `D_m`. -/
theorem cor_main_lt_three {c : ℕ × ℕ → ℕ} {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n)
    (hexact : (Finset.gridBox m n).IsExactColoring (Finset.Icc 1 (m + n + 1)) c)
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c) :
    3 ≤ (diagColorSet c m n m).card := by
  rw [Finset.isExactColoring_iff] at hexact
  have hgrid : ((Finset.gridBox m n).image c).card = m + n + 1 := by
    rw [hexact, Nat.card_Icc]
    omega
  have hsdiff := Finset.card_image_gridBox_sdiff_main_le hfree (by omega : 1 ≤ m) hmn
  have hunion : (Finset.gridBox m n).image c ⊆
      ((Finset.gridBox m n).image c \ (Finset.gridDiag m n m).image c) ∪
        (Finset.gridDiag m n m).image c := by
    intro x hx
    by_cases h : x ∈ (Finset.gridDiag m n m).image c
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
  have hle := (Finset.card_le_card hunion).trans (Finset.card_union_le _ _)
  rw [diagColorSet_def]
  omega

/-- An exact rainbow-free `(m + n + 1)`-coloring of `[m] × [n]` (`3 ≤ m ≤ n`) has at most
`|c(D_m)| - 3` non-contributing off-diagonals. -/
theorem lem_ell_minus_three {c : ℕ × ℕ → ℕ} {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n)
    (hexact : (Finset.gridBox m n).IsExactColoring (Finset.Icc 1 (m + n + 1)) c)
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c) :
    ((Finset.Icc 1 (m + n - 1)).filter fun k ↦ k ≠ m ∧ ¬ IsContributingDiag c m n k).card ≤
      (diagColorSet c m n m).card - 3 := by
  let I := (Finset.Icc 1 (m + n - 1)).erase m
  let C := I.filter fun k ↦ IsContributingDiag c m n k
  let N := I.filter fun k ↦ ¬ IsContributingDiag c m n k
  have hN_eq : ((Finset.Icc 1 (m + n - 1)).filter
      fun k ↦ k ≠ m ∧ ¬ IsContributingDiag c m n k) = N := by
    ext k
    simp only [N, I, Finset.mem_filter, Finset.mem_erase]
    tauto
  rw [hN_eq]
  have hm_mem : m ∈ Finset.Icc 1 (m + n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hI_card : I.card = m + n - 2 := by
    rw [Finset.card_erase_of_mem hm_mem, Nat.card_Icc]
    omega
  have hCN_sum : C.card + N.card = m + n - 2 := by
    rw [← hI_card]
    exact Finset.card_filter_add_card_filter_not _
  let S := gridColorSet c m n \ diagColorSet c m n m
  have hsub_main : diagColorSet c m n m ⊆ gridColorSet c m n :=
    diagColorSet_subset_gridColorSet c m n m
  have hgrid_card : (gridColorSet c m n).card = m + n + 1 := by
    rw [gridColorSet_def, Finset.isExactColoring_iff.mp hexact, Nat.card_Icc]
    omega
  have hS_card : S.card = m + n + 1 - (diagColorSet c m n m).card := by
    rw [Finset.card_sdiff_of_subset hsub_main, hgrid_card]
  have hS_sub : S ⊆ C.biUnion fun j ↦ diagColorSet c m n j \ diagColorSet c m n m := by
    intro x hx
    rw [Finset.mem_sdiff, mem_gridColorSet_iff] at hx
    obtain ⟨⟨p, hp_box, rfl⟩, hx_not_main⟩ := hx
    rw [← Finset.biUnion_gridDiag_eq_gridBox, Finset.mem_biUnion] at hp_box
    let D := (Finset.Icc 1 (m + n - 1)).filter fun i ↦ c p ∈ diagColorSet c m n i
    have hD_ne : D.Nonempty := by
      obtain ⟨i, hi_icc, hp_diag⟩ := hp_box
      exact ⟨i, Finset.mem_filter.mpr ⟨hi_icc, mem_diagColorSet_iff.mpr ⟨p, hp_diag, rfl⟩⟩⟩
    let j := D.min' hD_ne
    have hj_mem := Finset.mem_filter.mp (Finset.min'_mem D hD_ne)
    have hjm : j ≠ m := fun h ↦ hx_not_main (h ▸ hj_mem.2)
    have hj_contrib : IsContributesColor c m n j (c p) := by
      refine isContributesColor_iff.mpr ⟨hj_mem.1, hjm,
        Finset.mem_sdiff.mpr ⟨hj_mem.2, hx_not_main⟩, fun i hi_icc hij hci ↦ ?_⟩
      have hi_D : i ∈ D := Finset.mem_filter.mpr ⟨hi_icc, hci⟩
      exact absurd (Finset.min'_le D i hi_D) (not_le_of_gt hij)
    have hj_C : j ∈ C := Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨hjm, hj_mem.1⟩, ⟨c p, hj_contrib⟩⟩
    exact Finset.mem_biUnion.mpr ⟨j, hj_C, Finset.mem_sdiff.mpr ⟨hj_mem.2, hx_not_main⟩⟩
  have hS_le_C : S.card ≤ C.card := by
    calc S.card
        ≤ (C.biUnion fun j ↦ diagColorSet c m n j \ diagColorSet c m n m).card :=
          Finset.card_le_card hS_sub
      _ ≤ ∑ j ∈ C, (diagColorSet c m n j \ diagColorSet c m n m).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ C, 1 := Finset.sum_le_sum fun _ _ ↦ lem_one_distinct_color hfree hmn
      _ = C.card := by simp
  have h3 := cor_main_lt_three hm hmn hexact hfree
  omega

/-- Lower bound on the number of contributing off-diagonals in an exact rainbow-free
`(m + n + 1)`-coloring of `[m] × [n]` (`3 ≤ m ≤ n`):
`#contributing ≥ m + n - 1 - Real.logb 2 (m / s_2)`. -/
theorem cor_contributing_off_diag {c : ℕ × ℕ → ℕ} {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n)
    (hexact : (Finset.gridBox m n).IsExactColoring (Finset.Icc 1 (m + n + 1)) c)
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c) :
    (((Finset.Icc 1 (m + n - 1)).filter fun k ↦ IsContributingDiag c m n k).card : ℝ) ≥
      (m : ℝ) + (n : ℝ) - 1 - Real.logb 2 ((m : ℝ) / (mainFirstIndex c m 2 : ℝ)) := by
  let I := (Finset.Icc 1 (m + n - 1)).erase m
  let C := I.filter fun k ↦ IsContributingDiag c m n k
  let N := I.filter fun k ↦ ¬ IsContributingDiag c m n k
  have hC_eq : ((Finset.Icc 1 (m + n - 1)).filter fun k ↦ IsContributingDiag c m n k) = C := by
    ext k
    simp only [C, I, Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨hk1, hk2⟩ ↦ ⟨⟨hk2.ne_main, hk1⟩, hk2⟩, fun ⟨⟨_, hk1⟩, hk2⟩ ↦ ⟨hk1, hk2⟩⟩
  have hN_eq : ((Finset.Icc 1 (m + n - 1)).filter
      fun k ↦ k ≠ m ∧ ¬ IsContributingDiag c m n k) = N := by
    ext k
    simp only [N, I, Finset.mem_filter, Finset.mem_erase]
    tauto
  have hm_mem : m ∈ Finset.Icc 1 (m + n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hI_card : I.card = m + n - 2 := by
    rw [Finset.card_erase_of_mem hm_mem, Nat.card_Icc]
    omega
  have hCN_sum : C.card + N.card = m + n - 2 := by
    rw [← hI_card]
    exact Finset.card_filter_add_card_filter_not _
  have hN_le := lem_ell_minus_three hm hmn hexact hfree
  rw [hN_eq] at hN_le
  have h3 := cor_main_lt_three hm hmn hexact hfree
  have hℓ_le : (diagColorSet c m n m).card ≤ m + n + 1 := by
    have hsub := diagColorSet_subset_gridColorSet c m n m
    have hgrid : (gridColorSet c m n).card = m + n + 1 := by
      rw [gridColorSet_def, Finset.isExactColoring_iff.mp hexact, Nat.card_Icc]
      omega
    exact (Finset.card_le_card hsub).trans_eq hgrid
  have hC_nat : m + n + 1 - (diagColorSet c m n m).card ≤ C.card := by omega
  have hC_real : (m : ℝ) + (n : ℝ) + 1 - ((diagColorSet c m n m).card : ℝ) ≤ (C.card : ℝ) := by
    have hcast : ((m + n + 1 - (diagColorSet c m n m).card : ℕ) : ℝ) ≤ (C.card : ℝ) := by
      exact_mod_cast hC_nat
    rwa [Nat.cast_sub hℓ_le, Nat.cast_add, Nat.cast_add, Nat.cast_one] at hcast
  have hs2 := (lem_s2 hmn hfree).2 (by omega : 2 ≤ (diagColorSet c m n m).card)
  rw [hC_eq]
  linarith

end FoundationalBounds

section JumpGeometry

/-- There is a jump from `α` to `β` if `α.1 < β.1` and `α.2 < β.2`. -/
def IsJump (α β : ℕ × ℕ) : Prop :=
  α.1 < β.1 ∧ α.2 < β.2

/-- Definitional equality for `IsJump`. -/
theorem isJump_def (α β : ℕ × ℕ) :
    IsJump α β = (α.1 < β.1 ∧ α.2 < β.2) :=
  rfl

/-- Characterization of `IsJump`. -/
@[simp, grind =]
theorem isJump_iff {α β : ℕ × ℕ} :
    IsJump α β ↔ α.1 < β.1 ∧ α.2 < β.2 :=
  Iff.rfl

/-- Decidability instance for `IsJump`. -/
scoped instance instDecidableIsJump (α β : ℕ × ℕ) : Decidable (IsJump α β) :=
  inferInstanceAs (Decidable (α.1 < β.1 ∧ α.2 < β.2))

/-- `IsJump α β` holds iff there exists `δ : ℕ × ℕ` with `1 ≤ δ.1`, `1 ≤ δ.2`, and
`α + δ = β`. -/
theorem isJump_iff_exists_add {α β : ℕ × ℕ} :
    IsJump α β ↔ ∃ δ : ℕ × ℕ, 1 ≤ δ.1 ∧ 1 ≤ δ.2 ∧ α + δ = β := by
  rw [isJump_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(β.1 - α.1, β.2 - α.2), by omega, by omega, Prod.ext ?_ ?_⟩
    · change α.1 + (β.1 - α.1) = β.1
      omega
    · change α.2 + (β.2 - α.2) = β.2
      omega
  · rintro ⟨δ, h1, h2, hsum⟩
    have hfst : α.1 + δ.1 = β.1 := congrArg Prod.fst hsum
    have hsnd : α.2 + δ.2 = β.2 := congrArg Prod.snd hsum
    omega

/-- Inside `Finset.gridBox m n`, `IsJump α β` holds iff there exists `δ ∈ Finset.gridBox m n`
with `α + δ = β`. -/
theorem isJump_iff_exists_add_gridBox {m n : ℕ} {α β : ℕ × ℕ}
    (hα : α ∈ Finset.gridBox m n) (hβ : β ∈ Finset.gridBox m n) :
    IsJump α β ↔ ∃ δ ∈ Finset.gridBox m n, α + δ = β := by
  rw [Finset.mem_gridBox_iff] at hα hβ
  rw [isJump_iff_exists_add]
  constructor
  · rintro ⟨δ, h1, h2, hsum⟩
    have hfst : α.1 + δ.1 = β.1 := congrArg Prod.fst hsum
    have hsnd : α.2 + δ.2 = β.2 := congrArg Prod.snd hsum
    exact ⟨δ, Finset.mem_gridBox_iff.mpr ⟨h1, by omega, h2, by omega⟩, hsum⟩
  · rintro ⟨δ, hδ, hsum⟩
    rw [Finset.mem_gridBox_iff] at hδ
    exact ⟨δ, hδ.1, hδ.2.2.1, hsum⟩

/-- The jump distance `(β.1 - α.1) + (β.2 - α.2)` from `α` to `β`. -/
def jumpDistance (α β : ℕ × ℕ) : ℕ :=
  (β.1 - α.1) + (β.2 - α.2)

/-- Definitional equality for `jumpDistance`. -/
theorem jumpDistance_def (α β : ℕ × ℕ) :
    jumpDistance α β = (β.1 - α.1) + (β.2 - α.2) :=
  rfl

/-- Evaluation of `jumpDistance` when `α + δ = β`. -/
theorem jumpDistance_eq_of_add {α β δ : ℕ × ℕ} (h : α + δ = β) :
    jumpDistance α β = δ.1 + δ.2 := by
  have h1 : α.1 + δ.1 = β.1 := congrArg Prod.fst h
  have h2 : α.2 + δ.2 = β.2 := congrArg Prod.snd h
  rw [jumpDistance_def]
  omega

/-- The set of surrounding diagonal indices `S` associated with a jump from `α ∈ D_a` to
`β ∈ D_b` in `[m] × [n]`: diagonals `D_x` (`x ∉ {a, b, m}`) with
`m + α.2 - β.1 < x < m + β.2 - α.1`. -/
def jumpS (m n a b : ℕ) (α β : ℕ × ℕ) : Finset ℕ :=
  (Finset.Icc 1 (m + n - 1)).filter fun x ↦
    m + α.2 < x + β.1 ∧ x + α.1 < m + β.2 ∧ x ≠ a ∧ x ≠ b ∧ x ≠ m

/-- Definitional equality for `jumpS`. -/
theorem jumpS_def (m n a b : ℕ) (α β : ℕ × ℕ) :
    jumpS m n a b α β =
      (Finset.Icc 1 (m + n - 1)).filter fun x ↦
        m + α.2 < x + β.1 ∧ x + α.1 < m + β.2 ∧ x ≠ a ∧ x ≠ b ∧ x ≠ m :=
  rfl

/-- Membership characterization for `jumpS`. -/
@[simp, grind =]
theorem mem_jumpS_iff {m n a b x : ℕ} {α β : ℕ × ℕ} :
    x ∈ jumpS m n a b α β ↔
      x ∈ Finset.Icc 1 (m + n - 1) ∧
        m + α.2 < x + β.1 ∧ x + α.1 < m + β.2 ∧ x ≠ a ∧ x ≠ b ∧ x ≠ m :=
  Finset.mem_filter

/-- Concrete jump verification in `[8] × [12]`: `(2, 7) → (4, 11)` has jump `(2, 4)` and
distance `6`, and `(5, 2) → (7, 3)` has jump `(2, 1)` and distance `3`. -/
theorem ex_jump_distance :
    (2, 7) ∈ Finset.gridBox 8 12 ∧ (4, 11) ∈ Finset.gridBox 8 12 ∧
      IsJump (2, 7) (4, 11) ∧ (2, 7) + (2, 4) = (4, 11) ∧
      jumpDistance (2, 7) (4, 11) = 6 ∧
    (5, 2) ∈ Finset.gridBox 8 12 ∧ (7, 3) ∈ Finset.gridBox 8 12 ∧
      IsJump (5, 2) (7, 3) ∧ (5, 2) + (2, 1) = (7, 3) ∧
      jumpDistance (5, 2) (7, 3) = 3 := by
  decide

/-- If there is a jump from `α ∈ D_a` to `β ∈ D_b` and `γ ∈ D_g` lies strictly between `D_a`
and `D_b`, then either `α` jumps to `γ` or `γ` jumps to `β`. -/
theorem lem_inside_S {m n a b g : ℕ} {α β γ : ℕ × ℕ}
    (hα : α ∈ Finset.gridDiag m n a) (hβ : β ∈ Finset.gridDiag m n b)
    (hγ : γ ∈ Finset.gridDiag m n g) (hjump : IsJump α β)
    (hg : (a < g ∧ g < b) ∨ (b < g ∧ g < a)) :
    IsJump α γ ∨ IsJump γ β := by
  obtain ⟨_, hα_eq⟩ := Finset.mem_gridDiag_iff.mp hα
  obtain ⟨_, hβ_eq⟩ := Finset.mem_gridDiag_iff.mp hβ
  obtain ⟨_, hγ_eq⟩ := Finset.mem_gridDiag_iff.mp hγ
  rw [isJump_iff] at hjump ⊢
  obtain ⟨h1, h2⟩ := hjump
  by_cases hγ1 : γ.1 < β.1
  · by_cases hγ2 : γ.2 < β.2
    · exact Or.inr ⟨hγ1, hγ2⟩
    · rcases hg with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> exact Or.inl ⟨by omega, by omega⟩
  · rcases hg with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> exact Or.inl ⟨by omega, by omega⟩

/-- If there is a jump from `α ∈ D_a` to `β ∈ D_b`, `ℓ = min (β.1 - α.1) (β.2 - α.2)`, and
`γ ∈ D_g` lies in the outer strips of `S` around `D_a` and `D_b`, then either `α` jumps to
`γ` or `γ` jumps to `β`. -/
theorem lem_outside_S {m n a b g : ℕ} {α β γ : ℕ × ℕ}
    (hα : α ∈ Finset.gridDiag m n a) (hβ : β ∈ Finset.gridDiag m n b)
    (hγ : γ ∈ Finset.gridDiag m n g) (hjump : IsJump α β) :
    let ℓ := min (β.1 - α.1) (β.2 - α.2)
    ((a < b → (a - ℓ < g ∧ g < a) ∨ (b < g ∧ g < b + ℓ) →
      IsJump α γ ∨ IsJump γ β) ∧
     (b < a → (b - ℓ < g ∧ g < b) ∨ (a < g ∧ g < a + ℓ) →
      IsJump α γ ∨ IsJump γ β)) := by
  have hg_pos : 1 ≤ g := by
    by_contra hg0
    have h0 : g = 0 := by omega
    subst h0
    rw [Finset.gridDiag_eq_empty_of_zero] at hγ
    exact Finset.notMem_empty γ hγ
  obtain ⟨_, hα_eq⟩ := Finset.mem_gridDiag_iff.mp hα
  obtain ⟨_, hβ_eq⟩ := Finset.mem_gridDiag_iff.mp hβ
  obtain ⟨_, hγ_eq⟩ := Finset.mem_gridDiag_iff.mp hγ
  rw [isJump_iff] at hjump ⊢
  obtain ⟨h1, h2⟩ := hjump
  dsimp only
  rcases le_total (β.1 - α.1) (β.2 - α.2) with hmin | hmin
  · rw [min_eq_left hmin]
    refine ⟨fun hab hstrip ↦ ?_, fun hba hstrip ↦ ?_⟩
    · by_cases hγ1 : γ.1 < β.1
      · by_cases hγ2 : γ.2 < β.2
        · exact Or.inr ⟨hγ1, hγ2⟩
        · rcases hstrip with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> exact Or.inl ⟨by omega, by omega⟩
      · rcases hstrip with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> exact Or.inl ⟨by omega, by omega⟩
    · by_cases hγ1 : γ.1 < β.1
      · by_cases hγ2 : γ.2 < β.2
        · exact Or.inr ⟨hγ1, hγ2⟩
        · rcases hstrip with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> exact Or.inl ⟨by omega, by omega⟩
      · rcases hstrip with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> exact Or.inl ⟨by omega, by omega⟩
  · rw [min_eq_right hmin]
    refine ⟨fun hab hstrip ↦ ?_, fun hba hstrip ↦ ?_⟩
    · by_cases hγ1 : γ.1 < β.1
      · by_cases hγ2 : γ.2 < β.2
        · exact Or.inr ⟨hγ1, hγ2⟩
        · rcases hstrip with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> exact Or.inl ⟨by omega, by omega⟩
      · rcases hstrip with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> exact Or.inl ⟨by omega, by omega⟩
    · by_cases hγ1 : γ.1 < β.1
      · by_cases hγ2 : γ.2 < β.2
        · exact Or.inr ⟨hγ1, hγ2⟩
        · rcases hstrip with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> exact Or.inl ⟨by omega, by omega⟩
      · rcases hstrip with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> exact Or.inl ⟨by omega, by omega⟩

/-- Every element `γ ∈ D_g` with `g ∈ jumpS m n a b α β` either receives a jump from `α` or
makes a jump to `β`. -/
theorem isJump_of_mem_jumpS {m n a b g : ℕ} {α β γ : ℕ × ℕ}
    (hα : α ∈ Finset.gridDiag m n a) (hβ : β ∈ Finset.gridDiag m n b)
    (hγ : γ ∈ Finset.gridDiag m n g) (hjump : IsJump α β)
    (hg : g ∈ jumpS m n a b α β) :
    IsJump α γ ∨ IsJump γ β := by
  obtain ⟨_, hα_eq⟩ := Finset.mem_gridDiag_iff.mp hα
  obtain ⟨_, hβ_eq⟩ := Finset.mem_gridDiag_iff.mp hβ
  obtain ⟨_, hγ_eq⟩ := Finset.mem_gridDiag_iff.mp hγ
  rw [mem_jumpS_iff] at hg
  rw [isJump_iff] at hjump ⊢
  obtain ⟨h1, h2⟩ := hjump
  obtain ⟨_, hg1, hg2, _, _, _⟩ := hg
  by_cases hγ1 : γ.1 < β.1
  · by_cases hγ2 : γ.2 < β.2
    · exact Or.inr ⟨hγ1, hγ2⟩
    · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩

/-- **Landing Lemma for sums**: if `α ∈ D_a`, `β ∈ D_b`, and `α + β ∈ [m] × [n]`, then
`α + β ∈ D_{a + b - m}`. -/
theorem lem_diag_sum {m n a b : ℕ} {α β : ℕ × ℕ}
    (hα : α ∈ Finset.gridDiag m n a) (hβ : β ∈ Finset.gridDiag m n b)
    (hsum : α + β ∈ Finset.gridBox m n) :
    α + β ∈ Finset.gridDiag m n (a + b - m) :=
  (Finset.gridDiag_add_mem hα hβ hsum).2

/-- **Landing Lemma for differences**: if `α ∈ D_a`, `β ∈ D_b`, and `α - β ∈ [m] × [n]`,
then `α - β ∈ D_{a + m - b}`. -/
theorem lem_diag_sub {m n a b : ℕ} {α β : ℕ × ℕ}
    (hα : α ∈ Finset.gridDiag m n a) (hβ : β ∈ Finset.gridDiag m n b)
    (hsub : α - β ∈ Finset.gridBox m n) :
    α - β ∈ Finset.gridDiag m n (a + m - b) := by
  rcases Finset.mem_gridBox_iff.mp hsub with ⟨hsub1, _, hsub2, _⟩
  have h1 : β.1 < α.1 := by
    change 1 ≤ α.1 - β.1 at hsub1
    omega
  have h2 : β.2 < α.2 := by
    change 1 ≤ α.2 - β.2 at hsub2
    omega
  exact (Finset.gridDiag_sub_mem hα hβ h1 h2).2.2

end JumpGeometry


section BlocksAndCorners

private theorem diagColorSet_main_subset_Icc (c : ℕ × ℕ → ℕ) (m n : ℕ) :
    diagColorSet c m n m ⊆ (Finset.Icc 1 m).image (fun i ↦ c (i, i)) := by
  intro x hx
  rw [mem_diagColorSet_iff] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  rw [Finset.mem_gridDiag_iff, Finset.mem_gridBox_iff] at hp
  have hp_eq : p = (p.1, p.1) := Prod.ext rfl (by omega)
  rw [hp_eq]
  exact Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hp.1.1, hp.1.2.1⟩)

private theorem one_lt_card_firstColorPos_of_two_le {c : ℕ × ℕ → ℕ} {m n : ℕ}
    (h2 : 2 ≤ (diagColorSet c m n m).card) :
    1 < (Nat.firstColorPos (fun i ↦ c (i, i)) m).card := by
  have hle := Finset.card_le_card (diagColorSet_main_subset_Icc c m n)
  rw [← Nat.card_firstColorPos_eq] at hle
  omega

private theorem secondMainIndex_spec {c : ℕ × ℕ → ℕ} {m n : ℕ}
    (h2 : 2 ≤ (diagColorSet c m n m).card) :
    mainFirstIndex c m 2 ∈ Finset.Icc 1 m ∧
      c (mainFirstIndex c m 2, mainFirstIndex c m 2) ≠ c (1, 1) ∧
      ∀ i ∈ Finset.Icc 1 m, i < mainFirstIndex c m 2 → c (i, i) = c (1, 1) := by
  have hlt := one_lt_card_firstColorPos_of_two_le h2
  have hpos : 0 < (Nat.firstColorPos (fun i ↦ c (i, i)) m).card := by omega
  have hm1 : 1 ≤ m := by
    have hle : (Nat.firstColorPos (fun i ↦ c (i, i)) m).card ≤ (Finset.Icc 1 m).card :=
      Finset.card_le_card (Nat.firstColorPos_subset _ _)
    rw [Nat.card_Icc] at hle
    omega
  have hs2_pos := Nat.mem_firstColorPos_iff.mp
    (Nat.firstColorIndex_mem_firstColorPos (fun i ↦ c (i, i)) hlt)
  have hs1_eq : Nat.firstColorIndex (fun i ↦ c (i, i)) m 0 = 1 :=
    Nat.firstColorIndex_zero_eq_one (fun i ↦ c (i, i)) hm1
  have hne := Nat.c_firstColorIndex_ne (fun i ↦ c (i, i)) hpos hlt (by decide : 0 ≠ 1)
  rw [hs1_eq] at hne
  refine ⟨hs2_pos.1, hne.symm, fun i hi his ↦ ?_⟩
  have hmem := c_diag_mem_of_lt_mainFirstIndex hi his
  have hIcc1 : Finset.Icc 1 (2 - 1) = {1} := by decide
  rw [hIcc1, Finset.image_singleton, Finset.mem_singleton, mainFirstIndex_one_eq c hm1] at hmem
  exact hmem

private theorem eq_mainFirstIndex_two_of_spec {c : ℕ × ℕ → ℕ} {m n s : ℕ}
    (h2 : 2 ≤ (diagColorSet c m n m).card) (hs_icc : s ∈ Finset.Icc 1 m)
    (hs_ne : c (s, s) ≠ c (1, 1))
    (hs_min : ∀ i ∈ Finset.Icc 1 m, i < s → c (i, i) = c (1, 1)) :
    s = mainFirstIndex c m 2 := by
  obtain ⟨hs2_icc, hs2_ne, hs2_min⟩ := secondMainIndex_spec h2
  rcases lt_trichotomy s (mainFirstIndex c m 2) with hlt | rfl | hgt
  · exact False.elim (hs_ne (hs2_min s hs_icc hlt))
  · rfl
  · exact False.elim (hs2_ne (hs_min (mainFirstIndex c m 2) hs2_icc hgt))

private theorem exists_secondMainCandidate_iff {c : ℕ × ℕ → ℕ} {m n : ℕ}
    (h2 : 2 ≤ (diagColorSet c m n m).card) (P : ℕ → Prop) :
    P (mainFirstIndex c m 2) ↔ ∃ s ∈ Finset.Icc 1 m,
      c (s, s) ≠ c (1, 1) ∧ (∀ i ∈ Finset.Icc 1 m, i < s → c (i, i) = c (1, 1)) ∧ P s := by
  obtain ⟨hs2_icc, hs2_ne, hs2_min⟩ := secondMainIndex_spec h2
  constructor
  · intro hP
    exact ⟨mainFirstIndex c m 2, hs2_icc, hs2_ne, hs2_min, hP⟩
  · rintro ⟨s, hs_icc, hs_ne, hs_min, hP⟩
    rw [← eq_mainFirstIndex_two_of_spec h2 hs_icc hs_ne hs_min]
    exact hP

/-- Block `W₁`: points `p ∈ [m] × [n]` such that `2 ≤ |c(D_m)|` and `p + (s_2, s_2) ∈ [m] × [n]`.
-/
def inBlockW1 (c : ℕ × ℕ → ℕ) (m n : ℕ) (p : ℕ × ℕ) : Prop :=
  2 ≤ (diagColorSet c m n m).card ∧ p ∈ Finset.gridBox m n ∧
    p.1 + mainFirstIndex c m 2 ≤ m ∧ p.2 + mainFirstIndex c m 2 ≤ n

/-- Definitional equality for `inBlockW1`. -/
theorem inBlockW1_def (c : ℕ × ℕ → ℕ) (m n : ℕ) (p : ℕ × ℕ) :
    inBlockW1 c m n p =
      (2 ≤ (diagColorSet c m n m).card ∧ p ∈ Finset.gridBox m n ∧
        p.1 + mainFirstIndex c m 2 ≤ m ∧ p.2 + mainFirstIndex c m 2 ≤ n) :=
  rfl

/-- Characterization of `inBlockW1`. -/
@[simp, grind =]
theorem inBlockW1_iff {c : ℕ × ℕ → ℕ} {m n : ℕ} {p : ℕ × ℕ} :
    inBlockW1 c m n p ↔
      2 ≤ (diagColorSet c m n m).card ∧ p ∈ Finset.gridBox m n ∧
        p.1 + mainFirstIndex c m 2 ≤ m ∧ p.2 + mainFirstIndex c m 2 ≤ n :=
  Iff.rfl

/-- Bounded characterization of `inBlockW1` for decidability. -/
theorem inBlockW1_iff_computable (c : ℕ × ℕ → ℕ) (m n : ℕ) (p : ℕ × ℕ) :
    inBlockW1 c m n p ↔
      2 ≤ (diagColorSet c m n m).card ∧ p ∈ Finset.gridBox m n ∧
        ∃ s ∈ Finset.Icc 1 m, c (s, s) ≠ c (1, 1) ∧
          (∀ i ∈ Finset.Icc 1 m, i < s → c (i, i) = c (1, 1)) ∧
          p.1 + s ≤ m ∧ p.2 + s ≤ n := by
  rw [inBlockW1_iff]
  constructor
  · rintro ⟨h2, hp, h1, h2'⟩
    exact ⟨h2, hp, (exists_secondMainCandidate_iff h2
      (fun s ↦ p.1 + s ≤ m ∧ p.2 + s ≤ n)).mp ⟨h1, h2'⟩⟩
  · rintro ⟨h2, hp, rest⟩
    exact ⟨h2, hp, (exists_secondMainCandidate_iff h2
      (fun s ↦ p.1 + s ≤ m ∧ p.2 + s ≤ n)).mpr rest⟩

/-- Decidability instance for `inBlockW1`. -/
scoped instance instDecidableInBlockW1 (c : ℕ × ℕ → ℕ) (m n : ℕ) (p : ℕ × ℕ) :
    Decidable (inBlockW1 c m n p) :=
  decidable_of_iff _ (inBlockW1_iff_computable c m n p).symm

/-- Block `W₂`: points `p ∈ [m] × [n]` such that `2 ≤ |c(D_m)|` and `p - (s_2, s_2) ∈ [m] × [n]`.
-/
def inBlockW2 (c : ℕ × ℕ → ℕ) (m n : ℕ) (p : ℕ × ℕ) : Prop :=
  2 ≤ (diagColorSet c m n m).card ∧ p ∈ Finset.gridBox m n ∧
    mainFirstIndex c m 2 < p.1 ∧ mainFirstIndex c m 2 < p.2

/-- Definitional equality for `inBlockW2`. -/
theorem inBlockW2_def (c : ℕ × ℕ → ℕ) (m n : ℕ) (p : ℕ × ℕ) :
    inBlockW2 c m n p =
      (2 ≤ (diagColorSet c m n m).card ∧ p ∈ Finset.gridBox m n ∧
        mainFirstIndex c m 2 < p.1 ∧ mainFirstIndex c m 2 < p.2) :=
  rfl

/-- Characterization of `inBlockW2`. -/
@[simp, grind =]
theorem inBlockW2_iff {c : ℕ × ℕ → ℕ} {m n : ℕ} {p : ℕ × ℕ} :
    inBlockW2 c m n p ↔
      2 ≤ (diagColorSet c m n m).card ∧ p ∈ Finset.gridBox m n ∧
        mainFirstIndex c m 2 < p.1 ∧ mainFirstIndex c m 2 < p.2 :=
  Iff.rfl

/-- Bounded characterization of `inBlockW2` for decidability. -/
theorem inBlockW2_iff_computable (c : ℕ × ℕ → ℕ) (m n : ℕ) (p : ℕ × ℕ) :
    inBlockW2 c m n p ↔
      2 ≤ (diagColorSet c m n m).card ∧ p ∈ Finset.gridBox m n ∧
        ∃ s ∈ Finset.Icc 1 m, c (s, s) ≠ c (1, 1) ∧
          (∀ i ∈ Finset.Icc 1 m, i < s → c (i, i) = c (1, 1)) ∧
          s < p.1 ∧ s < p.2 := by
  rw [inBlockW2_iff]
  constructor
  · rintro ⟨h2, hp, h1, h2'⟩
    exact ⟨h2, hp, (exists_secondMainCandidate_iff h2
      (fun s ↦ s < p.1 ∧ s < p.2)).mp ⟨h1, h2'⟩⟩
  · rintro ⟨h2, hp, rest⟩
    exact ⟨h2, hp, (exists_secondMainCandidate_iff h2
      (fun s ↦ s < p.1 ∧ s < p.2)).mpr rest⟩

/-- Decidability instance for `inBlockW2`. -/
scoped instance instDecidableInBlockW2 (c : ℕ × ℕ → ℕ) (m n : ℕ) (p : ℕ × ℕ) :
    Decidable (inBlockW2 c m n p) :=
  decidable_of_iff _ (inBlockW2_iff_computable c m n p).symm

/-- Block `W = W₁ ∪ W₂`: points `p ∈ [m] × [n]` whose sum or difference with `(s_2, s_2)` lies in
`[m] × [n]`. -/
def inBlockW (c : ℕ × ℕ → ℕ) (m n : ℕ) (p : ℕ × ℕ) : Prop :=
  inBlockW1 c m n p ∨ inBlockW2 c m n p

/-- Definitional equality for `inBlockW`. -/
theorem inBlockW_def (c : ℕ × ℕ → ℕ) (m n : ℕ) (p : ℕ × ℕ) :
    inBlockW c m n p = (inBlockW1 c m n p ∨ inBlockW2 c m n p) :=
  rfl

/-- Characterization of `inBlockW`. -/
@[simp, grind =]
theorem inBlockW_iff {c : ℕ × ℕ → ℕ} {m n : ℕ} {p : ℕ × ℕ} :
    inBlockW c m n p ↔ inBlockW1 c m n p ∨ inBlockW2 c m n p :=
  Iff.rfl

/-- Decidability instance for `inBlockW`. -/
scoped instance instDecidableInBlockW (c : ℕ × ℕ → ℕ) (m n : ℕ) (p : ℕ × ℕ) :
    Decidable (inBlockW c m n p) :=
  inferInstanceAs (Decidable (inBlockW1 c m n p ∨ inBlockW2 c m n p))

/-- Bottom-left corner block `Y₁`: points `p ∈ [m] × [n]` (`2 ≤ |c(D_m)|`) with
`m < p.1 + s_2` and `p.2 ≤ s_2`. -/
def inBlockY1 (c : ℕ × ℕ → ℕ) (m n : ℕ) (p : ℕ × ℕ) : Prop :=
  2 ≤ (diagColorSet c m n m).card ∧ p ∈ Finset.gridBox m n ∧
    m < p.1 + mainFirstIndex c m 2 ∧ p.2 ≤ mainFirstIndex c m 2

/-- Definitional equality for `inBlockY1`. -/
theorem inBlockY1_def (c : ℕ × ℕ → ℕ) (m n : ℕ) (p : ℕ × ℕ) :
    inBlockY1 c m n p =
      (2 ≤ (diagColorSet c m n m).card ∧ p ∈ Finset.gridBox m n ∧
        m < p.1 + mainFirstIndex c m 2 ∧ p.2 ≤ mainFirstIndex c m 2) :=
  rfl

/-- Characterization of `inBlockY1`. -/
@[simp, grind =]
theorem inBlockY1_iff {c : ℕ × ℕ → ℕ} {m n : ℕ} {p : ℕ × ℕ} :
    inBlockY1 c m n p ↔
      2 ≤ (diagColorSet c m n m).card ∧ p ∈ Finset.gridBox m n ∧
        m < p.1 + mainFirstIndex c m 2 ∧ p.2 ≤ mainFirstIndex c m 2 :=
  Iff.rfl

/-- Top-right corner block `Y₂`: points `p ∈ [m] × [n]` (`2 ≤ |c(D_m)|`) with
`p.1 ≤ s_2` and `n < p.2 + s_2`. -/
def inBlockY2 (c : ℕ × ℕ → ℕ) (m n : ℕ) (p : ℕ × ℕ) : Prop :=
  2 ≤ (diagColorSet c m n m).card ∧ p ∈ Finset.gridBox m n ∧
    p.1 ≤ mainFirstIndex c m 2 ∧ n < p.2 + mainFirstIndex c m 2

/-- Definitional equality for `inBlockY2`. -/
theorem inBlockY2_def (c : ℕ × ℕ → ℕ) (m n : ℕ) (p : ℕ × ℕ) :
    inBlockY2 c m n p =
      (2 ≤ (diagColorSet c m n m).card ∧ p ∈ Finset.gridBox m n ∧
        p.1 ≤ mainFirstIndex c m 2 ∧ n < p.2 + mainFirstIndex c m 2) :=
  rfl

/-- Characterization of `inBlockY2`. -/
@[simp, grind =]
theorem inBlockY2_iff {c : ℕ × ℕ → ℕ} {m n : ℕ} {p : ℕ × ℕ} :
    inBlockY2 c m n p ↔
      2 ≤ (diagColorSet c m n m).card ∧ p ∈ Finset.gridBox m n ∧
        p.1 ≤ mainFirstIndex c m 2 ∧ n < p.2 + mainFirstIndex c m 2 :=
  Iff.rfl

/-- Corner block `Y = Y₁ ∪ Y₂`. -/
def inBlockY (c : ℕ × ℕ → ℕ) (m n : ℕ) (p : ℕ × ℕ) : Prop :=
  inBlockY1 c m n p ∨ inBlockY2 c m n p

/-- Definitional equality for `inBlockY`. -/
theorem inBlockY_def (c : ℕ × ℕ → ℕ) (m n : ℕ) (p : ℕ × ℕ) :
    inBlockY c m n p = (inBlockY1 c m n p ∨ inBlockY2 c m n p) :=
  rfl

/-- Characterization of `inBlockY`. -/
@[simp, grind =]
theorem inBlockY_iff {c : ℕ × ℕ → ℕ} {m n : ℕ} {p : ℕ × ℕ} :
    inBlockY c m n p ↔ inBlockY1 c m n p ∨ inBlockY2 c m n p :=
  Iff.rfl

/-- Disjointness of `W` and `Y`: no point of `[m] × [n]` lies in both `W` and `Y`. -/
theorem not_inBlockY_of_inBlockW {c : ℕ × ℕ → ℕ} {m n : ℕ} {p : ℕ × ℕ}
    (hW : inBlockW c m n p) : ¬ inBlockY c m n p := by
  simp only [inBlockW_iff, inBlockW1_iff, inBlockW2_iff,
    inBlockY_iff, inBlockY1_iff, inBlockY2_iff] at hW ⊢
  omega

/-- Partition of `[m] × [n]` by `W` and `Y` whenever `2 * s_2 ≤ m ≤ n` and `2 ≤ |c(D_m)|`. -/
theorem inBlockW_or_inBlockY_of_two_mul_le {c : ℕ × ℕ → ℕ} {m n : ℕ} {p : ℕ × ℕ}
    (hmn : m ≤ n) (h2 : 2 ≤ (diagColorSet c m n m).card)
    (hs2 : 2 * mainFirstIndex c m 2 ≤ m) (hp : p ∈ Finset.gridBox m n) :
    inBlockW c m n p ∨ inBlockY c m n p := by
  rcases Finset.mem_gridBox_iff.mp hp with ⟨hp1, hpm, hp2, hpn⟩
  simp only [inBlockW_iff, inBlockW1_iff, inBlockW2_iff,
    inBlockY_iff, inBlockY1_iff, inBlockY2_iff]
  by_cases h1 : p.1 + mainFirstIndex c m 2 ≤ m
  · by_cases h2' : p.2 + mainFirstIndex c m 2 ≤ n
    · exact Or.inl (Or.inl ⟨h2, hp, h1, h2'⟩)
    · by_cases hp1_le : p.1 ≤ mainFirstIndex c m 2
      · exact Or.inr (Or.inr ⟨h2, hp, hp1_le, by omega⟩)
      · exact Or.inl (Or.inr ⟨h2, hp, by omega, by omega⟩)
  · by_cases h2' : p.2 ≤ mainFirstIndex c m 2
    · exact Or.inr (Or.inl ⟨h2, hp, by omega, h2'⟩)
    · exact Or.inl (Or.inr ⟨h2, hp, by omega, by omega⟩)

/-- Partition of `[m] × [n]` by `W` and `Y` for any rainbow-free coloring with `m ≤ n` and
`3 ≤ |c(D_m)|`: every `p ∈ [m] × [n]` belongs to `W` or `Y`. -/
theorem inBlockW_or_inBlockY {c : ℕ × ℕ → ℕ} {m n : ℕ} {p : ℕ × ℕ}
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c) (hmn : m ≤ n)
    (h3 : 3 ≤ (diagColorSet c m n m).card) (hp : p ∈ Finset.gridBox m n) :
    inBlockW c m n p ∨ inBlockY c m n p := by
  have hs3_le : mainFirstIndex c m 3 ≤ m :=
    (Finset.mem_Icc.mp (mainFirstIndex_mem_Icc c hmn (by decide : 1 ≤ 3) h3)).2
  have hdouble := two_mul_mainFirstIndex_le_succ hfree hmn (by decide : 1 ≤ 2) h3
  exact inBlockW_or_inBlockY_of_two_mul_le hmn (by omega) (hdouble.trans hs3_le) hp

/-- A pair `(α, β)` is a consecutive contributing pair of elements if `α ∈ D_a` and
`β ∈ D_{a+1}` for consecutive contributing off-diagonals `D_a, D_{a+1}`, and
`c α, c β ∉ c(D_m)`. -/
def IsConsecContribPair (c : ℕ × ℕ → ℕ) (m n : ℕ) (α β : ℕ × ℕ) : Prop :=
  ∃ a : ℕ, α ∈ Finset.gridDiag m n a ∧ β ∈ Finset.gridDiag m n (a + 1) ∧
    IsContributingDiag c m n a ∧ IsContributingDiag c m n (a + 1) ∧
    c α ∉ diagColorSet c m n m ∧ c β ∉ diagColorSet c m n m

/-- Definitional equality for `IsConsecContribPair`. -/
theorem isConsecContribPair_def (c : ℕ × ℕ → ℕ) (m n : ℕ) (α β : ℕ × ℕ) :
    IsConsecContribPair c m n α β =
      (∃ a : ℕ, α ∈ Finset.gridDiag m n a ∧ β ∈ Finset.gridDiag m n (a + 1) ∧
        IsContributingDiag c m n a ∧ IsContributingDiag c m n (a + 1) ∧
        c α ∉ diagColorSet c m n m ∧ c β ∉ diagColorSet c m n m) :=
  rfl

/-- Characterization of `IsConsecContribPair`. -/
theorem isConsecContribPair_iff {c : ℕ × ℕ → ℕ} {m n : ℕ} {α β : ℕ × ℕ} :
    IsConsecContribPair c m n α β ↔
      ∃ a : ℕ, α ∈ Finset.gridDiag m n a ∧ β ∈ Finset.gridDiag m n (a + 1) ∧
        IsContributingDiag c m n a ∧ IsContributingDiag c m n (a + 1) ∧
        c α ∉ diagColorSet c m n m ∧ c β ∉ diagColorSet c m n m :=
  Iff.rfl

/-- Bounded characterization of `IsConsecContribPair` for decidability. -/
theorem isConsecContribPair_iff_computable (c : ℕ × ℕ → ℕ) (m n : ℕ) (α β : ℕ × ℕ) :
    IsConsecContribPair c m n α β ↔
      let a := m + α.2 - α.1
      α ∈ Finset.gridDiag m n a ∧ β ∈ Finset.gridDiag m n (a + 1) ∧
        IsContributingDiag c m n a ∧ IsContributingDiag c m n (a + 1) ∧
        c α ∉ diagColorSet c m n m ∧ c β ∉ diagColorSet c m n m := by
  constructor
  · rintro ⟨a, hα, hβ, ha, ha1, hcα, hcβ⟩
    have hα_diag := Finset.mem_gridDiag_iff.mp hα
    have hα_box := Finset.mem_gridBox_iff.mp hα_diag.1
    have ha_eq : m + α.2 - α.1 = a := by omega
    rw [ha_eq]
    exact ⟨hα, hβ, ha, ha1, hcα, hcβ⟩
  · intro h
    exact ⟨m + α.2 - α.1, h⟩

/-- Decidability instance for `IsConsecContribPair`. -/
scoped instance instDecidableIsConsecContribPair (c : ℕ × ℕ → ℕ) (m n : ℕ) (α β : ℕ × ℕ) :
    Decidable (IsConsecContribPair c m n α β) :=
  decidable_of_iff _ (isConsecContribPair_iff_computable c m n α β).symm

/-- In a rainbow-free coloring of `[m] × [n]` (`m ≤ n`), the two points of a consecutive
contributing pair have distinct colors. -/
theorem IsConsecContribPair.color_ne {c : ℕ × ℕ → ℕ} {m n : ℕ} {α β : ℕ × ℕ}
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c) (hmn : m ≤ n)
    (h : IsConsecContribPair c m n α β) : c α ≠ c β := by
  obtain ⟨a, hα, hβ, ⟨x, hx⟩, ⟨y, hy⟩, hcα, hcβ⟩ := h
  have hα_sdiff : c α ∈ diagColorSet c m n a \ diagColorSet c m n m :=
    Finset.mem_sdiff.mpr ⟨mem_diagColorSet_iff.mpr ⟨α, hα, rfl⟩, hcα⟩
  have hβ_sdiff : c β ∈ diagColorSet c m n (a + 1) \ diagColorSet c m n m :=
    Finset.mem_sdiff.mpr ⟨mem_diagColorSet_iff.mpr ⟨β, hβ, rfl⟩, hcβ⟩
  have hx_eq : c α = x :=
    Finset.card_le_one.mp (lem_one_distinct_color hfree hmn) (c α) hα_sdiff x hx.2.2.1
  have hy_eq : c β = y :=
    Finset.card_le_one.mp (lem_one_distinct_color hfree hmn) (c β) hβ_sdiff y hy.2.2.1
  intro heq
  have hx' : IsContributesColor c m n a x := hx_eq ▸ hx
  have hy' : IsContributesColor c m n (a + 1) x := by
    rw [← hx_eq, heq, hy_eq]
    exact hy
  have hdiag := hx'.diag_eq_of_color hy'
  omega

/-- A consecutive contributing pair `(h₁, h₂)` is a horizontal pair if `h₂ = (h₁.1, h₁.2 + 1)`.
-/
def IsHorizPair (c : ℕ × ℕ → ℕ) (m n : ℕ) (h₁ h₂ : ℕ × ℕ) : Prop :=
  IsConsecContribPair c m n h₁ h₂ ∧ h₂ = (h₁.1, h₁.2 + 1)

/-- Definitional equality for `IsHorizPair`. -/
theorem isHorizPair_def (c : ℕ × ℕ → ℕ) (m n : ℕ) (h₁ h₂ : ℕ × ℕ) :
    IsHorizPair c m n h₁ h₂ = (IsConsecContribPair c m n h₁ h₂ ∧ h₂ = (h₁.1, h₁.2 + 1)) :=
  rfl

/-- Characterization of `IsHorizPair`. -/
theorem isHorizPair_iff {c : ℕ × ℕ → ℕ} {m n : ℕ} {h₁ h₂ : ℕ × ℕ} :
    IsHorizPair c m n h₁ h₂ ↔ IsConsecContribPair c m n h₁ h₂ ∧ h₂ = (h₁.1, h₁.2 + 1) :=
  Iff.rfl

/-- Decidability instance for `IsHorizPair`. -/
scoped instance instDecidableIsHorizPair (c : ℕ × ℕ → ℕ) (m n : ℕ) (h₁ h₂ : ℕ × ℕ) :
    Decidable (IsHorizPair c m n h₁ h₂) :=
  inferInstanceAs (Decidable (IsConsecContribPair c m n h₁ h₂ ∧ h₂ = (h₁.1, h₁.2 + 1)))

/-- A consecutive contributing pair `(v₁, v₂)` is a vertical pair if `v₁.1 = v₂.1 + 1` and
`v₂.2 = v₁.2` (so `v₂ = (v₁.1 - 1, v₁.2)` in `[m] × [n]`). -/
def IsVertPair (c : ℕ × ℕ → ℕ) (m n : ℕ) (v₁ v₂ : ℕ × ℕ) : Prop :=
  IsConsecContribPair c m n v₁ v₂ ∧ v₁.1 = v₂.1 + 1 ∧ v₂.2 = v₁.2

/-- Definitional equality for `IsVertPair`. -/
theorem isVertPair_def (c : ℕ × ℕ → ℕ) (m n : ℕ) (v₁ v₂ : ℕ × ℕ) :
    IsVertPair c m n v₁ v₂ =
      (IsConsecContribPair c m n v₁ v₂ ∧ v₁.1 = v₂.1 + 1 ∧ v₂.2 = v₁.2) :=
  rfl

/-- Characterization of `IsVertPair`. -/
theorem isVertPair_iff {c : ℕ × ℕ → ℕ} {m n : ℕ} {v₁ v₂ : ℕ × ℕ} :
    IsVertPair c m n v₁ v₂ ↔
      IsConsecContribPair c m n v₁ v₂ ∧ v₁.1 = v₂.1 + 1 ∧ v₂.2 = v₁.2 :=
  Iff.rfl

/-- Decidability instance for `IsVertPair`. -/
scoped instance instDecidableIsVertPair (c : ℕ × ℕ → ℕ) (m n : ℕ) (v₁ v₂ : ℕ × ℕ) :
    Decidable (IsVertPair c m n v₁ v₂) :=
  inferInstanceAs (Decidable (IsConsecContribPair c m n v₁ v₂ ∧ v₁.1 = v₂.1 + 1 ∧ v₂.2 = v₁.2))

/-- A vertical pair `P_v = {v₁, v₂}` and horizontal pair `P_h = {h₁, h₂}` form a contributing
disjoint corner if `P_v ∩ P_h = ∅`, `P_v ∩ W ≠ ∅`, and `P_h ∩ W ≠ ∅`. -/
def IsContribDisjointCorner (c : ℕ × ℕ → ℕ) (m n : ℕ) (v₁ v₂ h₁ h₂ : ℕ × ℕ) : Prop :=
  IsVertPair c m n v₁ v₂ ∧ IsHorizPair c m n h₁ h₂ ∧
    Disjoint ({v₁, v₂} : Finset (ℕ × ℕ)) {h₁, h₂} ∧
    (inBlockW c m n v₁ ∨ inBlockW c m n v₂) ∧
    (inBlockW c m n h₁ ∨ inBlockW c m n h₂)

/-- Definitional equality for `IsContribDisjointCorner`. -/
theorem isContribDisjointCorner_def (c : ℕ × ℕ → ℕ) (m n : ℕ) (v₁ v₂ h₁ h₂ : ℕ × ℕ) :
    IsContribDisjointCorner c m n v₁ v₂ h₁ h₂ =
      (IsVertPair c m n v₁ v₂ ∧ IsHorizPair c m n h₁ h₂ ∧
        Disjoint ({v₁, v₂} : Finset (ℕ × ℕ)) {h₁, h₂} ∧
        (inBlockW c m n v₁ ∨ inBlockW c m n v₂) ∧
        (inBlockW c m n h₁ ∨ inBlockW c m n h₂)) :=
  rfl

/-- Characterization of `IsContribDisjointCorner`. -/
theorem isContribDisjointCorner_iff {c : ℕ × ℕ → ℕ} {m n : ℕ} {v₁ v₂ h₁ h₂ : ℕ × ℕ} :
    IsContribDisjointCorner c m n v₁ v₂ h₁ h₂ ↔
      IsVertPair c m n v₁ v₂ ∧ IsHorizPair c m n h₁ h₂ ∧
        Disjoint ({v₁, v₂} : Finset (ℕ × ℕ)) {h₁, h₂} ∧
        (inBlockW c m n v₁ ∨ inBlockW c m n v₂) ∧
        (inBlockW c m n h₁ ∨ inBlockW c m n h₂) :=
  Iff.rfl

/-- Decidability instance for `IsContribDisjointCorner`. -/
scoped instance instDecidableIsContribDisjointCorner (c : ℕ × ℕ → ℕ) (m n : ℕ)
    (v₁ v₂ h₁ h₂ : ℕ × ℕ) : Decidable (IsContribDisjointCorner c m n v₁ v₂ h₁ h₂) :=
  inferInstanceAs (Decidable (IsVertPair c m n v₁ v₂ ∧ IsHorizPair c m n h₁ h₂ ∧
    Disjoint ({v₁, v₂} : Finset (ℕ × ℕ)) {h₁, h₂} ∧
    (inBlockW c m n v₁ ∨ inBlockW c m n v₂) ∧
    (inBlockW c m n h₁ ∨ inBlockW c m n h₂)))

private theorem not_rainbow_triple_of_free {m n : ℕ} {c : ℕ × ℕ → ℕ}
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c)
    {x y z : ℕ × ℕ} (hx : x ∈ Finset.gridBox m n) (hy : y ∈ Finset.gridBox m n)
    (hz : z ∈ Finset.gridBox m n) (hsum : x + y = z) :
    c x = c y ∨ c x = c z ∨ c y = c z := by
  rw [Finset.isRainbowAddFree_iff] at hfree
  by_contra! hne
  exact hfree x hx y hy z hz ⟨hsum, hne.1, hne.2.1, hne.2.2⟩

/-- **Repaired Contributing Disjoint Corner Lemma**: in any rainbow-free coloring `c` of
`[m] × [n]` (`m ≤ n`), there is no contributing disjoint corner `(v₁, v₂, h₁, h₂)` whose
vertical and horizontal color pairs `{c v₁, c v₂}` and `{c h₁, c h₂}` are disjoint. -/
theorem lem_hor_vert_pairs {c : ℕ × ℕ → ℕ} {m n : ℕ} (hmn : m ≤ n)
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c)
    {v₁ v₂ h₁ h₂ : ℕ × ℕ} (hcorner : IsContribDisjointCorner c m n v₁ v₂ h₁ h₂)
    (hdisj : Disjoint (({v₁, v₂} : Finset (ℕ × ℕ)).image c)
      (({h₁, h₂} : Finset (ℕ × ℕ)).image c)) :
    False := by
  have hv_ne : c v₁ ≠ c v₂ := hcorner.1.1.color_ne hfree hmn
  have hh_ne : c h₁ ≠ c h₂ := hcorner.2.1.1.color_ne hfree hmn
  obtain ⟨⟨⟨av, hv₁_diag, hv₂_diag, _, _, hcv₁, hcv₂⟩, hv_fst, hv_snd⟩,
    ⟨⟨ah, hh₁_diag, hh₂_diag, _, _, hch₁, hch₂⟩, hh_eq⟩,
    _, hvW, hhW⟩ := hcorner
  have hv₁_box : v₁ ∈ Finset.gridBox m n := (Finset.mem_gridDiag_iff.mp hv₁_diag).1
  have hv₂_box : v₂ ∈ Finset.gridBox m n := (Finset.mem_gridDiag_iff.mp hv₂_diag).1
  have hh₁_box : h₁ ∈ Finset.gridBox m n := (Finset.mem_gridDiag_iff.mp hh₁_diag).1
  have hh₂_box : h₂ ∈ Finset.gridBox m n := (Finset.mem_gridDiag_iff.mp hh₂_diag).1
  rcases v₁ with ⟨v₁₁, v₁₂⟩
  rcases v₂ with ⟨v₂₁, v₂₂⟩
  rcases h₁ with ⟨h₁₁, h₁₂⟩
  rcases h₂ with ⟨h₂₁, h₂₂⟩
  dsimp only at hv_fst hv_snd hh_eq hcv₁ hcv₂ hch₁ hch₂ hv_ne hh_ne hdisj
  have hh₁_eq : h₂₁ = h₁₁ := congrArg Prod.fst hh_eq
  have hh₂_eq : h₂₂ = h₁₂ + 1 := congrArg Prod.snd hh_eq
  rcases Finset.mem_gridBox_iff.mp hv₁_box with ⟨hv₁_1, hv₁_m, hv₁_2, hv₁_n⟩
  rcases Finset.mem_gridBox_iff.mp hv₂_box with ⟨hv₂_1, hv₂_m, hv₂_2, hv₂_n⟩
  rcases Finset.mem_gridBox_iff.mp hh₁_box with ⟨hh₁_1, hh₁_m, hh₁_2, hh₁_n⟩
  rcases Finset.mem_gridBox_iff.mp hh₂_box with ⟨hh₂_1, hh₂_m, hh₂_2, hh₂_n⟩
  dsimp only at hv₁_1 hv₁_m hv₁_2 hv₁_n hv₂_1 hv₂_m hv₂_2 hv₂_n
  dsimp only at hh₁_1 hh₁_m hh₁_2 hh₁_n hh₂_1 hh₂_m hh₂_2 hh₂_n
  have h2 : 2 ≤ (diagColorSet c m n m).card := by
    rcases hvW with h | h <;> rcases h with h | h <;> exact h.1
  let s₂ := mainFirstIndex c m 2
  rcases Finset.mem_Icc.mp (mainFirstIndex_mem_Icc c hmn (by decide : 1 ≤ 2) h2) with
    ⟨hs₂_1, hs₂_m⟩
  have hm1 : 1 ≤ m := by omega
  have hs₁_eq : mainFirstIndex c m 1 = 1 := mainFirstIndex_one_eq c hm1
  have hs₂_ge : 2 ≤ s₂ := by
    have hdouble := two_mul_mainFirstIndex_le_succ hfree hmn le_rfl h2
    rw [hs₁_eq] at hdouble
    omega
  have hc1_mem : c (1, 1) ∈ diagColorSet c m n m :=
    mem_diagColorSet_iff.mpr ⟨(1, 1), (Finset.mem_gridDiag_main_iff hmn).mpr
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm1⟩, rfl⟩, rfl⟩
  have hcs₂_mem : c (s₂, s₂) ∈ diagColorSet c m n m :=
    mem_diagColorSet_iff.mpr ⟨(s₂, s₂), (Finset.mem_gridDiag_main_iff hmn).mpr
      ⟨s₂, Finset.mem_Icc.mpr ⟨hs₂_1, hs₂_m⟩, rfl⟩, rfl⟩
  have hcs₂_prev : c (s₂ - 1, s₂ - 1) = c (1, 1) := by
    have hmem := c_diag_mem_of_lt_mainFirstIndex
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega : s₂ - 1 < s₂)
    have hIcc1 : Finset.Icc 1 (2 - 1) = {1} := by decide
    rw [hIcc1, Finset.image_singleton, Finset.mem_singleton, hs₁_eq] at hmem
    exact hmem
  have hq_box : (s₂ - 1, s₂) ∈ Finset.gridBox m n :=
    Finset.mem_gridBox_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
  have hq_diag_s₂ : (s₂, s₂) ∈ Finset.gridBox m n :=
    Finset.mem_gridBox_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
  have hq_diag_prev : (s₂ - 1, s₂ - 1) ∈ Finset.gridBox m n :=
    Finset.mem_gridBox_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
  have hv_case : c (s₂ - 1, s₂) = c (s₂, s₂) ∨
      c (s₂ - 1, s₂) = c (v₁₁, v₁₂) ∨ c (s₂ - 1, s₂) = c (v₂₁, v₂₂) := by
    have hW12 : inBlockW1 c m n (v₂₁, v₂₂) ∨ inBlockW2 c m n (v₁₁, v₁₂) := by
      rcases hvW with hw | hw
      · rcases hw with hw1 | hw2
        · rw [inBlockW1_iff] at hw1 ⊢
          exact Or.inl ⟨h2, hv₂_box, by omega, by omega⟩
        · exact Or.inr hw2
      · rcases hw with hw1 | hw2
        · exact Or.inl hw1
        · rw [inBlockW2_iff] at hw2 ⊢
          exact Or.inr ⟨h2, hv₁_box, by omega, by omega⟩
    rcases hW12 with ⟨_, _, hle1, hle2⟩ | ⟨_, _, hlt1, hlt2⟩
    · dsimp only at hle1 hle2
      have hr_box : (v₂₁ + s₂, v₂₂ + s₂) ∈ Finset.gridBox m n :=
        Finset.mem_gridBox_iff.mpr ⟨by omega, hle1, by omega, hle2⟩
      have htri1 := not_rainbow_triple_of_free hfree hv₂_box hq_diag_s₂ hr_box rfl
      have hne1 : c (v₂₁, v₂₂) ≠ c (s₂, s₂) := fun h ↦ hcv₂ (h ▸ hcs₂_mem)
      have hsum2 : (v₁₁, v₁₂) + (s₂ - 1, s₂) = (v₂₁ + s₂, v₂₂ + s₂) :=
        Prod.ext (by change v₁₁ + (s₂ - 1) = v₂₁ + s₂; omega)
          (by change v₁₂ + s₂ = v₂₂ + s₂; omega)
      have htri2 := not_rainbow_triple_of_free hfree hv₁_box hq_box hr_box hsum2
      rcases htri1 with h | h | h
      · exact False.elim (hne1 h)
      · rcases htri2 with h2' | h2' | h2'
        · exact Or.inr (Or.inl h2'.symm)
        · exact False.elim (hv_ne (h2'.trans h.symm))
        · exact Or.inr (Or.inr (h2'.trans h.symm))
      · rcases htri2 with h2' | h2' | h2'
        · exact Or.inr (Or.inl h2'.symm)
        · exact False.elim (hcv₁ ((h2'.trans h.symm) ▸ hcs₂_mem))
        · exact Or.inl (h2'.trans h.symm)
    · dsimp only at hlt1 hlt2
      have hr_box : (v₁₁ - s₂, v₁₂ - s₂) ∈ Finset.gridBox m n :=
        Finset.mem_gridBox_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
      have hsum1 : (v₁₁ - s₂, v₁₂ - s₂) + (s₂, s₂) = (v₁₁, v₁₂) :=
        Prod.ext (by change (v₁₁ - s₂) + s₂ = v₁₁; omega)
          (by change (v₁₂ - s₂) + s₂ = v₁₂; omega)
      have htri1 := not_rainbow_triple_of_free hfree hr_box hq_diag_s₂ hv₁_box hsum1
      have hne1 : c (s₂, s₂) ≠ c (v₁₁, v₁₂) := fun h ↦ hcv₁ (h ▸ hcs₂_mem)
      have hsum2 : (v₁₁ - s₂, v₁₂ - s₂) + (s₂ - 1, s₂) = (v₂₁, v₂₂) :=
        Prod.ext (by change (v₁₁ - s₂) + (s₂ - 1) = v₂₁; omega)
          (by change (v₁₂ - s₂) + s₂ = v₂₂; omega)
      have htri2 := not_rainbow_triple_of_free hfree hr_box hq_box hv₂_box hsum2
      rcases htri1 with h | h | h
      · rcases htri2 with h2' | h2' | h2'
        · exact Or.inl (h2'.symm.trans h)
        · exact False.elim (hcv₂ ((h2'.symm.trans h) ▸ hcs₂_mem))
        · exact Or.inr (Or.inr h2')
      · rcases htri2 with h2' | h2' | h2'
        · exact Or.inr (Or.inl (h2'.symm.trans h))
        · exact False.elim (hv_ne (h.symm.trans h2'))
        · exact Or.inr (Or.inr h2')
      · exact False.elim (hne1 h)
  have hh_case : c (s₂ - 1, s₂) = c (1, 1) ∨
      c (s₂ - 1, s₂) = c (h₁₁, h₁₂) ∨ c (s₂ - 1, s₂) = c (h₂₁, h₂₂) := by
    have hW12 : inBlockW1 c m n (h₁₁, h₁₂) ∨ inBlockW2 c m n (h₂₁, h₂₂) := by
      rcases hhW with hw | hw
      · rcases hw with hw1 | hw2
        · exact Or.inl hw1
        · rw [inBlockW2_iff] at hw2 ⊢
          exact Or.inr ⟨h2, hh₂_box, by omega, by omega⟩
      · rcases hw with hw1 | hw2
        · rw [inBlockW1_iff] at hw1 ⊢
          exact Or.inl ⟨h2, hh₁_box, by omega, by omega⟩
        · exact Or.inr hw2
    rcases hW12 with ⟨_, _, hle1, hle2⟩ | ⟨_, _, hlt1, hlt2⟩
    · dsimp only at hle1 hle2
      have hr_box : (h₁₁ + s₂ - 1, h₁₂ + s₂) ∈ Finset.gridBox m n :=
        Finset.mem_gridBox_iff.mpr ⟨by omega, by omega, by omega, hle2⟩
      have hsum1 : (h₂₁, h₂₂) + (s₂ - 1, s₂ - 1) = (h₁₁ + s₂ - 1, h₁₂ + s₂) :=
        Prod.ext (by change h₂₁ + (s₂ - 1) = h₁₁ + s₂ - 1; omega)
          (by change h₂₂ + (s₂ - 1) = h₁₂ + s₂; omega)
      have htri1 := not_rainbow_triple_of_free hfree hh₂_box hq_diag_prev hr_box hsum1
      rw [hcs₂_prev] at htri1
      have hne1 : c (h₂₁, h₂₂) ≠ c (1, 1) := fun h ↦ hch₂ (h ▸ hc1_mem)
      have hsum2 : (h₁₁, h₁₂) + (s₂ - 1, s₂) = (h₁₁ + s₂ - 1, h₁₂ + s₂) :=
        Prod.ext (by change h₁₁ + (s₂ - 1) = h₁₁ + s₂ - 1; omega) rfl
      have htri2 := not_rainbow_triple_of_free hfree hh₁_box hq_box hr_box hsum2
      rcases htri1 with h | h | h
      · exact False.elim (hne1 h)
      · rcases htri2 with h2' | h2' | h2'
        · exact Or.inr (Or.inl h2'.symm)
        · exact False.elim (hh_ne (h2'.trans h.symm))
        · exact Or.inr (Or.inr (h2'.trans h.symm))
      · rcases htri2 with h2' | h2' | h2'
        · exact Or.inr (Or.inl h2'.symm)
        · exact False.elim (hch₁ ((h2'.trans h.symm) ▸ hc1_mem))
        · exact Or.inl (h2'.trans h.symm)
    · dsimp only at hlt1 hlt2
      have hr_box : (h₂₁ - s₂ + 1, h₂₂ - s₂) ∈ Finset.gridBox m n :=
        Finset.mem_gridBox_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
      have hsum1 : (h₂₁ - s₂ + 1, h₂₂ - s₂) + (s₂ - 1, s₂ - 1) = (h₁₁, h₁₂) :=
        Prod.ext (by change (h₂₁ - s₂ + 1) + (s₂ - 1) = h₁₁; omega)
          (by change (h₂₂ - s₂) + (s₂ - 1) = h₁₂; omega)
      have htri1 := not_rainbow_triple_of_free hfree hr_box hq_diag_prev hh₁_box hsum1
      rw [hcs₂_prev] at htri1
      have hne1 : c (1, 1) ≠ c (h₁₁, h₁₂) := fun h ↦ hch₁ (h ▸ hc1_mem)
      have hsum2 : (h₂₁ - s₂ + 1, h₂₂ - s₂) + (s₂ - 1, s₂) = (h₂₁, h₂₂) :=
        Prod.ext (by change (h₂₁ - s₂ + 1) + (s₂ - 1) = h₂₁; omega)
          (by change (h₂₂ - s₂) + s₂ = h₂₂; omega)
      have htri2 := not_rainbow_triple_of_free hfree hr_box hq_box hh₂_box hsum2
      rcases htri1 with h | h | h
      · rcases htri2 with h2' | h2' | h2'
        · exact Or.inl (h2'.symm.trans h)
        · exact False.elim (hch₂ ((h2'.symm.trans h) ▸ hc1_mem))
        · exact Or.inr (Or.inr h2')
      · rcases htri2 with h2' | h2' | h2'
        · exact Or.inr (Or.inl (h2'.symm.trans h))
        · exact False.elim (hh_ne (h.symm.trans h2'))
        · exact Or.inr (Or.inr h2')
      · exact False.elim (hne1 h)
  have hcs₂_ne_1 : c (s₂, s₂) ≠ c (1, 1) := by
    have hne := c_mainFirstIndex_ne c hmn (by decide : 1 ≤ 2) h2 le_rfl (by omega)
      (by decide : 2 ≠ 1)
    rwa [hs₁_eq] at hne
  have hv₁_mem_img : c (v₁₁, v₁₂) ∈ ({(v₁₁, v₁₂), (v₂₁, v₂₂)} : Finset (ℕ × ℕ)).image c :=
    Finset.mem_image_of_mem c (Finset.mem_insert_self _ _)
  have hv₂_mem_img : c (v₂₁, v₂₂) ∈ ({(v₁₁, v₁₂), (v₂₁, v₂₂)} : Finset (ℕ × ℕ)).image c :=
    Finset.mem_image_of_mem c (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hh₁_mem_img : c (h₁₁, h₁₂) ∈ ({(h₁₁, h₁₂), (h₂₁, h₂₂)} : Finset (ℕ × ℕ)).image c :=
    Finset.mem_image_of_mem c (Finset.mem_insert_self _ _)
  have hh₂_mem_img : c (h₂₁, h₂₂) ∈ ({(h₁₁, h₁₂), (h₂₁, h₂₂)} : Finset (ℕ × ℕ)).image c :=
    Finset.mem_image_of_mem c (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rcases hv_case with h | h | h <;> rcases hh_case with h' | h' | h'
  · exact hcs₂_ne_1 (h.symm.trans h')
  · exact hch₁ ((h.symm.trans h') ▸ hcs₂_mem)
  · exact hch₂ ((h.symm.trans h') ▸ hcs₂_mem)
  · exact hcv₁ ((h.symm.trans h') ▸ hc1_mem)
  · exact Finset.disjoint_left.mp hdisj hv₁_mem_img ((h.symm.trans h') ▸ hh₁_mem_img)
  · exact Finset.disjoint_left.mp hdisj hv₁_mem_img ((h.symm.trans h') ▸ hh₂_mem_img)
  · exact hcv₂ ((h.symm.trans h') ▸ hc1_mem)
  · exact Finset.disjoint_left.mp hdisj hv₂_mem_img ((h.symm.trans h') ▸ hh₁_mem_img)
  · exact Finset.disjoint_left.mp hdisj hv₂_mem_img ((h.symm.trans h') ▸ hh₂_mem_img)

/-- Concrete coloring on `Finset.gridBox 4 4` witnessing that `lem_hor_vert_pairs` fails
without the color-disjointness hypothesis on the vertical and horizontal pairs. -/
def unrepairedCornerCounterexample : ℕ × ℕ → ℕ
  | (2, 2) => 2
  | (3, 1) => 3
  | (4, 2) => 3
  | (2, 1) => 4
  | (4, 3) => 4
  | (1, 2) => 4
  | (3, 4) => 4
  | _ => 1

/-- Counterexample showing that `lem_hor_vert_pairs` requires color disjointness:
`unrepairedCornerCounterexample` is rainbow-free on `[4] × [4]` yet possesses a contributing
disjoint corner `((3, 1), (2, 1), (4, 2), (4, 3))`. -/
theorem counterexample_lem_hor_vert_pairs_unrepaired :
    (Finset.gridBox 4 4).IsRainbowAddFree unrepairedCornerCounterexample ∧
      IsContribDisjointCorner unrepairedCornerCounterexample 4 4
        (3, 1) (2, 1) (4, 2) (4, 3) := by
  decide

end BlocksAndCorners

end

end Papers.arxiv_2301_10349
