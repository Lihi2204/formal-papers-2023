module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun-ichi Kimura, Takahiro Yamashita, "On
   variations of Yama Nim and Triangular Nim", arXiv:2310.06610,
   https://arxiv.org/abs/2310.06610v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_06610.Preliminaries

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Yama Nim and Triangular Nim with `c`-Wythoff Twist

This module formalizes Section 4 (`Wythoff twist`, `main.tex` lines
287–345) of *On variations of Yama Nim and Triangular Nim* (`arXiv:2310.06610`), proved entirely
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_06610.yamaWythoff`: Yama Nim with `c`-Wythoff twist on `ℕ × ℕ`, with
  `yamaWythoff_swapIso`, `yamaWythoff_wellFounded_flip`, `yamaWythoff_isOutLocallyFinite`, and
  `yamaWythoff_isSink_iff`.
- `Papers.arxiv_2310_06610.yamaWythoffPSet` and
  `Papers.arxiv_2310_06610.prop_yamaWythoff_isPPosition`: normal-play P-positions of
  `yamaWythoff c`.
- `Papers.arxiv_2310_06610.cor_yamaWythoff_finalPhase`,
  `Papers.arxiv_2310_06610.cor_yamaWythoff_isMisereAdmissible`, and
  `Papers.arxiv_2310_06610.cor_yamaWythoff_universallyMisereAdmissible`: Yamasaki final phase
  and universal misère admissibility for `yamaWythoff c`.
- `Papers.arxiv_2310_06610.not_remark_yamaWythoff_normalP`,
  `Papers.arxiv_2310_06610.yamaWythoffMiserePSet`,
  `Papers.arxiv_2310_06610.remark_yamaWythoff_grundy_eq_one_iff`, and
  `Papers.arxiv_2310_06610.remark_yamaWythoff_miserePPosition_iff`: erratum separation at
  `(1, 1)` and characterization of Grundy-`1` / misère P-positions for `yamaWythoff c`.
- `Papers.arxiv_2310_06610.triangularWythoff`, `Papers.arxiv_2310_06610.triangularWythoffPSet`,
  and `Papers.arxiv_2310_06610.thm_triangularWythoff`: Triangular Nim with `c`-Wythoff twist
  and its normal-play P-positions via `Nat.polygonalNumber (c + 3) k`.
- `Papers.arxiv_2310_06610.triGrundyEval` and `Papers.arxiv_2310_06610.triGrundyEval_eq_grundy`:
  bounded recursive Grundy evaluator on `{p : ℕ × ℕ | p.1 + p.2 ≤ N}` and concrete checks for the
  Section 4 final remark.

## Source correspondence

- `main.tex` Section 4 (`Wythoff twist`, lines 287–345):
  - First definition (lines 291–295): `yamaWythoff`, `triangularWythoff`.
  - First proposition (lines 299–307): `yamaWythoffPSet`, `prop_yamaWythoff_isPPosition`.
  - Corollary (lines 309–311): `cor_yamaWythoff_finalPhase`,
    `cor_yamaWythoff_isMisereAdmissible`, `cor_yamaWythoff_universallyMisereAdmissible`.
  - First remark (lines 313–316): `not_remark_yamaWythoff_normalP`, `yamaWythoffMiserePSet`,
    `remark_yamaWythoff_grundy_eq_one_iff`, `remark_yamaWythoff_miserePPosition_iff`.
  - Second definition (lines 320–322): `polygonal_add_three_eq`, `polygonal_add_three_succ_sub`,
    `polygonal_add_three_examples`.
  - Theorem `\label{Wythoff Triangular}` (lines 324–342): `triangularWythoffPSet`,
    `thm_triangularWythoff`.
  - Final remark (line 344): `triGrundyEval`, `triGrundyEval_eq_grundy`,
    `remark_triangularWythoff_concrete`.

## Formalization Notes

- Remark (`main.tex:313-316`): the literal text says "The set of P-positions for Yama Nim with
  `c`-Wythoff twist is ...". Under normal play, `(1, 1)` belongs to the stated set yet moves to
  the sink `(0, 0)`, so it is an N-position (`not_remark_yamaWythoff_normalP`). The stated set
  actually characterizes the misère P-positions (equivalently, positions with Grundy value `1`),
  proved in `remark_yamaWythoff_grundy_eq_one_iff` and `remark_yamaWythoff_miserePPosition_iff`.
-/

public section

namespace Papers.arxiv_2310_06610

open Function

/-! ### 1. Yama Nim with `c`-Wythoff twist -/

section YamaWythoffDigraph

/-- Game digraph of **Yama Nim with `c`-Wythoff twist** on `ℕ × ℕ`: Yama Nim moves together with
`c`-Wythoff moves removing `i, j ≥ 1` tokens with `|i - j| ≤ c`. -/
def yamaWythoff (c : ℕ) : Digraph (ℕ × ℕ) where
  Adj p q :=
    (∃ i : ℕ, 2 ≤ i ∧ i ≤ p.1 ∧ q = (p.1 - i, p.2 + 1)) ∨
    (∃ i : ℕ, 2 ≤ i ∧ i ≤ p.2 ∧ q = (p.1 + 1, p.2 - i)) ∨
    (∃ i j : ℕ, 1 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ j ∧ j ≤ p.2 ∧
      i ≤ j + c ∧ j ≤ i + c ∧ q = (p.1 - i, p.2 - j))

/-- Definitional unfolding of `yamaWythoff`. -/
theorem yamaWythoff_def (c : ℕ) :
    yamaWythoff c =
      ⟨fun p q ↦
        (∃ i : ℕ, 2 ≤ i ∧ i ≤ p.1 ∧ q = (p.1 - i, p.2 + 1)) ∨
        (∃ i : ℕ, 2 ≤ i ∧ i ≤ p.2 ∧ q = (p.1 + 1, p.2 - i)) ∨
        (∃ i j : ℕ, 1 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ j ∧ j ≤ p.2 ∧
          i ≤ j + c ∧ j ≤ i + c ∧ q = (p.1 - i, p.2 - j))⟩ := by rfl

/-- Adjacency characterization for `yamaWythoff`. -/
@[simp]
theorem yamaWythoff_adj_iff {c : ℕ} {p q : ℕ × ℕ} :
    (yamaWythoff c).Adj p q ↔
      (∃ i : ℕ, 2 ≤ i ∧ i ≤ p.1 ∧ q = (p.1 - i, p.2 + 1)) ∨
      (∃ i : ℕ, 2 ≤ i ∧ i ≤ p.2 ∧ q = (p.1 + 1, p.2 - i)) ∨
      (∃ i j : ℕ, 1 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ j ∧ j ≤ p.2 ∧
        i ≤ j + c ∧ j ≤ i + c ∧ q = (p.1 - i, p.2 - j)) := by rfl

private lemma yamaWythoff_adj_swap {c : ℕ} {p q : ℕ × ℕ} (h : (yamaWythoff c).Adj p q) :
    (yamaWythoff c).Adj p.swap q.swap := by
  rcases yamaWythoff_adj_iff.mp h with
    ⟨i, hi2, hix, rfl⟩ | ⟨i, hi2, hiy, rfl⟩ | ⟨i, j, hi1, hix, hj1, hjy, hij, hji, rfl⟩
  · exact yamaWythoff_adj_iff.mpr (.inr (.inl ⟨i, hi2, hix, rfl⟩))
  · exact yamaWythoff_adj_iff.mpr (.inl ⟨i, hi2, hiy, rfl⟩)
  · exact yamaWythoff_adj_iff.mpr (.inr (.inr ⟨j, i, hj1, hjy, hi1, hix, hji, hij, rfl⟩))

/-- Coordinate swap `(x, y) ↦ (y, x)` as a digraph automorphism of `yamaWythoff c`. -/
def yamaWythoff_swapIso (c : ℕ) : (yamaWythoff c).Iso (yamaWythoff c) where
  toEquiv := Equiv.prodComm ℕ ℕ
  map_rel_iff' {p q} :=
    ⟨fun h ↦ Prod.swap_swap p ▸ Prod.swap_swap q ▸ yamaWythoff_adj_swap h,
      yamaWythoff_adj_swap⟩

/-- Evaluation of `yamaWythoff_swapIso`. -/
@[simp] theorem yamaWythoff_swapIso_apply (c : ℕ) (p : ℕ × ℕ) :
    yamaWythoff_swapIso c p = p.swap := by rfl

/-- Evaluation of `(yamaWythoff_swapIso c).symm`. -/
@[simp] theorem yamaWythoff_swapIso_symm_apply (c : ℕ) (p : ℕ × ℕ) :
    (yamaWythoff_swapIso c).symm p = p.swap := by rfl

/-- Every move in `yamaWythoff c` strictly decreases `p.1 + p.2`. -/
theorem add_lt_add_of_yamaWythoff_adj {c : ℕ} {p q : ℕ × ℕ} (h : (yamaWythoff c).Adj p q) :
    q.1 + q.2 < p.1 + p.2 := by
  rcases yamaWythoff_adj_iff.mp h with
    ⟨i, _, _, rfl⟩ | ⟨i, _, _, rfl⟩ | ⟨i, j, _, _, _, _, _, _, rfl⟩ <;> omega

/-- Reverse adjacency in `yamaWythoff c` is well-founded. -/
theorem yamaWythoff_wellFounded_flip (c : ℕ) : WellFounded (flip (yamaWythoff c).Adj) :=
  Digraph.wellFounded_flip_of_measure (f := fun p : ℕ × ℕ ↦ p.1 + p.2)
    add_lt_add_of_yamaWythoff_adj

/-- Every position in `yamaWythoff c` has finitely many options. -/
theorem yamaWythoff_isOutLocallyFinite (c : ℕ) : (yamaWythoff c).IsOutLocallyFinite := by
  rw [Digraph.isOutLocallyFinite_iff]; intro p
  refine ((Set.finite_le_nat (p.1 + p.2)).prod (Set.finite_le_nat (p.1 + p.2))).subset ?_
  intro q hq
  have hlt := add_lt_add_of_yamaWythoff_adj (Digraph.mem_outNeighborSet_iff.mp hq)
  change q.1 ≤ p.1 + p.2 ∧ q.2 ≤ p.1 + p.2; exact ⟨by omega, by omega⟩

/-- A position in `yamaWythoff c` is a sink iff it lies in `{(0, 0), (0, 1), (1, 0)}`. -/
@[simp]
theorem yamaWythoff_isSink_iff {c : ℕ} {p : ℕ × ℕ} :
    (yamaWythoff c).IsSink p ↔ p = (0, 0) ∨ p = (0, 1) ∨ p = (1, 0) := by
  rw [Digraph.isSink_iff]; constructor
  · intro hs; rcases p with ⟨x, y⟩; by_contra hnot
    simp only [Prod.mk.injEq, not_or, not_and] at hnot
    rcases (by omega : 2 ≤ x ∨ 2 ≤ y ∨ (x = 1 ∧ y = 1)) with hx2 | hy2 | ⟨rfl, rfl⟩
    · exact hs (x - 2, y + 1) (yamaWythoff_adj_iff.mpr (.inl ⟨2, le_rfl, hx2, rfl⟩))
    · exact hs (x + 1, y - 2) (yamaWythoff_adj_iff.mpr (.inr (.inl ⟨2, le_rfl, hy2, rfl⟩)))
    · exact hs (0, 0) (yamaWythoff_adj_iff.mpr (.inr (.inr
        ⟨1, 1, le_rfl, le_rfl, le_rfl, le_rfl, by omega, by omega, rfl⟩)))
  · rintro (rfl | rfl | rfl) q hq <;>
      rcases yamaWythoff_adj_iff.mp hq with
        ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _⟩ <;> omega

end YamaWythoffDigraph

section YamaWythoffNormalP

/-- Normal-play P-position set for `yamaWythoff c`:
`{(0, 0), (0, 1), (1, 0)} ∪ {(x, 1) | 3 + c ≤ x} ∪ {(1, y) | 3 + c ≤ y}`. -/
def yamaWythoffPSet (c : ℕ) : Set (ℕ × ℕ) :=
  {p | p = (0, 0) ∨ p = (0, 1) ∨ p = (1, 0) ∨ (3 + c ≤ p.1 ∧ p.2 = 1) ∨
    (p.1 = 1 ∧ 3 + c ≤ p.2)}

/-- Definitional unfolding of `yamaWythoffPSet`. -/
theorem yamaWythoffPSet_def (c : ℕ) :
    yamaWythoffPSet c =
      {p | p = (0, 0) ∨ p = (0, 1) ∨ p = (1, 0) ∨ (3 + c ≤ p.1 ∧ p.2 = 1) ∨
        (p.1 = 1 ∧ 3 + c ≤ p.2)} := by rfl

/-- Membership characterization for `yamaWythoffPSet`. -/
@[simp]
theorem mem_yamaWythoffPSet_iff {c : ℕ} {p : ℕ × ℕ} :
    p ∈ yamaWythoffPSet c ↔
      p = (0, 0) ∨ p = (0, 1) ∨ p = (1, 0) ∨ (3 + c ≤ p.1 ∧ p.2 = 1) ∨
        (p.1 = 1 ∧ 3 + c ≤ p.2) := by rfl

private lemma swap_mem_yamaWythoffPSet_iff {c : ℕ} {p : ℕ × ℕ} :
    p.swap ∈ yamaWythoffPSet c ↔ p ∈ yamaWythoffPSet c := by
  simp only [mem_yamaWythoffPSet_iff, Prod.swap_eq_iff_eq_swap]
  constructor <;> rintro (h | h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
    first | simp [h] | exact .inr (.inr (.inr (.inr ⟨h2, h1⟩))) |
      exact .inr (.inr (.inr (.inl ⟨h2, h1⟩)))

private lemma yamaWythoffPSet_stable_left {c x : ℕ} (hx : 3 + c ≤ x) {q : ℕ × ℕ}
    (hadj : (yamaWythoff c).Adj (x, 1) q) : q ∉ yamaWythoffPSet c := by
  intro hq; rw [mem_yamaWythoffPSet_iff] at hq
  rcases yamaWythoff_adj_iff.mp hadj with
    ⟨i, hi2, hix, rfl⟩ | ⟨i, hi2, hiy, rfl⟩ | ⟨i, j, hi1, hix, hj1, hjy, hij, hji, rfl⟩
  · rcases hq with h | h | h | ⟨_, _⟩ | ⟨_, _⟩ <;> simp_all [Prod.mk.injEq]; omega
  · omega
  · rcases hq with h | h | h | ⟨_, _⟩ | ⟨_, _⟩ <;> simp_all [Prod.mk.injEq] <;> omega

private lemma yamaWythoffPSet_stable {c : ℕ} :
    ∀ ⦃p q : ℕ × ℕ⦄, p ∈ yamaWythoffPSet c → (yamaWythoff c).Adj p q →
      q ∉ yamaWythoffPSet c := by
  rintro ⟨x, y⟩ q hp hadj hq
  rcases mem_yamaWythoffPSet_iff.mp hp with h | h | h | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact yamaWythoff_isSink_iff.mpr (.inl h) q hadj
  · exact yamaWythoff_isSink_iff.mpr (.inr (.inl h)) q hadj
  · exact yamaWythoff_isSink_iff.mpr (.inr (.inr h)) q hadj
  · dsimp only at hx hy; subst hy; exact yamaWythoffPSet_stable_left hx hadj hq
  · dsimp only at hx hy; subst hx
    exact yamaWythoffPSet_stable_left hy (yamaWythoff_adj_swap hadj)
      (swap_mem_yamaWythoffPSet_iff.mpr hq)

private lemma yamaWythoffPSet_dom_le {c x y : ℕ} (hxy : x ≤ y)
    (hnot : (x, y) ∉ yamaWythoffPSet c) :
    ∃ q : ℕ × ℕ, (yamaWythoff c).Adj (x, y) q ∧ q ∈ yamaWythoffPSet c := by
  by_cases hx0 : x = 0
  · subst hx0
    have hy2 : 2 ≤ y := by
      by_contra h
      rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> exact hnot (by simp)
    exact ⟨(1, 0), yamaWythoff_adj_iff.mpr (.inr (.inl ⟨y, hy2, le_rfl, by simp⟩)), by simp⟩
  by_cases hx1 : x = 1
  · subst hx1
    have hyc : y ≤ 2 + c := by
      by_contra h
      exact hnot (mem_yamaWythoffPSet_iff.mpr (.inr (.inr (.inr (.inr ⟨rfl, by omega⟩)))))
    rcases le_or_gt y (c + 1) with hy_le | hy_gt
    · exact ⟨(0, 0), yamaWythoff_adj_iff.mpr (.inr (.inr
        ⟨1, y, le_rfl, le_rfl, by omega, le_rfl, by omega, by omega, by simp⟩)), by simp⟩
    · exact ⟨(0, 1), yamaWythoff_adj_iff.mpr (.inr (.inr
        ⟨1, c + 1, le_rfl, le_rfl, by omega, by omega, by omega, by omega,
          by ext <;> omega⟩)), by simp⟩
  by_cases hx2 : x = 2
  · subst hx2
    rcases (by omega : y = 2 ∨ (3 ≤ y ∧ y ≤ 3 + c) ∨ 4 + c ≤ y) with rfl | ⟨hy3, hyc⟩ | hy4
    · exact ⟨(0, 0), yamaWythoff_adj_iff.mpr (.inr (.inr
        ⟨2, 2, by omega, le_rfl, by omega, le_rfl, by omega, by omega, rfl⟩)), by simp⟩
    · exact ⟨(0, 1), yamaWythoff_adj_iff.mpr (.inr (.inr
        ⟨2, y - 1, by omega, le_rfl, by omega, by omega, by omega, by omega,
          by ext <;> omega⟩)), by simp⟩
    · refine ⟨(1, y - 1), yamaWythoff_adj_iff.mpr (.inr (.inr
        ⟨1, 1, le_rfl, by omega, le_rfl, by omega, by omega, by omega, by ext <;> omega⟩)), ?_⟩
      exact mem_yamaWythoffPSet_iff.mpr (.inr (.inr (.inr (.inr ⟨rfl, by omega⟩))))
  · rcases le_or_gt (y - x) c with hdiff | hdiff
    · exact ⟨(0, 0), yamaWythoff_adj_iff.mpr (.inr (.inr
        ⟨x, y, by omega, le_rfl, by omega, le_rfl, by omega, by omega, by simp⟩)), by simp⟩
    · refine ⟨(1, y + 1), yamaWythoff_adj_iff.mpr
        (.inl ⟨x - 1, by omega, by omega, by ext <;> omega⟩), ?_⟩
      exact mem_yamaWythoffPSet_iff.mpr (.inr (.inr (.inr (.inr ⟨rfl, by omega⟩))))

private lemma yamaWythoffPSet_dom {c : ℕ} :
    ∀ p : ℕ × ℕ, p ∉ yamaWythoffPSet c →
      ∃ q : ℕ × ℕ, (yamaWythoff c).Adj p q ∧ q ∈ yamaWythoffPSet c := by
  intro p hp; rcases le_or_gt p.1 p.2 with hle | hlt
  · exact yamaWythoffPSet_dom_le hle hp
  · obtain ⟨q, hadj, hq⟩ := yamaWythoffPSet_dom_le hlt.le
      (fun h ↦ hp (swap_mem_yamaWythoffPSet_iff.mp h))
    exact ⟨q.swap, Prod.swap_swap p ▸ yamaWythoff_adj_swap hadj,
      swap_mem_yamaWythoffPSet_iff.mpr hq⟩

/-- Normal-play P-positions of `yamaWythoff c` are precisely `yamaWythoffPSet c`. -/
theorem prop_yamaWythoff_isPPosition (c : ℕ) (p : ℕ × ℕ) :
    (yamaWythoff c).IsPPosition (yamaWythoff_wellFounded_flip c) p ↔ p ∈ yamaWythoffPSet c :=
  Digraph.isPPosition_iff_of_kernel (yamaWythoff_wellFounded_flip c)
    yamaWythoffPSet_stable yamaWythoffPSet_dom p

/-- A position in `yamaWythoff c` has Grundy value `0` iff it lies in `yamaWythoffPSet c`. -/
@[simp]
theorem yamaWythoff_grundy_eq_zero_iff (c : ℕ) (p : ℕ × ℕ) :
    (yamaWythoff c).grundy (yamaWythoff_wellFounded_flip c)
      (yamaWythoff_isOutLocallyFinite c) p = 0 ↔ p ∈ yamaWythoffPSet c :=
  Digraph.grundy_eq_zero_iff_isPPosition.trans (prop_yamaWythoff_isPPosition c p)

end YamaWythoffNormalP

/-! ### 2. Misère admissibility and Grundy-`1` positions of `yamaWythoff c` -/

section YamaWythoffMisere

/-- The sole option from `(0, 2)` in `yamaWythoff c` is `(1, 0)`. -/
theorem yamaWythoff_adj_zero_two_iff {c : ℕ} {q : ℕ × ℕ} :
    (yamaWythoff c).Adj (0, 2) q ↔ q = (1, 0) := by
  rw [yamaWythoff_adj_iff]; constructor
  · rintro (⟨i, _, _, _⟩ | ⟨i, hi2, hi, rfl⟩ | ⟨i, _, _, _, _⟩)
    · omega
    · have : i = 2 := by omega
      subst this; rfl
    · omega
  · rintro rfl; exact .inr (.inl ⟨2, le_rfl, le_rfl, rfl⟩)

/-- The position `(0, 2)` has Grundy value `1` in `yamaWythoff c`. -/
theorem yamaWythoff_grundy_zero_two (c : ℕ) :
    (yamaWythoff c).grundy (yamaWythoff_wellFounded_flip c)
      (yamaWythoff_isOutLocallyFinite c) (0, 2) = 1 := by
  refine Digraph.grundy_eq_iff.mpr ⟨fun q hq ↦ ?_, fun b hb ↦ ?_⟩
  · rw [yamaWythoff_adj_zero_two_iff.mp hq]
    have hg0 : (yamaWythoff c).grundy (yamaWythoff_wellFounded_flip c)
        (yamaWythoff_isOutLocallyFinite c) (1, 0) = 0 := by simp
    omega
  · have : b = 0 := by omega
    subst this; exact ⟨(1, 0), yamaWythoff_adj_zero_two_iff.mpr rfl, by simp⟩

/-- The position `(2, 0)` has Grundy value `1` in `yamaWythoff c`. -/
theorem yamaWythoff_grundy_two_zero (c : ℕ) :
    (yamaWythoff c).grundy (yamaWythoff_wellFounded_flip c)
      (yamaWythoff_isOutLocallyFinite c) (2, 0) = 1 := by
  have h := (yamaWythoff_swapIso c).grundy_eq (yamaWythoff_wellFounded_flip c)
    (yamaWythoff_isOutLocallyFinite c) (yamaWythoff_wellFounded_flip c)
    (yamaWythoff_isOutLocallyFinite c) (0, 2)
  simpa [yamaWythoff_grundy_zero_two c] using h

/-- Every non-sink position of `yamaWythoff c` with Grundy value `0` moves to `(0, 2)` or
`(2, 0)` (each having Grundy value `1`). -/
theorem yamaWythoff_step_repaired {c : ℕ} {p : ℕ × ℕ} (hns : ¬ (yamaWythoff c).IsSink p)
    (hg : (yamaWythoff c).grundy (yamaWythoff_wellFounded_flip c)
      (yamaWythoff_isOutLocallyFinite c) p = 0) :
    ∃ q : ℕ × ℕ, (yamaWythoff c).Adj p q ∧
      (yamaWythoff c).grundy (yamaWythoff_wellFounded_flip c)
        (yamaWythoff_isOutLocallyFinite c) q = 1 := by
  rw [yamaWythoff_grundy_eq_zero_iff, mem_yamaWythoffPSet_iff] at hg
  rw [yamaWythoff_isSink_iff] at hns
  rcases hg with rfl | rfl | rfl | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact (hns (.inl rfl)).elim
  · exact (hns (.inr (.inl rfl))).elim
  · exact (hns (.inr (.inr rfl))).elim
  · refine ⟨(0, 2), yamaWythoff_adj_iff.mpr (.inl ⟨p.1, by omega, le_rfl, ?_⟩),
      yamaWythoff_grundy_zero_two c⟩; exact Prod.ext (by omega) (by omega)
  · refine ⟨(2, 0), yamaWythoff_adj_iff.mpr (.inr (.inl ⟨p.2, by omega, le_rfl, ?_⟩)),
      yamaWythoff_grundy_two_zero c⟩; exact Prod.ext (by omega) (by omega)

/-- Every position in `yamaWythoff c` with Grundy value at most `1` is in the final phase. -/
theorem cor_yamaWythoff_finalPhase (c : ℕ) {p : ℕ × ℕ}
    (hp : (yamaWythoff c).grundy (yamaWythoff_wellFounded_flip c)
      (yamaWythoff_isOutLocallyFinite c) p ≤ 1) :
    (yamaWythoff c).IsFinalPhase (yamaWythoff_wellFounded_flip c)
      (yamaWythoff_isOutLocallyFinite c) p :=
  (remark_misere2_repaired fun _ hns hg ↦ yamaWythoff_step_repaired hns hg).1 p hp

/-- `yamaWythoff c` is misère-admissible in the sense of Yamasaki. -/
theorem cor_yamaWythoff_isMisereAdmissible (c : ℕ) :
    (yamaWythoff c).IsMisereAdmissible (yamaWythoff_wellFounded_flip c)
      (yamaWythoff_isOutLocallyFinite c) := by
  rw [Digraph.isMisereAdmissible_iff]; intro p hp
  obtain ⟨q, hpq, hgq⟩ := (yamaWythoff c).exists_adj_grundy_eq (s := p) (b := 1) hp
  exact .inr ⟨q, hpq, hgq, cor_yamaWythoff_finalPhase c (by omega)⟩

/-- `yamaWythoff c` is universally misère-admissible in the sense of Yamasaki. -/
theorem cor_yamaWythoff_universallyMisereAdmissible (c : ℕ) :
    (yamaWythoff c).IsUniversallyMisereAdmissible (yamaWythoff_wellFounded_flip c)
      (yamaWythoff_isOutLocallyFinite c) :=
  (remark_misere2_repaired fun _ hns hg ↦ yamaWythoff_step_repaired hns hg).2
    (cor_yamaWythoff_isMisereAdmissible c)

/-- Erratum disproof for the Section 4 Remark: `(1, 1)` is not a normal-play P-position of
`yamaWythoff c` (since it moves to the sink `(0, 0)`). -/
theorem not_remark_yamaWythoff_normalP (c : ℕ) :
    ¬ (yamaWythoff c).IsPPosition (yamaWythoff_wellFounded_flip c) (1, 1) := by
  rw [prop_yamaWythoff_isPPosition, mem_yamaWythoffPSet_iff]
  rintro (h | h | h | ⟨_, _⟩ | ⟨_, _⟩) <;> simp_all [Prod.mk.injEq] <;> omega

/-- Sharp set of misère P-positions (equivalently, positions of Grundy value `1`) for
`yamaWythoff c`, splitting at `c = 0` and `c ≥ 1`. -/
def yamaWythoffMiserePSet (c : ℕ) : Set (ℕ × ℕ) :=
  if c = 0 then
    {p | p = (0, 2) ∨ p = (1, 1) ∨ p = (2, 0) ∨ p = (2, 3) ∨ p = (3, 2) ∨
      (6 ≤ p.1 ∧ p.2 = 3) ∨ (p.1 = 3 ∧ 6 ≤ p.2)}
  else
    {p | p = (0, 2) ∨ p = (1, 1) ∨ p = (2, 0) ∨
      (5 + c ≤ p.1 ∧ p.2 = 2) ∨ (p.1 = 2 ∧ 5 + c ≤ p.2)}

/-- Definitional unfolding of `yamaWythoffMiserePSet`. -/
theorem yamaWythoffMiserePSet_def (c : ℕ) :
    yamaWythoffMiserePSet c =
      if c = 0 then
        {p | p = (0, 2) ∨ p = (1, 1) ∨ p = (2, 0) ∨ p = (2, 3) ∨ p = (3, 2) ∨
          (6 ≤ p.1 ∧ p.2 = 3) ∨ (p.1 = 3 ∧ 6 ≤ p.2)}
      else
        {p | p = (0, 2) ∨ p = (1, 1) ∨ p = (2, 0) ∨
          (5 + c ≤ p.1 ∧ p.2 = 2) ∨ (p.1 = 2 ∧ 5 + c ≤ p.2)} := by rfl

/-- Membership characterization for `yamaWythoffMiserePSet`. -/
@[simp]
theorem mem_yamaWythoffMiserePSet_iff {c : ℕ} {p : ℕ × ℕ} :
    p ∈ yamaWythoffMiserePSet c ↔
      if c = 0 then
        p = (0, 2) ∨ p = (1, 1) ∨ p = (2, 0) ∨ p = (2, 3) ∨ p = (3, 2) ∨
          (6 ≤ p.1 ∧ p.2 = 3) ∨ (p.1 = 3 ∧ 6 ≤ p.2)
      else
        p = (0, 2) ∨ p = (1, 1) ∨ p = (2, 0) ∨
          (5 + c ≤ p.1 ∧ p.2 = 2) ∨ (p.1 = 2 ∧ 5 + c ≤ p.2) := by
  unfold yamaWythoffMiserePSet; split_ifs <;> rfl

/-- Explicit membership characterization of `yamaWythoffMiserePSet 0`. -/
theorem mem_yamaWythoffMiserePSet_zero_iff {p : ℕ × ℕ} :
    p ∈ yamaWythoffMiserePSet 0 ↔
      p = (0, 2) ∨ p = (1, 1) ∨ p = (2, 0) ∨ p = (2, 3) ∨ p = (3, 2) ∨
        (6 ≤ p.1 ∧ p.2 = 3) ∨ (p.1 = 3 ∧ 6 ≤ p.2) := by simp

/-- Explicit membership characterization of `yamaWythoffMiserePSet c` when `0 < c`. -/
theorem mem_yamaWythoffMiserePSet_of_pos {c : ℕ} (hc : 0 < c) {p : ℕ × ℕ} :
    p ∈ yamaWythoffMiserePSet c ↔
      p = (0, 2) ∨ p = (1, 1) ∨ p = (2, 0) ∨
        (5 + c ≤ p.1 ∧ p.2 = 2) ∨ (p.1 = 2 ∧ 5 + c ≤ p.2) := by
  simp [show c ≠ 0 by omega]

/-- `(1, 1)` always belongs to `yamaWythoffMiserePSet c`. -/
theorem one_one_mem_yamaWythoffMiserePSet (c : ℕ) : (1, 1) ∈ yamaWythoffMiserePSet c := by
  rw [mem_yamaWythoffMiserePSet_iff]; split_ifs <;> simp

private lemma swap_mem_yamaWythoffMiserePSet_iff {c : ℕ} {p : ℕ × ℕ} :
    p.swap ∈ yamaWythoffMiserePSet c ↔ p ∈ yamaWythoffMiserePSet c := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp only [mem_yamaWythoffMiserePSet_zero_iff, Prod.swap_eq_iff_eq_swap]
    constructor <;> rintro (h | h | h | h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      first | simp [h] | exact .inr (.inr (.inr (.inr (.inr (.inr ⟨h2, h1⟩))))) |
        exact .inr (.inr (.inr (.inr (.inr (.inl ⟨h2, h1⟩)))))
  · simp only [mem_yamaWythoffMiserePSet_of_pos hc, Prod.swap_eq_iff_eq_swap]
    constructor <;> rintro (h | h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      first | simp [h] | exact .inr (.inr (.inr (.inr ⟨h2, h1⟩))) |
        exact .inr (.inr (.inr (.inl ⟨h2, h1⟩)))

private lemma yamaWythoffMiserePSet_disjoint {c : ℕ} {p : ℕ × ℕ}
    (hm : p ∈ yamaWythoffMiserePSet c) : p ∉ yamaWythoffPSet c := by
  rw [mem_yamaWythoffPSet_iff]
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rw [mem_yamaWythoffMiserePSet_zero_iff] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rintro (h | h | h | ⟨_, _⟩ | ⟨_, _⟩) <;> simp_all [Prod.mk.injEq]
  · rw [mem_yamaWythoffMiserePSet_of_pos hc] at hm
    rcases hm with rfl | rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rintro (h | h | h | ⟨_, _⟩ | ⟨_, _⟩) <;> simp_all [Prod.mk.injEq] <;> omega

private lemma yamaWythoffMiserePSet_stable_le {c : ℕ} {p q : ℕ × ℕ} (hle : p.1 ≤ p.2)
    (hp : p ∈ yamaWythoffMiserePSet c) (hadj : (yamaWythoff c).Adj p q) :
    q ∉ yamaWythoffMiserePSet c := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rw [mem_yamaWythoffMiserePSet_zero_iff] at hp ⊢
    rcases hp with rfl | rfl | rfl | rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [yamaWythoff_adj_zero_two_iff.mp hadj]; simp
    · rcases yamaWythoff_adj_iff.mp hadj with
        ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨i, j, hi1, hix, hj1, hjy, _, _, rfl⟩ <;>
        first | omega | (have : i = 1 ∧ j = 1 := ⟨by omega, by omega⟩; simp [this])
    · simp at hle
    · rcases yamaWythoff_adj_iff.mp hadj with
        ⟨i, hi2, hix, rfl⟩ | ⟨i, hi2, hiy, rfl⟩ | ⟨i, j, hi1, hix, hj1, hjy, hij, hji, rfl⟩ <;>
        rintro (h | h | h | h | h | ⟨_, _⟩ | ⟨_, _⟩) <;> simp_all [Prod.mk.injEq] <;> omega
    · simp at hle
    · omega
    · rcases yamaWythoff_adj_iff.mp hadj with
        ⟨i, hi2, hix, rfl⟩ | ⟨i, hi2, hiy, rfl⟩ | ⟨i, j, hi1, hix, hj1, hjy, hij, hji, rfl⟩ <;>
        rintro (h | h | h | h | h | ⟨_, _⟩ | ⟨_, _⟩) <;> simp_all [Prod.mk.injEq] <;> omega
  · rw [mem_yamaWythoffMiserePSet_of_pos hc] at hp ⊢
    rcases hp with rfl | rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [yamaWythoff_adj_zero_two_iff.mp hadj]; simp
    · rcases yamaWythoff_adj_iff.mp hadj with
        ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨i, j, hi1, hix, hj1, hjy, _, _, rfl⟩ <;>
        first | omega | (have : i = 1 ∧ j = 1 := ⟨by omega, by omega⟩; simp [this])
    · simp at hle
    · omega
    · rcases yamaWythoff_adj_iff.mp hadj with
        ⟨i, hi2, hix, rfl⟩ | ⟨i, hi2, hiy, rfl⟩ | ⟨i, j, hi1, hix, hj1, hjy, hij, hji, rfl⟩ <;>
        rintro (h | h | h | ⟨_, _⟩ | ⟨_, _⟩) <;> simp_all [Prod.mk.injEq] <;> omega

private lemma yamaWythoffMiserePSet_stable {c : ℕ} {p q : ℕ × ℕ}
    (hp : p ∈ yamaWythoffMiserePSet c) (hadj : (yamaWythoff c).Adj p q) :
    q ∉ yamaWythoffMiserePSet c := by
  rcases le_or_gt p.1 p.2 with hle | hlt
  · exact yamaWythoffMiserePSet_stable_le hle hp hadj
  · intro hq
    exact yamaWythoffMiserePSet_stable_le hlt.le (swap_mem_yamaWythoffMiserePSet_iff.mpr hp)
      (yamaWythoff_adj_swap hadj) (swap_mem_yamaWythoffMiserePSet_iff.mpr hq)

private lemma yamaWythoffMiserePSet_dom_zero_le {x y : ℕ} (hxy : x ≤ y)
    (hnP : (x, y) ∉ yamaWythoffPSet 0) (hnM : (x, y) ∉ yamaWythoffMiserePSet 0) :
    ∃ q : ℕ × ℕ, (yamaWythoff 0).Adj (x, y) q ∧ q ∈ yamaWythoffMiserePSet 0 := by
  rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ 5 ≤ x) with
    rfl | rfl | rfl | rfl | rfl | hx5
  · have hy3 : 3 ≤ y := by
      by_contra h
      rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2) with rfl | rfl | rfl
      · exact hnP (by simp)
      · exact hnP (by simp)
      · exact hnM (by simp)
    exact ⟨(1, 1), yamaWythoff_adj_iff.mpr (.inr (.inl
      ⟨y - 1, by omega, by omega, by ext <;> omega⟩)), one_one_mem_yamaWythoffMiserePSet 0⟩
  · have hy2 : y = 2 := by
      by_contra h
      rcases (by omega : y = 1 ∨ 3 ≤ y) with rfl | hy3
      · exact hnM (by simp)
      · exact hnP (mem_yamaWythoffPSet_iff.mpr (.inr (.inr (.inr (.inr ⟨rfl, by omega⟩)))))
    subst hy2
    exact ⟨(2, 0), yamaWythoff_adj_iff.mpr (.inr (.inl ⟨2, le_rfl, le_rfl, rfl⟩)), by simp⟩
  · have hy_cases : y = 2 ∨ 4 ≤ y := by
      by_contra h
      have : y = 3 := by omega
      subst this; exact hnM (by simp)
    rcases hy_cases with rfl | hy4
    · exact ⟨(1, 1), yamaWythoff_adj_iff.mpr (.inr (.inr
        ⟨1, 1, le_rfl, by omega, le_rfl, by omega, le_rfl, le_rfl, rfl⟩)), by simp⟩
    · exact ⟨(3, 2), yamaWythoff_adj_iff.mpr (.inr (.inl
        ⟨y - 2, by omega, by omega, by ext <;> omega⟩)), by simp⟩
  · have hy_cases : y = 3 ∨ y = 4 ∨ y = 5 := by
      by_contra h
      exact hnM (mem_yamaWythoffMiserePSet_zero_iff.mpr
        (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, by omega⟩)))))))
    rcases hy_cases with rfl | rfl | rfl
    · exact ⟨(1, 1), yamaWythoff_adj_iff.mpr (.inr (.inr
        ⟨2, 2, by omega, by omega, by omega, by omega, le_rfl, le_rfl, rfl⟩)), by simp⟩
    · exact ⟨(2, 3), yamaWythoff_adj_iff.mpr (.inr (.inr
        ⟨1, 1, le_rfl, by omega, le_rfl, by omega, le_rfl, le_rfl, rfl⟩)), by simp⟩
    · exact ⟨(0, 2), yamaWythoff_adj_iff.mpr (.inr (.inr
        ⟨3, 3, by omega, by omega, by omega, by omega, le_rfl, le_rfl, rfl⟩)), by simp⟩
  · rcases (by omega : y = 4 ∨ y = 5 ∨ y = 6 ∨ 7 ≤ y) with rfl | rfl | rfl | hy7
    · exact ⟨(1, 1), yamaWythoff_adj_iff.mpr (.inr (.inr
        ⟨3, 3, by omega, by omega, by omega, by omega, le_rfl, le_rfl, rfl⟩)), by simp⟩
    · exact ⟨(2, 3), yamaWythoff_adj_iff.mpr (.inr (.inr
        ⟨2, 2, by omega, by omega, by omega, by omega, le_rfl, le_rfl, rfl⟩)), by simp⟩
    · exact ⟨(0, 2), yamaWythoff_adj_iff.mpr (.inr (.inr
        ⟨4, 4, by omega, by omega, by omega, by omega, le_rfl, le_rfl, rfl⟩)), by simp⟩
    · exact ⟨(3, y - 1), yamaWythoff_adj_iff.mpr (.inr (.inr
        ⟨1, 1, le_rfl, by omega, le_rfl, by omega, le_rfl, le_rfl, by ext <;> omega⟩)),
        by simp; omega⟩
  · exact ⟨(3, y + 1), yamaWythoff_adj_iff.mpr
      (.inl ⟨x - 3, by omega, by omega, by ext <;> omega⟩), by simp; omega⟩

private lemma yamaWythoffMiserePSet_dom_pos_le {c x y : ℕ} (hc : 0 < c) (hxy : x ≤ y)
    (hnP : (x, y) ∉ yamaWythoffPSet c) (hnM : (x, y) ∉ yamaWythoffMiserePSet c) :
    ∃ q : ℕ × ℕ, (yamaWythoff c).Adj (x, y) q ∧ q ∈ yamaWythoffMiserePSet c := by
  rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ 4 ≤ x) with
    rfl | rfl | rfl | rfl | hx4
  · have hy3 : 3 ≤ y := by
      by_contra h
      rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2) with rfl | rfl | rfl
      · exact hnP (by simp)
      · exact hnP (by simp)
      · exact hnM (by simp)
    exact ⟨(1, 1), yamaWythoff_adj_iff.mpr (.inr (.inl
      ⟨y - 1, by omega, by omega, by ext <;> omega⟩)), one_one_mem_yamaWythoffMiserePSet c⟩
  · have hyc : 2 ≤ y ∧ y ≤ 2 + c := by
      by_contra h
      rcases (by omega : y = 1 ∨ 3 + c ≤ y) with rfl | hyhi
      · exact hnM (by simp)
      · exact hnP (mem_yamaWythoffPSet_iff.mpr (.inr (.inr (.inr (.inr ⟨rfl, hyhi⟩)))))
    rcases eq_or_lt_of_le hyc.1 with rfl | hy3
    · exact ⟨(2, 0), yamaWythoff_adj_iff.mpr (.inr (.inl ⟨2, le_rfl, le_rfl, rfl⟩)),
        by simp [mem_yamaWythoffMiserePSet_of_pos hc]⟩
    · exact ⟨(0, 2), yamaWythoff_adj_iff.mpr (.inr (.inr
        ⟨1, y - 2, le_rfl, le_rfl, by omega, by omega, by omega, by omega,
          by ext <;> omega⟩)), by simp [mem_yamaWythoffMiserePSet_of_pos hc]⟩
  · have hyc : 2 ≤ y ∧ y ≤ 4 + c := by
      by_contra h
      exact hnM ((mem_yamaWythoffMiserePSet_of_pos hc).mpr
        (.inr (.inr (.inr (.inr ⟨rfl, by omega⟩)))))
    rcases le_or_gt y (2 + c) with hy_lo | hy_hi
    · exact ⟨(1, 1), yamaWythoff_adj_iff.mpr (.inr (.inr
        ⟨1, y - 1, le_rfl, by omega, by omega, by omega, by omega, by omega,
          by ext <;> omega⟩)), one_one_mem_yamaWythoffMiserePSet c⟩
    · exact ⟨(0, 2), yamaWythoff_adj_iff.mpr (.inr (.inr
        ⟨2, y - 2, by omega, le_rfl, by omega, by omega, by omega, by omega,
          by ext <;> omega⟩)), by simp [mem_yamaWythoffMiserePSet_of_pos hc]⟩
  · rcases (by omega : y ≤ 3 + c ∨ (y = 4 + c ∨ y = 5 + c) ∨ 6 + c ≤ y) with
      hy_lo | (rfl | rfl) | hy_hi
    · exact ⟨(1, 1), yamaWythoff_adj_iff.mpr (.inr (.inr
        ⟨2, y - 1, by omega, by omega, by omega, by omega, by omega, by omega,
          by ext <;> omega⟩)), one_one_mem_yamaWythoffMiserePSet c⟩
    · exact ⟨(0, 2), yamaWythoff_adj_iff.mpr (.inr (.inr
        ⟨3, 2 + c, by omega, by omega, by omega, by omega, by omega, by omega,
          by ext <;> omega⟩)), by simp [mem_yamaWythoffMiserePSet_of_pos hc]⟩
    · exact ⟨(0, 2), yamaWythoff_adj_iff.mpr (.inr (.inr
        ⟨3, 3 + c, by omega, by omega, by omega, by omega, by omega, by omega,
          by ext <;> omega⟩)), by simp [mem_yamaWythoffMiserePSet_of_pos hc]⟩
    · exact ⟨(2, y - 1), yamaWythoff_adj_iff.mpr (.inr (.inr
        ⟨1, 1, le_rfl, by omega, le_rfl, by omega, by omega, by omega,
          by ext <;> omega⟩)), by simp [mem_yamaWythoffMiserePSet_of_pos hc]; omega⟩
  · rcases le_or_gt (y - x) c with hdiff | hdiff
    · exact ⟨(1, 1), yamaWythoff_adj_iff.mpr (.inr (.inr
        ⟨x - 1, y - 1, by omega, by omega, by omega, by omega, by omega, by omega,
          by ext <;> omega⟩)), one_one_mem_yamaWythoffMiserePSet c⟩
    · exact ⟨(2, y + 1), yamaWythoff_adj_iff.mpr
        (.inl ⟨x - 2, by omega, by omega, by ext <;> omega⟩),
        by simp [mem_yamaWythoffMiserePSet_of_pos hc]; omega⟩

private lemma yamaWythoffMiserePSet_dom {c : ℕ} {p : ℕ × ℕ}
    (hnP : p ∉ yamaWythoffPSet c) (hnM : p ∉ yamaWythoffMiserePSet c) :
    ∃ q : ℕ × ℕ, (yamaWythoff c).Adj p q ∧ q ∈ yamaWythoffMiserePSet c := by
  have hdom_le : ∀ a : ℕ × ℕ, a.1 ≤ a.2 → a ∉ yamaWythoffPSet c →
      a ∉ yamaWythoffMiserePSet c →
      ∃ q : ℕ × ℕ, (yamaWythoff c).Adj a q ∧ q ∈ yamaWythoffMiserePSet c := by
    intro a ha haP haM
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · exact yamaWythoffMiserePSet_dom_zero_le ha haP haM
    · exact yamaWythoffMiserePSet_dom_pos_le hc ha haP haM
  rcases le_or_gt p.1 p.2 with hle | hlt
  · exact hdom_le p hle hnP hnM
  · obtain ⟨q, hadj, hq⟩ := hdom_le p.swap hlt.le
      (fun h ↦ hnP (swap_mem_yamaWythoffPSet_iff.mp h))
      (fun h ↦ hnM (swap_mem_yamaWythoffMiserePSet_iff.mp h))
    exact ⟨q.swap, Prod.swap_swap p ▸ yamaWythoff_adj_swap hadj,
      swap_mem_yamaWythoffMiserePSet_iff.mpr hq⟩

/-- Characterization of Grundy-`1` positions in `yamaWythoff c`. -/
theorem remark_yamaWythoff_grundy_eq_one_iff (c : ℕ) (p : ℕ × ℕ) :
    (yamaWythoff c).grundy (yamaWythoff_wellFounded_flip c)
      (yamaWythoff_isOutLocallyFinite c) p = 1 ↔ p ∈ yamaWythoffMiserePSet c := by
  induction p using (yamaWythoff_wellFounded_flip c).induction with
  | h p ih =>
    by_cases hpP : p ∈ yamaWythoffPSet c
    · have hg0 : (yamaWythoff c).grundy (yamaWythoff_wellFounded_flip c)
          (yamaWythoff_isOutLocallyFinite c) p = 0 :=
        (yamaWythoff_grundy_eq_zero_iff c p).mpr hpP
      exact iff_of_false (by omega) fun hm ↦ yamaWythoffMiserePSet_disjoint hm hpP
    · by_cases hpM : p ∈ yamaWythoffMiserePSet c
      · refine iff_of_true (Digraph.grundy_eq_iff.mpr ⟨fun q hq ↦ ?_, fun b hb ↦ ?_⟩) hpM
        · exact (ih q hq).not.mpr (yamaWythoffMiserePSet_stable hpM hq)
        · have : b = 0 := by omega
          subst this
          obtain ⟨q, hq, hqP⟩ := yamaWythoffPSet_dom p hpP
          exact ⟨q, hq, (yamaWythoff_grundy_eq_zero_iff c q).mpr hqP⟩
      · refine iff_of_false ?_ hpM
        obtain ⟨q, hq, hqM⟩ := yamaWythoffMiserePSet_dom hpP hpM
        have hgq1 : (yamaWythoff c).grundy (yamaWythoff_wellFounded_flip c)
            (yamaWythoff_isOutLocallyFinite c) q = 1 := (ih q hq).mpr hqM
        have hne := Digraph.grundy_ne_of_adj (hwf := yamaWythoff_wellFounded_flip c)
          (hfin := yamaWythoff_isOutLocallyFinite c) hq
        omega

/-- Complete classification of misère P-positions in `yamaWythoff c`. -/
theorem remark_yamaWythoff_miserePPosition_iff (c : ℕ) (p : ℕ × ℕ) :
    (yamaWythoff c).IsMiserePPosition (yamaWythoff_wellFounded_flip c) p ↔
      p ∈ yamaWythoffMiserePSet c := by
  rw [prop_misereP.{0, 0, 0}.1 (cor_yamaWythoff_isMisereAdmissible c) p]
  constructor
  · rintro (⟨hg0, hnf⟩ | ⟨hg1, _⟩)
    · exact (hnf (cor_yamaWythoff_finalPhase c (by omega))).elim
    · exact (remark_yamaWythoff_grundy_eq_one_iff c p).mp hg1
  · intro hp
    have hg1 := (remark_yamaWythoff_grundy_eq_one_iff c p).mpr hp
    exact .inr ⟨hg1, cor_yamaWythoff_finalPhase c (by omega)⟩

end YamaWythoffMisere

/-! ### 3. Triangular Nim with `c`-Wythoff twist and polygonal numbers -/

section TriangularWythoffDigraph

/-- Game digraph of **Triangular Nim with `c`-Wythoff twist** on `ℕ × ℕ`: Triangular Nim moves
together with `c`-Wythoff moves removing `i, j ≥ 1` tokens with `|i - j| ≤ c`. -/
def triangularWythoff (c : ℕ) : Digraph (ℕ × ℕ) where
  Adj p q :=
    (∃ i j : ℕ, 2 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 - i, p.2 + j)) ∨
    (∃ i j : ℕ, 2 ≤ i ∧ i ≤ p.2 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 + j, p.2 - i)) ∨
    (∃ i j : ℕ, 1 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ j ∧ j ≤ p.2 ∧
      i ≤ j + c ∧ j ≤ i + c ∧ q = (p.1 - i, p.2 - j))

/-- Definitional unfolding of `triangularWythoff`. -/
theorem triangularWythoff_def (c : ℕ) :
    triangularWythoff c =
      ⟨fun p q ↦
        (∃ i j : ℕ, 2 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 - i, p.2 + j)) ∨
        (∃ i j : ℕ, 2 ≤ i ∧ i ≤ p.2 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 + j, p.2 - i)) ∨
        (∃ i j : ℕ, 1 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ j ∧ j ≤ p.2 ∧
          i ≤ j + c ∧ j ≤ i + c ∧ q = (p.1 - i, p.2 - j))⟩ := by rfl

/-- Adjacency characterization for `triangularWythoff`. -/
@[simp]
theorem triangularWythoff_adj_iff {c : ℕ} {p q : ℕ × ℕ} :
    (triangularWythoff c).Adj p q ↔
      (∃ i j : ℕ, 2 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 - i, p.2 + j)) ∨
      (∃ i j : ℕ, 2 ≤ i ∧ i ≤ p.2 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 + j, p.2 - i)) ∨
      (∃ i j : ℕ, 1 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ j ∧ j ≤ p.2 ∧
        i ≤ j + c ∧ j ≤ i + c ∧ q = (p.1 - i, p.2 - j)) := by rfl

private lemma triangularWythoff_adj_swap {c : ℕ} {p q : ℕ × ℕ}
    (h : (triangularWythoff c).Adj p q) : (triangularWythoff c).Adj p.swap q.swap := by
  rcases triangularWythoff_adj_iff.mp h with
    ⟨i, j, hi2, hix, hj1, hji, rfl⟩ | ⟨i, j, hi2, hiy, hj1, hji, rfl⟩ |
      ⟨i, j, hi1, hix, hj1, hjy, hij, hji, rfl⟩
  · exact triangularWythoff_adj_iff.mpr (.inr (.inl ⟨i, j, hi2, hix, hj1, hji, rfl⟩))
  · exact triangularWythoff_adj_iff.mpr (.inl ⟨i, j, hi2, hiy, hj1, hji, rfl⟩)
  · exact triangularWythoff_adj_iff.mpr
      (.inr (.inr ⟨j, i, hj1, hjy, hi1, hix, hji, hij, rfl⟩))

/-- Coordinate swap `(x, y) ↦ (y, x)` as a digraph automorphism of `triangularWythoff c`. -/
def triangularWythoff_swapIso (c : ℕ) :
    (triangularWythoff c).Iso (triangularWythoff c) where
  toEquiv := Equiv.prodComm ℕ ℕ
  map_rel_iff' {p q} :=
    ⟨fun h ↦ Prod.swap_swap p ▸ Prod.swap_swap q ▸ triangularWythoff_adj_swap h,
      triangularWythoff_adj_swap⟩

/-- Evaluation of `triangularWythoff_swapIso`. -/
@[simp] theorem triangularWythoff_swapIso_apply (c : ℕ) (p : ℕ × ℕ) :
    triangularWythoff_swapIso c p = p.swap := by rfl

/-- Evaluation of `(triangularWythoff_swapIso c).symm`. -/
@[simp] theorem triangularWythoff_swapIso_symm_apply (c : ℕ) (p : ℕ × ℕ) :
    (triangularWythoff_swapIso c).symm p = p.swap := by rfl

/-- Every move in `triangularWythoff c` strictly decreases `p.1 + p.2`. -/
theorem add_lt_add_of_triangularWythoff_adj {c : ℕ} {p q : ℕ × ℕ}
    (h : (triangularWythoff c).Adj p q) : q.1 + q.2 < p.1 + p.2 := by
  rcases triangularWythoff_adj_iff.mp h with
    ⟨i, j, _, _, _, _, rfl⟩ | ⟨i, j, _, _, _, _, rfl⟩ | ⟨i, j, _, _, _, _, _, _, rfl⟩ <;> omega

/-- Reverse adjacency in `triangularWythoff c` is well-founded. -/
theorem triangularWythoff_wellFounded_flip (c : ℕ) :
    WellFounded (flip (triangularWythoff c).Adj) :=
  Digraph.wellFounded_flip_of_measure (f := fun p : ℕ × ℕ ↦ p.1 + p.2)
    add_lt_add_of_triangularWythoff_adj

/-- Every position in `triangularWythoff c` has finitely many options. -/
theorem triangularWythoff_isOutLocallyFinite (c : ℕ) :
    (triangularWythoff c).IsOutLocallyFinite := by
  rw [Digraph.isOutLocallyFinite_iff]; intro p
  refine ((Set.finite_le_nat (p.1 + p.2)).prod (Set.finite_le_nat (p.1 + p.2))).subset ?_
  intro q hq
  have hlt := add_lt_add_of_triangularWythoff_adj (Digraph.mem_outNeighborSet_iff.mp hq)
  change q.1 ≤ p.1 + p.2 ∧ q.2 ≤ p.1 + p.2; exact ⟨by omega, by omega⟩

/-- A position in `triangularWythoff c` is a sink iff it is `(0, 0)`, `(0, 1)`, or `(1, 0)`. -/
@[simp]
theorem triangularWythoff_isSink_iff {c : ℕ} {p : ℕ × ℕ} :
    (triangularWythoff c).IsSink p ↔ p = (0, 0) ∨ p = (0, 1) ∨ p = (1, 0) := by
  rw [Digraph.isSink_iff]; constructor
  · intro hs; rcases p with ⟨x, y⟩; by_contra hnot
    simp only [Prod.mk.injEq, not_or, not_and] at hnot
    rcases (by omega : 2 ≤ x ∨ 2 ≤ y ∨ (x = 1 ∧ y = 1)) with hx2 | hy2 | ⟨rfl, rfl⟩
    · exact hs (x - 2, y + 1)
        (triangularWythoff_adj_iff.mpr (.inl ⟨2, 1, le_rfl, hx2, le_rfl, by omega, rfl⟩))
    · exact hs (x + 1, y - 2)
        (triangularWythoff_adj_iff.mpr (.inr (.inl ⟨2, 1, le_rfl, hy2, le_rfl, by omega, rfl⟩)))
    · exact hs (0, 0) (triangularWythoff_adj_iff.mpr (.inr (.inr
        ⟨1, 1, le_rfl, le_rfl, le_rfl, le_rfl, by omega, by omega, rfl⟩)))
  · rintro (rfl | rfl | rfl) q hq <;>
      rcases triangularWythoff_adj_iff.mp hq with
        ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _⟩ <;> omega

end TriangularWythoffDigraph

section PolygonalAndTriangularWythoff

namespace Nat

/-- The `k`-th `s`-gonal (polygonal) number: `(s - 2) * (k * (k - 1) / 2) + k`. -/
@[expose] def polygonalNumber (s k : ℕ) : ℕ :=
  (s - 2) * (k * (k - 1) / 2) + k

@[simp]
theorem polygonalNumber_zero (s : ℕ) : polygonalNumber s 0 = 0 := rfl

end Nat

/-- Exact integer identity `2 * a_{[c], k} = (1 + c) k^2 + (1 - c) k` via
`Nat.polygonalNumber (c + 3) k`. -/
theorem polygonal_add_three_coe_mul_two (c k : ℕ) :
    (Nat.polygonalNumber (c + 3) k : ℤ) * 2 =
      (1 + (c : ℤ)) * (k : ℤ) ^ 2 + (1 - (c : ℤ)) * (k : ℤ) := by
  cases k with
  | zero => simp
  | succ m =>
    have hev : Even ((m + 1) * m) := by
      simpa [Nat.add_sub_cancel] using Nat.even_mul_pred_self (m + 1)
    have hdiv : 2 * ((m + 1) * m / 2) = (m + 1) * m := Nat.two_mul_div_two_of_even hev
    have hnat : Nat.polygonalNumber (c + 3) (m + 1) * 2 =
        (c + 1) * ((m + 1) * m) + 2 * (m + 1) := by
      unfold Nat.polygonalNumber
      have hsub : c + 3 - 2 = c + 1 := by omega
      rw [Nat.add_sub_cancel, hsub]
      calc ((c + 1) * ((m + 1) * m / 2) + (m + 1)) * 2
          = (c + 1) * (2 * ((m + 1) * m / 2)) + 2 * (m + 1) := by ring
        _ = (c + 1) * ((m + 1) * m) + 2 * (m + 1) := by rw [hdiv]
    have hz : (Nat.polygonalNumber (c + 3) (m + 1) : ℤ) * 2 =
        ((c : ℤ) + 1) * (((m : ℤ) + 1) * (m : ℤ)) + 2 * ((m : ℤ) + 1) := by
      exact_mod_cast hnat
    push_cast
    linarith

/-- Natural-number identity `2 * Nat.polygonalNumber (c + 3) k = (1 + c) * k ^ 2 + k - c * k`. -/
theorem polygonal_add_three_eq (c k : ℕ) :
    2 * Nat.polygonalNumber (c + 3) k = (1 + c) * k ^ 2 + k - c * k := by
  have hk2 : k ≤ k ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) k
  have hle : c * k ≤ (1 + c) * k ^ 2 + k := by
    rw [Nat.add_mul, Nat.one_mul]
    have := Nat.mul_le_mul_left c hk2
    omega
  have hz := polygonal_add_three_coe_mul_two c k
  zify [hle]; linarith

/-- Recurrence `a_{[c], k + 1} = a_{[c], k} + k * (c + 1) + 1` for `(c + 3)`-gonal numbers. -/
theorem polygonal_add_three_succ (c k : ℕ) :
    Nat.polygonalNumber (c + 3) (k + 1) =
      Nat.polygonalNumber (c + 3) k + (k * (c + 1) + 1) := by
  have h1 := polygonal_add_three_coe_mul_two c (k + 1)
  have h0 := polygonal_add_three_coe_mul_two c k
  zify; push_cast at h1; linarith

/-- Consecutive difference `a_{[c], k + 1} - a_{[c], k} = k * (c + 1) + 1`. -/
theorem polygonal_add_three_succ_sub (c k : ℕ) :
    Nat.polygonalNumber (c + 3) (k + 1) - Nat.polygonalNumber (c + 3) k = k * (c + 1) + 1 := by
  rw [polygonal_add_three_succ]; omega

/-- For every `c : ℕ`, `Nat.polygonalNumber (c + 3)` is strictly increasing. -/
theorem polygonal_add_three_strictMono (c : ℕ) : StrictMono (Nat.polygonalNumber (c + 3)) :=
  strictMono_nat_of_lt_succ fun k ↦ by rw [polygonal_add_three_succ]; omega

/-- Explicit initial values of `Nat.polygonalNumber (c + 3)` for `c = 0, 1, 2, 3` (`k ≤ 6`). -/
theorem polygonal_add_three_examples :
    ([0, 1, 2, 3, 4, 5, 6].map (Nat.polygonalNumber 3) = [0, 1, 3, 6, 10, 15, 21]) ∧
    ([0, 1, 2, 3, 4, 5, 6].map (Nat.polygonalNumber 4) = [0, 1, 4, 9, 16, 25, 36]) ∧
    ([0, 1, 2, 3, 4, 5, 6].map (Nat.polygonalNumber 5) = [0, 1, 5, 12, 22, 35, 51]) ∧
    ([0, 1, 2, 3, 4, 5, 6].map (Nat.polygonalNumber 6) = [0, 1, 6, 15, 28, 45, 66]) := by
  decide

/-- Normal-play P-position set for `triangularWythoff c`:
`{(0, 0)} ∪ {(a_k, a_{k+1}), (a_{k+1}, a_k) | k ≥ 0}` with `a_k = Nat.polygonalNumber (c + 3) k`. -/
def triangularWythoffPSet (c : ℕ) : Set (ℕ × ℕ) :=
  {p | p = (0, 0) ∨
    ∃ k : ℕ, p = (Nat.polygonalNumber (c + 3) k, Nat.polygonalNumber (c + 3) (k + 1)) ∨
      p = (Nat.polygonalNumber (c + 3) (k + 1), Nat.polygonalNumber (c + 3) k)}

/-- Definitional unfolding of `triangularWythoffPSet`. -/
theorem triangularWythoffPSet_def (c : ℕ) :
    triangularWythoffPSet c =
      {p | p = (0, 0) ∨
        ∃ k : ℕ, p = (Nat.polygonalNumber (c + 3) k, Nat.polygonalNumber (c + 3) (k + 1)) ∨
          p = (Nat.polygonalNumber (c + 3) (k + 1), Nat.polygonalNumber (c + 3) k)} := by rfl

/-- Membership characterization for `triangularWythoffPSet`. -/
@[simp]
theorem mem_triangularWythoffPSet_iff {c : ℕ} {p : ℕ × ℕ} :
    p ∈ triangularWythoffPSet c ↔
      p = (0, 0) ∨
        ∃ k : ℕ, p = (Nat.polygonalNumber (c + 3) k, Nat.polygonalNumber (c + 3) (k + 1)) ∨
          p = (Nat.polygonalNumber (c + 3) (k + 1), Nat.polygonalNumber (c + 3) k) := by rfl

private lemma swap_mem_triangularWythoffPSet_iff {c : ℕ} {p : ℕ × ℕ} :
    p.swap ∈ triangularWythoffPSet c ↔ p ∈ triangularWythoffPSet c := by
  simp only [mem_triangularWythoffPSet_iff, Prod.swap_eq_iff_eq_swap, Prod.swap_prod_mk]
  constructor <;> rintro (h | ⟨k, h | h⟩) <;>
    first | exact .inl h | exact .inr ⟨k, .inr h⟩ | exact .inr ⟨k, .inl h⟩

private lemma exists_polygonal_le_lt_succ (c x : ℕ) :
    ∃ k : ℕ, Nat.polygonalNumber (c + 3) k ≤ x ∧ x < Nat.polygonalNumber (c + 3) (k + 1) := by
  have hmono := polygonal_add_three_strictMono c
  have hx : x < Nat.polygonalNumber (c + 3) (x + 1) :=
    lt_of_lt_of_le (Nat.lt_succ_self x) (hmono.id_le (x + 1))
  let m := Nat.find (p := fun m ↦ x < Nat.polygonalNumber (c + 3) m) ⟨x + 1, hx⟩
  have hm_lt : x < Nat.polygonalNumber (c + 3) m :=
    Nat.find_spec (p := fun m ↦ x < Nat.polygonalNumber (c + 3) m) ⟨x + 1, hx⟩
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm0' : m = 0 := by omega
    rw [hm0', Nat.polygonalNumber_zero] at hm_lt; omega
  refine ⟨m - 1, ?_, by rwa [Nat.sub_add_cancel hm_pos]⟩
  by_contra hgt
  exact Nat.find_min (p := fun m ↦ x < Nat.polygonalNumber (c + 3) m) ⟨x + 1, hx⟩ (by omega)
    (lt_of_not_ge hgt)

private lemma tri_wythoff_left_impossible {a : ℕ → ℕ} (hmono : StrictMono a) {k ℓ i j : ℕ}
    (hi : 1 ≤ i) (hix : i ≤ a k) (hj : 1 ≤ j)
    (h : (a k - i, a (k + 1) + j) = (a ℓ, a (ℓ + 1)) ∨
      (a k - i, a (k + 1) + j) = (a (ℓ + 1), a ℓ)) : False := by
  rcases h with h | h <;> obtain ⟨h1, h2⟩ := Prod.mk.inj h
  · have := hmono.lt_iff_lt.mp (by omega : a ℓ < a k)
    have := hmono.lt_iff_lt.mp (by omega : a (k + 1) < a (ℓ + 1)); omega
  · have := hmono.lt_iff_lt.mp (by omega : a (ℓ + 1) < a k)
    have := hmono.lt_iff_lt.mp (by omega : a (k + 1) < a ℓ); omega

private lemma tri_wythoff_right_impossible {a : ℕ → ℕ} (hmono : StrictMono a) {k ℓ i j : ℕ}
    (hj : 1 ≤ j) (hji : j < i) (hiy : i ≤ a (k + 1))
    (h : (a k + j, a (k + 1) - i) = (a ℓ, a (ℓ + 1)) ∨
      (a k + j, a (k + 1) - i) = (a (ℓ + 1), a ℓ)) : False := by
  rcases h with h | h <;> obtain ⟨h1, h2⟩ := Prod.mk.inj h
  · have := hmono.lt_iff_lt.mp (by omega : a k < a ℓ)
    have := hmono.lt_iff_lt.mp (by omega : a (ℓ + 1) < a (k + 1)); omega
  · have := hmono.lt_iff_lt.mp (by omega : a k < a (ℓ + 1))
    have := hmono.lt_iff_lt.mp (by omega : a ℓ < a (k + 1))
    have hlk : ℓ = k := by omega
    subst hlk; omega

private lemma triangularWythoffPSet_stable_pair {c k : ℕ} {q : ℕ × ℕ}
    (hadj : (triangularWythoff c).Adj
      (Nat.polygonalNumber (c + 3) k, Nat.polygonalNumber (c + 3) (k + 1)) q) :
    q ∉ triangularWythoffPSet c := by
  intro hq; have hmono := polygonal_add_three_strictMono c
  have hd_k := polygonal_add_three_succ c k
  rcases triangularWythoff_adj_iff.mp hadj with
    ⟨i, j, hi2, hix, hj1, hji, rfl⟩ | ⟨i, j, hi2, hiy, hj1, hji, rfl⟩ |
      ⟨i, j, hi1, hix, hj1, hjy, hij, hji, rfl⟩
  · rcases mem_triangularWythoffPSet_iff.mp hq with h | ⟨ℓ, h⟩
    · simp only [Prod.mk.injEq] at h; omega
    · exact tri_wythoff_left_impossible hmono (by omega) hix hj1 h
  · rcases mem_triangularWythoffPSet_iff.mp hq with h | ⟨ℓ, h⟩
    · simp only [Prod.mk.injEq] at h; omega
    · exact tri_wythoff_right_impossible hmono hj1 hji hiy h
  · rcases mem_triangularWythoffPSet_iff.mp hq with h | ⟨ℓ, h | h⟩ <;>
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
    · have hk1 : 1 ≤ k := by
        by_contra hk0; have : k = 0 := by omega
        subst this; simp at hix; omega
      have : c + 2 ≤ k * (c + 1) + 1 := by nlinarith
      omega
    · have hℓk : ℓ < k := hmono.lt_iff_lt.mp (by omega)
      have hd_ℓ := polygonal_add_three_succ c ℓ
      have hmul : (ℓ + 1) * (c + 1) ≤ k * (c + 1) := Nat.mul_le_mul_right (c + 1) hℓk
      rw [Nat.succ_mul] at hmul; omega
    · have hk1 : 1 ≤ k := by
        by_contra hk0; have : k = 0 := by omega
        subst this; simp at hix; omega
      have hℓ_le := hmono (Nat.lt_add_one ℓ)
      have : c + 2 ≤ k * (c + 1) + 1 := by nlinarith
      omega

private lemma triangularWythoffPSet_stable {c : ℕ} :
    ∀ ⦃p q : ℕ × ℕ⦄, p ∈ triangularWythoffPSet c → (triangularWythoff c).Adj p q →
      q ∉ triangularWythoffPSet c := by
  intro p q hp hadj hq
  rcases mem_triangularWythoffPSet_iff.mp hp with rfl | ⟨k, rfl | rfl⟩
  · exact triangularWythoff_isSink_iff.mpr (.inl rfl) q hadj
  · exact triangularWythoffPSet_stable_pair hadj hq
  · exact triangularWythoffPSet_stable_pair (triangularWythoff_adj_swap hadj)
      (swap_mem_triangularWythoffPSet_iff.mpr hq)

private lemma triangularWythoffPSet_dom_le {c x y : ℕ} (hxy : x ≤ y)
    (hnot : (x, y) ∉ triangularWythoffPSet c) :
    ∃ q : ℕ × ℕ, (triangularWythoff c).Adj (x, y) q ∧ q ∈ triangularWythoffPSet c := by
  rw [mem_triangularWythoffPSet_iff] at hnot; push Not at hnot
  rcases hnot with ⟨hne00, hne_seq⟩
  by_cases hxeq : x = y
  · subst hxeq; have hx1 : 1 ≤ x := Nat.pos_of_ne_zero fun h ↦ hne00 (by subst h; rfl)
    exact ⟨(0, 0), triangularWythoff_adj_iff.mpr (.inr (.inr
      ⟨x, x, hx1, le_rfl, hx1, le_rfl, by omega, by omega, by simp⟩)), by simp⟩
  have hlt : x < y := lt_of_le_of_ne hxy hxeq
  obtain ⟨k, hak_le, hx_lt⟩ := exists_polygonal_le_lt_succ c x
  by_cases hsum : Nat.polygonalNumber (c + 3) k + Nat.polygonalNumber (c + 3) (k + 1) < x + y
  · refine ⟨(Nat.polygonalNumber (c + 3) (k + 1), Nat.polygonalNumber (c + 3) k),
      triangularWythoff_adj_iff.mpr (.inr (.inl
        ⟨y - Nat.polygonalNumber (c + 3) k, Nat.polygonalNumber (c + 3) (k + 1) - x,
          by omega, by omega, by omega, by omega, by ext <;> omega⟩)),
      mem_triangularWythoffPSet_iff.mpr (.inr ⟨k, .inr rfl⟩)⟩
  have hsum_le : x + y ≤ Nat.polygonalNumber (c + 3) k + Nat.polygonalNumber (c + 3) (k + 1) :=
    not_lt.mp hsum
  have hd_k := polygonal_add_three_succ c k
  have hdiff_lt : y - x < k * (c + 1) + 1 := by
    by_contra hge; exact (hne_seq k).1 (Prod.ext (by omega) (by omega))
  have hk_pos : 1 ≤ k := by
    by_contra hk0; have : k = 0 := by omega
    subst this; simp only [zero_mul, zero_add] at hdiff_lt; omega
  let ℓ := (y - x - 1) / (c + 1)
  have hℓ_lo : ℓ * (c + 1) ≤ y - x - 1 := Nat.div_mul_le_self (y - x - 1) (c + 1)
  have hℓ_hi : y - x - 1 < ℓ * (c + 1) + (c + 1) :=
    Nat.lt_div_mul_add (a := y - x - 1) (by omega : 0 < c + 1)
  have hℓk : ℓ < k := Nat.lt_of_mul_lt_mul_right (by omega : ℓ * (c + 1) < k * (c + 1))
  have hmono := polygonal_add_three_strictMono c
  have haℓ1_le_ak := hmono.monotone hℓk
  have haℓ_lt_ak : Nat.polygonalNumber (c + 3) ℓ < Nat.polygonalNumber (c + 3) k :=
    lt_of_lt_of_le (hmono (Nat.lt_add_one ℓ)) haℓ1_le_ak
  have hd_ℓ := polygonal_add_three_succ c ℓ
  refine ⟨(Nat.polygonalNumber (c + 3) ℓ, Nat.polygonalNumber (c + 3) (ℓ + 1)),
    triangularWythoff_adj_iff.mpr (.inr (.inr
      ⟨x - Nat.polygonalNumber (c + 3) ℓ, y - Nat.polygonalNumber (c + 3) (ℓ + 1),
        by omega, by omega, by omega, by omega, by omega, by omega, by ext <;> omega⟩)),
    mem_triangularWythoffPSet_iff.mpr (.inr ⟨ℓ, .inl rfl⟩)⟩

private lemma triangularWythoffPSet_dom {c : ℕ} :
    ∀ p : ℕ × ℕ, p ∉ triangularWythoffPSet c →
      ∃ q : ℕ × ℕ, (triangularWythoff c).Adj p q ∧ q ∈ triangularWythoffPSet c := by
  intro p hp; rcases le_or_gt p.1 p.2 with hle | hlt
  · exact triangularWythoffPSet_dom_le hle hp
  · obtain ⟨q, hadj, hq⟩ := triangularWythoffPSet_dom_le hlt.le
      (fun h ↦ hp (swap_mem_triangularWythoffPSet_iff.mp h))
    exact ⟨q.swap, Prod.swap_swap p ▸ triangularWythoff_adj_swap hadj,
      swap_mem_triangularWythoffPSet_iff.mpr hq⟩

/-- Normal-play P-position characterization for Triangular Nim with `c`-Wythoff twist: `p` is a
P-position iff `p ∈ triangularWythoffPSet c`. -/
theorem thm_triangularWythoff (c : ℕ) (p : ℕ × ℕ) :
    (triangularWythoff c).IsPPosition (triangularWythoff_wellFounded_flip c) p ↔
      p ∈ triangularWythoffPSet c :=
  Digraph.isPPosition_iff_of_kernel (triangularWythoff_wellFounded_flip c)
    triangularWythoffPSet_stable triangularWythoffPSet_dom p

/-- Ordered (`x ≤ y`) characterization of normal-play P-positions for `triangularWythoff c`. -/
theorem thm_triangularWythoff_le (c : ℕ) {x y : ℕ} (hxy : x ≤ y) :
    (triangularWythoff c).IsPPosition (triangularWythoff_wellFounded_flip c) (x, y) ↔
      (x, y) = (0, 0) ∨
        ∃ k : ℕ, (x, y) = (Nat.polygonalNumber (c + 3) k, Nat.polygonalNumber (c + 3) (k + 1)) := by
  rw [thm_triangularWythoff, mem_triangularWythoffPSet_iff]
  have hmono := polygonal_add_three_strictMono c; constructor
  · rintro (h | ⟨k, h | h⟩)
    · exact .inl h
    · exact .inr ⟨k, h⟩
    · have hlt := hmono (Nat.lt_add_one k); simp only [Prod.mk.injEq] at h; omega
  · rintro (h | ⟨k, h⟩)
    · exact .inl h
    · exact .inr ⟨k, .inl h⟩

end PolygonalAndTriangularWythoff

/-! ### 4. Bounded Grundy evaluator and concrete checks for the final remark -/

section TriangularWythoffGrundyEval

/-- Computable list of all legal options of `p` in `triangularWythoff c`. -/
def triangularWythoffOptions (c : ℕ) (p : ℕ × ℕ) : List (ℕ × ℕ) :=
  ((List.range (p.1 + 1)).filter (2 ≤ ·)).flatMap (fun i ↦
    ((List.range i).filter (1 ≤ ·)).map fun j ↦ (p.1 - i, p.2 + j)) ++
  ((List.range (p.2 + 1)).filter (2 ≤ ·)).flatMap (fun i ↦
    ((List.range i).filter (1 ≤ ·)).map fun j ↦ (p.1 + j, p.2 - i)) ++
  ((List.range (p.1 + 1)).filter (1 ≤ ·)).flatMap fun i ↦
    ((List.range (p.2 + 1)).filter fun j ↦
      1 ≤ j ∧ i ≤ j + c ∧ j ≤ i + c).map fun j ↦ (p.1 - i, p.2 - j)

/-- Definitional unfolding of `triangularWythoffOptions`. -/
theorem triangularWythoffOptions_def (c : ℕ) (p : ℕ × ℕ) :
    triangularWythoffOptions c p =
      ((List.range (p.1 + 1)).filter (2 ≤ ·)).flatMap (fun i ↦
        ((List.range i).filter (1 ≤ ·)).map fun j ↦ (p.1 - i, p.2 + j)) ++
      ((List.range (p.2 + 1)).filter (2 ≤ ·)).flatMap (fun i ↦
        ((List.range i).filter (1 ≤ ·)).map fun j ↦ (p.1 + j, p.2 - i)) ++
      ((List.range (p.1 + 1)).filter (1 ≤ ·)).flatMap fun i ↦
        ((List.range (p.2 + 1)).filter fun j ↦
          1 ≤ j ∧ i ≤ j + c ∧ j ≤ i + c).map fun j ↦ (p.1 - i, p.2 - j) := by rfl

/-- `q` appears in `triangularWythoffOptions c p` iff `(triangularWythoff c).Adj p q`. -/
@[simp]
theorem mem_triangularWythoffOptions_iff {c : ℕ} {p q : ℕ × ℕ} :
    q ∈ triangularWythoffOptions c p ↔ (triangularWythoff c).Adj p q := by
  simp only [triangularWythoffOptions, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_filter, List.mem_range, decide_eq_true_eq, triangularWythoff_adj_iff]
  constructor
  · rintro ((⟨i, ⟨hip, hi2⟩, j, ⟨hji, hj1⟩, rfl⟩ | ⟨i, ⟨hip, hi2⟩, j, ⟨hji, hj1⟩, rfl⟩) |
      ⟨i, ⟨hip, hi1⟩, j, ⟨hjp, hj1, hij, hji⟩, rfl⟩)
    · exact .inl ⟨i, j, hi2, by omega, hj1, hji, rfl⟩
    · exact .inr (.inl ⟨i, j, hi2, by omega, hj1, hji, rfl⟩)
    · exact .inr (.inr ⟨i, j, hi1, by omega, hj1, by omega, hij, hji, rfl⟩)
  · rintro (⟨i, j, hi2, hip, hj1, hji, rfl⟩ | ⟨i, j, hi2, hip, hj1, hji, rfl⟩ |
      ⟨i, j, hi1, hip, hj1, hjp, hij, hji, rfl⟩)
    · exact .inl (.inl ⟨i, ⟨by omega, hi2⟩, j, ⟨hji, hj1⟩, rfl⟩)
    · exact .inl (.inr ⟨i, ⟨by omega, hi2⟩, j, ⟨hji, hj1⟩, rfl⟩)
    · exact .inr ⟨i, ⟨by omega, hi1⟩, j, ⟨by omega, hj1, hij, hji⟩, rfl⟩

/-- Bounded scan computing the minimum excluded natural number starting from `n`. -/
def listMexFrom (l : List ℕ) (n : ℕ) : ℕ → ℕ
  | 0 => n
  | fuel + 1 => if n ∈ l then listMexFrom l (n + 1) fuel else n

/-- Computable minimum excluded natural number of a list `l : List ℕ`. -/
def listMex (l : List ℕ) : ℕ := listMexFrom l 0 (l.length + 1)

/-- Definitional unfolding of `listMex`. -/
theorem listMex_def (l : List ℕ) : listMex l = listMexFrom l 0 (l.length + 1) := by rfl

private lemma listMexFrom_eq {l : List ℕ} {m n fuel : ℕ} (hm : m ∉ l)
    (hmin : ∀ b < m, b ∈ l) (hnm : n ≤ m) (hbound : m < n + fuel) :
    listMexFrom l n fuel = m := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    rw [listMexFrom]; rcases eq_or_lt_of_le hnm with rfl | hlt
    · simp [hm]
    · simp only [hmin n hlt, ↓reduceIte]; exact ih hlt (by omega)

/-- `listMex l` equals `l.toFinset.mex`. -/
theorem listMex_eq_finset_mex (l : List ℕ) : listMex l = l.toFinset.mex := by
  have hle : l.toFinset.mex ≤ l.length :=
    le_trans (Finset.mex_le_card l.toFinset) (List.toFinset_card_le l)
  exact listMexFrom_eq (by simpa using Finset.mex_notMem l.toFinset)
    (fun b hb ↦ by simpa using Finset.of_lt_mex hb) (Nat.zero_le _) (by omega)

/-- One anti-diagonal row `[g(0, s), g(1, s - 1), ..., g(s, 0)]` built from rows `0..s - 1`. -/
def triGrundyRow (c : ℕ) (prev : List (List ℕ)) (s : ℕ) : List ℕ :=
  (List.range (s + 1)).map fun x ↦
    listMex <| (triangularWythoffOptions c (x, s - x)).map fun q ↦
      (prev.getD (q.1 + q.2) []).getD q.1 0

/-- Recursive DP table of `triangularWythoff c` Grundy values for `p.1 + p.2 ≤ N`. -/
def triGrundyTable (c : ℕ) : ℕ → List (List ℕ)
  | 0 => [triGrundyRow c [] 0]
  | N + 1 =>
    let prev := triGrundyTable c N
    prev ++ [triGrundyRow c prev (N + 1)]

/-- Bounded recursive Grundy evaluator for `triangularWythoff c` when `p.1 + p.2 ≤ N`. -/
def triGrundyEval (c N : ℕ) (p : ℕ × ℕ) : ℕ :=
  ((triGrundyTable c N).getD (p.1 + p.2) []).getD p.1 0

/-- Definitional unfolding of `triGrundyEval`. -/
theorem triGrundyEval_def (c N : ℕ) (p : ℕ × ℕ) :
    triGrundyEval c N p = ((triGrundyTable c N).getD (p.1 + p.2) []).getD p.1 0 := by rfl

private lemma triGrundyTable_length (c N : ℕ) : (triGrundyTable c N).length = N + 1 := by
  induction N with
  | zero => rfl
  | succ N ih => simp [triGrundyTable, ih]

private lemma list_getD_append_left {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp [List.getD, List.getElem?_append_left hi]

private lemma list_getD_append_right {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : l₁.length ≤ i) : (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  simp [List.getD, List.getElem?_append_right hi]

private lemma listMex_eq_grundy_of_map {c : ℕ} {p : ℕ × ℕ} {f : ℕ × ℕ → ℕ}
    (hf : ∀ q, (triangularWythoff c).Adj p q →
      f q = (triangularWythoff c).grundy (triangularWythoff_wellFounded_flip c)
        (triangularWythoff_isOutLocallyFinite c) q) :
    listMex ((triangularWythoffOptions c p).map f) =
      (triangularWythoff c).grundy (triangularWythoff_wellFounded_flip c)
        (triangularWythoff_isOutLocallyFinite c) p := by
  rw [listMex_eq_finset_mex]; symm
  refine Digraph.grundy_eq_iff.mpr ⟨fun q hq ↦ ?_, fun b hb ↦ ?_⟩
  · intro heq; apply Finset.mex_notMem ((triangularWythoffOptions c p).map f).toFinset
    rw [List.mem_toFinset, List.mem_map]
    exact ⟨q, mem_triangularWythoffOptions_iff.mpr hq, by rw [hf q hq, heq]⟩
  · have hbmem := Finset.of_lt_mex hb; rw [List.mem_toFinset, List.mem_map] at hbmem
    obtain ⟨q, hqopt, hfq⟩ := hbmem; have hq := mem_triangularWythoffOptions_iff.mp hqopt
    exact ⟨q, hq, by rw [← hf q hq, hfq]⟩

private lemma triGrundyTable_getD (c N s x : ℕ) (hs : s ≤ N) (hx : x ≤ s) :
    ((triGrundyTable c N).getD s []).getD x 0 =
      (triangularWythoff c).grundy (triangularWythoff_wellFounded_flip c)
        (triangularWythoff_isOutLocallyFinite c) (x, s - x) := by
  induction N generalizing s x with
  | zero =>
    have hs0 : s = 0 := by omega
    have hx0 : x = 0 := by omega
    subst hs0 hx0
    rw [Digraph.grundy_eq_zero_of_isSink (triangularWythoff_isSink_iff.mpr (.inl rfl))]
    simp [triGrundyTable, triGrundyRow, triangularWythoffOptions, listMex, listMexFrom]
  | succ N ih =>
    rw [triGrundyTable]; rcases le_or_gt s N with hsN | hsN
    · rw [list_getD_append_left _ _ [] (by rw [triGrundyTable_length]; omega)]
      exact ih s x hsN hx
    · have hs_eq : s = N + 1 := by omega
      subst hs_eq
      rw [list_getD_append_right _ _ [] (by rw [triGrundyTable_length]),
        triGrundyTable_length, Nat.sub_self]
      change (triGrundyRow c (triGrundyTable c N) (N + 1)).getD x 0 = _
      simp only [triGrundyRow, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (by omega : x < N + 1 + 1), Option.map_some, Option.getD_some]
      refine listMex_eq_grundy_of_map fun q hq ↦ ?_
      have hlt := add_lt_add_of_triangularWythoff_adj hq
      have hqsum : q.1 + q.2 ≤ N := by dsimp only at hlt; omega
      have hrec := ih (q.1 + q.2) q.1 hqsum (Nat.le_add_right _ _)
      rwa [show (q.1, q.1 + q.2 - q.1) = q from Prod.ext rfl (by omega)] at hrec

/-- Exact agreement of `triGrundyEval c N p` with `(triangularWythoff c).grundy` for all
positions `p` with `p.1 + p.2 ≤ N`. -/
theorem triGrundyEval_eq_grundy (c N : ℕ) {p : ℕ × ℕ} (hp : p.1 + p.2 ≤ N) :
    triGrundyEval c N p =
      (triangularWythoff c).grundy (triangularWythoff_wellFounded_flip c)
        (triangularWythoff_isOutLocallyFinite c) p := by
  rw [triGrundyEval_def]
  have h := triGrundyTable_getD c N (p.1 + p.2) p.1 hp (Nat.le_add_right _ _)
  rwa [show (p.1, p.1 + p.2 - p.1) = p from Prod.ext rfl (by omega)] at h

/-- Concrete Grundy-value checks for Section 4's final remark: `(1, 1)`, `(0, 2)`, `(2, 3)`, and
`(3, 7)` have Grundy value `1` for `c = 0`, while `(5, 8)` has Grundy value `4` for `c = 1`. -/
theorem remark_triangularWythoff_concrete :
    (triangularWythoff 0).grundy (triangularWythoff_wellFounded_flip 0)
      (triangularWythoff_isOutLocallyFinite 0) (1, 1) = 1 ∧
    (triangularWythoff 0).grundy (triangularWythoff_wellFounded_flip 0)
      (triangularWythoff_isOutLocallyFinite 0) (0, 2) = 1 ∧
    (triangularWythoff 0).grundy (triangularWythoff_wellFounded_flip 0)
      (triangularWythoff_isOutLocallyFinite 0) (2, 3) = 1 ∧
    (triangularWythoff 0).grundy (triangularWythoff_wellFounded_flip 0)
      (triangularWythoff_isOutLocallyFinite 0) (3, 7) = 1 ∧
    (triangularWythoff 1).grundy (triangularWythoff_wellFounded_flip 1)
      (triangularWythoff_isOutLocallyFinite 1) (5, 8) = 4 := by
  rw [← triGrundyEval_eq_grundy 0 10 (by omega : 1 + 1 ≤ 10),
      ← triGrundyEval_eq_grundy 0 10 (by omega : 0 + 2 ≤ 10),
      ← triGrundyEval_eq_grundy 0 10 (by omega : 2 + 3 ≤ 10),
      ← triGrundyEval_eq_grundy 0 10 (by omega : 3 + 7 ≤ 10),
      ← triGrundyEval_eq_grundy 1 13 (by omega : 5 + 8 ≤ 13)]
  decide

end TriangularWythoffGrundyEval

end Papers.arxiv_2310_06610
