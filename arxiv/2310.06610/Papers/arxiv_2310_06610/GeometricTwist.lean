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
# Triangular Nim with Geometric and Sub-Geometric Twists

This module formalizes Section 5 (`Geometric Progression`, `main.tex`
lines 346–413) of *On variations of Yama Nim and Triangular Nim* (`arXiv:2310.06610`) under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2310_06610.triangularGeometric`,
  `Papers.arxiv_2310_06610.triangularSubGeometric`: game digraphs on `ℕ × ℕ` with well-founded
  reverse moves, out-local finiteness, and coordinate-swap automorphisms.
- `Papers.arxiv_2310_06610.geomPSet`, `Papers.arxiv_2310_06610.thm_triangularGeometric`:
  normal-play P-position characterization of `triangularGeometric d` for `d ≥ 2`.
- `Papers.arxiv_2310_06610.subGeomSeq`, `Papers.arxiv_2310_06610.subGeomPSet`,
  `Papers.arxiv_2310_06610.thm_triangularSubGeometric`: normal-play P-position characterization
  of `triangularSubGeometric d` for `d ≥ 2`, plus the `d = 2` Mersenne examples.
- `Papers.arxiv_2310_06610.triangularGeometricLiteral`,
  `Papers.arxiv_2310_06610.triangularSubGeometricLiteral`: literal `2 -> d` typo disproofs at
  `d = 3` (`(1, 1)` and `(1, 3)`).

## Formalization Notes

- Definition (`main.tex:350-352`): literally prints `i ≤ 2j - 2`, `j ≤ 2i - 2` and `i ≤ 2j - 1`,
  `j ≤ 2i - 1` instead of `i ≤ dj - 2`, `j ≤ di - 2` and `i ≤ dj - 1`, `j ≤ di - 1`. At `d = 3`,
  the literal games fail (`triangularGeometricLiteral_one_one_disproof` at `(1, 1)` and
  `triangularSubGeometricLiteral_one_three_disproof` at `(1, 3)`).
- Minor proof prose typos (`main.tex:370, 379, 383, 398`): `y - x < 1` vacuity when `d = 2, x = 1`,
  lower-bound typo for `dj - 2 - i`, `ℓ = 1` for `ℓ = 0` at `(2, 3)`, `dj - 2 - i` for `dj - i`,
  and `c^{k-1}`/`c^k` for `d^{k-1}`/`d^k`.
-/

public section

namespace Papers.arxiv_2310_06610

open Function Set

/-! ### 1. Geometric and sub-geometric Triangular Nim digraphs -/

section GameDigraphs

private def triangularTwist (c d : ℕ) : Digraph (ℕ × ℕ) where
  Adj p q :=
    (∃ i j, 2 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 - i, p.2 + j)) ∨
    (∃ i j, 2 ≤ i ∧ i ≤ p.2 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 + j, p.2 - i)) ∨
    (∃ i j, 1 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ j ∧ j ≤ p.2 ∧ i + c ≤ d * j ∧ j + c ≤ d * i ∧
      q = (p.1 - i, p.2 - j))

private lemma triangularTwist_add_lt {c d : ℕ} {p q : ℕ × ℕ}
    (h : (triangularTwist c d).Adj p q) : q.1 + q.2 < p.1 + p.2 := by
  rcases h with ⟨i, j, _, hi, _, hj, rfl⟩ | ⟨i, j, _, hi, _, hj, rfl⟩ |
    ⟨i, j, hi1, hi2, hj1, hj2, _, _, rfl⟩ <;> omega

private lemma triangularTwist_wellFounded_flip (c d : ℕ) :
    WellFounded (flip (triangularTwist c d).Adj) :=
  Digraph.wellFounded_flip_of_measure (f := fun p : ℕ × ℕ ↦ p.1 + p.2) triangularTwist_add_lt

private lemma triangularTwist_isOutLocallyFinite (c d : ℕ) :
    (triangularTwist c d).IsOutLocallyFinite := by
  rw [Digraph.isOutLocallyFinite_iff]; intro p
  refine ((Set.finite_le_nat (p.1 + p.2)).prod (Set.finite_le_nat (p.1 + p.2))).subset ?_
  intro q hq
  have hlt := triangularTwist_add_lt (Digraph.mem_outNeighborSet_iff.mp hq)
  change q.1 ≤ p.1 + p.2 ∧ q.2 ≤ p.1 + p.2; exact ⟨by omega, by omega⟩

private lemma triangularTwist_adj_swap {c d : ℕ} {p q : ℕ × ℕ}
    (h : (triangularTwist c d).Adj p q) : (triangularTwist c d).Adj p.swap q.swap := by
  rcases h with ⟨i, j, hi2, hix, hj1, hji, rfl⟩ | ⟨i, j, hi2, hiy, hj1, hji, rfl⟩ |
      ⟨i, j, hi1, hix, hj1, hjy, hij, hji, rfl⟩
  · exact .inr (.inl ⟨i, j, hi2, hix, hj1, hji, rfl⟩)
  · exact .inl ⟨i, j, hi2, hiy, hj1, hji, rfl⟩
  · exact .inr (.inr ⟨j, i, hj1, hjy, hi1, hix, hji, hij, rfl⟩)

private lemma triangularTwist_isSink_zero_le_one {c d y : ℕ} (hy : y ≤ 1) :
    (triangularTwist c d).IsSink (0, y) :=
  Digraph.isSink_iff.mpr fun _ hq ↦ by
    rcases hq with ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;> omega

private lemma twist_dom_hi_le_dj {d x y ak aℓ aℓ1 c : ℤ} (hd : 2 ≤ d) (hak : ak ≤ x)
    (hdiff_lo : aℓ1 - aℓ ≤ y - x) (hgap : c ≤ (d - 1) * (ak - aℓ)) :
    (x - aℓ) + c ≤ d * (y - aℓ1) := by
  have h1 : 0 ≤ (d - 1) * (x - ak) := mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ d * ((y - x) - (aℓ1 - aℓ)) := mul_nonneg (by omega) (by omega)
  have hid : d * (y - aℓ1) - (x - aℓ) =
      (d - 1) * (ak - aℓ) + (d - 1) * (x - ak) + d * ((y - x) - (aℓ1 - aℓ)) := by ring
  linarith

private lemma twist_dom_hj_le_di {d x y ak ak1 aℓ aℓ1 c : ℤ}
    (hdiff : d * (ak - aℓ) = ak1 - aℓ1) (hgap : c ≤ d * (x - ak) + (ak1 - y)) :
    (y - aℓ1) + c ≤ d * (x - aℓ) := by
  have hid : d * (x - aℓ) - (y - aℓ1) =
      d * (x - ak) + (ak1 - y) + (d * (ak - aℓ) - (ak1 - aℓ1)) := by ring
  linarith

/-- Triangular Nim with `d`-geometric twist on `ℕ × ℕ`: Triangular Nim moves plus both-heap
removals `(i, j)` with `i ≥ 1`, `j ≥ 1`, `i + 2 ≤ d * j`, and `j + 2 ≤ d * i`. -/
def triangularGeometric (d : ℕ) : Digraph (ℕ × ℕ) := triangularTwist 2 d

/-- Definitional unfolding of `triangularGeometric`. -/
theorem triangularGeometric_def (d : ℕ) :
    triangularGeometric d =
      ⟨fun p q ↦
        (∃ i j, 2 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 - i, p.2 + j)) ∨
        (∃ i j, 2 ≤ i ∧ i ≤ p.2 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 + j, p.2 - i)) ∨
        (∃ i j, 1 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ j ∧ j ≤ p.2 ∧ i + 2 ≤ d * j ∧ j + 2 ≤ d * i ∧
          q = (p.1 - i, p.2 - j))⟩ := by rfl

/-- Adjacency characterization for `triangularGeometric`. -/
@[simp]
theorem triangularGeometric_adj_iff (d : ℕ) (p q : ℕ × ℕ) :
    (triangularGeometric d).Adj p q ↔
      (∃ i j, 2 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 - i, p.2 + j)) ∨
      (∃ i j, 2 ≤ i ∧ i ≤ p.2 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 + j, p.2 - i)) ∨
      (∃ i j, 1 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ j ∧ j ≤ p.2 ∧ i + 2 ≤ d * j ∧ j + 2 ≤ d * i ∧
        q = (p.1 - i, p.2 - j)) := by rfl

/-- When `d ≥ 2` and `j ≥ 1`, `i + 2 ≤ d * j` is equivalent to `i ≤ d * j - 2`. -/
theorem triangularGeometric_both_sub_iff {d i j : ℕ} (hd : 2 ≤ d) (hj : 1 ≤ j) :
    i + 2 ≤ d * j ↔ i ≤ d * j - 2 := by have := Nat.mul_le_mul hd hj; omega

/-- Every legal move in `triangularGeometric d` strictly decreases `p.1 + p.2`. -/
theorem add_lt_add_of_triangularGeometric_adj {d : ℕ} {p q : ℕ × ℕ}
    (h : (triangularGeometric d).Adj p q) : q.1 + q.2 < p.1 + p.2 := triangularTwist_add_lt h

/-- Reverse adjacency in `triangularGeometric d` is well-founded. -/
theorem triangularGeometric_wellFounded_flip (d : ℕ) :
    WellFounded (flip (triangularGeometric d).Adj) := triangularTwist_wellFounded_flip 2 d

/-- Every position in `triangularGeometric d` has finitely many options. -/
theorem triangularGeometric_isOutLocallyFinite (d : ℕ) :
    (triangularGeometric d).IsOutLocallyFinite := triangularTwist_isOutLocallyFinite 2 d

/-- Coordinate swap `(x, y) ↦ (y, x)` as a digraph automorphism of `triangularGeometric d`. -/
def triangularGeometricSwapIso (d : ℕ) :
    (triangularGeometric d).Iso (triangularGeometric d) where
  toEquiv := Equiv.prodComm ℕ ℕ
  map_rel_iff' {p q} :=
    ⟨fun h ↦ Prod.swap_swap p ▸ Prod.swap_swap q ▸ triangularTwist_adj_swap h,
      triangularTwist_adj_swap⟩

/-- Evaluation of `triangularGeometricSwapIso` on a pair `p`. -/
@[simp] theorem triangularGeometricSwapIso_apply (d : ℕ) (p : ℕ × ℕ) :
    triangularGeometricSwapIso d p = p.swap := by rfl

/-- Evaluation of `(triangularGeometricSwapIso d).symm` on a pair `p`. -/
@[simp] theorem triangularGeometricSwapIso_symm_apply (d : ℕ) (p : ℕ × ℕ) :
    (triangularGeometricSwapIso d).symm p = p.swap := by rfl

/-- Symmetry of normal-play P-positions under coordinate swap in `triangularGeometric d`. -/
theorem triangularGeometric_isPPosition_swap_iff (d : ℕ) (p : ℕ × ℕ) :
    (triangularGeometric d).IsPPosition (triangularGeometric_wellFounded_flip d) p.swap ↔
      (triangularGeometric d).IsPPosition (triangularGeometric_wellFounded_flip d) p := by
  simpa using (triangularGeometricSwapIso d).isPPosition_iff _ _ p

/-- Triangular Nim with `d`-sub-geometric twist on `ℕ × ℕ`: Triangular Nim moves plus both-heap
removals `(i, j)` with `i ≥ 1`, `j ≥ 1`, `i + 1 ≤ d * j`, and `j + 1 ≤ d * i`. -/
def triangularSubGeometric (d : ℕ) : Digraph (ℕ × ℕ) := triangularTwist 1 d

/-- Definitional unfolding of `triangularSubGeometric`. -/
theorem triangularSubGeometric_def (d : ℕ) :
    triangularSubGeometric d =
      ⟨fun p q ↦
        (∃ i j, 2 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 - i, p.2 + j)) ∨
        (∃ i j, 2 ≤ i ∧ i ≤ p.2 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 + j, p.2 - i)) ∨
        (∃ i j, 1 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ j ∧ j ≤ p.2 ∧ i + 1 ≤ d * j ∧ j + 1 ≤ d * i ∧
          q = (p.1 - i, p.2 - j))⟩ := by rfl

/-- Adjacency characterization for `triangularSubGeometric`. -/
@[simp]
theorem triangularSubGeometric_adj_iff (d : ℕ) (p q : ℕ × ℕ) :
    (triangularSubGeometric d).Adj p q ↔
      (∃ i j, 2 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 - i, p.2 + j)) ∨
      (∃ i j, 2 ≤ i ∧ i ≤ p.2 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 + j, p.2 - i)) ∨
      (∃ i j, 1 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ j ∧ j ≤ p.2 ∧ i + 1 ≤ d * j ∧ j + 1 ≤ d * i ∧
        q = (p.1 - i, p.2 - j)) := by rfl

/-- When `d ≥ 1` and `j ≥ 1`, `i + 1 ≤ d * j` is equivalent to `i ≤ d * j - 1`. -/
theorem triangularSubGeometric_both_sub_iff {d i j : ℕ} (hd : 1 ≤ d) (hj : 1 ≤ j) :
    i + 1 ≤ d * j ↔ i ≤ d * j - 1 := by have := Nat.mul_le_mul hd hj; omega

/-- Every legal move in `triangularSubGeometric d` strictly decreases `p.1 + p.2`. -/
theorem add_lt_add_of_triangularSubGeometric_adj {d : ℕ} {p q : ℕ × ℕ}
    (h : (triangularSubGeometric d).Adj p q) : q.1 + q.2 < p.1 + p.2 := triangularTwist_add_lt h

/-- Reverse adjacency in `triangularSubGeometric d` is well-founded. -/
theorem triangularSubGeometric_wellFounded_flip (d : ℕ) :
    WellFounded (flip (triangularSubGeometric d).Adj) := triangularTwist_wellFounded_flip 1 d

/-- Every position in `triangularSubGeometric d` has finitely many options. -/
theorem triangularSubGeometric_isOutLocallyFinite (d : ℕ) :
    (triangularSubGeometric d).IsOutLocallyFinite := triangularTwist_isOutLocallyFinite 1 d

/-- Coordinate swap `(x, y) ↦ (y, x)` as a digraph automorphism of `triangularSubGeometric d`. -/
def triangularSubGeometricSwapIso (d : ℕ) :
    (triangularSubGeometric d).Iso (triangularSubGeometric d) where
  toEquiv := Equiv.prodComm ℕ ℕ
  map_rel_iff' {p q} :=
    ⟨fun h ↦ Prod.swap_swap p ▸ Prod.swap_swap q ▸ triangularTwist_adj_swap h,
      triangularTwist_adj_swap⟩

/-- Evaluation of `triangularSubGeometricSwapIso` on a pair `p`. -/
@[simp] theorem triangularSubGeometricSwapIso_apply (d : ℕ) (p : ℕ × ℕ) :
    triangularSubGeometricSwapIso d p = p.swap := by rfl

/-- Evaluation of `(triangularSubGeometricSwapIso d).symm` on a pair `p`. -/
@[simp] theorem triangularSubGeometricSwapIso_symm_apply (d : ℕ) (p : ℕ × ℕ) :
    (triangularSubGeometricSwapIso d).symm p = p.swap := by rfl

/-- Symmetry of normal-play P-positions under coordinate swap in `triangularSubGeometric d`. -/
theorem triangularSubGeometric_isPPosition_swap_iff (d : ℕ) (p : ℕ × ℕ) :
    (triangularSubGeometric d).IsPPosition (triangularSubGeometric_wellFounded_flip d) p.swap ↔
      (triangularSubGeometric d).IsPPosition (triangularSubGeometric_wellFounded_flip d) p := by
  simpa using (triangularSubGeometricSwapIso d).isPPosition_iff _ _ p

end GameDigraphs

/-! ### 2. P-positions of Triangular Nim with `d`-geometric twist -/

section GeometricTwistTheorem

/-- Candidate P-position set for Triangular Nim with `d`-geometric twist: `(0, 0)`, `(0, 1)`,
`(1, 0)`, additionally `(1, 1)` when `d = 2`, and `(d^k, d^(k+1))`, `(d^(k+1), d^k)`. -/
def geomPSet (d : ℕ) : Set (ℕ × ℕ) :=
  {p | p = (0, 0) ∨ p = (0, 1) ∨ p = (1, 0) ∨ (d = 2 ∧ p = (1, 1)) ∨
    ∃ k : ℕ, p = (d ^ k, d ^ (k + 1)) ∨ p = (d ^ (k + 1), d ^ k)}

/-- Definitional unfolding of `geomPSet`. -/
theorem geomPSet_def (d : ℕ) :
    geomPSet d =
      {p | p = (0, 0) ∨ p = (0, 1) ∨ p = (1, 0) ∨ (d = 2 ∧ p = (1, 1)) ∨
        ∃ k : ℕ, p = (d ^ k, d ^ (k + 1)) ∨ p = (d ^ (k + 1), d ^ k)} := by rfl

/-- Membership characterization for `geomPSet`. -/
@[simp]
theorem mem_geomPSet_iff (d : ℕ) (p : ℕ × ℕ) :
    p ∈ geomPSet d ↔
      p = (0, 0) ∨ p = (0, 1) ∨ p = (1, 0) ∨ (d = 2 ∧ p = (1, 1)) ∨
        ∃ k : ℕ, p = (d ^ k, d ^ (k + 1)) ∨ p = (d ^ (k + 1), d ^ k) := by rfl

/-- Explicit P-position set membership for `geomPSet 2`. -/
theorem mem_geomPSet_two_iff (p : ℕ × ℕ) :
    p ∈ geomPSet 2 ↔
      p = (0, 0) ∨ p = (0, 1) ∨ p = (1, 0) ∨ p = (1, 1) ∨
        ∃ k : ℕ, p = (2 ^ k, 2 ^ (k + 1)) ∨ p = (2 ^ (k + 1), 2 ^ k) := by
  simp [mem_geomPSet_iff]

/-- Explicit P-position set membership for `geomPSet d` when `d > 2`. -/
theorem mem_geomPSet_of_gt_two {d : ℕ} (hd : 2 < d) (p : ℕ × ℕ) :
    p ∈ geomPSet d ↔
      p = (0, 0) ∨ p = (0, 1) ∨ p = (1, 0) ∨
        ∃ k : ℕ, p = (d ^ k, d ^ (k + 1)) ∨ p = (d ^ (k + 1), d ^ k) := by
  simp [mem_geomPSet_iff, show d ≠ 2 by omega]

private lemma swap_mem_geomPSet_of_mem {d : ℕ} {p : ℕ × ℕ} (h : p ∈ geomPSet d) :
    p.swap ∈ geomPSet d := by
  rcases (mem_geomPSet_iff d p).mp h with rfl | rfl | rfl | ⟨rfl, rfl⟩ | ⟨k, rfl | rfl⟩ <;>
    first | (simp; done) |
      exact (mem_geomPSet_iff d _).mpr (.inr (.inr (.inr (.inr ⟨k, .inr rfl⟩)))) |
      exact (mem_geomPSet_iff d _).mpr (.inr (.inr (.inr (.inr ⟨k, .inl rfl⟩))))

/-- Symmetry of `geomPSet d` under coordinate swap. -/
theorem swap_mem_geomPSet_iff (d : ℕ) (p : ℕ × ℕ) : p.swap ∈ geomPSet d ↔ p ∈ geomPSet d :=
  ⟨fun h ↦ by simpa using swap_mem_geomPSet_of_mem h, swap_mem_geomPSet_of_mem⟩

private lemma pow_strictMono {d : ℕ} (hd : 2 ≤ d) : StrictMono (fun k : ℕ ↦ d ^ k) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    have : 1 ≤ d ^ k := Nat.one_le_pow k d (by omega); rw [pow_succ]; nlinarith

private lemma exists_pow_le_lt_pow_succ {d : ℕ} (hd : 2 ≤ d) :
    ∀ {m : ℕ}, 1 ≤ m → ∃ k : ℕ, d ^ k ≤ m ∧ m < d ^ (k + 1)
  | m, hm => by
    by_cases hmd : m < d
    · exact ⟨0, by simpa using hm, by simpa using hmd⟩
    · have hm' : 1 ≤ m / d := Nat.div_pos (not_lt.mp hmd) (by omega)
      have hlt : m / d < m := Nat.div_lt_self hm (by omega)
      obtain ⟨k, hk1, hk2⟩ := exists_pow_le_lt_pow_succ hd hm'
      refine ⟨k + 1, ?_, ?_⟩
      · rw [pow_succ']; exact le_trans (Nat.mul_le_mul_left d hk1) (Nat.mul_div_le m d)
      · rw [pow_succ']
        have : m < d * (m / d + 1) := by
          linarith [Nat.lt_div_mul_add (a := m) (by omega : 0 < d), Nat.mul_comm d (m / d + 1)]
        exact lt_of_lt_of_le this (Nat.mul_le_mul_left d hk2)

private lemma tri_left_impossible {a : ℕ → ℕ} (hmono : StrictMono a) {k ℓ i j : ℕ}
    (hi : 1 ≤ i) (hix : i ≤ a k) (hj : 1 ≤ j)
    (h : (a k - i, a (k + 1) + j) = (a ℓ, a (ℓ + 1)) ∨
      (a k - i, a (k + 1) + j) = (a (ℓ + 1), a ℓ)) : False := by
  rcases h with h | h <;> obtain ⟨h1, h2⟩ := Prod.mk.inj h
  · have := hmono.lt_iff_lt.mp (by omega : a ℓ < a k)
    have := hmono.lt_iff_lt.mp (by omega : a (k + 1) < a (ℓ + 1)); omega
  · have := hmono.lt_iff_lt.mp (by omega : a (ℓ + 1) < a k)
    have := hmono.lt_iff_lt.mp (by omega : a (k + 1) < a ℓ); omega

private lemma tri_right_impossible {a : ℕ → ℕ} (hmono : StrictMono a) {k ℓ i j : ℕ}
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

private lemma mem_geomPSet_of_two_le {d : ℕ} {q : ℕ × ℕ} (h2 : 2 ≤ q.1 ∨ 2 ≤ q.2)
    (hq : q ∈ geomPSet d) : ∃ ℓ : ℕ, q = (d ^ ℓ, d ^ (ℓ + 1)) ∨ q = (d ^ (ℓ + 1), d ^ ℓ) := by
  rcases (mem_geomPSet_iff d q).mp hq with rfl | rfl | rfl | ⟨_, rfl⟩ | h <;> simp_all

private lemma isSink_triangularGeometric_one_one : (triangularGeometric 2).IsSink (1, 1) :=
  Digraph.isSink_iff.mpr fun _ hq ↦ by
    rcases (triangularGeometric_adj_iff 2 (1, 1) _).mp hq with
      ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, _⟩ <;> omega

private lemma geomPSet_internal_stability_pow {d k : ℕ} (hd : 2 ≤ d) {q : ℕ × ℕ}
    (hadj : (triangularGeometric d).Adj (d ^ k, d ^ (k + 1)) q) : q ∉ geomPSet d := by
  intro hq; have hmono := pow_strictMono hd
  have hdk1 : 1 ≤ d ^ k := Nat.one_le_pow k d (by omega)
  have hdk_lt : d ^ k < d ^ (k + 1) := hmono (Nat.lt_succ_self k)
  rcases (triangularGeometric_adj_iff d (d ^ k, d ^ (k + 1)) q).mp hadj with
    ⟨i, j, hi2, hix, hj1, hji, rfl⟩ | ⟨i, j, hi2, hiy, hj1, hji, rfl⟩ |
      ⟨i, j, hi1, hix, hj1, hjy, hij, hji, rfl⟩
  · exact tri_left_impossible hmono (by omega) hix hj1
      (mem_geomPSet_of_two_le (.inr (by omega)) hq).choose_spec
  · exact tri_right_impossible hmono hj1 hji hiy
      (mem_geomPSet_of_two_le (.inl (by omega)) hq).choose_spec
  · have hj_le : j + 2 ≤ d ^ (k + 1) := by
      have : d * i ≤ d * d ^ k := Nat.mul_le_mul_left d hix; rw [← pow_succ'] at this; omega
    obtain ⟨ℓ, h | h⟩ := mem_geomPSet_of_two_le (.inr (by omega)) hq <;>
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
    · have hleℓ : d ^ ℓ ≤ d ^ k := hmono.monotone (hmono.lt_iff_lt.mp (by omega)).le
      rw [show i = d ^ k - d ^ ℓ by omega, show j = d ^ (k + 1) - d ^ (ℓ + 1) by omega,
        Nat.mul_sub_left_distrib, ← pow_succ', ← pow_succ'] at hji
      omega
    · have hℓk : ℓ + 1 < k := hmono.lt_iff_lt.mp (by omega)
      have hleℓ : d ^ (ℓ + 1) ≤ d ^ k := hmono.monotone hℓk.le
      have hle_big : d ^ (ℓ + 1 + 1) ≤ d ^ (k + 1) := hmono.monotone (by omega)
      have hlt_pow : d ^ ℓ < d ^ (ℓ + 1 + 1) := hmono (by omega)
      rw [show i = d ^ k - d ^ (ℓ + 1) by omega, show j = d ^ (k + 1) - d ^ ℓ by omega,
        Nat.mul_sub_left_distrib, ← pow_succ', ← pow_succ'] at hji
      omega

private lemma geomPSet_internal_stability {d : ℕ} (hd : 2 ≤ d) :
    ∀ ⦃p q : ℕ × ℕ⦄, p ∈ geomPSet d → (triangularGeometric d).Adj p q → q ∉ geomPSet d := by
  intro p q hp hadj hq
  rcases (mem_geomPSet_iff d p).mp hp with rfl | rfl | rfl | ⟨rfl, rfl⟩ | ⟨k, rfl | rfl⟩ <;> first
    | exact triangularTwist_isSink_zero_le_one (by omega) q hadj
    | exact triangularTwist_isSink_zero_le_one (by omega) q.swap (triangularTwist_adj_swap hadj)
    | exact isSink_triangularGeometric_one_one q hadj
    | exact geomPSet_internal_stability_pow hd hadj hq
    | exact geomPSet_internal_stability_pow hd (triangularTwist_adj_swap hadj)
        ((swap_mem_geomPSet_iff d q).mpr hq)

private lemma geomPSet_external_domination_le {d x y : ℕ} (hd : 2 ≤ d) (hxy : x ≤ y)
    (hnot : (x, y) ∉ geomPSet d) :
    ∃ q : ℕ × ℕ, (triangularGeometric d).Adj (x, y) q ∧ q ∈ geomPSet d := by
  have hm := (mem_geomPSet_iff d (x, y)).not.mp hnot; push Not at hm
  rcases hm with ⟨hne00, hne01, hne10, hne11, hne_pow⟩
  by_cases hxeq : x = y
  · subst hxeq; have hx1 : 1 ≤ x := Nat.pos_of_ne_zero fun h ↦ hne00 (by subst h; rfl)
    have hx_ge : 2 ≤ x ∨ 2 < d := by
      by_contra hcon; push Not at hcon; exact hne11 (by omega) (Prod.ext (by omega) (by omega))
    refine ⟨(0, 0), (triangularGeometric_adj_iff d (x, x) (0, 0)).mpr
      (.inr (.inr ⟨x, x, hx1, le_rfl, hx1, le_rfl, ?_, ?_, by simp⟩)), by simp⟩ <;>
      · rcases hx_ge with _ | _ <;> nlinarith
  have hxlt : x < y := lt_of_le_of_ne hxy hxeq
  by_cases hx0 : x = 0
  · subst hx0; have hy2 : 2 ≤ y := by by_contra h; exact hne01 (Prod.ext rfl (by omega))
    exact ⟨(1, 0), (triangularGeometric_adj_iff d (0, y) (1, 0)).mpr
      (.inr (.inl ⟨y, 1, hy2, le_rfl, le_rfl, by omega, by simp⟩)), by simp⟩
  have hx1 : 1 ≤ x := Nat.pos_of_ne_zero hx0
  obtain ⟨k, hdk_le, hx_lt_dk1⟩ := exists_pow_le_lt_pow_succ hd hx1
  by_cases hsum : d ^ k + d ^ (k + 1) < x + y
  · exact ⟨(d ^ (k + 1), d ^ k), (triangularGeometric_adj_iff d (x, y) _).mpr
      (.inr (.inl ⟨y - d ^ k, d ^ (k + 1) - x, by omega, by omega, by omega, by omega,
        by ext <;> omega⟩)), (mem_geomPSet_iff d _).mpr (.inr (.inr (.inr (.inr ⟨k, .inr rfl⟩))))⟩
  have hsum_le : x + y ≤ d ^ k + d ^ (k + 1) := not_lt.mp hsum
  by_cases hdiff : y - x < d - 1
  · have hxy1 : x ≤ y - 1 := by omega
    have hdx : x + 2 ≤ d * x ∧ x + d ≤ d * x + 1 := by
      rcases (by omega : 2 < d ∨ 2 ≤ x) with _ | _ <;> constructor <;> nlinarith
    have := Nat.mul_le_mul_left d hxy1
    exact ⟨(0, 1), (triangularGeometric_adj_iff d (x, y) (0, 1)).mpr (.inr (.inr
      ⟨x, y - 1, hx1, le_rfl, by omega, by omega, by omega, by omega, by ext <;> omega⟩)),
      by simp⟩
  have hdiff_ge : d - 1 ≤ y - x := not_lt.mp hdiff
  obtain ⟨ℓ, hℓ1, _⟩ := exists_pow_le_lt_pow_succ hd (Nat.div_pos hdiff_ge (by omega))
  have hdiff_lo : d ^ ℓ * (d - 1) ≤ y - x :=
    le_trans (Nat.mul_le_mul_right (d - 1) hℓ1) (Nat.div_mul_le_self (y - x) (d - 1))
  have hy_le : y ≤ d ^ (k + 1) := by omega
  have hℓk : ℓ < k := by
    have hdk_diff : y - x < d ^ k * (d - 1) := by
      have : d ^ k * (d - 1) + d ^ k = d ^ (k + 1) := by zify [show 1 ≤ d by omega]; ring
      by_contra h0; exact (hne_pow k).1 (Prod.ext (by omega) (by omega))
    by_contra hge
    have := Nat.mul_le_mul_right (d - 1) ((pow_strictMono hd).monotone (not_lt.mp hge)); omega
  have hdk_ge_dℓ : d ^ ℓ ≤ d ^ k := (pow_strictMono hd).monotone hℓk.le
  by_cases h23 : d = 2 ∧ k = 1 ∧ ℓ = 0
  · rcases h23 with ⟨rfl, rfl, rfl⟩
    have h24 : (x, y) ≠ (2, 4) := (hne_pow 1).1
    simp only [pow_one, show (2 : ℕ) ^ 2 = 4 from rfl] at hdk_le hx_lt_dk1 hsum_le
    obtain ⟨rfl, rfl⟩ : x = 2 ∧ y = 3 := by omega
    exact ⟨(0, 1), (triangularGeometric_adj_iff 2 (2, 3) (0, 1)).mpr
      (.inr (.inr ⟨2, 2, by omega, by omega, by omega, by omega, by omega, by omega, rfl⟩)),
      by simp⟩
  by_cases hα0β1 : x - d ^ k = 0 ∧ d ^ (k + 1) - y = 1
  · rcases hα0β1 with ⟨hα0, hβ1⟩
    have hdk1_ge3 : 3 ≤ d ^ (k + 1) := by omega
    refine ⟨(0, 1), (triangularGeometric_adj_iff d (x, y) (0, 1)).mpr (.inr (.inr
      ⟨d ^ k, d ^ (k + 1) - 2, Nat.one_le_pow k d (by omega), by omega, by omega, by omega,
        ?_, ?_, by ext <;> omega⟩)), by simp⟩
    · have hpow_prod : d * (d ^ (k + 1) - 2) + 2 * d = d ^ (k + 2) := by
        zify [show 2 ≤ d ^ (k + 1) by omega]; rw [pow_succ']; ring
      have hpow2 : d ^ (k + 2) = d * d * d ^ k := by ring
      have hdk1 : 1 ≤ d ^ k := Nat.one_le_pow k d (by omega)
      have hbound : d ^ k + 2 + 2 * d ≤ d ^ (k + 2) := by
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simp only [pow_zero] at hdk1_ge3 ⊢; nlinarith
        · have : d ≤ d ^ k := by simpa using (pow_strictMono hd).monotone hkpos
          have : 4 * d ^ k ≤ d * d * d ^ k := Nat.mul_le_mul_right _ (by nlinarith)
          omega
      omega
    · rw [← pow_succ']; omega
  refine ⟨(d ^ ℓ, d ^ (ℓ + 1)), (triangularGeometric_adj_iff d (x, y) _).mpr ?_,
      (mem_geomPSet_iff d _).mpr (.inr (.inr (.inr (.inr ⟨ℓ, .inl rfl⟩))))⟩
  have hdk_ge_dℓ1 : d ^ (ℓ + 1) ≤ d ^ k := (pow_strictMono hd).monotone hℓk
  have hi_le_dj : (x - d ^ ℓ) + 2 ≤ d * (y - d ^ (ℓ + 1)) := by
    have hge2 : 2 ≤ (d - 1) * (d ^ k - d ^ ℓ) := by
      rcases eq_or_lt_of_le hd with rfl | hd3
      · by_contra hlt2; rcases Nat.eq_zero_or_pos ℓ with rfl | hℓpos
        · have hk1' : k = 1 := by
            by_contra hk2; have := (pow_strictMono (le_refl 2)).monotone (by omega : 2 ≤ k); omega
          exact h23 ⟨rfl, hk1', rfl⟩
        · have : 2 ≤ 2 ^ ℓ := by simpa using (pow_strictMono (le_refl 2)).monotone hℓpos
          have : 2 ^ ℓ * 2 ≤ 2 ^ k := by
            simpa [pow_succ] using (pow_strictMono (le_refl 2)).monotone (Nat.succ_le_of_lt hℓk)
          omega
      · exact le_trans (by omega : 2 ≤ d - 1)
          (Nat.le_mul_of_pos_right _ (by have := (pow_strictMono hd) hℓk; omega))
    have hdkx : (d : ℤ) ^ k ≤ x := by exact_mod_cast hdk_le
    zify [hxy, hdk_ge_dℓ, show d ^ (ℓ + 1) ≤ y by omega, show d ^ ℓ ≤ x by omega,
      show 1 ≤ d by omega] at hdiff_lo hge2 ⊢
    exact twist_dom_hi_le_dj (by omega) hdkx
      (by linarith [show (d : ℤ) ^ ℓ * (d - 1) = d ^ (ℓ + 1) - d ^ ℓ by ring]) hge2
  have hj_le_di : (y - d ^ (ℓ + 1)) + 2 ≤ d * (x - d ^ ℓ) := by
    have hge2 : 2 ≤ d * (x - d ^ k) + (d ^ (k + 1) - y) := by
      by_cases hα : x - d ^ k = 0
      · have : 0 < (x - d ^ k) + (d ^ (k + 1) - y) := by
          by_contra h0; exact (hne_pow k).1 (Prod.ext (by omega) (by omega))
        by_contra hlt2; exact hα0β1 ⟨hα, by omega⟩
      · exact le_trans hd (le_trans (Nat.le_mul_of_pos_right d (by omega)) (Nat.le_add_right _ _))
    zify [hdk_le, hy_le, hdk_ge_dℓ, show d ^ (ℓ + 1) ≤ y by omega,
      show d ^ ℓ ≤ x by omega] at hge2 ⊢
    exact twist_dom_hj_le_di (by ring) hge2
  exact .inr (.inr ⟨x - d ^ ℓ, y - d ^ (ℓ + 1), by omega, by omega, by omega, by omega,
    hi_le_dj, hj_le_di, by ext <;> omega⟩)

private lemma geomPSet_external_domination {d : ℕ} (hd : 2 ≤ d) :
    ∀ p : ℕ × ℕ, p ∉ geomPSet d →
      ∃ q : ℕ × ℕ, (triangularGeometric d).Adj p q ∧ q ∈ geomPSet d := by
  intro p hp; rcases le_or_gt p.1 p.2 with hle | hlt
  · exact geomPSet_external_domination_le hd hle hp
  · obtain ⟨q, hadj, hq⟩ :=
      geomPSet_external_domination_le hd hlt.le (fun h ↦ hp ((swap_mem_geomPSet_iff d p).mp h))
    exact ⟨q.swap, Prod.swap_swap p ▸ triangularTwist_adj_swap hadj,
      (swap_mem_geomPSet_iff d q).mpr hq⟩

/-- Characterization of normal-play P-positions in Triangular Nim with `d`-geometric twist for
all `d ≥ 2`. -/
theorem thm_triangularGeometric {d : ℕ} (hd : 2 ≤ d) (p : ℕ × ℕ) :
    (triangularGeometric d).IsPPosition (triangularGeometric_wellFounded_flip d) p ↔
      p ∈ geomPSet d :=
  Digraph.isPPosition_iff_of_kernel (triangularGeometric_wellFounded_flip d)
    (geomPSet_internal_stability hd) (geomPSet_external_domination hd) p

/-- Ordered-pair (`x ≤ y`) form of the P-position characterization for `triangularGeometric d`. -/
theorem thm_triangularGeometric_le {d : ℕ} (hd : 2 ≤ d) {x y : ℕ} (hxy : x ≤ y) :
    (triangularGeometric d).IsPPosition (triangularGeometric_wellFounded_flip d) (x, y) ↔
      (x, y) = (0, 0) ∨ (x, y) = (0, 1) ∨ (d = 2 ∧ (x, y) = (1, 1)) ∨
        ∃ k : ℕ, (x, y) = (d ^ k, d ^ (k + 1)) := by
  rw [thm_triangularGeometric hd, mem_geomPSet_iff]; constructor
  · rintro (h | h | h | h | ⟨k, h | h⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · simp only [Prod.mk.injEq] at h; omega
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr ⟨k, h⟩))
    · have hlt : d ^ k < d ^ (k + 1) := pow_strictMono hd (Nat.lt_succ_self k)
      simp only [Prod.mk.injEq] at h; omega
  · rintro (h | h | h | ⟨k, h⟩)
    all_goals first | (simp [h]; done) | exact .inr (.inr (.inr (.inr ⟨k, .inl h⟩)))

end GeometricTwistTheorem

/-! ### 3. P-positions of Triangular Nim with `d`-sub-geometric twist -/

section SubGeometricTwistTheorem

/-- The `k`-th sub-geometric sequence value `∑ i ∈ Finset.range k, d ^ i`. -/
def subGeomSeq (d k : ℕ) : ℕ := ∑ i ∈ Finset.range k, d ^ i

/-- Definitional unfolding of `subGeomSeq`. -/
theorem subGeomSeq_def (d k : ℕ) : subGeomSeq d k = ∑ i ∈ Finset.range k, d ^ i := by rfl

/-- Base value `subGeomSeq d 0 = 0`. -/
@[simp] theorem subGeomSeq_zero (d : ℕ) : subGeomSeq d 0 = 0 := by rfl

/-- Base value `subGeomSeq d 1 = 1`. -/
@[simp] theorem subGeomSeq_one (d : ℕ) : subGeomSeq d 1 = 1 := by simp [subGeomSeq]

/-- Step recurrence `subGeomSeq d (k + 1) = subGeomSeq d k + d ^ k`. -/
theorem subGeomSeq_succ (d k : ℕ) : subGeomSeq d (k + 1) = subGeomSeq d k + d ^ k := by
  rw [subGeomSeq_def, Finset.sum_range_succ, ← subGeomSeq_def]

/-- Evaluation `subGeomSeq d 2 = d + 1`. -/
@[simp]
theorem subGeomSeq_two (d : ℕ) : subGeomSeq d 2 = d + 1 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, subGeomSeq_succ, subGeomSeq_one, pow_one, Nat.add_comm]

/-- Horner recurrence `subGeomSeq d (k + 1) = 1 + d * subGeomSeq d k`. -/
theorem subGeomSeq_succ_mul (d k : ℕ) : subGeomSeq d (k + 1) = 1 + d * subGeomSeq d k := by
  induction k with
  | zero => simp
  | succ k ih =>
    conv_lhs => rw [subGeomSeq_succ, ih]
    rw [subGeomSeq_succ d k, Nat.mul_add, pow_succ']; ring

/-- Multiplicative closed form `(d - 1) * subGeomSeq d k = d ^ k - 1`. -/
theorem mul_subGeomSeq (d k : ℕ) : (d - 1) * subGeomSeq d k = d ^ k - 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · cases k <;> simp [subGeomSeq]
  · induction k with
    | zero => simp
    | succ k ih =>
      have h1 : 1 ≤ d ^ k := Nat.one_le_pow k d hd
      rw [subGeomSeq_succ, Nat.mul_add, ih]
      zify [hd, h1, show 1 ≤ d ^ (k + 1) from Nat.one_le_pow (k + 1) d hd]; rw [pow_succ']; ring

/-- At `d = 2`, `subGeomSeq 2 k` equals the `k`-th Mersenne number `2 ^ k - 1`. -/
theorem subGeomSeq_two_eq (k : ℕ) : subGeomSeq 2 k = 2 ^ k - 1 := by
  simpa using mul_subGeomSeq 2 k

/-- For `d ≥ 2`, `subGeomSeq d` is strictly increasing. -/
theorem subGeomSeq_strictMono {d : ℕ} (hd : 2 ≤ d) : StrictMono (subGeomSeq d) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    have : 1 ≤ d ^ k := Nat.one_le_pow k d (by omega); rw [subGeomSeq_succ]; omega

/-- Candidate P-position set for Triangular Nim with `d`-sub-geometric twist. -/
def subGeomPSet (d : ℕ) : Set (ℕ × ℕ) :=
  {p | p = (0, 0) ∨ p = (0, 1) ∨ p = (1, 0) ∨
    ∃ k ≥ 1, p = (subGeomSeq d k, subGeomSeq d (k + 1)) ∨
      p = (subGeomSeq d (k + 1), subGeomSeq d k)}

/-- Definitional unfolding of `subGeomPSet`. -/
theorem subGeomPSet_def (d : ℕ) :
    subGeomPSet d =
      {p | p = (0, 0) ∨ p = (0, 1) ∨ p = (1, 0) ∨
        ∃ k ≥ 1, p = (subGeomSeq d k, subGeomSeq d (k + 1)) ∨
          p = (subGeomSeq d (k + 1), subGeomSeq d k)} := by rfl

/-- Membership characterization for `subGeomPSet`. -/
@[simp]
theorem mem_subGeomPSet_iff (d : ℕ) (p : ℕ × ℕ) :
    p ∈ subGeomPSet d ↔
      p = (0, 0) ∨ p = (0, 1) ∨ p = (1, 0) ∨
        ∃ k ≥ 1, p = (subGeomSeq d k, subGeomSeq d (k + 1)) ∨
          p = (subGeomSeq d (k + 1), subGeomSeq d k) := by rfl

private lemma swap_mem_subGeomPSet_of_mem {d : ℕ} {p : ℕ × ℕ} (h : p ∈ subGeomPSet d) :
    p.swap ∈ subGeomPSet d := by
  rcases (mem_subGeomPSet_iff d p).mp h with rfl | rfl | rfl | ⟨k, hk, rfl | rfl⟩ <;>
    first | (simp; done) |
      exact (mem_subGeomPSet_iff d _).mpr (.inr (.inr (.inr ⟨k, hk, .inr rfl⟩))) |
      exact (mem_subGeomPSet_iff d _).mpr (.inr (.inr (.inr ⟨k, hk, .inl rfl⟩)))

/-- Symmetry of `subGeomPSet d` under coordinate swap. -/
theorem swap_mem_subGeomPSet_iff (d : ℕ) (p : ℕ × ℕ) :
    p.swap ∈ subGeomPSet d ↔ p ∈ subGeomPSet d :=
  ⟨fun h ↦ by simpa using swap_mem_subGeomPSet_of_mem h, swap_mem_subGeomPSet_of_mem⟩

private lemma exists_subGeomSeq_le_lt_succ {d : ℕ} (hd : 2 ≤ d) :
    ∀ {m : ℕ}, 1 ≤ m → ∃ k : ℕ, 1 ≤ k ∧ subGeomSeq d k ≤ m ∧ m < subGeomSeq d (k + 1)
  | m, hm => by
    by_cases hmd : m < d + 1
    · exact ⟨1, le_rfl, by simpa using hm, by simpa using hmd⟩
    · have hm' : 1 ≤ (m - 1) / d := Nat.div_pos (by omega) (by omega)
      have hlt : (m - 1) / d < m := lt_of_le_of_lt (Nat.div_le_self (m - 1) d) (by omega)
      obtain ⟨k, hk1, hlo, hhi⟩ := exists_subGeomSeq_le_lt_succ hd hm'
      refine ⟨k + 1, by omega, ?_, ?_⟩
      · rw [subGeomSeq_succ_mul]; have := Nat.mul_le_mul_left d hlo
        have := Nat.mul_div_le (m - 1) d; omega
      · rw [subGeomSeq_succ_mul]
        have hrem : m - 1 < d * ((m - 1) / d + 1) := by
          linarith [Nat.lt_div_mul_add (a := m - 1) (by omega : 0 < d),
            Nat.mul_comm d ((m - 1) / d + 1)]
        have hhi' : (m - 1) / d + 1 ≤ subGeomSeq d (k + 1) := hhi
        have := Nat.mul_le_mul_left d hhi'; omega

private lemma mem_subGeomPSet_of_two_le {d : ℕ} {q : ℕ × ℕ} (h2 : 2 ≤ q.1 ∨ 2 ≤ q.2)
    (hq : q ∈ subGeomPSet d) :
    ∃ ℓ ≥ 1, q = (subGeomSeq d ℓ, subGeomSeq d (ℓ + 1)) ∨
      q = (subGeomSeq d (ℓ + 1), subGeomSeq d ℓ) := by
  rcases (mem_subGeomPSet_iff d q).mp hq with rfl | rfl | rfl | h <;> simp_all

private lemma subGeomPSet_internal_stability_seq {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) {q : ℕ × ℕ}
    (hadj : (triangularSubGeometric d).Adj (subGeomSeq d k, subGeomSeq d (k + 1)) q) :
    q ∉ subGeomPSet d := by
  intro hq; have hmono := subGeomSeq_strictMono hd
  have hak1 : 1 ≤ subGeomSeq d k := by simpa using hmono.monotone hk
  have hak_lt : subGeomSeq d k < subGeomSeq d (k + 1) := hmono (Nat.lt_succ_self k)
  have hak1_ge3 : 3 ≤ subGeomSeq d (k + 1) := by
    have := hmono.monotone (by omega : 2 ≤ k + 1); rw [subGeomSeq_two] at this; omega
  rcases (triangularSubGeometric_adj_iff d (subGeomSeq d k, subGeomSeq d (k + 1)) q).mp hadj with
    ⟨i, j, hi2, hix, hj1, hji, rfl⟩ | ⟨i, j, hi2, hiy, hj1, hji, rfl⟩ |
      ⟨i, j, hi1, hix, hj1, hjy, hij, hji, rfl⟩
  · exact tri_left_impossible hmono (by omega) hix hj1
      (mem_subGeomPSet_of_two_le (.inr (by omega)) hq).choose_spec.2
  · exact tri_right_impossible hmono hj1 hji hiy
      (mem_subGeomPSet_of_two_le (.inl (by omega)) hq).choose_spec.2
  · have hj_le : j + 2 ≤ subGeomSeq d (k + 1) := by
      have hdi_le : d * i ≤ d * subGeomSeq d k := Nat.mul_le_mul_left d hix
      rw [subGeomSeq_succ_mul]; omega
    obtain ⟨ℓ, _, h | h⟩ := mem_subGeomPSet_of_two_le (.inr (by omega)) hq <;>
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
    · have hleℓ : subGeomSeq d ℓ ≤ subGeomSeq d k :=
        hmono.monotone (hmono.lt_iff_lt.mp (by omega)).le
      have hle' : 1 + d * subGeomSeq d ℓ ≤ 1 + d * subGeomSeq d k := by nlinarith
      rw [show i = subGeomSeq d k - subGeomSeq d ℓ by omega,
        show j = subGeomSeq d (k + 1) - subGeomSeq d (ℓ + 1) by omega,
        subGeomSeq_succ_mul d k, subGeomSeq_succ_mul d ℓ, Nat.mul_sub_left_distrib] at hji
      omega
    · have hℓk : ℓ + 1 < k := hmono.lt_iff_lt.mp (by omega)
      have hleℓ : d * subGeomSeq d (ℓ + 1) ≤ d * subGeomSeq d k :=
        Nat.mul_le_mul_left d (hmono.monotone hℓk.le)
      have hle_ak1 : subGeomSeq d ℓ ≤ 1 + d * subGeomSeq d k := by
        rw [← subGeomSeq_succ_mul]; exact (hmono (by omega : ℓ < k + 1)).le
      have hda : subGeomSeq d ℓ ≤ d * subGeomSeq d (ℓ + 1) :=
        le_trans (hmono (Nat.lt_succ_self ℓ)).le (Nat.le_mul_of_pos_left _ (by omega))
      rw [show i = subGeomSeq d k - subGeomSeq d (ℓ + 1) by omega,
        show j = subGeomSeq d (k + 1) - subGeomSeq d ℓ by omega,
        subGeomSeq_succ_mul d k, Nat.mul_sub_left_distrib] at hji
      omega

private lemma subGeomPSet_internal_stability {d : ℕ} (hd : 2 ≤ d) :
    ∀ ⦃p q : ℕ × ℕ⦄, p ∈ subGeomPSet d → (triangularSubGeometric d).Adj p q →
      q ∉ subGeomPSet d := by
  intro p q hp hadj hq
  rcases (mem_subGeomPSet_iff d p).mp hp with rfl | rfl | rfl | ⟨k, hk, rfl | rfl⟩ <;> first
    | exact triangularTwist_isSink_zero_le_one (by omega) q hadj
    | exact triangularTwist_isSink_zero_le_one (by omega) q.swap (triangularTwist_adj_swap hadj)
    | exact subGeomPSet_internal_stability_seq hd hk hadj hq
    | exact subGeomPSet_internal_stability_seq hd hk (triangularTwist_adj_swap hadj)
        ((swap_mem_subGeomPSet_iff d q).mpr hq)

private lemma subGeomPSet_external_domination_le {d x y : ℕ} (hd : 2 ≤ d) (hxy : x ≤ y)
    (hnot : (x, y) ∉ subGeomPSet d) :
    ∃ q : ℕ × ℕ, (triangularSubGeometric d).Adj (x, y) q ∧ q ∈ subGeomPSet d := by
  have hm := (mem_subGeomPSet_iff d (x, y)).not.mp hnot; push Not at hm
  rcases hm with ⟨hne00, hne01, hne10, hne_seq⟩
  by_cases hxeq : x = y
  · subst hxeq; have hx1 : 1 ≤ x := Nat.pos_of_ne_zero fun h ↦ hne00 (by subst h; rfl)
    exact ⟨(0, 0), (triangularSubGeometric_adj_iff d (x, x) (0, 0)).mpr
      (.inr (.inr ⟨x, x, hx1, le_rfl, hx1, le_rfl, by nlinarith, by nlinarith, by simp⟩)),
      by simp⟩
  have hxlt : x < y := lt_of_le_of_ne hxy hxeq
  by_cases hx0 : x = 0
  · subst hx0; have hy2 : 2 ≤ y := by by_contra h; exact hne01 (Prod.ext rfl (by omega))
    exact ⟨(1, 0), (triangularSubGeometric_adj_iff d (0, y) (1, 0)).mpr
      (.inr (.inl ⟨y, 1, hy2, le_rfl, le_rfl, by omega, by simp⟩)), by simp⟩
  have hx1 : 1 ≤ x := Nat.pos_of_ne_zero hx0
  obtain ⟨k, hk1, hak_le, hx_lt_ak1⟩ := exists_subGeomSeq_le_lt_succ hd hx1
  by_cases hsum : subGeomSeq d k + subGeomSeq d (k + 1) < x + y
  · exact ⟨(subGeomSeq d (k + 1), subGeomSeq d k), (triangularSubGeometric_adj_iff d (x, y) _).mpr
      (.inr (.inl ⟨y - subGeomSeq d k, subGeomSeq d (k + 1) - x, by omega, by omega, by omega,
        by omega, by ext <;> omega⟩)),
      (mem_subGeomPSet_iff d _).mpr (.inr (.inr (.inr ⟨k, hk1, .inr rfl⟩)))⟩
  have hsum_le : x + y ≤ subGeomSeq d k + subGeomSeq d (k + 1) := not_lt.mp hsum
  by_cases hdiff : y - x < d
  · have hxy1 : x ≤ y - 1 := by omega
    have hdx_add : x + d ≤ d * x + 1 := by nlinarith
    exact ⟨(0, 1), (triangularSubGeometric_adj_iff d (x, y) (0, 1)).mpr (.inr (.inr
      ⟨x, y - 1, hx1, le_rfl, by omega, by omega, by nlinarith, by omega, by ext <;> omega⟩)),
      by simp⟩
  obtain ⟨ℓ, hℓ_lo, hℓ_hi⟩ := exists_pow_le_lt_pow_succ hd (by omega : 1 ≤ y - x)
  have hℓ1 : 1 ≤ ℓ := by
    by_contra hℓ0; have : ℓ = 0 := by omega
    subst this; rw [pow_one] at hℓ_hi; omega
  have hdiff_lt_dk : y - x < d ^ k := by
    have : subGeomSeq d (k + 1) - subGeomSeq d k = d ^ k := by rw [subGeomSeq_succ]; omega
    by_contra hge; exact (hne_seq k hk1).1 (Prod.ext (by omega) (by omega))
  have hℓk : ℓ < k := (pow_strictMono hd).lt_iff_lt.mp (lt_of_le_of_lt hℓ_lo hdiff_lt_dk)
  have hmono := subGeomSeq_strictMono hd
  have haℓ1_le_ak : subGeomSeq d (ℓ + 1) ≤ subGeomSeq d k := hmono.monotone hℓk
  have haℓ_lt_ak : subGeomSeq d ℓ < subGeomSeq d k :=
    lt_of_lt_of_le (hmono (Nat.lt_succ_self ℓ)) haℓ1_le_ak
  have hy_le : y ≤ subGeomSeq d (k + 1) := by omega
  refine ⟨(subGeomSeq d ℓ, subGeomSeq d (ℓ + 1)),
    (triangularSubGeometric_adj_iff d (x, y) _).mpr ?_,
    (mem_subGeomPSet_iff d _).mpr (.inr (.inr (.inr ⟨ℓ, hℓ1, .inl rfl⟩)))⟩
  have haℓ_le_x : subGeomSeq d ℓ ≤ x := le_trans haℓ_lt_ak.le hak_le
  have haℓ1_le_y : subGeomSeq d (ℓ + 1) ≤ y := le_trans haℓ1_le_ak (le_trans hak_le hxlt.le)
  have hαβ_pos : 0 < (x - subGeomSeq d k) + (subGeomSeq d (k + 1) - y) := by
    by_contra h0; exact (hne_seq k hk1).1 (Prod.ext (by omega) (by omega))
  have hj_le_di : (y - subGeomSeq d (ℓ + 1)) + 1 ≤ d * (x - subGeomSeq d ℓ) := by
    have hge1 : 1 ≤ d * (x - subGeomSeq d k) + (subGeomSeq d (k + 1) - y) := by nlinarith
    have hdiff_id : (d : ℤ) * (subGeomSeq d k - subGeomSeq d ℓ) =
        subGeomSeq d (k + 1) - subGeomSeq d (ℓ + 1) := by
      rw [subGeomSeq_succ_mul d k, subGeomSeq_succ_mul d ℓ]; push_cast; ring
    zify [hak_le, hy_le, haℓ_le_x, haℓ1_le_y] at hge1 ⊢
    exact twist_dom_hj_le_di hdiff_id hge1
  have hi_le_dj : (x - subGeomSeq d ℓ) + 1 ≤ d * (y - subGeomSeq d (ℓ + 1)) := by
    have hge1 : 1 ≤ (d - 1) * (subGeomSeq d k - subGeomSeq d ℓ) := by
      rw [Nat.mul_sub_left_distrib, mul_subGeomSeq d k, mul_subGeomSeq d ℓ]
      have := (pow_strictMono hd) hℓk; have := Nat.one_le_pow ℓ d (by omega); omega
    have hakx : (subGeomSeq d k : ℤ) ≤ x := by exact_mod_cast hak_le
    zify [hxy, haℓ_le_x, haℓ1_le_y, haℓ_lt_ak.le, show 1 ≤ d by omega] at hℓ_lo hge1 ⊢
    exact twist_dom_hi_le_dj (by omega) hakx
      (by rw [subGeomSeq_succ d ℓ] at ⊢; push_cast; linarith) hge1
  exact .inr (.inr ⟨x - subGeomSeq d ℓ, y - subGeomSeq d (ℓ + 1),
    by omega, by omega, by omega, by omega, hi_le_dj, hj_le_di, by ext <;> omega⟩)

private lemma subGeomPSet_external_domination {d : ℕ} (hd : 2 ≤ d) :
    ∀ p : ℕ × ℕ, p ∉ subGeomPSet d →
      ∃ q : ℕ × ℕ, (triangularSubGeometric d).Adj p q ∧ q ∈ subGeomPSet d := by
  intro p hp; rcases le_or_gt p.1 p.2 with hle | hlt
  · exact subGeomPSet_external_domination_le hd hle hp
  · obtain ⟨q, hadj, hq⟩ := subGeomPSet_external_domination_le hd hlt.le
      (fun h ↦ hp ((swap_mem_subGeomPSet_iff d p).mp h))
    exact ⟨q.swap, Prod.swap_swap p ▸ triangularTwist_adj_swap hadj,
      (swap_mem_subGeomPSet_iff d q).mpr hq⟩

/-- Characterization of normal-play P-positions in Triangular Nim with `d`-sub-geometric twist
for all `d ≥ 2`. -/
theorem thm_triangularSubGeometric {d : ℕ} (hd : 2 ≤ d) (p : ℕ × ℕ) :
    (triangularSubGeometric d).IsPPosition (triangularSubGeometric_wellFounded_flip d) p ↔
      p ∈ subGeomPSet d :=
  Digraph.isPPosition_iff_of_kernel (triangularSubGeometric_wellFounded_flip d)
    (subGeomPSet_internal_stability hd) (subGeomPSet_external_domination hd) p

/-- Ordered-pair (`x ≤ y`) form of the P-position characterization for `triangularSubGeometric d`.
-/
theorem thm_triangularSubGeometric_le {d : ℕ} (hd : 2 ≤ d) {x y : ℕ} (hxy : x ≤ y) :
    (triangularSubGeometric d).IsPPosition (triangularSubGeometric_wellFounded_flip d) (x, y) ↔
      (x, y) = (0, 0) ∨ (x, y) = (0, 1) ∨
        ∃ k ≥ 1, (x, y) = (subGeomSeq d k, subGeomSeq d (k + 1)) := by
  rw [thm_triangularSubGeometric hd, mem_subGeomPSet_iff]
  have hmono := subGeomSeq_strictMono hd; constructor
  · rintro (h | h | h | ⟨k, hk, h | h⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · simp only [Prod.mk.injEq] at h; omega
    · exact .inr (.inr ⟨k, hk, h⟩)
    · have hlt : subGeomSeq d k < subGeomSeq d (k + 1) := hmono (Nat.lt_succ_self k)
      simp only [Prod.mk.injEq] at h; omega
  · rintro (h | h | ⟨k, hk, h⟩)
    all_goals first | (simp [h]; done) | exact .inr (.inr (.inr ⟨k, hk, .inl h⟩))

/-- Concrete Mersenne P-position examples `(1, 3)`, `(3, 7)`, and `(7, 15)` for `d = 2`. -/
theorem isPPosition_triangularSubGeometric_two_mersenne :
    (triangularSubGeometric 2).IsPPosition (triangularSubGeometric_wellFounded_flip 2) (1, 3) ∧
    (triangularSubGeometric 2).IsPPosition (triangularSubGeometric_wellFounded_flip 2) (3, 7) ∧
    (triangularSubGeometric 2).IsPPosition
      (triangularSubGeometric_wellFounded_flip 2) (7, 15) := by
  simp only [thm_triangularSubGeometric (le_refl 2), mem_subGeomPSet_iff]
  exact ⟨.inr (.inr (.inr ⟨1, le_rfl, .inl (by simp)⟩)),
    .inr (.inr (.inr ⟨2, by omega, .inl (by simp [subGeomSeq_two_eq])⟩)),
    .inr (.inr (.inr ⟨3, by omega, .inl (by simp [subGeomSeq_two_eq])⟩))⟩

end SubGeometricTwistTheorem

/-! ### 4. Disproofs of the literal `2 -> d` definition typo -/

section LiteralTypoDisproofs

/-- Literal game digraph from the printed geometric-twist definition, where the both-heap move
condition hardcodes `2` (`i ≤ 2j - 2` and `j ≤ 2i - 2`) instead of `d`. -/
def triangularGeometricLiteral : Digraph (ℕ × ℕ) := triangularGeometric 2

/-- Definitional unfolding of `triangularGeometricLiteral`. -/
theorem triangularGeometricLiteral_def :
    triangularGeometricLiteral = triangularGeometric 2 := by rfl

/-- Adjacency characterization for `triangularGeometricLiteral`. -/
@[simp]
theorem triangularGeometricLiteral_adj_iff (p q : ℕ × ℕ) :
    triangularGeometricLiteral.Adj p q ↔
      (∃ i j, 2 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 - i, p.2 + j)) ∨
      (∃ i j, 2 ≤ i ∧ i ≤ p.2 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 + j, p.2 - i)) ∨
      (∃ i j, 1 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ j ∧ j ≤ p.2 ∧ i + 2 ≤ 2 * j ∧ j + 2 ≤ 2 * i ∧
        q = (p.1 - i, p.2 - j)) := by rfl

/-- Reverse adjacency in `triangularGeometricLiteral` is well-founded. -/
theorem triangularGeometricLiteral_wellFounded_flip :
    WellFounded (flip triangularGeometricLiteral.Adj) := triangularGeometric_wellFounded_flip 2

/-- `(1, 1)` is a sink in `triangularGeometricLiteral`. -/
theorem isSink_triangularGeometricLiteral_one_one :
    triangularGeometricLiteral.IsSink (1, 1) := isSink_triangularGeometric_one_one

/-- `(1, 1)` is a P-position in `triangularGeometricLiteral`. -/
theorem isPPosition_triangularGeometricLiteral_one_one :
    triangularGeometricLiteral.IsPPosition triangularGeometricLiteral_wellFounded_flip (1, 1) :=
  Digraph.isPPosition_of_isSink isSink_triangularGeometricLiteral_one_one

/-- For every `d > 2`, `(1, 1)` is excluded from `geomPSet d` (in particular for `d = 3`). -/
theorem notMem_geomPSet_one_one_of_gt_two {d : ℕ} (hd : 2 < d) : (1, 1) ∉ geomPSet d := by
  rw [mem_geomPSet_of_gt_two hd]
  rintro (h | h | h | ⟨k, h | h⟩) <;> simp only [Prod.mk.injEq] at h <;> try omega
  all_goals
    have hlt : d ^ k < d ^ (k + 1) := pow_strictMono (by omega) (Nat.lt_succ_self k); omega

/-- Separating witness at `d = 3` for the literal geometric-twist definition: `(1, 1)` is a sink
and P-position in `triangularGeometricLiteral`, whereas `(1, 1) ∉ geomPSet 3` and `(1, 1)` is not
a P-position of `triangularGeometric 3`. -/
theorem triangularGeometricLiteral_one_one_disproof :
    triangularGeometricLiteral.IsSink (1, 1) ∧
    triangularGeometricLiteral.IsPPosition triangularGeometricLiteral_wellFounded_flip (1, 1) ∧
    (1, 1) ∉ geomPSet 3 ∧
    ¬ (triangularGeometric 3).IsPPosition (triangularGeometric_wellFounded_flip 3) (1, 1) := by
  refine ⟨isSink_triangularGeometricLiteral_one_one, isPPosition_triangularGeometricLiteral_one_one,
    notMem_geomPSet_one_one_of_gt_two (by omega), ?_⟩
  rw [thm_triangularGeometric (by omega : 2 ≤ 3)]
  exact notMem_geomPSet_one_one_of_gt_two (by omega)

/-- Literal game digraph from the printed sub-geometric-twist definition, where the both-heap move
condition hardcodes `2` (`i ≤ 2j - 1` and `j ≤ 2i - 1`) instead of `d`. -/
def triangularSubGeometricLiteral : Digraph (ℕ × ℕ) := triangularSubGeometric 2

/-- Definitional unfolding of `triangularSubGeometricLiteral`. -/
theorem triangularSubGeometricLiteral_def :
    triangularSubGeometricLiteral = triangularSubGeometric 2 := by rfl

/-- Adjacency characterization for `triangularSubGeometricLiteral`. -/
@[simp]
theorem triangularSubGeometricLiteral_adj_iff (p q : ℕ × ℕ) :
    triangularSubGeometricLiteral.Adj p q ↔
      (∃ i j, 2 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 - i, p.2 + j)) ∨
      (∃ i j, 2 ≤ i ∧ i ≤ p.2 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 + j, p.2 - i)) ∨
      (∃ i j, 1 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ j ∧ j ≤ p.2 ∧ i + 1 ≤ 2 * j ∧ j + 1 ≤ 2 * i ∧
        q = (p.1 - i, p.2 - j)) := by rfl

/-- Reverse adjacency in `triangularSubGeometricLiteral` is well-founded. -/
theorem triangularSubGeometricLiteral_wellFounded_flip :
    WellFounded (flip triangularSubGeometricLiteral.Adj) :=
  triangularSubGeometric_wellFounded_flip 2

/-- `(1, 3)` is a P-position in `triangularSubGeometricLiteral`. -/
theorem isPPosition_triangularSubGeometricLiteral_one_three :
    triangularSubGeometricLiteral.IsPPosition
      triangularSubGeometricLiteral_wellFounded_flip (1, 3) :=
  isPPosition_triangularSubGeometric_two_mersenne.1

/-- `(1, 3)` is excluded from `subGeomPSet 3` (whose first positive pair is `(1, 4)`). -/
theorem notMem_subGeomPSet_three_one_three : (1, 3) ∉ subGeomPSet 3 := by
  rw [mem_subGeomPSet_iff]
  rintro (h | h | h | ⟨k, hk, h | h⟩) <;> simp only [Prod.mk.injEq] at h <;> try omega
  · rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
    · simp at h
    · have := (subGeomSeq_strictMono (by omega : 2 ≤ 3)).monotone hk2; simp at this; omega
  · have hlt : subGeomSeq 3 k < subGeomSeq 3 (k + 1) :=
      subGeomSeq_strictMono (by omega : 2 ≤ 3) (Nat.lt_succ_self k)
    omega

/-- Separating witness at `d = 3` for the literal sub-geometric-twist definition: `(1, 3)` is a
P-position in `triangularSubGeometricLiteral`, whereas `(1, 3) ∉ subGeomPSet 3` and `(1, 3)` is
not a P-position of `triangularSubGeometric 3`. -/
theorem triangularSubGeometricLiteral_one_three_disproof :
    triangularSubGeometricLiteral.IsPPosition
      triangularSubGeometricLiteral_wellFounded_flip (1, 3) ∧
    (1, 3) ∉ subGeomPSet 3 ∧
    ¬ (triangularSubGeometric 3).IsPPosition
      (triangularSubGeometric_wellFounded_flip 3) (1, 3) := by
  refine ⟨isPPosition_triangularSubGeometricLiteral_one_three,
    notMem_subGeomPSet_three_one_three, ?_⟩
  rw [thm_triangularSubGeometric (by omega : 2 ≤ 3)]; exact notMem_subGeomPSet_three_one_three

end LiteralTypoDisproofs

end Papers.arxiv_2310_06610
