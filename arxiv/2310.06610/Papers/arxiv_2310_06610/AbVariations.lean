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

/-!
# `$ab$-Yama Nim` and `$ab$-Triangular Nim`

This module formalizes Section 3 (`$ab$-Yama Nim and $ab$-Triangular Nim`, `main.tex` lines
263–286) of *On variations of Yama Nim and Triangular Nim* (`arXiv:2310.06610`), defining the
generalized game digraphs `abYamaNim` and `abTriangularNim` on `ℕ × ℕ` for `a : ℕ` with `0 < a`
and `b : ℤ` with `b < a`, together with their diagonal rectangle P-position family `abRectangle`.

## Main declarations

- `Papers.arxiv_2310_06610.abYamaNim`: game digraph for `$ab$-Yama Nim`, with
  `abYamaNim_wellFounded_flip`, `abYamaNim_swapIso`, and `abYamaNim_le_abTriangularNim`.
- `Papers.arxiv_2310_06610.abTriangularNim`: game digraph for `$ab$-Triangular Nim` (using the
  intended symmetric second move `(x + j, y - i)`), with `abTriangularNim_wellFounded_flip` and
  `abTriangularNim_swapIso`.
- `Papers.arxiv_2310_06610.abTriangularNimLiteral` and
  `Papers.arxiv_2310_06610.exists_counterexample_abTriangularNimLiteral`: verbatim second-disjunct
  variant `(x + b, y - i)` from `main.tex:269` and its counterexample `(0, 4)` at `a = 2`,
  `b = -1`.
- `Papers.arxiv_2310_06610.abRectangle`: rectangle family `R_k(a, b)`, with
  `abRectangle_disjoint` for `b ≤ 0`.
- `Papers.arxiv_2310_06610.thm_abyama_abTriangular` and
  `Papers.arxiv_2310_06610.thm_abyama_abYama`: characterization of normal-play P-positions as
  `⋃ k, abRectangle a b k` (for all `b < a` in `$ab$-Triangular Nim`, and for `0 ≤ b < a` in
  `$ab$-Yama Nim`), plus `Papers.arxiv_2310_06610.exists_counterexample_abYamaNim_of_neg`
  showing sharpness of `0 ≤ b` for `$ab$-Yama Nim`.

## Source correspondence

- `main.tex` Section 3 (`$ab$-Yama Nim and $ab$-Triangular Nim`, lines 263–286):
  - First definition (lines 267–270): `abYamaNim`, `abTriangularNim`, `abTriangularNimLiteral`.
  - Second definition (line 274): `abRectangle`.
  - `\label{abyama}` (line 276): `thm_abyama_abTriangular`, `thm_abyama_abYama`.

## Formalization Notes

- Definition of `$ab$-Triangular Nim` (`main.tex:269`): the second set writes `(x + b, y - i)`
  instead of `(x + j, y - i)` while still binding `b ≤ j < i`. Under the literal reading
  (`abTriangularNimLiteral`), at `a = 2, b = -1`, `(0, 4)` is a sink (hence a P-position) outside
  `⋃ k, abRectangle 2 (-1) k` (`exists_counterexample_abTriangularNimLiteral`). Using the
  intended symmetric `(x + j, y - i)` restores `\label{abyama}` (`thm_abyama_abTriangular`).
- Proof of `\label{abyama}` for `b < 0` (`main.tex:280`): when `k * (a - b) + a ≤ x`, the text
  moves `(x, y)` to `(x + b, k * (a - b))`, which violates the lower bound `k * (a - b) ≤ x + b`
  whenever `x + b < k * (a - b)` (and can even be negative when `k = 0` and `a + b < 0`, e.g. at
  `a = 2, b = -5, p = (2, 2)`). In `thm_abyama_abTriangular`, we instead move `(x, y)` to
  `(k * (a - b) + a - 1, k * (a - b))`, which always lies in `ℕ × ℕ ∩ abRectangle a b k`.
- Proof of `\label{abyama}` stability (`main.tex:282`): the prose writes `y' ≤ y + a` where
  `y' ≤ y - a` (equivalently `y' + a ≤ y`, as used in the displayed inequality immediately below)
  is intended.
-/

public section

namespace Papers.arxiv_2310_06610

open Function

section Definitions

/-- The game digraph of `$ab$-Yama Nim` on `ℕ × ℕ` with parameters `a : ℕ` and `b : ℤ`. From
`(x, y)`, a player removes `i ≥ a` tokens from one heap and adds `b` tokens to the other,
provided both resulting heap sizes remain nonnegative integers. -/
def abYamaNim (a : ℕ) (b : ℤ) : Digraph (ℕ × ℕ) where
  Adj p q :=
    (∃ i : ℕ, a ≤ i ∧ i ≤ p.1 ∧ (q.1 : ℤ) = (p.1 : ℤ) - i ∧ (q.2 : ℤ) = (p.2 : ℤ) + b) ∨
    (∃ i : ℕ, a ≤ i ∧ i ≤ p.2 ∧ (q.1 : ℤ) = (p.1 : ℤ) + b ∧ (q.2 : ℤ) = (p.2 : ℤ) - i)

/-- Definitional unfolding of `abYamaNim`. -/
lemma abYamaNim_def (a : ℕ) (b : ℤ) :
    abYamaNim a b = ⟨fun p q ↦
      (∃ i : ℕ, a ≤ i ∧ i ≤ p.1 ∧ (q.1 : ℤ) = (p.1 : ℤ) - i ∧ (q.2 : ℤ) = (p.2 : ℤ) + b) ∨
      (∃ i : ℕ, a ≤ i ∧ i ≤ p.2 ∧ (q.1 : ℤ) = (p.1 : ℤ) + b ∧ (q.2 : ℤ) = (p.2 : ℤ) - i)⟩ := by
  rfl

/-- Adjacency characterization for `abYamaNim`. -/
@[simp]
theorem abYamaNim_adj_iff {a : ℕ} {b : ℤ} {p q : ℕ × ℕ} :
    (abYamaNim a b).Adj p q ↔
      (∃ i : ℕ, a ≤ i ∧ i ≤ p.1 ∧ (q.1 : ℤ) = (p.1 : ℤ) - i ∧ (q.2 : ℤ) = (p.2 : ℤ) + b) ∨
      (∃ i : ℕ, a ≤ i ∧ i ≤ p.2 ∧ (q.1 : ℤ) = (p.1 : ℤ) + b ∧ (q.2 : ℤ) = (p.2 : ℤ) - i) := by
  rfl

/-- Swapping the two heaps is an involutive digraph automorphism of `abYamaNim a b`. -/
def abYamaNim_swapIso (a : ℕ) (b : ℤ) : (abYamaNim a b).Iso (abYamaNim a b) where
  toEquiv := Equiv.prodComm ℕ ℕ
  map_rel_iff' {p q} := by
    simp only [Equiv.prodComm_apply, abYamaNim_adj_iff, Prod.fst_swap, Prod.snd_swap]
    constructor <;> rintro (⟨i, h1, h2, h3, h4⟩ | ⟨i, h1, h2, h3, h4⟩)
    · exact .inr ⟨i, h1, h2, h4, h3⟩
    · exact .inl ⟨i, h1, h2, h4, h3⟩
    · exact .inr ⟨i, h1, h2, h4, h3⟩
    · exact .inl ⟨i, h1, h2, h4, h3⟩

/-- Evaluation of `abYamaNim_swapIso`. -/
@[simp]
theorem abYamaNim_swapIso_apply (a : ℕ) (b : ℤ) (p : ℕ × ℕ) :
    abYamaNim_swapIso a b p = (p.2, p.1) := by
  rfl

/-- Evaluation of `(abYamaNim_swapIso a b).symm`. -/
@[simp]
theorem abYamaNim_swapIso_symm_apply (a : ℕ) (b : ℤ) (p : ℕ × ℕ) :
    (abYamaNim_swapIso a b).symm p = (p.2, p.1) := by
  rfl

/-- Reverse-move well-foundedness of `abYamaNim a b` for `0 < a` and `b < a`, proved using the
total-tokens measure `p.1 + p.2`. -/
theorem abYamaNim_wellFounded_flip {a : ℕ} {b : ℤ} (_ha : 0 < a) (hb : b < a) :
    WellFounded (flip (abYamaNim a b).Adj) := by
  refine Digraph.wellFounded_flip_of_measure (f := fun p : ℕ × ℕ ↦ p.1 + p.2) fun {p q} hpq ↦ ?_
  rcases hpq with ⟨i, hai, -, hq1, hq2⟩ | ⟨i, hai, -, hq1, hq2⟩ <;> omega

/-- The game digraph of `$ab$-Triangular Nim` on `ℕ × ℕ` with parameters `a : ℕ` and `b : ℤ`
(using the intended symmetric second disjunct `(x + j, y - i)`). From `(x, y)`, a player removes
`i ≥ a` tokens from one heap and adds `j` tokens (`b ≤ j < i`) to the other, provided both
resulting heap sizes remain nonnegative integers. -/
def abTriangularNim (a : ℕ) (b : ℤ) : Digraph (ℕ × ℕ) where
  Adj p q :=
    (∃ i : ℕ, ∃ j : ℤ,
      a ≤ i ∧ i ≤ p.1 ∧ b ≤ j ∧ j < i ∧
        (q.1 : ℤ) = (p.1 : ℤ) - i ∧ (q.2 : ℤ) = (p.2 : ℤ) + j) ∨
    (∃ i : ℕ, ∃ j : ℤ,
      a ≤ i ∧ i ≤ p.2 ∧ b ≤ j ∧ j < i ∧
        (q.1 : ℤ) = (p.1 : ℤ) + j ∧ (q.2 : ℤ) = (p.2 : ℤ) - i)

/-- Definitional unfolding of `abTriangularNim`. -/
lemma abTriangularNim_def (a : ℕ) (b : ℤ) :
    abTriangularNim a b = ⟨fun p q ↦
      (∃ i : ℕ, ∃ j : ℤ,
        a ≤ i ∧ i ≤ p.1 ∧ b ≤ j ∧ j < i ∧
          (q.1 : ℤ) = (p.1 : ℤ) - i ∧ (q.2 : ℤ) = (p.2 : ℤ) + j) ∨
      (∃ i : ℕ, ∃ j : ℤ,
        a ≤ i ∧ i ≤ p.2 ∧ b ≤ j ∧ j < i ∧
          (q.1 : ℤ) = (p.1 : ℤ) + j ∧ (q.2 : ℤ) = (p.2 : ℤ) - i)⟩ := by
  rfl

/-- Adjacency characterization for `abTriangularNim`. -/
@[simp]
theorem abTriangularNim_adj_iff {a : ℕ} {b : ℤ} {p q : ℕ × ℕ} :
    (abTriangularNim a b).Adj p q ↔
      (∃ i : ℕ, ∃ j : ℤ,
        a ≤ i ∧ i ≤ p.1 ∧ b ≤ j ∧ j < i ∧
          (q.1 : ℤ) = (p.1 : ℤ) - i ∧ (q.2 : ℤ) = (p.2 : ℤ) + j) ∨
      (∃ i : ℕ, ∃ j : ℤ,
        a ≤ i ∧ i ≤ p.2 ∧ b ≤ j ∧ j < i ∧
          (q.1 : ℤ) = (p.1 : ℤ) + j ∧ (q.2 : ℤ) = (p.2 : ℤ) - i) := by
  rfl

/-- Swapping the two heaps is an involutive digraph automorphism of `abTriangularNim a b`. -/
def abTriangularNim_swapIso (a : ℕ) (b : ℤ) :
    (abTriangularNim a b).Iso (abTriangularNim a b) where
  toEquiv := Equiv.prodComm ℕ ℕ
  map_rel_iff' {p q} := by
    simp only [Equiv.prodComm_apply, abTriangularNim_adj_iff, Prod.fst_swap, Prod.snd_swap]
    constructor <;> rintro (⟨i, j, h1, h2, h3, h4, h5, h6⟩ | ⟨i, j, h1, h2, h3, h4, h5, h6⟩)
    · exact .inr ⟨i, j, h1, h2, h3, h4, h6, h5⟩
    · exact .inl ⟨i, j, h1, h2, h3, h4, h6, h5⟩
    · exact .inr ⟨i, j, h1, h2, h3, h4, h6, h5⟩
    · exact .inl ⟨i, j, h1, h2, h3, h4, h6, h5⟩

/-- Evaluation of `abTriangularNim_swapIso`. -/
@[simp]
theorem abTriangularNim_swapIso_apply (a : ℕ) (b : ℤ) (p : ℕ × ℕ) :
    abTriangularNim_swapIso a b p = (p.2, p.1) := by
  rfl

/-- Evaluation of `(abTriangularNim_swapIso a b).symm`. -/
@[simp]
theorem abTriangularNim_swapIso_symm_apply (a : ℕ) (b : ℤ) (p : ℕ × ℕ) :
    (abTriangularNim_swapIso a b).symm p = (p.2, p.1) := by
  rfl

/-- Reverse-move well-foundedness of `abTriangularNim a b` for `0 < a`, proved using the
total-tokens measure `p.1 + p.2` (since `j < i` ensures the sum strictly decreases). -/
theorem abTriangularNim_wellFounded_flip {a : ℕ} {b : ℤ} (_ha : 0 < a) :
    WellFounded (flip (abTriangularNim a b).Adj) := by
  refine Digraph.wellFounded_flip_of_measure (f := fun p : ℕ × ℕ ↦ p.1 + p.2) fun {p q} hpq ↦ ?_
  rcases hpq with ⟨i, j, -, -, -, hji, hq1, hq2⟩ | ⟨i, j, -, -, -, hji, hq1, hq2⟩ <;> omega

/-- When `b < a`, every move of `$ab$-Yama Nim` is a move of `$ab$-Triangular Nim` (taking
`j = b`). -/
theorem abYamaNim_le_abTriangularNim {a : ℕ} {b : ℤ} (hb : b < a) :
    abYamaNim a b ≤ abTriangularNim a b := by
  intro p q hpq
  rcases hpq with ⟨i, hai, hix, hq1, hq2⟩ | ⟨i, hai, hiy, hq1, hq2⟩
  · exact .inl ⟨i, b, hai, hix, le_rfl, by omega, hq1, hq2⟩
  · exact .inr ⟨i, b, hai, hiy, le_rfl, by omega, hq1, hq2⟩

/-- Verbatim second-disjunct variant of `$ab$-Triangular Nim` from `main.tex:269`, where the
second disjunct uses `x + b` instead of `x + j`. -/
def abTriangularNimLiteral (a : ℕ) (b : ℤ) : Digraph (ℕ × ℕ) where
  Adj p q :=
    (∃ i : ℕ, ∃ j : ℤ,
      a ≤ i ∧ i ≤ p.1 ∧ b ≤ j ∧ j < i ∧
        (q.1 : ℤ) = (p.1 : ℤ) - i ∧ (q.2 : ℤ) = (p.2 : ℤ) + j) ∨
    (∃ i : ℕ, ∃ j : ℤ,
      a ≤ i ∧ i ≤ p.2 ∧ b ≤ j ∧ j < i ∧
        (q.1 : ℤ) = (p.1 : ℤ) + b ∧ (q.2 : ℤ) = (p.2 : ℤ) - i)

/-- Definitional unfolding of `abTriangularNimLiteral`. -/
lemma abTriangularNimLiteral_def (a : ℕ) (b : ℤ) :
    abTriangularNimLiteral a b = ⟨fun p q ↦
      (∃ i : ℕ, ∃ j : ℤ,
        a ≤ i ∧ i ≤ p.1 ∧ b ≤ j ∧ j < i ∧
          (q.1 : ℤ) = (p.1 : ℤ) - i ∧ (q.2 : ℤ) = (p.2 : ℤ) + j) ∨
      (∃ i : ℕ, ∃ j : ℤ,
        a ≤ i ∧ i ≤ p.2 ∧ b ≤ j ∧ j < i ∧
          (q.1 : ℤ) = (p.1 : ℤ) + b ∧ (q.2 : ℤ) = (p.2 : ℤ) - i)⟩ := by
  rfl

/-- Adjacency characterization for `abTriangularNimLiteral`. -/
@[simp]
theorem abTriangularNimLiteral_adj_iff {a : ℕ} {b : ℤ} {p q : ℕ × ℕ} :
    (abTriangularNimLiteral a b).Adj p q ↔
      (∃ i : ℕ, ∃ j : ℤ,
        a ≤ i ∧ i ≤ p.1 ∧ b ≤ j ∧ j < i ∧
          (q.1 : ℤ) = (p.1 : ℤ) - i ∧ (q.2 : ℤ) = (p.2 : ℤ) + j) ∨
      (∃ i : ℕ, ∃ j : ℤ,
        a ≤ i ∧ i ≤ p.2 ∧ b ≤ j ∧ j < i ∧
          (q.1 : ℤ) = (p.1 : ℤ) + b ∧ (q.2 : ℤ) = (p.2 : ℤ) - i) := by
  rfl

/-- Reverse-move well-foundedness of `abTriangularNimLiteral a b` for `0 < a` and `b < a`, proved
using the total-tokens measure `p.1 + p.2`. -/
theorem abTriangularNimLiteral_wellFounded_flip {a : ℕ} {b : ℤ} (_ha : 0 < a) (hb : b < a) :
    WellFounded (flip (abTriangularNimLiteral a b).Adj) := by
  refine Digraph.wellFounded_flip_of_measure (f := fun p : ℕ × ℕ ↦ p.1 + p.2) fun {p q} hpq ↦ ?_
  rcases hpq with ⟨i, j, -, -, -, hji, hq1, hq2⟩ | ⟨i, j, hai, -, -, -, hq1, hq2⟩ <;> omega

end Definitions

section Rectangles

/-- The `k`-th diagonal rectangle `R_k(a, b) ⊆ ℕ × ℕ`, consisting of pairs `(x, y)` with both
coordinates in `[k * (a - b), k * (a - b) + a)`. -/
def abRectangle (a : ℕ) (b : ℤ) (k : ℕ) : Set (ℕ × ℕ) :=
  {p : ℕ × ℕ |
    (k : ℤ) * (a - b) ≤ p.1 ∧ (p.1 : ℤ) < (k : ℤ) * (a - b) + a ∧
    (k : ℤ) * (a - b) ≤ p.2 ∧ (p.2 : ℤ) < (k : ℤ) * (a - b) + a}

/-- Definitional unfolding of `abRectangle`. -/
lemma abRectangle_def (a : ℕ) (b : ℤ) (k : ℕ) :
    abRectangle a b k =
      {p : ℕ × ℕ |
        (k : ℤ) * (a - b) ≤ p.1 ∧ (p.1 : ℤ) < (k : ℤ) * (a - b) + a ∧
        (k : ℤ) * (a - b) ≤ p.2 ∧ (p.2 : ℤ) < (k : ℤ) * (a - b) + a} := by
  rfl

/-- Membership characterization for `abRectangle`. -/
@[simp]
theorem mem_abRectangle_iff {a : ℕ} {b : ℤ} {k : ℕ} {p : ℕ × ℕ} :
    p ∈ abRectangle a b k ↔
      (k : ℤ) * (a - b) ≤ p.1 ∧ (p.1 : ℤ) < (k : ℤ) * (a - b) + a ∧
      (k : ℤ) * (a - b) ≤ p.2 ∧ (p.2 : ℤ) < (k : ℤ) * (a - b) + a := by
  rfl

/-- Swapping coordinates preserves membership in `abRectangle a b k`. -/
theorem swap_mem_abRectangle_iff {a : ℕ} {b : ℤ} {k : ℕ} {p : ℕ × ℕ} :
    p.swap ∈ abRectangle a b k ↔ p ∈ abRectangle a b k := by
  simp only [mem_abRectangle_iff, Prod.fst_swap, Prod.snd_swap]
  tauto

/-- When `b ≤ 0`, distinct rectangles `abRectangle a b k` and `abRectangle a b l` are pairwise
disjoint. (When `b > 0`, adjacent rectangles overlap along the diagonal.) -/
theorem abRectangle_disjoint {a : ℕ} {b : ℤ} (hb : b ≤ 0) {k l : ℕ} (hkl : k ≠ l) :
    Disjoint (abRectangle a b k) (abRectangle a b l) := by
  rw [Set.disjoint_left]
  intro p hpk hpl
  rw [mem_abRectangle_iff] at hpk hpl
  rcases lt_or_gt_of_ne hkl with hlt | hlt
  · have hstep : ((k + 1 : ℕ) : ℤ) * (a - b) ≤ (l : ℤ) * (a - b) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) (by omega)
    have hlt1 : (k : ℤ) * (a - b) + a ≤ ((k + 1 : ℕ) : ℤ) * (a - b) := by
      push_cast
      linarith
    linarith
  · have hstep : ((l + 1 : ℕ) : ℤ) * (a - b) ≤ (k : ℤ) * (a - b) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) (by omega)
    have hlt1 : (l : ℤ) * (a - b) + a ≤ ((l + 1 : ℕ) : ℤ) * (a - b) := by
      push_cast
      linarith
    linarith

private lemma abTriangularNim_stable_aux {a : ℕ} {b : ℤ} (hb : b < a) {k l : ℕ}
    {x₁ y₁ x₂ y₂ : ℕ} (hx₁ : (x₁ : ℤ) < (k : ℤ) * (a - b) + a)
    (hy₁ : (k : ℤ) * (a - b) ≤ y₁) (hx₂ : (l : ℤ) * (a - b) ≤ x₂)
    (hy₂ : (y₂ : ℤ) < (l : ℤ) * (a - b) + a)
    (hstepx : (x₂ : ℤ) + a ≤ x₁) (hstepy : (y₁ : ℤ) + b ≤ y₂) : False := by
  have hd : (0 : ℤ) < a - b := by omega
  have hlk : (l : ℤ) * (a - b) < (k : ℤ) * (a - b) := by linarith
  have hkl1 : (k : ℤ) * (a - b) < ((l + 1 : ℕ) : ℤ) * (a - b) := by
    push_cast
    linarith
  have hl_lt_k : l < k := by
    exact_mod_cast lt_of_mul_lt_mul_right hlk hd.le
  have hk_lt_l1 : k < l + 1 := by
    exact_mod_cast lt_of_mul_lt_mul_right hkl1 hd.le
  omega

private lemma abTriangularNim_stable {a : ℕ} {b : ℤ} (hb : b < a) :
    ∀ ⦃p q : ℕ × ℕ⦄, (∃ k : ℕ, p ∈ abRectangle a b k) →
      (abTriangularNim a b).Adj p q → ¬ (∃ l : ℕ, q ∈ abRectangle a b l) := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨k, hk⟩ hadj ⟨l, hl⟩
  rw [mem_abRectangle_iff] at hk hl
  rw [abTriangularNim_adj_iff] at hadj
  rcases hadj with ⟨i, j, hai, -, hbj, -, hx', hy'⟩ | ⟨i, j, hai, -, hbj, -, hx', hy'⟩
  · exact abTriangularNim_stable_aux hb hk.2.1 hk.2.2.1 hl.1 hl.2.2.2 (by omega) (by omega)
  · exact abTriangularNim_stable_aux hb hk.2.2.2 hk.1 hl.2.2.1 hl.2.1 (by omega) (by omega)

private lemma abYamaNim_dominating_le {a : ℕ} {b : ℤ} (ha : 0 < a) (hb0 : 0 ≤ b) (hb : b < a)
    {x y : ℕ} (hxy : x ≤ y) (hnot : ∀ k : ℕ, (x, y) ∉ abRectangle a b k) :
    ∃ q : ℕ × ℕ, (abYamaNim a b).Adj (x, y) q ∧ ∃ k : ℕ, q ∈ abRectangle a b k := by
  let dNat : ℕ := (a - b).toNat
  have hdNat_cast : (dNat : ℤ) = a - b := by
    dsimp [dNat]
    omega
  have hdNat_pos : 0 < dNat := by omega
  let k : ℕ := x / dNat
  have hkx : (k : ℤ) * (a - b) ≤ x := by
    rw [← hdNat_cast]
    exact_mod_cast Nat.div_mul_le_self x dNat
  have hxk_nat : x < (k + 1) * dNat := by
    calc x < x / dNat * dNat + dNat := Nat.lt_div_mul_add hdNat_pos
      _ = (k + 1) * dNat := by simp [k, Nat.add_mul]
  have hxk : (x : ℤ) < ((k + 1 : ℕ) : ℤ) * (a - b) := by
    rw [← hdNat_cast]
    exact_mod_cast hxk_nat
  have hxk' : (x : ℤ) < (k : ℤ) * (a - b) + a - b := by
    push_cast at hxk
    linarith
  have hxk_rect : (x : ℤ) < (k : ℤ) * (a - b) + a := by omega
  have hky : (k : ℤ) * (a - b) ≤ y := hkx.trans (by exact_mod_cast hxy)
  have hnotk := hnot k
  rw [mem_abRectangle_iff] at hnotk
  have hy_ge : (k : ℤ) * (a - b) + a ≤ y := by
    by_contra hy_lt
    exact hnotk ⟨hkx, hxk_rect, hky, not_le.mp hy_lt⟩
  let x' : ℕ := x + b.toNat
  let y' : ℕ := k * dNat
  have hx' : (x' : ℤ) = (x : ℤ) + b := by
    dsimp [x']
    omega
  have hy' : (y' : ℤ) = (k : ℤ) * (a - b) := by
    dsimp [y']
    rw [← hdNat_cast]
  let i : ℕ := y - y'
  refine ⟨(x', y'), ?_, k, ?_⟩
  · rw [abYamaNim_adj_iff]
    exact .inr ⟨i, by omega, by omega, hx', by omega⟩
  · rw [mem_abRectangle_iff]
    refine ⟨by omega, by omega, by omega, by omega⟩

private lemma abYamaNim_dominating {a : ℕ} {b : ℤ} (ha : 0 < a) (hb0 : 0 ≤ b) (hb : b < a) :
    ∀ p : ℕ × ℕ, ¬ (∃ k : ℕ, p ∈ abRectangle a b k) →
      ∃ q : ℕ × ℕ, (abYamaNim a b).Adj p q ∧ ∃ k : ℕ, q ∈ abRectangle a b k := by
  rintro ⟨x, y⟩ hnot
  push Not at hnot
  rcases le_total x y with hxy | hyx
  · exact abYamaNim_dominating_le ha hb0 hb hxy hnot
  · have hnot' : ∀ k : ℕ, (y, x) ∉ abRectangle a b k := fun k hk ↦
      hnot k (swap_mem_abRectangle_iff.mp hk)
    obtain ⟨q, hq, k, hqk⟩ := abYamaNim_dominating_le ha hb0 hb hyx hnot'
    refine ⟨q.swap, ?_, k, swap_mem_abRectangle_iff.mpr hqk⟩
    have hq' := (abYamaNim_swapIso a b).map_rel_iff.mpr hq
    simpa [abYamaNim_swapIso_apply] using hq'

private lemma abTriangularNim_dominating_le {a : ℕ} {b : ℤ} (ha : 0 < a) (hb : b < a)
    {x y : ℕ} (hxy : x ≤ y) (hnot : ∀ k : ℕ, (x, y) ∉ abRectangle a b k) :
    ∃ q : ℕ × ℕ, (abTriangularNim a b).Adj (x, y) q ∧ ∃ k : ℕ, q ∈ abRectangle a b k := by
  by_cases hb0 : 0 ≤ b
  · obtain ⟨q, hq, k, hqk⟩ := abYamaNim_dominating_le ha hb0 hb hxy hnot
    exact ⟨q, abYamaNim_le_abTriangularNim hb hq, k, hqk⟩
  · have hb_neg : b < 0 := not_le.mp hb0
    let dNat : ℕ := (a - b).toNat
    have hdNat_cast : (dNat : ℤ) = a - b := by
      dsimp [dNat]
      omega
    have hdNat_pos : 0 < dNat := by omega
    let k : ℕ := x / dNat
    have hkx : (k : ℤ) * (a - b) ≤ x := by
      rw [← hdNat_cast]
      exact_mod_cast Nat.div_mul_le_self x dNat
    have hxk_nat : x < (k + 1) * dNat := by
      calc x < x / dNat * dNat + dNat := Nat.lt_div_mul_add hdNat_pos
        _ = (k + 1) * dNat := by simp [k, Nat.add_mul]
    have hxk : (x : ℤ) < ((k + 1 : ℕ) : ℤ) * (a - b) := by
      rw [← hdNat_cast]
      exact_mod_cast hxk_nat
    have hxk' : (x : ℤ) < (k : ℤ) * (a - b) + a - b := by
      push_cast at hxk
      linarith
    have hky : (k : ℤ) * (a - b) ≤ y := hkx.trans (by exact_mod_cast hxy)
    let y' : ℕ := k * dNat
    have hy' : (y' : ℤ) = (k : ℤ) * (a - b) := by
      dsimp [y']
      rw [← hdNat_cast]
    let i : ℕ := y - y'
    by_cases hxa : (x : ℤ) < (k : ℤ) * (a - b) + a
    · have hnotk := hnot k
      rw [mem_abRectangle_iff] at hnotk
      have hy_ge : (k : ℤ) * (a - b) + a ≤ y := by
        by_contra hy_lt
        exact hnotk ⟨hkx, hxa, hky, not_le.mp hy_lt⟩
      refine ⟨(x, y'), ?_, k, ?_⟩
      · rw [abTriangularNim_adj_iff]
        exact .inr ⟨i, 0, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · rw [mem_abRectangle_iff]
        refine ⟨hkx, hxa, by omega, by omega⟩
    · have hxa_ge : (k : ℤ) * (a - b) + a ≤ x := not_lt.mp hxa
      let x' : ℕ := y' + a - 1
      have hx' : (x' : ℤ) = (k : ℤ) * (a - b) + a - 1 := by
        dsimp [x']
        omega
      let j : ℤ := (x' : ℤ) - x
      refine ⟨(x', y'), ?_, k, ?_⟩
      · rw [abTriangularNim_adj_iff]
        exact .inr ⟨i, j, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · rw [mem_abRectangle_iff]
        refine ⟨by omega, by omega, by omega, by omega⟩

private lemma abTriangularNim_dominating {a : ℕ} {b : ℤ} (ha : 0 < a) (hb : b < a) :
    ∀ p : ℕ × ℕ, ¬ (∃ k : ℕ, p ∈ abRectangle a b k) →
      ∃ q : ℕ × ℕ, (abTriangularNim a b).Adj p q ∧ ∃ k : ℕ, q ∈ abRectangle a b k := by
  rintro ⟨x, y⟩ hnot
  push Not at hnot
  rcases le_total x y with hxy | hyx
  · exact abTriangularNim_dominating_le ha hb hxy hnot
  · have hnot' : ∀ k : ℕ, (y, x) ∉ abRectangle a b k := fun k hk ↦
      hnot k (swap_mem_abRectangle_iff.mp hk)
    obtain ⟨q, hq, k, hqk⟩ := abTriangularNim_dominating_le ha hb hyx hnot'
    refine ⟨q.swap, ?_, k, swap_mem_abRectangle_iff.mpr hqk⟩
    have hq' := (abTriangularNim_swapIso a b).map_rel_iff.mpr hq
    simpa [abTriangularNim_swapIso_apply] using hq'

end Rectangles

section MainResults

/-- Characterization of normal-play P-positions for `$ab$-Triangular Nim`: for all `a : ℕ` with
`0 < a` and `b : ℤ` with `b < a`, a position `p` is a P-position of `abTriangularNim a b` if and
only if `p` belongs to `abRectangle a b k` for some `k : ℕ`. -/
theorem thm_abyama_abTriangular {a : ℕ} {b : ℤ} (ha : 0 < a) (hb : b < a) (p : ℕ × ℕ) :
    (abTriangularNim a b).IsPPosition (abTriangularNim_wellFounded_flip ha) p ↔
      ∃ k : ℕ, p ∈ abRectangle a b k :=
  Digraph.isPPosition_iff_of_kernel (abTriangularNim_wellFounded_flip ha)
    (abTriangularNim_stable hb) (abTriangularNim_dominating ha hb) p

/-- Characterization of normal-play P-positions for `$ab$-Yama Nim`: for `a : ℕ` with `0 < a` and
`b : ℤ` with `0 ≤ b` and `b < a`, a position `p` is a P-position of `abYamaNim a b` if and only if
`p` belongs to `abRectangle a b k` for some `k : ℕ`. -/
theorem thm_abyama_abYama {a : ℕ} {b : ℤ} (ha : 0 < a) (hb0 : 0 ≤ b) (hb : b < a) (p : ℕ × ℕ) :
    (abYamaNim a b).IsPPosition (abYamaNim_wellFounded_flip ha hb) p ↔
      ∃ k : ℕ, p ∈ abRectangle a b k := by
  refine Digraph.isPPosition_iff_of_kernel (abYamaNim_wellFounded_flip ha hb)
    (fun s t hs hst ↦ abTriangularNim_stable hb hs (abYamaNim_le_abTriangularNim hb hst))
    (abYamaNim_dominating ha hb0 hb) p

/-- In the literal second-disjunct variant `abTriangularNimLiteral 2 (-1)` from `main.tex:269`,
the position `(0, 4)` is a sink. -/
theorem abTriangularNimLiteral_two_negOne_isSink :
    (abTriangularNimLiteral 2 (-1)).IsSink (0, 4) := by
  rw [Digraph.isSink_iff]
  rintro ⟨q1, q2⟩ hq
  rw [abTriangularNimLiteral_adj_iff] at hq
  rcases hq with ⟨i, j, hai, hix, -, -, -, -⟩ | ⟨i, j, -, -, -, -, hq1, -⟩ <;> omega

/-- Separating counterexample for `abTriangularNimLiteral` showing that the literal typo
`(x + b, y - i)` in `main.tex:269` falsifies the rectangle P-position characterization: at
`a = 2`, `b = -1`, the position `(0, 4)` is a P-position outside `⋃ k, abRectangle 2 (-1) k`. -/
theorem exists_counterexample_abTriangularNimLiteral :
    ∃ (a : ℕ) (b : ℤ) (hwf : WellFounded (flip (abTriangularNimLiteral a b).Adj)) (p : ℕ × ℕ),
      0 < a ∧ b < a ∧
      (abTriangularNimLiteral a b).IsPPosition hwf p ∧ p ∉ ⋃ k : ℕ, abRectangle a b k := by
  refine ⟨2, -1, abTriangularNimLiteral_wellFounded_flip (by omega) (by omega), (0, 4),
    by omega, by omega, Digraph.isPPosition_of_isSink abTriangularNimLiteral_two_negOne_isSink, ?_⟩
  rw [Set.mem_iUnion]
  rintro ⟨k, hk⟩
  rw [mem_abRectangle_iff] at hk
  omega

/-- In `abYamaNim 2 (-1)`, the position `(0, 4)` is a sink. -/
theorem abYamaNim_two_negOne_isSink :
    (abYamaNim 2 (-1)).IsSink (0, 4) := by
  rw [Digraph.isSink_iff]
  rintro ⟨q1, q2⟩ hq
  rw [abYamaNim_adj_iff] at hq
  rcases hq with ⟨i, hai, hix, -, -⟩ | ⟨i, -, -, hq1, -⟩ <;> omega

/-- Sharpness of the hypothesis `0 ≤ b` in `thm_abyama_abYama`: at `a = 2`, `b = -1`, the position
`(0, 4)` is a P-position of `abYamaNim 2 (-1)` outside `⋃ k, abRectangle 2 (-1) k`. -/
theorem exists_counterexample_abYamaNim_of_neg :
    ∃ (a : ℕ) (b : ℤ) (hwf : WellFounded (flip (abYamaNim a b).Adj)) (p : ℕ × ℕ),
      0 < a ∧ b < 0 ∧ b < a ∧
      (abYamaNim a b).IsPPosition hwf p ∧ p ∉ ⋃ k : ℕ, abRectangle a b k := by
  refine ⟨2, -1, abYamaNim_wellFounded_flip (by omega) (by omega), (0, 4),
    by omega, by omega, by omega, Digraph.isPPosition_of_isSink abYamaNim_two_negOne_isSink, ?_⟩
  rw [Set.mem_iUnion]
  rintro ⟨k, hk⟩
  rw [mem_abRectangle_iff] at hk
  omega

end MainResults

end Papers.arxiv_2310_06610
