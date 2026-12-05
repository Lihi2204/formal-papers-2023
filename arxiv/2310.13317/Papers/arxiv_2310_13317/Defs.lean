module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajai Choudhry, Bibekananda Maji, "Finite
   sequences of integers expressible as sums of two squares", arXiv:2310.13317,
   https://arxiv.org/abs/2310.13317. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Core Definitions and Algebraic Identities for Sums of Two Squares

Core predicates and linear-system parameterizations used in Ajai Choudhry and Bibekananda Maji,
*Finite sequences of integers expressible as sums of two squares* (`arXiv:2310.13317`).

## Main declarations

* `Papers.arxiv_2310_13317.IsSumTwoSq`: predicate asserting that an integer is a sum of squares
  of two integers.
* `Papers.arxiv_2310_13317.IsSumTwoNonzeroSq`: predicate asserting that an integer is a sum of
  squares of two nonzero integers.
* `Papers.arxiv_2310_13317.not_isSumTwoSq_of_mod_four_eq_three`: modular obstruction showing that
  no integer congruent to `3` modulo `4` is a sum of two squares.
* `Papers.arxiv_2310_13317.xNum`, `Papers.arxiv_2310_13317.yNum`,
  `Papers.arxiv_2310_13317.u1Ansatz1`, `Papers.arxiv_2310_13317.u2Ansatz1`,
  `Papers.arxiv_2310_13317.v1Ansatz1`, `Papers.arxiv_2310_13317.v2Ansatz1`,
  `Papers.arxiv_2310_13317.u1Ansatz2`, `Papers.arxiv_2310_13317.u2Ansatz2`,
  `Papers.arxiv_2310_13317.v1Ansatz2`, `Papers.arxiv_2310_13317.v2Ansatz2`:
  the rational-linear system numerators and the two determinantal ansätze of Section 2.

## Source correspondence

* Section 1 (`main.tex`, lines 67–78): definitions of sums of two (nonzero) squares and the modulo
  `4` obstruction `n ≡ 3 (mod 4)`.
* Section 2 (`main.tex`, lines 85–118): Eqs. `\eqref{eqn}`–`\eqref{valuvtry2}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_13317

/-! ### Sums of two squares predicates -/

/-- An integer `n` is expressible as a sum of squares of two integers. -/
def IsSumTwoSq (n : ℤ) : Prop :=
  ∃ x y : ℤ, n = x ^ 2 + y ^ 2

/-- An integer `n` is expressible as a sum of squares of two nonzero integers. -/
def IsSumTwoNonzeroSq (n : ℤ) : Prop :=
  ∃ x y : ℤ, x ≠ 0 ∧ y ≠ 0 ∧ n = x ^ 2 + y ^ 2

theorem isSumTwoSq_iff {n : ℤ} : IsSumTwoSq n ↔ ∃ x y : ℤ, n = x ^ 2 + y ^ 2 :=
  Iff.rfl

theorem isSumTwoNonzeroSq_iff {n : ℤ} :
    IsSumTwoNonzeroSq n ↔ ∃ x y : ℤ, x ≠ 0 ∧ y ≠ 0 ∧ n = x ^ 2 + y ^ 2 :=
  Iff.rfl

/-- Every sum of two nonzero squares is in particular a sum of two squares. -/
theorem IsSumTwoNonzeroSq.isSumTwoSq {n : ℤ} (h : IsSumTwoNonzeroSq n) : IsSumTwoSq n := by
  rcases h with ⟨x, y, _, _, hxy⟩
  exact ⟨x, y, hxy⟩

/-- Construct `IsSumTwoNonzeroSq` from strictly positive square bases. -/
theorem isSumTwoNonzeroSq_of_pos {n x y : ℤ} (hx : 0 < x) (hy : 0 < y)
    (h : n = x ^ 2 + y ^ 2) : IsSumTwoNonzeroSq n :=
  ⟨x, y, hx.ne', hy.ne', h⟩

/-- Construct `IsSumTwoNonzeroSq` from nonzero square bases. -/
theorem isSumTwoNonzeroSq_of_ne_zero {n x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : n = x ^ 2 + y ^ 2) : IsSumTwoNonzeroSq n :=
  ⟨x, y, hx, hy, h⟩

/-- Zero is not a sum of two nonzero squares. -/
theorem not_isSumTwoNonzeroSq_zero : ¬IsSumTwoNonzeroSq 0 := by
  rintro ⟨x, y, hx, _, h⟩
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
  linarith

/-- Multiplying a sum of two nonzero squares by the square of a nonzero integer preserves the
property of being a sum of two nonzero squares. -/
theorem IsSumTwoNonzeroSq.mul_sq {n m : ℤ} (hn : IsSumTwoNonzeroSq n) (hm : m ≠ 0) :
    IsSumTwoNonzeroSq (m ^ 2 * n) := by
  rcases hn with ⟨x, y, hx, hy, hxy⟩
  refine ⟨m * x, m * y, mul_ne_zero hm hx, mul_ne_zero hm hy, ?_⟩
  rw [hxy]
  ring

/-- Any integer congruent to `3` modulo `4` cannot be written as a sum of two squares. -/
theorem not_isSumTwoSq_of_mod_four_eq_three {n : ℤ} (hn : n % 4 = 3) : ¬IsSumTwoSq n := by
  rintro ⟨x, y, rfl⟩
  have hx : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
    have hmod : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    rcases hmod with h | h | h | h
    · left; obtain ⟨q, rfl⟩ : ∃ q, x = 4 * q := ⟨x / 4, by omega⟩
      have : (4 * q) ^ 2 = 4 * (4 * q ^ 2) := by ring
      omega
    · right; obtain ⟨q, rfl⟩ : ∃ q, x = 4 * q + 1 := ⟨x / 4, by omega⟩
      have : (4 * q + 1) ^ 2 = 4 * (4 * q ^ 2 + 2 * q) + 1 := by ring
      omega
    · left; obtain ⟨q, rfl⟩ : ∃ q, x = 4 * q + 2 := ⟨x / 4, by omega⟩
      have : (4 * q + 2) ^ 2 = 4 * (4 * q ^ 2 + 4 * q + 1) := by ring
      omega
    · right; obtain ⟨q, rfl⟩ : ∃ q, x = 4 * q + 3 := ⟨x / 4, by omega⟩
      have : (4 * q + 3) ^ 2 = 4 * (4 * q ^ 2 + 6 * q + 2) + 1 := by ring
      omega
  have hy : y ^ 2 % 4 = 0 ∨ y ^ 2 % 4 = 1 := by
    have hmod : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
    rcases hmod with h | h | h | h
    · left; obtain ⟨q, rfl⟩ : ∃ q, y = 4 * q := ⟨y / 4, by omega⟩
      have : (4 * q) ^ 2 = 4 * (4 * q ^ 2) := by ring
      omega
    · right; obtain ⟨q, rfl⟩ : ∃ q, y = 4 * q + 1 := ⟨y / 4, by omega⟩
      have : (4 * q + 1) ^ 2 = 4 * (4 * q ^ 2 + 2 * q) + 1 := by ring
      omega
    · left; obtain ⟨q, rfl⟩ : ∃ q, y = 4 * q + 2 := ⟨y / 4, by omega⟩
      have : (4 * q + 2) ^ 2 = 4 * (4 * q ^ 2 + 4 * q + 1) := by ring
      omega
    · right; obtain ⟨q, rfl⟩ : ∃ q, y = 4 * q + 3 := ⟨y / 4, by omega⟩
      have : (4 * q + 3) ^ 2 = 4 * (4 * q ^ 2 + 6 * q + 2) + 1 := by ring
      omega
  omega

/-- If `n, n + 1, n + 2` are all sums of two squares, then `n + 3` is not a sum of two squares
(Section 1, line 75). -/
theorem not_isSumTwoSq_add_three_of_consec {n : ℤ} (h0 : IsSumTwoSq n)
    (h1 : IsSumTwoSq (n + 1)) (h2 : IsSumTwoSq (n + 2)) : ¬IsSumTwoSq (n + 3) := by
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · apply not_isSumTwoSq_of_mod_four_eq_three
    omega
  · exfalso
    apply not_isSumTwoSq_of_mod_four_eq_three (n := n + 2) (by omega)
    exact h2
  · exfalso
    apply not_isSumTwoSq_of_mod_four_eq_three (n := n + 1) (by omega)
    exact h1
  · exfalso
    exact not_isSumTwoSq_of_mod_four_eq_three h h0

/-! ### Linear-system numerators and determinantal ansätze (Section 2) -/

/-- Numerator of `x` in the linear system `\eqref{valxy}` before dividing by
`2 * (u₁ * v₂ - u₂ * v₁)`. -/
def xNum (h k u₁ u₂ v₁ v₂ : ℤ) : ℤ :=
  -(u₁ ^ 2 * v₂ + u₂ ^ 2 * v₂ - u₂ * v₁ ^ 2 - u₂ * v₂ ^ 2 - h * v₂ + k * u₂)

/-- Numerator of `y` in the linear system `\eqref{valxy}` before dividing by
`2 * (u₁ * v₂ - u₂ * v₁)`. -/
def yNum (h k u₁ u₂ v₁ v₂ : ℤ) : ℤ :=
  u₁ ^ 2 * v₁ - u₁ * v₁ ^ 2 - u₁ * v₂ ^ 2 + u₂ ^ 2 * v₁ - h * v₁ + k * u₁

theorem xNum_def (h k u₁ u₂ v₁ v₂ : ℤ) :
    xNum h k u₁ u₂ v₁ v₂ =
      -(u₁ ^ 2 * v₂ + u₂ ^ 2 * v₂ - u₂ * v₁ ^ 2 - u₂ * v₂ ^ 2 - h * v₂ + k * u₂) :=
  rfl

theorem yNum_def (h k u₁ u₂ v₁ v₂ : ℤ) :
    yNum h k u₁ u₂ v₁ v₂ =
      u₁ ^ 2 * v₁ - u₁ * v₁ ^ 2 - u₁ * v₂ ^ 2 + u₂ ^ 2 * v₁ - h * v₁ + k * u₁ :=
  rfl

/-- Exact polynomial identity linking `(x, y)` with `xNum` and `yNum` in Eqs. `\eqref{eqh}` and
`\eqref{eqk}` when `xNum = d * x` and `yNum = d * y` where `d = 2 * (u₁ * v₂ - u₂ * v₁)`. -/
theorem linear_system_identities {h k u₁ u₂ v₁ v₂ x y : ℤ}
    (hd : u₁ * v₂ - u₂ * v₁ ≠ 0)
    (hx : xNum h k u₁ u₂ v₁ v₂ = 2 * (u₁ * v₂ - u₂ * v₁) * x)
    (hy : yNum h k u₁ u₂ v₁ v₂ = 2 * (u₁ * v₂ - u₂ * v₁) * y) :
    (x ^ 2 + y ^ 2) + h = (x + u₁) ^ 2 + (y + u₂) ^ 2 ∧
      (x ^ 2 + y ^ 2) + k = (x + v₁) ^ 2 + (y + v₂) ^ 2 := by
  have h2d : 2 * (u₁ * v₂ - u₂ * v₁) ≠ 0 := mul_ne_zero two_ne_zero hd
  have h1 : 2 * (u₁ * v₂ - u₂ * v₁) * (u₁ ^ 2 + 2 * u₁ * x + u₂ ^ 2 + 2 * u₂ * y - h) = 0 := by
    calc
      2 * (u₁ * v₂ - u₂ * v₁) * (u₁ ^ 2 + 2 * u₁ * x + u₂ ^ 2 + 2 * u₂ * y - h)
        = (u₁ ^ 2 + u₂ ^ 2 - h) * (2 * (u₁ * v₂ - u₂ * v₁)) +
            2 * u₁ * (2 * (u₁ * v₂ - u₂ * v₁) * x) +
            2 * u₂ * (2 * (u₁ * v₂ - u₂ * v₁) * y) := by ring
      _ = (u₁ ^ 2 + u₂ ^ 2 - h) * (2 * (u₁ * v₂ - u₂ * v₁)) +
            2 * u₁ * xNum h k u₁ u₂ v₁ v₂ + 2 * u₂ * yNum h k u₁ u₂ v₁ v₂ := by rw [hx, hy]
      _ = 0 := by simp only [xNum, yNum]; ring
  have h2 : 2 * (u₁ * v₂ - u₂ * v₁) * (v₁ ^ 2 + 2 * v₁ * x + v₂ ^ 2 + 2 * v₂ * y - k) = 0 := by
    calc
      2 * (u₁ * v₂ - u₂ * v₁) * (v₁ ^ 2 + 2 * v₁ * x + v₂ ^ 2 + 2 * v₂ * y - k)
        = (v₁ ^ 2 + v₂ ^ 2 - k) * (2 * (u₁ * v₂ - u₂ * v₁)) +
            2 * v₁ * (2 * (u₁ * v₂ - u₂ * v₁) * x) +
            2 * v₂ * (2 * (u₁ * v₂ - u₂ * v₁) * y) := by ring
      _ = (v₁ ^ 2 + v₂ ^ 2 - k) * (2 * (u₁ * v₂ - u₂ * v₁)) +
            2 * v₁ * xNum h k u₁ u₂ v₁ v₂ + 2 * v₂ * yNum h k u₁ u₂ v₁ v₂ := by rw [hx, hy]
      _ = 0 := by simp only [xNum, yNum]; ring
  have heqh : u₁ ^ 2 + 2 * u₁ * x + u₂ ^ 2 + 2 * u₂ * y - h = 0 :=
    (mul_eq_zero.mp h1).resolve_left h2d
  have heqk : v₁ ^ 2 + 2 * v₁ * x + v₂ ^ 2 + 2 * v₂ * y - k = 0 :=
    (mul_eq_zero.mp h2).resolve_left h2d
  exact ⟨by linarith [show (x + u₁) ^ 2 + (y + u₂) ^ 2 =
    x ^ 2 + y ^ 2 + (u₁ ^ 2 + 2 * u₁ * x + u₂ ^ 2 + 2 * u₂ * y) by ring],
    by linarith [show (x + v₁) ^ 2 + (y + v₂) ^ 2 =
      x ^ 2 + y ^ 2 + (v₁ ^ 2 + 2 * v₁ * x + v₂ ^ 2 + 2 * v₂ * y) by ring]⟩

/-- First determinantal ansatz `u₁ = f * t + 1` in `\eqref{valuvtry1}`. -/
def u1Ansatz1 (f t : ℤ) : ℤ := f * t + 1

theorem u1Ansatz1_def (f t : ℤ) : u1Ansatz1 f t = f * t + 1 := rfl

/-- First determinantal ansatz `u₂ = t` in `\eqref{valuvtry1}`. -/
def u2Ansatz1 (t : ℤ) : ℤ := t

theorem u2Ansatz1_def (t : ℤ) : u2Ansatz1 t = t := rfl

/-- First determinantal ansatz `v₁ = f * g * t + f + g` in `\eqref{valuvtry1}`. -/
def v1Ansatz1 (f g t : ℤ) : ℤ := f * g * t + f + g

theorem v1Ansatz1_def (f g t : ℤ) : v1Ansatz1 f g t = f * g * t + f + g := rfl

/-- First determinantal ansatz `v₂ = g * t + 1` in `\eqref{valuvtry1}`. -/
def v2Ansatz1 (g t : ℤ) : ℤ := g * t + 1

theorem v2Ansatz1_def (g t : ℤ) : v2Ansatz1 g t = g * t + 1 := rfl

/-- Determinant identity `u₁ * v₂ - u₂ * v₁ = 1` for `\eqref{valuvtry1}`. -/
theorem det_ansatz1 (f g t : ℤ) :
    u1Ansatz1 f t * v2Ansatz1 g t - u2Ansatz1 t * v1Ansatz1 f g t = 1 := by
  rw [u1Ansatz1_def, u2Ansatz1_def, v1Ansatz1_def, v2Ansatz1_def]
  ring

/-- Second determinantal ansatz `u₁ = f * t + 1` in `\eqref{valuvtry2}`. -/
def u1Ansatz2 (f t : ℤ) : ℤ := f * t + 1

theorem u1Ansatz2_def (f t : ℤ) : u1Ansatz2 f t = f * t + 1 := rfl

/-- Second determinantal ansatz `u₂ = t` in `\eqref{valuvtry2}`. -/
def u2Ansatz2 (t : ℤ) : ℤ := t

theorem u2Ansatz2_def (t : ℤ) : u2Ansatz2 t = t := rfl

/-- Second determinantal ansatz `v₁ = f * g * t + 2 * f + g` in `\eqref{valuvtry2}`. -/
def v1Ansatz2 (f g t : ℤ) : ℤ := f * g * t + 2 * f + g

theorem v1Ansatz2_def (f g t : ℤ) : v1Ansatz2 f g t = f * g * t + 2 * f + g := rfl

/-- Second determinantal ansatz `v₂ = g * t + 2` in `\eqref{valuvtry2}`. -/
def v2Ansatz2 (g t : ℤ) : ℤ := g * t + 2

theorem v2Ansatz2_def (g t : ℤ) : v2Ansatz2 g t = g * t + 2 := rfl

/-- Determinant identity `u₁ * v₂ - u₂ * v₁ = 2` for `\eqref{valuvtry2}`. -/
theorem det_ansatz2 (f g t : ℤ) :
    u1Ansatz2 f t * v2Ansatz2 g t - u2Ansatz2 t * v1Ansatz2 f g t = 2 := by
  rw [u1Ansatz2_def, u2Ansatz2_def, v1Ansatz2_def, v2Ansatz2_def]
  ring

/-- Any subset of `ℤ` containing elements strictly larger than every integer bound is infinite. -/
theorem set_infinite_of_unbounded_above {S : Set ℤ}
    (h : ∀ B : ℤ, ∃ n ∈ S, B < n) : S.Infinite := by
  intro hfin
  obtain ⟨M, hM⟩ := hfin.bddAbove
  obtain ⟨n, hnS, hMn⟩ := h M
  exact not_lt.mpr (hM hnS) hMn

end Papers.arxiv_2310_13317
