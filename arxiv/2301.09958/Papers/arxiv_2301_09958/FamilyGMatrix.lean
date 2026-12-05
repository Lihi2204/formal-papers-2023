module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yining Hu, "Algebraic automatic continued
   fractions in characteristic $2$ II", arXiv:2301.09958 (v1), https://arxiv.org/abs/2301.09958.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Characteristic-$2$ Matrix Recurrence Theory for Family $\mathcal{G}$

This module develops the algebraic $2 \times 2$ matrix recurrence theory over arbitrary commutative
rings and fields of characteristic $2$ underlying Section 3 of Yining Hu, *Algebraic automatic
continued fractions in characteristic $2$ II* (`arXiv:2301.09958v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2301.09958».digitParity`, `Papers.«arxiv-2301.09958».expE`: binary-word digit
  parity $t(s) \in \mathbb{F}_2$ and inductively defined exponent $e(s) \in \mathbb{N}$ with
  upper bound $e(s) \le 2^{|s|} - 1$ and parity characterization.
- `Papers.«arxiv-2301.09958».matM₁`, `Papers.«arxiv-2301.09958».matW₁`,
  `Papers.«arxiv-2301.09958».matMPair`, `Papers.«arxiv-2301.09958».matM`,
  `Papers.«arxiv-2301.09958».matW`, `Papers.«arxiv-2301.09958».detD`,
  `Papers.«arxiv-2301.09958».traceR`, `Papers.«arxiv-2301.09958».coMat`,
  `Papers.«arxiv-2301.09958».coInv`: coupled matrix iterates $m_{1s}, w_{1s}$, determinant
  $d = \det(m_1)$, trace $r = \mathrm{tr}(m_1)$, commutator matrix $co = m_1 + w_1 + r I$, its
  characteristic-$2$ inverse, and the $11$ characteristic-$2$ matrix identities.
- `Papers.«arxiv-2301.09958».coeffC`, `Papers.«arxiv-2301.09958».scaleFactor`,
  `Papers.«arxiv-2301.09958».matM_eq_of_digitParity_false`,
  `Papers.«arxiv-2301.09958».matM_eq_of_digitParity_true`,
  `Papers.«arxiv-2301.09958».matM_eq_of_digitParity_false_field`,
  `Papers.«arxiv-2301.09958».matM_eq_of_digitParity_true_field`: coefficient matrices $c_j(s)$,
  renormalization factor $r^{2^{|s|}-1-e(s)} co^{e(s)}$, and closed-form matrix recurrence
  expansions over commutative rings and fields of characteristic $2$.
- `Papers.«arxiv-2301.09958».matM_true_true_eq`,
  `Papers.«arxiv-2301.09958».matM_true_false_true_eq`: explicit closed-form matrix relations for
  the words $[1, 1]$ and $[1, 0, 1]$.

## Source correspondence

In `article3.tex` (`arXiv:2301.09958v1`):

- Subsection 3.1 (lines 499–615): Example 1 Thue–Morse key matrix relation Eq. $(\star)$
  (`\label{eq:tmkey}`, line 522) and Example 2 period-$3$ key matrix relation Eq. $(\diamondsuit)$
  (`\label{eq:eg2key}`, line 582).
- Subsection 3.2 (lines 633–815): characteristic-$2$ matrix identities, binary-word digit parity
  and exponent `expE`, and Proposition 3.1 (`\label{prop:main}`, Eqs. `\label{lem:eg}`–
  `\label{lem:eg4}`).
-/

public section

namespace Papers.arxiv_2301_09958

section BinaryWordExponent

/-- Parity `t(s) : Bool` of the number of `true` (`1`) digits in a binary word `s : List Bool`. -/
def digitParity (s : List Bool) : Bool := s.foldl Bool.xor false

lemma digitParity_def (s : List Bool) : digitParity s = s.foldl Bool.xor false := by rfl

/-- The empty binary word has `false` (`0`) digit parity. -/
@[simp, grind =]
theorem digitParity_nil : digitParity [] = false := by rfl

/-- A singleton binary word `[b]` has digit parity `b`. -/
@[simp, grind =]
theorem digitParity_singleton (b : Bool) : digitParity [b] = b := by
  cases b <;> rfl

/-- Appending a single bit `b` updates `digitParity` by `Bool.xor`. -/
theorem digitParity_concat (s : List Bool) (b : Bool) :
    digitParity (s ++ [b]) = Bool.xor (digitParity s) b := by
  rw [digitParity_def, List.foldl_append]; rfl

/-- Digit parity of a word concatenation equals the exclusive-or of the two parities. -/
theorem digitParity_append (s₁ s₂ : List Bool) :
    digitParity (s₁ ++ s₂) = Bool.xor (digitParity s₁) (digitParity s₂) := by
  induction s₂ using List.reverseRecOn with
  | nil => simp [digitParity]
  | append_singleton t b ih =>
    rw [← List.append_assoc, digitParity_concat, ih, digitParity_concat]
    cases digitParity s₁ <;> cases digitParity t <;> cases b <;> rfl

/-- A binary word has `false` digit parity if and only if it has an even number of `true` bits. -/
theorem digitParity_eq_false_iff_even_count (s : List Bool) :
    digitParity s = false ↔ Even (s.count true) := by
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton t b ih =>
    rw [digitParity_concat, List.count_append]
    cases b
    · simp only [List.count_singleton, Bool.xor_false]
      simpa using ih
    · simp only [List.count_singleton, beq_self_eq_true, ↓reduceIte, Bool.xor_true,
        Bool.not_eq_false']
      rw [Nat.even_add_one]
      cases h : digitParity t
      · simp [ih.mp h]
      · simp [ih.not.mp (by simp [h])]

/-- A binary word has `true` digit parity if and only if it has an odd number of `true` bits. -/
theorem digitParity_eq_true_iff_odd_count (s : List Bool) :
    digitParity s = true ↔ Odd (s.count true) := by
  have hiff := not_congr (digitParity_eq_false_iff_even_count s)
  simpa [Bool.eq_true_eq_not_eq_false, Nat.not_even_iff_odd] using hiff

private def expEStep (p : Bool × ℕ) (b : Bool) : Bool × ℕ :=
  let p' := Bool.xor p.1 b
  (p', 2 * p.2 + if p' then 1 else 0)

private theorem foldl_expEStep (s : List Bool) :
    s.foldl expEStep (false, 0) = (digitParity s, (s.foldl expEStep (false, 0)).2) := by
  induction s using List.reverseRecOn with
  | nil => rfl
  | append_singleton t b ih =>
    rw [List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, expEStep, digitParity_concat]

/-- Inductively defined exponent `e(s) : ℕ`, with `e([]) = 0` and
`e(s ++ [b]) = 2 * e(s) + (if digitParity (s ++ [b]) then 1 else 0)`. -/
def expE (s : List Bool) : ℕ :=
  (s.foldl (fun (p : Bool × ℕ) b ↦ (Bool.xor p.1 b, 2 * p.2 + if Bool.xor p.1 b then 1 else 0))
    (false, 0)).2

lemma expE_def (s : List Bool) :
    expE s =
      (s.foldl (fun (p : Bool × ℕ) b ↦ (Bool.xor p.1 b, 2 * p.2 + if Bool.xor p.1 b then 1 else 0))
        (false, 0)).2 := by rfl

/-- The empty binary word has exponent `expE [] = 0`. -/
@[simp, grind =]
theorem expE_nil : expE [] = 0 := by rfl

/-- Recurrence step for `expE` upon appending a single bit `b`. -/
theorem expE_concat (s : List Bool) (b : Bool) :
    expE (s ++ [b]) = 2 * expE s + if digitParity (s ++ [b]) then 1 else 0 := by
  change ((s ++ [b]).foldl expEStep (false, 0)).2 = _
  rw [List.foldl_append, foldl_expEStep]
  simp only [List.foldl_cons, List.foldl_nil, expEStep, digitParity_concat]
  rfl

/-- Exponent `expE [b]` of a singleton binary word. -/
@[simp, grind =]
theorem expE_singleton (b : Bool) : expE [b] = if b then 1 else 0 := by
  simpa using expE_concat [] b

/-- Upper bound $e(s) \le 2^{|s|} - 1$ for every binary word `s`. -/
theorem expE_le_two_pow_sub_one (s : List Bool) : expE s ≤ 2 ^ s.length - 1 := by
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton t b ih =>
    rw [expE_concat, List.length_append, List.length_singleton, pow_succ']
    have hpow : 1 ≤ 2 ^ t.length := Nat.one_le_two_pow
    cases digitParity (t ++ [b]) <;> simp <;> omega

/-- Upper bound $e(s(j)) \le 2^j - 1$ for any prefix of length $j \le |s|$. -/
theorem two_pow_sub_expE_take_ge {s : List Bool} {j : ℕ} (hj : j ≤ s.length) :
    expE (s.take j) ≤ 2 ^ j - 1 := by
  have h := expE_le_two_pow_sub_one (s.take j)
  rwa [List.length_take, Nat.min_eq_left hj] at h

/-- The exponent `expE s` is even if and only if `digitParity s = false`. -/
theorem even_expE_iff (s : List Bool) : Even (expE s) ↔ digitParity s = false := by
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton t b _ =>
    rw [expE_concat]
    cases h : digitParity (t ++ [b]) <;> simp

/-- The exponent `expE s` is odd if and only if `digitParity s = true`. -/
theorem odd_expE_iff (s : List Bool) : Odd (expE s) ↔ digitParity s = true := by
  have hiff := not_congr (even_expE_iff s)
  simpa [Nat.not_even_iff_odd, Bool.eq_true_eq_not_eq_false] using hiff

/-- Prefix recurrence $e(s(j + 1)) = 2 e(s(j)) + t(s(j + 1))$ for $j < |s|$. -/
theorem expE_take_succ {s : List Bool} {j : ℕ} (hj : j < s.length) :
    expE (s.take (j + 1)) =
      2 * expE (s.take j) + if digitParity (s.take (j + 1)) then 1 else 0 := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, expE_concat]

end BinaryWordExponent

section CharTwoMatrixRelations

variable {R : Type*} [CommRing R]

/-- Base matrix $m_1 = w_0 m_0$. -/
def matM₁ (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R := w₀ * m₀

/-- Base matrix $w_1 = m_0 w_0$. -/
def matW₁ (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R := m₀ * w₀

lemma matM₁_def (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) : matM₁ m₀ w₀ = w₀ * m₀ := by rfl
lemma matW₁_def (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) : matW₁ m₀ w₀ = m₀ * w₀ := by rfl

private def matStep (p : Matrix (Fin 2) (Fin 2) R × Matrix (Fin 2) (Fin 2) R) (b : Bool) :
    Matrix (Fin 2) (Fin 2) R × Matrix (Fin 2) (Fin 2) R :=
  if b then (p.2 * p.1, p.1 * p.2) else (p.1 * p.1, p.2 * p.2)

/-- Coupled matrix pair $(m_{1s}, w_{1s})$ generated from $(m_1, w_1)$ by a binary word `s`. -/
def matMPair (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (s : List Bool) :
    Matrix (Fin 2) (Fin 2) R × Matrix (Fin 2) (Fin 2) R :=
  s.foldl matStep (matM₁ m₀ w₀, matW₁ m₀ w₀)

/-- First matrix iterate $m_{1s}$. -/
def matM (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (s : List Bool) : Matrix (Fin 2) (Fin 2) R :=
  (matMPair m₀ w₀ s).1

/-- Second matrix iterate $w_{1s}$. -/
def matW (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (s : List Bool) : Matrix (Fin 2) (Fin 2) R :=
  (matMPair m₀ w₀ s).2

lemma matM_def (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (s : List Bool) :
    matM m₀ w₀ s = (matMPair m₀ w₀ s).1 := by rfl

lemma matW_def (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (s : List Bool) :
    matW m₀ w₀ s = (matMPair m₀ w₀ s).2 := by rfl

/-- On the empty word, `matMPair` evaluates to the base pair `(matM₁ m₀ w₀, matW₁ m₀ w₀)`. -/
@[simp, grind =]
theorem matMPair_nil (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) :
    matMPair m₀ w₀ [] = (matM₁ m₀ w₀, matW₁ m₀ w₀) := by rfl

/-- On the empty word, `matM` evaluates to `matM₁ m₀ w₀`. -/
@[simp, grind =]
theorem matM_nil (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) : matM m₀ w₀ [] = matM₁ m₀ w₀ := by rfl

/-- On the empty word, `matW` evaluates to `matW₁ m₀ w₀`. -/
@[simp, grind =]
theorem matW_nil (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) : matW m₀ w₀ [] = matW₁ m₀ w₀ := by rfl

/-- Appending `false` (`0`) squares `matM`: $m_{1s0} = m_{1s}^2$. -/
theorem matM_concat_false (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (s : List Bool) :
    matM m₀ w₀ (s ++ [false]) = matM m₀ w₀ s * matM m₀ w₀ s := by
  simp [matM_def, matMPair, List.foldl_append, matStep]

/-- Appending `true` (`1`) multiplies `matW` on the left of `matM`: $m_{1s1} = w_{1s} m_{1s}$. -/
theorem matM_concat_true (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (s : List Bool) :
    matM m₀ w₀ (s ++ [true]) = matW m₀ w₀ s * matM m₀ w₀ s := by
  simp [matM_def, matW_def, matMPair, List.foldl_append, matStep]

/-- Appending `false` (`0`) squares `matW`: $w_{1s0} = w_{1s}^2$. -/
theorem matW_concat_false (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (s : List Bool) :
    matW m₀ w₀ (s ++ [false]) = matW m₀ w₀ s * matW m₀ w₀ s := by
  simp [matW_def, matMPair, List.foldl_append, matStep]

/-- Appending `true` (`1`) multiplies `matM` on the left of `matW`: $w_{1s1} = m_{1s} w_{1s}$. -/
theorem matW_concat_true (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (s : List Bool) :
    matW m₀ w₀ (s ++ [true]) = matM m₀ w₀ s * matW m₀ w₀ s := by
  simp [matM_def, matW_def, matMPair, List.foldl_append, matStep]

/-- Swapping the initial matrices `m₀` and `w₀` swaps the components of `matMPair`. -/
theorem matMPair_swap (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (s : List Bool) :
    matMPair w₀ m₀ s = (matMPair m₀ w₀ s).swap := by
  induction s using List.reverseRecOn with
  | nil => simp [matM₁, matW₁]
  | append_singleton t b ih =>
    simp only [matMPair, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [ih]; cases b <;> rfl

/-- Swapping `m₀` and `w₀` turns `matM` into `matW`. -/
theorem matM_swap (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (s : List Bool) :
    matM w₀ m₀ s = matW m₀ w₀ s :=
  congrArg Prod.fst (matMPair_swap m₀ w₀ s)

/-- Swapping `m₀` and `w₀` turns `matW` into `matM`. -/
theorem matW_swap (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (s : List Bool) :
    matW w₀ m₀ s = matM m₀ w₀ s :=
  congrArg Prod.snd (matMPair_swap m₀ w₀ s)

/-- Shifting base matrices to `(matM m₀ w₀ s.dropLast, matW m₀ w₀ s.dropLast)` when `s` ends in
`true` prepends `s` to the word argument of `matMPair`. -/
theorem matMPair_shift_of_last_true (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) {s : List Bool}
    (hs : s.getLast? = some true) (t : List Bool) :
    matMPair (matM m₀ w₀ s.dropLast) (matW m₀ w₀ s.dropLast) t =
      matMPair m₀ w₀ (s ++ t) := by
  have hs_ne : s ≠ [] := fun h ↦ by simp [h] at hs
  have hs_eq : s.dropLast ++ [true] = s := by
    have h1 := List.dropLast_concat_getLast hs_ne
    have h2 : s.getLast hs_ne = true := by
      rw [List.getLast?_eq_some_getLast hs_ne] at hs; exact Option.some.inj hs
    rwa [h2] at h1
  have hinit :
      (matM₁ (matM m₀ w₀ s.dropLast) (matW m₀ w₀ s.dropLast),
        matW₁ (matM m₀ w₀ s.dropLast) (matW m₀ w₀ s.dropLast)) =
      matMPair m₀ w₀ s := by
    apply Prod.ext
    · change matW m₀ w₀ s.dropLast * matM m₀ w₀ s.dropLast = matM m₀ w₀ s
      rw [← matM_concat_true, hs_eq]
    · change matM m₀ w₀ s.dropLast * matW m₀ w₀ s.dropLast = matW m₀ w₀ s
      rw [← matW_concat_true, hs_eq]
  change t.foldl matStep _ = (s ++ t).foldl matStep _
  rw [hinit, List.foldl_append]; rfl

/-- First-component shift identity for `matM` when `s` ends in `true`. -/
theorem matM_shift_of_last_true (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) {s : List Bool}
    (hs : s.getLast? = some true) (t : List Bool) :
    matM (matM m₀ w₀ s.dropLast) (matW m₀ w₀ s.dropLast) t = matM m₀ w₀ (s ++ t) :=
  congrArg Prod.fst (matMPair_shift_of_last_true m₀ w₀ hs t)

/-- Second-component shift identity for `matW` when `s` ends in `true`. -/
theorem matW_shift_of_last_true (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) {s : List Bool}
    (hs : s.getLast? = some true) (t : List Bool) :
    matW (matM m₀ w₀ s.dropLast) (matW m₀ w₀ s.dropLast) t = matW m₀ w₀ (s ++ t) :=
  congrArg Prod.snd (matMPair_shift_of_last_true m₀ w₀ hs t)

/-- Determinant scalar $d = \det(m_1)$. -/
def detD (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) : R := (matM₁ m₀ w₀).det

/-- Trace scalar $r = \mathrm{tr}(m_1)$. -/
def traceR (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) : R := (matM₁ m₀ w₀).trace

/-- Commutator matrix $co = m_1 + w_1 + r I$. -/
def coMat (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  matM₁ m₀ w₀ + matW₁ m₀ w₀ + Matrix.scalar (Fin 2) (traceR m₀ w₀)

lemma detD_def (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) : detD m₀ w₀ = (matM₁ m₀ w₀).det := by rfl
lemma traceR_def (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) : traceR m₀ w₀ = (matM₁ m₀ w₀).trace := by rfl
lemma coMat_def (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) :
    coMat m₀ w₀ = matM₁ m₀ w₀ + matW₁ m₀ w₀ + Matrix.scalar (Fin 2) (traceR m₀ w₀) := by rfl

/-- Equality of determinants $\det(m_1) = \det(w_1)$. -/
theorem det_matM₁_eq_det_matW₁ (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) :
    (matM₁ m₀ w₀).det = (matW₁ m₀ w₀).det := by
  simp [matM₁, matW₁, Matrix.det_mul, mul_comm]

/-- Equality of traces $\mathrm{tr}(m_1) = \mathrm{tr}(w_1)$. -/
theorem trace_matM₁_eq_trace_matW₁ (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) :
    (matM₁ m₀ w₀).trace = (matW₁ m₀ w₀).trace := by
  rw [matM₁_def, matW₁_def, Matrix.trace_mul_comm]

/-- Symmetry of `detD` under swapping `m₀` and `w₀`. -/
theorem detD_swap (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) : detD w₀ m₀ = detD m₀ w₀ := by
  simpa [detD_def, matM₁_def, matW₁_def] using (det_matM₁_eq_det_matW₁ m₀ w₀).symm

/-- Symmetry of `traceR` under swapping `m₀` and `w₀`. -/
theorem traceR_swap (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) : traceR w₀ m₀ = traceR m₀ w₀ := by
  simpa [traceR_def, matM₁_def, matW₁_def] using (trace_matM₁_eq_trace_matW₁ m₀ w₀).symm

/-- Symmetry of `coMat` under swapping `m₀` and `w₀`. -/
theorem coMat_swap (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) : coMat w₀ m₀ = coMat m₀ w₀ := by
  simp only [coMat_def, traceR_swap, matM₁_def, matW₁_def]; abel

private lemma scalar_eq_smul_one (r : R) :
    Matrix.scalar (Fin 2) r = r • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]

private lemma scalar_mul_mat (r : R) (M : Matrix (Fin 2) (Fin 2) R) :
    Matrix.scalar (Fin 2) r * M = r • M := by
  rw [scalar_eq_smul_one, smul_mul_assoc, one_mul]

private lemma mat_mul_scalar (M : Matrix (Fin 2) (Fin 2) R) (r : R) :
    M * Matrix.scalar (Fin 2) r = r • M := by
  rw [scalar_eq_smul_one, mul_smul_comm, mul_one]

section CharTwoRelations

variable [CharP R 2]

private lemma two_mul_eq_zero' (x : R) : x + x = 0 := CharTwo.add_self_eq_zero x

private lemma mat_add_self (M : Matrix (Fin 2) (Fin 2) R) : M + M = 0 := by
  ext i j; simp [two_mul_eq_zero']

private lemma fin_two_sq (A : Matrix (Fin 2) (Fin 2) R) :
    A ^ 2 = A.trace • A + Matrix.scalar (Fin 2) A.det := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [sq, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.scalar_apply,
      Matrix.trace, Matrix.diag, Matrix.det_fin_two, Fin.sum_univ_two, smul_eq_mul,
      CharTwo.sub_eq_add]
  · simp only [Matrix.diagonal_apply_eq]
    calc
      A 0 0 * A 0 0 + A 0 1 * A 1 0
          = A 0 0 * A 0 0 + (A 0 0 * A 1 1 + A 0 0 * A 1 1) + A 0 1 * A 1 0 := by
            rw [two_mul_eq_zero', add_zero]
      _ = (A 0 0 + A 1 1) * A 0 0 + (A 0 0 * A 1 1 + A 0 1 * A 1 0) := by ring
  · simp; ring
  · simp; ring
  · simp only [Matrix.diagonal_apply_eq]
    calc
      A 1 0 * A 0 1 + A 1 1 * A 1 1
          = A 1 1 * A 1 1 + (A 0 0 * A 1 1 + A 0 0 * A 1 1) + A 1 0 * A 0 1 := by
            rw [two_mul_eq_zero', add_zero, add_comm]
      _ = (A 0 0 + A 1 1) * A 1 1 + (A 0 0 * A 1 1 + A 0 1 * A 1 0) := by ring

/-- In characteristic $2$, the commutator matrix `coMat m₀ w₀` has trace zero. -/
theorem trace_coMat (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) : (coMat m₀ w₀).trace = 0 := by
  rw [coMat_def, Matrix.trace_add, Matrix.trace_add, scalar_eq_smul_one, Matrix.trace_smul,
    Matrix.trace_one]
  simp only [Fintype.card_fin, smul_eq_mul, Nat.cast_ofNat, CharTwo.two_eq_zero, mul_zero,
    add_zero]
  rw [trace_matM₁_eq_trace_matW₁, two_mul_eq_zero']

/-- In characteristic $2$, `coMat m₀ w₀ ^ 2` equals the scalar matrix $\det(co) I$. -/
theorem coMat_sq_eq_scalar_det (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) :
    coMat m₀ w₀ ^ 2 = Matrix.scalar (Fin 2) (coMat m₀ w₀).det := by
  rw [fin_two_sq, trace_coMat, zero_smul, zero_add]

/-- In characteristic $2$, $\det(co) = \mathrm{tr}(m_{11})$. -/
theorem det_coMat_eq_trace_matM_true (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) :
    (coMat m₀ w₀).det = (matM m₀ w₀ [true]).trace := by
  set A := matM₁ m₀ w₀
  set B := matW₁ m₀ w₀
  have hdet : A 0 0 * A 1 1 + A 0 1 * A 1 0 = B 0 0 * B 1 1 + B 0 1 * B 1 0 := by
    simpa [A, B, Matrix.det_fin_two, CharTwo.sub_eq_add] using det_matM₁_eq_det_matW₁ m₀ w₀
  have h00 : coMat m₀ w₀ 0 0 = B 0 0 + A 1 1 := by
    simp only [coMat_def, traceR_def, A, B, Matrix.add_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply_eq, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    calc
      matM₁ m₀ w₀ 0 0 + matW₁ m₀ w₀ 0 0 + (matM₁ m₀ w₀ 0 0 + matM₁ m₀ w₀ 1 1)
          = (matM₁ m₀ w₀ 0 0 + matM₁ m₀ w₀ 0 0) + (matW₁ m₀ w₀ 0 0 + matM₁ m₀ w₀ 1 1) := by abel
      _ = matW₁ m₀ w₀ 0 0 + matM₁ m₀ w₀ 1 1 := by rw [two_mul_eq_zero', zero_add]
  have h11 : coMat m₀ w₀ 1 1 = B 1 1 + A 0 0 := by
    simp only [coMat_def, traceR_def, A, B, Matrix.add_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply_eq, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    calc
      matM₁ m₀ w₀ 1 1 + matW₁ m₀ w₀ 1 1 + (matM₁ m₀ w₀ 0 0 + matM₁ m₀ w₀ 1 1)
          = (matM₁ m₀ w₀ 1 1 + matM₁ m₀ w₀ 1 1) + (matW₁ m₀ w₀ 1 1 + matM₁ m₀ w₀ 0 0) := by abel
      _ = matW₁ m₀ w₀ 1 1 + matM₁ m₀ w₀ 0 0 := by rw [two_mul_eq_zero', zero_add]
  have h01 : coMat m₀ w₀ 0 1 = A 0 1 + B 0 1 := by simp [coMat_def, A, B, Matrix.scalar_apply]
  have h10 : coMat m₀ w₀ 1 0 = A 1 0 + B 1 0 := by simp [coMat_def, A, B, Matrix.scalar_apply]
  rw [Matrix.det_fin_two, CharTwo.sub_eq_add, h00, h11, h01, h10]
  have htr_ba : (matM m₀ w₀ [true]).trace =
      B 0 0 * A 0 0 + B 0 1 * A 1 0 + B 1 0 * A 0 1 + B 1 1 * A 1 1 := by
    have hmul : matM m₀ w₀ [true] = B * A := by
      simpa [A, B] using matM_concat_true m₀ w₀ []
    rw [hmul]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply]
    ring
  rw [htr_ba]
  calc
    (B 0 0 + A 1 1) * (B 1 1 + A 0 0) + (A 0 1 + B 0 1) * (A 1 0 + B 1 0)
        = (B 0 0 * B 1 1 + B 0 1 * B 1 0) + (A 0 0 * A 1 1 + A 0 1 * A 1 0) +
            (B 0 0 * A 0 0 + B 0 1 * A 1 0 + B 1 0 * A 0 1 + B 1 1 * A 1 1) := by ring
    _ = (A 0 0 * A 1 1 + A 0 1 * A 1 0) + (A 0 0 * A 1 1 + A 0 1 * A 1 0) +
            (B 0 0 * A 0 0 + B 0 1 * A 1 0 + B 1 0 * A 0 1 + B 1 1 * A 1 1) := by rw [← hdet]
    _ = B 0 0 * A 0 0 + B 0 1 * A 1 0 + B 1 0 * A 0 1 + B 1 1 * A 1 1 := by
          rw [two_mul_eq_zero', zero_add]

/-- Characteristic-$2$ scalar-square identity $co^2 = \mathrm{tr}(m_{11}) I$. -/
theorem coMat_sq_eq_scalar_trace_matM_true (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) :
    coMat m₀ w₀ ^ 2 = Matrix.scalar (Fin 2) (matM m₀ w₀ [true]).trace := by
  rw [coMat_sq_eq_scalar_det, det_coMat_eq_trace_matM_true]

/-- Characteristic-$2$ Cayley–Hamilton identity $m_1^2 = r m_1 + d I$. -/
theorem matM₁_sq (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) :
    matM₁ m₀ w₀ ^ 2 = traceR m₀ w₀ • matM₁ m₀ w₀ + Matrix.scalar (Fin 2) (detD m₀ w₀) :=
  fin_two_sq (matM₁ m₀ w₀)

/-- Characteristic-$2$ Cayley–Hamilton identity $w_1^2 = r w_1 + d I$. -/
theorem matW₁_sq (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) :
    matW₁ m₀ w₀ ^ 2 = traceR m₀ w₀ • matW₁ m₀ w₀ + Matrix.scalar (Fin 2) (detD m₀ w₀) := by
  simpa [traceR_swap, detD_swap, matM₁_def, matW₁_def] using matM₁_sq w₀ m₀

/-- Intertwining identity $co \cdot m_1 = w_1 \cdot co$ in characteristic $2$. -/
theorem coMat_mul_matM₁ (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) :
    coMat m₀ w₀ * matM₁ m₀ w₀ = matW₁ m₀ w₀ * coMat m₀ w₀ := by
  have hl : coMat m₀ w₀ * matM₁ m₀ w₀ =
      matW₁ m₀ w₀ * matM₁ m₀ w₀ + Matrix.scalar (Fin 2) (detD m₀ w₀) := by
    rw [coMat_def, add_mul, add_mul, ← sq, matM₁_sq, scalar_mul_mat]
    calc
      traceR m₀ w₀ • matM₁ m₀ w₀ + Matrix.scalar (Fin 2) (detD m₀ w₀) +
          matW₁ m₀ w₀ * matM₁ m₀ w₀ + traceR m₀ w₀ • matM₁ m₀ w₀
          = (traceR m₀ w₀ • matM₁ m₀ w₀ + traceR m₀ w₀ • matM₁ m₀ w₀) +
              (matW₁ m₀ w₀ * matM₁ m₀ w₀ + Matrix.scalar (Fin 2) (detD m₀ w₀)) := by abel
      _ = matW₁ m₀ w₀ * matM₁ m₀ w₀ + Matrix.scalar (Fin 2) (detD m₀ w₀) := by
            rw [mat_add_self, zero_add]
  have hr : matW₁ m₀ w₀ * coMat m₀ w₀ =
      matW₁ m₀ w₀ * matM₁ m₀ w₀ + Matrix.scalar (Fin 2) (detD m₀ w₀) := by
    rw [coMat_def, mul_add, mul_add, ← sq, matW₁_sq, mat_mul_scalar]
    calc
      matW₁ m₀ w₀ * matM₁ m₀ w₀ +
          (traceR m₀ w₀ • matW₁ m₀ w₀ + Matrix.scalar (Fin 2) (detD m₀ w₀)) +
          traceR m₀ w₀ • matW₁ m₀ w₀
          = (traceR m₀ w₀ • matW₁ m₀ w₀ + traceR m₀ w₀ • matW₁ m₀ w₀) +
              (matW₁ m₀ w₀ * matM₁ m₀ w₀ + Matrix.scalar (Fin 2) (detD m₀ w₀)) := by abel
      _ = matW₁ m₀ w₀ * matM₁ m₀ w₀ + Matrix.scalar (Fin 2) (detD m₀ w₀) := by
            rw [mat_add_self, zero_add]
  exact hl.trans hr.symm

/-- Intertwining identity $co \cdot w_1 = m_1 \cdot co$ in characteristic $2$. -/
theorem coMat_mul_matW₁ (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) :
    coMat m₀ w₀ * matW₁ m₀ w₀ = matM₁ m₀ w₀ * coMat m₀ w₀ := by
  simpa [coMat_swap, matM₁_def, matW₁_def] using coMat_mul_matM₁ w₀ m₀

/-- Commutator sum identity $co \cdot m_1 + m_1 \cdot co = co \cdot (co + r I)$ in
characteristic $2$. -/
theorem coMat_mul_matM₁_add_matM₁_mul_coMat (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) :
    coMat m₀ w₀ * matM₁ m₀ w₀ + matM₁ m₀ w₀ * coMat m₀ w₀ =
      coMat m₀ w₀ * (coMat m₀ w₀ + Matrix.scalar (Fin 2) (traceR m₀ w₀)) := by
  rw [coMat_mul_matM₁]
  have h1 : matW₁ m₀ w₀ * coMat m₀ w₀ + matM₁ m₀ w₀ * coMat m₀ w₀ =
      (matM₁ m₀ w₀ + matW₁ m₀ w₀) * coMat m₀ w₀ := by
    rw [add_mul, add_comm (matW₁ m₀ w₀ * coMat m₀ w₀)]
  have h2 : matM₁ m₀ w₀ + matW₁ m₀ w₀ =
      coMat m₀ w₀ + Matrix.scalar (Fin 2) (traceR m₀ w₀) := by
    rw [coMat_def, add_assoc, mat_add_self, add_zero]
  rw [h1, h2, add_mul, mul_add, scalar_mul_mat, mat_mul_scalar]

/-- Commutator sum identity $co \cdot w_1 + w_1 \cdot co = co \cdot (co + r I)$ in
characteristic $2$. -/
theorem coMat_mul_matW₁_add_matW₁_mul_coMat (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) :
    coMat m₀ w₀ * matW₁ m₀ w₀ + matW₁ m₀ w₀ * coMat m₀ w₀ =
      coMat m₀ w₀ * (coMat m₀ w₀ + Matrix.scalar (Fin 2) (traceR m₀ w₀)) := by
  simpa [coMat_swap, traceR_swap, matM₁_def, matW₁_def] using
    coMat_mul_matM₁_add_matM₁_mul_coMat w₀ m₀

/-- Product identity $w_1 m_1 = w_1 co + d I$ in characteristic $2$. -/
theorem matW₁_mul_matM₁ (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) :
    matW₁ m₀ w₀ * matM₁ m₀ w₀ =
      matW₁ m₀ w₀ * coMat m₀ w₀ + Matrix.scalar (Fin 2) (detD m₀ w₀) := by
  have hr : matW₁ m₀ w₀ * coMat m₀ w₀ =
      matW₁ m₀ w₀ * matM₁ m₀ w₀ + Matrix.scalar (Fin 2) (detD m₀ w₀) := by
    rw [coMat_def, mul_add, mul_add, ← sq, matW₁_sq, mat_mul_scalar]
    calc
      matW₁ m₀ w₀ * matM₁ m₀ w₀ +
          (traceR m₀ w₀ • matW₁ m₀ w₀ + Matrix.scalar (Fin 2) (detD m₀ w₀)) +
          traceR m₀ w₀ • matW₁ m₀ w₀
          = (traceR m₀ w₀ • matW₁ m₀ w₀ + traceR m₀ w₀ • matW₁ m₀ w₀) +
              (matW₁ m₀ w₀ * matM₁ m₀ w₀ + Matrix.scalar (Fin 2) (detD m₀ w₀)) := by abel
      _ = matW₁ m₀ w₀ * matM₁ m₀ w₀ + Matrix.scalar (Fin 2) (detD m₀ w₀) := by
            rw [mat_add_self, zero_add]
  rw [hr, add_assoc, mat_add_self, add_zero]

/-- Product identity $m_1 w_1 = m_1 co + d I$ in characteristic $2$. -/
theorem matM₁_mul_matW₁ (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) :
    matM₁ m₀ w₀ * matW₁ m₀ w₀ =
      matM₁ m₀ w₀ * coMat m₀ w₀ + Matrix.scalar (Fin 2) (detD m₀ w₀) := by
  simpa [coMat_swap, detD_swap, matM₁_def, matW₁_def] using matW₁_mul_matM₁ w₀ m₀

end CharTwoRelations

end CharTwoMatrixRelations

section MatrixRecurrenceExpansion

section CommRingDefs

variable {R : Type*} [CommRing R]

/-- Canonical characteristic-$2$ inverse of `coMat m₀ w₀`, equal to
`Ring.inverse (coMat m₀ w₀).det • coMat m₀ w₀`. -/
noncomputable def coInv (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  Ring.inverse (coMat m₀ w₀).det • coMat m₀ w₀

lemma coInv_def (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) :
    coInv m₀ w₀ = Ring.inverse (coMat m₀ w₀).det • coMat m₀ w₀ := by rfl

/-- Symmetry of `coInv` under swapping `m₀` and `w₀`. -/
theorem coInv_swap (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) : coInv w₀ m₀ = coInv m₀ w₀ := by
  simp [coInv_def, coMat_swap]

/-- Commutativity of `coInv m₀ w₀` and `coMat m₀ w₀`. -/
theorem coInv_mul_coMat_comm (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) :
    coInv m₀ w₀ * coMat m₀ w₀ = coMat m₀ w₀ * coInv m₀ w₀ := by
  rw [coInv_def, smul_mul_assoc, mul_smul_comm]

/-- Powers of `coInv m₀ w₀` commute with one another. -/
theorem coInv_pow_comm (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (a b : ℕ) :
    coInv m₀ w₀ ^ a * coInv m₀ w₀ ^ b = coInv m₀ w₀ ^ b * coInv m₀ w₀ ^ a := by
  rw [← pow_add, ← pow_add, add_comm]

/-- Powers of `coInv m₀ w₀` commute with powers of `coMat m₀ w₀`. -/
theorem coInv_pow_mul_coMat_comm (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (a b : ℕ) :
    coInv m₀ w₀ ^ a * coMat m₀ w₀ ^ b = coMat m₀ w₀ ^ b * coInv m₀ w₀ ^ a :=
  (Commute.pow_pow (coInv_mul_coMat_comm m₀ w₀) a b).eq

/-- Coefficient matrix $c_j(s)$ for $1 \le j \le |s|$, written multiplicatively via
`Ring.inverse (traceR m₀ w₀)` and `coInv m₀ w₀`. -/
noncomputable def coeffC (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (s : List Bool) (j : ℕ) :
    Matrix (Fin 2) (Fin 2) R :=
  (detD m₀ w₀ ^ (2 ^ (j - 1)) *
      Ring.inverse (traceR m₀ w₀) ^ (2 ^ j - 1 - expE (s.take j))) •
    coInv m₀ w₀ ^ expE (s.take j)

/-- Renormalization matrix $d^{2^{|s|-1}} / c_{|s|}(s) = r^{2^{|s|}-1-e(s)} co^{e(s)}$. -/
def scaleFactor (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (s : List Bool) :
    Matrix (Fin 2) (Fin 2) R :=
  (traceR m₀ w₀ ^ (2 ^ s.length - 1 - expE s)) • coMat m₀ w₀ ^ expE s

lemma coeffC_def (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (s : List Bool) (j : ℕ) :
    coeffC m₀ w₀ s j =
      (detD m₀ w₀ ^ (2 ^ (j - 1)) *
          Ring.inverse (traceR m₀ w₀) ^ (2 ^ j - 1 - expE (s.take j))) •
        coInv m₀ w₀ ^ expE (s.take j) := by rfl

lemma scaleFactor_def (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (s : List Bool) :
    scaleFactor m₀ w₀ s =
      (traceR m₀ w₀ ^ (2 ^ s.length - 1 - expE s)) • coMat m₀ w₀ ^ expE s := by rfl

/-- Symmetry of `coeffC` under swapping `m₀` and `w₀`. -/
theorem coeffC_swap (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (s : List Bool) (j : ℕ) :
    coeffC w₀ m₀ s j = coeffC m₀ w₀ s j := by
  simp [coeffC_def, detD_swap, traceR_swap, coInv_swap]

/-- Symmetry of `scaleFactor` under swapping `m₀` and `w₀`. -/
theorem scaleFactor_swap (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (s : List Bool) :
    scaleFactor w₀ m₀ s = scaleFactor m₀ w₀ s := by
  simp [scaleFactor_def, traceR_swap, coMat_swap]

/-- Prefix invariance $c_j(s b) = c_j(s)$ for $j \le |s|$. -/
theorem coeffC_take_of_le (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (s : List Bool) (b : Bool)
    {j : ℕ} (hj : j ≤ s.length) :
    coeffC m₀ w₀ (s ++ [b]) j = coeffC m₀ w₀ s j := by
  simp [coeffC_def, List.take_append_of_le_length hj]

private theorem coeffC_comm (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (s : List Bool) (i j : ℕ) :
    coeffC m₀ w₀ s i * coeffC m₀ w₀ s j = coeffC m₀ w₀ s j * coeffC m₀ w₀ s i := by
  simp only [coeffC_def, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [mul_comm, coInv_pow_comm]

private theorem coeffC_one_eq (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (s : List Bool)
    (hs : 1 ≤ s.length) :
    coeffC m₀ w₀ s 1 =
      if digitParity (s.take 1) then detD m₀ w₀ • coInv m₀ w₀
      else (detD m₀ w₀ * Ring.inverse (traceR m₀ w₀)) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  obtain ⟨b, t, hst⟩ : ∃ b t, s = b :: t := by
    cases s with
    | nil => simp at hs
    | cons b t => exact ⟨b, t, rfl⟩
  subst hst
  cases b <;> simp [coeffC_def]

private theorem coeffC_succ_eq (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (s : List Bool)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < s.length) :
    coeffC m₀ w₀ s (j + 1) =
      if digitParity (s.take (j + 1)) then coeffC m₀ w₀ s j ^ 2 * coInv m₀ w₀
      else Ring.inverse (traceR m₀ w₀) • coeffC m₀ w₀ s j ^ 2 := by
  have hj_le : j ≤ s.length := hj2.le
  have h2pow : 2 ^ (j - 1) * 2 = 2 ^ j := by
    have : j - 1 + 1 = j := Nat.sub_add_cancel hj1
    rw [← pow_succ, this]
  have hle_exp : expE (s.take j) ≤ 2 ^ j - 1 := two_pow_sub_expE_take_ge hj_le
  have hpow_ge : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hsq : coeffC m₀ w₀ s j ^ 2 =
      (detD m₀ w₀ ^ (2 ^ j) *
          Ring.inverse (traceR m₀ w₀) ^ (2 * (2 ^ j - 1 - expE (s.take j)))) •
        coInv m₀ w₀ ^ (2 * expE (s.take j)) := by
    rw [coeffC_def, smul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, h2pow,
      mul_comm (2 ^ j - 1 - expE (s.take j)) 2, mul_comm (expE (s.take j)) 2]
  have htake : expE (s.take (j + 1)) =
      2 * expE (s.take j) + if digitParity (s.take (j + 1)) then 1 else 0 := expE_take_succ hj2
  rw [coeffC_def, Nat.add_sub_cancel, hsq, htake]
  cases hpar : digitParity (s.take (j + 1))
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    have hexp : 2 ^ (j + 1) - 1 - 2 * expE (s.take j) =
        2 * (2 ^ j - 1 - expE (s.take j)) + 1 := by
      rw [pow_succ']; omega
    rw [hexp, pow_succ, smul_smul]
    congr 1; ring
  · simp only [↓reduceIte]
    have hexp : 2 ^ (j + 1) - 1 - (2 * expE (s.take j) + 1) =
        2 * (2 ^ j - 1 - expE (s.take j)) := by
      rw [pow_succ']; omega
    rw [hexp, pow_succ (coInv m₀ w₀), smul_mul_assoc]

end CommRingDefs

variable {R : Type*} [CommRing R] [CharP R 2]

/-- Right-inverse identity $co \cdot co^{-1} = I$ when $\det(co)$ is a unit. -/
theorem coMat_mul_coInv (m₀ w₀ : Matrix (Fin 2) (Fin 2) R)
    (hco : IsUnit (coMat m₀ w₀).det) :
    coMat m₀ w₀ * coInv m₀ w₀ = 1 := by
  rw [coInv_def, mul_smul_comm, ← sq, coMat_sq_eq_scalar_det, scalar_eq_smul_one, smul_smul,
    Ring.inverse_mul_cancel _ hco, one_smul]

/-- Left-inverse identity $co^{-1} \cdot co = I$ when $\det(co)$ is a unit. -/
theorem coInv_mul_coMat (m₀ w₀ : Matrix (Fin 2) (Fin 2) R)
    (hco : IsUnit (coMat m₀ w₀).det) :
    coInv m₀ w₀ * coMat m₀ w₀ = 1 := by
  rw [coInv_def, smul_mul_assoc, ← sq, coMat_sq_eq_scalar_det, scalar_eq_smul_one, smul_smul,
    Ring.inverse_mul_cancel _ hco, one_smul]

/-- `coMat m₀ w₀` is a unit in `Matrix (Fin 2) (Fin 2) R` whenever its determinant is a unit. -/
theorem isUnit_coMat_of_det (m₀ w₀ : Matrix (Fin 2) (Fin 2) R)
    (hco : IsUnit (coMat m₀ w₀).det) : IsUnit (coMat m₀ w₀) :=
  ⟨⟨coMat m₀ w₀, coInv m₀ w₀, coMat_mul_coInv m₀ w₀ hco, coInv_mul_coMat m₀ w₀ hco⟩, rfl⟩

/-- `coInv m₀ w₀` is a unit in `Matrix (Fin 2) (Fin 2) R` whenever $\det(co)$ is a unit. -/
theorem isUnit_coInv_of_det (m₀ w₀ : Matrix (Fin 2) (Fin 2) R)
    (hco : IsUnit (coMat m₀ w₀).det) : IsUnit (coInv m₀ w₀) :=
  ⟨⟨coInv m₀ w₀, coMat m₀ w₀, coInv_mul_coMat m₀ w₀ hco, coMat_mul_coInv m₀ w₀ hco⟩, rfl⟩

/-- Square of `coInv m₀ w₀` as a scalar multiple of the identity matrix. -/
theorem coInv_sq (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (hco : IsUnit (coMat m₀ w₀).det) :
    coInv m₀ w₀ ^ 2 = Ring.inverse (coMat m₀ w₀).det • (1 : Matrix (Fin 2) (Fin 2) R) := by
  rw [coInv_def, sq, smul_mul_assoc, mul_smul_comm, ← sq, coMat_sq_eq_scalar_det,
    scalar_eq_smul_one, smul_smul, smul_smul, mul_assoc, Ring.inverse_mul_cancel _ hco, mul_one]

/-- Even powers of `coMat m₀ w₀` are scalar multiples of the identity matrix. -/
theorem coMat_pow_even (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) {n : ℕ} (hn : Even n) :
    coMat m₀ w₀ ^ n = (coMat m₀ w₀).det ^ (n / 2) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  rcases hn with ⟨k, rfl⟩
  have hdiv : (k + k) / 2 = k := by omega
  rw [hdiv, ← two_mul, pow_mul, coMat_sq_eq_scalar_det, scalar_eq_smul_one, smul_pow, one_pow]

/-- Odd powers of `coMat m₀ w₀` are scalar multiples of `coMat m₀ w₀`. -/
theorem coMat_pow_odd (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) {n : ℕ} (hn : Odd n) :
    coMat m₀ w₀ ^ n = (coMat m₀ w₀).det ^ (n / 2) • coMat m₀ w₀ := by
  rcases hn with ⟨k, rfl⟩
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [hdiv, pow_succ', coMat_pow_even m₀ w₀ (even_two_mul k), Nat.mul_div_right k (by decide),
    mul_smul_comm, mul_one]

/-- Even powers of `coInv m₀ w₀` are scalar multiples of the identity matrix. -/
theorem coInv_pow_even (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (hco : IsUnit (coMat m₀ w₀).det)
    {n : ℕ} (hn : Even n) :
    coInv m₀ w₀ ^ n =
      Ring.inverse (coMat m₀ w₀).det ^ (n / 2) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  rcases hn with ⟨k, rfl⟩
  have hdiv : (k + k) / 2 = k := by omega
  rw [hdiv, ← two_mul, pow_mul, coInv_sq m₀ w₀ hco, smul_pow, one_pow]

/-- Odd powers of `coInv m₀ w₀` are scalar multiples of `coInv m₀ w₀`. -/
theorem coInv_pow_odd (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (hco : IsUnit (coMat m₀ w₀).det)
    {n : ℕ} (hn : Odd n) :
    coInv m₀ w₀ ^ n = Ring.inverse (coMat m₀ w₀).det ^ (n / 2) • coInv m₀ w₀ := by
  rcases hn with ⟨k, rfl⟩
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [hdiv, pow_succ', coInv_pow_even m₀ w₀ hco (even_two_mul k),
    Nat.mul_div_right k (by decide), mul_smul_comm, mul_one]

/-- Intertwining identity $co^{-1} \cdot m_1 = w_1 \cdot co^{-1}$ in characteristic $2$. -/
theorem coInv_mul_matM₁ (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) :
    coInv m₀ w₀ * matM₁ m₀ w₀ = matW₁ m₀ w₀ * coInv m₀ w₀ := by
  rw [coInv_def, smul_mul_assoc, mul_smul_comm, coMat_mul_matM₁]

/-- Intertwining identity $co^{-1} \cdot w_1 = m_1 \cdot co^{-1}$ in characteristic $2$. -/
theorem coInv_mul_matW₁ (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) :
    coInv m₀ w₀ * matW₁ m₀ w₀ = matM₁ m₀ w₀ * coInv m₀ w₀ := by
  rw [coInv_def, smul_mul_assoc, mul_smul_comm, coMat_mul_matW₁]

/-- Product identity $c_{|s|}(s) \cdot \mathrm{scaleFactor}(s) = d^{2^{|s|-1}} I$. -/
theorem coeffC_mul_scaleFactor (m₀ w₀ : Matrix (Fin 2) (Fin 2) R)
    (hr : IsUnit (traceR m₀ w₀)) (hco : IsUnit (coMat m₀ w₀).det) (s : List Bool) :
    coeffC m₀ w₀ s s.length * scaleFactor m₀ w₀ s =
      Matrix.scalar (Fin 2) (detD m₀ w₀ ^ (2 ^ (s.length - 1))) := by
  rw [coeffC_def, scaleFactor_def, List.take_length, smul_mul_assoc, mul_smul_comm, smul_smul]
  have hinv_pow : Ring.inverse (traceR m₀ w₀) ^ (2 ^ s.length - 1 - expE s) *
      traceR m₀ w₀ ^ (2 ^ s.length - 1 - expE s) = 1 := by
    rw [← mul_pow, Ring.inverse_mul_cancel _ hr, one_pow]
  have hco_pow : coInv m₀ w₀ ^ expE s * coMat m₀ w₀ ^ expE s = 1 :=
    (Commute.mul_pow (coInv_mul_coMat_comm m₀ w₀) (expE s)).symm.trans
      (by rw [coInv_mul_coMat m₀ w₀ hco, one_pow])
  rw [mul_assoc, hinv_pow, mul_one, hco_pow, scalar_eq_smul_one]

private theorem sum_coeffC_sq (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (s : List Bool) (T : Finset ℕ) :
    (∑ j ∈ T, coeffC m₀ w₀ s j) ^ 2 = ∑ j ∈ T, coeffC m₀ w₀ s j ^ 2 := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, sq, add_mul, mul_add, mul_add, ← sq, ← sq, ih]
    have hcomm : coeffC m₀ w₀ s a * (∑ j ∈ T, coeffC m₀ w₀ s j) =
        (∑ j ∈ T, coeffC m₀ w₀ s j) * coeffC m₀ w₀ s a := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ coeffC_comm m₀ w₀ s a j
    rw [hcomm]
    calc
      coeffC m₀ w₀ s a ^ 2 + (∑ j ∈ T, coeffC m₀ w₀ s j) * coeffC m₀ w₀ s a +
          ((∑ j ∈ T, coeffC m₀ w₀ s j) * coeffC m₀ w₀ s a + ∑ j ∈ T, coeffC m₀ w₀ s j ^ 2)
          = coeffC m₀ w₀ s a ^ 2 +
              ((∑ j ∈ T, coeffC m₀ w₀ s j) * coeffC m₀ w₀ s a +
                (∑ j ∈ T, coeffC m₀ w₀ s j) * coeffC m₀ w₀ s a) +
              ∑ j ∈ T, coeffC m₀ w₀ s j ^ 2 := by abel
      _ = coeffC m₀ w₀ s a ^ 2 + ∑ j ∈ T, coeffC m₀ w₀ s j ^ 2 := by
            rw [mat_add_self, add_zero]

private theorem coeffC_mul_matM₁_add_matW₁_mul_coeffC (m₀ w₀ : Matrix (Fin 2) (Fin 2) R)
    (hco : IsUnit (coMat m₀ w₀).det) (s : List Bool) (j : ℕ) :
    coeffC m₀ w₀ s j * matM₁ m₀ w₀ + matW₁ m₀ w₀ * coeffC m₀ w₀ s j =
      if digitParity (s.take j) then 0
      else coeffC m₀ w₀ s j * (coMat m₀ w₀ + Matrix.scalar (Fin 2) (traceR m₀ w₀)) := by
  set α : R := detD m₀ w₀ ^ (2 ^ (j - 1)) *
      Ring.inverse (traceR m₀ w₀) ^ (2 ^ j - 1 - expE (s.take j))
  have he : coeffC m₀ w₀ s j = α • coInv m₀ w₀ ^ expE (s.take j) := rfl
  cases hpar : digitParity (s.take j)
  · have hev : Even (expE (s.take j)) := (even_expE_iff _).mpr hpar
    set β : R := α * Ring.inverse (coMat m₀ w₀).det ^ (expE (s.take j) / 2)
    have hscalar_c : coeffC m₀ w₀ s j = β • (1 : Matrix (Fin 2) (Fin 2) R) := by
      rw [he, coInv_pow_even m₀ w₀ hco hev, smul_smul]
    rw [hscalar_c]
    simp only [Bool.false_eq_true, ↓reduceIte, smul_mul_assoc, mul_smul_comm, one_mul,
      mul_one, ← smul_add]
    congr 1
    rw [coMat_def, add_assoc, mat_add_self, add_zero]
  · have hodd : Odd (expE (s.take j)) := (odd_expE_iff _).mpr hpar
    set β : R := α * Ring.inverse (coMat m₀ w₀).det ^ (expE (s.take j) / 2)
    have hco_c : coeffC m₀ w₀ s j = β • coInv m₀ w₀ := by
      rw [he, coInv_pow_odd m₀ w₀ hco hodd, smul_smul]
    have hflip : coeffC m₀ w₀ s j * matM₁ m₀ w₀ = matW₁ m₀ w₀ * coeffC m₀ w₀ s j := by
      rw [hco_c, smul_mul_assoc, mul_smul_comm, coInv_mul_matM₁]
    simp [hflip, mat_add_self]

private theorem coeffC_mul_matM₁_add_matM₁_mul_coeffC (m₀ w₀ : Matrix (Fin 2) (Fin 2) R)
    (hco : IsUnit (coMat m₀ w₀).det) (s : List Bool) (j : ℕ) :
    coeffC m₀ w₀ s j * matM₁ m₀ w₀ + matM₁ m₀ w₀ * coeffC m₀ w₀ s j =
      if digitParity (s.take j) then
        coeffC m₀ w₀ s j * (coMat m₀ w₀ + Matrix.scalar (Fin 2) (traceR m₀ w₀))
      else 0 := by
  set α : R := detD m₀ w₀ ^ (2 ^ (j - 1)) *
      Ring.inverse (traceR m₀ w₀) ^ (2 ^ j - 1 - expE (s.take j))
  have he : coeffC m₀ w₀ s j = α • coInv m₀ w₀ ^ expE (s.take j) := rfl
  cases hpar : digitParity (s.take j)
  · have hev : Even (expE (s.take j)) := (even_expE_iff _).mpr hpar
    set β : R := α * Ring.inverse (coMat m₀ w₀).det ^ (expE (s.take j) / 2)
    have hscalar_c : coeffC m₀ w₀ s j = β • (1 : Matrix (Fin 2) (Fin 2) R) := by
      rw [he, coInv_pow_even m₀ w₀ hco hev, smul_smul]
    have hcomm : coeffC m₀ w₀ s j * matM₁ m₀ w₀ = matM₁ m₀ w₀ * coeffC m₀ w₀ s j := by
      rw [hscalar_c, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    simp [hcomm, mat_add_self]
  · have hodd : Odd (expE (s.take j)) := (odd_expE_iff _).mpr hpar
    set β : R := α * Ring.inverse (coMat m₀ w₀).det ^ (expE (s.take j) / 2)
    have hco_c : coeffC m₀ w₀ s j = β • coInv m₀ w₀ := by
      rw [he, coInv_pow_odd m₀ w₀ hco hodd, smul_smul]
    have hcomm_m : matM₁ m₀ w₀ * coeffC m₀ w₀ s j = coeffC m₀ w₀ s j * matW₁ m₀ w₀ := by
      rw [hco_c, smul_mul_assoc, mul_smul_comm, coInv_mul_matW₁]
    rw [hcomm_m, ← mul_add]
    have hsum : matM₁ m₀ w₀ + matW₁ m₀ w₀ =
        coMat m₀ w₀ + Matrix.scalar (Fin 2) (traceR m₀ w₀) := by
      rw [coMat_def, add_assoc, mat_add_self, add_zero]
    rw [hsum]; simp

private theorem mul_scaleFactor_eq_scaleFactor_mul (m₀ w₀ : Matrix (Fin 2) (Fin 2) R)
    (s : List Bool) :
    (matM₁ m₀ w₀ * scaleFactor m₀ w₀ s =
        scaleFactor m₀ w₀ s * (if digitParity s then matW₁ m₀ w₀ else matM₁ m₀ w₀)) ∧
      (matW₁ m₀ w₀ * scaleFactor m₀ w₀ s =
        scaleFactor m₀ w₀ s * (if digitParity s then matM₁ m₀ w₀ else matW₁ m₀ w₀)) ∧
      (∀ j, coeffC m₀ w₀ s j * scaleFactor m₀ w₀ s = scaleFactor m₀ w₀ s * coeffC m₀ w₀ s j) := by
  refine ⟨?_, ?_, ?_⟩
  · cases hpar : digitParity s
    · have hev : Even (expE s) := (even_expE_iff _).mpr hpar
      rw [scaleFactor_def, coMat_pow_even m₀ w₀ hev, smul_smul, mul_smul_comm, smul_mul_assoc,
        mul_one, one_mul]; rfl
    · have hodd : Odd (expE s) := (odd_expE_iff _).mpr hpar
      rw [scaleFactor_def, coMat_pow_odd m₀ w₀ hodd, smul_smul, mul_smul_comm, smul_mul_assoc,
        (coMat_mul_matW₁ m₀ w₀).symm]; rfl
  · cases hpar : digitParity s
    · have hev : Even (expE s) := (even_expE_iff _).mpr hpar
      rw [scaleFactor_def, coMat_pow_even m₀ w₀ hev, smul_smul, mul_smul_comm, smul_mul_assoc,
        mul_one, one_mul]; rfl
    · have hodd : Odd (expE s) := (odd_expE_iff _).mpr hpar
      rw [scaleFactor_def, coMat_pow_odd m₀ w₀ hodd, smul_smul, mul_smul_comm, smul_mul_assoc,
        (coMat_mul_matM₁ m₀ w₀).symm]; rfl
  · intro j
    rw [coeffC_def, scaleFactor_def, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
      mul_smul_comm, coInv_pow_mul_coMat_comm, mul_comm, smul_comm]

private theorem scaleFactor_sq (m₀ w₀ : Matrix (Fin 2) (Fin 2) R) (s : List Bool) :
    scaleFactor m₀ w₀ s ^ 2 =
      (traceR m₀ w₀ ^ (2 * (2 ^ s.length - 1 - expE s)) *
          (coMat m₀ w₀).det ^ (expE s)) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  rw [scaleFactor_def, smul_pow, ← pow_mul, ← pow_mul, mul_comm (expE s) 2,
    coMat_pow_even m₀ w₀ (even_two_mul (expE s)), Nat.mul_div_right _ (by decide),
    smul_smul, mul_comm (2 ^ s.length - 1 - expE s) 2]

private theorem scaleFactor_concat_false_eq (m₀ w₀ : Matrix (Fin 2) (Fin 2) R)
    (hr : IsUnit (traceR m₀ w₀)) (s : List Bool) (b : Bool)
    (hp : digitParity (s ++ [b]) = false) :
    scaleFactor m₀ w₀ s ^ 2 = Ring.inverse (traceR m₀ w₀) • scaleFactor m₀ w₀ (s ++ [b]) := by
  have hle := expE_le_two_pow_sub_one s
  have hpow : 1 ≤ 2 ^ s.length := Nat.one_le_two_pow
  have hexp : expE (s ++ [b]) = 2 * expE s := by
    rw [expE_concat, hp]; simp
  have hlen : (s ++ [b]).length = s.length + 1 := by simp
  have hsub : 2 ^ (s.length + 1) - 1 - 2 * expE s = 2 * (2 ^ s.length - 1 - expE s) + 1 := by
    rw [pow_succ']; omega
  rw [scaleFactor_sq, scaleFactor_def m₀ w₀ (s ++ [b]), hlen, hexp, hsub, pow_succ' (traceR m₀ w₀),
    coMat_pow_even m₀ w₀ (even_two_mul _), Nat.mul_div_right _ (by decide),
    smul_smul, smul_smul]
  congr 1
  calc
    traceR m₀ w₀ ^ (2 * (2 ^ s.length - 1 - expE s)) * (coMat m₀ w₀).det ^ expE s
        = (Ring.inverse (traceR m₀ w₀) * traceR m₀ w₀) *
            (traceR m₀ w₀ ^ (2 * (2 ^ s.length - 1 - expE s)) * (coMat m₀ w₀).det ^ expE s) := by
          rw [Ring.inverse_mul_cancel _ hr, one_mul]
    _ = Ring.inverse (traceR m₀ w₀) *
          (traceR m₀ w₀ * traceR m₀ w₀ ^ (2 * (2 ^ s.length - 1 - expE s)) *
            (coMat m₀ w₀).det ^ expE s) := by ring
  rw [mul_assoc (Ring.inverse (traceR m₀ w₀))]

private theorem scaleFactor_concat_true_eq (m₀ w₀ : Matrix (Fin 2) (Fin 2) R)
    (hco : IsUnit (coMat m₀ w₀).det) (s : List Bool) (b : Bool)
    (hp : digitParity (s ++ [b]) = true) :
    scaleFactor m₀ w₀ s ^ 2 = scaleFactor m₀ w₀ (s ++ [b]) * coInv m₀ w₀ := by
  have hle := expE_le_two_pow_sub_one s
  have hpow : 1 ≤ 2 ^ s.length := Nat.one_le_two_pow
  have hexp : expE (s ++ [b]) = 2 * expE s + 1 := by
    rw [expE_concat, hp]; simp
  have hlen : (s ++ [b]).length = s.length + 1 := by simp
  have hsub : 2 ^ (s.length + 1) - 1 - (2 * expE s + 1) = 2 * (2 ^ s.length - 1 - expE s) := by
    rw [pow_succ']; omega
  rw [scaleFactor_sq, scaleFactor_def m₀ w₀ (s ++ [b]), hlen, hexp, hsub,
    pow_succ (coMat m₀ w₀) (2 * expE s), smul_mul_assoc, mul_assoc, coMat_mul_coInv m₀ w₀ hco,
    mul_one, coMat_pow_even m₀ w₀ (even_two_mul _), Nat.mul_div_right _ (by decide),
    smul_smul, mul_comm]

private theorem telescope_false (m₀ w₀ : Matrix (Fin 2) (Fin 2) R)
    (hr : IsUnit (traceR m₀ w₀)) (hco : IsUnit (coMat m₀ w₀).det) (s : List Bool)
    (hs : 1 ≤ s.length) :
    (detD m₀ w₀ * Ring.inverse (traceR m₀ w₀)) • (1 : Matrix (Fin 2) (Fin 2) R) +
        Ring.inverse (traceR m₀ w₀) •
          ∑ j ∈ Finset.Icc 1 s.length, coeffC m₀ w₀ s j ^ 2 +
        ∑ j ∈ Finset.Icc 1 s.length,
          (if digitParity (s.take j) then
            coeffC m₀ w₀ s j * (coMat m₀ w₀ + Matrix.scalar (Fin 2) (traceR m₀ w₀))
          else 0) * (Ring.inverse (traceR m₀ w₀) • 1) =
      (∑ j ∈ Finset.Icc 1 s.length, coeffC m₀ w₀ s j) +
        Ring.inverse (traceR m₀ w₀) • coeffC m₀ w₀ s s.length ^ 2 := by
  -- Induction on k = s.length from 1 upwards
  have hgen : ∀ k, 1 ≤ k → k ≤ s.length →
      (detD m₀ w₀ * Ring.inverse (traceR m₀ w₀)) • (1 : Matrix (Fin 2) (Fin 2) R) +
          Ring.inverse (traceR m₀ w₀) • ∑ j ∈ Finset.Icc 1 k, coeffC m₀ w₀ s j ^ 2 +
          ∑ j ∈ Finset.Icc 1 k,
            (if digitParity (s.take j) then
              coeffC m₀ w₀ s j * (coMat m₀ w₀ + Matrix.scalar (Fin 2) (traceR m₀ w₀))
            else 0) * (Ring.inverse (traceR m₀ w₀) • 1) =
        (∑ j ∈ Finset.Icc 1 k, coeffC m₀ w₀ s j) +
          Ring.inverse (traceR m₀ w₀) • coeffC m₀ w₀ s k ^ 2 := by
    intro k hk1 hk2
    induction k, hk1 using Nat.le_induction with
    | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton]
      have hc1 := coeffC_one_eq m₀ w₀ s hs
      cases hpar : digitParity (s.take 1) <;>
        simp only [hpar, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
      · rw [hc1, zero_mul, add_zero]
      · rw [hc1, mul_smul_comm, mul_one, mul_add, smul_mul_assoc, coInv_mul_coMat m₀ w₀ hco,
          mat_mul_scalar, smul_smul, smul_add, smul_smul, smul_smul,
          mul_comm (Ring.inverse (traceR m₀ w₀)) (detD m₀ w₀),
          ← mul_assoc (Ring.inverse (traceR m₀ w₀)), Ring.inverse_mul_cancel _ hr, one_mul]
        -- Simplify directly via scalar_eq_smul_one and mat_add_self
        have h1 : (detD m₀ w₀ * Ring.inverse (traceR m₀ w₀)) • (1 : Matrix (Fin 2) (Fin 2) R) +
            (detD m₀ w₀ * Ring.inverse (traceR m₀ w₀)) • (1 : Matrix (Fin 2) (Fin 2) R) = 0 :=
          mat_add_self _
        calc
          (detD m₀ w₀ * Ring.inverse (traceR m₀ w₀)) • (1 : Matrix (Fin 2) (Fin 2) R) +
              Ring.inverse (traceR m₀ w₀) • (detD m₀ w₀ • coInv m₀ w₀) ^ 2 +
              ((detD m₀ w₀ * Ring.inverse (traceR m₀ w₀)) • (1 : Matrix (Fin 2) (Fin 2) R) +
                detD m₀ w₀ • coInv m₀ w₀)
              = ((detD m₀ w₀ * Ring.inverse (traceR m₀ w₀)) • 1 +
                  (detD m₀ w₀ * Ring.inverse (traceR m₀ w₀)) • 1) +
                  detD m₀ w₀ • coInv m₀ w₀ +
                  Ring.inverse (traceR m₀ w₀) • (detD m₀ w₀ • coInv m₀ w₀) ^ 2 := by abel
          _ = detD m₀ w₀ • coInv m₀ w₀ +
                Ring.inverse (traceR m₀ w₀) • (detD m₀ w₀ • coInv m₀ w₀) ^ 2 := by
                  rw [h1, zero_add]
    | succ k hk ih =>
      have hk_lt : k < s.length := hk2
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert hnot, Finset.sum_insert hnot, Finset.sum_insert hnot, smul_add]
      have ih' := ih hk_lt.le
      have hstep_c := coeffC_succ_eq m₀ w₀ s hk hk_lt
      have hrearr :
          (detD m₀ w₀ * Ring.inverse (traceR m₀ w₀)) • (1 : Matrix (Fin 2) (Fin 2) R) +
              (Ring.inverse (traceR m₀ w₀) • coeffC m₀ w₀ s (k + 1) ^ 2 +
                Ring.inverse (traceR m₀ w₀) • ∑ j ∈ Finset.Icc 1 k, coeffC m₀ w₀ s j ^ 2) +
              ((if digitParity (s.take (k + 1)) then
                  coeffC m₀ w₀ s (k + 1) * (coMat m₀ w₀ + Matrix.scalar (Fin 2) (traceR m₀ w₀))
                else 0) * (Ring.inverse (traceR m₀ w₀) • 1) +
                ∑ j ∈ Finset.Icc 1 k,
                  (if digitParity (s.take j) then
                    coeffC m₀ w₀ s j * (coMat m₀ w₀ + Matrix.scalar (Fin 2) (traceR m₀ w₀))
                  else 0) * (Ring.inverse (traceR m₀ w₀) • 1)) =
            ((detD m₀ w₀ * Ring.inverse (traceR m₀ w₀)) • 1 +
                Ring.inverse (traceR m₀ w₀) • ∑ j ∈ Finset.Icc 1 k, coeffC m₀ w₀ s j ^ 2 +
                ∑ j ∈ Finset.Icc 1 k,
                  (if digitParity (s.take j) then
                    coeffC m₀ w₀ s j * (coMat m₀ w₀ + Matrix.scalar (Fin 2) (traceR m₀ w₀))
                  else 0) * (Ring.inverse (traceR m₀ w₀) • 1)) +
              Ring.inverse (traceR m₀ w₀) • coeffC m₀ w₀ s (k + 1) ^ 2 +
              (if digitParity (s.take (k + 1)) then
                coeffC m₀ w₀ s (k + 1) * (coMat m₀ w₀ + Matrix.scalar (Fin 2) (traceR m₀ w₀))
              else 0) * (Ring.inverse (traceR m₀ w₀) • 1) := by abel
      rw [hrearr, ih']
      cases hpar : digitParity (s.take (k + 1)) <;>
        simp only [hpar, Bool.false_eq_true, ↓reduceIte] at hstep_c ⊢
      · rw [zero_mul, add_zero, hstep_c]; abel
      · rw [hstep_c, mul_smul_comm, mul_one, mul_add, smul_add, mul_assoc (coeffC m₀ w₀ s k ^ 2),
          coInv_mul_coMat m₀ w₀ hco, mul_one, mat_mul_scalar, smul_smul,
          Ring.inverse_mul_cancel _ hr, one_smul]
        have hkill : Ring.inverse (traceR m₀ w₀) • coeffC m₀ w₀ s k ^ 2 +
            Ring.inverse (traceR m₀ w₀) • coeffC m₀ w₀ s k ^ 2 = 0 := mat_add_self _
        calc
          (∑ j ∈ Finset.Icc 1 k, coeffC m₀ w₀ s j) +
              Ring.inverse (traceR m₀ w₀) • coeffC m₀ w₀ s k ^ 2 +
              Ring.inverse (traceR m₀ w₀) • (coeffC m₀ w₀ s k ^ 2 * coInv m₀ w₀) ^ 2 +
              (Ring.inverse (traceR m₀ w₀) • coeffC m₀ w₀ s k ^ 2 +
                coeffC m₀ w₀ s k ^ 2 * coInv m₀ w₀)
              = (coeffC m₀ w₀ s k ^ 2 * coInv m₀ w₀ + ∑ j ∈ Finset.Icc 1 k, coeffC m₀ w₀ s j) +
                  Ring.inverse (traceR m₀ w₀) • (coeffC m₀ w₀ s k ^ 2 * coInv m₀ w₀) ^ 2 +
                  (Ring.inverse (traceR m₀ w₀) • coeffC m₀ w₀ s k ^ 2 +
                    Ring.inverse (traceR m₀ w₀) • coeffC m₀ w₀ s k ^ 2) := by abel
          _ = coeffC m₀ w₀ s k ^ 2 * coInv m₀ w₀ + ∑ j ∈ Finset.Icc 1 k, coeffC m₀ w₀ s j +
                Ring.inverse (traceR m₀ w₀) • (coeffC m₀ w₀ s k ^ 2 * coInv m₀ w₀) ^ 2 := by
                  rw [hkill, add_zero]
  exact hgen s.length hs le_rfl

private theorem telescope_true (m₀ w₀ : Matrix (Fin 2) (Fin 2) R)
    (hr : IsUnit (traceR m₀ w₀)) (hco : IsUnit (coMat m₀ w₀).det) (s : List Bool)
    (hs : 1 ≤ s.length) :
    Matrix.scalar (Fin 2) (detD m₀ w₀) * coInv m₀ w₀ +
        (∑ j ∈ Finset.Icc 1 s.length, coeffC m₀ w₀ s j ^ 2) * coInv m₀ w₀ +
        ∑ j ∈ Finset.Icc 1 s.length,
          (if digitParity (s.take j) then 0
          else coeffC m₀ w₀ s j * (coMat m₀ w₀ + Matrix.scalar (Fin 2) (traceR m₀ w₀))) *
            coInv m₀ w₀ =
      (∑ j ∈ Finset.Icc 1 s.length, coeffC m₀ w₀ s j) +
        coeffC m₀ w₀ s s.length ^ 2 * coInv m₀ w₀ := by
  have hgen : ∀ k, 1 ≤ k → k ≤ s.length →
      detD m₀ w₀ • coInv m₀ w₀ +
          (∑ j ∈ Finset.Icc 1 k, coeffC m₀ w₀ s j ^ 2) * coInv m₀ w₀ +
          ∑ j ∈ Finset.Icc 1 k,
            (if digitParity (s.take j) then 0
            else coeffC m₀ w₀ s j * (coMat m₀ w₀ + Matrix.scalar (Fin 2) (traceR m₀ w₀))) *
              coInv m₀ w₀ =
        (∑ j ∈ Finset.Icc 1 k, coeffC m₀ w₀ s j) +
          coeffC m₀ w₀ s k ^ 2 * coInv m₀ w₀ := by
    intro k hk1 hk2
    induction k, hk1 using Nat.le_induction with
    | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton]
      have hc1 := coeffC_one_eq m₀ w₀ s hs
      cases hpar : digitParity (s.take 1) <;>
        simp only [hpar, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
      · rw [hc1, smul_mul_assoc, one_mul, smul_add, add_mul, smul_mul_assoc,
          coMat_mul_coInv m₀ w₀ hco, smul_mul_assoc, scalar_mul_mat, smul_smul, mul_assoc,
          Ring.inverse_mul_cancel _ hr, mul_one]
        have hkill : detD m₀ w₀ • coInv m₀ w₀ + detD m₀ w₀ • coInv m₀ w₀ = 0 := mat_add_self _
        calc
          detD m₀ w₀ • coInv m₀ w₀ +
              ((detD m₀ w₀ * Ring.inverse (traceR m₀ w₀)) • 1) ^ 2 * coInv m₀ w₀ +
              ((detD m₀ w₀ * Ring.inverse (traceR m₀ w₀)) • 1 + detD m₀ w₀ • coInv m₀ w₀)
              = (detD m₀ w₀ • coInv m₀ w₀ + detD m₀ w₀ • coInv m₀ w₀) +
                  (detD m₀ w₀ * Ring.inverse (traceR m₀ w₀)) • (1 : Matrix (Fin 2) (Fin 2) R) +
                  ((detD m₀ w₀ * Ring.inverse (traceR m₀ w₀)) • 1) ^ 2 * coInv m₀ w₀ := by abel
          _ = (detD m₀ w₀ * Ring.inverse (traceR m₀ w₀)) • 1 +
                ((detD m₀ w₀ * Ring.inverse (traceR m₀ w₀)) • 1) ^ 2 * coInv m₀ w₀ := by
                  rw [hkill, zero_add]
      · rw [hc1, zero_mul, add_zero]
    | succ k hk ih =>
      have hk_lt : k < s.length := hk2
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert hnot, Finset.sum_insert hnot, Finset.sum_insert hnot, add_mul]
      have ih' := ih hk_lt.le
      have hstep_c := coeffC_succ_eq m₀ w₀ s hk hk_lt
      have hrearr :
          detD m₀ w₀ • coInv m₀ w₀ +
              (coeffC m₀ w₀ s (k + 1) ^ 2 * coInv m₀ w₀ +
                (∑ j ∈ Finset.Icc 1 k, coeffC m₀ w₀ s j ^ 2) * coInv m₀ w₀) +
              ((if digitParity (s.take (k + 1)) then 0
                else coeffC m₀ w₀ s (k + 1) *
                  (coMat m₀ w₀ + Matrix.scalar (Fin 2) (traceR m₀ w₀))) * coInv m₀ w₀ +
                ∑ j ∈ Finset.Icc 1 k,
                  (if digitParity (s.take j) then 0
                  else coeffC m₀ w₀ s j *
                    (coMat m₀ w₀ + Matrix.scalar (Fin 2) (traceR m₀ w₀))) * coInv m₀ w₀) =
            (detD m₀ w₀ • coInv m₀ w₀ +
                (∑ j ∈ Finset.Icc 1 k, coeffC m₀ w₀ s j ^ 2) * coInv m₀ w₀ +
                ∑ j ∈ Finset.Icc 1 k,
                  (if digitParity (s.take j) then 0
                  else coeffC m₀ w₀ s j *
                    (coMat m₀ w₀ + Matrix.scalar (Fin 2) (traceR m₀ w₀))) * coInv m₀ w₀) +
              coeffC m₀ w₀ s (k + 1) ^ 2 * coInv m₀ w₀ +
              (if digitParity (s.take (k + 1)) then 0
              else coeffC m₀ w₀ s (k + 1) *
                (coMat m₀ w₀ + Matrix.scalar (Fin 2) (traceR m₀ w₀))) * coInv m₀ w₀ := by abel
      rw [hrearr, ih']
      cases hpar : digitParity (s.take (k + 1)) <;>
        simp only [hpar, Bool.false_eq_true, ↓reduceIte] at hstep_c ⊢
      · rw [hstep_c, smul_mul_assoc, smul_mul_assoc, mul_add (coeffC m₀ w₀ s k ^ 2), add_mul,
          mul_assoc (coeffC m₀ w₀ s k ^ 2), coMat_mul_coInv m₀ w₀ hco, mul_one, mat_mul_scalar,
          smul_add, smul_mul_assoc, smul_smul, Ring.inverse_mul_cancel _ hr, one_smul]
        have hkill : coeffC m₀ w₀ s k ^ 2 * coInv m₀ w₀ +
            coeffC m₀ w₀ s k ^ 2 * coInv m₀ w₀ = 0 := mat_add_self _
        calc
          (∑ j ∈ Finset.Icc 1 k, coeffC m₀ w₀ s j) + coeffC m₀ w₀ s k ^ 2 * coInv m₀ w₀ +
              (Ring.inverse (traceR m₀ w₀) • coeffC m₀ w₀ s k ^ 2) ^ 2 * coInv m₀ w₀ +
              (Ring.inverse (traceR m₀ w₀) • coeffC m₀ w₀ s k ^ 2 +
                coeffC m₀ w₀ s k ^ 2 * coInv m₀ w₀)
              = (Ring.inverse (traceR m₀ w₀) • coeffC m₀ w₀ s k ^ 2 +
                  ∑ j ∈ Finset.Icc 1 k, coeffC m₀ w₀ s j) +
                  (Ring.inverse (traceR m₀ w₀) • coeffC m₀ w₀ s k ^ 2) ^ 2 * coInv m₀ w₀ +
                  (coeffC m₀ w₀ s k ^ 2 * coInv m₀ w₀ +
                    coeffC m₀ w₀ s k ^ 2 * coInv m₀ w₀) := by abel
          _ = Ring.inverse (traceR m₀ w₀) • coeffC m₀ w₀ s k ^ 2 +
                ∑ j ∈ Finset.Icc 1 k, coeffC m₀ w₀ s j +
                (Ring.inverse (traceR m₀ w₀) • coeffC m₀ w₀ s k ^ 2) ^ 2 * coInv m₀ w₀ := by
                  rw [hkill, add_zero]
      · rw [zero_mul, add_zero, hstep_c]; abel
  rw [scalar_mul_mat]
  exact hgen s.length hs le_rfl

private theorem step_false (m₀ w₀ : Matrix (Fin 2) (Fin 2) R)
    (hr : IsUnit (traceR m₀ w₀)) (hco : IsUnit (coMat m₀ w₀).det) (s : List Bool)
    (hs : 1 ≤ s.length) :
    (matM₁ m₀ w₀ + ∑ j ∈ Finset.Icc 1 s.length, coeffC m₀ w₀ s j) ^ 2 *
        (Ring.inverse (traceR m₀ w₀) • (1 : Matrix (Fin 2) (Fin 2) R)) =
      matM₁ m₀ w₀ + ∑ j ∈ Finset.Icc 1 s.length, coeffC m₀ w₀ s j +
        Ring.inverse (traceR m₀ w₀) • coeffC m₀ w₀ s s.length ^ 2 := by
  set S := ∑ j ∈ Finset.Icc 1 s.length, coeffC m₀ w₀ s j
  have hsq : (matM₁ m₀ w₀ + S) ^ 2 =
      matM₁ m₀ w₀ ^ 2 + S ^ 2 +
        ∑ j ∈ Finset.Icc 1 s.length,
          (coeffC m₀ w₀ s j * matM₁ m₀ w₀ + matM₁ m₀ w₀ * coeffC m₀ w₀ s j) := by
    rw [sq, add_mul, mul_add, mul_add, ← sq, ← sq]
    simp only [S, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_add_distrib]
    abel
  rw [hsq, matM₁_sq, sum_coeffC_sq]
  simp_rw [coeffC_mul_matM₁_add_matM₁_mul_coeffC m₀ w₀ hco]
  rw [add_mul, add_mul, add_mul]
  have hm1 : traceR m₀ w₀ • matM₁ m₀ w₀ *
      (Ring.inverse (traceR m₀ w₀) • (1 : Matrix (Fin 2) (Fin 2) R)) = matM₁ m₀ w₀ := by
    rw [smul_mul_assoc, mul_smul_comm, mul_one, smul_smul, Ring.mul_inverse_cancel _ hr,
      one_smul]
  have hS : (∑ j ∈ Finset.Icc 1 s.length, coeffC m₀ w₀ s j ^ 2) *
      (Ring.inverse (traceR m₀ w₀) • (1 : Matrix (Fin 2) (Fin 2) R)) =
      Ring.inverse (traceR m₀ w₀) • ∑ j ∈ Finset.Icc 1 s.length, coeffC m₀ w₀ s j ^ 2 := by
    rw [mul_smul_comm, mul_one]
  have hsum : (∑ j ∈ Finset.Icc 1 s.length,
      if digitParity (s.take j) then
        coeffC m₀ w₀ s j * (coMat m₀ w₀ + Matrix.scalar (Fin 2) (traceR m₀ w₀))
      else 0) * (Ring.inverse (traceR m₀ w₀) • (1 : Matrix (Fin 2) (Fin 2) R)) =
      ∑ j ∈ Finset.Icc 1 s.length,
        (if digitParity (s.take j) then
          coeffC m₀ w₀ s j * (coMat m₀ w₀ + Matrix.scalar (Fin 2) (traceR m₀ w₀))
        else 0) * (Ring.inverse (traceR m₀ w₀) • (1 : Matrix (Fin 2) (Fin 2) R)) :=
    Finset.sum_mul _ _ _
  have hdet_r : Matrix.scalar (Fin 2) (detD m₀ w₀) *
      (Ring.inverse (traceR m₀ w₀) • (1 : Matrix (Fin 2) (Fin 2) R)) =
      (detD m₀ w₀ * Ring.inverse (traceR m₀ w₀)) • (1 : Matrix (Fin 2) (Fin 2) R) := by
    rw [scalar_mul_mat, smul_smul]
  rw [hm1, hS, hsum, hdet_r, add_assoc (matM₁ m₀ w₀), add_assoc (matM₁ m₀ w₀),
    telescope_false m₀ w₀ hr hco s hs, ← add_assoc]

private theorem step_true (m₀ w₀ : Matrix (Fin 2) (Fin 2) R)
    (hr : IsUnit (traceR m₀ w₀)) (hco : IsUnit (coMat m₀ w₀).det) (s : List Bool)
    (hs : 1 ≤ s.length) :
    (matW₁ m₀ w₀ + ∑ j ∈ Finset.Icc 1 s.length, coeffC m₀ w₀ s j) *
        (matM₁ m₀ w₀ + ∑ j ∈ Finset.Icc 1 s.length, coeffC m₀ w₀ s j) * coInv m₀ w₀ =
      matW₁ m₀ w₀ + ∑ j ∈ Finset.Icc 1 s.length, coeffC m₀ w₀ s j +
        coeffC m₀ w₀ s s.length ^ 2 * coInv m₀ w₀ := by
  set S := ∑ j ∈ Finset.Icc 1 s.length, coeffC m₀ w₀ s j
  have hmul : (matW₁ m₀ w₀ + S) * (matM₁ m₀ w₀ + S) =
      matW₁ m₀ w₀ * matM₁ m₀ w₀ + S ^ 2 +
        ∑ j ∈ Finset.Icc 1 s.length,
          (coeffC m₀ w₀ s j * matM₁ m₀ w₀ + matW₁ m₀ w₀ * coeffC m₀ w₀ s j) := by
    rw [add_mul, mul_add, mul_add, ← sq]
    simp only [S, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_add_distrib]
    abel
  rw [hmul, matW₁_mul_matM₁, sum_coeffC_sq]
  simp_rw [coeffC_mul_matM₁_add_matW₁_mul_coeffC m₀ w₀ hco]
  rw [add_mul, add_mul, add_mul, mul_assoc (matW₁ m₀ w₀), coMat_mul_coInv m₀ w₀ hco, mul_one]
  conv_lhs => arg 2; rw [Finset.sum_mul]
  rw [add_assoc (matW₁ m₀ w₀), add_assoc (matW₁ m₀ w₀),
    telescope_true m₀ w₀ hr hco s hs, ← add_assoc]

private theorem matM_and_matW_eq_all :
    ∀ s : List Bool, 1 ≤ s.length →
      ∀ (m₀ w₀ : Matrix (Fin 2) (Fin 2) R),
        IsUnit (traceR m₀ w₀) → IsUnit (coMat m₀ w₀).det →
        (matM m₀ w₀ s =
          ((if digitParity s then matW₁ m₀ w₀ else matM₁ m₀ w₀) +
            ∑ j ∈ Finset.Icc 1 s.length, coeffC m₀ w₀ s j) * scaleFactor m₀ w₀ s) ∧
        (matW m₀ w₀ s =
          ((if digitParity s then matM₁ m₀ w₀ else matW₁ m₀ w₀) +
            ∑ j ∈ Finset.Icc 1 s.length, coeffC m₀ w₀ s j) * scaleFactor m₀ w₀ s) := by
  intro s hs
  induction s using List.reverseRecOn with
  | nil => simp at hs
  | append_singleton u b ih =>
    intro m₀ w₀ hr hco
    suffices hM : ∀ (m' w' : Matrix (Fin 2) (Fin 2) R),
        IsUnit (traceR m' w') → IsUnit (coMat m' w').det →
        matM m' w' (u ++ [b]) =
          ((if digitParity (u ++ [b]) then matW₁ m' w' else matM₁ m' w') +
            ∑ j ∈ Finset.Icc 1 (u ++ [b]).length, coeffC m' w' (u ++ [b]) j) *
            scaleFactor m' w' (u ++ [b]) by
      refine ⟨hM m₀ w₀ hr hco, ?_⟩
      rw [← matM_swap]
      have hsw := hM w₀ m₀ (traceR_swap m₀ w₀ ▸ hr) (coMat_swap m₀ w₀ ▸ hco)
      simpa [matM₁_def, matW₁_def, coeffC_swap, scaleFactor_swap] using hsw
    intro m' w' hr' hco'
    cases u with
    | nil =>
      cases b
      · rw [matM_concat_false, matM_nil, ← sq, matM₁_sq]
        simp only [List.nil_append, digitParity_singleton, Bool.false_eq_true, ↓reduceIte,
          List.length_singleton, Finset.Icc_self, Finset.sum_singleton,
          coeffC_one_eq m' w' [false] (by simp), List.take_succ_cons, List.take_zero,
          scaleFactor_def, expE_singleton, pow_one, pow_zero]
        rw [show (2 - 1 - 0 : ℕ) = 1 by rfl, pow_one, add_mul, smul_mul_assoc, one_mul,
          mul_smul_comm, mul_one, smul_smul, mul_assoc, Ring.inverse_mul_cancel _ hr', mul_one,
          scalar_eq_smul_one, add_comm]
      · rw [matM_concat_true, matM_nil, matW_nil, matW₁_mul_matM₁]
        simp only [List.nil_append, digitParity_singleton, ↓reduceIte, List.length_singleton,
          Finset.Icc_self, Finset.sum_singleton, coeffC_one_eq m' w' [true] (by simp),
          List.take_succ_cons, List.take_zero, scaleFactor_def, expE_singleton, pow_one, one_smul,
          Nat.sub_self, pow_zero]
        rw [add_mul, smul_mul_assoc, coInv_mul_coMat m' w' hco', scalar_eq_smul_one]
    | cons a v =>
      set s' := a :: v
      have hs'_len : 1 ≤ s'.length := by simp [s']
      rcases ih hs'_len m' w' hr' hco' with ⟨ihM, ihW⟩
      obtain ⟨hcommM, hcommW, hcommC⟩ := mul_scaleFactor_eq_scaleFactor_mul m' w' s'
      have hcommSum : (∑ j ∈ Finset.Icc 1 s'.length, coeffC m' w' s' j) * scaleFactor m' w' s' =
          scaleFactor m' w' s' * ∑ j ∈ Finset.Icc 1 s'.length, coeffC m' w' s' j := by
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ hcommC j
      have hIcc : Finset.Icc 1 (s' ++ [b]).length =
          insert (s'.length + 1) (Finset.Icc 1 s'.length) := by
        ext x; simp only [List.length_append, List.length_singleton, Finset.mem_Icc,
          Finset.mem_insert]; omega
      have hnot : s'.length + 1 ∉ Finset.Icc 1 s'.length := by simp
      have hsum_split : ∑ j ∈ Finset.Icc 1 (s' ++ [b]).length, coeffC m' w' (s' ++ [b]) j =
          coeffC m' w' (s' ++ [b]) (s'.length + 1) +
            ∑ j ∈ Finset.Icc 1 s'.length, coeffC m' w' s' j := by
        rw [hIcc, Finset.sum_insert hnot]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        exact coeffC_take_of_le m' w' s' b (Finset.mem_Icc.mp hj).2
      have hlast_c := coeffC_succ_eq m' w' (s' ++ [b]) hs'_len (by simp [s'])
      rw [coeffC_take_of_le m' w' s' b le_rfl] at hlast_c
      have htake_all : (s' ++ [b]).take (s'.length + 1) = s' ++ [b] := by simp
      rw [htake_all] at hlast_c
      set S := ∑ j ∈ Finset.Icc 1 s'.length, coeffC m' w' s' j
      -- Compute matM m' w' (s' ++ [b]) uniformly across all 4 cases of (digitParity s', b)
      have hpush : scaleFactor m' w' s' *
          ((if digitParity s' then matW₁ m' w' else matM₁ m' w') + S) =
          (matM₁ m' w' + S) * scaleFactor m' w' s' := by
        rw [mul_add, ← hcommM, ← hcommSum, ← add_mul]
      have hprod_eq : matM m' w' (s' ++ [b]) =
          ((if digitParity (s' ++ [b]) then matW₁ m' w' + S else matM₁ m' w' + S) *
            (matM₁ m' w' + S)) * scaleFactor m' w' s' ^ 2 := by
        cases b
        · rw [matM_concat_false, sq, ihM,
            mul_assoc ((if digitParity s' then matW₁ m' w' else matM₁ m' w') + S),
            ← mul_assoc (scaleFactor m' w' s'), hpush, mul_assoc (matM₁ m' w' + S), ← sq,
            ← mul_assoc, digitParity_concat, Bool.xor_false]
          cases digitParity s' <;> simp
        · rw [matM_concat_true, ihW, ihM,
            mul_assoc ((if digitParity s' then matM₁ m' w' else matW₁ m' w') + S),
            ← mul_assoc (scaleFactor m' w' s'), hpush, mul_assoc (matM₁ m' w' + S), ← sq,
            ← mul_assoc, digitParity_concat, Bool.xor_true]
          cases digitParity s' <;> simp
      rw [hprod_eq, hsum_split]
      cases hp' : digitParity (s' ++ [b])
      · simp only [hp', Bool.false_eq_true, ↓reduceIte] at hlast_c ⊢
        rw [scaleFactor_concat_false_eq m' w' hr' s' b hp', ← sq]
        have hsc : (matM₁ m' w' + S) ^ 2 *
            (Ring.inverse (traceR m' w') • scaleFactor m' w' (s' ++ [b])) =
            ((matM₁ m' w' + S) ^ 2 *
              (Ring.inverse (traceR m' w') • (1 : Matrix (Fin 2) (Fin 2) R))) *
              scaleFactor m' w' (s' ++ [b]) := by
          rw [mul_smul_comm, mul_smul_comm, mul_one, smul_mul_assoc]
        rw [hsc, step_false m' w' hr' hco' s' hs'_len, hlast_c, add_assoc]
        congr 1; abel
      · simp only [hp', ↓reduceIte] at hlast_c ⊢
        rw [scaleFactor_concat_true_eq m' w' hco' s' b hp']
        have hcomm_co : scaleFactor m' w' (s' ++ [b]) * coInv m' w' =
            coInv m' w' * scaleFactor m' w' (s' ++ [b]) := by
          rw [scaleFactor_def, smul_mul_assoc, mul_smul_comm]
          congr 1
          simpa using (coInv_pow_mul_coMat_comm m' w' 1 (expE (s' ++ [b]))).symm
        rw [hcomm_co, ← mul_assoc _ (coInv m' w'), step_true m' w' hr' hco' s' hs'_len, hlast_c,
          add_assoc]
        congr 1; abel

/-- Even-parity closed-form matrix recurrence expansion over a commutative ring of
characteristic $2$. -/
theorem matM_eq_of_digitParity_false {m₀ w₀ : Matrix (Fin 2) (Fin 2) R}
    (hr : IsUnit (traceR m₀ w₀)) (hco : IsUnit (coMat m₀ w₀).det)
    {s : List Bool} (hs : 1 ≤ s.length) (hp : digitParity s = false) :
    matM m₀ w₀ s =
        (matM₁ m₀ w₀ + ∑ j ∈ Finset.Icc 1 s.length, coeffC m₀ w₀ s j) *
          scaleFactor m₀ w₀ s ∧
      matW m₀ w₀ s =
        (matW₁ m₀ w₀ + ∑ j ∈ Finset.Icc 1 s.length, coeffC m₀ w₀ s j) *
          scaleFactor m₀ w₀ s := by
  simpa [hp] using matM_and_matW_eq_all s hs m₀ w₀ hr hco

/-- Odd-parity closed-form matrix recurrence expansion over a commutative ring of
characteristic $2$. -/
theorem matM_eq_of_digitParity_true {m₀ w₀ : Matrix (Fin 2) (Fin 2) R}
    (hr : IsUnit (traceR m₀ w₀)) (hco : IsUnit (coMat m₀ w₀).det)
    {s : List Bool} (hs : 1 ≤ s.length) (hp : digitParity s = true) :
    matM m₀ w₀ s =
        (matW₁ m₀ w₀ + ∑ j ∈ Finset.Icc 1 s.length, coeffC m₀ w₀ s j) *
          scaleFactor m₀ w₀ s ∧
      matW m₀ w₀ s =
        (matM₁ m₀ w₀ + ∑ j ∈ Finset.Icc 1 s.length, coeffC m₀ w₀ s j) *
          scaleFactor m₀ w₀ s := by
  simpa [hp] using matM_and_matW_eq_all s hs m₀ w₀ hr hco

/-- Even-parity closed-form matrix recurrence expansion over a field of characteristic $2$. -/
theorem matM_eq_of_digitParity_false_field {K : Type*} [Field K] [CharP K 2]
    {m₀ w₀ : Matrix (Fin 2) (Fin 2) K} (hr : traceR m₀ w₀ ≠ 0) (hco : (coMat m₀ w₀).det ≠ 0)
    {s : List Bool} (hs : 1 ≤ s.length) (hp : digitParity s = false) :
    matM m₀ w₀ s =
        (matM₁ m₀ w₀ + ∑ j ∈ Finset.Icc 1 s.length, coeffC m₀ w₀ s j) *
          scaleFactor m₀ w₀ s ∧
      matW m₀ w₀ s =
        (matW₁ m₀ w₀ + ∑ j ∈ Finset.Icc 1 s.length, coeffC m₀ w₀ s j) *
          scaleFactor m₀ w₀ s :=
  matM_eq_of_digitParity_false hr.isUnit hco.isUnit hs hp

/-- Odd-parity closed-form matrix recurrence expansion over a field of characteristic $2$. -/
theorem matM_eq_of_digitParity_true_field {K : Type*} [Field K] [CharP K 2]
    {m₀ w₀ : Matrix (Fin 2) (Fin 2) K} (hr : traceR m₀ w₀ ≠ 0) (hco : (coMat m₀ w₀).det ≠ 0)
    {s : List Bool} (hs : 1 ≤ s.length) (hp : digitParity s = true) :
    matM m₀ w₀ s =
        (matW₁ m₀ w₀ + ∑ j ∈ Finset.Icc 1 s.length, coeffC m₀ w₀ s j) *
          scaleFactor m₀ w₀ s ∧
      matW m₀ w₀ s =
        (matM₁ m₀ w₀ + ∑ j ∈ Finset.Icc 1 s.length, coeffC m₀ w₀ s j) *
          scaleFactor m₀ w₀ s :=
  matM_eq_of_digitParity_true hr.isUnit hco.isUnit hs hp

/-- Explicit closed-form relation for `s = [true, true]`:
$m_{111} = (m_1 + d \cdot co^{-1} + d^2 r^{-1} co^{-2}) \cdot (r \cdot co^2)$. -/
theorem matM_true_true_eq {m₀ w₀ : Matrix (Fin 2) (Fin 2) R}
    (hr : IsUnit (traceR m₀ w₀)) (hco : IsUnit (coMat m₀ w₀).det) :
    matM m₀ w₀ [true, true] =
      (matM₁ m₀ w₀ + detD m₀ w₀ • coInv m₀ w₀ +
          (detD m₀ w₀ ^ 2 * Ring.inverse (traceR m₀ w₀)) • coInv m₀ w₀ ^ 2) *
        (traceR m₀ w₀ • coMat m₀ w₀ ^ 2) := by
  have h := (matM_eq_of_digitParity_false hr hco (s := [true, true]) (by decide) rfl).1
  rw [h, scaleFactor_def]
  have he : expE [true, true] = 2 := rfl
  have hexp1 : expE ([true, true].take 1) = 1 := rfl
  have hexp2 : expE ([true, true].take 2) = 2 := rfl
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  simp only [List.length_cons, List.length_nil, hIcc, Finset.sum_insert, Finset.mem_singleton,
    OfNat.one_ne_ofNat, not_false_eq_true, Finset.sum_singleton, coeffC_def, hexp1, hexp2, he]
  norm_num [add_assoc]

/-- Explicit closed-form relation for `s = [true, false, true]`:
$m_{1101} = (m_1 + d \cdot co^{-1} + d^2 co^{-3} + d^4 r^{-1} co^{-6}) \cdot (r \cdot co^6)$. -/
theorem matM_true_false_true_eq {m₀ w₀ : Matrix (Fin 2) (Fin 2) R}
    (hr : IsUnit (traceR m₀ w₀)) (hco : IsUnit (coMat m₀ w₀).det) :
    matM m₀ w₀ [true, false, true] =
      (matM₁ m₀ w₀ + detD m₀ w₀ • coInv m₀ w₀ +
          detD m₀ w₀ ^ 2 • coInv m₀ w₀ ^ 3 +
          (detD m₀ w₀ ^ 4 * Ring.inverse (traceR m₀ w₀)) • coInv m₀ w₀ ^ 6) *
        (traceR m₀ w₀ • coMat m₀ w₀ ^ 6) := by
  have h := (matM_eq_of_digitParity_false hr hco (s := [true, false, true]) (by decide) rfl).1
  rw [h, scaleFactor_def]
  have he : expE [true, false, true] = 6 := rfl
  have hexp1 : expE ([true, false, true].take 1) = 1 := rfl
  have hexp2 : expE ([true, false, true].take 2) = 3 := rfl
  have hexp3 : expE ([true, false, true].take 3) = 6 := rfl
  have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  simp only [List.length_cons, List.length_nil, hIcc, Finset.sum_insert, Finset.mem_insert,
    Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true,
    Finset.sum_singleton, coeffC_def, hexp1, hexp2, hexp3, he]
  norm_num [add_assoc]

end MatrixRecurrenceExpansion

end Papers.arxiv_2301_09958
