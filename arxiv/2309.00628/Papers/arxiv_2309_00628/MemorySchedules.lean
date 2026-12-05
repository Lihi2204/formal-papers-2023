module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. S. O. Poloi, T. O. Quinelato,
   "Algoritmos para Multiplicação Matricial", arXiv:2309.00628,
   https://arxiv.org/abs/2309.00628. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2309.00628/README.md.
-/

public import Papers.arxiv_2309_00628.Winograd

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Memory-Optimized Winograd Schedules: Two-Temp and In-Place Winograd

This module formalizes Section 3.3 (`Otimização da alocação de memória`) of M. S. O. Poloi and
T. O. Quinelato, *Algoritmos para Multiplicação Matricial* (`arXiv:2309.00628`), faithfully
modeling the exact 22-step register schedules of:

1. **Two Temp Winograd** (`Tabela 2`, `\label{tabela2}`, `main.tex:429-451`): uses read-only
   input quadrants `A, B`, output quadrants `C`, and exactly two temporary quadrant buffers
   `X, Y`.
2. **In-Place Winograd** (`Tabela 3`, `\label{tabela3}`, `main.tex:453-474`): uses zero
   temporary buffers, storing intermediate values directly in the quadrants of `A`, `B`, and
   `C`, and remaining sound even when every recursive sub-multiplication destructively
   overwrites both of its input operand buffers.

## Main definitions

* `Papers.arxiv_2309_00628.twoTempStep`, `Papers.arxiv_2309_00628.twoTempWinogradMul`:
  state-machine transition and recursive algorithm for Table 2 (`\label{tabela2}`).
* `Papers.arxiv_2309_00628.twoTempAuxScalars`: total auxiliary scalar entries allocated
  across all recursion levels of sequential Two-Temp Winograd.
* `Papers.arxiv_2309_00628.inPlaceStep`, `Papers.arxiv_2309_00628.inPlaceWinogradMul`:
  zero-temporary destructive transition and recursive algorithm for Table 3
  (`\label{tabela3}`).

## Main results

* `Papers.arxiv_2309_00628.twoTempStep_correct`,
  `Papers.arxiv_2309_00628.twoTempStep_preserves_inputs`,
  `Papers.arxiv_2309_00628.twoTempWinogradMul_eq_mul`: Table 2 preserves `A` and `B`
  unmodified and computes `A * B` for all `k : ℕ` and arbitrary rings `R`.
* `Papers.arxiv_2309_00628.three_mul_twoTempAuxScalars`: closed-form auxiliary storage
  identity `3 * twoTempAuxScalars k = 2 * (4 ^ k - 1)`.
* `Papers.arxiv_2309_00628.inPlaceStep_correct`,
  `Papers.arxiv_2309_00628.inPlaceWinogradMul_eq_mul`: Table 3 computes `A * B` with zero
  temporary quadrant buffers even under arbitrary destructive clobbering of sub-multiplication
  operands.
-/

public section

namespace Papers.arxiv_2309_00628

section TwoTempWinograd

/-- Exact 22-step register schedule of *Two Temp Winograd* (`Tabela 2`, `\label{tabela2}`,
`main.tex:437-447`). Every step reads solely from currently live registers and writes solely
to its designated destination register (`X`, `Y`, or one quadrant of `C`). -/
@[expose] def twoTempStep {α : Type*} [Ring α] (mul : α → α → α)
    (s0 : TwoTempState α) : TwoTempState α :=
  -- Step 1: S₃ = A₁₁ - A₂₁ -> X
  let s1 := { s0 with x := s0.a.q11 - s0.a.q21 }
  -- Step 2: T₃ = B₂₂ - B₁₂ -> Y
  let s2 := { s1 with y := s1.b.q22 - s1.b.q12 }
  -- Step 3: P₇ = S₃ T₃ -> C₂₁
  let s3 := { s2 with c := { s2.c with q21 := mul s2.x s2.y } }
  -- Step 4: S₁ = A₂₁ + A₂₂ -> X
  let s4 := { s3 with x := s3.a.q21 + s3.a.q22 }
  -- Step 5: T₁ = B₁₂ - B₁₁ -> Y
  let s5 := { s4 with y := s4.b.q12 - s4.b.q11 }
  -- Step 6: P₅ = S₁ T₁ -> C₂₂
  let s6 := { s5 with c := { s5.c with q22 := mul s5.x s5.y } }
  -- Step 7: S₂ = S₁ - A₁₁ -> X
  let s7 := { s6 with x := s6.x - s6.a.q11 }
  -- Step 8: T₂ = B₂₂ - T₁ -> Y
  let s8 := { s7 with y := s7.b.q22 - s7.y }
  -- Step 9: P₆ = S₂ T₂ -> C₁₂
  let s9 := { s8 with c := { s8.c with q12 := mul s8.x s8.y } }
  -- Step 10: S₄ = A₁₂ - S₂ -> X
  let s10 := { s9 with x := s9.a.q12 - s9.x }
  -- Step 11: P₃ = S₄ B₂₂ -> C₁₁
  let s11 := { s10 with c := { s10.c with q11 := mul s10.x s10.b.q22 } }
  -- Step 12: P₁ = A₁₁ B₁₁ -> X
  let s12 := { s11 with x := mul s11.a.q11 s11.b.q11 }
  -- Step 13: U₂ = P₁ + P₆ -> C₁₂
  let s13 := { s12 with c := { s12.c with q12 := s12.x + s12.c.q12 } }
  -- Step 14: U₃ = U₂ + P₇ -> C₂₁
  let s14 := { s13 with c := { s13.c with q21 := s13.c.q12 + s13.c.q21 } }
  -- Step 15: U₄ = U₂ + P₅ -> C₁₂
  let s15 := { s14 with c := { s14.c with q12 := s14.c.q12 + s14.c.q22 } }
  -- Step 16: U₇ = U₃ + P₅ -> C₂₂
  let s16 := { s15 with c := { s15.c with q22 := s15.c.q21 + s15.c.q22 } }
  -- Step 17: U₅ = U₄ + P₃ -> C₁₂
  let s17 := { s16 with c := { s16.c with q12 := s16.c.q12 + s16.c.q11 } }
  -- Step 18: T₄ = T₂ - B₂₁ -> Y
  let s18 := { s17 with y := s17.y - s17.b.q21 }
  -- Step 19: P₄ = A₂₂ T₄ -> C₁₁
  let s19 := { s18 with c := { s18.c with q11 := mul s18.a.q22 s18.y } }
  -- Step 20: U₆ = U₃ - P₄ -> C₂₁
  let s20 := { s19 with c := { s19.c with q21 := s19.c.q21 - s19.c.q11 } }
  -- Step 21: P₂ = A₁₂ B₂₁ -> C₁₁
  let s21 := { s20 with c := { s20.c with q11 := mul s20.a.q12 s20.b.q21 } }
  -- Step 22: U₁ = P₁ + P₂ -> C₁₁
  { s21 with c := { s21.c with q11 := s21.x + s21.c.q11 } }

/-- Table 2 (`\label{tabela2}`) never modifies the input quadrants `A` and `B`. -/
theorem twoTempStep_preserves_inputs {α : Type*} [Ring α] (mul : α → α → α)
    (s : TwoTempState α) :
    (twoTempStep mul s).a = s.a ∧ (twoTempStep mul s).b = s.b :=
  ⟨rfl, rfl⟩

/-- Exactness of the 22-step *Two Temp Winograd* schedule (`Tabela 2`, `\label{tabela2}`,
`main.tex:432-451`) over any associative (possibly noncommutative) ring `α`, independent of the
initial contents of `c`, `x`, and `y`. -/
theorem twoTempStep_correct {α : Type*} [Ring α] {mul : α → α → α}
    (hmul : ∀ x y : α, mul x y = x * y) (s : TwoTempState α) :
    (twoTempStep mul s).c = s.a.mul s.b := by
  ext <;>
    simp only [twoTempStep, Quadrants.mul_q11, Quadrants.mul_q12, Quadrants.mul_q21,
      Quadrants.mul_q22, hmul, sub_eq_add_neg, mul_add, add_mul, mul_neg, neg_mul,
      neg_add_rev, neg_neg] <;>
    abel

/-- Recursive *Two Temp Winograd* algorithm for `2 ^ k × 2 ^ k` matrices using `twoTempStep`
(`Tabela 2`, `main.tex:429-451`). -/
@[expose] def twoTempWinogradMul {R : Type*} [Ring R] :
    ∀ k : ℕ, Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R →
      Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R →
      Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R
  | 0, A, B => A * B
  | k + 1, A, B =>
      let init : TwoTempState (Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R) :=
        { a := splitQuadrants A
          b := splitQuadrants B
          c := ⟨0, 0, 0, 0⟩
          x := 0
          y := 0 }
      joinQuadrants (twoTempStep (twoTempWinogradMul k) init).c

/-- Correctness of recursive *Two Temp Winograd* (`Tabela 2`, `main.tex:429-451`) for every
`k : ℕ` and every associative ring `R`. -/
theorem twoTempWinogradMul_eq_mul {R : Type*} [Ring R] :
    ∀ (k : ℕ) (A B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R),
      twoTempWinogradMul k A B = A * B
  | 0, _, _ => rfl
  | k + 1, A, B => by
      simp only [twoTempWinogradMul]
      rw [twoTempStep_correct (twoTempWinogradMul_eq_mul k), ← splitQuadrants_mul,
        joinQuadrants_splitQuadrants]

/-- Total scalar auxiliary memory allocated across all recursion levels of sequential
*Two Temp Winograd* on `2 ^ k × 2 ^ k` matrices: two `2 ^ j × 2 ^ j` buffers at each level
`j < k`, reused across the 7 sequential recursive calls. -/
@[expose] def twoTempAuxScalars : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 * 4 ^ k + twoTempAuxScalars k

/-- Closed-form auxiliary scalar storage bound for sequential *Two Temp Winograd*:
`3 * twoTempAuxScalars k = 2 * (4 ^ k - 1)`, i.e. strictly less than `(2 / 3) * n ^ 2`
scalars for `n = 2 ^ k`. -/
theorem three_mul_twoTempAuxScalars (k : ℕ) :
    3 * twoTempAuxScalars k = 2 * (4 ^ k - 1) := by
  induction k with
  | zero => simp [twoTempAuxScalars]
  | succ k ih =>
      have hpos : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
      simp only [twoTempAuxScalars, pow_succ]
      omega

end TwoTempWinograd

section InPlaceWinograd

/-- Exact 22-step destructive register schedule of *In-Place Winograd* (`Tabela 3`,
`\label{tabela3}`, `main.tex:460-470`). Every multiplication overwrites both of its input
operand registers with `leftBuf` and `rightBuf` returned by `mulInPlace`, verifying that no
operand is ever read again after being consumed by a recursive multiplication. -/
@[expose] def inPlaceStep {α : Type*} [Ring α] (mulInPlace : α → α → InPlaceResult α)
    (s0 : InPlaceState α) : InPlaceState α :=
  -- Step 1: S₃ = A₁₁ - A₂₁ -> C₁₁
  let s1 := { s0 with c := { s0.c with q11 := s0.a.q11 - s0.a.q21 } }
  -- Step 2: S₁ = A₂₁ + A₂₂ -> A₂₁
  let s2 := { s1 with a := { s1.a with q21 := s1.a.q21 + s1.a.q22 } }
  -- Step 3: T₁ = B₁₂ - B₁₁ -> C₂₂
  let s3 := { s2 with c := { s2.c with q22 := s2.b.q12 - s2.b.q11 } }
  -- Step 4: T₃ = B₂₂ - B₁₂ -> B₁₂
  let s4 := { s3 with b := { s3.b with q12 := s3.b.q22 - s3.b.q12 } }
  -- Step 5: P₇ = S₃ T₃ -> C₂₁ (operands: C₁₁, B₁₂)
  let r5 := mulInPlace s4.c.q11 s4.b.q12
  let s5 :=
    { s4 with
      b := { s4.b with q12 := r5.rightBuf }
      c := { s4.c with q11 := r5.leftBuf, q21 := r5.prod } }
  -- Step 6: S₂ = S₁ - A₁₁ -> C₁₂
  let s6 := { s5 with c := { s5.c with q12 := s5.a.q21 - s5.a.q11 } }
  -- Step 7: P₁ = A₁₁ B₁₁ -> C₁₁ (operands: A₁₁, B₁₁)
  let r7 := mulInPlace s6.a.q11 s6.b.q11
  let s7 :=
    { s6 with
      a := { s6.a with q11 := r7.leftBuf }
      b := { s6.b with q11 := r7.rightBuf }
      c := { s6.c with q11 := r7.prod } }
  -- Step 8: T₂ = B₂₂ - T₁ -> B₁₁
  let s8 := { s7 with b := { s7.b with q11 := s7.b.q22 - s7.c.q22 } }
  -- Step 9: P₅ = S₁ T₁ -> A₁₁ (operands: A₂₁, C₂₂)
  let r9 := mulInPlace s8.a.q21 s8.c.q22
  let s9 :=
    { s8 with
      a := { s8.a with q11 := r9.prod, q21 := r9.leftBuf }
      c := { s8.c with q22 := r9.rightBuf } }
  -- Step 10: T₄ = T₂ - B₂₁ -> C₂₂
  let s10 := { s9 with c := { s9.c with q22 := s9.b.q11 - s9.b.q21 } }
  -- Step 11: P₄ = A₂₂ T₄ -> A₂₁ (operands: A₂₂, C₂₂)
  let r11 := mulInPlace s10.a.q22 s10.c.q22
  let s11 :=
    { s10 with
      a := { s10.a with q21 := r11.prod, q22 := r11.leftBuf }
      c := { s10.c with q22 := r11.rightBuf } }
  -- Step 12: S₄ = A₁₂ - S₂ -> A₂₂
  let s12 := { s11 with a := { s11.a with q22 := s11.a.q12 - s11.c.q12 } }
  -- Step 13: P₆ = S₂ T₂ -> C₂₂ (operands: C₁₂, B₁₁)
  let r13 := mulInPlace s12.c.q12 s12.b.q11
  let s13 :=
    { s12 with
      b := { s12.b with q11 := r13.rightBuf }
      c := { s12.c with q12 := r13.leftBuf, q22 := r13.prod } }
  -- Step 14: U₂ = P₁ + P₆ -> C₂₂
  let s14 := { s13 with c := { s13.c with q22 := s13.c.q11 + s13.c.q22 } }
  -- Step 15: P₂ = A₁₂ B₂₁ -> C₁₂ (operands: A₁₂, B₂₁)
  let r15 := mulInPlace s14.a.q12 s14.b.q21
  let s15 :=
    { s14 with
      a := { s14.a with q12 := r15.leftBuf }
      b := { s14.b with q21 := r15.rightBuf }
      c := { s14.c with q12 := r15.prod } }
  -- Step 16: U₁ = P₁ + P₂ -> C₁₁
  let s16 := { s15 with c := { s15.c with q11 := s15.c.q11 + s15.c.q12 } }
  -- Step 17: U₄ = U₂ + P₅ -> C₁₂
  let s17 := { s16 with c := { s16.c with q12 := s16.c.q22 + s16.a.q11 } }
  -- Step 18: U₃ = U₂ + P₇ -> C₂₂
  let s18 := { s17 with c := { s17.c with q22 := s17.c.q22 + s17.c.q21 } }
  -- Step 19: U₆ = U₃ - P₄ -> C₂₁
  let s19 := { s18 with c := { s18.c with q21 := s18.c.q22 - s18.a.q21 } }
  -- Step 20: U₇ = U₃ + P₅ -> C₂₂
  let s20 := { s19 with c := { s19.c with q22 := s19.c.q22 + s19.a.q11 } }
  -- Step 21: P₃ = S₄ B₂₂ -> A₁₂ (operands: A₂₂, B₂₂)
  let r21 := mulInPlace s20.a.q22 s20.b.q22
  let s21 :=
    { s20 with
      a := { s20.a with q12 := r21.prod, q22 := r21.leftBuf }
      b := { s20.b with q22 := r21.rightBuf } }
  -- Step 22: U₅ = U₄ + P₃ -> C₁₂
  { s21 with c := { s21.c with q12 := s21.c.q12 + s21.a.q12 } }

/-- Exactness of the 22-step *In-Place Winograd* schedule (`Tabela 3`, `\label{tabela3}`,
`main.tex:455-474`) over any associative (possibly noncommutative) ring `α`: assuming only
`(mulInPlace x y).prod = x * y` (with completely arbitrary destructive `leftBuf` and
`rightBuf` overwrites and arbitrary initial `s.c`), `(inPlaceStep mulInPlace s).c` equals
`s.a.mul s.b`. -/
theorem inPlaceStep_correct {α : Type*} [Ring α] {mulInPlace : α → α → InPlaceResult α}
    (hmul : ∀ x y : α, (mulInPlace x y).prod = x * y) (s : InPlaceState α) :
    (inPlaceStep mulInPlace s).c = s.a.mul s.b := by
  ext <;>
    simp only [inPlaceStep, Quadrants.mul_q11, Quadrants.mul_q12, Quadrants.mul_q21,
      Quadrants.mul_q22, hmul, sub_eq_add_neg, mul_add, add_mul, mul_neg, neg_mul,
      neg_add_rev, neg_neg] <;>
    abel

/-- Recursive *In-Place Winograd* algorithm for `2 ^ k × 2 ^ k` matrices using `inPlaceStep`
(`Tabela 3`, `main.tex:453-474`) with zero auxiliary temporary buffers at every recursion
level. -/
@[expose] def inPlaceWinogradMul {R : Type*} [Ring R] :
    ∀ k : ℕ, Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R →
      Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R →
      InPlaceResult (Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R)
  | 0, A, B =>
      { leftBuf := A
        rightBuf := B
        prod := A * B }
  | k + 1, A, B =>
      let init : InPlaceState (Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R) :=
        { a := splitQuadrants A
          b := splitQuadrants B
          c := ⟨0, 0, 0, 0⟩ }
      let fin := inPlaceStep (inPlaceWinogradMul k) init
      { leftBuf := joinQuadrants fin.a
        rightBuf := joinQuadrants fin.b
        prod := joinQuadrants fin.c }

/-- Correctness of recursive *In-Place Winograd* (`Tabela 3`, `main.tex:453-474`):
`(inPlaceWinogradMul k A B).prod = A * B` for every `k : ℕ` and every associative ring `R`. -/
theorem inPlaceWinogradMul_eq_mul {R : Type*} [Ring R] :
    ∀ (k : ℕ) (A B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R),
      (inPlaceWinogradMul k A B).prod = A * B
  | 0, _, _ => rfl
  | k + 1, A, B => by
      simp only [inPlaceWinogradMul]
      rw [inPlaceStep_correct (inPlaceWinogradMul_eq_mul k), ← splitQuadrants_mul,
        joinQuadrants_splitQuadrants]

end InPlaceWinograd

end Papers.arxiv_2309_00628
