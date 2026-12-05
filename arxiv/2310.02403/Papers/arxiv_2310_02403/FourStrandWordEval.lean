module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joel Gibson, Geordie Williamson, Oded
   Yacobi, "4-Strand Burau is Unfaithful Modulo 5", arXiv:2310.02403,
   https://arxiv.org/abs/2310.02403v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Joel Gibson, Geordie Williamson, and Oded
Yacobi, "4-strand Burau is unfaithful modulo 5", arXiv:2310.02403 (v1),
https://arxiv.org/abs/2310.02403v1. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2310_02403/README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Tactic.Ring

/-!
# Exact Sparse Laurent Matrix Traces for the $4$-Strand Kernel Words

This module defines the executable sparse Laurent-polynomial matrix evaluator `evalWord4` and
verifies the $25$-letter chunk evaluation traces of the three Artin generator words $\sigma$
(`kappaWord`, length $162$), $\sigma_1$ (`kappaOneWord`, length $174$), and $\sigma_2$
(`kappaTwoWord`, length $198$) from Section 5 of Joel Gibson, Geordie Williamson, and Oded Yacobi,
*4-strand Burau is unfaithful modulo 5* (`arXiv:2310.02403v1`), over $\mathbb{F}_5$ and
$\mathbb{F}_7$.

## Main declarations

- `SparseMat3`, `sparseMat3One`, `sparseAntiDiag3`, `stepGen4`, `evalWord4`, `evalWord4Aux`.
- `kappaWord`, `kappaOneWord`, `kappaTwoWord`.
- `evalWord4Aux_kappa_mod5`, `evalWord4Aux_kappaOne_mod5`, `evalWord4Aux_kappaTwo_mod5`.
- `evalWord4Aux_kappa_mod7`, `evalWord4Aux_kappaOne_mod7`, `evalWord4Aux_kappaTwo_mod7`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_02403

/-- Insert a monomial `c * v^k` into a strictly degree-sorted list of `(exponent, coefficient)`
pairs, cancelling zero sums. -/
def insertTerm {R : Type*} [Add R] [Zero R] [DecidableEq R] (k : ℤ) (c : R) :
    List (ℤ × R) → List (ℤ × R)
  | [] => if c = 0 then [] else [(k, c)]
  | (k', c') :: xs =>
    if k < k' then
      if c = 0 then (k', c') :: xs else (k, c) :: (k', c') :: xs
    else if k = k' then
      let s := c + c'
      if s = 0 then xs else (k', s) :: xs
    else
      (k', c') :: insertTerm k c xs

/-- Add two sparse Laurent polynomials represented as degree-sorted lists. -/
def sparseAdd {R : Type*} [Add R] [Zero R] [DecidableEq R] (xs ys : List (ℤ × R)) :
    List (ℤ × R) :=
  xs.foldl (fun acc p ↦ insertTerm p.1 p.2 acc) ys

/-- Multiply a sparse Laurent polynomial by `-v^d`. -/
def shiftNeg {R : Type*} [Neg R] (d : ℤ) (xs : List (ℤ × R)) : List (ℤ × R) :=
  xs.map fun p ↦ (p.1 + d, -p.2)

/-- Sparse $3 \times 3$ matrix over $R[v, v^{-1}]$. -/
structure SparseMat3 (R : Type*) where
  /-- Entry `(0, 0)` of the sparse $3 \times 3$ matrix. -/
  m00 : List (ℤ × R)
  /-- Entry `(0, 1)` of the sparse $3 \times 3$ matrix. -/
  m01 : List (ℤ × R)
  /-- Entry `(0, 2)` of the sparse $3 \times 3$ matrix. -/
  m02 : List (ℤ × R)
  /-- Entry `(1, 0)` of the sparse $3 \times 3$ matrix. -/
  m10 : List (ℤ × R)
  /-- Entry `(1, 1)` of the sparse $3 \times 3$ matrix. -/
  m11 : List (ℤ × R)
  /-- Entry `(1, 2)` of the sparse $3 \times 3$ matrix. -/
  m12 : List (ℤ × R)
  /-- Entry `(2, 0)` of the sparse $3 \times 3$ matrix. -/
  m20 : List (ℤ × R)
  /-- Entry `(2, 1)` of the sparse $3 \times 3$ matrix. -/
  m21 : List (ℤ × R)
  /-- Entry `(2, 2)` of the sparse $3 \times 3$ matrix. -/
  m22 : List (ℤ × R)
deriving DecidableEq

/-- Entry `(i, j)` of a `SparseMat3`. -/
def SparseMat3.get {R : Type*} (A : SparseMat3 R) (i j : Fin 3) : List (ℤ × R) :=
  match i, j with
  | 0, 0 => A.m00
  | 0, 1 => A.m01
  | 0, 2 => A.m02
  | 1, 0 => A.m10
  | 1, 1 => A.m11
  | 1, 2 => A.m12
  | 2, 0 => A.m20
  | 2, 1 => A.m21
  | 2, 2 => A.m22

/-- Sparse $3 \times 3$ identity matrix. -/
def sparseMat3One {R : Type*} [One R] [Add R] [Zero R] [DecidableEq R] : SparseMat3 R :=
  let u := insertTerm (0 : ℤ) (1 : R) []
  { m00 := u, m01 := [], m02 := [],
    m10 := [], m11 := u, m12 := [],
    m20 := [], m21 := [], m22 := u }

/-- Sparse $3 \times 3$ anti-diagonal matrix `-v^{deg} J_3`. -/
def sparseAntiDiag3 {R : Type*} [One R] [Neg R] [Add R] [Zero R] [DecidableEq R]
    (deg : ℤ) : SparseMat3 R :=
  let a := insertTerm deg (-1 : R) []
  { m00 := [], m01 := [], m02 := a,
    m10 := [], m11 := a, m12 := [],
    m20 := a, m21 := [], m22 := [] }

/-- Right-multiply `A : SparseMat3 R` by the $4$-strand reduced Burau generator matrix for
$\sigma_{k+1}$ (`k : Fin 3`). -/
def stepGen4 {R : Type*} [Neg R] [Add R] [Zero R] [DecidableEq R]
    (A : SparseMat3 R) (k : Fin 3) : SparseMat3 R :=
  match k with
  | 0 =>
    { m00 := shiftNeg 2 A.m00, m01 := sparseAdd (shiftNeg 1 A.m00) A.m01, m02 := A.m02,
      m10 := shiftNeg 2 A.m10, m11 := sparseAdd (shiftNeg 1 A.m10) A.m11, m12 := A.m12,
      m20 := shiftNeg 2 A.m20, m21 := sparseAdd (shiftNeg 1 A.m20) A.m21, m22 := A.m22 }
  | 1 =>
    { m00 := sparseAdd A.m00 (shiftNeg 1 A.m01), m01 := shiftNeg 2 A.m01,
      m02 := sparseAdd (shiftNeg 1 A.m01) A.m02,
      m10 := sparseAdd A.m10 (shiftNeg 1 A.m11), m11 := shiftNeg 2 A.m11,
      m12 := sparseAdd (shiftNeg 1 A.m11) A.m12,
      m20 := sparseAdd A.m20 (shiftNeg 1 A.m21), m21 := shiftNeg 2 A.m21,
      m22 := sparseAdd (shiftNeg 1 A.m21) A.m22 }
  | 2 =>
    { m00 := A.m00, m01 := sparseAdd A.m01 (shiftNeg 1 A.m02), m02 := shiftNeg 2 A.m02,
      m10 := A.m10, m11 := sparseAdd A.m11 (shiftNeg 1 A.m12), m12 := shiftNeg 2 A.m12,
      m20 := A.m20, m21 := sparseAdd A.m21 (shiftNeg 1 A.m22), m22 := shiftNeg 2 A.m22 }

/-- Evaluate a positive Artin word `w : List (Fin 3)` in $\pi_4$ via sparse matrices. -/
def evalWord4 {R : Type*} [One R] [Neg R] [Add R] [Zero R] [DecidableEq R]
    (w : List (Fin 3)) : SparseMat3 R :=
  w.foldl stepGen4 sparseMat3One

/-- Evaluation of `SparseMat3.get` by cases on `(i, j)`. -/
lemma SparseMat3.get_apply {R : Type*} (A : SparseMat3 R) (i j : Fin 3) :
    A.get i j =
      match i, j with
      | 0, 0 => A.m00
      | 0, 1 => A.m01
      | 0, 2 => A.m02
      | 1, 0 => A.m10
      | 1, 1 => A.m11
      | 1, 2 => A.m12
      | 2, 0 => A.m20
      | 2, 1 => A.m21
      | 2, 2 => A.m22 := rfl

/-- Unfolding lemma for `sparseMat3One`. -/
lemma sparseMat3One_def {R : Type*} [One R] [Add R] [Zero R] [DecidableEq R] :
    (sparseMat3One : SparseMat3 R) =
      let u := insertTerm (0 : ℤ) (1 : R) []
      { m00 := u, m01 := [], m02 := [],
        m10 := [], m11 := u, m12 := [],
        m20 := [], m21 := [], m22 := u } := rfl

/-- Unfolding lemma for `sparseAntiDiag3`. -/
lemma sparseAntiDiag3_def {R : Type*} [One R] [Neg R] [Add R] [Zero R] [DecidableEq R]
    (deg : ℤ) :
    (sparseAntiDiag3 deg : SparseMat3 R) =
      let a := insertTerm deg (-1 : R) []
      { m00 := [], m01 := [], m02 := a,
        m10 := [], m11 := a, m12 := [],
        m20 := a, m21 := [], m22 := [] } := rfl

/-- Unfolding lemma for `stepGen4`. -/
lemma stepGen4_def {R : Type*} [Neg R] [Add R] [Zero R] [DecidableEq R]
    (A : SparseMat3 R) (k : Fin 3) :
    stepGen4 A k =
      match k with
      | 0 =>
        { m00 := shiftNeg 2 A.m00, m01 := sparseAdd (shiftNeg 1 A.m00) A.m01, m02 := A.m02,
          m10 := shiftNeg 2 A.m10, m11 := sparseAdd (shiftNeg 1 A.m10) A.m11, m12 := A.m12,
          m20 := shiftNeg 2 A.m20, m21 := sparseAdd (shiftNeg 1 A.m20) A.m21, m22 := A.m22 }
      | 1 =>
        { m00 := sparseAdd A.m00 (shiftNeg 1 A.m01), m01 := shiftNeg 2 A.m01,
          m02 := sparseAdd (shiftNeg 1 A.m01) A.m02,
          m10 := sparseAdd A.m10 (shiftNeg 1 A.m11), m11 := shiftNeg 2 A.m11,
          m12 := sparseAdd (shiftNeg 1 A.m11) A.m12,
          m20 := sparseAdd A.m20 (shiftNeg 1 A.m21), m21 := shiftNeg 2 A.m21,
          m22 := sparseAdd (shiftNeg 1 A.m21) A.m22 }
      | 2 =>
        { m00 := A.m00, m01 := sparseAdd A.m01 (shiftNeg 1 A.m02), m02 := shiftNeg 2 A.m02,
          m10 := A.m10, m11 := sparseAdd A.m11 (shiftNeg 1 A.m12), m12 := shiftNeg 2 A.m12,
          m20 := A.m20, m21 := sparseAdd A.m21 (shiftNeg 1 A.m22), m22 := shiftNeg 2 A.m22 } := rfl

/-- Unfolding lemma for `evalWord4`. -/
lemma evalWord4_def {R : Type*} [One R] [Neg R] [Add R] [Zero R] [DecidableEq R]
    (w : List (Fin 3)) :
    (evalWord4 w : SparseMat3 R) = w.foldl stepGen4 sparseMat3One := rfl

/-- Chunked $25$-letter evaluation helper for `evalWord4`. -/
def evalWord4Aux {R : Type*} [Neg R] [Add R] [Zero R] [DecidableEq R] :
    ℕ → List (Fin 3) → SparseMat3 R → SparseMat3 R
  | 0, _, acc => acc
  | _ + 1, [], acc => acc
  | n + 1, w, acc => evalWord4Aux n (w.drop 25) ((w.take 25).foldl stepGen4 acc)

lemma evalWord4Aux_eq_foldl {R : Type*} [Neg R] [Add R] [Zero R] [DecidableEq R] :
    ∀ (n : ℕ) (w : List (Fin 3)) (acc : SparseMat3 R),
      w.length ≤ 25 * n → evalWord4Aux n w acc = w.foldl stepGen4 acc
  | 0, [], _, _ => rfl
  | 0, _ :: _, _, hlen => by simp at hlen
  | n + 1, [], _, _ => rfl
  | n + 1, a :: as, acc, hlen => by
    simp only [evalWord4Aux]
    have hlen' : ((a :: as).drop 25).length ≤ 25 * n := by
      simp only [List.length_drop, List.length_cons] at hlen ⊢
      omega
    rw [evalWord4Aux_eq_foldl n ((a :: as).drop 25) _ hlen', ← List.foldl_append,
      List.take_append_drop]

/-- Iterated `List.drop 25` helper for chunked trace proofs. -/
def drop25Iter {α : Type*} : ℕ → List α → List α
  | 0, xs => xs
  | k + 1, xs => drop25Iter k (xs.drop 25)

private lemma drop25Iter_succ_eq {α : Type*} :
    ∀ (k : ℕ) (w : List α), drop25Iter (k + 1) w = (drop25Iter k w).drop 25
  | 0, _ => rfl
  | k + 1, w => drop25Iter_succ_eq k (w.drop 25)

lemma evalWord4Aux_step_iter {R : Type*} [Neg R] [Add R] [Zero R] [DecidableEq R]
    (n k : ℕ) (w : List (Fin 3)) (acc acc' : SparseMat3 R)
    (h : ((drop25Iter k w).take 25).foldl stepGen4 acc = acc') :
    evalWord4Aux (n + 1) (drop25Iter k w) acc =
      evalWord4Aux n (drop25Iter (k + 1) w) acc' := by
  have hdrop := drop25Iter_succ_eq k w
  rw [hdrop]
  cases hw : drop25Iter k w with
  | nil =>
    rw [hw] at h
    simp only [List.take_nil, List.foldl_nil] at h
    simp only [evalWord4Aux, List.drop_nil, h]
    cases n <;> rfl
  | cons a as =>
    rw [hw] at h
    simp only [evalWord4Aux, h]

/-- The $162$-letter positive Artin generator word $\sigma$ (`0`-indexed in `Fin 3`, where
`0, 1, 2` represent $\sigma_1, \sigma_2, \sigma_3$) appearing in the smallest modulo-$5$ kernel
element $\kappa = \Delta^{-27}\sigma$ (`main.tex`, lines 807–816). -/
def kappaWord : List (Fin 3) :=
  [0, 2, 0, 2, 0, 2, 1, 1, 0, 2, 2, 1, 1, 0, 2, 2, 1, 1, 1, 0, 2, 0, 2, 1, 0, 1, 0, 2, 0, 2,
   1, 0, 1, 0, 2, 0, 2, 1, 1, 1, 0, 2, 2, 1, 1, 0, 2, 2, 1, 1, 0, 2, 0, 2, 0, 1, 2, 1, 0, 0,
   2, 1, 0, 1, 0, 2, 0, 2, 1, 0, 1, 0, 2, 0, 2, 1, 1, 0, 2, 1, 1, 0, 2, 1, 1, 1, 0, 2, 2, 1,
   1, 0, 2, 2, 1, 1, 0, 2, 0, 1, 2, 1, 0, 0, 2, 1, 0, 1, 0, 2, 0, 2, 1, 0, 1, 0, 2, 0, 1, 2,
   1, 0, 0, 2, 1, 1, 0, 2, 2, 1, 1, 0, 2, 2, 1, 1, 1, 0, 2, 1, 1, 0, 2, 0, 1, 2, 1, 1, 0, 2,
   0, 1, 2, 1, 1, 0, 2, 0, 1, 2, 1, 0]

/-- The $174$-letter positive Artin generator word $\sigma_1$ appearing in $\kappa_1 =
\Delta^{-29}\sigma_1$ (`main.tex`, lines 854–863). -/
def kappaOneWord : List (Fin 3) :=
  [0, 1, 0, 2, 1, 1, 0, 2, 0, 2, 1, 1, 1, 0, 2, 0, 1, 1, 0, 2, 0, 1, 1, 0, 2, 0, 2, 0, 1, 2,
   1, 0, 0, 1, 2, 1, 1, 0, 2, 0, 1, 2, 1, 1, 0, 2, 0, 2, 1, 1, 1, 0, 2, 0, 1, 1, 0, 2, 0, 1,
   1, 1, 0, 2, 0, 1, 2, 1, 1, 0, 2, 0, 1, 2, 1, 1, 0, 2, 0, 1, 2, 1, 0, 0, 2, 0, 2, 0, 2, 1,
   1, 0, 2, 0, 1, 1, 0, 2, 0, 1, 1, 1, 0, 2, 1, 1, 0, 2, 0, 2, 1, 0, 1, 0, 2, 0, 2, 1, 0, 1,
   0, 2, 0, 1, 2, 1, 0, 0, 2, 1, 1, 0, 2, 2, 1, 1, 0, 2, 2, 1, 1, 0, 2, 0, 1, 2, 1, 0, 0, 2,
   1, 0, 1, 0, 2, 0, 2, 1, 0, 1, 0, 2, 0, 2, 1, 1, 0, 2, 1, 1, 1, 0, 2, 0]

/-- The $198$-letter positive Artin generator word $\sigma_2$ appearing in $\kappa_2 =
\Delta^{-33}\sigma_2$ (`main.tex`, lines 864–873). -/
def kappaTwoWord : List (Fin 3) :=
  [0, 2, 0, 2, 0, 2, 1, 1, 0, 2, 2, 1, 1, 0, 2, 2, 1, 1, 0, 2, 0, 1, 2, 1, 0, 0, 2, 1, 0, 1,
   0, 2, 0, 2, 1, 0, 1, 0, 2, 0, 2, 1, 1, 1, 0, 2, 2, 1, 1, 0, 2, 2, 1, 1, 0, 2, 0, 1, 2, 1,
   0, 0, 2, 1, 0, 1, 0, 2, 0, 2, 1, 0, 1, 0, 2, 0, 2, 1, 1, 1, 0, 2, 2, 1, 1, 0, 2, 2, 1, 1,
   0, 2, 0, 1, 2, 1, 0, 0, 2, 1, 0, 1, 0, 2, 0, 2, 1, 0, 1, 0, 2, 0, 2, 1, 1, 1, 0, 2, 2, 1,
   1, 0, 2, 2, 1, 1, 0, 2, 0, 1, 2, 1, 0, 0, 2, 1, 0, 1, 0, 2, 0, 2, 1, 0, 1, 0, 2, 0, 2, 1,
   1, 1, 0, 2, 2, 1, 1, 0, 2, 2, 1, 1, 0, 2, 0, 1, 2, 1, 0, 0, 2, 1, 0, 1, 0, 2, 0, 2, 1, 0,
   1, 0, 2, 0, 2, 1, 1, 0, 2, 1, 1, 0, 2, 1, 1, 0, 2, 1]

/-- Unfolding lemma for `kappaWord`. -/
lemma kappaWord_def :
    kappaWord =
      [0, 2, 0, 2, 0, 2, 1, 1, 0, 2, 2, 1, 1, 0, 2, 2, 1, 1, 1, 0, 2, 0, 2, 1, 0, 1, 0, 2, 0, 2,
       1, 0, 1, 0, 2, 0, 2, 1, 1, 1, 0, 2, 2, 1, 1, 0, 2, 2, 1, 1, 0, 2, 0, 2, 0, 1, 2, 1, 0, 0,
       2, 1, 0, 1, 0, 2, 0, 2, 1, 0, 1, 0, 2, 0, 2, 1, 1, 0, 2, 1, 1, 0, 2, 1, 1, 1, 0, 2, 2, 1,
       1, 0, 2, 2, 1, 1, 0, 2, 0, 1, 2, 1, 0, 0, 2, 1, 0, 1, 0, 2, 0, 2, 1, 0, 1, 0, 2, 0, 1, 2,
       1, 0, 0, 2, 1, 1, 0, 2, 2, 1, 1, 0, 2, 2, 1, 1, 1, 0, 2, 1, 1, 0, 2, 0, 1, 2, 1, 1, 0, 2,
       0, 1, 2, 1, 1, 0, 2, 0, 1, 2, 1, 0] := rfl

/-- Unfolding lemma for `kappaOneWord`. -/
lemma kappaOneWord_def :
    kappaOneWord =
      [0, 1, 0, 2, 1, 1, 0, 2, 0, 2, 1, 1, 1, 0, 2, 0, 1, 1, 0, 2, 0, 1, 1, 0, 2, 0, 2, 0, 1, 2,
       1, 0, 0, 1, 2, 1, 1, 0, 2, 0, 1, 2, 1, 1, 0, 2, 0, 2, 1, 1, 1, 0, 2, 0, 1, 1, 0, 2, 0, 1,
       1, 1, 0, 2, 0, 1, 2, 1, 1, 0, 2, 0, 1, 2, 1, 1, 0, 2, 0, 1, 2, 1, 0, 0, 2, 0, 2, 0, 2, 1,
       1, 0, 2, 0, 1, 1, 0, 2, 0, 1, 1, 1, 0, 2, 1, 1, 0, 2, 0, 2, 1, 0, 1, 0, 2, 0, 2, 1, 0, 1,
       0, 2, 0, 1, 2, 1, 0, 0, 2, 1, 1, 0, 2, 2, 1, 1, 0, 2, 2, 1, 1, 0, 2, 0, 1, 2, 1, 0, 0, 2,
       1, 0, 1, 0, 2, 0, 2, 1, 0, 1, 0, 2, 0, 2, 1, 1, 0, 2, 1, 1, 1, 0, 2, 0] := rfl

/-- Unfolding lemma for `kappaTwoWord`. -/
lemma kappaTwoWord_def :
    kappaTwoWord =
      [0, 2, 0, 2, 0, 2, 1, 1, 0, 2, 2, 1, 1, 0, 2, 2, 1, 1, 0, 2, 0, 1, 2, 1, 0, 0, 2, 1, 0, 1,
       0, 2, 0, 2, 1, 0, 1, 0, 2, 0, 2, 1, 1, 1, 0, 2, 2, 1, 1, 0, 2, 2, 1, 1, 0, 2, 0, 1, 2, 1,
       0, 0, 2, 1, 0, 1, 0, 2, 0, 2, 1, 0, 1, 0, 2, 0, 2, 1, 1, 1, 0, 2, 2, 1, 1, 0, 2, 2, 1, 1,
       0, 2, 0, 1, 2, 1, 0, 0, 2, 1, 0, 1, 0, 2, 0, 2, 1, 0, 1, 0, 2, 0, 2, 1, 1, 1, 0, 2, 2, 1,
       1, 0, 2, 2, 1, 1, 0, 2, 0, 1, 2, 1, 0, 0, 2, 1, 0, 1, 0, 2, 0, 2, 1, 0, 1, 0, 2, 0, 2, 1,
       1, 1, 0, 2, 2, 1, 1, 0, 2, 2, 1, 1, 0, 2, 0, 1, 2, 1, 0, 0, 2, 1, 0, 1, 0, 2, 0, 2, 1, 0,
       1, 0, 2, 0, 2, 1, 1, 0, 2, 1, 1, 0, 2, 1, 1, 0, 2, 1] := rfl

theorem evalWord4Aux_kappa_mod5 :
    evalWord4Aux 9 kappaWord (sparseMat3One : SparseMat3 (ZMod 5)) =
      sparseAntiDiag3 (4 * (2 * 13 + 1)) := by
  let s1 : SparseMat3 (ZMod 5) :=
    { m00 := [(12, 1), (14, 3), (16, 2), (18, 1), (20, 1), (22, 4), (24, 4), (26, 4), (28, 1)],
      m01 := [(11, 3), (13, 3), (15, 1), (19, 3), (23, 1), (27, 4)],
      m02 := [(16, 4), (18, 3), (20, 3), (24, 1), (26, 4)],
      m10 := [(11, 4), (13, 3), (15, 2), (17, 1), (19, 1), (23, 4)],
      m11 := [(10, 2), (12, 4), (14, 2), (16, 1), (20, 1), (22, 1)],
      m12 := [(11, 3), (13, 3), (15, 3), (21, 1)],
      m20 := [(12, 1), (14, 4), (16, 3), (18, 2), (20, 4), (22, 4), (24, 1), (28, 1)],
      m21 := [(11, 3), (13, 3), (15, 1), (17, 4), (21, 2), (23, 3), (25, 4), (27, 4)],
      m22 := [(12, 4), (14, 3), (16, 4), (18, 4), (20, 2), (22, 3), (26, 4)] }
  let s2 : SparseMat3 (ZMod 5) :=
    { m00 := [(20, 1), (22, 4), (24, 4), (26, 1), (28, 4), (30, 1), (32, 2), (34, 3), (36, 2),
        (38, 4), (40, 1), (42, 3), (44, 4)],
      m01 := [(23, 1), (27, 1), (29, 2), (31, 3), (33, 2), (37, 4), (39, 2), (41, 2), (43, 3),
        (45, 4)],
      m02 := [(20, 4), (22, 2), (24, 2), (28, 4), (30, 2), (32, 4), (34, 1), (36, 4), (40, 1),
        (42, 2), (44, 4)],
      m10 := [(25, 3), (27, 4), (37, 2), (39, 1)],
      m11 := [(28, 3), (30, 2), (32, 3), (34, 2), (36, 3), (38, 2), (40, 1)],
      m12 := [(25, 2), (27, 4), (37, 3), (39, 1)],
      m20 := [(20, 4), (22, 2), (24, 2), (26, 4), (30, 1), (40, 1), (42, 2), (44, 4)],
      m21 := [(23, 4), (25, 1), (27, 1), (29, 2), (31, 4), (35, 2), (37, 3), (39, 4), (41, 2),
        (43, 2), (45, 4)],
      m22 := [(20, 1), (22, 2), (24, 3), (26, 3), (28, 3), (30, 2), (32, 1), (34, 2), (36, 4),
        (38, 3), (42, 1), (44, 4)] }
  let s3 : SparseMat3 (ZMod 5) :=
    { m00 := [(44, 2), (46, 3), (48, 4), (54, 2), (60, 3), (62, 4), (64, 1), (66, 2)],
      m01 := [(37, 2), (39, 4), (45, 1), (47, 2), (49, 2), (51, 1), (53, 1), (57, 2), (59, 2),
        (61, 3)],
      m02 := [(40, 3), (44, 2), (48, 2), (50, 1), (54, 3), (56, 4), (58, 2), (60, 2), (62, 2),
        (64, 1), (66, 3)],
      m10 := [(47, 4), (49, 4), (51, 4), (53, 4), (55, 2), (57, 4), (59, 4), (61, 3)],
      m11 := [(46, 4), (48, 3), (50, 2), (54, 3), (56, 2)],
      m12 := [(47, 4), (49, 4), (53, 4), (55, 1), (59, 4), (61, 2)],
      m20 := [(44, 3), (46, 4), (50, 2), (54, 2), (56, 4), (58, 1), (60, 3), (62, 1), (64, 3),
        (66, 2)],
      m21 := [(37, 3), (39, 3), (41, 3), (43, 1), (45, 1), (49, 1), (51, 4), (53, 3), (57, 3),
        (61, 3)],
      m22 := [(40, 2), (42, 3), (44, 4), (46, 4), (48, 3), (50, 1), (52, 4), (54, 2), (56, 3),
        (58, 2), (60, 4), (62, 2), (64, 4), (66, 3)] }
  let s4 : SparseMat3 (ZMod 5) :=
    { m00 := [(52, 1), (54, 4), (56, 1), (58, 4), (60, 2), (62, 3), (64, 1), (66, 4), (68, 3),
        (74, 2), (76, 1)],
      m01 := [(51, 4), (53, 3), (55, 4), (57, 1), (59, 3), (61, 1), (63, 2), (67, 3), (69, 2),
        (71, 3), (73, 3), (75, 1)],
      m02 := [(48, 1), (50, 1), (52, 3), (54, 4), (56, 2), (58, 3), (60, 4), (62, 4), (64, 1),
        (66, 3), (68, 1), (70, 2), (72, 1)],
      m10 := [(63, 2), (65, 3), (67, 3), (69, 1), (71, 4), (73, 1)],
      m11 := [(62, 3), (64, 1), (66, 2), (68, 1), (70, 4), (72, 3), (74, 1), (76, 4)],
      m12 := [(59, 2), (61, 2), (63, 2), (65, 3), (67, 4), (71, 2), (75, 4)],
      m20 := [(52, 4), (54, 2), (58, 4), (60, 3), (62, 4), (64, 2), (66, 3), (68, 4), (70, 1),
        (74, 3), (76, 1)],
      m21 := [(51, 1), (53, 1), (55, 2), (61, 3), (63, 1), (69, 1), (71, 3), (73, 3), (75, 1)],
      m22 := [(48, 4), (58, 3), (60, 2), (62, 4), (64, 2), (66, 3), (68, 1), (70, 1)] }
  let s5 : SparseMat3 (ZMod 5) :=
    { m00 := [(72, 2), (74, 1), (76, 3), (78, 3), (80, 3), (82, 4), (86, 1), (88, 1), (90, 3)],
      m01 := [(71, 2), (73, 4), (75, 4), (79, 3), (81, 3), (85, 4), (87, 3), (89, 2)],
      m02 := [(74, 3), (76, 1), (80, 4), (82, 2), (84, 2), (88, 1), (90, 2)],
      m10 := [(83, 4), (85, 1), (87, 3), (89, 1), (91, 1), (93, 2), (95, 2)],
      m11 := [(82, 4), (84, 3), (86, 4), (88, 3), (90, 3), (92, 4), (94, 3)],
      m12 := [(87, 2), (89, 3), (93, 1), (95, 3)],
      m20 := [(72, 3), (74, 1), (76, 2), (80, 1), (82, 2), (84, 4), (86, 3), (88, 3), (90, 4),
        (92, 2)],
      m21 := [(71, 3), (73, 3), (75, 4), (79, 2), (83, 1), (87, 2), (89, 2), (91, 3)],
      m22 := [(74, 2), (76, 2), (78, 2), (86, 2), (88, 1), (90, 4), (92, 3)] }
  let s6 : SparseMat3 (ZMod 5) :=
    { m00 := [],
      m01 := [(99, 1)],
      m02 := [(98, 1)],
      m10 := [(99, 4), (101, 1), (103, 4)],
      m11 := [(100, 3), (102, 2), (104, 4)],
      m12 := [(99, 3), (101, 1)],
      m20 := [(98, 1), (100, 4)],
      m21 := [(99, 1), (101, 4)],
      m22 := [(98, 1)] }
  let s7 : SparseMat3 (ZMod 5) :=
    { m00 := [],
      m01 := [],
      m02 := [(108, 4)],
      m10 := [],
      m11 := [(108, 4)],
      m12 := [],
      m20 := [(108, 4)],
      m21 := [],
      m22 := [] }
  calc evalWord4Aux 9 (drop25Iter 0 kappaWord) (sparseMat3One : SparseMat3 (ZMod 5))
      = evalWord4Aux 8 (drop25Iter 1 kappaWord) s1 :=
        evalWord4Aux_step_iter 8 0 kappaWord _ _ (by decide)
    _ = evalWord4Aux 7 (drop25Iter 2 kappaWord) s2 :=
        evalWord4Aux_step_iter 7 1 kappaWord _ _ (by decide)
    _ = evalWord4Aux 6 (drop25Iter 3 kappaWord) s3 :=
        evalWord4Aux_step_iter 6 2 kappaWord _ _ (by decide)
    _ = evalWord4Aux 5 (drop25Iter 4 kappaWord) s4 :=
        evalWord4Aux_step_iter 5 3 kappaWord _ _ (by decide)
    _ = evalWord4Aux 4 (drop25Iter 5 kappaWord) s5 :=
        evalWord4Aux_step_iter 4 4 kappaWord _ _ (by decide)
    _ = evalWord4Aux 3 (drop25Iter 6 kappaWord) s6 :=
        evalWord4Aux_step_iter 3 5 kappaWord _ _ (by decide)
    _ = evalWord4Aux 2 (drop25Iter 7 kappaWord) s7 :=
        evalWord4Aux_step_iter 2 6 kappaWord _ _ (by decide)
    _ = sparseAntiDiag3 (4 * (2 * 13 + 1)) := by decide

theorem evalWord4Aux_kappaOne_mod5 :
    evalWord4Aux 9 kappaOneWord (sparseMat3One : SparseMat3 (ZMod 5)) =
      sparseAntiDiag3 (4 * (2 * 14 + 1)) := by
  let s1 : SparseMat3 (ZMod 5) :=
    { m00 := [(12, 3), (14, 4), (18, 2), (20, 4), (22, 4), (24, 4), (26, 4)],
      m01 := [(13, 4), (15, 3), (17, 4), (21, 1), (25, 4)],
      m02 := [(12, 2), (14, 2), (16, 3), (18, 2), (20, 1), (22, 2), (26, 4)],
      m10 := [(13, 2), (15, 2), (19, 2), (21, 1), (23, 3), (25, 3), (27, 2)],
      m11 := [(14, 3), (16, 4), (18, 4), (20, 2), (22, 3), (24, 1), (26, 2)],
      m12 := [(13, 3), (15, 4), (17, 3), (19, 2), (21, 4), (23, 1), (25, 1), (27, 2)],
      m20 := [(10, 2), (12, 3), (16, 1), (20, 4), (22, 3), (24, 3), (26, 3)],
      m21 := [(13, 1), (17, 3), (19, 1), (21, 2), (25, 3)],
      m22 := [(10, 3), (14, 4), (16, 4), (18, 4), (20, 3), (22, 4), (26, 3)] }
  let s2 : SparseMat3 (ZMod 5) :=
    { m00 := [(20, 1), (22, 4), (24, 1), (26, 1), (30, 2), (32, 3), (36, 3), (38, 1), (40, 1),
        (42, 3), (44, 2), (46, 2)],
      m01 := [(23, 4), (25, 1), (27, 1), (29, 4), (33, 3), (35, 4), (37, 2), (39, 1), (41, 3),
        (43, 4), (45, 2)],
      m02 := [(20, 1), (22, 3), (24, 4), (26, 2), (28, 2), (32, 2), (36, 4), (38, 2), (40, 3),
        (42, 4), (46, 3)],
      m10 := [(21, 2), (23, 4), (29, 3), (31, 4), (33, 1), (35, 3), (37, 1), (39, 2), (41, 4),
        (43, 2), (45, 4), (47, 1)],
      m11 := [(24, 3), (26, 1), (28, 4), (30, 2), (34, 3), (36, 4), (38, 4), (40, 4), (46, 1)],
      m12 := [(21, 2), (23, 2), (27, 1), (29, 4), (33, 4), (37, 2), (39, 2), (41, 1), (43, 2),
        (45, 2), (47, 4)],
      m20 := [(20, 2), (22, 3), (24, 2), (26, 2), (28, 1), (30, 3), (32, 2), (34, 2), (36, 3),
        (42, 1), (44, 4), (46, 4)],
      m21 := [(23, 3), (25, 2), (27, 2), (29, 3), (31, 4), (33, 3), (41, 1), (43, 3), (45, 4)],
      m22 := [(20, 2), (22, 1), (24, 3), (26, 4), (30, 3), (32, 3), (34, 4), (36, 4), (38, 4),
        (40, 3), (42, 3), (46, 1)] }
  let s3 : SparseMat3 (ZMod 5) :=
    { m00 := [(36, 1), (38, 4), (40, 3), (42, 1), (44, 2), (46, 3), (48, 3), (52, 1), (56, 1),
        (60, 3), (62, 3)],
      m01 := [(35, 2), (37, 2), (39, 1), (41, 2), (43, 1), (45, 4), (47, 1), (49, 2), (51, 1),
        (53, 4), (55, 3), (57, 2), (59, 2), (61, 1), (63, 3)],
      m02 := [(36, 1), (38, 3), (44, 1), (46, 1), (48, 2), (50, 4), (52, 4), (54, 4), (56, 3),
        (58, 3), (60, 2), (62, 2), (64, 1)],
      m10 := [(37, 2), (39, 4), (41, 4), (43, 2), (49, 3), (51, 2), (53, 3), (55, 2), (57, 3),
        (61, 1), (63, 4)],
      m11 := [(36, 4), (38, 1), (40, 2), (44, 3), (46, 4), (48, 3), (54, 4), (56, 4), (58, 2),
        (60, 3), (64, 4)],
      m12 := [(37, 2), (39, 2), (41, 2), (43, 3), (45, 4), (47, 4), (49, 3), (51, 2), (53, 4),
        (57, 3), (59, 3), (65, 3)],
      m20 := [(36, 2), (38, 3), (40, 1), (42, 2), (48, 4), (50, 3), (56, 2), (60, 1), (62, 1)],
      m21 := [(35, 4), (37, 4), (39, 2), (41, 4), (43, 4), (47, 3), (49, 3), (51, 3), (53, 1),
        (55, 1), (57, 4), (59, 4), (61, 2), (63, 1)],
      m22 := [(36, 2), (38, 1), (44, 3), (48, 4), (50, 4), (54, 4), (56, 1), (58, 1), (60, 4),
        (62, 4), (64, 2)] }
  let s4 : SparseMat3 (ZMod 5) :=
    { m00 := [(56, 2), (58, 4), (60, 4), (62, 4), (64, 3), (70, 4), (72, 2), (74, 2), (80, 4)],
      m01 := [(57, 2), (59, 1), (65, 3), (67, 2), (71, 4), (73, 3), (75, 2), (77, 2)],
      m02 := [(56, 3), (58, 3), (62, 4), (64, 2), (66, 2), (68, 4), (70, 3), (72, 3), (74, 2),
        (76, 4), (78, 1), (80, 4)],
      m10 := [(57, 4), (61, 4), (63, 2), (65, 1), (67, 2), (69, 1), (71, 1), (73, 2), (75, 2),
        (77, 4), (79, 1), (81, 2)],
      m11 := [(58, 4), (60, 4), (62, 3), (64, 2), (66, 1), (68, 3), (70, 1), (72, 4), (74, 4),
        (76, 4), (78, 1)],
      m12 := [(57, 1), (59, 4), (61, 1), (65, 2), (67, 1), (69, 4), (73, 3), (75, 4), (79, 4),
        (81, 2)],
      m20 := [(56, 4), (58, 1), (60, 4), (62, 1), (66, 1), (70, 2), (72, 4), (74, 4), (80, 3)],
      m21 := [(57, 4), (61, 4), (63, 1), (65, 3), (67, 1), (71, 3), (73, 1), (75, 4), (77, 4)],
      m22 := [(56, 1), (58, 3), (60, 2), (62, 1), (64, 2), (66, 4), (68, 4), (72, 1), (74, 4),
        (76, 3), (78, 2), (80, 3)] }
  let s5 : SparseMat3 (ZMod 5) :=
    { m00 := [(76, 4), (80, 4), (82, 2), (86, 2), (88, 3), (90, 2), (92, 1), (94, 3)],
      m01 := [(73, 1), (75, 4), (77, 4), (79, 3), (81, 1), (83, 2), (89, 2), (91, 1), (95, 2)],
      m02 := [(74, 1), (82, 3), (84, 4), (86, 2), (88, 2), (90, 4), (92, 3), (94, 1), (96, 2),
        (98, 3)],
      m10 := [(77, 3), (79, 4), (83, 3), (85, 2), (91, 3), (95, 4)],
      m11 := [(74, 2), (76, 4), (78, 3), (80, 2), (82, 4), (84, 4), (88, 3), (90, 3), (94, 3),
        (96, 1)],
      m12 := [(75, 2), (77, 1), (79, 1), (81, 3), (83, 1), (85, 2), (87, 3), (89, 4), (91, 4),
        (93, 2), (95, 4), (97, 3), (99, 4)],
      m20 := [(76, 3), (78, 2), (80, 3), (82, 2), (84, 3), (86, 4), (88, 1), (90, 4), (92, 2),
        (94, 1)],
      m21 := [(73, 2), (75, 2), (77, 4), (79, 4), (81, 4), (83, 2), (85, 2), (89, 4), (91, 2),
        (95, 4)],
      m22 := [(74, 2), (76, 4), (80, 1), (82, 2), (84, 1), (86, 3), (88, 2), (90, 3), (92, 1),
        (94, 2), (96, 4), (98, 1)] }
  let s6 : SparseMat3 (ZMod 5) :=
    { m00 := [(94, 3), (98, 2), (100, 3), (102, 2), (106, 1)],
      m01 := [(93, 2), (97, 1), (99, 1), (101, 1)],
      m02 := [(94, 2), (96, 3), (98, 3), (100, 4), (102, 4), (104, 1), (106, 4), (108, 4)],
      m10 := [(95, 2), (101, 3), (103, 2), (105, 4), (107, 3)],
      m11 := [(94, 3), (98, 2), (100, 1), (102, 3)],
      m12 := [(95, 3), (97, 2), (103, 1), (105, 3), (107, 3), (109, 2)],
      m20 := [(92, 2), (94, 3), (96, 3), (98, 3), (100, 4), (102, 4), (106, 2)],
      m21 := [(91, 3), (93, 2), (95, 4), (97, 2), (99, 3), (101, 2)],
      m22 := [(92, 3), (94, 4), (98, 1), (100, 1), (102, 3), (104, 2), (106, 3), (108, 3)] }
  let s7 : SparseMat3 (ZMod 5) :=
    { m00 := [],
      m01 := [],
      m02 := [(116, 4)],
      m10 := [],
      m11 := [(116, 4)],
      m12 := [],
      m20 := [(116, 4)],
      m21 := [],
      m22 := [] }
  calc evalWord4Aux 9 (drop25Iter 0 kappaOneWord) (sparseMat3One : SparseMat3 (ZMod 5))
      = evalWord4Aux 8 (drop25Iter 1 kappaOneWord) s1 :=
        evalWord4Aux_step_iter 8 0 kappaOneWord _ _ (by decide)
    _ = evalWord4Aux 7 (drop25Iter 2 kappaOneWord) s2 :=
        evalWord4Aux_step_iter 7 1 kappaOneWord _ _ (by decide)
    _ = evalWord4Aux 6 (drop25Iter 3 kappaOneWord) s3 :=
        evalWord4Aux_step_iter 6 2 kappaOneWord _ _ (by decide)
    _ = evalWord4Aux 5 (drop25Iter 4 kappaOneWord) s4 :=
        evalWord4Aux_step_iter 5 3 kappaOneWord _ _ (by decide)
    _ = evalWord4Aux 4 (drop25Iter 5 kappaOneWord) s5 :=
        evalWord4Aux_step_iter 4 4 kappaOneWord _ _ (by decide)
    _ = evalWord4Aux 3 (drop25Iter 6 kappaOneWord) s6 :=
        evalWord4Aux_step_iter 3 5 kappaOneWord _ _ (by decide)
    _ = evalWord4Aux 2 (drop25Iter 7 kappaOneWord) s7 :=
        evalWord4Aux_step_iter 2 6 kappaOneWord _ _ (by decide)
    _ = sparseAntiDiag3 (4 * (2 * 14 + 1)) := by decide

theorem evalWord4Aux_kappaTwo_mod5 :
    evalWord4Aux 9 kappaTwoWord (sparseMat3One : SparseMat3 (ZMod 5)) =
      sparseAntiDiag3 (4 * (2 * 16 + 1)) := by
  let s1 : SparseMat3 (ZMod 5) :=
    { m00 := [(12, 3), (16, 1), (18, 2), (26, 4)],
      m01 := [(15, 3), (17, 3), (19, 3), (23, 1)],
      m02 := [(12, 2), (14, 2), (16, 4), (18, 2), (20, 1), (22, 3), (24, 1), (26, 4)],
      m10 := [(11, 2), (13, 4), (15, 2), (17, 1), (19, 1), (21, 1)],
      m11 := [(12, 2), (14, 1), (16, 4), (18, 4)],
      m12 := [(11, 3), (13, 3), (15, 2), (17, 2), (21, 1)],
      m20 := [(12, 3), (14, 1), (16, 3), (18, 1), (20, 1), (22, 2), (24, 4), (26, 4)],
      m21 := [(13, 1), (15, 1), (19, 1), (21, 1), (23, 1)],
      m22 := [(12, 2), (14, 3), (16, 2), (20, 3), (22, 1), (26, 4)] }
  let s2 : SparseMat3 (ZMod 5) :=
    { m00 := [(22, 2), (24, 3), (28, 2), (30, 4), (34, 1), (36, 1), (42, 2), (44, 4)],
      m01 := [(21, 2), (23, 2), (25, 4), (27, 1), (29, 3), (31, 1), (33, 4), (35, 4), (37, 4),
        (39, 4), (41, 4), (43, 1)],
      m02 := [(20, 1), (22, 3), (24, 1), (28, 3), (30, 1), (32, 3), (36, 4), (38, 1), (40, 3)],
      m10 := [(27, 1), (29, 4), (31, 2), (35, 2), (39, 1)],
      m11 := [(26, 1), (28, 1), (30, 4), (32, 1), (38, 4)],
      m12 := [(25, 3), (27, 4), (29, 4), (31, 1), (33, 2), (35, 1)],
      m20 := [(22, 3), (24, 4), (26, 2), (30, 1), (32, 1), (36, 3), (38, 2), (40, 4), (42, 1),
        (44, 4)],
      m21 := [(21, 3), (25, 2), (27, 3), (29, 1), (31, 2), (35, 2), (37, 4), (39, 1), (43, 1)],
      m22 := [(20, 4), (22, 3), (24, 4), (30, 2), (32, 1), (34, 4), (36, 4), (38, 4), (40, 3)] }
  let s3 : SparseMat3 (ZMod 5) :=
    { m00 := [(40, 3), (42, 1), (44, 3), (48, 4), (50, 3), (52, 4), (58, 3), (60, 2), (64, 2)],
      m01 := [(41, 4), (43, 1), (47, 3), (49, 3), (51, 2), (55, 4), (57, 4), (61, 2), (63, 2)],
      m02 := [(40, 3), (42, 2), (46, 1), (48, 4), (50, 2), (56, 4), (60, 3), (62, 2), (64, 3)],
      m10 := [(45, 4), (47, 3), (49, 3), (51, 4), (53, 3), (55, 3), (57, 1)],
      m11 := [(46, 1), (48, 4), (50, 1), (54, 4), (56, 1)],
      m12 := [(45, 4), (49, 3), (51, 2), (55, 3), (57, 4)],
      m20 := [(40, 2), (42, 2), (44, 4), (46, 4), (48, 1), (50, 3), (56, 3), (58, 3), (60, 3),
        (62, 2), (64, 2)],
      m21 := [(41, 1), (43, 3), (45, 4), (47, 3), (49, 1), (51, 3), (53, 3), (57, 3), (59, 3),
        (61, 4), (63, 2)],
      m22 := [(40, 2), (42, 1), (44, 3), (46, 2), (48, 1), (50, 3), (52, 1), (54, 2), (56, 2),
        (58, 1), (60, 4), (64, 3)] }
  let s4 : SparseMat3 (ZMod 5) :=
    { m00 := [(54, 1), (56, 4), (60, 2), (64, 4), (68, 1), (70, 2), (72, 4), (74, 2), (76, 2),
        (78, 2)],
      m01 := [(55, 3), (57, 2), (59, 1), (61, 1), (63, 3), (65, 1), (67, 2), (69, 1), (71, 2),
        (73, 1), (75, 2), (77, 1), (79, 4)],
      m02 := [(56, 3), (58, 4), (60, 3), (62, 2), (64, 2), (68, 3), (70, 4), (72, 2), (74, 1),
        (76, 4), (78, 2)],
      m10 := [(59, 2), (61, 2), (63, 2), (65, 2), (67, 4), (71, 3)],
      m11 := [(60, 1), (62, 1), (64, 3), (68, 2), (70, 3), (72, 1)],
      m12 := [(61, 1), (67, 3), (69, 3), (71, 3)],
      m20 := [(54, 4), (56, 2), (58, 1), (60, 1), (62, 3), (64, 3), (66, 4), (68, 2), (70, 4),
        (76, 4), (78, 2)],
      m21 := [(55, 2), (57, 1), (59, 2), (61, 4), (63, 3), (65, 3), (67, 1), (69, 1), (71, 1),
        (73, 2), (79, 4)],
      m22 := [(56, 2), (58, 4), (60, 2), (62, 4), (64, 4), (66, 2), (70, 4), (72, 3), (74, 1),
        (76, 1), (78, 2)] }
  let s5 : SparseMat3 (ZMod 5) :=
    { m00 := [(70, 1), (72, 3), (74, 4), (76, 4), (78, 3), (80, 3), (82, 1), (84, 2), (88, 4),
        (90, 3), (94, 2)],
      m01 := [(71, 4), (75, 4), (77, 4), (79, 3), (83, 3), (87, 1), (89, 1), (91, 3), (93, 3)],
      m02 := [(70, 4), (72, 1), (74, 2), (78, 2), (80, 1), (82, 3), (84, 2), (88, 3), (90, 2),
        (92, 4), (94, 2)],
      m10 := [(75, 4), (77, 1), (79, 3), (81, 4), (85, 4), (87, 3)],
      m11 := [(76, 1), (78, 1), (80, 1), (84, 2), (86, 4)],
      m12 := [(75, 1), (79, 2), (81, 1), (83, 4), (85, 3), (87, 3)],
      m20 := [(70, 4), (72, 3), (74, 1), (76, 2), (78, 4), (80, 2), (82, 4), (84, 1), (86, 2),
        (90, 4), (92, 2), (94, 2)],
      m21 := [(71, 1), (73, 4), (75, 4), (77, 4), (79, 2), (81, 1), (83, 3), (85, 2), (87, 3),
        (89, 3), (91, 1), (93, 3)],
      m22 := [(70, 1), (72, 3), (74, 2), (76, 3), (78, 1), (80, 1), (82, 3), (84, 2), (86, 4),
        (90, 2), (92, 1), (94, 2)] }
  let s6 : SparseMat3 (ZMod 5) :=
    { m00 := [(92, 3), (94, 1), (96, 2), (100, 3), (102, 4), (106, 3), (108, 1), (110, 3),
        (112, 1), (114, 3)],
      m01 := [(91, 3), (93, 4), (97, 2), (99, 2), (101, 4), (103, 2), (105, 2), (107, 3),
        (109, 4), (111, 3)],
      m02 := [(92, 3), (94, 4), (96, 2), (98, 2), (100, 4), (102, 1), (104, 3), (106, 2),
        (108, 1), (110, 4), (112, 2), (114, 2)],
      m10 := [(95, 1), (97, 2), (99, 4), (101, 4), (103, 2), (105, 4), (107, 3)],
      m11 := [(96, 3), (98, 3), (102, 2), (104, 3)],
      m12 := [(95, 1), (97, 3), (99, 4), (101, 3), (103, 3), (105, 4), (107, 2)],
      m20 := [(92, 2), (94, 2), (96, 3), (100, 1), (102, 4), (104, 1), (106, 3), (108, 4),
        (110, 3), (112, 4), (114, 3)],
      m21 := [(91, 2), (93, 4), (97, 2), (99, 3), (101, 3), (105, 4), (107, 1), (109, 2),
        (111, 3)],
      m22 := [(92, 2), (94, 4), (96, 1), (98, 2), (100, 2), (102, 2), (104, 2), (106, 2),
        (108, 4), (110, 2), (112, 4), (114, 2)] }
  let s7 : SparseMat3 (ZMod 5) :=
    { m00 := [(112, 3), (114, 3), (116, 2), (118, 2), (120, 4)],
      m01 := [(111, 1), (113, 1), (115, 2), (117, 2), (119, 1), (121, 1), (123, 1)],
      m02 := [(110, 1), (112, 3), (114, 3), (116, 2), (118, 2), (120, 4)],
      m10 := [(111, 2), (113, 4)],
      m11 := [(110, 4), (112, 3), (114, 2), (116, 1)],
      m12 := [(109, 4), (111, 1), (113, 4)],
      m20 := [(112, 3), (114, 3), (116, 2), (118, 2), (120, 4)],
      m21 := [(111, 1), (113, 1), (115, 2), (117, 3), (121, 2), (123, 1)],
      m22 := [(110, 1), (112, 3), (114, 3), (116, 3), (118, 1), (120, 4)] }
  let s8 : SparseMat3 (ZMod 5) :=
    { m00 := [],
      m01 := [],
      m02 := [(132, 4)],
      m10 := [],
      m11 := [(132, 4)],
      m12 := [],
      m20 := [(132, 4)],
      m21 := [],
      m22 := [] }
  calc evalWord4Aux 9 (drop25Iter 0 kappaTwoWord) (sparseMat3One : SparseMat3 (ZMod 5))
      = evalWord4Aux 8 (drop25Iter 1 kappaTwoWord) s1 :=
        evalWord4Aux_step_iter 8 0 kappaTwoWord _ _ (by decide)
    _ = evalWord4Aux 7 (drop25Iter 2 kappaTwoWord) s2 :=
        evalWord4Aux_step_iter 7 1 kappaTwoWord _ _ (by decide)
    _ = evalWord4Aux 6 (drop25Iter 3 kappaTwoWord) s3 :=
        evalWord4Aux_step_iter 6 2 kappaTwoWord _ _ (by decide)
    _ = evalWord4Aux 5 (drop25Iter 4 kappaTwoWord) s4 :=
        evalWord4Aux_step_iter 5 3 kappaTwoWord _ _ (by decide)
    _ = evalWord4Aux 4 (drop25Iter 5 kappaTwoWord) s5 :=
        evalWord4Aux_step_iter 4 4 kappaTwoWord _ _ (by decide)
    _ = evalWord4Aux 3 (drop25Iter 6 kappaTwoWord) s6 :=
        evalWord4Aux_step_iter 3 5 kappaTwoWord _ _ (by decide)
    _ = evalWord4Aux 2 (drop25Iter 7 kappaTwoWord) s7 :=
        evalWord4Aux_step_iter 2 6 kappaTwoWord _ _ (by decide)
    _ = evalWord4Aux 1 (drop25Iter 8 kappaTwoWord) s8 :=
        evalWord4Aux_step_iter 1 7 kappaTwoWord _ _ (by decide)
    _ = sparseAntiDiag3 (4 * (2 * 16 + 1)) := by decide

end Papers.arxiv_2310_02403

end
