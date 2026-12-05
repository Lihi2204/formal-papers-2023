module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Kolesnikov, Anna I. Polovinkina,
   "The Table of the Structure Constants for the Complex Simple Lie Algebra of Type F_4 and its
   Application to the Calculation of Commutators in the Chevalley Group of Type F_4 over Fields
   and Rings", arXiv:2312.03439 (v1), https://arxiv.org/abs/2312.03439. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03439.GraphTables

/-!
# Matrix and Tables 7–12 Verification for Type $F_4$

This module formalizes the $24 \times 24$ adjacency matrices $T_-(\Delta)$, weight matrices
$N_-(\Delta)$, and Tables 7–12 of §3.2 of Kolesnikov–Polovinkina for the root system of type
$F_4$ under `f4GraphAllPosSignChoice`, proving twelfth-power nilpotency, verifying every entry of
Tables 7–12 against `properRootDecompositions`, `numberK`, and matrix-power sums (Theorems 3 and
4), and proving the root-length duality identities relating Tables 9 and 12 to Tables 8 and 11
(Theorem 5) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2312.03439».f4NegAdjMatrixAll`, `f4NegWeightMatrixAll`, `f4NegAdjMatrixBCD`, and
  `f4NegWeightMatrixBCD`: the $24 \times 24$ adjacency and weight matrices on negative roots
  for $\Delta = \{a, b, c, d\}$ and $\Delta = \{b, c, d\}$, matched via `Matrix.reindex` to
  `negAdjMatrix` and `negWeightMatrix` and shown to satisfy $M^{12} = 0$.
* `Papers.«arxiv-2312.03439».f4Table7` and `f4Table10`: path-count matrices verified against
  $\sum_{k=1}^{11} (T_-(\Delta))^k$ and `properRootDecompositions`.
* `Papers.«arxiv-2312.03439».f4Table8` and `f4Table11`: negative-root $K_{r,s}^\Delta$ tables
  verified against $(\sum_{k=0}^{11} (N_-(\Delta))^k)^T$ and `numberK`.
* `Papers.«arxiv-2312.03439».f4Table9` and `f4Table12`: positive-root $K_{r,s}^\Delta$ tables
  verified against `numberK` and root-length duality over $\mathbb{Z}$ and $\mathbb{Q}$.

## Source correspondence

* §3.2, Matrices and Tables 7–9 for $\{a, b, c, d\}$ (lines 5740–5921 of `arXiv:2312.03439v1`).
* §3.2, Matrices and Tables 10–12 for $\{b, c, d\}$ (lines 5925–6097 of `arXiv:2312.03439v1`).
-/

public section

namespace Papers.arxiv_2312_03439

open TauCeti TauCeti.DynkinType
open scoped Papers.arxiv_2312_03439

local notation "scDatum" => DynkinType.simplyConnectedRootDatum
local notation "scBase" => DynkinType.simplyConnectedBase

/-! ### 4. Printed $24 \times 24$ Adjacency Matrices, Weight Matrices, and Tables 7–12 -/

/-- Adjacency matrix $T_-(\Delta)$ of $G(F_4^-, \{a, b, c, d\})$ on negative roots `-1 .. -24`
(`main.tex` lines 5743–5770). -/
@[expose] def f4NegAdjMatrixAll : Matrix (Fin 24) (Fin 24) ℤ :=
  Matrix.of ![
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]]


/-- Table 7 of Kolesnikov–Polovinkina (`main.tex` lines 5773–5805): number of paths $P_{s,r}$
from negative root `-(s + 1)` (row `s`) to negative root `-(r + 1)` (column `r`) in
$G(F_4^-, \{a, b, c, d\})$. -/
@[expose] def f4Table7 : Matrix (Fin 24) (Fin 24) ℤ :=
  Matrix.of ![
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 2, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 3, 1, 2, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 3, 1, 2, 2, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 2, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 3, 1, 3, 2, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 2, 0, 3, 2, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![2, 8, 2, 8, 6, 2, 2, 1, 0, 2, 2, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![3, 11, 3, 10, 8, 3, 3, 2, 1, 2, 2, 2, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 2, 0, 3, 2, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![2, 10, 2, 11, 8, 2, 3, 1, 0, 3, 3, 3, 1, 2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![5, 21, 5, 21, 16, 5, 6, 3, 1, 5, 5, 5, 2, 3, 2, 1, 1, 1, 0, 0, 0, 0, 0, 0],
    ![2, 10, 2, 11, 8, 2, 3, 1, 0, 3, 3, 3, 1, 2, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0],
    ![7, 31, 7, 32, 24, 7, 9, 4, 1, 8, 8, 8, 3, 5, 3, 1, 2, 2, 1, 1, 0, 0, 0, 0],
    ![7, 31, 7, 32, 24, 7, 9, 4, 1, 8, 8, 8, 3, 5, 3, 1, 2, 2, 1, 1, 1, 0, 0, 0],
    ![7, 31, 7, 32, 24, 7, 9, 4, 1, 8, 8, 8, 3, 5, 3, 1, 2, 2, 1, 1, 1, 1, 0, 0],
    ![7, 31, 7, 32, 24, 7, 9, 4, 1, 8, 8, 8, 3, 5, 3, 1, 2, 2, 1, 1, 1, 1, 1, 0]]


/-- Weighted adjacency matrix $N_-(\Delta)$ of $G(F_4^-, \{a, b, c, d\})$ on negative roots
`-1 .. -24` under the all-positive extraspecial sign choice (`main.tex` lines 5811–5838). -/
@[expose] def f4NegWeightMatrixAll : Matrix (Fin 24) (Fin 24) ℤ :=
  Matrix.of ![
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]]


/-- Table 8 of Kolesnikov–Polovinkina (`main.tex` lines 5853–5886): numbers $K_{r,s}^\Delta$ for
negative roots $r = -(i + 1)$ (row `i`) and $s = -(j + 1)$ (column `j`) with
$\Delta = \{a, b, c, d\}$ under the all-positive extraspecial sign choice. -/
@[expose] def f4Table8 : Matrix (Fin 24) (Fin 24) ℤ :=
  Matrix.of ![
    ![1, 0, -1, 0, 0, 1, 0, 1, 1, 0, 0, 0, -1, 0, -2, -3, 0, -2, -5, -2, -12, -12, -12, -12],
    ![0, 1, 1, 0, -1, -2, -1, -4, -4, 0, 0, 1, 3, 2, 11, 15, 2, 15, 30, 15, 75, 75, 75, 75],
    ![0, 0, 1, 0, 0, -1, 0, -1, -1, 0, 0, 0, 1, 0, 2, 3, 0, 2, 5, 2, 12, 12, 12, 12],
    ![0, 0, 0, 1, 2, 2, 2, 6, 6, 0, -1, -4, -6, -6, -24, -30,
      -6, -36, -66, -36, -168, -168, -168, -168],
    ![0, 0, 0, 0, 1, 1, 1, 3, 3, 0, 0, -1, -2, -2, -9, -12,
      -2, -13, -25, -13, -63, -63, -63, -63],
    ![0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, -1, 0, -2, -3, 0, -2, -5, -2, -12, -12, -12, -12],
    ![0, 0, 0, 0, 0, 0, 1, 2, 2, 0, 0, 0, 0, -1, -4, -6, -1, -6, -12, -6, -30, -30, -30, -30],
    ![0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, -1, -2, 0, -1, -3, -1, -7, -7, -7, -7],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0, -2, -2, -2, -2],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 2, 6, 6, 2, 10, 16, 10, 42, 42, 42, 42],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 6, 6, 2, 10, 16, 10, 42, 42, 42, 42],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 3, 3, 1, 5, 8, 5, 21, 21, 21, 21],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 2, 1, 5, 5, 5, 5],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 1, 4, 6, 4, 16, 16, 16, 16],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 2, 1, 5, 5, 5, 5],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 2, 2, 2, 2],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 6, 6, 6, 6],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 3, 3, 3, 3],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 2, 2, 2],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]


/-- Table 9 of Kolesnikov–Polovinkina (`main.tex` lines 5888–5921): numbers $K_{r,s}^\Delta$ for
positive roots $r = i + 1$ (row `i`) and $s = j + 1$ (column `j`) with
$\Delta = \{a, b, c, d\}$ under the all-positive extraspecial sign choice. -/
@[expose] def f4Table9 : Matrix (Fin 24) (Fin 24) ℤ :=
  Matrix.of ![
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, -2, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -2, 0, 2, -2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-1, 4, -1, -3, 3, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![2, -8, 2, 6, -6, 2, 2, -2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, -2, 1, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, -3, 1, 3, -2, 1, 0, 0, 0, -1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -4, 0, 6, -4, 0, 1, 0, 0, -2, 2, -2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-2, 11, -2, -12, 9, -2, -2, 1, 0, 3, -3, 3, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![6, -30, 6, 30, -24, 6, 6, -4, 1, -6, 6, -6, 2, 2, -2, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 4, 0, -6, 4, 0, -1, 0, 0, 2, -2, 2, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![2, -15, 2, 18, -13, 2, 3, -1, 0, -5, 5, -5, 1, 2, -1, 0, -1, 1, 0, 0, 0, 0, 0, 0],
    ![-10, 60, -10, -66, 50, -10, -12, 6, -1, 16, -16, 16, -4, -6, 4, -1,
      2, -2, 1, 0, 0, 0, 0, 0],
    ![-2, 15, -2, -18, 13, -2, -3, 1, 0, 5, -5, 5, -1, -2, 1, 0, 1, -1, 0, 1, 0, 0, 0, 0],
    ![12, -75, 12, 84, -63, 12, 15, -7, 1, -21, 21, -21, 5, 8, -5, 1,
      -3, 3, -1, -1, 1, 0, 0, 0],
    ![-24, 150, -24, -168, 126, -24, -30, 14, -2, 42, -42, 42, -10, -16, 10, -2,
      6, -6, 2, 2, -2, 1, 0, 0],
    ![24, -150, 24, 168, -126, 24, 30, -14, 2, -42, 42, -42, 10, 16, -10, 2,
      -6, 6, -2, -2, 2, -1, 1, 0],
    ![-24, 150, -24, -168, 126, -24, -30, 14, -2, 42, -42, 42, -10, -16, 10, -2,
      6, -6, 2, 2, -2, 1, -1, 1]]


/-- Adjacency matrix $T_-(\Delta)$ of $G(F_4^-, \{b, c, d\})$ on negative roots `-1 .. -24`
(`main.tex` lines 5931–5958). -/
@[expose] def f4NegAdjMatrixBCD : Matrix (Fin 24) (Fin 24) ℤ :=
  Matrix.of ![
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]


/-- Table 10 of Kolesnikov–Polovinkina (`main.tex` lines 5960–5993): number of paths $P_{s,r}$
from negative root `-(s + 1)` (row `s`) to negative root `-(r + 1)` (column `r`) in
$G(F_4^-, \{b, c, d\})$. -/
@[expose] def f4Table10 : Matrix (Fin 24) (Fin 24) ℤ :=
  Matrix.of ![
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 2, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 3, 1, 2, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 3, 1, 2, 2, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 1, 2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 5, 5, 2, 3, 2, 1, 1, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 1, 2, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 3, 5, 3, 1, 2, 2, 1, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 3, 5, 3, 1, 2, 2, 1, 1, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 3, 5, 3, 1, 2, 2, 1, 1, 1, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]


/-- Weighted adjacency matrix $N_-(\Delta)$ of $G(F_4^-, \{b, c, d\})$ on negative roots
`-1 .. -24` under the all-positive extraspecial sign choice (`main.tex` lines 5999–6026). -/
@[expose] def f4NegWeightMatrixBCD : Matrix (Fin 24) (Fin 24) ℤ :=
  Matrix.of ![
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]


/-- Table 11 of Kolesnikov–Polovinkina (`main.tex` lines 6028–6061): numbers $K_{r,s}^\Delta$ for
negative roots $r = -(i + 1)$ (row `i`) and $s = -(j + 1)$ (column `j`) with
$\Delta = \{b, c, d\}$ under the all-positive extraspecial sign choice. -/
@[expose] def f4Table11 : Matrix (Fin 24) (Fin 24) ℤ :=
  Matrix.of ![
    ![1, 0, -1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 1, 0, -1, -2, -1, -4, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, -1, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 2, 2, 2, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 1, 1, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 2, 6, 6, 2, 10, 16, 10, 42, 42, 42, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 6, 6, 2, 10, 16, 10, 42, 42, 42, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 3, 3, 1, 5, 8, 5, 21, 21, 21, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 2, 1, 5, 5, 5, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 1, 4, 6, 4, 16, 16, 16, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 2, 1, 5, 5, 5, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 2, 2, 2, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 6, 6, 6, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 3, 3, 3, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 2, 2, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]


/-- Table 12 of Kolesnikov–Polovinkina (`main.tex` lines 6063–6097): numbers $K_{r,s}^\Delta$ for
positive roots $r = i + 1$ (row `i`) and $s = j + 1$ (column `j`) with $\Delta = \{b, c, d\}$
under the all-positive extraspecial sign choice. -/
@[expose] def f4Table12 : Matrix (Fin 24) (Fin 24) ℤ :=
  Matrix.of ![
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, -2, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -2, 0, 2, -2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-1, 4, -1, -3, 3, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![2, -8, 2, 6, -6, 2, 2, -2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, -2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 3, -3, 3, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -6, 6, -6, 2, 2, -2, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 2, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -5, 5, -5, 1, 2, -1, 0, -1, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 16, -16, 16, -4, -6, 4, -1, 2, -2, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 5, -5, 5, -1, -2, 1, 0, 1, -1, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -21, 21, -21, 5, 8, -5, 1, -3, 3, -1, -1, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 42, -42, 42, -10, -16, 10, -2, 6, -6, 2, 2, -2, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -42, 42, -42, 10, 16, -10, 2, -6, 6, -2, -2, 2, -1, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]


/-! ### 5. Verification of the Four Adjacency/Weight Matrices and Tables 7–12 -/

private theorem cast_symm_cast (α : Fin F4.numRoots) :
    Fin.cast numRoots_F4.symm (Fin.cast numRoots_F4 α) = α :=
  Fin.ext rfl

private theorem cast_cast_symm (α : Fin 48) :
    Fin.cast numRoots_F4 (Fin.cast numRoots_F4.symm α) = α :=
  Fin.ext rfl

private def f4PosSCFast (α β : Fin 48) : ℤ :=
  let i := f4PosToLex ⟨α.1 % 24, Nat.mod_lt _ (by decide)⟩
  let j := f4PosToLex ⟨β.1 % 24, Nat.mod_lt _ (by decide)⟩
  if α.1 < 24 then
    if β.1 < 24 then f4Table5 i j
    else if i ≤ j then f4Table6 i j else f4Table6 j i
  else if β.1 < 24 then
    if j ≤ i then -f4Table6 j i else -f4Table6 i j
  else -f4Table5 i j

private theorem f4PosSCFast_eq_on_neg_simple (i : Fin 24) (q : Fin 4) :
    f4PosSCFast (f4LexEquiv (Fin.addNat i 24)) (Fin.castAdd 44 q) =
      f4PosStructureConstant (f4LexEquiv (Fin.addNat i 24)) (Fin.castAdd 44 q) := by
  fin_cases i <;> (revert q; decide)

private def compNegStep (p : Fin 48 → Bool) (w : Fin 48 → Fin 48 → ℤ) (i j : Fin 24) : ℤ :=
  let s := f4LexEquiv (Fin.addNat i 24)
  let r := f4LexEquiv (Fin.addNat j 24)
  match f4AddRoot r (s + 24) with
  | some q => if p q then w s q else 0
  | none => 0

private def isDeltaAll (q : Fin 48) : Bool := decide (q.1 < 4)

private def isDeltaBCD (q : Fin 48) : Bool := decide (q.1 = 1 ∨ q.1 = 2 ∨ q.1 = 3)

private theorem f4AddRoot_sub_iff_root_eq_add {s r q : Fin 48} :
    f4AddRoot r (s + 24) = some q ↔
      (scDatum F4 valid_F4).root (Fin.cast numRoots_F4.symm r) =
        (scDatum F4 valid_F4).root (Fin.cast numRoots_F4.symm s) +
          (scDatum F4 valid_F4).root (Fin.cast numRoots_F4.symm q) := by
  rw [← f4OppositeRootIndex_eq_add_twentyFour, f4AddRoot_eq_some_iff, f4Root_opposite,
    f4_root_eq_add_iff, cast_cast_symm, cast_cast_symm, cast_cast_symm]
  exact ⟨fun h ↦ by rw [h]; abel, fun h ↦ by rw [h]; abel⟩

private theorem mem_f4DeltaAll_iff_isDeltaAll (q : Fin F4.numRoots) :
    q ∈ f4DeltaAll ↔ isDeltaAll (Fin.cast numRoots_F4 q) = true := by
  have h1 : ∀ y : Fin 48, y ∈ ({0, 1, 2, 3} : Finset (Fin 48)) ↔ isDeltaAll y = true := by
    decide
  have hq : q ∈ f4DeltaAll ↔ Fin.cast numRoots_F4 q ∈ ({0, 1, 2, 3} : Finset (Fin 48)) := by
    rw [f4DeltaAll_def]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_cast]
    rfl
  exact hq.trans (h1 (Fin.cast numRoots_F4 q))

private theorem mem_f4DeltaBCD_iff_isDeltaBCD (q : Fin F4.numRoots) :
    q ∈ f4DeltaBCD ↔ isDeltaBCD (Fin.cast numRoots_F4 q) = true := by
  have h1 : ∀ y : Fin 48, y ∈ ({1, 2, 3} : Finset (Fin 48)) ↔ isDeltaBCD y = true := by
    decide
  have hq : q ∈ f4DeltaBCD ↔ Fin.cast numRoots_F4 q ∈ ({1, 2, 3} : Finset (Fin 48)) := by
    rw [f4DeltaBCD_def]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_cast]
    rfl
  exact hq.trans (h1 (Fin.cast numRoots_F4 q))

private theorem negAdjMatrix_f4_eq_compNegStep {Δ : Finset (Fin F4.numRoots)}
    (hΔ : Δ ⊆ (scBase F4 valid_F4).support) {p : Fin 48 → Bool}
    (hmem : ∀ q : Fin F4.numRoots, q ∈ Δ ↔ p (Fin.cast numRoots_F4 q) = true)
    (i j : Fin 24) :
    negAdjMatrix F4 valid_F4 Δ (f4Table1NegSubtypeEquiv i) (f4Table1NegSubtypeEquiv j) =
      compNegStep p (fun _ _ ↦ 1) i j := by
  classical
  rw [negAdjMatrix_apply]; dsimp only [compNegStep]
  cases hsub : f4AddRoot (f4LexEquiv (Fin.addNat j 24))
      (f4LexEquiv (Fin.addNat i 24) + 24) with
  | none =>
    simp only [ite_eq_right_iff, negRootEdge_f4_iff hΔ]
    rintro ⟨q, _, hq⟩
    rw [f4Table1NegSubtypeEquiv_coe, f4Table1NegSubtypeEquiv_coe, ← cast_symm_cast q] at hq
    have hs := f4AddRoot_sub_iff_root_eq_add.mpr hq
    rw [hsub] at hs; cases hs
  | some q₀ =>
    dsimp only
    let q₀' := Fin.cast numRoots_F4.symm q₀
    have hr₀ : (scDatum F4 valid_F4).root (f4Table1NegSubtypeEquiv j).1 =
        (scDatum F4 valid_F4).root (f4Table1NegSubtypeEquiv i).1 +
          (scDatum F4 valid_F4).root q₀' := by
      rw [f4Table1NegSubtypeEquiv_coe, f4Table1NegSubtypeEquiv_coe]
      exact f4AddRoot_sub_iff_root_eq_add.mp hsub
    have hq₀_mem : q₀' ∈ Δ ↔ p q₀ = true := by
      simpa only [q₀', cast_cast_symm] using hmem q₀'
    split_ifs with h1 h2 h3
    · rfl
    · obtain ⟨q, hq, hr⟩ := (negRootEdge_f4_iff hΔ _ _).mp h1
      have hqq : q = q₀' :=
        (scDatum F4 valid_F4).root.injective (add_left_cancel (hr.symm.trans hr₀))
      exact absurd (hq₀_mem.mp (hqq ▸ hq)) h2
    · exact absurd ((negRootEdge_f4_iff hΔ _ _).mpr ⟨q₀', hq₀_mem.mpr h3, hr₀⟩) h1
    · rfl

private theorem negWeightMatrix_f4_eq_compNegStep {Δ : Finset (Fin F4.numRoots)}
    (hΔ : Δ ⊆ (scBase F4 valid_F4).support) {p : Fin 48 → Bool}
    (hp4 : ∀ q : Fin 48, p q = true → q.1 < 4)
    (hmem : ∀ q : Fin F4.numRoots, q ∈ Δ ↔ p (Fin.cast numRoots_F4 q) = true)
    (i j : Fin 24) :
    negWeightMatrix F4 valid_F4 f4GraphAllPosSignChoice Δ
        (f4Table1NegSubtypeEquiv i) (f4Table1NegSubtypeEquiv j) =
      compNegStep p f4PosSCFast i j := by
  dsimp only [compNegStep]
  cases hsub : f4AddRoot (f4LexEquiv (Fin.addNat j 24))
      (f4LexEquiv (Fin.addNat i 24) + 24) with
  | none =>
    refine negWeightMatrix_apply_eq_zero f4GraphAllPosSignChoice fun h ↦ ?_
    obtain ⟨q, _, hq⟩ := (negRootEdge_f4_iff hΔ _ _).mp h
    rw [f4Table1NegSubtypeEquiv_coe, f4Table1NegSubtypeEquiv_coe, ← cast_symm_cast q] at hq
    have hs := f4AddRoot_sub_iff_root_eq_add.mpr hq
    rw [hsub] at hs; cases hs
  | some q₀ =>
    dsimp only
    let q₀' := Fin.cast numRoots_F4.symm q₀
    have hr₀ : (scDatum F4 valid_F4).root (f4Table1NegSubtypeEquiv j).1 =
        (scDatum F4 valid_F4).root (f4Table1NegSubtypeEquiv i).1 +
          (scDatum F4 valid_F4).root q₀' := by
      rw [f4Table1NegSubtypeEquiv_coe, f4Table1NegSubtypeEquiv_coe]
      exact f4AddRoot_sub_iff_root_eq_add.mp hsub
    have hq₀_mem : q₀' ∈ Δ ↔ p q₀ = true := by
      simpa only [q₀', cast_cast_symm] using hmem q₀'
    split_ifs with hp
    · have hq₀_eq : q₀ = Fin.castAdd 44 ⟨q₀.1, hp4 q₀ hp⟩ := Fin.ext rfl
      rw [negWeightMatrix_apply_of_root_eq_add f4GraphAllPosSignChoice (hq₀_mem.mpr hp) hr₀,
        signedStructureConstant_f4GraphAllPosSignChoice, f4Table1NegSubtypeEquiv_coe,
        cast_cast_symm, show Fin.cast numRoots_F4 q₀' = q₀ from cast_cast_symm q₀,
        hq₀_eq, f4PosSCFast_eq_on_neg_simple]
    · refine negWeightMatrix_apply_eq_zero f4GraphAllPosSignChoice fun h ↦ hp ?_
      obtain ⟨q, hq, hr⟩ := (negRootEdge_f4_iff hΔ _ _).mp h
      exact hq₀_mem.mp
        ((scDatum F4 valid_F4).root.injective (add_left_cancel (hr₀.symm.trans hr)) ▸ hq)

private theorem negAdjMatrix_f4DeltaAll_eq (i j : Fin 24) :
    negAdjMatrix F4 valid_F4 f4DeltaAll (f4Table1NegSubtypeEquiv i)
        (f4Table1NegSubtypeEquiv j) =
      compNegStep isDeltaAll (fun _ _ ↦ 1) i j :=
  negAdjMatrix_f4_eq_compNegStep f4DeltaAll_subset_support mem_f4DeltaAll_iff_isDeltaAll i j

private theorem negAdjMatrix_f4DeltaBCD_eq (i j : Fin 24) :
    negAdjMatrix F4 valid_F4 f4DeltaBCD (f4Table1NegSubtypeEquiv i)
        (f4Table1NegSubtypeEquiv j) =
      compNegStep isDeltaBCD (fun _ _ ↦ 1) i j :=
  negAdjMatrix_f4_eq_compNegStep f4DeltaBCD_subset_support mem_f4DeltaBCD_iff_isDeltaBCD i j

private theorem negWeightMatrix_f4DeltaAll_eq (i j : Fin 24) :
    negWeightMatrix F4 valid_F4 f4GraphAllPosSignChoice f4DeltaAll
        (f4Table1NegSubtypeEquiv i) (f4Table1NegSubtypeEquiv j) =
      compNegStep isDeltaAll f4PosSCFast i j :=
  negWeightMatrix_f4_eq_compNegStep f4DeltaAll_subset_support
    (fun _ h ↦ of_decide_eq_true h) mem_f4DeltaAll_iff_isDeltaAll i j

private theorem negWeightMatrix_f4DeltaBCD_eq (i j : Fin 24) :
    negWeightMatrix F4 valid_F4 f4GraphAllPosSignChoice f4DeltaBCD
        (f4Table1NegSubtypeEquiv i) (f4Table1NegSubtypeEquiv j) =
      compNegStep isDeltaBCD f4PosSCFast i j :=
  negWeightMatrix_f4_eq_compNegStep f4DeltaBCD_subset_support
    (fun _ h ↦ by
      have h' := of_decide_eq_true h
      omega)
    mem_f4DeltaBCD_iff_isDeltaBCD i j

/-- Reindexing `negAdjMatrix F4 valid_F4 f4DeltaAll` along `f4Table1NegSubtypeEquiv` yields
`f4NegAdjMatrixAll`. -/
theorem reindex_negAdjMatrix_f4DeltaAll :
    Matrix.reindex f4Table1NegSubtypeEquiv.symm f4Table1NegSubtypeEquiv.symm
        (negAdjMatrix F4 valid_F4 f4DeltaAll) = f4NegAdjMatrixAll := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    negAdjMatrix_f4DeltaAll_eq]
  fin_cases i <;> (revert j; decide)

/-- Reindexing `negAdjMatrix F4 valid_F4 f4DeltaBCD` along `f4Table1NegSubtypeEquiv` yields
`f4NegAdjMatrixBCD`. -/
theorem reindex_negAdjMatrix_f4DeltaBCD :
    Matrix.reindex f4Table1NegSubtypeEquiv.symm f4Table1NegSubtypeEquiv.symm
        (negAdjMatrix F4 valid_F4 f4DeltaBCD) = f4NegAdjMatrixBCD := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    negAdjMatrix_f4DeltaBCD_eq]
  fin_cases i <;> (revert j; decide)

/-- Reindexing `negWeightMatrix F4 valid_F4 f4GraphAllPosSignChoice f4DeltaAll` along
`f4Table1NegSubtypeEquiv` yields `f4NegWeightMatrixAll`. -/
theorem reindex_negWeightMatrix_f4DeltaAll :
    Matrix.reindex f4Table1NegSubtypeEquiv.symm f4Table1NegSubtypeEquiv.symm
        (negWeightMatrix F4 valid_F4 f4GraphAllPosSignChoice f4DeltaAll) =
      f4NegWeightMatrixAll := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    negWeightMatrix_f4DeltaAll_eq]
  fin_cases i <;> (revert j; decide)

/-- Reindexing `negWeightMatrix F4 valid_F4 f4GraphAllPosSignChoice f4DeltaBCD` along
`f4Table1NegSubtypeEquiv` yields `f4NegWeightMatrixBCD`. -/
theorem reindex_negWeightMatrix_f4DeltaBCD :
    Matrix.reindex f4Table1NegSubtypeEquiv.symm f4Table1NegSubtypeEquiv.symm
        (negWeightMatrix F4 valid_F4 f4GraphAllPosSignChoice f4DeltaBCD) =
      f4NegWeightMatrixBCD := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    negWeightMatrix_f4DeltaBCD_eq]
  fin_cases i <;> (revert j; decide)

private theorem negAdjMatrix_pow_twelve_eq_zero {Δ : Finset (Fin F4.numRoots)}
    (hΔ : Δ ⊆ (scBase F4 valid_F4).support) : negAdjMatrix F4 valid_F4 Δ ^ 12 = 0 := by
  ext s r
  have hht := f4_height_diff_neg_le_ten s r
  have h11 := card_properRootDecompositions_neg_eq_sum_pow hΔ 11 s r (by omega)
  have h12 := card_properRootDecompositions_neg_eq_sum_pow hΔ 12 s r (by omega)
  have split12 : Finset.Icc 1 12 = insert 12 (Finset.Icc 1 11) := by decide
  rw [split12, Finset.sum_insert (by decide), ← h11] at h12
  simp only [Matrix.zero_apply]; omega

private theorem negWeightMatrix_pow_twelve_eq_zero {Δ : Finset (Fin F4.numRoots)}
    (hΔ : Δ ⊆ (scBase F4 valid_F4).support) :
    negWeightMatrix F4 valid_F4 f4GraphAllPosSignChoice Δ ^ 12 = 0 := by
  ext s r
  have hht := f4_height_diff_neg_le_ten s r
  have h11 := numberK_neg_eq_sum_pow f4GraphAllPosSignChoice hΔ 11 s r (by omega)
  have h12 := numberK_neg_eq_sum_pow f4GraphAllPosSignChoice hΔ 12 s r (by omega)
  rw [Finset.sum_range_succ, ← h11] at h12
  simp only [Matrix.zero_apply]; omega

private theorem reindex_pow_eq_zero {M : Matrix (negRootsSubtype F4 valid_F4)
    (negRootsSubtype F4 valid_F4) ℤ} {A : Matrix (Fin 24) (Fin 24) ℤ} {k : ℕ}
    (hA : Matrix.reindex f4Table1NegSubtypeEquiv.symm f4Table1NegSubtypeEquiv.symm M = A)
    (hM : M ^ k = 0) : A ^ k = 0 := by
  rw [← hA]; ext i j; rw [matrix_reindex_pow_apply, hM, Matrix.zero_apply, Matrix.zero_apply]

/-- Twelfth-power nilpotency of `f4NegAdjMatrixAll`. -/
@[simp] theorem f4NegAdjMatrixAll_pow_twelve : f4NegAdjMatrixAll ^ 12 = 0 :=
  reindex_pow_eq_zero reindex_negAdjMatrix_f4DeltaAll
    (negAdjMatrix_pow_twelve_eq_zero f4DeltaAll_subset_support)

/-- Twelfth-power nilpotency of `f4NegAdjMatrixBCD`. -/
@[simp] theorem f4NegAdjMatrixBCD_pow_twelve : f4NegAdjMatrixBCD ^ 12 = 0 :=
  reindex_pow_eq_zero reindex_negAdjMatrix_f4DeltaBCD
    (negAdjMatrix_pow_twelve_eq_zero f4DeltaBCD_subset_support)

/-- Twelfth-power nilpotency of `f4NegWeightMatrixAll`. -/
@[simp] theorem f4NegWeightMatrixAll_pow_twelve : f4NegWeightMatrixAll ^ 12 = 0 :=
  reindex_pow_eq_zero reindex_negWeightMatrix_f4DeltaAll
    (negWeightMatrix_pow_twelve_eq_zero f4DeltaAll_subset_support)

/-- Twelfth-power nilpotency of `f4NegWeightMatrixBCD`. -/
@[simp] theorem f4NegWeightMatrixBCD_pow_twelve : f4NegWeightMatrixBCD ^ 12 = 0 :=
  reindex_pow_eq_zero reindex_negWeightMatrix_f4DeltaBCD
    (negWeightMatrix_pow_twelve_eq_zero f4DeltaBCD_subset_support)

private theorem eq_sum_range_pow_of_one_sub_mul_eq_one {R : Type*} [Ring R] {M S : R} {N : ℕ}
    (h1 : (1 - M) * S = 1) (hnil : M ^ N = 0) : S = ∑ k ∈ Finset.range N, M ^ k := by
  have hgeom : ∀ n : ℕ, (∑ k ∈ Finset.range n, M ^ k) * (1 - M) = 1 - M ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]; abel
  have hgeomN := hgeom N; rw [hnil, sub_zero] at hgeomN
  calc
    S = ((∑ k ∈ Finset.range N, M ^ k) * (1 - M)) * S := by rw [hgeomN, one_mul]
    _ = ∑ k ∈ Finset.range N, M ^ k := by rw [mul_assoc, h1, mul_one]

private theorem eq_sum_Icc_pow_of_eq_add_mul {R : Type*} [Ring R] {T P : R} {N : ℕ}
    (hrec : P = T + T * P) (hnil : T ^ (N + 1) = 0) : P = ∑ k ∈ Finset.Icc 1 N, T ^ k := by
  have h1 : (1 - T) * (1 + P) = 1 := by
    rw [mul_add, mul_one, sub_mul, one_mul, ← add_sub_assoc]
    calc
      1 - T + P - T * P = 1 + (P - (T + T * P)) := by abel
      _ = 1 := by rw [← hrec, sub_self, add_zero]
  have hsum := eq_sum_range_pow_of_one_sub_mul_eq_one h1 hnil
  have hrange : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp), pow_zero] at hsum
  exact add_left_cancel hsum

private theorem neg_table_eq_card_properRootDecompositions {Δ : Finset (Fin F4.numRoots)}
    (hΔ : Δ ⊆ (scBase F4 valid_F4).support) {A P : Matrix (Fin 24) (Fin 24) ℤ}
    (hA : Matrix.reindex f4Table1NegSubtypeEquiv.symm f4Table1NegSubtypeEquiv.symm
      (negAdjMatrix F4 valid_F4 Δ) = A)
    (hP : P = ∑ k ∈ Finset.Icc 1 11, A ^ k) (s r : Fin 24) :
    P s r = ((properRootDecompositions F4 valid_F4 Δ
      (f4Table1NegSubtypeEquiv r).1 (f4Table1NegSubtypeEquiv s).1).card : ℤ) := by
  rw [hP, Matrix.sum_apply]
  have hht := f4_height_diff_neg_le_ten
    (f4Table1NegSubtypeEquiv s) (f4Table1NegSubtypeEquiv r)
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans
    (card_properRootDecompositions_neg_eq_sum_pow hΔ 11
      (f4Table1NegSubtypeEquiv s) (f4Table1NegSubtypeEquiv r) (by omega)).symm
  rw [← hA, matrix_reindex_pow_apply, Equiv.symm_symm]

private theorem neg_table_eq_numberK {Δ : Finset (Fin F4.numRoots)}
    (hΔ : Δ ⊆ (scBase F4 valid_F4).support) {N K : Matrix (Fin 24) (Fin 24) ℤ}
    (hN : Matrix.reindex f4Table1NegSubtypeEquiv.symm f4Table1NegSubtypeEquiv.symm
      (negWeightMatrix F4 valid_F4 f4GraphAllPosSignChoice Δ) = N)
    (hK : K = (∑ k ∈ Finset.range 12, N ^ k).transpose) (r s : Fin 24) :
    K r s = numberK F4 valid_F4 f4GraphAllPosSignChoice Δ
      (f4Table1NegSubtypeEquiv r).1 (f4Table1NegSubtypeEquiv s).1 := by
  rw [hK, Matrix.transpose_apply, Matrix.sum_apply]
  have hht := f4_height_diff_neg_le_ten
    (f4Table1NegSubtypeEquiv s) (f4Table1NegSubtypeEquiv r)
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans
    (numberK_neg_eq_sum_pow f4GraphAllPosSignChoice hΔ 11
      (f4Table1NegSubtypeEquiv s) (f4Table1NegSubtypeEquiv r) (by omega)).symm
  rw [← hN, matrix_reindex_pow_apply, Equiv.symm_symm]

/-- Table 7 equals the matrix-power sum $\sum_{k=1}^{11} (T_-(\{a,b,c,d\}))^k$. -/
theorem f4Table7_eq_sum_pow : f4Table7 = ∑ k ∈ Finset.Icc 1 11, f4NegAdjMatrixAll ^ k := by
  refine eq_sum_Icc_pow_of_eq_add_mul ?_ f4NegAdjMatrixAll_pow_twelve
  ext i j; simp only [Matrix.add_apply, Matrix.mul_apply]; fin_cases i <;> (revert j; decide)

/-- Every `(s, r)` entry of Table 7 equals the cardinality of `properRootDecompositions` from
negative root `-(s + 1)` to negative root `-(r + 1)` with respect to `f4DeltaAll`. -/
theorem f4Table7_eq_card_properRootDecompositions (s r : Fin 24) :
    f4Table7 s r = ((properRootDecompositions F4 valid_F4 f4DeltaAll
      (f4Table1NegSubtypeEquiv r).1 (f4Table1NegSubtypeEquiv s).1).card : ℤ) :=
  neg_table_eq_card_properRootDecompositions f4DeltaAll_subset_support
    reindex_negAdjMatrix_f4DeltaAll f4Table7_eq_sum_pow s r

/-- Table 10 equals the matrix-power sum $\sum_{k=1}^{11} (T_-(\{b,c,d\}))^k$. -/
theorem f4Table10_eq_sum_pow : f4Table10 = ∑ k ∈ Finset.Icc 1 11, f4NegAdjMatrixBCD ^ k := by
  refine eq_sum_Icc_pow_of_eq_add_mul ?_ f4NegAdjMatrixBCD_pow_twelve
  ext i j; simp only [Matrix.add_apply, Matrix.mul_apply]; fin_cases i <;> (revert j; decide)

/-- Every `(s, r)` entry of Table 10 equals the cardinality of `properRootDecompositions` from
negative root `-(s + 1)` to negative root `-(r + 1)` with respect to `f4DeltaBCD`. -/
theorem f4Table10_eq_card_properRootDecompositions (s r : Fin 24) :
    f4Table10 s r = ((properRootDecompositions F4 valid_F4 f4DeltaBCD
      (f4Table1NegSubtypeEquiv r).1 (f4Table1NegSubtypeEquiv s).1).card : ℤ) :=
  neg_table_eq_card_properRootDecompositions f4DeltaBCD_subset_support
    reindex_negAdjMatrix_f4DeltaBCD f4Table10_eq_sum_pow s r

/-- Table 8 equals the transpose of $\sum_{k=0}^{11} (N_-(\{a,b,c,d\}))^k$. -/
theorem f4Table8_eq_transpose_sum_pow :
    f4Table8 = (∑ k ∈ Finset.range 12, f4NegWeightMatrixAll ^ k).transpose := by
  rw [← Matrix.transpose_inj, Matrix.transpose_transpose]
  refine eq_sum_range_pow_of_one_sub_mul_eq_one ?_ f4NegWeightMatrixAll_pow_twelve
  ext i j; simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.transpose_apply]
  fin_cases i <;> (revert j; decide)

/-- Every `(r, s)` entry of Table 8 equals $K_{-(r+1), -(s+1)}^{\{a,b,c,d\}}$ under
`f4GraphAllPosSignChoice`. -/
theorem f4Table8_eq_numberK (r s : Fin 24) :
    f4Table8 r s = numberK F4 valid_F4 f4GraphAllPosSignChoice f4DeltaAll
      (f4Table1NegSubtypeEquiv r).1 (f4Table1NegSubtypeEquiv s).1 :=
  neg_table_eq_numberK f4DeltaAll_subset_support
    reindex_negWeightMatrix_f4DeltaAll f4Table8_eq_transpose_sum_pow r s

/-- Table 11 equals the transpose of $\sum_{k=0}^{11} (N_-(\{b,c,d\}))^k$. -/
theorem f4Table11_eq_transpose_sum_pow :
    f4Table11 = (∑ k ∈ Finset.range 12, f4NegWeightMatrixBCD ^ k).transpose := by
  rw [← Matrix.transpose_inj, Matrix.transpose_transpose]
  refine eq_sum_range_pow_of_one_sub_mul_eq_one ?_ f4NegWeightMatrixBCD_pow_twelve
  ext i j; simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.transpose_apply]
  fin_cases i <;> (revert j; decide)

/-- Every `(r, s)` entry of Table 11 equals $K_{-(r+1), -(s+1)}^{\{b,c,d\}}$ under
`f4GraphAllPosSignChoice`. -/
theorem f4Table11_eq_numberK (r s : Fin 24) :
    f4Table11 r s = numberK F4 valid_F4 f4GraphAllPosSignChoice f4DeltaBCD
      (f4Table1NegSubtypeEquiv r).1 (f4Table1NegSubtypeEquiv s).1 :=
  neg_table_eq_numberK f4DeltaBCD_subset_support
    reindex_negWeightMatrix_f4DeltaBCD f4Table11_eq_transpose_sum_pow r s

private theorem f4Length_symm_pairing (α β : Fin F4.numRoots) :
    f4Length (Fin.cast numRoots_F4 α) * (scDatum F4 valid_F4).pairing β α =
      f4Length (Fin.cast numRoots_F4 β) * (scDatum F4 valid_F4).pairing α β := by
  have h := f4Length_mul_pairing_comm (Fin.cast numRoots_F4 α) (Fin.cast numRoots_F4 β)
  rwa [f4SimplyConnectedRootDatum_pairing, f4SimplyConnectedRootDatum_pairing,
    ← f4_pairing_eq β α, ← f4_pairing_eq α β] at h

private theorem f4Length_table1Pos (i : Fin 24) :
    f4Length (Fin.cast numRoots_F4 (f4Table1PosSubtypeEquiv i).1) = (table1Length i : ℤ) := by
  rw [f4Table1PosSubtypeEquiv_coe, cast_cast_symm, f4Length_def, table1Length_def]
  revert i; decide

private theorem table1Length_pos (s : Fin 24) : 0 < table1Length s := by
  rw [table1Length_def]; revert s; decide

private theorem f4_reflectionPerm_table1Pos (i : Fin 24) :
    (scDatum F4 valid_F4).reflectionPerm (f4Table1PosSubtypeEquiv i).1
      (f4Table1PosSubtypeEquiv i).1 = (f4Table1NegSubtypeEquiv i).1 := by
  rw [f4_reflectionPerm_self, f4Table1PosSubtypeEquiv_coe, f4Table1NegSubtypeEquiv_coe,
    cast_cast_symm, f4OppositeRootIndex_f4LexEquiv_castAdd]

private theorem pos_table_eq_numberK_of_mul_length {Δ : Finset (Fin F4.numRoots)}
    (hΔ : Δ ⊆ (scBase F4 valid_F4).support) (Tpos Tneg : Matrix (Fin 24) (Fin 24) ℤ)
    (hneg : ∀ r s, Tneg r s = numberK F4 valid_F4 f4GraphAllPosSignChoice Δ
      (f4Table1NegSubtypeEquiv r).1 (f4Table1NegSubtypeEquiv s).1)
    (hmul : ∀ r s, Tpos r s * (table1Length s : ℤ) =
      (-1 : ℤ) ^ ((table1Height r : ℤ) - (table1Height s : ℤ)).natAbs *
        (table1Length r : ℤ) * Tneg s r) (r s : Fin 24) :
    Tpos r s = numberK F4 valid_F4 f4GraphAllPosSignChoice Δ
      (f4Table1PosSubtypeEquiv r).1 (f4Table1PosSubtypeEquiv s).1 := by
  have hlen_ne : (table1Length s : ℤ) ≠ 0 := by have := table1Length_pos s; omega
  apply mul_right_cancel₀ hlen_ne
  have hdual := numberK_mul_length_eq f4GraphAllPosSignChoice
    (fun α : Fin F4.numRoots ↦ f4Length (Fin.cast numRoots_F4 α)) f4Length_symm_pairing hΔ
    (f4Table1PosSubtypeEquiv r).1 (f4Table1PosSubtypeEquiv s).1
  rw [f4Length_table1Pos, f4Length_table1Pos, f4_height_table1Pos, f4_height_table1Pos,
    f4_reflectionPerm_table1Pos, f4_reflectionPerm_table1Pos, ← hneg] at hdual
  exact (hmul r s).trans hdual.symm

private theorem pos_table_duality_of_numberK {Δ : Finset (Fin F4.numRoots)}
    (hΔ : Δ ⊆ (scBase F4 valid_F4).support) (Tpos Tneg : Matrix (Fin 24) (Fin 24) ℤ)
    (hpos : ∀ r s, Tpos r s = numberK F4 valid_F4 f4GraphAllPosSignChoice Δ
      (f4Table1PosSubtypeEquiv r).1 (f4Table1PosSubtypeEquiv s).1)
    (hneg : ∀ r s, Tneg r s = numberK F4 valid_F4 f4GraphAllPosSignChoice Δ
      (f4Table1NegSubtypeEquiv r).1 (f4Table1NegSubtypeEquiv s).1) (r s : Fin 24) :
    (Tpos r s : ℚ) =
      (-1 : ℚ) ^ ((table1Height r : ℤ) - (table1Height s : ℤ)) *
        ((table1Length r : ℚ) / (table1Length s : ℚ)) * (Tneg s r : ℚ) := by
  rw [hpos, hneg, ← f4_reflectionPerm_table1Pos s, ← f4_reflectionPerm_table1Pos r]
  have hsym : ∀ α β : Fin F4.numRoots,
      (f4Length (Fin.cast numRoots_F4 α) : ℚ) * ((scDatum F4 valid_F4).pairing β α : ℚ) =
        (f4Length (Fin.cast numRoots_F4 β) : ℚ) * ((scDatum F4 valid_F4).pairing α β : ℚ) := by
    intro α β; exact_mod_cast f4Length_symm_pairing α β
  have hlen_ne : (f4Length (Fin.cast numRoots_F4 (f4Table1PosSubtypeEquiv s).1) : ℚ) ≠ 0 := by
    rw [f4Length_table1Pos]; exact_mod_cast (table1Length_pos s).ne'
  have hswap := numberK_pos_eq_neg_swap_of_length f4GraphAllPosSignChoice
    (fun α : Fin F4.numRoots ↦ (f4Length (Fin.cast numRoots_F4 α) : ℚ)) hsym hΔ
    (f4Table1PosSubtypeEquiv r).1 (f4Table1PosSubtypeEquiv s).1 hlen_ne
  rw [f4_height_table1Pos, f4_height_table1Pos, f4Length_table1Pos, f4Length_table1Pos] at hswap
  simpa using hswap

/-- Cross-multiplied root-length duality relating Table 9 ($K_{r,s}^{\{a,b,c,d\}}$ on
$F_4^+$) to Table 8 ($K_{-s,-r}^{\{a,b,c,d\}}$ on $F_4^-$) over `ℤ`. -/
theorem f4Table9_mul_table1Length_eq_f4Table8 (r s : Fin 24) :
    f4Table9 r s * (table1Length s : ℤ) =
      (-1 : ℤ) ^ ((table1Height r : ℤ) - (table1Height s : ℤ)).natAbs *
        (table1Length r : ℤ) * f4Table8 s r := by
  rw [table1Length_def, table1Height_def]; fin_cases r <;> (revert s; decide)

/-- Every `(r, s)` entry of Table 9 equals $K_{r+1, s+1}^{\{a,b,c,d\}}$ on positive roots
under `f4GraphAllPosSignChoice`. -/
theorem f4Table9_eq_numberK (r s : Fin 24) :
    f4Table9 r s = numberK F4 valid_F4 f4GraphAllPosSignChoice f4DeltaAll
      (f4Table1PosSubtypeEquiv r).1 (f4Table1PosSubtypeEquiv s).1 :=
  pos_table_eq_numberK_of_mul_length f4DeltaAll_subset_support f4Table9 f4Table8
    f4Table8_eq_numberK f4Table9_mul_table1Length_eq_f4Table8 r s

/-- Division form of root-length duality relating Table 9 to Table 8 over `ℚ`:
$K_{r,s}^{\{a,b,c,d\}} = (-1)^{\mathrm{ht}(r) - \mathrm{ht}(s)} \frac{(r,r)}{(s,s)}
K_{-s,-r}^{\{a,b,c,d\}}$. -/
theorem f4Table9_eq_f4Table8_duality (r s : Fin 24) :
    (f4Table9 r s : ℚ) =
      (-1 : ℚ) ^ ((table1Height r : ℤ) - (table1Height s : ℤ)) *
        ((table1Length r : ℚ) / (table1Length s : ℚ)) * (f4Table8 s r : ℚ) :=
  pos_table_duality_of_numberK f4DeltaAll_subset_support f4Table9 f4Table8
    f4Table9_eq_numberK f4Table8_eq_numberK r s

/-- Cross-multiplied root-length duality relating Table 12 ($K_{r,s}^{\{b,c,d\}}$ on
$F_4^+$) to Table 11 ($K_{-s,-r}^{\{b,c,d\}}$ on $F_4^-$) over `ℤ`. -/
theorem f4Table12_mul_table1Length_eq_f4Table11 (r s : Fin 24) :
    f4Table12 r s * (table1Length s : ℤ) =
      (-1 : ℤ) ^ ((table1Height r : ℤ) - (table1Height s : ℤ)).natAbs *
        (table1Length r : ℤ) * f4Table11 s r := by
  rw [table1Length_def, table1Height_def]; fin_cases r <;> (revert s; decide)

/-- Every `(r, s)` entry of Table 12 equals $K_{r+1, s+1}^{\{b,c,d\}}$ on positive roots
under `f4GraphAllPosSignChoice`. -/
theorem f4Table12_eq_numberK (r s : Fin 24) :
    f4Table12 r s = numberK F4 valid_F4 f4GraphAllPosSignChoice f4DeltaBCD
      (f4Table1PosSubtypeEquiv r).1 (f4Table1PosSubtypeEquiv s).1 :=
  pos_table_eq_numberK_of_mul_length f4DeltaBCD_subset_support f4Table12 f4Table11
    f4Table11_eq_numberK f4Table12_mul_table1Length_eq_f4Table11 r s

/-- Division form of root-length duality relating Table 12 to Table 11 over `ℚ`:
$K_{r,s}^{\{b,c,d\}} = (-1)^{\mathrm{ht}(r) - \mathrm{ht}(s)} \frac{(r,r)}{(s,s)}
K_{-s,-r}^{\{b,c,d\}}$. -/
theorem f4Table12_eq_f4Table11_duality (r s : Fin 24) :
    (f4Table12 r s : ℚ) =
      (-1 : ℚ) ^ ((table1Height r : ℤ) - (table1Height s : ℤ)) *
        ((table1Length r : ℚ) / (table1Length s : ℚ)) * (f4Table11 s r : ℚ) :=
  pos_table_duality_of_numberK f4DeltaBCD_subset_support f4Table12 f4Table11
    f4Table12_eq_numberK f4Table11_eq_numberK r s

end Papers.arxiv_2312_03439
