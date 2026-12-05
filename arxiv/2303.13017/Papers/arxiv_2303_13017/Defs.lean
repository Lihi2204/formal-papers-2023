module
/-
Source paper attribution (adapted work):
- Title: "Directed graphs of integers with arcs determined by an arithmetic function"
- Authors: Phakhinkon Napp Phunphayap, Passawan Noppakaew, and Prapanpong Pongsriiam
- Source: arXiv:2303.13017 (v1), https://arxiv.org/abs/2303.13017v1
- Copyright © 2023 Phakhinkon Napp Phunphayap, Passawan Noppakaew, and Prapanpong Pongsriiam
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided without warranties per Section 5 of CC BY 4.0.
- Adaptation notice: This Lean 4 formalization is an AI-generated adaptation of the source
  preprint; modifications consist of formalizing definitions, theorems, and proofs in Lean 4.
- Non-endorsement notice: Nothing in this adaptation constitutes or implies endorsement by the
  original authors or licensor.
-/

public import PaperLib.Combinatorics.Digraph.DivisibilityArc
public import PaperLib.NumberTheory.ArithmeticFunction.DigitSum
public import Mathlib.Data.PNat.Prime
public import Mathlib.NumberTheory.ArithmeticFunction.Defs

/-!
# Directed Graphs of Positive Integers Determined by Arithmetic Functions

This module recalls the canonical divisibility-arc digraph on positive integers (`ℕ+`) and the
base-`b` sum-of-digits arithmetic function $s_b$ from `PaperLib` inside
`namespace Papers.arxiv_2303_13017`, together with the concrete Section 2 benchmark evaluations
$s_{10}(123) = 6$ and $s_5(123) = 11$.

Following the convention of the source paper, positive integers are represented by `ℕ+`, while
arithmetic functions act on `ℕ` (mapping `0` to `0` when bundled in `ArithmeticFunction ℕ`).

## Main declarations

* `Papers.arxiv_2303_13017.arcDigraph`, `Papers.arxiv_2303_13017.arcOutSet`,
  `Papers.arxiv_2303_13017.arcInSet`: transparent abbreviations for the canonical `PaperLib`
  divisibility-arc digraph `ArithmeticFunction.arcDigraph` and its neighborhood sets
  `ArithmeticFunction.arcOutSet` ($\mathrm{Out}(g, n)$) and `ArithmeticFunction.arcInSet`
  ($\mathrm{In}(g, n)$).
* `Papers.arxiv_2303_13017.digitSum`: transparent abbreviation for the canonical `PaperLib`
  base-`b` sum-of-digits arithmetic function `ArithmeticFunction.digitSum` ($s_b$).
* `Papers.arxiv_2303_13017.arcDigraph_adj`, `Papers.arxiv_2303_13017.mem_arcOutSet_iff`,
  `Papers.arxiv_2303_13017.mem_arcInSet_iff`: adjacency and neighborhood membership recalls.
* `Papers.arxiv_2303_13017.digitSum_ten_123`, `Papers.arxiv_2303_13017.digitSum_five_123`:
  concrete Section 2 evaluations $s_{10}(123) = 6$ and $s_5(123) = 11$.

## Source correspondence

* Source: `arXiv:2303.13017v1` (`main.tex`).
* Section 1 (`Introduction`, lines 98–110): definition of `g`-arcs
  (`Papers.arxiv_2303_13017.arcDigraph`) and $\mathrm{Out}(g, n)$
  (`Papers.arxiv_2303_13017.arcOutSet`).
* Section 2 (`Main Results`, lines 113–118): definition of the base-`b` sum-of-digits function $s_b$
  (`Papers.arxiv_2303_13017.digitSum`) and examples $s_{10}(123) = 6$
  (`Papers.arxiv_2303_13017.digitSum_ten_123`) and $s_5(123) = 11$
  (`Papers.arxiv_2303_13017.digitSum_five_123`).
* Section 3 (`Comments and Some Open Questions`, Question 5, lines 327–329): definition of
  $\mathrm{In}(g, n)$ (`Papers.arxiv_2303_13017.arcInSet`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_13017

/-- The directed graph on positive integers `ℕ+` whose arcs are determined by `g : ℕ → ℕ`: there is
an arc from `n` to `u` if and only if there exists a positive multiple `N` of `n` with `g N = u`.
Defined as a transparent abbreviation for `ArithmeticFunction.arcDigraph`. -/
abbrev arcDigraph := ArithmeticFunction.arcDigraph

/-- The set $\mathrm{Out}(g, n)$ of positive integers `u` to which there is a `g`-arc from `n`.
Defined as a transparent abbreviation for `ArithmeticFunction.arcOutSet`. -/
abbrev arcOutSet := ArithmeticFunction.arcOutSet

/-- The set $\mathrm{In}(g, n)$ of positive integers `u` from which there is a `g`-arc to `n`.
Defined as a transparent abbreviation for `ArithmeticFunction.arcInSet`. -/
abbrev arcInSet := ArithmeticFunction.arcInSet

/-- The base-`b` sum-of-digits arithmetic function $s_b$, mapping `n` to `(Nat.digits b n).sum`.
Defined as a transparent abbreviation for `ArithmeticFunction.digitSum`. -/
abbrev digitSum := ArithmeticFunction.digitSum

/-- Adjacency characterization for `Papers.arxiv_2303_13017.arcDigraph`. -/
theorem arcDigraph_adj (g : ℕ → ℕ) (n u : ℕ+) :
    (arcDigraph g).Adj n u ↔ ∃ N : ℕ+, n ∣ N ∧ g N = (u : ℕ) :=
  ArithmeticFunction.arcDigraph_adj g n u

/-- Membership characterization for `Papers.arxiv_2303_13017.arcOutSet`. -/
theorem mem_arcOutSet_iff {g : ℕ → ℕ} {n u : ℕ+} :
    u ∈ arcOutSet g n ↔ ∃ N : ℕ+, n ∣ N ∧ g N = (u : ℕ) :=
  ArithmeticFunction.mem_arcOutSet_iff

/-- Membership characterization for `Papers.arxiv_2303_13017.arcInSet`. -/
theorem mem_arcInSet_iff {g : ℕ → ℕ} {n u : ℕ+} :
    u ∈ arcInSet g n ↔ ∃ N : ℕ+, u ∣ N ∧ g N = (n : ℕ) :=
  ArithmeticFunction.mem_arcInSet_iff

/-- Benchmark evaluation `s_{10}(123) = 6` from Section 2 of the source paper. -/
theorem digitSum_ten_123 : digitSum 10 123 = 6 :=
  ArithmeticFunction.digitSum_ten_123

/-- Benchmark evaluation `s_5(123) = s_5((443)_5) = 11` from Section 2 of the source paper. -/
theorem digitSum_five_123 : digitSum 5 123 = 11 :=
  ArithmeticFunction.digitSum_five_123

end Papers.arxiv_2303_13017
