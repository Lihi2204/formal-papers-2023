# Counting Clean Words According to the Number of Their Clean Neighbors

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, rationality theorems, and explicit generating
functions from Shalosh B. Ekhad and Doron Zeilberger, *Counting Clean Words According to the Number
of Their Clean Neighbors* (`arXiv:2304.11253`).

## Source & Attribution

- **Title**: *Counting Clean Words According to the Number of Their Clean Neighbors*
- **Author(s)**: Shalosh B. Ekhad, Doron Zeilberger
- **Copyright**: Copyright © 2023 Shalosh B. Ekhad, Doron Zeilberger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.11253 (`arXiv:2304.11253v1`); arXiv math.CO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) section below are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every theorem and example in this formalization is proved unconditionally under standard Lean
  axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external axioms and zero `sorry`.
- All declarations live inside `namespace Papers.arxiv_2304_11253` and are built on canonical
  `Mathlib` types (`List`, `Finset`, `hammingDist`, `Polynomial`, `LaurentPolynomial`,
  `MvPolynomial`, `PowerSeries`, `MvPowerSeries`, `Matrix`, `Nat.fib`) together with
  `MvPowerSeries.IsRational` from `PaperLib.RingTheory.MvPowerSeries.Rational`.
- The rationality theorems (`cleanWordGF_isRational`, `letterWeightedGF_isRational`) hold for every
  finite alphabet `A` and every finite set `M` of forbidden consecutive substrings (generalizing
  the equal-length setting of the preprint). In particular, the formalization supplies a complete
  proof that prefix length `k = max 1 (2 * m - 2)` always suffices for constancy of `α(v, a)` and
  that negative values of `α(v, a)` cancel in the transfer determinant because every directed cycle
  has nonnegative total `α`.
- External Maple scripts and linked web output files (`Marko.txt`, `oMarko1.txt`–`oMarko3.txt`)
  referenced in the preprint are outside the compiled LaTeX source and are not formalized.
- Statement discrepancies in three displayed equations of `main.tex` (lines 196, 209–213, and
  228–231) are documented with compiling counterexamples and proved repairs in
  [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2304_11253.Defs` | Clean and dirty words (`IsClean`, `IsDirty`), Hamming-distance-1 adjacency (`IsNeighbor`, `neighbors`, `card_neighbors`), clean neighbor count `NCN` (`cleanNeighborCount`), bi-sequence counts `f_{n,k}`, and bivariate / letter-weighted generating functions (`cleanWordGF`, `letterWeightedGF`, `weightedCleanWordPS`) with ring-homomorphism bridges. |
| `Papers.arxiv_2304_11253.Locality` | Maximum forbidden length `maxForbiddenLen`, prefix-locality of cleanliness, constancy of `alphaDiff` (`cleanNeighborCount_cons_sub_const`, `cleanNeighborCount_prefix_sub`), exact prefix decompositions, and cycle weight nonnegativity (`cycle_alphaDiff_sum_nonneg`). |
| `Papers.arxiv_2304_11253.TransferSystem` | Unified inhomogeneous transfer-matrix linear system over `PowerSeries (LaurentPolynomial R)` (`weightedCleanWordPrefixPS_eq`, `transferMatrix_system`), total enumerator decomposition (`weightedCleanWordPS_eq_short_add_sum`, `cleanWordGF_eq_short_add_sum`), and solution uniqueness (`transferSystem_unique`, `transferSystem_scaled_unique`). |
| `Papers.arxiv_2304_11253.Rationality` | Determinant polynomiality from cycle nonnegativity, Cramer's rule, and rationality (`MvPowerSeries.IsRational`) of both `cleanWordGF` and `letterWeightedGF` over `ℤ` with denominator constant term `1`. |
| `Papers.arxiv_2304_11253.Applications` | Fibonacci word count `F_{n+2}` (`card_fibonacciWords`), exact rational generating functions for `M = {11}` (`fibGF_mul_eq`, `fibGF_eq_mul_invOfUnit`) and `M = {000, 111}` (`noThreeSameGF_mul_eq`, `noThreeSameGF_eq_mul_invOfUnit`), concrete word and neighbor examples from `main.tex`, and a negative `alphaDiff` witness (`alphaDiff_neg_example`). |
| `Papers.arxiv_2304_11253.Errata` | Compiling counterexamples on the Fibonacci running example (`A = Fin 2`, `M = {11}`, `k = 2`, `v = 00`) witnessing the discrepancies in `main.tex` lines 196, 209–213, and 228–231. |

## Formalization Notes

The following notes record statement discrepancies identified in the compiled LaTeX source
`main.tex` (`arXiv:2304.11253`) during formalization, together with
compiling counterexamples in `Papers/arxiv-2304.11253/Errata.lean` and the repaired statements
proved in `Papers/arxiv-2304.11253/Locality.lean` and `Papers/arxiv-2304.11253/TransferSystem.lean`.

### 1. Missing base word `{v}` in the prefix-class decomposition (`main.tex`, line 196)

- **Printed statement (`main.tex:189, 196`)**: For `v ∈ C(A, M)^{(k)}`, `C(A, M)_v` is defined as
  the set of clean words of length `≥ k` starting with `v`, and line 196 displays
  `C(A, M)_v = ⋃_{a ∈ A} C(A, M)_{va}`.
- **Discrepancy**: Every word in `⋃_{a ∈ A} C(A, M)_{va}` has length `≥ k + 1`, so the length-`k`
  word `v` itself belongs to `C(A, M)_v` but not to the right-hand side.
- **Counterexample (`Errata.lean`)**: For the paper's running Fibonacci example (`A = Fin 2`,
  `M = {[1, 1]}`, `k = 2`, `v = [0, 0]`, satisfying all standing assumptions via
  `erratum_fib_standing_assumptions`), `erratum_prefix_decomp_counterexample` proves that `[0, 0]`
  belongs to `cleanWordsWithPrefix {[(1 : Fin 2), 1]} [0, 0] 2` while belonging to
  `cleanWordsWithPrefix {[(1 : Fin 2), 1]} ([0, 0] ++ [a]) 2` for no `a : Fin 2`.
- **Repaired statement (`Locality.lean`)**: `C(A, M)_v = {v} ∪ ⋃_{a ∈ A} C(A, M)_{va}` (disjoint
  union), formalized by `cleanWordsWithPrefix_eq_self` at length `k` and
  `cleanWordsWithPrefix_step_biUnion` at lengths `n > k`.

### 2. Omitted base term `Weight(v)` and truncated suffix `v₂ … v_{k-1} a` in the bivariate linear system (`main.tex`, lines 209–213)

- **Printed statement (`main.tex:209–213`)**:
  `Weight(C(A, M)_v) = ∑_{a ∈ A, va ∈ C(A, M)} x y^{α(v, a)} Weight(C(A, M)_{v₂ … v_{k-1} a})`.
- **Discrepancy**:
  1. Because `{v}` was omitted in line 196, the inhomogeneous term `Weight(v) = x^k y^{NCN(v)}` is
     missing from the right-hand side. Even after restoring the length-`k` shifted prefix
     `v₂ … v_k a`, the resulting homogeneous system `(I - x T(y)) W = 0` has unique formal power
     series solution `W = 0` (`erratum_homogeneous_unique_zero`), whereas `Weight(C(A, M)_v) ≠ 0`
     (`erratum_fib_prefixPS_ne_zero`).
  2. Deleting `v₁` from `v a = v₁ … v_k a` yields the length-`k` word `v₂ … v_k a` (matching line
     201 of `main.tex`), rather than the length-`(k - 1)` word `v₂ … v_{k-1} a`.
- **Counterexamples (`Errata.lean`)**: On `A = Fin 2`, `M = {[1, 1]}`, `k = 2`, `v = [0, 0]`:
  - `erratum_bivariate_homogeneous_counterexample` disproves the homogeneous equation (using the
    corrected suffix `v.tail ++ [a]` but omitting `Weight(v)`): the `x^2`-coefficient of the
    left-hand side is `y^2`, while the right-hand side has `x^2`-coefficient `0`.
  - `erratum_bivariate_truncated_suffix_counterexample` disproves the literally printed equation
    with truncated suffix `v.tail.dropLast ++ [a] = [a]`: the `x^2 y^2`-coefficient of the
    left-hand side is `1`, whereas the right-hand side gives `2`.
- **Repaired statement (`TransferSystem.lean`)**:
  `Weight(C(A, M)_v) = Weight(v) + ∑_{a ∈ A, va ∈ C(A, M)} x y^{α(v, a)} Weight(C(A, M)_{v₂ … v_k a})`,
  proved in `weightedCleanWordPrefixPS_eq` (with `wt = fun _ ↦ (1 : ℤ)`) and `transferMatrix_system`.

### 3. Omitted base term and truncated suffix in the letter-weighted linear system (`main.tex`, lines 228–231)

- **Printed statement (`main.tex:228–231`)**:
  `Weight(C(A, M)_v) = ∑_{a ∈ A, va ∈ C(A, M)} x_{v₁} t y^{α(v, a)} Weight(C(A, M)_{v₂ … v_{k-1} a})`.
- **Discrepancy**: The same two issues as in item 2 appear: the base term
  `Weight_g(v) = t^k (∏_{j=1}^k x_{v_j}) y^{NCN(v)}` is omitted and the shifted prefix is written
  as `v₂ … v_{k-1} a` instead of `v₂ … v_k a`.
- **Counterexamples (`Errata.lean`)**: On `A = Fin 2`, `M = {[1, 1]}`, `k = 2`, `v = [0, 0]`:
  - `erratum_multivariate_homogeneous_counterexample` separates the homogeneous version at `t^2`.
  - `erratum_multivariate_truncated_suffix_counterexample` separates the literally printed version
    with truncated suffix `[a]` at `t^2 y^2` (`x₀^2` on the left-hand side vs. `x₀^2 + x₀ x₁` on
    the right-hand side).
- **Repaired statement (`TransferSystem.lean`)**:
  `Weight_g(C(A, M)_v) = Weight_g(v) + ∑_{a ∈ A, va ∈ C(A, M)} x_{v₁} t y^{α(v, a)} Weight_g(C(A, M)_{v₂ … v_k a})`,
  proved in `weightedCleanWordPrefixPS_eq` with `wt = MvPolynomial.X`.
