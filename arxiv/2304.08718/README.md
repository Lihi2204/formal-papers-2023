# Generalized Implicit Factorization Problem (`arXiv:2304.08718`)

Lean 4 formalization of *Generalized Implicit Factorization Problem* by Yansong Feng, Abderrahmane Nitaj, and Yanbin Pan (`arXiv:2304.08718`).

All theorems and witnesses are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms. In keeping with Section 3.2 of the paper, the main factorization theorems (`gifp_main_theorem_known`, `gifp_main_theorem`) are conditional on the explicit heuristic hypothesis `CoppersmithAssumption` (Assumption 1 of the paper, passed as a `Prop` binder rather than an axiom), while the LLL norm and round-complexity bounds, Howgrave-Graham's theorem, exact lattice determinant formulas, asymptotic optimization, and polynomial vanishing over `ℤ` are unconditional.

## Source & Attribution

- **Title**: *Generalized Implicit Factorization Problem*
- **Author(s)**: Yansong Feng, Abderrahmane Nitaj, Yanbin Pan
- **Copyright**: Copyright © 2023 Yansong Feng, Abderrahmane Nitaj, Yanbin Pan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.08718 (`arXiv:2304.08718`); DOI: https://doi.org/10.1007/978-3-031-53368-6_18
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

- **Explicit heuristic hypothesis (not a kernel axiom):** `Papers.arxiv_2304_08718.CoppersmithAssumption` (Assumption 1 of the paper, `main.tex:254-259`), taken as an explicit `Prop` hypothesis in the factorization conclusion of `gifp_main_theorem_known` and `gifp_main_theorem`.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2304_08718` and are exported via `Papers/arxiv_2304_08718.lean`:

- `Papers/arxiv_2304_08718/Lattice.lean`: Section 2.1 — lattices (`latticeSpan`), Gram determinants (`latticeDet`), Shortest Vector Problem (`IsSVPSolution`, reusing `Cslib.Crypto.SVP.IsSolution 1`), LLL norm bounds (`isReduced_norm_le_det`, `lll_theorem`, reusing `Cslib.Algorithms.LatticeReduction.lll`), and the real-lattice counterexample `lll_bound_false_real_lattice`.
- `Papers/arxiv_2304_08718/Coppersmith.lean`: Section 2.2 — multivariate polynomial Euclidean norm (`mvPolyNorm`), variable scaling (`scaleMvPoly`), Howgrave-Graham's theorem (`howgrave_graham`), heuristic `CoppersmithAssumption`, counterexample `algIndep_not_implies_finiteRoots`, and nonlinear 4-variable witness `coppersmithAssumption_nonvacuity`.
- `Papers/arxiv_2304_08718/Exponents.lean`: Appendix A and Section 3.2 — binomial identity `sum_choose_two`, lattice dimension `gifpDim` and determinant exponents `expX`, `expY`, `expZ`, `expW`, `expN`, `expM` with closed forms and exact cancellation `expX_add_expM`, Table 2 check `table2_check`, optimization (`gifpObjective_opt`, `gifpObjective_min`), Section 4's no-`w` bound (`gifpObjective_no_w`), and asymptotic parameter selection (`exists_gifp_asymptotic_params`).
- `Papers/arxiv_2304_08718/GIFPLattice.lean`: Section 3.1 and Section 3.2 — `GIFPInstance`, `IsFactorization`, symmetry swap `GIFPInstance.swap`, polynomial reduction (`gifpPolyF`, `gifpPolySmallG`), lexicographic indexing (`gifpEncode`, `gifpDecode`, `gifpMonomial`), 4-variable integer polynomials `gifpPolyG`, computable lower-triangular basis matrix `gifpBasisMatrix` with exact determinant `gifpBasisMatrix_det`, and LLL-reduced polynomial extraction `lllGifpPoly`.
- `Papers/arxiv_2304_08718/MainTheorem.lean`: Section 3.2 — exact finite LLL + Howgrave-Graham vanishing (`gifp_lll_vanishing_of_det_bound`), asymptotic determinant inequality (`gifp_det_bound_asymptotic`), explicit linear-in-`n` LLL potential and round bound (`gifp_lll_round_bound`), factor recovery (`recoverFactors_correct`), known- and unknown-position GIFP solvers (`solveGIFPKnown`, `solveGIFP`, `gifp_main_theorem_known`, `gifp_main_theorem`), and unconditional non-vacuity witnesses (`canonicalRootFinder_complete`, `gifp_params_nonvacuity`, `gifpInstance_nonvacuity`, `gifp_finite_nonvacuity`).

### Upstream Reuse

- **CslibFrontier**: `Cslib.Algorithms.LatticeReduction.{lll, lllLoop, lllLoop_spec, span_lll, span_lllLoop, isReduced_lll, IsReduced, HasIntegralGram, gramPrefixDet, one_le_gramPrefixDet, potential, potential_le, rows, realRows, intToEuclidean}`, `Cslib.Crypto.SVP.IsSolution`.
- **Mathlib**: `AlgebraicIndependent`, `MvPolynomial`, `Matrix.gram`, `gramSchmidt`, `Matrix.det_of_isLowerTriangular`, `Submodule.span`, `Filter.Tendsto`.

## Correspondence with the Source Paper

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2304_08718` |
| :--- | :--- |
| Definition 1: Lattice & determinant (`main.tex:191-198`) | `latticeSpan`, `latticeDet`, `latticeDet_eq_abs_det`, `latticeDet_eq_of_span_eq` |
| Definition 2: Shortest Vector Problem (`main.tex:211-213`) | `IsSVPSolution`, `isSVPSolution_iff` |
| Theorem 1 (`\ref{LLL}`): LLL Algorithm (`main.tex:217-222`) | `isReduced_norm_zero_le_det`, `isReduced_norm_le_det`, `lll_theorem`, `lll_bound_false_real_lattice` |
| Polynomial norm & scaling (`main.tex:231-234`) | `mvPolyNorm`, `scaleMvPoly`, `coeff_scaleMvPoly`, `support_scaleMvPoly` |
| Theorem 2 (`\ref{HG}`): Howgrave-Graham (`main.tex:235-243`) | `howgrave_graham` |
| Assumption 1 (`\ref{assu::solution}`) (`main.tex:254-259`) | `CoppersmithAssumption`, `algIndep_not_implies_finiteRoots`, `coppersmithAssumption_nonvacuity` |
| Definition 3: `GIFP(n, α, γ)` (`main.tex:275-277, 303-307`) | `IsFactorization`, `GIFPInstance`, `GIFPInstance.swap`, `GIFPInstance.key_identity` |
| Shift polynomials, Table 2, & lattice matrix (`main.tex:317-431`) | `gifpPolyF`, `gifpPolySmallG`, `gifpPolyG`, `gifpBasisMatrix`, `gifpBasisMatrix_lowerTriangular`, `gifpBasisMatrix_det`, `lllGifpPoly`, `table2_check` |
| Theorem 3: Main GIFP theorem (`main.tex:288-486`) | `GIFPDetBound`, `gifp_lll_vanishing_of_det_bound`, `gifp_det_bound_asymptotic`, `gifp_lll_round_bound`, `recoverFactors_correct`, `two_mul_length_candidateOffsets`, `gifp_main_theorem_known`, `gifp_main_theorem` |
| Section 4 remark without `w` (`main.tex:517`) | `gifpObjective_no_w` |
| Appendix A Lemma (`main.tex:560-562`) | `sum_choose_two` |
| Appendix A exponent formulas (`main.tex:564-608`) | `sum_one_eq_gifpDim`, `six_mul_expX`, `expY_eq_expX`, `expZ_cast`, `six_mul_expW`, `six_mul_expN`, `three_mul_expM`, `expX_add_expM` |

## Non-Vacuity Witnesses

- `gifp_params_nonvacuity`: verifies that `α = 1/16, γ = 1/2` satisfies `0 ≤ α`, `0 ≤ γ`, `α + γ ≤ 1`, and `4α(1 - √α) < γ`.
- `gifpInstance_nonvacuity`: constructs a concrete 12-bit odd-prime `GIFPInstance 12 3 4 1 2` (`N₁ = 443 · 5`, `N₂ = 373 · 7`) with distinct shared-bit positions `b₁ = 1 < 2 = b₂`.
- `gifp_finite_nonvacuity`: constructs a concrete 24-bit odd-prime `GIFPInstance 24 3 20 1 2` (`N₁ = 3145781 · 5`, `N₂ = 2097257 · 7`, `b₁ = 1 < 2 = b₂`) that jointly satisfies the finite LLL + Howgrave-Graham determinant condition `GIFPDetBound inst 2 1 1 1` (dimension `ω = 6`).
- `coppersmithAssumption_nonvacuity` and `canonicalRootFinder_complete`: witness a concrete nonlinear 4-variable polynomial system satisfying `CoppersmithAssumption` and the existence of a complete root-enumeration procedure on every system satisfying `CoppersmithAssumption`.

## Formalization Notes

1. **Integrality hypothesis in Theorem 1 (LLL norm bound, `main.tex:217-222`, `arXiv:2304.08718`):**
   Theorem 1 is stated for general `n`-dimensional real lattices in `ℝ^m` (`main.tex:191-196`), without explicitly restricting to lattices with integral Gram matrices. For `i = 1` (0-indexed `0`), the inequality holds on arbitrary real lattices (`Papers.arxiv_2304_08718.isReduced_norm_zero_le_det`). For `i ≥ 2`, however, the stated bound does not hold without integrality: `Papers.arxiv_2304_08718.lll_bound_false_real_lattice` exhibits the orthogonal 2-dimensional real lattice spanned by `(1/10, 0)` and `(0, 10)`, which has determinant `1`, yet every basis of this lattice contains a vector of Euclidean norm at least `10 > √2`. Adding the integral-Gram hypothesis (`HasIntegralGram`, satisfied by all integer lattices used in Coppersmith's method) yields the exact stated bound for all `1 ≤ i ≤ n` (`Papers.arxiv_2304_08718.isReduced_norm_le_det`, `Papers.arxiv_2304_08718.lll_theorem`).

2. **Algebraic independence vs. finite integer zero locus in Assumption 1 (`main.tex:254-259`, `arXiv:2304.08718`):**
   Assumption 1 treats algebraic independence of the `k` reduced polynomials as equivalent to recovering the common integer root via resultants or Gröbner bases. Over `ℤ`, algebraic independence alone does not imply that the common integer root set is finite: `Papers.arxiv_2304_08718.algIndep_not_implies_finiteRoots` proves that `h₀(x₀, x₁) = x₀ x₁` and `h₁(x₀, x₁) = x₀(x₁ + 1)` are algebraically independent over `ℤ`, yet their common integer zero set `{ (0, t) | t ∈ ℤ }` is infinite. Accordingly, `Papers.arxiv_2304_08718.CoppersmithAssumption` states both `AlgebraicIndependent ℤ h` and finiteness of `{ r : Fin k → ℤ | ∀ i, MvPolynomial.eval r (h i) = 0 }`.

3. **Algebraic presentation and complexity scope in Section 3.2 and Appendix A (`main.tex:333, 349-352, 437-445, 482, 566, 584`, `arXiv:2304.08718`):**
   - Expanding `(yz)^j w^s f(x, y, z)^i` and substituting `z w ↦ N₂` produces terms already divisible by `N₂^{min(s, i+j)}` over `ℤ`, giving the exact integer polynomials `gifpPolyG` matching Table 2 (`main.tex:396-405`); coprimality `gcd(N₂, 2 N₁) = 1` (`main.tex:347`) then preserves divisibility by `(2^{b₂ - b₁})^m p₁^t` upon exact cancellation (`gifpPolyG_eval_mod`).
   - In `main.tex:437-445`, raising the LLL + Howgrave-Graham inequality to the `(ω + 1 - i)`-th power omits the exponent on the `2` and `√ω` factors and writes `ω` for `ω + 1 - i` (at `i = 2`). Using the exact `(ω + 1 - k)`-th power (`GIFPDetBound`) for any fixed `k ≥ 1` (and in particular `k = 4` for the 4-variable system `(x, y, z, w)`) leaves the asymptotic condition `γ > 4α(1 - √α)` unchanged (`gifp_det_bound_asymptotic`).
   - Equation `main.tex:482` writes `p₂ + y₀ + z₀ 2^{(β₂+γ)n}` where `main.tex:480` gives `p₂ + x₀ + y₀ 2^{(β₂+γ)n}`; `recoverFactors` uses the formula matching `main.tex:480` (`recoverFactors_correct`).
   - Intermediate typographical slips in `main.tex:333` (`2^{β₁ n}` for `2^{β₂ n}`), `main.tex:566` (`j` for `i` in `e_X`), and `main.tex:584` (`(1/6) C(s+2, 3)` for `C(s+2, 3)`) are resolved immediately on the following lines of the source; all final closed forms are verified verbatim in `Exponents.lean`.
   - Because `CslibFrontier.Algorithms.LatticeReduction.LLL` formalizes exact rational LLL without a bit-level Turing-machine cost model, polynomial time is formalized via explicit complexity bounds: for fixed `(m, s, t)`, `gifp_lll_round_bound` proves that `lllLoop (3 / 4)` terminates in at most `C_lll * n + D_lll = O(n)` rounds, and `two_mul_length_candidateOffsets` proves that `solveGIFP` traverses `(n + 1)(n + 2) / 2 = O(n²)` offset pairs `(b₁, b₂)`.
