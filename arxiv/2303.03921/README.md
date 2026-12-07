# Approximate Degree Lower Bounds for Oracle Identification Problems

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Mark Bun and Nadezhda Voronova, *"Approximate degree lower bounds for oracle identification problems"* (`arXiv:2303.03921`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Overview

This formalization proves every compiled definition, claim, lemma, theorem, and corollary in `arXiv:2303.03921`, including self-contained unconditional proofs of every external theorem invoked in the paper:

- **Sherstov's Robust Polynomial Theorem (2012)** (`RobustPoly.lean`, `ChebyshevBounds.lean`): making any bounded low-degree multilinear function robust to coordinate-wise noise `‖Δ‖_∞ ≤ η`, both at constant noise `η = 1 / 6` and at small noise `η = 2 ^ (-s)`.
- **Beals et al. Polynomial Method (2001)** (`Defs.lean`, via `Cslib.Quantum.measureProb_run_mem_lowDegree`): bounding partial approximate degree by twice the quantum query complexity.
- **Feige–Raghavan–Peleg–Upfal Noisy Binary Search (1994)** (`NoisyBinarySearch.lean`, Claim `clm:comp-tree`): `O(log n)`-query algorithm under `1 / 4`-noisy comparisons succeeding with probability at least `11 / 12`.
- **Cleve–Iwama–Le Gall–Nishimura Reduction (2012)** (`HiddenString.lean`, Claim `clm:ahs-hs`): explicit self-synchronizing block encoding proving `adeg_ε(AHS) ≤ 2 * adeg_ε(HS)`.
- **Skiena–Sundaram Deterministic Reconstruction (1995)** (`UpperBounds.lean`, Appendix A `Theorem*`): explicit `(≤ 2n + 2)`-query decision tree reconstructing a hidden `n`-bit string from substring queries, plus the Appendix A unbounded-error randomized upper bounds.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2303_03921.Defs` | Partial approximate degree, quantum query bridge, `GoodBase`, `PUR`, `OS`, `HS`, `AHS` |
| `Papers.arxiv_2303_03921.ChebyshevBounds` | Discrete Chebyshev orthogonality and real/complex growth bounds |
| `Papers.arxiv_2303_03921.RobustPoly` | Sherstov's robust polynomial theorem (`η = 1 / 6` and `η = 2 ^ (-s)`) |
| `Papers.arxiv_2303_03921.ParityLowerBound` | General good-base combinatorial parity collision and degree lower bound |
| `Papers.arxiv_2303_03921.NoisyBinarySearch` | Feige–Raghavan–Peleg–Upfal noisy binary search walk and Claim `clm:comp-tree` |
| `Papers.arxiv_2303_03921.PackagedGoodBase` | Inner-product equality tests and Newman-style packaged good-base derandomization |
| `Papers.arxiv_2303_03921.OrderedSearch` | `clm:os-ub`, `clm:os2-ub`, `cor:os2-lb`, `thm:os2-lb`, and `cor:os-ue-lb` |
| `Papers.arxiv_2303_03921.AnchoredHiddenString` | `clm:ahs-ub`, `cor:ahs-lb`, and `thm:ahs-lb` |
| `Papers.arxiv_2303_03921.HiddenString` | `clm:ahs-hs`, `cor:hs-lb`, and `cor:hs-ue-lb` |
| `Papers.arxiv_2303_03921.UpperBounds` | Appendix A deterministic & unbounded-error upper bounds and non-vacuity witnesses |

## Coverage of Paper Results

All declarations live in `namespace Papers.arxiv_2303_03921`.

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Definition (partial approximate degree, `L434`) | `IsBoundedApproxPoly`, `partialApproxDegree`, `partialApproxDegreeStd` |
| Definition (`GT_i`, `L442`) | `greaterThan` |
| Definition (`OS_{2^n}`, `L446`) | `osVector`, `orderedSearchDomain`, `orderedSearch` |
| Section 3.2 (good base, `Y[R]`, `D[R]_r`, `PUR[R]_r`, `L450`) | `TemplateSet`, `GoodBase`, `GoodBase.oracle`, `GoodBase.oracleDomain`, `GoodBase.pur` |
| Claim `clm:os-ub` (`L485`) | `goodBaseOS`, `exists_goodBase_os_approx` |
| Claim `clm:os2-ub` (`L590`) | `goodBaseOSPlus`, `exists_goodBase_osPlus_approx` |
| Claim `clm:gen-comb` (`L607`) | `goodBase_xor_ne_allOnes_prob` |
| Theorem `thm:gen-lb` (`L653`) | `goodBase_pur_inapprox_prob` |
| Claim `clm:gen-lb-helper` (`L699`) | `goodBase_uncorrelated_prob`, `pur_inapprox_of_uncorrelated` |
| Corollary `cor:os2-lb` (`L732`) | `goodBaseOSPlus_pur_inapprox_prob` |
| Theorem `thm:os2-lb` & Intro Theorem* (`L244`, `L743`) | `orderedSearch_partialApproxDegree_lb`, `orderedSearch_partialApproxDegreeStd_lb` |
| Corollary `cor:os-ue-lb` (`L257`) | `orderedSearch_quantum_query_lb` |
| Definition (`χ_s`, `L789`) | `SubstrQuery`, `isSubstring` |
| Definition (`HS_N`, `L793`) | `hsVector`, `hiddenStringDomain`, `hiddenString` |
| Definition (`φ_{i, s}`, `L799`) | `AnchoredQuery`, `isAnchoredSubstring` |
| Definition (`AHS_N`, `L803`) | `ahsVector`, `anchoredHiddenStringDomain`, `anchoredHiddenString` |
| Claim `clm:ahs-ub` (`L811`) | `goodBaseAHS`, `exists_goodBase_ahs_approx` |
| Corollary `cor:ahs-lb` (`L899`) | `goodBaseAHS_pur_inapprox_prob` |
| Theorem `thm:ahs-lb` (`L910`) | `anchoredHiddenString_partialApproxDegree_lb`, `anchoredHiddenString_partialApproxDegreeStd_lb` |
| Claim `clm:ahs-hs` (`L938`) | `anchoredHiddenString_le_two_mul_hiddenString`, `anchoredHiddenString_le_two_mul_hiddenString_floor` |
| Corollary `cor:hs-lb` & Intro Theorem* (`L267`, `L944`) | `hiddenString_partialApproxDegree_lb`, `hiddenString_partialApproxDegreeStd_lb` |
| Corollary `cor:hs-ue-lb` (`L282`) | `hiddenString_quantum_query_lb` |
| Appendix A.1 (OS reconstruction & decision, `L992`) | `osDetTree_correct`, `osRandReconstruct_prob`, `orderedSearch_partialApproxDegree_ub` |
| Appendix A.2 Theorem* (Skiena–Sundaram, `L1011`) | `skiena_sundaram_hiddenString_reconstruct` |
| Appendix A.2 (HS reconstruction & decision, `L1024`) | `hsRandReconstruct_prob`, `hiddenString_partialApproxDegree_ub` |
| Appendix B Claim `clm:comp-tree` (`L1042`) | `exists_noisy_binary_search` |

## Source & Attribution

- **Title**: *Approximate degree lower bounds for oracle identification problems*
- **Author(s)**: Mark Bun, Nadezhda Voronova
- **Copyright**: Copyright © 2023 Mark Bun, Nadezhda Voronova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.03921 (`arXiv:2303.03921v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
