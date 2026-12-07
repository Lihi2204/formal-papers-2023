# Efficient Algorithms for Certifying Lower Bounds on the Discrepancy of Random Matrices

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.ITCS.2023.98`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Prayaag Venkat $\square$ へ술, *"Efficient Algorithms for Certifying Lower Bounds on the Discrepancy of Random Matrices"*, LIPIcs ITCS 2023 (`lipics-itcs-2023-98`), proving all main certification theorems (Theorems 1–4), the underlying polynomial-time LLL `GapSVP` decider (Theorem 5), the polynomial-time `NP`/`coNP` dual-basis lattice verifiers via Banaszczyk's transference theorem, the `2√n` approximate John ellipsoid transform, Algorithm 1, and Lemmas 8–10 unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Efficient Algorithms for Certifying Lower Bounds on the Discrepancy of Random Matrices*
- **Author(s)**: Prayaag Venkat
- **Copyright**: Copyright © Prayaag Venkat (retained under CC BY 4.0).
- **Source**: `lipics-itcs-2023-98`; DOI: https://doi.org/10.4230/LIPIcs.ITCS.2023.98; LIPIcs ITCS 2023
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers.lipics_itcs_2023_98.Defs` | Matrix discrepancy `disc(A)` (Eq. 1.1), perfect partitions, bit truncations, centrally symmetric polytopes `P_M` and `S_δ`, exact John transform (`TauCeti`), and explicit `2√n` Gram square-root transform. |
| `Papers.lipics_itcs_2023_98.Algorithm1` | Algorithm 1, Lemma 8 (correctness), geometric no-short-vector certification lemma, and exact `λ₁` isometry to `stackedLattice`. |
| `Papers.lipics_itcs_2023_98.AntiConcentration` | Lemma 10 (row anti-concentration), Lemma 9 (quantitative and asymptotic w.h.p. certification), standard Gaussian density/tail bounds, and `Unif([0, 1])` pushforward to `Fin (2 ^ b)`. |
| `Papers.lipics_itcs_2023_98.LLLBitBounds` | Cramer's-rule Gram–Schmidt denominator integrality and polynomial bit-size invariants for exact-rational LLL reduction. |
| `Papers.lipics_itcs_2023_98.PolyTimeLLL` | Executable multi-tape Turing machine polynomial-time LLL (`lllIntTable`), uniform denominator clearing (`scaleRatTable`), and deterministic `GapSVP` deciders (`lllGapSVPIntDecider`, `lllGapSVPDecider`). |
| `Papers.lipics_itcs_2023_98.PolyTimeLLLSpec` | Exact correctness of `lllIntTable` and Theorem 5 (`GapSVP_{2^{k/2}}` in deterministic polynomial time). |
| `Papers.lipics_itcs_2023_98.BanaszczykTransference` | Banaszczyk's transference theorem `λ₁(L) · λₙ(L*) ≤ 2 n` and subspace dual basis existence for `k`-dimensional lattices in `ℝ^d`. |
| `Papers.lipics_itcs_2023_98.LatticeCoNP` | Multi-tape polynomial-time `NP` and `coNP` verifiers (`shortVectorVerifierInt/Rat`, `dualBasisVerifierInt/Rat`) and universal soundness. |
| `Papers.lipics_itcs_2023_98.LatticeCoNPComplete` | Completeness with explicit degree-4 polynomial binary-certificate length (`dualCertPoly`) for `dualBasisVerifierInt` whenever `2 k r < λ₁(L)`. |
| `Papers.lipics_itcs_2023_98.StackedBridge` | Integer-scaled stacked lattice basis (`stackedIntBasisTable`, `stackedIntBasisVec`), exact `λ₁` scaling, master soundness/completeness lemmas, and asymptotic parameter inequalities. |
| `Papers.lipics_itcs_2023_98.MainTheorems` | Theorems 1–4 (multi-tape polynomial-time complexity, universal soundness, and w.h.p. certification) and concrete non-degenerate `n = 2` non-vacuity witnesses. |

## Theorem Map

| Source item (`paper.md`) | Lean declaration(s) in `Papers.lipics_itcs_2023_98` |
| :--- | :--- |
| Eq. (1.1) `disc(A)` (`paper.md:24`) | `matrixDiscrepancy`, `matrixDiscrepancy_nonneg`, `matrixDiscrepancy_sub_le_of_entry_dist` |
| Integer partitioning equivalence (`paper.md:65–68`) | `HasPerfectPartition`, `hasPerfectPartition_iff_discrepancy_le`, `not_hasPerfectPartition_iff_discrepancy_gt` |
| Theorem 1 (`paper.md:46`, `paper.md:220–228`) | `gaussianDetCertifier`, `gaussianDetCertifier_computableInPolyTime`, `gaussianDetCertifier_sound`, `gaussianDetCertifier_strict_sound`, `theorem1_gaussian_det_certification` |
| Theorem 2 (`paper.md:58`, `paper.md:218`) | `gaussianNondetVerifier`, `gaussianNondetVerifier_computableInPolyTime`, `gaussianNondetVerifier_sound`, `gaussianNondetVerifier_sound_exp`, `theorem2_gaussian_nondet_certification` |
| Theorem 3 (`paper.md:70`, `paper.md:230–236`) | `intPartDetCertifier`, `intPartDetCertifier_computableInPolyTime`, `intPartDetCertifier_sound`, `theorem3_intPart_det_certification` |
| Theorem 4 (`paper.md:71`, `paper.md:218`) | `intPartNondetVerifier`, `intPartNondetVerifier_computableInPolyTime`, `intPartNondetVerifier_sound`, `theorem4_intPart_nondet_certification` |
| Theorem 5 (`paper.md:118`, LLL) | `lllGapSVPDecider`, `lllGapSVPDecider_computableInPolyTime`, `theorem5_lll_gapSVP`, `theorem5_lll_gapSVP_int` |
| Theorem 6 subroutine (`paper.md:119`, `GapSVP ∈ NP ∩ coNP`) | `banaszczyk_transference`, `dualBasisVerifierInt_computableInPolyTime`, `dualBasisVerifierInt_sound`, `dualBasisVerifierInt_complete`, `shortVectorVerifierInt_computableInPolyTime`, `shortVectorVerifierInt_sound` |
| Theorem 7 / Eq. (2.1) (`paper.md:126–137`) | `exists_johnTransform_symmPolytope`, `gramSqrtTransform`, `isApproxJohnTransform_gramSqrtTransform` |
| Algorithm 1 & Lemma 8 (`paper.md:143–154`) | `certifyAlg1`, `disc_gt_of_certifyAlg1_eq_delta`, `certifyAlg1_le_disc`, `certifyAlg1_eq_delta_of_no_short_int` |
| Lemma 9 (`paper.md:158–164`) | `lemma9_quantitative`, `lemma9_whp` |
| Lemma 10 (`paper.md:168–172`) | `lemma10_row_anticoncentration` |
| Non-vacuity witnesses | `witness_intPart_nonvacuous`, `witness_gaussian_nonvacuous` |

## Formalization Scope & Implementation Notes

- **Unconditional multi-tape polynomial-time complexity**: Every algorithmic complexity claim in Theorems 1–5 and the `NP`/`coNP` verifiers is formalized as an explicit `Turing.MultiTapeTM.ComputableInPolyTime` theorem built on `Cslib` and `CslibFrontier` multi-tape Turing machines, with polynomial binary-certificate lengths verified in `dualBasisVerifierInt_complete`, `theorem2_gaussian_nondet_certification`, and `theorem4_intPart_nondet_certification`.
- **Direct Gram square-root transform (Eq. 2.1)**: For `S_δ = {x : ‖M x‖_∞ ≤ 1}` with `m ≤ n` rows in `A` (`m + n ≤ 2n` inequalities total), `T = (Mᵀ M)^{1/2}` (`gramSqrtTransform`) satisfies `B(0, 1) ⊆ T(S_δ) ⊆ B(0, 2√n)` directly and preserves `‖T x‖₂ = ‖M x‖₂`, yielding an exact `λ₁` isometry (`minimum_transformedLattice_gramSqrt_eq`) to the integer-scaled stacked lattice without rational rounding error in `T`. Exact John's theorem `B(0, 1) ⊆ T(P_M) ⊆ B(0, √n)` is also proved via `TauCeti` (`exists_johnTransform_symmPolytope`).
- **Dual-basis `coNP` verifier via Banaszczyk transference**: To prove Theorems 2 and 4 unconditionally under standard Lean axioms without introducing external axioms for Aharonov–Regev's `GapSVP_{c√k}` smoothing verifier (Theorem 6), we prove Banaszczyk's transference theorem `λ₁(L) · λₙ(L*) ≤ 2 n` (`banaszczyk_transference`) and construct a polynomial-time verifiable dual-basis `coNP` verifier for `GapSVP_{2k}` (`dualBasisVerifierInt`). Because `log(2 n √n) = Θ(log n)`, this achieves the exact asymptotic guarantees `disc(A) ≥ exp(-O(n log n / m))` in Theorem 2 (explicit constant `38`) and `b ≥ O(n log n)` in Theorem 4 (`12 n (⌊log₂ n⌋ + 2)`).
- **Fixed-point truncation and Lemma 9 union bound**: In Theorems 1 and 2, fixed-point floor truncation `truncFixed b x = ⌊2^b x⌋ / 2^b` satisfies `|x - truncFixed b x| < 2^{-b}` globally, giving unconditional soundness `ALG(Ā) ≤ disc(A)` for every real matrix `A` without a separate magnitude cutoff. In Lemma 9 (`lemma9_quantitative`), the exact integer box cardinality `(2 ⌊2 α √n⌋ + 1)^n ≤ (4 α √n + 1)^n` is handled across the two regimes `2 m ≤ n` and `n < 2 m` while keeping the paper's exact conditions (1)–(3) unchanged.
