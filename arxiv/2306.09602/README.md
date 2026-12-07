# Existence and Construction of a Gröbner Basis for a Polynomial Ideal

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Deepak Kapur and Paliath Narendran, *"Existence and Construction of a
Gröbner Basis for a Polynomial Ideal"* (`arXiv:2306.09602v1`).

## Source & Attribution

- **Title**: *Existence and Construction of a Gröbner Basis for a Polynomial Ideal*
- **Author(s)**: Deepak Kapur, Paliath Narendran
- **Copyright**: Copyright © 2023 Deepak Kapur, Paliath Narendran (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.09602 (`arXiv:2306.09602v1`); arXiv math.AC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, lemmas, and theorems in Sections 2–7 of
`arXiv:2306.09602v1` over multivariate polynomial rings `MvPolynomial σ R` equipped with an
arbitrary `MonomialOrder σ` and an axiomatic well-founded `ReductionSystem R` on the base
commutative ring `R`.

- **Scope note**: Section 6's critical-pair completion loop is formalized relationally via
  one-step completion transitions (`IsCompletionStep`), proved to exist for any initial basis
  (`exists_completion_sequence`), and shown to terminate unconditionally over Noetherian rings in
  finitely many variables (`completion_terminates` and `completion_terminates_strong`).

## Formalization Notes

1. **Coset-uniqueness in strong Gröbner bases (`main.tex:97`, `arXiv:2306.09602v1`)**:
   Section 2 defines a strong Gröbner basis of an ideal $I$ over $R$ literally as a basis $B$ of
   $I$ such that every element in $R$ has a unique normal form using $B$. Without the standard
   congruence-class invariance condition ($a - c \in I \implies \mathrm{NF}_B(a) = \mathrm{NF}_B(c)$,
   Church–Rosser modulo $I$ as in Buchberger [4] and Kandri-Rody–Kapur [5]), Theorem 5.3 does not
   hold in general: `Papers.arxiv_2306_09602.counterexample_literalStrongGB_fails_theorem53`
   exhibits $R = \mathbb{F}_2[\varepsilon]/(\varepsilon^2)$ under divisibility reduction and
   $I = (\varepsilon, x + 1) \subseteq R[x]$, where every ideal of $R$ admits a basis with unique
   elementwise normal forms, yet $\varepsilon x + 1$ reduces to two distinct normal forms $1$ and
   $1 + \varepsilon$ under the constructed basis of Section 5. Including coset-uniqueness in
   `ReductionSystem.IsStrongGroebnerBasis` (and `IsStrongPolyGroebnerBasis`) yields Theorems 5.3,
   5.4, and 6.2 in full generality.

2. **Single-element / valuation-compatible reduction for pairwise sufficiency over PIDs
   (`main.tex:209`, `arXiv:2306.09602v1`)**:
   Section 7 states that over a PID $R$, if G-polynomials and M-polynomials from every pair of
   polynomials in $B$ reduce to $0$ using $B$, then all multi-subset G-polynomials and
   M-polynomials also reduce to $0$. When arbitrary multi-element reduction rules ($k \ge 2$ in
   Section 2(ii)) are permitted on a PID, pairwise reduction does not control three-element gcds:
   `Papers.arxiv_2306_09602.counterexample_pid_pairwise_multiElement` constructs a valid
   `ReductionSystem ℤ` satisfying Section 2(i)–(iii) and $B = \{6x, 10x, 15x\} \subseteq \mathbb{Z}[x]$
   whose pairwise G- and M-polynomials all reduce to $0$, yet $x \in (B)$ is in normal form. Under
   the sharp valuation-compatibility hypothesis `IsValuationCompatible` (satisfied by divisibility
   reduction on any PID, Euclidean reduction on `ℤ` and `k[X]`, and `fieldReductionSystem k`),
   `Papers.arxiv_2306_09602.pid_weakPolyGroebnerBasis_of_pairwise` and
   `Papers.arxiv_2306_09602.allSubsets_criticalPairs_of_pairwise` establish the full pairwise
   sufficiency theorem.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Formalized Results |
| --- | --- | --- |
| §2 Assumptions about $R$ | [`ReductionRing.lean`](Papers/arxiv_2306_09602/ReductionRing.lean) | `ReductionSystem`, `IsWeakGroebnerBasis`, `IsStrongGroebnerBasis`, `WeakGroebnerOracle`, `StrongGroebnerOracle`, field, divisibility, `ℤ` Euclidean, and `k[X]` strong Euclidean systems |
| §3 Preliminaries | [`PolyReduction.lean`](Papers/arxiv_2306_09602/PolyReduction.lean) | `hd`, `ht`, `hc`, `rest`, `polyRedOne`, `polyRedFinset`, `wellFounded_polyRed`, `IsWeakPolyGroebnerBasis`, `IsStrongPolyGroebnerBasis`, `minMon`, `minTerm`, `finite_minTerm` |
| §4 Monomials and Coefficients | [`MonomialCoeffs.lean`](Papers/arxiv_2306_09602/MonomialCoeffs.lean) | `headMonomialSet`, `coeffIdeal` ($C(t, I)$), monotonicity, Lemmas 4.1–4.4 (`biUnion_groebner_isWeakGroebnerBasis` proved from Lemma 4.1) |
| §5 Existence of a Gröbner Basis | [`Existence.lean`](Papers/arxiv_2306_09602/Existence.lean) | `constructedGB`, Theorems 5.1–5.4 (`existsUnique_canonicalSection5GB`), `counterexample_literalStrongGB_fails_theorem53` |
| §6.1 Critical Pairs | [`CriticalPairs.lean`](Papers/arxiv_2306_09602/CriticalPairs.lean) | `lcmTerm`, `cofactorTerm`, `IsGPoly`, `HasGPolyRedStarZero`, `headCoeffSyzygySubmodule`, `IsMPoly`, Theorems 6.1–6.2 |
| §6 Completion & Uniqueness | [`Completion.lean`](Papers/arxiv_2306_09602/Completion.lean) | `unique_canonicalSection5GB_of_criticalPairs`, `IsCompletionStep`, unconditional `completion_terminates`, `exists_completion_sequence`, `completion_witness_int_2x_3x` |
| §7 PID Syzygies & GCD Bases | [`PIDSyzygies.lean`](Papers/arxiv_2306_09602/PIDSyzygies.lean) | `pairSyzygySubmodule`, `pid_pair_syzygy_span`, `indexedPairSyzGen`, `pid_finite_syzygy_span_pairwise`, `pairSyzVec`, `span_pairSyzGen_eq_headCoeffSyzygySubmodule`, `pid_singleton_gcd_weakGroebnerBasis`, `pidGcdOracle` |
| §7 Pairwise Specializations | [`Specializations.lean`](Papers/arxiv_2306_09602/Specializations.lean) | `HasPairGPolyRedStarZero`, `pairMPoly`, `IsPairMPoly`, `IsValuationCompatible`, `pid_weakPolyGroebnerBasis_of_pairwise`, `allSubsets_criticalPairs_of_pairwise`, `pid_divisibility_weakPolyGroebnerBasis_of_pairwise`, `int_euclidean_weakPolyGroebnerBasis_of_pairwise`, `poly_euclidean_strongPolyGroebnerBasis_of_pairwise`, `field_strongPolyGroebnerBasis_of_pairwise_mPoly`, `field_strongPolyGroebnerBasis_of_pairwise_sPoly` |
| §7 Zacharias & Witnesses | [`Zacharias.lean`](Papers/arxiv_2306_09602/Zacharias.lean) | `multiElementIntReductionSystem`, `counterexample_pid_pairwise_multiElement`, `idealMembershipReductionSystem`, `identityWeakGroebnerOracle`, `gPoly_redStar_zero_of_mPoly_redStar_zero`, `zacharias_trinks_schaller_weakPolyGroebnerBasis`, concrete witnesses over `ℤ[x, y]`, `ℚ[z][x, y]`, and `ℚ[x, y]` |
