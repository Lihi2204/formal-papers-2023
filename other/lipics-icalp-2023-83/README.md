# Searching for Regularity in Bounded Functions (`lipics-icalp-2023-83`)

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.ICALP.2023.83`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Searching for Regularity in Bounded Functions* (LIPIcs ICALP 2023; full
version `arXiv:2207.13312`). All definitions and theorems are proved unconditionally under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`,
custom axioms, or megatheorems.

## Source & Attribution

- **Title**: *Searching for Regularity in Bounded Functions*
- **Author(s)**: Siddharth Iyer, Michael Whitmeyer
- **Copyright**: Copyright © Siddharth Iyer and Michael Whitmeyer (retained under CC BY 4.0).
- **Source**: `lipics-icalp-2023-83`; DOI: https://doi.org/10.4230/LIPIcs.ICALP.2023.83; LIPIcs ICALP 2023
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper studies Fourier-analytic `δ`-regularity on affine subspaces `U ⊆ 𝔽₂ⁿ` for bounded
functions `f : 𝔽₂ⁿ → [-1, 1]` of Fourier degree at most `d`, bounding the minimum regularity
codimension `r(f, δ)` from above and below, and deriving consequences for parity kill numbers,
constant affine subspaces, and affine dispersers.

- **Upper bound (Theorem 1)**: Every `f : 𝔽₂ⁿ → [-1, 1]` of degree at most `d ≥ 1` satisfies
  `r(f, δ) ≤ n - Ω(n^{1 / d!} / (log(n / δ))^2)`, proved via iterative linear basis changes and
  coordinate restrictions reducing degree-`d` Fourier coefficients (`lemma19_fourier_small`,
  `theorem1_inductive`, `theorem1_regularityCodim`).
- **Applications (Claim 22, Lemma 23, Corollary 2)**: Bounded `G`-granular degree-`d` functions
  have `G / 2^d`-granular Fourier coefficients, hence become constant on an affine subspace of
  dimension `⌊theorem1LowerBound d n (G / 2^(d + 1))⌋`; in particular, low-degree Boolean
  functions cannot be affine dispersers above this dimension threshold.
- **Regularity partitions (Propositions 3, 4, 5)**: Unconditional bounds `r(f, δ) ≤ 1 / δ`,
  greedy `𝔽₂ⁿ` affine regularity partitions of size at most `O(n / δ^2)`, and Green's `𝔽₂ⁿ`
  regularity lemma with tower-type codimension bound.
- **Lower bounds (Section 5)**: Non-explicit bounded and Boolean lower bounds for degree `1` and
  degree `d ≥ 3` (`lemma26_degreeOne_lower`, `lemma27_degree_d_lower`,
  `prop28_bounded_to_boolean`, `lemma29_boolean_lower`, `cor30_boolean_explicit_deg`), explicit
  power lower bound via iterated 4-bit gadget `g4Pow` (`lemma31_explicit_power`), and the
  `Ω(√n)` lower bound for odd-length Majority (`lemma32_majority_lower`).

## Modules & Main Results

- [`Umbrella.lean`](Papers/lipics_icalp_2023_83/Umbrella.lean): top-level umbrella module
  re-exporting all submodules under `namespace Papers.lipics_icalp_2023_83`.
- [`Defs.lean`](Papers/lipics_icalp_2023_83/Defs.lean): vector-indexed Boolean Fourier analysis (`vecSupport`, `ofFinset`,
  `vecChi`, `vecFourierCoeff`), coordinate subspaces (`coordSubspace`), coordinate restrictions
  (`coordRestrict`), Fact 9 (`disjoint_cosets_of_disjoint`), Fact 10
  (`vecFourierCoeff_coordRestrict`), and Definition 21 (`IsGranular`).
- [`Probability.lean`](Papers/lipics_icalp_2023_83/Probability.lean): probability preliminaries using `Cslib.Probability.PMF.pi`
  and `Cslib.Probability.StatisticalDistance` — Fact 6 (`hoeffding_ineq` and
  `fact6_literal_counterexample`) and Definition 7 (`statDist_eq_half_l1`,
  `abs_finset_prob_sub_le_dist`, `exists_finset_prob_sub_eq_dist`).
- [`SubspaceFourier.lean`](Papers/lipics_icalp_2023_83/SubspaceFourier.lean): Section 2.1 and Appendix A.1 —
  `subspaceFourierCoeff`, Fact 12 (`subspaceFourierCoeff_eq_signVal_mul_expect`), Proposition 13
  (`subspaceFourierCoeff_eq_sum_coset`), Corollary 33 (`subspaceFourierCoeff_hyperplane_zero`),
  Definition 11 (`IsSubspaceRegular`), `regularityCodim`, `parityKillNumber`,
  `minCertComplexity`, `not_isAffineDisperser_of_parityKillNumber_le`, `linearAdjoint`, Fact 18
  (`vecFourierCoeff_comp_linearEquiv_symm`), Proposition 15
  (`isCompl_image_adjoint_orthogonal`), Proposition 16 (`subspaceFourierCoeff_map`), and
  Corollary 17 (`exists_affineSubspace_regular_iff_coordRestrict`).
- [`RegularityPartitions.lean`](Papers/lipics_icalp_2023_83/RegularityPartitions.lean): Proposition 5 (`regularityCodim_le_inv`),
  Proposition 4 (`exists_affinePartition_regular`), and Proposition 3 (`green_regularity_lemma`).
- [`UpperBound.lean`](Papers/lipics_icalp_2023_83/UpperBound.lean): Claim 20 (`claim20_pigeonhole`) and Lemma 19
  (`lemma19_fourier_small` and `lemma19_literal_counterexample`).
- [`Theorem1.lean`](Papers/lipics_icalp_2023_83/Theorem1.lean): explicit exponent recurrence `coeffC` (`coeffC_lt_two`),
  constant `regConst = 64 * Real.exp 1`, `theorem1_inductive`, and `theorem1_regularityCodim`.
- [`Applications.lean`](Papers/lipics_icalp_2023_83/Applications.lean): Claim 22 (`claim22_granular_fourier`), Lemma 23
  (`lemma23_granular_parityKillNumber`), Corollary 2 (`cor2_parityKillNumber`,
  `cor2_constant_subspace`, `cor2_bool_not_isAffineDisperser`), and
  `cor2_even_granularity_counterexample`.
- [`LowerBounds.lean`](Papers/lipics_icalp_2023_83/LowerBounds.lean): Observation 25 (`obs25_weightOne_cosets`,
  `obs25_nonzero_weightOne`), Lemma 26 (`lemma26_degreeOne_lower`), and Lemma 27
  (`lemma27_degree_d_lower`).
- [`BooleanLowerBounds.lean`](Papers/lipics_icalp_2023_83/BooleanLowerBounds.lean): Proposition 28
  (`prop28_bounded_to_boolean`), Lemma 29 (`lemma29_boolean_lower`), and Corollary 30
  (`cor30_boolean_explicit_deg`).
- [`ExplicitLowerBounds.lean`](Papers/lipics_icalp_2023_83/ExplicitLowerBounds.lean): 4-bit gadget `g4` and iterated power
  `g4Pow`, parity-kill and certificate-complexity composition bounds
  (`parityKillNumber_g4BlockMap`, `minCertComplexity_g4BlockMap`, `parityKillNumber_g4Pow`), and
  Lemma 31 (`lemma31_explicit_power`).
- [`MajorityLowerBounds.lean`](Papers/lipics_icalp_2023_83/MajorityLowerBounds.lean): Lemma 32 (`lemma32_majority_lower`),
  showing `r(signVal ∘ majority (2 * m + 1), δ) ≥ (1 / 23) * √n` for `m ≥ 4096` and
  `δ ≤ 1 / (3 * √n)`.

## Upstream Reuse

The formalization builds directly on upstream `Cslib`, `CslibFrontier`, and `Mathlib` abstractions:
- `Cslib.BitString`, `CslibFrontier.Foundations.Data.BitString.Weight`,
  `CslibFrontier.Foundations.Data.BitString.ZModSpace`,
  `CslibFrontier.Foundations.Data.BitString.AffineSubspace`,
  `CslibFrontier.Foundations.Data.BitString.Threshold` (`majority`)
- `CslibFrontier.Foundations.BooleanAnalysis.Fourier`, `Degree`, `FourierRestriction`,
  `LowDegreeGranularity`, `MajorityFourier`
- `CslibFrontier.Foundations.Combinatorics.AffineDisperser.Basic` (`IsAffineDisperser`)
- `Cslib.Probability.StatisticalDistance`, `CslibFrontier.Probability.Product`,
  `CslibFrontier.Probability.Concentration`

## Formalization Notes

1. **Fact 6 (Hoeffding inequality denominator)**: In the source paper, Fact 6 prints `|b - a|`
   rather than `(b - a)^2` in the denominator inside the exponent. As witnessed by
   `Papers.lipics_icalp_2023_83.fact6_literal_counterexample` (`n = 1`, `X₁ ~ Uniform({0, 10})`,
   `t = 5`), the literal un-squared denominator is false (`1 > 2 exp(-5)`). The formalized theorem
   `Papers.lipics_icalp_2023_83.hoeffding_ineq` uses `(b - a)^2` and states independence
   explicitly via `Cslib.Probability.PMF.pi`.
2. **Lemma 19 (Subset size constant and `d ≤ n` guard)**: The literal bound stated in Lemma 19
   without an adjusted constant or floor guard fails for small `n` and `d`, as shown by
   `Papers.lipics_icalp_2023_83.lemma19_literal_counterexample` (`n = 2`, `d = 1`, `τ = 1/10`,
   `f(x) = 0.6 (-1)^{x₀} + 0.3 (-1)^{x₁}`), where reducing below `2` coordinates leaves a weight-`1`
   coefficient of magnitude at least `3 / 10`. The repaired statement
   `Papers.lipics_icalp_2023_83.lemma19_fourier_small` establishes the bound with explicit factor
   `d / (8 * Real.exp 1)` and hypothesis `d ≤ n`.
3. **Claim 20 (Integrality adjustment and `1 ≤ d` guard)**: `Papers.lipics_icalp_2023_83.claim20_pigeonhole`
   generalizes the subset parameter to `K ⊆ J` and makes the `1 ≤ d` guard explicit so `d - 1`
   is well-behaved. In place of the unrounded `C(k, d - 1) * log₂(5 / τ)` in the paper, it uses
   `Nat.floor (C(#K, d - 1) * log₂(5 / τ)) + 2` to guarantee strictly enough even-cardinality
   subsets for the pigeonhole step.
4. **Theorem 1 (Explicit constants and exponent recurrence)**: `Papers.lipics_icalp_2023_83.coeffC`
   formalizes the recurrence `C₀ = 0`, `C_d = C_{d-1} + 1 / d!` (`coeffC_lt_two` proves `C_d < 2`),
   and `Papers.lipics_icalp_2023_83.theorem1_regularityCodim` uses explicit constant
   `regConst = 64 * Real.exp 1`, matching `n - Ω(n^{1 / d!} / (log(n / δ))^2)`.
5. **Corollary 2 (Granularity of `1 - 2 f(x) / C` for odd `C`)**: The proof of Corollary 2 asserts
   that `h(x) = 1 - 2 f(x) / C` is `(2 / C)`-granular for `f : 𝔽₂ⁿ → {0, ..., C}`. When `C` is odd
   this fails (`Papers.lipics_icalp_2023_83.cor2_even_granularity_counterexample` exhibits `C = 1`
   and `f ≡ 0`, where `h(0) = 1` is not a multiple of `2`). Its sharp granularity is `1 / C`,
   which yields all three conclusions unconditionally (`cor2_parityKillNumber`,
   `cor2_constant_subspace`, `cor2_bool_not_isAffineDisperser`).
6. **Proposition 28 (Non-empty domain assumption)**: `Papers.lipics_icalp_2023_83.prop28_bounded_to_boolean`
   requires `1 ≤ n` (made explicit in the theorem signature) to exclude the degenerate `n = 0`
   singleton domain, where `4 n² / τ² = 0 ≤ 1` fails for `τ < 1` (since `|U| = 1 ≥ 0` holds
   while `|f(0) - signVal(g(0))|` can be `1 > τ`).
7. **Lemma 32 (Explicit threshold on odd `n` and constant `1 / 23`)**:
   `Papers.lipics_icalp_2023_83.lemma32_majority_lower` makes the asymptotic threshold explicit
   for odd `n = 2 * m + 1` with `4096 ≤ m` (`n ≥ 8193`) and `δ ≤ 1 / (3 * √n)`, proving
   `(1 / 23) * √n ≤ regularityCodim (fun x => signVal (majority n x)) δ`.
