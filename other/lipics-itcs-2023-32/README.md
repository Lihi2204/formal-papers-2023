# Certificate Games (`lipics-itcs-2023-32`)

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.ITCS.2023.32`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Certificate Games* (LIPIcs ITCS 2023,
DOI `10.4230/LIPIcs.ITCS.2023.32`). All definitions and theorems are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s
and zero custom or megatheorem axioms.

## Source & Attribution

- **Title**: *Certificate Games*
- **Author(s)**: Sourav Chakraborty, Anna Gál, Sophie Laplante, Rajat Mittal, Anupa Sunny
- **Copyright**: Copyright © Sourav Chakraborty, Anna Gál, Sophie Laplante, Rajat Mittal, Anupa Sunny (retained under CC BY 4.0).
- **Source**: `lipics-itcs-2023-32`; DOI: https://doi.org/10.4230/LIPIcs.ITCS.2023.32; LIPIcs ITCS 2023
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/lipics_itcs_2023_32/Umbrella.lean` — Umbrella re-export of all 8 submodules, plus the
  compiling witness `sharedCoin_threeTree_success_eq_one_third` and private non-vacuity checks.
- `Papers/lipics_itcs_2023_32/Defs.lean` — Partial Boolean functions (`PartialBooleanFunction`),
  private-coin (`CG`), public-coin (`CG^pub`), quantum (`CG^*`), and non-signaling (`CG^ns`)
  certificate games, and the affine non-signaling characterization (Proposition 3).
- `Papers/lipics_itcs_2023_32/Duality.lean` — Game-value hierarchy
  `1 ≤ CG^ns ≤ CG^* ≤ CG^pub ≤ CG` (Proposition 9) and LP dual minimax characterizations of
  `ω^pub` and `ω^ns` (Propositions 7 and 8).
- `Papers/lipics_itcs_2023_32/Measures.lean` — Query-complexity measures (`MM`, `C`, `FC`,
  `EC`, `CMM`, `R_ε`, `RS`) and their structural inequalities.
- `Papers/lipics_itcs_2023_32/UpperBounds.lean` — Public-coin upper bounds in terms of `C`,
  `EC`, `R_{1/3}`, and `RS`, plus the common-intersection hashing lemma (Theorems 17–19,
  Proposition 20, Lemma 32).
- `Papers/lipics_itcs_2023_32/PrivateAndLowerBounds.lean` — Private-coin weight formulation
  (Proposition 21), lower bounds `FC ≤ CMM ≤ CG^ns` (Theorems 23 and 25), private-coin
  characterizations (Theorem 22), and polynomial relations (Proposition 14, Corollaries 26–27).
- `Papers/lipics_itcs_2023_32/SingleBit.lean` — Single-bit certificate games, spectral
  sensitivity characterization `λ = MM₁` (Theorem 33), `s = FC₁ = EC₁` (Proposition 37), and
  `CG₁^pub = Θ(s)`, `CG₁ = λ²` (Theorem 38).
- `Papers/lipics_itcs_2023_32/Separations.lean` — Exact and asymptotic bounds for `OR_k` and
  `Tribes_{k,k}` (Theorem 16, Corollary 28) and the Gilbert–Varshamov code separation between
  `CG` and `C⁰ · C¹` (Corollary 29).
- `Papers/lipics_itcs_2023_32/ApInd.lean` — Approximate Index (`ApInd_k`, Definition 30) and
  the `CG^pub(ApInd_k) = O(log k)` upper bound via Hamming-ball intersection and
  Bernoulli-subset hashing (Theorem 31).

## Formalized Results

All declarations live in `namespace Papers.lipics_itcs_2023_32`.

| Paper item | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Definition 2 (Non-signaling correlation) | `IsNonSignaling` | `Defs.lean` |
| Proposition 3 (Affine characterization of NS) | `affineCorr`, `isNonSignaling_iff_exists_affine` | `Defs.lean` |
| Definition 4 (Private-coin CG) | `IsPrivateStrategy`, `privateWinProb`, `privateCG` | `Defs.lean` |
| Definition 5 (Public-coin CG) | `IsPublicStrategy`, `publicWinProb`, `publicCG` | `Defs.lean` |
| Section 2.2 (Quantum CG) | `quantumPairWin`, `quantumWinProb`, `quantumCG` | `Defs.lean` |
| Definition 6 (Non-signaling CG) | `IsNonSignalingAffine`, `nonSignalingWinProb`, `nonSignalingCG` | `Defs.lean` |
| Proposition 7 (LP dual of `ω^pub`) | `IsPublicDual`, `publicWinProb_eq_dual` | `Duality.lean` |
| Proposition 8 (LP dual of `ω^ns`) | `IsNonSignalingDual`, `nonSignalingWinProb_eq_dual` | `Duality.lean` |
| Proposition 9 (CG hierarchy) | `cg_hierarchy`, `nonSignalingCG_le_publicCG`, `publicCG_le_privateCG`, `one_le_nonSignalingCG` | `Duality.lean` |
| Definition 10 (Minimax adversary `MM`) | `minimaxAdversaryVal`, `minimaxAdversary` | `Measures.lean` |
| Definition 11 (Certificate complexity `C`) | `certificateComplexity`, `certificateComplexityZero`, `certificateComplexityOne` | `Measures.lean` |
| Definition 12 (Fractional certificate `FC`) | `fractionalCertificateAt`, `fractionalCertificate`, `fractionalCertificate_eq_ratio` | `Measures.lean` |
| Definition 13 (Expectational certificate `EC`) | `IsExpectationalCert`, `expectationalCertificate` | `Measures.lean` |
| Proposition 14 (Measure relations) | `proposition_14_chain`, `sensitivity_le_fractionalCertificate`, `fractionalCertificate_le_expectationalCertificate`, `expectationalCertificate_le_certificateComplexity`, `expectationalCertificate_le_two_mul_fc_mul_sqrt_sensitivity`, `certificateComplexity_le_zeroErrorComplexity` | `Measures.lean`, `PrivateAndLowerBounds.lean` |
| Definition 15 (`OR_k` and `Tribes_{k,k}`) | `orFn`, `tribesFn` | `Separations.lean` |
| Theorem 16 (`CG^pub` of `OR_k` and `Tribes`) | `orFn_cg_values`, `tribesFn_publicCG_le`, `tribesFn_cg_bounds` | `Separations.lean` |
| Theorem 17 (`CG^pub ≤ e² · C`) | `publicCG_le_exp_sq_mul_certificateComplexity` | `UpperBounds.lean` |
| Theorem 18 (`CG^pub ≤ 8 · EC`) | `publicCG_le_eight_mul_expectationalCertificate` | `UpperBounds.lean` |
| Theorem 19 (`CG^pub ≤ 3 · R_{1/3}`) | `publicCG_le_three_mul_partialRandomizedComplexity`, `publicCG_le_three_mul_randomizedComplexity` | `UpperBounds.lean` |
| Proposition 20 (`CG^pub ≤ (9/2) · RS`) | `sabotageComplexity`, `publicCG_le_nine_halves_mul_sabotageComplexity` | `Measures.lean`, `UpperBounds.lean` |
| Proposition 21 (Weight formulation of `CG`) | `IsPrivateWeights`, `privateCG_eq_weight_formulation`, `privateCG_le_sq_of_weights` | `PrivateAndLowerBounds.lean` |
| Theorem 22 (Private-coin bounds) | `minimaxAdversary_sq_le_privateCG`, `privateCG_le_expectationalCertificate_sq`, `zeroErrorComplexity_le_privateCG`, `privateCG_le_four_mul_publicCG_sq_mul_sensitivity`, `privateCG_le_certZero_mul_certOne` | `PrivateAndLowerBounds.lean` |
| Theorem 23 (`FC ≤ CG^ns`) | `fractionalCertificate_le_nonSignalingCG` | `PrivateAndLowerBounds.lean` |
| Definition 24 (Classical adversary `CMM`) | `classicalAdversaryVal`, `classicalAdversary` | `Measures.lean` |
| Theorem 25 (`CMM ≤ CG^ns`) | `classicalAdversary_le_nonSignalingCG`, `fractionalCertificate_le_classicalAdversary` | `PrivateAndLowerBounds.lean` |
| Corollary 26 (`CG^pub ≤ 16 · (CG^ns)^{3/2}`) | `publicCG_le_sixteen_mul_nonSignalingCG_rpow` | `PrivateAndLowerBounds.lean` |
| Corollary 27 (`CG ≤ 4 · (CG^ns)³`) | `privateCG_le_four_mul_nonSignalingCG_cube` | `PrivateAndLowerBounds.lean` |
| Corollary 28 (`OR_k` and `Tribes` separation) | `orFn_cg_values`, `tribesFn_cg_bounds` | `Separations.lean` |
| Corollary 29 (`CG = O((C⁰ · C¹)^{2/3})` gap) | `exists_cert_product_vs_privateCG_gap` | `Separations.lean` |
| Definition 30 (Approximate Index `ApInd_k`) | `apInd`, `isNonconstant_apInd` | `ApInd.lean` |
| Theorem 31 (`CG^pub(ApInd_k) = O(log k)`) | `apInd_publicCG_le_of_large`, `apInd_publicCG_le_log` | `ApInd.lean` |
| Lemma 32 (Common-intersection hashing) | `publicCG_le_eight_mul_of_common_intersection`, `publicCG_le_eight_mul_sq_of_common_intersection` | `UpperBounds.lean` |
| Theorem 33 (`λ(f) = MM₁(f)`) | `singleBitMM`, `singleBitMM_eq_prob_formulation`, `partialSpectralSensitivity_eq_singleBitMM`, `spectralSensitivity_eq_singleBitMM` | `SingleBit.lean` |
| Definitions 34–36 (Single-bit games & certs) | `singleBitPrivateCG`, `singleBitPublicCG`, `singleBitFC`, `singleBitEC` | `SingleBit.lean` |
| Proposition 37 (`s = FC₁ = EC₁`) | `singleBit_sensitivity_eq_fc_eq_ec` | `SingleBit.lean` |
| Theorem 38 (Single-bit CG characterizations) | `singleBitPublicCG_bounds`, `singleBitPrivateCG_eq_spectralSensitivity_sq`, `singleBitPrivateCG_le_privateCG` | `SingleBit.lean` |

## Upstream Reuse

This formalization builds directly on canonical `Cslib` and `CslibFrontier` definitions rather
than duplicating them:
- `Cslib.BooleanFunction`, `Cslib.BitString`, `Cslib.BitString.tribes`,
  `Cslib.BitString.sensitivity`
- `Cslib.DecisionTree`, `Cslib.RandomizedDecisionTree`
- `Cslib.QueryComplexity.{certificateComplexity,certificateComplexityZero,certificateComplexityOne,randomizedComplexity,zeroErrorComplexity}`
- `Cslib.PCP.QuantumStrategy`
- `CslibFrontier.Computability.QueryComplexity.SpectralSensitivity`
  (`Cslib.BitString.sensitivityGraph`, `Cslib.BitString.spectralSensitivity`)

## Formalization Notes

1. **Shared-coin success probability in Theorem 19 (`1/3` vs `4/9`).**
   In the proof of Theorem 19 (`CG^pub(f) = O(R_{1/3}(f))`), Alice and Bob sample a single
   shared deterministic decision tree `T` from an optimal `1/3`-error randomized decision tree
   `μ` and evaluate `T` on their respective inputs `x` and `y`. Because both players must use
   the same tree `T`, the probability that `T` simultaneously computes `f(x)` and `f(y)`
   correctly is bounded below by the union bound `1 - 2 · (1/3) = 1/3` (yielding the sharp
   constant `CG^pub(f) ≤ 3 · R_{1/3}(f)`), rather than the independent-draw product
   `(1 - 1/3)² = 4/9` noted informally in the proof sketch. The public theorem
   `Papers.lipics_itcs_2023_32.sharedCoin_threeTree_success_eq_one_third` in
   `Papers/lipics_itcs_2023_32/Umbrella.lean` provides a compiling witness on `orFn 2`: a uniform
   3-tree distribution `μ` satisfying `μ.Computes (1 / 3) (orFn 2)` on all inputs together
   with a `(0, 1)`-input pair `(x, y)` on which the single-shared-tree joint success
   probability equals `1/3 < 4/9`. Our formalized Theorem 19
   (`publicCG_le_three_mul_partialRandomizedComplexity` and
   `publicCG_le_three_mul_randomizedComplexity`) establishes `CG^pub(f) ≤ 3 · R_{1/3}(f)`.

2. **Binary encoding of `ApInd_k` (Definition 30 and Theorem 31).**
   The source paper presents `ApInd_k` with a `k`-bit address and `2^k` data entries over the
   ternary alphabet `{0, 1, 2}`. We encode each ternary cell cleanly into two Boolean
   coordinates (`(flag, val) = (false, b)` for `b ∈ {0, 1}` and `(true, false)` for `2`),
   producing a partial Boolean function `apInd k` on `k + 2 · 2^k` bits, and formalize the
   address-bit plus Bernoulli-subset hashing protocol to prove `CG^pub(ApInd_k) = O(log k)`
   (`apInd_publicCG_le_log`).
