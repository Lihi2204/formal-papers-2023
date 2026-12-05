# Confidential Truth Finding with Multi-Party Computation (Extended Version)

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, algebraic identities,
conditioned-addition protocol (Lemma 1), MPC 3-Estimates algorithm (Algorithm 1), passive
security theorem (Theorem 1), and MPC-friendly alternative constructions of
Saadeh, Senellart, and Bressan (`arXiv:2305.14727`), proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `Cslib`, and
`CslibFrontier` carriers.

## Source & Attribution

- **Title**: *Confidential Truth Finding with Multi-Party Computation (Extended Version)*
- **Author(s)**: Angelo Saadeh, Pierre Senellart, Stéphane Bressan
- **Copyright**: Copyright © 2023 Angelo Saadeh, Pierre Senellart, Stéphane Bressan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.14727 (`arXiv:2305.14727`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live under `namespace Papers.arxiv_2305_14727` and are exported through the
root module `Papers/arxiv_2305_14727.lean`:

1. `Papers/arxiv_2305_14727/ConditionedAddition.lean` — Degree-2 equality-indicator polynomials on
   `{-1, 0, 1}`, exact `ZMod p` (odd `p`) and `2^f` fixed-point identities over `ℤ`, equivalence
   between Algorithm 1's polynomial updates and Section 2's filtered-sum 3-Estimates equations,
   quadratic Newton–Raphson inverse convergence over `ℝ`, Section 4.2 linear normalization
   `h(x) = 0.5x + 0.25`, and Section 4.2 Cosine sign-free reciprocal identity `x · (x²)⁻¹ = x⁻¹`.
2. `Papers/arxiv_2305_14727/ProperComposition.lean` — Proper-coalition Beaver-triple modular
   composition theorem (`realJoint_compose_beaver`,
   `perfectSemiHonestPrivateProper_compose_beaver`, `realJoint_compose_with_setup_beaver`,
   `viewDist_compose_beaver_eq`) connecting `sharedMulFunctionality` to
   `Cslib.Crypto.Protocols.MPC.Beaver.beaverMulProtocol`, plus zero-round communication-free
   affine share normalization (`affineShareProtocol`).
3. `Papers/arxiv_2305_14727/ConditionedAdditionMPC.lean` — Formalization of **Lemma 1**
   (`main.tex:331-339`): Beaver-triple MPC protocols for scalar equality indicators
   (`condEqBeaverProtocol`) and vector conditioned additions (`condAddBeaverProtocol`), proving
   exact correctness, view independence for every modulus `p` (including `p = 2^q`) and every
   `m ≥ 1`, and `PerfectSemiHonestPrivateProper` simulation-based passive security.
4. `Papers/arxiv_2305_14727/ArithCircuitMPC.lean` — General `(m + 1)`-party (`1` client at
   party `0` plus `m` servers at parties `j.succ`) arithmetic-circuit evaluation over additive
   secret sharing with Beaver triples (`arithCircuitBeaverProtocol`), proving exact client output
   correctness (`client_output_arithCircuitBeaverProtocol`), exact passive security against every
   coalition missing at least one server (`perfectPassiveSecure_arithCircuitBeaver`), and
   zero-leakage server view independence (`serverViewDist_arithCircuitBeaver_indep`).
5. `Papers/arxiv_2305_14727/ThreeEstimatesMPC.lean` — Explicit arithmetic circuits for the
   conditioned-addition polynomials, linear-size Newton–Raphson inversion, Section 4.2 linear
   normalization, Section 4.2 Cosine sign-free reciprocal, and **Algorithm 1** (`alg:3est`,
   `threeEstimatesCircuit`); formalization of **Theorem 1** (`main.tex:393-399`) in both general
   `m`-server and two-server (`m = 2`) settings; and unconditional non-degenerate joint witnesses
   over `ZMod 101` (odd prime) and `ZMod 256` (`2^8`).

## Main Formalized Results

| Source reference (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2305_14727.*`) | Summary |
| :--- | :--- | :--- |
| §2 3-Estimates equations (`main.tex:149-172`) | `ThreeEstimatesState`, `threeEstimatesStep`, `threeEstimatesTruthNum`, `respondingSourcesCount`, `threeEstimatesStep_truth_eq_sec2`, `threeEstimatesStep_difficulty_and_untrust_eq_filtered` | Equivalence between Algorithm 1's polynomial updates and Section 2's filtered-sum 3-Estimates equations on ternary source views `v^{ij} ∈ {-1, 0, 1}`. |
| §4.1 Newton–Raphson reciprocal (`main.tex:275-279`) | `newtonInvStep`, `newtonInvIter`, `one_sub_mul_newtonInvIter`, `tendsto_newtonInvIter`, `newtonInvCirc`, `eval_newtonInvCirc` | Exact quadratic error recurrence `1 - a y_m = (1 - a y_0)^(2^m)`, convergence to `a⁻¹` on `(0, 2/a)`, and linear-size arithmetic circuit realization. |
| §4.1 Degree-2 conditioned-addition polynomials (`main.tex:298-330`) | `TernaryKey`, `IsTernary`, `condPoly`, `condPoly_eq_eqIndicator`, `sum_condPoly_mul_eq_conditionedSum`, `condPoly_partition_of_unity`, `condPolyOne_add_condPolyNegOne`, `condPoly_zmod_eq_eqIndicator`, `fixedPoint_condPoly_exact` | Exactness of `P_{-1}, P_0, P_1` on `{-1, 0, 1}` over any commutative ring with `2 · cHalf = 1`, over `ZMod p` for odd `p > 1`, and under `2^f` fixed-point scaling over `ℤ`. |
| **Lemma 1** — Conditioned additions (`main.tex:331-339`) | `condEqBeaverProtocol`, `sum_output_condEqBeaverProtocol_ternary`, `viewDist_condEqBeaverProtocol_eq`, `perfectSemiHonestPrivateProper_condEqBeaver`, `condAddBeaverProtocol`, `sum_output_condAddBeaverProtocol_ternary`, `viewDist_condAddBeaverProtocol_eq`, `perfectSemiHonestPrivateProper_condAddBeaver` | Beaver-triple MPC protocols realizing equality indicators and conditioned sums with exact correctness, view independence (for every modulus `p` including `p = 2^q` and every `m ≥ 1`), and simulation-based passive security. |
| **Algorithm 1 (`alg:3est`)** (`main.tex:347-391`) | `threeEstimatesRun`, `threeEstimatesCircuit`, `eval_threeEstimatesCircuit`, `threeEstimatesBeaverProtocol`, `twoServerThreeEstimatesProtocol` | Linear-in-`T` arithmetic circuit realizing `T` iterations of Algorithm 1 and its `(m + 1)`-party / two-server Beaver-triple MPC protocols. |
| **Theorem 1** — Passive security & correctness of Alg. 1 (`main.tex:393-399`) | `client_output_threeEstimatesBeaverProtocol`, `theorem_threeEstimates_passive_security`, `theorem_threeEstimates_server_indep`, `theorem_twoServer_threeEstimates_passive_security`, `client_output_threeEstimates_oneStep_eq_sec2` | Exact client recovery of `(y, δ, θ)` and perfect simulation-based passive security against every coalition missing at least one server (for `m = 2`, all five non-colluding coalitions `{1}`, `{2}`, `{0}`, `{0, 1}`, `{0, 2}`), plus zero-leakage server view independence. |
| §4.2 Linear normalization `h(x) = 0.5x + 0.25` (`main.tex:411-422`) | `linearNorm`, `linearNorm_mem_Icc_of_mem_Icc`, `linearNorm_mem_unitIcc_iff`, `affineShareProtocol`, `sum_output_affineShareProtocol`, `perfectSemiHonestPrivate_affineShareProtocol`, `paperLinearNormCirc` | Range preservation into `[0, 1]` on `[-0.5, 1.5]`, zero-communication passive security of affine share normalization, and in-circuit realization. |
| §4.2 Cosine sign-free reciprocal (`main.tex:424-436`) | `mul_sq_inv_eq_inv`, `cosine_signFree_inv_real`, `cube_sign_eq_real`, `cosineSignFreeInvCirc`, `eval_cosineSignFreeInvCirc_eq_inv`, `cosineSignFreeInvBeaverProtocol`, `cosineSignFreeInvBeaverProtocol_correct_and_secure` | Algebraic identity `x · (x²)⁻¹ = x⁻¹` avoiding secure sign comparisons, plus its arithmetic circuit and Beaver-triple MPC security. |
| Non-degenerate joint witnesses | `witness_threeEstimates_odd_prime`, `witness_threeEstimates_powerOfTwo_ring` | Unconditional concrete instantiations over `ZMod 101` (`m = 2, n = 3, k = 2, T = 2` with disagreeing ternary views `{-1, 0, 1}`) and `ZMod 256` (`2^8`). |

## Upstream Library Reuse

This formalization directly reuses upstream definitions and theorems from `Cslib`,
`CslibFrontier`, and `Mathlib` rather than duplicating cryptographic or circuit foundations:

- **`CslibFrontier.Crypto.Protocols.MPC.{Basic, Beaver, Composition, SharedMul}`**:
  `Protocol`, `Steps`, `Schedule`, `Round`, `PartyView`, `Functionality`, `CoalitionSimulator`,
  `PerfectSemiHonestPrivateProper`, `idealJoint`, `sharedMulFunctionality`,
  `Beaver.beaverTripleSpec`, `Beaver.beaverTripleWorld`, `Beaver.beaverMulSchedule`,
  `Beaver.beaverMulProtocol`, `Beaver.beaverMulSim`,
  `Beaver.perfectSemiHonestPrivateProper_beaverMul`, `Schedule.compose`, `Protocol.compose`,
  `Composition.composeSim`, and `Composition.realJoint_compose`.
- **`CslibFrontier.Languages.Probabilistic.{Sharing, Norm}`**:
  `ProbComp.sampleAdditiveShares`, `ProbComp.completeSharesErase`,
  `ProbComp.eval_sampleAdditiveShares_eq_map_completeSharesErase`,
  `ProbComp.eval_restrict_sampleAdditiveShares`, and `pmf_norm`/`pmf_swap`.
- **`Cslib.Computability.Circuit.{Basic, Composition}` & `CslibFrontier.Computability.Circuit.{Arithmetic, Pi}`**:
  `Circuit`, `Program`, `Line`, `Wire`, `arithSignature`, `ArithOp`, `arithInterpretation`,
  `Circuit.comp`, `Circuit.append`, `Circuit.pi`, `Circuit.oneGate`, and `Circuit.wiring`.

## Modeling Scope

- **Ring generality (`ZMod p` and `ℤ`):** The passive-security theorems for conditioned additions
  (`condAddBeaverProtocol`, view independence of `condEqBeaverProtocol`) and Algorithm 1
  (`threeEstimatesBeaverProtocol`, `twoServerThreeEstimatesProtocol`) hold unconditionally over
  `ZMod p` for every nonzero modulus `p` (including the power-of-two ring `ZMod (2^q)` used by
  CrypTen in §2) and every `m ≥ 1` servers. Exact algebraic recovery of the `0/1` equality
  indicators uses `halfZMod p` for odd `p > 1` (`condPoly_zmod_eq_eqIndicator`), complemented by
  `fixedPoint_condPoly_exact` proving zero-rounding exactness of the degree-2 polynomials under
  CrypTen's `2^f` fixed-point encoding over `ℤ`.
- **Fixed public iteration count:** In `threeEstimatesCircuit`, Algorithm 1's loop is
  parameterized by an explicit public iteration bound `T : ℕ` so that the evaluated arithmetic
  circuit and its communication schedule are data-independent, as required for passive security
  against servers observing the transcript length.
- **Standalone verification:** Verified via `lake build`,
  `lake exe module-system Papers.arxiv_2305_14727`,
  `lake exe axioms --module Papers.arxiv_2305_14727`, and
  `lake exe runLinter --no-build`.
