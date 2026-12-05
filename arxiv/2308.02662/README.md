# Spectral Norm, Economical Sieve, and Linear Invariance Testing of Boolean Functions

Lean 4 (`v4.36.0`) formalization of *"Spectral Norm, Economical Sieve, and Linear Invariance Testing of Boolean Functions"* (staged source titled *"Linear isomorphism testing of Boolean functions with small approximate spectral norm"*) by Swarnalipa Datta, Arijit Ghosh, Chandrima Kayal, Manaswi Paraashar, and Manmatha Roy (`arXiv:2308.02662`).

## Source & Attribution

- **Title**: *Spectral Norm, Economical Sieve, and Linear Invariance Testing of Boolean Functions*
- **Author(s)**: Swarnalipa Datta, Arijit Ghosh, Chandrima Kayal, Manaswi Paraashar, Manmatha Roy
- **Copyright**: Copyright © 2023 Swarnalipa Datta, Arijit Ghosh, Chandrima Kayal, Manaswi Paraashar, Manmatha Roy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.02662 (`arXiv:2308.02662`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- [Papers/arxiv_2308_02662.lean](Papers/arxiv_2308_02662/): root export module.
- [Defs.lean](Papers/arxiv_2308_02662/Defs.lean): spectral norm `‖f‖₁`, `α`-approximate spectral norm `‖f‖_{1,α}` with compactness attainment, Parseval's identity, fractional Hamming distance, `GL_n(𝔽₂)` linear and affine actions, Fourier spectrum permutation, linear/affine isomorphism distance with triangle inequality, and the radius-1 Hamming ball indicator `𝕀_{1, a}` (Section 2, Section 3 Remark, Section 5).
- [BruckSmolensky.lean](Papers/arxiv_2308_02662/BruckSmolensky.lean): Haviv–Regev / Bruck–Smolensky multiset sign approximation in terms of approximate spectral norm, linear compression of `m` characters into the first `min m n` coordinates, and a compiling counterexample to the literal subset wording of Lemma `lemma: Bruck Smolensky` (Section 3).
- [Communication.lean](Papers/arxiv_2308_02662/Communication.lean): deterministic two-party communication protocols in `Cslib.Communication.Protocol` for tolerant linear isomorphism testing (`O(t⁴ log²(1/ω))`), universal parameter-free Algorithm 1 with Step-1 alternating doubling comparison, additive linear distance estimation (`O(t⁴ log²(1/ε))`), and tolerant affine isomorphism testing (Section 3).
- [ImplicitSieve.lean](Papers/arxiv_2308_02662/ImplicitSieve.lean): unconditional proof of the Wimmer–Yoshida Implicit Sieve Algorithm via random coset hashing and 2-query self-corrected estimators, achieving `Õ(m / θ⁴)` non-adaptive queries (strictly stronger than `Õ(m⁴ / θ¹⁶)`) and `≥ 97/100 ≥ 94/100` success probability (Section 4).
- [QueryTesting.lean](Papers/arxiv_2308_02662/QueryTesting.lean): Lemma `lem: affine testing`, Algorithm 2 (`algo 1 testing`), Theorem `theorem: testing algorithm` (`O((t/ω)⁶ log²(2t/ω)) ≤ 4 · 10¹⁴ · (t/ω)²⁴` non-adaptive queries, error `≤ 5/100 ≤ 1/3`), its `Cslib.RandomizedCost` query complexity corollary, the affine isomorphism query testing extension from Section 6, and a non-vacuity witness (Sections 4 & 6).
- [HammingBall.lean](Papers/arxiv_2308_02662/HammingBall.lean): unconditional proof of the CHZZ Hamming ball separation (`‖𝕀_{1, 0^n}‖₁ ≥ (1/2) √n` and `‖𝕀_{1, 0^n}‖_{1, α} ≤ 550 log(1/α)` uniformly in `n`), counterexamples for the `O(log α)` notation slip and permutation stabilizer, and the `2^{Ω(n²)}` Corollary via orbit–stabilizer on `GL_n(𝔽₂)` (Section 5).

## Result Mapping

| Paper Label | Location | Kind | Formalized Declaration(s) | File | Axioms | Notes |
| --- | --- | --- | --- | --- | --- | --- |
| `defi: spectral norm`, `defi: approx spectral norm` | `main.tex:305-320` | Def | `spectralNorm`, `IsApprox`, `approxSpectralNorm`, `exists_isApprox_spectralNorm_eq` | [Defs.lean](Papers/arxiv_2308_02662/Defs.lean) | Standard | Attainment via compactness |
| `theo: Parseval's Identity` | `main.tex:322-326` | Thm | `parseval_identity`, `parseval_identity_bool` | [Defs.lean](Papers/arxiv_2308_02662/Defs.lean) | Standard | Via `CslibFrontier` Fourier |
| `defi: L2 distance`, `obs: distance vs. Fourier coefficient` | `main.tex:328-337` | Def/Obs | `fracHammingDist`, `distance_le_iff_fourier_corr` | [Defs.lean](Papers/arxiv_2308_02662/Defs.lean) | Standard | Exact Plancherel identity |
| `defi: equivalent`, `defi: affine distance`, `lemma: triangle inequality` | `main.tex:345-391` | Def/Lem | `linearAct`, `linearTransform`, `AreLinearlyIsomorphic`, `linearDist`, `linearDist_triangle` | [Defs.lean](Papers/arxiv_2308_02662/Defs.lean) | Standard | `GL (Fin n) (ZMod 2)` action |
| `lemma: Bruck Smolensky` | `main.tex:405-415` | Lem | `havivRegev_multiset_approx`, `havivRegev_subset_counterexample` | [BruckSmolensky.lean](Papers/arxiv_2308_02662/BruckSmolensky.lean) | Standard | Multiset repair; see Notes |
| `lemma: BS approximation` | `main.tex:420-459` | Lem | `bs_approx_spectral_of_le`, `bs_approx_spectral` | [BruckSmolensky.lean](Papers/arxiv_2308_02662/BruckSmolensky.lean) | Standard | Unconditional Hoeffding proof |
| `algo: communication protocol`, `theorem: communication protocol` | `main.tex:208-211, 464-552` | Alg/Thm | `communication_linear_isomorphism_testing`, `ecomplexity_linear_isomorphism_testing_le`, `communication_linear_isomorphism_universal` | [Communication.lean](Papers/arxiv_2308_02662/Communication.lean) | Standard | `O(t⁴ log²(1/ω))` deterministic |
| `theorem:communication-distance-estimation` | `main.tex:215-221, 554-563` | Thm | `communication_distance_estimation` | [Communication.lean](Papers/arxiv_2308_02662/Communication.lean) | Standard | `O(t⁴ log²(1/ε))` deterministic |
| Section 3 Remark (affine) | `main.tex:564-572` | Rem | `affineTransform`, `affineDist`, `affineDist_triangle`, `communication_affine_isomorphism_testing` | [Defs.lean](Papers/arxiv_2308_02662/Defs.lean), [Communication.lean](Papers/arxiv_2308_02662/Communication.lean) | Standard | Same `O(t⁴ log²(1/ω))` bound |
| `lemma: Implicit Sieve`, `remark: k small in implicit sieve algo` | `main.tex:580-596` | Thm/Rem | `card_heavy_fourier_le`, `implicitSieveTree`, `implicitSieve_correct` | [ImplicitSieve.lean](Papers/arxiv_2308_02662/ImplicitSieve.lean) | Standard | Unconditional `Õ(m / θ⁴)` proof |
| `lem: affine testing` | `main.tex:602-643` | Lem | `affine_testing_corr_ge`, `affine_testing_dist_le`, `affine_testing_corr_le_of_dist_ge` | [QueryTesting.lean](Papers/arxiv_2308_02662/QueryTesting.lean) | Standard | Two-sided correlation stability |
| `algo 1 testing`, `theorem: testing algorithm` | `main.tex:233-237, 646-801` | Alg/Thm | `queryLinearTestTree`, `query_linear_isomorphism_testing`, `ecomplexity_query_linear_isomorphism_testing_le` | [QueryTesting.lean](Papers/arxiv_2308_02662/QueryTesting.lean) | Standard | `O((t/ω)⁶ log²(2t/ω)) ≤ 4·10¹⁴(t/ω)²⁴` |
| Section 6 Remark (affine query) | `main.tex:843` | Rem | `queryAffineTestTree`, `query_affine_isomorphism_testing` | [QueryTesting.lean](Papers/arxiv_2308_02662/QueryTesting.lean) | Standard | Same query & error bounds |
| Section 5 Theorem (CHZZ) | `main.tex:817-821` | Thm | `fourierCoeff_hammingBallIndicator_zero`, `chzz_spectralNorm_lower`, `chzz_approxSpectralNorm_upper`, `chzz_hammingBall_separation`, `log_alpha_neg_of_mem_Ioc` | [HammingBall.lean](Papers/arxiv_2308_02662/HammingBall.lean) | Standard | `O(log(1/α))` repair; see Notes |
| Section 5 Corollary | `main.tex:825-836` | Cor | `hammingBallIndicator_stabilized_by_perm`, `card_orbit_hammingBallIndicator_ge`, `many_functions_small_approx_large_spectral` | [HammingBall.lean](Papers/arxiv_2308_02662/HammingBall.lean) | Standard | Orbit–stabilizer repair; see Notes |

## Formalization Notes

Three minor technical points in the staged LaTeX source (`main.tex`, `arXiv:2308.02662`) required small, completely repairable adjustments in the Lean formalization; all downstream theorems hold as stated (with the clarified notation).

1. **Multiset vs. subset in Lemma `lemma: Bruck Smolensky` (`main.tex:405-415`, `arXiv:2308.02662`)**:
   The statement in `main.tex:405-415` writes the approximating character family as a *subset* `𝒮 ⊆ 𝔽₂ⁿ` with unit signs `a_S ∈ {-1, 1}` and uniform scaling `‖p‖₁ / |𝒮|`. Without multiplicities, this statement cannot hold for general `p : 𝔽₂ⁿ → ℝ`: as proved in `Papers.arxiv_2308_02662.havivRegev_subset_counterexample`, for every `n ≥ 1`, `p(x) = 2/3 + (1/3) χ_{0}(x)` (`‖p‖₁ = 1`), `δ = 1/1000`, and `ε = 1/10`, any nonempty subset `𝒮` with unit signs has `|p̂(∅) - q̂(∅)| ≥ 1/6`, forcing error exceeding `ε` on more than a `δ` fraction of `𝔽₂ⁿ`. Allowing an indexed multiset `S : Fin m → Finset (Fin n)` of `m` sampled characters (as in the original Bruck–Smolensky / Haviv–Regev construction) resolves this completely (`havivRegev_multiset_approx`) and preserves the `O(t⁴ log²(1/ω))` communication complexity of Algorithm 1 and Theorems `theorem: communication protocol` and `theorem:communication-distance-estimation`.

2. **`O(log α)` vs. `O(log(1/α))` in Section 5 (`main.tex:817-827`, `arXiv:2308.02662`)**:
   Both the CHZZ Theorem (`main.tex:820`) and its Corollary (`main.tex:826`) write `‖f‖_{1, α} = O(log α)` for `α ∈ (0, 1/2]`. As verified in `Papers.arxiv_2308_02662.log_alpha_neg_of_mem_Ioc`, `log α < 0` on `(0, 1/2]` whereas `‖𝕀_{1, 0^n}‖_{1, α} ≥ 1 - α ≥ 1/2 > 0`. The intended bound is `O(log(1/α))`, which we prove unconditionally in `chzz_approxSpectralNorm_upper` (`‖𝕀_{1, 0^n}‖_{1, α} ≤ 550 · log(1/α)` uniformly in `n`) via scaled Chebyshev–Lagrange derivative interpolation.

3. **Permutation stabilizer in the proof of the Section 5 Corollary (`main.tex:834`, `arXiv:2308.02662`)**:
   The proof at `main.tex:834` states that for all `M₁ ≠ M₂ ∈ GL_n(𝔽₂)`, `𝕀_{1, 0^n} ∘ M₁ ≠ 𝕀_{1, 0^n} ∘ M₂`. As proved in `Papers.arxiv_2308_02662.hammingBallIndicator_stabilized_by_perm`, for every `n ≥ 2` any non-identity permutation matrix `P ∈ GL_n(𝔽₂)` preserves Hamming weight and satisfies `𝕀_{1, 0^n} ∘ P = 𝕀_{1, 0^n}`. Showing that the stabilizer consists precisely of the `n!` permutation matrices (`card_stabilizer_hammingBallIndicator_le_factorial`) and applying orbit–stabilizer with `|GL_n(𝔽₂)| = ∏_{i < n} (2^n - 2^i) ≥ 2^{n(n-1)}` and `n! ≤ 2^{n(n-1)/2}` still yields at least `2^{n² / 4}` distinct orbit functions for every `n ≥ 2` (`card_orbit_hammingBallIndicator_ge`, `many_functions_small_approx_large_spectral`), fully confirming the `2^{Ω(n²)}` Corollary.
