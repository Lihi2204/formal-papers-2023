# Sample-size-reduction of quantum states for the noisy linear problem (`arXiv:2301.02988`)

Lean 4 (`v4.36.0`) formalization of Kabgyun Jeong, *"Sample-size-reduction of quantum states for the noisy linear problem"* (`arXiv:2301.02988v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero `admit`s, and zero custom or megatheorem axioms. All nine numbered mathematical results (Theorem 1, Lemmas 2–3, Proposition 4, and Lemmas 5–9) together with the Section II Bernstein–Vazirani formula (Eq. (4)) and the Haar-twirling identity (Eq. (7)) are formalized in `namespace Papers.«arxiv-2301.02988»`; sharp domain conditions where the literal statement in `main.tex` requires refinement are documented in `## Formalization Notes` below with compiling counterexample theorems.

## Source & Attribution

- **Title**: *Sample-size-reduction of quantum states for the noisy linear problem*
- **Author(s)**: Kabgyun Jeong
- **Copyright**: Copyright © 2023 Kabgyun Jeong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.02988v1 (`arXiv:2301.02988v1`); DOI: https://doi.org/10.1016/j.aop.2022.169215
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/arxiv-2301.02988.lean`: Thin re-export umbrella for the package.
- `Papers/arxiv-2301.02988/Defs.lean`: Core definitions (`maximallyMixedState`, `randomUnitaryChannel`, `IsEpsRandomizing`, `IsPureStateEpsNet`, `unitaryHaarMeasure`, `randomizingDeviation`), density-matrix convexity onto pure states, Schatten-norm contraction of random unitary channels, and Schatten interpolation inequalities built on `Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.pureState`, and `Matrix.OrderedSVD.schattenNorm`.
- `Papers/arxiv-2301.02988/SchattenAndNets.lean`: Hermitian eigenvalue formulas for Schatten norms, **Lemma 5** (repaired general statement `lemma_5_repaired`, exact paper specialization `lemma_5_eq_paper_when_r_eq_p_add_one`, and two compiling counterexamples), and **Lemma 2** (`lemma_2_eps_net_le_one`, cone-volume sphere packing, `lemma_2_eps_net`, and counterexample for `ε > 5`).
- `Papers/arxiv-2301.02988/Concentration.lean`: **Lemma 3** (`lemma_3_levy_inequality` and `lemma_3_levy_inequality_complex`, proved via Pisier's Gaussian Lipschitz concentration `hasSubgaussianMGF_lipschitz_stdGaussian` and polar decomposition of `stdGaussian`) and **Lemma 7** (`lemma_7_mcdiarmid_inequality`, `lemma_7_mcdiarmid_upper` via `TauCeti.Probability.McDiarmid.Independent`).
- `Papers/arxiv-2301.02988/HaarMoments.lean`: **Eq. (7)** (`haar_twirl_eq_trace_div_dim_smul_one`, `haar_twirl_eq_maximallyMixed`), Haar pushforward to `uniformSphereMeasure` (`map_mulVec_unitaryHaarMeasure`), exact `Beta(1, d - 1)` squared-overlap law (`map_sq_inner_unitaryHaarMeasure`), empirical Beta-overlap Chernoff concentration (`haar_overlap_chernoff`), Schatten continuity (`continuous_schattenNorm`), and the bounded-differences bound `bounded_diff_randomizingDeviation`.
- `Papers/arxiv-2301.02988/Lemma6.lean`: Haar product trace moments and **Lemma 6** (`lemma_6_case_p1_r2`, `lemma_6_case_p2_r3`, and concrete counterexample `lemma_6_counterexample` to the general `r > p ≥ 1` claim at `d = 2, p = 10, r = 11, m = 256`).
- `Papers/arxiv-2301.02988/RandomizingMap.lean`: **Theorem 1** (`theorem_1` with explicit universal constant `κ = 2048` for `0 < ε ≤ 1`, existential-in-`m` form `theorem_1_exists_card` for all `ε > 0`, rank lower bound `theorem_1_rank_lower_bound`), plus non-degenerate joint-hypothesis witnesses (`witness_theorem_1_nondegenerate`, `witness_lemma_2_nondegenerate`, `witness_lemma_5_nondegenerate`).
- `Papers/arxiv-2301.02988/NoisyLinear.lean`: **Section II Eq. (4)** (superposed quantum sample state `quantumSampleState`, tensor-product QFT `qftTensorMatrix` built directly from `Cslib.Quantum.qft`, Born-rule BV distribution `bvOutcomePMF`, and `bvOutcomePMF_some_ge_cos_sq`), **Lemma 8** (`lemma_8_testCandidate_accept_true`, `lemma_8_testCandidate_accept_false`), **Lemma 9** (`lemma_9_bv_subset`, `lemma_9_bv_full`, and `lemma_9_counterexample_large_noise`), **Proposition 4** (`proposition_4_main`, `proposition_4_nlp_algorithm_fail_bound`, `proposition_4_high_probability`, `sample_size_reduction_lt`), and `witness_proposition_4_nondegenerate`.

## Result Map

| Source Claim (`main.tex`) | Lean Declaration(s) (`namespace Papers.«arxiv-2301.02988»`) | Notes |
| :--- | :--- | :--- |
| Section II Eq. (4) (`main.tex:99-101`) | `bvOutcomePMF_some_eq`, `bvOutcomePMF_some_ge_cos_sq` | Exact QFT/BV success probability and `cos²(2πα)` lower bound |
| Section III Eq. (7) (`main.tex:129`) | `haar_twirl_eq_trace_div_dim_smul_one`, `haar_twirl_eq_maximallyMixed` | Exact Haar-average twirling identity |
| **Theorem 1** (`main.tex:137-142, 277-282`, Eq. (8)) | `theorem_1`, `theorem_1_exists_card`, `theorem_1_rank_lower_bound` | Explicit universal constant `κ = 2048`; see Formalization Notes for `ε ≤ 1` |
| **Lemma 2** (`main.tex:148-153`, Eq. (9)) | `lemma_2_eps_net_le_one`, `lemma_2_eps_net`, `lemma_2_counterexample_gt_five` | Holds for `0 < ε ≤ 1` (all `d ≥ 1`) and `0 < ε ≤ 5` (`d ≥ 16`); see Formalization Notes |
| **Lemma 3** (`main.tex:156-161`, Eq. (10)) | `lemma_3_levy_inequality`, `lemma_3_levy_inequality_complex` | Explicit constants `C₁ = 3`, `C₂ = 1 / (64 π²)` for all `d ≥ 1` |
| **Proposition 4** (`main.tex:170-206`) | `proposition_4_main`, `proposition_4_nlp_algorithm_fail_bound`, `proposition_4_high_probability`, `sample_size_reduction_lt` | Requires noise-vs-modulus condition `6 t ≤ q` and general `M` condition; see Formalization Notes |
| **Lemma 5** (`main.tex:288-297`, Eq. (18)) | `lemma_5_repaired`, `lemma_5_eq_paper_when_r_eq_p_add_one`, `lemma_5_counterexample_r_gt_p_add_one`, `lemma_5_counterexample_r_lt_two` | Matches Eq. (18) verbatim when `r = p + 1`; sharp repair replaces `d^p` by `d^(r - 1)` for `r ≥ 2` |
| **Lemma 6** (`main.tex:300-322`, Eq. (19)) | `lemma_6_case_p1_r2`, `lemma_6_case_p2_r3`, `lemma_6_counterexample` | Both proved cases `(1, 2)` and `(2, 3)` verified; general `r > p ≥ 1` claim refuted at `d = 2, p = 10, r = 11, m = 256` |
| **Lemma 7** (`main.tex:329-335`, Eq. (23)) | `lemma_7_mcdiarmid_inequality`, `lemma_7_mcdiarmid_upper` | Direct instantiation of `TauCeti.Probability.McDiarmid.Independent` |
| **Lemma 8** (`main.tex:394-404`) | `lemma_8_testCandidate_accept_true`, `lemma_8_testCandidate_accept_false` | Completeness `1` and soundness `((2t + 1) / q)^M` |
| **Lemma 9** (`main.tex:407-415`) | `lemma_9_bv_subset`, `lemma_9_bv_full`, `lemma_9_counterexample_large_noise` | Subset & full BV bounds under `6 t ≤ q`; counterexample at `q = 2, t = 1` |

## Formalization Notes

During formalization of `arXiv:2301.02988`, five literal statements in `main.tex` required domain clarifications or sharp parameter repairs, each accompanied by a compiling counterexample theorem under standard Lean axioms:

1. **Lemma 5 (`main.tex:288-297`, Eq. (18))**: The inequality `‖ρ - 𝟙_d / d‖_p^r ≤ d^((r - p)/p) ‖ρ‖_r^r - d^((r - p)/p) / d^p` is stated for all `r > p ≥ 1`.
   - When `r > p + 1` and `d ≥ 2`, taking `ρ = 𝟙_d / d` makes the left-hand side `0` while the right-hand side is strictly negative (`d^((r - p)/p) (d^(1 - r) - d^(-p)) < 0`); formalized in `Papers.«arxiv-2301.02988».lemma_5_counterexample_r_gt_p_add_one`.
   - When `1 < r < 2` (specifically `d = 2, p = 1, r = 3 / 2`) and `ρ = |0⟩⟨0|`, the left-hand side is `1` while the right-hand side is `√2 / 2 < 1`; formalized in `Papers.«arxiv-2301.02988».lemma_5_counterexample_r_lt_two`.
   - Replacing the denominator `d^p` by `d^(r - 1)` yields the sharp inequality `lemma_5_repaired`, valid for all `1 ≤ p ≤ r`, `r ≥ 2`, and `d ≥ 1`, which coincides verbatim with Eq. (18) whenever `r = p + 1` (`lemma_5_eq_paper_when_r_eq_p_add_one`, covering both `(1, 2)` and `(2, 3)`).

2. **Lemma 6 (`main.tex:300-322`, Eq. (19))**: The text states the general expectation bound `E[‖Λ(φ) - 𝟙_d / d‖_p] ≤ (d^(1/p) / m^p + r / (m^(p - 1) * d^(1/p)))^(1 / r)` (`main.tex:304`, Eq. (19)) for all `r > p ≥ 1`, and proves the cases `(p = 1, r = 2)` and `(p = 2, r = 3)`. Both proved cases are formalized unconditionally (`lemma_6_case_p1_r2` and `lemma_6_case_p2_r3`). For general `r > p ≥ 1`, the literal right-hand side of Eq. (19) decays as `m^(-(p - 1)/r)` whereas `E[‖Λ(φ) - 𝟙_d / d‖_p]` decays only as `Θ(m^(-1/2))`. Moreover, at `r = p + 1` the literal expression `(d^(1/p) / m^p + r / (m^(p - 1) * d^(1/p)))^(1 / r)` coincides identically with `(d^((r - p)/p) / m^(r - 1) + r / (m^(r - 2) * d^((r - p)/p)))^(1 / r)`; at `d = 2, p = 10, r = 11, m = 256` (where `r = p + 1`), `lemma_6_counterexample` proves that both expressions fail.

3. **Lemma 2 (`main.tex:148-153`, Eq. (9))**: The cardinality bound `|N| ≤ (5 / ε)^(2d)` is stated for all `ε > 0`, which cannot hold when `ε > 5` since any pure-state net is nonempty (`|N| ≥ 1`) while `(5 / ε)^(2d) < 1`; formalized in `Papers.«arxiv-2301.02988».lemma_2_counterexample_gt_five`. The bound holds unconditionally for all `0 < ε ≤ 1` and all `d ≥ 1` (`lemma_2_eps_net_le_one`), and for all `0 < ε ≤ 5` and `d ≥ 16` (`lemma_2_eps_net`, via cone-volume packing for `1 < ε < 2` and a singleton net for `2 ≤ ε ≤ 5`).

4. **Theorem 1 (`main.tex:137-142, 277-282`, Eq. (8))**: The Appendix B proof sketch (`main.tex:350-388`) relies on the general form of Lemmas 5–6 and omits a `d^(2(p - 1)/p)` factor in McDiarmid's exponent (`main.tex:384-386`). Nevertheless, Theorem 1 itself holds unconditionally for all `p ≥ 1`, `0 < ε ≤ 1`, `d ≥ 1`, and all `m ≥ (2048 / ε²) d log (10 d^((p - 1)/p) / ε)` (`Papers.«arxiv-2301.02988».theorem_1`), proved by interpolating `p = 1` McDiarmid concentration with `p = ∞` Beta-overlap Chernoff concentration. The existential-in-`m` reading (`theorem_1_exists_card`) holds for all `ε > 0`. For the universal-in-`m` reading with `p > 2` and unrestricted `ε > 1`, any `ε`-randomizing `m`-unitary channel must satisfy the rank lower bound `d ≤ m (ε + 1)^(p / (p - 1))` (`theorem_1_rank_lower_bound`), which rules out taking `m` as small as `O((d / ε²) log (d^((p - 1)/p) / ε))` when `ε` grows as a power of `d` (e.g. `p = 3, ε = d^(1/3)`).

5. **Lemma 9 & Proposition 4 (`main.tex:170-206, 407-415`)**: The BV lower bound `≥ |V| / (20 t q^{m*})` requires the noise bound `t` to be sufficiently small relative to the prime modulus `q` (our formalization uses the explicit condition `6 t ≤ q`). Without a noise-vs-modulus hypothesis, taking `q = 2, t = 1` and adversarial noise `δ(a) = -(a · x)` yields BV success probability `0`, as proved in `Papers.«arxiv-2301.02988».lemma_9_counterexample_large_noise`. Likewise, in the boosted algorithm `NLP-A(L, M)` (`main.tex:201`), choosing `M` so that `(3 t / q)^M * L ≤ η / 2` guarantees success probability `≥ 1 - η` for every prime `q ≥ 6 t` (`proposition_4_high_probability`).

## Upstream Libraries Reused

- **Mathlib**: `Matrix.unitaryGroup`, `Matrix.PosSemidef`, `Matrix.IsHermitian`, `ZMod`, `ZMod.stdAddChar`, `PMF`, `ProbabilityTheory.stdGaussian`, `ProbabilityTheory.IsGaussian.map_rotation_eq_self`, `ProbabilityTheory.IsGaussian.exists_integrable_exp_sq`, `MeasureTheory.integral_fintype_prod_eq_prod`, `ConvexOn.map_integral_le`, `Real.inner_le_Lp_mul_Lq`.
- **TauCeti**: `TauCeti.Topology.Algebra.UnitaryGroup`, `MeasureTheory.Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure`, `TauCeti.Analysis.Matrix.Spectrum`, `TauCeti.Analysis.Matrix.EuclideanLin`, `TauCeti.Analysis.Normed.Module.CoveringNumber`, `TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox`, `TauCeti.Probability.McDiarmid.Independent`, `TauCeti.Probability.Concentration.Poincare.Gaussian.Basic`, `TauCeti.Probability.Concentration.Poincare.Lipschitz`, `TauCeti.Probability.Distributions.Uniform.Sphere.Basic`, `TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet`, `TauCeti.Probability.Distributions.Beta.Basic`.
- **Cslib & CslibFrontier**: `Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.pureState`, `Cslib.Quantum.qft`, `Cslib.Probability.PMF.uniformOfFintype`.
- **PaperLib**: `PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic` (`schattenNorm`, `nuclearNorm`, `spectralOpNorm`, `singVal`).
