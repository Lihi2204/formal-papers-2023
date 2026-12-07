# Secure Information Embedding in Images with Hybrid Firefly Algorithm (`arXiv:2312.13519`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, algorithms, algebraic identities,
monotonicity, contraction, range, and 1-LSB distortion/recovery results in *"Secure Information
Embedding in Images with Hybrid Firefly Algorithm"* (`arXiv:2312.13519`), proved strictly under
standard Lean axioms.

## Source & Attribution

- **Title**: *Secure Information Embedding in Images with Hybrid Firefly Algorithm*
- **Author(s)**: Sahil Nokhwal, Manoj Chandrasekharan, Ankit Chaudhary
- **Copyright**: Copyright © 2023 Sahil Nokhwal, Manoj Chandrasekharan, Ankit Chaudhary (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.13519 (`arXiv:2312.13519v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The source preprint (`main.tex`, `arXiv:2312.13519`) is an applied
steganography and metaheuristic optimization paper presenting three pseudocode algorithms
(Algorithms 1–3), twelve numbered equations (Eqs. 1–12), hyperparameter schedules (Table 1 and
Section 5), and empirical image-distortion experiments, without formal theorem/proof environments.

This formalization covers all explicit mathematical equations, discrete algorithm transitions,
algebraic derivations, range/monotonicity/contraction/complexity claims, and 8-bit 1-LSB
embedding/extraction properties under standard Lean axioms, together with compiling counterexamples
and sharp repairs for formula discrepancies in Eqs. (5)–(6), (8), (11), and (12) (see
`## Formalization Notes`). Empirical figures (`arch.pdf`, `results.pdf`, `before1..5.pdf`,
`after1..5.pdf`, absent from the staged source) and the internal Feistel rounds of the cited
Blowfish block cipher are outside formalization scope; Blowfish is modeled abstractly as a
bijective cipher `Equiv` on bitstrings in the round-trip recovery theorem.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2312_13519` across the five modules below:

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2312_13519/Metrics.lean` | Section 4.3 (`main.tex:549-608`) | Empirical window statistics, Eq. (8) MSE vs. literal SSE, Eq. (9) PSNR derivation and monotonicity, UQI `Q` and Eq. (11) decomposition, Eq. (12) SSIM range / identity of indiscernibles / limit to `Q`, and Eq. (10) combined fitness `Z`. |
| `Papers/arxiv_2312_13519/Firefly.lean` | Section 3.1, Table 1, Section 5 (`main.tex:280-342, 498, 620`) | Firefly Algorithm Eqs. (1)–(4) on `EuclideanSpace ℝ (Fin d)`, strict attraction contraction for `0 < β₀ < 2`, annealing schedule `η₀ * 0.95^iter`, absorption `1 / S^2`, and Algorithm 1 (`alg:FA_algo`). |
| `Papers/arxiv_2312_13519/DifferentialEvolution.lean` | Section 3.2, Table 1, Section 5 (`main.tex:344-408, 500, 622`) | Differential Evolution Eqs. (5)–(7), `DETriple` pairwise distinctness `r₁ ≠ r₂ ≠ r₃ ≠ i` (`n ≥ 4`), Eq. (6) branch-overlap witness and disjoint crossover repair, greedy selection, and Algorithm 2 (`alg:DE_algo`) multi-generation monotonicity. |
| `Papers/arxiv_2312_13519/HybridFirefly.lean` | Section 3.3 (`main.tex:438-477`) | Hybrid Firefly Algorithm (`alg:HFA_algo`) state, permutation re-partition invariance, elitist `globalBest` monotonicity, and instrumented `hfaStepTraced` / `hfaIterateTraced` operation counts (tracking `d` and merge/re-partition work) compared against full FA. |
| `Papers/arxiv_2312_13519/Steganography.lean` | Sections 4.1–4.2 (`main.tex:508-546`) | 8-bit `BitVec 8` 1-LSB pixel substitution and extraction, exact lossless recovery with an abstract bijective cipher, capacity bound `L ≤ m * n`, exact Hamming SSE identity, `PSNR > 48 dB` 8-bit guarantee, random-key HFA-to-pixel-order bridge on `-imageFitness`, and joint non-vacuity witness. |

## Source Correspondence

| Source Reference (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2312_13519` |
| :--- | :--- |
| Eq. (1)–(2) (`main.tex:290-300`) | `lightIntensity`, `attractiveness`, `lightIntensity_strictAnti_dist`, `lightIntensity_strictAnti_absorption`, `attractiveness_proportional`, `attractiveness_strictAnti_dist` |
| Eq. (3) (`main.tex:303-305`) | `fireflyDist`, `fireflyDist_eq_sqrt_sum`, `fireflyDist_sq_eq_sum` |
| Eq. (4) (`main.tex:309-311`) | `fireflyMove`, `fireflyMoveDet`, `dist_fireflyMoveDet_target`, `dist_fireflyMoveDet_lt`, `dist_fireflyMove_target_le` |
| Algorithm 1 (`alg:FA_algo`, `main.tex:315-342`) | `FireflyParams`, `fireflyPairStep`, `fireflyInnerLoop`, `fireflyGeneration`, `fireflyComparisonCount`, `fireflyInnerLoop_eq_self_of_max`, `fireflyComparisonCount_one` |
| Eq. (5) (`main.tex:348-352`) | `DEParams`, `DETriple`, `DETriple.four_le_of_nonempty`, `DETriple.cyclic`, `deMutate`, `dist_deMutate_base`, `dist_deMutate_le_two_mul`, `deMutate_translation_equivariant` |
| Eq. (6) (`main.tex:356-363`) | `deCrossoverBranch1`, `deCrossoverBranch2Lit`, `deCrossover_literal_branches_overlap`, `deCrossover`, `deCrossover_apply_jRand`, `deCrossover_box_mem` |
| Eq. (7) & Algorithm 2 (`alg:DE_algo`, `main.tex:367-408`) | `deSelect`, `deSelect_obj_le`, `deSelect_obj_eq_min`, `deGeneration`, `deIterate`, `deGeneration_obj_le`, `deGeneration_best_le`, `deIterate_best_le` |
| Algorithm 3 (`alg:HFA_algo`, `main.tex:446-477`) | `HFAState`, `HFAStepInput`, `hfaStep_de_pop_ge_four`, `repartitionGroups`, `repartition_preserves_range`, `hfaStep`, `hfaIterate`, `hfaStep_globalBest_le`, `hfaIterate_globalBest_antitone`, `HFAWorkTrace`, `hfaStepTraced`, `hfaIterateTraced`, `hfaStepTraced_state`, `hfaIterateTraced_totalScalarOps`, `hfaWorkPerIter_lt_full_fa`, `hfa_balanced_unitOps_lt_full_fa`, `hfa_balanced_scalarOps_lt_full_fa` |
| Table 1 & Section 5 (`main.tex:498-500, 620-622`) | `defaultDEParams`, `stepSizeSchedule`, `stepSizeSchedule_strictAnti`, `tendsto_stepSizeSchedule_zero`, `absorptionCoeff`, `absorptionCoeff_strictAnti` |
| Sections 4.1–4.2 (`main.tex:508-546`) | `Pixel`, `Image8`, `extractLSB`, `embedLSB`, `embedBits`, `extractBits`, `extractBits_embedBits`, `cipher_extract_embed_roundtrip`, `capacity_le_pixels`, `literalSSE_embedBits_eq_hamming`, `imageMSE_embedBits_le_one`, `psnr_embedBits_8bit_gt_48`, `pixelOrderOfVec`, `stegoImageOfVec`, `stegoObjective`, `extractBits_stegoImageOfVec`, `pos_imageMSE_of_lsb_mismatch`, `imageFitness_hfaStep_ge`, `imageFitness_hfaIterate_monotone`, `nonvacuity_hfa_steganography_pipeline` |
| Eq. (8) (`main.tex:554-559`) | `literalSSE`, `imageMSE`, `literalSSE_eq_mul_imageMSE`, `literalSSE_ne_imageMSE_counterexample` |
| Eq. (9) (`main.tex:565-574`) | `psnrRatio`, `psnrDiffSqrt`, `psnr`, `psnrRatio_eq_psnrDiffSqrt`, `psnrDiffSqrt_eq_psnr`, `psnrRatio_eq_psnr`, `psnr_strictAnti_mse`, `psnr_zero_mse_lt_of_pos_lt_one` |
| Eq. (10) (`main.tex:578-584`) | `combinedFitness`, `defaultFitness`, `imageFitness`, `combinedFitness_mono`, `combinedFitness_strictMono`, `combinedFitness_mem_Icc`, `defaultFitness_eq_midpoint` |
| Unnumbered `Q` & Eq. (11) (`main.tex:589-602`) | `uqi`, `uqiCorrLit`, `uqiCorr`, `uqiLum`, `uqiContrastLit`, `uqiContrast`, `uqi_eq_lit_prod`, `uqi_eq_std_prod`, `uqiCorrLit_exceeds_one_counterexample`, `uqiContrastLit_le_half`, `uqiCorr_mem_Icc`, `uqiLum_mem_Icc_of_nonneg`, `uqiContrast_mem_Icc`, `uqi_mem_Icc` |
| Eq. (12) (`main.tex:552, 604`) | `ssimLit`, `ssim`, `ssimLit_exceeds_one_counterexample`, `ssim_denom_pos`, `ssim_mem_Ioc`, `ssim_eq_one_iff`, `tendsto_ssim_uqi` |

## Formalization Notes

During formalization of `arXiv:2312.13519` (`main.tex`), six
formula or specification discrepancies were identified, witnessed with compiling Lean proofs under
standard Lean axioms, and paired with standard mathematical repairs or domain guards:

1. **Differential Evolution mutation index notation and binomial crossover overlap — Eqs. (5)–(6) (`main.tex:352, 358-359`)**:
   In Eq. (5) (`main.tex:352`), the printed index list reads `$r_1, r_2, r_1 \in [1, n]$` (a print
   typo for `$r_1, r_2, r_3 \in [1, n]$`) with distinctness `$r_1 \neq r_2 \neq r_3 \neq i$`; the
   formalization models this via `DETriple` enforcing all six pairwise distinctness inequalities on
   `{r₁, r₂, r₃, i}` (requiring DE sub-population size `n₂ ≥ 4`, proved in
   `DETriple.four_le_of_nonempty` and `hfaStep_de_pop_ge_four`). In Eq. (6) (`main.tex:358-359`),
   the printed second branch condition reads `r(j) > C_r or j ≠ random(i)` rather than the De
   Morgan complement `r(j) > C_r and j ≠ random(i)` of the first branch `r(j) ≤ C_r or j = random(i)`.
   Consequently, both literal conditions hold simultaneously whenever `r(j) ≤ C_r` and `j ≠ random(i)`
   (proved by `Papers.arxiv_2312_13519.deCrossover_literal_branches_overlap`). In addition,
   Algorithm 2 (`main.tex:377-408`) omits the greedy selection step of Eq. (7). The formalization
   uses the repaired disjoint crossover `deCrossover` and combines Eqs. (5)–(7) in `deGeneration`.
2. **Unnormalized MSE display vs. prose mean — Eq. (8) (`main.tex:554, 558`)**:
   The prose at `main.tex:554` defines MSE as the *mean* of squared pixel differences, whereas
   Eq. (8) (`main.tex:558`) prints the unnormalized double sum without the `1 / (m * n)` factor.
   Both `literalSSE` and the normalized `imageMSE` are formalized, with the discrepancy witnessed
   on a concrete `2 × 2` image pair by `Papers.arxiv_2312_13519.literalSSE_ne_imageMSE_counterexample`.
3. **Shifted factor of `2` in the UQI factorization — Eq. (11) (`main.tex:597, 601`)**:
   Eq. (11) writes `Q = (2 σ_{uv} / (σ_u σ_v)) * (2 û v̂ / (û^2 + v̂^2)) * (σ_u σ_v / (σ_u^2 + σ_v^2))`,
   placing the factor of `2` in the correlation component rather than the contrast component. While
   the product still equals `Q` (`uqi_eq_lit_prod`), the prose range claims at `main.tex:601`
   (`[-1, 1]` for the first factor and `[0, 1]` for the third) do not hold for the literal factors:
   `Papers.arxiv_2312_13519.uqiCorrLit_exceeds_one_counterexample` constructs `u = v = ![0, 2]`
   with `uqiCorrLit u v = 2 > 1`, and `Papers.arxiv_2312_13519.uqiContrastLit_le_half` proves
   `uqiContrastLit u v ≤ 1 / 2` universally. Moving the factor of `2` to the standard Wang–Bovik
   contrast term (`uqiCorr`, `uqiContrast`) restores all three component ranges (`uqiCorr_mem_Icc`,
   `uqiLum_mem_Icc_of_nonneg`, `uqiContrast_mem_Icc`) and `Q ∈ [-1, 1]` (`uqi_mem_Icc`).
4. **Denominator constant `+ 1` instead of `+ c₁` in SSIM — Eq. (12) (`main.tex:552, 604`)**:
   Eq. (12) prints `((2 û v̂ + c₁)(2 σ_{uv} + c₂)) / ((û^2 + v̂^2 + 1)(σ_u^2 + σ_v^2 + c₂))` with
   `+ 1` in place of `+ c₁` in the first denominator factor. Whenever `c₁ > 1` (including the
   standard 8-bit stabilization constant `c₁ = (0.01 * 255)^2 = 6.5025`), this literal expression
   exceeds `1`, contradicting the stated range `[-1, 1]` at `main.tex:552` (witnessed by
   `Papers.arxiv_2312_13519.ssimLit_exceeds_one_counterexample` with `ssimLit 2 1 u u = 4 / 3`).
   The repaired standard formula `ssim` with `+ c₁` satisfies `-1 < ssim c₁ c₂ u v ≤ 1`
   (`ssim_mem_Ioc`), `ssim c₁ c₂ u v = 1 ↔ u = v` (`ssim_eq_one_iff`), and converges to `uqi u v`
   as `(c₁, c₂) → (0, 0)` (`tendsto_ssim_uqi`).
5. **Shared pixel-order requirement for extraction — Section 4.2 (`main.tex:537-546`)**:
   Section 4.2 describes re-running HFA on the objective `Z` (which depends on both cover and
   steganographic images) to recover the pixel sequence during extraction without specifying how
   the cover image or placement order is shared. In `Steganography.lean`, embedding and extraction
   take an explicit injective placement map `order : Fin L ↪ Fin m × Fin n`, yielding exact
   bit-for-bit recovery (`extractBits_embedBits`, `cipher_extract_embed_roundtrip`), while
   `pixelOrderOfVec` and `stegoObjective` decode continuous HFA candidate vectors
   `x : EuclideanSpace ℝ (Fin (m * n))` into injective placements optimizing `-imageFitness`
   (`imageFitness_hfaStep_ge`, `imageFitness_hfaIterate_monotone`).
6. **`MSE = 0` singularity in PSNR and combined fitness — Eqs. (9)–(10) (`main.tex:565-584`)**:
   Eq. (9) defines `PSNR = 20 log₁₀(MAX_C) - 10 log₁₀(MSE)`, which is singular (`+∞`) when
   `MSE = 0` (exact zero-distortion embedding). In Lean's real-valued totalization
   (`Real.logb 10 0 = 0`), `psnr maxC 0` evaluates to `20 * log₁₀(MAX_C) = psnr maxC 1`
   (`psnr_zero_mse`), which is strictly smaller than `psnr maxC mse` for every `0 < mse < 1`
   (`psnr_zero_mse_lt_of_pos_lt_one`)—including all non-identical 1-LSB embeddings with payload
   length `L < m * n`. Consequently, `stegoObjective` (`-imageFitness`) avoids this totalization
   inversion only on positive-MSE instances where every placement alters at least one pixel
   (`pos_imageMSE_of_lsb_mismatch`), and both `imageFitness_hfaStep_ge` and
   `imageFitness_hfaIterate_monotone` explicitly require `∀ x, 0 < imageMSE ...` (witnessed by
   `nonvacuity_hfa_steganography_pipeline`).
