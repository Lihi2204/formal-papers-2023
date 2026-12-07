# SALSA VERDE: A Machine Learning Attack on Learning With Errors with Sparse Small Secrets (`arXiv:2306.11641`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical constructions, lattice-preprocessing
invariances, secret-recovery distinguishers, `NoMod` characterization, variance and Gaussian
scaling-law analysis, and dimension/Hamming/combinatorial reductions in *SALSA VERDE: a machine
learning attack on Learning With Errors with sparse small secrets* (`arXiv:2306.11641`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *SALSA VERDE: a machine learning attack on Learning With Errors with sparse small secrets*
- **Author(s)**: Cathy Yuanchen Li, Jana Sotáková, Emily Wenger, Zeyuan Allen-Zhu, Francois Charton, Kristin Lauter
- **Copyright**: Copyright © 2023 Cathy Yuanchen Li, Jana Sotáková, Emily Wenger, Zeyuan Allen-Zhu, Francois Charton, Kristin Lauter (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.11641 (`arXiv:2306.11641v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The source preprint (`main.tex`, 985 compiled lines) is primarily
an experimental machine-learning cryptanalysis paper presenting empirical transformer training and
lattice-reduction benchmarks together with prose mathematical constructions, algebraic identities,
and a theoretical scaling-law derivation (the source contains no formal LaTeX theorem
environments). This package formalizes every mathematical definition, algebraic invariance,
statistical variance/Gaussian concentration derivation, and combinatorial reduction stated in the
compiled source under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical transformer training runs, `fplll` BKZ
timings, and LWE Estimator experimental tables (Tables 1–16 and Figures 1–4) are computational
experiments outside the scope of deductive proof.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2306_11641.Defs` | Binary/ternary secrets, sparsity `h / n`, LWE samples and batches bridged to `Cslib.Crypto.LWE.publicMatrix`, and `NoMod` definitions |
| `Papers.arxiv_2306_11641.Preprocessing` | PICANTE/VERDE `2n × 2n` lattice basis matrices, unimodular equivalence and lattice-span/covolume preservation of `Λ'_i`, block reduction identities, secret preservation and error variance scaling, column permutation trick, and base-`B` two-token encoding |
| `Papers.arxiv_2306_11641.SecretRecovery` | Single-bit distinguisher invariance and `0.3q` separation on `(0.3q, 0.7q)`, coordinate-swap and `±c` two-bit distinguishers, two-class vs. `2^h` ternary recovery reduction, and exact `NoMod` wrap-around equivalence |
| `Papers.arxiv_2306_11641.ScalingLaw` | Continuous and discrete uniform variance, binary/ternary dot-product variance equivalence, Cauchy–Schwarz standard-deviation subadditivity, Gaussian `erf(1/√2) ∈ (0.68, 0.69)` concentration bound, and `h ≤ 3`, `h ≤ 3 / α^2` scaling laws |
| `Papers.arxiv_2306_11641.Reductions` | Dimension reduction, displayed bit-flip Hamming-weight reduction identity and exact weight-change characterization, with-replacement vs. hypergeometric without-replacement kick-out probabilities, and geometric expected attack cost `C / p` |
| `Papers.arxiv_2306_11641.Witnesses` | Unconditional concrete non-degenerate witnesses on `q = 3329`, `ω = 10`, and `n = 256, h = 8, k = 2` |
| `Papers.arxiv_2306_11641` | Top-level umbrella re-exporting all submodules |

## Source-to-Lean Correspondence

| Source location (`main.tex`) | Mathematical statement | Lean declaration(s) in `Papers.arxiv_2306_11641` |
| :--- | :--- | :--- |
| §1 (`L141–146`), §3 (`L328–331`) | LWE sample/batch relation `b ≡ A s + e (mod q)`, binary/ternary secrets, sparsity `h / n`, `∑ s_i^2 = h` | `LweSample`, `LweBatch`, `LweBatch.publicMatrix_eq`, `IsBinarySecret`, `IsTernarySecret`, `secretSparsity`, `sum_sq_eq_hammingNorm_of_isTernary` |
| §2 (`L229–241`) | PICANTE `Λ_i` vs. VERDE row-reordered `Λ'_i`: unimodular equivalence, same `ℤ`-lattice, covolume `\|ω q\|^n`, `[R \| C] Λ_i = [C \| R] Λ'_i = [ω R \| R A + q C]` | `picanteLatticeMatrix`, `verdeLatticeMatrix`, `blockSwapMatrix_mul_self`, `abs_det_blockSwapMatrix`, `verdeLatticeMatrix_eq_blockSwap_mul_picante`, `det_picanteLatticeMatrix`, `abs_det_verdeLatticeMatrix`, `rowSpan_verdeLatticeMatrix_eq_picante`, `rowBlockPair_mul_picanteLatticeMatrix`, `rowBlockPair_mul_verdeLatticeMatrix` |
| §2 (`L236, L241`) | Preprocessed batch `(R A + q C, R b) mod q` keeps secret `s`, maps error `e ↦ R e`, error `ℓ²` bound and variance `(∑ R_{kj}^2) σ_e^2` | `preprocessBatch_A_eq`, `preprocessBatch_satisfies`, `abs_preprocessedError_le_l2`, `variance_preprocessedError` |
| §2 (`L294`) | Base-`B = ⌈q / d⌉` two-token representation (`d ∈ {8, 16}`) | `baseB`, `baseTwoTokenDecode_encode`, `baseTwoTokenEncode_bounds` |
| §2 (`L312, L318`) | Single-bit distinguisher `(a + K e_i) · s - a · s = K s_i`; `0.3q` centered gap for `K ∈ (0.3q, 0.7q)` | `dotProduct_add_basis_sub`, `singleBitDistinguisher_eq_of_zero`, `singleBitDistinguisher_eq_iff_zero_of_ternary`, `singleBitDistinguisher_gap_of_range` |
| §3 (`L334–339`) | Two-bit distinguisher (coordinate swap & `±c` shift), `2^h` naive ternary candidates vs. `2` opposite guesses `±g` | `dotProduct_swapCoords_sub`, `swapCoords_invariance_of_eq`, `swapCoords_ne_of_ternary_ne`, `dotProduct_shiftPair_sub`, `shiftPair_invariance_of_eq`, `shiftPair_ne_of_ternary_ne`, `ternary_two_class_recovery`, `ternaryWithSupportEquiv`, `natCard_ternary_with_support` |
| §5 (`L491–494`) | Centered residual `x = a · s - b = kq - e`; for `\|e\| < q/2`, `\|x\| < q/2` iff zero modular wrap-around (`k = 0`) | `exists_unique_wraparound_of_satisfies`, `isNoMod_iff_no_wraparound`, `noModResidual_eq_neg_error_of_isNoMod`, `isNoMod_iff_centered_sum_lt_half`, `noModFraction_mem_Icc` |
| §5 (`L529`) | Column permutation trick `(A Π, b)` with secret `s ∘ Π` preserves LWE, error, binary/ternary class, and `h`; `Π⁻¹` recovers `s` | `permuteSecret_inv_left`, `permuteBatch_satisfies_iff`, `hammingNorm_permuteSecret`, `isBinarySecret_permuteSecret_iff`, `isTernarySecret_permuteSecret_iff` |
| §4 (`L413–414`), §6 (`L542–543`) | Uniform standard deviation `q / √12` on `[0, q)`, `αq / √12` on `[0, αq)`, and discrete uniform variance `(q^2 - 1) / 12` | `variance_uniform_zero_q`, `stddev_uniform_zero_q`, `stddev_uniform_zero_alpha_q`, `reductionFactor_uniform_alpha`, `variance_discreteUniform_range` |
| §6 (`L538, L545`) | Dot-product variance `h σ_a^2` (identical for binary and ternary secrets), noisy residual variance `h σ_a^2 + σ_e^2`, and triangle bound `σ(X - E) ≤ √h σ_a + σ_e` | `variance_dotProduct_of_uncorrelated`, `variance_dotProduct_of_isTernary`, `stddev_dotProduct_of_isTernary`, `variance_dotProduct_binary_eq_ternary`, `sq_covariance_le_mul_variance`, `stddev_sub_le_add_stddev`, `variance_noisyResidual_of_uncorrelated` |
| §6 (`L537`) | Gaussian `[-σ, σ]` mass `erf(1/√2) ∈ (0.68, 0.69)` (`> 67%`) and recoverability equivalence `σ ≤ q/2 ↔ P(\|X\| ≤ q/2) ≥ erf(1/√2)` | `gaussianReal_Icc_symm_eq_erf`, `gaussianReal_one_sigma_eq_erf`, `gaussianReal_half_q_iff_sigma_le`, `erf_inv_sqrt_two_bounds`, `sixty_seven_percent_lt_erf_inv_sqrt_two` |
| §6 (`L539–545`) | Recoverability scaling laws `σ_a ≤ q / (2√h)`, `h ≤ 3`, `h ≤ 3 / α^2`, `1 / α^2` scaling factor, and concrete `α ∈ {0.6, 0.55, 0.5, 0.45}` values | `scalingLaw_iff_sigma_le`, `scalingLaw_iff_h_le`, `scalingLaw_uniform_le_three`, `scalingLaw_restricted_alpha`, `scalingLaw_maxH_scale_inv_sq`, `scalingLaw_salsa_alpha_values` |
| App. A.5 (`L769`) | Dimension reduction removing true zero indices `Z` preserves LWE and `h` in dimension `n - \|Z\|` | `card_dimReduceIndex`, `dimReduce_dotProduct`, `dimReduce_preserves_lwe`, `dimReduce_hammingNorm` |
| App. A.5 (`L775–780`) | Hamming bit-flip reduction `a' · s' = a · s - ∑_{i ∈ S} a_i`, error preservation, weight decreases iff `2 k₁ > \|S\|` | `flipSecret_involutive`, `isBinarySecret_flipSecret`, `hammingReduce_dotProduct`, `flipSample_satisfies`, `hammingNorm_flipSecret_add`, `hammingNorm_flipSecret_int`, `hammingNorm_flipSecret_lt_iff`, `hammingNorm_flipSecret_eq_iff` |
| App. A.6 (`L786–788`) | Kick-out probability `((n - h) / n)^k` (with replacement) vs. `C(n - h, k) / C(n, k)` (without replacement), strict comparison, and geometric expected cost `C / p` | `prob_all_zero_withReplacement`, `prob_all_zero_withoutReplacement`, `choose_div_choose_le_pow`, `choose_div_choose_lt_pow`, `expected_trials_geometric`, `expected_cost_geometric` |

## Modeling Notes

- **Residual sign in `NoMod` (§5, `main.tex:492–493`)**: With `b ≡ a · s + e (mod q)` (`main.tex:142`)
  and `x = a · s - b` (`main.tex:492`), the zero-wrap-around value is `x = -e`, which has the same
  magnitude `|x| = |e|` and yields the exact equivalence `|x| < q / 2 ↔ k = 0` whenever
  `|e| < q / 2`.
- **Standard deviation of `x = a · s - e` (§6, `main.tex:538`)**: For uncorrelated `a · s` and `e`,
  the exact variance is `h σ_a^2 + σ_e^2` (so `σ_x = √(h σ_a^2 + σ_e^2)`), while the paper's
  heuristic bound `σ_x ≤ √h σ_a + σ_e` holds universally via `stddev_sub_le_add_stddev` even
  without independence.
- **Concrete scaling-law values (§6, `main.tex:543`)**: Evaluating `3 / α^2` at
  `α ∈ {0.6, 0.55, 0.5, 0.45}` yields the exact rationals `25/3 ≈ 8.33`, `1200/121 ≈ 9.92`, `12`,
  and `400/27 ≈ 14.81`, matching the nearest integers `8, 10, 12, 15` reported in prose.
- **With-replacement vs. without-replacement kick-out probability (App. A.6, `main.tex:787`)**:
  The formula `p = ((n - h) / n)^k` is exact when `k` coordinates are sampled independently with
  replacement (`prob_all_zero_withReplacement`), and strictly upper-bounds the exact hypergeometric
  probability `C(n - h, k) / C(n, k)` of sampling `k` distinct coordinates without replacement
  whenever `k ≥ 2` and `0 < h ≤ n - k` (`choose_div_choose_lt_pow`).

## Upstream Libraries Used

- **CslibFrontier**: `Cslib.Crypto.LWE.publicMatrix` (`CslibFrontier.Crypto.Computational.LWE.Basic`).
- **TauCeti**: `TauCeti.Probability.uniformMeasure`, `TauCeti.Probability.variance_id_uniformMeasure`,
  `TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one`,
  `TauCeti.Probability.cdf_gaussianReal_zero_one`, `TauCeti.Real.erf`,
  `TauCeti.Probability.hypergeometricMeasure`, `Finset.map_card_inter_uniformOn_powersetCard`,
  `TauCeti.Probability.integral_id_map_cast_geometricMeasure`,
  `TauCeti.ZMod.valMinAbs_intCast_of_two_mul_natAbs_lt`, `Equiv.hammingNorm_comp`.
- **Mathlib**: `ZMod.valMinAbs`, `hammingNorm`, `Matrix.fromBlocks`,
  `Matrix.det_fromBlocks_zero₂₁`, `Matrix.abs_det_submatrix_equiv_equiv`,
  `ProbabilityTheory.variance`, `ProbabilityTheory.covariance`, `ProbabilityTheory.gaussianReal`,
  `ProbabilityTheory.uniformOn`, `ProbabilityTheory.geometricMeasure`, `Real.pi_gt_d4`,
  `Real.pi_lt_d4`.
