# The Theoretical Limits of Biometry

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gaëlle Candel, *"The theoretical limits of biometry"* (`arXiv:2312.00019v1`, arXiv cs.CR, 2023).

## Formalization Notes

The notes below record six minor formula and boundary discrepancies and two analytical refinements identified in the compiled LaTeX source (`template.tex`, `arXiv:2312.00019v1`) during formalization, together with their corrected statements and compiling counterexamples in `Papers.arxiv_2312_00019.Counterexamples`.

### 1. Off-by-One Binomial Index in Upper-Tail Identity (`template.tex`, line 779)

- **Source statement**: Preceding Eq. (6) (Section 4.2), the upper-tail probability for a `Bin(k, 1/2)` variable is written as
  $$P\left(D \geq d + 1; \frac{1}{2}\right) = \frac{1}{2^k} \sum_{i=d+1}^k \binom{k}{i+1}.$$
- **Note**: Shifting the lower binomial index from `i` to `i + 1` drops the `i = d + 1` term `\binom{k}{d+1}` and adds the vanishing term `\binom{k}{k+1} = 0`. Equation (6) immediately below (line 787) uses the intended index `\binom{k}{i}`.
- **Formalization and counterexample**: `Papers.arxiv_2312_00019.interGtProb_eq_sum_choose` proves the exact identity with `\binom{k}{i}`. For `k = 2, d = 0`, `Papers.arxiv_2312_00019.erratum_interGtProb_index_shift` verifies that `interGtProb 2 0 = 3 / 4` whereas the shifted sum evaluates to `1 / 4`.

### 2. Reversed Product Exponent in Noiseless Group Acceptance (`template.tex`, line 840)

- **Source statement**: In Eq. (8) (Section 4.3.1), the first line writes
  $$P(\text{Accept all}; p=0, N) = \prod_{i=1}^N 1 \times P\left(D > 0; p = \frac{1}{2}\right)^{N - i - 1}.$$
- **Note**: From Eq. (7) (line 822), the `i`-th factor carries exponent `i - 1`, whose sum over `i = 1, \dots, N` is `\sum_{i=1}^N (i - 1) = \frac{N^2 - N}{2}`, matching lines 841–844 of Eq. (8). Writing `N - i - 1` instead sums to `(N^2 - 3N) / 2` (differing from `(N^2 - N) / 2` by `-N`).
- **Formalization and counterexample**: `Papers.arxiv_2312_00019.acceptAllProb_zero_eq` proves `acceptAllProb k 0 N = (1 - 1 / 2 ^ k) ^ (N * (N - 1) / 2)`. For `k = 1, N = 2`, `Papers.arxiv_2312_00019.erratum_proba_zero_exponent` verifies that `acceptAllProb 1 0 2 = 1 / 2`, whereas the `N - i - 1` product evaluates to `1` under truncating `ℕ` subtraction and `2` under `ℤ` subtraction.

### 3. Binomial Upper Argument in `a_d` (`template.tex`, line 891)

- **Source statement**: Following Eq. (10) (Section 4.4), the inter-user tail factor `a_d` is written as
  $$a_d = \frac{1}{2^k} \sum_{i=d+1}^k \binom{d}{i}.$$
- **Note**: Since `i \ge d + 1 > d`, every term `\binom{d}{i}` is identically zero; the upper argument should be the template bit length `k`, i.e., `\binom{k}{i}` as in Eq. (6) (line 787).
- **Formalization and counterexample**: `Papers.arxiv_2312_00019.interGtProb_eq_sum_choose` and `Papers.arxiv_2312_00019.acceptAllProb_eq_prod_sum` use `\binom{k}{i}`. For `k = 2, d = 0`, `Papers.arxiv_2312_00019.erratum_product_binom_arg` verifies that `interGtProb 2 0 = 3 / 4` whereas the `\binom{d}{i}` expression evaluates to `0`.

### 4. Overlapping Endpoints and Exponent Mismatch in Sub-Product Bounds (`template.tex`, lines 909–916)

- **Source statement**: Given grid points `[n_0 = 1, n_1, n_2, \dots, n_z = N \mid n_i < n_{i+1}]`, Section 4.4 decomposes
  $$P(\text{Accept all}) = \prod_{i=0}^{z-1} \prod_{j=n_i}^{n_{i+1}} f(j)$$
  and states in Eq. (11):
  $$\prod_{i=0}^{d-1} f(n_{i+1})^{n_{i+1} - n_i} \leq P(\text{Accept all}) \leq \prod_{i=0}^{d-1} f(n_i)^{n_{i+1} - n_i}.$$
- **Note**: First, closed sub-products `\prod_{j=n_i}^{n_{i+1}} f(j)` double-count every interior grid point `n_1, \dots, n_{z-1}` and contain `n_{i+1} - n_i + 1` factors rather than `n_{i+1} - n_i`. Second, with `n_0 = 1` and `n_z = N`, the exponents `n_{i+1} - n_i` sum to `N - 1` rather than `N`, dropping `f(1)` from the product and violating the lower bound (and the outer upper limit is printed as `d - 1` rather than `z - 1`). Partitioning `\{1, \dots, N\}` into half-open blocks `[n_i, n_{i+1})` with `1 = n_0 < n_1 < \dots < n_z = N + 1` restores exact equality and two-sided bounds.
- **Formalization and counterexample**: `Papers.arxiv_2312_00019.acceptAllProb_partition_bounds` proves the two-sided inequality over half-open grids `1 = n_0 < n_1 < \dots < n_z = N + 1`. For `k = 2, N = 2, p = 1/2` (`n = [1, 2]`), `Papers.arxiv_2312_00019.erratum_approx_product_overlap` verifies that the stated lower bound `5 / 16` exceeds `acceptAllProb 2 halfProb 2 = 15 / 64`, and for `z = 2, N = 3` (`n = [1, 2, 3]`) the overlapping closed product differs from `acceptAllProb 2 halfProb 3`.

### 5. Strict Inequality Boundary in `FNIR_n < P(D > thr, p)` (`template.tex`, lines 1048, 1056)

- **Source statement**: Section 5.2.1 and Eq. (12) state the strict inequality
  $$FNIR_n < P(D > thr, p) \leq \beta.$$
- **Note**: Because `FNIR_n = P(D > thr, p) \cdot P(D > thr, 1/2)^{N-1}` and `0 \le P(D > thr, 1/2) \le 1`, the non-strict inequality `FNIR_n \le P(D > thr, p)` holds unconditionally, whereas strict inequality fails with equality `0 = 0` whenever `thr \ge k` or `p = 0`, and with equality when `N \le 1`.
- **Formalization and counterexample**: `Papers.arxiv_2312_00019.fnirNone_le_binomGtProb` proves the non-strict bound and `Papers.arxiv_2312_00019.fnirNone_lt_binomGtProb_iff` proves `fnirNone k p N thr < binomGtProb k p thr ↔ thr < k ∧ 0 < (p : ℝ) ∧ 2 ≤ N`. For `k = 2, N = 2, p = 1/2, thr = 2`, `Papers.arxiv_2312_00019.erratum_fnir_n_strict_boundary` verifies `fnirNone 2 halfProb 2 2 = 0 = binomGtProb 2 halfProb 2`.

### 6. Strict Inequality Boundary in `FNIR_i(thr) < FNIR_i^\infty` (`template.tex`, line 1083)

- **Source statement**: Section 5.2.2 writes
  $$FNIR_i = FNIR_i(thr) < FNIR_i(thr=k) = FNIR_i^{\infty}.$$
- **Note**: Non-strict monotonicity `FNIR_i(thr) \le FNIR_i(k)` holds for all `thr : ℕ`, whereas strict inequality fails with equality when `thr \ge k` (including `thr = k` itself), `p = 0`, or `N \le 1`.
- **Formalization and counterexample**: `Papers.arxiv_2312_00019.fnirConfusion_le_fnirConfusionInf` proves the non-strict bound and `Papers.arxiv_2312_00019.fnirConfusion_lt_fnirConfusionInf_iff` proves `fnirConfusion k p N thr < fnirConfusionInf k p N ↔ thr < k ∧ 0 < (p : ℝ) ∧ 2 ≤ N`. For `k = 2, N = 2, p = 1/2, thr = 2`, `Papers.arxiv_2312_00019.erratum_fnir_i_strict_boundary` verifies equality `fnirConfusion 2 halfProb 2 2 = fnirConfusionInf 2 halfProb 2`.

### 7. Exact Weight Sum `\sum_{d=0}^{k-1} w_d = 1 - p^k` (`template.tex`, line 889)

- **Source statement**: Following Eq. (10) (Section 4.4), the intra-user weights `w_d = \binom{k}{d} p^d (1 - p)^{k-d}` are accompanied by the claim `\sum_{d=0}^{k-1} w_d = 1`.
- **Note**: Because the `d = k` term `w_k = p^k` is excluded from the sum over `0 \le d \le k - 1` (since `a_k = 0`), the exact sum is `1 - p^k`, and consequently `userRecogProb k p 1 = 1 - p^k`.
- **Formalization**: `Papers.arxiv_2312_00019.sum_intraWeight_range` proves `∑ d ∈ Finset.range k, intraWeight k p d = 1 - (p : ℝ) ^ k`.

### 8. Exact Small-`\alpha` Cutoff and `N = 47 \to 48` Crossover at `\alpha = 0.4` (`template.tex`, Section 3.3.2, lines 601–616)

- **Source statement**: Section 3.3.2 states that `-\frac{1}{2\log(1-\alpha)} > 1` for `\alpha < 40\%` and writes `x_{\alpha=0.4} = -\frac{N}{2\log(1-0.4)} + 1 \approx N + 1 > N`.
- **Note**: Solving `-\frac{1}{2\log(1-\alpha)} \ge 1` yields the exact cutoff `\alpha \le 1 - \exp(-1/2) \approx 39.35\%`. At `\alpha = 0.4`, `-\frac{1}{2\log(1-0.4)} \in (46/47, 47/48)`, so `x_{\alpha=0.4} > N` holds for `N \le 47` and reverses to `x_{\alpha=0.4} < N` for `N \ge 48`.
- **Formalization**: `Papers.arxiv_2312_00019.analysis_small_alpha_ratio` proves both the exact `\alpha \le 1 - \exp(-1/2)` threshold (under which `N + 1 < x` and `N^2 < x * N`) and the `N \le 47` versus `N \ge 48` crossover at `\alpha = 2 / 5`.

## Source & Attribution

- **Title**: *The theoretical limits of biometry*
- **Author(s)**: Gaëlle Candel
- **Copyright**: Copyright © 2023 Gaëlle Candel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.00019 (`arXiv:2312.00019v1`); arXiv cs.CR (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, theorems, lemmas, and counterexamples in this formalization are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms and zero `sorry`s.

- **Analytical coverage**: Every mathematical definition, derivation, inequality, probability identity, monotonicity property, Gaussian quantile equivalence, search-algorithm soundness and termination proof, and numerical milestone across Sections 2–6 of `template.tex` (`arXiv:2312.00019v1`) is formalized with complete proofs. Six minor formula and boundary discrepancies and two analytical refinements in the source text are documented in `## Formalization Notes` with amended statements and concrete counterexamples in `Papers.arxiv_2312_00019.Counterexamples`.
- **Empirical plots and numerical simulation tables**: Section 6 (Figures 1–6 and Tables 1–3) reports numerical evaluations and degree-3 least-squares polynomial fits (`A(p)`, `B(p)`) obtained via external numerical simulation and local search; these empirical plots and fitted tables are outside the scope of symbolic theorem proving, while the exact reciprocal linear transformation (`A_p = 1 / a_p`, `B_p = -b_p / a_p`), polynomial intercept evaluations (`A(0) = 2.17`, `B(0) = 12.1`), and logarithmic capacity bounds are formally proved.
- **Canonical carriers**: Binary biometric templates and probes are modeled on `Fin k → Bool` equipped with `hammingDist` (`Mathlib.InformationTheory.Hamming`) and uniform Bernoulli product measures `ProbabilityTheory.bernoulliHomMeasure` (`PaperLib.Probability.Percolation.BernoulliProduct`); discrete Hamming-distance laws use Mathlib's `ProbabilityTheory.binomial` (`Bin(k, p)`) and `PaperLib.Probability.Distributions.BinomialSampling`; Gaussian tail thresholds use `ProbabilityTheory.gaussianReal` and `MeasureTheory.Measure.quantile` (`TauCeti.Probability.Quantile`, `TauCeti.Probability.Distributions.Gaussian.Cdf`).

## Paper-to-Module Mapping

| Source Location | Mathematical Content | Lean Module & Declarations |
|:--- |:--- |:--- |
| Section 2 (`template.tex:255–279`) | Inter-user vs. intra-user sample pair counts `(n(n-1)/2) k^2` vs. `n \binom{k}{2}` and their ratio `(n-1)k / (k-1)` | `Papers.arxiv_2312_00019.NoisyMatching` (`sample_pair_counts_ratio`) |
| Section 3.1 (`template.tex:325–375`, Eq. (1)) | Exact birthday no-collision and collision probabilities `1 - \frac{D!}{(D-N)! D^N}`, equivalence with uniform template sampling on `Fin N → Fin D` and `Fin N → Template k`, and the `N = 30, D = 365` (`> 70%`) example | `Papers.arxiv_2312_00019.Defs` (`Template`, `templateMeasure`, `birthdayNoCollisionProb`, `birthdayCollisionProb`), `Papers.arxiv_2312_00019.Birthday` (`uniformOn_injective_fin_eq`, `uniformOn_not_injective_fin_eq`, `template_noCollision_prob_eq`, `template_collision_prob_eq`, `birthdayCollisionProb_365_30_gt`) |
| Section 3.2 (`template.tex:376–540`, Eqs. (2)–(3), Section 3.2.3) | Log descending factorial sum, integral bounds `f_{low}(T, N)` and `f_{up}(T, N)`, partial derivatives with respect to `N` and `T`, monotonicity, and approximation gap `\Delta(T, N)` bounds | `Papers.arxiv_2312_00019.Defs` (`fLow`, `fUp`, `logProbLow`, `logProbUp`, `logBoundGap`), `Papers.arxiv_2312_00019.Birthday` (`log_descFactorial_eq_sum_Icc`, `integral_log_eq`, `fLow_le_sum_log`, `sum_log_le_fUp`, `logProbLow_le_log_birthdayNoCollisionProb`, `log_birthdayNoCollisionProb_le_logProbUp`, `hasDerivAt_logProbLow_N`, `hasDerivAt_logProbLow_T`, `hasDerivAt_logProbUp_N`, `hasDerivAt_logProbUp_T`, `logBoundGap_eq`, `logBoundGap_pos`, `logBoundGap_le_div_succ`, `exp_logBoundGap_at_hundred`) |
| Section 3.3 (`template.tex:541–677`, Eqs. (4)–(5)) | Scaled parameterization `T = x N`, collision-tolerance threshold `x > -\frac{N}{2 \log(1-\alpha)} + 1`, `N^2` (`2k`-bit) regime analysis, anti-collision bit bound `k_\alpha > 2 \log_2 N - 1 - \log_2 \alpha`, and `N = 10^{10}` storage milestones (`66`/`79` bits, `76.8`/`92.0` GB) | `Papers.arxiv_2312_00019.Defs` (`scaledLogProbLow`), `Papers.arxiv_2312_00019.Birthday` (`logProbLow_mul_eq_scaledLogProbLow`, `scaledLogProbLow_gt`, `birthdayCollisionProb_lt_of_gt_ratio`, `analysis_small_alpha_ratio`, `anti_collision_bits_bound`, `extra_bits_alpha_1e_neg4`, `bits_and_storage_earth_pop`) |
| Sections 4.1–4.3 (`template.tex:710–872`, Eqs. (6)–(9)) | Generative `Bin(k, p)` intra-user and `Bin(k, 1/2)` inter-user Hamming laws under coordinatewise XOR noise, single-user strict nearest-neighbor recognition probability `P(u; p, n)`, group acceptance product `P(\text{Accept all}, p, N)`, and noiseless `p = 0` specialization | `Papers.arxiv_2312_00019.Defs` (`noisyProbe`, `binomEqProb`, `binomGtProb`, `intraWeight`, `interGtProb`, `userRecogProb`, `acceptAllProb`), `Papers.arxiv_2312_00019.NoisyMatching` (`hasLaw_hammingDist_noisyProbe`, `hasLaw_hammingDist_templateMeasure`, `prob_strict_nearest_neighbor_eq_userRecogProb`, `acceptAllProb_eq_prod_sum`, `acceptAllProb_zero_eq`, `log_acceptAllProb_zero_bounds`) |
| Section 4.4 & Section 6.1 (`template.tex:873–968`, `1200–1257`, Eqs. (10)–(11)) | Antitonicity of `f(i)`, coarse product bounds, non-overlapping sub-product interval bounds over grids `1 = n_0 < \dots < n_z = N + 1`, and monotonicity in `N`, `p`, and `k` | `Papers.arxiv_2312_00019.Defs` (`stepFactor`), `Papers.arxiv_2312_00019.NoisyMatching` (`antitoneOn_stepFactor`, `acceptAllProb_coarse_bounds`, `acceptAllProb_partition_bounds`, `antitoneOn_acceptAllProb_N`, `antitone_acceptAllProb_p`, `monotone_interGtProb_k`, `monotone_acceptAllProb_zero_k`, `exists_nontrivial_acceptAllProb`) |
| Sections 5.1–5.3 (`template.tex:984–1182`, Eqs. (12)–(13), Algorithm 1) | Generative event laws for `FNIR_n`, `FNIR_i`, `FPIR`, and `N^-`-transaction error rates, upper bounds and strict/non-strict boundary characterizations, linearized Bernoulli bounds, standard normal tail quantile equivalence, and soundness and termination of Algorithm 1 | `Papers.arxiv_2312_00019.Defs` (`fnirNone`, `fnirConfusion`, `fnirConfusionInf`, `fpir`, `unenrolledBatchErrorProb`, `stdNormalUpperInv`, `fpirNormalThresholdBound`, `fnirOptThreshold`, `searchFrom`), `Papers.arxiv_2312_00019.OpenWorld` (`prob_no_return_eq_fnirNone`, `prob_false_positive_eq_fpir`, `prob_unenrolled_batch_eq`, `fnirNone_le_binomGtProb`, `fnirNone_lt_binomGtProb_iff`, `fnirConfusion_le_fnirConfusionInf`, `fnirConfusion_lt_fnirConfusionInf_iff`, `fpir_le_mul_binomLeProb`, `unenrolledBatchErrorProb_le_mul_binomLeProb`, `measureReal_Ioi_stdNormalUpperInv`, `gaussian_fpir_tail_lt_iff`, `searchFrom_sound`, `exists_fuel_searchFrom_terminates`) |
| Sections 6.1 & 6.3 (`template.tex:1216–1220`, `1290–1353`) | Reciprocal slope-intercept transformation `A_p = 1 / a_p`, `B_p = -b_p / a_p`, polynomial intercept evaluations `A(0) = 2.17`, `B(0) = 12.1`, and `k = 40` capacity logarithm `6 < \log_{10}(2^{20}) < 6.1` | `Papers.arxiv_2312_00019.Defs` (`slopePolyA`, `interceptPolyB`), `Papers.arxiv_2312_00019.OpenWorld` (`reciprocal_linear_relation`, `slopePolyA_zero`, `interceptPolyB_zero`, `log10_two_pow_twenty_bounds`) |
| Formalization notes (`template.tex:779, 840, 891, 909–916, 1048, 1056, 1083`) | Compiling counterexamples on canonical carriers witnessing the six statement discrepancies in `## Formalization Notes` | `Papers.arxiv_2312_00019.Counterexamples` (`erratum_interGtProb_index_shift`, `erratum_proba_zero_exponent`, `erratum_product_binom_arg`, `erratum_approx_product_overlap`, `erratum_fnir_n_strict_boundary`, `erratum_fnir_i_strict_boundary`) |
