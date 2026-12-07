# Early-Stopped Technique for BCH Decoding Algorithm Under Tolerant Fault Probability

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2306.08533v4`, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external custom axioms.

## Formalization Notes

The following statement discrepancies and parameter-convention notes were identified while
formalizing the compiled source `esbm010821.tex`
(`arXiv:2306.08533v4`). Each item is paired with both an amended statement and a compiling
counterexample on canonical carriers inside `namespace Papers.arxiv_2306_08533`.

1. **Shortened window length `$t - l_u - 1$` in `Condition 1` (`esbm010821.tex`, Section 2, line 101)**
   - **Source text (`arXiv:2306.08533v4`)**: `Condition 1` states that after the $u$-th iteration
     of the Berlekamp--Massey algorithm with register length $l_u$, any discrepancies in the next
     $t - l_u - 1$ iterations are zero.
   - **Formalization note**: Consistent with Chen (`IEEE Trans. Inf. Theory` 27(2), 1981) and
     `Condition 2` on line 103 ($t + v$ total iterations), certifying exact error-locator recovery
     at register length $v = l_u \le t$ requires vanishing discrepancies up to step $t + l_u$
     ($t + l_u - u$ subsequent standard BM steps, or $\lceil(t + l_u + 1)/2\rceil - u$ even-step
     binary BM iterations). Over $\mathrm{GF}(2^3)$ ($n = 7, t = 2$) with weight-$2$ error
     $e = (1, 1, 0, 0, 0, 0, 0)$, at $u = 1$ (and $u = 2$) one has $l_u = 1$ and
     $t - l_u - 1 = 0$, yet `berlekampMasseyDisc S 2 ≠ 0` and stopping prior to step $t + 1 = 3$
     fails to recover `errorLocatorPoly α e` or the transmitted codeword.
   - **Lean declarations**: `Condition1Window`, `condition1Window_certification`,
     `BinaryCondition1Window`, `binaryCondition1Window_certification`, and counterexample
     `not_condition1_short_window_of_t_sub_l_sub_one` (`ChenLiuDecoding.lean`).

2. **Reversed BCH code inclusion `$\zeta^{v+\kappa} \subset \zeta$` in `Heuristic 1` and Equation (1) (`esbm010821.tex`, Sections 2.1–2.2, lines 107, 110, 113)**
   - **Source text (`arXiv:2306.08533v4`)**: `Heuristic 1` writes $\zeta^{v+\kappa} \subset \zeta$
     for a BCH code $\zeta$ of minimum distance $d \ge 2t + 1$ and a relaxed code
     $\zeta^{v+\kappa}$ of minimum distance $d_s \ge v + \kappa$ with $v + \kappa \le 2t$, and
     lines 110 and 113 consider $c \in \zeta^{v+\kappa} - \zeta$.
   - **Formalization note**: Literal subcode inclusion $\zeta^{v+\kappa} \subseteq \zeta$ makes
     the set difference $\zeta^{v+\kappa} \setminus \zeta$ empty (`sdiff_eq_empty_of_le`). In
     algebraic coding theory, relaxing the designed distance of a narrow-sense BCH code from
     $2t + 1$ to $\delta_s \le 2t + 1$ removes parity-check roots and yields the **supercode**
     inclusion $\zeta \subseteq \zeta^{\delta_s}$ (`narrowSenseBCHCode_supercode_le`), for which
     $\zeta^{\delta_s} \setminus \zeta$ is nonempty and Equation (1)'s subtraction identity holds
     with nonnegative summands.
   - **Lean declarations**: `sdiff_eq_empty_of_le`, `narrowSenseBCHCode_supercode_le`,
     `codeDiffShellProb_eq_sub`, `familyMalfunctionShellProb_eq_sum_sub`,
     `exists_narrowSenseBCH_strict_supercode_fin_seven` (`MalfunctionPartitions.lean`), and
     `bch31_nested_tower_params` (`GF32Benchmark.lean`).

3. **Translation distance typo `$d(r, c) = d(\xi, c)$` in `Heuristic 2` (`esbm010821.tex`, Section 2.1, line 108)**
   - **Source text (`arXiv:2306.08533v4`)**: For $r = c + \xi$, line 108 writes
     $d(r, c) = d(\xi, c)$.
   - **Formalization note**: Translation invariance of Hamming distance gives
     $d_{\mathrm{H}}(c + \xi, c) = d_{\mathrm{H}}(\xi, 0) = \mathrm{wt}_{\mathrm{H}}(\xi)$
     (`hammingDist_add_right_eq_hammingNorm`), whereas $d_{\mathrm{H}}(c + \xi, c) = d_{\mathrm{H}}(\xi, c)$
     fails for every nonzero codeword $c \ne 0$ (for example on `repetitionCode (ZMod 2) (Fin 3)`
     at $\xi = 0$ and at $\xi = (1, 0, 0)$). When comparing $r = c_{\mathrm{tx}} + \xi$ against a
     distinct codeword $c' \ne c_{\mathrm{tx}}$, linearity gives
     $d_{\mathrm{H}}(c_{\mathrm{tx}} + \xi, c') = d_{\mathrm{H}}(\xi, c' - c_{\mathrm{tx}})$.
   - **Lean declarations**: `hammingDist_add_right_eq_hammingNorm`, `hammingDist_add_sub_eq`,
     `hammingDist_add_zero_ne_hammingDist_zero_of_ne_zero`, and counterexample
     `not_hammingDist_add_eq_hammingDist_err` (`MalfunctionPartitions.lean`).

4. **Omitted derivative in the Bregman expansion of `$E(\lambda, \varepsilon)$` in Equation (6) (`esbm010821.tex`, Section 2.2, line 136)**
   - **Source text (`arXiv:2306.08533v4`)**: Line 136 prints
     $E(\lambda, \varepsilon) = H(\varepsilon) + (\lambda - \varepsilon)H(\varepsilon) - H(\lambda)$
     above the binary KL divergence formula on line 137.
   - **Formalization note**: The middle coefficient is the derivative
     $H_2'(\varepsilon) = \log_2((1 - \varepsilon)/\varepsilon)$ of base-$2$ binary entropy rather
     than $H_2(\varepsilon)$ itself; replacing $H_2'(\varepsilon)$ by $H_2(\varepsilon)$ fails at
     $(\lambda, \varepsilon) = (1/2, 1/4)$.
   - **Lean declarations**: `relEntropyRate_eq_bregman_deriv`,
     `relEntropyRate_eq_bregman_deriv_hasDerivAt`, and counterexample
     `relEntropyRate_missing_deriv_counterexample` (`FaultApproximations.lean`).

5. **Sign inversion for `$\lambda_2 \le \varepsilon$` and summation upper limit `$s \le t - \kappa$` vs. `$s \le t$` in Equations (4)–(5) (`esbm010821.tex`, Section 2.2, lines 127, 132 & Section 4, lines 207–219)**
   - **Source text (`arXiv:2306.08533v4`)**: Equations (4) and (5) write $\sum_{s=0}^t$, and
     Figure 4 (`ESBM.eps`) plots the relative-entropy estimate across
     $\varepsilon \in [10^{-5}, 10^{-2}]$ for $(n, m, t, \kappa) = (16384, 14, 72, 6)$.
   - **Formalization note**: (a) Because $p \mapsto E(p, \varepsilon)$ is strictly decreasing on
     $(0, \varepsilon]$, whenever $\lambda_1 < \lambda_2 = (t + 1)/n \le \varepsilon < 1$ every
     summand $2^{-n E(\lambda_1, \varepsilon)} - 2^{-n E(\lambda_2, \varepsilon)}$ in Equation (5)
     is strictly negative (`malfunctionKLApprox_neg_of_lambda2_le_eps`, instantiated at
     $(16384, 14, 72, 6)$ and $\varepsilon = 1/200 = 5 \times 10^{-3}$ in
     `malfunctionKLApprox_neg_counterexample`, where Figure 4 plots $|P_{\mathrm{mf}}|$ on a
     logarithmic scale); positivity holds for $0 < \varepsilon \le (\kappa + 1)/(2n)$
     (`malfunctionKLApprox_pos`). (b) Stopping early prior to $t + v$ steps requires
     $s + \kappa \le t$, i.e., $0 \le s \le t - \kappa$, which strictly differs from $s \le t$
     (`malfunctionKLApprox_sum_limit_ne`) and matches the Section 4 numerical evaluations at
     $\kappa = 6$.
   - **Lean declarations**: `malfunctionKLApprox_pos`, `malfunctionKLApprox_pos_sub`,
     `malfunctionKLApprox_neg_of_lambda2_le_eps`, `malfunctionKLApprox_neg_counterexample`, and
     `malfunctionKLApprox_sum_limit_ne` (`FaultKLBounds.lean`).

6. **Section 4 numerical attributions and parameter conventions (`esbm010821.tex`, Abstract line 64, Section 4 lines 201, 207, 214, 220 & Figures 2–4)**
   - **Source text (`arXiv:2306.08533v4`)**: (a) Line 201 attributes the $(31, 5, 3)$ bound
     $1.25562 \times 10^{-4}$ in Figure 2 (`BCHt4.eps`) to Equation (4). (b) Line 207 reports peak
     values $1.63752 \times 10^{-12}$, $1.7629 \times 10^{-15}$, $1.77413 \times 10^{-18}$,
     $1.7005 \times 10^{-21}$, and $1.85605 \times 10^{-26}$ for $\kappa = 1, 2, 3, 4, 6$ at
     $(n, m, t) = (1024, 10, 17)$ (Figure 3, `ESBM1.eps`). (c) Abstract line 64 writes `"lower
     than 10^{-119}"` for code length $16383$, while Section 4 line 214 and Conclusion line 230
     report $6.49437 \times 10^{-119}$ at code length $16384$ and $\varepsilon = 2.5 \times 10^{-3}$.
   - **Formalization note**: (a) At $(n, m, t, \kappa, s_{\max}) = (31, 5, 3, 2, 1)$ and
     $\varepsilon = 10^{-2}$, Equation (4) evaluates to $\approx 3.7242 \times 10^{-5} < 10^{-4}$,
     whereas $1.25562 \times 10^{-4}$ is the six-digit rounded value of Equation (5)
     (`bch31_eq4_vs_eq5_discrepancy`). (b) At $(n, m) = (1024, 10)$ and grid peak
     $\varepsilon = 3/400 = 0.0075$, fixed $(t, s_{\max}) = (17, 17 - \kappa)$ matches
     $1.85605 \times 10^{-26}$ at $\kappa = 6$ and satisfies all reported upper bounds a fortiori
     while evaluating strictly below $10^{-21}$ at $\kappa = 4$
     (`bch1024_fixed_t17_k4_discrepancy`); the four $\kappa \in \{1, 2, 3, 4\}$ peaks in Figure 3
     correspond to holding $s_{\max} = 12$ fixed with $t' = 12 + \kappa$
     (`bch1024_fig3_grid_peaks`). (c) At $\varepsilon = 1/400$, Equation (5) evaluates to
     $\approx 6.494369 \times 10^{-119}$ for $n = 16384$ and $\approx 6.469975 \times 10^{-119}$
     for $n = 16383$, both lying in $(10^{-119}, 10^{-118})$.
   - **Lean declarations**: `bch31_klApprox_at_cent`, `bch31_binomialApprox_at_cent`,
     `bch31_eq4_vs_eq5_discrepancy`, `bch1024_fixed_t17_bounds`,
     `bch1024_fixed_t17_k4_discrepancy`, `bch1024_fig3_grid_peaks`,
     `bch16384_t72_k6_at_crossover`, `bch16384_t72_k6_order_of_magnitude`,
     `bch16383_t72_k6_at_crossover`, and `bch16383_t72_k6_order_of_magnitude`
     (`NumericalBounds.lean`).

## Source & Attribution

- **Title**: *Early-Stopped Technique for BCH Decoding Algorithm Under Tolerant Fault Probability*
- **Author(s)**: Hong-fu Chou
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2306.08533 (`arXiv:2306.08533v4`); arXiv cs.IT (2023)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

Every mathematical definition, decoding algorithm, stopping condition, supercode partition,
fault-probability approximation, complexity formula, algebraic trace, and numerical benchmark in
`arXiv:2306.08533v4` is formalized inside `namespace Papers.arxiv_2306_08533` under standard
Lean axioms (the non-mathematical hardware photograph in Figure 5, `825ca.eps`, has no
mathematical statement beyond the USB 2.0 multi-block reliability bound formalized in
`NumericalBounds.lean`):

1. **Reusable Coding & Channel Foundations (`PaperLib/InformationTheory/`)**:
   - `PaperLib.InformationTheory.ChannelCoding.BinarySymmetric`: memoryless binary symmetric
     channel word, shell, and tail probabilities (`bscWordProb`, `bscShellProb`, `bscTailProb`),
     undetected error events and probabilities on `TauCeti.LinearCode (ZMod 2) (Fin n)`
     (`undetectedErrorEvent`, `undetectedErrorProb`), base-$2$ binary entropy and Kullback--Leibler
     divergence (`binEntropy2`, `binKL2`), and the Chernoff--Sanov tail bound
     `bscTailProb_le_two_pow_neg_mul_binKL2`.
   - `PaperLib.InformationTheory.Coding.BerlekampMassey.{Basic,CharacteristicTwo,SyndromeDecoding}`:
     LFSR generation (`IsLFSRGenerator`), Massey's Berlekamp--Massey state machine and length
     theorem (`BMState`, `berlekampMasseyRun`, `berlekampMasseyDisc`), characteristic-$2$ odd-step
     discrepancy vanishing and even-step binary BM (`binaryBMRun`, `binaryBMDisc`), narrow-sense
     BCH codes (`narrowSenseBCHCode`, bridged to `TauCeti.binaryBCHCode` and
     `TauCeti.cyclicCodeOfGenPoly`), error-locator polynomials (`errorLocatorPoly`), Chen--Liu
     $t + v$ early-stopping certification, and supercode early-stop malfunction characterization.

2. **Section 2 — Five-Step BCH Decoding, Chen--Liu Conditions, Heuristics, Equations (1)–(6) & Algorithms 1–3**:
   - `Papers/arxiv_2306_08533/ChenLiuDecoding.lean`: reciprocal error-locator polynomials, Chien
     search error recovery (`chienErrorVector`), five-step BCH decoders (`bchDecodeStep`,
     `binaryBCHDecodeStep`), `Condition 1` and `Condition 2` stopping predicates and exact
     decoding certifications, and an explicit $\mathrm{GF}(2^3)$ counterexample to the shortened
     $t - l_u - 1$ window (`not_condition1_short_window_of_t_sub_l_sub_one`).
   - `Papers/arxiv_2306_08533/MalfunctionPartitions.lean`: `Heuristic 1` and `Heuristic 2`
     translation and coset identities, narrow-sense BCH supercode inclusions
     (`narrowSenseBCHCode_supercode_le`), Equation (1) shell and ball difference identities
     (`codeDiffShellProb_eq_sub`, `familyMalfunctionShellProb_eq_sum_sub`,
     `codeDiffBallProb_eq_sub_undetectedErrorProb`), and Equation (2) shell decomposition
     (`undetectedErrorProb_eq_sum_undetectedShellProb`).
   - `Papers/arxiv_2306_08533/FaultApproximations.lean` and
     `Papers/arxiv_2306_08533/FaultKLBounds.lean`: Equations (2)–(6) approximations
     (`undetectedErrorBinomialApprox`, `condErrorPatternProbApprox`, `malfunctionBinomialApprox`,
     `relEntropyRate`, `malfunctionKLApprox`), exact Bregman-derivative identity
     (`relEntropyRate_eq_bregman_deriv`, `relEntropyRate_eq_bregman_deriv_hasDerivAt`),
     Chernoff--Sanov domination (`malfunctionBinomialApprox_posSum_le_klApprox`), strict
     positivity, antitonicity in $\kappa$, radical-rational evaluation
     (`malfunctionKLApprox_eq_rational_sqrt`), and sign-inversion / summation-limit analyses.
   - `Papers/arxiv_2306_08533/EarlyStopAlgorithm.lean`: Algorithms 1, 2, and 3 (`ES1StopAt`,
     `ES2StopAt`, `ES3StopAt`, `es1Decode`, `es2Decode`, `es3Decode`, `binaryES3Decode`),
     monotonicity of `lfsrLen` ($\delta_{\max}$), $2e + \kappa$ and $e + \kappa$ stopping bounds,
     exact recovery theorems (including unconditional recovery for $e = 0$ and $e = 1$), and
     supercode-difference malfunction bridges (`es3_malfunction_mem_supercode_diff`).

3. **Section 3 — Finite-Field Multiplicative Complexity & Figure 1 (`COMPXESBM.eps`)**:
   - `Papers/arxiv_2306_08533/ComplexityAnalysis.lean` and Section 5 of `EarlyStopAlgorithm.lean`:
     Table I multiplicative complexity upper bounds (`complexityESBM`, `complexityHV`,
     `complexityBM`, `complexityES3`), state-level multiplication counting (`bmRunMulCount`),
     exact error-count crossover thresholds (`e + 2κ ≤ t`, `e + κ ≤ t`, `3e + 4κ + 1 ≤ 4t`),
     closed-form reduction ratio and antitonicity in $e$, and $(t = 72, \kappa = 6)$ benchmarks
     ($116/147 \approx 78.91\%$ at $e = 2$, $59/72 \approx 81.94\%$ at $e = 1$, crossovers at
     $e = 60$ and $e = 66$).

4. **Section 4 — Table II Traces, Concrete $[31, 16, 7]_2$ BCH Code & Certified Numerical Bounds**:
   - `Papers/arxiv_2306_08533/Table2MalfunctionTrace.lean`: general four-iteration Table II
     consecutive-zero discrepancy traces (`binaryBM_table2_malfunction_trace`,
     `berlekampMassey_supercode_malfunction_trace`), first-principles cubic discrepancy proofs
     that $d_0 \ne 0, d_1 = 0, d_2 = 0$ forces $\mathrm{wt}(e) = 1$ or $\mathrm{wt}(e) \ge 4$,
     and generator-polynomial BCH dimension formulas.
   - `Papers/arxiv_2306_08533/GF32Benchmark.lean`: explicit $\mathrm{GF}(2^5)$ primitive element
     $\alpha$ ($1 + \alpha^2 + \alpha^5 = 0$), `TauCeti.binaryBCHCode` equivalence, strict
     supercode tower $[31, 16, 7]_2 < [31, 21, 5]_2 < [31, 26, 3]_2$ with exact $\mathbb{F}_2$
     dimensions $16, 21, 26$ and exact minimum Hamming distances $7, 5, 3$, early-stopped exact
     recovery, and concrete Table II and `ES3` supercode malfunction witnesses.
   - `Papers/arxiv_2306_08533/RationalSandwich.lean`,
     `Papers/arxiv_2306_08533/BinarySplittingEvaluators.lean`, and
     `Papers/arxiv_2306_08533/NumericalBounds.lean`: pure-kernel scaled-integer
     evaluators certifying two-sided bounds on all Section 4, Abstract, and Conclusion numerical
     benchmarks ($(31, 5, 3)$, $(1024, 10, 17)$, $(16383, 14, 72)$, $(16384, 14, 72)$, and the
     $< 1.2 \times 10^{-82}$ aggregate fault bound across $5.9793 \times 10^{35}$ three-block
     USB 2.0 test samples).

See `## Formalization Notes` for collegial formalization notes on typographical and
parameter-convention discrepancies in `arXiv:2306.08533v4`.
