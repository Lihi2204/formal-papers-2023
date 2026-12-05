# Max-Convolution Through Numerics and Tropical Geometry (`arXiv:2306.11506v1`)

Lean 4 formalization of Taylor Brysiewicz, Jonathan D. Hauenstein, and Caroline Hills, *Max-convolution through numerics and tropical geometry* (`arXiv:2306.11506v1`). All mathematical statements and proofs in the compiled paper are formalized in `Papers/arxiv_2306_11506/` under `namespace Papers.arxiv_2306_11506`, exported through `Papers/arxiv_2306_11506.lean`, and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

The notes below record discrepancies, hypothesis repairs, and side-condition clarifications encountered in the compiled LaTeX source (`SmoothMax.tex`, `arXiv:2306.11506v1`) during formalization in Lean 4, together with the corresponding counterexamples and sharp statements formalized under `Papers.arxiv_2306_11506`.

### 1. Sign of Series Coefficients in Proposition 2.3 (`SmoothMax.tex` lines 289–295)

- **Source statement**: Proposition 2.3 states that for $v \in \mathbb{Z}^n$ and $t > 1$,
  $$\mathcal{L}_v(t) = M \log t + \log(\mu_M) + \sum_{j=1}^\infty \alpha_j t^{-j}$$
  where $\{\alpha_j\}_{j=1}^\infty$ are *nonnegative* real numbers.
- **Note**: While the leading non-zero coefficient $\alpha_{g_2} = \mu_{w_2} / \mu_M$ is positive whenever $v$ has at least two distinct entries, subsequent coefficients in the Taylor series of $\log(1 + \sum_{c < M} (\mu_c / \mu_M) t^{-(M - c)})$ alternate in sign and can be strictly negative.
- **Counterexample (`Expansions.lean`, `seriesCoeff_two_neg_witness`)**: For $v = (0, 1) \in \mathbb{Z}^2$, one has $M = 1$, $\mu_M = 1$, and $\mathcal{L}_v(t) - \log t = \log(1 + t^{-1}) = t^{-1} - \frac{1}{2} t^{-2} + \frac{1}{3} t^{-3} - \cdots$, so $\alpha_2 = -\frac{1}{2} < 0$.
- **Formalized statement**: `hasSum_logExpSum_sub`, `tsum_logExpSum_sub`, `seriesCoeff_eq_zero_of_lt_secondGap`, and `seriesCoeff_secondGap` prove the expansion with real coefficients $\alpha_j \in \mathbb{R}$, vanishing for $1 \le j < g_2$, and strictly positive leading coefficient $\alpha_{g_2} = \mu_{w_2} / \mu_M > 0$ when $\ell \ge 2$.

### 2. Sign Reversal in Rows 2 and 4 of Remark 3.13 (`SmoothMax.tex` lines 717, 719, and 727–728)

- **Source statement**: Remark 3.13 expands $R^{(k)}(t)$ in terms of the logarithmic derivatives $\mathcal{D}^{(j)}(t) = \frac{d^j}{du^j} \mathcal{L}_v(e^u)\big|_{u = \log t}$, displaying
  $$R^{(2)}(t) = -\mathcal{D}^{(1)}(t) + \mathcal{D}^{(2)}(t), \qquad R^{(4)}(t) = \frac{-6\mathcal{D}^{(1)}(t) + 11\mathcal{D}^{(2)}(t) - 6\mathcal{D}^{(3)}(t) + \mathcal{D}^{(4)}(t)}{6},$$
  and corresponding rows $[-1, 1, 0, 0]$ and $[-1, 11/6, -1, 1/6]$ in the $4 \times 4$ matrix $A^{(4)}$ on lines 727–728.
- **Note**: For $k \ge 1$, the general Stirling-number identity is
  $$R_v^{(k)}(t) = \frac{(-1)^{k-1}}{(k-1)!} \sum_{j=1}^k s(k, j)\, \mathcal{D}_v^{(j)}(t),$$
  where $s(k, j)$ are the signed Stirling numbers of the first kind (`Nat.signedStirlingFirst`). Because $s(2, 1) = -1, s(2, 2) = 1$ and $(-1)^{2-1}/1! = -1$, row 2 has coefficients $[1, -1]$ rather than $[-1, 1]$; similarly, row 4 has overall factor $(-1)^3 / 3! = -1/6$, giving $[1, -11/6, 1, -1/6]$ rather than $[-1, 11/6, -1, 1/6]$. Both the display formulas (lines 717, 719) and rows 2 and 4 of $A^{(4)}$ (lines 727–728) have reversed signs.
- **Counterexample (`HigherRatio.lean`, `higherRatio_two_sign_counterexample`)**: For $v = (0, 1) \in \mathbb{R}^2$ at $t = 2$, one has $\mathcal{D}_v^{(1)}(2) = \frac{2}{3}$ and $\mathcal{D}_v^{(2)}(2) = \frac{2}{9}$, so $-\mathcal{D}_v^{(1)}(2) + \mathcal{D}_v^{(2)}(2) = -\frac{4}{9} \ne \frac{4}{9} = R_v^{(2)}(2)$.
- **Formalized statement (`HigherRatio.lean`, `higherRatio_eq_sum_stirlingRatioMatrix`, `higherRatio_two_eq_uDeriv`, `higherRatio_four_eq_uDeriv`)**: Proves the general signed-Stirling matrix identity for all $k \ge 1$ and the corrected explicit formulas for $k \in \{1, 2, 3, 4\}$.

### 3. Amoeba Shear Direction under $v \mapsto v + a\mathbf{1}$ in Proposition 4.1 (`SmoothMax.tex` line 803)

- **Source statement**: In the proof of Proposition 4.1, translating $v \in \mathbb{Z}^n$ by $v \mapsto v + a\mathbf{1}$ ($a \in \mathbb{Z}$) is said to induce the linear shear $(u, s) \mapsto (u - as, s)$ on amoeba coordinates $(u, s) = (\log|t|, \log|y|)$.
- **Note**: Since $F_{v + a\mathbf{1}}(t) = t^a F_v(t)$, the defining equation $y = F_{v + a\mathbf{1}}(t)$ becomes $y t^{-a} = F_v(t)$, which in logarithmic coordinates $(u, s) = (\log|t|, \log|y|)$ corresponds to $(u, s - au) \in \mathcal{A}(X_v)$, i.e., the vertical shear $(u, s) \mapsto (u, s + au)$.
- **Counterexample (`Tropical.lean`, `amoebaGraph_shear_counterexample`)**: For $v = (0) \in \mathbb{Z}^1$ and $a = 1$, $(1, 1) \in \mathcal{A}(X_{v + \mathbf{1}})$, whereas every point in $\mathcal{A}(X_v)$ has second coordinate $0$ and therefore maps to $(u, 0) \ne (1, 1)$ under $(u, s) \mapsto (u - s, s)$.
- **Formalized statement (`Tropical.lean`, `amoebaGraph_add_const`)**: Proves $\mathcal{A}(X_{v + a\mathbf{1}}) = \{ (u, s + au) \mid (u, s) \in \mathcal{A}(X_v) \}$ for all $v \in \mathbb{Z}^n$ and $a \in \mathbb{Z}$.

### 4. Lower Bound on $t^*$ in Algorithm 2 (`SmoothMax.tex` line 991)

- **Source statement**: Algorithm 2 (`MaxConD`) sets $t^* > \max(e, n - 1, m - 1)$ for input vectors $a = (a_0, \dots, a_n) \in \mathbb{Z}^{n+1}$ and $b = (b_0, \dots, b_m) \in \mathbb{Z}^{m+1}$ in order to invoke Theorem 3.6 with $\delta = 1$ on every convolution slice $v^{(k)}$.
- **Note**: For $n, m \ge 2$, a middle convolution slice $v^{(k)}$ has length $N = \min(n + 1, m + 1)$ and can have maximum multiplicity $\mu_M = 1$, in which case Theorem 3.6 with $\delta = 1$ requires $t^* > (N - \mu_M)/\mu_M = \min(n, m)$, which strictly exceeds $\max(n - 1, m - 1)$ when $n = m \ge 2$.
- **Counterexample (`MaxCon.lean`, `maxConD_slice_ratio_counterexample`)**: For $a = (0, 0, 2) \in \mathbb{Z}^3$ ($n = 2$) and $b = (0, 0, 0) \in \mathbb{Z}^3$ ($m = 2$), the slice $v^{(2)} = (0, 0, 2)$ has length $N = 3$ and $\mu_M = 1$, giving $(N - \mu_M)/\mu_M = 2 > 1 = \max(n - 1, m - 1)$.
- **Formalized statement (`MaxCon.lean`, `maxConD_eq_maxConvCoeff`)**: Replaces $\max(e, n - 1, m - 1)$ with the sharp threshold $t^* > \max(e, n, m)$ and proves exact integer recovery of $(a \oplus_{\max} b)_k$ for all $0 \le k \le n + m$.

### 5. Typographical Exponent and Rounded Entries in Example 6.1 (`SmoothMax.tex` lines 962 and 973)

- **Source statement**: For $a = (3, 1, 2, 4, 1, 2)$ ($a_3 = 4$) and $b = (5, 3, 0, 4)$, line 973 prints $A_t(x) = t^3 x^0 + t^1 x^1 + t^2 x^2 + t^3 x^3 + t^1 x^4 + t^2 x^5$ (with $t^3 x^3$ instead of the intended $t^4 x^3$, whereas the product $A_t(x) \cdot B_t(x)$ on line 976 uses $t^4 x^3$ to obtain $t^9 x^3$), and line 962 displays 6-significant-digit rounded entries $(1679620, 93312, 281448, 10365400, 334404, 329184, 1687400, 7812, 46656)$ for the exact convolution vector $\ell(6) = 6^a \star 6^b$.
- **Counterexample (`MaxCon.lean`, `ex51_poly_typo_counterexample`)**: At $t = 6, x = 1$, the printed polynomial with $t^3 x^3$ evaluates to $516 \ne 1596 = A_6(1)$.
- **Formalized statement (`MaxCon.lean`, `ex51_convCoeff_six_eq`, `ex51_maxConL_six_eq`, `ex51_maxConD_six_exp_eq`)**: Proves the exact integer convolution vector $(1679616, 93312, 281448, 10365414, 334404, 329184, 1687398, 7812, 46656)$ at $t = 6$ together with exact recovery of $c = (8, 6, 7, 9, 7, 7, 8, 5, 6)$ by both `maxConL` and `maxConD`.

### 6. Nonzero-Entry Hypothesis in Proposition 1.1 (`Defs.lean`)

- **Source statement**: Proposition 1.1 states $\|v\|_{\log(t)} = \|v\|_u = e^{L_{\log|v|}(t)} = e^{\frac{1}{u}\mathcal{L}_{\log|v|}(e^u)}$ for all $v \in \mathbb{R}^n$ and $t > 1$.
- **Note**: If some coordinate satisfies $v_i = 0$, then $\log |v_i|$ is undefined in $\mathbb{R}$ (and in Lean, `Real.log 0 = 0`, which would contribute $t^0 = 1 \ne 0$ to $F_{\log|v|}(t)$ rather than $0$).
- **Formalized statement (`Defs.lean`, `pNorm_eq_exp_logApprox_log_abs`, `pNorm_eq_exp_inv_mul_logExpSum_log_abs`)**: Adds the explicit nonzero-entry hypothesis `∀ i, v i ≠ 0` (together with `[NeZero n]` and `1 < t`) so that $\log |v_i|$ is well-defined and both identities hold verbatim.

### 7. Strict Positivity Hypothesis in Proposition 2.4 Eq. (10) (`ComplexExpansions.lean`)

- **Source statement**: Equation (10) of Proposition 2.4 states $\|v\|_{\log(t)} = e^{L_{\log|v|}(t)} = M \cdot e^{L_{\log|v|}(t) - \log(M)}$ under the assumption $v_i \ge 0$.
- **Note**: As in Proposition 1.1, any zero coordinate $v_i = 0$ leaves $\log |v_i|$ undefined (and $M = 0$ also leaves $\log M$ undefined).
- **Formalized statement (`ComplexExpansions.lean`, `pNorm_eq_vecMax_mul_exp`)**: Strengthens the coordinate hypothesis from $v_i \ge 0$ to `∀ i, 0 < v i` (with `[NeZero n]` and `1 < t`).

### 8. Positive-Maximum Hypothesis in Theorem 3.7 (`DifferencePnormBounds.lean`)

- **Source statement**: Theorem 3.7 states that for $v \in [0, 1]^n$ and $\delta > 0$, $0 \le \|v\|_u - M < \delta$ whenever $u > 1$ and $e^{u(\Delta + g_2)} - e^{u g_2}\mu_M - (n - \mu_M) > 0$, where $\Delta = \log(1 + \delta / M)$.
- **Note**: The quantity $\Delta = \log(1 + \delta / M)$ requires $M > 0$. Moreover, the source proof passes through $L_{\log|v|}(e^u)$, which is undefined when some coordinate $v_i = 0$.
- **Formalized statement (`DifferencePnormBounds.lean`, `maxFromPnormBound`, `pNorm_eq_zero_of_vecMax_eq_zero`)**: `maxFromPnormBound` adds `hM : 0 < vecMax v` and proves the bound directly for $v \in [0, 1]^n$ (allowing zero coordinates) without invoking $L_{\log|v|}$; the degenerate case `vecMax v = 0` is handled separately by `pNorm_eq_zero_of_vecMax_eq_zero`, proving $\|v\|_u = 0 = M$ for all $u > 0$.

### 9. Side-Condition Clarifications in Theorems 3.1 and 3.3 (`Bounds.lean`)

- **Theorem 3.1 (`ltBounds_int_of_maxMult_eq_one`)**: When $\mu_M = 1$, the exact quadratic root $(1 + \sqrt{1 + 4(n - 1)}) / 2 = \frac{1}{2} + \sqrt{n - \frac{3}{4}}$ is strictly smaller than $\frac{1}{2} + \sqrt{n}$, so $t > \frac{1}{2} + \sqrt{n}$ holds as a valid (slightly relaxed) sufficient bound.
- **Theorem 3.3 (`rtBounds`, `rtBounds_rat`, `rtBounds_of_numDistinct_eq_one`)**: The second gap $g_2 = M - w_2$ appearing in the exponents $1 / g_2$ requires at least two distinct entries (`2 ≤ numDistinct v`, ensuring $g_2 > 0$). When `numDistinct v = 1`, $R_v(t) = M$ identically for all $t > 0$ (`rtBounds_of_numDistinct_eq_one`), and the integer specialization (`rtBounds_int`, `ceil_ratioApprox_int_eq`) holds unconditionally for all $v \in \mathbb{Z}^n$.

## Source & Attribution

- **Title**: *Max-convolution through numerics and tropical geometry*
- **Author(s)**: Taylor Brysiewicz, Jonathan D. Hauenstein, Caroline Hills
- **Copyright**: Copyright © 2023 Taylor Brysiewicz, Jonathan D. Hauenstein, Caroline Hills (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.11506 (`arXiv:2306.11506v1`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Axiom footprint**: Every declaration in `Papers.arxiv_2306_11506` depends only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Scope boundary**: Formalizes all definitions, equations, propositions, theorems, remarks, algorithms, and worked examples in `SmoothMax.tex` (`arXiv:2306.11506v1`). Empirical benchmark timings, floating-point runtime graphs, and figure visuals are outside the theorem scope; minor typographical, sign, or hypothesis discrepancies in the preprint are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Overview

- `Papers.arxiv_2306_11506.Defs` — Core vector statistics (`vecMax`, `vecMin`, `mult`, `maxMult`, `distinctVals`, `numDistinct`, `sortedDistinct`, `gaps`, `secondMax`, `secondGap`), smooth maximum approximations (`logApprox`, `ratioApprox`, `higherRatio`, `diffApprox`, `uDeriv`, `pNorm`), Proposition 1.1, Example 2.1, Remark 2.2, and Proposition 2.6.
- `Papers.arxiv_2306_11506.Bounds` — Two-sided approximation bounds for $L_v(t)$ (Theorem 3.1, Example 3.2), $R_v(t)$ (Theorem 3.3, Example 3.4), Remark 3.5 asymptotics and crossover pairs, and Section 5.3 clustering specializations.
- `Papers.arxiv_2306_11506.DifferencePnormBounds` — Difference approximation bounds for $D_v(t, \alpha)$ (Theorem 3.6), $p$-norm bounds and asymptotics (Theorem 3.7), equation (14) multiplicity limit, and multiplicity-sensitive bounds for $L_v(t)$ (Theorem 3.9, Example 3.10).
- `Papers.arxiv_2306_11506.Expansions` — Convergent Laurent series in $t^{-1}$ for $\mathcal{L}_v(t)$ (Proposition 2.3) and real Laurent series expansions for $L_v(t)$, $R_v(t)$, and $R_v^{(k)}(t)$ (Proposition 2.4), together with a witness showing higher-order coefficients $\alpha_j$ can be negative (`seriesCoeff_two_neg_witness`).
- `Papers.arxiv_2306_11506.ComplexExpansions` — Complex analyticity of $z \mapsto R_v^{(k)}(z^{-1})$ at $z = 0$ (Proposition 2.4), the exact $p$-norm exponential identity, and the Cauchy integral representation at infinity (Remark 2.5).
- `Papers.arxiv_2306_11506.HigherRatio` — Higher-order ratio convergence rates $R_v^{(k)}(t) = M + O(t^{-g_2})$ (Section 3.3, Theorem 3.11) and signed Stirling-number matrix identities expressing $R_v^{(k)}(t)$ in terms of $\mathcal{D}_v^{(j)}(t)$ (Remark 3.13), plus the sign counterexample `higherRatio_two_sign_counterexample`.
- `Papers.arxiv_2306_11506.Tropical` — Laurent polynomial $F_v(t)$, graph $X_v$, Newton polygon $\Delta_v$, tropicalization $\operatorname{trop}(X_v)$, $\tau$-amoeba scaling $\mathcal{A}_\tau(X_v)$, Facts (1)–(6), Proposition 4.1 on tentacle lines and vertical shear under $v \mapsto v + a\mathbf{1}$, Example 4.2, and order-map degeneration to $(M, 0)$.
- `Papers.arxiv_2306_11506.MaxCon` — Polynomial multiplication identity $A_t(x) B_t(x) = \sum_k F_{v^{(k)}}(t) x^k$, exact integer max-convolution recovery via `MaxConL` (Algorithm 1) and `MaxConD` (Algorithm 2, with sharp threshold $t^* > \max(e, n, m)$ and counterexample `maxConD_slice_ratio_counterexample`), Remark 6.2 rounding rules, Examples 6.1 and 6.3, Section 6.1 maximum consecutive subsum reduction (Example 6.4), and Section 6.2 service-curve min-convolution duality.

## Source Correspondence (`SmoothMax.tex`)

| Source Item | Lean Module | Key Declarations (`Papers.arxiv_2306_11506.*`) |
|:--- |:--- |:--- |
| Section 1, Proposition 1.1 | `Defs` | `logApprox_exp`, `logApprox_eq_inv_mul_logExpSum`, `ratioApprox_eq_deriv_logExpSum_exp`, `pNorm_eq_exp_logApprox_log_abs` |
| Section 2, Example 2.1, Remark 2.2 | `Defs` | `ex21Vec`, `ex21Vec_vecMax`, `ex21Vec_gaps`, `logExpSum_eq_finset_logSumExp` |
| Section 2, Proposition 2.3 | `Expansions` | `hasSum_logExpSum_sub`, `tsum_logExpSum_sub`, `seriesCoeff_secondGap` |
| Section 2, Proposition 2.4 | `Expansions`, `ComplexExpansions` | `tsum_logApprox`, `tsum_ratioApprox`, `tsum_higherRatio`, `analyticAt_complexHigherRatio_inv`, `pNorm_eq_vecMax_mul_exp` |
| Section 2, Remark 2.5, Proposition 2.6 | `ComplexExpansions`, `Defs` | `circleIntegral_higherRatio_inv`, `diffApprox`, `tendsto_diffApprox_nhdsWithin_one` |
| Section 3.1, Theorem 3.1, Example 3.2 | `Bounds` | `ltBounds`, `ltBounds_int`, `floor_logApprox_int_eq`, `ex32Vec1_logApprox_mem`, `ex32Vec2_logApprox_mem` |
| Section 3.1, Theorem 3.3, Example 3.4, Remark 3.5 | `Bounds` | `rtBounds`, `rtBounds_int`, `ceil_ratioApprox_int_eq`, `ex32Vec2_ratioApprox_mem`, `rtBound_le_ltBound_iff`, `rtBound_eq_ltBound_pairs` |
| Sections 3.1–3.2, Theorems 3.6, 3.7, 3.9, Example 3.10 | `DifferencePnormBounds` | `dtBounds`, `ceil_diffApprox_int_eq`, `maxFromPnormBound`, `ltMultBounds`, `ltMultBounds_floor` |
| Section 3.3, Theorem 3.11, Remark 3.13 | `HigherRatio` | `isBigO_higherRatio_combined_max`, `isBigO_higherRatio_combined_secondGap`, `higherRatio_eq_sum_stirlingRatioMatrix` |
| Section 4, Facts (1)–(6), Proposition 4.1, Example 4.2 | `Tropical` | `amoebaGraph_add_const`, `tendsto_upper_tentacleLine`, `tendsto_lower_tentacleLine`, `orderMapComp1_eq_vecMax` |
| Section 5.3, Clustered Entries Specialization | `Bounds` | `rtBounds_cluster_heuristic` |
| Section 6, Algorithms 1–2, Remark 6.2, Examples 6.1, 6.3 | `MaxCon` | `polyFromPowVec_mul`, `maxConL_eq_maxConvCoeff`, `maxConD_eq_maxConvCoeff`, `twoSidedRound_eq_of_abs_lt_half` |
| Sections 6.1–6.2, Example 6.4, Service Curves | `MaxCon` | `mcsp_reduction_eq`, `ex54_maxConsecSubsum_two`, `ex54_maxConsecSubsum_five`, `serviceCurve_bounds` |
