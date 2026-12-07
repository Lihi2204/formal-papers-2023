# Formalization of `arxiv-2304.06316`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Helen W.J. Zhang and Ying Zhong,
*Asymptotics for $k$-crank of $k$-colored partitions* (`arXiv:2304.06316v1`, 2023 preprint;
published in *Journal of Mathematical Analysis and Applications*, 2025,
DOI: `10.1016/j.jmaa.2025.129447`).

All 18 compiled results (Theorems 1.1--1.7, Corollary 1.6, Propositions 2.1, 3.2, 5.4, and
Lemmas 3.1, 4.1--4.4, 5.1--5.3) in `main.tex` are formalized in
`namespace Papers.arxiv_2304_06316` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no external axioms or `sorry`s. All local source
discrepancies found during formalization are accompanied by formal counterexamples and sharp
repairs documented in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Asymptotics for k-crank of k-colored partitions*
- **Author(s)**: Helen W.J. Zhang, Ying Zhong
- **Copyright**: Copyright © 2025 Helen W.J. Zhang, Ying Zhong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.06316 (`arXiv:2304.06316v1`, 2023); DOI: https://doi.org/10.1016/j.jmaa.2025.129447 (*Journal of Mathematical Analysis and Applications*, 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Statement Coverage

All declarations live in `namespace Papers.arxiv_2304_06316` across the modules under
`Papers/arxiv_2304_06316/`.

| Paper Result (`main.tex`) | Lean 4 Declaration(s) | Module |
|---|---|---|
| Theorem 1.1 (`L224`) | `kCrankModCount_asymp_reduced`, `kCrankModCount_asymp_prime` (disproof: `not_kCrankModCount_asymp_literal`) | `MainAsymptotics.lean`, `MainAsymptoticsCounterexample.lean` |
| Theorem 1.2 (`L243`) | `kCrankModCount_isEquivalent_coloredPartitionCount`, `kCrankModCount_isEquivalent_asymp` | `MainAsymptotics.lean` |
| Theorem 1.3 (`L253`) | `thresholdInequalityN`, `kCrankModCount_gt_of_lt`, `kCrankModCount_gt_of_lt_general` | `RankUnimodality.lean` |
| Theorem 1.4 (`L261`) | `kCrankModCount_eventually_log_subadd` | `MainAsymptotics.lean` |
| Theorem 1.5 (`L269`) | `kCrankModCount_eventually_log_concave_pair` | `MainAsymptotics.lean` |
| Corollary 1.6 (`L278`) | `kCrankModCount_eventually_log_concave` | `MainAsymptotics.lean` |
| Theorem 1.7 (`L286`) | `kCrankModCount_three_log_subadd`, `kCrankModCount_three_log_subadd_large`, `kCrankModCount_three_log_subadd_three` | `ThreeColorSubadditivity.lean`, `ThreeColorBounds.lean` |
| Proposition 2.1 (`L358`) | `kCrankGenSeries_tauOne_eq_dvd`, `kCrankGenSeries_tauOne_eq_not_dvd` | `Transformation.lean` |
| Lemma 3.1 (`L437`) | `norm_incomplete_dedekindOmega_sum_le`, `norm_incomplete_sumB_kernel_le` (disproof: `not_salieSum_literal_add_k`) | `SalieBounds.lean` |
| Proposition 3.2 (`L517`) | `kCrankRootCoeff_asymp`, `kCrankRootCoeff_asymp_bound` | `CircleMethodAsympBounds.lean` |
| Lemma 4.1 (`L861`) | `repaired_b_main`, `abs_diffSigmaOneBeta_le`, `abs_diffSigmaTwoBetaPlus_le`, `abs_diffSigmaTwoBetaMinus_le`, `abs_diffSigmaTwoBetaPlus_one_sub_diffMainT1_le` (disproofs: `not_b_main_literal_T2`, `not_b_main_literal_T0_composite`, `not_b_main_literal_T3_dominates`) | `RankUnimodality.lean`, `RankInequalities.lean` |
| Lemma 4.2 (`L948`) | `norm_crankS2_le`, `norm_crankTerr_le` | `CircleMethodExplicitBounds.lean` |
| Lemma 4.3 (`L1073`) | `norm_crankS1Tail_le`, `norm_crankS2Tail_le` | `CircleMethodTailBounds.lean` |
| Lemma 4.4 (`L1124`) | `norm_crankHatS1Err_le`, `norm_crankHatS2Err_le` | `CircleMethodTailBounds.lean` |
| Lemma 5.1 (`L1230`) | `norm_crankThreeG1_le_of_prime`, `norm_crankThreeG1Coprime_le`, `norm_crankThreeG2_le`, `norm_crankThreeG1_add_crankThreeG2_le` (disproof: `not_lem_bound_G1_composite`) | `ThreeColorCrankBounds.lean`, `ThreeColorPartitionBounds.lean` |
| Lemma 5.2 (`L1288`) | `abs_crankThreeErrSum_le` | `ThreeColorBounds.lean` |
| Lemma 5.3 (`L1331`) | `coloredPartitionCount_three_gt_and_lt` (disproof: `not_lem_bound_p3_literal`) | `ThreeColorPartitionBounds.lean` |
| Proposition 5.4 (Eqs. (5.12)–(5.13), `L1423`) | `prop_three_crank_bounds_large`, `prop_three_crank_bounds_three` | `ThreeColorBounds.lean` |

## Module Architecture

- `Defs.lean`: canonical definitions of $p_k(n)$ (bridging `Combinatorics.ColoredPartition` and
  `weightedPartitionCount`), $M_k(m, n)$, $M_k(a, c; n)$, $C_k(x; q)$ (via
  `TauCeti.qPochhammerInf`), $\omega_{h, p}$ (via `GaussSum.dedekindSum`), $A_{p, k}$,
  $B_{a, c, p, k}$, $D_{a, c, p, k}$, $\delta^\pm$, $m^\pm$, $\delta_0$, $\mu(n)$, $M_c$, and
  Farey denominators.
- `BesselLaplace.lean`, `BesselIntegrals.lean`: modified Bessel function $I_\nu$ identities
  (`Real.besselI`), Laplace contour integral evaluations, small-arc bounds, and quantitative
  second-difference log-concavity of the Rademacher leading profile.
- `GeneratingSeries.lean`, `AnalyticSeries.lean`: formal and analytic generating-series
  identities, roots-of-unity orthogonality, Cauchy integral formula, cosine-difference
  decomposition, and the exact $k = 3, c = 3$ identity.
- `ModularTransform.lean`, `Transformation.lean`: Dedekind $\eta$ and Jacobi $\vartheta$
  modular transformation formulas and Proposition 2.1.
- `DedekindMultiplier.lean`, `TwistedKloosterman.lean`, `SalieBounds.lean`: Andrews' evaluation
  of $\omega_{h, p}^k$, twisted Kloosterman bounds, incomplete Salié bounds (Lemma 3.1), and
  the literal $(24n + k, p)^{1/2}$ disproof.
- `ParameterBounds.lean`, `FareyArcs.lean`: Farey-arc decomposition, chord bounds, parameter
  bounds, and numerical series estimates for $c_1, c_2, c_3$.
- `ColoredPartitionContour.lean`, `ColoredPartitionAsymptotics.lean`: Rademacher convergent
  series and asymptotic formula for $p_k(n)$ ($1 \le k \le 12$).
- `CircleMethodDecomposition.lean`, `CircleMethodExpansion.lean`, `CircleMethodTailBounds.lean`,
  `CircleMethodErrBounds.lean`, `CircleMethodExplicitBounds.lean`, `CircleMethodSalieBounds.lean`,
  `CircleMethodAsympBounds.lean`: circle-method decomposition, Lemmas 4.2--4.4, $O(n^\varepsilon)$
  bounds for all $1 \le k \le 12$, and Proposition 3.2.
- `MainAsymptotics.lean`: Theorems 1.1, 1.2, 1.4, 1.5, and Corollary 1.6.
- `MainAsymptoticsCounterexample.lean`: literal unreduced Eq. (1.4) (`literalAsympM`) and
  composite-modulus counterexample (`not_kCrankModCount_asymp_literal`) for Theorem 1.1.
- `RankInequalities.lean`, `RankUnimodality.lean`: literal disproofs of Lemma 4.1, repaired
  Lemma 4.1, and Theorem 1.3 with constructive threshold `thresholdInequalityN`.
- `ThreeColorPartitionBounds.lean`, `ThreeColorCrankBounds.lean`, `ThreeColorBounds.lean`,
  `ThreeColorSubadditivity.lean`: Lemma 5.3 (with disproof and repaired exponent $3/2$),
  Lemmas 5.1--5.2, Proposition 5.4, and Theorem 1.7.

## Verification

To verify locally:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2304_06316'
```

## Formalization Notes

Source paper: Helen W.J. Zhang and Ying Zhong, *Asymptotics for $k$-crank of $k$-colored
partitions*, `arXiv:2304.06316v1` (`main.tex`,
DOI: `10.1016/j.jmaa.2025.129447`).

All discrepancies below are local/repairable: every counterexample is proved under standard
Lean axioms, every affected statement is repaired sharply, and all downstream main theorems
(Theorems 1.1--1.7, Propositions 2.1, 3.2, 5.4, Corollary 1.6) are proved in full.

---

### 1. Sign of $k$ in the GCD factor of Lemma 3.1

- **Location**: `main.tex:444, 451` (Eqs. (3.1) and (3.2), and proof `L489--496`).
- **Discrepancy**: Lemma 3.1 states the upper bound with GCD factor $(24n + k, p)^{1/2}$.
  Because the Kloosterman sum carries the phase $e^{2\pi i(-hn + h'm)/p}$ with $-n$, the linear
  congruence in Andrews' formula (`L469`, `L476`) reduces modulo $p$ to $-24n - (-k) = -(24n - k)$,
  giving the true GCD factor $(24n - k, p)^{1/2}$.
- **Counterexample**: `Papers.arxiv_2304_06316.not_salieSum_literal_add_k`
  (`SalieBounds.lean`) refutes the literal $(24n + k, p)^{1/2} p^{1/2 + \varepsilon}$ bound at
  fixed $k = 2$, $\varepsilon = 1/4$ (showing that no constant $C_1 > 0$ depending on $k, \varepsilon$
  holds across all primes $p$ and $n$).
- **Repair**: `Papers.arxiv_2304_06316.norm_incomplete_dedekindOmega_sum_le` and
  `Papers.arxiv_2304_06316.norm_incomplete_sumB_kernel_le` (`SalieBounds.lean`) prove both
  parts of Lemma 3.1 with `(Nat.gcd (24 * n - (k : ℤ)).natAbs p : ℝ)^(1/2)`, which feeds
  directly into all circle-method $O(n^\varepsilon)$ error bounds in `CircleMethodSalieBounds`
  and `CircleMethodAsympBounds`.

### 2. Three discrepancies in Lemma 4.1 and threshold formula (`L1184`)

- **Location**: `main.tex:861--879` (Lemma 4.1, bounds $\tilde{T}_0$, $\tilde{T}_2$,
  $\tilde{T}_3$) and `main.tex:1184`.
- **Discrepancies**:
  1. **$\tilde{T}_2$ (`L871`)**: In bounding $|T_1^+(a, b, c; n) - T_1|$, the proof omits the
     $p = 1$, $r \ge 1$ summands (`L929`), whose exponents $\delta^+_{1, c, 1, r, k}$ can exceed
     $\delta_0 / 4$ (so their Bessel arguments exceed $\pi \sqrt{\delta_0 (24n - k) / 6}$).
     Refuted at odd $k = 11, c = 5, a = 0, b = 1, \beta = 1$ (under all standing hypotheses of
     Lemma 4.1, including `Odd k`) in
     `Papers.arxiv_2304_06316.not_b_main_literal_T2` (`RankInequalities.lean`).
  2. **$\tilde{T}_0$ (`L864`)**: For composite odd moduli $c$ (e.g. $c = 9, \beta = 3$),
     $\gcd(\beta, c) > 1$ reduces the root of unity to modulus $c_1 = c / \gcd(\beta, c) < c$,
     so $p = c_1$ enters $S_\beta$ with Bessel argument $\pi \sqrt{k(24n - k)} / (6 c_1)$
     strictly larger than $\pi \sqrt{k(24n - k)} / (6 c)$. Refuted at $k = 3, c = 9, a = 0,
     b = 1, \beta = 3, n = 33$ in `Papers.arxiv_2304_06316.not_b_main_literal_T0_composite`
     (`RankInequalities.lean`).
  3. **$\tilde{T}_3$ (`L875`) and `L1184`**: The bound $\tilde{T}_3$ places an extraneous
     $n^{1/2}$ factor in front of $I_{k/2}(\pi\sqrt{2\delta_0(24n - k)/3})$ (the same Bessel
     argument as the leading term $T_1$), making $T_1 \le \tilde{T}_3$ for all $n \ge 1$, so the
     literal threshold set $\{n \in \mathbb{N} \mid T_1 - \sum_j \tilde{T}_j > 0\}$ at `L1184`
     is empty. Refuted at $k = 5, c = 5, a = 0, b = 1$ in
     `Papers.arxiv_2304_06316.not_b_main_literal_T3_dominates` (`RankInequalities.lean`).
- **Repair**: `Papers.arxiv_2304_06316.repaired_b_main` (`RankUnimodality.lean`) bounds all
  non-leading contributions uniformly using the sharp secondary exponent
  `deltaSec c k < deltaZero c k` (`deltaSec_lt_deltaZero`), yielding the explicit threshold
  `thresholdInequalityN` and proving Theorem 1.3 (`kCrankModCount_gt_of_lt`) verbatim.

### 3. Exponent of $(8n - 1)$ in Lemma 5.3 and Section 5 ratios

- **Location**: `main.tex:1334`, `main.tex:1353--1418`, and propagated at
  `main.tex:1439--1489` and `main.tex:1509--1569`.
- **Discrepancy**: Substituting $k = 3$ into the $p_k(n)$ formula (`L776`) gives prefactor
  $2\pi(n - 1/8)^{-5/4}(1/8)^{5/4} = 2\pi(8n - 1)^{-5/4}$ (not $2\pi(8n - 1)^{-7/8}$ as printed
  at `L1353`), which after expanding $I_{5/2}(\mu(n)/k)$ produces prefactor
  $2 / (8n - 1)^{3/2}$ rather than $2 / (8n - 1)^{9/8}$. The literal lower bound with exponent
  $9/8$ fails at $n = 1$ ($p_3(1) = 3 < 3.88$).
- **Counterexample**: `Papers.arxiv_2304_06316.not_lem_bound_p3_literal`
  (`ThreeColorPartitionBounds.lean`).
- **Repair**: `Papers.arxiv_2304_06316.coloredPartitionCount_three_gt_and_lt`
  (`ThreeColorPartitionBounds.lean`) proves the exact two-sided bound with exponent $3/2$ for
  all $n \ge 1$. Propagating the true exponent $3/2$ into Section 5 increases the polynomial
  powers in `crankThreeRatioErr_le` from $n^{5/8}, n^{5/4}$ to $n^1, n^{13/8}$; applying
  $e^x > x^4 / 24$ (instead of $y = 3$ at `L1474`) with the paper's exact threshold $M_c$ still
  establishes Proposition 5.4 (`prop_three_crank_bounds_large`, `prop_three_crank_bounds_three`)
  and Theorem 1.7 (`kCrankModCount_three_log_subadd`) verbatim.

### 4. GCD reduction for composite odd moduli $c$ in Theorem 1.1 and Lemma 5.1

- **Location**: `main.tex:227--238` (Eq. (1.4)), `main.tex:1219--1239`
  (Eq. (5.1), Lemma 5.1).
- **Discrepancy**: Theorem 1.1 and Eq. (5.1) substitute Proposition 3.2 (which
  assumes $\gcd(a, c) = 1$) at $(\beta, c)$ for every $1 \le \beta \le c - 1$. When $c$ is a
  composite odd integer and $g = \gcd(\beta, c) > 1$, the root of unity $\zeta_c^\beta$ has
  reduced order $c_1 = c / g < c$ and primitive angle $\beta_1 / c_1$ with
  $\beta_1 = \beta / g$. In particular, for $c = 9$, the $\beta = 3, 6$ terms enter with
  modulus $c_1 = 3$ and Bessel argument $\mu(n) / 3 > \mu(n) / 9$, exceeding the literal $G_1$
  exponent $\mu(n)/c$ in Lemma 5.1.
- **Counterexamples**:
  - For Theorem 1.1, `Papers.arxiv_2304_06316.not_kCrankModCount_asymp_literal`
    (`MainAsymptoticsCounterexample.lean`) refutes the literal unreduced Eq. (1.4)
    (`literalAsympM`) at composite odd modulus $c = 9$, $k = 3$, $a = 1$, $\varepsilon = 1/4$
    (where the $\beta = 3, 6$ terms combine to produce a $-e^{\mu(n)/3}/9$ discrepancy).
  - For Lemma 5.1, `Papers.arxiv_2304_06316.not_lem_bound_G1_composite`
    (`ThreeColorPartitionBounds.lean`) refutes the literal $|G_1|$ bound at composite odd
    modulus $c = 9$, $a = 1$, $n = 75$ (see also `not_b_main_literal_T0_composite` above for
    the analogous composite-$c$ discrepancy in Lemma 4.1).
- **Repair**:
  - For Theorem 1.1, `Papers.arxiv_2304_06316.kCrankModCount_asymp_reduced`
    (`MainAsymptotics.lean`) proves the exact expansion with reduced $(\beta_1, c_1)$ for all
    odd $c$, while `Papers.arxiv_2304_06316.kCrankModCount_asymp_prime` recovers Eq. (1.4)
    verbatim for odd prime $c$.
  - For Lemma 5.1, `Papers.arxiv_2304_06316.norm_crankThreeG1_le_of_prime`
    (`ThreeColorCrankBounds.lean`) proves the literal $|G_1|$ bound for prime $c$,
    `norm_crankThreeG1Coprime_le` proves it for the coprime $\beta$-subsum for all odd $c$,
    `norm_crankThreeG2_le` proves the literal $|G_2|$ bound for all odd $c$, and
    `norm_crankThreeG1_add_crankThreeG2_le` proves the combined $|G_1 + G_2|$ bound for all
    odd $c \ge 3$ (absorbing composite $c_1$-terms into the $e^{2\sqrt{2\delta_0}\mu(n)}$ term,
    since $1/3 < 2\sqrt{2\delta_0(c, 3)}$ for $c \ge 5$).

### 5. Minor proof-step discrepancies repaired during formalization

None of the following falsify the stated theorems; all were repaired cleanly in the Lean proofs:

- **Farey chord $\mathrm{Re}(1/z) < p$ (`main.tex:597, 967, 1086`) and Appell--Lerch tail (`main.tex:1042`)**:
  On $z = p/n - i p \Phi$, $\mathrm{Re}(1/z) = n / p > p$ at $\Phi = 0$ whenever $p < \sqrt{n}$,
  and on the tail $1/(p(N + p)) \le |\Phi| \le 1/(p N)$ one can have $\mathrm{Re}(1/z) / p > 1$ and
  $n |z|^2 > 2$; additionally, `main.tex:1042` drops the shifted $e^\pi$ factor in the $m \le -2$
  Appell--Lerch piece. The proofs in `FareyArcs`, `CircleMethodTailBounds`,
  `CircleMethodErrBounds`, `CircleMethodExplicitBounds`, and `CircleMethodSalieBounds` use only
  the true inequalities $\mathrm{Re}(1/z) \ge p / 2$ (and $\mathrm{Re}(1/z) \le 4p$ on the tail)
  and absorb the excess $m \le -2$ constant into the $m = 0, -1$ slack
  $(e^{k\pi/24} - 1)/(1 - e^{-\pi/c})$, proving Lemmas 4.2, 4.3, and 4.4 verbatim.
- **Count of positive $\delta^\pm$ terms (`main.tex:916, 1275`)**: The number of $r \ge 0$ with
  $\delta_{\beta, c, p, r, k}^j > 0$ can exceed $k c / 24$ by $< 1$ (e.g., $k = 3, c = 3, l = 1,
  r = 0$ gives count $1 > 3/8$). `ParameterBounds` proves the sharp bound
  $\lceil k c_1 / 24 \rceil < k c_1 / 24 + 1$.
- **Numerical values of $c_2, c_3$ (`main.tex:1293`)**: The paper prints $c_2 < 0.0085$ and
  $c_3 < 0.00002$, whereas the true sums are $c_2 \approx 0.04525 < 0.05$ and
  $c_3 \approx 8.435 \times 10^{-5} < 10^{-4}$ (`constC2_lt`, `constC3_lt` in
  `ParameterBounds.lean`). Because $c_1 < 0.2$ (`constC1_three_lt`, much smaller than the
  paper's $2.7439$), the downstream bound $f(c) < 23.56 c + 0.035$ (`errFunc3_lt`) and
  Lemma 5.2 (`abs_crankThreeErrSum_le`) still hold verbatim.
- **Mixed region in $c = 3$ strict log-subadditivity (`main.tex:1575`)**: The source checks
  $n_1, n_2 \ge 58$ and $4 \le n_1, n_2 \le 57$, omitting mixed pairs $4 \le n_2 \le 57 < n_1$.
  `ThreeColorSubadditivity.lean` proves all pairs $n_1, n_2 \ge 4$ uniformly via the exact
  $c = 3$ identity `kCrankModCount_three_three` and the elementary partition bound
  `coloredPartitionCount_one_le_exp`.
- **Log-concavity precision (`main.tex:1201--1213`)**: Proving Theorem 1.5 and Corollary 1.6
  requires $o(n^{-3/2})$ relative precision rather than leading-order equivalence alone.
  `BesselLaplace.exists_log_rademacherMainProfile_second_diff_le` establishes quantitative
  second-difference decay $-c_0 x^{-3/2}$ of the Rademacher profile, which combined with the
  exponential error gap from Theorem 1.1 yields both Corollary 1.6 and Theorem 1.5 in
  `MainAsymptotics.lean`.
