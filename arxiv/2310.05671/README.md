# Convexity and Monotonicity of the PMF of the Poisson Distribution of Order $k$

Lean 4 formalization of S. R. Mane's preprint *Convexity and monotonicity of the probability mass
function of the Poisson distribution of order $k$* (`arXiv:2310.05671`, dated 2023-10-09; compiled
source `CC23_8.tex`).

## Formalization Notes

Notes on statement and display discrepancies encountered while formalizing S. R. Mane's preprint
*Convexity and monotonicity of the probability mass function of the Poisson distribution of order
$k$* (`CC23_8.tex`, `arXiv:2310.05671`, dated 2023-10-09). All
counterexamples and amended identities are verified in `Papers/arxiv_2310_05671/Errata.lean` on the
canonical carrier `ProbabilityTheory.poissonOrderMeasure` / `poissonOrderScaledPMF` under the
paper's standing assumptions ($k \ge 2$, $\lambda > 0$).

### 1. Alternating sign exponent in the backward finite-difference definition

- **Source location**: `CC23_8.tex`, Section 3,
  eq. `\eqref{eq:Delta_m_def}` (line 446) and the proof display of Proposition `\ref{prop:monotone_m}`
  (line 514).
- **Note**: Eq. `\eqref{eq:Delta_m_def}` defines
  $\Delta_m(n) = \sum_{j=0}^m \binom{m}{j} (-1)^{j-1} p_{n-j}$ (exponent `j - 1`), and line 514
  repeats `(-1)^{j-1}`. Because $(-1)^{0-1} = -1$, this sign convention negates the intended
  backward finite difference, disagreeing with eqs. `\eqref{eq:fd_1_2}` ($\Delta_1(n) = p_n - p_{n-1}$,
  $\Delta_2(n) = p_n - 2p_{n-1} + p_{n-2}$) and making Proposition `\ref{prop:monotone_m}`
  ($\Delta_m(n) > 0$) false for every $k \ge 2$, $\lambda > 0$, $1 \le m \le k - 1$, and
  $m + 1 \le n \le k$.
- **Counterexample and formalization**:
  - `ProbabilityTheory.rawAlternatingBackwardDiff_eq_neg_backwardDiff` shows the literal `(-1)^{j-1}`
    formula equals `-poissonOrderBackwardDiff k r m n`, and
    `ProbabilityTheory.rawAlternatingBackwardDiff_two_one_two_lt_zero` evaluates it at
    $k = 2, \lambda = 1, m = 1, n = 2$ to $-1/2 < 0$ (and `rawAlternatingBackwardDiff_two_one_two_ne_diff`
    shows $-1/2 \ne h_2(2; 1) - h_2(1; 1) = 1/2$).
  - Amended definition `ProbabilityTheory.poissonOrderBackwardDiff` uses `(-1)^j` (equivalently the
    iterated Mathlib forward difference `(fwdDiff 1)^[m] (poissonOrderScaledPMF k r) (n - m)`),
    with amended Proposition `\ref{prop:monotone_m}` proved in `poissonOrderBackwardDiff_pos_of_le`
    and `ProbabilityTheory.poissonOrderBackwardDiff_firstBlock_pos` (in `FirstBlock.lean`).

### 2. Coefficient of $\lambda^4$ in $p_6 + p_4 - 2 p_5$ for $k = 3$

- **Source location**: `CC23_8.tex`, Section 4, first line of the display for $p_6 + p_4 - 2 p_5$ (line 623).
- **Note**: Line 623 writes $p_6 + p_4 - 2 p_5 = \frac{\lambda^6}{720} + \frac{\lambda^5}{40} + \frac{7\lambda^4}{24} - \frac{\lambda^3}{3}$, whereas the true $\lambda^4$ coefficient from $p_4, p_5, p_6$ is $\frac{5}{12} + \frac{1}{24} - \frac{2}{6} = \frac{1}{8}$ (as correctly written on the factored line 625, $\lambda^3(\frac{\lambda^3}{720} + \frac{\lambda^2}{40} + \frac{\lambda}{8} - \frac{1}{3})$).
- **Counterexample and formalization**:
  - `ProbabilityTheory.not_k3_second_diff_seven_twentyfourths` evaluates $k = 3, \lambda = 1$: the true
    value is $-131/720$ while line 623 yields $-11/720$; `not_k3_second_diff_seven_twentyfourths_of_ne_zero`
    proves inequality for every $\lambda \ne 0$.
  - Amended identity: `ProbabilityTheory.poissonOrderScaledPMF_three_second_diff_six_expanded` (and
    `poissonOrderScaledPMF_three_second_diff_six` in `Defs.lean`).

### 3. Intermediate exponent typo in the $\Delta_1(n)$ series expansion

- **Source location**: `CC23_8.tex`, Section 4, second line of the expansion of $p_n - p_{n-1}$ (line 686).
- **Note**: Simplifying the $\lambda^3$ terms $(n - 2)\frac{\lambda^3}{3!} - (n - k - 2)\frac{\lambda^3}{2!}$
  from line 684, line 686 prints $-\frac{\lambda^2}{2} + (n - 2 - 3n + 3k + 6)\frac{\lambda^4}{4!} + \dots$
  (using $\lambda^4/4!$ instead of $\lambda^3/3!$; the next line 688 restores $\lambda^3/3!$). If the
  ellipsis denotes $O(\lambda^4)$ remainder terms, line 686 misses the nonzero $\lambda^3$ term
  $(3k + 4 - 2n)\frac{\lambda^3}{3!}$.
- **Counterexample and formalization**:
  - `ProbabilityTheory.not_delta1_cubic_term_quartic` and
    `ProbabilityTheory.poissonOrderScaledPMF_two_four_sub_three_ne_quartic_trunc` verify at
    $k = 2, n = 4, \lambda = 1$ that the truncated quartic-replacement expression equals $-5/12$,
    disagreeing with both the $\lambda^3$-order truncation $-1/6$ and the exact value $p_4 - p_3 = -1/8$.
  - Amended identities: `ProbabilityTheory.poissonOrderScaledPMF_sub_block_two`,
    `ProbabilityTheory.poissonOrderScaledPMF_add_two_sub_add_one_expansion`, and
    `ProbabilityTheory.poissonOrderBackwardDiff_one_secondBlock_expansion` (in `SecondBlock.lean`).

### 4. Defining equation quoted for $\lambda_{3,4}$ at $k = 2$

- **Source location**: `CC23_8.tex`, Section 4, unlabelled Remark after Conjecture `\ref{conj:upbound_monotone_decrease}`
  (line 740).
- **Note**: For $k = 2$, line 740 states that $\lambda_{k+1,k+2}$ is the positive real root of
  $\frac{1}{6}\lambda^3 + \frac{1}{2}\lambda^2 - \lambda = 0$ and gives its value as $2(\sqrt{7} - 2)$.
  The polynomial $\frac{1}{6}\lambda^3 + \frac{1}{2}\lambda^2 - \lambda$ is actually $p_3 - p_2$
  (whose positive root is $(\sqrt{33} - 3)/2 \simeq 1.37228$), whereas $\lambda_{3,4} = 2(\sqrt{7} - 2)$
  is the positive root of $p_4 - p_3 = \frac{1}{24}\lambda^4 + \frac{1}{3}\lambda^3 - \frac{1}{2}\lambda^2 = 0$.
- **Counterexample and formalization**:
  - `ProbabilityTheory.k2_adjRoot_cubic_lt_zero` and `ProbabilityTheory.not_k2_adjRoot_cubic_eq_zero`
    prove that $\frac{1}{6} r^3 + \frac{1}{2} r^2 - r < 0$ (hence $\ne 0$) at $r = 2(\sqrt{7} - 2)$.
  - Amended statements: `ProbabilityTheory.k2_adjRoot_quartic_eq_zero`,
    `ProbabilityTheory.poissonOrderScaledPMF_two_four_sub_three_eq_zero_iff`, and
    `ProbabilityTheory.exists_pos_poissonOrderMeasure_two_four_eq_three_adjRoot`.

## Source & Attribution

- **Title**: *Convexity and monotonicity of the probability mass function of the Poisson
  distribution of order $k$*
- **Author / Creator**: S. R. Mane
- **Source**: [arXiv:2310.05671](https://arxiv.org/abs/2310.05671) (`arXiv:2310.05671`, preprint
  dated 2023-10-09; staged source `CC23_8.tex`; no separate version
  suffix is recorded in `SOURCE_LICENSE.txt`)
- **Copyright**: Copyright © 2023 S. R. Mane (retained under CC BY 4.0)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (legalcode:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work is provided as-is without warranties of any kind (see
  Section 5 of the CC BY 4.0 license).
- **Modification / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2310_05671.lean` and
  `Papers/arxiv_2310_05671/**/*.lean`) together with `README.md` are an
  AI-generated formalization adapted from the source preprint.
- **Non-Endorsement**: No endorsement by the original author is implied.

## Scope & Mathematical Status

All formalizable compiled definitions, propositions, examples, cited auxiliary bounds, and both main
conjectures in `CC23_8.tex` are formalized and **proved
unconditionally under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with
no unproven conjectures or custom axioms:

- **Canonical probabilistic carrier**: The Poisson distribution of order $k$ with rate
  $r \in \mathbb{R}_{\ge 0}$ is modeled as a genuine probability measure
  `ProbabilityTheory.poissonOrderMeasure k r : Measure ℕ` (a compound Poisson law with intensity
  $k r$ and uniform jump distribution on $\{1, \dots, k\}$), proven equal to the law of
  $\sum_{j=1}^k j X_j$ for i.i.d. $\mathrm{Poisson}(r)$ counts and to the multinomial partition-sum
  PMF of Definition 1.1 (`PaperLib.Probability.Distributions.PoissonOrder.Basic`). The
  Kostadinova–Minkova alternating binomial formula and order-two closed form are proven via formal
  power series (`PaperLib.Probability.Distributions.PoissonOrder.Combinatorics`).
- **First block $[1, k]$ (Section 3)**: After repairing the alternating sign exponent in the
  backward finite-difference definition (`(-1)^j` rather than `(-1)^{j-1}`; see `## Formalization Notes`), all
  finite differences $\Delta_m(n)$ for $1 \le m \le k - 1$ and $m + 1 \le n \le k$ are proved
  strictly positive on both the scaled and unscaled PMFs (`FirstBlock.lean`).
- **Second block $[k+1, 2k]$, inductive tail, and exact threshold (Sections 4–5)**:
  - Proposition 4.1 (`prop:inductionproof`), asymptotic second-block decrease and concavity for
    small $\lambda > 0$ ($\lambda_k^{\mathrm{dec}} > 0$), and the cited sufficiency bounds
    $0 < \lambda \le r_k$ and $0 < \lambda \le t_k$ for $p_{k+1} < p_k$ are all proved
    unconditionally (`SecondBlock.lean`).
  - **Conjecture 4.4** is proved unconditionally: for
    every $k \ge 2$, $\lambda_k^{\mathrm{dec}} = \lambda_{k+1,k+2}$ (the unique positive root of
    $p_{k+2} - p_{k+1} = 0$), strict decrease $f_k(n+1; \lambda) < f_k(n; \lambda)$ holds for
    all $n \ge k$ if and only if $0 < \lambda < \lambda_{k+1,k+2}$, and at the boundary
    $\lambda = \lambda_{k+1,k+2}$ one has $p_{k+1} < p_k$, $p_{k+1} = p_{k+2}$, and strict decrease
    for all $n \ge k + 2$ (`Threshold.lean`).
  - **Proposition 4.9** (`\lambda_k^{\mathrm{dec}} < 4 / (k + 1)`), **Conjecture 5.1** (strict
    decrease for all $n \ge k$ whenever $0 < \lambda < 9/(4k - 1)$, with
    $9/(4k - 1) < \lambda_k^{\mathrm{dec}}$), **Remark 5.2** (failure of monotonicity at
    $\lambda = 9.05/(4k - 1)$ for every $k \ge 2$), and $10^{-6}$-accurate rational brackets for
    Table 1 ($2 \le k \le 10$) are all proved unconditionally (`Threshold.lean`).
- **Not formalized**: Exploratory numerical regression fits over $2 \le k \le 40000$ in Section 5
  (lines 802–833) and figure plots are empirical observations rather than theorem statements; the
  Table 1 brackets for $k \in \{100, 1000, 10000, 20000, 30000, 40000\}$ are not instantiated
  explicitly beyond $k = 10$, while the general inequalities $9/(4k - 1) < \lambda_{k+1,k+2} <
  9.05/(4k - 1)$ hold for all $k \ge 2$.

## Section-to-Module Mapping

| Source Section / Label | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1–2 (`def:pmf_Poisson_order_k`, `eq:KM_rechk`, `eq:KM_Thm1`) | `PaperLib.Probability.Distributions.PoissonOrder.{Basic,Combinatorics}`, `Papers.arxiv_2310_05671.Defs` | `poissonOrderMeasure`, `poissonOrderPoly`, `poissonOrderPMF`, `poissonOrderScaledPMF`, `poissonOrderKappa`, `poissonOrderLevelOneRoot`, `poissonOrderLevelTwoRoot`, `poissonOrderDecSup`, `poissonOrderBackwardDiff` |
| Sec. 2.2 (`sec:validation`, `eq:pmf_k2`, `eq:poly_k2`) | `Defs`, `FirstBlock` | `poissonOrderScaledPMF_two_zero` .. `eight`, `poissonOrderScaledPMF_two_eq_sum`, `poissonOrderScaledPMF_two_eq_kostadinovaMinkova_le_eight` |
| Sec. 3 (`sec:block1k`, `prop:monotone_m`, `eq:KP_incseq_pn`) | `FirstBlock` | `poissonOrderBackwardDiff_firstBlock_eq_sum`, `poissonOrderBackwardDiff_firstBlock_pos`, `fwdDiff_iter_poissonOrderPMF_firstBlock_pos`, `poissonOrderPMF_strictMonoOn_firstBlock` |
| Sec. 4 (`prop:inductionproof`, `def:def_lam_pk1k2`, $k = 2, 3, 10$) | `SecondBlock` | `poissonOrderPMF_succ_lt_of_strictAnti`, `poissonOrderBackwardDiff_one_secondBlock`, `poissonOrderBackwardDiff_two_secondBlock`, `poissonOrderDecSup_pos`, `poissonOrderAdjRoot`, `poissonOrderAdjRoot_two_eq`, `poissonOrderAdjRoot_three_eq_cardano`, `poissonOrderScaledPMF_ten_one_fifth_strictAntiOn`, `poissonOrderScaledPMF_ten_three_tenths_local_peak` |
| Sec. 4–5 (`conj:upbound_monotone_decrease`, `eq:lambda_dec_upbound`, `conj:suff_not_nec_upbound_monotone_decrease`, `tb:lam_pk1k2`) | `Threshold` | `poissonOrderPMF_strictAnti_Ici_iff_lt_adjRoot`, `poissonOrderDecSup_eq_adjRoot`, `conjectureUpboundMonotoneDecrease`, `poissonOrderDecSup_lt_four_div_succ`, `nine_div_four_mul_sub_one_lt_adjRoot`, `conjectureSuffNotNecUpboundMonotoneDecrease`, `adjRoot_lt_905_div_four_mul_sub_one`, `not_poissonOrderPMF_anti_at_905_div`, `poissonOrderAdjRoot_table_bounds_le_ten` |
| Statement discrepancies & counterexamples | `Errata` | `rawAlternatingBackwardDiff_two_one_two_lt_zero`, `not_k3_second_diff_seven_twentyfourths`, `not_delta1_cubic_term_quartic`, `not_k2_adjRoot_cubic_eq_zero` |
