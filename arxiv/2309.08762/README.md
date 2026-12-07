# Explicit Expressions for Moments of the Duration of a 3-Player Gambler's Ruin

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Shalosh B. Ekhad and Doron Zeilberger**, *Explicit Expressions for
Moments of the Duration of a 3-Player Gambler's Ruin*, `arXiv:2309.08762` (`arXiv:2309.08762v1`,
15 September 2023).

## Formalization Notes

Formalization notes for Shalosh B. Ekhad and Doron Zeilberger, *Explicit Expressions for Moments
of the Duration of a 3-Player Gambler's Ruin*, `arXiv:2309.08762` (`arXiv:2309.08762v1`,
2023-09-15).

### 1. Three-Player Third Central Moment Prefactor (`main.tex`, lines 178–193)

- **Source location**: `main.tex`, lines 178–193
  (`arXiv:2309.08762v1`).
- **Printed statement**:
  $$m_3(D) = \frac{3ABC}{40(A + B + C)^3} \cdot P_3(A, B, C),$$
  where $P_3(A, B, C)$ is the 43-term symmetric polynomial on lines 181–193 (all of whose
  coefficients are multiples of $3$).
- **Note**: The factor of $3$ in the numerator is duplicated relative to $P_3(A, B, C)$,
  making the printed expression equal to $3 m_3(D)$. Notably, for equal capitals $A = B = C = a$,
  $P_3(a, a, a) = 702 a^6 - 810 a^4 + 108 a^2$, so dividing by $3$ yields
  $m_3(D(a, a, a)) = \frac{13}{20} a^6 + O(a^4)$ and limiting skewness
  $\frac{13}{10}\sqrt{2} \approx 1.8384776310850235634$, which agrees with the paper's reported
  limiting skewness on lines 396 and 408.
- **Counterexample**: At $(A, B, C) = (1, 1, 2)$, every step from $(1, 1, 2)$ either terminates in
  $1$ step (with probability $2/3$, when player 1 or player 2 gives a dollar) or moves to
  $(1, 2, 1)$ or $(2, 1, 1)$ (with probability $1/3$), so $D(1, 1, 2)$ is geometric on
  $\{1, 2, \dots\}$ with success probability $2/3$, mean $3/2$, and third central moment
  $m_3(D(1, 1, 2)) = 3/2$, whereas the printed formula evaluates to $9/2$
  (`Papers.arxiv_2309_08762.erratum_threePlayerCentralMoment_three_printed_false` and
  `Papers.arxiv_2309_08762.erratum_threePlayerCentralMoment_three_printed_eq_three_mul` in
  `Papers/arxiv_2309_08762/ThreePlayerMoments.lean`).
- **Formalized statement**:
  $$m_3(D) = \frac{ABC}{40(A + B + C)^3} \cdot P_3(A, B, C),$$
  proved in `Papers.arxiv_2309_08762.threePlayerCentralMoment_three`.

### 2. Central-Moment Binomial Conversion Exponent (`main.tex`, line 285)

- **Source location**: `main.tex`, line 285
  (`arXiv:2309.08762v1`).
- **Printed statement**:
  $$E[(D(A, B) - \mu)^i] = \sum_{j=0}^{i} (-\mu)^{i-j} \binom{i}{j} E[D(A, B)]^j.$$
- **Note**: The exponent $j$ is placed outside the expectation ($E[D(A, B)]^j = \mu^j$)
  rather than inside ($E[D(A, B)^j]$). With $E[D(A, B)]^j$, the right-hand side equals
  $(-\mu + \mu)^i = 0$ for every $i \ge 1$.
- **Counterexample**: At $(A, B) = (2, 1)$ and $i = 2$, $E[D(2, 1)] = 2$ and
  $m_2(D(2, 1)) = \mathrm{Var}(D(2, 1)) = 2 \ne 0$, whereas the printed sum evaluates to $0$
  (`Papers.arxiv_2309_08762.erratum_twoPlayerCentralMoment_printed_false` in
  `Papers/arxiv_2309_08762/TwoPlayerMoments.lean`).
- **Formalized statement**:
  $$E[(D(A, B) - \mu)^i] = \sum_{j=0}^{i} (-\mu)^{i-j} \binom{i}{j} E[D(A, B)^j],$$
  proved in `Papers.arxiv_2309_08762.twoPlayerCentralMoment_eq_sum_rawMoment` (and for three
  players in `Papers.arxiv_2309_08762.threePlayerCentralMoment_eq_sum_rawMoment`).

### 3. Last-Digit Floating-Point Rounding in Two-Player Scaled Moment Limits (`main.tex`, lines 376, 379)

- **Source location**: `main.tex`, lines 376 and 379
  (`arXiv:2309.08762v1`).
- **Printed values**:
  - For $i = 15$: `434668787296.09441079`
  - For $i = 19$: `39273259761289810.763`
- **Note**: While the other sixteen 20-significant-digit decimals in the two-player table
  ($i \in \{3, \dots, 20\} \setminus \{15, 19\}$) and all thirteen decimals in the three-player
  table ($i = 3, \dots, 15$) agree with the exact limits within $0.5$ ULP, the exact limits for
  $i = 15$ and $i = 19$ are
  $$\frac{71754069361466848452508}{404355826875}\sqrt{6} = 434668787296.0944108020\dots$$
  and
  $$\frac{392949772819805245598203287799012}{24508442736903125}\sqrt{6} = 39273259761289810.762489\dots,$$
  so the printed strings differ by approximately $1.20$ ULP ($1.202 \times 10^{-8} > 5 \times 10^{-9}$)
  and $0.51$ ULP ($5.107 \times 10^{-4} > 5 \times 10^{-4}$), reflecting intermediate 20-digit
  floating-point evaluation in Maple.
- **Disproof & sharp amended bounds**: Both the strict $> 0.5$-ULP discrepancy bounds on the
  printed strings (`Papers.arxiv_2309_08762.erratum_twoPlayerScaledLimit_fifteen_printed_gt_half_ulp`,
  `Papers.arxiv_2309_08762.erratum_twoPlayerScaledLimit_nineteen_printed_gt_half_ulp`) and the
  sharp $< 0.5$-ULP bounds for the nearest 20-significant-digit strings `434668787296.09441080`
  and `39273259761289810.762` (`Papers.arxiv_2309_08762.twoPlayerScaledLimit_fifteen_true_approx`,
  `Papers.arxiv_2309_08762.twoPlayerScaledLimit_nineteen_true_approx`), alongside the exact
  closed-form radical values (`twoPlayerScaledLimit_fifteen`, `twoPlayerScaledLimit_nineteen`), are
  proved in `Papers/arxiv_2309_08762/TwoPlayerAsymptotics.lean`.

## Source & Attribution

- **Title**: *Explicit Expressions for Moments of the Duration of a 3-Player Gambler's Ruin*
- **Author(s)**: Shalosh B. Ekhad, Doron Zeilberger
- **Copyright**: Copyright © 2023 Shalosh B. Ekhad, Doron Zeilberger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.08762 (`arXiv:2309.08762`, `arXiv:2309.08762v1`); arXiv
  math.CO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, and theorems in `Papers/arxiv_2309_08762/` live inside
`namespace Papers.arxiv_2309_08762` and are proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` Markov-chain,
stopping-time, probability-generating-function, and moment carriers. No external `megatheorem`
axioms or conditional hypotheses are used.

Every mathematical statement, recurrence, explicit moment formula, winning/escape bound, and
equal-capital scaled-moment limit appearing in the compiled TeX source
`main.tex` is formalized. Companion Maple output text files cited by
external URL in `main.tex` (`oGR3moms3a.txt`, `oGR3moms4a.txt`, `oGR3moms5.txt`, `oGR3moms6.txt`)
are external to the arXiv TeX source; in the two-player case, both polynomiality of binomial moments
and the equal-capital scaled-moment limit formula are proved in Lean for arbitrary moment order
`i : ℕ`. Two typographical discrepancies in `main.tex` (lines 178 and 285) and a 1–2 ULP 20th-digit
floating-point rounding drift in two entries of the two-player decimal table (lines 376 and 379) are
documented in `## Formalization Notes` alongside compiling counterexamples and sharp repaired
theorems.

## Section-to-Module Mapping

| Source section (`main.tex`) | Lean module | Key formalized results |
|:--- |:--- |:--- |
| General PGF, Taylor expansion, Stirling conversion & maximum principle (lines 158, 259–309, 312–333) | `Papers/arxiv_2309_08762/FiniteSlice.lean` | `ruinTime`, `ruinDuration`, `binomMoment`, `finite_slice_moments_api`, `finite_slice_pgf_hasSum_at_one`, `finite_slice_pgf_step`, `finite_slice_binomMoment_step`, `rawMoment_eq_sum_stirling_binomMoment`, `eq_of_finite_slice_poisson_eq`, `abs_le_of_finite_slice_poisson_le` |
| Two-player chain, PGF Eq. (1)–(2) & binomial-moment recurrence Eq. (3) (lines 57–61, 252–309) | `Papers/arxiv_2309_08762/TwoPlayerChain.lean` | `twoPlayerKernel`, `twoPlayer_ae_ruinTime_ne_top`, `twoPlayerPgf_step_on_slice`, `twoPlayerPgf_hasSum_at_one`, `twoPlayerBinomMoment_step`, `twoPlayerBinomMoment_unique`, `twoPlayer_poisson_comparison`, `twoPlayerRawMoment_eq_stirling`, `twoPlayerCentralMoment_eq_sum_rawMoment` |
| Two-player warm-up moments `E[D]`, `Var(D)`, `m_3..m_6` & degree-`2i` polynomiality (lines 62–118, 285, 305–308, 360–363) | `Papers/arxiv_2309_08762/TwoPlayerMoments.lean` | `twoPlayerBinomMoment_one`..`six`, `exists_poly_twoPlayerBinomMoment`, `twoPlayerRawMoment_one`, `twoPlayerCentralMoment_two`, `twoPlayer_variance_eq`, `twoPlayerCentralMoment_three`..`six`, `twoPlayerCentralMoment_two_diag_isBigO`, `erratum_twoPlayerCentralMoment_printed_false` |
| Three-player chain, PGF & binomial-moment recurrence (lines 127–158, 310–337) | `Papers/arxiv_2309_08762/ThreePlayerChain.lean` | `threePlayerKernel`, `threePlayer_ae_ruinTime_ne_top`, `threePlayerPgf_step_on_slice`, `threePlayerPgf_hasSum_at_one`, `threePlayerBinomMoment_step`, `threePlayerBinomMoment_unique`, `threePlayer_poisson_comparison`, `threePlayerRawMoment_eq_stirling`, `threePlayerCentralMoment_eq_sum_rawMoment` |
| Engel's expectation, ansatz `k = 3`, BLT/Stirzaker variance & `m_3, m_4` (lines 137–240, 390–393) | `Papers/arxiv_2309_08762/ThreePlayerMoments.lean` | `threePlayerBinomMoment_one`..`four`, `threePlayerRawMoment_one`, `engel_ansatz_unique_coeff`, `threePlayerCentralMoment_two`, `threePlayer_variance_eq`, `threePlayerCentralMoment_three`, `erratum_threePlayerCentralMoment_three_printed_false`, `threePlayerCentralMoment_four`, `threePlayerCentralMoment_two_diag_isBigO` |
| `k`-player ruin until one survivor & Sheldon Ross's formula (lines 339–346, 415–423) | `Papers/arxiv_2309_08762/KPlayer.lean` | `kPlayerKernel`, `kPlayer_ae_ruinTime_ne_top`, `kPlayer_binomMoment_step`, `kPlayer_poisson_unique`, `kPlayer_expectation_eq`, `kPlayerKernel_three_eq_threePlayerKernel_of_interior` |
| Winning probabilities & Diaconis–Ethier `O(1/N^3)` escape bound (lines 348–355) | `Papers/arxiv_2309_08762/EscapeProbabilities.lean` | `twoPlayerWinProb_eq`, `threePlayerWholeWinProb_eq`, `threePlayerWholeWinProb_one_one`, `threePlayerThirdFirstRuinProb_one_one_le`, `threePlayerThirdFirstRuinProb_isBigO` |
| Two-player equal-capital scaled moment limits `r = 3..20` (lines 356–386) | `Papers/arxiv_2309_08762/TwoPlayerAsymptotics.lean` | `twoPlayerScaledCentralMoment`, `twoPlayerBinomMoment_approx`, `tendsto_twoPlayerScaledCentralMoment_diag` (all `i : ℕ`), `twoPlayerScaledLimit_three`..`twenty`, `twoPlayerScaledLimit_three_approx`..`twenty_approx`, `twoPlayerScaledLimit_fifteen_true_approx`, `twoPlayerScaledLimit_nineteen_true_approx` |
| Three-player continuous `(e₂, e₃)` Poisson certificates & scaled moment limits `r = 3..15` (lines 388–413) | `Papers/arxiv_2309_08762/ThreePlayerLeadPoly.lean`, `Papers/arxiv_2309_08762/ThreePlayerAsymptotics.lean` | `evalE23_discrete_laplacian_bound`, `threePlayerLeadPoly_lap_eq`, `threePlayerBinomMoment_approx`, `tendsto_threePlayerScaledCentralMoment_diag`, `threePlayerScaledLimit_three`..`fifteen`, `threePlayerScaledLimit_three_approx`..`fifteen_approx`, `threePlayerScaledLimit_three_lt_twoPlayer`, `threePlayerScaledLimit_four_lt_twoPlayer` |
