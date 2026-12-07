# Formalization of `arXiv:2307.09853`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Renrong Mao and Ernest X.W. Xia, *A proof of a conjecture
of Mao on Beck's partition statistics modulo 8* (`arXiv:2307.09853v1`).

## Source & Attribution

- **Title**: *A proof of a conjecture of Mao on Beck's partition statistics modulo 8*
- **Author(s)**: Renrong Mao, Ernest X.W. Xia
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2307.09853v1 (`arXiv:2307.09853v1`); DOI: https://doi.org/10.1016/j.jmaa.2023.127837; *Journal of Mathematical Analysis and Applications*
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version formalized**: `arXiv:2307.09853v1` (`main.tex`,
  1,147 compiled lines).
- **Proof notes**:
  - In Section 4 of the preprint (`main.tex` lines 919–925), the authors prove `(4.3)`–`(4.5)`
    via Robins' modular-function criterion on $\Gamma_1(64)$ and the Maple package *thetaids*.
    This formalization proves the matching identities `(4.3)` (`seriesR1_eq_f1_sub_q_mul_f3`),
    `(4.5)` (`seriesR1_eq_f1_sub_q_mul_f3` / `rf1_jPair_form`), and `(4.4)`
    (`seriesR2_eq_f2_sub_q_mul_f4`) directly in `ℚ⸨X⸩` using algebraic and Weierstrass three-term
    theta-product relations under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
  - One typographical discrepancy in `main.tex` line 520
    (`[q^2,-q^3-q^3;q^8]_\infty` vs `[q^2,-q^3,-q^3;q^8]_\infty`) is repaired in Theorem 3.1
    (`theorem_thrank`) and refuted at the `q^6` coefficient in `theorem_thrank_literal_disproof`;
    see [Formalization Notes](#formalization-notes).

## Shared Carriers (`PaperLib`)

All statements use shared `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- `PaperLib.Combinatorics.Enumerative.RankCrank`: `Nat.Partition.rank`, `crank`, `beckNT`,
  `beckMOmega`, `beckNT_sub_conjugate_eq_sum_rank`, and concrete witnesses `rank_crank_witnesses`.
- `PaperLib.Combinatorics.Enumerative.BivariateCrank` & `CrankMoments`:
  `PowerSeries.beckMOmegaSeries` and `PowerSeries.beckMOmegaSeries_sub_mod_four_laurent`.
- `PaperLib.Combinatorics.Enumerative.RankBailey`: `PowerSeries.rankSeries`,
  `QCalculus.isBaileyPair_rank`.
- `PaperLib.NumberTheory.QSeries.LaurentPochhammer`: `qPochInf`, `qBracket`, `jSeries`, `jPair`,
  and formal Laurent series summability (`LaurentSeries.summableFamilyOfOrderTopFinite`).
- `PaperLib.NumberTheory.QSeries.ThetaRelations` & `WatsonBailey`: Weierstrass three-term
  identity (`weierstrass_three_term`), Jacobi triple product (`jtp_laurent`), Watson quintuple
  product (`watson_quintuple_product`), and the weak Bailey lemma (`weakBailey_hsum`).

## Paper Modules (`namespace Papers.arxiv_2307_09853`)

| Module | Key Declarations | Source Correspondence (`main.tex`) |
| :--- | :--- | :--- |
| `GeneralizedLambert.lean` | `Xlam`, symmetry & special values | Eq. (3.5), lines 558, 577 |
| `DualLaurent.lean` | `dualEmb`, `dual_qBracketUnit_one_add_eps*` | Dual-number logarithmic derivatives |
| `ChanLambert.lean` | `chan_genchan` | Chan's generalized Lambert identity, Eq. (3.7), lines 568–576 |
| `BerndtPhiPsi.lean` | `phiSeries`, `psiSeries`, `berndtOddLambert_eq_phi_sq_sub_one` | Eqs. (2.5), (2.11) |
| `PhiPsiDissection.lean` | `phiSeries_sq_eq_four_dissect`, `substAlgHom` API | Eq. (2.15), lines 480–484 |
| `ThetaDissections.lean` | `seriesA0`–`seriesB3` | Eqs. (2.3)–(2.4), (2.13)–(2.14), (3.6); lines 342–360, 462–476, 564–566 |
| `MOmegaModEight.lean` | `lemma_L_1_v1`, `lemma_L_1_v2`, `seriesF1`–`seriesF4`, `seriesR1`, `seriesR2`, `seriesR2Literal` | Lemma 2.1 (Eqs. (2.1)–(2.2)), Eqs. (4.1)–(4.2), Theorem 3.1 carriers |
| `ProductIdentities.lean` | `q_mul_bracket_neg_two_sub_neg_six`, `xlam_neg_q12_q16`, `xlam_q22_q16` | Lemma 3.2 (unlabeled in source; Eqs. (3.2)–(3.4)), lines 537–599 |
| `ProductIdentitiesRf.lean` | `seriesR1_eq_f1_sub_q_mul_f3`, `rf1_jPair_form`, `seriesR2_eq_f2_sub_q_mul_f4` | Matching identities Eqs. (4.3), (4.5), (4.4); lines 890–925 |
| `ChanThreePole.lean` | `chan_three_pole_pf_unit`, `chan_three_pole_pf` | Three-pole generalized Lambert identity |
| `MaoThreeTermPrep.lean`, `MaoThreeTermFinite.lean`, `MaoThreeTerm.lean` | `mao_chan0`, `maoS1`, `maoS2`, `mao_chan1` | Mao's three-pole identities, Eqs. (3.8)–(3.11) |
| `RankBaileyPrep.lean`, `RankBaileyDiff.lean` | `mao_nt_diff_genfun` | Eq. (3.25), lines 778–784 |
| `RankModEightSplit.lean` | `ntDiffSeries`, `nt_2_8_diff_split_mod4` | Eq. (3.26), lines 800–817 |
| `RankModEightPrep.lean`, `RankModEightPosLemmas.lean`, `RankModEightNegLemmas.lean` | `lemma_3_3_neg_eq_{41,42,49,410}`, `lemma_3_3_pos_eq_{411,422,499,41010}` | Lemma 3.3 (unlabeled in source; Eqs. (3.12)–(3.19)), lines 629–774 |
| `RankEvenGenFun.lean` | `seriesL`, `nt_2_8_diff_eq_odd_bilat_add_L`, `theorem_thrank`, `seriesR2_sub_seriesR2Literal_coeff_six`, `theorem_thrank_literal_disproof` | Eq. (3.27), Theorem 3.1 (Eq. (3.1)), line 520 disproof |
| `MainTheorem.lean` | `theorem_thmain_genfun`, `theorem_thmain`, `conjecture_c8`, `thmain_c8_witness_six` | Theorem 1.2, Conjecture 1.1 |

## Building & Checking

```bash
lake build
lake exe axioms --module Papers.arxiv_2307_09853
```

## Formalization Notes

Source: Renrong Mao and Ernest X.W. Xia, *A proof of a conjecture of Mao on Beck's partition
statistics modulo 8* (`arXiv:2307.09853v1`, compiled source `main.tex`).

### 1. Missing Comma in $R_2(q)$ (`main.tex` line 520)

- **Location**: Theorem 3.1, Eq. (3.1), `main.tex`
  line 520, in the numerator of the third summand inside $R_2(q)$.
- **Compiled text**:
  ```tex
  -\frac{3q[q^2,-q^3-q^3;q^{8}]_\infty }{2[-1,q,q^{3},q^3,q^3;q^{8}]_\infty }
  ```
- **Mathematical discrepancy**: A comma is missing between the two `-q^3` entries inside
  `[q^2,-q^3-q^3;q^{8}]_\infty`. Interpreted literally, `-q^3 - q^3 = -2q^3` produces the
  single $q$-bracket $[q^2, -2q^3; q^8]_\infty$ (`Papers.arxiv_2307_09853.seriesR2Literal`)
  rather than the intended product $[q^2, -q^3, -q^3; q^8]_\infty$
  (`Papers.arxiv_2307_09853.seriesR2`; compare the first, second, and fourth summands on lines
  516, 518, and 521, which print `[q^2,-q^3,-q^3;q^{8}]_\infty`,
  `[-q^3,-q^3,q^4;q^{8}]_\infty`, and `[-q,-q,q^4;q^{8}]_\infty`).
- **Counterexample & formal verification**: In
  [`Papers/arxiv_2307_09853/RankEvenGenFun.lean`](Papers/arxiv_2307_09853/RankEvenGenFun.lean), we formalize both
  `seriesR2` (repaired) and `seriesR2Literal` (literal `main.tex` line 520) over `ℚ⸨X⸩` with
  $q = \mathrm{single}\;1\;1$:
  - `Papers.arxiv_2307_09853.seriesR2_sub_seriesR2Literal_coeff_six` proves that
    `(seriesR2 q - seriesR2Literal q).coeff 6 = -9 / 8 ≠ 0`.
  - `Papers.arxiv_2307_09853.theorem_thrank_literal_disproof` proves that
    `((ntDiffEvenSeries ℚ : ℚ⟦X⟧) : ℚ⸨X⸩) ≠ seriesR1 q + seriesR2Literal q`.
  - `Papers.arxiv_2307_09853.theorem_thrank`, `theorem_thmain`, and `conjecture_c8` all hold
    for the repaired `seriesR2`.
