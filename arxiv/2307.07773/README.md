# Lower Bounds for Matroid Optimization Problems with a Linear Constraint

Lean 4 formalization of *Lower Bounds for Matroid Optimization Problems with a Linear Constraint*
by Ilan Doron-Arad, Ariel Kulik, and Hadas Shachnai (`arXiv:2307.07773`).

## Source & Attribution

- **Title**: *Lower Bounds for Matroid Optimization Problems with a Linear Constraint*
- **Author(s)**: Ilan Doron-Arad, Ariel Kulik, Hadas Shachnai
- **Copyright**: Copyright © 2023 Ilan Doron-Arad, Ariel Kulik, Hadas Shachnai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.07773 (`arXiv:2307.07773`); arXiv:2307.07773
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, combinatorial lemmas, oracle query lower bounds, unified
reductions, and Turing-machine complexity lower bounds in `main.tex`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), reusing Mathlib's
`Matroid`, CSLib's query-tree monad `FreeM`, and CslibFrontier's matroid independence oracle
(`IndepQuery`, `matroidGreedySelect`), probability distributions (`Convexity.StdSimplex`),
multi-tape Turing machine complexity classes (`Turing.MultiTapeTM`, `P`, `NP`), and Cook–Levin
completeness (`SAT_npComplete`).

All declarations live in `namespace Papers.arxiv_2307_07773` and are exported from
[Papers/arxiv_2307_07773.lean](Papers/arxiv_2307_07773/):

- [PiMatroid.lean](Papers/arxiv_2307_07773/PiMatroid.lean) — $\Pi$-matroids $M_{n,k,\alpha}(\Pi)$, Exact Matroid Basis
  (EMB), induced instances $I_{n,k,\alpha}(\Pi)$, and the combinatorial parameter existence lemma
  (`claim_H1`).
- [OracleEMB.lean](Papers/arxiv_2307_07773/OracleEMB.lean) — Randomized independence-oracle query model for EMB,
  counting lemmas (`claim_H2`, `claim_H3`), and the unconditional pseudo-polynomial query lower
  bound (`no_randomized_pseudopoly_oracle_EMB`, Theorem 1.3).
- [Reduction.lean](Papers/arxiv_2307_07773/Reduction.lean) — Non-trivial MOL parameter space
  $\mathcal{Q} = \mathcal{P} \setminus \{(\min, \mathrm{IS}, \le)\}$, unified reduction $R_P(I)$
  from EMB to $P$-MOL, Lemmas 3.3–3.6, and the reduction correctness theorem (`reduction_main`,
  Theorem 3.2), together with counterexample witnesses documenting the negative-bound edge case.
- [OracleMOL.lean](Papers/arxiv_2307_07773/OracleMOL.lean) — Oracle $P$-MOL randomized FPTAS model and unconditional lower
  bound ruling out any randomized FPTAS for every non-trivial oracle $P$-MOL problem
  (`no_randomized_fptas_oracle_MOL`, Theorem 1.1).
- [SatMatroid.lean](Papers/arxiv_2307_07773/SatMatroid.lean) — Polynomial-time matroid decoders (`MatroidDecoder`),
  SAT-matroids (`satMatroid`), the SAT-decoder `fSAT`, its polynomial encoding-size bound
  (`length_encSATCode_le`), polynomial-time rank formula (`fSATRank`), and structured
  $f_{\mathrm{SAT}}$-decoded EMB instances (`IsStructuredEMB`, `obs_YesNoD`).
- [DecodedHardness.lean](Papers/arxiv_2307_07773/DecodedHardness.lean) — Conditional lower bounds in the standard
  multi-tape Turing-machine model assuming $\mathrm{P} \neq \mathrm{NP}$ (`PNeNP`):
  hardness of structured $f_{\mathrm{SAT}}$-decoded EMB (`no_polytime_structured_fSAT_EMB`,
  Lemma 4.7), pseudo-polynomial lower bounds (`no_pseudopoly_fSAT_EMB`, Theorem 4.8;
  `exists_decoder_no_pseudopoly_EMB`, Theorem 4.2), and non-existence of FPTAS for every
  non-trivial $f_{\mathrm{SAT}}$-decoded $P$-MOL (`no_fptas_fSAT_MOL`, Lemma 4.9;
  `exists_decoder_no_fptas_MOL`, Theorem 4.3), plus a sharpness witness showing that the excluded
  trivial problem $(\min, \mathrm{IS}, \le)$-MOL admits a polynomial-time exact solver for every
  matroid decoder (`hasDecodedFPTAS_trivial_MOL`).

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** The Section 4 complexity lower
  bounds (`no_polytime_structured_fSAT_EMB`, `no_pseudopoly_fSAT_EMB`,
  `exists_decoder_no_pseudopoly_EMB`, `no_fptas_fSAT_MOL`, `exists_decoder_no_fptas_MOL`) take
  `Papers.arxiv_2307_07773.PNeNP` (`Cslib.Complexity.P encBits ≠ Cslib.Complexity.NP encBits`)
  as an explicit `Prop` hypothesis, matching the source paper's stated $\mathrm{P} \neq \mathrm{NP}$
  assumption.

## Formalization Map

All declarations below are in `namespace Papers.arxiv_2307_07773`.

| Paper item (`main.tex` line) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Theorem 1.1 (`thm:main`, L321) | `no_randomized_fptas_oracle_MOL` | `OracleMOL.lean` |
| Definition 1.2 (`def:EMB`, L346) | `EMBInstance`, `EMBInstance.IsSolution`, `EMBInstance.IsYes` | `PiMatroid.lean` |
| Theorem 1.3 (`thm:emb`, L359) | `no_randomized_pseudopoly_oracle_EMB` | `OracleEMB.lean` |
| Definition 2.1 (`def:Matroid`, L507) | `piFamilyJ`, `piFamilyK`, `piFamilyL`, `piIndepPred`, `piMatroid` | `PiMatroid.lean` |
| Lemma 2.2 (`lem:1`, L552) | `piMatroid_isMatroid` | `PiMatroid.lean` |
| Definition 2.3 (`def:EMBpi`, L579) | `inducedEMB` | `PiMatroid.lean` |
| Observation 2.4 (`obs:YesNo`, L589) | `inducedEMB_isSolution_iff`, `inducedEMB_isYes_iff` | `PiMatroid.lean` |
| Claim 2.5 (`claim:H1`, L704) | `familyF`, `claim_H1` | `PiMatroid.lean` |
| Claim 2.6 (`claim:H2`, L736) | `claim_H2_param`, `claim_H2` | `OracleEMB.lean` |
| Claim 2.7 (`claim:H3`, L758) | `heavyQueriedSet`, `claim_H3` | `OracleEMB.lean` |
| Definition 3.1 (`def:reduction`, L825) | `MOLParam`, `MOLInstance`, `EMBInstance.reduce` | `Reduction.lean` |
| Theorem 3.2 (`thm:H`, L855) | `reduction_main` | `Reduction.lean` |
| Lemma 3.3 (`lem:FD2`, L896) | `emb_solution_of_reduce_solution` | `Reduction.lean` |
| Lemma 3.4 (`lem:FD1`, L914) | `reduce_solution_of_emb_solution` | `Reduction.lean` |
| Lemma 3.5 (`lem:OptMaxBound`, L937) | `reduce_value_le_of_max` | `Reduction.lean` |
| Lemma 3.6 (`lem:OptMinBound`, L979) | `reduce_value_ge_of_min` | `Reduction.lean` |
| Definition 4.1 (`def:encode`, L1073) | `MatroidDecoder`, `MatroidDecoder.indep_time_poly_in_code` | `SatMatroid.lean` |
| Theorem 4.2 (`thm:embA`, L1172) | `exists_decoder_no_pseudopoly_EMB` | `DecodedHardness.lean` |
| Theorem 4.3 (`thm:mainA`, L1202) | `exists_decoder_no_fptas_MOL` | `DecodedHardness.lean` |
| Definition 4.4 (`def:SATmatroid`, L1219) | `SATInstance`, `SATCodeValid`, `satMatroid` | `SatMatroid.lean` |
| Definition 4.5 (`def:SATencoder`, L1226) | `encSATCode`, `fSAT` | `SatMatroid.lean` |
| Lemma 4.5 (`lem:encodable`, L1231) | `fSAT`, `length_encSATCode_le` | `SatMatroid.lean` |
| Definition 4.6 (`def:problemE`, L1262) | `DecodedEMBInstance`, `IsStructuredEMB`, `mkStructuredEMB` | `SatMatroid.lean` |
| Observation 4.7 (`obs:YesNoD`, L1270) | `obs_YesNoD`, `obs_YesNoD_isYes` | `SatMatroid.lean` |
| Lemma 4.7 (`lem:SAT`, L1283) | `no_polytime_structured_fSAT_EMB`, `no_polytime_structured_fSAT_EMB_full` | `DecodedHardness.lean` |
| Theorem 4.8 (`thm:embD`, L1316) | `no_pseudopoly_fSAT_EMB`, `no_pseudopoly_fSAT_EMB_with_code` | `DecodedHardness.lean` |
| Lemma 4.9 (`thm:mainD`, L1335) | `DecodedMOLInstance`, `HasDecodedFPTAS`, `no_fptas_fSAT_MOL` | `DecodedHardness.lean` |

## Formalization Notes

1. **Nonnegativity of the reduced bound $L_{I,P}$ in Definition 3.1 (`def:reduction`, `main.tex:843`)
   and Lemma 3.6 (`lem:OptMinBound`, `main.tex:979`–`982`, `arXiv:2307.07773`):**
   The $P$-MOL problem definition (`main.tex:283, 1185`) requires $L \in \mathbb{R}_{\ge 0}$,
   whereas Definition 1.2 (`def:EMB`, `main.tex:346`) permits any $T \in \mathbb{N}$. When
   $d(P) = 1$ and $T > k_I \cdot H_I$, the formula $L_{I,P} = k_I \cdot H_I + T \cdot (-1)^{d(P)}$
   is strictly negative; this is witnessed by
   `Papers.arxiv_2307_07773.redBoundInt_neg_counterexample` ($E = \{1\}$, free matroid,
   $c \equiv 0$, $T = 3$, $P = (\max, \mathrm{IS}, \ge)$, giving $L_{I,P} = -1$). Truncating
   $L_{I,P}$ to $\max(0, k_I \cdot H_I - T) \in \mathbb{N}$ makes Lemma 3.6 (`lem:OptMinBound`)
   fail when $T > k_I \cdot H_I$, witnessed by
   `Papers.arxiv_2307_07773.optMinBound_truncated_counterexample` ($E = \emptyset$, $k_I = 0$,
   $T = 1$, $P = (\min, \mathrm{bases}, \le)$). Adding the sharp hypothesis $T \le k_I \cdot H_I$
   keeps $L_{I,P} \in \mathbb{N} \subseteq \mathbb{R}_{\ge 0}$ without truncation and restores
   Lemma 3.6 (`Papers.arxiv_2307_07773.reduce_value_ge_of_min`). Since every EMB yes-instance
   automatically satisfies $T \le k_I \cdot H_I$
   (`Papers.arxiv_2307_07773.EMBInstance.target_le_rank_mul_scaleH_of_isYes`), Theorem 3.2
   (`thm:H`, `reduction_main`) and all downstream hardness theorems (`thm:main`, `thm:mainD`,
   `thm:mainA`) hold unconditionally without restricting $T$: the reduction algorithms check
   $k_I \cdot H_I < T$ first and reject immediately if so.

2. **Code-length parameter in the proof of Lemma 4.9 (`thm:mainD`, `main.tex:1356`–`1357`,
   `arXiv:2307.07773`):**
   The proof of Lemma 4.9 estimates the time to construct $X = (I, v_J, w_{J,P}, L_{J,P})$ and run
   the reduction algorithm $\mathcal{B}$ on an arbitrary $f_{\mathrm{SAT}}$-decoded EMB instance
   $U = (I, c, T)$ as $(n \cdot (T + 2) \cdot m)^{O(1)}$, omitting the bitstring length $|I|$
   (which can exceed $(n \cdot (T + 2) \cdot m)^{O(1)}$ on arbitrary codes $I$ with many clauses
   and small $n$). The theorem statement itself holds unconditionally as written: our proof of
   `Papers.arxiv_2307_07773.no_fptas_fSAT_MOL` evaluates the reduction directly on structured
   instances `mkStructuredEMB A k α` (where $|I|, n, T, m, \varepsilon_J^{-1}$ are all bounded by
   $|A|^{O(1)}$), contradicting `PNeNP` via `SAT ∈ P` directly. Likewise, we prove both the
   strengthened bound including $|I| + 1$ (`no_pseudopoly_fSAT_EMB_with_code`) and the literal
   statement of Theorem 4.8 (`no_pseudopoly_fSAT_EMB`).
