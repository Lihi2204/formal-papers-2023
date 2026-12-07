# Formalization of "The Strength of Equality Oracles in Communication"

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.ITCS.2023.89`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 (`v4.36.0`) formalization of Toniann Pitassi, Morgan
Shirley, and Adi Shraibman, *"The Strength of Equality Oracles in Communication"* (LIPIcs ITCS
2023), covering every core definition, lemma, theorem, and corollary unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *The Strength of Equality Oracles in Communication*
- **Author(s)**: Toniann Pitassi, Morgan Shirley, and Adi Shraibman
- **Copyright**: Copyright © Toniann Pitassi, Morgan Shirley, and Adi Shraibman (retained under CC BY 4.0).
- **Source**: `lipics-itcs-2023-89`; DOI: https://doi.org/10.4230/LIPIcs.ITCS.2023.89; LIPIcs ITCS 2023
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the published LIPIcs ITCS 2023 proceedings paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/lipics_itcs_2023_89/Umbrella.lean`: Root barrel importing all submodules and providing
  concrete intended-domain non-vacuity witnesses (`nonVacuity_blocky_witness`,
  `nonVacuity_iip6_witness`, `nonVacuity_sinkXor_witness`).
- `Papers/lipics_itcs_2023_89/Bollobas.lean`: Bollobás's Two Families Theorem
  (`bollobas_two_families`), the binomial upper bound `choose_add_le_exp_two_sqrt`, and
  the logarithmic corollary `half_log_le_sqrt_of_bollobas`.
- `Papers/lipics_itcs_2023_89/Blocky.lean`: Blocky matrices (`IsBlocky`, `IsBlocky.not_contains_2x2`
  and full characterizations), blocky cover/partition numbers (`blockyCoverNum`,
  `blockyPartitionNum`), Equality-oracle deterministic/nondeterministic/unambiguous/many-one
  protocols (`EqProtocol`, `NondetEqProtocol`, `ManyOneEqProtocol`), `MA^{cc}`/`coMA^{cc}`/
  `coRP^{cc}`/`BPP^{cc}` complexities, and polylog complexity classes (`ClassPcc`, `ClasscoRPcc`,
  `ClassBPPcc`, `ClassMAcc`, `ClasscoMAcc`, `ClassPEQcc`, `ClassUPEQcc`, `ClasscoUPEQcc`,
  `ClassNPEQcc`, `ClassUEQcc`, `ClassExistsEQcc`) together with baseline inclusions.
- `Papers/lipics_itcs_2023_89/BinaryGamma2.lean`: Binary factorization measures `gamma2B`
  ($\gamma_{2,B}$) and `gamma2BInf` ($\gamma_{2,B}^\infty$), Lemmas 15–20, Corollary 21, exact
  evaluations `gamma2B_eq_sqrt` and `gamma2BInf_eq_sqrt`, quadratic subadditivity
  `gamma2B_add_le_sq_add_sq`, and the counterexample witness `lemma19_counterexample`.
- `Papers/lipics_itcs_2023_89/EqualityChar.lean`: Lemmas 22–24, **Theorem 2**
  (`theorem2_upEq_characterization`, `theorem2_npEq_characterization`), and **Corollary 3**
  (`corollary3_classUPEQcc_eq_classUEQcc`, `corollary3_classNPEQcc_eq_classExistsEQcc`).
- `Papers/lipics_itcs_2023_89/EqSim.lean`: Random-hashing simulations of `∃·EQ^{cc}` in
  `MA^{cc}` (`maComplexity_le_existsEqComplexity_add_two`, `classUPEQcc_subset_classMAcc`) and
  `P^{EQcc}` in `BPP^{cc}` / `coMA^{cc}` (`bppComplexity_le_of_eqProtocol`,
  `classPEQcc_subset_classBPPcc`, `classPEQcc_subset_classcoMAcc`).
- `Papers/lipics_itcs_2023_89/SinkXor.lean`: Tournament sink XOR-lift (`sink`, `sinkXor`,
  `sinkXorFamily`, Definition 25), Lemma 26 (`lemma26_uEqComplexity_sinkXor_le`), unconditional
  Chattopadhyay–Mande–Sherif lower bound via Shearer's lemma (`coMaComplexity_sinkXor_ge`,
  `sinkXorFamily_not_mem_classcoMAcc`), and **Theorem 4**
  (`theorem4_not_classUPEQcc_subset_classcoMAcc`, `theorem4_classPEQcc_ne_classUPEQcc`,
  `theorem4_classUPEQcc_ne_classcoUPEQcc`).
- `Papers/lipics_itcs_2023_89/MaxRect.lean`: Maximum-rectangle measure (`maxRect`, Definition 27),
  **Theorem 29** (`theorem29_maxRect_le_blockyCoverNum`), **Theorem 28**
  (`theorem28_iip6Family_coRp_and_maxRect`) on the 6-coordinate Integer Inner Product family
  `iip6Family`, and **Theorem 5** (`theorem5_iip6Family_lower_bounds`, `theorem5_separations`).

## Formalization Notes

During formalization, four minor mathematical discrepancies in the source text were identified,
witnessed by compiled counterexamples or exact analyses, and cleanly reconciled without affecting
any main theorem:

1. **Lemma 17 (all-zero blocky matrix)**: The source text states $\gamma_{2,B}(B) = 1$ for every
   blocky matrix $B$. For the all-zero matrix $B = 0$ (which is vacuously blocky), an empty
   rectangle decomposition has row and column load $0$, so $\gamma_{2,B}(0) = 0 \ne 1$
   (`gamma2B_zero_eq_zero`). For every nonzero blocky matrix $B \ne 0$, the equality
   $\gamma_{2,B}(B) = 1$ holds (`lemma17_gamma2B_eq_one_of_isBlocky_ne_zero`).
2. **Lemma 19 (unbalanced subadditivity of $\gamma_{2,B}$)**: The source states literal linear
   subadditivity $\gamma_{2,B}(A_1 + A_2) \le \gamma_{2,B}(A_1) + \gamma_{2,B}(A_2)$ for
   disjoint $\{0,1\}$-matrices. Because $\gamma_{2,B}(M) = \min \sqrt{r c}$ minimizes the
   geometric mean of row and column loads rather than the symmetric load $\max(r, c)$, an
   unbalanced $1 \times m$ sum with a tall $k \times 1$ matrix yields a formal counterexample over
   point-line incidence matrices at prime $p = 29$ (`lemma19_counterexample`). The valid
   componentwise decomposition (`isRectDecomp_add`, `exists_rectDecomp_fin_sum`) and quadratic
   bound `gamma2B_add_le_sq_add_sq` hold unconditionally and suffice for all downstream uses
   (Lemma 22, Theorem 2, and Theorem 29).
3. **Lemma 24 & Theorem 2 (single-query oracle cost convention)**: Under the many-one Equality
   protocol cost convention accounting for both the $m$ witness bits and the $1$ oracle query
   (`ManyOneEqProtocol.cost = witnessBits + 1`), the exact characterization carries the $+ 1$
   query term: `uEqComplexity F = Nat.clog 2 χ₁ᴮ + 1`
   (`lemma24_uEqComplexity_eq_clog_blockyPartitionNum`) and
   `existsEqComplexity F = Nat.clog 2 C₁ᴮ + 1`
   (`lemma24_existsEqComplexity_eq_clog_blockyCoverNum`).
4. **Theorem 28 (`max-rect` exponential scale)**: The source text states
   $\mathrm{max\text{-}rect}(A) = \Omega(2^n)$ on $2^n \times 2^n$ matrices. However, for any
   $m \times m$ Boolean matrix $A$, taking a single-row rectangle gives
   $\alpha(A) \le m \cdot \beta(A)$ and $\alpha(A) \le m^2$, which together force
   $\mathrm{max\text{-}rect}(A) \le \sqrt{m}$ (`maxRect_le_sqrt_card`); in particular, on
   $2^n \times 2^n$ matrices, $\mathrm{max\text{-}rect}(A) \le 2^{n/2}$, so the literal
   $\Omega(2^n)$ bound cannot hold. The 6-coordinate Integer Inner Product family `iip6Family`
   achieves the valid exponential bound
   $\mathrm{max\text{-}rect}(\mathrm{IIP}_6) \ge 2^{n/6} / 3 = 2^{\Omega(n)}$
   (`iip6Family_maxRect_ge`), which suffices for the $\Omega(n)$ / $\Omega(n / \log n)$ lower
   bounds and class separations of Theorem 5 (`theorem5_iip6Family_lower_bounds`,
   `theorem5_separations`).
