# Formalization of `arXiv:2305.01442v1`

## Formalization Notes

All items below refer strictly to the compiled source `accepted_isit_v1.tex` (`arXiv:2305.01442v1`, lines 1–497, ending at `\end{document}`).

1. **Boundary hypothesis $Z < N$ (and $0 < M$) in Lemma 1 (`\label{lem5.1}`, line 253)**:
   - *Source text*: States that for any $(K, M, N, Z)$-SZCCS, $K \le M \lfloor N / (Z + 1) \rfloor$, without explicitly stating $Z < N$ or $0 < M$.
   - *Issue*: Definition 3 allows $Z \le N$. When $Z = N$, $\mathcal{T}_2 = \{N - Z, \dots, N - 1\} = \{0, \dots, N - 1\}$, so $\mathcal{T}_1 \cup \mathcal{T}_2 = \{0, \dots, N - 1\}$ and any $(M, N)$-CCC (such as the $2 \times 2$ Golay complementary pair) is a unimodular $(2, 2, 2, 2)$-SZCCS with $K = 2 > 0 = 2 \lfloor 2 / (2 + 1) \rfloor$.
   - *Formalization*: `qarySZCCS_setSize_upper_bound` (and `InformationTheory.IsSymmetricalZCCS.card_le_of_norm_eq_one`) states $K \le M \lfloor N / (Z + 1) \rfloor$ under explicit `0 < M` and `Z < N`, while `not_szccs_bound_at_Z_eq_N` (`InformationTheory.isSymmetricalZCCS_unitGolayPair_two`) proves sharpness at $Z = N = 2$.

2. **Divisibility condition $Z \mid N$ for the classical ZCCS bound in Definition 2 (`\label{def2}`, line 234)**:
   - *Source text*: Writes that a $(K, M, N, Z)$-ZCCS is called optimal if $K = M \lfloor N / Z \rfloor$, referring to the upper bound $K \le M \lfloor N / Z \rfloor$.
   - *Issue*: When $Z \nmid N$, the Welch-type set-size upper bound for type-I ZCCSs is $K \le M \lceil N / Z \rceil$ rather than $M \lfloor N / Z \rfloor$.
   - *Formalization*: `not_zccs_bound_when_not_dvd` (`InformationTheory.isTypeIZCCS_zccsDivisibilityCodes`) constructs an explicit unimodular senary $(3, 2, 2, 3)$-ZCCS ($Z = 2 \nmid 3 = N$) with $K = 3 > 2 = 2 \lfloor 3 / 2 \rfloor$, and `InformationTheory.IsSymmetricalZCCS.isOptimalTypeIZCCS_of_dvd` includes the explicit divisibility hypothesis `(Z + 1) ∣ N`.

3. **Zero-lag exclusion in $\mathcal{T}_2 = \{N - Z, \dots, N - 1\}$ in Definition 3 (`\label{DEF3}`, lines 240–241)**:
   - *Source text*: Writes $|\tau| \in \mathcal{T}_1 \cup \mathcal{T}_2$ in `P1` (auto-correlation off-peak condition) with $\mathcal{T}_2 = \{N - Z, \dots, N - 1\}$.
   - *Issue*: For $Z = N$, $N - Z = 0$, which would include the $\tau = 0$ auto-correlation energy $MN$; for $Z < N$, $\mathcal{T}_1 \cup \mathcal{T}_2 \subseteq \{1, \dots, N - 1\}$.
   - *Formalization*: `InformationTheory.symmZCZSet N Z` intersects the tail interval with `0 < ·`, and `isQarySZCCS_iff_paper_zones` proves exact equivalence with the paper's union formula for all $Z < N$.

4. **Nonemptiness $m_\beta \ge 1$ of path blocks in Theorem 1 (`\label{thm5.1}`, lines 258–260)**:
   - *Source text*: Partitions $\{1, \dots, m - \delta\}$ into $k$ sets $S_1, \dots, S_k$ of sizes $m_1, \dots, m_k$ and uses path endpoints $\pi_\beta(1)$ and $\pi_\beta(m_\beta)$.
   - *Issue*: Implicitly requires $m_\beta \ge 1$ (so $1 \le k \le m - \delta$) for $\pi_\beta(1)$ and $\pi_\beta(m_\beta)$ to be well-defined.
   - *Formalization*: `PathPartition` explicitly records `len_pos : ∀ β : Fin k, 0 < len β`.

5. **Index typo in Equation (17) (`accepted_isit_v1.tex`, line 330)**:
   - *Source text*: Writes $r_{\pi_{\hat{\beta}}(\hat{\gamma}-2)} \neq s_{\pi_{\hat{\beta}}(\hat{\gamma}-2)}$ in the Case II exponent calculation.
   - *Issue*: By definition of the minimal mismatch index $\hat{\gamma} \ge 2$ on path $\hat{\beta}$, the mismatch occurs at $\hat{\gamma}$ ($r_{\pi_{\hat{\beta}}(\hat{\gamma})} \neq s_{\pi_{\hat{\beta}}(\hat{\gamma})}$), whereas all earlier indices $< \hat{\gamma}$ agree (and when $\hat{\gamma} = 2$, $\hat{\gamma} - 2 = 0$ is out of bounds for 1-based indexing).
   - *Formalization*: `baseMVF_sub_shift_eq` and `caseII_pair_sum_eq_zero` use the actual mismatch at $\hat{\gamma}$ and handle both $\hat{\gamma} = 2$ and $\hat{\gamma} > 2$ uniformly.

6. **Modulo-$p$ addition symbol $\oplus$ and subscript typo in Equations (24)–(26) (`accepted_isit_v1.tex`, line 368)**:
   - *Source text*: Writes $\mathbf{d} = (t_{11} \oplus t_{21}) \boldsymbol{x}_{\pi_1(m_1)} \oplus \cdots \oplus (t_{1k+1} \oplus t_{1k+1}) \boldsymbol{x}_{m-\delta+1} \oplus \cdots \oplus (t_{1k+\delta} \oplus t_{2k+\delta}) \boldsymbol{x}_m$ where $\oplus$ denotes modulo-$p$ addition.
   - *Issue*: In $\mathbf{a}_\sigma^{t_1} - \mathbf{a}_\sigma^{t_2} \equiv (q / p) \mathbf{d} \pmod q$, the coefficients are modulo-$p$ differences $t_{1,\nu} - t_{2,\nu} \pmod p$ (which coincide with $t_{1,\nu} \oplus t_{2,\nu}$ only when $p = 2$), and $(t_{1k+1} \oplus t_{1k+1})$ is a typo for $(t_{1,k+1} - t_{2,k+1})$.
   - *Formalization*: `qaryCodeSetACCF_zero_of_ne` uses the exact modulo-$p$ digit differences `((digit t₁ u).1 : ZMod p) - ((digit t₂ u).1 : ZMod p)`, which are not all zero whenever $t_1 \neq t_2$.

7. **Permutation choice $(\pi(1) = 2, \pi(2) = 1)$ in Table 1 (`\label{table 5.1}`, lines 400–467)**:
   - *Source text*: Tabulates the $9$ ternary codes $A^0, \dots, A^8$ immediately following Example 1, which uses the identity permutation $\pi(1) = 1, \pi(2) = 2$ ($g(x_1, x_2, x_3) = x_1 x_2$).
   - *Issue*: The entries tabulated in Table 1 correspond to the transposed permutation $\pi(1) = 2, \pi(2) = 1$ in Eq. (5) (for instance, in $A^0$ at $r = 3, 4, 5$, row $\sigma_1 = 1$ is $(1, 2, 0) = x_2 x_1 + x_2$ and row $\sigma_1 = 2$ is $(2, 0, 1) = x_2 x_1 + 2 x_2$, with code-index coefficient $t_1 x_1 + t_2 x_3$).
   - *Formalization*: `table1_eq_constructedCodeSet` proves exact entrywise equality between `table1CodeSet` and `constructedCodeSet` for `table1Partition` ($\pi(1) = 2, \pi(2) = 1$) across all $9 \times 3 \times 27 = 729$ entries, and `table1_isOptimalSZCCS` proves that `table1CodeSet` is an optimal $(9, 3, 27, 8)$-SZCCS.

## Source & Attribution

- **Title**: *A Direct Construction of Optimal Symmetrical Z-Complementary Code Sets of Prime Power Lengths*
- **Author(s)**: Praveen Kumar, Sudhan Majhi, Subhabrata Paul
- **Copyright**: Copyright © 2023 Praveen Kumar, Sudhan Majhi, Subhabrata Paul (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.01442 (`arXiv:2305.01442v1`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the compiled LaTeX source `accepted_isit_v1.tex` (`arXiv:2305.01442v1`, up to `\end{document}` at line 497) completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with all paper declarations isolated inside `namespace Papers.arxiv_2305_01442` and stated directly on the canonical complementary-code carriers of `PaperLib.InformationTheory.ComplementaryCode`.

### Reusable `PaperLib` Contribution

- `PaperLib/InformationTheory/ComplementaryCode/SymmetricalBound.lean`: proves the Welch-type set-size upper bound $K \le M \lfloor N / (Z + 1) \rfloor$ for unimodular symmetrical $(K, M, N, Z)$-ZCCSs with $M \ge 1$ and $0 \le Z < N$ (`InformationTheory.IsSymmetricalZCCS.card_le_of_norm_eq_one`) via periodic DFT embedding and discrete Chebyshev-extremal trigonometric polynomials, bridges symmetrical ZCCSs to type-I ZCCSs (`IsSymmetricalZCCS.isTypeIZCCS`) and complete complementary codes (`IsSymmetricalZCCS.isCCC_of_norm_eq_one`), and provides boundary sharpness witnesses (`unitGolayPair` at $Z = N = 2$, `zccsDivisibilityCodes` at $Z = 2 \nmid 3 = N$).

### Paper Modules (`Papers/arxiv_2305_01442/`)

- `Papers/arxiv_2305_01442/DigitShifts.lean`: single-digit replacement and cyclic little-endian base-$p$ shifts (`updateLittleEndianDigit`, `shiftLittleEndianDigit`, `shiftLittleEndianDigitEquiv`), subgroup scaling congruences (`mul_div_mul_natCast_eq`, `mul_div_mul_sub_eq`, `rootOfUnity_mul_div_val`), prime character orthogonality (`sum_rootOfUnity_zmod_eq_zero_of_prime`), and balancedness of nontrivial $\mathbb{Z}_p$-linear forms (`sum_rootOfUnity_linear_littleEndian_eq_zero`).
- `Papers/arxiv_2305_01442/Preliminaries.lean`: $\mathbb{Z}_q$ phase liftings (`phaseSeq`, `phaseMatrix`, `phaseCodeSet`), Definition 1 (`qaryACCF`, `qaryAACF`, `qaryACCF_eq_piecewise`), Definition 2 (`qaryCodeSetACCF`, `IsQaryZCCS`, `isQaryZCCS_iff_piecewise`, `IsQaryCCC`, `IsQaryOptimalZCCS`), Definition 3 (`IsQarySZCCS`, `isQarySZCCS_iff_paper_zones`, `IsQaryOptimalSZCCS`), MVF sequence correspondence (`mvfSeq`, `mvfComplexSeq`), and Lemma 1 (`qarySZCCS_setSize_upper_bound`) with boundary sharpness theorems.
- `Papers/arxiv_2305_01442/Construction.lean`: path-partition carrier (`PathPartition`, `PathPartition.embed`, `PathPartition.first`, `PathPartition.last`, `tailCoord`), constructed MVFs and code set (`baseMVF`, `codeMVF`, `constructedCodeSet`), Case I cancellation (`codeMVF_shift_row_sub`, `caseI_orbit_sum_eq_zero`, `caseI_total_sum_eq_zero`), tail-digit mismatch (`exists_path_digit_ne_of_mem_symmZCZSet`), and Case II difference identity (`baseMVF_sub_shift_eq`).
- `Papers/arxiv_2305_01442/MainTheorem.lean`: Case II pivot-orbit cancellation (`caseII_pair_sum_eq_zero`, `caseII_total_sum_eq_zero`), zero-lag ACCF vanishing (`qaryCodeSetACCF_zero_of_ne`), code-set injectivity (`constructedCodeSet_injective`), **Theorem 1** (`theorem1_constructedCodeSet_isSZCCS`, `theorem1_constructedCodeSet_isOptimalSZCCS`), and concrete non-vacuity witness (`contiguousPartition`, `theorem1_nonvacuous_witness`).
- `Papers/arxiv_2305_01442/RemarksAndExamples.lean`: Section IV SZCCS-to-ZCCS bridge (`IsQarySZCCS.isQaryZCCS`, `IsQaryOptimalSZCCS.isQaryOptimalZCCS`), Remarks 1–5 (`remark1_delta_zero_isCCC`, `remark2_binary_isOptimalZCCS`, `remark3_k_eq_one_isOptimalZCCS`, `remark4_general_isOptimalZCCS`, `remark5_binary_8_2_isOptimalSZCCS`), Example 1 (`example1Partition`, `example1CodeSet`, `example1_isOptimalSZCCS`), Table 1 (`table1Partition`, `table1CodeSet`, `table1_eq_constructedCodeSet`, `table1_isOptimalSZCCS`), Figure 1 (`figure1_A0_aacf_values`), and Figure 2 (`figure2_A2_A8_accf_values`).

## Statement-by-Statement Fidelity Table

| Paper Item (`accepted_isit_v1.tex`, `arXiv:2305.01442v1`) | Lean Identifier (`Papers.arxiv_2305_01442.*`) | Status | Formal Statement Summary | Axioms | Assumptions / Repairs | Notes |
| --- | --- | --- | --- | --- | --- | --- |
| Definition 1 (`\label{def1}`, Eq. (1), lines 214–223) | `qaryACCF`, `qaryAACF`, `qaryACCF_eq_piecewise` | Proved | Aperiodic cross- and auto-correlation of $\mathbb{Z}_q$-sequences via `Matrix.aperiodicCrossCorrSum` and three-branch piecewise sum | Standard Lean axioms | None (`0 < q`) | Exact match to Eq. (1) |
| Definition 2 (`\label{def2}`, Eq. (2), lines 225–235) | `qaryCodeSetACCF`, `IsQaryZCCS`, `isQaryZCCS_iff_piecewise`, `IsQaryCCC`, `IsQaryOptimalZCCS` | Proved | $q$-ary $(K, M, N, Z)$-ZCCS, $(K, K, N)$-CCC, and optimal ZCCS bridged to `InformationTheory.IsTypeIZCCS` and `IsCompleteComplementaryCode` | Standard Lean axioms | Explicit `0 < Z` so $0 < \|\tau\| < Z$ is non-vacuous | See `## Formalization Notes` for $Z \nmid N$ bound note |
| Definition 3 (`\label{DEF3}`, Eq. (3), lines 236–245) | `IsQarySZCCS`, `isQarySZCCS_iff_paper_zones`, `IsQaryOptimalSZCCS` | Proved | $q$-ary symmetrical $(K, M, N, Z)$-ZCCS and optimal SZCCS bridged to `InformationTheory.IsSymmetricalZCCS` and `IsOptimalSymmetricalZCCS` | Standard Lean axioms | `Z < N` in zone-union reformulation | Avoids `ℕ` truncated subtraction at $Z = N$ (`## Formalization Notes`) |
| MVF sequence correspondence (lines 247–251) | `mvfSeq`, `mvfComplexSeq` | Proved | $\mathbb{Z}_q$- and $\mathbb{C}$-valued sequences associated to $f : \{0, \dots, p-1\}^m \to \mathbb{Z}_q$ via `InformationTheory.littleEndianDigit` | Standard Lean axioms | None (`0 < p`, `0 < q`) | Exact little-endian base-$p$ correspondence |
| Lemma 1 (`\label{lem5.1}`, line 253) | `qarySZCCS_setSize_upper_bound`, `not_szccs_bound_at_Z_eq_N`, `not_zccs_bound_when_not_dvd` | Proved | Any unimodular symmetrical $(K, M, N, Z)$-ZCCS with $0 < M$ and $Z < N$ satisfies $K \le M \lfloor N / (Z + 1) \rfloor$; fails at $Z = N$ (`unitGolayPair`) | Standard Lean axioms | Added explicit `0 < M` and `Z < N` | Proved in `SymmetricalBound.lean` (`## Formalization Notes`) |
| Theorem 1 construction (`\label{thm5.1}`, Eqs. (4)–(5), lines 257–270) | `PathPartition`, `baseMVF`, `codeMVF`, `constructedCodeSet` | Proved | Direct MVF construction $g$ and code set $A = \{A^0, \dots, A^{p^{k+\delta}-1}\}$ from a $k$-path partition of $\{1, \dots, m - \delta\}$ | Standard Lean axioms | Explicit `0 < len β` so path endpoints $\pi_\beta(1), \pi_\beta(m_\beta)$ exist | Exact match to Eqs. (4)–(5) (`## Formalization Notes`) |
| Theorem 1 (`\label{thm5.1}`, lines 257–379) | `theorem1_constructedCodeSet_isSZCCS`, `theorem1_constructedCodeSet_isOptimalSZCCS`, `theorem1_nonvacuous_witness` | Proved | `constructedCodeSet` is an optimal unimodular $q$-ary symmetrical $(p^{k+\delta}, p^k, p^m, p^{m-\delta} - 1)$-ZCCS; witnessed at $(3, 3, 3, 1, 1)$ | Standard Lean axioms | None (`p.Prime`, `0 < q`, `p ∣ q`, `δ < m`, `P : PathPartition m δ k`) | Fixes typos in Eqs. (17) and (24)–(26) (`## Formalization Notes`) |
| Remark 1 (`\label{rem1}`, lines 380–382) | `remark1_delta_zero_isCCC` | Proved | Setting $\delta = 0$ (for $0 < m$) generates a $q$-ary $(p^k, p^k, p^m)$-CCC | Standard Lean axioms | Explicit `0 < m` | Uses `IsSymmetricalZCCS.isCompleteComplementaryCode` |
| Remark 2 (`\label{rem2}`, lines 383–385) | `remark2_binary_isOptimalZCCS` | Proved | Setting $p = 2$ generates an optimal $(2^{k+\delta}, 2^k, 2^m, 2^{m-\delta})$-ZCCS | Standard Lean axioms | None | Specializes `remark4_general_isOptimalZCCS` |
| Remark 3 (`\label{rem3}`, lines 386–388) | `remark3_k_eq_one_isOptimalZCCS` | Proved | Setting $k = 1$ generates an optimal $(p^{\delta+1}, p, p^m, p^{m-\delta})$-ZCCS | Standard Lean axioms | None | Specializes `remark4_general_isOptimalZCCS` |
| Remark 4 (`\label{rem4}`, lines 389–391) & Section IV (lines 489–490) | `IsQarySZCCS.isQaryZCCS`, `IsQaryOptimalSZCCS.isQaryOptimalZCCS`, `remark4_general_isOptimalZCCS` | Proved | Every $(K, M, N, Z)$-SZCCS with $Z < N$ is a $(K, M, N, Z + 1)$-ZCCS; Theorem 1 yields optimal $(p^{k+\delta}, p^k, p^m, p^{m-\delta})$-ZCCSs | Standard Lean axioms | `Z < N` | Bridges Definition 3 to Definition 2 |
| Remark 5 (`\label{rem5}`, lines 392–394) | `remark5_binary_8_2_isOptimalSZCCS` | Proved | Setting $p = 2, \delta = 2, k = 1$ (with $2 < m$) yields an optimal $(8, 2, 2^m, 2^{m-2} - 1)$-SZCCS | Standard Lean axioms | Explicit `2 < m` | Specializes Theorem 1 |
| Example 1 (`\label{ex5.1}`, lines 396–399) | `example1Partition`, `example1CodeSet`, `example1_isOptimalSZCCS` | Proved | Optimal ternary $(9, 3, 27, 8)$-SZCCS generated by $g(x_1, x_2, x_3) = x_1 x_2$ | Standard Lean axioms | None | Concrete parameters $(3, 3, 3, 1, 1)$ |
| Table 1 (`\label{table 5.1}`, lines 400–467) | `table1Partition`, `table1CodeSet`, `table1_eq_constructedCodeSet`, `table1_isOptimalSZCCS` | Proved | Explicit $9 \times 3 \times 27$ array of codes $A^0, \dots, A^8$ matches `constructedCodeSet` for transposed permutation $\pi(1) = 2, \pi(2) = 1$ and is an optimal $(9, 3, 27, 8)$-SZCCS | Standard Lean axioms | Transposed permutation $\pi(1) = 2, \pi(2) = 1$ | All $729$ entries verified by `decide` (`## Formalization Notes`) |
| Figure 1 (`\label{fig5.1}`, `aacs.eps`, lines 468–473) | `figure1_A0_aacf_values` | Proved | $\mathcal{C}(A^0, A^0)(\tau)$ equals $81, 54, 27$ at $\tau = 0, 9, 18$ and $0$ for all other $0 \le \tau \le 26$ | Standard Lean axioms | None | Matches `aacs.eps.png` across all $27$ lags |
| Figure 2 (`\label{fig5.2}`, `accs.eps`, lines 474–479) | `figure2_A2_A8_accf_values` | Proved | $\|\mathcal{C}(A^2, A^8)(\tau)\|$ equals $27$ at $\tau = 9, 18$ and $0$ for all other $0 \le \tau \le 26$ | Standard Lean axioms | None | Matches `accs.eps.png` across all $27$ lags |
