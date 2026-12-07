# Three Essays on Machin's Type Formulas (`arXiv:2302.00154v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Armengol Gasull, Florian Luca, and Juan L. Varona, *Three essays on
Machin's type formulas*, *Indagationes Mathematicae* (N.S.) **34** (2023), 1373–1396
(`arXiv:2302.00154v2`), inside `namespace Papers.arxiv_2302_00154`.

## Formalization Notes

The notes below record two minor sign discrepancies encountered when formalizing the compiled source
`Machin-three-issues-final.tex` (`arXiv:2302.00154v2`) of
Armengol Gasull, Florian Luca, and Juan L. Varona, *Three essays on Machin's type formulas*.

1. **Section 3.1, displayed closed form of $R_1(3, x)$ (`Machin-three-issues-final.tex`, line 790, `arXiv:2302.00154v2`)**
   - *Source text*: In the displayed list of low-degree rational functions $R_1(n, x)$ ($n = 1, \dots, 5$), $R_1(3, x)$ is printed as
     $$R_1(3, x) = \frac{-x^3 - 3x^2 + 3x + 1}{x^3 - 3x^2 + 3x + 1}.$$
   - *Discussion and counterexample*: By the definition of $R_1(n, x)$ in Section 3.1, $R_1(3, x) = \frac{\mathrm{denom}_3(x) + \mathrm{numer}_3(x)}{\mathrm{denom}_3(x) - \mathrm{numer}_3(x)}$ with $\mathrm{denom}_3(x) = 1 - 3x^2$ and $\mathrm{numer}_3(x) = 3x - x^3$, so the denominator is $\mathrm{denom}_3(x) - \mathrm{numer}_3(x) = x^3 - 3x^2 - 3x + 1$ (linear coefficient $-3$ rather than $+3$). Evaluating at $x = 2 \in \mathbb{Q}$ gives $R_1(3, 2) = \frac{-13}{-9} = \frac{13}{9}$, whereas the printed expression evaluates to $\frac{-13}{3} \ne \frac{13}{9}$; see `Papers.arxiv_2302_00154.machinRat_one_three_at_two_ne_printed` in `MachinMachine.lean`.
   - *Formalized statement*: `Papers.arxiv_2302_00154.machinR_one_three` in `MachinMachine.lean` proves
     $$R_1(3, x) = \frac{-x^3 - 3x^2 + 3x + 1}{x^3 - 3x^2 - 3x + 1}.$$

2. **Section 3.3, coefficient sign under unit-ball reflection $R_{j_k} \mapsto R_{j'_k}$ (`Machin-three-issues-final.tex`, lines 968–971, `arXiv:2302.00154v2`)**
   - *Source text*: In the discussion following Theorem 2, replacing an out-of-unit-ball summand $\arctan(R_{j_k}(n_k, x))$ ($|R_{j_k}(n_k, x)| > 1$) by $\arctan(R_{j'_k}(n_k, x))$ with $R_{j'}(n, x) = -1 / R_j(n, x)$ (`0' = 2`, `1' = 3`, `2' = 0`, `3' = 1`) via the reciprocal identity $\arctan(1/t) = \mathrm{sgn}(t)\frac{\pi}{2} - \arctan(t)$ is described as replacing the corresponding integer coefficient $r_k$ in $\sum_{k=1}^N r_k = 0$ by $-r_k$.
   - *Discussion and counterexample*: Because $\arctan(-1/t) = -\arctan(1/t) = \arctan(t) - \mathrm{sgn}(t)\frac{\pi}{2}$, the two minus signs cancel, yielding $\arctan(R_{j'}(n, x)) = \arctan(R_j(n, x)) - \mathrm{sgn}(R_j(n, x))\frac{\pi}{2}$. Consequently, the coefficient of $\arctan(R_{j'_k}(n_k, x))$ remains $+r_k$, preserving $\sum_{k=1}^N r_k = 0$. For $N = 2$, $(r_1, r_2) = (1, -1)$, $(n_1, n_2) = (1, 1)$, $(j_1, j_2) = (0, 3)$, and $x = 2$, one has $|R_0(1, 2)| = 2 > 1$ (reflected to $R_2(1, 2) = -1/2$) while $|R_3(1, 2)| = 1/3 < 1$; negating $r_1$ to $-1$ gives $-1 + (-1) = -2 \ne 0$ and $-\arctan(R_2(1, 2)) - \arctan(R_3(1, 2)) = \arctan(1/2) - \arctan(1/3)$, which is not a rational multiple of $\pi$; see `Papers.arxiv_2302_00154.machinFlip_negated_coeff_not_rat_mul_pi` in `MachinExamples.lean`.
   - *Formalized statement*: `Papers.arxiv_2302_00154.arctan_machinR_machinFlip` (`MachinMachine.lean`) and `Papers.arxiv_2302_00154.machin_machine_unit_ball_reduction` (`MachinExamples.lean`) formalize the unit-ball reduction keeping the unchanged weights $r_k$ with $\sum_{k=1}^N r_k = 0$.

## Source & Attribution

- **Title**: *Three essays on Machin's type formulas*
- **Author(s)**: Armengol Gasull, Florian Luca, Juan L. Varona
- **Copyright**: Copyright © 2023 Armengol Gasull, Florian Luca, Juan L. Varona (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.00154 (`arXiv:2302.00154`, formalized version `arXiv:2302.00154v2`); DOI: https://doi.org/10.1016/j.indag.2023.07.002; Indag. Math. (N.S.) 34 (2023), 1373-1396
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Sections 1, 3, and 4** (including Gregory's series, Lehmer's efficiency measure, the rational-function Machin machine $R_j(n, x)$ and Theorem 2, Theorem 3 and Corollary 4 on Machin-like identities with arbitrarily small Lehmer measure, Carmichael's primitive divisor theorem for Fibonacci and companion Lucas numbers in `PaperLib.NumberTheory.LehmerSequence.CarmichaelFibonacci`, and the 16-solution golden-section classification) are proved purely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- **Section 2** (Theorem 1 classifying powers-of-two Machin formulas and Størmer's two-term unit-fraction classification) is proved under **standard Lean axioms** together with the single atomic published primitive-divisor megatheorem `LehmerSequence.biluHanrotVoutier_ge_five` (via `LucasSequence.biluHanrotVoutier_defective` in `PaperLib.NumberTheory.LehmerSequence.BiluHanrotVoutierExt` and `PaperLib.NumberTheory.Diophantine.TwoPowerShift`, where Lebesgue's $k = 0$ theorem, even exponents $2 \mid n$, cubic exponents $n = 3$, $p \equiv 1 \pmod 4$ prime exponents, odd-shift $2^{2 a + 1}$ prime exponents in `OddDyadicShift.lean`, Ljunggren's quartic theorem $x^2 + 1 = 2 y^4$, and the odd-prime Pell-power theorem $x^2 + 1 = 2 y^p$ are proved under standard Lean axioms, and only $p \equiv 3 \pmod 4$ reduces to `LucasSequence.biluHanrotVoutier_defective`).
- **Plots and numerical tables**: Figures 1–3 (`ej1.pdf`, `ej2.pdf`, `ej3.pdf`) and Tables 1–2 present illustrative step-function plots and floating-point Lehmer-measure summaries. Their mathematical content is formalized via the piecewise-constant vanishing theorem for Figure 1 (`figure_one_eq_zero_on_Ioo`), the general $\pi$ convergent construction of Table 1 (`exists_two_term_machin_lehmerMeasure_lt` and `pi_convergent_one_machin_formula`), and the general dyadic convergent family of Table 2 (`dyadic_convergent_machin_formula` and `dyadic_convergent_five_one`).
- **Source notes**: Two minor sign slips in Section 3 ($R_1(3, x)$ displayed denominator at line 790 and coefficient sign preservation under unit-ball reflection at line 970) are documented with counterexamples and repairs in `## Formalization Notes`.

## Module Map

| Module | Paper Section | Main Formalized Results |
|:--- |:--- |:--- |
| `Papers.arxiv_2302_00154.ClassicalIdentities` | Section 1 | Gregory's series (`hasSum_gregory_arctan`), Machin/Euler/Hermann/Hutton formulas, Fibonacci & golden-ratio limit identities (`arctan_fib_div_add_arctan_fib_div`, `arctan_goldenRatio_inv_add_zpow_neg_three`), `IsRationalMachinFormula`, and `lehmerMeasure` / `lehmerMeasureRat` |
| `Papers.arxiv_2302_00154.TwoPowerDescent` | Section 2.1–2.2 | `IsTwoPowerShiftRat`, rational-tangent denominator bound (`rat_tan_mul_pi_div_cases`), single-term irrationality (`arctan_rat_ne_rat_mul_pi`), and Gaussian-integer power extraction (`gaussianInt_exists_pow_of_coprime_four_mul_pow_eq`) |
| `Papers.arxiv_2302_00154.TwoPowerPairs` | Section 2.2 | Canonical dyadic-shift normalization (`exists_canonical_of_isTwoPowerShiftRat`) and complete Gaussian-integer candidate-pair descent (`two_power_shift_pair_cases`) |
| `Papers.arxiv_2302_00154.TwoPowerFormulas` | Section 1 & Section 2 | Theorem 1 classification of powers-of-two Machin formulas (`two_power_machin_eq_pi_div_four_iff`, `rat_mul_arctan_twoPowerShift_eq_pi_div_four_iff`), $a_2 = 0$ remark, and Størmer's unit-fraction classification (`stormer_two_term_unit_fraction_iff`) |
| `Papers.arxiv_2302_00154.MachinMachine` | Sections 3.1–3.4 | Integer polynomials `machinNumerPoly`/`machinDenomPoly`, rational functions $R_j(n, x)$ over $\mathbb{Q}(X)$, $\mathbb{Q}$, and $\mathbb{R}$, symmetries, composition (`machinR_comp`, `machinRatFunc_comp`), dyadic iteration (`machinR_two_pow`), Theorem 2 (`machin_machine_rat_mul_pi`), Figure 1 vanishing (`figure_one_eq_zero_on_Ioo`), and repaired $R_1(3, x)$ (`machinR_one_three`) |
| `Papers.arxiv_2302_00154.MachinExamples` | Sections 3.3–3.4 | Unit-ball reflection (`machin_machine_unit_ball_reduction`), remaining sporadic examples in $R_j$ notation, Gaussian-integer identities (`gaussianInt_check_gi`, `gaussianInt_check_gi2`), `machin_example_gi2`, `machin_example_inv_28`, `machin_example_inv_42`, `machin_example_nine_div_550`, and $(1 + i x)^n$ evaluation formulas |
| `Papers.arxiv_2302_00154.SmallLehmerMeasure` | Section 3.5 | Continued-fraction convergent bounds (`abs_sub_convergent_le_one_div_den_sq`, `fib_succ_le_convergent_den_of_irrational`), Theorem 3 (`exists_two_term_machin_lehmerMeasure_lt`), cubic splitting (`arctan_eq_two_mul_arctan_two_mul_sub_cubic`), Corollary 4 (`exists_n_term_machin_lehmerMeasure_lt`), and dyadic convergent formulas (`dyadic_convergent_machin_formula`) |
| `Papers.arxiv_2302_00154.GoldenSectionNorms` | Section 4 | Biquadratic norm `fibBiquadNorm` in $\mathbb{Z}[i][\phi]$, maximal-ideal separation (`exists_maximal_ideal_biquadInt_of_odd_prime_dvd`), single-term irrationality (`irrational_arctan_goldenRatio_zpow_div_pi`), and Carmichael primitive-divisor bound (`forall_odd_prime_dvd_fibBiquadNorm_iff`) |
| `Papers.arxiv_2302_00154.GoldenSectionFormulas` | Section 4 | Complete 16-solution golden-section classification (`rat_mul_arctan_goldenRatio_zpow_eq_pi_div_four_iff`), same-sign vs. opposite-sign positive-exponent classifications (`rat_mul_arctan_goldenRatio_pow_same_sign_iff`, `rat_mul_arctan_goldenRatio_pow_opp_sign_iff`), and sharpness witnesses |

## Shared `PaperLib` Prerequisites Added

- `PaperLib.NumberTheory.Diophantine.TwoPowerShift`: Lebesgue's impossibility theorem for $x^2 + 1 = y^n$, elementary exponent cases and sharpness witnesses, and classifications for $x^2 + 2^k = y^n$ and $x^2 + 1 = 2 y^n$ ($n \ge 3$; reducing $p \equiv 3 \pmod 4$ to `LucasSequence.biluHanrotVoutier_defective` / `LehmerSequence.biluHanrotVoutier_ge_five` and odd-shift $2^{2 a + 1}$ prime exponents to `PaperLib.NumberTheory.Diophantine.OddDyadicShift`).
- `PaperLib.NumberTheory.LehmerSequence.CarmichaelFibonacci`: Carmichael's primitive prime divisor theorem for Fibonacci numbers $F_n$ ($n \notin \{1, 2, 5, 6, 12\}$) and companion Lucas numbers $L_n$ ($n \notin \{1, 3, 6\}$), proved under standard Lean axioms.
