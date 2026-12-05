# Schreier Multisets and the $s$-step Fibonacci Sequences (`arXiv:2304.05409v2`)

Complete Lean 4 formalization of *Schreier Multisets and the $s$-step Fibonacci Sequences* by Hung Viet Chu, Nurettin Irmak, Steven J. Miller, Laszlo Szalay, and Sindy Xin Zhang (`arXiv:2304.05409v2`, June 2023).

All definitions, intermediate lemmas, propositions, theorems, corollaries, and remarks in `main.tex` are formalized inside `namespace Papers.arxiv_2304_05409` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms or external megatheorems.

## Source & Attribution

- **Title**: *Schreier Multisets and the $s$-step Fibonacci Sequences*
- **Author(s)**: Hung Viet Chu, Nurettin Irmak, Steven J. Miller, Laszlo Szalay, Sindy Xin Zhang
- **Copyright**: Copyright © 2023 Hung Viet Chu, Nurettin Irmak, Steven J. Miller, Laszlo Szalay, Sindy Xin Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.05409 (`arXiv:2304.05409v2`); arXiv math.CO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Conventions

- Throughout the paper, $\mathbb{N}$ denotes the positive integers $\mathbb{Z}_{\ge 1}$ (expressed as `1 ≤ n`, `1 ≤ p` in Lean), whereas $\mathbb{Z}_{\ge 0}$ is Lean's `ℕ`.
- Integer compositions in Section 3 are formalized using Mathlib's canonical `Composition n` carrier (`Mathlib.Combinatorics.Enumerative.Composition`), finite multisets via `Multiset ℕ`, and classical Fibonacci numbers via `Nat.fib`.
- Generalized $s$-step Fibonacci / Tribonacci sequences and Bird's Schreier sets are bridged to PaperLib's canonical `Nat.kBonacci` / `Nat.tribonacci` (`PaperLib.NumberTheory.KBonacci.Basic`) and `Finset.IsSchreier` / `Finset.schreierMaxFinset` (`PaperLib.Combinatorics.SchreierFamily.Basic`).
- The paper's binomial convention $\binom{u}{v} = 0$ for $u < v$ (including $u < 0$) is formalized by `intChoose`.
- In `arXiv:2304.05409v2` (`main.tex`), theorems, propositions, corollaries, remarks, and numbered equations are numbered sequentially without section prefixes (`Theorem 1`–`Theorem 5`, `Remark 1`, `Proposition 1`, `Corollary 1`, `Eqs. (1)–(14)`).

## Module Map

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2304_05409.lean` | Public umbrella exporting all modules below. |
| `Papers/arxiv_2304_05409/Defs.lean` | Core definitions: `sStepFib`, `sStepFibInt`, `delayedFib`, `sPascal`, `intChoose`, `baseMultisetA`, `schreierMultisetA`, `baseMultisetB`, `schreierMultisetB`, `coloredBaseSet`, `coloredSchreierSet`, `restrictedCompositions`, `restrictedCompositionsK`, `nonlinearSchreierStrict`, `nonlinearSchreierA`, `nonlinearSchreierB`. |
| `Papers/arxiv_2304_05409/Prelims.lean` | Section 2 preliminaries: $s$-Pascal recurrence Eq. (3), diagonal sum Eq. (4), Tribonacci diagonal-sum examples, `Nat.kBonacci` / `Nat.tribonacci` bridges, Lemma 1 (stars-and-bars), Fibonacci specializations, hockey-stick identity, and the $\tau_n$ stride recurrence after Theorem 3. |
| `Papers/arxiv_2304_05409/LinearSchreier.lean` | Section 2 main results: Theorems 1, 2, and 3, Fibonacci/`Nat.kBonacci` specializations, Theorem 2 non-vacuity witnesses, and $s = 4$ concrete evaluations. |
| `Papers/arxiv_2304_05409/NonlinearSchreier.lean` | Section 3 results: Proposition 1, initial $K_{n, 1}$ values, Corollary 1, Theorem 4, Remark 1, `Finset.schreierMaxFinset` / `Finset.IsSchreier` bridges, Theorem 5 (unlabeled Section 3 theorem), and joint witness. |

## Paper-to-Lean Correspondence

| Paper Item | Source Location | Lean Declaration (`Papers.arxiv_2304_05409`) |
| --- | --- | --- |
| Theorem 1 | `main.tex:117-119, 234-244` | `card_schreierMultisetA` (with $s = 2$ specialization `card_schreierMultisetA_two` and `Nat.kBonacci` bridge `card_schreierMultisetA_eq_kBonacci`) |
| Theorem 2, Eqs. (5)–(6) | `main.tex:132-137, 248-292` | `card_schreierMultisetB` (via `card_schreierMultisetB_filter_card`, `card_schreierMultisetB_eq_sum`, `card_schreierMultisetB_rec`; $u = 2$ case `card_schreierMultisetB_two`; non-vacuity witnesses `card_schreierMultisetB_witness`, `card_schreierMultisetB_two_witness`) |
| Theorem 3 | `main.tex:147-149, 295-308` | `card_coloredSchreierSet` (via `card_coloredSchreierSet_filter_card`; $s = 4$ evaluations `card_coloredSchreierSet_four_values`) |
| Stride recurrence remark ($s = 4$) | `main.tex:150-157` | `delayedFib_stride_recurrence`, `delayedFib_stride_recurrence_tau`, `delayedFib_four_stride_recurrence`, `delayedFib_four_initial_values` |
| Sequence $(K_{n, 1})_{n=1}^8$ & Example $K_{13, 1} = 12$ | `main.tex:162-166` | `card_restrictedCompositions_one_initial_values`, `card_restrictedCompositions_13_1` |
| Theorem 4, Eqs. (1)–(2) | `main.tex:171-179, 335-342` | `card_nonlinearSchreierStrict`, `card_nonlinearSchreierStrict_one`, `card_nonlinearSchreierStrict_succ`, `card_nonlinearSchreierA`, `nonlinearSchreier_witness` |
| Remark 1 | `main.tex:180-184` | `card_nonlinearSchreierA_one`, `card_nonlinearSchreierStrict_one_pow`, `mem_nonlinearSchreierA_one_iff_isSchreier`, `nonlinearSchreierA_one_eq_schreierMaxFinset` |
| Eq. (3) | `main.tex:200` | `sPascal_succ`, `sPascal_recurrence` |
| Eq. (4) & Tribonacci check | `main.tex:204-206, 218-225` | `sum_sPascal_diag`, `sum_sPascal_diag_two_tribonacci`, `tribonacci_diag_examples` |
| Lemma 1 | `main.tex:229-231` | `card_solutions_ge`, `card_solutions_ge_nat`, `card_weak_compositions` |
| Proposition 1, Eq. (11) | `main.tex:313-325` | `card_restrictedCompositionsK`, `card_restrictedCompositions_eq_sum_K`, `card_restrictedCompositions` |
| Corollary 1 | `main.tex:326-333` | `card_restrictedCompositions_zero` |
| Theorem 5 (Section 3) | `main.tex:346-359` | `card_nonlinearSchreierA_eq_B` (with base-case fibers `card_nonlinearSchreierB_filter_zero`, `card_nonlinearSchreierB_filter_one`; witness `nonlinearSchreier_witness`) |
| Eq. (13) | `main.tex:346-359` | `card_nonlinearSchreierA_filter_card` |
| Eq. (14) | `main.tex:346-359` | `card_nonlinearSchreierB_filter_card` |
