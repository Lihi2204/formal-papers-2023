# Special Filters in Bounded Lattices (`arXiv:2306.09958`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Ivan Chajda, Miroslav Kolařík, and Helmut Länger, *"Special filters in bounded lattices"* (`arXiv:2306.09958`, `main.tex`). All definitions, theorems, propositions, lemmas, corollaries, remarks, and concrete finite lattice examples in Sections 1–5 are formalized and proved in Lean with standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s.

## Source & Attribution

- **Title**: *Special filters in bounded lattices*
- **Author(s)**: Ivan Chajda, Miroslav Kolařík, Helmut Länger
- **Copyright**: Copyright © 2023 Ivan Chajda, Miroslav Kolařík, Helmut Länger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.09958 (`arXiv:2306.09958v1`); arXiv math.RA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Complete formalization of Sections 1–5 of `arXiv:2306.09958` (`main.tex`, dated June 16, 2023), covering all six Hasse-diagram lattices (`Fig1`–`Fig6`), all concrete tables and filter classifications, and all general lattice-theoretic theorems.
- **Discrepancies and repairs**: Six verified statement and table discrepancies in `arXiv:2306.09958` are documented in [Formalization Notes](#formalization-notes) with compiling Lean counterexamples on genuine bounded ACC lattices and repaired Lean statements.

## Section-to-Module Mapping

| Source section / item | Lean module | Main declarations |
| :--- | :--- | :--- |
| §1: Pointwise ops, `A^0`, `D`, `S`, bridges (lines 78–99) | `Annihilator.lean` | `setSup`, `setInf`, `annihilator`, `maxAnn`, `elemAnn`, `elemDoubleAnn`, `IsDenseElem`, `denseSet`, `IsSharpElem`, `sharpSet`, `isGreatest_annihilator_sSup`, `elemAnn_eq_singleton_sSup` |
| §1: Relations, polars, Lemma 1.1, Remark 1.2, `IsDFilter` (lines 100–130) | `Annihilator.lean` | `SetLe`, `SetLeOne`, `SetLeTwo`, `SetEqOne`, `polarBar`, `polarD`, `IsClosedSet`, `polarBar_denseSet`, `polarBar_univ`, `polarBar_gc`, `instCompleteLatticeCloseds`, `isPrincipal_of_finite`, `IsDFilter` |
| Figures 1–6 (Hasse diagrams) | `LatticeExamples.lean` | `Fig1`–`Fig6` with `Lattice`, `BoundedOrder`, `Fintype`, `DecidableEq`, `DecidableLE`, `WellFoundedGT`, and `not_isDistribLattice_fig1`–`not_isDistribLattice_fig6` |
| §2: Pseudocomplements, Thm 2.2, Rem 2.3, Prop 2.4, Prop 2.6, Thm 2.7 (lines 134–313) | `Annihilator.lean` | `elemAnn_eq_singleton_compl`, Maximal-annihilator calculus (`inf_eq_bot_of_mem_maxAnn`–`maxAnn_setSup_elemDoubleAnn_setEqOne`), `IsSharpElem.inf`, `denseFilter`, `instCompleteLatticeDFilter`, `isPFilter_polarBar`, `polarBarFilter`, `isDFilter_polarBarFilter` |
| §2, §3, §5: Examples 2.1, 2.8, 3.4, 3.5, 3.7, 5.2, 5.4 tables & Rem 2.5 | `ExampleTables.lean` | `HasPseudocomplements`, `not_hasPseudocomplements_fig1`–`not_hasPseudocomplements_fig5`, `hasPseudocomplements_fig6`, `elemAnn_fig1`–`elemAnn_fig6`, `elemDoubleAnn_fig1`–`elemDoubleAnn_fig6`, `elemPolarBar_fig1`–`elemPolarBar_fig6`, `denseSet_fig1`–`denseSet_fig6`, `sharpSet_fig1`–`sharpSet_fig6`, `example_2_1_i`–`example_2_1_iv`, `remark_2_5`, `isDFilter_polarBarFilter_fig2_ab`, `example_3_7`, `isClosedSet_filter_fig1_iff`–`isClosedSet_filter_fig6_iff` |
| §3: Stonean & `D`-Stonean lattices, Def 3.1, Prop 3.2, Lem 3.3, Ex 3.4, Thm 3.5, Thm 3.6, Ex 3.7 (lines 380–642) | `StoneanAndCoherent.lean` | `IsStonean`, `HasDensePolarEquiv`, `IsDStonean`, `isDStonean_of_balbesHorn`, `instIsDStoneanOfBooleanAlgebra`, `polarBar_elemPolarBar_eq_polarBar_elemAnn`, `setSup_singleton_elemAnn_subset_denseSet`, `independence_isStonean_hasDensePolarEquiv`, `four_combinations_isStonean_hasDensePolarEquiv`, `tfae_hasDensePolarEquiv`, `isDStonean_tfae_of_isStonean`, `instIsDStoneanFig5` |
| §4: Coherent & closed filters, Def 4.1, Ex 4.2, Lem 4.3, Prop 4.4, Thm 4.5, Ex 4.6, Cor 4.7, Ex 4.8, Cor 4.9, Ex 4.10, Rem 4.11 (lines 646–765) | `StoneanAndCoherent.lean` & `MaximalPrimeMedian.lean` | `coherentOp`, `IsCoherentFilter`, `subset_coherentOp_of_forall_union_eq_univ`, `coherentOp_inf_closed_of_isDistribLattice`, `coherentOpFilter`, `isDFilter_coherentOpFilter`, `setInf_elemPolarBar_subset_iff`, `coherentOp_subset_of_isDStonean`, `isCoherentFilter_of_isDStonean`, `IsClosedFilter`, `closedFilterHull`, `instCompleteLatticeClosedFilter`, `coherentOp_principal_fig2`, `isCoherentFilter_fig2_iff`, `isCoherentFilter_principal_f_fig3` |
| §5: Maximal, prime, & median filters, Szász, Thm 5.1, Ex 5.2, Def 5.3, Ex 5.4, Thm 5.5, Thm 5.6, Prop 5.7 (lines 769–915) | `MaximalPrimeMedian.lean` | `IsMaximalFilter`, `IsPrimeFilter`, `IsMaximalFilter.isPrime`, `isMaximalFilter_iff_forall_notMem_elemAnn_inter_nonempty`, `IsMaximalFilter.isDFilter`, `isPrimeFilter_of_isMaximalFilter`, `fig6_principal_a_th3_cond`, `IsMedianFilter`, `elemPolarBar_subset_of_isPrimeFilter_of_isDFilter`, `polarBar_elemPolarBar_subset_of_isMedianFilter_of_isPrimeFilter`, `not_thm_5_5_ii_without_prime`, `not_elemAnn_subset_of_mem`, `mem_iff_not_elemAnn_subset_of_isDStonean`, `isMedianFilter_of_isCoherentFilter`, `isMedianFilter_of_not_polarBar_subset`, `isMedianFilter_of_eq_polarBar_compl`, `mem_of_elemPolarBar_eq_of_isDStonean`, `exists_notMem_sup_mem_denseSet_of_sup_mem`, `isDStonean_fig5_prod_bool` |

## Formalization Notes

- **Canonical carriers**: Bounded lattices with the Ascending Chain Condition (ACC) are modeled via `[Lattice L] [BoundedOrder L] [WellFoundedGT L]`, and lattice filters via Mathlib's `Order.PFilter L`, with explicit equivalence bridges between paper predicates (`IsMaximalFilter`, `IsPrimeFilter`) and Mathlib's `Order.Ideal.IsMaximal` and `Order.PFilter.IsPrime`. Pseudocomplemented and dually Brouwerian abstractions build on `PaperLib.Order.Pseudocomplemented.Basic` and `PaperLib.Algebra.Universal.DuallyBrouwerian`.
- **Natural generalizations**:
  - `isPFilter_polarBar`, `polarBarFilter`, and `isDFilter_polarBarFilter` (Theorem 2.7) omit the unused `A.Nonempty` hypothesis, since `polarBar ∅ = Set.univ` is trivially a `D`-filter.
  - Proposition 4.4(i) (`coherentOpFilter`, `isDFilter_coherentOpFilter`) and Proposition 4.4(iii) (`isDFilter_coherentOpFilter_of_forall_setInf_elemPolarBar_subset`) are generalized from proper filters to arbitrary filters `F : Order.PFilter L`. In Proposition 4.4(i) (`main.tex` line 685), the printed phrase `"D-filter of F"` is a typographical slip for `"D-filter of L"` (confirmed by item (iii) on line 687 and by `D ⊆ c(F)` in the proof on line 694).
  - Theorem 5.5(i) (`elemPolarBar_subset_of_isPrimeFilter_of_isDFilter`) omits the unused `F.IsProper` hypothesis, and Theorem 5.6 (`isMedianFilter_of_isCoherentFilter`, `isMedianFilter_of_not_polarBar_subset`, `isMedianFilter_of_eq_polarBar_compl`) and Proposition 5.7 (`mem_of_elemPolarBar_eq_of_isDStonean`, `exists_notMem_sup_mem_denseSet_of_sup_mem`) omit the unused ACC hypothesis `[WellFoundedGT L]`.
- **Joint non-vacuity witnesses**: Beyond concrete `Fig1`–`Fig6` verifications, `thm_5_5_ii_witness_fig4` witnesses all repaired hypotheses of Theorem 5.5(ii) on `Fig4`, and both `instIsDStoneanFig6` (`Fig6`) and `isDStonean_fig5_prod_bool` (`Fig5 × Bool`, via general product theorems `isStonean_prod` and `isDStonean_prod`) jointly inhabit all hypotheses of Proposition 5.7 on non-distributive, non-pseudocomplemented `D`-Stonean lattices (`not_isDistribLattice_fig5_prod_bool`, `not_hasPseudocomplements_fig5_prod_bool`, `isMedianFilter_principal_fig5_prod_bool`).

This document records verified statement and table discrepancies identified during the Lean 4 formalization of Ivan Chajda, Miroslav Kolařík, and Helmut Länger, *"Special filters in bounded lattices"* (`arXiv:2306.09958`, `main.tex`). Each item below includes a compiling Lean counterexample on genuine bounded ACC lattice carriers satisfying the standing hypotheses of the paper, together with the repaired Lean statement.

### 1. Theorem 2.2(vi): missing antichain condition on `B`

- **Source location**: `main.tex` line 221 (`arXiv:2306.09958`, Theorem 2.2(vi)), with proof on line 242.
- **Discrepancy**: Theorem 2.2 quantifies $x, y \in L$ and arbitrary subsets $A, B \subseteq L$, and part (vi) states $a =_1 B \implies a = B$ (with $\{a\}$ identified with $a$). The proof on line 242 specializes $B$ to $B^0$ and explicitly invokes the fact that $B^0$ is an antichain. For general subsets $B \subseteq L$ that are not antichains, $a =_1 B$ does not imply $\{a\} = B$.
- **Lean counterexample**: `not_forall_singleton_eq_of_setEqOne` in `Papers/arxiv_2306_09958/Annihilator.lean` exhibits $L = \mathrm{Bool}$ (a finite bounded lattice satisfying ACC) with $a = \mathrm{true}$ and $B = \{\mathrm{false}, \mathrm{true}\}$, where $\{\mathrm{true}\} =_1 \{\mathrm{false}, \mathrm{true}\}$ holds yet $\{\mathrm{true}\} \ne \{\mathrm{false}, \mathrm{true}\}$.
- **Repaired Lean statements**: `singleton_eq_of_setEqOne_of_isAntichain` (adding `IsAntichain (· ≤ ·) B`) and `singleton_eq_maxAnn_of_setEqOne` (for `B^0 = maxAnn B`, matching the proof on line 242).

### 2. Theorem 2.2(ix): missing nonemptiness hypotheses on `A` and `B`

- **Source location**: `main.tex` line 224 (`arXiv:2306.09958`, Theorem 2.2(ix)).
- **Discrepancy**: Part (ix) states $(A \vee B)^0 \le_1 A^0 \wedge B^0$ for arbitrary subsets $A, B \subseteq L$. When $A = \emptyset$ (or $B = \emptyset$), we have $\emptyset \vee B = \emptyset$ and hence $(\emptyset \vee B)^0 = \emptyset^0 = \{1\}$, whereas $\emptyset^0 \wedge B^0 = \{1\} \wedge B^0 = B^0$. Whenever $1 \notin B^0$ (e.g., $B = \{1\}$ in any nontrivial bounded lattice), $\{1\} \not\le_1 B^0$.
- **Lean counterexample**: `not_forall_maxAnn_setSup_setLeOne_setInf_maxAnn` in `Papers/arxiv_2306_09958/Annihilator.lean` refutes the unguarded statement on $L = \mathrm{Bool}$ with $A = \emptyset$ and $B = \{1\}$.
- **Repaired Lean statements**: `maxAnn_setSup_setLeOne_setInf_maxAnn` (adding `A.Nonempty` and `B.Nonempty`), together with the unconditional element specialization `elemAnn_sup_setLeOne_setInf_elemAnn`. (Part (xi) remains unaffected because under ACC every $A^{00} = (A^0)^0$ is nonempty by `maxAnn_nonempty`.)

### 3. Example 2.1 (`Fig1`): table entries for `e`, `1`, and sharp set `S`

- **Source location**: `main.tex` lines 195–202 (`arXiv:2306.09958`, Example 2.1, `Fig1`).
- **Discrepancy**:
  1. In the Hasse diagram of `Fig1` (`main.tex` lines 153–185), $a \le c$ and $a \le e$, so $e \wedge c = a \ne 0$, while $e \wedge b = 0$. The table (lines 195–199) prints $e^0 = c$, $e^{00} = g$, $\overline{e} = abcf1$, and $\overline{d} = \overline{g} = abcf1$. In fact, $e^0 = \{b\}$, $e^{00} = \{e, g\}$, $\overline{e} = \{a, b, c, d, e, f, g, 1\}$, and (since $e \in e^{00}$ and $e \vee g = 1$) $e$ belongs to both $\overline{d}$ and $\overline{g}$, giving $\overline{d} = \overline{g} = \{a, b, c, e, f, 1\}$.
  2. Under $x = 1$, line 197 prints $1^{00} = F_0$ instead of $\{1\}$.
  3. Line 202 prints $S = \{0, b, c, g, 1\}$, omitting $a$, even though line 197 already lists $a^{00} = a$. Thus $S = \{0, a, b, c, g, 1\}$.
- **Lean counterexamples & verifications**: in `Papers/arxiv_2306_09958/ExampleTables.lean`, `elemAnn_fig1_e` / `elemAnn_fig1_e_ne_singleton_c`, `elemDoubleAnn_fig1_e` / `elemDoubleAnn_fig1_e_ne_singleton_g`, `elemDoubleAnn_fig1_one` / `elemDoubleAnn_fig1_one_ne_principal_zero`, `elemPolarBar_fig1_e` / `elemPolarBar_fig1_e_ne`, `elemPolarBar_fig1_d` / `elemPolarBar_fig1_d_ne`, `elemPolarBar_fig1_g` / `elemPolarBar_fig1_g_ne`, and `sharpSet_fig1` / `a_mem_sharpSet_fig1` / `sharpSet_fig1_ne`.

### 4. Theorem 3.5: counterexample witness pair for `Fig1`

- **Source location**: `main.tex` line 494 (`arXiv:2306.09958`, proof of Theorem 3.5).
- **Discrepancy**: Carrying forward the miscomputed `e^{00}` entry from Example 2.1, the proof asserts that `Fig1` fails condition (2) on the pair $(e, g)$ because $1 \notin g = g \vee g = e^{00} \vee g^{00}$. Using the actual values $e^{00} = \{e, g\}$ and $g^{00} = \{g\}$, we have $1 = e \vee g \in e^{00} \vee g^{00}$.
- **Lean counterexamples & repaired witness**: `top_mem_setSup_elemDoubleAnn_e_g_fig1` in `Papers/arxiv_2306_09958/StoneanAndCoherent.lean` proves $1 \in e^{00} \vee g^{00}$ in `Fig1`. The theorem's conclusion that `Fig1` is Stonean (`instIsStoneanFig1`) yet fails condition (2) remains valid, witnessed instead by the pair $(a, d)$ where $a \vee d = e \notin D = \{1\}$ while $1 = a \vee g \in a^{00} \vee d^{00}$ (`not_hasDensePolarEquiv_fig1`).

### 5. Example 5.4: closed-filter table for `Fig1` and `Fig5`

- **Source location**: `main.tex` lines 844 and 852 (`arXiv:2306.09958`, Example 5.4).
- **Discrepancy**:
  1. For `Fig1` (line 844), the table lists the closed filters as $F_0, F_d, F_f, F_1$. However, $F_f$ is not closed: $\overline{F_f} = \overline{f} = \{a, b, c, d, e, f, g, 1\}$, whose polar is $\overline{\overline{F_f}} = \{e, f, 1\} \ne \{f, 1\} = F_f$. The closed filters of `Fig1` are $F_0, F_d, F_1$.
  2. For `Fig5` (line 852), the table lists the closed filters as $F_0, F_b, F_c, F_d, F_1$. However, $F_a$ is closed (as proved earlier in Example 4.8, line 739), while $F_d$ is not closed since $\overline{F_d} = \{b, c, 1\}$ gives $\overline{\overline{F_d}} = \{a, d, 1\} = F_a \ne F_d$. The closed filters of `Fig5` are $F_0, F_a, F_b, F_c, F_1$.
- **Lean counterexamples & classifications**: in `Papers/arxiv_2306_09958/ExampleTables.lean`, `not_isClosedSet_principal_fig1_f`, `polarBar_polarBar_principal_fig1_f`, `isClosedSet_filter_fig1_iff`, `isClosedSet_principal_fig5_a`, `not_isClosedSet_principal_fig5_d`, `polarBar_polarBar_principal_fig5_d`, and `isClosedSet_filter_fig5_iff`.

### 6. Theorem 5.5(ii): missing primality hypothesis on `F`

- **Source location**: `main.tex` lines 863 and 873 (`arXiv:2306.09958`, Theorem 5.5(ii)).
- **Discrepancy**: Item (ii) states that if $x^{00} \vee y^{00} \le_1 (x \vee y)^{00}$ for all $x, y \in L$ and $F$ is a median $D$-filter with $a \in F$, then $\overline{\overline{a}} \subseteq F$. In the proof (line 873), given $c \in L \setminus F$, the argument invokes item (i) to conclude $\overline{c} \subseteq F$; however, item (i) requires $F$ to be prime. Without primality, item (ii) fails.
- **Lean counterexample**: `not_thm_5_5_ii_without_prime` in `Papers/arxiv_2306_09958/MaximalPrimeMedian.lean` witnesses the failure on the bounded ACC lattice `Fig3` (`fig3_setLeOne_setSup_elemDoubleAnn`), where $F_b$ is a proper median $D$-filter (`isMedianFilter_principal_b_fig3`, `isDFilter_principal_b_fig3`) with $b \in F_b$, yet $c \in \overline{\overline{b}} \setminus F_b$ (`not_polarBar_elemPolarBar_subset_principal_b_fig3`).
- **Repaired Lean statement & witness**: `polarBar_elemPolarBar_subset_of_isMedianFilter_of_isPrimeFilter` adds `IsPrimeFilter F`, and `thm_5_5_ii_witness_fig4` jointly witnesses all hypotheses and the conclusion on `F_a` in `Fig4`.
