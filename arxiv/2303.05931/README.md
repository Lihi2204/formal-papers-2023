# Lean 4 Formalization of *Metric dimension in a prime ideal sum graph of a commutative ring* (arXiv:2303.05931)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Metric dimension in a prime ideal sum graph of a commutative ring*
- **Author(s)**: M. Adlifard, Sh. Niknejad, R. Nikandish
- **Copyright**: Copyright © 2023 M. Adlifard, Sh. Niknejad, R. Nikandish (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.05931v1 (`arXiv:2303.05931v1`); DOI: https://doi.org/10.1142/s0219498825501300; Journal of Algebra and Its Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` and `formalization.yaml` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

For a commutative ring $R$ with identity, the *prime ideal sum graph* $\operatorname{PIS}(R)$ is the simple undirected graph whose vertex set is the set $\mathcal{A}(R)^*$ of non-trivial ideals of $R$ (ideals distinct from $(0)$ and $R$), with two distinct vertices $I, J \in \mathcal{A}(R)^*$ adjacent if and only if $I + J$ is a prime ideal of $R$.

This package provides a complete, zero-`sorry` Lean 4 formalization (under standard Lean axioms) of every definition, lemma, theorem, corollary, claim, remark, figure, and example in `arXiv:2303.05931v1`, with concrete counterexamples and sharp repairs for the two boundary/constant discrepancies in Corollaries 3.1 and 3.2:

- **Section 2 (Reduced rings)**: Equivalence between finiteness of $\dim_M(\operatorname{PIS}(R))$ and finiteness of the ideal lattice $\mathcal{A}(R)$ (Lemma 2.1), including unconditional proofs of the cited connectedness (for nonempty vertex sets) and diameter-$\le 4$ theorem for $\operatorname{PIS}(R)$ when $R$ is not a direct product of two fields (`[sumgraph, Theorem 2.6]`) and the structure theorem identifying reduced rings with finitely many ideals as finite direct products of fields (`[ati, Theorem 8.7]`), followed by the exact metric dimension of $\operatorname{PIS}(R)$ for reduced rings with finite metric dimension and $|\mathrm{Max}(R)| \ge 3$ (Theorem 2.1, Claims 1–2, and Figure 1).
- **Section 3 (Non-reduced Artinian product rings)**: Exact metric dimension formulas for finite products of rings with a unique non-trivial ideal (Lemma 3.1, Example 3.1, Theorem 3.1), twin-neighborhood partition lower bounds (Remark 3.1), finite products of Artinian local principal ideal rings (Theorem 3.2 and Corollary 3.1), and three-block mixed direct products $S_1 \times S_2 \times S_3$ combining Artinian local PIRs, rings with a unique non-trivial ideal, and fields (Corollary 3.2 and Example 3.2).

## Module Architecture

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2303_05931/Defs.lean` | `NonTrivialIdeal`, `primeIdealSumGraph`, `HasFiniteMetricDim`, ring-isomorphism invariance, direct-product ideal equivalences, prime-ideal projections, Remark 3.1 (`remark_3_1_metricDim_ge_card_sub`), twin-excess identity (`card_add_card_classes_eq_of_twin`), `HasUniqueNonTrivialIdeal`, and Artinian local PIR ideal chain lemmas |
| `Papers/arxiv_2303_05931/ReducedRings.lean` | Connectedness (for nonempty vertex sets) and diameter $\le 4$ when $R$ is not a direct product of two fields, Lemma 2.1, reduced finite-ideal product decomposition into fields, Figure 1, Theorem 2.1(1)–(2), and Claims 1–2 |
| `Papers/arxiv_2303_05931/UniqueNonTrivial.lean` | Combinatorial quotient model on $\{0,1,2\}^n \setminus \{\mathbf{0},\mathbf{2}\}$, Lemma 3.1 (`lemma_3_1_metricDim_le_two_mul`), Example 3.1(1)–(2), and Theorem 3.1(1)–(3) |
| `Papers/arxiv_2303_05931/ArtinianLocalPIR.lean` | Theorem 3.2(1)–(2) for products of Artinian local PIRs (`theorem_3_2_part1`, `theorem_3_2_part2`), Corollary 3.1 for `2 ≤ n` (`corollary_3_1_repaired`), and `n = 1` boundary counterexamples (`ZMod 8`) |
| `Papers/arxiv_2303_05931/MixedProductsBase.lean` | Mixed direct product `MixedRing R₁ R₂ F`, ideal lattice equivalence `mixedIdealEquiv`, twin-equivalence quotient `MixedCode`, prime-sum characterization `adj_mixedRing_iff_codePrimeSum`, diameter-$\le 2$ bound, and special singleton classes |
| `Papers/arxiv_2303_05931/MixedProductsUpper.lean` | Non-trivial ideal cardinality bounds (`three_pow_mul_two_pow_lt_card_nonTrivialIdeal`, `card_nonTrivialIdeal_mixedRing_zero`) and resolving-set upper bounds (`metricDim_mixedRing_le_pos`, `metricDim_mixedRing_le_zero`) |
| `Papers/arxiv_2303_05931/MixedProducts.lean` | Quotient-pigeonhole twin-excess lower bounds (`two_mul_add_le_excess`, `metricDim_mixedRing_ge_pos`, `metricDim_mixedRing_ge_zero`) and repaired Corollary 3.2 (`corollary_3_2_repaired_pos`, `corollary_3_2_repaired_zero`, `corollary_3_2_repaired`) |
| `Papers/arxiv_2303_05931/Counterexamples.lean` | Concrete counterexamples on `ZMod 8`, `ZMod 4`, and `ZMod 2` for Corollary 3.2 and complete formalization of Example 3.2(1)–(2) |

## TeX-to-Lean Correspondence

| TeX Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| $\mathcal{A}(R)^*$ and $\operatorname{PIS}(R)$ (`main.tex:140, 148–151`) | `NonTrivialIdeal`, `primeIdealSumGraph` | `Defs.lean` |
| Resolving set & $\dim_M(G)$ (`main.tex:144–146`) | `SimpleGraph.IsMetricGenerator`, `SimpleGraph.metricDim`, `HasFiniteMetricDim` | `Defs.lean` (`PaperLib`) |
| `[sumgraph, Thm 2.6]` (`main.tex:160, 170`) | `not_connected_primeIdealSumGraph_of_isProductOfTwoFields`, `edist_le_four_of_not_isProductOfTwoFields`, `connected_primeIdealSumGraph_iff` | `ReducedRings.lean` |
| **Lemma 2.1** (`main.tex:162–174`) | `lemma_2_1_hasFiniteMetricDim_iff_finite_ideal` | `ReducedRings.lean` |
| `[ati, Thm 8.7]` (`main.tex:176`) | `ringEquiv_pi_quotient_maximal_of_isReduced_finite_ideal` | `ReducedRings.lean` |
| **Figure 1** (`main.tex:201–228`) | `figure_1_edist_pairs` | `ReducedRings.lean` |
| **Theorem 2.1(1)** (`main.tex:178–229`) | `theorem_2_1_part1`, `metricDim_pi_fields_three` | `ReducedRings.lean` |
| **Theorem 2.1(2)** (`main.tex:184–185, 230–250`) | `theorem_2_1_part2` | `ReducedRings.lean` |
| **Claim 1** (`main.tex:233–239`) | `theorem_2_1_claim_1` | `ReducedRings.lean` |
| **Claim 2** (`main.tex:240–250`) | `theorem_2_1_claim_2` | `ReducedRings.lean` |
| **Lemma 3.1** (`main.tex:259–303`) | `lemma_3_1_metricDim_le_two_mul` | `UniqueNonTrivial.lean` |
| **Example 3.1(1)** (`main.tex:306–317`) | `example_3_1_part1` | `UniqueNonTrivial.lean` |
| **Example 3.1(2)** (`main.tex:319–369`) | `example_3_1_part2` | `UniqueNonTrivial.lean` |
| **Theorem 3.1(1)** (`main.tex:375–404`) | `theorem_3_1_part1` | `UniqueNonTrivial.lean` |
| **Theorem 3.1(2)** (`main.tex:375–404`) | `theorem_3_1_part2` | `UniqueNonTrivial.lean` |
| **Theorem 3.1(3)** (`main.tex:375–404`) | `theorem_3_1_part3` | `UniqueNonTrivial.lean` |
| **Remark 3.1** (`main.tex:408–411`) | `remark_3_1_metricDim_ge_card_sub`, `card_add_card_classes_eq_of_twin` | `Defs.lean` |
| **Theorem 3.2(1)** (`main.tex:413–529`) | `theorem_3_2_part1`, `theorem_3_2_part1_one`, `theorem_3_2_part1_ge_two` | `ArtinianLocalPIR.lean` |
| **Theorem 3.2(2)** (`main.tex:413–529`) | `theorem_3_2_part2` | `ArtinianLocalPIR.lean` |
| **Corollary 3.1** (`main.tex:532–535`) | `corollary_3_1_repaired`, `corollary_3_1_counterexample_zmod8`, `corollary_3_1_counterexample_fin_one_zmod8` | `ArtinianLocalPIR.lean` |
| **Corollary 3.2** (`main.tex:539–579`) | `corollary_3_2_repaired_pos`, `corollary_3_2_repaired_zero`, `corollary_3_2_repaired`, `corollary_3_2_counterexample_four_zmod8`, `corollary_3_2_counterexample_four_four_four`, `corollary_3_2_counterexample_zero_zero_zero` | `MixedProducts.lean`, `Counterexamples.lean` |
| **Example 3.2(1)** & diagram (`main.tex:583–612`) | `example_3_2_part1` | `Counterexamples.lean` |
| **Example 3.2(2)** (`main.tex:618–636`) | `example_3_2_part2` | `Counterexamples.lean` |

## Formalization Notes

### Explicit Domain Guards in Connectedness and Theorem 3.2(1)

- **Nonempty vertex set in `connected_primeIdealSumGraph_iff` (`ReducedRings.lean`)**: For `[sumgraph, Thm 2.6]` (`main.tex:160`), Mathlib's `SimpleGraph.Connected` carries a `Nonempty` vertex-set field, whereas a field or the trivial zero ring has empty `NonTrivialIdeal R` (graph theory in `main.tex:143` tacitly considers nonempty graphs). Accordingly, `connected_primeIdealSumGraph_iff` includes `[Nonempty (NonTrivialIdeal R)]`, while `not_connected_primeIdealSumGraph_of_isProductOfTwoFields` and `edist_le_four_of_not_isProductOfTwoFields` hold unconditionally without it.
- **Positive factor count `1 ≤ n` in `theorem_3_2_part1` (`ArtinianLocalPIR.lean`)**: Theorem 3.2(1) (`main.tex:413–419`) writes $R \cong R_1 \times \cdots \times R_n$ with hypotheses quantified over $1 \le i \le n$, implicitly assuming $1 \le n$. In $\mathbb{N}$, the formal statement `theorem_3_2_part1` makes `hn : 1 ≤ n` explicit because at $n = 0$ the trivial zero ring has $\dim_M = 0$ whereas `0 - 3^0 + 1` truncates to `1`.

### Boundary Condition n >= 2 in Corollary 3.1

In `main.tex:532–535`, Corollary 3.1 states that if $R \cong R_1 \times \cdots \times R_n$ where each $R_i$ is an Artinian local ring with $|\mathcal{A}(R_i)^*| = 2$, then $\dim_M(\operatorname{PIS}(R)) = 4^n - 3^n - 1$. Note that any Artinian local ring $R_i$ with $|\mathcal{A}(R_i)^*| = 2$ has non-trivial ideals $\mathfrak{m}_i^2 \subsetneq \mathfrak{m}_i$ and is automatically a principal ideal ring (`isPrincipalIdealRing_of_card_nonTrivialIdeal_eq_two`).

- At $n = 1$ (for instance $R = \mathbb{Z}_8$), Theorem 3.2(2) applies rather than Theorem 3.2(1): $\operatorname{PIS}(\mathbb{Z}_8)$ has $2$ vertices $(2)$ and $(4)$ which are adjacent (since $(2) + (4) = (2)$ is prime) and thus form $K_2$, so $\dim_M(\operatorname{PIS}(\mathbb{Z}_8)) = |\mathcal{A}(\mathbb{Z}_8)^*| - 1 = 1$, whereas $4^1 - 3^1 - 1 = 0$. This single-factor boundary discrepancy is formalized in `corollary_3_1_counterexample_zmod8` and `corollary_3_1_counterexample_fin_one_zmod8` (`ArtinianLocalPIR.lean`). (Likewise, $1 \le n$ is tacitly assumed via $1 \le i \le n$; at $n = 0$, $(4 : \mathbb{Z})^0 - 3^0 - 1 = -1 \ne 0$.)
- For every $n \ge 2$, Theorem 3.2(1) applies and $|\mathcal{A}(R)^*| = 4^n - 2$, so $(4^n - 2) - 3^n + 1 = 4^n - 3^n - 1$ holds unconditionally, formalized in `corollary_3_1_repaired` (`ArtinianLocalPIR.lean`).

### Twin-Representative Constant and Empty-Product Boundary in Corollary 3.2

In `main.tex:539–579`, Corollary 3.2 considers $R \cong S_1 \times S_2 \times S_3$ with $n, m, k \notin \{1, 2, 3\}$, where $S_1 \cong \prod_{i=1}^n R_{1i}$ ($|\mathcal{A}(R_{1i})^*| \ge 2$, Artinian local PIRs), $S_2 \cong \prod_{j=1}^m R_{2j}$ ($|\mathcal{A}(R_{2j})^*| = 1$, Artinian local rings), and $S_3 \cong \prod_{t=1}^k F_t$ (fields), printing the formula $|\mathcal{A}(R)^*| - 3^{n+m} 2^k + 2m + k + 2$.

1. **Positive $S_1$-block ($n \ge 4$, and more generally $2 \le n$)**: In the proof (`main.tex:548`), the twin-class representative set $A$ lists tuples $(I_1, \ldots, I_{n+m+k}) \in \mathcal{A}(R)^*$ taking factor ideals in $\{0, \mathfrak{m}_i, R_i\}$ on $S_1$ ($\mathfrak{m}_i = \mathfrak{m}_{1i}, R_i = R_{1i}$), $\{0, \mathfrak{m}'_j, R'_j\}$ on $S_2$ ($\mathfrak{m}'_j = \mathfrak{m}_{2j}, R'_j = R_{2j}$), and $\{0, F_t\}$ on $S_3$ (excluding the all-$0$ and all-top tuples), of cardinality $3^{n+m}2^k - 2$, inadvertently omitting a representative $K^* = (\mathfrak{m}_{11}^2, \ldots, \mathfrak{m}_{1n}^2, 0, \ldots, 0, 0, \ldots, 0)$ of the non-empty twin class in which every $S_1$-coordinate is strictly contained in $\mathfrak{m}_{1i}$ and every $S_2, S_3$-coordinate is $0$ (compare `main.tex:440–441` in the proof of Theorem 3.2, where $K^*$ is included so $|A| = 3^n - 1$). Including $K^*$ increases $|A \setminus (B \cup C \cup V_3)|$ by $1$ and decreases $|W| = |\mathcal{A}(R)^*| - |A \setminus (B \cup C \cup V_3)|$ by $1$, yielding the exact metric dimension $|\mathcal{A}(R)^*| - 3^{n+m} 2^k + 2m + k + 1$ rather than $+ 2$.
   - Concrete refutations of the $+ 2$ constant on the paper's exact carriers are compiled in `corollary_3_2_counterexample_four_zmod8` ($n = 4, m = 0, k = 0$ on $(\mathbb{Z}_8)^4$, where $\dim_M = 174 \ne 175$) and `corollary_3_2_counterexample_four_four_four` ($n = 4, m = 4, k = 4$ on $(\mathbb{Z}_8)^4 \times (\mathbb{Z}_4)^4 \times (\mathbb{Z}_2)^4$) in `Counterexamples.lean`.
   - The sharp exact formula $|\mathcal{A}(R)^*| - 3^{n+m} 2^k + 2m + k + 1$ for all $2 \le n$ and $m, k \notin \{1, 2, 3\}$ (together with strict non-truncation $3^{n+m}2^k < |\mathcal{A}(R)^*|$) is proved in `corollary_3_2_repaired_pos` (`MixedProducts.lean`).
2. **Empty $S_1$-block ($n = 0$)**:
   - When $n = 0$ and $(m, k) \ne (0, 0)$ with $m, k \notin \{1, 2, 3\}$, the all-$0$ tuple represents the zero ideal $(0) \notin \mathcal{A}(R)^*$, so $|\mathcal{A}(R)^*| = 3^m 2^k - 2$. Over $\mathbb{Z}$, the printed expression $(3^m 2^k - 2) - 3^m 2^k + 2m + k + 2$ equals $2m + k$ and holds (note that in $\mathbb{N}$ truncating subtraction would turn $|\mathcal{A}(R)^*| - 3^m 2^k$ into $0$, so the identity is stated both as $\dim_M(\operatorname{PIS}(R)) = 2m + k$ in $\mathbb{N}$ and as the literal $\mathbb{Z}$ identity in `corollary_3_2_repaired_zero` and `corollary_3_2_repaired` in `MixedProducts.lean`).
   - At $(n, m, k) = (0, 0, 0)$, the empty direct product is the trivial one-element ring with $|\mathcal{A}(R)^*| = 0$ and $\dim_M(\operatorname{PIS}(R)) = 0 \ne 0 - 1 + 2 = 1$, compiled in `corollary_3_2_counterexample_zero_zero_zero` (`Counterexamples.lean`).
