# New Euclidean and Hermitian Self-Dual Cyclic Codes with Square-Root-Like Minimum Distances

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Hao Chen, *New Euclidean and Hermitian Self-Dual Cyclic Codes with Square-Root-Like Minimum Distances* (`arXiv:2306.14342v1`), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All file and line references below refer to the compiled source `main.tex` of `arXiv:2306.14342v1`.

### 1. Theorem 3.3 (`main.tex:131`): Extra `+1` in the Hermitian BCH Minimum Distance Bound

- **Compiled claim**: For a prime power $q$, odd $m$, $\mu \mid q^{2m} - 1$, $n = (q^{2m} - 1)/\mu$, and $\delta = (q^m - 1)/\mu$, Theorem 3.3 states that the Hermitian dual-containing BCH code ${\bf C} \subseteq {\bf F}_{q^2}^n$ with defining set ${\bf T} = C_1 \cup \cdots \cup C_{\delta - 1}$ (under $q^2$-cyclotomic cosets) satisfies $d({\bf C}) \ge \frac{q^m - 1}{\mu} + 1$.
- **Note**: Even when $\mu = 1$ (so $\delta = q^m - 1$ is an exact integer), $\delta$ need not belong to ${\bf T} = C_1 \cup \cdots \cup C_{\delta - 1}$, and the BCH bound only guarantees $d({\bf C}) \ge \delta$. Specifically, for $q = 2$ ($F = \mathbb{F}_4$), $m = 3$, $\mu = 1$, $n = 63$, and $\delta = 7$, every element of $C_1 \cup \cdots \cup C_6$ is nonzero modulo $7$, so $7 \notin {\bf T}$ (in fact, the entire $4$-cyclotomic coset $\{7, 28, 49\}$ is absent from ${\bf T}$). The nonzero codeword corresponding to $1 + X^9 + X^{18} + X^{27} + X^{36} + X^{45} + X^{54}$ vanishes at $\alpha^j$ for all $j \in {\bf T}$ and has Hamming weight $7 < 8 = \delta + 1$.
- **Compiling counterexample**: [`theorem_3_3_counterexample_galoisField_two_two`](Papers/arxiv_2306_14342/DualContainingBCH.lean) proves under all standing assumptions at $q = 2, m = 3, \mu = 1, n = 63$ over `GaloisField 2 2` that the Hermitian dual-containing BCH code with defining set `bchDefiningSet 63 4 7` has `hammingMinDist < 8`.
- **Formalization**: [`theorem_3_3`](Papers/arxiv_2306_14342/DualContainingBCH.lean) proves $d({\bf C}) \ge \delta$ together with the dual bound $d({\bf C}^{\perp_H}) \ge \delta + 2$ whenever $\delta \ge 2$ (using $\{0, 1, \ldots, \delta\} \subseteq ({\bf T}^c)^{-q}$). This repaired pair of bounds suffices to prove Theorem 4.2 and Corollary 4.2 in [`SelfDualCyclic.lean`](Papers/arxiv_2306_14342/SelfDualCyclic.lean).

### 2. Section 4 (`main.tex:156`, cf. `main.tex:71`): Automorphism Subgroup $\mathbb{Z}_{n/2} \times \mathbb{Z}_{n/2}$

- **Compiled claim**: Section 4 (`main.tex:156`) states that the automorphism groups of the self-dual repeated-root cyclic codes ${\bf C}_1$ constructed in Theorems 4.1–4.2 and Corollaries 4.1–4.2 contain $\mathbb{Z}_{n/2} \times \mathbb{Z}_{n/2}$ (and `main.tex:71` states this for $\mu = 1$, $q = 4$, $n = 2(4^m - 1)$).
- **Discrepancy (for permutation automorphisms `TauCeti.permutationAut`)**:
  1. **Non-embedding at $n = 18$ ($\mu = 7$)**: Taking $s = 2, m = 3, \mu = 7$ in Theorem 4.1 (`theorem_4_1_erratum_n_eighteen`) and $s = 1, m = 3, \mu = 7$ in Theorem 4.2 (`theorem_4_2_erratum_n_eighteen`) over $\mathbb{F}_4$, both constructions satisfy $\delta = 1$, ${\bf T} = \emptyset$, ${\bf C} = \mathbb{F}_4^9$, ${\bf C}^\perp = {\bf C}^{\perp_H} = \{0\}$, and ${\bf C}_1 = {\bf C}_{X^9 - 1} \subseteq \mathbb{F}_4^{18}$, which is permutation equivalent to `plotkinCode (⊤ : LinearCode (GaloisField 2 2) (Fin 9)) ⊥`. Any coordinate permutation preserving this code commutes with the half-swap involution and induces a block permutation in $S_9$ whose kernel has exponent $2$. Because $\mathbb{Z}_9 \times \mathbb{Z}_9$ does not embed into $S_9$ ([`no_injective_zmod_nine_prod_perm_fin_nine`](Papers/arxiv_2306_14342/AutomorphismErrata.lean)), there is no injective group homomorphism from $\mathrm{Multiplicative}(\mathbb{Z}_9) \times \mathrm{Multiplicative}(\mathbb{Z}_9)$ into `permutationAut C₁` ([`no_injective_zmod_nine_prod_plotkinAut_nine`](Papers/arxiv_2306_14342/AutomorphismErrata.lean), [`no_injective_zmod_nine_prod_cyclicCode_eighteen`](Papers/arxiv_2306_14342/AutomorphismErrata.lean)).
  2. **Failure of independent block shifts at $n = 126$ ($\mu = 1$)**: [`leftBlockShiftPerm_mem_permutationAut_iff`](Papers/arxiv_2306_14342/Automorphisms.lean) proves that the independent left-half cyclic shift `leftBlockShiftPerm n₀` preserves `plotkinCode C C'` if and only if $\forall u \in {\bf C},\, \sigma(u) - u \in {\bf C}'$. At $m = 3, \mu = 1$ ($n_0 = 63, n = 126$) over $\mathbb{F}_4$, the residue $j = 21$ belongs to the dual defining set ${\bf T}'$ while $21 \notin {\bf T}$ for both Corollary 4.1 ($\delta = 12$) and Corollary 4.2 ($\delta = 7$), witnessing that `leftBlockShiftPerm 63` is not in `permutationAut (plotkinCode C C')` ([`leftBlockShiftPerm_not_mem_cor_4_1_63`](Papers/arxiv_2306_14342/AutomorphismErrata.lean), [`leftBlockShiftPerm_not_mem_cor_4_2_63`](Papers/arxiv_2306_14342/AutomorphismErrata.lean)).
- **Formalization**: In [`Automorphisms.lean`](Papers/arxiv_2306_14342/Automorphisms.lean) and [`SelfDualCyclic.lean`](Papers/arxiv_2306_14342/SelfDualCyclic.lean), every code ${\bf C}_1$ in Theorems 4.1–4.2 and Corollaries 4.1–4.2 unconditionally contains injective copies of $\mathbb{Z}_n$ (`cyclicCode_cyclicSubgroupHom`) and $\mathbb{Z}_2 \times \mathbb{Z}_{n/2}$ (`plotkinAutSubgroupHom`, transferred across `vanLintPerm`) in `permutationAut C₁`. When the stronger shift-difference hypothesis $\forall u \in {\bf C},\, \sigma(u) - u \in {\bf C}'$ holds, [`plotkinProdCycleSubgroupHom`](Papers/arxiv_2306_14342/Automorphisms.lean) yields an injective $\mathbb{Z}_{n/2} \times \mathbb{Z}_{n/2}$ subgroup of `permutationAut (plotkinCode C C')`.

## Source & Attribution

- **Title**: *New Euclidean and Hermitian Self-Dual Cyclic Codes with Square-Root-Like Minimum Distances*
- **Author(s)**: Hao Chen
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2306.14342 (`arXiv:2306.14342v1`); arXiv cs.IT (2023)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: All definitions, constructions, and formalizable mathematical claims from Sections 1–4 of `arXiv:2306.14342v1` (`main.tex`) are formalized inside `namespace Papers.arxiv_2306_14342` on canonical `Mathlib`, `TauCeti`, and `PaperLib` coding-theory and cyclotomic carriers.
- **Theorem 3.2 and Theorem 3.3 refinements**: In Theorem 3.2, `theorem_3_2` proves $d({\bf C}) \ge \delta$ unconditionally for $\delta = \lfloor (q^{(m+1)/2} - q)/\mu \rfloor$, proves $d({\bf C}) \ge \delta + 1$ under the integrality condition $\mu \mid q^{(m+1)/2} - q$, and proves $d({\bf C}^\perp) \ge \delta + 2$ for $\delta \ge 2$. In Theorem 3.3, the extra $+1$ on $d({\bf C})$ fails in general (see `## Formalization Notes`); `theorem_3_3` proves the amended bound $d({\bf C}) \ge \delta$ together with $d({\bf C}^{\perp_H}) \ge \delta + 2$ for $\delta \ge 2$, which suffices for Theorem 4.2 and Corollary 4.2.
- **Section 4 automorphism subgroups**: Theorem 4.1, Corollary 4.1, Theorem 4.2, and Corollary 4.2 prove containment of both $\mathbb{Z}_n$ and $\mathbb{Z}_2 \times \mathbb{Z}_{n/2}$ inside `permutationAut C₁` (and `plotkinProdCycleSubgroupHom` characterizes when $\mathbb{Z}_{n/2} \times \mathbb{Z}_{n/2}$ embeds via independent block shifts), while `AutomorphismErrata.lean` documents the counterexamples to the unqualified $\mathbb{Z}_{n/2} \times \mathbb{Z}_{n/2}$ claim in Section 4 (`main.tex:156`).

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers.arxiv_2306_14342`](Papers/arxiv_2306_14342/) | Top-level module re-exporting all submodules |
| [`Defs.lean`](Papers/arxiv_2306_14342/Defs.lean) | Section 1 dual-containing / LCD codes, $q$-power code ${\bf C}^q$, ${\bf C}^{\perp_H} = ({\bf C}^\perp)^q = ({\bf C}^q)^\perp$, and $[{\bf u} \mid {\bf u} + {\bf v}]$ Plotkin definitions, dimension, inner products, and Hamming weight bounds |
| [`PlotkinSelfDual.lean`](Papers/arxiv_2306_14342/PlotkinSelfDual.lean) | Section 2 Plotkin minimum distance bound, Theorem 2.1 (`theorem_2_1_euclidean`, `theorem_2_1_hermitian`), and van Lint's theorem (`vanLintPerm`, `vanLint_map_plotkinCode_eq`, `vanLint_isPermutationEquivalent`) |
| [`DefiningSet.lean`](Papers/arxiv_2306_14342/DefiningSet.lean) | Cyclotomic-closed defining sets, `genPolyOfDefiningSet`, Euclidean dual defining-set formula, and defining-set criteria for Euclidean and Hermitian dual-containing cyclic codes |
| [`DualContainingBCH.lean`](Papers/arxiv_2306_14342/DualContainingBCH.lean) | Lemma 3.1, Theorem 3.1, Theorem 3.2, Theorem 3.3 (repaired), and the $n = 63$ counterexample `theorem_3_3_counterexample_galoisField_two_two` |
| [`Automorphisms.lean`](Papers/arxiv_2306_14342/Automorphisms.lean) | Permutation-equivalence transfer, cyclic subgroup $\mathbb{Z}_n$, unconditional Plotkin subgroup $\mathbb{Z}_2 \times \mathbb{Z}_{n_0}$, and exact shift-difference criterion for $\mathbb{Z}_{n_0} \times \mathbb{Z}_{n_0}$ |
| [`SelfDualCyclic.lean`](Papers/arxiv_2306_14342/SelfDualCyclic.lean) | Primitive roots in splitting fields, Hermitian dual defining set, Theorem 4.1, Corollary 4.1, Theorem 4.2, Corollary 4.2, and concrete $\mathbb{F}_4$ witnesses |
| [`AutomorphismErrata.lean`](Papers/arxiv_2306_14342/AutomorphismErrata.lean) | Compiling counterexamples to Section 4's $\mathbb{Z}_{n/2} \times \mathbb{Z}_{n/2}$ permutation-automorphism claim (`theorem_4_1_erratum_n_eighteen`, `theorem_4_2_erratum_n_eighteen`, `leftBlockShiftPerm_not_mem_cor_4_1_63`, `leftBlockShiftPerm_not_mem_cor_4_2_63`) |
