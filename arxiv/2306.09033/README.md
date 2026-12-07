# Directed Cycles with Zero Weight in $\mathbb{Z}_p^k$ (`arXiv:2306.09033`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Directed cycles with zero weight in $\mathbb{Z}_p^k$* by Shoham Letzter
and Natasha Morrison (`arXiv:2306.09033`, Journal of Combinatorial Theory, Series B, 2024).

## Formalization Notes

The notes below record minor boundary discrepancies identified in the compiled LaTeX source
(`zero-cycle4.tex`, `arXiv:2306.09033`) during formalization,
together with formal counterexamples and adjusted formulations proved under standard Lean axioms. All
downstream results of the paper (`thm:reduced-upper`, `lem:step`, `thm:main`, `thm:pis2`, and
`lem:reduced-upper-2`) hold as stated and are proved in full.

### 1. Theorem `thm:additive-base` (`zero-cycle4.tex:317-319`, `arXiv:2306.09033`)

- **Statement in source**: For prime $p$, let $S_1, \ldots, S_\ell$ be $\ell$ bases of
  $\mathbb{Z}_p^k$, where $\ell \ge (p - 1)\log_2 k + p - 2$, and let
  $S = \bigsqcup_{i \in [\ell]} S_i$. Then $\Sigma(S) = \mathbb{Z}_p^k$.
- **Note**: The inequality $\ell \ge (p - 1)\log_2 k + (p - 2)$ omits the hypothesis
  $k \ge 2$ (Proposition 3.1 of Alon, Linial, and Meshulam uses $(p - 1)\ln k + (p - 1)$). At
  $k = 1$, $\log_2 1 = 0$, so the stated condition reduces to $\ell \ge p - 2$. For $p = 3$,
  $k = 1$, and $\ell = 1$, we have $(3 - 1)\log_2 1 + (3 - 2) = 1 \le 1$, yet a single basis
  $S_1 = \{e\}$ of $\mathbb{Z}_3^1$ has $\Sigma(S_1) = \{0, e\} \neq \mathbb{Z}_3^1$.
- **Formal counterexample**: `Papers.arxiv_2306_09033.additive_base_counterexample_k_one`
  (`Papers/arxiv_2306_09033/Reduced.lean`).
- **Adjusted formulations**:
  - `Papers.arxiv_2306_09033.additive_base_of_two_le` establishes the exact stated bound
    $\ell \ge (p - 1)\log_2 k + (p - 2)$ under the hypothesis $k \ge 2$ (since $\ln 2 < 1$ gives
    $(p - 1)\ln k < (p - 1)\log_2 k$ for $k \ge 2$, which bridges the $-1$ offset). Because the
    proof of `thm:reduced-upper` handles $k = 1$ separately via `obs:reduced` (vi) and invokes
    `thm:additive-base` only for $k \ge 2$, `thm:reduced-upper` is completely unaffected.
  - `Papers.arxiv_2306_09033.additive_base_of_one_le` establishes the bound for all $k \ge 1$
    with the constant term $(p - 1)$ in place of $(p - 2)$.

### 2. Lemma `lem:gadseq` part (ii) (`zero-cycle4.tex:432-440`, `arXiv:2306.09033`)

- **Statement in source**: Given a complete digraph $\Gamma$ with a zero-sum-cycle-free weighting
  $w : E(\Gamma) \to \mathbb{Z}_p^k$, a useful collection $\mathcal{G}_1, \ldots, \mathcal{G}_t$
  of gadget families, and a vertex $v_0 \in V(\Gamma) \setminus \bigcup_{j=1}^t V_j$ satisfying
  $w(v_0 u) = 0$ for every $u \neq v_0$, part (ii) claims $k > d_1 > \cdots > d_t$.
- **Note**: Part (ii) omits a hypothesis ensuring that for each $i < t$ there remain at
  least two vertices outside $\{v_0\} \cup \bigcup_{j=1}^i V_j$. In the proof
  (`zero-cycle4.tex:451-455`), assuming $d_i = d_{i-1}$ yields $B_i = \Sigma(U_i)$, and Lemma
  `lem:sigmall` is applied to $\Gamma[V_i]$ to produce a zero-sum cycle. When $d_{i-1} = 0$,
  however, $B_{i-1} = \{0\} = \Sigma(\emptyset)$, so $\mathcal{G}_i$ can be empty and
  $\Gamma[V_i]$ has no vertices and cannot contain a cycle. On a $4$-vertex complete digraph with
  $p = 5$, $k = 1$, and $t = 2$, the constant weighting $w_0 \equiv 1$ shifted at $v_0 = 0$ has no
  zero-sum cycles, and the useful reduced collection $\mathcal{G}_1 = \{g_0\}$,
  $\mathcal{G}_2 = \emptyset$ (where $g_0$ is a single triangle gadget on $\{1, 2, 3\}$) avoids
  $v_0$ and satisfies $d_1 = d_2 = 0$, violating $d_1 > d_2$.
- **Formal counterexample**: `Papers.arxiv_2306_09033.gadseq_strict_decreasing_counterexample`
  (`Papers/arxiv_2306_09033/Gadgets.lean`), exhibiting the concrete witness on `Fin 4` with
  $p = 5$, $k = 1$, $t = 2$.
- **Adjusted formulations**:
  - `Papers.arxiv_2306_09033.useful_dim_strict_decreasing` (and its finite-cardinality form
    `Papers.arxiv_2306_09033.useful_dim_strict_decreasing_of_card`) proves
    $k > d_1 > \cdots > d_t$ and $d_i > 0$ for all $i < t$ under the additional condition that for
    every $i < t$, there exist two distinct vertices outside $\{v_0\} \cup \bigcup_{j=1}^i V_j$
    (equivalently, at least two vertices remain outside $\{v_0\} \cup \bigcup_{j=1}^i V_j$).
  - In the proof of Lemma `lem:step` (`Papers/arxiv_2306_09033/MainProof.lean`), the lower bound
    $n \ge 60\log_2(2k) \cdot h_p(10k)$ provides abundant vertices outside
    $\{v_0\} \cup \bigcup_{j=1}^t V_j$, so this condition holds automatically and `lem:step`,
    `thm:main`, and `thm:pis2` are completely unaffected.

## Source & Attribution

- **Title**: *Directed cycles with zero weight in Zpk*
- **Author(s)**: Shoham Letzter, Natasha Morrison
- **Copyright**: Copyright © 2023 Shoham Letzter, Natasha Morrison (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.09033 (`arXiv:2306.09033v2`); DOI: https://doi.org/10.1016/j.jctb.2024.05.002; Journal of Combinatorial Theory, Series B
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

Every compiled definition, observation, lemma, claim, theorem, and corollary in
`zero-cycle4.tex` is formalized without `sorry` under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms. Two minor
boundary discrepancies in intermediate statements (`thm:additive-base` at $k = 1$ and `lem:gadseq`
part (ii) when fewer than two vertices remain outside $\{v_0\} \cup \bigcup_{j \le i} V_j$) are
documented in `## Formalization Notes` with explicit formal counterexamples and adjusted formulations; all
main results (`thm:main`, `thm:pis2`, `thm:reduced-upper`, `lem:step`, and `lem:reduced-upper-2`)
hold verbatim. The two unproved open problems in Section 5 (`Question` on $f(\mathbb{Z}_p^k) = O(pk)$
and `Conjecture` on $h_p(2) \le 2p + C$) are not proved in the paper and are not formalized.

## Module Structure

| Module | Contents | Source sections |
|:--- |:--- |:--- |
| `Papers.arxiv_2306_09033.Defs` | Complete loopless digraphs, directed path/cycle weights, $f(A)$, $f_p(k)$, reduced multisets, $h_p(k)$, sumset stabilizers, gadgets, and `obs:reduced` (i)–(iv) | Sections 1–3 (`zero-cycle4.tex:180-346`) |
| `Papers.arxiv_2306_09033.Reduced` | `obs:reduced` (iv)–(viii), Edmonds' matroid packing theorem (`thm:matroid`) and vector-space multiset corollary (`cor:matroid`), Alon–Linial–Meshulam additive basis theorem (`thm:additive-base`, counterexample + repairs), and `thm:reduced-upper` | Section 2 (`zero-cycle4.tex:226-334`) |
| `Papers.arxiv_2306_09033.Gadgets` | `lem:sigmall`, `lem:zero-vertex`, universal bound $f(A) \le 6\lvert A\rvert$, Section 1 lower bound $f_p(k) > (p-1)k$, useful/reduced gadget sequences, and `lem:gadseq` (parts (i)–(ii), counterexample + adjusted formulation) | Sections 1 & 3 (`zero-cycle4.tex:202, 337-455`) |
| `Papers.arxiv_2306_09033.MainProof` | Claims `cl:m1`, `cl:z-size`, `cl:Z-edges`, inductive step `lem:step`, and main theorems `thm:main` and `thm:pis2` | Sections 1 & 4 (`zero-cycle4.tex:190-200, 457-616`) |
| `Papers.arxiv_2306_09033.Appendix` | Combinatorial Nullstellensatz equipartition lemma (`lem:polynomial`), greedy line-count and inductive claims (`cl:m-bound`, `cl:non-zero`), and `lem:reduced-upper-2` | Section 5 & Appendix A (`zero-cycle4.tex:628-630, 650-751`) |
| `Papers.arxiv_2306_09033` | Top-level export importing all five modules | — |

## Main Results

All declarations live in `namespace Papers.arxiv_2306_09033`:

- **Theorem 1.1 (`thm:main`)** — `fp_le_main`: for every prime $p$ and integer $k \ge 1$,
  $f_p(k) \le 600 p \cdot k (\log_2 (10k))^2$.
- **Theorem 1.2 (`thm:pis2`)** — `fp_two_le` (and `fp_two_le_of_one_le`): for every integer
  $k \ge 2$ (and in fact $k \ge 1$), $f_2(k) \le 600 k \log_2(2k)$.
- **Section 1 lower bound** (`zero-cycle4.tex:202`) — `fp_gt_mul_pred`, `fp_ge_mul_pred`:
  $(p - 1)k < f_p(k)$ (hence $(p - 1)k \le f_p(k)$) for every prime $p$ and $k \ge 1$.
- **Theorem 2.1 (`thm:reduced-upper`)** — `hp_le_upper`: for every prime $p$ and integer $k \ge 1$,
  $h_p(k) \le (p - 1)(\log_2 k + 1)k$.
- **Observation 2.2 (`obs:reduced`)** — `IsReduced.zero_notMem`,
  `exists_reduced_subset_subsumFinset_eq`, `IsReduced.mono`, `IsReduced.map_linearMap_of_injective`,
  `hp_add_le`, `hp_one`, `isReduced_zmod_two_iff`, `hp_two`, `hp_ge_mul_pred`.
- **Theorem 2.3 & Corollary 2.4 (`thm:matroid`, `cor:matroid`)** — `edmonds_matroid_packing`,
  `multiset_exists_disjoint_bases_iff`.
- **Theorem 2.5 (`thm:additive-base`)** — `additive_base_of_two_le`, `additive_base_of_one_le`,
  and boundary counterexample `additive_base_counterexample_k_one`.
- **Lemmas 3.2–3.4 (`lem:sigmall`, `lem:zero-vertex`, `lem:gadseq`)** —
  `hasZeroSumCycle_of_subsumFinset_eq_univ`, `exists_weighting_zero_out_edges`,
  `useful_edge_weight_mem_stabilizer`, `useful_dim_strict_decreasing`,
  `useful_dim_strict_decreasing_of_card`, and boundary counterexample
  `gadseq_strict_decreasing_counterexample`.
- **Lemma 4.1 (`lem:step`) and Claims 4.2–4.4 (`cl:m1`, `cl:z-size`, `cl:Z-edges`)** —
  `fp_le_step`, `exists_slow_drop_index`, `card_badVerts_le`,
  `edge_weight_mem_stab_of_notMem_badVerts`.
- **Lemma 5.2 (`lem:reduced-upper-2`) and Appendix A (`lem:polynomial`, `cl:m-bound`, `cl:non-zero`)** —
  `hp_two_dim_lt`, `two_mul_hp_two_lt`, `subsumFinset_eq_univ_of_equipartition_sum_ne_zero`.

## Build

```bash
lake build
```
