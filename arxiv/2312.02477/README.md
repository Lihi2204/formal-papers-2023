# Formalization of *Josephus Nim* (`arXiv:2312.02477`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every compiled definition, lemma, and theorem in *Josephus Nim* (`main.tex`, `arXiv:2312.02477v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using the shared impartial-game digraph and circular Josephus elimination carriers from `PaperLib`.

Two minor typographical discrepancies in the source preprint are logged in `## Formalization Notes` with machine-checked counterexamples and repairs (notably including $n = 0$ in Definition 1.5 of $\mathcal{G}_s$, without which Theorem 1.1 fails at $(2s, 0)$).

## Formalization Notes

The notes below record factual discrepancies observed between the literal text of
`main.tex` (`arXiv:2312.02477v1`) and the mathematically consistent
definitions and proofs formalized in `Papers.arxiv_2312_02477`.

1. **Definition 1.5 (`main.tex:97`) — Lower index of the union over $n$**:
   - **Literal source**: $\mathcal{G}_s = \left(\bigcup_{n=1}^{\infty} \mathcal{G}_{s,n}\right) \cup \mathcal{G}_{s,a} \cup \mathcal{G}_{s,b}$, starting the union at $n = 1$ instead of $n = 0$.
   - **Note**: Elsewhere in Definition 1.5 (`main.tex:82`), in Lemma 1.1(ii) (`main.tex:112, 116`), in the proof of Lemma 1.2(i.1) and (ii.1) (`main.tex:160, 285`), and in the proof of Lemma 1.4 (`main.tex:437, 441`), the index $n$ starts at $0$.
   - **Impact**: Omitting $n = 0$ drops $(2s, 0) \in \mathcal{G}_{s,0}$ (`gBlock s 0`), including $(0, 0)$ at $s = 0$, falsifying both Theorem 1.1 and Lemma 1.4 under the literal $n \ge 1$ formula.
   - **Machine-checked witness and repair**: `Papers.arxiv_2312_02477.gSetStartOne` models the literal $n \ge 1$ union, and `Papers.arxiv_2312_02477.two_mul_zero_notMem_gSetStartOne`, `Papers.arxiv_2312_02477.not_mem_gSetStartOne_iff_grundyValue_eq`, and `Papers.arxiv_2312_02477.not_lemma14_for_gSetStartOne` prove the corresponding refutations under standard Lean axioms. The formalization adopts the amended definition `Papers.arxiv_2312_02477.gSet` ($n \ge 0$), under which Lemmas 1.1–1.4 and Theorem 1.1 hold in full.

2. **Lemma 1.3 proof, Case (ii) (`main.tex:403–404`) — Target position of a first-pile move**:
   - **Literal source**: When $y < m$, the proof states that removing $m - y$ stones from the first pile moves from $(x, y)$ to $(x, m) = ((2s + 1) \cdot 2^n - 1 + m, m) \in \mathcal{G}_s$.
   - **Note**: Removing $m - y$ stones from the first pile changes the first coordinate rather than the second, producing $(x - (m - y), y) = ((2s + 1) \cdot 2^n - 1 + y, y)$, which lies in `gBlock s n ⊆ gSet s` since $0 \le y < m \le (2s + 1) \cdot 2^n - 1$. By contrast, $(x, m)$ is never reachable from $(x, y)$ when $y < m$.
   - **Machine-checked witness and repair**: `Papers.arxiv_2312_02477.not_adj_of_fst_eq_snd_lt` and `Papers.arxiv_2312_02477.lemma13_case_ii_counterexample_target` verify that $(x, m)$ is unreachable from $(x, y)$ for $y < m$ (specifically $(2, 1)$ from $(2, 0)$), while $(1, 0) \in \mathcal{G}_{0,1} \subseteq \mathcal{G}_0$ (`gBlock 0 1 ⊆ gSet 0`) is reachable. The statement of Lemma 1.3 holds as printed and is proved via $(x - (m - y), y)$ in `Papers.arxiv_2312_02477.exists_adj_mem_gSet_of_two_mul_le`.

3. **Lemma 2.2 (`main.tex:536–545`) — Explicit Definition 2.1 domain guard $s < v$**:
   - **Literal source**: The recurrences $F_s(2v) = 2F_s(v) - 1$ and $F_s(2v + 1) = 2F_s(v) + 1$ omit the range restriction on $v$ and $s$, implicitly inheriting Definition 2.1's domain $s \in \{0, 1, \dots, v - 1\}$ (`main.tex:510`).
   - **Formalization**: Since `josephusFromEnd` totalizes to `0` off-domain ($v \le s$), `josephusFromEnd_two_mul` and `josephusFromEnd_two_mul_add_one_step` explicitly assume `s < v` (and `josephusFromEnd_zero_two_mul` / `josephusFromEnd_zero_two_mul_add_one` assume `1 ≤ v`).

## Source & Attribution

- **Title**: *Josephus Nim*
- **Author(s)**: Shoei Takahashi, Hikaru Manabe, Aoi Murakami, Ryohei Miyadera
- **Copyright**: Copyright © 2023 Shoei Takahashi, Hikaru Manabe, Aoi Murakami, Ryohei Miyadera (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.02477 (`arXiv:2312.02477v1`); arXiv math.CO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All paper declarations live in `namespace Papers.arxiv_2312_02477` across four submodules in [Papers/arxiv_2312_02477/](Papers/arxiv_2312_02477/):

- [`Game.lean`](Papers/arxiv_2312_02477/Game.lean): Legal move set (`Papers.arxiv_2312_02477.moveSet`), canonical impartial game digraph (`Papers.arxiv_2312_02477.josephusNimDigraph : Digraph (ℕ × ℕ)`), reverse well-foundedness (`Papers.arxiv_2312_02477.josephusNimDigraph_wellFounded_flip`), out-local finiteness, Sprague–Grundy function (`Papers.arxiv_2312_02477.grundyValue` via `Digraph.grundy`), candidate Grundy partition sets (`gBlock`, `gEven`, `gOdd`, `gSet`), Lemma 1.1 (`mem_biUnion_gEven_of_le`, `mem_biUnion_gOdd_of_le`, `even_pair_mem_biUnion_gBlock`, `odd_pair_mem_biUnion_gBlock`, `le_and_lt_two_mul_of_mem_gEven_union_gOdd`), and pairwise disjointness (`gSet_disjoint`).
- [`GrundySet.lean`](Papers/arxiv_2312_02477/GrundySet.lean): Lemma 1.2 (`not_mem_gSet_of_adj`, `disjoint_moveSet_gSet`, `moveSet_inter_gSet_eq_empty`), Lemma 1.3 (`exists_adj_mem_gSet_of_two_mul_le`, `moveSet_inter_gSet_nonempty_of_two_mul_le`), Lemma 1.4 (`exists_adj_mem_gSet_of_lt_two_mul`, `exists_adj_mem_gSet_of_le_two_mul_sub_one`), Theorem 1.1 (`mem_gSet_iff_grundyValue_eq`, `gSet_eq_grundyValue_preimage`, `iUnion_gSet_eq_univ`), and P/N-position characterizations (`isPPosition_iff_mem_gSet_zero`, `isPPosition_iff_exists_gBlock_zero`, `isNPosition_iff_not_mem_gSet_zero`).
- [`Josephus.lean`](Papers/arxiv_2312_02477/Josephus.lean): Section 2 elimination sequence $e_r$ (`Papers.arxiv_2312_02477.listElimAt`, `Papers.arxiv_2312_02477.josephusElimSeq`) and from-the-end sequence $F_s(v) = e_{v - s}$ (`Papers.arxiv_2312_02477.josephusFromEnd`, matching `Nat.josephus v 2` at $s = 0$ via `josephusFromEnd_zero`), Lemma 2.1 (`josephusFromEnd_add`, `josephusFromEnd_two_mul_add_one`), Lemma 2.2 (`josephusFromEnd_two_mul`, `josephusFromEnd_two_mul_add_one_step`), Theorem 2.1 (`josephusFromEnd_two_pow_add`), Theorem 2.2 (`josephusFromEnd_eq_of_mem_gBlock`), and the P-position equivalence `isPPosition_iff_josephus_eq`.
- [`Errata.lean`](Papers/arxiv_2312_02477/Errata.lean): Counterexamples for the literal $n \ge 1$ variant `gSetStartOne` (`two_mul_zero_notMem_gSetStartOne`, `not_mem_gSetStartOne_iff_grundyValue_eq`, `not_lemma14_for_gSetStartOne`) and the Lemma 1.3 Case (ii) proof target (`not_adj_of_fst_eq_snd_lt`, `lemma13_case_ii_counterexample_target`), together with the joint non-vacuity check `nonvacuity_josephus_nim_witness`.

## Source-to-Lean Correspondence

| Compiled source item | Lean 4 declaration(s) | Notes |
|:--- |:--- |:--- |
| Defs 1.1–1.3 | `moveSet`, `josephusNimDigraph`, `grundyValue` | Built on `Digraph.grundy` (`PaperLib.Combinatorics.ImpartialGame.Grundy`) |
| Def 1.4 | `Digraph.IsPPosition`, `Digraph.IsNPosition`, `isPPosition_iff_mem_gSet_zero` | `PaperLib.Combinatorics.ImpartialGame.Remoteness` |
| Def 1.5 | `gBlock`, `gEven`, `gOdd`, `gSet` | Includes $n = 0$; see `## Formalization Notes` |
| Lemma 1.1 | `subset_biUnion_gEven`, `subset_biUnion_gOdd`, `even_pairs_subset_biUnion_gBlock`, `odd_pairs_subset_biUnion_gBlock`, `le_and_lt_two_mul_of_mem_gEven_union_gOdd` | Three parts (i)–(iii) |
| Lemma 1.2 | `not_mem_gSet_of_adj`, `disjoint_moveSet_gSet`, `moveSet_inter_gSet_eq_empty` | Internal stability of `gSet s` |
| Lemma 1.3 | `exists_adj_mem_gSet_of_two_mul_le`, `moveSet_inter_gSet_nonempty_of_two_mul_le` | Case (ii) move lands at $(x - (m - y), y)$; see `## Formalization Notes` |
| Lemma 1.4 | `exists_adj_mem_gSet_of_lt_two_mul`, `exists_adj_mem_gSet_of_le_two_mul_sub_one` | Guarded `p.1 < 2 * s` / `1 ≤ s ∧ p.1 ≤ 2 * s - 1` |
| Theorem 1.1 | `mem_gSet_iff_grundyValue_eq`, `gSet_eq_grundyValue_preimage` | Complete Grundy partition of $\mathbb{N} \times \mathbb{N}$ |
| Def 2.1 (`main.tex:507–511`) | `listElimAt`, `josephusElimSeq`, `josephusFromEnd`, `josephusFromEnd_zero` | Built on `List.josephusRound` / `Nat.josephus` (`PaperLib.Combinatorics.Enumerative.Josephus.Basic`) |
| Lemma 2.1 | `josephusFromEnd_add`, `josephusFromEnd_two_mul_add_one` | Base evaluations for $F_s$ |
| Lemma 2.2 | `josephusFromEnd_two_mul`, `josephusFromEnd_two_mul_add_one_step` | Under Def 2.1 domain $s < v$ |
| Theorem 2.1 | `josephusFromEnd_two_pow_add` | Closed form $F_s((2s + 1) \cdot 2^n + m) = 2m + 1$ |
| Theorem 2.2 | `josephusFromEnd_eq_of_mem_gBlock`, `isPPosition_iff_josephus_eq` | Links `gBlock s n` and P-positions to $F_s$ and `Nat.josephus` |
