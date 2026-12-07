# Blowups and Tops of Overlapping Iterated Function Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Louisa F. Barnsley and Michael F. Barnsley,
*Blowups and Tops of Overlapping Iterated Function Systems* (`arXiv:2302.10372v1`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Blowups and Tops of Overlapping Iterated Function Systems*
- **Author(s)**: Louisa F. Barnsley, Michael F. Barnsley
- **Copyright**: Copyright © 2023 Louisa F. Barnsley, Michael F. Barnsley (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.10372 (`arXiv:2302.10372v1`, latest version `v1`); arXiv math.DS (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers all mathematical definitions, lemmas, theorems, corollaries, and concrete
examples in Sections 2–5 of `arXiv:2302.10372v1` under standard Lean axioms:

| Paper Section | Lean Module | Formalized Content |
| :--- | :--- | :--- |
| Section 2 (Preliminaries) | [`Preliminaries.lean`](Papers/arxiv_2302_10372/Preliminaries.lean) | Invariant sets $S = F(S)$, inverse branches and compositions $f_{-\mathbf{j}\|n}$, Cantor address metric on $\Sigma$, forward orbits and periodic points, coding map $\pi : \Sigma \to A$, disjunctive sequences and points, equivalence of OSC and unbounded OSC, expansive maps and reverse IFSs. |
| Section 3 (Reverse IFS) | [`ReverseIFS.lean`](Papers/arxiv_2302_10372/ReverseIFS.lean) | Strichartz's theorem on invariant sets of reverse IFSs on proper discrete metric spaces (Theorem 1), Examples 1 & 2 (dyadic integers $\mathbb{Z}$ and the golden-ratio lattice strip), invariant sets of contractive invertible IFSs on $\mathbb{R}^n$ (Theorem 2), and the inverse IFS fast basin. |
| Section 4 (Fractal Blowups) | [`Blowups.lean`](Papers/arxiv_2302_10372/Blowups.lean) | Contractive similitude IFSs on $\mathbb{R}^n$, nested blowup levels $\mathcal{A}(\mathbf{k}\|l)$ and fractal blowups $\mathcal{A}(\mathbf{k})$, stopping-time partitions $\Pi_S(\mathbf{k}\|j)$, local finiteness and ball-intersection growth under the OSC (Theorem 3), and the Minkowski sum $\mathcal{A}(\overline{\mathbf{1}}) = A + D$ for homothety IFSs (Theorem 4). |
| Section 5.1 (Fractal Tops) | [`FractalTops.lean`](Papers/arxiv_2302_10372/FractalTops.lean) | Lexicographical top order on $\Sigma$, maximum of closed subsets (Lemma 1), top address map $\tau : A \to \Sigma$ and top code space $\Sigma_{\mathrm{top}}$, shift invariance $\Sigma_{\mathrm{top}} = \sigma(\Sigma_{\mathrm{top}})$ (Theorem 5), $\Sigma_{\mathrm{top},n}$, $\pi_{\mathrm{top}}$ shift inclusion (Lemma 2), prefix/suffix truncation closure (Lemma 3), reversible top addresses, and Examples 3 & 4. |
| Sections 5.2–5.3 (Top Blowups & Leaf IFS) | [`TopBlowups.lean`](Papers/arxiv_2302_10372/TopBlowups.lean) | Top tiles $\mathrm{tile}(\mathbf{i}\|k.\mathbf{t}\|k)$ and partial tilings $\Pi_{\mathrm{top}}(\mathbf{i}\|k)$, tile inclusion uniqueness (Lemma 4), cancelling/non-cancelling decomposition of $\Pi_{\mathrm{top}}(\mathbf{i}\|k+1)$ (Theorem 6), the $\overline{1}$ top tiling theorem (Theorem 7), full-space blowups $\mathcal{A}(\mathbf{i}) = \mathbb{R}^n$ for disjunctive sequences when $\mathrm{int}(A) \ne \emptyset$, and the two-dimensional overlapping leaf similitude IFS. |

## Formalization Notes

Where literal statements in `arXiv:2302.10372v1` (`strichartz-barnsleyF1.tex`) require mild
additional hypotheses or sharper formulations on overlapping systems, we prove both public
standard-Lean-axioms counterexamples to the literal formulations on genuine carriers and sharp
repaired theorems together with all downstream results:

1. **Section 3, Theorem 1 (`\label{theorem2}`, `strichartz-barnsleyF1.tex:240–269`,
   `arXiv:2302.10372v1`)**:
   The text states Theorem 1 for a reverse IFS on a locally compact discrete metric space $M$.
   Because a locally compact discrete metric space need not be *proper* (closed bounded balls need
   not be compact, cf. Strichartz 1998, §2, Theorem 2.1), scaling by $2$ and $4$ on the locally
   compact discrete spaces `DyadicPowers` ($\{2^n : n \in \mathbb{Z}\} \subseteq \mathbb{R}$) and
   `DyadicRays` ($\{(k \cdot 2^n, 2^n) : k \in \mathbb{N}, n \in \mathbb{Z}\} \subseteq
   \mathbb{R}^2$) has empty periodic point set $P = \emptyset$ while admitting nonempty (and on
   `DyadicRays`, infinitely many) invariant sets:
   `Papers.arxiv_2302_10372.not_exists_finset_periodicPointSet_univ_dyadicPowersRIFS` and
   `Papers.arxiv_2302_10372.infinite_setOf_isInvariantSet_dyadicRaysRIFS` in
   [`ReverseIFS.lean`](Papers/arxiv_2302_10372/ReverseIFS.lean). Adding `[ProperSpace M]` yields all conclusions
   unconditionally:
   `Papers.arxiv_2302_10372.isInvariantSet_iff_exists_finset_periodicPointSet`,
   `Papers.arxiv_2302_10372.exists_nonempty_isInvariantSet_iff_periodicPointSet_nonempty`, and
   `Papers.arxiv_2302_10372.finite_setOf_isInvariantSet_of_isReverseIFS`.

2. **Section 3, Example 2 (`strichartz-barnsleyF1.tex:277–290`, `arXiv:2302.10372v1`)**:
   For the golden-ratio lattice strip $M = \{(x, y) \in \mathbb{Z}^2 \mid \rho x \le y \le
   \rho x + 1\}$ with $t_1(x, y) = (-x - y, -x)$ and $t_2(x, y) = (1 - x - y, 1 - x)$, the paper
   states that *"These maps are expansive on $M$"*. In the induced Euclidean metric from
   $\mathbb{R}^2$, both $t_1$ and $t_2$ preserve Euclidean distance $1$ between $(0, 0)$ and
   $(0, 1)$, so single-step strict expansiveness does not hold in the Euclidean metric:
   `Papers.arxiv_2302_10372.dist_goldenStripMap_pt0_pt1`,
   `Papers.arxiv_2302_10372.not_isExpansive_goldenStripMap`, and
   `Papers.arxiv_2302_10372.not_isReverseIFS_goldenStripMap` in
   [`ReverseIFS.lean`](Papers/arxiv_2302_10372/ReverseIFS.lean). Sharp repairs proved in [`ReverseIFS.lean`](Papers/arxiv_2302_10372/ReverseIFS.lean)
   establish single-step Euclidean non-contraction (`dist_le_dist_goldenStripMap`), two-step
   Euclidean strict expansiveness with factor $\sqrt{2}$
   (`Papers.arxiv_2302_10372.isExpansiveWith_sqrt_two_comp_goldenStripMap`), single-step strict
   expansiveness with factor $\rho^{-1} = (\sqrt{5} + 1)/2$ in the expanding-eigendirection metric
   `goldenProjMetricSpace` (`Papers.arxiv_2302_10372.isReverseIFS_goldenProjMetricSpace`), and
   exact decomposition $M = \mathrm{forwardOrbit}((0, 0)) \cup \mathrm{forwardOrbit}((0, 1))$
   (`Papers.arxiv_2302_10372.forwardOrbit_goldenStripPt0_union_pt1`,
   `Papers.arxiv_2302_10372.isInvariantSet_univ_goldenStripMap`).

3. **Section 4, Theorem 3 (`\label{strichtheorem}`, `strichartz-barnsleyF1.tex:379, 394–406,
   451–465`, `arXiv:2302.10372v1`)**:
   - *Small-radius ball bound*: Theorem 3 states that the number of blowup pieces $\mathcal{G}_n$
     intersecting any ball of radius $R$ is at most a multiple of $R^n$. For $n \ge 1$ and
     $0 < R < 1$, $C R^n \to 0$ as $R \to 0^+$ while any ball centered at a point of a nonempty
     piece meets at least one piece:
     `Papers.arxiv_2302_10372.not_exists_piece_count_le_mul_pow_all_pos` and
     `Papers.arxiv_2302_10372.not_exists_dyadicCube_blowupPiece_le_mul_pow_all_pos` in
     [`Blowups.lean`](Papers/arxiv_2302_10372/Blowups.lean). The sharp volume-packing estimate holds as $C R^n$ for all
     $R \ge 1$ and $C (R + 1)^n$ for all $R \ge 0$:
     `Papers.arxiv_2302_10372.SimilitudeIFS.exists_blowupPiece_inter_ball_bound` and
     `Papers.arxiv_2302_10372.SimilitudeIFS.strichartz_blowup_theorem`.
   - *Stopping-time upper scaling factor*: Under the stopping-time condition
     $\eta^-(\mathbf{m}) < \eta(\mathbf{k}|l) \le \eta(\mathbf{m})$ (lines 451–453), the scaling
     factors of pieces in $\Pi_A(\mathbf{k}|l)$ lie in $(r^{a_{\max}}, 1] = (r_{\min}, 1]$ rather
     than $[r^{a_{\max}}, r]$ (lines 464–465): at $l = 1$, $\mathbf{m} = [k_0]$ yields $A$ itself
     with scaling ratio $1 > r_{\max}$
     (`Papers.arxiv_2302_10372.SimilitudeIFS.exists_stoppingCollection_scale_eq_one_gt_maxRatio`).

4. **Section 5.2, Example 4 (`strichartz-barnsleyF1.tex:775–779`, `arXiv:2302.10372v1`)**:
   For $f_1(x) = 2x/3$ and $f_2(x) = 1 - 2x/3$ on $[0, 1]$, the text states that *"each of the
   strings $\overline{1}, \overline{2}, \overline{12}, \overline{21}$ belongs to $\Sigma_{\mathrm{top}}$
   and is reversible."* Under the paper's fractal-top lexicographical ordering ($1 >_{\mathrm{top}}
   2$), $f_2^2([0, 1]) = [1/3, 7/9] \subseteq f_1([0, 1]) \cup f_2(f_1([0, 1]))$, so
   $22 \notin \Sigma_{\mathrm{top}, 2}$ and hence $\overline{2} \notin \Sigma_{\mathrm{top}}$ is
   not reversible:
   `Papers.arxiv_2302_10372.not_mem_truncatedTopAddressSet_example4IFS_one_one`,
   `Papers.arxiv_2302_10372.const_one_not_mem_topAddressSet_example4IFS`, and
   `Papers.arxiv_2302_10372.not_isReversibleTopSeq_example4IFS_const_one` in
   [`FractalTops.lean`](Papers/arxiv_2302_10372/FractalTops.lean). By contrast, $\overline{1}, \overline{12}, \overline{21}$
   do belong to $\Sigma_{\mathrm{top}}$ and are reversible:
   `Papers.arxiv_2302_10372.isReversibleTopSeq_example4IFS_const_zero`,
   `Papers.arxiv_2302_10372.isReversibleTopSeq_example4IFS_alt01`, and
   `Papers.arxiv_2302_10372.isReversibleTopSeq_example4IFS_alt10`.

5. **Section 5.2, Theorem 6 (`\label{strichgentheorem}`, `strichartz-barnsleyF1.tex:671, 800–810`,
   `arXiv:2302.10372v1`)**:
   - *Display index at line 671*: The first display for $\Pi_{\mathrm{top}}(\mathbf{i}|k)$ writes
     $\pi_{\mathrm{top}}(\mathbf{t}|(k+1))$ inside $f_{-\mathbf{i}|k}$, whereas lines 681–701,
     Lemma 4, Theorem 6, and Theorem 7 use depth $k$ ($\pi_{\mathrm{top}}(\mathbf{t}|k)$); we use
     depth $k$ throughout (`Papers.arxiv_2302_10372.topPartialTiling`).
   - *Unique child per parent*: Theorem 6 states that for any reversible $\mathbf{i} \in
     \Sigma_{\mathrm{top}}$, *"Each tile in $\Pi_{\mathrm{top}}(\mathbf{i}|k)$ contains exactly one
     child in $\Pi_{\mathrm{top}}(\mathbf{i}|k+1)$."* When $i_{k+1} \ne 1$, prepending $i_{k+1}$ to
     $p \in \Sigma_{\mathrm{top}, k}$ need not remain in $\Sigma_{\mathrm{top}, k+1}$, and a
     non-cancelling level-$(k+1)$ tile may lie inside a level-$k$ parent tile. On Example 3
     ($f_1(x) = 2x/3$, $f_2(x) = 2x/3 + 1/3$) along reversible $\overline{2} \in
     \Sigma_{\mathrm{top}}$, at $k = 1$ the parent tile $\mathrm{tile}(2.1) = [-1/2, 1/2]$ contains
     two distinct nonempty level-$2$ tiles $\mathrm{tile}(22.21) = (1/4, 1/2]$ and
     $\mathrm{tile}(22.12) = (-1/4, 1/4]$
     (`Papers.arxiv_2302_10372.example3IFS_const_one_level1_parent_contains_two_tiles`), while at
     $k = 3$ the parent tile $\mathrm{tile}(222.111)$ has zero cancelling children in
     $\Pi_{\mathrm{top}}(\overline{2}|4)$ because $2111 \notin \Sigma_{\mathrm{top}, 4}$
     (`Papers.arxiv_2302_10372.example3IFS_const_one_level3_parent_no_cancelling_child`).
     Sharp repaired versions proved in [`TopBlowups.lean`](Papers/arxiv_2302_10372/TopBlowups.lean) give the unconditional
     cancelling/non-cancelling decomposition
     (`Papers.arxiv_2302_10372.topPartialTiling_succ_eq_cancelling_union_noncancelling`),
     uniqueness under prepending closure (`Papers.arxiv_2302_10372.strichartz_topTiling_step_of_all_cons`),
     exact child-parent equality when $i_k = i_{\min}$
     (`Papers.arxiv_2302_10372.strichartz_topTiling_step_of_minTopIndex`, which powers Theorem 7
     unconditionally), and literal unique-tile containment under the Strong Open Set Condition
     (`Papers.arxiv_2302_10372.strichartz_topTiling_step_of_strongOSC`, instantiated in
     `Papers.arxiv_2302_10372.cantorReflectionSimilitudeIFS_strongOSC_topTiling_step`).

6. **Section 5.2, Disjunctive Blowup Remark (`strichartz-barnsleyF1.tex:881–882`,
   `arXiv:2302.10372v1`)**:
   The text notes *"if $\mathbf{i}$ is disjunctive then $\mathcal{A}(\mathbf{i}) = \mathbb{R}^n$."*
   Under the standing hypotheses of Subsection 5.2 (lines 638–644, without assuming
   $\mathrm{int}(A) \ne \emptyset$), if $\mathrm{int}(A) = \emptyset$—as in the middle-thirds
   Cantor IFS $f_1(x) = x/3$, $f_2(x) = x/3 + 2/3$ on $\mathbb{R}$—then $1/2 \notin
   \mathcal{A}(\mathbf{i})$ for every $\mathbf{i} \in \Sigma$, so $\mathcal{A}(\mathbf{i}) \ne
   \mathbb{R}^1$ (`Papers.arxiv_2302_10372.cantorThirdsSimilitudeIFS_fractalBlowup_ne_univ`).
   Adding $\mathrm{int}(A) \ne \emptyset$ gives the sharp theorem
   `Papers.arxiv_2302_10372.fractalBlowup_eq_univ_of_isDisjunctiveSeq_of_nonempty_interior`,
   instantiated unconditionally on `[0, 1]` in
   `Papers.arxiv_2302_10372.exists_isDisjunctiveSeq_dyadicCube_one_fractalBlowup_eq_univ`.
