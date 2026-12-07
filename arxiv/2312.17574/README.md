# Convergence of Remote Projections onto Convex Sets (`arXiv:2312.17574`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Petr A. Borodin and Eva Kopecká, *Convergence of remote projections onto
convex sets* (`arXiv:2312.17574`).

## Source & Attribution

- **Title**: *Convergence of remote projections onto convex sets*
- **Author(s)**: Petr A. Borodin, Eva Kopecká
- **Copyright**: Copyright © 2023 Petr A. Borodin, Eva Kopecká (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.17574 (`arXiv:2312.17574v1`); arXiv math.FA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, lemmas, propositions, theorems, corollaries, remarks, and examples in
`main.tex` are proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s, zero external megatheorems, and zero
conjecture axioms. In particular, the cited necessity theorem of Temlyakov (2002) used in
Theorem 1, the Borodin (2021) asymmetric-dictionary divergence construction used in Example 2, and
Kopecká's (2008) cone rotation lemma (Lemma A) are all proved directly in Lean under standard Lean
axioms.

One minor repairable wording discrepancy in Example 3 (literal
$\liminf_{n \to \infty} t_n > 0$ vs. $\limsup_{n \to \infty} t_n \ge 1/2 > 0$, which contradicts
Theorem 2 as literally written while the authors' construction proves $\limsup t_n \ge 1/2$) is
documented in [Formalization Notes](#formalization-notes), with both a formal disproof of the literal statement (and
standing-hypothesis non-vacuity witness) and a complete proof of the sharp repair.

## Module Map

| Module | Contents & Paper Correspondence |
| :--- | :--- |
| `Papers.arxiv_2312_17574.Defs` | Core definitions (`IsRemoteProjectionSeq`, `HasAttainedMaxDist`, `SatisfiesConditionT`, `IsQuasiSymmetric[At]`, `IsUniformlyQuasiSymmetric[At]`, `IsWeakInternalPoint`, `IsQuasiPeriodic`, `TendstoWeakly`, `HasPartialWeakLimit`), metric projection and weak-compactness infrastructure, condition `(T)` implications (`SatisfiesConditionT.of_not_summable_div`, `SatisfiesConditionT.not_summable_sq`), quasi-periodic weakness-parameter extraction (`exists_remoteProjection_params_of_quasiPeriodic`), and **Remark 1** (`remark_WGA_isHilbertDictionary`, `remark_WGA_remoteProjection_to_weakGreedy`). |
| `Papers.arxiv_2312_17574.TemlyakovStage` | Stage state machine, tree-indexed orthonormal system in $\ell^2(\mathbb{N})$, and rotation/jump dictionary vectors for Temlyakov's necessity construction (`[T02]`). |
| `Papers.arxiv_2312_17574.TemlyakovNecessity` | Necessity of condition `(T)` for the Weak Greedy Algorithm (`exists_weakGreedy_not_tendsto_zero_of_not_conditionT`) and for hyperplane remote projections (`exists_hyperplane_remoteProjection_not_convergent_of_not_conditionT`) in any infinite-dimensional real Hilbert space. |
| `Papers.arxiv_2312_17574.NormConvergence` | **Theorem 1** (`theorem1_i_to_ii`, `theorem1`, `theorem1_univ`), **Corollary 1.1** (`corollary_almostperiodic`), **Example 1** (`example_not_to_P_C_x_0`), and strictness of $\sum t_m/m = \infty \Rightarrow \text{(T)} \Rightarrow \sum t_m^2 = \infty$ (`conditionT_not_implies_not_summable_div`, `not_summable_sq_not_implies_conditionT`). |
| `Papers.arxiv_2312_17574.SymmetryConditions` | **Definition 1** single-radius equivalence (`isQuasiSymmetric_iff_exists_radius`, `isUniformlyQuasiSymmetric_iff_exists_radius`), **Remark 2** (`remark_quasisym`), and **Remark 3** (`remark_ball_norm_converges`, `remark_ball_limit_mem_and_rate`). |
| `Papers.arxiv_2312_17574.NonUniformSymmetry` | **Example 2** (`example_nunifsym`), proving that uniform quasi-symmetry cannot be weakened to pointwise quasi-symmetry in Theorem 1 in any infinite-dimensional real Hilbert space. |
| `Papers.arxiv_2312_17574.WeakConvergence` | **Theorem 2** (`theorem2`), **Corollary 2.1** (`corollary_walmostperiodic`), **Theorem 3** (`theorem3_i_to_ii`, `theorem3_ii_to_iii`, `theorem3_iii_to_i`, `theorem3`, `theorem3_univ`, `theorem3_unique_partialWeakLimit_in_inter`), and **Remark 4** (`remark_spanning_set`). |
| `Papers.arxiv_2312_17574.LemmaA` | **Lemma A** (`lemmaA_rotation_cone`, `lemmaA_dist_a_le`, `lemmaA_dist_b_le`), constructing the 3-dimensional convex closed rotation cone from Kopecká (2008). |
| `Papers.arxiv_2312_17574.WeakDivergence` | Disproof of literal **Example 3** (`example_weak_div_literal_liminf_false`, `example_weak_div_literal_filter_liminf_false`), standing-hypothesis non-vacuity witness (`example_weak_div_standing_nonvacuous`), and sharp repaired **Example 3** (`example_weak_div_repaired`). |
| `Papers.arxiv_2312_17574` | Public barrel re-exporting all modules above. |

## Formalization Notes

Source: Petr A. Borodin and Eva Kopecká, *Convergence of remote projections onto convex sets*,
`arXiv:2312.17574` (`main.tex`).

### 1. Example 3 (`main.tex:689,692-696,806`): $\liminf_{n \to \infty} t_n > 0$ vs. $\limsup_{n \to \infty} t_n \ge 1/2 > 0$

- **Location**: `main.tex`, lines 689, 692–696, and 806 (`arXiv:2312.17574`).
- **Discrepancy**: Example 3 states that in any infinite-dimensional real Hilbert space $H$ there exists a countable family of closed convex sets with nonempty intersection and a weakly divergent sequence of remote projections whose weakness parameters satisfy $\liminf_{n \to \infty} t_n > 0$ (and line 806 writes $\liminf_{n \to \infty} t_n \ge 1/2$ because the subsequence of projections $P_{2k}$ satisfies $t_n \ge 1/2$).
- **Why the literal wording fails**: If $\liminf_{n \to \infty} t_n > 0$, then there exist $\delta > 0$ and $N \in \mathbb{N}$ such that $t_n > \delta$ for all $n \ge N$. Consequently, every window $\{n, n+1, \dots, n+N\}$ contains an index $k$ with $t_k > \delta$, so the bounded-gap hypothesis of Theorem 2 (`main.tex:583-587`) holds (with $K = N$) and the sequence must converge weakly to a point in the intersection.
- **Formal disproof and non-vacuity**:
  - `Papers.arxiv_2312_17574.example_weak_div_literal_liminf_false` and `Papers.arxiv_2312_17574.example_weak_div_literal_filter_liminf_false` (`Papers/arxiv-2312.17574/WeakDivergence.lean`) formally disprove the literal $\liminf_{n \to \infty} t_n > 0$ statement under standard Lean axioms.
  - `Papers.arxiv_2312_17574.example_weak_div_standing_nonvacuous` exhibits an infinite-dimensional real Hilbert space ($\ell^2(\mathbb{N})$) confirming non-vacuity of the standing hypothesis.
- **Sharp repair**: The authors' construction (`main.tex:768-840`) produces infinitely many indices (the steps $P_{2k}$) with $t_n \ge 1/2$, which gives $\limsup_{n \to \infty} t_n \ge 1/2 > 0$ (and $\sum_{n=0}^\infty t_n^2 = \infty$), while the alternating-projection blocks in between have no uniform positive lower bound. This still establishes the intended sharpness of Theorems 2 and 3 (the bounded-gap condition in Theorem 2 cannot be relaxed to $\limsup_{n \to \infty} t_n > 0$, and Theorem 3 does not imply uniqueness of the weak limit). The sharp repaired statement is proved in `Papers.arxiv_2312_17574.example_weak_div_repaired`.

### 2. Implicit Hypotheses Clarified in Lean

- **Remark 1 (`remark_WGA_remoteProjection_to_weakGreedy`)**: Explicitly assumes each subspace $C_\beta$ is proper (`C β ≠ ⊤`) so that $C_\beta^\perp$ contains a unit vector when defining WGA dictionary elements at zero-projection steps.
- **Lemma A (`lemmaA_rotation_cone`)**: Explicitly assumes `LinearIndependent ℝ ![a, b]`, matching the paper's description of $D = \operatorname{span}\{a, b\}$ as a 2-dimensional plane (excluding $b = -a$, which cannot be rotated by a convex cone containing $0$).
