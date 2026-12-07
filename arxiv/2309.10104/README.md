# Formalization of arXiv:2309.10104 — *Strong greedoid structure of $r$-removed $P$-orderings*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Dmitrii Krachun and Rozalina Mirgalimova, *Strong greedoid structure of $r$-removed $P$-orderings* ([arXiv:2309.10104v1](https://arxiv.org/abs/2309.10104v1), September 2023; subsequently published in *The Electronic Journal of Combinatorics*, 2024)
- **Source**: `main.tex` (arXiv:2309.10104v1)
- **Module root**: `Papers.arxiv_2309_10104` (all declarations live in `namespace Papers.arxiv_2309_10104.UltraTriple`)
- **Reused `PaperLib` foundations**:
  - `PaperLib.Combinatorics.Matroid.Greedoid.Strong` (`PaperLib.Greedoid.IsStrongGreedoid`, KLS axiom equivalence, strong augmentation bridge)
- **Verification**: `0` errors, `0` warnings, `0` `sorry`s, standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All mathematical discrepancies and typographical slips found in
`main.tex` (*Strong greedoid structure of $r$-removed
$P$-orderings*, Dmitrii Krachun and Rozalina Mirgalimova, arXiv:2309.10104v1) are documented below: (1) exact source location, (2) mathematical explanation of the
counterexample, (3) compiling Lean 4 counterexample satisfying all remaining original hypotheses,
and (4) sharp amended theorem(s).

---

### 1. Insufficient single-set `(S2)` condition in Property `(S)` for general perimeters (Section 5, Definition 9, lines 413–422)

1. **Source location**: `main.tex`, Section 5 ("Other perimeters"), lines 413–426, Definition 9.
2. **Counterexample explanation**: Line 413 states that tracking the proofs of Theorems 1, 2, and 3 uses only properties `(S1)` and `(S2)` of Definition 9:
   - `(S1)`: $\operatorname{dist}(C, x) + \operatorname{dist}(C \cup \{x\}, y) = \operatorname{dist}(C, y) + \operatorname{dist}(C \cup \{y\}, x)$ for $x, y \in E \setminus C$.
   - `(S2)`: if $d(c_i, x) \le d(c_i, y)$ for all $c_i \in C$, then $\operatorname{dist}(C, x) \le \operatorname{dist}(C, y)$.

   However, the projection step in Proposition 3, Theorem 1, Theorem 2, Lemma 2, and Theorem 3 compares $\operatorname{dist}(V, v)$ against $\operatorname{dist}(C, v)$ where $V = \{v_1, \dots, v_n\} = \operatorname{proj}(C \to A)$ and $C = \{c_1, \dots, c_n\}$ are two **distinct** equicardinal subsets satisfying $d(v_i, v) \le d(c_i, v)$ for all $i$. Single-set `(S2)` cannot compare $\operatorname{dist}$ across distinct subsets $V \ne C$.

   Explicitly, on `E = Fin 5` with `w ≡ 0`, the ultra triple distance `d5` realizing the cluster hierarchy `{0, 1} @ -100`, `{2} @ -10`, `{3} @ -5`, `{4} @ 0`, and the discrete-gradient distance `dist5 C x := 1_{(|insert x C| = 3 ∧ 3,4 ∈ insert x C)} - 1_{(|C| = 3 ∧ 3,4 ∈ C)}`:
   - `dist5` satisfies `(S1)` trivially (both sides equal `1_{(|insert y (insert x C)| = 3 ∧ ...)} - 1_{(|C| = 3 ∧ ...)}`).
   - `dist5` satisfies single-set `(S2)`: if $d_5(c, x) \le d_5(c, y)$ for all $c \in C$ ($|C| = 2$) and `insert x C` triggers `{3, 4}` of size $3$, every element of `C` forces $y$ to retain or match `{3, 4}` (e.g., if $4 \in C$ and $x = 3$, any $c \in C \setminus \{4\}$ has $d_5(c, 3) \le -5$ while $d_5(c, y) = 0$ would be needed if $y = 4 \in C$, impossible; if $c \ne 3$ and $y \ne 3$, $d_5(c, y) \le d_5(c, 3)$ forces $y = 3$ or a contradiction).
   - Yet `[0, 1, 2]` is a greedy permutation of `Fin 5` whose 3-prefix `{0, 1, 2}` has perimeter `0 < 1 = per({2, 3, 4})`, violating Theorem 1; `A = {2, 3, 4}` and `B = {0, 1}` violate Lemma 2's swap inequality for every `u ∈ A \ B`; and the maximum-perimeter sets violate Theorem 3 (strong greedoid exchange fails at `A = {2, 3, 4}` and `B = {0, 1}`).
3. **Compiling Lean counterexamples** (`Papers/arxiv_2309_10104/PropertyS.lean`):
   - `Papers.arxiv_2309_10104.UltraTriple.isUltraTriple_d5`
   - `Papers.arxiv_2309_10104.UltraTriple.isPropertyS_dist5`
   - `Papers.arxiv_2309_10104.UltraTriple.not_isStrongPropertyS_dist5`
   - `Papers.arxiv_2309_10104.UltraTriple.greedy_fin5_not_hasMaxSetPerim`
   - `Papers.arxiv_2309_10104.UltraTriple.not_setPerim_swap_ineq_dist5`
   - `Papers.arxiv_2309_10104.UltraTriple.not_isStrongGreedoid_maxSetPerim_dist5`
4. **Sharp amended theorems** (`Papers/arxiv_2309_10104/PropertyS.lean` and `Papers/arxiv_2309_10104/RemovedPerimeter.lean`):
   - Strengthen `(S2)` to equicardinal-pair monotonicity `IsStrongPropertyS` (`mono_pair` over pairs of embeddings `c₁, c₂ : Fin n ↪ E`).
   - Proved unconditionally for `removedDist` (`IsStrongPropertyS.removedDist` under `IsUltraTriple E d` alone, so all $r$-removed perimeter results in `RemovedPerimeter.lean` require no extra hypotheses) and for `sortedSumDist` (`IsStrongPropertyS.sortedSumDist`), yielding repaired general Theorems 1, 2, Lemma 2, and Theorem 3:
     - `Papers.arxiv_2309_10104.UltraTriple.IsStrongPropertyS.listProj_le`
     - `Papers.arxiv_2309_10104.UltraTriple.IsGreedyPerm.hasMaxSetPerim_take`
     - `Papers.arxiv_2309_10104.UltraTriple.IsGreedyPerm.setPerim_take_eq_of_isListProj`
     - `Papers.arxiv_2309_10104.UltraTriple.greedy_increment_invariant`
     - `Papers.arxiv_2309_10104.UltraTriple.exists_isGreedyPerm_prefix_of_hasMaxSetPerim`
     - `Papers.arxiv_2309_10104.UltraTriple.setPerim_swap_ineq`
     - `Papers.arxiv_2309_10104.UltraTriple.isStrongGreedoid_maxSetPerim`

---

### 2. Insufficient single-set `(S2)` (and `C = ∅` boundary) in the $p$-adic converse Lemma (Section 5, Lemma 4, lines 453–488)

1. **Source location**: `main.tex`, Section 5 ("Other perimeters"), Lemma 4 (lines 453–488).
2. **Counterexample explanation**:
   - **Failure of literal `(S2)` (`IsPropertyS`)**: Lemma 4 assumes `dist` on $(\mathbb{Z}, w, -\nu_p)$ ($p > 2$) depends only on the multiset of distances and satisfies literal Property `(S)` (Definition 9), and at line 487 claims that $f_m(\ell_2) \ge f_m(\ell_1)$ follows from $g_m(\ell_1, \dots, \ell_1, \ell_2) \ge g_m(\ell_1, \dots, \ell_1, \ell_1)$ by `(S2)`. However, in any ultrametric space, for $m \ge 2$ and $\ell_1 < \ell_2$, **no** single $m$-element set $C = \{c_1, \dots, c_m\}$ and points $x, y \in E \setminus C$ can simultaneously realize the distance multiset $\{\ell_1, \dots, \ell_1\}$ from $x$ and $\{\ell_1, \dots, \ell_1, \ell_2\}$ from $y$: the triangle $(x, y, c_m)$ forces $d(x, y) \ge \ell_2$, whereas $(x, y, c_1)$ forces $d(x, y) \le \ell_1$.
     Moreover, the conclusion itself is false under `IsPropertyS`: for any prime $p$ (in particular $p = 3 > 2$), defining $\operatorname{badPadicDist}(C, x) := \operatorname{dist}_f(C, x)$ with non-monotone weights $f_1(t) = 2t$, $f_2(t) = -t$, $f_n(t) = 0$ ($n \ge 3$):
     - $\operatorname{badPadicDist}$ satisfies `(S1)` (by `sortedSumDist_swap_eq`, which requires no monotonicity of $f$), vanishes at $C = \emptyset$, and depends solely on the multiset of distances.
     - $\operatorname{badPadicDist}$ satisfies single-set `(S2)` (`IsPropertyS`): whenever $d(c, x) \le d(c, y)$ for all $c \in C$ ($x \ne y$, $z = d(x, y)$), ultrametricity forces every $c \in C$ with $d(c, x) \le z$ to satisfy $d(c, y) = z$, and every $c \in C$ with $d(c, x) > z$ to satisfy $d(c, y) = d(c, x)$. Cancelling the common tail $> z$ leaves $k = |\{c \in C : d(c, x) \le z\}|$ elements, where $\operatorname{badPadicDist}(C, y) - \operatorname{badPadicDist}(C, x)$ is $0$ for $k = 0$, $2(z - d_0) \ge 0$ for $k = 1$, and $(2z - z) - (2 d_0 - d_1) = (z - d_0) + (d_1 - d_0) \ge 0$ for $k \ge 2$ ($d_0 \le d_1 \le z$).
     - Yet any `sortedSumDist` representation `(f_n)` matching $\operatorname{badPadicDist}$ on nonempty sets must satisfy $f_1(0) = 0$, $f_1(-1) = -2$, $f_2(0) = 0$, and $f_2(-1) = 1$, contradicting monotonicity of $f_2$.
   - **Boundary at $C = \emptyset$**: If $\operatorname{dist} \equiv \operatorname{dist}_f$ is asserted across all finite subsets including $C = \emptyset$ (whereas Lemma 4's proof indexes $g_n$ only for $n \ge 1$, matching Definition 2's restriction to non-empty $C$), the constant distance `constOneDist C x := 1` satisfies `IsStrongPropertyS` and multiset-dependence everywhere and matches `sortedSumDist` with $f_1 \equiv 1$, $f_{n \ge 2} \equiv 0$ on all nonempty $C$, while failing `constOneDist ∅ x = 1 ≠ 0 = sortedSumDist d f ∅ x`.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2309_10104/PadicConverse.lean`):
   - `Papers.arxiv_2309_10104.UltraTriple.isPropertyS_badPadicDist`
   - `Papers.arxiv_2309_10104.UltraTriple.not_exists_monotone_sortedSumDist_eq_badPadicDist`
   - `Papers.arxiv_2309_10104.UltraTriple.not_lemma4_literal_p3`
   - `Papers.arxiv_2309_10104.UltraTriple.isStrongPropertyS_constOneDist`
   - `Papers.arxiv_2309_10104.UltraTriple.not_exists_sortedSumDist_eq_constOneDist`
4. **Sharp amended theorems** (`Papers/arxiv_2309_10104/PadicConverse.lean`):
   - `Papers.arxiv_2309_10104.UltraTriple.exists_monotone_sortedSumDist_eq_of_nonempty` (under `IsStrongPropertyS`, exact for all nonempty `C` with `x ∉ C`, zero extra hypotheses)
   - `Papers.arxiv_2309_10104.UltraTriple.exists_monotone_sortedSumDist_eq` (extending to `C = ∅` under `hempty : ∀ x : ℤ, dist ∅ x = 0`)

---

### 3. Reversed inequality typo in Lemma 2 proof (Section 4, Lemma 2, line 394)

1. **Source location**: `main.tex`, Section 4 ("Strong greedoid of maximum perimeter sets"), proof of Lemma 2, line 394.
2. **Counterexample explanation**: After subtracting $\operatorname{per}_r(A \setminus u) + \operatorname{per}_r(B) + w(u)$ from both sides of $\operatorname{per}_r(A \setminus u) + \operatorname{per}_r(B \cup u) \ge \operatorname{per}_r(A) + \operatorname{per}_r(B)$, the equivalent inequality is $\operatorname{dist}_r(A \setminus u, u) \le \operatorname{dist}_r(B, u)$ (which follows directly from Proposition 3 applied to $A \setminus u = \operatorname{proj}(B \to A)$ and $u$). Line 394 prints the reversed direction $\operatorname{dist}_r(B, u) \le \operatorname{dist}_r(A \setminus u, u)$, which is false: on `E = Fin 3` with `finThreeUltraDist` (`d 0 1 = -1`, `d 0 2 = d 1 2 = 0`), `r = 0`, `A = {0, 1}`, `B = {2}`, we have `|A| = |B| + 1`, and for **every** $u \in A \setminus B = \{0, 1\}$, $\operatorname{dist}_0(B, u) = 0 > -1 = \operatorname{dist}_0(A \setminus u, u)$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2309_10104/PadicConverse.lean`):
   - `Papers.arxiv_2309_10104.UltraTriple.not_printed_lemma_greedoid_ineq_fin3`
4. **Sharp amended theorems**:
   - `Papers.arxiv_2309_10104.UltraTriple.IsStrongPropertyS.listProj_le` (`Papers/arxiv_2309_10104/PropertyS.lean`)
   - `Papers.arxiv_2309_10104.UltraTriple.setPerim_swap_ineq` (`Papers/arxiv_2309_10104/PropertyS.lean`)
   - `Papers.arxiv_2309_10104.UltraTriple.removedSetPerim_swap_ineq` (`Papers/arxiv_2309_10104/RemovedPerimeter.lean`)

---

### 4. Minor typographical domain notation in Definition 1 (Section 2, line 132)

1. **Source location**: `main.tex`, Section 2 ("Basic definitions and constructions"), Definition 1 (line 132).
2. **Note**: Line 132 prints $w : R \to \mathbb{R}$ for the weight function of an ultra triple $(E, w, d)$, a clear typographical slip for $w : E \to \mathbb{R}$ (compare line 103, *"weight function $w : E \to \mathbb{R}$"*). Formalized faithfully with `w : E → ℝ`.

## Source & Attribution

- **Title**: *Strong greedoid structure of $r$-removed $P$-orderings*
- **Author(s)**: Dmitrii Krachun, Rozalina Mirgalimova
- **Copyright**: Copyright © 2023 Dmitrii Krachun, Rozalina Mirgalimova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.10104v1 (`arXiv:2309.10104v1`, submitted 2023-09-18)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Highlights

All paper declarations reside in `namespace Papers.arxiv_2309_10104.UltraTriple`.

1. **Ultra Triples & Ordered Set Projections (`UltraTriple.lean`)**:
   - Models ultra triples via the mixin `IsUltraTriple (E : Type*) (d : E → E → ℝ)` (allowing arbitrary negative real distances and leaving the diagonal unconstrained), point-to-set projections `projSet`, and iterative list projections `IsListProj` / `listProj`.
   - Proves projection distance contraction (`IsUltraTriple.dist_proj_le`) and prefix disjointness (`IsListProj.disjoint_sdiff_take`, `IsListProj.disjoint_sdiff`), with non-vacuity and non-tautology witnesses on `Fin 3` (`finThreeUltraDist`).
2. **$r$-Removed Distances (`RemovedDist.lean`)**:
   - Formalizes `removedDist` directly on `Finset E` subset sums of size `C.card - r` (guarded to `0` when `C.card ≤ r`), proves the sorted-list drop equivalence `removedDist_eq_sum_drop_sort` and monotone composition `sum_drop_sort_map_monotone`, projection monotonicity `IsUltraTriple.removedDist_isListProj_le`, and the adjacent-swap identity `(S1)` `IsUltraTriple.removedDist_swap_eq`.
3. **Property `(S)`, Strong Property `(S)`, General Perimeters & Note 1 (`PropertyS.lean`)**:
   - Formalizes both literal Property `(S)` (`IsPropertyS`, with single-set `(S2)`) and the repaired equicardinal condition Strong Property `(S)` (`IsStrongPropertyS`, with `mono_pair`).
   - Proves general permutation invariance equivalence (`orderedPerim_perm_iff_swap_eq`), greedy maximality (`IsGreedyPerm.hasMaxSetPerim_take`), increment invariance (`greedy_increment_invariant`), max-perimeter prefix completion (`exists_isGreedyPerm_prefix_of_hasMaxSetPerim`), exchange inequality (`setPerim_swap_ineq`), strong greedoid formation (`isStrongGreedoid_maxSetPerim`), and `IsStrongPropertyS.sortedSumDist` for monotone-weighted sorted distance sums.
   - Disproves literal `IsPropertyS` sufficiency on `Fin 5` (`d5`, `dist5`, `greedy_fin5_not_hasMaxSetPerim`, `not_setPerim_swap_ineq_dist5`, `not_isStrongGreedoid_maxSetPerim_dist5`).
4. **Unconditional $r$-Removed Perimeters & Strong Greedoids (`RemovedPerimeter.lean`)**:
   - Specializes the Strong Property `(S)` framework to `removedDist d r` via `IsStrongPropertyS.removedDist` under `IsUltraTriple E d` alone: permutation-invariant `removedSetPerim`, `r = 0` unordered-pair decomposition (`removedSetPerim_zero` via `sym2PairDist`), Theorems 1 and 2, Remark 2 (`removedSetPerim_take_eq_of_isListProj`), Corollary 1.1 (`removed_greedy_increment_invariant`), Lemma 2 (`removedSetPerim_swap_ineq`), and Theorem 3 (`isStrongGreedoid_removedMaxPerim`), together with the joint non-vacuity witness on `Fin 4` (`witness_d4_joint`).
5. **Dedekind Domain Specializations (`DedekindDomain.lean`)**:
   - Formalizes `dedekindVal` and `dedekindDist v h` ($d_{P,h}(a,b) = -\max(h, \nu_P(a - b))$) for any Dedekind domain `D` and nonzero prime ideal (`HeightOneSpectrum D` and `[P.IsPrime] (hP : P ≠ ⊥)`), proves `isUltraTriple_dedekindDist`, and specializes Corollary 1.1, Theorems 1–3, and Bhargava's $r$-removed $P$-ordering invariance, witnessed on `(ℤ, 3ℤ)` (`S3 = {0, 3, 9, 27}`, `witness_dedekind_int3_joint`).
6. **$p$-Adic Converse & Note 2 (`PadicConverse.lean`)**:
   - Formalizes `padicNegDist p` on `ℤ`, proves `isUltraTriple_padicNegDist`, and establishes the odd-prime (`2 < p`) triangle realization lemma (`exists_triangle_padicNegDist_eq`).
   - Proves the amended Lemma 4 converse under `IsStrongPropertyS` on nonempty subsets (`exists_monotone_sortedSumDist_eq_of_nonempty`) and on all subsets assuming `∀ x, dist ∅ x = 0` (`exists_monotone_sortedSumDist_eq`), alongside the `p = 3, r = 1` witness `witness_padicConverse_removedDist_three`.
   - Exhibits compiling counterexamples for Note 2 (`badPadicDist`, `not_lemma4_literal_p3`), `C = ∅` boundary sharpness (`constOneDist`), and the printed Lemma 2 inequality typo (`not_printed_lemma_greedoid_ineq_fin3`).

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Module(s) | Key Declarations (in `Papers.arxiv_2309_10104.UltraTriple`) |
|:--- |:--- |:--- |
| Sec. 2, Defs. 1, 5, 6; Props. 1–2 | `UltraTriple.lean` | `IsUltraTriple`, `projSet`, `IsListProj`, `listProj`, `IsUltraTriple.dist_proj_le`, `IsListProj.disjoint_sdiff_take`, `finThreeUltraDist` |
| Sec. 2–3, Def. 2 ($\operatorname{dist}_r$); Prop. 3; Lemma 1 (adjacent-swap identity) | `RemovedDist.lean` | `removedDist`, `removedDist_eq_sum_drop_sort`, `sum_drop_sort_map_monotone`, `IsUltraTriple.removedDist_isListProj_le`, `IsUltraTriple.removedDist_swap_eq`, `removedDist_le_of_forall_le` |
| Sec. 4, Def. 8 (Strong / Gauss Greedoids) | `PaperLib/Combinatorics/Matroid/Greedoid/Strong.lean` | `PaperLib.Greedoid.IsStrongGreedoid`, `PaperLib.Greedoid.isStrongGreedoid_iff_kls_axioms`, `PaperLib.Greedoid.isStrongGreedoid_of_forall_le_card_exists` |
| Sec. 5, Def. 9; Rem. 4; Lemma 3; Note 1 | `PropertyS.lean` | `IsPropertyS`, `IsStrongPropertyS`, `IsStrongPropertyS.removedDist`, `orderedPerim_perm_iff_swap_eq`, `sortedSumDist`, `IsStrongPropertyS.sortedSumDist`, `IsGreedyPerm.hasMaxSetPerim_take`, `greedy_increment_invariant`, `exists_isGreedyPerm_prefix_of_hasMaxSetPerim`, `setPerim_swap_ineq`, `isStrongGreedoid_maxSetPerim`, `isPropertyS_dist5`, `greedy_fin5_not_hasMaxSetPerim` |
| Sec. 3–4, Defs. 3, 4, 7; Lemma 1; Rem. 1, 2; Thms. 1–3; Cor. 1.1; Lemma 2 | `RemovedPerimeter.lean` | `removedOrderedPerim`, `removedOrderedPerim_eq_of_perm`, `removedSetPerim`, `sym2PairDist`, `removedSetPerim_zero`, `IsGreedyRemovedPerm`, `HasMaxRemovedPerim`, `IsGreedyRemovedPerm.hasMaxRemovedPerim_take`, `removed_greedy_increment_invariant`, `exists_isGreedyRemovedPerm_prefix_of_hasMaxRemovedPerim`, `removedSetPerim_swap_ineq`, `isStrongGreedoid_removedMaxPerim`, `witness_d4_joint` |
| Sec. 3, Rem. 3 & Bhargava specializations | `DedekindDomain.lean` | `dedekindVal`, `dedekindDist`, `isUltraTriple_dedekindDist`, `dedekind_removed_greedy_increment_invariant`, `dedekind_removed_greedy_increment_invariant_of_isPrime`, `dedekind_greedy_hasMaxRemovedPerim`, `dedekind_exists_isGreedyRemovedPerm_prefix`, `dedekind_isStrongGreedoid_removedMaxPerim`, `witness_dedekind_int3_joint` |
| Sec. 5, Lemma 4 (lines 453–488); Note 2; Lemma 2 typo (line 394) | `PadicConverse.lean` | `padicNegDist`, `isUltraTriple_padicNegDist`, `exists_triangle_padicNegDist_eq`, `exists_monotone_sortedSumDist_eq_of_nonempty`, `exists_monotone_sortedSumDist_eq`, `isPropertyS_badPadicDist`, `not_lemma4_literal_p3`, `not_exists_sortedSumDist_eq_constOneDist`, `not_printed_lemma_greedoid_ineq_fin3`, `witness_padicConverse_removedDist_three` |

## Module Breakdown

| Module | Role |
|:--- |:--- |
| `Papers/arxiv_2309_10104/UltraTriple.lean` | Ultra triples, point-to-set and ordered set projections (Propositions 1–2) |
| `Papers/arxiv_2309_10104/RemovedDist.lean` | $r$-removed distances, sorted-list bridge, projection monotonicity, adjacent-swap identity (Proposition 3, Lemma 1) |
| `Papers/arxiv_2309_10104/PropertyS.lean` | Property `(S)`, Strong Property `(S)`, general perimeters, sorted distance sums, and `Fin 5` separation counterexample |
| `Papers/arxiv_2309_10104/RemovedPerimeter.lean` | Unconditional $r$-removed perimeters, Theorems 1–3, Corollary 1.1, Lemma 2, and `Fin 4` witness |
| `Papers/arxiv_2309_10104/DedekindDomain.lean` | Dedekind domain valuations, Remark 3 / Bhargava specializations, and `(ℤ, 3ℤ)` witness |
| `Papers/arxiv_2309_10104/PadicConverse.lean` | $p$-adic realization, repaired Lemma 4 converse, literal `(S2)` & empty-set counterexamples, and Lemma 2 typo counterexample |
