# Periodicity of Joint Co-Tiles in $\mathbb{Z}^d$

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tom Meyerovitch, Shrey Sanadhya, and Yaar Solomon, *Periodicity of joint co-tiles in $\mathbb{Z}^d$* (`arXiv:2301.11255v4`, Discrete Analysis 2024:13, DOI `10.19086/da.125855`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies identified in the compiled LaTeX source `main.tex` (`arXiv:2301.11255v4`, Discrete Analysis 2024:13, Tom Meyerovitch, Shrey Sanadhya, and Yaar Solomon, *Periodicity of joint co-tiles in $\mathbb{Z}^d$*) together with their verified counterexamples and sharp amended statements in Lean 4.

---

### 1. Proposition 2.7 (density estimate display)

- **Source statement**: For $F \Subset \mathbb{Z}^d$ with $F \subseteq B_{n_0}$ and bounded $f : \mathbb{Z}^d \to \mathbb{R}$ satisfying $\mathbf{1}_F * f = 1$, the density estimate display in Proposition 2.7 claims that for $n > n_0$ and $C = |F|(\sup f - \inf f)$,
  $$|B_{n - n_0}| - C |B_{n + n_0} \setminus B_{n - n_0}| \le |F| \sum_{w \in B_n} f(w) \le |B_{n - n_0}| + C |B_{n + n_0} \setminus B_{n - n_0}|.$$
- **Note**: For a constant function $f \equiv c$, we have $C = |F|(\sup f - \inf f) = 0$, whereas $|F| \sum_{w \in B_n} f(w) = |B_n| > |B_{n - n_0}|$ whenever $n_0 \ge 1$ and $d \ge 1$.
- **Counterexample**: `Papers.arxiv_2301_11255.not_literal_zdBox_sub_sandwich_const_half` (`Mean.lean`), taking $d = 1$, $F = \{0, 1\} \subseteq B_1$, $f \equiv \tfrac{1}{2}$, and $n = 2$, where $|B_{n-n_0}| + C|B_{n+n_0} \setminus B_{n-n_0}| = 3 < 5 = |F| \sum_{w \in B_2} f(w)$.
- **Amended statements**: Both natural variants hold and yield the exact mean $1/|F|$ (`hasMean_inv_card_of_finsetIndConv_eq_one`):
  1. Centering at $|B_n|$ with $C = |F|(\sup f - \inf f)$ (`abs_card_mul_sum_zdBox_sub_card_le` in `Mean.lean`);
  2. Centering at $|B_{n - n_0}|$ with $C = |F| \sup |f|$ (`card_zdBox_sub_sandwich_of_finsetIndConv_eq_one` in `Mean.lean`).

---

### 2. Lemma 5.1

- **Source statement**: Given $g, g_1, \ldots, g_m : \Gamma_1 \to \Gamma_2$ with $\sum_{j=1}^m g_j = g$ where $g$ is a polynomial map of degree at most $r$ relative to a subgroup $\Gamma_0 \le \Gamma_1$, the lemma asserts that each $g_j$ is a polynomial map of degree at most $\max\{m - 1, r\}$ relative to $L = \bigcap_{1 \le i < j \le m} (\operatorname{stab}(g_i) + \operatorname{stab}(g_j)) \cap \Gamma_0$.
- **Note**: In the inductive step for $v = v_1 + v_2 \in L \le \Gamma_0$ with $v_1 \in \operatorname{stab}(g_1)$ and $v_2 \in \operatorname{stab}(g_2)$, the summand $v_2$ need not lie in $\Gamma_0$. Consequently, $D_{v_2} g$ is guaranteed to have degree at most $r$ (not $r - 1$) relative to $\Gamma_0$.
- **Counterexample**: `Papers.arxiv_2301_11255.not_literal_stabilizers_polynomials` (`WeylAction.lean`), taking $\Gamma_1 = \mathbb{Z}^2$, $\Gamma_2 = \mathbb{Z}$, $\Gamma_0 = \{0\} \times \mathbb{Z}$, $m = 2$, $r = 1$, $g_1(x, y) = y^2$, $g_2(x, y) = -(x - y)^2$, and $g = g_1 + g_2 = 2xy - x^2$. Then $g$ has degree $1$ relative to $\Gamma_0$, $\operatorname{stab}(g_1) + \operatorname{stab}(g_2) = \mathbb{Z}^2$, and $L = \Gamma_0$, yet $g_1$ has degree $2 > \max\{2 - 1, 1\} = 1$ relative to $\Gamma_0$.
- **Amended statements**:
  1. For arbitrary $\Gamma_0 \le \Gamma_1$, each $g_j$ has degree at most $r + m - 1$ relative to $L$ (`stabilizers_polynomials_rel` in `WeylAction.lean`);
  2. When $\Gamma_0 = \Gamma_1$ (or when $g = 0$), the sharp bound $\max\{m - 1, r\}$ holds (`stabilizers_polynomials_top`, `stabilizers_polynomials_zero` in `WeylAction.lean`), and the finite-index corollary used throughout Sections 5–6 (`stabilizers_polynomials_finiteIndex`) holds unchanged.

---

### 3. Theorem 1.8

- **Source statement**: Suppose $\mathbb{Z}^d$ is partitioned into $(d - 1)$-periodic subsets $A_1, \ldots, A_r \subset \mathbb{Z}^d$, where at least one $A_j$ is not $d$-periodic. Then there exists a rank-$(d - 1)$ subgroup $\Gamma \le \mathbb{Z}^d$ such that $A_j + \Gamma = A_j$ for all $1 \le j \le r$.
- **Note**: In the proof in Section 6, subsets whose stabilizer intersection has rank at least $d - 1$ are merged into unions so that distinct merged pieces have pairwise finite-index stabilizer sums; Lemma 6.1 then implies every *merged* piece is $d$-periodic. However, two non-$d$-periodic $(d - 1)$-periodic subsets sharing a rank-$(d - 1)$ direction can merge into a $d$-periodic union, so Lemma 6.1 does not contradict the hypothesis that an *original* piece $A_j$ is not $d$-periodic.
- **Counterexample**: `Papers.arxiv_2301_11255.not_literal_nice_corollary` (`NiceCorollary.lean`), taking $d = 2$ and the partition of $\mathbb{Z}^2$ into four $1$-periodic sets:
  - $A_0 = \{(x, y) : x - y = 0\}$ (stabilized by $\mathbb{Z}(1, 1)$, not $2$-periodic),
  - $A_1 = \{(x, y) : 2 \mid (x + y),\ x - y \ne 0\}$ (stabilized by $\mathbb{Z}(1, 1)$, with $A_0 \cup A_1 = \{2 \mid x + y\}$ being $2$-periodic),
  - $A_2 = \{(x, y) : x + y = 1\}$ (stabilized by $\mathbb{Z}(1, -1)$, not $2$-periodic),
  - $A_3 = \{(x, y) : 2 \nmid (x + y),\ x + y \ne 1\}$ (stabilized by $\mathbb{Z}(1, -1)$, with $A_2 \cup A_3$ being $2$-periodic).
  No rank-$1$ subgroup of $\mathbb{Z}^2$ stabilizes all four sets simultaneously.
- **Amended statements**:
  1. `nice_corollary_exists_nonperiodic_merged_piece` (`NiceCorollary.lean`): for any partition $\mathbb{Z}^d = \biguplus_{j=1}^r A_j$ into $(d - 1)$-periodic subsets, either all $A_j$ share a rank-$(d - 1)$ period subgroup, or the partition coarsens into $m' \ge 2$ disjoint $d$-periodic blocks each formed from pieces sharing a rank-$(d - 1)$ period subgroup.
  2. `nice_corollary_of_pairwise_sup_finiteIndex` (`NiceCorollary.lean`): for any partition $\mathbb{Z}^d = \biguplus_{j=1}^r A_j$ whose pairwise indicator-stabilizer sums $\operatorname{stab}(\mathbf{1}_{A_i}) + \operatorname{stab}(\mathbf{1}_{A_j})$ ($i < j$) have finite index in $\mathbb{Z}^d$, every $A_j$ is $d$-periodic.

---

### 4. Theorem 8.2

- **Source statement**: For $\ell_1, \ldots, \ell_k \in \mathbb{N}$, $0 \in F_1, \ldots, F_k \Subset \mathbb{Z}^d$, and bounded $f : \mathbb{Z}^d \to \mathbb{Z}$ with $\mathbf{1}_{F_i} * f = \ell_i$, the theorem states:
  - Item (a): $\phi_{v_1, \ldots, v_i} = \ell_{i+1} - \sum_{v_{i+1} \in F_{i+1}} \phi_{v_1, \ldots, v_i, v_{i+1}}$;
  - Item (b): $f = (-1)^i \sum_{(v_1, \ldots, v_i) \in F_1^* \times \cdots \times F_i^*} \phi_{v_1, \ldots, v_i} + \sum_{j=1}^i (-1)^{j-1} (\prod_{t=1}^j \ell_t) (\prod_{s=1}^{j-1} |F_s|)$;
  - Item (c): $q$ is the product of primes up to $\max_{1 \le i \le k} \ell_k (\max f - \min f) \max_{1 \le i \le k} |F_i|$.
- **Note**:
  1. In item (a), the sum must run over the punctured tile $F_{i+1}^* = F_{i+1} \setminus \{0\}$ (matching Theorem 3.1(a)), since $\phi_{v_1, \ldots, v_{i+1}}$ is indexed by $F_1^* \times \cdots \times F_{i+1}^*$.
  2. Iterating the punctured recursion of item (a) yields the constant term $\sum_{j=1}^i (-1)^{j-1} \ell_j \prod_{s=1}^{j-1} (|F_s| - 1)$, rather than $\sum_{j=1}^i (-1)^{j-1} (\prod_{t=1}^j \ell_t)(\prod_{s=1}^{j-1} |F_s|)$.
  3. In item (c), the typo $\ell_k$ (and $\max_i \ell_i$ when all $\ell_i = 0$) is unnecessary: the dilation lemma depends only on $(\max f - \min f) \max_i |F_i|$ (and when $\max_i \ell_i \ge 1$, the coarser product of primes up to $(\max_i \ell_i)(\max f - \min f)\max_i |F_i|$ also works).
- **Counterexample**: `Papers.arxiv_2301_11255.not_literal_level_ell_structure_theorem_const` (`PeriodicDecomp.lean`), taking $d = 1$, $k = 2$, $F_1 = F_2 = \{0, 1\}$, $\ell_1 = \ell_2 = 2$, and $f \equiv 1$. Every $\phi_{v_1, v_2}$ taking values in $[\min f, \max f] = [1, 1]$ sums to $1$, whereas the literal constant term in (b) evaluates to $2 - (2 \cdot 2) \cdot 2 = -6$, giving $1 + (-6) = -5 \ne 1 = f(0)$.
- **Amended statements**: `level_ell_structure_theorem` and `level_ell_structure_theorem_max_level` (`PeriodicDecomp.lean`) prove all four parts with the punctured sum in (a), the exact constant $\sum_{j=1}^i (-1)^{j-1} \ell_j \prod_{s=1}^{j-1} (|F_s| - 1)$ in (b), and both period bounds in (c).

## Source & Attribution

- **Title**: *Periodicity of joint co-tiles in $\mathbb{Z}^d$*
- **Author(s)**: Tom Meyerovitch, Shrey Sanadhya, Yaar Solomon
- **Copyright**: Copyright © 2023 Tom Meyerovitch, Shrey Sanadhya, Yaar Solomon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.11255 (`arXiv:2301.11255v4`, updated 2024-11-12); Discrete Analysis, 2024:13, DOI `10.19086/da.125855`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized source**: `main.tex` (`arXiv:2301.11255v4`, updated 2024-11-12; Discrete Analysis 2024:13, DOI `10.19086/da.125855`).
- **Coverage**: All compiled definitions, lemmas, propositions, theorems, corollaries, and explicit examples in Sections 1–8 of `main.tex` are formalized. Four minor statement discrepancies in the compiled source are documented with compiling counterexamples and sharp amended theorems in `## Formalization Notes` (Proposition 2.7, Lemma 5.1, Theorem 1.8, and Theorem 8.2). Informal open-ended discussion in Sections 8.2 and 8.5 (Coven–Meyerowitz heuristics and the Fourier/tropical-variety remark attributed to Ilya Tyomkin) is not stated as numbered theorems in the source.
- **Namespace**: All declarations reside inside `namespace Papers.arxiv_2301_11255`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2301_11255/Defs.lean` | Core definitions: tilings (`AddSubgroup.IsComplement`), convolution, stabilizers, `k`-periodicity, piecewise `k`-periodicity, rank-index equivalences, punctured/torsion parts, independent tuples, property `(⋆)` (Definition 1.4) |
| `Papers/arxiv_2301_11255/Mean.lean` | Example 1.5 (`exampleStarF1`, `exampleStarF2`, `exampleStarCoTile`), Følner boxes `zdBox`, means on `ℤ^d`, Proposition 2.7 (amended bounds + counterexample), equal tile cardinalities |
| `Papers/arxiv_2301_11255/SFT.lean` | Subshifts of finite type (on `SymbolicDynamics.FullShift.Subshift`), Lemmas 2.10, 2.11, 2.12, and co-tile SFTs |
| `Papers/arxiv_2301_11255/PolynomialWeyl.lean` | Discrete derivatives, relative polynomial maps (Definition 2.1), Lemma 2.2, coset equidistribution (Definition 2.3), and multidimensional Weyl equidistribution (Theorem 2.4) |
| `Papers/arxiv_2301_11255/Dilation.lean` | General abelian-group dilation lemma (Lemma 3.2) |
| `Papers/arxiv_2301_11255/PeriodicDecomp.lean` | Higher-level and level-`1` periodic decomposition theorems (Theorems 8.2 and 3.1, with Theorem 8.2 counterexample), Theorem 1.1, and Theorem 1.2 |
| `Papers/arxiv_2301_11255/CountableAbelian.lean` | Section 4: Følner sequences in countable abelian groups, Theorem 4.7, Theorem 4.1, Remark 4.2, Theorem 4.3, Remarks 4.4–4.5, fiber counterexamples in `ℤ × G`, Lemma 4.8, and Proposition 4.6 |
| `Papers/arxiv_2301_11255/WeylAction.lean` | Section 5: Lemma 5.1 (sharp general bound, `Γ₀ = ⊤` bound, finite-index form, and counterexample) and Lemma 5.2 (`weyl_in_action`) |
| `Papers/arxiv_2301_11255/PropertyStar.lean` | Section 5 proof of Theorem 1.6 (`property_star_implies_piecewise_periodic`) |
| `Papers/arxiv_2301_11255/NiceCorollary.lean` | Section 6: Lemma 6.1 (`piecewise_periodic_strt_1`), counterexample to the literal statement of Theorem 1.8 (`not_literal_nice_corollary`), and adjusted formulations |
| `Papers/arxiv_2301_11255/BrotherTiles.lean` | Section 7: Lemmas 7.1, 7.2, Definition 7.3 (`projectedSpan`), Lemma 7.4, and Theorem 1.9 (`exists_brother_tiles`) |
| `Papers/arxiv_2301_11255/PiecewisePeriodicity.lean` | Section 6: Lemma 6.2, Theorem 1.3; Corollaries 1.7 and 1.10; Section 8.1: Proposition 8.1 and the `F = {0, 1, 3, 4, 6, 7}` example |
| `Papers/arxiv_2301_11255/TorsionLiftAvg.lean` | Helper lemmas for prime-torsion lifting: finite-range non-equidistribution, rank-`1` lattice spans in `ℤ²`, deconvolution in `ℤ/pℤ`, and symmetric averages |
| `Papers/arxiv_2301_11255/TorsionLiftCore.lean` | Core integer-decomposition lifting step in `ℤ² × (ℤ/pℤ)` |
| `Papers/arxiv_2301_11255/TorsionLift.lean` | Coset-level and piecewise `1`-periodicity prime-torsion lifting theorems in `ℤ² × (ℤ/pℤ)` |
| `Papers/arxiv_2301_11255/Z2TimesPrime.lean` | Section 8.4: piecewise `1`-periodicity of `F^Tor ⊕ A` in rank-`2` finitely generated abelian groups, Theorem 8.3, and Corollary 8.4 |

## Main Source Correspondence

| Paper Result (`main.tex`) | Lean Declaration (`Papers.arxiv_2301_11255.*`) |
|:--- |:--- |
| Theorem 1.1 | `periodic_decomposition` |
| Theorem 1.2 | `d_independent_tiles`, `d_independent_tiles_int_periodic`, `d_independent_tiles_periodic`, `d_independent_tiles_finite_coTiles` |
| Theorem 1.3 | `from_piecewise_periodic_to_periodic`, `from_piecewise_periodic_to_periodic_fg` |
| Definition 1.4 & Example 1.5 | `HasPropertyStar`, `exampleStar_hasPropertyStar`, `exampleStar_isJointCoTile`, `exampleStar_isKPeriodicSet` |
| Theorem 1.6 | `property_star_implies_piecewise_periodic` |
| Corollary 1.7 | `property_star_admits_periodic_jointCoTile` |
| Theorem 1.8 | `not_literal_nice_corollary` (discrepancy counterexample), `nice_corollary_exists_nonperiodic_merged_piece`, `nice_corollary_of_pairwise_sup_finiteIndex` |
| Theorem 1.9 | `exists_brother_tiles` |
| Corollary 1.10 | `tilesPeriodically_iff_exists_property_star`, `tilesPeriodically_z3_iff_exists_property_star` |
| Lemma 2.2 | `isSubgroupPeriodic_of_isPolyMapRel_of_isBounded`, `const_on_cosets_of_bounded_polyMapRel` |
| Theorem 2.4 | `weyl_equidistribution_zd` |
| Proposition 2.7 | `abs_card_mul_sum_zdBox_sub_card_le`, `card_zdBox_sub_sandwich_of_finsetIndConv_eq_one`, `not_literal_zdBox_sub_sandwich_const_half`, `hasMean_inv_card_of_finsetIndConv_eq_one` |
| Lemmas 2.10, 2.11, 2.12 | `exists_periodic_of_isOfFiniteType_int`, `isOfFiniteType_stabilizerSubshift`, `mem_stabilizerSubshift_iff`, `exists_isKPeriodicFunc_of_pred`, `exists_isKPeriodicFunc_of_rank_eq_pred` |
| Theorem 3.1 & Lemma 3.2 | `periodic_decomposition_theorem`, `dilation_lemma` |
| Section 4: Theorems 4.1, 4.3, 4.7, Proposition 4.6, Lemma 4.8 | `periodic_decomposition_countable_abelian`, `rank_d_groups_independent_coTile_finite_orbit`, `structure_theorem_countable_abelian`, `newman_int_prod_zmod_prime`, `exists_conv_inv_zmod_prime` |
| Lemmas 5.1 & 5.2 | `stabilizers_polynomials_rel`, `stabilizers_polynomials_top`, `not_literal_stabilizers_polynomials`, `weyl_in_action` |
| Lemmas 6.1 & 6.2 | `piecewise_periodic_strt_1`, `pred_to_d_periodic_functions`, `pred_to_d_periodic_functions_fg` |
| Lemmas 7.1, 7.2, 7.4 | `infinite_finiteIndex_sdiff_affineSubspaces`, `isCoTile_shiftedTile`, `exists_forcing_hyperplane_map` |
| Proposition 8.1 & Section 8.1 example `F = {0, 1, 3, 4, 6, 7}` | `from_piecewise_periodic_intCoTile_to_periodic`, `not_tiles_sec81ExampleTile`, `isIntCoTile_sec81ExampleTile` |
| Theorem 8.2 | `level_ell_structure_theorem`, `level_ell_structure_theorem_max_level`, `not_literal_level_ell_structure_theorem_const` |
| Section 8.4: rank-2 statement, Theorem 8.3, Corollary 8.4 | `torsionPart_add_coTile_isPiecewiseKPeriodic`, `tiling_z2_times_zmod_prime`, `tilesPeriodically_z2_times_zmod_prime` |

## Building

```bash
lake build
```
