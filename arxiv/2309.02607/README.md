# Big Tiles in Hyperbolic Groups (`arXiv:2309.02607`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Azer Akhmedov, *"Big tiles in hyperbolic groups"* (`arXiv:2309.02607`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record compiled-source discrepancies found during formalization of Azer Akhmedov,
*"Big tiles in hyperbolic groups"* (`Tnew.tex`, `arXiv:2309.02607`),
together with explicit Lean counterexamples on genuine carriers and the amended statements proved in
`Papers/arxiv_2309_02607/`.

---

### 1. Coven–Meyerowitz `(T2)` Condition Missing Pairwise-Coprime Hypothesis (`Tnew.tex`, line 111)

- **Source location**: `Tnew.tex` (`arXiv:2309.02607`), lines 105–116
  (statement of the Coven–Meyerowitz Conjecture, condition `(T2)`).
- **Note**: Line 111 states condition `(T2)` as *"if $x_1, x_2, \dots, x_n \in S_A$ then
  $x_1 x_2 \dots x_n \in R_A$"* without requiring the prime powers $x_1, \dots, x_n \in S_A$ to be
  pairwise coprime (or powers of distinct primes). Even if distinctness of $x_1, \dots, x_n$ is
  tacitly assumed, taking two powers of the same prime violates the condition on valid tiles: for
  $A = \{0, 1, 2, 3\} \subset \mathbb{Z}$, one has $R_A = \{2, 4\}$ and $S_A = \{2, 4\}$, so $2$
  and $4$ are distinct elements of $S_A$ whose product $2 \cdot 4 = 8 \notin R_A$. Even on
  $A = \{0, 1\}$, $2 \in S_A$ satisfies $2 \cdot 2 = 4 \notin R_A = \{2\}$.
- **Lean counterexamples**:
  - `Papers.arxiv_2309_02607.counterexample_intTile_four_not_unrestricted_t2`
    (`Papers/arxiv_2309_02607/AbelianTiles.lean`) proves `IsAddTile ({0, 1, 2, 3} : Set ℤ)`,
    `2 ∈ primePowCyclotomicSet {0, 1, 2, 3}`, `4 ∈ primePowCyclotomicSet {0, 1, 2, 3}`, `2 ≠ 4`,
    and `2 * 4 ∉ cyclotomicDivisors {0, 1, 2, 3}`.
  - `Papers.arxiv_2309_02607.counterexample_intTile_pair_not_unrestricted_t2`
    (`Papers/arxiv_2309_02607/AbelianTiles.lean`) proves `IsAddTile ({0, 1} : Set ℤ)`,
    `2 ∈ primePowCyclotomicSet {0, 1}`, and `2 * 2 ∉ cyclotomicDivisors {0, 1}`.
- **Formalized statement**: `IntSatisfiesT2` requires the prime powers $x_i \in S_A$ in any product
  to be pairwise coprime (`Pairwise fun i j ↦ Nat.Coprime (x i) (x j)`), matching Coven–Meyerowitz
  (1999). Under this formulation, `(T1) ∧ (T2)` implies `IsAddTile`
  (`isAddTile_of_intSatisfiesT1_of_intSatisfiesT2`), prime-power tiles satisfy `(T2)`
  (`isAddTile_primePow_card_iff`), tiles with at most two prime factors satisfy `(T1) ∧ (T2)`
  (`isAddTile_of_card_primeFactors_le_two_iff`), and full equivalence holds conditionally on
  `ZMod.CovenMeyerowitzConjecture` (`isAddTile_iff_of_covenMeyerowitzConjecture`).

---

### 2. Cayley Balls in `ℤ^d` Need Not Be Tiles in Rank `d ≥ 3` (`Tnew.tex`, line 120)

- **Source location**: `Tnew.tex` (`arXiv:2309.02607`), line 120
  (`Example 4`).
- **Note**: Line 120 asserts that for $\mathbb{Z}^d = \langle a_1, \dots, a_d \mid a_i a_j =
  a_j a_i \rangle$ and *"for any $n \geq 1$, the ball $B_n$ of radius $n$ with respect to the
  generating set $\{a_1, \dots, a_d\}$"* is a natural tile of $\mathbb{Z}^d$. By the Golomb–Welch
  obstruction (perfect Lee codes), this fails already at $(d, n) = (3, 2)$: the radius-$2$ Lee /
  Cayley ball in $\mathbb{Z}^3$ has cardinality $25$ and does not tile $\mathbb{Z}^3$.
- **Lean counterexamples**:
  - `Papers.arxiv_2309_02607.not_isAddTile_zdLeeBall_three_two`,
    `Papers.arxiv_2309_02607.not_isTile_cayleyBall_zd_three_two`, and
    `Papers.arxiv_2309_02607.not_isTile_wordLength_ball_zd_three_two`
    (`Papers/arxiv_2309_02607/HigherRankTiles.lean`) prove unconditionally that neither
    `zdLeeBall 3 2` nor the radius-$2$ Cayley / `Group.wordLength` ball over the standard basis is a
    tile of $\mathbb{Z}^3$.
- **Amended positive cases**:
  - `isAddTile_zdBox`: every box $[n]^d$ ($d \ge 1$, $n \ge 2$) tiles $\mathbb{Z}^d$.
  - `isAddTile_zdLeeBall_one`: every radius-$1$ Lee / Cayley ball ($d \ge 1$, size $2d + 1$) tiles
    $\mathbb{Z}^d$.
  - `isAddTile_zdLeeBall_dim_one`: every $1$-dimensional ball ($n \ge 1$) tiles $\mathbb{Z}^1$.
  - `isAddTile_zdLeeBall_dim_two`: every $2$-dimensional Lee / Cayley ball ($n \ge 1$, size
    $2n^2 + 2n + 1$) tiles $\mathbb{Z}^2$.

---

### 3. `K = ∅` Edge Case in Proposition 1 (`Tnew.tex`, line 206)

- **Source location**: `Tnew.tex` (`arXiv:2309.02607`), lines
  206–207 (`Proposition 1`).
- **Note**: Line 69 defines a tile of $\Gamma$ to have cardinality at least $2$, while
  Proposition 1 (line 206) states *"for any finite subset $K \subset \Gamma$ there exists
  $\xi \in \Gamma$ such that $K \cup \{\xi\}$ is a tile of $\Gamma$"*. When $K = \emptyset$,
  $|K \cup \{\xi\}| = |\{\xi\}| = 1 < 2$, so $\emptyset \cup \{\xi\}$ is never a tile under line 69's
  cardinality convention. (The proof in lines 263–412 handles $|K| = 1$ and $|K| \ge 2$ separately,
  treating $K$ as nonempty.)
- **Lean counterexample**:
  - `Papers.arxiv_2309_02607.not_exists_isTile_empty_union_singleton_freeGroup_two`
    (`Papers/arxiv_2309_02607/HyperbolicTiles.lean`) proves that in the non-elementary word-hyperbolic
    group `FreeGroup (Fin 2)` (which has no nontrivial finite normal subgroups), there is no `ξ`
    such that `(∅ : Set (FreeGroup (Fin 2))) ∪ {ξ}` satisfies `IsTile`.
- **Amended statements**:
  - `exists_isTile_union_singleton` assumes `K.Nonempty` and produces `ξ` with
    `IsTile (K ∪ {ξ})`.
  - `exists_isLeftTile_union_singleton` holds for every finite `K` (including `K = ∅`, since
    singletons satisfy `Group.IsLeftTile`).

---

### 4. `η`-Selection Condition and Boundary-Escape Step in Lemma 1 (`Tnew.tex`, lines 242–250)

- **Source location**: `Tnew.tex` (`arXiv:2309.02607`), lines
  242–250 (`Proof` of `Lemma 1`).
- **Note**: In lines 242–246, given $A = B \cup B^{-1} \cup \{x \in \Gamma: 0 < |x| \le N\}
  = \{a_1, \dots, a_n\}$, the proof selects $p_s \in \partial \Gamma$ with $a_s(p_s) \ne p_s$, sets
  $P = \{p_1, \dots, p_n\}$, and picks a hyperbolic element $\eta \in \Gamma \setminus \{1\}$ such
  that $\{a(P) : a \in A \cup \{1\}\} \cap \mathrm{Fix}(\eta) = \emptyset$. Two issues arise in
  deriving Lemma 1 from this choice:
  1. **Commuting-$\eta$ selection gap**: The condition $\{a'(P): a' \in A \cup \{1\}\} \cap
     \mathrm{Fix}(\eta) = \emptyset$ does not prevent $\eta$ from commuting with an element $b \in B$
     (or sharing fixed points with $b(\mathrm{Fix}(\eta))$). For instance, on $\Gamma = \mathbb{F}_2$,
     taking $B = \{b\}$ for a non-torsion element $b$, $N = |b| \ge 1$, and $\eta = b$ itself, the
     complement of $\bigcup_{a' \in A \cup \{1\}} (a')^{-1}(\mathrm{Fix}(\eta))$ in $\partial \Gamma$
     is open and nonempty, so points $p_a \in \partial \Gamma$ exist with $a(p_a) \ne p_a$ for all
     $a \in A$ and $\{a'(P) : a' \in A \cup \{1\}\} \cap \mathrm{Fix}(\eta) = \emptyset$; yet for
     every power $\xi = \eta^l$ ($l \ge 1$) and every $m \ge 1$, one has
     $(\eta^l)^m b (\eta^l)^{-m} = \eta^{lm} b \eta^{-lm} = b$, whose word length is $|b| = N \le N$.
  2. **Omitted boundary argument in line 250**: Line 250 writes *"then $\eta^{ip} b^k \eta^{jq} \in U$"*
     with the boundary argument $p_r$ omitted (meaning $\eta^{ip} b^k \eta^{jq}(p_r) \in U$), and
     entering an attracting neighborhood $U \supseteq \mathrm{Fix}(\eta)$ additionally requires
     $b^k \eta^{jq}(p_r)$ to stay bounded away from the repelling fixed point of $\eta^i$ (i.e.
     $b^k(\mathrm{Fix}(\eta)) \cap \mathrm{Fix}(\eta) = \emptyset$).
- **Lean counterexample & proved Lemma 1**:
  - `Papers.arxiv_2309_02607.counterexample_lemma1_eta_selection_freeGroup_two`
    (`Papers/arxiv_2309_02607/HyperbolicTiles.lean`) exhibits `B`, `N`, `p`, and `η` on
    `FreeGroup (Fin 2)` satisfying all conditions of `Tnew.tex` lines 242–246 (`∀ a ∈ A, a • p a ≠ p a`
    and `Disjoint (⋃ a' ∈ insert 1 A, a' • (p '' A)) (MulAction.boundaryFixSet o η)`) while
    `Group.wordLength S₀ (((η ^ l) ^ (m : ℤ)) * b * ((η ^ l) ^ (-(m : ℤ)))) ≤ N` holds for every
    `l ≥ 1` and `m ≥ 1`.
  - Lemma 1 itself holds as stated and is proved in
    `Papers.arxiv_2309_02607.exists_not_isOfFinOrder_wordLength_gt`
    (`Papers/arxiv_2309_02607/HyperbolicTiles.lean`) by choosing disjoint open neighborhoods
    $U, V \subset \partial \Gamma$ with $b(U \cup V) \cap (U \cup V) = \emptyset$ for all $b \in B$,
    selecting $\eta$ with $(P_a(\eta), P_r(\eta)) \in U \times V$ via Proposition 2(c)
    (`dense_attracting_repelling_prod_of_isNonElementaryWordHyperbolic`), and applying
    Gromov-product linear word-length growth.

## Source & Attribution

- **Title**: *Big Tiles in Hyperbolic Groups*
- **Author(s)**: Azer Akhmedov
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2309.02607 (`arXiv:2309.02607v3`); arXiv math.GR
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every theorem in `Papers/arxiv_2309_02607/` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- The full Coven–Meyerowitz equivalence (`isAddTile_iff_of_covenMeyerowitzConjecture`) takes the open conjecture `ZMod.CovenMeyerowitzConjecture` as an explicit `Prop` hypothesis.
- Passing survey remarks in `Tnew.tex` outside the paper's proved theorems—Benjamini–Kozma–Tzalik's asymptotic count $t_{n,d}$ of tiling subsets in $[n]^d$ (`Example 4`), Fuglede's Euclidean spectral conjecture on $\mathbb{R}^n$ and its counterexamples for $n \ge 3$ (Tao, Matolcsi, Farkas–Matolcsi–Móra), Chou's open question whether every countable group satisfies Property `(P)`, and MacManus–Mineh's subsequent adaptation to acylindrically hyperbolic, one-relator, and two-dimensional Artin groups—are not formalized here.
- Formalization notes in `Tnew.tex` (`arXiv:2309.02607`) are recorded with explicit Lean counterexamples and amended statements in `## Formalization Notes`.

## Module Architecture

| Module | Source Coverage (`Tnew.tex`) | Key Formalized Declarations |
| --- | --- | --- |
| [`Papers.arxiv_2309_02607.Permanence`](Papers/arxiv_2309_02607/Permanence.lean) | Definitions of tile, center set, Property `(P)`, Example 1, uncountable tilings, coset transversals, and Chou permanence `(i)`–`(v)` (lines 69–86, 156–186) | `IsTilingCenterSet`, `IsTile`, `IsAddTilingCenterSet`, `IsAddTile`, `exists_tile_uncountable_centerSets`, `HasPropertyP`, `isTile_pair_iff`, `isTile_of_rightCoset_transversal`, `hasPropertyP_of_normal_quotient`, `hasPropertyP_iSup_of_monotone`, `hasPropertyP_of_commGroup`, `hasPropertyP_of_residuallyFinite`, `hasPropertyP_of_isSolvable`, `hasPropertyP_of_isElementaryAmenable`, `hasPropertyP_prod`, `hasPropertyP_standardRestrictedWreathProduct`, `hasPropertyP_freeGroup`, `hasPropertyP_coprod` |
| [`Papers.arxiv_2309_02607.AbelianTiles`](Papers/arxiv_2309_02607/AbelianTiles.lean) | Examples 2–3, Newman's theorem, and Coven–Meyerowitz `(T1)`/`(T2)` theory (lines 89–116) | `intTilePoly`, `cyclotomicDivisors`, `primePowCyclotomicSet`, `IntSatisfiesT1`, `IntSatisfiesT2`, `exists_periodic_zmod_isTiling_of_isAddTile`, `intSatisfiesT1_of_isAddTile`, `isAddTile_of_intSatisfiesT1_of_intSatisfiesT2`, `isAddTile_prime_card_iff`, `isAddTile_prime_card_iff_exists`, `isAddTile_primePow_card_iff`, `isAddTile_of_card_primeFactors_le_two_iff`, `isAddTile_iff_of_covenMeyerowitzConjecture`, `isAddTile_zero_one`, `isAddTile_arithProg`, `isAddTile_zero_one_pair_iff`, `not_isAddTile_zero_one_three` |
| [`Papers.arxiv_2309_02607.HigherRankTiles`](Papers/arxiv_2309_02607/HigherRankTiles.lean) | Example 4: boxes `[n]^d` and Cayley/Lee balls in `ℤ^d` (line 120) | `zdBox`, `zdLeeBall`, `zdStdGenSet`, `image_zdLeeBall_eq_cayleyBall`, `mem_cayleyBall_zdStdGenSet_iff_wordLength`, `isAddTile_zdBox`, `isAddTile_zdLeeBall_one`, `isAddTile_zdLeeBall_dim_one`, `isAddTile_zdLeeBall_dim_two`, `not_isAddTile_zdLeeBall_three_two`, `not_isTile_cayleyBall_zd_three_two`, `not_isTile_wordLength_ball_zd_three_two` |
| [`Papers.arxiv_2309_02607.FreeGroupTiles`](Papers/arxiv_2309_02607/FreeGroupTiles.lean) | Examples 5–7: balls, punctured balls, spheres, and connected sets in `𝔽_k` (lines 139–148, 185) | `freeCayleyGraph`, `freeCayleyBall`, `freeCayleySphere`, `isTile_freeCayleyBall`, `isTile_freeCayleyBall_one_sdiff_one`, `not_isTile_freeCayleyBall_sdiff_one`, `isTile_freeCayleySphere_iff`, `isTile_freeCayleySphere_rank_one`, `isTile_of_connected_freeGraph`, `isTile_of_connected_freeCayleyGraph` |
| [`Papers.arxiv_2309_02607.HyperbolicTiles`](Papers/arxiv_2309_02607/HyperbolicTiles.lean) | Main theorem, Proposition 1, Proposition 2 `(a)`–`(d)`, Lemma 1, and Proposition 3 (lines 58–59, 193–418) | `isLoxodromic_mulCayley_iff_not_isOfFinOrder`, `attractingPt`, `repellingPt`, `infinite_gromovBoundary_of_isNonElementaryWordHyperbolic`, `dense_attractingPt_of_isNonElementaryWordHyperbolic`, `dense_repellingPt_of_isNonElementaryWordHyperbolic`, `dense_attracting_repelling_prod_of_isNonElementaryWordHyperbolic`, `finite_normal_iff_le_boundaryPointwiseStabilizer`, `exists_not_isOfFinOrder_wordLength_gt`, `counterexample_lemma1_eta_selection_freeGroup_two`, `exists_isTile_union_singleton`, `exists_isLeftTile_union_singleton`, `hasPropertyP_of_isNonElementaryWordHyperbolic_of_no_finite_normal`, `hasPropertyP_of_isNonElementaryWordHyperbolic`, `hasTilingProperty_of_isWordHyperbolicGroup`, `hasPropertyP_of_isWordHyperbolicGroup`, `exists_isTile_superset_of_isWordHyperbolicGroup` |
| [`Papers.arxiv_2309_02607`](Papers/arxiv_2309_02607/) | Root export umbrella | Re-exports all five formalization modules |

## Statement Fidelity Summary

| Source Result (`Tnew.tex`) | Lean Formalization | Scope / Status |
| --- | --- | --- |
| Definition of tile & center set, uncountably many tilings (ll. 69–71) | `IsTile`, `IsTilingCenterSet`, `exists_tile_uncountable_centerSets` | Exact (`Permanence.lean`) |
| Property `(P)` (ll. 79–80) | `HasPropertyP`, `hasPropertyP_iff_nontrivial_and_hasTilingProperty` | Exact (`[Nontrivial G]` explicit; unconditional `Group.HasTilingProperty` alongside) |
| Example 1: 2-element tiles (ll. 85–86) | `isTile_pair_iff`, `not_isTile_pair_zmod_three` | Exact (`Permanence.lean`) |
| Example 2: `{0,1,3}`, `{0,1,x}`, APs (ll. 89–90) | `not_isAddTile_zero_one_three`, `isAddTile_zero_one_pair_iff`, `isAddTile_arithProg` | Exact (`AbelianTiles.lean`; degenerate lengths `< 2` / step `0` handled explicitly) |
| Example 3 & Coven–Meyerowitz (ll. 94–116) | `intSatisfiesT1_of_isAddTile`, `isAddTile_of_intSatisfiesT1_of_intSatisfiesT2`, `isAddTile_prime_card_iff`, `isAddTile_primePow_card_iff`, `isAddTile_of_card_primeFactors_le_two_iff`, `isAddTile_iff_of_covenMeyerowitzConjecture` | Exact with pairwise-coprime `(T2)` (see `## Formalization Notes`) |
| Example 4: `[n]^d` and Cayley balls `B_n` in `ℤ^d` (l. 120) | `isAddTile_zdBox`, `isAddTile_zdLeeBall_one`, `isAddTile_zdLeeBall_dim_one`, `isAddTile_zdLeeBall_dim_two`, `not_isTile_cayleyBall_zd_three_two` | Boxes & `n=1`/`d=1,2` proved; general `B_n` refuted at `(3,2)` (see `## Formalization Notes`) |
| Examples 5–7: `B_r`, `B_r \ {1}`, `S_r`, connected sets in `𝔽_k` (ll. 139–148) | `isTile_freeCayleyBall`, `isTile_freeCayleyBall_sdiff_one_iff`, `isTile_freeCayleySphere_iff`, `isTile_of_connected_freeCayleyGraph` | Exact (`1 ≤ k`, `1 ≤ r` made explicit; `k=1` sphere result also included) |
| Chou permanence `(i)`–`(v)` (ll. 156–185) | `hasPropertyP_of_normal_quotient`, `hasPropertyP_iSup_of_monotone`, `hasPropertyP_of_commGroup`, `hasPropertyP_of_residuallyFinite`, `hasPropertyP_of_isSolvable`, `hasPropertyP_of_isElementaryAmenable`, `hasPropertyP_prod`, `hasPropertyP_standardRestrictedWreathProduct`, `hasPropertyP_freeGroup`, `hasPropertyP_coprod` | Exact (`Permanence.lean`) |
| Proposition 2 `(a)`–`(d)` (ll. 222–230) | `infinite_gromovBoundary_of_isNonElementaryWordHyperbolic`, `dense_attractingPt_of_isNonElementaryWordHyperbolic`, `dense_repellingPt_of_isNonElementaryWordHyperbolic`, `dense_attracting_repelling_prod_of_isNonElementaryWordHyperbolic`, `finite_normal_iff_le_boundaryPointwiseStabilizer` | Exact (`HyperbolicTiles.lean`) |
| Lemma 1 (ll. 238–251) | `exists_not_isOfFinOrder_wordLength_gt` | Statement exact; proof repaired via neighborhood shrinking (see `## Formalization Notes`) |
| Proposition 1 (ll. 206–207, 259–412) | `exists_isTile_union_singleton`, `exists_isLeftTile_union_singleton`, `not_exists_isTile_empty_union_singleton_freeGroup_two` | Repaired for `K.Nonempty` (or `Group.IsLeftTile`; see `## Formalization Notes`) |
| Proposition 3 & Main Theorem (ll. 58–59, 415–418) | `hasPropertyP_of_isNonElementaryWordHyperbolic`, `hasTilingProperty_of_isWordHyperbolicGroup`, `hasPropertyP_of_isWordHyperbolicGroup`, `exists_isTile_superset_of_isWordHyperbolicGroup` | Exact (`HyperbolicTiles.lean`) |
