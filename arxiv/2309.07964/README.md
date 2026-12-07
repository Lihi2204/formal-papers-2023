# Improved Shortest Path Restoration Lemmas for Multiple Edge Failures: Trade-offs Between Fault-tolerance and Subpaths

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2309.07964v2` by Greg Bodwin and Lily Wang.

## Formalization Notes

The notes below record a statement discrepancy in the compiled preprint
`main.tex` (`arXiv:2309.07964v2`, Greg Bodwin and Lily Wang,
*"Improved Shortest Path Restoration Lemmas for Multiple Edge Failures: Trade-offs Between
Fault-tolerance and Subpaths"*, 2023), together with its machine-checked counterexample and the
repaired construction formalized in `Papers.arxiv_2309_07964`.

---

### 1. Chord Index Bound and Spine Multiplicity in the Section 3 Lower-Bound Graph `G_f`

#### Compiled source location (`arXiv:2309.07964v2`)

`main.tex`, Section 3, proof of Proposition
`\label{2subpath}` (lines 436–445) and Lemma `\label{lem:halfarc}` (lines 501–519).

In lines 436–444, for even $f \ge 2$ with $g = f / 2$ and $N = 2^{g+1} - 1$, the lower-bound
graph $G_f$ on vertex set $\{1, 2, \dots, N\}$ is written with edge set $E_1 \cup E_2 \cup E_3$,
where

$$
E_1 := \{(2^k, 2^{g+1} - 2^{k+2}),\; 0 \le k \le g - 3\}, \qquad
E_2 := \{(2^{k+2}, 2^{g+1} - 2^k),\; 0 \le k \le g - 3\},
$$

$$
E_3 := \{(i, i + 1),\; 1 \le i \le N - 1\}, \qquad F := E_1 \cup E_2.
$$

#### Note

Two related concrete issues arise in the literal formulas above:

1. **Chord count $|E_1 \cup E_2|$ under $0 \le k \le g - 3$.** The range $0 \le k \le g - 3$ yields
   $\max(0, g - 2)$ edges in each of $E_1$ and $E_2$, so $|F| = |E_1 \cup E_2| = 2\max(0, g - 2)
   = \max(0, f - 4)$ rather than $f$. In particular, for $f \in \{2, 4\}$ ($g \in \{1, 2\}$) the
   chord set $F$ is empty, and for $f = 8$ ($g = 4$, $N = 31$) it contains only $4$ chords instead
   of $8$. Increasing the block height parameter so that $0 \le k \le g - 1$ inside a graph of
   height $h = g + 1$ (for general $m \ge 2$, setting $h = \lfloor(m + 1)/2\rfloor + 1$ and keeping
   the first $m$ chords) restores $|F| = m$ while preserving $2^{k+2} \le 2^{h-1}$ so all chords
   remain loopless and strictly separated from the midpoint.
2. **Single-edge outer spine $E_3$ under arbitrary fault sets $F_1, F_2 \subseteq E(G_f)$.**
   Definition 2.1 allows the subpath fault sets $F_1, F_2$ certifying $\pi(1, x \mid F_1)$ and
   $\pi(x, N \mid F_2)$ to be arbitrary subsets of $E(G_f)$ of size at most $r$, not necessarily
   subsets of $F$. When $E_3$ consists of single spine edges $(i, i + 1)$, deleting the single
   spine edge immediately beyond $x$ disconnects the spine outside $[1, x]$ and interrupts the
   shortcut walks constructed in lines 461–480 unless all chords are forced into $F_i$. Specifically,
   at $g = 4$ ($N = 31$, $|F| = 4$), splitting the spine walk $p = (1, 2, \dots, 31)$ at the
   midpoint $x = 16$ allows the two fault sets

   $$
   F_1 = \{(16, 17), (8, 30)\}, \qquad F_2 = \{(15, 16), (2, 24)\},
   $$

   each of size $2 = |F| - 2$, for which $(1, \dots, 16)$ is a shortest path in $G_f \setminus F_1$
   (since $(16, 17) \in F_1$ blocks the spine step right of $16$, $(8, 30) \in F_1$ blocks the
   closest shortcut into $(16, 31]$, and every remaining chord exit back to $16$ has total length at
   least $15$) and symmetrically $(16, \dots, 31)$ is a shortest path in $G_f \setminus F_2$.

#### Machine-checked counterexample

Formalized in `Papers/arxiv_2309_07964/Errata.lean` on `SimpleGraph (Fin (2 ^ (g + 1) - 1))`:

- `Papers.arxiv_2309_07964.literalTexGf`: the literal Section 3 graph $G_f$.
- `Papers.arxiv_2309_07964.literalTexGf_counterexample`: proves on `literalTexGf 4` (`Fin 31`)
  that `F.card = 4` and exhibits `F₁, F₂` with `F₁.card = 2` and `F₂.card = 2` partitioning the
  outer spine replacement path `p` into `p = p₁.append p₂` such that `p` is a replacement path
  avoiding `F`, `p₁` is a replacement path avoiding `F₁`, and `p₂` is a replacement path avoiding
  `F₂`.

#### Repaired construction and theorems

In `Papers/arxiv_2309_07964/BlockGadget.lean`, `GluedGadget.lean`, and `LowerBound.lean`:

- `Papers.arxiv_2309_07964.blockGraph` defines the repaired single-block simple graph $H(m, M)$
  with height $h = \lfloor(m + 1) / 2\rfloor + 1$, exactly $m$ chords (`blockChordSet_card`), and
  $M$ parallel length-$2$ subdivided spine paths between consecutive spine vertices (scaling every
  spine distance by $2$ and every chord by $1$, or equivalently requiring $\ge M$ edge deletions to
  sever any spine step while keeping $H(m, M)$ a loopless simple graph).
- Setting $M > r$ ensures no fault set $F'$ of size $\le r$ can sever any spine step, making the
  paper's two-case shortcut analysis (`block_left_faults_ge`, `block_right_faults_ge`,
  `gluedHalfArc_faults_ge`) completely rigorous against arbitrary edge-fault sets $F' \subseteq
  E(G)$ and establishing all Section 3 lower bounds unconditionally (`isRestorable_two_sub_two_false`,
  `isRestorable_two_mul_div_sub_two_false`, `isRestorable_two_mul_sub_one_div_sub_two_false`, and
  `main_result`).

## Source & Attribution

- **Title**: *Improved Shortest Path Restoration Lemmas for Multiple Edge Failures: Trade-offs Between Fault-tolerance and Subpaths*
- **Author(s)**: Greg Bodwin, Lily Wang
- **Copyright**: Copyright © 2023 Greg Bodwin, Lily Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.07964 (`arXiv:2309.07964v2`); arXiv cs.DS (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, intermediate lemma, proposition, theorem, corollary, and algorithm in
`arXiv:2309.07964v2` is formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside `namespace Papers.arxiv_2309_07964`, with zero `megatheorem`s and zero open
conjecture assumptions. All graph-theoretic statements are formulated universe-polymorphically on
Mathlib's `SimpleGraph`, `SimpleGraph.Walk`, `SimpleGraph.deleteEdges`, Hall's marriage theorem
(`Finset.all_card_le_biUnion_card_iff_existsInjective'`), and `PaperLib`'s geodesic and
weighted-graph metric APIs (`SimpleGraph.Walk.IsGeodesic`, `SimpleGraph.Walk.weight`,
`SimpleGraph.weightedDist`, `SimpleGraph.IsPosEdgeWeight`).

For restorability of `(q, r)` relative to `f` faults, the primary predicate `IsRestorable` takes
signed fault budgets `r : ℤ` (with `r < 0` empty), so multiplicative lower bounds such as
`¬ IsRestorable f (2 * k) (⌊f / k⌋ - 2)` hold unconditionally for all `k ≥ 1` and `f : ℕ`;
companion `ℕ`-valued `IsRestorableNat` theorems are also proved (with explicit `2 * k ≤ f` guards
where `ℕ` subtraction would otherwise truncate at `0`, shown sharp in
`isRestorableNat_trunc_counterexample`). See `## Formalization Notes` for the Section 3 lower-bound graph
chord-indexing and single-edge spine discrepancy (`literalTexGf_counterexample`) and its repair in
`BlockGadget.lean`, `GluedGadget.lean`, and `LowerBound.lean`.

## Module Mapping

| Module | Paper Sections & Labels | Contents |
|:--- |:--- |:--- |
| `Defs.lean` | §1, §2 | `IsShortestWalk` (bridged to `Walk.IsGeodesic`), `IsReplacementPathFor`, `IsFaultReplacementPath`, `IsIntFaultReplacementPath` |
| `WalkPartitions.lean` | §2 | `walkSlice`, `WalkPartition`, `IsRestorable`, `IsRestorableNat`, and restorability monotonicity remarks |
| `BaselineRestoration.lean` | §1.1, §1.2 | Afek–Bremler-Barr–Kaplan–Cohen–Merritt `(f + 1, 0)` Original Restoration Lemma and `(f - r + 1, r)` additive tradeoff |
| `BlockGadget.lean` | §3 | Repaired single-block gadget `blockGraph` (`H(m, M)`), `blockChordSet`, and left/right half-arc chord-fault lower bounds |
| `GluedGadget.lean` | §3 | Series-glued multi-block graph `gluedGraph`, `gluedCanonicalWalk`, and half-arc fault lower bound `gluedHalfArc_faults_ge` |
| `LowerBound.lean` | §1, §3 | `(2, f - 2)` warmup lower bound, `(2k, ⌊f / k⌋ - 2)` multiplicative lower bound, and `(2k - 1, ⌊f / k⌋ - 2)` odd-subpath corollary |
| `Errata.lean` | §3 | `literalTexGf`, `literalTexGf_counterexample` (`N = 31`, `4` chords), and `IsRestorableNat` domain-sharpness witness |
| `FSPairs.lean` | §1.4, §4 | Shortcuts `IsShortcut`, first-fault extraction `firstFaultWalk`, base faults, FS pairs, Hall validity reduction, and injective matching |
| `UpperBound.lean` | §1, §4 | Pre-light/post-light dichotomy, at-most-4 FS-pair bound per fault, total `4|F|` FS-pair bound, greedy chain bound, and `(8k + 1, ⌊f / k⌋)` upper bound |
| `WeightedDefs.lean` | §1.2, §5 | Symmetric nonnegative/positive edge weights (bridged to `Walk.weight` and `weightedDist`), `InterleavedWalkPartition`, and greedy chain extraction |
| `WeightedUpperBound.lean` | §1.2, §5 | Weighted baseline/additive restoration, weighted FS pairs and Hall reduction, and weighted interleaved `(8k + 1, ⌊f / k⌋)` restoration |
| `MatchingAlg.lean` | §6 | Executable augmenting-path bipartite matching `bipartiteMatchOrHall` returning either a saturating injection or a Hall-violating subset, with explicit step bound |
| `ShortestPathAlg.lean` | §6 | Executable unweighted BFS (`bfsDist`) and weighted Bellman–Ford (`bellmanFordDist`) distance computations with exactness proofs and `O(\|V\|^3)` step bounds |
| `UnweightedAlg.lean` | §1.3, §6 | Executable `checkLeftBaseFault`, `checkRightBaseFault`, `faultReduce`, binary-search `computeSubpaths`, correctness specs, and worst-case polynomial operation bounds |
| `Algorithm.lean` | §1, §1.3, §6.2 | Weighted base-fault checks, `weightedFaultReduce`, `weightedComputeSubpaths`, polynomial step bounds, and combined `main_result` / `main_result_nat` |
