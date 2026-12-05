# A Dynamic Data Structure for Representing Timed Transitive Closures on Disk

Lean 4 (`v4.36.0`) formalization of all mathematical definitions, algorithms, correctness proofs, and disk-page complexity bounds in:

- **Luiz F. Afra Brito, Marcelo Keese Albertini, Bruno A. N. Travençolo**, *"A Dynamic Data Structure for Representing Timed Transitive Closures on Disk"*, `arXiv:2306.13937` (2023).

All definitions, functional-correctness proofs, and worst-case disk-page complexity bounds (Sections 2–4 and Appendix A: Definitions 1–6, Lemma 1, Algorithms 1–4, and Theorems 2–5) are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero custom axioms. Section 5 (`main.tex:568-705`) reports empirical wall-clock runtime benchmarks and contains no mathematical claims to formalize.

## Source & Attribution

- **Title**: *A Dynamic Data Structure for Representing Timed Transitive Closures on Disk*
- **Author(s)**: Luiz F. Afra Brito, Marcelo Keese Albertini, Bruno A. N. Travençolo
- **Copyright**: Copyright © 2023 Luiz F. Afra Brito, Marcelo Keese Albertini, Bruno A. N. Travençolo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.13937 (`arXiv:2306.13937`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Reused

- **`Cslib.Algorithms.Lean.TimeM`**: Time/cost-tracking monad `TimeM ℕ` separating functional correctness (`.ret`) from exact worst-case disk-page counts (`.time`).
- **`CslibFrontier.Foundations.Analysis.Asymptotics.CostBound` (`Cslib.CostIsBigO`)**: Canonical asymptotic cost-bound predicate used to state Theorems 2, 3, 4, and 5 and `is_connected` complexity.
- **`CslibFrontier.DataStructure.BPlusTree.{Basic,Height,Insert,MinMax}` (`Cslib.DataStructure.BPlusTree`)**: Canonical B+-tree carrier, `IsWF` / `Balanced` / `Occupied` / `Separated` / `Good` invariants, node-split machinery (`InsertResult.ofNode`), minimum-key lookup (`min?`), and the logarithmic height bound `IsWF.height_le_log`.
- **`Mathlib`**: `Asymptotics.IsTheta` / `IsBigO`, `Real.logb`, `Nat.log`, `Finset`, `WithTop ℕ`, and `WithBot ℕ`.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2306_13937.lean` | Root umbrella re-exporting all submodules. |
| `Papers/arxiv_2306_13937/Defs.lean` | Temporal graphs, journeys (Def. 1), reachability (Def. 2), R-tuples (Def. 3), left/right expansions (Def. 4), inclusions (Def. 5), redundancy (Def. 6), and **Lemma 1** ($\Theta(n^2 \tau)$). |
| `Papers/arxiv_2306_13937/DiskEncoding.lean` | Linear array mappings $F_{\mathrm{out}}$, $F_{\mathrm{in}}$, paged disk model `DiskTTC`, low-level operations (`read_cell`, `write_cell`, `read_adjacency`, `write_adjacency`), `IsValidDiskTTC`, and exact bijection with $\mathcal{R}^*_{\mathrm{left}}$ / $\mathcal{R}^*_{\mathrm{right}}$. |
| `Papers/arxiv_2306_13937/Operations.lean` | **Algorithm 1** (`add_contact`) correctness and **Theorem 2** ($O(n^2 \tau / B)$); `can_reach` ($1$ page) and `is_connected` ($O(n^2 / B)$); **Algorithm 2** (`reconstruct_journey`) correctness and **Theorem 3** ($O(n / B)$). |
| `Papers/arxiv_2306_13937/BPlusTreeJoin.lean` | **Algorithm 3** (`join` on `Cslib.DataStructure.BPlusTree`) correctness and **Theorem 4** ($O(\lvert \mathrm{height}(T_{\mathrm{left}}) - \mathrm{height}(T_{\mathrm{right}}) \rvert)$). |
| `Papers/arxiv_2306_13937/BPlusTreeSplit.lean` | **Algorithm 4** (`split` on `Cslib.DataStructure.BPlusTree`) correctness and **Theorem 5** ($O(\log_B(\tau))$). |
| `Papers/arxiv_2306_13937/Witnesses.lean` | Concrete non-degenerate intended-domain witnesses (Figure 2 temporal graph & disk TTC, Lemma 1 cardinalities, and height-2 B+-tree `join`/`split` examples). |

## Mapping from Source Paper to Lean Declarations

All declarations live in `namespace Papers.arxiv_2306_13937`.

| Paper Item (`main.tex`) | Lean Declaration(s) | Summary |
| :--- | :--- | :--- |
| Temporal graph (`main.tex:224-239`) | `Contact`, `TemporalGraph`, `TemporalGraph.HasContact`, `TemporalGraph.addContact` | Directed temporal graph $\mathcal{G} = (V, E, \mathcal{T}, \rho, \delta)$ with $\mathcal{T} = [1, \tau]$ and constant latency $\delta$. |
| Definition 1 (`def:journey`, `main.tex:241-257`) | `IsJourney`, `journeyDeparture`, `journeyArrival`, `journeyDuration`, `IsTrivialJourney` | Valid non-decreasing contact walks with latency $\delta$ between consecutive hops. |
| Definition 2 (`def:reachability`, `main.tex:259-265`) | `CanReach`, `IsTemporallyConnected`, `canReach_addContact_iff` | Temporal reachability in $[t_1, t_2]$ and exact characterization after non-chronological contact insertion. |
| Definition 3 (`main.tex:267-273`) | `RTuple`, `ValidRTuple`, `validRTuples` | Reachability tuples $(u, v, t^-, t^+)$ witnessing journeys from $u$ to $v$. |
| Definition 4 (`main.tex:284-292`) | `leftExpansion`, `rightExpansion`, `leftExpandedSet`, `rightExpandedSet` | Left-expanded tuples $(u, v, t, t^+)$ ($1 \le t \le t^-$) and right-expanded tuples $(u, v, t^-, t)$ ($t^+ \le t \le \tau + \delta$). |
| Definition 5 (`main.tex:294-301`) | `LeftIncluded`, `RightIncluded` | Left inclusion $\subseteq_{\mathrm{left}}$ and right inclusion $\subseteq_{\mathrm{right}}$. |
| Definition 6 (`def:redundancy`, `main.tex:303-317`) | `IsLeftRedundant`, `IsRightRedundant`, `IsLeftNonRedundant`, `IsRightNonRedundant` | Left/right redundancy and non-redundancy of expanded R-tuple sets. |
| **Lemma 1** (`lemma:number`, `main.tex:319-330`) | `card_le_of_isLeftNonRedundant`, `card_le_of_isRightNonRedundant`, `maxLeftNonRedundantCard_eq`, `maxRightNonRedundantCard_eq`, `maxLeftNonRedundantCard_isTheta`, `maxRightNonRedundantCard_isTheta`, `simple_nonRedundant_card_isTheta` | Maximum cardinality of left/right non-redundant expanded R-tuple sets is exact $n^2 \tau$ (and $n(n-1)\tau$ on loopless graphs), establishing $\Theta(n^2 \tau)$. |
| Linear disk encoding & I/O ops (§3.2, `main.tex:347-374`) | `mapOut`, `mapIn`, `pagesSpanned`, `DiskTTC`, `DiskTTC.readCellOut`, `DiskTTC.writeCellOut`, `DiskTTC.readAdjOut`, `DiskTTC.writeAdjOut`, `DiskTTC.readAdjIn`, `DiskTTC.writeAdjIn`, `IsValidDiskTTC`, `outArr_represents_leftNonRedundant`, `inTime_represents_rightNonRedundant` | 1D array bijections $F_{\mathrm{out}}$, $F_{\mathrm{in}}$ with contiguous rows and sequential time-stepping, page-counted disk primitives ($1$ page / $O(n/B)$ pages), and exact representation of $\mathcal{R}^*_{\mathrm{left}}$ and $\mathcal{R}^*_{\mathrm{right}}$. |
| **Algorithm 1** (`alg:1-disk`, `main.tex:411-463`) | `addContactDisk`, `addContactsDisk`, `addContactDisk_correct`, `addContactsDisk_correct` | Non-chronological `add_contact(u, v, t)` maintaining $M_{\mathrm{out}}$ and successor-augmented $M_{\mathrm{in}}$, proved fully correct for arbitrary insertion orders. |
| **Theorem 2** (`the:cost-algb-disk`, `main.tex:495-507`) | `time_addContactDisk_le`, `time_addContactDisk_le_real`, `addContactDisk_costIsBigO` | Algorithm 1 accesses $O(n^2 \tau / B)$ pages on disk in the worst case. |
| Reachability & connectivity (§4.2, `main.tex:509-516`) | `canReachDisk`, `time_canReachDisk`, `canReachDisk_correct`, `isConnectedDisk`, `time_isConnectedDisk_le`, `isConnectedDisk_correct`, `isConnectedDisk_costIsBigO` | `can_reach` in $1$ page and `is_connected` in $O(n^2 / B)$ pages, both proved exact. |
| **Algorithm 2** (`alg:2-disk`, `main.tex:518-553`) | `reconstructJourneyDisk`, `reconstructJourneyDisk_correct` | `reconstruct_journey(u, v, t_1, t_2)` returns `[]` iff unreachable, and a valid simple journey of length $\le n$ in $[t_1, t_2]$ iff reachable ($\delta \ge 1, u \ne v$). |
| **Theorem 3** (`main.tex:555-566`) | `time_reconstructJourneyDisk_le`, `time_reconstructJourneyDisk_le_real`, `reconstructJourneyDisk_costIsBigO` | Algorithm 2 sequentially accesses $O(n / B)$ pages on disk. |
| **Algorithm 3** (`alg:join`, `main.tex:758-785`) | `mergeOrShareLeaf`, `mergeOrShareNode`, `joinRightAux`, `joinLeftAux`, `bPlusJoinM`, `bPlusJoin`, `bPlusJoinM_correct` | B+-tree `join` on `Cslib.DataStructure.BPlusTree`, proved to preserve `IsWF`, concatenate `toList`, and avoid root growth when the strictly taller tree has root width $\le 2t - 2$. |
| **Theorem 4** (`main.tex:787-800`) | `time_bPlusJoinM_le`, `bPlusJoinM_costIsBigO` | Algorithm 3 accesses at most $2 \lvert \mathrm{height}(T_{\mathrm{left}}) - \mathrm{height}(T_{\mathrm{right}}) \rvert + 5$ pages, i.e., $O(\lvert \mathrm{height}(T_{\mathrm{left}}) - \mathrm{height}(T_{\mathrm{right}}) \rvert)$. |
| **Algorithm 4** (`alg:split`, `main.tex:816-833`) | `mkCollapsedNode`, `splitLeaf`, `splitNonLeaf`, `bPlusSplitM`, `bPlusSplit`, `bPlusSplitM_correct` | B+-tree `split` around key $k$ into $(T_{\mathrm{left}}, T_{\mathrm{right}})$ with keys $< k$ and $\ge k$, preserving `IsWF` and never increasing height. |
| **Theorem 5** (`main.tex:835-851`) | `time_bPlusSplitM_le_height`, `time_bPlusSplitM_le_natLog`, `time_bPlusSplitM_le_logb`, `bPlusSplitM_costIsBigO` | Algorithm 4 accesses at most $17 \cdot \mathrm{height}(T) \le 34 \log_B(\tau) + 17$ pages via the telescoping height potential, establishing $O(\log_B(\tau))$ pages for $2 \le B \le 2t$. |
| Concrete witnesses (Figs. 1–2, App. A) | `fig2Disk_valid`, `fig2Disk_canReach_twoHop`, `fig2Disk_not_canReach_reverse`, `fig2_not_connected`, `fig2Disk_reconstruct_twoHop`, `lemma1_concrete_witness`, `sampleJoin_unequalHeight_witness`, `sampleJoin_equalHeight_witness`, `sampleSplit_interior_witness` | Non-degenerate intended-domain witnesses inhabiting Figure 2 (`n = 3, \tau = 4, \delta = 1`), Lemma 1, and height-2 B+-tree joins and splits. |

## Implementation and Modeling Notes

- **0-based vertex indexing (`Fin n`)**: In Section 3.2 (`main.tex:356-364`), the formulas $F_{\mathrm{out}}(u, t^-, v) = n(u\tau + \tau - (t^- + 1)) + v + 1$ and $F_{\mathrm{in}}(v, t^+, u) = n(v\tau + t^+ - \delta) + u + 1$ assume 0-based vertex identifiers $0, \dots, n - 1$ (and 0-based departure offsets $t^- \in \{0, \dots, \tau - 1\}$ / shifted arrivals $t^+ - \delta \in \{0, \dots, \tau - 1\}$), producing 1-based positions in $[1, n^2\tau]$. `DiskEncoding.lean` formalizes these exact formulas on `Fin n` and `Fin τ`.
- **Strictness in Definition 6**: Left/right redundancy (`main.tex:303-317`) compares an R-tuple $r$ against a distinct tuple $r' \neq r$ in the set; `IsLeftRedundant` and `IsRightRedundant` record this standard strictness condition explicitly.
- **Boundary timestamps in Algorithm 1**: In `main.tex:423-424`, $t^-$ is read from $M_{\mathrm{in}}[u, t, \cdot]$ (which is $\bot$ whenever $t < 1 + \delta$) and $t^+$ from $M_{\mathrm{out}}[v, t + \delta, \cdot]$ (which is $\top$ whenever $t + \delta > \tau$). `DiskTTC` represents out-of-range cells as $\bot$ / $\top$ so `addContactDisk` handles boundary contacts $t < 1 + \delta$ and $t + \delta > \tau$ uniformly.
- **Proof exposition note on Lemma 1**: The prose proof of Lemma 1 (`main.tex:328-329`) swaps the words "arrival" and "departure" in the final sentence; Lemma 1's statement itself is completely true and proved directly in `Defs.lean` for both general and loopless temporal graphs.
- **Equal-height constant in Theorem 4**: When $\mathrm{height}(T_{\mathrm{left}}) = \mathrm{height}(T_{\mathrm{right}})$, Algorithm 3 performs $O(1)$ page accesses (bounded by `5` in `time_bPlusJoinM_le`); `bPlusJoinM_costIsBigO` expresses $O(\lvert \mathrm{height}(T_{\mathrm{left}}) - \mathrm{height}(T_{\mathrm{right}}) \rvert)$ as $d \to \infty$ via `Cslib.CostIsBigO`.

## Verification

```bash
lake build
lake exe module-system Papers.arxiv_2306_13937
lake exe axioms --module Papers.arxiv_2306_13937
lake exe runLinter --no-build
```
