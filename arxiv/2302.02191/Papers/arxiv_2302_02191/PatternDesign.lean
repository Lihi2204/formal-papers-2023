module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar M. Sleem, Mohamed Salah Ibrahim,
   Akshay Malhotra, Mihaela Beluri, and Philip Pietraski, "Unsupervised Learning for
   Pilot-free Transmission in 3GPP MIMO Systems", arXiv:2302.02191 (v1),
   https://arxiv.org/abs/2302.02191. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied.
   See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Resource Grid Indexing, CCA Repetition Patterns, and Sub-Gridding

This module formalizes the 3GPP New Radio (NR) time-frequency resource grid (RG) linear indexing,
the canonical correlation analysis (CCA) repetition pattern structure, the data repetition operator
across source and destination resource elements (REs), the time-bandwidth coherence (TBC) block
vicinity partition, sub-gridding across resource block sub-grids (SGs) with per-layer resource
block (PL-RB) symmetry, and concrete instantiations of time-domain, frequency-domain, DM-RS pilot,
and multi-layer shifted non-overlapping CCA repetition patterns.

In a resource grid of $N_{\mathrm{RB}}$ resource blocks, each resource block comprises $12$
sub-carriers vertically and $14$ OFDM symbols horizontally ($12 \times 14 = 168$ REs per RB).
An RE at $0$-based coordinate $(m, n)$ with $0 \le m < 12 N_{\mathrm{RB}}$ and $0 \le n < 14$ is
assigned the $1$-based matrix linear index
$$i_{m, n} = 12 n N_{\mathrm{RB}} + m + 1 \in \mathcal{I}_{\mathrm{RE}}
  = \{1, \dots, 168 N_{\mathrm{RB}}\}.$$
For each transmission layer $\ell$, the grid $\mathcal{I}_{\mathrm{RE}}$ is partitioned into two
disjoint sets $\mathcal{I}_{\mathrm{data}}^\ell$ (of cardinality $N_{\mathrm{data}}$) and
$\mathcal{I}_{\mathrm{res}}^\ell$ (of cardinality $N_{\mathrm{res}}$). A CCA pattern
$\mathcal{P}^\ell = (\mathcal{I}_{\mathrm{s}}^\ell, \mathcal{I}_{\mathrm{d}}^\ell)$ consists of a
proper source subset $\mathcal{I}_{\mathrm{s}}^\ell \subset \mathcal{I}_{\mathrm{data}}^\ell$ and a
destination subset $\mathcal{I}_{\mathrm{d}}^\ell \subseteq \mathcal{I}_{\mathrm{res}}^\ell$ of
equal cardinality $|\mathcal{I}_{\mathrm{d}}^\ell| = |\mathcal{I}_{\mathrm{s}}^\ell| = \bar{N}
< N_{\mathrm{data}}$. Repeating the data symbols from $\mathcal{I}_{\mathrm{s}}^\ell$ onto
$\mathcal{I}_{\mathrm{d}}^\ell$ leaves $N_{\mathrm{data}} - \bar{N}$ non-common data REs
partitioned across the two TBC block vicinity regions $\mathfrak{B}_1^\ell$ and
$\mathfrak{B}_2^\ell$:
$$N_{\mathfrak{B}_1 \ell} + N_{\mathfrak{B}_2 \ell} = N_{\mathrm{data}} - \bar{N}.$$
When the resource grid is divided into sub-grids of $N_{\mathrm{BSG}}$ RBs with a symmetric PL-RB
pattern of size $\bar{\bar{N}}$ per RB, the sub-grid view length satisfies
$$\bar{N} = \bar{\bar{N}} N_{\mathrm{BSG}}.$$

## Main declarations

* `Papers.arxiv_2302_02191.reLinearIndex`: the $1$-based matrix linear index
  $i_{m, n} = 12 n N_{\mathrm{RB}} + m + 1$ of an RE at $0$-based coordinate $(m, n)$.
* `Papers.arxiv_2302_02191.reLinearIndex_def`: definitional unfolding of `reLinearIndex`.
* `Papers.arxiv_2302_02191.reLinearIndex_pos`: positivity $1 \le i_{m, n}$.
* `Papers.arxiv_2302_02191.reLinearIndex_le`: upper bound $i_{m, n} \le 168 N_{\mathrm{RB}}$ for
  valid grid coordinates $m < 12 N_{\mathrm{RB}}$ and $n < 14$.
* `Papers.arxiv_2302_02191.reLinearIndex_injective`: injectivity of $(m, n) \mapsto i_{m, n}$ on the
  sub-carrier range $m < 12 N_{\mathrm{RB}}$.
* `Papers.arxiv_2302_02191.resourceGridIndices`: the full RE index set
  $\mathcal{I}_{\mathrm{RE}} = \{1, \dots, 168 N_{\mathrm{RB}}\}$.
* `Papers.arxiv_2302_02191.resourceGridIndices_def`: definitional unfolding of
  `resourceGridIndices`.
* `Papers.arxiv_2302_02191.mem_resourceGridIndices`: membership characterization for
  `resourceGridIndices`.
* `Papers.arxiv_2302_02191.card_resourceGridIndices`:
  $|\mathcal{I}_{\mathrm{RE}}| = 168 N_{\mathrm{RB}}$.
* `Papers.arxiv_2302_02191.reLinearIndex_mem_resourceGridIndices`: valid coordinates $(m, n)$ map
  into $\mathcal{I}_{\mathrm{RE}}$.
* `Papers.arxiv_2302_02191.ResourceGridLayout`: disjoint partition
  $\mathcal{I}_{\mathrm{RE}} = \mathcal{I}_{\mathrm{data}}^\ell \cup
  \mathcal{I}_{\mathrm{res}}^\ell$ of a resource grid of $N_{\mathrm{RB}}$ RBs into data and
  reserved REs.
* `Papers.arxiv_2302_02191.ResourceGridLayout.nData`: cardinality
  $N_{\mathrm{data}} = |\mathcal{I}_{\mathrm{data}}^\ell|$.
* `Papers.arxiv_2302_02191.ResourceGridLayout.nData_def`: definitional unfolding of `nData`.
* `Papers.arxiv_2302_02191.ResourceGridLayout.nRes`: cardinality
  $N_{\mathrm{res}} = |\mathcal{I}_{\mathrm{res}}^\ell|$.
* `Papers.arxiv_2302_02191.ResourceGridLayout.nRes_def`: definitional unfolding of `nRes`.
* `Papers.arxiv_2302_02191.ResourceGridLayout.data_subset_grid`:
  $\mathcal{I}_{\mathrm{data}}^\ell \subseteq \mathcal{I}_{\mathrm{RE}}$.
* `Papers.arxiv_2302_02191.ResourceGridLayout.res_subset_grid`:
  $\mathcal{I}_{\mathrm{res}}^\ell \subseteq \mathcal{I}_{\mathrm{RE}}$.
* `Papers.arxiv_2302_02191.ResourceGridLayout.nData_add_nRes`:
  $N_{\mathrm{data}} + N_{\mathrm{res}} = 168 N_{\mathrm{RB}}$.
* `Papers.arxiv_2302_02191.CcaRepetitionPattern`: a CCA repetition pattern
  $\mathcal{P}^\ell = (\mathcal{I}_{\mathrm{s}}^\ell, \mathcal{I}_{\mathrm{d}}^\ell)$ with
  $\mathcal{I}_{\mathrm{s}}^\ell \subset \mathcal{I}_{\mathrm{data}}^\ell$,
  $\mathcal{I}_{\mathrm{d}}^\ell \subseteq \mathcal{I}_{\mathrm{res}}^\ell$, and
  $|\mathcal{I}_{\mathrm{d}}^\ell| = |\mathcal{I}_{\mathrm{s}}^\ell|$.
* `Papers.arxiv_2302_02191.CcaRepetitionPattern.viewLength`: the common view length
  $\bar{N} = |\mathcal{I}_{\mathrm{s}}^\ell|$.
* `Papers.arxiv_2302_02191.CcaRepetitionPattern.viewLength_def`: definitional unfolding of
  `viewLength`.
* `Papers.arxiv_2302_02191.CcaRepetitionPattern.card_source_eq_viewLength`:
  $|\mathcal{I}_{\mathrm{s}}^\ell| = \bar{N}$.
* `Papers.arxiv_2302_02191.CcaRepetitionPattern.card_dest_eq_viewLength`:
  $|\mathcal{I}_{\mathrm{d}}^\ell| = \bar{N}$.
* `Papers.arxiv_2302_02191.CcaRepetitionPattern.source_subset_data`:
  $\mathcal{I}_{\mathrm{s}}^\ell \subseteq \mathcal{I}_{\mathrm{data}}^\ell$.
* `Papers.arxiv_2302_02191.CcaRepetitionPattern.viewLength_lt_nData`: strict inequality
  $\bar{N} < N_{\mathrm{data}}$.
* `Papers.arxiv_2302_02191.CcaRepetitionPattern.viewLength_le_nRes`: bound
  $\bar{N} \le N_{\mathrm{res}}$.
* `Papers.arxiv_2302_02191.CcaRepetitionPattern.disjoint_source_dest`: disjointness of source and
  destination RE index sets $\mathcal{I}_{\mathrm{s}}^\ell$ and $\mathcal{I}_{\mathrm{d}}^\ell$.
* `Papers.arxiv_2302_02191.CcaRepetitionPattern.source_subset_grid`:
  $\mathcal{I}_{\mathrm{s}}^\ell \subseteq \mathcal{I}_{\mathrm{RE}}$.
* `Papers.arxiv_2302_02191.CcaRepetitionPattern.dest_subset_grid`:
  $\mathcal{I}_{\mathrm{d}}^\ell \subseteq \mathcal{I}_{\mathrm{RE}}$.
* `Papers.arxiv_2302_02191.repeatDataOnPattern`: the data repetition operator copying symbols from
  source REs to destination REs via a pairing $\pi : \mathbb{N} \to \mathbb{N}$.
* `Papers.arxiv_2302_02191.repeatDataOnPattern_def`: definitional unfolding of
  `repeatDataOnPattern`.
* `Papers.arxiv_2302_02191.repeatDataOnPattern_of_mem_dest`: evaluation of `repeatDataOnPattern` on
  a destination index $i \in \mathcal{I}_{\mathrm{d}}^\ell$.
* `Papers.arxiv_2302_02191.repeatDataOnPattern_of_notMem_dest`: evaluation of `repeatDataOnPattern`
  outside $\mathcal{I}_{\mathrm{d}}^\ell$.
* `Papers.arxiv_2302_02191.repeatDataOnPattern_of_mem_data`: data symbols on
  $\mathcal{I}_{\mathrm{data}}^\ell$ are preserved unchanged by `repeatDataOnPattern`.
* `Papers.arxiv_2302_02191.repeatDataOnPattern_of_mem_source`: data symbols on
  $\mathcal{I}_{\mathrm{s}}^\ell$ are preserved unchanged by `repeatDataOnPattern`.
* `Papers.arxiv_2302_02191.repeatDataOnPattern_dest_eq_source`: the symbol transmitted at any
  destination RE $i \in \mathcal{I}_{\mathrm{d}}^\ell$ equals the symbol transmitted at its paired
  source RE $\pi(i) \in \mathcal{I}_{\mathrm{s}}^\ell$.
* `Papers.arxiv_2302_02191.CcaRepetitionPattern.nonCommonDataIndices`: the non-common data REs
  $\mathcal{I}_{\mathrm{data}}^\ell \setminus \mathcal{I}_{\mathrm{s}}^\ell$ lying in the vicinity
  of the two TBC blocks.
* `Papers.arxiv_2302_02191.CcaRepetitionPattern.nonCommonDataIndices_def`: definitional unfolding of
  `nonCommonDataIndices`.
* `Papers.arxiv_2302_02191.CcaRepetitionPattern.mem_nonCommonDataIndices`: membership
  characterization for `nonCommonDataIndices`.
* `Papers.arxiv_2302_02191.CcaRepetitionPattern.card_nonCommonDataIndices`:
  $|\mathcal{I}_{\mathrm{data}}^\ell \setminus \mathcal{I}_{\mathrm{s}}^\ell|
  = N_{\mathrm{data}} - \bar{N}$.
* `Papers.arxiv_2302_02191.CcaRepetitionPattern.vicinity_card_add_eq`: the TBC vicinity RE count
  identity $N_{\mathfrak{B}_1 \ell} + N_{\mathfrak{B}_2 \ell} = N_{\mathrm{data}} - \bar{N}$.
* `Papers.arxiv_2302_02191.CcaRepetitionPattern.viewLength_add_vicinity_card_eq_nData`: conservation
  of data REs $\bar{N} + N_{\mathfrak{B}_1 \ell} + N_{\mathfrak{B}_2 \ell} = N_{\mathrm{data}}$.
* `Papers.arxiv_2302_02191.subgridPatternIndices`: union
  $\bigcup_{m \in [N_{\mathrm{BSG}}]} \mathcal{I}_{x, j}^{\ell, m}$ of per-RB pattern indices across
  a sub-grid of $N_{\mathrm{BSG}}$ RBs.
* `Papers.arxiv_2302_02191.subgridPatternIndices_def`: definitional unfolding of
  `subgridPatternIndices`.
* `Papers.arxiv_2302_02191.mem_subgridPatternIndices`: membership characterization for
  `subgridPatternIndices`.
* `Papers.arxiv_2302_02191.card_subgridPatternIndices_eq_sum`: cardinality of a pairwise-disjoint
  sub-grid pattern equals the sum of per-RB cardinalities $\sum_m N_j^m$.
* `Papers.arxiv_2302_02191.card_subgridPatternIndices_of_symmetric`: under PL-RB symmetry with
  per-RB cardinality $\bar{\bar{N}}$, the sub-grid view length is
  $\bar{N} = \bar{\bar{N}} N_{\mathrm{BSG}}$.
* `Papers.arxiv_2302_02191.shiftPlrbIndex`: translates a single-RB PL-RB linear index into RB
  $r$ of an `nRB`-RB grid under the column-major linear indexing `reLinearIndex`.
* `Papers.arxiv_2302_02191.shiftPlrbIndex_def`,
  `Papers.arxiv_2302_02191.shiftPlrbIndex_reLinearIndex`,
  `Papers.arxiv_2302_02191.shiftPlrbIndex_one_zero`,
  `Papers.arxiv_2302_02191.shiftPlrbIndex_mem_resourceGridIndices`,
  `Papers.arxiv_2302_02191.shiftPlrbIndex_injective`: coordinate translation, identity on RB $0$
  for `nRB = 1`, grid inclusion, and injectivity for `shiftPlrbIndex`.
* `Papers.arxiv_2302_02191.shiftPlrbIndices`: translates a single-RB PL-RB index set into the
  $r$-th RB of an `nRB`-RB grid under `reLinearIndex`.
* `Papers.arxiv_2302_02191.shiftPlrbIndices_def`: definitional unfolding of `shiftPlrbIndices`.
* `Papers.arxiv_2302_02191.mem_shiftPlrbIndices`: membership characterization for
  `shiftPlrbIndices`.
* `Papers.arxiv_2302_02191.shiftPlrbIndices_subset_grid`: shifted PL-RB sets stay inside the
  target grid $\mathcal{I}_{\mathrm{RE}}(N_{\mathrm{RB}})$.
* `Papers.arxiv_2302_02191.card_shiftPlrbIndices`: translating into RB $r$ preserves PL-RB
  cardinality for $0 < N_{\mathrm{RB}}$.
* `Papers.arxiv_2302_02191.disjoint_shiftPlrbIndices`: translated PL-RB index sets in distinct
  RBs $r_1 \ne r_2 < N_{\mathrm{RB}}$ are disjoint.
* `Papers.arxiv_2302_02191.card_subgrid_shiftPlrbIndices`: concrete realization of the symmetric
  sub-grid view-length identity $\bar{N} = \bar{\bar{N}} N_{\mathrm{BSG}}$ for translated PL-RB
  patterns.
* `Papers.arxiv_2302_02191.subgrid_shiftPlrbIndices_subset_grid`: grid inclusion for translated
  sub-grid patterns.
* `Papers.arxiv_2302_02191.subgrid_shiftPlrb_symbolColumnIndices`: translating a single-RB symbol
  column across all RBs of a sub-grid recovers `symbolColumnIndices nBSG n`.
* `Papers.arxiv_2302_02191.symbolColumnIndices`: the set of all $12 N_{\mathrm{RB}}$ RE linear
  indices in a fixed OFDM symbol column $n$ across $N_{\mathrm{RB}}$ RBs.
* `Papers.arxiv_2302_02191.symbolColumnIndices_def`: definitional unfolding of
  `symbolColumnIndices`.
* `Papers.arxiv_2302_02191.mem_symbolColumnIndices`: membership characterization for
  `symbolColumnIndices`.
* `Papers.arxiv_2302_02191.card_symbolColumnIndices`: a symbol column across $N_{\mathrm{RB}}$ RBs
  has cardinality $12 N_{\mathrm{RB}}$.
* `Papers.arxiv_2302_02191.symbolColumnIndices_subset_grid`: any symbol column with $n < 14$ is a
  subset of $\mathcal{I}_{\mathrm{RE}}(N_{\mathrm{RB}})$.
* `Papers.arxiv_2302_02191.disjoint_symbolColumnIndices`: distinct OFDM symbol columns $n_1 \ne n_2$
  have disjoint RE index sets.
* `Papers.arxiv_2302_02191.timeRepetitionSourceIndices`: Pattern 1 (time repetition) source REs at
  OFDM symbol $n = 2$ on a sub-grid of $N_{\mathrm{BSG}} = 2$ RBs ($24$ sub-carriers).
* `Papers.arxiv_2302_02191.timeRepetitionDestIndices`: Pattern 1 (time repetition) destination REs
  at OFDM symbol $n = 9$ on a sub-grid of $N_{\mathrm{BSG}} = 2$ RBs ($24$ sub-carriers).
* `Papers.arxiv_2302_02191.timeRepetitionLayout`: concrete `ResourceGridLayout` on
  $N_{\mathrm{BSG}} = 2$ RBs ($336$ REs) for Pattern 1 time repetition.
* `Papers.arxiv_2302_02191.timeRepetitionPattern`: concrete `CcaRepetitionPattern` for Pattern 1
  time repetition with view length $\bar{N} = 24$.
* `Papers.arxiv_2302_02191.card_timeRepetitionSourceIndices`:
  $|\mathcal{I}_{\mathrm{s}}| = 24$ for Pattern 1.
* `Papers.arxiv_2302_02191.card_timeRepetitionDestIndices`:
  $|\mathcal{I}_{\mathrm{d}}| = 24$ for Pattern 1.
* `Papers.arxiv_2302_02191.timeRepetitionPattern_viewLength`: Pattern 1 has view length
  $\bar{N} = 24$.
* `Papers.arxiv_2302_02191.timeRepetitionLayout_nRes`: Pattern 1 reserves $N_{\mathrm{res}} = 24$
  REs.
* `Papers.arxiv_2302_02191.timeRepetitionLayout_nData`: Pattern 1 leaves $N_{\mathrm{data}} = 312$
  data REs.
* `Papers.arxiv_2302_02191.subcarrierRowIndices`: the set of all $14$ RE linear indices in a fixed
  sub-carrier row $m$ across $14$ OFDM symbols.
* `Papers.arxiv_2302_02191.subcarrierRowIndices_def`: definitional unfolding of
  `subcarrierRowIndices`.
* `Papers.arxiv_2302_02191.mem_subcarrierRowIndices`: membership characterization for
  `subcarrierRowIndices`.
* `Papers.arxiv_2302_02191.card_subcarrierRowIndices`: a sub-carrier row has cardinality $14$.
* `Papers.arxiv_2302_02191.subcarrierRowIndices_subset_grid`: any sub-carrier row with
  $m < 12 N_{\mathrm{RB}}$ is a subset of $\mathcal{I}_{\mathrm{RE}}(N_{\mathrm{RB}})$.
* `Papers.arxiv_2302_02191.disjoint_subcarrierRowIndices`: distinct sub-carrier rows
  $m_1 \ne m_2 < 12 N_{\mathrm{RB}}$ have disjoint RE index sets.
* `Papers.arxiv_2302_02191.freqRepetitionSourceIndices`: Pattern 2 (frequency repetition) source
  REs on sub-carriers $m \in \{0, 1\}$ across all $14$ OFDM symbols on $N_{\mathrm{BSG}} = 2$ RBs.
* `Papers.arxiv_2302_02191.freqRepetitionDestIndices`: Pattern 2 (frequency repetition) destination
  REs on sub-carriers $m \in \{12, 13\}$ across all $14$ OFDM symbols on $N_{\mathrm{BSG}} = 2$ RBs.
* `Papers.arxiv_2302_02191.freqRepetitionLayout`: concrete `ResourceGridLayout` on
  $N_{\mathrm{BSG}} = 2$ RBs ($336$ REs) for Pattern 2 frequency repetition.
* `Papers.arxiv_2302_02191.freqRepetitionPattern`: concrete `CcaRepetitionPattern` for Pattern 2
  frequency repetition with view length $\bar{N} = 28$.
* `Papers.arxiv_2302_02191.card_freqRepetitionSourceIndices`:
  $|\mathcal{I}_{\mathrm{s}}| = 28$ for Pattern 2.
* `Papers.arxiv_2302_02191.card_freqRepetitionDestIndices`:
  $|\mathcal{I}_{\mathrm{d}}| = 28$ for Pattern 2.
* `Papers.arxiv_2302_02191.freqRepetitionPattern_viewLength`: Pattern 2 has view length
  $\bar{N} = 28$.
* `Papers.arxiv_2302_02191.freqRepetitionLayout_nRes`: Pattern 2 reserves $N_{\mathrm{res}} = 28$
  REs.
* `Papers.arxiv_2302_02191.freqRepetitionLayout_nData`: Pattern 2 leaves $N_{\mathrm{data}} = 308$
  data REs.
* `Papers.arxiv_2302_02191.shiftedTimeRepetitionSourceIndices`: second-layer shifted time repetition
  source REs at OFDM symbol $n = 3$ on $N_{\mathrm{BSG}} = 2$ RBs.
* `Papers.arxiv_2302_02191.shiftedTimeRepetitionDestIndices`: second-layer shifted time repetition
  destination REs at OFDM symbol $n = 10$ on $N_{\mathrm{BSG}} = 2$ RBs.
* `Papers.arxiv_2302_02191.disjoint_timeRepetition_shifted_source`: the first-layer and shifted
  second-layer time repetition source RE sets are disjoint.
* `Papers.arxiv_2302_02191.disjoint_timeRepetition_shifted_dest`: the first-layer and shifted
  second-layer time repetition destination RE sets are disjoint.
* `Papers.arxiv_2302_02191.disjoint_timeRepetition_shifted_all`: the entire first-layer pattern
  $\mathcal{I}_{\mathrm{s}}^1 \cup \mathcal{I}_{\mathrm{d}}^1$ is disjoint from the shifted
  second-layer pattern $\mathcal{I}_{\mathrm{s}}^2 \cup \mathcal{I}_{\mathrm{d}}^2$.
* `Papers.arxiv_2302_02191.dmrsPilotIndices`: reserved DM-RS pilot RE indices in OFDM symbols
  $n \in \{2, 9\}$ across $N_{\mathrm{BSG}} = 2$ RBs.
* `Papers.arxiv_2302_02191.card_dmrsPilotIndices`:
  $|\mathcal{I}_{\mathrm{res}}^{\mathrm{DMRS}}| = 48$.
* `Papers.arxiv_2302_02191.dmrsLayout`: concrete `ResourceGridLayout` for the traditional DM-RS
  pilot structure on $2$ RBs ($48$ reserved pilot REs and $288$ data REs).
* `Papers.arxiv_2302_02191.dmrsLayout_nRes`: the two-symbol DM-RS layout reserves
  $N_{\mathrm{res}} = 48$ REs.
* `Papers.arxiv_2302_02191.dmrsLayout_nData`: the two-symbol DM-RS layout provides
  $N_{\mathrm{data}} = 288$ data REs.
* `Papers.arxiv_2302_02191.timeRepetitionLayout_nRes_lt_dmrsLayout_nRes`: CCA time repetition
  strictly reduces reserved RE overhead compared to reserving both symbol columns for DM-RS pilots
  ($24 < 48$).
* `Papers.arxiv_2302_02191.dmrsLayout_nData_lt_timeRepetitionLayout_nData`: CCA time repetition
  strictly increases available data REs compared to reserving both symbol columns for DM-RS pilots
  ($288 < 312$).

## Source correspondence

* Section III-A (Pattern Design, lines 154–160):
  * 3GPP RB dimensions ($12$ sub-carriers by $14$ OFDM symbols, $168$ REs per RB) and matrix linear
    indexing $i_{m, n} = 12 n N_{\mathrm{RB}} + m + 1$: `reLinearIndex`, `reLinearIndex_pos`,
    `reLinearIndex_le`, `reLinearIndex_injective`, `resourceGridIndices`,
    `card_resourceGridIndices`, `reLinearIndex_mem_resourceGridIndices`.
  * Resource grid partition $\mathcal{I}_{\mathrm{RE}} = \mathcal{I}_{\mathrm{data}}^\ell \cup
    \mathcal{I}_{\mathrm{res}}^\ell$ into disjoint data and reserved RE sets of cardinalities
    $N_{\mathrm{data}}$ and $N_{\mathrm{res}}$: `ResourceGridLayout`, `ResourceGridLayout.nData`,
    `ResourceGridLayout.nRes`, `ResourceGridLayout.nData_add_nRes`.
  * CCA pattern $\mathcal{P}^\ell = (\mathcal{I}_{\mathrm{s}}^\ell, \mathcal{I}_{\mathrm{d}}^\ell)$
    with $\mathcal{I}_{\mathrm{s}}^\ell \subset \mathcal{I}_{\mathrm{data}}^\ell$,
    $|\mathcal{I}_{\mathrm{s}}^\ell| = \bar{N} < N_{\mathrm{data}}$,
    $\mathcal{I}_{\mathrm{d}}^\ell \subseteq \mathcal{I}_{\mathrm{res}}^\ell$, and
    $|\mathcal{I}_{\mathrm{d}}^\ell| = |\mathcal{I}_{\mathrm{s}}^\ell| = \bar{N}$:
    `CcaRepetitionPattern`, `CcaRepetitionPattern.viewLength`,
    `CcaRepetitionPattern.viewLength_lt_nData`, `CcaRepetitionPattern.viewLength_le_nRes`,
    `CcaRepetitionPattern.disjoint_source_dest`.
* Section III-B (Data repetition, lines 161–171):
  * Repetition of the common signal $\mathbf{x}_{\mathrm{c}\ell}$ from
    $\mathcal{I}_{\mathrm{s}}^\ell$ onto $\mathcal{I}_{\mathrm{d}}^\ell$: `repeatDataOnPattern`,
    `repeatDataOnPattern_of_mem_dest`, `repeatDataOnPattern_of_mem_data`,
    `repeatDataOnPattern_of_mem_source`, `repeatDataOnPattern_dest_eq_source`.
  * TBC block vicinity partition identity
    $N_{\mathfrak{B}_1 \ell} + N_{\mathfrak{B}_2 \ell} = N_{\mathrm{data}} - \bar{N}$:
    `CcaRepetitionPattern.nonCommonDataIndices`,
    `CcaRepetitionPattern.card_nonCommonDataIndices`,
    `CcaRepetitionPattern.vicinity_card_add_eq`,
    `CcaRepetitionPattern.viewLength_add_vicinity_card_eq_nData`.
* Section III-C (Sub-gridding, lines 176–185):
  * Sub-grid pattern decomposition $\bigcup_{m \in [N_{\mathrm{BSG}}]} \mathcal{I}_{x, j}^{\ell, m}
    = \mathcal{I}_{x, j}^\ell$ and PL-RB symmetric view-length formula
    $\bar{N} = \bar{\bar{N}} N_{\mathrm{BSG}}$: `subgridPatternIndices`,
    `card_subgridPatternIndices_eq_sum`, `card_subgridPatternIndices_of_symmetric`,
    `shiftPlrbIndex`, `shiftPlrbIndices`, `shiftPlrbIndices_subset_grid`,
    `disjoint_shiftPlrbIndices`, `card_subgrid_shiftPlrbIndices`,
    `subgrid_shiftPlrbIndices_subset_grid`, `subgrid_shiftPlrb_symbolColumnIndices`.
* Figures 1–2 and Section IV (Simulation Results, lines 95–122, 196, and 214):
  * Traditional DM-RS structure (Figure 1, lines 95–100 and 125; modeled via two full reserved
    OFDM symbol columns $n \in \{2, 9\}$ rather than Figure 1's comb-2 even-sub-carrier layout)
    versus Pattern 1 (Figure 2a, time repetition concentrated in one OFDM symbol per view across
    all $24$ sub-carriers of $N_{\mathrm{BSG}} = 2$ RBs): `dmrsPilotIndices`, `dmrsLayout`,
    `timeRepetitionLayout`, `timeRepetitionPattern`, `timeRepetitionPattern_viewLength`,
    `timeRepetitionLayout_nRes_lt_dmrsLayout_nRes`,
    `dmrsLayout_nData_lt_timeRepetitionLayout_nData`.
  * Pattern 2 (Figure 2b, frequency repetition concentrated in two sub-carriers per view across all
    $14$ OFDM symbols of $N_{\mathrm{BSG}} = 2$ RBs): `freqRepetitionLayout`,
    `freqRepetitionPattern`, `freqRepetitionPattern_viewLength`.
  * Multi-layer shifted non-overlapping pattern (Section IV, line 214):
    `shiftedTimeRepetitionSourceIndices`, `shiftedTimeRepetitionDestIndices`,
    `disjoint_timeRepetition_shifted_source`, `disjoint_timeRepetition_shifted_dest`,
    `disjoint_timeRepetition_shifted_all`.
-/

public section

open Function
open scoped BigOperators

namespace Papers.arxiv_2302_02191

/-! ### 1. 3GPP NR Resource Block Constants and Matrix Linear Indexing -/

/-- The $1$-based matrix linear index $i_{m, n} = 12 n N_{\mathrm{RB}} + m + 1$ of a resource
element (RE) at $0$-based (sub-carrier, OFDM symbol) coordinate $(m, n)$ in a resource grid of
`nRB` resource blocks, where each resource block has $12$ sub-carriers vertically and $14$ OFDM
symbols horizontally. -/
@[nolint defsWithUnderscore]
def reLinearIndex (nRB m n : ℕ) : ℕ := 12 * n * nRB + m + 1

/-- Definitional expansion of `reLinearIndex`. -/
theorem reLinearIndex_def (nRB m n : ℕ) : reLinearIndex nRB m n = 12 * n * nRB + m + 1 := by rfl

/-- Every matrix linear index $i_{m, n}$ is at least $1$. -/
theorem reLinearIndex_pos (nRB m n : ℕ) : 1 ≤ reLinearIndex nRB m n := by
  rw [reLinearIndex_def]; omega

/-- For valid $0$-based grid coordinates $m < 12 N_{\mathrm{RB}}$ and $n < 14$, the matrix linear
index satisfies $i_{m, n} \le 168 N_{\mathrm{RB}}$. -/
theorem reLinearIndex_le {nRB m n : ℕ} (hm : m < 12 * nRB) (hn : n < 14) :
    reLinearIndex nRB m n ≤ 168 * nRB := by
  rw [reLinearIndex_def]
  have hn13 : n ≤ 13 := by omega
  have hmul : 12 * n * nRB ≤ 12 * 13 * nRB := by nlinarith
  omega

/-- The matrix linear indexing map $(m, n) \mapsto i_{m, n}$ is injective on the valid sub-carrier
range $m < 12 N_{\mathrm{RB}}$. -/
theorem reLinearIndex_injective {nRB m₁ n₁ m₂ n₂ : ℕ}
    (hm₁ : m₁ < 12 * nRB) (hm₂ : m₂ < 12 * nRB)
    (h : reLinearIndex nRB m₁ n₁ = reLinearIndex nRB m₂ n₂) :
    m₁ = m₂ ∧ n₁ = n₂ := by
  rw [reLinearIndex_def, reLinearIndex_def] at h
  have hn₁ : n₁ = n₂ := by
    by_contra hne
    rcases Ne.lt_or_gt hne with hlt | hgt
    · have h1 : n₁ + 1 ≤ n₂ := hlt
      have h2 : 12 * (n₁ + 1) * nRB ≤ 12 * n₂ * nRB := by nlinarith
      nlinarith
    · have h1 : n₂ + 1 ≤ n₁ := hgt
      have h2 : 12 * (n₂ + 1) * nRB ≤ 12 * n₁ * nRB := by nlinarith
      nlinarith
  subst hn₁
  exact ⟨by omega, rfl⟩

/-- The finite set $\mathcal{I}_{\mathrm{RE}} = \{1, \dots, 168 N_{\mathrm{RB}}\}$ of all $1$-based
resource element indices in a 3GPP NR resource grid of `nRB` resource blocks ($12 \times 14 = 168$
REs per resource block). -/
@[nolint defsWithUnderscore]
def resourceGridIndices (nRB : ℕ) : Finset ℕ := Finset.Icc 1 (168 * nRB)

/-- Definitional expansion of `resourceGridIndices`. -/
theorem resourceGridIndices_def (nRB : ℕ) :
    resourceGridIndices nRB = Finset.Icc 1 (168 * nRB) := by rfl

/-- Membership in `resourceGridIndices nRB` corresponds to $1 \le i \le 168 N_{\mathrm{RB}}$. -/
@[simp, grind =]
theorem mem_resourceGridIndices {nRB i : ℕ} :
    i ∈ resourceGridIndices nRB ↔ 1 ≤ i ∧ i ≤ 168 * nRB := by
  rw [resourceGridIndices_def, Finset.mem_Icc]

/-- A resource grid of `nRB` resource blocks contains exactly $168 N_{\mathrm{RB}}$ resource
elements. -/
@[simp, grind =]
theorem card_resourceGridIndices (nRB : ℕ) : (resourceGridIndices nRB).card = 168 * nRB := by
  rw [resourceGridIndices_def, Nat.card_Icc]; omega

/-- Every valid $0$-based (sub-carrier, OFDM symbol) coordinate $(m, n)$ with
$m < 12 N_{\mathrm{RB}}$ and $n < 14$ maps into `resourceGridIndices nRB`. -/
theorem reLinearIndex_mem_resourceGridIndices {nRB m n : ℕ}
    (hm : m < 12 * nRB) (hn : n < 14) :
    reLinearIndex nRB m n ∈ resourceGridIndices nRB := by
  rw [mem_resourceGridIndices]
  exact ⟨reLinearIndex_pos nRB m n, reLinearIndex_le hm hn⟩

/-! ### 2. Resource Grid Partition and CCA Repetition Pattern -/

/-- A partition $\mathcal{I}_{\mathrm{RE}} = \mathcal{I}_{\mathrm{data}}^\ell \cup
\mathcal{I}_{\mathrm{res}}^\ell$ of the resource grid of `nRB` resource blocks into two disjoint
sets of resource element indices: `dataIndices` ($\mathcal{I}_{\mathrm{data}}^\ell$, loaded with
data symbols) and `resIndices` ($\mathcal{I}_{\mathrm{res}}^\ell$, reserved for control signals or
data repetition). -/
@[ext]
structure ResourceGridLayout where
  /-- Number of resource blocks $N_{\mathrm{RB}}$ in the resource grid. -/
  nRB : ℕ
  /-- Set of data resource element indices $\mathcal{I}_{\mathrm{data}}^\ell$. -/
  dataIndices : Finset ℕ
  /-- Set of reserved resource element indices $\mathcal{I}_{\mathrm{res}}^\ell$. -/
  resIndices : Finset ℕ
  /-- Data and reserved resource element index sets are disjoint. -/
  disjoint_data_res : Disjoint dataIndices resIndices
  /-- Data and reserved resource element index sets partition the full resource grid. -/
  union_eq_grid : dataIndices ∪ resIndices = resourceGridIndices nRB

attribute [nolint defsWithUnderscore]
  ResourceGridLayout.nRB ResourceGridLayout.dataIndices ResourceGridLayout.resIndices

/-- Number of data resource elements $N_{\mathrm{data}} = |\mathcal{I}_{\mathrm{data}}^\ell|$ in a
resource grid layout. -/
@[nolint defsWithUnderscore]
def ResourceGridLayout.nData (L : ResourceGridLayout) : ℕ := L.dataIndices.card

/-- Definitional expansion of `ResourceGridLayout.nData`. -/
theorem ResourceGridLayout.nData_def (L : ResourceGridLayout) :
    L.nData = L.dataIndices.card := by rfl

/-- Number of reserved resource elements $N_{\mathrm{res}} = |\mathcal{I}_{\mathrm{res}}^\ell|$ in a
resource grid layout. -/
@[nolint defsWithUnderscore]
def ResourceGridLayout.nRes (L : ResourceGridLayout) : ℕ := L.resIndices.card

/-- Definitional expansion of `ResourceGridLayout.nRes`. -/
theorem ResourceGridLayout.nRes_def (L : ResourceGridLayout) :
    L.nRes = L.resIndices.card := by rfl

/-- The data index set $\mathcal{I}_{\mathrm{data}}^\ell$ is a subset of the full resource grid
$\mathcal{I}_{\mathrm{RE}}$. -/
theorem ResourceGridLayout.data_subset_grid (L : ResourceGridLayout) :
    L.dataIndices ⊆ resourceGridIndices L.nRB := by
  rw [← L.union_eq_grid]; exact Finset.subset_union_left

/-- The reserved index set $\mathcal{I}_{\mathrm{res}}^\ell$ is a subset of the full resource grid
$\mathcal{I}_{\mathrm{RE}}$. -/
theorem ResourceGridLayout.res_subset_grid (L : ResourceGridLayout) :
    L.resIndices ⊆ resourceGridIndices L.nRB := by
  rw [← L.union_eq_grid]; exact Finset.subset_union_right

/-- The counts of data and reserved resource elements sum to the total number of resource elements
$168 N_{\mathrm{RB}}$ in the resource grid. -/
@[simp, grind =]
theorem ResourceGridLayout.nData_add_nRes (L : ResourceGridLayout) :
    L.nData + L.nRes = 168 * L.nRB := by
  rw [ResourceGridLayout.nData_def, ResourceGridLayout.nRes_def,
    ← Finset.card_union_of_disjoint L.disjoint_data_res, L.union_eq_grid,
    card_resourceGridIndices]

/-- A canonical correlation analysis (CCA) repetition pattern
$\mathcal{P}^\ell = (\mathcal{I}_{\mathrm{s}}^\ell, \mathcal{I}_{\mathrm{d}}^\ell)$ on a resource
grid layout `L`, consisting of a proper source index subset
$\mathcal{I}_{\mathrm{s}}^\ell \subset \mathcal{I}_{\mathrm{data}}^\ell$ and a destination index
subset $\mathcal{I}_{\mathrm{d}}^\ell \subseteq \mathcal{I}_{\mathrm{res}}^\ell$ of equal
cardinality $|\mathcal{I}_{\mathrm{d}}^\ell| = |\mathcal{I}_{\mathrm{s}}^\ell| = \bar{N}$. -/
@[ext]
structure CcaRepetitionPattern (L : ResourceGridLayout) where
  /-- Source index set $\mathcal{I}_{\mathrm{s}}^\ell$ from which the common CCA signal is drawn. -/
  sourceIndices : Finset ℕ
  /-- Destination index set $\mathcal{I}_{\mathrm{d}}^\ell$ onto which the common CCA signal is
  repeated. -/
  destIndices : Finset ℕ
  /-- The source indices form a proper subset of the data indices
  ($\mathcal{I}_{\mathrm{s}}^\ell \subset \mathcal{I}_{\mathrm{data}}^\ell$). -/
  source_ssubset_data : sourceIndices ⊂ L.dataIndices
  /-- The destination indices lie within the reserved indices
  ($\mathcal{I}_{\mathrm{d}}^\ell \subseteq \mathcal{I}_{\mathrm{res}}^\ell$). -/
  dest_subset_res : destIndices ⊆ L.resIndices
  /-- The destination and source index sets have equal cardinality
  ($|\mathcal{I}_{\mathrm{d}}^\ell| = |\mathcal{I}_{\mathrm{s}}^\ell|$). -/
  card_dest_eq_card_source : destIndices.card = sourceIndices.card

attribute [nolint defsWithUnderscore]
  CcaRepetitionPattern.sourceIndices CcaRepetitionPattern.destIndices

/-- The common view length $\bar{N} = |\mathcal{I}_{\mathrm{s}}^\ell| =
|\mathcal{I}_{\mathrm{d}}^\ell|$ of a CCA repetition pattern. -/
@[nolint defsWithUnderscore]
def CcaRepetitionPattern.viewLength {L : ResourceGridLayout}
    (P : CcaRepetitionPattern L) : ℕ := P.sourceIndices.card

/-- Definitional expansion of `CcaRepetitionPattern.viewLength`. -/
theorem CcaRepetitionPattern.viewLength_def {L : ResourceGridLayout}
    (P : CcaRepetitionPattern L) : P.viewLength = P.sourceIndices.card := by rfl

/-- The cardinality of the source index set equals the view length $\bar{N}$. -/
@[simp, grind =]
theorem CcaRepetitionPattern.card_source_eq_viewLength {L : ResourceGridLayout}
    (P : CcaRepetitionPattern L) : P.sourceIndices.card = P.viewLength := by rfl

/-- The cardinality of the destination index set equals the view length $\bar{N}$. -/
@[simp, grind =]
theorem CcaRepetitionPattern.card_dest_eq_viewLength {L : ResourceGridLayout}
    (P : CcaRepetitionPattern L) : P.destIndices.card = P.viewLength :=
  P.card_dest_eq_card_source

/-- The source index set $\mathcal{I}_{\mathrm{s}}^\ell$ is a subset of the data index set
$\mathcal{I}_{\mathrm{data}}^\ell$. -/
theorem CcaRepetitionPattern.source_subset_data {L : ResourceGridLayout}
    (P : CcaRepetitionPattern L) : P.sourceIndices ⊆ L.dataIndices :=
  P.source_ssubset_data.subset

/-- The CCA view length $\bar{N} = |\mathcal{I}_{\mathrm{s}}^\ell|$ is strictly smaller than the
number of data resource elements $N_{\mathrm{data}} = |\mathcal{I}_{\mathrm{data}}^\ell|$. -/
theorem CcaRepetitionPattern.viewLength_lt_nData {L : ResourceGridLayout}
    (P : CcaRepetitionPattern L) : P.viewLength < L.nData :=
  Finset.card_lt_card P.source_ssubset_data

/-- The CCA view length $\bar{N} = |\mathcal{I}_{\mathrm{d}}^\ell|$ is at most the number of
reserved resource elements $N_{\mathrm{res}} = |\mathcal{I}_{\mathrm{res}}^\ell|$. -/
theorem CcaRepetitionPattern.viewLength_le_nRes {L : ResourceGridLayout}
    (P : CcaRepetitionPattern L) : P.viewLength ≤ L.nRes := by
  rw [← P.card_dest_eq_viewLength, ResourceGridLayout.nRes_def]
  exact Finset.card_le_card P.dest_subset_res

/-- The source and destination index sets $\mathcal{I}_{\mathrm{s}}^\ell$ and
$\mathcal{I}_{\mathrm{d}}^\ell$ of any CCA repetition pattern are disjoint. -/
theorem CcaRepetitionPattern.disjoint_source_dest {L : ResourceGridLayout}
    (P : CcaRepetitionPattern L) : Disjoint P.sourceIndices P.destIndices :=
  L.disjoint_data_res.mono P.source_subset_data P.dest_subset_res

/-- The source index set $\mathcal{I}_{\mathrm{s}}^\ell$ is contained in the full resource grid
$\mathcal{I}_{\mathrm{RE}}$. -/
theorem CcaRepetitionPattern.source_subset_grid {L : ResourceGridLayout}
    (P : CcaRepetitionPattern L) : P.sourceIndices ⊆ resourceGridIndices L.nRB :=
  P.source_subset_data.trans L.data_subset_grid

/-- The destination index set $\mathcal{I}_{\mathrm{d}}^\ell$ is contained in the full resource grid
$\mathcal{I}_{\mathrm{RE}}$. -/
theorem CcaRepetitionPattern.dest_subset_grid {L : ResourceGridLayout}
    (P : CcaRepetitionPattern L) : P.destIndices ⊆ resourceGridIndices L.nRB :=
  P.dest_subset_res.trans L.res_subset_grid

/-! ### 3. Data Repetition and TBC Block Vicinity Partition -/

/-- The data repetition operator on a resource grid: given a CCA repetition pattern `P`, an index
pairing `π : ℕ → ℕ` mapping destination indices in $\mathcal{I}_{\mathrm{d}}^\ell$ to their
corresponding source indices in $\mathcal{I}_{\mathrm{s}}^\ell$, and a transmit symbol assignment
`x : ℕ → ℂ`, places `x (π idx)` at each destination resource element `idx ∈ P.destIndices` while
leaving `x idx` unchanged everywhere else. -/
@[nolint defsWithUnderscore]
def repeatDataOnPattern {L : ResourceGridLayout} (P : CcaRepetitionPattern L)
    (π : ℕ → ℕ) (x : ℕ → ℂ) : ℕ → ℂ :=
  fun idx ↦ if idx ∈ P.destIndices then x (π idx) else x idx

/-- Definitional expansion of `repeatDataOnPattern`. -/
theorem repeatDataOnPattern_def {L : ResourceGridLayout} (P : CcaRepetitionPattern L)
    (π : ℕ → ℕ) (x : ℕ → ℂ) :
    repeatDataOnPattern P π x =
      fun idx ↦ if idx ∈ P.destIndices then x (π idx) else x idx := by rfl

/-- At any destination index `idx ∈ P.destIndices`, `repeatDataOnPattern` evaluates to the symbol
`x (π idx)`. -/
@[simp, grind =]
theorem repeatDataOnPattern_of_mem_dest {L : ResourceGridLayout} {P : CcaRepetitionPattern L}
    {π : ℕ → ℕ} {x : ℕ → ℂ} {idx : ℕ} (h : idx ∈ P.destIndices) :
    repeatDataOnPattern P π x idx = x (π idx) := by
  rw [repeatDataOnPattern_def]; simp [h]

/-- At any index `idx ∉ P.destIndices`, `repeatDataOnPattern` leaves the symbol `x idx`
unchanged. -/
@[simp, grind =]
theorem repeatDataOnPattern_of_notMem_dest {L : ResourceGridLayout} {P : CcaRepetitionPattern L}
    {π : ℕ → ℕ} {x : ℕ → ℂ} {idx : ℕ} (h : idx ∉ P.destIndices) :
    repeatDataOnPattern P π x idx = x idx := by
  rw [repeatDataOnPattern_def]; simp [h]

/-- On every data resource element `idx ∈ L.dataIndices`, `repeatDataOnPattern` preserves the
original data symbol `x idx`. -/
theorem repeatDataOnPattern_of_mem_data {L : ResourceGridLayout} {P : CcaRepetitionPattern L}
    {π : ℕ → ℕ} {x : ℕ → ℂ} {idx : ℕ} (h : idx ∈ L.dataIndices) :
    repeatDataOnPattern P π x idx = x idx := by
  apply repeatDataOnPattern_of_notMem_dest
  intro hdest
  exact Finset.disjoint_left.mp L.disjoint_data_res h (P.dest_subset_res hdest)

/-- On every source resource element `idx ∈ P.sourceIndices`, `repeatDataOnPattern` preserves the
source symbol `x idx`. -/
theorem repeatDataOnPattern_of_mem_source {L : ResourceGridLayout} {P : CcaRepetitionPattern L}
    {π : ℕ → ℕ} {x : ℕ → ℂ} {idx : ℕ} (h : idx ∈ P.sourceIndices) :
    repeatDataOnPattern P π x idx = x idx :=
  repeatDataOnPattern_of_mem_data (P.source_subset_data h)

/-- Whenever `idx ∈ P.destIndices` is paired with a source index `π idx ∈ P.sourceIndices`, the
transmitted symbol after repetition at `idx` equals the transmitted symbol after repetition at
`π idx`, creating two identical signal views of the common signal $\mathbf{x}_{\mathrm{c}\ell}$. -/
theorem repeatDataOnPattern_dest_eq_source {L : ResourceGridLayout} {P : CcaRepetitionPattern L}
    {π : ℕ → ℕ} {x : ℕ → ℂ} {idx : ℕ}
    (h : idx ∈ P.destIndices) (hπ : π idx ∈ P.sourceIndices) :
    repeatDataOnPattern P π x idx = repeatDataOnPattern P π x (π idx) := by
  rw [repeatDataOnPattern_of_mem_dest h, repeatDataOnPattern_of_mem_source hπ]

/-- The set $\mathcal{I}_{\mathrm{data}}^\ell \setminus \mathcal{I}_{\mathrm{s}}^\ell$ of
non-common data resource elements outside the source TBC block $\mathfrak{B}_1^\ell$, which are
partitioned into the vicinity regions of the two TBC blocks $\mathfrak{B}_1^\ell$ and
$\mathfrak{B}_2^\ell$ for equalization by the CCA combiners $\mathbf{q}_{1\ell}^*$ and
$\mathbf{q}_{2\ell}^*$. -/
@[nolint defsWithUnderscore]
def CcaRepetitionPattern.nonCommonDataIndices {L : ResourceGridLayout}
    (P : CcaRepetitionPattern L) : Finset ℕ :=
  L.dataIndices \ P.sourceIndices

/-- Definitional expansion of `CcaRepetitionPattern.nonCommonDataIndices`. -/
theorem CcaRepetitionPattern.nonCommonDataIndices_def {L : ResourceGridLayout}
    (P : CcaRepetitionPattern L) :
    P.nonCommonDataIndices = L.dataIndices \ P.sourceIndices := by rfl

/-- Membership in `P.nonCommonDataIndices` holds iff the index is a data RE not belonging to the
source pattern. -/
@[simp, grind =]
theorem CcaRepetitionPattern.mem_nonCommonDataIndices {L : ResourceGridLayout}
    {P : CcaRepetitionPattern L} {i : ℕ} :
    i ∈ P.nonCommonDataIndices ↔ i ∈ L.dataIndices ∧ i ∉ P.sourceIndices := by
  rw [CcaRepetitionPattern.nonCommonDataIndices_def, Finset.mem_sdiff]

/-- The number of non-common data resource elements equals $N_{\mathrm{data}} - \bar{N}$. -/
@[simp, grind =]
theorem CcaRepetitionPattern.card_nonCommonDataIndices {L : ResourceGridLayout}
    (P : CcaRepetitionPattern L) :
    P.nonCommonDataIndices.card = L.nData - P.viewLength := by
  rw [CcaRepetitionPattern.nonCommonDataIndices_def,
    Finset.card_sdiff_of_subset P.source_subset_data,
    ResourceGridLayout.nData_def, CcaRepetitionPattern.viewLength_def]

/-- When the non-common data resource elements $\mathcal{I}_{\mathrm{data}}^\ell \setminus
\mathcal{I}_{\mathrm{s}}^\ell$ are partitioned into two disjoint TBC block vicinity sets `V₁` and
`V₂` of sizes $N_{\mathfrak{B}_1 \ell}$ and $N_{\mathfrak{B}_2 \ell}$, their cardinalities satisfy
$N_{\mathfrak{B}_1 \ell} + N_{\mathfrak{B}_2 \ell} = N_{\mathrm{data}} - \bar{N}$. -/
theorem CcaRepetitionPattern.vicinity_card_add_eq {L : ResourceGridLayout}
    (P : CcaRepetitionPattern L) {V₁ V₂ : Finset ℕ}
    (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = P.nonCommonDataIndices) :
    V₁.card + V₂.card = L.nData - P.viewLength := by
  rw [← Finset.card_union_of_disjoint hdisj, hunion, P.card_nonCommonDataIndices]

/-- The view length $\bar{N}$ together with the two disjoint TBC vicinity region sizes
$N_{\mathfrak{B}_1 \ell}$ and $N_{\mathfrak{B}_2 \ell}$ account for all $N_{\mathrm{data}}$ data
resource elements: $\bar{N} + N_{\mathfrak{B}_1 \ell} + N_{\mathfrak{B}_2 \ell} =
N_{\mathrm{data}}$. -/
theorem CcaRepetitionPattern.viewLength_add_vicinity_card_eq_nData {L : ResourceGridLayout}
    (P : CcaRepetitionPattern L) {V₁ V₂ : Finset ℕ}
    (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = P.nonCommonDataIndices) :
    P.viewLength + V₁.card + V₂.card = L.nData := by
  have hvic := P.vicinity_card_add_eq hdisj hunion
  have hlt := P.viewLength_lt_nData
  omega

/-! ### 4. Sub-Gridding and Per-Layer Resource Block (PL-RB) Symmetry -/

/-- The sub-grid pattern index set $\mathcal{I}_{x, j}^\ell = \bigcup_{m \in [N_{\mathrm{BSG}}]}
\mathcal{I}_{x, j}^{\ell, m}$ formed by taking the union of per-resource-block pattern index sets
`rbSet m` across the `nBSG` resource blocks of a sub-grid. -/
@[nolint defsWithUnderscore]
def subgridPatternIndices (nBSG : ℕ) (rbSet : Fin nBSG → Finset ℕ) : Finset ℕ :=
  Finset.univ.biUnion rbSet

/-- Definitional expansion of `subgridPatternIndices`. -/
theorem subgridPatternIndices_def (nBSG : ℕ) (rbSet : Fin nBSG → Finset ℕ) :
    subgridPatternIndices nBSG rbSet = Finset.univ.biUnion rbSet := by rfl

/-- An index belongs to `subgridPatternIndices nBSG rbSet` if and only if it belongs to `rbSet m`
for some resource block $m \in [N_{\mathrm{BSG}}]$. -/
@[simp, grind =]
theorem mem_subgridPatternIndices {nBSG : ℕ} {rbSet : Fin nBSG → Finset ℕ} {i : ℕ} :
    i ∈ subgridPatternIndices nBSG rbSet ↔ ∃ m : Fin nBSG, i ∈ rbSet m := by
  rw [subgridPatternIndices_def, Finset.mem_biUnion]; simp

/-- When the per-resource-block pattern sets `rbSet m` are pairwise disjoint across the `nBSG`
resource blocks of a sub-grid, the sub-grid pattern cardinality equals the sum of the per-RB
cardinalities $\sum_{m=1}^{N_{\mathrm{BSG}}} |\mathcal{I}_{x, j}^{\ell, m}|$. -/
theorem card_subgridPatternIndices_eq_sum {nBSG : ℕ} {rbSet : Fin nBSG → Finset ℕ}
    (hdisj : Pairwise (Disjoint on rbSet)) :
    (subgridPatternIndices nBSG rbSet).card = ∑ m : Fin nBSG, (rbSet m).card := by
  rw [subgridPatternIndices_def]
  exact Finset.card_biUnion (fun m₁ _ m₂ _ hne ↦ hdisj hne)

/-- Under the per-layer resource block (PL-RB) symmetry assumption where each resource block in a
sub-grid of `nBSG` resource blocks has the same pattern cardinality
$|\mathcal{I}_{x, j}^{\ell, m}| = \bar{\bar{N}}$, the sub-grid view length satisfies
$\bar{N} = \bar{\bar{N}} N_{\mathrm{BSG}}$. -/
theorem card_subgridPatternIndices_of_symmetric {nBSG nPlrb : ℕ}
    {rbSet : Fin nBSG → Finset ℕ}
    (hdisj : Pairwise (Disjoint on rbSet))
    (hcard : ∀ m : Fin nBSG, (rbSet m).card = nPlrb) :
    (subgridPatternIndices nBSG rbSet).card = nPlrb * nBSG := by
  rw [card_subgridPatternIndices_eq_sum hdisj]; simp [hcard, mul_comm]

/-- Translates a single-RB per-layer resource block (PL-RB) linear index `i` (with
$1 \le i \le 168$, encoding local coordinate
$(m_0, n) = ((i - 1) \bmod 12, \lfloor (i - 1) / 12 \rfloor)$)
into the $r$-th resource block ($0 \le r < N_{\mathrm{RB}}$) of a resource grid of `nRB` resource
blocks under the column-major linear indexing `reLinearIndex nRB (12 * r + m₀) n`. -/
@[nolint defsWithUnderscore]
def shiftPlrbIndex (nRB r i : ℕ) : ℕ :=
  reLinearIndex nRB (12 * r + (i - 1) % 12) ((i - 1) / 12)

/-- Definitional expansion of `shiftPlrbIndex`. -/
theorem shiftPlrbIndex_def (nRB r i : ℕ) :
    shiftPlrbIndex nRB r i =
      reLinearIndex nRB (12 * r + (i - 1) % 12) ((i - 1) / 12) := by rfl

/-- On a single-RB local coordinate $(m_0, n)$ with $m_0 < 12$, `shiftPlrbIndex` translates
`reLinearIndex 1 m₀ n` into RB $r$ at global coordinate $(12 r + m_0, n)$. -/
theorem shiftPlrbIndex_reLinearIndex {nRB r m₀ n : ℕ} (hm₀ : m₀ < 12) :
    shiftPlrbIndex nRB r (reLinearIndex 1 m₀ n) = reLinearIndex nRB (12 * r + m₀) n := by
  simp only [shiftPlrbIndex_def, reLinearIndex_def]
  have h1 : 12 * n * 1 + m₀ + 1 - 1 = m₀ + 12 * n := by omega
  rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm₀,
    Nat.add_mul_div_left _ _ (by decide : 0 < 12), Nat.div_eq_of_lt hm₀, zero_add]

/-- Translating a valid index $i \ge 1$ into RB $0$ of a $1$-RB grid is the identity. -/
theorem shiftPlrbIndex_one_zero {i : ℕ} (hi : 1 ≤ i) :
    shiftPlrbIndex 1 0 i = i := by
  rw [shiftPlrbIndex_def, reLinearIndex_def]
  omega

/-- Translating a single-RB index $i \in \mathcal{I}_{\mathrm{RE}}(1)$ into RB $r < N_{\mathrm{RB}}$
lands inside $\mathcal{I}_{\mathrm{RE}}(N_{\mathrm{RB}})$. -/
theorem shiftPlrbIndex_mem_resourceGridIndices {nRB r i : ℕ} (hr : r < nRB)
    (hi : i ∈ resourceGridIndices 1) :
    shiftPlrbIndex nRB r i ∈ resourceGridIndices nRB := by
  rw [mem_resourceGridIndices] at hi
  rw [shiftPlrbIndex_def]
  apply reLinearIndex_mem_resourceGridIndices
  · have hmod : (i - 1) % 12 < 12 := Nat.mod_lt _ (by decide)
    omega
  · omega

/-- For `0 < nRB`, `shiftPlrbIndex nRB r` is injective on indices $i \ge 1$. -/
theorem shiftPlrbIndex_injective {nRB r : ℕ} (hn : 0 < nRB) {i₁ i₂ : ℕ}
    (h₁ : 1 ≤ i₁) (h₂ : 1 ≤ i₂)
    (heq : shiftPlrbIndex nRB r i₁ = shiftPlrbIndex nRB r i₂) :
    i₁ = i₂ := by
  rw [shiftPlrbIndex_def, shiftPlrbIndex_def, reLinearIndex_def, reLinearIndex_def] at heq
  have hm₁ : (i₁ - 1) % 12 < 12 := Nat.mod_lt _ (by decide)
  have hm₂ : (i₂ - 1) % 12 < 12 := Nat.mod_lt _ (by decide)
  have heq' : 12 * ((i₁ - 1) / 12 * nRB) + (i₁ - 1) % 12 =
      12 * ((i₂ - 1) / 12 * nRB) + (i₂ - 1) % 12 := by
    have hmul₁ : 12 * ((i₁ - 1) / 12) * nRB = 12 * ((i₁ - 1) / 12 * nRB) := Nat.mul_assoc _ _ _
    have hmul₂ : 12 * ((i₂ - 1) / 12) * nRB = 12 * ((i₂ - 1) / 12 * nRB) := Nat.mul_assoc _ _ _
    omega
  have hmod : (i₁ - 1) % 12 = (i₂ - 1) % 12 := by omega
  have hmul : (i₁ - 1) / 12 * nRB = (i₂ - 1) / 12 * nRB := by omega
  have hdiv : (i₁ - 1) / 12 = (i₂ - 1) / 12 := Nat.eq_of_mul_eq_mul_right hn hmul
  omega

/-- Shifts a single-RB per-layer resource block (PL-RB) index set `plrb` into the $r$-th resource
block ($0 \le r < N_{\mathrm{RB}}$) of a resource grid of `nRB` resource blocks under the
column-major linear indexing `reLinearIndex`. -/
@[nolint defsWithUnderscore]
def shiftPlrbIndices (nRB r : ℕ) (plrb : Finset ℕ) : Finset ℕ :=
  plrb.image (shiftPlrbIndex nRB r)

/-- Definitional expansion of `shiftPlrbIndices`. -/
theorem shiftPlrbIndices_def (nRB r : ℕ) (plrb : Finset ℕ) :
    shiftPlrbIndices nRB r plrb = plrb.image (shiftPlrbIndex nRB r) := by rfl

/-- Membership in `shiftPlrbIndices nRB r plrb` holds iff the index is `shiftPlrbIndex nRB r i`
for some $i \in \mathrm{plrb}$. -/
@[simp, grind =]
theorem mem_shiftPlrbIndices {nRB r : ℕ} {plrb : Finset ℕ} {j : ℕ} :
    j ∈ shiftPlrbIndices nRB r plrb ↔ ∃ i ∈ plrb, shiftPlrbIndex nRB r i = j := by
  rw [shiftPlrbIndices_def, Finset.mem_image]

/-- Any single-RB pattern `plrb ⊆ resourceGridIndices 1` shifted into RB $r < N_{\mathrm{RB}}$ lies
within `resourceGridIndices nRB`. -/
theorem shiftPlrbIndices_subset_grid {nRB r : ℕ} (hr : r < nRB) {plrb : Finset ℕ}
    (hsub : plrb ⊆ resourceGridIndices 1) :
    shiftPlrbIndices nRB r plrb ⊆ resourceGridIndices nRB := by
  intro j hj
  rw [mem_shiftPlrbIndices] at hj
  rcases hj with ⟨i, hi, rfl⟩
  exact shiftPlrbIndex_mem_resourceGridIndices hr (hsub hi)

/-- For `0 < nRB`, shifting a single-RB PL-RB index set `plrb ⊆ resourceGridIndices 1` into the
$r$-th resource block preserves its cardinality $\bar{\bar{N}}$. -/
theorem card_shiftPlrbIndices {nRB r : ℕ} (hn : 0 < nRB) {plrb : Finset ℕ}
    (hsub : plrb ⊆ resourceGridIndices 1) :
    (shiftPlrbIndices nRB r plrb).card = plrb.card := by
  rw [shiftPlrbIndices_def]
  refine Finset.card_image_of_injOn fun i₁ hi₁ i₂ hi₂ heq ↦ ?_
  have h1 := (mem_resourceGridIndices.mp (hsub hi₁)).1
  have h2 := (mem_resourceGridIndices.mp (hsub hi₂)).1
  exact shiftPlrbIndex_injective hn h1 h2 heq

/-- Translations of any PL-RB index sets `plrb₁, plrb₂` into distinct resource blocks
$r_1 \ne r_2 < N_{\mathrm{RB}}$ under `shiftPlrbIndices` are disjoint. -/
theorem disjoint_shiftPlrbIndices {nRB r₁ r₂ : ℕ} (hr₁ : r₁ < nRB) (hr₂ : r₂ < nRB)
    (hne : r₁ ≠ r₂) (plrb₁ plrb₂ : Finset ℕ) :
    Disjoint (shiftPlrbIndices nRB r₁ plrb₁) (shiftPlrbIndices nRB r₂ plrb₂) := by
  rw [Finset.disjoint_left]
  intro j hj₁ hj₂
  rw [mem_shiftPlrbIndices] at hj₁ hj₂
  rcases hj₁ with ⟨i₁, _, rfl⟩
  rcases hj₂ with ⟨i₂, _, heq⟩
  have hmod₁ : (i₁ - 1) % 12 < 12 := Nat.mod_lt _ (by decide)
  have hmod₂ : (i₂ - 1) % 12 < 12 := Nat.mod_lt _ (by decide)
  have hm₁ : 12 * r₁ + (i₁ - 1) % 12 < 12 * nRB := by omega
  have hm₂ : 12 * r₂ + (i₂ - 1) % 12 < 12 * nRB := by omega
  have hinj := reLinearIndex_injective hm₁ hm₂ heq.symm
  apply hne; omega

/-- Concrete realization of the symmetric PL-RB sub-grid view-length equation
$\bar{N} = \bar{\bar{N}} N_{\mathrm{BSG}}$ under column-major linear indexing: translating a
single-RB pattern $\mathrm{plrb} \subseteq \mathcal{I}_{\mathrm{RE}}(1)$ of cardinality
$\bar{\bar{N}}$ across the `nBSG` resource blocks of a sub-grid yields a sub-grid pattern of total
cardinality $|\mathrm{plrb}| \cdot N_{\mathrm{BSG}}$. -/
theorem card_subgrid_shiftPlrbIndices (nBSG : ℕ) {plrb : Finset ℕ}
    (hsub : plrb ⊆ resourceGridIndices 1) :
    (subgridPatternIndices nBSG
      (fun r : Fin nBSG ↦ shiftPlrbIndices nBSG r.val plrb)).card =
      plrb.card * nBSG := by
  cases nBSG with
  | zero =>
    simp [subgridPatternIndices]
  | succ k =>
    apply card_subgridPatternIndices_of_symmetric
    · intro r₁ r₂ hne
      exact disjoint_shiftPlrbIndices r₁.isLt r₂.isLt (Fin.val_ne_of_ne hne) plrb plrb
    · intro r
      exact card_shiftPlrbIndices (Nat.succ_pos k) hsub

/-- Translating a single-RB pattern `plrb ⊆ resourceGridIndices 1` across all `nBSG` resource
blocks of a sub-grid yields a subset of `resourceGridIndices nBSG`. -/
theorem subgrid_shiftPlrbIndices_subset_grid (nBSG : ℕ) {plrb : Finset ℕ}
    (hsub : plrb ⊆ resourceGridIndices 1) :
    subgridPatternIndices nBSG (fun r : Fin nBSG ↦ shiftPlrbIndices nBSG r.val plrb) ⊆
      resourceGridIndices nBSG := by
  intro j hj
  rw [mem_subgridPatternIndices] at hj
  rcases hj with ⟨r, hr⟩
  exact shiftPlrbIndices_subset_grid r.isLt hsub hr

/-! ### 5. Concrete Patterns: Time Repetition, Frequency Repetition, and Multi-Layer Shift -/

/-- The set of all $12 N_{\mathrm{RB}}$ resource element linear indices lying in a fixed $0$-based
OFDM symbol column `n` across all sub-carriers $m \in \{0, \dots, 12 N_{\mathrm{RB}} - 1\}$ of a
resource grid of `nRB` resource blocks. -/
@[nolint defsWithUnderscore]
def symbolColumnIndices (nRB n : ℕ) : Finset ℕ :=
  (Finset.range (12 * nRB)).image (fun m ↦ reLinearIndex nRB m n)

/-- Definitional expansion of `symbolColumnIndices`. -/
theorem symbolColumnIndices_def (nRB n : ℕ) :
    symbolColumnIndices nRB n =
      (Finset.range (12 * nRB)).image (fun m ↦ reLinearIndex nRB m n) := by rfl

/-- Membership in `symbolColumnIndices nRB n` holds iff the index is `reLinearIndex nRB m n` for
some sub-carrier $m < 12 N_{\mathrm{RB}}$. -/
@[simp, grind =]
theorem mem_symbolColumnIndices {nRB n i : ℕ} :
    i ∈ symbolColumnIndices nRB n ↔ ∃ m < 12 * nRB, reLinearIndex nRB m n = i := by
  rw [symbolColumnIndices_def, Finset.mem_image]; simp

/-- Each OFDM symbol column across `nRB` resource blocks contains exactly $12 N_{\mathrm{RB}}$
resource elements. -/
@[simp, grind =]
theorem card_symbolColumnIndices (nRB n : ℕ) :
    (symbolColumnIndices nRB n).card = 12 * nRB := by
  rw [symbolColumnIndices_def, Finset.card_image_of_injOn, Finset.card_range]
  intro m₁ hm₁ m₂ hm₂ h
  rw [Finset.mem_coe, Finset.mem_range] at hm₁ hm₂
  exact (reLinearIndex_injective hm₁ hm₂ h).1

/-- For any valid OFDM symbol index $n < 14$, the symbol column `symbolColumnIndices nRB n` is a
subset of `resourceGridIndices nRB`. -/
theorem symbolColumnIndices_subset_grid {nRB n : ℕ} (hn : n < 14) :
    symbolColumnIndices nRB n ⊆ resourceGridIndices nRB := by
  intro i hi
  rcases mem_symbolColumnIndices.mp hi with ⟨m, hm, rfl⟩
  exact reLinearIndex_mem_resourceGridIndices hm hn

/-- Resource element index sets corresponding to distinct OFDM symbol columns $n_1 \ne n_2$ are
disjoint. -/
theorem disjoint_symbolColumnIndices {nRB n₁ n₂ : ℕ} (hne : n₁ ≠ n₂) :
    Disjoint (symbolColumnIndices nRB n₁) (symbolColumnIndices nRB n₂) := by
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  rcases mem_symbolColumnIndices.mp hi₁ with ⟨m₁, hm₁, rfl⟩
  rcases mem_symbolColumnIndices.mp hi₂ with ⟨m₂, hm₂, heq⟩
  exact hne (reLinearIndex_injective hm₁ hm₂ heq.symm).2

/-- Translating a single-RB OFDM symbol column `symbolColumnIndices 1 n` across all `nBSG`
resource blocks of a sub-grid via `shiftPlrbIndices` recovers `symbolColumnIndices nBSG n`. -/
theorem subgrid_shiftPlrb_symbolColumnIndices (nBSG n : ℕ) :
    subgridPatternIndices nBSG
      (fun r : Fin nBSG ↦ shiftPlrbIndices nBSG r.val (symbolColumnIndices 1 n)) =
      symbolColumnIndices nBSG n := by
  ext j
  rw [mem_subgridPatternIndices, mem_symbolColumnIndices]
  constructor
  · rintro ⟨r, hr⟩
    rw [mem_shiftPlrbIndices] at hr
    rcases hr with ⟨i, hi, rfl⟩
    rw [mem_symbolColumnIndices] at hi
    rcases hi with ⟨m₀, hm₀, rfl⟩
    refine ⟨12 * r.val + m₀, ?_, ?_⟩
    · have : r.val < nBSG := r.isLt
      omega
    · exact (shiftPlrbIndex_reLinearIndex hm₀).symm
  · rintro ⟨m, hm, rfl⟩
    have hr : m / 12 < nBSG := Nat.div_lt_of_lt_mul (by omega)
    have hm₀ : m % 12 < 12 := Nat.mod_lt _ (by decide)
    refine ⟨⟨m / 12, hr⟩, ?_⟩
    rw [mem_shiftPlrbIndices]
    refine ⟨reLinearIndex 1 (m % 12) n, ?_, ?_⟩
    · rw [mem_symbolColumnIndices]
      exact ⟨m % 12, hm₀, rfl⟩
    · rw [shiftPlrbIndex_reLinearIndex hm₀, Nat.div_add_mod]

/-- Source resource element indices for Pattern 1 (time-domain repetition) on a sub-grid of
$N_{\mathrm{BSG}} = 2$ resource blocks ($24$ sub-carriers), concentrated in OFDM symbol $n = 2$. -/
@[nolint defsWithUnderscore]
def timeRepetitionSourceIndices : Finset ℕ := symbolColumnIndices 2 2

/-- Destination resource element indices for Pattern 1 (time-domain repetition) on a sub-grid of
$N_{\mathrm{BSG}} = 2$ resource blocks ($24$ sub-carriers), concentrated in OFDM symbol $n = 9$. -/
@[nolint defsWithUnderscore]
def timeRepetitionDestIndices : Finset ℕ := symbolColumnIndices 2 9

/-- Pattern 1 has $24$ source resource elements across the $24$ sub-carriers of
$N_{\mathrm{BSG}} = 2$ resource blocks. -/
@[simp, grind =]
theorem card_timeRepetitionSourceIndices : timeRepetitionSourceIndices.card = 24 := by
  rw [timeRepetitionSourceIndices, card_symbolColumnIndices]

/-- Pattern 1 has $24$ destination resource elements across the $24$ sub-carriers of
$N_{\mathrm{BSG}} = 2$ resource blocks. -/
@[simp, grind =]
theorem card_timeRepetitionDestIndices : timeRepetitionDestIndices.card = 24 := by
  rw [timeRepetitionDestIndices, card_symbolColumnIndices]

/-- Concrete resource grid layout on a sub-grid of $N_{\mathrm{BSG}} = 2$ resource blocks ($336$
total resource elements) for Pattern 1 time-domain repetition, reserving the destination column
$n = 9$ for repetition and loading all remaining $312$ resource elements with data. -/
@[nolint defsWithUnderscore]
def timeRepetitionLayout : ResourceGridLayout where
  nRB := 2
  dataIndices := resourceGridIndices 2 \ timeRepetitionDestIndices
  resIndices := timeRepetitionDestIndices
  disjoint_data_res := Finset.sdiff_disjoint
  union_eq_grid := Finset.sdiff_union_of_subset
    (symbolColumnIndices_subset_grid (by decide : 9 < 14))

/-- Pattern 1 reserves $N_{\mathrm{res}} = 24$ resource elements on a $2$-RB sub-grid. -/
@[simp, grind =]
theorem timeRepetitionLayout_nRes : timeRepetitionLayout.nRes = 24 := by
  rw [ResourceGridLayout.nRes_def, timeRepetitionLayout]
  exact card_timeRepetitionDestIndices

/-- Pattern 1 provides $N_{\mathrm{data}} = 312$ data resource elements on a $2$-RB sub-grid. -/
@[simp, grind =]
theorem timeRepetitionLayout_nData : timeRepetitionLayout.nData = 312 := by
  have h := timeRepetitionLayout.nData_add_nRes
  rw [timeRepetitionLayout_nRes] at h
  have hnRB : timeRepetitionLayout.nRB = 2 := rfl
  rw [hnRB] at h; omega

/-- Concrete `CcaRepetitionPattern` on `timeRepetitionLayout` realizing Pattern 1 (time repetition
between OFDM symbol $n = 2$ and OFDM symbol $n = 9$ across all $24$ sub-carriers of $2$ resource
blocks). -/
@[nolint defsWithUnderscore]
def timeRepetitionPattern : CcaRepetitionPattern timeRepetitionLayout where
  sourceIndices := timeRepetitionSourceIndices
  destIndices := timeRepetitionDestIndices
  source_ssubset_data := by
    have hsub : timeRepetitionSourceIndices ⊆ timeRepetitionLayout.dataIndices := by
      change timeRepetitionSourceIndices ⊆ resourceGridIndices 2 \ timeRepetitionDestIndices
      rw [Finset.subset_sdiff]
      exact ⟨symbolColumnIndices_subset_grid (by decide : 2 < 14),
        disjoint_symbolColumnIndices (by decide : 2 ≠ 9)⟩
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩
    have hcard := congrArg Finset.card heq
    have h1 : timeRepetitionSourceIndices.card = 24 := card_timeRepetitionSourceIndices
    have h2 : timeRepetitionLayout.dataIndices.card = 312 := timeRepetitionLayout_nData
    omega
  dest_subset_res := by
    change timeRepetitionDestIndices ⊆ timeRepetitionDestIndices
    exact Finset.Subset.refl _
  card_dest_eq_card_source := by
    rw [card_timeRepetitionDestIndices, card_timeRepetitionSourceIndices]

/-- Pattern 1 has view length $\bar{N} = 24$. -/
@[simp, grind =]
theorem timeRepetitionPattern_viewLength : timeRepetitionPattern.viewLength = 24 := by
  rw [CcaRepetitionPattern.viewLength_def, timeRepetitionPattern]
  exact card_timeRepetitionSourceIndices

/-- The set of all $14$ resource element linear indices lying in a fixed $0$-based sub-carrier row
`m` across all $14$ OFDM symbols $n \in \{0, \dots, 13\}$ of a resource grid of `nRB` resource
blocks. -/
@[nolint defsWithUnderscore]
def subcarrierRowIndices (nRB m : ℕ) : Finset ℕ :=
  (Finset.range 14).image (fun n ↦ reLinearIndex nRB m n)

/-- Definitional expansion of `subcarrierRowIndices`. -/
theorem subcarrierRowIndices_def (nRB m : ℕ) :
    subcarrierRowIndices nRB m =
      (Finset.range 14).image (fun n ↦ reLinearIndex nRB m n) := by rfl

/-- Membership in `subcarrierRowIndices nRB m` holds iff the index is `reLinearIndex nRB m n` for
some OFDM symbol $n < 14$. -/
@[simp, grind =]
theorem mem_subcarrierRowIndices {nRB m i : ℕ} :
    i ∈ subcarrierRowIndices nRB m ↔ ∃ n < 14, reLinearIndex nRB m n = i := by
  rw [subcarrierRowIndices_def, Finset.mem_image]; simp

/-- Each sub-carrier row across $14$ OFDM symbols contains exactly $14$ resource elements whenever
$m < 12 N_{\mathrm{RB}}$. -/
@[simp, grind =]
theorem card_subcarrierRowIndices {nRB m : ℕ} (hm : m < 12 * nRB) :
    (subcarrierRowIndices nRB m).card = 14 := by
  rw [subcarrierRowIndices_def, Finset.card_image_of_injOn, Finset.card_range]
  intro n₁ _ n₂ _ h
  exact (reLinearIndex_injective hm hm h).2

/-- For any valid sub-carrier index $m < 12 N_{\mathrm{RB}}$, the sub-carrier row
`subcarrierRowIndices nRB m` is a subset of `resourceGridIndices nRB`. -/
theorem subcarrierRowIndices_subset_grid {nRB m : ℕ} (hm : m < 12 * nRB) :
    subcarrierRowIndices nRB m ⊆ resourceGridIndices nRB := by
  intro i hi
  rcases mem_subcarrierRowIndices.mp hi with ⟨n, hn, rfl⟩
  exact reLinearIndex_mem_resourceGridIndices hm hn

/-- Resource element index sets corresponding to distinct valid sub-carrier rows
$m_1 \ne m_2 < 12 N_{\mathrm{RB}}$ are disjoint. -/
theorem disjoint_subcarrierRowIndices {nRB m₁ m₂ : ℕ}
    (hm₁ : m₁ < 12 * nRB) (hm₂ : m₂ < 12 * nRB) (hne : m₁ ≠ m₂) :
    Disjoint (subcarrierRowIndices nRB m₁) (subcarrierRowIndices nRB m₂) := by
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  rcases mem_subcarrierRowIndices.mp hi₁ with ⟨n₁, _, rfl⟩
  rcases mem_subcarrierRowIndices.mp hi₂ with ⟨n₂, _, heq⟩
  exact hne (reLinearIndex_injective hm₁ hm₂ heq.symm).1

/-- Source resource element indices for Pattern 2 (frequency-domain repetition) on a sub-grid of
$N_{\mathrm{BSG}} = 2$ resource blocks, spanning all $14$ OFDM symbols across the two sub-carriers
$m = 0$ and $m = 1$. -/
@[nolint defsWithUnderscore]
def freqRepetitionSourceIndices : Finset ℕ :=
  subcarrierRowIndices 2 0 ∪ subcarrierRowIndices 2 1

/-- Destination resource element indices for Pattern 2 (frequency-domain repetition) on a sub-grid
of $N_{\mathrm{BSG}} = 2$ resource blocks, spanning all $14$ OFDM symbols across the two
sub-carriers $m = 12$ and $m = 13$. -/
@[nolint defsWithUnderscore]
def freqRepetitionDestIndices : Finset ℕ :=
  subcarrierRowIndices 2 12 ∪ subcarrierRowIndices 2 13

/-- Pattern 2 has $28$ source resource elements ($2$ sub-carriers across $14$ OFDM symbols). -/
@[simp, grind =]
theorem card_freqRepetitionSourceIndices : freqRepetitionSourceIndices.card = 28 := by
  rw [freqRepetitionSourceIndices, Finset.card_union_of_disjoint]
  · rw [card_subcarrierRowIndices (by decide), card_subcarrierRowIndices (by decide)]
  · exact disjoint_subcarrierRowIndices (by decide) (by decide) (by decide)

/-- Pattern 2 has $28$ destination resource elements ($2$ sub-carriers across $14$ OFDM symbols). -/
@[simp, grind =]
theorem card_freqRepetitionDestIndices : freqRepetitionDestIndices.card = 28 := by
  rw [freqRepetitionDestIndices, Finset.card_union_of_disjoint]
  · rw [card_subcarrierRowIndices (by decide), card_subcarrierRowIndices (by decide)]
  · exact disjoint_subcarrierRowIndices (by decide) (by decide) (by decide)

/-- Concrete resource grid layout on a sub-grid of $N_{\mathrm{BSG}} = 2$ resource blocks ($336$
total resource elements) for Pattern 2 frequency-domain repetition, reserving sub-carriers $12$ and
$13$ ($28$ REs) for repetition and loading the remaining $308$ resource elements with data. -/
@[nolint defsWithUnderscore]
def freqRepetitionLayout : ResourceGridLayout where
  nRB := 2
  dataIndices := resourceGridIndices 2 \ freqRepetitionDestIndices
  resIndices := freqRepetitionDestIndices
  disjoint_data_res := Finset.sdiff_disjoint
  union_eq_grid := Finset.sdiff_union_of_subset (Finset.union_subset
    (subcarrierRowIndices_subset_grid (by decide))
    (subcarrierRowIndices_subset_grid (by decide)))

/-- Pattern 2 reserves $N_{\mathrm{res}} = 28$ resource elements on a $2$-RB sub-grid. -/
@[simp, grind =]
theorem freqRepetitionLayout_nRes : freqRepetitionLayout.nRes = 28 := by
  rw [ResourceGridLayout.nRes_def, freqRepetitionLayout]
  exact card_freqRepetitionDestIndices

/-- Pattern 2 provides $N_{\mathrm{data}} = 308$ data resource elements on a $2$-RB sub-grid. -/
@[simp, grind =]
theorem freqRepetitionLayout_nData : freqRepetitionLayout.nData = 308 := by
  have h := freqRepetitionLayout.nData_add_nRes
  rw [freqRepetitionLayout_nRes] at h
  have hnRB : freqRepetitionLayout.nRB = 2 := rfl
  rw [hnRB] at h; omega

/-- Concrete `CcaRepetitionPattern` on `freqRepetitionLayout` realizing Pattern 2 (frequency
repetition between sub-carriers $\{0, 1\}$ and sub-carriers $\{12, 13\}$ across all $14$ OFDM
symbols of $2$ resource blocks). -/
@[nolint defsWithUnderscore]
def freqRepetitionPattern : CcaRepetitionPattern freqRepetitionLayout where
  sourceIndices := freqRepetitionSourceIndices
  destIndices := freqRepetitionDestIndices
  source_ssubset_data := by
    have hdisj : Disjoint freqRepetitionSourceIndices freqRepetitionDestIndices := by
      rw [freqRepetitionSourceIndices, freqRepetitionDestIndices]
      refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
      · exact Finset.disjoint_union_right.mpr
          ⟨disjoint_subcarrierRowIndices (by decide) (by decide) (by decide),
           disjoint_subcarrierRowIndices (by decide) (by decide) (by decide)⟩
      · exact Finset.disjoint_union_right.mpr
          ⟨disjoint_subcarrierRowIndices (by decide) (by decide) (by decide),
           disjoint_subcarrierRowIndices (by decide) (by decide) (by decide)⟩
    have hsub : freqRepetitionSourceIndices ⊆ freqRepetitionLayout.dataIndices := by
      change freqRepetitionSourceIndices ⊆ resourceGridIndices 2 \ freqRepetitionDestIndices
      rw [Finset.subset_sdiff]
      exact ⟨Finset.union_subset (subcarrierRowIndices_subset_grid (by decide))
        (subcarrierRowIndices_subset_grid (by decide)), hdisj⟩
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩
    have hcard := congrArg Finset.card heq
    have h1 : freqRepetitionSourceIndices.card = 28 := card_freqRepetitionSourceIndices
    have h2 : freqRepetitionLayout.dataIndices.card = 308 := freqRepetitionLayout_nData
    omega
  dest_subset_res := by
    change freqRepetitionDestIndices ⊆ freqRepetitionDestIndices
    exact Finset.Subset.refl _
  card_dest_eq_card_source := by
    rw [card_freqRepetitionDestIndices, card_freqRepetitionSourceIndices]

/-- Pattern 2 has view length $\bar{N} = 28$. -/
@[simp, grind =]
theorem freqRepetitionPattern_viewLength : freqRepetitionPattern.viewLength = 28 := by
  rw [CcaRepetitionPattern.viewLength_def, freqRepetitionPattern]
  exact card_freqRepetitionSourceIndices

/-- Second-layer shifted time-repetition source resource element indices at OFDM symbol $n = 3$ on
a sub-grid of $N_{\mathrm{BSG}} = 2$ resource blocks. -/
@[nolint defsWithUnderscore]
def shiftedTimeRepetitionSourceIndices : Finset ℕ := symbolColumnIndices 2 3

/-- Second-layer shifted time-repetition destination resource element indices at OFDM symbol
$n = 10$ on a sub-grid of $N_{\mathrm{BSG}} = 2$ resource blocks. -/
@[nolint defsWithUnderscore]
def shiftedTimeRepetitionDestIndices : Finset ℕ := symbolColumnIndices 2 10

/-- The first-layer time-repetition source indices ($n = 2$) and the shifted second-layer source
indices ($n = 3$) are disjoint. -/
theorem disjoint_timeRepetition_shifted_source :
    Disjoint timeRepetitionPattern.sourceIndices shiftedTimeRepetitionSourceIndices := by
  change Disjoint (symbolColumnIndices 2 2) (symbolColumnIndices 2 3)
  exact disjoint_symbolColumnIndices (by decide : 2 ≠ 3)

/-- The first-layer time-repetition destination indices ($n = 9$) and the shifted second-layer
destination indices ($n = 10$) are disjoint. -/
theorem disjoint_timeRepetition_shifted_dest :
    Disjoint timeRepetitionPattern.destIndices shiftedTimeRepetitionDestIndices := by
  change Disjoint (symbolColumnIndices 2 9) (symbolColumnIndices 2 10)
  exact disjoint_symbolColumnIndices (by decide : 9 ≠ 10)

/-- The combined source and destination resource elements of the first-layer time-repetition pattern
($n \in \{2, 9\}$) are completely disjoint from the combined source and destination resource
elements of the shifted second-layer pattern ($n \in \{3, 10\}$), ensuring non-overlapping
multi-layer CCA patterns. -/
theorem disjoint_timeRepetition_shifted_all :
    Disjoint (timeRepetitionPattern.sourceIndices ∪ timeRepetitionPattern.destIndices)
      (shiftedTimeRepetitionSourceIndices ∪ shiftedTimeRepetitionDestIndices) := by
  change Disjoint (symbolColumnIndices 2 2 ∪ symbolColumnIndices 2 9)
    (symbolColumnIndices 2 3 ∪ symbolColumnIndices 2 10)
  refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
  · exact Finset.disjoint_union_right.mpr
      ⟨disjoint_symbolColumnIndices (by decide : 2 ≠ 3),
       disjoint_symbolColumnIndices (by decide : 2 ≠ 10)⟩
  · exact Finset.disjoint_union_right.mpr
      ⟨disjoint_symbolColumnIndices (by decide : 9 ≠ 3),
       disjoint_symbolColumnIndices (by decide : 9 ≠ 10)⟩

/-- Reserved demodulation reference signal (DM-RS) pilot resource element indices occupying both
OFDM symbol columns $n = 2$ and $n = 9$ on a $2$-RB sub-grid. -/
@[nolint defsWithUnderscore]
def dmrsPilotIndices : Finset ℕ := symbolColumnIndices 2 2 ∪ symbolColumnIndices 2 9

/-- Two full OFDM symbol columns of DM-RS pilots on a $2$-RB sub-grid occupy $48$ resource
elements. -/
@[simp, grind =]
theorem card_dmrsPilotIndices : dmrsPilotIndices.card = 48 := by
  rw [dmrsPilotIndices, Finset.card_union_of_disjoint (disjoint_symbolColumnIndices (by decide)),
    card_symbolColumnIndices, card_symbolColumnIndices]

/-- Concrete resource grid layout on a $2$-RB sub-grid ($336$ resource elements) reserving both
OFDM symbol columns $n = 2$ and $n = 9$ ($48$ REs) for DM-RS pilots and leaving $288$ REs for
data. -/
@[nolint defsWithUnderscore]
def dmrsLayout : ResourceGridLayout where
  nRB := 2
  dataIndices := resourceGridIndices 2 \ dmrsPilotIndices
  resIndices := dmrsPilotIndices
  disjoint_data_res := Finset.sdiff_disjoint
  union_eq_grid := Finset.sdiff_union_of_subset (Finset.union_subset
    (symbolColumnIndices_subset_grid (by decide : 2 < 14))
    (symbolColumnIndices_subset_grid (by decide : 9 < 14)))

/-- The two-symbol DM-RS layout reserves $N_{\mathrm{res}} = 48$ pilot resource elements on a
$2$-RB sub-grid. -/
@[simp, grind =]
theorem dmrsLayout_nRes : dmrsLayout.nRes = 48 := by
  rw [ResourceGridLayout.nRes_def, dmrsLayout]; exact card_dmrsPilotIndices

/-- The two-symbol DM-RS layout leaves $N_{\mathrm{data}} = 288$ data resource elements on a
$2$-RB sub-grid. -/
@[simp, grind =]
theorem dmrsLayout_nData : dmrsLayout.nData = 288 := by
  have h := dmrsLayout.nData_add_nRes
  rw [dmrsLayout_nRes] at h
  have hnRB : dmrsLayout.nRB = 2 := rfl
  rw [hnRB] at h; omega

/-- Repeating data from OFDM symbol $n = 2$ onto $n = 9$ (`timeRepetitionLayout`,
$N_{\mathrm{res}} = 24$) strictly halves the reserved resource element overhead compared to
reserving both symbol columns for dedicated DM-RS pilots (`dmrsLayout`, $N_{\mathrm{res}} = 48$). -/
theorem timeRepetitionLayout_nRes_lt_dmrsLayout_nRes :
    timeRepetitionLayout.nRes < dmrsLayout.nRes := by
  rw [timeRepetitionLayout_nRes, dmrsLayout_nRes]; decide

/-- Repeating data from OFDM symbol $n = 2$ onto $n = 9$ (`timeRepetitionLayout`,
$N_{\mathrm{data}} = 312$) strictly increases the number of data resource elements compared to
reserving both symbol columns for dedicated DM-RS pilots (`dmrsLayout`,
$N_{\mathrm{data}} = 288$). -/
theorem dmrsLayout_nData_lt_timeRepetitionLayout_nData :
    dmrsLayout.nData < timeRepetitionLayout.nData := by
  rw [dmrsLayout_nData, timeRepetitionLayout_nData]; decide

end Papers.arxiv_2302_02191
