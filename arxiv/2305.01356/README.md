# Formalization of `arXiv:2305.01356`

Lean 4 formalization of Sándor Kisfaludi-Bak and Geert van Wordragen,
*"A Quadtree, a Steiner Spanner, and Approximate Nearest Neighbours in Hyperbolic Space"*
(`arXiv:2305.01356`, DOI `10.20382/jocg.v16i2a5`). The staged LaTeX source
(`main.tex`, titled *"A Quadtree for Hyperbolic Space"*)
presents the hyperbolic quadtree construction, its geometric guarantees, the covering
theorem with at most $3d + 3$ infinite hyperbolic quadtrees, the $O(d)$-time L-order
comparator, and the approximate closest-pair and dynamic approximate nearest-neighbour
applications.

All compiled definitions, lemmas, and theorems in `main.tex`
are formalized in `namespace Papers.arxiv_2305_01356` and verified without `sorry` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with two technical source
discrepancies documented with compiling counterexamples and repairs in
[Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *A Quadtree, a Steiner Spanner, and Approximate Nearest Neighbours in Hyperbolic Space*
- **Author(s)**: Sándor Kisfaludi-Bak, Geert van Wordragen
- **Copyright**: \Copyright{S\'andor Kisfaludi-Bak and Geert van Wordragen}
- **Source**: https://arxiv.org/abs/2305.01356 (`arXiv:2305.01356`); DOI: https://doi.org/10.20382/jocg.v16i2a5
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2305_01356.HyperbolicSpace` | Poincaré half-space model `HypSpace d`, `HypSpace 2 ≃ᵢ UpperHalfPlane`, similarities `T_{σ,τ}`, Lemma `lem:planepoint` |
| `Papers.arxiv_2305_01356.Horobox` | Cube-based horoboxes `R(x, z, w, h)`, congruence, Lemma `lem:diam`, inscribed balls |
| `Papers.arxiv_2305_01356.Quadtree` | Minimum bounding horobox, root cell, cell subdivision, Lemma `lem:cells` |
| `Papers.arxiv_2305_01356.QuadtreeProperties` | Main Quadtree Theorem (Parts 1–4), root child-count counterexample and repairs |
| `Papers.arxiv_2305_01356.Shifting` | Modular shifting (`lem:mod`), 1D cover (`lem:1Dshift`), Chan centrality (`lem:central`), 2-adic dyadic shifts |
| `Papers.arxiv_2305_01356.Covering` | Infinite quadtree `Q^d_∞`, 2-adic shifted family `Q_{ij}`, fixed-similarity obstruction, Theorem `thm:locsens` |
| `Papers.arxiv_2305_01356.RealRAM` | Cost-tracked `RealRAM` monad, `O(n)` inverse-power table `Inv2PowTable`, `O(1)` 1D separation scales |
| `Papers.arxiv_2305_01356.RealRAMAVL` | Cost-tracked Real-RAM AVL insertion, deletion, predecessor/successor, in-order traversal, and order-convexity lemmas |
| `Papers.arxiv_2305_01356.LOrder` | Strict DFS L-order (`LOrderedPoint d i j`) and cell order-convexity (`shiftedCell_ordConnected`) |
| `Papers.arxiv_2305_01356.LOrderCompare` | `O(d)` Real-RAM L-order comparators (`lOrderCompareOp`, `lOrderCompareStdOp`), Lemma `lem:lorder` |
| `Papers.arxiv_2305_01356.Applications` | Dynamic AVL-forest structure `HyperbolicANNStruct`, `approxClosestPairOp`, Theorem `thm:applications`, `ℍ^3` witness |

## Correspondence with Source Paper

Every compiled definition, lemma, and theorem in `main.tex`
maps to Lean declarations in `namespace Papers.arxiv_2305_01356`:

| Source Item (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Poincaré half-space `ℍ^d`, distance, similarities `T_{σ,τ}` (`main.tex:150-162`) | `HypSpace`, `HypSpace.dist_eq`, `HypSpace.dist_of_horiz_eq`, `HypSpace.isoUpperHalfPlane`, `HypSpace.similarityTransform` |
| Lemma `lem:planepoint` (`main.tex:175-182`) | `HypSpace.dist_to_coordHyperplane` |
| Definition of cube-based horobox `R(x, z, w, h)` & congruence (`main.tex:193-200`) | `Horobox`, `Horobox.toClosedSet`, `Horobox.toSet`, `Horobox.congruent_of_width_height_eq` |
| Lemma `lem:diam` (`main.tex:203-238`) | `horoboxDiamFormula`, `Horobox.diam_toClosedSet_eq`, `Horobox.diam_toSet_eq` |
| Hyperbolic quadtree construction `Q(P)` (`main.tex:248-278`) | `minBoundingHorobox`, `levelWidth`, `levelHeight`, `rootLevel`, `rootCell`, `numChildren`, `IsChildCell`, `ChildIdx`, `IsQuadtreeCell` |
| Lemma `lem:cells` (`main.tex:299-312`) | `quadtreeCell_properties` |
| Main Quadtree Theorem, Part 1 (`main.tex:317`) | `child_diam_ratio_bounds`, `quadtreeCell_diam_le_two_mul_pow` |
| Main Quadtree Theorem, Part 2 (`main.tex:318`) | `Horobox.exists_inscribed_ball`, `cell_fatness` |
| Main Quadtree Theorem, Part 3 (`main.tex:319`) | `cell_numChildren_bound`, `root_numChildren_sharp_bound`, `root_numChildren_uniform_repair`, `root_numChildren_fixed_dim`, `root_numChildren_uniform_bound_counterexample` |
| Main Quadtree Theorem, Part 4 (`main.tex:320`) | `same_level_nonneg_isometric`, `same_level_neg_width_ratio` |
| Lemma `lem:mod` (`main.tex:556-562`) | `realMod`, `mod_dyadic_image_eq` |
| Lemma `lem:1Dshift` (`main.tex:580-591`) | `oneDim_shift_cover` |
| Lemma `lem:central` (`main.tex:610-614`) | `IsDeltaCentral`, `chan_central_shift` |
| Infinite quadtree `Q^d_∞` & Theorem `thm:locsens` (`main.tex:118-121, 537-540, 619-696`) | `stdInfQuadtreeCell`, `shiftedCell`, `shiftedCell_partition`, `shiftedCell_parent_isChildCell`, `similarity_shifted_stdInfQuadtree_obstruction`, `shiftedQuadtrees_cover_pair`, `exists_locality_sensitive_quadtrees` |
| Hyperbolic L-order & Lemma `lem:lorder` (`main.tex:705-738`) | `lOrderLT`, `LOrderedPoint`, `shiftedCell_ordConnected`, `lOrderCompareOp`, `lOrderCompareOp_cost_le`, `lOrderCompareOp_eq_compare`, `lOrderCompareStdOp`, `lOrderCompareStdOp_cost_le`, `lOrderCompareStdOp_eq_compare` |
| Theorem `thm:applications` (`main.tex:124-135, 740-757`) | `IsApproxClosestPair`, `IsApproxNearestNeighbour`, `HyperbolicANNStruct`, `HyperbolicANNStruct.spaceWords_le`, `HyperbolicANNStruct.buildOp`, `HyperbolicANNStruct.insertOp`, `HyperbolicANNStruct.removeOp`, `HyperbolicANNStruct.queryOp`, `approxClosestPairOp`, `approx_closest_pair_theorem`, `dynamic_approx_nn_theorem`, `applications_theorem`, `nonvacuity_witness_dim3` |

## Upstream Libraries Reused

- **Mathlib**: `UpperHalfPlane` (`ℍ`) metric space and isometry infrastructure (`Mathlib.Analysis.Complex.UpperHalfPlane.Metric`), `EuclideanSpace`, `Real.arsinh`, `Real.logb`, `Metric.diam`, `Set.OrdConnected`, `Nat.ModEq`, `Nat.log`.
- **cslib-frontier (`Cslib.DataStructure.AVLTree`)**: `CslibFrontier.DataStructure.AVLTree.{Basic,Erase}` providing height-cached balanced AVL trees (`AVLTree`, `Valid`, `insert`, `erase`, `elements`, `Valid.cachedHeight_le_two_mul_log`), wrapped with operation-counted `RealRAM` algorithms in `RealRAMAVL.lean` and `Applications.lean`.

## Formalization Notes

During formalization of the compiled LaTeX source (`main.tex`,
`arXiv:2305.01356`), two technical points required explicit counterexamples and repaired
formulations while preserving all downstream results:

1. **Root child-count bound (`main.tex:319, 478-490`, `arXiv:2305.01356`)**:
   Part 3 of the main quadtree theorem states that the root cell has at most
   $\max(2^d, d^{O(d \cdot \operatorname{diam}(P))})$ children, relying in the proof on
   rewriting $(2\sqrt{d - 1}(e^{\operatorname{diam}(P)} - 1))^{d - 1} + 1$ as
   $d^{O(d \cdot \operatorname{diam}(P))}$. When $\operatorname{rootLevel}(P) \ge 1$ and
   $\operatorname{diam}(P)$ is small (for example, $P$ spanning width just above
   $1/\sqrt{d - 1}$ in high dimension $d$, where $\operatorname{diam}(P)$ can be arbitrarily
   close to $0$ while $\operatorname{rootLevel}(P) = 1$), the factor
   $(2\sqrt{d - 1})^{d - 1}$ is not absorbed into $d^{K \cdot d \cdot \operatorname{diam}(P)}$
   for any $d$-independent constant $K$.
   - **Witness**: `Papers.arxiv_2305_01356.root_numChildren_uniform_bound_counterexample`
     proves under standard Lean axioms that for every $K \in \mathbb{R}$ there exist $d \ge 2$ and
     a finite set $P \subset \mathbb{H}^d$ with $|P| \ge 2$ whose root has strictly more than
     $\max(2^d, d^{K \cdot d \cdot \operatorname{diam}(P)})$ children.
   - **Repairs**: We prove the exact bound
     `Papers.arxiv_2305_01356.root_numChildren_sharp_bound`, the uniform repair
     `Papers.arxiv_2305_01356.root_numChildren_uniform_repair`
     ($\max(2^d, d^{6 d \max(1, \operatorname{diam}(P))})$), and the fixed-dimension bound
     `Papers.arxiv_2305_01356.root_numChildren_fixed_dim`.

2. **Covering family of shifted infinite hyperbolic quadtrees (`main.tex:537-540, 621-645`, `arXiv:2305.01356`)**:
   In Section 3.2, the proof of Theorem `thm:locsens` defines the covering family as fixed
   similarity-shifted copies $\mathcal{Q}_{ij} = T_{\sigma_i, \tau_j}^{-1}(\mathcal{Q}^d_\infty)$
   of a single infinite quadtree $\mathcal{Q}^d_\infty$ whose cells keep the coordinate
   hyperplanes $x_m = 0$ as permanent boundaries at every level (`main.tex:537`). Because
   every fixed similarity image $T_{\sigma, \tau}^{-1}(\mathcal{Q}^d_\infty)$ retains a
   permanent vertical boundary hyperplane $x_1 = -\tau_1 / \sigma$ at all levels, any finite
   collection of such similarity-shifted copies fails to place points straddling those
   hyperplanes at arbitrarily small hyperbolic distance into a common cell of bounded
   diameter ratio. (In addition, the displayed formula at `main.tex:538` omits the base-height
   factor $2^{b \cdot 2^\ell}$ in the horizontal origin, and `main.tex:628-645` chooses
   $\sigma_i$ based on $|\log z_p - \log z_q|$ rather than the pair's overall hyperbolic
   distance scale.)
   - **Witness**: `Papers.arxiv_2305_01356.similarity_shifted_stdInfQuadtree_obstruction`
     proves under standard Lean axioms that for any $d \ge 2$, any $\Delta > 0$, and any finite
     family of similarities $(T_{\sigma_k, \tau_k})_{k \in \iota}$, there exist distinct points
     $p, q \in \mathbb{H}^d$ with $\operatorname{dist}(p, q) \le \Delta$ that share no cell at
     any level in any $T_{\sigma_k, \tau_k}^{-1}(\mathcal{Q}^d_\infty)$.
   - **Repair**: Using the 2-adic coherent dyadic offsets `Papers.arxiv_2305_01356.dyadicShift`
     (extending Lemma `lem:mod` across all scales $\ell \in \mathbb{Z}$), we construct the
     family of $3(2\lfloor d/2 \rfloor + 1) \le 3d + 3$ boundary-free infinite hyperbolic
     quadtrees $\mathcal{Q}_{ij}$ (`Papers.arxiv_2305_01356.shiftedCell`, with
     $\mathcal{Q}_{0,0} = \mathcal{Q}^d_\infty$). Each $\mathcal{Q}_{ij}$ satisfies the exact
     level-wise partition and parent-child horobox subdivision laws
     (`shiftedCell_partition`, `shiftedCell_parent_isChildCell`), proves Theorem `thm:locsens`
     unconditionally for all $p \neq q$ with explicit factor $64 d \sqrt{d}$
     (`shiftedQuadtrees_cover_pair`, `exists_locality_sensitive_quadtrees`), admits an
     order-convex L-order with an $O(d)$ Real-RAM comparator (`lOrderCompareOp`), and yields
     Theorem `thm:applications` (`applications_theorem`) with the stated complexity bounds.
