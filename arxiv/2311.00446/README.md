# Weyl Group Representation of Billiard Trajectories for One-dimensional Hard Sphere Dynamics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mark Wilkinson's preprint
*Weyl Group Representation of Billiard Trajectories for One-dimensional Hard Sphere Dynamics*
(`arXiv:2311.00446v1`), isolated inside `namespace Papers.arxiv_2311_00446` and verified
completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below are to the compiled LaTeX source of Mark Wilkinson,
*Weyl Group Representation of Billiard Trajectories for One-dimensional Hard Sphere Dynamics*,
`arXiv:2311.00446v1` (`main_paper.tex`). Equation and theorem
numbers match the compiled numbering (Equations (1)--(62), Theorems 1.1, 1.2, 3.1, 4.1,
Propositions 2.3 and 2.4, Corollary 3.2), with `.tex` line numbers cited explicitly. Every
discrepancy listed below is accompanied by a machine-checked counterexample on the canonical
Euclidean and Weyl group carriers in [`Papers/arxiv_2311_00446/Errata.lean`](Papers/arxiv_2311_00446/Errata.lean).

### 1. Shift Scaling (`S_r` vs `S_{2r}`)

- **Location (`arXiv:2311.00446v1`)**: Section 1.1 Theorem 1.1 (Eq. (4),
  `main_paper.tex:146`) and Eq. (7) (`main_paper.tex:160`); Section 2.1 Eqs. (12)--(13)
  (`main_paper.tex:198, 202`); Section 3 Corollary 3.2 (Eq. (50), `main_paper.tex:475`).
- **Source statement**: Defines $S_r(Y) := Y + r \sum_{i=1}^N i e_i^N$ and writes
  $\mathcal{Q}_r = S_r(\mathcal{Q})$ and
  $X(t) = \sum_{g \in W} \mathds{1}_{g^{-1}c}(S_{-r}(X_0) + t V_0) S_r(g(S_{-r}(X_0) + t V_0))$.
- **Note**: Because adjacent coordinates of $Y \in \mathcal{Q}$ satisfy $y_{i+1} - y_i \ge 0$
  whereas $\mathcal{Q}_r$ requires $x_{i+1} - x_i \ge 2r$ (diameter $2r$, not radius $r$),
  $S_r(Y)$ increases consecutive spacings by $r$ rather than $2r$. For $N = 2$, $r = 1$, and
  $X = (0, 0) \in \mathcal{Q}$, $S_r(X) = (1, 2) \notin \mathcal{P}_1$ since $|1 - 2| = 1 < 2$.
- **Resolution & Lean witness**: Conjugating by $S_{2r}$ (`shiftMap N (2 * r)`) maps $\mathcal{Q}$
  isometrically onto $\mathcal{Q}_r$ (`shiftMap_two_mul_image_fundamentalTable`). See
  `Papers.arxiv_2311_00446.erratum_shift_scale_not_in_table`.

### 2. Composition Order of Shifts and Permutations (`S_r ∘ π` vs `π ∘ S_{2r}`)

- **Location (`arXiv:2311.00446v1`)**: Section 2.1 Eq. (13) (`main_paper.tex:202`) and
  Section 1.1 Eq. (7) (`main_paper.tex:160`).
- **Source statement**: Writes $\mathcal{P}_r = \bigcup_{\pi \in \mathfrak{s}(N)} (S_r \circ \pi)\mathcal{Q}$
  and indexes the components of $T\mathcal{P}_r$ in Eq. (7) by $\mathds{1}_{T(\pi\mathcal{Q})}(Z_0)$
  with output $S_r(\pi g(\dots))$.
- **Note**: Even after replacing $S_r$ by $S_{2r}$, applying $S_{2r}$ *after* $\pi$ does
  not preserve the hard-sphere exclusion region $\mathcal{P}_r$: for $N = 2$, $r = 1$,
  $\pi = (0\;1)$, and $X = (0, 2) \in \mathcal{Q}$, we have $\pi(X) = (2, 0)$ and
  $(S_{2r} \circ \pi)(X) = (2 + 2, 0 + 4) = (4, 4) \notin \mathcal{P}_1$, so
  $\bigcup_{\pi \in \mathfrak{s}(2)} (S_{2r} \circ \pi)(\mathcal{Q}) \neq \mathcal{P}_1$.
  Likewise, $\pi\mathcal{Q}$ is mapped into $\mathcal{P}_r$ only when shifted by $S_{2r}$
  *before* applying $\pi$.
- **Resolution & Lean witness**: $\mathcal{P}_r = \bigsqcup_{\pi \in \mathfrak{s}(N)} (\pi \circ S_{2r})(\mathcal{Q})$
  (`hardSphereTable_eq_iUnion_perm` and `pairwiseDisjoint_perm_shift_fundamentalTable`), and
  $T\mathcal{P}_r$ decomposes into the disjoint images $(\pi \circ S_{2r}, \pi)(T\mathcal{Q})$
  (`hardSphereTangentBundle_eq_iUnion_perm`). See
  `Papers.arxiv_2311_00446.erratum_shift_perm_composition_order`.

### 3. Definition 2.1 of Good Initial Data (`\mathcal{G}`)

- **Location (`arXiv:2311.00446v1`)**: Section 2.3, Definition 2.1 (Eqs. (22)--(23),
  `main_paper.tex:260-273`).
- **Source statement**: Defines $\mathcal{G} := \bigsqcup_{X \in \mathcal{Q}} \mathcal{G}_X$ with
  $\mathcal{G}_X := \{V \in \mathbb{R}^N : \ell(X, V) \cap (\bigcup_{\gamma \in \Gamma \setminus \Gamma_2} \partial_\gamma \mathcal{Q}) = \varnothing\}$.
- **Note**: Three boundary/orbit conditions needed for Proposition 2.3 and Theorem 3.1 are
  omitted from the set-builder formula:
  1. *Tangent-bundle membership $(X, V) \in T\mathcal{Q}$*: when $X \in \partial\mathcal{Q}$,
     a velocity $V \notin T_X\mathcal{Q}$ exits $\mathcal{Q}$ immediately for $s < 0$ (e.g., $N = 2$,
     $X_0 = (0, 0)$, $V_0 = (0, 1)$).
  2. *Non-persistent contact*: if $x_{0,i} = x_{0,j}$ and $v_{0,i} = v_{0,j}$ for $i < j$, then
     $X_0 + s V_0 \in \Pi_{i,j}$ for all $s \in \mathbb{R}$, so $\mathcal{D}(Z_0) = \mathbb{R}$ is
     infinite (e.g., $N = 2$, $X_0 = (0, 0)$, $V_0 = (1, 1)$).
  3. *$W$-orbit exclusion for $N \ge 4$*: the free trajectory $\ell(X_0, V_0)$ leaves $\mathcal{Q}$
     after the first collision and is folded back into $\mathcal{Q}$ by $W$. A simultaneous multi-pair
     collision in $\mathcal{Q}$ corresponds to $\ell(X_0, V_0)$ meeting $g^{-1}\partial_\gamma\mathcal{Q}$
     ($g \in W$, $\gamma \in \Gamma \setminus \Gamma_2$) outside $\mathcal{Q}$ (e.g., $N = 4$,
     $X_0 = (0, 1, 2, 4)$, $V_0 = (10/3, 1, 8/3, 0)$ at $s = 3$, where
     $X_0 + 3 V_0 = (10, 4, 10, 4) \in \sigma_{0,3}^{-1}\partial_{(\{0,1\},\{2,3\})}\mathcal{Q}$).
- **Resolution & Lean witness**: `goodInitialData` ($\mathcal{G}$) intersects the literal condition
  with $(X_0, V_0) \in T\mathcal{Q}$, non-coincidence $(X_{0,i} \neq X_{0,j} \lor V_{0,i} \neq V_{0,j})$
  for all $i < j$, and
  $\ell(X_0, V_0) \cap \bigcup_{g \in W} g^{-1} \bigcup_{\gamma \in \Gamma \setminus \Gamma_2} \partial_\gamma\mathcal{Q} = \varnothing$,
  and we prove $\Lambda(T\mathcal{Q} \setminus \mathcal{G}) = 0$ in `InitialDataMeasure.lean`. See
  `Papers.arxiv_2311_00446.erratum_literalGoodInitialData_escapes_table`,
  `Papers.arxiv_2311_00446.erratum_literalGoodInitialData_persistent_contact`, and
  `Papers.arxiv_2311_00446.erratum_literalGoodInitialData_multiPair_orbit`.

### 4. Contact Locality for $N \ge 3$ and Flow Exceptional-Set Coherence

- **Location (`arXiv:2311.00446v1`)**: Section 2.4.1 Proposition 2.3 (`main_paper.tex:297-299`),
  Section 2.4.2 (`main_paper.tex:318`), and Section 4 / Section 1.1 Theorem 1.2
  (`main_paper.tex:165-171, 491-493, 548`).
- **Source statement**:
  1. Proposition 2.3 and Theorem 1.2 state uniqueness of trajectories and Liouville invariance for
     any momentum- and energy-conserving billiard trajectory/flow on $\mathcal{Q}$ or
     $\mathcal{P}_r$ without stating contact locality (that spheres not in contact at time $t$ do
     not instantaneously jump velocity). For $N \ge 3$, global conservation of total momentum and
     kinetic energy alone permits a non-colliding third sphere to exchange energy/momentum during
     a binary collision of spheres $1$ and $2$.
  2. Section 2.4.2 defines a billiard flow $\{T^t\}_{t \in \mathbb{R}}$ via
     $t \mapsto (\Pi_1 \circ T^t)(Z_0)$ agreeing with a billiard trajectory outside an arbitrary
     finite $Z_0$-dependent set of times, without requiring the exceptional set to lie inside the
     trajectory's collision times $\mathcal{T}(X)$ (or requiring initial-value agreement on
     $\mathcal{G}$). Allowing an arbitrary finite exceptional set permits redefining $S^1(Z):=
     (0, 0)$ for all $Z \in T\mathcal{Q}$ while keeping $S^t = T^t$ for $t \neq 1$, which breaks
     a.e. agreement with $T^1$ and Liouville invariance $S^1 \# \Lambda = \Lambda$.
- **Note on Section 2.4.1 Eq. (28) (`main_paper.tex:300-310`)**: The two-particle semi-algebraic
  system Eq. (28) is mathematically true as written under its stated sign convention
  $w_1 - w_2 \le 0, \xi_1 - \xi_2 \ge 0$ (`twoParticle_collision_unique_reversed`); for ordered
  particles colliding on $\mathcal{Q}$ the pre-/post-collisional inequalities are $w_2 \le w_1$
  and $\xi_1 \le \xi_2$ (`twoParticle_collision_unique`). Both versions are proved directly in
  `BilliardTrajectories.lean`.
- **Resolution & Lean witness**: Contact locality (`IsLocalCollision` /
  `hardSphereIsLocalCollision`) and flow initial-value/collision-time coherence ($F \subseteq
  \mathcal{T}(X)$) are included in `IsBilliardFlow` / `IsHardSphereBilliardFlow`. See
  `Papers.arxiv_2311_00446.erratum_nonunique_without_locality` (with explicit
  $Z_0 \in \mathcal{G}$) and `Papers.arxiv_2311_00446.erratum_flow_arbitrary_finite_exception`.

### 5. Removable Discontinuities in Section 3 Corollary 3.2

- **Location (`arXiv:2311.00446v1`)**: Section 3, Corollary 3.2 (Eq. (50), `main_paper.tex:472-477`).
- **Source statement**: States that the raw Weyl sum
  $\sum_{g \in W} \mathds{1}_{g^{-1}c}(S_{-r}(X_0) + t V_0) S_r(g(S_{-r}(X_0) + t V_0))$ equals
  $X(t)$ "for all $t \in \mathbb{R}$".
- **Note**: At collision times $t \in \mathcal{T}(Z_0)$, the unshifted point lies in the
  hyperplane pencil $\Pi$, which is disjoint from every open chamber $g^{-1}c$, so every indicator
  vanishes and the raw sum evaluates to $0 \in \mathbb{R}^N \setminus \mathcal{P}_r$ (matching
  Theorem 1.1, which explicitly restricts the raw sum to $t \in \mathbb{R} \setminus \mathcal{T}(Z_0)$
  and extends continuously across $\mathcal{T}(Z_0)$).
- **Resolution & Lean witness**: `orderedWeylTrajectory` and `hardSphereWeylTrajectory` extend
  continuously across $\mathcal{T}(Z_0)$ (`tendsto_orderedWeylRawTrajectory`) and equal the raw sum
  on $\mathbb{R} \setminus \mathcal{T}(Z_0)$. See
  `Papers.arxiv_2311_00446.erratum_section3_cor_raw_sum_at_collision`.

### 6. Chamber Translation Action in the Proof of Theorem 4.1

- **Location (`arXiv:2311.00446v1`)**: Section 4, proof of Theorem 4.1 (Eqs. (57)--(58),
  `main_paper.tex:524-539`).
- **Source statement**: Changes variables $Y = g(X + t V)$ and $W = g V$ on
  $(g^{-1}c - t V) \cap c$ and writes the resulting domain as $c \cap g(c + t W)$, concluding in
  Eq. (58) that $\mathbb{R}^N \setminus \bigcup_{g \in W} g(c + t W)$ is a null set.
- **Note**: Because $g \in W$ is linear (not translation-equivariant), the image of
  $(g^{-1}c - t V) \cap c$ under $X \mapsto g(X + t V)$ is
  $c \cap (g c + t g V) = c \cap (g c + t W)$ (where $W = g V$), not $c \cap g(c + t W)$.
  Indeed, $g c + t W = g(c + t g^{-1} W) \neq g(c + t W)$ in general: for $N = 2$, $W = (-1, 0)$,
  and $t = 1$, $\bigcup_{h \in W} h(c + t W) = \{y_0 + 1 < y_1\} \cup \{y_1 + 1 < y_0\}$ omits the
  open ball $B(0, 1/2)$ (and the entire strip $\{|y_0 - y_1| \le 1\}$) of positive Lebesgue measure.
- **Resolution & Lean witness**: `map_weylFlow_liouvilleMeasure` in `WeylFlowLiouville.lean` uses
  the exact partition $\mathbb{R}^N \setminus (\Pi - t V) = \bigsqcup_{g \in W} (g^{-1}c - t V)$
  without miscommuting $g$ and translation. See
  `Papers.arxiv_2311_00446.erratum_section4_chamber_image_mismatch` (proving positive Lebesgue
  measure of the complement).

## Source & Attribution

- **Title**: *Weyl Group Representation of Billiard Trajectories for One-dimensional Hard Sphere Dynamics*
- **Author**: Mark Wilkinson
- **Preprint**: `arXiv:2311.00446` (version `v1`, submitted 2023-11-01), <https://arxiv.org/abs/2311.00446>
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>), Copyright © 2023 Mark Wilkinson.
- **Adaptation notice**: This Lean 4 formalization is an AI-generated adaptation of the mathematical
  definitions, statements, and proofs in `main_paper.tex`. It is
  provided without warranties of any kind (see Section 5 of CC BY 4.0) and implies no endorsement by
  the original author.

## Scope

- Every formalizable mathematical definition, lemma, proposition, theorem, and corollary in
  Sections 1--4 of `arXiv:2311.00446v1` is formalized and proved under **standard Lean axioms**
  (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.
- Section 5 (`Closing Remarks`, Eq. (62)) contains only informal outlook remarks
  on infinite-particle formal analogies and open future extensions, with no formal theorem or lemma
  statements.
- Statement and proof discrepancies identified during formalization (such as $S_r$ vs $S_{2r}$,
  permutation-shift composition order, boundary/orbit hypotheses in Definition 2.1, contact
  locality for $N \ge 3$, flow collision-time coherence, and the translation-action typo in
  Eqs. (57)--(58)) are amended in the main theorem statements and proved false in their literal
  form via explicit counterexamples in [`Errata.lean`](Papers/arxiv_2311_00446/Errata.lean); see `## Formalization Notes`.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| [`TableGeometry.lean`](Papers/arxiv_2311_00446/TableGeometry.lean) | Hard sphere table $\mathcal{P}_r$, ordered component $\mathcal{Q}_r$, fundamental table $\mathcal{Q}$, boundary $\partial\mathcal{Q}$, shift map $S_{2r}$, and disjoint decomposition $\mathcal{P}_r = \bigsqcup_{\pi \in \mathfrak{s}(N)} (\pi \circ S_{2r})\mathcal{Q}$ (Section 2.1, Eqs. (9)--(13)). |
| [`TangentBundle.lean`](Papers/arxiv_2311_00446/TangentBundle.lean) | Links, chains $\Gamma$, binary chains $\Gamma_2$, boundary strata $\partial_\gamma\mathcal{Q}$, pre-collisional cones $\mathcal{V}_\gamma$, tangent bundle $T\mathcal{Q}$, shifted bundles $T\mathcal{Q}_r$, $T\mathcal{P}_r$, and Liouville measures $\Lambda$, $\Lambda_r$ (Section 2.2, Eqs. (14)--(18)). |
| [`WeylGroupA.lean`](Papers/arxiv_2311_00446/WeylGroupA.lean) | Root system $A_{N-1}$, simple roots $\Delta$, wall hyperplanes $\Pi_{i,j}$, pencil $\Pi$, fundamental chamber $c = \mathcal{Q}^\circ$, Weyl group $W \le \mathrm{O}(N)$, isomorphism $\mathfrak{s}(N) \simeq^* W$, and Proposition 2.4 (Section 2.5, Eqs. (30)--(36)). |
| [`TangentCurves.lean`](Papers/arxiv_2311_00446/TangentCurves.lean) | Measurability of $T\mathcal{Q}$, $T\mathcal{Q}_r$, $T\mathcal{P}_r$ and left-/two-sided derivative curve characterizations of $T_X\mathcal{Q}$ (Section 2.2, Eqs. (19)--(20)). |
| [`GoodInitialData.lean`](Papers/arxiv_2311_00446/GoodInitialData.lean) | Literal Definition 2.1 set $\mathcal{G}_{\mathrm{lit}}$, repaired good initial data $\mathcal{G} \subset T\mathcal{Q}$, bad initial data $\mathcal{B} = T\mathcal{Q} \setminus \mathcal{G}$, and shifted $\mathcal{G}_r$ on $T\mathcal{Q}_r$ and $T\mathcal{P}_r$ (Section 2.3, Eqs. (21)--(23)). |
| [`InitialDataMeasure.lean`](Papers/arxiv_2311_00446/InitialDataMeasure.lean) | Full-measure proof $\Lambda(\mathcal{B}) = 0$ on $T\mathcal{Q}$, $T\mathcal{Q}_r$, and $T\mathcal{P}_r$ (Section 2.3). |
| [`BilliardTrajectories.lean`](Papers/arxiv_2311_00446/BilliardTrajectories.lean) | Piecewise-affine trajectories, velocity map $V(t) = \frac{d}{ds_-}X(s)$, momentum and energy conservation, contact locality, collision times $\mathcal{T}(X)$, 2-particle semi-algebraic uniqueness (Eq. (28)), and billiard flows (Section 2.4, Eqs. (24)--(29)). |
| [`WeylTrajectory.lean`](Papers/arxiv_2311_00446/WeylTrajectory.lean) | Raw Weyl sum $\widetilde{X}(t)$, discontinuity set $\mathcal{D}(Z_0)$, removable-discontinuity extension $X(t)$, and proof that $X$ is a billiard trajectory on $\mathcal{Q}$ (Section 3, Theorem 3.1, Eqs. (37)--(45)). |
| [`WeylRepresentation.lean`](Papers/arxiv_2311_00446/WeylRepresentation.lean) | Velocity formula (Eq. (46)), left-limit velocity continuity (Eq. (47)), conservation of momentum and energy, contact locality, and $\mathcal{T}(X) = \mathcal{D}(Z_0)$ completing Theorem 3.1 (Section 3, Eqs. (37)--(49)). |
| [`BilliardUniqueness.lean`](Papers/arxiv_2311_00446/BilliardUniqueness.lean) | Uniqueness of momentum- and energy-conserving local billiard trajectories on $\mathcal{Q}$ for $Z_0 \in \mathcal{G}$ (Section 2.4, Proposition 2.3). |
| [`HardSphereRepresentation.lean`](Papers/arxiv_2311_00446/HardSphereRepresentation.lean) | Existence, uniqueness, collision-time identification, and removable-discontinuity Weyl representation on $\mathcal{Q}_r$ (Theorem 1.1, Corollary 3.2, Eqs. (4)--(5), (50)) and across all $\mathfrak{s}(N)$ components of $\mathcal{P}_r$ (Eq. (7)). |
| [`WeylFlowLiouville.lean`](Papers/arxiv_2311_00446/WeylFlowLiouville.lean) | Weyl billiard flow $\{T^t\}_{t \in \mathbb{R}}$ on $T\mathcal{Q}$ (Eq. (51)), block-matrix representation, a.e. agreement with billiard flows, Liouville invariance $T^t \# \Lambda = \Lambda$, and $C^0 \cap L^1$ duality (Section 4, Theorem 4.1, Eqs. (51)--(60)). |
| [`LiouvilleInvariance.lean`](Papers/arxiv_2311_00446/LiouvilleInvariance.lean) | Conjugated flow $\{T_r^t\}_{t \in \mathbb{R}}$ on $T\mathcal{P}_r$ (`hardSphereWeylFlow_isHardSphereBilliardFlow`), Liouville invariance $S^t \# \Lambda_r = \Lambda_r$, and canonical ensemble invariance $S^t \# (E_\beta \Lambda_r) = E_\beta \Lambda_r$ (Section 1.1 / Section 4, Theorem 1.2, Eqs. (8), (61)). |
| [`Errata.lean`](Papers/arxiv_2311_00446/Errata.lean) | Machine-checked counterexamples for all discrepancies catalogued in `## Formalization Notes`. |

## Source-to-Lean Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Section 2.1, Eqs. (9)--(13) (`main_paper.tex:178-204`) | `hardSphereTable`, `orderedHardSphereTable`, `fundamentalTable`, `tableBoundary`, `shiftMap`, `permAction`, `shiftMap_two_mul_image_fundamentalTable`, `hardSphereTable_eq_iUnion_perm`, `pairwiseDisjoint_perm_shift_fundamentalTable` | Source assumes $r > 0$ (`hr : 0 < r`) and $N \ge 2$ (Lean proves partition for all `N : ℕ` and `0 ≤ r` / `0 < r`). | Defines $\mathcal{P}_r$, $\mathcal{Q}_r$, $\mathcal{Q}$, $\partial\mathcal{Q}$, $S_r$, and proves $\mathcal{P}_r = \bigsqcup_{\pi \in \mathfrak{s}(N)} (\pi \circ S_{2r})\mathcal{Q}$ with pairwise disjoint components. | `ConfigSpace N := EuclideanSpace ℝ (Fin N)`, `Equiv.Perm (Fin N)` | Canonical Euclidean carrier; repairs $S_r \mapsto S_{2r}$ and $(S_r \circ \pi) \mapsto (\pi \circ S_{2r})$ (see `## Formalization Notes` §§1--2); non-vacuous for all $N, r > 0$. | SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`) |
| Section 2.2, Eqs. (14)--(20) (`main_paper.tex:205-253`) | `IsLink`, `IsChain`, `IsBinaryChain`, `boundaryComponent`, `binaryBoundary`, `preCollisionalCone`, `tangentFiber`, `tableTangentBundle`, `orderedTableTangentBundle`, `hardSphereTangentBundle`, `liouvilleMeasure`, `orderedLiouvilleMeasure`, `hardSphereLiouvilleMeasure`, `mem_tangentFiber_iff_exists_curve`, `exists_curve_of_mem_interior` | Source works on $N \ge 2$ and $r > 0$; Lean states definitions for arbitrary `N : ℕ`, `r : ℝ`, proving measurability and left-/two-sided derivative curve characterizations for all $X \in \mathcal{Q}$. | Defines links, chains $\Gamma$, $\Gamma_2$, boundary strata $\partial_\gamma\mathcal{Q}$, cones $\mathcal{V}_\gamma$, tangent bundles $T\mathcal{Q}, T\mathcal{Q}_r, T\mathcal{P}_r$, Liouville measures $\Lambda, \Lambda_r$, and characterizes $T_X\mathcal{Q}$ via left derivatives of $\mathcal{Q}$-valued curves. | `ConfigSpace N`, `MeasureTheory.volume`, `Measure.restrict`, `HasDerivWithinAt`, `HasDerivAt` | Canonical product Lebesgue measure and inner-product topology; guards $X \notin \mathcal{Q}$ with empty fiber; non-vacuous on interior and boundary points. | FAITHFUL |
| Section 2.3, Definition 2.1, Eqs. (21)--(23) (`main_paper.tex:254-273`) | `literalGoodInitialData`, `goodInitialData`, `badInitialData`, `orderedGoodInitialData`, `hardSphereGoodInitialData`, `liouvilleMeasure_compl_goodInitialData`, `orderedLiouvilleMeasure_compl_orderedGoodInitialData`, `hardSphereLiouvilleMeasure_compl_hardSphereGoodInitialData` | Source states $N \ge 2$ (and $r > 0$); Lean includes $(X_0, V_0) \in T\mathcal{Q}$, non-persistent contact, and full $W$-orbit avoidance of $\bigcup_{\gamma \in \Gamma \setminus \Gamma_2} \partial_\gamma\mathcal{Q}$. | Defines $\mathcal{G} \subset T\mathcal{Q}$ (and $\mathcal{G}_r \subset T\mathcal{Q}_r$, $\mathcal{G}_{\mathcal{P}_r} \subset T\mathcal{P}_r$) and proves full measure on $T\mathcal{Q}$, $T\mathcal{Q}_r$, and $T\mathcal{P}_r$. | `ConfigSpace N`, `weylGroupA N`, `MvPolynomial.volume_setOfPred_eval_eq_zero` | Repairs Definition 2.1 omissions for boundary/persistent-contact/$N \ge 4$ orbit points (see `## Formalization Notes` §3); full measure proved directly via polynomial zero-locus nullity. | SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`) |
| Section 2.4.1, Eqs. (24)--(29) (`main_paper.tex:279-316`) | `IsPiecewiseAffine`, `velocityMap`, `rightVelocityMap`, `IsBilliardTrajectory`, `orderedIsBilliardTrajectory`, `hardSphereIsBilliardTrajectory`, `ConservesMomentumAndEnergy`, `IsLocalCollision`, `hardSphereIsLocalCollision`, `collisionTimes`, `hardSphereCollisionTimes`, `twoParticle_collision_unique`, `twoParticle_collision_unique_reversed` | Source considers billiard trajectories on $\mathcal{Q}$ and $\mathcal{P}_r$ conserving momentum and energy; Lean adds contact locality (`IsLocalCollision`) and proves both ordering conventions of Eq. (28). | Defines piecewise-affine trajectories, left/right velocities, conservation laws, collision times $\mathcal{T}(X)$, and proves 2-particle velocity exchange uniqueness. | `ConfigSpace N`, `derivWithin`, `HasDerivWithinAt`, `Finset ℝ` | Adds contact locality for $N \ge 3$ (see `## Formalization Notes` §4); `uniqueDiffWithinAt_Iic`/`Ici` guard one-sided derivatives. | SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`) |
| Section 2.4.1, Proposition 2.3 (`main_paper.tex:297-299`) | `billiardTrajectory_eq_weylTrajectory` | Source assumes $N \ge 2$ and $Z_0 = (X_0, V_0) \in \mathcal{G}$ (repaired); Lean takes `(hZ₀ : Z₀ ∈ goodInitialData N)` and a local momentum- and energy-conserving trajectory $X$ with $X(0) = X_0$, $V(0) = V_0$. | Proves $X = \mathrm{weylTrajectory}\;N\;Z_0$, establishing uniqueness of momentum- and energy-conserving local billiard trajectories on $\mathcal{Q}$. | `ConfigSpace N`, `IsBilliardTrajectory`, `ConservesMomentumAndEnergy`, `IsLocalCollision` | Requires contact locality for $N \ge 3$ (see `## Formalization Notes` §4); no smuggled binders; inhabited for all $N$ on `goodInitialData N`. | SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`) |
| Section 2.4.2 (`main_paper.tex:317-320`) | `IsBilliardFlow`, `IsHardSphereBilliardFlow` | Source defines one-parameter families $\{T^t\}_{t \in \mathbb{R}}$ on $T\mathcal{Q}$ (and $T\mathcal{P}_r$) whose base projections are billiard trajectories conserving momentum and energy outside a finite set of times. | Formalizes billiard flows on $T\mathcal{Q}$ and $T\mathcal{P}_r$ with contact locality, initial-value agreement on $\mathcal{G}$, and exceptional sets inside $\mathcal{T}(X)$. | `ConfigSpace N`, `tableTangentBundle`, `hardSphereTangentBundle` | Includes initial-value and collision-time coherence needed for Section 4 flow uniqueness and Liouville invariance (see `## Formalization Notes` §4); instantiated by `weylFlow_isBilliardFlow` and `hardSphereWeylFlow_isHardSphereBilliardFlow`. | SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`) |
| Section 2.5, Proposition 2.4, Eqs. (30)--(36) (`main_paper.tex:321-372`) | `rootSystemA`, `simpleRootsA`, `wallHyperplane`, `hyperplanePencil`, `fundamentalChamber`, `reflectionMatrix`, `weylGroupA`, `permMulEquivWeylGroupA`, `existsUnique_weyl_chamber` | Source assumes $X \in \mathbb{R}^N \setminus \Pi$ (`hX : X ∉ hyperplanePencil N`). | Defines $A_{N-1}$, $\Delta$, $\Pi_{i,j}$, $\Pi$, $c = \mathcal{Q}^\circ$, $W \le \mathrm{O}(N)$, proves $\mathfrak{s}(N) \simeq^* W$, and proves $\exists!\, g \in W$ with $X \in g^{-1}c$. | `Matrix.orthogonalGroup (Fin N) ℝ`, `Equiv.Perm (Fin N)`, `Tuple.sort` | Uses canonical `Matrix.orthogonalGroup` and `Tuple.sort`; no extra axioms; holds for all `N : ℕ` and $X \notin \Pi$. | FAITHFUL |
| Section 3, Theorem 3.1, Eqs. (37)--(49) (`main_paper.tex:375-463`) | `weylRawTrajectory`, `discontinuitySet`, `weylTrajectory`, `tendsto_weylRawTrajectory`, `weylTrajectory_isBilliardTrajectory`, `weylTrajectory_initial`, `weylTrajectory_conservesMomentumAndEnergy`, `weylTrajectory_isLocalCollision`, `collisionTimes_weylTrajectory_eq`, `velocityMap_weylTrajectory_of_notMem`, `velocityMap_weylTrajectory_tendsto_left` | Source assumes $N \ge 2$ and $Z_0 \in \mathcal{G}$ (`hZ₀ : Z₀ ∈ goodInitialData N`). | Proves $\widetilde{X}(t) = \sum_{g \in W} \mathds{1}_{g^{-1}c}(X_0 + t V_0) g(X_0 + t V_0)$ extends continuously across $\mathcal{D}(Z_0)$ to a momentum- and energy-conserving local billiard trajectory $X$ with $\mathcal{D}(Z_0) = \mathcal{T}(X)$, explicit velocity sum (Eq. (46)), and left-limit continuity $V(\tau) = \lim_{t \uparrow \tau} V(t)$ (Eq. (47)). | `ConfigSpace N`, `weylGroupA N`, `Filter.limUnder`, `Filter.Tendsto` | Matches source proof step-by-step via chamber constancy, reflection across $\Pi_{i,j}$, and orthogonality of $W$; inhabited on `goodInitialData N`. | FAITHFUL |
| Section 1.1, Theorem 1.1, Eqs. (4)--(5) (`main_paper.tex:143-153`) | `orderedBilliardTrajectory_existsUnique`, `orderedWeylTrajectory_eq_sum_of_notMem`, `tendsto_orderedWeylRawTrajectory`, `orderedCollisionTimes_eq`, `orderedLiouvilleMeasure_compl_orderedGoodInitialData`, `hardSphereBilliardTrajectory_existsUnique`, `hardSphereWeylTrajectory_eq_sum_of_notMem` | Source assumes $N \ge 2$, $r > 0$, and $Z_0 \in \mathcal{G}_r$ (`hr : 0 < r`, `hZ₀ : Z₀ ∈ orderedGoodInitialData N r`). | Proves $\mathcal{G}_r$ has full Liouville measure, existence and uniqueness of the momentum- and energy-conserving local billiard trajectory on $\mathcal{Q}_r$, explicit shifted Weyl sum off the finite collision-time set $\mathcal{T}(Z_0)$, and removable discontinuities (`tendsto_orderedWeylRawTrajectory`). | `orderedHardSphereTable`, `orderedGoodInitialData`, `orderedLiouvilleMeasure`, `shiftMap N (2 * r)`, `Filter.Tendsto` | Repairs $S_r \mapsto S_{2r}$ and adds contact locality (see `## Formalization Notes` §§1, 4). | SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`) |
| Section 3, Corollary 3.2, Eq. (50) (`main_paper.tex:472-481`) | `orderedWeylRawTrajectory`, `orderedWeylTrajectory`, `orderedWeylTrajectory_eq_sum_of_notMem`, `tendsto_orderedWeylRawTrajectory`, `orderedWeylTrajectory_isBilliardTrajectory`, `orderedWeylTrajectory_conservesMomentumAndEnergy`, `orderedWeylTrajectory_isLocalCollision`, `orderedWeylTrajectory_initial`, `orderedCollisionTimes_eq`, `orderedBilliardTrajectory_unique`, `orderedBilliardTrajectory_existsUnique` | Source assumes $N \ge 2$, $r > 0$, and $Z_0 \in \mathcal{G}_r$ (`hr : 0 < r`, `hZ₀ : Z₀ ∈ orderedGoodInitialData N r`). | Conjugates the $\mathcal{Q}$-trajectory by $S_{2r}$ to obtain the unique momentum- and energy-conserving local billiard trajectory on $\mathcal{Q}_r$, matching the shifted Weyl sum on $\mathbb{R} \setminus \mathcal{T}(Z_0)$ and extending continuously across $\mathcal{T}(Z_0)$. | `orderedHardSphereTable`, `orderedGoodInitialData`, `shiftMap N (2 * r)`, `Filter.Tendsto` | Repairs $S_r \mapsto S_{2r}$, restricts raw sum to $\mathbb{R} \setminus \mathcal{T}(Z_0)$, and adds contact locality (see `## Formalization Notes` §§1, 4, 5). | SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`) |
| Section 1.1, Eq. (7) (`main_paper.tex:158-162`) | `hardSphereWeylTrajectory`, `hardSphereWeylTrajectory_eq_of_mem`, `hardSphereWeylTrajectory_eq_sum_of_notMem`, `hardSphereWeylTrajectory_isBilliardTrajectory`, `hardSphereWeylTrajectory_conservesMomentumAndEnergy`, `hardSphereWeylTrajectory_isLocalCollision`, `hardSphereWeylTrajectory_initial`, `hardSphereCollisionTimes_weylTrajectory_eq`, `hardSphereBilliardTrajectory_unique`, `hardSphereBilliardTrajectory_existsUnique` | Source assumes $N \ge 2$, $r > 0$, and $Z_0 \in \mathcal{G}_{\mathcal{P}_r}$ across all $\mathfrak{s}(N)$ components of $\mathcal{P}_r$. | Proves existence, uniqueness, finite collision-time identification, and the double-sum Weyl group representation formula across all $\mathfrak{s}(N)$ components of $\mathcal{P}_r$. | `hardSphereTable`, `hardSphereGoodInitialData`, `permAction`, `shiftMap N (2 * r)` | Repairs $S_r \mapsto S_{2r}$ and $(S_r \circ \pi) \mapsto (\pi \circ S_{2r})$ (see `## Formalization Notes` §§1--2, 4); non-vacuous for all $r > 0$. | SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`) |
| Section 4, Theorem 4.1, Eqs. (51)--(60) (`main_paper.tex:483-548`) | `weylFlow`, `weylFlow_eq_blockMatrix`, `weylFlow_isBilliardFlow`, `billiardFlow_ae_eq_weylFlow`, `map_weylFlow_liouvilleMeasure`, `lintegral_weylFlow_liouvilleMeasure`, `integral_weylFlow_liouvilleMeasure` | Source assumes $N \ge 2$ and $t \in \mathbb{R}$ (`N : ℕ`, `t : ℝ`, plus `hT : IsBilliardFlow N T` for a.e. agreement). | Defines $T^t$ on $T\mathcal{Q}$ with its $2N \times 2N$ block-matrix form, proves $T^t$ is a local billiard flow agreeing $\Lambda$-a.e. with any local billiard flow, and proves $T^t \# \Lambda = \Lambda$ and $C^0 \cap L^1$ duality. | `liouvilleMeasure`, `Measure.map`, `Matrix.mulVec`, `MeasurePreserving` | Avoids the Eqs. (57)--(58) chamber-image typo by partitioning $\mathbb{R}^N \setminus (\Pi - t V)$ directly (see `## Formalization Notes` §6); all proofs under standard Lean axioms. | SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`) |
| Section 1.1 / Section 4, Theorem 1.2, Eq. (8) & Eq. (61) (`main_paper.tex:165-171, 549-553`) | `hardSphereWeylFlow`, `hardSphereWeylFlow_isHardSphereBilliardFlow`, `hardSphereBilliardFlow_ae_eq_weylFlow`, `map_hardSphereWeylFlow_liouvilleMeasure`, `map_hardSphereBilliardFlow_liouvilleMeasure`, `canonicalDensity`, `canonicalEnsemble`, `map_hardSphereBilliardFlow_canonicalEnsemble` | Source assumes $N \ge 2$, $r > 0$, $\beta > 0$, $t \in \mathbb{R}$, and a momentum- and energy-conserving billiard flow $\{S^t\}_{t \in \mathbb{R}}$ on $T\mathcal{P}_r$ (`hr : 0 < r`, `β : ℝ`, `hS : IsHardSphereBilliardFlow N r S`). | Instantiates `IsHardSphereBilliardFlow` via `hardSphereWeylFlow` and proves $S^t \# \Lambda_r = \Lambda_r$ and $S^t \# (E_\beta \Lambda_r) = E_\beta \Lambda_r$ for all $t \in \mathbb{R}$ (generalizing $\beta > 0$ to all $\beta \in \mathbb{R}$). | `hardSphereLiouvilleMeasure`, `Measure.withDensity`, `Measure.map` | Requires contact locality and flow collision-time coherence (`IsHardSphereBilliardFlow`) for $N \ge 3$ (see `## Formalization Notes` §4); generalizes $\beta > 0$ to $\beta \in \mathbb{R}$. | SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`) |
