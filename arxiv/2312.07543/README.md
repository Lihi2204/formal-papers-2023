# Formalization of *An elementary and direct computation of cohomology with and without a group action* (`arXiv:2312.07543`)

Lean 4 formalization of Makiko Sasada's paper *An elementary and direct computation of cohomology with and without a group action* (`arXiv:2312.07543`, submitted 2023-12-04; *RIMS Kokyuroku* No.2177, 2021).

## Formalization Notes

Source: Makiko Sasada, *An elementary and direct computation of cohomology with and without a group action*, `arXiv:2312.07543` (submitted 2023-12-04; *RIMS Kokyuroku* No.2177, 2021).

### 1. Section 1, Subsection 1.1, Proposition 1.2 (`main.tex`, lines 253–269)

#### Source Statement

Assuming $\ker \pi \subset U^G$, $m := \dim \ker \pi \in \mathbb{N}$, and $d := \mathrm{rank}\, G^{\mathrm{ab}}$, Proposition 1.2 (`\label{prop:general}`) states $\dim \pi(U)^G / \pi(U^G) \le md$, and obtains equality and unique decomposition from a basis $\{u_1, \dots, u_m\}$ of $\ker \pi$, a generating set $\{g_1, \dots, g_d\}$ of the free part $G^*$ of $G^{\mathrm{ab}}$, and Kronecker-delta lifts $u_{j,k} \in \tilde{U}$.

#### Formalized Hypotheses (`Papers/arxiv_2312_07543/LinearGroupAction.lean` & `GraphCohomology.lean`)

- In the proof of Proposition 1.2, passing to a $d$-element generating set $\{g_1, \dots, g_d\}$ of the torsion-free quotient $G^* = G^{\mathrm{ab}} / \mathrm{torsion}(G^{\mathrm{ab}})$ (`AbelianizationFreePart G`) to apply Proposition 1.1 (`prop_decomp`) implicitly assumes that $G^*$ is finitely generated of rank $d$.
- In `Papers/arxiv_2312_07543/LinearGroupAction.lean`, `finiteDimensional_invRangeQuotient_of_fg_abelianization` and `finrank_invRangeQuotient_le_of_fg_abelianization` make this assumption explicit via `[Group.FG (Group.Abelianization G)]`, which ensures that `Additive (AbelianizationFreePart G)` is a finitely generated free $\mathbb{Z}$-module of rank $\mathrm{finrank}_{\mathbb{Z}}\, G^{\mathrm{ab}}$. By contrast, `finrank_invRangeQuotient_eq_iff_exists_delta_preimageInv`, `prop_general`, and `prop_general_freePart` do not require `[Group.FG (Group.Abelianization G)]`, taking a $d$-element generating family directly.
- Similarly, in `Papers/arxiv_2312_07543/GraphCohomology.lean`, `finiteDimensional_graph_invRangeQuotient_of_connected`, `finrank_graph_invRangeQuotient_le_of_connected`, `finrank_graph_invRangeQuotient_eq_of_connected_of_free`, and `finrank_graph_invRangeQuotient_eq_iff_of_connected` include `[Group.FG (Group.Abelianization G)]` (with the latter three also assuming `[Nonempty V]` so that $\dim_{\mathbb{R}} \ker \pi = 1$).

### 2. Section 2, Example 2.2, Second Proposition (`main.tex`, lines 359–368)

#### Source Statement

For a connected symmetric directed graph $X = (V, E)$ with $U = C^0(X)$, $W = C^1(X)$, coboundary $\pi(f)(e) = f(te) - f(oe)$, and a group $G$ acting on $X$ by symmetric digraph automorphisms with $d = \mathrm{rank}\, G^{\mathrm{ab}}$, the second proposition of Example 2.2 (`main.tex`, lines 359–361) states:

> Suppose the graph $X$ is connected and $d$ be the rank of $G^{\mathrm{ab}}$. Then, $\dim \pi(U)^G / \pi(U^G) \le d$. Moreover, $\dim \pi(U)^G / \pi(U^G) = d$ holds if and only if the action of $G$ to the graph $X$ is free.

#### Mathematical Discussion

Both the upper bound $\dim_{\mathbb{R}}(\pi(U)^G / \pi(U^G)) \le d$ and the $\Leftarrow$ implication (if $G$ acts freely on $X$, then $\dim_{\mathbb{R}}(\pi(U)^G / \pi(U^G)) = d$) hold unconditionally.

In the proof of the $\Rightarrow$ implication (`main.tex`, lines 363–367), the argument passes to $\tilde{U} = \pi^{-1}(W^G)$ and the torsion-free part $G^*$ of the abelianization $G^{\mathrm{ab}}$ via Subsection 1.1 (`Proposition 1.2`), obtaining functions $f_j \in \tilde{U}$ satisfying $(g_i - \mathrm{id}) f_j = \delta_{i,j} \mathbf{1}_V$ for generators $g_1, \dots, g_d$ of $G^*$. Applying the telescoping evaluation of Proposition 2.1 (`prop:graph`) to $G^*$ shows that any group element $g \in G$ fixing a vertex $v \in V$ must have trivial image in $G^*$ — equivalently, its image $[g] \in G^{\mathrm{ab}}$ has finite order. However, elements lying in the commutator subgroup $[G, G]$ or in the torsion subgroup of $G^{\mathrm{ab}}$ act trivially on $\tilde{U}$ by Lemma 1.1 and Proposition 1.2 (`smul_eq_of_abelianization_eq`, `smul_eq_of_isOfFinOrder_abelianization`), so such elements can fix vertices of $X$ without preventing $\dim_{\mathbb{R}}(\pi(U)^G / \pi(U^G)) = d$.

#### Formalized Counterexample and Sharp Criterion (`Papers/arxiv_2312_07543/GraphCohomology.lean`)

- **Counterexample (`counterexample_connected_graph_eq_not_free`)**: Let $X$ be the nonempty connected integer line symmetric digraph `IntLineVertex` ($V = \mathbb{Z}$ with reversible directed edges between $n$ and $n \pm 1$), and let $G =$ `IntZModTwo` $\cong \mathbb{Z} \times (\mathbb{Z} / 2\mathbb{Z})$ (finitely generated with abelianization rank $d = 1$) act on $X$ by symmetric digraph automorphisms via $(n, \varepsilon) \cdot x = x + n$. Then $\dim_{\mathbb{R}}(\pi(U)^G / \pi(U^G)) = 1 = d$, while the order-$2$ element $(0, 1) \ne (0, 0)$ fixes every vertex $x \in \mathbb{Z}$, so the action of $G$ on $X$ is not free.
- **Unconditional upper bound and $\Leftarrow$ direction**: Formalized as `finrank_graph_invRangeQuotient_le_of_connected` and `finrank_graph_invRangeQuotient_eq_of_connected_of_free`.
- **Sharp repaired equivalence (`finrank_graph_invRangeQuotient_eq_iff_of_connected`)**: For a nonempty connected symmetric directed graph $X = (V, E)$ and a group $G$ with finitely generated abelianization,
  $$\dim_{\mathbb{R}}\bigl(\pi(U)^G / \pi(U^G)\bigr) = \mathrm{rank}_{\mathbb{Z}}\, G^{\mathrm{ab}} \iff \forall g \in G,\ \forall v \in V,\ g \cdot v = v \implies \text{$[g] \in G^{\mathrm{ab}}$ has finite order}.$$
  When $G$ is free abelian ($G \cong \mathbb{Z}^d$, as in Proposition 2.1 / `prop_graph`), $G^{\mathrm{ab}} \cong G$ is torsion-free, so this condition reduces directly to freeness of the $G$-action on $V$.

## Source & Attribution

- **Title**: *An elementary and direct computation of cohomology with and without a group action*
- **Author(s)**: Makiko Sasada
- **Copyright**: Copyright © 2023 Makiko Sasada (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.07543 (`arXiv:2312.07543`, submitted 2023-12-04); RIMS Kokyuroku No.2177 (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Version Note**: The staged source metadata (`SOURCE_LICENSE.txt`) records `arXiv:2312.07543` with publication date `2023-12-04` (without an explicit `vN` suffix).
- **Scope on Section 2, Example 2.3**: As stated in the source text (*"Finally, we give an application to the configuration space with interaction structure, though we do not give a precise definition"*, `main.tex` lines 371–388), the uniform local cochain spaces $C^0_{\mathrm{unif}}(S^X)$, $Z^1_{\mathrm{unif}}(S^X)$ and transition differential $\partial$ of Bannai–Kametani–Sasada (`arXiv:2009.04699`) are cited externally without definition in the paper. All self-contained algebraic constructions and cocycle computations written in Example 2.3 — formal single-site sums $\xi_X = \sum_{x \in X} \xi_x$, their $G$-invariance $\xi_X \in U^G$, weighted single-site sums $\tilde{f}_j = \sum_{x \in X} f_j(x)\xi_x$, and the Kronecker-delta identities $(g_i - \mathrm{id})\tilde{f}_j = -\delta_{i,j}\xi_X$ over a connected locale with a free $G$-action — are formalized in `Papers/arxiv_2312_07543/GraphCohomology.lean`, while the abstract dimension and decomposition theorems of Subsection 1.1 (`prop_general`) apply directly to any $G$-equivariant linear map $\pi : U \to W$ satisfying those hypotheses.
- **Statement Discrepancy in Section 2, Example 2.2**: In the second proposition of Example 2.2 (`main.tex` lines 359–368), the upper bound $\dim(\pi(U)^G / \pi(U^G)) \le d$ and the $\Leftarrow$ implication hold as stated, whereas the $\Rightarrow$ implication requires vertex stabilizers to map into the torsion subgroup of $G^{\mathrm{ab}}$ rather than triviality in $G$ itself; both a counterexample (`G = ℤ × (ℤ / 2ℤ)` acting on `V = ℤ`) and the sharp equivalence are formalized in `GraphCohomology.lean` and documented in `## Formalization Notes`.

## Module Structure

| Module | Source Coverage (`main.tex`) | Summary |
|:--- |:--- |:--- |
| `Papers/arxiv_2312_07543/LinearGroupAction.lean` | Section 1 & Subsection 1.1 (lines 127–270) | Equivariant linear maps $\pi : U \to W$, invariant subspaces $U^G, W^G, \pi(U)^G$, Proposition 1.1 (`prop_decomp`), Corollary 1.1 (`cor_decomp`), Lemma 1.1 (`smul_eq_of_abelianization_eq`), and Proposition 1.2 (`prop_general`) |
| `Papers/arxiv_2312_07543/TorusDeRham.lean` | Section 2, Example 2.1 (lines 274–309) | Smooth $0$- and $1$-forms on $\mathbb{R}^d$, exterior derivative $\pi = d$, Poincaré lemma on $\mathbb{R}^d$, $\mathbb{Z}^d$-translation action, descent to the smooth quotient manifold $\mathbb{T}^d = \mathbb{R}^d / \mathbb{Z}^d$, isomorphism $H^1_{\mathrm{dR}}(\mathbb{T}^d) \simeq \mathbb{R}^d$, and canonical decomposition of closed $\mathbb{Z}^d$-invariant $1$-forms |
| `Papers/arxiv_2312_07543/GraphCohomology.lean` | Section 2, Examples 2.2 & 2.3 (lines 311–388) | Symmetric directed graphs via `[Quiver V] [Quiver.HasInvolutiveReverse V]`, graph coboundary and Kirchhoff's potential theorem, Proposition 2.1 (`prop_graph`) for $G \cong \mathbb{Z}^d$, general-$G$ connected-graph criterion (`finrank_graph_invRangeQuotient_eq_iff_of_connected`) + torsion-stabilizer counterexample, and single-site formal sums (`SiteFormalSum`) |
| `Papers/arxiv_2312_07543.lean` | Paper umbrella | Re-exports all three modules under `namespace Papers.arxiv_2312_07543` |

## Mathematical Highlights

1. **Invariant Range Quotients Without Group Cohomology (`LinearGroupAction.lean`)**:
   - For real vector spaces $U, W$ with linear $G$-actions and a $G$-equivariant linear map $\pi : U \to W$, `invRangeQuotient G π` models $\pi(U)^G / \pi(U^G)$ where $\pi(U)^G = \pi(U) \cap W^G$.
   - `prop_decomp` proves $\dim_{\mathbb{R}}(\pi(U)^G / \pi(U^G)) \le (\dim_{\mathbb{R}} \ker \pi) \cdot d$ when $G$ is generated by $g_1, \dots, g_d$, with equality iff $\ker \pi \subseteq U^G$ and $(\ker \pi)^d \subseteq \bar{g}(U)$, where $(\bar{g}u)_i = g_i u - u$ (`diffMap`).
   - `cor_decomp` and `corDecompEquiv` establish unique coordinate decomposition $w = \pi(\sum_{j,k} a_{j,k} u_{j,k} + u)$ ($u \in U^G$) from Kronecker-delta cocycle lifts $(g_i - \mathrm{id}) u_{j,k} = \delta_{i,j} u_k$, proving independence of $(a_{j,k})$ from the choice of lifts $u_{j,k}$.
   - Under $\ker \pi \subseteq U^G$, `smul_eq_of_abelianization_eq` and `smul_eq_of_isOfFinOrder_abelianization` show that the $G$-action on $\tilde{U} = \pi^{-1}(W^G)$ factors through the torsion-free quotient `AbelianizationFreePart G` of $G^{\mathrm{ab}}$, yielding `prop_general` for arbitrary groups with finitely generated abelianization (witnessed on the non-abelian group `BenchGroup` $\cong \mathbb{Z} \times S_3$ in `benchmark_finrank_invRangeQuotient_eq_one`).

2. **De Rham Cohomology of the Flat Torus $\mathbb{T}^d = \mathbb{R}^d / \mathbb{Z}^d$ (`TorusDeRham.lean`)**:
   - Models smooth $0$-forms (`EuclidZeroForm d`) and $1$-forms (`EuclidOneForm d`) on `EuclideanSpace ℝ (Fin d)` with exterior derivative `euclidExtDerivZero d` satisfying the coordinate formula $df = \sum_{i=1}^d \frac{\partial f}{\partial x_i}\,dx_i$ (`euclidExtDerivZero_ofSmooth_eq_sum`) and $\ker d \simeq_{\mathbb{R}} \mathbb{R}$ (`kerEuclidExtDerivZeroEquiv`).
   - Proves the degree-$1$ Poincaré lemma on $\mathbb{R}^d$ (`range_euclidExtDerivZero_eq_closedForms`), constructs the smooth quotient manifold `FlatTorus d`, identifies $\pi(U)^G$ and $\pi(U^G)$ with closed and exact smooth $1$-forms on $\mathbb{T}^d$ (`torusClosedOneFormsEquiv`, `torusExactOneFormsEquiv`), and establishes $\pi(U)^G / \pi(U^G) \simeq_{\mathbb{R}} H^1_{\mathrm{dR}}(\mathbb{T}^d) \simeq_{\mathbb{R}} \mathbb{R}^d$ (`invRangeQuotientEquivTorusDeRhamOne`, `torusDeRhamOneEquiv`, `finrank_torusDeRhamOne`) together with the closed $\mathbb{Z}^d$-invariant $1$-form decomposition `closed_inv_oneForm_decomp` (witnessed on $\mathbb{T}^2$ in `flatTorus_two_nonvacuous`).

3. **Discrete Graph Cohomology & Single-Site Formal Sums (`GraphCohomology.lean`)**:
   - Models symmetric directed graphs via `[Quiver V] [Quiver.HasInvolutiveReverse V]`, $0$-cochains `GraphZeroForm V`, skew-symmetric $1$-cochains `GraphOneForm V` ($w(\bar{e}) = -w(e)$), coboundary `graphCoboundary V`, $\dim_{\mathbb{R}} \ker \pi = m$ (`finrank_ker_graphCoboundary`), and path-independence characterization of exact $1$-cochains (`isClosedGraphOneForm_iff_mem_range`).
   - Proves `prop_graph` and `closed_graphOneForm_decomp` for $G \cong \mathbb{Z}^d$ (witnessed for $d = 2, m = 2$ in `benchmark_prop_graph_two_components`), the sharp connected-graph criterion `finrank_graph_invRangeQuotient_eq_iff_of_connected` alongside `finrank_graph_invRangeQuotient_eq_of_connected_of_free` and `counterexample_connected_graph_eq_not_free`, and the formal single-site sum identities `siteSum_mem_fixedSubmodule`, `smul_sub_weightedSiteSum_of_shift`, and `exists_weightedSiteSum_cocycle_of_connected_free`.
