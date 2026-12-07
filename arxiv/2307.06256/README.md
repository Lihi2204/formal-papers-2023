# Groups of Binary Operations and Binary $G$-Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Pavel S. Gevorgyan
- **Publication**: *Topology and its Applications* **201** (2016), 18–28
  ([doi:10.1016/j.topol.2015.12.024](https://doi.org/10.1016/j.topol.2015.12.024))
- **arXiv version**: `arXiv:2307.06256v1`
- **Module root / namespace**: `Papers.arxiv_2307_06256` (all declarations below live inside `namespace Papers.arxiv_2307_06256`)
- **Axiom foundation**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`);
  zero custom axioms and zero conditional conjecture hypotheses.

## Formalization Notes

Source: Pavel S. Gevorgyan, *Groups of Binary Operations and Binary $G$-Spaces*, *Topology and its
Applications* **201** (2016), 18–28 (`arXiv:2307.06256v1`).

Throughout `arXiv:2307.06256v1`, all spaces are Hausdorff topological spaces (Section 1) and all
continuous function spaces carry the compact-open topology (Section 1). Under these standing
conventions, two minor discrepancies were identified during formalization and resolved with
counterexamples and sharp statements. All equation numbers below refer to the compiled equation
numbers of `arXiv:2307.06256v1`.

---

### 1. Joint Continuity of Composition on $C_2(X)$ (Section 2, Proposition 1)

- **Source location**: Section 2, Proposition 1 (`arXiv:2307.06256v1`).
- **Note**: For an arbitrary Hausdorff space $X$, Proposition 1 states that $C_2(X) =
  C(X^2, X)$ under the binary operation $(f * \varphi)(t, x) = f(t, \varphi(t, x))$ (Eq. (1)) is a
  topological semigroup with identity $e(t, x) = x$, i.e., a topological monoid. The proof verifies
  associativity and the two-sided identity law for $e$, without checking joint continuity of
  $* : C_2(X) \times C_2(X) \to C_2(X)$ in the compact-open topology. On a non-locally-compact
  Hausdorff space such as $X = \mathbb{Q}$, joint continuity of $*$ fails: embedding
  $C(\mathbb{Q}, \mathbb{Q})$ into $C_2(\mathbb{Q})$ via $\tilde{g}(t, x) = g(x)$ makes
  $(\tilde{f} * \widetilde{\mathrm{const}_q})(0, 0) = f(q)$, so joint continuity of $*$ at $(0, 0)$
  would force joint continuity of the evaluation map $C(\mathbb{Q}, \mathbb{Q}) \times \mathbb{Q}
  \to \mathbb{Q}$ at $(0, 0)$, whereas compact subsets of $\mathbb{Q}$ have empty interior and can
  be separated from nearby rationals by clopen intervals with irrational endpoints.
- **Lean counterexample**: `ContinuousBinaryOp.not_continuousMul_rat` in
  `Papers/arxiv_2307_06256/BinaryOperations.lean` proves
  `¬ ContinuousMul (ContinuousBinaryOp ℚ)` on the Hausdorff metric space $\mathbb{Q}$.
- **Amended statements**: In `Papers/arxiv_2307_06256/BinaryOperations.lean`:
  - `ContinuousBinaryOp.instMonoid` establishes the unconditional monoid structure with identity
    $e(t, x) = x$ on every topological space $X$;
  - `ContinuousBinaryOp.continuous_mul_right` proves continuity of right translation $(\cdot *
    \varphi)$ for every space $X$, and `ContinuousBinaryOp.continuous_mul_left` proves continuity
    of left translation $(f * \cdot)$ for every Hausdorff space $X$ (so $C_2(X)$ is always a
    semitopological monoid on Hausdorff spaces);
  - `ContinuousBinaryOp.instContinuousMul` proves `ContinuousMul (ContinuousBinaryOp X)` (making
    $C_2(X)$ a topological monoid) whenever `[LocallyCompactSpace X]`.

---

### 2. Conjugation Direction in the Slice Equivalence of Example 2 (Section 3)

- **Source location**: Section 3, inline calculation after Proposition 4 (`arXiv:2307.06256v1`).
- **Note**: For the binary action $\alpha(g, h_1, h_2) = h_1 g h_1^{-1} h_2$ of a
  topological group $G$ on itself (Example 2, Eq. (14)), all induced slice actions
  $\alpha_h(g, y) = h g h^{-1} y$ are indeed mutually equivalent. In the inline verification after
  Proposition 4, however, the map $f : G \to G$ is written as $f(y) = h^{-1} y h$ and claimed to
  satisfy $f(\alpha_e(g, \tilde{g})) = \alpha_h(g, f(\tilde{g}))$. Evaluating both sides gives
  $f(\alpha_e(g, \tilde{g})) = h^{-1} g \tilde{g} h = (h^{-1} g h) f(\tilde{g}) =
  \alpha_{h^{-1}}(g, f(\tilde{g}))$, whereas $\alpha_h(g, f(\tilde{g})) = h g h^{-1} f(\tilde{g})$;
  at $\tilde{g} = e$, equality reduces to $h^{-1} g h = h g h^{-1}$, which fails whenever $h^2$
  does not commute with $g$.
- **Lean counterexample**: `BinaryAction.exists_conjMul_inv_conj_ne` in
  `Papers/arxiv_2307_06256/BinaryActions.lean` exhibits elements $h, g, x$ in the compact Hausdorff
  discrete group `Equiv.Perm (Fin 3)` for which $f(\alpha_1(g, x)) \neq \alpha_h(g, f(x))$ under
  $f(y) = h^{-1} y h$.
- **Amended statements**: In `Papers/arxiv_2307_06256/BinaryActions.lean`:
  - `BinaryAction.conjMulSliceEquivariantHomeomorph` proves that conjugation by $h$, $y \mapsto
    h y h^{-1}$, is an equivariant homeomorphism from $\alpha_1$ to $\alpha_h$;
  - `BinaryAction.conjMulSliceInvEquivariantHomeomorph` proves that $y \mapsto h^{-1} y h$ is the
    inverse equivariant homeomorphism from $\alpha_h$ to $\alpha_1$;
  - `BinaryAction.conjMulSliceTransEquivariantHomeomorph` establishes equivariant homeomorphisms
    between $\alpha_{h_1}$ and $\alpha_{h_2}$ for all $h_1, h_2 \in G$.

## Source & Attribution

- **Title**: *Groups of Binary Operations and Binary $G$-Spaces*
- **Author(s)**: Pavel S. Gevorgyan
- **Copyright**: Copyright © 2023 Pavel S. Gevorgyan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.06256v1 (`arXiv:2307.06256v1`); DOI: https://doi.org/10.1016/j.topol.2015.12.024; Topology and its Applications, 201(2016), 18-28
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes all definitions, examples, propositions, theorems, and corollaries across
Sections 1–5 of `arXiv:2307.06256v1` in Lean 4 inside `namespace Papers.arxiv_2307_06256`:

1. **Compact-Open Function Spaces and Homeomorphism Groups (Section 1)**:
   - For every Hausdorff space $X$ and topological group $G$, the compact-open mapping space
     $C(X, G)$ is a topological group under pointwise multiplication
     (`ContinuousMap.isTopologicalGroup_of_t2Space`, Theorem 1).
   - Equipping self-homeomorphisms with the compact-open subspace topology
     `Homeomorph.WithForwardCompactOpen X X` yields a group $H(X)$ that is not a topological group
     on general locally compact Hausdorff spaces
     (`Homeomorph.WithForwardCompactOpen.not_isTopologicalGroup_dijkstraSet`), and becomes a
     topological group whenever $X$ is locally compact and locally connected
     (`Homeomorph.WithForwardCompactOpen.isTopologicalGroup_of_locallyConnected`, Theorem 2).
2. **Continuous and Invertible Binary Operations (Section 2)**:
   - The space $C_2(X)$ (`ContinuousBinaryOp X`) of continuous maps $X \times X \to X$ in the
     compact-open topology forms a monoid under $(f * \varphi)(t, x) = f(t, \varphi(t, x))$
     (Eq. (1)) with identity $e(t, x) = x$, has continuous one-sided translations on Hausdorff
     spaces, and is a topological monoid when $X$ is locally compact
     (`ContinuousBinaryOp.instContinuousMul`; see `## Formalization Notes` for the discontinuity
     counterexample on $\mathbb{Q}$).
   - Invertible elements of $C_2(X)$ (Definition 1, Eq. (2)) form the group $H_2(X)$
     (`InvertibleBinaryOp X`) in the compact-open subspace topology. Every invertible $f \in C_2(X)$
     induces slice homeomorphisms $f_t(x) = f(t, x)$ (Eq. (3);
     `ContinuousBinaryOp.IsInvertible.isHomeomorph_slice`, Theorem 3), and on locally compact
     locally connected spaces slicewise homeomorphicity is necessary and sufficient for
     invertibility (`ContinuousBinaryOp.isInvertible_iff_forall_isHomeomorph_slice`, Theorems 4–5).
   - For arbitrary topological spaces $X$, $H(X)$ embeds algebraically and topologically onto a
     subgroup of $H_2(X)$ (`InvertibleBinaryOp.ofHomeomorphRangeContinuousMulEquiv`, Proposition 2).
     When $X$ is locally compact, locally connected, and Hausdorff, $C(X, H(X)) \simeq_{t}^* H_2(X)$
     (`InvertibleBinaryOp.continuousMapHomeomorphMulEquiv`, Theorem 6, Eq. (10)), making
     $H_2(X)$ a topological group (`InvertibleBinaryOp.isTopologicalGroup_of_locallyConnected`,
     Corollary 1) and yielding $|H_2(X)| = (n!)^n$ for finite Hausdorff spaces of size $n$
     (`InvertibleBinaryOp.natCard_eq_factorial_pow`, Corollary 2), together with the explicit Klein
     four-group generators and Cayley table on a two-point space and
     $|H_2(\mathrm{Fin}\ 3)| = 216$ (Example 1).
3. **Binary Group Actions (Section 3)**:
   - Continuous binary actions $\alpha : G \times X^2 \to X$ (`BinaryAction G X`, Definition 2,
     Eqs. (11)–(13)) induce continuous homomorphisms $G \to H_2(X)$
     (`BinaryAction.toInvertibleBinaryOpContinuousMonoidHom`, Proposition 3, Eq. (17)) and
     ordinary continuous slice actions $\alpha_t$ (`BinaryAction.SliceSpace`, Proposition 4,
     Eq. (18)).
   - Both canonical examples — $\alpha(g, h_1, h_2) = h_1 g h_1^{-1} h_2$ on $G$
     (`BinaryAction.conjMul`, Example 2, Eq. (14)) and $\alpha(A, x, y) = (E - A)x + Ay$ for
     $GL(n, \mathbb{R})$ on $\mathbb{R}^n$ (`BinaryAction.affineGL`, Example 3, Eqs. (15)–(16)) —
     have mutually equivalent slice actions (`EquivariantHomeomorph`; see `## Formalization Notes`
     for the conjugation direction note in Example 2).
   - Subset images $KA$ and $GA$ preserve openness and, when $G$ is compact and $K \subseteq G$ is
     closed, compactness (`BinaryAction.isOpen_and_isCompact_setImageSet`, Theorem 7;
     `BinaryAction.isOpen_and_isCompact_groupImageSet`, Corollary 3).
4. **The Category of Binary $G$-Spaces (Section 4)**:
   - Bi-equivariant continuous maps (`BiEquivariantMap`, Definition 3) and bi-equivalences
     (`BiEquivalence`, closed under inversion) assemble into the concrete category
     $G\text{-}\mathrm{Top}^2$ (`BinaryGTopCat G`, Theorem 8) and induce slicewise equivariant
     maps (Proposition 5).
   - Trivial actions and first-coordinate-independent binary actions $g(x, x') = g \cdot x'$
     (`BinaryAction.ofMulAction`, Eq. (19)) yield the chain of fully faithful embeddings
     $\mathrm{Top} \hookrightarrow G\text{-}\mathrm{Top} \hookrightarrow G\text{-}\mathrm{Top}^2$
     (`GTopCat.fromTopCat`, `GTopCat.toBinaryGTopCat`), while $\tilde{\alpha}(g, x, x') =
     (x, \alpha(g, x, x'))$ defines the covariant functor
     `BinaryGTopCat.diagProdFunctor : BinaryGTopCat G ⥤ GTopCat G`.
5. **Invariant Sets, Binary Orbits, and Distributive Actions (Section 5)**:
   - Invariant sets $GA = A$ (`BinaryAction.IsInvariant`, Definition 4) are closed under arbitrary
     intersections, whereas on $\mathbb{R}^n$ every singleton $\{x\}$ is $GL(n, \mathbb{R})$-invariant
     yet $GL(n, \mathbb{R})\{x, y\} = \mathbb{R}^n$ for $x \neq y$
     (`BinaryAction.groupImageSet_pair_affineGL`, `BinaryAction.not_isInvariant_union_singleton_affineGL`).
   - Minimal invariant orbits $[x]$ (`BinaryAction.orbit`, Definition 5) satisfy $x \in G(x, x)
     \subseteq [x]$, with $G(x, x) = [x]$ whenever $G(x, x)$ is invariant.
   - Distributive binary $G$-spaces (`BinaryAction.IsDistributive`, Definition 6, Eq. (20)),
     exemplified by `BinaryAction.conjMul G` (Example 4), satisfy `IsInvariant (α.diagSet x)` and
     therefore $G(x, x) = [x]$ for every $x \in X$ (`BinaryAction.IsDistributive.isInvariant_diagSet`,
     Theorem 9).
   - Note: Questions 1–4 in Section 5 are open problems posed by the author rather than theorem
     statements.

## Section-to-Module Correspondence

All declarations below are in `namespace Papers.arxiv_2307_06256`.

| Paper section & item (`arXiv:2307.06256v1`) | Lean module | Primary Lean declarations |
|:--- |:--- |:--- |
| §1, Theorem 1 | `BinaryOperations.lean` | `ContinuousMap.isTopologicalGroup_of_t2Space`, `ContinuousMap.instIsTopologicalGroupOfT2Space` |
| §1, Theorem 2 & non-group remark | `BinaryOperations.lean` | `Homeomorph.WithForwardCompactOpen.isTopologicalGroup_of_locallyConnected`, `Homeomorph.WithForwardCompactOpen.not_isTopologicalGroup_dijkstraSet` |
| §1, $G$-spaces & $G\text{-}\mathrm{Top}$; $|S_n(X)| = n!$ | `BinaryCategory.lean`, `BinaryOperations.lean` | `GTopCat`, `GTopCat.instCategory`, `Equiv.Perm.natCard_eq_factorial` |
| §2, $C_2(X)$, Eq. (1), Proposition 1 | `BinaryOperations.lean` | `ContinuousBinaryOp`, `ContinuousBinaryOp.instMonoid`, `ContinuousBinaryOp.instContinuousMul`, `ContinuousBinaryOp.not_continuousMul_rat` |
| §2, Definition 1 (Eq. (2)), $H_2(X)$, Example 1 | `BinaryOperations.lean`, `InvertibleGroup.lean` | `ContinuousBinaryOp.IsInvertible`, `InvertibleBinaryOp`, `InvertibleBinaryOp.boolPhi1`, `InvertibleBinaryOp.boolPhi2`, `InvertibleBinaryOp.boolMulEquivKleinFour`, `InvertibleBinaryOp.natCard_fin_three` |
| §2, Theorems 3–5 (Eqs. (3)–(9)) | `BinaryOperations.lean` | `InvertibleBinaryOp.sliceHomeomorph`, `ContinuousBinaryOp.IsInvertible.isHomeomorph_slice`, `ContinuousBinaryOp.isInvertible_of_forall_isHomeomorph_slice`, `ContinuousBinaryOp.isInvertible_iff_forall_isHomeomorph_slice` |
| §2, Proposition 2, Theorem 6 (Eq. (10)), Corollaries 1–2 | `InvertibleGroup.lean` | `InvertibleBinaryOp.ofHomeomorphRangeContinuousMulEquiv`, `InvertibleBinaryOp.continuousMapHomeomorphMulEquiv`, `InvertibleBinaryOp.isTopologicalGroup_of_locallyConnected`, `InvertibleBinaryOp.natCard_eq_factorial_pow` |
| §3, Definition 2 (Eqs. (11)–(13)), Examples 2–3 (Eqs. (14)–(16)) | `BinaryActions.lean` | `BinaryAction`, `BinaryAction.conjMul`, `BinaryAction.affineGL` |
| §3, Propositions 3–4 (Eqs. (17)–(18)), slice equivalences | `BinaryActions.lean` | `BinaryAction.toInvertibleBinaryOpContinuousMonoidHom`, `BinaryAction.SliceSpace`, `BinaryAction.conjMulSliceEquivariantHomeomorph`, `BinaryAction.affineGLSliceEquivariantHomeomorph` |
| §3, Subset images $gA, KA, GA$, Theorem 7, Corollary 3 | `BinaryActions.lean` | `BinaryAction.elemImageSet`, `BinaryAction.setImageSet`, `BinaryAction.groupImageSet`, `BinaryAction.isOpen_and_isCompact_setImageSet`, `BinaryAction.isOpen_and_isCompact_groupImageSet` |
| §4, Definition 3, bi-equivalences, Theorem 8, Proposition 5 | `BinaryCategory.lean` | `BiEquivariantMap`, `BiEquivalence`, `BiEquivalence.symm`, `BinaryGTopCat`, `BinaryGTopCat.instCategory`, `BiEquivariantMap.toSliceEquivariantMap` |
| §4, Eq. (19), $\mathrm{Top} \subset G\text{-}\mathrm{Top} \subset G\text{-}\mathrm{Top}^2$, functor $G\text{-}\mathrm{Top}^2 \to G\text{-}\mathrm{Top}$ | `BinaryCategory.lean` | `BinaryAction.ofMulAction`, `GTopCat.fromTopCatFullyFaithful`, `GTopCat.toBinaryGTopCatFullyFaithful`, `BinaryGTopCat.diagProdFunctor` |
| §5, Definitions 4–6 (Eq. (20)), union span, Example 4, Theorem 9 | `InvariantSets.lean` | `BinaryAction.IsInvariant`, `BinaryAction.IsInvariant.inter`, `BinaryAction.groupImageSet_pair_affineGL`, `BinaryAction.orbit`, `BinaryAction.IsDistributive`, `BinaryAction.isDistributive_conjMul`, `BinaryAction.IsDistributive.isInvariant_diagSet` |
