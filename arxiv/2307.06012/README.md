# Formalization of `arXiv:2307.06012v1`: *Yu. M. Smirnov's General Equivariant Shape Theory*

* **Author**: P. S. Gevorgyan
* **Title**: *Yu. M. Smirnov's General Equivariant Shape Theory*
* **Reference**: *Topology and its Applications* 160:11 (2013), 1232–1236 ([arXiv:2307.06012v1](https://arxiv.org/abs/2307.06012))
* **Lean umbrella module**: `Papers.arxiv_2307_06012` ([`Papers/arxiv_2307_06012.lean`](Papers/arxiv_2307_06012/))

## Formalization Notes

The notes below record the statement and proof discrepancies identified while formalizing P. S. Gevorgyan, *Yu. M. Smirnov's General Equivariant Shape Theory*, *Topology and its Applications* 160:11 (2013), 1232–1236 (`arXiv:2307.06012v1`), together with machine-checked counterexamples and amended statements in [`Papers/arxiv_2307_06012/Errata.lean`](Papers/arxiv_2307_06012/Errata.lean).

### Item 1: Basepoint assumption in Eq. (3), Lemma 2, and Theorem 3

* **Compiled source location (`arXiv:2307.06012v1`)**: `main.tex`, Section 3, Eq. (3) (lines 264–273), Lemma 2 (lines 275–278), and Theorem 3 (lines 280–283).
* **Note**: Eq. (3) defines $\tilde{\pi}(g, \sum_{i=1}^n \lambda_i (x_i - x^0)) = \sum_{i=1}^n \lambda_i (g x_i - x^0)$ using an arbitrary point $x^0 \in X$, and Lemma 2 and Theorem 3 assert that $\tilde{\pi}$ is a linear $G$-action on $M(X)$ making $i(x) = x - x^0$ $G$-equivariant. When $x^0$ is not a $G$-fixed point, $\tilde{\pi}$ does not satisfy the associative action law $\tilde{\pi}(g_1 g_2, m) = \tilde{\pi}(g_1, \tilde{\pi}(g_2, m))$, and $i$ fails to be equivariant under the natural pushforward action $g \cdot m = \sum_i \lambda_i (g x_i - g x^0)$. (Moreover, `smirnovInverseSystem` in Section 4 applies Theorem 4 to metric quotients $X_\mu$ that generally have no $G$-fixed point at all, e.g., when $G$ acts freely on $X$ with $\mu > 0$.)
* **Counterexample (`Errata.lean`)**:
  * `Papers.arxiv_2307_06012.SmirnovErrata.tildePi_not_mul_smul_bool`: for the compact group $G = \mathbb{Z}/2\mathbb{Z}$ acting continuously by swap on the metric $G$-space $X = \mathrm{Bool}$ with basepoint $x^0 = \mathrm{false}$ and non-identity element $\sigma$, $\tilde{\pi}(\sigma, \tilde{\pi}(\sigma, \delta_{\mathrm{true}} - \delta_{\mathrm{false}})) = 0 \ne \delta_{\mathrm{true}} - \delta_{\mathrm{false}} = \tilde{\pi}(\sigma \cdot \sigma, \delta_{\mathrm{true}} - \delta_{\mathrm{false}})$.
  * `Papers.arxiv_2307_06012.SmirnovErrata.diracSub_not_equivariant_bool`: $i(\sigma \cdot \mathrm{false}) = \delta_{\mathrm{true}} - \delta_{\mathrm{false}} \ne 0 = \sigma \cdot i(\mathrm{false})$.
* **Amended statements**:
  * `Papers.arxiv_2307_06012.SmirnovErrata.tildePi_and_diracSub_repaired_of_fixed` (`tildePi_eq_smul_of_fixed`, `diracSubEquivariantMap` in `PaperLib/Topology/EquivariantRetract/ArensEells.lean`): under the exact additional hypothesis $x^0 \in X^G$, $\tilde{\pi}(g, m) = g \cdot m$ is a linear isometric action and $i(x) = \delta_x - \delta_{x^0}$ is a closed isometric equivariant embedding.
  * `Papers.arxiv_2307_06012.SmirnovErrata.arensEells_repaired_pointed` (`FixedBasepoint.orbitMetricSpace` in `PaperLib/Topology/EquivariantRetract/RightShift.lean`): for an arbitrary metrizable $G$-space $X$ (compact $G$), adjoining a formal $G$-fixed basepoint $\theta$ via the orbital height function $1 + \sup_{g \in G} d(x, g x_1)$ produces a closed isometric equivariant embedding $X \hookrightarrow X^+ \hookrightarrow M(X^+)$.

### Item 2: Lipschitz hypothesis for continuity in Eq. (4) and Lemma 3

* **Compiled source location (`arXiv:2307.06012v1`)**: `main.tex`, Section 3, Eq. (4) and surrounding text (lines 297–310) and Lemma 3 (lines 313–316).
* **Note**: For an arbitrary continuous equivariant map $f : X \to Y$ between invariantly metric $G$-spaces with fixed points $f(x^0) = y^0$, the text states in lines 308–309 that the linear map $\bar{f}(\sum_i \lambda_i (x_i - x^0)) = \sum_i \lambda_i (f(x_i) - y^0)$ defined by Eq. (4) is continuous with respect to the Arens–Eells norms on $M(X)$ and $M(Y)$. In fact, $\bar{f}$ is bounded (continuous) with respect to the Arens–Eells norms if and only if $f$ is globally Lipschitz; an arbitrary continuous (even uniformly continuous on compact spaces) equivariant map need not admit a continuous linear extension $\bar{f} : M(X) \to M(Y)$. (While a nonlinear continuous extension always exists since $M(Y)$ is convex/normed AE, Lemma 3 is invoked immediately after in Section 4 lines 371–374 via linearity/functoriality $\bar{p}_{\mu\mu'}\bar{p}_{\mu'\mu''} = \bar{p}_{\mu\mu''}$.)
* **Counterexample (`Errata.lean`)**:
  * `Papers.arxiv_2307_06012.SmirnovErrata.not_continuous_mapLinear_sqrtIcc`: taking $G = 1$, $X = Y = [0, 1]$, $x^0 = y^0 = 0$, and $f(x) = \sqrt{x}$ gives $m_n = (n + 1)(\delta_{1/(n+1)^2} - \delta_0) \to 0$ with $\|m_n\| = 1/(n+1) \to 0$, whereas $\|\bar{f}(m_n)\| = 1$ for every $n$.
* **Formalized statement**:
  * `Papers.arxiv_2307_06012.SmirnovErrata.continuous_mapLinear_of_lipschitz` (`ZeroMassSignedMeasure.mapCLM` in `PaperLib/Topology/EquivariantRetract/ArensEells.lean`): if $f$ is $K$-Lipschitz equivariant, then $\bar{f}$ extends to a continuous linear equivariant operator of norm $\le K$. Because the natural pseudometric quotient maps $p_{\mu\mu'} : X_{\mu'} \to X_\mu$ ($\mu \le \mu'$) are $1$-Lipschitz (Proposition 2, `lipschitzWith_transitionFun`), the functorial extension in Section 4 holds unconditionally on the envelopes.

### Item 3: Normed $G$-AE envelopes $C(G, M(X_\mu^+))$ vs. $M(X_\mu)$ in Section 4 (lines 369–395)

* **Compiled source location (`arXiv:2307.06012v1`)**: `main.tex`, Section 4, lines 369–395 and Theorem 5 proof (lines 415–421).
* **Note**: Section 4 embeds each metric quotient $X_\mu$ directly into $M(X_\mu)$ (via Theorem 4) and takes open invariant neighborhoods $U \subseteq M(X_\mu)$ as the objects $X_\lambda = U$ of the inverse system in $\mathrm{H}\text{-}G\text{-}\mathrm{ANR}$, invoking $G$-AE/$G$-ANR extension into $M(X_\mu)$ at line 416. However, for non-discrete compact groups $G$, a normed linear $G$-space (such as $M(X)$ or $M(X^+)$) need not be a $G$-AE or $G$-ANR space—even when $X$ already has a $G$-fixed point—because finite linear combinations of Dirac masses cannot preserve continuity under non-discrete orbit stabilization. By Antonian–Mardešić and Smirnov, the universal normed $G$-AE space hosting any metrizable $G$-space is the right-shift mapping space $C(G, M(X_\mu^+))$ (equipped with the supremum norm and action $(h \cdot \varphi)(g) = \varphi(g h)$), whose open $G$-invariant neighborhoods are genuine $G$-ANR spaces.
* **Counterexample (`Errata.lean`)**:
  * `Papers.arxiv_2307_06012.SmirnovErrata.eq_zero_of_cantorCylinder_fixed` and `Papers.arxiv_2307_06012.SmirnovErrata.not_isEquivariantANR_open_subset_arensEells_cantor`: let $G = \prod_{n \in \mathbb{N}} \mathbb{Z}/2\mathbb{Z}$ be the compact profinite Cantor group, and take the pointed space $X = G^+$ (which has a $G$-fixed basepoint and continuous $G$-invariant metric extending $G$). Any $m \in M(G^+)$ stabilized by a cylinder subgroup $H_n = \{g \in G \mid \forall k < n,\, g_k = 1\}$ has support invariant under $H_n$; since $H_n$ acts with infinite orbits on $G$ and $\mathrm{supp}(m)$ is finite, $m = 0$. Mapping the closed invariant copy of $G$ in $\mathbb{R} \times \mathbb{R}^{\mathbb{N}}$ via $g \mapsto \delta_{\mathrm{of}(g)} - \delta_{\mathrm{base}}$ and testing against the $H_N$-fixed sequence $p_N = (1/(N+1), \mathbf{1}_{<N}) \to (0, \mathbf{1})$ shows that **no** open $G$-invariant neighborhood $U \subseteq M(G^+)$ containing $i(G)$ is a $G$-ANR.
* **Formalized statement**:
  * `PseudometricQuotient.lean` and `SmirnovShape.lean` define each stage envelope as $E_\mu(X) = C(G, M(X_\mu^+))$ (`ContinuousInvariantPseudometric.Envelope`), using one global basepoint anchor across $X$ so transitions $\bar{p}_{\mu\mu'} : E_{\mu'}(X) \to E_\mu(X)$ commute on the nose, and proving `isEquivariantANR_smirnovStage` unconditionally for every compact topological group $G$.

### Item 4: Proof-step discrepancy in Theorem 5 (lines 427–433) on Morita's condition $3^\circ$

* **Compiled source location (`arXiv:2307.06012v1`)**: `main.tex`, Section 4, proof of Theorem 5, lines 427–433.
* **Discrepancy (in the proof step; Theorem 5 itself remains true)**: In verifying Morita's condition $3^\circ$ from `h₀ ∘ p_λ ≃_G h₁ ∘ p_λ` (with $\lambda = (\mu, U)$), lines 427–433 deduce directly that `h₀|_{X_μ}` and `h₁|_{X_μ}` are $G$-equivariantly homotopic and therefore equalize at $\lambda' = (\mu, V)$ for the *same* pseudometric $\mu$. In fact, a $G$-homotopy $F : I \times X \to Q$ between $h_0 \circ p_\lambda$ and $h_1 \circ p_\lambda$ need not factor through $X_\mu$ (even when $U$ is replaced by $C(G, M(X_\mu^+))$), and no open invariant neighborhood $V$ at the same $\mu$ need equalize $h_0$ and $h_1$.
* **Counterexample (`Errata.lean`)**:
  * `Papers.arxiv_2307_06012.SmirnovErrata.equivariantHomotopic_const_pm_one_zmod2_circleConj` and `Papers.arxiv_2307_06012.SmirnovErrata.not_equalized_same_zero_pseudometric_circleConj`: let $G = \mathbb{Z}/2\mathbb{Z}$ act freely on $X = G$, take $\lambda_0 = (0, \top)$ ($\mu = 0$), and take the $G$-ANR $Q = S^1$ with complex conjugation ($\sigma \cdot z = z^{-1}$, so $Q^G = \{\pm 1\}$ is discrete). The constant maps $h_0 \equiv +1$ and $h_1 \equiv -1$ satisfy $h_0 \circ p_{\lambda_0} \simeq_G h_1 \circ p_{\lambda_0}$ via $F(t, 1) = e^{i\pi t}$, $F(t, \sigma) = e^{-i\pi t}$, yet $j_0([1]_0)$ is $G$-fixed in every neighborhood $V \subseteq E_0(G)$, forcing any $G$-homotopy on $V$ to send $(t, j_0([1]_0))$ into $Q^G = \{\pm 1\}$, which is impossible.
* **Amended proof (`SmirnovShape.lean`)**: Defining $\mu_F(x, y) = \sup_{t \in I} d_Q(F(t, x), F(t, y))$ via the $G$-invariant supremum metric on $C(I, Q)$ and enlarging the pseudometric to $\mu' = \mu \sqcup \mu_F$ causes $F$ to descend to an equivariant homotopy on $X_{\mu'}$ inside $U_0 = \bar{p}_{\mu\mu'}^{-1}(U)$, after which Theorem 1 yields an open $G$-invariant neighborhood $V \subseteq U_0$ equalizing $h_0$ and $h_1$ at $\lambda' = (\mu', V) \ge \lambda$. Thus `Papers.arxiv_2307_06012.isAssociatedInverseSystem_smirnov` holds unconditionally with the exact statement of Theorem 5.

## Source & Attribution

- **Title**: *Yu. M. Smirnov's General Equivariant Shape Theory*
- **Author(s)**: Pavel S. Gevorgyan
- **Copyright**: Copyright © 2023 Pavel S. Gevorgyan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.06012 (`arXiv:2307.06012v1`); DOI: https://doi.org/10.1016/j.topol.2013.04.015; *Topology and its Applications*, 160:11 (2013), 1232–1236
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, lemmas, and theorems in Sections 2–5 of the compiled LaTeX source (`main.tex`, `arXiv:2307.06012v1`) are formalized in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)—zero `sorry`s and zero extra axioms.

Every paper theorem is proved on canonical topological, metric, normed, and categorical carriers:

* Arbitrary compact topological groups acting continuously on arbitrary topological $G$-spaces (`MulAction.TopGSpace`, `CategoryTheory.EquivariantHomotopyCat`), including non-discrete compact Lie and profinite groups (`Circle`, `ℕ → Multiplicative (ZMod 2)`).
* Metrizable $G$-spaces equipped with compact-group supremum invariant metrics (`MulAction.supDistMetricSpace`), Kantorovich–Rubinstein / Arens–Eells normed spaces (`OptimalTransport.ZeroMassSignedMeasure`), adjoined $G$-fixed basepoints (`TopologicalSpace.FixedBasepoint`), and right-shift normed $G$-AE spaces (`MulAction.RightShiftSpace`).
* Full mathematical repairs and concrete counterexamples for four compiled-source discrepancies documented in `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2307_06012/Errata.lean), notably replacing $M(X_\mu)$ by the right-shift normed $G$-AE envelope $E_\mu(X) = C(G, M(X_\mu^+))$ in Section 4 so that Smirnov's main inverse-system theorem (Theorem 5) and dense-subcategory theorem (Theorem 6) hold unconditionally for all compact topological groups.

## Source-to-Module Map

| Paper section / result | Source location | Lean module | Main declarations |
|:--- |:--- |:--- |:--- |
| Section 2: $G$-spaces, equivariant maps & homotopies, $G$-ANR/$G$-AR/$G$-ANE/$G$-AE, $\mathrm{H}\text{-}G\text{-}\mathrm{TOP}$, $\mathrm{H}\text{-}G\text{-}\mathrm{ANR}$, Morita associated systems (Definition 1) | Lines 70–185 | [`PaperLib/Topology/EquivariantRetract/Defs.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/FixedPoint/EquivariantRetract/Defs.lean) | `MulAction.TopGSpace`, `TopologicalSpace.IsEquivariantANR`, `IsEquivariantANE`, `CategoryTheory.EquivariantHomotopyCat`, `EquivariantANRCat`, `IsAssociatedInverseSystem`, `ObjectProperty.IsDenseSubcategory` |
| Section 2: Antonian–Mardešić characterization ($G$-ANR $\iff$ $G$-ANE, $G$-AR $\iff$ $G$-AE) and Theorem 1 homotopy extension | Lines 132–163 | [`PaperLib/Topology/EquivariantRetract/Extension.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/FixedPoint/EquivariantRetract/Extension.lean) | `TopologicalSpace.isEquivariantANR_iff_isEquivariantANE`, `isEquivariantAR_iff_isEquivariantAE`, `IsEquivariantANR.exists_equivariantHomotopy_restrict`, `isEquivariantANR_rightShiftSpace_open` |
| Section 3: Arens–Eells space $M(X)$, Hamel basis $B_{x_0}$ (Lemma 1), projective norm (Eq. (1)), closed isometric embedding (Eq. (2), Theorem 2), linear pushforward action & Lipschitz functoriality (Lemma 2, Theorem 3, Lemma 3) | Lines 191–316 | [`PaperLib/Topology/EquivariantRetract/ArensEells.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/FixedPoint/EquivariantRetract/ArensEells.lean) | `OptimalTransport.ZeroMassSignedMeasure.pointBasis`, `arensEellsNorm_eq_norm`, `isClosedEmbedding_diracSub`, `tildePi_eq_smul_of_fixed`, `mapCLM` |
| Section 3: Adjoined $G$-fixed basepoint $X^+$, equivariant Arens–Eells theorem (Theorem 4), and right-shift normed $G$-AE space $C(G, M(X^+))$ | Lines 259–295 | [`PaperLib/Topology/EquivariantRetract/RightShift.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/FixedPoint/EquivariantRetract/RightShift.lean) | `TopologicalSpace.FixedBasepoint`, `FixedBasepoint.orbitMetricSpace`, `MulAction.RightShiftSpace`, `RightShiftSpace.embed`, `RightShiftSpace.mapCLM_embed` |
| Section 4: Continuous invariant pseudometrics $P(X)$, quotient $G$-spaces $X_\mu$ (Prop. 1), natural transitions $p_{\mu\mu'}$ (Prop. 2), and normed inverse system $\{E_\mu(X), \bar{p}_{\mu\mu'}\}$ | Lines 318–376 | [`PseudometricQuotient.lean`](Papers/arxiv_2307_06012/PseudometricQuotient.lean) | `Papers.arxiv_2307_06012.ContinuousInvariantPseudometric`, `MetricQuotient`, `quotientMap`, `transitionMap`, `Envelope`, `embedEquivariantMap`, `envelopeTransition` |
| Section 4–5: Index poset $\Lambda(G, X)$, Smirnov's inverse system, Main Theorem (Theorem 5), density of $\mathrm{H}\text{-}G\text{-}\mathrm{ANR}$ (Theorem 6), and `Circle` non-vacuity witness | Lines 377–456 | [`SmirnovShape.lean`](Papers/arxiv_2307_06012/SmirnovShape.lean) | `Papers.arxiv_2307_06012.SmirnovIndex`, `smirnovInverseSystem`, `smirnovProj`, `isAssociatedInverseSystem_smirnov`, `isDenseSubcategory_equivariantANR`, `CircleWitness.smirnov_circle_witness` |
| Formalization notes: formal counterexamples and amended formulations | Eq. (3), Lemma 2, Theorem 3, Eq. (4), Lemma 3, Sec. 4 | [`Errata.lean`](Papers/arxiv_2307_06012/Errata.lean) | `Papers.arxiv_2307_06012.SmirnovErrata.tildePi_not_mul_smul_bool`, `not_continuous_mapLinear_sqrtIcc`, `not_isEquivariantANR_open_subset_arensEells_cantor`, `not_equalized_same_zero_pseudometric_circleConj` |

## Verification

* `lake build`
* `lake exe runLinter --no-build PaperLib.Topology.EquivariantRetract.Defs PaperLib.Topology.EquivariantRetract.ArensEells PaperLib.Topology.EquivariantRetract.RightShift PaperLib.Topology.EquivariantRetract.Extension`
* `lake exe axioms --module Papers.arxiv_2307_06012`
* `lake exe module-system Papers.arxiv_2307_06012 PaperLib.Topology.EquivariantRetract.Defs PaperLib.Topology.EquivariantRetract.ArensEells PaperLib.Topology.EquivariantRetract.RightShift PaperLib.Topology.EquivariantRetract.Extension`
