# Topological Groups in Proximity and Descriptive Proximity Spaces (`arXiv:2309.00634`)

Formalization in Lean 4 of Melih İs, *"Topological Group Construction In Proximity And Descriptive Proximity Spaces"* (`arXiv:2309.00634`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies and formalization clarifications identified in the compiled LaTeX source (`11.tex`, `arXiv:2309.00634`) during Lean 4 formalization, together with compiling counterexamples and amended statements in `Papers/arxiv-2309.00634/`.

---

### 1. Example 3.3 (`11.tex:193–203`): Finite-Order Relation Fails Proximity Axioms L3 and L4

- **Source statement**: For an abelian group $G_2$, Example 3.3 defines $B_1\,\delta\,B_2$ if and only if $B_1^{-1}\cdot B_2$ has finite order $n$ in $G_2$ (meaning the $n$-fold subset product $(B_1^{-1}B_2)\cdots(B_1^{-1}B_2)$ equals $\{e_{G_2}\}$), and asserts that $(G_2, \delta, \cdot)$ is a proximal group.
- **Note**: Whenever $|G_2| \ge 2$, the relation $\delta$ violates both proximity axiom **L3** ($B_1 \cap B_2 \neq \emptyset \implies B_1\,\delta\,B_2$) and union additivity **L4** ($B_1\,\delta\,(B_2 \cup B_3) \iff B_1\,\delta\,B_2 \lor B_1\,\delta\,B_3$). Indeed, $(S)^n = \{e_{G_2}\}$ forces $S$ to be a singleton. For $G_2 = \mathbb{Z}/2\mathbb{Z}$, $B_1 = \{0, 1\}$, and $B_2 = \{0\}$, we have $B_1 \cap B_2 = \{0\} \neq \emptyset$, $\{0\}\,\delta\,\{0\}$, and $\{1\}\,\delta\,\{0\}$, yet $(-B_1 + B_2) = \{0, 1\}$ has $n$-fold sum $\{0, 1\} \neq \{0\}$ for every $n \ge 1$.
- **Lean formalization**: `Papers.«arxiv-2309.00634».example3_3_fails_L3_and_L4` in [`ProximalGroups.lean`](Papers/arxiv_2309_00634/ProximalGroups.lean).

---

### 2. Proposition 3.13(ii) (`11.tex:316, 328`): Non-Subgroup Witness for the Second Isomorphism Theorem

- **Source statement**: To show that the Second Isomorphism Theorem fails for proximal groups, the proof considers $G_1 = (\mathbb{R}, \delta, +)$ with Euclidean metric-gap proximity, $H_1 = \{2s \mid s \in \mathbb{Q}^c\}$, and $N_1 = \mathbb{Z}$, asserting that $H_1$ is a subgroup of $\mathbb{R}$ and that $d(B_1, B_2) > 0$ for all subsets of $H_1$ so $H_1$ carries the discrete proximity.
- **Note**: The set $H_1 = \{2s \mid s \notin \mathbb{Q}\}$ is not an additive subgroup of $\mathbb{R}$ (for example, $0 \notin H_1$ and $2\sqrt{2} + (-2\sqrt{2}) = 0 \notin H_1$), nor is it uniformly discrete in $\mathbb{R}$.
- **Repair & Lean formalization**: Replacing $H_1$ with the genuine cyclic subgroup $H_1 = \mathbb{Z}\sqrt{2} = \{k\sqrt{2} \mid k \in \mathbb{Z}\}$ restores the author's argument completely: $H_1 \cap \mathbb{Z} = \{0\}$, distinct points of $H_1$ are at Euclidean distance at least $\sqrt{2} > 0$ (so $H_1$ carries the discrete subspace proximity), and $H_1 + \mathbb{Z}$ is dense in $\mathbb{R}$ (so $(H_1 + \mathbb{Z})/\mathbb{Z}$ does not carry the discrete quotient proximity). Formalized in `Papers.«arxiv-2309.00634».proposition3_13_ii_literal_set_not_subgroup` and `Papers.«arxiv-2309.00634».proposition3_13_ii_second_iso_fails` in [`ProximalGroups.lean`](Papers/arxiv_2309_00634/ProximalGroups.lean).

---

### 3. Theorem 3.14 (`11.tex:335–341`): Singleton vs. Arbitrary Subset Quantification

- **Source statement**: Theorem 3.14 states that a proximal group $(G_1, \delta, \cdot)$ admits a Hausdorff topological group if and only if $\{e_{G_1}\}\,\delta\,B_1 \implies B_1 = \{e_{G_1}\}$ for all $B_1 \subseteq G_1$.
- **Note**: For any non-trivial group $G_1$ (such as $\mathbb{Z}/2\mathbb{Z}$ with the discrete proximity), taking $B_1 = G_1$ gives $\{e_{G_1}\} \cap B_1 = \{e_{G_1}\} \neq \emptyset$, so $\{e_{G_1}\}\,\delta\,B_1$ holds even though $B_1 \neq \{e_{G_1}\}$ and $(G_1, \tau(\delta))$ is discrete (hence Hausdorff). The equivalence holds when quantified over singletons $\{y\}$ (equivalently, $\mathrm{cl}_\delta(\{e_{G_1}\}) = \{e_{G_1}\}$).
- **Repair & Lean formalization**: `Papers.«arxiv-2309.00634».theorem3_14_arbitrary_subset_counterexample` exhibits the failure on $\mathbb{Z}/2\mathbb{Z}$ for $B_1 = \mathrm{Set.univ}$, while `Papers.«arxiv-2309.00634».theorem3_14_t2_iff` and `Papers.«arxiv-2309.00634».theorem3_14_t0_t1_t2_iff` establish the exact singleton equivalence `@T2Space G δ.toTopologicalSpace ↔ ∀ y : G, δ.Rel {1} {y} → y = 1`.

---

### 4. Example 4.2 (`11.tex:361–374`, Figure 1): Path Concatenation on the Three-Box Space Is Partial and Non-Associative

- **Source statement**: Example 4.2 defines path concatenation $\gamma_1 \ast \gamma_2$ on paths $[0, 1] \to X$ in the three-box space $X = \{A, B, C\}$ when $\gamma_1(1) = \gamma_2(0)$ and concludes that $(G, \delta_\Phi, \circ)$ forms a descriptive proximal group.
- **Note**: Path concatenation $\gamma_1 \ast \gamma_2$ is only partially defined on continuous paths (requiring endpoint matching $\gamma_1(1) = \gamma_2(0)$ for continuity at $s = 1/2$) and is not associative under strict equality of functions $[0, 1] \to X$, so it does not define a literal group structure on paths before passing to homotopy classes.
- **Lean formalization**: `Papers.«arxiv-2309.00634».example4_2_concat_not_group` formalizes both the endpoint-mismatch discontinuity and non-associativity on $\mathbb{R} \to \mathrm{Box}$, while `Papers.«arxiv-2309.00634».example4_2_blue_green_descriptively_near` and `Papers.«arxiv-2309.00634».example4_2_concat_respects_probe` formalize the valid box-order descriptive proximity and concatenation invariance.

---

### 5. Example 4.5 (`11.tex:396–429`): Failure of Descriptive Proximal Group Axioms on $(\mathbb{R}, \delta_\Phi, +)$

- **Source statement**: Example 4.5 equips $(\mathbb{R}, +)$ with the probe pair $\Phi = (\phi_1, \phi_2)$ given by $\phi_1(y) = \mathrm{trunc}(y)$ and $\phi_2(y) = y$ for $y \notin \mathbb{Z}$, $\phi_2(y) = y + 0.3$ for $y \in \mathbb{Z}$, and claims that $(\mathbb{R}, \delta_\Phi, +)$ is a descriptive proximal group.
- **Note**: Take $B_1 = B_2 = \{0\}$ and $C_1 = C_2 = \{0.3\}$. Since $\Phi(0) = (0, 0.3) = \Phi(0.3)$, we have $B_1\,\delta_\Phi\,C_1$ and $B_2\,\delta_\Phi\,C_2$. However:
  1. $B_1 + B_2 = \{0\}$ has feature vector $(0, 0.3)$ whereas $C_1 + C_2 = \{0.6\}$ has feature vector $(0, 0.6)$, so $(B_1 + B_2)\,\underline{\delta_\Phi}\,(C_1 + C_2)$ (addition fails `dpcont`);
  2. $-B_1 = \{0\}$ has feature vector $(0, 0.3)$ whereas $-C_1 = \{-0.3\}$ has feature vector $(0, -0.3)$, so $(-B_1)\,\underline{\delta_\Phi}\,(-C_1)$ (negation fails `dpcont`).
- **Lean formalization**: `Papers.«arxiv-2309.00634».example4_5_not_descriptive_proximal_group` in [`DescriptiveProximalGroups.lean`](Papers/arxiv_2309_00634/DescriptiveProximalGroups.lean).

---

### 6. Lemma 3.5, Theorem 3.6, Corollary 3.7, and Theorem 3.12 (`11.tex:220–305`): Nonempty Restriction on `HasInvertibleSubset` and Underlying Degeneracy

- **Source statement**: Lemma 3.5, Theorem 3.6, Corollary 3.7, and Theorem 3.12 assume that $G_1$ (and $G_2$ in Theorem 3.12) has the invertible subset property ($B \cdot B^{-1} = \{e_G\}$ and $B^{-1} \cdot B = \{e_G\}$) with respect to "any subset" of $G$. Theorem 3.6 also assumes $\zeta$ is transitive ($B_1\,\zeta\,B_2 \land B_2\,\zeta\,B_3 \implies B_1\,\zeta\,B_3$), and Corollary 3.7 assumes $B_1\,\zeta\,B_2 \implies \forall x \in B_1,\; \{x\}\,\zeta\,B_2$.
- **Note**:
  1. For the empty set $B = \emptyset$, $\emptyset \cdot \emptyset^{-1} = \emptyset \neq \{e_G\}$, so the hypothesis is restricted in Lean to nonempty subsets (`B.Nonempty`).
  2. Even when restricted to nonempty subsets, `∀ B : Set G, B.Nonempty → HasInvertibleSubset B` forces `Subsingleton G` (for any $x, y \in G$, applying the property to $\{x, y\}$ gives $x y^{-1} \in \{1\}$, so $x = y$).
  3. Moreover, the transitivity hypothesis `htrans` in Theorem 3.6 and the pointwise nearness hypothesis `hpt` in Corollary 3.7 each force $\zeta$ to relate all nonempty subsets of $G$ (i.e., $\zeta$ is indiscrete on nonempty sets).
- **Lean formalization**: `lemma3_5_inv_pcont`, `theorem3_6_transitive_proximalGroup`, `corollary3_7_lodato_proximalGroup`, and `theorem3_12_hom_of_rel_one` in [`ProximalGroups.lean`](Papers/arxiv_2309_00634/ProximalGroups.lean).

## Source & Attribution

- **Title**: *Topological Group Construction In Proximity And Descriptive Proximity Spaces*
- **Author(s)**: Melih İs
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2309.00634 (`arXiv:2309.00634`); arXiv math.GN (2023)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all compiled definitions, lemmas, propositions, theorems, corollaries, examples, and remarks from `11.tex` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without extra axioms or `sorry`s.

- **Reusable library foundations (`PaperLib.Topology.Proximity`)**:
  - [`PaperLib/Topology/Proximity/Descriptive.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/Proximity/Descriptive.lean): feature-induced descriptive Čech and Efremovič proximities (`CechProximity.ofFeature`, `EfremovicProximity.ofFeature`), descriptive intersection (`CechProximity.descriptiveInter`), Lodato transitivity, descriptive proximal continuity, subspace and product characterizations, and proximity relations on function families.
  - [`PaperLib/Topology/Proximity/Group.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/Proximity/Group.lean): proximal groups (`CechProximity.IsProximalGroup` and additive `CechProximity.IsAddProximalGroup`), left/right translation and inversion proximal equivalences, subgroup and binary product closure, discrete and compact Hausdorff topological group instances, induced topological group structure (`IsProximalGroup.isTopologicalGroup`), Hausdorff separation criteria (`IsProximalGroup.t2Space_iff_rel_singleton_one`), and quotient proximities with the Third Isomorphism Theorem (`IsProximalGroup.quotientQuotientProximalEquiv`).
- **Paper formalization (`Papers.«arxiv-2309.00634»`)**:
  - [`Papers/arxiv-2309.00634.lean`](Papers/arxiv_2309_00634/): root module exporting the three paper submodules.
  - [`Papers/arxiv-2309.00634/Preliminaries.lean`](Papers/arxiv_2309_00634/Preliminaries.lean): Section 2 (`11.tex:92–164`) — Lodato, Čech, and Efremovič proximities (`IsLodatoProximity`, `efremovic_isLodatoProximity`), discrete proximity, induced closure and topology, proximal continuity and proximal isomorphisms, product and subspace proximities, group isomorphism theorems (`firstIsomorphismTheorem`, `secondIsomorphismTheorem`, `thirdIsomorphismTheorem`), and descriptive proximity spaces (`IsDescriptiveLodatoProximity`, `descriptiveProximity_isDescriptiveLodato`, `IsDpcont`, `descriptiveMapSpaceRel`).
  - [`Papers/arxiv-2309.00634/ProximalGroups.lean`](Papers/arxiv_2309_00634/ProximalGroups.lean): Section 3 (`11.tex:165–344`) — proximal groups (`IsProximalGroup` and rectangle-product `IsRectProximalGroup`), discrete examples on `ℝˣ` and `ℝ`, left/right translation equivalences (`leftMulProximalEquiv`, `rightMulProximalEquiv`), invertible subset criteria (`lemma3_5_inv_pcont`, `theorem3_6_transitive_proximalGroup`, `corollary3_7_lodato_proximalGroup`), proximal subgroups (`proposition3_8_subgroup`, `posUnitsReal_subgroup_isRectProximalGroup`), binary products (`proposition3_9_prod`), homomorphisms and antipodal isomorphism (`antipodalProximalGroupEquiv`, `theorem3_12_hom_of_rel_one`), failure of the First and Second Isomorphism Theorems (`proposition3_13_i_first_iso_fails`, `proposition3_13_ii_second_iso_fails`), validity of the Third Isomorphism Theorem (`proposition3_13_iii_third_iso`), and the Hausdorff separation theorem (`theorem3_14_t2_iff`, `theorem3_14_t0_t1_t2_iff`).
  - [`Papers/arxiv-2309.00634/DescriptiveProximalGroups.lean`](Papers/arxiv_2309_00634/DescriptiveProximalGroups.lean): Section 4 (`11.tex:345–450`) — descriptive proximal groups (`IsDescriptiveProximalGroup`, `IsRectDescriptiveProximalGroup`), the three-box path example (`example4_2_blue_green_descriptively_near`, `example4_2_concat_respects_probe`), translation descriptive proximal isomorphisms (`descriptiveLeftMulEquiv`, `descriptiveRightMulEquiv`), descriptive proximal subgroups (`remark4_4_subgroup`), binary products (`prod_isDescriptiveProximalGroup`), morphisms (`IsDescriptiveProximalGroupHom`, `DescriptiveProximalGroupEquiv`), and projection examples (`example4_7_fst_hom_and_not_iso`).
