# On The Lattice of Group Topologies (`arXiv:2310.08269`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dekui Peng, *On The Lattice of Group Topologies* (`arXiv:2310.08269`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Notes on statement and proof discrepancies observed while formalizing Dekui Peng, *On The Lattice of Group Topologies* (`arXiv:2310.08269`, submitted `2025-09-11`, `lattice.tex`).

### 1. Power map in the proof of Theorem 1.1 (`lattice.tex`, Section 2, line 310)

- **Source location**: `lattice.tex`, Section 2, proof of Theorem 1.1, line 310 (`arXiv:2310.08269`).
- **Note**: For $G = H \times F$ with $H = \bigoplus_\omega \mathbb{Z}(p)$ and $F$ a finite non-abelian nilpotent group of order $n$ coprime to $p$, the proof refers to $\varphi : G \to G$ defined by $\varphi(g) = g^p$ as a *"continuous homomorphism"*. When $F$ is non-abelian, $g \mapsto g^p$ need not preserve group multiplication.
- **Counterexample in Lean**: In `Papers/arxiv-2310.08269/ModularNilpotent.lean`, `Papers.arxiv_2310_08269.GroupTopologyLattice.ModularNilpotentWitness` instantiates $G = (\bigoplus_\omega \mathbb{Z}(3)) \times D_4$ ($p = 3$, $|D_4| = 8$, $\gcd(3, 8) = 1$), and `GroupTopologyLattice.ModularNilpotentWitness.exists_mul_pow_three_ne` proves
  $$\exists g_1, g_2 \in G, \quad (g_1 g_2)^3 \ne g_1^3 g_2^3.$$
- **Resolution**: Only continuity of $g \mapsto g^p$ as a map (`continuous_pow`) is used in the argument: for $N = \overline{\{e\}} = N_1 \times N_2$, the preimage $\varphi^{-1}(N) = H \times N_2$ is directly a subgroup of finite index $[G : H \times N_2] = [F : N_2]$ and is closed as the continuous preimage of the closed set $N$, hence open. This is formalized in `GroupTopologyLattice.prod_comapHom_inl_inr_eq_of_coprime`.

### 2. Character inequality in Remark 3.5 (`lattice.tex`, Section 3, line 717)

- **Source location**: `lattice.tex`, Section 3, Remark 3.5 following the proof of Theorem 1.3, lines 716–726 (`arXiv:2310.08269`).
- **Note**: Line 717 states that if $\chi(G, \tau) \le \mathfrak{p}$, then $(G, \tau)$ admits a neighborhood base $\mathcal{F}$ at $0$ of cardinality $< \mathfrak{p}$, and concludes $\chi(G, \tau) > \mathfrak{p}$ at line 720. Because $\chi(G, \tau)$ is the smallest cardinality of a neighborhood base at $0$, a neighborhood base of cardinality $< \mathfrak{p}$ exists when $\chi(G, \tau) < \mathfrak{p}$ (rather than $\chi(G, \tau) \le \mathfrak{p}$), yielding $\mathfrak{p} \le \chi(G, \tau)$ (matching line 726, $\chi(G, \tau_k) \ge \mathfrak{p}$).
- **Resolution**: In `Papers/arxiv-2310.08269/PropertyPk.lean`, `Papers.arxiv_2310_08269.AddGroupTopologyLattice.pseudoIntersectionNumber_le_spaceCharacter_of_isKMaximal_one` proves the sharp bound $\mathfrak{p} \le \chi(G, \tau)$ unconditionally for every maximal Hausdorff group topology $\tau$ on a countably infinite abelian group $G$ under standard Lean axioms.

### 3. Non-minimality hypothesis in Lemma 3.2 (`lattice.tex`, Section 3, line 667)

- **Source location**: `lattice.tex`, Section 3, Lemma 3.2, lines 666–681 (`arXiv:2310.08269`).
- **Note**: The equivalence $P_{k+1} \iff P_k \land (\forall \tau \in \mathcal{A}_k(G),\, \text{Property Q}(\tau))$ implicitly assumes that no $\tau \in \mathcal{A}_k(G)$ is a minimal Hausdorff group topology, so that $\{\tau' \in \mathcal{L}_G : \tau' < \tau\}$ is nonempty when applying Property Q to the empty chain $\mathcal{C} = \emptyset$. On finite groups, $P_1$ holds vacuously while the discrete topology $\tau_d \in \mathcal{A}_0(G)$ has no strictly coarser Hausdorff topology.
- **Resolution**: In `Papers/arxiv-2310.08269/KMaximal.lean`, `AddGroup.hasPropertyP_succ_iff` makes the non-minimality hypothesis `h_not_min` explicit, and `AddGroup.hasPropertyP_one_iff` discharges it unconditionally at $k = 0$ for every infinite abelian group (via the Bohr topology). Similarly, `AddGroup.hasPropertyP_two_iff` in `Papers/arxiv-2310.08269/PropertyPk.lean` discharges it at $k = 1$ for every countably infinite abelian group.

## Source & Attribution

- **Title**: *On The Lattice of Group Topologies*
- **Author(s)**: Dekui Peng
- **Copyright**: Copyright © 2023 Dekui Peng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.08269 (`arXiv:2310.08269v2`, submitted `2025-09-11`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All formalizable definitions, lemmas, propositions, theorems, corollaries, and remarks in Sections 1–3 of `lattice.tex` are formalized. Section 4 (*Questions and Comments*) poses open questions on solvable groups and the Prodanov lattice and is outside the scope of proved results; statement and proof-step discrepancies in Section 2 (Theorem 1.1) and Section 3 (Lemma 3.2 and Remark 3.5 on $\mathfrak{p}$) are documented in `## Formalization Notes`.
- **Generalizations & standing conventions**: Lemma 2.6 is proved for all groups $G$ (not only infinite groups), and the inductive equivalence in Lemma 3.2 makes explicit the non-minimality hypothesis needed for empty chains (discharged unconditionally at $k = 0$ for all infinite abelian groups in `AddGroup.hasPropertyP_one_iff`).

## Module Map

| Source section / item | Lean module | Key declarations (`Papers.arxiv_2310_08269.*`) |
|:--- |:--- |:--- |
| §1 (Theorem 1.4, Lemma 1.5, Fact 1.6, Proposition 1.7, Theorem 1.9) | `Papers/arxiv-2310.08269/Preliminaries.lean` | `Order.RefinesChain`, `Order.IsNonRefinableChain`, `Order.IsNonRefinableChainBetween`, `Order.HasJordanHolderChainCondition`, `GroupTopologyLattice`, `AddGroupTopologyLattice`, `GroupTopologyLattice.ofPontryaginBasis`, `GroupTopologyLattice.eq_of_le_of_restrict_eq_of_quotientCosetSpace_eq`, `GroupTopologyLattice.hasBasis_sup`, `GroupTopologyLattice.hasBasis_inf_of_isOpen_center`, `GroupTopologyLattice.restrict_sup`, `GroupTopologyLattice.quotient_inf`, `GroupTopologyLattice.isModularLattice_of_commGroup` |
| §1–§2 (Lemmas 2.1–2.4, Theorem 1.1, Remark 2.5) | `Papers/arxiv-2310.08269/ModularNilpotent.lean` | `Subgroup.NormalSubgroup.isModularLattice_dual`, `GroupTopologyLattice.finiteNormalSubgroupDualOrderIso`, `Order.isModularLattice_prod`, `Subgroup.mem_of_pow_mem_of_orderOf_dvd_of_coprime`, `GroupTopologyLattice.prodOrderIsoOfCoprime`, `GroupTopologyLattice.ModularNilpotentWitness`, `GroupTopologyLattice.exists_countable_infinite_noncomm_isNilpotent_isModularLattice`, `GroupTopologyLattice.ModularTorsionNonNilpotentWitness` |
| §1–§2 (Lemma 2.6, Corollary 2.7, Remark 2.8, Lemma 2.9, Lemma 2.11, Theorem 2.12, Theorem 1.2) | `Papers/arxiv-2310.08269/SemiModularNilpotent.lean` | `GroupTopologyLattice.quotient_wcovBy_of_covBy`, `GroupTopologyLattice.restrict_wcovBy_of_covBy`, `GroupTopologyLattice.covBy_iff_restrict_or_quotient`, `GroupTopologyLattice.hasBasis_inf_of_quotient_le`, `GroupTopologyLattice.quotient_sup_mulNormal`, `GroupTopologyLattice.isUpperModularLattice_iff_quotient`, `GroupTopologyLattice.instIsUpperModularLatticeOfIsNilpotent`, `GroupTopologyLattice.finite_and_ncard_eq_of_isNilpotent` |
| §2 Comfort–Ross Duality (Theorem 2.15) | `Papers/arxiv-2310.08269/ComfortRossDuality.lean` | `AddGroupTopologyLattice.IsPrecompact`, `PrecompactAddGroupTopologyLattice`, `PontryaginDual`, `compactSpace_pontryaginDual`, `comfortRossSubgroupOrderIso`, `dense_iff_isHausdorff_comfortRossSubgroupOrderIso` |
| §2 Infinite Chains (Lemma 2.14, Corollary 2.16) | `Papers/arxiv-2310.08269/InfiniteChainCardinality.lean` | `exists_nonRefinableChains_dense_addSubgroup_nat_zmod`, `pontryaginDualDirectSumZModEquiv`, `exists_nonRefinableChains_hausdorff_precompact_directSum_zmod` |
| §1 & §3 ($k$-maximal, $P_k$, Property Q, Lemma 3.2) | `Papers/arxiv-2310.08269/KMaximal.lean` | `GroupTopologyLattice.IsKMaximal`, `GroupTopologyLattice.isAntichain_setOf_isKMaximal`, `AddGroupTopologyLattice.exists_isKMaximal_one_of_infinite`, `Group.HasPropertyP`, `GroupTopologyLattice.HasPropertyQ`, `AddGroup.hasPropertyP_succ_iff`, `AddGroup.hasPropertyP_one_iff` |
| §1 & §3 (Lemma 3.3, Lemma 3.4, Theorem 1.3, Remark 3.5) | `Papers/arxiv-2310.08269/PropertyPk.lean` | `GroupTopologyLattice.le_of_isPrecompact_of_isKMaximal_one`, `AddGroupTopologyLattice.not_firstCountableTopology_of_isKMaximal_one`, `AddGroupTopologyLattice.spaceCharacter_le_mk_of_hasPropertyQ`, `AddGroup.not_hasPropertyP_two`, `AddGroup.not_hasPropertyP_of_two_le`, `Group.not_hasPropertyP_of_two_le`, `AddGroupTopologyLattice.pseudoIntersectionNumber_le_spaceCharacter_of_isKMaximal_one` |

Supporting reusable library module: `PaperLib.Topology.Algebra.Group.BohrSequential` (`PaperLib/Topology/Algebra/Group/BohrSequential.lean`), establishing sequential discreteness of the Bohr topology (Flor's theorem), translation-invariance of local character, and Arhangel'skiĭ's character condensation for abelian groups.
