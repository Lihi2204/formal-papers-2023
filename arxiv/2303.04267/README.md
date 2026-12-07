# An Extension of Birkhoff's Representation Theorem to Infinite Distributive Lattices

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Dale R. Worley**, *An extension of Birkhoff's representation theorem to infinite distributive lattices* (`arXiv:2303.04267v2`, 13 March 2023).

## Source & Attribution

- **Title**: *An extension of Birkhoff's representation theorem to infinite distributive lattices*
- **Author(s)**: Dale R. Worley
- **Copyright**: Copyright © 2023 Dale R. Worley (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.04267 (`arXiv:2303.04267v2`, dated 13 March 2023; initial `v1` submitted 7 March 2023; arXiv `math.CO`, 2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2303_04267/*.lean`) and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every theorem, definition, combinatorial archetype, and proof step in `arXiv:2303.04267v2` is formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproven conjecture assumptions. The paper-independent lattice of finite lower sets `Order.FiniteLowerSet` is defined in `PaperLib.Order.UpperLower.FiniteLowerSet` and re-exported transparently as `Papers.arxiv_2303_04267.FiniteLowerSet`; all paper-specific declarations live inside `namespace Papers.arxiv_2303_04267`:

- **Birkhoff's finite representation theorem (Theorem 1) and exclusion of $\hat{0}$**:
  - Equivalence between `SupIrred x` and non-expressibility of $x$ as the join of a finite set of strictly smaller elements (`supIrred_iff_not_exists_finset_lt_sup_eq`), witnessing $\bot = \bigvee \varnothing$ as the join of zero elements (`exists_empty_finset_lt_sup_eq_bot`), together with `IsWeakJoinIrred` showing why treating $\bot$ as join-irreducible yields two distinct minimal order ideals ($\varnothing$ and $\{\bot\}$), prevents the principal lower-set map from hitting $\varnothing$ (`bot_mem_weakJoinIrred_le`, `weakJoinIrredLowerSet_ne_bot`), and raises the finite order-ideal count from $|L|$ to $|L| + 1$ (`bot_ne_Iic_bot_isWeakJoinIrred`, `natCard_lowerSet_isWeakJoinIrred`, `isEmpty_orderIso_lowerSet_isWeakJoinIrred`).
  - Canonical order isomorphism `birkhoffFiniteOrderIso : L ≃o LowerSet {x : L // SupIrred x}` for every nonempty finite distributive lattice $L$.
- **Extended Birkhoff representation (Theorem 2) and motivating shape lattices**:
  - Reusable lattice `Order.FiniteLowerSet P` of finite lower sets of an arbitrary poset $P$ (`PaperLib.Order.UpperLower.FiniteLowerSet`), equipped with `SetLike`, `DistribLattice`, `OrderBot`, `LocallyFiniteOrder`, `WellFoundedLT`, functorial pushforward `Order.FiniteLowerSet.map`, principal ideals `Order.FiniteLowerSet.Iic`, and poset recovery `Order.FiniteLowerSet.supIrredFiniteLowerSetOrderIso`.
  - Canonical order isomorphism `birkhoffExtensionOrderIso : L ≃o FiniteLowerSet {x : L // SupIrred x}` (plus direct Mathlib-subtype form `birkhoffExtensionSubtypeOrderIso` and unbundled `Prop`-hypothesis form `birkhoffExtensionOfFiniteIcc`) for every locally finite distributive lattice $L$ with a least element $\bot$, sending $x \mapsto \{p \in \mathcal{J}(L) \mid p \le x\}$ with inverse $S \mapsto \bigvee S$, plus classification up to order isomorphism by join-irreducible subposets (`nonempty_orderIso_iff_supIrred_of_locallyFinite`).
  - Archetype realizations of Young's lattice (`YoungDiagram`) as the finite order ideals of the positive quadrant $\mathbb{P}^2$ (`ℕ+ × ℕ+`) via `youngDiagramOrderIsoFiniteLowerSetQuadrant` (identifying join-irreducible Young diagrams with $\mathbb{P}^2$ via `supIrredYoungDiagramOrderIsoQuadrant` and matching the extended Birkhoff isomorphism via `birkhoffExtension_youngDiagram_quadrant`), and of shifted shapes (`ShiftedYoungDiagram`) as the distributive lattice of finite order ideals of the octant $\{(x, y) \in \mathbb{P}^2 \mid x \ge y\}$ (`{p : ℕ+ × ℕ+ // p.2 ≤ p.1}`) via `shiftedYoungDiagramOrderIsoFiniteLowerSetOctant`, `distribLatticeShiftedYoungDiagram`, `supIrredShiftedYoungDiagramOrderIsoOctant`, and `birkhoffExtension_shiftedYoungDiagram_octant`.
- **Chain-condition characterizations of local finiteness and $\hat{0}$ (Theorem 3)**:
  - Equivalences for the descending chain condition (`wellFoundedLT_tfae`) and bounded ascending chain condition (`HasNoBddInfiniteAscChain`, `hasNoBddInfiniteAscChain_tfae`, `hasNoBddInfiniteAscChain_iff_no_bdd_infinite_chain`).
  - Complete formalization of the Ramsey/join-irreducible interval finiteness proof (`exists_bot_of_wellFoundedLT`, `infinite_supIrred_Icc_of_infinite`, `exists_infinite_chain_or_antichain`, `strictMono_prefixSup_of_antichain_supIrred`, `finite_Icc_of_chain_conditions`) and the main equivalence `chain_conditions_iff_locallyFinite_and_hasBot` / `chain_conditions_tfae`, synthesized with the extended Birkhoff representation in `birkhoffExtensionOfChainConditions` and verified jointly on both `YoungDiagram` and `ShiftedYoungDiagram` (`youngDiagram_joint_intended_domain_benchmark`, `shiftedYoungDiagram_joint_intended_domain_benchmark`).

## Section-to-Module Mapping

| Paper Section (`arXiv:2303.04267v2`) | Lean Module | Key Declarations (`Papers.arxiv_2303_04267`) |
| :--- | :--- | :--- |
| Umbrella, combined chain-condition Birkhoff theorem, and joint benchmarks | `Papers/arxiv_2303_04267/Umbrella.lean` | `birkhoffExtensionOfChainConditions`, `birkhoffExtensionOfWellFounded`, `youngDiagram_joint_intended_domain_benchmark`, `shiftedYoungDiagram_joint_intended_domain_benchmark` |
| Finite Birkhoff theorem (Theorem 1, `main.tex` lines 46–61), $\hat{0}$ remark (lines 63–70), and extended Birkhoff theorem (Theorem 2, lines 92–142) | `Papers/arxiv_2303_04267/Representation.lean` | `supIrred_iff_not_exists_finset_lt_sup_eq`, `IsWeakJoinIrred`, `weakJoinIrredLowerSet_ne_bot`, `isEmpty_orderIso_lowerSet_isWeakJoinIrred`, `birkhoffFiniteOrderIso`, `FiniteLowerSet`, `birkhoffExtensionOrderIso`, `birkhoffExtensionSubtypeOrderIso`, `birkhoffExtensionOfFiniteIcc`, `nonempty_orderIso_iff_supIrred_of_locallyFinite` |
| Motivating Young-lattice ($\mathbb{P}^2$) and shifted-shape (octant) archetypes (`main.tex` lines 72–89) | `Papers/arxiv_2303_04267/Archetypes.lean` | `youngDiagramOrderIsoFiniteLowerSetQuadrant`, `supIrredYoungDiagramOrderIsoQuadrant`, `birkhoffExtension_youngDiagram_quadrant`, `shiftedYoungDiagramOrderIsoFiniteLowerSetOctant`, `distribLatticeShiftedYoungDiagram`, `supIrredShiftedYoungDiagramOrderIsoOctant`, `birkhoffExtension_shiftedYoungDiagram_octant` |
| Chain-condition characterization and Ramsey/antichain interval finiteness proof (Theorem 3, `main.tex` lines 144–211) | `Papers/arxiv_2303_04267/ChainConditions.lean` | `wellFoundedLT_tfae`, `HasNoBddInfiniteAscChain`, `hasNoBddInfiniteAscChain_tfae`, `exists_bot_of_wellFoundedLT`, `infinite_supIrred_Icc_of_infinite`, `exists_infinite_chain_or_antichain`, `strictMono_prefixSup_of_antichain_supIrred`, `chain_conditions_iff_locallyFinite_and_hasBot`, `chain_conditions_tfae` |
| Source discrepancy counterexamples and hypothesis-sharpness witnesses (`main.tex` lines 151–155, 200–201) | `Papers/arxiv_2303_04267/ErrataWitnesses.lean` | `locallyFinite_and_hasBot_of_wellQuasiOrderedLE`, `finset_nat_locallyFinite_not_wellQuasiOrderedLE`, `not_wellQuasiOrderedLE_iff_locallyFinite_and_hasBot_finset_nat`, `lt_prefixSup_of_supIrred_Icc`, `finset_nat_prefixSup_not_lt_left`, `set_nat_antichain_prefixSup_witness`, `int_hasNoBddInfiniteAscChain_not_hasBot`, `withTop_nat_wellFoundedLT_not_locallyFinite` |

See [Formalization Notes](#formalization-notes) for two minor statement discrepancies noted during formalization of `arXiv:2303.04267v2`.

## Formalization Notes

The following two minor statement discrepancies were noted in the compiled LaTeX source (`main.tex`) of Dale R. Worley, *An extension of Birkhoff's representation theorem to infinite distributive lattices* (`arXiv:2303.04267v2`, 13 March 2023). Neither affects Theorem 1 or the main extended representation theorem (Theorem 2).

### 1. Terminological Equivalence Between Well-Partial-Ordering and the Descending Chain Condition in Theorem 3(1)

- **Source location**: `arXiv:2303.04267v2`, Theorem 3, item (1) (`main.tex`, lines 151–155).
- **Discrepancy**: Item (1) writes
  > $L$ is well-partially-ordered equiv. $L$ contains no infinite descending chains equiv. there does not exist $a_1, a_2, a_3, \ldots \in L$ such that $a_1 > a_2 > a_3 > \ldots$
  Under the standard order-theoretic definition of a well-partial-order (`WellQuasiOrderedLE L`, requiring both the absence of infinite strictly descending chains and the absence of infinite antichains), well-partial-ordering is strictly stronger than the descending chain condition (`WellFoundedLT L`) on infinite locally finite distributive lattices with a least element. Specifically, the lattice `Finset ℕ` of finite subsets of $\mathbb{N}$ ordered by inclusion is an infinite distributive lattice that is locally finite and has least element $\varnothing$ (so it satisfies both the descending chain condition and the absence of bounded infinite ascending chains), yet `Finset ℕ` is not well-partially-ordered because the singleton subsets $n \mapsto \{n\}$ form an infinite antichain. The proof of Theorem 3 (`main.tex`, lines 166–211) uses only the descending chain condition.
- **Lean witnesses and repaired statements**:
  - Counterexample on `Finset ℕ` (`Papers/arxiv_2303_04267/ErrataWitnesses.lean`): `Papers.arxiv_2303_04267.not_wellQuasiOrderedLE_finset_nat`, `Papers.arxiv_2303_04267.finset_nat_locallyFinite_not_wellQuasiOrderedLE`, and `Papers.arxiv_2303_04267.not_wellQuasiOrderedLE_iff_locallyFinite_and_hasBot_finset_nat`.
  - Exact two-way equivalence using the descending chain condition (`Papers/arxiv_2303_04267/ChainConditions.lean`): `Papers.arxiv_2303_04267.chain_conditions_iff_locallyFinite_and_hasBot` and `Papers.arxiv_2303_04267.chain_conditions_tfae`.
  - Valid one-way implication from `WellQuasiOrderedLE L` plus no bounded infinite ascending chains (`Papers/arxiv_2303_04267/ErrataWitnesses.lean`): `Papers.arxiv_2303_04267.locallyFinite_and_hasBot_of_wellQuasiOrderedLE`.

### 2. Endpoint Bound `$< x$` vs. `$< y$` for Prefix Joins in $S = [x, y]$ in the Proof of Theorem 3

- **Source location**: `arXiv:2303.04267v2`, Proof of Theorem 3 (`main.tex`, lines 200–201).
- **Discrepancy**: For a countably infinite antichain $i_1, i_2, i_3, \ldots$ of elements of $S = [x, y]$ that are join-irreducible within $S$, lines 200–201 write:
  > Thus the $\bigvee_{j=1}^n i_j$ form an infinite ascending chain, all of which are $< x$, which is assumed not to exist.
  Here $x$ is the lower endpoint of $S = [x, y]$ and each $i_j \in [x, y]$ is join-irreducible within $[x, y]$, hence strictly greater than $x$, so every prefix join satisfies $x < \bigvee_{j=1}^n i_j$ rather than $\bigvee_{j=1}^n i_j < x$. Replacing $< x$ with the upper endpoint bound $< y$ (paralleling line 186 in the chain case) gives $x < \bigvee_{j=1}^n i_j < y$ for every $n$ and completes the contradiction with condition (2).
- **Lean witnesses and repaired statements**:
  - Lower-endpoint refutation $x < \bigvee_{j=1}^n i_j$ (hence $\neg(\bigvee_{j=1}^n i_j < x)$) (`Papers/arxiv_2303_04267/ErrataWitnesses.lean`): `Papers.arxiv_2303_04267.lt_prefixSup_of_supIrred_Icc`, `Papers.arxiv_2303_04267.not_prefixSup_lt_left_of_supIrred_Icc`, `Papers.arxiv_2303_04267.lt_finset_sup_of_supIrred_Icc`, and concrete witness `Papers.arxiv_2303_04267.finset_nat_prefixSup_not_lt_left`.
  - Repaired upper-endpoint bound $\bigvee_{j=1}^n i_j < y$ (`Papers/arxiv_2303_04267/ChainConditions.lean` and `Papers/arxiv_2303_04267/ErrataWitnesses.lean`): `Papers.arxiv_2303_04267.strictMono_prefixSup_of_antichain_supIrred`, `Papers.arxiv_2303_04267.strictMono_finset_sup_of_antichain_supIrred`, and infinite witness `Papers.arxiv_2303_04267.set_nat_antichain_prefixSup_witness`.
