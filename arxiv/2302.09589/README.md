# Generalized Torsion Elements in Groups

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Raimundo Bastos, Csaba Schneider, and Danilo Silveira,
*Generalized torsion elements in groups* (`arXiv:2302.09589v1`; *Arch. Math.* 122, 121–131, 2024),
sourced from `main.tex`.

## Source & Attribution

- **Title**: *Generalized torsion elements in groups*
- **Author(s)**: Raimundo Bastos, Csaba Schneider, Danilo Silveira
- **Copyright**: Copyright © 2023 Raimundo Bastos, Csaba Schneider, Danilo Silveira (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.09589 (`arXiv:2302.09589v1`); DOI: https://doi.org/10.1007/s00013-023-01931-5; Arch. Math. 122, 121--131 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** Conjecture 3.6 (`Group.SimpleGroupGenExponentConjecture` / `Group.SimpleGroupGenExponentConjectureFor` in `PaperLib.GroupTheory.GeneralizedTorsion.Exponent`) is defined as an explicit `Prop` predicate rather than an axiom.

## Mathematical Scope & Verification

All formalizable compiled definitions, propositions, theorems, corollaries, examples, remarks, and
conjectures in `main.tex` are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2302_09589` across
the root umbrella [`Papers.arxiv_2302_09589`](Papers/arxiv_2302_09589/), built on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers (including
`PaperLib.GroupTheory.GeneralizedTorsion.Basic` and
`PaperLib.GroupTheory.GeneralizedTorsion.Exponent`), with the following explicit notes and
repairs:

* **Bypassed external citation (`Corollary 3.5`)**: The core-free subgroup bound
  `exp_•(G) ≤ 2 ^ ([G : H] - 1)`
  (`Papers.arxiv_2302_09589.genExponent_le_two_pow_index_sub_one_of_normalCore_eq_bot`) is
  proved under standard Lean axioms by proving `orderOf σ ≤ 2 ^ (|Ω| - 1)` directly for every
  `σ : Equiv.Perm Ω` (`Papers.arxiv_2302_09589.perm_orderOf_le_two_pow_natCard_sub_one`),
  without needing the Liebeck–Pyber conjugacy-class bound `k(G) ≤ 2 ^ (n - 1)` (`[LP97]`).
* **Concrete algebraic realizations of GAP examples**:
  * In Section 3 (`FiniteExamples.lean`), `SmallGroup(18, 3)` is realized canonically as
    `Multiplicative (ZMod 3) × Equiv.Perm (Fin 3)` (order `18`, `9` conjugacy classes).
  * In Section 3 (`SuzukiOrder.lean` and `SuzukiExample.lean`), the Suzuki simple group $\mathrm{Sz}(8)$
    is the concrete matrix subgroup `↥(TauCeti.suzukiGroup 1)` of $\mathrm{GL}_4(\mathbb{F}_8)$
    of order `29,120`.
  * In Section 4 (`NilpotentApplications.lean`), the `8`-th group of order `81` is realized
    concretely as `Papers.arxiv_2302_09589.SmallGroup81Eight`
    (`(Multiplicative (ZMod 9 × ZMod 3)) ⋊ Multiplicative (ZMod 3)`).
  * GAP's internal numbering tables are not formalized; each group is verified directly from its
    defining algebraic structure.
* **Open conjecture (`Conjecture 3.6`)**: The conjecture that every finite nonabelian simple group
  has generalized exponent at most `3` is formalized as the canonical `Prop` predicate
  `Group.SimpleGroupGenExponentConjecture` (and object-wise `Group.SimpleGroupGenExponentConjectureFor`)
  in `PaperLib.GroupTheory.GeneralizedTorsion.Exponent`, verified unconditionally on $A_5$
  (`Papers.arxiv_2302_09589.simpleGroupGenExponentConjectureFor_alternating_fin_five`).
* **Statement repairs**: Three statement discrepancies in `arXiv:2302.09589v1` are paired with
  explicit Lean counterexamples and repaired theorems documented under
  [`## Formalization Notes`](#formalization-notes) below.

## Module Architecture

| Module | Contents | Source coverage |
| :--- | :--- | :--- |
| `PaperLib.GroupTheory.GeneralizedTorsion.Exponent` | `Group.HasGenExponent`, `Group.genExponent`, `Group.SimpleGroupGenExponentConjectureFor`, `Group.SimpleGroupGenExponentConjecture` | Section 1 (`\exp_{\bullet}(G)`), Section 3 (Conjecture 3.6) |
| [`Defs.lean`](Papers/arxiv_2302_09589/Defs.lean) | `torsionSet`, `prodOneTupleCount`, `rightConj`, `rightComm`, `CommutatorTree` | Sections 1, 3, and 4 basic notation |
| [`Basic.lean`](Papers/arxiv_2302_09589/Basic.lean) | `generalizedOrder_le_orderOf`, , $D_\infty$, $S_n$, even-order & exponent-2 embeddings, `generalizedOrder_eq_sInf_prodOneTupleCount` | Sections 1–2, Section 3 (`\alpha_{C,k}`) |
| [`FCGroups.lean`](Papers/arxiv_2302_09589/FCGroups.lean) | `IsFCGroup` torsion collapse, normal closure of finite normal sets, $D_\infty$ counterexample, repaired finiteness corollaries | Section 1, Section 2 (unlabelled corollary) |
| [`CharacterBounds.lean`](Papers/arxiv_2302_09589/CharacterBounds.lean) | $m = 1 + \lambda + 2\mu$, , , core-free index bound | Section 3 |
| [`FiniteExamples.lean`](Papers/arxiv_2302_09589/FiniteExamples.lean) | `SimpleGroupGenExponentConjectureFor` on $A_5$, order-18 bound & $C_3 \times S_3$ exact evaluation | Section 3 ( examples & conjecture) |
| [`SuzukiOrder.lean`](Papers/arxiv_2302_09589/SuzukiOrder.lean) | $|\mathrm{Sz}(8)| = 29{,}120$, order-4 class ($|C| = 1{,}820$), $\alpha_{C,1} = \alpha_{C,2} = 0$ | Section 3 ( setup & low-degree counts) |
| [`SuzukiExample.lean`](Papers/arxiv_2302_09589/SuzukiExample.lean) | $\alpha_{C,3} = 196{,}560$, $o_{\bullet}(g) = 3 \nmid 29{,}120$ | Section 2 (line 145), Section 3 |
| [`LowerCentralSeries.lean`](Papers/arxiv_2302_09589/LowerCentralSeries.lean) | Right-handed commutators, `CommutatorTree`,  | Sections 1 & 4 |
| [`NilpotentApplications.lean`](Papers/arxiv_2302_09589/NilpotentApplications.lean) | Bi-orderability,  + counterexample + repair, order-81 group | Section 2 (line 145), Section 4 ( applications) |

## Item-by-Item Correspondence

All paper-level Lean identifiers below live in `namespace Papers.arxiv_2302_09589` unless
explicitly qualified in `Group.*` (`PaperLib.GroupTheory.GeneralizedTorsion.{Basic,Exponent}`).

| Source item (`main.tex`) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Section 1 definitions (`T(G)`, `T_•(G)`, `o_•(x)`, `exp_•(G)`) | `torsionSet`, `Group.IsGeneralizedTorsion`, `Group.generalizedTorsion`, `Group.generalizedOrder`, `Group.HasGenExponent`, `Group.genExponent` | Formalized |
| Section 1 (`o_•(x) ≤ o(x)`, `T(G) ⊆ T_•(G)`) | `generalizedOrder_le_orderOf`, `torsionSet_subset_generalizedTorsion` | Formalized |
| Section 1 (`D_∞` example) | `torsionSet_dihedralGroup_zero`, `generalizedTorsion_dihedralGroup_zero`, `hasGenExponent_dihedralGroup_zero`, `genExponent_dihedralGroup_zero` | Formalized |
| Theorem  | `isGeneralizedTorsion_isOfFinOrder_of_isFCGroup`, `generalizedTorsion_eq_torsionSet_of_isFCGroup` | Formalized |
| Theorem  (1)–(2) | `pow_generalizedOrder_pow_mem_lowerCentralSeries`, `isOfFinOrder_of_isNilpotent_of_isGeneralizedTorsion`, `generalizedTorsion_eq_torsionSet_of_isNilpotent` | Formalized |
| Section 2 (`S_n`, $n$-cycle example) | `hasGenExponent_perm_two`, `genExponent_perm_fin`, `orderOf_finRotate`, `generalizedOrder_finRotate`, `exists_generalizedOrder_two_orderOf_eq` | Formalized |
| Section 2 (`p`-group of exponent `p`) | `generalizedOrder_eq_orderOf_of_isPGroup_of_pow_eq_one`, `generalizedOrder_eq_orderOf_of_isPGroup_of_exponent_eq` | Formalized |
| Section 2 (`o_•(x) ∤ |G|` remark) | `not_generalizedOrder_dvd_natCard_suzukiGroup_one`, `exists_finite_group_not_generalizedOrder_dvd_natCard` | Formalized |
| Section 2 unlabelled proposition (1)–(2) | `even_natCard_of_exists_generalizedOrder_eq_two`, `exists_injective_monoidHom_finite_hasGenExponent_two` | Formalized |
| Section 2 real-element equivalence | `isRealElem_iff_isGeneralizedTorsion_and_generalizedOrder_le_two`, `isRealElem_iff_generalizedOrder_eq_two` | Formalized |
| Proposition  (1)–(4) | `isGeneralizedTorsion_of_subgroup`, `isGeneralizedTorsion_map`, `image_generalizedTorsion_mulAut`, `generalizedTorsion_inter_center_subset_torsionSet`, `generalizedTorsion_eq_torsionSet_of_commGroup` | Formalized |
| Section 2 unlabelled corollary | `normal_and_isFCGroup_closure_of_finite_conjInvariant`, `exists_finite_conjInvariant_subset_generalizedTorsion_infinite_closure`, `not_forall_finite_conjInvariant_subset_generalizedTorsion_finite_closure`, `normal_and_finite_closure_of_finite_conjInvariant_of_isGeneralizedTorsion_closure`, `normal_and_finite_closure_of_finite_conjInvariant_of_isFCGroup` | Discrepancy + repair |
| Section 3 (`m = 1 + λ + 2μ`, `\alpha_{C,k}` formula for `o_•(g)`) | `natCard_conjClasses_eq_one_add_realNonidentityCount_add_two_mul_nonrealPairCount`, `generalizedOrder_eq_sInf_prodOneTupleCount` | Formalized |
| Proposition  (1)–(2) | `generalizedOrder_le_natCard_conjClasses_pow`, `generalizedOrder_le_two_mul_nonrealPairCount_add_two` | Formalized |
| Theorem  | `prodOneTupleCount_eq_sum_characterTable`, `prodOneTupleCount_eq_sum_irreducibleCharacters` | Formalized |
| Section 3 order-18 example | `prodOneTupleCount_three_le_of_natCard_eq_eighteen`, `not_exists_natCard_eq_eighteen_prodOneTupleCount_three_eq_243`, `prodOneTupleCount_six_zmod_three_prod_perm_fin_three`, `generalizedOrder_mem_carrier_zmod_three_prod_perm_fin_three` | Discrepancy + repair |
| Example  | `natCard_suzukiGroup_one`, `prodOneTupleCount_suzukiEightOrderFourClass_one`, `prodOneTupleCount_suzukiEightOrderFourClass_two`, `prodOneTupleCount_suzukiEightOrderFourClass_three`, `generalizedOrder_mem_suzukiEightOrderFourClass` | Formalized |
| Section 3 core-free subgroup corollary | `genExponent_le_two_pow_index_sub_one_of_normalCore_eq_bot` | Formalized |
| Section 3 simple-group conjecture | `Group.SimpleGroupGenExponentConjecture`, `simpleGroupGenExponentConjectureFor_alternating_fin_five` | Formalized |
| Lemma  (1)–(5) | `mul_eq_mul_rightComm`, `rightConj_eq_mul_rightComm`, `rightComm_mul_left`, `rightComm_pow_left`, `exists_hallPetrescu_pow` | Formalized |
| Lemma  (1)–(5) | `exists_commutatorTree_prod_rightConj`, `exists_commutatorTree_prod_pow_of_generalizedOrder_eq`, `exists_commutatorTree_prod_tree_pow_of_generalizedOrder_eq`, `exists_commutatorTree_prod_list_pow_of_generalizedOrder_eq`, `exists_commutatorTree_prod_rightConj_pow_pow_of_generalizedOrder_eq` | Formalized |
| Section 4 orderability remark | `generalizedTorsion_eq_singleton_one_of_isBiOrderable`, `isBiOrderable_iff_generalizedTorsion_eq_singleton_one_of_isNilpotent` | Formalized |
| Corollary  | `heisenberg_zmod_three_not_dvd_generalizedOrder_one`, `not_forall_isPGroup_isNilpotent_dvd_generalizedOrder`, `dvd_generalizedOrder_of_isNilpotent_of_isPGroup`, `dvd_generalizedOrder_of_isPGroup_of_finite` | Discrepancy + repair |
| Section 4 order-81 remark | `SmallGroup81Eight`, `natCard_smallGroup81Eight`, `isPGroup_smallGroup81Eight`, `isNilpotent_smallGroup81Eight`, `exists_generalizedOrder_eq_six_smallGroup81Eight` | Formalized |

## Formalization Notes

Three compiled statements in `main.tex` (`arXiv:2302.09589v1`)
require minor repairs; each is accompanied by a concrete counterexample (proved under standard Lean
axioms) and a sharp repaired theorem in `namespace Papers.arxiv_2302_09589`:

1. **Finite normal subsets of generalized torsion elements (Section 2, unlabelled corollary,
   `main.tex:225–232`, `arXiv:2302.09589v1`)**:
   The compiled statement asserts that in an arbitrary group $G$, a finite normal subset
   $X \subseteq \mathrm{T}_{\bullet}(G)$ generates a finite normal subgroup $N = \langle X \rangle$.
   The first paragraph of the proof establishes unconditionally that $N$ is normal in $G$, $Z(N)$
   has finite index in $N$, and $N$ is an FC-group
   (`Papers.arxiv_2302_09589.normal_and_isFCGroup_closure_of_finite_conjInvariant`). The closing
   step invokes Theorem 1.1 on $N$ to infer $X \subseteq \mathrm{T}(G)$, which
   requires each $x \in X$ to be a generalized torsion element inside $N = \langle X \rangle$ rather
   than merely in the ambient group $G$.
   * **Counterexample**: In the infinite dihedral group $D_{\infty}$ (`DihedralGroup 0`), every
     element is generalized torsion (`Papers.arxiv_2302_09589.generalizedTorsion_dihedralGroup_zero`),
     and the $2$-element subset `Papers.arxiv_2302_09589.rotUnitPairSet` ($\{r, r^{-1}\}$) is
     finite, nonempty, conjugation-invariant in $D_{\infty}$, and contained in
     $\mathrm{T}_{\bullet}(D_{\infty})$, while $\langle r, r^{-1} \rangle \cong \mathbb{Z}$ is
     infinite (`Papers.arxiv_2302_09589.exists_finite_conjInvariant_subset_generalizedTorsion_infinite_closure`,
     `Papers.arxiv_2302_09589.not_forall_finite_conjInvariant_subset_generalizedTorsion_finite_closure`).
   * **Repaired statements**: Finiteness of $\langle X \rangle$ holds when every $x \in X$ is
     generalized torsion inside $\langle X \rangle$
     (`Papers.arxiv_2302_09589.normal_and_finite_closure_of_finite_conjInvariant_of_isGeneralizedTorsion_closure`)
     or when the ambient group $G$ is itself an FC-group
     (`Papers.arxiv_2302_09589.normal_and_finite_closure_of_finite_conjInvariant_of_isFCGroup`).

2. **Order-$18$ GAP example counts and generalized order (Section 3, unlabelled example,
   `main.tex:274–281`, `arXiv:2302.09589v1`)**:
   The example considers `SmallGroup(18, 3)` (order $18$, $9$ conjugacy classes) and states that a
   conjugacy class $C$ satisfies $\alpha_{C, 1} = \alpha_{C, 2} = 0$, $\alpha_{C, 3} = 243$, and
   $o_{\bullet}(g) = 3$ for all $g \in C$. However, in any group $G$ of order $18$, every conjugacy
   class $C$ satisfies $|C| \mid 18$ and $|C| \le 17$, forcing $|C| \le 9$ and
   $\alpha_{C, 3} \le |C|^2 \le 81 < 243$.
   * **Counterexample**: For every group $G$ of order $18$ and every conjugacy class $C$ of $G$,
     $\alpha_{C, 3} \le 81 \ne 243$
     (`Papers.arxiv_2302_09589.prodOneTupleCount_three_le_of_natCard_eq_eighteen`,
     `Papers.arxiv_2302_09589.prodOneTupleCount_three_ne_243_of_natCard_eq_eighteen`,
     `Papers.arxiv_2302_09589.not_exists_natCard_eq_eighteen_prodOneTupleCount_three_eq_243`).
   * **Exact evaluation**: On $C_3 \times S_3 \cong \mathrm{SmallGroup}(18, 3)$
     (`Multiplicative (ZMod 3) × Equiv.Perm (Fin 3)`), the conjugacy class $C$ of $(1, (0\,1))$ has
     $|C| = 3$, $\alpha_{C, k} = 0$ for $k \in \{1, 2, 3, 4, 5\}$, $\alpha_{C, 6} = 243$, and
     $o_{\bullet}(g) = 6$ for all $g \in C$
     (`Papers.arxiv_2302_09589.prodOneTupleCount_eq_zero_of_lt_six_zmod_three_prod_perm_fin_three`,
     `Papers.arxiv_2302_09589.prodOneTupleCount_six_zmod_three_prod_perm_fin_three`,
     `Papers.arxiv_2302_09589.generalizedOrder_mem_carrier_zmod_three_prod_perm_fin_three`).

3. **Identity case in nilpotent $p$-group prime divisibility (Section 4, Corollary
   , `main.tex:419–425`, `arXiv:2302.09589v1`)**:
   The compiled statement asserts that if $x$ is an element of a nilpotent $p$-group $G$, then
   $p \mid o_{\bullet}(x)$, omitting the hypothesis $x \ne 1$ needed by the proof's deduction
   $p \mid o(x) \mid k^{c+1}$ (since $o_{\bullet}(1) = 1$).
   * **Counterexample**: On the non-abelian finite nilpotent $3$-group
     `TauCeti.HeisenbergGroup (ZMod 3)` of order $27$, $3 \nmid o_{\bullet}(1)$
     (`Papers.arxiv_2302_09589.heisenberg_zmod_three_not_dvd_generalizedOrder_one`,
     `Papers.arxiv_2302_09589.not_forall_isPGroup_isNilpotent_dvd_generalizedOrder`).
   * **Repaired statement**: Adding $x \ne 1$ yields
     `Papers.arxiv_2302_09589.dvd_generalizedOrder_of_isNilpotent_of_isPGroup` and
     `Papers.arxiv_2302_09589.dvd_generalizedOrder_of_isPGroup_of_finite`, and the downstream
     exponent-$p$ consequence in Section 2 holds for all $g \in G$
     (`Papers.arxiv_2302_09589.generalizedOrder_eq_orderOf_of_isPGroup_of_exponent_eq`).
