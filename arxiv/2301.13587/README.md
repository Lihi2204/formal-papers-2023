# Cofibration Category Structures on the Category of Graphs (`arXiv:2301.13587v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shuchita Goyal and Rekha Santhanam, *Cofibration category structures on the category of graphs* (`arXiv:2301.13587v2`), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

> **Scope notice**: All compiled definitions, lemmas, propositions, theorems, and corollaries of Sections 1–4 are formalized and proved unconditionally, except for the part of Lemma 4.4(2) (`main.tex:534`, `arXiv:2301.13587v2`) where fold maps and general `×`-homotopy equivalences need not lie in `\mathcal{W}`; see `## Formalization Notes` below.

## Formalization Notes

### 1. Closure of Cofibrations Under Composition in Definition 2.4 (Section 2, Definition 2.4)

- **Source location**: `main.tex:189–199`, Section 2, Definition 2.4 in `arXiv:2301.13587v2`.
- **Note**: Definition 2.4 cites Szumiło (2016, Definition 1.1) and lists axioms (1)–(6), writing "distinguished subclasses of morphisms" (`main.tex:190`) and omitting closure of cofibrations under composition from the numbered 6-item list (`main.tex:191–198`). In Szumiło (2016, Definition 1.1), both weak equivalences and cofibrations are subcategories, hence closed under composition.
- **Resolution & Impact**: `CofibrationCategoryStructure` (`Papers/arxiv_2301_13587/CofibrationObstruction.lean:56–85`) includes `cofibrations_comp : cofibrations.IsStableUnderComposition` alongside axioms (1)–(6), and non-vacuity is established unconditionally by `exists_cofibrationCategoryStructure_finSymGraph`. `cofibrations_comp` is used in the unconditional proofs of Corollary 3.3 (`FinSymGraph.cofibration_isInducedEmbedding`) and Theorem 3.6 (`FinSymGraph.no_cofibrationCategoryStructure_xHomotopyEquiv`).

### 2. Induced-Subgraph Reading of Definition 4.1 (Section 4, Definition 4.1)

- **Source location**: `main.tex:434–436`, Section 4, Definition 4.1 in `arXiv:2301.13587v2`.
- **Note**: Definition 4.1 defines `\mathcal{W}` as the morphisms `f : A → B` such that for any subgraph `T ⊆ A` with `T ≅ A_s`, the restriction `f|_T : T → f(T)` is an isomorphism and `f(T) ≅ B_s`, without explicitly stating whether `T` and `f(T)` are induced subgraphs.
- **Resolution & Impact**: `FinSymGraph.stiffPreservingEquivProperty` (`Papers/arxiv_2301_13587/StiffPreservingEquiv.lean:58–63`) models both `T` and `f(T)` as induced subgraphs (`A.induce T` and `B.induce (f '' T)`), which is the unique reading consistent with `main.tex:518` (Proposition 4.2), `main.tex:541` (Lemma 4.4(1)), `main.tex:586` (Lemma 4.4(4)), and `id ∈ \mathcal{W}`.

### 3. Fold Maps and `×`-Homotopy Equivalences in `\mathcal{W}` (Section 4, Lemma 4.4(2))

- **Source location**: `main.tex:534` (and proof at `main.tex:543`), Section 4, Lemma 4.4(2) in `arXiv:2301.13587v2`.
- **Note**: Definition 4.1 (`main.tex:435`) defines `\mathcal{W}` to be the class of graph maps `f : A → B` such that for **every** subgraph `T ⊆ A` isomorphic to a stiff subgraph `A_s`, the restriction `f|_T : T → f(T)` is an isomorphism and `f(T) ≅ B_s`. Lemma 4.4(2) states:
  > All isomorphisms, folds, unfolds are in `\mathcal{W}`, hence all the `×`-homotopy equivalences are in `\mathcal{W}`.

  While every isomorphism and every unfold inclusion `G - v ↪ G` belongs to `\mathcal{W}`, a fold map `G → G - v` (and hence a general `×`-homotopy equivalence) need **not** belong to `\mathcal{W}` when `G` contains a subgraph `T ≅ G_s` whose image under the fold is not isomorphic to `(G - v)_s`.
- **Counterexample (`Papers/arxiv_2301_13587/StiffPreservingEquiv.lean`)**:
  - Consider the 4-vertex looped graph `G = lem43LoopStarGraph` on `{0, 1, 2, 3}` with self-loops at all four vertices and edges `(0, 1)` and `(0, 2)`.
  - Vertex `1` folds to `0` (`N(1) = {0, 1} ⊆ {0, 1, 2} = N(0)`), and in `G - 1` vertex `2` folds to `0` (`N(2) = {0, 2} = N(0)`), leaving the stiff subgraph `G_s = {0, 3} ≅ K_1^\circ ⊔ K_1^\circ` (two non-adjacent looped vertices).
  - The subset `T = {1, 2}` induces `G[T] ≅ K_1^\circ ⊔ K_1^\circ ≅ G_s`. However, the fold map `f := lem43LoopStarGraph.foldHom 1 0` sends `T` onto `{0, 2}`, which has an edge `(0, 2)` and is therefore not isomorphic to `(G - 1)_s ≅ K_1^\circ ⊔ K_1^\circ` (`Papers.arxiv_2301_13587.FinSymGraph.foldHom_loopStar_not_mem_stiffPreservingEquivProperty`, `Papers.arxiv_2301_13587.FinSymGraph.exists_foldHom_not_mem_stiffPreservingEquivProperty`, `Papers.arxiv_2301_13587.FinSymGraph.not_xHomotopyEquivProperty_le_stiffPreservingEquivProperty`).
- **Resolution & Impact**:
  - Isomorphisms and unfold inclusions are proved unconditionally in `\mathcal{W}` (`FinSymGraph.isIso_mem_stiffPreservingEquivProperty` and `FinSymGraph.unfoldHom_mem_stiffPreservingEquivProperty`).
  - Folds and `×`-homotopy equivalences `f : A → B` belong to `\mathcal{W}` whenever `A` has a unique induced subgraph isomorphic to `A_s` (in particular, whenever `A` is stiff), or if `\mathcal{W}` is defined by quantifying only over stiff subgraphs `T` to which `A` folds down.
  - Downstream dependents omitted: None. Theorem 4.5 (`FinSymGraph.exists_mem_enlargedWeakEquivalences_non_iso_stiffSubgraphs`) is unaffected, as its proof verifies membership in `\mathcal{W}` directly for `g ∘ f : A → C` and `h ∘ g : B → D` whose domains `A` and `B` are stiff, and does not depend on Lemma 4.4(2).

### 4. Extra Chord `(x, e)` in Figure 1 of Proposition 4.2 (Section 4, Figure 1)

- **Source location**: `main.tex:491` (and proof at `main.tex:518`), Section 4, Figure 1 in `arXiv:2301.13587v2`.
- **Note**: In the TikZ specification of Graph `B` (`main.tex:488–509`), vertex `x` (`0`) is connected to all three of `e` (`6`), `c` (`5`), and `b` (`2`). With `(x, e)` included, the induced subgraph `B[{a, b, c, d, e, x}]` has 8 edges (four degree-3 vertices and two degree-2 vertices), whereas `B_s ≅ A` has 7 edges (two degree-3 vertices and four degree-2 vertices).
- **Resolution & Impact**: Omitting the extraneous chord `(x, e)` from `prop42EdgesB` yields a 19-edge graph `B` that folds down to `B_s = {x, z, y, 1, 2, 3} ≅ A`, admits the same inclusion `f : A → B` and retraction `g : B → B` with `g ∘ f = f`, and satisfies `B[{a, b, c, d, e, x}] ≅ B_s` with `g(B[{a, b, c, d, e, x}]) = {x, z, y} ≅ C_3` (`FinSymGraph.prop42Retr_not_mem_stiffPreservingEquivProperty`), establishing Proposition 4.2 and its corollary faithfully.

### 5. Proof Witness for Lemma 4.4(3) (Section 4, Figure 2)

- **Source location**: `main.tex:546` (lines 546–585), Section 4, Lemma 4.4(3) in `arXiv:2301.13587v2`.
- **Note**: To show that `\mathcal{W}` is strictly larger than `\mathcal{W}_\times`, the proof considers the 5-vertex graph `A` with `E(A) = {12, 23, 13, 14, 45}` and `f : A → K_3` sending `1 ↦ a`, `{2, 4} ↦ b`, `{3, 5} ↦ c`. However, in `A` vertex `5` folds to `1` (`N(5) = {4} ⊆ {2, 3, 4} = N(1)`), and in `A - 5` vertex `4` folds to `2` (`N(4) = {1} ⊆ {1, 3} = N(2)`), so `A` folds down to `K_3` and `f` admits a `×`-homotopy inverse `g : K_3 → A` (`a ↦ 1, b ↦ 2, c ↦ 3`) via `I_3`.
- **Resolution & Impact**: The statement of Lemma 4.4(3) itself holds unconditionally. In `Papers/arxiv_2301_13587/EnlargedWeakEquivalences.lean` (`FinSymGraph.exists_mem_stiffPreservingEquivProperty_not_isXHomotopyEquiv`), it is proved using the induced inclusion `lem43CoreToStar : K_1^\circ ⊔ K_1^\circ ⟶ lem43LoopStarGraph` (`0 ↦ 1, 1 ↦ 2`), which lies in `\mathcal{W}` by `stiffPreservingEquivProperty_of_stiff_domain` yet collapses under the fold retraction onto `lem43LoopStarCore` and hence cannot be a `×`-homotopy equivalence.

### 6. Mapping Cylinder `M_f` Edge Index (Section 3)

- **Source location**: `main.tex:286–288`, Section 3 in `arXiv:2301.13587v2`.
- **Note**: In defining `M_f`, `main.tex:286` writes `V(A × I_1) ∪ V(B)` while `main.tex:288` writes `E(A × I_n) ∪ E(B)`. `FinSymGraph.mappingCylinder` (`Papers/arxiv_2301_13587/QuasiCofibrations.lean:313`) uses `intervalGraph 1` (`I_1`) uniformly for both vertices and edges.

## Source & Attribution

- **Title**: *Cofibration category structures on the category of graphs*
- **Author(s)**: Shuchita Goyal, Rekha Santhanam
- **Copyright**: Copyright © 2023 Shuchita Goyal, Rekha Santhanam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.13587 (`arXiv:2301.13587v2`); arXiv math.AT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Implementation Notes

- **Cofibration category axioms (Definition 2.4)**: `CofibrationCategoryStructure` formalizes Szumiło's cofibration category axioms (Szumiło 2016, Definition 1.1; `main.tex:189–199`), including closure of cofibrations under composition (`cofibrations_comp`). Non-vacuity on `FinSymGraph` is established in `exists_cofibrationCategoryStructure_finSymGraph`.
- **Unconditional Corollary 3.3 and Theorem 3.6**: Both Corollary 3.3 (`FinSymGraph.cofibration_isInducedEmbedding`, showing every cofibration in a cofibration category structure on `(FinSymGraph, \mathcal{W}_\times)` is an induced embedding) and Theorem 3.6 (`FinSymGraph.no_cofibrationCategoryStructure_xHomotopyEquiv`, showing no cofibration category structure exists on `(FinSymGraph, \mathcal{W}_\times)`) are proved unconditionally without any extra assumption on cofibrations. The paper's quasi-cofibration factorization obstruction (`FinSymGraph.not_exists_factorization_through_quasiCofibration`, `FinSymGraph.not_exists_factorization_cycle6_complete2`, and `FinSymGraph.no_cofibrationCategoryStructure_of_cofibrations_le_quasiCofibrations`) and the mapping cylinder factorization (`FinSymGraph.mappingCylinder`, `FinSymGraph.mappingCylinderIncl`, `FinSymGraph.mappingCylinderProj`) are also formalized.
- **Dochtermann's stiff-subgraph invariance**: Proved unconditionally under standard Lean axioms (`FinSymGraph.stiffSubgraph_iso_of_isXHomotopyEquiv`).

## Module Overview

| Source Section (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §1–2 Category `\mathcal{G}`, products, quotients, pushouts | [`GraphCategory.lean`](Papers/arxiv_2301_13587/GraphCategory.lean) | `FinSymGraph`, `Category FinSymGraph`, `FinSymGraph.IsSimple`, `FinSymGraph.IsInducedEmbedding`, `FinSymGraph.emptyGraph`, `FinSymGraph.prod`, `FinSymGraph.quotientByImage`, `FinSymGraph.pushout` |
| §2 Folds, stiff graphs, `I_n`, `×`-homotopy (Defs 2.1–2.3) | [`XHomotopyAndStiff.lean`](Papers/arxiv_2301_13587/XHomotopyAndStiff.lean) | `FinSymGraph.FoldsTo`, `FinSymGraph.foldHom`, `FinSymGraph.unfoldHom`, `FinSymGraph.IsStiff`, `FinSymGraph.FoldsDownTo`, `FinSymGraph.IsStiffSubgraph`, `FinSymGraph.foldsDownTo_intervalGraph_loopPoint`, `FinSymGraph.XHomotopic`, `FinSymGraph.IsXHomotopyEquiv`, `FinSymGraph.stiffSubgraph_iso_of_isXHomotopyEquiv` |
| §2–3 Cofibration categories, 2-out-of-6 for `\mathcal{W}_\times` (Def 2.4, Lem 3.1) | [`CofibrationObstruction.lean`](Papers/arxiv_2301_13587/CofibrationObstruction.lean) | `CofibrationCategoryStructure`, `exists_cofibrationCategoryStructure_finSymGraph`, `FinSymGraph.xHomotopyEquivProperty_hasTwoOutOfSix`, `FinSymGraph.attachTwoCycles`, `FinSymGraph.exists_stiffSubgraph_containing_core` |
| §3 Odd-cycle rigidity invariants | [`CycleHubInvariants.lean`](Papers/arxiv_2301_13587/CycleHubInvariants.lean) | `FinSymGraph.HasLongCycleHub4`, `FinSymGraph.HasLooplessLongCycleHub4`, `FinSymGraph.HasAdjacentAttachedCycles`, `FinSymGraph.not_hasLongCycleHub4_attachTwoCycles` |
| §3 Cobase-change obstructions (Prop 3.2, Cor 3.3 acyclic step) | [`PushoutObstructions.lean`](Papers/arxiv_2301_13587/PushoutObstructions.lean) | `FinSymGraph.exists_pushout_not_isXHomotopyEquiv_of_not_injective`, `FinSymGraph.acyclicCofibration_injective`, `FinSymGraph.exists_pushout_not_isXHomotopyEquiv_of_not_isInducedEmbedding`, `FinSymGraph.acyclicCofibration_isInducedEmbedding` |
| §3 Unconditional Cor 3.3, mapping cylinder `M_f`, Def 3.5, unconditional Thm 3.6 | [`QuasiCofibrations.lean`](Papers/arxiv_2301_13587/QuasiCofibrations.lean) | `FinSymGraph.cofibration_isInducedEmbedding`, `FinSymGraph.mappingCylinder`, `FinSymGraph.mappingCylinderIncl`, `FinSymGraph.mappingCylinderProj`, `FinSymGraph.IsQuasiCofibration`, `FinSymGraph.quasiCofibrations`, `FinSymGraph.not_exists_factorization_through_quasiCofibration`, `FinSymGraph.not_exists_factorization_cycle6_complete2`, `FinSymGraph.no_cofibrationCategoryStructure_xHomotopyEquiv` |
| §4 Stiff-preserving class `\mathcal{W}` (Def 4.1, Prop 4.2, Cor 4.3, Lem 4.4(1)–(2)) | [`StiffPreservingEquiv.lean`](Papers/arxiv_2301_13587/StiffPreservingEquiv.lean) | `FinSymGraph.stiffPreservingEquivProperty`, `FinSymGraph.not_hasTwoOutOfThree_stiffPreservingEquivProperty`, `FinSymGraph.not_hasTwoOutOfSix_stiffPreservingEquivProperty`, `FinSymGraph.no_cofibrationCategoryStructure_stiffPreservingEquiv`, `FinSymGraph.stiffPreservingEquivProperty_comp`, `FinSymGraph.isIso_mem_stiffPreservingEquivProperty`, `FinSymGraph.unfoldHom_mem_stiffPreservingEquivProperty`, `FinSymGraph.foldHom_loopStar_not_mem_stiffPreservingEquivProperty`, `FinSymGraph.exists_foldHom_not_mem_stiffPreservingEquivProperty`, `FinSymGraph.not_xHomotopyEquivProperty_le_stiffPreservingEquivProperty` |
| §4 Cancellation & 2-out-of-6 closure `\mathcal{W}_{\mathrm{new}}` (Lem 4.4(3)–(4), Thm 4.5) | [`EnlargedWeakEquivalences.lean`](Papers/arxiv_2301_13587/EnlargedWeakEquivalences.lean) | `FinSymGraph.lem43CoreToStar`, `FinSymGraph.exists_mem_stiffPreservingEquivProperty_not_isXHomotopyEquiv`, `FinSymGraph.mem_stiffPreservingEquivProperty_of_comp`, `FinSymGraph.enlargedWeakEquivalences`, `FinSymGraph.enlargedWeakEquivalences_hasTwoOutOfSix`, `FinSymGraph.exists_mem_enlargedWeakEquivalences_non_iso_stiffSubgraphs` |
