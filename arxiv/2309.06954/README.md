# Limit-closed Profiles (`arXiv:2309.06954v1`)

Lean 4 formalization of Ann-Kathrin Elm and Hendrik Heine, *Limit-closed Profiles* (`arXiv:2309.06954v1`, `limitclosedprofiles.tex`), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero external axiomatized megatheorems, and zero unproved hypotheses.

## Source & Attribution

- **Title**: *Limit-closed Profiles*
- **Author(s)**: Ann-Kathrin Elm, Hendrik Heine
- **Copyright**: Copyright © 2023 Ann-Kathrin Elm, Hendrik Heine (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.06954 (`arXiv:2309.06954v1`); arXiv math.CO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Section 5 Repair Summary

All compiled definitions, intermediate lemmas, propositions, theorems, corollaries, examples, and remarks in `limitclosedprofiles.tex` are proved under standard Lean axioms in `namespace Papers.arxiv_2309_06954` on canonical abstract separation carriers (`Combinatorics.SeparationOrder`, `Combinatorics.SeparationLattice`, `Combinatorics.SubmodularUniverse`, `Combinatorics.ProfileOf`).

As documented in [Formalization Notes](#formalization-notes), the Section 5 inductive reduction (`limitclosedprofiles.tex`, L378--379 and L416) asserts that for any submodular universe `U` and closed profiles, the pointed subuniverse `U_P` is closed under bounded-order chain suprema, every profile in `\mathcal{Q}_P` induces a closed `(k + 1)`-profile of `U_P`, and the equivalence class `X` has a smallest element. `Papers.arxiv_2309_06954.section5_induced_closed_counterexample` refutes all three claims at `k = 1` on `Set ℕ` (`natShiftSubmodularUniverse`). We formalize the repaired main tangle-tree theorem and its maximal-element remark under two natural strengthenings:
1. `thm_main`, `thm_main_with_rem_hereditary`, and `rem_main_maximal`, assuming `ProfileOf.IsHereditarilyClosed` (every induced `l`-profile `P.induce l` is closed);
2. `thm_main_of_isOrderBoundedChainClosed`, assuming `SubmodularUniverse.IsOrderBoundedChainClosed U` together with `P.IsClosed`.

An infinite non-vacuity witness (`thm_main_infinite_nonvacuous`) on `natTrivSubmodularUniverse` exhibits an infinite family of pairwise distinguishable, regular, robust, closed, hereditarily closed `2`-profiles satisfying all hypotheses and conclusions of both repaired versions.

## Module Architecture

### Shared Foundations (`PaperLib`)

* `PaperLib.Combinatorics.SeparationSystem.Morphisms` (building on `PaperLib.Combinatorics.SeparationSystem.Basic` and `PaperLib.Order.Lattice.InvolutionLattice`): reversal-closed subsystem operations (`sUnion`, `iUnion`, `sdiff`), `SeparationOrder` constructors (`ofBooleanAlgebra`, `ofInvolutionLattice`, `Subsep`), homomorphisms and isomorphisms (`Hom`, `Iso`), element classes (`IsDegenerate`, `IsSmall`, `IsCoSmall`, `IsTrivial`, `IsCoTrivial`, `IsRegular`), and bridges to `Set`, `SetSeparation`, and `α × αᵒᵈ`.
* `PaperLib.Combinatorics.SeparationSystem.TreeSet`: nestedness and crossing (`IsNestedPair`, `Crosses`, `IsNested`, `IsGood`), tree sets (`IsTreeSet`, `IsRegularTreeSet`), consistent-orientation bridges and existence on regular subsystems (`exists_isConsistentOrientation_of_regular`, `exists_isConsistentOrientation`), and concrete models (`finThreeRegularTreeSet`, `kleeneThreeChain_not_isRegular`, `natRayRegularTreeSet`).
* `PaperLib.Combinatorics.SeparationSystem.SubmodularUniverse` (building on `TauCeti.Order.Lattice.Submodular`): `SeparationLattice` bridges (`toInvolutionLattice`, `ofInvolutionLattice`, `ofBooleanAlgebra`), subuniverses (`IsSubuniverse`, `Subuniv`), subsystem profiles (`IsProfile`, `IsRegularProfile`, `IsClosedProfile`), distinguishing (`Distinguishes`, `DistinguishesSet`), `SetSeparation` profile bridges, `Combinatorics.SubmodularUniverse`, order-bounded subsystems (`ordSubsys`), `IsOrderBoundedChainClosed`, and `IsOrderProfile`.
* `PaperLib.Combinatorics.SeparationSystem.ProfileUncrossing`: bundled `Combinatorics.ProfileOf` (`emptyProfile`, `induce`, `IsRegular`, `IsClosed`, `IsHereditarilyClosed`, `IsRobust`), distinguishing (`Distinguishes`, `Distinguishable`, `EfficientlyDistinguishes`, `EfficientlyDistinguishesSet`), the corner-uncrossing lemma (`efficientlyDistinguishes_corner_of_lt`, Lemma 3.6 of Diestel--Hundertmark--Lemanczyk), and the `Set (Fin 3)` benchmark (`finThreeSubmodularUniverse`).

### Paper Modules (`Papers/arxiv_2309_06954`)

* [`Papers/arxiv_2309_06954.lean`](Papers/arxiv_2309_06954/): root export module.
* [`Papers/arxiv_2309_06954/CornerMap.lean`](Papers/arxiv_2309_06954/CornerMap.lean): partial corner maps (`CornerMap`, `CornerMap.ofExistsIsLUB`, `CornerMap.ofComparable`), dual meets (`MeetDefined`, `meet`), profiles/orderliness/closedness for corner maps, and separation distinguishing (`Distinguishes`, `DistinguishesAll`).
* [`Papers/arxiv_2309_06954/Regularization.lean`](Papers/arxiv_2309_06954/Regularization.lean): essential cores (`IsEssential`, `essentialCore`), regularization (`Regularization`, `CornerMap.regularization`), Section 4 preservation/reflection lemmas (`lem_regularization`, `lem_treeSet_in_regularization`, `induceRegularizationInterOrderIso`, `lem_regularization_summary`), and concrete `Set (Fin 3)` non-regular benchmark (`finThreePrincipalClosedProfile_spec`).
* [`Papers/arxiv_2309_06954/EquivalenceClasses.lean`](Papers/arxiv_2309_06954/EquivalenceClasses.lean): universe subsystem corner maps (`CornerMap.ofSubsep`, `subsepPull`, `subsepPush`, `IsUniverseOrderly`), equivalence-class map `f_P` (`profileMap`, `profileMapHom`, `lem_maphom`), weak submodularity (`CornerMap.IsWeaklySubmodular`, `prop_leqequiv`), good separating tree set (`Separates`, `goodTreeSet`, `lem_separated_by_good_seps`), and universe-subsystem counterparts.
* [`Papers/arxiv_2309_06954/AbstractTangleTree.lean`](Papers/arxiv_2309_06954/AbstractTangleTree.lean): greatest preimages and representative lifts (`lem_biggest_equivalent`, `greatestPreimage`, `repMap`, `repTreeSet`, `cor_repTreeSet_iso`), abstract tangle-tree theorem (`thm_abstract_cornerMap`, `thm_abstract`), Section 4 non-regular corollary (`cor_nonregular_abstract`, `cor_nonregular_abstract_universe`), and concrete `Set (Fin 3)` benchmark (`concrete_abstract_theorem_nonvacuous`).
* [`Papers/arxiv_2309_06954/PointedSubuniverse.lean`](Papers/arxiv_2309_06954/PointedSubuniverse.lean): orderliness of exact-order and bounded-order subsystems (`exactOrderSeps`, `lem_orderly`, `lem_orderly_ordSubsys`), induced profiles and fibers (`inducedProfiles`, `maxProfileTree`, `fiberProfiles`), pointed subuniverse `U_P` (`pointedSubuniverse`, `restrictSubuniv`, `isClosed_restrictPointed`), and restriction of fiber distinguishing (`lem_may_restrict_to_pointedSubuniverse`).
* [`Papers/arxiv_2309_06954/TangleTree.lean`](Papers/arxiv_2309_06954/TangleTree.lean): inductive union (`stepUnion`), inductive tree-set and maximal-element step lemmas (`lem_step_treeSet`, `lem_step_maximal`), inductive sequence `levelSeq`, and repaired main theorems (`thm_main_with_rem_hereditary`, `thm_main`, `rem_main_maximal`, `thm_main_of_isOrderBoundedChainClosed`).
* [`Papers/arxiv_2309_06954/Counterexamples.lean`](Papers/arxiv_2309_06954/Counterexamples.lean): counterexample to Section 5 induced-closedness (`natShiftSubmodularUniverse`, `section5_induced_closed_counterexample`) and infinite non-vacuity benchmark (`natTrivSubmodularUniverse`, `thm_main_infinite_nonvacuous`).
* [Formalization Notes](#formalization-notes): formal log of the Section 5 induced-closedness discrepancy and its formalized counterexample and repairs.

## Source-to-Lean Correspondence

| Source item (`limitclosedprofiles.tex`) | Lean declaration(s) in `Papers.arxiv_2309_06954` |
| :--- | :--- |
| Section 2 preliminaries (L117--141) | `Combinatorics.{SeparationOrder,SeparationLattice,SubmodularUniverse,ProfileOf}` |
| `f_P` & Lemma 3.1 (L145--153) | `profileMap`, `profileMapHom`, `lem_maphom`, `lem_maphom_universe` |
| Weak submodularity & Proposition 3.2 (L155--162) | `CornerMap.IsWeaklySubmodular`, `prop_leqequiv`, `prop_leqequiv_universe` |
| `Separates` & `T(S, P)` (L166--169) | `Separates`, `goodTreeSet`, `isRegularTreeSet_goodTreeSet` |
| Orderly (`L171`) & Lemma 3.3 (L174--179) | `CornerMap.IsOrderly`, `IsUniverseOrderly`, `lem_separated_by_good_seps` |
| Lemma 3.4 (L181--189) | `lem_biggest_equivalent`, `lem_biggest_equivalent_universe` |
| Representative map `m_o`, `\hat{T}`, Corollary 3.5 (L190--199) | `repMap`, `repTreeSet`, `cor_repTreeSet_iso`, `cor_repTreeSet_iso_universe` |
| Theorem 3.6 (L201--208) | `thm_abstract_cornerMap`, `thm_abstract` |
| Corner map & examples (L221--237) | `CornerMap`, `CornerMap.ofSubsep`, `CornerMap.ofExistsIsLUB`, `CornerMap.ofComparable` |
| Corner-map profiles & subsystem bridges (L242--250) | `CornerMap.{IsProfile,IsOrderly,IsClosed}`, `isProfile_ofSubsep_iff`, `isClosed_ofSubsep_of_isClosedProfile`, `isOrderly_ofSubsep_iff` |
| Essential core & regularization (L255--259) | `IsEssential`, `essentialCore`, `Regularization`, `CornerMap.regularization` |
| Lemma 4.5 (L261--305) | `lem_regularization` |
| Lemma 4.6 (L310--321) | `lem_treeSet_in_regularization`, `exists_le_maximal_inter_image_val` |
| Lemma 4.7 (L325--329) | `lem_regularization_summary` |
| Corollary 4.8 (L337--348) | `cor_nonregular_abstract`, `cor_nonregular_abstract_universe` |
| Theorem 5.1 & Remark 5.2 (L353--359, L484--487) | `thm_main_with_rem_hereditary`, `thm_main`, `rem_main_maximal`, `thm_main_of_isOrderBoundedChainClosed` |
| `P_k`, `Q_P`, `N_P`, `U_P` (L362, L377--379) | `inducedProfiles`, `fiberProfiles`, `maxProfileTree`, `pointedSubuniverse`, `section5_induced_closed_counterexample` |
| Lemma 5.3 (L382--402) | `exactOrderSeps`, `lem_orderly_ord_eq`, `lem_orderly`, `lem_orderly_ordSubsys` |
| Lemma 5.4 (L406--445) | `lem_may_restrict_to_pointedSubuniverse_equiv`, `lem_may_restrict_to_pointedSubuniverse` |
| Lemmas 5.5--5.6 (`T_{k+1}` step & maximal-element lemmas, L450--482) | `stepUnion`, `lem_step_treeSet`, `lem_step_maximal` |

## Formalization & Presentation Notes

* **Nonnegative integer order functions** (`limitclosedprofiles.tex`, L118, L131, L375): while L118 writes "values in the integers", Section 2 defines profiles for `k ∈ ℕ` (`ord s < k`) and L375 states that the only `0`-profile is `∅`. `Combinatorics.SubmodularUniverse` models `ord : U → ℕ`.
* **Indices in Proposition 3.2 proof** (L161): the proof prose swaps `f_P^{-1}(A)` and `f_P^{-1}(B)`; the statement itself holds verbatim (`prop_leqequiv`).
* **Context hypotheses in Lemma 3.4** (L180--182): L182 omits orderliness and `t ≠ ∅, t ≠ P` (`t ∈ T` for a regular tree set `T`) from the lemma text, though the preceding paragraph (L180) and proof (L185, L188) supply them; `lem_biggest_equivalent` states them explicitly.
* **Nonempty chains and orientation convention** (L246, L272, L318): chain closedness quantifies over nonempty chains `D.Nonempty` (matching L185 and L276 since nonempty regular separation posets have no bottom element `⊥`), and L318's remark matches Diestel's permissive orientation convention while Section 2 (L129, L135) uses strict orientations; Lemma 4.6 holds under both.
* **Subsystem notation in Section 5** (L382): L382 refers to the `≤ k`-separations of `U_P` as `S_k` rather than `S_{k+1}`; both `exactOrderSeps U k` (`ord s = k`) and `ordSubsys U (k + 1)` (`ord s ≤ k`) are proved orderly in `lem_orderly` and `lem_orderly_ordSubsys`.
* **Pairwise vs pairwise-distinguishable in Theorem 5.1** (L354, L137, L486): `thm_main` does not even require pairs of profiles in `Ps` to be pairwise distinguishable (efficiently distinguishing all distinguishable pairs in `Ps`), while `thm_main_infinite_nonvacuous` and `section5_induced_closed_counterexample` also witness pairwise distinguishability.

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using scoped `lake build`, `lake exe runLinter`, `lake exe module-system`, and `lake exe axioms --module`.

## Formalization Notes

This document records mathematical discrepancies identified during the Lean 4 formalization of Ann-Kathrin Elm and Hendrik Heine, *Limit-closed Profiles* (`arXiv:2309.06954v1`, `limitclosedprofiles.tex`).

### 1. Induced Closedness and Least Element in Section 5 (`limitclosedprofiles.tex:378--379, 416`)

* **Compiled source claims**:
  - `limitclosedprofiles.tex:378`: asserts that `U_P` is a universe closed under taking infima and suprema of chains of bounded order, and that as a result the set of `≤ k`-separations of `U_P` is closed under taking suprema of chains of bounded order.
  - `limitclosedprofiles.tex:379`: concludes from L378 that every profile in `\mathcal{Q}_P` induces a closed `(k + 1)`-profile of `U_P`.
  - `limitclosedprofiles.tex:416` (within the proof of Lemma 5.4): invokes Lemma 3.4 on the set `X` of `≤ k`-separations sharing the image `f_{\mathcal{Q}_P}(r)` to obtain a smallest element `s ∈ X` (which relies on the profiles in `\mathcal{Q}_P` being closed, as well as the dual order-theoretic closure condition).
* **Discrepancy**: In a general submodular universe `U` (`Combinatorics.SubmodularUniverse`), the supremum in `U` of an increasing chain of separations of order `< k + 1` can have order strictly greater than `k` (even when `U` itself is complete, such as `Set ℕ`). Consequently:
  1. `U_P` need not be closed under taking suprema of chains of bounded order (`IsOrderBoundedChainClosed`);
  2. an induced `(k + 1)`-profile in `\mathcal{Q}_P` of a closed `k'`-profile (`k' > k + 1`) need not be closed;
  3. the equivalence class `X` at L416 need not admit a minimal or least element.
* **Formalized counterexample**: `Papers.arxiv_2309_06954.section5_induced_closed_counterexample` (in [`Counterexamples.lean`](Papers/arxiv_2309_06954/Counterexamples.lean), under standard Lean axioms) constructs the concrete submodular universe `natShiftSubmodularUniverse` on `Set ℕ` (with order function `natShiftOrd` taking values in `{0, 1, 2}`) and the countably infinite family `natCounterPs` of pairwise distinguishable, regular, robust, closed `3`-profiles. At `k = 1`, for `P = (natPointProfile 1).induce 1` and `T₁ = {{0}, {n | 1 ≤ n}}`:
  - `N_P = {{0}}` and `(pointedSubuniverse N_P : Set (Set ℕ)) = Set.univ`,
  - `(natPointProfile 1).induce 2 ∈ fiberProfiles natCounterPs 1 P` fails to be closed (witnessed by the chain `E_N = {2, 4, ..., 2(N + 1)}` of order `1` whose union has order `2`),
  - `pointedSubuniverse N_P` fails `IsOrderBoundedChainClosed`, and
  - the fiber equivalence class `X` of `r = {1}ᶜ` distinguishes profiles in `fiberProfiles natCounterPs 1 P` yet has neither a minimal nor a least element.
* **Formalized repairs**: All Section 5 results (`lem_may_restrict_to_pointedSubuniverse`, `thm_main_with_rem_hereditary`, `thm_main`, `rem_main_maximal`, and `thm_main_of_isOrderBoundedChainClosed`) are proved in [`PointedSubuniverse.lean`](Papers/arxiv_2309_06954/PointedSubuniverse.lean) and [`TangleTree.lean`](Papers/arxiv_2309_06954/TangleTree.lean) under either of two sufficient conditions:
  1. assuming every `P ∈ \mathcal{P}` is hereditarily closed (`ProfileOf.IsHereditarilyClosed`, i.e., every induced profile `P.induce l` for `l ≤ P.order` is closed); or
  2. assuming the ambient submodular universe satisfies `SubmodularUniverse.IsOrderBoundedChainClosed U` alongside `P.IsClosed` (which automatically yields `P.IsHereditarilyClosed` via `ProfileOf.IsClosed.isHereditarilyClosed_of_isOrderBoundedChainClosed`).
  (Whether Theorem 5.1 as literally stated at L353--355 holds under `P.IsClosed` alone without either strengthening via an unrelated construction is not settled by Section 5's inductive proof.)
