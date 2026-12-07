# Formalization of *Dilatations of categories* (`arXiv:2305.11303v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Arnaud Mayeux's preprint *"Dilatations of categories"* (`arXiv:2305.11303v2`, `Dil_Cat_12112024arxiv.tex`). All definitions, sound facts, propositions, theorems, corollaries, examples, and counterexamples are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms. Two compiled propositions—Proposition 3.15 (`Dil_Cat_12112024arxiv.tex:766-822`, where items (1) and (4) hold unconditionally and items (2), (3), (5), and (6) fail) and Proposition 5.1 (`Dil_Cat_12112024arxiv.tex:921-926`)—are refuted by formal counterexamples under all standing hypotheses (no subsequent results in the paper depend on either proposition; see [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Dilatations of categories*
- **Author(s)**: Arnaud Mayeux
- **Copyright**: Copyright © 2024 Arnaud Mayeux (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.11303 (`arXiv:2305.11303v2`); arXiv math.CT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Source Coverage (`Dil_Cat_12112024arxiv.tex`) | Key Contents |
| :--- | :--- | :--- |
| `Papers.arxiv_2305_11303.SievesAndLocalization` | §2.1–§2.2 (`496–559`), Facts 3.11, 3.17, 4.4 (`718–723`, `829–834`, `883–888`) | Sieves and cosieves, 4-rule sequence equivalence `PaperSeqRel` vs `W.Localization`, `wInv_comp_wInv`, universal property of localization |
| `Papers.arxiv_2305_11303.Defs` | §2.3 (`563–621`) | Arbitrary indexed `Center`, `{[N_i, d_i]}`-fractions (`IsDilFractionSeq`, `IsDilFraction`), `Dilatation` (Definition 2.13), faithful inclusion (Fact 2.14), smallness (Corollary 2.16) |
| `Papers.arxiv_2305_11303.BasicProperties` | §2.3 (`613–615`), §3 (`633–676`, `742–746`) | Canonical functor $\Theta$ and unique fractions (Proposition 3.1), bimorphism reflection (Fact 3.2), bimorphism property (Proposition 3.3), maximal sieves as localization (Fact 2.15), excitation inclusion (Proposition 3.5), subsieve functoriality (Fact 3.13) |
| `Papers.arxiv_2305_11303.UniversalProperty` | §3 (`680–764`) | Universe-polymorphic `CatOverReg`, Facts 3.7 and 3.8, universal property (Theorem 3.10), corepresentability (Proposition 3.12), subcollection functoriality (Proposition 3.14) |
| `Papers.arxiv_2305_11303.DoubleDilatation` | §3 (`766–853`) | Disjoint center sum `Center.sum`, `pushforwardCenter`, unconditional parts (1) and (4) of Proposition 3.15 (and conditional parts (3), (5), (6)), Proposition 3.18 on unions of sieves over shared denominators |
| `Papers.arxiv_2305_11303.DoubleDilatationCounterexample` | §3 (`766–822`) | Finite 4-object counterexample (`FourObjCat`) refuting parts (2), (3), (5), and (6) of Proposition 3.15 |
| `Papers.arxiv_2305_11303.Codilatations` | §4 (`857–913`) | `Cocenter`, `Codilatation`, canonical functor `upsilon`, faithful localization functor, regularity, and corepresentability (Proposition 4.5) |
| `Papers.arxiv_2305_11303.ExamplesAndErrata` | §5.0.1–§5.0.3 (`914–936`) | Universal property of localization via Theorem 3.10, faithful commutative-ring/semiring functor `ringToDilatationFunctor`, dilatations and codilatations of monoids |
| `Papers.arxiv_2305_11303.SemiringDilatationErrata` | §5.0.2, §5.0.4 (`919–930`, `939–941`) | Counterexample on `ℤ[X]` refuting Proposition 5.1 and showing a dilatation of a preadditive category need not admit a `Preadditive` structure making `Dilatation.theta` additive |
| `Papers.arxiv_2305_11303.SubcategoryCounterexample` | §5.0.5 (`943–972`, Fact 5.2) | Counterexample on `WalkingParallelPair` showing a faithful intermediate subcategory `SubcatD` of a localization need not be isomorphic to any dilatation |
| `Papers.arxiv_2305_11303` | Umbrella | Publicly re-exports all ten modules |

## Canonical Upstream Carriers Reused

- `CategoryTheory.Sieve`, `CategoryTheory.Presieve`, `Sieve.generate`, `Sieve.functorPushforward` (`Mathlib.CategoryTheory.Sites.Sieves.*`)
- `CategoryTheory.Cosieve`, `Cosieve.generate`, `Cosieve.functorPushforward`, `Cosieve.toSieveOp` (`PaperLib.CategoryTheory.Cosieve.Basic`)
- `CategoryTheory.MorphismProperty`, `IsMultiplicative`, `strictMap`, `map` (`Mathlib.CategoryTheory.MorphismProperty.*`)
- `CategoryTheory.Localization.Construction`, `MorphismProperty.Localization`, `MorphismProperty.Q`, `wIso`, `wInv` (`Mathlib.CategoryTheory.Localization.*`)
- `CategoryTheory.WideSubcategory`, `CategoryTheory.SingleObj`, `Preadditive (SingleObj α)`, `CategoryTheory.Functor.CorepresentableBy`, `CategoryTheory.Limits.WalkingParallelPair` (`Mathlib.CategoryTheory.*`)
- `RingTheory.Multicenter`, `RingTheory.Multicenter.Dilatation` (`PaperLib.RingTheory.Dilatation.Basic`)

## Formalization Notes

This section records statement discrepancies identified while formalizing Arnaud Mayeux's *"Dilatations of categories"* (`arXiv:2305.11303v2`, `Dil_Cat_12112024arxiv.tex`).

### 1. Iterated Dilatation Equivalence (Proposition 3.15, `Dil_Cat_12112024arxiv.tex:766-822`)

- **Compiled statement (`Dil_Cat_12112024arxiv.tex:766-787`)**: Given two centers $\{[N_i, d_i]\}_{i \in I}$ and $\{[N_j, d_j]\}_{j \in J}$ in $\mathcal{C}$ with $I' = I \sqcup J$, let $\mathcal{C}_1 = \mathcal{C}[\{(d_i)^{-1} \circ N_i\}_{i \in I}]$, $\mathcal{C}_{12} = \mathcal{C}[\{(d_i)^{-1} \circ N_i\}_{i \in I'}]$, and $\mathcal{C}_2 = \mathcal{C}_1[\{(\Theta(d_j))^{-1} \circ S^{\mathcal{C}_1}_{\Theta(N_j)}\}_{j \in J}]$ with canonical functors $\Theta : \mathcal{C} \to \mathcal{C}_1$, $\beta : \mathcal{C}_1 \to \mathcal{C}_2$, $\Theta' : \mathcal{C} \to \mathcal{C}_{12}$, and $\Phi : \mathcal{C}_1 \to \mathcal{C}_{12}$. Proposition 3.15 (`Dil_Cat_12112024arxiv.tex:766`, `arXiv:2305.11303v2`) proves (1) $\Phi \in \mathrm{Cat}_{\mathcal{C}_1}^{\{\Theta(d_j)\}_{j \in J}\text{-reg}}$ and (4) a unique $\alpha' : \mathcal{C}_2 \to \mathcal{C}_{12}$ with $\alpha' \circ \beta = \Phi$, and further claims (2) $\beta \circ \Theta \in \mathrm{Cat}_{\mathcal{C}}^{\{d_i\}_{i \in I'}\text{-reg}}$, (3) a unique $\alpha : \mathcal{C}_{12} \to \mathcal{C}_2$ with $\alpha \circ \Theta' = \beta \circ \Theta$, (5) $\alpha \circ \alpha' = \mathrm{id}$ and $\alpha' \circ \alpha = \mathrm{id}$, and (6) an isomorphism $\mathcal{C}_2 \cong \mathcal{C}_{12}$.
- **Discrepancy**: In the proof of (2) (`Dil_Cat_12112024arxiv.tex:791-794`), equation (3.2) applies Fact 2.14 twice to claim a faithful functor $\mathcal{C}_2 \to \mathcal{C}[\{d_i\}_{i \in I}^{-1}][\{[d_j]\}_{j \in J}^{-1}]$. While $\mathcal{C}_2 \to \mathcal{C}_1[\{\Theta(d_j)\}_{j \in J}^{-1}]$ and $\mathcal{C}_1 \to \mathcal{C}[\{d_i\}_{i \in I}^{-1}]$ are each faithful, localizing a faithful functor need not remain faithful, so $\mathcal{C}_1[\{\Theta(d_j)\}_{j \in J}^{-1}] \to \mathcal{C}[\{d_i\}_{i \in I}^{-1}][\{[d_j]\}_{j \in J}^{-1}]$ need not be faithful. Consequently, unconditional items (1) and (4) are proved (`Papers.arxiv_2305_11303.isRegOver_phiLeftFunctor`, `Papers.arxiv_2305_11303.prop_indu_existsUnique_alphaPrime`), and `doubleDilatationFunctor` ($\alpha'$) is always full (`instFullDoubleDilatationFunctor`) and essentially surjective (`instEssSurjDoubleDilatationFunctor`), giving parts (3), (5), and (6) whenever (2) holds (`prop_indu_comp_eq_id_of_isRegOver`); however, parts (2), (3), (5), and (6) fail unconditionally.
- **Formal counterexample (`Papers.arxiv_2305_11303.DoubleDilatationCounterexample`)**:
  - `Papers.arxiv_2305_11303.FourObjCat` has four objects `0, 1, 2, 3`, two distinct parallel morphisms `ax, ay : 0 ⟶ 1`, `ad : 1 ⟶ 2`, and `ag : 2 ⟶ 3` satisfying `ax ≫ ad ≠ ay ≫ ad` and `(ax ≫ ad) ≫ ag = (ay ≫ ad) ≫ ag`.
  - Taking singleton centers `m1Four` (`ad`, `generatedSieveOver ad`) and `m2Four` (`ag`, `generatedSieveOver ag`) satisfies all standing hypotheses (standing-hypothesis non-vacuity witness `Papers.arxiv_2305_11303.nonvacuity_doubleDilatation_counterexample`), yet `β ∘ Θ` separates `ax` and `ay` in $\mathcal{C}_2$ while inverting both `ad` and `ag` identifies them (`Papers.arxiv_2305_11303.not_isRegOver_doubleDilatation_fourObj`), ruling out any $\alpha$ (`Papers.arxiv_2305_11303.not_exists_alpha_doubleDilatation_fourObj`), faithfulness or a left inverse for $\alpha'$ (`Papers.arxiv_2305_11303.not_faithful_doubleDilatationFunctor_fourObj`, `not_exists_left_inverse_doubleDilatationFunctor_fourObj`), and any equivalence between $\mathcal{C}_2$ and $\mathcal{C}_{12}$ (`Papers.arxiv_2305_11303.not_nonempty_equiv_doubleDilatation_fourObj`).
- **Downstream impact**: None (no subsequent theorem or corollary in `Dil_Cat_12112024arxiv.tex` depends on Proposition 3.15).

### 2. Dilatations of Commutative Rings and Semirings (Proposition 5.1, `Dil_Cat_12112024arxiv.tex:921-929`)

- **Compiled statement (`Dil_Cat_12112024arxiv.tex:921-926`)**: For a commutative unital ring $A$ (and similarly a commutative semiring, `L929`) and a center $\{[M_i, a_i]\}_{i \in I}$ in the sense of `[M]`, viewing $A$ and $A[\{M_i / a_i\}_{i \in I}]$ as single-object categories $\mathcal{C}$ and $\mathcal{C}[\{M_i / a_i\}_{i \in I}]$, Proposition 5.1 (`Dil_Cat_12112024arxiv.tex:921`, `arXiv:2305.11303v2`) claims an identification of $\mathcal{C}$-functors $\mathcal{C}[\{(a_i)^{-1} \circ M_i\}_{i \in I}] = \mathcal{C}[\{M_i / a_i\}_{i \in I}]$.
- **Discrepancy**: The categorical dilatation $\mathcal{C}' = \mathcal{C}[\{(a_i)^{-1} \circ M_i\}_{i \in I}]$ is closed under categorical composition (corresponding to multiplication in $A[\{M_i / a_i\}_{i \in I}]$), but not under ring addition. The canonical functor $\Phi : \mathcal{C}' \to \mathcal{C}[\{M_i / a_i\}_{i \in I}]$ (`Papers.arxiv_2305_11303.ringToDilatationFunctor`) is proved well-defined over `SingleObj A` and faithful via typeclass inference (`instFaithfulRingToDilatationFunctor`), yet it is not full in general because sums of fractions need not lie in the multiplicative submonoid generated by $A$ and $\{M_i / a_i\}_{i \in I}$.
- **Formal counterexample (`Papers.arxiv_2305_11303.SemiringDilatationErrata`)**:
  - For the commutative unital ring `A = Polynomial ℤ` ($A = \mathbb{Z}[X]$), $I = \{\star\}$, `a = 2`, and `M = Ideal.span {2, Polynomial.X}` (`Papers.arxiv_2305_11303.intPolyMaMulticenter`, satisfying `2 ∈ M` and all standing hypotheses via standing-hypothesis non-vacuity witness `Papers.arxiv_2305_11303.nonvacuity_semiringDilatation_counterexample`), the element `intPolyTargetElem = (X / 2)^2 + 1 = (X^2 + 4)/4` in $A[\{M/2\}]$ is not in the range of `Papers.arxiv_2305_11303.ringToDilatationFunctor` (`Papers.arxiv_2305_11303.intPolyTargetElem_notMem_range_ringToDilatationFunctor`).
  - Hence `Papers.arxiv_2305_11303.ringToDilatationFunctor` is not full (`Papers.arxiv_2305_11303.not_full_ringToDilatationFunctor_intPoly`), and no functor—hence no equivalence of categories—commuting even up to natural isomorphism with the canonical functors from `SingleObj ℤ[X]` can be full (`Papers.arxiv_2305_11303.not_exists_full_functor_over_intPoly`, `Papers.arxiv_2305_11303.not_exists_equiv_over_intPoly`).
- **Downstream impact**: None (no subsequent theorem or corollary in `Dil_Cat_12112024arxiv.tex` depends on Proposition 5.1).
