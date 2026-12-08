# Domain Theory in Constructive and Predicative Univalent Foundations (`arXiv:2301.12405v8`)

> This formalization is of v8 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Chapter 5, Section 5.2.3 (`mainmatter/applications.tex`, lines 865–869 in `arXiv:2301.12405v8`, remark immediately preceding Theorem 5.2.13 (Computational adequacy))**:
   - **Source statement**: To illustrate that the converse to soundness fails for arbitrary PCF terms, the remark states that `⟦k zero⟧ = ⟦k (succ (pred zero))⟧` while neither `k zero` nor `k (succ (pred zero))` reduces to the other in the reflexive-transitive small-step closure.
   - **Note**: By Definition 5.2.4 (`pred 0̲ ▷' 0̲`) and the Scott interpretation of `pred` (`0 ↦ 0`), `⟦pred zero⟧ = η(0)` and hence `⟦succ (pred zero)⟧ = η(1) ≠ η(0) = ⟦zero⟧`. Evaluating both constant functions at `⊥ : ⟦ι⟧` gives `⟦k zero⟧(⊥) = η(0) ≠ η(1) = ⟦k (succ (pred zero))⟧(⊥)`, so the two denotations are unequal (`Papers.arxiv_2301_12405.pcf_denote_k_zero_ne_k_succ_pred_zero` in `Papers/arxiv_2301_12405/PCF.lean`).
   - **Resolution**: Reversing the order of `succ` and `pred` to `k (pred (succ zero))` yields `⟦k zero⟧ = ⟦k (pred (succ zero))⟧` while neither `k zero ▷* k (pred (succ zero))` nor `k (pred (succ zero)) ▷* k zero` holds, since small-step reductions do not reduce inside the argument of `k` (`Papers.arxiv_2301_12405.pcf_soundness_not_converse` in `Papers/arxiv_2301_12405/PCF.lean`).

## Source & Attribution

- **Title**: *Domain Theory in Constructive and Predicative Univalent Foundations*
- **Author(s)**: Tom de Jong
- **Copyright**: Copyright © 2023 Tom de Jong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.12405 (`arXiv:2301.12405v8`); arXiv cs.LO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundational Notes

This directory formalizes Chapters 2–6 of Tom de Jong's monograph *Domain Theory in Constructive and Predicative Univalent Foundations* (`arXiv:2301.12405v8`; Chapter 1 is an informal overview whose numbered technical statements reappear in full in Chapters 2–6). Every module compiles without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2301_12405`.

Because Lean 4's ambient type theory has an impredicative `Prop` sort with proof irrelevance (hence uniqueness of identity proofs on `=`) while `Type u` is cumulative-free and predicative across universe levels `u`, three foundational conventions keep every statement faithful and non-vacuous:

1. **Universe-parametric predicativity (`v` vs `u`) and constructive Taboo/resizing equivalences**: The monograph tracks completeness with respect to a fixed index universe `v` (`IsVdcpo.{v, u}`, `Lifting.{v, u}`, `Powerset.{t, u}`, `IsDeltaComplete.{v, u}`, `IsVSupLattice.{v, u}`). Since `{ P : Type v // Subsingleton P }` lacks propositional extensionality in Lean 4 without univalence, `Omega.{v}` is modeled as `ULift.{v + 1, 0} Prop` (`FoundationsBasic.lean`). Constructive equivalences with `(weak) excluded middle`, `LPO`, and propositional resizing (`ExcludedMiddleType`, `WeakExcludedMiddleType`, `LPOType`, `PropositionalResizingData`, `OmegaResizingData`, `OmegaNotNotResizingData`) and core reverse-mathematics reductions (`SmallTypeData`, `SectionRetract`, `ShulmanChain`) are proved constructively at the explicit data/witness level without collapsing constructive distinctions via `Classical.em` or `Prop` impredicativity; localized `Classical.choice`/`by_contra` or `Omega.{v}`'s `Prop` wrapping is confined to `Prop`-level `Small.{v}` transfers (`strictlyBelow_powerset_iff` for `Y : Type u`, `propositionalResizing_of_omegaResizing`, `propositionalResizing_of_small_setQuot_two`, `covered_small_resizing`) and the `OrdV`/`Ordinal.{v}` bridges (`instIsWellOrderWellOrderedType`, `ordV_hasSup_of_*`).
2. **Tarski univalence**: Since Russell-style univalence on all of `Type u` is refuted by UIP (`not_isUnivalentTarski_id`), univalence results in Section 2.8 and Section 2.9 are stated on Tarski universes `(U, τ : U → Type u)` (`IsUnivalentTarski τ`, matching the monograph's Section 2.1 discussion of Tarski vs Russell universes) with explicit `TarskiPathSpaceCode` / `TarskiSigmaCode` closure hypotheses in `funext` derivations, non-vacuously instantiated on `(Omega.{u}, Omega.El)` (`omega_propExt_and_funExt`, `omega_depFunExt`, `isEmbeddingMap_omegaLift`). As shown in `not_isUnivalentTarski_universal` and `not_tarskiSmall_omegaNotNot_of_isUnivalentTarski`, Lean 4 UIP prevents any univalent Tarski universe from classifying all of `Type v` or `OmegaNotNot.{v}`, so Section 6.2.4's `Trunc`-elimination characterizations (`unspecified_nontrivial_small_iff_omegaNotNotResizing`, `unspecified_positive_small_iff_omegaResizing`) are stated directly via `Small.{v}` (`Prop`).
3. **Existential universe quantification in Chapter 6**: Since Lean 4 lacks first-class existential quantification over universe levels, the Chapter 6 (§6.2) biconditionals existentially quantify over `X : Type (v + 1)` (matching the universe of `Omega.{v}` and `OmegaNotNot.{v}`), while every forward implication is separately proved for arbitrary `X : Type u` (`omegaNotNotResizing_of_nontrivial_small`, `omegaResizing_of_positive_small`, `weakExcludedMiddle_of_nontrivial_decEq`, `excludedMiddlePropIn_of_positive_notNotStableEq`, `excludedMiddlePropIn_of_positive_decEq`, and the corresponding `unspecified*` theorems).

Canonical upstream carriers from `Mathlib` and `PaperLib` are reused and bridged throughout, including `Trunc`, `Small`, `Part`, `Antisymmetrization`, `GaloisConnection`, `WType`, `DWType`, `SimpleType`, `Ordinal`, `OmegaCompletePartialOrder`, `ScottContinuous`, `Order.IsDirectedComplete`, `Order.WayBelow`, `IsCompactElement`, `Order.IsContinuousPreorder`, `Order.IsAlgebraicPreorder`, and `Order.IsScottRetract`.

## Section-to-Module Mapping

| Source Chapter / Section | Module | Summary of Formalized Content |
|:--- |:--- |:--- |
| Ch. 2, §§2.1–2.6 | `Papers/arxiv_2301_12405/FoundationsBasic.lean` | Universe lifting, `ap`/`transport`, equivalences, subsingletons, `Omega.{v}`, Hedberg's lemma, propositional & function extensionality, embeddings, retracts, `Trunc`, images, surjections, and Kraus–Escardó–Coquand–Altenkirch factorization |
| Ch. 2, §§2.7–2.10 | `Papers/arxiv_2301_12405/LogicAndResizing.lean` | `Powerset.{t, u}`, decidability, Hedberg's theorem, semidecidability, `(W)EM` equivalences, `LPO`, choice, Tarski univalence, smallness, Shulman's retract smallness theorem, and resizing axioms |
| Ch. 2, §§2.11–2.12 | `Papers/arxiv_2301_12405/QuotientsAndWTypes.lean` | Voevodsky truncations, set quotients (`SetQuot`), set replacement vs small set quotients, `WType` & `DWType` bridges, `Π`-compactness, and Hugunin's decidable equality theorem |
| Ch. 3, §§3.1–3.3 & §3.5 | `Papers/arxiv_2301_12405/BasicDcpo.lean` | `IsVdcpo.{v, u}`, local smallness, `ω`-completeness, `VScottHom`, strict maps, semidirected & subsingleton suprema, products, exponentials, and Kleene's least fixed point theorem |
| Ch. 3, §3.4 | `Papers/arxiv_2301_12405/Lifting.lean` | Flat pointed `ℕ_⊥` and `LPO`, Escardó–Knapp `Lifting.{v, u}` monad & `Part` equivalence, free pointed `v`-dcpo & free subsingleton-complete poset universal properties, and `LiftingPoset` |
| Ch. 3, §3.6 | `Papers/arxiv_2301_12405/Bilimits.lean` | Deflations, embedding-projection pairs (`EpPair`), directed diagrams (`EpDiagram`), `DcpoBilimit`, limit-colimit coincidence, local smallness preservation, and `ℕ`-chain constructors |
| Ch. 4, §§4.1–4.6 | `Papers/arxiv_2301_12405/ContinuousDcpo.lean` | `VWayBelow`, `IsVCompact`, Kuratowski finite subsets, `VInd`, continuous, pseudocontinuous (via `Antisymmetrization`), and algebraic `v`-dcpos, interpolation, and Scott retracts |
| Ch. 4, §§4.7–4.9 | `Papers/arxiv_2301_12405/SmallBases.lean` | `SmallBasis`, `SmallCompactBasis`, retract closure, local smallness of exponentials, compact bases for `Omega`/`Lifting`/`Powerset`, and resizing characterization for `Lifting P` |
| Ch. 4, §§4.10–4.11 | `Papers/arxiv_2301_12405/IdealCompletion.lean` | `AbstractBasis`, `RoundedIdeal`, reflexive abstract bases, mediating maps, `Dyadic` ideal completion (continuous with no compact elements), and small-basis representation theorems |
| Ch. 4, §4.12 & §§4.13.1–4.13.2 | `Papers/arxiv_2301_12405/BilimitAndCompactBases.lean` | Structurally continuous/algebraic bilimits, `bilimitSmallBasis` / `bilimitSmallCompactBasis`, single step functions, directification, and `expSmallCompactBasis` |
| Ch. 4, §4.13.3 | `Papers/arxiv_2301_12405/ExponentialSmallBases.lean` | Finite-join-closed small bases, `v`-sup-completeness of rounded ideal completions, and small bases on exponentials via Scott continuous retracts |
| Ch. 5, §5.1 | `Papers/arxiv_2301_12405/ScottDInfinity.lean` | Scott's `D_∞` model of the untyped `λ`-calculus in `Type 1`, self-exponential isomorphism `D_∞ ≅ D_∞^{D_∞}`, nontriviality, small compact basis, and structural algebraicity |
| Ch. 5, §5.2 | `Papers/arxiv_2301_12405/PCF.lean` | Combinatory PCF on `SimpleType`, small-step operational semantics, predicative Scott model, soundness, Tait–Streicher logical relation, computational adequacy, and semidecidability |
| Ch. 6, §§6.1–6.2 & §6.3.1 | `Papers/arxiv_2301_12405/PredicativityPosets.lean` | `IsDeltaComplete`, `StrictlyBelow`, positivity, retract derivations of resizing & `(W)EM`, single-universe Tarski & Pataraia theorems, and the `Lifting P` infima counterexample |
| Ch. 6, §§6.3.2–6.4 | `Papers/arxiv_2301_12405/OrdinalsAndSubsets.lean` | Well-order simulations, `OrdV` & `Ordinal.{v}` suprema via set quotients and set replacement, failure of large Tarski/Pataraia on `Ordinal.{v}`, `v`-covered subsets, and family-subset equivalence |

## Related formalizations

- **Companion Rocq/Coq/Agda formalization (Tom de Jong)** ([https://github.com/UniMath/UniMath/graphs/contributors](https://github.com/UniMath/UniMath/graphs/contributors)) — Original Rocq/Coq/Agda formalization referenced in arXiv:2301.12405; this Lean 4 package is an independent AI-generated formalization from the paper.
