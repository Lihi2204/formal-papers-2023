# Completion Under Strong Homotopy Cokernels

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Enrico M. Vitale's paper *Completion under strong homotopy cokernels*,
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *Completion under strong homotopy cokernels*
- **Author(s)**: Enrico M. Vitale
- **Copyright**: Copyright © 2024 Enrico M. Vitale (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.00279 (`arXiv:2310.00279v1`); DOI: https://doi.org/10.70930/tac/p06rr0xs; Theory and Applications of Categories
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes Sections 2–5 of `arXiv:2310.00279` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero additional axioms or conditional external hypotheses:

1. **Categories with nullhomotopies and reduced interchange (Section 2)**:
   Structures of nullhomotopies on a category (`CategoryTheory.NullhomotopyStructure`), the
   initial-object structure $\Theta_*$ (`ofIsInitial`, `ofInitial`), the diagonal nullhomotopy
   structure $\Theta_\Delta$ on `Arrow A` and its adjunction-triple / (co)preradical comparisons,
   2-categorical nullhomotopy structures relative to zero morphisms or a zero object
   (`ofBicategoryZero`, `ofBicategoryZeroObject`), morphisms and 2-morphisms of categories with
   nullhomotopies (`NullhomotopyFunctor`, `NullhomotopyNatTrans`), the strict 2-category
   `NullhomotopyCat`, the canonical embedding $\Gamma: (\mathcal{A}, \Theta_*) \to
   (\mathrm{Arr}(\mathcal{A}), \Theta_\Delta)$, and the reduced interchange axiom
   `IsReducedInterchange`.
2. **Homotopy cokernels and $\Theta$-strong colimits (Section 3)**:
   Homotopy cokernels and strong homotopy cokernels (`IsHomotopyCokernel`,
   `IsStrongHomotopyCokernel`), $\Theta$-orthogonality, cocomma universal property of
   $(\mathrm{Arr}(\mathcal{A}), \Theta_\Delta)$ (`isStrongHomotopyCokernel_gamma`,
   `arrow_exists_isStrongHomotopyCokernel`), natural nullhomotopies (`NaturalNullhomotopy`),
   $\Theta$-strong colimits (`IsStrongColimit`), $\Theta$-strong initial objects (`IsStrongInitial`),
   $\Theta$-strong pushouts, and $\Theta$-strong finite colimits in $(\mathcal{A}, \Theta_*)$ and
   $(\mathrm{Arr}(\mathcal{A}), \Theta_\Delta)$.
3. **Universal completion of $(\mathcal{A}, \Theta_*)$ along $\Gamma$ (Section 4)**:
   For any category $\mathcal{A}$ with finite colimits, category with nullhomotopies
   $(\mathcal{B}, \Theta)$ satisfying reduced interchange, and functor $\mathcal{F}: \mathcal{A}
   \to \mathcal{B}$ sending finite colimits to $\Theta$-strong colimits whose arrow images admit
   strong $\Theta$-homotopy cokernels, construction of the essentially unique extension
   $\widehat{\mathcal{F}} : (\mathrm{Arr}(\mathcal{A}), \Theta_\Delta) \to (\mathcal{B}, \Theta)$
   (`arrowExt`, `propExt`) sending $\Theta_\Delta$-homotopy cokernels to strong $\Theta$-homotopy
   cokernels and finite colimits to $\Theta$-strong colimits, together with the hom-category
   equivalence `propEquiv : HoCokCat A Θ ≌ ColimCat A B` and the non-independence results on
   identity homotopy cokernels, strong pushouts, and adjunction triples.
4. **Dual completion along $\Lambda$, normalization/denormalization, and 2-categorical structure
   (Section 5)**:
   The dual terminal structure $\Theta_*$, embedding $\Lambda: (\mathcal{A}, \Theta_*) \to
   (\mathrm{Arr}(\mathcal{A}), \Theta_\Delta)$, $\Theta$-strong limits (`IsStrongLimit`), the dual
   universal extension $\widetilde{\mathcal{F}}$ (`arrowExtDual`, `propExtDual`), normalization
   $\mathcal{K} : \mathrm{RG}(\mathcal{A}) \to \mathrm{Arr}(\mathcal{A})$ and denormalization
   $\mathcal{D} : \mathrm{Arr}(\mathcal{A}) \to \mathrm{RG}(\mathcal{A})$ in additive categories
   with kernels, canonical 2-isomorphisms $\widehat{\Gamma'} \cong \mathcal{D} \cong
   \widetilde{\Lambda'}$, unique internal groupoid structures on reflexive graphs in preadditive
   categories with pullbacks ($\mathrm{Grpd}(\mathcal{A}) \cong \mathrm{RG}(\mathcal{A})$), and
   transported strict 2-category structures on `ReflGraphTwoCat A` and `ArrowTwoCat A` extending
   $\Theta_\Delta$ via zero-morphism 2-cells.

## Module & Source Correspondence Map

| Module | Contents & Source Labels (`main.tex`) |
|:--- |:--- |
| `NullhomotopyCat.lean` | `\label{DefNullHom}`, `\label{ExNullHom}` (1)–(3), `\label{Rem2Cat}`: `ofIsInitial`, `ofInitial`, `arrowAdjunctionTriple`, `ofBicategoryZero`, `NullhomotopyFunctor`, `NullhomotopyNatTrans`, `NullhomotopyCat`. |
| `ReducedInterchange.lean` | `\label{ExFunctNullHom}`, `\label{ExRedInter}` (1)–(3): `gammaFunctor`, `gamma`, `IsReducedInterchange` and instances for arrow categories, initial structures, and idempotent (co)monads. |
| `HomotopyCokernel.lean` | `\label{DefHKer}`, `\label{RemNofCof}` (1)–(4), `\label{RemCofCompl}` (1)–(3), `\label{TextCofArr}`: `homotopyCokernelMap`, `strongHomotopyCokernelMapNullhomotopy`, `isStrongHomotopyCokernel_gamma`, `arrow_isStrongHomotopyCokernel_of_isPushout`, `arrow_exists_isStrongHomotopyCokernel`. |
| `StrongColimit.lean` | `\label{DefNatNull}`, `\label{RemColimNull}` (1)–(3), `\label{ExTrivCof}`: `NaturalNullhomotopy`, `IsStrongColimit`, `IsStrongInitial`, `isStrongColimit_pushoutCocone_iff`, `isStrongHomotopyCokernel_of_isStrongInitial`. |
| `StrongColimitTransfer.lean` | `\label{PropEnrLimArr}` (1)–(3): `isStrongColimit_ofInitial`, `hasFiniteColimits_arrow`, `isStrongColimit_arrow`, `instPreservesFiniteColimitsGammaFunctor`. |
| `ArrowExtension.lean` | `\label{PropExt}` (Steps 1–3, extension and uniqueness): `PreservesHomotopyCokernels`, `SendsHomotopyCokernelsToStrong`, `arrowExt`, `gammaCompArrowExtIso`, `arrowExtIsoOfPreservesHomotopyCokernels`, `existsUnique_arrowExt_iso`. |
| `ArrowExtensionColimits.lean` | `\label{PropExt}` (Steps 4–7, strong homotopy cokernels, strong finite colimits, and bundled theorem): `arrowExt_sendsHomotopyCokernelsToStrong`, `arrowExt_isPushout_of_isPushout`, `arrowExt_isStrongPushout_of_isPushout`, `arrowExt_isStrongColimit`, `arrowExt_preservesFiniteColimits`, `propExt`. |
| `HomCategoryEquivalence.lean` | `\label{TextPropEquiv}`, `\label{TextIndHyp}`: `ColimCat`, `HoCokCat`, `restrictGammaFunctor`, `extendGammaFunctor`, `propEquiv`, `exists_isStrongHomotopyCokernel_of_id_and_strongPushouts`, `adjunctionTriple_strongPushouts_and_strongHomotopyCokernels`. |
| `Normalization.lean` | `\label{TextDual}`, `\label{TextPreDen}`: `ofIsTerminal`, `ofTerminal`, `lambdaFunctor`, `lambda`, `IsStrongLimit`, `IsStrongTerminal`, `arrowOpEquiv`, `normalizationFunctor`, `reflGraphNullhomotopyStructure`, `normalization`, `gammaPrimeFunctor`, `lambdaPrimeFunctor`. |
| `Denormalization.lean` | `\label{TextCof=Nof}`: `denormalizationFunctor`, `denormalization`, `arrowEquivInternalReflGraph`, `denormalizationCompNormalizationIso`, `normalizationCompDenormalizationIso`, `denormalization_isStrongHomotopyCokernel_and_kernel`. |
| `ArrowExtensionDual.lean` | `\label{TextDual}`: `PreservesHomotopyKernels`, `SendsHomotopyKernelsToStrong`, `isStrongLimit_ofTerminal`, `isStrongLimit_arrow`, `instPreservesFiniteLimitsLambdaFunctor`, `arrowExtDual`, `propExtDual`. |
| `DenormalizationExtension.lean` | `\label{TextCof=Nof}`: `preservesHomotopyCokernels_of_equivalence`, `preservesHomotopyKernels_of_equivalence`, `arrowExtGammaPrimeIsoDenormalization`, `arrowExtDualLambdaPrimeIsoDenormalization`, `arrowExtGammaPrimeIsoArrowExtDualLambdaPrime`. |
| `InternalGroupoid.lean` | `\label{Text2catStr}` (first part): `denormInternalCategory`, `denorm_isInternalGroupoid`, `reflGraphComp`, `reflGraphInv`, `reflGraph_isInternalGroupoid`, `InternalGroupoidCat`, `InternalNatTrans`, `internalGroupoidEquivReflGraph`. |
| `InternalGroupoidTwoCat.lean` | `\label{Text2catStr}` (second part): `ReflGraphTwoCat`, `ReflGraphTwoCell`, `ArrowTwoCat`, `ArrowTwoCell`, `denormTwoCellEquiv`, `normTwoCellEquiv`, `arrowTwoCatNullhomotopyIso`, `reflGraphTwoCatNullhomotopyIso`, `exists_nontrivial_internalGroupoidTwoCat`. |
