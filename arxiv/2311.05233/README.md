# Modules over invertible 1-cocycles (`arXiv:2311.05233`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of José Manuel Fernández Vilaboa, Ramón González Rodríguez,
Brais Ramos Pérez, and Ana Belén Rodríguez Raposo, *Modules over invertible 1-cocycles*
(`arXiv:2311.05233`, single version submitted `2023-11-09`, published under DOI
`10.55730/1300-0098.3504`), from `main.tex`.

## Source & Attribution

- **Title**: *Modules over invertible 1-cocycles*
- **Author(s)**: José Manuel Fernández Vilaboa, Ramón González Rodríguez, Brais Ramos Pérez, Ana Belén Rodríguez Raposo
- **Copyright**: Copyright © 2023 José Manuel Fernández Vilaboa, Ramón González Rodríguez, Brais Ramos Pérez, Ana Belén Rodríguez Raposo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.05233 (`arXiv:2311.05233v1`); DOI: https://doi.org/10.55730/1300-0098.3504; Published (math.RA, DOI 10.55730/1300-0098.3504)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all compiled definitions, propositions, lemmas, theorems, corollaries, and
  mathematical remarks in Sections 1 and 2 of `main.tex` inside
  `namespace Papers.arxiv_2311_05233`, together with concrete non-degenerate domain witnesses in
  `Type 0` and `ModuleCat.{0} ℚ`.
- **Generalizations relative to the source text**:
  1. **Non-strict braided monoidal categories**: Where the source paper invokes Mac Lane's
     strictness theorem to work in a strict braided (or symmetric) monoidal category, the Lean
     formalization works directly over arbitrary non-strict
     `[Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]` (and `[SymmetricCategory C]`
     where symmetry is assumed), so concrete categories such as `Type u` and `ModuleCat R`
     instantiate without strictification.
  2. **Redundant unit assumption in the alternative cocycle characterization**: In Theorem
     `phi-bar-phi`, the paper lists $\pi \circ \eta_A = \eta_H$ as an explicit hypothesis; in
     `cocycle_iff_smulAlt_isModuleAlgebra` and `cocycle_of_smulAlt_isModuleAlgebra` this assumption
     is omitted because it follows automatically from either the invertible 1-cocycle equation
     (`InvertibleCocycle.one_comp_pi`) or the alternative characterization together with the
     $(H, \phi'_H)$ module-algebra condition.
- **Canonical upstream carriers reused**:
  - `Mathlib.CategoryTheory.Monoidal.{Braided.Basic, Bimon_, CommComon_, Hopf_, Mod}` (`MonObj`,
    `ComonObj`, `BimonObj`, `HopfObj`, `Hopf`, `ModObj`, `ModObj.ofIso`, `ModObj.regular`,
    `IsModHom`, `Mod`, `Mod.comap`, `Mod.scalarRestriction`, `IsCommComonObj`, `tensorμ`).
  - `PaperLib.CategoryTheory.Monoidal.Convolution` (`Conv`, `GrpObj.cartesianHopfObj`;
    publicly imported by `Preliminaries.lean`).
  - `PaperLib.Algebra.YangBaxter.SkewBrace` (`SkewLeftBrace`, `SkewLeftBrace.lambdaFun`).

## Module & Source Correspondence

| Module | Source section & labels | Key Lean declarations |
|:--- |:--- |:--- |
| [`Preliminaries.lean`](Papers/arxiv_2311_05233/Preliminaries.lean) | Sec. 1 (L151–293), braided & module-algebra helpers | `braiding_sq_eq_id_of_isCommComonObj`, `trivialModObj`, `tensorModObj`, `isModHom_tensorHom`, `isModHom_braiding`, `IsModuleAlgebra`, `hopfObjOfComonIso` |
| [`HopfBrace.lean`](Papers/arxiv_2311_05233/HopfBrace.lean) | Sec. 2: `H-brace`, `mor`, `2-th1`, `η₁ = η₂`, `agv1`, `eb2` (L342–400) | `HopfBrace`, `HopfBraceHom`, `toHopfBraceFunctor`, `HopfBrace.one₁_eq_one₂`, `HopfBrace.gamma_comp_antipode₁`, `HopfBrace.mul₂_eq_gamma`, `HopfBrace.gammaModObj` |
| [`HopfBraceActions.lean`](Papers/arxiv_2311_05233/HopfBraceActions.lean) | Sec. 2: `(H₁, Γ_{H₁})`, `Γ'_{H₁}`, `iii-eq1`, `dphi` (L396–429) | `HopfBrace.isModuleAlgebra_gamma`, `HopfBrace.brace_compat_alt`, `HopfBrace.mul₂_eq_gamma'`, `HopfBrace.gamma'ModObj`, `HopfBrace.isModuleAlgebra_gamma'`, `HopfBrace.isComonHom_gamma`, `HopfBrace.isComonHom_gamma'` |
| [`InvertibleCocycle.lean`](Papers/arxiv_2311_05233/InvertibleCocycle.lean) | Sec. 2: `1-c`/`1-c2`/`1-c3`, `remH`, `1-th`, `gamphi` (L300–336, L438–465) | `InvertibleCocycle`, `InvertibleCocycleHom`, `InvertibleCocycle.one_comp_pi`, `InvertibleCocycle.counit_smul`, `hopfToICFunctor`, `InvertibleCocycle.toHopfBrace`, `toHopfBrace_gamma_comp_pi`, `icEquivHopfBrace` |
| [`InvertibleCocycleProperties.lean`](Papers/arxiv_2311_05233/InvertibleCocycleProperties.lean) | Sec. 2: Lemma L468, `phi-bar-phi`, Remark L546, `ic-c`, `ic-c1`, Remark L570 (L468–573) | `InvertibleCocycle.smul_comp_antipode_comp_pi`, `cocycleSmulAlt`, `cocycle_iff_smulAlt_isModuleAlgebra`, `cocycleSmulRecover`, `cocycle_of_smulAlt_isModuleAlgebra`, `InvertibleCocycle.isComonHom_smul`, `InvertibleCocycle.isComonHom_smulAlt`, `hopfToIC_isComonHom_smul`, `hopfToIC_smulAlt` |
| [`CocycleModule.lean`](Papers/arxiv_2311_05233/CocycleModule.lean) | Sec. 2: `def-pi-module`, `req-g1`/`req-g2`, `exmod1`, `modfg`, Remarks L668 & L697 (L578–703) | `CocycleMod`, `CocycleModHom`, `CocycleMod.smulAN_eq`, `CocycleMod.smulAM_eq`, `CocycleMod.self`, `CocycleMod.trivial`, `modToCocycleModFunctor`, `cocycleModRestrictionFunctor`, `hopfRestrictionNatIso`, `hopfRestriction_comp`, `cocycleModRestrictionEquiv`, `cocycleModToBraceICEquiv` |
| [`MonoidalCocycleModule.lean`](Papers/arxiv_2311_05233/MonoidalCocycleModule.lean) | Sec. 2: Theorem `th-mon-cat` (L706–753) | `CocycleMod.tensorObj`, `cocycleModMonoidalCategory`, `cocycleModBraidedCategory`, `cocycleModSymmetricCategory` |
| [`BraceModule.lean`](Papers/arxiv_2311_05233/BraceModule.lean) | Sec. 2: `l-mod`, Example L771, `ch`, `yo`/`GMH1`, `th-mon-cat21`, `pHpi`, `crpHpi` (L757–889) | `BraceMod`, `BraceModHom`, `BraceMod.self`, `BraceMod.trivial`, `modToTrivialBraceModFunctor`, `trivialBraceModToModFunctor`, `BraceMod.IsZhuModule`, `BraceMod.isZhuModule_of_isCocomm`, `BraceMod.self_isZhuModule_iff`, `BraceMod.mod_compat_iff_alt`, `BraceMod.gamma_compat_smul₁`, `BraceMod.gammaModObj`, `braceModSymmetricCategory`, `braceModToCocycleModFunctor`, `cocycleModToBraceModFunctor`, `cocycleModEquivBraceMod`, `braceToICModEquivBraceMod` |
| [`Witnesses.lean`](Papers/arxiv_2311_05233/Witnesses.lean) | Intended-domain witnesses in `Type 0` and `ModuleCat.{0} ℚ` | `Z2Skew`, `skewLeftBraceToHopfBrace`, `z2HopfBrace`, `z2Cocycle`, `z2CocycleMod`, `z2CocycleModMulTwo`, `sweedlerHopfBrace`, `sweedlerSelf_not_isZhuModule`, `sweedlerSelfMulTwo` |
