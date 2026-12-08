# Formalization of *A Formal Proof of the Strong Normalization Theorem for System T in Agda*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sebastián Urciuoli's paper presenting a first-order abstract syntax (FOAS)
lambda-calculus framework with constants and Stoughton multiple substitutions, together with
Tait–Girard strong normalization proofs for both the simply-typed lambda calculus (STLC) and
Gödel's System T.

## Formalization Notes

Target source: `main.tex` (`arXiv:2303.13258`, EPTCS 376, 2023,
pp. 81–99, DOI: `10.4204/EPTCS.376.8`).

None.

## Source & Attribution

- **Title**: *A Formal Proof of the Strong Normalization Theorem for System T in Agda*
- **Author(s)**: Sebastián Urciuoli
- **Copyright**: Copyright © 2023 Sebastián Urciuoli (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2303.13258 (`arXiv:2303.13258v1`, published 2023-03-23 in
  *Electronic Proceedings in Theoretical Computer Science* (EPTCS) 376, pp. 81–99, DOI:
  https://doi.org/10.4204/EPTCS.376.8)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work is provided without warranties, as set out in
  Section 5 of the CC BY 4.0 license (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules, and `README.md` are an
  AI-generated formalization adapted from the source preprint/proceedings paper, translating its
  definitions, lemmas, and proofs into Lean 4. No endorsement by or affiliation with the original
  author or copyright holder is implied.

## Scope

This formalization covers all mathematical definitions, lemmas, theorems, and illustrative
counterexamples/examples in Sections 2–4 of `main.tex` (the entire
formal content of the compiled paper). Every declaration lives strictly inside
`Papers.arxiv_2303_13258` (with `.STLC` and `.SystemT` sub-namespaces), reuses `SimpleType`
from `PaperLib.Computability.TypeTheory.SimpleType` and `Relation.IsNormalizingAt` from
`PaperLib.Logic.ProofTheory.AbstractRewriting`, and is proven with zero `sorry`s.

## Section-to-Module Mapping

| Source Section | Module | Main Declarations |
|:--- |:--- |:--- |
| §2, §2.1 Framework & Stoughton Substitutions | `Papers.arxiv_2303_13258.Syntax` | `Term`, `PureTerm`, `Free`, `Fresh`, `Subst`, `Subst.iota`, `Subst.update`, `FreshRestr`, `firstNotIn`, `chooseFresh`, `freshRestr_chooseFresh`, `Term.subst`, `Term.subst1` |
| §2.2 Alpha-Conversion | `Papers.arxiv_2303_13258.Alpha` | `Alpha`, `alpha_iff_subst_iota_eq`, `Alpha.equivalence`, `Alpha.subst_iota`, `alpha_subst_subst1_of_freshRestr`, `Alpha.subst_beta_comm` |
| §2.3–2.4 Reduction & Strong Normalization | `Papers.arxiv_2303_13258.Reduction` | `RedStep`, `BetaContraction`, `BetaStep`, `CompatSubst`, `CommAlpha`, `PreservesFresh`, `preservesFresh_redStep`, `compatSubst_redStep`, `commAlpha_redStep`, `betaContraction_props`, `StrongNorm`, `StrongNorm.inversion_app`, `StrongNorm.closure_alpha` |
| §2.5 Reducible Terms & Contexts | `Papers.arxiv_2303_13258.Reducibility` | `Red`, `Red.closure_alpha`, `AppVec`, `Neutral`, `Neutral.app`, `CondContr`, `cr1`, `cr2`, `cr3`, `Cxt`, `MemCxt`, `Cxt.lookup`, `RedSubst`, `redSubst_iota`, `redSubst_update` |
| §3 Simply-Typed Lambda Calculus (STLC) | `Papers.arxiv_2303_13258.STLC` | `STLC.HasType`, `STLC.condContr_beta`, `STLC.betaStep_props`, `STLC.neutral_lam_app`, `STLC.red_lam_app`, `STLC.red_subst_of_hasType`, `STLC.strongNorm_of_hasType` |
| §4 Gödel's System T | `Papers.arxiv_2303_13258.SystemT` | `SystemT.TConst`, `SystemT.TContr`, `SystemT.TStep`, `SystemT.THasType`, `SystemT.condContr_TContr`, `SystemT.reductio`, `SystemT.mem_reductio`, `SystemT.nu`, `SystemT.nu_suc_eq`, `SystemT.nu_step_lt_of_eq`, `SystemT.succCount`, `SystemT.rec_red_lemma`, `SystemT.red_rec_app`, `SystemT.red_subst_of_hasType`, `SystemT.strongNorm_of_hasType` |
| Umbrella Re-export | `Papers.arxiv_2303_13258` | Re-exports all six modules above |

## Related formalizations

- **Companion Rocq/Coq/Agda formalization (Sebastián Urciuoli)** ([https://github.com/surciuoli/lambda-c](https://github.com/surciuoli/lambda-c)) — Original Rocq/Coq/Agda formalization referenced in arXiv:2303.13258; this Lean 4 package is an independent AI-generated formalization from the paper.
