# Formalization of *A Kripke Semantics for Hajek's BL* (`arXiv:2308.04518`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Kripke Semantics for Hajek's BL*
- **Author(s)**: Andrew Lewis-Smith
- **Copyright**: Copyright © 2023 Andrew Lewis-Smith (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.04518 (`arXiv:2308.04518v1`); DOI: https://doi.org/10.4204/EPTCS.381.4; EPTCS 381, 2023, pp. 20-31
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable compiled definition, lemma, proposition, corollary, and theorem in Sections 2–9 of `example.tex` (strictly up to `\end{document}`) is formalized in Lean 4 (`v4.36.0`, `module` system) unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, no extra non-standard axioms, and no unproven conjectures.

- The algebraic completeness proof for Hájek's Basic Logic via finite linear poset products of the standard Łukasiewicz MV-chain (used in Section 9) is fully proved from first principles in `PaperLib.Logic.BasicLogic.{PosetProduct,ChangEmbedding,ChainCompleteness}` (`ChangGroup` finite Hahn/MV embedding, prime-filter BL-chain completeness, Aglianò–Montagna Wajsberg decomposition, and Busaniche–Montagna finite linear poset-product completeness).

## Section-to-Module Mapping

| Source Section / Label | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| §2 Language $\mathcal{L}_\otimes$, Fig. 1 | `Papers.arxiv_2308_04518.Syntax` | `Formula`, `Formula.top`, `Formula.neg`, `Formula.listConj`, `Formula.listImpl`, `NDDerivable`, `NDDerivable.perm` |
| §2 Deduction Theorem | `Papers.arxiv_2308_04518.Syntax` | `deduction_iff_of_rules`, `conj_iff_of_rules`, `deduction_and_conj_iff_of_rules`, `NDDerivable.append_singleton_iff_impl`, `NDDerivable.append_two_iff_conj`, `NDDerivable.iff_empty_listImpl`, `NDDerivable.iff_singleton_listConj`, `GDDerivable.append_singleton_iff_impl`, `GDDerivable.append_two_iff_conj` |
| §2 Hilbert Calculus, GD Note | `Papers.arxiv_2308_04518.Syntax` | `HDerivable`, `ndDerivable_iff_hDerivable_listImpl`, `GDDerivable`, `gdDerivable_contraction_axiom`, `not_ndDerivable_empty_contraction` |
| §2.1 BL/MV Algebras, `[0,1]_{\mathrm{MV}}` | `PaperLib.Logic.BasicLogic.Defs`, `Papers.arxiv_2308_04518.KripkeLBM` | `BLAlgebra`, `BLAlgebra.IsMVAlgebra`, `StdMVChain`, `StdMVChain.coe_mul_eq_bar`, `StdMVChain.coe_mul`, `StdMVChain.coe_resid_eq_bar`, `StdMVChain.coe_resid` |
| §3 Algebraic Validity & Completeness | `Papers.arxiv_2308_04518.Syntax` | `Formula.evalBL`, `SequentValidIn`, `SequentValidBL`, `ValidIn`, `ValidBL`, `ndDerivable_iff_sequentValidBL`, `hDerivable_iff_validBL` |
| §4 Sloping Functions & `cinf` | `Papers.arxiv_2308_04518.KripkeLBM` | `BLAlgebra.IsSloping`, `isSloping_inf`, `isSloping_sup`, `isSloping_mul`, `isSloping_lukasiewiczTensor`, `cinf`, `cinf_eq_ite`, `isSloping_cinf` |
| §4 LBM Structures & Monotonicity | `Papers.arxiv_2308_04518.KripkeLBM` | `BMStructure`, `LBMStructure`, `BMStructure.eval`, `LBMStructure.eval`, `LBMStructure.isSloping_eval`, `isSloping_linearly_ordered`, `LBMStructure.eval_mono` |
| §5 Validity | `Papers.arxiv_2308_04518.KripkeLBM` | `ModelsSequent`, `FailsSequent`, `not_modelsSequent_iff_failsSequent`, `LBMValid`, `LBMValid.mono_univ`, `LBMValid.to_typeZero` |
| §6 Linear Kripke & BM Generalization | `Papers.arxiv_2308_04518.KripkeLBM` | `Formula.ofIntFormula`, `LBMStructure.ofLinearKripke`, `IntFormula.forces_iff_lbm_eval_eq_top`, `LBMStructure.toBMStructure`, `lbmValid_prelin`, `exists_bmStructure_forkPoset_not_modelsSequent_prelin` |
| §7 Soundness | `Papers.arxiv_2308_04518.PosetAndAdequacy` | `LBMStructure.eval_div_eq`, `NDDerivable.modelsSequent`, `NDDerivable.lbmValid`, `HDerivable.lbmValid` |
| §8 Poset Products | `Papers.arxiv_2308_04518.PosetAndAdequacy` | `PosetProductValidUnder`, `PosetProductValidOn`, `posetProduct_isBLChain`, `posetProduct_mvChain_isBLChain`, `posetProduct_stdMVChain_isBLChain`, `LBMStructure.ofPosetSection`, `LBMStructure.ofPosetSection_eval` |
| §9 Completeness of LBM-Semantics | `Papers.arxiv_2308_04518.PosetAndAdequacy` | `exists_finite_lbm_countermodel_of_not_ndDerivable`, `exists_lbm_countermodel_of_not_ndDerivable`, `ndDerivable_of_lbmValid`, `ndDerivable_iff_lbmValid`, `hDerivable_iff_lbmValid`, `ndDerivable_iff_forall_finite_posetProduct` |

## Supporting Infrastructure

- `PaperLib.Logic.BasicLogic.PosetProduct`: `BLAlgebra.baazDelta`, `BLAlgebra.IsSloping`, `BLAlgebra.slopingInf`, `BLAlgebra.slopingInf_unitInterval_eq_min_sInf`, `PosetProduct`, `PosetProduct.instBLAlgebra`, `PosetProduct.instIsTotal`, `PosetProduct.orderCongrConst`, and fork/MV/Gödel separation witnesses.
- `PaperLib.Logic.BasicLogic.ChangEmbedding`: `ChangGroup`, `ChangGroup.orderIsoIcc`, Hahn ordered-group realization of finite subsets into `ℝ`, and Chang's finite embedding theorem (`BLAlgebra.exists_unitInterval_embedding_of_finset`).
- `PaperLib.Logic.BasicLogic.ChainCompleteness`: prime filters (`BLAlgebra.IsPrimeFilter`), BL-chain completeness (`BLProvable.iff_forall_blChain_evalBL_eq_one`), Wajsberg component decomposition (`BLAlgebra.WajsbergComponent`, `BLAlgebra.WajsbergInterval`), syntactic compactness, and Busaniche–Montagna finite linear poset-product completeness (`BLProvable.exists_finite_posetProduct_lukasiewicz_countermodel`).

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2308_04518'
lake exe axioms --module 'Papers.arxiv_2308_04518'
```

## Formalization Notes

Source: Andrew Lewis-Smith, *A Kripke Semantics for Hajek's BL*, `arXiv:2308.04518`, DOI `10.4204/EPTCS.381.4` (`example.tex`).
