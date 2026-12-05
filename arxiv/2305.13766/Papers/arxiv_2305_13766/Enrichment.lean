module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Élisabeth Remy, Paul Ruet, "From
   multivalued to Boolean functions: preservation of soft nested canalization",
   arXiv:2305.13766, https://arxiv.org/abs/2305.13766, DOI:
   https://doi.org/10.1016/j.tcs.2023.114277. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13766.CanalizingBoolean
public import Papers.arxiv_2305_13766.CanalizingMultivalued
public import Papers.arxiv_2305_13766.CanalizingSegments
public import PaperLib.Combinatorics.BooleanFunction.VanHam
public import Papers.arxiv_2305_13766.BiologicalRulesSmall
public import Papers.arxiv_2305_13766.BiologicalRulesC1
public import Papers.arxiv_2305_13766.BiologicalRulesC2
public import Papers.arxiv_2305_13766.SncClosedForm

import Mathlib.Tactic

/-!
# Enrichment in Softly Nested Canalizing Functions (`arXiv:2305.13766`, Section 4.3)

Formalizes Section 4.3 (`\label{sec:stats}`, Table `\label{tab:prop}`) and the complete 48-rule
Situation (a)–(d) and arity summaries of Élisabeth Remy and Paul Ruet, *From multivalued to
Boolean functions: preservation of soft nested canalization* (`arXiv:2305.13766`):

- **Dataset summary across all 48 compiled rules**:
  `compiledRules_situationA_summary` (`11` NC rules), `compiledRules_situationB_summary` (`17`
  SNC-not-NC rules), `compiledRules_situationC_summary` (`12` non-WNC Booleanized-NC rules),
  `compiledRules_situationD_summary` (`8` non-WNC non-Booleanized-NC rules),
  `compiledRules_wnc_eq_snc` (all WNC functions among the 48 compiled rules are SNC), and
  `rulesByArity` / `datasetSncCount` / `datasetTotalCount` / `datasetSncProp` proving the exact
  Prop-backed counts `(1: 7/7, 2: 14/20, 3: 3/6, 4: 1/5, 5: 1/3, 6: 2/5, 7: 0/1, 8: 0/0, 9: 0/1)`
  and overall total `28/48`.
- **True SNC proportion vs. combinatorial upper bound**:
  `sncPropByNbVars` (the exact proportion of ternary SNC functions across all arities
  `k ∈ {2, 3}^n`), proving `sncPropByNbVars_le_one`, `sncPropByNbVars_le_upPropSNCByNbVars`
  (connecting `card_snc_le_upSNC` across all `2^n` arity vectors via permutation invariance of
  SNC), exact rational values of `upPropSNCByNbVars` for `n = 1, ..., 5`, and Table
  `\label{tab:prop}` decimal bounds for all `n ∈ {1, ..., 9}`.

## Source correspondence

`main.tex` (`arXiv:2305.13766`):

- `\label{study}` (lines 535–547): `compiledRules_situationA_summary`..`D_summary`,
  `compiledRules_wnc_eq_snc`.
- `\label{sec:stats}` & Table `\label{tab:prop}` (lines 711–758): `rulesByArity`,
  `datasetSncCount_values`, `datasetTotalCount_values`, `datasetSncProp_values`, `sncPropByNbVars`,
  `sncPropByNbVars_le_one`, `sncPropByNbVars_le_upPropSNCByNbVars`, `upPropSNCByNbVars_one`..`five`,
  `upPropSNCByNbVars_bounds`, `sncPropByNbVars_tab_prop_bounds`.

## Formalization Notes

1. Table `\label{tab:prop}` (lines 734–750 of `main.tex`, `arXiv:2305.13766`): in the second
   column, for the 48 compiled rules in Appendix Tables `\label{tab:MVrulesS3}` through
   `\label{tab:MVrulesC2}`, the SNC / total counts by arity `n` are `n = 2: 14/20` (listed as
   `16/20`, because compiled `ATM` and `CHEK` fail SNC), `n = 5: 1/3` (listed as `0/2`, because
   compiled `E_Spl` has `5` regulators and is SNC), and `n = 8: 0/0` (listed as `1/1`). All other
   arities match (`n = 1: 7/7`, `n = 3: 3/6`, `n = 4: 1/5`, `n = 6: 2/5`, `n = 7: 0/1`, `n = 9:
   0/1`), and all theoretical upper bounds in column 3 hold rigorously.
-/

@[expose] public section

namespace Papers.arxiv_2305_13766

open MultivaluedFunction PaperLib.MultivaluedFunction BioRule

/-! ### Complete 48-Rule Qualitative Situation Summaries (Section 4.1) -/

section DatasetSituations

/-- Exact conjunction of the `11` compiled rules in Situation (a) (`IsMixedNC`, hence SNC, WNC, and
with partial-NC Van Ham Booleanization): `8` in `tab:MVrulesS3` (`IL12RB1`, `IL4RA`, `mGSH_GSSG`,
`mdH`, `mQH2_Q`, `mTRX`, `cGSH_GSSG`, `E2F3`) and `3` in `tab:MVrulesC1` (`mGR`, `cGR`, `E_Spl`). -/
theorem compiledRules_situationA_summary :
    IsMixedNC Nat.zero_lt_one il12rb1Rule ∧
    IsMixedNC Nat.zero_lt_one il4raRule ∧
    IsMixedNC Nat.zero_lt_two mGshGssgRule ∧
    IsMixedNC Nat.zero_lt_two mdHRule ∧
    IsMixedNC Nat.zero_lt_two mQh2QRule ∧
    IsMixedNC Nat.zero_lt_two mTrxRule ∧
    IsMixedNC Nat.zero_lt_two cGshGssgRule ∧
    IsMixedNC (Nat.zero_lt_succ 2) e2f3Rule ∧
    IsMixedNC Nat.zero_lt_two mGrRule ∧
    IsMixedNC Nat.zero_lt_two cGrRule ∧
    IsMixedNC (Nat.zero_lt_succ 4) eSplRule :=
  ⟨isMixedNC_il12rb1Rule, isMixedNC_il4raRule, isMixedNC_mGshGssgRule, isMixedNC_mdHRule,
    isMixedNC_mQh2QRule, isMixedNC_mTrxRule, isMixedNC_cGshGssgRule, isMixedNC_e2f3Rule,
    isMixedNC_mGrRule, isMixedNC_cGrRule, isMixedNC_eSplRule⟩

/-- Exact conjunction of the `17` compiled rules in Situation (b) (`¬ IsMixedNC` and
`IsSoftlyNestedCanalizingFun`, matching Table `tab:MVnodesB`): `12` in `tab:MVrulesS1` plus `5` in
`tab:MVrulesC1` (`mNNT`, `mTR`, `cTR`, `Tkv`, `STAT5`). -/
theorem compiledRules_situationB_summary :
    (¬ IsMixedNC Nat.zero_lt_one drkRule ∧ IsSoftlyNestedCanalizingFun drkRule) ∧
    (¬ IsMixedNC Nat.zero_lt_one dsor1Rule ∧ IsSoftlyNestedCanalizingFun dsor1Rule) ∧
    (¬ IsMixedNC Nat.zero_lt_two riRule ∧ IsSoftlyNestedCanalizingFun riRule) ∧
    (¬ IsMixedNC Nat.zero_lt_one pntRule ∧ IsSoftlyNestedCanalizingFun pntRule) ∧
    (¬ IsMixedNC Nat.zero_lt_one sosRule ∧ IsSoftlyNestedCanalizingFun sosRule) ∧
    (¬ IsMixedNC (Nat.zero_lt_succ 5) stat92eRule ∧ IsSoftlyNestedCanalizingFun stat92eRule) ∧
    (¬ IsMixedNC (Nat.zero_lt_succ 3) rafRule ∧ IsSoftlyNestedCanalizingFun rafRule) ∧
    (¬ IsMixedNC (Nat.zero_lt_succ 2) twiRule ∧ IsSoftlyNestedCanalizingFun twiRule) ∧
    (¬ IsMixedNC Nat.zero_lt_one mCaRule ∧ IsSoftlyNestedCanalizingFun mCaRule) ∧
    (¬ IsMixedNC Nat.zero_lt_two mGpxRule ∧ IsSoftlyNestedCanalizingFun mGpxRule) ∧
    (¬ IsMixedNC Nat.zero_lt_two cTrxRule ∧ IsSoftlyNestedCanalizingFun cTrxRule) ∧
    (¬ IsMixedNC Nat.zero_lt_two cGpxRule ∧ IsSoftlyNestedCanalizingFun cGpxRule) ∧
    (¬ IsMixedNC Nat.zero_lt_two mNntRule ∧ IsSoftlyNestedCanalizingFun mNntRule) ∧
    (¬ IsMixedNC Nat.zero_lt_two mTrRule ∧ IsSoftlyNestedCanalizingFun mTrRule) ∧
    (¬ IsMixedNC Nat.zero_lt_two cTrRule ∧ IsSoftlyNestedCanalizingFun cTrRule) ∧
    (¬ IsMixedNC (Nat.zero_lt_succ 5) tkvRule ∧ IsSoftlyNestedCanalizingFun tkvRule) ∧
    (¬ IsMixedNC (Nat.zero_lt_succ 2) stat5Rule ∧ IsSoftlyNestedCanalizingFun stat5Rule) :=
  ⟨⟨not_isMixedNC_drkRule, isSoftlyNestedCanalizing_drkRule⟩,
   ⟨not_isMixedNC_dsor1Rule, isSoftlyNestedCanalizing_dsor1Rule⟩,
   ⟨not_isMixedNC_riRule, isSoftlyNestedCanalizing_riRule⟩,
   ⟨not_isMixedNC_pntRule, isSoftlyNestedCanalizing_pntRule⟩,
   ⟨not_isMixedNC_sosRule, isSoftlyNestedCanalizing_sosRule⟩,
   ⟨not_isMixedNC_stat92eRule, isSoftlyNestedCanalizing_stat92eRule⟩,
   ⟨not_isMixedNC_rafRule, isSoftlyNestedCanalizing_rafRule⟩,
   ⟨not_isMixedNC_twiRule, isSoftlyNestedCanalizing_twiRule⟩,
   ⟨not_isMixedNC_mCaRule, isSoftlyNestedCanalizing_mCaRule⟩,
   ⟨not_isMixedNC_mGpxRule, isSoftlyNestedCanalizing_mGpxRule⟩,
   ⟨not_isMixedNC_cTrxRule, isSoftlyNestedCanalizing_cTrxRule⟩,
   ⟨not_isMixedNC_cGpxRule, isSoftlyNestedCanalizing_cGpxRule⟩,
   ⟨not_isMixedNC_mNntRule, isSoftlyNestedCanalizing_mNntRule⟩,
   ⟨not_isMixedNC_mTrRule, isSoftlyNestedCanalizing_mTrRule⟩,
   ⟨not_isMixedNC_cTrRule, isSoftlyNestedCanalizing_cTrRule⟩,
   ⟨not_isMixedNC_tkvRule, isSoftlyNestedCanalizing_tkvRule⟩,
   ⟨not_isMixedNC_stat5Rule, isSoftlyNestedCanalizing_stat5Rule⟩⟩

/-- Exact conjunction of the `12` compiled rules in Situation (c) (`¬ IsWeaklyNestedCanalizingFun`
yet with partial-NC Van Ham Booleanization): `4` in `tab:MVrulesS2`, `7` in `tab:MVrulesC1`, and
`e2f1Rule` in `tab:MVrulesC2`. -/
theorem compiledRules_situationC_summary :
    (¬ IsWeaklyNestedCanalizingFun mNadhNadRule ∧
      ∀ a, BooleanFunction.IsPartialNestedCanalizing (admissibleSet mNadhNadArities)
        (booleanizeFun mNadhNadArities_pos mNadhNadRule a)) ∧
    (¬ IsWeaklyNestedCanalizingFun krebsCycleRule ∧
      ∀ a, BooleanFunction.IsPartialNestedCanalizing (admissibleSet krebsCycleArities)
        (booleanizeFun krebsCycleArities_pos krebsCycleRule a)) ∧
    (¬ IsWeaklyNestedCanalizingFun il2rRule ∧
      ∀ a, BooleanFunction.IsPartialNestedCanalizing (admissibleSet il2rArities)
        (booleanizeFun il2rArities_pos il2rRule a)) ∧
    (¬ IsWeaklyNestedCanalizingFun il4rRule ∧
      ∀ a, BooleanFunction.IsPartialNestedCanalizing (admissibleSet il4rArities)
        (booleanizeFun il4rArities_pos il4rRule a)) ∧
    (¬ IsWeaklyNestedCanalizingFun mNadphNadpRule ∧
      ∀ a, BooleanFunction.IsPartialNestedCanalizing (admissibleSet mNadphNadpArities)
        (booleanizeFun mNadphNadpArities_pos mNadphNadpRule a)) ∧
    (¬ IsWeaklyNestedCanalizingFun cCaRule ∧
      ∀ a, BooleanFunction.IsPartialNestedCanalizing (admissibleSet cCaArities)
        (booleanizeFun cCaArities_pos cCaRule a)) ∧
    (¬ IsWeaklyNestedCanalizingFun rasRule ∧
      ∀ a, BooleanFunction.IsPartialNestedCanalizing (admissibleSet rasArities)
        (booleanizeFun rasArities_pos rasRule a)) ∧
    (¬ IsWeaklyNestedCanalizingFun hopRule ∧
      ∀ a, BooleanFunction.IsPartialNestedCanalizing (admissibleSet hopArities)
        (booleanizeFun hopArities_pos hopRule a)) ∧
    (¬ IsWeaklyNestedCanalizingFun madMedRule ∧
      ∀ a, BooleanFunction.IsPartialNestedCanalizing (admissibleSet madMedArities)
        (booleanizeFun madMedArities_pos madMedRule a)) ∧
    (¬ IsWeaklyNestedCanalizingFun vimRule ∧
      ∀ a, BooleanFunction.IsPartialNestedCanalizing (admissibleSet vimArities)
        (booleanizeFun vimArities_pos vimRule a)) ∧
    (¬ IsWeaklyNestedCanalizingFun emtRule ∧
      ∀ a, BooleanFunction.IsPartialNestedCanalizing (admissibleSet emtArities)
        (booleanizeFun emtArities_pos emtRule a)) ∧
    (¬ IsWeaklyNestedCanalizingFun e2f1Rule ∧
      ∀ a, BooleanFunction.IsPartialNestedCanalizing (admissibleSet e2f1Arities)
        (booleanizeFun e2f1Arities_pos e2f1Rule a)) :=
  ⟨⟨not_isWeaklyNestedCanalizing_mNadhNadRule, isPartialNestedCanalizing_booleanize_mNadhNadRule⟩,
   ⟨not_isWeaklyNestedCanalizing_krebsCycleRule,
     isPartialNestedCanalizing_booleanize_krebsCycleRule⟩,
   ⟨not_isWeaklyNestedCanalizing_il2rRule, isPartialNestedCanalizing_booleanize_il2rRule⟩,
   ⟨not_isWeaklyNestedCanalizing_il4rRule, isPartialNestedCanalizing_booleanize_il4rRule⟩,
   ⟨not_isWeaklyNestedCanalizing_mNadphNadpRule,
     isPartialNestedCanalizing_booleanize_mNadphNadpRule⟩,
   ⟨not_isWeaklyNestedCanalizing_cCaRule, isPartialNestedCanalizing_booleanize_cCaRule⟩,
   ⟨not_isWeaklyNestedCanalizing_rasRule, isPartialNestedCanalizing_booleanize_rasRule⟩,
   ⟨not_isWeaklyNestedCanalizing_hopRule, isPartialNestedCanalizing_booleanize_hopRule⟩,
   ⟨not_isWeaklyNestedCanalizing_madMedRule, isPartialNestedCanalizing_booleanize_madMedRule⟩,
   ⟨not_isWeaklyNestedCanalizing_vimRule, isPartialNestedCanalizing_booleanize_vimRule⟩,
   ⟨not_isWeaklyNestedCanalizing_emtRule, isPartialNestedCanalizing_booleanize_emtRule⟩,
   ⟨not_isWeaklyNestedCanalizing_e2f1Rule, isPartialNestedCanalizing_booleanize_e2f1Rule⟩⟩

/-- Exact conjunction of the `8` compiled rules in Situation (d) (`¬ IsWeaklyNestedCanalizingFun`
and non-NC Van Ham Booleanization): `atmRule` and `chekRule` (`tab:MVrulesS3`), `cdh1Rule`
(`tab:MVrulesC1`), and `mRosRule`, `cRosRule`, `cNadphNadpRule`, `derRule`, `spi1Rule`
(`tab:MVrulesC2`). -/
theorem compiledRules_situationD_summary :
    (¬ IsWeaklyNestedCanalizingFun atmRule ∧
      ¬ ∀ a, BooleanFunction.IsPartialNestedCanalizing (admissibleSet atmArities)
        (booleanizeFun atmArities_pos atmRule a)) ∧
    (¬ IsWeaklyNestedCanalizingFun chekRule ∧
      ¬ ∀ a, BooleanFunction.IsPartialNestedCanalizing (admissibleSet chekArities)
        (booleanizeFun chekArities_pos chekRule a)) ∧
    (¬ IsWeaklyNestedCanalizingFun cdh1Rule ∧
      ¬ ∀ a, BooleanFunction.IsPartialNestedCanalizing (admissibleSet cdh1Arities)
        (booleanizeFun cdh1Arities_pos cdh1Rule a)) ∧
    (¬ IsWeaklyNestedCanalizingFun mRosRule ∧
      ¬ ∀ a, BooleanFunction.IsPartialNestedCanalizing (admissibleSet mRosArities)
        (booleanizeFun mRosArities_pos mRosRule a)) ∧
    (¬ IsWeaklyNestedCanalizingFun cRosRule ∧
      ¬ ∀ a, BooleanFunction.IsPartialNestedCanalizing (admissibleSet cRosArities)
        (booleanizeFun cRosArities_pos cRosRule a)) ∧
    (¬ IsWeaklyNestedCanalizingFun cNadphNadpRule ∧
      ¬ ∀ a, BooleanFunction.IsPartialNestedCanalizing (admissibleSet cNadphNadpArities)
        (booleanizeFun cNadphNadpArities_pos cNadphNadpRule a)) ∧
    (¬ IsWeaklyNestedCanalizingFun derRule ∧
      ¬ ∀ a, BooleanFunction.IsPartialNestedCanalizing (admissibleSet derArities)
        (booleanizeFun derArities_pos derRule a)) ∧
    (¬ IsWeaklyNestedCanalizingFun spi1Rule ∧
      ¬ ∀ a, BooleanFunction.IsPartialNestedCanalizing (admissibleSet spi1Arities)
        (booleanizeFun spi1Arities_pos spi1Rule a)) :=
  ⟨⟨not_isWeaklyNestedCanalizing_atmRule, not_isPartialNestedCanalizing_booleanize_atmRule⟩,
   ⟨not_isWeaklyNestedCanalizing_chekRule, not_isPartialNestedCanalizing_booleanize_chekRule⟩,
   ⟨not_isWeaklyNestedCanalizing_cdh1Rule, not_isPartialNestedCanalizing_booleanize_cdh1Rule⟩,
   ⟨not_isWeaklyNestedCanalizing_mRosRule, not_isPartialNestedCanalizing_booleanize_mRosRule⟩,
   ⟨not_isWeaklyNestedCanalizing_cRosRule, not_isPartialNestedCanalizing_booleanize_cRosRule⟩,
   ⟨not_isWeaklyNestedCanalizing_cNadphNadpRule,
     not_isPartialNestedCanalizing_booleanize_cNadphNadpRule⟩,
   ⟨not_isWeaklyNestedCanalizing_derRule, not_isPartialNestedCanalizing_booleanize_derRule⟩,
   ⟨not_isWeaklyNestedCanalizing_spi1Rule, not_isPartialNestedCanalizing_booleanize_spi1Rule⟩⟩

/-- Section 4.1 observation (line 546 of `main.tex`): across all 48 compiled multivalued regulatory
rules, weak nested canalization (`IsWeaklyNestedCanalizingFun`) coincides with soft nested
canalization (`IsSoftlyNestedCanalizingFun`). -/
theorem compiledRules_wnc_eq_snc :
    (IsWeaklyNestedCanalizingFun il12rb1Rule ↔ IsSoftlyNestedCanalizingFun il12rb1Rule) ∧
    (IsWeaklyNestedCanalizingFun il4raRule ↔ IsSoftlyNestedCanalizingFun il4raRule) ∧
    (IsWeaklyNestedCanalizingFun mGshGssgRule ↔ IsSoftlyNestedCanalizingFun mGshGssgRule) ∧
    (IsWeaklyNestedCanalizingFun mdHRule ↔ IsSoftlyNestedCanalizingFun mdHRule) ∧
    (IsWeaklyNestedCanalizingFun mQh2QRule ↔ IsSoftlyNestedCanalizingFun mQh2QRule) ∧
    (IsWeaklyNestedCanalizingFun mTrxRule ↔ IsSoftlyNestedCanalizingFun mTrxRule) ∧
    (IsWeaklyNestedCanalizingFun cGshGssgRule ↔ IsSoftlyNestedCanalizingFun cGshGssgRule) ∧
    (IsWeaklyNestedCanalizingFun e2f3Rule ↔ IsSoftlyNestedCanalizingFun e2f3Rule) ∧
    (IsWeaklyNestedCanalizingFun atmRule ↔ IsSoftlyNestedCanalizingFun atmRule) ∧
    (IsWeaklyNestedCanalizingFun chekRule ↔ IsSoftlyNestedCanalizingFun chekRule) ∧
    (IsWeaklyNestedCanalizingFun drkRule ↔ IsSoftlyNestedCanalizingFun drkRule) ∧
    (IsWeaklyNestedCanalizingFun dsor1Rule ↔ IsSoftlyNestedCanalizingFun dsor1Rule) ∧
    (IsWeaklyNestedCanalizingFun riRule ↔ IsSoftlyNestedCanalizingFun riRule) ∧
    (IsWeaklyNestedCanalizingFun pntRule ↔ IsSoftlyNestedCanalizingFun pntRule) ∧
    (IsWeaklyNestedCanalizingFun sosRule ↔ IsSoftlyNestedCanalizingFun sosRule) ∧
    (IsWeaklyNestedCanalizingFun stat92eRule ↔ IsSoftlyNestedCanalizingFun stat92eRule) ∧
    (IsWeaklyNestedCanalizingFun rafRule ↔ IsSoftlyNestedCanalizingFun rafRule) ∧
    (IsWeaklyNestedCanalizingFun twiRule ↔ IsSoftlyNestedCanalizingFun twiRule) ∧
    (IsWeaklyNestedCanalizingFun mCaRule ↔ IsSoftlyNestedCanalizingFun mCaRule) ∧
    (IsWeaklyNestedCanalizingFun mGpxRule ↔ IsSoftlyNestedCanalizingFun mGpxRule) ∧
    (IsWeaklyNestedCanalizingFun cTrxRule ↔ IsSoftlyNestedCanalizingFun cTrxRule) ∧
    (IsWeaklyNestedCanalizingFun cGpxRule ↔ IsSoftlyNestedCanalizingFun cGpxRule) ∧
    (IsWeaklyNestedCanalizingFun mNadhNadRule ↔ IsSoftlyNestedCanalizingFun mNadhNadRule) ∧
    (IsWeaklyNestedCanalizingFun krebsCycleRule ↔ IsSoftlyNestedCanalizingFun krebsCycleRule) ∧
    (IsWeaklyNestedCanalizingFun il2rRule ↔ IsSoftlyNestedCanalizingFun il2rRule) ∧
    (IsWeaklyNestedCanalizingFun il4rRule ↔ IsSoftlyNestedCanalizingFun il4rRule) ∧
    (IsWeaklyNestedCanalizingFun mNntRule ↔ IsSoftlyNestedCanalizingFun mNntRule) ∧
    (IsWeaklyNestedCanalizingFun mNadphNadpRule ↔ IsSoftlyNestedCanalizingFun mNadphNadpRule) ∧
    (IsWeaklyNestedCanalizingFun mGrRule ↔ IsSoftlyNestedCanalizingFun mGrRule) ∧
    (IsWeaklyNestedCanalizingFun mTrRule ↔ IsSoftlyNestedCanalizingFun mTrRule) ∧
    (IsWeaklyNestedCanalizingFun cCaRule ↔ IsSoftlyNestedCanalizingFun cCaRule) ∧
    (IsWeaklyNestedCanalizingFun cGrRule ↔ IsSoftlyNestedCanalizingFun cGrRule) ∧
    (IsWeaklyNestedCanalizingFun cTrRule ↔ IsSoftlyNestedCanalizingFun cTrRule) ∧
    (IsWeaklyNestedCanalizingFun rasRule ↔ IsSoftlyNestedCanalizingFun rasRule) ∧
    (IsWeaklyNestedCanalizingFun tkvRule ↔ IsSoftlyNestedCanalizingFun tkvRule) ∧
    (IsWeaklyNestedCanalizingFun hopRule ↔ IsSoftlyNestedCanalizingFun hopRule) ∧
    (IsWeaklyNestedCanalizingFun madMedRule ↔ IsSoftlyNestedCanalizingFun madMedRule) ∧
    (IsWeaklyNestedCanalizingFun eSplRule ↔ IsSoftlyNestedCanalizingFun eSplRule) ∧
    (IsWeaklyNestedCanalizingFun vimRule ↔ IsSoftlyNestedCanalizingFun vimRule) ∧
    (IsWeaklyNestedCanalizingFun cdh1Rule ↔ IsSoftlyNestedCanalizingFun cdh1Rule) ∧
    (IsWeaklyNestedCanalizingFun emtRule ↔ IsSoftlyNestedCanalizingFun emtRule) ∧
    (IsWeaklyNestedCanalizingFun stat5Rule ↔ IsSoftlyNestedCanalizingFun stat5Rule) ∧
    (IsWeaklyNestedCanalizingFun mRosRule ↔ IsSoftlyNestedCanalizingFun mRosRule) ∧
    (IsWeaklyNestedCanalizingFun cRosRule ↔ IsSoftlyNestedCanalizingFun cRosRule) ∧
    (IsWeaklyNestedCanalizingFun cNadphNadpRule ↔ IsSoftlyNestedCanalizingFun cNadphNadpRule) ∧
    (IsWeaklyNestedCanalizingFun derRule ↔ IsSoftlyNestedCanalizingFun derRule) ∧
    (IsWeaklyNestedCanalizingFun e2f1Rule ↔ IsSoftlyNestedCanalizingFun e2f1Rule) ∧
    (IsWeaklyNestedCanalizingFun spi1Rule ↔ IsSoftlyNestedCanalizingFun spi1Rule) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · exact ⟨fun _ ↦ isSoftlyNestedCanalizing_il12rb1Rule,
      fun _ ↦ isWeaklyNestedCanalizing_il12rb1Rule⟩
  · exact ⟨fun _ ↦ isSoftlyNestedCanalizing_il4raRule, fun _ ↦ isWeaklyNestedCanalizing_il4raRule⟩
  · exact ⟨fun _ ↦ isSoftlyNestedCanalizing_mGshGssgRule,
      fun _ ↦ isWeaklyNestedCanalizing_mGshGssgRule⟩
  · exact ⟨fun _ ↦ isSoftlyNestedCanalizing_mdHRule, fun _ ↦ isWeaklyNestedCanalizing_mdHRule⟩
  · exact ⟨fun _ ↦ isSoftlyNestedCanalizing_mQh2QRule, fun _ ↦ isWeaklyNestedCanalizing_mQh2QRule⟩
  · exact ⟨fun _ ↦ isSoftlyNestedCanalizing_mTrxRule, fun _ ↦ isWeaklyNestedCanalizing_mTrxRule⟩
  · exact ⟨fun _ ↦ isSoftlyNestedCanalizing_cGshGssgRule,
      fun _ ↦ isWeaklyNestedCanalizing_cGshGssgRule⟩
  · exact ⟨fun _ ↦ isSoftlyNestedCanalizing_e2f3Rule, fun _ ↦ isWeaklyNestedCanalizing_e2f3Rule⟩
  · exact ⟨fun h ↦ absurd h not_isWeaklyNestedCanalizing_atmRule,
      fun h ↦ absurd h not_isSoftlyNestedCanalizing_atmRule⟩
  · exact ⟨fun h ↦ absurd h not_isWeaklyNestedCanalizing_chekRule,
      fun h ↦ absurd h not_isSoftlyNestedCanalizing_chekRule⟩
  · exact ⟨fun _ ↦ isSoftlyNestedCanalizing_drkRule, fun _ ↦ isWeaklyNestedCanalizing_drkRule⟩
  · exact ⟨fun _ ↦ isSoftlyNestedCanalizing_dsor1Rule, fun _ ↦ isWeaklyNestedCanalizing_dsor1Rule⟩
  · exact ⟨fun _ ↦ isSoftlyNestedCanalizing_riRule, fun _ ↦ isWeaklyNestedCanalizing_riRule⟩
  · exact ⟨fun _ ↦ isSoftlyNestedCanalizing_pntRule, fun _ ↦ isWeaklyNestedCanalizing_pntRule⟩
  · exact ⟨fun _ ↦ isSoftlyNestedCanalizing_sosRule, fun _ ↦ isWeaklyNestedCanalizing_sosRule⟩
  · exact ⟨fun _ ↦ isSoftlyNestedCanalizing_stat92eRule,
      fun _ ↦ isWeaklyNestedCanalizing_stat92eRule⟩
  · exact ⟨fun _ ↦ isSoftlyNestedCanalizing_rafRule, fun _ ↦ isWeaklyNestedCanalizing_rafRule⟩
  · exact ⟨fun _ ↦ isSoftlyNestedCanalizing_twiRule, fun _ ↦ isWeaklyNestedCanalizing_twiRule⟩
  · exact ⟨fun _ ↦ isSoftlyNestedCanalizing_mCaRule, fun _ ↦ isWeaklyNestedCanalizing_mCaRule⟩
  · exact ⟨fun _ ↦ isSoftlyNestedCanalizing_mGpxRule, fun _ ↦ isWeaklyNestedCanalizing_mGpxRule⟩
  · exact ⟨fun _ ↦ isSoftlyNestedCanalizing_cTrxRule, fun _ ↦ isWeaklyNestedCanalizing_cTrxRule⟩
  · exact ⟨fun _ ↦ isSoftlyNestedCanalizing_cGpxRule, fun _ ↦ isWeaklyNestedCanalizing_cGpxRule⟩
  · exact ⟨fun h ↦ absurd h not_isWeaklyNestedCanalizing_mNadhNadRule,
      fun h ↦ absurd h not_isSoftlyNestedCanalizing_mNadhNadRule⟩
  · exact ⟨fun h ↦ absurd h not_isWeaklyNestedCanalizing_krebsCycleRule,
      fun h ↦ absurd h not_isSoftlyNestedCanalizing_krebsCycleRule⟩
  · exact ⟨fun h ↦ absurd h not_isWeaklyNestedCanalizing_il2rRule,
      fun h ↦ absurd h not_isSoftlyNestedCanalizing_il2rRule⟩
  · exact ⟨fun h ↦ absurd h not_isWeaklyNestedCanalizing_il4rRule,
      fun h ↦ absurd h not_isSoftlyNestedCanalizing_il4rRule⟩
  · exact ⟨fun _ ↦ isSoftlyNestedCanalizing_mNntRule, fun _ ↦ isWeaklyNestedCanalizing_mNntRule⟩
  · exact ⟨fun h ↦ absurd h not_isWeaklyNestedCanalizing_mNadphNadpRule,
      fun h ↦ absurd h not_isSoftlyNestedCanalizing_mNadphNadpRule⟩
  · exact ⟨fun _ ↦ isSoftlyNestedCanalizing_mGrRule, fun _ ↦ isWeaklyNestedCanalizing_mGrRule⟩
  · exact ⟨fun _ ↦ isSoftlyNestedCanalizing_mTrRule, fun _ ↦ isWeaklyNestedCanalizing_mTrRule⟩
  · exact ⟨fun h ↦ absurd h not_isWeaklyNestedCanalizing_cCaRule,
      fun h ↦ absurd h not_isSoftlyNestedCanalizing_cCaRule⟩
  · exact ⟨fun _ ↦ isSoftlyNestedCanalizing_cGrRule, fun _ ↦ isWeaklyNestedCanalizing_cGrRule⟩
  · exact ⟨fun _ ↦ isSoftlyNestedCanalizing_cTrRule, fun _ ↦ isWeaklyNestedCanalizing_cTrRule⟩
  · exact ⟨fun h ↦ absurd h not_isWeaklyNestedCanalizing_rasRule,
      fun h ↦ absurd h not_isSoftlyNestedCanalizing_rasRule⟩
  · exact ⟨fun _ ↦ isSoftlyNestedCanalizing_tkvRule, fun _ ↦ isWeaklyNestedCanalizing_tkvRule⟩
  · exact ⟨fun h ↦ absurd h not_isWeaklyNestedCanalizing_hopRule,
      fun h ↦ absurd h not_isSoftlyNestedCanalizing_hopRule⟩
  · exact ⟨fun h ↦ absurd h not_isWeaklyNestedCanalizing_madMedRule,
      fun h ↦ absurd h not_isSoftlyNestedCanalizing_madMedRule⟩
  · exact ⟨fun _ ↦ isSoftlyNestedCanalizing_eSplRule, fun _ ↦ isWeaklyNestedCanalizing_eSplRule⟩
  · exact ⟨fun h ↦ absurd h not_isWeaklyNestedCanalizing_vimRule,
      fun h ↦ absurd h not_isSoftlyNestedCanalizing_vimRule⟩
  · exact ⟨fun h ↦ absurd h not_isWeaklyNestedCanalizing_cdh1Rule,
      fun h ↦ absurd h not_isSoftlyNestedCanalizing_cdh1Rule⟩
  · exact ⟨fun h ↦ absurd h not_isWeaklyNestedCanalizing_emtRule,
      fun h ↦ absurd h not_isSoftlyNestedCanalizing_emtRule⟩
  · exact ⟨fun _ ↦ isSoftlyNestedCanalizing_stat5Rule, fun _ ↦ isWeaklyNestedCanalizing_stat5Rule⟩
  · exact ⟨fun h ↦ absurd h not_isWeaklyNestedCanalizing_mRosRule,
      fun h ↦ absurd h not_isSoftlyNestedCanalizing_mRosRule⟩
  · exact ⟨fun h ↦ absurd h not_isWeaklyNestedCanalizing_cRosRule,
      fun h ↦ absurd h not_isSoftlyNestedCanalizing_cRosRule⟩
  · exact ⟨fun h ↦ absurd h not_isWeaklyNestedCanalizing_cNadphNadpRule,
      fun h ↦ absurd h not_isSoftlyNestedCanalizing_cNadphNadpRule⟩
  · exact ⟨fun h ↦ absurd h not_isWeaklyNestedCanalizing_derRule,
      fun h ↦ absurd h not_isSoftlyNestedCanalizing_derRule⟩
  · exact ⟨fun h ↦ absurd h not_isWeaklyNestedCanalizing_e2f1Rule,
      fun h ↦ absurd h not_isSoftlyNestedCanalizing_e2f1Rule⟩
  · exact ⟨fun h ↦ absurd h not_isWeaklyNestedCanalizing_spi1Rule,
      fun h ↦ absurd h not_isSoftlyNestedCanalizing_spi1Rule⟩

end DatasetSituations

/-! ### Prop-Backed Dataset Arity Distribution (Table `tab:prop`, Column 2) -/

section DatasetArityCounts

/-- List of `IsSoftlyNestedCanalizingFun` propositions for all compiled biological rules of arity
`n` (`n = 1, ..., 9`) in Appendix Tables `tab:MVrulesS3`–`tab:MVrulesC2`. -/
def rulesByArity : ℕ → List Prop
  | 1 =>
    [IsSoftlyNestedCanalizingFun il12rb1Rule,
     IsSoftlyNestedCanalizingFun il4raRule,
     IsSoftlyNestedCanalizingFun drkRule,
     IsSoftlyNestedCanalizingFun dsor1Rule,
     IsSoftlyNestedCanalizingFun pntRule,
     IsSoftlyNestedCanalizingFun sosRule,
     IsSoftlyNestedCanalizingFun mCaRule]
  | 2 =>
    [IsSoftlyNestedCanalizingFun mGshGssgRule,
     IsSoftlyNestedCanalizingFun mdHRule,
     IsSoftlyNestedCanalizingFun mQh2QRule,
     IsSoftlyNestedCanalizingFun mTrxRule,
     IsSoftlyNestedCanalizingFun cGshGssgRule,
     IsSoftlyNestedCanalizingFun atmRule,
     IsSoftlyNestedCanalizingFun chekRule,
     IsSoftlyNestedCanalizingFun riRule,
     IsSoftlyNestedCanalizingFun mGpxRule,
     IsSoftlyNestedCanalizingFun cTrxRule,
     IsSoftlyNestedCanalizingFun cGpxRule,
     IsSoftlyNestedCanalizingFun mNntRule,
     IsSoftlyNestedCanalizingFun mNadphNadpRule,
     IsSoftlyNestedCanalizingFun mGrRule,
     IsSoftlyNestedCanalizingFun mTrRule,
     IsSoftlyNestedCanalizingFun cGrRule,
     IsSoftlyNestedCanalizingFun cTrRule,
     IsSoftlyNestedCanalizingFun vimRule,
     IsSoftlyNestedCanalizingFun cdh1Rule,
     IsSoftlyNestedCanalizingFun emtRule]
  | 3 =>
    [IsSoftlyNestedCanalizingFun e2f3Rule,
     IsSoftlyNestedCanalizingFun twiRule,
     IsSoftlyNestedCanalizingFun rasRule,
     IsSoftlyNestedCanalizingFun madMedRule,
     IsSoftlyNestedCanalizingFun stat5Rule,
     IsSoftlyNestedCanalizingFun cNadphNadpRule]
  | 4 =>
    [IsSoftlyNestedCanalizingFun rafRule,
     IsSoftlyNestedCanalizingFun mNadhNadRule,
     IsSoftlyNestedCanalizingFun krebsCycleRule,
     IsSoftlyNestedCanalizingFun il4rRule,
     IsSoftlyNestedCanalizingFun cCaRule]
  | 5 =>
    [IsSoftlyNestedCanalizingFun il2rRule,
     IsSoftlyNestedCanalizingFun hopRule,
     IsSoftlyNestedCanalizingFun eSplRule]
  | 6 =>
    [IsSoftlyNestedCanalizingFun stat92eRule,
     IsSoftlyNestedCanalizingFun tkvRule,
     IsSoftlyNestedCanalizingFun mRosRule,
     IsSoftlyNestedCanalizingFun derRule,
     IsSoftlyNestedCanalizingFun e2f1Rule]
  | 7 => [IsSoftlyNestedCanalizingFun cRosRule]
  | 8 => []
  | 9 => [IsSoftlyNestedCanalizingFun spi1Rule]
  | _ => []

private lemma rulesByArity_1 :
    rulesByArity 1 =
      [IsSoftlyNestedCanalizingFun il12rb1Rule, IsSoftlyNestedCanalizingFun il4raRule,
       IsSoftlyNestedCanalizingFun drkRule, IsSoftlyNestedCanalizingFun dsor1Rule,
       IsSoftlyNestedCanalizingFun pntRule, IsSoftlyNestedCanalizingFun sosRule,
       IsSoftlyNestedCanalizingFun mCaRule] := rfl

private lemma rulesByArity_2 :
    rulesByArity 2 =
      [IsSoftlyNestedCanalizingFun mGshGssgRule, IsSoftlyNestedCanalizingFun mdHRule,
       IsSoftlyNestedCanalizingFun mQh2QRule, IsSoftlyNestedCanalizingFun mTrxRule,
       IsSoftlyNestedCanalizingFun cGshGssgRule, IsSoftlyNestedCanalizingFun atmRule,
       IsSoftlyNestedCanalizingFun chekRule, IsSoftlyNestedCanalizingFun riRule,
       IsSoftlyNestedCanalizingFun mGpxRule, IsSoftlyNestedCanalizingFun cTrxRule,
       IsSoftlyNestedCanalizingFun cGpxRule, IsSoftlyNestedCanalizingFun mNntRule,
       IsSoftlyNestedCanalizingFun mNadphNadpRule, IsSoftlyNestedCanalizingFun mGrRule,
       IsSoftlyNestedCanalizingFun mTrRule, IsSoftlyNestedCanalizingFun cGrRule,
       IsSoftlyNestedCanalizingFun cTrRule, IsSoftlyNestedCanalizingFun vimRule,
       IsSoftlyNestedCanalizingFun cdh1Rule, IsSoftlyNestedCanalizingFun emtRule] := rfl

private lemma rulesByArity_3 :
    rulesByArity 3 =
      [IsSoftlyNestedCanalizingFun e2f3Rule, IsSoftlyNestedCanalizingFun twiRule,
       IsSoftlyNestedCanalizingFun rasRule, IsSoftlyNestedCanalizingFun madMedRule,
       IsSoftlyNestedCanalizingFun stat5Rule, IsSoftlyNestedCanalizingFun cNadphNadpRule] := rfl

private lemma rulesByArity_4 :
    rulesByArity 4 =
      [IsSoftlyNestedCanalizingFun rafRule, IsSoftlyNestedCanalizingFun mNadhNadRule,
       IsSoftlyNestedCanalizingFun krebsCycleRule, IsSoftlyNestedCanalizingFun il4rRule,
       IsSoftlyNestedCanalizingFun cCaRule] := rfl

private lemma rulesByArity_5 :
    rulesByArity 5 =
      [IsSoftlyNestedCanalizingFun il2rRule, IsSoftlyNestedCanalizingFun hopRule,
       IsSoftlyNestedCanalizingFun eSplRule] := rfl

private lemma rulesByArity_6 :
    rulesByArity 6 =
      [IsSoftlyNestedCanalizingFun stat92eRule, IsSoftlyNestedCanalizingFun tkvRule,
       IsSoftlyNestedCanalizingFun mRosRule, IsSoftlyNestedCanalizingFun derRule,
       IsSoftlyNestedCanalizingFun e2f1Rule] := rfl

private lemma rulesByArity_7 : rulesByArity 7 = [IsSoftlyNestedCanalizingFun cRosRule] := rfl
private lemma rulesByArity_8 : rulesByArity 8 = [] := rfl
private lemma rulesByArity_9 : rulesByArity 9 = [IsSoftlyNestedCanalizingFun spi1Rule] := rfl

/-- Number of propositions holding in a `List Prop`. -/
noncomputable def countTrueProps : List Prop → ℕ
  | [] => 0
  | P :: Ps => (if Classical.propDecidable P |>.decide then 1 else 0) + countTrueProps Ps

@[simp]
private lemma countTrueProps_nil : countTrueProps [] = 0 := rfl

private lemma countTrueProps_cons_true {P : Prop} (h : P) (Ps : List Prop) :
    countTrueProps (P :: Ps) = 1 + countTrueProps Ps := by
  dsimp only [countTrueProps]
  cases hc : (Classical.propDecidable P) with
  | isFalse hf => exact absurd h hf
  | isTrue _ => rfl

private lemma countTrueProps_cons_false {P : Prop} (h : ¬ P) (Ps : List Prop) :
    countTrueProps (P :: Ps) = countTrueProps Ps := by
  dsimp only [countTrueProps]
  cases hc : (Classical.propDecidable P) with
  | isTrue ht => exact absurd ht h
  | isFalse _ => exact Nat.zero_add _

/-- Number of compiled biological rules of arity `n` that satisfy `IsSoftlyNestedCanalizingFun`. -/
noncomputable def datasetSncCount (n : ℕ) : ℕ :=
  countTrueProps (rulesByArity n)

/-- Total number of compiled biological rules of arity `n` in the 48-rule dataset. -/
def datasetTotalCount (n : ℕ) : ℕ :=
  (rulesByArity n).length

/-- Observed proportion of SNC rules among compiled biological rules of arity `n`. -/
noncomputable def datasetSncProp (n : ℕ) : ℚ :=
  (datasetSncCount n : ℚ) / (datasetTotalCount n : ℚ)

/-- Exact total rule counts by arity `(7, 20, 6, 5, 3, 5, 1, 0, 1)`, summing to `48`. -/
theorem datasetTotalCount_values :
    datasetTotalCount 1 = 7 ∧
    datasetTotalCount 2 = 20 ∧
    datasetTotalCount 3 = 6 ∧
    datasetTotalCount 4 = 5 ∧
    datasetTotalCount 5 = 3 ∧
    datasetTotalCount 6 = 5 ∧
    datasetTotalCount 7 = 1 ∧
    datasetTotalCount 8 = 0 ∧
    datasetTotalCount 9 = 1 ∧
    (∑ n ∈ Finset.Icc 1 9, datasetTotalCount n) = 48 := by
  decide

/-- Exact Prop-verified SNC rule counts by arity `(7, 14, 3, 1, 1, 2, 0, 0, 0)`, summing to `28`
(clarifying Table `tab:prop` where `n = 2` listed `16`, `n = 5` listed `0`, and `n = 8` listed
`1`). -/
theorem datasetSncCount_values :
    datasetSncCount 1 = 7 ∧
    datasetSncCount 2 = 14 ∧
    datasetSncCount 3 = 3 ∧
    datasetSncCount 4 = 1 ∧
    datasetSncCount 5 = 1 ∧
    datasetSncCount 6 = 2 ∧
    datasetSncCount 7 = 0 ∧
    datasetSncCount 8 = 0 ∧
    datasetSncCount 9 = 0 ∧
    (∑ n ∈ Finset.Icc 1 9, datasetSncCount n) = 28 := by
  have h1 : datasetSncCount 1 = 7 := by
    rw [datasetSncCount, rulesByArity_1,
      countTrueProps_cons_true isSoftlyNestedCanalizing_il12rb1Rule,
      countTrueProps_cons_true isSoftlyNestedCanalizing_il4raRule,
      countTrueProps_cons_true isSoftlyNestedCanalizing_drkRule,
      countTrueProps_cons_true isSoftlyNestedCanalizing_dsor1Rule,
      countTrueProps_cons_true isSoftlyNestedCanalizing_pntRule,
      countTrueProps_cons_true isSoftlyNestedCanalizing_sosRule,
      countTrueProps_cons_true isSoftlyNestedCanalizing_mCaRule, countTrueProps_nil]
  have h2 : datasetSncCount 2 = 14 := by
    rw [datasetSncCount, rulesByArity_2,
      countTrueProps_cons_true isSoftlyNestedCanalizing_mGshGssgRule,
      countTrueProps_cons_true isSoftlyNestedCanalizing_mdHRule,
      countTrueProps_cons_true isSoftlyNestedCanalizing_mQh2QRule,
      countTrueProps_cons_true isSoftlyNestedCanalizing_mTrxRule,
      countTrueProps_cons_true isSoftlyNestedCanalizing_cGshGssgRule,
      countTrueProps_cons_false not_isSoftlyNestedCanalizing_atmRule,
      countTrueProps_cons_false not_isSoftlyNestedCanalizing_chekRule,
      countTrueProps_cons_true isSoftlyNestedCanalizing_riRule,
      countTrueProps_cons_true isSoftlyNestedCanalizing_mGpxRule,
      countTrueProps_cons_true isSoftlyNestedCanalizing_cTrxRule,
      countTrueProps_cons_true isSoftlyNestedCanalizing_cGpxRule,
      countTrueProps_cons_true isSoftlyNestedCanalizing_mNntRule,
      countTrueProps_cons_false not_isSoftlyNestedCanalizing_mNadphNadpRule,
      countTrueProps_cons_true isSoftlyNestedCanalizing_mGrRule,
      countTrueProps_cons_true isSoftlyNestedCanalizing_mTrRule,
      countTrueProps_cons_true isSoftlyNestedCanalizing_cGrRule,
      countTrueProps_cons_true isSoftlyNestedCanalizing_cTrRule,
      countTrueProps_cons_false not_isSoftlyNestedCanalizing_vimRule,
      countTrueProps_cons_false not_isSoftlyNestedCanalizing_cdh1Rule,
      countTrueProps_cons_false not_isSoftlyNestedCanalizing_emtRule, countTrueProps_nil]
  have h3 : datasetSncCount 3 = 3 := by
    rw [datasetSncCount, rulesByArity_3,
      countTrueProps_cons_true isSoftlyNestedCanalizing_e2f3Rule,
      countTrueProps_cons_true isSoftlyNestedCanalizing_twiRule,
      countTrueProps_cons_false not_isSoftlyNestedCanalizing_rasRule,
      countTrueProps_cons_false not_isSoftlyNestedCanalizing_madMedRule,
      countTrueProps_cons_true isSoftlyNestedCanalizing_stat5Rule,
      countTrueProps_cons_false not_isSoftlyNestedCanalizing_cNadphNadpRule, countTrueProps_nil]
  have h4 : datasetSncCount 4 = 1 := by
    rw [datasetSncCount, rulesByArity_4,
      countTrueProps_cons_true isSoftlyNestedCanalizing_rafRule,
      countTrueProps_cons_false not_isSoftlyNestedCanalizing_mNadhNadRule,
      countTrueProps_cons_false not_isSoftlyNestedCanalizing_krebsCycleRule,
      countTrueProps_cons_false not_isSoftlyNestedCanalizing_il4rRule,
      countTrueProps_cons_false not_isSoftlyNestedCanalizing_cCaRule, countTrueProps_nil]
  have h5 : datasetSncCount 5 = 1 := by
    rw [datasetSncCount, rulesByArity_5,
      countTrueProps_cons_false not_isSoftlyNestedCanalizing_il2rRule,
      countTrueProps_cons_false not_isSoftlyNestedCanalizing_hopRule,
      countTrueProps_cons_true isSoftlyNestedCanalizing_eSplRule, countTrueProps_nil]
  have h6 : datasetSncCount 6 = 2 := by
    rw [datasetSncCount, rulesByArity_6,
      countTrueProps_cons_true isSoftlyNestedCanalizing_stat92eRule,
      countTrueProps_cons_true isSoftlyNestedCanalizing_tkvRule,
      countTrueProps_cons_false not_isSoftlyNestedCanalizing_mRosRule,
      countTrueProps_cons_false not_isSoftlyNestedCanalizing_derRule,
      countTrueProps_cons_false not_isSoftlyNestedCanalizing_e2f1Rule, countTrueProps_nil]
  have h7 : datasetSncCount 7 = 0 := by
    rw [datasetSncCount, rulesByArity_7,
      countTrueProps_cons_false not_isSoftlyNestedCanalizing_cRosRule, countTrueProps_nil]
  have h8 : datasetSncCount 8 = 0 := by rw [datasetSncCount, rulesByArity_8, countTrueProps_nil]
  have h9 : datasetSncCount 9 = 0 := by
    rw [datasetSncCount, rulesByArity_9,
      countTrueProps_cons_false not_isSoftlyNestedCanalizing_spi1Rule, countTrueProps_nil]
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_⟩
  have hIcc : Finset.Icc 1 9 = ({1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset ℕ) := by decide
  rw [hIcc]
  simp [h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-- Observed SNC proportions across arities `n = 1, ..., 9` in the compiled 48-rule dataset. -/
theorem datasetSncProp_values :
    datasetSncProp 1 = 1 ∧
    datasetSncProp 2 = 7 / 10 ∧
    datasetSncProp 3 = 1 / 2 ∧
    datasetSncProp 4 = 1 / 5 ∧
    datasetSncProp 5 = 1 / 3 ∧
    datasetSncProp 6 = 2 / 5 ∧
    datasetSncProp 7 = 0 ∧
    datasetSncProp 9 = 0 := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, _, s9, _⟩ := datasetSncCount_values
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, _, t9, _⟩ := datasetTotalCount_values
  dsimp only [datasetSncProp]
  rw [s1, s2, s3, s4, s5, s6, s7, s9, t1, t2, t3, t4, t5, t6, t7, t9]
  norm_num

end DatasetArityCounts

/-! ### True SNC Proportion vs. `upPropSNCByNbVars` and Table `tab:prop` Bounds -/

section TheoreticalProportion

/-- Exact cardinality of softly nested canalizing functions `((j : Fin n) → Fin (k j)) → Fin 3`. -/
noncomputable def sncCard {n : ℕ} (k : Fin n → ℕ) : ℕ :=
  @Fintype.card {f : ((j : Fin n) → Fin (k j)) → Fin 3 // IsSoftlyNestedCanalizingFun f}
    (@Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance)

/-- Sorted mixed-arity vector `(2, ..., 2, 3, ..., 3)` on `Fin n` with `n - i` binary coordinates
followed by `i` ternary coordinates. -/
def sortedArities (n i : ℕ) (j : Fin n) : ℕ :=
  if j.1 < n - i then 2 else 3

private lemma ofFn_sortedArities (n i : ℕ) (hi : i ≤ n) :
    List.ofFn (sortedArities n i) = List.replicate (n - i) 2 ++ List.replicate i 3 := by
  refine List.ext_getElem (by simp; omega) fun idx h1 h2 ↦ ?_
  simp only [List.length_ofFn] at h1
  simp only [List.getElem_ofFn, sortedArities]
  by_cases hlt : idx < n - i
  · rw [ite_eq_left hlt, List.getElem_append_left (by simp [hlt]), List.getElem_replicate]
  · rw [ite_eq_right hlt, List.getElem_append_right (by simp; omega), List.getElem_replicate]

/-- Set of mixed binary/ternary arity vectors `k : Fin n → ℕ` with `k j ∈ {2, 3}` for every `j`. -/
def binaryTernaryArities (n : ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun _ : Fin n ↦ ({2, 3} : Finset ℕ)

/-- Exact theoretical proportion of ternary SNC functions among all functions
`((j : Fin n) → Fin (k j)) → Fin 3` across all `2^n` arity tuples `k ∈ {2, 3}^n`. -/
noncomputable def sncPropByNbVars (n : ℕ) : ℚ :=
  (∑ k ∈ binaryTernaryArities n, (sncCard k : ℚ)) /
  (∑ k ∈ binaryTernaryArities n, ((3 ^ ∏ j : Fin n, k j : ℕ) : ℚ))

private lemma sncCard_le_total {n : ℕ} (k : Fin n → ℕ) :
    sncCard k ≤ 3 ^ ∏ j : Fin n, k j := by
  classical
  have heq : sncCard k =
      Fintype.card {f : ((j : Fin n) → Fin (k j)) → Fin 3 // IsSoftlyNestedCanalizingFun f} :=
    Fintype.card_congr (Equiv.refl _)
  calc sncCard k
      = Fintype.card {f : ((j : Fin n) → Fin (k j)) → Fin 3 // IsSoftlyNestedCanalizingFun f} := heq
    _ ≤ Fintype.card (((j : Fin n) → Fin (k j)) → Fin 3) := Fintype.card_subtype_le _
    _ = 3 ^ ∏ j : Fin n, k j := by simp [Fintype.card_pi, Fintype.card_fin]

/-- The true SNC proportion `sncPropByNbVars n` never exceeds `1` (matching column 3 at `n = 1`). -/
theorem sncPropByNbVars_le_one (n : ℕ) :
    sncPropByNbVars n ≤ 1 := by
  rw [sncPropByNbVars]
  have hden_pos : (0 : ℚ) < ∑ k ∈ binaryTernaryArities n, ((3 ^ ∏ j : Fin n, k j : ℕ) : ℚ) := by
    have hmem : (fun _ : Fin n ↦ 2) ∈ binaryTernaryArities n := by
      simp [binaryTernaryArities, Fintype.mem_piFinset]
    exact lt_of_lt_of_le (by positivity)
      (Finset.single_le_sum (fun _ _ ↦ by positivity) hmem)
  rw [div_le_one hden_pos]
  exact Finset.sum_le_sum fun k _ ↦ by exact_mod_cast sncCard_le_total k

private lemma snc_reindex_domain {n : ℕ} {β : Type*} (σ : Equiv.Perm (Fin n))
    {Ω : Fin n → Finset ℤ} {f : Domain Ω → β} (hf : IsSoftlyNestedCanalizing Ω f) :
    IsSoftlyNestedCanalizing (Ω ∘ σ) (fun y ↦ f (fun i ↦ ⟨(y (σ.symm i)).1, by
      simpa [Function.comp_apply] using (y (σ.symm i)).2⟩)) := by
  induction hf with
  | base Ω f hne hcard =>
    refine .base (Ω ∘ σ) _ (fun j ↦ hne (σ j)) ?_
    rw [card_domain_eq_one_iff] at hcard ⊢
    exact fun j ↦ hcard (σ j)
  | step Ω f hne hcard i hi a ha hext b hcan _ ih =>
    have hne' : ∀ j, ((Ω ∘ σ) j).Nonempty := fun j ↦ hne (σ j)
    let j₀ := σ.symm i
    have hj₀ : σ j₀ = i := σ.apply_symm_apply i
    have hi' : 2 ≤ ((Ω ∘ σ) j₀).card := by simpa [Function.comp_apply, hj₀] using hi
    have hcard' : 1 < Fintype.card (Domain (Ω ∘ σ)) :=
      (one_lt_card_domain_iff (Ω ∘ σ) hne').mpr ⟨j₀, hi'⟩
    have ha' : a ∈ (Ω ∘ σ) j₀ := by simpa [Function.comp_apply, hj₀] using ha
    have hext' : a = ((Ω ∘ σ) j₀).min' (hne' j₀) ∨ a = ((Ω ∘ σ) j₀).max' (hne' j₀) := by
      simpa [Function.comp_apply, hj₀] using hext
    refine .step (Ω ∘ σ) _ hne' hcard' j₀ hi' a ha' hext' b (fun y hy ↦ ?_) ?_
    · exact hcan _ (by simpa [j₀] using hy)
    · have hdom : (restrictDomain Ω i a) ∘ σ = restrictDomain (Ω ∘ σ) j₀ a := by
        ext j z
        by_cases hj : j = j₀
        · subst hj; simp [Function.comp_apply, hj₀]
        · have hσ : σ j ≠ i := fun h ↦ hj (by rw [← hj₀] at h; exact σ.injective h)
          simp [Function.comp_apply, hj, hσ]
      exact ih.congr_domain hdom fun x₁ x₂ hx ↦ by
        simp only [restrictFun_apply]
        congr 1; funext m; apply Subtype.ext
        exact hx (σ.symm m)

private lemma isSoftlyNestedCanalizingFun_reindex {n : ℕ} {k : Fin n → ℕ}
    (σ : Equiv.Perm (Fin n)) {f : ((i : Fin n) → Fin (k i)) → Fin 3}
    (hf : IsSoftlyNestedCanalizingFun f) :
    IsSoftlyNestedCanalizingFun
      (fun y : (j : Fin n) → Fin (k (σ j)) ↦
        f (fun i ↦ Fin.cast (congrArg k (σ.apply_symm_apply i)) (y (σ.symm i)))) := by
  rw [isSoftlyNestedCanalizingFun_def] at hf ⊢
  refine (snc_reindex_domain σ hf).of_fun_eq fun y ↦ ?_
  simp only [liftFun_apply]
  rfl

private lemma sncCard_le_reindex {n : ℕ} (k : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    sncCard (k ∘ σ) ≤ sncCard k := by
  classical
  have h1 : sncCard (k ∘ σ) =
      Fintype.card {f : ((j : Fin n) → Fin (k (σ j))) → Fin 3 // IsSoftlyNestedCanalizingFun f} :=
    Fintype.card_congr (Equiv.refl _)
  have h2 : sncCard k =
      Fintype.card {f : ((i : Fin n) → Fin (k i)) → Fin 3 // IsSoftlyNestedCanalizingFun f} :=
    Fintype.card_congr (Equiv.refl _)
  rw [h1, h2]
  let φ : {f : ((j : Fin n) → Fin (k (σ j))) → Fin 3 // IsSoftlyNestedCanalizingFun f} →
      {f : ((i : Fin n) → Fin (k i)) → Fin 3 // IsSoftlyNestedCanalizingFun f} :=
    fun f ↦
      ⟨fun x ↦ f.1 (fun j ↦ x (σ j)), by
        have hf := isSoftlyNestedCanalizingFun_reindex (k := k ∘ σ) σ.symm f.2
        rw [isSoftlyNestedCanalizingFun_def] at hf ⊢
        refine hf.congr_domain (by ext i z; simp [Function.comp_apply]) fun x₁ x₂ hx ↦ ?_
        simp only [liftFun_apply]
        refine congrArg f.1 (funext fun j ↦ Fin.ext ?_)
        have hxj := hx (σ j)
        simp only [finEquivIntRange_symm_apply, Fin.val_cast, Equiv.symm_symm]
        exact congrArg Int.toNat hxj⟩
  refine Fintype.card_le_of_injective φ fun f₁ f₂ heq ↦ ?_
  apply Subtype.ext; funext y
  have hval := congrFun (congrArg Subtype.val heq)
    (fun i ↦ Fin.cast (congrArg k (σ.apply_symm_apply i)) (y (σ.symm i)))
  dsimp only [φ] at hval
  have hy : (fun j : Fin n ↦ Fin.cast (congrArg k (σ.apply_symm_apply (σ j)))
      (y (σ.symm (σ j)))) = y := by
    funext j; apply Fin.ext
    rw [Fin.val_cast]
    exact congrArg (fun idx : Fin n ↦ (y idx).1) (σ.symm_apply_apply j)
  rwa [hy] at hval

private lemma sncCard_reindex {n : ℕ} (k : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    sncCard (k ∘ σ) = sncCard k := by
  refine le_antisymm (sncCard_le_reindex k σ) ?_
  have hinv := sncCard_le_reindex (k ∘ σ) σ.symm
  have hcomp : (k ∘ σ) ∘ σ.symm = k := by ext i; simp
  rwa [hcomp] at hinv

private lemma exists_perm_sortedArities {n : ℕ} {k : Fin n → ℕ}
    (hk : ∀ j, k j = 2 ∨ k j = 3) :
    ∃ σ : Equiv.Perm (Fin n),
      sortedArities n (Finset.univ.filter fun j : Fin n ↦ k j = 3).card = k ∘ σ := by
  classical
  set S₃ := Finset.univ.filter fun j : Fin n ↦ k j = 3
  set S₂ := Finset.univ.filter fun j : Fin n ↦ k j ≠ 3
  have hcard₂ : S₂.card = n - S₃.card := by
    have hdisj : Disjoint S₃ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hunion : S₃ ∪ S₂ = Finset.univ := by
      ext j; simp only [S₃, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact em _
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at htot
    omega
  let T₂ := Finset.univ.filter fun j : Fin n ↦ j.1 < n - S₃.card
  have hT₂_card : T₂.card = S₂.card := by
    have hle : S₃.card ≤ n := by
      calc S₃.card
          ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = n := Fintype.card_fin n
    have hbij : T₂.card = (Finset.range (n - S₃.card)).card := by
      refine Finset.card_bij (fun j _ ↦ j.1)
        (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
        (fun j₁ _ j₂ _ h ↦ Fin.ext h)
        fun m hm ↦ ⟨⟨m, by rw [Finset.mem_range] at hm; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩
    rw [hbij, Finset.card_range, hcard₂]
  have hT₃_card : (Finset.univ.filter fun j : Fin n ↦ ¬ j.1 < n - S₃.card).card = S₃.card := by
    have hdisj : Disjoint T₂ (Finset.univ.filter fun j : Fin n ↦ ¬ j.1 < n - S₃.card) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hunion :
        T₂ ∪ (Finset.univ.filter fun j : Fin n ↦ ¬ j.1 < n - S₃.card) = Finset.univ := by
      ext j; simp only [T₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact em _
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hT₂_card, hcard₂] at htot
    have hle : S₃.card ≤ n := by
      calc S₃.card
          ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = n := Fintype.card_fin n
    omega
  let e₂ : {j : Fin n // j.1 < n - S₃.card} ≃ {j : Fin n // k j ≠ 3} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact hT₂_card)
  let e₃ : {j : Fin n // ¬ j.1 < n - S₃.card} ≃ {j : Fin n // ¬ k j ≠ 3} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      convert hT₃_card using 2
      ext j; simp [S₃])
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (fun j : Fin n ↦ j.1 < n - S₃.card)).symm.trans
      ((Equiv.sumCongr e₂ e₃).trans (Equiv.sumCompl (fun j : Fin n ↦ k j ≠ 3)))
  refine ⟨σ, funext fun j ↦ ?_⟩
  simp only [sortedArities, Function.comp_apply]
  by_cases hj : j.1 < n - S₃.card
  · rw [ite_eq_left hj]
    have hσ : σ j = (e₂ ⟨j, hj⟩).1 := by simp [σ, Equiv.sumCompl, hj]
    rw [hσ]
    exact ((hk _).resolve_right (e₂ ⟨j, hj⟩).2).symm
  · rw [ite_eq_right hj]
    have hσ : σ j = (e₃ ⟨j, hj⟩).1 := by simp [σ, Equiv.sumCompl, hj]
    rw [hσ]
    exact (not_not.mp (e₃ ⟨j, hj⟩).2).symm

private lemma card_arities_with_i_threes (n i : ℕ) :
    ((binaryTernaryArities n).filter
      (fun k ↦ (Finset.univ.filter fun j : Fin n ↦ k j = 3).card = i)).card =
    n.choose i := by
  let toSet : (Fin n → ℕ) → Finset (Fin n) := fun k ↦ Finset.univ.filter fun j ↦ k j = 3
  let fromSet : Finset (Fin n) → (Fin n → ℕ) := fun S j ↦ if j ∈ S then 3 else 2
  have hbij : ((binaryTernaryArities n).filter (fun k ↦ (toSet k).card = i)).card =
      ((Finset.univ : Finset (Fin n)).powersetCard i).card := by
    refine Finset.card_bij (fun k _ ↦ toSet k) ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hk).2⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 : ∀ j, k₁ j = 2 ∨ k₁ j = 3 := fun j ↦ by
        have hm := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hk₁).1) j
        simpa [or_comm] using hm
      have h2 : ∀ j, k₂ j = 2 ∨ k₂ j = 3 := fun j ↦ by
        have hm := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hk₂).1) j
        simpa [or_comm] using hm
      funext j
      have hmem : j ∈ toSet k₁ ↔ j ∈ toSet k₂ := by rw [heq]
      simp only [toSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      rcases h1 j with h12 | h13 <;> rcases h2 j with h22 | h23
      · rw [h12, h22]
      · exfalso; have := hmem.mpr h23; omega
      · exfalso; have := hmem.mp h13; omega
      · rw [h13, h23]
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      have hto : toSet (fromSet S) = S := by
        ext j; simp only [toSet, fromSet, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with hj <;> simp [hj]
      refine ⟨fromSet S, Finset.mem_filter.mpr ⟨?_, by rw [hto, hS.2]⟩, hto⟩
      rw [binaryTernaryArities, Fintype.mem_piFinset]
      intro j; dsimp only [fromSet]; split_ifs <;> simp
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma sum_tot_symm (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), 3 ^ (3 ^ i * 2 ^ (n - i)) * n.choose i) =
    ∑ i ∈ Finset.range (n + 1), 3 ^ (2 ^ i * 3 ^ (n - i)) * n.choose i := by
  rw [← Finset.sum_range_reflect (fun i ↦ 3 ^ (3 ^ i * 2 ^ (n - i)) * n.choose i) (n + 1)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hsub : n - (n + 1 - 1 - i) = i := by omega
  have hidx : n + 1 - 1 - i = n - i := by omega
  rw [hsub, hidx, mul_comm (3 ^ (n - i)) (2 ^ i), Nat.choose_symm (by omega)]

/-- Section 6 & 7 fundamental bound: for every positive arity `0 < n`, the exact theoretical SNC
proportion `sncPropByNbVars n` is bounded above by `upPropSNCByNbVars n`. -/
theorem sncPropByNbVars_le_upPropSNCByNbVars {n : ℕ} (hn : 0 < n) :
    sncPropByNbVars n ≤ upPropSNCByNbVars n := by
  have hmaps : ∀ k ∈ binaryTernaryArities n,
      (Finset.univ.filter fun j : Fin n ↦ k j = 3).card ∈ Finset.range (n + 1) := by
    intro k _
    rw [Finset.mem_range]
    have hle : (Finset.univ.filter fun j : Fin n ↦ k j = 3).card ≤ n := by
      calc (Finset.univ.filter fun j : Fin n ↦ k j = 3).card
          ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = n := Fintype.card_fin n
    omega
  have hden_eq : (∑ k ∈ binaryTernaryArities n, ((3 ^ ∏ j : Fin n, k j : ℕ) : ℚ)) =
      ∑ i ∈ Finset.range (n + 1), ((3 ^ (2 ^ i * 3 ^ (n - i)) * n.choose i : ℕ) : ℚ) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have h1 : (∑ i ∈ Finset.range (n + 1),
        ∑ k ∈ (binaryTernaryArities n).filter
            (fun k ↦ (Finset.univ.filter fun j : Fin n ↦ k j = 3).card = i),
          ((3 ^ ∏ j : Fin n, k j : ℕ) : ℚ)) =
        ∑ i ∈ Finset.range (n + 1), ((3 ^ (3 ^ i * 2 ^ (n - i)) * n.choose i : ℕ) : ℚ) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hconst : ∀ k ∈ (binaryTernaryArities n).filter
            (fun k ↦ (Finset.univ.filter fun j : Fin n ↦ k j = 3).card = i),
          ((3 ^ ∏ j : Fin n, k j : ℕ) : ℚ) = ((3 ^ (3 ^ i * 2 ^ (n - i)) : ℕ) : ℚ) := by
        intro k hk
        obtain ⟨hk_mem, hcard3⟩ := Finset.mem_filter.mp hk
        have hk23 : ∀ j, k j = 2 ∨ k j = 3 := fun j ↦ by
          have hm := (Fintype.mem_piFinset.mp hk_mem) j
          simpa using hm
        obtain ⟨σ, hσ⟩ := exists_perm_sortedArities hk23
        have hprod_eq : (∏ j : Fin n, k j) = 3 ^ i * 2 ^ (n - i) := by
          have hperm : (∏ j : Fin n, k (σ j)) = ∏ j : Fin n, k j :=
            Equiv.Perm.prod_comp σ Finset.univ k (by simp)
          rw [← hperm]
          have hfn : (fun j : Fin n ↦ k (σ j)) = sortedArities n i := by
            rw [← hcard3]; exact hσ.symm
          rw [Finset.prod_congr rfl fun j _ ↦ congrFun hfn j, ← List.prod_ofFn,
            ofFn_sortedArities n i (by rw [Finset.mem_range] at hi; omega)]
          simp [mul_comm]
        rw [hprod_eq]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
        card_arities_with_i_threes n i]
      push_cast; ring
    rw [h1, ← Nat.cast_sum, sum_tot_symm n, Nat.cast_sum]
  have hnum_le : (∑ k ∈ binaryTernaryArities n, (sncCard k : ℚ)) ≤
      ∑ i ∈ Finset.range (n + 1),
        ((upSNC (List.replicate (n - i) 2 ++ List.replicate i 3) * n.choose i : ℕ) : ℚ) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_le : i ≤ n := by rw [Finset.mem_range] at hi; omega
    have hterm_le : ∀ k ∈ (binaryTernaryArities n).filter
          (fun k ↦ (Finset.univ.filter fun j : Fin n ↦ k j = 3).card = i),
        (sncCard k : ℚ) ≤ (upSNC (List.replicate (n - i) 2 ++ List.replicate i 3) : ℚ) := by
      intro k hk
      obtain ⟨hk_mem, hcard3⟩ := Finset.mem_filter.mp hk
      have hk23 : ∀ j, k j = 2 ∨ k j = 3 := fun j ↦ by
        simpa using (Fintype.mem_piFinset.mp hk_mem) j
      obtain ⟨σ, hσ⟩ := exists_perm_sortedArities hk23
      have hcard_eq : sncCard k = sncCard (sortedArities n i) := by
        rw [← sncCard_reindex k σ, ← hσ, hcard3]
      have hbound : sncCard (sortedArities n i) ≤
          upSNC (List.replicate (n - i) 2 ++ List.replicate i 3) := by
        rw [← ofFn_sortedArities n i hi_le]
        exact card_snc_le_upSNC hn fun j ↦ by
          dsimp only [sortedArities]; split_ifs <;> omega
      rw [hcard_eq]
      exact_mod_cast hbound
    calc (∑ k ∈ (binaryTernaryArities n).filter
            (fun k ↦ (Finset.univ.filter fun j : Fin n ↦ k j = 3).card = i),
          (sncCard k : ℚ))
        ≤ ∑ _k ∈ (binaryTernaryArities n).filter
            (fun k ↦ (Finset.univ.filter fun j : Fin n ↦ k j = 3).card = i),
          (upSNC (List.replicate (n - i) 2 ++ List.replicate i 3) : ℚ) :=
          Finset.sum_le_sum hterm_le
      _ = ((upSNC (List.replicate (n - i) 2 ++ List.replicate i 3) * n.choose i : ℕ) : ℚ) := by
          rw [Finset.sum_const, nsmul_eq_mul, card_arities_with_i_threes n i]
          push_cast; ring
  have hden_pos : (0 : ℚ) <
      ∑ i ∈ Finset.range (n + 1), ((3 ^ (2 ^ i * 3 ^ (n - i)) * n.choose i : ℕ) : ℚ) := by
    let g : ℕ → ℚ := fun i ↦ ((3 ^ (2 ^ i * 3 ^ (n - i)) * n.choose i : ℕ) : ℚ)
    have h0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have ht0 : (0 : ℚ) < g 0 := by
      dsimp only [g]
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, mul_one]
      positivity
    exact lt_of_lt_of_le ht0 (Finset.single_le_sum (f := g) (fun _ _ ↦ by positivity) h0)
  rw [sncPropByNbVars, upPropSNCByNbVars_def, hden_eq]
  exact div_le_div_of_nonneg_right hnum_le hden_pos.le

private def upSNCNum (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n + 1),
    upSNCClosedForm (List.replicate (n - i) 2 ++ List.replicate i 3) * (n.choose i : ℤ)

private def upSNCDen (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), 3 ^ (2 ^ i * 3 ^ (n - i)) * n.choose i

private lemma upPropSNCByNbVars_eq_num_div_den {n : ℕ} (hn : 0 < n) :
    upPropSNCByNbVars n = (upSNCNum n : ℚ) / (upSNCDen n : ℚ) := by
  rw [upPropSNCByNbVars_def]
  have heq_num : ((∑ i ∈ Finset.range (n + 1),
      upSNC (List.replicate (n - i) 2 ++ List.replicate i 3) * n.choose i : ℕ) : ℤ) =
      upSNCNum n := by
    rw [Nat.cast_sum, upSNCNum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [Nat.cast_mul, upSNC_eq_ie _ (by simp; omega) (fun a ha ↦ by
      rcases List.mem_append.mp ha with h2 | h3
      · exact Or.inl (List.mem_replicate.mp h2).2
      · exact Or.inr (List.mem_replicate.mp h3).2)]
  have hnum_q : (∑ i ∈ Finset.range (n + 1),
      ((upSNC (List.replicate (n - i) 2 ++ List.replicate i 3) * n.choose i : ℕ) : ℚ)) =
      (upSNCNum n : ℚ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast heq_num
  have hden_q : (∑ i ∈ Finset.range (n + 1),
      ((3 ^ (2 ^ i * 3 ^ (n - i)) * n.choose i : ℕ) : ℚ)) =
      (upSNCDen n : ℚ) := by
    rw [← Nat.cast_sum, upSNCDen]
  rw [hnum_q, hden_q]

/-- Exact value of `upPropSNCByNbVars 1` (`13 / 4`; the true proportion `sncPropByNbVars 1` is at
most `1` by `sncPropByNbVars_le_one`). -/
theorem upPropSNCByNbVars_one : upPropSNCByNbVars 1 = 13 / 4 := by
  rw [upPropSNCByNbVars_eq_num_div_den Nat.zero_lt_one]
  have hn : upSNCNum 1 = 117 := by decide
  have hd : upSNCDen 1 = 36 := by decide
  rw [hn, hd]; norm_num

/-- Exact value of `upPropSNCByNbVars 2` (`1949 / 2358 ≈ 0.8265 ≤ 0.83`). -/
theorem upPropSNCByNbVars_two : upPropSNCByNbVars 2 = 1949 / 2358 := by
  rw [upPropSNCByNbVars_eq_num_div_den Nat.zero_lt_two]
  have hn : upSNCNum 2 = 17541 := by decide
  have hd : upSNCDen 2 = 21222 := by decide
  rw [hn, hd]; norm_num

/-- Exact value of `upPropSNCByNbVars 3` (`715585 / 847417927482 ≈ 8.444 × 10^{-7}`). -/
theorem upPropSNCByNbVars_three : upPropSNCByNbVars 3 = 715585 / 847417927482 := by
  rw [upPropSNCByNbVars_eq_num_div_den (Nat.zero_lt_succ 2)]
  have hn : upSNCNum 3 = 6440265 := by decide
  have hd : upSNCDen 3 = 7626761347338 := by decide
  rw [hn, hd]; norm_num

/-- Exact value of `upPropSNCByNbVars 4` (`≈ 9.920 × 10^{-30} ≤ 10^{-29}`). -/
theorem upPropSNCByNbVars_four :
    upPropSNCByNbVars 4 = 488777693 / 49269609804807818766351373311050515650 := by
  rw [upPropSNCByNbVars_eq_num_div_den (Nat.zero_lt_succ 3)]
  have hn : upSNCNum 4 = 4398999237 := by decide
  have hd : upSNCDen 4 = 443426488243270368897162359799454640850 := by decide
  rw [hn, hd]; norm_num

/-- Reduced denominator `(∑ i ≤ 5, 3^(2^i * 3^(5-i)) * C(5, i)) / 9` of `upPropSNCByNbVars 5`. -/
def upSNCDenFiveReduced : ℕ :=
  9687738053995662022545674509540085744216356406345501628179 * 10 ^ 57 +
  511001604382978929580094753648212797916470233891465114482

/-- Exact value of `upPropSNCByNbVars 5` (`≈ 5.532 × 10^{-104} ≤ 5.6 × 10^{-104}`). -/
theorem upPropSNCByNbVars_five :
    upPropSNCByNbVars 5 = 535935175753 / (upSNCDenFiveReduced : ℚ) := by
  rw [upPropSNCByNbVars_eq_num_div_den (Nat.zero_lt_succ 4)]
  have hn : (upSNCNum 5 : ℚ) = 9 * 535935175753 := by
    have hn_int : upSNCNum 5 = 4823416581777 := by decide
    rw [hn_int]; norm_num
  have hd : upSNCDen 5 = 9 * upSNCDenFiveReduced := by decide
  rw [hn, hd, Nat.cast_mul, Nat.cast_ofNat]
  exact mul_div_mul_left _ _ (by norm_num : (9 : ℚ) ≠ 0)

private lemma upPropSNCByNbVars_large_bound {n : ℕ} (hn6 : 6 ≤ n) (hn9 : n ≤ 9) :
    upPropSNCByNbVars n ≤ 56 / 10 ^ 105 := by
  have hnum_le : ∑ i ∈ Finset.range (n + 1),
      upSNC (List.replicate (n - i) 2 ++ List.replicate i 3) * n.choose i ≤ 10 ^ 34 := by
    have hall : ∑ i ∈ Finset.range (n + 1),
        upSNC (List.replicate (n - i) 2 ++ List.replicate i 3) * n.choose i ≤
        ∑ i ∈ Finset.range (n + 1),
          upSNCAllRows (List.replicate (n - i) 2 ++ List.replicate i 3) * n.choose i := by
      refine Finset.sum_le_sum fun i hi ↦ Nat.mul_le_mul_right _ ?_
      have hi_le : i ≤ n := by rw [Finset.mem_range] at hi; omega
      refine upSNC_le_allRows _ (by simp; omega) fun a ha ↦ ?_
      rcases List.mem_append.mp ha with h2 | h3
      · exact Or.inl (List.mem_replicate.mp h2).2
      · exact Or.inr (List.mem_replicate.mp h3).2
    refine hall.trans ?_
    rcases (by omega : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9) with rfl | rfl | rfl | rfl <;> decide
  have hden_ge : 10 ^ 150 ≤ upSNCDen n := by
    let g : ℕ → ℕ := fun i ↦ 3 ^ (2 ^ i * 3 ^ (n - i)) * n.choose i
    have h0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hterm0 : 3 ^ (3 ^ n) ≤ upSNCDen n := by
      have heq : g 0 = 3 ^ (3 ^ n) := by simp [g]
      rw [← heq, upSNCDen]
      exact Finset.single_le_sum (f := g) (fun _ _ ↦ Nat.zero_le _) h0
    let M : ℕ := 315
    have hM : M = 21 * 15 := rfl
    have hexp : M ≤ 3 ^ n := by
      calc M ≤ 3 ^ 6 := by decide
        _ ≤ 3 ^ n := Nat.pow_le_pow_right (Nat.succ_pos 2) hn6
    have hbase : 10 ^ 10 ≤ 3 ^ 21 := by decide
    have hpow15 : 10 ^ 150 ≤ (3 ^ 21) ^ 15 := by
      have h150 : 150 = 10 * 15 := by decide
      rw [h150, pow_mul]
      exact Nat.pow_le_pow_left hbase 15
    have hpowM : (3 ^ 21) ^ 15 ≤ 3 ^ (3 ^ n) := by
      rw [← pow_mul, ← hM]
      exact Nat.pow_le_pow_right (Nat.succ_pos 2) hexp
    exact hpow15.trans (hpowM.trans hterm0)
  have hden_pos : (0 : ℚ) < (upSNCDen n : ℚ) := by
    have hpos : 0 < 10 ^ 150 := by positivity
    exact_mod_cast hpos.trans_le hden_ge
  have hden_q : (∑ i ∈ Finset.range (n + 1),
      ((3 ^ (2 ^ i * 3 ^ (n - i)) * n.choose i : ℕ) : ℚ)) = (upSNCDen n : ℚ) := by
    rw [← Nat.cast_sum, upSNCDen]
  rw [upPropSNCByNbVars_def, hden_q, ← Nat.cast_sum, div_le_div_iff₀ hden_pos (by positivity)]
  have hnat : (∑ i ∈ Finset.range (n + 1),
      upSNC (List.replicate (n - i) 2 ++ List.replicate i 3) * n.choose i) * 10 ^ 105 ≤
      56 * upSNCDen n := by
    calc (∑ i ∈ Finset.range (n + 1),
          upSNC (List.replicate (n - i) 2 ++ List.replicate i 3) * n.choose i) * 10 ^ 105
        ≤ 10 ^ 34 * 10 ^ 105 := Nat.mul_le_mul_right _ hnum_le
      _ = 10 ^ 139 := by rw [← pow_add]
      _ ≤ 56 * 10 ^ 150 := by
          calc 10 ^ 139 = 1 * 10 ^ 139 := (one_mul _).symm
            _ ≤ 56 * 10 ^ 150 :=
              Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by decide) (by decide))
      _ ≤ 56 * upSNCDen n := Nat.mul_le_mul_left 56 hden_ge
  exact_mod_cast hnat

/-- Verification of every upper-bound entry in Table `\label{tab:prop}` (column 3) for
`upPropSNCByNbVars` across `n = 2, ..., 9`. -/
theorem upPropSNCByNbVars_bounds :
    upPropSNCByNbVars 2 ≤ 83 / 100 ∧
    upPropSNCByNbVars 3 ≤ 85 / 10 ^ 8 ∧
    upPropSNCByNbVars 4 ≤ 1 / 10 ^ 29 ∧
    upPropSNCByNbVars 5 ≤ 56 / 10 ^ 105 ∧
    upPropSNCByNbVars 6 ≤ 56 / 10 ^ 105 ∧
    upPropSNCByNbVars 7 ≤ 56 / 10 ^ 105 ∧
    upPropSNCByNbVars 8 ≤ 56 / 10 ^ 105 ∧
    upPropSNCByNbVars 9 ≤ 56 / 10 ^ 105 := by
  refine ⟨?_, ?_, ?_, ?_,
    upPropSNCByNbVars_large_bound (by decide) (by decide),
    upPropSNCByNbVars_large_bound (by decide) (by decide),
    upPropSNCByNbVars_large_bound (by decide) (by decide),
    upPropSNCByNbVars_large_bound (by decide) (by decide)⟩
  · rw [upPropSNCByNbVars_two]; norm_num
  · rw [upPropSNCByNbVars_three]; norm_num
  · rw [upPropSNCByNbVars_four]; norm_num
  · rw [upPropSNCByNbVars_eq_num_div_den (Nat.zero_lt_succ 4)]
    have hden_pos : (0 : ℚ) < (upSNCDen 5 : ℚ) := by
      have hd : 0 < upSNCDen 5 := by decide
      exact_mod_cast hd
    rw [div_le_div_iff₀ hden_pos (by positivity)]
    have hineq : upSNCNum 5 * 10 ^ 105 ≤ 56 * (upSNCDen 5 : ℤ) := by decide
    exact_mod_cast hineq

/-- Complete Table `\label{tab:prop}` theoretical-proportion theorem: bounds the true theoretical
proportion `sncPropByNbVars n` of ternary SNC functions across all `n ∈ {1, ..., 9}` (`≤ 1` at
`n = 1`, `≤ 0.83` at `n = 2`, `≤ 8.5 × 10^{-7}` at `n = 3`, `≤ 10^{-29}` at `n = 4`, and
`≤ 5.6 × 10^{-104}` for `n = 5, ..., 9`). -/
theorem sncPropByNbVars_tab_prop_bounds :
    sncPropByNbVars 1 ≤ 1 ∧
    sncPropByNbVars 2 ≤ 83 / 100 ∧
    sncPropByNbVars 3 ≤ 85 / 10 ^ 8 ∧
    sncPropByNbVars 4 ≤ 1 / 10 ^ 29 ∧
    sncPropByNbVars 5 ≤ 56 / 10 ^ 105 ∧
    sncPropByNbVars 6 ≤ 56 / 10 ^ 105 ∧
    sncPropByNbVars 7 ≤ 56 / 10 ^ 105 ∧
    sncPropByNbVars 8 ≤ 56 / 10 ^ 105 ∧
    sncPropByNbVars 9 ≤ 56 / 10 ^ 105 := by
  obtain ⟨b2, b3, b4, b5, b6, b7, b8, b9⟩ := upPropSNCByNbVars_bounds
  exact ⟨sncPropByNbVars_le_one 1,
    (sncPropByNbVars_le_upPropSNCByNbVars Nat.zero_lt_two).trans b2,
    (sncPropByNbVars_le_upPropSNCByNbVars (Nat.zero_lt_succ 2)).trans b3,
    (sncPropByNbVars_le_upPropSNCByNbVars (Nat.zero_lt_succ 3)).trans b4,
    (sncPropByNbVars_le_upPropSNCByNbVars (Nat.zero_lt_succ 4)).trans b5,
    (sncPropByNbVars_le_upPropSNCByNbVars (Nat.zero_lt_succ 5)).trans b6,
    (sncPropByNbVars_le_upPropSNCByNbVars (Nat.zero_lt_succ 6)).trans b7,
    (sncPropByNbVars_le_upPropSNCByNbVars (Nat.zero_lt_succ 7)).trans b8,
    (sncPropByNbVars_le_upPropSNCByNbVars (Nat.zero_lt_succ 8)).trans b9⟩

end TheoreticalProportion

end Papers.arxiv_2305_13766
