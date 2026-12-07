# From Multivalued to Boolean Functions: Preservation of Soft Nested Canalization (`arXiv:2305.13766`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, propositions, theorems, examples, biological regulatory-rule classifications, and combinatorial counting bounds of `arXiv:2305.13766`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement and table discrepancies noted while formalizing Élisabeth Remy and Paul Ruet, *From multivalued to Boolean functions: preservation of soft nested canalization* (`arXiv:2305.13766`, `main.tex`), together with the corresponding Lean 4 characterizations and counterexamples in `namespace Papers.arxiv_2305_13766`.

---

### 1. Section 2.2 (`main.tex`, lines 241–245, `arXiv:2305.13766`): Boundary cases `k = 2` for `min`, `max`, and identity / projections

- **Compiled statement**: Under Section 2's standing hypotheses `n ≥ 1` and `k ≥ 2`, Section 2.2 states that `min, max : (ℤ / kℤ)^2 → ℤ / kℤ` are SNC but not NC, and that for the same reason the identity map (and single-regulator copy rules) on `(ℤ / kℤ)^n` is SNC but not NC.
- **Clarification**: At the Boolean boundary `k = 2`, `min` and `max` on `(ℤ / 2ℤ)^2` coincide with binary conjunction and disjunction, which *are* multivalued NC (`min` peels coordinate `0` on `{0}` to `0`, then coordinate `1` on `{0}` to `0` vs. `1`; `max` peels coordinate `0` on `{1}` to `1`, then coordinate `1` on `{1}` to `1` vs. `0`). Similarly, a coordinate projection `(ℤ / kℤ)^n → ℤ / kℤ` is multivalued NC precisely when `(k, n) = (2, 1)` (the univariate Boolean identity `id : ℤ / 2ℤ → ℤ / 2ℤ`), and fails to be NC whenever `k ≥ 3` or `n ≥ 2`.
- **Lean declarations** (`Papers/arxiv_2305_13766/HierarchyExamples.lean`):
  - Counterexamples at `k = 2`: `minZMod_two_isMultivaluedNC`, `maxZMod_two_isMultivaluedNC`, `projZMod_two_one_isMultivaluedNC`.
  - Exact characterizations under `k ≥ 2, n ≥ 1`: `minZMod_isMultivaluedNC_iff` (`IsMultivaluedNC ↔ k = 2`), `maxZMod_isMultivaluedNC_iff` (`IsMultivaluedNC ↔ k = 2`), `projZMod_isMultivaluedNC_iff` (`IsMultivaluedNC ↔ k = 2 ∧ n = 1`), and `idZMod_isMultivaluedNC_iff`.

---

### 2. Section 3.1 (`main.tex`, line 301, `arXiv:2305.13766`): Surjectivity of the Van Ham map `β` when some `k_i = 1`

- **Compiled statement**: With standing hypothesis `k_i > 0` (Section 2.1, line 158, which explicitly notes that `k_j = 1` is permitted), Section 3.1 states that the image `β(Ω)` of `β : Ω ↪ {0, 1}^K` (`K = ∑_i k_i - n`) is a strict subset of `{0, 1}^K` "unless `k_i = 2` for all `i`".
- **Clarification**: Coordinates with `k_i = 1` contribute `k_i - 1 = 0` Boolean threshold coordinates and impose no monotonicity constraint `y_{i, a+1} ≤ y_{i, a}`. Consequently, under `∀ i, k_i > 0`, `β(Ω) = {0, 1}^K` holds if and only if `∀ i, k_i ≤ 2` (for instance, when `n = 1` and `k_1 = 1`, `K = 0` and `β(Ω) = {0, 1}^0`).
- **Lean declarations** (`Papers/arxiv_2305_13766/VanHamPreservation.lean`):
  - Exact characterizations: `admissibleSet_eq_univ_iff` and `range_vanHamMap_eq_univ_iff` (`Set.range (vanHamMap hk) = Set.univ ↔ ∀ i, k i ≤ 2`).

---

### 3. Section 4.1 (`\label{study}`, `main.tex`, lines 526–531 vs. Table `\label{tab:MVrulesC1}`, lines 1204–1210, `arXiv:2305.13766`): Displayed `MadMed` formula vs. Appendix rule

- **Compiled statement**: In Section 4.1, the displayed formula for `F_MadMed` sets `F_MadMed(x) = 1` iff `(x_Tkv = 1 ∨ x_Sax = 1) ∧ x_Dad = 0 ∧ x_Tkv < 2` and `F_MadMed(x) = 2` iff `x_Tkv = 2 ∧ x_Dad = 0`, whereas Table `tab:MVrulesC1` additionally includes `∨ (Tkv:2 ∧ Dad:1)` in the condition for `F_MadMed(x) = 1` and Table `tab:MVnodesC` classifies `MadMed` in Situation (c) (`¬ WNC` with NC Booleanization).
- **Clarification**: Without the `(Tkv:2 ∧ Dad:1)` clause, `x_Dad = 1` forces `F_MadMed(x) = 0` across all values of `Tkv` and `Sax`, so the displayed text formula (`madMedTextRule`) is softly nested canalizing (Situation (b): peel `Dad = 1 ↦ 0`, then `Tkv = 2 ↦ 2`, `Tkv = 1 ↦ 1`, `Sax = 1 ↦ 1`, `Sax = 0 ↦ 0`). The full Appendix rule (`madMedRule`) in Table `tab:MVrulesC1` matches Situation (c) (`¬ WNC` with partial-NC Van Ham Booleanization).
- **Lean declarations** (`Papers/arxiv_2305_13766/BiologicalRulesC1.lean`):
  - Appendix rule (Situation (c)): `not_isWeaklyNestedCanalizing_madMedRule`, `isPartialNestedCanalizing_booleanize_madMedRule`.
  - Displayed text variant (Situation (b)): `not_isMixedNC_madMedTextRule`, `isSoftlyNestedCanalizing_madMedTextRule`.

---

### 4. Section 4.2 & Appendix A (`main.tex`, Tables `\label{tab:MVnodesA}` & `\label{tab:MVrulesS3}`, lines 597–599, 981–990, `arXiv:2305.13766`): Compiled `ATM` and `CHEK` (`CHEK12`) rules

- **Compiled statement**: Tables `tab:MVnodesA` and `tab:MVrulesS3` list `ATM` (`1 : ¬DNAdam ∧ ¬E2F1`, `2 : DNAdam ∧ E2F1`) and `CHEK` / `CHEK12` (`1 : ¬ATM ∧ ¬E2F1`, `2 : ATM ∧ E2F1`) in Situation (a) (NC, SNC, WNC, Booleanized-NC) and mark them as satisfying Structure `(S)`.
- **Clarification**: Both compiled rules assign `1` when `(x, y) = (0, 0)`, `2` when `(x, y) ∈ {1, 2} × {1, 2}` (or `(1, 1)` for binary `DNAdam`), and `0` when exactly one regulator is `0`. No coordinate hyperplane `x_i = a` is constant, so neither rule is WNC, SNC, or NC (`not_isWeaklyNestedCanalizing_atmRule`, `not_isWeaklyNestedCanalizing_chekRule`). Moreover, their first Van Ham Booleanized component `(≥ 1)` evaluates to logical equivalence `(x = 0 ∧ y = 0) ∨ (x ≥ 1 ∧ y ≥ 1)`, which is not partial NC on `β(Ω)` (nor on `{0, 1}^2` when both regulators are binary), placing the compiled formulas in Situation (d), and neither rule satisfies `IsStructureS` because the `1`-branch and `2`-branch do not share a common context `φ` split by a single regulator `B`.
- **Lean declarations** (`Papers/arxiv_2305_13766/BiologicalRulesSmall.lean`, `StructureSAllRules.lean`):
  - `not_isWeaklyNestedCanalizing_atmRule`, `not_isPartialNestedCanalizing_booleanize_atmRule`, `not_isStructureS_atmRule` (and binary-regulator variant `not_isWeaklyNestedCanalizing_atmBinRule`, `not_isPartialNestedCanalizing_booleanize_atmBinRule`).
  - `not_isWeaklyNestedCanalizing_chekRule`, `not_isPartialNestedCanalizing_booleanize_chekRule`, `not_isStructureS_chekRule`.

---

### 5. Section 4.2 & Appendix A (`main.tex`, Tables `\label{tab:MVnodesA}`, lines 581, 589, 644, 1043–1046, 1138–1145, 1169–1176, `arXiv:2305.13766`): Structure `(S)` annotations for `Twi`, `mGR`, and `cGR`

- **Compiled statement**: Table `tab:MVnodesB` and Table `tab:MVrulesS1` mark `Twi` (`1 : Da ∧ Emc ∧ E_Spl:1`, `2 : (Da ∧ ¬Emc) ∨ (Da ∧ Emc ∧ ¬E_Spl)`) as satisfying Structure `(S)`, whereas Table `tab:MVnodesA` leaves the `Struct.` column blank for `mGR` and `cGR` and places them in Table `tab:MVrulesC1` ("NOT satisfy structure `(S)`").
- **Clarification**:
  1. For `Twi`, `F_Twi` takes `4` points to level `2` (`(1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 1, 0)`) and `1` point to level `1` (`(1, 1, 1)`). Under Structure `(S)` (`1` iff `B ∧ φ`, `2` iff `¬B ∧ φ` with `B` depending only on one coordinate `i_B` and `φ` independent of `i_B`), the cardinalities `|F⁻¹(1)|` and `|F⁻¹(2)|` must have ratio `|S| / (k_{i_B} - |S|)` (`1 : 1`, `1 : 2`, or `2 : 1` for binary/ternary regulators), which rules out `1 : 4`; hence compiled `Twi` is in Situation (b) (`isSoftlyNestedCanalizing_twiRule`, `not_isMixedNC_twiRule`) but does not satisfy `IsStructureS`.
  2. Conversely, `mGR` (`1 : (mNADPH_NADP ≥ 1) ∧ (mGSH_GSSG ≤ 1)`, `2 : (mNADPH_NADP ≥ 1) ∧ (mGSH_GSSG = 2)`) and `cGR` have the exact single-regulator split form `(S)` with `B := (x_1 ≤ 1)` and `φ := (x_0 ≥ 1)`.
- **Lean declarations** (`Papers/arxiv_2305_13766/StructureS.lean`, `StructureSAllRules.lean`):
  - `not_isStructureS_twiRule`, `hasStructureS_mGrRule`, `hasStructureS_cGrRule`, and `compiledRules_structureS_summary`.

---

### 6. Section 4.2 & Appendix A (`main.tex`, Table `\label{tab:MVnodesC}` line 672 & Table `\label{tab:MVrulesC1}` lines 1222–1225, `arXiv:2305.13766`): Compiled `CDH1` rule level ordering

- **Compiled statement**: Table `tab:MVrulesC1` writes `CDH1` with `1 : ¬ZEB1 ∧ ¬SNAIL1` and `2 : (SNAIL1 ∨ ZEB1) ∧ ¬(ZEB1 ∧ SNAIL1)`, while Table `tab:MVnodesC` classifies `CDH1` in Situation (c) (`¬ WNC` with NC Booleanization).
- **Clarification**: Under the compiled `CDH1` table rule (`cdh1Rule`), `F_CDH1(x) ≥ 2` holds iff `(SNAIL1 ⊕ ZEB1)` (exclusive-OR on `{0, 1}^2`), so the second Van Ham Booleanized component `F_CDH1^β_{2}` is `XOR` on `{0, 1}^2` and is not nested canalizing (`not_isPartialNestedCanalizing_booleanize_cdh1Rule`), placing `cdh1Rule` in Situation (d). Swapping target levels `1` and `2` (`cdh1RepairedRule`, matching standard inhibition of E-cadherin: `2` when `¬ZEB1 ∧ ¬SNAIL1`, `1` when exactly one repressor is active) makes `F ≥ 1` equal `¬(ZEB1 ∧ SNAIL1)` and `F ≥ 2` equal `¬ZEB1 ∧ ¬SNAIL1`, both of which are NC (`isPartialNestedCanalizing_booleanize_cdh1RepairedRule`, Situation (c)).
- **Lean declarations** (`Papers/arxiv_2305_13766/BiologicalRulesC1.lean`):
  - Compiled rule (Situation (d)): `not_isWeaklyNestedCanalizing_cdh1Rule`, `not_isPartialNestedCanalizing_booleanize_cdh1Rule`.
  - Swapped-level variant (Situation (c)): `not_isWeaklyNestedCanalizing_cdh1RepairedRule`, `isPartialNestedCanalizing_booleanize_cdh1RepairedRule`.

---

### 7. Section 4.2 & Appendix A (`main.tex`, Table `\label{tab:MVnodesD}` line 699 & Table `\label{tab:MVrulesC2}` lines 1300–1309, `arXiv:2305.13766`): Booleanization of `E2F1`

- **Compiled statement**: Table `tab:MVnodesD` and Table `tab:MVrulesC2` classify `E2F1` in Situation (d) (`¬ WNC` and non-NC Van Ham Booleanization).
- **Clarification**: Although `e2f1Rule` is not WNC (`not_isWeaklyNestedCanalizing_e2f1Rule`), both of its Van Ham Booleanized components are partial nested canalizing on `β(Ω)`:
  - For threshold `≥ 1`, `F_E2F1(x) ≥ 1` simplifies on `β(Ω)` to `¬RB1 ∧ ¬RBL2 ∧ (RAS ∨ E2F3 ≥ 1)`, which peels `RB1 = 0`, `RBL2 = 0`, `RAS = 1`, `E2F3 ≥ 1 = 1`, followed by any remaining Booleanized coordinates.
  - For threshold `≥ 2`, `F_E2F1(x) ≥ 2` equals `¬RB1 ∧ ¬RBL2 ∧ ATM ≥ 2 ∧ CHEK ≥ 2 ∧ (RAS ∨ E2F3 ≥ 2)`, which is likewise partial NC on `β(Ω)`.
  Thus the compiled `E2F1` rule belongs to Situation (c).
- **Lean declarations** (`Papers/arxiv_2305_13766/BiologicalRulesC2.lean`):
  - `not_isWeaklyNestedCanalizing_e2f1Rule`, `isPartialNestedCanalizing_booleanize_e2f1Rule`.

---

### 8. Appendix A (`main.tex`, Table `\label{tab:MVrulesC2}`, lines 1291–1298, `arXiv:2305.13766`): Arities of `Aos` and `Kek` in `Der`

- **Compiled statement**: In Table `tab:MVrulesC2`, the rule for `Der` writes level-specific literals `¬Aos:1`, `¬Kek:1`, `Kek:1`, and `Aos:1` alongside unannotated Boolean literals `Vein`, `¬Cbl`, `Cbl`, `Shc` and ternary literals `Spi:1`, `Spi:2`, and classifies `Der` in Situation (d).
- **Clarification**: In the notation of Section 4.1 (line 506), `:1` indicates a ternary (`Fin 3`) regulator tested specifically at level `1` (so `¬Aos:1` holds at both `Aos = 0` and `Aos = 2`). Under ternary `Aos` and `Kek` (`derRule`, arities `[3, 2, 3, 3, 2, 2]`), `Der` is indeed in Situation (d) (`not_isPartialNestedCanalizing_booleanize_derRule`). We also formalize the binary-`Aos`/`Kek` variant (`derBinRegsRule`, arities `[3, 2, 2, 2, 2, 2]`) to note that if `Aos` and `Kek` are restricted to `{0, 1}`, `¬Aos:1` and `Aos:1` become complementary Boolean literals and `F_Der ≥ 1` simplifies to `Shc ∧ (Spi ≥ 2 ∨ (¬Aos ∧ ¬Kek ∧ ¬Cbl ∧ (Spi ≥ 1 ∨ Vein)))`, which is partial NC (Situation (c)).
- **Lean declarations** (`Papers/arxiv_2305_13766/BiologicalRulesC2.lean`):
  - Compiled ternary-`Aos`/`Kek` rule (Situation (d)): `not_isWeaklyNestedCanalizing_derRule`, `not_isPartialNestedCanalizing_booleanize_derRule`.
  - Binary-`Aos`/`Kek` variant (Situation (c)): `not_isWeaklyNestedCanalizing_derBinRegsRule`, `isPartialNestedCanalizing_booleanize_derBinRegsRule`.

---

### 9. Section 4.3 (`main.tex`, Table `\label{tab:prop}`, lines 734–750, `arXiv:2305.13766`): Dataset arity counts in column 2

- **Compiled statement**: Column 2 of Table `tab:prop` reports the proportion of SNC functions among the 48 biological functions of arity `n` (`n = 1, ..., 9`) as `1: 7/7`, `2: 16/20`, `3: 3/6`, `4: 1/5`, `5: 0/2`, `6: 2/5`, `7: 0/1`, `8: 1/1`, `9: 0/1` (summing to `30/48`).
- **Clarification**: Across the 48 compiled logical rules in Appendix Tables `tab:MVrulesS3`–`tab:MVrulesC2`:
  - At `n = 2`, there are `20` rules and `14` are SNC (`14/20`, rather than `16/20`, corresponding to `ATM` and `CHEK` in Item 4 above failing SNC).
  - At `n = 5`, there are `3` rules (`IL2R`, `Hop`, and `E_Spl`, which depends on the `5` regulators `Nicd, Mam, H, Gro, CtBP` in lines 1212–1214) and `1` is SNC (`E_Spl`), giving `1/3` (rather than `0/2`), and correspondingly at `n = 8` there are `0` compiled rules (`0/0`, rather than `1/1`).
  - All other arities (`n = 1: 7/7`, `n = 3: 3/6`, `n = 4: 1/5`, `n = 6: 2/5`, `n = 7: 0/1`, `n = 9: 0/1`) and all theoretical upper bounds in column 3 (`n = 1: ≤ 1`, `n = 2: ≤ 0.83`, `n = 3: ≤ 8.5 × 10^{-7}`, `n = 4: ≤ 10^{-29}`, `n = 5..9: ≤ 5.6 × 10^{-104}`) hold as stated.
- **Lean declarations** (`Papers/arxiv_2305_13766/Enrichment.lean`):
  - Dataset counts: `datasetTotalCount_values`, `datasetSncCount_values`, `datasetSncProp_values`.
  - Column 3 theoretical bounds: `upPropSNCByNbVars_bounds` and `sncPropByNbVars_tab_prop_bounds`.

## Source & Attribution

- **Title**: *From multivalued to Boolean functions: preservation of soft nested canalization*
- **Author(s)**: Élisabeth Remy, Paul Ruet
- **Copyright**: Copyright © 2024 Élisabeth Remy, Paul Ruet (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.13766 (`arXiv:2305.13766v2`); DOI: https://doi.org/10.1016/j.tcs.2023.114277; Theoretical Computer Science (Rank #230)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers/arxiv_2305_13766/` are placed inside `namespace Papers.arxiv_2305_13766` and depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external `megatheorem` axioms and zero unproved conjecture hypotheses. Shared paper-independent carriers for partial/modified/strict Boolean nested canalization, multivalued domains, segment-based nested canalization, and the Van Ham unary threshold map are imported from `PaperLib.Combinatorics.CanalizingFunction.{Boolean,Multivalued,Segments,VanHam}`.

Every formalizable mathematical statement in the compiled preprint `arXiv:2305.13766` (Sections 2–4 and Appendices A–C) is formalized:

1. **Section 2 — Multivalued nested, softly nested, and weakly nested canalization**:
   - Coordinate-hyperplane peeling characterization of softly nested canalizing (SNC) functions (`prop_charac`, `isSoftlyNestedCanalizing_iff_exists_peeling`, `peelingData_unique_unpeeled`) and inclusion `NC ⇒ SNC` (`prop_ncsnc`, `prop_ncsnc_fin`, `prop_ncsnc_net_zmod`) in `Canalization.lean`.
   - Strict hierarchy `NC ⇒ SNC ⇒ WNC`, constant functions, `min`, `max`, identity, and coordinate projections on `(ℤ / kℤ)^n` (with exact boundary characterizations at `k = 2`), and the explicit `3 × 3` ternary function (`wncCounterexample`, `wncZModCounterexample`) that is WNC yet not SNC in `HierarchyExamples.lean`.
2. **Section 3 — Preservation of soft nested canalization under Van Ham Booleanization**:
   - Properties of the Van Ham embedding `β : Ω ↪ {0, 1}^K`: injectivity (`vanHam_injective`), `ℓ₁` distance preservation (`vanHam_isometry`), neighbor preservation (`vanHam_preserves_neighbors`), Boolean specialization when all `k_i = 2` (`vanHam_boolean_specialization`), exact characterization of when `β(Ω) = {0, 1}^K` (`admissibleSet_eq_univ_iff`, `range_vanHamMap_eq_univ_iff`), and isomorphism of global signed regulatory graphs `𝒢(F) ≃ 𝒢(F^β)` (`vanHamDigraphIso`, `vanHamDigraphLooplessIso`) in `VanHamPreservation.lean`.
   - Main preservation theorem (`th_nc`, `th_nc_vec`, `th_nc_zmod`): if `F : Ω → Ω` is SNC (hence in particular if `F` is NC, `th_nc_of_multivaluedNC`), then its Van Ham Booleanization `F^β : β(Ω) → β(Ω)` is partial nested canalizing on `β(Ω)`.
   - Failure of preservation for WNC functions (`wncCounterexample_bool0_isPartialNC`, `wncCounterexample_bool1_not_isPartialNC`, `wncCounterexampleNet_not_boolNC`): for the `3 × 3` WNC counterexample `f`, the first Booleanized component `f^β_1` is partial NC on `β(Ω)` whereas `f^β_2` is not.
3. **Section 4 & Appendix A — Complete analysis of the 48 biological regulatory rules**:
   - Faithful encoding of all 48 compiled ternary regulatory rules from Tables `tab:MVrulesS3` (10 rules), `tab:MVrulesS1` (12 rules), `tab:MVrulesS2` (4 rules), `tab:MVrulesC1` (16 rules), and `tab:MVrulesC2` (6 rules) in `BiologicalRulesSmall.lean`, `BiologicalRulesC1.lean`, and `BiologicalRulesC2.lean`, proving the exact `IsMixedNC`, `IsSoftlyNestedCanalizingFun`, `IsWeaklyNestedCanalizingFun`, and Van Ham `IsPartialNestedCanalizing` status of every rule.
   - Structural classification `(S)` in `StructureS.lean` and `StructureSAllRules.lean`: general theorems for conjunctive Boolean contexts (Situation (a): `structureS_conj_isMixedNC`), conjunctive multivalued contexts (Situation (b): `structureS_conj_multivalued_snc_not_nc`), and disjunctive contexts (Situation (c): `structureS_disj_not_wnc` and `structureS_disj_booleanize_isPartialNC`), together with exact `IsStructureS` / `¬ IsStructureS` proofs for all 48 compiled rules (`compiledRules_structureS_summary`).
4. **Section 4.3 & Appendices B–C — Combinatorial upper bound `upSNC` and enrichment table**:
   - Formalization of the matrix-peeling upper bound `upSNC`, `upPropSNCByArity`, and `upPropSNCByNbVars` from the Appendix B–C algorithm, together with the rigorous counting inequality `card_snc_le_upSNC` (`|{f : Ω → Fin 3 // SNC f}| ≤ upSNC arities`) in `SncCounting.lean`.
   - Exact inclusion–exclusion closed form (`upSNC_eq_ie`) eliminating empty-step combinations over `2^K` subsets in `SncClosedForm.lean`.
   - Prop-backed dataset arity distribution (`datasetTotalCount_values`, `datasetSncCount_values`, `datasetSncProp_values`), permutation invariance of `sncCard` linking all `2^n` mixed binary/ternary arity vectors `k ∈ {2, 3}^n` to `upPropSNCByNbVars` (`sncPropByNbVars_le_upPropSNCByNbVars`), exact rational evaluations of `upPropSNCByNbVars` for `n = 1, ..., 5`, and verification of all theoretical upper-bound entries in Table `tab:prop` for `n = 1, ..., 9` (`upPropSNCByNbVars_bounds`, `sncPropByNbVars_tab_prop_bounds`) in `Enrichment.lean`.

Statement and table discrepancies identified while formalizing `arXiv:2305.13766` (along with formal counterexamples and repaired characterizations) are documented in `## Formalization Notes`.

## Module & Declaration Map

| Module | Paper Section(s) | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2305_13766/Canalization.lean` | Sec. 2.1 (`prop:charac`, `prop:ncsnc`) | `prop_charac`, `isSoftlyNestedCanalizing_iff_exists_peeling`, `prop_ncsnc`, `prop_ncsnc_fin`, `prop_ncsnc_net_zmod` |
| `Papers/arxiv_2305_13766/HierarchyExamples.lean` | Secs. 2.2–2.3 (`sec:wnc`) | `constZMod_snc_not_canalizing_not_nc`, `minZMod_isMultivaluedNC_iff`, `maxZMod_isMultivaluedNC_iff`, `projZMod_isMultivaluedNC_iff`, `snc_implies_wnc`, `wncZModCounterexample_wnc`, `wncZModCounterexample_not_snc` |
| `Papers/arxiv_2305_13766/VanHamPreservation.lean` | Sec. 3 (`sec:reduc`, `th:nc`, `contrex`) | `vanHam_injective`, `vanHam_isometry`, `admissibleSet_eq_univ_iff`, `vanHamDigraphIso`, `th_nc`, `th_nc_vec`, `th_nc_zmod`, `wncCounterexample_bool1_not_isPartialNC` |
| `Papers/arxiv_2305_13766/BiologicalRulesSmall.lean` | Sec. 4.1, App. A (`tab:MVrulesS3`, `S1`, `S2`) | 26 rules (`il12rb1Rule`..`il4rRule`, plus `atmBinRule`) and their NC / SNC / WNC / Booleanized-NC theorems |
| `Papers/arxiv_2305_13766/BiologicalRulesC1.lean` | Sec. 4.1, App. A (`tab:MVrulesC1`) | 16 rules (`mNntRule`..`stat5Rule`, plus `madMedTextRule`, `tkvPriority1Rule`, `cdh1RepairedRule`) and their 4 canalization theorems |
| `Papers/arxiv_2305_13766/BiologicalRulesC2.lean` | Sec. 4.1, App. A (`tab:MVrulesC2`) | 6 rules (`mRosRule`..`spi1Rule`, plus `derBinRegsRule`) and their 4 canalization theorems |
| `Papers/arxiv_2305_13766/StructureS.lean` | Sec. 4.2 (`structureS`) | `HasStructureS`, `IsStructureS`, `structureS_conj_isMixedNC`, `structureS_conj_multivalued_snc_not_nc`, `structureS_disj_not_wnc`, `structureS_disj_booleanize_isPartialNC` |
| `Papers/arxiv_2305_13766/StructureSAllRules.lean` | Sec. 4.2, Tables `tab:MVnodesA`–`D` | `hasStructureS_*` / `not_isStructureS_*` for all 48 rules, `compiledRules_structureS_summary` |
| `Papers/arxiv_2305_13766/SncCounting.lean` | App. B–C (`comment`, `python`) | `upSNC`, `upPropSNCByArity`, `upPropSNCByNbVars`, `SncPlan`, `card_snc_le_upSNC` |
| `Papers/arxiv_2305_13766/SncClosedForm.lean` | App. B–C (`upSNC` closed form) | `colWeight`, `upSNCClosedForm`, `upSNC_eq_ie`, `upSNCAllRows`, `upSNC_le_allRows` |
| `Papers/arxiv_2305_13766/Enrichment.lean` | Secs. 4.1 & 4.3 (`sec:stats`, `tab:prop`) | `compiledRules_situationA_summary`..`D_summary`, `compiledRules_wnc_eq_snc`, `datasetSncCount_values`, `sncPropByNbVars_le_upPropSNCByNbVars`, `upPropSNCByNbVars_bounds`, `sncPropByNbVars_tab_prop_bounds` |
