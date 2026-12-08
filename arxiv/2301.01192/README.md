# Picture Fuzzy Interactional Bonferroni Mean Operators via Strict Triangular Norms and Applications to Multi-Criteria Decision Making

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lantian Liu, Xinxing Wu, and Guanrong Chen, *Picture Fuzzy Interactional Bonferroni Mean Operators via Strict Triangular Norms and Applications to Multi-Criteria Decision Making* (`arXiv:2301.01192v1`, IEEE Transactions on Fuzzy Systems, 2023, DOI `10.1109/TFUZZ.2023.3234589`).

All definitions and theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms. All paper-specific declarations live inside `namespace Papers.arxiv_2301_01192` across the six modules under `Papers/arxiv_2301_01192/`.

## Scope

This formalization covers all definitions, propositions, lemmas, theorems, remarks, closed-form strict t-norm specializations, and the Section 6–7 multi-criteria decision making (MCDM) model and Table 1–3 ERP system ranking in `TFS-2022-0362R1.tex` (`arXiv:2301.01192v1`):

- **Section 2 (Preliminaries)**: crisp Bonferroni mean (`crispBonferroniMean`), picture fuzzy sets and numbers (`PictureFuzzy.PFS`, `PictureFuzzy.PFN`), Wu's linear order (`PictureFuzzy.PFN.wuLE`), t-norms/t-conorms and duality (`isSNorm_iff_exists_dual_tNorm`), pseudo-inverses, additive generators, strict t-norms, and the Aczél–Ling continuous additive-generator characterization (`strict_tNorm_iff_continuous_additiveGenerator`).
- **Section 3 (Basic Operations for PFNs)**: interactional addition, multiplication, scalar multiplication, and exponentiation (`pfnOplus`, `pfnOtimes`, `pfnSmul`, `pfnPow`), closure (Theorem 3.1), all ten algebraic laws (Theorem 3.2), finite $n$-ary formulas (Theorem 3.3, Eqs. (3)–(4)), and additive-generator / constant-input formulas (Remark 1, Eqs. (5)–(6)).
- **Section 4 (PFIBM Operator & Specializations)**: Definition 4.1 (`pfibm`), Theorem 4.1 (`pfibm_formula`, Eq. (7)), Remark 2 intuitionistic reduction (`pfibm_formula_of_eta_zero`, Eq. (10)), closed-form formulas for all six strict t-norm families (algebraic product and its intuitionistic reduction Eq. (11), Schweizer–Sklar, parametric Hamacher, Frank, Dombi and its intuitionistic reduction Eq. (12), Aczél–Alsina), Theorem 4.2 sharp repaired monotonicity with explicit $n = 3$ counterexample (`pfibm_mono`, `pfibm_mono_counterexample`), Theorem 4.3 idempotency (`pfibm_idempotent`), Theorem 4.4 boundedness (`pfibm_bounded`), Theorem 4.5 commutativity (`pfibm_comm`), and Remark 3 (`pfibm_intuitionistic_properties`).
- **Section 5 (PFIWBM and PFINWBM Operators)**: Definitions 5.1–5.2 (`pfiwbm`, `pfinwbm`, Eqs. (15)–(16)), Theorems 5.1–5.2 additive-generator formulas (`pfiwbm_formula`, `pfinwbm_formula`, Eqs. (17)–(18)), Theorem 5.3 co-permuted commutativity with fixed-weight counterexamples (`pfiwbm_comm`, `pfinwbm_comm`, `pfiwbm_not_comm_fixed_weight`, `pfinwbm_not_comm_fixed_weight`), Theorem 5.4 sharp repaired monotonicity with explicit $n = 3$ counterexamples (`pfinwbm_mono`, `pfiwbm_mono`, `pfinwbm_mono_counterexample`, `pfiwbm_mono_counterexample`), Theorem 5.5 PFINWBM idempotency (`pfinwbm_idempotent`), Remark 4 PFIWBM non-idempotency witness (`pfiwbm_not_idempotent`), and Theorem 5.6 PFINWBM boundedness (`pfinwbm_bounded`).
- **Sections 6–7 (MCDM Model & ERP Application)**: four-step picture fuzzy MCDM model (`CriterionKind`, `normalizeDecisionMatrix`, `mcdmAggregate`, `mcdmPrefers`, `mcdmBestAlternative_exists`), Section 7 Step 1 weighted parametric Hamacher PFINWBM formula (`pfinwbm_hamacherParam_formula`), Table 1 ERP decision matrix and weights (`erpMatrix`, `erpWeights`), rigorously proved 4-decimal intervals for Table 2 (`erpTable2_intervals`, including formal verification that the printed $r_2$ neutral degree $0.4039$ differs from the exact value in `erpTable2_r2_eta_refutes_printed`) and Table 3 (`erpTable3_scores`), and exact verification of the Step 3 strict ranking $A_3 \succ_{\mathrm{W}} A_2 \succ_{\mathrm{W}} A_1 \succ_{\mathrm{W}} A_5 \succ_{\mathrm{W}} A_4$ (`erpRanking_exact`, `erpBestAlternative`).

Empirical parameter-sensitivity plots (Figures 1–6) and numerical sweep tables over varying $(p, q, \gamma)$ in Subsections 7.1–7.2 (Tables 4–7) are outside the scope of formal mathematical theorems.

## Module Map

### Shared `PaperLib` Foundations
- `Papers/arxiv_2301_01192/Prerequisites/Logic/ManyValued/PictureFuzzy/Number.lean`: picture fuzzy numbers (`PictureFuzzy.PFN`), complement, pointwise bridges to `PictureFuzzy.PFS` (from `PictureFuzzy/Basic.lean`), score and accuracy functions, componentwise dominance (`compLE`), and Wu's linear order (`wuLE`, `wuLT`).
- `PaperLib/Order/Lattice/StrictTriangularNorm.lean`: $n$-ary t-conorms, monotone pseudo-inverses, continuous additive generators, strict t-norms, Aczél–Ling characterization, generator uniqueness up to positive scaling, and generator-independent scaling/duality maps.
- `PaperLib/Order/Lattice/StrictNormFamilies.lean`: Schweizer–Sklar ($\gamma < 0$), parametric Hamacher ($\gamma > 0$), Frank ($\gamma \in (0, 1) \cup (1, \infty)$), Dombi ($\gamma > 0$), and Aczél–Alsina ($\gamma > 0$, extending `TNorm.aczelAlsina` from `ParametricTriangularNorm.lean`) strict t-norms and their additive generators and inverses.

### Paper Modules (`Papers/arxiv_2301_01192/`)
- `Papers/arxiv_2301_01192/BasicOperations.lean`: Sections 2–3 (crisp Bonferroni mean, t-norm preliminaries, basic PFN operations, closure, algebraic laws, and $n$-ary / additive-generator formulas).
- `Papers/arxiv_2301_01192/WeightedEngine.lean`: shared weighted off-diagonal Bonferroni aggregation engine, extreme coordinatewise bounds, and general monotonicity/idempotency/boundedness/commutativity theorems.
- `Papers/arxiv_2301_01192/PFIBM.lean`: Section 4 PFIBM operator, additive-generator formula, intuitionistic reduction, repaired monotonicity + counterexample, idempotency, boundedness, and commutativity.
- `Papers/arxiv_2301_01192/PFIBMSpecialCases.lean`: Section 4 items (1)–(6) closed-form PFIBM formulas for all six strict t-norm families.
- `Papers/arxiv_2301_01192/WeightedPFIBM.lean`: Section 5 PFIWBM and PFINWBM operators, formulas, commutativity, monotonicity, idempotency, non-idempotency witness, and boundedness.
- `Papers/arxiv_2301_01192/MCDM.lean`: Sections 6–7 four-step MCDM model, weighted Hamacher PFINWBM specialization, Table 1 ERP decision matrix, verified Table 2–3 intervals, and exact Step 3 ERP ranking.

## Notes on Formalized Statements

- Standard implicit domain hypotheses left tacit in the preprint are stated explicitly in the Lean signatures: $n \ge 2$ for Bonferroni operators, $p + q > 0$ in the crisp Bonferroni mean (`TFS-2022-0362R1.tex:188–198`), strictness of $T$ in Definition 4.1 (`TFS-2022-0362R1.tex:500–510`), and strict interiority ($\mu_{\alpha_i} > 0$, $\nu_{\alpha_i} > 0$) for the real-valued logarithmic/power specializations in Section 4 items (2)–(6) (`TFS-2022-0362R1.tex:714–916`) and Section 7 Step 1 (`TFS-2022-0362R1.tex:1622–1661`), while the algebraic-product formula in Section 4 item (1) (`TFS-2022-0362R1.tex:657–712`) is proved unconditionally for all PFNs.
- Two typographical slips in the source TeX are corrected cleanly in the corresponding formulas: in Section 4 item (1) (`TFS-2022-0362R1.tex:678`), the repeated subscript $\mu_{\alpha_i}^p \mu_{\alpha_i}^q$ is formalized as $\mu_{\alpha_i}^p \mu_{\alpha_j}^q$; in Theorem 5.1 (`TFS-2022-0362R1.tex:1378`), the stray closing parenthesis in $\bar{\nu}$ is balanced to match Eq. (17).
- See `## Formalization Notes` for mathematical discrepancies found in the compiled preprint together with their Lean counterexamples and adjusted formulations.

## Formalization Notes

This section records mathematical discrepancies identified in the compiled source `TFS-2022-0362R1.tex` (`arXiv:2301.01192v1`) under the paper's standing assumptions, together with verified Lean counterexamples and adjusted formulations.

### 1. Monotonicity of PFIBM, PFIWBM, and PFINWBM at the $\nu = 0$ Boundary

- **Location**: Section 4, Theorem 4.2 (Monotonicity of PFIBM, `TFS-2022-0362R1.tex:918–928`) and Section 5, Theorem 5.4 (Monotonicity of PFIWBM and PFINWBM, `TFS-2022-0362R1.tex:1437–1453`) of `arXiv:2301.01192v1`.
- **Issue**: Both theorems assert that whenever $\mu_{\alpha_i} \le \mu_{\beta_i}$, $\eta_{\alpha_i} \le \eta_{\beta_i}$, and $\nu_{\alpha_i} \ge \nu_{\beta_i}$ for all $i = 1, \dots, n$, the aggregated PFNs satisfy $\mathrm{PFIBM}_T^{p,q}(\alpha) \preccurlyeq_{\mathrm{W}} \mathrm{PFIBM}_T^{p,q}(\beta)$, $\mathrm{PFIWBM}_T^{p,q}(\alpha) \preccurlyeq_{\mathrm{W}} \mathrm{PFIWBM}_T^{p,q}(\beta)$, and $\mathrm{PFINWBM}_T^{p,q}(\alpha) \preccurlyeq_{\mathrm{W}} \mathrm{PFINWBM}_T^{p,q}(\beta)$ in the Wu linear order. For $n \ge 3$ and any strict t-norm $T$ and $p, q > 0$, this fails when at least two inputs satisfy $\nu_{\alpha_i} = \nu_{\alpha_j} = 0$ ($i \ne j$), all positive and neutral degrees agree ($\mu_{\alpha_k} = \mu_{\beta_k}$, $\eta_{\alpha_k} = \eta_{\beta_k}$), and a third index strictly decreases its negative degree ($\nu_{\alpha_k} > \nu_{\beta_k}$). In that configuration, the pair $(i, j)$ forces the negative degree of the inner sum (and hence of the final aggregate) to equal $0$ for both $\alpha$ and $\beta$, causing both the score $S = \mu - \nu$ and first accuracy $H_1 = \mu + \nu$ to tie, while strictly decreasing $\nu_{\alpha_k}$ lowers the neutral-degree terms entering $\eta$ and strictly decreases the second accuracy $H_2 = \mu + \eta + \nu$.
- **Counterexamples**: Proved for every strict t-norm $T$ and all $p, q > 0$ at $n = 3$ in:
  - `Papers.arxiv_2301_01192.pfibm_mono_counterexample_strict` and `Papers.arxiv_2301_01192.pfibm_mono_counterexample` (`Papers/arxiv_2301_01192/PFIBM.lean`);
  - `Papers.arxiv_2301_01192.pfinwbm_mono_counterexample` and `Papers.arxiv_2301_01192.pfiwbm_mono_counterexample` (`Papers/arxiv_2301_01192/WeightedPFIBM.lean`).
- **Formalization**: Monotonicity holds for all three operators under the minimal boundary condition
  $$(\exists i \ne j,\ \nu_{\alpha_i} = 0 \land \nu_{\alpha_j} = 0) \implies \forall k,\ \nu_{\alpha_k} = \nu_{\beta_k},$$
  which is satisfied automatically whenever $\forall i,\ \nu_{\alpha_i} > 0$, whenever $n = 2$, or whenever all neutral degrees vanish ($\forall i,\ \eta_{\alpha_i} = \eta_{\beta_i} = 0$). Proved in `pfibm_mono`, `pfinwbm_mono`, and `pfiwbm_mono` together with their `_of_nu_pos`, `_fin_two`, and `_of_eta_zero` corollaries.

### 2. Commutativity of PFIWBM and PFINWBM Requires Co-Permuting Weights

- **Location**: Section 5, Theorem 5.3 (Commutativity of PFIWBM and PFINWBM, `TFS-2022-0362R1.tex:1421–1435`) of `arXiv:2301.01192v1`.
- **Issue**: Theorem 5.3 states $\mathrm{PFIWBM}_T^{p,q}(\alpha_1, \dots, \alpha_n) = \mathrm{PFIWBM}_T^{p,q}(\dot{\alpha}_1, \dots, \dot{\alpha}_n)$ and $\mathrm{PFINWBM}_T^{p,q}(\alpha_1, \dots, \alpha_n) = \mathrm{PFINWBM}_T^{p,q}(\dot{\alpha}_1, \dots, \dot{\alpha}_n)$ for any permutation $(\dot{\alpha}_1, \dots, \dot{\alpha}_n)$ of $(\alpha_1, \dots, \alpha_n)$ without permuting the weight vector $\omega$. With a fixed non-uniform weight vector $\omega$, permuting only the inputs changes the aggregated value for both operators.
- **Counterexamples**: Proved for every strict t-norm $T$ in `Papers.arxiv_2301_01192.pfiwbm_not_comm_fixed_weight` and `Papers.arxiv_2301_01192.pfinwbm_not_comm_fixed_weight` (`Papers/arxiv_2301_01192/WeightedPFIBM.lean`).
- **Formalization**: Co-permuting the weight vector alongside the inputs ($\omega \circ \pi$ with $\alpha \circ \pi$) yields exact equality for every permutation $\pi \in S_n$, proved in `pfiwbm_comm` and `pfinwbm_comm`.

### 3. Neutral Membership Degree of Alternative $r_2$ in Table 2

- **Location**: Section 7, Table 2 (`TFS-2022-0362R1.tex:1667–1684`, specifically `TFS-2022-0362R1.tex:1677`) of `arXiv:2301.01192v1`.
- **Issue**: Table 2 reports $r_2 = \langle 0.4403, 0.4039, 0.1079 \rangle$ for $\mathrm{PFINWBM}_{T_2^{\mathbf{H}}}^{1,1}$ applied to the Table 1 ERP decision matrix with weights $\omega = (0.2, 0.1, 0.3, 0.4)^{\mathrm{T}}$. Exact evaluation yields $\eta_{r_2} \approx 0.409298 \in (0.4092, 0.4094)$ (rounded to four decimal places, $0.4093$ rather than $0.4039$, a transposition of the last two digits).
- **Verification**: `Papers.arxiv_2301_01192.erpTable2_r2_eta_refutes_printed` (`Papers/arxiv_2301_01192/MCDM.lean`) proves $0.4092 < (\mathrm{erpAggregate}\ 1).\eta < 0.4094$ and $|(\mathrm{erpAggregate}\ 1).\eta - 0.4039| > 0.005$. The positive and negative degrees of $r_2$, all other Table 2 entries (`erpTable2_intervals`), all Table 3 scores (`erpTable3_scores`), and the Step 3 ranking $A_3 \succ_{\mathrm{W}} A_2 \succ_{\mathrm{W}} A_1 \succ_{\mathrm{W}} A_5 \succ_{\mathrm{W}} A_4$ (`erpRanking_exact`) are unaffected.

## Source & Attribution

- **Title**: *Picture Fuzzy Interactional Bonferroni Mean Operators via Strict Triangular Norms and Applications to Multi-Criteria Decision Making*
- **Author(s)**: Lantian Liu, Xinxing Wu, Guanrong Chen
- **Copyright**: Copyright © 2023 Lantian Liu, Xinxing Wu, Guanrong Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.01192 (`arXiv:2301.01192v1`); DOI: https://doi.org/10.1109/TFUZZ.2023.3234589; IEEE Transactions on Fuzzy Systems-2023
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
