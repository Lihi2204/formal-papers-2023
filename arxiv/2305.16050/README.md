# Formalization of `arXiv:2305.16050v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A functional-analysis derivation of the parquet equation* by Christian J. Eckhardt, Patrick Kappl, Anna Kauch, and Karsten Held.

## Source & Attribution

- **Title**: *A functional-analysis derivation of the parquet equation*
- **Author(s)**: Christian J. Eckhardt, Patrick Kappl, Anna Kauch, Karsten Held
- **Copyright**: Copyright © 2023 Christian J. Eckhardt, Patrick Kappl, Anna Kauch, Karsten Held (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.16050 (`arXiv:2305.16050v2`); DOI: https://doi.org/10.21468/SciPostPhys.15.5.203; SciPost Phys. 15, 203 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification Summary

- **Original Language**: English (`Paper.tex`, `arXiv:2305.16050v2`).
- **Axioms**: Every theorem in `Papers/arxiv_2305_16050/*.lean` resides strictly in `namespace Papers.arxiv_2305_16050` and is proved with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, external axiomatized theorems, or conjecture hypotheses.
- **Canonical Carriers**: Uses `FieldSpace p := EuclideanSpace ℝ (Fin p)` for arbitrary finite quantum-number dimension `p : ℕ` (see [Formalization Notes](#formalization-notes)), `SymMat p := selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)`, and `ParamSpace p := FieldSpace p × SymMat p`, reusing `Mathlib`, `TauCeti` (symmetric-matrix measure/inverse/positive-definiteness, Gaussian density, determinant derivatives, joint implicit function theorem), and `PaperLib` (`halfLogDet` / `LogDet`, Isserlis–Wick contractions).
- **Non-Mathematical Prose**: Section 5 (`Paper.tex:692–716`) consists solely of informal summary and future-outlook remarks and contains no formal theorems or derivations.
- **Repaired Source Discrepancies**: Eight minor typographical, sign, symmetry-factor, and zero-source hypothesis discrepancies in `arXiv:2305.16050v2` are resolved with sharp repaired formulations and backed by genuine-carrier counterexamples and non-vacuity witnesses in [`Papers/arxiv_2305_16050/ErrataWitnesses.lean`](Papers/arxiv_2305_16050/ErrataWitnesses.lean) and [Formalization Notes](#formalization-notes).

## Module Map

All 19 formalization modules live under [`Papers/arxiv_2305_16050/`](Papers/arxiv_2305_16050/) in `namespace Papers.arxiv_2305_16050` (built via `globs = ["Papers.arxiv_2305_16050.+"]` with no umbrella module).

| Module | Role | Key Declarations |
| --- | --- | --- |
| [`Defs.lean`](Papers/arxiv_2305_16050/Defs.lean) | Carriers & partial-derivative calculus | `FieldSpace`, `SymMat`, `ParamSpace`, `dE`, `partial1`, `partial2`, `halfLogDet` |
| [`Legendre.lean`](Papers/arxiv_2305_16050/Legendre.lean) | 1st Legendre transform & Dyson / 1PI | `openConvex_pairing_diffeo`, `Lambda1`, `onePIVertex1`–`4`, `dysonEquation`, `connectedGreen3_via_onePI`, `connectedGreen4_via_onePI` |
| [`SecondLegendre.lean`](Papers/arxiv_2305_16050/SecondLegendre.lean) | 2nd Legendre transform & BSE (App. A) | `paramGrad_diffeo`, `alphaOfBeta`, `Lambda2`, `hatLambda2`, `Lambda2Int`, `effMass2`, `second_inverse_derivative_11_repaired`, `betheSalpeter` |
| [`Parquet.lean`](Papers/arxiv_2305_16050/Parquet.lean) | Mixed 3rd deriv (App. B) & Parquet eq. | `IsEvenInV1`, `connectedGreen4_via_hatLambda2`, `off_diagonal_second_deriv`, `mixed_third_deriv_eq_two_partial2_lambda2Int`, `parquetEquation` |
| [`Phi4Integral.lean`](Papers/arxiv_2305_16050/Phi4Integral.lean) | Repulsive $\Phi^4$ path integral | `IsSymm4Tensor`, `IsRepulsive4Tensor`, `posDefNegDomain`, `phi4Partition`, `phi4FreeEnergy`, `partial2_phi4Partition_eq_half_partial1_partial1`, `fderiv_snd_phi4FreeEnergy_pos` |
| [`GaussianModel.lean`](Papers/arxiv_2305_16050/GaussianModel.lean) | Exact Gaussian model & `C^k` cutoff | `phi4FreeEnergy_gaussian`, `hatLambda2_gaussian`, `Lambda2Int_gaussian`, `taylorExpCut`, `phi4CoupledFreeEnergy`, `coupledPosDomain` |
| [`GaussianWick.lean`](Papers/arxiv_2305_16050/GaussianWick.lean) | Shifted Gaussian moments & Wick rules | `phi4Expect_gaussian_eq_shifted_zero`, `phi4Expect_gaussian_zero_mul_six`, `phi4Expect_gaussian_zero_mul_eight`, `phi4Expect_quartic_gaussian` |
| [`GaussianQuarticVar.lean`](Papers/arxiv_2305_16050/GaussianQuarticVar.lean) | 2-vertex Gaussian variance & `Fig. 1` | `phi4Expect_quartic_sq_sub_sq_gaussian_zero`, `quarticVarDeg2Coeff_eq`, `halfVar_phi4Quartic_gaussian` |
| [`Phi4Parquet.lean`](Papers/arxiv_2305_16050/Phi4Parquet.lean) | Parquet & Eq. (5) on $\Phi^4$ model | `phi4_dysonEquation`, `phi4_betheSalpeter`, `phi4_parquetEquation`, `hasDerivWithinAt_phi4FreeEnergy_quartic`, `phi4_parquetEquation_diag_one_p1_p2` |
| [`CoupledSmoothness.lean`](Papers/arxiv_2305_16050/CoupledSmoothness.lean) | Joint smoothness & $\varepsilon$-commutation | `contDiffOn_slice_deriv`, `deriv_slice_paramG1_comm`–`4`, `deriv2_slice_paramG4_comm` |
| [`PerturbativeW.lean`](Papers/arxiv_2305_16050/PerturbativeW.lean) | Coupled Schwinger & $O(V_4^2)$ $W$ | `hasSchwinger2Rel_phi4CoupledFreeEnergy`, `deriv_coupling_phi4CoupledFreeEnergy_eq`, `half_deriv2_coupling_phi4CoupledFreeEnergy_zero` |
| [`PerturbativeGreens.lean`](Papers/arxiv_2305_16050/PerturbativeGreens.lean) | First-order $G_1$–$G_4$ (`Fig. 10`) | `deriv_coupling_paramG1_zero`–`deriv_coupling_paramG4_zero` |
| [`PerturbativeGreensSecondOrder.lean`](Papers/arxiv_2305_16050/PerturbativeGreensSecondOrder.lean) | Second-order bare-leg $G_2$, $G_4$ | `half_deriv2_coupling_paramG2_zero_v1_zero`, `half_deriv2_coupling_paramG4_zero`, `deriv2_coupling_paramG4_zero` |
| [`PerturbativeDressedG4.lean`](Papers/arxiv_2305_16050/PerturbativeDressedG4.lean) | Dressed $G_4$ to $O(V_4^2)$ (`Fig. 12`) | `dressedFirstOrderG4`, `half_deriv2_coupling_paramG4_dressed_eq`, `deriv2_coupling_paramG4_dressed_eq` |
| [`CoupledLegendre.lean`](Papers/arxiv_2305_16050/CoupledLegendre.lean) | Coupled implicit map & Envelope Thm | `exists_ball_strictConvex_coupled`, `coupledInvHatGrad`, `Lambda2IntCoupled`, `exists_open_nhd_Lambda2IntCoupled` |
| [`CoupledLegendreSecondOrder.lean`](Papers/arxiv_2305_16050/CoupledLegendreSecondOrder.lean) | Coupled $O(V_4), O(V_4^2)$ $\Lambda_2^{\mathrm{int}}$ | `deriv_coupling_Lambda2IntCoupled_zero`, `half_deriv2_coupling_Lambda2IntCoupled_zero_v1_zero` |
| [`PerturbativeParquet.lean`](Papers/arxiv_2305_16050/PerturbativeParquet.lean) | Perturbative $\Lambda_2^{\mathrm{int}}$ vertices | `partial2_partial2_Lambda2IntCoupled_zero`, `deriv_coupling_partial2_partial2_Lambda2IntCoupled_zero`, `deriv_coupling_partial1_four_Lambda2IntCoupled_zero`, `half_deriv2_coupling_partial2_partial2_Lambda2IntCoupled_zero` |
| [`PerturbativeParquetVerification.lean`](Papers/arxiv_2305_16050/PerturbativeParquetVerification.lean) | Fixed-$G_2$ BSE & Parquet checks | `coupled_betheSalpeter_near_zero`, `coupled_parquetEquation_near_zero`, `fig16_g4_contract_partial2_partial2_zero`, `deriv2_coupling_paramG4_fixed_G2_zero`, `parquet_first_order_consistency_zero`, `deriv2_coupling_partial1_four_Lambda2IntCoupled_zero` |
| [`ErrataWitnesses.lean`](Papers/arxiv_2305_16050/ErrataWitnesses.lean) | Spin-1 & source discrepancy witnesses | `eq32_false_at_nonzero_v1`, `W_spin1_nonvacuity_and_eq32_at_zero`, `eq2_exp_neg_diverges`, `fig1_row2_tadpole_coeff_discrepancy`, `fig2_gaussian_sign_discrepancy`, `prose_l510_alpha2_discrepancy`, `fig5_spurious_gaussian_term_discrepancy`, `eqs25_30_missing_v2_discrepancy`, `eq47_repeated_index_typo_discrepancy`, `eq47_g4_rhs_typo_discrepancy` |

## Paper Correspondence (Sections, Equations, and Figures)

| Source Location (`Paper.tex`) | Content / Equations / Figures | Formalization (`Papers.arxiv_2305_16050`) |
| --- | --- | --- |
| Sec. 1 (`L184–223`) | Introduction & overview | Contextual framing; core results formalized in `Legendre.lean`, `SecondLegendre.lean`, `Parquet.lean` |
| Sec. 2 (`L224–303`) | Action `Eq. (1)`, partition/free energy `Eqs. (2)–(4)` (repaired $\exp(+S)$), derivatives `Eq. (5)`, connected $G_n$ `Eq. (6)`, Schwarz `Eq. (7)` | `Phi4Integral.lean` (`phi4Action`, `phi4Partition`, `phi4FreeEnergy`, `partial2_phi4Partition_eq_half_partial1_partial1`); `Phi4Parquet.lean` (`hasDerivWithinAt_phi4FreeEnergy_quartic`); `Defs.lean` (`partial1_partial1_comm`, `partial1_partial2_comm`); `Legendre.lean` (`connectedGreen1`–`4`) |
| `Fig. 1` (`L262–270`, `DiagramsForW.pdf`) | $W$ up to $O(V_4^2)$ (8 two-vertex vacuum diagrams; $1/12$ corrected on row 2) | `GaussianWick.lean` (`phi4Expect_quartic_gaussian`); `GaussianQuarticVar.lean` (`halfVar_phi4Quartic_gaussian`); `PerturbativeW.lean` (`half_deriv2_coupling_phi4CoupledFreeEnergy_zero`); `ErrataWitnesses.lean` (`fig1_row2_tadpole_coeff_discrepancy`) |
| Sec. 3 (`L304–454`), `Fig. 2` (`L326–332`, `DiagramsForLambda1.pdf`) | Variable substitution & first Legendre transform $\Lambda_1$ (`Eqs. (8)–(10)`), 1PI vertices $C_n$ (`Eq. (11)`), first Legendre property (`Eq. (12)`), inverse second derivatives (`Eq. (13)`), $G_2 = -C_2^{-1}$ & Dyson (`Eqs. (14)–(16)`), Gaussian $\Lambda_1$ sign correction | `Legendre.lean` (`Lambda1`, `dE_Lambda1`, `onePIVertex1`–`4`, `selfEnergy`, `inverseSecondDerivatives_field`, `dysonEquation`); `Phi4Parquet.lean` (`Lambda1_phi4FieldFreeEnergy_gaussian`, `onePIVertex2_phi4FieldFreeEnergy_gaussian`, `phi4_dysonEquation`); `ErrataWitnesses.lean` (`fig2_gaussian_sign_discrepancy`) |
| `Fig. 3` (`L403–408`, `G3WithC3.pdf`) & `Fig. 4` (`L437–446`, `G4WithC3.pdf`) | 1PI tree expansions of $G_3$ (`Eq. (17)`) and $G_4$ (`Eq. (18)`) | `Legendre.lean` (`connectedGreen3_via_onePI`, `connectedGreen4_via_onePI`, `connectedGreen4_via_onePI_of_even`); `Phi4Parquet.lean` (`phi4_connectedGreen3_via_onePI`, `phi4_connectedGreen4_via_onePI_of_even`) |
| Sec. 4 (`L455–691`), `Fig. 5` (`L482–488`, `diagramsForLambda2Int.pdf`) | Second Legendre transform $\Lambda_2$, substitution $\widetilde{G}_2 = \tfrac{1}{2}(G_2 + G_1 G_1)$ (`Eqs. (19)–(24)`), $\hat{\Lambda}_2$, Luttinger–Ward $\Lambda_2^{\mathrm{int}}$ | `SecondLegendre.lean` (`paramGrad_diffeo`, `alphaOfBeta`, `paramHatGrad_diffeo`, `Lambda2`, `hatLambda2`, `Lambda2Int`); `GaussianModel.lean` (`Lambda2Int_gaussian`); `ErrataWitnesses.lean` (`prose_l510_alpha2_discrepancy`, `fig5_spurious_gaussian_term_discrepancy`) |
| Sec. 4 (`L514–685`), `Fig. 6` (`L680–685`, `ParquetEquation.pdf`) | Repaired inverse second derivatives (`Eqs. (25)–(30)` with $+V_2$), connected $G_4$ via $\hat{\Lambda}_2$ (`Eq. (31)`), mixed third derivative (`Eq. (32)` at $V_1 = 0$), Parquet equation (`Eq. (33)`) | `SecondLegendre.lean` (`effMass2`, `second_inverse_derivative_11_repaired`, `paramG2_eq_neg_inv_effMass2Matrix_sub_repaired`); `Parquet.lean` (`partial1_hatLambda2_eq_zero_of_even`, `connectedGreen4_via_hatLambda2`, `mixed_third_deriv_eq_two_partial2_lambda2Int`, `parquetEquation`); `Phi4Parquet.lean` (`phi4_parquetEquation`) |
| Sec. 5 (`L692–716`) | Conclusion and outlook | Informal prose discussion (no formal mathematical theorems) |
| App. A (`L722–829`), `Fig. 7` (`L817–822`, `Bse.pdf`) | `(2,2)` inverse-derivative setup (`Eqs. (34)–(35)`), Schwinger identities (`Eqs. (36)–(38)`), Bethe–Salpeter equation (`Eqs. (39)–(41)`) | `Phi4Integral.lean` (`partial2_phi4Partition_eq_half_partial1_partial1`); `SecondLegendre.lean` (`HasSchwinger2Rel`, `partial2_paramG2_eq_of_v1_zero`, `bse_expanded`, `betheSalpeter`); `Phi4Parquet.lean` (`phi4_betheSalpeter`) |
| App. B (`L830–908`), `Fig. 8` (`L900–906`, `OffDiagonal.pdf`) | Off-diagonal `(1,2)` block inverse derivatives (`Eqs. (42)–(46)`, repaired `1/2` factor at `L882`) and counterexample for $V_1 \ne 0$ | `Parquet.lean` (`off_diagonal_first_deriv`, `off_diagonal_second_deriv`, `mixed_third_deriv_eq_two_partial2_lambda2Int_swapped`); `ErrataWitnesses.lean` (`eq32_false_at_nonzero_v1`, `W_spin1_nonvacuity_and_eq32_at_zero`) |
| App. C (`L909–940`), `Fig. 9`–`Fig. 11` (`WUpToOrder2.pdf`, `DerivativeOfFirstOrderW.pdf`, `DerivativeOfSecondOrderW.pdf`) | Perturbative $W$ and bare-leg $G_1$–$G_4$ up to $O(V_4^2)$ | `PerturbativeW.lean`; `PerturbativeGreens.lean` (`deriv_coupling_paramG4_zero`); `PerturbativeGreensSecondOrder.lean` (`half_deriv2_coupling_paramG4_zero`, `deriv2_coupling_paramG4_zero`) |
| App. C (`L941–954`), `Fig. 12` (`G4UpToOrder2.pdf`) | Dressed propagator subtraction $G_4 = s + t + u$ at $O(V_4^2)$ | `PerturbativeDressedG4.lean` (`dressedFirstOrderG4`, `half_deriv2_coupling_paramG4_dressed_eq`); `PerturbativeParquetVerification.lean` (`deriv2_coupling_paramG4_fixed_G2_zero`, `deriv2_coupling_paramG4_fixed_G2_eq_dressed_zero`) |
| App. C (`L955–995`), `Eq. (47)` (`L965–971`), `Fig. 13`–`Fig. 15` (`Lambda2IntUpToOrder2.pdf`, `2ndDerivativeOfFirstOrderLambda2Int.pdf`, `DerivativeOfSecondOrderLambda2Int.pdf`) | $\Lambda_2^{\mathrm{int}}$ to $O(V_4^2)$ (`Fig. 13`), $\partial_2^2 \Lambda_2^{\mathrm{int}} = \tfrac{1}{4} V_4 + \tfrac{1}{8}(t+u) + \cdots$ (repaired `Eq. (47)`, `Figs. 14–15`) | `CoupledLegendre.lean`; `CoupledLegendreSecondOrder.lean` (`deriv_coupling_Lambda2IntCoupled_zero_v1_zero`, `half_deriv2_coupling_Lambda2IntCoupled_zero_v1_zero`); `PerturbativeParquet.lean` (`deriv_coupling_partial2_partial2_Lambda2IntCoupled_zero`, `half_deriv2_coupling_partial2_partial2_Lambda2IntCoupled_zero`); `ErrataWitnesses.lean` (`eq47_repeated_index_typo_discrepancy`, `eq47_g4_rhs_typo_discrepancy`) |
| App. C (`L996–1018`), `Fig. 16`–`Fig. 17` (`G2Lambda2Int.pdf`, `4thDerivativeOfFirstOrderLambda2Int.pdf`) | BSE verification ($O(V_4^2)$ channels) and $\partial_1^4 \Lambda_2^{\mathrm{int}}$ (`V₄` at $O(V_4)$, $0$ at $O(V_4^2)$) | `PerturbativeParquet.lean` (`deriv_coupling_partial1_four_Lambda2IntCoupled_zero`); `PerturbativeParquetVerification.lean` (`coupled_betheSalpeter_near_zero`, `coupled_parquetEquation_near_zero`, `fig16_g4_contract_partial2_partial2_zero`, `parquet_first_order_consistency_zero`, `deriv2_coupling_partial1_four_Lambda2IntCoupled_zero`) |
| App. D (`L1019–1037`), `Fig. 18` (`DiagrammaticRules.pdf`) | Feynman diagrammatic rules & symmetry conventions | Captured directly by the symmetric tensor, propagator, and Isserlis–Wick contraction conventions in `GaussianWick.lean`, `GaussianQuarticVar.lean`, and `PerturbativeParquetVerification.lean` |

## Formalization Notes

This document records the finite-dimensional quantum-number domain convention and eight minor, repairable typographical, sign, combinatorial, and hypothesis discrepancies identified during formalization of:

- **Title**: *A functional-analysis derivation of the parquet equation*
- **Authors**: Christian J. Eckhardt, Patrick Kappl, Anna Kauch, Karsten Held
- **Source**: `arXiv:2305.16050v2` (*SciPost Phys.* 15, 203 (2023), DOI `10.21468/SciPostPhys.15.5.203`, `Paper.tex`)

Items 1–8 below each have both a genuine-carrier counterexample theorem proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers/arxiv_2305_16050/ErrataWitnesses.lean` and a sharp repaired formulation verified in `Papers/arxiv_2305_16050/`.

---

### 1. Action Exponential Sign in `Eq. (2)` (`Paper.tex:241–244`)

- **Source text**: `Paper.tex:228–244` defines the quadratic part of the action with $V_2 = -G_0^{-1} \prec 0$ in `Eq. (1)` and then writes $Z = N \int \mathrm{D}\Phi\, e^{-S}$ in `Eq. (2)`, while `Eq. (5)` (`Paper.tex:272–275`) states $\frac{1}{n!} \langle \Phi^n \rangle = \delta W / \delta V_n \eqqcolon \widetilde{G}_n$ without a minus sign and `Eq. (37)` (`Paper.tex:766–769`) states $\delta Z / \delta V_n = \frac{1}{n!} \delta^n Z / (\delta V_1)^n$.
- **Counterexample**:
  - `Papers.arxiv_2305_16050.eq2_exp_neg_diverges`: at $p = 1$, $V_2 = -1$ (`((0, V₂)) ∈ posDefNegDomain 1`), the integral $\int \exp(-S)$ diverges on `FieldSpace 1`.
  - `Papers.arxiv_2305_16050.eq2_exp_neg_violates_eq5`: defining $W_{\mathrm{neg}}(z) := \ln \int \exp(-S)$ where convergent at $p = 1$, $V_2 = +1$, we get $\partial_2 W_{\mathrm{neg}} = -1/2 \ne +1/2 = \tfrac{1}{2} \partial_1^2 W_{\mathrm{neg}}$, violating `Eq. (5)` and `Eq. (37)`.
- **Repair**: `Phi4Integral.lean` defines `phi4Partition` and `phi4FreeEnergy` using the consistent Vasiliev $\exp(+S)$ integrand on `posDefNegDomain p`, validating `Eq. (5)` (`hasDerivWithinAt_phi4FreeEnergy_quartic`) and `Eq. (37)` (`partial2_phi4Partition_eq_half_partial1_partial1`).

### 2. 4-Leg Tadpole Symmetry Factor in `Fig. 1` Row 2 (`Paper.tex:264`)

- **Source text**: `Fig. 1` (`FeynmanDiagrams/DiagramsForW.pdf`, row 2, first diagram) prints symmetry factor $1/16$ on the second-order 4-leg tadpole diagram $V_4^{abcd} V_4^{efgh} \mu_a \mu_b \mu_c \mu_e G_0^{df} G_0^{gh}$ (whereas the row-1 2-line bubble $V_4^{abcd} V_4^{efgh} \mu_a \mu_b \mu_e \mu_f G_0^{cg} G_0^{dh}$ genuinely has symmetry factor $1/16$).
- **Counterexample**: `Papers.arxiv_2305_16050.fig1_row2_tadpole_coeff_discrepancy` evaluates $\tfrac{1}{2} \frac{\mathrm{d}^2}{\mathrm{d}\varepsilon^2}\big|_{\varepsilon=0} W_k$ for $p = 1$, $k = 2$, $N = 1$, $V_4 = -1$, $V_2 = -1$, $V_1 = 1$, obtaining $83/144$ whereas the printed $1/16$ coefficient yields $5/9$ (a difference of $1/48$).
- **Repair**: The exact Wick contraction of $\tfrac{1}{2} (\langle \Phi_4^2 \rangle_0 - \langle \Phi_4 \rangle_0^2)$ yields $1/12$ on the 4-leg tadpole diagram (`halfVar_phi4Quartic_gaussian` in `GaussianQuarticVar.lean`; `half_deriv2_coupling_phi4CoupledFreeEnergy_zero` in `PerturbativeW.lean`).

### 3. Gaussian Quadratic Term Sign in `Fig. 2` (`Paper.tex:328`)

- **Source text**: `Fig. 2` (`FeynmanDiagrams/DiagramsForLambda1.pdf`) depicts the quadratic Gaussian contribution to the first Legendre transform $\Lambda_1(G_1)$ with positive relative sign $+\tfrac{1}{2} \langle G_1, G_0^{-1} G_1 \rangle$ relative to $-\tfrac{1}{2} \mathrm{Tr}\ln G_0^{-1}$.
- **Counterexample**: `Papers.arxiv_2305_16050.fig2_gaussian_sign_discrepancy` proves for the Gaussian model at $p = 1$, $N = 1$, $V_2 = -1$, $g_1 = 1$ that $\Lambda_1(g_1) - (\tfrac{1}{2}\ln(2\pi) - \tfrac{1}{2}\ln\det(-V_2)) = -1/2 \ne +1/2 = \tfrac{1}{2}\langle g_1, G_0^{-1} g_1 \rangle$.
- **Repair**: `Lambda1_phi4FieldFreeEnergy_gaussian` (`Phi4Parquet.lean`) establishes the exact negative sign $-\tfrac{1}{2} \langle g_1, (-V_2) g_1 \rangle$, ensuring $C_2 = \partial_1^2 \Lambda_1 = V_2 = -G_0^{-1}$ (`onePIVertex2_phi4FieldFreeEnergy_gaussian`).

### 4. Missing Parentheses in `Paper.tex:510` ($\widetilde{G}_2$ Substitution)

- **Source text**: The prose line at `Paper.tex:510` following `Eq. (24)` (`Paper.tex:504–509`) writes $\widetilde{G}_2 = \tfrac{1}{2} G_2 + G_1 G_1$ (missing parentheses around $G_2 + G_1 G_1$), whereas `Eq. (25)` (`Paper.tex:514–530`) and Appendix A `Eqs. (35)–(37)` (`Paper.tex:736–769`, using $\delta G_2 / \delta \widetilde{G}_2 = 2$ at `Paper.tex:741`) require $\widetilde{G}_2 = \tfrac{1}{2}(G_2 + G_1 G_1)$.
- **Counterexample**: `Papers.arxiv_2305_16050.prose_l510_alpha2_discrepancy` shows in the Gaussian model at $p = 1$, $z = (1, -1)$ that $\partial_2 W = 1 \ne 3/2 = \tfrac{1}{2} G_2 + G_1^2$.
- **Repair**: `alphaOfBeta` (`SecondLegendre.lean`) uses $\widetilde{G}_2^{ab} = \tfrac{1}{2}(G_2^{ab} + G_1^a G_1^b)$, matching `partial2_phi4FreeEnergy_eq` (`Phi4Integral.lean`).

### 5. Spurious $O(V_4^0)$ Term in `Fig. 5` (`Paper.tex:484`)

- **Source text**: `Fig. 5` (`FeynmanDiagrams/diagramsForLambda2Int.pdf`) displays a non-interacting $O(V_4^0)$ diagram $\tfrac{1}{2}\,\blacksquare\!\text{—}\!\blacksquare$ inside the diagrammatic expansion of $\Lambda_2^{\mathrm{int}}$.
- **Counterexample**: `Papers.arxiv_2305_16050.fig5_spurious_gaussian_term_discrepancy` proves in the Gaussian model ($p = 1$, $N = 1$, $V_4 = 0$) at $(G_1, G_2) = (1, 1)$ that $\Lambda_2^{\mathrm{int}}$ is constant ($\partial_1 \Lambda_2^{\mathrm{int}} = 0$ and $\partial_2 \Lambda_2^{\mathrm{int}} = 0$), refuting all candidate nonconstant $O(V_4^0)$ expressions ($\tfrac{1}{2} G_1^\top G_2^{-1} G_1$, $\tfrac{1}{2} G_1^\top G_2 G_1$, and $\tfrac{1}{2} G_2$).
- **Repair**: `Lambda2Int_gaussian` (`GaussianModel.lean`) proves that at $V_4 = 0$, $\Lambda_2^{\mathrm{int}}(G_1, G_2) = \ln(N(2\pi)^{p/2}) + \tfrac{p}{2}$ is constant in $(G_1, G_2)$, and `partial2_Lambda2IntCoupled_zero` (`PerturbativeParquet.lean`) proves $\partial_2 \Lambda_2^{\mathrm{int}}|_{V_4=0} = 0$.

### 6. Omitted $+V_2$ Term in `Eqs. (25)–(30)` and Index Typo at `Paper.tex:582` (`Paper.tex:514–631`)

- **Source text**: In Section 4 (`Paper.tex:514–631`), `Eqs. (25)–(30)` write the $(1, 1)$-block derivative without the additive $+V_2$ arising from chain-ruling `Eqs. (22)–(24)` (`Paper.tex:491–509`, yielding $\partial_1 \hat{\Lambda}_2 = -V_1 - V_2 G_1$; the $+V_2$ shift cancels upon substituting repaired `Eq. (30)` into `Eq. (31)`, `Paper.tex:633–645`), and `Paper.tex:582` also contains an index/subscript typo `\ddelfrac{\myLambda{2}}{\mybeta{1}{\ff}}{\mybeta{q}{\cc}}` ($G_1^f, G_q^c$ instead of $G_1^e, G_1^f$). (Appendix A, `Paper.tex:728–814`, avoids the $+V_2$ shift because it differentiates $\partial_2 \hat{\Lambda}_2 = -\tfrac{1}{2} V_2$, which has no $G_1$-dependent term.)
- **Counterexample**: `Papers.arxiv_2305_16050.eqs25_30_missing_v2_discrepancy` verifies in the Gaussian model ($p = 1$, $N = 1$, $V_4 = 0$) at $y = (0, 1) \in \mathrm{hatDomain}$ that $\partial_1^2 \hat{\Lambda}_2 = 0 \ne -1 = \mathrm{effMass2} = \partial_1^2 \hat{\Lambda}_2 + V_2$.
- **Repair**: `SecondLegendre.lean` and `Parquet.lean` define `effMass2` / `effMass2Matrix` as $\partial_1^e \partial_1^c \hat{\Lambda}_2 + V_2^{ec}$ and prove the repaired inverse-second-derivative identities (`second_inverse_derivative_11_repaired`, `paramG2_eq_neg_inv_effMass2Matrix_sub_repaired`, `effMass2Matrix_eq_neg_inv_paramG2Matrix`, `first_deriv_second_inverse_11_repaired`, `first_deriv_paramG2_repaired`, `connectedGreen4_via_hatLambda2`, `second_deriv_paramG2_repaired`).

### 7. Zero-Source Hypothesis (`V₁ = 0`) in `Eq. (32)` / `Eq. (46)` and Dropped `1/2` Factor at `Paper.tex:882`

- **Source text**: `Eq. (32)` (`Paper.tex:648–655`) and `Eq. (46)` (`Paper.tex:888–896`) state $\partial_2^{cd} \partial_1^a \partial_1^b \hat{\Lambda}_2 = 2\,\partial_2^{ab} \partial_2^{cd} \Lambda_2^{\mathrm{int}}$ without explicitly restating the even-theory / zero-source hypothesis $V_1 = 0$ ($G_1 = G_3 = 0$) needed to drop odd-point terms; additionally, line 2 of `Eq. (45)` at `Paper.tex:882` (`Paper.tex:870–886`) drops the factor `1/2` from `Paper.tex:876` (printing $-(G_2^{-1})^{ec}(G_2^{-1})^{fd}$ instead of $-\tfrac{1}{2}(G_2^{-1})^{ec}(G_2^{-1})^{fd}$).
- **Counterexample**: Using the smooth, even, strictly convex 1-site spin-1 model $W_{\mathrm{spin1}}(v_1, v_2) = \ln(1 + 2 e^{v_2/2} \cosh v_1)$ (`ErrataWitnesses.lean`):
  - `Papers.arxiv_2305_16050.W_spin1_nonvacuity_and_eq32_at_zero` confirms that `wSpin1` satisfies every standing regularity, parity, convexity, and Schwinger PDE hypothesis, and satisfies `Eq. (32)` and `Eq. (33)` at $(0, 0)$.
  - `Papers.arxiv_2305_16050.eq32_false_at_nonzero_v1` proves that at $z_0 = (\ln 2, 0)$ ($V_1 = \ln 2 \ne 0$, $G_1 = 3/7$, $G_2 = 26/49$, $G_3 = -114/343$), $\partial_2 \partial_1^2 \hat{\Lambda}_2(y_0) = -2423/128 \ne -10577/1352 = 2\,\partial_2^2 \Lambda_2^{\mathrm{int}}(y_0)$.
- **Repair**: `Parquet.lean` (`mixed_third_deriv_eq_two_partial2_lambda2Int`, `off_diagonal_second_deriv`, `parquetEquation`) formalizes the identities cleanly under `IsEvenInV1` at $V_1 = 0$ with the repaired Appendix B derivation.

### 8. Repeated-Index and RHS Symbol Typos in `Eq. (47)` (`Paper.tex:965–971`)

- **Source text**: In Appendix C (`Paper.tex:965–971`), `Eq. (47)` prints a repeated pair of indices $G_2^{ef} G_2^{ef}$ (instead of $G_2^{ef} G_2^{gh}$) at `Paper.tex:967` in the first-order Luttinger–Ward expression, and writes $\tfrac{1}{4} G_4^{abcd}$ at `Paper.tex:968` on the right-hand side instead of $\tfrac{1}{4} V_4^{abcd}$ (which equals $\tfrac{1}{4} G_4$ only when amputating bare propagators at first order $O(V_4)$).
- **Counterexamples**:
  - `Papers.arxiv_2305_16050.eq47_repeated_index_typo_discrepancy`: at $p = 2$, $V_4 \equiv -1$, $y = (0, I)$, the printed repeated-index sum yields $\tfrac{1}{8} \partial_2^{00} \partial_2^{00} (\sum V_4^{efgh} G_2^{ef} G_2^{ef}) = -1 \ne -1/4 = \tfrac{1}{4} V_4^{0000}$.
  - `Papers.arxiv_2305_16050.eq47_g4_rhs_typo_discrepancy`: at $p = 1$, $V_4 \equiv -1$, the true contraction gives $(1/4) V_4^{0000} = -1/4$, whereas $(1/4) \partial_\varepsilon G_4|_{\varepsilon=0} = -4 \ne -1/4$ (at $V_2 = -1/2$) and the dressed second-order part of $(1/4) G_4$ equals $3/8 \ne 0$ (at $V_2 = -1$).
- **Repair**: `deriv_coupling_partial2_partial2_Lambda2IntCoupled_zero` (`PerturbativeParquet.lean`) proves $\frac{\mathrm{d}}{\mathrm{d}\varepsilon}\big|_{\varepsilon=0} \partial_2^{ab} \partial_2^{cd} \Lambda_2^{\mathrm{int}} = \tfrac{1}{4} V_4^{abcd}$ (`Fig. 14`).

### 9. Finite-Dimensional Quantum-Number Discretization (Section 2, `Paper.tex:234–245`)

- **Source text**: `Paper.tex:234–245` writes fields $\Phi$ indexed by quantum numbers $a_1, \dots, a_n$ ("discrete, continuous, or a mixture of both"), formal Feynman path integrals $\int \mathrm{D}\Phi$, and $\tfrac{1}{2}\ln(-V_2^{-1})$ / $\tfrac{1}{2}\ln G_2$.
- **Formalization convention**: `Defs.lean` formalizes the bosonic field space on an arbitrary finite quantum-number dimension `p : ℕ` (`FieldSpace p := EuclideanSpace ℝ (Fin p)` and `SymMat p := selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)`). This matches the paper's discrete-index contractions (`∑ e : Fin p`) and matrix inversions (`(G₂⁻¹)^{ab}`), while rendering the Lebesgue path integral (`phi4Partition` in `Phi4Integral.lean`), Gaussian determinant term (`halfLogDet`), and convex Legendre-transform diffeomorphisms (`openConvex_pairing_diffeo`, `paramGrad_diffeo`) rigorously well-defined without infinite-dimensional measure-theoretic or operator-domain hypotheses.
