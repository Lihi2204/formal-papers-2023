# Formalization of arXiv:2308.16332 — *A new provably stable weighted state redistribution algorithm*

- **Paper**: Marsha Berger and Andrew Giuliani, *A new provably stable weighted state redistribution algorithm* ([arXiv:2308.16332v2](https://arxiv.org/abs/2308.16332v2))
- **Source**: the source archive (`ex_shared.tex`, `main.tex`, `supplementary_materials.pdf`, `2D_cut_square/*.tex`)
- **Root umbrella**: `Papers/arxiv-2308.16332.lean` (`Papers.arxiv_2308_16332`)
- **Layer 3 `PaperLib` Infrastructure Built / Extended**:
  - `PaperLib.NumericalAnalysis.FiniteVolume.StateRedistribution` (`PaperLib/NumericalAnalysis/FiniteVolume`)
  - `PaperLib.Analysis.Complex.UnitDiskStability` (`PaperLib/Analysis/Complex`)
  - Reuses existing `PaperLib.NumericalAnalysis.FiniteVolume.SlopeLimiter` (`minmod`), `PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun` (`heunStep`), `PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta` (`shuOsherStages`, `gottlieb_shu_osher_ssp`), and `PaperLib.NumericalAnalysis.TimeIntegration.OperatorSplitting` (`discreteTotalVariation`, `HasBoundedDiscreteTV`).
- **Verification**: `0` errors, `0` warnings, `0` `sorry`s, standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

## Formalization Notes

All differences from the source statements and source-precision clarifications discovered in
the source archive (*A new provably stable weighted state redistribution
algorithm*, Marsha Berger and Andrew Giuliani) are documented below: (1) exact source location, (2) mathematical explanation of the counterexample, (3)
compiling Lean 4 counterexample satisfying all remaining original hypotheses, and (4) sharp
amended theorem(s).

---

### 1. Missing $\lambda$ Factor and Reversed Flux Sign in 1D Conservation Equation (Section 2, line 160)

1. **Source location**:
   - `main.tex`, Section 2, unnumbered display at line 160, derived from Eq. (2.5) (lines 145–150) and Eq. (2.6) (lines 152–157).
2. **Counterexample explanation**:
   Substituting $w_{0,0} = 1$ and $w_{1,0} + w_{1,1} = 1$ from Eq. (2.6) into Eq. (2.5),
   $$
   \alpha U_0^{n+1} + U_1^{n+1} = \alpha w_{0,0} U_0^n + (w_{1,0}+w_{1,1}) U_1^n + w_{0,0}\lambda f_{-1/2}^n - (w_{1,0}+w_{1,1})\lambda f_{3/2}^n + (w_{1,0}+w_{1,1}-w_{0,0})\lambda f_{1/2}^n,
   $$
   yields the true discrete conservation identity $\alpha U_0^{n+1} + U_1^{n+1} = \alpha U_0^n + U_1^n + \lambda(f_{-1/2}^n - f_{3/2}^n)$. Line 160 instead prints
   $$
   \alpha U_0^{n+1} + U_1^{n+1} = \alpha U_0^n + U_1^n + f_{3/2}^n - f_{-1/2}^n,
   $$
   dropping the CFL factor $\lambda$ and reversing the flux-difference sign. For $\alpha = 1/2$, $\lambda = 1$, $w_{0,0} = 1$, $w_{1,0} = w_{1,1} = 1/2$, initial state $U \equiv 0$, and fluxes $f_{-1/2} = f_{1/2} = 0, f_{3/2} = 1$, the actual weighted SRD mass is $-1 \ne 1$.
3. **Compiling Lean counterexample** (`Papers/arxiv-2308.16332/OneDimModel.lean`):
   - `Papers.arxiv_2308_16332.mergeRight_line160_erratum_counterexample`
4. **Sharp amended theorems**:
   - `Papers.arxiv_2308_16332.mergeRight_cons_eq` (`OneDimModel.lean`)
   - `Papers.arxiv_2308_16332.mergeRight_cons_of_wts` (`OneDimModel.lean`)
   - `NumericalAnalysis.FiniteVolume.sum_smul_stateRedistribute_neighborhoodAvg` (`PaperLib/NumericalAnalysis/FiniteVolume/StateRedistribution.lean`)

---

### 2. Omitted Outer Redistribution Step in Printed Pre-Merging Formula (Section 4, lines 344–349)

1. **Source location**:
   - `main.tex`, Section 4, Eq. (4.1), lines 344–349 (contrasted with Section 2 line 219 and `supplementary_materials.pdf` `SM1` lines 21–24).
2. **Counterexample explanation**:
   Line 219 defines pre-merging as applying SRD to $U^{\mathrm{init}}$ before finite-volume time stepping: $U^0 = \mathrm{SRD}(U^{\mathrm{init}})$, which requires both computing the weighted neighborhood averages $\widehat{Q}_j^{\mathrm{init}} = \frac{1}{\widehat{V}_j}\sum_{i \in M_j} w_{i,j} V_i U_i^{\mathrm{init}}$ and redistributing them back to the grid via $U_i^0 = \sum_{j \in W_i} w_{i,j} \widehat{Q}_j^{\mathrm{init}}$. However, Eq. (4.1) (lines 344–349) prints only the first stage, equating $U^0$ directly to $\frac{1}{\widehat{V}_j}\sum_{i \in M_j} w_{i,j} V_i U_i^{\mathrm{init}}$ (`printedPremerge`) with a mismatched free index $j$. Evaluating `printedPremerge` on the 1D left-merging mesh with $\alpha = 1/4$, $w = \alpha = 1/4$, and $U^{\mathrm{init}}_i = \mathbf{1}_{i = -1}$ gives $\widehat{Q}^{\mathrm{init}}_{-1} = 1$, $\widehat{Q}^{\mathrm{init}}_0 = 3/4$, and total mass on $\{-1, 0\}$ equal to $1 \cdot 1 + \frac{1}{4}\cdot\frac{3}{4} = \frac{19}{16} \ne 1 = \sum_{i \in \{-1,0\}} V_i U^{\mathrm{init}}_i$, whereas full `premergeState` gives $U^0_{-1} = \frac{13}{16}$, $U^0_0 = \frac{3}{4}$, and exact discrete conservation ($\frac{13}{16} + \frac{1}{4}\cdot\frac{3}{4} = 1$).
3. **Compiling Lean counterexamples** (`Papers/arxiv-2308.16332/OneDimModel.lean`):
   - `Papers.arxiv_2308_16332.printedPremerge`
   - `Papers.arxiv_2308_16332.premerge_erratum_counterexample`
4. **Sharp amended theorems**:
   - `Papers.arxiv_2308_16332.premergeState`, `Papers.arxiv_2308_16332.premergeState_conserves`, `Papers.arxiv_2308_16332.premergeState_mem_Icc` (`OneDimModel.lean`)
   - `NumericalAnalysis.FiniteVolume.sum_smul_stateRedistribute_neighborhoodAvg`, `NumericalAnalysis.FiniteVolume.stateRedistribute_neighborhoodAvg_mem_Icc` (`StateRedistribution.lean`)

---

### 3. Misprinted Diagonal Weights $w_{2,2} = w_{1,1} = \frac{1}{2} - \alpha_0$ in $2 \times 2$ Central Merging (Section 4.1 Property 4, line 480)

1. **Source location**:
   - `main.tex`, Section 4.1, Property 4, unnumbered display at line 480, derived from Eq. (4.6) (lines 470–476) with overlap counts $N_1 = N_2 = 3, N_5 = 2$.
2. **Counterexample explanation**:
   With $\alpha_{\mathrm{target}} = 1/2$, $W_1 = \{0, 1, 4\}$ ($N_1 = 3$), $W_2 = \{0, 2, 6\}$ ($N_2 = 3$), and $\alpha_0 = \alpha_4 = \alpha_6 = \frac{1}{2}l^2$, Eq. (4.6) sets $w_{1,0} = w_{1,4} = \frac{1}{2} - \alpha_0$ and $w_{2,0} = w_{2,6} = \frac{1}{2} - \alpha_0$. Thus the residual self-weights must be
   $$
   w_{1,1} = 1 - (w_{1,0} + w_{1,4}) = 2\alpha_0, \qquad w_{2,2} = 1 - (w_{2,0} + w_{2,6}) = 2\alpha_0
   $$
   (which matches `SM2.1` lines 50–51, where only $w_{1,0} = w_{2,0} = \frac{1}{2} - \alpha_0$ and $w_{5,0} = 1 - 2\alpha_0$ are needed). Line 480 instead prints $w_{2,2} = w_{1,1} = \frac{1}{2} - \alpha_0$, yielding row sum $\sum_{j \in W_1} w_{1,j} = \frac{3}{2} - 3\alpha_0 \ne 1$ for every $\alpha_0 \ne 1/6$. Consequently, `stateRedistribute` fails to reproduce the constant state $1$ on cells $1, 2$ and fails discrete conservation for constant $U \equiv 1$ across all $l \in (0, 1]$ with $\alpha_0 = l^2/2 \ne 1/6$ (e.g., at $l = 1/2$, $\alpha_0 = 1/8$, the mass discrepancy on `Fin 9` is $7/32$).
3. **Compiling Lean counterexample** (`Papers/arxiv-2308.16332/CentralMerging.lean`):
   - `Papers.arxiv_2308_16332.erratum3_2x2_weights_counterexample`
4. **Sharp amended theorems** (`Papers/arxiv-2308.16332/CentralMerging.lean`):
   - `Papers.arxiv_2308_16332.central2x2W_eq_thresholdRedistWeight` (establishing $w_{1,1} = w_{2,2} = w_{5,5} = 2\alpha_0$ and $\sum_{j \in W_i} w_{i,j} = 1$)
   - `Papers.arxiv_2308_16332.central2x2_SM23_eq`, `Papers.arxiv_2308_16332.central2x2ZeroCoeff_nonneg`, `Papers.arxiv_2308_16332.central2x2_threshold_mem_Icc`, `Papers.arxiv_2308_16332.central2x2_threshold_conservation`

---

### 4. Sign discrepancy in $\kappa \leftrightarrow z$ Inversion and $\lambda = 1$ Borderline Eigenmode in Appendix B GKS Stability (lines 1030, 1061–1062, 1068, 1121–1125)

1. **Source location**:
   - `main.tex`, Appendix B:
     - Note 4(a): unnumbered display solving Eq. (B.3), line 1068.
     - Note 4(b): Regime 2 unit-circle claim (lines 1061–1062), Appendix B GKS Theorem (lines 1030, 1121–1125), and Section 2 line 226.
2. **Counterexample explanation**:
   - **Note 4(a)**: Solving $\kappa = \lambda / (z - 1 + \lambda)$ (Eq. (B.3)) for $z$ gives $z = (1 - \lambda) + \lambda / \kappa$, whereas line 1068 prints $z = (1 - \lambda) - \lambda / \kappa$ with the opposite sign (always distinct from the true value whenever $\lambda \ne 0$ and $\kappa \ne 0$).
   - **Note 4(b)**: Lines 1061–1062 assert that whenever $|\kappa| = 1$ and $\kappa \ne 1$, von Neumann stability implies $|z| < 1$, and lines 1030, 1121–1125 state that GKS stability holds (no bounded nonzero solutions with $|z| \ge 1$ except $z = 1, \hat{U} \equiv 1$) up to $\lambda = 1$. In fact, when $\lambda = 1$, $z = (1 - 1) + 1/\kappa = \kappa^{-1}$ satisfies $|z| = 1$ for every $|\kappa| = 1$. Choosing $z = -1, \kappa = -1$ ($|\kappa| = 1, \kappa \ne 1$) yields an exact bounded ($\|\hat{U}_j\| \le 1$), nonzero ($\hat{U}_{-2} = 1$), non-constant ($\hat{U}_0 \ne \hat{U}_{-2}$) GKS eigenmode for every $\alpha > 0$ and $0 \le w \le 1/2$:
     $$
     \hat{U}_j = \begin{cases} (-1)^j & j \le -2, \\ -\dfrac{1 - 2w + 2\alpha w}{1 + 2\alpha - 2w} & j = -1, \\ (-1)^j \left(-\dfrac{1 - 2w}{1 + 2\alpha - 2w}\right) & j \ge 0. \end{cases}
     $$
     In particular, both original SRD ($w = 1/2$, giving $c = -1/2, \hat{U}_j = 0$ for $j \ge 0$) and the new monotone weights ($w = \alpha$, giving $c = -(1 - 2\alpha + 2\alpha^2), d = -(1 - 2\alpha)$) possess a borderline $|z| = 1$ spatially oscillatory eigenmode at $\lambda = 1$; lines 1125–1126 only checked the boundary matrix (`|\kappa| < 1`) determinant root $\frac{2\alpha - 1}{2\alpha + 1}$ and overlooked the $|\kappa| = 1$ spatial wave mode. Note that no unstable growth ($|z| > 1$) occurs anywhere in $0 < \lambda \le 1$, and full GKS stability holds sharply on $0 < \lambda < 1$.
3. **Compiling Lean counterexamples** (`Papers/arxiv-2308.16332/GKSStability.lean`):
   - Note 4(a): `Papers.arxiv_2308_16332.erratum_4a_sign_ne`
   - Note 4(b): `Papers.arxiv_2308_16332.gksCounterexampleMode`, `Papers.arxiv_2308_16332.erratum_4b_counterexample`, `Papers.arxiv_2308_16332.erratum_4b_originalWeights`, `Papers.arxiv_2308_16332.erratum_4b_monotoneWeights`
4. **Sharp amended theorems** (`Papers/arxiv-2308.16332/GKSStability.lean`):
   - `Papers.arxiv_2308_16332.eq_one_sub_add_div_kappa`, `Papers.arxiv_2308_16332.norm_lt_one_of_one_lt_norm_kappa`
   - `Papers.arxiv_2308_16332.gksStability_leftMerge` (`0 < α`, `0 < lam < 1`, `0 ≤ w ≤ 1/2`), `Papers.arxiv_2308_16332.gksStability_leftMerge_monotoneWeights`, `Papers.arxiv_2308_16332.gksStability_leftMerge_originalWeights`
   - `Papers.arxiv_2308_16332.no_unstable_leftMergeMode` (`0 < lam ≤ 1` ensures `‖z‖ ≤ 1`), `Papers.arxiv_2308_16332.no_decaying_kappa_ge_one_leftMergeMode`, `Papers.arxiv_2308_16332.gksMatrix_det_sub_lam_one_originalWeights_root`

---

### 5. Misattributed Undershoot Magnitudes in Section 2 Figure 2 Prose (Section 2, line 248)

1. **Source location**:
   - `main.tex`, Section 2, Figure 2, lines 246–249 (specifically lines 247–248).
2. **Counterexample explanation**:
   Lines 246–247 describe two panels of Figure 2: the left panel compares new monotone weights ($w_{-1,-1} = \alpha = 0.2$) and original SRD weights ($w_{-1,-1} = 1/2$) after one step at $\lambda = 0.9$, while the right panel switches the original-SRD run to $\lambda = 0.3$ (30 steps to reach $t = 0.448$). Immediately after stating *"The original weights now use a CFL of $\lambda = 0.3$ so it is monotone... The original SRD scheme is much more diffusive with this small time step"*, line 248 asserts: *"It undershoots by -0.09, -0.05,-0.015 for the first three steps."* In reality, because $\lambda = 0.3 \le 1/3$, the $\lambda = 0.3$ original-SRD run is completely monotone and `[0, 1]`-preserving across every cell and every time step ($Q^n_j, U^n_j \in [0, 1]$ for all $n \ge 0, j \in \mathbb{Z}$). The reported undershoots match the first three time steps of the $\lambda = 0.9$ original-SRD run from the left panel:
   $$
   U^1_0 = -\frac{9}{98} \approx -0.0918, \qquad U^2_1 = -\frac{23}{490} \approx -0.0469, \qquad U^3_0 = -\frac{1829}{120050} \approx -0.0152.
   $$
3. **Compiling Lean witnesses** (`Papers/arxiv-2308.16332/OneDimTVD.lean` & `OneDimModel.lean`):
   - `Papers.arxiv_2308_16332.oneDimFig1_origSRD_cfl03_monotone` (proving the $\lambda = 0.3$ original-SRD run never undershoots and remains in `[0, 1]` for all $n, j$)
   - `Papers.arxiv_2308_16332.oneDimFig1_origSRD_undershoots` (proving the exact rational undershoots $-9/98, -23/490, -1829/120050$ occur at steps `1, 2, 3` of the $\lambda = 0.9$ original-SRD run)
4. **Sharp amended theorems** (`Papers/arxiv-2308.16332/OneDimModel.lean` & `OneDimTVD.lean`):
   - `Papers.arxiv_2308_16332.mergeLeftUSeq_mem_Icc_origSRD` ($0 \le \lambda \le 1/3$ guarantees $Q^n_j, U^n_j \in [\mathrm{lo}, \mathrm{hi}]$)
   - `Papers.arxiv_2308_16332.mergeLeftUSeq_tvd`, `Papers.arxiv_2308_16332.mergeLeftUSeq_unitStep_monotone_tvd`, `Papers.arxiv_2308_16332.oneDimFig1_monotoneWeights_cfl09_tvd`

---

### 6. Source Precision Clarifications & Minor Typographical Notes (Non-Counterexample)

The following items represent non-essential typographical slips, implicit boundary/division domains, or informal numeric claims in `main.tex` and `supplementary_materials.pdf` that are resolved cleanly in the Lean formalization:

1. **Wrong cross-reference in Appendix A.2.2 (`main.tex:995`)**: Line 995 cites Eq. (A.16) when substituting $\alpha_0, \lambda_0, \mathrm{CFL}$ into Eq. (A.18) (`eqn:A19`) (`unmergedLargeZero_neighborhoodAvg_eq`, `unmergedLargeZero_alpha0_sub_lam0_nonneg` in `PlanarNormalMerging.lean`).
2. **Division-by-zero edge cases in Eq. (A.16) (`main.tex:940`) and Eq. (A.12) (`main.tex:901–905`)**:
   - Line 940 divides by $s^2$, which requires $s = 1 - l_{1,4} > 0$ (`cfg2_A16_ineq`), whereas the cleared-denominator polynomial Eq. (A.14) proves $\alpha_1 - \lambda_1 \ge 0$ for all $s \in [0, 1]$ (`cfg2_alpha1_sub_lam1_nonneg`).
   - Lines 901–905 divide by $\lambda_{1,0}$, which requires $l_{0,3} < l_{0,2}$ and $\mathrm{CFL} > 0$ (`cfg1_threshold_ratio_eq_of_cfl_one`), whereas the cleared-denominator inequality holds uniformly for all $l_{0,3} \le l_{0,2}$ and $0 \le \mathrm{CFL} \le 1$ (`cfg1_threshold_monotoneReq_nonneg`).
3. **Figure 4 caption typo (`main.tex:459`)**: The caption prints $N_0 = 3$ for $3 \times 3$ central merging, whereas $C_0$ contributes only to neighborhood $0$ ($W_0 = \{0\}, N_0 = 1$), as used in `(SM2.4)` (`central3x3W` in `CentralMerging.lean`).
4. **Notation typos in `supplementary_materials.pdf` (`SM2.1`, `SM2.2`, page `SM5`, Fig. SM1 / `2D_9.tex`)**:
   - `(SM2.1)` (p. 3) writes $\lambda_{0,1}, \lambda_{2,0}$ with reversed index order relative to the directional convention $\lambda_{i,k}$ (inflow from cell $k$ into cell $i$, matching Eq. (A.4) and `(SM2.2)`).
   - `(SM2.2)` (pp. 4–5) prints $\widetilde{Q}_i$ without the neighborhood index $j$; the formalization uses explicit `restNeighborhoodAvg W w Q j i` (`StateRedistribution.lean`).
   - Page `SM5`, lines 65–70 repeat the paragraph and display for $\widetilde{Q}_4^{n-1}$ already printed on lines 62–66.
   - Fig. SM1 (`2D_cut_square/2D_9.tex`, lines 23 and 46) assigns the label $C_9$ to two distinct grid cells (`[0, 1] × [1, 2]` in $W_4$, and `[-4, -3] × [-2, -1]` in `inflow_6`); `CentralMerging.lean` models the 11-cell patch on `Fin 11` with indices `9` and `10`.
5. **Exact algebraic proofs replacing informal numerical sweeps**: Claims marked in `main.tex` and `supplementary_materials.pdf` as checked numerically (`CFL ≤ 0.94` for Configuration 2 original SRD, `CFL ≤ 0.92` and `CFL ≤ 0.71` for overlap count 3 in `SM3` / Property 3) are proved universally in exact real/rational arithmetic (`cfg2_origSRD_monotoneReq_pos_of_le_094`, `overlap3_threshold_quadCoeff_pos`, `overlap3_origSRD_quadCoeff_pos`), paired with sharp failure witnesses (`cfg2_origSRD_cfl_095_neg`, `overlap3_threshold_cfl_093_neg`, `overlap3_origSRD_cfl_072_neg`).

## Source & Attribution

- **Title**: *A new provably stable weighted state redistribution algorithm*
- **Author(s)**: Marsha Berger, Andrew Giuliani
- **Copyright**: Copyright © 2023 Marsha Berger, Andrew Giuliani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.16332v2 (`arXiv:2308.16332v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Highlights & Architectural Design

1. **Reusable Layer 3 Weighted SRD & Schur–Cohn Theory (`StateRedistribution.lean`, `UnitDiskStability.lean`)**:
   - Formalized `weightedNeighborhoodVol`, `neighborhoodAvg`, `stateRedistribute`, `thresholdRedistWeight`, `restStateRedistribute`, and `restNeighborhoodAvg` over arbitrary finite index types `ι` and real vector spaces `[AddCommMonoid E] [Module ℝ E]`, proving exact discrete conservation (`sum_smul_stateRedistribute_neighborhoodAvg`), `[lo, hi]` invariant-domain preservation, and the general `Q`-space linear advection decomposition (`neighborhoodAvg_advectStep_eq_restAvg`, `neighborhoodAvg_advectStep_mem_Icc`).
   - Extended `UnitDiskStability.lean` with closed unit-disk criteria (`HasRootsInClosedUnitDisk`, `hasRootsInClosedUnitDisk_quadratic_iff`), general-coefficient quadratic bridges (`forall_norm_lt_one_of_pos_quadratic_iff`, `forall_norm_le_one_of_pos_quadratic_iff`), and `2 × 2` matrix trace/determinant Schur–Cohn characterizations (`isSchurStable_fin_two_iff`, `forall_eigenvalue_norm_lt_one_iff_fin_two`, `forall_det_sub_norm_lt_one_iff_fin_two`, `forall_eigenvalue_norm_le_one_iff_fin_two`).
2. **1D Cut-Cell Model, Pre-Merging, SSP-RK2 & Neighborhood Limiters (`OneDimModel.lean`, `OneDimTVD.lean`)**:
   - Covered both 2-cell merging right (`mergeRight_cons_of_wts`, `mergeRight_mem_Icc_targetOne`, `mergeRight_mem_Icc_targetHalf`, cell-merging reduction, non-monotone witnesses) and infinite-grid merging left (`thresholdRedistWeight_mergeLeft_eq`, `mergeLeftQStep_mem_Icc_monotoneWeights`, `mergeLeftUSeq_mem_Icc`, `mergeLeftQStep_mem_Icc_origSRD`, conservation on `[-N, N]`).
   - Proved exact 3-step and multi-step 1D TVD + monotonicity preservation (`SM1` / `Property 6`: `discreteTotalVariation_mergeLeftPremergeQ_le`, `discreteTotalVariation_mergeLeftQStep_le`, `discreteTotalVariation_stateRedistribute_mergeLeft_le`, `mergeLeftUSeq_tvd`, `mergeLeftUSeq_unitStep_monotone_tvd`), plus Figure 2 rational undershoot and $\lambda = 0.3$ monotonicity witnesses (`oneDimFig1_origSRD_undershoots`, `oneDimFig1_origSRD_cfl03_monotone`, `oneDim_noPremerge_not_tvd`).
   - Bridged Layer 3's `ExplicitHeun.heunStep` to `RungeKutta.shuOsherStages` (`sspRk2Alpha`, `sspRk2Beta`, `heunStep_eq_rk2_midpoint`, `heunStep_eq_shuOsherStages_two`), deriving SSP convex-functional / `[lo, hi]` / TVD stability directly from `RungeKutta.gottlieb_shu_osher_ssp` (`heunStep_convex_le`, `heunStep_mem_Icc`, `heunStep_tvd`), alongside the $h/2$ centroid separation comparison between Eq. (4.8) and Eq. (4.9) (`mergeLeft_centroid_diff_zero_neg_one`, `neighborhoodSlopeL2_abs_le`, `neighborhoodSlopeL1_unbounded_backward_quotient`).
3. **2D Upwind, Normal Merging (`N ≤ 2`) & Unmerged Cut Cells (`PlanarNormalMerging.lean`)**:
   - Proved Property 1 (`upwindStep2D_mem_Icc`, `exists_upwindStep2D_not_mem_Icc_of_one_lt`), the full Appendix A.1 `(A.1)–(A.7)` update (`srd_general_update_eq`, `srd_general_update_mem_Icc`), Property 3 Configuration 1 & Configuration 2 for threshold weights across all `0 ≤ CFL ≤ 1` (`cfg1_threshold_mem_Icc`, `cfg2_threshold_mem_Icc`), $\alpha\beta$-scheme counterexample (`cfg1_alphaBeta_concrete_witness`), original SRD exact CFL $\le 0.94$ bound + `0.95` and footnote `CFL = 1, l = 1/6` failure witnesses, and Property 2 for unmerged large cut cells (`unmergedOne_neighborhoodAvg_one_mem_Icc`, `unmergedLargeZero_mem_Icc`, `unmergedLargeZero_sharpness_lt_half`).
4. **Central Merging (`2×2`, `3×3`) & Overlap Count 3 (`CentralMerging.lean`, `MultiOverlapMerging.lean`)**:
   - Proved Property 4 full-CFL `[lo, hi]` monotonicity and discrete conservation for $2 \times 2$ central merging on `Fin 9` (`central2x2_threshold_mem_Icc`, `central2x2_threshold_conservation`) alongside the `Erratum 3` counterexample (`erratum3_2x2_weights_counterexample`) in `CentralMerging.lean`.
   - Proved Property 5 no-go theorem (`central3x3_no_symmetric_monotone_weights` and nonsymmetric extension `central3x3_nonsymmetric_neg_of_pos`) on `Fin 11` in `CentralMerging.lean`.
   - Upgraded `SM3` / Property 6 (overlap count 3 on `Fin 6`) in `MultiOverlapMerging.lean` from numeric plots to exact algebraic proofs for threshold weights across `0 ≤ CFL ≤ 0.92` (`overlap3_threshold_quadCoeff_pos`, `overlap3_threshold_mem_Icc`, `overlap3_threshold_cfl_093_neg`) and original SRD across `0 ≤ CFL ≤ 0.71` (`overlap3_origSRD_quadCoeff_pos`, `overlap3_origSRD_mem_Icc`, `overlap3_origSRD_cfl_072_neg`).
5. **Appendix B GKS Stability & `λ = 1` Counterexample (`GKSStability.lean`)**:
   - Proved global GKS stability across all `0 < α`, `0 < λ < 1`, and `0 ≤ w ≤ 1/2` (`gksMatrix_isSchurStable`, `gksStability_leftMerge`, `gksStability_leftMerge_monotoneWeights`, `gksStability_leftMerge_originalWeights`) via `UnitDiskStability`, absence of `‖z‖ > 1` modes for `0 < λ ≤ 1` (`no_unstable_leftMergeMode`), and the exact `λ = 1, z = -1, κ = -1` borderline eigenmode falsifying the printed `λ = 1` endpoint (`erratum_4b_counterexample`).

## Source-to-Lean Correspondence

| Paper Item (`arXiv:2308.16332v2`) | Primary Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2, Eq. (2.5)–(2.7) (lines 93–198) | `OneDimModel.lean` | `mergeRight_cons_of_wts`, `mergeRight_mem_Icc_targetOne`, `mergeRight_cellMerging_mem_Icc`, `mergeRight_line160_erratum_counterexample` |
| Sec. 2 Merging Left, Eq. (2.8) & Fig. 2 (lines 199–250) | `OneDimModel.lean`, `OneDimTVD.lean` | `mergeLeft_simple_eq`, `mergeLeftQStep_mem_Icc_origSRD`, `oneDimFig1_origSRD_undershoots`, `oneDimFig1_origSRD_cfl03_monotone`, `oneDimFig1_monotoneWeights_cfl09_tvd` |
| Sec. 3 Conservation & Sec. 4 Weights, Eq. (3.1)–(3.3), (4.1)–(4.2) | `StateRedistribution.lean`, `OneDimModel.lean` | `sum_smul_stateRedistribute_neighborhoodAvg`, `thresholdRedistWeight`, `sum_thresholdRedistWeight_eq_one`, `premergeState`, `premerge_erratum_counterexample` |
| Sec. 4.1 Property 1 & Property 2, Eq. (4.3)–(4.4), App. A.2.2 | `PlanarNormalMerging.lean` | `upwindStep2D_mem_Icc`, `unmergedOne_neighborhoodAvg_one_mem_Icc`, `unmergedLargeZero_mem_Icc`, `unmergedLargeZero_sharpness_lt_half` |
| Sec. 4.1 Property 3 (`N ≤ 2`), App. A.1–A.2.1 | `PlanarNormalMerging.lean` | `srd_general_update_eq`, `cfg1_threshold_mem_Icc`, `cfg2_threshold_mem_Icc`, `cfg2_origSRD_mem_Icc_of_le_094`, `cfg2_origSRD_cfl_095_neg`, `cfg2_origSRD_cfl_1_footnote_neg` |
| Sec. 4.1 Property 4 (`2×2` central, Eq. (4.6), `SM2.1`) | `CentralMerging.lean` | `central2x2W_eq_thresholdRedistWeight`, `central2x2ZeroCoeff_nonneg`, `central2x2_threshold_mem_Icc`, `central2x2_threshold_conservation`, `erratum3_2x2_weights_counterexample` |
| Sec. 4.1 Property 5 (`3×3` central, `SM2.2`) | `CentralMerging.lean` | `central3x3_Q9_coeff_eq`, `central3x3_no_symmetric_monotone_weights`, `central3x3_nonsymmetric_neg_of_pos`, `central3x3_threshold_neg_witness` |
| Sec. 4.1 Property 3 (`N = 3`, `SM3` Property 6) | `MultiOverlapMerging.lean` | `overlap3_threshold_quadCoeff_pos`, `overlap3_threshold_mem_Icc`, `overlap3_threshold_cfl_093_neg`, `overlap3_origSRD_quadCoeff_pos`, `overlap3_origSRD_mem_Icc`, `overlap3_origSRD_cfl_072_neg` |
| Sec. 4.1 Property 6 & `SM1` (1D TVD) | `OneDimTVD.lean` | `discreteTotalVariation_mergeLeftPremergeQ_le`, `discreteTotalVariation_mergeLeftQStep_le`, `discreteTotalVariation_stateRedistribute_mergeLeft_le`, `mergeLeftUSeq_tvd`, `mergeLeftUSeq_unitStep_monotone_tvd`, `oneDim_noPremerge_not_tvd` |
| Sec. 4.2 SSP-RK2 & Limiters, Eq. (4.7)–(4.9) | `OneDimModel.lean` | `heunStep_eq_shuOsherStages_two`, `heunStep_convex_le`, `heunStep_tvd`, `mergeLeft_centroid_diff_zero_neg_one`, `mergeLeft_centroid_diff_ge_half`, `neighborhoodSlopeL2_abs_le`, `neighborhoodSlopeL1_unbounded_backward_quotient` |
| App. B GKS Stability, Eq. (B.1)–(B.5) | `UnitDiskStability.lean`, `GKSStability.lean` | `isSchurStable_fin_two_iff`, `forall_eigenvalue_norm_lt_one_iff_fin_two`, `gksMatrix_isSchurStable`, `gksStability_leftMerge`, `no_unstable_leftMergeMode`, `erratum_4a_sign_ne`, `erratum_4b_counterexample` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `PaperLib/NumericalAnalysis/FiniteVolume/StateRedistribution.lean` | 929 |
| `PaperLib/Analysis/Complex/UnitDiskStability.lean` | 1,311 |
| `Papers/arxiv-2308.16332.lean` | 106 |
| `Papers/arxiv-2308.16332/OneDimModel.lean` | 1,329 |
| `Papers/arxiv-2308.16332/OneDimTVD.lean` | 992 |
| `Papers/arxiv-2308.16332/PlanarNormalMerging.lean` | 1,322 |
| `Papers/arxiv-2308.16332/CentralMerging.lean` | 982 |
| `Papers/arxiv-2308.16332/MultiOverlapMerging.lean` | 657 |
| `Papers/arxiv-2308.16332/GKSStability.lean` | 925 |
| **Total** | **8,553** |
