# Formalization of *Interferometric lensless imaging: rank-one projections of image frequencies with speckle illuminations* (`arXiv:2306.12698v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Interferometric lensless imaging: rank-one projections of image frequencies with speckle illuminations*
- **Author(s)**: Olivier Leblanc, Mathias Hofer, Siddharth Sivankutty, Hervé Rigneault, Laurent Jacques
- **Copyright**: Copyright © 2023 Olivier Leblanc, Mathias Hofer, Siddharth Sivankutty, Hervé Rigneault, Laurent Jacques (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.12698 (`arXiv:2306.12698v3`); DOI: https://doi.org/10.1109/TCI.2024.3359178; IEEE Transactions on Computational Imaging, vol. 10, pp. 208-222, 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, working assumptions, sensing equivalences, deterministic recovery theorems, probabilistic concentration inequalities, covering-net bounds, combined instance-optimal $\mathrm{BPDN}_{\ell_1}$ recovery guarantees, and concrete joint non-vacuity witnesses in `arXiv:2306.12698v3` are formalized inside `namespace Papers.arxiv_2306_12698` and proved purely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero conditional conjecture hypotheses.

- **Experimental and numerical sections**: Section IV-E's Monte Carlo phase-transition experiments (1-D synthetic trials and empirical SNR contours) and Section V-C's optical laboratory setup and 1951 USAF target reconstructions are empirical evaluations rather than mathematical theorems; the formal mathematical models underlying those sections—constrained Lasso (`IsConstrainedLassoSolution`), generalized speckle calibration (`genIleOp`, `discreteGenIleOp`, `estVignetting`), and the non-negative TV-regularized estimator (`tvNorm2D`, `IsNonnegTVSolution`)—are formalized together with exact equivalence and zero-observation theorems, while empirical SNR plots and laboratory measurements remain outside formal theorem scope.
- **Compiled source discrepancies**: Seven mathematical discrepancies in `arXiv:2306.12698v3` (8-step PSI fringe sign, $Q = 2$ trace division in Appendix A Proposition 3, Paley–Wiener incompatibility of simultaneous compact support and strict bandlimitedness in Assumptions A.1–A.2, missing $\|I\|_F$ factor in Appendix C Lemma 5, non-negative codomain $\mathbb{R}^M_+$ written for zero-sum $\boldsymbol{\mathcal{B}}$, missing $\mathbb{E}[\alpha^2] = 0$ in Assumption A.6, and the negative lower factor at $\lambda = 1/4$ in Appendix C's proof of Proposition 2) are documented with compiling genuine-carrier counterexamples and repaired theorems in [Formalization Notes](#formalization-notes).

## Module Architecture

Package modules under [`Papers/arxiv_2306_12698/`](Papers/arxiv_2306_12698/) (root leaf module: [`RecoveryGuarantees.lean`](Papers/arxiv_2306_12698/RecoveryGuarantees.lean)):

| Module | Paper Coverage | Key Declarations |
| :--- | :--- | :--- |
| [`SensingModel.lean`](Papers/arxiv_2306_12698/SensingModel.lean) | Sec. II-A/B/C, Sec. III, Sec. IV-C, Sec. V-B PSI, App. A Prop. 3 | `interferometricMatrix`, `sropOp`, `centeredSropOp`, `psiDft7_div_eight_r₀`, `phaseCalibratedField`, `posSemidef_interferometricMatrix`, `exists_nyquist_sketch_reconstruction` |
| [`DiscretizationAndBPDN.lean`](Papers/arxiv_2306_12698/DiscretizationAndBPDN.lean) | Sec. IV-A/B, Sec. IV-D Prop. 1, Sec. IV-E Lasso, App. B | `IsBoundedFOV`, `IsBandlimitedImage`, `dftMatrix2D`, `shapingOp`, `HasVisibilityRIP`, `not_hasVisibilityRIP_of_dc_col`, `HasRIPL2L1`, `IsBPDNL1Solution`, `vecL2Norm_sub_le_of_isBPDNL1Solution_reloaded`, `IsConstrainedLassoSolution.eq_of_isSparseVec` |
| [`SROPConcentrationAndRIP.lean`](Papers/arxiv_2306_12698/SROPConcentrationAndRIP.lean) | Sec. IV-A A.6, Sec. IV-C noise variance, App. C Lemma 4 & Hanson–Wright | `integral_sq_centerVec_eq`, `IsSROPSketchDist`, `IsUnitModulusSketchDist`, `psi2ENorm`, `integral_sropAdjoint_sropOp_eq`, `hasTwoSidedSubGammaMGF_sropOp_of_isHollow` |
| [`FourierInterpolation.lean`](Papers/arxiv_2306_12698/FourierInterpolation.lean) | Sec. IV-A/B, 2-D Paley–Wiener & trig interpolation, 2-D RIP witnesses | `HasOnGridDistinctVisibilities`, `realFourierTransform2D_eq_zero_of_isBoundedFOV_of_isBandlimitedImage`, `trigInterp2D`, `interferometricMatrix_trigInterp2D_eq_discreteInterferoMatrix`, `planarThreeCorePos`, `exists_conjSymm_hasVisibilityRIP_dftMatrix2D` |
| [`SROPTailBounds.lean`](Papers/arxiv_2306_12698/SROPTailBounds.lean) | Sec. V-A SLM model, App. C Lemmas 5–7 | `cAlpha`, `psi1ENorm_sropOp_le`, `sropOp_vecL1Norm_in_expectation`, `measureReal_sropOp_l1_notMem_lt`, `measureReal_centeredSropOp_l1_notMem_lt`, `slmSketch`, `isUnitModulusSketchDist_slmSketch` |
| [`ILESensingAndConcentration.lean`](Papers/arxiv_2306_12698/ILESensingAndConcentration.lean) | Sec. IV-D `ileOp`, Sec. V-B/C generalized ILE & TV, App. C Cor. 1 | `ileOp`, `debiasedILESensingObs`, `centerVec_sropNoisyObs_trigInterp2D_eq`, `genIleOp`, `discreteGenIleOp`, `tvNorm2D`, `IsNonnegTVSolution`, `measureReal_ileOp_l1_notMem_lt`, `rademacherSketch`, `exists_rademacher_ileOp_eq_zero_of_isSparseVec` |
| [`ILENetAndRIPL2L1.lean`](Papers/arxiv_2306_12698/ILENetAndRIPL2L1.lean) | Sec. IV-D Prop. 2, App. C Baraniuk net | `exists_unitSphere_net_card_le`, `exists_sparse_unitSphere_net_card_le`, `sparse_cone_l1_bounds_of_net`, `ileRipLowerFactor`, `ileRipUpperFactor`, `measureReal_hasRIPL2L1_ileOp_gt`, `measureReal_hasRIPL2L1_ileOp_gt_one` |
| [`RecoveryGuarantees.lean`](Papers/arxiv_2306_12698/RecoveryGuarantees.lean) | Sec. IV-D combined `BPDN` recovery & joint non-vacuity | `ile_combined_bpdn_recovery`, `measureReal_ile_bpdn_recovery_gt`, `exists_planarThreeCore_joint_ile_rip_and_recovery`, `exists_combined_bpdn_joint_nonvacuity` |

## Verification

Verified under standard Lean axioms (`lake exe axioms --module Papers.arxiv_2306_12698.RecoveryGuarantees`) with scoped `lake build` and `lake exe module-system` across all eight modules under `Papers.arxiv_2306_12698.*`.

## Formalization Notes

The items below document mathematical discrepancies identified when formalizing `paper.tex` (`arXiv:2306.12698v3`) under the paper's stated assumptions. For each item, a compiling counterexample on genuine mathematical carriers is proved alongside the repaired statement under standard Lean axioms.

### 1. Eight-Step Phase-Shifting Interferometry (PSI) Fringe Formula (`paper.tex:835-837`, Section V-B)

- **Source statement**: With core fields $r_q(\boldsymbol{x}) e^{\mathrm{i}\varphi_q(\boldsymbol{x})}$, relative phase $\varphi_{q0} := \varphi_q - \varphi_0$, and reference phase step $\phi_k = 2\pi k / 8$, the paper writes
  $$I_{q0}(\boldsymbol{x}; \phi_k) = \lvert r_0(\boldsymbol{x}) e^{\mathrm{i}(\varphi_0(\boldsymbol{x}) + \phi_k)} + r_q(\boldsymbol{x}) e^{\mathrm{i}\varphi_q(\boldsymbol{x})} \rvert^2 = I_q^{\mathrm{s}}(\boldsymbol{x}) + I_q^{\mathrm{i}}(\boldsymbol{x}) \cos(\varphi_{q0}(\boldsymbol{x}) + \phi_k)$$
  (and also omits grouping parentheses around $\varphi_0(\boldsymbol{x}) + \phi_k$ in the exponent at `paper.tex:835`).
- **Discrepancy and counterexample**: Expanding the squared modulus gives the difference $\varphi_q - (\varphi_0 + \phi_k) = \varphi_{q0} - \phi_k$ inside the cosine, not $\varphi_{q0} + \phi_k$. Indeed, at $r_0 = r_q = 1$, $\varphi_0 = 0$, and $\varphi_q = \phi = \pi/2$, the left-hand side equals $4$ whereas $I_q^{\mathrm{s}} + I_q^{\mathrm{i}}\cos(\varphi_{q0} + \phi) = 0$.
- **Lean witness and repair** (`Papers/arxiv_2306_12698/SensingModel.lean`):
  - Counterexample: `exists_psiFringeIntensity_ne_plus_cos`
  - Repair: `psiFringeIntensity_eq_cos` ($\cos(\varphi_{q0} - \phi)$) and `psiDft7_psiFringeIntensity` / `psiDft7_div_eight_r₀` (which depend on the minus sign so the 7th 8-point DFT coefficient recovers $e^{+\mathrm{i}\varphi_{q0}}$ rather than its conjugate).

### 2. $Q = 2$ Trace Division and Index Typo in Nyquist Reconstruction (`paper.tex:911-929`, Appendix A Proposition 3)

- **Source statement**: The proof of Proposition 3 takes pairwise sketches over $\{ \boldsymbol{\alpha}_\gamma(q, r) : 1 < q < r \le Q \}$ and the beamformed sketch $\boldsymbol{1}$, writes $\Re\{H\} = \boldsymbol{1}^\top \boldsymbol{\mathcal{I}}\boldsymbol{1} + (Q - 2)\mathrm{tr}\,\boldsymbol{\mathcal{I}}$, and concludes that $\boldsymbol{1}$ recovers $\mathrm{tr}\,\boldsymbol{\mathcal{I}}$ for general $Q$.
- **Discrepancy and counterexample**: Two issues occur in the proof: (i) $1 < q < r \le Q$ omits the index $q = 1$ (needed to reach $Q(Q - 1)$ pairwise sketches), and (ii) the coefficient $Q - 2$ vanishes at $Q = 2$. At $Q = 2$, $\boldsymbol{\alpha}_1(0, 1) = \boldsymbol{e}_0 + \boldsymbol{e}_1 = \boldsymbol{1}$ coincides with the beamformed sketch, so the proposed sketches cannot separate the $2 \times 2$ identity matrix $I_1 = \boldsymbol{I}_2$ from the off-diagonal Hermitian matrix $I_2 = \begin{pmatrix} 0 & 1+\mathrm{i} \\ 1-\mathrm{i} & 0 \end{pmatrix}$ despite identical constant diagonals and distinct traces.
- **Lean witness and repair** (`Papers/arxiv_2306_12698/SensingModel.lean`):
  - Counterexample: `exists_nyquist_beamformed_collision_fin2`
  - Repair: `nyquistSketchFamily`, `nyquistReconstruct_sropOp`, and `exists_nyquist_sketch_reconstruction` (using $\boldsymbol{e}_0$ as the auxiliary sketch for $Q = 2$ and $\boldsymbol{1}$ for $Q \ge 3$, establishing Proposition 3 for all $Q \ge 1$).

### 3. Simultaneous Compact Support and Strict Bandlimitedness (`paper.tex:580-591, 753, 1105`, Assumptions A.1–A.2)

- **Source statement**: Assumption A.1 asserts $\mathrm{supp}(f^\circ) \subseteq \mathcal{D}_L = [-L/2, L/2]^2$, while Assumption A.2 asserts $\mathcal{F}[f^\circ]\,(\boldsymbol{\chi}) = 0$ for all $\boldsymbol{\chi}$ with $\|\boldsymbol{\chi}\|_\infty \ge N_1 / (2L)$. Proposition 2 and Corollary 1 simultaneously assume A.1–A.6.
- **Discrepancy and counterexample**: By the 2-D Paley–Wiener / analytic-continuation argument, any bounded measurable function $f^\circ$ supported in $[-L/2, L/2]^2$ has an entire Fourier transform in each coordinate, so vanishing outside $\|\boldsymbol{\chi}\|_\infty < N_1/(2L)$ forces $\mathcal{F}[f^\circ] \equiv 0$ everywhere. Thus no nontrivial bounded measurable vignetted image satisfies both assumptions literally at the same time (e.g., a continuous non-negative tent window with $f \equiv 1$ satisfies `IsBoundedFOV` and $f^\circ(\boldsymbol{0}) = 1 > 0$ yet violates `IsBandlimitedImage` for every $N_1$).
- **Lean witness and repair** (`Papers/arxiv_2306_12698/FourierInterpolation.lean`):
  - Theorem & counterexample: `realFourierTransform2D_eq_zero_of_isBoundedFOV_of_isBandlimitedImage`, `interferometricMatrix_eq_zero_of_isBoundedFOV_of_isBandlimitedImage`, and `exists_boundedFOV_pos_not_isBandlimitedImage`
  - Repair: for odd $N_1$, `trigInterp2D` constructs the finite-FOV truncated trigonometric polynomial interpolant for any discrete vector $\boldsymbol{f}$, preserving exact spatial grid values (`trigInterp2D_spatialGridPoint`) and realizing the continuous-to-discrete identities (`interferometricMatrix_trigInterp2D_eq_discreteInterferoMatrix`, `inv_sq_shannonScale_mul_frobNorm_sq_interferometricMatrix_trigInterp2D`) non-vacuously (odd $N_1$ avoids the even-$N_1$ boundary grid coordinate $-L/2$ where $w = 0$ and ensures every grid frequency has a conjugate partner inside $\hat{\mathcal{G}}_N$, while all discrete $\mathrm{RIP}_{\ell_2/\ell_2}$, $\mathrm{RIP}_{\ell_2/\ell_1}$, and $\mathrm{BPDN}_{\ell_1}$ recovery theorems hold for all $N_1 > 0$).

### 4. Missing Matrix Frobenius Norm Factor in Appendix C Lemma 5 (`paper.tex:1049-1055`)

- **Source statement**: Lemma 5 states that for any hollow Hermitian matrix $\boldsymbol{\mathcal{I}} \in \mathcal{H}^Q$, $\xi := \boldsymbol{\alpha}^* \boldsymbol{\mathcal{I}} \boldsymbol{\alpha}$ is sub-exponential with norm $\|\xi\|_{\psi_1} \le \kappa^2$ (without a factor $\|\boldsymbol{\mathcal{I}}\|_F$).
- **Discrepancy and counterexample**: While the proof of Lemma 6 at `paper.tex:1070` restores normalization by restricting to $\|\boldsymbol{\mathcal{I}}\|_F = 1$, Lemma 5 as stated lacks homogeneity: for the 4-phase unit-modulus SLM sketch ($\kappa = 1$) and $Q = 2$, taking a hollow Hermitian matrix with off-diagonal entry $2$ makes $\|\xi\|_{\psi_1} > 1^2$.
- **Lean witness and repair** (`Papers/arxiv_2306_12698/SROPTailBounds.lean`):
  - Counterexample: `exists_psi1ENorm_sropOp_gt_kappa_sq`
  - Repair: `psi1ENorm_sropOp_le` proves the homogeneous bound $\|\boldsymbol{\alpha}^*\boldsymbol{I}\boldsymbol{\alpha}\|_{\psi_1} \le C(\kappa)\|\boldsymbol{I}\|_F$ (with `psi1SropConst`).

### 5. Codomain Sign of the Centered ILE Operator $\boldsymbol{\mathcal{B}}$ (`paper.tex:719, 1101`)

- **Source statement**: Equations at `paper.tex:719` and `paper.tex:1101` write $\boldsymbol{\mathcal{B}} : \boldsymbol{v} \in \mathbb{R}^N \mapsto \varpi\,\boldsymbol{\mathcal{A}}^{\mathrm{c}}(\mathcal{T}(\boldsymbol{F}\boldsymbol{v})) \in \mathbb{R}^M_+$.
- **Discrepancy and counterexample**: Because $\boldsymbol{\mathcal{A}}^{\mathrm{c}}$ subtracts the empirical measurement average across the $M$ sketches, every vector $\boldsymbol{\mathcal{B}}(\boldsymbol{v})$ has zero coordinate sum $\sum_{m=1}^M \boldsymbol{\mathcal{B}}(\boldsymbol{v})_m = 0$. Consequently, whenever $\boldsymbol{\mathcal{B}}(\boldsymbol{v}) \ne \boldsymbol{0}$, at least one coordinate is strictly negative. On the planar 3-core arrangement (`planarThreeCorePos`, $Q = 3, N_1 = 3, M = 2$), a non-negative 1-sparse discrete image $\boldsymbol{v} = \boldsymbol{e}_{(0,0)}$ already yields a strictly negative entry of $\boldsymbol{\mathcal{B}}(\boldsymbol{v})$.
- **Lean witness and repair** (`Papers/arxiv_2306_12698/ILESensingAndConcentration.lean`):
  - Counterexamples: `sum_ileOp_eq_zero`, `exists_ileOp_neg_entry`, and `exists_planarThreeCore_ileOp_neg_entry`
  - Repair: `ileOp` maps `(ι → ℝ) →ₗ[ℝ] (Fin M → ℝ)` (codomain $\mathbb{R}^M$).

### 6. Missing Pseudo-Variance Condition $\mathbb{E}[\alpha^2] = 0$ in Assumption A.6 (`paper.tex:654-657`)

- **Source statement**: Assumption A.6 specifies only that the sketching components are i.i.d. copies of a complex random variable $\alpha \in \mathbb{C}$ satisfying $\mathbb{E}[\alpha] = 0$ and $|\alpha| = 1$, whereas Lemma 4 (`paper.tex:1020, 1044`) requires $\mathbb{E}[\alpha^2] = 0$ and Proposition 2 (`paper.tex:753`) cites Assumption A.6 without restating $\mathbb{E}[\alpha^2] = 0$.
- **Discrepancy and counterexample**: Real Rademacher sketching variables $\alpha_{mq} \in \{\pm 1\}$ satisfy all literally stated conditions of Assumption A.6 ($\mathbb{E}[\alpha] = 0$, $|\alpha| = 1$, $\|\alpha\|_{\psi_2} = 1$, i.i.d.) together with `HasVisibilityRIP (dftMatrix2D 3) V₀ 2 (1/2)` on `planarThreeCorePos`. However, $\mathbb{E}[\alpha^2] = 1 \ne 0$, and because $\alpha_{mq} \in \mathbb{R}$, any real antisymmetric 2-sparse image $v_0 = \boldsymbol{e}_{(1,0)} - \boldsymbol{e}_{(2,0)}$ has purely imaginary discrete Fourier samples and is annihilated identically across every realization $\omega$, causing $\mathrm{RIP}_{\ell_2/\ell_1}$ at $K_0 = 2$ to fail with probability $1$.
- **Lean witness and repair** (`Papers/arxiv_2306_12698/ILESensingAndConcentration.lean`, `Papers/arxiv_2306_12698/SROPConcentrationAndRIP.lean`):
  - Counterexample: `exists_rademacher_ileOp_eq_zero_of_isSparseVec`
  - Repair: `IsSROPSketchDist` / `IsUnitModulusSketchDist` explicitly include `sq_mean_zero` ($\mathbb{E}[\alpha^2] = 0$).

### 7. Covering-Net Lower-Bound Factor and Choice of $\lambda = 1/4$ in Proof of Proposition 2 (`paper.tex:1161-1165`, Appendix C)

- **Source statement**: In the covering-net extension at the end of Appendix C, subtracting the geometric remainder bound $2 \frac{\lambda}{1 - \lambda} S$ from $\frac{c_\alpha}{2\sqrt{2}} S$ (where $S = \varpi\sqrt{|\mathcal{V}_0|/N}$) is factored as $\frac{c_\alpha}{2\sqrt{2}} \frac{1 - 2\lambda}{1 - \lambda} S$, and $\lambda = 1/4$ is chosen to obtain $\frac{c_\alpha}{3\sqrt{2}} S$.
- **Discrepancy and counterexample**: The upper-bound error term $2\frac{\lambda}{1-\lambda} S$ lacks a factor of $c_\alpha / (2\sqrt{2})$, so the actual lower factor obtained from subtracting it is $\frac{c_\alpha}{2\sqrt{2}} - \frac{2\lambda}{1 - \lambda}$. At $\lambda = 1/4$, since $c_\alpha < 1$, this factor equals $\frac{c_\alpha}{2\sqrt{2}} - \frac{2}{3} < \frac{1}{2} - \frac{2}{3} < 0$ for every admissible $\kappa \ge 1$.
- **Lean witness and repair** (`Papers/arxiv_2306_12698/ILENetAndRIPL2L1.lean`):
  - Counterexample: `ile_quarter_net_lower_factor_neg`
  - Repair: choosing the distribution-dependent covering radius $\lambda_\kappa = c_\alpha(\kappa) / (30\sqrt{2})$ in `measureReal_not_hasRIPL2L1_ileOp_explicit_lt` restores positivity (`cAlpha_div_three_sqrt_two_lt_ileRipLowerFactor`) and establishes Proposition 2 (`measureReal_hasRIPL2L1_ileOp_gt`) verbatim.
