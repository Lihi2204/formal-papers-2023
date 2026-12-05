# Studying Hopfield Models via Fully Lifted Random Duality Theory (`arXiv:2312.00071v1`)

## Source & Attribution

- **Title**: *Studying Hopfield models via fully lifted random duality theory*
- **Author(s)**: Mihailo Stojnic
- **Copyright**: Copyright © 2023 Mihailo Stojnic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.00071 (`arXiv:2312.00071v1`); arXiv math.PR (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All Lean 4 declarations in `Papers/arxiv-2312.00071/` reside strictly inside `namespace Papers.«arxiv-2312.00071»` and compile cleanly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), without custom axioms or external axiomatized megatheorems.

- **Conditional hypotheses for external RDT preprints**: Following the paper's citations to Stojnic (*Fully lifted random duality theory*, 2023; *Bilinearly indexed random processes — stationarization of fully lifted interpolation*, 2023; *Lifting/lowering Hopfield models ground state energies*, 2013), the general lifting-depth theorems (`thm1_sflRdt`, `cor1_unit_norm`, `thm_prac1_pos`, `thm_prac2_pos`, `neg_thm_prac1`, `neg_thm_prac2`) take explicit hypothesis parameters from `PaperLib.Probability.SpinGlassConformalKPZ.LiftedRandomDuality`:
  - `SflRdtCompleteHypothesis` (`CompleteSflRdtFrame`), and
  - `SflRdtModuloCHypothesis` (`ModuloMSflRdtFrame`).
- **Results proved directly without external RDT hypothesis parameters** (under standard Lean axioms):
  - Full finite-$n$ Hopfield Hamiltonians, sphere variational identity, $\beta \to \infty$ ground-state limits, non-asymptotic Gordon upper/lower bounds, and non-asymptotic `1`-RSB upper/lower bounds over the binary hypercube `{-1/√n, 1/√n}^n`;
  - Exact coordinate decoupling of the binary observable `sflD0Bin`, finite-$n$ binary/spherical dual splitting (`sflRdtDual_hopfield_eq`), $n \to \infty$ dual convergence along parameter sequences (`tendsto_sflRdtDual_hopfield`, `tendsto_sflRdtDual_hopfield_of_tendsto`, combining `tendsto_phiBin_of_tendsto` with the imported `PaperLib` spherical Parisi saddle convergence `ProbabilityTheory.tendsto_sflRdtSphPhi_of_tendsto` in `PaperLib/Probability/SpinGlassConformalKPZ/SphericalParisiSaddle.lean`), exact $r = 1$ ($d = 0$) evaluations and stationarity (`neg_barPsiRd_d_zero_eq`, `r1_pos_stationary_gammaSq`, `r1_neg_stationary_gammaSq`, using the imported `PaperLib` results `ProbabilityTheory.tendsto_sflRdtSphPhi_d_zero` and `ProbabilityTheory.sflRdtSphQuad_d_zero_stationary` in `PaperLib/Probability/SpinGlassConformalKPZ/LiftedRandomDuality.lean`), and singleton unit-shell inhabitation (`cor1_singleton_nonvacuity`);
  - Exact `q_k` and `c_k` partial derivatives (`hasDerivAt_barPsiRd_q`, `hasDerivAt_barPsiRd_c`) via 1D Gaussian heat-equation calculus and piecewise integration by parts, closed-form $\Theta_k$ variance recurrence, explicit $r = 1, 2, 3, 4$ and general-$r$ evaluations for both positive ($s = +1$) and negative ($s = -1$) models, partial-vs-full boundary stationarity at $p_r = q_r = 0$, rigorous bounds on the $r = 1$ closed-form values ($1.7979$, $0.2021$, $0.9354$, $1.0729$), and multi-point $d = 1$ IVT non-vacuity witnesses (`thm_prac2_pos_multipoint_nonvacuity`, `neg_thm_prac2_multipoint_nonvacuity`) plus fixed-$d = 0$ modulo-$m$ refutations (`hopfieldSqGroundEnergyN_neg_refutes_fixed_d0_moduloC`);
  - Discrete finite-system Gibbs/overlap definitions (`eq:thm3eq2`–`eq:thm3eq5`), decoupled single-coordinate $\Phi^{(bin)} / \Phi^{(sph)}$ operators, the exact Gaussian tilt theorem proving equivalence between the repaired spherical overlap recursion `ovlpQFormula` and $\partial \bar{\psi}_{rd} / \partial p_{j+1} = 0$, the `q`-stationarity equivalence with `ovlpPFormula`, `(bin, sph)` factorization (`discreteOverlapX_eq_bin`, `discreteOverlapY_eq_sph`), finite-$\beta$ hypercube convergence to `ovlpPFormula`, and finite-$m$ spherical Lagrange convergence to `ovlpQFormula`;
  - Compiling genuine-carrier counterexamples and repairs for the five compiled source discrepancies documented in [Formalization Notes](#formalization-notes).
- **Numerical tables**: Floating-point root-finding approximations for lifting levels $r \geq 2$ in Tables 1–3 (`hopflrdt.tex:1337–1406, 1940–2074`) involve non-elementary Gaussian integrals and are not approximated numerically; all exact algebraic equations, closed-form derivatives, structural collapse theorems, and $r = 1$ closed-form bounds are proved formally.

## Module Inventory

| Module | Paper Section(s) | Key Contents |
| :--- | :--- | :--- |
| [Papers/arxiv-2312.00071.lean](Papers/arxiv_2312_00071/) | All | Root export module for `Papers.«arxiv-2312.00071»` |
| [HopfieldModel.lean](Papers/arxiv_2312_00071/HopfieldModel.lean) | Section 1 (`sec:back`) | Binary hypercube, `Gᵀ * G` Hamiltonian, sphere duality, $\beta \to \infty$ limit, finite-$n$ Gordon/`1`-RSB bounds, Erratum #1 |
| [SflRdtFrame.lean](Papers/arxiv_2312_00071/SflRdtFrame.lean) | Section 2 (`sec:randlincons`) | Bilinearly indexed sfl RDT setup, Theorem 1, Corollary 1, `hopfieldSqGroundEnergyN_eq_neg_primal` |
| [AlgebraicDecoupling.lean](Papers/arxiv_2312_00071/AlgebraicDecoupling.lean) | Section 3 (`sec:prac`) | `sflD0Bin` decoupling, quadratic `sflD0Sph` bounds, product-space `parisiCascadeSeq`, `phiBin`, `phiSph`, `barPsiRd`, sign reflection |
| [CascadeContinuity.lean](Papers/arxiv_2312_00071/CascadeContinuity.lean) | Section 3 (`sec:prac`) | Binary cascade integrability, exact $n$-cancellation, `sflRdtDual_hopfield_eq`, $r = 1$ `c₂ → 0⁺` collapse to `√(2/π)` |
| [DualConvergence.lean](Papers/arxiv_2312_00071/DualConvergence.lean) | Section 3 (`sec:prac`) | Convergent-parameter `phiBin` and `sflRdtDual` limits (`tendsto_sflRdtDual_hopfield_of_tendsto` via `ProbabilityTheory.tendsto_sflRdtSphPhi_of_tendsto`), `thetaSeq`, `barPsiRdTheta`, `γ_{sq}` and `p_k` partial derivatives |
| [BinaryCascadeOperators.lean](Papers/arxiv_2312_00071/BinaryCascadeOperators.lean) | Sections 3.1.1–3.1.3 | Single-coordinate binary operators `barXOpt`, `zetaBinSeq`, `phiOpBin`, `ovlpPKernel`, `ovlpPFormula`, `wBinSeq`, Gibbs weights |
| [BinaryOverlapBounds.lean](Papers/arxiv_2312_00071/BinaryOverlapBounds.lean) | Sections 3.1.1, 3.1.3 | Parity symmetry, `tanh` lower bound, strict positivity, and asymptotic bounds for `r = 1` (`d = 1`) binary overlaps |
| [GaussianHeatConvolution.lean](Papers/arxiv_2312_00071/GaussianHeatConvolution.lean) | Section 3 (`sec:prac`) | 1D Gaussian heat-equation calculus and two-sided piecewise IBP for `1`-Lipschitz potentials |
| [BinaryHeatBridge.lean](Papers/arxiv_2312_00071/BinaryHeatBridge.lean) | Section 3 (`sec:prac`) | Gaussian heat bridge for `wBinSeq`, spatial differentiability `hasDerivAt_wBinSeq_h`, and two-step `q` derivatives |
| [DualQDerivatives.lean](Papers/arxiv_2312_00071/DualQDerivatives.lean) | Sections 3.1.1–3.2 | Exact `q_k` partial derivatives `barPsiRdQDeriv`, `hasDerivAt_barPsiRd_q`, `hasDerivWithinAt_barPsiRd_q` |
| [DualDerivatives.lean](Papers/arxiv_2312_00071/DualDerivatives.lean) | Sections 3.1.1–3.2 | Exact `c_k` partial derivatives `barPsiRdCDeriv`, `hasDerivAt_barPsiRd_c` |
| [PositiveHopfield.lean](Papers/arxiv_2312_00071/PositiveHopfield.lean) | Sections 3.1.1, 3.1.3 | Positive ($s = +1$) Theorem 2, $r = 1..3$ & general-$r$ formulas, $r = 1$ bounds, modulo-$m$ Theorem 3, IVT non-vacuity |
| [PositiveHopfieldOverlaps.lean](Papers/arxiv_2312_00071/PositiveHopfieldOverlaps.lean) | Section 3.1.2 (`sec:helprel`) | Discrete overlaps, $\Phi^{(sph)}$, $r = 3$ overlaps, exact Gaussian tilt theorem (`ovlpQFormula_eq_thetaSeq`), Erratum #2 |
| [PositiveHopfieldOverlapBridge.lean](Papers/arxiv_2312_00071/PositiveHopfieldOverlapBridge.lean) | Section 3.1.2 (`sec:helprel`) | `q`-stationarity equivalence (`ovlpPFormula`) and `(bin, sph)` factorization (`discreteOverlapX_eq_bin`, `discreteOverlapY_eq_sph`) |
| [DiscreteCascadeProduct.lean](Papers/arxiv_2312_00071/DiscreteCascadeProduct.lean) | Section 3.1.2 (`sec:helprel`) | `Measure.pi` cascade factorizations (`discreteZetaSeq_pi_prod`, `discretePhiOpIter_pi_single`) and `discreteZSph_integrable` |
| [PositiveHopfieldBinaryBridge.lean](Papers/arxiv_2312_00071/PositiveHopfieldBinaryBridge.lean) | Section 3.1.2 (`sec:helprel`) | Finite-$\beta$ hypercube overlap factorization and $\bar{\beta} \to \infty$ convergence to `ovlpPFormula` |
| [PositiveHopfieldSphericalBridge.lean](Papers/arxiv_2312_00071/PositiveHopfieldSphericalBridge.lean) | Section 3.1.2 (`sec:helprel`) | Finite-$m$ spherical Lagrange overlap identity `sphQuadOverlapY_eq_ovlpQFormula` and $n \to \infty$ convergence to `ovlpQFormula` |
| [NegativeHopfield.lean](Papers/arxiv_2312_00071/NegativeHopfield.lean) | Section 3.2 (`sec:neg`) | Negative ($s = -1$) Theorem, $r = 1..4$ & general-$r$ formulas, partial/full boundary collapse, overlap sign symmetry |
| [NegativeHopfieldModulo.lean](Papers/arxiv_2312_00071/NegativeHopfieldModulo.lean) | Section 3.2 (`sec:neg`) | Modulo-$m$ negative Hopfield theorem `neg_thm_prac2`, fixed-$d = 0$ refutations, `d = 1` IVT non-vacuity, Errata #3–#5 |

## Reusable `PaperLib` Foundations Imported

- `PaperLib.Analysis.GibbsMeasuresAs.LogSumExp` — log-sum-exp partition bounds for $\beta \to \infty$ limits.
- `PaperLib.Probability.RandomMatrix.GordonComparisonExt`, `GordonMinMax` — finite-dimensional Gaussian matrix comparison bounds.
- `PaperLib.Probability.SpinGlassConformalKPZ.GaussianExpComparison`, `GaussianParisiCascade`, `HopfieldGaussianBounds`, `LiftedRandomDuality`, `ParisiGibbsGaussian`, `SphericalParisiSaddle` — finite-$n$ `1`-RSB Hopfield bounds, nested Parisi cascades, quadratic Gaussian Parisi evaluations, sfl RDT functional/hypothesis definitions plus `d = 0` (`r = 1`) spherical Parisi convergence and stationarity (`ProbabilityTheory.tendsto_sflRdtSphPhi_d_zero`, `ProbabilityTheory.sflRdtSphQuad_d_zero_stationary`), Parisi Gibbs tilted moments, and general-`d` spherical Parisi saddle convergence (`ProbabilityTheory.tendsto_sflRdtSphPhi_of_tendsto`).
- `PaperLib.Probability.StatisticalMechanics.IsingModel` — binary spin conventions.

## Verification

Built and checked against Lean `v4.36.0` via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.«arxiv-2312.00071»'
lake exe axioms --module 'Papers.«arxiv-2312.00071»'
```

## Formalization Notes

All discrepancies below refer strictly to the compiled text of `hopflrdt.tex` (`arXiv:2312.00071v1`, before `\end{document}` at line 2198). Each entry pairs the source location with a compiling counterexample on genuine mathematical carriers inside `Papers/arxiv-2312.00071/` and the corresponding repaired statement used in the formalization.

### 1. Index contraction in the Hopfield interaction matrix (`eq:hamAij`, `hopflrdt.tex:903`)

- **Source statement**: Display `eq:hamAij` writes
  $$A_{ij}(G) = \sum_{l=1}^{m} G_{il} G_{lj}$$
  for an $m \times n$ matrix $G$, before combining `eq:ham` ($\sum_{i \neq j}^n A_{ij} \mathbf{x}_i \mathbf{x}_j$) with `eq:a0ham1` ($\mathbf{x}^T G^T G \mathbf{x}$).
- **Discrepancy**: For a general $m \times n$ matrix $G$, `eq:hamAij` matches neither the dimensions of $G^T G$ (when $m \neq n$) nor the matrix product $G^T G$ (even when $m = n$), since $(G^T G)_{ij} = \sum_{l=1}^{m} G_{li} G_{lj}$ whereas $\sum_{l=1}^{m} G_{il} G_{lj} = (G^2)_{ij}$.
- **Repair & counterexample** (`Papers/arxiv-2312.00071/HopfieldModel.lean`): Defining `hopfieldInteraction G = Gᵀ * G` gives the exact bilinear identity `hopfieldInteraction_eq_ham` and off-diagonal decomposition `hopfieldHam_split_diag`. Meanwhile, `erratum_eq_hamAij_counterexample` constructs the $2 \times 2$ matrix $G = \begin{pmatrix}1 & 1\\ 0 & 0\end{pmatrix}$ and unit hypercube corner $x = (1/\sqrt{2}, 1/\sqrt{2}) \in \mathrm{hopfieldHypercube}\,2$, for which the literal contraction gives off-diagonal sum $1/2 \neq 1$ and full quadratic sum $1 \neq 2 = x^T G^T G x$.

### 2. Binary vs. spherical Gibbs operator in spherical replica overlaps (`eq:ovlpeq2`, `hopflrdt.tex:1590–1596`)

- **Source statement**: Display `eq:ovlpeq2` writes the spherical overlap recursion for $\hat{\mathbf{q}}_{k_1}$ ($k_1 = 2, \dots, r$) using the binary-component expectation operator $\Phi_{{\mathcal U}_k}^{(bin)}$ acting on $\bar{\mathbf{y}}_1$:
  $$\hat{\mathbf{q}}_{k_1} = \alpha \prod_{k=r}^{k_1+1} \Phi_{{\mathcal U}_k}^{(bin)} \left(\left(\prod_{k=k_1}^{2} \Phi_{{\mathcal U}_k}^{(bin)}(\bar{\mathbf{y}}_1)\right)^2\right).$$
- **Discrepancy**: Unlike `eq:thm3eq7a1`–`eq:thm3eq8a1`, `eq:ovlpeq2` uses $\Phi_{{\mathcal U}_k}^{(bin)}$ instead of the spherical Gibbs operator $\Phi_{{\mathcal U}_k}^{(sph)}$. Because the Gaussian components $\mathbf{u}^{(2,k)}$ and $\mathbf{h}^{(k)}$ of ${\mathcal U}_k$ are independent (`hopflrdt.tex:990`) and $\zeta_k^{(bin)}$ depends solely on $\mathbf{h}$, $\Phi_{{\mathcal U}_k}^{(bin)}$ integrates every inner $\mathbf{u}^{(2,k)}$ coordinate of $\bar{\mathbf{y}}_1$ to mean $0$, collapsing `eq:ovlpeq2` to $\alpha \hat{\mathbf{p}}_{k_1} / (2 \hat{\gamma}_{sq})^2$. Only replacing $\Phi_{{\mathcal U}_k}^{(bin)}$ by $\Phi_{{\mathcal U}_k}^{(sph)}$ agrees with $-\partial \bar{\psi}_{rd} / \partial \mathbf{p}_{k_1} = 0$ (`eq:prac16`).
- **Repair & counterexample** (`Papers/arxiv-2312.00071/PositiveHopfieldOverlaps.lean`): `ovlpQFormula` uses $\Phi^{(sph)}$, `ovlpQFormula_eq_thetaSeq` evaluates it in closed form, and `barPsiRdPDeriv_eq_zero_iff_ovlpQFormula` proves equivalence with `barPsiRdPDeriv = 0`. Meanwhile, `ovlpQRawPaper_eq` evaluates the literal $\Phi^{(bin)}$ expression, and `erratum_eq_ovlpeq2_counterexample` proves at the admissible parameter vector $d = 2$ ($r = 3$), $\alpha = 1$, $\gamma_{sq} = 1$, $\mathbf{p} = (1, 1/2, 1/4, 0)$, $\mathbf{q} = (1, 0, 0, 0)$, $\mathbf{c} = (1, 1, 1, 0)$, $k_1 = 3$ ($j = 1$) that `ovlpQRawPaper = 1/16` while repaired `ovlpQFormula = 4/25`.

### 3. Extra outer minus sign in the `s = ±1` dual sign reflection (`eq:negprac24`, `eq:negprac26`, `eq:negprac29`, `eq:negthmprac2eq1`; `hopflrdt.tex:1957, 1984, 2006, 2106`)

- **Source statement**: Four displays in Section 3.2 assert
  $$\bar{\psi}_{rd}(\mathbf{p}, \mathbf{q}, \mathbf{c}, \gamma_{sq}, 1, 1, -1) = -\bar{\psi}_{rd}(\mathbf{p}, \mathbf{q}, \mathbf{c}, -\gamma_{sq}, 1, 1, 1).$$
- **Discrepancy**: Comparing `eq:prac13` ($s = +1$) and `eq:negprac13` ($s = -1$), only the quadratic spherical contribution `sflRdtSphQuad` reflects $\gamma_{sq} \mapsto -\gamma_{sq}$, while the bilinear sum and binary cascade $-\varphi(D_1^{(bin)}, \mathbf{c})$ keep the exact same signs. Thus the true identity has `+` on the right-hand side:
  $$\bar{\psi}_{rd}(\mathbf{p}, \mathbf{q}, \mathbf{c}, \gamma_{sq}, 1, 1, -1) = \bar{\psi}_{rd}(\mathbf{p}, \mathbf{q}, \mathbf{c}, -\gamma_{sq}, 1, 1, 1).$$
- **Repair & counterexample** (`Papers/arxiv-2312.00071/AlgebraicDecoupling.lean`, `NegativeHopfieldModulo.lean`): `barPsiRd_sign_reflection` proves the `+` identity for all `(α, d, p, q, c, γSq)`. Conversely, `erratum_eq_negprac24_counterexample` ($d = 0, \alpha = 1, \gamma_{sq} = 1$) shows `barPsiRd = -\sqrt{2/\pi} + 5/4 > 0` while `-\barPsiRd < 0`, and `erratum_eq_negprac24_r2_counterexample` gives a $d = 1$ ($r = 2$) witness at $\alpha = 1$, $\gamma_{sq} = 3$, $\mathbf{p} = \mathbf{q} = (1, 0, 0)$, $\mathbf{c} = (1, 1, 0)$.

### 4. Signs and `γ_{sq}` argument in the negative modulo-`m` stationarity system (`eq:negthmprac2eq2`, `hopflrdt.tex:2111–2118`)

- **Source statement**: Display `eq:negthmprac2eq2` writes
  $$\frac{d\bar{\psi}_{rd}(\mathbf{p}, \mathbf{q}, \mathbf{c}, \gamma_{sq}, 1, 1, -1)}{d\mathbf{p}} = -\frac{d\bar{\psi}_{rd}(\mathbf{p}, \mathbf{q}, \mathbf{c}, -\gamma_{sq}, 1, 1, 1)}{d\mathbf{p}} = \frac{d\bar{\psi}_{rd}(\mathbf{p}, \mathbf{q}, \mathbf{c}, \gamma_{sq}, 1, 1, 1)}{d\mathbf{p}} = 0,$$
  with analogous chains for $\mathbf{q}$ and $\gamma_{sq}$.
- **Discrepancy**: Two sign issues affect this chain: (i) by the corrected sign-reflection symmetry (Item 3), differentiating with respect to $\mathbf{p}$ or $\mathbf{q}$ preserves the `+` sign (`barPsiRdPDeriv α p q c γSq (-1) j = +barPsiRdPDeriv α p q c (-γSq) 1 j`), while differentiating with respect to $\gamma_{sq}$ reverses sign by the chain rule ($\gamma_{sq} \mapsto -\gamma_{sq}$); (ii) evaluating at $+\gamma_{sq}$ vs $-\gamma_{sq}$ with $s = 1$ alters the variance denominators $\Theta_k$ and produces unequal partial derivatives.
- **Repair & counterexample** (`Papers/arxiv-2312.00071/NegativeHopfield.lean`, `NegativeHopfieldModulo.lean`): `barPsiRdPDeriv_neg_eq_pos_negGamma` (`NegativeHopfield.lean`) establishes the exact `+` equality under $\gamma_{sq} \mapsto -\gamma_{sq}$, and `erratum_eq_negthmprac2eq2_counterexample` (`NegativeHopfieldModulo.lean`) proves at $d = 1$, $\alpha = 1$, $\gamma_{sq} = 1$, $\mathbf{p} = (1, 1/2, 0)$, $\mathbf{q} = (1, 0, 0)$, $\mathbf{c} = (1, 1, 0)$ that the true derivative `1/25` disagrees with both `-1/25` and the $+\gamma_{sq}$ positive-model derivative `1/9`.

### 5. Missing outer minus sign in the negative modulo-`m` bound (`eq:negthmprac2eq3`, `hopflrdt.tex:2121–2124`)

- **Source statement**: Display `eq:negthmprac2eq3` writes
  $$-f_{sq,\mathbf{m}}^-(\infty) \leq \max_{\mathbf{c}} \bar{\psi}_{rd}(\hat{\mathbf{p}}, \hat{\mathbf{q}}, \mathbf{c}, \hat{\gamma}_{sq}, 1, 1, -1) = \min_{\mathbf{c}} \left(-\bar{\psi}_{rd}(\hat{\mathbf{p}}, \hat{\mathbf{q}}, \mathbf{c}, -\hat{\gamma}_{sq}, 1, 1, 1)\right).$$
- **Discrepancy**: Because $\bar{\psi}_{rd}(\dots, \gamma_{sq}, 1, 1, -1) = +\bar{\psi}_{rd}(\dots, -\gamma_{sq}, 1, 1, 1)$ (Item 3), maximizing over $\mathbf{c}$ satisfies
  $$\max_{\mathbf{c}} \bar{\psi}_{rd}(\hat{\mathbf{p}}, \hat{\mathbf{q}}, \mathbf{c}, \hat{\gamma}_{sq}, 1, 1, -1) = -\min_{\mathbf{c}} \left(-\bar{\psi}_{rd}(\hat{\mathbf{p}}, \hat{\mathbf{q}}, \mathbf{c}, -\hat{\gamma}_{sq}, 1, 1, 1)\right),$$
  so the right-hand side of `eq:negthmprac2eq3` omits an outer minus sign.
- **Repair & counterexample** (`Papers/arxiv-2312.00071/NegativeHopfieldModulo.lean`): `neg_thm_prac2` proves both `-f_{sq,m}^-(∞) ≤ sSup ((fun c ↦ barPsiRd ... (γSq c) (-1)) '' C)` and `-f_{sq,m}^-(∞) ≤ -sInf ((fun c ↦ -barPsiRd ... (-γSq c) 1) '' C)`. Meanwhile, `erratum_eq_negthmprac2eq3_counterexample` constructs the admissible 2-point set $C = \{(1, 1, 0), (1, 2, 0)\}$ at $d = 1$, $\alpha = 1$, $\gamma_{sq} = 3$, $\mathbf{p} = \mathbf{q} = (1, 0, 0)$, where $0 < \sup_{\mathbf{c} \in C} \bar{\psi}_{rd}$ while $\inf_{\mathbf{c} \in C} (-\bar{\psi}_{rd}) < 0$.
