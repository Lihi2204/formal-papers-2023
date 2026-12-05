# Formalization of Crouseilles–Hong (`arXiv:2307.15899`)

## Formalization Notes

Source checked: `exponentialDG.tex` (`arXiv:2307.15899`, submitted 2023-07-29). All line numbers refer to the compiled text of `exponentialDG.tex`.

### 1. Euclidean vs. $L^2$ ($\mathcal{M}$-orthogonal) projection $\Pi$ onto $\ker(A)$ for $k \ge 2$

- **Source location**: Section 3.1, eq. (528) and Remark 4 (L714–722); Appendix C (L2385–2419); impacts Propositions 3, 4, 5, and 6 (L659–712, L854–1093, L1098–1135, L1391–1420) whenever $k \ge 2$.
- **Note**: The derivations of the semi-discrete Ampère equation (eq. (528)), the exponential block formulas (eq. (644) and Proposition 4), and the discrete Poisson conservation laws (Propositions 3, 5, and 6) rely on both $A\Pi = 0$ and $\Pi A = 0$ (equivalently $(I - \Pi) A = A = A(I - \Pi)$ and $(A + \Pi)^{-1} A = I - \Pi$). Remark 4 (L720) and Appendix C (L2402, L2418), however, construct $\Pi$ via the standard Euclidean inner product $\Pi x = \langle x, u_1 \rangle u_1 + \langle x, u_2 \rangle u_2$ on the modal basis vectors $u_1, u_2 \in \ker(A)$.
  - For $k \in \{0, 1\}$, the local monomial mass matrix $M_k$ is diagonal, so the Euclidean and $L^2$ ($\mathcal{M}$-weighted) inner products give the same orthogonal projection onto $\ker(A)$.
  - For $k \ge 2$, $M_k$ is non-diagonal ($(M_2)_{0,2} = 1/12 \ne 0$). Since $A = (\Delta x \mathcal{M})^{-1}\mathcal{D}$ with $\mathcal{D}^T = -\mathcal{D}$, $A$ is skew-adjoint with respect to the $\mathcal{M}$-inner product $\langle x, y \rangle_{\mathcal{M}} = x^T \mathcal{M} y$ rather than the Euclidean inner product. Consequently, the Euclidean orthogonal projection $\Pi_{\mathrm{euc}}$ onto $\ker(A)$ satisfies $A\Pi_{\mathrm{euc}} = 0$ but $\Pi_{\mathrm{euc}} A \ne 0$, causing eq. (528) and Propositions 3–6 to fail when $k \ge 2$.
  - In addition, Appendix C leaves $u_1$ unnormalized ($u_1^T u_1 = N$) and lists $u_2$ for even $k \in \{0, 2, 4\}$ that is not orthogonal to $u_1$ in either the Euclidean or the $\mathcal{M}$-inner product (at $k = 2, N = 2$, both inner products equal $-1/6$).
- **Lean counterexample** (`Papers/arxiv_2307_15899/ErrataAndWitnesses.lean`):
  - `eucProj_k2_N3_is_euc_proj` verifies that `eucProj_k2_N3` ($\frac{1}{3} u_1 u_1^T$) is the exact Euclidean orthogonal projection onto $\ker(A)$ at $k = 2, N = 3, \Delta x = 1$ (odd case $(k+1)N = 9$, where $\dim\ker(A) = 1$).
  - `eucProj_k2_N3_mul_dgMatrix_entry` and `eucProj_k2_N3_mul_dgMatrix_ne_zero` prove $(\Pi_{\mathrm{euc}} A)_{(0,0),(0,1)} = -5/6 \ne 0$.
  - `eucProj_k2_N3_breaks_poisson_invariance` proves that the linear Vlasov–Ampère time derivative of the discrete Poisson residual using $\Pi_{\mathrm{euc}}$ is nonzero ($5/6 \ne 0$) on the modal vector $f_0 = e_{(0,1)}$.
  - `appendixC_u2_k2_not_orthogonal_to_u1` verifies $u_1 \cdot u_1 = 2$ and $\langle u_1, u_2 \rangle = \langle u_1, u_2 \rangle_{\mathcal{M}} = -1/6$ for the listed $k = 2, N = 2$ vectors.
- **Formalized statement**: Replace the Euclidean projection with the $L^2$-orthogonal ($\mathcal{M}$-orthogonal / spectral) projection `dgProjection` ($\Pi = \mathcal{M}^{-1/2} P_S \mathcal{M}^{1/2}$ onto $\ker(A)$ along $\mathrm{Range}(A)$ in `DGMatrix.lean`, with explicit $\mathcal{M}$-orthogonal Legendre basis expressions `dgProjection_mulVec_odd` and `dgProjection_mulVec_even` in `DGMatrixKernel.lean`). This satisfies $\Pi^2 = \Pi$, $A\Pi = \Pi A = 0$, $\mathcal{M}\Pi = \Pi^T\mathcal{M}$, and $(A + \Pi)^{-1} A = I - \Pi = A(A + \Pi)^{-1}$, restoring eq. (528), eq. (644), and Propositions 3–6 for all $k \ge 0$ (`exp_vaLinearMatrix`, `proposition3_va_lawsonRK`, `proposition4_exp_vm1D2V`, `proposition5_vm1D2V_lawsonRK`, `proposition6_dg2D_poisson`).

### 2. Missing $\Delta t$ factor in Appendix D Proposition formula for ${}_e\mathcal{E}_{1,k}$

- **Source location**: Appendix D, Proposition (L2544), statement of ${}_e\mathcal{E}_{1,k}$.
- **Note**: The proposition statement writes
  $${}_e\mathcal{E}_{1,k} = \frac{i \Delta v_1 \Delta v_2}{k} (\mathbf{1} - e^{-i k \vec{v}_1}),$$
  omitting the time step $\Delta t$ in the exponent. The accompanying proof at L2623 derives the correct expression with $\Delta t$:
  $${}_e\mathcal{E}_{1,k} = \frac{i \Delta v_1 \Delta v_2}{k} (\mathbf{1} - e^{-i k \Delta t \vec{v}_1}).$$
  Without $\Delta t$, the stated block does not vanish at $\Delta t = 0$ and fails to match the `(E_1, f)` row of $\exp(\Delta t L)$ for general $\Delta t > 0$.
- **Lean counterexample** (`Papers/arxiv_2307_15899/ErrataAndWitnesses.lean`):
  - `appendixD_stated_E1k_ne_exp_entry` verifies at $k = 1, \Delta v_1 = \Delta v_2 = 1, v_{1,0} = 1/2, v_{2,0} = 0, \Delta t = 4\pi > 0$ (satisfying $k \ne 0$ and $v_{1,0} \ne \pm 1$) that the exact `(Sum.inr 2, Sum.inl (0, 0))` entry of $\exp(\Delta t L)$ equals $0$, whereas the stated formula `appendixD_stated_E1k 1 1 1 (1 / 2)` is strictly nonzero.
- **Formalized statement**: `fourier1D2VExpMatrix` and `appendixD_exp_fourier1D2V` in `FourierVlasovMaxwell1D2V.lean` restore the $\Delta t$ factor in ${}_e\mathcal{E}_{1,k}$ (matching L2623) and prove $\exp(\Delta t L) = \mathrm{fourier1D2VExpMatrix}$ for all $k \ne 0$ and $v_{1,j_1} \ne \pm 1$.

## Source & Attribution

- **Title**: *Exponential DG methods for Vlasov equations*
- **Author(s)**: Nicolas Crouseilles, Xue Hong
- **Copyright**: Copyright © 2023 Nicolas Crouseilles, Xue Hong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.15899 (`arXiv:2307.15899`, math.NA, submitted 2023-07-29; `exponentialDG.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2307_15899`, are exported by `Papers/arxiv_2307_15899.lean`, and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Covered**: All mathematical results in Sections 2–4 and Appendices A–D of `arXiv:2307.15899`:
  - Section 2 & Appendix A: central-flux DG local/global mass and flux matrices, weak-form–to–ODE equivalence, block-circulant DFT reduction (Remark 1), purely imaginary spectrum, complex diagonalizability, and characteristic-polynomial parity (Remark 2), exponential-DG stability (Proposition 1, proved both with uniform constant $C = 1$ in the canonical $L^2$/$\mathcal{M}$-induced operator norm across all $k, N, \Delta x, t$, and with $C(k) = \sqrt{\mathrm{cond}_2(M_k)}$ in the Euclidean $2$-norm across all $N, \Delta x, t$), and exponential-DG $L^2$-error estimate (Proposition 2).
  - Appendix B: broken $L^2$/$L^\infty$/trace norms, exact $L^2$-projection $P_k$, inverse inequalities (Lemma B.1), projection approximation estimates (Lemma B.2), semi-discrete $L^2$-stability (Theorem B.1), and semi-discrete $L^2$-error estimate (Theorem B.2).
  - Appendix C: exact kernel dimension $\dim\ker(A) = 1$ (if $(k+1)N$ is odd) or $2$ (if $(k+1)N$ is even) for all $k, N$, explicit $\mathcal{M}$-orthogonal kernel basis via shifted Legendre polynomials, closed-form $\mathcal{M}$-orthogonal projection $\Pi$, and verification of all six explicit $u_2$ vectors ($k = 0, \dots, 5$).
  - Section 3.1: 1dx-1dv Vlasov–Ampère linear operator, explicit $\exp(t L)$, concrete DG field-multiplication and conservative CD4 velocity operator, and discrete Poisson conservation for Lawson Euler and general explicit Lawson Runge–Kutta methods (Proposition 3).
  - Section 3.2: 1dx-2dv Vlasov–Maxwell linear operator, explicit block exponential $\exp(\Delta t L)$ for non-resonant velocities $v_{1, j_1} \ne \pm 1$ (Proposition 4), and discrete Poisson conservation for Lawson Euler and explicit Lawson Runge–Kutta methods (Proposition 5).
  - Section 4.1: 2dx-2dv DG Vlasov–Maxwell semi-discrete discrete Poisson conservation (Proposition 6) and Kronecker-sum / `vec` exponential representation.
  - Section 4.2: 2dx-2dv Fourier Vlasov–Maxwell semi-discrete discrete Poisson conservation (Proposition 7), explicit $3 \times 3$ homogeneous Maxwell exponential $\exp(t\mathcal{J})$, and discrete Poisson conservation for Lawson Euler and explicit Lawson Runge–Kutta schemes (Proposition 8).
  - Appendix D: 1dx-2dv Fourier Vlasov–Maxwell explicit block exponential $\exp(\Delta t L)$ for $k \ne 0$ and $v_{1, j_1} \ne \pm 1$ (with the $\Delta t$ factor restored in ${}_e\mathcal{E}_{1,k}$ as in the paper's proof; see `## Formalization Notes`), plus discrete Poisson conservation.
- **Not formalized**: Section 5 contains numerical convergence plots and plasma simulation experiments (Landau damping, two-stream, Weibel, and Orszag–Tang-type test cases) with no theorems to prove.
- **Source discrepancies**: Two mathematical discrepancies in `arXiv:2307.15899` (the Euclidean vs. $L^2$/$\mathcal{M}$-orthogonal projection onto $\ker(A)$ for $k \ge 2$ in Remark 4 / Appendix C affecting Propositions 3–6, and the omitted $\Delta t$ in the Appendix D Proposition statement of ${}_e\mathcal{E}_{1,k}$) are documented with machine-checked counterexamples and amended theorems in `## Formalization Notes`.

## Module Map

| Module | Paper Section | Key Declarations |
| --- | --- | --- |
| `DGMatrix.lean` | Sec. 2, App. A | `localMassMatrix`, `localStiffFlux1`, `localFluxRight`, `localFluxLeft`, `globalMassMatrix`, `globalFluxMatrix`, `dgMatrix`, `skewSymmForm`, `dgWeakForm_iff_ode`, `dgProjection`, `isUnit_dgMatrix_add_dgProjection`, `dgMatrix_add_dgProjection_inv_mul_dgMatrix` |
| `LawsonCore.lean` | Sec. 3–4 | `eq_exp_smul_of_hasDerivAt`, `linear_invariant_exp_smul`, `lawsonEulerIter`, `lawsonRKIter`, `lawsonRKIter_preserves_invariant`, `centralDiff2`, `centralDiff4`, `sum_centralDiff4` |
| `DGMatrixSpectrum.lean` | Sec. 2 (Rem. 1–2, Prop. 1) | `dgMassNorm`, `dgMassOpNorm`, `proposition1_massOpNorm`, `proposition1_l2OpNorm`, `dgFourierSymbol`, `dgMatrix_dft_blockDiagonal`, `dgMatrix_complex_eigenvalue_re_eq_zero`, `dgMatrix_diagonalizable_complex`, `dgMatrix_charpoly_neg` |
| `DGMatrixKernel.lean` | Sec. 2 (Rem. 2, 4), App. C | `shiftedLegendreRef`, `dgConstVec`, `dgLegendreKernelVec`, `finrank_ker_dgMatrix`, `dgProjection_mulVec_odd`, `dgProjection_mulVec_even`, `appendixC_u2_k0`..`appendixC_u2_k5`, `ker_dgMatrix_eq_span_appendixC_k0`..`k5` |
| `DGApproximation.lean` | App. B (Lem. B.1–B.2) | `dgL2Norm`, `dgLInfNorm`, `dgTraceNorm`, `dgL2ProjCoeff`, `dgL2Proj_orthogonal`, `lemma_B1_inverse_inequality`, `lemma_B2_proj_error_cell`, `lemma_B2_proj_error_global`, `lemma_B2_proj_trace` |
| `DGTransportError.lean` | App. B (Thm. B.1–B.2), Sec. 2 (Prop. 2) | `theorem_B1_L2_stability`, `theorem_B2_L2_error_general`, `theorem_B2_L2_error`, `expDGTransportIter`, `proposition2_expDG_L2_error` |
| `VlasovAmpere.lean` | Sec. 3.1 (Prop. 3) | `vaLinearMatrix`, `vaExpMatrix`, `exp_vaLinearMatrix`, `dgFieldMulMatrix`, `vaNonlinear`, `vaPoissonResidual`, `proposition3_va_lawsonEuler`, `proposition3_va_lawsonRK`, `proposition3_va_lawsonRK_CD4` |
| `VlasovMaxwell1D2V.lean` | Sec. 3.2 (Props. 4–5) | `vm1D2VLinearMatrix`, `vm1D2VExpMatrix`, `exp_homogeneousMaxwell1D`, `proposition4_exp_vm1D2V`, `vm1D2VNonlinear`, `proposition5_vm1D2V_lawsonEuler`, `proposition5_vm1D2V_lawsonRK`, `proposition5_vm1D2V_lawsonRK_CD4` |
| `VlasovMaxwell2D.lean` | Sec. 4.1–4.2 (Props. 6–8) | `dg2DOpX`, `dg2DOpY`, `dg2DProj`, `proposition6_dg2D_poisson`, `exp_dg2D_transport_eq_kronecker`, `exp_dg2D_transport_mulVec_vec`, `proposition7_fourier2D_poisson`, `exp_maxwell2DMatrix`, `proposition8_fourier2D_lawsonEuler`, `proposition8_fourier2D_lawsonRK`, `proposition8_fourier2D_lawsonRK_CD4` |
| `FourierVlasovMaxwell1D2V.lean` | App. D (Prop.) | `fourier1D2VLinearMatrix`, `fourier1D2VExpMatrix`, `exp_fourierMaxwell1DMatrix`, `appendixD_exp_fourier1D2V`, `fourier1D2V_lawsonRK_CD4_poisson` |
| `ErrataAndWitnesses.lean` | Formalization notes & Witnesses | `eucProj_k2_N3_mul_dgMatrix_ne_zero`, `eucProj_k2_N3_breaks_poisson_invariance`, `appendixC_u2_k2_not_orthogonal_to_u1`, `appendixD_stated_E1k_ne_exp_entry`, `rk33Tableau`, `witness_prop1_and_appendixC`..`witness_appendixD_fourier1D2V` |
