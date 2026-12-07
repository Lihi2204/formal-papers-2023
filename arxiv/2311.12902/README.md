# Enhancing Solutions for Complex PDEs: Attentive Equivariant Fourier Neural Operators (`arXiv:2311.12902v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, equivariance theorems, spectral truncation analysis, hierarchical architecture equations, evaluation metric properties, and PDE benchmark formulations from Xuanle Zhao, Yue Sun, Tielin Zhang, and Bo Xu, *Enhancing Solutions for Complex PDEs: Introducing Complementary Convolution and Equivariant Attention in Fourier Neural Operators* (`arXiv:2311.12902v2`).

## Formalization Notes

This document records two mathematical statement discrepancies identified while formalizing Xuanle Zhao, Yue Sun, Tielin Zhang, and Bo Xu, *Enhancing Solutions for Complex PDEs: Introducing Complementary Convolution and Equivariant Attention in Fourier Neural Operators* (`arXiv:2311.12902v2`), together with compiling counterexamples and amended formulations in Lean 4.

### 1. Necessity Direction (`⇒`) of Theorem 1 for Input-Dependent Attention (`main.tex:311–314`, `appendix.tex:113–133`)

- **Compiled statement**: Theorem 1 (`main.tex:311–314`, Equation (6)) states that the attentive convolution $[f \star^\alpha \psi](x) = \int_{\mathbb{R}^d} \alpha(x, \tilde{x}) f(\tilde{x}) \mathcal{L}_x[\psi](\tilde{x})\,\mathrm{d}\tilde{x}$ is translation-equivariant if and only if the attention operator $\mathcal{A}$ satisfies
  $$\forall \bar{x}, x, \tilde{x} \in \mathbb{R}^d, \qquad \mathcal{A}[\mathcal{L}_{\bar{x}} f](x, \tilde{x}) = \mathcal{A}[f](\bar{x}^{-1} x, \bar{x}^{-1} \tilde{x}).$$
  In the appendix derivation (`appendix.tex:113–133`), the filter $\psi$ is set to $1$ and the integral equality $\int \mathcal{A}[\mathcal{L}_{\bar{x}} f](x, \tilde{x}) f(\tilde{x} - \bar{x})\,\mathrm{d}\tilde{x} = \int \mathcal{A}[f](x - \bar{x}, \tilde{x} - \bar{x}) f(\tilde{x} - \bar{x})\,\mathrm{d}\tilde{x}$ for all $f \in L^2(\mathbb{R}^d)$ is inverted pointwise to conclude $\mathcal{A}[\mathcal{L}_{\bar{x}} f](x, \tilde{x}) = \mathcal{A}[f](x - \bar{x}, \tilde{x} - \bar{x})$.
- **Note**: While the sufficiency direction (`⇐`) holds unconditionally, the necessity direction (`⇒`) does not hold in full generality when $\mathcal{A}[f]$ is allowed to depend nonlinearly on $f$ (or when $\psi$ vanishes identically), because an $f$-dependent kernel can integrate against $f(\tilde{x})\psi(\tilde{x} - x)$ to zero for every $f$ without satisfying the pointwise shift relation.
- **Counterexample (`Papers.arxiv_2311_12902.not_theorem1_necessity_general`)**: Fix the nonzero continuous compactly supported bump function $w(y) = \max(0, 1 - \|y\|)$ on $\mathbb{R}$, take $\psi \equiv 1$, and define
  $$\mathcal{A}[f](x, \tilde{x}) := e^{-\|x\|^2} \left( \left(\int_{\mathbb{R}} \|f(y)\|^2\,\mathrm{d}y\right) w(\tilde{x}) - \left(\int_{\mathbb{R}} w(y) f(y)\,\mathrm{d}y\right) \overline{f(\tilde{x})} \right).$$
  For every $f \in L^2(\mathbb{R})$, integrating $\mathcal{A}[f](x, \tilde{x}) f(\tilde{x})$ yields $0$, so the attentive convolution is identically zero and hence trivially translation-equivariant on all of $L^2(\mathbb{R})$, whereas evaluating $\mathcal{A}[\mathcal{L}_{3} w](0, 0)$ versus $\mathcal{A}[w](-3, -3)$ yields $\int_{\mathbb{R}} \|w(y)\|^2\,\mathrm{d}y > 0$ on the left and $0$ on the right.
- **Formalized resolution**:
  - Unconditional sufficiency (`⇐`) is formalized for both single-channel and multi-channel attentive convolutions in `attentiveConv_equivariant_of_kernel_equivariant` and `attentiveConvMulti_equivariant_of_kernel_equivariant` (`AttentiveConvolution.lean`).
  - The sharp two-way equivalence (`↔`) is formalized in `kernel_equivariant_iff_attentiveConv_equivariant` (`AttentiveConvolution.lean`) for continuous input-independent kernels $\alpha(x, \tilde{x})$ paired with a continuous nowhere-vanishing filter $\psi$.

### 2. Sign of the Phase Exponent in the Appendix Affine Fourier Transform Formula (`appendix.tex:140, 145`)

- **Compiled statement**: For an invertible matrix $A \in \mathbb{R}^{d \times d}$, $b \in \mathbb{R}^d$, and real-valued Lebesgue-integrable $f : \mathbb{R}^d \to \mathbb{R}$ with $f_{A,b}(x) = f(Ax + b)$, the displayed equations at `appendix.tex:140` and `appendix.tex:145` state
  $$\mathcal{F}(f_{(A,b)})(\xi) = \frac{e^{-2\pi i \langle A^{-T}\xi, b\rangle}}{|\det A|}\,\mathcal{F}(f)(A^{-T}\xi), \qquad \mathcal{F}(f_{(O,b)})(\xi) = e^{-2\pi i \langle O\xi, b\rangle}\,\mathcal{F}(f)(O\xi) \quad (O \in O(d)).$$
  (The subsequent lines `appendix.tex:153–157` also print a $(2\pi)^{-n/2}$ prefactor alongside the $e^{-2\pi i \langle \xi, x\rangle}$ Fourier kernel before arriving at $+2\pi i \langle A^{-T}\xi, b\rangle$ in `appendix.tex:158`.)
- **Note**: Substituting $z = Ax + b$ gives $x = A^{-1}z - A^{-1}b$, so $-2\pi i \langle \xi, x\rangle = -2\pi i \langle A^{-T}\xi, z\rangle + 2\pi i \langle A^{-T}\xi, b\rangle$. Thus the phase factor carries a **positive** sign $e^{+2\pi i \langle A^{-T}\xi, b\rangle}$, matching `appendix.tex:158` rather than `appendix.tex:140, 145`.
- **Counterexamples (`Papers.arxiv_2311_12902.not_appendix_negative_sign_orth_affine_fourier` and `Papers.arxiv_2311_12902.not_appendix_negative_sign_affine_fourier`)**: In dimension $d = 1$ with $O = A = I_1$, $b = 1$, $\xi = 1/4$, and the real-valued integrable Gaussian $f(x) = e^{-\pi x^2}$, we have $\mathcal{F}(f)(1/4) = e^{-\pi/16} > 0$, so the true Fourier transform of $f_{I_1, 1}(x) = e^{-\pi(x+1)^2}$ at $\xi = 1/4$ is $e^{i\pi/2} e^{-\pi/16} = i e^{-\pi/16}$ (imaginary part $+e^{-\pi/16} > 0$), whereas the negative-exponent formula gives $-i e^{-\pi/16}$ (imaginary part $-e^{-\pi/16} < 0$), giving a counterexample to both the $O(d)$ specialization (`appendix.tex:145`) and the general invertible-$A$ formula (`appendix.tex:140`) over real-valued integrable functions.
- **Formalized resolution**: The exact affine and orthogonal change-of-variables formulas with the positive phase exponent $e^{+2\pi i \langle A^{-T}\xi, b\rangle}$ are proved in `fourier_affineAct` and `fourier_orth_affineAct` (`FourierEquivariance.lean`).

## Source & Attribution

- **Title**: *Enhancing Solutions for Complex PDEs: Introducing Complementary Convolution and Equivariant Attention in Fourier Neural Operators*
- **Author(s)**: Xuanle Zhao, Yue Sun, Tielin Zhang, Bo Xu
- **Copyright**: Copyright © 2023 Xuanle Zhao, Yue Sun, Tielin Zhang, Bo Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.12902 (`arXiv:2311.12902v2`); arXiv cs.LG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Formalizes all compiled mathematical definitions, propositions, theorems, and appendix derivations in `main.tex` and `appendix.tex` (plus the architecture diagram `figures/fig2.pdf`), including:
  1. Kernel integral operators, the Fourier convolution theorem, FNO low-frequency truncation, $L^2([0, 2\pi])$ high-frequency residual lower bounds, and complementary high-frequency preservation by local spatial convolution (`main.tex:248–288`).
  2. Translation equivariance of standard and attentive convolution (`main.tex:294–326`, Theorem 1), single-argument invariant attention, factorized spatial-channel reduction, and a sharp repaired equivalence addressing the unrestricted necessity statement on $L^2(\mathbb{R})$ (`## Formalization Notes`).
  3. Orthogonal group $O(d)$ equivariance of Fourier transforms, radial FNO layers, and continuous attentive FNO layers (`main.tex:329–335`, Theorem 2 and Eq. (8)), together with the affine $GL_d(\mathbb{R}) \ltimes \mathbb{R}^d$ change-of-variables formula (`appendix.tex:138–160`) and real-valued phase-sign corrections (`## Formalization Notes`).
  4. GELU activation properties, 2D periodic translation equivariance of global average pooling, Squeeze-and-Excitation channel attention, spatial attention, serial CBAM residual blocks, and convolutional-residual Fourier layers (`main.tex:350–366`, Eqs. (9)–(10)), non-vacuous 4-scale `64 × 64` hierarchical AE-FNO instantiation (`appendix.tex:172–225`, Table 6, Eqs. (22)–(23), `figures/fig2.pdf`), normalized MSE metric properties (`main.tex:407–409`, Eq. (11)), and elliptic Darcy, 2D incompressible Navier–Stokes, 2D linear elastodynamics, and incompressible pipe flow formulations, equivalences, and witnesses (`main.tex:422–498`, `appendix.tex:13–60`, Eqs. (12)–(16)).
- **Non-theorem experimental tables**: Numerical training benchmarks and ablation tables (Tables 1–4; dataset summary in Table 5) report empirical GPU measurements rather than mathematical claims and are outside the theorem scope.

## Module Structure

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2311_12902.lean`](Papers/arxiv_2311_12902/) | Root export module re-exporting all five submodules under `namespace Papers.arxiv_2311_12902`. |
| [`Defs.lean`](Papers/arxiv_2311_12902/Defs.lean) | Core definitions and evaluation lemmas for group/translation actions, kernel integral operators, FNO and attentive FNO layers, truncation masks, attentive convolution, GELU, 2D CBAM and convolutional-residual Fourier blocks, hierarchical pooling/interpolation, normalized MSE, and Darcy, Navier–Stokes, elastodynamics, and pipe flow PDE predicates. |
| [`SpectralTruncation.lean`](Papers/arxiv_2311_12902/SpectralTruncation.lean) | KIO–Fourier multiplier equivalence (`fourier_convKernelIntegralOp`, `fourierLayer_eq_sigma_add_conv`), high-frequency annihilation (`fourier_truncatedFourierMultiplier_eq_zero_of_gt`, `fourierSeries1D_l2_residual_lower_bound`), and local convolution complementarity (`exists_high_freq_complementarity_witness`). |
| [`AttentiveConvolution.lean`](Papers/arxiv_2311_12902/AttentiveConvolution.lean) | Convolution equivariance (`transAct_convolution`), Theorem 1 sufficiency (`attentiveConv_equivariant_of_kernel_equivariant`, `attentiveConvMulti_equivariant_of_kernel_equivariant`), $L^2(\mathbb{R})$ counterexample (`not_theorem1_necessity_general`), sharp repaired equivalence (`kernel_equivariant_iff_attentiveConv_equivariant`), single-argument attention, and factorized reduction (`attentiveConvMulti_factorized_eq_conv`). |
| [`FourierEquivariance.lean`](Papers/arxiv_2311_12902/FourierEquivariance.lean) | Theorem 2 $O(d)$-equivariance (`fourier_orthAct`, `fourierInv_orthAct`, `bochnerFourier_orthAct`, `fourierLayer_orth_equivariant`, `attentiveFourierLayer_orth_equivariant`), affine change-of-variables (`fourier_affineAct`, `fourier_orth_affineAct`), and real-valued phase-sign counterexamples (`not_appendix_negative_sign_orth_affine_fourier`, `not_appendix_negative_sign_affine_fourier`). |
| [`HierarchicalFNO.lean`](Papers/arxiv_2311_12902/HierarchicalFNO.lean) | GELU identities (`gelu_sub_gelu_neg`, `hasDerivAt_gelu`, `contDiff_gelu`), 2D discrete equivariance (`gap2D_gridShift2D`, `cbamAttentionBlock_gridShift2D`, `convResidualFourierBlock2D_gridShift2D`), 4-scale `64 × 64` hierarchical witness (`hierarchicalAEFNO4_witness`), normalized MSE properties, multiscale trigonometric coefficient bounds (`trigMultiscaleCoeff_bounds`), pipe–Navier–Stokes equivalence (`isClassicalPipeFlowOn_iff_navierStokes`), and classical PDE witnesses (`exists_ellipticDarcy_witness`, `exists_vorticityNS2D_witness`, `exists_elastodynamics_witness`, `exists_pipeFlow_witness`). |
