module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ala' Alalabi, Kirsten Morris, "Boundary
   Control and Observer Design Via Backstepping for a Coupled Parabolic-Elliptic System",
   arXiv:2309.00093, https://arxiv.org/abs/2309.00093. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00093.Kernels.Basic
public import Papers.arxiv_2309_00093.Kernels.PDE
public import Papers.arxiv_2309_00093.Kernels.Operators
public import Papers.arxiv_2309_00093.Kernels.SobolevH1
public import Papers.arxiv_2309_00093.Kernels.SobolevH2

/-!
# Backstepping Volterra Kernels, Goursat PDEs, and Sobolev Operators

Umbrella module re-exporting the Volterra kernel, Goursat PDE uniqueness, reciprocity, and
$L^2(0, 1)$, $H^1(0, 1)$, and $H^2(0, 1)$ Volterra operator infrastructure for `arXiv:2309.00093v1`
in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* `Papers.arxiv_2309_00093.Kernels.Basic`: Gaussian square-integral evaluations, Taylor
  bounds for `TauCeti.Real.erf` and `Real.erfi`, smooth power-series kernels `kernelKa`,
  `kernelLa`, `kernelKb`, `kernelLb`, Bessel identifications, pointwise kernel bounds, and
  verification of all four Goursat PDEs.
* `Papers.arxiv_2309_00093.Kernels.PDE`: $C^2$ uniqueness of the forward, inverse, and observer
  Goursat problems on `triangleA` and `triangleB`, and Volterra reciprocity via the wave equation.
* `Papers.arxiv_2309_00093.Kernels.Operators`: lower- and upper-triangular Hilbert--Schmidt
  Volterra operators on $L^2(0, 1)$, adjoints, continuous linear equivalences, and $L^2$ kernel
  norm bounds.
* `Papers.arxiv_2309_00093.Kernels.SobolevH1`: variable-endpoint Leibniz differentiation and
  $H^1(0, 1)$ Volterra operators and equivalences.
* `Papers.arxiv_2309_00093.Kernels.SobolevH2`: second-order Volterra integration by parts,
  $H^2(0, 1)$ Volterra operators, boundary derivative formulas, and equivalences.

## Main declarations

* `Papers.arxiv_2309_00093.integral_exp_mul_sq_div_two`,
  `Papers.arxiv_2309_00093.integral_exp_neg_mul_sq_div_two`,
  `Papers.arxiv_2309_00093.kernelNormBound_le_half_mul_exp`,
  `Papers.arxiv_2309_00093.kernelNormBound_le_taylor`
* `Papers.arxiv_2309_00093.phiI`, `Papers.arxiv_2309_00093.phiJ`,
  `Papers.arxiv_2309_00093.kernelKa`, `Papers.arxiv_2309_00093.kernelLa`,
  `Papers.arxiv_2309_00093.kernelKb`, `Papers.arxiv_2309_00093.kernelLb`
* `Papers.arxiv_2309_00093.kernelKa_eq_besselI`, `Papers.arxiv_2309_00093.kernelLa_eq_besselJ`,
  `Papers.arxiv_2309_00093.kernelKb_eq_besselI`, `Papers.arxiv_2309_00093.kernelLb_eq_besselJ`
* `Papers.arxiv_2309_00093.eqOn_kernelKa_of_pde`,
  `Papers.arxiv_2309_00093.eqOn_kernelLa_of_pde`,
  `Papers.arxiv_2309_00093.eqOn_kernelKb_of_pde`,
  `Papers.arxiv_2309_00093.kernelLa_sub_kernelKa_eq_integral_ka_la`,
  `Papers.arxiv_2309_00093.kernelLb_sub_kernelKb_eq_integral_kb_lb`
* `Papers.arxiv_2309_00093.lowerVolterraCLM`, `Papers.arxiv_2309_00093.upperVolterraCLM`,
  `Papers.arxiv_2309_00093.backsteppingEquivL2`,
  `Papers.arxiv_2309_00093.observerBacksteppingEquivL2`,
  `Papers.arxiv_2309_00093.norm_volterraKaCLM_le`,
  `Papers.arxiv_2309_00093.norm_volterraLaCLM_le`,
  `Papers.arxiv_2309_00093.norm_kernelKaDerivXAtOneL2_le`
* `Papers.arxiv_2309_00093.lowerVolterraH1CLM`, `Papers.arxiv_2309_00093.upperVolterraH1CLM`,
  `Papers.arxiv_2309_00093.backsteppingEquivH1`,
  `Papers.arxiv_2309_00093.observerBacksteppingEquivH1`,
  `Papers.arxiv_2309_00093.integral_mul_iteratedGradient_H2`,
  `Papers.arxiv_2309_00093.lowerVolterraH2CLM`, `Papers.arxiv_2309_00093.upperVolterraH2CLM`,
  `Papers.arxiv_2309_00093.backsteppingEquivH2`,
  `Papers.arxiv_2309_00093.observerBacksteppingEquivH2`

## Source correspondence

* `autosam.tex` (`arXiv:2309.00093v1`):
  * Forward Goursat kernel problem (`\label{Wellposedness}`, `\eqref{26}`):
    `kernelKa`, `kernelKa_eq_besselI`, `kernelKa_pde`, `kernelKa_bc_y_zero`, `kernelKa_bc_diag`,
    `eqOn_kernelKa_of_pde`, `abs_kernelKa_le`.
  * Inverse Goursat kernel problem:
    `kernelLa`, `kernelLa_eq_besselJ`, `kernelLa_pde`, `kernelLa_bc_y_zero`, `kernelLa_bc_diag`,
    `eqOn_kernelLa_of_pde`, `abs_kernelLa_le`, `kernelLa_sub_kernelKa_eq_integral_ka_la`,
    `kernelLa_sub_kernelKa_eq_integral_la_ka`, `backsteppingEquivL2`, `backsteppingEquivH1`,
    `backsteppingEquivH2`.
  * Kernel norm bounds (`\label{bounds on k, l}`, `\eqref{29}`, `\eqref{30}`):
    `kernelNormBound_le_half_mul_exp`, `kernelNormBound_le_taylor`, `norm_volterraKaCLM_le`,
    `norm_volterraLaCLM_le`, `norm_volterraKbCLM_le`, `norm_volterraLbCLM_le`.
  * Observer Goursat kernel problem (`\label{Wellposednesswv1}`, `\eqref{equation58}`):
    `kernelKb`, `kernelLb`, `kernelKb_eq_besselI`, `kernelLb_eq_besselJ`, `kernelKb_pde`,
    `kernelKb_bc_x_zero`, `kernelKb_bc_diag`, `eqOn_kernelKb_of_pde`,
    `kernelLb_sub_kernelKb_eq_integral_kb_lb`, `kernelLb_sub_kernelKb_eq_integral_lb_kb`,
    `observerBacksteppingEquivL2`, `observerBacksteppingEquivH1`, `observerBacksteppingEquivH2`.
  * Boundary derivative kernel bound (`\label{bounds on k_x1}`, `\eqref{kx1bound}`):
    `pderivX_kernelKa_eq`, `abs_pderivX_kernelKa_at_one_le`, `kernelKaDerivXAtOneL2`,
    `norm_kernelKaDerivXAtOneL2_le`.

## Formalization Notes

None.
-/

public section
