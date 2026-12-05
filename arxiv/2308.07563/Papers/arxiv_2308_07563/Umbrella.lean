module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean P. Carney, Milica Dussinger, Bjorn
   Engquist, "On the nature of the boundary resonance error in numerical homogenization and its
   reduction", arXiv:2308.07563 (v1), https://arxiv.org/abs/2308.07563. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07563.Primitives
public import Papers.arxiv_2308_07563.AveragingKernels
public import Papers.arxiv_2308_07563.KernelDecay
public import Papers.arxiv_2308_07563.OneDimError
public import Papers.arxiv_2308_07563.SmoothedError
public import Papers.arxiv_2308_07563.FloquetMode
public import Papers.arxiv_2308_07563.TubularCellBVP
public import Papers.arxiv_2308_07563.TubularFloquetSeries
public import Papers.arxiv_2308_07563.TwoDimTubeError
public import Papers.arxiv_2308_07563.TwoDimCounterexamples

/-!
# On the Nature of the Boundary Resonance Error in Numerical Homogenization (`arxiv-2308.07563`)

Complete Lean 4 formalization of:
Sean P. Carney, Milica Dussinger, and Bjorn Engquist,
*On the nature of the boundary resonance error in numerical homogenization and its reduction*,
`arXiv:2308.07563v1`.

## Package structure

- `Papers.arxiv_2308_07563.Primitives`: periodic function calculus, centered/uncentered means,
  supremum norms, and integration-by-parts primitives.
- `Papers.arxiv_2308_07563.AveragingKernels`: admissibility class $\mathbb{K}^{p, q}$
  (`IsKernelPQ`) and concrete polynomial averaging kernels `kernelK11`, `kernelK12`, `kernelK33`,
  `kernelK35`, and `boxcarKernel` (§2).
- `Papers.arxiv_2308_07563.KernelDecay`: oscillatory integral decay Lemmas 2.1 and 2.2 with
  Appendix A non-asymptotic oscillatory bounds (§2, Appendix A).
- `Papers.arxiv_2308_07563.OneDimError`: exact 1D harmonic-mean cell homogenization, resonance
  error identity `(1.3)`, non-resonant $O(\delta^{-2})$ / resonant $\Theta(\delta^{-1})$ Dichotomy
  (Lemma 3.1, Corollary 3.2, Appendix B), and concrete non-vacuity witnesses (§1, §3.1, Appendix B).
- `Papers.arxiv_2308_07563.SmoothedError`: weighted-average resonance reduction Theorem 3.3
  (`O(δ^{-\min(p+1, q+3)})`), Section 3.3 composite trapezoid / Simpson quadrature estimators, and
  Section 4 model test conductivities (§1, §3.1, §3.3, §4).
- `Papers.arxiv_2308_07563.FloquetMode`: planar Sturm–Liouville linear ODE systems, real
  period-`1` Floquet representations via positive monodromy trace (`arcosh`), and two-point mode
  BVP existence and uniqueness (§3.2).
- `Papers.arxiv_2308_07563.TubularCellBVP`: two-dimensional tubular cell problems on $I_\delta$,
  elliptic energy uniqueness, integer-width exactness $u_{n, j} \equiv 0$, and the corrector
  difference BVP `\eqref{eq:u_j_eqn_full}` (§3.2).
- `Papers.arxiv_2308_07563.TubularFloquetSeries`: repaired Theorem 3.5a (separable weighted
  Sturm–Liouville mode decoupling & Floquet representation) and Theorem 3.5b (complete uniform
  and absolute Fourier–Floquet series for $x_2$-layered media) (§3.2).
- `Papers.arxiv_2308_07563.TwoDimTubeError`: tubular homogenized tensor $\rho(\delta)$, repaired
  Corollary 3.7 resonance error decomposition (`2`-periodicity on centered $I_\delta$, exact
  integer-width vanishing), and off-diagonal vanishing under reflection symmetry (§3.2).
- `Papers.arxiv_2308_07563.TwoDimCounterexamples`: concrete unconditional 2D non-vacuity
  witnesses and closed-form counterexamples for the three repaired statement discrepancies in
  Section 3.2 (§3.2; see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2308_07563

end Papers.arxiv_2308_07563

end
