module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungjae Lee, Katharina Krischer, "Chimera
   Dynamics of Generalized Kuramoto-Sakaguchi Oscillators in Two-population Networks",
   arXiv:2306.13616 (v1), https://arxiv.org/abs/2306.13616v1, DOI:
   https://doi.org/10.1088/1751-8121/acf4d6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13616.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import PaperLib.Analysis.SpecialFunctions.HyperbolicIntegrals
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Dimension Reduction Preliminaries and Benjamin-Feir Instability Analysis

This module formalizes the one-dimensional Kuramoto-Sakaguchi and Watanabe-Strogatz
preliminaries (`Sec:review`), the coupling-matrix quadratic forms and radial magnitude dynamics
determining the Benjamin-Feir instability threshold $\alpha_{\mathrm{BF}} = \pi / 2$
(`sec:BF`), and the three-dimensional stability analysis of the polar equilibria and equatorial
limit cycle (`append:3d_Benjamin`) for `arXiv:2306.13616v1`.

## Main declarations

- `Papers.arxiv_2306_13616.kuramotoOrderParamVec_one_apply`: identification of the $M = 1$
  vector Kuramoto order parameter on unit complex phases with `Dynamics.kuramotoMeanField`.
- `Papers.arxiv_2306_13616.two_im_cexp_kuramotoMeanField`,
  `Papers.arxiv_2306_13616.hasDerivAt_cexp_kuramotoSakaguchi`: trigonometric phase-difference
  expansion and complex exponential form of the 1D Kuramoto-Sakaguchi dynamics (`eq:KS_phase`).
- `Papers.arxiv_2306_13616.hasDerivAt_norm_sq_microVectorField`,
  `Papers.arxiv_2306_13616.hasDerivAt_norm_sq_microVectorField_unit`: unit-sphere tangency of
  the microscopic spherical Kuramoto-Sakaguchi dynamics with anti-Hermitian $\Omega$.
- `Papers.arxiv_2306_13616.norm_wsMobius1D_eq_one`,
  `Papers.arxiv_2306_13616.hasDerivAt_wsMobius1D`: unit-modulus invariance and Riccati/phase
  dynamics under the one-dimensional Watanabe-Strogatz Möbius transformation (`eq:Mobius_TR`).
- `Papers.arxiv_2306_13616.poissonKernel1D_integral_eq_one`,
  `Papers.arxiv_2306_13616.poissonKernel1D_first_harmonic`,
  `Papers.arxiv_2306_13616.poissonKernel1D_shifted_first_harmonic`: normalization and first
  Fourier mode of the one-dimensional Poisson kernel (`eq:Poisson_kernel`,
  `eq:order_parameter_and_WS_variable`).
- `Papers.arxiv_2306_13616.microVectorField_applyMat_kuramotoOrderParamVec`: pairwise sum
  expansion of the microscopic mean-field vector field (`sec:BF`, Eq. 243).
- `Papers.arxiv_2306_13616.inner_evenCouplingMatrix`,
  `Papers.arxiv_2306_13616.inner_oddCouplingMatrix`,
  `Papers.arxiv_2306_13616.inner_oddCouplingMatrix_axis`,
  `Papers.arxiv_2306_13616.inner_oddCouplingMatrix_perp`,
  `Papers.arxiv_2306_13616.re_inner_complexCouplingMatrix`: quadratic forms of the real even,
  real odd, and complex phase-lag coupling matrices (`sec:BF`).
- `Papers.arxiv_2306_13616.hasDerivAt_norm_sq_wsVectorFieldReal`,
  `Papers.arxiv_2306_13616.hasDerivAt_norm_sq_wsVectorFieldComplex`,
  `Papers.arxiv_2306_13616.realOrderScale_pos`,
  `Papers.arxiv_2306_13616.radialGrowth_pos_below_bf`,
  `Papers.arxiv_2306_13616.radialGrowth_neg_above_bf`,
  `Papers.arxiv_2306_13616.complex_radialGrowth_pos_below_bf`,
  `Papers.arxiv_2306_13616.complex_radialGrowth_neg_above_bf`,
  `Papers.arxiv_2306_13616.complex_radialGrowth_zero_at_bf`: radial magnitude dynamics
  (`eq:one_pop_magnitude_dynamics`), strict positivity of Tanaka's factor $h(s, M)$ on $[0, 1)$
  for $M \ge 2$, and sign reversal across $\alpha_{\mathrm{BF}} = \pi / 2$.
- `Papers.arxiv_2306_13616.realOrderScale_three_eq`,
  `Papers.arxiv_2306_13616.tendsto_realOrderScale_three_nhdsLT_one`: closed-form inverse
  hyperbolic tangent expression for $h(r^2, 3)$ and its limit $1$ as $r \to 1^-$
  (`append:3d_Benjamin`).
- `Papers.arxiv_2306_13616.limitField3D_pole_eq_zero`,
  `Papers.arxiv_2306_13616.hasDerivAt_limitField3D_pole`,
  `Papers.arxiv_2306_13616.poleJacobian3D_charpoly`,
  `Papers.arxiv_2306_13616.poleJacobian3D_charpoly_complex`,
  `Papers.arxiv_2306_13616.poleJacobian3D_eigenvalues_re_nonpos`,
  `Papers.arxiv_2306_13616.poleJacobian3D_eigenvalues_re_neg`: polar equilibria $(0, 0, \pm 1)$,
  explicit Jacobian matrix, characteristic polynomial, and eigenvalues $-2, -1 + e^{\pm i\alpha}$.
- `Papers.arxiv_2306_13616.hasDerivAt_equatorialCycle3D`,
  `Papers.arxiv_2306_13616.norm_deriv_equatorialCycle3D`,
  `Papers.arxiv_2306_13616.transverse_jacobian_entry_equatorial`: equatorial limit cycle
  $(\cos(\sin\alpha\,t), \sin(\sin\alpha\,t), 0)$, tangential speed $|\sin\alpha|$, and transverse
  instability eigenvalue $1 - \cos\alpha$ along the $M$-axis.

## Source correspondence

Formalizes the mathematical statements and derivations in
`IOPLaTeXGuidelines.tex`:
- Section `Sec:review` (lines 175–212): Eqs. `eq:KS_phase`, `eq:Kuramoto_OP`, `eq:Mobius_TR`,
  `eq:Poisson_kernel`, `eq:order_parameter_and_WS_variable`, and unit-sphere invariance.
- Section `sec:BF` (lines 240–288): Eqs. `eq:one_pop_governing`–`eq:one_pop_magnitude_dynamics`
  and the Benjamin-Feir threshold $\alpha_{\mathrm{BF}} = \pi / 2$.
- Appendix `append:3d_Benjamin` (lines 617–627): 3D closed form for $h(r^2, 3)$ and stability of
  the polar equilibria and equatorial limit cycle.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_13616

open scoped Matrix InnerProductSpace Topology
open Filter MeasureTheory Set

/-! ### Section 1: 1D Kuramoto-Sakaguchi & Watanabe-Strogatz Preliminaries (`Sec:review`) -/

/-- In complex dimension $M = 1$, the single coordinate of the vector Kuramoto order parameter
`kuramotoOrderParamVec` on unit phases $e^{i\phi_k}$ coincides with `Dynamics.kuramotoMeanField`
(`eq:Kuramoto_OP`, `eq:COM`). -/
theorem kuramotoOrderParamVec_one_apply (N : ℕ) (ϕ : Fin N → ℝ) :
    (kuramotoOrderParamVec
      (fun k : Fin N ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ Complex.exp (Complex.I * (ϕ k : ℂ))))) 0 =
      Dynamics.kuramotoMeanField N ϕ := by
  rw [kuramotoOrderParamVec_def, Dynamics.kuramotoMeanField_def]
  simp

/-- Vector identity equating `kuramotoOrderParamVec` in $M = 1$ on unit phases with the
one-component vector whose entry is `Dynamics.kuramotoMeanField`. -/
theorem kuramotoOrderParamVec_one_eq (N : ℕ) (ϕ : Fin N → ℝ) :
    kuramotoOrderParamVec
      (fun k : Fin N ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ Complex.exp (Complex.I * (ϕ k : ℂ)))) =
      WithLp.toLp 2 (fun _ : Fin 1 ↦ Dynamics.kuramotoMeanField N ϕ) := by
  ext i
  fin_cases i
  exact kuramotoOrderParamVec_one_apply N ϕ

/-- Trigonometric phase-difference expansion of the one-dimensional Kuramoto-Sakaguchi
mean-field coupling term (`eq:KS_phase`, line 178):
$2\,\mathrm{Im}\bigl(e^{-i\alpha} m\, e^{-i\phi_j}\bigr) =
\frac{2}{N}\sum_{k=1}^N \sin(\phi_k - \phi_j - \alpha)$. -/
theorem two_im_cexp_kuramotoMeanField (N : ℕ) (α : ℝ) (ϕ : Fin N → ℝ) (j : Fin N) :
    2 * (Complex.exp (-Complex.I * (α : ℂ)) * Dynamics.kuramotoMeanField N ϕ *
      Complex.exp (-Complex.I * (ϕ j : ℂ))).im =
      (2 / (N : ℝ)) * ∑ k : Fin N, Real.sin (ϕ k - ϕ j - α) := by
  simp only [Dynamics.kuramotoMeanField_def, Complex.ofReal_natCast]
  have hrearr :
      Complex.exp (-Complex.I * (α : ℂ)) *
        ((N : ℂ)⁻¹ * ∑ k : Fin N, Complex.exp (Complex.I * (ϕ k : ℂ))) *
        Complex.exp (-Complex.I * (ϕ j : ℂ)) =
      (((N : ℝ)⁻¹ : ℝ) : ℂ) *
        (Complex.exp (-Complex.I * (α : ℂ)) *
          (∑ k : Fin N, Complex.exp (Complex.I * (ϕ k : ℂ))) *
          Complex.exp (-Complex.I * (ϕ j : ℂ))) := by
    push_cast; ring
  have hsum :
      Complex.exp (-Complex.I * (α : ℂ)) *
        (∑ k : Fin N, Complex.exp (Complex.I * (ϕ k : ℂ))) *
        Complex.exp (-Complex.I * (ϕ j : ℂ)) =
      ∑ k : Fin N, Complex.exp (((ϕ k - ϕ j - α : ℝ) : ℂ) * Complex.I) := by
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hrearr, hsum, Complex.im_ofReal_mul, Complex.im_sum]
  simp only [Complex.exp_ofReal_mul_I_im]
  ring

/-- Complex exponential form of the one-dimensional Kuramoto-Sakaguchi oscillator dynamics:
if $\dot{\phi}(t) = \omega + 2\,\mathrm{Im}(g e^{-i\phi(t)})$, then
$\frac{d}{dt} e^{i\phi(t)} = -e^{i\phi(t)} \overline{g} e^{i\phi(t)} + i\omega e^{i\phi(t)} + g$
(`eq:KS_phase`, lines 202–204). -/
theorem hasDerivAt_cexp_kuramotoSakaguchi {ϕ : ℝ → ℝ} {dϕ ω t : ℝ} {g : ℂ}
    (hϕ : HasDerivAt ϕ dϕ t)
    (hdϕ : dϕ = ω + 2 * (g * Complex.exp (-Complex.I * (ϕ t : ℂ))).im) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (ϕ s : ℂ)))
      (-Complex.exp (Complex.I * (ϕ t : ℂ)) * star g * Complex.exp (Complex.I * (ϕ t : ℂ)) +
        Complex.I * (ω : ℂ) * Complex.exp (Complex.I * (ϕ t : ℂ)) + g) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (ϕ s : ℂ)))
      (Complex.exp (Complex.I * (ϕ t : ℂ)) * (Complex.I * (dϕ : ℂ))) t :=
    ((hϕ.ofReal_comp).const_mul Complex.I).cexp
  convert hexp using 1
  have him : 2 * Complex.I * ((g * Complex.exp (-Complex.I * (ϕ t : ℂ))).im : ℂ) =
      g * Complex.exp (-Complex.I * (ϕ t : ℂ)) -
        star g * Complex.exp (Complex.I * (ϕ t : ℂ)) := by
    have hsub := Complex.sub_conj (g * Complex.exp (-Complex.I * (ϕ t : ℂ)))
    have hconj : (starRingEnd ℂ) (g * Complex.exp (-Complex.I * (ϕ t : ℂ))) =
        star g * Complex.exp (Complex.I * (ϕ t : ℂ)) := by
      rw [map_mul, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
        Complex.conj_ofReal, neg_neg, ← Complex.star_def, mul_comm]
    have hmul : 2 * Complex.I * ((g * Complex.exp (-Complex.I * (ϕ t : ℂ))).im : ℂ) =
        ((2 * (g * Complex.exp (-Complex.I * (ϕ t : ℂ))).im : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hmul, ← hsub, hconj]
  have hprod : Complex.exp (Complex.I * (ϕ t : ℂ)) *
      Complex.exp (-Complex.I * (ϕ t : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have him2 : Complex.exp (Complex.I * (ϕ t : ℂ)) *
      (Complex.I * (2 * ((g * Complex.exp (-Complex.I * (ϕ t : ℂ))).im : ℂ))) =
      g - Complex.exp (Complex.I * (ϕ t : ℂ)) * star g * Complex.exp (Complex.I * (ϕ t : ℂ)) := by
    calc
      Complex.exp (Complex.I * (ϕ t : ℂ)) *
          (Complex.I * (2 * ((g * Complex.exp (-Complex.I * (ϕ t : ℂ))).im : ℂ)))
        = Complex.exp (Complex.I * (ϕ t : ℂ)) *
            (2 * Complex.I * ((g * Complex.exp (-Complex.I * (ϕ t : ℂ))).im : ℂ)) := by ring
      _ = Complex.exp (Complex.I * (ϕ t : ℂ)) *
            (g * Complex.exp (-Complex.I * (ϕ t : ℂ)) -
              star g * Complex.exp (Complex.I * (ϕ t : ℂ))) := by rw [him]
      _ = g * (Complex.exp (Complex.I * (ϕ t : ℂ)) * Complex.exp (-Complex.I * (ϕ t : ℂ))) -
            Complex.exp (Complex.I * (ϕ t : ℂ)) * star g *
              Complex.exp (Complex.I * (ϕ t : ℂ)) := by ring
      _ = g - Complex.exp (Complex.I * (ϕ t : ℂ)) * star g *
            Complex.exp (Complex.I * (ϕ t : ℂ)) := by rw [hprod, mul_one]
  rw [hdϕ, Complex.ofReal_add, Complex.ofReal_mul]
  push_cast
  linear_combination -him2

private lemma real_inner_eq_re_inner {𝕜 : Type*} [RCLike 𝕜] {M : ℕ}
    (u v : EuclideanSpace 𝕜 (Fin M)) :
    inner ℝ u v = RCLike.re (inner 𝕜 u v) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, map_sum]
  rfl

/-- Norm-squared derivative along the microscopic spherical Kuramoto-Sakaguchi vector field
with anti-Hermitian natural frequency matrix $\Omega^\dagger = -\Omega$ (`Sec:review`, Eq. 206):
$\frac{d}{dt}\|\mathbf{x}(t)\|^2 =
2(1 - \|\mathbf{x}(t)\|^2)\,\mathrm{Re}\langle \mathbf{x}(t), \mathbf{g} \rangle$. -/
theorem hasDerivAt_norm_sq_microVectorField {𝕜 : Type*} [RCLike 𝕜] {M : ℕ}
    {Ω : Matrix (Fin M) (Fin M) 𝕜} (hΩ : Ωᴴ = -Ω)
    {g : EuclideanSpace 𝕜 (Fin M)} {x : ℝ → EuclideanSpace 𝕜 (Fin M)} {t : ℝ}
    (hx : HasDerivAt x (microVectorField g (x t) + applyMat Ω (x t)) t) :
    HasDerivAt (fun s : ℝ ↦ ‖x s‖ ^ 2)
      (2 * (1 - ‖x t‖ ^ 2) * RCLike.re (inner 𝕜 (x t) g)) t := by
  have hnsq := hx.norm_sq
  convert hnsq using 1
  rw [real_inner_eq_re_inner, microVectorField_def, inner_add_right, inner_add_right,
    inner_smul_right, inner_self_eq_norm_sq_to_K, neg_mul, map_add, map_add, map_neg,
    ← RCLike.ofReal_pow]
  have hconj_g : RCLike.re (inner 𝕜 g (x t)) = RCLike.re (inner 𝕜 (x t) g) := by
    rw [← inner_conj_symm, RCLike.conj_re]
  have hanti : RCLike.re (inner 𝕜 (x t) (applyMat Ω (x t))) = 0 := by
    have hadj := inner_applyMat_left Ω (x t) (x t)
    have hneg : applyMat Ωᴴ (x t) = -applyMat Ω (x t) := by
      ext i
      simp [hΩ]
    rw [hneg, inner_neg_right] at hadj
    have hre := congrArg RCLike.re hadj
    have hconj_o : RCLike.re (inner 𝕜 (applyMat Ω (x t)) (x t)) =
        RCLike.re (inner 𝕜 (x t) (applyMat Ω (x t))) := by
      rw [← inner_conj_symm, RCLike.conj_re]
    rw [map_neg, hconj_o] at hre
    linarith
  rw [RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, hconj_g, hanti]
  ring

/-- Unit-sphere tangency of the microscopic Kuramoto-Sakaguchi vector field with anti-Hermitian
natural frequency matrix $\Omega^\dagger = -\Omega$: at $\|\mathbf{x}(t)\| = 1$,
$\frac{d}{dt}\|\mathbf{x}(t)\|^2 = 0$ (`Sec:review`, lines 205–207). -/
theorem hasDerivAt_norm_sq_microVectorField_unit {𝕜 : Type*} [RCLike 𝕜] {M : ℕ}
    {Ω : Matrix (Fin M) (Fin M) 𝕜} (hΩ : Ωᴴ = -Ω)
    {g : EuclideanSpace 𝕜 (Fin M)} {x : ℝ → EuclideanSpace 𝕜 (Fin M)} {t : ℝ}
    (hx_unit : ‖x t‖ = 1)
    (hx : HasDerivAt x (microVectorField g (x t) + applyMat Ω (x t)) t) :
    HasDerivAt (fun s : ℝ ↦ ‖x s‖ ^ 2) 0 t := by
  have h := hasDerivAt_norm_sq_microVectorField hΩ hx
  rw [hx_unit] at h
  simpa using h

private lemma one_add_conj_mul_cexp_ne_zero {b : ℂ} (hb : ‖b‖ < 1) (ψ : ℝ) :
    1 + star b * Complex.exp (Complex.I * (ψ : ℂ)) ≠ 0 := by
  intro h0
  have heq : star b * Complex.exp (Complex.I * (ψ : ℂ)) = -1 := eq_neg_of_add_eq_zero_right h0
  have hnorm := congrArg norm heq
  rw [norm_mul, norm_star, Complex.norm_exp_I_mul_ofReal, mul_one, norm_neg, norm_one] at hnorm
  linarith

/-- For $|b| < 1$ and real phases $\theta, \varphi$, the one-dimensional Watanabe-Strogatz
Möbius image
$M(e^{i\theta}) = \frac{b + e^{i(\theta+\varphi)}}{1 + \overline{b}e^{i(\theta+\varphi)}}$
lies on the unit circle (`eq:Mobius_TR`). -/
theorem norm_wsMobius1D_eq_one {b : ℂ} (hb : ‖b‖ < 1) (θ φ : ℝ) :
    ‖(b + Complex.exp (Complex.I * ((θ + φ : ℝ) : ℂ))) /
      (1 + star b * Complex.exp (Complex.I * ((θ + φ : ℝ) : ℂ)))‖ = 1 := by
  set u : ℂ := Complex.exp (Complex.I * ((θ + φ : ℝ) : ℂ))
  have hu : u * star u = 1 := by
    have : star u = Complex.exp (-Complex.I * ((θ + φ : ℝ) : ℂ)) := by
      simp only [u, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
        Complex.conj_ofReal]
    rw [this, ← Complex.exp_add]
    simp
  have hden : 1 + star b * u ≠ 0 := one_add_conj_mul_cexp_ne_zero hb (θ + φ)
  have hnsq : ((Complex.normSq (b + u) : ℝ) : ℂ) = ((Complex.normSq (1 + star b * u) : ℝ) : ℂ) := by
    rw [← Complex.mul_conj, ← Complex.mul_conj]
    simp only [map_add, map_mul, map_one, ← Complex.star_def, star_star]
    linear_combination (1 - b * star b) * hu
  have hnsq_real : ‖b + u‖ ^ 2 = ‖1 + star b * u‖ ^ 2 := by
    simpa only [Complex.normSq_eq_norm_sq] using Complex.ofReal_injective hnsq
  have hnorm_eq : ‖b + u‖ = ‖1 + star b * u‖ := by
    have hsq := congrArg Real.sqrt hnsq_real
    simpa only [Real.sqrt_sq (norm_nonneg _)] using hsq
  rw [norm_div, hnorm_eq, div_self (norm_ne_zero_iff.mpr hden)]

/-- One-dimensional Watanabe-Strogatz Möbius transformation dynamics: if $|b(t)| < 1$,
$\dot{b} = -\overline{g} b^2 + g$, and $\dot{\varphi} = i\overline{g} b - ig\overline{b}$, then
$z(t) = \frac{b(t) + e^{i(\theta + \varphi(t))}}{1 + \overline{b(t)}e^{i(\theta + \varphi(t))}}$
obeys $\dot{z} = -z \overline{g} z + g$ (`eq:Mobius_TR`, lines 186–187). -/
theorem hasDerivAt_wsMobius1D {b : ℝ → ℂ} {φ : ℝ → ℝ} {g : ℝ → ℂ} {t : ℝ} (θ : ℝ)
    (hb_norm : ‖b t‖ < 1)
    (hb : HasDerivAt b (-star (g t) * b t ^ 2 + g t) t)
    (hφ : HasDerivAt φ
      (Complex.I * star (g t) * b t - Complex.I * g t * star (b t)).re t) :
    HasDerivAt
      (fun s : ℝ ↦ (b s + Complex.exp (Complex.I * ((θ + φ s : ℝ) : ℂ))) /
        (1 + star (b s) * Complex.exp (Complex.I * ((θ + φ s : ℝ) : ℂ))))
      (-((b t + Complex.exp (Complex.I * ((θ + φ t : ℝ) : ℂ))) /
          (1 + star (b t) * Complex.exp (Complex.I * ((θ + φ t : ℝ) : ℂ)))) *
        star (g t) *
        ((b t + Complex.exp (Complex.I * ((θ + φ t : ℝ) : ℂ))) /
          (1 + star (b t) * Complex.exp (Complex.I * ((θ + φ t : ℝ) : ℂ)))) +
        g t) t := by
  let u : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * ((θ + φ s : ℝ) : ℂ))
  set w : ℂ := Complex.I * star (g t) * b t - Complex.I * g t * star (b t)
  have hw_real : (w.re : ℂ) = w := by
    have hstar : star w = w := by
      simp only [w, star_sub, star_mul, Complex.star_def, Complex.conj_I, Complex.conj_conj]
      ring
    have him := congrArg Complex.im hstar
    simp only [Complex.star_def, Complex.conj_im] at him
    apply Complex.ext <;> simp
    linarith
  have hu : HasDerivAt u (u t * (Complex.I * w)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ ((θ + φ s : ℝ) : ℂ)) (w.re : ℂ) t :=
      (hφ.const_add θ).ofReal_comp
    rw [hw_real] at h1
    exact (h1.const_mul Complex.I).cexp
  have hb_conj : HasDerivAt (fun s : ℝ ↦ star (b s)) (star (-star (g t) * b t ^ 2 + g t)) t :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hb
  have hnum : HasDerivAt (fun s : ℝ ↦ b s + u s)
      ((-star (g t) * b t ^ 2 + g t) + u t * (Complex.I * w)) t := hb.add hu
  have hden : HasDerivAt (fun s : ℝ ↦ 1 + star (b s) * u s)
      (star (-star (g t) * b t ^ 2 + g t) * u t + star (b t) * (u t * (Complex.I * w))) t :=
    (hb_conj.mul hu).const_add 1
  have hden_ne : 1 + star (b t) * u t ≠ 0 :=
    one_add_conj_mul_cexp_ne_zero hb_norm (θ + φ t)
  have hquot := hnum.div hden hden_ne
  convert hquot using 1
  have hIw : Complex.I * w = -star (g t) * b t + g t * star (b t) := by
    dsimp [w]
    calc
      Complex.I * (Complex.I * star (g t) * b t - Complex.I * g t * star (b t))
          = (Complex.I * Complex.I) * (star (g t) * b t - g t * star (b t)) := by ring
      _ = -star (g t) * b t + g t * star (b t) := by rw [Complex.I_mul_I]; ring
  have hconj_db : star (-star (g t) * b t ^ 2 + g t) = -g t * star (b t) ^ 2 + star (g t) := by
    simp only [star_add, star_neg, star_mul, star_pow, star_star]
    ring
  rw [hIw, hconj_db]
  dsimp [u] at hden_ne ⊢
  generalize hD_eq :
    1 + (starRingEnd ℂ) (b t) * Complex.exp (Complex.I * ((θ + φ t : ℝ) : ℂ)) = d
  have hd : d ≠ 0 := hD_eq ▸ hden_ne
  field_simp [hd]
  rw [← hD_eq]
  ring

private lemma poissonKernel1D_eq_linear_inv {r φ : ℝ} :
    poissonKernel1D r φ =
      (1 / (2 * Real.pi)) * (1 - r ^ 2) * ((1 + r ^ 2) + (-2 * r) * Real.cos φ)⁻¹ := by
  rw [poissonKernel1D_def]
  ring

private lemma poissonKernel1D_denom_pos {r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1) (φ : ℝ) :
    0 < 1 - 2 * r * Real.cos φ + r ^ 2 := by
  have hr1 : |r| < 1 := abs_lt.mpr hr
  have hcos : |Real.cos φ| ≤ 1 := Real.abs_cos_le_one φ
  have hprod : |2 * r * Real.cos φ| ≤ 2 * |r| := by
    rw [abs_mul, abs_mul, Nat.abs_ofNat]
    nlinarith [abs_nonneg r, abs_nonneg (Real.cos φ)]
  have habs := abs_le.mp hprod
  have hr_bounds := abs_lt.mp hr1
  nlinarith [sq_abs r]

private lemma continuous_poissonKernel1D {r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1) :
    Continuous (poissonKernel1D r) := by
  have hfun : poissonKernel1D r =
      fun φ ↦ (1 / (2 * Real.pi)) * ((1 - r ^ 2) / (1 - 2 * r * Real.cos φ + r ^ 2)) :=
    funext (poissonKernel1D_def r)
  rw [hfun]
  refine continuous_const.mul
    (continuous_const.div ?_ fun φ ↦ (poissonKernel1D_denom_pos hr φ).ne')
  fun_prop

private lemma intervalIntegrable_poissonKernel1D {r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1)
    (a b : ℝ) : IntervalIntegrable (poissonKernel1D r) volume a b :=
  (continuous_poissonKernel1D hr).intervalIntegrable a b

/-- Normalization of the one-dimensional Poisson kernel on $[0, 2\pi]$ for $r \in (-1, 1)$
(`eq:Poisson_kernel`, `eq:normalized_Poisson`). -/
theorem poissonKernel1D_integral_eq_one {r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), poissonKernel1D r φ = 1 := by
  have ha : 0 < 1 + r ^ 2 := by positivity
  have hab : |-2 * r| < 1 + r ^ 2 := by
    have hr1 : |r| < 1 := abs_lt.mpr hr
    rw [abs_mul, abs_neg, Nat.abs_ofNat, ← sq_abs r]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hr1)]
  have h1r_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hsqrt : Real.sqrt ((1 + r ^ 2) ^ 2 - (-2 * r) ^ 2) = 1 - r ^ 2 := by
    have hid : (1 + r ^ 2) ^ 2 - (-2 * r) ^ 2 = (1 - r ^ 2) ^ 2 := by ring
    rw [hid, Real.sqrt_sq h1r_pos.le]
  have hgr := Real.integral_inv_add_mul_cos_two_pi ha hab
  rw [hsqrt] at hgr
  have hfun : (fun φ : ℝ ↦ poissonKernel1D r φ) =
      fun φ : ℝ ↦ ((1 / (2 * Real.pi)) * (1 - r ^ 2)) *
        ((1 + r ^ 2) + (-2 * r) * Real.cos φ)⁻¹ := by
    funext φ
    exact poissonKernel1D_eq_linear_inv
  rw [hfun, intervalIntegral.integral_const_mul, hgr]
  have hne2 : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  field_simp [h1r_pos.ne', hne2]

private lemma integral_cos_mul_poissonKernel1D {r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ * poissonKernel1D r φ = r := by
  by_cases hr0 : r = 0
  · subst hr0
    have hfun : (fun φ : ℝ ↦ Real.cos φ * poissonKernel1D 0 φ) =
        fun φ : ℝ ↦ (1 / (2 * Real.pi)) * Real.cos φ := by
      funext φ
      simp [poissonKernel1D_def]
      ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_cos]
    simp
  · have hint_pk := intervalIntegrable_poissonKernel1D hr 0 (2 * Real.pi)
    have hint_const : IntervalIntegrable
        (fun _ : ℝ ↦ (1 - r ^ 2) / (2 * Real.pi)) volume 0 (2 * Real.pi) :=
      intervalIntegrable_const
    have hid : (fun φ : ℝ ↦ 2 * r * (Real.cos φ * poissonKernel1D r φ)) =
        fun φ : ℝ ↦ (1 + r ^ 2) * poissonKernel1D r φ - (1 - r ^ 2) / (2 * Real.pi) := by
      funext φ
      have hden : (1 - 2 * r * Real.cos φ + r ^ 2) ≠ 0 :=
        (poissonKernel1D_denom_pos hr φ).ne'
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
      simp only [poissonKernel1D_def]
      field_simp [hden, hpi]
      ring
    have hlin : ∫ φ in (0 : ℝ)..(2 * Real.pi), 2 * r * (Real.cos φ * poissonKernel1D r φ) =
        2 * r * ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ * poissonKernel1D r φ :=
      intervalIntegral.integral_const_mul _ _
    have hrhs : ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ((1 + r ^ 2) * poissonKernel1D r φ - (1 - r ^ 2) / (2 * Real.pi)) = 2 * r ^ 2 := by
      rw [intervalIntegral.integral_sub (hint_pk.const_mul _) hint_const,
        intervalIntegral.integral_const_mul, poissonKernel1D_integral_eq_one hr,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
      field_simp [hpi]
      ring
    rw [hid] at hlin
    rw [hrhs] at hlin
    have h2r : (2 * r : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hr0
    apply mul_left_cancel₀ h2r
    linarith [show 2 * r * r = 2 * r ^ 2 by ring]

private lemma integral_sin_mul_poissonKernel1D (r : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin φ * poissonKernel1D r φ = 0 := by
  let f : ℝ → ℝ := fun φ ↦ Real.sin φ * poissonKernel1D r φ
  have hcomp := intervalIntegral.integral_comp_sub_left f (a := 0) (b := 2 * Real.pi) (2 * Real.pi)
  rw [sub_zero, sub_self] at hcomp
  have hodd : (fun φ : ℝ ↦ f (2 * Real.pi - φ)) = fun φ : ℝ ↦ -f φ := by
    funext φ
    simp only [f, Real.sin_two_pi_sub, poissonKernel1D_def, Real.cos_two_pi_sub]
    ring
  rw [hodd, intervalIntegral.integral_neg] at hcomp
  linarith

/-- First Fourier moment of the one-dimensional Poisson kernel on $[0, 2\pi]$ for $r \in (-1, 1)$:
$\int_0^{2\pi} e^{i\varphi} P_r(\varphi)\,d\varphi = r$ (`eq:order_parameter_and_WS_variable`). -/
theorem poissonKernel1D_first_harmonic {r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * (φ : ℂ)) * (poissonKernel1D r φ : ℂ) = (r : ℂ) := by
  have hpk_cont := continuous_poissonKernel1D hr
  have hint_cos : IntervalIntegrable
      (fun φ : ℝ ↦ ((Real.cos φ * poissonKernel1D r φ : ℝ) : ℂ)) volume 0 (2 * Real.pi) :=
    (Complex.continuous_ofReal.comp (Real.continuous_cos.mul hpk_cont)).intervalIntegrable 0
      (2 * Real.pi)
  have hint_sin : IntervalIntegrable
      (fun φ : ℝ ↦ ((Real.sin φ * poissonKernel1D r φ : ℝ) : ℂ)) volume 0 (2 * Real.pi) :=
    (Complex.continuous_ofReal.comp (Real.continuous_sin.mul hpk_cont)).intervalIntegrable 0
      (2 * Real.pi)
  have hdecomp : (fun φ : ℝ ↦ Complex.exp (Complex.I * (φ : ℂ)) * (poissonKernel1D r φ : ℂ)) =
      fun φ : ℝ ↦ ((Real.cos φ * poissonKernel1D r φ : ℝ) : ℂ) +
        Complex.I * ((Real.sin φ * poissonKernel1D r φ : ℝ) : ℂ) := by
    funext φ
    rw [mul_comm Complex.I (φ : ℂ), Complex.exp_mul_I]
    push_cast
    ring
  rw [hdecomp, intervalIntegral.integral_add hint_cos (hint_sin.const_mul _),
    intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, integral_cos_mul_poissonKernel1D hr,
    integral_sin_mul_poissonKernel1D r]
  simp

/-- Shifted first Fourier moment of the one-dimensional Poisson kernel for any $b \in \mathbb{C}$
with $|b| < 1$: $\int_0^{2\pi} e^{i\varphi} P_{|b|}(\varphi - \arg b)\,d\varphi = b$
(`eq:order_parameter_and_WS_variable`, lines 195–197). -/
theorem poissonKernel1D_shifted_first_harmonic {b : ℂ} (hb : ‖b‖ < 1) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * (φ : ℂ)) *
        (poissonKernel1D ‖b‖ (φ - Complex.arg b) : ℂ) = b := by
  let g : ℝ → ℂ := fun φ ↦
    Complex.exp (Complex.I * (φ : ℂ)) * (poissonKernel1D ‖b‖ (φ - Complex.arg b) : ℂ)
  have hg_per : Function.Periodic g (2 * Real.pi) := by
    intro φ
    simp only [g, poissonKernel1D_def]
    have hexp : Complex.exp (Complex.I * ((φ + 2 * Real.pi : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (φ : ℂ)) := by
      rw [Complex.ofReal_add, mul_add, Complex.exp_add]
      have h2pi : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
        rw [mul_comm Complex.I, Complex.exp_mul_I]
        simp
      rw [h2pi, mul_one]
    have hcos : Real.cos (φ + 2 * Real.pi - Complex.arg b) = Real.cos (φ - Complex.arg b) := by
      have harg : φ + 2 * Real.pi - Complex.arg b = (φ - Complex.arg b) + 2 * Real.pi := by ring
      rw [harg, Real.cos_add_two_pi]
    rw [hexp, hcos]
  have hshift := hg_per.intervalIntegral_add_eq (Complex.arg b) 0
  rw [zero_add] at hshift
  have hfun : (fun θ : ℝ ↦ g (θ + Complex.arg b)) =
      fun θ : ℝ ↦ Complex.exp (Complex.I * (Complex.arg b : ℂ)) *
        (Complex.exp (Complex.I * (θ : ℂ)) * (poissonKernel1D ‖b‖ θ : ℂ)) := by
    funext θ
    simp only [g, add_sub_cancel_right, Complex.ofReal_add, mul_add, Complex.exp_add]
    ring
  have hcomp := intervalIntegral.integral_comp_add_right g (Complex.arg b)
    (a := 0) (b := 2 * Real.pi)
  rw [zero_add, add_comm (2 * Real.pi) (Complex.arg b)] at hcomp
  change ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ = b
  rw [← hshift, ← hcomp, hfun, intervalIntegral.integral_const_mul,
    poissonKernel1D_first_harmonic ⟨by linarith [norm_nonneg b], hb⟩]
  rw [mul_comm Complex.I, mul_comm _ (‖b‖ : ℂ)]
  exact Complex.norm_mul_exp_arg_mul_I b

/-! ### Section 2: Coupling Matrix Quadratic Forms & Benjamin-Feir Point (`sec:BF`) -/

private lemma applyMat_sum {𝕜 : Type*} [RCLike 𝕜] {M : ℕ} {ι : Type*}
    (s : Finset ι) (A : Matrix (Fin M) (Fin M) 𝕜) (f : ι → EuclideanSpace 𝕜 (Fin M)) :
    applyMat A (∑ k ∈ s, f k) = ∑ k ∈ s, applyMat A (f k) := by
  classical
  ext i
  have hsum : ∀ j : Fin M, (∑ k ∈ s, f k) j = ∑ k ∈ s, f k j := by
    intro j
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hsum2 : (∑ k ∈ s, applyMat A (f k)) i = ∑ k ∈ s, applyMat A (f k) i := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum2]
  simp only [applyMat_apply, hsum, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Microscopic mean-field vector field expanded as a pairwise sum over oscillators
(`sec:BF`, Eq. 243):
$-\langle \mathbf{K}\mathbf{m}, \mathbf{x}_j \rangle \mathbf{x}_j + \mathbf{K}\mathbf{m} =
\frac{1}{N}\sum_{k=1}^N \bigl(\mathbf{K}\mathbf{x}_k -
\langle \mathbf{K}\mathbf{x}_k, \mathbf{x}_j \rangle \mathbf{x}_j\bigr)$. -/
theorem microVectorField_applyMat_kuramotoOrderParamVec {𝕜 : Type*} [RCLike 𝕜] {N M : ℕ}
    (K : Matrix (Fin M) (Fin M) 𝕜) (x : Fin N → EuclideanSpace 𝕜 (Fin M)) (j : Fin N) :
    microVectorField (applyMat K (kuramotoOrderParamVec x)) (x j) =
      ((N : 𝕜)⁻¹) • ∑ k : Fin N,
        (applyMat K (x k) - inner 𝕜 (applyMat K (x k)) (x j) • x j) := by
  rw [microVectorField_def, kuramotoOrderParamVec_def, applyMat_smul_vec, applyMat_sum,
    inner_smul_left, sum_inner]
  have hstar : starRingEnd 𝕜 ((N : 𝕜)⁻¹) = (N : 𝕜)⁻¹ := by rw [map_inv₀, map_natCast]
  rw [hstar, neg_smul, neg_add_eq_sub, mul_smul, Finset.sum_smul, ← smul_sub, Finset.smul_sum,
    ← Finset.sum_sub_distrib, Finset.smul_sum]

private lemma applyMat_add_mat {𝕜 : Type*} [RCLike 𝕜] {M : ℕ}
    (A B : Matrix (Fin M) (Fin M) 𝕜) (x : EuclideanSpace 𝕜 (Fin M)) :
    applyMat (A + B) x = applyMat A x + applyMat B x := by
  ext i
  simp [Matrix.add_apply, add_mul, Finset.sum_add_distrib]

private lemma evenCouplingMatrix_add_transpose (p : ℕ) (α : ℝ) :
    evenCouplingMatrix p α + (evenCouplingMatrix p α)ᵀ =
      (2 * Real.cos α) • (1 : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.transpose_apply, evenCouplingMatrix_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one]
    split_ifs <;> ring
  · have hval : i.val ≠ j.val := Fin.val_ne_of_ne hij
    simp only [hij, ↓reduceIte, mul_zero]
    by_cases hdiv : i.val / 2 = j.val / 2
    · have hmod : i.val % 2 ≠ j.val % 2 := by omega
      rcases Nat.mod_two_eq_zero_or_one i.val with hi0 | hi1 <;>
        rcases Nat.mod_two_eq_zero_or_one j.val with hj0 | hj1
      · exact False.elim (hmod (hi0.trans hj0.symm))
      · simp [hdiv, hi0, hj1]
      · simp [hdiv, hi1, hj0]
      · exact False.elim (hmod (hi1.trans hj1.symm))
    · have hdiv' : j.val / 2 ≠ i.val / 2 := Ne.symm hdiv
      simp [hdiv, hdiv']

/-- Quadratic form of the isoclinic block-rotation coupling matrix in even real dimension
$M = 2p$:
$\langle \boldsymbol{\psi}, \mathbf{K}\boldsymbol{\psi} \rangle =
\cos\alpha\,\|\boldsymbol{\psi}\|^2$
(`sec:BF`, line 272). -/
theorem inner_evenCouplingMatrix (p : ℕ) (α : ℝ) (ψ : EuclideanSpace ℝ (Fin (2 * p))) :
    inner ℝ ψ (applyMat (evenCouplingMatrix p α) ψ) = Real.cos α * ‖ψ‖ ^ 2 := by
  have hsymm : inner ℝ ψ (applyMat (evenCouplingMatrix p α) ψ) +
      inner ℝ ψ (applyMat (evenCouplingMatrix p α) ψ) =
      inner ℝ ψ (applyMat (evenCouplingMatrix p α + (evenCouplingMatrix p α)ᵀ) ψ) := by
    have htr : inner ℝ ψ (applyMat (evenCouplingMatrix p α)ᵀ ψ) =
        inner ℝ ψ (applyMat (evenCouplingMatrix p α) ψ) := by
      have hadj := inner_applyMat_left (evenCouplingMatrix p α) ψ ψ
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, real_inner_comm] at hadj
      exact hadj.symm
    rw [applyMat_add_mat, inner_add_right, htr]
  rw [evenCouplingMatrix_add_transpose, applyMat_smul, applyMat_one, inner_smul_right,
    real_inner_self_eq_norm_sq] at hsymm
  linarith

private lemma oddCouplingMatrix_add_transpose (p : ℕ) (α : ℝ) :
    oddCouplingMatrix p α + (oddCouplingMatrix p α)ᵀ =
      Matrix.diagonal (fun i : Fin (2 * p + 1) ↦ if i.val < 2 * p then 2 * Real.cos α else 2) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.transpose_apply, oddCouplingMatrix_apply,
    Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    by_cases hlt : i.val < 2 * p
    · simp only [hlt, and_self, ↓reduceIte]
      split_ifs <;> ring
    · have heq : i.val = 2 * p := by omega
      simp [heq]
      ring
  · have hval : i.val ≠ j.val := Fin.val_ne_of_ne hij
    simp only [hij, ↓reduceIte]
    by_cases hlt : i.val < 2 * p ∧ j.val < 2 * p
    · by_cases hdiv : i.val / 2 = j.val / 2
      · have hmod : i.val % 2 ≠ j.val % 2 := by omega
        rcases Nat.mod_two_eq_zero_or_one i.val with hi0 | hi1 <;>
          rcases Nat.mod_two_eq_zero_or_one j.val with hj0 | hj1
        · exact False.elim (hmod (hi0.trans hj0.symm))
        · simp [hlt, hdiv, hi0, hj1]
        · simp [hlt, hdiv, hi1, hj0]
        · exact False.elim (hmod (hi1.trans hj1.symm))
      · have hdiv' : j.val / 2 ≠ i.val / 2 := Ne.symm hdiv
        simp [hlt, hdiv, hdiv']
    · have hlt' : ¬(j.val < 2 * p ∧ i.val < 2 * p) := fun h ↦ hlt ⟨h.2, h.1⟩
      have heq1 : ¬(i.val = 2 * p ∧ j.val = 2 * p) := fun h ↦ hval (h.1.trans h.2.symm)
      have heq2 : ¬(j.val = 2 * p ∧ i.val = 2 * p) := fun h ↦ hval (h.2.trans h.1.symm)
      simp [hlt, hlt', heq1, heq2]

/-- Quadratic form of the block-rotation coupling matrix in odd real dimension $M = 2p + 1$:
$\langle \boldsymbol{\psi}, \mathbf{K}\boldsymbol{\psi} \rangle =
\cos\alpha\,\|\boldsymbol{\psi}\|^2 + (1 - \cos\alpha)\psi_M^2$
(`sec:BF`, line 277). -/
theorem inner_oddCouplingMatrix (p : ℕ) (α : ℝ) (ψ : EuclideanSpace ℝ (Fin (2 * p + 1))) :
    inner ℝ ψ (applyMat (oddCouplingMatrix p α) ψ) =
      Real.cos α * ‖ψ‖ ^ 2 + (1 - Real.cos α) * ψ ⟨2 * p, Nat.lt_succ_self _⟩ ^ 2 := by
  have hsymm : inner ℝ ψ (applyMat (oddCouplingMatrix p α) ψ) +
      inner ℝ ψ (applyMat (oddCouplingMatrix p α) ψ) =
      inner ℝ ψ (applyMat (oddCouplingMatrix p α + (oddCouplingMatrix p α)ᵀ) ψ) := by
    have htr : inner ℝ ψ (applyMat (oddCouplingMatrix p α)ᵀ ψ) =
        inner ℝ ψ (applyMat (oddCouplingMatrix p α) ψ) := by
      have hadj := inner_applyMat_left (oddCouplingMatrix p α) ψ ψ
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, real_inner_comm] at hadj
      exact hadj.symm
    rw [applyMat_add_mat, inner_add_right, htr]
  rw [oddCouplingMatrix_add_transpose] at hsymm
  have hdiag : inner ℝ ψ
      (applyMat (Matrix.diagonal
        (fun i : Fin (2 * p + 1) ↦ if i.val < 2 * p then 2 * Real.cos α else 2)) ψ) =
      2 * (Real.cos α * ‖ψ‖ ^ 2 + (1 - Real.cos α) * ψ ⟨2 * p, Nat.lt_succ_self _⟩ ^ 2) := by
    simp only [PiLp.inner_apply, applyMat_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, RCLike.inner_apply, conj_trivial]
    have hsplit : (∑ i : Fin (2 * p + 1),
        (if i.val < 2 * p then 2 * Real.cos α * ψ i * ψ i else 2 * ψ i * ψ i)) =
        ∑ i : Fin (2 * p + 1),
          (2 * Real.cos α * ψ i ^ 2 +
            if i = ⟨2 * p, Nat.lt_succ_self _⟩ then 2 * (1 - Real.cos α) * ψ i ^ 2 else 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i = ⟨2 * p, Nat.lt_succ_self _⟩
      · subst hi; simp; ring
      · have hlt : i.val < 2 * p := by
          have : i.val ≠ 2 * p := Fin.val_ne_of_ne hi
          omega
        simp [hlt, hi]; ring
    rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
      EuclideanSpace.real_norm_sq_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  rw [hdiag] at hsymm
  linarith

/-- On the $M$-axis ($\psi_i = 0$ for $i < 2p$), the quadratic form of `oddCouplingMatrix`
equals $\|\boldsymbol{\psi}\|^2$, independent of the phase lag $\alpha$ (`sec:BF`, line 277). -/
theorem inner_oddCouplingMatrix_axis (p : ℕ) (α : ℝ)
    (ψ : EuclideanSpace ℝ (Fin (2 * p + 1)))
    (haxis : ∀ i : Fin (2 * p + 1), i.val < 2 * p → ψ i = 0) :
    inner ℝ ψ (applyMat (oddCouplingMatrix p α) ψ) = ‖ψ‖ ^ 2 := by
  rw [inner_oddCouplingMatrix]
  have hnorm : ‖ψ‖ ^ 2 = ψ ⟨2 * p, Nat.lt_succ_self _⟩ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_eq_single (⟨2 * p, Nat.lt_succ_self _⟩ : Fin (2 * p + 1)) ?_
      (fun h ↦ False.elim (h (Finset.mem_univ _)))
    intro i _ hi
    have hlt : i.val < 2 * p := by
      have : i.val ≠ 2 * p := Fin.val_ne_of_ne hi
      omega
    simp [haxis i hlt]
  rw [hnorm]
  ring

/-- On the orthogonal hyperplane $M^\perp$ ($\psi_M = 0$), the quadratic form of
`oddCouplingMatrix` reduces to $\cos\alpha\,\|\boldsymbol{\psi}\|^2$ (`sec:BF`, line 277). -/
theorem inner_oddCouplingMatrix_perp (p : ℕ) (α : ℝ)
    (ψ : EuclideanSpace ℝ (Fin (2 * p + 1)))
    (hperp : ψ ⟨2 * p, Nat.lt_succ_self _⟩ = 0) :
    inner ℝ ψ (applyMat (oddCouplingMatrix p α) ψ) = Real.cos α * ‖ψ‖ ^ 2 := by
  rw [inner_oddCouplingMatrix, hperp]
  ring

/-- Real part of the Hermitian quadratic form of the complex coupling matrix
$\mathbf{K} = e^{-i\alpha} I_M$ on $\mathbb{C}^M$:
$\mathrm{Re}\langle \boldsymbol{\psi}, \mathbf{K}\boldsymbol{\psi} \rangle =
\cos\alpha\,\|\boldsymbol{\psi}\|^2$
(`sec:BF`, line 286). -/
theorem re_inner_complexCouplingMatrix (M : ℕ) (α : ℝ) (ψ : EuclideanSpace ℂ (Fin M)) :
    (inner ℂ ψ (applyMat (complexCouplingMatrix M α) ψ)).re = Real.cos α * ‖ψ‖ ^ 2 := by
  rw [applyMat_complexCouplingMatrix, inner_smul_right, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hexp : Complex.exp (-Complex.I * (α : ℂ)) = Complex.exp ((-α : ℝ) * Complex.I) := by
    push_cast; ring_nf
  rw [hexp, Complex.exp_ofReal_mul_I_re, Real.cos_neg, mul_comm]

/-- Radial norm-squared derivative along solutions of the single-population real
Watanabe-Strogatz vector field (`eq:one_pop_magnitude_dynamics`):
$\frac{d}{dt}\|\boldsymbol{\psi}\|^2 =
2 h(\|\boldsymbol{\psi}\|^2, M)(1 - \|\boldsymbol{\psi}\|^2)
\langle \boldsymbol{\psi}, \mathbf{K}\boldsymbol{\psi}\rangle$. -/
theorem hasDerivAt_norm_sq_wsVectorFieldReal {M : ℕ}
    {K : Matrix (Fin M) (Fin M) ℝ} {ψ : ℝ → EuclideanSpace ℝ (Fin M)}
    {ψ₀ : EuclideanSpace ℝ (Fin M)} {t : ℝ}
    (hψt : ψ t = ψ₀)
    (hψ : HasDerivAt ψ (wsVectorFieldReal K ψ₀) t) :
    HasDerivAt (fun s : ℝ ↦ ‖ψ s‖ ^ 2)
      (2 * realOrderScale (‖ψ₀‖ ^ 2) M * (1 - ‖ψ₀‖ ^ 2) *
        inner ℝ ψ₀ (applyMat K ψ₀)) t := by
  have hnsq := hψ.norm_sq
  rw [hψt] at hnsq
  convert hnsq using 1
  rw [wsVectorFieldReal_def, microVectorField_def, inner_smul_right, inner_add_right,
    inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm (applyMat K ψ₀) ψ₀]
  ring

/-- Radial norm-squared derivative in even real dimension $M = 2p$ (`sec:BF`, Eq. 274). -/
theorem hasDerivAt_norm_sq_wsVectorFieldReal_even {p : ℕ} {α t : ℝ}
    {ψ : ℝ → EuclideanSpace ℝ (Fin (2 * p))} {ψ₀ : EuclideanSpace ℝ (Fin (2 * p))}
    (hψt : ψ t = ψ₀)
    (hψ : HasDerivAt ψ (wsVectorFieldReal (evenCouplingMatrix p α) ψ₀) t) :
    HasDerivAt (fun s : ℝ ↦ ‖ψ s‖ ^ 2)
      (2 * realOrderScale (‖ψ₀‖ ^ 2) (2 * p) * (1 - ‖ψ₀‖ ^ 2) * ‖ψ₀‖ ^ 2 * Real.cos α) t := by
  have h := hasDerivAt_norm_sq_wsVectorFieldReal hψt hψ
  rw [inner_evenCouplingMatrix] at h
  convert h using 1
  ring

/-- Radial norm-squared derivative in odd real dimension $M = 2p + 1$ along the $M$-axis
(`sec:BF`, line 277). -/
theorem hasDerivAt_norm_sq_wsVectorFieldReal_odd_axis {p : ℕ} {α t : ℝ}
    {ψ : ℝ → EuclideanSpace ℝ (Fin (2 * p + 1))} {ψ₀ : EuclideanSpace ℝ (Fin (2 * p + 1))}
    (hψt : ψ t = ψ₀)
    (haxis : ∀ i : Fin (2 * p + 1), i.val < 2 * p → ψ₀ i = 0)
    (hψ : HasDerivAt ψ (wsVectorFieldReal (oddCouplingMatrix p α) ψ₀) t) :
    HasDerivAt (fun s : ℝ ↦ ‖ψ s‖ ^ 2)
      (2 * realOrderScale (‖ψ₀‖ ^ 2) (2 * p + 1) * (1 - ‖ψ₀‖ ^ 2) * ‖ψ₀‖ ^ 2) t := by
  have h := hasDerivAt_norm_sq_wsVectorFieldReal hψt hψ
  rw [inner_oddCouplingMatrix_axis p α ψ₀ haxis] at h
  exact h

/-- Radial norm-squared derivative in odd real dimension $M = 2p + 1$ on the orthogonal
hyperplane $M^\perp$ (`sec:BF`, line 277). -/
theorem hasDerivAt_norm_sq_wsVectorFieldReal_odd_perp {p : ℕ} {α t : ℝ}
    {ψ : ℝ → EuclideanSpace ℝ (Fin (2 * p + 1))} {ψ₀ : EuclideanSpace ℝ (Fin (2 * p + 1))}
    (hψt : ψ t = ψ₀)
    (hperp : ψ₀ ⟨2 * p, Nat.lt_succ_self _⟩ = 0)
    (hψ : HasDerivAt ψ (wsVectorFieldReal (oddCouplingMatrix p α) ψ₀) t) :
    HasDerivAt (fun s : ℝ ↦ ‖ψ s‖ ^ 2)
      (2 * realOrderScale (‖ψ₀‖ ^ 2) (2 * p + 1) * (1 - ‖ψ₀‖ ^ 2) * ‖ψ₀‖ ^ 2 * Real.cos α) t := by
  have h := hasDerivAt_norm_sq_wsVectorFieldReal hψt hψ
  rw [inner_oddCouplingMatrix_perp p α ψ₀ hperp] at h
  convert h using 1
  ring

/-- Radial norm-squared derivative along solutions of the single-population complex
Watanabe-Strogatz vector field (`sec:BF`, Eq. 286). -/
theorem hasDerivAt_norm_sq_wsVectorFieldComplex {M : ℕ} {α t : ℝ}
    {ψ : ℝ → EuclideanSpace ℂ (Fin M)} {ψ₀ : EuclideanSpace ℂ (Fin M)}
    (hψt : ψ t = ψ₀)
    (hψ : HasDerivAt ψ (wsVectorFieldComplex α ψ₀) t) :
    HasDerivAt (fun s : ℝ ↦ ‖ψ s‖ ^ 2)
      (2 * (1 - ‖ψ₀‖ ^ 2) * ‖ψ₀‖ ^ 2 * Real.cos α) t := by
  have hnsq := hψ.norm_sq
  rw [hψt] at hnsq
  convert hnsq using 1
  have hconj : (inner ℂ (applyMat (complexCouplingMatrix M α) ψ₀) ψ₀).re =
      (inner ℂ ψ₀ (applyMat (complexCouplingMatrix M α) ψ₀)).re := by
    rw [← inner_conj_symm, Complex.conj_re]
  rw [wsVectorFieldComplex_def, microVectorField_def, real_inner_eq_re_inner,
    inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
    RCLike.re_to_complex, RCLike.ofReal_eq_complex_ofReal, Complex.add_re, neg_mul,
    Complex.neg_re, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, hconj, re_inner_complexCouplingMatrix]
  ring

private lemma ascPochhammer_eval_pos {x : ℝ} (hx : 0 < x) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by positivity)

private lemma hypergeometric_realOrderScale_term_nonneg {M : ℕ} (hM : 2 ≤ M)
    {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    0 ≤ ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (1 / 2 : ℝ) *
      (ascPochhammer ℝ n).eval (1 : ℝ) *
      ((ascPochhammer ℝ n).eval (((M : ℝ) + 2) / 2))⁻¹) * s ^ n := by
  have hM' : (0 : ℝ) < ((M : ℝ) + 2) / 2 := by
    have : (2 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM
    linarith
  have h1 := ascPochhammer_eval_pos (by norm_num : (0 : ℝ) < 1 / 2) n
  have h2 := ascPochhammer_eval_pos zero_lt_one n
  have h3 := ascPochhammer_eval_pos hM' n
  have hfac : (0 : ℝ) ≤ (n.factorial : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hfac h1.le) h2.le) (inv_nonneg.mpr h3.le))
    (pow_nonneg hs n)

private lemma summable_hypergeometric_realOrderScale {M : ℕ} (hM : 2 ≤ M)
    {s : ℝ} (hs : ‖s‖ < 1) :
    Summable (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (1 / 2 : ℝ) *
      (ascPochhammer ℝ n).eval (1 : ℝ) *
      ((ascPochhammer ℝ n).eval (((M : ℝ) + 2) / 2))⁻¹) * s ^ n) := by
  have hrad :
      (ordinaryHypergeometricSeries ℝ (1 / 2 : ℝ) (1 : ℝ) (((M : ℝ) + 2) / 2)).radius = 1 := by
    refine ordinaryHypergeometricSeries_radius_eq_one ℝ _ _ _ fun k ↦ ⟨?_, ?_, ?_⟩
    · linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
    · linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
    · have : (2 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM
      linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
  have hball : s ∈ Metric.eball (0 : ℝ)
      (ordinaryHypergeometricSeries ℝ (1 / 2 : ℝ) (1 : ℝ) (((M : ℝ) + 2) / 2)).radius := by
    rw [hrad, Metric.mem_eball, edist_zero_right, ← ofReal_norm]
    exact ENNReal.ofReal_lt_one.mpr hs
  have hsum :=
    ((ordinaryHypergeometricSeries ℝ (1 / 2 : ℝ) (1 : ℝ)
      (((M : ℝ) + 2) / 2)).hasSum hball).summable
  have heq : (fun n : ℕ ↦
      ordinaryHypergeometricSeries ℝ (1 / 2 : ℝ) (1 : ℝ) (((M : ℝ) + 2) / 2) n fun _ ↦ s) =
      fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (1 / 2 : ℝ) *
        (ascPochhammer ℝ n).eval (1 : ℝ) *
        ((ascPochhammer ℝ n).eval (((M : ℝ) + 2) / 2))⁻¹) * s ^ n := by
    funext n
    rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul]
  rwa [heq] at hsum

/-- Tanaka's hypergeometric scaling factor $h(s, M)$ is strictly positive for all dimensions
$M \ge 2$ and all $s \in [0, 1)$ (`eq:order_real`, `sec:BF`). -/
theorem realOrderScale_pos {M : ℕ} (hM : 2 ≤ M) {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    0 < realOrderScale s M := by
  have hM_cast : (2 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM
  have hpref : 0 < ((M : ℝ) - 1) / (M : ℝ) := div_pos (by linarith) (by linarith)
  rw [realOrderScale_def, ordinaryHypergeometric, ordinaryHypergeometric_sum_eq]
  have hnorm : ‖s‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact hs.2
  have hsum := summable_hypergeometric_realOrderScale hM hnorm
  have hterm0 : (0 : ℝ) <
      (((0 : ℕ).factorial : ℝ)⁻¹ * (ascPochhammer ℝ 0).eval (1 / 2 : ℝ) *
        (ascPochhammer ℝ 0).eval (1 : ℝ) *
        ((ascPochhammer ℝ 0).eval (((M : ℝ) + 2) / 2))⁻¹) * s ^ 0 := by simp
  have htsum_pos : 0 < ∑' n : ℕ,
      (((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (1 / 2 : ℝ) *
        (ascPochhammer ℝ n).eval (1 : ℝ) *
        ((ascPochhammer ℝ n).eval (((M : ℝ) + 2) / 2))⁻¹) • s ^ n) := by
    simp only [smul_eq_mul]
    exact hsum.tsum_pos (hypergeometric_realOrderScale_term_nonneg hM hs.1) 0 hterm0
  exact mul_pos hpref htsum_pos

/-- Below the Benjamin-Feir threshold ($\alpha \in (0, \pi / 2)$), the radial growth rate
$2 h(r^2, M)(1 - r^2) r^2 \cos\alpha$ is strictly positive for $r \in (0, 1)$ and $M \ge 2$,
destabilizing the incoherent state $r = 0$ and stabilizing synchronization $r = 1$ (`sec:BF`). -/
theorem radialGrowth_pos_below_bf {M : ℕ} (hM : 2 ≤ M)
    {r α : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hα : α ∈ Set.Ioo 0 (Real.pi / 2)) :
    0 < 2 * realOrderScale (r ^ 2) M * (1 - r ^ 2) * r ^ 2 * Real.cos α := by
  have hh := realOrderScale_pos hM ⟨sq_nonneg r, by nlinarith [hr.1, hr.2]⟩
  have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
  have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr.1
  positivity

/-- Above the Benjamin-Feir threshold ($\alpha \in (\pi / 2, \pi)$), the radial growth rate
$2 h(r^2, M)(1 - r^2) r^2 \cos\alpha$ is strictly negative for $r \in (0, 1)$ and $M \ge 2$,
reversing stability across $\alpha_{\mathrm{BF}} = \pi / 2$ (`sec:BF`). -/
theorem radialGrowth_neg_above_bf {M : ℕ} (hM : 2 ≤ M)
    {r α : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hα : α ∈ Set.Ioo (Real.pi / 2) Real.pi) :
    2 * realOrderScale (r ^ 2) M * (1 - r ^ 2) * r ^ 2 * Real.cos α < 0 := by
  have hh := realOrderScale_pos hM ⟨sq_nonneg r, by nlinarith [hr.1, hr.2]⟩
  have hcos : Real.cos α < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hα.1 (by linarith [hα.2, Real.pi_pos])
  have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr.1
  have hpos : 0 < 2 * realOrderScale (r ^ 2) M * (1 - r ^ 2) * r ^ 2 := by positivity
  nlinarith

/-- Exactly at the Benjamin-Feir point $\alpha_{\mathrm{BF}} = \pi / 2$, the radial growth rate
vanishes identically (`sec:BF`). -/
theorem radialGrowth_zero_at_bf (M : ℕ) (r : ℝ) :
    2 * realOrderScale (r ^ 2) M * (1 - r ^ 2) * r ^ 2 * Real.cos (Real.pi / 2) = 0 := by
  simp

/-- In complex space $\mathbb{C}^M$, below the Benjamin-Feir threshold ($\alpha \in (0, \pi / 2)$),
the radial growth rate $2(1 - r^2)r^2\cos\alpha$ is strictly positive for $r \in (0, 1)$,
stabilizing the synchronized state $r = 1$ (`sec:BF`, lines 286–287). -/
theorem complex_radialGrowth_pos_below_bf {r α : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hα : α ∈ Set.Ioo 0 (Real.pi / 2)) :
    0 < 2 * (1 - r ^ 2) * r ^ 2 * Real.cos α := by
  have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
  have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr.1
  positivity

/-- In complex space $\mathbb{C}^M$, above the Benjamin-Feir threshold
($\alpha \in (\pi / 2, \pi)$), the radial growth rate $2(1 - r^2)r^2\cos\alpha$ is strictly
negative for $r \in (0, 1)$, destabilizing synchronization (`sec:BF`, lines 286–287). -/
theorem complex_radialGrowth_neg_above_bf {r α : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hα : α ∈ Set.Ioo (Real.pi / 2) Real.pi) :
    2 * (1 - r ^ 2) * r ^ 2 * Real.cos α < 0 := by
  have hcos : Real.cos α < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hα.1 (by linarith [hα.2, Real.pi_pos])
  have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr.1
  have hpos : 0 < 2 * (1 - r ^ 2) * r ^ 2 := by positivity
  nlinarith

/-- In complex space $\mathbb{C}^M$, at the Benjamin-Feir threshold
$\alpha_{\mathrm{BF}} = \pi / 2$, the radial growth rate $2(1 - r^2)r^2\cos\alpha$ vanishes
(`sec:BF`, lines 286–287). -/
theorem complex_radialGrowth_zero_at_bf (r : ℝ) :
    2 * (1 - r ^ 2) * r ^ 2 * Real.cos (Real.pi / 2) = 0 := by
  simp

/-! ### Section 3: 3D Benjamin-Feir Stability Analysis (`append:3d_Benjamin`) -/

private lemma realOrderScale_three_coeff (n : ℕ) :
    (2 / 3 : ℝ) * ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (1 / 2 : ℝ) *
      (ascPochhammer ℝ n).eval (1 : ℝ) *
      ((ascPochhammer ℝ n).eval (((3 : ℕ) + 2 : ℝ) / 2))⁻¹) =
      2 / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hden1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    have hden3 : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
    have hden5 : (2 * (n : ℝ) + 5) ≠ 0 := by positivity
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      ascPochhammer_succ_eval, mul_inv_rev]
    calc
      (2 / 3 : ℝ) * ((n.factorial : ℝ)⁻¹ * ((n : ℝ) + 1)⁻¹ *
          ((ascPochhammer ℝ n).eval (1 / 2 : ℝ) * (1 / 2 + (n : ℝ))) *
          ((ascPochhammer ℝ n).eval (1 : ℝ) * (1 + (n : ℝ))) *
          ((((3 : ℕ) + 2 : ℝ) / 2 + (n : ℝ))⁻¹ *
            ((ascPochhammer ℝ n).eval (((3 : ℕ) + 2 : ℝ) / 2))⁻¹))
        = ((2 / 3 : ℝ) * ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (1 / 2 : ℝ) *
            (ascPochhammer ℝ n).eval (1 : ℝ) *
            ((ascPochhammer ℝ n).eval (((3 : ℕ) + 2 : ℝ) / 2))⁻¹)) *
          (((n : ℝ) + 1)⁻¹ * (1 / 2 + (n : ℝ)) * (1 + (n : ℝ)) *
            (((3 : ℕ) + 2 : ℝ) / 2 + (n : ℝ))⁻¹) := by ring
      _ = (2 / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3))) *
          (((n : ℝ) + 1)⁻¹ * (1 / 2 + (n : ℝ)) * (1 + (n : ℝ)) *
            (((3 : ℕ) + 2 : ℝ) / 2 + (n : ℝ))⁻¹) := by rw [ih]
      _ = 2 / ((2 * ((n : ℝ) + 1) + 1) * (2 * ((n : ℝ) + 1) + 3)) := by
          field_simp [hden1, hden3, hden5, hn1]
          ring

private lemma hasSum_artanh {r : ℝ} (hr : |r| < 1) :
    HasSum (fun n : ℕ ↦ r ^ (2 * n + 1) / (2 * (n : ℝ) + 1)) (Real.artanh r) := by
  have h1 := Real.hasSum_pow_div_log_of_abs_lt_one hr
  have h2 := Real.hasSum_pow_div_log_of_abs_lt_one (by simpa using hr : |-r| < 1)
  have hdiff := (h1.sub h2).div_const 2
  have hart : (-Real.log (1 - r) - -Real.log (1 - -r)) / 2 = Real.artanh r := by
    have h1r : 1 - -r = 1 + r := by ring
    have hlo : 0 < 1 - r := by linarith [(abs_lt.mp hr).2]
    have hhi : 0 < 1 + r := by linarith [(abs_lt.mp hr).1]
    rw [h1r, Real.artanh_eq_half_log ⟨by linarith, by linarith⟩, Real.log_div hhi.ne' hlo.ne']
    ring
  rw [hart] at hdiff
  let f : ℕ → ℝ := fun n ↦ (r ^ (n + 1) / ((n : ℝ) + 1) - (-r) ^ (n + 1) / ((n : ℝ) + 1)) / 2
  let g : ℕ → ℝ := fun k ↦ r ^ (2 * k + 1) / (2 * (k : ℝ) + 1)
  have hfg_even : ∀ k : ℕ, f (2 * k) = g k := fun k ↦ by
    have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
    simp only [f, g, Nat.cast_mul, Nat.cast_ofNat, hodd.neg_pow]
    ring
  refine (hasSum_iff_hasSum_of_ne_zero_bij (fun k : Function.support g ↦ 2 * k.1)
    (fun k₁ k₂ hk ↦ Subtype.ext (by dsimp at hk; omega)) ?_ (fun k ↦ hfg_even k.1)).mp hdiff
  intro n hn
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk_eq : n = 2 * k := by omega
    have hgk : k ∈ Function.support g :=
      Function.mem_support.mpr (by rw [← hfg_even, ← hk_eq]; exact Function.mem_support.mp hn)
    exact ⟨⟨k, hgk⟩, hk_eq.symm⟩
  · exfalso
    apply Function.mem_support.mp hn
    have heven : Even (n + 1) := ⟨k + 1, by omega⟩
    dsimp [f]
    simp only [heven.neg_pow, sub_self, zero_div]

/-- Closed-form expression for Tanaka's scaling function in three real dimensions ($M = 3$):
$h(r^2, 3) = \frac{r - (1 - r^2)\,\mathrm{artanh}(r)}{r^3}$ for $r \in (0, 1)$
(`append:3d_Benjamin`, line 617). -/
theorem realOrderScale_three_eq {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    realOrderScale (r ^ 2) 3 = (r - (1 - r ^ 2) * Real.artanh r) / r ^ 3 := by
  have hr_abs : |r| < 1 := abs_lt.mpr ⟨by linarith [hr.1], hr.2⟩
  have hr2_norm : ‖r ^ 2‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]
    nlinarith [hr.1, hr.2]
  have hsum_h := summable_hypergeometric_realOrderScale (by norm_num : 2 ≤ 3) hr2_norm
  have hpref : (((3 : ℕ) : ℝ) - 1) / (3 : ℕ) = 2 / 3 := by norm_num
  have hlhs : realOrderScale (r ^ 2) 3 =
      ∑' n : ℕ, (2 / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3))) * (r ^ 2) ^ n := by
    rw [realOrderScale_def, ordinaryHypergeometric, ordinaryHypergeometric_sum_eq, hpref]
    simp only [smul_eq_mul]
    rw [← hsum_h.tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [← mul_assoc, realOrderScale_three_coeff n]
  have hart := hasSum_artanh hr_abs
  have hart_tail : HasSum (fun n : ℕ ↦ r ^ (2 * n + 3) / (2 * (n : ℝ) + 3))
      (Real.artanh r - r) := by
    have h0 := (hasSum_nat_add_iff' 1).mpr hart
    convert h0 using 1
    · funext n
      push_cast
      ring_nf
    · simp
  have hart_mul : HasSum (fun n : ℕ ↦ r ^ (2 * n + 3) / (2 * (n : ℝ) + 1))
      (r ^ 2 * Real.artanh r) := by
    convert hart.mul_left (r ^ 2) using 1
    funext n
    have hpow : r ^ (2 * n + 3) = r ^ 2 * r ^ (2 * n + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, mul_div_assoc]
  have hrhs_sum : HasSum
      (fun n : ℕ ↦ (2 / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3))) * r ^ (2 * n + 3))
      (r - (1 - r ^ 2) * Real.artanh r) := by
    convert hart_mul.sub hart_tail using 1
    · funext n
      have h1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
      have h3 : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
      field_simp [h1, h3]; ring
    · ring
  have hr3_ne : r ^ 3 ≠ 0 := pow_ne_zero 3 hr.1.ne'
  have hrhs : (r - (1 - r ^ 2) * Real.artanh r) / r ^ 3 =
      ∑' n : ℕ, (2 / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3))) * (r ^ 2) ^ n := by
    rw [← (hrhs_sum.div_const (r ^ 3)).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    have hpow : r ^ (2 * n + 3) = r ^ 3 * (r ^ 2) ^ n := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [hpow, mul_div_assoc, mul_div_cancel_left₀ _ hr3_ne]
  rw [hlhs, hrhs]

/-- As $r \to 1^-$, Tanaka's three-dimensional scaling factor $h(r^2, 3)$ converges to $1$
(`append:3d_Benjamin`, line 617). -/
theorem tendsto_realOrderScale_three_nhdsLT_one :
    Filter.Tendsto (fun r : ℝ ↦ realOrderScale (r ^ 2) 3)
      (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
  have hev : (fun r : ℝ ↦ realOrderScale (r ^ 2) 3) =ᶠ[nhdsWithin 1 (Set.Iio 1)]
      fun r : ℝ ↦ (r - (1 - r ^ 2) * Real.artanh r) / r ^ 3 := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact realOrderScale_three_eq hr
  rw [tendsto_congr' hev]
  have hid : Tendsto (fun r : ℝ ↦ r) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have hone : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) :=
    tendsto_const_nhds
  have hlog1 : Tendsto (fun r : ℝ ↦ (1 - r ^ 2) * Real.log (1 + r))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    have hcont : ContinuousAt (fun r : ℝ ↦ (1 - r ^ 2) * Real.log (1 + r)) 1 := by
      fun_prop (disch := norm_num)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlog2 : Tendsto (fun r : ℝ ↦ (1 - r ^ 2) * Real.log (1 - r))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    have hmul : Tendsto (fun r : ℝ ↦ (1 - r) * Real.log (1 - r))
        (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
      have hsub : Tendsto (fun r : ℝ ↦ 1 - r) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
        simpa using hone.sub hid
      simpa [Function.comp_def] using (Real.continuous_mul_log.tendsto 0).comp hsub
    have hfac : Tendsto (fun r : ℝ ↦ (1 + r) * ((1 - r) * Real.log (1 - r)))
        (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
      have h1p : Tendsto (fun r : ℝ ↦ 1 + r) (nhdsWithin 1 (Set.Iio 1)) (nhds 2) := by
        simpa [one_add_one_eq_two] using hone.add hid
      simpa using h1p.mul hmul
    convert hfac using 1
    funext r
    ring
  have hart_term : Tendsto (fun r : ℝ ↦ (1 - r ^ 2) * Real.artanh r)
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    have hev2 : (fun r : ℝ ↦ (1 - r ^ 2) * Real.artanh r) =ᶠ[nhdsWithin 1 (Set.Iio 1)]
        fun r : ℝ ↦ (1 / 2 : ℝ) * ((1 - r ^ 2) * Real.log (1 + r) -
          (1 - r ^ 2) * Real.log (1 - r)) := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      rw [Real.artanh_eq_half_log ⟨by linarith [hr.1], by linarith [hr.2]⟩,
        Real.log_div (by linarith [hr.1]) (by linarith [hr.2])]
      ring
    rw [tendsto_congr' hev2]
    simpa using (hlog1.sub hlog2).const_mul (1 / 2 : ℝ)
  have hnum : Tendsto (fun r : ℝ ↦ r - (1 - r ^ 2) * Real.artanh r)
      (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by simpa using hid.sub hart_term
  have hden : Tendsto (fun r : ℝ ↦ r ^ 3) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
    simpa using hid.pow 3
  simpa [Pi.div_def] using hnum.div hden one_ne_zero

/-- Limiting $r \to 1^-$ vector field
$F_{\mathrm{lim}}(\boldsymbol{\psi}) = -\langle \mathbf{K}\boldsymbol{\psi},
\boldsymbol{\psi}\rangle\boldsymbol{\psi} + \mathbf{K}\boldsymbol{\psi}$
in three real dimensions with coupling matrix `oddCouplingMatrix 1 α`
(`append:3d_Benjamin`, line 617). -/
@[expose] noncomputable def limitField3D (α : ℝ) (ψ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  microVectorField (applyMat (oddCouplingMatrix 1 α) ψ) ψ

/-- Definitional unfolding of `limitField3D`. -/
theorem limitField3D_def (α : ℝ) (ψ : EuclideanSpace ℝ (Fin 3)) :
    limitField3D α ψ = microVectorField (applyMat (oddCouplingMatrix 1 α) ψ) ψ :=
  rfl

/-- Polar vector $(0, 0, \sigma) \in \mathbb{R}^3$ along the $M$-axis (`append:3d_Benjamin`). -/
@[expose] noncomputable def pole3D (σ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 0, σ]

/-- Definitional unfolding of `pole3D`. -/
theorem pole3D_def (σ : ℝ) :
    pole3D σ = WithLp.toLp 2 ![0, 0, σ] :=
  rfl

/-- Coordinate evaluation of `pole3D`. -/
@[simp]
theorem pole3D_apply (σ : ℝ) (i : Fin 3) :
    pole3D σ i = (![0, 0, σ] : Fin 3 → ℝ) i :=
  rfl

/-- Jacobian matrix of `limitField3D α` at the north and south poles $(0, 0, \pm 1)$
(`append:3d_Benjamin`, Eq. 619). -/
@[expose] noncomputable def poleJacobian3D (α : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then Real.cos α - 1 else if j = 1 then -Real.sin α else 0)
    else if i = 1 then (if j = 0 then Real.sin α else if j = 1 then Real.cos α - 1 else 0)
    else (if j = 2 then -2 else 0)

/-- Definitional unfolding of `poleJacobian3D`. -/
theorem poleJacobian3D_def (α : ℝ) :
    poleJacobian3D α = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then Real.cos α - 1 else if j = 1 then -Real.sin α else 0)
      else if i = 1 then (if j = 0 then Real.sin α else if j = 1 then Real.cos α - 1 else 0)
      else (if j = 2 then -2 else 0) :=
  rfl

/-- Entry evaluation of `poleJacobian3D`. -/
@[simp]
theorem poleJacobian3D_apply (α : ℝ) (i j : Fin 3) :
    poleJacobian3D α i j =
      if i = 0 then (if j = 0 then Real.cos α - 1 else if j = 1 then -Real.sin α else 0)
      else if i = 1 then (if j = 0 then Real.sin α else if j = 1 then Real.cos α - 1 else 0)
      else (if j = 2 then -2 else 0) :=
  rfl

private lemma applyMat_oddCouplingMatrix_one (α : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    applyMat (oddCouplingMatrix 1 α) v =
      WithLp.toLp 2 ![Real.cos α * v 0 - Real.sin α * v 1,
        Real.sin α * v 0 + Real.cos α * v 1, v 2] := by
  ext i
  fin_cases i
  · simp [Fin.sum_univ_three, oddCouplingMatrix_apply]
    ring
  · simp [Fin.sum_univ_three, oddCouplingMatrix_apply]
  · simp [Fin.sum_univ_three, oddCouplingMatrix_apply]

private lemma limitField3D_apply_coords (α : ℝ) (ψ : EuclideanSpace ℝ (Fin 3)) :
    limitField3D α ψ =
      WithLp.toLp 2
        ![-(Real.cos α * (ψ 0 ^ 2 + ψ 1 ^ 2) + ψ 2 ^ 2) * ψ 0 +
            (Real.cos α * ψ 0 - Real.sin α * ψ 1),
          -(Real.cos α * (ψ 0 ^ 2 + ψ 1 ^ 2) + ψ 2 ^ 2) * ψ 1 +
            (Real.sin α * ψ 0 + Real.cos α * ψ 1),
          -(Real.cos α * (ψ 0 ^ 2 + ψ 1 ^ 2) + ψ 2 ^ 2) * ψ 2 + ψ 2] := by
  ext i
  have hinner : inner ℝ (applyMat (oddCouplingMatrix 1 α) ψ) ψ =
      Real.cos α * (ψ 0 ^ 2 + ψ 1 ^ 2) + ψ 2 ^ 2 := by
    rw [applyMat_oddCouplingMatrix_one, PiLp.inner_apply, Fin.sum_univ_three]
    simp [RCLike.inner_apply, conj_trivial]
    ring
  rw [limitField3D_def, microVectorField_def, hinner, applyMat_oddCouplingMatrix_one]
  fin_cases i <;> simp

/-- Both the north pole $(0, 0, 1)$ and the south pole $(0, 0, -1)$ ($\sigma^2 = 1$) are
equilibria of the limiting 3D vector field `limitField3D` (`append:3d_Benjamin`, line 617). -/
theorem limitField3D_pole_eq_zero (α : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    limitField3D α (pole3D σ) = 0 := by
  rw [limitField3D_apply_coords]
  ext i
  fin_cases i <;> simp [hσ]

/-- Directional derivative of `limitField3D α` at either polar equilibrium $(0, 0, \pm 1)$
($\sigma^2 = 1$) is given by `poleJacobian3D α` (`append:3d_Benjamin`, Eq. 619). -/
theorem hasDerivAt_limitField3D_pole (α : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1)
    (v : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun t : ℝ ↦ limitField3D α (pole3D σ + t • v))
      (applyMat (poleJacobian3D α) v) 0 := by
  let K : Matrix (Fin 3) (Fin 3) ℝ := oddCouplingMatrix 1 α
  let x : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ pole3D σ + t • v
  have hx0 : x 0 = pole3D σ := by simp [x]
  have hx : HasDerivAt x v 0 := by
    simpa [x] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (pole3D σ)
  have hKx : HasDerivAt (fun t : ℝ ↦ applyMat K (x t)) (applyMat K v) 0 := by
    have hlin : (fun t : ℝ ↦ applyMat K (x t)) =
        fun t : ℝ ↦ applyMat K (pole3D σ) + t • applyMat K v := by
      funext t
      simp [x]
    rw [hlin]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (applyMat K v)).const_add
      (applyMat K (pole3D σ))
  have hinner : HasDerivAt (fun t : ℝ ↦ inner ℝ (applyMat K (x t)) (x t))
      (inner ℝ (applyMat K (pole3D σ)) v + inner ℝ (applyMat K v) (pole3D σ)) 0 := by
    convert hKx.inner ℝ hx using 2 <;> simp [hx0]
  have hprod : HasDerivAt (fun t : ℝ ↦ (inner ℝ (applyMat K (x t)) (x t)) • x t)
      ((inner ℝ (applyMat K (pole3D σ)) (pole3D σ)) • v +
        (inner ℝ (applyMat K (pole3D σ)) v + inner ℝ (applyMat K v) (pole3D σ)) • pole3D σ) 0 := by
    convert hinner.smul hx using 2 <;> simp [hx0]
  have hfield : (fun t : ℝ ↦ limitField3D α (pole3D σ + t • v)) =
      fun t : ℝ ↦ -((inner ℝ (applyMat K (x t)) (x t)) • x t) + applyMat K (x t) := by
    funext t
    dsimp [K, x]
    rw [limitField3D_def, microVectorField_def, neg_smul]
  rw [hfield]
  convert hprod.neg.add hKx using 1
  ext i
  fin_cases i
  · suffices (Real.cos α - 1) * v.ofLp 0 + -(Real.sin α * v.ofLp 1) =
        -(σ ^ 2 * v.ofLp 0) + (Real.cos α * v.ofLp 0 - Real.sin α * v.ofLp 1) by
      simpa [K, applyMat_oddCouplingMatrix_one, PiLp.inner_apply, Fin.sum_univ_three]
    rw [hσ]; ring
  · suffices Real.sin α * v.ofLp 0 + (Real.cos α - 1) * v.ofLp 1 =
        -(σ ^ 2 * v.ofLp 1) + (Real.sin α * v.ofLp 0 + Real.cos α * v.ofLp 1) by
      simpa [K, applyMat_oddCouplingMatrix_one, PiLp.inner_apply, Fin.sum_univ_three]
    rw [hσ]; ring
  · suffices -(2 * v.ofLp 2) =
        -((v.ofLp 2 * σ + σ * v.ofLp 2) * σ) + -(σ ^ 2 * v.ofLp 2) + v.ofLp 2 by
      simpa [K, applyMat_oddCouplingMatrix_one, PiLp.inner_apply, Fin.sum_univ_three]
    ring_nf; rw [hσ]; ring

/-- Characteristic polynomial of the polar Jacobian matrix `poleJacobian3D α`:
$\det(\lambda I_3 - J) = (\lambda + 2)\bigl((\lambda + 1 - \cos\alpha)^2 + \sin^2\alpha\bigr)$
(`append:3d_Benjamin`, lines 619–624). -/
theorem poleJacobian3D_charpoly (α : ℝ) :
    (poleJacobian3D α).charpoly =
      (Polynomial.X + Polynomial.C 2) *
        ((Polynomial.X + Polynomial.C (1 - Real.cos α)) ^ 2 + Polynomial.C (Real.sin α ^ 2)) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply,
    Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 3) ≠ 1),
    Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 3) ≠ 2),
    Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 3) ≠ 0),
    Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 3) ≠ 2),
    Matrix.diagonal_apply_ne _ (by decide : (2 : Fin 3) ≠ 0),
    Matrix.diagonal_apply_ne _ (by decide : (2 : Fin 3) ≠ 1),
    poleJacobian3D_apply, ↓reduceIte, Fin.reduceEq, one_ne_zero, zero_sub,
    map_sub, map_neg, map_zero, sub_zero, map_one, map_pow]
  ring

/-- Complex factorization of the polar Jacobian characteristic polynomial exhibiting its
three eigenvalues $\lambda_1 = -2$ and $\lambda_\pm = -1 + e^{\pm i\alpha}$
(`append:3d_Benjamin`, line 624). -/
theorem poleJacobian3D_charpoly_complex (α : ℝ) :
    ((poleJacobian3D α).map (algebraMap ℝ ℂ)).charpoly =
      (Polynomial.X - Polynomial.C (-2 : ℂ)) *
        (Polynomial.X - Polynomial.C (-1 + Complex.exp (Complex.I * (α : ℂ)))) *
        (Polynomial.X - Polynomial.C (-1 + Complex.exp (-Complex.I * (α : ℂ)))) := by
  have hreal_quad :
      ((Polynomial.X + Polynomial.C (1 - Real.cos α)) ^ 2 + Polynomial.C (Real.sin α ^ 2)) =
        Polynomial.X ^ 2 + Polynomial.C (2 * (1 - Real.cos α)) * Polynomial.X +
          Polynomial.C (2 - 2 * Real.cos α) := by
    have htrig : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
    have hc1 : Polynomial.C (2 * (1 - Real.cos α)) =
        (2 : Polynomial ℝ) * Polynomial.C (1 - Real.cos α) := by rw [map_mul, map_ofNat]
    have hc2 : Polynomial.C (2 - 2 * Real.cos α) =
        Polynomial.C (1 - Real.cos α) ^ 2 + Polynomial.C (Real.sin α ^ 2) := by
      rw [← map_pow, ← map_add]
      congr 1
      linear_combination -htrig
    rw [hc1, hc2]; ring
  have hmap : ((poleJacobian3D α).map (algebraMap ℝ ℂ)).charpoly =
      (poleJacobian3D α).charpoly.map (algebraMap ℝ ℂ) := by
    rw [Matrix.charpoly, Matrix.charpoly]
    have hcm : ((poleJacobian3D α).map (algebraMap ℝ ℂ)).charmatrix =
        (poleJacobian3D α).charmatrix.map (Polynomial.mapRingHom (algebraMap ℝ ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Matrix.charmatrix_apply_eq]
      · simp [Matrix.charmatrix_apply, Matrix.diagonal_apply_ne _ hij]
    rw [hcm]
    exact (RingHom.map_det (Polynomial.mapRingHom (algebraMap ℝ ℂ))
      (poleJacobian3D α).charmatrix).symm
  rw [hmap, poleJacobian3D_charpoly, hreal_quad]
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  have hcos2 : (2 : ℂ) * (algebraMap ℝ ℂ) (Real.cos α) =
      Complex.exp (Complex.I * (α : ℂ)) + Complex.exp (-Complex.I * (α : ℂ)) := by
    have he1 : Complex.exp (Complex.I * (α : ℂ)) =
        Complex.cos (α : ℂ) + Complex.sin (α : ℂ) * Complex.I := by rw [mul_comm, Complex.exp_mul_I]
    have he2 : Complex.exp (-Complex.I * (α : ℂ)) =
        Complex.cos (α : ℂ) - Complex.sin (α : ℂ) * Complex.I := by
      have hneg : -Complex.I * (α : ℂ) = (-(α : ℂ)) * Complex.I := by ring
      rw [hneg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
    rw [Complex.coe_algebraMap, Complex.ofReal_cos, he1, he2]; ring
  have hexp_prod : Complex.exp (Complex.I * (α : ℂ)) *
      Complex.exp (-Complex.I * (α : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hC_prod : Polynomial.C (Complex.exp (Complex.I * (α : ℂ))) *
      Polynomial.C (Complex.exp (-Complex.I * (α : ℂ))) = 1 := by
    rw [← map_mul, hexp_prod, map_one]
  have hc_eq : Polynomial.C ((algebraMap ℝ ℂ) (2 * (1 - Real.cos α))) =
      2 - (Polynomial.C (Complex.exp (Complex.I * (α : ℂ))) +
        Polynomial.C (Complex.exp (-Complex.I * (α : ℂ)))) := by
    have hC2 : (2 : Polynomial ℂ) * Polynomial.C ((algebraMap ℝ ℂ) (Real.cos α)) =
        Polynomial.C (Complex.exp (Complex.I * (α : ℂ))) +
          Polynomial.C (Complex.exp (-Complex.I * (α : ℂ))) := by
      rw [← map_ofNat Polynomial.C, ← map_mul, ← map_add]
      exact congrArg Polynomial.C hcos2
    simp only [map_mul, map_sub, map_one, map_ofNat]
    linear_combination -hC2
  have hc_const : Polynomial.C ((algebraMap ℝ ℂ) (2 - 2 * Real.cos α)) =
      2 - (Polynomial.C (Complex.exp (Complex.I * (α : ℂ))) +
        Polynomial.C (Complex.exp (-Complex.I * (α : ℂ)))) := by
    rw [← hc_eq]; congr 2; ring
  have hid : (Polynomial.X ^ 2 +
      Polynomial.C ((algebraMap ℝ ℂ) (2 * (1 - Real.cos α))) * Polynomial.X +
      Polynomial.C ((algebraMap ℝ ℂ) (2 - 2 * Real.cos α))) =
      (Polynomial.X - Polynomial.C (-1 + Complex.exp (Complex.I * (α : ℂ)))) *
        (Polynomial.X - Polynomial.C (-1 + Complex.exp (-Complex.I * (α : ℂ)))) := by
    rw [hc_eq, hc_const]
    simp only [map_add, map_neg, map_one]
    linear_combination -hC_prod
  have hlin_fac : Polynomial.X + Polynomial.C ((algebraMap ℝ ℂ) 2) =
      Polynomial.X - Polynomial.C (-2 : ℂ) := by
    simp only [map_ofNat, map_neg]; ring
  rw [hid, hlin_fac, ← mul_assoc]

/-- For every phase lag $\alpha \in \mathbb{R}$, the polar Jacobian eigenvalues
$\lambda_1 = -2$ and $\lambda_\pm = -1 + e^{\pm i\alpha}$ have nonpositive real parts
($\mathrm{Re}(\lambda_1) = -2 < 0$ and $\mathrm{Re}(\lambda_\pm) = \cos\alpha - 1 \le 0$)
(`append:3d_Benjamin`, line 624). -/
theorem poleJacobian3D_eigenvalues_re_nonpos (α : ℝ) :
    (-2 : ℂ).re < 0 ∧
      (-1 + Complex.exp (Complex.I * (α : ℂ))).re ≤ 0 ∧
      (-1 + Complex.exp (-Complex.I * (α : ℂ))).re ≤ 0 := by
  have hcos : Real.cos α ≤ 1 := Real.cos_le_one α
  have hneg : -Complex.I * (α : ℂ) = ((-α : ℝ) : ℂ) * Complex.I := by push_cast; ring
  refine ⟨by norm_num, ?_, ?_⟩
  · simp only [Complex.add_re, Complex.neg_re, Complex.one_re, mul_comm Complex.I,
      Complex.exp_ofReal_mul_I_re]; linarith
  · rw [hneg]
    simp only [Complex.add_re, Complex.neg_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
      Real.cos_neg]; linarith

/-- Whenever $\cos\alpha < 1$, all three polar Jacobian eigenvalues
$\lambda_1 = -2$ and $\lambda_\pm = -1 + e^{\pm i\alpha}$ have strictly negative real part,
making the polar equilibria $(0, 0, \pm 1)$ linearly asymptotically stable
(`append:3d_Benjamin`, line 624). -/
theorem poleJacobian3D_eigenvalues_re_neg {α : ℝ} (hα : Real.cos α < 1) :
    (-2 : ℂ).re < 0 ∧
      (-1 + Complex.exp (Complex.I * (α : ℂ))).re < 0 ∧
      (-1 + Complex.exp (-Complex.I * (α : ℂ))).re < 0 := by
  have hneg : -Complex.I * (α : ℂ) = ((-α : ℝ) : ℂ) * Complex.I := by push_cast; ring
  refine ⟨by norm_num, ?_, ?_⟩
  · simp only [Complex.add_re, Complex.neg_re, Complex.one_re, mul_comm Complex.I,
      Complex.exp_ofReal_mul_I_re]
    linarith
  · rw [hneg]
    simp only [Complex.add_re, Complex.neg_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
      Real.cos_neg]
    linarith

/-- Equatorial limit cycle
$\boldsymbol{\psi}_\perp(t) = (\cos(\sin\alpha\,t), \sin(\sin\alpha\,t), 0)$
on the unit circle in the $M^\perp$-plane (`append:3d_Benjamin`, line 626). -/
@[expose] noncomputable def equatorialCycle3D (α t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos (Real.sin α * t), Real.sin (Real.sin α * t), 0]

/-- Definitional unfolding of `equatorialCycle3D`. -/
theorem equatorialCycle3D_def (α t : ℝ) :
    equatorialCycle3D α t =
      WithLp.toLp 2 ![Real.cos (Real.sin α * t), Real.sin (Real.sin α * t), 0] :=
  rfl

/-- Coordinate evaluation of `equatorialCycle3D`. -/
@[simp]
theorem equatorialCycle3D_apply (α t : ℝ) (i : Fin 3) :
    equatorialCycle3D α t i =
      (![Real.cos (Real.sin α * t), Real.sin (Real.sin α * t), 0] : Fin 3 → ℝ) i :=
  rfl

/-- The equatorial curve
$\boldsymbol{\psi}_\perp(t) = (\cos(\sin\alpha\,t), \sin(\sin\alpha\,t), 0)$
is an exact periodic solution of the limiting 3D dynamics
$\dot{\boldsymbol{\psi}} = F_{\mathrm{lim}}(\boldsymbol{\psi})$
(`append:3d_Benjamin`, line 626). -/
theorem hasDerivAt_equatorialCycle3D (α t : ℝ) :
    HasDerivAt (equatorialCycle3D α) (limitField3D α (equatorialCycle3D α t)) t := by
  have hθ : HasDerivAt (fun s : ℝ ↦ Real.sin α * s) (Real.sin α) t := by
    simpa using (hasDerivAt_id t).const_mul (Real.sin α)
  have h0 : HasDerivAt (fun s : ℝ ↦ Real.cos (Real.sin α * s))
      (-Real.sin (Real.sin α * t) * Real.sin α) t := hθ.cos
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.sin (Real.sin α * s))
      (Real.cos (Real.sin α * t) * Real.sin α) t := hθ.sin
  have hdecomp : equatorialCycle3D α =
      fun s : ℝ ↦ Real.cos (Real.sin α * s) • (WithLp.toLp 2 ![1, 0, 0]) +
        Real.sin (Real.sin α * s) • (WithLp.toLp 2 ![0, 1, 0]) := by
    funext s; ext i; fin_cases i <;> simp
  rw [hdecomp]
  refine ((h0.smul_const (WithLp.toLp 2 ![1, 0, 0])).add
    (h1.smul_const (WithLp.toLp 2 ![0, 1, 0]))).congr_deriv ?_
  ext i
  rw [limitField3D_apply_coords]
  have htrig : Real.cos (Real.sin α * t) ^ 2 + Real.sin (Real.sin α * t) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  fin_cases i <;> simp [htrig] <;> ring

/-- The tangential speed $\|\dot{\boldsymbol{\psi}}_\perp(t)\|$ along the equatorial limit
cycle equals $|\sin\alpha|$ (`append:3d_Benjamin`, line 626). -/
theorem norm_deriv_equatorialCycle3D (α t : ℝ) :
    ‖deriv (equatorialCycle3D α) t‖ = |Real.sin α| := by
  rw [(hasDerivAt_equatorialCycle3D α t).deriv, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have htrig : Real.cos (Real.sin α * t) ^ 2 + Real.sin (Real.sin α * t) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have h0 : limitField3D α (equatorialCycle3D α t) 0 = -Real.sin (Real.sin α * t) * Real.sin α := by
    rw [limitField3D_apply_coords]; simp [htrig]; ring
  have h1 : limitField3D α (equatorialCycle3D α t) 1 = Real.cos (Real.sin α * t) * Real.sin α := by
    rw [limitField3D_apply_coords]; simp [htrig]; ring
  have h2 : limitField3D α (equatorialCycle3D α t) 2 = 0 := by
    rw [limitField3D_apply_coords]; simp
  rw [h0, h1, h2]
  simp only [Real.norm_eq_abs, sq_abs]
  have hsum : (-Real.sin (Real.sin α * t) * Real.sin α) ^ 2 +
      (Real.cos (Real.sin α * t) * Real.sin α) ^ 2 + 0 ^ 2 = Real.sin α ^ 2 := by
    linear_combination Real.sin α ^ 2 * htrig
  rw [hsum, Real.sqrt_sq_eq_abs]

/-- At the equatorial reference point $(1, 0, 0)$, the transverse Jacobian eigenvalue of
`limitField3D α` along the $M$-axis $(0, 0, 1)$ is $\lambda_3 = 1 - \cos\alpha$, showing
transverse instability of the equatorial limit cycle whenever $\cos\alpha < 1$
(`append:3d_Benjamin`, line 626). -/
theorem transverse_jacobian_entry_equatorial (α : ℝ) :
    HasDerivAt
      (fun ε : ℝ ↦
        (limitField3D α (WithLp.toLp 2 ![1, 0, 0] + ε • WithLp.toLp 2 ![0, 0, 1])) 2)
      (1 - Real.cos α) 0 := by
  have hfun : (fun ε : ℝ ↦
      (limitField3D α (WithLp.toLp 2 ![1, 0, 0] + ε • WithLp.toLp 2 ![0, 0, 1])) 2) =
      fun ε : ℝ ↦ (1 - Real.cos α) * ε - ε ^ 3 := by
    funext ε
    rw [limitField3D_apply_coords]
    simp
    ring
  rw [hfun]
  have hd : HasDerivAt (fun ε : ℝ ↦ (1 - Real.cos α) * ε - ε ^ 3)
      ((1 - Real.cos α) * 1 - (3 : ℕ) * (0 : ℝ) ^ 2) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_mul (1 - Real.cos α)).sub (hasDerivAt_pow 3 (0 : ℝ))
  convert hd using 1
  ring

end Papers.arxiv_2306_13616
