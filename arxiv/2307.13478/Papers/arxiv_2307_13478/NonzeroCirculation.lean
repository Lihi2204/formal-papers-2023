module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil M. Marques, Sílvio Gama, Fernando L.
   Pereira, "Analytic characterization of stability islands on two point vortex systems",
   arXiv:2307.13478 (v1), https://arxiv.org/abs/2307.13478. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2307_13478.PointVortexSystem
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Nonzero Total Circulation Regime $\Gamma_1 + \Gamma_2 \neq 0$ (`arXiv:2307.13478`, Section 2.2)

This module formalizes the co-rotating frame reduction, stagnation-point polynomial equations, and
closed-form trigonometric/hyperbolic roots for two point vortices with nonzero total circulation
$\Gamma_1 + \Gamma_2 \neq 0$ from Section 2.2 of Gil M. Marques, Sílvio Gama, and Fernando L.
Pereira, *"Analytic characterization of stability islands on two point vortex systems"*,
`arXiv:2307.13478v1`, under standard Lean axioms.

## Main declarations

* `centerOfVorticity` (`centerOfVorticity_def`), `vortexAngularVelocity`
  (`vortexAngularVelocity_def`), `circulationRatio` (`circulationRatio_def`),
  `nonzeroSumVortex₁` (`nonzeroSumVortex₁_def`), and `nonzeroSumVortex₂`
  (`nonzeroSumVortex₂_def`): Center of vorticity $C_{\mathrm{vort}}$, angular velocity
  $\theta = \frac{\Gamma_1 + \Gamma_2}{2\pi \lvert d\rvert^2}$, circulation parameter
  $\gamma = \frac{\Gamma_1}{\Gamma_1 + \Gamma_2}$, and rotating circular vortex trajectories
  solving `\label{eq:motion}`.
* `nonzeroSumCorotatingCoord` (`nonzeroSumCorotatingCoord_def`) and
  `nonzeroSumCorotatingConjugateVelocity` (`nonzeroSumCorotatingConjugateVelocity_def`):
  Co-rotating coordinate frame $w = \frac{z - C_{\mathrm{vort}}}{d} e^{-i\theta t}$ fixing the
  vortices at $w_1 = 1 - \gamma$ and $w_2 = -\gamma$ and yielding the autonomous passive-particle
  ODE.
* `nonzeroSum_stagnation_iff`, `nonzeroSumOffAxisStagnation_pos`,
  `nonzeroSumOffAxisStagnation_neg`, `nonzeroSumCubic`, and `nonzeroSumCubicDiscriminant`:
  Algebraic characterization of stagnation points, off-axis equilateral points
  $p_{3,4} = \left(\frac{1 - 2\gamma}{2}, \pm\frac{\sqrt{3}}{2}\right)$, collinear cubic
  `\label{eq:cubic}`, and discriminant $\Delta = -\gamma(\gamma - 1)(3\gamma^2 - 3\gamma + 32)$.
* `nonzeroSumTrigRoot` and `nonzeroSumHypRoot`: Closed-form
  trigonometric roots for $\gamma \in (0, 1)$ and unique hyperbolic root for
  $\gamma \in \mathbb{R} \setminus [0, 1]$.

## Source correspondence

* `RSPA_Author_tex.tex`, Section 2.2.
  Linear stability analysis (Theorem 2.1 `\label{T0.1}` and Table `tb:stag points`) continues in
  `Papers.arxiv_2307_13478.NonzeroCirculationStability`.

## Formalization Notes

* In `RSPA_Author_tex.tex:328`, the co-rotating transformation is written with $+i\theta t$ as
  $w = \left(\frac{z - C_{\mathrm{vort}}}{d}\right) e^{i\theta t}$, whereas $-i\theta t$ is
  required for $w_1(t) = 1 - \gamma$, $w_2(t) = -\gamma$, and the derivative formula
  $\dot{w}^* = \frac{\dot{z}^*}{d^*} e^{i\theta t} + i\theta w^*$ on the same line.
-/

@[expose] public section

namespace Papers.arxiv_2307_13478

open Complex Real

/-! ### 1. Center of vorticity, angular velocity, $\gamma$, and rotating vortex trajectories -/

/-- Center of vorticity
$$C_{\mathrm{vort}} = \frac{\Gamma_1 z_1(0) + \Gamma_2 z_2(0)}{\Gamma_1 + \Gamma_2}$$
for a two-vortex system with $\Gamma_1 + \Gamma_2 \neq 0$ (Section 2.2). -/
noncomputable def centerOfVorticity (Γ₁ Γ₂ : ℝ) (z₁₀ z₂₀ : ℂ) : ℂ :=
  ((Γ₁ : ℂ) * z₁₀ + (Γ₂ : ℂ) * z₂₀) / ((Γ₁ + Γ₂ : ℝ) : ℂ)

lemma centerOfVorticity_def (Γ₁ Γ₂ : ℝ) (z₁₀ z₂₀ : ℂ) :
    centerOfVorticity Γ₁ Γ₂ z₁₀ z₂₀ =
      ((Γ₁ : ℂ) * z₁₀ + (Γ₂ : ℂ) * z₂₀) / ((Γ₁ + Γ₂ : ℝ) : ℂ) :=
  rfl

/-- Angular rotation velocity
$$\theta = \frac{\Gamma_1 + \Gamma_2}{2\pi \lvert d\rvert^2}$$
of a two-vortex pair with initial separation $d = z_1(0) - z_2(0)$ (Section 2.2). -/
noncomputable def vortexAngularVelocity (Γ₁ Γ₂ : ℝ) (d : ℂ) : ℝ :=
  (Γ₁ + Γ₂) / (2 * Real.pi * Complex.normSq d)

lemma vortexAngularVelocity_def (Γ₁ Γ₂ : ℝ) (d : ℂ) :
    vortexAngularVelocity Γ₁ Γ₂ d = (Γ₁ + Γ₂) / (2 * Real.pi * Complex.normSq d) :=
  rfl

/-- Dimensionless circulation ratio $\gamma = \frac{\Gamma_1}{\Gamma_1 + \Gamma_2}$
(Section 2.2). -/
noncomputable def circulationRatio (Γ₁ Γ₂ : ℝ) : ℝ :=
  Γ₁ / (Γ₁ + Γ₂)

lemma circulationRatio_def (Γ₁ Γ₂ : ℝ) :
    circulationRatio Γ₁ Γ₂ = Γ₁ / (Γ₁ + Γ₂) :=
  rfl

lemma one_sub_circulationRatio {Γ₁ Γ₂ : ℝ} (hΓ : Γ₁ + Γ₂ ≠ 0) :
    1 - circulationRatio Γ₁ Γ₂ = Γ₂ / (Γ₁ + Γ₂) := by
  rw [circulationRatio_def]
  field_simp [hΓ]
  ring

/-- Circular trajectory $z_1(t) = C_{\mathrm{vort}} + (1 - \gamma) d e^{i\theta t}$ of the first
vortex in a nonzero-total-circulation pair (Section 2.2). -/
noncomputable def nonzeroSumVortex₁ (Γ₁ Γ₂ : ℝ) (z₁₀ z₂₀ : ℂ) (t : ℝ) : ℂ :=
  centerOfVorticity Γ₁ Γ₂ z₁₀ z₂₀ +
    ((1 - circulationRatio Γ₁ Γ₂ : ℝ) : ℂ) * (z₁₀ - z₂₀) *
      Complex.exp ((vortexAngularVelocity Γ₁ Γ₂ (z₁₀ - z₂₀) * t : ℝ) * Complex.I)

lemma nonzeroSumVortex₁_def (Γ₁ Γ₂ : ℝ) (z₁₀ z₂₀ : ℂ) (t : ℝ) :
    nonzeroSumVortex₁ Γ₁ Γ₂ z₁₀ z₂₀ t =
      centerOfVorticity Γ₁ Γ₂ z₁₀ z₂₀ +
        ((1 - circulationRatio Γ₁ Γ₂ : ℝ) : ℂ) * (z₁₀ - z₂₀) *
          Complex.exp ((vortexAngularVelocity Γ₁ Γ₂ (z₁₀ - z₂₀) * t : ℝ) * Complex.I) :=
  rfl

/-- Circular trajectory $z_2(t) = C_{\mathrm{vort}} - \gamma d e^{i\theta t}$ of the second vortex
in a nonzero-total-circulation pair (Section 2.2). -/
noncomputable def nonzeroSumVortex₂ (Γ₁ Γ₂ : ℝ) (z₁₀ z₂₀ : ℂ) (t : ℝ) : ℂ :=
  centerOfVorticity Γ₁ Γ₂ z₁₀ z₂₀ -
    ((circulationRatio Γ₁ Γ₂ : ℝ) : ℂ) * (z₁₀ - z₂₀) *
      Complex.exp ((vortexAngularVelocity Γ₁ Γ₂ (z₁₀ - z₂₀) * t : ℝ) * Complex.I)

lemma nonzeroSumVortex₂_def (Γ₁ Γ₂ : ℝ) (z₁₀ z₂₀ : ℂ) (t : ℝ) :
    nonzeroSumVortex₂ Γ₁ Γ₂ z₁₀ z₂₀ t =
      centerOfVorticity Γ₁ Γ₂ z₁₀ z₂₀ -
        ((circulationRatio Γ₁ Γ₂ : ℝ) : ℂ) * (z₁₀ - z₂₀) *
          Complex.exp ((vortexAngularVelocity Γ₁ Γ₂ (z₁₀ - z₂₀) * t : ℝ) * Complex.I) :=
  rfl

@[simp]
lemma nonzeroSumVortex₁_zero {Γ₁ Γ₂ : ℝ} (hΓ : Γ₁ + Γ₂ ≠ 0) (z₁₀ z₂₀ : ℂ) :
    nonzeroSumVortex₁ Γ₁ Γ₂ z₁₀ z₂₀ 0 = z₁₀ := by
  rw [nonzeroSumVortex₁_def, centerOfVorticity_def, one_sub_circulationRatio hΓ]
  have hΓC : ((Γ₁ + Γ₂ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΓ
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
    Complex.ofReal_div]
  field_simp [hΓC]
  push_cast
  ring

@[simp]
lemma nonzeroSumVortex₂_zero {Γ₁ Γ₂ : ℝ} (hΓ : Γ₁ + Γ₂ ≠ 0) (z₁₀ z₂₀ : ℂ) :
    nonzeroSumVortex₂ Γ₁ Γ₂ z₁₀ z₂₀ 0 = z₂₀ := by
  rw [nonzeroSumVortex₂_def, centerOfVorticity_def, circulationRatio_def]
  have hΓC : ((Γ₁ + Γ₂ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΓ
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
    Complex.ofReal_div]
  field_simp [hΓC]
  push_cast
  ring

/-- The separation vector rotates rigidly: $z_1(t) - z_2(t) = (z_{1,0} - z_{2,0}) e^{i\theta t}$. -/
lemma nonzeroSumVortex₁_sub_nonzeroSumVortex₂ (Γ₁ Γ₂ : ℝ) (z₁₀ z₂₀ : ℂ) (t : ℝ) :
    nonzeroSumVortex₁ Γ₁ Γ₂ z₁₀ z₂₀ t - nonzeroSumVortex₂ Γ₁ Γ₂ z₁₀ z₂₀ t =
      (z₁₀ - z₂₀) *
        Complex.exp ((vortexAngularVelocity Γ₁ Γ₂ (z₁₀ - z₂₀) * t : ℝ) * Complex.I) := by
  rw [nonzeroSumVortex₁_def, nonzeroSumVortex₂_def]
  push_cast
  ring

lemma nonzeroSumVortex₁_ne_nonzeroSumVortex₂ (Γ₁ Γ₂ : ℝ) {z₁₀ z₂₀ : ℂ} (hd : z₁₀ ≠ z₂₀) (t : ℝ) :
    nonzeroSumVortex₁ Γ₁ Γ₂ z₁₀ z₂₀ t ≠ nonzeroSumVortex₂ Γ₁ Γ₂ z₁₀ z₂₀ t := by
  intro h
  have hsub := nonzeroSumVortex₁_sub_nonzeroSumVortex₂ Γ₁ Γ₂ z₁₀ z₂₀ t
  rw [h, sub_self] at hsub
  exact mul_ne_zero (sub_ne_zero.mpr hd) (Complex.exp_ne_zero _) hsub.symm

private lemma hasDerivAt_exp_I_mul_omega (ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp ((ω * s : ℝ) * Complex.I))
      (((ω : ℂ) * Complex.I) * Complex.exp ((ω * t : ℝ) * Complex.I)) t := by
  have hlin :
      HasDerivAt (fun s : ℝ ↦ ((ω * s : ℝ) : ℂ) * Complex.I) ((ω : ℂ) * Complex.I) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ ((ω * s : ℝ) : ℂ)) (ω : ℂ) t := by
      simpa using ((hasDerivAt_id t).const_mul ω).ofReal_comp
    simpa using h1.mul_const Complex.I
  simpa [mul_comm] using hlin.cexp

private lemma star_exp_real_mul_I (u : ℝ) :
    star (Complex.exp ((u : ℂ) * Complex.I)) = Complex.exp (-(u : ℂ) * Complex.I) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  simp

/-- `nonzeroSumVortex₁` solves the first vortex equation of motion. -/
theorem hasDerivAt_nonzeroSumVortex₁ {Γ₁ Γ₂ : ℝ} (hΓ : Γ₁ + Γ₂ ≠ 0) {z₁₀ z₂₀ : ℂ}
    (hd : z₁₀ ≠ z₂₀) (t : ℝ) :
    HasDerivAt (nonzeroSumVortex₁ Γ₁ Γ₂ z₁₀ z₂₀)
      (star (twoVortexConjugateVelocity₁ Γ₂ (nonzeroSumVortex₁ Γ₁ Γ₂ z₁₀ z₂₀ t)
        (nonzeroSumVortex₂ Γ₁ Γ₂ z₁₀ z₂₀ t))) t := by
  set d : ℂ := z₁₀ - z₂₀
  set θ : ℝ := vortexAngularVelocity Γ₁ Γ₂ d
  set E : ℂ := Complex.exp (((θ * t : ℝ) : ℂ) * Complex.I)
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hd
  have hstar_d : star d ≠ 0 := star_ne_zero.mpr hd_ne
  have hE_ne : E ≠ 0 := Complex.exp_ne_zero _
  have hd_norm : Complex.normSq d ≠ 0 := (Complex.normSq_pos.mpr hd_ne).ne'
  have hd_normC : ((Complex.normSq d : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_norm
  have hΓC : ((Γ₁ + Γ₂ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΓ
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hd1 : HasDerivAt (nonzeroSumVortex₁ Γ₁ Γ₂ z₁₀ z₂₀)
      (((1 - circulationRatio Γ₁ Γ₂ : ℝ) : ℂ) * d * (((θ : ℂ) * Complex.I) * E)) t := by
    have hfun : nonzeroSumVortex₁ Γ₁ Γ₂ z₁₀ z₂₀ =
        fun s : ℝ ↦ centerOfVorticity Γ₁ Γ₂ z₁₀ z₂₀ +
          (((1 - circulationRatio Γ₁ Γ₂ : ℝ) : ℂ) * d) *
            Complex.exp ((θ * s : ℝ) * Complex.I) := by
      ext s
      rw [nonzeroSumVortex₁_def]
    rw [hfun]
    simpa [E, mul_assoc] using
      ((hasDerivAt_exp_I_mul_omega θ t).const_mul
        (((1 - circulationRatio Γ₁ Γ₂ : ℝ) : ℂ) * d)).const_add
        (centerOfVorticity Γ₁ Γ₂ z₁₀ z₂₀)
  convert hd1 using 1
  rw [twoVortexConjugateVelocity₁_def, nonzeroSumVortex₁_sub_nonzeroSumVortex₂,
    one_sub_circulationRatio hΓ]
  change star ((Γ₂ : ℂ) / (2 * (Real.pi : ℂ) * Complex.I * (d * E))) =
    ((Γ₂ / (Γ₁ + Γ₂) : ℝ) : ℂ) * d * (((θ : ℂ) * Complex.I) * E)
  have hstarE : star E = E⁻¹ := by
    dsimp [E]
    rw [← Complex.star_def, star_exp_real_mul_I, ← Complex.exp_neg]
    congr 1
    ring
  have hmul_conj : d * star d = ((Complex.normSq d : ℝ) : ℂ) := Complex.mul_conj d
  simp only [star_def, map_div₀, conj_ofReal, map_mul, conj_I, map_ofNat]
  rw [← Complex.star_def, hstarE]
  have hΓC' : (Γ₁ : ℂ) + (Γ₂ : ℂ) ≠ 0 := by
    push_cast at hΓC
    exact hΓC
  have hpre :
      (Γ₂ : ℂ) / (2 * (Real.pi : ℂ) * (-Complex.I) * star d) =
        ((Γ₂ / (Γ₁ + Γ₂) : ℝ) : ℂ) * d * ((θ : ℂ) * Complex.I) := by
    dsimp [θ]
    rw [vortexAngularVelocity_def, Complex.ofReal_div, Complex.ofReal_div]
    push_cast
    rw [← hmul_conj]
    field_simp [hΓC', hpiC, hd_ne, hstar_d, Complex.I_ne_zero]
    rw [Complex.I_sq, ← Complex.star_def]
    ring
  calc
    (Γ₂ : ℂ) / (2 * (Real.pi : ℂ) * (-Complex.I) * (star d * E⁻¹))
      = ((Γ₂ : ℂ) / (2 * (Real.pi : ℂ) * (-Complex.I) * star d)) * E := by
          field_simp [hpiC, hstar_d, hE_ne, Complex.I_ne_zero]
    _ = ((Γ₂ / (Γ₁ + Γ₂) : ℝ) : ℂ) * d * (((θ : ℂ) * Complex.I) * E) := by
          rw [hpre]; ring

/-- `nonzeroSumVortex₂` solves the second vortex equation of motion. -/
theorem hasDerivAt_nonzeroSumVortex₂ {Γ₁ Γ₂ : ℝ} (hΓ : Γ₁ + Γ₂ ≠ 0) {z₁₀ z₂₀ : ℂ}
    (hd : z₁₀ ≠ z₂₀) (t : ℝ) :
    HasDerivAt (nonzeroSumVortex₂ Γ₁ Γ₂ z₁₀ z₂₀)
      (star (twoVortexConjugateVelocity₂ Γ₁ (nonzeroSumVortex₁ Γ₁ Γ₂ z₁₀ z₂₀ t)
        (nonzeroSumVortex₂ Γ₁ Γ₂ z₁₀ z₂₀ t))) t := by
  set d : ℂ := z₁₀ - z₂₀
  set θ : ℝ := vortexAngularVelocity Γ₁ Γ₂ d
  set E : ℂ := Complex.exp (((θ * t : ℝ) : ℂ) * Complex.I)
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hd
  have hstar_d : star d ≠ 0 := star_ne_zero.mpr hd_ne
  have hE_ne : E ≠ 0 := Complex.exp_ne_zero _
  have hd_norm : Complex.normSq d ≠ 0 := (Complex.normSq_pos.mpr hd_ne).ne'
  have hd_normC : ((Complex.normSq d : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_norm
  have hΓC : ((Γ₁ + Γ₂ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΓ
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hd2 : HasDerivAt (nonzeroSumVortex₂ Γ₁ Γ₂ z₁₀ z₂₀)
      (-(((circulationRatio Γ₁ Γ₂ : ℝ) : ℂ) * d * (((θ : ℂ) * Complex.I) * E))) t := by
    have hfun : nonzeroSumVortex₂ Γ₁ Γ₂ z₁₀ z₂₀ =
        fun s : ℝ ↦ centerOfVorticity Γ₁ Γ₂ z₁₀ z₂₀ -
          (((circulationRatio Γ₁ Γ₂ : ℝ) : ℂ) * d) *
            Complex.exp ((θ * s : ℝ) * Complex.I) := by
      ext s
      rw [nonzeroSumVortex₂_def]
    rw [hfun]
    simpa [E, mul_assoc] using
      (((hasDerivAt_exp_I_mul_omega θ t).const_mul
        (((circulationRatio Γ₁ Γ₂ : ℝ) : ℂ) * d)).const_sub
          (centerOfVorticity Γ₁ Γ₂ z₁₀ z₂₀))
  convert hd2 using 1
  have hsub21 : nonzeroSumVortex₂ Γ₁ Γ₂ z₁₀ z₂₀ t - nonzeroSumVortex₁ Γ₁ Γ₂ z₁₀ z₂₀ t =
      -(d * E) := by
    rw [← neg_sub, nonzeroSumVortex₁_sub_nonzeroSumVortex₂]
  rw [twoVortexConjugateVelocity₂_def, hsub21, circulationRatio_def]
  have hstarE : star E = E⁻¹ := by
    dsimp [E]
    rw [← Complex.star_def, star_exp_real_mul_I, ← Complex.exp_neg]
    congr 1
    ring
  have hmul_conj : d * star d = ((Complex.normSq d : ℝ) : ℂ) := Complex.mul_conj d
  simp only [star_def, map_div₀, conj_ofReal, map_neg, map_mul, conj_I, map_ofNat]
  rw [← Complex.star_def, hstarE]
  have hΓC' : (Γ₁ : ℂ) + (Γ₂ : ℂ) ≠ 0 := by
    push_cast at hΓC
    exact hΓC
  have hpre :
      (Γ₁ : ℂ) / (2 * (Real.pi : ℂ) * (-Complex.I) * -(star d)) =
        -((Γ₁ / (Γ₁ + Γ₂) : ℝ) : ℂ) * d * ((θ : ℂ) * Complex.I) := by
    dsimp [θ]
    rw [vortexAngularVelocity_def, Complex.ofReal_div, Complex.ofReal_div]
    push_cast
    rw [← hmul_conj]
    field_simp [hΓC', hpiC, hd_ne, hstar_d, Complex.I_ne_zero]
    rw [Complex.I_sq, ← Complex.star_def]
    ring
  calc
    (Γ₁ : ℂ) / (2 * (Real.pi : ℂ) * (-Complex.I) * -(star d * E⁻¹))
      = ((Γ₁ : ℂ) / (2 * (Real.pi : ℂ) * (-Complex.I) * -(star d))) * E := by
          field_simp [hpiC, hstar_d, hE_ne, Complex.I_ne_zero]
    _ = -(((Γ₁ / (Γ₁ + Γ₂) : ℝ) : ℂ) * d * (((θ : ℂ) * Complex.I) * E)) := by
          rw [hpre]; ring

/-- Same-sign circulations ($\Gamma_1 \Gamma_2 > 0$) correspond to $\gamma \in (0, 1)$
(Section 2.2). -/
theorem circulationRatio_mem_Ioo_iff {Γ₁ Γ₂ : ℝ} (hΓ : Γ₁ + Γ₂ ≠ 0) :
    circulationRatio Γ₁ Γ₂ ∈ Set.Ioo 0 1 ↔ 0 < Γ₁ * Γ₂ := by
  have hprod : circulationRatio Γ₁ Γ₂ * (1 - circulationRatio Γ₁ Γ₂) =
      (Γ₁ * Γ₂) / (Γ₁ + Γ₂) ^ 2 := by
    rw [one_sub_circulationRatio hΓ, circulationRatio_def]
    field_simp [hΓ]
  have hsq : 0 < (Γ₁ + Γ₂) ^ 2 := sq_pos_of_ne_zero hΓ
  constructor
  · rintro ⟨h0, h1⟩
    have hpos : 0 < circulationRatio Γ₁ Γ₂ * (1 - circulationRatio Γ₁ Γ₂) :=
      mul_pos h0 (sub_pos.mpr h1)
    rw [hprod, div_pos_iff_of_pos_right hsq] at hpos
    exact hpos
  · intro hmul
    have hpos : 0 < circulationRatio Γ₁ Γ₂ * (1 - circulationRatio Γ₁ Γ₂) := by
      rw [hprod]
      exact div_pos hmul hsq
    rcases mul_pos_iff.mp hpos with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact ⟨h0, sub_pos.mp h1⟩
    · linarith

/-- Opposite-sign circulations ($\Gamma_1 \Gamma_2 < 0$ with $\Gamma_1 + \Gamma_2 \neq 0$)
correspond to $\gamma \in \mathbb{R} \setminus [0, 1]$ (Section 2.2). -/
theorem circulationRatio_notMem_Icc_iff {Γ₁ Γ₂ : ℝ} (hΓ : Γ₁ + Γ₂ ≠ 0) :
    circulationRatio Γ₁ Γ₂ ∉ Set.Icc 0 1 ↔ Γ₁ * Γ₂ < 0 := by
  have hprod : circulationRatio Γ₁ Γ₂ * (1 - circulationRatio Γ₁ Γ₂) =
      (Γ₁ * Γ₂) / (Γ₁ + Γ₂) ^ 2 := by
    rw [one_sub_circulationRatio hΓ, circulationRatio_def]
    field_simp [hΓ]
  have hsq : 0 < (Γ₁ + Γ₂) ^ 2 := sq_pos_of_ne_zero hΓ
  rw [Set.mem_Icc, not_and_or, not_le, not_le]
  constructor
  · rintro (h0 | h1)
    · have hneg : circulationRatio Γ₁ Γ₂ * (1 - circulationRatio Γ₁ Γ₂) < 0 :=
        mul_neg_of_neg_of_pos h0 (by linarith)
      rw [hprod, div_neg_iff] at hneg
      rcases hneg with ⟨_, hden⟩ | ⟨hnum, _⟩
      · linarith
      · exact hnum
    · have hneg : circulationRatio Γ₁ Γ₂ * (1 - circulationRatio Γ₁ Γ₂) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr h1)
      rw [hprod, div_neg_iff] at hneg
      rcases hneg with ⟨_, hden⟩ | ⟨hnum, _⟩
      · linarith
      · exact hnum
  · intro hmul
    have hneg : circulationRatio Γ₁ Γ₂ * (1 - circulationRatio Γ₁ Γ₂) < 0 := by
      rw [hprod]
      exact div_neg_of_neg_of_pos hmul hsq
    rcases mul_neg_iff.mp hneg with ⟨_, h1⟩ | ⟨h0, _⟩
    · exact Or.inr (sub_neg.mp h1)
    · exact Or.inl h0

/-! ### 2. Co-rotating coordinate frame and autonomous ODE -/

/-- Co-rotating dimensionless coordinate
$$w = \left(\frac{z - C_{\mathrm{vort}}}{d}\right) e^{-i\theta t}$$
rotating with the two-vortex pair (Section 2.2). -/
noncomputable def nonzeroSumCorotatingCoord (Γ₁ Γ₂ : ℝ) (z₁₀ z₂₀ : ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  ((z - centerOfVorticity Γ₁ Γ₂ z₁₀ z₂₀) / (z₁₀ - z₂₀)) *
    Complex.exp (-(vortexAngularVelocity Γ₁ Γ₂ (z₁₀ - z₂₀) * t : ℝ) * Complex.I)

lemma nonzeroSumCorotatingCoord_def (Γ₁ Γ₂ : ℝ) (z₁₀ z₂₀ : ℂ) (t : ℝ) (z : ℂ) :
    nonzeroSumCorotatingCoord Γ₁ Γ₂ z₁₀ z₂₀ t z =
      ((z - centerOfVorticity Γ₁ Γ₂ z₁₀ z₂₀) / (z₁₀ - z₂₀)) *
        Complex.exp (-(vortexAngularVelocity Γ₁ Γ₂ (z₁₀ - z₂₀) * t : ℝ) * Complex.I) :=
  rfl

/-- Autonomous conjugate velocity $\dot{w}^*$ of a passive particle in the co-rotating frame:
$$\dot{w}^* = \frac{\Gamma_1 + \Gamma_2}{2\pi \lvert d\rvert^2 i}
  \left[\frac{\gamma}{w - (1 - \gamma)} + \frac{1 - \gamma}{w + \gamma} - w^*\right]$$
(Section 2.2). -/
noncomputable def nonzeroSumCorotatingConjugateVelocity (Γ₁ Γ₂ : ℝ) (d w : ℂ) : ℂ :=
  let γ := circulationRatio Γ₁ Γ₂
  ((Γ₁ + Γ₂ : ℝ) : ℂ) / (2 * (Real.pi : ℂ) * ((Complex.normSq d : ℝ) : ℂ) * Complex.I) *
    ((γ : ℂ) / (w - ((1 - γ : ℝ) : ℂ)) + ((1 - γ : ℝ) : ℂ) / (w + (γ : ℂ)) - star w)

lemma nonzeroSumCorotatingConjugateVelocity_def (Γ₁ Γ₂ : ℝ) (d w : ℂ) :
    nonzeroSumCorotatingConjugateVelocity Γ₁ Γ₂ d w =
      let γ := circulationRatio Γ₁ Γ₂
      ((Γ₁ + Γ₂ : ℝ) : ℂ) / (2 * (Real.pi : ℂ) * ((Complex.normSq d : ℝ) : ℂ) * Complex.I) *
        ((γ : ℂ) / (w - ((1 - γ : ℝ) : ℂ)) + ((1 - γ : ℝ) : ℂ) / (w + (γ : ℂ)) - star w) :=
  rfl

/-- In the co-rotating frame, the first vortex is fixed at $w_1 = 1 - \gamma$. -/
theorem nonzeroSumCorotatingCoord_vortex₁ (Γ₁ Γ₂ : ℝ) {z₁₀ z₂₀ : ℂ} (hd : z₁₀ ≠ z₂₀) (t : ℝ) :
    nonzeroSumCorotatingCoord Γ₁ Γ₂ z₁₀ z₂₀ t (nonzeroSumVortex₁ Γ₁ Γ₂ z₁₀ z₂₀ t) =
      ((1 - circulationRatio Γ₁ Γ₂ : ℝ) : ℂ) := by
  have hd_ne : z₁₀ - z₂₀ ≠ 0 := sub_ne_zero.mpr hd
  rw [nonzeroSumCorotatingCoord_def, nonzeroSumVortex₁_def, add_sub_cancel_left]
  calc
    (((1 - circulationRatio Γ₁ Γ₂ : ℝ) : ℂ) * (z₁₀ - z₂₀) *
          Complex.exp ((vortexAngularVelocity Γ₁ Γ₂ (z₁₀ - z₂₀) * t : ℝ) * Complex.I) /
        (z₁₀ - z₂₀)) *
      Complex.exp (-(vortexAngularVelocity Γ₁ Γ₂ (z₁₀ - z₂₀) * t : ℝ) * Complex.I)
      = ((1 - circulationRatio Γ₁ Γ₂ : ℝ) : ℂ) *
          (Complex.exp ((vortexAngularVelocity Γ₁ Γ₂ (z₁₀ - z₂₀) * t : ℝ) * Complex.I) *
            Complex.exp
              (-((vortexAngularVelocity Γ₁ Γ₂ (z₁₀ - z₂₀) * t : ℝ) * Complex.I))) := by
          field_simp [hd_ne]
    _ = ((1 - circulationRatio Γ₁ Γ₂ : ℝ) : ℂ) := by
          rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

/-- In the co-rotating frame, the second vortex is fixed at $w_2 = -\gamma$. -/
theorem nonzeroSumCorotatingCoord_vortex₂ (Γ₁ Γ₂ : ℝ) {z₁₀ z₂₀ : ℂ} (hd : z₁₀ ≠ z₂₀) (t : ℝ) :
    nonzeroSumCorotatingCoord Γ₁ Γ₂ z₁₀ z₂₀ t (nonzeroSumVortex₂ Γ₁ Γ₂ z₁₀ z₂₀ t) =
      -((circulationRatio Γ₁ Γ₂ : ℝ) : ℂ) := by
  have hd_ne : z₁₀ - z₂₀ ≠ 0 := sub_ne_zero.mpr hd
  rw [nonzeroSumCorotatingCoord_def, nonzeroSumVortex₂_def, sub_sub_cancel_left]
  calc
    (-(((circulationRatio Γ₁ Γ₂ : ℝ) : ℂ) * (z₁₀ - z₂₀) *
          Complex.exp ((vortexAngularVelocity Γ₁ Γ₂ (z₁₀ - z₂₀) * t : ℝ) * Complex.I)) /
        (z₁₀ - z₂₀)) *
      Complex.exp (-(vortexAngularVelocity Γ₁ Γ₂ (z₁₀ - z₂₀) * t : ℝ) * Complex.I)
      = -((circulationRatio Γ₁ Γ₂ : ℝ) : ℂ) *
          (Complex.exp ((vortexAngularVelocity Γ₁ Γ₂ (z₁₀ - z₂₀) * t : ℝ) * Complex.I) *
            Complex.exp
              (-((vortexAngularVelocity Γ₁ Γ₂ (z₁₀ - z₂₀) * t : ℝ) * Complex.I))) := by
          field_simp [hd_ne]
    _ = -((circulationRatio Γ₁ Γ₂ : ℝ) : ℂ) := by
          rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

/-- Passive particle trajectories transform into solutions of the autonomous co-rotating ODE
`nonzeroSumCorotatingConjugateVelocity` (Section 2.2). -/
theorem hasDerivAt_nonzeroSumCorotatingCoord {Γ₁ Γ₂ : ℝ} (hΓ : Γ₁ + Γ₂ ≠ 0)
    {z₁₀ z₂₀ : ℂ} (hd : z₁₀ ≠ z₂₀) {z : ℝ → ℂ} {t : ℝ}
    (hz : HasDerivAt z
      (star (twoPassiveConjugateVelocity Γ₁ Γ₂ (nonzeroSumVortex₁ Γ₁ Γ₂ z₁₀ z₂₀ t)
        (nonzeroSumVortex₂ Γ₁ Γ₂ z₁₀ z₂₀ t) (z t))) t) :
    HasDerivAt (fun s : ℝ ↦ nonzeroSumCorotatingCoord Γ₁ Γ₂ z₁₀ z₂₀ s (z s))
      (star (nonzeroSumCorotatingConjugateVelocity Γ₁ Γ₂ (z₁₀ - z₂₀)
        (nonzeroSumCorotatingCoord Γ₁ Γ₂ z₁₀ z₂₀ t (z t)))) t := by
  set d : ℂ := z₁₀ - z₂₀
  set θ : ℝ := vortexAngularVelocity Γ₁ Γ₂ d
  set E : ℝ → ℂ := fun s ↦ Complex.exp (-(θ * s : ℝ) * Complex.I)
  set E_pos : ℂ := Complex.exp (((θ * t : ℝ) : ℂ) * Complex.I)
  set w : ℂ := nonzeroSumCorotatingCoord Γ₁ Γ₂ z₁₀ z₂₀ t (z t)
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hd
  have hstar_d : star d ≠ 0 := star_ne_zero.mpr hd_ne
  have hE_pos_ne : E_pos ≠ 0 := Complex.exp_ne_zero _
  have hd_norm : Complex.normSq d ≠ 0 := (Complex.normSq_pos.mpr hd_ne).ne'
  have hd_normC : ((Complex.normSq d : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_norm
  have hΓC : ((Γ₁ + Γ₂ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΓ
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hE : HasDerivAt E ((-((θ : ℂ) * Complex.I)) * E t) t := by
    have hlin :
        HasDerivAt (fun s : ℝ ↦ -(θ * s : ℝ) * Complex.I) (-((θ : ℂ) * Complex.I)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ ((θ * s : ℝ) : ℂ)) (θ : ℂ) t := by
        simpa using ((hasDerivAt_id t).const_mul θ).ofReal_comp
      simpa using (h1.neg).mul_const Complex.I
    simpa [E, mul_comm] using hlin.cexp
  have hq : HasDerivAt (fun s : ℝ ↦ (z s - centerOfVorticity Γ₁ Γ₂ z₁₀ z₂₀) / d)
      (star (twoPassiveConjugateVelocity Γ₁ Γ₂ (nonzeroSumVortex₁ Γ₁ Γ₂ z₁₀ z₂₀ t)
        (nonzeroSumVortex₂ Γ₁ Γ₂ z₁₀ z₂₀ t) (z t)) / d) t :=
    (hz.sub_const _).div_const d
  have hprod := hq.fun_mul hE
  have hfun : (fun s : ℝ ↦ nonzeroSumCorotatingCoord Γ₁ Γ₂ z₁₀ z₂₀ s (z s)) =
      fun s : ℝ ↦ ((z s - centerOfVorticity Γ₁ Γ₂ z₁₀ z₂₀) / d) * E s := by
    ext s
    rw [nonzeroSumCorotatingCoord_def]
  rw [hfun]
  convert hprod using 1
  have hw_eq : w = ((z t - centerOfVorticity Γ₁ Γ₂ z₁₀ z₂₀) / d) * E t := by
    dsimp [w]
    rw [nonzeroSumCorotatingCoord_def]
  have hexp_cancel : E_pos * E t = 1 := by
    dsimp [E_pos, E]
    rw [← Complex.exp_add]
    have : ((θ * t : ℝ) : ℂ) * Complex.I + -(θ * t : ℝ) * Complex.I = 0 := by ring
    rw [this, Complex.exp_zero]
  have hz_sub₁ : z t - nonzeroSumVortex₁ Γ₁ Γ₂ z₁₀ z₂₀ t =
      d * E_pos * (w - ((1 - circulationRatio Γ₁ Γ₂ : ℝ) : ℂ)) := by
    rw [nonzeroSumVortex₁_def, hw_eq]
    change z t - (centerOfVorticity Γ₁ Γ₂ z₁₀ z₂₀ +
        ((1 - circulationRatio Γ₁ Γ₂ : ℝ) : ℂ) * d * E_pos) =
      d * E_pos * (((z t - centerOfVorticity Γ₁ Γ₂ z₁₀ z₂₀) / d) * E t -
        ((1 - circulationRatio Γ₁ Γ₂ : ℝ) : ℂ))
    calc
      z t - (centerOfVorticity Γ₁ Γ₂ z₁₀ z₂₀ +
            ((1 - circulationRatio Γ₁ Γ₂ : ℝ) : ℂ) * d * E_pos)
        = d * ((z t - centerOfVorticity Γ₁ Γ₂ z₁₀ z₂₀) / d) * 1 -
            ((1 - circulationRatio Γ₁ Γ₂ : ℝ) : ℂ) * d * E_pos := by
            field_simp [hd_ne]
            ring
      _ = d * ((z t - centerOfVorticity Γ₁ Γ₂ z₁₀ z₂₀) / d) * (E_pos * E t) -
            ((1 - circulationRatio Γ₁ Γ₂ : ℝ) : ℂ) * d * E_pos := by rw [hexp_cancel]
      _ = d * E_pos * (((z t - centerOfVorticity Γ₁ Γ₂ z₁₀ z₂₀) / d) * E t -
            ((1 - circulationRatio Γ₁ Γ₂ : ℝ) : ℂ)) := by ring
  have hz_sub₂ : z t - nonzeroSumVortex₂ Γ₁ Γ₂ z₁₀ z₂₀ t =
      d * E_pos * (w + ((circulationRatio Γ₁ Γ₂ : ℝ) : ℂ)) := by
    rw [nonzeroSumVortex₂_def, hw_eq]
    change z t - (centerOfVorticity Γ₁ Γ₂ z₁₀ z₂₀ -
        ((circulationRatio Γ₁ Γ₂ : ℝ) : ℂ) * d * E_pos) =
      d * E_pos * (((z t - centerOfVorticity Γ₁ Γ₂ z₁₀ z₂₀) / d) * E t +
        ((circulationRatio Γ₁ Γ₂ : ℝ) : ℂ))
    calc
      z t - (centerOfVorticity Γ₁ Γ₂ z₁₀ z₂₀ -
            ((circulationRatio Γ₁ Γ₂ : ℝ) : ℂ) * d * E_pos)
        = d * ((z t - centerOfVorticity Γ₁ Γ₂ z₁₀ z₂₀) / d) * 1 +
            ((circulationRatio Γ₁ Γ₂ : ℝ) : ℂ) * d * E_pos := by
            field_simp [hd_ne]
            ring
      _ = d * ((z t - centerOfVorticity Γ₁ Γ₂ z₁₀ z₂₀) / d) * (E_pos * E t) +
            ((circulationRatio Γ₁ Γ₂ : ℝ) : ℂ) * d * E_pos := by rw [hexp_cancel]
      _ = d * E_pos * (((z t - centerOfVorticity Γ₁ Γ₂ z₁₀ z₂₀) / d) * E t +
            ((circulationRatio Γ₁ Γ₂ : ℝ) : ℂ)) := by ring
  rw [nonzeroSumCorotatingConjugateVelocity_def, twoPassiveConjugateVelocity_def,
    hz_sub₁, hz_sub₂]
  simp only [star_def, map_mul, map_div₀, map_add, map_sub, conj_ofReal, conj_I, map_one,
    map_ofNat, Complex.conj_conj]
  have hE_star : starRingEnd ℂ E_pos = E t := by
    dsimp [E, E_pos]
    rw [← Complex.star_def, star_exp_real_mul_I]
  have hmul_conj : d * starRingEnd ℂ d = ((Complex.normSq d : ℝ) : ℂ) := Complex.mul_conj d
  have hE_ne : E t ≠ 0 := Complex.exp_ne_zero _
  set γ := circulationRatio Γ₁ Γ₂
  have hΓ₁ : (Γ₁ : ℂ) = (γ : ℂ) * ((Γ₁ + Γ₂ : ℝ) : ℂ) := by
    dsimp [γ]
    rw [circulationRatio_def, Complex.ofReal_div]
    field_simp [hΓC]
  have hΓ₂ : (Γ₂ : ℂ) = ((1 - γ : ℝ) : ℂ) * ((Γ₁ + Γ₂ : ℝ) : ℂ) := by
    dsimp [γ]
    rw [one_sub_circulationRatio hΓ, Complex.ofReal_div]
    field_simp [hΓC]
  have hterm_alg (A X : ℂ) :
      (A / (starRingEnd ℂ d * E t * X)) / d * E t =
        A / (((Complex.normSq d : ℝ) : ℂ) * X) := by
    rw [← hmul_conj]
    field_simp [hstar_d, hd_ne, hE_ne]
  have hrot_term :
      ((Γ₁ + Γ₂ : ℝ) : ℂ) / (2 * (Real.pi : ℂ) * ((Complex.normSq d : ℝ) : ℂ) * (-Complex.I)) *
        (-w) = ((z t - centerOfVorticity Γ₁ Γ₂ z₁₀ z₂₀) / d) * (-((θ : ℂ) * Complex.I) * E t) := by
    rw [hw_eq]
    dsimp [θ]
    rw [vortexAngularVelocity_def, Complex.ofReal_div]
    field_simp [hpiC, hd_normC, Complex.I_ne_zero]
    push_cast
    rw [Complex.I_sq]
    ring
  rw [hΓ₁, hΓ₂, hE_star]
  set W₁ := starRingEnd ℂ w - ((1 - γ : ℝ) : ℂ)
  set W₂ := starRingEnd ℂ w + (γ : ℂ)
  calc
    ((Γ₁ + Γ₂ : ℝ) : ℂ) / (2 * (Real.pi : ℂ) * ((Complex.normSq d : ℝ) : ℂ) * (-Complex.I)) *
        ((γ : ℂ) / W₁ + ((1 - γ : ℝ) : ℂ) / W₂ - w)
      = (1 / (2 * (Real.pi : ℂ) * (-Complex.I))) *
          (((γ : ℂ) * ((Γ₁ + Γ₂ : ℝ) : ℂ)) / (((Complex.normSq d : ℝ) : ℂ) * W₁) +
            (((1 - γ : ℝ) : ℂ) * ((Γ₁ + Γ₂ : ℝ) : ℂ)) / (((Complex.normSq d : ℝ) : ℂ) * W₂)) +
          ((Γ₁ + Γ₂ : ℝ) : ℂ) /
            (2 * (Real.pi : ℂ) * ((Complex.normSq d : ℝ) : ℂ) * (-Complex.I)) * (-w) := by
          field_simp [hpiC, hd_normC, Complex.I_ne_zero]
          ring
    _ = ((1 / (2 * (Real.pi : ℂ) * (-Complex.I))) *
          (((γ : ℂ) * ((Γ₁ + Γ₂ : ℝ) : ℂ)) / (starRingEnd ℂ d * E t * W₁) +
            (((1 - γ : ℝ) : ℂ) * ((Γ₁ + Γ₂ : ℝ) : ℂ)) / (starRingEnd ℂ d * E t * W₂)) / d) *
          E t + ((z t - centerOfVorticity Γ₁ Γ₂ z₁₀ z₂₀) / d) * (-((θ : ℂ) * Complex.I) * E t) := by
          rw [hrot_term, ← hterm_alg _ W₁, ← hterm_alg _ W₂]
          ring

/-! ### 3. Stagnation points, off-axis points $p_{3,4}$, and collinear cubic `\label{eq:cubic}` -/

/-- Algebraic characterization of stagnation points $\dot{w}^* = 0$ in the co-rotating frame:
$$(1 - \lvert w\rvert^2) w + \gamma(1 - \gamma) w^* = (1 - 2\gamma)(1 - \lvert w\rvert^2)$$
(Section 2.2). -/
theorem nonzeroSum_stagnation_iff {Γ₁ Γ₂ : ℝ} (hΓ : Γ₁ + Γ₂ ≠ 0) {d w : ℂ} (hd : d ≠ 0)
    (hw₁ : w ≠ ((1 - circulationRatio Γ₁ Γ₂ : ℝ) : ℂ))
    (hw₂ : w ≠ -((circulationRatio Γ₁ Γ₂ : ℝ) : ℂ)) :
    nonzeroSumCorotatingConjugateVelocity Γ₁ Γ₂ d w = 0 ↔
      (1 - ((Complex.normSq w : ℝ) : ℂ)) * w +
        ((circulationRatio Γ₁ Γ₂ * (1 - circulationRatio Γ₁ Γ₂) : ℝ) : ℂ) * star w =
        (((1 - 2 * circulationRatio Γ₁ Γ₂) * (1 - Complex.normSq w) : ℝ) : ℂ) := by
  set γ := circulationRatio Γ₁ Γ₂
  have hΓC : ((Γ₁ + Γ₂ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΓ
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hd_normC : ((Complex.normSq d : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hd).ne'
  have hpre : ((Γ₁ + Γ₂ : ℝ) : ℂ) /
      (2 * (Real.pi : ℂ) * ((Complex.normSq d : ℝ) : ℂ) * Complex.I) ≠ 0 :=
    div_ne_zero hΓC (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpiC) hd_normC)
      Complex.I_ne_zero)
  have h1 : w - ((1 - γ : ℝ) : ℂ) ≠ 0 := sub_ne_zero.mpr hw₁
  have h2 : w + (γ : ℂ) ≠ 0 := by
    intro h
    apply hw₂
    calc
      w = w + (γ : ℂ) - (γ : ℂ) := by ring
      _ = -((γ : ℝ) : ℂ) := by rw [h, zero_sub]
  have hnorm : star w * w = ((Complex.normSq w : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def]
    exact Complex.mul_conj w
  rw [nonzeroSumCorotatingConjugateVelocity_def]
  change ((Γ₁ + Γ₂ : ℝ) : ℂ) /
      (2 * (Real.pi : ℂ) * ((Complex.normSq d : ℝ) : ℂ) * Complex.I) *
      ((γ : ℂ) / (w - ((1 - γ : ℝ) : ℂ)) + ((1 - γ : ℝ) : ℂ) / (w + (γ : ℂ)) - star w) = 0 ↔ _
  rw [mul_eq_zero, or_iff_right hpre, sub_eq_zero]
  push_cast
  have h1' : w - (1 - (γ : ℂ)) ≠ 0 := by
    push_cast at h1
    exact h1
  constructor
  · intro h
    have hmul := congr_arg (fun z : ℂ ↦ z * (w - (1 - (γ : ℂ))) * (w + (γ : ℂ))) h
    field_simp [h1', h2] at hmul
    linear_combination hmul + (w - (1 - 2 * (γ : ℂ))) * hnorm
  · intro h
    have hnum : (γ : ℂ) * (w + (γ : ℂ)) + (1 - (γ : ℂ)) * (w - (1 - (γ : ℂ))) =
        star w * (w - (1 - (γ : ℂ))) * (w + (γ : ℂ)) := by
      linear_combination h - (w - (1 - 2 * (γ : ℂ))) * hnorm
    field_simp [h1', h2]
    linear_combination hnum

/-- Real and imaginary part splitting of the complex stagnation equation for $w = x + iy$
(Section 2.2). -/
theorem nonzeroSum_stagnation_re_im_iff (γ x y : ℝ) :
    let w : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
    (1 - ((Complex.normSq w : ℝ) : ℂ)) * w + ((γ * (1 - γ) : ℝ) : ℂ) * star w =
        (((1 - 2 * γ) * (1 - Complex.normSq w) : ℝ) : ℂ) ↔
      ((1 - (x ^ 2 + y ^ 2)) * x + γ * (1 - γ) * x = (1 - 2 * γ) * (1 - (x ^ 2 + y ^ 2)) ∧
       (1 - (x ^ 2 + y ^ 2)) * y - γ * (1 - γ) * y = 0) := by
  intro w
  have hw_re : w.re = x := by simp [w]
  have hw_im : w.im = y := by simp [w]
  have hnsq : Complex.normSq w = x ^ 2 + y ^ 2 := by
    rw [Complex.normSq_apply, hw_re, hw_im]
    ring
  rw [Complex.ext_iff]
  simp only [add_re, sub_re, mul_re, Complex.one_re, Complex.one_im, ofReal_re, ofReal_im,
    star_def, conj_re, conj_im, add_im, sub_im, mul_im, hw_re, hw_im, hnsq]
  constructor
  · rintro ⟨hre, him⟩
    refine ⟨?_, ?_⟩ <;> linarith
  · rintro ⟨hre, him⟩
    refine ⟨?_, ?_⟩ <;> linarith

/-- Positive off-axis equilateral stagnation point $p_3 = \left(\frac{1 - 2\gamma}{2},
\frac{\sqrt{3}}{2}\right)$ (Section 2.2). -/
noncomputable def nonzeroSumOffAxisStagnation_pos (γ : ℝ) : ℝ × ℝ :=
  ((1 - 2 * γ) / 2, √3 / 2)

lemma nonzeroSumOffAxisStagnation_pos_def (γ : ℝ) :
    nonzeroSumOffAxisStagnation_pos γ = ((1 - 2 * γ) / 2, √3 / 2) :=
  rfl

/-- Negative off-axis equilateral stagnation point $p_4 = \left(\frac{1 - 2\gamma}{2},
-\frac{\sqrt{3}}{2}\right)$ (Section 2.2). -/
noncomputable def nonzeroSumOffAxisStagnation_neg (γ : ℝ) : ℝ × ℝ :=
  ((1 - 2 * γ) / 2, -(√3 / 2))

lemma nonzeroSumOffAxisStagnation_neg_def (γ : ℝ) :
    nonzeroSumOffAxisStagnation_neg γ = ((1 - 2 * γ) / 2, -(√3 / 2)) :=
  rfl

/-- Off-axis stagnation points ($y \neq 0$) for $\gamma \notin \{0, 1\}$ are uniquely $p_3$ and
$p_4$ (Section 2.2). -/
theorem nonzeroSum_offAxis_stagnation_iff {γ x y : ℝ} (hγ0 : γ ≠ 0) (hγ1 : γ ≠ 1) (hy : y ≠ 0) :
    ((1 - (x ^ 2 + y ^ 2)) * x + γ * (1 - γ) * x = (1 - 2 * γ) * (1 - (x ^ 2 + y ^ 2)) ∧
     (1 - (x ^ 2 + y ^ 2)) * y - γ * (1 - γ) * y = 0) ↔
      ((x, y) = nonzeroSumOffAxisStagnation_pos γ ∨
       (x, y) = nonzeroSumOffAxisStagnation_neg γ) := by
  have hsq3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · rintro ⟨hre, him⟩
    have him' : (1 - (x ^ 2 + y ^ 2) - γ * (1 - γ)) * y = 0 := by linear_combination him
    have hcirc : 1 - (x ^ 2 + y ^ 2) = γ * (1 - γ) := by
      rcases mul_eq_zero.mp him' with h0 | hy0
      · linarith
      · exact False.elim (hy hy0)
    rw [hcirc] at hre
    have hfac : γ * (1 - γ) * (2 * x - (1 - 2 * γ)) = 0 := by linear_combination hre
    have hγprod : γ * (1 - γ) ≠ 0 := mul_ne_zero hγ0 (sub_ne_zero.mpr hγ1.symm)
    have hx : x = (1 - 2 * γ) / 2 := by
      rcases mul_eq_zero.mp hfac with h0 | hx0
      · exact False.elim (hγprod h0)
      · linarith
    have hy_sq : y ^ 2 = (√3 / 2) ^ 2 := by
      rw [hx] at hcirc
      calc
        y ^ 2 = 3 / 4 := by linarith
        _ = (√3) ^ 2 / 4 := by rw [hsq3]
        _ = (√3 / 2) ^ 2 := by ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq with hy_pos | hy_neg
    · left
      rw [nonzeroSumOffAxisStagnation_pos_def, Prod.mk.injEq]
      exact ⟨hx, hy_pos⟩
    · right
      rw [nonzeroSumOffAxisStagnation_neg_def, Prod.mk.injEq]
      exact ⟨hx, hy_neg⟩
  · rintro (hpos | hneg)
    · rw [nonzeroSumOffAxisStagnation_pos_def, Prod.mk.injEq] at hpos
      rcases hpos with ⟨rfl, rfl⟩
      have hcirc : 1 - (((1 - 2 * γ) / 2) ^ 2 + (√3 / 2) ^ 2) = γ * (1 - γ) := by
        calc
          1 - (((1 - 2 * γ) / 2) ^ 2 + (√3 / 2) ^ 2)
            = 1 - ((1 - 2 * γ) / 2) ^ 2 - (√3) ^ 2 / 4 := by ring
          _ = 1 - ((1 - 2 * γ) / 2) ^ 2 - 3 / 4 := by rw [hsq3]
          _ = γ * (1 - γ) := by ring
      rw [hcirc]
      constructor <;> ring
    · rw [nonzeroSumOffAxisStagnation_neg_def, Prod.mk.injEq] at hneg
      rcases hneg with ⟨rfl, rfl⟩
      have hcirc : 1 - (((1 - 2 * γ) / 2) ^ 2 + (-(√3 / 2)) ^ 2) = γ * (1 - γ) := by
        calc
          1 - (((1 - 2 * γ) / 2) ^ 2 + (-(√3 / 2)) ^ 2)
            = 1 - ((1 - 2 * γ) / 2) ^ 2 - (√3) ^ 2 / 4 := by ring
          _ = 1 - ((1 - 2 * γ) / 2) ^ 2 - 3 / 4 := by rw [hsq3]
          _ = γ * (1 - γ) := by ring
      rw [hcirc]
      constructor <;> ring

/-- Cubic polynomial
$$P_\gamma(x) = x^3 + (2\gamma - 1) x^2 + [\gamma(\gamma - 1) - 1] x + (1 - 2\gamma)$$
governing collinear ($y = 0$) stagnation points (`\label{eq:cubic}`, Section 2.2). -/
def nonzeroSumCubic (γ x : ℝ) : ℝ :=
  x ^ 3 + (2 * γ - 1) * x ^ 2 + (γ * (γ - 1) - 1) * x + (1 - 2 * γ)

lemma nonzeroSumCubic_def (γ x : ℝ) :
    nonzeroSumCubic γ x =
      x ^ 3 + (2 * γ - 1) * x ^ 2 + (γ * (γ - 1) - 1) * x + (1 - 2 * γ) :=
  rfl

lemma nonzeroSumCubic_one_sub (γ : ℝ) : nonzeroSumCubic γ (1 - γ) = -γ := by
  rw [nonzeroSumCubic_def]
  ring

lemma nonzeroSumCubic_neg (γ : ℝ) : nonzeroSumCubic γ (-γ) = 1 - γ := by
  rw [nonzeroSumCubic_def]
  ring

/-- Along the real axis ($y = 0$), the stagnation condition is equivalent to
`nonzeroSumCubic γ x = 0` (`\label{eq:cubic}`, Section 2.2). -/
theorem nonzeroSum_collinear_stagnation_iff (γ x : ℝ) :
    ((1 - (x ^ 2 + 0 ^ 2)) * x + γ * (1 - γ) * x = (1 - 2 * γ) * (1 - (x ^ 2 + 0 ^ 2)) ∧
     (1 - (x ^ 2 + 0 ^ 2)) * 0 - γ * (1 - γ) * 0 = 0) ↔
      nonzeroSumCubic γ x = 0 := by
  rw [nonzeroSumCubic_def]
  constructor
  · rintro ⟨hre, _⟩
    linear_combination -hre
  · intro hcub
    refine ⟨?_, by ring⟩
    linear_combination -hcub

/-- Discriminant $\Delta(\gamma) = -\gamma(\gamma - 1)(3\gamma^2 - 3\gamma + 32)$ of the collinear
stagnation cubic `\label{eq:cubic}` (Section 2.2). -/
def nonzeroSumCubicDiscriminant (γ : ℝ) : ℝ :=
  -γ * (γ - 1) * (3 * γ ^ 2 - 3 * γ + 32)

lemma nonzeroSumCubicDiscriminant_def (γ : ℝ) :
    nonzeroSumCubicDiscriminant γ = -γ * (γ - 1) * (3 * γ ^ 2 - 3 * γ + 32) :=
  rfl

private lemma three_sq_sub_three_add_32_pos (γ : ℝ) : 0 < 3 * γ ^ 2 - 3 * γ + 32 := by
  have : 3 * γ ^ 2 - 3 * γ + 32 = 3 * (γ - 1 / 2) ^ 2 + 125 / 4 := by ring
  rw [this]
  positivity

/-- The discriminant $\Delta(\gamma)$ is strictly positive iff $\gamma \in (0, 1)$
(Section 2.2). -/
theorem nonzeroSumCubicDiscriminant_pos_iff (γ : ℝ) :
    0 < nonzeroSumCubicDiscriminant γ ↔ γ ∈ Set.Ioo 0 1 := by
  rw [nonzeroSumCubicDiscriminant_def, Set.mem_Ioo]
  have hq : 0 < 3 * γ ^ 2 - 3 * γ + 32 := three_sq_sub_three_add_32_pos γ
  have hfac : -γ * (γ - 1) * (3 * γ ^ 2 - 3 * γ + 32) =
      (γ * (1 - γ)) * (3 * γ ^ 2 - 3 * γ + 32) := by ring
  rw [hfac, mul_pos_iff_of_pos_right hq]
  constructor
  · intro h
    rcases mul_pos_iff.mp h with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact ⟨h0, sub_pos.mp h1⟩
    · linarith
  · rintro ⟨h0, h1⟩
    exact mul_pos h0 (sub_pos.mpr h1)

/-- The discriminant $\Delta(\gamma)$ is strictly negative iff
$\gamma \in \mathbb{R} \setminus [0, 1]$ (Section 2.2). -/
theorem nonzeroSumCubicDiscriminant_neg_iff (γ : ℝ) :
    nonzeroSumCubicDiscriminant γ < 0 ↔ γ ∉ Set.Icc 0 1 := by
  rw [nonzeroSumCubicDiscriminant_def, Set.mem_Icc, not_and_or, not_le, not_le]
  have hq : 0 < 3 * γ ^ 2 - 3 * γ + 32 := three_sq_sub_three_add_32_pos γ
  have hfac : -γ * (γ - 1) * (3 * γ ^ 2 - 3 * γ + 32) =
      (γ * (1 - γ)) * (3 * γ ^ 2 - 3 * γ + 32) := by ring
  rw [hfac, mul_neg_iff]
  constructor
  · rintro (⟨_, hqneg⟩ | ⟨hprod, _⟩)
    · linarith
    · rcases mul_neg_iff.mp hprod with ⟨_, h1⟩ | ⟨h0, _⟩
      · exact Or.inr (sub_neg.mp h1)
      · exact Or.inl h0
  · rintro (h0 | h1)
    · exact Or.inr ⟨mul_neg_of_neg_of_pos h0 (by linarith), hq⟩
    · exact Or.inr ⟨mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr h1), hq⟩

/-- The discriminant $\Delta(\gamma)$ vanishes iff $\gamma = 0$ or $\gamma = 1$ (Section 2.2). -/
theorem nonzeroSumCubicDiscriminant_eq_zero_iff (γ : ℝ) :
    nonzeroSumCubicDiscriminant γ = 0 ↔ γ = 0 ∨ γ = 1 := by
  rw [nonzeroSumCubicDiscriminant_def]
  have hq : 3 * γ ^ 2 - 3 * γ + 32 ≠ 0 := (three_sq_sub_three_add_32_pos γ).ne'
  simp only [mul_eq_zero, neg_eq_zero, sub_eq_zero, or_iff_left hq]

/-! ### 4. Trigonometric and hyperbolic closed-form roots -/

private lemma gamma_sq_sub_gamma_add_four_pos (γ : ℝ) : 0 < γ ^ 2 - γ + 4 := by
  have : γ ^ 2 - γ + 4 = (γ - 1 / 2) ^ 2 + 15 / 4 := by ring
  rw [this]
  positivity

private lemma depressed_cubic_algebra (γ t : ℝ) :
    nonzeroSumCubic γ (-(2 * γ - 1) / 3 + t) =
      t ^ 3 - ((γ ^ 2 - γ + 4) / 3) * t -
        ((2 * γ - 1) * (γ ^ 2 - γ + 16)) / 27 := by
  rw [nonzeroSumCubic_def]
  ring

private lemma cubic_discriminant_radicand_identity (γ : ℝ) :
    4 * (γ ^ 2 - γ + 4) ^ 3 - ((2 * γ - 1) * (γ ^ 2 - γ + 16)) ^ 2 =
      27 * nonzeroSumCubicDiscriminant γ := by
  rw [nonzeroSumCubicDiscriminant_def]
  ring

private lemma rpow_three_halves_eq_sqrt_cubed {a : ℝ} (ha : 0 ≤ a) :
    a ^ (3 / 2 : ℝ) = (√a) ^ 3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ha]
  norm_num

private lemma cos_three_mul (θ : ℝ) :
    Real.cos (3 * θ) = 4 * (Real.cos θ) ^ 3 - 3 * Real.cos θ := by
  have h1 : 3 * θ = 2 * θ + θ := by ring
  rw [h1, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
  have hsin : (Real.sin θ) ^ 2 = 1 - (Real.cos θ) ^ 2 := Real.sin_sq θ
  calc
    (2 * (Real.cos θ) ^ 2 - 1) * Real.cos θ - 2 * Real.sin θ * Real.cos θ * Real.sin θ
      = 2 * (Real.cos θ) ^ 3 - Real.cos θ - 2 * Real.cos θ * (Real.sin θ) ^ 2 := by ring
    _ = 2 * (Real.cos θ) ^ 3 - Real.cos θ - 2 * Real.cos θ * (1 - (Real.cos θ) ^ 2) := by
          rw [hsin]
    _ = 4 * (Real.cos θ) ^ 3 - 3 * Real.cos θ := by ring

private lemma cosh_three_mul (u : ℝ) :
    Real.cosh (3 * u) = 4 * (Real.cosh u) ^ 3 - 3 * Real.cosh u := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have h1 : Real.exp (3 * u) = (Real.exp u) ^ 3 := by
    rw [← Real.exp_nat_mul]
    congr 1
  have h2 : Real.exp (-(3 * u)) = (Real.exp (-u)) ^ 3 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have h3 : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [h1, h2]
  linear_combination -(3 / 2 * (Real.exp u + Real.exp (-u))) * h3

/-- Trigonometric closed-form roots
$$x_k = -\frac{2\gamma - 1}{3} + \frac{2}{3}\sqrt{\gamma^2 - \gamma + 4}
  \cos\left[\frac{1}{3}\cos^{-1}\left(\frac{(2\gamma - 1)(\gamma^2 - \gamma + 16)}
  {2(\gamma^2 - \gamma + 4)^{3/2}}\right) - \frac{2k\pi}{3}\right]$$
for $k \in \{0, 1, 2\}$ when $\gamma \in (0, 1)$ (`\label{eq:x_k}`, Section 2.2). -/
noncomputable def nonzeroSumTrigRoot (γ : ℝ) (k : Fin 3) : ℝ :=
  -(2 * γ - 1) / 3 +
    (2 / 3) * √(γ ^ 2 - γ + 4) *
      Real.cos ((1 / 3) * Real.arccos
        (((2 * γ - 1) * (γ ^ 2 - γ + 16)) / (2 * (γ ^ 2 - γ + 4) ^ (3 / 2 : ℝ))) -
        (2 * (k : ℝ) * Real.pi) / 3)

lemma nonzeroSumTrigRoot_def (γ : ℝ) (k : Fin 3) :
    nonzeroSumTrigRoot γ k =
      -(2 * γ - 1) / 3 +
        (2 / 3) * √(γ ^ 2 - γ + 4) *
          Real.cos ((1 / 3) * Real.arccos
            (((2 * γ - 1) * (γ ^ 2 - γ + 16)) / (2 * (γ ^ 2 - γ + 4) ^ (3 / 2 : ℝ))) -
            (2 * (k : ℝ) * Real.pi) / 3) :=
  rfl

private lemma trig_arccos_arg_mem_Ioo {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) :
    ((2 * γ - 1) * (γ ^ 2 - γ + 16)) / (2 * (γ ^ 2 - γ + 4) ^ (3 / 2 : ℝ)) ∈
      Set.Ioo (-1 : ℝ) 1 := by
  set a := γ ^ 2 - γ + 4
  have ha : 0 < a := gamma_sq_sub_gamma_add_four_pos γ
  have hrpow : a ^ (3 / 2 : ℝ) = (√a) ^ 3 := rpow_three_halves_eq_sqrt_cubed ha.le
  have hden : 0 < 2 * a ^ (3 / 2 : ℝ) := by positivity
  have hdisc : 0 < nonzeroSumCubicDiscriminant γ :=
    (nonzeroSumCubicDiscriminant_pos_iff γ).mpr hγ
  have hid := cubic_discriminant_radicand_identity γ
  have hRsq : (√a) ^ 2 = a := Real.sq_sqrt ha.le
  have hden_sq : (2 * a ^ (3 / 2 : ℝ)) ^ 2 = 4 * a ^ 3 := by
    rw [hrpow]
    calc
      (2 * (√a) ^ 3) ^ 2 = 4 * ((√a) ^ 2) ^ 3 := by ring
      _ = 4 * a ^ 3 := by rw [hRsq]
  have hsq_lt : ((2 * γ - 1) * (γ ^ 2 - γ + 16)) ^ 2 < (2 * a ^ (3 / 2 : ℝ)) ^ 2 := by
    rw [hden_sq]
    dsimp [a]
    linarith
  rw [Set.mem_Ioo, lt_div_iff₀ hden, div_lt_iff₀ hden, neg_one_mul, one_mul]
  exact abs_lt_of_sq_lt_sq' hsq_lt hden.le

/-- For $\gamma \in (0, 1)$, each `nonzeroSumTrigRoot γ k` ($k = 0, 1, 2$) is a real root of
`nonzeroSumCubic γ` (`\label{eq:x_k}`, Section 2.2). -/
theorem nonzeroSumTrigRoot_isRoot {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) (k : Fin 3) :
    nonzeroSumCubic γ (nonzeroSumTrigRoot γ k) = 0 := by
  set a := γ ^ 2 - γ + 4
  have ha : 0 < a := gamma_sq_sub_gamma_add_four_pos γ
  have hrpow : a ^ (3 / 2 : ℝ) = (√a) ^ 3 := rpow_three_halves_eq_sqrt_cubed ha.le
  have hRsq : (√a) ^ 2 = a := Real.sq_sqrt ha.le
  set A := ((2 * γ - 1) * (γ ^ 2 - γ + 16)) / (2 * a ^ (3 / 2 : ℝ))
  have hA := trig_arccos_arg_mem_Ioo hγ
  set θ := (1 / 3) * Real.arccos A - (2 * (k : ℝ) * Real.pi) / 3
  have h3θ : 3 * θ = Real.arccos A - (k : ℕ) * (2 * Real.pi) := by
    dsimp [θ]
    ring
  have hcos3 : Real.cos (3 * θ) = A := by
    rw [h3θ, Real.cos_sub_nat_mul_two_pi, Real.cos_arccos hA.1.le hA.2.le]
  rw [nonzeroSumTrigRoot_def, depressed_cubic_algebra]
  change ((2 / 3) * √a * Real.cos θ) ^ 3 - (a / 3) * ((2 / 3) * √a * Real.cos θ) -
    ((2 * γ - 1) * (γ ^ 2 - γ + 16)) / 27 = 0
  have hden_ne : 2 * a ^ (3 / 2 : ℝ) ≠ 0 := by positivity
  have hnum : (2 * γ - 1) * (γ ^ 2 - γ + 16) = 2 * (√a) ^ 3 * A := by
    dsimp [A]
    rw [hrpow]
    field_simp [hden_ne]
  calc
    ((2 / 3) * √a * Real.cos θ) ^ 3 - (a / 3) * ((2 / 3) * √a * Real.cos θ) -
        ((2 * γ - 1) * (γ ^ 2 - γ + 16)) / 27
      = (2 / 27) * (√a) ^ 3 * (4 * (Real.cos θ) ^ 3) -
          (2 / 9) * ((√a) ^ 2 * √a) * Real.cos θ -
          (2 * (√a) ^ 3 * A) / 27 := by rw [hRsq, hnum]; ring
    _ = (2 / 27) * (√a) ^ 3 * (4 * (Real.cos θ) ^ 3 - 3 * Real.cos θ - A) := by ring
    _ = (2 / 27) * (√a) ^ 3 * (Real.cos (3 * θ) - A) := by rw [← cos_three_mul]
    _ = 0 := by rw [hcos3, sub_self, mul_zero]

/-- For $\gamma \in (0, 1)$, the three trigonometric roots are strictly ordered:
$x_2 < x_1 < x_0$. -/
theorem nonzeroSumTrigRoot_strictAnti {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) :
    StrictAnti (nonzeroSumTrigRoot γ) := by
  have ha : 0 < γ ^ 2 - γ + 4 := gamma_sq_sub_gamma_add_four_pos γ
  have hR : 0 < (2 / 3) * √(γ ^ 2 - γ + 4) := by positivity
  have hA := trig_arccos_arg_mem_Ioo hγ
  set φ := Real.arccos
    (((2 * γ - 1) * (γ ^ 2 - γ + 16)) / (2 * (γ ^ 2 - γ + 4) ^ (3 / 2 : ℝ)))
  have hφ0 : 0 < φ := Real.arccos_pos.mpr hA.2
  have hφπ : φ < Real.pi := Real.arccos_lt_pi.mpr hA.1
  have hcos01 : Real.cos ((1 / 3) * φ - 2 * Real.pi / 3) < Real.cos ((1 / 3) * φ) := by
    have heq : Real.cos ((1 / 3) * φ - 2 * Real.pi / 3) =
        Real.cos (2 * Real.pi / 3 - (1 / 3) * φ) := by
      rw [← Real.cos_neg]
      congr 1
      ring
    rw [heq]
    exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith)
  have hcos12 : Real.cos ((1 / 3) * φ - 4 * Real.pi / 3) <
      Real.cos ((1 / 3) * φ - 2 * Real.pi / 3) := by
    have heq1 : Real.cos ((1 / 3) * φ - 2 * Real.pi / 3) =
        Real.cos (2 * Real.pi / 3 - (1 / 3) * φ) := by
      rw [← Real.cos_neg]
      congr 1
      ring
    have heq2 : Real.cos ((1 / 3) * φ - 4 * Real.pi / 3) =
        Real.cos ((1 / 3) * φ + 2 * Real.pi / 3) := by
      have : (1 / 3) * φ - 4 * Real.pi / 3 = ((1 / 3) * φ + 2 * Real.pi / 3) - 2 * Real.pi := by
        ring
      rw [this, Real.cos_sub_two_pi]
    rw [heq1, heq2]
    exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith)
  have h01 : nonzeroSumTrigRoot γ 1 < nonzeroSumTrigRoot γ 0 := by
    simp only [nonzeroSumTrigRoot_def, Fin.val_one, Fin.val_zero, Nat.cast_zero, Nat.cast_one]
    have h0 : (1 / 3 : ℝ) * φ - 2 * (0 : ℝ) * Real.pi / 3 = (1 / 3) * φ := by ring
    have h1 : (1 / 3 : ℝ) * φ - 2 * (1 : ℝ) * Real.pi / 3 = (1 / 3) * φ - 2 * Real.pi / 3 := by
      ring
    dsimp [φ] at h0 h1
    rw [h0, h1]
    linarith [mul_lt_mul_of_pos_left hcos01 hR]
  have h12 : nonzeroSumTrigRoot γ 2 < nonzeroSumTrigRoot γ 1 := by
    simp only [nonzeroSumTrigRoot_def, Fin.val_two, Fin.val_one, Nat.cast_one, Nat.cast_ofNat]
    have h1 : (1 / 3 : ℝ) * φ - 2 * (1 : ℝ) * Real.pi / 3 = (1 / 3) * φ - 2 * Real.pi / 3 := by
      ring
    have h2 : (1 / 3 : ℝ) * φ - 2 * (2 : ℝ) * Real.pi / 3 = (1 / 3) * φ - 4 * Real.pi / 3 := by
      ring
    dsimp [φ] at h1 h2
    rw [h1, h2]
    linarith [mul_lt_mul_of_pos_left hcos12 hR]
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd hij (lt_irrefl _)
  · exact h01
  · exact h12.trans h01
  · exact absurd hij (not_lt_of_gt (by decide : (0 : Fin 3) < 1))
  · exact absurd hij (lt_irrefl _)
  · exact h12
  · exact absurd hij (not_lt_of_gt (by decide : (0 : Fin 3) < 2))
  · exact absurd hij (not_lt_of_gt (by decide : (1 : Fin 3) < 2))
  · exact absurd hij (lt_irrefl _)

/-- For $\gamma \in (0, 1)$, the three trigonometric roots $x_0, x_1, x_2$ are pairwise distinct. -/
theorem nonzeroSumTrigRoot_injective {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) :
    Function.Injective (nonzeroSumTrigRoot γ) :=
  (nonzeroSumTrigRoot_strictAnti hγ).injective

/-- Hyperbolic closed-form root
$$\overline{x}_0 = -\frac{2\gamma - 1}{3} +
  \frac{2}{3}\,\mathrm{sgn}(\gamma)\sqrt{\gamma^2 - \gamma + 4}
  \cosh\left[\frac{1}{3}\cosh^{-1}\left(\mathrm{sgn}(\gamma)
  \frac{(2\gamma - 1)(\gamma^2 - \gamma + 16)}{2(\gamma^2 - \gamma + 4)^{3/2}}\right)\right]$$
for $\gamma \in \mathbb{R} \setminus [0, 1]$ (`\label{eq:x_0}`, Section 2.2). -/
noncomputable def nonzeroSumHypRoot (γ : ℝ) : ℝ :=
  -(2 * γ - 1) / 3 +
    (2 / 3) * (if 0 < γ then (1 : ℝ) else -1) * √(γ ^ 2 - γ + 4) *
      Real.cosh ((1 / 3) * Real.arcosh
        ((if 0 < γ then (1 : ℝ) else -1) *
          (((2 * γ - 1) * (γ ^ 2 - γ + 16)) / (2 * (γ ^ 2 - γ + 4) ^ (3 / 2 : ℝ)))))

lemma nonzeroSumHypRoot_def (γ : ℝ) :
    nonzeroSumHypRoot γ =
      -(2 * γ - 1) / 3 +
        (2 / 3) * (if 0 < γ then (1 : ℝ) else -1) * √(γ ^ 2 - γ + 4) *
          Real.cosh ((1 / 3) * Real.arcosh
            ((if 0 < γ then (1 : ℝ) else -1) *
              (((2 * γ - 1) * (γ ^ 2 - γ + 16)) / (2 * (γ ^ 2 - γ + 4) ^ (3 / 2 : ℝ))))) :=
  rfl

private lemma hyp_arcosh_arg_gt_one {γ : ℝ} (hγ : γ ∉ Set.Icc 0 1) :
    1 < (if 0 < γ then (1 : ℝ) else -1) *
      (((2 * γ - 1) * (γ ^ 2 - γ + 16)) / (2 * (γ ^ 2 - γ + 4) ^ (3 / 2 : ℝ))) := by
  set s : ℝ := if 0 < γ then 1 else -1
  set a := γ ^ 2 - γ + 4
  have ha : 0 < a := gamma_sq_sub_gamma_add_four_pos γ
  have hrpow : a ^ (3 / 2 : ℝ) = (√a) ^ 3 := rpow_three_halves_eq_sqrt_cubed ha.le
  have hRsq : (√a) ^ 2 = a := Real.sq_sqrt ha.le
  have hden : 0 < 2 * a ^ (3 / 2 : ℝ) := by positivity
  have hdisc : nonzeroSumCubicDiscriminant γ < 0 :=
    (nonzeroSumCubicDiscriminant_neg_iff γ).mpr hγ
  have hid := cubic_discriminant_radicand_identity γ
  have hden_sq : (2 * a ^ (3 / 2 : ℝ)) ^ 2 = 4 * a ^ 3 := by
    rw [hrpow]
    calc
      (2 * (√a) ^ 3) ^ 2 = 4 * ((√a) ^ 2) ^ 3 := by ring
      _ = 4 * a ^ 3 := by rw [hRsq]
  have hsq_gt : (2 * a ^ (3 / 2 : ℝ)) ^ 2 < ((2 * γ - 1) * (γ ^ 2 - γ + 16)) ^ 2 := by
    rw [hden_sq]
    dsimp [a]
    linarith
  have hq16 : 0 < γ ^ 2 - γ + 16 := by
    have : γ ^ 2 - γ + 16 = (γ - 1 / 2) ^ 2 + 63 / 4 := by ring
    rw [this]
    positivity
  have hB_pos : 0 < s * ((2 * γ - 1) * (γ ^ 2 - γ + 16)) := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hγ
    rcases hγ with hlt | hgt
    · have hs : s = -1 := ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr hlt.le h)
      rw [hs]
      have h2γ : 2 * γ - 1 < 0 := by linarith
      nlinarith
    · have hs : s = 1 := ite_eq_left_iff.mpr fun h ↦ False.elim (h (by linarith))
      rw [hs]
      have h2γ : 0 < 2 * γ - 1 := by linarith
      nlinarith
  have hB_sq : (2 * a ^ (3 / 2 : ℝ)) ^ 2 < (s * ((2 * γ - 1) * (γ ^ 2 - γ + 16))) ^ 2 := by
    have hs_sq : s ^ 2 = 1 := by
      dsimp [s]
      split_ifs <;> norm_num
    calc
      (2 * a ^ (3 / 2 : ℝ)) ^ 2 < ((2 * γ - 1) * (γ ^ 2 - γ + 16)) ^ 2 := hsq_gt
      _ = s ^ 2 * ((2 * γ - 1) * (γ ^ 2 - γ + 16)) ^ 2 := by rw [hs_sq, one_mul]
      _ = (s * ((2 * γ - 1) * (γ ^ 2 - γ + 16))) ^ 2 := by ring
  have hlt : 2 * a ^ (3 / 2 : ℝ) < s * ((2 * γ - 1) * (γ ^ 2 - γ + 16)) := by
    nlinarith [hden, hB_pos]
  change 1 < s * (((2 * γ - 1) * (γ ^ 2 - γ + 16)) / (2 * a ^ (3 / 2 : ℝ)))
  rw [← mul_div_assoc, one_lt_div hden]
  exact hlt

/-- For $\gamma \in \mathbb{R} \setminus [0, 1]$, `nonzeroSumHypRoot γ` is a real root of
`nonzeroSumCubic γ` (`\label{eq:x_0}`, Section 2.2). -/
theorem nonzeroSumHypRoot_isRoot {γ : ℝ} (hγ : γ ∉ Set.Icc 0 1) :
    nonzeroSumCubic γ (nonzeroSumHypRoot γ) = 0 := by
  set a := γ ^ 2 - γ + 4
  have ha : 0 < a := gamma_sq_sub_gamma_add_four_pos γ
  have hrpow : a ^ (3 / 2 : ℝ) = (√a) ^ 3 := rpow_three_halves_eq_sqrt_cubed ha.le
  have hRsq : (√a) ^ 2 = a := Real.sq_sqrt ha.le
  set s : ℝ := if 0 < γ then 1 else -1
  have hs_sq : s ^ 2 = 1 := by
    dsimp [s]
    split_ifs <;> norm_num
  have hs_cube : s ^ 3 = s := by
    calc
      s ^ 3 = s ^ 2 * s := by ring
      _ = s := by rw [hs_sq, one_mul]
  set B := s * (((2 * γ - 1) * (γ ^ 2 - γ + 16)) / (2 * a ^ (3 / 2 : ℝ)))
  have hB : 1 < B := hyp_arcosh_arg_gt_one hγ
  set u := (1 / 3) * Real.arcosh B
  have h3u : 3 * u = Real.arcosh B := by
    dsimp [u]
    ring
  have hcosh3 : Real.cosh (3 * u) = B := by
    rw [h3u, Real.cosh_arcosh hB.le]
  rw [nonzeroSumHypRoot_def, depressed_cubic_algebra]
  change ((2 / 3) * s * √a * Real.cosh u) ^ 3 - (a / 3) * ((2 / 3) * s * √a * Real.cosh u) -
    ((2 * γ - 1) * (γ ^ 2 - γ + 16)) / 27 = 0
  have hden_ne : 2 * a ^ (3 / 2 : ℝ) ≠ 0 := by positivity
  have hnum : (2 * γ - 1) * (γ ^ 2 - γ + 16) = 2 * (√a) ^ 3 * (s * B) := by
    dsimp [B]
    rw [hrpow]
    have : s * (s * (((2 * γ - 1) * (γ ^ 2 - γ + 16)) / (2 * (√a) ^ 3))) =
        s ^ 2 * (((2 * γ - 1) * (γ ^ 2 - γ + 16)) / (2 * (√a) ^ 3)) := by ring
    rw [this, hs_sq, one_mul]
    field_simp [hden_ne]
  calc
    ((2 / 3) * s * √a * Real.cosh u) ^ 3 - (a / 3) * ((2 / 3) * s * √a * Real.cosh u) -
        ((2 * γ - 1) * (γ ^ 2 - γ + 16)) / 27
      = (2 / 27) * s ^ 3 * (√a) ^ 3 * (4 * (Real.cosh u) ^ 3) -
          (2 / 9) * s * ((√a) ^ 2 * √a) * Real.cosh u -
          (2 * (√a) ^ 3 * (s * B)) / 27 := by rw [hRsq, hnum]; ring
    _ = (2 / 27) * s * (√a) ^ 3 * (4 * (Real.cosh u) ^ 3 - 3 * Real.cosh u - B) := by
          rw [hs_cube]
          ring
    _ = (2 / 27) * s * (√a) ^ 3 * (Real.cosh (3 * u) - B) := by rw [← cosh_three_mul]
    _ = 0 := by rw [hcosh3, sub_self, mul_zero]

/-- For $\gamma \in \mathbb{R} \setminus [0, 1]$, `nonzeroSumHypRoot γ` is the unique real root of
`nonzeroSumCubic γ` (Section 2.2). -/
theorem nonzeroSumCubic_eq_zero_iff_eq_hypRoot {γ x : ℝ} (hγ : γ ∉ Set.Icc 0 1) :
    nonzeroSumCubic γ x = 0 ↔ x = nonzeroSumHypRoot γ := by
  constructor
  · intro hroot
    set r := nonzeroSumHypRoot γ
    have hr : nonzeroSumCubic γ r = 0 := nonzeroSumHypRoot_isRoot hγ
    set a := γ ^ 2 - γ + 4
    have ha : 0 < a := gamma_sq_sub_gamma_add_four_pos γ
    have hRsq : (√a) ^ 2 = a := Real.sq_sqrt ha.le
    set s : ℝ := if 0 < γ then 1 else -1
    have hs_sq : s ^ 2 = 1 := by
      dsimp [s]
      split_ifs <;> norm_num
    set B := s * (((2 * γ - 1) * (γ ^ 2 - γ + 16)) / (2 * a ^ (3 / 2 : ℝ)))
    have hB : 1 < B := hyp_arcosh_arg_gt_one hγ
    set u := (1 / 3) * Real.arcosh B
    have hu_pos : 0 < u := mul_pos (by norm_num) (Real.arcosh_pos hB)
    have hcosh_gt : 1 < Real.cosh u := Real.one_lt_cosh.mpr hu_pos.ne'
    set t := (2 / 3) * s * √a * Real.cosh u
    have hr_eq : r = -(2 * γ - 1) / 3 + t := by
      dsimp [r, t, u, B, s, a]
      rw [nonzeroSumHypRoot_def]
    set b := 2 * γ - 1
    set c := γ * (γ - 1) - 1
    have hfac : nonzeroSumCubic γ x - nonzeroSumCubic γ r =
        (x - r) * ((x + (r + b) / 2) ^ 2 + (a * ((Real.cosh u) ^ 2 - 1)) / 3) := by
      have hquad : r ^ 2 + b * r + c - ((r + b) / 2) ^ 2 =
          (a * ((Real.cosh u) ^ 2 - 1)) / 3 := by
        rw [hr_eq]
        dsimp [t, b, c]
        calc
          (-(2 * γ - 1) / 3 + 2 / 3 * s * √a * Real.cosh u) ^ 2 +
              (2 * γ - 1) * (-(2 * γ - 1) / 3 + 2 / 3 * s * √a * Real.cosh u) +
              (γ * (γ - 1) - 1) -
              ((-(2 * γ - 1) / 3 + 2 / 3 * s * √a * Real.cosh u + (2 * γ - 1)) / 2) ^ 2
            = (1 / 3) * (s ^ 2 * (√a) ^ 2 * (Real.cosh u) ^ 2 - (γ ^ 2 - γ + 4)) := by ring
          _ = (a * ((Real.cosh u) ^ 2 - 1)) / 3 := by
                rw [hs_sq, hRsq]
                dsimp [a]
                ring
      have hdiff : nonzeroSumCubic γ x - nonzeroSumCubic γ r =
          (x - r) * (x ^ 2 + (r + b) * x + (r ^ 2 + b * r + c)) := by
        rw [nonzeroSumCubic_def, nonzeroSumCubic_def]
        dsimp [b, c]
        ring
      rw [hdiff]
      congr 1
      linear_combination hquad
    rw [hroot, hr, sub_self] at hfac
    have hpos_quad : 0 < (x + (r + b) / 2) ^ 2 + (a * ((Real.cosh u) ^ 2 - 1)) / 3 := by
      have hcosh_sq : 0 < (Real.cosh u) ^ 2 - 1 := by nlinarith
      have : 0 < (a * ((Real.cosh u) ^ 2 - 1)) / 3 := by positivity
      linarith [sq_nonneg (x + (r + b) / 2)]
    rcases mul_eq_zero.mp hfac.symm with hxr | hq0
    · exact sub_eq_zero.mp hxr
    · linarith
  · rintro rfl
    exact nonzeroSumHypRoot_isRoot hγ

end Papers.arxiv_2307_13478
