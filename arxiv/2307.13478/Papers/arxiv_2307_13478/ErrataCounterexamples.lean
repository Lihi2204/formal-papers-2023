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

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2307_13478.ZeroCirculation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Formalization Notes Counterexamples (`arXiv:2307.13478v1`)

This module defines the four literal formulas printed in Gil M. Marques, Sílvio Gama, and
Fernando L. Pereira, *"Analytic characterization of stability islands on two point vortex
systems"*, `arXiv:2307.13478v1` (`RSPA_Author_tex.tex`), that contain typographical discrepancies,
and proves concrete counterexamples on genuine non-degenerate parameter values.

## Main declarations

* `printedStreamFunction`, `erratum_printedStreamFunction_im_deriv`, and
  `erratum_printedStreamFunction_re_deriv`: Literal stream function (`RSPA_Author_tex.tex:92`)
  with prefactor $-\frac{1}{4\pi}$ instead of $-\frac{1}{2\pi}$, yielding half the velocity at
  $n = 1, \Gamma_1 = 2\pi, z_1 = 0$.
* `printedZeroSumJacobian` and `erratum_printedZeroSumJacobian_saddle_pos`: Literal Jacobian
  (`RSPA_Author_tex.tex:198`) with $-\frac{2x^2}{\ell_+^2} - \frac{2x^2}{\ell_-^2}$ in entry
  $(2, 1)$, giving $-3 \neq 0$ at $(\frac{\sqrt{3}}{2}, 0)$ and contradicting line 206.
* `printedCorotatingCoord`, `erratum_corotating_vortex₁_ode`, and
  `erratum_printedCorotatingCoord_not_stationary`: Literal co-rotating coordinate
  (`RSPA_Author_tex.tex:328`) with $e^{i\theta t}$ instead of $e^{-i\theta t}$, failing to freeze
  vortex 1 at $t = \pi / (2\theta)$ for $\Gamma_1 = \Gamma_2 = \pi, z_{1,0} = 1, z_{2,0} = -1$.
* `printedNonzeroSumJacobian`, `erratum_printedNonzeroSumJacobian_fderiv`, and
  `erratum_printedNonzeroSumJacobian_trace`: Literal Jacobian (`RSPA_Author_tex.tex:440`) with
  $\ell_+^2$ in both denominators of entry $(2, 2)$, disagreeing with $\partial_y \dot{y}$ and
  violating divergence-freeness at $\gamma = 1/2, (x, y) = (1, 1)$.

## Source correspondence

* `RSPA_Author_tex.tex`: lines 92, 198, 328, and 440.

## Formalization Notes

* All four items are documented with their sharp corrected counterparts in
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2307_13478

open Complex Real

/-! ### 1. Stream function prefactor (`RSPA_Author_tex.tex:92`) -/

/-- Literal stream function printed in `RSPA_Author_tex.tex:92`:
$$\psi_{\mathrm{print}}(w) =
  -\frac{1}{4\pi}\sum_{\alpha=1}^n \Gamma_\alpha \log\lvert w - z_\alpha\rvert,$$
which differs by a factor of $1/2$ from the true stream function (`vortexStreamFunction`). -/
@[expose]
noncomputable def printedStreamFunction (n : ℕ) (Γ : Fin n → ℝ) (z : Fin n → ℂ) (w : ℂ) : ℝ :=
  -(1 / (4 * Real.pi)) * ∑ α : Fin n, Γ α * Real.log ‖w - z α‖

/-- Definitional unfolding lemma for `printedStreamFunction`. -/
theorem printedStreamFunction_def (n : ℕ) (Γ : Fin n → ℝ) (z : Fin n → ℂ) (w : ℂ) :
    printedStreamFunction n Γ z w =
      -(1 / (4 * Real.pi)) * ∑ α : Fin n, Γ α * Real.log ‖w - z α‖ :=
  rfl

/-- Counterexample to `RSPA_Author_tex.tex:92` along the imaginary axis: for $n = 1$,
$\Gamma_1 = 2\pi$, $z_1 = 0$, at $z = i = 0 + 1 \cdot i$,
$\frac{\partial \psi_{\mathrm{print}}}{\partial y}(0, 1) = -\frac{1}{2}$, whereas
$\dot{x} = \mathrm{Re}(\dot{z}) = -1 \neq -\frac{1}{2}$. -/
theorem erratum_printedStreamFunction_im_deriv :
    HasDerivAt
        (fun v : ℝ ↦ printedStreamFunction 1 (fun _ ↦ 2 * Real.pi) (fun _ ↦ 0)
          ((0 : ℂ) + (v : ℂ) * Complex.I))
        (-(1 / 2 : ℝ)) 1 ∧
      (star (passiveConjugateVelocity 1 (fun _ ↦ 2 * Real.pi) (fun _ ↦ 0)
        ((0 : ℂ) + (1 : ℂ) * Complex.I))).re = -1 ∧
      (-1 : ℝ) ≠ -(1 / 2 : ℝ) := by
  refine ⟨?_, ?_, by norm_num⟩
  · have hev : (fun v : ℝ ↦ printedStreamFunction 1 (fun _ ↦ 2 * Real.pi) (fun _ ↦ 0)
        ((0 : ℂ) + (v : ℂ) * Complex.I)) =ᶠ[nhds (1 : ℝ)]
        fun v : ℝ ↦ -(1 / 2 : ℝ) * Real.log v := by
      filter_upwards [eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)] with v hv
      rw [printedStreamFunction_def, Fin.sum_univ_one]
      have hnorm : ‖(0 : ℂ) + (v : ℂ) * Complex.I - 0‖ = v := by
        simp only [zero_add, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_I, mul_one, abs_of_pos hv]
      rw [hnorm]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi]
      ring
    have hd : HasDerivAt (fun v : ℝ ↦ -(1 / 2 : ℝ) * Real.log v) (-(1 / 2 : ℝ)) 1 := by
      have hlog := (Real.hasDerivAt_log (one_ne_zero : (1 : ℝ) ≠ 0)).const_mul (-(1 / 2 : ℝ))
      convert hlog using 1
      ring
    exact hd.congr_of_eventuallyEq hev
  · rw [passiveConjugateVelocity_def, Fin.sum_univ_one]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hcalc : (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        (((2 * Real.pi : ℝ) : ℂ) / ((0 : ℂ) + (1 : ℂ) * Complex.I - 0)) = -1 := by
      simp only [zero_add, one_mul, sub_zero]
      push_cast
      calc
        1 / (2 * (Real.pi : ℂ) * Complex.I) * (2 * (Real.pi : ℂ) / Complex.I)
          = (2 * (Real.pi : ℂ)) / ((2 * (Real.pi : ℂ)) * (Complex.I * Complex.I)) := by ring
        _ = (2 * (Real.pi : ℂ)) / ((2 * (Real.pi : ℂ)) * (-1)) := by rw [Complex.I_mul_I]
        _ = -1 := by field_simp [hpi]
    rw [hcalc]
    simp

/-- Counterexample to `RSPA_Author_tex.tex:92` along the real axis: for $n = 1, \Gamma_1 = 2\pi,
z_1 = 0$, at $z = 1 = 1 + 0 \cdot i$, $\frac{\partial \psi_{\mathrm{print}}}{\partial x}(1, 0) =
-\frac{1}{2}$, whereas $-\dot{y} = -\mathrm{Im}(\dot{z}) = -1 \neq -\frac{1}{2}$. -/
theorem erratum_printedStreamFunction_re_deriv :
    HasDerivAt
        (fun u : ℝ ↦ printedStreamFunction 1 (fun _ ↦ 2 * Real.pi) (fun _ ↦ 0)
          ((u : ℂ) + (0 : ℂ) * Complex.I))
        (-(1 / 2 : ℝ)) 1 ∧
      -(star (passiveConjugateVelocity 1 (fun _ ↦ 2 * Real.pi) (fun _ ↦ 0)
        ((1 : ℂ) + (0 : ℂ) * Complex.I))).im = -1 ∧
      (-1 : ℝ) ≠ -(1 / 2 : ℝ) := by
  refine ⟨?_, ?_, by norm_num⟩
  · have hev : (fun u : ℝ ↦ printedStreamFunction 1 (fun _ ↦ 2 * Real.pi) (fun _ ↦ 0)
        ((u : ℂ) + (0 : ℂ) * Complex.I)) =ᶠ[nhds (1 : ℝ)]
        fun u : ℝ ↦ -(1 / 2 : ℝ) * Real.log u := by
      filter_upwards [eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)] with u hu
      rw [printedStreamFunction_def, Fin.sum_univ_one]
      have hnorm : ‖(u : ℂ) + (0 : ℂ) * Complex.I - 0‖ = u := by
        simp only [zero_mul, add_zero, sub_zero, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hu]
      rw [hnorm]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi]
      ring
    have hd : HasDerivAt (fun u : ℝ ↦ -(1 / 2 : ℝ) * Real.log u) (-(1 / 2 : ℝ)) 1 := by
      have hlog := (Real.hasDerivAt_log (one_ne_zero : (1 : ℝ) ≠ 0)).const_mul (-(1 / 2 : ℝ))
      convert hlog using 1
      ring
    exact hd.congr_of_eventuallyEq hev
  · rw [passiveConjugateVelocity_def, Fin.sum_univ_one]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hcalc : (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        (((2 * Real.pi : ℝ) : ℂ) / ((1 : ℂ) + (0 : ℂ) * Complex.I - 0)) = -Complex.I := by
      simp only [zero_mul, add_zero, sub_zero, div_one]
      push_cast
      calc
        1 / (2 * (Real.pi : ℂ) * Complex.I) * (2 * (Real.pi : ℂ))
          = ((2 * (Real.pi : ℂ)) * (-Complex.I)) /
              ((2 * (Real.pi : ℂ)) * (-(Complex.I * Complex.I))) := by
              field_simp [hpi]
        _ = ((2 * (Real.pi : ℂ)) * (-Complex.I)) / ((2 * (Real.pi : ℂ)) * 1) := by
              rw [Complex.I_mul_I]; ring
        _ = -Complex.I := by field_simp [hpi]
    rw [hcalc]
    simp

/-! ### 2. Zero-circulation Jacobian $(2, 1)$ entry (`RSPA_Author_tex.tex:198`) -/

/-- Literal Jacobian matrix $DF_{\mathrm{print}}(x, y)$ printed in `RSPA_Author_tex.tex:196–199`,
which carries $-\frac{2x^2}{\ell_+^2} - \frac{2x^2}{\ell_-^2}$ in entry $(2, 1)$ instead of
$+\frac{2x^2}{\ell_+^2} - \frac{2x^2}{\ell_-^2}$. -/
@[expose] noncomputable def printedZeroSumJacobian (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let lp := x ^ 2 + (y + 1 / 2) ^ 2
  let lm := x ^ 2 + (y - 1 / 2) ^ 2
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => -(2 * x * (y + 1 / 2)) / lp ^ 2 + (2 * x * (y - 1 / 2)) / lm ^ 2
    | 0, 1 => 1 / lp - 1 / lm - 2 * (y + 1 / 2) ^ 2 / lp ^ 2 + 2 * (y - 1 / 2) ^ 2 / lm ^ 2
    | 1, 0 => -(1 / lp) + 1 / lm - 2 * x ^ 2 / lp ^ 2 - 2 * x ^ 2 / lm ^ 2
    | 1, 1 => (2 * x * (y + 1 / 2)) / lp ^ 2 - (2 * x * (y - 1 / 2)) / lm ^ 2

/-- Definitional unfolding lemma for `printedZeroSumJacobian`. -/
theorem printedZeroSumJacobian_def (x y : ℝ) :
    printedZeroSumJacobian x y =
      let lp := x ^ 2 + (y + 1 / 2) ^ 2
      let lm := x ^ 2 + (y - 1 / 2) ^ 2
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => -(2 * x * (y + 1 / 2)) / lp ^ 2 + (2 * x * (y - 1 / 2)) / lm ^ 2
        | 0, 1 => 1 / lp - 1 / lm - 2 * (y + 1 / 2) ^ 2 / lp ^ 2 + 2 * (y - 1 / 2) ^ 2 / lm ^ 2
        | 1, 0 => -(1 / lp) + 1 / lm - 2 * x ^ 2 / lp ^ 2 - 2 * x ^ 2 / lm ^ 2
        | 1, 1 => (2 * x * (y + 1 / 2)) / lp ^ 2 - (2 * x * (y - 1 / 2)) / lm ^ 2 :=
  rfl

/-- Counterexample to `RSPA_Author_tex.tex:198`: at the stagnation point $(\frac{\sqrt{3}}{2}, 0)$,
the $(2, 1)$ entry of `printedZeroSumJacobian` equals $-3$, whereas the true Jacobian entry
`zeroSumJacobian (√3 / 2) 0 1 0` equals $0$ (as stated in `RSPA_Author_tex.tex:206`). -/
theorem erratum_printedZeroSumJacobian_saddle_pos :
    printedZeroSumJacobian (√3 / 2) 0 1 0 = -3 ∧
      zeroSumJacobian (√3 / 2) 0 1 0 = 0 ∧
      (-3 : ℝ) ≠ 0 := by
  have hsq3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpow4 : (√3) ^ 4 = 9 := by linear_combination ((√3) ^ 2 + 3) * hsq3
  refine ⟨?_, ?_, by norm_num⟩
  · rw [printedZeroSumJacobian_def]
    simp only [Matrix.of_apply]
    ring_nf
    simp only [hsq3, hpow4]
    norm_num
  · rw [zeroSumJacobian_def]
    simp only [Matrix.of_apply]
    ring

/-! ### 3. Co-rotating coordinate exponent sign (`RSPA_Author_tex.tex:328`) -/

/-- Literal co-rotating change of coordinates printed in `RSPA_Author_tex.tex:328`:
$$w_{\mathrm{print}}(z, t) = \left(\frac{z - C_{\mathrm{vort}}}{d}\right) e^{i\theta t},$$
which carries $+i\theta t$ instead of $-i\theta t$ and therefore rotates at rate $2\theta$ relative
to the vortices rather than freezing them. -/
@[expose] noncomputable def printedCorotatingCoord (C_vort d : ℂ) (θ t : ℝ) (z : ℂ) : ℂ :=
  ((z - C_vort) / d) * Complex.exp (((θ * t : ℝ) : ℂ) * Complex.I)

/-- Definitional unfolding lemma for `printedCorotatingCoord`. -/
theorem printedCorotatingCoord_def (C_vort d : ℂ) (θ t : ℝ) (z : ℂ) :
    printedCorotatingCoord C_vort d θ t z =
      ((z - C_vort) / d) * Complex.exp (((θ * t : ℝ) : ℂ) * Complex.I) :=
  rfl

/-- Verification that for $\Gamma_1 = \Gamma_2 = \pi$, $z_{1,0} = 1$, $z_{2,0} = -1$ (so
$C_{\mathrm{vort}} = 0$, $d = 2$, $\theta = 1/4$, $\gamma = 1/2$), the trajectories
$z_1(t) = e^{i t / 4}$ and $z_2(t) = -e^{i t / 4}$ solve the two-vortex equation of motion
Eq. (1). -/
lemma erratum_corotating_vortex₁_ode (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (((1 / 4 * s : ℝ) : ℂ) * Complex.I))
      (star (twoVortexConjugateVelocity₁ Real.pi
        (Complex.exp (((1 / 4 * t : ℝ) : ℂ) * Complex.I))
        (-Complex.exp (((1 / 4 * t : ℝ) : ℂ) * Complex.I)))) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ Complex.exp (((1 / 4 * s : ℝ) : ℂ) * Complex.I))
      (Complex.exp (((1 / 4 * t : ℝ) : ℂ) * Complex.I) * (((1 / 4 : ℝ) : ℂ) * Complex.I)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ ((1 / 4 * s : ℝ) : ℂ) * Complex.I)
        (((1 / 4 : ℝ) : ℂ) * Complex.I) t := by
      have hre : HasDerivAt (fun s : ℝ ↦ ((1 / 4 * s : ℝ) : ℂ)) ((1 / 4 : ℝ) : ℂ) t := by
        simpa using ((hasDerivAt_id t).const_mul (1 / 4 : ℝ)).ofReal_comp
      simpa using hre.mul_const Complex.I
    exact hlin.cexp
  convert hd using 1
  rw [twoVortexConjugateVelocity₁_def]
  have hexp_ne : Complex.exp (((1 / 4 * t : ℝ) : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [star_def, map_div₀, conj_ofReal, map_mul, conj_I, map_ofNat, map_sub,
    ← Complex.exp_conj, conj_ofReal]
  have hconj_exp :
      Complex.exp (((1 / 4 * t : ℝ) : ℂ) * (-Complex.I)) *
        Complex.exp (((1 / 4 * t : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    have hzero : ((1 / 4 * t : ℝ) : ℂ) * (-Complex.I) +
        ((1 / 4 * t : ℝ) : ℂ) * Complex.I = 0 := by ring
    rw [hzero, Complex.exp_zero]
  set E := Complex.exp (((1 / 4 * t : ℝ) : ℂ) * Complex.I)
  set Ec := Complex.exp (((1 / 4 * t : ℝ) : ℂ) * (-Complex.I))
  have hEc_ne : Ec ≠ 0 := Complex.exp_ne_zero _
  have hsub : Ec - (starRingEnd ℂ) (-E) = 2 * Ec := by
    rw [map_neg]
    dsimp [E, Ec]
    simp only [← Complex.exp_conj, map_mul, conj_ofReal, conj_I]
    ring
  rw [hsub]
  push_cast
  calc
    (Real.pi : ℂ) / (2 * (Real.pi : ℂ) * (-Complex.I) * (2 * Ec))
      = ((Real.pi : ℂ) * (Ec * E) * (-(Complex.I * Complex.I))) /
          (2 * (Real.pi : ℂ) * (-Complex.I) * (2 * Ec)) := by
            rw [hconj_exp, Complex.I_mul_I]; ring
    _ = E * ((1 / 4 : ℂ) * Complex.I) := by
            field_simp [hpi, hEc_ne]; ring

/-- Counterexample to `RSPA_Author_tex.tex:328`: for $\Gamma_1 = \Gamma_2 = \pi$, $z_{1,0} = 1$,
$z_{2,0} = -1$ ($C_{\mathrm{vort}} = 0, d = 2, \theta = 1/4$), `printedCorotatingCoord` maps
$z_1(0) = 1$ to $1/2$ at $t = 0$, but maps $z_1(\pi / (2\theta)) = i$ to $-1/2 \neq 1/2$ at
$t = \pi / (2\theta) = 2\pi$, showing that $w_1(t)$ is not stationary in the printed coordinates. -/
theorem erratum_printedCorotatingCoord_not_stationary :
    let θ : ℝ := 1 / 4
    let z₁ : ℝ → ℂ := fun t ↦ Complex.exp (((θ * t : ℝ) : ℂ) * Complex.I)
    printedCorotatingCoord 0 2 θ 0 (z₁ 0) = 1 / 2 ∧
      printedCorotatingCoord 0 2 θ (Real.pi / (2 * θ)) (z₁ (Real.pi / (2 * θ))) = -(1 / 2) ∧
      (-(1 / 2 : ℂ)) ≠ 1 / 2 := by
  intro θ z₁
  refine ⟨?_, ?_, by norm_num⟩
  · dsimp [z₁, θ]
    rw [printedCorotatingCoord_def]
    simp
  · dsimp [z₁, θ]
    rw [printedCorotatingCoord_def]
    have harg : (((1 / 4 : ℝ) * (Real.pi / (2 * (1 / 4))) : ℝ) : ℂ) * Complex.I =
        (Real.pi : ℂ) / 2 * Complex.I := by
      push_cast
      congr 1
      ring
    rw [harg, Complex.exp_pi_div_two_mul_I]
    simp only [sub_zero]
    calc
      Complex.I / 2 * Complex.I = (Complex.I * Complex.I) / 2 := by ring
      _ = -(1 / 2 : ℂ) := by rw [Complex.I_mul_I]; ring

/-! ### 4. Nonzero-circulation Jacobian $(2, 2)$ denominator (`RSPA_Author_tex.tex:440`) -/

/-- Literal Jacobian matrix $DF_{\mathrm{print}}(x, y)$ printed in `RSPA_Author_tex.tex:435–442`,
whose $(2, 2)$ entry (`RSPA_Author_tex.tex:440`) has $\ell_+^2$ in both denominators instead of
$\ell_+^2$ and $\ell_-^2$. -/
@[expose] noncomputable def printedNonzeroSumJacobian (γ x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let lp := (x + γ) ^ 2 + y ^ 2
  let lm := (x - (1 - γ)) ^ 2 + y ^ 2
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 =>
        2 * (1 - γ) * (x + γ) * y / lp ^ 2 + 2 * γ * (x - (1 - γ)) * y / lm ^ 2
    | 0, 1 =>
        -(1 - γ) / lp - γ / lm + 2 * (1 - γ) * y ^ 2 / lp ^ 2 + 2 * γ * y ^ 2 / lm ^ 2 + 1
    | 1, 0 =>
        (1 - γ) / lp + γ / lm -
          2 * (1 - γ) * (x + γ) ^ 2 / lp ^ 2 - 2 * γ * (x - (1 - γ)) ^ 2 / lm ^ 2 - 1
    | 1, 1 =>
        -2 * (1 - γ) * (x + γ) * y / lp ^ 2 - 2 * γ * (x - (1 - γ)) * y / lp ^ 2

/-- Definitional unfolding lemma for `printedNonzeroSumJacobian`. -/
theorem printedNonzeroSumJacobian_def (γ x y : ℝ) :
    printedNonzeroSumJacobian γ x y =
      let lp := (x + γ) ^ 2 + y ^ 2
      let lm := (x - (1 - γ)) ^ 2 + y ^ 2
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 =>
            2 * (1 - γ) * (x + γ) * y / lp ^ 2 + 2 * γ * (x - (1 - γ)) * y / lm ^ 2
        | 0, 1 =>
            -(1 - γ) / lp - γ / lm + 2 * (1 - γ) * y ^ 2 / lp ^ 2 + 2 * γ * y ^ 2 / lm ^ 2 + 1
        | 1, 0 =>
            (1 - γ) / lp + γ / lm -
              2 * (1 - γ) * (x + γ) ^ 2 / lp ^ 2 - 2 * γ * (x - (1 - γ)) ^ 2 / lm ^ 2 - 1
        | 1, 1 =>
            -2 * (1 - γ) * (x + γ) * y / lp ^ 2 - 2 * γ * (x - (1 - γ)) * y / lp ^ 2 :=
  rfl

/-- Counterexample to `RSPA_Author_tex.tex:440`: at $\gamma = 1/2$ and $(x, y) = (1, 1)$, the
$(2, 2)$ entry of `printedNonzeroSumJacobian` equals $-32/169$, whereas the true partial
derivative $\frac{\partial \dot{y}}{\partial y}(1, 1)$ of the co-rotating velocity field
(`RSPA_Author_tex.tex:426`) equals $-1952/4225 \neq -32/169$. -/
theorem erratum_printedNonzeroSumJacobian_fderiv :
    printedNonzeroSumJacobian (1 / 2) 1 1 1 1 = -(32 / 169) ∧
      HasDerivAt
        (fun v : ℝ ↦
          (1 - (1 - (1 / 2 : ℝ))) * (1 / 2) / ((1 - (1 - (1 / 2 : ℝ))) ^ 2 + v ^ 2) +
            (1 - (1 / 2 : ℝ)) * (1 + (1 / 2 : ℝ)) / ((1 + (1 / 2 : ℝ)) ^ 2 + v ^ 2) - 1)
        (-(1952 / 4225)) 1 ∧
      (-(32 / 169 : ℝ)) ≠ -(1952 / 4225) := by
  refine ⟨?_, ?_, by norm_num⟩
  · rw [printedNonzeroSumJacobian_def]
    simp only [Matrix.of_apply]
    norm_num
  · have hd1 : HasDerivAt (fun v : ℝ ↦ (1 - (1 - (1 / 2 : ℝ))) ^ 2 + v ^ 2) (2 * 1) 1 := by
      have hv2 : HasDerivAt (fun v : ℝ ↦ v ^ 2) (2 * 1) 1 := by
        convert (hasDerivAt_id (1 : ℝ)).fun_mul (hasDerivAt_id (1 : ℝ)) using 1
        · ext v; simp only [id_eq]; ring
        · simp only [id_eq]; ring
      exact hv2.const_add _
    have hd2 : HasDerivAt (fun v : ℝ ↦ (1 + (1 / 2 : ℝ)) ^ 2 + v ^ 2) (2 * 1) 1 := by
      have hv2 : HasDerivAt (fun v : ℝ ↦ v ^ 2) (2 * 1) 1 := by
        convert (hasDerivAt_id (1 : ℝ)).fun_mul (hasDerivAt_id (1 : ℝ)) using 1
        · ext v; simp only [id_eq]; ring
        · simp only [id_eq]; ring
      exact hv2.const_add _
    have hinv1 := (hasDerivAt_inv (by norm_num : (1 - (1 - (1 / 2 : ℝ))) ^ 2 + 1 ^ 2 ≠ 0)).comp
      1 hd1
    have hinv2 := (hasDerivAt_inv (by norm_num : (1 + (1 / 2 : ℝ)) ^ 2 + 1 ^ 2 ≠ 0)).comp
      1 hd2
    have htot := ((hinv1.const_mul ((1 - (1 - (1 / 2 : ℝ))) * (1 / 2))).add
      (hinv2.const_mul ((1 - (1 / 2 : ℝ)) * (1 + (1 / 2 : ℝ))))).sub_const (1 : ℝ)
    convert htot using 1
    · ext v
      simp only [Function.comp_apply, Pi.add_apply, div_eq_mul_inv]
    · norm_num

/-- Moreover, `printedNonzeroSumJacobian (1 / 2) 1 1` has nonzero trace $1152/4225 \neq 0$,
violating divergence-freeness of the Hamiltonian vector field (`RSPA_Author_tex.tex:440`). -/
theorem erratum_printedNonzeroSumJacobian_trace :
    printedNonzeroSumJacobian (1 / 2) 1 1 0 0 +
      printedNonzeroSumJacobian (1 / 2) 1 1 1 1 = 1152 / 4225 ∧
      (1152 / 4225 : ℝ) ≠ 0 := by
  refine ⟨?_, by norm_num⟩
  rw [printedNonzeroSumJacobian_def]
  simp only [Matrix.of_apply]
  norm_num

end Papers.arxiv_2307_13478
