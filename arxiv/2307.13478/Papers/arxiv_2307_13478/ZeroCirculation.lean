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

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2307_13478.PointVortexSystem
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Zero Total Circulation Regime $\Gamma_1 + \Gamma_2 = 0$ (`arXiv:2307.13478`, Section 2.1)

This module formalizes the dynamical analysis of two point vortices with opposite circulations
$\Gamma_1 = -\Gamma_2 = k$ from Section 2.1 of Gil M. Marques, Sílvio Gama, and Fernando L.
Pereira, *"Analytic characterization of stability islands on two point vortex systems"*,
`arXiv:2307.13478v1`.

## Main declarations

* `zeroSumVortex₁` and `zeroSumVortex₂`: Exact parallel translating trajectories
  $z_{1,2}(t) = \pm \frac{d}{2} i + \frac{k}{2\pi d} t$ solving the two-vortex equations of motion.
* `zeroSumComovingCoord` and `zeroSumComovingConjugateVelocity`: Co-moving frame
  $w = \frac{z}{d} - \frac{k}{2\pi d^2} t$ freezing the vortices at $\pm i/2$ and reducing
  passive particle advection to the autonomous ODE Eq. (6).
* `zeroSum_stagnation_iff`: Exact classification of stagnation points $w = \pm\frac{\sqrt{3}}{2}$.
* `zeroSumRealField`, `zeroSumRealIntegral`, and `zeroSumRealIntegral_eq_linear`: Invariant
  real-axis dynamics, its implicit logarithmic integral invariant, and
  asymptotic behavior as $t \to +\infty$.
* `zeroSumField`, `zeroSumJacobian`, `hasFDerivAt_zeroSumField`, `zeroSumJacobian_saddle_pos`,
  and `zeroSumJacobian_saddle_neg`: Rescaled planar vector field,
  its Jacobian matrix $DF(x, y)$, and hyperbolicity of $(\pm\frac{\sqrt{3}}{2}, 0)$.
* `zeroSumStream`, `zeroSumModStream`, `hasDerivAt_zeroSumModStream_along`, and
  `zeroSumField_fst_neg_of_abs_gt_half`: Time-independent stream function $\psi(x, y)$, modified
  stream function $\widetilde{\psi}(x, y) = e^{-2\psi(x, y)}$, conservation along trajectories,
  and the horizontal drift bound $\dot{x} < 0 < 1$ for $\lvert y\rvert > 1/2$.

## Source correspondence

* `RSPA_Author_tex.tex`, Section 2.1 (Eq. (6), stream functions $\psi$ and
  $\widetilde{\psi}$).

## Formalization Notes

* In `RSPA_Author_tex.tex:198`, the $(2, 1)$ entry of the Jacobian $DF(x, y)$ is printed with
  $-\frac{2x^2}{\ell_+^2} - \frac{2x^2}{\ell_-^2}$ instead of
  $+\frac{2x^2}{\ell_+^2} - \frac{2x^2}{\ell_-^2}$; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2307_13478

open Complex Real Filter Topology

/-- Trajectory $z_1(t) = \frac{d}{2} i + \frac{k}{2\pi d} t$ of the first vortex in a
zero-total-circulation pair ($\Gamma_1 = k, \Gamma_2 = -k$). -/
@[expose] noncomputable def zeroSumVortex₁ (k d t : ℝ) : ℂ :=
  ((d / 2 : ℝ) : ℂ) * Complex.I + ((k / (2 * Real.pi * d) * t : ℝ) : ℂ)

/-- Trajectory $z_2(t) = -\frac{d}{2} i + \frac{k}{2\pi d} t$ of the second vortex in a
zero-total-circulation pair ($\Gamma_1 = k, \Gamma_2 = -k$). -/
@[expose] noncomputable def zeroSumVortex₂ (k d t : ℝ) : ℂ :=
  (-(d / 2 : ℝ) : ℂ) * Complex.I + ((k / (2 * Real.pi * d) * t : ℝ) : ℂ)

/-- The two vortices remain separated by $z_1(t) - z_2(t) = d i \neq 0$ for all $t \in \mathbb{R}$
whenever $d \neq 0$. -/
lemma zeroSumVortex₁_sub_zeroSumVortex₂ (k d t : ℝ) :
    zeroSumVortex₁ k d t - zeroSumVortex₂ k d t = (d : ℂ) * Complex.I := by
  unfold zeroSumVortex₁ zeroSumVortex₂
  push_cast
  ring

lemma zeroSumVortex₁_ne_zeroSumVortex₂ (k : ℝ) {d : ℝ} (hd : d ≠ 0) (t : ℝ) :
    zeroSumVortex₁ k d t ≠ zeroSumVortex₂ k d t := by
  intro h
  have hsub := zeroSumVortex₁_sub_zeroSumVortex₂ k d t
  rw [h, sub_self] at hsub
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  exact mul_ne_zero hdC Complex.I_ne_zero hsub.symm

/-- `zeroSumVortex₁` solves the first vortex equation of motion with
$\Gamma_2 = -k$. -/
theorem hasDerivAt_zeroSumVortex₁ (k : ℝ) {d : ℝ} (hd : d ≠ 0) (t : ℝ) :
    HasDerivAt (zeroSumVortex₁ k d)
      (star (twoVortexConjugateVelocity₁ (-k) (zeroSumVortex₁ k d t)
        (zeroSumVortex₂ k d t))) t := by
  have hd1 : HasDerivAt (zeroSumVortex₁ k d) ((k / (2 * Real.pi * d) : ℝ) : ℂ) t := by
    unfold zeroSumVortex₁
    have hlin : HasDerivAt (fun s : ℝ ↦ ((k / (2 * Real.pi * d) * s : ℝ) : ℂ))
        ((k / (2 * Real.pi * d) : ℝ) : ℂ) t := by
      simpa using ((hasDerivAt_id t).const_mul (k / (2 * Real.pi * d))).ofReal_comp
    simpa [add_comm] using hlin.const_add (((d / 2 : ℝ) : ℂ) * Complex.I)
  convert hd1 using 1
  rw [twoVortexConjugateVelocity₁_def, zeroSumVortex₁_sub_zeroSumVortex₂]
  simp only [star_def, map_div₀, conj_ofReal, map_mul, conj_I, map_ofNat]
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  calc
    (-(k : ℂ)) / (2 * (Real.pi : ℂ) * (-Complex.I) * ((d : ℂ) * (-Complex.I)))
      = (-(k : ℂ)) / (2 * (Real.pi : ℂ) * (d : ℂ) * (Complex.I * Complex.I)) := by ring
    _ = (-(k : ℂ)) / (2 * (Real.pi : ℂ) * (d : ℂ) * (-1)) := by rw [Complex.I_mul_I]
    _ = (k : ℂ) / (2 * (Real.pi : ℂ) * (d : ℂ)) := by field_simp [hdC, hpi]

/-- `zeroSumVortex₂` solves the second vortex equation of motion with
$\Gamma_1 = k$. -/
theorem hasDerivAt_zeroSumVortex₂ (k : ℝ) {d : ℝ} (hd : d ≠ 0) (t : ℝ) :
    HasDerivAt (zeroSumVortex₂ k d)
      (star (twoVortexConjugateVelocity₂ k (zeroSumVortex₁ k d t)
        (zeroSumVortex₂ k d t))) t := by
  have hd2 : HasDerivAt (zeroSumVortex₂ k d) ((k / (2 * Real.pi * d) : ℝ) : ℂ) t := by
    unfold zeroSumVortex₂
    have hlin : HasDerivAt (fun s : ℝ ↦ ((k / (2 * Real.pi * d) * s : ℝ) : ℂ))
        ((k / (2 * Real.pi * d) : ℝ) : ℂ) t := by
      simpa using ((hasDerivAt_id t).const_mul (k / (2 * Real.pi * d))).ofReal_comp
    simpa [add_comm] using hlin.const_add ((-(d / 2 : ℝ) : ℂ) * Complex.I)
  convert hd2 using 1
  rw [twoVortexConjugateVelocity₂_def]
  have hsub : zeroSumVortex₂ k d t - zeroSumVortex₁ k d t = -((d : ℂ) * Complex.I) := by
    rw [← neg_sub, zeroSumVortex₁_sub_zeroSumVortex₂]
  rw [hsub]
  simp only [star_def, map_div₀, conj_ofReal, map_mul, map_neg, conj_I, map_ofNat]
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  calc
    (k : ℂ) / (2 * (Real.pi : ℂ) * (-Complex.I) * (-((d : ℂ) * (-Complex.I))))
      = (k : ℂ) / (-(2 * (Real.pi : ℂ) * (d : ℂ) * (Complex.I * Complex.I))) := by ring
    _ = (k : ℂ) / (-(2 * (Real.pi : ℂ) * (d : ℂ) * (-1))) := by rw [Complex.I_mul_I]
    _ = (k : ℂ) / (2 * (Real.pi : ℂ) * (d : ℂ)) := by field_simp [hdC, hpi]

/-- Co-moving coordinate $w = \frac{z}{d} - \frac{k}{2\pi d^2} t$ freezing the vortex pair at
$w_1 = i/2$ and $w_2 = -i/2$. -/
@[expose] noncomputable def zeroSumComovingCoord (k d t : ℝ) (z : ℂ) : ℂ :=
  z / (d : ℂ) - ((k / (2 * Real.pi * d ^ 2) * t : ℝ) : ℂ)

lemma zeroSumComovingCoord_vortex₁ (k : ℝ) {d : ℝ} (hd : d ≠ 0) (t : ℝ) :
    zeroSumComovingCoord k d t (zeroSumVortex₁ k d t) = Complex.I / 2 := by
  unfold zeroSumComovingCoord zeroSumVortex₁
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  push_cast
  field_simp [hdC]
  ring

lemma zeroSumComovingCoord_vortex₂ (k : ℝ) {d : ℝ} (hd : d ≠ 0) (t : ℝ) :
    zeroSumComovingCoord k d t (zeroSumVortex₂ k d t) = -Complex.I / 2 := by
  unfold zeroSumComovingCoord zeroSumVortex₂
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  push_cast
  field_simp [hdC]
  ring

/-- Autonomous co-moving conjugate velocity field:
$$\dot{w}^* = \frac{k}{2\pi d^2 i}\left[\frac{1}{w - i/2} - \frac{1}{w + i/2} - i\right].$$ -/
@[expose] noncomputable def zeroSumComovingConjugateVelocity (k d : ℝ) (w : ℂ) : ℂ :=
  ((k : ℂ) / (2 * (Real.pi : ℂ) * (d : ℂ) ^ 2 * Complex.I)) *
    (1 / (w - Complex.I / 2) - 1 / (w + Complex.I / 2) - Complex.I)

/-- Transformation of a lab-frame passive particle trajectory $z(t)$ into the autonomous co-moving
ODE Eq. (6). -/
theorem hasDerivAt_zeroSumComovingCoord {k d t : ℝ} (hd : d ≠ 0) {z : ℝ → ℂ} {z' : ℂ}
    (hz : HasDerivAt z z' t)
    (hode : z' = star (twoPassiveConjugateVelocity k (-k)
      (zeroSumVortex₁ k d t) (zeroSumVortex₂ k d t) (z t))) :
    HasDerivAt (fun s : ℝ ↦ zeroSumComovingCoord k d s (z s))
      (star (zeroSumComovingConjugateVelocity k d (zeroSumComovingCoord k d t (z t)))) t := by
  have hshift : HasDerivAt (fun s : ℝ ↦ ((k / (2 * Real.pi * d ^ 2) * s : ℝ) : ℂ))
      ((k / (2 * Real.pi * d ^ 2) : ℝ) : ℂ) t := by
    simpa only [id_eq, mul_one] using
      ((hasDerivAt_id t).const_mul (k / (2 * Real.pi * d ^ 2))).ofReal_comp
  have hdiv : HasDerivAt (fun s : ℝ ↦ z s / (d : ℂ)) (z' / (d : ℂ)) t := by
    simpa [div_eq_mul_inv] using hz.mul_const ((d : ℂ)⁻¹)
  have hsub_fn : (fun s : ℝ ↦ zeroSumComovingCoord k d s (z s)) =
      (fun s : ℝ ↦ z s / (d : ℂ)) - (fun s : ℝ ↦ ((k / (2 * Real.pi * d ^ 2) * s : ℝ) : ℂ)) := by
    ext s
    rfl
  rw [hsub_fn]
  convert hdiv.sub hshift using 1
  rw [hode, twoPassiveConjugateVelocity_def]
  unfold zeroSumComovingConjugateVelocity zeroSumComovingCoord
    zeroSumVortex₁ zeroSumVortex₂
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [star_def, map_div₀, map_mul, map_add, map_sub, map_one, map_ofNat, conj_ofReal,
    conj_I, map_pow, map_neg]
  push_cast
  set w' := (starRingEnd ℂ) (z t)
  have hrel1 : w' - ((d : ℂ) / 2 * (-Complex.I) +
      (k : ℂ) / (2 * (Real.pi : ℂ) * (d : ℂ)) * (t : ℂ)) =
      (d : ℂ) * (w' / (d : ℂ) - (k : ℂ) / (2 * (Real.pi : ℂ) * (d : ℂ) ^ 2) * (t : ℂ) -
        (-Complex.I) / 2) := by
    field_simp [hdC]
    ring
  have hrel2 : w' - (-((d : ℂ) / 2) * (-Complex.I) +
      (k : ℂ) / (2 * (Real.pi : ℂ) * (d : ℂ)) * (t : ℂ)) =
      (d : ℂ) * (w' / (d : ℂ) - (k : ℂ) / (2 * (Real.pi : ℂ) * (d : ℂ) ^ 2) * (t : ℂ) +
        (-Complex.I) / 2) := by
    field_simp [hdC]
    ring
  rw [hrel1, hrel2]
  set A := w' / (d : ℂ) - (k : ℂ) / (2 * (Real.pi : ℂ) * (d : ℂ) ^ 2) * (t : ℂ) -
    (-Complex.I) / 2
  set B := w' / (d : ℂ) - (k : ℂ) / (2 * (Real.pi : ℂ) * (d : ℂ) ^ 2) * (t : ℂ) +
    (-Complex.I) / 2
  calc
    (k : ℂ) / (2 * (Real.pi : ℂ) * (d : ℂ) ^ 2 * (-Complex.I)) * (1 / A - 1 / B - (-Complex.I))
      = (k : ℂ) / (2 * (Real.pi : ℂ) * (d : ℂ) ^ 2 * (-Complex.I)) * (1 / A - 1 / B) -
          (k : ℂ) / (2 * (Real.pi : ℂ) * (d : ℂ) ^ 2 * (-Complex.I)) * (-Complex.I) := by ring
    _ = 1 / (2 * (Real.pi : ℂ) * (-Complex.I)) *
          ((k : ℂ) / ((d : ℂ) * A) + -(k : ℂ) / ((d : ℂ) * B)) / (d : ℂ) -
          (k : ℂ) / (2 * (Real.pi : ℂ) * (d : ℂ) ^ 2) := by
          congr 1
          · field_simp [hdC]; ring
          · rw [div_mul_eq_div_div, div_mul_cancel₀ _ (neg_ne_zero.mpr Complex.I_ne_zero)]

/-- Exact stagnation point characterization in the co-moving frame: for
$k \neq 0$, $d \neq 0$, and $w \notin \{i/2, -i/2\}$, $\dot{w}^* = 0$ if and only if
$w = \pm \frac{\sqrt{3}}{2}$. -/
theorem zeroSum_stagnation_iff {k d : ℝ} (hk : k ≠ 0) (hd : d ≠ 0) {w : ℂ}
    (hw1 : w ≠ Complex.I / 2) (hw2 : w ≠ -Complex.I / 2) :
    zeroSumComovingConjugateVelocity k d w = 0 ↔
      w = ((√3 / 2 : ℝ) : ℂ) ∨ w = ((-(√3 / 2) : ℝ) : ℂ) := by
  unfold zeroSumComovingConjugateVelocity
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpref : (k : ℂ) / (2 * (Real.pi : ℂ) * (d : ℂ) ^ 2 * Complex.I) ≠ 0 :=
    div_ne_zero hkC (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) (pow_ne_zero 2 hdC))
      Complex.I_ne_zero)
  have hm1 : w - Complex.I / 2 ≠ 0 := sub_ne_zero.mpr hw1
  have hm2 : w + Complex.I / 2 ≠ 0 := by
    intro h
    apply hw2
    calc
      w = w + Complex.I / 2 - Complex.I / 2 := by ring
      _ = 0 - Complex.I / 2 := by rw [h]
      _ = -Complex.I / 2 := by ring
  rw [mul_eq_zero, or_iff_right hpref]
  have halg : 1 / (w - Complex.I / 2) - 1 / (w + Complex.I / 2) - Complex.I =
      Complex.I * (3 / 4 - w ^ 2) / ((w - Complex.I / 2) * (w + Complex.I / 2)) := by
    have hsub : 1 / (w - Complex.I / 2) - 1 / (w + Complex.I / 2) =
        Complex.I / ((w - Complex.I / 2) * (w + Complex.I / 2)) := by
      rw [div_sub_div _ _ hm1 hm2]
      congr 1
      ring
    rw [hsub, div_sub' (mul_ne_zero hm1 hm2)]
    congr 1
    calc
      Complex.I - ((w - Complex.I / 2) * (w + Complex.I / 2)) * Complex.I
        = Complex.I - Complex.I * w ^ 2 + (1 / 4 : ℂ) * (Complex.I * Complex.I) * Complex.I := by
            ring
      _ = Complex.I - Complex.I * w ^ 2 + (1 / 4 : ℂ) * (-1) * Complex.I := by
            rw [Complex.I_mul_I]
      _ = Complex.I * (3 / 4 - w ^ 2) := by ring
  rw [halg, div_eq_zero_iff, or_iff_left (mul_ne_zero hm1 hm2), mul_eq_zero,
    or_iff_right Complex.I_ne_zero]
  have hsq : ((√3 / 2 : ℝ) : ℂ) ^ 2 = (3 / 4 : ℂ) := by
    rw [← Complex.ofReal_pow]
    have hreal : (√3 / 2 : ℝ) ^ 2 = 3 / 4 := by
      calc
        (√3 / 2 : ℝ) ^ 2 = (√3) ^ 2 / 4 := by ring
        _ = 3 / 4 := by rw [Real.sq_sqrt (by norm_num)]
    rw [hreal]
    push_cast
    ring
  have hfac : (3 / 4 : ℂ) - w ^ 2 =
      -(((w - ((√3 / 2 : ℝ) : ℂ)) * (w - ((-(√3 / 2) : ℝ) : ℂ)))) := by
    calc
      (3 / 4 : ℂ) - w ^ 2 = ((√3 / 2 : ℝ) : ℂ) ^ 2 - w ^ 2 := by rw [hsq]
      _ = -(((w - ((√3 / 2 : ℝ) : ℂ)) * (w - ((-(√3 / 2) : ℝ) : ℂ)))) := by
        push_cast
        ring
  rw [hfac, neg_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Real-axis ODE right-hand side:
$$\dot{x} = \frac{k}{2\pi d^2}\left[\frac{4}{4x^2 + 1} - 1\right].$$ -/
@[expose] noncomputable def zeroSumRealField (k d x : ℝ) : ℝ :=
  (k / (2 * Real.pi * d ^ 2)) * (4 / (4 * x ^ 2 + 1) - 1)

theorem zeroSumRealField_def (k d x : ℝ) :
    zeroSumRealField k d x = (k / (2 * Real.pi * d ^ 2)) * (4 / (4 * x ^ 2 + 1) - 1) :=
  rfl

/-- Along the real axis $w = x \in \mathbb{R}$, the imaginary velocity vanishes and the real
velocity reduces to `zeroSumRealField`. -/
lemma star_zeroSumComovingConjugateVelocity_ofReal (k d x : ℝ) :
    star (zeroSumComovingConjugateVelocity k d (x : ℂ)) = (zeroSumRealField k d x : ℂ) := by
  unfold zeroSumComovingConjugateVelocity zeroSumRealField
  simp only [star_def, map_mul, map_div₀, map_sub, map_add, map_one, map_ofNat, conj_ofReal,
    conj_I, map_pow]
  have hne1 : (x : ℂ) - (-Complex.I) / 2 ≠ 0 := by
    intro h
    have him := congr_arg Complex.im h
    simp at him
  have hne2 : (x : ℂ) + (-Complex.I) / 2 ≠ 0 := by
    intro h
    have him := congr_arg Complex.im h
    simp at him
  have h4ne : (4 * (x : ℂ) ^ 2 + 1) ≠ 0 := by
    intro h
    have hre := congr_arg Complex.re h
    simp [sq] at hre
    nlinarith [sq_nonneg x]
  push_cast
  have hinvI : -(1 / Complex.I) = Complex.I := by
    rw [← neg_div, div_eq_iff Complex.I_ne_zero, Complex.I_mul_I]
  have hpref : (k : ℂ) / (2 * (Real.pi : ℂ) * (d : ℂ) ^ 2 * (-Complex.I)) =
      ((k : ℂ) / (2 * (Real.pi : ℂ) * (d : ℂ) ^ 2)) * Complex.I := by
    have h1 : (2 * (Real.pi : ℂ) * (d : ℂ) ^ 2 * (-Complex.I)) =
        -(2 * (Real.pi : ℂ) * (d : ℂ) ^ 2) * Complex.I := by ring
    rw [h1, div_mul_eq_div_div, div_neg, neg_div]
    calc
      -((k : ℂ) / (2 * (Real.pi : ℂ) * (d : ℂ) ^ 2) / Complex.I)
        = ((k : ℂ) / (2 * (Real.pi : ℂ) * (d : ℂ) ^ 2)) * (-(1 / Complex.I)) := by ring
      _ = ((k : ℂ) / (2 * (Real.pi : ℂ) * (d : ℂ) ^ 2)) * Complex.I := by rw [hinvI]
  rw [hpref, mul_assoc]
  congr 1
  have hsub : 1 / ((x : ℂ) - (-Complex.I) / 2) - 1 / ((x : ℂ) + (-Complex.I) / 2) =
      (-Complex.I) / (((x : ℂ) - (-Complex.I) / 2) * ((x : ℂ) + (-Complex.I) / 2)) := by
    rw [div_sub_div _ _ hne1 hne2]
    congr 1
    ring
  have hden_eq : ((x : ℂ) - (-Complex.I) / 2) * ((x : ℂ) + (-Complex.I) / 2) =
      (4 * (x : ℂ) ^ 2 + 1) / 4 := by
    calc
      ((x : ℂ) - (-Complex.I) / 2) * ((x : ℂ) + (-Complex.I) / 2)
        = (x : ℂ) ^ 2 - (1 / 4 : ℂ) * (Complex.I * Complex.I) := by ring
      _ = (x : ℂ) ^ 2 - (1 / 4 : ℂ) * (-1) := by rw [Complex.I_mul_I]
      _ = (4 * (x : ℂ) ^ 2 + 1) / 4 := by ring
  calc
    Complex.I * (1 / ((x : ℂ) - (-Complex.I) / 2) - 1 / ((x : ℂ) + (-Complex.I) / 2) - (-Complex.I))
      = (Complex.I * (-Complex.I)) / ((4 * (x : ℂ) ^ 2 + 1) / 4) + Complex.I * Complex.I := by
          rw [hsub, hden_eq]
          ring
    _ = 4 / (4 * (x : ℂ) ^ 2 + 1) - 1 := by
          rw [mul_neg, Complex.I_mul_I]
          field_simp [h4ne]
          ring

/-- Implicit integral primitive
$$I(x) = \frac{1}{\sqrt{3}}\left[\log\lvert 2x + \sqrt{3}\rvert -
  \log\lvert 2x - \sqrt{3}\rvert\right] - x$$
for non-stationary real-axis solutions of Eq. (7). -/
@[expose] noncomputable def zeroSumRealIntegral (x : ℝ) : ℝ :=
  (1 / √3) * (Real.log |2 * x + √3| - Real.log |2 * x - √3|) - x

theorem zeroSumRealIntegral_def (x : ℝ) :
    zeroSumRealIntegral x =
      (1 / √3) * (Real.log |2 * x + √3| - Real.log |2 * x - √3|) - x :=
  rfl

/-- Derivative of `zeroSumRealIntegral` away from the stagnation points
$x = \pm \frac{\sqrt{3}}{2}$. -/
theorem hasDerivAt_zeroSumRealIntegral {x : ℝ} (hpos : x ≠ √3 / 2) (hneg : x ≠ -(√3 / 2)) :
    HasDerivAt zeroSumRealIntegral ((4 * x ^ 2 + 1) / (3 - 4 * x ^ 2)) x := by
  have h1 : 2 * x + √3 ≠ 0 := by
    intro h
    apply hneg
    linarith
  have h2 : 2 * x - √3 ≠ 0 := by
    intro h
    apply hpos
    linarith
  have hd1 : HasDerivAt (fun u : ℝ ↦ Real.log |2 * u + √3|) (2 / (2 * x + √3)) x := by
    simp_rw [Real.log_abs]
    have hlin : HasDerivAt (fun u : ℝ ↦ 2 * u + √3) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul 2).add_const (√3)
    exact hlin.log h1
  have hd2 : HasDerivAt (fun u : ℝ ↦ Real.log |2 * u - √3|) (2 / (2 * x - √3)) x := by
    simp_rw [Real.log_abs]
    have hlin : HasDerivAt (fun u : ℝ ↦ 2 * u - √3) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul 2).sub_const (√3)
    exact hlin.log h2
  have hcomb : HasDerivAt zeroSumRealIntegral
      ((1 / √3) * (2 / (2 * x + √3) - 2 / (2 * x - √3)) - 1) x := by
    unfold zeroSumRealIntegral
    exact ((hd1.sub hd2).const_mul (1 / √3)).sub (hasDerivAt_id x)
  convert hcomb using 1
  have hsq3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hden3 : 3 - 4 * x ^ 2 ≠ 0 := by
    intro h
    have hfac : (2 * x + √3) * (2 * x - √3) = 0 := by
      calc
        (2 * x + √3) * (2 * x - √3) = 4 * x ^ 2 - (√3) ^ 2 := by ring
        _ = 4 * x ^ 2 - 3 := by rw [hsq3]
        _ = -(3 - 4 * x ^ 2) := by ring
        _ = 0 := by rw [h, neg_zero]
    rcases mul_eq_zero.mp hfac with h0 | h0
    · exact h1 h0
    · exact h2 h0
  have hsqrt3_ne : √3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have h1' : x * 2 + √3 ≠ 0 := by rw [mul_comm]; exact h1
  have h2' : x * 2 - √3 ≠ 0 := by rw [mul_comm]; exact h2
  have hprod : (x * 2 + √3) * (x * 2 - √3) = 4 * x ^ 2 - 3 := by
    calc
      (x * 2 + √3) * (x * 2 - √3) = 4 * x ^ 2 - (√3) ^ 2 := by ring
      _ = 4 * x ^ 2 - 3 := by rw [hsq3]
  field_simp [hden3, h1, h2, h1', h2', hsqrt3_ne]
  calc
    (4 * x ^ 2 + 1) * √3 * (x * 2 + √3) * (x * 2 - √3)
      = (4 * x ^ 2 + 1) * √3 * ((x * 2 + √3) * (x * 2 - √3)) := by ring
    _ = (4 * x ^ 2 + 1) * √3 * (4 * x ^ 2 - 3) := by rw [hprod]
    _ = (3 - 4 * x ^ 2) * (2 * (x * 2 - √3 - (x * 2 + √3)) - √3 * (4 * x ^ 2 - 3)) := by ring
    _ = (3 - 4 * x ^ 2) *
          (2 * (x * 2 - √3 - (x * 2 + √3)) - √3 * (x * 2 + √3) * (x * 2 - √3)) := by
          rw [← hprod]
          ring

/-- Along any non-stationary real trajectory $x(t)$ solving Eq. (7) on
$\mathrm{uIcc}\, 0\, t$, the implicit integral satisfies
$I(x(t)) - I(x(0)) = \frac{k}{2\pi d^2} t$. -/
theorem zeroSumRealIntegral_eq_linear {k d t : ℝ} {x : ℝ → ℝ}
    (hode : ∀ s ∈ Set.uIcc 0 t, HasDerivAt x (zeroSumRealField k d (x s)) s)
    (hne : ∀ s ∈ Set.uIcc 0 t, x s ≠ √3 / 2 ∧ x s ≠ -(√3 / 2)) :
    zeroSumRealIntegral (x t) - zeroSumRealIntegral (x 0) = (k / (2 * Real.pi * d ^ 2)) * t := by
  have hcomp : ∀ s ∈ Set.uIcc 0 t,
      HasDerivAt (fun u : ℝ ↦ zeroSumRealIntegral (x u)) (k / (2 * Real.pi * d ^ 2)) s := by
    intro s hs
    obtain ⟨hp, hn⟩ := hne s hs
    have hd : HasDerivAt (fun u : ℝ ↦ zeroSumRealIntegral (x u))
        ((4 * (x s) ^ 2 + 1) / (3 - 4 * (x s) ^ 2) * zeroSumRealField k d (x s)) s :=
      (hasDerivAt_zeroSumRealIntegral hp hn).comp s (hode s hs)
    convert hd using 1
    unfold zeroSumRealField
    have hsq3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hden3 : 3 - 4 * (x s) ^ 2 ≠ 0 := by
      intro h
      have hfac : (2 * x s + √3) * (2 * x s - √3) = 0 := by
        calc
          (2 * x s + √3) * (2 * x s - √3) = 4 * (x s) ^ 2 - (√3) ^ 2 := by ring
          _ = 4 * (x s) ^ 2 - 3 := by rw [hsq3]
          _ = -(3 - 4 * (x s) ^ 2) := by ring
          _ = 0 := by rw [h, neg_zero]
      rcases mul_eq_zero.mp hfac with h0 | h0
      · exact hn (by linarith)
      · exact hp (by linarith)
    have hpos4 : 4 * (x s) ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hden3, hpos4]
    ring
  have hdiff : ContinuousOn (fun u : ℝ ↦ zeroSumRealIntegral (x u)) (Set.uIcc 0 t) :=
    fun s hs ↦ (hcomp s hs).continuousAt.continuousWithinAt
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hslope := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ zeroSumRealIntegral (x u))
      (fun _ ↦ k / (2 * Real.pi * d ^ 2)) ht
      (by rwa [Set.uIcc_of_ge ht.le] at hdiff)
      (fun s hs ↦ hcomp s (by rw [Set.uIcc_of_ge ht.le]; exact Set.Ioo_subset_Icc_self hs))
    rcases hslope with ⟨c, _, hc⟩
    have ht0 : 0 - t ≠ 0 := sub_ne_zero.mpr ht.ne'
    rw [eq_div_iff ht0] at hc
    linarith
  · simp
  · have hslope := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ zeroSumRealIntegral (x u))
      (fun _ ↦ k / (2 * Real.pi * d ^ 2)) ht
      (by rwa [Set.uIcc_of_le ht.le] at hdiff)
      (fun s hs ↦ hcomp s (by rw [Set.uIcc_of_le ht.le]; exact Set.Ioo_subset_Icc_self hs))
    rcases hslope with ⟨c, _, hc⟩
    have ht0 : t - 0 ≠ 0 := sub_ne_zero.mpr ht.ne'
    rw [eq_div_iff ht0] at hc
    linarith

/-- Sign of the real-axis velocity for $k > 0, d \neq 0$:
positive on $(-\frac{\sqrt{3}}{2}, \frac{\sqrt{3}}{2})$ and negative for
$\lvert x\rvert > \frac{\sqrt{3}}{2}$. -/
lemma zeroSumRealField_pos_of_abs_lt {k d x : ℝ} (hk : 0 < k) (hd : d ≠ 0)
    (hx : |x| < √3 / 2) : 0 < zeroSumRealField k d x := by
  unfold zeroSumRealField
  have hc : 0 < k / (2 * Real.pi * d ^ 2) :=
    div_pos hk (mul_pos (mul_pos two_pos Real.pi_pos) (sq_pos_of_ne_zero hd))
  refine mul_pos hc ?_
  have hx2 : x ^ 2 < 3 / 4 := by
    have habs : |x| ^ 2 < (√3 / 2) ^ 2 := by nlinarith [abs_nonneg x]
    rw [sq_abs] at habs
    have hsq3 : (√3 / 2 : ℝ) ^ 2 = 3 / 4 := by
      calc
        (√3 / 2 : ℝ) ^ 2 = (√3) ^ 2 / 4 := by ring
        _ = 3 / 4 := by rw [Real.sq_sqrt (by norm_num)]
    linarith
  have hpos : 0 < 4 * x ^ 2 + 1 := by positivity
  rw [sub_pos, lt_div_iff₀ hpos]
  linarith

lemma zeroSumRealField_neg_of_abs_gt {k d x : ℝ} (hk : 0 < k) (hd : d ≠ 0)
    (hx : √3 / 2 < |x|) : zeroSumRealField k d x < 0 := by
  unfold zeroSumRealField
  have hc : 0 < k / (2 * Real.pi * d ^ 2) :=
    div_pos hk (mul_pos (mul_pos two_pos Real.pi_pos) (sq_pos_of_ne_zero hd))
  refine mul_neg_of_pos_of_neg hc ?_
  have hx2 : 3 / 4 < x ^ 2 := by
    have habs : (√3 / 2) ^ 2 < |x| ^ 2 := by nlinarith [Real.sqrt_nonneg 3]
    rw [sq_abs] at habs
    have hsq3 : (√3 / 2 : ℝ) ^ 2 = 3 / 4 := by
      calc
        (√3 / 2 : ℝ) ^ 2 = (√3) ^ 2 / 4 := by ring
        _ = 3 / 4 := by rw [Real.sq_sqrt (by norm_num)]
    linarith
  have hpos : 0 < 4 * x ^ 2 + 1 := by positivity
  rw [sub_neg, div_lt_iff₀ hpos]
  linarith

/-- Rescaled 2D autonomous vector field $F(x, y) = (\dot{x}, \dot{y})$. -/
@[expose] noncomputable def zeroSumField (p : ℝ × ℝ) : ℝ × ℝ :=
  (-(p.2 - 1 / 2) / (p.1 ^ 2 + (p.2 - 1 / 2) ^ 2) +
      (p.2 + 1 / 2) / (p.1 ^ 2 + (p.2 + 1 / 2) ^ 2) - 1,
    p.1 / (p.1 ^ 2 + (p.2 - 1 / 2) ^ 2) - p.1 / (p.1 ^ 2 + (p.2 + 1 / 2) ^ 2))

theorem zeroSumField_def (p : ℝ × ℝ) :
    zeroSumField p =
      (-(p.2 - 1 / 2) / (p.1 ^ 2 + (p.2 - 1 / 2) ^ 2) +
          (p.2 + 1 / 2) / (p.1 ^ 2 + (p.2 + 1 / 2) ^ 2) - 1,
        p.1 / (p.1 ^ 2 + (p.2 - 1 / 2) ^ 2) - p.1 / (p.1 ^ 2 + (p.2 + 1 / 2) ^ 2)) :=
  rfl

/-- Jacobian matrix $DF(x, y)$ of `zeroSumField` (Section 2.1). -/
@[expose] noncomputable def zeroSumJacobian (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let lp := x ^ 2 + (y + 1 / 2) ^ 2
  let lm := x ^ 2 + (y - 1 / 2) ^ 2
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => -(2 * x * (y + 1 / 2)) / lp ^ 2 + (2 * x * (y - 1 / 2)) / lm ^ 2
    | 0, 1 => 1 / lp - 1 / lm - 2 * (y + 1 / 2) ^ 2 / lp ^ 2 + 2 * (y - 1 / 2) ^ 2 / lm ^ 2
    | 1, 0 => -(1 / lp) + 1 / lm + 2 * x ^ 2 / lp ^ 2 - 2 * x ^ 2 / lm ^ 2
    | 1, 1 => (2 * x * (y + 1 / 2)) / lp ^ 2 - (2 * x * (y - 1 / 2)) / lm ^ 2

theorem zeroSumJacobian_def (x y : ℝ) :
    zeroSumJacobian x y =
      let lp := x ^ 2 + (y + 1 / 2) ^ 2
      let lm := x ^ 2 + (y - 1 / 2) ^ 2
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => -(2 * x * (y + 1 / 2)) / lp ^ 2 + (2 * x * (y - 1 / 2)) / lm ^ 2
        | 0, 1 => 1 / lp - 1 / lm - 2 * (y + 1 / 2) ^ 2 / lp ^ 2 + 2 * (y - 1 / 2) ^ 2 / lm ^ 2
        | 1, 0 => -(1 / lp) + 1 / lm + 2 * x ^ 2 / lp ^ 2 - 2 * x ^ 2 / lm ^ 2
        | 1, 1 => (2 * x * (y + 1 / 2)) / lp ^ 2 - (2 * x * (y - 1 / 2)) / lm ^ 2 :=
  rfl

/-- Fréchet derivative continuous linear map of `zeroSumField` on $\mathbb{R} \times \mathbb{R}$
corresponding to `zeroSumJacobian x y`. -/
@[expose] noncomputable def zeroSumFDeriv (x y : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  let J := zeroSumJacobian x y
  (J 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + J 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (J 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + J 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma zeroSumFDeriv_apply (x y dx dy : ℝ) :
    zeroSumFDeriv x y (dx, dy) =
      (zeroSumJacobian x y 0 0 * dx + zeroSumJacobian x y 0 1 * dy,
       zeroSumJacobian x y 1 0 * dx + zeroSumJacobian x y 1 1 * dy) := by
  simp [zeroSumFDeriv]

/-- Fréchet derivative of `zeroSumField` at any non-vortex point $(x, y) \neq (0, \pm 1/2)$. -/
theorem hasFDerivAt_zeroSumField {x y : ℝ}
    (hp : x ^ 2 + (y + 1 / 2) ^ 2 ≠ 0) (hm : x ^ 2 + (y - 1 / 2) ^ 2 ≠ 0) :
    HasFDerivAt zeroSumField (zeroSumFDeriv x y) (x, y) := by
  have hpx : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (x, y) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hpy : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hx2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 ^ 2)
      ((2 * x) • ContinuousLinearMap.fst ℝ ℝ ℝ) (x, y) := by
    convert hpx.fun_mul hpx using 1
    · ext p; ring
    · refine ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_; simp; ring
  have hlp : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 ^ 2 + (p.2 + 1 / 2) ^ 2)
      ((2 * x) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (2 * (y + 1 / 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) := by
    have hy1 := hpy.add_const (1 / 2 : ℝ)
    have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ (p.2 + 1 / 2) ^ 2)
        ((2 * (y + 1 / 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) := by
      convert hy1.fun_mul hy1 using 1
      · ext p; ring
      · refine ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_; simp; ring
    exact hx2.add h2
  have hlm : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 ^ 2 + (p.2 - 1 / 2) ^ 2)
      ((2 * x) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (2 * (y - 1 / 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) := by
    have hy1 := hpy.sub_const (1 / 2 : ℝ)
    have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ (p.2 - 1 / 2) ^ 2)
        ((2 * (y - 1 / 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) := by
      convert hy1.fun_mul hy1 using 1
      · ext p; ring
      · refine ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_; simp; ring
    exact hx2.add h2
  have hinv_m := (hasDerivAt_inv hm).comp_hasFDerivAt (x, y) hlm
  have hinv_p := (hasDerivAt_inv hp).comp_hasFDerivAt (x, y) hlp
  have hfst : HasFDerivAt (fun p : ℝ × ℝ ↦ (zeroSumField p).1)
      ((zeroSumJacobian x y 0 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (zeroSumJacobian x y 0 1) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) := by
    have hterm1 := ((hpy.sub_const (1 / 2 : ℝ)).neg).fun_mul hinv_m
    have hterm2 := (hpy.add_const (1 / 2 : ℝ)).fun_mul hinv_p
    convert (hterm1.add hterm2).sub_const 1 using 1
    · ext p
      simp [zeroSumField, div_eq_mul_inv]
    · refine ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_
      simp only [zeroSumJacobian, Matrix.of_apply, add_apply, smul_apply, neg_apply, Pi.neg_apply,
        smul_eq_mul, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        Function.comp_apply]
      set lp := x ^ 2 + (y + 1 / 2) ^ 2
      set lm := x ^ 2 + (y - 1 / 2) ^ 2
      field_simp [hp, hm]
      ring
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ ↦ (zeroSumField p).2)
      ((zeroSumJacobian x y 1 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (zeroSumJacobian x y 1 1) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) := by
    have hterm1 := hpx.fun_mul hinv_m
    have hterm2 := hpx.fun_mul hinv_p
    convert hterm1.sub hterm2 using 1
    · ext p
      simp [zeroSumField, div_eq_mul_inv]
    · refine ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_
      simp only [zeroSumJacobian, Matrix.of_apply, add_apply, sub_apply, smul_apply, smul_eq_mul,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp_apply]
      set lp := x ^ 2 + (y + 1 / 2) ^ 2
      set lm := x ^ 2 + (y - 1 / 2) ^ 2
      field_simp [hp, hm]
      ring
  exact hfst.prodMk hsnd

/-- Linearization at the positive stagnation point $(\frac{\sqrt{3}}{2}, 0)$ has diagonal saddle
entries $-\sqrt{3}$ and $+\sqrt{3}$ with determinant $-3 < 0$. -/
theorem zeroSumJacobian_saddle_pos :
    zeroSumJacobian (√3 / 2) 0 =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => -√3
        | 0, 1 => 0
        | 1, 0 => 0
        | 1, 1 => √3 := by
  have hsq3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpow4 : (√3) ^ 4 = 9 := by linear_combination ((√3) ^ 2 + 3) * hsq3
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [zeroSumJacobian, Matrix.of_apply] <;>
    ring_nf <;>
    simp only [hsq3, hpow4] <;>
    norm_num

/-- Linearization at the negative stagnation point $(-\frac{\sqrt{3}}{2}, 0)$ has diagonal saddle
entries $+\sqrt{3}$ and $-\sqrt{3}$ with determinant $-3 < 0$. -/
theorem zeroSumJacobian_saddle_neg :
    zeroSumJacobian (-(√3 / 2)) 0 =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => √3
        | 0, 1 => 0
        | 1, 0 => 0
        | 1, 1 => -√3 := by
  have hsq3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpow4 : (√3) ^ 4 = 9 := by linear_combination ((√3) ^ 2 + 3) * hsq3
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [zeroSumJacobian, Matrix.of_apply] <;>
    ring_nf <;>
    simp only [hsq3, hpow4] <;>
    norm_num

/-- Time-independent stream function in the co-moving frame (Section 2.1):
$$\psi(x, y) = -\frac{1}{2}\left[\log\left(x^2 + (y - \tfrac{1}{2})^2\right) -
  \log\left(x^2 + (y + \tfrac{1}{2})^2\right) + 2y\right].$$ -/
@[expose] noncomputable def zeroSumStream (x y : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (Real.log (x ^ 2 + (y - 1 / 2) ^ 2) - Real.log (x ^ 2 + (y + 1 / 2) ^ 2) + 2 * y)

/-- Modified stream function $\widetilde{\psi}(x, y) = e^{-2\psi(x, y)}$ (Section 2.1):
$$\widetilde{\psi}(x, y) = \left[x^2 + (y - \tfrac{1}{2})^2\right]
  \left[x^2 + (y + \tfrac{1}{2})^2\right]^{-1} e^{2y}.$$ -/
@[expose] noncomputable def zeroSumModStream (x y : ℝ) : ℝ :=
  (x ^ 2 + (y - 1 / 2) ^ 2) * (x ^ 2 + (y + 1 / 2) ^ 2)⁻¹ * Real.exp (2 * y)

theorem zeroSumModStream_def (x y : ℝ) :
    zeroSumModStream x y =
      (x ^ 2 + (y - 1 / 2) ^ 2) * (x ^ 2 + (y + 1 / 2) ^ 2)⁻¹ * Real.exp (2 * y) :=
  rfl

/-- Equivalence $\widetilde{\psi}(x, y) = e^{-2\psi(x, y)}$ away from both vortices. -/
theorem zeroSumModStream_eq_exp {x y : ℝ}
    (hp : 0 < x ^ 2 + (y + 1 / 2) ^ 2) (hm : 0 < x ^ 2 + (y - 1 / 2) ^ 2) :
    zeroSumModStream x y = Real.exp (-2 * zeroSumStream x y) := by
  unfold zeroSumModStream zeroSumStream
  have harg : -2 * (-(1 / 2 : ℝ) *
      (Real.log (x ^ 2 + (y - 1 / 2) ^ 2) - Real.log (x ^ 2 + (y + 1 / 2) ^ 2) + 2 * y)) =
      Real.log (x ^ 2 + (y - 1 / 2) ^ 2) - Real.log (x ^ 2 + (y + 1 / 2) ^ 2) + 2 * y := by
    ring
  rw [harg, Real.exp_add, Real.exp_sub, Real.exp_log hm, Real.exp_log hp]
  simp only [div_eq_mul_inv]

/-- Values of $\widetilde{\psi}$ at the origin and both stagnation points equal $1$. -/
lemma zeroSumModStream_origin : zeroSumModStream 0 0 = 1 := by
  unfold zeroSumModStream
  norm_num

lemma zeroSumModStream_saddle_pos : zeroSumModStream (√3 / 2) 0 = 1 := by
  unfold zeroSumModStream
  have hsq3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : (√3 / 2) ^ 2 + (0 - 1 / 2 : ℝ) ^ 2 = 1 := by nlinarith [hsq3]
  have h2 : (√3 / 2) ^ 2 + (0 + 1 / 2 : ℝ) ^ 2 = 1 := by nlinarith [hsq3]
  rw [h1, h2]
  norm_num

lemma zeroSumModStream_saddle_neg : zeroSumModStream (-(√3 / 2)) 0 = 1 := by
  unfold zeroSumModStream
  have hsq3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : (-(√3 / 2)) ^ 2 + (0 - 1 / 2 : ℝ) ^ 2 = 1 := by nlinarith [hsq3]
  have h2 : (-(√3 / 2)) ^ 2 + (0 + 1 / 2 : ℝ) ^ 2 = 1 := by nlinarith [hsq3]
  rw [h1, h2]
  norm_num

/-- Conservation of the modified stream function $\widetilde{\psi}$ along any trajectory of
`zeroSumField` away from $(0, -1/2)$. -/
theorem hasDerivAt_zeroSumModStream_along {x y : ℝ → ℝ} {t : ℝ}
    (hx : HasDerivAt x (zeroSumField (x t, y t)).1 t)
    (hy : HasDerivAt y (zeroSumField (x t, y t)).2 t)
    (hp : (x t) ^ 2 + (y t + 1 / 2) ^ 2 ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ zeroSumModStream (x s) (y s)) 0 t := by
  have hx2 : HasDerivAt (fun s : ℝ ↦ (x s) ^ 2) (2 * x t * (zeroSumField (x t, y t)).1) t := by
    convert hx.fun_mul hx using 1
    · ext s; ring
    · ring
  have hnum : HasDerivAt (fun s : ℝ ↦ (x s) ^ 2 + (y s - 1 / 2) ^ 2)
      (2 * x t * (zeroSumField (x t, y t)).1 +
       2 * (y t - 1 / 2) * (zeroSumField (x t, y t)).2) t := by
    have hy_sub := hy.sub_const (1 / 2 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ (y s - 1 / 2) ^ 2)
        (2 * (y t - 1 / 2) * (zeroSumField (x t, y t)).2) t := by
      convert hy_sub.fun_mul hy_sub using 1
      · ext s; ring
      · ring
    exact hx2.add h2
  have hden : HasDerivAt (fun s : ℝ ↦ (x s) ^ 2 + (y s + 1 / 2) ^ 2)
      (2 * x t * (zeroSumField (x t, y t)).1 +
       2 * (y t + 1 / 2) * (zeroSumField (x t, y t)).2) t := by
    have hy_add := hy.add_const (1 / 2 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ (y s + 1 / 2) ^ 2)
        (2 * (y t + 1 / 2) * (zeroSumField (x t, y t)).2) t := by
      convert hy_add.fun_mul hy_add using 1
      · ext s; ring
      · ring
    exact hx2.add h2
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * y s))
      (Real.exp (2 * y t) * (2 * (zeroSumField (x t, y t)).2)) t :=
    (hy.const_mul 2).exp
  have hquot := HasDerivAt.fun_mul (HasDerivAt.fun_div hnum hden hp) hexp
  have hfun : (fun s : ℝ ↦ zeroSumModStream (x s) (y s)) =
      fun s : ℝ ↦ ((x s) ^ 2 + (y s - 1 / 2) ^ 2) / ((x s) ^ 2 + (y s + 1 / 2) ^ 2) *
        Real.exp (2 * y s) := by
    ext s
    simp [zeroSumModStream, div_eq_mul_inv]
  rw [hfun]
  convert hquot using 1
  by_cases hm : (x t) ^ 2 + (y t - 1 / 2) ^ 2 = 0
  · have hx0 : x t = 0 := by nlinarith [sq_nonneg (x t), sq_nonneg (y t - 1 / 2)]
    simp [zeroSumField, hx0]
  · unfold zeroSumField
    set lp := (x t) ^ 2 + (y t + 1 / 2) ^ 2
    set lm := (x t) ^ 2 + (y t - 1 / 2) ^ 2
    change 0 =
      ((2 * x t * (-(y t - 1 / 2) / lm + (y t + 1 / 2) / lp - 1) +
            2 * (y t - 1 / 2) * (x t / lm - x t / lp)) * lp -
          lm * (2 * x t * (-(y t - 1 / 2) / lm + (y t + 1 / 2) / lp - 1) +
            2 * (y t + 1 / 2) * (x t / lm - x t / lp))) / lp ^ 2 *
        Real.exp (2 * y t) +
      lm / lp * (Real.exp (2 * y t) * (2 * (x t / lm - x t / lp)))
    field_simp [hp, hm]
    dsimp [lp, lm]
    ring

/-- Outside the horizontal strip $\lvert y\rvert \le 1/2$, the horizontal velocity component
$\dot{x}$ is strictly negative (and in particular satisfies $\dot{x} < 1$, Section 2.1). -/
theorem zeroSumField_fst_neg_of_abs_gt_half {x y : ℝ} (hy : 1 / 2 < |y|) :
    (zeroSumField (x, y)).1 < 0 := by
  unfold zeroSumField
  have hy0 : y ≠ 0 := by
    intro h
    simp [h] at hy
    norm_num at hy
  rcases lt_or_gt_of_ne hy0 with hneg | hpos
  · have hy_lt : y < -(1 / 2) := by
      have habs : 1 / 2 < -y := by rwa [abs_of_neg hneg] at hy
      linarith
    set b := -(y - 1 / 2)
    have hb : 1 < b := by dsimp [b]; linarith
    have hden_a : 0 < x ^ 2 + (y + 1 / 2) ^ 2 := by
      have : 0 < (y + 1 / 2) ^ 2 := sq_pos_of_ne_zero (by linarith)
      linarith [sq_nonneg x]
    have hden_b : 0 < x ^ 2 + (y - 1 / 2) ^ 2 := by
      have : 0 < (y - 1 / 2) ^ 2 := sq_pos_of_ne_zero (by linarith)
      linarith [sq_nonneg x]
    have h1 : (y + 1 / 2) / (x ^ 2 + (y + 1 / 2) ^ 2) < 0 :=
      div_neg_of_neg_of_pos (by linarith) hden_a
    have h2 : -(y - 1 / 2) / (x ^ 2 + (y - 1 / 2) ^ 2) < 1 := by
      rw [div_lt_one hden_b]
      nlinarith [sq_nonneg x, sq_nonneg (b - 1)]
    linarith
  · have hy_gt : 1 / 2 < y := by rwa [abs_of_pos hpos] at hy
    set b := y + 1 / 2
    have hb : 1 < b := by dsimp [b]; linarith
    have hden_a : 0 < x ^ 2 + (y - 1 / 2) ^ 2 := by
      have : 0 < (y - 1 / 2) ^ 2 := sq_pos_of_ne_zero (by linarith)
      linarith [sq_nonneg x]
    have hden_b : 0 < x ^ 2 + (y + 1 / 2) ^ 2 := by
      have : 0 < (y + 1 / 2) ^ 2 := sq_pos_of_ne_zero (by linarith)
      linarith [sq_nonneg x]
    have h1 : -(y - 1 / 2) / (x ^ 2 + (y - 1 / 2) ^ 2) < 0 :=
      div_neg_of_neg_of_pos (by linarith) hden_a
    have h2 : (y + 1 / 2) / (x ^ 2 + (y + 1 / 2) ^ 2) < 1 := by
      rw [div_lt_one hden_b]
      nlinarith [sq_nonneg x, sq_nonneg (b - 1)]
    linarith

end Papers.arxiv_2307_13478
