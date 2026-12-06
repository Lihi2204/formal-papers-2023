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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PaperLib.Analysis.FluidVortexInstability.KirchhoffVortex
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Point Vortex Equations of Motion and Stream Function (`arXiv:2307.13478`, Section 1)

This module formalizes the foundational equations of planar $n$-point vortex dynamics and
passive particle advection from Section 1 of Gil M. Marques, Sílvio Gama, and Fernando L.
Pereira, *"Analytic characterization of stability islands on two point vortex systems"*,
`arXiv:2307.13478v1`.

## Main declarations

* `vortexConjugateVelocity`: The conjugate velocity $\dot{z}_\alpha^*$ induced on the $\alpha$-th
  vortex by the remaining $n - 1$ vortices, defined via `TauCeti.PDE.kirchhoffVelocity`.
* `vortexStreamFunction`: The planar stream function
  $\psi(z) = -\frac{1}{2\pi} \sum_{\alpha=1}^n \Gamma_\alpha \log\lvert z - z_\alpha\rvert
  = -\frac{1}{4\pi} \sum_{\alpha=1}^n \Gamma_\alpha \log\lvert z - z_\alpha\rvert^2$,
  defined via `TauCeti.planarNewtonianKernel`.
* `passiveConjugateVelocity`: The conjugate velocity $\dot{z}^*$ of a passive particle advected by
  $n$ point vortices.
* `hasDerivAt_vortexStreamFunction_re` and `hasDerivAt_vortexStreamFunction_im`: The partial
  derivatives $\frac{\partial \psi}{\partial x} = -\mathrm{Im}(\dot{z})$ and
  $\frac{\partial \psi}{\partial y} = \mathrm{Re}(\dot{z})$, establishing the Hamiltonian
  and Wirtinger stream-function relations $\dot{z}^* = 2i \frac{\partial \psi}{\partial z}$.
* `twoVortexConjugateVelocity₁` (`twoVortexConjugateVelocity₁_def`), `twoVortexConjugateVelocity₂`
  (`twoVortexConjugateVelocity₂_def`), and `twoPassiveConjugateVelocity`
  (`twoPassiveConjugateVelocity_def`): Specialization to $n = 2$, together with conservation of
  the circulation-weighted center $\Gamma_1 z_1 + \Gamma_2 z_2$ via
  `TauCeti.PDE.sum_smul_kirchhoffVelocity_eq_zero`.

## Source correspondence

* `RSPA_Author_tex.tex`, Section 1 (Eq. (1), stream function).

## Formalization Notes

* In `RSPA_Author_tex.tex:92`, the stream function is written with prefactor $-\frac{1}{4\pi}$ in
  front of $\log\lvert z - z_\alpha\rvert$ rather than $-\frac{1}{2\pi}$ (equivalently
  $-\frac{1}{4\pi}\log\lvert z - z_\alpha\rvert^2$, as used later in `RSPA_Author_tex.tex:215`);
  see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2307_13478

open Complex Real

private lemma star_planarBiotSavartKernel_eq (w : ℂ) :
    star (TauCeti.PDE.planarBiotSavartKernel w) =
      (1 / (2 * (Real.pi : ℂ) * Complex.I)) / w := by
  by_cases hw : w = 0
  · simp [hw]
  · rw [TauCeti.PDE.planarBiotSavartKernel_def]
    have hnormSq : ((‖w‖ ^ 2 : ℝ) : ℂ) = w * star w := by
      rw [← Complex.normSq_eq_norm_sq]
      exact_mod_cast (Complex.mul_conj w).symm
    simp only [Complex.star_def, map_div₀, map_mul, conj_I, map_ofNat, conj_ofReal,
      show (‖w‖ ^ 2 : ℂ) = ((‖w‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl, hnormSq]
    have hstar_ne : star w ≠ 0 := star_ne_zero.mpr hw
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [← Complex.star_def]
    simp only [star_star]
    field_simp [hw, hstar_ne, hpi, Complex.I_ne_zero]
    rw [Complex.I_sq]
    ring

/-- Conjugate velocity $\dot{z}_\alpha^*$ of the $\alpha$-th vortex in a system of $n$
planar point vortices at positions $z_1, \dots, z_n \in \mathbb{C}$ with circulations
$\Gamma_1, \dots, \Gamma_n \in \mathbb{R}$, given by
$$\dot{z}_\alpha^* = \frac{1}{2\pi i} \sum_{\beta \neq \alpha}
  \frac{\Gamma_\beta}{z_\alpha - z_\beta}.$$ -/
@[expose] noncomputable def vortexConjugateVelocity (n : ℕ) (Γ : Fin n → ℝ) (z : Fin n → ℂ)
    (α : Fin n) : ℂ :=
  star (TauCeti.PDE.kirchhoffVelocity Γ z α)

lemma vortexConjugateVelocity_eq_star_kirchhoffVelocity (n : ℕ) (Γ : Fin n → ℝ) (z : Fin n → ℂ)
    (α : Fin n) :
    vortexConjugateVelocity n Γ z α = star (TauCeti.PDE.kirchhoffVelocity Γ z α) :=
  rfl

lemma vortexConjugateVelocity_def (n : ℕ) (Γ : Fin n → ℝ) (z : Fin n → ℂ) (α : Fin n) :
    vortexConjugateVelocity n Γ z α =
      (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∑ β ∈ Finset.univ.erase α, (Γ β : ℂ) / (z α - z β) := by
  rw [vortexConjugateVelocity_eq_star_kirchhoffVelocity,
    TauCeti.PDE.kirchhoffVelocity_eq_sum_erase, star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Complex.real_smul, star_mul, Complex.star_def, conj_ofReal, ← Complex.star_def,
    star_planarBiotSavartKernel_eq]
  ring

/-- Stream function
$$\psi(z) = -\frac{1}{2\pi} \sum_{\alpha=1}^n \Gamma_\alpha \log\lvert z - z_\alpha\rvert
  = -\frac{1}{4\pi} \sum_{\alpha=1}^n \Gamma_\alpha \log\lvert z - z_\alpha\rvert^2$$
for an incompressible planar flow generated by $n$ point vortices at $z_1, \dots, z_n$ with
circulations $\Gamma_1, \dots, \Gamma_n$. -/
@[expose] noncomputable def vortexStreamFunction (n : ℕ) (Γ : Fin n → ℝ) (z : Fin n → ℂ)
    (w : ℂ) : ℝ :=
  ∑ α : Fin n, Γ α * TauCeti.planarNewtonianKernel (w - z α)

lemma vortexStreamFunction_eq_sum_planarNewtonianKernel (n : ℕ) (Γ : Fin n → ℝ) (z : Fin n → ℂ)
    (w : ℂ) :
    vortexStreamFunction n Γ z w =
      ∑ α : Fin n, Γ α * TauCeti.planarNewtonianKernel (w - z α) :=
  rfl

lemma vortexStreamFunction_def (n : ℕ) (Γ : Fin n → ℝ) (z : Fin n → ℂ) (w : ℂ) :
    vortexStreamFunction n Γ z w =
      -(1 / (2 * Real.pi)) * ∑ α : Fin n, Γ α * Real.log ‖w - z α‖ := by
  rw [vortexStreamFunction_eq_sum_planarNewtonianKernel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [TauCeti.planarNewtonianKernel_def]
  ring

/-- Conjugate velocity $\dot{z}^*$ of a passive particle at position $w \in \mathbb{C}$ advected
by $n$ point vortices at $z_1, \dots, z_n$ with circulations $\Gamma_1, \dots, \Gamma_n$, given by
$$\dot{z}^* = \frac{1}{2\pi i} \sum_{\alpha=1}^n \frac{\Gamma_\alpha}{w - z_\alpha}.$$ -/
@[expose] noncomputable def passiveConjugateVelocity (n : ℕ) (Γ : Fin n → ℝ) (z : Fin n → ℂ)
    (w : ℂ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ) * Complex.I)) * ∑ α : Fin n, (Γ α : ℂ) / (w - z α)

lemma passiveConjugateVelocity_def (n : ℕ) (Γ : Fin n → ℝ) (z : Fin n → ℂ) (w : ℂ) :
    passiveConjugateVelocity n Γ z w =
      (1 / (2 * (Real.pi : ℂ) * Complex.I)) * ∑ α : Fin n, (Γ α : ℂ) / (w - z α) :=
  rfl

private lemma inv_two_pi_neg_I_eq :
    (1 / (2 * (Real.pi : ℂ) * (-Complex.I))) = ((1 / (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi, Complex.I_ne_zero]
  rw [Complex.I_sq]

/-- Real part $\dot{x} = \mathrm{Re}(\dot{w})$ of the passive particle velocity. -/
lemma re_star_passiveConjugateVelocity (n : ℕ) (Γ : Fin n → ℝ) (z : Fin n → ℂ) (w : ℂ) :
    (star (passiveConjugateVelocity n Γ z w)).re =
      -(1 / (2 * Real.pi)) *
        ∑ α : Fin n, Γ α * (w.im - (z α).im) / Complex.normSq (w - z α) := by
  rw [passiveConjugateVelocity_def]
  simp only [Complex.star_def, map_mul, map_div₀, map_one, map_ofNat, map_sum, map_sub,
    conj_ofReal, conj_I, mul_re]
  rw [inv_two_pi_neg_I_eq]
  simp only [mul_re, mul_im, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    zero_mul, zero_sub, Complex.re_sum, Complex.im_sum]
  rw [neg_mul, Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [div_im, ← map_sub, Complex.normSq_conj]
  simp only [ofReal_re, ofReal_im, conj_im, sub_im, zero_mul, add_zero]
  ring

/-- Imaginary part $\dot{y} = \mathrm{Im}(\dot{w})$ of the passive particle velocity. -/
lemma im_star_passiveConjugateVelocity (n : ℕ) (Γ : Fin n → ℝ) (z : Fin n → ℂ) (w : ℂ) :
    (star (passiveConjugateVelocity n Γ z w)).im =
      (1 / (2 * Real.pi)) *
        ∑ α : Fin n, Γ α * (w.re - (z α).re) / Complex.normSq (w - z α) := by
  rw [passiveConjugateVelocity_def]
  simp only [Complex.star_def, map_mul, map_div₀, map_one, map_ofNat, map_sum, map_sub,
    conj_ofReal, conj_I, mul_im]
  rw [inv_two_pi_neg_I_eq]
  simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, mul_im,
    zero_mul, add_zero, zero_add, Complex.re_sum]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [div_re, ← map_sub, Complex.normSq_conj]
  simp only [ofReal_re, ofReal_im, conj_re, sub_re, zero_mul]
  ring

private lemma log_norm_sub_eq_half_log_normSq (w c : ℂ) :
    Real.log ‖w - c‖ = (1 / 2 : ℝ) * Real.log (Complex.normSq (w - c)) := by
  rw [Complex.normSq_eq_norm_sq, Real.log_pow]
  ring

private lemma normSq_sub_coord_eq (x y : ℝ) (c : ℂ) :
    Complex.normSq ((x : ℂ) + (y : ℂ) * Complex.I - c) = (x - c.re) ^ 2 + (y - c.im) ^ 2 := by
  rw [Complex.normSq_apply]
  simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, sub_im, add_im, mul_im, zero_add]
  ring

private lemma hasDerivAt_log_norm_re {x y : ℝ} {c : ℂ} (hne : (x : ℂ) + (y : ℂ) * Complex.I ≠ c) :
    HasDerivAt (fun u : ℝ ↦ Real.log ‖(u : ℂ) + (y : ℂ) * Complex.I - c‖)
      ((x - c.re) / Complex.normSq ((x : ℂ) + (y : ℂ) * Complex.I - c)) x := by
  have hfun : (fun u : ℝ ↦ Real.log ‖(u : ℂ) + (y : ℂ) * Complex.I - c‖) =
      fun u : ℝ ↦ (1 / 2 : ℝ) * Real.log ((u - c.re) ^ 2 + (y - c.im) ^ 2) := by
    ext u
    rw [log_norm_sub_eq_half_log_normSq, normSq_sub_coord_eq]
  rw [hfun, normSq_sub_coord_eq]
  have hpos : (x - c.re) ^ 2 + (y - c.im) ^ 2 ≠ 0 := by
    rw [← normSq_sub_coord_eq]
    exact (Complex.normSq_pos.mpr (sub_ne_zero.mpr hne)).ne'
  have hd1 : HasDerivAt (fun u : ℝ ↦ (u - c.re) ^ 2 + (y - c.im) ^ 2) (2 * (x - c.re)) x := by
    have := ((hasDerivAt_id x).sub_const c.re).pow 2
    simpa [Nat.cast_ofNat] using this.add_const ((y - c.im) ^ 2)
  have hd2 := (hd1.log hpos).const_mul (1 / 2 : ℝ)
  convert hd2 using 1
  field_simp [hpos]

private lemma hasDerivAt_log_norm_im {x y : ℝ} {c : ℂ} (hne : (x : ℂ) + (y : ℂ) * Complex.I ≠ c) :
    HasDerivAt (fun v : ℝ ↦ Real.log ‖(x : ℂ) + (v : ℂ) * Complex.I - c‖)
      ((y - c.im) / Complex.normSq ((x : ℂ) + (y : ℂ) * Complex.I - c)) y := by
  have hfun : (fun v : ℝ ↦ Real.log ‖(x : ℂ) + (v : ℂ) * Complex.I - c‖) =
      fun v : ℝ ↦ (1 / 2 : ℝ) * Real.log ((x - c.re) ^ 2 + (v - c.im) ^ 2) := by
    ext v
    rw [log_norm_sub_eq_half_log_normSq, normSq_sub_coord_eq]
  rw [hfun, normSq_sub_coord_eq]
  have hpos : (x - c.re) ^ 2 + (y - c.im) ^ 2 ≠ 0 := by
    rw [← normSq_sub_coord_eq]
    exact (Complex.normSq_pos.mpr (sub_ne_zero.mpr hne)).ne'
  have hd1 : HasDerivAt (fun v : ℝ ↦ (x - c.re) ^ 2 + (v - c.im) ^ 2) (2 * (y - c.im)) y := by
    have := ((hasDerivAt_id y).sub_const c.im).pow 2
    simpa [Nat.cast_ofNat] using this.const_add ((x - c.re) ^ 2)
  have hd2 := (hd1.log hpos).const_mul (1 / 2 : ℝ)
  convert hd2 using 1
  field_simp [hpos]

/-- The $x$-partial derivative of the stream function satisfies
$\frac{\partial \psi}{\partial x} = -\dot{y}$. -/
theorem hasDerivAt_vortexStreamFunction_re (n : ℕ) (Γ : Fin n → ℝ) (z : Fin n → ℂ)
    {x y : ℝ} (hne : ∀ α : Fin n, (x : ℂ) + (y : ℂ) * Complex.I ≠ z α) :
    HasDerivAt (fun u : ℝ ↦ vortexStreamFunction n Γ z ((u : ℂ) + (y : ℂ) * Complex.I))
      (-(star (passiveConjugateVelocity n Γ z ((x : ℂ) + (y : ℂ) * Complex.I))).im) x := by
  simp_rw [vortexStreamFunction_def]
  have hsum : HasDerivAt
      (fun u : ℝ ↦ ∑ α : Fin n, Γ α * Real.log ‖(u : ℂ) + (y : ℂ) * Complex.I - z α‖)
      (∑ α : Fin n, Γ α *
        ((x - (z α).re) / Complex.normSq ((x : ℂ) + (y : ℂ) * Complex.I - z α))) x := by
    have hraw := HasDerivAt.sum (u := Finset.univ) fun α _ ↦
      (hasDerivAt_log_norm_re (hne α)).const_mul (Γ α)
    convert hraw using 1
    ext u
    simp
  convert hsum.const_mul (-(1 / (2 * Real.pi))) using 1
  rw [im_star_passiveConjugateVelocity]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero]
  rw [neg_mul, Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  ring

/-- The $y$-partial derivative of the stream function satisfies
$\frac{\partial \psi}{\partial y} = \dot{x}$. -/
theorem hasDerivAt_vortexStreamFunction_im (n : ℕ) (Γ : Fin n → ℝ) (z : Fin n → ℂ)
    {x y : ℝ} (hne : ∀ α : Fin n, (x : ℂ) + (y : ℂ) * Complex.I ≠ z α) :
    HasDerivAt (fun v : ℝ ↦ vortexStreamFunction n Γ z ((x : ℂ) + (v : ℂ) * Complex.I))
      ((star (passiveConjugateVelocity n Γ z ((x : ℂ) + (y : ℂ) * Complex.I))).re) y := by
  simp_rw [vortexStreamFunction_def]
  have hsum : HasDerivAt
      (fun v : ℝ ↦ ∑ α : Fin n, Γ α * Real.log ‖(x : ℂ) + (v : ℂ) * Complex.I - z α‖)
      (∑ α : Fin n, Γ α *
        ((y - (z α).im) / Complex.normSq ((x : ℂ) + (y : ℂ) * Complex.I - z α))) y := by
    have hraw := HasDerivAt.sum (u := Finset.univ) fun α _ ↦
      (hasDerivAt_log_norm_im (hne α)).const_mul (Γ α)
    convert hraw using 1
    ext v
    simp
  convert hsum.const_mul (-(1 / (2 * Real.pi))) using 1
  rw [re_star_passiveConjugateVelocity]
  simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one, zero_add]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  ring

/-- Complex Wirtinger stream-function relation $\dot{z}^* = 2i \frac{\partial \psi}{\partial z}$
where $\frac{\partial \psi}{\partial z} = \frac{1}{2}(\partial_x \psi - i \partial_y \psi)$
(Section 1). -/
theorem passiveConjugateVelocity_eq_two_mul_I_mul_wirtinger (n : ℕ) (Γ : Fin n → ℝ) (z : Fin n → ℂ)
    (w : ℂ) :
    let vx := (star (passiveConjugateVelocity n Γ z w)).re
    let vy := (star (passiveConjugateVelocity n Γ z w)).im
    let dpsi_dz : ℂ := (1 / 2 : ℂ) * ((-vy : ℂ) - Complex.I * (vx : ℂ))
    passiveConjugateVelocity n Γ z w = 2 * Complex.I * dpsi_dz := by
  intro vx vy dpsi_dz
  have hstar : star (passiveConjugateVelocity n Γ z w) = (vx : ℂ) + (vy : ℂ) * Complex.I :=
    (Complex.re_add_im _).symm
  have hconj : passiveConjugateVelocity n Γ z w = (vx : ℂ) - (vy : ℂ) * Complex.I := by
    have := congr_arg star hstar
    simp only [Complex.star_def, Complex.conj_conj, map_add, map_mul, conj_ofReal, conj_I,
      mul_neg, ← sub_eq_add_neg] at this
    exact this
  rw [hconj]
  dsimp [dpsi_dz]
  calc
    (vx : ℂ) - (vy : ℂ) * Complex.I
      = -((vy : ℂ) * Complex.I) - (Complex.I * Complex.I) * (vx : ℂ) := by
          rw [Complex.I_mul_I]; ring
    _ = 2 * Complex.I * ((1 / 2 : ℂ) * ((-vy : ℂ) - Complex.I * (vx : ℂ))) := by ring

/-- Conjugate velocity of the first vortex in a two-vortex system
(Eq. (1), $n = 2$). -/
@[expose] noncomputable def twoVortexConjugateVelocity₁ (Γ₂ : ℝ) (z₁ z₂ : ℂ) : ℂ :=
  (Γ₂ : ℂ) / (2 * (Real.pi : ℂ) * Complex.I * (z₁ - z₂))

lemma twoVortexConjugateVelocity₁_def (Γ₂ : ℝ) (z₁ z₂ : ℂ) :
    twoVortexConjugateVelocity₁ Γ₂ z₁ z₂ =
      (Γ₂ : ℂ) / (2 * (Real.pi : ℂ) * Complex.I * (z₁ - z₂)) :=
  rfl

/-- Conjugate velocity of the second vortex in a two-vortex system
(Eq. (1), $n = 2$). -/
@[expose] noncomputable def twoVortexConjugateVelocity₂ (Γ₁ : ℝ) (z₁ z₂ : ℂ) : ℂ :=
  (Γ₁ : ℂ) / (2 * (Real.pi : ℂ) * Complex.I * (z₂ - z₁))

lemma twoVortexConjugateVelocity₂_def (Γ₁ : ℝ) (z₁ z₂ : ℂ) :
    twoVortexConjugateVelocity₂ Γ₁ z₁ z₂ =
      (Γ₁ : ℂ) / (2 * (Real.pi : ℂ) * Complex.I * (z₂ - z₁)) :=
  rfl

/-- `vortexConjugateVelocity` for $n = 2$ at index `0` agrees with `twoVortexConjugateVelocity₁`. -/
lemma vortexConjugateVelocity_two_zero (Γ : Fin 2 → ℝ) (z : Fin 2 → ℂ) :
    vortexConjugateVelocity 2 Γ z 0 = twoVortexConjugateVelocity₁ (Γ 1) (z 0) (z 1) := by
  rw [vortexConjugateVelocity_def, twoVortexConjugateVelocity₁_def]
  have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  rw [herase, Finset.sum_singleton]
  field_simp

/-- `vortexConjugateVelocity` for $n = 2$ at index `1` agrees with `twoVortexConjugateVelocity₂`. -/
lemma vortexConjugateVelocity_two_one (Γ : Fin 2 → ℝ) (z : Fin 2 → ℂ) :
    vortexConjugateVelocity 2 Γ z 1 = twoVortexConjugateVelocity₂ (Γ 0) (z 0) (z 1) := by
  rw [vortexConjugateVelocity_def, twoVortexConjugateVelocity₂_def]
  have herase : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  rw [herase, Finset.sum_singleton]
  field_simp

/-- Passive particle conjugate velocity in a two-vortex system
(Eq. (3), $n = 2$). -/
@[expose] noncomputable def twoPassiveConjugateVelocity (Γ₁ Γ₂ : ℝ) (z₁ z₂ w : ℂ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ) * Complex.I)) * ((Γ₁ : ℂ) / (w - z₁) + (Γ₂ : ℂ) / (w - z₂))

lemma twoPassiveConjugateVelocity_def (Γ₁ Γ₂ : ℝ) (z₁ z₂ w : ℂ) :
    twoPassiveConjugateVelocity Γ₁ Γ₂ z₁ z₂ w =
      (1 / (2 * (Real.pi : ℂ) * Complex.I)) * ((Γ₁ : ℂ) / (w - z₁) + (Γ₂ : ℂ) / (w - z₂)) :=
  rfl

lemma passiveConjugateVelocity_two (Γ : Fin 2 → ℝ) (z : Fin 2 → ℂ) (w : ℂ) :
    passiveConjugateVelocity 2 Γ z w =
      twoPassiveConjugateVelocity (Γ 0) (Γ 1) (z 0) (z 1) w := by
  rw [passiveConjugateVelocity_def, twoPassiveConjugateVelocity_def, Fin.sum_univ_two]

/-- General $n$-vortex linear impulse cancellation deduced from
`TauCeti.PDE.sum_smul_kirchhoffVelocity_eq_zero`:
$\sum_{\alpha=1}^n \Gamma_\alpha \dot{z}_\alpha^* = 0$. -/
theorem vortexConjugateVelocity_linear_impulse_conserved (n : ℕ) (Γ : Fin n → ℝ)
    (z : Fin n → ℂ) :
    ∑ α : Fin n, (Γ α : ℂ) * vortexConjugateVelocity n Γ z α = 0 := by
  have h := congr_arg star (TauCeti.PDE.sum_smul_kirchhoffVelocity_eq_zero Γ z)
  rw [star_sum, star_zero] at h
  refine Eq.trans (Finset.sum_congr rfl fun α _ ↦ ?_) h
  rw [Complex.real_smul, star_mul, Complex.star_def, conj_ofReal, ← Complex.star_def,
    vortexConjugateVelocity_eq_star_kirchhoffVelocity]
  ring

/-- Linear momentum / center-of-vorticity conservation:
$\Gamma_1 \dot{z}_1^* + \Gamma_2 \dot{z}_2^* = 0$ for any two-vortex configuration. -/
theorem linear_impulse_conserved (Γ₁ Γ₂ : ℝ) (z₁ z₂ : ℂ) :
    (Γ₁ : ℂ) * twoVortexConjugateVelocity₁ Γ₂ z₁ z₂ +
      (Γ₂ : ℂ) * twoVortexConjugateVelocity₂ Γ₁ z₁ z₂ = 0 := by
  have h := vortexConjugateVelocity_linear_impulse_conserved 2 ![Γ₁, Γ₂] ![z₁, z₂]
  rw [Fin.sum_univ_two, vortexConjugateVelocity_two_zero, vortexConjugateVelocity_two_one] at h
  simpa using h

end Papers.arxiv_2307_13478
