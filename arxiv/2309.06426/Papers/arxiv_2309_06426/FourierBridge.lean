module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Coti Zelati, Augusto Del Zotto,
   "Suppression of lift-up effect in the 3D Boussinesq equations around a stably stratified
   Couette flow", arXiv:2309.06426v1, https://arxiv.org/abs/2309.06426v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06426.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fourier Decomposition, Moving Frame, and Streak Reduction

Properties of the streamwise zero-mode projection (`xZeroMode`), nonzero-mode projection
(`xNonzeroMode`), moving-frame Fourier shift $\Phi_{k,l}(\eta) = \varphi_{k,l}(\eta + kt)$,
$L^2_y$ invariance under shear shift, incompressibility at $(k, l) = (0, 0)$, and the explicit
inviscid/diffusive lift-up solution (`eq:liftupsol`) when $\beta = 0$.

## Main declarations

* `Papers.«arxiv-2309.06426».integral_fourier_eq_zero`: orthogonality of nonzero Fourier
  characters on `Torus2Pi` against constants.
* `Papers.«arxiv-2309.06426».fourierMode_xZeroMode_of_ne_zero`,
  `Papers.«arxiv-2309.06426».fourierMode_xZeroMode_zero`,
  `Papers.«arxiv-2309.06426».fourierMode_xNonzeroMode_zero`,
  `Papers.«arxiv-2309.06426».fourierMode_xNonzeroMode_of_ne_zero`: Fourier characterization of the
  zero-mode and nonzero-mode projections (`eq:defzeromode`).
* `Papers.«arxiv-2309.06426».fourierMode_toMovingFrame`: moving-frame Fourier shift
  $\Phi_{k,l}(\eta) = \varphi_{k,l}(\eta + kt)$ (`eq:changelin`).
* `Papers.«arxiv-2309.06426».integral_norm_sq_shift_y`: $L^2_y$ norm invariance under the
  moving-frame shear shift $\eta \mapsto \eta - kt$.
* `Papers.«arxiv-2309.06426».liftUpStreakSolution`,
  `Papers.«arxiv-2309.06426».isZeroFourierSol_liftUpStreakSolution`: explicit linear-in-time
  streak solution (`eq:liftupsol`) when $\beta = 0$.

## Source correspondence

* Section 1.1 (`eq:defzeromode`, `eq:k=0mode`, `eq:liftupsol`), Section 2.1 (`eq:changelin`–
  `eq:defp`), and Section 3 (`eq:k=0modeFou`, $l = 0$ reduction) of `CZDZ-Linear3DBoussinesq.tex`
  (`arXiv:2309.06426`).
-/

@[expose] public section

open MeasureTheory Complex
open scoped Real

namespace Papers.arxiv_2309_06426

/-! ### Torus Fourier orthogonality and mode projections -/

/-- Any nontrivial Fourier character `fourier n` ($n \neq 0$) has zero integral on `Torus2Pi`
with respect to normalized Haar measure. -/
theorem integral_fourier_eq_zero {n : ℤ} (hn : n ≠ 0) :
    ∫ x : Torus2Pi, fourier n x ∂AddCircle.haarAddCircle = 0 := by
  have hT : (0 : ℝ) < 2 * Real.pi := fact_two_pi_pos.out
  let c : Torus2Pi := ↑((2 * Real.pi) / 2 / (n : ℝ))
  have hshift :
      ∫ x : Torus2Pi, fourier n (x + c) ∂AddCircle.haarAddCircle =
        ∫ x : Torus2Pi, fourier n x ∂AddCircle.haarAddCircle :=
    integral_add_right_eq_self (fun x : Torus2Pi ↦ (fourier n x : ℂ)) c
  have hneg :
      ∫ x : Torus2Pi, fourier n (x + c) ∂AddCircle.haarAddCircle =
        -∫ x : Torus2Pi, fourier n x ∂AddCircle.haarAddCircle := by
    have hpt : ∀ x : Torus2Pi,
        (fourier n (x + c) : ℂ) = -(fourier n x : ℂ) := fun x ↦
      fourier_add_half_inv_index hn hT x
    simp_rw [hpt, integral_neg]
  have h2 : (2 : ℂ) * ∫ x : Torus2Pi, fourier n x ∂AddCircle.haarAddCircle = 0 := by
    linear_combination -hshift + hneg
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- For the trivial character $n = 0$, the Haar integral on `Torus2Pi` is $1$. -/
theorem integral_fourier_zero :
    ∫ x : Torus2Pi, fourier (0 : ℤ) x ∂AddCircle.haarAddCircle = 1 := by
  simp

/-- `xZeroMode` is idempotent: taking the $x$-average of an $x$-independent function returns the
same function. -/
@[simp]
theorem xZeroMode_const (ψ : ℝ × Torus2Pi → ℂ) :
    xZeroMode (fun p : Domain3D ↦ ψ (p.2.1, p.2.2)) = ψ := by
  ext ⟨y, z⟩
  simp only [xZeroMode_apply, integral_const, Measure.real, measure_univ,
    ENNReal.toReal_one, one_smul]

/-- `xZeroMode` is idempotent on general functions `φ : Domain3D → ℂ`. -/
theorem xZeroMode_xZeroMode (φ : Domain3D → ℂ) :
    xZeroMode (fun p : Domain3D ↦ xZeroMode φ (p.2.1, p.2.2)) = xZeroMode φ :=
  xZeroMode_const (xZeroMode φ)

/-- The nonzero streamwise projection $\varphi_{\neq}$ has vanishing $x$-average everywhere. -/
@[simp]
theorem xZeroMode_xNonzeroMode (φ : Domain3D → ℂ) :
    xZeroMode (xNonzeroMode φ) = 0 := by
  ext ⟨y, z⟩
  simp only [xZeroMode_apply, xNonzeroMode_apply, Pi.zero_apply]
  by_cases hint : Integrable (fun x : Torus2Pi ↦ φ (x, y, z)) AddCircle.haarAddCircle
  · rw [integral_sub hint (integrable_const _)]
    simp
  · have hnot : ¬ Integrable (fun x : Torus2Pi ↦ φ (x, y, z) - xZeroMode φ (y, z))
        AddCircle.haarAddCircle := by
      intro hsub
      have hsum : Integrable
          (fun x : Torus2Pi ↦ (φ (x, y, z) - xZeroMode φ (y, z)) + xZeroMode φ (y, z))
          AddCircle.haarAddCircle :=
        hsub.add (integrable_const (xZeroMode φ (y, z)))
      have heq : (fun x : Torus2Pi ↦ (φ (x, y, z) - xZeroMode φ (y, z)) + xZeroMode φ (y, z)) =
          (fun x : Torus2Pi ↦ φ (x, y, z)) := by
        ext x
        ring
      rw [heq] at hsum
      exact hint hsum
    exact integral_undef hnot

/-- Any $x$-independent function $\psi(y, z)$ has vanishing Fourier modes $\psi_{k,l}(\eta) = 0$
for all $k \neq 0$. -/
theorem fourierMode_xIndependent_of_ne_zero (ψ : ℝ × Torus2Pi → ℂ) {k : ℤ} (hk : k ≠ 0)
    (l : ℤ) (η : ℝ) :
    fourierMode (fun p : Domain3D ↦ ψ (p.2.1, p.2.2)) k l η = 0 := by
  rw [fourierMode_def, domainMeasure_def]
  by_cases hint : Integrable
      (fun p : Domain3D ↦
        fourier (-k) p.1 * Complex.exp (-Complex.I * (η : ℂ) * (p.2.1 : ℂ)) *
          fourier (-l) p.2.2 * ψ (p.2.1, p.2.2))
      (AddCircle.haarAddCircle.prod (volume.prod AddCircle.haarAddCircle))
  · rw [integral_prod _ hint]
    have hinner : ∀ x : Torus2Pi,
        (∫ yz : ℝ × Torus2Pi,
          fourier (-k) x * Complex.exp (-Complex.I * (η : ℂ) * (yz.1 : ℂ)) *
            fourier (-l) yz.2 * ψ yz ∂(volume.prod AddCircle.haarAddCircle)) =
        fourier (-k) x *
          ∫ yz : ℝ × Torus2Pi,
            Complex.exp (-Complex.I * (η : ℂ) * (yz.1 : ℂ)) *
              fourier (-l) yz.2 * ψ yz ∂(volume.prod AddCircle.haarAddCircle) := by
      intro x
      simp_rw [mul_assoc]
      exact integral_const_mul _ _
    simp_rw [hinner, integral_mul_const]
    rw [integral_fourier_eq_zero (neg_ne_zero.mpr hk), zero_mul]
  · exact integral_undef hint

/-- The streamwise zero mode $\varphi_0$ has vanishing Fourier modes $(\varphi_0)_{k,l}(\eta) = 0$
for all $k \neq 0$. -/
@[simp]
theorem fourierMode_xZeroMode_of_ne_zero (φ : Domain3D → ℂ) {k : ℤ} (hk : k ≠ 0)
    (l : ℤ) (η : ℝ) :
    fourierMode (fun p : Domain3D ↦ xZeroMode φ (p.2.1, p.2.2)) k l η = 0 :=
  fourierMode_xIndependent_of_ne_zero (xZeroMode φ) hk l η

/-- At $k = 0$, the Fourier mode of $\varphi_0$ agrees with the Fourier mode of $\varphi$
whenever both Fourier integrands are integrable on `Domain3D`. -/
theorem fourierMode_xZeroMode_zero (φ : Domain3D → ℂ) (l : ℤ) (η : ℝ)
    (hint : Integrable
      (fun p : Domain3D ↦
        Complex.exp (-Complex.I * (η : ℂ) * (p.2.1 : ℂ)) * fourier (-l) p.2.2 * φ p)
      domainMeasure)
    (hint0 : Integrable
      (fun p : Domain3D ↦
        Complex.exp (-Complex.I * (η : ℂ) * (p.2.1 : ℂ)) *
          fourier (-l) p.2.2 * xZeroMode φ (p.2.1, p.2.2))
      domainMeasure) :
    fourierMode (fun p : Domain3D ↦ xZeroMode φ (p.2.1, p.2.2)) 0 l η =
      fourierMode φ 0 l η := by
  rw [fourierMode_def, fourierMode_def]
  simp only [neg_zero, fourier_zero, one_mul]
  rw [domainMeasure_def] at hint hint0 ⊢
  rw [integral_prod_symm _ hint0, integral_prod_symm _ hint]
  congr 1 with ⟨y, z⟩
  simp [xZeroMode_apply, integral_const_mul]

/-- The nonzero streamwise mode $\varphi_{\neq}$ has vanishing $k = 0$ Fourier modes. -/
theorem fourierMode_xNonzeroMode_zero (φ : Domain3D → ℂ) (l : ℤ) (η : ℝ)
    (hint : Integrable
      (fun p : Domain3D ↦
        Complex.exp (-Complex.I * (η : ℂ) * (p.2.1 : ℂ)) * fourier (-l) p.2.2 * φ p)
      domainMeasure)
    (hint0 : Integrable
      (fun p : Domain3D ↦
        Complex.exp (-Complex.I * (η : ℂ) * (p.2.1 : ℂ)) *
          fourier (-l) p.2.2 * xZeroMode φ (p.2.1, p.2.2))
      domainMeasure) :
    fourierMode (xNonzeroMode φ) 0 l η = 0 := by
  rw [fourierMode_def]
  simp only [neg_zero, fourier_zero, one_mul]
  have hsub :
      (fun p : Domain3D ↦
        Complex.exp (-Complex.I * (η : ℂ) * (p.2.1 : ℂ)) *
          fourier (-l) p.2.2 * xNonzeroMode φ p) =
      (fun p : Domain3D ↦
        Complex.exp (-Complex.I * (η : ℂ) * (p.2.1 : ℂ)) * fourier (-l) p.2.2 * φ p -
          Complex.exp (-Complex.I * (η : ℂ) * (p.2.1 : ℂ)) *
            fourier (-l) p.2.2 * xZeroMode φ (p.2.1, p.2.2)) := by
    ext p
    rw [xNonzeroMode_apply]
    ring
  rw [hsub, integral_sub hint hint0]
  have h0 := fourierMode_xZeroMode_zero φ l η hint hint0
  rw [fourierMode_def, fourierMode_def] at h0
  simp only [neg_zero, fourier_zero, one_mul] at h0
  rw [h0, sub_self]

/-- For $k \neq 0$, the Fourier modes of $\varphi_{\neq}$ equal those of $\varphi$ whenever
both Fourier integrands are integrable. -/
theorem fourierMode_xNonzeroMode_of_ne_zero (φ : Domain3D → ℂ) {k : ℤ} (hk : k ≠ 0)
    (l : ℤ) (η : ℝ)
    (hint : Integrable
      (fun p : Domain3D ↦
        fourier (-k) p.1 * Complex.exp (-Complex.I * (η : ℂ) * (p.2.1 : ℂ)) *
          fourier (-l) p.2.2 * φ p)
      domainMeasure)
    (hint0 : Integrable
      (fun p : Domain3D ↦
        fourier (-k) p.1 * Complex.exp (-Complex.I * (η : ℂ) * (p.2.1 : ℂ)) *
          fourier (-l) p.2.2 * xZeroMode φ (p.2.1, p.2.2))
      domainMeasure) :
    fourierMode (xNonzeroMode φ) k l η = fourierMode φ k l η := by
  rw [fourierMode_def]
  have hsub :
      (fun p : Domain3D ↦
        fourier (-k) p.1 * Complex.exp (-Complex.I * (η : ℂ) * (p.2.1 : ℂ)) *
          fourier (-l) p.2.2 * xNonzeroMode φ p) =
      (fun p : Domain3D ↦
        fourier (-k) p.1 * Complex.exp (-Complex.I * (η : ℂ) * (p.2.1 : ℂ)) *
          fourier (-l) p.2.2 * φ p -
        fourier (-k) p.1 * Complex.exp (-Complex.I * (η : ℂ) * (p.2.1 : ℂ)) *
          fourier (-l) p.2.2 * xZeroMode φ (p.2.1, p.2.2)) := by
    ext p
    rw [xNonzeroMode_apply]
    ring
  rw [hsub, integral_sub hint hint0]
  have h0 := fourierMode_xZeroMode_of_ne_zero φ hk l η
  rw [fourierMode_def] at h0
  rw [h0, sub_zero, fourierMode_def]

/-! ### Moving-frame Fourier shift and $L^2_y$ invariance -/

/-- Character identity for Couette moving-frame translation:
$e^{-i k (X + Yt)} e^{-i \eta Y} = e^{-i k X} e^{-i (\eta + kt) Y}$. -/
theorem fourier_movingFrame_phase (k : ℤ) (η t : ℝ) (X : Torus2Pi) (Y : ℝ) :
    (fourier (-k) (X + ((Y * t : ℝ) : Torus2Pi)) : ℂ) *
        Complex.exp (-Complex.I * (η : ℂ) * (Y : ℂ)) =
      (fourier (-k) X : ℂ) * Complex.exp (-Complex.I * ((η + (k : ℝ) * t : ℝ) : ℂ) * (Y : ℂ)) := by
  have hT : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul, ← fourier_apply]
  have hcoe : (AddCircle.toCircle ((-k) • ((Y * t : ℝ) : Torus2Pi)) : ℂ) =
      Complex.exp (-Complex.I * ((k : ℝ) * t : ℝ) * (Y : ℂ)) := by
    rw [← fourier_apply, fourier_coe_apply]
    congr 1
    push_cast
    field_simp [hT]
  rw [hcoe, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Moving-frame Fourier transform identity (`eq:changelin`–`eq:defp`):
if $\Phi(X, Y, Z) = \varphi(X + Yt, Y, Z)$, then $\varphi_{k,l}(\eta) = \Phi_{k,l}(\eta + kt)$. -/
theorem fourierMode_toMovingFrame (φ : Domain3D → ℂ) (t : ℝ) (k l : ℤ) (η : ℝ)
    (hint : Integrable
      (fun p : Domain3D ↦
        fourier (-k) p.1 * Complex.exp (-Complex.I * (η : ℂ) * (p.2.1 : ℂ)) *
          fourier (-l) p.2.2 * φ p)
      domainMeasure)
    (hintM : Integrable
      (fun P : Domain3D ↦
        fourier (-k) P.1 *
          Complex.exp (-Complex.I * ((η + (k : ℝ) * t : ℝ) : ℂ) * (P.2.1 : ℂ)) *
          fourier (-l) P.2.2 * φ (fromMovingFrame t P))
      domainMeasure) :
    fourierMode φ k l η =
      fourierMode (fun P : Domain3D ↦ φ (fromMovingFrame t P)) k l (η + (k : ℝ) * t) := by
  rw [fourierMode_def, fourierMode_def]
  rw [domainMeasure_def] at hint hintM ⊢
  rw [integral_prod_symm _ hint, integral_prod_symm _ hintM]
  congr 1 with ⟨Y, Z⟩
  have hslice : ∀ X : Torus2Pi,
      fourier (-k) (X + ((Y * t : ℝ) : Torus2Pi)) *
        Complex.exp (-Complex.I * (η : ℂ) * (Y : ℂ)) *
        fourier (-l) Z * φ (X + ((Y * t : ℝ) : Torus2Pi), Y, Z) =
      fourier (-k) X *
        Complex.exp (-Complex.I * ((η + (k : ℝ) * t : ℝ) : ℂ) * (Y : ℂ)) *
        fourier (-l) Z * φ (fromMovingFrame t (X, Y, Z)) := by
    intro X
    simp only [fromMovingFrame_apply]
    congr 2
    exact fourier_movingFrame_phase k η t X Y
  simp_rw [← hslice]
  exact (integral_add_right_eq_self
    (fun X : Torus2Pi ↦
      fourier (-k) X * Complex.exp (-Complex.I * (η : ℂ) * (Y : ℂ)) *
        fourier (-l) Z * φ (X, Y, Z))
    ((Y * t : ℝ) : Torus2Pi)).symm

/-- Invariance of the $L^2_y$ norm under the moving-frame frequency shift $\eta \mapsto \eta - kt$:
$\int_{\mathbb{R}} \|\varphi_{k,l}(\eta)\|^2\,\mathrm{d}\eta =
\int_{\mathbb{R}} \|\Phi_{k,l}(\eta)\|^2\,\mathrm{d}\eta$ when $\Phi_{k,l}(\eta) =
\varphi_{k,l}(\eta + kt)$. -/
theorem integral_norm_sq_shift_y (f : ℝ → ℂ) (a : ℝ) :
    ∫ η : ℝ, ‖f (η + a)‖ ^ 2 = ∫ η : ℝ, ‖f η‖ ^ 2 :=
  integral_add_right_eq_self (fun η : ℝ ↦ ‖f η‖ ^ 2) a

/-! ### Special streak regimes: $l = 0$ incompressibility and $\beta = 0$ lift-up -/

/-- At $(k, l) = (0, 0)$ with $\eta \neq 0$, the Fourier-space divergence-free condition
$i\eta u^2_{0,0}(\eta) = 0$ forces $u^2_{0,0}(\eta) = 0$ (Section 3, line 415). -/
theorem zeroMode_l_zero_u2_eq_zero {η : ℝ} (hη : η ≠ 0) {u2 : ℂ}
    (hdiv : Complex.I * (η : ℂ) * u2 = 0) :
    u2 = 0 := by
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη
  exact (mul_eq_zero.mp hdiv).resolve_left (mul_ne_zero hI hηc)

/-- Explicit streak solution (`eq:liftupsol`) in the homogeneous ($\beta = 0$) Couette flow:
$u_0(t) = e^{-\nu |\eta, l|^2 t} (u^1_0(0) - t u^2_0(0), u^2_0(0), u^3_0(0))$, showing linear-in-$t$
transient growth (the lift-up effect) before the viscous time scale $t \sim \nu^{-1}$. -/
noncomputable def liftUpStreakSolution (ν η : ℝ) (l : ℤ) (u1_0 u2_0 u3_0 : ℂ) (t : ℝ) :
    ℂ × ℂ × ℂ :=
  let decay := Complex.exp (-(ν : ℂ) * (yzNormSq η l : ℂ) * (t : ℂ))
  (decay * (u1_0 - (t : ℂ) * u2_0), decay * u2_0, decay * u3_0)

/-- The explicit lift-up formula `liftUpStreakSolution` solves `IsZeroFourierSol` at $\beta = 0$
(with $\theta_0 = 0$). -/
theorem isZeroFourierSol_liftUpStreakSolution (ν κ η : ℝ) (l : ℤ)
    (u1_0 u2_0 u3_0 : ℂ) :
    IsZeroFourierSol 0 ν κ η l
      (fun t ↦ (liftUpStreakSolution ν η l u1_0 u2_0 u3_0 t).1)
      (fun t ↦ (liftUpStreakSolution ν η l u1_0 u2_0 u3_0 t).2.1)
      (fun t ↦ (liftUpStreakSolution ν η l u1_0 u2_0 u3_0 t).2.2)
      (fun _ ↦ 0) := by
  let rate : ℂ := -(ν : ℂ) * (yzNormSq η l : ℂ)
  have hdecay : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ Complex.exp (rate * (s : ℂ)))
        (Complex.exp (rate * (t : ℂ)) * (rate * 1)) t := by
    intro t
    have hid : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    exact (hid.const_mul rate).cexp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t _
    dsimp only [liftUpStreakSolution]
    have hlin : HasDerivAt (fun s : ℝ ↦ u1_0 - (s : ℂ) * u2_0) (-u2_0) t := by
      have hid : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      simpa using (hid.mul_const u2_0).const_sub u1_0
    convert (hdecay t).mul hlin using 1
    dsimp only [rate]
    ring
  · intro t _
    dsimp only [liftUpStreakSolution]
    convert (hdecay t).mul_const u2_0 using 1
    dsimp only [rate]
    ring
  · intro t _
    dsimp only [liftUpStreakSolution]
    convert (hdecay t).mul_const u3_0 using 1
    dsimp only [rate]
    ring
  · intro t _
    simpa using (hasDerivAt_const t (0 : ℂ))

end Papers.arxiv_2309_06426
