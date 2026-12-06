module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. J. Pan-Collantes, C. Muriel, A. Ruiz, J.
   L. Romero, "$\mathcal{C}^{\infty}$-structures in the integration of involutive
   distributions", arXiv:2305.07509, https://arxiv.org/abs/2305.07509, DOI:
   https://doi.org/10.1088/1402-4896/ace403. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07509.AiryOdeStructure

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# $\mathcal{Z}$-Related 1-Forms and Stepwise Integration of the Airy Third-Order ODE

This module formalizes the dual $\mathcal{Z}$-related 1-forms and three-stage stepwise
integration in Example 5.2 (`\label{w_ex3}`--`\label{solucion_ex3}`, lines 1476--1525) of
Pan-Collantes, Muriel, Ruiz, and Romero (`arXiv:2305.07509v1`, *Phys. Scr.* **98** (2023)
085222):
- the $\mathcal{Z}$-related tuple $\langle \omega_1, \omega_2, \omega_3 \rangle$,
- Stage 1: first integral $I_3$, integrating factor $\mu_3$ with
  $dI_3 = \mu_3 \omega_3$, local parametrization $\iota_3$, and reduced forms
  $\widetilde{\omega}_1, \widetilde{\omega}_2$,
- Stage 2: first integral $I_2$ (`\label{I2}`--`\label{G}`), integrating factor
  $\widetilde{\mu}_2$ with $dI_2 = \widetilde{\mu}_2 \widetilde{\omega}_2$, local parametrization
  $\iota_2$, and reduced 1-form $\widehat{\omega}_1$,
- Stage 3: general solution $u(x) = C_1 - H(x)$ (`\label{I1_ex3}`--`\label{solucion_ex3}`) and
  direct verification that $u$ solves the third-order ODE `\label{eq_airy}`.

## Source correspondence

- `01_estilo_Arxiv_original.tex` (`arXiv:2305.07509v1`):
  - Section 5, Example 5.2 (`\label{w_ex3}`--`\label{solucion_ex3}`, lines 1476--1525).

## Formalization Notes

None in this section.
-/

@[expose] public section

open Bundle Filter Manifold VectorField TauCeti
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2305_07509

/-! ### 3. $\mathcal{Z}$-Related 1-Forms & Stepwise Integration -/

/-- Coordinate 1-form $dx$ on $U_{\mathrm{airy}}$. -/
def dxU : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) U_airy ℝ 1 := opensCoordForm U_airy 0
/-- Coordinate 1-form $du$ on $U_{\mathrm{airy}}$. -/
def duU : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) U_airy ℝ 1 := opensCoordForm U_airy 1
/-- Coordinate 1-form $du_1$ on $U_{\mathrm{airy}}$. -/
def du1U : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) U_airy ℝ 1 := opensCoordForm U_airy 2
/-- Coordinate 1-form $du_2$ on $U_{\mathrm{airy}}$. -/
def du2U : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) U_airy ℝ 1 := opensCoordForm U_airy 3

/-- First $\mathcal{Z}$-related 1-form $\omega_1 = -u_1\,dx + du$. -/
def omega1_airy : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) U_airy ℝ 1 :=
  opensScalar U_airy (fun p : Fin 4 → ℝ ↦ -p 2) (contDiffOn_coord U_airy 2).neg • dxU + duU

/-- Second $\mathcal{Z}$-related 1-form $\omega_2 = u_2\,dx - du_1$. -/
def omega2_airy : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) U_airy ℝ 1 :=
  opensScalar U_airy (fun p : Fin 4 → ℝ ↦ p 3) (contDiffOn_coord U_airy 3) • dxU - du1U

/-- Third $\mathcal{Z}$-related 1-form
$\omega_3 = \left(\frac{(u_2+x)^2}{u_1} + u_2 + x + 1 - x u_1\right)dx -
\frac{u_2+x}{u_1}du_1 + du_2$. -/
def omega3_airy : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) U_airy ℝ 1 :=
  opensScalar U_airy (fun p : Fin 4 → ℝ ↦ (p 3 + p 0) ^ 2 / p 2 + p 3 + p 0 + 1 - p 0 * p 2)
    (by
      have hc0 := contDiffOn_coord U_airy 0; have hc2 := contDiffOn_coord U_airy 2
      have hc3 := contDiffOn_coord U_airy 3
      exact ((((((hc3.add hc0).pow 2).div hc2 fun _ hp ↦ hp).add hc3).add hc0).add
        contDiffOn_const).sub (hc0.mul hc2)) • dxU +
  opensScalar U_airy (fun p : Fin 4 → ℝ ↦ -((p 3 + p 0) / p 2))
    ((((contDiffOn_coord U_airy 3).add (contDiffOn_coord U_airy 0)).div
      (contDiffOn_coord U_airy 2) fun _ hp ↦ hp).neg) • du1U + du2U

/-- Pointwise evaluation of `omega1_airy` on a tangent vector `v`. -/
theorem omega1_airy_apply (p : U_airy) (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) p) :
    omega1_airy.1 p ![v] = -(p.1 2) * v 0 + v 1 := by
  simp only [omega1_airy, dxU, duU, SmoothForm.add_toRoughForm, Pi.add_apply,
    ContinuousAlternatingMap.add_apply, SmoothForm.smul_contMDiffMap_apply, smul_eq_mul,
    opensCoordForm_apply_vec]
  rfl

/-- Pointwise evaluation of `omega2_airy` on a tangent vector `v`. -/
theorem omega2_airy_apply (p : U_airy) (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) p) :
    omega2_airy.1 p ![v] = p.1 3 * v 0 - v 2 := by
  simp only [omega2_airy, dxU, du1U, Submodule.coe_sub, Pi.sub_apply,
    ContinuousAlternatingMap.sub_apply, SmoothForm.smul_contMDiffMap_apply, smul_eq_mul,
    opensCoordForm_apply_vec]
  rfl

/-- Pointwise evaluation of `omega3_airy` on a tangent vector `v`. -/
theorem omega3_airy_apply (p : U_airy) (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) p) :
    omega3_airy.1 p ![v] =
      ((p.1 3 + p.1 0) ^ 2 / p.1 2 + p.1 3 + p.1 0 + 1 - p.1 0 * p.1 2) * v 0 -
        ((p.1 3 + p.1 0) / p.1 2) * v 2 + v 3 := by
  simp only [omega3_airy, dxU, du1U, du2U, SmoothForm.add_toRoughForm, Pi.add_apply,
    ContinuousAlternatingMap.add_apply, SmoothForm.smul_contMDiffMap_apply, smul_eq_mul,
    opensCoordForm_apply_vec, opensScalar_apply]
  ring

/-- Annihilation $A \lrcorner \omega_1 = 0$ on $U_{\mathrm{airy}}$. -/
theorem contractOneForm_A_omega1_airy (p : U_airy) : contractOneForm A_airy omega1_airy p = 0 := by
  rw [contractOneForm_apply, omega1_airy_apply, A_airy_apply]; simp

/-- Annihilation $A \lrcorner \omega_2 = 0$ on $U_{\mathrm{airy}}$. -/
theorem contractOneForm_A_omega2_airy (p : U_airy) : contractOneForm A_airy omega2_airy p = 0 := by
  rw [contractOneForm_apply, omega2_airy_apply, A_airy_apply]; simp

/-- Annihilation $A \lrcorner \omega_3 = 0$ on $U_{\mathrm{airy}}$. -/
theorem contractOneForm_A_omega3_airy (p : U_airy) : contractOneForm A_airy omega3_airy p = 0 := by
  rw [contractOneForm_apply, omega3_airy_apply]; have hp2 : p.1 2 ≠ 0 := p.2
  have ha0 : (A_airy p : Fin 4 → ℝ) 0 = 1 := rfl
  have ha2 : (A_airy p : Fin 4 → ℝ) 2 = p.1 3 := rfl
  have ha3 : (A_airy p : Fin 4 → ℝ) 3 =
      (p.1 2 * (p.1 0 * p.1 2 - p.1 0 - 1) - p.1 3 * (p.1 2 + p.1 0) - (p.1 0) ^ 2) / p.1 2 := rfl
  rw [ha0, ha2, ha3]; field_simp [hp2]; ring

/-- Duality pairings $X_1 \lrcorner \omega_1 = 1$, $X_2 \lrcorner \omega_2 = -1$,
$X_3 \lrcorner \omega_3 = 1$, and zero off-diagonals on $U_{\mathrm{airy}}$. -/
theorem contractOneForm_X_omega_airy (p : U_airy) :
    contractOneForm X1_airy omega1_airy p = 1 ∧ contractOneForm X1_airy omega2_airy p = 0 ∧
    contractOneForm X1_airy omega3_airy p = 0 ∧ contractOneForm X2_airy omega1_airy p = 0 ∧
    contractOneForm X2_airy omega2_airy p = -1 ∧ contractOneForm X2_airy omega3_airy p = 0 ∧
    contractOneForm X3_airy omega1_airy p = 0 ∧ contractOneForm X3_airy omega2_airy p = 0 ∧
    contractOneForm X3_airy omega3_airy p = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [contractOneForm_apply, omega1_airy_apply, omega2_airy_apply, omega3_airy_apply]
  · change -(p.1 2) * 0 + 1 = 1; ring
  · change p.1 3 * 0 - 0 = 0; ring
  · change ((p.1 3 + p.1 0) ^ 2 / p.1 2 + p.1 3 + p.1 0 + 1 - p.1 0 * p.1 2) * 0 -
      ((p.1 3 + p.1 0) / p.1 2) * 0 + 0 = 0; ring
  · change -(p.1 2) * 0 + 0 = 0; ring
  · change p.1 3 * 0 - 1 = -1; ring
  · change ((p.1 3 + p.1 0) ^ 2 / p.1 2 + p.1 3 + p.1 0 + 1 - p.1 0 * p.1 2) * 0 -
      ((p.1 3 + p.1 0) / p.1 2) * 1 + ((p.1 3 + p.1 0) / p.1 2) = 0; ring
  · change -(p.1 2) * 0 + 0 = 0; ring
  · change p.1 3 * 0 - 0 = 0; ring
  · change ((p.1 3 + p.1 0) ^ 2 / p.1 2 + p.1 3 + p.1 0 + 1 - p.1 0 * p.1 2) * 0 -
      ((p.1 3 + p.1 0) / p.1 2) * 0 + 1 = 1; ring

private theorem mextDeriv_omega1_airy_apply (p : U_airy) (v w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) p) :
    mextDeriv omega1_airy.1 p ![v, w] = -(v 2 * w 0 - w 2 * v 0) := by
  rw [mextDeriv_oneForm_opens_apply,
    show (fun y : U_airy ↦ omega1_airy.1 y ![w]) = fun y : U_airy ↦ (-y.1 2 * w 0 + w 1) from
      funext fun y ↦ omega1_airy_apply y w,
    show (fun y : U_airy ↦ omega1_airy.1 y ![v]) = fun y : U_airy ↦ (-y.1 2 * v 0 + v 1) from
      funext fun y ↦ omega1_airy_apply y v]
  let v₀ : Fin 4 → ℝ := v; let w₀ : Fin 4 → ℝ := w
  let fw : (Fin 4 → ℝ) → ℝ := fun q ↦ -q 2 * w₀ 0 + w₀ 1
  let fv : (Fin 4 → ℝ) → ℝ := fun q ↦ -q 2 * v₀ 0 + v₀ 1
  have hdw : DifferentiableAt ℝ fw p.1 := by fun_prop
  have hdv : DifferentiableAt ℝ fv p.1 := by fun_prop
  change mvfderiv 𝓘(ℝ, Fin 4 → ℝ) (fun y : U_airy ↦ fw y.1) p v -
    mvfderiv 𝓘(ℝ, Fin 4 → ℝ) (fun y : U_airy ↦ fv y.1) p w = _
  have hw_deriv : HasDerivAt (fun t : ℝ ↦ fw (p.1 + t • v₀)) (-v₀ 2 * w₀ 0) 0 := by
    refine (((hasDerivAt_coord_line p.1 v₀ 2).neg.mul_const (w₀ 0)).add_const (w₀ 1)).congr_deriv ?_
    ring
  have hv_deriv : HasDerivAt (fun t : ℝ ↦ fv (p.1 + t • w₀)) (-w₀ 2 * v₀ 0) 0 := by
    refine (((hasDerivAt_coord_line p.1 w₀ 2).neg.mul_const (v₀ 0)).add_const (v₀ 1)).congr_deriv ?_
    ring
  rw [airy_mvfderiv_opens_apply_of_hasDerivAt U_airy hdw v₀ (-v₀ 2 * w₀ 0) hw_deriv,
    airy_mvfderiv_opens_apply_of_hasDerivAt U_airy hdv w₀ (-w₀ 2 * v₀ 0) hv_deriv]; ring

/-- Exterior derivative of `omega2_airy` evaluated on `![v, w]`. -/
theorem mextDeriv_omega2_airy_apply (p : U_airy) (v w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) p) :
    mextDeriv omega2_airy.1 p ![v, w] = v 3 * w 0 - w 3 * v 0 := by
  rw [mextDeriv_oneForm_opens_apply,
    show (fun y : U_airy ↦ omega2_airy.1 y ![w]) = fun y : U_airy ↦ (y.1 3 * w 0 - w 2) from
      funext fun y ↦ omega2_airy_apply y w,
    show (fun y : U_airy ↦ omega2_airy.1 y ![v]) = fun y : U_airy ↦ (y.1 3 * v 0 - v 2) from
      funext fun y ↦ omega2_airy_apply y v]
  let fw : (Fin 4 → ℝ) → ℝ := fun q ↦ q 3 * w 0 - w 2
  let fv : (Fin 4 → ℝ) → ℝ := fun q ↦ q 3 * v 0 - v 2
  have hdw : DifferentiableAt ℝ fw p.1 := by fun_prop
  have hdv : DifferentiableAt ℝ fv p.1 := by fun_prop
  change mvfderiv 𝓘(ℝ, Fin 4 → ℝ) (fun y : U_airy ↦ fw y.1) p v -
    mvfderiv 𝓘(ℝ, Fin 4 → ℝ) (fun y : U_airy ↦ fv y.1) p w = _
  rw [airy_mvfderiv_opens_apply_of_hasDerivAt U_airy hdw v (v 3 * w 0)
      (((hasDerivAt_coord_line p.1 v 3).mul_const (w 0)).sub_const (w 2)),
    airy_mvfderiv_opens_apply_of_hasDerivAt U_airy hdv w (w 3 * v 0)
      (((hasDerivAt_coord_line p.1 w 3).mul_const (v 0)).sub_const (v 2))]

private theorem mextDeriv_omega3_airy_apply (p : U_airy) (v w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) p) :
    mextDeriv omega3_airy.1 p ![v, w] =
      (-(((p.1 3 + p.1 0) / p.1 2) ^ 2 + p.1 0) + (p.1 2)⁻¹) * (v 2 * w 0 - w 2 * v 0) +
        (2 * ((p.1 3 + p.1 0) / p.1 2) + 1) * (v 3 * w 0 - w 3 * v 0) -
        (p.1 2)⁻¹ * (v 3 * w 2 - w 3 * v 2) := by
  rw [mextDeriv_oneForm_opens_apply]
  let g (u q : Fin 4 → ℝ) : ℝ :=
    ((q 3 + q 0) ^ 2 / q 2 + q 3 + q 0 + 1 - q 0 * q 2) * u 0 - ((q 3 + q 0) / q 2) * u 2 + u 3
  have hg_diff (u : Fin 4 → ℝ) : DifferentiableAt ℝ (g u) p.1 := by
    have hc0 := contDiffOn_coord U_airy 0; have hc2 := contDiffOn_coord U_airy 2
    have hc3 := contDiffOn_coord U_airy 3
    have hcd : ContDiffOn ℝ ∞ (g u) U_airy :=
      ((((((((hc3.add hc0).pow 2).div hc2 fun _ hp ↦ hp).add hc3).add hc0).add
        contDiffOn_const).sub (hc0.mul hc2)).mul contDiffOn_const).sub
        (((hc3.add hc0).div hc2 fun _ hp ↦ hp).mul contDiffOn_const) |>.add contDiffOn_const
    exact (hcd.differentiableOn (by simp) p.1 p.2).differentiableAt (U_airy.isOpen.mem_nhds p.2)
  have hg_deriv (u dir : Fin 4 → ℝ) :
      HasDerivAt (fun t : ℝ ↦ g u (p.1 + t • dir))
        ((((2 * (p.1 3 + p.1 0) * (dir 3 + dir 0)) * p.1 2 - (p.1 3 + p.1 0) ^ 2 * dir 2) /
            (p.1 2) ^ 2 + dir 3 + dir 0 - (dir 0 * p.1 2 + p.1 0 * dir 2)) * u 0 -
          (((dir 3 + dir 0) * p.1 2 - (p.1 3 + p.1 0) * dir 2) / (p.1 2) ^ 2) * u 2) 0 := by
    dsimp [g]
    have hc0 := hasDerivAt_coord_line p.1 dir 0; have hc2 := hasDerivAt_coord_line p.1 dir 2
    have hc3 := hasDerivAt_coord_line p.1 dir 3; have hp2 : p.1 2 ≠ 0 := p.2
    have hsum : HasDerivAt (fun t : ℝ ↦ (p.1 + t • dir) 3 + (p.1 + t • dir) 0)
        (dir 3 + dir 0) 0 := hc3.fun_add hc0
    have hsq : HasDerivAt (fun t : ℝ ↦ ((p.1 + t • dir) 3 + (p.1 + t • dir) 0) ^ 2)
        (2 * (p.1 3 + p.1 0) * (dir 3 + dir 0)) 0 := by
      refine (hsum.pow 2).congr_deriv ?_
      simp only [zero_smul, Pi.add_apply, Pi.zero_apply]; ring
    have hc20 : (p.1 + (0 : ℝ) • dir) 2 ≠ 0 := by simpa using hp2
    have hq1 := hsq.fun_div hc2 hc20
    have hq2 := hsum.fun_div hc2 hc20
    refine ((((((hq1.fun_add hc3).fun_add hc0).add_const 1).fun_sub
      (hc0.fun_mul hc2)).mul_const (u 0)).fun_sub (hq2.mul_const (u 2))).add_const (u 3)
      |>.congr_deriv ?_
    simp only [zero_smul, Pi.add_apply, Pi.zero_apply, add_zero]
  rw [show (fun y : U_airy ↦ omega3_airy.1 y ![w]) = fun y : U_airy ↦ g w y.1 from
      funext fun y ↦ omega3_airy_apply y w,
    show (fun y : U_airy ↦ omega3_airy.1 y ![v]) = fun y : U_airy ↦ g v y.1 from
      funext fun y ↦ omega3_airy_apply y v,
    airy_mvfderiv_opens_apply_of_hasDerivAt U_airy (hg_diff w) v _ (hg_deriv w v),
    airy_mvfderiv_opens_apply_of_hasDerivAt U_airy (hg_diff v) w _ (hg_deriv v w)]
  have hp2 : p.1 2 ≠ 0 := p.2; field_simp [hp2]; ring

private theorem v3_eq_of_omega3_zero (p : U_airy) (v : Fin 4 → ℝ)
    (h2 : ((p.1 3 + p.1 0) ^ 2 / p.1 2 + p.1 3 + p.1 0 + 1 - p.1 0 * p.1 2) * v 0 -
      ((p.1 3 + p.1 0) / p.1 2) * v 2 + v 3 = 0) :
    v 3 = v 0 * ((p.1 2 * (p.1 0 * p.1 2 - p.1 0 - 1) - p.1 3 * (p.1 2 + p.1 0) -
        (p.1 0) ^ 2) / p.1 2) + (v 2 - v 0 * p.1 3) * ((p.1 3 + p.1 0) / p.1 2) := by
  have hp2 : p.1 2 ≠ 0 := p.2
  exact mul_left_cancel₀ hp2 (by field_simp [hp2] at h2 ⊢; linarith)

private theorem wedge_zero_oneForm {n : ℕ} (U : TopologicalSpace.Opens (Fin n → ℝ))
    (α : SmoothForm 𝓘(ℝ, Fin n → ℝ) U ℝ 1) (p : U) :
    RoughForm.wedge (0 : SmoothForm 𝓘(ℝ, Fin n → ℝ) U ℝ 1).1 α.1 p = 0 := by
  ext vw; rw [show vw = ![vw 0, vw 1] by ext i; fin_cases i <;> rfl,
    RoughForm.wedge_apply_one_one]
  have hz0 : ((0 : SmoothForm 𝓘(ℝ, Fin n → ℝ) U ℝ 1).1 p) ![vw 0] = 0 := rfl
  have hz1 : ((0 : SmoothForm 𝓘(ℝ, Fin n → ℝ) U ℝ 1).1 p) ![vw 1] = 0 := rfl
  rw [hz0, hz1]; simp

private theorem areZRelated_airy_char0 (p : U_airy) :
    characteristicDistribution
      (tailForms ![omega1_airy, omega2_airy, omega3_airy] (0 : Fin 3).castSucc) p =
    spanDistribution
      (partialFrame (fun _ : Fin 1 ↦ A_airy) ![X1_airy, X2_airy, X3_airy]
        (0 : Fin 3).castSucc) p := by
  apply le_antisymm
  · intro v hv; rw [mem_characteristicDistribution_iff] at hv; let v₀ : Fin 4 → ℝ := v
    have h0 := hv ⟨0, by decide⟩; have h1 := hv ⟨1, by decide⟩; have h2 := hv ⟨2, by decide⟩
    rw [airy_tailForms_apply_def] at h0 h1 h2
    change omega1_airy.1 p ![v] = 0 at h0; change omega2_airy.1 p ![v] = 0 at h1
    change omega3_airy.1 p ![v] = 0 at h2
    rw [omega1_airy_apply] at h0; rw [omega2_airy_apply] at h1; rw [omega3_airy_apply] at h2
    have hv_eq : v = v₀ 0 •
        partialFrame (fun _ : Fin 1 ↦ A_airy) ![X1_airy, X2_airy, X3_airy]
          (0 : Fin 3).castSucc 0 p := by
      funext j; fin_cases j
      · change v₀ 0 = v₀ 0 * 1; ring
      · change v₀ 1 = v₀ 0 * p.1 2; linarith
      · change v₀ 2 = v₀ 0 * p.1 3; linarith
      · change v₀ 3 = v₀ 0 * ((p.1 2 * (p.1 0 * p.1 2 - p.1 0 - 1) -
          p.1 3 * (p.1 2 + p.1 0) - (p.1 0) ^ 2) / p.1 2)
        rw [v3_eq_of_omega3_zero p v₀ h2, show v₀ 2 - v₀ 0 * p.1 3 = 0 by linarith]; ring
    rw [hv_eq]; exact Submodule.smul_mem _ _ (generator_mem_spanDistribution _ 0 p)
  · refine spanDistribution_le_characteristicDistribution _ _ (fun j ↦ ?_) p
    rw [mem_annihilatorForms_iff]; intro a q; rw [airy_tailForms_apply_def]
    fin_cases j <;> fin_cases a <;>
      dsimp [Fin.castSucc, Fin.val_castAdd, Fin.val_zero, Fin.val_one, Fin.val_two,
        zero_add, add_zero, airy_partialFrame_apply_def, Fin.append, Fin.addCases]
    · change (omega1_airy.1 q) ![A_airy q] = 0
      rw [← contractOneForm_apply]; exact contractOneForm_A_omega1_airy q
    · change (omega2_airy.1 q) ![A_airy q] = 0
      rw [← contractOneForm_apply]; exact contractOneForm_A_omega2_airy q
    · change (omega3_airy.1 q) ![A_airy q] = 0
      rw [← contractOneForm_apply]; exact contractOneForm_A_omega3_airy q

private theorem areZRelated_airy_char1 (p : U_airy) :
    characteristicDistribution
      (tailForms ![omega1_airy, omega2_airy, omega3_airy] (1 : Fin 3).castSucc) p =
    spanDistribution
      (partialFrame (fun _ : Fin 1 ↦ A_airy) ![X1_airy, X2_airy, X3_airy]
        (1 : Fin 3).castSucc) p := by
  apply le_antisymm
  · intro v hv; rw [mem_characteristicDistribution_iff] at hv; let v₀ : Fin 4 → ℝ := v
    have h1 := hv ⟨0, by decide⟩; have h2 := hv ⟨1, by decide⟩
    rw [airy_tailForms_apply_def] at h1 h2
    change omega2_airy.1 p ![v] = 0 at h1; change omega3_airy.1 p ![v] = 0 at h2
    rw [omega2_airy_apply] at h1; rw [omega3_airy_apply] at h2
    have hv_eq : v = v₀ 0 •
        partialFrame (fun _ : Fin 1 ↦ A_airy) ![X1_airy, X2_airy, X3_airy]
          (1 : Fin 3).castSucc 0 p +
      (v₀ 1 - v₀ 0 * p.1 2) •
        partialFrame (fun _ : Fin 1 ↦ A_airy) ![X1_airy, X2_airy, X3_airy]
          (1 : Fin 3).castSucc 1 p := by
      funext j; fin_cases j
      · change v₀ 0 = v₀ 0 * 1 + (v₀ 1 - v₀ 0 * p.1 2) * 0; ring
      · change v₀ 1 = v₀ 0 * p.1 2 + (v₀ 1 - v₀ 0 * p.1 2) * 1; ring
      · change v₀ 2 = v₀ 0 * p.1 3 + (v₀ 1 - v₀ 0 * p.1 2) * 0; linarith
      · change v₀ 3 = v₀ 0 * ((p.1 2 * (p.1 0 * p.1 2 - p.1 0 - 1) -
          p.1 3 * (p.1 2 + p.1 0) - (p.1 0) ^ 2) / p.1 2) +
          (v₀ 1 - v₀ 0 * p.1 2) * 0
        rw [v3_eq_of_omega3_zero p v₀ h2, show v₀ 2 - v₀ 0 * p.1 3 = 0 by linarith]; ring
    rw [hv_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (generator_mem_spanDistribution _ 0 p))
      (Submodule.smul_mem _ _ (generator_mem_spanDistribution _ 1 p))
  · refine spanDistribution_le_characteristicDistribution _ _ (fun j ↦ ?_) p
    rw [mem_annihilatorForms_iff]; intro a q; rw [airy_tailForms_apply_def]
    fin_cases j <;> fin_cases a <;>
      dsimp [Fin.castSucc, Fin.val_castAdd, Fin.val_zero, Fin.val_one, Fin.val_two,
        zero_add, add_zero, airy_partialFrame_apply_def, Fin.append, Fin.addCases]
    · change (omega2_airy.1 q) ![A_airy q] = 0
      rw [← contractOneForm_apply]; exact contractOneForm_A_omega2_airy q
    · change (omega2_airy.1 q) ![X1_airy q] = 0
      rw [← contractOneForm_apply]; exact (contractOneForm_X_omega_airy q).2.1
    · change (omega3_airy.1 q) ![A_airy q] = 0
      rw [← contractOneForm_apply]; exact contractOneForm_A_omega3_airy q
    · change (omega3_airy.1 q) ![X1_airy q] = 0
      rw [← contractOneForm_apply]; exact (contractOneForm_X_omega_airy q).2.2.1

private theorem areZRelated_airy_char2 (p : U_airy) :
    characteristicDistribution
      (tailForms ![omega1_airy, omega2_airy, omega3_airy] (2 : Fin 3).castSucc) p =
    spanDistribution
      (partialFrame (fun _ : Fin 1 ↦ A_airy) ![X1_airy, X2_airy, X3_airy]
        (2 : Fin 3).castSucc) p := by
  apply le_antisymm
  · intro v hv; rw [mem_characteristicDistribution_iff] at hv; let v₀ : Fin 4 → ℝ := v
    have h2 := hv ⟨0, by decide⟩; rw [airy_tailForms_apply_def] at h2
    change omega3_airy.1 p ![v] = 0 at h2; rw [omega3_airy_apply] at h2
    have hv_eq : v = v₀ 0 •
        partialFrame (fun _ : Fin 1 ↦ A_airy) ![X1_airy, X2_airy, X3_airy]
          (2 : Fin 3).castSucc 0 p +
      (v₀ 1 - v₀ 0 * p.1 2) •
        partialFrame (fun _ : Fin 1 ↦ A_airy) ![X1_airy, X2_airy, X3_airy]
          (2 : Fin 3).castSucc 1 p +
      (v₀ 2 - v₀ 0 * p.1 3) •
        partialFrame (fun _ : Fin 1 ↦ A_airy) ![X1_airy, X2_airy, X3_airy]
          (2 : Fin 3).castSucc 2 p := by
      funext j; fin_cases j
      · change v₀ 0 = v₀ 0 * 1 + (v₀ 1 - v₀ 0 * p.1 2) * 0 + (v₀ 2 - v₀ 0 * p.1 3) * 0; ring
      · change v₀ 1 = v₀ 0 * p.1 2 + (v₀ 1 - v₀ 0 * p.1 2) * 1 + (v₀ 2 - v₀ 0 * p.1 3) * 0; ring
      · change v₀ 2 = v₀ 0 * p.1 3 + (v₀ 1 - v₀ 0 * p.1 2) * 0 + (v₀ 2 - v₀ 0 * p.1 3) * 1; ring
      · change v₀ 3 = v₀ 0 * ((p.1 2 * (p.1 0 * p.1 2 - p.1 0 - 1) -
          p.1 3 * (p.1 2 + p.1 0) - (p.1 0) ^ 2) / p.1 2) +
          (v₀ 1 - v₀ 0 * p.1 2) * 0 +
          (v₀ 2 - v₀ 0 * p.1 3) * ((p.1 3 + p.1 0) / p.1 2)
        rw [v3_eq_of_omega3_zero p v₀ h2]; ring
    rw [hv_eq]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (generator_mem_spanDistribution _ 0 p))
      (Submodule.smul_mem _ _ (generator_mem_spanDistribution _ 1 p)))
      (Submodule.smul_mem _ _ (generator_mem_spanDistribution _ 2 p))
  · refine spanDistribution_le_characteristicDistribution _ _ (fun j ↦ ?_) p
    rw [mem_annihilatorForms_iff]; intro a q; rw [airy_tailForms_apply_def]
    fin_cases j; fin_cases a <;>
      dsimp [Fin.castSucc, Fin.val_castAdd, Fin.val_zero, Fin.val_one, Fin.val_two,
        zero_add, add_zero, airy_partialFrame_apply_def, Fin.append, Fin.addCases]
    · change (omega3_airy.1 q) ![A_airy q] = 0
      rw [← contractOneForm_apply]; exact contractOneForm_A_omega3_airy q
    · change (omega3_airy.1 q) ![X1_airy q] = 0
      rw [← contractOneForm_apply]; exact (contractOneForm_X_omega_airy q).2.2.1
    · change (omega3_airy.1 q) ![X2_airy q] = 0
      rw [← contractOneForm_apply]; exact (contractOneForm_X_omega_airy q).2.2.2.2.2.1

private def coeff2_airy : C^∞⟮𝓘(ℝ, Fin 4 → ℝ), U_airy; ℝ⟯ :=
  opensScalar U_airy (fun q : Fin 4 → ℝ ↦ (q 3 + q 0) / q 2)
    (((contDiffOn_coord U_airy 3).add (contDiffOn_coord U_airy 0)).div
      (contDiffOn_coord U_airy 2) fun _ hp ↦ hp)

private def a3_airy : C^∞⟮𝓘(ℝ, Fin 4 → ℝ), U_airy; ℝ⟯ :=
  opensScalar U_airy (fun q : Fin 4 → ℝ ↦ -(2 * ((q 3 + q 0) / q 2) + 1))
    ((((contDiffOn_const.mul (((contDiffOn_coord U_airy 3).add (contDiffOn_coord U_airy 0)).div
      (contDiffOn_coord U_airy 2) fun _ hp ↦ hp)).add contDiffOn_const)).neg)

private def b3_airy : C^∞⟮𝓘(ℝ, Fin 4 → ℝ), U_airy; ℝ⟯ :=
  opensScalar U_airy (fun q : Fin 4 → ℝ ↦ (q 2)⁻¹) ((contDiffOn_coord U_airy 2).inv fun _ hp ↦ hp)

private theorem mextDeriv_omega2_airy_ideal (p : U_airy) :
    mextDeriv omega2_airy.1 p =
      RoughForm.wedge (coeff2_airy • dxU).1 omega2_airy.1 p +
        RoughForm.wedge (-dxU).1 omega3_airy.1 p := by
  ext u; rw [show u = ![u 0, u 1] by ext j; fin_cases j <;> rfl]
  change mextDeriv omega2_airy.1 p ![u 0, u 1] =
    RoughForm.wedge (coeff2_airy • dxU).1 omega2_airy.1 p ![u 0, u 1] +
      RoughForm.wedge (-dxU).1 omega3_airy.1 p ![u 0, u 1]
  rw [mextDeriv_omega2_airy_apply, RoughForm.wedge_apply_one_one, RoughForm.wedge_apply_one_one]
  simp only [SmoothForm.smul_contMDiffMap_apply, SmoothForm.neg_toRoughForm, Pi.neg_apply,
    ContinuousAlternatingMap.neg_apply, smul_eq_mul, dxU, opensCoordForm_apply_vec,
    omega2_airy_apply, omega3_airy_apply]
  simp only [coeff2_airy, opensScalar_apply]; ring

private theorem mextDeriv_omega3_airy_ideal (p : U_airy) :
    mextDeriv omega3_airy.1 p =
      RoughForm.wedge (a3_airy • dxU + b3_airy • du1U).1 omega3_airy.1 p := by
  ext u; rw [show u = ![u 0, u 1] by ext j; fin_cases j <;> rfl]
  change mextDeriv omega3_airy.1 p ![u 0, u 1] =
    RoughForm.wedge (a3_airy • dxU + b3_airy • du1U).1 omega3_airy.1 p ![u 0, u 1]
  rw [mextDeriv_omega3_airy_apply, RoughForm.wedge_apply_one_one]
  simp only [SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    SmoothForm.smul_contMDiffMap_apply, smul_eq_mul, dxU, du1U, opensCoordForm_apply_vec,
    omega3_airy_apply, a3_airy, b3_airy, opensScalar_apply]
  have hp2 : p.1 2 ≠ 0 := p.2; field_simp [hp2]; ring

private theorem areZRelated_airy_ideal0 (i : Fin 3) :
    ∃ theta : Fin 3 → SmoothForm 𝓘(ℝ, Fin 4 → ℝ) U_airy ℝ 1,
      ∀ p : U_airy,
        mextDeriv (tailForms ![omega1_airy, omega2_airy, omega3_airy] (0 : Fin 3).castSucc i).1 p =
          ∑ j : Fin 3, RoughForm.wedge (theta j).1
            (tailForms ![omega1_airy, omega2_airy, omega3_airy] (0 : Fin 3).castSucc j).1 p := by
  fin_cases i
  · refine ⟨![0, -dxU, 0], fun p ↦ ?_⟩
    change mextDeriv omega1_airy.1 p =
      ∑ j : Fin 3, RoughForm.wedge (![0, -dxU, 0] j).1
        (![omega1_airy, omega2_airy, omega3_airy] j).1 p
    rw [Fin.sum_univ_three]
    ext u; rw [show u = ![u 0, u 1] by ext j; fin_cases j <;> rfl]
    change mextDeriv omega1_airy.1 p ![u 0, u 1] = _
    rw [mextDeriv_omega1_airy_apply]
    change -(u 0 2 * u 1 0 - u 1 2 * u 0 0) =
      (RoughForm.wedge (0 : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) U_airy ℝ 1).1 omega1_airy.1 p +
        RoughForm.wedge (-dxU).1 omega2_airy.1 p +
        RoughForm.wedge (0 : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) U_airy ℝ 1).1 omega3_airy.1 p)
        ![u 0, u 1]
    rw [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.add_apply,
      RoughForm.wedge_apply_one_one, RoughForm.wedge_apply_one_one,
      RoughForm.wedge_apply_one_one]
    simp only [SmoothForm.neg_toRoughForm, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
      dxU, opensCoordForm_apply_vec, omega2_airy_apply]
    have hz0 : ((0 : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) U_airy ℝ 1).1 p) ![u 0] = 0 := rfl
    have hz1 : ((0 : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) U_airy ℝ 1).1 p) ![u 1] = 0 := rfl
    rw [hz0, hz1]; ring
  · refine ⟨![0, coeff2_airy • dxU, -dxU], fun p ↦ ?_⟩
    change mextDeriv omega2_airy.1 p =
      ∑ j : Fin 3, RoughForm.wedge (![0, coeff2_airy • dxU, -dxU] j).1
        (![omega1_airy, omega2_airy, omega3_airy] j).1 p
    rw [Fin.sum_univ_three, mextDeriv_omega2_airy_ideal p]
    change RoughForm.wedge (coeff2_airy • dxU).1 omega2_airy.1 p +
        RoughForm.wedge (-dxU).1 omega3_airy.1 p =
      RoughForm.wedge (0 : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) U_airy ℝ 1).1 omega1_airy.1 p +
        RoughForm.wedge (coeff2_airy • dxU).1 omega2_airy.1 p +
        RoughForm.wedge (-dxU).1 omega3_airy.1 p
    rw [wedge_zero_oneForm U_airy omega1_airy p, zero_add]
  · refine ⟨![0, 0, a3_airy • dxU + b3_airy • du1U], fun p ↦ ?_⟩
    change mextDeriv omega3_airy.1 p =
      ∑ j : Fin 3, RoughForm.wedge (![0, 0, a3_airy • dxU + b3_airy • du1U] j).1
        (![omega1_airy, omega2_airy, omega3_airy] j).1 p
    rw [Fin.sum_univ_three, mextDeriv_omega3_airy_ideal p]
    change RoughForm.wedge (a3_airy • dxU + b3_airy • du1U).1 omega3_airy.1 p =
      RoughForm.wedge (0 : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) U_airy ℝ 1).1 omega1_airy.1 p +
        RoughForm.wedge (0 : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) U_airy ℝ 1).1 omega2_airy.1 p +
        RoughForm.wedge (a3_airy • dxU + b3_airy • du1U).1 omega3_airy.1 p
    rw [wedge_zero_oneForm U_airy omega1_airy p, wedge_zero_oneForm U_airy omega2_airy p,
      zero_add, zero_add]

private theorem areZRelated_airy_ideal1 (i : Fin 2) :
    ∃ theta : Fin 2 → SmoothForm 𝓘(ℝ, Fin 4 → ℝ) U_airy ℝ 1,
      ∀ p : U_airy,
        mextDeriv (tailForms ![omega1_airy, omega2_airy, omega3_airy] (1 : Fin 3).castSucc i).1 p =
          ∑ j : Fin 2, RoughForm.wedge (theta j).1
            (tailForms ![omega1_airy, omega2_airy, omega3_airy] (1 : Fin 3).castSucc j).1 p := by
  fin_cases i
  · refine ⟨![coeff2_airy • dxU, -dxU], fun p ↦ ?_⟩
    change mextDeriv omega2_airy.1 p =
      ∑ j : Fin 2, RoughForm.wedge (![coeff2_airy • dxU, -dxU] j).1
        (![omega2_airy, omega3_airy] j).1 p
    rw [Fin.sum_univ_two, mextDeriv_omega2_airy_ideal p]; rfl
  · refine ⟨![0, a3_airy • dxU + b3_airy • du1U], fun p ↦ ?_⟩
    change mextDeriv omega3_airy.1 p =
      ∑ j : Fin 2, RoughForm.wedge (![0, a3_airy • dxU + b3_airy • du1U] j).1
        (![omega2_airy, omega3_airy] j).1 p
    rw [Fin.sum_univ_two, mextDeriv_omega3_airy_ideal p]
    change RoughForm.wedge (a3_airy • dxU + b3_airy • du1U).1 omega3_airy.1 p =
      RoughForm.wedge (0 : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) U_airy ℝ 1).1 omega2_airy.1 p +
        RoughForm.wedge (a3_airy • dxU + b3_airy • du1U).1 omega3_airy.1 p
    rw [wedge_zero_oneForm U_airy omega2_airy p, zero_add]

private theorem areZRelated_airy_ideal2 (i : Fin 1) :
    ∃ theta : Fin 1 → SmoothForm 𝓘(ℝ, Fin 4 → ℝ) U_airy ℝ 1,
      ∀ p : U_airy,
        mextDeriv (tailForms ![omega1_airy, omega2_airy, omega3_airy] (2 : Fin 3).castSucc i).1 p =
          ∑ j : Fin 1, RoughForm.wedge (theta j).1
            (tailForms ![omega1_airy, omega2_airy, omega3_airy] (2 : Fin 3).castSucc j).1 p := by
  fin_cases i
  refine ⟨![a3_airy • dxU + b3_airy • du1U], fun p ↦ ?_⟩
  change mextDeriv omega3_airy.1 p =
    ∑ j : Fin 1, RoughForm.wedge (![a3_airy • dxU + b3_airy • du1U] j).1 (![omega3_airy] j).1 p
  rw [Fin.sum_univ_one, mextDeriv_omega3_airy_ideal p]; rfl

/-- The tuples $\langle X_1, X_2, X_3 \rangle$ and
$\langle \omega_1, \omega_2, \omega_3 \rangle$ are $\mathcal{Z}$-related
$\mathcal{C}^{\infty}$-structures for $\mathcal{Z} = \mathcal{S}(\{A\})$ on $U_{\mathrm{airy}}$. -/
theorem areZRelated_airy :
    AreZRelated (fun _ : Fin 1 ↦ A_airy) ![X1_airy, X2_airy, X3_airy]
      ![omega1_airy, omega2_airy, omega3_airy] := by
  have hchar : ∀ k : Fin 3, ∀ p : U_airy,
      characteristicDistribution (tailForms ![omega1_airy, omega2_airy, omega3_airy] k.castSucc) p =
      spanDistribution
        (partialFrame (fun _ : Fin 1 ↦ A_airy) ![X1_airy, X2_airy, X3_airy] k.castSucc) p := by
    intro k p; fin_cases k <;> [exact areZRelated_airy_char0 p;
      exact areZRelated_airy_char1 p; exact areZRelated_airy_char2 p]
  refine ⟨isCInfStructure_airy, ⟨fun p ↦ ?_, fun p ↦ ?_, fun k i ↦ ?_⟩, hchar⟩
  · rw [Fintype.linearIndependent_iff]; intro c hc
    obtain ⟨h11, h12, h13, h21, h22, h23, h31, h32, h33⟩ := contractOneForm_X_omega_airy p
    rw [contractOneForm_apply] at h11 h12 h13 h21 h22 h23 h31 h32 h33
    have hc1 := congrArg (fun φ ↦ φ ![X1_airy p]) hc
    have hc2 := congrArg (fun φ ↦ φ ![X2_airy p]) hc
    have hc3 := congrArg (fun φ ↦ φ ![X3_airy p]) hc
    simp only [Fin.sum_univ_three, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hc1 hc2 hc3
    have hzero1 : (0 : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) p [⋀^Fin 1]→L[ℝ] ℝ) ![X1_airy p] = 0 := rfl
    have hzero2 : (0 : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) p [⋀^Fin 1]→L[ℝ] ℝ) ![X2_airy p] = 0 := rfl
    have hzero3 : (0 : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) p [⋀^Fin 1]→L[ℝ] ℝ) ![X3_airy p] = 0 := rfl
    have hw1 : (![omega1_airy, omega2_airy, omega3_airy] : Fin 3 → _) 0 = omega1_airy := rfl
    have hw2 : (![omega1_airy, omega2_airy, omega3_airy] : Fin 3 → _) 1 = omega2_airy := rfl
    have hw3 : (![omega1_airy, omega2_airy, omega3_airy] : Fin 3 → _) 2 = omega3_airy := rfl
    change c 0 * ((![omega1_airy, omega2_airy, omega3_airy] 0).1 p ![X1_airy p]) +
      c 1 * ((![omega1_airy, omega2_airy, omega3_airy] 1).1 p ![X1_airy p]) +
      c 2 * ((![omega1_airy, omega2_airy, omega3_airy] 2).1 p ![X1_airy p]) = _ at hc1
    change c 0 * ((![omega1_airy, omega2_airy, omega3_airy] 0).1 p ![X2_airy p]) +
      c 1 * ((![omega1_airy, omega2_airy, omega3_airy] 1).1 p ![X2_airy p]) +
      c 2 * ((![omega1_airy, omega2_airy, omega3_airy] 2).1 p ![X2_airy p]) = _ at hc2
    change c 0 * ((![omega1_airy, omega2_airy, omega3_airy] 0).1 p ![X3_airy p]) +
      c 1 * ((![omega1_airy, omega2_airy, omega3_airy] 1).1 p ![X3_airy p]) +
      c 2 * ((![omega1_airy, omega2_airy, omega3_airy] 2).1 p ![X3_airy p]) = _ at hc3
    rw [hw1, hw2, hw3, h11, h12, h13, hzero1] at hc1
    rw [hw1, hw2, hw3, h21, h22, h23, hzero2] at hc2
    rw [hw1, hw2, hw3, h31, h32, h33, hzero3] at hc3
    intro i; fin_cases i
    · change c 0 = 0; linarith
    · change c 1 = 0; linarith
    · change c 2 = 0; linarith
  · exact (hchar 0 p).trans (by congr 1; ext i; fin_cases i; rfl)
  · fin_cases k <;> [exact areZRelated_airy_ideal0 i;
      exact areZRelated_airy_ideal1 i; exact areZRelated_airy_ideal2 i]

/-! #### Stepwise Integration (`\label{I3_airy}`–`\label{solucion_ex3}`) -/

/-- Denominator $2 u_1 \phi_1'(x) - (2 u_2 + u_1 + 2 x)\phi_1(x)$ of `I3_airy`. -/
def airyDenom (p : Fin 4 → ℝ) : ℝ :=
  2 * p 2 * deriv phi1 (p 0) - (2 * p 3 + p 2 + 2 * p 0) * phi1 (p 0)

/-- Pointwise evaluation of `airyDenom`. -/
@[simp]
theorem airyDenom_apply (p : Fin 4 → ℝ) :
    airyDenom p = 2 * p 2 * deriv phi1 (p 0) - (2 * p 3 + p 2 + 2 * p 0) * phi1 (p 0) := rfl

/-- Numerator expression $2 u_1 \phi_2'(x) - (2 u_2 + u_1 + 2 x)\phi_2(x)$ in `I3_airy`. -/
def airyNum2 (p : Fin 4 → ℝ) : ℝ :=
  2 * p 2 * deriv phi2 (p 0) - (2 * p 3 + p 2 + 2 * p 0) * phi2 (p 0)

/-- Smoothness of the linear Airy expression $2 u_1 \varphi'(x) - (2 u_2 + u_1 + 2 x)\varphi(x)$ on
$\mathbb{R}^4$. -/
theorem contDiff_airyLinComb {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞
      (fun p : Fin 4 → ℝ ↦ 2 * p 2 * deriv φ (p 0) - (2 * p 3 + p 2 + 2 * p 0) * φ (p 0)) := by
  have hc0 := contDiff_coord (n := 4) 0; have hc2 := contDiff_coord (n := 4) 2
  have hc3 := contDiff_coord (n := 4) 3
  exact ((contDiff_const.mul hc2).mul ((contDiff_infty_iff_deriv.mp hφ).2.comp hc0)).sub
    ((((contDiff_const.mul hc3).add hc2).add (contDiff_const.mul hc0)).mul (hφ.comp hc0))

/-- Smoothness of `airyDenom` on $\mathbb{R}^4$. -/
theorem contDiff_airyDenom : ContDiff ℝ ∞ airyDenom := contDiff_airyLinComb contDiff_phi1

/-- Smoothness of `airyNum2` on $\mathbb{R}^4$. -/
theorem contDiff_airyNum2 : ContDiff ℝ ∞ airyNum2 := contDiff_airyLinComb contDiff_phi2

/-- Open non-vanishing domain $U_{\mathrm{solv}} = \{p \in \mathbb{R}^4 : u_1 \neq 0 \wedge
2 u_1 \phi_1'(x) - (2 u_2 + u_1 + 2 x)\phi_1(x) \neq 0\}$. -/
def U_solv : TopologicalSpace.Opens (Fin 4 → ℝ) where
  carrier := {p : Fin 4 → ℝ | p 2 ≠ 0 ∧ airyDenom p ≠ 0}
  is_open' := (isOpen_ne.preimage (continuous_apply 2)).inter
    (isOpen_ne.preimage contDiff_airyDenom.continuous)

/-- Explicit witness `(-1/4, 0, 1, 0) ∈ U_solv`, proving that `U_solv` is nonempty. -/
theorem mem_U_solv_example : (![-1 / 4, 0, 1, 0] : Fin 4 → ℝ) ∈ U_solv := by
  refine ⟨by norm_num, ?_⟩; unfold airyDenom
  have hx : (-1 / 4 : ℝ) + 1 / 4 = 0 := by norm_num
  have h1 : (0 : ℝ) < (3 : ℝ) ^ (-1 / 3 : ℝ) / Real.Gamma (1 / 3) :=
    div_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.Gamma_pos_of_pos (by norm_num))
  have h2 : (0 : ℝ) < (3 : ℝ) ^ (-2 / 3 : ℝ) / Real.Gamma (2 / 3) :=
    div_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.Gamma_pos_of_pos (by norm_num))
  have hp0 : (![-1 / 4, 0, 1, 0] : Fin 4 → ℝ) 0 = -1 / 4 := rfl
  have hp2 : (![-1 / 4, 0, 1, 0] : Fin 4 → ℝ) 2 = 1 := rfl
  have hp3 : (![-1 / 4, 0, 1, 0] : Fin 4 → ℝ) 3 = 0 := rfl
  rw [hp0, hp2, hp3, deriv_phi1, phi1_apply, hx, Real.deriv_airyAi_zero, Real.airyAi_zero]
  rw [neg_div]; linarith

/-- Inclusion $U_{\mathrm{solv}} \le U_{\mathrm{airy}}$. -/
theorem U_solv_le_U_airy : U_solv ≤ U_airy := fun _ hp ↦ hp.1

/-- Restriction of `A_airy` to `U_solv`. -/
def A_solv : SmoothVF 𝓘(ℝ, Fin 4 → ℝ) U_solv :=
  opensVF U_solv A_airy_raw (contDiffOn_A_airy_raw.mono U_solv_le_U_airy)

/-- Restriction of `X1_airy` to `U_solv`. -/
def X1_solv : SmoothVF 𝓘(ℝ, Fin 4 → ℝ) U_solv :=
  opensVF U_solv X1_airy_raw (contDiffOn_X1_airy_raw.mono U_solv_le_U_airy)

/-- Restriction of `X2_airy` to `U_solv`. -/
def X2_solv : SmoothVF 𝓘(ℝ, Fin 4 → ℝ) U_solv :=
  opensVF U_solv X2_airy_raw (contDiffOn_X2_airy_raw.mono U_solv_le_U_airy)

/-- Restriction of `X3_airy` to `U_solv`. -/
def X3_solv : SmoothVF 𝓘(ℝ, Fin 4 → ℝ) U_solv :=
  opensVF U_solv X3_airy_raw (contDiffOn_X3_airy_raw.mono U_solv_le_U_airy)

/-- Restriction of `omega1_airy` to `U_solv`. -/
def omega1_solv : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) U_solv ℝ 1 :=
  SmoothForm.mpullback (TopologicalSpace.Opens.inclusion U_solv_le_U_airy)
    (contMDiff_inclusion U_solv_le_U_airy) omega1_airy

/-- Restriction of `omega2_airy` to `U_solv`. -/
def omega2_solv : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) U_solv ℝ 1 :=
  SmoothForm.mpullback (TopologicalSpace.Opens.inclusion U_solv_le_U_airy)
    (contMDiff_inclusion U_solv_le_U_airy) omega2_airy

/-- Definitional unfolding lemma for `omega2_solv`. -/
theorem omega2_solv_def :
    omega2_solv =
      SmoothForm.mpullback (TopologicalSpace.Opens.inclusion U_solv_le_U_airy)
        (contMDiff_inclusion U_solv_le_U_airy) omega2_airy := rfl

/-- Restriction of `omega3_airy` to `U_solv`. -/
def omega3_solv : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) U_solv ℝ 1 :=
  SmoothForm.mpullback (TopologicalSpace.Opens.inclusion U_solv_le_U_airy)
    (contMDiff_inclusion U_solv_le_U_airy) omega3_airy

/-- Pullback of a 1-form along an open-set inclusion `U₁ ≤ U₂`. -/
theorem mpullback_inclusion_form_apply {n : ℕ} {U₁ U₂ : TopologicalSpace.Opens (Fin n → ℝ)}
    (h : U₁ ≤ U₂) (γ : SmoothForm 𝓘(ℝ, Fin n → ℝ) U₂ ℝ 1) (p : U₁)
    (v : TangentSpace 𝓘(ℝ, Fin n → ℝ) p) :
    (SmoothForm.mpullback (TopologicalSpace.Opens.inclusion h) (contMDiff_inclusion h) γ).1 p ![v] =
      γ.1 (TopologicalSpace.Opens.inclusion h p) ![v] := by
  rw [SmoothForm.mpullback_apply, vecCons_one_comp, Manifold.mfderiv_inclusion_apply]

/-- Pointwise evaluation of `omega1_solv` on `![v]`. -/
theorem omega1_solv_apply (p : U_solv) (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) p) :
    omega1_solv.1 p ![v] = -(p.1 2) * v 0 + v 1 := by
  dsimp [omega1_solv]
  let v' : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) (TopologicalSpace.Opens.inclusion U_solv_le_U_airy p) := v
  change (SmoothForm.mpullback (TopologicalSpace.Opens.inclusion U_solv_le_U_airy)
      (contMDiff_inclusion U_solv_le_U_airy) omega1_airy).1 p ![v] = _
  rw [mpullback_inclusion_form_apply]
  exact omega1_airy_apply (TopologicalSpace.Opens.inclusion U_solv_le_U_airy p) v'

/-- Pointwise evaluation of `omega2_solv` on `![v]`. -/
theorem omega2_solv_apply (p : U_solv) (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) p) :
    omega2_solv.1 p ![v] = p.1 3 * v 0 - v 2 := by
  dsimp [omega2_solv]
  let v' : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) (TopologicalSpace.Opens.inclusion U_solv_le_U_airy p) := v
  change (SmoothForm.mpullback (TopologicalSpace.Opens.inclusion U_solv_le_U_airy)
      (contMDiff_inclusion U_solv_le_U_airy) omega2_airy).1 p ![v] = _
  rw [mpullback_inclusion_form_apply]
  exact omega2_airy_apply (TopologicalSpace.Opens.inclusion U_solv_le_U_airy p) v'

/-- Pointwise evaluation of `omega3_solv` on `![v]`. -/
theorem omega3_solv_apply (p : U_solv) (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) p) :
    omega3_solv.1 p ![v] =
      ((p.1 3 + p.1 0) ^ 2 / p.1 2 + p.1 3 + p.1 0 + 1 - p.1 0 * p.1 2) * v 0 -
        ((p.1 3 + p.1 0) / p.1 2) * v 2 + v 3 := by
  dsimp [omega3_solv]
  let v' : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) (TopologicalSpace.Opens.inclusion U_solv_le_U_airy p) := v
  change (SmoothForm.mpullback (TopologicalSpace.Opens.inclusion U_solv_le_U_airy)
      (contMDiff_inclusion U_solv_le_U_airy) omega3_airy).1 p ![v] = _
  rw [mpullback_inclusion_form_apply]
  exact omega3_airy_apply (TopologicalSpace.Opens.inclusion U_solv_le_U_airy p) v'

/-- First integral $I_3(x, u, u_1, u_2) = -\frac{2u_1\phi_2'(x) - (2u_2 + u_1 + 2x)\phi_2(x)}
{2u_1\phi_1'(x) - (2u_2 + u_1 + 2x)\phi_1(x)}$. -/
def I3_airy : C^∞⟮𝓘(ℝ, Fin 4 → ℝ), U_solv; ℝ⟯ :=
  opensScalar U_solv (fun p : Fin 4 → ℝ ↦ -airyNum2 p / airyDenom p)
    (contDiff_airyNum2.neg.contDiffOn.div contDiff_airyDenom.contDiffOn fun _ hp ↦ hp.2)

/-- Integrating factor $\mu_3 = \frac{4 u_1 (\phi_1'(x)\phi_2(x) - \phi_1(x)\phi_2'(x))}
{(2 u_1 \phi_1'(x) - (2 u_2 + u_1 + 2 x)\phi_1(x))^2}$ of $\omega_3$ (line 1530). -/
def mu3_airy : C^∞⟮𝓘(ℝ, Fin 4 → ℝ), U_solv; ℝ⟯ :=
  opensScalar U_solv
    (fun p : Fin 4 → ℝ ↦ 4 * p 2 * (deriv phi1 (p 0) * phi2 (p 0) - phi1 (p 0) * deriv phi2 (p 0)) /
      (airyDenom p) ^ 2)
    (((contDiffOn_const.mul (contDiffOn_coord U_solv 2)).mul
        (((contDiffOn_comp_coord0 (s := (U_solv : Set (Fin 4 → ℝ))) contDiff_deriv_phi1).mul
            (contDiffOn_comp_coord0 (s := (U_solv : Set (Fin 4 → ℝ))) contDiff_phi2)).sub
          ((contDiffOn_comp_coord0 (s := (U_solv : Set (Fin 4 → ℝ))) contDiff_phi1).mul
            (contDiffOn_comp_coord0 (s := (U_solv : Set (Fin 4 → ℝ))) contDiff_deriv_phi2)))).div
      (contDiff_airyDenom.contDiffOn.pow 2) fun _ hp ↦ pow_ne_zero 2 hp.2)

/-- Nowhere-vanishing of `mu3_airy` on `U_solv`. -/
theorem mu3_airy_ne_zero (p : U_solv) : mu3_airy p ≠ 0 :=
  div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) p.2.1) (wronskian_phi1_phi2_ne_zero (p.1 0)))
    (pow_ne_zero 2 p.2.2)

/-- Directional derivative of $2 u_1 \varphi'(x) - (2 u_2 + u_1 + 2 x)\varphi(x)$ along
$t \mapsto x + t v$ when $\varphi''(t) = (t + 1/4)\varphi(t)$. -/
theorem hasDerivAt_airyLinComb_line {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ)
    (hdφ : Differentiable ℝ (deriv φ))
    (hode : ∀ t : ℝ, deriv (deriv φ) t = (t + 1 / 4) * φ t) (x v : Fin 4 → ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ 2 * (x + t • v) 2 * deriv φ ((x + t • v) 0) -
        (2 * (x + t • v) 3 + (x + t • v) 2 + 2 * (x + t • v) 0) * φ ((x + t • v) 0))
      (((2 * x 2 * (x 0 + 1 / 4) - 2) * φ (x 0) - (2 * x 3 + x 2 + 2 * x 0) * deriv φ (x 0)) * v 0 +
        (2 * deriv φ (x 0) - φ (x 0)) * v 2 + (-2 * φ (x 0)) * v 3) 0 := by
  have hc0 := hasDerivAt_coord_line x v 0; have hc2 := hasDerivAt_coord_line x v 2
  have hc3 := hasDerivAt_coord_line x v 3
  have h0 : (x + (0 : ℝ) • v) 0 = x 0 := by simp
  have hφ0 : HasDerivAt (fun t : ℝ ↦ φ ((x + t • v) 0)) (deriv φ (x 0) * v 0) 0 := by
    have h := (hφ ((x + (0 : ℝ) • v) 0)).hasDerivAt.comp (0 : ℝ) hc0
    rw [h0] at h; exact h
  have hdφ0 : HasDerivAt (fun t : ℝ ↦ deriv φ ((x + t • v) 0))
      ((x 0 + 1 / 4) * φ (x 0) * v 0) 0 := by
    have h := (hdφ ((x + (0 : ℝ) • v) 0)).hasDerivAt.comp (0 : ℝ) hc0
    rw [h0, hode (x 0)] at h; exact h
  refine (((hc2.const_mul 2).fun_mul hdφ0).fun_sub
    ((((hc3.const_mul 2).fun_add hc2).fun_add (hc0.const_mul 2)).fun_mul hφ0)).congr_deriv ?_
  simp only [zero_smul, add_zero]; ring

/-- Exterior derivative identity $dI_3 = \mu_3 \omega_3$ on $U_{\mathrm{solv}}$. -/
theorem mextDeriv_I3_airy :
    mextDerivₗ 𝓘(ℝ, Fin 4 → ℝ) 0 (SmoothForm.ofFunction I3_airy) = mu3_airy • omega3_solv := by
  ext p u; let u₀ : Fin 4 → ℝ := u 0
  rw [show u = ![u 0] by ext i; fin_cases i; rfl]; dsimp only [I3_airy]
  rw [mextDeriv_opensScalar_apply, SmoothForm.smul_contMDiffMap_apply, smul_eq_mul,
    omega3_solv_apply]
  have hp2 : p.1 2 ≠ 0 := p.2.1; have hD0 : airyDenom p.1 ≠ 0 := p.2.2
  have hdiff : DifferentiableAt ℝ (fun q : Fin 4 → ℝ ↦ -airyNum2 q / airyDenom q) p.1 :=
    ((contDiff_airyNum2.neg.contDiffOn.div contDiff_airyDenom.contDiffOn
      (s := (U_solv : Set (Fin 4 → ℝ))) fun _ hp ↦ hp.2).differentiableOn
      (by simp) p.1 p.2).differentiableAt (U_solv.isOpen.mem_nhds p.2)
  have hN := hasDerivAt_airyLinComb_line differentiable_phi2 differentiable_deriv_phi2
    deriv_deriv_phi2 p.1 u₀
  have hD := hasDerivAt_airyLinComb_line differentiable_phi1 differentiable_deriv_phi1
    deriv_deriv_phi1 p.1 u₀
  have hq : HasDerivAt (fun t : ℝ ↦ -airyNum2 (p.1 + t • u₀) / airyDenom (p.1 + t • u₀))
      (((-((2 * p.1 2 * (p.1 0 + 1 / 4) - 2) * phi2 (p.1 0) -
              (2 * p.1 3 + p.1 2 + 2 * p.1 0) * deriv phi2 (p.1 0)) * u₀ 0 -
            (2 * deriv phi2 (p.1 0) - phi2 (p.1 0)) * u₀ 2 - (-2 * phi2 (p.1 0)) * u₀ 3) *
          airyDenom p.1 -
        (-airyNum2 p.1) *
          (((2 * p.1 2 * (p.1 0 + 1 / 4) - 2) * phi1 (p.1 0) -
              (2 * p.1 3 + p.1 2 + 2 * p.1 0) * deriv phi1 (p.1 0)) * u₀ 0 +
            (2 * deriv phi1 (p.1 0) - phi1 (p.1 0)) * u₀ 2 + (-2 * phi1 (p.1 0)) * u₀ 3)) /
        (airyDenom p.1) ^ 2) 0 := by
    refine (hN.neg.fun_div hD (by simpa [airyDenom] using hD0)).congr_deriv ?_
    simp only [airyDenom, airyNum2, Pi.neg_apply, zero_smul, add_zero]; ring
  rw [airy_fderiv_scalar_apply_of_hasDerivAt hdiff u₀ _ hq]
  change _ / (airyDenom p.1) ^ 2 =
    (4 * p.1 2 * (deriv phi1 (p.1 0) * phi2 (p.1 0) - phi1 (p.1 0) * deriv phi2 (p.1 0)) /
      (airyDenom p.1) ^ 2) *
      (((p.1 3 + p.1 0) ^ 2 / p.1 2 + p.1 3 + p.1 0 + 1 - p.1 0 * p.1 2) * u₀ 0 -
        ((p.1 3 + p.1 0) / p.1 2) * u₀ 2 + u₀ 3)
  have hD2 : (airyDenom p.1) ^ 2 ≠ 0 := pow_ne_zero 2 hD0
  rw [div_mul_eq_mul_div, div_eq_div_iff hD2 hD2]
  have hp2_rhs : ((p.1 3 + p.1 0) ^ 2 / p.1 2 + p.1 3 + p.1 0 + 1 - p.1 0 * p.1 2) * u₀ 0 -
      ((p.1 3 + p.1 0) / p.1 2) * u₀ 2 + u₀ 3 =
      (((p.1 3 + p.1 0) ^ 2 + (p.1 3 + p.1 0 + 1 - p.1 0 * p.1 2) * p.1 2) * u₀ 0 -
        (p.1 3 + p.1 0) * u₀ 2 + p.1 2 * u₀ 3) / p.1 2 := by
    field_simp [hp2]; ring
  rw [hp2_rhs, mul_div_assoc', div_mul_eq_mul_div, eq_div_iff hp2]
  dsimp only [airyDenom, airyNum2]; ring

private theorem contMDiff_opensMap {m n : ℕ}
    {U₁ : TopologicalSpace.Opens (Fin m → ℝ)} {U₂ : TopologicalSpace.Opens (Fin n → ℝ)}
    {ι_raw : (Fin m → ℝ) → (Fin n → ℝ)} (hraw : ContDiffOn ℝ ∞ ι_raw U₁)
    (hmem : ∀ q ∈ U₁, ι_raw q ∈ U₂) :
    ContMDiff 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞
      (fun q : U₁ ↦ (⟨ι_raw q.1, hmem q.1 q.2⟩ : U₂)) :=
  (ContMDiff.subtypeVal_comp_iff U₂ _).mp
    ((contMDiffOn_iff_contDiffOn.mpr hraw).comp_contMDiff
      (contMDiff_subtype_val (I := 𝓘(ℝ, Fin m → ℝ)) (n := ∞)) (fun y ↦ y.2))

private theorem mpullback_eq_zero_of_mextDeriv_const {m n : ℕ}
    {U₁ : TopologicalSpace.Opens (Fin m → ℝ)} {U₂ : TopologicalSpace.Opens (Fin n → ℝ)}
    (ι : U₁ → U₂) (hι : ContMDiff 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ ι)
    (I_fn : C^∞⟮𝓘(ℝ, Fin n → ℝ), U₂; ℝ⟯) (mu : C^∞⟮𝓘(ℝ, Fin n → ℝ), U₂; ℝ⟯)
    (omega : SmoothForm 𝓘(ℝ, Fin n → ℝ) U₂ ℝ 1) (C : ℝ)
    (hdI : mextDerivₗ 𝓘(ℝ, Fin n → ℝ) 0 (SmoothForm.ofFunction I_fn) = mu • omega)
    (hconst : ∀ q : U₁, I_fn (ι q) = C) (hmu : ∀ q : U₁, mu (ι q) ≠ 0) :
    SmoothForm.mpullback ι hι omega = 0 := by
  have hpb := congrArg (SmoothForm.mpullback ι hι) hdI
  rw [← SmoothForm.mextDerivₗ_mpullback] at hpb
  let cFn : C^∞⟮𝓘(ℝ, Fin m → ℝ), U₁; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨fun _ : U₁ ↦ C, contMDiff_const⟩
  have hfc : SmoothForm.mpullback ι hι (SmoothForm.ofFunction I_fn) = SmoothForm.ofFunction cFn :=
    by
    ext q v; rw [SmoothForm.mpullback_apply, SmoothForm.coe_ofFunction, SmoothForm.coe_ofFunction]
    rw [RoughForm.ofFunction_apply, RoughForm.ofFunction_apply]; exact hconst q
  have hd0 : mextDerivₗ 𝓘(ℝ, Fin m → ℝ) 0 (SmoothForm.ofFunction cFn) = 0 := by
    ext q v; rw [mextDerivₗ_apply, SmoothForm.coe_ofFunction]
    rw [show v = ![v 0] by ext i; fin_cases i; rfl, mextDeriv_ofFunction_apply]
    change mvfderiv 𝓘(ℝ, Fin m → ℝ) (fun _ : U₁ ↦ C) q (v 0) = 0
    rw [mvfderiv_const]; rfl
  rw [hfc, hd0] at hpb; ext q v
  have hq := congrArg (fun φ : SmoothForm 𝓘(ℝ, Fin m → ℝ) U₁ ℝ 1 ↦ φ.1 q v) hpb
  rw [SmoothForm.mpullback_apply, SmoothForm.smul_contMDiffMap_apply, smul_eq_mul,
    Submodule.coe_zero, Pi.zero_apply] at hq
  rw [SmoothForm.mpullback_apply, Submodule.coe_zero, Pi.zero_apply]
  exact (mul_eq_zero.mp hq.symm).resolve_left (hmu q)

private theorem mfderiv_opensMap_coord_apply {m n : ℕ}
    {U₁ : TopologicalSpace.Opens (Fin m → ℝ)} {U₂ : TopologicalSpace.Opens (Fin n → ℝ)}
    (ι : U₁ → U₂) (hι : ContMDiff 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ ι)
    (ι_raw : (Fin m → ℝ) → (Fin n → ℝ)) (hraw : ContDiffOn ℝ ∞ ι_raw U₁)
    (hι_val : ∀ q : U₁, (ι q : Fin n → ℝ) = ι_raw q.1) (q : U₁)
    (v : TangentSpace 𝓘(ℝ, Fin m → ℝ) q) (j : Fin n) (i : Fin m)
    (hcoord : ∀ r : Fin m → ℝ, ι_raw r j = r i) :
    (mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin n → ℝ) ι q v : Fin n → ℝ) j = v i := by
  have hcomp : (Subtype.val : U₂ → Fin n → ℝ) ∘ ι =
      ι_raw ∘ (Subtype.val : U₁ → Fin m → ℝ) := funext hι_val
  have hdiff : DifferentiableAt ℝ ι_raw q.1 :=
    (hraw.differentiableOn (by simp) q.1 q.2).differentiableAt (U₁.isOpen.mem_nhds q.2)
  have hsub1 := ((contMDiff_subtype_val (I := 𝓘(ℝ, Fin m → ℝ)) (n := ∞)) q).mdifferentiableAt
    (by simp)
  have hsub2 := ((contMDiff_subtype_val (I := 𝓘(ℝ, Fin n → ℝ)) (n := ∞)) (ι q)).mdifferentiableAt
    (by simp)
  have h1 := congrArg (fun g : U₁ → Fin n → ℝ ↦
      mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin n → ℝ) g q v) hcomp
  rw [mfderiv_comp_apply q hsub2 ((hι q).mdifferentiableAt (by simp)),
    mfderiv_comp_apply q hdiff.mdifferentiableAt hsub1,
    Manifold.mfderiv_subtype_val, Manifold.mfderiv_subtype_val,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
    Manifold.tangentSpaceOpenEquiv_apply, Manifold.tangentSpaceOpenEquiv_apply] at h1
  let v₀ : Fin m → ℝ := v
  have hfv : (mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin n → ℝ) ι q v : Fin n → ℝ) =
      fderiv ℝ ι_raw q.1 v₀ :=
    h1.trans (mvfderiv_eq_fderiv_apply ι_raw q.1 v₀)
  have hproj : HasFDerivAt (fun r : Fin m → ℝ ↦ ι_raw r j)
      (ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ) q.1 := by
    rw [show (fun r : Fin m → ℝ ↦ ι_raw r j) = fun r ↦ r i from funext hcoord]
    exact (ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ).hasFDerivAt
  rw [hfv]
  exact congrArg (fun L : (Fin m → ℝ) →L[ℝ] ℝ ↦ L v₀)
    ((((ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp q.1
      hdiff.hasFDerivAt)).unique hproj)

/-- Open parameter domain $U_{\mathrm{step3}}(C_3) = \{(x, u, u_1) \in \mathbb{R}^3 : u_1 \neq 0
\wedge C_3 \phi_1(x) + \phi_2(x) \neq 0\}$ for $\iota_3$. -/
def U_step3 (C3 : ℝ) : TopologicalSpace.Opens (Fin 3 → ℝ) where
  carrier := {q : Fin 3 → ℝ | q 2 ≠ 0 ∧ C3 * phi1 (q 0) + phi2 (q 0) ≠ 0}
  is_open' := (isOpen_ne.preimage (continuous_apply 2)).inter
    (isOpen_ne.preimage ((continuous_const.mul
      (contDiff_phi1.continuous.comp (continuous_apply 0))).add
      (contDiff_phi2.continuous.comp (continuous_apply 0))))

/-- Raw coordinate expression of the first-step parametrization $\iota_3(C_3)$. -/
def iota3_raw (C3 : ℝ) (q : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![q 0, q 1, q 2,
    ((C3 * deriv phi1 (q 0) + deriv phi2 (q 0)) / (C3 * phi1 (q 0) + phi2 (q 0))) * q 2 -
      q 2 / 2 - q 0]

private theorem contDiffOn_iota3_raw (C3 : ℝ) : ContDiffOn ℝ ∞ (iota3_raw C3) (U_step3 C3) := by
  have hc0 := contDiffOn_coord (U_step3 C3) 0; have hc2 := contDiffOn_coord (U_step3 C3) 2
  have hnum := ((contDiffOn_const (c := C3)).mul
      (contDiffOn_comp_coord0 (s := (U_step3 C3 : Set (Fin 3 → ℝ))) contDiff_deriv_phi1)).add
    (contDiffOn_comp_coord0 (s := (U_step3 C3 : Set (Fin 3 → ℝ))) contDiff_deriv_phi2)
  have hden := ((contDiffOn_const (c := C3)).mul
      (contDiffOn_comp_coord0 (s := (U_step3 C3 : Set (Fin 3 → ℝ))) contDiff_phi1)).add
    (contDiffOn_comp_coord0 (s := (U_step3 C3 : Set (Fin 3 → ℝ))) contDiff_phi2)
  rw [contDiffOn_pi]; intro i; fin_cases i
  exacts [hc0, contDiffOn_coord (U_step3 C3) 1, hc2,
    (((hnum.div hden fun _ hp ↦ hp.2).mul hc2).sub (hc2.div_const 2)).sub hc0]

/-- Image of `iota3_raw C3` on `U_step3 C3` lies in `U_solv`. -/
theorem iota3_raw_mem_U_solv (C3 : ℝ) {q : Fin 3 → ℝ} (hq : q ∈ U_step3 C3) :
    iota3_raw C3 q ∈ U_solv := by
  refine ⟨hq.1, ?_⟩; have hS : C3 * phi1 (q 0) + phi2 (q 0) ≠ 0 := hq.2
  have hc0 : iota3_raw C3 q 0 = q 0 := rfl
  have hc2 : iota3_raw C3 q 2 = q 2 := rfl
  have hc3 : iota3_raw C3 q 3 =
      ((C3 * deriv phi1 (q 0) + deriv phi2 (q 0)) / (C3 * phi1 (q 0) + phi2 (q 0))) * q 2 -
        q 2 / 2 - q 0 := rfl
  have hval : airyDenom (iota3_raw C3 q) =
      2 * q 2 * (deriv phi1 (q 0) * phi2 (q 0) - phi1 (q 0) * deriv phi2 (q 0)) /
        (C3 * phi1 (q 0) + phi2 (q 0)) := by
    dsimp only [airyDenom]; rw [hc0, hc2, hc3]; field_simp [hS]; ring
  rw [hval]; exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hq.1)
    (wronskian_phi1_phi2_ne_zero (q 0))) hS

/-- Local parametrization $\iota_3(x, u, u_1) = \left(x, u, u_1, \frac{C_3\phi_1'(x) + \phi_2'(x)}
{C_3\phi_1(x) + \phi_2(x)} u_1 - \frac{u_1}{2} - x\right)$ of $\Sigma_{(C_3)}$ (line 1494). -/
def iota3 (C3 : ℝ) (q : U_step3 C3) : U_solv :=
  ⟨iota3_raw C3 q.1, iota3_raw_mem_U_solv C3 q.2⟩

/-- Smoothness of `iota3 C3` on `U_step3 C3`. -/
theorem contMDiff_iota3 (C3 : ℝ) : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ∞ (iota3 C3) :=
  contMDiff_opensMap (contDiffOn_iota3_raw C3) (fun _ hq ↦ iota3_raw_mem_U_solv C3 hq)

/-- Level-set identity $I_3(\iota_3(x, u, u_1)) = C_3$ on $U_{\mathrm{step3}}(C_3)$. -/
theorem I3_airy_comp_iota3 (C3 : ℝ) (q : U_step3 C3) : I3_airy (iota3 C3 q) = C3 := by
  have hS : C3 * phi1 (q.1 0) + phi2 (q.1 0) ≠ 0 := q.2.2
  have hD_ne : airyDenom (iota3_raw C3 q.1) ≠ 0 := (iota3_raw_mem_U_solv C3 q.2).2
  change -airyNum2 (iota3_raw C3 q.1) / airyDenom (iota3_raw C3 q.1) = C3
  have hc0 : iota3_raw C3 q.1 0 = q.1 0 := rfl
  have hc2 : iota3_raw C3 q.1 2 = q.1 2 := rfl
  have hc3 : iota3_raw C3 q.1 3 =
      ((C3 * deriv phi1 (q.1 0) + deriv phi2 (q.1 0)) / (C3 * phi1 (q.1 0) + phi2 (q.1 0))) *
        q.1 2 - q.1 2 / 2 - q.1 0 := rfl
  rw [div_eq_iff hD_ne]; dsimp only [airyNum2, airyDenom]; rw [hc0, hc2, hc3]
  field_simp [hS]; ring

/-- Vanishing pullback $\iota_3^* \omega_3 = 0$ on $U_{\mathrm{step3}}(C_3)$. -/
theorem mpullback_iota3_omega3 (C3 : ℝ) :
    SmoothForm.mpullback (iota3 C3) (contMDiff_iota3 C3) omega3_solv = 0 :=
  mpullback_eq_zero_of_mextDeriv_const (iota3 C3) (contMDiff_iota3 C3) I3_airy mu3_airy
    omega3_solv C3 mextDeriv_I3_airy (I3_airy_comp_iota3 C3) (fun q ↦ mu3_airy_ne_zero (iota3 C3 q))

/-- Reduced 1-form $\widetilde{\omega}_1 := \iota_3^* \omega_1$. -/
def omega1_tilde (C3 : ℝ) : SmoothForm 𝓘(ℝ, Fin 3 → ℝ) (U_step3 C3) ℝ 1 :=
  SmoothForm.mpullback (iota3 C3) (contMDiff_iota3 C3) omega1_solv

/-- Reduced 1-form $\widetilde{\omega}_2 := \iota_3^* \omega_2$. -/
def omega2_tilde (C3 : ℝ) : SmoothForm 𝓘(ℝ, Fin 3 → ℝ) (U_step3 C3) ℝ 1 :=
  SmoothForm.mpullback (iota3 C3) (contMDiff_iota3 C3) omega2_solv

private theorem mfderiv_iota3_coord (C3 : ℝ) (q : U_step3 C3) (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) q)
    (i : Fin 3) :
    (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) (iota3 C3) q v : Fin 4 → ℝ) i.castSucc = v i :=
  mfderiv_opensMap_coord_apply (iota3 C3) (contMDiff_iota3 C3) (iota3_raw C3)
    (contDiffOn_iota3_raw C3) (fun _ ↦ rfl) q v i.castSucc i (fun _ ↦ by fin_cases i <;> rfl)

/-- Coordinate formula `\label{wr_ex3}`: $\widetilde{\omega}_1 = -u_1\,dx + du$. -/
theorem omega1_tilde_apply (C3 : ℝ) (q : U_step3 C3) (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) q) :
    (omega1_tilde C3).1 q ![v] = -(q.1 2) * v 0 + v 1 := by
  dsimp [omega1_tilde]; rw [SmoothForm.mpullback_apply, vecCons_one_comp, omega1_solv_apply]
  change -(iota3_raw C3 q.1 2) *
      (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) (iota3 C3) q v : Fin 4 → ℝ)
        (Fin.castSucc 0) +
      (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) (iota3 C3) q v : Fin 4 → ℝ)
        (Fin.castSucc 1) = _
  rw [mfderiv_iota3_coord C3 q v 0, mfderiv_iota3_coord C3 q v 1]; rfl

/-- Coordinate formula `\label{wr_ex3}`:
$\widetilde{\omega}_2 = -\left(\frac{u_1}{2} + x - \frac{C_3\phi_1'(x) + \phi_2'(x)}
{C_3\phi_1(x) + \phi_2(x)} u_1\right)dx - du_1$. -/
theorem omega2_tilde_apply (C3 : ℝ) (q : U_step3 C3) (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) q) :
    (omega2_tilde C3).1 q ![v] =
      -(q.1 2 / 2 + q.1 0 -
          ((C3 * deriv phi1 (q.1 0) + deriv phi2 (q.1 0)) /
            (C3 * phi1 (q.1 0) + phi2 (q.1 0))) * q.1 2) * v 0 - v 2 := by
  dsimp [omega2_tilde]; rw [SmoothForm.mpullback_apply, vecCons_one_comp, omega2_solv_apply]
  change (iota3_raw C3 q.1 3) *
      (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) (iota3 C3) q v : Fin 4 → ℝ)
        (Fin.castSucc 0) -
      (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) (iota3 C3) q v : Fin 4 → ℝ)
        (Fin.castSucc 2) = _
  rw [mfderiv_iota3_coord C3 q v 0, mfderiv_iota3_coord C3 q v 2]
  simp only [iota3_raw, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring

/-- Open $x$-domain $U_x(C_3) = \{x \in \mathbb{R} : C_3\phi_1(x) + \phi_2(x) \neq 0\}$. -/
def U_x (C3 : ℝ) : TopologicalSpace.Opens ℝ where
  carrier := {x : ℝ | C3 * phi1 x + phi2 x ≠ 0}
  is_open' := isOpen_ne.preimage
    ((continuous_const.mul contDiff_phi1.continuous).add contDiff_phi2.continuous)

/-- First integral $I_2(x, u, u_1; C_3) = G(x) + \frac{u_1 e^{x/2}}{C_3\phi_1(x) + \phi_2(x)}$
for a smooth function $G$ satisfying `\label{G}`. -/
def I2_airy (C3 : ℝ) (G : ℝ → ℝ) (hG_cd : ContDiffOn ℝ ∞ G (U_x C3)) :
    C^∞⟮𝓘(ℝ, Fin 3 → ℝ), U_step3 C3; ℝ⟯ :=
  opensScalar (U_step3 C3)
    (fun q : Fin 3 → ℝ ↦ G (q 0) + q 2 * Real.exp (q 0 / 2) / (C3 * phi1 (q 0) + phi2 (q 0)))
    ((hG_cd.comp (contDiffOn_coord (U_step3 C3) 0) fun _ hq ↦ hq.2).add
      (((contDiffOn_coord (U_step3 C3) 2).mul
          (Real.contDiff_exp.contDiffOn.comp ((contDiffOn_coord (U_step3 C3) 0).div_const 2)
            fun _ _ ↦ Set.mem_univ _)).div
        ((contDiffOn_const.mul
            (contDiffOn_comp_coord0 (s := (U_step3 C3 : Set (Fin 3 → ℝ))) contDiff_phi1)).add
          (contDiffOn_comp_coord0 (s := (U_step3 C3 : Set (Fin 3 → ℝ))) contDiff_phi2))
        fun _ hq ↦ hq.2))

/-- Integrating factor $\widetilde{\mu}_2(x, u_1; C_3) = -\frac{e^{x/2}}{C_3\phi_1(x) + \phi_2(x)}$
of $\widetilde{\omega}_2$ (line 1535). -/
def mu2_tilde (C3 : ℝ) : C^∞⟮𝓘(ℝ, Fin 3 → ℝ), U_step3 C3; ℝ⟯ :=
  opensScalar (U_step3 C3)
    (fun q : Fin 3 → ℝ ↦ -Real.exp (q 0 / 2) / (C3 * phi1 (q 0) + phi2 (q 0)))
    ((Real.contDiff_exp.contDiffOn.comp ((contDiffOn_coord (U_step3 C3) 0).div_const 2)
        fun _ _ ↦ Set.mem_univ _).neg.div
      ((contDiffOn_const.mul
          (contDiffOn_comp_coord0 (s := (U_step3 C3 : Set (Fin 3 → ℝ))) contDiff_phi1)).add
        (contDiffOn_comp_coord0 (s := (U_step3 C3 : Set (Fin 3 → ℝ))) contDiff_phi2))
      fun _ hq ↦ hq.2)

/-- Nowhere-vanishing of `mu2_tilde C3` on `U_step3 C3`. -/
theorem mu2_tilde_ne_zero (C3 : ℝ) (q : U_step3 C3) : mu2_tilde C3 q ≠ 0 :=
  div_ne_zero (neg_ne_zero.mpr (Real.exp_ne_zero _)) q.2.2

/-- Exterior derivative identity $dI_2 = \widetilde{\mu}_2 \widetilde{\omega}_2$ on
$U_{\mathrm{step3}}(C_3)$ (`\label{I2}`–`\label{G}`, line 1535). -/
theorem mextDeriv_I2_airy (C3 : ℝ) (G : ℝ → ℝ) (hG_cd : ContDiffOn ℝ ∞ G (U_x C3))
    (hG : ∀ x ∈ U_x C3, deriv G x = x * Real.exp (x / 2) / (C3 * phi1 x + phi2 x)) :
    mextDerivₗ 𝓘(ℝ, Fin 3 → ℝ) 0 (SmoothForm.ofFunction (I2_airy C3 G hG_cd)) =
      mu2_tilde C3 • omega2_tilde C3 := by
  ext q u; rw [show u = ![u 0] by ext i; fin_cases i; rfl]; dsimp [I2_airy]
  rw [mextDeriv_opensScalar_apply, SmoothForm.smul_contMDiffMap_apply, smul_eq_mul,
    omega2_tilde_apply]
  have hS : C3 * phi1 (q.1 0) + phi2 (q.1 0) ≠ 0 := q.2.2
  let u₀ : Fin 3 → ℝ := u 0
  have hG_at : DifferentiableAt ℝ G (q.1 0) :=
    (hG_cd.differentiableOn (by simp) (q.1 0) q.2.2).differentiableAt ((U_x C3).isOpen.mem_nhds
      q.2.2)
  have hdiff : DifferentiableAt ℝ
      (fun r : Fin 3 → ℝ ↦ G (r 0) + r 2 * Real.exp (r 0 / 2) / (C3 * phi1 (r 0) + phi2 (r 0)))
      q.1 := by
    have hcd : ContDiffOn ℝ ∞
        (fun r : Fin 3 → ℝ ↦ G (r 0) + r 2 * Real.exp (r 0 / 2) / (C3 * phi1 (r 0) + phi2 (r 0)))
        (U_step3 C3) :=
      (hG_cd.comp (contDiffOn_coord (U_step3 C3) 0) fun _ hq ↦ hq.2).add
        (((contDiffOn_coord (U_step3 C3) 2).mul
            (Real.contDiff_exp.contDiffOn.comp ((contDiffOn_coord (U_step3 C3) 0).div_const 2)
              fun _ _ ↦ Set.mem_univ _)).div
          ((contDiffOn_const.mul
              (contDiffOn_comp_coord0 (s := (U_step3 C3 : Set (Fin 3 → ℝ))) contDiff_phi1)).add
            (contDiffOn_comp_coord0 (s := (U_step3 C3 : Set (Fin 3 → ℝ))) contDiff_phi2))
          fun _ hq ↦ hq.2)
    exact (hcd.differentiableOn (by simp) q.1 q.2).differentiableAt
      ((U_step3 C3).isOpen.mem_nhds q.2)
  have hc0 := hasDerivAt_coord_line q.1 u₀ 0; have hc2 := hasDerivAt_coord_line q.1 u₀ 2
  have h0 : (q.1 + (0 : ℝ) • u₀) 0 = q.1 0 := by simp
  have hG0 : HasDerivAt (fun t : ℝ ↦ G ((q.1 + t • u₀) 0)) (deriv G (q.1 0) * u₀ 0) 0 := by
    have hG_at0 : DifferentiableAt ℝ G ((q.1 + (0 : ℝ) • u₀) 0) := by simpa [h0] using hG_at
    have h := hG_at0.hasDerivAt.comp (0 : ℝ) hc0
    rw [h0] at h; exact h
  have hexp0 : HasDerivAt (fun t : ℝ ↦ Real.exp ((q.1 + t • u₀) 0 / 2))
      (Real.exp (q.1 0 / 2) * (u₀ 0 / 2)) 0 := by
    have h := (Real.hasDerivAt_exp (((q.1 + (0 : ℝ) • u₀) 0) / 2)).comp (0 : ℝ) (hc0.div_const 2)
    rw [h0] at h; exact h
  have hS0 : HasDerivAt (fun t : ℝ ↦ C3 * phi1 ((q.1 + t • u₀) 0) + phi2 ((q.1 + t • u₀) 0))
      ((C3 * deriv phi1 (q.1 0) + deriv phi2 (q.1 0)) * u₀ 0) 0 := by
    have h1 := (differentiable_phi1 ((q.1 + (0 : ℝ) • u₀) 0)).hasDerivAt.comp (0 : ℝ) hc0
    have h2 := (differentiable_phi2 ((q.1 + (0 : ℝ) • u₀) 0)).hasDerivAt.comp (0 : ℝ) hc0
    rw [h0] at h1 h2
    refine ((h1.const_mul C3).fun_add h2).congr_deriv ?_; ring
  rw [airy_fderiv_scalar_apply_of_hasDerivAt hdiff u₀ _
      (hG0.fun_add ((hc2.fun_mul hexp0).fun_div hS0 (by simpa using hS))),
    hG (q.1 0) q.2.2]
  change _ = (-Real.exp (q.1 0 / 2) / (C3 * phi1 (q.1 0) + phi2 (q.1 0))) * _
  simp only [zero_smul, add_zero]; field_simp [hS]; ring

/-- Open parameter domain $U_{\mathrm{step2}}(C_2, C_3, G) = \{(x, u) \in \mathbb{R}^2 :
C_3\phi_1(x) + \phi_2(x) \neq 0 \wedge C_2 - G(x) \neq 0\}$ for $\iota_2$. -/
def U_step2 (C2 C3 : ℝ) (G : ℝ → ℝ) (hG_cd : ContDiffOn ℝ ∞ G (U_x C3)) :
    TopologicalSpace.Opens (Fin 2 → ℝ) where
  carrier := {r : Fin 2 → ℝ | C3 * phi1 (r 0) + phi2 (r 0) ≠ 0 ∧ C2 - G (r 0) ≠ 0}
  is_open' := by
    have hU0 : IsOpen {r : Fin 2 → ℝ | C3 * phi1 (r 0) + phi2 (r 0) ≠ 0} :=
      isOpen_ne.preimage ((continuous_const.mul (contDiff_phi1.continuous.comp (continuous_apply
        0))).add
        (contDiff_phi2.continuous.comp (continuous_apply 0)))
    have hcont : ContinuousOn (fun r : Fin 2 → ℝ ↦ C2 - G (r 0))
        {r : Fin 2 → ℝ | C3 * phi1 (r 0) + phi2 (r 0) ≠ 0} :=
      continuousOn_const.sub (hG_cd.continuousOn.comp
        (continuous_apply (0 : Fin 2)).continuousOn fun _ hr ↦ hr)
    simpa [Set.preimage, Set.ofPred_and] using hcont.isOpen_inter_preimage hU0 isOpen_ne

/-- Raw coordinate expression of the second-step parametrization $\iota_2(C_2, C_3, G)$. -/
def iota2_raw (C2 C3 : ℝ) (G : ℝ → ℝ) (r : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![r 0, r 1, Real.exp (-r 0 / 2) * (C3 * phi1 (r 0) + phi2 (r 0)) * (C2 - G (r 0))]

private theorem contDiffOn_iota2_raw (C2 C3 : ℝ) (G : ℝ → ℝ) (hG_cd : ContDiffOn ℝ ∞ G (U_x C3)) :
    ContDiffOn ℝ ∞ (iota2_raw C2 C3 G) (U_step2 C2 C3 G hG_cd) := by
  have hc0 := contDiffOn_coord (U_step2 C2 C3 G hG_cd) 0
  have hexp := Real.contDiff_exp.contDiffOn.comp (hc0.neg.div_const 2) fun _ _ ↦ Set.mem_univ _
  have hS := ((contDiffOn_const (c := C3)).mul
      (contDiffOn_comp_coord0 (s := (U_step2 C2 C3 G hG_cd : Set (Fin 2 → ℝ))) contDiff_phi1)).add
    (contDiffOn_comp_coord0 (s := (U_step2 C2 C3 G hG_cd : Set (Fin 2 → ℝ))) contDiff_phi2)
  rw [contDiffOn_pi]; intro i; fin_cases i
  exacts [hc0, contDiffOn_coord (U_step2 C2 C3 G hG_cd) 1,
    (hexp.mul hS).mul (contDiffOn_const.sub (hG_cd.comp hc0 fun _ hq ↦ hq.1))]

/-- Image of `iota2_raw C2 C3 G` on `U_step2 C2 C3 G hG_cd` lies in `U_step3 C3`. -/
theorem iota2_raw_mem_U_step3 (C2 C3 : ℝ) (G : ℝ → ℝ)
    (hG_cd : ContDiffOn ℝ ∞ G (U_x C3)) {r : Fin 2 → ℝ} (hr : r ∈ U_step2 C2 C3 G hG_cd) :
    iota2_raw C2 C3 G r ∈ U_step3 C3 :=
  ⟨mul_ne_zero (mul_ne_zero (Real.exp_ne_zero _) hr.1) hr.2, hr.1⟩

/-- Local parametrization $\iota_2(x, u) = \left(x, u, e^{-x/2}(C_3\phi_1(x) + \phi_2(x))
(C_2 - G(x))\right)$ of $\Sigma_{(C_2, C_3)}$ (line 1510). -/
def iota2 (C2 C3 : ℝ) (G : ℝ → ℝ) (hG_cd : ContDiffOn ℝ ∞ G (U_x C3))
    (r : U_step2 C2 C3 G hG_cd) : U_step3 C3 :=
  ⟨iota2_raw C2 C3 G r.1, iota2_raw_mem_U_step3 C2 C3 G hG_cd r.2⟩

/-- Smoothness of `iota2 C2 C3 G hG_cd` on `U_step2 C2 C3 G hG_cd`. -/
theorem contMDiff_iota2 (C2 C3 : ℝ) (G : ℝ → ℝ) (hG_cd : ContDiffOn ℝ ∞ G (U_x C3)) :
    ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) ∞ (iota2 C2 C3 G hG_cd) :=
  contMDiff_opensMap (contDiffOn_iota2_raw C2 C3 G hG_cd)
    (fun _ hr ↦ iota2_raw_mem_U_step3 C2 C3 G hG_cd hr)

/-- Level-set identity $I_2(\iota_2(x, u)) = C_2$ on $U_{\mathrm{step2}}(C_2, C_3, G)$. -/
theorem I2_airy_comp_iota2 (C2 C3 : ℝ) (G : ℝ → ℝ) (hG_cd : ContDiffOn ℝ ∞ G (U_x C3))
    (r : U_step2 C2 C3 G hG_cd) : I2_airy C3 G hG_cd (iota2 C2 C3 G hG_cd r) = C2 := by
  have hS : C3 * phi1 (r.1 0) + phi2 (r.1 0) ≠ 0 := r.2.1
  have hexp : Real.exp (-r.1 0 / 2) * Real.exp (r.1 0 / 2) = 1 := by
    rw [← Real.exp_add, show -r.1 0 / 2 + r.1 0 / 2 = 0 by ring, Real.exp_zero]
  change G (iota2_raw C2 C3 G r.1 0) +
    (iota2_raw C2 C3 G r.1 2) * Real.exp (iota2_raw C2 C3 G r.1 0 / 2) /
      (C3 * phi1 (iota2_raw C2 C3 G r.1 0) + phi2 (iota2_raw C2 C3 G r.1 0)) = C2
  have hi0 : iota2_raw C2 C3 G r.1 0 = r.1 0 := rfl
  have hi2 : iota2_raw C2 C3 G r.1 2 =
      Real.exp (-r.1 0 / 2) * (C3 * phi1 (r.1 0) + phi2 (r.1 0)) * (C2 - G (r.1 0)) := rfl
  rw [hi0, hi2]
  calc
    G (r.1 0) + (Real.exp (-r.1 0 / 2) * (C3 * phi1 (r.1 0) + phi2 (r.1 0)) * (C2 - G (r.1 0))) *
        Real.exp (r.1 0 / 2) / (C3 * phi1 (r.1 0) + phi2 (r.1 0))
      = G (r.1 0) + (Real.exp (-r.1 0 / 2) * Real.exp (r.1 0 / 2)) *
          ((C3 * phi1 (r.1 0) + phi2 (r.1 0)) / (C3 * phi1 (r.1 0) + phi2 (r.1 0))) *
          (C2 - G (r.1 0)) := by ring
    _ = C2 := by rw [hexp, div_self hS]; ring

/-- Vanishing pullback $\iota_2^* \widetilde{\omega}_2 = 0$ on $U_{\mathrm{step2}}(C_2, C_3, G)$. -/
theorem mpullback_iota2_omega2_tilde (C2 C3 : ℝ) (G : ℝ → ℝ) (hG_cd : ContDiffOn ℝ ∞ G (U_x C3))
    (hG : ∀ x ∈ U_x C3, deriv G x = x * Real.exp (x / 2) / (C3 * phi1 x + phi2 x)) :
    SmoothForm.mpullback (iota2 C2 C3 G hG_cd) (contMDiff_iota2 C2 C3 G hG_cd)
      (omega2_tilde C3) = 0 :=
  mpullback_eq_zero_of_mextDeriv_const (iota2 C2 C3 G hG_cd) (contMDiff_iota2 C2 C3 G hG_cd)
    (I2_airy C3 G hG_cd) (mu2_tilde C3) (omega2_tilde C3) C2 (mextDeriv_I2_airy C3 G hG_cd hG)
    (I2_airy_comp_iota2 C2 C3 G hG_cd) (fun r ↦ mu2_tilde_ne_zero C3 (iota2 C2 C3 G hG_cd r))

/-- Reduced 1-form $\widehat{\omega}_1 := \iota_2^* \widetilde{\omega}_1$. -/
def omega1_hat (C2 C3 : ℝ) (G : ℝ → ℝ) (hG_cd : ContDiffOn ℝ ∞ G (U_x C3)) :
    SmoothForm 𝓘(ℝ, Fin 2 → ℝ) (U_step2 C2 C3 G hG_cd) ℝ 1 :=
  SmoothForm.mpullback (iota2 C2 C3 G hG_cd) (contMDiff_iota2 C2 C3 G hG_cd) (omega1_tilde C3)

private theorem mfderiv_iota2_coord (C2 C3 : ℝ) (G : ℝ → ℝ) (hG_cd : ContDiffOn ℝ ∞ G (U_x C3))
    (r : U_step2 C2 C3 G hG_cd) (v : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) r) (i : Fin 2) :
    (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (iota2 C2 C3 G hG_cd) r v : Fin 3 → ℝ) i.castSucc =
      v i :=
  mfderiv_opensMap_coord_apply (iota2 C2 C3 G hG_cd) (contMDiff_iota2 C2 C3 G hG_cd)
    (iota2_raw C2 C3 G) (contDiffOn_iota2_raw C2 C3 G hG_cd) (fun _ ↦ rfl) r v i.castSucc i
    (fun _ ↦ by fin_cases i <;> rfl)

/-- Coordinate formula `\label{wr2_ex3}`:
$\widehat{\omega}_1 = -e^{-x/2}(C_3\phi_1(x) + \phi_2(x))(C_2 - G(x))\,dx + du$. -/
theorem omega1_hat_apply (C2 C3 : ℝ) (G : ℝ → ℝ) (hG_cd : ContDiffOn ℝ ∞ G (U_x C3))
    (r : U_step2 C2 C3 G hG_cd) (v : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) r) :
    (omega1_hat C2 C3 G hG_cd).1 r ![v] =
      -Real.exp (-r.1 0 / 2) * (C3 * phi1 (r.1 0) + phi2 (r.1 0)) * (C2 - G (r.1 0)) * v 0 +
        v 1 := by
  dsimp [omega1_hat]; rw [SmoothForm.mpullback_apply, vecCons_one_comp, omega1_tilde_apply]
  change -(iota2_raw C2 C3 G r.1 2) *
      (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (iota2 C2 C3 G hG_cd) r v : Fin 3 → ℝ)
        (Fin.castSucc 0) +
      (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (iota2 C2 C3 G hG_cd) r v : Fin 3 → ℝ)
        (Fin.castSucc 1) = _
  rw [mfderiv_iota2_coord C2 C3 G hG_cd r v 0, mfderiv_iota2_coord C2 C3 G hG_cd r v 1]
  have hi2 : iota2_raw C2 C3 G r.1 2 =
      Real.exp (-r.1 0 / 2) * (C3 * phi1 (r.1 0) + phi2 (r.1 0)) * (C2 - G (r.1 0)) := rfl
  rw [hi2]; ring

/-- General solution family $u_{\mathrm{sol}}(x) = C_1 - H(x)$
(`\label{I1_ex3}`–`\label{solucion_ex3}`). -/
def u_sol (C1 : ℝ) (H : ℝ → ℝ) (x : ℝ) : ℝ := C1 - H x

/-- **Verification of the general solution**: $u(x) = C_1 - H(x)$ solves
the third-order ODE `\label{eq_airy}` at every $x \in s$ where $u'(x) \neq 0$. -/
theorem u_sol_solves_airy_ode {C1 C2 C3 : ℝ} {G H : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hS : ∀ t ∈ s, C3 * phi1 t + phi2 t ≠ 0) (hG_diff : ∀ t ∈ s, DifferentiableAt ℝ G t)
    (hG : ∀ t ∈ s, deriv G t = t * Real.exp (t / 2) / (C3 * phi1 t + phi2 t))
    (hH_diff : ∀ t ∈ s, DifferentiableAt ℝ H t)
    (hH : ∀ t ∈ s, deriv H t = -Real.exp (-t / 2) * (C2 - G t) * (C3 * phi1 t + phi2 t))
    {x : ℝ} (hx : x ∈ s) (hu1 : deriv (u_sol C1 H) x ≠ 0) :
    deriv (deriv (deriv (u_sol C1 H))) x =
      (deriv (u_sol C1 H) x * (x * deriv (u_sol C1 H) x - x - 1) -
        deriv (deriv (u_sol C1 H)) x * (deriv (u_sol C1 H) x + x) - x ^ 2) /
        deriv (u_sol C1 H) x := by
  let S : ℝ → ℝ := fun t ↦ C3 * phi1 t + phi2 t
  let S' : ℝ → ℝ := fun t ↦ C3 * deriv phi1 t + deriv phi2 t
  have hS_deriv : ∀ t : ℝ, HasDerivAt S (S' t) t := fun t ↦ by
    convert ((differentiable_phi1 t).hasDerivAt.const_mul C3).add
      (differentiable_phi2 t).hasDerivAt using 1
  have hS'_deriv : ∀ t : ℝ, HasDerivAt S' ((t + 1 / 4) * S t) t := fun t ↦ by
    have h1 := (differentiable_deriv_phi1 t).hasDerivAt
    have h2 := (differentiable_deriv_phi2 t).hasDerivAt
    rw [deriv_deriv_phi1 t] at h1; rw [deriv_deriv_phi2 t] at h2
    convert (h1.const_mul C3).add h2 using 1; dsimp [S]; ring
  have hu'_eq : ∀ t ∈ s, deriv (u_sol C1 H) t = Real.exp (-t / 2) * (C2 - G t) * S t :=
    fun t ht ↦ by
      have hd : HasDerivAt (u_sol C1 H) (-deriv H t) t := by
        refine ((hasDerivAt_const t C1).fun_sub (hH_diff t ht).hasDerivAt).congr_deriv ?_
        ring
      rw [hd.deriv, hH t ht]; dsimp [S]; ring
  have hu'_hasDeriv : ∀ t ∈ s,
      HasDerivAt (fun r ↦ Real.exp (-r / 2) * (C2 - G r) * S r)
        ((S' t / S t) * (Real.exp (-t / 2) * (C2 - G t) * S t) -
          (Real.exp (-t / 2) * (C2 - G t) * S t) / 2 - t) t := fun t ht ↦ by
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-r / 2)) (Real.exp (-t / 2) * (-1 / 2)) t := by
      have h := (Real.hasDerivAt_exp (-t / 2)).comp t ((hasDerivAt_id t).neg.div_const (2 : ℝ))
      refine h.congr_deriv ?_; ring
    have hCG : HasDerivAt (fun r ↦ C2 - G r) (-deriv G t) t := by
      convert (hasDerivAt_const t C2).sub (hG_diff t ht).hasDerivAt using 1; simp
    refine ((hexp.fun_mul hCG).fun_mul (hS_deriv t)).congr_deriv ?_; rw [hG t ht]
    have hSt : S t ≠ 0 := hS t ht
    have hexp1 : Real.exp (-t / 2) * Real.exp (t / 2) = 1 := by
      rw [← Real.exp_add, show -t / 2 + t / 2 = 0 by ring, Real.exp_zero]
    have h_eq : Real.exp (-t / 2) * (-1 / 2) * (C2 - G t) * S t +
        Real.exp (-t / 2) * -(t * Real.exp (t / 2) / S t) * S t +
        Real.exp (-t / 2) * (C2 - G t) * S' t =
        (S' t / S t) * (Real.exp (-t / 2) * (C2 - G t) * S t) -
          (Real.exp (-t / 2) * (C2 - G t) * S t) / 2 -
          t * (Real.exp (-t / 2) * Real.exp (t / 2)) * (S t / S t) := by
      field_simp [hSt]; ring
    rw [show (Real.exp (-t / 2) * (-1 / 2) * (C2 - G t) +
          Real.exp (-t / 2) * -(t * Real.exp (t / 2) / S t)) * S t +
        Real.exp (-t / 2) * (C2 - G t) * S' t =
        Real.exp (-t / 2) * (-1 / 2) * (C2 - G t) * S t +
          Real.exp (-t / 2) * -(t * Real.exp (t / 2) / S t) * S t +
          Real.exp (-t / 2) * (C2 - G t) * S' t by ring]
    rw [h_eq, hexp1, div_self hSt]; ring
  have hu''_eq : ∀ t ∈ s,
      deriv (deriv (u_sol C1 H)) t =
        (S' t / S t) * deriv (u_sol C1 H) t - deriv (u_sol C1 H) t / 2 - t := fun t ht ↦ by
    rw [(Filter.eventuallyEq_of_mem (hs.mem_nhds ht) hu'_eq).deriv_eq,
      (hu'_hasDeriv t ht).deriv, hu'_eq t ht]
  have hu'_diff_x : DifferentiableAt ℝ (deriv (u_sol C1 H)) x :=
    (hu'_hasDeriv x hx).differentiableAt.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hs.mem_nhds hx) hu'_eq)
  have hu''_hasDeriv : HasDerivAt
      (fun r ↦ (S' r / S r) * deriv (u_sol C1 H) r - deriv (u_sol C1 H) r / 2 - r)
      ((((x + 1 / 4) * S x * S x - S' x * S' x) / (S x) ^ 2) * deriv (u_sol C1 H) x +
        (S' x / S x) * deriv (deriv (u_sol C1 H)) x - deriv (deriv (u_sol C1 H)) x / 2 - 1) x := by
    have hdiv : HasDerivAt (fun r ↦ S' r / S r)
        (((x + 1 / 4) * S x * S x - S' x * S' x) / (S x) ^ 2) x :=
      (hS'_deriv x).div (hS_deriv x) (hS x hx)
    refine ((hdiv.fun_mul hu'_diff_x.hasDerivAt).fun_sub
      (hu'_diff_x.hasDerivAt.div_const (2 : ℝ))).fun_sub (hasDerivAt_id x) |>.congr_deriv ?_
    ring
  rw [(Filter.eventuallyEq_of_mem (hs.mem_nhds hx) hu''_eq).deriv_eq, hu''_hasDeriv.deriv]
  have hu''x := hu''_eq x hx; have hSx : S x ≠ 0 := hS x hx
  have hratio : S' x / S x =
      (deriv (deriv (u_sol C1 H)) x + deriv (u_sol C1 H) x / 2 + x) / deriv (u_sol C1 H) x := by
    rw [eq_div_iff hu1]; linarith
  have hratio_sq : ((x + 1 / 4) * S x * S x - S' x * S' x) / (S x) ^ 2 =
      (x + 1 / 4) - (S' x / S x) ^ 2 := by field_simp [hSx]
  rw [hratio_sq, hratio]; field_simp [hu1]; ring

end Papers.arxiv_2305_07509
