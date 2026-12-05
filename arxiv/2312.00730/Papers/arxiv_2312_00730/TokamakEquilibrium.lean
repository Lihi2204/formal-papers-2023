module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lee Ricketson, Luis Chacón,
   "Asymptotic-preserving gyrokinetic implicit particle-orbit integrator for arbitrary
   electromagnetic fields", arXiv:2312.00730 (v1), https://arxiv.org/abs/2312.00730v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00730.PureGyrationOrbit
public import PaperLib.Analysis.PDE.AxisymmetricEuler

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Section 4 Initial Gyrophase Placement and Solov'ev Tokamak Equilibrium

Formalization of Section 4 initial particle state placement (`\label{eq:initialization}`, Eq. (53))
and Section 4.4 Solov'ev Grad–Shafranov tokamak equilibrium fields (Eq. (59)) from Ricketson and
Chacón (`arXiv:2312.00730v1`), reusing the canonical cylindrical-coordinate and poloidal
stream-swirl PDE framework `PaperLib.Analysis.PDE.AxisymmetricEuler` (`TauCeti.PDE`).

## Main declarations

- `initState`, `initState_x`, `initState_v`, `initState_gyrocenter_eq_zero`: Eq. (53) particle
  initialization with exact zero gyrocenter and unit gyration speed.
- `solovevFlux`, `solovevFlux2`, `contDiff_solovevFlux2`: Solov'ev Grad–Shafranov magnetic flux
  $\psi(r, z)$.
- `gradStar_eq_gradShafranovOp`, `solovev_gradShafranovOp_eq`, `solovevGradStar_eq`: equivalence
  between classical $\Delta^* \psi = r \partial_r(r^{-1} \partial_r \psi) + \partial_z^2 \psi$ and
  `TauCeti.PDE.gradShafranovOp`, evaluating to $C r^2$ for the Solov'ev flux off the axis.
- `tokamakBField`, `tokamakPotential`, `tokamakEField`,
  `tokamakBField_eq_cross3_grad_add_toroidal`, `tokamakEField_eq_smul_grad`,
  `tokamakField_orthogonal_grad_flux`, `solovevTokamak_properties`,
  `exists_tokamak_offAxis_orthogonality_witness`: full 3D axisymmetric tokamak fields
  $\mathbf{B} = \mathbf{B}_p + \mathbf{B}_{\mathrm{tor}}$ and $\mathbf{E} = -\nabla \phi$ off the
  symmetry axis, proving $\nabla \cdot \mathbf{B} = 0$, $\mathbf{B} \perp \nabla \psi$,
  $\mathbf{E} \perp \mathbf{B}$, and non-degeneracy at the Section 4.4 ITER radial offset
  $r = 1.2$.

## Source correspondence & errata

`paperdraftFLR.tex` (`arXiv:2312.00730v1`): Section 4
(`\label{eq:initialization}`, lines 663–674) and Section 4.4 (Solov'ev equilibrium, Eq. (59),
lines 778–792). Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2312_00730

open InnerProductGeometry
open scoped RealInnerProductSpace

/-! ### Section 4: Initial Gyrocenter Placement -/

/-- Section 4 particle initialization `\label{eq:initialization}` (Eq. (53)). -/
noncomputable def initState (B ω : ℝ) : ParticleState where
  x := B⁻¹ • (Real.cos ω • EuclideanSpace.basisFun (Fin 3) ℝ 0 -
    Real.sin ω • EuclideanSpace.basisFun (Fin 3) ℝ 1)
  v := (-Real.sin ω) • EuclideanSpace.basisFun (Fin 3) ℝ 0 -
    Real.cos ω • EuclideanSpace.basisFun (Fin 3) ℝ 1

/-- Position component of `initState`. -/
@[simp, grind =]
lemma initState_x (B ω : ℝ) :
    (initState B ω).x = B⁻¹ • (Real.cos ω • EuclideanSpace.basisFun (Fin 3) ℝ 0 -
      Real.sin ω • EuclideanSpace.basisFun (Fin 3) ℝ 1) := by rfl

/-- Velocity component of `initState`. -/
@[simp, grind =]
lemma initState_v (B ω : ℝ) :
    (initState B ω).v = (-Real.sin ω) • EuclideanSpace.basisFun (Fin 3) ℝ 0 -
      Real.cos ω • EuclideanSpace.basisFun (Fin 3) ℝ 1 := by rfl

/-- Initial state `initState B ω` has gyrocenter `0` along `e₂` and gyroradius `1 / B`. -/
theorem initState_gyrocenter_eq_zero {B : ℝ} (hB : B ≠ 0) (ω : ℝ) :
    let e₂ := EuclideanSpace.basisFun (Fin 3) ℝ 2
    gyrocenter (initState B ω).x (initState B ω).v e₂ B = 0 ∧
      gyroradius ‖(initState B ω).v‖ B = 1 / B := by
  intro e₂
  have hcross : cross3 (initState B ω).v e₂ =
      (-Real.cos ω) • EuclideanSpace.basisFun (Fin 3) ℝ 0 +
        Real.sin ω • EuclideanSpace.basisFun (Fin 3) ℝ 1 := by
    ext i; fin_cases i <;>
      simp [cross3_apply_zero, cross3_apply_one, cross3_apply_two, e₂,
        EuclideanSpace.basisFun_apply]
  have hgc : gyrocenter (initState B ω).x (initState B ω).v e₂ B = 0 := by
    rw [gyrocenter_def,
      show (initState B ω).x + B⁻¹ • cross3 (initState B ω).v e₂ =
          B⁻¹ • (B • (initState B ω).x + cross3 (initState B ω).v e₂) by
        rw [smul_add, smul_smul, inv_mul_cancel₀ hB, one_smul],
      show B • (initState B ω).x + cross3 (initState B ω).v e₂ = 0 by
        rw [initState_x, smul_smul, mul_inv_cancel₀ hB, one_smul, hcross]; module, smul_zero]
  have hnorm_sq : ‖(initState B ω).v‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [initState_v, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.basisFun_apply, RCLike.inner_apply, conj_trivial, Fin.isValue]
    norm_num; linear_combination Real.sin_sq_add_cos_sq ω
  exact ⟨hgc, by rw [gyroradius_def, (sq_eq_one_iff.mp hnorm_sq).resolve_right
    (by linarith [norm_nonneg (initState B ω).v])]⟩

/-! ### Section 4.4: Solov'ev Grad–Shafranov Tokamak Equilibrium -/

section TokamakEquilibrium

open TauCeti.PDE InnerProductSpace
open scoped ContDiff Gradient

/-- Solov'ev magnetic flux $\psi(r, z) = \frac{C}{8} r^4 + d_1 + d_2 r^2 +
d_3 (r^4 - 4 r^2 z^2)$ (Sec. 4.4, Eq. (59)). -/
noncomputable def solovevFlux (C d₁ d₂ d₃ r z : ℝ) : ℝ :=
  (C / 8) * r ^ 4 + d₁ + d₂ * r ^ 2 + d₃ * (r ^ 4 - 4 * r ^ 2 * z ^ 2)

/-- Definitional unfolding of `solovevFlux`. -/
lemma solovevFlux_def (C d₁ d₂ d₃ r z : ℝ) :
    solovevFlux C d₁ d₂ d₃ r z =
      (C / 8) * r ^ 4 + d₁ + d₂ * r ^ 2 + d₃ * (r ^ 4 - 4 * r ^ 2 * z ^ 2) := by rfl

/-- Solov'ev magnetic flux viewed on meridional coordinates `ℝ × ℝ` for `TauCeti.PDE`. -/
noncomputable def solovevFlux2 (C d₁ d₂ d₃ : ℝ) (q : ℝ × ℝ) : ℝ :=
  solovevFlux C d₁ d₂ d₃ q.1 q.2

/-- Definitional unfolding of `solovevFlux2`. -/
lemma solovevFlux2_def (C d₁ d₂ d₃ : ℝ) (q : ℝ × ℝ) :
    solovevFlux2 C d₁ d₂ d₃ q = solovevFlux C d₁ d₂ d₃ q.1 q.2 := by rfl

/-- Smoothness of `solovevFlux2` on `ℝ × ℝ`. -/
theorem contDiff_solovevFlux2 (C d₁ d₂ d₃ : ℝ) : ContDiff ℝ ∞ (solovevFlux2 C d₁ d₂ d₃) := by
  have hfn : solovevFlux2 C d₁ d₂ d₃ = fun q : ℝ × ℝ ↦
      (C / 8) * q.1 ^ 4 + d₁ + d₂ * q.1 ^ 2 + d₃ * (q.1 ^ 4 - 4 * q.1 ^ 2 * q.2 ^ 2) :=
    funext fun q ↦ solovevFlux2_def C d₁ d₂ d₃ q
  rw [hfn]
  have hr : ContDiff ℝ ∞ (Prod.fst : ℝ × ℝ → ℝ) := contDiff_fst
  have hz : ContDiff ℝ ∞ (Prod.snd : ℝ × ℝ → ℝ) := contDiff_snd
  exact ((((contDiff_const.mul (hr.pow 4)).add contDiff_const).add
    (contDiff_const.mul (hr.pow 2))).add
      (contDiff_const.mul ((hr.pow 4).sub ((contDiff_const.mul (hr.pow 2)).mul (hz.pow 2)))))

/-- Off-axis identity between the flux-function Grad–Shafranov operator
$r \partial_r(r^{-1} \partial_r \psi) + \partial_z^2 \psi$ and `TauCeti.PDE.gradShafranovOp`. -/
theorem gradStar_eq_gradShafranovOp {ψ : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hq : q.1 ≠ 0)
    (hg : DifferentiableAt ℝ (fun r' ↦ partialRho ψ (r', q.2)) q.1) :
    q.1 * deriv (fun r' ↦ (1 / r') * partialRho ψ (r', q.2)) q.1 + partialZ (partialZ ψ) q =
      gradShafranovOp ψ q := by
  have hinv : HasDerivAt (fun r' : ℝ ↦ (1 / r' : ℝ)) (-(q.1 ^ 2)⁻¹) q.1 := by
    simpa only [one_div] using hasDerivAt_inv hq
  have hmul : HasDerivAt (fun r' ↦ (1 / r') * partialRho ψ (r', q.2))
      (-(q.1 ^ 2)⁻¹ * partialRho ψ q + (1 / q.1) * deriv (fun r' ↦ partialRho ψ (r', q.2)) q.1)
      q.1 :=
    hinv.mul hg.hasDerivAt
  rw [hmul.deriv, gradShafranovOp_def, partialRho_def (partialRho ψ)]
  field_simp [hq]; ring

private lemma partialRho_solovevFlux2 (C d₁ d₂ d₃ r z : ℝ) :
    partialRho (solovevFlux2 C d₁ d₂ d₃) (r, z) =
      (C / 2 + 4 * d₃) * r ^ 3 + (2 * d₂ - 8 * d₃ * z ^ 2) * r := by
  have hd : HasDerivAt
      (fun s : ℝ ↦ (C / 8 + d₃) * s ^ 4 + (d₂ - 4 * d₃ * z ^ 2) * s ^ 2 + d₁)
      ((C / 2 + 4 * d₃) * r ^ 3 + (2 * d₂ - 8 * d₃ * z ^ 2) * r) r := by
    convert (((hasDerivAt_pow 4 r).const_mul (C / 8 + d₃)).add
      ((hasDerivAt_pow 2 r).const_mul (d₂ - 4 * d₃ * z ^ 2))).add_const d₁ using 1
    norm_num; ring
  rw [partialRho_def,
    show (fun s ↦ solovevFlux2 C d₁ d₂ d₃ (s, z)) =
      fun s ↦ (C / 8 + d₃) * s ^ 4 + (d₂ - 4 * d₃ * z ^ 2) * s ^ 2 + d₁ from
      funext fun s ↦ by rw [solovevFlux2_def, solovevFlux_def]; ring,
    hd.deriv]

/-- **Solov'ev Grad–Shafranov identity on `TauCeti.PDE.gradShafranovOp`** (Sec. 4.4):
$\Delta^* \psi(r, z) = C r^2$ for $r \ne 0$. -/
theorem solovev_gradShafranovOp_eq (C d₁ d₂ d₃ : ℝ) {r : ℝ} (hr : r ≠ 0) (z : ℝ) :
    gradShafranovOp (solovevFlux2 C d₁ d₂ d₃) (r, z) = C * r ^ 2 := by
  have hdrr : partialRho (partialRho (solovevFlux2 C d₁ d₂ d₃)) (r, z) =
      (3 * C / 2 + 12 * d₃) * r ^ 2 + (2 * d₂ - 8 * d₃ * z ^ 2) := by
    have hd : HasDerivAt
        (fun s : ℝ ↦ (C / 2 + 4 * d₃) * s ^ 3 + (2 * d₂ - 8 * d₃ * z ^ 2) * s)
        ((3 * C / 2 + 12 * d₃) * r ^ 2 + (2 * d₂ - 8 * d₃ * z ^ 2)) r := by
      have hraw := ((hasDerivAt_pow 3 r).const_mul (C / 2 + 4 * d₃)).add
        ((hasDerivAt_id r).const_mul (2 * d₂ - 8 * d₃ * z ^ 2))
      refine (hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by dsimp)).congr_deriv
        (by norm_num; ring)
    rw [partialRho_def, show (fun s ↦ partialRho (solovevFlux2 C d₁ d₂ d₃) (s, z)) =
        fun s ↦ (C / 2 + 4 * d₃) * s ^ 3 + (2 * d₂ - 8 * d₃ * z ^ 2) * s from
      funext fun s ↦ partialRho_solovevFlux2 C d₁ d₂ d₃ s z, hd.deriv]
  have hdz1 : ∀ w : ℝ, partialZ (solovevFlux2 C d₁ d₂ d₃) (r, w) = -8 * d₃ * r ^ 2 * w := fun w ↦ by
    have hd : HasDerivAt (fun v : ℝ ↦ (-4 * d₃ * r ^ 2) * v ^ 2 +
        ((C / 8) * r ^ 4 + d₁ + d₂ * r ^ 2 + d₃ * r ^ 4)) (-8 * d₃ * r ^ 2 * w) w := by
      convert ((hasDerivAt_pow 2 w).const_mul (-4 * d₃ * r ^ 2)).add_const _ using 1
      norm_num; ring
    rw [partialZ_def, show (fun v ↦ solovevFlux2 C d₁ d₂ d₃ (r, v)) =
        fun v ↦ (-4 * d₃ * r ^ 2) * v ^ 2 + ((C / 8) * r ^ 4 + d₁ + d₂ * r ^ 2 + d₃ * r ^ 4) from
      funext fun v ↦ by rw [solovevFlux2_def, solovevFlux_def]; ring, hd.deriv]
  have hdzz : partialZ (partialZ (solovevFlux2 C d₁ d₂ d₃)) (r, z) = -8 * d₃ * r ^ 2 := by
    have hd : HasDerivAt (fun w : ℝ ↦ -8 * d₃ * r ^ 2 * w) (-8 * d₃ * r ^ 2) z :=
      ((hasDerivAt_id z).const_mul (-8 * d₃ * r ^ 2)).congr_deriv (mul_one _)
    rw [partialZ_def, show (fun w ↦ partialZ (solovevFlux2 C d₁ d₂ d₃) (r, w)) =
        fun w ↦ -8 * d₃ * r ^ 2 * w from funext hdz1, hd.deriv]
  rw [gradShafranovOp_def, hdrr, hdzz, partialRho_solovevFlux2]
  field_simp [hr]; ring

/-- **Solov'ev Grad–Shafranov identity** in flux-function divergence form (Sec. 4.4):
$r \partial_r(r^{-1} \partial_r \psi) + \partial_z^2 \psi = C r^2$ for $r \ne 0$. -/
theorem solovevGradStar_eq (C d₁ d₂ d₃ : ℝ) {r : ℝ} (hr : r ≠ 0) (z : ℝ) :
    r * deriv (fun r' ↦ (1 / r') * deriv (fun s ↦ solovevFlux C d₁ d₂ d₃ s z) r') r +
      deriv (deriv (fun z' ↦ solovevFlux C d₁ d₂ d₃ r z')) z = C * r ^ 2 := by
  have hg : DifferentiableAt ℝ (fun r' ↦ partialRho (solovevFlux2 C d₁ d₂ d₃) (r', z)) r := by
    rw [show (fun r' ↦ partialRho (solovevFlux2 C d₁ d₂ d₃) (r', z)) =
        fun r' ↦ (C / 2 + 4 * d₃) * r' ^ 3 + (2 * d₂ - 8 * d₃ * z ^ 2) * r' from
      funext fun r' ↦ partialRho_solovevFlux2 C d₁ d₂ d₃ r' z]
    fun_prop
  calc r * deriv (fun r' ↦ (1 / r') * deriv (fun s ↦ solovevFlux C d₁ d₂ d₃ s z) r') r +
        deriv (deriv (fun z' ↦ solovevFlux C d₁ d₂ d₃ r z')) z
      = r * deriv (fun r' ↦ (1 / r') * partialRho (solovevFlux2 C d₁ d₂ d₃) (r', z)) r +
          partialZ (partialZ (solovevFlux2 C d₁ d₂ d₃)) (r, z) := rfl
    _ = gradShafranovOp (solovevFlux2 C d₁ d₂ d₃) (r, z) :=
          gradStar_eq_gradShafranovOp (q := (r, z)) hr hg
    _ = C * r ^ 2 := solovev_gradShafranovOp_eq C d₁ d₂ d₃ hr z

/-- Axisymmetric tokamak magnetic field $\mathbf{B}(x) = \mathbf{B}_p(x) +
\mathbf{B}_{\mathrm{tor}}(x)$ constructed via `TauCeti.PDE.axisymmetricPoloidalSwirlVelocity`. -/
noncomputable def tokamakBField (ψ : ℝ × ℝ → ℝ) (B₀ : ℝ) : E3 → E3 :=
  axisymmetricPoloidalSwirlVelocity ψ (fun _ ↦ B₀)

/-- Definitional unfolding of `tokamakBField`. -/
lemma tokamakBField_def (ψ : ℝ × ℝ → ℝ) (B₀ : ℝ) (x : E3) :
    tokamakBField ψ B₀ x = axisymmetricPoloidalSwirlVelocity ψ (fun _ ↦ B₀) x := by rfl

/-- Axisymmetric electrostatic potential $\phi(x) = \frac{\sin(K \psi(\rho(x), z(x)))}{2 K}$
from Section 4.4 of `arXiv:2312.00730v1`. -/
noncomputable def tokamakPotential (ψ : ℝ × ℝ → ℝ) (K : ℝ) (x : E3) : ℝ :=
  Real.sin (K * axisymmetricScalarField ψ x) / (2 * K)

/-- Definitional unfolding of `tokamakPotential`. -/
lemma tokamakPotential_def (ψ : ℝ × ℝ → ℝ) (K : ℝ) (x : E3) :
    tokamakPotential ψ K x = Real.sin (K * axisymmetricScalarField ψ x) / (2 * K) := by rfl

/-- Tokamak electric field $\mathbf{E}(x) = -\nabla \phi(x)$ for `tokamakPotential`. -/
noncomputable def tokamakEField (ψ : ℝ × ℝ → ℝ) (K : ℝ) (x : E3) : E3 :=
  -∇ (tokamakPotential ψ K) x

/-- Definitional unfolding of `tokamakEField`. -/
lemma tokamakEField_def (ψ : ℝ × ℝ → ℝ) (K : ℝ) (x : E3) :
    tokamakEField ψ K x = -∇ (tokamakPotential ψ K) x := by rfl

private lemma cross3_cylBasisRho_cylBasisPhi {x : E3} (hρ : cylRadius x ≠ 0) :
    cross3 (cylBasisRho x) (cylBasisPhi x) = cylBasisZ := by
  ext i; fin_cases i <;> dsimp
  · simp [cross3_apply_zero]
  · simp [cross3_apply_one]
  · simp only [cross3_apply_two, cylBasisRho_zero, cylBasisRho_one, cylBasisPhi_zero,
      cylBasisPhi_one]
    have hsq := cylRadius_sq x
    field_simp [hρ]; nlinarith [hsq]

private lemma cross3_cylBasisZ_cylBasisPhi (x : E3) :
    cross3 cylBasisZ (cylBasisPhi x) = -cylBasisRho x := by
  ext i; fin_cases i <;> dsimp
  · simp [cross3_apply_zero]
  · simp [cross3_apply_one]; ring
  · simp [cross3_apply_two]

/-- Off-axis equivalence between `tokamakBField ψ B₀` (`axisymmetricPoloidalSwirlVelocity`) and
the Section 4.4 formula $\mathbf{B}_p + \mathbf{B}_{\mathrm{tor}} =
\frac{1}{r} (\nabla \psi \times \mathbf{e}_\theta) + \frac{B_0}{r} \mathbf{e}_\theta$. -/
theorem tokamakBField_eq_cross3_grad_add_toroidal {ψ : ℝ × ℝ → ℝ} (B₀ : ℝ) {x : E3}
    (hρ : cylRadius x ≠ 0) (hψ : DifferentiableAt ℝ ψ (cylCoords x)) :
    tokamakBField ψ B₀ x =
      (1 / cylRadius x) • cross3 (∇ (axisymmetricScalarField ψ) x) (cylBasisPhi x) +
        (B₀ / cylRadius x) • cylBasisPhi x := by
  rw [tokamakBField_def, axisymmetricPoloidalSwirlVelocity_def, axisymmetricVecField_def,
    poloidalURho_def, poloidalUPhi_def, poloidalUZ_def, gradient_axisymmetricScalarField hρ hψ,
    cross3_add_left, cross3_smul_left, cross3_smul_left, cross3_cylBasisRho_cylBasisPhi hρ,
    cross3_cylBasisZ_cylBasisPhi, cylCoords_apply]
  dsimp only [cylCoords_apply]
  module

/-- Off-axis closed form $\mathbf{E}(x) = -\frac{1}{2} \cos(K \psi) \nabla \psi$ for $K \ne 0$. -/
theorem tokamakEField_eq_smul_grad {ψ : ℝ × ℝ → ℝ} {K : ℝ} (hK : K ≠ 0) {x : E3}
    (hρ : cylRadius x ≠ 0) (hψ : DifferentiableAt ℝ ψ (cylCoords x)) :
    tokamakEField ψ K x =
      (-(1 / 2 : ℝ) * Real.cos (K * axisymmetricScalarField ψ x)) •
        ∇ (axisymmetricScalarField ψ) x := by
  have houter : HasDerivAt (fun y : ℝ ↦ Real.sin (K * y) / (2 * K))
      ((1 / 2 : ℝ) * Real.cos (K * axisymmetricScalarField ψ x)) (axisymmetricScalarField ψ x) := by
    have h1 : HasDerivAt (fun y : ℝ ↦ K * y) K (axisymmetricScalarField ψ x) :=
      ((hasDerivAt_id (axisymmetricScalarField ψ x)).const_mul K).congr_deriv (mul_one K)
    have h2 := (Real.hasDerivAt_sin (K * axisymmetricScalarField ψ x)).comp
      (axisymmetricScalarField ψ x) h1
    convert h2.div_const (2 * K) using 1
    · rfl
    · field_simp [hK]
  have hcomp := houter.comp_hasFDerivAt x (hasFDerivAt_axisymmetricScalarField hρ hψ)
  have hgrad : ∇ (tokamakPotential ψ K) x =
      ((1 / 2 : ℝ) * Real.cos (K * axisymmetricScalarField ψ x)) •
        (partialRho ψ (cylCoords x) • cylBasisRho x +
          partialZ ψ (cylCoords x) • cylBasisZ) := by
    have hfd : fderiv ℝ (tokamakPotential ψ K) x =
        ((1 / 2 : ℝ) * Real.cos (K * axisymmetricScalarField ψ x)) •
          innerSL ℝ (partialRho ψ (cylCoords x) • cylBasisRho x +
            partialZ ψ (cylCoords x) • cylBasisZ) := hcomp.fderiv
    rw [gradient, hfd, map_smul]
    exact congrArg (((1 / 2 : ℝ) * Real.cos (K * axisymmetricScalarField ψ x)) • ·)
      ((toDual ℝ E3).symm_apply_apply _)
  rw [tokamakEField_def, hgrad, gradient_axisymmetricScalarField hρ hψ]
  module

/-- **Tokamak flux-surface orthogonality and divergence-freeness** (Sec. 4.4): for any $C^2$ flux
function $\psi$ off the symmetry axis (`cylRadius x ≠ 0`), $\langle \mathbf{B}, \nabla \psi
\rangle = 0$, $\langle \mathbf{E}, \mathbf{B} \rangle = 0$, and $\nabla \cdot \mathbf{B} = 0$. -/
theorem tokamakField_orthogonal_grad_flux {ψ : ℝ × ℝ → ℝ} (B₀ K : ℝ) {x : E3}
    (hρ : cylRadius x ≠ 0) (hψ : ContDiffAt ℝ 2 ψ (cylCoords x)) :
    ⟪tokamakBField ψ B₀ x, ∇ (axisymmetricScalarField ψ) x⟫ = 0 ∧
      ⟪tokamakEField ψ K x, tokamakBField ψ B₀ x⟫ = 0 ∧
      pointwiseDiv (tokamakBField ψ B₀) x = 0 := by
  have hdiff : DifferentiableAt ℝ ψ (cylCoords x) := hψ.differentiableAt (by norm_num)
  have hBpsi : ⟪tokamakBField ψ B₀ x, ∇ (axisymmetricScalarField ψ) x⟫ = 0 := by
    rw [tokamakBField_def]
    exact inner_axisymmetricPoloidalSwirlVelocity_gradient_eq_zero hρ hdiff
  have hEB : ⟪tokamakEField ψ K x, tokamakBField ψ B₀ x⟫ = 0 := by
    by_cases hK : K = 0
    · have hpot : tokamakPotential ψ K = fun _ ↦ 0 := by
        ext y; simp [tokamakPotential_def, hK]
      rw [tokamakEField_def, hpot, show ∇ (fun _ : E3 ↦ (0 : ℝ)) x = 0 by
        rw [gradient, (hasFDerivAt_const (0 : ℝ) x).fderiv, map_zero], neg_zero, inner_zero_left]
    · rw [tokamakEField_eq_smul_grad hK hρ hdiff, real_inner_smul_left, real_inner_comm, hBpsi,
        mul_zero]
  have hdiv : pointwiseDiv (tokamakBField ψ B₀) x = 0 := by
    rw [show tokamakBField ψ B₀ = axisymmetricPoloidalSwirlVelocity ψ (fun _ ↦ B₀) from rfl]
    exact pointwiseDiv_axisymmetricPoloidalSwirlVelocity_eq_zero hρ hψ (differentiableAt_const B₀)
  exact ⟨hBpsi, hEB, hdiv⟩

/-- **Complete Section 4.4 Solov'ev tokamak theorem**: off the symmetry axis (`cylRadius x ≠ 0`),
the Solov'ev flux $\psi$ solves $\Delta^* \psi = C r^2$, while $\mathbf{B} = \mathbf{B}_p +
\mathbf{B}_{\mathrm{tor}}$ and $\mathbf{E} = -\nabla(\sin(K \psi)/(2K))$ satisfy
$\mathbf{B} \perp \nabla \psi$, $\mathbf{E} \perp \mathbf{B}$, and $\nabla \cdot \mathbf{B} = 0$. -/
theorem solovevTokamak_properties (C d₁ d₂ d₃ B₀ K : ℝ) {x : E3} (hρ : cylRadius x ≠ 0) :
    let ψ := solovevFlux2 C d₁ d₂ d₃
    gradShafranovOp ψ (cylCoords x) = C * cylRadius x ^ 2 ∧
      tokamakBField ψ B₀ x =
        (1 / cylRadius x) • cross3 (∇ (axisymmetricScalarField ψ) x) (cylBasisPhi x) +
          (B₀ / cylRadius x) • cylBasisPhi x ∧
      ⟪tokamakBField ψ B₀ x, ∇ (axisymmetricScalarField ψ) x⟫ = 0 ∧
      ⟪tokamakEField ψ K x, tokamakBField ψ B₀ x⟫ = 0 ∧
      pointwiseDiv (tokamakBField ψ B₀) x = 0 := by
  intro ψ
  have hcd : ContDiffAt ℝ 2 ψ (cylCoords x) := (contDiff_solovevFlux2 C d₁ d₂ d₃).contDiffAt.of_le
    (by simp)
  have hdiff : DifferentiableAt ℝ ψ (cylCoords x) := hcd.differentiableAt (by norm_num)
  obtain ⟨h1, h2, h3⟩ := tokamakField_orthogonal_grad_flux B₀ K hρ hcd
  exact ⟨solovev_gradShafranovOp_eq C d₁ d₂ d₃ hρ (x 2),
    tokamakBField_eq_cross3_grad_add_toroidal B₀ hρ hdiff, h1, h2, h3⟩

/-- **Non-degenerate Section 4.4 ITER-offset witness** at
$\mathbf{x}^0 = 1.2 \widehat{\mathbf{x}}$, $C = 300$, $B_0 = 800$: verifies nontrivial
$\nabla \psi \ne 0$, $\mathbf{B} \ne 0$, $\mathbf{E} \ne 0$ together with $\Delta^* \psi = C r^2$,
$\mathbf{B} \perp \nabla \psi$, $\mathbf{E} \perp \mathbf{B}$, and $\nabla \cdot \mathbf{B} = 0$.
-/
theorem exists_tokamak_offAxis_orthogonality_witness :
    let x₀ : E3 := (6 / 5 : ℝ) • EuclideanSpace.basisFun (Fin 3) ℝ 0
    let ψ := solovevFlux2 300 0 1 0
    let K : ℝ := 1 / 100
    cylRadius x₀ = 6 / 5 ∧ gradShafranovOp ψ (cylCoords x₀) = 300 * (6 / 5) ^ 2 ∧
      ∇ (axisymmetricScalarField ψ) x₀ ≠ 0 ∧ tokamakBField ψ 800 x₀ ≠ 0 ∧
      tokamakEField ψ K x₀ ≠ 0 ∧
      ⟪tokamakBField ψ 800 x₀, ∇ (axisymmetricScalarField ψ) x₀⟫ = 0 ∧
      ⟪tokamakEField ψ K x₀, tokamakBField ψ 800 x₀⟫ = 0 ∧
      pointwiseDiv (tokamakBField ψ 800) x₀ = 0 := by
  intro x₀ ψ K
  have hx0_coord : x₀ 0 = 6 / 5 := by simp [x₀, EuclideanSpace.basisFun_apply]
  have hx1_coord : x₀ 1 = 0 := by simp [x₀, EuclideanSpace.basisFun_apply]
  have hx2_coord : x₀ 2 = 0 := by simp [x₀, EuclideanSpace.basisFun_apply]
  have hrad : cylRadius x₀ = 6 / 5 := by
    rw [cylRadius_def, hx0_coord, hx1_coord, zero_pow two_ne_zero, add_zero,
      Real.sqrt_sq (by norm_num)]
  have hρ : cylRadius x₀ ≠ 0 := by rw [hrad]; norm_num
  have hdiff : DifferentiableAt ℝ ψ (cylCoords x₀) :=
    (contDiff_solovevFlux2 300 0 1 0).contDiffAt.differentiableAt (by simp)
  have hgrad_ne : ∇ (axisymmetricScalarField ψ) x₀ ≠ 0 := by
    rw [gradient_axisymmetricScalarField hρ hdiff]
    intro h0
    have hzr : ⟪cylBasisZ, cylBasisRho x₀⟫ = 0 := by rw [real_inner_comm, inner_cylBasisRho_z]
    have hd := congrArg (⟪·, cylBasisRho x₀⟫) h0
    rw [inner_zero_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_cylBasisRho_self hρ, hzr, mul_zero, add_zero, mul_one, cylCoords_apply, hrad,
      hx2_coord, partialRho_solovevFlux2] at hd
    norm_num at hd
  have hB_ne : tokamakBField ψ 800 x₀ ≠ 0 := by
    intro h0
    have hd := congrArg (⟪·, cylBasisPhi x₀⟫) h0
    rw [inner_zero_left, tokamakBField_def, axisymmetricPoloidalSwirlVelocity_def,
      inner_axisymmetricVecField_cylBasisPhi hρ, poloidalUPhi_def, cylCoords_apply, hrad] at hd
    norm_num at hd
  have hE_ne : tokamakEField ψ K x₀ ≠ 0 := by
    have hK : K ≠ 0 := by dsimp only [K]; norm_num
    rw [tokamakEField_eq_smul_grad hK hρ hdiff]
    have harg_pos : 0 < K * axisymmetricScalarField ψ x₀ := by
      rw [axisymmetricScalarField_apply, show ψ = solovevFlux2 300 0 1 0 from rfl,
        solovevFlux2_def, solovevFlux_def, hrad, hx2_coord]
      dsimp only [K]; norm_num
    have harg_lt : K * axisymmetricScalarField ψ x₀ < Real.pi / 2 := by
      rw [axisymmetricScalarField_apply, show ψ = solovevFlux2 300 0 1 0 from rfl,
        solovevFlux2_def, solovevFlux_def, hrad, hx2_coord]
      have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      dsimp only [K]; norm_num at *; linarith
    have hcos_pos : 0 < Real.cos (K * axisymmetricScalarField ψ x₀) :=
      Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr (div_pos Real.pi_pos two_pos)).trans harg_pos,
        harg_lt⟩
    exact smul_ne_zero (mul_ne_zero (by norm_num) hcos_pos.ne') hgrad_ne
  obtain ⟨hgs, _, hBp, hEB, hdiv⟩ := solovevTokamak_properties 300 0 1 0 800 K hρ
  exact ⟨hrad, by simpa [cylCoords_apply, hrad, hx2_coord] using hgs, hgrad_ne, hB_ne, hE_ne, hBp,
    hEB, hdiv⟩

end TokamakEquilibrium

end Papers.arxiv_2312_00730
