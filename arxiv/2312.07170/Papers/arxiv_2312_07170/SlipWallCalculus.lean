module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mirco Ciallella, Stephane Clain, Elena Gaburro, Mario Ricchiuto, "Very high order treatment of
embedded curved boundaries in compressible flows: ADER discontinuous Galerkin with a space-time
Reconstruction for Off-site data", arXiv:2312.07170, https://arxiv.org/abs/2312.07170. Original
paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Geometry.Euclidean.SignedDistance.Basic
public import Papers.arxiv_2312_07170.EulerModel

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# General Slip-Wall Calculus and Conservative-to-Slip Change of Variables

Formalization of the curved slip-wall boundary calculus (Section 4.2) and conservative-to-slip
change of variables (Section 5.3.1) from Ciallella et al. (arXiv:2312.07170).

## Main declarations

* Boundary frame & calculus: `planarCross`, `rot90CW`, `rot90CCW`, `levelSetNormal`,
  `levelSetTangent`, `dirDeriv`, `dirDerivVec`, `vorticity2D`, `levelSetCurvature`,
  `inner_fderiv_unit_eq_zero`, `fderiv_tangent_self_eq_curvature_smul_normal`,
  `levelSetCurvature_rot90CW_eq_neg_euclideanDiv`, `vorticity2D_gradient_eq_zero`.
* Euler momentum reduction: `euler_momentum_nonconservative`.
* Curved slip-wall conditions: `dirDeriv_pressure_normal_of_momentum`,
  `dirDeriv_pressure_normal_of_euler`, `dirDeriv_entropy_eq`, `dirDeriv_entropy_eq_zero_iff`,
  `vorticity2D_frame_rot90CW`, `vorticity2D_frame_rot90CCW`,
  `vorticity2D_eq_zero_iff_slip_rot90CW`, `dirDeriv_totalEnthalpy_eq`,
  `dirDeriv_totalEnthalpy_frame_eq`, `dirDeriv_totalEnthalpy_varying_frame_eq`,
  `slipWallConditions_iff_mixed`, `dirDeriv_tangentVel_of_totalEnthalpy`.
* Conservative-to-slip variables: `consToSlipVars`, `IsPhysicalSlipVars`, `slipVarsToCons`,
  `isPhysicalSlipVars_consToSlipVars_iff`, `slipVarsToCons_consToSlipVars`,
  `consToSlipVars_slipVarsToCons`, `isPhysical_slipVarsToCons`, `isPhysical_slipVarsToCons_iff`.
* Circular boundary witnesses: `sphereSignedDist_levelSetNormal`,
  `sphereSignedDist_levelSetTangent`, `sphereSignedDist_levelSetCurvature`,
  `airWitnessState_slipVars_roundTrip`, `circlePotentialVortexState_slipWall`.

## Source correspondence

Paper: `ms.tex` (Ciallella–Clain–Gaburro–Ricchiuto, 2023).
* Section 4.2 (lines 531–623), `\eqref{eq:slip1}`, `\eqref{eq:slip2}`, `\eqref{eq:slip3}`,
  `\eqref{eq:slip4}`, `\eqref{eq:slipeqv}`: Sections 1–3.
* Section 5.3.1 (lines 977–1004): Section 4.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2312_07170

open Filter
open scoped InnerProductSpace Topology

/-! ### Auxiliary 2D inner-product and calculus helpers -/

private lemma inner_eq_sum_two (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma norm_sq_eq_sum_two (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum_two]; ring

private lemma sq_add_sq_eq_one_of_norm_eq_one {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) :
    n 0 ^ 2 + n 1 ^ 2 = 1 := by
  have h := norm_sq_eq_sum_two n; rw [hn, one_pow] at h; exact h.symm

private lemma orthonormal_decomp_two {n τ : EuclideanSpace ℝ (Fin 2)}
    (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (hnt : ⟪n, τ⟫_ℝ = 0) (v : EuclideanSpace ℝ (Fin 2)) :
    v = ⟪v, n⟫_ℝ • n + ⟪v, τ⟫_ℝ • τ := by
  have hn' := sq_add_sq_eq_one_of_norm_eq_one hn
  have hτ' := sq_add_sq_eq_one_of_norm_eq_one hτ
  have hnt' : n 0 * τ 0 + n 1 * τ 1 = 0 := by simpa [inner_eq_sum_two] using hnt
  have hdet : (n 0 * τ 1 - n 1 * τ 0) ^ 2 = 1 := by
    linear_combination (τ 0 ^ 2 + τ 1 ^ 2) * hn' + hτ' - (n 0 * τ 0 + n 1 * τ 1) * hnt'
  have hcases : (τ 0 = -n 1 ∧ τ 1 = n 0) ∨ (τ 0 = n 1 ∧ τ 1 = -n 0) := by
    rcases sq_eq_one_iff.mp hdet with hd | hd
    · left; exact ⟨by linear_combination -τ 0 * hn' + n 0 * hnt' - n 1 * hd,
        by linear_combination -τ 1 * hn' + n 1 * hnt' + n 0 * hd⟩
    · right; exact ⟨by linear_combination -τ 0 * hn' + n 0 * hnt' - n 1 * hd,
        by linear_combination -τ 1 * hn' + n 1 * hnt' + n 0 * hd⟩
  rcases hcases with ⟨hτ0, hτ1⟩ | ⟨hτ0, hτ1⟩ <;>
    (ext i; fin_cases i <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, inner_eq_sum_two, hτ0, hτ1] <;>
      first | linear_combination -v 0 * hn' | linear_combination -v 1 * hn')

private lemma inner_orthonormal_eq_two {n τ : EuclideanSpace ℝ (Fin 2)}
    (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (hnt : ⟪n, τ⟫_ℝ = 0) (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = ⟪u, n⟫_ℝ * ⟪v, n⟫_ℝ + ⟪u, τ⟫_ℝ * ⟪v, τ⟫_ℝ := by
  conv_lhs => rw [orthonormal_decomp_two hn hτ hnt u]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm n v,
    real_inner_comm τ v]

private lemma norm_sq_orthonormal_eq_two {n τ : EuclideanSpace ℝ (Fin 2)}
    (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (hnt : ⟪n, τ⟫_ℝ = 0) (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = ⟪u, n⟫_ℝ ^ 2 + ⟪u, τ⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_orthonormal_eq_two hn hτ hnt u u, sq, sq]

private lemma differentiableAt_gradient_of_contDiffAt_two
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hφ : ContDiffAt ℝ 2 φ x) : DifferentiableAt ℝ (gradient φ) x :=
  (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.toLinearIsometry
    |>.toContinuousLinearMap).contDiff.contDiffAt.comp x
      (hφ.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero

private lemma fderiv_apply_pi4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → (Fin 4 → ℝ)} {x : E} (hg : DifferentiableAt ℝ g x) (v : E) (i : Fin 4) :
    fderiv ℝ g x v i = fderiv ℝ (fun y ↦ g y i) x v := by
  let p : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i
  have hp : HasFDerivAt (fun y ↦ g y i) (p.comp (fderiv ℝ g x)) x :=
    p.hasFDerivAt.comp x hg.hasFDerivAt
  rw [hp.fderiv]; rfl

private lemma deriv_apply_pi4 {g : ℝ → (Fin 4 → ℝ)} {t : ℝ}
    (hg : DifferentiableAt ℝ g t) (i : Fin 4) :
    deriv g t i = deriv (fun s ↦ g s i) t := by
  let p : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i
  have hp : HasDerivAt (fun s ↦ g s i) (p (deriv g t)) t :=
    p.hasFDerivAt.comp_hasDerivAt t hg.hasDerivAt
  rw [hp.deriv]; rfl

private lemma fderiv_apply_eucl2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → EuclideanSpace ℝ (Fin 2)} {x : E} (hg : DifferentiableAt ℝ g x) (v : E) (i : Fin 2) :
    fderiv ℝ g x v i = fderiv ℝ (fun y ↦ g y i) x v := by
  let p : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i
  have hp : HasFDerivAt (fun y ↦ g y i) (p.comp (fderiv ℝ g x)) x :=
    p.hasFDerivAt.comp x hg.hasFDerivAt
  rw [hp.fderiv]; rfl

private lemma deriv_apply_eucl2 {g : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hg : DifferentiableAt ℝ g t) (i : Fin 2) :
    deriv g t i = deriv (fun s ↦ g s i) t := by
  let p : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i
  have hp : HasDerivAt (fun s ↦ g s i) (p (deriv g t)) t :=
    p.hasFDerivAt.comp_hasDerivAt t hg.hasDerivAt
  rw [hp.deriv]; rfl

private lemma fderiv_mul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (v : E) :
    fderiv ℝ (fun y ↦ f y * g y) x v = fderiv ℝ f x v * g x + f x * fderiv ℝ g x v := by
  rw [(hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]; ring

private lemma differentiableAt_fun_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hg0 : g x ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ f y / g y) x := by
  simpa only [div_eq_mul_inv] using hf.fun_mul (hg.fun_inv hg0)

private lemma fderiv_div_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hg0 : g x ≠ 0) (v : E) :
    fderiv ℝ (fun y ↦ f y / g y) x v =
      (fderiv ℝ f x v * g x - f x * fderiv ℝ g x v) / g x ^ 2 := by
  have hinv : HasFDerivAt (fun y ↦ (g y)⁻¹) (-(g x ^ 2)⁻¹ • fderiv ℝ g x) x := by
    convert (hasDerivAt_inv hg0).comp_hasFDerivAt x hg.hasFDerivAt
    rfl
  rw [show (fun y ↦ f y / g y) = fun y ↦ f y * (g y)⁻¹ from funext fun _ ↦ div_eq_mul_inv _ _,
    (hf.hasFDerivAt.fun_mul hinv).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  field_simp [hg0]; ring

private lemma differentiableAt_velocity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : E → Fin 4 → ℝ} {x : E} (hU : DifferentiableAt ℝ U x) (hρ : U x 0 ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ velocity (U y)) x := by
  rw [differentiableAt_euclidean]
  intro i
  have h0 := (differentiableAt_pi.mp hU) 0
  have h1 := (differentiableAt_pi.mp hU) 1
  have h2 := (differentiableAt_pi.mp hU) 2
  fin_cases i
  · convert differentiableAt_fun_div h1 h0 hρ using 1; ext y; exact velocity_zero (U y)
  · convert differentiableAt_fun_div h2 h0 hρ using 1; ext y; exact velocity_one (U y)

private lemma differentiableAt_pressure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℝ) {U : E → Fin 4 → ℝ} {x : E} (hU : DifferentiableAt ℝ U x) (hρ : U x 0 ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ pressure γ (U y)) x := by
  have hp : (fun y ↦ pressure γ (U y)) =
      fun y ↦ (γ - 1) * (U y 3 - ((U y 1) ^ 2 + (U y 2) ^ 2) / (2 * U y 0)) := by
    ext y; rw [pressure_def, kineticEnergy_def]
  rw [hp]
  have h0 := (differentiableAt_pi.mp hU) 0
  have h1 := (differentiableAt_pi.mp hU) 1
  have h2 := (differentiableAt_pi.mp hU) 2
  have h3 := (differentiableAt_pi.mp hU) 3
  exact (h3.sub (differentiableAt_fun_div ((h1.pow 2).add (h2.pow 2))
    (h0.const_mul 2) (mul_ne_zero two_ne_zero hρ))).const_mul (γ - 1)

/-! ### 1. Orthonormal boundary frame, directional derivatives, vorticity, and curvature -/

section BoundaryFrame

/-- Two-dimensional scalar cross product $a \times b = a_0 b_1 - a_1 b_0$. -/
def planarCross (a b : EuclideanSpace ℝ (Fin 2)) : ℝ := a 0 * b 1 - a 1 * b 0

/-- Clockwise $90^\circ$ rotation $(n_1, -n_0)$ in $\mathbb{R}^2$, giving the tangent vector
$\boldsymbol{\tau}$ satisfying $\mathbf{n} \cdot \boldsymbol{\tau} = 0$ and
$\boldsymbol{\tau} \times \mathbf{n} = \|\mathbf{n}\|^2$. -/
def rot90CW (n : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![n 1, -n 0]

/-- Counterclockwise $90^\circ$ rotation $(-n_1, n_0)$ in $\mathbb{R}^2$, satisfying
$\mathbf{n} \cdot \boldsymbol{\tau} = 0$ and $\mathbf{n} \times \boldsymbol{\tau} =
\|\mathbf{n}\|^2$. -/
def rot90CCW (n : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-n 1, n 0]

/-- Unit normal vector field $\mathbf{n}(x) = \|\nabla\varphi(x)\|^{-1} \nabla\varphi(x)$ of a
level-set function $\varphi$. -/
def levelSetNormal (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  ‖gradient φ x‖⁻¹ • gradient φ x

/-- Unit tangent vector field $\boldsymbol{\tau}(x) = \mathrm{rot90CW}(\mathbf{n}(x))$ satisfying
$\mathbf{n} \cdot \boldsymbol{\tau} = 0$ and $\boldsymbol{\tau} \times \mathbf{n} = 1$ whenever
$\nabla\varphi(x) \ne 0$. -/
def levelSetTangent (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  rot90CW (levelSetNormal φ x)

/-- Scalar directional derivative $\partial_{\mathbf{v}} f(x) = Df(x)(\mathbf{v})$ on
$\mathbb{R}^2$. -/
def dirDeriv (f : EuclideanSpace ℝ (Fin 2) → ℝ) (v x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ f x v

/-- Vector directional derivative $\partial_{\mathbf{v}} F(x) = DF(x)(\mathbf{v})$ on
$\mathbb{R}^2$. -/
def dirDerivVec (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (v x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  fderiv ℝ F x v

/-- Two-dimensional scalar vorticity
$\omega(\mathbf{u})(x) = \partial_0 u_1(x) - \partial_1 u_0(x)$. -/
def vorticity2D (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ (fun y ↦ u y 1) x (EuclideanSpace.single 0 1) -
    fderiv ℝ (fun y ↦ u y 0) x (EuclideanSpace.single 1 1)

/-- Signed curvature $k(x) = \langle D\boldsymbol{\tau}(x)(\boldsymbol{\tau}(x)), \mathbf{n}(x)
\rangle$ relative to a frame $(\mathbf{n}, \boldsymbol{\tau})$. -/
def levelSetCurvature (n τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪fderiv ℝ τ x (τ x), n x⟫_ℝ

section API
variable (a b n : EuclideanSpace ℝ (Fin 2)) (c : ℝ)
variable (φ f : EuclideanSpace ℝ (Fin 2) → ℝ)
variable (F u nF τF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
variable (v x : EuclideanSpace ℝ (Fin 2))

theorem planarCross_def : planarCross a b = a 0 * b 1 - a 1 * b 0 := rfl
@[simp, grind =] theorem planarCross_self : planarCross a a = 0 := by
  rw [planarCross_def]; ring
/-- Antisymmetry of the 2D scalar cross product. -/
theorem planarCross_swap : planarCross a b = -planarCross b a := by
  rw [planarCross_def, planarCross_def]; ring

theorem rot90CW_def : rot90CW n = WithLp.toLp 2 ![n 1, -n 0] := rfl
@[simp, grind =] theorem rot90CW_zero : rot90CW n 0 = n 1 := rfl
@[simp, grind =] theorem rot90CW_one : rot90CW n 1 = -n 0 := rfl
/-- Additivity of clockwise $90^\circ$ rotation `rot90CW`. -/
theorem rot90CW_add : rot90CW (a + b) = rot90CW a + rot90CW b := by
  ext i; fin_cases i <;> simp [rot90CW_def]; ring
/-- Negation compatibility of `rot90CW`. -/
theorem rot90CW_neg : rot90CW (-n) = -rot90CW n := by
  ext i; fin_cases i <;> simp [rot90CW_def]
/-- Scalar homogeneity of `rot90CW`. -/
theorem rot90CW_smul : rot90CW (c • n) = c • rot90CW n := by
  ext i; fin_cases i <;> simp [rot90CW_def]
@[simp, grind =] theorem inner_rot90CW_right : ⟪n, rot90CW n⟫_ℝ = 0 := by
  rw [inner_eq_sum_two, rot90CW_zero, rot90CW_one]; ring
@[simp, grind =] theorem inner_rot90CW_left : ⟪rot90CW n, n⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_rot90CW_right]
@[simp, grind =] theorem norm_rot90CW : ‖rot90CW n‖ = ‖n‖ := by
  apply sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp
  rw [norm_sq_eq_sum_two, norm_sq_eq_sum_two, rot90CW_zero, rot90CW_one]; ring
/-- Cross-product identity `planarCross (rot90CW n) n = ‖n‖ ^ 2`. -/
theorem planarCross_rot90CW : planarCross (rot90CW n) n = ‖n‖ ^ 2 := by
  rw [planarCross_def, rot90CW_zero, rot90CW_one, norm_sq_eq_sum_two]; ring
@[simp, grind =] theorem rot90CW_rot90CW : rot90CW (rot90CW n) = -n := by
  ext i; fin_cases i <;> simp

theorem rot90CCW_def : rot90CCW n = WithLp.toLp 2 ![-n 1, n 0] := rfl
@[simp, grind =] theorem rot90CCW_zero : rot90CCW n 0 = -n 1 := rfl
@[simp, grind =] theorem rot90CCW_one : rot90CCW n 1 = n 0 := rfl
/-- Relation between counterclockwise and clockwise $90^\circ$ rotations. -/
theorem rot90CCW_eq_neg_rot90CW : rot90CCW n = -rot90CW n := by
  ext i; fin_cases i <;> simp
@[simp, grind =] theorem inner_rot90CCW_right : ⟪n, rot90CCW n⟫_ℝ = 0 := by
  rw [rot90CCW_eq_neg_rot90CW, inner_neg_right, inner_rot90CW_right, neg_zero]
@[simp, grind =] theorem inner_rot90CCW_left : ⟪rot90CCW n, n⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_rot90CCW_right]
@[simp, grind =] theorem norm_rot90CCW : ‖rot90CCW n‖ = ‖n‖ := by
  rw [rot90CCW_eq_neg_rot90CW, norm_neg, norm_rot90CW]
/-- Cross-product identity `planarCross n (rot90CCW n) = ‖n‖ ^ 2`. -/
theorem planarCross_rot90CCW : planarCross n (rot90CCW n) = ‖n‖ ^ 2 := by
  rw [planarCross_def, rot90CCW_zero, rot90CCW_one, norm_sq_eq_sum_two]; ring
@[simp, grind =] theorem rot90CW_rot90CCW : rot90CW (rot90CCW n) = n := by
  rw [rot90CCW_eq_neg_rot90CW, rot90CW_neg, rot90CW_rot90CW, neg_neg]
@[simp, grind =] theorem rot90CCW_rot90CW : rot90CCW (rot90CW n) = n := by
  rw [rot90CCW_eq_neg_rot90CW, rot90CW_rot90CW, neg_neg]

theorem levelSetNormal_def : levelSetNormal φ x = ‖gradient φ x‖⁻¹ • gradient φ x := rfl
theorem levelSetTangent_def : levelSetTangent φ x = rot90CW (levelSetNormal φ x) := rfl
@[simp, grind =] theorem inner_levelSetNormal_levelSetTangent :
    ⟪levelSetNormal φ x, levelSetTangent φ x⟫_ℝ = 0 := by
  rw [levelSetTangent_def, inner_rot90CW_right]

theorem dirDeriv_def : dirDeriv f v x = fderiv ℝ f x v := rfl
theorem dirDerivVec_def : dirDerivVec F v x = fderiv ℝ F x v := rfl
theorem vorticity2D_def :
    vorticity2D u x =
      fderiv ℝ (fun y ↦ u y 1) x (EuclideanSpace.single 0 1) -
        fderiv ℝ (fun y ↦ u y 0) x (EuclideanSpace.single 1 1) := rfl
theorem levelSetCurvature_def :
    levelSetCurvature nF τF x = ⟪fderiv ℝ τF x (τF x), nF x⟫_ℝ := rfl
end API

private def rot90CWLinearIsometry :
    EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun := rot90CW
  map_add' := rot90CW_add
  map_smul' := fun c x ↦ rot90CW_smul x c
  norm_map' := norm_rot90CW

private lemma differentiableAt_rot90CW_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : E → EuclideanSpace ℝ (Fin 2)} {x : E} (hn : DifferentiableAt ℝ n x) :
    DifferentiableAt ℝ (rot90CW ∘ n) x :=
  rot90CWLinearIsometry.toContinuousLinearMap.differentiableAt.comp x hn

private lemma fderiv_rot90CW_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : E → EuclideanSpace ℝ (Fin 2)} {x : E} (hn : DifferentiableAt ℝ n x) (v : E) :
    fderiv ℝ (rot90CW ∘ n) x v = rot90CW (fderiv ℝ n x v) := by
  have hfd := rot90CWLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp x hn.hasFDerivAt
  change fderiv ℝ (⇑rot90CWLinearIsometry.toContinuousLinearMap ∘ n) x v = _
  rw [hfd.fderiv]; rfl

private lemma differentiableAt_rot90CCW_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : E → EuclideanSpace ℝ (Fin 2)} {x : E} (hn : DifferentiableAt ℝ n x) :
    DifferentiableAt ℝ (rot90CCW ∘ n) x := by
  rw [show rot90CCW ∘ n = fun y ↦ -rot90CW (n y) from funext fun y ↦ rot90CCW_eq_neg_rot90CW _]
  exact (differentiableAt_rot90CW_comp hn).neg

private lemma fderiv_rot90CCW_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : E → EuclideanSpace ℝ (Fin 2)} {x : E} (hn : DifferentiableAt ℝ n x) (v : E) :
    fderiv ℝ (rot90CCW ∘ n) x v = rot90CCW (fderiv ℝ n x v) := by
  rw [show rot90CCW ∘ n = fun y ↦ -(rot90CW ∘ n) y from funext fun y ↦ rot90CCW_eq_neg_rot90CW _]
  rw [fderiv_fun_neg, neg_apply, fderiv_rot90CW_comp hn v, rot90CCW_eq_neg_rot90CW]

/-- Whenever $\nabla\varphi(x) \ne 0$, `levelSetNormal φ x` has unit norm. -/
theorem norm_levelSetNormal {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (h : gradient φ x ≠ 0) : ‖levelSetNormal φ x‖ = 1 := by
  rw [levelSetNormal_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

/-- Whenever $\nabla\varphi(x) \ne 0$, `levelSetTangent φ x` has unit norm. -/
theorem norm_levelSetTangent {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (h : gradient φ x ≠ 0) : ‖levelSetTangent φ x‖ = 1 := by
  rw [levelSetTangent_def, norm_rot90CW, norm_levelSetNormal h]

/-- Whenever $\nabla\varphi(x) \ne 0$, `planarCross (levelSetTangent φ x) (levelSetNormal φ x) = 1`,
matching $\boldsymbol{\tau} \times \mathbf{n} = 1$. -/
theorem planarCross_levelSetTangent_levelSetNormal {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (h : gradient φ x ≠ 0) :
    planarCross (levelSetTangent φ x) (levelSetNormal φ x) = 1 := by
  rw [levelSetTangent_def, planarCross_rot90CW, norm_levelSetNormal h, one_pow]

/-- When $\|\nabla\varphi(x)\| = 1$, `levelSetNormal φ x` coincides with $\nabla\varphi(x)$. -/
theorem levelSetNormal_eq_gradient {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (h : ‖gradient φ x‖ = 1) :
    levelSetNormal φ x = gradient φ x := by
  rw [levelSetNormal_def, h, inv_one, one_smul]

/-- On any eikonal region for $\varphi$, `levelSetNormal φ x = gradient φ x`. -/
theorem levelSetNormal_eq_gradient_of_isEikonalOn {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (heik : EuclideanGeometry.IsEikonalOn φ Ω)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω) :
    levelSetNormal φ x = gradient φ x :=
  levelSetNormal_eq_gradient ((EuclideanGeometry.isEikonalOn_iff.mp heik).2 x hx)

/-- Directional derivative equals the inner product with the gradient:
$\partial_{\mathbf{v}} f(x) = \langle \nabla f(x), \mathbf{v} \rangle$. -/
theorem dirDeriv_eq_inner_gradient (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (v x : EuclideanSpace ℝ (Fin 2)) :
    dirDeriv f v x = ⟪gradient f x, v⟫_ℝ := by
  rw [dirDeriv_def, ← InnerProductSpace.toDual_apply_apply, toDual_gradient]

/-- Linearity of `dirDeriv` in the direction vector. -/
theorem dirDeriv_linear_dir (f : EuclideanSpace ℝ (Fin 2) → ℝ) (a b : ℝ)
    (v w x : EuclideanSpace ℝ (Fin 2)) :
    dirDeriv f (a • v + b • w) x = a * dirDeriv f v x + b * dirDeriv f w x := by
  simp only [dirDeriv_def, map_add, map_smul, smul_eq_mul]

/-- Product-rule formula for 2D scalar vorticity of a scalar-times-vector field $f \mathbf{F}$:
$\omega(f \mathbf{F})(x) = \partial_{\mathrm{rot90CW}(\mathbf{F}(x))} f(x) +
f(x) \omega(\mathbf{F})(x)$. -/
theorem vorticity2D_smul_eq {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f x) (hF : DifferentiableAt ℝ F x) :
    vorticity2D (fun y ↦ f y • F y) x =
      dirDeriv f (rot90CW (F x)) x + f x * vorticity2D F x := by
  have hF0 := (differentiableAt_euclidean.mp hF) 0
  have hF1 := (differentiableAt_euclidean.mp hF) 1
  have hrot : rot90CW (F x) =
      F x 1 • EuclideanSpace.single 0 (1 : ℝ) + (-F x 0) • EuclideanSpace.single 1 (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  rw [vorticity2D_def,
    show (fun y ↦ (f y • F y) 1) = (fun y ↦ f y * F y 1) from rfl,
    show (fun y ↦ (f y • F y) 0) = (fun y ↦ f y * F y 0) from rfl,
    fderiv_mul_apply hf hF1, fderiv_mul_apply hf hF0, hrot, dirDeriv_linear_dir,
    dirDeriv_def, dirDeriv_def, vorticity2D_def]
  ring

/-- Additivity of 2D scalar vorticity for differentiable vector fields. -/
theorem vorticity2D_add {F G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    vorticity2D (fun y ↦ F y + G y) x = vorticity2D F x + vorticity2D G x := by
  have hF0 := (differentiableAt_euclidean.mp hF) 0
  have hF1 := (differentiableAt_euclidean.mp hF) 1
  have hG0 := (differentiableAt_euclidean.mp hG) 0
  have hG1 := (differentiableAt_euclidean.mp hG) 1
  rw [vorticity2D_def,
    show (fun y ↦ (F y + G y) 1) = (fun y ↦ F y 1 + G y 1) from rfl,
    show (fun y ↦ (F y + G y) 0) = (fun y ↦ F y 0 + G y 0) from rfl,
    fderiv_fun_add hF1 hG1, fderiv_fun_add hF0 hG0]
  simp only [add_apply, vorticity2D_def]; ring

/-- Every $C^2$ gradient field on $\mathbb{R}^2$ is irrotational: $\omega(\nabla \varphi)(x) = 0$.
-/
theorem vorticity2D_gradient_eq_zero {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hφ : ContDiffAt ℝ 2 φ x) :
    vorticity2D (gradient φ) x = 0 := by
  have hsymm := EuclideanGeometry.euclideanHessian_isSymm hφ
  have h10 : EuclideanGeometry.euclideanHessian φ x 1 0 =
      EuclideanGeometry.euclideanHessian φ x 0 1 := by
    rw [← Matrix.transpose_apply (EuclideanGeometry.euclideanHessian φ x) 0 1, hsymm.eq]
  rw [EuclideanGeometry.euclideanHessian_apply, EuclideanGeometry.euclideanHessian_apply] at h10
  rw [vorticity2D_def, h10, sub_self]

/-- Frenet–Serret orthogonality: if $\boldsymbol{\tau}$ is differentiable at $x$ and has unit
norm on a neighborhood $s$ of $x$, then $\langle D\boldsymbol{\tau}(x)(v), \boldsymbol{\tau}(x)
\rangle = 0$ for every direction $v$. -/
theorem inner_fderiv_unit_eq_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {τ : E → F} {s : Set E} {x : E}
    (hτ : DifferentiableAt ℝ τ x) (hs : s ∈ 𝓝 x) (hunit : ∀ y ∈ s, ‖τ y‖ = 1) (v : E) :
    ⟪fderiv ℝ τ x v, τ x⟫_ℝ = 0 := by
  have hsq : (fun y ↦ ‖τ y‖ ^ 2) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hs] with y hy; rw [hunit y hy, one_pow]
  have hderiv_zero : fderiv ℝ (fun y ↦ ‖τ y‖ ^ 2) x = 0 := by
    rw [hsq.fderiv_eq, fderiv_const_apply]
  have heval : (2 • (innerSL ℝ (τ x)).comp (fderiv ℝ τ x)) v = 0 := by
    rw [← hτ.hasFDerivAt.norm_sq.fderiv, hderiv_zero]; rfl
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, nsmul_eq_mul,
    Nat.cast_ofNat] at heval
  rw [real_inner_comm]; linarith

/-- Frenet–Serret directional identity (`ms.tex`, line 568): when $\boldsymbol{\tau}$ is
differentiable at $x$ with unit norm on a neighborhood $s$ of $x$ and $(\mathbf{n}(x),
\boldsymbol{\tau}(x))$ is orthonormal, $D\boldsymbol{\tau}(x)(\boldsymbol{\tau}(x)) =
k(x)\,\mathbf{n}(x)$. -/
theorem fderiv_tangent_self_eq_curvature_smul_normal
    {n τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {s : Set (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 2)}
    (hτ : DifferentiableAt ℝ τ x) (hs : s ∈ 𝓝 x) (hunit : ∀ y ∈ s, ‖τ y‖ = 1)
    (hnx : ‖n x‖ = 1) (hntx : ⟪n x, τ x⟫_ℝ = 0) :
    fderiv ℝ τ x (τ x) = levelSetCurvature n τ x • n x := by
  have hτx : ‖τ x‖ = 1 := hunit x (mem_of_mem_nhds hs)
  have horth := inner_fderiv_unit_eq_zero hτ hs hunit (τ x)
  conv_lhs => rw [orthonormal_decomp_two hnx hτx hntx (fderiv ℝ τ x (τ x))]
  rw [horth, zero_smul, add_zero, levelSetCurvature_def]

/-- Signed curvature identity $k(x) = -\mathrm{div}\,\mathbf{n}(x)$ when
$\boldsymbol{\tau} = \mathrm{rot90CW} \circ \mathbf{n}$ and $\mathbf{n}$ is differentiable at $x$
with unit norm on an open neighborhood $U$. -/
theorem levelSetCurvature_rot90CW_eq_neg_euclideanDiv
    {n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {U : Set (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 2)}
    (hU : IsOpen U) (hx : x ∈ U) (hn : DifferentiableAt ℝ n x) (hunit : ∀ y ∈ U, ‖n y‖ = 1) :
    levelSetCurvature n (rot90CW ∘ n) x = -EuclideanGeometry.euclideanDiv n x := by
  have hs := hU.mem_nhds hx
  have hn' := sq_add_sq_eq_one_of_norm_eq_one (hunit x hx)
  have hperp : ∀ i : Fin 2, n x 0 * fderiv ℝ (fun y ↦ n y 0) x (EuclideanSpace.single i 1) +
      n x 1 * fderiv ℝ (fun y ↦ n y 1) x (EuclideanSpace.single i 1) = 0 := fun i ↦ by
    have h := inner_fderiv_unit_eq_zero hn hs hunit (EuclideanSpace.single i 1)
    rw [inner_eq_sum_two, fderiv_apply_eucl2 hn _ 0, fderiv_apply_eucl2 hn _ 1] at h
    linarith
  have hτ_decomp : (rot90CW ∘ n) x =
      n x 1 • EuclideanSpace.single 0 (1 : ℝ) + (-n x 0) • EuclideanSpace.single 1 (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  rw [levelSetCurvature_def, fderiv_rot90CW_comp hn, hτ_decomp, map_add, map_smul, map_smul,
    inner_eq_sum_two, rot90CW_zero, rot90CW_one, PiLp.add_apply, PiLp.add_apply,
    PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, fderiv_apply_eucl2 hn _ 0, fderiv_apply_eucl2 hn _ 1,
    fderiv_apply_eucl2 hn _ 0, fderiv_apply_eucl2 hn _ 1, EuclideanGeometry.euclideanDiv_def,
    Fin.sum_univ_two]
  linear_combination
    -(fderiv ℝ (fun y ↦ n y 0) x (EuclideanSpace.single 0 1) +
      fderiv ℝ (fun y ↦ n y 1) x (EuclideanSpace.single 1 1)) * hn' +
    n x 0 * hperp 0 + n x 1 * hperp 1

/-- Signed curvature identity $k(x) = -\mathrm{div}\,\mathbf{n}(x)$ also holds for
$\boldsymbol{\tau} = \mathrm{rot90CCW} \circ \mathbf{n}$ when $\mathbf{n}$ has unit norm on an
open neighborhood $U$. -/
theorem levelSetCurvature_rot90CCW_eq_neg_euclideanDiv
    {n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {U : Set (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 2)}
    (hU : IsOpen U) (hx : x ∈ U) (hn : DifferentiableAt ℝ n x) (hunit : ∀ y ∈ U, ‖n y‖ = 1) :
    levelSetCurvature n (rot90CCW ∘ n) x = -EuclideanGeometry.euclideanDiv n x := by
  have heq : levelSetCurvature n (rot90CCW ∘ n) x = levelSetCurvature n (rot90CW ∘ n) x := by
    rw [levelSetCurvature_def, levelSetCurvature_def,
      fderiv_rot90CCW_comp hn, fderiv_rot90CW_comp hn]
    change ⟪rot90CCW (fderiv ℝ n x (rot90CCW (n x))), n x⟫_ℝ =
      ⟪rot90CW (fderiv ℝ n x (rot90CW (n x))), n x⟫_ℝ
    simp_rw [rot90CCW_eq_neg_rot90CW]; rw [map_neg, rot90CW_neg, neg_neg]
  rw [heq]
  exact levelSetCurvature_rot90CW_eq_neg_euclideanDiv hU hx hn hunit

end BoundaryFrame

/-! ### 2. Conservative-to-nonconservative Euler momentum reduction -/

section MomentumReduction

private lemma momentum_div_rho_fderiv {U : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hU : DifferentiableAt ℝ U x) (hρ : U x 0 ≠ 0)
    (j k : Fin 4) (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y ↦ U y j * U y k / U y 0) x v =
      (U x j / U x 0) * fderiv ℝ (fun y ↦ U y k) x v +
        (U x k / U x 0) * fderiv ℝ (fun y ↦ U y j) x v -
        (U x j / U x 0) * (U x k / U x 0) * fderiv ℝ (fun y ↦ U y 0) x v := by
  have h0 := (differentiableAt_pi.mp hU) 0
  have hj := (differentiableAt_pi.mp hU) j
  have hk := (differentiableAt_pi.mp hU) k
  rw [fderiv_div_apply (hj.fun_mul hk) h0 hρ v, fderiv_mul_apply hj hk v]
  field_simp [hρ]; ring

/-- Non-conservative 2D Euler momentum equation (`ms.tex`, line 546):
$\rho (\partial_t \mathbf{u} + (\mathbf{u} \cdot \nabla)\mathbf{u}) + \nabla p = 0$,
derived from the conservative 2D Euler PDE `SatisfiesEuler2DAt γ U (fun _ _ ↦ 0) t x` when
$\rho(t, x) \ne 0$ and $U(t, \cdot)$ is differentiable at $x$. -/
theorem euler_momentum_nonconservative {γ : ℝ}
    {U : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hPDE : SatisfiesEuler2DAt γ U (fun _ _ ↦ 0) t x)
    (hUx : DifferentiableAt ℝ (U t) x) (hρ : U t x 0 ≠ 0) :
    U t x 0 • (deriv (fun s ↦ velocity (U s x)) t +
      fderiv ℝ (fun y ↦ velocity (U t y)) x (velocity (U t x))) +
      gradient (fun y ↦ pressure γ (U t y)) x = 0 := by
  rcases (satisfiesEuler2DAt_iff γ U (fun _ _ ↦ 0) t x).mp hPDE with
    ⟨hUt, hFx_diff, hFy_diff, hpde⟩
  have hut := differentiableAt_velocity hUt hρ
  have hux := differentiableAt_velocity hUx hρ
  have hp_diff := differentiableAt_pressure γ hUx hρ
  have ht0 := (differentiableAt_pi.mp hUt) 0
  have hx0 := (differentiableAt_pi.mp hUx) 0
  have hx1 := (differentiableAt_pi.mp hUx) 1
  have hx2 := (differentiableAt_pi.mp hUx) 2
  have hcont : deriv (fun s ↦ U s x 0) t +
      fderiv ℝ (fun y ↦ U t y 1) x (EuclideanSpace.single 0 1) +
      fderiv ℝ (fun y ↦ U t y 2) x (EuclideanSpace.single 1 1) = 0 := by
    have h0 := congr_fun hpde 0
    simp only [Pi.add_apply, Pi.zero_apply, deriv_apply_pi4 hUt 0,
      fderiv_apply_pi4 hFx_diff _ 0, fderiv_apply_pi4 hFy_diff _ 0] at h0
    simpa only [eulerFluxX_zero, eulerFluxY_zero] using h0
  have hfx1 : fderiv ℝ (fun y ↦ eulerFluxX γ (U t y) 1) x (EuclideanSpace.single 0 1) =
      fderiv ℝ (fun y ↦ U t y 1 * U t y 1 / U t y 0) x (EuclideanSpace.single 0 1) +
        fderiv ℝ (fun y ↦ pressure γ (U t y)) x (EuclideanSpace.single 0 1) := by
    have hfun : (fun y ↦ eulerFluxX γ (U t y) 1) =
        fun y ↦ U t y 1 * U t y 1 / U t y 0 + pressure γ (U t y) := by
      ext y; rw [eulerFluxX_one]
    rw [hfun, fderiv_fun_add (differentiableAt_fun_div (hx1.fun_mul hx1) hx0 hρ) hp_diff]; rfl
  have hfy2 : fderiv ℝ (fun y ↦ eulerFluxY γ (U t y) 2) x (EuclideanSpace.single 1 1) =
      fderiv ℝ (fun y ↦ U t y 2 * U t y 2 / U t y 0) x (EuclideanSpace.single 1 1) +
        fderiv ℝ (fun y ↦ pressure γ (U t y)) x (EuclideanSpace.single 1 1) := by
    have hfun : (fun y ↦ eulerFluxY γ (U t y) 2) =
        fun y ↦ U t y 2 * U t y 2 / U t y 0 + pressure γ (U t y) := by
      ext y; rw [eulerFluxY_two]
    rw [hfun, fderiv_fun_add (differentiableAt_fun_div (hx2.fun_mul hx2) hx0 hρ) hp_diff]; rfl
  have hu_decomp : velocity (U t x) =
      (U t x 1 / U t x 0) • EuclideanSpace.single 0 (1 : ℝ) +
        (U t x 2 / U t x 0) • EuclideanSpace.single 1 (1 : ℝ) := by
    ext i; fin_cases i <;> simp [velocity_zero, velocity_one]
  have hgrad_apply : ∀ i : Fin 2, gradient (fun y ↦ pressure γ (U t y)) x i =
      fderiv ℝ (fun y ↦ pressure γ (U t y)) x (EuclideanSpace.single i 1) := fun i ↦ by
    rw [← EuclideanGeometry.inner_stdBasisVec_right, ← dirDeriv_eq_inner_gradient, dirDeriv_def,
      EuclideanGeometry.stdBasisVec_def]
  have hcomp : ∀ (j : Fin 2) (k : Fin 4),
      DifferentiableAt ℝ (fun y ↦ U t y k) x →
      (fun s ↦ velocity (U s x) j) = (fun s ↦ U s x k / U s x 0) →
      (fun y ↦ velocity (U t y) j) = (fun y ↦ U t y k / U t y 0) →
      deriv (fun s ↦ U s x k) t +
        (fderiv ℝ (fun y ↦ U t y 1 * U t y k / U t y 0) x (EuclideanSpace.single 0 1) +
          fderiv ℝ (fun y ↦ U t y 2 * U t y k / U t y 0) x (EuclideanSpace.single 1 1) +
          fderiv ℝ (fun y ↦ pressure γ (U t y)) x (EuclideanSpace.single j 1)) = 0 →
      (U t x 0 • (deriv (fun s ↦ velocity (U s x)) t +
        fderiv ℝ (fun y ↦ velocity (U t y)) x (velocity (U t x))) +
        gradient (fun y ↦ pressure γ (U t y)) x) j = 0 := by
    intro j k hxk hvs hvy heq
    have htk := (differentiableAt_pi.mp hUt) k
    have hdt : U t x 0 * deriv (fun s ↦ U s x k / U s x 0) t =
        deriv (fun s ↦ U s x k) t - (U t x k / U t x 0) * deriv (fun s ↦ U s x 0) t := by
      rw [deriv_fun_div htk ht0 hρ]; field_simp [hρ]
    have hdx : ∀ v, U t x 0 * fderiv ℝ (fun y ↦ U t y k / U t y 0) x v =
        fderiv ℝ (fun y ↦ U t y k) x v -
          (U t x k / U t x 0) * fderiv ℝ (fun y ↦ U t y 0) x v := fun v ↦ by
      rw [fderiv_div_apply hxk hx0 hρ v]; field_simp [hρ]
    rw [momentum_div_rho_fderiv hUx hρ 1 k, momentum_div_rho_fderiv hUx hρ 2 k] at heq
    rw [hu_decomp, map_add, map_smul, map_smul]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, deriv_apply_eucl2 hut j,
      fderiv_apply_eucl2 hux _ j, hgrad_apply j, hvy, hvs, mul_add]
    linear_combination heq - (U t x k / U t x 0) * hcont + hdt +
      (U t x 1 / U t x 0) * hdx (EuclideanSpace.single 0 1) +
      (U t x 2 / U t x 0) * hdx (EuclideanSpace.single 1 1)
  ext i; fin_cases i
  · have hm1 := congr_fun hpde 1
    simp only [Pi.add_apply, Pi.zero_apply, deriv_apply_pi4 hUt 1,
      fderiv_apply_pi4 hFx_diff _ 1, fderiv_apply_pi4 hFy_diff _ 1] at hm1
    have hfy1 : (fun y ↦ eulerFluxY γ (U t y) 1) = fun y ↦ U t y 2 * U t y 1 / U t y 0 := by
      ext y; rw [eulerFluxY_one]
    rw [hfx1, hfy1] at hm1
    exact hcomp 0 1 hx1 (funext fun s ↦ velocity_zero _) (funext fun y ↦ velocity_zero _)
      (by linarith)
  · have hm2 := congr_fun hpde 2
    simp only [Pi.add_apply, Pi.zero_apply, deriv_apply_pi4 hUt 2,
      fderiv_apply_pi4 hFx_diff _ 2, fderiv_apply_pi4 hFy_diff _ 2] at hm2
    have hfx2 : (fun y ↦ eulerFluxX γ (U t y) 2) = fun y ↦ U t y 1 * U t y 2 / U t y 0 := by
      ext y; rw [eulerFluxX_two]
    rw [hfx2, hfy2] at hm2
    exact hcomp 1 2 hx2 (funext fun s ↦ velocity_one _) (funext fun y ↦ velocity_one _)
      (by linarith)

end MomentumReduction

/-! ### 3. General curved slip-wall conditions and equivalence -/

section SlipWallConditions

/-- Normal pressure-gradient slip-wall condition (`\eqref{eq:slip2}`, line 572):
$\partial_n p = -\rho u_\tau^2 k$, derived from the non-conservative Euler momentum equation and
static-wall tangential flow conditions. -/
theorem dirDeriv_pressure_normal_of_momentum {γ : ℝ}
    {U : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ}
    {n τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {s : Set (EuclideanSpace ℝ (Fin 2))} {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hmom : U t x 0 • (deriv (fun r ↦ velocity (U r x)) t +
        fderiv ℝ (fun y ↦ velocity (U t y)) x (velocity (U t x))) +
      gradient (fun y ↦ pressure γ (U t y)) x = 0)
    (hUt : DifferentiableAt ℝ (fun r ↦ U r x) t) (hUx : DifferentiableAt ℝ (U t) x)
    (hρ : U t x 0 ≠ 0) (hn_diff : DifferentiableAt ℝ n x) (hτ_diff : DifferentiableAt ℝ τ x)
    (hs : s ∈ 𝓝 x) (hnt_nhds : ∀ y ∈ s, ⟪n y, τ y⟫_ℝ = 0)
    (hnx : ‖n x‖ = 1) (hτx : ‖τ x‖ = 1)
    (hun : ⟪velocity (U t x), n x⟫_ℝ = 0)
    (hdun_t : deriv (fun r ↦ ⟪velocity (U r x), n x⟫_ℝ) t = 0)
    (hdun_tau : fderiv ℝ (fun y ↦ ⟪velocity (U t y), n y⟫_ℝ) x (τ x) = 0) :
    dirDeriv (fun y ↦ pressure γ (U t y)) (n x) x =
      -(U t x 0) * (⟪velocity (U t x), τ x⟫_ℝ) ^ 2 * levelSetCurvature n τ x := by
  have hut := differentiableAt_velocity hUt hρ
  have hux := differentiableAt_velocity hUx hρ
  have hntx := hnt_nhds x (mem_of_mem_nhds hs)
  have hu_tan : velocity (U t x) = ⟪velocity (U t x), τ x⟫_ℝ • τ x := by
    conv_lhs => rw [orthonormal_decomp_two hnx hτx hntx (velocity (U t x))]
    rw [hun, zero_smul, zero_add]
  have hnt_deriv : fderiv ℝ (fun y ↦ ⟪n y, τ y⟫_ℝ) x (τ x) = 0 := by
    have hev : (fun y ↦ ⟪n y, τ y⟫_ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hs] with y hy; exact hnt_nhds y hy
    rw [hev.fderiv_eq, fderiv_const_apply]; rfl
  rw [fderiv_inner_apply ℝ hn_diff hτ_diff (τ x)] at hnt_deriv
  have hk_eq : ⟪τ x, fderiv ℝ n x (τ x)⟫_ℝ = -levelSetCurvature n τ x := by
    rw [levelSetCurvature_def]
    rw [real_inner_comm (fderiv ℝ n x (τ x)) (τ x), real_inner_comm (n x) (fderiv ℝ τ x (τ x))]
    linarith
  have hdun_tau' := hdun_tau
  rw [fderiv_inner_apply ℝ hux hn_diff (τ x), hu_tan, real_inner_smul_left, hk_eq] at hdun_tau'
  have hconv : ⟪fderiv ℝ (fun y ↦ velocity (U t y)) x (velocity (U t x)), n x⟫_ℝ =
      ⟪velocity (U t x), τ x⟫_ℝ ^ 2 * levelSetCurvature n τ x := by
    conv_lhs => rw [hu_tan]
    rw [map_smul, real_inner_smul_left]
    linear_combination ⟪velocity (U t x), τ x⟫_ℝ * hdun_tau'
  have hdt : ⟪deriv (fun r ↦ velocity (U r x)) t, n x⟫_ℝ = 0 := by
    have hd := deriv_inner_apply ℝ hut (differentiableAt_const (c := n x))
    rw [deriv_const, inner_zero_right, zero_add] at hd
    rw [← hd, hdun_t]
  have hproj := congr_arg (fun w ↦ ⟪w, n x⟫_ℝ) hmom
  simp only [inner_add_left, inner_zero_left, real_inner_smul_left] at hproj
  rw [hdt, zero_add, hconv, ← dirDeriv_eq_inner_gradient] at hproj
  linarith

/-- Normal pressure-gradient slip-wall condition (`\eqref{eq:slip2}`, line 572) derived directly
from `SatisfiesEuler2DAt γ U (fun _ _ ↦ 0) t x`. -/
theorem dirDeriv_pressure_normal_of_euler {γ : ℝ}
    {U : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ}
    {n τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {s : Set (EuclideanSpace ℝ (Fin 2))} {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hPDE : SatisfiesEuler2DAt γ U (fun _ _ ↦ 0) t x)
    (hUx : DifferentiableAt ℝ (U t) x) (hρ : U t x 0 ≠ 0)
    (hn_diff : DifferentiableAt ℝ n x) (hτ_diff : DifferentiableAt ℝ τ x)
    (hs : s ∈ 𝓝 x) (hnt_nhds : ∀ y ∈ s, ⟪n y, τ y⟫_ℝ = 0)
    (hnx : ‖n x‖ = 1) (hτx : ‖τ x‖ = 1)
    (hun : ⟪velocity (U t x), n x⟫_ℝ = 0)
    (hdun_t : deriv (fun r ↦ ⟪velocity (U r x), n x⟫_ℝ) t = 0)
    (hdun_tau : fderiv ℝ (fun y ↦ ⟪velocity (U t y), n y⟫_ℝ) x (τ x) = 0) :
    dirDeriv (fun y ↦ pressure γ (U t y)) (n x) x =
      -(U t x 0) * (⟪velocity (U t x), τ x⟫_ℝ) ^ 2 * levelSetCurvature n τ x :=
  dirDeriv_pressure_normal_of_momentum (euler_momentum_nonconservative hPDE hUx hρ)
    ((satisfiesEuler2DAt_iff γ U (fun _ _ ↦ 0) t x).mp hPDE).1 hUx hρ hn_diff hτ_diff hs
    hnt_nhds hnx hτx hun hdun_t hdun_tau

/-- Exact directional derivative of entropy $S = p \rho^{-\gamma}$ (`ms.tex`, line 585):
$\partial_{\mathbf{v}} S = \rho^{-\gamma}(\partial_{\mathbf{v}} p -
c^2 \partial_{\mathbf{v}} \rho)$. -/
theorem dirDeriv_entropy_eq {γ : ℝ} {U : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ}
    {v x : EuclideanSpace ℝ (Fin 2)} (hphys : IsPhysical γ (U x)) (hU : DifferentiableAt ℝ U x) :
    dirDeriv (fun y ↦ entropy γ (U y)) v x =
      (U x 0) ^ (-γ) *
        (dirDeriv (fun y ↦ pressure γ (U y)) v x -
          (soundSpeed γ (U x)) ^ 2 * dirDeriv (fun y ↦ U y 0) v x) := by
  have hρ_pos := hphys.density_pos
  have hρ_ne := hphys.density_ne_zero
  have hx0 := (differentiableAt_pi.mp hU) 0
  have hp := differentiableAt_pressure γ hU hρ_ne
  have hrpow_fd := hx0.hasFDerivAt.rpow_const (p := -γ) (Or.inl hρ_ne)
  have hS_fun : (fun y ↦ entropy γ (U y)) = fun y ↦ pressure γ (U y) * (U y 0) ^ (-γ) := by
    ext y; rw [entropy_def]
  rw [dirDeriv_def, hS_fun, fderiv_mul_apply hp hrpow_fd.differentiableAt v, hrpow_fd.fderiv]
  simp only [smul_apply, smul_eq_mul, dirDeriv_def]
  have hrpow_split : (U x 0) ^ (-γ - 1) = (U x 0) ^ (-γ) * (U x 0)⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hρ_pos, Real.rpow_neg_one]
  rw [hrpow_split, soundSpeed_sq hphys]; field_simp [hρ_ne]; ring

/-- Adiabatic wall density condition (`\eqref{eq:slip3}`, line 588):
$\partial_n S = 0 \iff \partial_n \rho = c^{-2} \partial_n p$. -/
theorem dirDeriv_entropy_eq_zero_iff {γ : ℝ} {U : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ}
    {n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hphys : IsPhysical γ (U x)) (hU : DifferentiableAt ℝ U x) :
    dirDeriv (entropy γ ∘ U) (n x) x = 0 ↔
      dirDeriv (density ∘ U) (n x) x =
        (soundSpeed γ (U x) ^ 2)⁻¹ * dirDeriv (pressure γ ∘ U) (n x) x := by
  have hρ_rpow_ne : (U x 0) ^ (-γ) ≠ 0 := (Real.rpow_pos_of_pos hphys.density_pos (-γ)).ne'
  have hc2_ne : (soundSpeed γ (U x)) ^ 2 ≠ 0 := pow_ne_zero 2 (soundSpeed_pos hphys).ne'
  have hdens : density ∘ U = fun y ↦ U y 0 := funext fun y ↦ density_def (U y)
  change dirDeriv (fun y ↦ entropy γ (U y)) (n x) x = 0 ↔ _
  rw [dirDeriv_entropy_eq hphys hU, hdens, mul_eq_zero, or_iff_right hρ_rpow_ne, sub_eq_zero]
  change dirDeriv (fun y ↦ pressure γ (U y)) (n x) x =
      soundSpeed γ (U x) ^ 2 * dirDeriv (fun y ↦ U y 0) (n x) x ↔
    dirDeriv (fun y ↦ U y 0) (n x) x =
      (soundSpeed γ (U x) ^ 2)⁻¹ * dirDeriv (fun y ↦ pressure γ (U y)) (n x) x
  constructor <;> intro h
  · rw [h, ← mul_assoc, inv_mul_cancel₀ hc2_ne, one_mul]
  · rw [h, ← mul_assoc, mul_inv_cancel₀ hc2_ne, one_mul]

/-- Exact frame vorticity identity (`ms.tex`, line 601) for $\mathbf{u} = u_n \mathbf{n} +
u_\tau \boldsymbol{\tau}$ with $\mathbf{n} = \nabla \varphi$ ($C^2$ eikonal on an open set $\Omega$)
and $\boldsymbol{\tau} = \mathrm{rot90CW} \circ \mathbf{n}$:
$\omega(\mathbf{u})(x) = -(\partial_n u_\tau - \partial_\tau u_n - u_\tau k)$. -/
theorem vorticity2D_frame_rot90CW {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) (hC2 : ContDiffOn ℝ 2 φ Ω)
    (heik : EuclideanGeometry.IsEikonalOn φ Ω) {u_n u_τ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω)
    (hun : DifferentiableAt ℝ u_n x) (huτ : DifferentiableAt ℝ u_τ x) :
    let n := gradient φ
    let τ := rot90CW ∘ n
    vorticity2D (fun y ↦ u_n y • n y + u_τ y • τ y) x =
      -(dirDeriv u_τ (n x) x - dirDeriv u_n (τ x) x - u_τ x * levelSetCurvature n τ x) := by
  intro n τ
  have hφ2 := (hC2 x hx).contDiffAt (hΩ.mem_nhds hx)
  have hn_diff := differentiableAt_gradient_of_contDiffAt_two hφ2
  have hτ_diff := differentiableAt_rot90CW_comp hn_diff
  have hvort_τ : vorticity2D τ x = levelSetCurvature n τ x := by
    rw [levelSetCurvature_rot90CW_eq_neg_euclideanDiv hΩ hx hn_diff
        (EuclideanGeometry.isEikonalOn_iff.mp heik).2,
      vorticity2D_def, EuclideanGeometry.euclideanDiv_def, Fin.sum_univ_two,
      show (fun y ↦ τ y 0) = fun y ↦ n y 1 from funext fun y ↦ rot90CW_zero (n y),
      show (fun y ↦ τ y 1) = fun y ↦ -n y 0 from funext fun y ↦ rot90CW_one (n y),
      fderiv_fun_neg]
    simp only [neg_apply]; ring
  rw [vorticity2D_add (F := fun y ↦ u_n y • n y) (G := fun y ↦ u_τ y • τ y)
      (hun.fun_smul hn_diff) (huτ.fun_smul hτ_diff),
    vorticity2D_smul_eq hun hn_diff, vorticity2D_smul_eq huτ hτ_diff,
    vorticity2D_gradient_eq_zero hφ2, hvort_τ, mul_zero, add_zero,
    show rot90CW (n x) = τ x from rfl, show rot90CW (τ x) = -n x from rot90CW_rot90CW (n x)]
  simp only [dirDeriv_def, map_neg]; ring

/-- Exact frame vorticity identity for $\boldsymbol{\tau} = \mathrm{rot90CCW} \circ \mathbf{n}$
($\mathbf{n} \times \boldsymbol{\tau} = 1$):
$\omega(\mathbf{u})(x) = \partial_n u_\tau - \partial_\tau u_n - u_\tau k$. -/
theorem vorticity2D_frame_rot90CCW {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) (hC2 : ContDiffOn ℝ 2 φ Ω)
    (heik : EuclideanGeometry.IsEikonalOn φ Ω) {u_n u_τ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω)
    (hun : DifferentiableAt ℝ u_n x) (huτ : DifferentiableAt ℝ u_τ x) :
    let n := gradient φ
    let τ := rot90CCW ∘ n
    vorticity2D (fun y ↦ u_n y • n y + u_τ y • τ y) x =
      dirDeriv u_τ (n x) x - dirDeriv u_n (τ x) x - u_τ x * levelSetCurvature n τ x := by
  intro n τ
  have hφ2 := (hC2 x hx).contDiffAt (hΩ.mem_nhds hx)
  have hn_diff := differentiableAt_gradient_of_contDiffAt_two hφ2
  have hτ_diff := differentiableAt_rot90CCW_comp hn_diff
  have hvort_τ : vorticity2D τ x = -levelSetCurvature n τ x := by
    rw [levelSetCurvature_rot90CCW_eq_neg_euclideanDiv hΩ hx hn_diff
        (EuclideanGeometry.isEikonalOn_iff.mp heik).2,
      neg_neg, vorticity2D_def, EuclideanGeometry.euclideanDiv_def, Fin.sum_univ_two,
      show (fun y ↦ τ y 0) = fun y ↦ -n y 1 from funext fun y ↦ rot90CCW_zero (n y),
      show (fun y ↦ τ y 1) = fun y ↦ n y 0 from funext fun y ↦ rot90CCW_one (n y),
      fderiv_fun_neg]
    simp only [neg_apply]; ring
  rw [vorticity2D_add (F := fun y ↦ u_n y • n y) (G := fun y ↦ u_τ y • τ y)
      (hun.fun_smul hn_diff) (huτ.fun_smul hτ_diff),
    vorticity2D_smul_eq hun hn_diff, vorticity2D_smul_eq huτ hτ_diff,
    vorticity2D_gradient_eq_zero hφ2, hvort_τ, mul_zero, add_zero,
    show rot90CW (n x) = -τ x from by
      change rot90CW (n x) = -rot90CCW (n x); rw [rot90CCW_eq_neg_rot90CW, neg_neg],
    show rot90CW (τ x) = n x from rot90CW_rot90CCW (n x)]
  simp only [dirDeriv_def, map_neg]; ring

/-- Irrotational tangential velocity condition (`\eqref{eq:slip4}`, lines 603–607): when
$\partial_\tau u_n(x) = 0$, $\omega(\mathbf{u})(x) = 0 \iff \partial_n u_\tau(x) =
u_\tau(x) k(x)$. -/
theorem vorticity2D_eq_zero_iff_slip_rot90CW {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) (hC2 : ContDiffOn ℝ 2 φ Ω)
    (heik : EuclideanGeometry.IsEikonalOn φ Ω) {u_n u_τ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω)
    (hun : DifferentiableAt ℝ u_n x) (huτ : DifferentiableAt ℝ u_τ x)
    (hdun_tau : dirDeriv u_n (rot90CW (gradient φ x)) x = 0) :
    let n := gradient φ
    let τ := rot90CW ∘ n
    vorticity2D (fun y ↦ u_n y • n y + u_τ y • τ y) x = 0 ↔
      dirDeriv u_τ (n x) x = u_τ x * levelSetCurvature n τ x := by
  intro n τ
  rw [vorticity2D_frame_rot90CW hΩ hC2 heik hx hun huτ,
    show (rot90CW ∘ gradient φ) x = rot90CW (gradient φ x) from rfl, hdun_tau, sub_zero,
    neg_eq_zero, sub_eq_zero]

/-- Frame-free Crocco directional derivative identity for specific total enthalpy
$H = (\rho E + p) / \rho$:
$\partial_{\mathbf{v}} H = \frac{\rho^{\gamma - 1}}{\gamma - 1} \partial_{\mathbf{v}} S +
\frac{1}{\rho} \partial_{\mathbf{v}} p + \langle \mathbf{u}, \partial_{\mathbf{v}} \mathbf{u}
\rangle$. -/
theorem dirDeriv_totalEnthalpy_eq {γ : ℝ} {U : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ}
    {v x : EuclideanSpace ℝ (Fin 2)} (hphys : IsPhysical γ (U x)) (hU : DifferentiableAt ℝ U x) :
    dirDeriv (totalEnthalpy γ ∘ U) v x =
      (U x 0) ^ (γ - 1) / (γ - 1) * dirDeriv (entropy γ ∘ U) v x +
        dirDeriv (pressure γ ∘ U) v x / U x 0 +
        ⟪velocity (U x), dirDerivVec (velocity ∘ U) v x⟫_ℝ := by
  have hγ_ne := hphys.gamma_sub_one_pos.ne'
  have hρ_pos := hphys.density_pos
  have hρ_ne := hphys.density_ne_zero
  have hx0 := (differentiableAt_pi.mp hU) 0
  have hp_diff := differentiableAt_pressure γ hU hρ_ne
  have hux_diff := differentiableAt_velocity hU hρ_ne
  have hH_eq : (totalEnthalpy γ ∘ U) =ᶠ[𝓝 x]
      fun y ↦ (γ / (γ - 1)) * (pressure γ (U y) / U y 0) + (1 / 2 : ℝ) * ‖velocity (U y)‖ ^ 2 := by
    filter_upwards [hx0.continuousAt.eventually_ne hρ_ne] with y hy0
    change totalEnthalpy γ (U y) = _
    rw [totalEnthalpy_def, pressure_def, kineticEnergy_def, norm_sq_eq_sum_two,
      velocity_zero, velocity_one]
    field_simp [hγ_ne, hy0]; ring
  have hke_fd := hux_diff.hasFDerivAt.norm_sq.const_mul (1 / 2 : ℝ)
  have hth_fd := (differentiableAt_fun_div hp_diff hx0 hρ_ne).hasFDerivAt.const_mul (γ / (γ - 1))
  rw [dirDeriv_def, hH_eq.fderiv_eq, fderiv_fun_add hth_fd.differentiableAt hke_fd.differentiableAt]
  simp only [add_apply, hth_fd.fderiv, hke_fd.fderiv, smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  rw [fderiv_div_apply hp_diff hx0 hρ_ne v,
    show dirDeriv (entropy γ ∘ U) v x = dirDeriv (fun y ↦ entropy γ (U y)) v x from rfl,
    dirDeriv_entropy_eq hphys hU, soundSpeed_sq hphys, dirDerivVec_def,
    show dirDeriv (pressure γ ∘ U) v x = fderiv ℝ (fun y ↦ pressure γ (U y)) x v from rfl,
    show dirDeriv (fun y ↦ pressure γ (U y)) v x = fderiv ℝ (fun y ↦ pressure γ (U y)) x v from rfl,
    show dirDeriv (fun y ↦ U y 0) v x = fderiv ℝ (fun y ↦ U y 0) x v from rfl]
  have hrpow_mul : (U x 0) ^ (γ - 1) * (U x 0) ^ (-γ) = (U x 0)⁻¹ := by
    rw [← Real.rpow_add hρ_pos, show γ - 1 + -γ = -1 by ring, Real.rpow_neg_one]
  calc (γ / (γ - 1)) *
        ((fderiv ℝ (fun y ↦ pressure γ (U y)) x v * U x 0 -
            pressure γ (U x) * fderiv ℝ (fun y ↦ U y 0) x v) / U x 0 ^ 2) +
        (1 / 2) * (2 * ⟪velocity (U x), fderiv ℝ (velocity ∘ U) x v⟫_ℝ)
      = ((U x 0) ^ (γ - 1) * (U x 0) ^ (-γ) / (γ - 1)) *
          (fderiv ℝ (fun y ↦ pressure γ (U y)) x v -
            (γ * pressure γ (U x) / U x 0) * fderiv ℝ (fun y ↦ U y 0) x v) +
          fderiv ℝ (fun y ↦ pressure γ (U y)) x v / U x 0 +
          ⟪velocity (U x), fderiv ℝ (velocity ∘ U) x v⟫_ℝ := by
          rw [hrpow_mul]; field_simp [hγ_ne, hρ_ne]; ring
    _ = _ := by ring

/-- Crocco directional derivative identity in a fixed orthonormal frame $(\mathbf{n},
\boldsymbol{\tau})$ at $x$. -/
theorem dirDeriv_totalEnthalpy_frame_eq {γ : ℝ} {U : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ}
    {n τ v x : EuclideanSpace ℝ (Fin 2)} (hphys : IsPhysical γ (U x)) (hU : DifferentiableAt ℝ U x)
    (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (hnt : ⟪n, τ⟫_ℝ = 0) :
    let u_n : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ⟪velocity (U y), n⟫_ℝ
    let u_τ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ⟪velocity (U y), τ⟫_ℝ
    dirDeriv (totalEnthalpy γ ∘ U) v x =
      (U x 0) ^ (γ - 1) / (γ - 1) * dirDeriv (entropy γ ∘ U) v x +
        dirDeriv (pressure γ ∘ U) v x / U x 0 +
        u_n x * dirDeriv u_n v x + u_τ x * dirDeriv u_τ v x := by
  intro u_n u_τ
  have hux := differentiableAt_velocity hU hphys.density_ne_zero
  have hdun : dirDeriv u_n v x = ⟪fderiv ℝ (velocity ∘ U) x v, n⟫_ℝ := by
    rw [dirDeriv_def, fderiv_inner_apply ℝ hux (differentiableAt_const n) v, fderiv_const_apply,
      zero_apply, inner_zero_right, zero_add]; rfl
  have hduτ : dirDeriv u_τ v x = ⟪fderiv ℝ (velocity ∘ U) x v, τ⟫_ℝ := by
    rw [dirDeriv_def, fderiv_inner_apply ℝ hux (differentiableAt_const τ) v, fderiv_const_apply,
      zero_apply, inner_zero_right, zero_add]; rfl
  rw [dirDeriv_totalEnthalpy_eq hphys hU, dirDerivVec_def, hdun, hduτ,
    inner_orthonormal_eq_two hn hτ hnt (velocity (U x)) (fderiv ℝ (velocity ∘ U) x v)]
  ring

/-- Crocco directional derivative identity in a spatially varying orthonormal frame
$(\mathbf{n}(y), \boldsymbol{\tau}(y))$ on a neighborhood $s$ of $x$. -/
theorem dirDeriv_totalEnthalpy_varying_frame_eq {γ : ℝ}
    {U : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ}
    {n τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {s : Set (EuclideanSpace ℝ (Fin 2))} {v x : EuclideanSpace ℝ (Fin 2)}
    (hphys : IsPhysical γ (U x)) (hU : DifferentiableAt ℝ U x)
    (hn_diff : DifferentiableAt ℝ n x) (hτ_diff : DifferentiableAt ℝ τ x)
    (hs : s ∈ 𝓝 x) (hn_unit : ∀ y ∈ s, ‖n y‖ = 1) (hτ_unit : ∀ y ∈ s, ‖τ y‖ = 1)
    (hnt_nhds : ∀ y ∈ s, ⟪n y, τ y⟫_ℝ = 0) :
    let u_n : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ⟪velocity (U y), n y⟫_ℝ
    let u_τ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ⟪velocity (U y), τ y⟫_ℝ
    dirDeriv (totalEnthalpy γ ∘ U) v x =
      (U x 0) ^ (γ - 1) / (γ - 1) * dirDeriv (entropy γ ∘ U) v x +
        dirDeriv (pressure γ ∘ U) v x / U x 0 +
        u_n x * dirDeriv u_n v x + u_τ x * dirDeriv u_τ v x := by
  intro u_n u_τ
  have hux := differentiableAt_velocity hU hphys.density_ne_zero
  have hnx := hn_unit x (mem_of_mem_nhds hs)
  have hτx := hτ_unit x (mem_of_mem_nhds hs)
  have hntx := hnt_nhds x (mem_of_mem_nhds hs)
  have hnn := inner_fderiv_unit_eq_zero hn_diff hs hn_unit v
  have hττ := inner_fderiv_unit_eq_zero hτ_diff hs hτ_unit v
  have hnt_d : ⟪fderiv ℝ τ x v, n x⟫_ℝ + ⟪fderiv ℝ n x v, τ x⟫_ℝ = 0 := by
    have hev : (fun y ↦ ⟪n y, τ y⟫_ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hs] with y hy; exact hnt_nhds y hy
    have h0 : fderiv ℝ (fun y ↦ ⟪n y, τ y⟫_ℝ) x v = 0 := by rw [hev.fderiv_eq]; simp
    rw [fderiv_inner_apply ℝ hn_diff hτ_diff v] at h0
    rw [real_inner_comm (n x) (fderiv ℝ τ x v)]; exact h0
  have hdun : dirDeriv u_n v x =
      ⟪velocity (U x), fderiv ℝ n x v⟫_ℝ + ⟪fderiv ℝ (velocity ∘ U) x v, n x⟫_ℝ :=
    fderiv_inner_apply ℝ hux hn_diff v
  have hduτ : dirDeriv u_τ v x =
      ⟪velocity (U x), fderiv ℝ τ x v⟫_ℝ + ⟪fderiv ℝ (velocity ∘ U) x v, τ x⟫_ℝ :=
    fderiv_inner_apply ℝ hux hτ_diff v
  have h1 := inner_orthonormal_eq_two hnx hτx hntx (velocity (U x)) (fderiv ℝ n x v)
  have h2 := inner_orthonormal_eq_two hnx hτx hntx (velocity (U x)) (fderiv ℝ τ x v)
  have h3 := inner_orthonormal_eq_two hnx hτx hntx (velocity (U x)) (fderiv ℝ (velocity ∘ U) x v)
  have h_frame_vel : ⟪velocity (U x), fderiv ℝ (velocity ∘ U) x v⟫_ℝ =
      u_n x * dirDeriv u_n v x + u_τ x * dirDeriv u_τ v x := by
    rw [hdun, hduτ, h1, h2, h3, hnn, hττ]
    change ⟪velocity (U x), n x⟫_ℝ * ⟪fderiv ℝ (velocity ∘ U) x v, n x⟫_ℝ +
        ⟪velocity (U x), τ x⟫_ℝ * ⟪fderiv ℝ (velocity ∘ U) x v, τ x⟫_ℝ =
      ⟪velocity (U x), n x⟫_ℝ * (⟪velocity (U x), n x⟫_ℝ * 0 + ⟪velocity (U x), τ x⟫_ℝ *
        ⟪fderiv ℝ n x v, τ x⟫_ℝ + ⟪fderiv ℝ (velocity ∘ U) x v, n x⟫_ℝ) +
      ⟪velocity (U x), τ x⟫_ℝ * (⟪velocity (U x), n x⟫_ℝ * ⟪fderiv ℝ τ x v, n x⟫_ℝ +
        ⟪velocity (U x), τ x⟫_ℝ * 0 + ⟪fderiv ℝ (velocity ∘ U) x v, τ x⟫_ℝ)
    linear_combination -⟪velocity (U x), n x⟫_ℝ * ⟪velocity (U x), τ x⟫_ℝ * hnt_d
  rw [dirDeriv_totalEnthalpy_eq hphys hU, dirDerivVec_def, h_frame_vel]; ring

/-- Exact Crocco algebraic relation along a slip wall ($u_n = 0$, $\partial_n S = 0$):
$\partial_n H = (\partial_n p + \rho u_\tau^2 k) / \rho + u_\tau (\partial_n u_\tau - u_\tau k)$.
-/
theorem dirDeriv_totalEnthalpy_slip_algebraic {γ : ℝ}
    {U : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ}
    {n τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {s : Set (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 2)} (k : ℝ)
    (hphys : IsPhysical γ (U x)) (hU : DifferentiableAt ℝ U x)
    (hn_diff : DifferentiableAt ℝ n x) (hτ_diff : DifferentiableAt ℝ τ x)
    (hs : s ∈ 𝓝 x) (hn_unit : ∀ y ∈ s, ‖n y‖ = 1) (hτ_unit : ∀ y ∈ s, ‖τ y‖ = 1)
    (hnt_nhds : ∀ y ∈ s, ⟪n y, τ y⟫_ℝ = 0)
    (hun : ⟪velocity (U x), n x⟫_ℝ = 0) (hdS : dirDeriv (entropy γ ∘ U) (n x) x = 0) :
    let u_τ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ⟪velocity (U y), τ y⟫_ℝ
    dirDeriv (totalEnthalpy γ ∘ U) (n x) x =
      (dirDeriv (pressure γ ∘ U) (n x) x + U x 0 * u_τ x ^ 2 * k) / U x 0 +
        u_τ x * (dirDeriv u_τ (n x) x - u_τ x * k) := by
  intro u_τ
  have hC := dirDeriv_totalEnthalpy_varying_frame_eq (v := n x) hphys hU hn_diff hτ_diff
    hs hn_unit hτ_unit hnt_nhds
  dsimp only at hC
  rw [hC, hun, hdS, mul_zero, zero_add, zero_mul, add_zero]
  field_simp [hphys.density_ne_zero]; ring

/-- Full equivalence between the four physical slip-wall conditions (`\eqref{eq:slip1}`,
`\eqref{eq:slip2}`, `\eqref{eq:slip3}`, `\eqref{eq:slip4}`) and the mixed Dirichlet–Neumann–Robin
system `\eqref{eq:slipeqv}`:
$(u_n = 0,\, \partial_n S = 0,\, \partial_n H = 0,\, \partial_n u_\tau - u_\tau k = 0)$. -/
theorem slipWallConditions_iff_mixed {γ : ℝ}
    {U : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ}
    {n τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {s : Set (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 2)} (k : ℝ)
    (hphys : IsPhysical γ (U x)) (hU : DifferentiableAt ℝ U x)
    (hn_diff : DifferentiableAt ℝ n x) (hτ_diff : DifferentiableAt ℝ τ x)
    (hs : s ∈ 𝓝 x) (hn_unit : ∀ y ∈ s, ‖n y‖ = 1) (hτ_unit : ∀ y ∈ s, ‖τ y‖ = 1)
    (hnt_nhds : ∀ y ∈ s, ⟪n y, τ y⟫_ℝ = 0) :
    let u_n : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ⟪velocity (U y), n y⟫_ℝ
    let u_τ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ⟪velocity (U y), τ y⟫_ℝ
    (u_n x = 0 ∧
      dirDeriv (pressure γ ∘ U) (n x) x = -(U x 0) * u_τ x ^ 2 * k ∧
      dirDeriv (density ∘ U) (n x) x =
        (soundSpeed γ (U x) ^ 2)⁻¹ * dirDeriv (pressure γ ∘ U) (n x) x ∧
      dirDeriv u_τ (n x) x = u_τ x * k) ↔
    (u_n x = 0 ∧
      dirDeriv (entropy γ ∘ U) (n x) x = 0 ∧
      dirDeriv (totalEnthalpy γ ∘ U) (n x) x = 0 ∧
      dirDeriv u_τ (n x) x - u_τ x * k = 0) := by
  intro u_n u_τ
  have hS_iff := dirDeriv_entropy_eq_zero_iff (n := n) hphys hU
  constructor
  · rintro ⟨hun, hdp, hdρ, hduτ⟩
    have hdS := hS_iff.mpr hdρ
    have hH := dirDeriv_totalEnthalpy_slip_algebraic k hphys hU hn_diff hτ_diff
      hs hn_unit hτ_unit hnt_nhds hun hdS
    dsimp only at hH
    have hduτ' := sub_eq_zero.mpr hduτ
    rw [hdp, hduτ', mul_zero, add_zero, show -(U x 0) * u_τ x ^ 2 * k +
      U x 0 * u_τ x ^ 2 * k = 0 by ring, zero_div] at hH
    exact ⟨hun, hdS, hH, hduτ'⟩
  · rintro ⟨hun, hdS, hdH, hduτ'⟩
    have hdρ := hS_iff.mp hdS
    have hH := dirDeriv_totalEnthalpy_slip_algebraic k hphys hU hn_diff hτ_diff
      hs hn_unit hτ_unit hnt_nhds hun hdS
    dsimp only at hH
    rw [hdH, hduτ', mul_zero, add_zero, eq_comm, div_eq_zero_iff] at hH
    have hnum := hH.resolve_right hphys.density_ne_zero
    exact ⟨hun, by linarith, hdρ, sub_eq_zero.mp hduτ'⟩

/-- Chertock's tangential-velocity retrieval (`ms.tex`, line 610): when $u_\tau(x) \ne 0$, the
mixed condition $\partial_n H = 0$ together with $u_n = 0$, $\partial_n S = 0$, and
$\partial_n p = -\rho u_\tau^2 k$ recovers $\partial_n u_\tau = u_\tau k$ (`\eqref{eq:slip4}`). -/
theorem dirDeriv_tangentVel_of_totalEnthalpy {γ : ℝ}
    {U : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ}
    {n τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {s : Set (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 2)} (k : ℝ)
    (hphys : IsPhysical γ (U x)) (hU : DifferentiableAt ℝ U x)
    (hn_diff : DifferentiableAt ℝ n x) (hτ_diff : DifferentiableAt ℝ τ x)
    (hs : s ∈ 𝓝 x) (hn_unit : ∀ y ∈ s, ‖n y‖ = 1) (hτ_unit : ∀ y ∈ s, ‖τ y‖ = 1)
    (hnt_nhds : ∀ y ∈ s, ⟪n y, τ y⟫_ℝ = 0)
    (hun : ⟪velocity (U x), n x⟫_ℝ = 0) (huτ_ne : ⟪velocity (U x), τ x⟫_ℝ ≠ 0)
    (hdS : dirDeriv (entropy γ ∘ U) (n x) x = 0)
    (hdp : dirDeriv (pressure γ ∘ U) (n x) x = -(U x 0) * ⟪velocity (U x), τ x⟫_ℝ ^ 2 * k)
    (hdH : dirDeriv (totalEnthalpy γ ∘ U) (n x) x = 0) :
    dirDeriv (fun y ↦ ⟪velocity (U y), τ y⟫_ℝ) (n x) x = ⟪velocity (U x), τ x⟫_ℝ * k := by
  have hH := dirDeriv_totalEnthalpy_slip_algebraic k hphys hU hn_diff hτ_diff
    hs hn_unit hτ_unit hnt_nhds hun hdS
  dsimp only at hH
  rw [hdH, hdp, show -(U x 0) * ⟪velocity (U x), τ x⟫_ℝ ^ 2 * k +
      U x 0 * ⟪velocity (U x), τ x⟫_ℝ ^ 2 * k = 0 by ring, zero_div, zero_add] at hH
  exact sub_eq_zero.mp ((mul_eq_zero.mp hH.symm).resolve_left huτ_ne)

end SlipWallConditions

/-! ### 4. Conservative-to-slip change of variables (Section 5.3.1) -/

section SlipVariables

/-- Conservative-to-slip change of variables $\mathcal{V}(\mathcal{U}) = (u_n, S, H, u_\tau)$
relative to a frame $(\mathbf{n}, \boldsymbol{\tau})$ (`ms.tex`, lines 620 and 980). -/
def consToSlipVars (γ : ℝ) (n τ : EuclideanSpace ℝ (Fin 2)) (U : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![⟪velocity U, n⟫_ℝ, entropy γ U, totalEnthalpy γ U, ⟪velocity U, τ⟫_ℝ]

/-- Physical admissibility predicate for slip-wall variables $V = (u_n, S, H, u_\tau)$:
$S > 0$ and $\frac{1}{2}(u_n^2 + u_\tau^2) < H$. -/
def IsPhysicalSlipVars (V : Fin 4 → ℝ) : Prop :=
  0 < V 1 ∧ (V 0 ^ 2 + V 3 ^ 2) / 2 < V 2

/-- Inverse slip-wall-to-conservative map reconstructing $\mathcal{U}$ from
$V = (u_n, S, H, u_\tau)$ via
$\rho = \bigl(\frac{\gamma - 1}{\gamma} \frac{H - (u_n^2 + u_\tau^2)/2}{S}\bigr)^{1/(\gamma - 1)}$,
$p = S \rho^\gamma$, and $\mathbf{u} = u_n \mathbf{n} + u_\tau \boldsymbol{\tau}$. -/
def slipVarsToCons (γ : ℝ) (n τ : EuclideanSpace ℝ (Fin 2)) (V : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let ρ := ((γ - 1) / γ * (V 2 - (V 0 ^ 2 + V 3 ^ 2) / 2) / V 1) ^ (1 / (γ - 1))
  let p := V 1 * ρ ^ γ
  let u := V 0 • n + V 3 • τ
  primToCons γ ![ρ, u 0, u 1, p]

section
variable (γ : ℝ) (n τ : EuclideanSpace ℝ (Fin 2)) (U V : Fin 4 → ℝ)

theorem consToSlipVars_def :
    consToSlipVars γ n τ U =
      ![⟪velocity U, n⟫_ℝ, entropy γ U, totalEnthalpy γ U, ⟪velocity U, τ⟫_ℝ] := rfl
@[simp, grind =] theorem consToSlipVars_zero :
    consToSlipVars γ n τ U 0 = ⟪velocity U, n⟫_ℝ := rfl
@[simp, grind =] theorem consToSlipVars_one :
    consToSlipVars γ n τ U 1 = entropy γ U := rfl
@[simp, grind =] theorem consToSlipVars_two :
    consToSlipVars γ n τ U 2 = totalEnthalpy γ U := rfl
@[simp, grind =] theorem consToSlipVars_three :
    consToSlipVars γ n τ U 3 = ⟪velocity U, τ⟫_ℝ := rfl

@[simp, grind =] theorem isPhysicalSlipVars_iff :
    IsPhysicalSlipVars V ↔ 0 < V 1 ∧ (V 0 ^ 2 + V 3 ^ 2) / 2 < V 2 := Iff.rfl

theorem slipVarsToCons_def :
    slipVarsToCons γ n τ V =
      let ρ := ((γ - 1) / γ * (V 2 - (V 0 ^ 2 + V 3 ^ 2) / 2) / V 1) ^ (1 / (γ - 1))
      let p := V 1 * ρ ^ γ
      let u := V 0 • n + V 3 • τ
      primToCons γ ![ρ, u 0, u 1, p] := rfl
end

/-- Under $1 < \gamma$, $0 < \rho$, and an orthonormal frame $(\mathbf{n}, \boldsymbol{\tau})$,
`consToSlipVars γ n τ U` is physically admissible iff `U` is physically admissible. -/
theorem isPhysicalSlipVars_consToSlipVars_iff {γ : ℝ} {n τ : EuclideanSpace ℝ (Fin 2)}
    {U : Fin 4 → ℝ} (hγ : 1 < γ) (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (hnt : ⟪n, τ⟫_ℝ = 0)
    (hρ : 0 < U 0) :
    IsPhysicalSlipVars (consToSlipVars γ n τ U) ↔ IsPhysical γ U := by
  have hγ1 := sub_pos.mpr hγ
  have hγ0 := lt_trans zero_lt_one hγ
  have hrpow_pos := Real.rpow_pos_of_pos hρ (-γ)
  have hke : ((⟪velocity U, n⟫_ℝ) ^ 2 + (⟪velocity U, τ⟫_ℝ) ^ 2) / 2 = ‖velocity U‖ ^ 2 / 2 := by
    rw [norm_sq_orthonormal_eq_two hn hτ hnt (velocity U)]
  have hH_sub : totalEnthalpy γ U - ‖velocity U‖ ^ 2 / 2 =
      γ / (γ - 1) * (pressure γ U / U 0) := by
    rw [totalEnthalpy_def, pressure_def, kineticEnergy_def, norm_sq_eq_sum_two,
      velocity_zero, velocity_one]
    field_simp [hγ1.ne', hρ.ne']; ring
  rw [isPhysicalSlipVars_iff, consToSlipVars_zero, consToSlipVars_one, consToSlipVars_two,
    consToSlipVars_three, entropy_def, hke, ← sub_pos (b := ‖velocity U‖ ^ 2 / 2), hH_sub,
    isPhysical_iff]
  constructor
  · rintro ⟨hS, _⟩
    exact ⟨hγ, hρ, (mul_pos_iff.mp hS).elim And.left fun ⟨_, hneg⟩ ↦
      False.elim (not_lt.mpr (le_of_lt hrpow_pos) hneg)⟩
  · rintro ⟨_, _, hp⟩
    exact ⟨mul_pos hp hrpow_pos, mul_pos (div_pos hγ0 hγ1) (div_pos hp hρ)⟩

/-- Left-inverse identity for the conservative-to-slip variable transformation on every physical
state and orthonormal frame $(\mathbf{n}, \boldsymbol{\tau})$:
`slipVarsToCons γ n τ (consToSlipVars γ n τ U) = U`. -/
theorem slipVarsToCons_consToSlipVars {γ : ℝ} {n τ : EuclideanSpace ℝ (Fin 2)} {U : Fin 4 → ℝ}
    (hU : IsPhysical γ U) (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (hnt : ⟪n, τ⟫_ℝ = 0) :
    slipVarsToCons γ n τ (consToSlipVars γ n τ U) = U := by
  have hγ := hU.gamma_ne_one
  have hγ1 := hU.gamma_sub_one_pos.ne'
  have hγ0 := hU.gamma_pos.ne'
  have hρ_pos := hU.density_pos
  have hρ_ne := hU.density_ne_zero
  have hp_ne := hU.pressure_pos.ne'
  have hH_sub : totalEnthalpy γ U -
      ((⟪velocity U, n⟫_ℝ) ^ 2 + (⟪velocity U, τ⟫_ℝ) ^ 2) / 2 =
      γ / (γ - 1) * (pressure γ U / U 0) := by
    rw [← norm_sq_orthonormal_eq_two hn hτ hnt (velocity U), totalEnthalpy_eq_soundSpeed hU,
      soundSpeed_sq hU]
    ring
  have harg : (γ - 1) / γ * (totalEnthalpy γ U -
      ((⟪velocity U, n⟫_ℝ) ^ 2 + (⟪velocity U, τ⟫_ℝ) ^ 2) / 2) / entropy γ U =
      (U 0) ^ (γ - 1) := by
    rw [hH_sub, entropy_def]
    have hdiv : (γ - 1) / γ * (γ / (γ - 1) * (pressure γ U / U 0)) /
        (pressure γ U * (U 0) ^ (-γ)) = (U 0) ^ (-1 : ℝ) * ((U 0) ^ (-γ))⁻¹ := by
      rw [Real.rpow_neg_one]; field_simp [hγ1, hγ0, hρ_ne, hp_ne]
    rw [hdiv, ← Real.rpow_neg hρ_pos.le, neg_neg, ← Real.rpow_add hρ_pos, sub_eq_add_neg, add_comm]
  have hρ_rec : ((γ - 1) / γ * (totalEnthalpy γ U -
      ((⟪velocity U, n⟫_ℝ) ^ 2 + (⟪velocity U, τ⟫_ℝ) ^ 2) / 2) / entropy γ U) ^
      (1 / (γ - 1)) = U 0 := by
    rw [harg, ← Real.rpow_mul hρ_pos.le, mul_one_div_cancel hγ1, Real.rpow_one]
  have hp_rec : entropy γ U * (U 0) ^ γ = pressure γ U := by
    rw [entropy_def, mul_assoc, ← Real.rpow_add hρ_pos, neg_add_cancel, Real.rpow_zero, mul_one]
  rw [slipVarsToCons_def]
  simp only [consToSlipVars_zero, consToSlipVars_one, consToSlipVars_two, consToSlipVars_three]
  rw [hρ_rec, hp_rec, (orthonormal_decomp_two hn hτ hnt (velocity U)).symm]
  have hprim : ![U 0, velocity U 0, velocity U 1, pressure γ U] = consToPrim γ U := by
    ext i; fin_cases i <;> simp [velocity_zero, velocity_one]
  rw [hprim, primToCons_consToPrim hγ hρ_ne]

/-- Every physically admissible slip-variable state $V$ with $1 < \gamma$ reconstructs a physically
admissible conservative state `slipVarsToCons γ n τ V`. -/
theorem isPhysical_slipVarsToCons {γ : ℝ} {n τ : EuclideanSpace ℝ (Fin 2)} {V : Fin 4 → ℝ}
    (hγ : 1 < γ) (hV : IsPhysicalSlipVars V) :
    IsPhysical γ (slipVarsToCons γ n τ V) := by
  have hα := div_pos (mul_pos (div_pos (sub_pos.mpr hγ) (lt_trans zero_lt_one hγ))
    (sub_pos.mpr hV.2)) hV.1
  have hρ := Real.rpow_pos_of_pos hα (1 / (γ - 1))
  rw [slipVarsToCons_def, isPhysical_primToCons_iff]
  exact ⟨hγ, hρ, mul_pos hV.1 (Real.rpow_pos_of_pos hρ γ)⟩

/-- When $1 < \gamma$ and the specific kinetic energy does not exceed total enthalpy
$\frac{1}{2}(V_0^2 + V_3^2) \le V_2$, `slipVarsToCons γ n τ V` is physically admissible iff
`IsPhysicalSlipVars V`. -/
theorem isPhysical_slipVarsToCons_iff {γ : ℝ} {n τ : EuclideanSpace ℝ (Fin 2)} {V : Fin 4 → ℝ}
    (hγ : 1 < γ) (hke : (V 0 ^ 2 + V 3 ^ 2) / 2 ≤ V 2) :
    IsPhysical γ (slipVarsToCons γ n τ V) ↔ IsPhysicalSlipVars V := by
  constructor
  · intro hU
    rw [slipVarsToCons_def, isPhysical_primToCons_iff] at hU
    rcases hU with ⟨_, hρ, hp⟩
    have hV1 : 0 < V 1 := (mul_pos_iff.mp hp).elim And.left fun ⟨_, hneg⟩ ↦
      False.elim (not_lt.mpr (le_of_lt (Real.rpow_pos_of_pos hρ γ)) hneg)
    have hγ0 := lt_trans zero_lt_one hγ
    have hγ1 := sub_pos.mpr hγ
    have hα_nonneg : 0 ≤ (γ - 1) / γ * (V 2 - (V 0 ^ 2 + V 3 ^ 2) / 2) / V 1 :=
      div_nonneg (mul_nonneg (div_nonneg hγ1.le hγ0.le) (sub_nonneg.mpr hke)) hV1.le
    have hα_ne : (γ - 1) / γ * (V 2 - (V 0 ^ 2 + V 3 ^ 2) / 2) / V 1 ≠ 0 := fun h0 ↦ by
      rw [h0, Real.zero_rpow (one_div_ne_zero hγ1.ne')] at hρ; exact lt_irrefl 0 hρ
    have hmul : 0 < (γ - 1) / γ * (V 2 - (V 0 ^ 2 + V 3 ^ 2) / 2) :=
      pos_of_mul_pos_left (by simpa [div_eq_mul_inv] using lt_of_le_of_ne hα_nonneg (Ne.symm hα_ne))
        (inv_nonneg.mpr hV1.le)
    exact ⟨hV1, sub_pos.mp (pos_of_mul_pos_right hmul (div_nonneg hγ1.le hγ0.le))⟩
  · exact isPhysical_slipVarsToCons hγ

/-- Right-inverse identity for the conservative-to-slip variable transformation on every
physically admissible slip-variable state $V$ with $1 < \gamma$ and orthonormal
$(\mathbf{n}, \boldsymbol{\tau})$: `consToSlipVars γ n τ (slipVarsToCons γ n τ V) = V`. -/
theorem consToSlipVars_slipVarsToCons {γ : ℝ} {n τ : EuclideanSpace ℝ (Fin 2)} {V : Fin 4 → ℝ}
    (hγ : 1 < γ) (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (hnt : ⟪n, τ⟫_ℝ = 0)
    (hV : IsPhysicalSlipVars V) :
    consToSlipVars γ n τ (slipVarsToCons γ n τ V) = V := by
  have hγ_ne := ne_of_gt hγ
  have hγ1 := sub_pos.mpr hγ
  have hγ0 := lt_trans zero_lt_one hγ
  set α := (γ - 1) / γ * (V 2 - (V 0 ^ 2 + V 3 ^ 2) / 2) / V 1
  have hα : 0 < α := div_pos (mul_pos (div_pos hγ1 hγ0) (sub_pos.mpr hV.2)) hV.1
  set ρ := α ^ (1 / (γ - 1))
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hα _
  have hρ_ne := hρ_pos.ne'
  set p := V 1 * ρ ^ γ
  set u := V 0 • n + V 3 • τ
  have hprim : slipVarsToCons γ n τ V = primToCons γ ![ρ, u 0, u 1, p] := by
    rw [slipVarsToCons_def]
  have hvel : velocity (slipVarsToCons γ n τ V) = u := by
    rw [hprim, velocity_primToCons hρ_ne]; ext i; fin_cases i <;> rfl
  have hn' : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hτ' : ⟪τ, τ⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hτ, one_pow]
  have htn : ⟪τ, n⟫_ℝ = 0 := by rw [real_inner_comm, hnt]
  have hS : entropy γ (slipVarsToCons γ n τ V) = V 1 := by
    rw [hprim, entropy_primToCons hγ_ne hρ_ne]
    simp only [Matrix.cons_val_zero]
    change (V 1 * ρ ^ γ) * ρ ^ (-γ) = V 1
    rw [mul_assoc, ← Real.rpow_add hρ_pos, add_neg_cancel, Real.rpow_zero, mul_one]
  have hH : totalEnthalpy γ (slipVarsToCons γ n τ V) = V 2 := by
    rw [hprim, totalEnthalpy_primToCons hγ_ne hρ_ne]
    have hu_norm : u 0 ^ 2 + u 1 ^ 2 = V 0 ^ 2 + V 3 ^ 2 := by
      rw [← norm_sq_eq_sum_two, norm_sq_orthonormal_eq_two hn hτ hnt u]
      simp only [u, inner_add_left, real_inner_smul_left, hn', hτ', hnt, htn, mul_one, mul_zero,
        add_zero, zero_add]
    have hp_div : p / ρ = V 1 * ρ ^ (γ - 1) := by
      change V 1 * ρ ^ γ / ρ = V 1 * ρ ^ (γ - 1)
      rw [show ρ ^ (γ - 1) = ρ ^ γ * ρ⁻¹ by
        rw [sub_eq_add_neg, Real.rpow_add hρ_pos, Real.rpow_neg_one]]
      ring
    have hρ_pow : ρ ^ (γ - 1) = α := by
      rw [show ρ = α ^ (1 / (γ - 1)) from rfl, ← Real.rpow_mul hα.le,
        one_div_mul_cancel hγ1.ne', Real.rpow_one]
    change γ / (γ - 1) * (p / ρ) + (u 0 ^ 2 + u 1 ^ 2) / 2 = V 2
    rw [hu_norm, hp_div, hρ_pow]
    dsimp only [α]; field_simp [hγ1.ne', hγ0.ne', hV.1.ne']; ring
  ext i; fin_cases i
  · change consToSlipVars γ n τ (slipVarsToCons γ n τ V) 0 = V 0
    rw [consToSlipVars_zero, hvel, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      hn', htn, mul_one, mul_zero, add_zero]
  · change consToSlipVars γ n τ (slipVarsToCons γ n τ V) 1 = V 1
    rw [consToSlipVars_one, hS]
  · change consToSlipVars γ n τ (slipVarsToCons γ n τ V) 2 = V 2
    rw [consToSlipVars_two, hH]
  · change consToSlipVars γ n τ (slipVarsToCons γ n τ V) 3 = V 3
    rw [consToSlipVars_three, hvel, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      hnt, hτ', mul_zero, mul_one, zero_add]

end SlipVariables

/-! ### 5. Circle signed-distance and air non-vacuity witnesses -/

section Witnesses

/-- On the circle $\|x\| = R$ ($R > 0$), the unit normal of `EuclideanGeometry.sphereSignedDist R`
is $R^{-1} x$. -/
theorem sphereSignedDist_levelSetNormal {R : ℝ} (hR : 0 < R) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x‖ = R) :
    levelSetNormal (EuclideanGeometry.sphereSignedDist R) x = R⁻¹ • x := by
  have hx_ne : x ≠ 0 := norm_pos_iff.mp (hx.symm ▸ hR)
  have hgrad := EuclideanGeometry.gradient_sphereSignedDist R hx_ne
  have hgn : ‖gradient (EuclideanGeometry.sphereSignedDist R) x‖ = 1 := by
    rw [hgrad, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx_ne)]
  rw [levelSetNormal_eq_gradient hgn, hgrad, hx]

/-- On the circle $\|x\| = R$ ($R > 0$), the unit tangent of `EuclideanGeometry.sphereSignedDist R`
is $R^{-1} \mathrm{rot90CW}(x)$. -/
theorem sphereSignedDist_levelSetTangent {R : ℝ} (hR : 0 < R) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x‖ = R) :
    levelSetTangent (EuclideanGeometry.sphereSignedDist R) x = R⁻¹ • rot90CW x := by
  rw [levelSetTangent_def, sphereSignedDist_levelSetNormal hR hx, rot90CW_smul]

/-- On the circle $\|x\| = R$ ($R > 0$), the signed level-set curvature of
`EuclideanGeometry.sphereSignedDist R` equals $-R^{-1}$. -/
theorem sphereSignedDist_levelSetCurvature {R : ℝ} (hR : 0 < R) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x‖ = R) :
    levelSetCurvature (levelSetNormal (EuclideanGeometry.sphereSignedDist R))
      (levelSetTangent (EuclideanGeometry.sphereSignedDist R)) x = -R⁻¹ := by
  have hx_ne : x ≠ 0 := norm_pos_iff.mp (hx.symm ▸ hR)
  let n := levelSetNormal (EuclideanGeometry.sphereSignedDist R)
  let τ := levelSetTangent (EuclideanGeometry.sphereSignedDist R)
  have hn_ev : n =ᶠ[𝓝 x] gradient (EuclideanGeometry.sphereSignedDist R) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx_ne] with y hy
    exact levelSetNormal_eq_gradient_of_isEikonalOn
      (EuclideanGeometry.isEikonalOn_sphereSignedDist R) hy
  have hn_diff : DifferentiableAt ℝ n x := by
    have hgrad_ev : gradient (EuclideanGeometry.sphereSignedDist R) =ᶠ[𝓝 x]
        fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖⁻¹ • y := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hx_ne] with y hy
      exact EuclideanGeometry.gradient_sphereSignedDist R hy
    exact (((differentiableAt_id.norm ℝ hx_ne).inv (norm_ne_zero_iff.mpr hx_ne)).smul
      differentiableAt_id).congr_of_eventuallyEq (hn_ev.trans hgrad_ev)
  have hfd_n : fderiv ℝ n x (τ x) = R⁻¹ • τ x := by
    rw [hn_ev.fderiv_eq, EuclideanGeometry.fderiv_gradient_sphereSignedDist R hx_ne (τ x), hx]
    have hnt_inner : ⟪R⁻¹ • x, τ x⟫_ℝ = 0 := by
      rw [← sphereSignedDist_levelSetNormal hR hx]; exact inner_levelSetNormal_levelSetTangent _ x
    rw [hnt_inner, zero_smul, sub_zero]
  have hn_norm : ‖n x‖ = 1 := by
    change ‖levelSetNormal (EuclideanGeometry.sphereSignedDist R) x‖ = 1
    rw [sphereSignedDist_levelSetNormal hR hx, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hR.le), hx, inv_mul_cancel₀ hR.ne']
  change ⟪fderiv ℝ τ x (τ x), n x⟫_ℝ = -R⁻¹
  rw [show τ = rot90CW ∘ n from rfl, fderiv_rot90CW_comp hn_diff,
    show (rot90CW ∘ n) x = τ x from rfl, hfd_n, rot90CW_smul,
    show rot90CW (τ x) = -n x from rot90CW_rot90CW (n x), smul_neg, inner_neg_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, hn_norm, one_pow, mul_one]

/-- Non-vacuity round-trip witness on `airWitnessState` in the circular level-set frame at
$x \in \mathrm{levelSet}\,(\mathrm{sphereSignedDist}\,R)\,0$ ($R > 0$). -/
theorem airWitnessState_slipVars_roundTrip {R : ℝ} (hR : 0 < R) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ EuclideanGeometry.levelSet (EuclideanGeometry.sphereSignedDist R) 0) :
    let n := levelSetNormal (EuclideanGeometry.sphereSignedDist R) x
    let τ := levelSetTangent (EuclideanGeometry.sphereSignedDist R) x
    IsPhysicalSlipVars (consToSlipVars (7 / 5) n τ airWitnessState) ∧
      slipVarsToCons (7 / 5) n τ (consToSlipVars (7 / 5) n τ airWitnessState) =
        airWitnessState ∧
      consToSlipVars (7 / 5) n τ
        (slipVarsToCons (7 / 5) n τ (consToSlipVars (7 / 5) n τ airWitnessState)) =
        consToSlipVars (7 / 5) n τ airWitnessState := by
  have hx_norm : ‖x‖ = R := by
    rw [EuclideanGeometry.levelSet_zero_sphereSignedDist] at hx
    simpa [Metric.mem_sphere, dist_zero_right] using hx
  have hx_ne : x ≠ 0 := norm_pos_iff.mp (hx_norm.symm ▸ hR)
  have hgn : gradient (EuclideanGeometry.sphereSignedDist R) x ≠ 0 := by
    rw [EuclideanGeometry.gradient_sphereSignedDist R hx_ne]
    exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hx_ne)) hx_ne
  have hn := norm_levelSetNormal hgn
  have hτ := norm_levelSetTangent hgn
  have hnt := inner_levelSetNormal_levelSetTangent (EuclideanGeometry.sphereSignedDist R) x
  have hleft := slipVarsToCons_consToSlipVars airWitnessState_isPhysical hn hτ hnt
  refine ⟨(isPhysicalSlipVars_consToSlipVars_iff airWitnessState_isPhysical.one_lt_gamma
    hn hτ hnt airWitnessState_isPhysical.density_pos).mpr airWitnessState_isPhysical, hleft, ?_⟩
  rw [hleft]

/-- Non-vacuity witness for a curved slip-wall potential vortex around the circle $\|x\| = R$
($R > 0$, circulation $\Gamma$, constant $S = 1$, $H = 2 \Gamma^2 / R^2 + 1$): all four
conditions of `\eqref{eq:slipeqv}` and irrotationality $\omega(\mathbf{u})(x) = 0$ hold
simultaneously with curvature $-R^{-1}$. -/
theorem circlePotentialVortexState_slipWall {R Γ : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = R) :
    let φ := EuclideanGeometry.sphereSignedDist R
    let n := levelSetNormal φ
    let τ := levelSetTangent φ
    let H₀ := 2 * Γ ^ 2 / R ^ 2 + 1
    let U : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ := fun y ↦
      slipVarsToCons (7 / 5) (n y) (τ y) ![0, 1, H₀, Γ / ‖y‖]
    let u_n : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ⟪velocity (U y), n y⟫_ℝ
    let u_τ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ⟪velocity (U y), τ y⟫_ℝ
    IsPhysical (7 / 5) (U x) ∧
      u_n x = 0 ∧
      dirDeriv (entropy (7 / 5) ∘ U) (n x) x = 0 ∧
      dirDeriv (totalEnthalpy (7 / 5) ∘ U) (n x) x = 0 ∧
      dirDeriv u_τ (n x) x - u_τ x * levelSetCurvature n τ x = 0 ∧
      vorticity2D (velocity ∘ U) x = 0 := by
  intro φ n τ H₀ U u_n u_τ
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {y | R / 2 < ‖y‖}
  have hΩ : IsOpen Ω := isOpen_lt continuous_const continuous_norm
  have hxΩ : x ∈ Ω := by change R / 2 < ‖x‖; rw [hx]; linarith
  have hΩ_ne : ∀ y ∈ Ω, y ≠ 0 := fun y hy ↦ norm_pos_iff.mp (by linarith [show R / 2 < ‖y‖ from hy])
  have hn_eq : ∀ y ∈ Ω, n y = ‖y‖⁻¹ • y := fun y hy ↦ by
    have hy0 := hΩ_ne y hy
    rw [show n y = levelSetNormal φ y from rfl,
      levelSetNormal_eq_gradient ((EuclideanGeometry.isEikonalOn_sphereSignedDist R).2 y hy0),
      EuclideanGeometry.gradient_sphereSignedDist R hy0]
  have hn_unit : ∀ y ∈ Ω, ‖n y‖ = 1 := fun y hy ↦ by
    have hy0 := hΩ_ne y hy
    rw [hn_eq y hy, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0)]
  have hτ_unit : ∀ y ∈ Ω, ‖τ y‖ = 1 := fun y hy ↦ by
    rw [show τ y = rot90CW (n y) from rfl, norm_rot90CW, hn_unit y hy]
  have hnt_nhds : ∀ y ∈ Ω, ⟪n y, τ y⟫_ℝ = 0 := fun y _ ↦ inner_levelSetNormal_levelSetTangent φ y
  have hV_phys : ∀ y ∈ Ω, IsPhysicalSlipVars ![0, 1, H₀, Γ / ‖y‖] := fun y hy ↦ by
    have hy_gt : R / 2 < ‖y‖ := hy
    have hy_pos : 0 < ‖y‖ := by linarith
    have hnorm_sq : R ^ 2 / 4 < ‖y‖ ^ 2 := by nlinarith
    have hdiv : Γ ^ 2 / (2 * ‖y‖ ^ 2) ≤ 2 * Γ ^ 2 / R ^ 2 := by
      have h1 : 0 ≤ Γ ^ 2 := sq_nonneg Γ
      have h3 : R ^ 2 ≤ 4 * ‖y‖ ^ 2 := by linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [isPhysicalSlipVars_iff]
    refine ⟨one_pos, ?_⟩
    change (0 ^ 2 + (Γ / ‖y‖) ^ 2) / 2 < H₀
    rw [show (0 ^ 2 + (Γ / ‖y‖) ^ 2) / 2 = Γ ^ 2 / (2 * ‖y‖ ^ 2) by ring]
    linarith
  have hcons_on : ∀ y ∈ Ω, consToSlipVars (7 / 5) (n y) (τ y) (U y) = ![0, 1, H₀, Γ / ‖y‖] :=
    fun y hy ↦ consToSlipVars_slipVarsToCons (by norm_num) (hn_unit y hy) (hτ_unit y hy)
      (hnt_nhds y hy) (hV_phys y hy)
  have hun_on : ∀ y ∈ Ω, u_n y = 0 := fun y hy ↦ by
    have h := congr_fun (hcons_on y hy) 0; rw [consToSlipVars_zero] at h; exact h
  have hS_on : ∀ y ∈ Ω, entropy (7 / 5) (U y) = 1 := fun y hy ↦ by
    have h := congr_fun (hcons_on y hy) 1; rw [consToSlipVars_one] at h; exact h
  have hH_on : ∀ y ∈ Ω, totalEnthalpy (7 / 5) (U y) = H₀ := fun y hy ↦ by
    have h := congr_fun (hcons_on y hy) 2; rw [consToSlipVars_two] at h; exact h
  have huτ_on : ∀ y ∈ Ω, u_τ y = Γ / ‖y‖ := fun y hy ↦ by
    have h := congr_fun (hcons_on y hy) 3; rw [consToSlipVars_three] at h; exact h
  have hnorm_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) x := by
    convert differentiableAt_id.norm ℝ (hΩ_ne x hxΩ)
    rfl
  have hnorm_inv_diff := hnorm_diff.inv (norm_ne_zero_iff.mpr (hΩ_ne x hxΩ))
  have hun_diff : DifferentiableAt ℝ u_n x :=
    (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [hΩ.mem_nhds hxΩ] with y hy; exact hun_on y hy)
  have huτ_diff : DifferentiableAt ℝ u_τ x :=
    (hnorm_inv_diff.const_mul Γ).congr_of_eventuallyEq (by
      filter_upwards [hΩ.mem_nhds hxΩ] with y hy; rw [huτ_on y hy, div_eq_mul_inv]; rfl)
  have hdir_const : ∀ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (c : ℝ),
      (∀ y ∈ Ω, f y = c) → ∀ w, dirDeriv f w x = 0 := fun f c h w ↦ by
    have hev : f =ᶠ[𝓝 x] fun _ ↦ c := by filter_upwards [hΩ.mem_nhds hxΩ] with y hy; exact h y hy
    rw [dirDeriv_def, hev.fderiv_eq, fderiv_const_apply]; rfl
  have hdS : dirDeriv (entropy (7 / 5) ∘ U) (n x) x = 0 :=
    hdir_const (entropy (7 / 5) ∘ U) 1 hS_on (n x)
  have hdH : dirDeriv (totalEnthalpy (7 / 5) ∘ U) (n x) x = 0 :=
    hdir_const (totalEnthalpy (7 / 5) ∘ U) H₀ hH_on (n x)
  have hnorm_dir : dirDeriv (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) (n x) x = 1 := by
    have hgrad : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) (n x) x := by
      have h := (EuclideanGeometry.hasGradientAt_sphereSignedDist R (hΩ_ne x hxΩ)).add_const R
      rw [show (fun y ↦ φ y + R) = fun y ↦ ‖y‖ from funext fun y ↦ by
        dsimp only [φ]; rw [EuclideanGeometry.sphereSignedDist_apply]; ring,
        hx, ← sphereSignedDist_levelSetNormal hR hx] at h
      exact h
    rw [dirDeriv_def, hgrad.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply,
      real_inner_self_eq_norm_sq, hn_unit x hxΩ, one_pow]
  have hrob : dirDeriv u_τ (n x) x - u_τ x * levelSetCurvature n τ x = 0 := by
    have hev : u_τ =ᶠ[𝓝 x] fun y ↦ Γ / ‖y‖ := by
      filter_upwards [hΩ.mem_nhds hxΩ] with y hy; exact huτ_on y hy
    rw [dirDeriv_def, hev.fderiv_eq, fderiv_div_apply (differentiableAt_const Γ) hnorm_diff
      (norm_ne_zero_iff.mpr (hΩ_ne x hxΩ)) (n x), fderiv_const_apply, zero_apply, zero_mul,
      zero_sub, ← dirDeriv_def, hnorm_dir, huτ_on x hxΩ, hx,
      sphereSignedDist_levelSetCurvature hR hx]
    ring
  have hvort : vorticity2D (velocity ∘ U) x = 0 := by
    have hC2 : ContDiffOn ℝ 2 φ Ω := fun y hy ↦
      ((contDiffAt_norm ℝ (hΩ_ne y hy)).sub contDiffAt_const).contDiffWithinAt
    have heik : EuclideanGeometry.IsEikonalOn φ Ω :=
      (EuclideanGeometry.isEikonalOn_sphereSignedDist R).mono hΩ_ne
    have hgn_ev : n =ᶠ[𝓝 x] gradient φ := by
      filter_upwards [hΩ.mem_nhds hxΩ] with y hy
      exact levelSetNormal_eq_gradient_of_isEikonalOn heik hy
    have hgt_ev : τ =ᶠ[𝓝 x] rot90CW ∘ gradient φ :=
      hgn_ev.mono fun y hy ↦ congr_arg rot90CW hy
    have hframe : (velocity ∘ U) =ᶠ[𝓝 x] fun y ↦ u_n y • gradient φ y +
        u_τ y • (rot90CW ∘ gradient φ) y := by
      filter_upwards [hΩ.mem_nhds hxΩ, hgn_ev, hgt_ev] with y hy hgn hgt
      change velocity (U y) = u_n y • gradient φ y + u_τ y • (rot90CW ∘ gradient φ) y
      rw [← hgn, ← hgt]
      exact orthonormal_decomp_two (hn_unit y hy) (hτ_unit y hy) (hnt_nhds y hy) (velocity (U y))
    have hframe1 : (fun y ↦ (velocity ∘ U) y 1) =ᶠ[𝓝 x]
        fun y ↦ (u_n y • gradient φ y + u_τ y • (rot90CW ∘ gradient φ) y) 1 :=
      hframe.mono fun y hy ↦ congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hy
    have hframe0 : (fun y ↦ (velocity ∘ U) y 0) =ᶠ[𝓝 x]
        fun y ↦ (u_n y • gradient φ y + u_τ y • (rot90CW ∘ gradient φ) y) 0 :=
      hframe.mono fun y hy ↦ congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hy
    have hvort_iff := vorticity2D_eq_zero_iff_slip_rot90CW hΩ hC2 heik hxΩ hun_diff huτ_diff
      (hdir_const u_n 0 hun_on (rot90CW (gradient φ x)))
    dsimp only at hvort_iff
    rw [vorticity2D_def, hframe1.fderiv_eq, hframe0.fderiv_eq, ← vorticity2D_def, hvort_iff,
      levelSetCurvature_def, ← hgt_ev.fderiv_eq, ← hgn_ev.eq_of_nhds, ← hgt_ev.eq_of_nhds,
      ← levelSetCurvature_def]
    exact sub_eq_zero.mp hrob
  exact ⟨isPhysical_slipVarsToCons (by norm_num) (hV_phys x hxΩ),
    hun_on x hxΩ, hdS, hdH, hrob, hvort⟩

end Witnesses

end Papers.arxiv_2312_07170
