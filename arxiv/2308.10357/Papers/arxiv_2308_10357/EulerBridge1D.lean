module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianyi Zeng, "An Explicit Fourth-Order
   Hybrid-Variable Method for Euler Equations with A Residual-Consistent Viscosity",
   arXiv:2308.10357, https://arxiv.org/abs/2308.10357v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10357.Defs
public import PaperLib.Analysis.CompressibleEuler.Entropy
public import PaperLib.Analysis.CompressibleEuler.EntropyPair
public import PaperLib.Analysis.CompressibleEuler.GQL

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 1D Compressible Euler Characteristic Decomposition and Canonical Bridges (`arXiv:2308.10357v1`)

Relocated 1D Euler flux Jacobian, closed-form right/left eigenvector matrices, Fréchet derivatives,
canonical `PaperLib` `CompressibleEuler` (`Entropy`, `EntropyPair`, `GQL`) bridges, and 1D
Euler specializations of the hybrid-variable (HV) semi-discrete operators from Section 2 of
Xianyi Zeng, *An Explicit Fourth-Order Hybrid-Variable Method for Euler Equations with A
Residual-Consistent Viscosity* (`arXiv:2308.10357v1`), proved under standard Lean axioms.

## Main declarations

* `eulerJacobian1D`, `eulerRightEigenvectors1D`, `eulerLeftEigenvectors1D`, `eulerEigenvalues1D`,
  `eulerLeft_mul_right_eigenvectors1D`, `eulerJacobian1D_eq_char_decomp`,
  `hasFDerivAt_eulerFlux1D`, `hasDerivAt_eulerFlux1D_coord`, `hasFDerivAt_eulerFlux1D_char_decomp`:
  closed-form 1D Euler flux Jacobian, characteristic factorization, and Fréchet differentiation
  (`eq:hv_1d_node`).
* `eulerState_eq_consToFin`, `eulerState1D_eq_consToFin`, `finToCons_eulerState1D`,
  `velocity1D_eq_velocityOfCons`, `internalEnergy1D_eq_internalEnergyOfCons`,
  `pressure_eq_eulerPressureOfCons`, `pressure1D_eq_eulerPressureOfCons`,
  `eulerFlux_eq_eulerFlux_consToFin`, `eulerFlux1D_eq_eulerFlux`,
  `eulerFluxJacMatrix_1D_eq_eulerJacobian1D`, `eulerFluxJacEigvals_1D_eq_eulerEigenvalues1D`,
  `eulerFluxJacEigvecMatrix_1D_eq_eulerRightEigenvectors1D`,
  `eulerFluxJacLeftEigMatrix_1D_eq_eulerLeftEigenvectors1D`,
  `eulerJacobian1D_eq_char_decomp_of_admissible`: exact alignment between the Section 2 1D/multi-D
  definitions in `Defs` and the canonical `CompressibleEuler` library (`Entropy`, `EntropyPair`,
  `GQL`).
* `eulerRightEigenvectors1DOf`, `eulerLeftEigenvectors1DOf`, `eulerEigenvalues1DOf`,
  `hvEulerSemiNodeRhs1D`, `hvEulerViscousNodeRhs1D`, `hvEulerViscousCellRhs1D`,
  `sum_hvEulerViscousCellRhs1D_periodic_eq_zero`, `hvEulerSemiNodeRhs1D_eq_GQL`,
  `hvEulerSemiNodeRhs1D_eq_GQL_inv`: 1D Euler specializations of the inviscid and viscous HV
  operators (`eq:hv_1d_node`, `eq:hv_av_semi_cell`, `eq:hv_av_semi_node`), periodic conservation,
  and alignment with `CompressibleEuler.GQL`.

## Source correspondence

* `section_hv.tex`:
  - `eq:hv_euler`–`eq:hv_sps` (L1–30): `eulerState_eq_consToFin`,
    `pressure_eq_eulerPressureOfCons`, `eulerFlux_eq_eulerFlux_consToFin`, `soundSpeed1D_pos`,
    `soundSpeed1D_sq_eq`.
  - `eq:hv_1d_node` (L48–52): `eulerJacobian1D`, `eulerRightEigenvectors1D`,
    `eulerLeftEigenvectors1D`, `eulerEigenvalues1D`, `eulerLeft_mul_right_eigenvectors1D`,
    `eulerJacobian1D_eq_char_decomp`, `hasFDerivAt_eulerFlux1D`, `hasDerivAt_eulerFlux1D_coord`,
    `hasFDerivAt_eulerFlux1D_char_decomp`, `eulerJacobian1D_eq_char_decomp_of_admissible`,
    `hvEulerSemiNodeRhs1D`, `hvEulerSemiNodeRhs1D_eq_GQL`.
  - `eq:hv_av_semi_cell`–`eq:hv_av_semi_node` (L101–120): `hvEulerViscousCellRhs1D`,
    `sum_hvEulerViscousCellRhs1D_periodic_eq_zero`, `hvEulerViscousNodeRhs1D`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_10357

open CompressibleEuler PaperLib.CompressibleEuler
open scoped Matrix

/-! ### 1. 1D Euler Flux Jacobian, Eigenvectors, and Fréchet Derivatives -/

section EulerJacobian1D

/-- Flux Jacobian `J = ∂F/∂W` of the 1D polytropic Euler equations in terms of velocity `v`,
specific total enthalpy `H = E + p / ρ`, and heat ratio `γ`. -/
noncomputable def eulerJacobian1D (γ v H : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => 1
    | 0, 2 => 0
    | 1, 0 => (γ - 3) / 2 * v ^ 2
    | 1, 1 => (3 - γ) * v
    | 1, 2 => γ - 1
    | 2, 0 => ((γ - 1) / 2 * v ^ 2 - H) * v
    | 2, 1 => H - (γ - 1) * v ^ 2
    | 2, 2 => γ * v

/-- Definitional unfolding of `eulerJacobian1D`. -/
theorem eulerJacobian1D_def (γ v H : ℝ) :
    eulerJacobian1D γ v H =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 0
        | 0, 1 => 1
        | 0, 2 => 0
        | 1, 0 => (γ - 3) / 2 * v ^ 2
        | 1, 1 => (3 - γ) * v
        | 1, 2 => γ - 1
        | 2, 0 => ((γ - 1) / 2 * v ^ 2 - H) * v
        | 2, 1 => H - (γ - 1) * v ^ 2
        | 2, 2 => γ * v := by rfl

/-- Right-eigenvector matrix `R` of the 1D Euler flux Jacobian (`J = R Λ R⁻¹`), parameterized by
velocity `v`, sound speed `c`, and specific total enthalpy `H`. -/
noncomputable def eulerRightEigenvectors1D (v c H : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 1
    | 0, 2 => 1
    | 1, 0 => v - c
    | 1, 1 => v
    | 1, 2 => v + c
    | 2, 0 => H - v * c
    | 2, 1 => v ^ 2 / 2
    | 2, 2 => H + v * c

/-- Definitional unfolding of `eulerRightEigenvectors1D`. -/
theorem eulerRightEigenvectors1D_def (v c H : ℝ) :
    eulerRightEigenvectors1D v c H =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 1
        | 0, 1 => 1
        | 0, 2 => 1
        | 1, 0 => v - c
        | 1, 1 => v
        | 1, 2 => v + c
        | 2, 0 => H - v * c
        | 2, 1 => v ^ 2 / 2
        | 2, 2 => H + v * c := by rfl

/-- Inverse eigenvector matrix `R⁻¹` of the 1D Euler flux Jacobian when
`H - v² / 2 = c² / (γ - 1)`. -/
noncomputable def eulerLeftEigenvectors1D (γ v c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let b₂ := (γ - 1) / c ^ 2
  let b₁ := b₂ * v ^ 2 / 2
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => (b₁ + v / c) / 2
    | 0, 1 => -(b₂ * v + 1 / c) / 2
    | 0, 2 => b₂ / 2
    | 1, 0 => 1 - b₁
    | 1, 1 => b₂ * v
    | 1, 2 => -b₂
    | 2, 0 => (b₁ - v / c) / 2
    | 2, 1 => -(b₂ * v - 1 / c) / 2
    | 2, 2 => b₂ / 2

/-- Definitional unfolding of `eulerLeftEigenvectors1D`. -/
theorem eulerLeftEigenvectors1D_def (γ v c : ℝ) :
    eulerLeftEigenvectors1D γ v c =
      let b₂ := (γ - 1) / c ^ 2
      let b₁ := b₂ * v ^ 2 / 2
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => (b₁ + v / c) / 2
        | 0, 1 => -(b₂ * v + 1 / c) / 2
        | 0, 2 => b₂ / 2
        | 1, 0 => 1 - b₁
        | 1, 1 => b₂ * v
        | 1, 2 => -b₂
        | 2, 0 => (b₁ - v / c) / 2
        | 2, 1 => -(b₂ * v - 1 / c) / 2
        | 2, 2 => b₂ / 2 := by rfl

/-- Characteristic speeds `λ = [v - c, v, v + c]^T` of the 1D Euler flux Jacobian. -/
def eulerEigenvalues1D (v c : ℝ) : Fin 3 → ℝ :=
  ![v - c, v, v + c]

/-- Definitional unfolding of `eulerEigenvalues1D`. -/
theorem eulerEigenvalues1D_def (v c : ℝ) :
    eulerEigenvalues1D v c = ![v - c, v, v + c] := by rfl

@[simp]
theorem eulerEigenvalues1D_zero (v c : ℝ) : eulerEigenvalues1D v c 0 = v - c := by rfl

@[simp]
theorem eulerEigenvalues1D_one (v c : ℝ) : eulerEigenvalues1D v c 1 = v := by rfl

@[simp]
theorem eulerEigenvalues1D_two (v c : ℝ) : eulerEigenvalues1D v c 2 = v + c := by rfl

/-- Closed-form invertibility `R⁻¹ R = I` of the 1D Euler characteristic matrix when
`H = v² / 2 + c² / (γ - 1)`. -/
theorem eulerLeft_mul_right_eigenvectors1D {γ v c H : ℝ} (hγ : γ ≠ 1) (hc : c ≠ 0)
    (hH : H = v ^ 2 / 2 + c ^ 2 / (γ - 1)) :
    eulerLeftEigenvectors1D γ v c * eulerRightEigenvectors1D v c H = 1 := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eulerLeftEigenvectors1D_def, eulerRightEigenvectors1D_def, Matrix.mul_apply,
      Fin.sum_univ_three, hH] <;>
    field_simp [hγ1, hc] <;> ring

/-- Closed-form characteristic decomposition `J = R diag(v - c, v, v + c) R⁻¹` of the 1D Euler
flux Jacobian (`eq:hv_1d_node`). -/
theorem eulerJacobian1D_eq_char_decomp {γ v c H : ℝ} (hγ : γ ≠ 1) (hc : c ≠ 0)
    (hH : H = v ^ 2 / 2 + c ^ 2 / (γ - 1)) :
    eulerJacobian1D γ v H =
      eulerRightEigenvectors1D v c H * Matrix.diagonal (eulerEigenvalues1D v c) *
        eulerLeftEigenvectors1D γ v c := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eulerJacobian1D_def, eulerRightEigenvectors1D_def, eulerLeftEigenvectors1D_def,
      eulerEigenvalues1D_def, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_three, hH] <;>
    field_simp [hγ1, hc] <;> ring

private lemma hasFDerivAt_fun_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hgx : g x ≠ 0) :
    HasFDerivAt (fun y ↦ f y / g y) ((g x)⁻¹ • f' - (f x / g x ^ 2) • g') x := by
  have hinv : HasFDerivAt (fun y ↦ (g y)⁻¹) (-(g x ^ 2)⁻¹ • g') x :=
    (hasDerivAt_inv hgx).comp_hasFDerivAt x hg
  convert hf.mul hinv using 1
  · ext y
    simp [div_eq_mul_inv]
  · ext u
    simp [sub_eq_add_neg]
    ring

/-- Exact Fréchet derivative `∂F/∂W = J(γ, v, H)` of the 1D Euler flux vector (`eq:hv_1d_node`) at
`W = eulerState1D ρ v E` (`ρ ≠ 0`) with specific total enthalpy `H = E + p(W) / ρ`. -/
theorem hasFDerivAt_eulerFlux1D (γ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (v E : ℝ) :
    let W := eulerState1D ρ v E
    let H := E + pressure1D γ W / ρ
    HasFDerivAt (eulerFlux1D γ)
      (Matrix.toLin' (eulerJacobian1D γ v H)).toContinuousLinearMap W := by
  intro W H
  let p₀ : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p₁ : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  let p₂ : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  have hp₀ : HasFDerivAt (fun V : Fin 3 → ℝ ↦ V 0) p₀ W := p₀.hasFDerivAt
  have hp₁ : HasFDerivAt (fun V : Fin 3 → ℝ ↦ V 1) p₁ W := p₁.hasFDerivAt
  have hp₂ : HasFDerivAt (fun V : Fin 3 → ℝ ↦ V 2) p₂ W := p₂.hasFDerivAt
  have hW0 : W 0 ≠ 0 := by simpa [W] using hρ
  have h2W0 : 2 * W 0 ≠ 0 := mul_ne_zero two_ne_zero hW0
  have hp1sq : HasFDerivAt (fun V : Fin 3 → ℝ ↦ V 1 ^ 2) ((2 • W 1 ^ 1) • p₁) W :=
    hp₁.pow 2
  have hkin : HasFDerivAt (fun V : Fin 3 → ℝ ↦ V 1 ^ 2 / (2 * V 0))
      ((2 * W 0)⁻¹ • ((2 • W 1 ^ 1) • p₁) -
        (W 1 ^ 2 / (2 * W 0) ^ 2) • ((2 : ℝ) • p₀)) W :=
    hasFDerivAt_fun_div hp1sq (hp₀.const_mul 2) h2W0
  have hpres : HasFDerivAt (pressure1D γ)
      ((γ - 1) • (p₂ - ((2 * W 0)⁻¹ • ((2 • W 1 ^ 1) • p₁) -
        (W 1 ^ 2 / (2 * W 0) ^ 2) • ((2 : ℝ) • p₀)))) W := by
    rw [show pressure1D γ = fun V ↦ (γ - 1) * (V 2 - V 1 ^ 2 / (2 * V 0)) from
      funext fun V ↦ pressure1D_apply γ V]
    exact (hp₂.sub hkin).const_mul (γ - 1)
  let dmom : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ((W 0)⁻¹ • ((2 • W 1 ^ 1) • p₁) - (W 1 ^ 2 / W 0 ^ 2) • p₀) +
      (γ - 1) • (p₂ - ((2 * W 0)⁻¹ • ((2 • W 1 ^ 1) • p₁) -
        (W 1 ^ 2 / (2 * W 0) ^ 2) • ((2 : ℝ) • p₀)))
  let dene : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    (W 2 + pressure1D γ W) • ((W 0)⁻¹ • p₁ - (W 1 / W 0 ^ 2) • p₀) +
      (W 1 / W 0) • (p₂ + (γ - 1) • (p₂ - ((2 * W 0)⁻¹ • ((2 • W 1 ^ 1) • p₁) -
        (W 1 ^ 2 / (2 * W 0) ^ 2) • ((2 : ℝ) • p₀))))
  have hmom : HasFDerivAt (fun V : Fin 3 → ℝ ↦ V 1 ^ 2 / V 0 + pressure1D γ V) dmom W :=
    (hasFDerivAt_fun_div hp1sq hp₀ hW0).add hpres
  have hvel : HasFDerivAt (fun V : Fin 3 → ℝ ↦ V 1 / V 0)
      ((W 0)⁻¹ • p₁ - (W 1 / W 0 ^ 2) • p₀) W :=
    hasFDerivAt_fun_div hp₁ hp₀ hW0
  have hene : HasFDerivAt (fun V : Fin 3 → ℝ ↦ (V 2 + pressure1D γ V) * (V 1 / V 0)) dene W :=
    (hp₂.add hpres).mul hvel
  have hpi : HasFDerivAt (eulerFlux1D γ) (ContinuousLinearMap.pi ![p₁, dmom, dene]) W :=
    hasFDerivAt_pi.mpr fun i ↦ by
      fin_cases i
      · change HasFDerivAt (fun x ↦ eulerFlux1D γ x 0) p₁ W
        simpa only [eulerFlux1D_zero] using hp₁
      · change HasFDerivAt (fun x ↦ eulerFlux1D γ x 1) dmom W
        simpa only [eulerFlux1D_one] using hmom
      · change HasFDerivAt (fun x ↦ eulerFlux1D γ x 2) dene W
        simpa only [eulerFlux1D_two] using hene
  refine hpi.congr_fderiv ?_
  ext δW i
  fin_cases i
  · simp [eulerJacobian1D_def, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      p₁]
  · simp [dmom, eulerJacobian1D_def, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, W, p₀, p₁, p₂]
    field_simp [hρ]
    ring
  · simp [dene, eulerJacobian1D_def, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, W, H, p₀, p₁, p₂]
    field_simp [hρ]
    ring

/-- Coordinate-wise partial derivatives `∂F_i/∂W_c(W) = J_{ic}` of the 1D Euler flux vector along
standard basis perturbations `W + t e_c` at `W = eulerState1D ρ v E` (`ρ ≠ 0`). -/
theorem hasDerivAt_eulerFlux1D_coord (γ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (v E : ℝ) (i c : Fin 3) :
    let W := eulerState1D ρ v E
    let H := E + pressure1D γ W / ρ
    HasDerivAt (fun t : ℝ ↦ eulerFlux1D γ (W + t • Pi.single c 1) i)
      (eulerJacobian1D γ v H i c) 0 := by
  intro W H
  have hline : HasDerivAt (fun t : ℝ ↦ W + t • (Pi.single c (1 : ℝ) : Fin 3 → ℝ))
      (Pi.single c (1 : ℝ) : Fin 3 → ℝ) 0 := by
    simpa using
      ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single c (1 : ℝ) : Fin 3 → ℝ)).const_add W
  have hcomp : HasDerivAt (fun t : ℝ ↦ eulerFlux1D γ (W + t • Pi.single c 1))
      ((Matrix.toLin' (eulerJacobian1D γ v H)).toContinuousLinearMap (Pi.single c 1)) 0 :=
    (hasFDerivAt_eulerFlux1D γ hρ v E).comp_hasDerivAt_of_eq 0 hline (by simp [W])
  have hcoord :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
      0 hcomp
  refine hcoord.congr_deriv ?_
  simp only [ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases c <;> simp

end EulerJacobian1D

/-! ### 2. Canonical `CompressibleEuler` Bridges and Sound-Speed Characteristic Factorization -/

section CanonicalBridges

/-- Bridge between the multi-dimensional conservative state `eulerState ρ v E` and the canonical
`CompressibleEuler.consToFin` isomorphism. -/
theorem eulerState_eq_consToFin {d : ℕ} (ρ : ℝ) (v : Fin d → ℝ) (E : ℝ) :
    eulerState ρ v E = consToFin (ρ, ρ • WithLp.toLp 2 v, ρ * E) := by
  ext k
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · simp [eulerState_zero]
  · refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [show (Fin.last d).succ = Fin.last (d + 1) by ext; simp]
      simp [eulerState_energy]
    · simp [eulerState_momentum]

/-- Bridge between the 1D conservative state `eulerState1D ρ v E` and `consToFin`. -/
theorem eulerState1D_eq_consToFin (ρ v E : ℝ) :
    eulerState1D ρ v E = consToFin (ρ, ρ • WithLp.toLp 2 ![v], ρ * E) := by
  ext k
  fin_cases k
  · simp
  · change eulerState1D ρ v E (0 : Fin 1).castSucc.succ =
      consToFin (ρ, ρ • WithLp.toLp 2 ![v], ρ * E) (0 : Fin 1).castSucc.succ
    rw [consToFin_momentum_idx]
    simp
  · change eulerState1D ρ v E (Fin.last 2) =
      consToFin (ρ, ρ • WithLp.toLp 2 ![v], ρ * E) (Fin.last 2)
    rw [consToFin_last_idx]
    simp

/-- Inverse bridge applying `CompressibleEuler.finToCons` to `eulerState1D ρ v E`. -/
theorem finToCons_eulerState1D (ρ v E : ℝ) :
    finToCons (eulerState1D ρ v E) = (ρ, ρ • WithLp.toLp 2 ![v], ρ * E) := by
  rw [eulerState1D_eq_consToFin, finToCons_consToFin]

/-- Bridge between 1D primitive velocity `velocity1D W` and `CompressibleEuler.velocityOfCons`. -/
theorem velocity1D_eq_velocityOfCons (W : Fin 3 → ℝ) :
    velocity1D W = velocityOfCons (finToCons W) 0 := by
  rw [velocity1D_apply, velocityOfCons_apply, finToCons_fst, finToCons_momentum_apply]
  rfl

/-- Bridge between 1D specific internal energy `internalEnergy1D W` and volumetric internal energy
`CompressibleEuler.internalEnergyOfCons` whenever `W 0 ≠ 0`. -/
theorem internalEnergy1D_eq_internalEnergyOfCons {W : Fin 3 → ℝ} (hρ : W 0 ≠ 0) :
    W 0 * internalEnergy1D W = internalEnergyOfCons (finToCons W) := by
  have hnorm : ‖(finToCons W).2.1‖ ^ 2 = W 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp
  rw [internalEnergy1D_apply, internalEnergyOfCons_def, kineticEnergyOfCons_def, hnorm,
    finToCons_fst, finToCons_energy]
  change W 0 * (W 2 / W 0 - (W 1 / W 0) ^ 2 / 2) = W 2 - W 1 ^ 2 / (2 * W 0)
  field_simp [hρ]

/-- Bridge between multi-dimensional polytropic pressure `eulerPressure γ ρ v E` and
`CompressibleEuler.eulerPressureOfCons` whenever `ρ ≠ 0`. -/
theorem pressure_eq_eulerPressureOfCons {d : ℕ} (γ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (v : Fin d → ℝ) (E : ℝ) :
    eulerPressure γ ρ v E = eulerPressureOfCons γ (ρ, ρ • WithLp.toLp 2 v, ρ * E) := by
  have hnorm : ‖ρ • WithLp.toLp 2 v‖ ^ 2 = ρ ^ 2 * ∑ i : Fin d, v i ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  rw [eulerPressure_apply, eulerPressureOfCons_def, hnorm]
  field_simp [hρ]

/-- Bridge between 1D pressure `pressure1D γ W` and `CompressibleEuler.eulerPressureOfCons`. -/
theorem pressure1D_eq_eulerPressureOfCons (γ : ℝ) (W : Fin 3 → ℝ) :
    pressure1D γ W = eulerPressureOfCons γ (finToCons W) := by
  have hnorm : ‖(finToCons W).2.1‖ ^ 2 = W 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp
  rw [pressure1D_apply, eulerPressureOfCons_def, hnorm, finToCons_fst, finToCons_energy]
  rfl

/-- Column `j` of the multi-dimensional flux matrix `eulerFlux` coincides with `consToFin`
applied to `CompressibleEuler.eulerFlux` whenever `ρ ≠ 0`. -/
theorem eulerFlux_eq_eulerFlux_consToFin {d : ℕ} (γ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (v : Fin d → ℝ) (E : ℝ) (j : Fin d) :
    (fun i ↦ eulerFlux ρ v E (eulerPressure γ ρ v E) i j) =
      consToFin (CompressibleEuler.eulerFlux γ j (ρ, ρ • WithLp.toLp 2 v, ρ * E)) := by
  have hp : eulerPressure γ ρ v E =
      eulerPressureOfCons γ (ρ, ρ • WithLp.toLp 2 v, ρ * E) :=
    pressure_eq_eulerPressureOfCons γ hρ v E
  ext a
  refine Fin.cases ?_ (fun k ↦ ?_) a
  · simp [eulerFlux_mass]
  · refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · rw [show (Fin.last d).succ = Fin.last (d + 1) by ext; simp]
      rw [eulerFlux_energy, consToFin_last_idx, CompressibleEuler.eulerFlux_energy, ← hp]
      simp [mul_div_cancel_left₀ _ hρ]
    · rw [eulerFlux_momentum, consToFin_momentum_idx, CompressibleEuler.eulerFlux_momentum, ← hp]
      simp [mul_div_cancel_left₀ _ hρ, PiLp.single_apply, eq_comm]
      ring

/-- Bridge between 1D flux `eulerFlux1D γ W` and `CompressibleEuler.eulerFlux γ 0`. -/
theorem eulerFlux1D_eq_eulerFlux (γ : ℝ) (W : Fin 3 → ℝ) :
    eulerFlux1D γ W = consToFin (CompressibleEuler.eulerFlux γ 0 (finToCons W)) := by
  have hp := pressure1D_eq_eulerPressureOfCons γ W
  ext k
  fin_cases k
  · simp [eulerFlux1D_zero]
  · change eulerFlux1D γ W 1 =
      consToFin (CompressibleEuler.eulerFlux γ 0 (finToCons W)) (0 : Fin 1).castSucc.succ
    rw [eulerFlux1D_one, consToFin_momentum_idx, CompressibleEuler.eulerFlux_momentum,
      PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
      PiLp.single_apply, finToCons_fst, finToCons_momentum_apply, ← hp]
    simp only [Fin.isValue, ↓reduceIte, mul_one]
    change W 1 ^ 2 / W 0 + pressure1D γ W = W 1 / W 0 * W 1 + pressure1D γ W
    ring
  · change eulerFlux1D γ W 2 =
      consToFin (CompressibleEuler.eulerFlux γ 0 (finToCons W)) (Fin.last 2)
    rw [eulerFlux1D_two, consToFin_last_idx, CompressibleEuler.eulerFlux_energy, finToCons_fst,
      finToCons_momentum_apply, finToCons_energy, ← hp]
    rfl

private lemma euler_finToCons_state_aux (γ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (v E : ℝ) :
    let W := eulerState1D ρ v E
    (finToCons W).1 = ρ ∧
      velocityOfCons (finToCons W) = WithLp.toLp 2 ![v] ∧
      eulerPressureOfCons γ (finToCons W) = pressure1D γ W ∧
      ((finToCons W).2.2 + eulerPressureOfCons γ (finToCons W)) / (finToCons W).1 =
        E + pressure1D γ W / ρ ∧
      Real.sqrt (polytropicSoundSpeedSq γ (finToCons W).1 (eulerPressureOfCons γ (finToCons W))) =
        soundSpeed1D γ W := by
  intro W
  have hfst : (finToCons W).1 = ρ := by simp [W]
  have hvel : velocityOfCons (finToCons W) = WithLp.toLp 2 ![v] := by
    ext i
    fin_cases i
    change velocityOfCons (finToCons W) 0 = WithLp.toLp 2 ![v] 0
    rw [← velocity1D_eq_velocityOfCons]
    exact velocity1D_eulerState1D hρ v E
  have hp : eulerPressureOfCons γ (finToCons W) = pressure1D γ W :=
    (pressure1D_eq_eulerPressureOfCons γ W).symm
  have hH : ((finToCons W).2.2 + eulerPressureOfCons γ (finToCons W)) / (finToCons W).1 =
      E + pressure1D γ W / ρ := by
    rw [hfst, hp, finToCons_energy]
    change (W 2 + pressure1D γ W) / ρ = E + pressure1D γ W / ρ
    simp only [W, eulerState1D_two]
    field_simp [hρ]
  have hc : Real.sqrt (polytropicSoundSpeedSq γ (finToCons W).1
      (eulerPressureOfCons γ (finToCons W))) = soundSpeed1D γ W := by
    rw [hfst, hp, soundSpeed1D_apply, polytropicSoundSpeedSq_def]
    simp [W]
  exact ⟨hfst, hvel, hp, hH, hc⟩

private lemma matrix_entry_eq_mulVec_single {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    M i j = (M *ᵥ Pi.single j (1 : ℝ)) i := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma consToFin3_apply (U : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (i : Fin 3) :
    consToFin U i = ![U.1, U.2.1 0, U.2.2] i := by
  fin_cases i
  · exact consToFin_zero_idx U
  · exact consToFin_momentum_idx U 0
  · exact consToFin_last_idx U

/-- Alignment of `CompressibleEuler.eulerFluxJacMatrix γ 0` with `eulerJacobian1D`. -/
theorem eulerFluxJacMatrix_1D_eq_eulerJacobian1D (γ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (v E : ℝ) :
    let W := eulerState1D ρ v E
    let H := E + pressure1D γ W / ρ
    eulerFluxJacMatrix γ 0 (finToCons W) = eulerJacobian1D γ v H := by
  intro W H
  dsimp only [W, H]
  obtain ⟨_, hvel, _, hH, _⟩ := euler_finToCons_state_aux γ hρ v E
  ext i j
  rw [matrix_entry_eq_mulVec_single (eulerFluxJacMatrix γ 0 (finToCons (eulerState1D ρ v E))) i j,
    eulerFluxJacMatrix_mulVec, eulerFluxJac_def]
  dsimp only
  rw [hvel, hH, consToFin3_apply]
  fin_cases i <;> fin_cases j <;>
    simp [-pressure1D_apply, eulerJacobian1D_def, gqlTestState_def, consInner_def, finToCons_def,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, EuclideanSpace.norm_sq_eq,
      Real.norm_eq_abs, sq_abs, Pi.single_apply, Fin.isValue] <;>
    ring

/-- Alignment of `CompressibleEuler.eulerFluxJacEigvals γ 0` with `eulerEigenvalues1D`. -/
theorem eulerFluxJacEigvals_1D_eq_eulerEigenvalues1D (γ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (v E : ℝ) :
    let W := eulerState1D ρ v E
    eulerFluxJacEigvals γ 0 (finToCons W) = eulerEigenvalues1D v (soundSpeed1D γ W) := by
  intro W
  obtain ⟨_, hvel, _, _, hc⟩ := euler_finToCons_state_aux γ hρ v E
  ext i
  fin_cases i
  · change eulerFluxJacEigvals γ 0 (finToCons W) 0 = eulerEigenvalues1D v (soundSpeed1D γ W) 0
    rw [eulerFluxJacEigvals_zero, hvel, hc, eulerEigenvalues1D_zero]
    rfl
  · change eulerFluxJacEigvals γ 0 (finToCons W) (0 : Fin 1).castSucc.succ =
      eulerEigenvalues1D v (soundSpeed1D γ W) 1
    rw [eulerFluxJacEigvals_momentum, hvel, eulerEigenvalues1D_one]
    rfl
  · change eulerFluxJacEigvals γ 0 (finToCons W) (Fin.last 2) =
      eulerEigenvalues1D v (soundSpeed1D γ W) 2
    rw [eulerFluxJacEigvals_last, hvel, hc, eulerEigenvalues1D_two]
    rfl

/-- Alignment of `CompressibleEuler.eulerFluxJacEigvecMatrix γ 0` with
`eulerRightEigenvectors1D`. -/
theorem eulerFluxJacEigvecMatrix_1D_eq_eulerRightEigenvectors1D (γ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (v E : ℝ) :
    let W := eulerState1D ρ v E
    let H := E + pressure1D γ W / ρ
    eulerFluxJacEigvecMatrix γ 0 (finToCons W) =
      eulerRightEigenvectors1D v (soundSpeed1D γ W) H := by
  intro W H
  dsimp only [W, H]
  obtain ⟨_, hvel, _, hH, hc⟩ := euler_finToCons_state_aux γ hρ v E
  ext i j
  rw [matrix_entry_eq_mulVec_single
      (eulerFluxJacEigvecMatrix γ 0 (finToCons (eulerState1D ρ v E))) i j,
    eulerFluxJacEigvecMatrix_mulVec, eulerFluxJacEigvecLin_def]
  dsimp only
  rw [hvel, hH, hc, consToFin3_apply]
  fin_cases i <;> fin_cases j <;>
    simp [-soundSpeed1D_apply, -pressure1D_apply, eulerRightEigenvectors1D_def, finToCons_def,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, EuclideanSpace.norm_sq_eq,
      Real.norm_eq_abs, sq_abs, Pi.single_apply, Fin.isValue] <;>
    ring

/-- Alignment of `CompressibleEuler.eulerFluxJacLeftEigMatrix γ 0` with
`eulerLeftEigenvectors1D`. -/
theorem eulerFluxJacLeftEigMatrix_1D_eq_eulerLeftEigenvectors1D (γ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (v E : ℝ) :
    let W := eulerState1D ρ v E
    eulerFluxJacLeftEigMatrix γ 0 (finToCons W) =
      eulerLeftEigenvectors1D γ v (soundSpeed1D γ W) := by
  intro W
  dsimp only [W]
  obtain ⟨_, hvel, _, _, hc⟩ := euler_finToCons_state_aux γ hρ v E
  ext i j
  rw [matrix_entry_eq_mulVec_single
      (eulerFluxJacLeftEigMatrix γ 0 (finToCons (eulerState1D ρ v E))) i j,
    eulerFluxJacLeftEigMatrix_mulVec, eulerFluxJacLeftEigLin_def]
  dsimp only
  rw [hvel, hc, consToFin3_apply]
  fin_cases i <;> fin_cases j <;>
    simp [-soundSpeed1D_apply, -pressure1D_apply, eulerLeftEigenvectors1D_def, gqlTestState_def,
      consInner_def, finToCons_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Pi.single_apply, Fin.isValue] <;>
    ring

/-- Positivity of the 1D polytropic sound speed `soundSpeed1D γ W` whenever `0 < γ`, `0 < W 0`,
and `0 < pressure1D γ W`. -/
theorem soundSpeed1D_pos {γ : ℝ} {W : Fin 3 → ℝ} (hγ : 0 < γ) (hρ : 0 < W 0)
    (hp : 0 < pressure1D γ W) :
    0 < soundSpeed1D γ W := by
  rw [soundSpeed1D_apply, Real.sqrt_pos]
  exact div_pos (mul_pos hγ hp) hρ

/-- Enthalpy–sound-speed thermodynamic identity in 1D conservative variables:
`c_s(W)² = (γ - 1) ((E + p(W) / ρ) - v² / 2)` for `W = eulerState1D ρ v E` with `1 < γ`,
`0 < ρ`, and `0 < pressure1D γ W`. -/
theorem soundSpeed1D_sq_eq {γ ρ v E : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ)
    (hp : 0 < pressure1D γ (eulerState1D ρ v E)) :
    soundSpeed1D γ (eulerState1D ρ v E) ^ 2 =
      (γ - 1) * ((E + pressure1D γ (eulerState1D ρ v E) / ρ) - v ^ 2 / 2) := by
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hγpos : 0 < γ := by linarith
  have hp_eq : pressure1D γ (eulerState1D ρ v E) = (γ - 1) * ρ * (E - v ^ 2 / 2) :=
    pressure1D_eulerState1D_apply γ hρ.ne' v E
  have hnonneg : 0 ≤ γ * pressure1D γ (eulerState1D ρ v E) / ρ := by
    have hp0 : 0 ≤ pressure1D γ (eulerState1D ρ v E) := hp.le
    positivity
  rw [soundSpeed1D_apply, eulerState1D_zero, Real.sq_sqrt hnonneg, hp_eq]
  field_simp [hρ.ne', hγ1]
  ring

/-- Combined Fréchet derivative and characteristic decomposition of `eulerFlux1D γ`
(`eq:hv_1d_node`) for `1 < γ`, `0 < ρ`, and `0 < pressure1D γ (eulerState1D ρ v E)`. -/
theorem hasFDerivAt_eulerFlux1D_char_decomp {γ ρ : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ)
    (v E : ℝ) (hp : 0 < pressure1D γ (eulerState1D ρ v E)) :
    let W := eulerState1D ρ v E
    let c := soundSpeed1D γ W
    let H := E + pressure1D γ W / ρ
    HasFDerivAt (eulerFlux1D γ)
      (Matrix.toLin'
        (eulerRightEigenvectors1D v c H * Matrix.diagonal (eulerEigenvalues1D v c) *
          eulerLeftEigenvectors1D γ v c)).toContinuousLinearMap W := by
  intro W c H
  have hγpos : 0 < γ := by linarith
  have hc_pos : 0 < c := soundSpeed1D_pos hγpos (by simpa [W] using hρ) hp
  have hcsq : c ^ 2 = (γ - 1) * (H - v ^ 2 / 2) := soundSpeed1D_sq_eq hγ hρ hp
  have hH : H = v ^ 2 / 2 + c ^ 2 / (γ - 1) := by
    rw [hcsq]
    field_simp [(sub_pos.mpr hγ).ne']
    ring
  rw [← eulerJacobian1D_eq_char_decomp hγ.ne' hc_pos.ne' hH]
  exact hasFDerivAt_eulerFlux1D γ hρ.ne' v E

/-- Characteristic factorization of `eulerJacobian1D` directly from
`GQL.eulerFluxJacMatrix_conj_eigvec` whenever `1 < γ` and `finToCons W ∈ eulerAdmissibleSet 1`. -/
theorem eulerJacobian1D_eq_char_decomp_of_admissible {γ : ℝ} (hγ : 1 < γ)
    {W : Fin 3 → ℝ} (hW : finToCons W ∈ eulerAdmissibleSet 1) :
    let v := velocity1D W
    let c := soundSpeed1D γ W
    let H := totalEnergy1D W + pressure1D γ W / density1D W
    eulerRightEigenvectors1D v c H * Matrix.diagonal (eulerEigenvalues1D v c) *
        eulerLeftEigenvectors1D γ v c =
      eulerJacobian1D γ v H := by
  intro v c H
  have hρpos : 0 < W 0 := hW.1
  have hρ : W 0 ≠ 0 := hρpos.ne'
  have hW_eq : eulerState1D (W 0) v (totalEnergy1D W) = W := by
    simpa only [density1D_apply] using eulerState1D_density_velocity_totalEnergy hρ
  have hP := isUnit_eulerFluxJacEigvecMatrix_det hγ 0 hW
  have hconj := eulerFluxJacMatrix_conj_eigvec hγ 0 hW
  have hdecomp :
      eulerFluxJacEigvecMatrix γ 0 (finToCons W) *
          Matrix.diagonal (eulerFluxJacEigvals γ 0 (finToCons W)) *
          eulerFluxJacLeftEigMatrix γ 0 (finToCons W) =
        eulerFluxJacMatrix γ 0 (finToCons W) := by
    rw [← inv_eulerFluxJacEigvecMatrix_eq hγ 0 hW, ← hconj]
    calc
      eulerFluxJacEigvecMatrix γ 0 (finToCons W) *
            ((eulerFluxJacEigvecMatrix γ 0 (finToCons W))⁻¹ *
              eulerFluxJacMatrix γ 0 (finToCons W) *
              eulerFluxJacEigvecMatrix γ 0 (finToCons W)) *
            (eulerFluxJacEigvecMatrix γ 0 (finToCons W))⁻¹
          = (eulerFluxJacEigvecMatrix γ 0 (finToCons W) *
              (eulerFluxJacEigvecMatrix γ 0 (finToCons W))⁻¹) *
              eulerFluxJacMatrix γ 0 (finToCons W) *
              (eulerFluxJacEigvecMatrix γ 0 (finToCons W) *
                (eulerFluxJacEigvecMatrix γ 0 (finToCons W))⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = eulerFluxJacMatrix γ 0 (finToCons W) := by
            rw [Matrix.mul_nonsing_inv _ hP, Matrix.one_mul, Matrix.mul_one]
  have hJ := eulerFluxJacMatrix_1D_eq_eulerJacobian1D γ hρ v (totalEnergy1D W)
  have hR := eulerFluxJacEigvecMatrix_1D_eq_eulerRightEigenvectors1D γ hρ v (totalEnergy1D W)
  have hL := eulerFluxJacLeftEigMatrix_1D_eq_eulerLeftEigenvectors1D γ hρ v (totalEnergy1D W)
  have hLam := eulerFluxJacEigvals_1D_eq_eulerEigenvalues1D γ hρ v (totalEnergy1D W)
  dsimp only at hJ hR hL hLam
  rw [hW_eq] at hJ hR hL hLam
  dsimp only [c, H]
  rw [density1D_apply, ← hR, ← hLam, ← hL, ← hJ]
  exact hdecomp

/-- Equivalence between `finToCons W ∈ eulerAdmissibleSet 1` and positivity of 1D density and
polytropic pressure for `1 < γ`. -/
theorem finToCons_mem_eulerAdmissibleSet_iff {γ : ℝ} (hγ : 1 < γ) (W : Fin 3 → ℝ) :
    finToCons W ∈ eulerAdmissibleSet 1 ↔ 0 < density1D W ∧ 0 < pressure1D γ W := by
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hnorm : ‖(finToCons W).2.1‖ ^ 2 = W 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp
  rw [mem_eulerAdmissibleSet_iff, hnorm, finToCons_fst, finToCons_energy, density1D_apply,
    pressure1D_apply]
  constructor
  · rintro ⟨hρ, hI⟩
    exact ⟨hρ, mul_pos hγ1 hI⟩
  · rintro ⟨hρ, hp⟩
    exact ⟨hρ, (mul_pos_iff_of_pos_left hγ1).mp hp⟩

end CanonicalBridges

/-! ### 3. 1D Euler Specialization of Hybrid-Variable Operators -/

section HVEuler1D

/-- Pointwise 1D Euler right-eigenvector matrix `R(W)` evaluated directly on conservative state
`W : Fin 3 → ℝ`. -/
noncomputable def eulerRightEigenvectors1DOf (γ : ℝ) (W : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  eulerRightEigenvectors1D (velocity1D W) (soundSpeed1D γ W)
    (totalEnergy1D W + pressure1D γ W / density1D W)

/-- Definitional unfolding of `eulerRightEigenvectors1DOf`. -/
theorem eulerRightEigenvectors1DOf_def (γ : ℝ) (W : Fin 3 → ℝ) :
    eulerRightEigenvectors1DOf γ W =
      eulerRightEigenvectors1D (velocity1D W) (soundSpeed1D γ W)
        (totalEnergy1D W + pressure1D γ W / density1D W) := by rfl

/-- Pointwise 1D Euler left-eigenvector matrix `R⁻¹(W)` evaluated directly on conservative state
`W : Fin 3 → ℝ`. -/
noncomputable def eulerLeftEigenvectors1DOf (γ : ℝ) (W : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  eulerLeftEigenvectors1D γ (velocity1D W) (soundSpeed1D γ W)

/-- Definitional unfolding of `eulerLeftEigenvectors1DOf`. -/
theorem eulerLeftEigenvectors1DOf_def (γ : ℝ) (W : Fin 3 → ℝ) :
    eulerLeftEigenvectors1DOf γ W =
      eulerLeftEigenvectors1D γ (velocity1D W) (soundSpeed1D γ W) := by rfl

/-- Pointwise 1D Euler characteristic speeds `λ(W) = [v - c_s, v, v + c_s]^T`. -/
noncomputable def eulerEigenvalues1DOf (γ : ℝ) (W : Fin 3 → ℝ) : Fin 3 → ℝ :=
  eulerEigenvalues1D (velocity1D W) (soundSpeed1D γ W)

/-- Definitional unfolding of `eulerEigenvalues1DOf`. -/
theorem eulerEigenvalues1DOf_def (γ : ℝ) (W : Fin 3 → ℝ) :
    eulerEigenvalues1DOf γ W = eulerEigenvalues1D (velocity1D W) (soundSpeed1D γ W) := by rfl

/-- Alignment of `eulerRightEigenvectors1DOf` with `CompressibleEuler.eulerFluxJacEigvecMatrix`
whenever `W 0 ≠ 0`. -/
theorem eulerRightEigenvectors1DOf_eq_GQL (γ : ℝ) {W : Fin 3 → ℝ} (hρ : W 0 ≠ 0) :
    eulerRightEigenvectors1DOf γ W = eulerFluxJacEigvecMatrix γ 0 (finToCons W) := by
  have hW_eq : eulerState1D (W 0) (velocity1D W) (totalEnergy1D W) = W := by
    simpa only [density1D_apply] using eulerState1D_density_velocity_totalEnergy hρ
  have h := eulerFluxJacEigvecMatrix_1D_eq_eulerRightEigenvectors1D γ hρ
    (velocity1D W) (totalEnergy1D W)
  dsimp only at h
  rw [hW_eq] at h
  rw [eulerRightEigenvectors1DOf_def, h, density1D_apply]

/-- Alignment of `eulerLeftEigenvectors1DOf` with `CompressibleEuler.eulerFluxJacLeftEigMatrix`
whenever `W 0 ≠ 0`. -/
theorem eulerLeftEigenvectors1DOf_eq_GQL (γ : ℝ) {W : Fin 3 → ℝ} (hρ : W 0 ≠ 0) :
    eulerLeftEigenvectors1DOf γ W = eulerFluxJacLeftEigMatrix γ 0 (finToCons W) := by
  have hW_eq : eulerState1D (W 0) (velocity1D W) (totalEnergy1D W) = W := by
    simpa only [density1D_apply] using eulerState1D_density_velocity_totalEnergy hρ
  have h := eulerFluxJacLeftEigMatrix_1D_eq_eulerLeftEigenvectors1D γ hρ
    (velocity1D W) (totalEnergy1D W)
  dsimp only at h
  rw [hW_eq] at h
  rw [eulerLeftEigenvectors1DOf_def, h]

/-- Alignment of `eulerEigenvalues1DOf` with `CompressibleEuler.eulerFluxJacEigvals` whenever
`W 0 ≠ 0`. -/
theorem eulerEigenvalues1DOf_eq_GQL (γ : ℝ) {W : Fin 3 → ℝ} (hρ : W 0 ≠ 0) :
    eulerEigenvalues1DOf γ W = eulerFluxJacEigvals γ 0 (finToCons W) := by
  have hW_eq : eulerState1D (W 0) (velocity1D W) (totalEnergy1D W) = W := by
    simpa only [density1D_apply] using eulerState1D_density_velocity_totalEnergy hρ
  have h := eulerFluxJacEigvals_1D_eq_eulerEigenvalues1D γ hρ
    (velocity1D W) (totalEnergy1D W)
  dsimp only at h
  rw [hW_eq] at h
  rw [eulerEigenvalues1DOf_def, h]

/-- Inviscid 1D Euler hybrid-variable nodal residual (`eq:hv_1d_node`), instantiating
`hvSemiNodeRhs1D` with the closed-form 1D Euler characteristic matrices and eigenvalues. -/
noncomputable def hvEulerSemiNodeRhs1D (γ h : ℝ) (WNode WCell : ℤ → Fin 3 → ℝ) (j : ℤ) :
    Fin 3 → ℝ :=
  hvSemiNodeRhs1D h
    (fun k ↦ eulerRightEigenvectors1DOf γ (WNode k))
    (fun k ↦ eulerLeftEigenvectors1DOf γ (WNode k))
    (fun k ↦ eulerEigenvalues1DOf γ (WNode k))
    WNode WCell j

/-- Definitional unfolding of `hvEulerSemiNodeRhs1D`. -/
theorem hvEulerSemiNodeRhs1D_def (γ h : ℝ) (WNode WCell : ℤ → Fin 3 → ℝ) (j : ℤ) :
    hvEulerSemiNodeRhs1D γ h WNode WCell j =
      hvSemiNodeRhs1D h
        (fun k ↦ eulerRightEigenvectors1DOf γ (WNode k))
        (fun k ↦ eulerLeftEigenvectors1DOf γ (WNode k))
        (fun k ↦ eulerEigenvalues1DOf γ (WNode k))
        WNode WCell j := by rfl

/-- Viscous 1D Euler hybrid-variable nodal residual (`eq:hv_av_semi_node`), instantiating
`hvViscousNodeRhs1D` with the closed-form 1D Euler characteristic decomposition and
artificial-viscosity scaling matrix/tensor. -/
noncomputable def hvEulerViscousNodeRhs1D (γ h : ℝ) (ν : ℤ → ℝ)
    (WNode WCell : ℤ → Fin 3 → ℝ) (j : ℤ) : Fin 3 → ℝ :=
  hvViscousNodeRhs1D h
    (fun k ↦ eulerRightEigenvectors1DOf γ (WNode k))
    (fun k ↦ eulerLeftEigenvectors1DOf γ (WNode k))
    (fun k ↦ eulerEigenvalues1DOf γ (WNode k))
    eulerScalingMatrix1D eulerScalingTensor1D ν WNode WCell j

/-- Definitional unfolding of `hvEulerViscousNodeRhs1D`. -/
theorem hvEulerViscousNodeRhs1D_def (γ h : ℝ) (ν : ℤ → ℝ)
    (WNode WCell : ℤ → Fin 3 → ℝ) (j : ℤ) :
    hvEulerViscousNodeRhs1D γ h ν WNode WCell j =
      hvViscousNodeRhs1D h
        (fun k ↦ eulerRightEigenvectors1DOf γ (WNode k))
        (fun k ↦ eulerLeftEigenvectors1DOf γ (WNode k))
        (fun k ↦ eulerEigenvalues1DOf γ (WNode k))
        eulerScalingMatrix1D eulerScalingTensor1D ν WNode WCell j := by rfl

/-- Viscous 1D Euler hybrid-variable cell-average residual (`eq:hv_av_semi_cell`), instantiating
`hvViscousCellRhs1D` with `eulerFlux1D γ` and `eulerScalingMatrix1D`. -/
noncomputable def hvEulerViscousCellRhs1D (γ h : ℝ) (ν : ℤ → ℝ)
    (WNode WCell : ℤ → Fin 3 → ℝ) (j : ℤ) : Fin 3 → ℝ :=
  hvViscousCellRhs1D h (eulerFlux1D γ) eulerScalingMatrix1D ν WNode WCell j

/-- Definitional unfolding of `hvEulerViscousCellRhs1D`. -/
theorem hvEulerViscousCellRhs1D_def (γ h : ℝ) (ν : ℤ → ℝ)
    (WNode WCell : ℤ → Fin 3 → ℝ) (j : ℤ) :
    hvEulerViscousCellRhs1D γ h ν WNode WCell j =
      hvViscousCellRhs1D h (eulerFlux1D γ) eulerScalingMatrix1D ν WNode WCell j := by rfl

/-- Discrete periodic conservation of mass, momentum, and total energy for the viscous 1D Euler
HV cell-average residual (`eq:hv_av_semi_cell`, `section_hv.tex` L101). -/
theorem sum_hvEulerViscousCellRhs1D_periodic_eq_zero {N : ℕ} (γ : ℝ) {h : ℝ} (hh : h ≠ 0)
    {ν : ℤ → ℝ} (hν : Function.Periodic ν (N : ℤ))
    {WNode WCell : ℤ → Fin 3 → ℝ}
    (hperNode : Function.Periodic WNode (N : ℤ))
    (hperCell : Function.Periodic WCell (N : ℤ)) :
    ∑ j ∈ Finset.range N, h • hvEulerViscousCellRhs1D γ h ν WNode WCell (j : ℤ) = 0 := by
  simpa only [hvEulerViscousCellRhs1D_def] using
    sum_hvViscousCellRhs1D_periodic_eq_zero hh (eulerFlux1D γ) eulerScalingMatrix1D hν hperNode
      hperCell

/-- Alignment of `hvEulerSemiNodeRhs1D` with `CompressibleEuler.GQL` characteristic matrices
(`eulerFluxJacEigvecMatrix`, `eulerFluxJacLeftEigMatrix`, `eulerFluxJacEigvals`) whenever
`finToCons (WNode j) ∈ eulerAdmissibleSet 1`. -/
theorem hvEulerSemiNodeRhs1D_eq_GQL (γ h : ℝ) (WNode WCell : ℤ → Fin 3 → ℝ) (j : ℤ)
    (hAdm : finToCons (WNode j) ∈ eulerAdmissibleSet 1) :
    hvEulerSemiNodeRhs1D γ h WNode WCell j =
      hvSemiNodeRhs1D h
        (fun k ↦ eulerFluxJacEigvecMatrix γ 0 (finToCons (WNode k)))
        (fun k ↦ eulerFluxJacLeftEigMatrix γ 0 (finToCons (WNode k)))
        (fun k ↦ eulerFluxJacEigvals γ 0 (finToCons (WNode k)))
        WNode WCell j := by
  have hρ : WNode j 0 ≠ 0 := by
    have hpos : 0 < (finToCons (WNode j)).1 := hAdm.1
    simpa using hpos.ne'
  rw [hvEulerSemiNodeRhs1D_def, hvSemiNodeRhs1D_def, hvSemiNodeRhs1D_def,
    eulerRightEigenvectors1DOf_eq_GQL γ hρ, eulerLeftEigenvectors1DOf_eq_GQL γ hρ,
    eulerEigenvalues1DOf_eq_GQL γ hρ]

/-- True-inverse form of `hvEulerSemiNodeRhs1D_eq_GQL`: for `1 < γ` and
`finToCons (WNode j) ∈ eulerAdmissibleSet 1`, the left-eigenvector matrix coincides with
`(eulerFluxJacEigvecMatrix γ 0 (finToCons (WNode j)))⁻¹`. -/
theorem hvEulerSemiNodeRhs1D_eq_GQL_inv {γ : ℝ} (hγ : 1 < γ) (h : ℝ)
    (WNode WCell : ℤ → Fin 3 → ℝ) (j : ℤ)
    (hAdm : finToCons (WNode j) ∈ eulerAdmissibleSet 1) :
    hvEulerSemiNodeRhs1D γ h WNode WCell j =
      hvSemiNodeRhs1D h
        (fun k ↦ eulerFluxJacEigvecMatrix γ 0 (finToCons (WNode k)))
        (fun k ↦ (eulerFluxJacEigvecMatrix γ 0 (finToCons (WNode k)))⁻¹)
        (fun k ↦ eulerFluxJacEigvals γ 0 (finToCons (WNode k)))
        WNode WCell j := by
  rw [hvEulerSemiNodeRhs1D_eq_GQL γ h WNode WCell j hAdm, hvSemiNodeRhs1D_def,
    hvSemiNodeRhs1D_def, ← inv_eulerFluxJacEigvecMatrix_eq hγ 0 hAdm]

/-- Alignment of `hvEulerViscousNodeRhs1D` with `CompressibleEuler.GQL` characteristic matrices
whenever `finToCons (WNode j) ∈ eulerAdmissibleSet 1`. -/
theorem hvEulerViscousNodeRhs1D_eq_GQL (γ h : ℝ) (ν : ℤ → ℝ)
    (WNode WCell : ℤ → Fin 3 → ℝ) (j : ℤ)
    (hAdm : finToCons (WNode j) ∈ eulerAdmissibleSet 1) :
    hvEulerViscousNodeRhs1D γ h ν WNode WCell j =
      hvViscousNodeRhs1D h
        (fun k ↦ eulerFluxJacEigvecMatrix γ 0 (finToCons (WNode k)))
        (fun k ↦ eulerFluxJacLeftEigMatrix γ 0 (finToCons (WNode k)))
        (fun k ↦ eulerFluxJacEigvals γ 0 (finToCons (WNode k)))
        eulerScalingMatrix1D eulerScalingTensor1D ν WNode WCell j := by
  rw [hvEulerViscousNodeRhs1D_def, hvViscousNodeRhs1D_def, hvViscousNodeRhs1D_def,
    ← hvEulerSemiNodeRhs1D_def, hvEulerSemiNodeRhs1D_eq_GQL γ h WNode WCell j hAdm]

/-- Non-vacuity witness on a standard air state (`γ = 7 / 5`, `ρ = 1`, `v = 2`, `E = 9 / 2`,
pressure `p = 1`, sound speed `c_s = √(7 / 5) > 0`): verifies admissibility in
`eulerAdmissibleSet 1` and exact characteristic factorization. -/
theorem eulerBridge1D_admissible_witness :
    let γ : ℝ := 7 / 5
    let W := eulerState1D 1 2 (9 / 2)
    1 < γ ∧
      finToCons W ∈ eulerAdmissibleSet 1 ∧
      0 < soundSpeed1D γ W ∧
      eulerRightEigenvectors1DOf γ W * Matrix.diagonal (eulerEigenvalues1DOf γ W) *
          eulerLeftEigenvectors1DOf γ W =
        eulerJacobian1D γ (velocity1D W) (totalEnergy1D W + pressure1D γ W / density1D W) := by
  intro γ W
  have hγ : 1 < γ := by norm_num [γ]
  have hp : 0 < pressure1D γ W := by
    rw [pressure1D_eulerState1D_apply γ one_ne_zero]
    norm_num [γ]
  have hAdm : finToCons W ∈ eulerAdmissibleSet 1 := by
    rw [finToCons_mem_eulerAdmissibleSet_iff hγ]
    exact ⟨by simp [W], hp⟩
  have hc : 0 < soundSpeed1D γ W :=
    soundSpeed1D_pos (by norm_num [γ]) (by simp [W]) hp
  exact ⟨hγ, hAdm, hc, eulerJacobian1D_eq_char_decomp_of_admissible hγ hAdm⟩

end HVEuler1D

end Papers.arxiv_2308_10357
