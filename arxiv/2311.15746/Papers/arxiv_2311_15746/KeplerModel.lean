module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Basalaev, Sergei Agapov, "Dynamics
   in the Kepler problem on the Heisenberg group", arXiv:2311.15746,
   https://arxiv.org/abs/2311.15746, DOI: https://doi.org/10.1007/s13324-024-00921-2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.Basic
public import Papers.arxiv_2311_15746.HeisenbergContact

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Heisenberg Kepler Model: Hamiltonians, Equations of Motion, and Pushforward

Formalization of the Cartesian and cylindrical Heisenberg Kepler Hamiltonians, equations of motion,
and cylindrical-to-Cartesian coordinate pushforward.

## Main declarations

- **Hamiltonians & equations of motion**: `cartX`, `cartY`, `cartZ`, `cartPX`, `cartPY`, `cartPos`,
  `cylR`, `cylTheta`, `cylZ`, `cylPR`, `cylPS`, `cartHamiltonian`, `cartKeplerField`,
  `cartKeplerField_eq_hamiltonian`, `cylHamiltonian`, `cylKeplerField`,
  `cylKeplerField_three_eq_rpow`, `cylKeplerField_four_eq_rpow`, `cylKeplerField_eq_hamiltonian`.
- **Cylindrical-to-Cartesian pushforward**: `cylToCart`, `cartHamiltonian_cylToCart`,
  `differentiableAt_cylToCart`, `fderiv_cylToCart_cylKeplerField`,
  `hasDerivWithinAt_cylToCart_comp`.

## Source correspondence

From `heisenberg-motion.tex` (`arXiv:2311.15746`):
- Section 3: `cartHamiltonian`, `cartKeplerField`, `cylHamiltonian`, `cylToCart`.
- Eq. (3.1): `cylKeplerField`, `cylKeplerField_eq_hamiltonian`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_15746

open PaperLib Set
open scoped Topology

namespace HeisenbergKepler

private lemma fderiv_apply_eq_of_hasDerivAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x v : E} {d : F} (hf : DifferentiableAt ℝ f x)
    (hd : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) d 0) : fderiv ℝ f x v = d := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v)
  have hf0 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by simpa using hf.hasFDerivAt
  exact (hf0.comp_hasDerivAt (0 : ℝ) hline).unique hd

private lemma differentiableAt_fun_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hx : g x ≠ 0) : DifferentiableAt ℝ (fun y ↦ f y / g y) x := by
  simpa only [div_eq_mul_inv] using hf.fun_mul (hg.fun_inv hx)

private lemma partialDeriv_eq_of_hasDerivAt {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} {i : Fin n} {d : ℝ} (hf : DifferentiableAt ℝ f x)
    (hd : HasDerivAt (fun t : ℝ ↦ f (x + t • Pi.single i 1)) d 0) :
    Dynamics.partialDeriv i f x = d := by
  rw [Dynamics.partialDeriv_apply]
  exact fderiv_apply_eq_of_hasDerivAt hf hd

private lemma hasDerivAt_coord_add_smul {n : ℕ} (u v : Fin n → ℝ) (j : Fin n) :
    HasDerivAt (fun t : ℝ ↦ (u + t • v) j) (v j) 0 := by
  have heq : (fun t : ℝ ↦ (u + t • v) j) = fun t : ℝ ↦ u j + t * v j := by
    funext t; simp [smul_eq_mul]
  rw [heq]
  simpa using (hasDerivAt_const (0 : ℝ) (u j)).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const (v j))

private lemma differentiableAt_fin5 (u : Fin 5 → ℝ) (i : Fin 5) :
    DifferentiableAt ℝ (fun w : Fin 5 → ℝ ↦ w i) u :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) i).differentiableAt

/-! ### 2. Phase Coordinates, Cartesian & Cylindrical Hamiltonians, and Equations of Motion -/

section HamiltoniansAndFields

/-- Cartesian position coordinate `x` on phase space `Fin 5 → ℝ`. -/
def cartX (q : Fin 5 → ℝ) : ℝ := q 0
/-- Cartesian position coordinate `y` on phase space `Fin 5 → ℝ`. -/
def cartY (q : Fin 5 → ℝ) : ℝ := q 1
/-- Cartesian position coordinate `z` on phase space `Fin 5 → ℝ`. -/
def cartZ (q : Fin 5 → ℝ) : ℝ := q 2
/-- Horizontal momentum `p_X` on Cartesian phase space `Fin 5 → ℝ`. -/
def cartPX (q : Fin 5 → ℝ) : ℝ := q 3
/-- Horizontal momentum `p_Y` on Cartesian phase space `Fin 5 → ℝ`. -/
def cartPY (q : Fin 5 → ℝ) : ℝ := q 4
/-- Configuration projection `(x, y, z) : ℝ × ℝ × ℝ` from Cartesian phase space `Fin 5 → ℝ`. -/
def cartPos (q : Fin 5 → ℝ) : ℝ × ℝ × ℝ := (q 0, q 1, q 2)

lemma cartX_def (q : Fin 5 → ℝ) : cartX q = q 0 := by rfl
lemma cartY_def (q : Fin 5 → ℝ) : cartY q = q 1 := by rfl
lemma cartZ_def (q : Fin 5 → ℝ) : cartZ q = q 2 := by rfl
lemma cartPX_def (q : Fin 5 → ℝ) : cartPX q = q 3 := by rfl
lemma cartPY_def (q : Fin 5 → ℝ) : cartPY q = q 4 := by rfl
lemma cartPos_def (q : Fin 5 → ℝ) : cartPos q = (q 0, q 1, q 2) := by rfl

@[simp, grind =] lemma cartX_apply (q : Fin 5 → ℝ) : cartX q = q 0 := by rfl
@[simp, grind =] lemma cartY_apply (q : Fin 5 → ℝ) : cartY q = q 1 := by rfl
@[simp, grind =] lemma cartZ_apply (q : Fin 5 → ℝ) : cartZ q = q 2 := by rfl
@[simp, grind =] lemma cartPX_apply (q : Fin 5 → ℝ) : cartPX q = q 3 := by rfl
@[simp, grind =] lemma cartPY_apply (q : Fin 5 → ℝ) : cartPY q = q 4 := by rfl
@[simp, grind =] lemma cartPos_apply (q : Fin 5 → ℝ) : cartPos q = (q 0, q 1, q 2) := by rfl

/-- Cylindrical radial coordinate `r` on phase space `Fin 5 → ℝ`. -/
def cylR (u : Fin 5 → ℝ) : ℝ := u 0
/-- Cylindrical angular coordinate `θ` on phase space `Fin 5 → ℝ`. -/
def cylTheta (u : Fin 5 → ℝ) : ℝ := u 1
/-- Cylindrical vertical coordinate `z` on phase space `Fin 5 → ℝ`. -/
def cylZ (u : Fin 5 → ℝ) : ℝ := u 2
/-- Radial momentum `p_R` on cylindrical phase space `Fin 5 → ℝ`. -/
def cylPR (u : Fin 5 → ℝ) : ℝ := u 3
/-- Angular-horizontal momentum `p_S` on cylindrical phase space `Fin 5 → ℝ`. -/
def cylPS (u : Fin 5 → ℝ) : ℝ := u 4

lemma cylR_def (u : Fin 5 → ℝ) : cylR u = u 0 := by rfl
lemma cylTheta_def (u : Fin 5 → ℝ) : cylTheta u = u 1 := by rfl
lemma cylZ_def (u : Fin 5 → ℝ) : cylZ u = u 2 := by rfl
lemma cylPR_def (u : Fin 5 → ℝ) : cylPR u = u 3 := by rfl
lemma cylPS_def (u : Fin 5 → ℝ) : cylPS u = u 4 := by rfl

@[simp, grind =] lemma cylR_apply (u : Fin 5 → ℝ) : cylR u = u 0 := by rfl
@[simp, grind =] lemma cylTheta_apply (u : Fin 5 → ℝ) : cylTheta u = u 1 := by rfl
@[simp, grind =] lemma cylZ_apply (u : Fin 5 → ℝ) : cylZ u = u 2 := by rfl
@[simp, grind =] lemma cylPR_apply (u : Fin 5 → ℝ) : cylPR u = u 3 := by rfl
@[simp, grind =] lemma cylPS_apply (u : Fin 5 → ℝ) : cylPS u = u 4 := by rfl

/-- Cartesian generalized Kepler Hamiltonian
`H(x, y, z, p_X, p_Y) = (p_X^2 + p_Y^2) / 2 - k / √((x^2 + y^2)^2 + 16 z^2)`. -/
noncomputable def cartHamiltonian (k : ℝ) (q : Fin 5 → ℝ) : ℝ :=
  ((q 3) ^ 2 + (q 4) ^ 2) / 2 + keplerPotential k (cartPos q)

lemma cartHamiltonian_def (k : ℝ) (q : Fin 5 → ℝ) :
    cartHamiltonian k q = ((q 3) ^ 2 + (q 4) ^ 2) / 2 + keplerPotential k (cartPos q) := by rfl

/-- Nonholonomic Cartesian Kepler vector field on `Fin 5 → ℝ` derived from the generalized
Hamiltonian equations `q̇_i = ∂H/∂p_i`, `ṗ_i = -X_i(H)`, and `ż = (x p_Y - y p_X) / 2`. -/
noncomputable def cartKeplerField (k : ℝ) (q : Fin 5 → ℝ) : Fin 5 → ℝ :=
  let d := ((q 0) ^ 2 + (q 1) ^ 2) ^ 2 + 16 * (q 2) ^ 2
  ![q 3, q 4, (q 0 * q 4 - q 1 * q 3) / 2,
    (8 * k * q 1 * q 2 - 2 * k * q 0 * ((q 0) ^ 2 + (q 1) ^ 2)) / (d * √d),
    -(2 * k * q 1 * ((q 0) ^ 2 + (q 1) ^ 2) + 8 * k * q 0 * q 2) / (d * √d)]

lemma cartKeplerField_def (k : ℝ) (q : Fin 5 → ℝ) :
    cartKeplerField k q =
      let d := ((q 0) ^ 2 + (q 1) ^ 2) ^ 2 + 16 * (q 2) ^ 2
      ![q 3, q 4, (q 0 * q 4 - q 1 * q 3) / 2,
        (8 * k * q 1 * q 2 - 2 * k * q 0 * ((q 0) ^ 2 + (q 1) ^ 2)) / (d * √d),
        -(2 * k * q 1 * ((q 0) ^ 2 + (q 1) ^ 2) + 8 * k * q 0 * q 2) / (d * √d)] := by rfl

@[simp, grind =] lemma cartKeplerField_zero (k : ℝ) (q : Fin 5 → ℝ) :
    cartKeplerField k q 0 = q 3 := by rfl
@[simp, grind =] lemma cartKeplerField_one (k : ℝ) (q : Fin 5 → ℝ) :
    cartKeplerField k q 1 = q 4 := by rfl
@[simp, grind =] lemma cartKeplerField_two (k : ℝ) (q : Fin 5 → ℝ) :
    cartKeplerField k q 2 = (q 0 * q 4 - q 1 * q 3) / 2 := by rfl
@[simp, grind =] lemma cartKeplerField_three (k : ℝ) (q : Fin 5 → ℝ) :
    cartKeplerField k q 3 =
      (8 * k * q 1 * q 2 - 2 * k * q 0 * ((q 0) ^ 2 + (q 1) ^ 2)) /
        ((((q 0) ^ 2 + (q 1) ^ 2) ^ 2 + 16 * (q 2) ^ 2) *
          √(((q 0) ^ 2 + (q 1) ^ 2) ^ 2 + 16 * (q 2) ^ 2)) := by rfl
@[simp, grind =] lemma cartKeplerField_four (k : ℝ) (q : Fin 5 → ℝ) :
    cartKeplerField k q 4 =
      -(2 * k * q 1 * ((q 0) ^ 2 + (q 1) ^ 2) + 8 * k * q 0 * q 2) /
        ((((q 0) ^ 2 + (q 1) ^ 2) ^ 2 + 16 * (q 2) ^ 2) *
          √(((q 0) ^ 2 + (q 1) ^ 2) ^ 2 + 16 * (q 2) ^ 2)) := by rfl

private lemma differentiableAt_cartHamiltonian (k : ℝ) {q : Fin 5 → ℝ} (hq : cartPos q ≠ 0) :
    DifferentiableAt ℝ (cartHamiltonian k) q := by
  have hkin : DifferentiableAt ℝ (fun w : Fin 5 → ℝ ↦ ((w 3) ^ 2 + (w 4) ^ 2) / 2) q :=
    (((differentiableAt_fin5 q 3).fun_pow 2).fun_add
      ((differentiableAt_fin5 q 4).fun_pow 2)).mul_const (2⁻¹ : ℝ)
  have hposMap : DifferentiableAt ℝ cartPos q :=
    (differentiableAt_fin5 q 0).prodMk
      ((differentiableAt_fin5 q 1).prodMk (differentiableAt_fin5 q 2))
  exact hkin.fun_add ((differentiableAt_keplerPotential k hq).comp q hposMap)

/-- Euler–Lagrange / generalized Hamiltonian identity for `cartKeplerField`: away from the origin
`cartPos q = 0`, the components of `cartKeplerField` equal `(∂_{p_X} H, ∂_{p_Y} H,
(-y/2) ∂_{p_X} H + (x/2) ∂_{p_Y} H, -X(H), -Y(H))`. -/
theorem cartKeplerField_eq_hamiltonian (k : ℝ) {q : Fin 5 → ℝ} (hq : cartPos q ≠ 0) :
    cartKeplerField k q 0 = Dynamics.partialDeriv 3 (cartHamiltonian k) q ∧
      cartKeplerField k q 1 = Dynamics.partialDeriv 4 (cartHamiltonian k) q ∧
      cartKeplerField k q 2 =
        -(q 1 / 2) * Dynamics.partialDeriv 3 (cartHamiltonian k) q +
          (q 0 / 2) * Dynamics.partialDeriv 4 (cartHamiltonian k) q ∧
      cartKeplerField k q 3 =
        -Heisenberg.derivX (fun p ↦ cartHamiltonian k ![p.1, p.2.1, p.2.2, q 3, q 4])
          (cartPos q) ∧
      cartKeplerField k q 4 =
        -Heisenberg.derivY (fun p ↦ cartHamiltonian k ![p.1, p.2.1, p.2.2, q 3, q 4])
          (cartPos q) := by
  have hdiff := differentiableAt_cartHamiltonian k hq
  have hp3 : Dynamics.partialDeriv 3 (cartHamiltonian k) q = q 3 := by
    refine partialDeriv_eq_of_hasDerivAt hdiff ?_
    have heq : (fun t : ℝ ↦ cartHamiltonian k (q + t • Pi.single 3 1)) =
        fun t ↦ ((q 3 + t) ^ 2 + (q 4) ^ 2) / 2 + keplerPotential k (cartPos q) := funext fun t ↦ by
      simp [cartHamiltonian_def, cartPos_apply]
    rw [heq]
    have h1 := ((hasDerivAt_const (0 : ℝ) (q 3)).fun_add (hasDerivAt_id (0 : ℝ))).fun_pow 2
    exact ((h1.fun_add (hasDerivAt_const (0 : ℝ) ((q 4) ^ 2))).div_const 2 |>.fun_add
      (hasDerivAt_const (0 : ℝ) _)).congr_deriv (by simp only [id_eq]; ring)
  have hp4 : Dynamics.partialDeriv 4 (cartHamiltonian k) q = q 4 := by
    refine partialDeriv_eq_of_hasDerivAt hdiff ?_
    have heq : (fun t : ℝ ↦ cartHamiltonian k (q + t • Pi.single 4 1)) =
        fun t ↦ ((q 3) ^ 2 + (q 4 + t) ^ 2) / 2 + keplerPotential k (cartPos q) := funext fun t ↦ by
      simp [cartHamiltonian_def, cartPos_apply]
    rw [heq]
    have h1 := ((hasDerivAt_const (0 : ℝ) (q 4)).fun_add (hasDerivAt_id (0 : ℝ))).fun_pow 2
    exact (((hasDerivAt_const (0 : ℝ) ((q 3) ^ 2)).fun_add h1).div_const 2 |>.fun_add
      (hasDerivAt_const (0 : ℝ) _)).congr_deriv (by simp only [id_eq]; ring)
  have hslice : (fun p : ℝ × ℝ × ℝ ↦ cartHamiltonian k ![p.1, p.2.1, p.2.2, q 3, q 4]) =
      fun p ↦ ((q 3) ^ 2 + (q 4) ^ 2) / 2 + keplerPotential k p := funext fun p ↦ by
    simp [cartHamiltonian_def, cartPos_apply]
  have hconstF : fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ ((q 3) ^ 2 + (q 4) ^ 2) / 2 +
      keplerPotential k p) (cartPos q) = fderiv ℝ (keplerPotential k) (cartPos q) := by
    have hd := (hasFDerivAt_const (((q 3) ^ 2 + (q 4) ^ 2) / 2) (cartPos q)).fun_add
      (differentiableAt_keplerPotential k hq).hasFDerivAt
    simpa only [zero_add] using hd.fderiv
  have hfdiffX : Heisenberg.derivX (fun p ↦ cartHamiltonian k ![p.1, p.2.1, p.2.2, q 3, q 4])
      (cartPos q) =
        (2 * k * q 0 * ((q 0) ^ 2 + (q 1) ^ 2) - 8 * k * q 1 * q 2) /
          ((((q 0) ^ 2 + (q 1) ^ 2) ^ 2 + 16 * (q 2) ^ 2) *
            √(((q 0) ^ 2 + (q 1) ^ 2) ^ 2 + 16 * (q 2) ^ 2)) := by
    rw [hslice]; nth_rw 1 [Heisenberg.derivX_def]; rw [hconstF, ← Heisenberg.derivX_def]
    simpa [cartPos_apply] using derivX_keplerPotential k hq
  have hfdiffY : Heisenberg.derivY (fun p ↦ cartHamiltonian k ![p.1, p.2.1, p.2.2, q 3, q 4])
      (cartPos q) =
        (2 * k * q 1 * ((q 0) ^ 2 + (q 1) ^ 2) + 8 * k * q 0 * q 2) /
          ((((q 0) ^ 2 + (q 1) ^ 2) ^ 2 + 16 * (q 2) ^ 2) *
            √(((q 0) ^ 2 + (q 1) ^ 2) ^ 2 + 16 * (q 2) ^ 2)) := by
    rw [hslice]; nth_rw 1 [Heisenberg.derivY_def]; rw [hconstF, ← Heisenberg.derivY_def]
    simpa [cartPos_apply] using derivY_keplerPotential k hq
  refine ⟨by rw [hp3, cartKeplerField_zero], by rw [hp4, cartKeplerField_one], ?_, ?_, ?_⟩
  · rw [hp3, hp4, cartKeplerField_two]; ring
  · rw [hfdiffX, cartKeplerField_three]; ring
  · rw [hfdiffY, cartKeplerField_four]; ring

/-- Cylindrical Kepler Hamiltonian
`H(r, θ, z, p_R, p_S) = (p_R^2 + p_S^2 / r^2) / 2 - k / √(r^4 + 16 z^2)`. -/
noncomputable def cylHamiltonian (k : ℝ) (u : Fin 5 → ℝ) : ℝ :=
  ((u 3) ^ 2 + (u 4) ^ 2 / (u 0) ^ 2) / 2 - k / √((u 0) ^ 4 + 16 * (u 2) ^ 2)

lemma cylHamiltonian_def (k : ℝ) (u : Fin 5 → ℝ) :
    cylHamiltonian k u =
      ((u 3) ^ 2 + (u 4) ^ 2 / (u 0) ^ 2) / 2 - k / √((u 0) ^ 4 + 16 * (u 2) ^ 2) := by rfl

/-- Cylindrical Kepler equations of motion on `Fin 5 → ℝ`:
`ṙ = p_R`, `θ̇ = p_S / r^2`, `ż = p_S / 2`,
`ṗ_R = p_S^2 / r^3 - 2 k r^3 / (r^4 + 16 z^2)^{3/2}`,
`ṗ_S = -8 k r^2 z / (r^4 + 16 z^2)^{3/2}`. -/
noncomputable def cylKeplerField (k : ℝ) (u : Fin 5 → ℝ) : Fin 5 → ℝ :=
  let d := (u 0) ^ 4 + 16 * (u 2) ^ 2
  ![u 3, u 4 / (u 0) ^ 2, u 4 / 2,
    (u 4) ^ 2 / (u 0) ^ 3 - 2 * k * (u 0) ^ 3 / (d * √d),
    -8 * k * (u 0) ^ 2 * u 2 / (d * √d)]

lemma cylKeplerField_def (k : ℝ) (u : Fin 5 → ℝ) :
    cylKeplerField k u =
      let d := (u 0) ^ 4 + 16 * (u 2) ^ 2
      ![u 3, u 4 / (u 0) ^ 2, u 4 / 2,
        (u 4) ^ 2 / (u 0) ^ 3 - 2 * k * (u 0) ^ 3 / (d * √d),
        -8 * k * (u 0) ^ 2 * u 2 / (d * √d)] := by rfl

@[simp, grind =] lemma cylKeplerField_zero (k : ℝ) (u : Fin 5 → ℝ) :
    cylKeplerField k u 0 = u 3 := by rfl
@[simp, grind =] lemma cylKeplerField_one (k : ℝ) (u : Fin 5 → ℝ) :
    cylKeplerField k u 1 = u 4 / (u 0) ^ 2 := by rfl
@[simp, grind =] lemma cylKeplerField_two (k : ℝ) (u : Fin 5 → ℝ) :
    cylKeplerField k u 2 = u 4 / 2 := by rfl
@[simp, grind =] lemma cylKeplerField_three (k : ℝ) (u : Fin 5 → ℝ) :
    cylKeplerField k u 3 =
      (u 4) ^ 2 / (u 0) ^ 3 -
        2 * k * (u 0) ^ 3 / (((u 0) ^ 4 + 16 * (u 2) ^ 2) * √((u 0) ^ 4 + 16 * (u 2) ^ 2)) :=
  by rfl
@[simp, grind =] lemma cylKeplerField_four (k : ℝ) (u : Fin 5 → ℝ) :
    cylKeplerField k u 4 =
      -8 * k * (u 0) ^ 2 * u 2 /
        (((u 0) ^ 4 + 16 * (u 2) ^ 2) * √((u 0) ^ 4 + 16 * (u 2) ^ 2)) := by rfl

private lemma mul_sqrt_eq_rpow_three_halves {x : ℝ} (hx : 0 ≤ x) :
    x * √x = x ^ ((3 : ℝ) / 2) := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hpos,
      Real.rpow_one]

/-- Equivalence of the radial momentum equation of `cylKeplerField` with the `(3/2)` power
denominator `((u 0)^4 + 16 * (u 2)^2) ^ (3/2)`. -/
theorem cylKeplerField_three_eq_rpow (k : ℝ) (u : Fin 5 → ℝ) :
    cylKeplerField k u 3 =
      (u 4) ^ 2 / (u 0) ^ 3 -
        2 * k * (u 0) ^ 3 / ((u 0) ^ 4 + 16 * (u 2) ^ 2) ^ ((3 : ℝ) / 2) := by
  rw [cylKeplerField_three, mul_sqrt_eq_rpow_three_halves (by positivity)]

/-- Equivalence of the angular momentum equation of `cylKeplerField` with the `(3/2)` power
denominator `((u 0)^4 + 16 * (u 2)^2) ^ (3/2)`. -/
theorem cylKeplerField_four_eq_rpow (k : ℝ) (u : Fin 5 → ℝ) :
    cylKeplerField k u 4 =
      -8 * k * (u 0) ^ 2 * u 2 / ((u 0) ^ 4 + 16 * (u 2) ^ 2) ^ ((3 : ℝ) / 2) := by
  rw [cylKeplerField_four, mul_sqrt_eq_rpow_three_halves (by positivity)]

private lemma cylDenom_pos {u : Fin 5 → ℝ} (hu : u 0 ≠ 0) :
    0 < (u 0) ^ 4 + 16 * (u 2) ^ 2 := by positivity

/-- `cylHamiltonian k` is differentiable at every state `u` with `u 0 ≠ 0`. -/
theorem differentiableAt_cylHamiltonian (k : ℝ) {u : Fin 5 → ℝ} (hu : u 0 ≠ 0) :
    DifferentiableAt ℝ (cylHamiltonian k) u := by
  have hpos := cylDenom_pos hu
  have h0 := differentiableAt_fin5 u 0
  have h2 := differentiableAt_fin5 u 2
  have h3 := differentiableAt_fin5 u 3
  have h4 := differentiableAt_fin5 u 4
  have hkin := ((h3.fun_pow 2).fun_add
    (differentiableAt_fun_div (h4.fun_pow 2) (h0.fun_pow 2) (pow_ne_zero 2 hu))).mul_const
      (2⁻¹ : ℝ)
  have hden := (h0.fun_pow 4).fun_add ((h2.fun_pow 2).const_mul 16)
  have hpot := differentiableAt_fun_div (differentiableAt_const k) (hden.sqrt hpos.ne')
    (Real.sqrt_ne_zero'.mpr hpos)
  exact hkin.fun_sub hpot

private lemma hasDerivAt_cylHamiltonian_coord {k : ℝ} {u : Fin 5 → ℝ} (hu : u 0 ≠ 0)
    (i : Fin 5) :
    HasDerivAt (fun t : ℝ ↦ cylHamiltonian k (u + t • Pi.single i 1))
      (u 3 * (Pi.single i (1 : ℝ) : Fin 5 → ℝ) 3 +
        (u 4 * (Pi.single i (1 : ℝ) : Fin 5 → ℝ) 4 * (u 0) ^ 2 -
          (u 4) ^ 2 * (u 0) * (Pi.single i (1 : ℝ) : Fin 5 → ℝ) 0) / (u 0) ^ 4 +
        k * (2 * (u 0) ^ 3 * (Pi.single i (1 : ℝ) : Fin 5 → ℝ) 0 +
          16 * u 2 * (Pi.single i (1 : ℝ) : Fin 5 → ℝ) 2) /
          (((u 0) ^ 4 + 16 * (u 2) ^ 2) * √((u 0) ^ 4 + 16 * (u 2) ^ 2))) 0 := by
  have hpos := cylDenom_pos hu
  have hsne := Real.sqrt_ne_zero'.mpr hpos
  have hsq : √((u 0) ^ 4 + 16 * (u 2) ^ 2) ^ 2 = (u 0) ^ 4 + 16 * (u 2) ^ 2 :=
    Real.sq_sqrt hpos.le
  have hcube : √((u 0) ^ 4 + 16 * (u 2) ^ 2) ^ 3 =
      ((u 0) ^ 4 + 16 * (u 2) ^ 2) * √((u 0) ^ 4 + 16 * (u 2) ^ 2) := by
    rw [pow_succ, hsq]
  have h0 := hasDerivAt_coord_add_smul u (Pi.single i 1) 0
  have h2 := hasDerivAt_coord_add_smul u (Pi.single i 1) 2
  have h3 := hasDerivAt_coord_add_smul u (Pi.single i 1) 3
  have h4 := hasDerivAt_coord_add_smul u (Pi.single i 1) 4
  have hkin := ((h3.fun_pow 2).fun_add ((h4.fun_pow 2).fun_div
    (h0.fun_pow 2) (by simpa using pow_ne_zero 2 hu))).div_const 2
  have hden := (h0.fun_pow 4).fun_add ((h2.fun_pow 2).const_mul 16)
  have hpot := (hasDerivAt_const (0 : ℝ) k).fun_div (hden.sqrt (by simpa using hpos.ne'))
    (by simpa using hsne)
  refine (hkin.fun_sub hpot).congr_deriv ?_
  simp only [zero_smul, add_zero]
  field_simp [hu, hpos.ne', hsne]
  rw [hcube, hsq]
  ring

/-- Partial-derivative representation of the cylindrical Kepler equations of motion on
`{u | u 0 ≠ 0}`: `ṙ = ∂_{p_R} H`, `θ̇ = ∂_{p_S} H`, `ż = (r^2 / 2) ∂_{p_S} H`,
`ṗ_R = -R(H) = -∂_r H`, and `ṗ_S = -S(H) = -(∂_θ H + (r^2 / 2) ∂_z H)` with `∂_θ H = 0`. -/
theorem cylKeplerField_eq_hamiltonian (k : ℝ) {u : Fin 5 → ℝ} (hu : u 0 ≠ 0) :
    Dynamics.partialDeriv 3 (cylHamiltonian k) u = cylKeplerField k u 0 ∧
      Dynamics.partialDeriv 4 (cylHamiltonian k) u = cylKeplerField k u 1 ∧
      ((u 0) ^ 2 / 2) * Dynamics.partialDeriv 4 (cylHamiltonian k) u = cylKeplerField k u 2 ∧
      -Dynamics.partialDeriv 0 (cylHamiltonian k) u = cylKeplerField k u 3 ∧
      Dynamics.partialDeriv 1 (cylHamiltonian k) u = 0 ∧
      -(Dynamics.partialDeriv 1 (cylHamiltonian k) u +
        ((u 0) ^ 2 / 2) * Dynamics.partialDeriv 2 (cylHamiltonian k) u) = cylKeplerField k u 4 := by
  have hdiff := differentiableAt_cylHamiltonian k hu
  have hpd : ∀ i : Fin 5, Dynamics.partialDeriv i (cylHamiltonian k) u = _ :=
    fun i ↦ partialDeriv_eq_of_hasDerivAt hdiff (hasDerivAt_cylHamiltonian_coord hu i)
  have hpd0 := hpd 0
  have hpd1 := hpd 1
  have hpd2 := hpd 2
  have hpd3 := hpd 3
  have hpd4 := hpd 4
  simp only [Pi.single_apply] at hpd0 hpd1 hpd2 hpd3 hpd4
  norm_num at hpd0 hpd1 hpd2 hpd3 hpd4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Dynamics.partialDeriv_apply, hpd3, cylKeplerField_zero]
  · rw [Dynamics.partialDeriv_apply, hpd4, cylKeplerField_one]; field_simp [hu]
  · rw [Dynamics.partialDeriv_apply, hpd4, cylKeplerField_two]; field_simp [hu]
  · rw [Dynamics.partialDeriv_apply, hpd0, cylKeplerField_three]; field_simp [hu]; ring
  · rw [Dynamics.partialDeriv_apply, hpd1]
  · simp only [Dynamics.partialDeriv_apply, hpd1, hpd2, cylKeplerField_four]; ring

end HamiltoniansAndFields

/-! ### 3. Cylindrical-to-Cartesian Coordinate Change and Trajectory Pushforward -/

section CylindricalToCartesian

/-- Cylindrical-to-Cartesian phase space transformation
`(r, θ, z, p_R, p_S) ↦ (r cos θ, r sin θ, z, p_R cos θ - (p_S / r) sin θ,
p_R sin θ + (p_S / r) cos θ)`. -/
noncomputable def cylToCart (u : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![u 0 * Real.cos (u 1), u 0 * Real.sin (u 1), u 2,
    u 3 * Real.cos (u 1) - (u 4 / u 0) * Real.sin (u 1),
    u 3 * Real.sin (u 1) + (u 4 / u 0) * Real.cos (u 1)]

lemma cylToCart_def (u : Fin 5 → ℝ) :
    cylToCart u =
      ![u 0 * Real.cos (u 1), u 0 * Real.sin (u 1), u 2,
        u 3 * Real.cos (u 1) - (u 4 / u 0) * Real.sin (u 1),
        u 3 * Real.sin (u 1) + (u 4 / u 0) * Real.cos (u 1)] := by rfl

@[simp, grind =] lemma cylToCart_zero (u : Fin 5 → ℝ) :
    cylToCart u 0 = u 0 * Real.cos (u 1) := by rfl
@[simp, grind =] lemma cylToCart_one (u : Fin 5 → ℝ) :
    cylToCart u 1 = u 0 * Real.sin (u 1) := by rfl
@[simp, grind =] lemma cylToCart_two (u : Fin 5 → ℝ) : cylToCart u 2 = u 2 := by rfl
@[simp, grind =] lemma cylToCart_three (u : Fin 5 → ℝ) :
    cylToCart u 3 = u 3 * Real.cos (u 1) - (u 4 / u 0) * Real.sin (u 1) := by rfl
@[simp, grind =] lemma cylToCart_four (u : Fin 5 → ℝ) :
    cylToCart u 4 = u 3 * Real.sin (u 1) + (u 4 / u 0) * Real.cos (u 1) := by rfl

/-- The cylindrical-to-Cartesian map preserves the Kepler Hamiltonian whenever `u 0 ≠ 0`. -/
theorem cartHamiltonian_cylToCart (k : ℝ) {u : Fin 5 → ℝ} (hu : u 0 ≠ 0) :
    cartHamiltonian k (cylToCart u) = cylHamiltonian k u := by
  rw [cartHamiltonian_def, keplerPotential_def, cartPos_apply, cylHamiltonian_def,
    cylToCart_zero, cylToCart_one, cylToCart_two, cylToCart_three, cylToCart_four]
  have hmom : (u 3 * Real.cos (u 1) - (u 4 / u 0) * Real.sin (u 1)) ^ 2 +
      (u 3 * Real.sin (u 1) + (u 4 / u 0) * Real.cos (u 1)) ^ 2 =
      (u 3) ^ 2 + (u 4) ^ 2 / (u 0) ^ 2 := by
    have hcs := Real.cos_sq_add_sin_sq (u 1)
    field_simp [hu]
    linear_combination ((u 0) ^ 2 * (u 3) ^ 2 + (u 4) ^ 2) * hcs
  have hpos : (u 0 * Real.cos (u 1)) ^ 2 + (u 0 * Real.sin (u 1)) ^ 2 = (u 0) ^ 2 := by
    linear_combination (u 0) ^ 2 * Real.cos_sq_add_sin_sq (u 1)
  rw [hmom, hpos]
  ring_nf

/-- `cylToCart` is differentiable at every state `u` with `u 0 ≠ 0`. -/
theorem differentiableAt_cylToCart {u : Fin 5 → ℝ} (hu : u 0 ≠ 0) :
    DifferentiableAt ℝ cylToCart u := by
  have h0 := differentiableAt_fin5 u 0
  have h1 := differentiableAt_fin5 u 1
  have h2 := differentiableAt_fin5 u 2
  have h3 := differentiableAt_fin5 u 3
  have h4 := differentiableAt_fin5 u 4
  have hcos : DifferentiableAt ℝ (fun w : Fin 5 → ℝ ↦ Real.cos (w 1)) u :=
    Real.differentiableAt_cos.comp u h1
  have hsin : DifferentiableAt ℝ (fun w : Fin 5 → ℝ ↦ Real.sin (w 1)) u :=
    Real.differentiableAt_sin.comp u h1
  have hdiv : DifferentiableAt ℝ (fun w : Fin 5 → ℝ ↦ w 4 / w 0) u :=
    differentiableAt_fun_div h4 h0 hu
  refine differentiableAt_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact h0.fun_mul hcos
  · exact h0.fun_mul hsin
  · exact h2
  · exact (h3.fun_mul hcos).fun_sub (hdiv.fun_mul hsin)
  · exact (h3.fun_mul hsin).fun_add (hdiv.fun_mul hcos)

/-- Pushforward of `cylKeplerField k` under `fderiv ℝ cylToCart u` equals
`cartKeplerField k (cylToCart u)` whenever `u 0 ≠ 0`. -/
theorem fderiv_cylToCart_cylKeplerField (k : ℝ) {u : Fin 5 → ℝ} (hu : u 0 ≠ 0) :
    fderiv ℝ cylToCart u (cylKeplerField k u) = cartKeplerField k (cylToCart u) := by
  have hdiff := differentiableAt_cylToCart hu
  set v := cylKeplerField k u
  have h0 := hasDerivAt_coord_add_smul u v 0
  have h1 := hasDerivAt_coord_add_smul u v 1
  have h2 := hasDerivAt_coord_add_smul u v 2
  have h3 := hasDerivAt_coord_add_smul u v 3
  have h4 := hasDerivAt_coord_add_smul u v 4
  have hcos := h1.cos
  have hsin := h1.sin
  have hps_r := h4.fun_div h0 (by simpa using hu)
  have hxy : (u 0 * Real.cos (u 1)) ^ 2 + (u 0 * Real.sin (u 1)) ^ 2 = (u 0) ^ 2 := by
    linear_combination (u 0) ^ 2 * Real.cos_sq_add_sin_sq (u 1)
  have hpos := cylDenom_pos hu
  have hsne := Real.sqrt_ne_zero'.mpr hpos
  have hc0 : HasDerivAt (fun t : ℝ ↦ cylToCart (u + t • v) 0)
      (cartKeplerField k (cylToCart u) 0) 0 := by
    refine (h0.fun_mul hcos).congr_deriv ?_
    simp only [zero_smul, add_zero, v, cylKeplerField_zero, cylKeplerField_one,
      cartKeplerField_zero, cylToCart_three]
    field_simp [hu]; ring
  have hc1 : HasDerivAt (fun t : ℝ ↦ cylToCart (u + t • v) 1)
      (cartKeplerField k (cylToCart u) 1) 0 := by
    refine (h0.fun_mul hsin).congr_deriv ?_
    simp only [zero_smul, add_zero, v, cylKeplerField_zero, cylKeplerField_one,
      cartKeplerField_one, cylToCart_four]
    field_simp [hu]
  have hc2 : HasDerivAt (fun t : ℝ ↦ cylToCart (u + t • v) 2)
      (cartKeplerField k (cylToCart u) 2) 0 := by
    refine h2.congr_deriv ?_
    simp only [v, cylKeplerField_two, cartKeplerField_two, cylToCart_zero, cylToCart_one,
      cylToCart_three, cylToCart_four]
    have hsimp : u 0 * Real.cos (u 1) * (u 3 * Real.sin (u 1) + u 4 / u 0 * Real.cos (u 1)) -
        u 0 * Real.sin (u 1) * (u 3 * Real.cos (u 1) - u 4 / u 0 * Real.sin (u 1)) =
        u 4 * (Real.cos (u 1) ^ 2 + Real.sin (u 1) ^ 2) := by
      field_simp [hu]; ring
    rw [hsimp, Real.cos_sq_add_sin_sq]
    ring
  have hc3 : HasDerivAt (fun t : ℝ ↦ cylToCart (u + t • v) 3)
      (cartKeplerField k (cylToCart u) 3) 0 := by
    refine ((h3.fun_mul hcos).fun_sub (hps_r.fun_mul hsin)).congr_deriv ?_
    simp only [zero_smul, add_zero, v, cylKeplerField_zero, cylKeplerField_one,
      cylKeplerField_three, cylKeplerField_four, cartKeplerField_three, cylToCart_zero,
      cylToCart_one, cylToCart_two, hxy]
    field_simp [hu, hpos.ne', hsne]; ring
  have hc4 : HasDerivAt (fun t : ℝ ↦ cylToCart (u + t • v) 4)
      (cartKeplerField k (cylToCart u) 4) 0 := by
    refine ((h3.fun_mul hsin).fun_add (hps_r.fun_mul hcos)).congr_deriv ?_
    simp only [zero_smul, add_zero, v, cylKeplerField_zero, cylKeplerField_one,
      cylKeplerField_three, cylKeplerField_four, cartKeplerField_four, cylToCart_zero,
      cylToCart_one, cylToCart_two, hxy]
    field_simp [hu, hpos.ne', hsne]; ring
  have hpi : HasDerivAt (fun t : ℝ ↦ cylToCart (u + t • v))
      (cartKeplerField k (cylToCart u)) 0 := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3
    · exact hc4
  exact fderiv_apply_eq_of_hasDerivAt hdiff hpi

/-- Any cylindrical trajectory solving `cylKeplerField k` pushes forward under `cylToCart`
to a Cartesian trajectory solving `cartKeplerField k`, provided `γ t 0 ≠ 0` (in particular
for `0 < γ t 0`). -/
theorem hasDerivWithinAt_cylToCart_comp (k : ℝ) {γ : ℝ → Fin 5 → ℝ} {s : Set ℝ} {t : ℝ}
    (hγ : HasDerivWithinAt γ (cylKeplerField k (γ t)) s t) (hu : γ t 0 ≠ 0) :
    HasDerivWithinAt (cylToCart ∘ γ) (cartKeplerField k (cylToCart (γ t))) s t := by
  have hcomp := (differentiableAt_cylToCart hu).hasFDerivAt.comp_hasDerivWithinAt t hγ
  rwa [fderiv_cylToCart_cylKeplerField k hu] at hcomp

end CylindricalToCartesian


end HeisenbergKepler

end Papers.arxiv_2311_15746
