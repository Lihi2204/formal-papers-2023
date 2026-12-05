module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Talkington, Santiago Grijalva,
   "Phase Retrieval via Model-Free Power Flow Jacobian Recovery", arXiv:2305.09661 (v1),
   https://arxiv.org/abs/2305.09661. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Block

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Polar AC Power Flow Equations, Jacobian Submatrices, and Complex Sensitivities

This module formalizes the foundational AC power flow quantities and Jacobian sensitivity blocks
for an electric power network in polar coordinates (arXiv:2305.09661v1), verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2305_09661.complexAdmittance`, `Papers.arxiv_2305_09661.voltagePhasor`,
  `Papers.arxiv_2305_09661.voltagePhasor_eq_mul_exp`
- `Papers.arxiv_2305_09661.activePower`, `Papers.arxiv_2305_09661.reactivePower`,
  `Papers.arxiv_2305_09661.complexPower`,
  `Papers.arxiv_2305_09661.complexPower_eq_active_add_I_mul_reactive`
- `Papers.arxiv_2305_09661.dpdv`, `Papers.arxiv_2305_09661.dqdv`,
  `Papers.arxiv_2305_09661.dpdth`, `Papers.arxiv_2305_09661.dqdth`,
  `Papers.arxiv_2305_09661.dpdvSub`, `Papers.arxiv_2305_09661.dqdvSub`,
  `Papers.arxiv_2305_09661.dpdthSub`, `Papers.arxiv_2305_09661.dqdthSub`,
  `Papers.arxiv_2305_09661.powerFlowJacobian`
- `Papers.arxiv_2305_09661.dpdv_diag_eq`, `Papers.arxiv_2305_09661.dqdv_diag_eq`,
  `Papers.arxiv_2305_09661.dpdth_diag_eq`, `Papers.arxiv_2305_09661.dqdth_diag_eq`
- `Papers.arxiv_2305_09661.dsdv`, `Papers.arxiv_2305_09661.dsdth`,
  `Papers.arxiv_2305_09661.dsdv_re`, `Papers.arxiv_2305_09661.dsdv_im`,
  `Papers.arxiv_2305_09661.dsdth_re`, `Papers.arxiv_2305_09661.dsdth_im`
- `Papers.arxiv_2305_09661.hasDerivAt_activePower_angle`,
  `Papers.arxiv_2305_09661.hasDerivAt_reactivePower_angle`,
  `Papers.arxiv_2305_09661.hasDerivAt_activePower_mag`,
  `Papers.arxiv_2305_09661.hasDerivAt_reactivePower_mag`

## Source correspondence

- `main_arxiv.tex` (`arXiv:2305.09661v1`):
  - Section 2.3.1 (`\label{sec:power_balance_equations}`, `\eqref{eq:power_balance}`):
    `activePower`, `reactivePower`, `complexAdmittance`, `voltagePhasor`,
    `voltagePhasor_eq_mul_exp`, `complexPower`, `complexPower_eq_active_add_I_mul_reactive`.
  - Section 2.3.2 (`\label{sec:rectangular-review}`, `\eqref{eq:nr_pf_definition}`):
    `powerFlowJacobian`.
  - Section 2.4 (`\label{sec:jacobian_structure_review}`, `\eqref{eq:vmag_jac_blocks}`,
    `\eqref{eq:vph_jac_blocks}`): `dpdv`, `dqdv`, `dpdth`, `dqdth`, `dpdvSub`, `dqdvSub`,
    `dpdthSub`, `dqdthSub`, `dpdv_diag_eq`, `dqdv_diag_eq`, `dpdth_diag_eq`, `dqdth_diag_eq`,
    `hasDerivAt_activePower_angle`, `hasDerivAt_reactivePower_angle`,
    `hasDerivAt_activePower_mag`, `hasDerivAt_reactivePower_mag`.
  - Appendix C.1: `dsdv`, `dsdth`, `dsdv_re`, `dsdv_im`,
    `dsdth_re`, `dsdth_im`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for paper-wide matrix-order,
sign/quantifier, and transpose errata formalized in downstream modules).
-/

public section

namespace Papers.arxiv_2305_09661

open scoped Matrix

/-! ### Complex admittance and voltage phasors -/

/-- Complex nodal admittance matrix `Y = G + i B` built from conductance `G` and susceptance
`B`. -/
noncomputable def complexAdmittance {ι : Type*} (G B : Matrix ι ι ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun i k ↦ (G i k : ℂ) + Complex.I * (B i k : ℂ)

/-- Definitional expansion of `complexAdmittance`. -/
theorem complexAdmittance_def {ι : Type*} (G B : Matrix ι ι ℝ) :
    complexAdmittance G B = Matrix.of fun i k ↦ (G i k : ℂ) + Complex.I * (B i k : ℂ) := by
  rfl

/-- Entrywise evaluation of `complexAdmittance`. -/
@[simp] theorem complexAdmittance_apply {ι : Type*} (G B : Matrix ι ι ℝ) (i k : ι) :
    complexAdmittance G B i k = (G i k : ℂ) + Complex.I * (B i k : ℂ) := by
  rfl

/-- Complex bus voltage phasor `v i * (cos (θ i) + i * sin (θ i))` in rectangular form. -/
noncomputable def voltagePhasor {ι : Type*} (v θ : ι → ℝ) (i : ι) : ℂ :=
  (v i : ℂ) * ((Real.cos (θ i) : ℂ) + Complex.I * (Real.sin (θ i) : ℂ))

/-- Definitional expansion of `voltagePhasor`. -/
theorem voltagePhasor_def {ι : Type*} (v θ : ι → ℝ) :
    voltagePhasor v θ =
      fun i ↦ (v i : ℂ) * ((Real.cos (θ i) : ℂ) + Complex.I * (Real.sin (θ i) : ℂ)) := by
  rfl

/-- Pointwise evaluation of `voltagePhasor`. -/
@[simp] theorem voltagePhasor_apply {ι : Type*} (v θ : ι → ℝ) (i : ι) :
    voltagePhasor v θ i =
      (v i : ℂ) * ((Real.cos (θ i) : ℂ) + Complex.I * (Real.sin (θ i) : ℂ)) := by
  rfl

/-- Polar exponential form `v i * exp (i * θ i)` of `voltagePhasor`. -/
theorem voltagePhasor_eq_mul_exp {ι : Type*} (v θ : ι → ℝ) (i : ι) :
    voltagePhasor v θ i = (v i : ℂ) * Complex.exp (Complex.I * (θ i : ℂ)) := by
  rw [voltagePhasor_apply, mul_comm Complex.I (θ i : ℂ), Complex.exp_mul_I,
    Complex.ofReal_cos, Complex.ofReal_sin]
  ring

/-! ### Polar AC power balance equations -/

/-- Active power injection `p i` at bus `i` in polar coordinates. -/
noncomputable def activePower {ι : Type*} [Fintype ι] (G B : Matrix ι ι ℝ)
    (θ v : ι → ℝ) (i : ι) : ℝ :=
  v i * ∑ k : ι, v k * (G i k * Real.cos (θ i - θ k) + B i k * Real.sin (θ i - θ k))

/-- Definitional expansion of `activePower`. -/
theorem activePower_def {ι : Type*} [Fintype ι] (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) :
    activePower G B θ v = fun i ↦
      v i * ∑ k : ι, v k * (G i k * Real.cos (θ i - θ k) + B i k * Real.sin (θ i - θ k)) := by
  rfl

/-- Pointwise evaluation of `activePower`. -/
theorem activePower_apply {ι : Type*} [Fintype ι] (G B : Matrix ι ι ℝ)
    (θ v : ι → ℝ) (i : ι) :
    activePower G B θ v i =
      v i * ∑ k : ι, v k * (G i k * Real.cos (θ i - θ k) + B i k * Real.sin (θ i - θ k)) := by
  rfl

/-- Reactive power injection `q i` at bus `i` in polar coordinates. -/
noncomputable def reactivePower {ι : Type*} [Fintype ι] (G B : Matrix ι ι ℝ)
    (θ v : ι → ℝ) (i : ι) : ℝ :=
  v i * ∑ k : ι, v k * (G i k * Real.sin (θ i - θ k) - B i k * Real.cos (θ i - θ k))

/-- Definitional expansion of `reactivePower`. -/
theorem reactivePower_def {ι : Type*} [Fintype ι] (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) :
    reactivePower G B θ v = fun i ↦
      v i * ∑ k : ι, v k * (G i k * Real.sin (θ i - θ k) - B i k * Real.cos (θ i - θ k)) := by
  rfl

/-- Pointwise evaluation of `reactivePower`. -/
theorem reactivePower_apply {ι : Type*} [Fintype ι] (G B : Matrix ι ι ℝ)
    (θ v : ι → ℝ) (i : ι) :
    reactivePower G B θ v i =
      v i * ∑ k : ι, v k * (G i k * Real.sin (θ i - θ k) - B i k * Real.cos (θ i - θ k)) := by
  rfl

/-- Complex power injection `s i = vbar i * star ((Y *ᵥ vbar) i)` at bus `i`. -/
noncomputable def complexPower {ι : Type*} [Fintype ι] (G B : Matrix ι ι ℝ)
    (θ v : ι → ℝ) (i : ι) : ℂ :=
  voltagePhasor v θ i * star ((complexAdmittance G B *ᵥ voltagePhasor v θ) i)

/-- Definitional expansion of `complexPower`. -/
theorem complexPower_def {ι : Type*} [Fintype ι] (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) :
    complexPower G B θ v = fun i ↦
      voltagePhasor v θ i * star ((complexAdmittance G B *ᵥ voltagePhasor v θ) i) := by
  rfl

/-- Pointwise evaluation of `complexPower`. -/
theorem complexPower_apply {ι : Type*} [Fintype ι] (G B : Matrix ι ι ℝ)
    (θ v : ι → ℝ) (i : ι) :
    complexPower G B θ v i =
      voltagePhasor v θ i * star ((complexAdmittance G B *ᵥ voltagePhasor v θ) i) := by
  rfl

private lemma voltagePhasor_mul_star_adm_mul_star_voltagePhasor {ι : Type*}
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (i k : ι) :
    voltagePhasor v θ i * star (complexAdmittance G B i k) * star (voltagePhasor v θ k) =
      ((v i * (v k * (G i k * Real.cos (θ i - θ k) + B i k * Real.sin (θ i - θ k))) : ℝ) : ℂ) +
        Complex.I *
          ((v i * (v k * (G i k * Real.sin (θ i - θ k) - B i k * Real.cos (θ i - θ k))) : ℝ) :
            ℂ) := by
  apply Complex.ext <;>
    simp [Real.cos_sub, Real.sin_sub] <;>
    ring

/-- The complex power injection decomposes as `activePower + i * reactivePower`. -/
theorem complexPower_eq_active_add_I_mul_reactive {ι : Type*} [Fintype ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (i : ι) :
    complexPower G B θ v i =
      (activePower G B θ v i : ℂ) + Complex.I * (reactivePower G B θ v i : ℂ) := by
  rw [complexPower_apply, Matrix.mulVec, dotProduct]
  simp only [star_sum, star_mul', Finset.mul_sum]
  have hsum :
      (∑ k : ι, voltagePhasor v θ i *
        (star (complexAdmittance G B i k) * star (voltagePhasor v θ k))) =
        ∑ k : ι,
          (((v i * (v k * (G i k * Real.cos (θ i - θ k) + B i k * Real.sin (θ i - θ k))) : ℝ) :
              ℂ) +
            Complex.I *
              ((v i * (v k * (G i k * Real.sin (θ i - θ k) - B i k * Real.cos (θ i - θ k))) :
                  ℝ) : ℂ)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := voltagePhasor_mul_star_adm_mul_star_voltagePhasor G B θ v i k
    calc
      voltagePhasor v θ i * (star (complexAdmittance G B i k) * star (voltagePhasor v θ k))
          = voltagePhasor v θ i * star (complexAdmittance G B i k) *
              star (voltagePhasor v θ k) := by ring
      _ = _ := hk
  rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [← Complex.ofReal_sum, ← Finset.mul_sum, activePower_apply, reactivePower_apply]

/-! ### Power flow Jacobian submatrices and block Jacobian -/

/-- Sensitivity matrix `∂p/∂v` of active power injections with respect to voltage magnitudes. -/
noncomputable def dpdv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i k ↦
    if i = k then
      2 * v i * G i i +
        ∑ j ∈ Finset.univ.erase i,
          v j * (G i j * Real.cos (θ i - θ j) + B i j * Real.sin (θ i - θ j))
    else
      v i * (G i k * Real.cos (θ i - θ k) + B i k * Real.sin (θ i - θ k))

/-- Definitional expansion of `dpdv`. -/
theorem dpdv_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) :
    dpdv G B θ v = Matrix.of fun i k ↦
      if i = k then
        2 * v i * G i i +
          ∑ j ∈ Finset.univ.erase i,
            v j * (G i j * Real.cos (θ i - θ j) + B i j * Real.sin (θ i - θ j))
      else
        v i * (G i k * Real.cos (θ i - θ k) + B i k * Real.sin (θ i - θ k)) := by
  rfl

/-- Entrywise evaluation of `dpdv`. -/
theorem dpdv_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (i k : ι) :
    dpdv G B θ v i k =
      if i = k then
        2 * v i * G i i +
          ∑ j ∈ Finset.univ.erase i,
            v j * (G i j * Real.cos (θ i - θ j) + B i j * Real.sin (θ i - θ j))
      else
        v i * (G i k * Real.cos (θ i - θ k) + B i k * Real.sin (θ i - θ k)) := by
  rfl

/-- Sensitivity matrix `∂q/∂v` of reactive power injections with respect to voltage magnitudes. -/
noncomputable def dqdv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i k ↦
    if i = k then
      -2 * v i * B i i +
        ∑ j ∈ Finset.univ.erase i,
          v j * (G i j * Real.sin (θ i - θ j) - B i j * Real.cos (θ i - θ j))
    else
      v i * (G i k * Real.sin (θ i - θ k) - B i k * Real.cos (θ i - θ k))

/-- Definitional expansion of `dqdv`. -/
theorem dqdv_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) :
    dqdv G B θ v = Matrix.of fun i k ↦
      if i = k then
        -2 * v i * B i i +
          ∑ j ∈ Finset.univ.erase i,
            v j * (G i j * Real.sin (θ i - θ j) - B i j * Real.cos (θ i - θ j))
      else
        v i * (G i k * Real.sin (θ i - θ k) - B i k * Real.cos (θ i - θ k)) := by
  rfl

/-- Entrywise evaluation of `dqdv`. -/
theorem dqdv_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (i k : ι) :
    dqdv G B θ v i k =
      if i = k then
        -2 * v i * B i i +
          ∑ j ∈ Finset.univ.erase i,
            v j * (G i j * Real.sin (θ i - θ j) - B i j * Real.cos (θ i - θ j))
      else
        v i * (G i k * Real.sin (θ i - θ k) - B i k * Real.cos (θ i - θ k)) := by
  rfl

/-- Sensitivity matrix `∂p/∂θ` of active power injections with respect to voltage phase angles. -/
noncomputable def dpdth {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i k ↦
    if i = k then
      -v i * ∑ j ∈ Finset.univ.erase i,
        v j * (G i j * Real.sin (θ i - θ j) - B i j * Real.cos (θ i - θ j))
    else
      v i * v k * (G i k * Real.sin (θ i - θ k) - B i k * Real.cos (θ i - θ k))

/-- Definitional expansion of `dpdth`. -/
theorem dpdth_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) :
    dpdth G B θ v = Matrix.of fun i k ↦
      if i = k then
        -v i * ∑ j ∈ Finset.univ.erase i,
          v j * (G i j * Real.sin (θ i - θ j) - B i j * Real.cos (θ i - θ j))
      else
        v i * v k * (G i k * Real.sin (θ i - θ k) - B i k * Real.cos (θ i - θ k)) := by
  rfl

/-- Entrywise evaluation of `dpdth`. -/
theorem dpdth_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (i k : ι) :
    dpdth G B θ v i k =
      if i = k then
        -v i * ∑ j ∈ Finset.univ.erase i,
          v j * (G i j * Real.sin (θ i - θ j) - B i j * Real.cos (θ i - θ j))
      else
        v i * v k * (G i k * Real.sin (θ i - θ k) - B i k * Real.cos (θ i - θ k)) := by
  rfl

/-- Sensitivity matrix `∂q/∂θ` of reactive power injections with respect to voltage phase angles. -/
noncomputable def dqdth {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i k ↦
    if i = k then
      v i * ∑ j ∈ Finset.univ.erase i,
        v j * (G i j * Real.cos (θ i - θ j) + B i j * Real.sin (θ i - θ j))
    else
      -(v i * v k * (G i k * Real.cos (θ i - θ k) + B i k * Real.sin (θ i - θ k)))

/-- Definitional expansion of `dqdth`. -/
theorem dqdth_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) :
    dqdth G B θ v = Matrix.of fun i k ↦
      if i = k then
        v i * ∑ j ∈ Finset.univ.erase i,
          v j * (G i j * Real.cos (θ i - θ j) + B i j * Real.sin (θ i - θ j))
      else
        -(v i * v k * (G i k * Real.cos (θ i - θ k) + B i k * Real.sin (θ i - θ k))) := by
  rfl

/-- Entrywise evaluation of `dqdth`. -/
theorem dqdth_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (i k : ι) :
    dqdth G B θ v i k =
      if i = k then
        v i * ∑ j ∈ Finset.univ.erase i,
          v j * (G i j * Real.cos (θ i - θ j) + B i j * Real.sin (θ i - θ j))
      else
        -(v i * v k * (G i k * Real.cos (θ i - θ k) + B i k * Real.sin (θ i - θ k))) := by
  rfl

/-- Principal submatrix of `dpdv` restricted to a subset `Bset` of PQ buses. -/
noncomputable def dpdvSub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (Bset : Finset ι) : Matrix ↥Bset ↥Bset ℝ :=
  (dpdv G B θ v).submatrix Subtype.val Subtype.val

/-- Definitional expansion of `dpdvSub`. -/
theorem dpdvSub_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (Bset : Finset ι) :
    dpdvSub G B θ v Bset = (dpdv G B θ v).submatrix Subtype.val Subtype.val := by
  rfl

/-- Entrywise evaluation of `dpdvSub`. -/
@[simp] theorem dpdvSub_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (Bset : Finset ι) (i k : ↥Bset) :
    dpdvSub G B θ v Bset i k = dpdv G B θ v i k := by
  rfl

/-- Principal submatrix of `dqdv` restricted to a subset `Bset` of PQ buses. -/
noncomputable def dqdvSub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (Bset : Finset ι) : Matrix ↥Bset ↥Bset ℝ :=
  (dqdv G B θ v).submatrix Subtype.val Subtype.val

/-- Definitional expansion of `dqdvSub`. -/
theorem dqdvSub_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (Bset : Finset ι) :
    dqdvSub G B θ v Bset = (dqdv G B θ v).submatrix Subtype.val Subtype.val := by
  rfl

/-- Entrywise evaluation of `dqdvSub`. -/
@[simp] theorem dqdvSub_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (Bset : Finset ι) (i k : ↥Bset) :
    dqdvSub G B θ v Bset i k = dqdv G B θ v i k := by
  rfl

/-- Principal submatrix of `dpdth` restricted to a subset `Bset` of PQ buses. -/
noncomputable def dpdthSub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (Bset : Finset ι) : Matrix ↥Bset ↥Bset ℝ :=
  (dpdth G B θ v).submatrix Subtype.val Subtype.val

/-- Definitional expansion of `dpdthSub`. -/
theorem dpdthSub_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (Bset : Finset ι) :
    dpdthSub G B θ v Bset = (dpdth G B θ v).submatrix Subtype.val Subtype.val := by
  rfl

/-- Entrywise evaluation of `dpdthSub`. -/
@[simp] theorem dpdthSub_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (Bset : Finset ι) (i k : ↥Bset) :
    dpdthSub G B θ v Bset i k = dpdth G B θ v i k := by
  rfl

/-- Principal submatrix of `dqdth` restricted to a subset `Bset` of PQ buses. -/
noncomputable def dqdthSub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (Bset : Finset ι) : Matrix ↥Bset ↥Bset ℝ :=
  (dqdth G B θ v).submatrix Subtype.val Subtype.val

/-- Definitional expansion of `dqdthSub`. -/
theorem dqdthSub_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (Bset : Finset ι) :
    dqdthSub G B θ v Bset = (dqdth G B θ v).submatrix Subtype.val Subtype.val := by
  rfl

/-- Entrywise evaluation of `dqdthSub`. -/
@[simp] theorem dqdthSub_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (Bset : Finset ι) (i k : ↥Bset) :
    dqdthSub G B θ v Bset i k = dqdth G B θ v i k := by
  rfl

/-- Full AC power flow Jacobian matrix `[[∂p/∂θ, ∂p/∂v], [∂q/∂θ, ∂q/∂v]]` on bus subset
`Bset`. -/
noncomputable def powerFlowJacobian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (Bset : Finset ι) :
    Matrix (↥Bset ⊕ ↥Bset) (↥Bset ⊕ ↥Bset) ℝ :=
  Matrix.fromBlocks (dpdthSub G B θ v Bset) (dpdvSub G B θ v Bset)
    (dqdthSub G B θ v Bset) (dqdvSub G B θ v Bset)

/-- Definitional expansion of `powerFlowJacobian`. -/
theorem powerFlowJacobian_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (Bset : Finset ι) :
    powerFlowJacobian G B θ v Bset =
      Matrix.fromBlocks (dpdthSub G B θ v Bset) (dpdvSub G B θ v Bset)
        (dqdthSub G B θ v Bset) (dqdvSub G B θ v Bset) := by
  rfl

/-- Top-left block entry of `powerFlowJacobian`. -/
@[simp] theorem powerFlowJacobian_apply₁₁ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (Bset : Finset ι) (i k : ↥Bset) :
    powerFlowJacobian G B θ v Bset (Sum.inl i) (Sum.inl k) = dpdth G B θ v i k := by
  rfl

/-- Top-right block entry of `powerFlowJacobian`. -/
@[simp] theorem powerFlowJacobian_apply₁₂ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (Bset : Finset ι) (i k : ↥Bset) :
    powerFlowJacobian G B θ v Bset (Sum.inl i) (Sum.inr k) = dpdv G B θ v i k := by
  rfl

/-- Bottom-left block entry of `powerFlowJacobian`. -/
@[simp] theorem powerFlowJacobian_apply₂₁ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (Bset : Finset ι) (i k : ↥Bset) :
    powerFlowJacobian G B θ v Bset (Sum.inr i) (Sum.inl k) = dqdth G B θ v i k := by
  rfl

/-- Bottom-right block entry of `powerFlowJacobian`. -/
@[simp] theorem powerFlowJacobian_apply₂₂ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (Bset : Finset ι) (i k : ↥Bset) :
    powerFlowJacobian G B θ v Bset (Sum.inr i) (Sum.inr k) = dqdv G B θ v i k := by
  rfl

private lemma activePower_eq_self_add_erase {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (i : ι) :
    activePower G B θ v i = G i i * v i ^ 2 +
      v i * ∑ j ∈ Finset.univ.erase i,
        v j * (G i j * Real.cos (θ i - θ j) + B i j * Real.sin (θ i - θ j)) := by
  rw [activePower_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [sub_self, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero]
  ring

private lemma reactivePower_eq_self_add_erase {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (i : ι) :
    reactivePower G B θ v i = -(B i i * v i ^ 2) +
      v i * ∑ j ∈ Finset.univ.erase i,
        v j * (G i j * Real.sin (θ i - θ j) - B i j * Real.cos (θ i - θ j)) := by
  rw [reactivePower_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [sub_self, Real.sin_zero, Real.cos_zero, mul_zero, mul_one, zero_sub]
  ring

/-- Alternative diagonal expression `∂p_i/∂v_i = p_i / v_i + G_ii * v_i` when `v i ≠ 0`. -/
theorem dpdv_diag_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (i : ι) (hvi : v i ≠ 0) :
    dpdv G B θ v i i = activePower G B θ v i / v i + G i i * v i := by
  simp only [dpdv_apply, ite_true]
  rw [activePower_eq_self_add_erase]
  field_simp [hvi]
  ring

/-- Alternative diagonal expression `∂q_i/∂v_i = q_i / v_i - B_ii * v_i` when `v i ≠ 0`. -/
theorem dqdv_diag_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (i : ι) (hvi : v i ≠ 0) :
    dqdv G B θ v i i = reactivePower G B θ v i / v i - B i i * v i := by
  simp only [dqdv_apply, ite_true]
  rw [reactivePower_eq_self_add_erase]
  field_simp [hvi]
  ring

/-- Alternative diagonal expression `∂p_i/∂θ_i = -q_i - B_ii * v_i^2`. -/
theorem dpdth_diag_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (i : ι) :
    dpdth G B θ v i i = -reactivePower G B θ v i - B i i * v i ^ 2 := by
  simp only [dpdth_apply, ite_true]
  rw [reactivePower_eq_self_add_erase]
  ring

/-- Alternative diagonal expression `∂q_i/∂θ_i = p_i - G_ii * v_i^2`. -/
theorem dqdth_diag_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (i : ι) :
    dqdth G B θ v i i = activePower G B θ v i - G i i * v i ^ 2 := by
  simp only [dqdth_apply, ite_true]
  rw [activePower_eq_self_add_erase]
  ring

/-! ### Complex sensitivity matrices -/

/-- Closed-form complex power sensitivity matrix `∂s/∂v`. -/
noncomputable def dsdv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) : Matrix ι ι ℂ :=
  let Yc := (complexAdmittance G B).map star
  let vc := star (voltagePhasor v θ)
  Matrix.diagonal (voltagePhasor v θ) *
    (Matrix.diagonal (Yc *ᵥ vc) + Yc * Matrix.diagonal vc) *
    Matrix.diagonal (fun i ↦ (v i : ℂ)⁻¹)

/-- Definitional expansion of `dsdv`. -/
theorem dsdv_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) :
    dsdv G B θ v =
      Matrix.diagonal (voltagePhasor v θ) *
        (Matrix.diagonal (((complexAdmittance G B).map star) *ᵥ star (voltagePhasor v θ)) +
          (complexAdmittance G B).map star * Matrix.diagonal (star (voltagePhasor v θ))) *
        Matrix.diagonal (fun i ↦ (v i : ℂ)⁻¹) := by
  rfl

/-- Entrywise evaluation of `dsdv`. -/
theorem dsdv_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (i k : ι) :
    dsdv G B θ v i k =
      voltagePhasor v θ i *
        ((if i = k then
            (((complexAdmittance G B).map star) *ᵥ star (voltagePhasor v θ)) i else 0) +
          star (complexAdmittance G B i k) * star (voltagePhasor v θ k)) *
        (v k : ℂ)⁻¹ := by
  rw [dsdv_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp [Matrix.add_apply, Matrix.diagonal_apply, Matrix.mul_diagonal]

/-- Closed-form complex power sensitivity matrix `∂s/∂θ`. -/
noncomputable def dsdth {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) : Matrix ι ι ℂ :=
  let Yc := (complexAdmittance G B).map star
  let vc := star (voltagePhasor v θ)
  Complex.I • (Matrix.diagonal (voltagePhasor v θ) *
    (Matrix.diagonal (Yc *ᵥ vc) - Yc * Matrix.diagonal vc))

/-- Definitional expansion of `dsdth`. -/
theorem dsdth_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) :
    dsdth G B θ v =
      Complex.I • (Matrix.diagonal (voltagePhasor v θ) *
        (Matrix.diagonal (((complexAdmittance G B).map star) *ᵥ star (voltagePhasor v θ)) -
          (complexAdmittance G B).map star * Matrix.diagonal (star (voltagePhasor v θ)))) := by
  rfl

/-- Entrywise evaluation of `dsdth`. -/
theorem dsdth_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (i k : ι) :
    dsdth G B θ v i k =
      Complex.I * (voltagePhasor v θ i *
        ((if i = k then
            (((complexAdmittance G B).map star) *ᵥ star (voltagePhasor v θ)) i else 0) -
          star (complexAdmittance G B i k) * star (voltagePhasor v θ k))) := by
  rw [dsdth_def, Matrix.smul_apply, Matrix.diagonal_mul]
  simp [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.mul_diagonal, smul_eq_mul]

private lemma voltagePhasor_mul_conj_adm_mulVec {ι : Type*} [Fintype ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (i : ι) :
    voltagePhasor v θ i *
        (((complexAdmittance G B).map star) *ᵥ star (voltagePhasor v θ)) i =
      (activePower G B θ v i : ℂ) + Complex.I * (reactivePower G B θ v i : ℂ) := by
  rw [← complexPower_eq_active_add_I_mul_reactive, complexPower_apply, Matrix.mulVec, dotProduct,
    Matrix.mulVec, dotProduct]
  simp [star_sum, star_mul', mul_comm]

private lemma dsdv_eq_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) {i k : ι} (hik : i ≠ k) (hvk : v k ≠ 0) :
    dsdv G B θ v i k =
      ((v i * (G i k * Real.cos (θ i - θ k) + B i k * Real.sin (θ i - θ k)) : ℝ) : ℂ) +
        Complex.I *
          ((v i * (G i k * Real.sin (θ i - θ k) - B i k * Real.cos (θ i - θ k)) : ℝ) : ℂ) := by
  simp only [dsdv_apply, hik, ite_false, zero_add]
  have hvkc : (v k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hvk
  have hprod := voltagePhasor_mul_star_adm_mul_star_voltagePhasor G B θ v i k
  calc
    voltagePhasor v θ i * (star (complexAdmittance G B i k) * star (voltagePhasor v θ k)) *
        (v k : ℂ)⁻¹
        = (voltagePhasor v θ i * star (complexAdmittance G B i k) * star (voltagePhasor v θ k)) *
            (v k : ℂ)⁻¹ := by ring
    _ = _ := by
      rw [hprod]
      field_simp [hvkc]
      push_cast
      ring

private lemma dsdv_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) {i : ι} (hvi : v i ≠ 0) :
    dsdv G B θ v i i =
      ((activePower G B θ v i / v i + G i i * v i : ℝ) : ℂ) +
        Complex.I * ((reactivePower G B θ v i / v i - B i i * v i : ℝ) : ℂ) := by
  simp only [dsdv_apply, ite_true]
  have hreassoc :
      voltagePhasor v θ i *
          ((((complexAdmittance G B).map star) *ᵥ star (voltagePhasor v θ)) i +
            star (complexAdmittance G B i i) * star (voltagePhasor v θ i)) *
          (v i : ℂ)⁻¹ =
        (voltagePhasor v θ i *
            (((complexAdmittance G B).map star) *ᵥ star (voltagePhasor v θ)) i +
          voltagePhasor v θ i *
            (star (complexAdmittance G B i i) * star (voltagePhasor v θ i))) *
          (v i : ℂ)⁻¹ := by
    ring
  rw [hreassoc, voltagePhasor_mul_conj_adm_mulVec]
  have hvic : (v i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hvi
  have hdiag := voltagePhasor_mul_star_adm_mul_star_voltagePhasor G B θ v i i
  simp only [sub_self, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero, zero_sub] at hdiag
  have hdiag' :
      voltagePhasor v θ i * (star (complexAdmittance G B i i) * star (voltagePhasor v θ i)) =
        ((v i * (v i * G i i) : ℝ) : ℂ) + Complex.I * ((v i * (v i * (-B i i)) : ℝ) : ℂ) := by
    calc
      voltagePhasor v θ i * (star (complexAdmittance G B i i) * star (voltagePhasor v θ i))
          = voltagePhasor v θ i * star (complexAdmittance G B i i) *
              star (voltagePhasor v θ i) := by ring
      _ = _ := hdiag
  rw [hdiag']
  push_cast
  field_simp [hvic]
  ring

private lemma re_ofReal_add_I_mul_ofReal (x y : ℝ) :
    ((x : ℂ) + Complex.I * (y : ℂ)).re = x := by
  simp

private lemma im_ofReal_add_I_mul_ofReal (x y : ℝ) :
    ((x : ℂ) + Complex.I * (y : ℂ)).im = y := by
  simp

/-- Real part of `dsdv` equals `dpdv` when the column bus voltage magnitude `v k` is nonzero. -/
theorem dsdv_re {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (i k : ι) (hvk : v k ≠ 0) :
    (dsdv G B θ v i k).re = dpdv G B θ v i k := by
  by_cases hik : i = k
  · subst hik
    rw [dsdv_diag G B θ v hvk, dpdv_diag_eq G B θ v i hvk, re_ofReal_add_I_mul_ofReal]
  · rw [dsdv_eq_of_ne G B θ v hik hvk, re_ofReal_add_I_mul_ofReal]
    simp only [dpdv_apply, hik, ite_false]

/-- Imaginary part of `dsdv` equals `dqdv` when the column bus voltage magnitude `v k` is
nonzero. -/
theorem dsdv_im {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (i k : ι) (hvk : v k ≠ 0) :
    (dsdv G B θ v i k).im = dqdv G B θ v i k := by
  by_cases hik : i = k
  · subst hik
    rw [dsdv_diag G B θ v hvk, dqdv_diag_eq G B θ v i hvk, im_ofReal_add_I_mul_ofReal]
  · rw [dsdv_eq_of_ne G B θ v hik hvk, im_ofReal_add_I_mul_ofReal]
    simp only [dqdv_apply, hik, ite_false]

private lemma dsdth_eq_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) {i k : ι} (hik : i ≠ k) :
    dsdth G B θ v i k =
      ((v i * v k * (G i k * Real.sin (θ i - θ k) - B i k * Real.cos (θ i - θ k)) : ℝ) : ℂ) +
        Complex.I *
          ((-(v i * v k * (G i k * Real.cos (θ i - θ k) + B i k * Real.sin (θ i - θ k))) : ℝ) :
            ℂ) := by
  simp only [dsdth_apply, hik, ite_false, zero_sub]
  have hprod := voltagePhasor_mul_star_adm_mul_star_voltagePhasor G B θ v i k
  calc
    Complex.I * (voltagePhasor v θ i * -(star (complexAdmittance G B i k) *
        star (voltagePhasor v θ k)))
        = -Complex.I *
            (voltagePhasor v θ i * star (complexAdmittance G B i k) * star (voltagePhasor v θ k)) :=
          by ring
    _ = _ := by
      rw [hprod]
      apply Complex.ext <;> simp <;> ring

private lemma dsdth_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (i : ι) :
    dsdth G B θ v i i =
      ((-reactivePower G B θ v i - B i i * v i ^ 2 : ℝ) : ℂ) +
        Complex.I * ((activePower G B θ v i - G i i * v i ^ 2 : ℝ) : ℂ) := by
  simp only [dsdth_apply, ite_true]
  have hreassoc :
      Complex.I *
          (voltagePhasor v θ i *
            ((((complexAdmittance G B).map star) *ᵥ star (voltagePhasor v θ)) i -
              star (complexAdmittance G B i i) * star (voltagePhasor v θ i))) =
        Complex.I *
          (voltagePhasor v θ i *
              (((complexAdmittance G B).map star) *ᵥ star (voltagePhasor v θ)) i -
            voltagePhasor v θ i *
              (star (complexAdmittance G B i i) * star (voltagePhasor v θ i))) := by
    ring
  rw [hreassoc, voltagePhasor_mul_conj_adm_mulVec]
  have hdiag := voltagePhasor_mul_star_adm_mul_star_voltagePhasor G B θ v i i
  simp only [sub_self, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero, zero_sub] at hdiag
  have hdiag' :
      voltagePhasor v θ i * (star (complexAdmittance G B i i) * star (voltagePhasor v θ i)) =
        ((v i * (v i * G i i) : ℝ) : ℂ) + Complex.I * ((v i * (v i * (-B i i)) : ℝ) : ℂ) := by
    calc
      voltagePhasor v θ i * (star (complexAdmittance G B i i) * star (voltagePhasor v θ i))
          = voltagePhasor v θ i * star (complexAdmittance G B i i) *
              star (voltagePhasor v θ i) := by ring
      _ = _ := hdiag
  rw [hdiag']
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Real part of `dsdth` equals `dpdth` unconditionally. -/
theorem dsdth_re {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (i k : ι) :
    (dsdth G B θ v i k).re = dpdth G B θ v i k := by
  by_cases hik : i = k
  · subst hik
    rw [dsdth_diag, dpdth_diag_eq, re_ofReal_add_I_mul_ofReal]
  · rw [dsdth_eq_of_ne G B θ v hik, re_ofReal_add_I_mul_ofReal]
    simp only [dpdth_apply, hik, ite_false]

/-- Imaginary part of `dsdth` equals `dqdth` unconditionally. -/
theorem dsdth_im {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (i k : ι) :
    (dsdth G B θ v i k).im = dqdth G B θ v i k := by
  by_cases hik : i = k
  · subst hik
    rw [dsdth_diag, dqdth_diag_eq, im_ofReal_add_I_mul_ofReal]
  · rw [dsdth_eq_of_ne G B θ v hik, im_ofReal_add_I_mul_ofReal]
    simp only [dqdth_apply, hik, ite_false]

/-! ### Exact derivative verification -/

/-- Exact derivative of `activePower` at bus `i` with respect to angle `θ k`. -/
theorem hasDerivAt_activePower_angle {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (i k : ι) :
    HasDerivAt (fun t ↦ activePower G B (Function.update θ k t) v i)
      (dpdth G B θ v i k) (θ k) := by
  by_cases hik : i = k
  · subst hik
    have hfun :
        (fun t ↦ activePower G B (Function.update θ i t) v i) =
          fun t ↦ v i * (v i * G i i +
            ∑ j ∈ Finset.univ.erase i,
              v j * (G i j * Real.cos (t - θ j) + B i j * Real.sin (t - θ j))) := by
      funext t
      rw [activePower_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        Function.update_self]
      simp only [sub_self, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero]
      congr 1
      refine congrArg _ (Finset.sum_congr rfl fun j hj ↦ ?_)
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hfun]
    simp only [dpdth_apply, ite_true]
    have hsum :
        HasDerivAt
          (fun t ↦ ∑ j ∈ Finset.univ.erase i,
            v j * (G i j * Real.cos (t - θ j) + B i j * Real.sin (t - θ j)))
          (∑ j ∈ Finset.univ.erase i,
            v j * (G i j * (-Real.sin (θ i - θ j) * 1) + B i j * (Real.cos (θ i - θ j) * 1)))
          (θ i) := by
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      have hsub : HasDerivAt (fun t : ℝ ↦ t - θ j) 1 (θ i) := (hasDerivAt_id (θ i)).sub_const (θ j)
      have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (t - θ j))
          (-Real.sin (θ i - θ j) * 1) (θ i) :=
        by simpa only [Function.comp_def] using (Real.hasDerivAt_cos (θ i - θ j)).comp (θ i) hsub
      have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (t - θ j))
          (Real.cos (θ i - θ j) * 1) (θ i) :=
        by simpa only [Function.comp_def] using (Real.hasDerivAt_sin (θ i - θ j)).comp (θ i) hsub
      exact ((hcos.const_mul (G i j)).add (hsin.const_mul (B i j))).const_mul (v j)
    refine ((hsum.const_add (v i * G i i)).const_mul (v i)).congr_deriv ?_
    rw [neg_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  · have hfun :
        (fun t ↦ activePower G B (Function.update θ k t) v i) =
          fun t ↦ v i *
            (v k * (G i k * Real.cos (θ i - t) + B i k * Real.sin (θ i - t)) +
              ∑ j ∈ Finset.univ.erase k,
                v j * (G i j * Real.cos (θ i - θ j) + B i j * Real.sin (θ i - θ j))) := by
      funext t
      rw [activePower_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
        Function.update_of_ne hik, Function.update_self]
      congr 1
      refine congrArg _ (Finset.sum_congr rfl fun j hj ↦ ?_)
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hfun]
    simp only [dpdth_apply, hik, ite_false]
    have hsub : HasDerivAt (fun t : ℝ ↦ θ i - t) (-1) (θ k) :=
      (hasDerivAt_id (θ k)).const_sub (θ i)
    have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (θ i - t))
        (-Real.sin (θ i - θ k) * -1) (θ k) :=
      by simpa only [Function.comp_def] using (Real.hasDerivAt_cos (θ i - θ k)).comp (θ k) hsub
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (θ i - t))
        (Real.cos (θ i - θ k) * -1) (θ k) :=
      by simpa only [Function.comp_def] using (Real.hasDerivAt_sin (θ i - θ k)).comp (θ k) hsub
    have hkterm := ((hcos.const_mul (G i k)).add (hsin.const_mul (B i k))).const_mul (v k)
    let hc : ℝ :=
      ∑ j ∈ Finset.univ.erase k,
        v j * (G i j * Real.cos (θ i - θ j) + B i j * Real.sin (θ i - θ j))
    refine ((hkterm.add_const hc).const_mul (v i)).congr_deriv (by ring)

/-- Exact derivative of `reactivePower` at bus `i` with respect to angle `θ k`. -/
theorem hasDerivAt_reactivePower_angle {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (i k : ι) :
    HasDerivAt (fun t ↦ reactivePower G B (Function.update θ k t) v i)
      (dqdth G B θ v i k) (θ k) := by
  by_cases hik : i = k
  · subst hik
    have hfun :
        (fun t ↦ reactivePower G B (Function.update θ i t) v i) =
          fun t ↦ v i * (-(v i * B i i) +
            ∑ j ∈ Finset.univ.erase i,
              v j * (G i j * Real.sin (t - θ j) - B i j * Real.cos (t - θ j))) := by
      funext t
      rw [reactivePower_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        Function.update_self]
      simp only [sub_self, Real.sin_zero, Real.cos_zero, mul_zero, mul_one, zero_sub]
      have hsum :
          ∑ j ∈ Finset.univ.erase i,
            v j * (G i j * Real.sin (t - Function.update θ i t j) -
              B i j * Real.cos (t - Function.update θ i t j)) =
          ∑ j ∈ Finset.univ.erase i,
            v j * (G i j * Real.sin (t - θ j) - B i j * Real.cos (t - θ j)) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hsum]
      ring
    rw [hfun]
    simp only [dqdth_apply, ite_true]
    have hsum :
        HasDerivAt
          (fun t ↦ ∑ j ∈ Finset.univ.erase i,
            v j * (G i j * Real.sin (t - θ j) - B i j * Real.cos (t - θ j)))
          (∑ j ∈ Finset.univ.erase i,
            v j * (G i j * (Real.cos (θ i - θ j) * 1) - B i j * (-Real.sin (θ i - θ j) * 1)))
          (θ i) := by
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      have hsub : HasDerivAt (fun t : ℝ ↦ t - θ j) 1 (θ i) := (hasDerivAt_id (θ i)).sub_const (θ j)
      have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (t - θ j))
          (Real.cos (θ i - θ j) * 1) (θ i) :=
        by simpa only [Function.comp_def] using (Real.hasDerivAt_sin (θ i - θ j)).comp (θ i) hsub
      have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (t - θ j))
          (-Real.sin (θ i - θ j) * 1) (θ i) :=
        by simpa only [Function.comp_def] using (Real.hasDerivAt_cos (θ i - θ j)).comp (θ i) hsub
      exact ((hsin.const_mul (G i j)).sub (hcos.const_mul (B i j))).const_mul (v j)
    refine ((hsum.const_add (-(v i * B i i))).const_mul (v i)).congr_deriv ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  · have hfun :
        (fun t ↦ reactivePower G B (Function.update θ k t) v i) =
          fun t ↦ v i *
            (v k * (G i k * Real.sin (θ i - t) - B i k * Real.cos (θ i - t)) +
              ∑ j ∈ Finset.univ.erase k,
                v j * (G i j * Real.sin (θ i - θ j) - B i j * Real.cos (θ i - θ j))) := by
      funext t
      rw [reactivePower_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
        Function.update_of_ne hik, Function.update_self]
      congr 1
      refine congrArg _ (Finset.sum_congr rfl fun j hj ↦ ?_)
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hfun]
    simp only [dqdth_apply, hik, ite_false]
    have hsub : HasDerivAt (fun t : ℝ ↦ θ i - t) (-1) (θ k) :=
      (hasDerivAt_id (θ k)).const_sub (θ i)
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (θ i - t))
        (Real.cos (θ i - θ k) * -1) (θ k) :=
      by simpa only [Function.comp_def] using (Real.hasDerivAt_sin (θ i - θ k)).comp (θ k) hsub
    have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (θ i - t))
        (-Real.sin (θ i - θ k) * -1) (θ k) :=
      by simpa only [Function.comp_def] using (Real.hasDerivAt_cos (θ i - θ k)).comp (θ k) hsub
    have hkterm := ((hsin.const_mul (G i k)).sub (hcos.const_mul (B i k))).const_mul (v k)
    let hc : ℝ :=
      ∑ j ∈ Finset.univ.erase k,
        v j * (G i j * Real.sin (θ i - θ j) - B i j * Real.cos (θ i - θ j))
    refine ((hkterm.add_const hc).const_mul (v i)).congr_deriv (by ring)

/-- Exact derivative of `activePower` at bus `i` with respect to voltage magnitude `v k`. -/
theorem hasDerivAt_activePower_mag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (i k : ι) :
    HasDerivAt (fun t ↦ activePower G B θ (Function.update v k t) i)
      (dpdv G B θ v i k) (v k) := by
  by_cases hik : i = k
  · subst hik
    have hfun :
        (fun t ↦ activePower G B θ (Function.update v i t) i) =
          fun t ↦ t * (t * G i i +
            ∑ j ∈ Finset.univ.erase i,
              v j * (G i j * Real.cos (θ i - θ j) + B i j * Real.sin (θ i - θ j))) := by
      funext t
      rw [activePower_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        Function.update_self]
      simp only [sub_self, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero]
      congr 2
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hfun]
    simp only [dpdv_apply, ite_true]
    have hid : HasDerivAt (fun t : ℝ ↦ t) 1 (v i) := hasDerivAt_id (v i)
    have hlin := (hid.mul_const (G i i)).add_const
      (∑ j ∈ Finset.univ.erase i,
        v j * (G i j * Real.cos (θ i - θ j) + B i j * Real.sin (θ i - θ j)))
    refine (hid.mul hlin).congr_deriv (by ring)
  · have hfun :
        (fun t ↦ activePower G B θ (Function.update v k t) i) =
          fun t ↦ v i *
            (t * (G i k * Real.cos (θ i - θ k) + B i k * Real.sin (θ i - θ k)) +
              ∑ j ∈ Finset.univ.erase k,
                v j * (G i j * Real.cos (θ i - θ j) + B i j * Real.sin (θ i - θ j))) := by
      funext t
      rw [activePower_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
        Function.update_of_ne hik, Function.update_self]
      congr 1
      refine congrArg _ (Finset.sum_congr rfl fun j hj ↦ ?_)
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hfun]
    simp only [dpdv_apply, hik, ite_false]
    have hid : HasDerivAt (fun t : ℝ ↦ t) 1 (v k) := hasDerivAt_id (v k)
    have hkterm := hid.mul_const (G i k * Real.cos (θ i - θ k) + B i k * Real.sin (θ i - θ k))
    let hc : ℝ :=
      ∑ j ∈ Finset.univ.erase k,
        v j * (G i j * Real.cos (θ i - θ j) + B i j * Real.sin (θ i - θ j))
    refine ((hkterm.add_const hc).const_mul (v i)).congr_deriv (by ring)

/-- Exact derivative of `reactivePower` at bus `i` with respect to voltage magnitude `v k`. -/
theorem hasDerivAt_reactivePower_mag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (i k : ι) :
    HasDerivAt (fun t ↦ reactivePower G B θ (Function.update v k t) i)
      (dqdv G B θ v i k) (v k) := by
  by_cases hik : i = k
  · subst hik
    have hfun :
        (fun t ↦ reactivePower G B θ (Function.update v i t) i) =
          fun t ↦ t * (t * (-B i i) +
            ∑ j ∈ Finset.univ.erase i,
              v j * (G i j * Real.sin (θ i - θ j) - B i j * Real.cos (θ i - θ j))) := by
      funext t
      rw [reactivePower_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        Function.update_self]
      simp only [sub_self, Real.sin_zero, Real.cos_zero, mul_zero, mul_one, zero_sub]
      have hsum :
          ∑ j ∈ Finset.univ.erase i,
            Function.update v i t j *
              (G i j * Real.sin (θ i - θ j) - B i j * Real.cos (θ i - θ j)) =
          ∑ j ∈ Finset.univ.erase i,
            v j * (G i j * Real.sin (θ i - θ j) - B i j * Real.cos (θ i - θ j)) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hsum]
    rw [hfun]
    simp only [dqdv_apply, ite_true]
    have hid : HasDerivAt (fun t : ℝ ↦ t) 1 (v i) := hasDerivAt_id (v i)
    have hlin := (hid.mul_const (-B i i)).add_const
      (∑ j ∈ Finset.univ.erase i,
        v j * (G i j * Real.sin (θ i - θ j) - B i j * Real.cos (θ i - θ j)))
    refine (hid.mul hlin).congr_deriv (by ring)
  · have hfun :
        (fun t ↦ reactivePower G B θ (Function.update v k t) i) =
          fun t ↦ v i *
            (t * (G i k * Real.sin (θ i - θ k) - B i k * Real.cos (θ i - θ k)) +
              ∑ j ∈ Finset.univ.erase k,
                v j * (G i j * Real.sin (θ i - θ j) - B i j * Real.cos (θ i - θ j))) := by
      funext t
      rw [reactivePower_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
        Function.update_of_ne hik, Function.update_self]
      congr 1
      refine congrArg _ (Finset.sum_congr rfl fun j hj ↦ ?_)
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hfun]
    simp only [dqdv_apply, hik, ite_false]
    have hid : HasDerivAt (fun t : ℝ ↦ t) 1 (v k) := hasDerivAt_id (v k)
    have hkterm := hid.mul_const (G i k * Real.sin (θ i - θ k) - B i k * Real.cos (θ i - θ k))
    let hc : ℝ :=
      ∑ j ∈ Finset.univ.erase k,
        v j * (G i j * Real.sin (θ i - θ j) - B i j * Real.cos (θ i - θ j))
    refine ((hkterm.add_const hc).const_mul (v i)).congr_deriv (by ring)

end Papers.arxiv_2305_09661
