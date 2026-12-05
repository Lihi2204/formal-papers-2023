module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nanyondo Josephine, Henry Kasumba,
   "Analysis of Heterogeneous Vehicular Traffic: Using Proportional Densities",
   arXiv:2306.00692, https://arxiv.org/abs/2306.00692, DOI:
   https://doi.org/10.1016/j.physa.2023.129387. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2306_00692.ConservationSystems

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Roe Parameterization: Parameter Vector, Midpoint Averages, and Factor Matrices

Formalization of the Roe parameter-vector setup from Section 4 (`\label{sec:RoeDecomposition}`,
lines 396–481) of Nanyondo Josephine and Henry Kasumba, *Analysis of Heterogeneous Vehicular
Traffic: Using Proportional Densities* (`arXiv:2306.00692v1`, `Manu1ArXivSubmission.tex`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Positive-density cone and Roe parameter map**:
   the open positive-density cone `arPosCone`, parameter map `roeParamVec`, inverse
   `stateOfParamVec`, parameterized flux `paramFlux`, mutual inversion identities, and exact
   flux equivalence `paramFlux_roeParamVec` with `arFlux`.
2. **Arithmetic Roe parameter averages**: midpoint parameter vector
   `roeParamAvg`, component formulas, diagonal identity `roeParamAvg_self`, symmetry, and strict
   positivity of the density-root components on `arPosCone`.
3. **State and flux Jacobian factors**: explicit matrices
   `roeBMatrix`, `roeBInvMatrix`, and `roeCMatrix`, exact determinant `det_roeBMatrix` and
   adjugate inverse formula `roeBInvMatrix_eq_smul_adjugate`, two-sided matrix inversion, exact
   jump identities $\overline{B}\,\Delta Z = \Delta U$ and $\Delta Z = \overline{B}^{-1}\Delta U$,
   and Fréchet derivative characterizations `hasFDerivAt_stateOfParamVec` and
   `hasFDerivAt_paramFlux`.

## Main declarations

- `Papers.arxiv_2306_00692.arPosCone`, `Papers.arxiv_2306_00692.mem_arPosCone_iff`,
  `Papers.arxiv_2306_00692.arPosCone_nonempty`.
- `Papers.arxiv_2306_00692.roeParamVec`, `Papers.arxiv_2306_00692.stateOfParamVec`,
  `Papers.arxiv_2306_00692.paramFlux`, `Papers.arxiv_2306_00692.stateOfParamVec_roeParamVec`,
  `Papers.arxiv_2306_00692.roeParamVec_stateOfParamVec`,
  `Papers.arxiv_2306_00692.paramFlux_roeParamVec`,
  `Papers.arxiv_2306_00692.arFlux_stateOfParamVec`.
- `Papers.arxiv_2306_00692.roeParamAvg`, `Papers.arxiv_2306_00692.roeParamAvg_self`,
  `Papers.arxiv_2306_00692.roeParamAvg_symm`, `Papers.arxiv_2306_00692.roeParamAvg_zero_pos`,
  `Papers.arxiv_2306_00692.roeParamAvg_two_pos`.
- `Papers.arxiv_2306_00692.roeBMatrix`, `Papers.arxiv_2306_00692.roeBInvMatrix`,
  `Papers.arxiv_2306_00692.det_roeBMatrix`,
  `Papers.arxiv_2306_00692.roeBInvMatrix_eq_smul_adjugate`,
  `Papers.arxiv_2306_00692.roeBMatrix_mul_roeBInvMatrix`,
  `Papers.arxiv_2306_00692.roeBInvMatrix_mul_roeBMatrix`,
  `Papers.arxiv_2306_00692.roeBMatrix_mulVec_sub_paramVec`,
  `Papers.arxiv_2306_00692.roeBInvMatrix_mulVec_sub`,
  `Papers.arxiv_2306_00692.roeCMatrix`,
  `Papers.arxiv_2306_00692.hasFDerivAt_stateOfParamVec`,
  `Papers.arxiv_2306_00692.hasFDerivAt_paramFlux`.

## Source correspondence

- `Manu1ArXivSubmission.tex`: Section 4
  (`\label{sec:RoeDecomposition}`, lines 396–481).

## Formalization Notes

None. (Lines 433–437 of `Manu1ArXivSubmission.tex` omit the class subscripts on
$\psi_m^{\gamma_m}$ and $\psi_c^{\gamma_c}$ in $f(U(Z))$, while lines 475–481 include the full
subscripts in $\overline{C}$.)
-/

@[expose] public section

namespace Papers.arxiv_2306_00692

/-! ### 1. Positive-Density Cone and Roe Parameter Vector -/

/-- Positive-density admissible conservative state domain
$\Omega_+ = \{U \in \mathbb{R}^4 \mid \rho_m = U_0 > 0,\; \rho_c = U_2 > 0\}$. -/
def arPosCone : Set (Fin 4 → ℝ) := {U : Fin 4 → ℝ | 0 < U 0 ∧ 0 < U 2}

theorem arPosCone_def : arPosCone = {U : Fin 4 → ℝ | 0 < U 0 ∧ 0 < U 2} := rfl

@[simp, grind =]
theorem mem_arPosCone_iff (U : Fin 4 → ℝ) : U ∈ arPosCone ↔ 0 < U 0 ∧ 0 < U 2 := Iff.rfl

/-- Nonemptiness witness for the positive-density cone `arPosCone`. -/
theorem arPosCone_nonempty : arPosCone.Nonempty := ⟨![1, 0, 1, 0], by simp⟩

/-- A primitive state maps into `arPosCone` under `primToCons` if and only if both class
densities are strictly positive. -/
theorem primToCons_mem_arPosCone_iff (cfg : TrafficGeometry) (V : Fin 4 → ℝ) :
    primToCons cfg V ∈ arPosCone ↔ 0 < V 0 ∧ 0 < V 2 := by
  simp [mem_arPosCone_iff]

/-- Roe parameter vector
$Z(U) = (\sqrt{\rho_m},\; X_m / \sqrt{\rho_m},\; \sqrt{\rho_c},\; X_c / \sqrt{\rho_c})$. -/
noncomputable def roeParamVec (U : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![Real.sqrt (U 0), U 1 / Real.sqrt (U 0), Real.sqrt (U 2), U 3 / Real.sqrt (U 2)]

theorem roeParamVec_def (U : Fin 4 → ℝ) :
    roeParamVec U =
      ![Real.sqrt (U 0), U 1 / Real.sqrt (U 0), Real.sqrt (U 2), U 3 / Real.sqrt (U 2)] := rfl

@[simp, grind =]
theorem roeParamVec_zero (U : Fin 4 → ℝ) : roeParamVec U 0 = Real.sqrt (U 0) := rfl

@[simp, grind =]
theorem roeParamVec_one (U : Fin 4 → ℝ) : roeParamVec U 1 = U 1 / Real.sqrt (U 0) := rfl

@[simp, grind =]
theorem roeParamVec_two (U : Fin 4 → ℝ) : roeParamVec U 2 = Real.sqrt (U 2) := rfl

@[simp, grind =]
theorem roeParamVec_three (U : Fin 4 → ℝ) : roeParamVec U 3 = U 3 / Real.sqrt (U 2) := rfl

/-- Strict positivity of the first parameter component $\alpha_1 = \sqrt{\rho_m}$ on
`arPosCone`. -/
theorem roeParamVec_zero_pos {U : Fin 4 → ℝ} (hU : U ∈ arPosCone) : 0 < roeParamVec U 0 :=
  Real.sqrt_pos.mpr hU.1

/-- Strict positivity of the third parameter component $\alpha_2 = \sqrt{\rho_c}$ on
`arPosCone`. -/
theorem roeParamVec_two_pos {U : Fin 4 → ℝ} (hU : U ∈ arPosCone) : 0 < roeParamVec U 2 :=
  Real.sqrt_pos.mpr hU.2

/-- Conservative state vector $U(Z) = (\alpha_1^2, \alpha_1\beta_1, \alpha_2^2, \alpha_2\beta_2)$
reconstructed from a Roe parameter vector $Z = (\alpha_1, \beta_1, \alpha_2, \beta_2)$. -/
def stateOfParamVec (Z : Fin 4 → ℝ) : Fin 4 → ℝ := ![Z 0 ^ 2, Z 0 * Z 1, Z 2 ^ 2, Z 2 * Z 3]

theorem stateOfParamVec_def (Z : Fin 4 → ℝ) :
    stateOfParamVec Z = ![Z 0 ^ 2, Z 0 * Z 1, Z 2 ^ 2, Z 2 * Z 3] := rfl

@[simp, grind =]
theorem stateOfParamVec_zero (Z : Fin 4 → ℝ) : stateOfParamVec Z 0 = Z 0 ^ 2 := rfl

@[simp, grind =]
theorem stateOfParamVec_one (Z : Fin 4 → ℝ) : stateOfParamVec Z 1 = Z 0 * Z 1 := rfl

@[simp, grind =]
theorem stateOfParamVec_two (Z : Fin 4 → ℝ) : stateOfParamVec Z 2 = Z 2 ^ 2 := rfl

@[simp, grind =]
theorem stateOfParamVec_three (Z : Fin 4 → ℝ) : stateOfParamVec Z 3 = Z 2 * Z 3 := rfl

/-- Characterization of when `stateOfParamVec Z` lies in `arPosCone`. -/
theorem stateOfParamVec_mem_arPosCone_iff (Z : Fin 4 → ℝ) :
    stateOfParamVec Z ∈ arPosCone ↔ Z 0 ≠ 0 ∧ Z 2 ≠ 0 := by
  simp [mem_arPosCone_iff, sq_pos_iff]

/-- Conservative flux expressed in Roe parameters $Z = (\alpha_1, \beta_1, \alpha_2, \beta_2)$
with class anticipation factors $\psi_m^{\gamma_m}$ and $\psi_c^{\gamma_c}$. -/
noncomputable def paramFlux (cfg : TrafficGeometry) (Z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![Z 0 * Z 1 - psiMoto cfg ^ cfg.gammaMoto * Z 0 ^ (2 * (1 + cfg.gammaMoto)),
    Z 1 ^ 2 - psiMoto cfg ^ cfg.gammaMoto * Z 1 * Z 0 ^ (1 + 2 * cfg.gammaMoto),
    Z 2 * Z 3 - psiCar cfg ^ cfg.gammaCar * Z 2 ^ (2 * (1 + cfg.gammaCar)),
    Z 3 ^ 2 - psiCar cfg ^ cfg.gammaCar * Z 3 * Z 2 ^ (1 + 2 * cfg.gammaCar)]

theorem paramFlux_def (cfg : TrafficGeometry) (Z : Fin 4 → ℝ) :
    paramFlux cfg Z =
      ![Z 0 * Z 1 - psiMoto cfg ^ cfg.gammaMoto * Z 0 ^ (2 * (1 + cfg.gammaMoto)),
        Z 1 ^ 2 - psiMoto cfg ^ cfg.gammaMoto * Z 1 * Z 0 ^ (1 + 2 * cfg.gammaMoto),
        Z 2 * Z 3 - psiCar cfg ^ cfg.gammaCar * Z 2 ^ (2 * (1 + cfg.gammaCar)),
        Z 3 ^ 2 - psiCar cfg ^ cfg.gammaCar * Z 3 * Z 2 ^ (1 + 2 * cfg.gammaCar)] := rfl

@[simp, grind =]
theorem paramFlux_zero (cfg : TrafficGeometry) (Z : Fin 4 → ℝ) :
    paramFlux cfg Z 0 =
      Z 0 * Z 1 - psiMoto cfg ^ cfg.gammaMoto * Z 0 ^ (2 * (1 + cfg.gammaMoto)) := rfl

@[simp, grind =]
theorem paramFlux_one (cfg : TrafficGeometry) (Z : Fin 4 → ℝ) :
    paramFlux cfg Z 1 =
      Z 1 ^ 2 - psiMoto cfg ^ cfg.gammaMoto * Z 1 * Z 0 ^ (1 + 2 * cfg.gammaMoto) := rfl

@[simp, grind =]
theorem paramFlux_two (cfg : TrafficGeometry) (Z : Fin 4 → ℝ) :
    paramFlux cfg Z 2 =
      Z 2 * Z 3 - psiCar cfg ^ cfg.gammaCar * Z 2 ^ (2 * (1 + cfg.gammaCar)) := rfl

@[simp, grind =]
theorem paramFlux_three (cfg : TrafficGeometry) (Z : Fin 4 → ℝ) :
    paramFlux cfg Z 3 =
      Z 3 ^ 2 - psiCar cfg ^ cfg.gammaCar * Z 3 * Z 2 ^ (1 + 2 * cfg.gammaCar) := rfl

/-- Exact left-inverse identity `stateOfParamVec (roeParamVec U) = U` on `arPosCone`. -/
theorem stateOfParamVec_roeParamVec {U : Fin 4 → ℝ} (hU : U ∈ arPosCone) :
    stateOfParamVec (roeParamVec U) = U := by
  have hm : Real.sqrt (U 0) ≠ 0 := (roeParamVec_zero_pos hU).ne'
  have hc : Real.sqrt (U 2) ≠ 0 := (roeParamVec_two_pos hU).ne'
  ext i
  fin_cases i <;> simp [Real.sq_sqrt hU.1.le, Real.sq_sqrt hU.2.le,
    mul_div_cancel₀ _ hm, mul_div_cancel₀ _ hc]

/-- Exact right-inverse identity `roeParamVec (stateOfParamVec Z) = Z` for strictly positive
density-root coordinates `Z 0` and `Z 2`. -/
theorem roeParamVec_stateOfParamVec {Z : Fin 4 → ℝ} (h0 : 0 < Z 0) (h2 : 0 < Z 2) :
    roeParamVec (stateOfParamVec Z) = Z := by
  ext i
  fin_cases i <;> simp [Real.sqrt_sq h0.le, Real.sqrt_sq h2.le,
    mul_div_cancel_left₀ _ h0.ne', mul_div_cancel_left₀ _ h2.ne']

private lemma sqrt_rpow_two_add_two_mul {ρ γ : ℝ} (hρ : 0 < ρ) :
    Real.sqrt ρ ^ (2 * (1 + γ)) = ρ * ρ ^ γ := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hρ.le,
    show (1 / 2 : ℝ) * (2 * (1 + γ)) = 1 + γ by ring, Real.rpow_add hρ, Real.rpow_one]

private lemma sqrt_rpow_one_add_two_mul {ρ γ : ℝ} (hρ : 0 < ρ) :
    Real.sqrt ρ ^ (1 + 2 * γ) = Real.sqrt ρ * ρ ^ γ := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hρ.le,
    show (1 / 2 : ℝ) * (1 + 2 * γ) = 1 / 2 + γ by ring, Real.rpow_add hρ]

/-- Exact flux parameterization `paramFlux cfg (roeParamVec U) = arFlux cfg U` for physically
admissible traffic configurations on `arPosCone`. -/
theorem paramFlux_roeParamVec {cfg : TrafficGeometry} (hcfg : cfg.IsPhysical)
    {U : Fin 4 → ℝ} (hU : U ∈ arPosCone) : paramFlux cfg (roeParamVec U) = arFlux cfg U := by
  have hm := hU.1
  have hc := hU.2
  have hsm : Real.sqrt (U 0) ≠ 0 := (roeParamVec_zero_pos hU).ne'
  have hsc : Real.sqrt (U 2) ≠ 0 := (roeParamVec_two_pos hU).ne'
  ext i
  match i with
  | 0 =>
    rw [paramFlux_zero, roeParamVec_zero, roeParamVec_one, arFlux_zero, mul_div_cancel₀ _ hsm,
      sqrt_rpow_two_add_two_mul hm, motoPressure_eq_mul_rpow hcfg hm.le]
    ring
  | 1 =>
    rw [paramFlux_one, roeParamVec_zero, roeParamVec_one, arFlux_one, div_pow,
      Real.sq_sqrt hm.le, sqrt_rpow_one_add_two_mul hm, motoPressure_eq_mul_rpow hcfg hm.le]
    field_simp [hsm]
  | 2 =>
    rw [paramFlux_two, roeParamVec_two, roeParamVec_three, arFlux_two, mul_div_cancel₀ _ hsc,
      sqrt_rpow_two_add_two_mul hc, carPressure_eq_mul_rpow hcfg hc.le]
    ring
  | 3 =>
    rw [paramFlux_three, roeParamVec_two, roeParamVec_three, arFlux_three, div_pow,
      Real.sq_sqrt hc.le, sqrt_rpow_one_add_two_mul hc, carPressure_eq_mul_rpow hcfg hc.le]
    field_simp [hsc]

/-- Evaluation of the conservative flux on reconstructed states:
`arFlux cfg (stateOfParamVec Z) = paramFlux cfg Z` for `0 < Z 0` and `0 < Z 2`. -/
theorem arFlux_stateOfParamVec {cfg : TrafficGeometry} (hcfg : cfg.IsPhysical)
    {Z : Fin 4 → ℝ} (h0 : 0 < Z 0) (h2 : 0 < Z 2) :
    arFlux cfg (stateOfParamVec Z) = paramFlux cfg Z := by
  have hmem : stateOfParamVec Z ∈ arPosCone :=
    (stateOfParamVec_mem_arPosCone_iff Z).mpr ⟨h0.ne', h2.ne'⟩
  rw [← paramFlux_roeParamVec hcfg hmem, roeParamVec_stateOfParamVec h0 h2]

/-! ### 2. Arithmetic Mean of Roe Parameter Vectors -/

/-- Arithmetic mean of two Roe parameter vectors:
$\overline{Z} = \frac{1}{2}(Z(U_l) + Z(U_r))$. -/
noncomputable def roeParamAvg (Ul Ur : Fin 4 → ℝ) : Fin 4 → ℝ :=
  (1 / 2 : ℝ) • (roeParamVec Ul + roeParamVec Ur)

theorem roeParamAvg_def (Ul Ur : Fin 4 → ℝ) :
    roeParamAvg Ul Ur = (1 / 2 : ℝ) • (roeParamVec Ul + roeParamVec Ur) := rfl

@[simp, grind =]
theorem roeParamAvg_zero (Ul Ur : Fin 4 → ℝ) :
    roeParamAvg Ul Ur 0 = (1 / 2 : ℝ) * (Real.sqrt (Ul 0) + Real.sqrt (Ur 0)) := rfl

@[simp, grind =]
theorem roeParamAvg_one (Ul Ur : Fin 4 → ℝ) :
    roeParamAvg Ul Ur 1 = (1 / 2 : ℝ) * (Ul 1 / Real.sqrt (Ul 0) + Ur 1 / Real.sqrt (Ur 0)) := rfl

@[simp, grind =]
theorem roeParamAvg_two (Ul Ur : Fin 4 → ℝ) :
    roeParamAvg Ul Ur 2 = (1 / 2 : ℝ) * (Real.sqrt (Ul 2) + Real.sqrt (Ur 2)) := rfl

@[simp, grind =]
theorem roeParamAvg_three (Ul Ur : Fin 4 → ℝ) :
    roeParamAvg Ul Ur 3 = (1 / 2 : ℝ) * (Ul 3 / Real.sqrt (Ul 2) + Ur 3 / Real.sqrt (Ur 2)) := rfl

/-- Diagonal identity `roeParamAvg U U = roeParamVec U`. -/
@[simp, grind =]
theorem roeParamAvg_self (U : Fin 4 → ℝ) : roeParamAvg U U = roeParamVec U := by
  ext i
  simp [roeParamAvg_def]
  ring

/-- Symmetry of the parameter average `roeParamAvg Ul Ur = roeParamAvg Ur Ul`. -/
theorem roeParamAvg_symm (Ul Ur : Fin 4 → ℝ) : roeParamAvg Ul Ur = roeParamAvg Ur Ul := by
  ext i
  simp [roeParamAvg_def, add_comm]

/-- Strict positivity of `roeParamAvg Ul Ur 0` when both states belong to `arPosCone`. -/
theorem roeParamAvg_zero_pos {Ul Ur : Fin 4 → ℝ} (hl : Ul ∈ arPosCone) (hr : Ur ∈ arPosCone) :
    0 < roeParamAvg Ul Ur 0 :=
  mul_pos (by norm_num) (add_pos (roeParamVec_zero_pos hl) (roeParamVec_zero_pos hr))

/-- Strict positivity of `roeParamAvg Ul Ur 2` when both states belong to `arPosCone`. -/
theorem roeParamAvg_two_pos {Ul Ur : Fin 4 → ℝ} (hl : Ul ∈ arPosCone) (hr : Ur ∈ arPosCone) :
    0 < roeParamAvg Ul Ur 2 :=
  mul_pos (by norm_num) (add_pos (roeParamVec_two_pos hl) (roeParamVec_two_pos hr))

/-! ### 3. Parameter-to-State and Parameter-to-Flux Jacobian Matrices -/

/-- Jacobian matrix $\overline{B}(\overline{Z}) = \mathrm{d}U/\mathrm{d}Z|_{\overline{Z}}$
mapping parameter increments $\Delta Z$ to conservative state jumps $\Delta U$. -/
def roeBMatrix (Zbar : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![2 * Zbar 0, 0, 0, 0],
      ![Zbar 1, Zbar 0, 0, 0],
      ![0, 0, 2 * Zbar 2, 0],
      ![0, 0, Zbar 3, Zbar 2]]

theorem roeBMatrix_def (Zbar : Fin 4 → ℝ) :
    roeBMatrix Zbar = Matrix.of
      ![![2 * Zbar 0, 0, 0, 0],
        ![Zbar 1, Zbar 0, 0, 0],
        ![0, 0, 2 * Zbar 2, 0],
        ![0, 0, Zbar 3, Zbar 2]] := rfl

@[simp, grind =]
theorem roeBMatrix_apply (Zbar : Fin 4 → ℝ) (i j : Fin 4) :
    roeBMatrix Zbar i j =
      ![![2 * Zbar 0, 0, 0, 0],
        ![Zbar 1, Zbar 0, 0, 0],
        ![0, 0, 2 * Zbar 2, 0],
        ![0, 0, Zbar 3, Zbar 2]] i j := rfl

/-- Explicit inverse matrix $\overline{B}(\overline{Z})^{-1}$ of `roeBMatrix Zbar`. -/
noncomputable def roeBInvMatrix (Zbar : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![1 / (2 * Zbar 0), 0, 0, 0],
      ![-Zbar 1 / (2 * Zbar 0 ^ 2), 1 / Zbar 0, 0, 0],
      ![0, 0, 1 / (2 * Zbar 2), 0],
      ![0, 0, -Zbar 3 / (2 * Zbar 2 ^ 2), 1 / Zbar 2]]

theorem roeBInvMatrix_def (Zbar : Fin 4 → ℝ) :
    roeBInvMatrix Zbar = Matrix.of
      ![![1 / (2 * Zbar 0), 0, 0, 0],
        ![-Zbar 1 / (2 * Zbar 0 ^ 2), 1 / Zbar 0, 0, 0],
        ![0, 0, 1 / (2 * Zbar 2), 0],
        ![0, 0, -Zbar 3 / (2 * Zbar 2 ^ 2), 1 / Zbar 2]] := rfl

@[simp, grind =]
theorem roeBInvMatrix_apply (Zbar : Fin 4 → ℝ) (i j : Fin 4) :
    roeBInvMatrix Zbar i j =
      ![![1 / (2 * Zbar 0), 0, 0, 0],
        ![-Zbar 1 / (2 * Zbar 0 ^ 2), 1 / Zbar 0, 0, 0],
        ![0, 0, 1 / (2 * Zbar 2), 0],
        ![0, 0, -Zbar 3 / (2 * Zbar 2 ^ 2), 1 / Zbar 2]] i j := rfl

private lemma roeBMatrix_isLowerTriangular (Zbar : Fin 4 → ℝ) :
    Matrix.IsLowerTriangular (roeBMatrix Zbar) := by
  intro i j hij
  rw [OrderDual.toDual_lt_toDual] at hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- Exact determinant formula $\det(\overline{B}(\overline{Z})) = 4 \overline{\alpha}_1^2
\overline{\alpha}_2^2$. -/
theorem det_roeBMatrix (Zbar : Fin 4 → ℝ) :
    (roeBMatrix Zbar).det = 4 * Zbar 0 ^ 2 * Zbar 2 ^ 2 := by
  rw [Matrix.det_of_isLowerTriangular (roeBMatrix Zbar) (roeBMatrix_isLowerTriangular Zbar),
    Fin.prod_univ_four]
  simp [roeBMatrix_apply]
  ring

/-- Right inverse identity $\overline{B} \overline{B}^{-1} = I$ whenever `Zbar 0 ≠ 0` and
`Zbar 2 ≠ 0`. -/
theorem roeBMatrix_mul_roeBInvMatrix {Zbar : Fin 4 → ℝ} (h0 : Zbar 0 ≠ 0) (h2 : Zbar 2 ≠ 0) :
    roeBMatrix Zbar * roeBInvMatrix Zbar = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;>
    field_simp [h0, h2] <;> ring

/-- Left inverse identity $\overline{B}^{-1} \overline{B} = I$ whenever `Zbar 0 ≠ 0` and
`Zbar 2 ≠ 0`. -/
theorem roeBInvMatrix_mul_roeBMatrix {Zbar : Fin 4 → ℝ} (h0 : Zbar 0 ≠ 0) (h2 : Zbar 2 ≠ 0) :
    roeBInvMatrix Zbar * roeBMatrix Zbar = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;>
    field_simp [h0, h2] <;> ring

/-- Classical adjugate inverse formula
$\overline{B}^{-1} = (\det \overline{B})^{-1} \mathrm{adj}(\overline{B})$ whenever
`Zbar 0 ≠ 0` and `Zbar 2 ≠ 0`. -/
theorem roeBInvMatrix_eq_smul_adjugate {Zbar : Fin 4 → ℝ} (h0 : Zbar 0 ≠ 0) (h2 : Zbar 2 ≠ 0) :
    roeBInvMatrix Zbar = ((roeBMatrix Zbar).det)⁻¹ • (roeBMatrix Zbar).adjugate := by
  have hdet : (roeBMatrix Zbar).det ≠ 0 := by
    rw [det_roeBMatrix]
    positivity
  have hadj : (roeBMatrix Zbar).adjugate = (roeBMatrix Zbar).det • roeBInvMatrix Zbar := by
    calc (roeBMatrix Zbar).adjugate
        = 1 * (roeBMatrix Zbar).adjugate := (Matrix.one_mul _).symm
      _ = (roeBInvMatrix Zbar * roeBMatrix Zbar) * (roeBMatrix Zbar).adjugate := by
          rw [roeBInvMatrix_mul_roeBMatrix h0 h2]
      _ = roeBInvMatrix Zbar * (roeBMatrix Zbar * (roeBMatrix Zbar).adjugate) :=
          Matrix.mul_assoc _ _ _
      _ = roeBInvMatrix Zbar * ((roeBMatrix Zbar).det • (1 : Matrix (Fin 4) (Fin 4) ℝ)) := by
          rw [Matrix.mul_adjugate]
      _ = (roeBMatrix Zbar).det • roeBInvMatrix Zbar := by
          rw [Matrix.mul_smul, Matrix.mul_one]
  rw [hadj, smul_smul, inv_mul_cancel₀ hdet, one_smul]

/-- Exact jump identity $\overline{B}(\overline{Z})\,\Delta Z = U_r - U_l$ on `arPosCone`. -/
theorem roeBMatrix_mulVec_sub_paramVec {Ul Ur : Fin 4 → ℝ}
    (hl : Ul ∈ arPosCone) (hr : Ur ∈ arPosCone) :
    (roeBMatrix (roeParamAvg Ul Ur)).mulVec (roeParamVec Ur - roeParamVec Ul) = Ur - Ul := by
  have hsl : Real.sqrt (Ul 0) ≠ 0 := (roeParamVec_zero_pos hl).ne'
  have hsr : Real.sqrt (Ur 0) ≠ 0 := (roeParamVec_zero_pos hr).ne'
  have hcl : Real.sqrt (Ul 2) ≠ 0 := (roeParamVec_two_pos hl).ne'
  have hcr : Real.sqrt (Ur 2) ≠ 0 := (roeParamVec_two_pos hr).ne'
  ext i
  match i with
  | 0 =>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    linarith [Real.sq_sqrt hl.1.le, Real.sq_sqrt hr.1.le]
  | 1 =>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, roeBMatrix_apply, Pi.sub_apply,
      roeParamAvg_one, roeParamAvg_zero, roeParamVec_zero, roeParamVec_one]
    norm_num
    field_simp [hsl, hsr]
    ring
  | 2 =>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    linarith [Real.sq_sqrt hl.2.le, Real.sq_sqrt hr.2.le]
  | 3 =>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, roeBMatrix_apply, Pi.sub_apply,
      roeParamAvg_three, roeParamAvg_two, roeParamVec_two, roeParamVec_three]
    norm_num
    field_simp [hcl, hcr]
    ring

/-- Inverse jump identity $\overline{B}(\overline{Z})^{-1}(U_r - U_l) = \Delta Z$ on
`arPosCone`. -/
theorem roeBInvMatrix_mulVec_sub {Ul Ur : Fin 4 → ℝ}
    (hl : Ul ∈ arPosCone) (hr : Ur ∈ arPosCone) :
    (roeBInvMatrix (roeParamAvg Ul Ur)).mulVec (Ur - Ul) = roeParamVec Ur - roeParamVec Ul := by
  rw [← roeBMatrix_mulVec_sub_paramVec hl hr, Matrix.mulVec_mulVec,
    roeBInvMatrix_mul_roeBMatrix (roeParamAvg_zero_pos hl hr).ne'
      (roeParamAvg_two_pos hl hr).ne',
    Matrix.one_mulVec]

/-- Flux-to-parameter Jacobian matrix $\overline{C}(\overline{Z}) = \mathrm{d}(f \circ U) /
\mathrm{d}Z|_{\overline{Z}}$. -/
noncomputable def roeCMatrix (cfg : TrafficGeometry) (Zbar : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let pmf := psiMoto cfg ^ cfg.gammaMoto
  let pcf := psiCar cfg ^ cfg.gammaCar
  Matrix.of
    ![![Zbar 1 - 2 * (cfg.gammaMoto + 1) * pmf * Zbar 0 ^ (1 + 2 * cfg.gammaMoto),
        Zbar 0, 0, 0],
      ![-(1 + 2 * cfg.gammaMoto) * pmf * Zbar 1 * Zbar 0 ^ (2 * cfg.gammaMoto),
        2 * Zbar 1 - pmf * Zbar 0 ^ (1 + 2 * cfg.gammaMoto), 0, 0],
      ![0, 0,
        Zbar 3 - 2 * (cfg.gammaCar + 1) * pcf * Zbar 2 ^ (1 + 2 * cfg.gammaCar), Zbar 2],
      ![0, 0,
        -(1 + 2 * cfg.gammaCar) * pcf * Zbar 3 * Zbar 2 ^ (2 * cfg.gammaCar),
        2 * Zbar 3 - pcf * Zbar 2 ^ (1 + 2 * cfg.gammaCar)]]

theorem roeCMatrix_def (cfg : TrafficGeometry) (Zbar : Fin 4 → ℝ) :
    roeCMatrix cfg Zbar =
      Matrix.of
        ![![Zbar 1 - 2 * (cfg.gammaMoto + 1) * psiMoto cfg ^ cfg.gammaMoto *
              Zbar 0 ^ (1 + 2 * cfg.gammaMoto), Zbar 0, 0, 0],
          ![-(1 + 2 * cfg.gammaMoto) * psiMoto cfg ^ cfg.gammaMoto * Zbar 1 *
              Zbar 0 ^ (2 * cfg.gammaMoto),
            2 * Zbar 1 - psiMoto cfg ^ cfg.gammaMoto * Zbar 0 ^ (1 + 2 * cfg.gammaMoto), 0, 0],
          ![0, 0,
            Zbar 3 - 2 * (cfg.gammaCar + 1) * psiCar cfg ^ cfg.gammaCar *
              Zbar 2 ^ (1 + 2 * cfg.gammaCar), Zbar 2],
          ![0, 0,
            -(1 + 2 * cfg.gammaCar) * psiCar cfg ^ cfg.gammaCar * Zbar 3 *
              Zbar 2 ^ (2 * cfg.gammaCar),
            2 * Zbar 3 - psiCar cfg ^ cfg.gammaCar * Zbar 2 ^ (1 + 2 * cfg.gammaCar)]] := rfl

@[simp, grind =]
theorem roeCMatrix_apply (cfg : TrafficGeometry) (Zbar : Fin 4 → ℝ) (i j : Fin 4) :
    roeCMatrix cfg Zbar i j =
      ![![Zbar 1 - 2 * (cfg.gammaMoto + 1) * psiMoto cfg ^ cfg.gammaMoto *
            Zbar 0 ^ (1 + 2 * cfg.gammaMoto), Zbar 0, 0, 0],
        ![-(1 + 2 * cfg.gammaMoto) * psiMoto cfg ^ cfg.gammaMoto * Zbar 1 *
            Zbar 0 ^ (2 * cfg.gammaMoto),
          2 * Zbar 1 - psiMoto cfg ^ cfg.gammaMoto * Zbar 0 ^ (1 + 2 * cfg.gammaMoto), 0, 0],
        ![0, 0,
          Zbar 3 - 2 * (cfg.gammaCar + 1) * psiCar cfg ^ cfg.gammaCar *
            Zbar 2 ^ (1 + 2 * cfg.gammaCar), Zbar 2],
        ![0, 0,
          -(1 + 2 * cfg.gammaCar) * psiCar cfg ^ cfg.gammaCar * Zbar 3 *
            Zbar 2 ^ (2 * cfg.gammaCar),
          2 * Zbar 3 - psiCar cfg ^ cfg.gammaCar * Zbar 2 ^ (1 + 2 * cfg.gammaCar)]] i j := rfl

/-- Exact Fréchet derivative of `stateOfParamVec` at any parameter vector `Z`, identifying
`roeBMatrix Z` as the Jacobian $\mathrm{d}U/\mathrm{d}Z|_Z$. -/
theorem hasFDerivAt_stateOfParamVec (Z : Fin 4 → ℝ) :
    HasFDerivAt stateOfParamVec (roeBMatrix Z).mulVecLin.toContinuousLinearMap Z := by
  have p0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).hasFDerivAt (x := Z)
  have p1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).hasFDerivAt (x := Z)
  have p2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2).hasFDerivAt (x := Z)
  have p3 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3).hasFDerivAt (x := Z)
  refine hasFDerivAt_pi'' fun i ↦ ?_
  match i with
  | 0 =>
    have hfun : (fun W : Fin 4 → ℝ ↦ stateOfParamVec W 0) = fun W ↦ W 0 * W 0 := by
      ext W; simp [sq]
    rw [hfun]
    refine (p0.fun_mul p0).congr_fderiv ?_
    ext v; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  | 1 =>
    refine (p0.fun_mul p1).congr_fderiv ?_
    ext v; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  | 2 =>
    have hfun : (fun W : Fin 4 → ℝ ↦ stateOfParamVec W 2) = fun W ↦ W 2 * W 2 := by
      ext W; simp [sq]
    rw [hfun]
    refine (p2.fun_mul p2).congr_fderiv ?_
    ext v; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  | 3 =>
    refine (p2.fun_mul p3).congr_fderiv ?_
    ext v; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring

private lemma hasFDerivAt_paramMassFlux (c γ : ℝ) (idxα idxβ : Fin 4) {Z : Fin 4 → ℝ}
    (hα : Z idxα ≠ 0) :
    HasFDerivAt (fun W : Fin 4 → ℝ ↦ W idxα * W idxβ - c * W idxα ^ (2 * (1 + γ)))
      ((Z idxβ - 2 * (γ + 1) * c * Z idxα ^ (1 + 2 * γ)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) idxα +
        Z idxα • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) idxβ) Z := by
  have pα :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) idxα).hasFDerivAt (x := Z)
  have pβ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) idxβ).hasFDerivAt (x := Z)
  have hrpow : HasDerivAt (fun r : ℝ ↦ r ^ (2 * (1 + γ)))
      (2 * (1 + γ) * Z idxα ^ (2 * (1 + γ) - 1)) (Z idxα) :=
    Real.hasDerivAt_rpow_const (Or.inl hα)
  have hpow := (hrpow.comp_hasFDerivAt Z pα).const_mul c
  refine ((pα.fun_mul pβ).sub hpow).congr_fderiv ?_
  ext v
  have hexp : 2 * (1 + γ) - 1 = 1 + 2 * γ := by ring
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, hexp]
  ring

private lemma hasFDerivAt_paramMomFlux (c γ : ℝ) (idxα idxβ : Fin 4) {Z : Fin 4 → ℝ}
    (hα : Z idxα ≠ 0) :
    HasFDerivAt (fun W : Fin 4 → ℝ ↦ W idxβ ^ 2 - c * W idxβ * W idxα ^ (1 + 2 * γ))
      ((-(1 + 2 * γ) * c * Z idxβ * Z idxα ^ (2 * γ)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) idxα +
        (2 * Z idxβ - c * Z idxα ^ (1 + 2 * γ)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) idxβ) Z := by
  have pα :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) idxα).hasFDerivAt (x := Z)
  have pβ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) idxβ).hasFDerivAt (x := Z)
  have hrpow : HasDerivAt (fun r : ℝ ↦ r ^ (1 + 2 * γ))
      ((1 + 2 * γ) * Z idxα ^ (1 + 2 * γ - 1)) (Z idxα) :=
    Real.hasDerivAt_rpow_const (Or.inl hα)
  have hpow := hrpow.comp_hasFDerivAt Z pα
  have hprod := (pβ.const_mul c).fun_mul hpow
  have hfun : (fun W : Fin 4 → ℝ ↦ W idxβ ^ 2 - c * W idxβ * W idxα ^ (1 + 2 * γ)) =
      fun W ↦ W idxβ * W idxβ - c * W idxβ * W idxα ^ (1 + 2 * γ) := by
    ext W; rw [sq]
  rw [hfun]
  refine ((pβ.fun_mul pβ).sub hprod).congr_fderiv ?_
  ext v
  have hexp : 1 + 2 * γ - 1 = 2 * γ := by ring
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.proj_apply,
    Function.comp_apply, smul_eq_mul, hexp]
  ring

/-- Exact Fréchet derivative of `paramFlux cfg` at every parameter vector `Z` with
`0 < Z 0` and `0 < Z 2`, identifying `roeCMatrix cfg Z` as $\mathrm{d}(f \circ U)/\mathrm{d}Z|_Z$.
-/
theorem hasFDerivAt_paramFlux (cfg : TrafficGeometry) {Z : Fin 4 → ℝ} (h0 : 0 < Z 0)
    (h2 : 0 < Z 2) :
    HasFDerivAt (paramFlux cfg) (roeCMatrix cfg Z).mulVecLin.toContinuousLinearMap Z := by
  have hd0 := hasFDerivAt_paramMassFlux (psiMoto cfg ^ cfg.gammaMoto) cfg.gammaMoto 0 1 h0.ne'
  have hd1 := hasFDerivAt_paramMomFlux (psiMoto cfg ^ cfg.gammaMoto) cfg.gammaMoto 0 1 h0.ne'
  have hd2 := hasFDerivAt_paramMassFlux (psiCar cfg ^ cfg.gammaCar) cfg.gammaCar 2 3 h2.ne'
  have hd3 := hasFDerivAt_paramMomFlux (psiCar cfg ^ cfg.gammaCar) cfg.gammaCar 2 3 h2.ne'
  refine hasFDerivAt_pi'' fun i ↦ ?_
  fin_cases i
  · refine hd0.congr_fderiv ?_
    ext v
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · refine hd1.congr_fderiv ?_
    ext v
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · refine hd2.congr_fderiv ?_
    ext v
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · refine hd3.congr_fderiv ?_
    ext v
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

end Papers.arxiv_2306_00692
